import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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



private def autsM_s : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,2,1,4,3,6,5,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,7,4,6],[2,0,4,1,6,3,7,5],[2,4,0,6,1,7,3,5],[3,1,5,0,7,2,6,4],[3,5,1,7,0,6,2,4],[4,2,6,0,7,1,5,3],[4,6,2,7,0,5,1,3],[5,3,7,1,6,0,4,2],[5,7,3,6,1,4,0,2],[6,4,7,2,5,0,3,1],[6,7,4,5,2,3,0,1],[7,5,6,3,4,1,2,0],[7,6,5,4,3,2,1,0]]
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x6e14b0006e04b0005e04b0003e04b, 0x6e24b0005e24b0003e24b0007a14b, 0x23063000130630000b06300007063, 0x25063000150630000d06300043063, 0x49063000290630001906300045063, 0x16063000610630005106300031063, 0x640630004c0630002c0630001c063, 0xc06928b000680630005806300038063, 0x1000f38b1c06928b1c02d28b1406928b, 0x1802738b1800f38b1004b38b1001b38b, 0x4947101401748b1400f48b1804b38b, 0x496710005d47100059471000514710, 0x3d8710005d67100059671000516710, 0x5d8710005987100051871000498710, 0x51c7100049c7100051a7100049a710, 0x51e7100049e710005dc7100059c710, 0x5e0710005a0710005207100059e710, 0x5e671000526710005e4710005a4710, 0x494810005ea710005aa71000568710, 0x5d48100055481000514810004d4810, 0x55681000516810004d681000496810, 0x4d88100049881000418810005d6810, 0x49a810005d88100055881000518810, 0x49c8100055a8100051a810004da810, 0x5dc8100055c8100051c810004dc810, 0x59e8100051e810004de8100049e810, 0x520810004e0810004a0810005de810, 0x526810005e4810005a4810005e0810, 0x354910005aa81000568810005e6810, 0x39691000514910004d491000494910, 0x3d891000516910004d691000496910, 0x518910004d89100049891000418910, 0x49c9100051a9100049a9100039a910, 0x4de9100049e9100051c910004dc910, 0x4e0910004a09100059e9100051e910, 0x5e691000526910005e4910005a4910, 0x51aa100049aa10005aa91000568910, 0x5a4a100051ea100049ea10005daa10, 0x568a10005e6a1000526a10005e4a10, 0x55cb100051cb10004dcb100049cb10, 0x520b10004a0b10005dcb100059cb10, 0x526b10005e4b10005a4b10005e0b10, 0x49ec10005aab1000568b10005e6b10, 0x520c10004e0c10004a0c10004dec10, 0x5e4c10005a4c10005e0c1000560c10, 0x5aac1000568c10005e6c1000526c10, 0x5dcd100051cd10004dcd100049cd10, 0x5e6d1000526d10005e4d10005a4d10, 0x5e4e10005a4e10005dee1000568d10, 0x5e4f10005aae10005e6e1000526e10, 0x527010005e5010005a501000526f10, 0x35461800569310005ed210005e7010, 0x556618004566180051461800454618, 0x518618004d861800458618003d8618, 0x51a6180045a6180041a61800558618, 0x45e6180055c6180045c6180055a618, 0x52661800560618004e061800460618, 0x5aa61800568618005e661800566618, 0x4d48180045481800354818005ea618, 0x4d6818004568180055481800514818, 0x518818004d88180045881800556818, 0x4da8180045a8180039a81800558818, 0x51c818004dc8180045c8180051a818, 0x4e0818004608180051e8180045e818, 0x5e6818005668180052681800520818, 0x354918005ea818005aa81800568818, 0x458918005569180045691800454918, 0x5989180055891800518918004d8918, 0x45c9180055a9180045a918005d8918, 0x4609180055e9180045e9180059c918, 0x568918005e69180056691800526918, 0x45aa18005ec918005ea918005aa918, 0x4dea180045ea180051aa18004daa18, 0x45cb18005aaa1800568a180055ea18, 0x568b1800566b1800460b180051cb18, 0x55ec180051ec180045ec18005aab18, 0x5a0c1800520c18004e0c1800460c18, 0x45cd18005aac1800568c1800566c18, 0x520d1800460d180051cd18004dcd18, 0x51ee180045ee1800568d1800566d18, 0x568f18005aae1800568e1800566e18, 0x569318005ab0180056901800567018, 0x3d452000354520005ed518005eb318, 0x5d452000514520004d452000454520, 0x458520005d65200051652000456520, 0x39a5200059852000518520004d8520, 0x51a520004da5200045a5200041a520, 0x51c520004dc5200045c5200059a520, 0x460520004de5200045e5200059c520, 0x526520005a052000520520004e0520, 0x5aa52000568520005e652000566520, 0x45472000354720005ec520005ea520, 0x516720004567200055472000514720, 0x51a7200045a7200051872000458720, 0x45e7200051c7200045c7200055a720, 0x52672000520720004607200051e720, 0x5aa72000568720005e672000566720, 0x4d492000454920005ec720005ea720, 0x516920004d69200045692000514920, 0x59892000518920004d892000458920, 0x55a9200051a920004da9200045a920, 0x4dc9200045c920005da9200059a920, 0x45e920005dc9200059c9200051c920, 0x4609200059e9200051e920004de920, 0x526920005a092000520920004e0920, 0x5aa92000568920005e692000566920, 0x4daa200045aa20005ec920005ea920, 0x45ea20005daa200059aa200051aa20, 0x568a2000566a2000526a200051ea20, 0x4dcb200045cb20005eca20005aaa20, 0x5dcb200059cb200055cb200051cb20, 0x568b2000566b2000520b2000460b20, 0x51ec200045ec20005ecb20005aab20, 0x520c20004e0c2000460c200059ec20, 0x566c20005e0c20005a0c2000560c20, 0x4dcd200045cd20005ecc20005aac20, 0x520d2000460d200059cd200051cd20, 0x51ee200045ee20005aad2000566d20, 0x567020005ece20005aae2000566e20, 0x5ed520005eb32000569320005ab020, 0x496628004566280049462800454628, 0x518628004986280045862800516628, 0x45c6280049a6280045a628005d8628, 0x49e6280045e628005dc6280049c628, 0x520628004a062800460628005de628, 0x56662800526628005e4628005a4628, 0x5ea628005aa62800568628005e6628, 0x514828004948280045482800354828, 0x4588280049682800456828005d4828, 0x45a828005d88280051882800498828, 0x45c8280051a828004da8280049a828, 0x45e828005dc8280051c8280049c828, 0x5de8280051e828004de8280049e828, 0x5e082800520828004a082800460828, 0x56682800526828005e4828005a4828, 0x5ea828005aa82800568828005e6828, 0x51aa28004daa280045aa28005ec828, 0x5e4a28005a4a280055ea280045ea28, 0x45cb2800568a28005e6a2800526a28, 0x460b280055cb280051cb280049cb28, 0x526b28005e4b28005a4b2800520b28, 0x49ec280045ec28005eab28005e6b28, 0x560c2800520c2800460c280051ec28, 0x5e6c2800526c28005e4c28005a4c28, 0x4dcd280049cd280045cd28005eac28, 0x5e4d28005a4d28004a0d2800460d28, 0x45ee28005ead28005e6d2800526d28, 0x5e4e28005a4e28005dee28004dee28, 0x5e4f28005eae28005e6e2800526e28, 0x527028005e5028005a502800526f28, 0x569328005ed228005eb028005e7028, 0x49473000454730005ed528005eb328, 0x556730005167300045673000514730, 0x5d8730005187300049873000458730, 0x45c7300051a7300049a7300045a730, 0x45e7300055c7300051c7300049c730, 0x4a0730004607300051e7300049e730, 0x526730005e4730005a473000520730, 0x5aa73000568730005e673000566730, 0x51aa300049aa300045aa30005ea730, 0x5a4a300051ea300049ea300045ea30, 0x5eaa3000568a3000526a30005e4a30, 0x55cb300051cb300049cb300045cb30, 0x520b30004a0b3000460b30005dcb30, 0x568b3000526b30005e4b30005a4b30, 0x51ec300049ec300045ec30005eab30, 0x5e0c3000560c30004a0c3000460c30, 0x568c3000526c30005e4c30005a4c30, 0x51cd300049cd300045cd30005eac30, 0x5e4d30005a4d30004a0d3000460d30, 0x45ee30005ead3000568d3000526d30, 0x526e30005e4e30005a4e300049ee30, 0x526f30005e4f30005eae3000568e30, 0x527030005e5030005a5030005eaf30, 0x5ed230005eb030005ab03000569030, 0x49aa380045aa38005eb33000569330, 0x49ea380045ea38005daa380051aa38, 0x45cb3800568a380055ea380051ea38, 0x460b380055cb380051cb380049cb38, 0x45ec3800568b3800520b38004a0b38, 0x4a0c3800460c380051ec380049ec38, 0x45cd3800568c38005a0c3800520c38, 0x4a0d3800460d380051cd380049cd38, 0x49ee380045ee3800568d3800520d38, 0x569038005a4f3800568e380051ee38, 0x5ed538005eb33800569338005ed238, 0x51aa40004daa400049aa400045aa40, 0x49ea400045ea40005daa400059aa40, 0x5dea400059ea400051ea40004dea40, 0x45cb40005eca40005e4a40005a4a40, 0x5dcb400051cb40004dcb400049cb40, 0x5e0b4000520b40004a0b4000460b40, 0x51ec400049ec400045ec40005ecb40, 0x5a0c4000520c40004a0c4000460c40, 0x45cd40005ecc40005a4c40005e0c40, 0x460d400059cd400051cd400049cd40, 0x5ecd40005e0d4000520d40004a0d40, 0x59ee400051ee400049ee400045ee40, 0x5ed240005e5040005a5040005ece40, 0x45aa48005ed540005eb34000569340, 0x45ea480051aa48004daa480049aa48, 0x5e4a48005a4a480051ea480049ea48, 0x5eaa48005aaa4800568a4800526a48, 0x55cb480051cb480049cb480045cb48, 0x520b48004e0b48004a0b4800460b48, 0x5e6b4800526b48005e4b48005a4b48, 0x49ec480045ec48005aab4800568b48, 0x460c480059ec480051ec48004dec48, 0x560c4800520c48004e0c48004a0c48, 0x5e6c4800526c48005e4c48005a4c48, 0x45cd48005eac48005aac4800568c48, 0x4a0d4800460d48004dcd480049cd48, 0x526d48005e4d48005a4d48004e0d48, 0x49ee480045ee48005ead4800568d48, 0x5e4e48005a4e480051ee48004dee48, 0x5aae4800568e48005e6e4800526e48, 0x526f48005e4f48005a4f48005eae48, 0x527048005e5048005a5048005eaf48, 0x569348005ed24800569048005e7048, 0x5e4d50005a4d50005ed548005eb348, 0x5aad5000568d50005e6d5000526d50, 0x5e4f50005a4f50005ecd50005ead50, 0x5aaf5000568f50005e6f5000526f50, 0x5ed550005eb35000569350005ed250, 0x566e5800526e58005e4e58005a4e58, 0x5eae58005aae5800568e58005e6e58, 0x527058005e5058005a5058005ece58, 0x5eb05800569058005e705800567058, 0x5ed558005eb35800569358005ed258, 0x566f6000526f60005e4f60005a4f60, 0x5a5060005ecf6000568f60005e6f60, 0x5e70600056706000527060005e5060, 0x5ed060005eb060005ab06000569060, 0x5ed560005eb36000569360005ed260, 0x566e6800526e68005e4e68005a4e68, 0x5eae68005aae6800568e68005e6e68, 0x56906800527068005e5068005a5068, 0x569368005ed268005eb068005ab068, 0x568f70005a4f70005ed568005eb368, 0x5eb37000569370005ed270005ecf70, 0x5ed28000569378005ed278005ed570, 0x9106201005ed580005eb38000569380, 0x99462010b9062010b1062010a906201, 0x99882010b9462010b1462010a946201, 0xb4e22010b9882010b1882010a988201, 0xa48830109c883010bd222010b522201, 0xa1ca301099ca301091ca3010ac88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010b4ca3010ac8a3010a48a301, 0xac8e3010a48e30109c8e3010bd0a301, 0x9a0c4010bd0e3010b50e3010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0x9c904010bd0c4010b50c4010b4cc401, 0xb5104010b4d04010ac904010a490401, 0xaa4e5010a24e50109a4e5010bd10401, 0xb50e5010b4ce5010ba4e5010b24e501, 0xac925010a49250109c925010bd0e501, 0x9a506010bd125010b5125010b4d2501, 0xba506010b2506010aa506010a250601, 0xb4d26010bd106010b5106010b4d0601, 0xa25070109a507010bd126010b512601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xb4d27010ac9270109c927010bd10701, 0xa49280109c928010bd127010b512701, 0xbd128010b5128010b4d28010ac92801, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x83c83110838831107b4831107308311, 0x828a3110728a3110628a31105a8a311, 0x730a31106b0a31106aca311062ca311, 0x73143110bad4311062d43110838a311, 0xbb5631106b16311083943110bb14311, 0x728c4110628c41105a8c4110b398311, 0x6acc411062cc4110aa8c4110828c411, 0x7b4c4110730c41106b0c41107acc411, 0x9ad4411062d4411083cc4110838c411, 0xab1441109b14411073144110aad4411, 0x6b164110ac144110ab9441108394411, 0xab5641109b564110ab1641109b16411, 0xab9841109b984110ab584110abd6411, 0xaad451109ad4511062d451109c1c411, 0xab1451109b14511073145110b2d4511, 0xb3945110ab945110bb145110b314511, 0x6b165110bc145110b4145110ac14511, 0xab5651109b565110b3165110ab16511, 0xb3585110ab585110abd65110b356511, 0x62d46110ac1c5110b3985110ab98511, 0xb314611073146110bad46110b2d4611, 0xbb946110b394611083946110bb14611, 0xb31661106b166110bc146110b414611, 0xbb566110b35661107b566110bb16611, 0xb3986110b3586110bbd66110b3d6611, 0x62d44190b41e6110b41c6110b3da611, 0x9314419073144190bad4419092d4419, 0xbb9441909394419083944190bb14419, 0x931641906b164190bc1441909414419, 0xbb564190935641907b564190bb16419, 0xbb58419093584190bbd6419093d6419, 0xb3da419093da4190bb9841909398419, 0x941e4190bc1c4190941c4190bbda419, 0x728e5190628e51905a8e5190bc1e419, 0x7ace51906ace519062ce5190828e519, 0x838e51907b4e5190730e51906b0e519, 0x92d4519062d45190a40e519083ce519, 0x9314519073145190bad45190b2d4519, 0xb39451909394519083945190b314519, 0xbc145190b414519094145190bb94519, 0x7b565190b3165190931651906b16519, 0x93585190b3d6519093d651909356519, 0x941c519093da5190b39851909398519, 0x9ad4719092d4719062d47190941e519, 0xbb1471909b14719073147190bad4719, 0xbb9471909b947190939471908394719, 0x931671906b167190bc1471909c14719, 0x935671907b567190bb1671909b16719, 0xbbd671909bd6719093d671909b56719, 0x93987190bb5871909b5871909358719, 0x9c1c7190bbda7190bb9871909b98719, 0xbc1e71909c1e7190941e7190bc1c719, 0x72906210629062105a906210a4a0719, 0x6ad0621062d06210aa9062108290621, 0x7b506210731062106b1062107ad0621, 0x62d46210bbd0621083d062108390621, 0x9b14621073146210aad462109ad4621, 0x9b94621083946210ab146210a314621, 0xa41462109c146210ab946210a394621, 0xa31662109b1662106b166210ac14621, 0xa35662109b5662107b566210ab16621, 0xa35862109b586210a3d662109bd6621, 0xa41c6210ab986210a39862109b98621, 0xaad4821092d4821062d48210a41e621, 0xbb148210ab148210931482107314821, 0x6b16821094148210ab9482108394821, 0x7b568210b3168210ab1682109316821, 0xab5882109358821093d682109356821, 0xab98821093988210bb588210b358821, 0x941e8210941c8210abda8210bb98821, 0x72927290629272905a927290a41e821, 0x7ad272906ad2729062d272908292729, 0x7b527290731272906b127290aad2729, 0x9ad4729062d4729083d272908392729, 0x9b14729073147290b2d47290aad4729, 0x9b94729083947290b3147290ab14729, 0xac1472909c147290b3947290ab94729, 0xab1672909b1672906b167290b414729, 0xb3567290ab5672907b567290b316729, 0x9b987290ab5872909b587290abd6729, 0x62d49290b41c7290b3987290ab98729, 0x73149290bad49290b2d49290aad4929, 0x83949290bb149290b3149290ab14929, 0xac149290bb949290b3949290ab94929, 0xbb169290b3169290ab1692906b16929, 0xa3d69290ab569290935692907b56929, 0xa3989290bbd69290b3d69290abd6929, 0xb3da9290bb989290b3989290ab98929, 0xbc1c9290b41c9290ac1c9290a41c929, 0x8292831072928310629283105a92831, 0x7ad283106ad2831062d28310aa92831, 0x7b528310731283106b128310aad2831, 0xbad4831062d4831083d283108392831, 0x83948310bb1483109b1483107314831, 0xb41483109c148310bb9483109b94831, 0xb31683109b1683106b168310bc14831, 0xb35683109b5683107b568310bb16831, 0xb39883109b588310bbd68310bb56831, 0xbbda8310b3da8310a3da83109bda831, 0x9ad4931062d49310bc1c83109c1c831, 0xa31493109b14931073149310aad4931, 0xab9493109b94931083949310ab14931, 0x6b169310ac149310a41493109c14931, 0x7b569310ab169310a31693109b16931, 0x9bd69310ab569310a35693109b56931, 0xab5893109b589310abd69310a3d6931, 0xabda9310ab989310a39893109b98931, 0xa41e9310ac1c9310a41c93109c1c931, 0x8292839072928390629283905a92839, 0xb2d283907ad283906ad2839062d2839, 0x839283907b528390731283906b12839, 0xaad483909ad4839062d4839083d2839, 0x9b948390839483909b1483907314839, 0xbc148390ac1483909c148390ab94839, 0xbb168390ab1683909b1683906b16839, 0xab568390a35683909b5683907b56839, 0xb3588390ab5883909b5883909bd6839, 0x9bda8390ab9883909b988390bb58839, 0x9c1e8390ac1c8390a41c83909c1c839, 0xbad49390aad493909ad4939062d4939, 0xbb149390ab1493909b1493907314939, 0xbb949390ab9493909b9493908394939, 0x9b1693906b169390bc1493909c14939, 0x9b5693907b569390bb169390ab16939, 0x9b5893909bd69390bb569390ab56939, 0xabda9390bb989390bb589390ab58939, 0xac1e9390bc1c93909c1c9390bbda939, 0x73149410aad4941062d49410bc1e939, 0xbb949410ab94941083949410ab14941, 0xab5694107b5694106b169410ac14941, 0xb3989410ab989410ab589410abd6941, 0x410820ac1e9410b41c9410abda941, 0x69082000610820005908200049082, 0x6b882000638820005b8820004b882, 0x4a102000421020005c08200054082, 0x6a102000621020005a10200052102, 0x6b902000639020005b9020004b902, 0x651020005c102000541020004c102, 0x532020004b202000432020006d102, 0x4ba020006b202000632020005b202, 0x542020006ba0200063a020005ba02, 0x4bb020006d202000652020005c202, 0x543020006bb0200063b020005bb02, 0x6d3020006530200064b020005c302, 0x64b820005c382000543820004c382, 0x5190a0004990a0004190a00065382, 0x4c10a0006990a0006190a0005990a, 0x6d10a0006510a0005c10a0005410a, 0x5a98a0005298a0004a98a0004298a, 0x5418a0004c18a0006a98a0006298a, 0x6d18a0006518a0006498a0005c18a, 0x6528a0005c28a0005428a0004c28a, 0x5c38a0005438a0004c38a0006d28a, 0x4b9920006d38a0006538a00064b8a, 0x4c1920006b992000639920005b992, 0x65192000649920005c19200054192, 0x64a12000542120004c2120006d192, 0x543920004c3920006d21200065212, 0x6d3920006539200064b920005c392, 0x4c29a0006ba9a00063a9a0005ba9a, 0x4c39a0006d29a0006529a0005429a, 0x6539a00064b9a0005c39a0005439a, 0x6532200064b22000543220006d39a, 0x5c3a2000543a20004c3a20006d322, 0x63b2a0006d3a2000653a200064ba2, 0x64b2a0005c32a0004c32a0006bb2a, 0x543aa0004c3aa0006d32a0006532a, 0x6d3aa000653aa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0xc000000040006d3b2000653b2, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xdc000000cc000000bc000000a4, 0xffc00000ff4000000f4000000e4, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x1074000010640000105c00001054, 0x10a40000108c000010840000107c, 0x10e4000010dc000010c4000010b4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x1164000011540000114c00001144, 0x23d0000031d000000ee0000015d, 0x2b5000001d6000003fd]
private def sub_c_0_0 : List Nat := [0xdb80036d2e9db60036c70bdbbb680070cdb3b636e6d8001c336ced8db7b600070cdb1b6b6c800e13b5f6c6d9db000384ed7db1b600070b5b0b600070b590b200070d65acb4006d7e1a65ccb800e13b5f6b800e13c348a114, 0x3fc7f8006d7e18534a6800dcebe077a6c5912d8848d1dbb52acbb2de2000384eda1d7b7400709db234468800e13c3484909001c276d0ef1de0036d2f85f00036cf0b4d89b0006d7e165e8bd000e19b69012020017e6f76db, 0x120240001901e03c006ec03003f746ea01e00384920240003866da408810006e7dd1bab76711db880877af8be27fb6ecb6db800373ac85b1b7101710e22000bd26cdcebe38814d3fc78682710001c336c9e13c2003866da, 0x12c32a55e1404c400000f012989642ccbc77cc8a2fd1ff656728d161800384eda1fe3fc006da5fabf40070b598b30006d9e1698931000db4c400d800db4c300c0000360440880001e0240881cdd1bc7756efdda044006e7, 0x96ccb76ee32e28000b217e34153789800dafc34d01a0001b5f8597e2fc0036bf0c2c8590001732a262aa5712001b5f8698a3140036bf0c2a2544006d7e165ccb980002203c04edb03006d8832d6638cb88800e1acc598800, 0x458003866da42a85400709e1a4288500054aa3a84715001b654728e001b6552aa500004404afd01ebe389f14590b32f65f3a9a65c8a6dd3e54365c1ece28003866d93d87b00070cdb27c8f90000220257e80f5f03bd0154a, 0xe2803c04f164183eb8bde14c4b22cacb81a3c580001101e0248532da995f16426c46171a5b0d1e2e0038623046000384eda1f43e80070cdb48310600002203c04b10214cb6f1e325909b10ad97af8345164b6e2c0038622c, 0xa9b8555121532f4378d000013c4808f11e29c578b6dd01e8307d717970b216c54abcc78f8c508e32001512a54fcc81a634fb8dc600070d69ed3c0070d698d300070d640c80006d94fc9f8006d9544a880070cdb278cf1800, 0xdafc30ad15a00004404f17663c72a5202e3200388809e2404407f14e2bc5b6ef19e35c708571796c8b38b800e220278901101f528f1d08e37c638e000b3779934f1b001b6785a694d200004f12023c578980f4c4b2166508, 0x1aaf546ac74baa0006dcdcfba3756ec4043bd7c710e34534ff1e14452eeb371c40953c08b2d662bf6f62732fd4178d000db3c2d39a73001c2786912e3800386222444003738ef405b72abcb64084249071997656b8d000, 0x7ed06b6c41a001aaf876d87b0521ebbe6303b60006abe1c60cef3e77ae5236c000d53c3f71ee5d5800355f0ed53b8b54800d57c3b54ee1d5200354f0edc1aac006dae17aa76fea9001b6b85ed8dbdaa4006a8d4faa5d36a7, 0x303061f310283000355f0e7b0fd5fa3d7205b78006abe1d069f43d930677a0cbe77e8f5c8141900106b6f41a001aaf6f6dfdc06020c3e6207b78006abe1cfd1eb903dc000355f0e7eaf6082edf001aae0cbe720bb780070e, 0xd57c39e43c8001aaf873d97a239791000e14f51ea8cfe42003876ab7afc800070a7a9c7c0070e7ebc780070ed56f638e800d56f9f71000d56f6b70800409a9f5620583306800418dcd064006abe1d069ecbe8832fd5ec6de, 0xe4e003876ab7aefb072f2582646a053ca7ee41b93000e15c3b55f0f7ae521ec149e42fb3913f47aaf5023be77b8facb5f234eeb9c243fce486a58e40ce4a003876ab7aefb1fb9e0796f4c73724001c3de427708cf4f91800, 0xe1cf21ebbf47d83993d3cb7be240477273f300b94000e1e868fb3f0e4e00038904797c980070ad57c39e43d7e42fb3913f47aaf50a41497b1c960988f235c98f03cb0dfc9c48725001aaf87bf082fc8ded6d83ecff20396b, 0x7a8f5423bd77e1ca0383f983a5af952e77b8fa0a472b001c3de416b7f669f9510483ab953b846839001e9a1f30b05795000e55075ef8712daf2f95000790b942340079e97b95000d57c39e43d7e4cfd39406f7a7ca4006ab, 0x7afca39486f7e105f918487b4fa2099f65d023e03c1b4b8865fff28000f2de98e6e520038570ed56f5f90bece44f5394413236241e5f28001c3b856ab7a8f5423f217afca5f872be50f343814883af9f91f28001c3b856ab, 0xdcdab1f0f2b7b3cb0814087e8390ef1df7e6f2c7372d001c3b55be27b2f5df0169e5800355f0ee1f063736ac7c252082bd77ec77de5bd32949dc74bde8144708f40782e88795800e15c39e46abe1fc8792bcd7d8fd1eabd4, 0x2d0fd9fd730301cc4006abe1ef21f09687c0525f5a7708dcbde9982e6000387bc8d56b953b8467a6f3cb53e07f4ffc819a683703110f2f001aaf87418dcdab1ecbe24b85adf03d8dbc408efc08796f4c7372e001aaf87418, 0x306fad3b84630af4f99800e1daadeb94929069c8d421e64fe8fbf33e68474d43ca84200387c208209db9a00079011446c20e6600385ed9e1e11c153d0e64003853c87d705172870842f5046c21001aaf873d8831b9b561df, 0x7aef80b421b7b1b7e04423238fd8fb88d82277df9abce66003856abe1cf23878cee5d063736ac7ac520a4bd8797cc5fa6e0436fda011a735223799c11824af399800e1daaf87bc8dbcf5dfa418dcdab0a41497c25ae10bfc, 0xdcdab0d2bd7dbcfd08111a7c2f88b5f2e000f2355f0e0dd063736ac08a33b96f2ee67cd5ebbe02d09710dedf7f904dfb181e5a0038570ee5cf58a4149797cc5fa6e00e1029e80e5e6a00355f0e791c3e0c6e6d5833b97733, 0x822af1fa800e1c7e8b5c0a7ea879fa800e15aaf873d6e6a468a41497b0f2f9b3f4dc01c2053d01cbcdc0070ee1f060ef1a67ecc7e0bc0c4efcd8006abe1d063736ac7aef80b46df7edcb8efc0a796f4c74f35001c3b55c18, 0x23269212f2cdbfcb4006abe1cf23878ce0dd06373045d59cb5fabe1e56f65f172c23240a01bf411a77dfebcb7a69788da777fcfd4006abe1cf2387f2d0dd063736ac19dcddecbe2e59cb8b5a1e7eaf636f42523277c46bd3, 0xd59cb60142363a86dfb4257c300cb491c7c5cb40070ed57063736ace5bce1e5bcf3be5a9fb3d97c08788d404e5a003876ab831b9b567377b2f8b9721e84bce000735293cdc006ab831b9b563e1807cb796800831b9b5636c, 0xe1daaf908ce12505a05845094af1ed4187d0f4cfac06e66db48d40c7aef990d1827fc2480070fdb5c32059f584d01413f33000f2355f0e7ea33a0c6e608bab20b08de5af5dfa10263af85fb425e67cbb96800e1daae0c6e6, 0x79200355bc87eaf6822c1611af260202b05600015a1e056003853c8d57c39eb8457ea339eb40a82a0ac381027a0f607296b7b20ac0070bdb3c3df641b0560ac006abe1cf5db6092234f25f11a82d6fddec102792001e470f, 0x79ef24006abe1dc3dfa82b792db5b61a5124f65e891a7c086cb43d81cf0495e2be81a0ac003c8d57c3815bf57b41160b08d19d0112e21e7c102a0a9fa792f6081148836f64c0bc9001aaf871de348f64a4bcb79e698fe412, 0x7adce1ec9de3bef61e9abc57d03438027204f339c800d56f20673c97a669a0621a7fcf3cc1149294f99f4845e70001e46abe1c0af96bf519cdb5b61a5124f65e891a792f4e0940c1ce869ec3fe2d0609edf33001c3cfb0e9, 0xd57c3b6c3d77ea33b99f2463a40a053d86d8248b5bcde72001e470ed56f5dfa8ce234526053cb63a781fbf33001c29e43f519cf5b99f398148783931d7f8f35e8ed83021160ded8000f23856abe1dc3f6d70c057cb5fa8ce, 0x63a409ec3dc307055eeb6d6d85b60382b000f23856dae19aaf8770fe5afd4673d6057b61ebf39e743955f3d97a7c90f0027204fbdec1f52d6f75e684a4f2ffc138007a0fb03873a000f23850ce7adce5e8bee0e5ce4003c8, 0x799ce79c3da08b05846c036d90112ebcf2943a5f4bd3304699ff739001c2b55f0ee1ef59ecf2c3be694b4bd382af34fb27d0930079c800d57c39ec3e13bdce1eced8000f23856abe1c09dfa8ce7acf5f9d0e557cf65e9f24, 0xf2355f0e04fcb5fa8ce057b639cf3b7a677dec948e700ac006ab791ce796827057b61faf3820af69f004582d06c46c036d9056022e75cc97600f38001c3d5e2be81bcec0070ad56f2396827057b61fa8ce7acc7438102, 0x7ac09c15ed8e70c760536d6d8694494077afccde69022daf85e99f604e001e470ae1daaf878ce7ac0af6c0277ebc90d29df3bd029e5bd37b01c95e10579afbe05c0d2d25b0733e0798f8cfb08f23f01f9c0007a2fb8396d8, 0xe48fbc8131d578f62051a934f03049412208f3cb6a1a43af35ed3e180508415800e15c3de40ce7adb6013bf5796f4d5e3ef816234d440a63b02209f241cc605fe41f43c5a4b60457990002382b000f238570ed57c3dfa8ce, 0xe15aaf8702b7ea339eb3d7e743955f2bd7b3c918e9027b0249ee18382a6a4d3c12124003853c8e1daadeb8ce7ea0adeb73a1caf67921027b009d0d96b7f4f753c892000f238570fe1daac13f2d7ea339eb6d805677cf03d7, 0x19cf583831d12477dec827e70f60813cc2d4f3ca5733304ffa0091e5cd0579c000791c3b559df7b233b9c149290f3dee16a300feb9c000791c3b559df7b2339e616a79e52b999823010079c000d56f21f33e908bccc003c8, 0x7fc6ab9c800791c2b876ab12409f9c4133040ae042793bef6472bf584dcb4673d679e5a9e63e008e869f5c1720adba0af2d000f23856abe1c248efbd904e339eb070e7086dfd3cc304524a43d87d66039c000791c2b55f0e, 0xe1e339eb3f505609de5bd35783a55f73b7df02decf3a63a6a0ef4157b0610c0a7d204fa79611f3ecff813800d57c38158277ea248efbd9e7102209c261ca9e4c172d295ce4b51f87fcff08f027001aaf87be07c67d52dbef, 0x5d0003876ab7b277f91bda830fa0c0ae87ff06d0c892001c2b876abe1ef21ec827e42f34b49df7aaf53963dbd5860423be8dcdc9c15a7708cf4c15800e1409deabd40e0ffa00a1e82adb5b740584c86415800791c2b55f0e, 0x1ccf49e5bdf2d81bf93c0582f009b5f2d001c2b876ab04ef6790bcd056f55ea0702d2249fa9df11e695744154bdc9d1021e82f00e0336be5a00387bc82d277cc0bfa5d0979ff9847a4af13b3d37e106037bf5000f7dff11b, 0xdcdab0ef1df4bdce0479a582a8810f417807019b5bf5001c2b876abe1e979ec0277aaf50384088470147236b7e705d5e2207a5054d4738001c3b55f0ae1ef2013bd57a81c1ecf2179a5a44902b3bcf60eff2d810391f9abc, 0x82611e00c0030ab95f40920002408dbcf3f00020ac0a4f89e4fc1fb7fe2480070ad57c3813bd57a81c390bd979a77cef1697b00ac493f57beba2040e41ccfcc15800e15c3b558277b3c85e682b7aaf5038169124fd5f472d, 0x290c71f3beb838b95fa800e15c3f55f0ee42f55ea3d77e8fb39172579bca0f016d7a4fdd5e31c125032079f81c904dec0472d6f7049000e1dc2b558277aa0af9d3d7e42f35ecbd40e0fc2061e03525b5fbbd21248790f9f8, 0x5cadb9f54101d1c940070ad57c3dea3d50e0780d4bd2795055fe1032dafa1e7a7623f071fea1fe4a003853d47aa1c20a72163c1c4823cf7ea780b6f257a4f29e6c0a1d0fd4006abe1c69cb6bd879a52392800e1daadecbf6, 0x3f1024b6abd79b02881f25001cb607abd81440d0e3cde700003890443af3f96800e43c88d4f2563d05605279e4a003853d57a811dfaf25819ca00070ae1daadea3d508fc843841483a23d73848e4af65e8948206395f3c15, 0x1c2b55bd47aa1c1fac1d81905047f28e4a52081be7814b979a3ea3543a1e9738001c2b55f0e7a8f5438721e45c960631e0e241396bcf2daf34a40e57b1028d391a828fe823f25001c2b90f227a8f54381a9e4bce1fd08f, 0x1c2b55f0fe51c9790bd4234feb96c0c352db9e8c10e683a1ed3ce3eaf680070ae1daaf947257a8f54384147ea23e06738352db9ecf34290f9df3800e15aaf877287a8f543841411efe9fac1de43ce1ecbcd30a8720af38, 0x3bfc80491f87b4003853d47aa1c390f287cef68fc10382b0293dc0981e23f96bfa3f000355f0e7b2f34b6bf53f0feb96a1c81f0560527b3f0002063fe63c6160abf5001c2b55f0ee42f51ed3d979a6a4b6c0c0e2411e7bda, 0x7aa11c1588f844241b6bcb7a652874bce795b60b61817f9cf000728e5c09de9f1e3c1ce1fc728000f2037738000f206772e001c7ded3f07a6fcdf3871e3db7a09f2e057c9794000e1daadec6df1cf02b928007901bdf3800, 0x7a6fc037c18dcdcf40070ad57c3813bd47aa11c159de302f6082c152390888f36e7bf0152df3e001c2b55bc8e1dc3c158277aaf5038721292521e5bd87d6778c03d17f4394484170df061fb31f8370353b73d001c2813bd4, 0xe7c778c09697b0ff08e422e7edb9f9c11579d00004138109e0fbbfbe7e003853c8e1c09dea3d50e104c23c08057c85e8abe57af4df83f30de5a1fb3dc20bcf80070ad56f2013bd57a81c390f3d7b6f835673c811cf9e8abe, 0x3546988f41d84cb990e3fce88001eb0cfe86003853c87aaf58673d6001c3b55bd9e84003a0f2e04ef4f8f1e0e70fe3a0800e51c7ded3f07a6f9c2471edbdcf3a0800e79d039e000e15aaf8770fe7a0ac13bd57a81c209847, 0xe88fe7a3000e3afb78f744e8a1b8f074229039f903d17ddc87a1873e5cf320596a354f3dff14a305ccfa2000790f49f786e0dc00387abce8a001f6f1de83d08a40e7e40f45f7721e861cf973cc7f05a9e794a20fcce06182, 0xe9dd3c003d608fd38004147f687ba6800e84fa0ef184e40fdc8274c001d1ba531ce84fa1fc41c309d2c006ab7d0fa000744e8dd1fa431ce93d15fc40a7dd02cd474a000f9c83bcbe92001fcbd37cfd200071d7da39fa3800, 0xe4fd4a061a6eae003866d9e1e097ab000e71d5213f55000f2046f54000fa20abfcea10637082743c4178f892e9cf9a099497cbd4793f5281869ba9800e1e7dba90007f905510751001aadf33e600087081f4fea0001e63db, 0x7e0f2c37f5b00009e0541584a3a39c41c81c9efad00079cf7bac759000f2022f58000f583975700107df4418ea7d578ff4e7cdc84a4757e3bd4c003e882aff3a841f831b8604f55e3e24ba71de7cd04de8948293d59f2f51, 0x4ec521febde23a3a20510320d06fae40c0def3d103fc5ceb99f5f5c001c3b55f0f7ac9d9febde23a3a20510320d06ca43d8eb86a8393f7838603ae000e1daaf879487b09d9febde6dc6a8743d1814778819067efd70003c8, 0xec4001eb761ec2000c1f60ec200024a7b7a3d80003d60e1d7c0072012440faf000eb252b97027eb0f2de7bfde89d53ad106839d74c016a7ffd680075920d07390103dc106fae73281dd74003d6e65cc80070f7905255e75b, 0xece00387a774ee00370be6ea4525e7f66000f2fb2f1e7f2f9fb28003bdd85e8bfc4407f1f8765001c3d3b764001d6b8ff4eeb241b90c1b7ffd7d8f21cebaff3b1bf97e1d87a2c0eeba003a21dfec3d8a07763001d09e88e8, 0xe6d074c073382640fb5000e5dd0bb3f38831da7ac1060e6f79e896e1d2f3fb5000e1cfdbb4800e5dd17a240b81c6abb3f68dc3d49e7bfe29260b90767001d620e180e65da0007458166ab97766eb09de0dbfe82e5b9ffa1d, 0x3f8003b57457a5d0b90bd11d2f7cb73ce57dc7c8376963905cd541034cdb7901f62907f0003d63ec7d80070ee1efd95e4154faf7df59f63f9d820240981c23d8e41082edacfb000e85d17a276a0dcfbe0c769dc09dc8331f, 0x7bfd8faf90581b04f8e8223bcf47912bd57cf6e0916a120f2c11000dafc341102200102df7c0eec7d8c003dfeca77fb19fc354ff206220ec6003a176ae42f4474abee8af4b8fbdf2dcf38fe40b81dcecd511d1cf05cfb31e, 0x4bdc75104077ca778d309020ef45f83c963a00355be1440003ad721eb25288375e044f6c82c1cec8b95f7c0e83af7c73a207a2ff0c2022001c75ee3eb2d0b97919827fef6c0075aebdd6483721e3e52ba775dec8b95f7c0b, 0x80087fb18002da77cf075704fd10b59a735301fae800e40248fc3d2e8bd5c003fc82bd378ff4ee42c7604f53ea00890fa5e84f06e03b6bec90920686e57a5b1e8abd000ff20af4dea609faba1e63bc7c4974e05704c11105, 0x3c1d5f977207ba5b5e7f5d7ebd14733f17ea000ef9e0eafcb9ee96d79efa3ac76304fc820af657ee4110e3f581e46f993fa7ea0018fa1f819d65fe91feca000ef9e0eae09fa272082869dfe4152d65b5ee401290fa172c1c, 0xe1e7d7b6000e84fd5e5bd3e4fd160386e23e5b1ef76b000f202288d7fb0590ff65000c75fe415e9bc7fa72bde84fd7aea1c63dd3dfd428236241e5abd000ff20af4dea7c8f8ff4e63a24a099de2d2fe7a7f515d1d74001df, 0xeda00024bfc82bd4390873e5d05a0df5430107f9075a292979e7f6d000f582484900009f9771de3dd11f6bf91c8c71e9bcbe8a41206f6b000c7604bfc82bd37a9abde5dd63b2c24807ce213f6bea1d6a0df6c4f10355e800, 0x815c7faff693edd6cfc3f8001c7d5e88f7f8971fd74e82a878b5f637f3c8fa8b1f63cf7dff3f884c47cb63ce63a001eb08f11e0020abfce9bd4d8ec0957a7ebb6f217a25afa23f9ebac795e8004b9d3fac76b2d7d09e8f6d, 0xedd05d0d76f001aadf076e000f2fa009011f08bb68005cbd4f919827fef3cb575d000f2023753001d6bac8228143a1e914ae8fd35ed9de1cfda60731c83b03d3bf47001c80a494812440e054151cafe0f0183e46fafa6800, 0x43dc85e89fae8ef3bb110681c4180021fed903ba3800e3eaf447bfc4b8feba741543dc858ef427a2f6cfd1fb43f0398e800eb5d641140a1d0f4b8f94ae8fd7c493db29039faebdfeda5abb7c0582223ded8003be5a8d5769, 0xea4c75f2948ede0039771fea6121f331d000f204708e000fa20c415ea2f9c83bcf43c0015ef1f11f055fe25c43cfeba731ddc3061f46e2290418b5f637f3c9fb790779e418007477f2f9fb7800e410678f6ac2d1dbba3800, 0x7bfd4fa480020caf78f88fe43055fe6e1830fa20ff5e43ddc0a494a7ccf39e574e4bc5b200bd1305d250f000e4fd25f80e9792f95ef94863bd240076fee0f2de7bd12dbdc00076f792f3e0625d4bcdae02f7000023a06417, 0x11e4190f21fe84fd791f71ea2c7a00c13e9c418003f082fd15e916c79ddc5efbcb4bbd4847402ee2003a291f80b040b48e6e41dc40021e82aff01121f4bdd2483f7143e0039094a7945b1e88e93f6fc20640b355dc4003cf, 0x79fd308e10743d02873a7c81c87c003fc82a4181572eea241de7a1e00009f977427d0fd7ac723796f4fa282a82efe4ef720e5246e083f123e5b1ef02a000c7d8f40e8390360d82a05400387ed9e160a81500057b055fe71f, 0xee8001f640834ddcc003fe82e86bb900004fc7faf8923bfb601598282669ba63e629046b8eee220dd87a8f4c00077e0988f34d0493ef3b82ec718ff69ea20013bae581906d8e74c000f5b6c6d8001d2f70c14638f9d0d41c, 0xdc29ddf79fc04fb638fabeebfcea0416a235db9f78007adceb9d000ea5b853bf453be780d4f207df05ca4221441dd5f7800eb3c80a491a23aff602f58ec8b978f892820f7faff2d3ee7e607f750002488f77334c4193cc13, 0xe43c7f9111a811cd396b6e81905d3bf77000520a4bebeec001f7f52dc29dfa2f20edc7e7bb77743b075fcc17300db9b6f347f20020440d6d8db61431c63fda7bb80004fd036c71f6da3a7afc17797cedf3b1fed3dd800752, 0x7b240ca44137c2469fe1faecaf45ea0cf7f2001fcbef234697903ef000fbfa96e14efde3b73fa293ddba73cbe3fcb9f7800ea5b853bf453f30420436e43b05fbc0007dfd4b70a777f25248d776797cbb8ff4e7f5dddfc800, 0x7cf067b4872d59b7e019680e4001eb0720e4003876abe14fd9ecee0dbf063736ac301d81fcbe02d0f84738727a2ff067f657a81c8006abe1db7c393d13bcfd1eb9030e4003853c812233c393d40e623613872001c3b55f0a, 0x7a6fc3a072e7ce877a3f1f83308e09eac11dd391042223833c00029edc96e02be323a33c0072063af4cb51827f41c8003ef6d8469b6c12e41030d2872829089fdb1de6af4c1496aedc0a40070cdb40a414800e41d3cb53d3, 0x4fc7faf89205641791f407c039dfcbf3639cedf980082efe5fc80034c241b6bf079702874bf900009f8ff5f125b62051a57c000013f1febe248159dfdb1d33b977334ddd072c137be9e4679067ae00014befe401c86796a, 0x8270202427a7a6f5c0072304fc7faf892057b99f314829246b8ef5b20c7793eed8dcc00391827e3fd7c4902be9c123713cb7a641474be0dcc001ebf2704fc7faf892057d03b973c5d0f7c483e67a6fcc749dedb10480071d, 0xeca003a2abe7e3d1c00027e88614c1f76829076001a72d7029e6b1f0950739a80030b0079a96de42129f14004b7000006ab7c4f88006abe1cf65e696de6a0039031d3bc609e7f427cc52972be982400013f1febef5e096e6, 0xf4df83e7ef4001ebf44e6a86ba925b819de39007234dde400400290527713dcebaf6fbaf7800104a00148293b8ba4f35001d09fa9de3c060fabc00e6bd9600000e40780c2f477b5d041396beecf89e6eac0950660e738, 0xe40f98d227a5ce00391f7a7aeb9df474a4f5023bdbcb792527901de300f45f7414dc5c858f11c798ff13d00004fd1b973cb7a6524a50e9e41cccd21de300f460ef43ef8f310e3cc001022099824f4fc3be000e5c1238ff7b, 0x301dd90f800e401c8d307200105370ee2e9687e0ef79ef5d14372e7290467a13e84f46121031e826fe825f7d096003a13e879a6a13ea1c815df40072383cf99fd413e8bd9b94f427d1040d427dea902b90a1c79ac78006e1, 0x639073ac7645cbc8605c0e5cfc80ef7427a239dee3eb2d052874f39ef41c80041ceb1c8572f76e84f3573ae700077a0e758e3e24b952e700012e0ea77e46b96067358381cb9c27a3f02483900080087cb51a67f49e800182, 0x3bdca80070e7e81c80004b0e4b9fa274663c86bb977a7bfd179504b0001bb8ebede8dd298e742816390d411fe40878c09847d3ca800779e46c780071de88fb7a374ae90c71f3f2ce8a391e5ae70003908240d1c800025872, 0x970675671e831053957235cbcd79cc1cef088795000833ab20c72ae92fad3cbcbe73dda0072a001c83b716ae720039771fe4223c38c088261c8ef3d14f3d088311c4f20020ceace55c83961de20fda795000eec413a1072, 0x7d7dd8a5774edcf8dff25b7c600013f1febe24815f4cea660a0cf69e63cdf5672fe5e00013f1febe24b91f3de54001026a7e3cb9d02a7a00012e0c419e3dab39541d4efc8e06735e729eba476330a12c00742dc1da7a4000, 0x82a0ab73000e3a09df1f1fe9dd7e0989205677b6c737dcdcf4b4220d58f5e0cbe3001c8f73418dcc000ef74e826690d373757a46814bfe825cdc0074ee5fd479b8007add839780004fc7faf8923bdb6015ee27b85a39572f, 0xe47d14733fe5d0dba080e4001b9372c197afd11f6f46e82c71f3f451c8f2c72000e41d3cb4f4b000f75e6849e7a00387ee5dca00387ee4dc8003a171d7c677825f20307001f43dde47b99ff2e834edba04c20e65cdc00106, 0x2d297201a79e8a3993bbf1820ff8b611f7bc47c00742e83003bd3f07a69e53c8001c9aa770f49e59d088c91b5d101d3bee3e8246c007427c45af71800e1faa771ea9001d0b726e5832f5c25f3de96390c1c007d1b9bbd749, 0x7a3d8474c0f81cc73a5800e3a77ba16e57f45a1106ac833deb93be529252874f337a3c8772800e3a77ba13e3349b9014ee5dca001b691a7fcf9b91ee50010513cee40010255ef614f20039b91b1c9aa770f497c5cb3a1402, 0x11fc7f9c758eb50592f7548089e4003e3e3a778c0742825d3dfd11a349b9209000e3a603729dee84f8cb51687ca880a4eac825065ff760824003a27203bdd0ba79802d4f99eff4b23dd8000720300778a57337d3c8483764, 0x7c2f60a486f638f3e0b25e041de10e9f811b0120111aef2003876ab7b106dfb980304fafbc0007e1d6d0e872ec600370f20293d24a46e5ebc2488340a306395fc760001b879c758eb50592f754809b94006e1293d248d279, 0xf584889100033ca471d2920a5f7ee14405a3baf632ddd5c13f7d81f030fb9a90e6dbb9a768ed3ce3b1800207dcc8d1a96ddc8a137210e61cc006e12925238ea202d1d8cb7757eb0877bc872efa003876abe19b5de4148, 0x19c09de7a2143b05846c2484b009b604800040fb48e5292520241f6eb6080fc3cfe5c08000149290468243eb7bfd38b73fa797ddf970480009df91846040120006d7e1808010000790f3def8ce08c1220c4130de7e1f8046, 0x401bba2f62ec81bcfdbca7d503207f38e5f059fe36e04000387bc8e14f593b1492901bf91bcb7befac672217a811c38c1b0de00387eabe1c520fabe14ecaf1ec779090fd0ef7317edcdb9841b3001bc003c8ef2524819f8, 0x80052209149dc2883a486f0e5d23701e0307d5e0a88deb0fbc10775850120240003525b5fe08d00052770f4929088025c124f3d83b18207f50279906f001c80489a7e44f45f63d004008000720eea08010000207da7a1948, 0x5cdc7f7372eed66a3949de7e233800742e8277b90400ef4fc1e9872e5c1c78f871001d0b9b8e4d53b879674923647c677413bd003bd3f00e441067000dc3d247327719cff9b58ce00104204745204410243f019c00025f44, 0x19c40813f6beb012c8d902001d09f4183236000a4071e8a33ba17211ccf49e6984dcc5b0d440b205c7ba331c204000b59a780c408000e62903980010205624873000e8433838f45ea5b87963e24ba5b52f72a7faffc25f4e, 0x2d5d76023cb11cf9e0b822001ab12df52832089edbd743502a0ac0f4f61bc000ce04096dfebde23a0a4000cf290f8c25c120521bfb191f0e5d22010202d7024100007ad084b5800440523b76e1ec647203f4923c47c00148, 0xed3c80ef1f50003381486fdcbc7cb584b7c7d7c8294812502b9cf7ae463a7b696b0000a46706f04497a023fc5cdd8209148e72fa79194a796f9c474172d6000670290def781175a7b652a054151d0b98c1bd27ffda7a6a5d, 0xec1d20b5800e4009c259807cc08bac0290003381174929252b903e93bc600259f5db0f5c74f6eef45a39ac01044000670290de0892f3fc8085acfa84bdc8b98c1f48824690a43fa8270839ca1d6d7c8e0b822000f8c82948, 0x11d01037800e4077ba114a1d2479e8c0ae4241f99c1d30041c0031c63fda4fd8002d7048a46ac832f5fa576181247037f4be921bc0016b5cdc80a471d04460fac764eeef4ba696b000b9ba7bfa2905248d71d825d2437983, 0x205c80ef742053c7f90bd11ce1bcfa905ebef5f70f6e044b94b411f20c41fbd73ee76fe4fd86f001d44b52e630500483800205c80ef742053c85e88e7097027a7980238f98830225ca1bd3e40e3f705e079073f9d25e5a5d, 0x1b5cd59ab001b5f8698730e0036bf0b2e05c00071adce7f9111fb215786a7b204ec0036e5660405ae5dcde2407ec003e31e43d35416b001c276d0f21e40020d6e10969e837c12e40880116e3eb0524b5f4920c08010000, 0x12534b8187357c4b89f11e2ecc48c7194c4b2166279e2b4213f2a2b2bb765cce542a3e88a50da985793d000023c4c078095f0bf5886dd973394f90de229436a615e4f20036bf0c2bc57800709db23786f000e13c348c118, 0x4293e0efe3606d046db254af1734e5a9e5f939a2ca0ac7cf0be10008c0954ca63e000952db9cab980070b5b6b6c00709250af0007092544a80070cdb482104000e13b6469a7c0009db739fb21553ea53203f60000880f, 0x410f852fabfa0553ca8be1001c2d5fabf001b6785a5f4be001f0ad8038f84006e8dd5bb376eef5783bd3e10a5909b0bd71bdb68200c504a9e7851631f7c5bc40e01c000f887920498ef8800531bdc5d5f1000dafc2cba975, 0xe33b75020f296e070006d7e1a644c8800dcfba3756ec57842af36dbbc261c8481c9700700015a4109da843e2001c336c9ea4ec0036e6e7dd1bab76276aae810100114f45acfd95ae32425904de7c27ec000ef4f842b8dedb, 0xe3e12393149e9afc3a4bef8080038f2e780800068edda05008007117e3799ff8000220259880f65a8b11857c7e2001020f297b2dc903ea0000736e71c64064675f191e4fa0006e7dd1bab761fb459c6b6e10a038c80c8de1, 0x125c80a4f1d20d028c18e57f0fe00016b09704b9071d809ab20cea7045d93ac2e5125dc879eaa61503a05f616dc41a03800809ab20cea90dfd13a57271c8390003c80ae15c0004bdc301037822824883b2758e4024b71bd2, 0xe643db740535302e134274ba3947998fabbaa9963a553b9128fa35d5200387a9d53a002053ee3526a40016b097c760391b825c82026ac833a9f8f892e9c3cf5530a7f046a0f345817d1610f7a848000fc0928420020975e, 0xe5dce0a4bcf7968692df5281f033b088dd53b91fe41583e63d2e9031ebd5202bec816d1c72f22d54a7625c4fa434ac5001c0005ac7271d09701356419825c820391b293093973cf435d4a07f6181896de5f38041a9f5411a, 0x7d00036ca89512003739e34f87fb6ecb63f600373f1a3f6544f181c29a7f8f0d02038003739fb2a3c68f1be2dd1bab7622cdb8071f43ead51a9d3d3ff805378b584b04154aada6c2f5013564190ae3938ec1280f0939011b, 0x45086ba940f819d8446bff21edba1389131e1dd954589420007271d0970135641923704b90149e5cf3d0d75281fd8606738d4fb920ac1f0ee40faa34690afb2058d753baa9ff8007ac1dc3b800d57c3a50bea000810794ba, 0xd52002f0b2d66385695800bddb9d3e4a10405ae6f109bc378d96ca1001b9d3e1e37d0046f9a151ffa9f54289aaf2e8f096ba0812e020e42bc65f5671d82501ef1d53aab0679011b213090d005760c527977387d4f2de7efd]
private def sub_c_0_1 : List Nat := [0x833c808dd55292cb4cbd4e849cbb9c3cf435d4a066dc234dba05c2684e3ccc7eaaa26a76508001c9c7425c04d590648dc12e40527973cf435d4a07f61e71a9f546e482b07cc7903ea944df640b1aea77556dc00097cf0cb6, 0xe165dcbb800dcfba3756ec038b613e1e33f72857c6e5be2045f44a1000bf56ddf3dca00373ee8dd5bb1449e34f80716c5ee7d1aa3538114f4b6d474a14183ea959099bdaa67296b2303fc2582080839282eace3b04a03964, 0x7d1b940001c4d25df73ee8dd5bb16c6e6e2f4200c6dbbe3c6408a04aaf56d166e6000b6c0ddf3e3200373a021debe25b109dbb52af1b2de2e00373ee8dd5bb00e2d829a7f8f0d024043bd7c5f1dca045020f2975b98006d7, 0x315b9477abce557baf09099c4b9879011038003739fedb752b8d320e54000850efb37c68006e7943b98a8ee53fdb765b6e5001b9e50ee63145440e269dd1bab762d8dcb7baf0be8640046cd818e33b94002d85f1b96f8811, 0xdd5bb15e0ef038b21311735cd38a50987a047865c20cbe23c80892a59939650800dcfba3756ec578071642625cd3887790ab2a7865c20cbe23c808b0c942003738ef21442468d955cc00373ee8dd5bb00e2d84d328773151, 0x1c276c8e11c20007910c1ad7aa85b2d698552c0ee6001b5f861542a80038624248400373ee8dd5bb00e2c84c442877abc943b76716e50223c8860d6b3528400709db23586b000e13c348610c0004a9664e5dca00373ee8, 0xf203a875000f582704e000f581883100012fb6bd7001c7481720056f5f70f6e7e7cc0b516a001d278e948e41d2813bf320bc7fa61df7ddd7dff774e60003879e73ce0038493b2760036b9d33a60000880f698d3ef672a, 0x1d2f4c48000e1ea794f000bd360534d9e3cfb86020277c7c7c7306f2663639072c2d44149b769e8277d3bf4034afe447be020d0971d0e97aef2d6f5d20630a4270500eafcf3849a932e2f36000d57c3a4cc99001bf7363f3, 0x20bda7a09dfe8a9dd4f3d2823cf3a01a87f2f80484251d3ceda2bcbd545569c3fe5ee14321e4f852c05ad830cf727e6ab70e6200355cd59aa00355f0e93f27c003c80600c0003cb941269290559cf0a43b3fe000ff9ef890, 0xd5138a5c0277c7c7c7306f1b043baff202d40ae0c419dbfab3b4f6ee8277fa2a777a50479e740350fe5f009020d09474f3b442611a2d5ed54bdcc73fea71cc8006a7d5079f70c0404ef8f8f8e60de3608775fe41dbb9616a, 0xe44ff60804534c7e04904500012c72412e40526026ac833c7f90892ebcfe3a711a21efeb96f33843deb998007f412c72412e41c7602745ea5d25f2bcf7bf0792e08e85069cc7d447a3c893ec10abad15b032bc9fccc006a7, 0x4b7d4a07c0cec2114d311a21b07f5575453b02cd3000e40527973cb79e6983990383f09baa1a6001c80d4c151ca365b73d0c0f017a73614bb07aaeb46659940d3000eb81142280008a1bb909aae7102c228007901b8f01aa, 0x825c838ec04e841c467400237cf7a92e5eb1d2574092209dc4820009c52e398f320970107271d825c80d37420e233a0011be7bd4972f58e92ba049104ee26980004b1c904b90404d590678eea7d5052799f2ee70f3de5a1a, 0xa166a413be31cc1bc877202d40ae0c6dfed3d04eff454eef4ba01a531dc97554113206980004b8083935671d825064c7f20dc86a50d752e4f0a210b6ee7109cd4800096392097202085278ebe579e55b97733352000258e4, 0xea503fb09a9dc90560f98f207d528f3ec81635d4eeaa236000b5c04d5906425c12e41c760391b293093973cf435d4a06738d4faa08d36e81709a138f331faaa8f29d352000088e11ff437899d32316849dea7d5138b361a6, 0x9ca460708ffe5568686b2d3a6698b584b04101072104b03ab38ec1280e46e12419e409fb97738293b71e791a435d4a0636e84d09e058f331faaa89a9d236000b5c04d5906425ea7d51c760972080e46ca4c24e5dce1e7a1a, 0xdba7f80e2c84c45cef5611040c82adcb745890879581aa4045989774d269a841a900004404acc01eb217c2fdbd8698007092704e0006dbdba7fa50ee7dd1bab7601c590988b9cb89c48b0f620c2bc90b736a8d4e0453d2cc, 0x385cd9610c947260d5b2c001b9f746eadd846c8a0fa1bdb6f6e9fe038b2131173d4e0453d2cc5d12e4f92152c9434af1cfab7068f3b2c658002855104fccb0006d739e73c001181ff7b174000dcfba3756ec2364507d6db, 0x6dd04213f34e8b061f87383f011c003d608e11c0021b3ef051e804708e002026ac832410258e4825c80a4f7a843cb9e7a1a819ce38eee484edba0280031a63f54361001b5f8698d31a000d4c04dcfba3756ec2364e36eca1, 0x7c61bcb50271cdc8015edfed3d07a2f1f3bf0613bf4011e69792c117a4638c6990d546380004b8083908271d825c80a49a9658d8604ee480a46ba93e579ef7c23f7b7f46a4001f78105a3903d0e5bce92e41408f0a3b0bfc, 0x4efd01f00e979669612f25e8bc7c47c116d7cf20ceac4f5b9f08e2721338e6f4e4136dfcb9a456590a727642060e224ccd5cf6dc04d8000220256600f5908b11855f6580000880959803d6424243757d22800e189150d800, 0xe400ac3796a831b7fb4f414ee77fa071f7c0241fcf457a50675676edcfba3756ec2364e08a0fadba7fa5081c59063af516b96e81103955d5426ce689b001b9c4dac85b13ac4d8007c609c737200de5a815edfed277fa0c18, 0x57c61208be91379b36e10c221aa3538114f5aa89b2cc5d12e4f92152c968686b41684faa74dbddfadf8ece4e13600251c98357b700009b353b9f746eadd846c8a0fadbb2840e2c82e77ab0896b30f26336000352f8c138e6, 0xdcfba3756ec038b21311731f4452f88f2022b32f9ae85fa856814b93c246c004a1dcfba3756ec038b20b99fedba46c6f0fa2284e0d48277c7c7c7306febfc80b502b831b7fb4f413bfd153bbd2e79d00d2be011e41b92c25, 0x5f079af1811618cb650800e19b64f31e600128773ee8dd5bb00e2c82e646e716dc270d080009b23661d3d10c1e57888d800137b9f746eadd8071642622e646cd4af841940a5c1e1236002f88f2022b32f9ce51fe6a40009b, 0x4c45cc08a7a5990097c2fdbe72840009b039b9f746eadd8d0884ca1cd89e8860f2bc4d08000d1213b9d642622e700a882f81ad78c08b0c65b9b0003422403448489b943b9f746eadd8071642622e728cd59772b500a884bd, 0x5997cd742fd42b40a5c9e103800373ee8dd5bb25081c59046e710fa136452f19871bcd08aa18d96f54cf095ea08d0800342137b9f746eadd8071642622123465095431b846a5b2d69888ac0d95405284006e7dd1bab762c8, 0xbe246c8a4e23532e0b5a2c04155c8d80023604407df12d6082ada2caaeb32f9ae842b2e48d80002203e712bc1f5379665f35d08565c91b0008307d4b813600373ee8dd5bb00e1734c4b204dca12373887d114bc661da1011, 0x94298944a8ebcf45d3817e34168a728ff6840036cf0b4e09c0005026ae5ce50800e17b66ce5e74e0d5c006da62ac540000f22865c08d04512d0af9d352fcd08002fd1ff40a4f1bd6840036b9bd37a00386b573520000789b, 0x833c8212149e5dce1e7bcb435d4a07c0cec32875a90f1eb05650800cd9a634cbb8d6a0035aeb8d72edf360002d612c72412e4043479c267ee6aa5080001c064ff14d3c27b10615ea080640001101ecb4cb914352d097c315, 0x405c416f800e16b7c8d8000380680880fdce46ca69e1685ae00c9735994097c2fdbe60640011b03203f5cca19c53795e0190017baf8af8d720008d81901e9f1314de9437baf8af8d70000b584b80839082020d59c7609553, 0xdcc9f0f1a8e96d45d1297e341cc7996e60003f48b5edaac85799000e13c348b116001c276d0fd1fa001311e3979cc40070c44a894006e7a0462af0edcdcc00192357db800386b246480037394d30f784853f196dae0006e7, 0xdb4841080005788b18fb1f001ccd409e1dce8307d315e6daa4855e1db9cdc007352a28c284cca33846070da2e6c0036bf0d338670000ff42b32b9a800cd9ad35b3b8e680036ca8150200373a7c3c7aa799800dcf4117c315, 0x982463a6000d573ca7900001e025083155de3f58810a65acc6f1e3259046d0acbcaf88b3a5800db4bbd778003de840b1509e7c0036bf0c2c45880070cdb27bcf780001e0479bf333c3b9c8531f620c936e550421cf40070c, 0x768003546a7e68edf4dba5d54e9b4ce6cc9ceb9d7e4f6deed75e39e769aef36bc073b97dda00076aec736bb5001c3d42a85001bf48204b1c904b90149e3bcd336321647b920291a7df079e7bdfef7d340070f4fe9fc00556, 0x1bf40897e4e65ac8204b1c904b90149809a9f3675250af3defbb49a1cbb5be9a089c7c4937174b14479e4cca0319da800d51a9f9a3b7d36e97553a6d339b1da3746e790f27efd753969cebb1cbf9c1c4b9ed0ce65deec8, 0xe05c238270780e002ab74c662382ce4d0001c276c8e01c0000b5c04d5906472407023b9c0781adcdaa518151e66a04f0ea7e683f7a5b036493cba617ea6a3fd833eadfbbf93ff00e9b741dac050ee1ee14bbd000f583d87b, 0x320037380f032b200881c0349b0bd11bdcdccd409e1d4faa39a66cbddcdf9eea99bc5451816be7c12e020e4d5901e0cbbda12672f3cd0662fc53997eb423fd833eadfbbf93ff4d76b6ca02a090ef55214ada5ba1ef5d700, 0x9c4af35c8002e698a8166d00026ef88f24092de79000033b9d6417abdc3c9024de96e4293e2bc3c326e8118d2a353a03800039b9c078110340656426c2f446d6fdeed71b9a039e1503ccf9bf3dd524526f151459cdb9f3bd, 0x933bdb61800dae718e30009314406b6c2001ae7606be77fafc006bfd85b0ddf6b900006773c074043bd7c2dfd737c6791731e4810f0c989c46346f114aa7410af40700006773c079e478736eb92a278e81407001ae4793e8, 0xe124c498800e124b8970002183caf175c000bf477ebfd725cd312ccd8471a828e1d87d3d64c18ea2be4258e4a6bc74bdf57000f8cb506fea20035cce5be7b2025c041c841356412833c817cec0d7c507a78007c63f364000, 0x9ba0037eeffc93c0324800e1ea9953000d573766e8000e3067564047c67d482f41ed27d400734cd94d6d2a6d547062917513a23938ef68001c3d51aa3001c3d36a6d00153a5d10cec00036b9c3386000f09fe29b40fae800, 0xde1bcb7a019e699b0f0a25eaefa26f75c21835897131ebb2f0aa1c338c9c3b0505314a38f9273d87d3fb42f9831064faad95c1ab3a2d669bb011530277c6c397dd221ccf4837de9c93c83b772c646890ad91fd6fc94cac11, 0xd7fae40e01e03bb9f746eadddbc3796f403280877afd9bb2d8b9accd87d5ef9ac9831d44258e4e3a5ee9a9c69314c4794dd001aff5caf983106564eace9f01098ec89c5d5c0001c80e07b73afd1de80b5feb903bba3756ee, 0xd720700f019dce5cf36acc3c3dc6970f24092dfb88001c9c742595438d2dc791319737c50a97ba6bdc40010a4f83becd76b000798aa204a0fda0004dd03901c0e819dcf7b8793029bc4293e5e1db9d5c006da604c0800407, 0x970135641961a836d755b3d6b6965552c92c8d4040980e003879eb3d6003a8ec883139564f730000720381e03bb9f746eadddbc3796f4eae5cc0ccddcda7853176896e3c86b10ced7b0f5ff71ea3062f8ac9ee20026ec07, 0x2a93740e262ed1d5c0f4f2e213c80023a680b32a6f57001c35a0340001c311d23a00078d015079ba0000c81ce699b373ee8dd501f776f003a07b796f4d73afe6ef572e698b36acc3c3da25bf5c21835879131ed7b0fb8f73, 0x1f3dc4001fb3fdb9cf315440901e5b10a1dfdaea576821861c9401d5dfb7279000e13b5c941b79364a0001519bb01c006e703301ca6987e25d725b9e62a88126ecf2bdd2d87781900101cc381929bd725ba04bc5b9f891e6, 0x20bda4eff4034afe5f009084a3a43cb2e7970a6f5050d9083e7420f000f203c8790017979a66cee212e020e45b5ab38edf98325ed0485ca2f54951a6e81264d91c4cc921efb98007901702e000e699b1f1f51830b66fccef, 0xdb4bb174e6c5d2001e403b0760000e0199e47fa5b90ca9661f73d574043caf28d6ed701ca89fbdd1bab776f003a07b5cebfde4bbc971c32628c0e36f4a132e761a705029cfb9d5b45bb86020277c7d478f8e63ebc8396277, 0x56417b49df3eb0613bf407c03a5e59a584bc7dfca0f0327f80e4f296e358866e7aae808795e565a8b2ada6cb3e3e8bd54b30fdaca8f34cd8b641ddf9856ba5870500eb99e70f7470599c00499a5fb77ba000e1d4be97800, 0xe07dd4003c80981300020f0327f80e4f296e358866e7aae808795e565a8b2ada6cb3e3e8bd54b30fcd013be3ea239a0c1f5e409dc15905ed277fa01a584b99e4fefd642ba6cf5e94d599c0070f4d49a8003e304e39b90751, 0x410258e4825c80a4c04d590678ed9fbcb52f7eefe098baa15c29bf36b935a7f8121efbaf777caf3deff2e7cfdef8ff217f024a0788f65469c30bfa895c8aeca5c4fae9aaec4a00101356419435d4a07f77001c033ef02, 0x96f55c860d61e45450176ba97794c3a0f458cb6ada6c2f567c7d66709701072104d59c7609419e405262549f0c0c3615df9b5c9acbc03a813ddc3bbcfc93cb83df217f10b8d3b397a31806e8dd000f581d03a000f2030060, 0xe40526026ac833c7411749eb1d4b93c219e40008204b1c904b90149809ab20cf1d813ddde7f2e7cfc7f90bf881e23cd3f45e4503a0821923af3a3000041fb9c8531fa95b72250005bfc5d078000327ecff01ce699b373cf2, 0x808093913e534fd4a02bd8001c336cf0f048090000e4e3a12e3076120904b9027882640e0abfa29301356419e3ef43aaf541227dcfb800e1daadec7223ee69df2c064b67dc004600963920974e4f0f413c00020812c72412, 0xe863938e84b8c1d860972082640e0abfae5b018d3bd17b003d0781c035a9f73c1a1e7092adeaad31ad6a5a6c74a3676e69b65b63eecbadcce0013c10480b0a3b308e80c0007271d097183b0904825c813c413207055fd149, 0x355de40046020812c72412e40526026a7e92f95e7bdf9bfcbbbdf1f7f046a0f3fa08c1e41274553d7960869b68bd57bb800d51aa9d3699d34eebaa800d5737e6f800b5d420f3951aafc5c0027883c413b308ee5d013a91f7, 0xe9cf4022800cd812e3026b0743938e978ec304b90404d5906482011d4e03f541e796f55ca8b1f899ddd0d25bea5c9e02c0c8421179c4dfef22994ee9ad5590dda3a61aee01e855de9c23d2ebfaeee001e40a614c0003740b, 0x833a9f9a7175d5dde03845e2e0023010409639209720293c7422f497caf3defcdfe5ddedfc11a83cfe83c847bcad84228001c9c7425c60ec304b90404d590648221a4b7d4b93c05818235b0845b3537c3cc1f2342460f722, 0xe2f7e5754df46523d4f0d9d37a65dd3b9d6f23c00404d590679a5f90b88247210409704b90149ea4f97a2f1dd4faa203db008ad84ab3a5aa5a6da92a891f23c0070f550aa00066c0963938e97807518135cb62a3132026ac, 0xea48fad8e67001c8bb13ec0dc7e0d57388176c00027883c7dfa18e4e3a12e3076120904b90413207055fd72d80c69de8bd8809ab20cee71ba03c0c9fe3f60440e01a5df12a5b22c9bc83f53f34e8bd9a0872e23af390ce67, 0x83337a5b6a7e69c5efcaea0b937f33a33eef01ed884574bd574d49054e1140070f54ea9c000e4e3a12e30761209a9f540d953bad74cd5dd34dfdda777001cd33637f700dcf27efd753969d8e6ecdee79bf80040a79d0d233, 0xcd9078fbf43e5af62031a77a323fbd0468196c210a5b4ba239b77387c904022c1a0ae3cc2e6aad31ad5d28bf49243f4dd4b6a7b72a91784d742245aea0f337c228007ac2fc5f8001e507a09f541e702f5529d0b8002026ac, 0xd36ed1b790d47cca2bd48f001cb80d6a7e699b1d28b3d36eddb86b790aaa540db291e001e40b31660007271d097183b0904825c813c413207055fd149809ab20cee70327f8fd8dd01e0440e01a5df12a5b1519bc83f53f34, 0x1e0440e01a5df12a6f4b641fa9f9a66c91f37f33a33e2ee974ddb176e3d75be9977123c0072e01e83c0e01ae69d574d6aa54e2f486c90a961e76e717000f205e8bd00096faa6ac83206977ea73fdcd0262ea91fd574d6aa, 0x9bda9c25c041c84135671d82506790460ec33c82291adc841a0f88fe71d51e840b91e35d4eeaa08a0007271d097183b0c12e40412790452348793c106e5dd9a06404d590679c41fea902ca4bcfdc823de84150327f8fd8dd, 0xcd87ec6eea801fa9c0881a5df12a6f04504ef8fa8f1f1cd0620c9f5ebfc83567454ee0afb73d220a4dbb4eb5d3277ddc740d6e695fcbe076eed08373b121a6d7b984442e952055e08a0000c9fe3f63740781103806977c4a, 0xe80f8074f3ce699b3546a71bae974dbb7d6eee34cba626d38e723721ba00013f1febfd44fabe31cdc80159058309dfb49dfe80f839dbf9120887a2bd234a418c2419d59dbbaae9ad55a6dda2405ef5786e8000327f80e734, 0xcf393167b71c9337c0001ce68edf5bf513eaaa00c9fe1ba09f8fbe31cdc8015c184ee417b49dfe80fe79e6e708a98b362ee6e538f2610c1ac3c9d5d9eb5dae5a72f85bf7aa478007c609c73720057d44fa9058309dfb49df, 0xdce11531734cd8aa1dbeb777123e6fba5616ea33cacfc92ba5b8ce3c99954860d675aeaecf5aed72c85a72dfc3123c003b87c609c73720ea3060faa77056417b49dfe79d15e974034a418c23e9e3ef8074bd79c99409bbad, 0x56417b49dfe80f8074bd734a418ff6e77719e567e495d2dc71d641c98d39c23abc77ae44dac89be0000e0193fc377a8be304e39b9002b20bda60c1f54ee77fa01a584a1bf92f45e3e23e08b6b7c03a5ebf5fe76419fcf3c, 0xdce114b9f34cd84306b0f226fdae6feb7ceed4b8b93e5bc75a545e915217a171d6000f582f05e00009f8ff518307d53bbe31cdc8015905ed277fa03e01d2f5cd2906cf38e967ae9c93c5c00027e3fd460c1f54eef8c73720, 0xdfa6cc004e39be6ccd9800e1daae71c9c6fdbf66f800db5c278712724d9d77e8ebcab4c8d9c8f00123c0e0193fc375f18271cdc83a8c183ea9dc15905ed277f9e7457a5d00d2906308fa5f00e9797c7deb86fe4a23e08c25, 0x96e798aa204ed101c77ca494b3902a85086a758003e304e39b907518307d53b82b20bda4eff3ce8af4ba01a520c611f4f1f7c03a5ebba57506cf2be4291fbf77f2cfe01290006abe1d29247800e1daaca448f3665c963c9c, 0xe80f8074bcbe3efe60ceac4050d4180559899edb8532001aae624c4000f2e5b9e62a88112076880f3907785094b0d42acdf0000700c9fe1baf8c138e6e41d4415905ed277cfac184efd01f00e9797c7dfcee708a988b99d6, 0x7c03a5e58500387f86eee708a5cd31419d59db8481d69be3c86b10ced7cf3a2bd234a418c23e926f09437f2511f045b5bd7e699b299768a9661e14830ee8dc190f17c4cb7a990007c609c73720ea20ac82f693be7d60c277, 0x7d3b9c0c9fe08a5cd31419d59dbb8fbf97c03a44801c1ba75a6f9371e4358863cb7af094b4f21e699b02853274a2d92046ca96a224003006390324b216e7c5d4400004fc7df18e6e400afa8c183ea9dc82f693bfd01fc819, 0xea1db24802006b3f3cbb86e9ade9900004fc7fa8c183ea9ddf18e6e400ac82f693bfd01f00e97ae69612906e699b018031c8192590ae9e2f7a56f532000f8c138e6e400afa8c183ea9dc82f693bfcf3a2bd2e8069483184, 0xc9200801acfcf2ee1ba6b7caa0014401c0327f86eee708a5cd317518307d53bbe304e39a0ceaceddc8015905ed277f8ff407f2f80748903ad37c790d6219daf9e7457a4694831847d24ddebc25cd8e952054b30f4ca1484e, 0x822dadf00e97ae241fcc19d59dbb738454c45cf9a66c3ad37c860d61e44dfb5a88a65850c3e558520c018c99c92c8574f17bd2b78eb00004fc7fa8c183ea9ddf18e6e400ac82f693bfd01f00e97ae69612906cd81383a876, 0xa640000c9fe511b9c22a622e6070c690c96e79bb40ef93061fab81e59026e710de22942ea615e9be0007920496ea200001c0327f86ebe304e39b907518307d53b82b20bda4eff3ce8af4ba01a520c611f4c250dfc978f88f, 0x1377a99699722966a5c1ec7fd42d7b954abdc5c000d651152caa65703cb204de1132e45285cb83d99d4002cc2628ea5ce5700137c0c9fe511b9c229730392dcf3154ed7260c3d3203cb311d54d9724632a80059184671114, 0x3ebd7f906ace8a9dc15f6e7a4417b49dfe81cf0d2bf97c023c8372584a3a79d890822611108dd3aca226fe551addaf3a987e2fbbb7801d03dbc966131cafbd25cd5ed865917bb279d5269f538b1ba0014476b442988b9ac8, 0x2825040070f3da7b4002ca5b5926a9323eee0037eefe099c0214831e2e002792787cc3938e84b8c1d848241f83c46a0f0002093c93c3e6293062023e7434f3ceb000dce114b98193fc073746ea04ef8fa8f1f1cc1be0c419, 0xde00740f6b9d7fbc966131cafbd25cec33e4854b27177d491a02be579fcb9fc11a7f411fbbce5ab67b4a0960a1a11c004b9d7fae4eb404097d492bc05eef396ad9ed282942df40500012e020e4209ab209419e40837606be, 0x970808a081f64893202ce65d5d36f4d9e4d611c006ab9cd3980041e80890da6d8580a0038624c498001661319ca504006e7038064ff045cab9d4c3a881addac6e9049e49e1f31498303938ec6080812cb9f34cd9ba3756ee, 0x8081140c9fe039b9c2380f0220696409b598bbd445ea5d106a72cb9ab6378f92152c857a86847000450d4ce52303847fda2bda9c1440001bb3ca0c460097b9c22a620327f80e734cd8a232a8d6cea11d6409bbd4cb48a59a, 0xc2ab3139d985fa116f7047001b6982845000073738193fc114b9a621bb010724f2e3a75a0f40608ed866f80fd4e0440d2c8136b3177a885d13965c8de3e4854b250d2bc75eadd4ca1c79cc3a81a20064006d73ae75c000dd, 0x1b5cd81b0000a2368ed378ac14006d5da5b59e228800107813be3ea3c7c7375fe4108c15905ed3094d28dd0000676e8d121207373de308ebe10654c29b9b6f75e121462a811e3512fa008b3151d71823800c2203c0f340, 0x97478e8114d3615e28498d52d07a11cdf00171abe1f3dc30113a0277c7d46f271f1cc1bcfab0742ec4baff20eddcb13b91fbfa4148340ae4a41c74d2a7aeb6a11800e1e9d13a000e1e7ccf9800664d0647c1e001b654b296, 0xb30bf422e6dbdd398002994e7d76f2045b7c002f10459cd792cc2739cc002f104566268306d054c4a66dfce6001b654ca990003740cedd213d70238d10399b373a8803c07d82ac85be9b0bd11bbdd786cba04604428c520c, 0xdce629360d12120440d33124646ee328e1c27c939f3e9839540070924648c00019dba34484ee79bf39adf4df0016f9a05e2a96812df000b7d792cc273b7c0017e84542b7baa6accb7c0000cedd1a24277394d9cc635a05be, 0x971813aebe001c359db3b0003476e94da099d4000192123476e847619b9e735be9cc0037380f022cb4cbcdf4c4c32caaf861800373de141ebf57c2df29b7ce9a97e9be0000cedd212073738479be03d642dfbc395423800, 0xd7db02790277c7d4583affe3e39a0c9f5eeb927906ace8a9df7f122057db9e94a39a2414adf69d6e77dd895d35dd032f08f7c0695d48e720d92e0898468b578ae800831d45834059f1b00006ab9f13e0005f3b509d20c751, 0x8ec327301e65a576f0a021debe16fbe8be206400047dce0727301e65a0676e8d1212988aed952ba0006eee74040676ea625cc5cc848d108ec33ae01ce699b0cb914590be2f8a0497c7b282675b7d52d4401f60a6359da4c, 0xdcebe0ae8115fab7e730005bf4129aa6c3d8378b217e341302cc0e15be000bd15e32f65f190de230682829f24e73016f800dce3bd010194be5c1f47603cc5528195d0008080e047000544f1d020380037381c03242468edd, 0xb840820d20604ef8fa88f4dc2398faf20eddcb13ba9e2aa4148ff6920d028c08e99f33b6774fa70bb44002bf69e062f36c00014bb1718ecea0006e98e1c93c8eb71d80cd84c7000dae6dcdb800b2f410cbd5e0000652f970, 0x19c08b8e948e41d24a53e9e61c7b6ff693bfc8f9e022000064b86754bf41773d954f954ee102083481813be3ea23d183ee1e3e398379f5e41cb13ba9e20a47fb4906815c94ef8e9a38f5e52ac752b8bf69000d4faa0c7553, 0x1f4830f1a7c2f46dccbdc63414173aec07d1287546a7da32eb6941a683b84670ce0019d6790277c7d447a307e3e39a0c9f5975261f9f20d59d153ba06056f488291f24dda48340ac5e77cc20e952bd00114ee7f281c67000, 0x1ae3ce04408001b9c0ca5fb2a9f0f1be8d516625d02083481813be3ea2c1f70f1f1cc1bcfaf20e59d153b90523ef4bb4906815c94ef9841d3d00113d711efe6e520758f3bb17a95da20006e8194bf39acaee751c5c144d5e, 0x3c633808be8ec0798aa50319c0006eee703297e7359551278d3e17051c33a8b9a037b9d5f46d12d6392791d6041c760354e6c3022898ce0005ae026ac8323921273820812e09720293cb9e5bcfea486a06779d4ea775510d, 0x65bb45012f8b2e9b3698115fab7c67000032fa2f518d219b4a5d1e6da60012f970a07b48006e719ccb4c510a03297cb85023c6a25b08117d14b8c74e6b2db44001541ad2ea7300051ccc6e33610000652f970dcf39acaa7c, 0x1c3a9bd37001c3d4d29a0007b0af504daa0000ca5f2e1b9c671734c59b5642f8abc7b06f2df023b476ab2db7e358f34be19c00318553409b54000194be5c0c690ca212f8f36d1000be17eadf5be0000ca5f2e1b9c6710a, 0x341c7c7306f3eb2629ad05ebfc83b772ce8a9dcf915520a47de94c0d55da48340a1bc55ce6ba52d2604c22be7b6ff75a8226d6afce7b4f54a4e313e26b993d94d3b9494eb69bd87b53bf5323714c80013dacf4c85ce92264, 0x20d08b27ac70e1938d4000e15c3813bd57a81c20c3f4056415fb1df3b5c8fa03d27946947440a0e00006e8192e097f73e6d5f1b5477a02590988b98ce2137aaa9a0404106b546a702269813be3ea23d370a06598bf598918, 0x80c76b97738ea9d9a0b40b8180c94eb28c879e9da36f39e4e13da64001aaf874a74f60020971d31cfe3af32a34e43e999da000f20288510003777eee180809df1f511cc4386c1f5e59d153b90526cf4a08f69350dada2b27, 0x933c777eefe0eb11a24831391dd5ea0007901a8350001ba064b825fdcf9b57c6d51deb213117319c4253218e93144361408d51a9c089a6a62b317e918340d0682bea3e5bf43acc088c6a356419ea2144258e42089e2791d6, 0x2021b1e971f1cd9264f75fe41cb082f693bfd039e08f7c0694738e920d739ebac726c0b727446856ac8180859412670337d16b226421ca7a8001eb0b516a001eb02d05a001eb06c0d80006e811d84c15447515fc1a8258e4, 0x1cc7d724c9e3e685faff20eddcb3a2a7756e47cb29057a441a056d4ed259cc09841d3cededcfce573f4168c68565940070f56eadc000111e435b739732120652f8ef4c45c36118e510f520c4193eb3cb567454ee09df1aff, 0xdc3060f9f515fc1a8258e42091813c1d6933c76092757cd01b7eefe0eb30223031eea720b3f38ea902d0bed41c4401f60e2001c3d5b21700104b8ef217f1d79951a7a0d16d5c967000c15444f24e809df1f515fe4066071f, 0x31cb3c18d828527303b5a62ce00008ec2511d447271d39040080000201bf724eff2cb26780900001bf72b7032ca003a884b05b11818851eeb2677f10000037408ee72e64240ca5f2e19b477a62d845525f50460aa21ea165, 0x5f08096432d32e452821ec97c358790e2a6a4020c4193eb3cb567454ee09df1bd2e3e39baff20eddcb082f693be5a7a073c11ef80d28e71d2af8834117ae59f24dce05b11a1583010b2670332716a71e426d4394388001a5, 0xd57c3b87ed9e1896cb63d97a2520a48257ca094000dd2d73c8eb4068309e1f304b1c904b53f38ea81720588f53af43550d70b80000ca5f2e063b68c98a214c60410000037408ee72e6338848194be5c3368ef4c5b08aa18e, 0x1ba0652f970a09b9f368ef404988b9c98a21b0a98ea72d612e020e42091813c4f23ac0838ec12ec2f9a0c4060b9c85fc75e12469df70f31b3aa98529d74a1ba0591d6dcf3bb940c4b6097b3584ae20cd59429ca00bc19800, 0x374374106c0c9f5e64f39459c000ddd4faa00ca5f2d617025c041c8412302789e4758107217f1c76093e6831018d39c812415de88f31b3aab5ab0a53aaff9506e817548e511d4456b1e732b04b93a362b105b97012800, 0xe78f8074abe7aead842c2b05a1db24e5cb56e0ce3e412d80030360938ead8000dde43b9c7790903297cb8418ea212c721048c09e0eb71d824fe3b0be680c723af11a34efb9ec0d9c0eac72e02d88c1464c967e8bdea1096c, 0x4bf41373e6d1de80931173212094b672e04fd52021044f13c8f3be68305279c3cf8170592da9db060ca1482e0eb93e4faae04a00387aae55c0000c970a6a97e82109e3e5b2793e3ea239baf9333ebc813b82b20bda4eff40, 0x65459dd364e2ce000813e39e506025c12ef5085ea8001bb06397754e71d9a0b40c2d911a1585110821a4ceba65169ed6b9d7a8001eb08610c001e40841080006e82e05a1d737bf3932e71c56432d80006eea7d50064b8535, 0x57d0ac3b5a6b5671cb50001ba40b8ebe339012e021044f13c8eb412293062033d4e3fc85fc75e12423cd3bee7b0f57a2f52792f7cb382d0ea0bdf9c9fce0abdcee502ce00387aaf55e00047c468560c42885210d9264cdcd]
private def sub_c_0_2 : List Nat := [0x2da3d623722b9e150b38000325c29aa5fa09b9f368ef4c45cc84967e405ab8f8270523938e8290005a825be3ea20ae0c1f520a9dfb49dfe81db5f00e92d40000c970a6a4252ff4e8241bc7216aebe0acfac1356c415f0085, 0xec2f9a031c82cfd0c47c137b040c79c15d55734d38528520b43ae497e79724fb9c6bee0f37d36c16caca2c10d76ab8128001ba5ac822789e4f98a4c181c9c7425c60ec304b8fbd03efcbbaa7381cbca48d3cf82cff20a96c, 0x2c9300709092e69887790006671812cbed4faa28202904106813be3ea2398faf20eddcb3a295520af4b5576939bad55172ab980a4000ddd4faa00c970a6a97e826e7cda3bd311732120941496b096390824604f13c8eb71d, 0x5fb4d4b24c01c2400199c6d4e0965f0293cfb86020277c7d44731f5e41dbb967454eea78aa9057a5aabb495739a77faceb5e785295f93b9f33ea7b4f775a094006e75909908a0192e097f36af8daa339969971c4b317ed35, 0x3e49ce4f1bda04be36ad049809b0a28001c54c47d10000126c6b0f2a0638800114dcecb4128ce2120652f9702ba07014de5a9c8101980031c4324d829000338848194be5c3739734c59b5640ef5f1b553232d32e450712cc, 0x56c4bafcbc9200002b34ef58701279209830f24003e31f2b0c0070b586ad800734cd85b60c751096392302c15b5c7724e4dcb8a40e45174c8001602d993e5b4006e75f00655f818bf25a8005041f4718a2d172ce001470e1, 0x3cc35a5f1670000946710903297cb86e720042877abc0380a47154e2a84000003304a0652f970dce401012f8a09b4d361000000cc128ce2120652f970dce071f410031c552734bab46a268220c1f554cb396a03f9b39a264, 0x1cdc8015905ed277fa008fe8a1bcd2f25822dadf00e9796f5d5f3f9833ab3b775f31d4148a32d04a33884ea7022a78b21bdc3d3028105525480a14d4e05a0b03b155c9327f265abc82abdc638371daf5ea0007900b016000, 0x8307d53bf2031c0946710903297cb86e7d4e0454f1bdc3d4094927c3c74bea70752ab0a6768a97b200387a925240000ca5f2e14148a6d5a089b0b38117a85f9ea0001bbb9c0ca5f2e141144a6cdaa09f8ff518307d53bbe3, 0x7e80000ca5f2e1b9ef2820a9c544f1d027b20006e98e03297cb8505dcecb4128277c7d478f8e60df060faf20e8a9dc15905ed277fa073c11e695f07251d3045e5b6b7a8be2f296b7b279aa71513c7409ea0001bb0675676e, 0x7a85140895d3cc3580e49ba9c639ea000229b9d9682519c4240ca5f2e1415ea49b1ac044debf62d7020103d97a800373bd9a9c809ec800a5d4c57c3f6001b9d9682531cf50724607b2808aed4e7e8f50006a7d5079cf4220, 0x930fda04513a20a2653800a6b4147d1457a8000128ce2120652f970dce451ea033022516829642fc680debd9035084c7513a20a2419800dcecb40cabf69986e1080056c6a6ab5ed420f6400114dcecb4128ce2120652f970, 0xd98000089d3dce6f4d017e2c80655fea82e08307d2f8031556fce0bea2c120c5fd588b824fecb001a9f540e49e5c760c1c46074f305800a6db2f66bc3b58003666cfda0f0a9b00056cc918adeda48002825ec4d94180018e, 0x19c424128192e0c81f0ea706697cb217e3406f4e9ca7a0d4929b5acd97b3767800b594d867320032afc84a5f2e1b9e4c3f62d612c724f2041c760c55260682121222aaa9b2822f8a054f36617dd9a0013e1e34c52dafeabf, 0x830b03850001bb4f2532c32793c8eb71d80c68b8500038c6f7685024f9b5800498a5c3cb68000d9e0cc6710903297cb86d5a089b06f0291c554caa0330000cc6710903297cb86e7022f50bf1a0d9f41a9201ad9e00373811, 0x3207d5b32462a70c974bc44a7bcacd24b449d20c7510971813a9590003779a66cdce628850192e0cca4cefde15328acd3c94cb0c25c0458291ab3159001cd3361d42b3c76b30e4581d460c159001c28ea71d1c84f3a8cef, 0x21462a733e897540947c99dfa5ab3673403ea9990ab625d679e4ac158012e0c75106600387a8f51e0036782519c4240ca5f2e1b9c7d2f80520736b0e22a9538853e82b2afc0c5f92b2000aa6e72152e982a885f03e906109, 0x212400088335fa3fcaca15d4e0964f1bd2fc682814a7513411064cad9f4dad601a84274f65ecd0660015b32444b55b678004f8af28149e37a564000dd04a338848194be5c373ecf0663e97c1590523880e5057a855182d4e, 0x2091813c4f23adc77b0be680c524ed72eea9ce3b33cb79f02e0629d11aca3553ff74c1cd955333b4001e407e0fc002aadec42bb2c001642fc682aa9590014baf518e2000000ca5f2e00cc7d0dea080cc006e70325c12f8ce, 0x5d056753ea821297cb8498a212854d5ea7d5bf4d4321d5987e0cac1ea212cd40001ba047738332f4578cb8fad96cc574159d4faa15e1b704a338848194be5c15fb2027186e7598e0fcd06883ea811bf4d46ac833d44258e4, 0x641798d400056cc92a85e742076800011dceaf07d03332e578db97a04a339471da3506a0001a831d54ef541a04009df1f511cc1bcfaedeeddcb3a295520af4b556b5ed2734d40001ba0699201956dcd336011dcea3b65b31, 0x7b73b94aa92c8526563efdd9a0006e8111ffb9d7e959d4eaf0848194be5c15f81b2717e67596b9e40820c55360c15cc74087d511c3abff0000ccbd15e32e044ac8fa04a3380ca5f2e1b9f65b313514157e81c3b40695f81b, 0x35000373abc1f40cccb95e36e5e8128ce2120652f970022564d4273a0abf40e5027fe40250c98975b340e000d4faa00c970834083708277c7d447a2061cc1bcfaedeeddcb3a2a772aa4148fbd2d55da48340a2ae735d28e9, 0xe140016e2c07d5c28006e74f8064b81a8931284b5abf444082b31a80007c90ad057fe0037383336e064b825fa049f0cb95e2f40946710908fb4c8001103856547505e6a6a24c4a12d6afd11020acc400006e74f863b66d53, 0x1ffcd6601a8a5c5a8c766ce6806af2ab63aec5512b31978383855f9ad44738bceb9e4b0c80000bf35ab8bcf27c7d4505b1261c1bc97edeb234b41591ce4a470006e18308278b800e15063a884b1c8b7560f1d7e65e188d3c, 0x8e0941997a2bc65c670ef5f1b4c0881c2b2bf5ffd051c29ce6001c0000cccb95edce6dcbd0ce2120652f970a049f0806d031c552a98ce0004007d6e70666dc0c9704bf4093e1972bc5e8128ce21211f540112b2a39ffd05, 0x7d4400005052c868019d98648338005edaac84019800dcfba37501cdd80797e8ef0320755b00f2e097c2395d7d0629988255327c939ed231d659925edaac84012800dcebf477d05b3071884d0393035812800dce064b825f, 0x3eb3c8186ace8a09df1afbd9083a14bd21cd9264f720eddcb01695f23ef6f6096125e0006ea5fdce988b8173a2063870afd1dfcd023b31b7e427619009e40c3a8c290594dda82a6b98470000dde69b860c243ea3607a6b50, 0x56dcd3366bfd7203cb825f08ea64709f2a20638aa1c338c472f612f21248ecb5c29823c9519ed3df48a020277c7d457dec841c398fae49e41cb1579262444148fe35b33347b4abb1d2560efcb33500035feb9d86be60c419, 0x2e05cf746eadd80794cd102a8638f90e15980755b6bf22cc9260dc244b5e0d41ed4dbb84d4000dcfba3756ec03cbf47780f4be5c0b9a62351414d01c6b31b08849a8001b9f746eadd8079662622e6bf47781ddddbc3796f4, 0xde80655b6bfd7203d2f9705327ca8818e2a8718d4033662472df95d213b0d64c18ea2be4258e4a6bc74bd91c001b9f746ea039bb00f2fd01e0652f9702b2ffe82a9951c9ceaab31680576a99732a9440ae80001e97f73a62, 0x19ca64709f2239441a698e2a870ce31a8066cc6dfdccb02425531ebd86fab70875061118128001bbb9f746eadd80775f916648d62df95d65c6a0006abe1d2a4ae800dcfba37501cdd807812acc4c45cd7e8ef03bbbb786f2, 0x325c12f81c01fb9f746eadd80740f0252399b42398a37b65682a7c08bd836915495200373e6d532a3ad1d0260462b6e5952380006eee7dd1ba80e6ec03c077776f0de5bd00cab6e69afc079704be11c77afd04a5cd312cc, 0x8327d6a9dfda79c8356745072563b73d22bfb04b0b813a51e4b08007900e41c800e1ea2945000dce064b825f04b9b40e00f08f2a4f30d69744293e595952003738192e097c12e6d03803c23ca9a049f1f452eb2c63a54800, 0xde00740f66ce69bc95b6f404b9b48e4a921276b6b10a314fa361ed0a04a283cb2e31c552731c3a2f6965d12e978840b0ee1831d4506b0d0977f56d5530380000e80f9744ba5e2107d1cd3366bfd733c813be3ea3dc5870e6, 0x96392a9f1d2f6f24006e7dd1ba9326ec03c990004ba219b9cc53e8039b740ca5f2e0cb412d534d85eacf8fa2d59b39a01f56c4ba5e73e4c97e5e4a64000830f659f04a0006e8194be5c373ee8dd411c0e00fd73aff766ee, 0x56c4bb9f4bc9520025d10c7d00652f970dcef2596c79aa77a9063c90009b0bd5178f20006ecba219b9cc53e8039b740ca5f2e1ba3756b9d7fbb3776f003a07b792b625c70f7a4bcd87cf94507965d45ecf961dc3063a8a0d, 0x979b0cb128a0f2cbacfd132c3b860c75141ac3425d53bfab68b080003297cb86e765aa2412d13aa65e9e48009744337398a7d00736e9fe033ba375264262719e4a8e3e52a696b2d04b54e6526c1f567d32000dd807696800, 0x2a834c86264a5acb544825b3e3e8b501f2628ea65161000ad8972379789900070c46e8dc006d9e134424c0d31a60006eee7314fa00e6dd03297cb86e8dd52e886264a0ef275cebfdd9bbb7801dcd9cd00f6f256cbbc976f4, 0x1c3d59ab3001c3cf81f0000f2043887000f2041082000bbf6e4a90000736e8194be5c373ee8dd4fa0b0f60bca55086498793bb00eab65deceef39610006dc14d131bcf24003e8039b74ff0194be5c373ee8dd4628b0f68, 0x2c7063a88e43adc76035992c6000ce19ea6d664004f204ef8fa8ae9e3e39a0c9f5c93c83562771500afb71052c7da6799dfe7858c003d61502a0001f0dc301013be3ea2398faf20e589dd5bab320b403b48e93bef83a0537, 0x6c7a18a00000963920971fe42248478a809af6288944000f20518a30014da790277c7d4473140833c835648e057dbafed0820a513b4ead2d2650bcbfc28000279734cd807174ac39d79916cc8e00037443cc1a6f426475b2, 0x1c91813971da125f4b18001ba073739e303297edfca903e5c3746eaa5b1e5398e1461cd3365aca6c5476ede764b265f52a6b98208b1940dc3063a88e42089e0eb71d7cd018a499364d133248a38585139776679f03119b53, 0xca001822f22cbbf724eff933c04ca000039b9cf18194bf6fe5481f2e1ba37552d8f23879a5aca6c5476e9402c609df1f51e3e39a0c1f5e40b10bca77056fa882aa6ed36c8efc8ee80b85f076d1d25000070f4e25e40004b, 0xaa76b29b66ce6807d181c68f23853994032812e020e42091813c4f23adc75f341880c52581af00ca84538bea54d73041350326c8e26649cac28ce242c8a05113972eaadd99e7c0c466d4db1e8628000355cec4e2001e4065, 0x831d45b1800dce78ca881c3fc067746eadd8afe10be245954abc320288003739612a20652f81cdba5c0f1ec231d6fca0320e37b6ca00001bbb9cb0ee8dd4070f18194be5476e970d8463adfca9a5a8b3b45e51e47fa63914, 0x3eb9279072c4ee8b88291fed302b929df1d3471ebaddbfb3bd61c8e0000740e2ef03297f6e970d8470e848e003c7195b6bfd739b0c77683fd54fb98f208b31db1dfd9de3d961da1097181370f6001aff5cf34cd8b696c84b, 0x2ca368e31c85103680047954c369f50da000377739513c7da00ca5f039b74b86c231c513366e8dd5ae75feeede00740f2b65de70f9f324de48c1989c6a133437a0e04e7b0c3cb2e8523d916ee180809df1f5109dc7c7306f, 0x4ef8d8704e1cc1bf2e64dc9346796133e4b3288fa311b80006e97a4d80736e8192e10a64c8824bfb08ff0f29d731c6d3e309c1bc9d519c9a3702cc8b1b8001eb0590b20006e882096392791d605bc7603649dfe64f80c4c, 0x853264416c20963906d71d85c5e06d0002f49b2cf8fa93e5b60c75161a12e305ae4d65b4000dddce5851615103297c0e6dd2e078f6118eed050196d532f49b24c8798525139a66c3fc372fcd9f1f531e4fb0d831066796ac, 0xe3e398379f5c93c839627745c4148ff69815c94ef8e9a38f5d6edfd9deb0c6e0001ba0736e8192e1b9cb09512812643cc293c7da12fec231c5139a082cd8cb5165531b85b46d75109d06324eff4d5c06459650b2368000dd, 0x833ab3b716931c1383b050a3326971235b1b904e60f6000374b0ee72a278fb40194be0736e970d84638a2734cd850190c990f30a46d6b9d7e0740f34d56cbbce1f3e6488c1989c6a13340702731ec8b770c0404ef8fa884e, 0x2f49b0ff0277c7d478f8e60df060faf204ee0ac82f693bfd00479a57c1c9474bd71ed1201e519bb4ba6fc8f20b30d8b68007ac0f01e0007c609c73720ea20ac82f693be7d60c277e80f8074bcbe3ef5c379a5e4a418483f9, 0x1b8587739513c7da00ca5f039b74b86c231c5139a66c3fd548b6c041c84113c4f23ac7af8ebe6831c5e84149bf2571f28f2ea4922daa339329c42605786c3700016128123b73b2d2a20652f81cdba5c0f1ec231dda116553, 0x9337103cc299161402c8b59356bd1a8f6000374b0ee72a278fb40194be0736e970d84638a2734cd85024732d45954d3617a1b85b7a88f683111960079932370000dd096392304f23acb041d26be3b01b249780f7130b6800, 0xed277f9e71febe1785fdfe0bc001f18271cdc83a8c183ea9dc15905ed277f9e71febe1645adfa57c0006ebe304e39b90751056417b49df3eb0613bf407c03a5e5f1f7aeaf8379a5e4a241fc88f833ab3b775f5800e5352c1, 0x289cd3a89f57c61bc138e6e400ac82f698309dceff4034bc978f88f1b90a4275c47c02420ceacedc3a5fcbcb0a12691aabecd85007b05e916aa016499e8b045b5e50c4ce086d6bf1b4001f18271cdc83a8c183ea9dc15905, 0x1b83d9f18271cdc83a882b20bda4ef9f58309dfa03e01d2f2f8f88fe8a1bcd2f25822241fcc19d59dba1484e058142e2499934cd51aabe91817a458da74b92d972a3b84178000dd2c3b9ca89e3ed00652f81cdba5c36118e, 0x2e1b08c7144e699b0a01fe04ef8fa8f1f1cd0620c9f5e41ab13b82bedc417b49df2d3d039e1a57c041874bd71ec1783c87a933bf574ac7bf35e4791cc9da178000dd0325c12f81cdba587739513c7b08c7140ed051336734, 0x736e9fe03297cb86e72c2544f1f68d84638a0144cd9cd06e05e8093c8b68da57dafd96a2caf0178000dd65c8b6bc2be0010600e6dd3fc064b8499098baafc8f286c9c42b8da0003746e161dce544f1f6803297c0e6dd, 0xdce178850da1b8503b5d4e408178006dd4be5c373ee8dd4639e4eec03aad977b3bbce500000dadce1793e10a03297cb8768a21538c70dc001b9c2f27c2140736e9fe03297cb86e8dd4547b451031c512dfca9a5a07d8f8da, 0xe8a9dc8291f7a5da48340a3be604c20e9e80f2c113f911c81f0f0dc22837ae11da034afd9061b044003906e70325c00e6dd1b4044de80f36e97e4dc9e2aa38676c799f33e9c28dc000044de80f36eaf09549e1b40000e019, 0x3ad018258e48250138ff217aa24847f5209af61f2d1447e584000277c7d442771f1cc1bc87133833d7f9051cd580ac73f6e20af839f8dc0003777398a0bc03f540194bf7941041a40c09df1f511e9b878f8e63ebc83b772c, 0x7cd0637ec9f2c2fe88d10d20daabaa73847b05a0582e55d3332f1340440006e9049e49e1f31493ad01a0c0e4e3a12e3076180858797754e71d99e5bcf82d02e0625b4ba0b95708d7f933048f622c20006e9049e49e1f3149, 0x4ba0b95708d7f933048f622c20006ebfa23443447906ae0f43aa73856105a0582e55d9989a0001bbb9c2f01137a03cdbea7d500736e9fe03297cb802231c1fa89c473d837a4dc9e1c237025c041c8412302789e40b78ef61, 0x3297cb86e73146dcde8da0452eaa718e0fd44e23a6c3d837a4f0e11b812e020e42091813c4f23ac0b78ec12ec2f9a0c406dfa5264f9342c2f57a976655ef7e6682f0440006ebe629306397754e71d99e5bcf82d02e0625b, 0x82d02e0625b05ca4446cc5c87d88741377dd45827abe001c3d48a91000376791d680c3938e84b8c1d8609104848fe3af1a721efbafda9457c0000e6dd03297cb86e797434c8518ea9c5b4000dd0bc0475380fd500736e9fe, 0x2d87228b9f21c3329f5217b2733ca1f621d1469f704f85c0006e9049e49e1f31498303938e84b8c1d84eb40404417b5380f039b74ff0194be5c373d104f8a268997a2bc65ea987e88e0b426649932afb97754e71d99e5bcf, 0x39b74ff0194be5c2a9d784d85ea170778531203c83c07b26647328166e9642c2e00163b5298f91c0006e9049e49e1f3149e5cf3c7271d097183b0bcb3add9a0608d80896faa418e7102e0b406023a9f546fdc921ee1482e, 0xecd03046c06825aa03bc298901e43dc99dfcca381485e08e97550f374cfb2098e5e4446aed8a0cf3909b9e88e0d330000dd808412792787cc527973cf4b675bb340c831ce3aa416023b9d9880f65a428c74061c9c7425ea7, 0xea9ce3b33cb79f05a05c0c4b6236171ec2bc096e1057999bf724c990f6cda1482e2d87228ba8e3e438646c9e7d4e950beaac9f33dd3143ec43a2ed89199a0006eea79e50602bdc22089e1f314979e3938e84b8c1d85e59d6, 0xbb2946760778531204f641ceedc52266caccafd220001bb3c8eb406809bf724e640f693e14e6609a0bd958029d80006e80fdcecb48518e2093c93c3e629275a034181c9c7425c60ec301008ea7d500736e9fe03297cb872e, 0xe8bd4bb33d87caf7e0811d79c912a9d784d85ea7602d09813417802006cac010001ba23a14c480f20fa4cd8f64ee945a4849d8001e40b41680006ea789e475a0308f7f5b9ea732d214f980e6dd03297cb81ec2bc096e10f3, 0x2d217b541361e803c0e0194be5c373d4e65a096a9d8d4d85e97159fa325a974e6cbf2b04018001ba412792787cc524eb40683012c724128080882f6a701e0736e9fe03297cb86e757c63aa710a65b3378ff217aafe04908f, 0x3297cb86e72da00813be3ea3c7c734183ebc813b82b20bda4eff407f2f8074bcb0066383f51088e9f01605093326949002000088b680204fc7fa8c183ea9ddf18e6e400ac82f693bfd01f00e97ae1bcd2f2520d0675676e, 0x34b09437f25e8bc7c47c116d6f8074bd720dcd3363b85bdadddbb52c4c910000202d65b4000dd7c609c73720ea20ac82f693be7d60c277e80f8074bcbe3efe4c707ea2111d3e02c0a12664d2920060006e8220bda9c0e6dd, 0x1c276c8db57c003738192e097c0e6ddd4e00df18271cdc8015f518307d53b905ed277fa071f7c02420ceacedc03f545101a6a24b6936a265e8cbdea2d5ad74ca404885a8007517c609c73720056417b4c183ea9dceff40, 0x81105e023a9c0781cdba0652f970dce09df1f511cd064faf20d59d1415f6e7a4417b48032d4557551cdd6aaff6ddf92d6cadf090a4f8c82df96a0000655f81cdb77e40880fdba5c366ceb270af89dd0839e74e4f32b, 0x3040036bf0d04608c0074634860a0ef5030104cc0000305df1fd21c3040006e96a096008104f28313340c970039b74114990bda9d2fc290f3794c707e88f3b000425e699b00e019dfab05755f999a0000e01957fb6efcc25, 0xe44af53e2629332db80a5f2ca2dc1b51609f0d43d8aac3a870003d61542a8003d606c0d8003d616e2dc006e780fb77ae9aaa0f12c778519326a8006dddce9f1314999312d948a5f88e13c17516c873149b9aa00105bbc1aa, 0xff20a906054af413bcc301c80a472e292f3d2f75adc5b839c1037efd9e07bec4fd9b135aa9c4badddd5700017328f3203279b29b800dfb9cb6ee49dcfbfdfe41520c0ab90148e5c525e7a5eeb5b8881bec1cbb839c724, 0x292f3d2e996772ee925eb78eec813f05fb3c6580010604f055fe02a57af30c06e0e71c8081bf7ecf031f60e56a77628f19632c001fe41520c0ab972bd04ef30c0720292f3d2f75a83fb839c1037efd9e0627eae1ad9a9b53, 0x41813c157f80a95ebcc301b839c720206fdfb3c0f7d839797724e45a19cce820bed4d3f2a9cd81d00014927aee22266c0be1d13f59e0be002ec4900e8d4c003fc82aaf483027054f30c0720dc1ce397103e48fb391743, 0xa0f4dc2f8ef66d2642f800dfb9c8c3ee780fd7724eff20d055fe02a57a09de6180dc1ce390103e8cfdfb3c0c047098a472e292f3d2f75adc4fb072f24e4541e885371de1ed9bc9986bc04b28b706c65b3db530e817f3b85f, 0x816520a49827d839797724e44f3d2f05f0e89f1314999312d948a5f88e13c17516c873149b85f0014de2587b0e80037ee7230fb7773c07ebaff20a906055cb95e8277986039014979e97bad41fdc1ce081bf7ecf033a321c, 0x79860370738e5dc8081f24292f3d2f3ece44394a43f7ecf030c174604702f7e987355b9e03f5d81e17d0e5104fd9b154eb4d6ea9c2f80030f9277eee780fb77ae90682aff0152bd04ef30c06e0e71d1b901037efd9e06023, 0x933c042896586a2dc1b04fc264f4006fd20d055fe02a57a09de6180dc1ce3a3720206fdfb3c0c04702f9714979e97bad41f290609f60e5e49c88c39aa0be2002f800dfa1d03f656100001eb0800e80020a9067f80a95e827, 0x7f90548302a57a09d0f3cc301c80a472e292f3d2f75adc5b839c103e48fb3910b706d84ccb00020dcb9e9e49dfbbff73c07dbbd75fe41505409d5ec0c301c837014829240f9c182e48fb3ac72283fb884021ca0f44077a5f, 0x7efd9c9e8802e06588527c1df6689e8007f90548302ae5caf413a1e7986039014979e97bad41f1019277eeff291b8b70738207c91f67227ef2d818c3509e65b2b64d2ca2cd65701cb1928db386cb393b0ba4165f5d0cb000, 0x79860370738e8dc8081bf7ecf03011c0b291cb8a4bcf4bdd6b7118281efb072f24e4417c9e9aa2e065a5b54a21408c000314c712ccb00043c17f73c07dbbd75fe41520c0ab972bd04ef30c0720292f3d2f75a83fb839c103, 0xec24120202202203f6e9fe4bfb9efca09ad47bd2673e4f8a25474bb9d80b41518ebcacb598b61b3ec907d5a2e6a0a800649d5008c8d09134f04de89031f0a534c53a74c0a800649dfbb9e03eddeba41a0abfc054af413a1e, 0xbdaa00e6dd4be5c24ccec0be08e2711a12304dec1f709a2d68a02a000375f3149e3ba9f5418e2ad797b7be5ecc8fa0669b66d912fe2c20be0006e81c0bc008b502084a0697781956dcd2791d680d0613c3e61c9c7425c60, 0xdbac7f53ea8097010721044f13cb8ebe6830558a4ccd7cb267338220000652f970dce0880116a0400a93e76ba20638010001ba008b502084b9b0258e4e3a0a8bc4604d60e80cac19e5062669d680c9e1f376182441202022, 0xbca06996bf156cbbf9f3249a09ccbf479aa608813be3ea239a0c9f5e41ab3a282bedcf4882955ed3aab5a9cd0440002f00fdce0652f8022a25c0f1d1031d79596a2c0220721281a5de7f9f8b24460adb9f4d04e65fa3cd53, 0xdb2ab02f800dafc2cbe02a0000880ca5fdce008a89703c74402f00f0387f808edd63e0820d16d04ef8fa8b2b1cc7d79076ee59d14aa9057a5aab5af6939a088000194bfb9c011512e078e8818e0bc0451800f458070ff425, 0x40000e2ef032ad92f970dcf70aa9b249a09ccbf4792f8003739e32a280a811fe338bbc9e9c32d544085296b384f4001c39314406b16a0006701516240478c0781145875d184d04e6b30bf5176ae17c6f331e6b6889e800, 0x33b9cf1a2c4605100d2b65dfcf8113f1af179cd48220000717781956c04407a5f2e1b9e54b2465b342a9a732fd1e411000039b740ca5f2e1b9c2f00f022008a89e34588c28818e0445100d2ef27bcfa8485f2f8cb6dfedc, 0x9783809ff32e6a9ced11aa001c249f93f0007b0af24c979cc93997ea2e6080001101f5e09e97c9789cf991800007b0af5c6a2e680be00002203d2605eaf85909e80002203cf7a1049858abe1f242b4382f00002203c0e1fe, 0x43809df1f511cc7d79029e0569109b6994380006eee72140736e8192e012c724f2e3b060e44cd9321e61482d7e797188adabf2870000ddd50170b584b1c8412302789e475b8ec127f0f9a0375e12469df70f3541ad4db000, 0x6380e019dce08aa710a9748729b5ac034aff6dc25acc5af0595a438000c7022dcf538854ba022cc407b2d039b74ff0194be5c15b2ef300c90c15534d85e8d51efe7ca3a8bda2439b6f6621c001a9f5418e0059b39a1b6, 0xea2398faf20eddcb3a295520af4b5576939bad76dc252d6cad3e3e1323c62841440006380101cdba7f80ca5f2e1b9f746ea4383590f1e328897a9681f458a64e34c78f2452a9944000bbce1a96a129780018e9cd5388521e, 0xd51a9cf3ee180809df1f51e3e398379f5e41cb3a2a7753c417b49dfe8023cd2bf97c1c9474c114390974df5568b7952210ad332609b2ac000f2cb585993b0a82821c0000080e6dd0325c3739442a803f538113cf01013be3, 0x3ad018258e4825c753c460209cd3366a7d51d994f72ed36fe3af3b734efbb5baa0771a6595800e699b353ea804ef8fa88e63ebc814f02bd364d9dbe99d6eee161000930af263c9b2bcaf4000dd2880080e6dd0325c3739e6, 0xb1f5a01f339891924168220003740c81a56c0475380fd50ab00125f2e1b9cdb2c28084113c4f23acf9a0c149657031ea88e6d7ce1e7c0b4b6a7755755d34e9b4dbb4d32d19bfde50459388532d662609d7d8e6a60006ecf2, 0x5dea5af3d09338088000dd5585100101cdba7f80ca5f2e1b9f5400fd4eaf5a9abf84a170b5c08097010721048c09e2791d684208b8ec127f1d85f3406a9d59baf1a7292f55f12427ddd4bb329e51354d503e57be238bd1fa, 0x7d4ab37eb3cbcb5381041a5d3b86feac06a600355f0e968ab0006e7044628a8802039b740c970dd1ba8f30d643d53bb0128dd80755b2ef67779ca20000040736e9fe0325c373ee8dd4511560221ad2615e90a4f9bb00eab6, 0x1e6478c5080440000e6dd0325c373802044544c51441b4d4d5fedb84b79b8e4eb2db022a700200037773822288044de80f36e064b801cdba36b5398a2a2008ff25fe680695b2ef3b579cce1a922d2f09e91893c37a8ba9a, 0xd51b74a26cb42a7c87d49e7334dad633c52f681e9cf2830c597849f732001f1af262e4cf2e3d3001c3d4ba9700097d5b2efe7cdfeaa399000670d4b24a1d7182fb7f0000459880f65a8b1181446a6001642ccaaa51000011, 0x1e73c113e2598b2353edde3566d96b53732830f62e8a2f2794d1387d4f4f9f13f9a8d4c000dddfb4dad633c52f681782f28313c9e98001ba04773edb4c45cc1159b66203d9698e4be5c288408a7074ce7be257eb31646a7, 0xea21664c42a1cc7d48504ee589dd4f64920a47c9640ac703a555cf77a6003738022e69880e6db044f880cabf02203f6e9fe4be5c2a918ea20af60453839e74da9aa254b45dcc800023b6cc76e72e697cb8262a210229c1d3, 0x23ef4b5576920d028abba539a604c20e97b6ff67b4f76d6aa155e277c39e5d683059f9322364913507c003d61342680070ea7af84002be733b9c011734c40736d822032aff53ea8dba97cb8510a7079c102062dbb8413be3, 0x23ef4b5576920d028abba539a3a5edcf7550aadf0e79060b3e2364909cf4c000dd57ce67738022e69880e6db0440655f80f591a9f5425f2e065ce7bd331d7a41041a40c5b413be3ea3b878f8e63ebc83b772ce8a9dcaa905, 0x75b9e621e4c9f2b3db90dec93268270a28910940001101e4e09dc9e83e001ccee70045cd3101cdb60880cabf023a9c07ea84be5c15f2a254b07e8b9d37a663af4820834818b68277c7d47708e63ebc83b772ce8a9dcaa905, 0xd505cc0e6dd0325c24c18ebd20820d20604ef8fa8859dc2398faf20eddcb3a2a772aa4148fbd2d55da48340a2aee94e69841d2f6dfecf76d709713bdb000f8c138e6e4077de5981e3fb9d64173039b740ca5f2e13d8ea8c0, 0x42a7caf6d1766217ece3db001cf8ce116a1217e8b9f21c3305e98002c868268732353304acae8418e640001101fb9c012622e60736e8192e0aff6d822732f4f8d59ba10cb4e79d383ef6cb6b53bd2d4c000dddce03d646a7, 0x558a5e480001bad4c0d6e7004988b981c5de03c0c9704be045662b6591cf9ccbdb3af424701972bda9d98918888639a0d10558a5e22000943a9ea9d9a3ceb0a0244400097f65dc6a49098002cc2893048c425001cf9e9cd0, 0x343839a66cd4ea5cf3aacdc3011a80277c7d478f8e63ebc83b772c4eea7882e9bed2aa1db9dfb37adfa02c37c02425fa4a9680028859a04106813be3ea2398faf20eddcb3a295520af4b556b5ed2736508001ba639a0d10, 0x732f6caf1973af4242f8e084a854f942666246222490aa72854b9e7969b86020394d409df1f511cc7d666f20e59d153ba9e060415e969b489133b4f5576fa64efeb739ae9b9e1d09313e55e1d0001c3a9f4cd00037408918, 0xde9342ce2303e4a5acd0f298731da9b53000d4c258e48c1c753717ba2ed4c000dd7c7d4494c18c92b253683b09dbda433ea116d4c003c811622c006e7004988b981cdba0652f970d5003f53811590b31a9f34034ad977f3e, 0x7c7d477b2961c039a0c9f57d5443906ac4eed40e182bb997aec0ccd20aaa161a0b56647e7dc0a1d2d8c001d06806808c6e7662009661734c5da00e6dd3fc0652f970dd1baaa9d78591ae75feecdddbc00eef256cbbf9f324]
private def sub_c_0_3 : List Nat := [0x325c11620c2bd7aa4f0f257930e128006806808c6e7662b3131173dba7f92f970dd1ba9646ecdddbc00eef256cbbf9f6f46c68c2684c122cd8c000dddceb23746eadd8d8f9a66c03bafcb9a62ed15d0803249e4b26ce027, 0x716ecb3d900001aae644b4000375f18271cdc83a882b20bda4efc19d59dbb8ff5f3ebcd3366f699afa956ab36a145e5ae372be9658760992000387aad55a000af3db888002684c122d098006e70045cd311d0ed00736e9fe, 0xdba7f92f970dd1ba95b2efe7d0990aa303e55d19259c52c3828859a3863ca226ec20040000734b395d35cebf2013c813be3ea3c7c734193ebc8356277056417b49dfe81cf1fcbe01203a5e5c90061118160507d52d25139d, 0x42a8c0b21f2bda6719233b6ff426e3578ae9ae75feec52c7b48566ce69b86024c35469b4b5decb5cc39b18003a00080e019dcfba375118340d01a9b6384bbb3776f003bbc8806f46a6001b1b4034046373b315985cd31768, 0x2e1ba375363a5b242129c6a20af46b363001b9c016e8dd40640e1734c4741663536c74b56425f2e07b0af425a2e6394cd1084a00373802590d4d661734c4743b4553d97b447d490001da36e9fe4bfb9f746ea56cbbf9f426, 0x45b71adfee1808a8c3ca6d04ef8fa88f688d0bd7471f1cc1bcfa84e058c390775fe41dbb96277c93bfed711f20bc048340ae4bda4b29073034702cf4027910c440bfc1022000353005b9d661734c4743b401cdba7f80ca5f, 0xdba7f80ca5f2e1ba3752cc6a6d8c95131d8530cc72301115e0a26ec03aadb9f324aac220000dddcfb74957683fc4c661a304be5c3611c631c387746ea459ae75feecdddbc00ee6ce69bc95b2efe7c5a92f6f4aadccb61b24, 0x6a5adcc93227674f32dae975746516800dce42ae6637b03c5cf5cf24d409df1f515d2b0d058e63eb927962775504b08291fb3b8e474ab59f6838003e2641604a200031c4315e907001bb00f0f6001b9c011734c4743b401c, 0x3d857af50f2986af4855742899b39a01f56cbbf9f25e386c92848e041cd4116c049e4d4e0c556bda8584400009639230275e3b45cbfb530003779a66c04ef8fa8f1f1cc1be0c1f5e41d153b82b20bda4eff4011e69792c11, 0x2e7ba3756eede00740f6f256cbbf9f3245993437a2152017b480000ed1b74ff6e7dd1ba8c710c20f4424c6ec03aa58852ef677670a20001bbb9c011734c4743b401cdba7f80ca5f2e1ba375088510c147b2c820f54d1620c, 0xe589dc8292ced277cb4f4034afe5f00900ed60874bcb0a12812964c74ce9f2cc430003777eb63b367ae02425c6e6a592dac88600177d365e5094007175d33c9b18001bac85a6ebf32e4524fb530003587959a45a00373a62, 0xdd510c83eec20040000088dce008b9a623a1da00e019886afdf1320aa510c006e72e698bb46dd3fc5c39a10065a65d16a2c88730e218001bbb9c856dd6a76048a44393e21121c2bdc3010270277c7d4724f1f1cc7d79076e, 0x3fdba37510020fbb12f100000374b825fdce5cd31144ed1b74ff6e8dd5aff776f003a07b792b65dfcf9666f4887b0b61a5e65d6fd2f0002144aaba42646110c0032d4595d083800dce008b9a623a1da00e6dd3fc064b86e8, 0x4c4743b408828840221eec41c008000dde699b0b825fdce5cd31144ed1b74ff6bf03a0792f34d56cbbf9f3245993410aa30bdacc516d9c986a587020e41c0019691445b31e218000325c12f81cdce008b9a623a051044768, 0x3fd30c9892e2d5aff9a66c1e4359a6b2eb99605519ebdc30101826a04ef8fa8c46bd3c7c730f93ea0b105f5fe41dbb964a6e8afa88291f2b6f495340ad6f45f9daed3a4ec72f0880000736e9fe03297cb86e7dd1ba801173, 0x480b6e9fe2e15d1925ed200c85a83ea2000000e6dd0325c3739730043bf61ebf4047fa618f21ac98ae65815467aecfee125eb26a99000003740e6dd0325c3739730043bc0f01ddd1bab776f0de5bd361a624bfb08e3202, 0x20d028b29df2d23a49b3d7b04b3c44000e680736eee7004808779fe9863c86b26203297cb9970d85ba3756bfdddbc00e81ede4ad977acc5fa4c4e36f411040198ded6495e2e112f3db7ab70a6d1100006e81c5de0655b6e7, 0xdd1ba879088dd8aff6dac85f17a6f534c1100000e6dddce009010ef3fd30c790d64c45cc0c970cd9cd0442c85f17a996d746a7732c09ebdc3011350277c7d46f4f1f1cc7d5b1a0be41dbb96277dfb9277f90523f26780f69, 0x374016e71100457eacc01ebe1646a7d509880e6dd4043bcff4c3032aff6df2abd3548b5a422b49d90d8e48c13c8eb553e3b0620332d229732651181c2f669b5ac530c0e865a2b324000001cdbbb9c012021de7fa61819, 0x3297cb82b65de600c1324aa77b536273b424000001cdbbb9c012021de7fa618194be5c04400f022b217c2cc5fa4000d2b65de4bd74553bd4699261ec2bc6d8d05c293d45d9213f3e5d304400032e450d4ded2306824f12f, 0xe3b0620305760660192b2633c2264ce4994d488288d58970bb90bf834e45d9cc611aa001eb089112002f6da04e460000138277328b50000220259880f65a9090dd7c28800373802404222a7011662bf407b2d5f03bc0e1fe, 0x1e435844019dd1bab762bfdb708412de9af0c80800001bbb9c01202111538c501cdba3bcff4c30325c007ea7022be196afd6624029b5ac034aff6dd664845693b21b28954cb53204d97a6d096b51c9cc258e4209182791d6, 0xdc30113684ebd59257d888001b9c77a0203a0795b2ef25cc917eb319797b4b11ef4e65fa87182001b9c012021115399691722e0000e6dddce009010ef3fd30c6a8f21acbe2cfdea4d845c0001cdbbb9c012021de7fa618d5, 0x2a87980e9734c54400e800dcfba3756ec03aad807a372a85c1324bc930458c555003a0006eee70043bd0101cdba7f80ca5f2e1ba3754c3111538c50d51ac3c880117d73aff776f003a078c16f2de9b0d97079af170a1a9ed, 0x716608003cbdceb20b98021de0736e8192e065c8a4fa9f2319d6c2bcee141c2c9a22e0000c9704be0736eee70043bc441734c435753a0203ab217c51093079cb6c04bd4b09a62bfdb77a4800002a9b086a8004be5c37380f, 0xdc301013be3ea3c7c731f5ebfc83b772ce8a9dd4f15520af4b5576939a55cefeb5eb3d039e2bfdb7ca8a51a57f37a5ebbcb20c5b44762622eba0d362734060a14c2c06223324e0958ef0327100000f2c16050932faa4d4a2, 0xe589dcaa90523faabb4906814e94c08e99f53e676cee70a6d800019039b77738024043bc4401d4be5c0b9a621aa044805bf662cb4d314a000374806e70325c12f81cdba008778882e69886a811598bf753a0203ab217c1e7, 0x4e39b9073c2940640e6dd4043bc4401d5f097cb85eabd989cb6a1c4e73b8aadc69da379c2cf93a0000a5002dce0640e6dd4043bc4401d5f097cb85c24d8a246f5ea1ab4401041a2dbaa3538277c7d4770a061cc7d79076e, 0x2d2f494f6a82940640e6dd4043bc0eaf83fc97cb81d04d85ead09f21c2a69076fddfc0b163c298916002a853076a6f0f644e0097b276420f4bdcee804cbce1ce8000e1d51d2f0007ac14c29800d5733907000005b9d7ebe3, 0x6d6f8074bcb7f2a78a56e70043bc0e6dd0325c0e83312306830f1820ab0a4e80001ba00b73afd1106d8f36a73cf01013f1fdc3d44faa777c639b9072c20bda4eff4011fd14379a5e4b045b5be01d2f2debf5fe76419fcf6e, 0x5fa8380d2b65de6a497d504e65f8b11efa1c6d8001543cc35689a8941c000b801103e551324983a0000441b63cc740089b6000374441b63cda9cf3c0404fc7f70f513ea9ddf18e6e41cb082f693bfd0047f450de69792c11, 0x2e097c4401cdba009010ef03a6d8c51b785c52a10c438c20008a6e736e629016dd2e00440d2fd37aad9779a993d5408c0e13df68a218002a879a89dbf5130b80014a0320736eee70048087788803a97cb81b6842cb4cb9d0, 0x48087781d36c628dbc2ed4f186481e7808f8c138e6e41d4796105ed277cfaee14efd01f00e9797c7c483f9e79db8b4a9ee43aa0a566ce68b0b4da4476fa675bba617f3b4dfa4a8f13b82a89000170adfa8992000373819, 0x7d46d80061bba0a99351b6dc28e0db000d573f8db000dce628b9890032afd9061b2940000c81cdbbb9c012021de2200e9fe4be5c0a51b63146de1701137b184482bf83f86e5db4f48486ebe090000223738192e097c0e6dd, 0xdce009010ef1100752f9702e66dca51b62a879a898de9369900f9bd263278a50001ba52b9a6e73145cc48019039b74012021de2200e9fe2e1a9c08afd37a0695b2ef649540b11ef499439471f21c29ce6503327e6d990b50, 0x3a0002f559f4d8910006a73cf01013be3ea2b08731f5931c83b772ce8a55482bd2d55ad7b49cd41c0001041a2da09df1f51930398faf20eddcb3a295520af4b556b5ed2734db0003cc8106aa0e51265ecf8d50000640e6dd, 0xd508188f906308ff5b5e26e3e77fa03f98143a4c0c2122e45c00002dce064b825f039b74778884040757c14a1aa0457e890034ad977b2436c839221d05984bce8000dce8087781d65aad8b81d05fa4bea82732fc588f7d0e, 0x1d2045312c8200b30d32e8662680c15cc852af93b2a8061354800001ba064e82bf120c83739704be0736e8021de2210101d5f05286aea7db77a4b6c98040f8c138e6e4106bb7155d54e9770f513ea9dfa2bd22afcb082f69, 0xa1933283851100006e9170327415f890641b9cb825f039b74010ef1108080eaf829435753edbbd25b64c0207c609c73720835db8aaeaa74bb87a89f54efd15e9157e58417b4ea840c47c831847fadaf1371f3bfd01fcc0a, 0x21930c48000dce00877a02039b74ff0194be5c04401d5f0240a50d5d51a9ce82bfdb6c82f48208345b5030277c7d4770c98e3e398faf20eddcb13b95520a47f5576920d029d29df3023a7a03cb7f24030dced9dc1ea1a876, 0x39b740c9702183a64c100001b9cc508831c00877a02039b740ca5f2e0f27b01e61d20006a8277c7d44731008307d790723e800ac828e97c0354000277c7d44731f5e400acef8e9db0400001044f13c8a4be61aa0000781d, 0x26c00d7ea9e22f0d41605093394322382cb4d04a519722927ca50003add44faa9e833ab20c02c0a1267286447059694d5a13d83788f94a001aae6591f0007582a853c899257bac7c8793f2164e70e45c0008831db9c010ef, 0xe9233f929f5e8bc7d3bc19d59ce7a008f823cf082f697a4418c23e9ebf02b9d98eca12772210c220c0549382d4e0472d49f0fc6f46f48ca2ea68880001ba759f18271cdc8015f513eb0617c18e1de80a4c10c221aa353811, 0x7d21bf92f4011f044a576e31c3bd01435058138284c4c93bff8096522055f53981218440006abe1d270c08001ba6dd2ef457a5c84c707e68aa79e4d13d54a25d32409191d4e0957000374db9d67c61bfa88271cdc8015c18, 0x4ee0ac67f397a44148340ae4bd039e3d7797da4c273b11efa60894a22014f2484e1d3aa35387e68b0aa2393653c45c678003ac09df18e6e400afa8c18e9233c8371f3ea9de0ceace72f5de5f5f20b02b9df3ced3d15e9184, 0xd54d24dea3f83f30eb35688485693b540a894294f14a30d81123bba2af9ec28b8886b9401794a001aae78157001516a13b02940006e88831c0080e6dd3fc0652f970dce75813be3ea3c7c7306f831064faf5fe41d2756745, 0x77455f3d851524e4e1ad1109a740000dd11d05fa9ee1831cbba890463a40b713f8819d178fc2811fc85ec41023af390c88868bdedfd25ce3a69e0975e8c1d843701cdb60655f802dcebe0c70ef405b74ff17036e3a754011, 0x63bdefa2ee183040837752ea3c77713e5209182144127f1d8447f5e12469dec3fa8209708eb4579c864a549821843e126a8023aab01a3facd5a12115a4ec86e8516a53c7430267a30ce52a14c605edd62c14a00106370a47, 0x2e18173d9867295066282e6e916161000d59067a88e409704a79248774928abe7a0a2a461ad2305ae4b24a0e0010139c8277c6398e80001ba2203f0cf039b6c0cabf31db9c010ef405b74ff25f2e1cb84771fe4305e06753, 0x68cdaf56419ea33c93c3e67abce205871e9412e3076111a3920925b7fa1fb6dabf4047fa041e753b59b552422b49d90dba61ae434b53d07d8feba19034bb6c301d6841cb08b5000039b6c0cabf11063b738021de80b6e9fe, 0x5a131360de04127c9a1610400006e9d0d590644407e005b9d7c18e1de0736e8194be5c24c10c022bf4b5447a2013144a8ea265e8af1972b36848c3417d45a8000dd1106380e6dddce008778192e126086011d50743a940c, 0x226f60fceb976908ad276041020f3a9dd54e986b90d7a0fb1fd743206976d8415c075a161248494d58abe200a2e4a1ae4905a080000ddd59067a8cf24f0f9ba504b8c1d847241280c220c701cdba7f80ca5f2e111e89d0a, 0x83040ba8ee2208cae033f888ed2417e99768ee35b8710003746781cdb60655f888dce00877a02dba7f8b807e294f2de79d0d59d492dc190e3033a8f4a6d612c724604f13c9fec12ec2f9846bd5e7102da316a3146dc74ea8, 0x3c0617b2f477b8fee00bda23209e09bfa83a87474800e41d08748e5e86f40748000923a4f0183e50fcba290d001c83913d07d9cea0488f7f5cb6079fc4fa3a4006d7e16084108001aa377366a831cfc1e5f2e11d05fa9b1d, 0xd76ecc240001aa374813e39e50613c404e3b0003f18ee8acafa976604311defa1905f02dda345d340bc003e309704b9071d80052424745ea41b9e7bdf3c00879777b1d2ff5ef10623a08400049ec2f44748e9001c80868e9, 0x80012e304f280d04bb0c1805f031ea88e6d6d1b9c3cfd3702e0b08deaaedd4eeb788eee01684c05da65a4c15206fb39104f090005b9001001cd3366a7d51adf4d3b874ba672869b74cea9d6e4c6e3bf72d665764e71e0e70, 0xe3e4386c1363ebda60bf407afd7fa2a9e34a441f041120dceda29170e20006e8d51101f80e0194be5c0800cf0401c400f20090080001dfe840bdf1f5120bda4240000963920902f0003746a87e0e3cd3366a831c40b8ebe3, 0x204f8e791d680c41025f1d31db0b5471fe42249fc08f34ed25ec0cf86b1781684dc93445c90d8000377901027c73c8eb40611ef620c04b0a214818c99a239242637e8b033c000d51ba12017bcb04ef8fa88e60564144731d, 0x1ba3544407e31db9c010ef4040736e9fe03297cb80202e698a4c510d85aa038f20205c75f184b2091813c4f23add860c0d8e5dd539c3cb79fd9a05c0c53a237553a61aef41f674319f0d62f02d09b92688b920400006ef20, 0x4988fda0fa9403c7b331110bf6f20cf001c2d69888000080440200001c482088000f8c8107100007396020001ab20cf5105fc800e000dcfba00c800dce064b801c3fdb74012021de220c7090041a9c861009305cc01000, 0x96dc488612ecaf5d2bc3312337b4ae9342940006eb582680006eb2e2320025cd4d23045c0070b5a0440002c81d240086800a992e08a100000830f615ea163a4000f240930c6c000db3c2d328d7000534c3970dce8080ceea, 0x1afb9cc397029bc4867a021de067756dd96c36086ebfa5a3d9779103602217ef1322e8e8f94c3a1c430a5281ae8cc6f69a8b8d854b5185294000c19ed30a002023e320460c001614da5a800418ea20bf90161000bf5010ef, 0xe40874000203da8390ca19000073b1a19000584fe20e000357a49fc000073b71ed00060ce82163be0020c4f27c6408e80004043bc6c10d3500006794d30e5c373a020042217ede4680cc48c5bfae83451d4b934a00001175, 0x75a001ab3586b0000b0a776b0001329f56ac0019584865c0039032b00087413aff000b409066c5a6001611225a0001f182fe40b080006fa409f4002650dfc95368000def8c17f200de003a882fe409940021d5fe9280002f, 0x1bad16640006568779e49c000877afc61000bfd97358e3f04847c21000cad0ef4082400037bf27e4001611268020010eb0760e0010eac2203000001610600c0002650dfb7df30002ea35e25be0000cad0ebad75a0006af6d, 0x30e5c3738efcd8f98d2a8803cb5507af85900c2f1df322900183ce580234569e319964324781e00008077a194dad5ba2bf28430457ff1f8c2cb9ac49c824be2f191432ecb6df90c99128e18885be8269b8c84d6e6ba65800, 0x2c2b35668002c2b52668000400086b8cf033b9f7514a34a3d8b814d41eb20c3af8bc6cb4ba9a81a36fc86305511c4877df3abe77d0ca4a4db9253ead303d28cd581e000080010cf5ffc7d9735875a0d9f021920cb5cba94d, 0x7402b8570014dcd6d41001bf77f5400001c66753da7c0006ec06a7a001eb0420840029b97f2fe0038e902a6e000389d6a4000038a789fc00038c609e0002674e6dc53b0001029cc002793e3205338004cd59b23d66800, 0x7f475a0225cbf6970000dd1abdc2fd8001ba7dcfb8005ff712e20003a1ce2e20001bbd52da8009ccfe2ce800a6fd86b80007ac20c418003a0194328003a0c45888003a0146a38001bad06a28000ae1facb5420003743f07e, 0xa3f495cc01e00181692d250018168fd1f0000bdf1902c0a000389f73ee0010cd20bf94f9e8891c08002905fca7d7f00053734f7f000020e694829f4ec9e15c2cebfcb6b7112e40b6a8a9f5bdfb0001c52e25c0007dfa1a78, 0x350346df90c60aa23890efb4a3a40f2cd9d93c27f5202fe1096aace4eb4fbbae78c935016ed41a3d28d5173403ea8c881b035248c2fe4b8a550aa2be0b3151d8895d0cb7ac41dfbc0846afe091226396099f78c440c29546, 0x60aa23890ef59b3b27817f5aab393af75cf1926a0541a3d28c9073403e6c181083d7c44c32c8f106000e82fe2260015185fc974383288300074183065000080010d719e06773eea2946947b17029a83d641875f178d96975, 0x30e5c0a6f1219e3bc0ceea00435cba94a34aa21828f641ebe1645e365a6a068dbf21807841df359a865253074da9f40f00022619647acd000078010d719e06773eea2946947b17029a83d641875f178d96975350346df90c, 0x1aaff97f000656fe5668001aaf2d3c8002c20d41a8007900d41a8004cbda4d28009d8528a5000a6e5d8a500020045f8995e3d87ca868cf000384f94b91060037397030e5340f00f023c5107ac8598cc48c27903c000106e7, 0x7fc0017f16ba16fe40021d2d65ac001614ccbf80070f4cc99800020022592afea7d505297f9ed41ccb9ab3587cc6950c835e3e9e7a29f982527166a6d82b185f92fe81a6117b850443594e56aa8da5557b800656554aa800, 0x2c869a5c91432ebde4dbf99d93c27f52006d5c133d3e32d12e85e49a8e1de4cd40e05495b608f653675fe457e5c4c9e7d634ba4c8000d579ef3c006058af15c00547c933fa099f70a43cdff5250019073be7c6e3c1344706, 0x7d951800020a414f83bcec9e15c24d1f74b9d0dfe5fc692caa2c49a0014829f07711ed1d94c57934000104985fecb9ab3587cc5ad7f035e3e9e60959fa2112d66d450aafa97ba857f20006ac9a5ee000106a702203f541a0, 0x875610f41e8000104987f33b27852006d5c133d3e32d12f24d479335038149ab3f495b656382b82c7abd1a421507a800040f9ab2903e5d7130460b00181792608001817af565000082764f01cb5c2a341520758c00605, 0xdd99353d1ab2eb2a28f2a8cac0006aca8950002882df2ea0472680058487476e39001cd13dcd52b58980001c9ab3540061d989264a6e20000072624c400149738e736fd874006fdce549400693d2da5dc8d21000874273f9, 0x5f0b22f1a7d0000830e970a423bd01649c40b4f13401c9434484e390040d40ceea4329b57ff1f65cd61d69062ea9f56be4e59732f5cebfa5aefc919b0d82575c3bbb753a153e800a21934ba80fc9a0000ceea0043bdab32e, 0x40bff8fb2e6b1049f32cd4f3925fcc800aa0c13eaf7cf7355b827d00148477a02c93877102d3c4c34484e39033ba801656c9b9b0b814d4fa83ea500f1eccc4442fdbc89f40061da423bd016201a242724e392e09f407b0c, 0xdcebe17ea02e217cf6e9fe19e3be5b1734c5a9f5401e005434af19797157d741a66623d4c714a5fe7b50732e6b0f997f035e3e9e5d6c1259b67c7a4c32aa81cdb21be544e2e627e4fa0c6148760a193320e44ca0e147a800, 0x26404596ad3034ad97792f996001a62a2b98b4c006a7d50bfa764f04ce4c8006e7022bf407af8405c42f9edd3fc3d46f1ec9703d400011dce03d7c2fd405c42f9edd3fc20c678ef96c5cd3101e0044c87a8f500008007811, 0x512008990f54be0457eaf8d50079010efa20638a52ff65cd61f31a5433c7dd6c12938b360aad7996ba24f1828590d429e4958f93b6588c9ab3f3100006567666a80043a14c298002c2608c10001aa608c100001fb9d44802, 0x2e795a4f1185d110e65edb698a8a0f98e0fd9624dc47436569ecd0aa6d6b32d0e11b910c0021d1b8370006599d93c24fb033004d32d0003a0c0d818003a01332c8009772d95fe58000024079b7cac0001000f4d87b06f6e7, 0xc82e0d3e8000df4668c8000044c87aa5fdce0457e80f5f007944c4337a592884cb31d10c0000f4d87b06f6e751200899011994461743d965a069a62a2b9932c0000f4d8378011321ea97f738115fabe353ea803c80877e20, 0x65cd62092ffe3efe43b649a3393320b83a32000100112c8680016a829486536b2e6b10497ff1f75ba9c1a9ed31c4c87aa5fdcebf40781e4043bccbb2d7b36fc0d34c57f7315f276a9f604aaeaa74a9f418c297f21da8ce4c, 0x6f39313e8001bad89b1000040044d0002d505297ff1f65cd62093e659a9e5071ed31d10c990f54bfb9d7e80f5f0079010ef4fb7b2d0d9fb845e87a4c32aa6d903b2054b7328cc350aa1e97be7bcef905b927d0000810ca6d, 0xaa1e97be7bcef905b9519000450cbd0d93c385ec80004000b5414a84286536b56e8b04597358824bff8fbad8863d7738115fa03d7c01e3405913ea6251d6848a19765af669b5ac034b49a62bfc3e4d1b149fd9dbf5cbb59, 0x8c304966c9c34a838f698e8864c87aa5fdce0457e80f5f0079010ef4faf66cfdc21e930caa9b640ec828c97abd8ba0c142c86a23029e09c9335563e4e4fa000102ffe3ecb9ac4127ccb353cafd4043be86d1951ca961adcc, 0x2643d52fee7022bf407af8d50079010ef31c5297f9ed65cd61f3219e3eeb60aad74fa62a8ce5637b6fe86bd9b3e3d261955d6ac8152dcc4fa00007811caca25471bda2f46400020005aa0a52ffe3ecb9ac3ad7cc8660aad7, 0xa2813426800c0b4528a0000e2f63330004be00b738030fd517323eadfb99400071cc99900018e096392301d6e8c0b710261855968866a8cc8000bb26788f968003e3c133cb10000e3bb88b8e090008740180300008221802, 0x5d126332d9f1e815c26cfea4111dd30f3a7d51b384131cbcbae236c815821e8d1609e9f4006051259c000498a203d02bcec9e111f2c82d933926a384dccf1754984d0018162ec5d001815e86670014829f4fee8623f33413, 0xb4a3d2619b654bcaae627d001b9c078114be008996d5c10639ea5042c932f38800886f52899bd513443040002f465cdb959a2141547443000080011321ea97f738115fa03d7c6a7d5007877c434fb44caf17a32e6def6159, 0x2640477397a32f7b174159662ffe82cc051d7315281a56c8949fcc1ce20019066ce69a65dc352d6f32c000dd6a4d48000022643d52fee7022bf407af8d50079010ef4fbb570418e2959c4bd19736f7b0acb317ff41665a8e, 0x3db9c078111ea97d3e909dbab7c7a800040008990f54bfb9c08afd01ebe35401e4fa7f96fed5c10638a52ff65cd59ac3e64330878ff4575a9b60ac115af32f38bd4a08680b2289a0db3d96ad30349f40025f01e7fb6a802, 0xe1d2ae558001bdb9d44b051e4008baf3403ead98133b0bf7b6a2b5095b74151e73001aaf874ad95a0006eb506a00000117503db9c77c9836f41a4d8dece2000ba8d7a274180001edcebe36a8022ea35d7eadfc104253e800, 0x544aff77cbbde256a9b5acde7bd5d887ea8af0a18c4ec65a4c4088100187ee82d19d93c13969300058568ad10003759e3c2000c1656cab785b11d8e857159037b3b10016b182bc2777b15d93c4d0d979c5b77c80f08006ab, 0xe3eeb72482dd2c0007967160aa21020022ea35c0f6e74043bc0ceea03fbb4906ef9a3bcd1115adea83dd88650fcbfd9735849511f8fbadc920b7398004d837b73a89212c157c0f51e4008ba8d74043bc0ceeabe79cf76920, 0xd30bfd973566b0f9b8fa7955f0496685b95c204000d595d2b8001df2279d951dd069ad42be698000375a6b4d0012b623c31872276696409d9bf416e97000072694d2001aae694d2000f204e89d0001943f2ff65cd6125447, 0x648362a822510200373ee8dd4008a898a2e74b47b110110ceda055042179ef6afd4fa000100f503c008ba8d7a06810796e74043bd7c6d54faa2182e71213579448dea205ccc51b7b7e2073991067617ea822541fa5a56e97, 0x2e7260f0a5f033bab5cebfa5a3db766eede0bf498ef2973bd0b26c3e9eb26762f9d5b4d564800a6e5ef568003a0be57c8002c2b25648000043d4ba8d703db9d010ef033baa81881a5a3d8882fd19ca3a881733149f6df909, 0xb3e65f5d8003fdb7773a02e212e35b00022837acfeb4000430c749836e0a6858de592000010f52ea35c0f6e74043bc40a5f1a2787548d82e7260862c95f1c41fb0e997065c6f59f1020000f0021ea5d7738ef102345016a9, 0x430000105ecaaa77d7fa0e65cd59ac3e6801c7d57c1259b3f50c2180003567ecfd00037590b210017330fd814d47af640003067acf58002c29a935000dcea2551320b99b140013137b27b62000ae8076171b7d7c0006bd06, 0xa1db3400350642faa000004302076e8021ea5d40f6e71de4313ec986a6003738ef4042076e8f53fc360011751ae0797c0e9593ad35b25fce3aed44d102e6628dbebed88a2182ec5e6807c88264649b21a9b5064327d0c26c, 0x8429b535030e3eeb6f5be006db46e7165d9e00369965e02594006fddffb4c0021d5d9b44006e740406775218a5a3d840aef1ea008882fd6497b5989a0d9a07b6eeece68462001fe1ae3be5b6c803bb3c0026251d540b11ef, 0x50267041f13a1db5c000021af6feba25f47445f6980004006773eea4303da96eecdddbc3796f4e699b17e8f500444040aef3fdb74ba8d703c80877b24bdacc48c1a0801b36e66cf2e7b0a4c6c34bf95ec09eb5fecb9ac219, 0xdd40087a8d7103b74ff218d7f4b47b6ecdddbc3796f46a7b3f6ba6251dcccfdc2e314cc761a8a23371840800ae80761749032f0b8006cfdce067752181ecbf47a802a5a44040aef3fdb74ba81e4043bf6998a663b0af6a5f, 0x84292936f1f75b7396a913000c15442749d93c13aa740005853a274000a24dbd066a600373819dd4008408881ecbe0ba8d703c80877c981e5d7474eb41ebb092ff1097086000002dce98944f33d763d40001edce80877819, 0x4043bc0ceea00435cba888510c147b2182e6628dbea9a0d9c5a98de3d83cadf8e2ebbb175b66ce6807d7791025c9902fb24979b20b135064327d51a74b4444e625206234fa861932260029b993326000101135fecb9ac219, 0x608c100011301fb9c0f0115f0bf440a732fc86144acc1de80b54d053fc83c01132d4faa2d105f4956b00d14adb6afd68deb641c72dfe582893100000226403f73d1031595adfd13d8a17c0d24a000f66d0a180002040f6e7, 0x3c0457c2fd1029ccbf218512b3077a02d53414ff20f0044cb53ea8988bbe9b5ac034afc894ec29484569510aa062a620003a060d08a11000b45820fe1b73bc89000db3b6b86f091b63dc8959e1b60016121d1fc3f80021d, 0x6acd610cc214dbc7fa2bad822b55b151cd9cfe5bcb9786b0df2664113c9280006fa39470006a8005480a553e49467a8724a0014dccf19e000008996a701faa177d36b5806b6daa257e448a5303a15678c8dce00044c07ee7, 0x988b1e23c358931b02988c2abc03816b57fcafda7dcea9f6f53b289b996f400642c9ce12e70002c20b262000041b9c40913022b300781e4e63bd016a95fa5fa829fe41ebe354002430a246f1ec989739bfd36b589297fb2e, 0x36f260268f3ce16d6e216c82c1340000f51237a8849ecadad8001130229288c6e76622056600f03c9cc77a02d52bf4bf5053fc83d7c002265a9f542ff3da839973566b086666835e43c7d2e9f975b048833ea8c2b5f7ed40, 0xa145b2dadc482d02c172aecdf93d6b24a00139a1216c000008996a702263b73918ccbadb2b5132260004081edce80877802227aa007811d4e4c97c2fd5989ccbf6a9a0a7f907a4a2316f67614a5aa0da23eb67b344ee159f, 0x3db9d010ef033ba80104d31c9284410c1ed26338973d521340004d31c2040f6e74043bc016a801e047539325f0bf5662732fc1fb54d0588e7f907913430a246f6b6a2195a4d8dc9d948332001cb2b576daa227727f2c15a, 0x4940027617f2fe0001004d1a2424010d7033b9f750811103db6e81e5f157944e4d3156fcdb9731bdb54bad034083c982a884043bf399100beceea822541fa5a56e97d30bfd973566b0f9b8fa7955f0496685b95c83c00081, 0x5be0780004d1a3b748488103db9d010ef033ba8010d72ea22281a8860a3d93a0f2408be2af2891bc9b32698a36f6fd07d05b315165697f495a5e18de3108204000dd108210000205fecb9ab3587cdc7d3caaf824b342dcae, 0x760013617a89083c00002265a9c07ee703d9b440a8951d57a89a0c2f465e21dc22b2d86e30ffbc3b02a281a56c75c91b1555979de108100007b73d10b2a6284080003db9e81595314134006e703c13484edd1a220407811]
private def sub_c_0_4 : List Nat := [0x7ccb36052798424c8c7596d4e03c0f6e7abd709060fa32ecb5865bfa32a3a8b9a02c85facc0ff60f302e540105b90b2720f52ab883203bd7bae9ce86d7899ef22489d78ec989b7670fcd342e7a3a6c60e2d3c102000b083b, 0x58e0b72164e41ea5571064076bdf5ec9fd74df436bc491220400132d4faa2e15c631c1f88c1a0a8b261f50f4dfb9916b000512cb5b09c5000080016a8102528f6a0e6ac7e7a2affe3f18606b2e6b0eb50c9065ae9b5f9412, 0x1faa00f1daa6d6b00d2d257e060895fd5ac0001000226403f546e703d9b426a7ca32a254755e1028307d1c5bc39d56b197a2745ca51a02c85f97fb2e6acd61f32198429b6cc71f4f3d15d6c12814b34830ff60eb5e605ca, 0x5ffc7d9735875a864832d710308536b56e8b04665c123da5f8b21a001e8308a109d4fb9c0f66d08e74c0c222c6d79ac0ad82ab301a16aa1ff4dad63955a4c13675eda7867589800656674ce8005ffc7d9735875a008996a7, 0x87532ac20e0f640000fdce07b36d04a2e830acb420340616c5e66840004090901fb9c0f66d237b99a1000dcea3a8ca7c1024240113201faa00f66d08e65e89d0494f45ca52d696cc4c0d342237b998980004000b5414a, 0x75ab5e10c119972713ca5de4263a8c9cf44406ea7d81c6cb6caab07aab3035551c270c22b9bd9c9cdfaf7e4c9d22321642494ea4a70ca86ea255c6c3a8fe2784a800c859e5bab7500035670ce100099697ca70003743ac24, 0x2aa4f96f3b8aa1616c15e69e2b49c920bb102540021d41682c002c227c4f800020dcea380795e2f4566828ff7fe07b3688121211d3e4b6005aa0a52ffe3ecb9ac4127ccb35071ed6ac7e7a2c6181a884d2a1920c9b5f9184, 0xcda11cc714a5fecb9ac71f75a254ed2d6a6c06ad2da85a4c115f81bbfa25400020005aa0a52ffe3ecb9ac3ad4324196b8818429b5ab74582332e4e20e3da974c7313dcea393e10903d9b423cb66842573601ad6ba6592225, 0x44cb53ea8a0744e4c15e2f510c7a1591ff3b2780570ca82df542444a00373d194f820484802265a9c07ea862625681d13930578bd4431e85647fcec9e015c32a0b7d50904a800a6f96905800dcea393e0810044cb5401e, 0x8437790a8ff3da839ab1f9e8abff8fc6181b0441a95e2f4566aad1c99afaa12327907210310c56116a72f37e7b3939a10007ac3146280043a188310007ac188310001bac9d938000409b58980001fb9c4ab2da329f040909, 0x5af08608a5dd4e0d77389566203d96a8ea329f04090926407b3684742ac1eef342a0945d060fa0c45679aa0f878b8a1207640e6dac94a75b0888ee1dd66aa4ab666e5ef9edbb2220003759ab35000cacee1dc0000810ca6d, 0xe3f18597358824f99669ed41cd58fca5d4326943ca928530e57b8762aa81f265abc839ecee375b24e11a10001ba1e43c80004000b542252945ad7ff1f65cd62093e659a838f6b563f3d1630c0d4426950c9064dafc8c23ad, 0xa329f04090926411c0f16b445416d41642fc8307d5552f4d09baefda8109193c3e41f2103d0620c872aef37691229066702b56ff9bf22a2ab1b1110007ac330660007ac290520001ab281bb0004cbdd1ba800041414b5aff, 0xe43bf6a042464f0a507c840f41e431064395779bb489148333815ab7fcdf9151558d833000020005aa11294a5ffc7d9735875a864832d74dad5ba2bf284304630c127ccb34f6a0e3f29e52ef21d4e0d77389566203d96a8e, 0xb4d778aaae2b1ad080021d0d81b00018e04b67d7ff1f8c2cb9ac4123da839ab1f9a0a564664a70f30a43b5a6b5671c6600065671ce38000405ea828fa4329b5ab7457e508608affe3f18597358824f99669ed41c7e53ca5d, 0x8f355666ad57d577a120629061b0002151fe63acf8fa04a86589b56e8afca10c115fe564bd342848c9d07c840c472aef4890d81b0002ffe3f1850c90665cd62093ad3da839ab1f94bac4e1098e94f27c3c83b8530f43b06c, 0x102424362891bd40b2b1bd7a92787f86c0002048480f03db9c36502cac6f6825171f45143600010242401132d4e03f5401edce9f28ca8e12acb598a2531c5297fb2e6b086610b1306bc7dd69065ae88acf8251983fd0a86c, 0x51c4728152d36e1b00006c00435cbad0308a07b73d05341b5acc10912a000360021ae5d68184511006773eea102a254752d220338408000d80086b975a061140f019dcfbaa8104d37a4268291ca5b820f608100007b7380f, 0xdce1353e0d7a063c80ceea1ecd4e4c109513418cbdc22f45798281e51e9d24787ea8b11f0ad55102dd66209500060cf9881000008360112ea06773eea1ec07a8104d36e426830e21bc1340001e033b9f750020d820683095, 0x34512416e492ca134005373446880048f5fecb9ab35819c38b8fa795250488e1450b70b61e09d31a0006aca528a000102cd2380000e0e21c400355cd91c4000103e619c0006e88b1160006e98d219078660000041b008975, 0x4f40440781e57eb616d9fba5613484ea92640006b93212a000f09fe29a1343600003c06773eea0059b436011510c147b0d72eb40c7920409a9f144b53a0d260af19721365ee10fa12b718665451177864798d9d94829f343, 0x3db9efeabf2ee9a56c2dba1062b8db20698d3f0ab420008880880f03c00b739f30549c2d9509e305ccc571b44a0013d01e005b9d311e34f84cafe9f356c7ec268d1d52888005aca6da9f542d15a53b0f9800dce9f0f1a62, 0x6d280000dd664cc80004ddbbb9cf1a7c3fc361311fb03c0677500285c76a96a891eb4187d17a93fcd00fb502302231b4c04128eac08f500060ce82094120000f6db6418da4f80009bb7486011226681ea00044a8880880f, 0x85d27e53f34c6d3668e000dce9f026edd930988fd9e33fc07b538d821928182b31230682173ea93f29f9a6369b3280001d05d5364004ce0e3d3653800dce9f026edd931a9c86520a7d3b0010f5662cc9444996699673ec47, 0xdce988269fb4f878c0f51c6643d40781151344ccbdc23b406b6db4f57f7987a800a414fa7604ddba00b73b31664a224cb34a81967bac4706ccc8004ecdce988269fb4f878cff6dd03c00982b31230681f565988e15c1b6a8, 0x9bb7773a7c4c47ed992ffe3ecb9ac41219c471d6c982d686589bd43c67f80f3312306821718293f11f9a0368012831b2e96640010eae95d200037d159400017ff1f65cd62090ce238eb75401106c460d0447304cc8004a0, 0x1eabfd973566b03390cc21627c7fa2c122390459928860a22db36d4342a3dfc9829404cc7a8005844cc99800dce9f026edd9305ac0f00288f1241aa8fa2aa3c00265a2b4540070ea734540032b342684000dd6ccd9800002, 0x84aa3c0001134046004eb6a2144f2b194000044d00096621376e81e01faa1311e34f87ee8ca8951d45caf1971eb708a52d63b4bfd97358b3f4d80d71f75a4cd696db57f7f49980043a65099800dce988269fb4f9b764c3d4, 0x19632c0032e03cbddbab8b7a80006aca26640010cb136add15f9421822cb9ac412d50078088096636687a5bf340460269fedba03e16436117285f56db544a977ed1751e73d6b53c33ec90ceece5ac00198b4fc6eb580021d, 0xe8aeb4834115af32ee62d62e72a40d6dbe36b58002ffe3ecb9ac41219c471ab7454f204404b31b7e6808c04d3fdb775380f5ac142123327d4f51ce8cb788add5e65023eabddf0c492cb58003c81883100001c23e47c003c8, 0x226808c009662134ff6dd03c03f54133b356fcca14a5fe7b5973566b086610b131e8b5b8ff4575a4191615e3d90456bc9ea2f32d5e5cc986a94aaeb5266000088096624cedf84d03da9f542ff65cd59ac219842c4c1af1f, 0xae00064cedb39f4e0b672eb6b7113cbcf32905a05ad68180b94888d98b90c7476226f8120504fa2c00c0002026e4dc000201d03a0001834b6b5800020266650004ceecc4cc0004ddba044049a0266638899944c47ec89800, 0x3fdb740f6a702203c04ea831c1fa23803a20544b998acac6f46d4b6a26378f66b69363846e520003b6d5fc1fe372ed9034c4375f000800d4e1f8c744709a7fb6e81e01e025311e34f9465449fb93144c01cec9e13fa90659, 0xe357ae8bb2d1b83844196c304faa1637590028c278001bac94b60001bacf14bdc21b800026edb3fdb740881edceafcbbadba1020f2b1bda2e13c0004d3fdb740f00f013440a89733159586d4b6b7f44ced6c50340b80004d, 0x822cb9ac412d4f6b16884ddb60440781edce13f8c2a54d37aefeb622e7b38ced3c39e74e8b84f00000b540952260041714a5ffc7d973588243388e6a75a20d426edb3fdb740880f03db9ed904fbfa5cd6650804473ce9d9b, 0x3d89b1514b8b5d6c95f8f455ac966391f2e65577ed4098808a4059b0621e43d7027fc13c006db5ffc7d9735875a03f5401e004a8ad7325a6cc11695fd64a0000f2ef0bf6c992800005aa04a9130020b8a5421432c4dab745, 0x6845cc1127a8040456600f5908968459b39e74cbbb3165b7ac8fa5f09ef4c8f8004f404407e1564813cf089bbd8ba10acb923e002d604ddb60084a9130027fb6eea701faa00f6e705c5297f9ed65cd601af1f75b048278de, 0x9b5512f9e1649d2d1100009e9e80880f0042540f6e72e662b8db20e316b88faef09b7852f9550016b29b6a7d50c118191f0009e80780212a07b73a2244ad08b982223e9f95126922613c00deb6486a6e104f000079116e7, 0x440000f2142ee9a684214000078113e209e9eb5400212a88a9b11fa0f6b8c714a57cbfd0732e6acd60672191fdc7dd6c12814470832255ae8531d2bf556850000d59f6afc002be44a894002764d32fd1280002207977f3e, 0xa3200d77d36b5847c890db2952ee9c15a04400373a621a3cccaa80009e03c0cee7dd5bb777a7ad4e0440109503c556010224287cd77ab662bbc826ef43c29fba5daea1166f8d1cf3a7b0e9a8791fe85614cb9848faa66865, 0x9a97cf0f116405553f0d100425773951459478c75cc662cb4895352f57b25c2731bd6847b80002203cbf1591069b2d0912000044079cf3a74d47b800e13b687b84f0009eb53ea80042540f6e709e089311e34f84c8aa84d, 0x97cb804d1ee0000880fdce9e811208db613c0c01b09a97c689e11ee44a9a9642fd7ce5cac8255960110001ee9e8116db09a78468a5f02206c0781809e8237395e2f57ce5c2cc579960890004f408b6d80f0300440d8f7, 0xdce47ef9ac84d846f5c132dcc7848f8000440680791fbe646d36011dce20c9950d460683898336484c8000220340440781edceb213611b96dae37373d2640000881edce5f966535d7047c000f701e42468b0cb2f78d36112, 0x274194f9beaaa929c1c80043308589b072757789d0005844e89d0009de7cc1a8f40730ec1c8002c20e41c80012b3b27814a2f09ae8f1f30014dcbc178001b9d161510042540f50731dad2cfcb84d84c8000220340440781e, 0x1bc9cf366a7d5000b8b3240728257fb2e6b086610b1360e4eb8fbadbbd3bd6d0390000781101a09a557739e11ee0448f8ff42b2e56600f2fd2795e4b62a3cf88a1321bdcd3366a8004528f9a099317f5dea09001cd336039, 0x1e80037384d3c23dc0891f1fe8565cacc01e5fa4f2bc96c5441101a5025579a66cd500088d839662c4192400ba187cf9a6a0720001101a01e46f738111ee47c7fa1509a7865c97e93caf1664b62a25548a13236c07b9f13f, 0x1bcaf25b1512646d81cde31e9480a5065930fa9dac24818f561c13a412852e23cf76905a05ad6d6fa6821a2277133f4c93707200387a844440006eb284280006e88e4120006eb6b2740000897ed4faa01accd1e90d9f5424, 0x30e134f0cb827fb9d5e01e2aa75f2b281a12044acea70043fd0acb95992d8991b61e819581aac23e0007b81103db9c8fa1507261ca6eb822eb301c8000223dc8fa151fe08b366a701faa0016e709a784aacb92fcb324f114, 0x96ccc48c400265740db27f1e9265f54ec9e05282b9f3116b554044bc3f79a1a65cc92536531d1e3f9c0330a81f1a081c8003d7cbadadc414cf3ef440b5ac10553d903a20029b9d129a0001101a01e4481c95e2f43dccbde3, 0x6b086610b1399bc7fa2bad20d0456aad77e732f4cae9c6eb7af5b314e0b4af00f40000880d734cd9a9c0880fd500084a81edce3dc89039cac578bd1973ae566f1987648134f09555032e39f5091bcaf09f91fbe69cd665a1, 0x2aa00cfd9da22711c16b2d430fcecf8650060029053e005aa2760362940880d32430ebbf6ef34cd82540f6e7a21b70f9c4b5024283d879a139264c82a647366f58f800004539822034c9177e6cd4faa00f002dcebfd97356, 0x3d2a6f39fb56c448001873fdb741101a03db9ca8973314368ed4b61b4000c38393fdb741101a02207b73acc1e800ca898a1b476a5b003001b9c08acc2fc9ccc3839dba0880d6a701faa00109503d3b0a50365aa3e0f1a89, 0x56d424fd9b600003f7391f65a045988391b400c1101a5de7fb6e81e4c4b239f5ec5d0856134b956c4c8000391b400c1101a64861d77edd02203c0109503db9c89262591cface27050217dcccd02267c90aa1823e001922ef, 0x2646daf68ff42b2e6ab25f3a29339f14ad96a24bd513006000f6a0e6ac7e7a2affe3f1860680265cd61d6ea84324196bc1219c4713cea706a07b3601ad32b79dc2ef56dadefebb4628bb42869b908e94e88005de07815270, 0x1fea046e5bf5595146e000045aa0010954be5c0e89132940041702e00000c1101a072bbc0880f0042540f6e7512a38aa9c53f779cb81a92277188f8000440681caef3fdb740880fd500084a81edce61d920031b447d98b2d, 0x22b328499c9a1670f9215663688990000549c28491f00000c1c9fe04406b738dc56c6db890dc00000c1101a072bbcff6ddd4e0440780212a07b7391f05d12a5b713e248c1163f122e402f3a732f49b0ce11635343684d7c, 0xdba7f800f35bda4be9219caf9708f91640bf438008000440680880f0042540f6e7073b74ff2ef00637131173590b339f11f7324c9408cf2e0f6e2211332fb2c0180019e45d0a8cf0000781101a072bbf738dc4c45cc8ff3e, 0x62a3e9060110d807b7380107242592735970b208dde7bdacc40080000203c018fa4180880881edce0e76e8d1619530bd2c8cab37c1c80097045d6423096d528850390000880d00f006c547d20c0220084aa5f2e0ad87b913, 0x23636a3ceb83f712a5b2307e332af39186fe368006e70220056602203403c01b151f48303601e2aaa062573696c368006e70220056617e4e603c018fa4180880d06c03c424c3cb88f3cdcaa8da1e83e01c80004406807803, 0x12bb9c0781104406801a0c1f4c5400a732fcb301ca5f2e0ad87b82e227b74f1a7ce6adfed11aa3de004006e7022005662730d80781c8dadbbc5af0b310720001cee70220056617e4e60880d00f006c547d20c0d807b9acb8, 0x354b4111123c69f21701a00006773eeaa5a3df6e9704be008008882ea1b04ad102a26293eed3224088001704be0080097512bb9c01d0636e57a880f50340007bedd2e097c010012ea25773a891bd4424f1b700600036002, 0xdba5c0010011105d4364caaaa4c4cbc9b1b40007bedd2e097c010012ea1b04aee737a59069cca2620e4000f7dba5c12f802002220361105de4bef6b246ff5f0b202e0003df6e9704be0043600212a06773eea662460d0340, 0x822675b16ce1e8002d6536004004ba895cd9cd07a4ec9e14807c113a7d5a9931780749af24c4e2ca0d81d000306918898003067c07c000e696b1ab219842c4fa2ab3823abdb13b7d5c3d0006dd0d807b73edbd98370000f7, 0xe3eeb6502d21b8002d653607437089d0eb443d01d0002c25e4898009d93c06e272a1c370005372fa370001704be0084a8012eb442d65361efb76f696c932fa86e03aa1c3d29019ea7c0e8005ac65cd59ac219842c4fa2c12, 0x260000101032fa0001025c2f20001011a2ca000b825f004004ba89588f124570ae000f20570ae0007418b1320003df6e9700043727612f5a4b164ce492ca370001d05e04bc000f72e097c010012ea2557fb2e6b086589a8f, 0xd975e01d0dc046bfd9735819c86589a8fe3eeb60911c9406081b447046000b825f00425400975a21b9c860f2ed63df6e81e9d93c27f21125e4cab84bc7d592c5702dc9208f02165bf8a5209979ada5f49853a04600010130, 0x1ef4b5778010044400f2e95837f4170002e097c00802046578f6506046000b825f004004440231f44506f6cba0c5e8118001efb74b825f004004441750d825773f3505d4dad60398f23691823a98e43079131ed7278db997, 0x65c9e504aff43241b8fb588243388e3ad6263df6e9704be008008882ea1b04aee7bd98ad7404542a1b603c387f3926500ae5ae2431d8da000b08948ae000b090e8fc074000100df0720017ff1f65cd61d6819dcfbab7666c, 0x65cd59ac0ce433084d2b132d5c7cf7279e8aeb60949c814470834117e4611f482ec932801b4470a0dd81c8da22a2bb60839000bff8fc6165cd624e4123da0040111011007b738ae70780526b59e6555a5e23015c0035c83a, 0xe8aeb60911c20d9277eca08c3b041b2d781aea623eb70a0ee05fe50cf313a498da2b0e9585c7b30301d320dc0000806d0da000b08960da000cacaf8ae0003dc0cee7dd54b577ebfd73b74b825f004004ba895a0c6157fa0e, 0x6272838f8ae4f3d15d6c122380db60c1188e37ddf050b8d9432f876c9996dd0076000375ad8df00006773eeadd9cd33652dd7e3df6e9704be0080097512a61551aff3da839973566b03390cb1305dc878fa5d3f22b8f7279, 0x22b71af611208a42a03d9f1200e4006bfd723df6e9704be0080097512bb9f24876a402b87e53e1a6454860f2b3e1d800537332454005373723f0001d030683457000d7e3dcb825f004004ba8955fe7b5973566b03390cc21, 0x22a3cb65d380ec37000019dcfbab76734cd83de96aef002008886bfd722200f02e9d948356ac1a7d7f48a876d960b8001d061a1d800019dcfba811d2dd7fae47bedd4be008008882ea1b04a8391b81d8174eca402bb56d3e, 0x6b03390cc216272838fa79e8aeb60911c06d045f94470a04a4895c625866b6082e000caccc12c0003df6e9704be0080097512bb9cc510aa212657ba922520007bedd2e097c010011105d44a81edcf3b29014dd5a3f29f0d3, 0x1c3440111bd36e00e830030003df6e9704be00436019dcfba811ebfa5bbb3776f0de5bd0170223c69f145090d8662b5f1120460001c819dcfba811eece699b296ebfd723dcb825f004004ba895a0c0bb24efd1b8bfd97356, 0x42a08800003004004ba895dce1340d5104c47ec0d0000040044406c0061376e883033b9f751512e6628def1296c4489552d8f2af27281a0000080097512bb9d2f970006988b9d10006000b825f004004ba895dce06811a8e, 0x4600000802220bbd9dded05c000008022ea2540f6e70d800f89022a0e3cbb4088047b748ba30a9530c850230000040117512a07b7386c007c481150708a222f0de466208c000030040044406cdce988f19fba94cc6f254d, 0xa0fda1182151e530ef210a6815d011000006008008882ea1b04a81edce068c3f1204541c22823b2b7919881a00008c008022ea2540f6e70d800f89022a0e11479768110067756dd22e8c26190a2555d1a002ea5ab215e4e5, 0x6008009750d82540f6e705d4ba03d9a2e72d88627d25000c001871a2008009750d806773eea1e48101752d0720b8002bd2a24a2618390005540081e648c0940d9c05c0000d1551a200c010011105d43609503db9f89117, 0x80097512a07b7381a1a25540182330e08817407b3541c8627d2e64a35480300000c11987034554688020025d44a81edce628855079303c811000034344010012ea07b7382230e00cc510ada000c0002230e068aa8d1, 0x440000cee7dd400c7b0020025d43609503d41fb40f207208c00019dcfba8018f6004004ba81e0449f09410c45a088006e7033ba8018f636e5cca88020025d43609503c3625b6a90343dca03539368b4110001f437a8581a, 0xbfa20d7fb2e6acd6067090e3e9e494c122392642807986a14000161580240004ec2f020c00019dcfba8018f6004004ba81edb673e9c02e00000c010012ea1b04a81edce08811a623c69f0aa8d8931b425b10c85c44a4f81f, 0x1e47ee835c2b3e0947a82ecd9cd00f9105dec90974bc3de14089524b449d01100060aa206e3112240010eb121b8000010012ebb9c1118a03c42b680039303c811955033ba87b289a0c0b80faef221cd3362623f678c36538, 0x6760084aa810bf70828000002008ba89503db9c360222e061f89023a0e3c8d5edb09f47a51a7e215654170000445c0366e74c478d3e4b60460000cee7dd400c7b0020025d44a81e0446288532d047263682623c65554490c, 0xb0a45db18f5dfa3d40018348645c000010044437386c0445c0c3f12033ba8018f660aa20ba89503d7b53a5a250217ecc5c632ecb6f3a6221ab23b40f2137434bfae999bbf47a89b0000725a0f500006773eea0063d8d4801, 0x1e5da00ceea1ecc1684a810be1404d8f51b08b0804c7590452f3dc219826c0002ee6800d82e6c22407c1118703c08f7386c2e1c48d85090a026da8281e7c0040117512b41c79768033ba87b10a5796fecacc7a8a8b0af4ad, 0x2bcec58187e432c4d47b0489f12f2489b13e3d4003d613e27c0006fa5426c000020025d44a81edce1b01117030fc4811d070060b80f89b6040b8000220060b80f9b00020088866ce68448ba89503db9c3617030fc4811d07, 0xddf47b79a7e57ca8b7aca3214af2dfcc745857aa53b1590f0aa2e3769971b0aa7422e000008022ea2540f6e70d8088b8187e2408e838f2ed0067750031ecc0a9b5ac03fbb4d5eefa3dbcd3f2be545bd65190a5796fecacc7, 0xc6f31d643502bc4053a5c6252d3666cad20200290193a7c4a4001019ca4040030551155af69018093c90b418202001f19012020007a82e002008ba89503db9c360222e061f89023a0e3cbb4019dd400c7b305b5807f769ab, 0xbcf7f6e1083260bfd97358432c4ca071f75b7b56d307136088001615b8500000dd83c4c00002203c3d77386c2e061f8902e22e6c29e1abe699b011d090a0067750031ec17d40f3e0020088817512b41c7976860a4295e357, 0x4c414000022dbbb9d3e2e605c000110d1dba4240080212a430795960460000cee7dd400c7b305510008009750d82540f0222e061f89023a0fda07902e1ea45c881b0a134f14085f0a06af367342023611610098e5e964114, 0x2603d4bd2c88463d400019dcfba8018f60a0cb4170230d808884edd1efc4868b05004004ba895b857189811700006773eea0063d82832d045b746884d0d87b1360f5202000b8187a983d400022dba3dc6890903db9ecade1, 0xb847bc86130bc9718aa8dc54d6806e000432c4dab7457e508608b2e6b1048a0195d6e5540032b32450000022dba3442680303e6c0008022219b00cee7dd43d99690a0d84247bf1260aa20ba89503d41e848f20bf65ee120c, 0x9a00d4400103c00b739ab1b99b39a01f1eb3c0ac083a82440d81234c5cc6fee493de4494850e1b80029b9d42b00000cee7dd400c7b32d2141b011109dba3df890d109ac15440020025d44a9abcd9cd00f9102463d544f31, 0xe243442680303d9b00f9b02474f2530f503c0016121d1f23d400019dcfba8018f60a0cb4170230d808884edd1efc486884d60a0080097512a0786e4a32419b39a01f1ea440d8289a7970889130bda3700005005c08b6e8d1, 0x24128c0080020245c01b050d806773eea1ec0888485065bb7468d974180080097505c3df8902312b7089857c1029d0268dc6760780f9ab03c00011ee70d808884edd1efc48010012ea07a5192003c0037386c0444276e8f7, 0x1fa0a88dca69804ec11800b457b53802200153ec2ad85b67bd0824c9803848c5a203e000f916442b4340f000512a882fdd000600373802033ba8360012ea00c7b022213b74688f709bc481182e0a0cb480d9703cc540f9ab, 0x9803848c0230456150801f0009092658505c00000af832e0459681001c6a5a600303cbf50111403e9093b0234e6385474c0ba046cf7d5003e0000080e4845697c197022cb4081a969800c0f2fd1de452869a02fc6f411033, 0x20038d4b4c05c00c08997229300709181fe4a89d8220663f5083150556168695a37b29836000598b6ef354f410140002c8236b630f84d000c540c63704600000b2d020038d4b4c006044cb914404be17e81e03eb216602e, 0xc3a08c0000165a65c8a011020038d4b4c00607c1184d0d878ca8a2c1a29ccbf2cca1bc6c0d81f00007a600e12303fc9513b0440ce868fd05474e530d10000059681001c6a5a604d00665c0881f0460782806c0d800000b2d, 0xd261fa16901226449819120001c4b19120003deab5ed1f03e610b047f7dd418901000875098f900008ea00f7000345f134c353cf98159cc6e47c7004f44b2fe8f1771b8002cd50731c3440016712a1b000023dfa13400001, 0x82ce95f0013c38fe67b6b7109940b2b000026823002a1911674264000c1923260003879e224600068b4c32e4508950d0318dc8ba19626c109009b2240010eb172400018193295a45c000d169865c8a2d354574156cad, 0x3d0a82ae9980013f9fd163bf87dfa1d202e0604c1187325030ca800c0a742d819200060fa918700060ce8727304000b81785ac604004e67c85e00020e2e05c0004e62e05c0000d57ca5c0004ec9e15c0afbfce5c975e7963, 0x1280007b84d04626111700eebc09ff19ad07a2141b9712e24db7c95d1addc4b80079024c498007ac25c4b8007902604c0001ee13411f005009ff4419a00008c26cf09fd4829f15811efe8b1e0450e654bc9309d8986b8095, 0x3dc0084d0473c0cd775331c03814fea414f8ac08f7f458f0228732a5e7a19307fce985aa3f8d826b3a22213025c4a44e2b91eddc687d04dbdcbe8e33c259bbc9512c001e409612c00387a8233c0029b95c2b8001eb094, 0xc9923c4d7048b06aaa0b713566c000605a4e6ac00688e0c6a8000202564ac00001046136784fea414f8ac08f7f458f022878265f4ca979e864c276261ae0e985aa3fca590ae755d8d99644d65b73ce3544088ac97dd0a897, 0x3c20029b98c3b40000090a2179188580004042c85800046c9d114103a80030ee746fa74400743a414f847e6635775cc99b60003dc0084deea663807029e13fa9053e2b023dfd163c08a1efe743cccd243a652c857388612b, 0x3e07cdbee74365c80390eb0e40036d7091d83af3a0eb001aa32965474cea3551f30003b78f1b4e85da4771f0000f8c768ed00004404acc01eb2389cb99ca8546f114a1b530af1ee000638ba954a9678800520a7c628ed521, 0x427d17bd20de701044541611400353ea80dcbc3a29fb559de953b06e8883658538c6dce0c7c14813b9213f6123bd09faa13001d1790bca7b5d8906800d57c3a579fb0001a8262e7e8c869f3b1b5ed1ccf8000a4a3b70ef1e, 0x41a000395251db8775420d82902420176ec284dbee53ce8640d9427e41ce0758923200030ed25d4faa32a1f374a6d355653e84e99b78eed6580db9a13000f58200400001319f34331fb2573f46788869f3af68e68340006e, 0x6fb94b2a1b573aa7ba165fb71d28773c12dc63c3400082902797976c0e5b80006a5e61a18d4890d00003561d099497bd7443c063fa16e441b0a1b711e6db09d798686359d23971f3645bb9004623c0003504c7cec6d7b48a, 0xd5105018c6690079c4508a001026019e81140019f0408281000061d022856928ed0e446008116338bc1561f04e01aa296a760d8d8fdd381146413f8680d00035387260d874265251da0450aea823dd143440b67faab29ba6, 0xa4a3b753ea823ce95ce29dca8df73a65e912df8d972ee7194b9040b81ca8075b4ab90fb3920c7e44478006a70e4c1a928edc3baa35565374cdf7296546fc6d1cea9ee8597d06c0c1dd03da454453ef02e391e000025316a7, 0x69e0256600f59098b89f124f587692810d4faa1161ec2bc9092650db0a8540d99c35245a60d9bbc69c15f269a133515e0ed0e4bc0262ac60c1ab1b4338a4d043e1f00d06b4206b1d069fc4518fa0e478340000e41ab0e84c, 0xa98458ce118599c4f0ed25d4faa2f186854a7cacdcb998213c392705d5426912f0559a048f29ab985ba1a44d1461a0006810983b43e040d626b78ef447dbd1bbd7271a4f9d7b2b79011cc5196e001aae6d91e0000448c1ee, 0xe3a478005853de840b15d0a1ca945180065804404acc01eb21317124f40439f3e20d1854d4b4cb0a1a000009e24989f127a021cf99600f590045a7d853535303420c0d00000480f5909e80801169fc493173e7c4cb2c29a9, 0x209c30eea7638bda0e654ec8b8dcb5bbd66edcc8000d57404b700009804404acc01eb2353ea8b0da20520318298299f09fa9263e18c4f21c79f7131eee5075f5be75ec86888c6e222002e6581c2279d336e1244000d6922, 0x230458ce0efa4b8777f6a7d510be1a0510fa5759e111e0dc13810a40630530533e13f524c7c4f862a688716e9846420eb1edc65a088800829b84b4720eec9df91ae5839ce0491f82d0003709a42d0febb721feedc8cb4000, 0x994947681159803d646a7d505b84534331e643056e221d0b61889f21c000189968cc79cc80000e5876929683e6bd942b78b7943cd796e000a1cda3eee843b8b40007900fc1f80002203c04af85fb434f92c8598040d4dec, 0x209c0395251da458ce011012bf407af81df8777f6a7d5044420683b741f0aeeb1e03c1b8207c001aa2928ed0801f30e8720980413800901eb2008acc3537b0ce6a707ecf08771da92349a188a0f8003708094c548b0e872]
private def sub_c_0_5 : List Nat := [0x97e13c34000023c4c04f124f54970eefe021a9c07ea84c4b216632c0d03bd7c2fdbe6917950a33386a48b54cbd87b0af24c2314366a2a53e44e027cb99823b439270a444789107c5e057428f00e0313782040e0dac428800, 0x3c68083e357352458340510000278954a3c6809f173e0228c007a2ce26c547e86832e6a5a671b0361f2afadb4e755286a705457403e0006986a48dad8aa81f000009e25528f1a027c5cf808a3001e8b2a657c236b61a7de6, 0x5403c8db2d215aa29e5a023c1a0206115a5052ff8890f70bc200000223fc395251da0413802ad50cf8204098683483571d5585b820000a4a3b70eefed4faa2dd0d2e3a5b8aeeb1e0dc1341f010d00013d01001e02428d4a, 0x3d8830af2425b69cef1d0d9a9718768725fa3fd0a81b57dc70260405e057556068e001a8f85f98a4b501a6e10f836e8598f2ed0501a000d4faa0f3c660f705204a670f80030ada12fcc195606800004404afda4a3b408270, 0x200478980f012cb59885e7e24281a0fd22c3802011b5b15a81a000023c4c07d4cc2a7b10615e484b6d39d0d97606d5f71cb40100000090a2429f8cb64f404008f1301ecb59885ee254970eefed4faa25e11b0549c2a6615, 0xa7d01e9080a0a217834072dd676b76d07dde1f3796f6de8224001d030680c3e000dcfba439000dce03434000dce0302f000dce02c28800dce028050000020381a040000044078090a2cb598834590b330a834000144a227a, 0x3c43a48676b65b531640d202805c6dad825c46e778ed000cc4518d20015e2be23a146000008d61e44302881202c0578976b1b7c4d9892e1155356dacc9df2ec1515a94c228001f242a86e6a2102c47be8708a00000411d20, 0xc277144a9710001367610ea414f888cf0080358f1196a94478865709fcfe8fb9792c7d0f025fc673c8aacc5e6fca1c915c32dc0001013524400026d20a7c4467610e0f60c6a511e0014dcc49110014dcb890e0000046b0f2, 0xa7c4442010c9e15c0450eda4263cb70b506c7ddb6337c27915bf1900014829f4ec3b45daa518f0014dcba1760001367610ea414f8888401ac430f14f0ae13f88f196a945b9b608f66f58cb1e678bb561431226fc5c4b7000, 0x3b45ba764f0ae06401b1b2cce7dcda36c66f05722e0b6fcf47098b7320000100e536800026801a414fba188fccc6928fb7e35a6c800521c8ce48d680009b4829f1119d8438fbcfe06c1d05ae123480000084d2453b087520, 0xd01cb759daddbbbf796f4dedc04c81eee07504f851e5447ec8cb2fd4646400068013709a05c6af87c8fd80009b3c2a0a80a3c7c0007033c1c14f7000e066c8f0000e0da74d9000002134200f21ac7884488a1db4869053e, 0x2320000098e3c5aa007811020039f8944294cb598e1127ab216c11bad44f40004d0034829f4fe9e00269090c1ac788ed119a2056047bfa2c78119ca87c8c640000010463dc26d20a7c100790d63c4224450ed1d34840505e, 0x7aa2ce29852a0e84ebc15e3d91590b09e23200302d2942c000c19d040a84c0002021e43c0004d0034829f07b321c4a7f4f0a20563a188f7f458f025fc672a1e2ae4213448901e511da834006b9cc1985dfa030001008c90c, 0x1ac834078117e2cb598d57590b330a919001399fa20d0006409e9191e43b60388a2320007b801046134c87122324f6884f09fd4829f15811efe8b1e0450f04fa1e6641bc038177501fa9f291f365a488879d150baa9ff09a, 0x3a258db8d6e43000026801d514829f4ec9e15c1bf373ca2d1c91179ade8600004d9d93c13099040b5e0c897ce2a814001833a081502800bd354902a0500004404acc01eb200c01bbd8858004e699d824c80009e06408c895, 0x4c20b4c8520a7c2546b20dd5002407811d4e039f8944314cb598c460f61e781704354b0502d6640a0000084d9d8b046b00ed4e044078099e08344a9a642c814c74084308140000109a03a7f5383225def4a18ca47cc9110f, 0xf65d4aa52121487d9681525c70d218122320006dca6322568bbd52486002e15783d86175fa1f00013400a059d93c08ca61321aa00480fd4e038c532da20638a55c25447b2bc213488be00c5ae430000008f709b3b278119, 0x240548a9c38906163520560415f3b34d546860ae93455b426d020241013e688780003808b509b408090404f9a2860000db4863807ed094053453b15aa448140004d0027869053e9e13b08c99005a98502a182183ca23510, 0xbf904cbef433c3c003cb398ab4c32c93d00000426cf09d86383c6a801203f5380e2944f596a61b8487d362a24277a97c018b5c1e00004d0026388c9e1a414fa784ec3c45d4aa19005a9850fc460f01ec3cd21214cb75cebf, 0x740c1f7249a00026801897478c8cf09fd4829f15811efe8b1e0450fd0f3351fbaedc501e4c39e4e04f43148c00026cf09d864130d1048a003b12058208600002023a8140004d1ee08e784fea414f8ac08f7f458f02287, 0xe05c10d52468762fc4a5d78d8e99230001ee13400823a414f8f08788961efbad1e9e13f8ac08f7f458f02287bf9d0f33245232919d3458c9d90b2c89a66080ce8e74af073c9c22213083218c107ab78c9d19449b8d01f246, 0x4313c302287826465233498b19084d094ce90ed1109809f041e733a0516d1b7e8133cc0ed902800060ce8028050003866da0500a0000f709a7843c51e3233c27f520a7c56047bfa2c781143f43ccc5e48c8578961ec3cf75, 0x9a08e7f158e874829f08fccc88a085b57aa650ea4f07f458f022878264c245dcc0a42a485919a0fda32248f050ea39a4936de918000f709a00411d20a7c7843c0578961ec9ef75e05c10d53e22b023e7f3fa2c7d0f335fc, 0x3a39d328e4c89ca27222221db73841ba80dd04216cbbb6a2789cc9389f114e91390007403706e0001f82ba664ce00026cfea414f8ac08f8273b27826106c2d6f16121d8998000f7a4298aa527ce25c0353c8f1da22932000, 0x17e7473a651c98752e7712c240da27541326918f19393260007b84d00208f80775e04ffa764f04c24c290f12a414f8ac08f9fcfe8b1f43ccd7f10c60450e654bcd704f898aa54b6ab2e4d327044ce6a9401b66e22fd24a03, 0xe25c0381775a414f8ac08f32b3fa0987406c2d6a5bfe36c7a0ab266ed73761acb60a498a839d20014dcab15600060e0d1b600008c7b80109bc03baf027fd3c1405219fd4829f15811efe8b1e0450fd0f331309d8984db371, 0xe24100f10d689698aa516ee01c0bba90c1e5daecb2662e39646d9228ccff920b38c899edb81af4f66bc00014024a3998a8965b71933000040f3132000306091230009bb0d65b0524c541cf40001ee08c26cec9e098498521, 0x35e0001012724e00026cec21d4829f111080358860f2ed7c48f144b4c52da785706d823cafc15ccf6d6e240b265658d78ee264000100ee1dc0007b80109a08e904fe9d94f9b615fe5c652063cf9e15c20abfc4c958c87111, 0x7f458efe1f7e87c88f10ec1d680ce8a221d2a2596c10a996d49d17a7aa936279944ce0fabfa7a000081f7a67000006cb0ec406a2596dc24cc000268010473f9fd163bf87dfa1f22c093c1bf287ce970ecb127cb26063323f, 0x1d0c74a8965b766cf8617091bd4080009a00411cfe7f458efe1f7e87c8a09cec21d4829f11108078901e741d2a2596a22af167ea64102f4816279810c28ff2627e00013400823a414f888cec21c100860f21ad3fa09a66, 0x77eac6eca66000135bf287b866bc000f709a0067610ea414f888f122ddc0381775080358860f2ed678a785709fd12d3154a96c4ca09bfa3ee5e4b1f43bf9c88d7d594cc9ebae27e135198caa3f7fca040b331474222a6932, 0x4fc0001184d003d0f2164e8d8cc32c89aaf18c101a0c4f40007b84d0033f9fd163c093c0caa462f27de099329d843a9053e223c48b7700e05dd4200d62183cbb59e2ae0ff8295074c552a5b1afab29993f09a503ae730b30, 0xae18ba975072dc98af8266502048b70001b728cad177976998000f709a08c00cec21d4829f111e245bbba8401ac3c8861e29fd3c1fd1f72f2654b1e044cc4891fd744f4df943d96cb29fb5ce6018a9463516e0003a596d78, 0x9bc03baf027fc5604d1d29d93c130930a43c4a9053e11e6567f41336c55bb5cdd3d03b0b70528a70b4991320003dc1184d0033b278261261487894dded7c03baf027fc74a7f520a7c56047bfa2c781143c132fbd0f33179, 0x3c701ee80f221723d408004f842ae827a0003dc26823eebc0381688e0dc11ff1989e13fa9053e2b023dfd163c08a1fa1e662f24c327642b9ce4f266a2d18269d537076f9432fe8b70fa91d265e3a84c8e946c2dc000118f7, 0x9a3de90a7ad4fdd4cc7009e13fa9053e2b023dfd163c08a1e09a8191e7a0790521b76790405d8747a0000f704613400d20a7c56047f43ccc7533a111849a9fba998e014867f4132613b27826191e3c8f452e1d87a0006a7, 0xeebc0381198327a23837044ff3c341a83cd8ffa90958e874829f08fccc5e4984ec4c35c193321bae7a0a898a4f4a06c083672656b4644e490301e7a8200060d24248000544b998aaa35678932a502000b99513155393d000, 0x2b023dfd163c08a1c9cd74a0e42d478280500007b84d0f0464f0d20a7d3c09ec8f0af12c3df75e05c10d50285000a0000f7046136764f04c24c290f12e01c0bba8403e03cb4470691fc11478008cd12cf1a840003dc1184d, 0x9262f8003c817c2f80004d0463dfbaf00e04660c9e88e0dc1353a7fcd8ffa90cfea414f8ac08f8264c2764f04c3c48e92840a40a0f1c07a3c3c8c8c8fb98428140001ee08c26cec9e098690930e25dd4cc193cd93fa9053e, 0x3dd4cc1932ddc034427fcd9c09ff5212b04c2764f04c2a0b8954b0500d84d0933a39d2270be2b512e3a1e30500007b823e01a213ff753313fa9053e2b023dfd163e87998982226df042da93a7aa651338a9af7a31d40be, 0x935161503a6bae2f8000f79e066bba89712624c000f7046136764f04c348498712eea660d80281266da038930003dc1184d9d93c130d21261c4bba9989fd4829f15811f04c1413936c4ca83e120a40da258930003dc26823, 0x4c35c1919d4ce8dc45f07e06c2d6eb9325415745f00030679c9900009a08e124f09fd4829f15811efe8b1e0450fd0f331952f24c05f18e2ad1b1503a6bae2f80002309b4829f1118493c27f15811efe8b1e0450f7f3a1e66, 0x2b1d0e9053e11f998ca89612e24c5f6766424e4c9828baf9b3419b65068e593407b3c7a10418ab0a0a00004da414f888c9a0e84e4000231ee00426cf0e01c0bbaf04354a027f520a7c56047bfa2c781143f43ccc5e4984ec, 0xa7c56047bfa2c781143f43ccc654bc9309d8986b8521eebc00cc19a050638ab14aabb52d3d3a63a82fb3a67664375db8e6cd06a0c49896a445dcad552050001311e3aae2580053738824c000f70461367819aeea66380521, 0x46134144f09fd4829f15811efe8b1e0450e654bcf432613b130a3472425c5f0009cc25c4b800e3af8c25c60ec31a2ac83112e00026cf09fd4829f15811efe8b1e0450f7f3a19e10f6ce62a8930003dc0082309b3c27f520, 0x33400026a801a19b134a7697a34000743a414f847e661ac48ae69930000044b294c8c5b80002309a638144f09fd4829f15811efe8b1e0450fd0f331952f24c276261ae0660ab14aabb52dd342422224c5f5cdc3898cab000, 0x2ea5bba1e663c47533a42422224c5f18e8268b65b8d0334f88d81c4a107489085d0630eef2858c3879c00743a414f847e669fd04ce244ca10174e9000c0b48ce20002ee646a91b000008c26f43a414f847e66cd929db8dd1, 0x5080aab8318533f8ac08f7f458f022872ddd0f331d4ce824c5f1c46e2484f77014f6c86e623952d6b0cf1e70014829f522ba07a11c800a6f664f400000208c26cf09d8984984fea414f8ac08f7f458f0228705055b54154, 0x6e2c8ee89560000041184d9e13b1309309fd4829f15811efe8b1e0450e0a0ab6a82a85d4b7743ccc788ea674848444498be31c668f395a36079c0000109a3dc11d20a7d3b27826126055b541e2222550c71754f479c77c24, 0xc8c654bc9309d8986b823417d5661265913480d96ac8a9978d0616e00008c008f709a0a2784fea414f8ac08f7f458f02287e87998bc9309d8986b818e2adaa0f11542eb090889d4aba2f849e742dc64e5b8d03cfa4b809ee, 0xa97090888931260001184d0025ba784fea414f8ac08f7f458f02287050ce72307b3c255ba1e662f304c984ec4c35c225d1f0b02244bd5984826901b2d5903a6a608900008c268019e13fa9053e2b023dfd163c08a1c14339, 0xce82574e9eee03a074399e2d9751bcd3622154109162a1817627450158848003c81582b0003a606d16141000a6e548f38003224a73612900008c268289e13fa9053e2b023dfd163c08a1c984ec4c2ce72108912aa83541e6, 0x6e2c8ee8a8f000568d81b0000563a1d20a7c23f3319874d73542000046134ab0289e13fa9053e2b023dfd163c08a1efe743ccc656099309d89844adcdb984a68f1763cf52a12111642c8d416a8424a08000011ee08c269d4, 0x134008f70474829f15811fd0f334ec9e09849854b3a99d27f4132f2fe8b1e0450f5c2ae99396e3b0cd1b051e444ab0283ddc074927a54f47990f1cd3a9ef408ef52e5b29759c60664c00023b988e54b19eb58a9c0004d, 0x32b3f9fd1309d93c130dcdb988fc94d1ea145d8f3d4a3a8c8653b23ce9a778e2083ddc0749681ed66791c16c96d352ea124248000c1a384700001184d9e13fa9053e2b023dfd163c08a1cbc9309d8986b855d509aa0c9993, 0x97a64c0002309a004ab0289e13fa9053e2b023dfd163c08a1cca9792613b130d702486b51a39217ca061209aae8744f99e6b99478949240013c14119324879906924000134008f7046a08c99b62ac0a0ac743a414f847e66, 0x57c9d934a7f0513f9fd163c08a1efe4132fa5e4984ec4c35c323281c8425e2aa844040c7541eed3bda116d30e032f47615712b0dbb585754e002671572ae003a1ba616b1614100009b3c14066c57c9d934895331aa0f30d6, 0xd25a074399e2d9751bcab6c9d161c3057d7366a03aa25f1606cfb4c54e0000084dce8e9d55e44ca0e51c4643cbae55c7ba2d92ad8003716e5a8555800046004268f7a414f8ac08fe87998ea6748482f8888932493c14066c, 0x11efe8b1e0450f7f3a1e669d9735411eed3aa9f809b6d25a0603f6b4705b0abd852ec4a53daa70000047b82309a24e9053e2b023fa1e668482fae6aa73a99d0889249e0a03362764fe558144fe7f458f02287bf87bb4ef01, 0x3d161494a7b1de3c3490ac0001347b8231264913f8289e0a00f7701d0267b4e9932ad4829f15811e6567f3fa46879f494dd404c0ece5093d0af40004d1ee08e120bea414f8888932493c14066c57c9d934a7f2ac0a27f158, 0x2c781143f43ccc656099309d8984db23fb35734291ad17dc4b2cc4bbc40d8f400009a3dc1189324864d53cf05019b15f2764fe558144fea414f8ac08f8264c276261d507bb4ef01d026795ed4aae863c18996471da05644d, 0x11e654984ec9e0984f398f1580001184d2ac0a2784fea414f8ac08f7f458f0228732a5e7a19309d898449924326a9c561e8a975d01b2343ce6594260e8d82684980009a004118ac126490c9aa72ad3c27f520a7c56047bfa, 0xe0aa00f451e4079d11c1295903a5115d1ac3532083b86c0a11afaa70009ef52f07695a7942000e11a8d3d800003914d6a38000134ab158e874829f08fccd3c140371a3d744949e800123f490ef248000268230514829f158, 0xa3ea9ea560e1347a15eea83dc43380e9280e80902058bc30d8762a7000d243a23f8d8af4000f709a00411958e874829f08fccc5585651f1260a2784fe7f458f022872f304c984ec4c35c0cb0740fc16354507218493809ee, 0xd4a7c00002309b3fa9053e2b023dfd1639e181143e42127d0f33222820d29a490f2ad7f20997dced23d3fb6f1df47b50530a82afc0002309a3dc560932ac0a2784fea414f8ac08f7f458f02287e87998ca9798264c276261, 0x2ac0a2784fea414f8ac08f7f458f02287bf904cbef43ccc654bc9309d8986b82a735a8d1c90a817d52b2144bcb2269a487e4067473a2c8444262083d5274d2933d7757fc05c89eecf4a004a1f0a3d4c0ae2f88f17d5d73af, 0xcbae7da2668c32b315f80009a00411cec9e09869053e2b023cbc8959fcfe8b1e0450f5c098198d5079aae828e87998cac1335a8d05f54acb226901e745908884c55b820f550634a5437c40405854e000008231ee13456093, 0x9a7c0cc7033ddaa0f319312a2b049958e874829f08fccca9d5fb71ba271094aa7000134118019d93c130d20a7c560479799fcfe8b1e0450f5c09855d05104fa1a033a28e320e0e590e9c2c55bc899410622cbe39644bb88, 0x7f47b953ac04682a05f0948e9170ae15c00008c2680154e7c0cc1eed50798c98951580a2784fea414f8ac08f7f458f0228732a4c276261388dc45fa494068e3072c806356e3a22c580003a1d20a7c23f335d13884a4e2000, 0x6c1a956000009a00411cec9e09869053e2b023cbccfe7f458f02287ae04c2ae8288265f7a1e6632a6b51a0bea959644d203ce8b211155b820831a55e3bead7db06a554e000269f0331aa0f30ac2ac0a29053e2b023ccacfe, 0xd245605619338835a764f04c24c25b956a940c5604660fcafc9237124274b363e22ef2f55f80009a00411cec9e09869053e2b023cbccfe7f458f02287ae04c2aec132fbd0f3365913480f3a2c844556e0820c69578efab5f, 0x15880f072c845956c560000463dc268282b9c04499f012a663541e654fa495fa022b02b0c99c41ad3b2782612612de7f520a7c23e09b711d8487365e17c40c65e9d22ee2b0000231ee1341415ce0224cf8095331aa0f32a7, 0x513f8ac08f8273b0bb0318a61fb3e1240b14b8f800004600426d20a7c56047f43ccc2b0ea6748482fa7828051e5700002309a3dc008930513c27f520a7c56047bfa2c7811439309d8984f8095331aa0f315ce02a9f492bf, 0x23dc499561584e75410ca414f8ac08fe87998ea6748482f88882832b3fa099309d93c130cb71a03ad4799a3ddc07491f0aae79d011c4a5cf8890cbd2ef4202ec3b0fc1633e0d000013411956273aa08642417d4829f111, 0xccc2b0ea6748482f8680953d024cab139a0e7134ee8133c5b181d9c3880000084d04624cab0ac273aa086424a414f888958e8623f330d012a2fa8fcfe82741c2c42a3a99d0f466c7c49fd909c4e364842ec3b38800026823, 0x2ac4e75410ca414f8ac08fe87998ea6742220a2784fe7f458f02287bf85e4984ec4c27a28fe6c388808920970fd160f827f643478bb95aa9e71000001046134ea674d03a1ccf16c56d751bc9f000000411d20a7c56047f43, 0x79c2f40018348e7c000248180f3c6000000208c26d20a7c56047995050710f3cec9e0984984b61a024cab0ac273aa086743ccc7533a42417d3f9fd413e69a1db89219a29d8ad2123d0000268010462b2120bed243404a893, 0x4c32d8f427f6422f4cd5d10fc4873e4d10b0828ad50a17a0000084d0473fa9053e2b023dfd163bf9d0c561112ad3c302287849160680951264e75410cccc7533a0be4309fd90a8f33574490cd12b5138606a1751a805e9f0, 0xbf904cbea7f642a3ccd5d1e36bac2ea0809f0ec3f67c0b14cdd3ea15574d322650378e21d5531cc32b47d0c000013400823a414f8ac08f32a0a0e21e71a0254499561584e75410ce87998ea6748482fa7f3fa8264c2764f0, 0x2b023fa1e663a99d2120be050657491c43ce2f4778c0d02678b65d4b38de508d36aa04405e800046134008ac8482fb490bd1df3b278570a414f9309302b023cbc9c450224cab139d50433a1e663a99d088cfe7f458f02287, 0xa7c56047f43ccc2b0ea6748482fa782836f2c9aea0c000008c7b828126558561392b87bb80ea82190905f158e874829f08fccd3fa09cf09d83404a8bd2ec65a8f87e0b0492838bd0000041184d1a024cab0ac273aa29053e, 0x2ed0c0ab85d4d34282e80009a0047b82312655856139d503029b33b8482f81415c3ddc07490bd3cc6da03d20a7c56047f43ccc7533a4fe8273b278261ed05d868357bdcbc497e8d2420019d91046f5406800004600426d20, 0x9d8986b8097ab3091600ac00008c7b8932ac0a0564242722fb5415ccd87bb80e9217a6d8f34071814d99da372423bc2ed854ec5690450a0ba00011956273aa08642417c0a27f520a7c56047c139d84a590f1cceda1e5187e, 0x9a558144f09fd4829f15811efe8b1e0450e24c2e9e12161ed9c96e11391b2119832643e1687e91fc04f70ac4044f4e95410ba0002680104617444998d507984acf09fd4829f15811efe8b1e0450e0a19ce461265e7a1930, 0x8b300709182544ee519773a6448b613495af0adf8280ba6787a5e4a1c2244980043abc8448002c21742e800e1e9802e8000461369053e9d93c2b84fe4c24c0ac08f7f45e4ca963c08a1c1405d4c67954a559050000008f7, 0x6f30f1f00c0078e5c4d8dc0019072609e180001ab219842c4fa2c1117c0004a8d697a2f40000102e0588d8145b01a16432d352d330f8ac0000041184d40478c0f951ed08b1969972281b0688f297c5d46e536b5805d18088, 0x27b5346e0003a060cff93d000005642041e56fc4a90b40444809ad869986c908006046a5ab9120012eaa710a216000badac1b987d6890b95a370001615c042c0004d5ffc7d9735875a2f90cb132eb6b29b1346c52b767035, 0x2ae55c006ab9b055c002be09f66cab000353cfac28dc000d300fb2d3c65450122ced0f8849ac8158b638da3009e2f4688dc22424c0004d0462b16426c03fda196997228344794bd2ea2206e5200509169f506222486cab40, 0x5f0bf685df34d8794000d59d4750000fad68748000013a39accd1c40000073466978c668005aca6c44e764f04e4660001774d3478c98000465585ead84d21b2e859b418a5c7c01b2ae5704816e000136f9ce5c725700001c, 0x70a7a00064ec84e20f3800046004269d1cd67cc8616b47080e10a19626d5ba2c11ce8c9c8a32d3cb78b06e39590504f280004600426a03470cb4cb9d13e79ac9890c1ac5ae10a19626d5ba2c11ce8c9dac0882ea7531ce2e, 0x2185ad1c20384286589b56e8b0473a32765c9e504b583ca7c0441d4c358e598e30c5cbe0f2800046004269d13e63591c10c2d7dad01c21432c4dab7458239d193b2e4f2825ac614bc58471cac89c279cf43a73e000320e4c, 0xe3eeb5092e21364db2163152b8e5fcce13e1718e2de506d20c42e5bc98e8123800c9d975d1a120000810cbe6814d5b26641b9ca872864470a8280002026c4d8002c226c4d80025f0bb874f8000046004269d13e79ac98e5f, 0x2c85f8de9c69ba3a66017a4d8b2285af8a0e91f286440c8a4a27d1506a9230a32d6c27c1238007d17952400004600426a3851c80cb597a3a27cc6b26ca16be16410ced70850cb136add1608e7464e33a052ff20ccb9ac412, 0xc217c8b9a627c09c800001cd797c98b853a938566272000004e89f365c9e4cd13148e97e198cb4c000355f0e96497c00023002744f99311ac8e08616bed680e10a19626d5ba2c11ce8c9d7ff1f19cd61974122389e5049a0, 0x4d68a8513201408000460047b84dc837389b775706cb9ac49c19c6957fa1920cc4dab7457e4611f4937d4b086088dfd469e4e8a0322865e0971f10a9832fb85c882d11c32d150828f990c2d7daf3a32741318539639, 0x238e15c1e44d4ae9d8cbbe4c167d226a35020d5390000023dc11e41b9c4d997358938338d2aff43241989b56e8afc8c23e926fdd5c1ea53a282901c218230493cf1f22865c428dfd469832fb85c882d1391f0988a0641a60, 0x3a2a9c0032b31062000001432c4dab7457e4338d2a88cd5b50dabc5cd2a0c0032b398730000011ee08e621f07819389b77565cd624e0ce34abfd0c906626d5ba2bf2308fa49b9d13e64306b16b4067b5071f9e3f18606c12, 0x30461d6b2288185e33588d324ad92bbc41239ab6a3c5cd249d5f91023738b0a914580001fe556c588995f80030695d2b8001bad9d5b0003068a114000a6e53d5580009aa9e90111a7ca9c0000160acb9ac283824f10c466b, 0xe3e974fcf45824471e2669aeb18608e6b71f035bef00442b52692d50001fa6446d5a8000104015a400000b055807b54194e78874735ac0000caca714e00013411801a414f888cec9e15c08701102ecec8601660aa2155970, 0x2a20440bb3b54ea23892d53208dd7f9ed41ccb9ac0ce432696a871f4baeb4832c458a5cb34d7571fc03472d5000585622c4000134008231ee1a0a881121930cc5305511c48c82ff3da839973566b03390cc21626a0d694c4, 0x626d5ba2bf284304597279412bff8fb588243388e40a34a05c7e81662ac155be6b50a745beb7e3119ab34d976cc38ceeaf4c5ab70150e30003565aadc000080718e3000080a3947000f204c89900008c268011ee1a0c5173, 0x6aca157ff1f6b10486711c3f3d1630c0d4430850cb138220440bb0202cc559d90c31c38c8a197a167996a4ad10837e438e300008c00b2e6b104982a837899ace89886aca1610a19627d1608b661c77187180004613400a19, 0x5bc0001184d00205982a885fe7b50732e6acd606721934ac4f90f1f4ba9e7a2c9c814419f91847d2a0de266b3a2265bf22acd2f14a38e31bc7b1364fd9f8ac86346f1c6000118013da83982a837899ace8a2a6facb93c899, 0x5a923f8038a71f90f213a25c600197358938838f6a5d4327990223780e3a40d554b0ab808db2d9f95f5e02e300035659ae0000080a3146000b08a314600000408817676430c70140d128f8e04f57d6814b2701c07be8f731, 0x5cab94000d5eb6b940002309a0047bac05aa0440bb3b218639538160281a182a885fe7b50732e6acd606721984269589a831c7c7cfca79e8b0488e3c45bd18608bf2cd6644e795a2ef034e88996fa885bf66978a774a32e3, 0x21b2d88680096f3261b0375d2000e84e604208400520a7d3b13cae55cdcbba2f21e3e57f9108f6d5042a6a054acf39738003069592b000c0a69d730001aa375e5f2ee3fc8049102ebfc9b8e84b2093ca033f834e69c001d0, 0x6fadfb3566921a57eb1c15c16f4574f75e001d1d0c8f85b909ce0abc864340018e71f909d164371523c3f42d0f60c707ae900013573d20a7d3f8b2dfc122daa099f7a9a268efa56bc80847640c7aa4e8c93fd5d279902407, 0x91fdd5c5b8caef700f190d00008177af000060d75aef0003746af6f5d6002904fe79e6512bc0ca9aad975000a414fa764f0ae057dfe72e2f2f3db4257a9aba40002309a0047bd20a7d3b278570022430c70160d0c15441d1, 0xe44df943bfa4b153533f7573d84ae18954b0001c6334c1d70131267000004268f754e1a182a88022638862c05aab8e764f09fd4808753e21b9ade26d478b9a5bf2e9c08594da2877f4bab972095e0f552c267a9b515a18cc, 0x135bf4ec9e15c2b1c157f85f6a32862e28f1d157a478000268f76fd4829f4ec9e15c1b556382a5f6a32862e2e87bab8f66983ee0a625c60000084d1ef4829f4fe9e01a182a88788bab6a72e5e0f1574f21cd3810b2dfc, 0xa150028001ab0fd18800c0afdc7400009a004118f7a414fa764f0ae01a182a884b19ace8b7d6fd9ab34ae75c7534efa56bc80872cc0c7aa4eae240b479810b28911d05e4bc231eeae851dd5d8d80d81080071e8c44ba31, 0xcd5b53339f782af155c17dcd23a1bf12730c01720ba0ca08c53611bb8cafcd4805000135bf615462cb4d4a62c1aafc8823100185596b5eb2b7d17c231000004118f760b9ade266a131b5034288718e3b802319c2988195a4, 0x32eb827e0c64a4f0237a31000007348160229b0565c6b84a6cf35790420001180109a4355381702c1a182a880233b2784fea4043ab853e0424f4982ab2e0bc0c11875ac8a2063d52f19ac9d2b611b710c93c44aeff7a1891, 0xa7b50732e6acd606721984269589a834ba9e7a2c0a78882608bf2cd6d98e8b7d50a265bf22acd2f14a31dd0428c715a3b782acb27dc274479abc80500193abe9ecb8d7094da3b000cb9ac49c4f2838f6a5d5ffc7f90914, 0xb008f0000a33d971ae129947600000c21432c4dab745822777546a7ca5321d36aa4620002698e218086e30de3d95f086a3ac7331cee800af87c90ad9821a000f9299aaa3a506045bd80840002309a00408a8860a0595390d, 0x28a960002654bc8f00021d0b21640021919d029071ed4bad58f62b2afa8ec0000165c9e504aff4324186740ae3ed61d6a0e3da975ab231477aa3292d774daa9d46274787b15957d4620010c8ce814838f6a5db8d708f929b, 0x4a4932c2cf922c4e26a25800008c0084dca4bff8fb2e6b0eb50c906d50b5d3ca09c4ec4dab7457e4338d2ba6d54734f9b7d26d0488e20e3da7e630c0d44308608a5dafaf072f4706cc19062597bd58e58405987c8f051656, 0xca4e9a646aa4b0001189a02309612f0de3d9302bc23a4b0002e109553279abc15e419436f50454bc000009a065c9e504aff4324186740a6b12738fbad6ac838f6ea8012040076525aecc5a7ba626d24150e2747696116242, 0xc5eb3d538000026b599b925f18bd5380009abff8fb2e6b0eb52c3f905b78ea620c4b000026b2e6b10497ff1f3da015bf14e3102692c29b00013411a580bb531060cfbc78e52c0000030850cb136add1608a314b0d03546a7, 0x65cd62090ce2389e5071ed3f2461a04c03e48551d5abaa69644acfdb85658322af1e438a1e0355c6000008f71f4830e89f34138570c1186801926061142a8eafb2a7a43dd598af806d8ba1e0f257e00000aa7c8acc57c5e1]
private def sub_c_0_6 : List Nat := [0x3e154e480954000010e9fe3fc001001fedfb9c8ff0000460047d20c3a27ce10a19626d5ba2c11ce8c9d7ff1f8c2419973588243388e49c75a9e55f9f05c7554f9215b30afc000010470850cb136add1608e7464ebff8fc61, 0xd47dd5c1ae300008c0084d1ee744f9c21432c4dab7458239d193b2e4f28257ff1f8c2419ac41219c4724e3ad7f20b6f1e15c308307d064230d026061142a8eafb2a7a43dd598af806d8ba1e0f254e0008c34066330272a3a, 0x1c5a8c860f25cee0f22a8992141cc52e70008757dae70000047bd553a2bff8fb2e6b10486711c41cd58f69f9e8b18606a2134a864833137e46113ca09814eb52ce2b632191592afc9d975cfe41c98e17223a88fd5c81a836, 0xa1c675748000023e9061d13e6cb9ac49c19c6957fa1920cc4dab7457e4611f4f1f824471071ed3f318606a21814eb53cb190c8ac957e4e5aeb9c1ac3c8fc4dd738000463dc00f752ea2547d20c84286589b56e8b0473a327, 0x5ffc7e4043c174279cbe41174000008f7046e94e89f34759d1071ed4babff8ff2119c69610f75e07c0540e4174f90b273869ab6335290c70f0c73d3af6dfcd343a1b1751ec5d0005ffc7e30b2e6b12720931522017f065ed, 0x8c0084dcb70850cb136add1608e7464e7c0f95c63a27cd1d2151f48317ff1f8c2cb9ac41219c4724e3ad4f2254baae7ca0ba69b5ac026225628185458302f5ed33abe144d0eb5cab4790e217416c5d000002744f9a3a, 0xbd9b2cf80453d97194c82104a638ce80004600426a383a27ce10a19626d5ba2c11ce8c9d060fa57f8e4ff200c2a2e85d000046004f82bf4185647d2a73a27ce10a19626d5ba2c11ce8c9eaa9f2475719718baaa72f8860ba, 0x64e6d4f9a584702e97419d340d0140aa70bb862f1e11c73394ea4e91bcf1b2ebc01cf9316bba03cf9112c0001cef8e791d6a7a39c001021c9c80159421cf768738006632415380012aa64f35eaaa6114af1eca1aa0400615, 0x7299209800009b855a01a09e1530f620c4bd78c67a861d95194300000208ce8a383e6cc5a061112aa9c9854c458096ba2045360000082309a0157fb2e6acd606721984269589f1f4f3d15d6c9c81441904c117e4a6ce8e74, 0x4268236fd9d29053e2233b08713d556a1af19781f449e72abf00060d13a860000041184da414f888cec21c4c0071f30688a155970260000268230033b087520a7c4470aa9b6818444aa86260aad53970c8c6b74aa28, 0x8758725e0016fd2c2894b000000c838803592c6524b0000100d94b0003b5dc29209b14498ad8541c67af8110910b400009a0152c4ec9e14808753e2238548c1a0260afea61ec41978c67968080d012f0cf0014dcb4168, 0x19c6957fa1920cc4dab7457e4611f49d1cbef032713726dc7d3c8c6cd67cc860d62d68e101c218239d193c618147c262596c729cb20ba7399910b411432ecb52c5bf5129894909ba16be2f2835cec241b7ea04bceaeff272, 0x6add1608e7464ebff8f8ce6b0cba0911c8149e735e5f262794f84c44e565b2de4cc725a08a19765b6fd44a623c6b9e85864884960579e50005d4aa7605ce00012dc22d09b171968000550bad535c60000084d046cb9ac49c, 0x49097c1ae76754d3750e364bcba800001046747221f32624306b20384286589b56e8b0473a32765c9e504b584d8a36605bf1101770a28d000c1541bc44e4003262604c00000082309a744f98d6470430b5f6b4070850cb13, 0x5ffc7c6735865d0488e2794131864e50bb841902ec3dc281b4668889d37db1caf10000051c16b3a27cc6b4074063a7221e726c91c9890ced6bff8f8ce6b0cba0911c4f286589b5665aa368589b5f0192cd43d89e989490cb, 0x47080c74aea5e2bd146b3151a0000096b3a27cc6b2031d24c4862ffe3e339ac32e8244713cb565e29b157d555e422065a4487a1917a000038bc979000d573717900000208c26931218358b5c21432c4dab7458239d1939d1, 0xa1b7097c05d9c17bf1caf100033ea98885d4000118012d6744f98d6406338d2e443ce7a0e60e92624311c421432c4dab7458239d193b2e4f2825ac28d2f465cdbcc0111851225533e0be3b449038aa34000013a27cc6b16b, 0x1d301d469f242a8e92ce5b18ce157899765b0cc65a5f77ce0957c7ed4b42d7c59a4c5d801ae76754d3750e364bc32c00001046134e89f31ac8e08616bed680e10a19626d5ba2c11ce8c9d7ff1f8c2cb9ac49c5d45e9362c8, 0x5e36fcf82f4000356742f100196f263a051a00065a1278196f263a019600000a7248e744f99311ac8e08616bed680d97358938338d2aff43241989b56e8afc8c23e9e3f0488e20e3da7e630c0d4429e7221e726c4dcf41cc, 0xc72a36e720e3da901092721ac8e3b5a0365cd624e0e95e8ba9362c8b853802eaf400008c0084d19c5ace89f32190850cb136add1608e7464f941d3e31c73909972795ffc7c5b1a59aa3591c203814d620932d10b13d3628c, 0xc72fe57a1755d4cb442a580bb83578acb196000008233a27cc6b2382185afb5a0384286589b56e8b0473a32765cd624e0255d49b1645c29c017575000002134118ce2d6744f990c84286589b56e8b0473a327197941d3e31, 0x432c4dab7458239d1938ce34a450cbb2d48e98065c9ec738c7172f83994c52c000002134119d119794146a124e47cc860d62d68e101c21432c4dab7458239d1938ce814bfc8332e6b10493cf1f41c7b5d38b648190b18dce, 0x84286589b56e8b0473a32719c695238cb596628b4639c638c17c1cca5c32c000232d12782e97ac233944416800008c26c900ba9831cc9e2f5846728885960031862e5f098000023002134e89f33ca6689890c2d68e101c21, 0x3e68e101c21432c4dab7458239d19396b1ac430f299a262960129d248e32f20e4cb9c4dbbab83bb49b144ae32d0be2cd50731432c0004d3a5daf18244c72220b40cf2d00001180109a960e89f33ca6689890c1ac5ad1c203, 0xa16be0cd2c8ed6bff8fc6143241997358938eb5899e55afdd44dae2cba91dc1ce0bdf8e4f2800cb7931cfa470000041184d84286589b56e8b0473a3273a233a05358c858c54ae399c27940059aa0e628cd0000460047b9d1, 0x4068e210a19626d5ba2c11ce8c9d361e53e1709969d13e65d4bd50b5f0668e90cb5fe41b8fb2e6b0eb56bf751361897144fcba0d523cad707905d3e50c88a4b3b3aa69ba871b25e4b0000008f709a8e0e89f32ea80cbd26c, 0x5cf42cf280009b78a6f6394b0000118014069b0bd1d2196744f9a3884286589b56e8b0473a3275ffc7c6735865d0488e40a20ceb53c975a16be0cd1e53e17092c64ec84b894a89bc880da188850c8a372f9e500008c008f7, 0xc0b46d7500038879565acb00000411a03470be1061d13e70850cb136add1608e7464eb8ccd289b8417708d4c1102e9658000460051c76b196744f9a0384286589b56e8b0473a3272f49b1641e54b07c2e132db7f794f1af8, 0x7ab64c1eacb00060fb62fb0007417aaf5000740300600000041184d5974829f4ec9e15c014203470be0129c43a27ccacae3334a25475c284844624c475e958e0ae0b7a345a8e8b15ec0001011a3ef81072d145d42bd7a000, 0xa2140e1232736ebd623c498170597a08b2be97c1baaec78bd80000109a08d018253a4710e89f34719d17c2cba400a29f2f62f49b1645c284844593c48a27418301c62a97968ba7a662384f928ea0497d7ac0b82dd157da17, 0xcd9cd02ea7f6df7335b94069d42afa6d1280002cfd0b32eb2c0000104680ce9238ed6710e89f3ce809565d9f4889b0ba8882b2ba067cc0d967c998af66ac86610b132d1d1593c112d000000823b3ea25221d2ce93b0145bf, 0x60c00000a621a878d7b2894b12e8f8154b8465d96d0bbcabe06a00012a79a5d2f600008292a197cd029ab27c1a991b4a37e524747240d40000041184dce90850cb136add1608b275ffc7e30b2e6b12720932d596a2569dbf, 0x818825e788d0a9810b29b48267dd8605261a00302d11618002764f0ae00a2b1c157a34482a054000550baa623c7d818400000208c26a034705a1969d23a27cf3a356433085898cb3cbd1608b272805d46a5bf0bb78a71639, 0x2d0cb5834ec9e14801453e61b01d65a895a76ff3673494e446e65104d67acb9d4f5960000084d046c1a9053e9d93c2b80289fc80d1c16865a65fb59c43a27cf3a17538c5513d308b356fd7ec24222c9e235355eb02fa2ae5, 0x74f911494d2475302b994728e000008f73a2a572231010b13c1b0b6eeb905c9311000004e8e4c51a2db2fc310c8c400002309b3b01413da0d5288730e00008d938be050c1a8330d00013690111a7cc180000104613501a38, 0x17d8e5fcf1f4f2eb60949c20d0288e311c84b5fba89b0c513c1acad1be51f2de4c15f39e431f019600000b2e6b1270671a55fe864833136add15f91847d3c7e0911c41c7b4fcc6181a88465a383c6710e89f377ee0f2ee41, 0x3ca001010ef5f1d82f52c83ca0001190a65acc4a3a6c5917192c05d2d0002f555341851c0000109a3dce21d13e68e101e74ed6748b419765ab2d062f8b34a25311e351cc22f288861b8b9872ff65cd59ac0ce432c4c659e5, 0x9a4506b095ce82f9938d465cd62091e6bcb8b964167458b2f36734027b45b7a963538db5bd9c112c45a765b1a80019735882486589c21766d46f0311000909a65815960004aa0c5f059ef2ac84b0000f2de55917aaa9a0c, 0x3d8b2c0f50de6804cd036f498a58d4d56b440a87eb14b317cc2e8d400013477a023da839ab1f9e8abff8fc6181a339ac32e824471d6a798427f979889d0b62180b116241a58a0001ab2a9890002e698818c4d62200000823, 0x9a0a04a96827b8baf12df3205a0000953cc7948a107ae859d012c8bca5a0000010467986b29912b9d05f3272d07946a1971a8000f30951a87946a00000208f3a0be64e254f327a5324512c0d44043bd7ef60ae8b2166167, 0x3c68b023a0f8f31197a9c60f302e0b48fe8abed4ebd5b1c0f4658000460a0f30953ca450b43064b17956466d2ce8b165f3494f3671b168000004119143cc255010efec098964167597cd009ca752c6a6c0dd03d696000023, 0x9a08c7b90a314430c749808f8e49ee59a40c5a2353e2721efbab17000d011857c62c001360de2cec50002623c72e86a00000208ce21d13e68e101e741962554c8d63cc9e86a0282d042996b3128e9b1645c697509193b06, 0x680430c72993cc3518bac859833e4c31b3d8830af531c739667602888d71818939eeac5c00167d963e98d8000461348610a3cc3514cb2d9748091631462e0a02edee9bd8e58b800680c5ee331a62e00011b2760c2f98d000, 0x411d5531d9d0e8dc6848c9d8d44717d44e81c490fd3b2785205eabd18f570a7d02e0b15f82aff0307455f610f9717d4c9222c98e83b6c80004ce9f0c78000e965a629312c859941f65af8638000268231eecb48518a, 0x64ec6a238be8921fa764f0a404e57a271ae14fbbabfc0f25e447b37650c90006058a8ca0004ce4e29c40002309a0a02edee9bd8e59280051cbf5a05a16480001184d31c3a59690a3143e97c507512c801405dbdd37b1cb20, 0x214628e89f3196430c767491e1e59ac2d0ff907265ce650ea33d2ed6de6b9963300009959632c001c3a9fb2c00035652e5070aca0000010463dc86340ce8c5cc731c21501e5d23a1d2cb4acd554e6c80c5289648c96e3424, 0x31cc70854079748e874b2d2b355539b20314c9283afdb4237a8831aaf96609eaff3da8399735819d8e5fcf1f4f30488e3300fd12e200c00aa90322324000004119ed41cd58fcf455ffc7e30c0d432c4df932e6b10485f238, 0x5f141d92a8e6497198d3170009f1311e35132ea899e66480000082309a710e89f34704286598ece880d8bc07218d018e4ba4743a596959aaa9cd90324050176f8cdec72c800000104613501a38196744f990c388d033a317, 0x21863b3a3332b355467bffa2034d44b61c73092764f088f126b82f482b58f05bd1a2d47458b380005e93630db8cccc0028e04341cbd26c5f142d9000000280d1c32d214628e89f338832da010c31d9d18bb1c6405e93650b, 0x65cd624e4125ffc7c2eb1c2144331cbf96613803f07a87ccc000023002bff8f8ce6b0cba0911c8c22f89d67464e7470d49c4f3792f78ff42a1b43d43d85a0ec1acad0da0000084d046710e89f311025501a3865a428c5340, 0x3564eb170000041184d3a27cce20cb680430c72384079d0c510a65ac5c4a8881d2c71903380502f82eb27c2a5e93601aa16be036e396600a436800046004268cb62e639018951d28e0e89f3388d00c532d110c819c028, 0x208c369d13e671065b402186391c203ce82f993b1c6405cca8b305ec7c281b1c0005ccdbde1a62be198000ceafd97c2fd32f8c990000002135972795ffc7ce89f3196430c72384078e5fcb178552605b1b741406814b1c, 0x272ce2239e65ec8b23531622865c424ad674a7a0633e0000047b9d13e6430c72384c544223031eebc0247b38674a7a0633c000375a333a000004e8e50c8879cf43a667000023d035ec5cd642cccdafd97c15e32fb2d90000, 0x218d0014320cb24f69007e88f14c4aa993ccbd90122c6291a84fb415cb031ea93a684cea0b29dca1a945083da7659ced914a2e564508003a1de5a10009fc6514f650c88289a08000034829f0283a27cc8618e3888e101874, 0x810c9e42347de7f413a402d93c9338187e09d233820a45198000408667f11ab6b083973cf9d93c2b825c7f4901a5d68c859e41be7ac86dd1198001ba20040000306790f2000e1e790f20003068ccb38000463dfba98e, 0x3f9063a890468cc748104b7f0f57a2be7a7bc7c47ee18c0bac1241023af3914a27ce8090000d57bed18000204334829f0800fc1d27f11a8264e904b4b8409e499806c859e4fc0376e6008d9344e0bc0403000a4b8777f344, 0x5875a2648049c053e705974fa0fe1b23ccbadd4077aee1ed9ae7ac86dbf4e24917eee23c0770000810c91a3efd0e9053e4b93fa09cf09d81dc88b2a64e25c75a61a061dc00642cf2dcd758001ab318fe000c3b495e7f2e, 0x73f1fccd800c0a7f0fe00036e5e8af197a225654751b3f8001c1385d4771d459330003759b0eb000354230460000810cd20a7c1d35410c1001f8f24ec9e098cc711a3efd0d2e4fe7f59111980649b033a29337df04177838, 0x3785353e0d358351e75d381d43a8000200058749eb82d7faa0f31b61d33c351a8b689c07829b2a40a4a060eb5ca792762633efd0d2e4fe827528872c1a266f0cd97a3f6c793e0d39d63b09c133a2971c0a1fc18aefd1d0af, 0x9e13b0f31b61d59d323b7e1348a53e09798a439308eca063a8000204326db541e69e1941c16a3516009a2701e0a6c975e1d2354814940c27504172cfe8267e0f24ec4c67dfa1d3e4b88884c5a727a66c88b2aa279184bc68, 0x1cb3c14a077525031c8d3e0e9aa0860800fc7927626331c46801344e03c14d92eb697941c16bf1d52e93e646d2adf943b2a266450cbcad1d400010002432468fba9208cb5afe520819d0d729922f0e47541e44b93f9fd413, 0xe86b94c91781d64ea9f0800fc1d0c74ec9e15c12e4fe7f504db7a22d3abada5e50010e082c6bfd463a6d393d6efb392ab98b155b5ad3265c2b16a60800000810ccfe23504d3e05ed2acec880f0bcf541081330000810cd20, 0xc081dc000204334829f074d504303f1e49d93c131a942347dfa1cfe826396fe077722a4972c0c08c7e0c913a1d6b59ef4101d435c1b9339a63404064b7059411980600c000105aca6ce4721e7a432468fb8465ad7f29040c, 0x2fae9ea3641526340000f70460058e4ec9e15c104a7979e2346598e3a27cc862034707133a340050c817ad20cb2cf09eb3e14323fbae50c8879cb3b825eda8c74c47a20a2c3ba8ea2758f569977a256624d1d16220000006, 0x6399d1a0028640bd676520cb2cf09eb3e14323fbacf0ae08253cbcf11a200680953cc352230eac842a9c9722618200004ec9e15c104a7979e234143a7697906b1b92a243a8000019d93c2b802831c74623d100ef58e0ad16, 0x460058e4fea4020206194e5dc869f71f11f999fd4ec2bf7f33a203470744f99c419663886340050c817af45816c9d7824dcb2cf09eb3e14323fba86d1a09a0f32f61a88d2e00d00003dc11801196638e89f321880d1c1c4, 0x1d311c50c495e958e0ae0b7a34768b0b11000014c9f21c29ce89a6c1bd3005080000208d8e6744068e0e89f338832cc710c6800a1902f5cb24f6904fe9d8cf19f0a191e202061941a1911490a788c200003c814e29c000f7, 0x8623aacc2fdb478bd44a95b4b71b2231010a4cc002731c27c9474c0b469b17c5a51d4000268232e73b08771227b7857ede4b309cc6800000208ce89f338832da010c31c8e101b1c9d93c014570641964401732a26dcdeaf6, 0x3f2a8827f1cb6f42aa795b3f80019595b2b6001959bf37800197358824bff8fa0e3da430c743187c2146019b48066c000ce4330297f9064de7b25f088d96800cd8000030286598e4063a40d06d3a27cce23402188e2d307f, 0x3fb429110000465bc4832ce692ac27a0000008d3632e6b10497ff1f5ec2144f0cf1107f0482dbe687f00004d41c7b52eaffe433acfe66ce69b449f2a31731e28514b3f8001e40b91720001013e27c0017ff1f8c27b507356, 0x31d42d44a6c388d0036880ce8c686835619c8657ff1f65c9e4f6a0e3f2d620911c8c24cdfce394ba6940d65fca0bc546a123361f83f8b295b904de5753f910900222cd9cd009ed154617d9dd0aba0554cd8005444ee5d94b, 0x8243388e2793a221432310ca07f000001470710e89f3196d0036880ce8c686821919d029972795ffc7dab2032185cca8af631c6dc0d50b336ac957e4ecbb2b52387e18d0c4cd80000213501a3836e744f98cb2185cca8af6, 0x31c06b3a31a3a371a859fc89f2183f07f95b9311165fca02c911000002cb9ac4124f2bff8f98e3a288a70a33e68061a632cbcc5bd110000462f89d358754d3448622466001c28c6c821fe41c401bc888000015ffc7d97358, 0xc72419d68be10a37e1887f165906215ce751a956ba33cd84ee7596f1212ad760001108cf362a25b76ba7584f4d0001612334660006a8e404fc7c81720091d44fac184eef5c015255d8b06fca33000005973588249e57ff1f, 0x4f27b5071f96b10488e4612678e4c701acbf94178a6819e215764310fcbb00004d00208ce89f3196430c72034705cca8af636e06a56a1277e711a006d1019d18d0d06ac3390caffe3ecb93c9ed41c7e5ac41223918499bf9, 0xc88e9d778000028e0e21d13e632da006d1019d18d0d065c9e57ff1f6ac80c861732a2bd8c71b7034bb1578c695b0c43f2ec00013400a03470a25361c43a27cc65b400da2033a31a1a06dc861732a2bd9ab0ce432bff8fb2e, 0xcbe97d5bb1000000426a38388744f98cb6801b440674634341019b72185cca8af66ac3390caffe3ecb93c9ed41c7e5ac41223918499bf9c726380d2225d99303fc3187cbbf2fe5051abb00021919d029972796acac85164e, 0x65cd59ac0ce433c7d3c9f982447230933c72fe4cdaf85d89cc709f251d3013631089f1083f07f6387a270a00640a940c5ae3360000084dcd804f6891b62b7f590000cbf9405931c000bff8fb2e6b10486711c4f2d583203b, 0x9a0a02e81a5d8be17ed0b4d8570444debe38e576000046004269d1050175ac0be2758419749c64b78444639c3538274b8e5d80000084d196639019d13e64311c1732a2bd8749b7034710dee74100c6836b401a0bfcf6a0e, 0x3360a02eaff65cd605f71f4f32709d6105d83847fb265f0c96f0888c72fe70d4e0152e3a1f65b0fce1656af16380ed364513360000084d65cd624e01a3a342d363101117cf1cce09cebc5c2b260001366f5f1c72c4000023, 0x5d97859b639678000008230502f89d32e6b12713caffe3ed582e98e3a384192ce012a2a683c2d5241fa47b36000be07d20c4c4b228386c5d80000082309b9d04031a0da744f99c4196d008618e47080cb995136e6f57b01a, 0x32e33d78800002cb9ac49c824bff8fb5631c745642cc19e450cbce75e33884289586342c3f2af95abc40033e4c4b21665f1be62557ed0767c000008be274d60e8e10bc28097eaf6c64c98cbb3e00008c268280ba430c72f8, 0x66c000008be274cb9ac49c19c694cde74100c68e89f338832da010c31c80e6f4e19c02544461a71d96e74b281fe849934d564c0000082309b9d18d340218638e88280bad605f13a678cfb1caf1c213799b095110bf59317a, 0x3542d3628919f41d9442d862154602ef10b9132fa8d5de000008f7406200e21d13e62219b32e6b10497ff1f75a2f8cd8cb2186383f07f06ccf320e4ceea37d945ce707a95d43280009959e33c001c3aa1b3c0005e8cb8cf, 0x4d8a26600481c23fe7593bcd804c9e05f677782d10892de0016113c2780006ae201c809f8f902e40123a89f58309ddeb96f58328e8f66c57c120000015ffc7d973588243388e279336200e89f3196430c71c447080c44336, 0x1aae6b27700000426a19627085a013bcd804c9e05f677782d10892780000084d388744f9a3819663a0390c5df2e91d2031d2bff8fc6165cd62090ce2387b5073563f29e50cb138421b44019b5e39d18d34066c06a85933, 0x5129a0242fd9d64f13baa2e3947aa795a4d00000084d0467b5073563f3d157ff1f8c3035973588243388e3ad4f286589c21e6804db785f6768ded15501fabcc4482a589a16f001c558c05c504262525c34a770000713b81c, 0x680430c74075df2e8b7a732fc9a0cbdc651341c242fd9d78c89e27739ea8a8f16f000004269c42de5f939a3819663a039d13e643177cba5ffc7e30b2e6b10486711c3da839ab1f94f28650186d10066d78e74634d0285933, 0x66d5280d50b27a9b0755989ca3fc7f80000280d1c1d13e67106586d10066d78e74634d00863262de2554c9e65ec3510122cb2a8cd8a66cb8c451a606ce36b6027ceb4d00000084d4068e0e89f338832c36880336bc73a31a, 0xfe7567b1d5000cacea9d5000004268234707107facc4c466f3a080634744f98cb680639018955df41e7610e5fa6a2f213d3500000084d04680d1c1d13e67106586d10066d78e74634d008618e4d13b0874de12a22074c07, 0x65cd62090ce23918436af14f27b5071f966c4cd315075fa4f2519ae80f27210aa2698757baf00ba4ce247ed14809a03f6029262fcea80043b2913400031d28d7fa1920ccb9ac49c825c7dd6a0e3da974671a50a6b3e16d87, 0x634bff8fb2e6b10486711c8c21b578b564329e4f6a0e3f2cd899a62a0ebf49e4a380e754099556768dec29d50000047b84d432c4dab7457e42033a0cb31c744f990c33680ce2238598b20679141d32f91d4c01c2c697ff1f, 0x626d5ba2bf25ffc7e30b2e6b10486711c3da838fca7966c9883699b5e39d18d18e1d341e858482672f97ea3a9803849e4a335c754ad95ad6e4f000001196638e89f321866d019c4470b30402c819e45074cbe47530070e74, 0x100744f98cb218638e22384063fd642cc19e450d44e2320bfd97358e3eeb60913c4141b03fa2c85a0c4187753aace07f8006ac8394f1e9d4f3486b1d5000004268804068e07fac83a27cc6590c388b3067914351388c8219, 0xa95d5d6455b2de002f8da54d85bc0000109a3fd01a383a27cce20cb0da200cdaf1ce8c69a010c31cbfcf6a0e65cd59ac0ce4338e78fa793f30488e33e8c24f0b7933598cd87f80053279acc0d45fb6549e0000021347b99b, 0x7f858e06236ab9911a40ff000134008f7470744f98cb2183529053e9d93c2b808021d3f9019c40da66d78e74635d0c47bfa2f2657335c02c75751a349eea9a0003402187b0af22c03cbdaa6acc3500001198e1d301cb793d, 0x9fc7478fe673efcb8da36c79e652e5bfc2c70312d560cbed789e00000213411a03470744f99c41961b44019b5e39d18d3402183fe764f09fd48087570a7c5bcf313c1a84f4d455b590bd93471fcce7df971b46d8f3cca5c1, 0x2134118f74068e0e89f338832c36880336bc73a31a680430c70ff12a22074c075decda764fea4043a85d3e4d8a2467d075fb7909ee59a9a4f3a188f8265e7335c00a50b634074725dd47f800002710f9520a7d3b278570, 0x51d718cb933c72fe51113300000426a03470744f98cb31c66c7faec5f0710368805e39d18d34021825444407a0ecd944a8e350bfcf6a0e65cd59ac0ce433c7d3c9f982447230933c72fe51125a0001367610e61d784d4000, 0x38832c36880336bc73a31a680430c72ff65cd638fc12266a65053140d81fee317a8627f0998000021357ff1f8c2cb9ac41219c470f6a0e6ac7e53ca194068e0e89f3196638cd8ff5d8be0e206d100bc73a31a68043283a89, 0x8ce3fc0000109a08c368cb31c710e89f347080f3a08063466d788ff5f0bb12d1339d93c27f52021d5c29f5ee27b528f1f684d1c7f339f7e5c6d1b63cf329705fe1638188daae644690200000014b480c7f8fa4188e0e89f3, 0xb2a4f72c8ffe8623dfd17932b99ae0163257909a4f751508d2340ff000004118f74702013e06d1de0a2cae5927b4829f4ec9e15c27f0cb3a3c7f339f7e5c6d1b63cf32902ae0bfc2c70330592b7a3905a3b48eeb91055236, 0x31c710e89f336e6f495b4b8b066c50c798921b17a12b0007b074d1753266c000012c60a0e8e502567b12913325600302d1826600000d20818824141d11431e62486c5e9214958000463de9053e0513f91c0801de9f0368cb, 0xd911e8b0b11fe001e8c46a242a9110000460047b8cb31c3fc9cf75ce8c6a12520a7c0a11c0804f9d0c47e66257119860a825600011801a414f847e741fec9fa1e66821d142340c9fcfe8b1dfc635090142384062015e0cb, 0x9a3fdfce3965cd62092ffe3e8e0400ef4f8744f98cb21863901c2a2501fe83a0a250000008231ee8e04027c406af06598e388744f9e74a400a29f0ff848c689cf7525799cfb9b46d902b05bd14446dcde99b1431e624d1d, 0x31d41d0507f881da21b1c45324a10c90619d029d6a7941c7b52ef216acd03213a674f943220c418c28923e5d564f06e319795b32352ae20d88b095ed175c2ee9c47829666c003d61762ec0066cd42909a63b0b0e4ac00001, 0x6b1270671a55fe864833136add15f91847d27b5071f9e3f186068ef1b44b78067a5dadbcd72474b400132be148e0001012d25a0001180109a3fd1c0804f81b477e7417cc9ecabf9c72744f98cb21880d5e2ffe3ecb9ac412, 0x3da838fcf1f8c3036090be31d9d0de12dc821fd342ed6de6bb9a687d11c6c5ff1c8609dc00023cf5a15bbb3f5e76b1aba6800008c008f74702013e06d1df9d07f8be64f654940cb31c66c6d25ae013228a99b0003dc11b2e, 0x814cb9ac49ce3eeb5ab2bc3a27cc6590c31ddd7807026709df212d774ca85d464c9c68cf36688355a0db7890e08e6b4fdf995ba100c3aca1684957e5f558000008f7047c0197358938338d2aff43241989b56e8afc8c23e9, 0x75110b4f8b97591e17980009afe71cb2e6b10493caffe3e2f8c707f74ce9e20650c882886248095a256642efd408cd788001ab3917780009a0047b82347080ccd9b72e62013e06d1df9d07f8be64f654946395fe864830ce, 0xb5dc6d51aa569971979800046134009d13e632c8618e47080c402bc3366dc7fa7c0da3bf3a0be64f655fca0a5ffc7d566411512003f4adc98865071ed4ba5446d575c858e597279e42d58e212a3fa06285aafcbf9418e212, 0xb2afe57ff1f578744f98cb218639056411512003f4ad5e79b009ed16776b9abaa362b42d79800046134009d13e632c8618e47080c402bc3366dc7fa7c0da3bf3a0be64f655fca0a5ffc7d566411512003f4ad2e6711a02f3, 0x6ac7e7a2affe3f1860693a20ccb9ac3ad578744f98cb218639342f1415907262f3150e0f9a4800fd2b73b391703913083a8401a956bdf93fa13ea7cab322bc4000230021355623840666cdb9731fe2013e06d1df9d05f327, 0x64f655fce393a27cc6590c406af0c71ed41cd58fcf455ffc7e30c0d5e2bb5b7a19626fc8941ae6581fa2020a1812017980009a08c008ff4321b5071ed4ba8e0cd951ce82f99388055836abae424066dcb9a7c1df654943f9, 0x8c30350cb137e59d05f32765c9e51c0801de9f101abc0da744f98cb21863acae397f24a0cd97355836b212f15dadbcd7734659c6c3f71c8810c179ba7ca0c045e19b0003565630100008c0084d1fe8e04027c0da3bf3a0be, 0x3f3d1630c0d432c4df90be64e8e0400ef4f81b4e89f321863af09285da6bb8dd38e390c1763a7c843693b9280009e728301178bb00004d1de9f15e173590bb372d07c72256f8aac000004268231fe7b5073563f3d157ff1f, 0x7f38e597358938338d2aff43241989b56e8afc8c23e93da838fcf1f8c30360911c4f29f15e10c0ff1009426825b909d3e505de190630959ce5e93650b25000000823ce8dbf9a0ff5ffc7d9735882432c3f99b0ba7b507356, 0xc887a04000000208c269c43a27cd1c203ce832cc710c0da200950ef1fecb9ac0be9384e99399b0baab2f0e10c724a0f46419c797dc70889d21b4000230021347fe7417cc9c36a381003bccd85d406744f99c4196639565e1, 0x65cd624e6413a338f080889d3869c70ff00008c00b2e4f21b57ff1f6b10486711c10016d071ed6ac7e7a2c6181a8873a0be64e86720e4cb9cea0e89f3408710228f24078d5d1e5f18c94a3f43c632453190cb000004e8e50, 0x1e47111c2031978e5fc8ff2e6989642cc896302200fa22867494000002135972795ffc7dac6413a38e5fc8ff87c30054c409c2378f84831fe00026bf9c72bff8f92a5789f0850ff3e1102400c01fe00011801ce82f99393a]
private def sub_c_0_7 : List Nat := [0x65c9e504b58c30a04f84904d000218c3c2bc674000010463df3a0be64ebfd0c906e3ecb9ac3ad2e69896444bb7e0c46005deeab5f0891432f0c4cd80004600426b2e4f21b57ff1f6b10486711c10016f3a0be64e745051f3, 0x64e4e90c90675a7450531334b907265ce3e6810791c447080c9434066266d340c510a31953e5f0ba84b06e189aab5d3609b25000000823662681a067417cc9c9d3583a26747d1141bca9e2785d2f5841341e84d000000e63, 0x4f2825ac2e35027b30c5c23e03fc00023002744f99282ea639972790dabff8fb588243388e0800b79d05f3274143c8e223840666c658ff19600011b3154f8342e99b00000411b2e4f21b57ff1f6b10486711c10016f3a0be, 0x45832c000234c4b216626822865d96c3cb7e7b10605da1a57070a7700154f089ec3e170934000046004e89f32505d4c767417cc9d973588249e57ff1fc981b5021c447080c428c6196b22a98ff4183fc0000138c63b31b2e, 0x32e450144ec4083c93d54ec1a78d1619005b6fd8a06c88ca6624479180210e345795a15c7f80000208c401d13e61b5021c408a3c91c203ce8bfd9735819c2f90571f4f30488e3270b64a0c717538c3fd3b8cb228cb61e54e, 0x4ee00026828408114790ff25082ae1299b8c68198d4ec1a8b0c85538f23fc0026c1bc7b25f20a00008c140952ea222482a743e628e293d48b79094000050114cbb2d1fe254badbf51278d4751361c6a2d42f81fe00026b2d, 0x5f7c7ec703d5da000792044149e822aacaa6830af2815da000118011e481105674635090140452f483e3ca8138c3e83032495b1182b8c08aeab0005a1a1a681408000460073a31a8480a04a975a2911cda60481582c2d3d1, 0x64ec693ba7a41442d769e345811c8a19788c4f57acbe89102e0b0c0e8abef8fe673eeb960672e07a6d1b63cf9b5028b188d3251ac2d0ff00000411e741fec6993c240508107927a5daa3a2310b45811ea9af541f02e0b0c0, 0xdab7b0602f5663c7e05c16064beec18320007b0af4485e2000008234c45ce12028ce8c6a23327414b208a19765b2fa2420c458b2f6a8c0e68bd78fb6f82c0cb3d2ed00000411d20a7d3b278570050201d42041e59d07fc24, 0x3e61b720e4cb9c32c7facc59098814080750810228f24140c97691465b2fadfa0c20ea66d413d06400000a033a27cc368f2408828141c4aa64c2e117c532bb400001046b31642622e60a33a42464ec6a232edaa6831162f1, 0x9fc1151c2032e698964245c2b790cb93dcb3535180ff279d0c47bfa2f258eb0b49709dd44baed0007b10601e1fe000008cb051907265ce3a27cc36a043881151c2031fe988190954ef6fc9432d06400000823470711019d1, 0x27ac52a6b2d3e585599a7700152aa6a306280002683231c32c1406d320bce8a604368c04004ec9e043ab182d4c302a23e0b7a34582d2f3000004118f73a27cc36e41c9973865a773882204a83268063a9053e9d93c2b8028, 0x72425d76800002135019d13e61b4792044ee828e2032680638658289d88e0c802d602a66e311432f45d9244837a212234ad1801fa2b8c0000004119d13e6710193401960a320e4cb9c1b422a384079d04a8884eebb580de4, 0x5da9cd665c6b30cb49ed4aab858cb2b4932bdd51a0c0000004118c03a27cce203268032c36845bc8bb49eaed000004118f74ee744f99c4064d0065d20a7d3fb20e4cb9c1b502045471572f254d2c796518165122d24bcf75, 0x634bb5052ac5320868997a55800000e746343c90220a050116d0a0c1f52f95647937aab00020a4e65fa8bc792bc65e5f5a11f4bb4000010463dd019d13e61b4792044ee828e203268032e9053e0513fb20e4cb9c1151c0c0, 0x89144c4229995b45c3f1bd8a6d0572c0c412f3c46a2236999c99b0c13c30000001046744f986d4083c8e22384079d0400cba400a01918e6809dd050c0848c695611432f1228988495ace94f40c064000008f208a81014674, 0x18000011a0a64e2f8144ec63509192448a26a66d0d174183e97c06037b2fa814ad88c0f17ab41817059eaa9d07ba94658000460047b98ece8c9c5f139eea80ce89f30da3c90220a9d93c2b8028a40c6a121c4470450cbb24, 0xcd89c4005208188241405774b215930000503e8302ac38d45c70a174bec040051395aa7556000aa77b106277000578bd55319600011801406710e89f30da3c822a04ce8c9c5f028634bb51c18e2723006595e2f5b2e5f0fa, 0x4154829f4ec9e15c2120cb8909dd6403c21678d0122c46011e232f581705ba2afb5cb031eaa0907af3ec759311ac0540a9914285ce33264e3c004ea22d7558d5d0a412316d3b8000473c276271cec42990cd9c377338da6b, 0x8c008f73a27cc36a044709ea12674634c9c5f028388a3a232990643c901b1ed46b21d310bc9d909010471409c7803926186d39160481582d3880000208c7b9d13e61b5022381809e9019c41e41173a32717c0a18d2ed, 0x11aa0bbaea50620f485cbe458960004f0504a7f33a8200008c00e7463480ce89f30da3c90220a848c9c5f02889071138d1738d2b5562ba8169c4000230039d1938be8481b4e21d13e6a6538b26575d1605a71000741852ba, 0x140ae8000010470933a31a64e2f81444689199c99b0c13c9c4000010463dd0191432f9d1938bea414f98d1d13e61b4792044150901444810c21138a3865a9ea764f0ae00c99251395b1192c341a04b96063d55ea8260b3cf, 0x2a26f624d055e84f57a95f2c6bce05c1606f582ac2ae707a953b8004160d92c0000460073a32717c0a18d4243a27cc36a041e47111c2034143013d27732f1212c1c6a2ea3a23271369812052bac16300001b4051c8a8951a, 0x11096223f754ee578bd19736f10c10959aab4409ec494609897a16382abccbed58a8ca4c600001ee0041184dce8c9c5f06d3a27ccbab1a8480a04ac470af3c276258eeb3f8e20451e48e101b0d4d8378f628995a28688173, 0x88c9c4da2bac0902b058c000008c5f0284081147915e2f465cdb8cb5c625623c43a2015d7aa7c3c702e0b48fe8abed48bd5b060dd7d8000023dc1184dce8c9c5f4ec9e15c0144fe635090e89f33881b422a384063004a975, 0x5ea71a569076832f972c0c7aa4e904b4282cf3d5603d11ba9541107000d00d0331a2f6fd4ca770006f53d51731ca6689a71000004119d13e61b5020f23888e101e74848c9d8d0be050301a01a0662bed3ba0a4f545e2428e, 0xb8c450424ad682b960620979e2355d667266c304f1070000051c1d13e6710602030da3c90220a4ee41edfdc265a41c0000104680ce89f30da3c90220a8914829f4ec9e15c0600323881151c67453371acc5172282104313d, 0x5e841c000013a27cc36a041e48e083a7c1a841c00001470744f99c40da811018f24149c4600454ee41d7693320e000268239d80b72cde426600000a383a27cce20c04061b4792044149de764f0ae14822444620e63a89a99, 0x250000008c03a27cc36a043881147923840641caf17a32e6dc940cb97cd007d2edd9641c000952ea4a288340512a3ae31280000041184d180744f99c40da1151c20320e254bad063d8a2450d1037b4149ee59e2511e24af3, 0x826fe8bc9950b058d5e996eea4cc0000109a08e7610721c300e89f33881b422a032bc5e8cbd4c260a6c9ea73b30a080000109a08e7610721c300e89f30da810e20451e480c945e42604f53654db8c7c93b8001109cd055c6, 0x4069dd96acca9596706d20a7d3f8196042ca244da3fa2f2656e023457bdd49e00009a004118f7470710838c04069dd968d0228a0a7610ea414fa7f4f0064744f986d408116f213327b5358a1e24603fd645740d84f3a188f, 0x213411cec20e43a78570a413f8600323a27cce206d08a8e101a7765a4cc442735996630693da944f0afbfcc1fcb8bcbcf3288da066446904cc0002309a0047ba383a27cc36a043884cc444ec20e438600454e76609e896, 0x9e1482b853e20e43899b406624f09eaab2e06557818230edb2063d5ac7054468982e2f45d385a90a2554ce0d46cb30838000033b278570a413f8e8e047dc57dfe17de5c5e6fb1948196b5b4a3600152eba0953c76fc9e000, 0x4ee00000b31340d005f13a6b0d58e893312a5d553dbf22865d44a7c4c478d47610a1aa48fe4d233a0d49980009acc5a020ac1a98964532b7f8471ca992296a03620c2660000084d046300191d13e61b5021c408a8e33a4ec, 0x340bff8fb2e6b0eb48a197a1a8317c4beb2ab214166c640b054d80069e0638da820009f06a0d4000005989a0680bff8fb2e6b10486711c4f2d59020451e47444a97554f6fc8a1975129f0f1a8ea1a7f0ce85b06b91269292, 0x266bff8fb2e6b10486711c4f20c8945c6174384f9299b7e1fe2006407797f280e25e4e753b80009abff8fb2e6b0eb5020451e4d01989334ee8286a5bf532a6c65a814183e97c4beb2ab214166c640b049980009a35105331, 0x536000009071800c8369d13e68e101a7732ea6d3b8005f03e90632e6b10497ff1f4083c9412c897c1b0badbf3f81fccea9b00000489013699c6c0c282000134009d13e61b5022031f43c9061071808e17c595c7331dfc9c4, 0x574b61a62a5a9f888a58bc89caf4000010260519d910604bf5a0088bdaae80032e6b1270671a55fe864833136add15f91847d3c7e0911c41c7b4fcc6181a8865d56925aab00004d5ffc7d9735875a44a9b5ac112b15e15e7, 0x558000268013a27cc36a0420e9dcf6a0e6ac7e57ff1f8c2cb9ac4121807114cdbf31c80ccb8f22280c83fc3110b6a5fce3986c2f8424ad99144d39a382664e9d6a79432c4d6403c136ce1d328dc9d90b2fe1a710a6d012ac, 0xe01c0b821aa582ab0b99ae17804d8124c353622f6ac549c0005f4c85ffc7d973588243388e20e3dad58fcf458c303510a7969890a3e0bcd0c939cb585b58cec5e000046dbcd7734a3ca94d7000458810792ac574d312154f, 0x31c65c8a4311092b470a7326686589b56e8afc93ce74145911d3e4249ca6cb99ae17804d8124c84c47c5e0001ee0042698e32e3c88a43165c9e45122c17c21256cc85329cd0cb136add15f92ffe3ed61d6c2140811429f75, 0x20ebff8fc6165cd62091ed41cd58fc8c0064744f986d08a3c9398e15336fcc707fa270c442da957a572600bccbf941468bc00013400a384068b0839d13e61b5023f9064bff8fb2e6b1048601c45336fc3f8f2c730d8ff480, 0xe7d340882bd00000426d36b5804c44bc26998dd5e800458ab1560001ee08fbaaaca6d6b1cbb77d9cab00004d604930d4d88bdab15560005fe8648371f65cd61d6acf0a6a6d27000ca1910511ae000004e227740665c0f114, 0x1e441f1ca0322865ce21c69368e0de97e7f230099b2e6b1272092ffe3eeb53c8be8420c902045ce96fc3fc3186d200420853fd2b673cc835ce9f2125a49ddd780702e086ab68aac9812f95eaba3a64ee51a4e000af5811a9, 0xb444ac0000147080d161d13e61b47911432e710e349b37acb9ac4124f2838f6a5d5ffc7c5f0ce34a865ab0324081fe18c3610821656e5b53d320ee650c88ce0d765d782e235292b1771d22e14b256000008f709a744f986d, 0x2421fe1888410a0f256e5b9907732ea4e74ea7946e42c349694d848404fa15d34c3a753e8f276090000009d1ca0ce1e0ea549c0002680120e300e89f33881b422a034704cecc3f9c724510224e0d88b095acb026c08d4a96, 0xb8d7b14c97ab7e6383fc4f07826c5e536b58e5dbbece0900018111b6777b45e0000021353ba03470744f99c40da3008393317c4e997358824bff8fbad19c695ab03208a3cb3a11432e0785e598a1b8e4bf1bd38d26c95ac8, 0xb5804de12d1698a8af6dd0112acecc635c5aaec95800002710e89f34061b4792044142213623818041c99845bd88c45d12100000411a03470744f99c40da3008393365cd62092ffe3eeb50cb13064810228f2ce89dc24128, 0x470744f99c40da30083933408114790484142209092b6046a4885ed0900000084d3a27cc368f24068102420a2ea484cb8de3d80c883affe3ecb9ac4121809b0365bf0ff0f0424ad3882211c13317c4e90c8ce814d5822d36, 0x6260c9020451e59d0242894f8988f1a8e1a8c217b598b8c2231c91432f26e6192ba6d6b0098896eed336739713644d9e934b032b4a5a7606b138ee44f1761200006fa50770005a2bda44c898006046a4885ed25600000a03, 0x1800c8e89f30da810e20451e48e101e7420ebfd97358432c4f8fbad8244cc2418a214cb4e29282437194cdc231c1fe8802166c2f227d36b580f1bb89bd9ce5c2400000213411a03470744f99c40da3008393365cd6209219, 0xce96b1bbece72fdd4240285ffc7c5dbc333c174601d13e671036845bc822409e396b02f89d61a43233a0532e938eb5ab2381c2aed52ce9cbb8fdd00f4ca191188b8871da12703b01dfa86d96d1192001eb0c917600000823, 0x98e7fac6107cd8b600c5fd2420017ff1f65cd61d6a5e5b57f483800002134118f70900a02e8c03a27cce206d08b7917ff1f0648e33a536b58224cf377d9ce5c5df7519244c7a50e37b42626853192000008231ee13419536, 0xc2aced715da1920001184d002744f986d6041201405d18071022de4c72d605f13ac34cba4e0324083c91c2030446a490e15670e996421251ae83213849d338095121000136f2639842cecd4e152f49b16411b5028307d2f8, 0x7242a252e4285a16d50c07266001010ef7d04a0000010461342402817c4e97fa1920c33a0532e6b12738fbad627085ab05d1800c8e89f33881b4228f24077930d639192c08908e1532aee74e5d7419419c2ef56444095ded, 0x4e0380f790a46337bbae3974d8d6f7e42b9ce372da3100008c0084d3a27cc36b02470711660880900a17ff1f8c2cb9ac41219c4710cc0a938695ab20e3da174190f26ae628854de9798e6f7b92267908e6231000355e5a35, 0x4f5439d310a33d90a6f15dc73c02f7b924620010533b3386a485e14a1d846d0a2c16ca587d43cbb40f1270000460047b84d3a27cc36b02470710648885984a139848050bff8fc6165cd624e21919c1746003208a3cad1357, 0xb58ddf670bb8c2cb9ac49c8243d19ed0ec1a9e844c4dbde1e92700000208c268f7470744f986d388324442cc2505f939848050bff8fc6117c4e997358938eb53ca196270842e8c0064810228f2406c0918b3b3384592760d, 0x6ab45f061f06255c00001046134240285fe8648371f65cd61d6b138423382e8c0064744f986d408710228f247080c648884e65f96620a2508c69b5ac33c93ad1089bc38d596ae4b43778900c90000041184da6cbff8fe74, 0x9d38e4ab80000208c7b84d662681a00285ffc7e30b2e6b1272093ad0bb9d29b5ac026679bbb4fd9ce5c5df752ae3d188e0d12a222e62a5a1d1484488cbec3d00002333c0a17ff1f65cd61d6dd04fe9a53b2beb03548ab951, 0x60468014116230bff8fb2e6b10482e8882ae2321a0874624404aa03352d010c8ce8149e610b563e5305262b7cbeb70f38c274ce7e1ee5d1bc39c610004ca8c518800e1d521188001ba21c4380009abff8fc6165cd624e5f6, 0x49c0001180109a744f99c40da114240280ba3248c0882ae8e0792040643007a11022c671813313402f89d35841c7b7080c2a1c7be60a304b32f0ea0efc73784610000460051c1d13e6710368f208a810190c00903247a19c, 0x3404601432e6b10497ff1f6ac174441102ae2321a087462308b9ac8175304f7f3ea1cbe15bdf33a98e443800046004269d13e6710368450900a02e9182aed01ac20e3da301022384069392c8ba3a97cf1c8ba000cc518574, 0x3f89380004dc1ab2166532c238e48a5f397c830610000460051c1d13e6710368f208a810190c00903247a3316800a02ea0335221f06e1159021c0002300213501a383a27cce206d1e411502032180120648f4352458ce302, 0x1c59748a0de1ce21c0002300213464848050bff8fb2e6b1048e89f33881b42285d23080d1c0f2408301a0331184220ab88c0643d08817510ec08d01735909385d25a1debe067df39318e446000e7d3412d00022865cae433, 0xcba6b87399d118000008230900a05f13a5ffc7d973588243388e2198149e61085d1800c8e89f30da810e20451e48e1018c9680461988f460421c61095110440ab88cc20d5c2aa021df0e6a805b16a0d5266509a479dc139f, 0x112b61bb91303131f6733dbfa7f9cbae1b1823000023002710e89f34701b47920410e350441754f8988f1af6406a242402817c4e90c8ce814cb93cc216b0d582e8c0064115a011866255f0829252b34b2103574ce9dcfc39, 0x10e9f1311e31a85d44611465b841492959a59081aba7872674d703200000426823388744f9a380da3c9020871a822147262406a242402865cd62092ffe3eeb61085d1800c822e7411968490de4c2a8307d2f8a6d6b009e39, 0x9a570899f01136a0460001f0846ce08700008c26daca6d742cd99e3303e00c510bdabfd9735843257044f1f75b048832c7b2a0c8c4048000004119d14068e0f986d1e4810190c00900a02eb2e6acd606721917c9e60513a, 0x7852b45d000126d300fb2d32e453b43e2b02638860dcb581209a3c295a1200000165ad3049be21b805c0ff68b02430ab4d1254d00285aca6c638cb914b0a5b86884532753d64048544a9443a1962644c4630424026c24000, 0xbcc3c9813e85b128c0b88827686e600c20000042427c65a07d84262126d30cb9143536b00b9340a02e8605815965690421bc6d798792d89473009d8c00009f19681f610a25a61974087986050b1800017c018c6c3000010c, 0x7e432590b52d6edc5a71d1ce81b72dad258e6d5a8ec49c0bde4f38e2fd8683680000204cd4f3465a65c6497522101ea8237421b22f3a895f142c64800ed6cb4cbe1bbca9a9012f8b98b9e85a891920000095a41090b1bd38, 0x9d9dad96997bcb86d012f84d6b9e98d9e9b23d000023642d339a0e70000a3b5b2d32f6fecb2893c6c2285b0e5f17946480004600426814263cd3360d6219daccb9145fecb9ab35819c864d2b1317dc7fa2bad8252708313a, 0xda13e51957000cb4cb8d6219dac36b4c1e848516e366100628586d000cb4cba025f0b9e85921000cb544ad31e80000090c1accb4cbe6ce6804cd486d050325830e71e85d48850680f54144a37d901b40002319239d834f0, 0x5968484c424da611403e9f1840c018553d6c177b0aa24cb8f2408fa17b4a3b0271027d3602f8dc2828e08a4eda0211432c4c4630424026c600002206a5815e7388001968484c424da611403e9f1840c018553cbbd38, 0x8b6b29b0f25ecb9da6197228a254750d418060600c2c6e30800023b588107916c1840a0d450618400026dac2692b69b0be06ad8a1e6ce3f8de46100022e4810cb1360826c6000012607d968484f8988abbe8180712d6048, 0x8a4a8bbad84d2639a00bab0a55cb7050000136d6536b0b740439985fecb9ac219626572f6f1f75ab05821dc2ae000c71341742e80001f4083c824173126d31968c22adc6e68a081840000084865a07cb98937d07100b9bd, 0x1c6d0454f4d2308c70bab0b740439ef10e0000082309a05e9b71b41153d34d85ba021ccf198bce22698f19b468014b887001732f2895184000008482e624da601f65a65c8a0f24083093e71b224a09045ac02f53ec0850, 0x6faa144cc8410e001a632d35200c01800090be07789303ecb4cba894c4c228586d5ec1400009369807d969970905cc2806d10ea253e3085ed42c0c5e62ee9a685048000d30cb914e368200c54f5b021ed61a96af61508087, 0x1de24da601f65a65c8a2e70dabda85ad354400ed6017174d02e819855b2b43f43118587c610000fd42ee82ad2ee64e8520809eb6c0d9bdb0a3e10732e6acd605f23c3e24ea6462d10f0c1ceaec18400011b56e8acb93caff, 0xfd8b443c31896e74d70030003096409369807d969140d855ed61a905c55c000010903bc0f9e61ac24c8a0c25901b1214d157ccb5658954141417c34c32e2eae802eb0b4d80b8f8680bf54cacc276230ab800002140242f8, 0x31c5d573acb5912f828000126d300fb2d0a055c0198e2a9732c0a76006000008c22e6140242f8126d300fb2d32e45285ad354400c8651eb5805cad1d3174d017eaccb0b7407c19855a839973566b02f91e4ad3e29e49d4c8, 0x2ae00000b4c65a24c0f8034096053b2082b4b2c280f2090be0779972292f8365cc1e89886101708aa380f157a1b300de93b9463d000088598b6f0dcbe21855c001a9604442d05503de3080001f006810790481de24d96914, 0xb02b2d042761e89b1640ac5b04a17b0c208b7329b5ac51d434d01bd2ae5b09a4ad2dcbfd97358432c4c5f035e3eeb60936289fb381e0856f226f263971580001430eb505b800023b5987ccc5a22ae0a097da82ae000c6ad1, 0xbd74419735819c866108f998057044c1282afecf919eb300c8c41a80001356399e0001344488900008ccf16e0000040b8170009d95f4d1268000cb9143522ead60f400008c2685003e00d020f2090be077893698cb4cb914, 0x433084d28671f2404ae3041fc2260a9697f70bce219e3e3b542494c59f1a0170001efdd4f8800047310e20006565a4b480043a19c338007ac19c3380009e1b0b9a62a3c568c9dd0b0a7be9b5ac02e660b70f808ad016613b, 0x94655c9dad8980404002041e4d30d4b022215430f9ef0ce19c00269b4082027cd10ce0000f8ac1e824c240ef0063c9021340a0be1a632d32e450b9a62591740d424205d6169b5ac02e660b70f808ad01660ff2777b4f68ce, 0x2023e0338001f153f0fa763317407c000b594d8bbad84d3740cc550bda3e182089433085898f93b97cdfd94c1f000026ac12980014481f09000c940ac0a0810792f81ded3196997228115a001e110a3895d0db586f4e98ba, 0x3e2b07a0930903bc018f24084d0282f8698cb48a04f05c4a17b0671847b121536b5805ea7d8508ad004413b5b03e14708c9d93c10898005c0005605003e00c790485f03bc49b4c65a65c8a1285ec19ed6017174115a0088, 0x6040baf38502502201700008ac09020f2bcf7b477b40230680242f6d9bb202800069ad412f848000c09020f22209c0940d4b380b8000010280500000102604c0001f126120778031e48102802e9a2569214a30ce5cc01800, 0x17d6fe884120ce620460f40004a4aa8c2000b313117323e9685d00008a810791972292f83612b680460d009369ad412f8ac001606e61eb0a0cb9ac0beb7f44209067310230498000039d046000046c9c338000469fc28000, 0x25608af68e15329c07a5d03d69a8281ed65cd59ac0ce4322f8d295c2b744154412939056da9693885ca7b14b1f3c7c3fba7e871b0560001ab3dc7c800028115020f26806807a50d5323e0007349a328c615cc3d614197358, 0xa0d585f15c4bf6ffa2db538837c4206790e2b0000141c204f9a2701e9732910c21e8000f5aa62b88c47a0f400008d620f400000c0a2cc590988b981f08a04d812041e46a79a32d32e450561ec4183fc5d0ef9a328c610f8, 0x1272f9260f81ffd32e80e0126000f5a6a1e97ac7c00043ab0c7a00012a5d44989300007c0181408a04d812041e46a79a32d32e450b9a62590b305618e2ea70ce320a97c831260ffa1a2e870a991df3447a556091730f5aa6, 0x135b894b00037441082001616e81eb0a07b5ac0ce4330845f0f41f04fa0a93ac7b30e7142258c404e212b065620a703188c4040004d58a4ac0004d4484040004d5a03e000045604810791a932e452f6b4023068024581, 0x2200a93811f97c3bd2610169a208615222ab3b27f5203d77ed8f53e2ca245aa8578267dcbcc7b87214aa38313e255cadba605c00026bfe2b60007bf022ae0039a66c6b03390cc2117c3e20a93a6a538a116b733c52c19155, 0x3ecb4b40ba31d4e0808000473645d000046c8456000590988b982e03ecb48a2024583443609300000c099a902807d96b0205c78d012302242e81700003e00c09b024083c8d4814e699b1969972280b8b9a62590b3056093, 0x842d605f13a8444ac44df12b8000018134c45cf9f0145986a4cb91459007d9682e1a21b07fa96b383f7a602a1ac2579a0ac10430a91050b2a405973566b02f8aaa795504ea1911282e1a4890001ab2c48900005c00c0a734, 0x12600c0a2cc590988b982e0266a79a66c03ecb4cb914e7c3444a8d60d8a59060ffb383f7a602a224372e81eb6acd60672198422f989a6a55102a0a93a844570b92cf300a847c8f427d8e06e00009abacc00000df498b9000, 0x464bc978000e30143480012a988b99ed65cd59ac0ce4330845f3132b89e5a349c815056da93a2e5c7e0bc22062b3d88c393000fc34aa12bac487c91270494a56cf9e062d41f8001efc04890001ab3e87c8002c20fc1f800, 0x443717c2622e60b80181403ecb6df98e2de9141f8000060506e2fd5f03bc49acc5905cc17013353cd33601f65a65c8a0951ac79836296532829260ffa1a680e3022aac3f41503f0505a034b1eb501f897c392bb51c11000, 0xfd3225f42d86221c429ae9f29004280065cd62090be35265c738671186207fd10a161402fdd01fe000c71c6b994d535069bd23fc0004dda21a400022126988b9803e6807d9682807ec1873d1031c552e65813d60fc00028, 0xcd807d9691407ecb9ab35819c866108be34ac4fa2c9c82a4e9f9422308fa47f8856a5adca588c06449ccf1419c40fc0008531d6fee605010a0005f5b5e3ecb9ac49c824d193c9ed35265c8a50b1d217ee80505476fd9e10c, 0x54744314b3c06a072df9403100700032e4f22f8863409910b618ded10e0c0d72101fae580e01c00086589b56e8afc8671a517dcd3360c26a547b5b8502974404603236a214000220060506e2fd5f03bd642622e60b809f34, 0x218d0151cadbda1f87e92f7c065aa395dd1c3fc0e00009a3fc7f800a6e6c47f80009b5044980000604ccb82e0443717c01f07e5d68585f2200517e8ef126b31642622e66a79a32d228cb9ab35817d0489d085ba0141352a8, 0x32e0a064b06a0d44ef2ae74040fc0017522022203d5046e7bd0859c5fb7b5a0118341b20240220000b8018133520539a66c03ecb4cb9142e6989642cc1b83bd7c2fd0440fcba910a16072764f0050916885f360c24edfd1e, 0x3e2e4ae00e71ff11e4011e09000026a291fe0002689a1ce0006e5d01b8002784ec3d69aea78dc0009c0f7d501920008a19765a07c01f34026050d482e0380881406d2176fc1fa371ce17c24048001616e81eb090003b5b2d, 0x381b4018133520539a32d32e4501104831c5501fa0a07e0029053e9d93c2b80289fc0b80f81c0da00c099a9e699b19699722901c240c91b82b1a68821852b43f44e3d69aefde042cb7f048b55368fe8fb97932b18ab5b49, 0x9d807001813353cd33601f65a4501fa960917406e26b45987c3611b07e0000f8030280b99683f2d0d000e06d12a79905028e6865c560c2090bd877d952023413884800000c617341580fc1432d2a280aca9010900001701f, 0xa164846113e1e97b8a60c20013aefc8f41e800080a339bc4f80004dc724040002e03e07036803026cb4cb82807ea253e1e3610bda85d13242c18240c2a957b86e03f00008c9e8dc000440d4b15bce3080004d320120004f0, 0x2750890cb130db9b1ab8d1b348418a95131cd02a850b1923a48d95c4148e8a012a9809cef02ddbf21a6d1dee282500000230ba5040032527d68ca000007f085ac0be2750881701f0381b401813cd8cb4cba894f878d842f6, 0x6267b41701f0381b4018133520539a66c65a65c8a02228080877af81924865d26c46ec42a81c41204accf4ebbaa0c8aa8f80a786c14c3529c088000231202400011432ecb40f803e6804c0a1a905c0706102207f085ac0be, 0x6800786492a1e97b88086911338afcde0236b7660803001794c74216b02f89d42219c8660ab2e8247c11999ea63654191881e800210b5817c4ea1113e1e97b8a60c900080877af61200006103f842d605f13a8443390cc15, 0x289c40e0006b02f89d41768cd584adee2021a6714b7bf25e900ad85dfcd14f01c95a070001615b20700011432ecb40f803cd804c0a1a905c0703683f6b0866108be6264ea110c2044254f329653282848357bca8418a8fd, 0x31165c7d0180d97e56c02200000e5d15145807d6c17728f2f8c713894607c004ebbf213c0f800842d605f13a8443390cc1565d0484a8d63cc351050900063255e10a3ca6380e1f02988cccf5f9b2a0c87a98817b4b9041b7, 0x5c578bd06c04400210b5817c4ea110ce433054cf0323e00733632e8242546b1e61a824001abc214796ca98e3114c5060180d97e56c02e001085ac0be2750886721982a678191f00399b1974121ac254f320a12000d16047, 0x3fa13e5e81c00008880c216b02f89d42219c8660a99e064073361ed3cc3584a803578428f298e05c1b26397a29d26c1100031d085ac0be2750886721982a678191c43da57916242937598a720086c1f8170001ac0897b2bc, 0x2f40fd6c022bf254504566044000240289d99b39a0142989c6fcd021740fc004f09d8352f70dcaae5451655b0459b39a0babf220d35d0805c001f12d897b7e427822000358481e612a0733601f57808af71019c52dd6c5f9, 0x5781b116242acc5dd3495e00651cc702e0908329890a1a8828278ba95630864817532a040d8c9000a599da4ca45540150c9000638141e612a9c5443055355168bdc60da4e4f88c20014dcdf06d000134168690000b86a20a, 0x63d2ada833b4982e45655087771895874d06500aa8ec2b904d5cb8f6d97040f8000039a4ae00009adf8aa80060a3d04612127cecb506b2d43acdcd94000008db793e00000735921000004e88f40002546b1e61200701101f]
private def sub_c_0_8 : List Nat := [0x1ac7986a20a1200727602805c1200fe6ce680fca61b7bf34085d01c0007984a8031ac2400e02228e63a7602e0d21229053e0513fa780d441407d5e10a0d8830af22c484bc698c9bacc530bb8c9e374e38e271184a2182817, 0x22e480f6b2e6acd610cc2117cc4d825de4f2d1a0949cb6a4eb8fc170450b42d87f28b3b51a8220007c43c8a491f0f54f064d4c088000951ac7986a0032bc5e865cbe31caf00f81339e4e25181f000a58ebb02a1207c00095, 0x1a8241f101f52cc0b9f50923e70cce5e721408a51abe09f4200f8002ee646aa0220002546b1e61a8241f101c03e82801d36b5805d4c8455028307d0180d8b625ed6657dc709da302adc6aa93310456cafe99803e000c7095, 0xbc25040e0000fca7a18ea60c82e4000d612a7990502e02605d4c8455028300c06c5b159afea763316c81f800676d5c170000382546b1e61a82400f813028a598150923e672f382e03e0014c845663688170000382546b1e6, 0x53ad260595fb882240033a53d030448000020381f8000020400f80012a00c6b1e61208286a01c03e628a89b74f4bd90f2bc07ec0a9b5ac02605d4c8455020608bf1b65cd59ac0be60822490191e389e49d4171732ac56595, 0x134901200008a5151702400001189922e00011b7d19200000e5418400026801d4faa1ab13653d94b2a37e3a22e400001047a9c44b5617ca7a64654ca6df44480004613400ea7d513b29053e113950e8b7d6fd94f294c8, 0xb6a4e8b4bf218587b8fc173083d0649178c2fa60d9552404ad1094039ae98b0ced1de5a2f28592c20038ff434f2af2574311451a23492d2d00005f5b5e3fd0cf68ce34a5a5972793782a634161000007291400000072992b, 0x82b6d49d169092fc86161ee3f05cc20f419245e30be98365549012b442500e6ba62d0578bd6279f2f006346f2d00010ea062de0000e089d4faa04a98a2a26dd3d1323dacb9ab35819c8645f1a56262e53cf4553cd1a4e415, 0x5b154a5ef1c2d00007790a4f85840e6a70227b5973566b0a7a090c21e85bc9031f20340aca9882e400011a852de0008509503822477de5579a9f540032164c8b79ed65cd59ac0ce4330845f1a5626164b83fb4f3d154f49c, 0xd4f2e86b9b10005a0b081c1120ff53ea812a00cf1a02458f88b91323dacb9ab35853cd1a4e0c23303d11a9559da501d31a80003567719800154d6c4ebaa5c70b90002c20704483f12aaf13e10a1df795f11684585c8db4be, 0x488a0fe00009aca8ee0001efc00df00003807d080fd62a58444ea7d502540196835042e5e132236cb9ab35819c8645f1a56266c6f5279e8b272da8c2330165f971f1e8324aa92b280735d342d9da2a4db0006ac8394f1e9, 0x3e6a257c3d53fbb56825aa1305e8cbc55bea2a1e0641cb6e7f34a8e5fa566829fe0014829f1da9d93c1319e34f87f7b01543cc7fb5ca8936f44cfe8009e0a2c7e5133fc00278353d72a2c7e5063fa000102199fc469fd61d, 0x9a004b1dfcc8c0a09ea293f880cf9a893fb4c17c6d5a085e8cba005119a7343c527a001472fd2b34150000009a08c00cfea414f847bfa2c77f20997d32a5e7a1e42c8d3b2782630515c2ac93d5568a4121fcbe080f3a187, 0x5c72606b122bb2878000010514829f4f09d82935c816cc227d45b5f51cbf624505d5a77cac8a40014dcb01df00000414520a7d3c144af8dab410bd197400a2182e69520291b55a889277cbfd55148000145193fa81800023, 0x43c000c710f2481fa238953cd2e8920009fcfe8b1e040514829f4f09d9aa353aa0692e9acfe1c0ae82d058000033f9fd16332b04f2327cc840a29053e9e13b007eb9cc280c4fa8b6beefc76448d5a77d0f18e21f26101800, 0xc853c131828406a257c22a249aa15034974d44f0e14a1480017c2899fcfe8b1a7c0504928321eec0488aa3242480027f520a7c23dfd1638260a0af17a32e82c922e343c4897b59f88e161150009fd04c14641c383b35d8d8, 0xc6c490004fea414f847c13050878912f6491aecba85888e43c00001c093b27826305063887c985ec3b2239d10fc01a4780600013400e46a414f8479959fcfe8b19fe3213b016979e8704cbe93d8d0292a38a80f78133327c, 0x27b1a03d8a840c2929820351201b5434974d8712c0060013fa9053e11efe8b1f43ccd04e764f04c60a00324821e254bad064183ea23997b8449091641bb23b030c3700c00011cfea414f847c139303b3208584cdcd253cd9, 0x7e25444ea736c2e4991b0a414f8144ec03e8407e96102200ea74bc0549c08dca628eaf98185ca445778f95f38a6f8ee33900c2900000109b9193e6429d93c131828a414fa7f74311f04dfd17932b998be963bf87f8c802d, 0x44a6c2a750845813ea9cbf5b04900001c113aa04a9b61733b2780a42143bef285c2bf9c3020f354043ca015514800000e5121e0000e6a736c2e49901f1fa5844483f12a00c521e34048b1f15535b046ea94efe382900001c, 0xce181079aa021e500aa85c0004900e089d4faa04a9a82164c8f6b2e6b03385f1a53629e64e5b52d2308cc71f1e845fa1955240501d34ed7262a63413d000290b081c1120fc0f8950069f0850ef2d047f9f357bcaf888b16d, 0xb806c99147404be17e9b01969b16c11ba9c07940d666629cd04033bd26708b71c94c06c001241480704483f03fa9c088950062e4990cb0b9794a3b314d8b608ddfd09e0600dcef50245939ded0360005ccf09d9aa02e15f, 0x9e000c0dac8038988b98950220fc44a0d36154d1624206642877d81e38d3e5ea164d34201980007e0453117326934427f1ca11604d33310660004a8d60b9a9c448b928e4c80e00012a00c0e011d4e07c1f8892c24909e8b9, 0x9f6805200031c0a2760f360c4e6231f1062490000238483cc00003036b200e0953cc8293117319651ea9a0c4581700ba966042900a13436090a914d133813f8e5a0172001311732143be84d9c3382900029908aa042e000, 0x1740036cf0cb0a7aae8134000050c71e6038254664a32ee56a5e8cc00005d9da96028c14c701c12a79905028270afb8e4beba0578665c64e8a6802b1e88d23e2409d19800011e592640000b8142e62916f17732256a5eabe, 0xb8d854a08ba00000c0dac8038988b98950500ccf320a1724905d299681718198000365cd31033172490c70035900704a9e64140a18281402ea599d8a4604c55085972643315e10a1df2f916134323c729c0ba956a6aa2dc6, 0x82ed19ab0ba60a05d4b33b148c098a8ccb2e4049a08b4e8adc719210728045d00060acb9ac41217d71845b66da8a0cd0c4911600026bf926800019b5600606d6401c2e6254a096fbe248480a729c52615e0cc000a65a02cc, 0xab48477a023ab9ef226494329b5ab7457e508608c613da838fcb70e699db40e88c4cbf9bc2971ebc715f002d22745bcb72b73a1c7f07a625740ce19fd9c38c00001cd4330000b931c00c0dac8038254f320a066d605f13a, 0x31c799ac0be27505da332e9396d78fc6119c6950cc15626d5ba2bf230906d10c218447b53117312ac140b8cc52ccede20a4242c08b792088cb50188301c7454520001c7877200025fc38c0002065c9e57ff1f7ccd62092cd, 0x3a22e45c800040bff8fbe66b0cba092cd8c3271b93705ddcd3012472ee2e40003365cd62090be00606d6401c2e6254f30b94146385d0f30ce230c40a4680b307ab1b4181729890193126d5e0a4000254af1976363d40008c, 0x53c30b138f41925bc8b9202aa4aca01cd74c0c0c40cf5793e5293c0afa06c004216b02f89d42282f6d78fb2e4f2988b989588c0c4180e32ae56f368a92022e45d0300008745d0ba0003550e0ba0000045c8b90018772267b, 0x22b31642622e7a9f5401b00633c850ef1a21640e0302aa6d44601c000004f98300002f9ab01b0065bc43c909900700000312a06d6401c0667b5973566b03390c8be34ac4d3cf4568d04a4e13a2d2fc8526a8023a9c44acc, 0x39a5be8801c000cb9ac49c6ac045662c8006070199412df854180c2230680aa88966443e74ba003800026ad211200008acc590988b983f03e06c01d1031d709539ec54417cd3216d976c98a83300086589b56e8afc8671a5, 0xc4b761348ba000135b98e30014829f0a49e0c1b544ec0503cd2c4fe07e5545c94b280fe8caba648d892eba6917400026b2917200026b2314800131173036cb9ab35819c8645f1a5627d16093f203819c4612b2aa620a0030, 0x88e0cc000010480900018304c0980070cdb3c3c130260000fc0881b0065cd312c8598070140ba0664c0240cf0684a95f81c0014829f4ec9e15c01403fd4faa079b062489622303137c55f821aa1482e81910f3b838dd3563, 0xe3975c29000a414f81403f03faa00d8030900d06e0ba32ad1ee126c54417ef1af8030c56d901f000135558ba0003d06110fa414f8144fe9e13b00e6a7023aa00d80351278ce2dc231cd1c3a33a7f46560602604952824069, 0x2206c0fd1031d6fc290dca04b7c7a80000208c7b84d3c21e122919a414fa7f4f0d500275380e7e251085040a20563a188f826feb33163c08a1f291f374cd24e8a85d5547dea8b38961ec3c852e0541f8221335534540371, 0x3e000140110363d6df98a0a4372812df0a40029053e0500475401b31c1d2884473144c96fd951ea0001f8480682e81997006800011a280660029053e0500475401b00643c1981f1ea62a4818e0e911c992dfb2a07c00028, 0x6627287a8c60c231644e5eb1f684350f7d740980018349e3dc001d00d41a8005373903d40018347a148000234280d000520a7c0a27601c023aa00d80303e554180340a4a24e2a8eb85718be18e0e868223c790d24c9005e1, 0x89072c63e5fb1c94c130003068f835000022a38f1a899e007d836a89d80a079a58a414fa7f01cd4e06c018322800c05cba61920d209bfa3ee6575540c2c7d0d2302674bd14ca5fc692862ec86ee5cf38290cba9d44e8bc48, 0xa0973c2b8dc1dc42a1b06e0dc0002686e0dc00038ccc0dc0027801f60daa2760281e69629053eae13fb5381103600d44a8e04c554ee0f411843cafd632c7055fe0c20cee9b973fac16991d2bcf68ef456b06abb632e89d17, 0xa414fa7f6a7006554ee0f421e57cb18c2e5cfe9e7b470d41b9361ecaa61b80002603e3cd83028a414f8aa90fd513f8ee1637f4d1e784ec4b1a9c7a0c22bfcb9e786a4f5118018cbac75c20ae0b7a2e980dddb89018c5059f, 0x3600e764f09fd4801453e03e3cd8325804c1b8191400602e5d3034826fe8fb995d55030b1f4348c652fe349431cb9e70524f432e230fe8917643089e4161ec3c9572b607c0026c3d954c7f0009e007d836a89d80a079a58, 0x4f207353ea80361b8a096f060308aa8891682308786774d834854e05ee1e9c9a358ea464005c2a2619c4612b2aa734a006e000cb9ac4126ac098190303105bee105200086589b56e8afc8671a52aa6d44602600007353ea8, 0x7268d6c11440003d05f5b5e3fd0cf68ce34a5a597358939049a318a2153817b87a7268d63a93d0000057fa1920dc7d9735875baa3292d7260000018cb4f407c5f5b5e3fd0d0cb136add15f91ed19c694b4b2e6b127209346, 0x842d605f13a8447b4671a52d28660ab2e93807008ea82320d8982d72aa224cf0f411843c6106727b840a24e05783bc9576bbc25ac9a42a294cca4f28d2bd356c6811000cb9ac49c2fd3a4e394a0007b4671a52d2d61a3219, 0x2604d9d3120d553e5d2e2756431a3783f00007c5f5b5e3e86589b56e8afc9ac34619c694f681c07faa00d8030a40448c9551ce5001813674c5bf5506e39a6de884474f878c2ca660220007a10f1849008c80000606c0f852, 0xc3139d590c68fa0fc0001f842d605f13a8447b4671a52d28660541568cd5b540030229b06f1ec07e3d04603221e4643399e74d862c6ab20220005f5b5e3fd0cf68ce34a5a49d219814cb9ac49c4f2d5b53ea82aa39ca0030, 0xe3e4e9973589389e70c4e718c1b80044f0a4578290006b02f89d41768ccba4e5b5e3f184671a543305589b56e8afc8c241b443d0cf69698fb1f9ec8520002fadaf1fe867b4671a52d24e90cc0a65cd624e2796ac9b06f1ec, 0x19c866108be34ac4d3cf4568d2720adb52745a5f971f845d0c0898e0fd32095887d5419c180c274c5544499e36a9009ee1007e148632bc9c0e4d1a8a98ea0440035817c4ea0bb2e4f21b8bd376936190b5d0b18c0005f5b5, 0x2a3787084390aa0c0000ce34a2310cb136add15f903236b085ac0be27508a0a99e11219c7a41765c9e4c710c8552609a18a2e6546f0e108721540f8005783787d01103600ecfac90380000d803d51a9c0e01f3dacb9ab358, 0x82ecb93c98e2ebad30a05b0600015e0fa842d605f13a8443390cc150646784488c0ce0440d81fd683c8181759bd4c80f80019c69446219626d5ba2bf20646d610b5817c4ea1141533c224338f482ecb93cc2a9304d0c5173, 0x36f2613e0efa0e0c0000ce34a2310cb136add15f903236a2240881b0388100f83007e07c000ce34a2310cb136add15f903236a2247a35817c4ea0bb2e4f23c82db1707e0007d4216b02f89d42219c8660a83233c230338f4, 0x73410f00006c1908919c69446219626d5ba2bf236a07c1876b842d605f13a845054cf0671e905edaf1f65d2713caf71844d2148a90ab38283a621840000df6b02200f686305f03080049b9306dc2900002206c86029, 0x82f6d78fb2e4f20440d803232638aa1754f432f0a3760b62dbb59e85ee4640001f19c69446219626d5ba2bf20646d610b5817c4ea1141533c22433b2e9380440d83f061dac290c23145ccdbe0d9c1b101b28821e7c5c6119, 0x82a678448671e85e9360c689e3180011919c69446219626d5ba2bf20646d610b5817c4ea1141533c2243381103600cc71542ea9a16413dc1a4ac0001f19c69446219626d5ba2bf20646d610b5817c4ea1141533c224338f4, 0x3e338d288c432c4dab7457e40c8dac216b02f89d42282a678448671e96d78ff433da5a59749c68c0440d80325631b0c4e70dc949e047d408308c51b76611589a12b000338d288c432c4dab7457e40c8dac216b02f89d422, 0x6b02f89d42219c8660a83233c224460671e80440d80318c1b8981b71843c90219d0dc000018f417c23033832113085ac13a8443390cc1533c07c0d91918c1b8d2b136add15f91b50220a64dc562d64d0612603144c000119, 0x590504b7e0d3c4428a74de2d67492237685619037000842d605f13a84486589b56e8afc86741565d270d281103600c7a08c06419c4499e36a07c9586e31c550ba9ccc2232e71e41c98b21bb16b70bdae7081f0004640fc21, 0x65cd620906e3110ad3d0fe2ab187a193a82e7b4671a52d32713ca196270840df6b488794a3c295f0188322c80f5769bb5fa240e985ac6c184000c70112a800cba8cb1fc2fadaf1f03e39dac13a82ecb93cb563da06d345c2, 0x8c2338d2a1982ac4dab7457e46120dc2127508a0ba793da06d6403c2177691605998e481bb0a22326b977c803e04640030bc9ef072765d42472490b3225446400279852bdc510a2000638089540065d4658beb6bc7c0f8e7, 0x8c2338d2a1982ac4dab7457e46120dc2127508a0ba793da06e158c21e43508cae39c48b0f810b88c0c4f885986d2109030b35c308000112ea550610f21a8638018cb17d6d78f81f1cecb9ac4120dc622158674f43f8aac9c, 0x6add15f9184836fa61093a84505d3caf715229c95c48283379778316167c4ab95bc86e99ca64215200214a7935c28985e5fc9e8488c92b000080a1919000cb9ac41203e1b8c40be0ce638089540065d465a7ab6bc7c73c9c, 0xcb9ac412b85410c40a9000638089540065d465a7a1fc2fadaf1f03e39caab2e6b10490cb13842d58f681b0dc19cc40c2578072148f21525bc9044886c164f8dda13e1b80042965cd624e0beb6bc7e308ce34a8660ab13, 0x3e638089752a83f86586e2023e85496f283ad0792bc2aacb9ac49c17d6d78fc6119c6950cc15627d15f9184836fa49d4174d18cf0a2c825646585e6ce6993ca593ed6e4c0002d82713ac9580065cd62091ed310538f10c2, 0x202638089540065d4658fe03e555973589382fadaf1f8c2338d2a1982ac4dab7457e46120dbe927505c0d8fad682a4a096f1844c03393dca1910f39cdc9f90dc48a9000c2f27919c9d975091c92434d42293d000d580181b, 0x4f206c6113038c4f5062f85c6b22f70f20b6c2c228d48792101d8641c597dcea5f25450009b023874251896e184000b93e2280000c759f27a4f40004538d4d49e80060a33090bc4260003286443ce73727e437123080006e, 0x1840019735882407cc406e202638089540065d465a7a1fcd58f68c22de482820965f14084b00065cd620901f3102f8338a90dc404c70112a800cba8cb4f43fadaf1f1ce5564e46119c6950cc15626d5ba2bf230906c9d417, 0xce6204b1f0a0811e2420c5f018971d02cdb7681da7c1a8fa09b64252a4f4981c651d1e44b0002ab9085f5b5e3e39e30f433da338d296965cd624e2792411b05adfab9ce4b511be2ae2d38267b3543087c62627a00011b70, 0x1fc9e837101152259345c2590504b7e0dbc5d70f161421416c940d42163fd161408799b00a03c1f066c22a309d7646f22dd0dc0003710131c044aa0032ea32d3d0fe17d6d78f81f1ce55467219814cb9ac412627085ab01b, 0x8249e66f10b45954ca066ce68214a58f80a1ade75dcc27cb6aed05989f12c3d1ae9dac2dd364fc8790b2738715200008803591846a98674184c022accbe62580001f842d605f13a84505d972796ac7b40881b006638aa175, 0xa581bc0014102206c375071e42f8018962162a51610aaa64f79a0850a1730428007c46c16c51e97aaf89e80000632ca08110361ba838f241407caab2e6b12705f5b5e3f184671a543305589b56e8afc8c241b8424ea11417, 0x7c4b625e93857c13e8f0a9a6d6b00b96e680114e9db21818ca9a988152001f133be7c46c110a9000b20bd0111e5085ac0be2750890cb130079b009814676c088db4008a0baf690a4e65fa6f5a11f041e7586f5ba1bc0006f, 0x6214548c00260519db026801148fded4e7685060fa97c214000851525040881b0dd41c790be006f88c9cbd270af827f1c97dc690622cbc6fa033930680115665ec180000a08110361ba838f241407d9735882400cbd06f, 0x41184d3e798f280a96804332fa1265c9e504aff43241b8fb5875ac4e108ceaf87c90adc6b421747d61898eb8b1cddebc98d5720c0000d00c72ffe3e339ac32e824471072073cc8e874d7c1520000881b0dd41c7920a, 0xa16a854f29c8d8cf05903b8a2500000235ffc7c6735865d0488e21920ceb5071ed4bac4c8fd0bb8426d0385daf352d6b93d0003390cc0a41c7b52eb565427a6bc91f0001357ff1f19cd61974122389e42db0986d8cb1c907, 0x412d586020c2bc41e85a9cb8c1770c71327a3000004d3da53997358824621bf2125ffc7c6711c432419d6a0e2f49b17113d218d00a02073cd42c9e80009a7b4a732e6b1048c42ffe3e269bf0ce4330293ca0e4bbc85ab107, 0xc307889e8c000000426e5f4e47b4a732e6b1048c437eca084b319f34f282467219814bfc8310c6802a46026f1bc7b30c4be3e0220ee8a9000134008236fc7cf31e5065cd62091883da53b2fa72152d008618e5ffc7c4d279, 0x9b9408fe631d397d0932e4f28257fa1920dc7dac3ad62633ae159f0ba3eb0c4ca2f4b8b1c89bc637896b85d000004268236fd94197358824620f694e15247f2fa72cc67cd7ff1f1349e504d783d883012dc22d641c2e9a0, 0x10b440c414e0bb65c3220c1f467637cbe0b2b88bd09b10a0000084dcbe9c8f694e65cd62091886fd941096633e6bff8f8ce2389e504a19814419070a923e301039544743a4519180ba9bc6f6189947c31cd960ba00000823, 0xb6bc7c0f8e72ab085ac13a8447b4671a52d28660ab2e824c4c0d80331053a1b0593e226d7157d458360850daaea28c000110361ba838f24142fadaf1f03e39caaf43842d609d42282e7b4671a52d28660ab2e8249e589803, 0x3600cc414e4d10d82c87f3e22a661933458302638a3000134600c0000cac600c00019073b9ac6e328f361381800000f9553da338d2969432af0850da97d5d5160a90000447906e2f428e4c49b57828c0017a0223c8370be, 0x4142146496f241440c40a3b844056a59521523c3cb35902214000110361ba838f217d6d78f81f1ced609d41765c9e4429011470a98b85b10a000088f241428c370beb6bc7c0f8e72aad609d41719c8660532e824d19ab1ed, 0x59028e884982825bc80896bc619c9834008ab32f60960000447920a03ecb9ac41200662051901b2f78ca08a30001b85f5b5e3e07c73b5827505da332e939184671a543305589b56e8afc8c241b443048f681103600e838f2, 0x8247b40d98829c9f8458000dc2fadaf1f03e39d973588247b40881b006215010ef5f025874a4421882a5d2c897c28cc414e19f56d662743e022c428000dc06c0e510202506f88a30002157c0ef0dc2f9ab01103600c79128, 0x3ecb9ac4123da06c7488b31053aa54c73e0406ca88b0001b80dd1306050480dee116000370beb6bc7c0f8e76accb80881b00621544a7c4c478c6a3e8ec043065a443a4be045d2ea26404b7b761450ac428000dc07d97358, 0x8b4d5064be0deb600c566bcc9d8ad223e396ce7b1bc0ff90a27c4e74ebb03780017d6d78f8e72aa7b4671a52d2cb9ac412432620a754aaea7c06d5953e24042cc3612c000088854f44310518a2a25cfb00ef4f8af0db86e, 0x7826c51800c85939c38960010e629951116000cec561f45eaf98850001b80f95517d6d78fc613dad59ac3463f2cba4e41219c6940881b10a628b995136e9ebb010c5789f077a0a11625a89c9b2825bc80d57bc219c981bd, 0xcbf9b0f76a06808485491275f555c3e7cd128c067b9d75297c458004364ee688cf00013400823ca198e10a19626d5ba2c1165c9e504aff20dc7dac3ad2f465deca126fcb1f3a61864e2a4004216b02f89d422432c4cbd26c, 0x1ce1b8088f2408cb9ac41231022c33b5603711cb793008a1bc44141854404aa93a82ed1a4e46119c6950cc15627d15f918483688610c224f27b4019ae6171b727e431fe259d3ad73e228c5409fbe79dd060fa0c852cacd8c, 0xc92bb2fb0bc9f90ce0e425ae26d364c004296574d36b584ec9e913d9cc60898000465b09e80009ade49d8000221140d803be65e93601ea6aa04de8cf20e04c99800022c0b9f11b84c41c002a53a74786780017d6d78f81f, 0x27505d97279432c4c0d80336e6f69a91333b1642d8590fcc73224ad70492b3b09b158141d559bd42978898004182f83393008a2207915565cd624e5b5e3f184671a543305589b56e8afc8c241b8424ea1141768c9e4f6862, 0xced9f056050754e16cdea19f8979c65de00e001ab16fc899405f067842d609d42219c8660ab1395a26ddf382cbd9d9d10ac0a0eab2ed9bd42b892f5ec27a001ab16f17c19c9812a57804422b401e41bc375b5e3e07c73b58, 0xc84e9d6b9f11519dd1194b64553f36193010001ab16f17c19c980456803c9ac13a82f6d78fb2e8249e42d8590fc1ff280073d8abc710070007c5ab16fc899400380817c19c9832e6b12710cb138424f4af17a1c57b010b82, 0xc863fc4b2d73e228ec64c02268c2258080620200006f022d58b78be283784339301103c83701f2aacb9ac49cb6bc7e308ce34a8660ab13e8afc8c241b7d30849d42282f0493c9ed03600d5e12a22601ccec4b35cc2f2192d, 0x29c084000114081bc7906e17d6d78f81f1ce555ac13a82ed199749c8c2338d2a1982ac4dab7457e46120da2184308a092793da06c018673110aa239012825bc9808808a21445abc4f84287792a26683032062ca0c2e36e4f, 0xba8eecb941bc65e97109b10a0010c81f2aa020670030dc04479204042407199f117d6d78f8e765cd624e46134b05589b56e8afc8c241b27505e0501b2de21ecbb0b1bca255919d901a984f8850002fadaf1f1ce7b615436, 0x626d5ba2bf230906fa1c2127508a0b9ed2d29e40d80329d1b16b8854183ea1e0640c417753087616214000114081be10b5817c4ea110ce4330540f955b6bc7fa18e73da694b494e8d8b5c370f20424040431303600f19885, 0x6ac1b85f5b5e3e07c7381b10b11cb79410223c90202120202037b5827505d972790068307d2f88781930c65fca05e96403b61378656b9d60a22198de411600008a040de3c85f5b5e3e07c7395565cd624e46119c6950cc15, 0x432338850ef1b58bc108000228107906e17d6d78f81f1ce55610b582750886721982ac4c0d8030100848088588e50445e33bc65e9362e213628c22b0751002000219626d5ba2bf265cd62090bec654d4d01a1347b5051800, 0x6acb93cb5817c4ea0b85b1e41badaf1f03e39caa8ce433029ab74503600c10e3310b78cf85971bca255965095c324dbc8f11651640b911160006abcb91f2945388b001085ac0be2750886721982ac4cbd26c5c426c42800, 0x146000db95e0228103780806a165972796b02f89d4170b63c83701f2aa7b4671a52d286401b17ca1910a74c7afaaf089c8fd46e089680004044c89800584508898006ac7b46f0e298eabc90650146000040593e20450206f, 0x146000518080b21b80f9553da338d2969432c4c0881b0063795e09b1b044d1657d18000008a040de0201ab2e4f2d605f13a82e16c7906e03f6d78fc1268cd58f681b006578db8a325a5bc905c21a731c3fabc1805146c235, 0x4f2d605f13a82e16c08a041e41b80f9553da338d296943222c808a362e538604c7458360850daaea22c000a30228103780806acb93cb5817c4ea0b85b1e41badaf1f03e39dab7453da324b792018131e56cae3d8311df487, 0x8e28c6f2bca0d348dbd1028aa482380065cd620901f1166201c901daa0450206f0100d47906e036388519b7a209f0c68a3001411250a3000cb93cb5817c4ea0b8080b6045020f20dc07cf683962e4801c800010164f8b2e, 0x82486589b5603600c458673100e4808472825bc9808808b7ccbd26c5914d44da813406f470a8e19e4cf360131de3e16d3022217b67791608e0019735882407c4598807240408a040de0201aa7917c4ea0b85b1e41b9ab01b, 0x17c4ea0b85b0dd6d78f81f1ce5564e46119c6950cc15626d5ba2bf230906c0d803ca19103231955ee0b3b08b4f8428108671584c24388825414003dcc00e0026948f2a222c000080b20450206f0dc07e10b5817c4ea1132e, 0x4081bc040351e43e8712f80dc06e811b7a269282c8006ac01cb78474180450206f0100d4790fa1c4be02c9f10dc07caab2e6b10480da7c042622811b7a269282800008e83008a040de0201a8f21f43897c0593e2cb93cb58, 0x939184671a543305589b56e8afc8c241b00e324b78500b2a24c69b795c1918cc8700e000370111e48103780806a14045b5600e5bc648475f02fadaf1f03e39d97358825d142c988b2acd43cc810b2001ab0072de11d06011, 0x8247b4088031f43795e6b40340700297a66c620a73402009ccf85c60100014415c00ab900280003e7b4088f240811d060fa00e4041ccc729c01c000471f483008a040de0201ab2e4f2d605f13a82e16c7906eb6bc7c0f8e7, 0x6c370071d200c0f9554327b4671a52d35f603b136add15f935868ccb93e10a1df5d6838da3826f0db9f137c55cad804480e225703000001c3701b06014bb581c00006c370071d207caac216b02f89d42219c8660ab2e, 0x7211e83a894c52d8f85c200a8e9a057c038001ac0be27505edaf1f68ccb93c9ed0aa14ca29f137c55d2048f2b62d1d289e10fa902ebc108e000f681f29ccb9ac41231006c370071d20440198ae247c2482d5474d02be039, 0x4ed428280002628ea65039000430aac216b02f89d42219c8660ab2e8247b4c414e00b5e098a3a9940c00001b0dc01c74c0717d6d78f81f1ce55610b58275088f68ce34a5a50cc1565d04808803038620a757d98f0dc18435, 0xa01bebc0670a44c4444ca2c9278bd1b79ca7c223d1006ca24f8dda13e14000155842d605f13a8443390cc1565d271440172b84c0663c525c4417214678f3fc2937a0a40006ad000a40008603902805c6d92e46f3510415a, 0xa46f4ac97a856dd85100800007cf685024000c0881b0dc01c74808038433b583017d6d78f8e765c9e64f42c6646de14af714a1480000302207c0d86e00e3a40401c219dac1840717d6d78f8e7842d609d422432c4e1bc35, 0x2ab085ac0be2750886721982acba09356510571e2ed478e484b7d033100153e10a1df6540280003e554f6850240021443052b8485e2bc4da80200001f3da1409000302206c370071d20200e10ced60c05f5b5e3e39d97131, 0x2020140e4072ab085ac0be27508a0b9ed19c694b4b2e8249e50c98829c176bea3b060506a617a5902140d50ba94be032050bdd0c41b0300003b44505000165886b4006000197358824d58f696f24140cc459621ad000e000, 0x1556601180a60003700703602080830a065040f8050225e8dbd2e5f0bf6f8df31101480006e00e06c0410106140ca08030a14b9fb2f82f578c280000dc01c0d8082020c281941314cc02800000606c0881f0dc01c74808, 0x2e740ca0d315f17b8440534746f45f0500ce07203db5e3e39caab5827505da332e939184671a543305589b56e8afc8c241b443d0e10c223da7e4b4a79ac55698c8963839416bba874f1a0f8c6d150c72d7c595121884d859, 0x6392b58caafc9f9784d85dc9d975d10350002f833b2e6b1272daf1f8c2338d2a1982ac4dab7457e46120d93a82ec67279f170d909d46447059d9d50acd42979d76380ba0000d81f0dc01c0410100a044018e90a4068183f6]
private def sub_c_0_9 : List Nat := [0x7e433a0a9a506cb5f211c137990dd2ba495b978378da37d9d9d4e8bd1452c378000bb0e44e86f000d61a31edcf822d2005d0002f833b2e6b1272daf1f8c2338d2a1982ac4dab7457e46120dc2127508a0ba798ad1641b035, 0x4747c8180527ec5ce81941a62be2f708837a6280d0be0a019c018e903901edaf1f1ce555ac13a82ed1997279432c4e109ed06a1903165fca09643789bb18a25a02e9026061515ae0de000aac216b02f89d422432c4dab745, 0x9396d78fc6119c6950cc15626d5ba2bf230906e1093a844d18f6e5fca0965094fc77f6316be42b9c70721ba57499784530f031a2b3614b1160019735893904b1b108158c8a78f346585dc4500003607c3700701040402811, 0x7ec5ce81941a62be2f70880a68e8c50be0a019c0e5b5e3e39caab2e6b1272308ce34a8660ab136add15f9184836fa61093a84505d3c86f2184c516f6b51222c323198ad93c1b1373e226f2164e70c1bc000be0ce55597358, 0x82ac4dab7457e46120dc2127508a0be4fc86c644b65fca0b5d090850b20000d81f0dc01c0410100a044180527ec5ce81941a62be2f70880343a4f68030a61650a8ff0de14c0001b03e1b803808202014088031d21480d030, 0x314069973589396d78fc6119c6950cc15626d5ba2bf230906df4c2127508a0bc0a4f243098a2ded64df2164e3826f14a885c880d9d2c4f1140ec320184bf97f363c429797b4530f030001973589382fadaf1f8c2338d2a19, 0x82e07caa8e70dc01c748082020140e030a06504280670a4069fb5313145ccdeaf8bdc14c2c81806a0ec324adca0e940280003607caa86e006044038e90104040281c17c140338300a54c5fb173a065057c5ee0a6165361bd, 0x1c27c9474137f46547f8081e44a085d0220e3b009c9e63e4ac040001c20141401b006094e949e1d43b00400000a0a00881b006c18245c2681719399f2a9a372cbde44183e8228ea00e0000881b006cb9ac0be4f36d49d71f, 0x9e00440d80331c550badc21e6c185c83441f04dfd1f732a93606163e86918ca187c097f1b5218e5c0f95cbcebba95830d94b3e8b07910b0260016426c2f40169053e0513f80881b00601e8351331c550e35c24f545c5ca73, 0x57285f0ae046cc57e05dc4026000aa80505006c0197a4d8b200428860a57009d1360c122e1018b8c9d040ac0a9a02000520a7d3b278570686da8f8b3471f83c0c000010c15441552b8f176a3c4242b2136005a414f8144fe, 0x3026557c18230e0cdb65a3b2b032d2415c2e3c90218a214234c90eb41418cbac3c91e15c0980000a121830082ab4829f02803600c03dc251057009dc6686da80c1f1ac69899a38fb8204c0028878bb518284860d3c276274, 0x1357983000008c0f81f0001c40f81f0013ca0c4043fe48e8181f000a24f601301001414003a98372f1af8a05654c501c0006397181a000020aa805a414fa764f0ae00a00881b006c18240131bc7b144d4c1b82eaf1970, 0x162a22450a10380000d80502600c088083d80680e030050a26881b71bc62a4810c9d81a62387e95b4829f0743e20a4aacfe9e1810b2c131d96556fa8860a05cae06d0beced5cd05d300d4001559fc07c181657f46547f830, 0x2854415c5720c000005050a240981b006044041ec035440db98a1bc5569053e9d93c2b84fe0381a623c902181d03f1f195a0c01a95fac7057975b5b8970705bcf32902de8d165acab85c0aaafda9464b86905975c7b90, 0x600ed443052b8f15b56d47884841a40c329cb9e7256aaa5fc21449038000088059e00a0aa8133d800c0401a51206e881b79fd4829f01c172fe8b1e0406104c798de2b20d4766c49360ec00447a060d41a8008934142b035, 0xda87c41f38fe3e0181d8007903281f0007ac2c01d800a414f814159510688bfdc6aaa2e4181950600029b966060000098082aa0169053e0513fa784ec02206c019ec51206a881b70383cc5cbfa3ee654b1f4348d812fe218, 0xa7d3fa760110071241a8dc0761405cc1300c3b0f8c9896c360290363a432c1c83b000134290520001c429052000430c704b1c918310261930f24290009fd3c1fd1f72c601b0229400c002e15c60fa1400028860a571e283b, 0x31c550ba81ab8432ca3a7a4583ce8b8f238c42c6a28888c3d4189f10300000e013010554028289d80440d803a26578dbd104c40c01d8f30d370ae33405105700c01800004c0282803711c0e51336f440f1a624f8578aad20, 0x7430568b60b0100000e0130100169053e0513fa784ec02206c0198e2a85d40d5c219651d3d20c459b54798b91e4372244137f47dcca90b1a83b12344686c0c42b85837d9f2ec89e0100000e013010014144ec02206c01818, 0x3a404c005c2b8cd000b80037c7c47a28860a0500b90f24273cebb9e100e764790c1e44b86dca6028000040050513c00da8e51043d5c39ea2804c000059d93c2b80280365540981c030022899b7a20a394415c520ae4f8e04, 0x2b2a380b8f33b80d6b1c151b83bb0597d9312d86c0527a3518e959f5270df2086324576c0a00000a0a0db81ba2078d3127c2f457804032a414fa764f0ae0044019f1026050ac8171e64e4ee0354b10546e0ee196fa24c039, 0x21e4854838cc82e8322650716062e15c621951647813000f129053e9d93c2b84fe0ce770af96382aff3975c47f45f5323cf6d03a0edad64af64c0c000026014141b7037440f1a624f85e8af0080654829f4ec9e15c008803, 0x102b02a680700002002d20a7c0a27f4f0686da0f8bfa32a99d2301400002002d20a7c0a00d8032bc5e809b0609001ee154c51043d600ba4e8656e3368026000db95e0100c8460f400a0a27801103600e8827c02605144305, 0x75306e5e3b2abe00a00000ea24f626c0103d002828a413c27601103600c2454cc2a3705d275bc7660b82f830f68ecada48183c82298a2143ad82c8f0ca04c0000800a0a00d80302744d8304800f7094430521e052e3274, 0x9203400a0a10521a40c01c00001d449ec1bc9b0040321180169053e0513c27601103600c09d103146de4802924e6040a06988e1d0f886d0309d4fa555026000144470653b27857006b124772f482a060002893d89b002828, 0x100169053e05006c01d1048b5300a0ba6626554410f6d0070000075127b06f26c0100c8460050500440d803026a200e51048b5330a8dc174220c0f5c24f3880980000e9b0019ec026a20ac8de010014144ec02206cc51b7, 0x10044019591420636249b0600029053e050050ac9181432780c01c000a2087b68028000038de0103d002d20a7c0a27601103600c0981c3146de48014218d0024069936a2182921344ad80c40c56e04c0001300ea24f626c, 0xca094c098000100c87a005a414fa764f0ae00a27f01103600c03a6c1bc7b1448131e6c18ee5102be58e0a9b7e5cfe8bebcfa8c0701828860a43c90ab84af554bf84289201c0000505001d4481b026c1a881b71e67b06f26c, 0x11819e9053e06477079c4802671a8b8e19d93c2b84154188b012ed51e4370774c393caf00a0009d857f973cf5ad3c2b84152fb51ab1e0b7a34829f3fc4c93f8b1bfa1e80a14430521e4840a3c5570f112bddfa2e31ce5d93, 0x2ea32d3d0feb843cd830673b9120afd6382aff3975c4c165f5323cf329059e88e85ac04ce351751d1180a01a0780f40e1ce90a2cc5c5db14173f3f0790060029bc8e0380000180501001c0897531c550658fe05006ee1306, 0x22230144f09d9ae4078132fa052a32b0a271200d03c02a000118980280001056502600000e6302400000e60022000008120100000081500e0000081600a0000181b022016764f09fd48014570a7c0207a08c06401cc7154, 0x82b11f33d143b82d4691f1b7ea2c0d8000513c276005d7203c0d89553354e8ba6e036000aa8f402404446520a7d3b2785700513fb5feb901e0560ae042ca770da4133ef7090f9af18a9b9578dc034f56818140b11580d800, 0x8b30802186bc7c054001551e80480888ca414fa764f0ae00a002ebfd7205689c15560abcee546ccf451ea8c502915a2c8585e807cf957c02a000019550234829f4ec9e15c014005d7203c0da042a879a81d1303e054992b0, 0xb840f079c4802a0035cbbfd833c2766bf562abb0215fb6b7120581c0000073081b0014829f0289fd3c27600300baff5c80f2aa3d046011024ef80d98e6800554cd174dcac15786ca8d99d7540c7aa3ec478c52757100a6cb, 0xa0d44c6b1e6532352e30f38911181e06013e170f8dea2720780002800601c02808d7e03c0a98515d41a8b81e532a39398e154b44cc71543869e8d85224e0380f7cc102a000144ec0060175c80f02a06c0e51753344cc701a, 0x88f4405a8fc3e207000520a7d99c479799d93c2b85462fb0540d0285d512435d051b807a23af403c0004a9e6aa75c63534b15e2000f0009e13b001805d7fae40a81e30a9b8ac81500000c0281534003ce31bd0513b35feb9, 0x1f88881c80000601407a7c4c478d470171acbd81800000607cc51513775d8128000039880f8003069400f000007ae676015d5a0a2904f000bafc079850385640d01b2aa3d046011024ac157e67818f546281403ca6547514, 0x4c87a1550363240fd63d7fae41c83b25eeec1e83d001ae6b183905001c07c46a214482a2961574274803d07a0029b9d807a0001183b0760037eefee00df747681778de5d4b70d1fa35c3b93c87a173de867360ec00028, 0x700ad20a7d3b27857005000c03ebfd7203c571df2e0654c11875ac079b608f818f540956382b99c9d08db883d0648340665f79115503f65c7401b2640941803988d4481e9f10761505598e3864bddde90b854254c025, 0xbd40f70da692eeb6e8555f0ec5334403d0006f8520acd100f4000f3a414f8144f09d800c046b9a20628b98fc3e26f89ca58076290566880760030ddcc4d20ec0000301e06802808532a39399f254b442aa98a69ed02e6039, 0x24401800520a7c5545c80600c0007980f0340a2784ec00e0209ca58aa6fa11ba661b64ba5e4d405456a5302a0000540180fd733b35681a0500e40e00502e0ecf1a624f83ce9053e9e00235f98a1f87c4df1394b154df423a, 0xb8c3cc9c9f11f91189209f0f6242813e21b91a83f018ba0559348bd00c000520acd3a06000028007ae676015d5a0e40781a0380140b8f388f1241a8dc0769f1311e307a0a8f88061e80440c2f4024f01c18d3ac7904865db, 0x2be58f975b5b88fe9e7994816d76066c1022055570b902541a240330d24cadf018000375ae0150013b001805d72057568252b20180300003800f5ccec02bab69053e05001c0280801e0681c80612a358f32961a954da033b, 0x2aa047021b42ca018243060513f997b83c1d701310180014829f0289fd3b001805d7fae40780622a2180c1656befe80d9553b83d00901581861d57824a0d12034932b7c01800520a7c00f5c80610c454144fe9d80175f80f, 0x3513c3a0b72e2068001e2a414fa780953cca7ea581a0e8068006058c606800520a7c00f5c88622a018243069e1afc07e042cb7f048b5f32a06c5d1553c43d009015818abc0c1f134913e322a003000001d20a7dae5af81b, 0x60d4829f4ec9e15c0144fe007aff5c80f22a2180c15fac658e0abfce5d6d6e23fa4c8f3cca40b6bb0336081102aab8aa8120365400d1f170ccbf07dc14c4054001e29d93c2b84152fb51ab1e0b7a34829f4fe2c6fe847828, 0xc121830289fd3b001805d7203f8954c59556101316ed03489e01a0013b0afdb5b8902f973cf9e15c20ad20a7cff13256302a0182430605000c02ebfd723d0649502aa07c0daae70c0c2e0b31b8c9ccf954d03000003048, 0x9d857f973cf03dae5c182802ac1a7808fcceac0181550342e8c09271b9712b84152fa3a1fe264b6b058c34fe32903024005b2a3bd7e825594b330adf8becda41280000a03c0e10c68137af208804a002e160d12a07000015, 0xe5c651e788fcce58c0a80660c0a27800300baff5c80f0300480f3be03fb040a3c0560e0c0d8302aa0686e5970c0094c510a6621eee3482532e0ae148331c432a148f03000001d20a7cdb00c012d7eefb60bc003607c03163, 0x816060f881a55cac3608180000540304860c0a00180700a02007830034cc5a7b40b840704a8d63cca58b99b04729a53b2be97a06800520a7c0a276005d7203ee32994e770b0a98e0e9ab41e44f0340027f4eca414f9b615f, 0x9d80198304802a060ca8ba03c068f8cfe7f45e4fbf430235316502800a03c6901c0380000f028d7fae45722e4a365c089322aa06c4bb86022002784ecd7fae4c2a6ea9807800520a7d3c276003d7fae5b608f2bf99edadc4, 0xc07806842d605f13a845ae46721982b5317101b112044f10052185ac6957880f95ea50150002546b1e696e0440000300a03e7f02800cc1824015030fe8fb97932bd0c5d01e0347c40881c68171abe1f200c00001eb9, 0x1c480180f3c401a10b5817c4ea110ce4330575cd4c078b880d955112098088159300613e01500000f5f8f4024ef80332e6b1270671a543305589b56e8afc8c20beb6bc7e30c1b27505c07c9862e428778d107ec2e4a018, 0x9c0b43ade3c2a3e8444e20380007a12002a000034216b02f89d42219c8660ab560060175c80f02a068090f42de5540dae202205ee12736818540880000c00c0280f12a046df1010220000335868c7b401ebf4a4efb6081a, 0x36fb9e90d25c3a2683ae45039c80491a7205d7f93748e3a12d3c4f280c130ba02d11e632f1e16bc2be80e0001aa6df73d21797cbb8fd25135915c9646cac0bc15be31cc4998e81c7ae070000dd2f465cdbee701b4970eb40, 0x3c0bc15be3ea239827126830c741673c04a070000ddc3b98005875370628b9ce0bc23bc128001aa375e5f2ee43c7f9009234e409eaf5fe4cf478eaaf097182794062f60b543999c2b7193981e0003546ebcbe5dc7cbd197, 0x9c0b44d07524d78e738fa03c0006a9ba797cbb8f98e05e0acef1d97c7d4473070e82c7760f45e806dde96e7a4b9189337ece9930da87f854078000d51bb959e5f2ee3e0735cebf4fb4970e8161342643ab40cc198ddfe61, 0x4fb4940e3cbe5dc7cc702f056f8fa88e620a7d58ef69e8bd000f3d2cc2095bf660ce86e0dae418541fc0f0004fb4973092604a0006a8dd797cbb8f9a705ef8c7331d7afcf3a882b3747640f070d825e8cb9b7dcf4970ee46, 0xa4ad100581668007b9009234e409eaf5fe4dd0b913d1e3bd16024609e501bb7f5e3ec7e8dc88f332583bac100e8d248ebce04b1631014f313c480580002d87692eb9e43c7d9537ecc19d062bbf44f1f6be23a04a0006ae56, 0x3e59332dc668922bc0b0001ba7ea9098c37395b7380d6818769298ec8ca51c9645d2a8a5ca1bbc90df727b456940583a7054f678383b71d3cd55555d102c00236458474626be0160003746a81ccacf2f97721e3e63b5ca7d, 0x3710ab2607f03c0006a8dddce034ace5668187692d21797cbb90f1f11c12e020e42091813c4f23add1a0302f7f1d79f876f11e69df7beee8a549ec3fa821d1c8ebce02cca9bf287ce9915bea27151922bfd4caf8e171023a, 0x274d60c5173017842279e816c02c000d5797cbb8f81c0165e8af19736fb9c0552101803774eebc3ad1376eefde5bd37b70102cf8fa88e63ebc818ef45057d01e9105ed207b231c137fa5405800dcf494c737e24d9d3229b5, 0x6b02f89d417938030b5d9fed6bddc2afc9c141d3100c00001801812d7eefb60bc00360984495565c9e46200f31c4300580c0160000c4984f80300000665c00c096bf77db05e001b04c6384480f218c5caaa791882fadaf1f, 0xc21835c29e82ea2227027c1de4a916b329d2c5dd000b00001801812d7eefb60bc0036098449550347b4671a52d2cb9ac49c43203c061542eb634e64e33d05ad7bf6b01800003003025afddf6c178006c130892aacb93c8c4, 0xe3fd0cf68ce34a5a50cc0a65cd624e2796ac00f5f80f022054093be18806b60bc00365544480b12a358f32ef9c6a845b47d016000030033da0440a812d7eefb60bc00360984495517c4e9973589380140780b018628b99bd, 0xd7fae40780b3e06781901b77eb8b60bbe02448006017b849ccf9340c576015d80b00001a10b5817c4ea110ce4330540599e0647b401ebfd7206ddfec177c048902e22267c00280f12a3594c8f9b8c47da000c0000185f5b5, 0xd085ac0be27508a0b8ce433055974124f2d58f6803d7fae40780b1e619c4601f2aa621df01b02444d713d92de482834480c541080829c4f7a8792040b70d80580000d085ac0be275088f68ce34a5a50cc0a82ad5801805, 0x17c02c6fec177e06c134216b04ea110ce433054cf08965d0489601f0ce3244241700a03c6b10c2d64c7b580ca160ea15c9ed884d0bf1a05ef792971d46000340000301e4306b0062d7dac0392e010550ba9c34f490c06000, 0x7cd0297ff1f1ac3675465216adfb28815000034034216b02f89d42219c8660a803d73afc058dfd82efc0d99e1125540f8c902406833884b6bc7fa19ed34a5a59749c4f203cc71542eb85271ba716d1f40880000c00f5cebf, 0xb6bc7fa19ed19c694b4a19814d58079e654205a3e8160000040a8160000800ad2565cd624e3e634a8657f9064dad5ba2bf2308fa78fc1259aeb53cb7e8027458b85b53c2db538161ae05400265584cacd981600008292a19, 0x1c0400f4cc36c974bc9de588bbca60100000332e6b10485f003d7fae40780b10837f60bbf25806caa88904c0340881693713c1d03fa1602c0000665c00f5cebf17c02c6fec177e06c1301f1920344481162e0480d084, 0x856621df8be1be5aadaf1f2752700280f00f89c5b4f9263108594fd5c05f803800006019ab6bf016abc090f42aa06d9727922e7b4904216b02f89d42219c694b4a1900fae4078952200dbb5c073e30d418b860115d4c5007, 0x3da480b55b5e3fd0e10b58275088671a52d32720921900a03e1598800e431a007e0ff2ba7c8951100da03e2b3e22c9c34428d15d4950a80f21740380000ccb9ac412006d5b5f80b55e0487a0c903e5540dbd9d7244d3c917, 0x77ecb93c9173da480b796a17d6d78ff43842d609d42219c694b4c9c8248640790c0fc1fe574f912a0da81c073e2621c30218d15d4540790ba0200000300cd5b5f80b55e0486481f1e85540dbd9d7244ddf8be1becb93c917, 0x16abc090f42aa06c89bbf17c3240f8df2d56d78f93a65cd624e27901e01c8080801a2546b6279f22d80380000cd5801ebf016abc0916f1e8cb9ac412a07658c400d00000c03356d7e02d5781219207c7a155036f675c913, 0x7d22f89d417b6bc7e0541201e01e2b4313103588616bed701ecb0872024de1ae4212ce194619ab7e1543d004008000df004008000018066adafc05aaf0243240f8f42aa06deceb922603c038f249401c00003d72019ab6bf, 0x2aa06c89bbf17c3240f8df65c9e48b9ed2405aadaf1fe86338d29696b1271a30055d13f27ebc64b23363880700000c03356d7e02d5781219207c7a155036f675c91365c9e48b9ed2405bdac49c19c6950cc15627d15f9184, 0x16abc090f42aa06c89bbf17c3240f8df65c9e48b9ed2405bcb5358938338d2a1982ac4fa2bf2308fa6daf1fe865a60900501e3588613110f11ef5137310222bccfc9fa8e9e30cd8e202000003d72019ab6bf016abc090f4, 0x65cd624e412bd58180407f00800003003d7e02cb56b96acabc090f42aa06ddf8beb6bc7e308040c4cb9ac49c00a03c03888c0c3240fbd92269e48b9ed241d0c671a52d2d18044ae74e9023600800001801eb9008189ab6bf, 0x36f675c91365c9e48b9ed240d605f13a82ed1a4e0ce34a8660ab13e8afc8c25b5e3f1860da2101e0107920495c92a36b0b0080000180501e01b5c8040c401c44356d7e02d578121e85540dbbf17c3240f8df2d56d78fc61, 0x61c8028000074840200000603f5cebf00c7b5973566b03385f1a54f3272da93a2d3c7fa180b2d4abc090f41924808b95503e06c6fbbf226010c71542ea03313cf974e2da3600300000c03356d7e02d5781219207c7a155, 0x1e000060042240340000501803000023dec0300000501002f7a0050000140400bde4014000030bc02c000030d00200000500e01b7780500001403007dda0140000301401c000030a20180000300a01802800003bac03000, 0x8d836967ced39807000001c8c06c00003018049c8e9502c063970a7034a4a40028282d6044aef030001ab3d50340013cbcf65c61c14485030000009ad02c00000e480240000400f01670ce330208aa654b50e02200001809, 0x1e85540b01b19207dca67b6e5a09bd302409cbadadc414c65205c665221f246db652c08400001c8e07c000f43da0789001e000cb80e01e00003c018044f3cbb8ff434083ca1b1753dad606721934a2264e3ad82a5a40d816, 0x3c0897531c3c80c01e9d8084148332bef3f97018000004fe02900003c018040183d0aa81b19207dca2049d93fa9053e043c7cafbd5e8623efe33932861f91218413611e7025042000c1a3204a0000180c01e02e904fe, 0x24a483c5bf0540000780301863902279e5dc7fa181c9d93c27f520050b957315f026bc3a2beee44594154107f40b150ba8908324338125241e2df81c00000c027438d855415b921508d23a82c0000072282b00060fab02a, 0x695e80e000006cba9053e9fc63ba188f7f45e4cae662c60b2fe3a8055cbada82f79f0316b0300243241a57a054000062d61d6e44b3d8306000038f6a05e0000180c750cba7f3fa2c78120982831c7e3a2aa182121064867, 0x9e13fa90028052048153cf32859e060eba9c98c18c800540000672e14e06a402920540027602906657de7f2e0520000780331c8100e32e9d93c27f520ae14f81571f3efcbadadc46d8f3cca4155ad030be8e839c0c0090c9, 0x65cd59ac0ce4322f8e2279e8b02ada93a22fc7e0b812c29185c8a9214fcee4630b03800007803018044ba98e4080600e02a65cd59ac0ce4322f80f279e8b02ada93a02429f8fc17722a4a30c8ce76c2c0c000006030024ec, 0x1e112df12a08e87b80e01c0001344a01c00000c0600f0303cc0e4eca401a69f1e2052049c8e9503e0580a01e055c7c0d15f79c23fa2a05ccd0400c00009a0a8150007ac27015000046a180f00001e00c060181e6044ba98e, 0x5220a800003018011c8e95a414fa7f19430fcb9780a7e3e23dfd0244691980f00001e00c0600400e035c8e957240580fd20a7d3fa784ec030810790f30d20501571f03457f3808f15061d496047f45e4ca8244690e4c7c75, 0x7f47dd2e646d28df8f27013a39d322f03c902a382b915246c972c0c08cbadb9ac1324b5b4256b2f0df12495a4109d912685c00dbc7869c86ae6092eb09ae589089efa180bc000207cd596dadc481640ea34f0a42a4f49695, 0xc0846afe0911cb04cfbaf46fcdc75bba9d82315dfc5ac9c5348a81d3567ad5254fb84c8c0e8000401609aed2ebbb740ecc303a000104ec9e09841690ea414fab84fed51875a27754c67f40505e0550570211abf82454a413, 0x79f02c1be7f52270b3ee800ae1a819f5dae82af2503500400010604814f9a764f0ae00d5b9ac16478841a8000e34df72035001d761aeddda4426a50330000827602d9e09848744958206773eeadd9cd35feb988f4829f4fe, 0xac63705d0f03b911e29d955405d8015e100400026802004000104ec9e09841690ea414fab84fed500bf73802033ba8f19734f8628fe9751aed4fbae7888e9f47b54051c6f40ed637f9056cebcc20782f975b5b883a20dbd1, 0xa8f2004aa994156b6d4598716a357cb4046ce0ea72ced74064000d58820740004d4560640000301803c025204080700f40c9d93c2b82e5412f3c469671d6e474ab9202d4f8144fe0303cba188f150f460997932b19a1cc75, 0x1d6f3cb3802ccea4c0cc6623c0c6a3c4705c256a700200000c0300c01e020024ec9e15c29053e024008fbb6c7f8e474ae675266d10201c03d03172a0979e234b38eb02c5540f828030114790dc03260493c2a03ac1824595, 0x803c05a040040a4794361e85540d8c903f4829f0289fd3c2760186040c6a387914dc7c0d15fce023f020ec7f45e4caa940580baca82160ca862381900000c0200c01e02c145209e13b00c302408049c8e9503807a06209, 0x8a6a59d99c196a0684a0c0395e0bc8b90380030281c038000a8d21039d09eebcd381c842484adbc09f9c41c038000a8d212905278e9c02a4f95ee220ea496f563e483286b93c0cb61d0c24bd07f839439bee0380000180c, 0xf80080000f0101150209553352ecc34003a0000600b01e020020020523d29053e05006181045408066331e40f92004aa9952c072d159c68076a29b0609152c0c8000060300780b010019020f24141f0f21550374829f302, 0x6ac3390cc0ab6bc7e30f3b443d1589bf265c9e4d29ed030810791171ce04846032056e4453a3536a2263b317616064000030080300c4eca400a29f0021e83241481f0323cc990691cfc7edadc414d02d4881d896768c7d95, 0x8156d49d3f2e3f05e30f3b4420640eb910243d0649202ab1b40d81e616368a28020000040f01e000cac0f01e001918e09bfd2a078000036add150cb137e4338d2e9503e058da8898540740000f0060300135817c4ea0bb46, 0x180100193a722cd40961e1e8b3caa81b032000078040060300132e4f2d605f13a82e16dab745432c4df90ce34a3c81f9550360580f0dad2a515c881800003c06003008810790180047b5973566b03390c8be34ac4fa2b46, 0xce01600f00001e00c060041920480897531c060145209fd3c276204e5c051e79942cf03075d4e4c65d818c46b7ec180e80001e00c0132e6b03390cc2117c9e60a93a82f0882d81831c5d40ce9503e0586486733d8500c000, 0x818a441a078b7e0440000c0060100eb910243d0aa816036044c7018a414fa784ece3e57c0f74311f812fe339e457354a02100000c0898e0314829f0289d9a540f8162aa0778f95f03dd0c47dfc3b9c8ae181d0000600171f, 0x82d02e784ec0048100ea633c8a46a758306e0740000f0060100c5209fdcb8ca40cb6b7120b3cf4f2044144ec004812dfb06069440091762a60c2a703703a0000180c0300a2904fe31c0440eb910240a410f2eb6b710ca40b, 0x8174f8144ec4087683d8eb0243241483403f52d488480d31181080001e0100180c0314827f72e329031e7ad6b6b7120b40b0234f80120403a768758121920a41a01faf4a441ba45a960740000f0080300c72e79eb5adadc4, 0xe5c652063cf0513b02281c024e44b381fa9c050bb03188cc1aba0dcb2b6b6d45987168307d2f92306803625f2f40700000b01e0300c3024083d014834ae81f00e59c038000078040060300e8950314827f72e329032dadc4, 0x3605b41677722deb430c203adb1a456382af442d64ed3ce19d86a603a0000c4fe00504cfb85803a00007804018062784ec4080744a82103898cf254e038000058030080300400f00c085020f203a25505296532062904fe, 0x5ad6d581045b147bd265a24e67c9528bcba1555a601c00000c060040396d6e240b0313b2785700040a948c1503e1dc648210000340180c0080629053e0040703a1eee5cf3e764f0ae09e67f1948182342b8f4192554a581f, 0x36554f465f71ca48339da0220a27f5c95329cd22e190220000180c0314827f72e3290300e8120383ac0e00001a0100600301003c0580700c07409391d2a0580fb920314829f0020381d0f70e3d08df3973cf2ce0859db40, 0x9d857efe743e45d1608604328078144f00048119ab39d2a07c0d8c90ce554090803d00e32fb8e022681a01afa96a64242ea0220000200c00603c04018a414f80e71f11f3b0afdfce87c880d745820cd40f8c9025a540f339, 0x1ce06c0b294d2b73412895a9d5d0bb03160d1180880001e00c020110313fa9053e039c7c47bfa03461c124ec2bf7f3a1f22e8b040caa041180ac33a34ae80740000c00800c078080313fa9053e039c7c47bfa03461c12346, 0x1e82301902bc98048338e3706e15426a31be3debf80200003401818a414f8010110e87b80e01e2aa52c0b67703a000078030180100881c0314829f71f11f3b0aff43bf9c890c3ce9fcfe80d1870498100f0289e08100e955, 0x7221f99d01165cd585f279e8aa494f5b514f2300c0009d93fa90011818d24ca15fe5c044000718500440000d006010010189d93fa90057a7c0738f81a2be07ba188fe8a650c3dfce44fea08209048861e70110e87bb8281d, 0x380000180c1003d009391064231d467a27da700c01c9fd4800ef2eb6af3cca06a8180c00c000a414fa784ece3e068aff4311ea7b025fc3b9c88d781d000031c8b2e6ac2f93cf45524a7ada8a71692300e00001a03381ba8, 0x79e59c144f09d882aa74884c65d81886088d6a9830dcae807c000040073b278570056e481901dac7056e782a03c0029053e9e1810b29dc3686bc0e80000a0300e80500008f7c01d0000140601d00a00011ef703a00011b77, 0xb267c80b80079030c1080001e020030953cca6505488b8c2100f8000080140180c01e2327f1947aa0507a012a41030758800640adc9018cf2dd34fba5d39be4f401e12a3580f9e603c0000180c00c010095209fc652060eb, 0xa0200780200e02c0300ca414f8144fe1002301902b7240633cb74d3ee974e6f91e8048f465f748600f73cf328b5a063d52743ac0a01e31c431a033b0e84e40f8e902ea882fa8aba04a44144e02e0000780891021010817, 0x6b0cba0911c2d6c26153f9c654d4d01a1cd00780000301801015b9203060046032cf2dd34f8801e8049c8e857367a32f81c716df363bb6d66e3b634fea414f80bf2e14ebc38ff4311e2edfd1794689563d01700003401804]
private def sub_c_0_10 : List Nat := [0x3390cc0a6ad67f1daa103e00026801432c4dab7457e4338d2b7ece86d5692ffe3ed61974122389e4c701f0b605685815000134c735603d42e98a9e7f3a9e1510c03e0001184d0030850cb136add1608e7464ebff8f8ce, 0x19c6957fa1920cc4dab7457e4611f4f1f82447210c114f2825d6b7e5a4b1f3a32736add87d1141bc4670c01503e5ac2db0903c0840481001caf16413f2364e16c4ef01c00000b2e6b1270bace37419a0e350d4e638674821, 0x38e9363ebc28cb9274815000010060031e8048159e8cbee39c5e4c706201c8b920642300c6796e9a174f81c6f8e936381765cd60672198422f84480e9390549d6bc8445197219e9d20400004d04600454e50cc6cb9ac49c, 0x100e45c9032118cb9ac0ce4330845f08901d2720a93a8446780ab7cd0add33cba8d4a4d96bce301c0000200c0063390cc15065085ac0be275088cf32e9383d0091e8cbe0384482b71ce2f26383100e45c908cd08dd342e7a, 0x1d3b2785709fc0449d2091d69e5e79945ac59c46bd5028056b19637f8f4520f4316e0c235b3b44d62808800a414fa78604692075500150014827f4ec818044ca72e2bf8100eaa1022000060040063d0091e8cbe0af26383, 0x118df342b740227b80a965122fe8fb97932a8d0540bf4931e0088000060129053e9d93c2b84fe72558cb1c157f45f41533702b5180a800770aa5aa5d302a0000180401803c05880056e48460321e8049c8b7cd0add33cba8, 0x9d93c27f520ae14f808e841c6dd1dce85cf4071cdec6d6605eb196382afe8be82a66ed92a35d656803800004a414fa7f3922ca245fd1f72f26551a2551502ee3d01700000c0600d00803a9053e9fc0407a0127220adc9032, 0xca1a15c138527dbeb2deb0df6e31c76fcd9285c1f48a00a00026b7b022000020039d93c2b84152fb51815d20a7d3f8b1bfa66e0aab180e724d1dd329fb9e0400000c0060107a0127220adc9032118200f465f716e380800e, 0x2806ba2a9256b244080007903200a0000194827f39179e6516b0108184e875b65b14040001834a80400000301a030028040513fa7600e1e8049c882b7240c84615fe5d6d6e201432902c081ee1c66000ae8474e045be398, 0x7f47dcbc9954682a0081ee16ae991fc7500a000060030080ac029653ee2a0cacfe7f48d0bcd20a7c244070f4024e45c903211838cc068474e045be398ca1a15c293ecb6e31c76ca021ac05fa498f00400000cc08e440872e, 0x22e14865893a46a6738c600a0019598b0220000180801e0146721982a0ca10b5817c4ea1119e11819c1308934acb8070f40240ace63a7ca0c5dc290c26396f0a38e110750080000060100680e056e4a7f520a7c014b2891, 0x14aa80e00000c0200c01a03c0100b00c3d046032056049c939101c014f6b2e6acd60672198422f8d288904c9e5493468252720adb52745a453a35e3f08ba199e0206033c9ee6e82d742c756f8550f323748112f28317, 0x65cd59ac0ce4322f8d2b131b44813cf452ded1a095b52d2fc88bf1f383d0c5ac6c2a87991d2401d311ca29882184c4e96319944040b00001c00c0d815000050018120240000880c72205000010007a540880001c00c0b010, 0x11f58f33a9f68f7140b0000240140701779e05a9053e052e98b1a5d2ca244fb9951ce2d51fc6c0300000900e02d4829f0299fce9b971175e1c7fa188f16afe8bcc6c47e05c000040240440a81400a0200780601c009d31ed, 0xd0c30b81e9e761a984b3fa6d823c5c95fac7055fe667e5d6d45360be44f3cca0185ac92e064776908bcb8dc5afc5304a9e66995480d8007ac3040c0000243240b80001c049d30169e13fa90028a7c05cca40c068061fd36c, 0x16d1b00d80001a0140a01202a010080163dc52f4137ad0c30b81e9e9e14829f01b2c7810b2b396aa6d14a2aaba206c0000d028010090050180440801501c05c0780700d4829f4ec9e15c0148289fd939c30163dc52f4137a, 0x626368e674582a4e9f9422382b3ca290c25c0640e9100320006acf403a0033be827300700000d0200500201500a048070163dc52f4137ad0c30b81e4ed3ce19d86a60367b59735819c2f8d29204f2d1ada96922e9038ff43, 0x242895e2f465d7180a39fb9e92a19a414f99501eb854795101e001b9e92d2184276ab1dbf654078004ec9e15c305dfc82a0740000d020014090150080440a00f01606dd38163dc52f4137a65cd59ac0ce4330845f1a5, 0x480e9ea9d838ea0dc0f0000400242895e2f465d71d21dced130e8680bc028396ebddbbbf796f4dedc0692a19a414f88d1f79fd04c7281ec8c6b59ce45b9b6fc4d11188f4402c0b51f966b81f05d466c97cb23b3f73151009, 0xc3a1a02f00a0e5baf76eefde5bd37b701a4a8669053e2347de7f4131cb3c004a943c9919bf32ace9916e15c37002a145a8ac90e45492e5818118fc13a4123ac4c01e90a2d781ea3012000102199fc46a102d63efd0d2e3fa, 0x2b22b55d8448a40240000d0080540880c02803c0181000a018038199d93c2b84152cb4829f09103afb8da218b6af381281a30e4e99ca9405006dd38163dd610aa1e60136fd8328fa26a8804800040144cb97a2bd48773b44, 0x2a0200c81d7dc6d3338e79d93c2b84152ca5e69053e1228619ca940533f80d8163dc52f4137a277c0eda93a034f3a0b99430e09404b40676d2ac5e4f46e7bcb124c420e05c3d9cd4797637d4771ee7c430c507919b6562a, 0x34000068100240100a8050220500600f0333b27857082a5940ebee368026087457aa29a9040c41399c73d465280a40dba702c7b8a5e826f5248330adb6d2343e1e68cc0280000d0200480281402e03c0300b02203806004, 0x50fba0a9b45285959c809821d1606034014a580d5bf31c0240000d00a0100a81201e02c0100300e01808019a413b27857082a5940ebee368026087458180d29f3395280a4140163dc52d4b05f4e0380f78e93f6895a65d1, 0xa03c0700400e0669053e9fc024bec13173518da02a03a06c910290513b00b1ee297a09bd686185c0cc71753c41203494c444028ed176e3986c0d00099c02805000d573d40500002a0100900f0160640ed20a7d3b278570, 0x50058f714bd04deb430c2e0636e884ab1260780000d0200500900300a03c060070040680cd20a7d3f80497d8262e41501b2440a4140163dc52f4137ad0c30b81dbf12a798d85749561f027f1cc6c0780000d02005009003, 0x240680d819244058f714bd04deb430c2e0607e5580a10607c0000d0240140380f0040669053e9fc024bec131720a6760163dc36c279e6bd352ca601f000034080050280480180400401c0cd20a7c078ed01a0120a80d922, 0x5406c9102874e05b81a960bf2345c64f702e1f51e5db90d74430b173e450cb81f95a7180f800c0b1940f80001a0400281402403c0381a036064910163dc52f4137ad0c30b8181e12a7980f9b0e392ac0f00001a04002814, 0x5ac23c0ed46e446d2dadc482c06c0e68657c13f8e5d0bb9680ed3ba03092d08021b200882081f0018162f821000034018050160500b80c0220540700601e0200cd20a7d3f80497d8262e447b6c03b51b911b4027cb8ca0a6, 0x1e20800000d0200140a01203406c0c92202c7b8a5e826f5a18617039560284180a000034028120060500880c01e0100581000e0799d81901204f970a60553f8ca0163dc52f4137a03f24a764f0ae14829f17d826db1fe3cf, 0x1a014090100060440380f0160500100c02a058f7703297a09bd68618406dd381c0333b2784fea4048ab853e03a0240997d055cb8535468266539136c0340799d81f956028948832b425488628b620603e02087402400020, 0x1e02c08016a414fa764f0ae00767f1102ea255f7415368a50b2b39a3f734bb33bc460640000a0299ec0c00002c0140937a02c00005014d0c0580000a024015b900a000058069ee01a00005005296058000090219dc05000, 0xe871841b2cf5af03443c479e79384b46c442e959b11627e3f49747095b79e168471080180001201a00c0880f00a010060959d93fa900280520da9f0190265f4150a6826f82400b93b45d899069b2b5283e01900005404804, 0x2ec0c62330609078a8f9e65415740400001000806015008034090160200440701800c02c0781700a254ba8882203a40c9ed65cd59ac0ce4330845f1a5626368901694f3d14b7b46939056da93a66afc88b9f9e3f05e111c1, 0xbf82472345e368df943922b86004000150080180480f02005805d20a7d3b27857003b3f9f7415368a50b2b390118719ddd4c469c004000024054028040200240780d01c0180ebee36999c73cec9e15c20a9652f2a5014828, 0x1e0600700d0073b278570a414fa7f0082fb04db63fc2c62e6a31b4027cb9e781d0520a2fd07c04159caa1e64837168b0740020040000109b3b087520a7c444201e29e15c29098f23d0b4860d68966581554a82ace702165, 0x265f79741379edb05cbfc01600709d4b4820040000300803a760012ec020bed463680a80e8280901a5110010000440600401a024084ec0025da9053e9fc020bec1311e04c5318e0e9174058000240140100c02a01804810, 0x6000008020040000a80400c0240800f00401d9735819c866108be1b400e4e41527508967ced1ac4306d802000010050140220559735619c864d2b131b5d15f94a838200c0001200a038030189d93c27f5200535c29f008, 0x20556780100001400c15002000008ce00200000a1900a0000280700708801800003084018000060280300200e0140a6220040000293a00a00000b5800e00001007322008000050180459a8060000045f00500000803977, 0x801804]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def sub_pt_1 : List Nat := [0x526710005e4710005a47100c06928b, 0x5a491000526810005e4810005a4810, 0x526618005ed21000526910005e4910, 0x5aa61800568618005e661800566618, 0x5e681800526818005ec618005ea618, 0x56691800526918005ea81800568818, 0x5ea918005aa91800568918005e6918, 0x526520005ed518005eb31800569318, 0x5aa52000568520005e652000566520, 0x568720005e672000526720005ea520, 0x5e69200056692000526920005ea720, 0x569320005ea920005aa92000568920, 0x56662800526628005ed520005eb320, 0x5ea628005aa62800568628005e6628, 0x5aa828005688280056682800526828, 0x5ed528005eb32800569328005ea828, 0x5aa73000568730005e673000566730, 0x5ed530005eb33000569330005ea730, 0x5ed248005eb340005ed240005ed238, 0xb1462010b9062010b10620100569348, 0xb9882010b188201091882010b946201, 0x9c883010bd222010b5222010b4e2201, 0xb1ca301091ca3010ac883010a488301, 0xac8a3010a48a30109c8a3010b9ca301, 0x920c4010bd0e3010b50e3010b4ce301, 0xac8c4010a48c40109c8c4010ba0c401, 0xa24e50109a4e5010bd104010b4d0401, 0xb50e5010b4ce5010ba4e5010aa4e501, 0xac925010a49250109c925010bd0e501, 0xa25060109a506010bd125010b512501, 0xbd106010b5106010b4d06010aa50601, 0xb4d26010ac926010a49260109c92601, 0xa25070109a507010bd126010b512601, 0xb4d07010ba507010b2507010aa50701, 0xb5128010b5127010bd107010b510701, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xbc000000a40000009400000084, 0x31d000000ee0000015d000000c4, 0x2b6000001d60000023d]
private def sub_c_1_0 : List Nat := [0x9e8e988e008f9e8e978e008e9e968f008f9c8e958e008f9c8e948e008e9c938f009d8f8e928e009d8f8e918e009d8e908f009a8d8e8f8e009a8d8e8e009a8d8d, 0x5f59009e8f595700726b86045556009b5555000b0404009b5256570b0b005b64520205088686009e9f5252009f9e6464008e8f5b5b008e7272008e9f998e008f, 0x1a600c215890009e8f585800722d67570f4660662172005f72670f4660662172008f8e6060009f9e6767003028666d3472009f9e666600575928236d5f008f8e, 0x9f9e6868009e8f5a5a005672907f795f8655040b834b3a606d1d28586a312800070a04830b000b0a0a000b0707009f7f7f002d57909000901a66602190002d67, 0x606009f7d7d00285a680f671d582683746d86550b7c4a4b7b44106144007985444400644a4a007c47484580874c7c008e74740057592092005a6866580d9100, 0xa55867f743e3459660f2a670b0056285a91921a020200285a68561d0f58672683443f343a7d8586550b7c064a517b1f370202005c50020200525b0202006452, 0x374d00605a23366744002a34363a008e7334009f7e2a00605a5759230a00020a4d55867f0b5a725f281702004d0a55867f0b281d0d57662a0b008f8e5e28004d, 0x4076873d44005b4940003486605a2440534e76120951120052090900605a3a86444d4666315048385376244c753a00546506500044603a5a67306647824c8175, 0x4400525b03030028023a605a1223670c662b7f79863b556a04064a4b3d4f8819406e120028023a605a3486550412756f444c4079872b06664f0e120034756f4c, 0x3882502c36001219281d185f19003e2159581d1900025a600a123e3f2176445819120028605a021250312566440c1982120028605a123125660e441200515d03, 0x55782c074845817a4c4a870d00920f2a788655072c47114844817a224c4a4f8703380050822c2c00120219689136190036283e3f76442c115036001d1e594436, 0x2672a78268683550719000d56026658911d1e595f44333550822f1200120d58911d185f0d00120d68302b315779156a06164f0d001912023828180d746d8643, 0x2000d561292190f6830311c267915166a1200120d560230316750261f1c2a3335761c000d027d7786554e072e6a8c4a2a00500d56444f3503067d870926000d, 0x2580a9160660c67236c17832d7f7904500e42444f3d0987070002916058660a0c6723322569713c40700400020d56125a600a3e21346658860c5578040783, 0x6d2d1b8b040002915866600a0c67236c2d041305408a710614254f0400708924053c53793705006452050500029158660a0c6760236c2d178307474150850404, 0x440f1f672071402761050004025759923028681e63444003624f10276b6f0b1836018b7453050100520805008d9d010100025891041d1e575963234003624f29, 0x3007846a1a06794f16010003011d28150707000402687930902b676c393377070004020550011d280f1167444f203f03066c871a097403000204011d28312268, 0x205070a0b09846a1706774f1405000304310b00090a070c0a0005670a000928090008040321090001600800010a07000304300500015a0300040201050368, 0x201037901000603042b030007013a01000205083b020007026c0200060709170700060a7706000509071306]
private def sub_ch_1 : List Nat := sub_c_1_0
private def subTree_s : CTree := (.node 86 (.leaf 11 11 2047 63 4140 90 sub_pt_0 sub_ch_0) (.leaf 8 8 255 63 128 27 sub_pt_1 sub_ch_1))
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

private lemma scoreFromPerm_eq_foldC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      scoreFromPerm G σ acc xs = xs.foldl (fun a pr =>
        2 * a + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) acc
  | [], _ => rfl
  | _ :: xs, acc => scoreFromPerm_eq_foldC G σ xs _

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
