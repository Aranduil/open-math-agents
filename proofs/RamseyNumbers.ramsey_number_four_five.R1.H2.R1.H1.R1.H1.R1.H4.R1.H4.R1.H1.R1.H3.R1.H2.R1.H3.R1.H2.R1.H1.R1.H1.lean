import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private def cube_s : List (Nat × Bool) := [(43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x4b0630001b0630007624b0007614b, 0x4d1630004b1630007806300063063, 0x1006a18b000741630003c16300066163, 0x1401b48b1400f48b1002b38b0c03328b, 0x556710005d471000594710004d4710, 0x59e71000598710005d671000596710, 0x56671000526710005a4710005a0710, 0x5ea710005aa71000568710005e6710, 0x496810005d48100051481000494810, 0x5d68100055681000516810004d6810, 0x55881000518810004d881000498810, 0x4da8100049a810005d881000598810, 0x49c810005da8100055a8100051a810, 0x51e8100049e810005dc8100051c810, 0x526810005a481000520810005de810, 0x5aa81000568810005e681000566810, 0x5d49100059491000494910005ea810, 0x498910005d69100059691000496910, 0x59e9100059a9100049a91000598910, 0x56691000526910005a4910005a0910, 0x5ea910005aa91000568910005e6910, 0x4dea100049ea100059aa100051aa10, 0x5a4a10005dea100059ea100051ea10, 0x51cb100049cb10005aaa10005e6a10, 0x5a4b10005a0b10004a0b100059cb10, 0x51ec100049ec10005aab1000566b10, 0x5a0c1000520c10004a0c100059ec10, 0x51cd100049cd10005aac10005a4c10, 0x5a0d1000520d10004a0d100055cd10, 0x51ee100049ee10005aad10005a4d10, 0x5a5010005aaf10005a4f10005a4e10, 0x4d461800494618005eb31000569310, 0x59661800556618004d661800594618, 0x59a6180049a61800598618005d6618, 0x526618005a46180049e6180059c618, 0x5aa61800568618005e661800566618, 0x5d4818004d481800494818005ea618, 0x598818004988180059681800496818, 0x49c818004da8180049a818005d8818, 0x526818005a4818005a08180049e818, 0x5aa81800568818005e681800566818, 0x59491800514918004d4918005ea818, 0x55691800516918004d691800496918, 0x49a9180055891800518918004d8918, 0x51c9180055a9180051a918004da918, 0x5e691800526918005a49180055c918, 0x59aa18005ea918005aa91800568918, 0x5aaa18005a4a180059ea180049ea18, 0x59cb180051cb18004dcb180049cb18, 0x49ec18005aab1800566b18005a4b18, 0x4a0c180059ec180051ec18004dec18, 0x5a4c18005a0c1800560c1800520c18, 0x5a0d18004a0d180049cd18005aac18, 0x5a4e180049ee18005aad18005a4d18, 0x5aaf1800566f18005a4f18005aae18, 0x5eb31800569318005ab018005a5018, 0x456520005945200051452000454520, 0x518520004585200051652000496520, 0x59a5200051a5200045a52000598520, 0x4605200045e5200051c5200045c520, 0x5a4520005e252000520520004a0520, 0x454720005aa5200056852000526520, 0x45a720004587200045672000594720, 0x45e7200059c7200045c7200051a720, 0x5e2720005a0720004607200051e720, 0x568720005e672000526720005a4720, 0x4d49200049492000454920005aa720, 0x456920005949200055492000514920, 0x4d8920004989200045892000516920, 0x51a9200049a9200045a92000598920, 0x51e920004de9200045e9200045c920, 0x56892000526920005e292000460920, 0x51aa20004daa200049aa200045aa20, 0x51ea200049ea200045ea200055aa20, 0x568a2000526a20005a4a200059ea20, 0x460b200051cb20004dcb200045cb20, 0x568b2000526b20005a4b2000520b20, 0x460c200059ec200051ec200045ec20, 0x568c2000526c20005a4c2000520c20, 0x5a4d200051cd200049cd200045cd20, 0x51ee200045ee2000568d2000526d20, 0x5a4f2000568e2000526e20005a4e20, 0x56902000527020005a502000526f20, 0x49462800454628005eb32000569320, 0x516628004566280059462800514628, 0x598628005186280049862800458628, 0x51e6280045e6280045c6280045a628, 0x526628005a4628005e262800460628, 0x5aa62800568628005e662800566628, 0x5148280049482800454828005ea628, 0x516828004d68280049682800456828, 0x49a828005188280049882800458828, 0x51c8280049c8280045c8280051a828, 0x520828004a08280051e8280045e828, 0x568828005e682800526828005e2828, 0x45ea280059aa280049aa28005ea828, 0x5a4a280059ea280055ea280049ea28, 0x49cb280045cb28005aaa2800526a28, 0x5a0b28004a0b2800460b280051cb28, 0x568b2800526b28005a4b28005e2b28, 0x51ec280049ec280045ec28005aab28, 0x520c28004a0c2800460c280059ec28, 0x568c2800526c28005a4c28005e2c28, 0x4a0d2800460d280051cd280045cd28, 0x5a4e2800568d2800526d28005a4d28, 0x5a4f28005e2f2800568e2800526e28, 0x527028005a5028005e302800526f28, 0x45473000354730005eb32800569328, 0x496730004567300059473000494730, 0x45a730005987300045873000596730, 0x45e7300059c730004dc7300045c730, 0x5a4730005e2730004607300049e730, 0x5aa73000568730005e673000526730, 0x45ea300059aa300045aa30005ea730, 0x5a4a30005e2a300059ea300049ea30, 0x5aaa3000568a30005e6a3000526a30, 0x59cb300051cb300045cb30005eaa30, 0x526b30005e2b30005a0b3000460b30, 0x45ec30005aab3000568b30005e6b30, 0x5a0c30004e0c3000460c300051ec30, 0x568c30005e6c3000526c30005e2c30, 0x5e2d30005a0d300045cd30005aac30, 0x5aad3000568d30005e6d3000526d30, 0x5a4e30005e2e300051ee300045ee30, 0x5eae30005aae3000568e3000526e30, 0x527030005e303000526f30005e2f30, 0x49aa38005eb3300056933000569030, 0x5e2a380059ea380045ea38004daa38, 0x5aaa3800568a38005e6a3800526a38, 0x5e2b3800460b380045cb38005eaa38, 0x5aab3800568b38005e6b3800526b38, 0x526c38005e2c3800460c380045ec38, 0x45cd38005eac38005aac38005e6c38, 0x5e0d38005a0d38004dcd380049cd38, 0x568d38005e6d3800526d38005e2d38, 0x5e2e380045ee38005ead38005aad38, 0x526f38005e2f38005eae3800526e38, 0x5eb33800569338005e3038005e6f38, 0x51ea40005daa400051aa400049aa40, 0x5e6a4000526a40005e2a40005dea40, 0x51cb400049cb400045cb40005eaa40, 0x520b40004a0b4000460b40005dcb40, 0x5eab40005e6b4000526b40005e2b40, 0x526c40005e2c4000460c400051ec40, 0x4a0d400051cd400049cd40005e6c40, 0x5e6d4000526d40005e2d4000520d40, 0x5e2f40005e6e4000526e40005e2e40, 0x527040005e3040005e6f4000526f40, 0x49aa48005eb34000569340005e7040, 0x526a48005e2a480049ea480045ea48, 0x460b480045cb48005eaa48005e6a48, 0x45ec48005e6b4800526b48005e2b48, 0x5e2c4800520c4800460c480051ec48, 0x460d480045cd48005e6c4800526c48, 0x45ee48005e6d4800526d48005e2d48, 0x5e2f48005e6e4800526e48005e2e48, 0x527048005e3048005e6f4800526f48, 0x5a4d50005e2d50005eb34800569348, 0x568d50005e6d5000566d5000526d50, 0x5a4f50005e2f50005ead50005aad50, 0x568f50005e6f5000566f5000526f50, 0x5eb35000569350005eaf50005aaf50, 0x566e5800526e58005a4e58005e2e58, 0x5eae58005aae5800568e58005e6e58, 0x56705800527058005a5058005e3058, 0x5eb058005ab05800569058005e7058, 0x5a4f60005e2f60005eb35800569358, 0x568f60005e6f6000566f6000526f60, 0x5a5060005e3060005eaf60005aaf60, 0x569060005e70600056706000527060, 0x5eb36000569360005eb060005ab060, 0x5e6e6800526e68005a4e68005e2e68, 0x5e3068005eae68005aae6800568e68, 0x569068005e706800527068005a5068, 0x5eb36800569368005eb068005ab068, 0x566f7000526f70005a4f70005e2f70, 0x5eaf70005aaf7000568f70005e6f70, 0x5eb37800569378005eb37000569370, 0xb90620108906201005eb38000569380, 0xa44620109c462010b94620108946201, 0xa188201099882010b4462010ac46201, 0xbd082010b9882010b1882010a988201, 0xac4c2010a44c20109c4c2010bd0a201, 0xaca22010a4a220109ca22010b44c201, 0x99ca3010bd083010b5222010b4e2201, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0e3010b44e3010bd8a3010bd0a301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010920c4010b522301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd0c4010b4cc4010bc8c4010ac8c401, 0xbc904010ac9040109c904010bd8c401, 0xbd244010bd904010b5104010b4d0401, 0xa24e50109a4e5010924e5010bda8401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010b4ce5010bc8e5010ac8e501, 0xbc925010ac9250109c925010bd8e501, 0xbda85010bd245010bd925010b4d2501, 0xaa506010a25060109a5060108a50601, 0xac5060109c506010ba506010b250601, 0xb4d06010ac906010a49060109c90601, 0x9c926010b4526010bd906010b510601, 0xbd926010b5126010b4d26010ac92601, 0xb4e26010aca26010a4a260109ca2601, 0x8a507010bda86010bd246010b522601, 0xb2507010aa507010a25070109a50701, 0xbc907010ac9070109c907010ba50701, 0x9c927010bd907010b5107010b4d0701, 0xb5127010b4d27010ac927010a492701, 0xb5227010b4e27010aca270109ca2701, 0xac928010b4528010bda87010bd24701, 0x9ca28010bd928010b5128010b4d2801, 0xbd248010b5228010b4e28010aca2801, 0xaca29010a4a290109ca29010bda8801, 0xbda89010bd249010b5229010b4e2901, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x83c83110838831107b4831107308311, 0x828a3110728a3110628a31105a8a311, 0x6b0a31107aca31106aca311062ca311, 0x62d43110838a31107b4a3110730a311, 0x839431108b143110731431108ad4311, 0x8b5831106b1631108c1431108b94311, 0x628c41105a8c41108c1e31108bda311, 0x838c4110730c41107acc4110728c411, 0x9b14411073144110bad4411062d4411, 0x9b1641106b164110ac144110ab14411, 0xbbd64110abd64110ab5641107b56411, 0xbbda4110abda41109bda4110bb98411, 0xaad451109ad4511062d45110ac1e411, 0xab1451109b14511073145110bad4511, 0xac145110bb945110ab9451109b94511, 0x7b565110bb1651109b1651106b16511, 0xbbd65110abd651109bd651109b56511, 0x9b985110bb585110ab5851109b58511, 0x9c1c5110bbda51109bda5110bb98511, 0x9ad4611062d461109c1e5110ac1c511, 0x9b14611073146110aad46110a2d4611, 0xac146110a4146110ab946110a314611, 0x9b566110a31661109b1661106b16611, 0xab586110a3586110abd66110a356611, 0xabda61109bda6110a39861109b98611, 0xbad441909ad4419062d44190ac1e611, 0xbb944190bb1441909b1441907314419, 0xbb564190bb1641906b164190bc14419, 0xbb984190bb584190bbd64190abd6419, 0x628e51905a8e5190bc1c4190bbda419, 0x6b0e519062ce5190828e5190728e519, 0xbc145190bad4519062d451907b4e519, 0xbbd65190abd65190bb5651907b56519, 0xa2d4719062d47190bb985190bb58519, 0x83947190a314719073147190aad4719, 0xa31671906b167190a4147190a394719, 0xa3987190a3587190abd67190a3d6719, 0x72906210629062105a906210a41e719, 0x7ad062106ad0621062d062108290621, 0x62d4621083d06210839062107310621, 0x7b566210bb166210bb946210bad4621, 0xbbd66210abd662109bd66210bb56621, 0xbc1c6210bbda6210bb986210bb58621, 0x9b14821073148210aad4821062d4821, 0xb3948210ab94821083948210ab14821, 0x7b568210ab1682106b168210ac14821, 0xb3d68210abd68210b3568210ab56821, 0xabda8210b3988210ab988210ab58821, 0x629272905a927290ac1e8210b3da821, 0x7ad272906ad2729062d272908292729, 0x9b5272907b527290731272906b12729, 0xbad472909ad4729062d4729083d2729, 0xb35672907b567290bb1672909b16729, 0x9b9872909b587290abd672909bd6729, 0xaad4929062d492909c1c7290abda729, 0xab1492909b14929073149290b2d4929, 0xac149290ab94929083949290b314929, 0xb3569290ab1692909b1692906b16929, 0xab589290b3d69290abd692909bd6929, 0xabda9290ab9892909b989290b358929, 0x72928310629283105a928310ac1e929, 0x7ad283106ad2831062d283108292831, 0xb3128310ab128310731283106b12831, 0xa2d4831083d28310ab9283107b52831, 0xac148310ab148310a3148310aad4831, 0xabd68310ab568310a3568310ab16831, 0xab988310a3988310ab588310a358831, 0xac1e8310abda8310a3da8310b398831, 0x9314931073149310aad4931062d4931, 0x6b169310ac149310ab949310ab14931, 0xabd693107b569310ab1693109316931, 0x5a928390ab989310ab589310b3d6931, 0x62d2839082928390729283906292839, 0x6b128390aad283907ad283906ad2839, 0x62d4839083d283907b5283907312839, 0x83948390ab14839073148390aad4839, 0x931683906b168390ac148390ab94839, 0xabd68390b356839093568390ab16839, 0xabda8390ab988390ab588390b3d6839, 0x73149390aad49390a2d4939062d4939, 0xac149390a4149390ab149390a314939, 0xab169390a31693909b1693906b16939, 0xabd69390a3d69390a35693907b56939, 0xab989390a3989390ab589390a358939, 0xa41e93909c1e9390a3da9390ac98939, 0xab14941073149410aad4941062d4941, 0xb5149410ac149410b3949410ab94941, 0xb3569410ab569410b3169410ab16941, 0xab989410b3589410ab589410abd6941, 0xac1c9410b4da9410b3da9410b398941, 0x41082000390820ac1e9410b41c941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x5c082000540820004c08200063882, 0x6d08200065082000648820006c082, 0x4a102000421020003a1020006e082, 0x6a102000621020005a10200052102, 0x4c102000639020005b90200053902, 0x65102000649020005c10200054102, 0x4b2020003b2020006e1020006d102, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a020004ba02, 0x64a020006c2020005c2020004c202, 0x4bb020006e2020006d20200065202, 0x4c30200063b020005bb0200053b02, 0x64b020006c3020005c30200054302, 0x4c3820006e3020006d30200065302, 0x6538200064b820005c38200054382, 0x4990a0004190a0006e5020006d402, 0x6990a0006190a0005990a0005190a, 0x6c10a0005c10a0005410a0004c10a, 0x6e10a0006d10a0006510a0006490a, 0x5a98a0005298a0004a98a0004298a, 0x5398a0004b98a0006a98a0006298a, 0x5c18a0004c18a0006398a0005b98a, 0x6d18a0006518a0006498a0006c18a, 0x4c28a00063a8a0005ba8a0006e18a, 0x64a8a0006c28a0005c28a0005428a, 0x4c38a0006e28a0006d28a0006528a, 0x6538a00064b8a0005c38a0005438a, 0x5b992000539920006e50a0006d40a, 0x5c192000541920004c19200063992, 0x6d19200065192000649920006c192, 0x542120004c2120005ba120006e192, 0x6521200064a120006c2120005c212, 0x543920004c3920006e2120006d212, 0x6d4120006539200064b920005c392, 0x5ba9a00053a9a0004ba9a0006e512, 0x6c29a0005c29a0004c29a00063a9a, 0x6e29a0006d29a0006529a00064a9a, 0x64b9a0005c39a0005439a0004c39a, 0x5bb220006e51a0006d41a0006539a, 0x6c3220005c3220004c32200063b22, 0x4c3a20006e3220006d32200064b22, 0x653a200064ba20005c3a2000543a2, 0x53b2a0004bb2a0006e5220006d422, 0x5c32a0004c32a00063b2a0005bb2a, 0x6d32a0006532a00064b2a0006c32a, 0x5c3aa000543aa0004c3aa0006e32a, 0x6e52a0006d42a000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x1140006e5320006d432000653b2, 0x1640000014c0000013c00000124, 0x18c000001840000017c00000174, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0xcd400000204000001f4000001dc, 0xd2c00000d1400000cfc00000cec, 0xd8400000d7c00000d6400000d44, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10bc000010b4000010a40000108c, 0x15e000010e4000010d4]
private def sub_c_0_0 : List Nat := [0xcbae7d12b3d4480032eb9f6768900059ab2c79b2f000cbae7acb596001975cf59ab34005cfb38cb80032d65ccbcfd32d0014428951150f4440057daff5f8002c558d60abe800b736ec01dbdb7c00c0057daf95f962d7c, 0x6960ec4fad25c0001975cf09c2d96904e000d59abb584eab7c0032e5bcb7d7007d5bc002cf5a4b4b67800512b4368ed359e000b35658f32084798590400144ad159d00144ad0d9c000b2d66d12b41448002cb59b44acfd12, 0x5dab796faef09cbbc002ed65ad65ad3275dc22d77800b9ebc1788b75dc002e7aed5dcbbc6faed001672ce904b3cc66d3b34000b797031900144965acd65d73d9a319b616c6d95b3b696d6db5b7b45696d4dab5bf6b2dc04e, 0x5c41f5a3000a24b36d09bf2bcba19a00065ecd17790464ed15a330b450cbc00346690d180059c68acb56eb48696d5998331382d20002ed116d58005cf5d6d2c0034768ab75a28005bccb99681a380b756e80059647993800, 0x5e0bc5690df0a6b46d180065d73d8d33511c06d6781b000cbae7a7617167d780a407eb46d000065d73d9bb1c03c24568d9f000d45a82526b0001aa3556aed50005cf65cbb56f03b13eb49ab80068c94820355696001972e1, 0xb54cd0df95eb5ace59e5aeb5e06c0d1055a4d196b08b5a224452323036001975cf694c447a305b4006c1e25259f67c470ba5a6d0c8301b00168c298ba000cbae78ba0a6b4570ae20fa14c0032eb9e2e829ad10a6001975cf, 0xb368932eb9f684df95e616cd03eacf1703804731a144d2daa01b67eb599bae61746b98eb592c84117ab031eed2c0031535a6b98c1ae000cb80fae15c41f56b000a24b356f2ed65d73dabb58b4368ad2da72096a17bb00, 0xb52001972dbb4c001972e2b48001a5da0b46002e7b2eb3e1f567ada11d680005cf65cb456e091b3e002892cd65d73ed0da2b4a6fd9a15e616d2d688bb1c02457831c5aa29052b5567e949a95a7208c0c84b092f83dd8c34b, 0x684b3c270b869b6c0005ab66eb985d27663a6b8b20f75eb6c0005125bcb35975cf5a1685aa2e06a4411290a05eeb3cdfb342bcce59fdab5a21f96b2d85b2cdd7317a1ec2e93b3155eac74b25ac0002445db1cb56002e7af0, 0xa24b7ad0b03b58d2d702f7208b8000512597686d134bb4abdd8f5a723d6b00051259acbae7da1b45695aa2d0b5969c822f76066fd9a15e672cfed82d11476ad8180065d73d76ade5c4069682d6b6094851ae62f8b642a07e, 0x3e1f9731632c8c60b28f35ae3cc002cd596b8196dac606d507990423cd3d858ba68a8a0e110766ebcd29107000b7976adf09cc75acb5a116bbad600059773d76ade5c0cb57bb1e64c47845adf5e0bc4273596b42dd81800, 0x636d542925366e0ec000b76b8d393b03f66e584002ed5bd73d9732d1e6cc56d88b5e0bc5690df076b459c01f0fab996d1612c8c545bb5c69c9d81fb371e600176ade65d73d65acd65a7e9982da116bc178ad21be0ed68b38, 0x4ec3cc1db5903e584002edb9ecb965adc65ac759c08b5e0bc56908c1be07d6d2e60fc5845bb5c23c2e16601f000d34d703d140c717ab4e1ee48181161000bb5975cf5bc3cd6e32d662b6c45af05e2b481db3803e585a68a0, 0x3e00176ade65c1385d3424507156e31c5ac9499e8f3000bb56f32e20ec0d7033967eb759e3492c207c2734244eb59a003b5b8b30fd8515b40ec0032eb9ebb5688e05e0cb6cf88b64c0ec0032db583cc1d81f03e001ab8ba, 0x5b6cc0fd31c07acf4e11c16945940051259b684df95e67ed298b9ad5c889d9ba532f8c919280f2c20028908e660c92d09bf144cfc798005db73d9703b20ec0d7032d6a83cd8eb4f03e22d782f1140d359d0b8384b316d01d, 0xb9ecb968adc11acc1810005bccbae7b4603459567b021e6c996bb33082cdd8e1c3040d28b2800a24b36d08f337e579740f3000cbae7acf5b4cc4fd08c638b401fb5567c94ce0b3d6040016f32e68c0683e87e5aeb3079961, 0x628c5c289ad6243cc005cf5bccb8b2ad11be38171acc6043cc0d2e1668c999983e020c90be88d62eb547b010000c0879b3e6663cc005cf65cb446f8f364c0405097d648c5c468f65aacf800512b42cdd8e163020b9408000, 0x59ab68df95e668cfd858a2170c68798000fa1f81eacc5b023979b1a23e2e1ad83d00173d9731360c594082cf1e6415982dc3f4cc408000b9ecb9668102cab457b15e6685858b89120ab55820f620a00166b265ae0f9a9179, 0x65ac0c8383b03eb759c04e1740401eb303f67098e33d4a4040002ed11657d7383d000bb5975cf60cc4c0808b380bc178ae75d637cb22d16380f56baf7082040005cf65c37d6883d1e6230472cc6681056db5507e0f40032e, 0x66e2e0e2b39076001970105ee7ed6e346080c705d03f68670879b395b6152d02cc20a000e11c16943cc000ba4ec9d5ae03f00173d76aef65a07c823305d622c1d8005964108f34503e07c0031e6727080f8005dab79aa2e0, 0x76b742810503eb717b9fb03e001abb465ac1019d905000bb5975cf076cb4083545b4cc045af05e2b486f8a05a2c696b0400a0cdc280005dacbae7b2d020d501daf720ab699808b5e0bc5690df140b458d0400fc1416631c, 0x76b44205a16aed62d15a5b4e411805a8b556b6d75af5ee6fcaf33c034c447a305694c8d8e2f507a2e81f920654d0d9580f01e002e7b2ea2407ed0b54020d5dac5a2b4b69c822f737ece59a01b5a028ed583b000cb8082ef, 0xb45696d39045ee03cfd81b5c40ed688406016a2d55adb5d6bcdf95e678069888f460ad297db2a07e47d9bb2b386140005cf65cbb56f35402007c0dae2076b442035709c2e9a6050000b356f2eda2573d9735402007c0dae2, 0x144966aed5bccbae7b54020d5dac01fb436880dda55a0b8ad3da82096a97bb00b5a6fcaf5ae6796bc0d34a6220ed6880f3f61401e964642b985022759eb903f17a5b203c002cd5bcbb6e7b2ea241400fda16a8041abb58, 0x5b82959a161000cbd662d7b47692d303b20e3cce11c12bed241d8005bc068af80065eb5d665a311c141722d92c441c0016011cb902800065acc1ab5a9020c685c2ee03e0ec0035c6b606c0f8005bcbb42701b00003c51010, 0x2cac68b28005db73d9700f2c47ecb29c04ea7159bb09082b4448b3465acc0459645d45880032eb9ec68e02e86162e028acf4ea00007acd2bc5e58f9c000173d9700f07cb3d6d0a266859400161638588005cf65c03c20ad1, 0x7c709678a2668b702a35c2401497a2d01185840000fb9ecb976a5207cb3c500a25e2b419a32d5b422cfdb026382e82a0526b87080000f59acbae79653f6584b103f174d359ab57384d44bcae86176ac2a2d1380000b103f, 0x5b89d8005cf65cb453a8002ca0783f1c0b4c7092908c03c001972da4a4002e7b2e59e708005cf65cb40e000065e89d662d7b4767ed22d8b4cb58841c35ea5882033d2ca00007a532c4002e7b2e01e5885d1653f65857a9c0, 0xb3eb616cda65ac1419835607b6a5860101eabcd6700065eb396bda35e0000b08204ea9d9700905d6cc0fd2ef000d25a52dd2ca000b296103c9d53b2e0386bac0f0005daccd9908b5d6002d4adc1beb80005cf5e2b700032e, 0x1741502935c2ca0000784120e00197b2d03c595142ef59cb316baddb4767ce2da4b4c41d98356b520419ab3d07e1018e01e000cbd77ad738ab396659f5e8d1990162080d496700059a03cbcaf4000cbd77ad7450cb5672f0, 0x4ec6fd7780003d6713b00003c0ed2900059a5781d80065a0ec0f3304a4d583f2e04ea0780001e0767e93b07e59c708b288c3800780000f38ab380004166ec716b020386d28e28000765840f2ebb4cb813a9072cacdc0f000, 0x6720016bb20076c98002d75986fed5b0b640000078a563e0018a05163c00197acc60ccd58901d5e8ba18a0006a4d41abb1200003c1f306000cbd6bb03000079a5b02000cb970ae100173d972d25a4001292ef616c000001e, 0xb5437c0db3f384ce1a00512136bd8b30901a034002cb59a034068005bcbb6d7340000b7976dad67e000a694e6085380033eb3ccf80001e4ed6759f00065e9d5700ba07ec699cb065aa709698101be53571b3c0007e84832a, 0x63e7099307e60c585a29fa6382e81f8bb69acb1abb56646d3c0032f6780353ab06634b402881f68a001975cf11eb4027acf5a63808fae35a00019f32f4eab816ab1c2c4c7c5231a5e6c91a914d29cd597a5a7b50b8d82b29, 0x7997b5b2c76800051265d73ed0ad15ccb58e1b4a37e0816bb5b000cbd68358000b4970da4604c0da92eb69e07d8a04f6a800181ad25c2bad8f34f6a4001a7a750fcb38e103f2ca040e031a118d3c0001e65e9d9700e0, 0x66823ad60004ec0781d9bf616238080b86342380001e65e9d5a30ba07eca98e840b465859a34b11c7eed32d8384bd47b1205cccac0e050b4600166ad72bcd2d6cda6000cbc5d2d7658152d180007e2dd8e2e93f4d62d00b7, 0x64b6cc0027603ccbd8d16264d6980631c6b658c060004ec07997b1a2c4c996b88eb52d2ce00ba654032d8b5bb640300003f1746b8b25b20009d99781e64c9d56bb4b5b16997ab231ecd5d733385ad6c4002ed0180300001e, 0x642cc99a34bb562e168acf5c81f8bd2d907a001972da5b61443ead7b3eb316d00003ccbd3b2d711c70ad4da6634589932750196cc5d32a6ad6c6d92e6038b59a180c000c68b11c2b52cdc0e2d65c8d0cbd01b650d31ab357, 0xb5d6bc7a30523eb4c1f04f038b5d662d937e289a52e43865e99103d000b2c1fb1c66e7119c3576b4d71a211e44e70d8dada07abfd8210807a0016680fa24bb56f32eb9e0fd8e337388d1da8979b45696d45aab5b6bad783d, 0x6a2cc2d0da2b4b69ed45aab5b6b8bc83f66ecccdfb34696c2ed5ad45a247d6b2fb614d28842ffb5e3d02780059acbae7d125dab780783f66ec70e2338614d5da897907abb8458905e4c8596ad1b4368ad2da7b50412d55ad, 0x1e6d08af8500000793b1bf668586d1a7568cc742031c66e7ed6b00c09ed29959c309e0028932eb9e03c1eb30b42c75abb51b45696d390407ecdd8e04f386b4168ad638ad296b9bf09e0016680fa24b7976b2eb9e0f58eb57, 0x38406c2811e66ed316b01c6aecf5723252f413c0032f4ec0782803b37ec2cb0da6696cd13ab46b46588202f664a5f2d8309144cf48f00045089da50a2000cbc0f04f0376b0e1161b4ccd13ab46b476818e162080c902801c, 0x5d64816a9fa120ca85c800174cb1ae090240b54e280065e0796e1c0696bad6bace2ca7100032f5fa5e40032f5c64780027509e141675b20a00019781e6b61400032f4eb68c27ad7666b382780003ccbed1a752c36b027da6, 0x7ece56aad769eb8ce2b3c6ae29191b516acbd1742e92c03d983ad9450b68003095cc2ec5d03f6b2c9d661615b8bac5cb1d654d5c52351676bd1742e92c0c1c0e9c15c2d10afad90002ec5d03f6b2c9d660542c22e56e2e3, 0x5ca8a07ab0764a0016ab1c21228990b210005897db3d642000838a44eabec00337612bd8be97d00003cbe97d00007997b34598cdd849074eab806faeb5c6ba47b1635aabd8000ba5b4c756d80065e078e22e0380d2d758ba, 0xc18e101007e2e8b0b15654ba98c3165d65802a33c5d40000797b6540017430316ebad99ae05d49d4b20205cc2dc000b764e2dc003030a0b806f89023c5e592b27000cbd6baeb69ec50e10df388b6cbeb213f470d69aec, 0x66e38083a756b4000b101f600c0d831c2020cad7a3476a6281759c423c9d4e2b1c3f4c9dac32b0016a56e0a06a6001a8b536aed1c00300606c18e101003e589740b7638bd57512062c4787b8df5cc9d41032b000cbd82b16, 0x68ed4d759fa0a0c9dac0b7000b382a2dc000cac292d4000c0181b125e8c2c0fda95b8b81772274ea13d8d1070a4080462d45cc48169052000cdd7adb25a4002d4ad25dcd699a8a244e001138a245057da48a20016b18197d, 0xd52d4ae05a96b13ab0320eb702a337638288102ee170cd6cf800b3ec497a30b5d02e05c000020cacb159f5d0d1d7a59f000079a983f2c4cdd8e0b8140cd1762eb38767c002eb16ed4d8daee000c0d831c20205885baf4, 0x6749d4afae009c29175b1c3f470d683445a000176ade09c2ead684e000d5c5234cb5a00197b055fabad6bace4ea2418e2d5b4a536d28002c4bed80da5000c0175b031740fed132c634d5d7db563f4c8ed18001740fda6da2, 0x606bada7b125e8ba1ad5a5642b4193af6000cbd660204ea37d71ae0450b41abb3d5ecb5446890648b400014d212c057b00065e0799a2cc07ed417a2d05ec8a19d33d2beb400003f5a0cdc83afb4eab816800065e0fd14020, 0xc66d3b19000cfad3da7000c02d7303b60002cfb2bb46d42d7000b3e58575aceb4ac497b2f4384ce9a29fa2c0b5590b181eec25a80005c8ce99d0003845858301d648c4985af467400181da9384bad8f34f648001aa5ac, 0x6b1740005ac606bada781f65768d13b125d0bd1ac0002c289d75ace4eb695ad228642cd446b5844e00157abf51749adc000adb5c13c5b700167c5fdb6000bb45f8bf000d502e5b5000b782e05c0016c2d3db4000c652eda7, 0x174b69a75d900167cb0aeb6a05898e3373877600032b2c57585c9616382deeb8004eccbc0f326bac0006f9c45ed6896d2f6000c0eea34fbaa002cfaebba8002e91c2ba6002e8dacba400181dd0ba2002cf9610fcbace12dc, 0x648bdaef80003ccd19a00065eb32ef000607751a7b06656c92ecdda170ba2ee32a60f7740059fbb77700032fbb776c001c2020281662e32c241975ad338376c003546937680034a69257da4800b3f7413aaf6bae37d9b5d8, 0x57b7a00051aa50a86f3800b73362f30009d135544de5000bb4680d0000b783686d000aad56561bc8002e9de3bc6002f1208bc60013b208410002f0161bc29d6f1000bbd7598fde1001756eeddfbc0002cfdde669742d7275, 0xb95f03c8d817ede6de00065d73dbcb79000bb46c0d8000b783c8790016eade5ba0013a26ad7fb00a36f4dea001582f4d26560abea85e9000b055fd93b28a72f4800558aae78ce8bc979556de6aa09f2945e7508a7ac8d94, 0x3ccbd3b162384b918301c64c9d40e00065eb60f800065e07ad31cc001446be2ac557582f206db796a5701ccb589d581adc6561482900065eb813ada9b58b5c8385c0f2ccd7e3323e0731db9e55eac709005403e73000511, 0x4a60016f00f4a6d0d8381a2f6ced74b572f4d38bd800656145a90a26480405011e6a642084ae5b4a5e81fb07212000b1161668c0ad61ccbac7c02897a018070fdae65ea3d82880003ccbcb103f66e7080e0512f569828800, 0xb3c2e81fb59208b81ab8a46a36a2d533f6816bd792ff6085397f356240d705dad959837d831c229c0005d03f6b2d208233869a57d70da460cd2d6ba53000b801f8ba65ab75a1b56660cc5298f3688cb05c8f3000cc1989c1, 0x1c594e2ad901c0016680e01c001732e06125381e03c0002e81fb5963ace1a6add2bf6717090460c0681e0005db44966ade65d73c45b2db42b5d661bf2bcc2d8701a5c41f41e2d16aa2405d8a5638068003485ccc2479d9d, 0x348dc40e80001cc34070006122e81fb595ccd20799044a6d5c523515e8c80b0aeb672c8c0735660ccb19a8bb03aba0070005ccc2479a53148d5c5d03f690d64823515e8c80b0aeb672c8c1e1c25c237c7015f380b8d74b0a, 0x334691b88a5000c318995f036d10520001700f18331e44e07c458003856b181ae10409d5700e05d76956832116e70cb1b08078001aa5d72c4d3c8f1c41b03403c86d1740fd7533c5b4ce59c34e5ea424bd9c16103d80719a, 0x6a96b1818bb5c09d483ad45b8151ad31c040289770b866a2ec00354b58c0d562abac1790680d85d6d3dac31e5b89d46faf623d75c0eb5ab4ac845132711a70c5c08b5a6c21110f57f0291090a561e2ec003541b03403c86d, 0xb5213dab2e660569177a52684ca4af964622410005ab63e3cc00302380cd0288e01e628ed58a3000c08b09f039813d730f62f8bd59bdb21e6001815a42c27c0e65ac6682899aae407e3d5799fb638c7d3aad6080cf470000, 0x5d7695a29fa2c0b5590b181eec243e8006a96a46c0d03841e43687e0fb779819f060028c798e066e4102001b69ad388f9076024e8a2b650fa002d65a9668c007984f6acc08b09f0398be0fdaf96383d8b13091c041c005ac, 0xb527083f03f6283dc3f0001ee585a7aeb1ee001aa03f174c0ef080c4ea13cfdb56b62588205a21ee001aa0bb3841e6f22ac5575803687d2c4cad8331c648732eb1f460568027bc63ca1f8001c2b52c497a07d4eb784b0b3a, 0xb00a36f49c50005f2b8d6e55c5f000160514ab8b297c0015c294abbbce5940056dadeaecb00006a8ab155cf19d1792f4003af96faf55ba0a544d43cfb0fc2eea82b3a5179d622c2b28538002b1a5179d622c2b282ec000bb, 0xfc002e1dc6b88b1000160af97226e50b50ea926d59b51b3d2bfab655d5c1138009e9391530bb0017903f0bb0fc0015e2bbae688800571adcab8fa0009e2716f2db9bcd4b688a874f944eb8d6e4f0714004e89ab5f0be57f, 0x9d1356f214e38b50af2d7cbd47d0b02aeae08893cd28bcea7ac887e51b36ae42c4b85702dd052a26148002ac9d17915594e38b50af2d7cbd47d03f16055d5c11152853d79ec8cf14f3356b04f91776eaba5c052370913ac4, 0x28ad9513800277582b093a0fc002cfb190fd779819ccbc23dd812525dec0051a750fa7c0a716238acded501c5accfc7ab1168041c52daf0fa0019f5a838a001893472c45380059f384585833240fb68c3f0006a8ab155cf1, 0xb8b602900065d73dbaad8000bb462ad4000b78322d000167daa5601a01b6be5ea0f23603edac6b0c0d75adc69e9d58f0df5ed75c8f16203acdd8e5a514423448327386b4c45ae51ea534520a561e57da081b63ad5d7f87e, 0x5c40014d052510ab155d60bc956513d199a49e693283502b76c9ae1000aad564e8ac2a0d4e5945ba001474f6530a5954d9b44e002cfb54556ab2f24d59d13c42929a52089ef2db9a8150e6b5115a0b5143cf652ea62878bf, 0xdab8d774d29caba5474f65dc0014d052510ab155d60bc8bba7b28f52160a7ba8e5254653cd2653ca06c42dd5dc0014d297530ba68ca79a4ca0d40d8db26a717700052ea594c59b5d2002cfb5417e171712e3000b5168374, 0xa4ca0d445e4ac034036aadadb5c03a8d55f94fd4e593503396f4a8e9eca5954aa6af3435575b79fcbf80059f6a8b516837b5f8001768d51aa0016f0750ea0014d2e15136e6a1d115dcbb800354b3e149445e4558aaeb00d0, 0xb3e149445e4558aaeb00d00dabba8e5234f6a66932835fd565474f652caa6ccd9b5695b6b80751aabf29fa9cb26a055fd0d6196dd574fe5dc001852a9aaf5695630c0015eebcaca614001aa59f0a4ab155aeea46a668e27b, 0x3c11823000b782b857000cbae7b7c5fc00154abab1abb800052510ab155d60bc8bb970d1ca469ed4cd26a5ea0e9da9cb28a0672a8e57f3d94b2a954d666cdd0daf2ad2dbd709fcab9708005dca6970d40512b8400354, 0x7ecf16d3273ecd39e4a4d04c75636320000078ea9d500167d8cb58b58c0d75adc4eabd8b134f1be478e05d76b4c7046b27386b4c5c33629a5252682683ec358c0004ed6e4880fa40095e4230d000b2c7d0fa000b2c88110, 0xaec80e105dbbcc0ce65e11ee9d427b563d8c719496208006c70338612054d6bed5c8044088006a978427b03604732f22ac55758036da03ca7b1e19ec00167d445e6b58d6181aeb0461756e34f4ea37d7b5d73805898c0ba, 0x3e095ca73562c4101173291c0c980db09980ce07b11f02abe580bed2743e1af2f90009d87c0f8000b2c7c0f80016899a161018d34fd81b652c980000f45c8b80059f6a8aac29283559582f229cb28a0672a9ea50a227b2b1, 0x16a0825f011000bb44e020001690e001f606c906fa755b815175b1b6b4d4c100a2170cd40f8002c2d4195b06460c918c31800003d18230000c66cfb54a2814af22ac5575806806dbbcc0ce65e13d83dd813001469d427b1c, 0x35a055723f64482d4002ed17a2700035463367d4f5280a4a227b2b29ee18d562abac179152597506a72ca281a29395588d00da0457c9615d6d3d8c0ba07ec50e135864e95d6e27517237d7b01f5b6b68b12300c0d5991b76, 0xbac80e1011000c66cfa81a28a22f3161630bac5d03f1eec50e135864e95d6e2756782e46faf610007d6d162460ef2601d504d19440000b3ed514f528bbcc0ce65e13d82387baef4ea13d8e3496ac588203291c006d84b38, 0xc66cfb540a577981de13d83dd813001462013a84f6387012bb5610810194c760362ada709c000078e588000167daa2ac557582f229ea50149444f65653dd52597506a72ca281a29395588d00dadec318111382d440057, 0x167d8ca88bcc5841185d5d6709a7b585b89d46faf623c58aeb86316ad698e08d64e70d698b866c534a4a4d71ec345ea3884c174002cb2602f40059f2c2badac2dc4ea37da783f678b6d939f6108f085a8006a818d90063, 0xb3e58575b4f503451440ba07ec50e135864e95d6e2d54eacf06faf6bae7d8e011e5b6b685c1624602126017b49b76e362e504c5b07b3b67304c0a780003c4c09800059a53c98000210c219b2ec2f48a1838b800015c2e85d, 0xa289dd7f2b39caac691d9aaf00444e1615d6d3c2e94fb4ad4167162656c193ab1c66ec906fdd711a70c5132723cb4d72b491163d50f0a47ee8a10936461e3b17609c000340cd3705d80013b0fb450001658fb1f60018cb54, 0x167daa3192c2bada7a81a28a202e94f6a0b38b132b60c8c13ab1c66ec912ba731bf75c469c397e47969b4966c8e0a694949ac360f85d000d52cfde45594702928353d4a155d60538bb9444f65653dd525971a01b6ca281, 0x8d87540880001e944a7800aec18ebb8b5000b15635810c6002cf9615d6d3d40d140babe41f94f62815ce106316a1740059f632d50b0aeb6a0b38b132b4eac719ba574e775ce1b491d889a53af90009d9132260009d9000ec, 0x4ae9ce3d811000078fb85d000d518cd9f558aaeb05e453d4a0292889ecaca7baa4b2ea0d4e594503452f30d00da58575b4f0badec08b1816a2e81fb14384d6193a575b89d59e0df5ed75cfb1c05b45891814f98093413474, 0x308c60fb8000b81b4680bf6d4c600007e16ad78fb800a22270950b500144e8a12b138001aa59f632aac29283559582f229cb28a0672a9ea50a228e2ee9ecac6918751aa9e28a2b29eea92cb89c023779819ec1eec004005d, 0x64e1516aa751bebdaeb91e5b42e17534e2f776d728f601c668c23183ee001aa59f2c2bada785c17e34036da56a0b38b132b60c9d58e33764837eeb88d12070c5132723cb4d7288b1ea534521f75fed5d8e81b68257d8799a, 0xbbcc0ce65e11eec09800a33d09d4279f04d2539ab246641680f2bc3658002cfb5460028c2e0bf1a01b58e3292c41000dccb69c47c83b012544e9af32000003d23246000078f41e8000d52cf9615d6d3cfb8ba07ec50e1358, 0x4a4c00519e84ea13c379c03e09a4a73566ec715230c31af6a99033f3f7680f2b40018c6e3691f2da41d8c3adb5e604c39a67ce004002cd30e61c002cd2da5b4002ed1ae35c002de0de1bc0035463367eb8de4558aaeb006d, 0xb5ecde5d01c5ac5acd6b1188061008800632d52cf8525594713daaba46a2170cdcbcd792b00d00da00697d26506a7a9dd2853965140ce55dd3d958ab30235c53bce9a294185f85c569635525783ef779819ccbc2cb07bb02, 0xb6e2fc2e2773ef77981de11eec09800a34ea13cf8356022c719496208006d9334e23e41d8092a274d7861800b3ec6581b00146538e2daa67ed01811f0bc29d577a52bbc3dc471cc5107eed000c6369652f11f5e641cb1230, 0x510585815ac60028c799cc3e09d427b5634c7eed000c6369652f11f5e658918337974070b59ad30b100b58006a8bbda4961398c0051dac510c719496208006c7032669cc252ca5e35ab9104a019466980059f6a89ec6806d, 0x7e3dd8a5de66870975b5864eb713ab3c1bebdaeb9cd3b0b68b12308cad391d09c00167e8a2882d77799a3505d658995b06460b398e3376489d4468b711e70d6991e66c5344e1334750484e000b3e5ad81aeb69e5ac0059f, 0x9743845532c22839d1442822800165acd1ce39c0032f7a6cb0002cb59a384708006a967c6a8750da2e81f8f76297799a1c25d6d6193adc5aa9d46faf6bae4796d0b85d4d38bdddb5ca3d8071a15d8c800059f5114504e0ba, 0x274d9198800b3ed51803341e613dab2752c2c08f81cc1476818e3292c41000db2669c9788fc765e676198000b3ec65aa288606bada834f59c58995b064609d58e33764895c6fdd711a70d9391e5a6d259b14d2663b11d412, 0xadb5c03a8d55fcc808a16166894ad63001463cc401cc2d67092b94e09e8b9ab330644c6dabb312c4c719b9fb3ca0700646631e978b6cba746094008006a967d803341e613dab1616047c1900d50ea34036b2623e41d80940, 0xb3ec019a0f309ed58b0b023e028d44322636d5d9325923ebccfd9ce8ec8e40030066858544162460c725d1fb4b2030eb80001e8e4b580003c75c128006a8c66cf852510b866e5e4558aaeb00d00db47291a7b00230c4e277, 0xac17911127ba5179ea829ead89e6c8a7fa287dd980006a967c368751aa685762ec0014c297a7b5775411d80001e8ed1c8006a8c65445e62c2c0977dac60028c129cc3e0d252e94e2d675c7030935ab911c906382bcceb800, 0xbccab155d60bc875d81aeb6a0d3d67162656c1918275638cdd9225d1bf75c468903862899391e5a6b952c88b1eb2e8522392d6d45abb1d036d04afb0f476bb198526ae0a0d4f53a538b76b62814ef450fbb33000149562ab, 0x558aaeb05e49b800544b331740fc7bb14bbccd0e12eb6b0c9d6e2d54ea37d7b5d723cb685c162460ba9a717bbb6b95a48f6410808074914728ed76330a4d5c141a9ea74a716ed6c5029de8a1f70020018cd9f6a8149444dc, 0x510b86f32ab5597928e55051356558cf6552a995c598b36a459a800ae14a6b4a83ad96513ba81a2345171b33000d52cf852bc8ab155d601a01b51127ba5179ea829ea535b13cd914ff4468a2e3476001aa59f0a4a2170de6, 0xa647dc61dde60748c7b9d7674001aa59f5c20051dd700a5791562abac034036a7755b4459d2e367a001562abab35c0292775117928a2ddad349af389ca32ac67b2a9574ae2cdb3a000149562abac0a0d40addb26b7400052, 0x7ee291092ec61ed140032b2c575d3ab46692bbd818b70a8c71a18000a49ed562abac1792b6d664eeb76889f7a28cf8002b19ecaa55d2b8b36cf400354b3e00570852bc8ab155d601a01b51dd7066779d9aa7755acf688b3a, 0xacc41d80a775ba4ea88d1417e1709535e67c002cfaac557582f23035d6cf9903502c4c719b9c367c002cfb54bc8149442ac5575659ed601a0d2577b035d6cf9900d56a0b38b132b6869d58e337648cd9840df144878bd163, 0x1ee9d427d3f0ecd59419eca4d644d327fa234506187600167eef3031ee75da2800b3ed51562abab21493da88bc95806806dbcea719eb4567c5859a30260028c798f73e09d4278766ac7b194b1c0365882034e64ccc48fd6d, 0xbae358469c3144c9c8f2d35cad259b2591163d50421e9742901416b2d8d444abf36da848cd30f43c0017689512a00007828050000292ac557582f25113ef4504e2dda4c69800354b3eaae8c8524f6ab2b05e4bbcc0ef0b45, 0x1861d8005e4552a9ac521e00167d9f2ac5575642927b511792b00d067b4643b16134c9deb6d4764087a9f9145074983b00063367daa05268a58575b4f51179af22ac5575806806d6a0b38b132b60c8c13ab1c66ec912e8df, 0xac034156b3a4f75b43a86d1aabf9902e1bcca26918c3228585801ef1007b12ba6d8f430c0001e3de7bc0051113830c61800a7ea0d5ed9168c0002927b510ab155d60bc95659f076a50a7a9359143d3d961594a7a9fe8889c, 0x55d3fadbd14228585a85d85d658995b06460d0da4b4f59cc71922574dacd93a88d11f2f526ad323c8d0a494d61b07c3b000632ce8292886067b1801ef10095d36c7a228001aa59f632149442b39ed79154abab36ae1562ab, 0xbc81da8e335512d16945e7ab2a7ac8d3c43d3d961594a7a9fe8889c3ee1d80059f6a8c659d0010a4a2170de6558aaeb05e44f61d944aada475b59007568ca86f3a9c5676427b2bd552a995d593b36ae061d26503396f4d79, 0x64e1516aa7567837c5caf639a4796d0b82c48c11cc6569cce0bd9b3bb7245a4a0234c000da9145b77999ba0c3660000f27636645000354632d42ec32b686d252ea7041023e578c30009d91188f000149442e1bccab155d60, 0x5b42e0b1230473195a73382f66ceedc91692808d98006a967c3a8d55f86d40059f6a81d8292885c3799562abac17928e55066aa25a2d28bcf564b0a9e5d76450f34f9ecb0aca27fa227de8a27934d498618ba07ec50e1358, 0x34c9ecdad6d55acf8d9a77002001aa59fbc8ab155d601a01b688ae33666cc0059f6a945029288bccaad565595bb6450f5269ec27291d1968aac4b0d285d6b09a7d941862e81fb14384d61938545aa9d59e0df172bd8e691e, 0x6ac6cc703372081000db2669c47c83b012744a9af1ec000c65800a329c716d533f6816b177a522c4cdc0e2d61eac44839a6b5e6cc00354b3e668c231834c00289d100b81d800354b3e14af22ac5575806806d5c20059d076, 0x12058c523575d8c758781b2bed05000003ee881002000009d90022e90c800002764408800031960028cf78804ae9b4a722e3ef1612480001e924fb800b3ed506806da2344c3b0bf3ef779819ccbc23dd813001469d4279f0]
private def sub_c_0_1 : List Nat := [0x6a09d58184060028d670e0a384113b81badb5c1a73315ba0018cdb960028c128804ae974a716b45d1596700063367daa5b95134713bd6dae0c8124b035d7742d7350bb09d5922574da58aebb4966cc21ad2006385e851351, 0x167d6eb2b2c43dc0831c66e709921fb122071832525deb38062753994701ead635a9dc0db11adb5c189aec5c2000b0dd663813cfd83d07a002cfaddbbe3dda83376063816e800b3eb76ef3505f76896e800b3ed507bb1f, 0x23d7658f2bf49b3d02a2516382356994d29252e132cf00003d28a5100094128d9a4a2002cfb03649766e82755ec37d75b3c5b60f8fb0540a8000b12503f11d02a00001ecbae783e0a8b3d688a0120bc41f000b296493fafb, 0x49c9380051ca469deb85644fd3d9472b29b9402dbb180016155fdb95e366948d1c4ef5c2b227e9ed429595b7a00bc4002bf9e8b3d6751ca469dd49d70ac93693f5b79ed401592f100167d81dd04eb6b9922f62c4bada78df, 0x52253ecbaa4b321518e08d5a6534a494b84ccd40058d548b3ecd318000afe7a5b9ac09fec2af1548c616729160766ed731f5e2002cfb03ba09d575b4f648c786faf623c589275d94a01518e08d5a6524a694b84cc7c0000f, 0x2c4c719b9fbb400700631b35a6a4d62744e3154d6000b3ec0d75dd0b5cd42ec34f4eac918f162bae53d9b0df6389348f08d5a6534a494b84cce80059f5f6afe7a5b959cc0d75dd0b5cd3d3ab2463c37d7b5d923c58926b18, 0x1d88992691e11ac9e43cce5a65a08d94d8530987811b000b2d668f01e00018cb001462002ea574e65391724f8b29d00000f49e93c00354640ce8b0b001477853a9ac1c0cdc82040036cc5a71ac000586f09cc60028ed6334, 0x5f6a79562abac1792acabf9e82ed78b35a3948d3bd6dae046ec6b185496b2cd5785261f66d500b6e6b00032035846ecbd9954846c0059f632d513a3035d7742d7350bb0be5a7a75648c792ba732c575ca7b4966cc206fb1c, 0xac1792dcdba401564d629ca7564292a7fb274ed5face5353d05db035d6bc6c45d0b5cd3d622a44eac918f0df5ed7648f16249abe6b811bb369419f3205a6c70fd11b000534a494b84ccf8005bfb82be4004dab90bc400052, 0x11a241938a2610b4c4597a29a2917630f2bed040db1d6aebfc3f1406c8d1c005260a4ab155d60bc95c2b4a77542a728e53a5346b0005b9b75496b6a9c4eebe6c8d1cb869fd62291b9163403aa400e002cfa9e002149562ab, 0x54ca2abdd98522d20000525634a14f2c2b236513f9ac00144689ae3236002f22ac557580290013d8b856e91b00e6b1a3807000d1d9034700167daa0d50eb77ae8275656cd1920df23d75eecaeb63c5886806d638cdeec5a5, 0x4fad20005e6558aaeb05e454379d4e2b1b213dae1aa9570a46cdb5200167daa5e4558aaeb006d1a0b8eac9b5ada1488da77aa1472dc9ac6909f69428653d652c8d2650970e692915176367a292527425a4000bc93da7f2a9, 0x638f219e1f66e0002cfb19b723013a84f103742ef303128c00518254ae974a74562d6d700000f128250004f49a2afd60a9f53b565ac800b215a13fb5500167daa2ac557566f25600da340dad6d0a446d3bd50a38d22f3b52, 0xa49fec92bf6b22ee7ed85514a46bda92a156693eb5c5c41582f2fc4eb7842db7c65768da805b00167d3ade12c2bada7b2463c37d7b11e2c575d273705b77618e33611a9456994929a52e1337c00167d3ade12c2bac48088, 0x61e668c736d4ba002cfb54633784b0aeb5356e5a85d82c4cad83343692cd98431c64895d2ea081d85e8469da908f00b615974a9740001e2b2564002cd2b2564005c3b0ad6400354b3ea7af22ac557580368d05c75648ddb9, 0x6e04aedc737dec20b89b72f4e95deb7c0240000f1536f8001669532a60016f03706e002cfb54ba09d4b0aeb5581493bd1cb72b416a5e45575806806d6a17612e96265775da4b36610c719bb24410280bd163144fd052212, 0x5c417809275bc204800354b3e58575b4fba09d4295e4558aaeb006d1a06d6b6a77a38a6a9329e6ab542dcad00ac08d7e0bc1ac9745d03f678c519c9f6384b55ac0df5ec2e4e011e5b6b68b10b86ac221b834e670c8cbd859, 0x222ca58d57ea4a8057851422000303b5c9fec92bfa013d14531faf166d4908800179154aa6a1816c0059f6a8ab155d59bc9580368d036b5b42911b4ef472dcae3690a6a9329e6aaa702dd9457e2edaca91b1aa4a8535c, 0x2376e6dd05236b5b53bdbfa39542e0a89ab20482d888a4d5994d29c3596467b27fb8765148d8d5255e1455005173493e284a500480059f6a816d562abab3472f25600da3408d85253cd544429c110001675b96b2a4444088, 0xb73641aaa7f58970ec9a9157f6254957b5153f6e5dc9b942200059f6a8aad565e4ac01b46811b0a55c13bd50a396e6b4d26542a714d528b20d493e27fb8734948a8bb133d149293b3616c0059f6a9791562abac01b468001, 0xb22bed0f4f64ff70d48d8d5496682dcd25089f294088000a2d49cf40b6001aa59f00214af22ac5575806806d2376e6dd012ae09dedfd1cb82a25675596076b82da9e110a72b627fb24afe7a0bb63ed6548d9ab36a4809000, 0x557582f20b9b28afd26cf4176d6548d8d549669288546382356994d29252e130b900014967303b5d6e54f2ac557582f227fb24afe7a0bb63ed6548d9ab36a905c800556ab2f25603d814ab6a77aa1472dcd26acca694e1ac, 0x542a728e550b20d493fdc34f8a46695890b6a92cd8070014c94ca9aa8c2e4002ac557792b00520027b100559b736eab6a775f34704429e172d554e08800167c292ce6077413adae648bd8b12eb69e37c8f5d963d6e54f2ac, 0xf791562abac0004f65b9b741493baf9a39541672af606bae7a0bb69ead9a38126b2a46cd59b54804800052bc8a854f591ad89fc09000bc8ab155d600027b2dcdba0a4802acadd5c201c0908868e2e6b8532a5379d3baf9, 0x4ea7301ead635a06d88b135d82440032b3d8ade7a08868e04192274b31655521ac00167c09007bc8ab155d600027b2dc85259cc0d75b4f68f5c4444f4176ad85e291b2f665520d600166acdaa4178002b857155e2200059f, 0xbbe3dda8303bc2c0051ace1c09d68e3372081013b81b69ccc6b88889e8ad95b8bc024000038010a4ab155d60bc80486b51c358048001ac178246b888856d3d0d6000656589a3b20020c719b9c26487ec4881c60c9497780c, 0x27b2dc80702556544a49a38c0d75a77560d3c6b4f4bbeadc488bcae2ad80080000f791562abac0004f65b90a40486b277a3954157cf4176ad85e291b2f66552012000582b70d600167daa007bc8ab155d600027b029012, 0xb001f40380700167daa0d80f3791562abac034036dac6b0c0d75adc69e9d58f0df5ed75c8f16203acdd8e5a514423448327386b4c45ae51ea534520a561e57d093417f006c7fb1d6cad5c3f2ff00e002cf852558aaeb05e4, 0x35f0292ac557582f22afafeab83e8bbb58c0c7fa884f29ee6951c44e8ed984dc1fe000019ecb75702e14f456c2f2e1ab75234707f800ae088ab2d645422ec000d6af95c048aae5bb4467e5b702400000d7c558aaeb05e4, 0x1be5880e91e638cded2dd811a241938a2610b4c4597a29a29052b0f2bed040db1d6aebfc3f1456ca0040035400e004292ac557582f20d60243fea85714f66b190350607785800a31c09d59b90408006d98b4e00e0006b007, 0x650534b101b5ea241ad9ae2c83fc0005c0f24a8a2b5f0fc001aa0790a4002cf8d8024000b0de14ea01c00354b3f791562abac01b46805200200ebe007b7d6e8f62889f75f83c87d1b16b1ac3035d7742ecb4f4eb77d8f5d7, 0x7eb699c3272404256a960000d50bd92000167dab0ff000d52cf88c1180019785c0f22fc6c2d75d6d3d7d07e5fac16d28ba07ec507f9c23f4230e22755aab689034d170ba8bd9c16103d807184348dac4600003ccbd69b1a, 0x2c45808f2e52f2b6cd65d72f41f98e3371167e8dbad34005357fb5763a06da0a1e61e690c236b476001aa15f43c001aa0a4400001aa0a236e001aa07e0fc002cfb2535800181dd04eb75d95b24bb2282ea34f60d772ec0ba, 0x53ca98005b0607752eab24bbec7aec9624809294f2d33f47c4f147053c002d85d5bbec0d925d9140479252402c45349d946844a78005d34ba97400007476974005b0b6b6d809052607752eab24119742efb1ebb22807fa75, 0x142001928a1142001982e568e0019433000174d8d328650001928df6500013ab250007098d000ba6c158280000e58182800ba6bf57e8005ed77d7e800baa586f0a755ec00000d7c4bb602bfd7e54cb74005d354ca9800007, 0x1b16b0083035d6c7ae85d94ea282eb91e03ad6ad2dd86382898408d1205e8b1ad314853452b0f2bed040db1d6aebfca293a6ca04000590b1cd49ac000590b1ec9b5200174da434800001eea348000bf4508a1000c6ae98a1, 0x6565859a3021e67307b9f04ea6cc3c800b3ed502e0bf1a01b5895df5e83dda8303399785782efb583813a9f0692cdd8484035ab90831076024e89535e03a002cf87d0216b2efb035d6d3c08000b3ed51959621a01b43c87d, 0x1740fd752db07c6996a8b82f603aed8f66100740059f6a81e581aeb69e07595b24bb22808f5d04eb75d831620b82fc6806dbb0c719bda5610234481631445e9698a429a6998795f68206d8eb575fe4e89535e0b8002cf81d, 0x638cac6a8751a01b581aeb6496945bdd960d761a79fa0a0c9c503085a62404591e2f4534522ec61e57da081b63ad5d7f93a280d903c800af804288cfc03a1700059f6a807595879606bad925d0bb2c19a7a7514175c8f05c, 0x60028c7027566e4102001b662d382e000006172dd5be1ad5f00857fb0022190162656c719b8792c2cd1292efb583ccfd9cc0389d4061ad5ac0f58881b5d8c4c3c800b3ed500185cb756f86b57c0215fec00886405899b8a2, 0x5263607b8001a15146c000b3ed52a30a55a8b41b08d0001516a313214a002cc59554829000516a2a074510006a810020000b3e3dc3e8006a81b436800b3e3403c8006a800ebe010aff6002e5bab7c358443200f2d4181de1, 0x20ecdef0a75080c049d05c0f21b54595f5133e148a95b316555217b0014c46815f00177c3eb50606c497a2f03e0bbeed5ac398381849ad5c841883b37bc29d4203012741703c86d55b3e15a0a4594a9d5bd97a30a914ad99, 0x3e0bbeed5ac398381849ad5c841883b37bc29d4203012741e43697b55b3e15a0a454eade8c295517514680d0000172f2d7255e5ee9351853eafeb45945385ec005df0fad4181b125e8bc0f82efbb56b0e60e06126b572106, 0x53e69943a7c9e946953a991794995b15f00139a69a8e34c002ef87d6a0c0d800a31c0cdef0a750804100db4eb58731849ad5c813c7fb265df76a722874f28052c5184129794cca32f60002e5e51ad77c3eb50606c497a2f0, 0x50339068000b21639641b3001606c10102be0006b05cbca3deb90a21a057d44cf852229153a959c94613c8d00015caef87d6a0c0d892f45e07c177ddab587307030935ab908310766f7853a8406024e83c86da5457cbd801, 0x606c01890053c28fd51a649f0d6c0031960028ca71ef4da7de2f26400003d1fa3f000078f09e1000c65320050016e6dddbd00601002dbfb8770402000b7333da48001443582e5e51ee340afa89a54af4d9a9cb236494fac1, 0x2aa001975cf6eeddc002de042084004848ac451cc0009b35003335c264d85b8000b3eb51ae0006a81983300001e8f11e0001ac170510d0b72d240251103b44d43de66b73a26aaad520a6ab94e64f20068c0d000177c3eb50, 0x624bd1781f020cbcce0b2220ecdd3a8406024100db3843cc387a13a69cc983c86d59d4440ed13a2875d00a5839c8f14d370b4e095cc0942ce085bbb6a2dce95d9bfe0cc39220894000b2d668e41c80000f15574a00166955, 0x20ecdd3a8406024100db3843cc387a39888259dcc0005bc11422800a5f4c53da3c00075e88d1303a75c0005c4929dcafd1ca549fcd9a9c5f76455fa9f9c875c005df0fad4181b00147784278ffb587307030935ab9177dda, 0x61c3d1cc441464254b38e26c2db49696e8268c8002cb25a4b40035c264d85db000bbe1f5a8303bc2380823374ea09c3304573009c005df0fad4181b00147784278ffb587307030935ab9177dda624bd1781f020cbcce0b22, 0x3e0bbeed5ac398c24d6ae420cc0483b001464100db4e38064013bb64642ac8836104e0018c910220002ef87d6a0c0d800a3bc213c7fdac398381849ad5c8bbeed3125e8bc0f81065e67059110766e9d42030120806d9c21e, 0x138a644e000bbe1f5a83035df76ad61cc1c0c24d6ae4402c497a2f03e0419799ce601784278ff66e9d4203264b2a2083b011b08f013cd300346119279ae409c004d1a309ed19000bbe1f5a83031c0cdef0a75080c497a2f0, 0x1a02506c1d751009ef35b9533445b801d04e000680941ac09d3bd2a4fea0cd9d9153809c00079bbe1f5a8303624bd1781f05df76ad61cc1c0c24d6ae420c41d9bde14ea1018093a0da3404a0d80b94440ed1404e27013800, 0x7314a93da77ae03400027f5066cec8a9c7300014405ca220768a09c1a09ed1900134d5c0afaad1a0002b9d2a4f2a0e930d000177c3eb50606c497a2f03e0bbeed5ac398381849ad5c841883b37bc29d4203012741e4368d6, 0x3675954e3bc00177c3eb50606c00518e066f7853a84020806da7027662c497a2f03e0bbeed5ac398c24d6ae420c41d8093a0b81e4368941b0340ebd70ae2ed95795f4934468981d128002724f456c2f153ab7a38ed8000d0, 0x2bef2145cd1a4ca7de00009c93d153bc80001715e9b35396454fac19c8f0c000949ab77c3eb50606c00518e066f7853a84020806da7027662171de0f7ae74a9db2af2beaf5609b3b22a71e00000b95c5db2af2beac2952bd, 0x3d979544bc89f0f00000940b96e5a48043d8d6cf6000780171e9a8951b6e66b3d3000f004a05c9d13e0afa8b9a2a9c5235b522d25e980012977c3eb50606c00518e066f7853a84020806da7027663355e05701ef4a9e1cf8, 0x6024e836bc01b02502e4e89f0f9c5235b522d25f680054ea5668be70001e6ef87d6a0c0d892f45e07c177ddab587307030935ab908310766f7853a8406024e836bc01b02502e4e43d979544bc89f0f4c000940b8f01e9ce4, 0x6e0075b8000bbe1f5a8303624bd1781f05df76ad61cc1c0c24d6ae420c41d9bde14ea1018093a0b81e436bc01b0f4df6a8951a7b2689ec0001e6ef87d6a0c0d892f45e07c177ddab587307030935ab908310766f7853a840, 0xfad4181b001463819bde14ea1008201b69c09d9885c6e179544cf852229153a95a309e55bd736e00004a0a23d8a1eef87d6a0c0d892f45e07c177ddab587307030935ab908310766f7853a8406024e83c86db7379a88a9a, 0x36c997234e20c41d8093a04ecc44a0a23d8a1d00a586e13546c3c04f35c07bd2a7a74629329f04e00104a5e53328de9800128dc26addf0fad4181b001463819bde14ea1008201b69c09d98d73ae23dde00003d8250515df, 0x5d8d5d87b1d43c06da0b31000cbd8230400167c481ec0003543a8790da4e8a03641ee001aa0750ea002cf8d51aa002cfda51280003c86d62577d7a07d6a0c0ce65e15e0bbed63001463813a84f3e17699bb092081007f9ad, 0xb42ca5899645ce241688412c6cc8df95e622104002cd65ac418b95e664b5d7b9c3082cdc208002c56a4e135660c13eeb37000009cb132066e6dd8e32b6077519209416f765835d80a07e87bb083d8b4d8217a2c6535002ff, 0x386c818e3376625859a2525df6b0799fb3980713a80c35ab581eb11036bb189ad10015c1de1c300009d95962662c80b0b344a4bbed60f3638cddb827509e7ed6b00c6220f57601b0825780032f0821040051265d73d66b2d, 0x1235c13cabb5a2b9d7bd1ab736e98832d512a10afce6584cc8000270b8a454c0a4b2ed6553aa45f36646b091ae15c55b32d000bed4e5933669fd880000b8b9edca89bcb3e1f3a91148bdc00511a260757380004ecacb10d6, 0x2c4171242bc55a35ab8d486400158e4c64d6dc181dd4648d3d93bbc000990f0b7000003d24248000a054fd94b26a712080001e9046800004e1726ad1c1a0ab4488d61220006b15eae15c55b332178cc8000d600209c2e2a7, 0x7874a9568d6386c803a8d5638cdd7f1b700adc181dd46482505bdd960d760281fa1eec20f62d36085e8b194d400bfd7635761ec750f01b6821400000104e171439a62be24468241a4c9e5de52a57a6cec8a9c12200013b2b, 0xa389dc488005ceb44138d00a057c7bd2a53f498e1bb655ebb00002765658ab9573640cc58e3372c2cd1292efb583ccfd81c3989d4061ad5ac0f58881b5d8c4ce18001ee9de7c0f7000a9d5a0a41ee00013b2b2c41703c86d, 0x52cc600031059d6e413b2b4fec805e29663ec7c00291531615900000021715695f34ca1d73db94ee3def2b0400139a699a652057d7f00000217048a999a746943a7c5a2b9ce1aad4ef3a07b89100017048ad15cf6e5765e5, 0x148c600029a50e172dca892bec4142318a4cabe7a2b6178a45905c3630001882ce607751a7827656c92ec8a023cc182e5b951257cb12bf49b3d18fb18b86a445e2964a01519f31c5a67e98c0000b8a24afd90640a705e318, 0x9ccb098c000a3270d52ab7178c10000010b82457f2875cf6e6dd2892bebdd67310508c106b331ae15c4442bb9e94a15b32d17824400001122bf943ae7608c60e1b04000172dcdba512be4af9a650e9f28d318bcb3e1f3a91, 0x482a7c5e4f85ceb25882ce584cd567a9c548d56bd95e51f4c9988000021728e52a54ea7d8c2bd5373e27527f63e000d9d91538c6000091002c115db18a34c10000010b89e55b2e71796e6dd2a756f7968e31065aa254215f, 0x63ea69485266633a170b1066ab9d41ae1001652c9a9c66a001484e82bec114d526502b0973db9b74b85968bc5c20016482765658970b1059d7798f2c2ba8c92ec8a04a09348f33e0a8b4d8e1fa5c20014815f608a6a932a7, 0x460cacb1303ba8c92e85d94ea28128331678b6c1f1cd3f11a1b8000607751a7b2b6488c0b131c978c9d2cb310003dd73b1f502cd58f8000b8ab54fce84eea0d73b1f00017156db94ee3def28f7000c6534a6900000673304, 0x620a10ebb03ba8c92ecb0669e2812811e49a1519f31c5a67e8eb8005ceb38eb9d7000c119909100209d9585c9ccb8556a691ef44573cea03ac7e9329a52951a8328f5682f281aa5a4634002b701467a0f094e8ba91970800, 0x9a6b85439c35ce3dceb8009a74693e2e1000c119905c5c2a1d73db9b743dd8fd1cbca75d880bc508cb4eb800664b8543ae71eec10138d054e2f0ebd2a0a0a7d8c4f84fec7c00287535498ebaf73ae00164a875ce09d95962, 0xab8ef0003194ce99c003545a0ed80029f536c61990004e6c7c5185d3ea53996a4f8c61740000f498cb40001e3ea7d4003194e69cc003194e0c7c000015c21713e4e656257d482ada394a94fabd3676454e304000005991d7, 0x31cb516836d5a000181dd469e09d95b24bb22808f1c0ba09d6eba4a60c340009620b81e436b1c66e252ec1fa64e6dd842d3116998bd14d28d321004224ce4ea632ff2e20c5d54545f8ef04d5677540017689a134000c9994, 0x2be004e1ae19e8bb146332608245421582b0002a35456b8ed8138d0002cacb10790dac0eea324ba1765a7a7514092aeb91e7540fd9e2ea5b60f8f8ad58e02e0ac2d06da038c895800167c0700e00167daa2d05a0002a2d46, 0xb2c8c919000c652dbaa00009d81dd04eb75d95b24bb2645845d469e2808f1620f21b593cb75aac70db8f65d40396819a5a8001835d8bb80fe5b99100009d959d7148a1d738f75ef4aadc85cbcaa7d8c0d00a13e02eb1f, 0x2c4172f2af71a151a952ec0a0a7d8c28c2bf3e18fa730bac0eea324ba17658334f4ea281255d723c562ee88f44c6458417a5a80fd3331c66e252641fa2c66ddd51194ceb4e57cc629a830b8c2261f14074850000c648c919, 0xae15c53c95800075c2e2875cf3d2dc8501acb44af28911057c2800050eb9edc9d79e80042e0f7386b84283101d34a94d2892beabd5fd260a00018827f630afd6095f1d200143ae71ee70d820015c36e4ebcf414824413b2b, 0xa4cf00001d70a0006734d314857d62cf4322c10af0919d090693566534a72a358a51ea914bd03a14075de0002beb167a0b951f5e552297a1407681aecad361d4e304000a0541b355d8000ac279386ad13dcf83220006b15e, 0x8cefd80032b4d2015181625de86507b03ba8c9198c8cba17645d03f6789153a8a07da7356dc688ce78122800b3ece5f68004ec83d078004ec8650c8004d2014519e83c253a2ea467a6000ac0010a134dcc0f76214a940a9a, 0x1740fd9e3ed39afd982000122004284d33ae2927315f58b3d0c8bbc5d94994d54660857ab329cb14a5de04ea04e8c0ac32b2c4341990055474a85e3d3607751925dd663742eca451740fd9e275a32fb4e6bf648a001201e2, 0x7ec5859a5ac1463cce607d638cdcfdda00380318d9ad3366152ca6588824400230002cacb1303ba8c92ecb0669e2812011e608c71989fa664b4ca692b82afd800319224cc8002cb22444800303ba09d595b24bb375000962, 0x5aa48000050144e62950f74f635ab815e4820018ca573ae00288d1403a244000010b875c284e69a6245482c69e856156d1ca549058c2bd0a0000008509a7398eb8a412209d959622beb167a191778f01764eaa4ca6922d23, 0xa4cb1d268545fc0005e2ca52365eccaa448a000280913863dc6b5712bc90400027656140510913af6e4009625108c120da75fcb3981dd4649776e85d960cd3c762084ea282425d72d7289a8ddcbb0d5c5d03f670c9c90109, 0xb8a25675a72bec0eea324bbb742ecb0669e3b10427514175c8f1609456e27a2455fca4d282c956cc72931fa58e93569b3e48200028091b7209c512cebba82195da73ae3b181dd04eb75cb04a264976520b1048aad949ac9, 0xb9edc8509a339013b2b0b8288eb920512b3ad395fbba581458ec410d0e51241000b9c284e41d2b469527724000162ac62be3dc00050144244902415a23de8e52a53e9fd8c05000090490027656140510913aec42dc962, 0xb736e8284d19c8171880e9240a254d15f58a9153baf9386b857f591b86a46c6aa99eca113e5281d2000284d1240a6920ae79c96e42e2892be9153b9c35c36e97cac5538a86f3d904f970e7b2915702f17f0001ac220af245, 0x648c0eec960686c20bd01fba09d6ee88f44cc198fa734821e436d7702140c0e8c0a10dd1288560b2cf8bb3ae86267c2b00059a67ccf80011e89a47b3e000d502b05600167c600c0000bdd68cd50b8ab5e1d2a5fc00120ae7, 0x6de158002cd314628002ed13a2740000f0720e40005d607751a7a735e8ba1130590b20018c8590b20013b0590b2000078590b20013824c44723c2c8000a13907bcf604ecac2e2e7b736e874af75a2be6e1afe9f0ad29505d, 0x72d444ebf51f4d8c77c316de62911800596b34778ef0009d87d0fa0015a4af56604ecac2e2e7b736e874af75a2be6e1afe9f0ad29505d2c0d0d845dd11e89992303bb2c7d399620aca92c514f67c1641c9766a30c44e98a, 0xcbde824c000bb4690d2000d502d05a0003a57bd45a8cd71db05c5cf6e6dd2d15f370d7f4f85694a8284e41ee09eb495eacc1591194fb14a92bbd0802007681856000cac2eb24607764505dd11e898b031f4e65899f059, 0x76c09d9585c5cf6e6dd2d15f370e7c2b4a5417581dd469ec92ec8a023c581a181fba09d6ee88f44cc198fa732c41e436ad4a180fc0e8c06393fdba1fa0aa16969afc29a5186924c242499c9a70000b2c93126000b2c90921, 0xda074604ff6e80402aafc1a4ba2663bc232499262e8000c72661fa232b4d2614d242e4dde000607751a7dd01740fe66b27232b552612c5d0000284e41d2bf8afaaf9a29047bcf64f94a14c856539621525675ef516a335c, 0x4e053d745030213fee5dc9b949c0000272c4cac2e2e7b736e97bad15f370d7f4f85694a82cb516ae17581b1f4e77759f0390a134520ce41ef3d93e528533516a335c76d751a7b24bb22808f16068607cafa4aba09d583079, 0x7e9f2c550c638a700e8c03f559e7fb745a61542d14d28cbf06924c242499c9a7000139a69a8c778002744f8554ba0000509c83a57f15f55e17173db9b74bdd68af95893e07ba419a209e7b27ca50a66a285653959ec42a4, 0xb94158002ca52f62a862855a800013b2b0b8b9edcdba1d2bdd68af9b86bfa7c2b4a5417581dd469ec92ec8a023c581a181fba09d6ee88f44cc198fa730a13467215f517516a335c76c904b10790da9c1652e85a8ef170a97, 0x5fc480748000ad63ac8a9c0ac00074afe9f017173db9b74bdd68af9b86ad02b1c30ac00074af70b8b9edcdba5a2be6e1afe9f0ad2952c40a13467215f51751aa2cd5482abd382a2778b856a056538a16b35030213fee5dc9, 0xa10f8d1b8e46f90016a0004e0b468d2a855358555270000ae15cabaae6b440029652ea62a3270000b34d39a7000b34c0180000078ad95b000b34ad95b000142720561d257d5f920b24a7120800b20d48900005cf6e42e289, 0x6f90011b80048209d958509c81587495f57ecd58fae76213e02e5b9b749157cdc34e6176eea2611e581a1cb8648c0eeca4e67cc20bc4312b6600779a72c493da894fba09d6ea34f9a2a2d7bd45a8cd71742707794300e8c0, 0x142720f75a93d9208276561587495f57ecd58fae76213e02e5b9b749157cdc34e6176eea2611e581a1cb8648c0eeca4e67cc20bc4312b6600779a72c493da894fba09d6ea34f9a2a2d7bd45a8cd700e8c0a10f8d1b8e4, 0x50e1402e2ad3869e68c0e9a54a254d5e61d20002b05c57a3a490281539648748000b8c615e8e900014013b2b0b8b9e725b9b743dc2b0e92be9155faf966ac41274f848370d8fa730bb7759f14f5a88de81d0c020a92bb856, 0x1d33e02b15850e17269de65d09055a506b2f6e9522f96b370d50d864820002b0a250f7991b8e92be70e95241482002742e15d0a8a7b528562904000a21d33e02b0505222914ad184f2adce1a3700139a7b2e81ee0002b158, 0xa54c60d9a81539648d98000b8158511584829140ed11b736e97ca871d23de7c15f14970d6558549eb099aa4f00170dacac8b236394e24f00028874d030aca1c7bcf82be14147a8e9c35114d291a302913cab7386914000a2, 0x6e81cc0036f6c6390398005696e4779262870c4c51aa1e067df336f82ceb8698d217c0d02a8736f00d0002de0680d00059f17c2f8002ed1a634c002cd3546a8002cb28650c0024148a07688db946e28874cf80ac56127ab4, 0x2b13e27fa4f32209d95a7356870e852c5020a92bc94fa54c7cb10596a217581b06ba8d3eeea2611e53917b241407019f24e0725817297a6872e111d662bd5a41a1aa33e1ccc01957c6ba98e4bf64e298398000e6eb85f055, 0x5495e4a785dbbacf92719151d51aa2bb66b888eb315ead2164a722f11e89981dd469ec90b10790dadb439c3134e600cabe35d4c725fb2714c1cc000a21d257c2b2871ee9054724503b446dca37a8d515ae06d76c1e5b685c, 0x63e9ceeeb3e072938e022f68623d135d469ec18b135138664547546a8ad71db05c4472e2b315ead20d0398e46f8629c14312b60d00024148a07688db946e28874cf80ac56127ab4a5409d95b1f4e657d438f758b3fc0850a, 0x44c23d9f1c05ca9381c97a0685da1898a33edbdd709d0ab5983995e17d5a41a0006a967d7107300009d95a4f4829140ed11b728dc510e99f0158ac2b4a5457d438f758b3fc0850a5495e4a785929c174b0324140b94bd303, 0x482a392281da233fedc81046f518d983452ec28080001443a67c0272be159438f758a9052281d9fe042852a4af253e88db946e56127ab4a5470d95a73322a3aa35456b8ed8b10790dac7c2e859606c92ee96029cd45830a0, 0x610478bd30707e22d8e0944007e8f62d329a15587a1e68206d8eb575fe4e86c0590001e43699a5a015400303ba8d3c13b2b6497645011e2c0d0d845d00f21b5ad03f5d4c9d6a8f601c66968034000158512871d257c7bac5, 0x4ee9ec6b5702bc164000276565882c961668c09292efb5828c799cc0fa7c0a727566e1cd6b01c13ac447ab3f0aa41da05af0aa0018cdaa13a0018c9c50e600013b2b2c41e436b03ba8c90b0034ba0c19a7dd96866dd3a8a0, 0x55162a8cde757034c000562b009c082300a0cadcc1d74ee70e95279b4eb3a8c5dd4723b1044840a0001652c9178288000100ac154515111220745f09c0aa000080560a1461192793862f8000100ace602cd2a14400008056, 0x3981f427b1c3b6796d03bf06800291d46a8ad7013b2b0f21b581dd4649774b034fbb2d0c503082f40d0dba1360efd01f88b4188018799a5a00d0002a952f34c6c0000ac1400851103a2f84e2ec510a6a69aa9a0ea445e2c9, 0x6934c3c9c3a32ad1540bc0f20002b01051134ef38790f20002b010510ae19e8bca38aa83c800a8c28852056020a2147ce60681b55451c178ad01a0009ed3994baaa55166c36800a8d515db027656588368342c2cd1810f3, 0x1236e5cc1d70b270e95289b4eb394895fbba5805e0ec410d0d5c4a234c89d54de7b1a0d000056020a20ac0be0f36e6f3511534a641a01da8d3dc6c0340002f87495f0ac0417615814429144050a220744e0d3a8c3627bd8a, 0x20a205f29abcc1428881d13809da29612c0d0eeea0865769d9ab1f11f2bc2e0000ac041440349ec09d9585c1236e5881d70b2b3944da7387774b015f5623b10434358528a941a644e16400056020a2013b2b0b828852034]
private def sub_c_0_2 : List Nat := [0x460589925d4974c712cb2704e002aed5cab6aac0e8000ac0402a85903abb2c759153804000056020a201a4f604ecac2c9581d22f8afa9abccd14285a72c3446ee96003a821a189c0b8b0a942b13869a50ccae03a0002b059, 0x5d47093ab4364e37d842d523c3d85c00e3426a1b9056000d502a855000b783d05500167c28050000bb46d050000a6af33452c3742d75d54eb69d925dfbaf764b1230bba5811cb084105e81383f60e6dd01491068002eaddf, 0xa0156ef334bbf742d75d8ba8250b13064eac91a1b1c66e37eecb082c67e8f61b723c5e969a0029a16587a1e68206d8eb575fe500a43660b80003a8d50a0154d09a86e4164000751aa1402a83f0fb7799a5df629742ea160, 0x172eab001463cc278ff0ac1e5913575df768b0b023e01d46a8500aa6dc8333720e58980940290d983d00009e3fd3aaefbb4585811f0398c0051dacb40c719496208006c7032669cc248f9ad5e6b90e08790001583a8d5, 0x36e8c0b128703a005fb5601a083e4987a001461192790b8a0541d6b0b8002c75910b2170002794f75cab98560b20002b05cbaa585812525df6b1800a31e6730f814e4ea1cc4eb3f6801e9721ad1eab9883ad6b5ec442c856, 0x1e61e58daefbb4585811f03980054381d35a615730e0210589182f53f60312c891ac066d32c44144000b10011a00165e0910000054381d607756d75df648581a1dd96105e9fb07aac0c1c6800507ecc43d000bab77eeea02, 0xf8002cf8bc17c001768dd1780014381d0681700087a2c2cd1812efb58c00518f30fa7c2ed04f0f23fd8db226ae289721b720c8059b96264cbcd2c9fb39c292b00053c31e45200036e00532a1094c2900007a60028d9a07d, 0x148a1c0ecee9a7399484e89f0a6151d851d23a4000e9b1d645402c3a063a400281241649402c3a063a40028700334e732909d13e153aa3b31656c18be1a6a04905920aa1406d0dd000cbae7b7e1b4001aa07c1a60016f07c, 0x512afabf8e9000a1d3c95e9eca42f35e75128895957e2bc000082a92b166d5454ba321594b222bce578001585236e4ac000522a626c158000a86c8004b0aa2554d7caeaaf8a18009d13e1742a3b0a4e800591b24a0484000, 0x32a000080019d93467201d50144d67303bab6baefda73af775040ec2865795f15f4f89fab95730ac644004f7afaaa67b15f00154eab28d2bc00002a0f94250c0001003aa1c520dd1d242150d9027450caf518534a36f3553, 0x6f86ceb9a2a382459ffc1c3d64d98e1c316684c0032f7ae70c0031922c458002cb22c458004898b66e0e080003c9d8dc1b80009a50c9aa9126cc0000f4566a80059f1a23440054aa9aaf0d38001ac2ecca99a001606c12ae, 0x98a7e92b2d3120534a490f83ed7c970900005853aae0b5b6958eb21120240005d5bbec0ed7324bb2936e82751be478b0343611774b15d4a5084c765131183fcbcadb358d6a62a054e52eab61b3366002ef9629085a2138e4, 0xa22b316b88eb52d2ed25130ec2fdbc88e000d503b12e000006722bf9a2a340829aa5069ccad60b03608290123233b181dd4bab742d75df4eac918f5a72c57751c8df1a37650411e49a6cceb844a276d8460ff2f2b6dad31c, 0x9d8076b00902c2cd18125260028c79ace3981f4e01f0b4e5393a84f0f344c9708e0dcc6edb37615c218d996d75a61c76b5f21a38a1f88e000b2d668ed1da001800a329c094b5c5a366002cf88610c001aa06e0dc0000f32f, 0x33b26881db4e014480a3607756e85df4eb7751c8d141083e4402e21a50ceb844a26ddadb10d0003b009d136ed6d88680001e0b81700029c8fc483036497644800000b69cf09b312000000ce49a2a355fd81b0414809010, 0x46e002dccd645600269ae1a349fab957355c88c005b0b72b38ebda7bab77eeea081d850d09800b72644d9800a6d3594d1910016c2c80e902007400ce49a2a6946d36a504e8c8d91b24afec0d823340482908e21a23800010, 0xae6914002beb2364911a9a9a2a7d4ea2b46e35ab2aae46e002d801d00b69c480a3bab77eee96068682107cab46e9055756c4d286654a3700153155aacac0904002235348dd11532ad8ba547a7e9ec8dc002b255d39aa5a7c, 0xb24a751b800b6001515da712028d81dd4baac92efb1e141774b03431a047972a0841f220bd4ab0505b07dc2a74a449cb9511c45a1fda4f0016c011844027214890006323ec7d8004ec39c7d9128543ec004d35c34693f2b2, 0x501646c9237322a267ca4557f600c88006a967ede24500007509d13a22a02c959146f6095fce448a9591b800b236494ea5600093d4d4d35c346a8ca7e5175ce8027d48a0000ea37aab38ec0ac59c89154d28f49f37940591, 0x53cb4268a9a5a800170d1a4fd5cab98565a000288d13500b3000591b2495a724d157ea6ac12235580011ba565135f1525bab7c3595f056b015fc442a400144689cf9500a352b4d1548002724d151a8dc0059003a84e88d13, 0x63d7645016223cb52725005ae901404d09dcb41703200ad5eecd2e25255905ca77ae691d73ad3282aacc880029aaac9da40842aac001fa3d278a372e70009f13f5735c400120d4d4fcb80004f49c8a956b800598b3abece6, 0x48b646c958057e238005b003b58107805af952d7605655d646c9580afeafd7a800b615c6b9a694332a5760003673a27c2a3640f9ec2ae1a356615d2b9ae6ab0005b0367640c8d60549559562beb04b3167303ba9755925df, 0xba09d5924d103b58127cf8546f9ecc595b062f869ac724036ec90da0aabdc005b0146b38484e85ea002c7352322002d80e9020076c808e36769cc8aac548a26b0090147756efddd410bd570a909cc9f2b25beb7544d664f9, 0x512c02df5635fc0014d22b9a2a254857c9cca113e592b1e90542abe59815a80580b74222df30000064563d925988ac0eaf55eeb017f000580481600009a295915ac8580b5ec258c522b00002c0aaaa795f582580002d8303, 0x586a3ac1318000a12732c358560988000b6134581dd4baac92efb1ebb22808f2f75cf49963ac05800012016257691d73ad3282aad738005348acc8afeb22b32dd289520c02df4e6ac6a11800005348acc8ac7b24b32dd2fe, 0x586afaaaac0001646c92c71d2000080e911cb0150d91b24b1c47000322b0269ae150964ab1ad0598a16dcdbab7ca2681ac357d555600003220754d22b5fd645663005eabdd60310a4ec62aace657ca16c1500a06b5160000, 0xb095ed48afe0015ceb8a775ee00162a8b9a20054f29e0016c04701003a64474aa15996e6d3ac05a0a917ad82bab77eee9606868216a1d71d9288d3285a00b154f28b9a264400516a2aa016a00003b58276a1350145968000, 0x1416093a962bba581a191e4103b25129e9c8b5e80001480a00d34d0a12b802b2f75cebf94d2390a33058e3323f4b4ca6933836b400032b0a2c0da9aeb5b82e81fb3c672789800510005891d1d85331a580000a4d4c94ea92, 0x1d92115702345d59694b51b7ca2914892a3efc4688fe428dd96e02b45125d7580065ef616e0004ec8510a0004ec3f87f0005963f87f0005da24849000b6169c0eacc5a8b4109ace3aea92ab303ba9755922beba177d8f5d9, 0xac134a72a1357f45a723c80033e0d32895fd6f975800acb5913eafe0016c0c89b3b74040475905a164ac8da703aa912b2f59c934676303baac915fa9aba177eec8a0b0340ac15284ea58aee9604727002901242675cd3a08, 0x23c5e56d9ac98a9c99f00077947d3ea8aa52ce4005b0b206cd68592b2369c0ed609a53940289057e28e725d5002a7eef9a6bbabf90420f6015b13ea78482cd4005b04d286654b0000004047191b206cd68592b22076dd2eb, 0xad95cd9f312bbebd03edd56a0c08518f31c0730e02750f2c248206e63668cce376756eb45704a30f1259f0005bc12825000b60a68b123949ccf8b0b340fac72629fb4e40319f000b60938b1303baac90465d0bb22807fa75, 0xbb22807fa08432d0d3aa4d23cb94bcadb35922e4497a63822cdba463f4801a8ad32e0534a4c2b83e39086800b609a6d38a304a7a0a745b48cd2c005b04d369d895df2d691aea8253d116d89000b60ab8090525354a2db5a7, 0x1403fd3a96248e9348f2db6387e96994d2825261208c0016c047010323640d9da75a1646c92eba2344c9733554895a724d157ea6ac0d02b053ea94052024ce48699a34ecf934b122c48e5a5b03ba97559208cbba582e8306, 0x1465384816b9d0d2d41d6c334002be57f48b6eadf0d6acaab8c88001d364ac8ce54ac23144d7c9f5602dd5be1ad5955708c0016c00ed81a05609442830694611956c32b536b9213120aee888a3607752eab24119742efb1e, 0x51369c7481d33555aa98051200052b0a3aab34aeaa8ebbf4a2eeab256282107aec334002c8d92118afcc8a8903a669570d63668ee88d154269dea699a0016c06b01d1465384816ba9ad2cd9800b616440ed65a52a2a6823b, 0x1d364674560510a0d2b0344655353c4ee6196168529156b63568000b22a9274560510a0d2b034ad88c952000b614a6b2a08b4e3a6c881d00a83d8056c5073e09d2a3641616c3528a3eb4549596548002d8591b242315f991, 0x7d8dd10102b60e0fd2cb5a6392ec459f23c8465004012d43ed9a800b61646c92bf322a26d38e903b55aa98051200052b0a3aab34aea9a651d77e945dd4faac50420f5d8bac0001da2b3e09d27864153269a7d5a2000c8a89, 0xba09d58f5d45d769c900e94ad4615da47a994a1860d144f3d99ac8805c5be150e46f861ce0bac22c1dc3805f716e349b120000b782f85f000b783b8770016c2efa30bb22817297a4117413add738058ad396b050d4519895, 0x57e668c8a89bab77eeeaa45a03a40ea884274453c572241348d32276194a27b2b1240002d801021b646c908e118afcc8a89bab77eeeaa403a66968213a229e28b8d6b6b6d94403441e01581b24bb2580502e52f48208f1c0, 0x16c2c959121a2380801d118afcc8a89334480518909d1581682885069581a56c464230005b00202388699ab23648462bf322a26d38e903b756efddd410a916800541eb4509920a229ed805b72400000810db236484708c, 0xac095a8e9622d6d444a8fb0508caa6d915075b03a8d53803a6c955632aab919abf34d5fe7b9201a2ad6c2b7b5220aecd4134703fa4a1be2400008119a7fa6f80001e4ec6f8cd0004ec4088100059640881000550aa686920, 0xc8002c959121a2380801d1194528b28850684c1a5604ac8cab654d240a26be2aea035fd5f88c0016c04708ca29459675d5bbf774761d741169cb0303ba09d6ebca2649764502e521a8c24216c84e384980105100d00ea13, 0x699139200016c16a0105433ba69ce6500a428a318b7275d675a7607756e85df4eb774b05d74103b2510c50002387488cb734de9b511a28a6adb5b5a8019046000b3ed5032064000bb432064000b7ae7b2eb7231432375, 0x6077568c232ba177ea6a75bba5802b5d74103b05da229456fa9428924160862800b6169c62ad40200768a1d7426b3981dd5ba177d3addd2c175d040ec944a92944d3003460d3a220aca90001209eb4054b2be9ed605482a4, 0x36c0000f27636c434005b000a28cf094e47e0ec628006320ec1d8004ec0781d9bf61672d172578ae0ec0035811c23062db9a234514008c0016c1ac08e1184356a28818a0d00801db4ea91405119c73badd1d7426b395f001, 0x3c94d04000b600400e88ca38015ac1bf0ac35adf3aa9491dce59bf0009d80f1b9396002d81100200744651c00b4d45db5cb7cf7cdf96c7f46fc0031937e6fc0001e3a496e3b9bf0016c0029d728728486de01465391f83b, 0x7f4090b60956da6fc002de048090005b00200744600146547062de041e75c02dd5bbe58181b24bb228172c852df0a0709302c48fda8b5705d7413a8d1bae4798f5d4b736e8db11037e7916ab1c29a4f10438c682114df800, 0x2dedb4723636c24f09bad52f27b09b8000022300801d5328ca8e0c5bab782efa3037e3b129800b600400e88c0028ca8e0c56077413a8d1bab77cb0324bb228172962bc083c029d7b732151f82e2ded46141301c26fc7d114, 0x9d903206000d606b564ac4159112d00009dd3f5644b6000084d0a22d602805511800676253a8cd71db137a389dc6b0bb0ac95c005b03af6e40801d00a31581dd5649782e85dfbb22807620f4ea5811811e5cb2146882e, 0x532fb07d2066ba38490b6961661c693dd4ae00197bd4616002d85b9b756f981dd04ea302eaddf2c0c92ec8a05cb7513ed35444d71db526532fb07d11440cd76520e1242eaa142d12ae71a3aaeb000078e31c6000cbe04ad1, 0x1c2485d54285a255ce347538c002d83585a8a02889d7b736e8084ed9c73404601d4af3b9442859d896e9551c00a3154fb03ba9755925e0ba177d8f5d91403b107a752c03408f0c0224b42df2eba9815a9aaf76b8ed973d26, 0xa22316eaddf2c0c0ee8275bc083c76324bb2280029d7b733b6682884fa9f8604eca6a88a950011a0d71db57053e44a931c636cfb0880516c6d744a12936c002d85b9b756faeaddf2c0c0d925d9140b96ea0fa228819aeca4, 0xa2275c084ed9a01402a88c03a01462b03ba9755925e0bbec7aec8a01d883cb116023cb94db4ee0033b1184852df0a0980e126f518df9c65d6fea091d829ab4c9b800632c35758004728eaa31c6000d71db13726e002d801d, 0xb60042b02561193568e0e9b2275d3ba5b1ad592b2a789c73b2772ae506bbac2cf6a155f559ab5af75e539a74bab782ef8ec44c8c0a7c8729e000463585a8a0288a57bce4de8e27757835ab805626e002d8257bced616a280, 0x9088e8df80090afad990fa6586fc005b00214828e2b3aaca2abf5b5b6c191db2bcb6e9a6b001d2c2cd1812521467a2f087d3805393a84f0f29183731b5c62b84345d2dae8dbe18777aeb4388710013e956d56b04a28db000, 0x72a4e45eb2c0e2001aa06c0d8002d8010a416d6db5290c8ed9ae5609aa07581dd4baac92e85dfbb22813a9622c08c0e011e5cb75c6897a6660acdfa5964ec1d6ab1c36e3d97500e31c611b49bf00177cdfa286584407d4a2, 0xb600404652026e53e88db5b6d5812b1a74f14a43235ca38af2dbcd54fc8c874d92b22a0d775859ecad2c6a92b341c581dd4baac92f01bfba177d8f5d91408093a9622c07008f2e51a25e999b070d01b01fb1c3f4b4ca6949, 0x404588b0230bae7008f2e52f4c1c1fa59128d698e08b3f48016994d37ebadaeb892203907d0fb616001db35c1f2c3cc72576d2bac000e14ae95c0051130838a8a2570000400e82b978cc824c156883e4df8006a812424800, 0x29c948e6592118d600801d74a5b4ca45d75098424837994650005b060628ca7252021481db56003ab8dd18ae10c5b62eb18000539be1698d4c34002cd2d25a4005b00c8ed9ae01003b784b0dd0ba9755925e0bbec7aec8a0, 0x9aa9fac8d9257f39038ce656269941db5b6c191db35c4d2c2d3a84f3897407fdde6061f5812525de28cf407929cc6d912466aec35b4b18328ccd88b3830806c20b0b00005cd943676a451998006a805c0b800b60d5d818a3, 0x6ae0dd9ca1e5ac05d874b55cd298c201b35c9641b8001fec459c1840361059c8006aec0d77a52b24231ac261092ce26521e06ec39d418106e002d8161bb2c919a800b600404651ca404dca7d115796deb025634e9e2949b6, 0x65ebe978000b600404652029f446dadb6a521928e26929cbd123335bbcc0ef0af00fa7a03c84f380c358db1806e6b8005b00202329052976c53e88db66b96d5b494e5e9356c8a83ac177981de10fabbc3ca7509ec6c7fb22, 0x36e22d0620061e63838800b60c0ee82756485e56d8e36b46dd0630f1c6002dadb66bb756ef9626077413a8ff3d849d783230662689136224e00007833066002eaddf2c4c0ee82754f03fcf62f06384a8911275b509493800, 0xcbdeb0e30016c09b94fa236d6db010ac0958465209ab472c95916b09f95e1a7b6e9e294b5c76c190db2bf9c81c669ce634cac5859ae146c0eeab24ba177c502752c0936eb91e5cafb0bd0fa6ba49cbcadb1c66b1ad369, 0x4eb75cb131eba9519db35cb6b6d8bcadb358d698e1b71167e9002d3292bd1ae9101c83e9b4c2b2fc22c005b0bab77d81b352c0c90502e52f447aa335cb6b6d8952eb5e0fb07d1141c66b8452f4000bb44508a000cbe061ae, 0x5de9493c283510ed9ae269b6b6d9b4b186721b81b9946660dc005b0507519db35c4d36d981dd5649782e8335bbe2810ca752c458126ae52f422cf61276383e81fbec60e80845800b61756efb0366a581920a05ca5e88f5d0, 0x9e1e5230ff6360dc7237c2d2d75dabff39c488062f823e0dc005b06b02309bd91b254726a810a4053e888e90e3592b02564654a14ccd7a8c6d95fce44f7528458a36681f4b0de10f213c7fb226aec6ca72464eac08e01e8, 0xb6e22c51bd329c8fc458001d36e69bd369ae1914cd403280006b5654f01c4005b026e3a6c9591118d600851c9ab482b025646453e88db6b6a1c69456453351a6bb5c76c6d95fce44f752845961668c08519e8bc21f4f814e, 0x4c85391fa640003a6c881da515314c93a9a2a0d85800578aeeb92fa00164ac8991b7cafedd4fa5f0002c95916b1382a2d469a495845ce457e6d960d2a5616dd3baad9f4bd000581b04a28db000b615167001d5074a93dd4a, 0x29c8fde9d2a53f39141cf8547616c3270525659a980057e6d960d2a5616dd56d7cb00a29a7800b6c3a6c881da7f4a54fa78a94bea9430b532b0668991506992eab3367cd380032f798cf8002f01284a999800b60014519e1, 0x23840504a5e960404005b047628c7f961bc21e5913575de94809052b6b6d988b3867206db5841348dc8000716ccab6953660016dac8a9f5826467226450775599b3e6cc002d8071b6b6d874d92b22ed9aeb4f322ccc51a64, 0xb3ec8590800b6028de994e47edd0005b01ff6d6db03726e3a6c95910200754fd1d53347c9d2839c8afe72d81b048ec290122c2c0977dac146732f09c03e17693a8790dcc6d913766ae329b92d65cccdc7b1ad2c4f5572326, 0x2ac01d5321a3a0052b0d09cb2c6461a645290e484bb91a6c92d10e1fc72da710e000cbe0334e000a64ec46c642001aa01502a002d81370e2be00808c06ebd07f81d69cd4db3101a54dd181b24129741ad2756427b080800, 0x7ec50e1335140b948f5d007cb547b343170038c25b5b6c439db18e6d2438005b00e21f59a5e04329a57c2adbbe0fd8a1c2bbccd4501c0b2364aea5d06787d85d160686d100ea0f1fe5881f3235aa934028e96b145c93826, 0x5e84043edde66977ee833507d750b133c49a7d88752a53e49d3c5733654611d32107c000b12223d291e399b200058aa55725f47a523c7324e00038af85e96455690ea7f4a54fa78a94c2d7d10e0016c03eddebbeba99a160, 0x21c002dadb61d2ed9b490e4c86da7c13a34ca8d3d585b0d4a14b90e0016c07fb03baac91785d066b77c992751405818b0943d975d7283f5d4b54c20f617003887000b60015ba5e041ec0080800b600dc9b8e9b2564446010, 0xbc21e591357636bbeed1ccb58381932e64e26b6582e4448c5000303ba9756e8335bbe9d5269624747b18e33c3ecc853d000b616454f8e903b47668d1850643a94a785f54a185a64607755925d066b77d3a8a03d84796a934, 0x12ac580052aa7eaf1ae518a3e00487000b603fc9b871b6d6d4ca2f80202301baf41d364ac881d07c440720fa2034a8872994f45859a5ac146732f087d0f2c6d8a16266ec700e1fb35a6a40644e4e20f8005b0146cd03e961, 0x24e002d80ff607752eab24bc09eae8335bbe9d5268a02c4580f65d723cb956ab1c6465e81fb3c60e2e0fb10e18f4fe94a9f44a9e28c12749086d7d4a021c002cf8c718e0029410e53ec5a8e91412b1b08700053e8968ec9c, 0x156d5c93b142291684ad1d8fa8240dae46706b56b2e607c002c8a9f1d36480ea6444aa668ecd1a30d7141d292749e2a62fa628002d80a36681f4b0de10f2c6ce65ac6285899bb1c0387ecd69a901913938a25000df0b4c5a, 0xc0afcf73c5628002d841f2203ea62b004e54a88700029a5894c93347507c55800b604dc38db6b6a6517c0101180dd7a01d00a3a6c95911fe0f887161668c0977dac146785ba1ccbc21f4e05da29d4a93a87947ea7d8db22, 0xbc2585920df5b7756ef96266e6dd9a9605ca5eaebdd463858d005e041e5e402c889148fda8b5763a06da0a1e37ac3d780f462c002d83352c3756efa4dbc083d8f5d400a440720fa854c02443a5a543401716f4e4efa72c5c, 0x6eabfc5492a67cc58002ed1522a40059fb5add4005b009f784b0b241beb6eeaddf2c4cdcdbb352c0b94bd5d7ba8c70b1a0023c5e6dadb663a06da0a1e61e3d0c22f037a7264eb5a6b863975bdb6cc00197c056b4002d804f, 0x2470704db75490b444d800370565f0b750016c1035df2c4cdcdbdb600ad31a8aff0368fc950f4688cf9060a98b513dd29dd30f3961e2bf6cc002d804fbc2586eab241be4798f5d45b777cb131c3f4b4ca6979b6cc59b3357, 0x1a03250f4977e72604d08a0016c027de12c3752eaddf2c0c906fae523cc796d9626387e96994966a9360015c29acdcdb97abae58d00179358076f020f53e9ca8ecd1a30a0d8b3666aec740db4143cc3c7a2f037a7244535a, 0xb6d6d4ca2f409f7859a961bab77ec8d9249ac906f91e63d7516d9626387e9699491565359b9b72c0b94bd5d72c6800bc9ac380076f020f0e2be002b5821c7698a4001374aa9fa1918e38c452f0666d4c7a35da2f47587815, 0x12d4fe94a9f4e49e28ed185f42a69444f2b820e4089600167c4b0960016c027de12c2c906fadbbab77cb133736ecd4b02e52f575eea31c2c6802dadb66aec740db4143cc3cc236912b45e8ea780034a68f8c7136002d80e9, 0x41e588b05d749a7008f2e55b6cdd8e1ac2f46dcb19fa400b4ca69491562281316c136d317f81b2543d04b35d6d24407d1816014a94fa72a3b13c9903e0016c00db1d09f784b0979baac906f91e358b6eef96263858172dd4, 0xb220dc0283ea233428aced3ae3152b303bab782765d0bbe83c76283460a213ac85a554fe7702e4ee2ec688d636a0dc005b00200741b80526e3a6c9591118d62db5b50e26517a03e09f784b0b35ba9755925e02f377d8f0df, 0xac81593e57121c000455111180428e4d54ee25a772854b626c003581ac2ec2b096001446dcdba0213401b88cb23648840e929f3b000a9f9dd4aa9fafe4b76f9569b607cafc45000a2b3e143aa79e80f8005b01180400e937, 0x2c0022e833541e3b1a18564ea28089485610b8ab98c023c5a11536985039073b5d25848610808000a8d53d8329e00288db9b7496c91cf826ea8d53d8326e000db03e9f0afd51aa7b0b612cc27026e002df2ad246001ac0d6, 0x2d0e740400003c9d8d81b0001291ee9bd2a25a1fd9c9000c64851bd000b2c8510a0016c0eb8ec9486040000f06c0d80000f496570003194da484005b09a0ed9ae4ee03a014b14e357d446dccf8af675c62a92607755925e0, 0x4fa9040f800b61446dcdba0033b94290eb7ca1c6801d00a58a71cd06b04de9529f29e02090a64607752f0160ba0cd58320f440d0d3ac8d61007c6015c3ee0d8bd35104060685a92b36b5e5997485ce94739c93603e1fd822, 0x42774d003a726c2d0a546a4abda4b000aa55557b392002a55724f24dc005b9b749dc9193a03e002d801d00b38dac2bea236e6dd0011a13b94290e0115180fd354b69a5ba12307d782c128b41e8669948c49002000056, 0xbaac9181b3514047917de0440c1aea12150e58ac2cf658d5e52826d9486f5391cd5a6534a5c19296002d85e0440c92eadd46066f8fc49464e7dc533517dc081390003603e0fc1fa5a6534a5c194da002e831c8d0cf0fc1f8, 0x12d6f80f9370ad4d6b9a79a3092d32303ba09d46894b010000a5aaa547614a5800b61444029214c978107a20302c9181b35140581a1bb66b96e685a92b3652d542c99675e4ae28b91afd0170fa6c239db6c2e30e52c005b0, 0x5c841883b0129007d25d356e825a7728521c0200001003b4444d808bbf7546288ab736e9ac0561ad6f93214b5424e9258009dd5313e94b000d71db1326c607c000109c6d60452bea236e6dd4d006e2300e8089d8a1e772a1, 0x69e646722ad002959209b6a96ac53e4e621c001ac2801d351a9fd294f022aa54d1578a669409b0016452b29fac0228005b006e231ac01003b340450550a026c045df0fb755a83025df6b0798e03987c2ed2755cccdcd6840, 0x17127cdd1b91400000f2763726eebf9b90016c2eaddf648c0d9a8a023d7413ac577f64b16a9ec2f2c748792c000a3ebf57d55af22c158d496a39495454e40015fcf4b34b2567a4b000d614010813764ac8871b6b6da8b864, 0x5a62aca48ab0016c1348e921164ac881d0029584556000add181dd4baac92f05d066b77d07a194ea280b10d02c175c8f2e59192c4bd24848c8a8b8ae16a30b5abba51ce9ca735554844b0e7ad56391c05d03f5b6cf1a2430, 0x4ea13c3cb721fec6d912d66aeb999b9ad2c4b91932244129c52f4b0010002a2d4651426c003585003a484592b221c40e89b21c282724d169f482a2b741561c4005b04f4c0eea5d564813d9addf63c37d2696223cb6d8e1fa, 0x1be0017b08ab60c785d000ba628050000114ba850000bc29d445000ba61c43880064b75c38800ba6b541b800b60231ac01006e02140591b2442074871a5422a724d157eb06c15811368ed4c961668bbed60a31e67303edda, 0x170038c71a86de6e40011e6602e05c000ba62e05c0005ec2e05c00023c3d87b0003724788f0006504788f000ba64788f0005ec4788f00021c6e4dc8001be6e4dc8002587c0dc800ba04b0000df21c438005d1604438000ba, 0xba36c051a4200167c5b0b6000bb45b0b600037c2004000037d1da3b0006eae88794760006fa24448000f807d448002ef5d03e00006f9bb376000dd04f376002f0dd0374001db35c0aa1417e8a106ec1438b1c68e0fc500f6, 0x2fa5f4002f62fa5f4002245a2b54005d35a2b440008a678b44000550a06e4dda241fec7194a3b2c41005b27a69a47d8090729007cdc8001be41c83800ba241c8380023c47c8f8006909e93d000484c6d3d0004842e921000, 0x13e27c003b66b8154281a831cdbcd400023c3d47a80023c534a6800ba60f01e000bc40f01e000ba6c6972ae500001d7b3275ca002e98b716e000038b716e002e99ec3d8001929ec3d8002e989412800003894128002e9b1a, 0x4b0f800c5d40006fae65cc002e89fb5cc0012114e3f40006f8b716e002e8a5216e000dc8550a07e96aa3b2fa2517e8a13d8c145bae55a66dc1e34729a3d5001a861e879a08b663a27d7f94803e07c0059f13e27c002ed, 0xb7c220dc800af93f15f1b900151aa281f350000dc81f6909e85b9fa448b99752f423ecfd7990768058ad7b37350be18001f00037d80300000bf988b00000bbd81dd05fc0006fad65f00017a09d5e800039af400037d752ea, 0x6107d159555628002898c5a07401322bfb00c20002e14f939959a8f563609830006e89de6ab0300160981a8834ca84e4cf651d4a158a225ef4984e1c900144e802f755ea2e933030016c00280500000ebe1b957d6eac057f, 0x32ac91322499aac9c0057c63cab992000b015fd45b1e0000769551c5823167093a36d47d8b0006294aa8e29f9a2a0541d166280000eb145034528b0c54655814eb14000b1c0ed139a33798180153b592b02bc18b5c28b306, 0x9e9d4a75ac384c08e02522c20204601003ac9d40d14a2c315418805114729056034f34d818961761ba9f8d50eabf1db0ae10c3281db3c2da161d1bb36f80ec0032eb9edf59e00058ea669401da273915fb1657952981d70, 0x15ccc9311b57f61247c3385ac05e5420742efcd0b8004ec81d038006329893100058e0204601003aa669403b002a7669d6053f4a95e27e6e94586b570502c91321959f0afde403b0016c163a99a514d851b340fa3cc3cb1b, 0x200750b90d3c076d2e11d4c72e642a361f0ff4f00006324748e8005964748e8006329712e000b60cd03e8f30f213c5194e8f7164eda368c876c005b01b0356dcb5c146cd07984f1fe1f43cb226aec6d3ab023800400ec57, 0x6681f47987909ec0a69ce65654067bab11b0ad6c2a74b34780b6a3e3b6754f3bc13aa002d85b99a428d9a07d1e61e58d94e3b69708ea632a6ff61f8e13b60000f1692a7158a9800b60362dccd2146cd03e8f30f2c6c2794e, 0x9e9d4a75ac384c08e02522c207540d14a2d34adc8c545c75c40288a38c0d3d8d6ae03543a9d50dcbf05708619515d9e16d0b0e8dd9b7c0b0002d801003a23004514a2c3168e3031ac1d6b20803ae28ca722eb73516a33b6, 0x200758a03ba8b5182c0799aac204dd7c4c93e0db3c857e0ec000080b144c460106280eea354558e07462d1cac0c0d2da9dac93915fbbc36c25960ab35dd3d83c800b60230040106280eea2d4676cb1c51b340fa3cc3cb1b, 0xac75c1832b0ac940d601d5000075ac5929aa16270d131953454fd2a6063582b570110ac0db0ca0013866a81d0f26d960a64a7d5f18f28a1940000eac55174f9642c1a064e84dd550f2002803c857d3e2be2640b00000408c, 0x10231ac01003b44c2c0c5a39481818d612c15ab82bcbcf591642c0a7d4014c888561378db0580000228983bb24231ac01003b3542c0caa8b45c2b1d59a21e54cd1f5422598b3740b000270cd5a2d649ac01d002a7e95303, 0xd600eac819540c9d2be3aa328004d3aaaa3cea80053e07560a64aa75fd5f0ca001649ac2835114aa9f27b0f29de8a09c0b8006734d334c25abf58255a258002be51f5f2c0d3255a1586b09600035ab80560f20001dd92]
private def sub_c_0_3 : List Nat := [0x11608e483b12d44e802f7110abd45a77a314a94f896000a214189634d4a9638014641604b000ba61602c00000e2ac2c0001be0ec1d800ba20ec1d800010231ac01003a0eec905812d45a6ace150e32a95374ac61e53c83b, 0x1789101c90016c09092100037c650ca001745320ca000d60461a80100404b2beb02329441a600354d45d18464abeb9896000af8085135ee2ad45a999c979c00ab1aaa328002be9bd3440f801aab47d478ab000d60461a8, 0x12c328909c93b6604f051312c0009081003a014651db392604041e01387800001003a014040ca242724ed981a281703d1e000174c3d07a00001c3d07a00174cc0981001788c098100174ced9db001789079db00174ce49c9, 0xb6075ceb8005109eeb854e4ee79e88a0f000a014e1e79a9792734d351e79c0029c50139cf38006b00404600835025a8e52003e7804b0003c09eeb85324ee270f0000a273797ba77532594f00006b0020dc88c3500400e805, 0x33668932a6a8a0990000df1756cd318001740700e000ba42e85d000484c892e0001be198330001be730e6000258730e6000002d217ea3647c0008f23646c001102e746c001105d23848800008a66a880002c351f4a10b800, 0x1c0a718490423e994c80b660241cdd5af1e8608c9c453040006f9ba374000963a83740006f904208002e89ba208410000df538a70005d164ca70000df1c0380005d11c03800023e4488ed3d1cc0025898e3375cc071319ad, 0x580a201a20f3aa8c80098200144e779935ee9dd1f0795800006f993326002e8ace3260004b5619ced628d81f0ab48107d139de75d7ba770021e55e56442f46a7328647c6ece60b73f4890330ff5e88ed2e33f4f427da0264, 0xba6bf17e00064afb57e000b3e14c298005fa92050b48578c72632e54d6bb8005b04d69ac002202d0b9c005d31d83b0005e21d83b0000df18a314005d118a314002bea36a213da0f3ab53800ace000d604b4e757d46eb0982, 0x142d202983f5a2bf0f4c6e6040011024748e002e9912224002f108a224448000969ced60c12cea273bcebaf74ee0043cd4957801462b485fa284edb051d88f8388d0490d1e52c855cf0a1d2aee0a60fd68afc3d31b8c1000, 0x5c8b90000df610c20002febb4c20001d75100068d29900a315a42fd14276d828ec47c1c46834794a44a42ae745d0a1a8ba513ec098e1cf3d8234ed4607691d423046000d502304600174d8d08d11a0019288d11a0017ea47, 0x64a144288004408e91d000b720050bd1a9cca654452653f4a90999351357ec0a9d54cf216bd8c62c00000ce7a368890bce651144c2355f47c990dd9cc448c20700ff476c259ba7a35a1017229c43484132a6a964c50000ba, 0x37d24a4900174524a490000057e8d00a34994fd2a513604d32b1510c6d91000002a7d4ed2a513605533c85af6318d800142bf400a994741458e08d5a65349993b8361440011e2764ec0011e2664cc005d344014428800, 0x215428322376890c9a491fe8ee955814b89e94f9a613f4994428b0b6f22cd59b6482f99329c23ec0483948294da0a40005328911da7a398004b131c66eb980e26331e6b4cda654bd12d930006a8c9192000b3566c3e324, 0xa9cb382cd51a2884d6700012d39e8db58305546b9b14abd3bea72884f288a7851442e84e7306da54a8a941820015ce73d1b002c528a5135c2a2147ce6628002a8d7362800673abe37346d8b1489e0b857128f9ccc50005b9, 0x59c004521d75ee64d7eb051d978c38ca25c2a6947ce6510c5160561abe93c520005ef46ea8b1462800000db43ae84cc9d5f5fac14765e347c1c6512e1534a3e934e6636a218a0006b14468a513148a20f38a400139eaf4ef, 0xb04a3d820000034457bd1b03f342a2cdb326b85a42fd142a6a6d28846083ea8a131a157cc12c063899972ace0016c13326600174d602c000001d98ac000174cc118200001d82182000d604b51b03f39cdcabe305516a0db4, 0x3be16c0010e776c6c0010e21c0006f85e0bc001aa05e0bc0006f880100002e88801000017e8511a0c580000134d39a69a8f53360ac0558a4c9251f31400000688db9b7546cc9a135fb526af8d0b7c14544cda51069a734d3, 0x6094a94fb14510a166d2d05336f97085babe014629db5fac147607194a16c0028503ea01444da5334a15d8015c3444eb94857cc58dda241009242f3261fe8eec125c4f4a2c2d89f9e8f22cdb24636a70eb11f4ca97a3aaf3, 0x5341666885900146ceb2999a28c9445519cd3d95529752d66cef80051f55ebe9d600137294285290001ac096a3607c522809a144400ace0b683d3bcda0f2a655e51a0b6001ac096148a0167001a22bdedcdba3af46c0fd51, 0x3ac9e47bd71ae648d078006b01656a1a811d46c0fd4150172273cf2372af944d819f0a46e3dc512ca1c7ba8f58734ec2ae814800289bc8b742217c89600146c460089c216c0035812d46c0f8a450016ea722229077ea2cdb, 0x11d46c0fd41148b414d4dc50ec527c28d5135fe7eabe148001ac0550a0a454ad98a102f8698da628001ac0595a86a04751b03f5042a850a2336add2879b883c00ce65213a27c29154ea62cbd9817c34c6d2d0000a1e8dd4e, 0x690a1c469cd3b1195938004408bd8d80003ad607bd03586af8ea93a5a000288db9b74291ac0595a93426e810a36b4143cdc41eba400cf634ca3d4858241e0026ed11b72d626d3149f0a3544d7f9faaf9680006b01656a1a8, 0x636c9e8e8011a069a46cb33ee609a8894122c704f9ec11ab958ead32145349dc152180000dadf21e43085513214002d80911220017eb1b142a1d1d3275a64ad98b27000a64a6933824cc40011e2564ac002fd474a658d8a1, 0x3a0156a503a00484652fd3b6724ae48d1a13454cde7a3e9f05dd7355ab40001d59ef4006c10f9ec7540001057c75400d5321f3d9552a9a1e7540057d0c6af88780003a015ac01f5a8a1d68121194d217e8a160a76ce4871, 0x790a2d680006b01642d81f41ea00dcdc8ae35cd7c9239f0ad2e3dc53aa00055d1f5322ac003580b216c0fa0f5006e4522d4020074861d55a02ad4cde7a3e9f1508bbae64e9568bb000d602c85b03e83d400a4372040861d5, 0x4ca9aa59040000484009230f3524028ca5fac14ed9c947c1c468347967235771746050b9d2b31000880ba1740000066acf8b02f2153aafa194994ba9faef4a85f0d35be3696f800568a8ea42df000a6570d71ae648e7c581, 0x48400805194d6da40a160a76ce48d068f234ba03585ce94cb3028be990b1a6400174dd8a64000b34cb1960007001a8350008801a835000701941c00000051f264376731123081c03fd1db0966e9e8d68405c8a710d210, 0x9ce2916a5139df6e6dd001156755321e74f82ac003580b2b502d81f41ea026a8bb9de00689db9b74755708a49ceaf9681b90aa1410badf242cc69529fa4c102af80519453d7eb053b672687871966a5ebb8be1a636932264, 0x41ea016a0ab11d3c8dcd71ae675556cf8568012da5ba9d62ec80de33aa0006f8bb176002e8b74176001ac0590b607d07a803722916a4d517739c55a8721879ea72224f285eb8d731eeab4558006b01642d81f41ea026a8bb, 0x6b01642d81f41ea00dc8ab14944edc896512164003580b216c0fa0f50029289db95a82ac474e757d3c8dcdc89f160548896b8f7144b0003aad602c85b03e83d402d415623a791b9148a1c862793cf538520006b01642d81f, 0xacb45884513b736eadf5e512cab6b629f5833904b0000b35968b108a276e6dd5be0b6be6f2d29b2364a7c3c857e6da6edc811ca8d5a01dad80414fcef12c002e3dc511c0028b108a276e47488e5133bc00a5655957c2d800, 0xaa34a6c8d92aca8c93ba7b3bea6a88ce4a8ad3c520000b35944b0a4a262ad3bd51a382304b00012c16474d91b2559689a77ad8a7e77cd19c82301dabf582162c15811362ac000960b3646b2908507452b62771480002cd91, 0x11646c92ad24600edd19148aafeac1d50002904b0080b34a474d65a9d57911528156a8e7c2ad56000cc890c0003a6c358552e2ac00096010166b2d61aa295aa70a49d0ab558003322290000591d2258045614ad53911528, 0x4454a055aa39f0b0672108a2b6dada994322d6c6516249c91da41495a6234d91f6218001101b2364000a6949283090a480023c504a080023c524a480014825804059a523a6b290c00295aaf9d59f0a8ec28ab57546886000, 0xa222904b008a523a6c8d92a9d579192224f62ee944e40b0a6aa2b4f41e002d82693ce000860a412c0202cd291d3646c929f50753a68ce4444afd60d2836c77d4d54532200052096010166948e9b236488656cae6a7ea755e, 0x5a000192adb5a00017eb0568ed20f61638e29a4f91cb9cd24902aac00174d02a0500178902a05000cc134a690016c16ca6900088121a4300160ac0a5d4c8001101712e2002e9a19432002f12194320002cd65218646b6277, 0x3c798f300075499e3e25a000bf4502d02a254a2b9520016c12d151000478710e2000544713fb1c400269d1a4fcb6c000a1afeab18e0535a13247f9195b308e0992a558002e9ad95b200003af05b2001982d05a0002e9ad0, 0x142c14eda191a0d1e461aa2e291a16b5174a39c4fa6457e90d562db156548cb096000022af80515654951d8d2a40014bafd60ad1c50b48a236d6db28f48a9767357717c34db60e2329348a931c9907688ca5a802798a9000, 0xcc9144883280011023d32200007a2d2ec00110176218002e983907200045039072002e98a4148002f108f148002d831f12c0002c8960b2002b2d92b234a44b008148430c8d6c3ce9de88a0f00295aafd4f3aa0145dafd, 0x1c5345039b71095d6f80023c95d2b800ba682905000bc4829050005100d12d0005fac15a3b4807e14d7e0371ec8b5839b701c282745e551b5f2bf852348eb11e8004405e91680003c778ef00003c770ee0001c8df1ff20f, 0x7928f4005e3b688f52d3315be545940139085440029a9a60057eb0568e8b41fb074146dd1c8a14b4b7d94013922cc4005d302604c0008abc404c09800ba6ca19400011408d940005fac15a3b4807e14d7e0371ec8b5839b7, 0x522a16c4d7ba74a48ef000af8af8dcd7f50022288dbe2ec6e4005b9b745d8002fd472a6982b47bc6285a45b450d4a13e859a9ca6c4b0a49140e4861763230b0ca20f74a434ee1de920814bec992a2aa4f206c47a0e4005d3, 0x36ec1c1f83c638800f618463ac3c5b21e682cd4002fd2fa280c218601c618002fd60ad1c388053b68f6154ab5becc4002202deb7c000053b72211e800440718e300037364c01d7fafc22157abfb7d498bb29a51b3f279cfb, 0x5964e09c000ba6d41a800000ed41a800065f039a8000ba6d3da78005ecd3da780065ef69a780023c518a30003801e03c00063430861000660fb1a18001436d6db33147a6291fb6c6a26184fb356780017eb0568e8b4388a1, 0x172a34e35e7af62f869b3c3dc5f4c303f140db1729ab06e0387b1de001602bfaaf57f49adc2fd60ad1d168a16913f288db5b6d5fa7dcf39c55f0dba0560ed0c1f8c2638de4469eb0de1e169bc728c770f734f6a04e0f7000, 0x202b6ead1ee0720013f52850ca85505943dc002c057f55f5fa7dcfc3bd5b2ca27d57f6e2934d25354a28d2a03bc0017eb0568e00ef1b48b015fd57cf35236d27e511b6b6dabf4fb9c4a01ac568b276253c2bfb7077a9351b, 0xafd3ee7e57f534c7946cf86794a13ea7c4fc164ef0961492bcef00050ca16ca33c001602bfaafafd3ed5fd265340e54227ca500e4000039e6a46bfd8055eafe9328daf73e14d5b8bc73f288db7b695fa7dce29a4b741c9de, 0xba27d4fa800b2964d4034b00037cef1de001745a59de00037c1282500174412825000908480900016c048090001602bfaaf9f94441c9dea314996eb4f53f652c9a80072002b0561020d3c0003900778d7e87160b3cd48db4, 0x13e9e85b9ccb6b6d8e8ae66c698d1891f66e41d7c5af600ce4d5b6c6cc0006fb396720017f33967200007a31462001214646c60006f9d13a2002e89d13a2001a5b536b1649403610007e84b1f565b171a98001be7d4fa800, 0x9c5602bfaafb6e0e4dd9fa448240128ff2d68ed2e1de4f427db0abfb714994d28d9f15eead010119535a9a78ad8a02f3d894f82f869b66638ca4b10b669a47d80907254529b003900034c5f1fa5e8cfda02244766ec7fa5c, 0x9f15696d9ee0720028c2329d17955857cafe975b40006cc014ed9015d83593c2ec00174d762ec001789762ec0015ceb92786cc000fd16b69a9e06b5723bcd34001fa2d75cc441de69a00001cf35236d27e511b6b6dabf4fb, 0x5a65344a17db6b6d8323b61c8295b4aff66a27dba80076d6d6db2fd60ad1d16b480a60fc502fc60e0dcdb8f601c610c73696e80006b5714f0d340057e9f73ce714fca23602bf803b68a441cb4dbc6d997634f5bada14d28d, 0x60a79d0ccb16fa001195189f0ac1bd800006d3db42dd6f20017eb0568e8b4388a169151aa2bb66b96dadab742fa2518e1b73d8234b1a005a6535bab5d254bfc4fb1d16ccd5a0b6943c63987b75000286a35456b8dd18e08d, 0x16c6b4ce16262adf88f8fa60241dae92a7040006fb7e6fc0017f4366fc0006fb0e61c0017f30e61c0012130d61a0006f9e83d0002e89e83d000288cfc6cd3cda6ab407338ac057f6eaa2dbcb7b00a76d6eb7d6f20017e871, 0x4488ecdd8ff4b827d3d3083983814e3094dc6b65a2e4442884003794488ecdd8ff4b827ebf4fb07338a88cfc69ad985dcd55109e9a79fa48c7a05b9ccb6b6d8018019a2c7aa354561ad71db3696728797c30e684c259b984, 0x35a5898a91f60241dc592a0ca0005d3ce7160006f8650ca000e20ae15c000e21c400037ce21c40006ed120ff4769713d09f4caba94e2e62c4c71328004488ed3d1fa398884b131c66f3197301c2da98cd29ad4dd14dc4000, 0xa9d5293c315000b7824048000de51223b3763fd2e09fa233f1b357e9f60e67134d1773553f2884f4d3cfd2463d02dce61e7b6b6dac057f006e096db88664994574d163c196a354561ad71b4b3943cbe187342612cdcc20b6, 0x1be0b0160005bc0a4148001bed09a1000258e8da10000cade51223b3763fd2e09fafd3ec1cce2a233f1a6b661773554427a69e7e9231e816f6d6db57f006994574d163d51aa2b0d6b8ed971b696728797c017685568242b0, 0x8ba5b401001421209722e634a6b531c534dc008003793f538a88cfc69ad98f41e748c19486b158ba5b51223b3763fd2e09fafd3ec1c8bb9aaa205bdb5b6c00e68b1ea8d51586b5c76cda5a1339052be00b80266e0b001000, 0x612cdcd69625c80b180907254295ae8410004788302c000ed9ae2244766ec7fa5c13e2dedadb6600ce19c8b66d2104c70170000e6bf4fb9c53f288d80afed99a69e76f2730fd2246102ecf4246476d3e6aa7a4fc19486b15, 0xb015fc012afb6e0e4fd0415176e2935186961954fac13ce7a12355a20c020328003f4258fab2d8c241800580afe009578399c54729529f537499ac59163c6a0328004488ecdd8ff4b827d841ccb6b6daa35456b8ed80baf8, 0xb26159bc80062b4726aa3262a0028c2af0722206b06557ec36e1a9b5474a9bdb15000d62c885661a0006b563537652c98560ca0000ed5e0200e400580aff4467e039004abc32b755176e293518696b754fb4f0040027e511, 0xb94e2c000df4e89d0005d14e89d0000c56f349986dc3536a8e954f8560e20000015faa99a78053b6341bcd2661aa6e952bc436e08002fd60ad1d168a1490bb81fb0736e86e4f21b00174d0da1b0017890da1b000afd4fd94, 0x76cd706a87553847d8090714a501b1388000008bb5beb8170ac057f11035abf57c62a00673552704e21a7d1c9aaa21c5a7f50c96d8a800716a757dd930ace2c0052661aac1625c35e29d2bdab5b1366ae72a5b9b422e65c9, 0x38c00061a131cdb80d0002c4c71953172f46b40d313bb05800ddde3f60f40600c00167c0d01a000c659b5d709ed58a71c5b54cfda05af5e0bc8b0aefb58d5da51c20340680032f034068002244766ec7fa5c13e9eaa2d46, 0x31cdb81e800034bf582b4745a1c450b48a8b519db35c1aa1d4be8946386dcf608d2c6b4d0014d036bfc4fb1d16cd050f30f342639b701b001516a33b66b83543a8a5280d880d800a8b519db35c1aa1d45ba247105899baf8, 0x20e6744f85d0a8eba16100139a8d51f4fa04273960000881250a500166ecd2b509e002df5c0b8570c03006000008bb5be1ad602bf8881aa1d58ab1ea8d515ae3b6034d217eb0568e8b40d83f140b958383736e3d8071a1, 0x880b79c50005b8b7d602de0016698d31a002e98d11a2001928d11a20018d082104001981c2384002e99c238400192ada3840001ed7f51aa6801176b7d702e15801115f8b00012c20e509a5aab4040464ec589720bd000, 0x5ca0dc7b00e07a8e401de30e25eabfa8db6800abf57c0025841c9d74263b251484ab4b9c68c2731a7ecc424a494002e9a4a4940017b3ea4940017eb0568ed201f8535f80dc7b22d60e6dc070a15a03fd91ba51ce715079fb, 0x68e8b41fb0736ed2172ad107a8e401de31425eabfa8d5356d2c00022ed6f84457e184209ae24a9cd4693ece79bf40c462e13ae3b293c845088b24e46c3782080001e4ec6f0de0004408b1160005fac15a3a2d07ec1cdbb48, 0x284001a403f5ca0dec057f5a27c41ea8d0055f801801072585098c269e4f12500023c4f09e0000020e450b4807eb95680ff646bf582b4747378c38db43ae84d2d0ec945212ad1fb6a0b9c080d121b3b1ee0921840017eb05, 0x5ca0dc7b00e1e8285919c214b39a8d1254fa50a73cdfa070628c81050eca110cec6ba2489280054c731123084ca9b870221612840d6ae444200000aa64488ed3d2653985898e3375cc071319a535a66d374534dc0008f142, 0xb2c80100001602bf8022ed6f8442fd14035982b4745a0fd839b7690b941b8f601c685680ff5b20f546a9a1aa1d6bf57c006db87236227c92a7351a24a9f4c74e7a3e040928005a03fd6cafd140c15a3a2d07ec1cdbb48, 0x1c3d04112576c8b00096107275d098ec945211a7d5a5ce4f068c271843909f3d21040017eb0568f78c50db49cd4693ece79ef37e8188c56ab84eb8ecb869fe93c84522a11162e7b13272138562003921022c0009d880100, 0x22ad80442f400092829ac04f8001c024a494002200564940033245039e140c2000bf582b4745a0f51c803bc61c5a417aafea354d5b40045dadf0d6b002206adc0b855fabe03f140b41689c25cac1c7f9f106e6dd6c8f6, 0x11011cba046001a40946392e8f608d5cac756990a29b049250005fac15a3a2d40a5e9cda572a0fe8b3cec02025e77b5e1808b0005d318030000325180300002ed12e25c00150261444a80006505ea4217a00174cbd17a, 0x63a2d9a0a1e61e08e745e551b5f2bf852348eb0220005fac15a3b48142c70b1a2d0e25f4dba0012827cf631d16cd050f30f1e8b6446a9a27c969164d349408dcd9502ceee2761e402158411800ba608c118001156c011823, 0x844391be2df088208000a1104c717eb0568e0f51c803bc61c5a457f51b6d00157e0025841c9d74263b25148469e8b9739e46a230a13a0f1c8df16f84427c0009f09f5fac15a3a2d0e2285a45b4bc6544beb1c36e7b0b1a00, 0x55fabf80351a208c993e2c3548410001be4f89f000ba2bd49f00007b5fd46a9a0076d2c00022ed6f84457e5fa28582871bc62951cb47104c7046ad329a5189f4e6aa54693ed033ae84c764a2908d3d172e7442d4461427, 0x346268aafa32aa27b28751054041000a2b4593c1500002080183d0045d803291b015fedf0881ad5fa7355228cd3d10cd150ea228ad164f0518004e6b6824002a133b6bf582871bc73e255a2146ea1e8ad164f05180003d, 0x14c002e98ce19c001928ce19c002e982e05c0004502e05c0018ca554aa002e9943286002f15b028650c004f7af29e04422c000ad554d0b9ce9e0b080050ea20a8146000008bb5be1ad602bf8880060f40329109f5f841146, 0x2fada4db97f61e06000354030060002cd324648002202d85b00000107213d5434f28654268afd636284ed80528c8f64882e47e6dcdab519543384f83f14c9292b8bd19c002e9a574ae0017b2574ae00197bd14ae0018d0a6, 0x174ddd2a60000fd959624de5725ea570010aa161923fc0017eb0568e391be16c7f46d4002763fc338003b66b8bf582b4745ac340083909eaa1a79db00aa5a688d50ea50cdea5519c5b1b742a3250b1d344d0b40601f8a6, 0x5b40017eb0568e8b668d180723e0671b03fa6d61ac393247f4003307eea98002fd60ad1d16abf61a541458019a2c6ca30f76900e427cf6550d3ced80576c0607c0ce3606d6151fe74a6492ac7574c95ce985a0f0b9553018, 0xb6835400839a31345579469ecaa14b2c969e24002a133b6195a42fd142c16f195057ec6da3b0d53658687d8d4593700c5211a2a85531fd2866f52aada1c85b0dac1239a53569818000bf582b4745b0a8c944d07e5f62703c, 0x2ed6f86b08807b6d003291104a2c0c4e6aa451a68a2169e24002a133b6bf582de39f0294683472c28f4da96c74b0a8010005fa29450b4807eb45729f18e06d4000a1690c72642e52c2584005b04de5840028b1ac2214884f, 0x120014ed8be5fac1438de31812ad238d068ede0a4c8845a1681316c74d0a8c91b2000700130260008801302600088850afd690b1c411495a6234fb1b22920011024d10400007a3507a0028ad164ba06000003aff5fac0002, 0x5895c11100300ca44fa5b4120015099db536bf582871bc60627c3474f28dc00a3e1a146a55a3d436a694803d2d95b2152be74b64ec4b023645841e8004455f0290120b200eda4d15e33d000840514ada7355269f37acdb24, 0x3e2000091bb398891841931fe8ee8ad164b96d9b909f5f0c259b9ad2c4b901630120e1f8da8002ed6fabe0021acabab82223e81002c80300ca451bcd19f0a693fd1aa50a817dd9357c58400176b7d702e157c00435957059, 0x1d9546a494336400001db4af8bf582871bc6060eba881d939913ca244e001115b45867da9451b520a38084f803a75cc9a135fac1438de31d8d3e5123e4f33911600042eac4fb00048b45289a874f2a067dd26586ac54d528, 0x37d21cdf0004408e0dc800ad86e6c9d730b34aabe0033e25dadf5c0ae0222e1222b86a46c49b2a3579c00d51a93390482134f2060d90000075ccf8976b7d5c044059b8170ae1a91458b12da57c5346c93c9b5bc6061139d7, 0x4359575703e89e67aafd60ad1d168181d875d184845102842c8062d86e54b1be84e7c506980873258db9b90009d906a0d0009d9071f1000bf4bb5beaf80086b2aeae07d0032799ea060eb8ec46121213ca137238498262, 0x48b44e8a57c3e95c13c96100000abe176b7c3595703d03b5240803d0005dadf57c00435957570444164fa003b680f5a78402c29e4da8185fac1438de33ae969190ec4fe91cd9551ad8afaf3d932926e65103d0005dadf57c, 0x30acdcda81c0180300057c00414809003314621b99b50008911da7a398a1cb131c66eb980e26335a6152c44030a000698be4488ecdd8ff4b827d3d57c0041480929c23ec0483945294d9ca2800a314c800a8f5c26c800002, 0x7a00922d14a26a1e7da79364a6970859b695f28f1b9502a82b4d3a57c6e4002fd0e2c140157ca72afaca0961492bcdc80007a5842c80248b45289a879f73cc01db4af87e9120252d6d4cef56c57cb0ec453a17c34ca2962, 0x37c6d5988fb41c280d21ab6e66d4002fd636285a42876392e846ae514cb4d0012b41c002e9a004000017b20040000197bcf4000017eb0568e8b4389be36ec1c1f83c4006f8002fd60ad1c5097d01cb407b2d237c00001de3, 0xe2c16f1db495c6d40003d0049168a51350f3ec01cf35229e4d929a4b4b8687aa9018c9cda80c0000f401245a2944d43cfb4f26c94d2e10073cd48a5aa1eaa4084e2b695f0290125fb78d1c8d1372a2a94abe5876205f0d3, 0x1946d47cd30035393ca22a9e85e9456a5400300003d2c200c065733727e8ef16b0180001e9610195ccf380248b45289a879f600e79a914326d5939b9520a3e7c1e037200008002af934c00d18a3aaf1455e7a526e4002fd, 0x483532f1d4a26e404f3a7b432d3e7c08f5214a2f3aa0b2800c005d311e23c005e2b6023c4780063e23e5688f00037cd99b3001744d99b30000081ea45a2944d43cfb018acabe2ae514a3e981b90000f401245a2944d43cfb, 0xaf80080189ba6a88ab85be2ec916709e011e0000801d00600abe51aa5179c008e9a534fd5729b01952a8e4d548a9ee8983d000a6d3fcd50180000157c0076d01ece248b3ce8a513522a1e7d80c55cac86b1b99a8040461b3, 0x20838002fd1a00050cb0568e8b450a224906e53330736e23e4f08f000bf5240d0002864f3b0568e8b6462ee11e0fd839b900174c4788f0017890888f00004001802af80f447aae1acbeaa55be0025d922d149c288c1e800, 0x4c897556d80458000d5277a22b6c50a466a227d072193cebf582b470e32c4b8c2d1cee9513d584c891556a2700144450a4357eab122a8f43f27d138004ec87d0f8005b69f9834e69cb34947223000014edc8c4220000ed5f, 0x1ed0f51380036e79d0cafd1a0a7eca29d41c844d5277a220056d9db0e2c1402cb158e2851381045890d5fa3543f24a4fa0251c8e26924f53489c005d34708e0000074e48e0005d3404808005e240480800245afe8d400554, 0x28b53bd1144689cdbb0707e0f22a2384c8ab522d8007800050b1c69090d5fa3545917a641f24700018ca6c45800000a9fb28a74f3a0e3b6bf438b0543201658a2368e3410897185a64963a2d6905f42983f5f8c1c1ba27, 0x53f6514ea0e07889cbb5114716dadaabf46aab67c2a354f662ca8be1a69341e00065d73dbd24d001445322ad48b6011c000b7c48d7ccf8b86a8d1380053f6514ea0e43279ced8055fac15a38719623410897185ae94c92c7, 0x4e09c0002b656f5cab9a784e000288db5b6c8e17eac7104afe72235502ab67c2a3a0a9b2cba6fb309c02a05400174c2a0540016c0038540a8002e9a704e000003b3a4e00005f0d349a9bc002c94e166136000a5216447d69, 0xb10a49690003b6016daafd60ad1d168711428893da489c884557ac547e0ba58b515be27dcdb3530c1b6735285409c8000595376501e054ad29c951cf855aac122d7f0a800288db5b6d3cd56cf856e9c2caa6f4e4002cc599, 0x7a000018595374aabe0021376f85d83c2ed45289b270a80002c83c0721513b97644e0f000238a220f10c9e7a521654dd940a88c93954ead204163abf0b154e722354baa214083455b35c45d455a4c2abdd06546150000d8, 0xa0057e9db43634045800af8008094d14649e68ad160316d8dd9cc448c207fb724769717c09f612cdcd69625c80b1809070fc1500001003a00c0157c07aa2a904d0a2f47ee42ae0021668ea9b5894ed5f0542c3708bb5c0, 0x69e0155188b3987e9120c547e8ee7c2b04e542e8aa799e8adacd9452c49218e4c65cc9ad3180600000abe5c84e4a29390000075f0010123767311230818a3fd1dce14b96d9b909f5f0c259b9ad2c4b901630120e1f939000, 0x200f54c80655c35a8bdbe5145d922d14a2738543cfb5649051913700c0001ed7c00400c4d806b7c5d922d14a26a1e7da8fa6b384f0006000166be00200626c1ea99020074fa5702c2888bb00cb8001a955c258815000840, 0xa777215f4ddb289ee6d299a354a26e001540a12724e51100080000607b46c01245a2944d43cfb51f34c00d4e4449e694217a9f5a9500540000180157c55c35adf17648b45289cd450ea2a7dab251f4c01e800af80080189b, 0xa2d93ce40a800158ce69ecae5552b8b360f400002b7232924de500c0013ecf81eea8d5957db0555d58810a3352cd32785d14295ad99b30a4c01800af80080189b00c0f42cd1b514150bb5beb815c2a4dc24440316252a, 0x944abda54914000f7b04ac8b08000049f54ccd307aa2ca2a782a0150654f85d0a8e852b5b33661499450000086b54aae404156d571eeac8a28000049f402803242018e4afd60a1c4edcb307b4642a1501ad5c956803, 0x5e00014d2999c0514000024fb79401945a8b519db35c2c2acabed570215283a8d50360697e9be140684c736e006002734f6572aa15559b2c20000127dbcaa66699452c29ca7b2b9550aaacd945000ac9632b3aae91404272, 0x9dc0417ab06a3356158803000c0d833060000057e8a14806098d8916386f446ad329a4ee0ab060006098d98200088120240000b5de459bb34a4981800004068650d6b04bc81ed345ea0006faf25e4002e8b035e400020b75, 0x350c5c002204a0940005d306c0d80008a06c0d80000224272646b15000008908053ee8fe46b13000a8d53d95b30a49850009a739947af500174d8d0c618c001928c618c000015e54fa00c00ce677934d5929928b516a32f0, 0x12222d11465c0017ea5060ad1d169db142d218db174dac7a49b2836e3598381b07eca8000022ecbe58fdc3650000012b455a9de7c31f00000adca9ba54a2509cf863c0008f26d4da002e9a6d4da0004526d4da001ac108, 0xa8cbc17ab069dd464085586153e285921392c4d8aa926a20d921974b375e61729474a39ccbb2a9fa8cc1032e220ffa0d1d22284fd9b3831981a9b986a000b783506a000bb4660cc000cc1fa3360004789f93f000078e91d2, 0x3acc5c7bb2848a318000023b66f850afd00b3b27228c1ef3f8909c9626571a8b1505c5b84bc2e6da62063000a8b519ae3b637cbf43a8d5036280d098e6dc06c000025fac15a3de53b66f8508050023428d3bc53251463545]
private def sub_c_0_4 : List Nat := [0xa543306b1500a8c9ccace4242725634b39ecc19542aab181a80051aa50a8183000004ca156b580103a47b90f58755c6600000400c355e55e006c6b54a02031a69d285454a9943581d26a063000005516a335c76d382f28c6, 0xd43186b32a532516a32876754a94db583502aec8aa353f3e2722c10d4002a332863ed60559a86740028d528544a16950e9650ca800150036a668d528544a154259418c000015e53b6bf438b05006014350c653334e942a2, 0x346567fa994bca2d5751aa5049de430c002614a34f62f6b0832803000008bb2f25f34aae1b4aa354a1512f2000d614cd463502ada50001be784f0800ba2784f08004488ecdd8ff4b827d7529c5cc5898e0c600000801de5, 0x533469a500000579401d11b6d6d5785b75e4a8e7c0ca55a915ac2801d364ac8858006000351855e40013797b30a002cbd96b2ab24bd800b336614986a00000af28050061a8fd22418c328f0a3f4773e13d2a35e435adb950, 0x4a66a354528a006f2bbc5eac0d8ba459f0a9ebca97525429bd0006b0958d436d00000800b56532bc2a354528b7953e961778bd581b176af3e153d7952ea4a8535700091559b5700146a69a7d6ac0001c801a233a97827d, 0xa555c9515284fa0f6c158157cbeec885807c002a2d465e14440d0d64ef4729527f6b06a17dd9153ea0e722bf5826d80d80003406c0d00000579401a0e072005a5356533516a32f06af521b6b3a48ade8db03e442a3001800, 0x36a65ab35807cd3e8e55a4ef446db5b5500bc874ab4a509f5594f6572aa2cda8c000d606b01b532d580083907d446db5b5500bc874d92b22a8e940584fa2edb303db055e9592b89ec0f8003581ac06d4cb560020e53b8c5, 0xd2e9453058f5994053fb1aa49bd000532d5800d4a020359a7d1ca4956994511b6d6d5792b46af4a18336d696a01645666da0014cd28a60c194534baf0b214959bb14a4db68004fad29ab8005653d95caa8b36d28000d6, 0x6ac0041c8d651848556d1ca555c8028ca544bf5828713b67269427d4e40f4b0cb35180000da996ac006a50101ac0e54636d00aa6e953283ce2ee88afd60a1c4eda644336dadaa8b5e5392abaa3510976bc37a6940f658a8c, 0x4e69d149afd60a1c47605444d29d13000ba689913000bc489913000b609cd39800004d58008396dad3e8e2ad4e4c197d8796b164d5ea720000053ea729ecae55d2a8b369c800002492724908053b6605b680000400c0da99, 0x6da9fe9403e4fa9cd1303e001472952a24e80013da779c8359459955609c800003036a65ab0015189e288a7232aa2e7228844cab939cfea50b0d612fb006001572b29fc9cc0000132aa2e72288a2275d8650a56b5ec35579, 0x532ab539b2a198a30002e89f0a8d135974e600288db5b6ca8d3826f44c0000101b532d580083907c9e06b2faa614a13a27b55a79e7228b4c86d8fd0bb3d0919a7d2460c021a590607c0000da996ac0041cd114e547295274, 0xb22de800358034c342b058b24ca8002bca50a657801aa223599d28c0000080083907c9d15128ca234566e8cc9f001956ab01ad3900d3271980001caa356e5eecc29256b4fc6b285198330000024e8af00083907c9e1780d6, 0x60faf28cc6aca64a2d45a8cbc00d5111accea9a279274915ac1a81d2a3001800a54915bd59153ea30004f836cf215793a0000081f0010723314652a5364e86532a5f4dea94145198001ac52a5f55ca94279533390d42c1, 0x6f4839a7cd2a9ef20232b6a1c118004f44441016baf7ae74395bb7a00088adc85907c4ea72d02080bdd46000002abd10d4f274002dc85907353a68ce4534a641f00ca5426e70277b0222066000004a25582bda540f800002, 0x58ab1a72d02540bec6600000546cbb5b90b2a3c66046ae0be5625c363f54522a8c60883951b1e08c002a8801a3616510bc85af3e2cdd9a4fea4a955c860936d82000b72916811b64febc69529a51800000ce6a36889464f4, 0xae0164bb2f9b86c7ea8ac4a36e0d8220e536a8e954f8426c100058136cafa9d38300000a8d9760b233111570a9cbe6e1b1fae6a3158ac39eb3956b90f58d4e8db37a00000669d1a4fb546b4d6c53ea300051aa5085c00ce4, 0xde98254e9a33911151aa50e0d42b8854134a72a8b6080002cdb907cbeeb550255ee2000059b720fa7b0f75eeabe7ace5550e0c000026f45dadc85900334e8d222ae0be6e1b1f518a158228957b4a9820000040068d222, 0x514148090ec3af6d12ecde4725ea4222e6a2248b3c276d6621bd000546c7991000b91341820000045dadc859a36119824ef9e1458009d74febde8d2dba5488aa8db43275c17eb050e378c762f91a128962051644bc545046, 0x48b5cc2301003ab12e1b04645472f2d5627ca29bd4ec716e305c8b90008882038c0000042cdb948b5cc0ed1a444e229ad32b684f948afd60a1c6f1cf848075c76051944e2c0051aa3ea28db555562e20001beb7378c50afd, 0x532595c40cc7067b866000172118082f74ef5c11138c9a33914d165710331c19ee71600001176b72166f2d0244f3e0443c86f4000010462ed6e42cd7348a2e57cd70444e3268ce455f4093fd2aad8a6af38b90000082cdb9, 0x199459a5b7aae6c7adc3c808c000bb3836f4de80000224632ab808844539045b83000d3c029d718a3b17eb050e276e528cc0005d85c8cc2475c2b8b8c5613905c8001721180801d6f4bdd3bb8bae0889c64d19c8abec089b, 0xba00001059b72916b997641cd3e694e5198a6d8f322a2d4569556cb86d2c9f2805f36e17e818ae091d112702922e40851b3ec3dd42d28534ba69c588524de8005530035568d28e1720002c8460200745cb4f9a539676a9b, 0x72b5394eb16a4ce54002fd0b36e522cf8aa346eb9a2271891c1c949536c8a9556c4e0a00fb0f750b4a14d2e9a716214939500000aa8859b72914bb05db86be6a4a9b27d4a9c58005221769505d00037c2e85d001746d805d, 0x9cd34d47b9500000aa8d1b6f4166dca45ae65da8b515a053e1c5afd72b38148dc35f35c2a4a224e091d4dd6c696a00fb1491eea169429a5314e2c429272a0002cdb948b3e1c5d51ae6e55a5a9b072e318b29fa4ce5400551, 0x944afa425930505b07dc271c24c0c0398746ea0003a3718a76933a3000bf582b4745b461d12470d0525d33a300070034068000bf582b4774ab7dfdb9800174c14028000228140280001182cd1baa2e553fa88a5484c1c801, 0xf957d0272a00001176b7216522b7a72a0400eba8bcb45a8ad02536c8a955c3120be40c08876354dbd0001ad6dd3c23eae2ec400395020075bd059b72916b98463ae9fe9556cb6864d09de34b4bf5828711d955918347, 0x1f0308d74283b8b7dff3b800174cd71ae00001cd71ae00174d9f33e000bd99f33e00174c638c7000c94638c70001654ddb5b6c0056ebb155a0f047a80b26a76933166eaa696dba844e5d96e8009d13e15a2a7b2b66137ba8, 0x190002db2fd60ad1d16db91c26199f1b71f50d5df8000056e6f29be14239cccbba1c24c1cc1662ced45dd80059a598b3000ba6ee9dd0005ecf8ddd00059a664cc8000056e6f29db5360157eb0568e391be16c67c384931bd, 0x32465db63b21c24c033b8024c0016f0670ce000a2d15a2d380640c800000adcde53b61654d805b6b6d80851b3ac31c36bb8776efdf136976d4ec643c067c38c930c800174c718e3000bd8718e30003e88842a780001768c8, 0xb2498c3bbf0ce631b63b230019c0051b5fac15a3a2d37c1c450b483186805017d6386dd72b0f4d687a28b4116c630002fd60ad1d168670f0eb0338005fac15a3a2d37c648cbbb27601e1df8005fac15a3a2d37c3ee153a5, 0x6f4ca2b85717180e42327b03019c640000054568b5b5b6d6e6f2afd2ec1651380553676d6e8d6ae15c5a5a2248e5258314572b54c0851b1916d144de3a053e15ba91aec9c033a92a7019c000021a62f8082fd60ad1d16db9, 0x5ba3e88812624c000015b9bca7e91f9e11944f85b80524e3ec930e1260599fd92600037d6eadd0004b16eadd000cbdc32dd00000adcde53f48fcf08ca27c2dc709bd1f04986120f2d2680000df24c4980012c73249800059, 0x8911d9fa2605996eadd00090a332dd000048293783400000137a08c165945704f74568b5b5b6d6e6f2d7172a889c6039190a6c6534b9f0c195baa34e16545f0d324c19a8d810aa604829378190000015b9bca3289f1a0, 0xb39669515a2d6d6db57172a888dd8b73f4890651e124c8fd1dcf84f4add51a70b2a2f8699a05ba2e40851b0c2de1c30b41125ca2f061000b34b917200167c448890007105a0b400037dc33860004b1cfb86000d5030861, 0x34c5f010a36bf582b4745a6f9b60bc32e280c617d6d26dd87a0402b0c86c8006a967c5e0bc001662ca8bc0f86adb60bc00174c620c4000c94620c400167c6c8c400167c6208900000adcb7a08c165945704f77946420e, 0x4322694e50b36e5bd0466515c13dd7172a888308181720428dafd60ad1d16a0ebca76cdf0a100b4568b5b5b6c35a7c2b75475d9380be1a6de0448c41ee36470986308d80dbb35140c3c4f894212bfca518c00088084909, 0xb6b6d97eb0568e8b5a405307e2817e30706e6dc7b00e3085b9b500e0000097eb0568f6e6f29db00b234ba19785ce947399941e8bdb5bba1128d0001be5fa384981677f68bc002202ce59c0022f2cf454b38004408d0cb800, 0x4789792f0006f47c4a5468000e00700e0000e00600c0000010c89a53942cdb96f4119945704f75c5caa220c20605c810a3683af29db37c2868ad16b6b6d8c612151272589b5113e8d01716e12e039b517d66a63000097, 0x62ac4c0735106a0004f9beb6b6d81716e12e039b517d66a0380000202146ef29db37c016dadb60b33e09fab7546224625764e0d747b8e4780364c917e748224005d327e4fc002f64984fc0012f2884fdc692f000478a2144, 0xb2be5945c35234d66ea8a0c2002dc85948aca2b85714449e5584e400222ea404600000adc85908cde9940d6ae15c51127b72b7968b51519083a694e500aa6da58615fa2858287103076c5c98c0c00d43c0704684bc449c9, 0x18946cb2810190a6a760011a0e327723d9563001416c6f10a82d19274c168002fd48e88ac0d2aad8afaf3d935345266f53836c320004ff51485e6d0f7534a12940c4000076a4810112002b85711109e5e4070000008bb5b9, 0xb28a102d0000b22254dafdae35c123a794456068dcef36c00445ae1a555b14d2beb274e0a48c400000a7c5e5112a8ced8595360157ed71ae091d3ca220e13fc2901260ad1d16871a555b2da5e37ceafacad98b262f869949, 0x9c8e0dc620e1b2000010352ed6e42c8705f2ca1625c3ae7722e4b2252372907039a554d5c629f5155a6e581facc1840000206b6e6f28469f01667f861ae15c4380894449e54d85a11734676010a36311454dd5354a0a44dc, 0x1da734e000cc1fc24c0000417ed71ae091d1107160a285a45b4bc6a691c96571179e94148b28a801fad1956b94ec1e98d663000348142c7172afd57892135cc3290000015b9bca0d4bb0590c33e122b28ae15c444279, 0xac08520249927c5e537cbf582859ae15c5112791120154d9db546310080c856e22ecad989a22f86998c9c226d4cb88bcf4a068d945409307f1cb27ed9da707f5b2528788946e6280d207f000bb43f87f00174da734e, 0x1c29917eb050b2ca2b85711123111127948e32002a9b3b6308458109a26327089b5328e9c45e71a36518324c1fc819b294305c4420d0d9000478920c80000081adb9bca11a7c1760b23643faf9650b12e1dc85226da9a87f, 0x4d01fc0020e072a7400b8ca4cb854d0610000081a976b72166f28469f01683087fb026f47c0d91e36d2f1a9128770c44af90b400001059a554d54da8a1137217cac41e200001035b737942305a9f0186c08520241fc7c1bd, 0xad83b17b9d706aafac9861286d3ea88101b28893cb8c60d3454d06100000adcde3b68168762f73aebf582b4706a5d82cd705f2b12e1b040fea291cd321b20011007f0fe0024216845509dbe1873147053387f88c1fc00319, 0x1365a0002fbb26af892000004168762f70b29fcebafd60ad1c1a976b734aada5e30c36046c8f1ae0be6e1a910fe8e4d9526a309b800a9d9cd63143ad70c20013caaf7193907880041cd3ca18d90016e42c85a4ff4aaf1db4, 0x2491c6b30568e6f850cdc4ba310080d11904481723f6cad44738c26e24c1739737f8320000021fd25c8948542ad7c49498224000708c8184d960d02e190000be28aa365f0002225ee1653f8351e2e32c0cd1248c194d299, 0x42676c45cd19c8abec081224826d4cd1aa50a10be4dc190975030c44983443080000416430b2811216ab827b2d0d3c02db93ae3b06cbaa3b6604e58fe2209fd7ba2211739157d812480d668a13136a6694284a34bf51d052, 0x6123bcc81ba2240006f8c8190000960c819000197b901900011138c60d3454c8c400164eca2be0c20001adb90b21697b86148a1199434fae0e313dab09c8168000020b4bdc2ca7f5fac141adb90c2ca2b80894449ecb434f, 0x6102dd5f529514a3c334da1ee4981085722432072110374600c912887e80c211040420016f0420840006f9282500017f434250000fd0b7190490779288226e8b48c800047894128000b2c9a924000c21120b73983e9058c8, 0x2010a7705e24c680120571031e22b8452cd169c31d22e429c108004851bc53800b3e2044080038829c2b800b6d6d5bc0420000082d089b720189f035bcb3e038581136a642c80c0c27e91f805ae35c13ca244766ec7fa5c, 0x37c3706e001744f506e000439e305e00037c3705700000ab857106a9e42d089b720189f5e59f01c2c089b0b2030308c45474a95bd98b2a34c5f0520247e91f9e100a8911da7a3763fd2e0b753334400821a76a2a8dce1, 0x416844db900c4f82c80ca555c41ad704f28891223b3763fd2e09f4f57967c0053c2a8c382b7b03656cc0120a426c5f0d30c231010d1aa505f000a849bb3447b8429df3842b85e3e67518e16253847d3525e5e71f037021, 0xaa23c5c65e7945390902880bc0011127b9c8e3045b4f0b40017b8594fe64e95328ae02244427b18b391a7b8c06a00001176b721642d0215f2ca2e1a450bb3e13f993a540840005a06b5c2b88894f2018108c52d0d3c10800, 0x5f2b11945c36455440830406a75edca7fa5578c765b41b35b0df0a15fabdd1825a9085ac1435112a5aa138fb1c24c0c039874764c280556de29c000351d8bf438b055ee1653f9d7b735c04488844416a9556cb6978d098d9, 0x3657ea400021c582a9a0a2b86510a70000081a9d7b721653f85e6514aaf18ecb68366b61765f370d622fd60ad1c38af76455440830414e3111c87f944a2e722400a21fc004d171949a9929d03f64c62000004164bb05e, 0xfe0002cd71ae6ca02f000004086dc8595ee0d6c1245492ca2b80895601681a800004bdc2ca7f3ae084bb5b906a3b02f2f9650b129556cb6978c6c87f03a0e40800171939c538c4a4ca214e9a6b26d2d67035000bc4620c4, 0xb722f869b602243c898b6c2a8600bf16786e7f489000ba64c49880000ed689880023c3c87900023c4c489000005456705b9bca014edafd0e2c1659ca41886f460bb867ceede00c8000bb4608c1000cc1f88c40013d672ad7, 0x158c7023000ba62b05600064a2b056000ba620c4180064a20c4180006b6e47c1b02243e88a1312240000103528b456705b9bca165940893b6016b8222116358895875a94a463bb87770a8890003603387c2fd60ad1cdf348, 0x2681fc000a1220cf898883158c70338000056e41ade50b2ca044a9b3b6016b8222116bf52387160a28410d82242a24e4846560c4e5987fa033d68ad576a219d5b34bb6d6d408579292c18a2d1d1903e0d8112220cf898883, 0x1cbc8c800167c42084000008d80f81436e6f29db392c4da8a899c145a8adb5b6c0157eb0568ed20a2d1d0ce1fd9f13112a5508a23d1f70a8173a570020c001b019cd22dc8e41f41fde01fe06ee952a9da8ea1fc0011e, 0xb6b6d810d5702154c028f836020cb2d1a1a2210720fa2204b47dbcd6bc080173151060017eb3e262d704251d190b406723a154520420006342a85500023c33867000ba63386700064a01cd60ce0006ec640c800174c640c8, 0x7ba4c09a000004bf582b4745a3907d11025af007db873241803c3a6224001f70c167cfac7d0ce000bf582d1a60c344550c8000cc1f78aa00000850db906b7942cb2811276ce4b136a35c11108b08c222722795133828b515, 0x5c4499f0c126819c8a1312605989a9ae0c0491c2867000078e41660000099f5b9bca76c028a1690598338ac260c709ac3211a768303a577c19c000021f70a9c2ba50c0e009a9302cc001afb6b1da4d400002b72df0c3931, 0x1406618e0835ca44935c8c178002e9912224002f1218224001983f2106000010596515c17ea4706a88adcde511222c230889c89e68b29ba2ad2ca4db5b6c086ab810aa676c02921512726700839486f464145a3a33868a1b, 0x28a8ea8d23d1a20b9af12f0000081ace0a2d456db5b9bca16594089536d2c081dbae088845b3e1834ee8ead428b4a464084360210005b60844fc3006f0f04bc8900056ebf582b4737c1c450b481c26f47c234178db2142df, 0x9c89e6705150cf3e28b2a34e0adeca8d317d6d94db4b04355c085533b60146b2fd60a448420e41f4441e00fb33264897d1d524306949657764c43f8aa1961fc0059f19632c005d32624c4002f67d04c400516a2b6d6db2fd, 0x28b476f1afd48e016dacf85469c15bd9517c34c5e30568e6f9d28e71080b96fb809a44c08936c18262ded88400178eda1db00a2850da3d1a25ac4235112a210003eb7943e8420000040d42cb28ae088adcde511222c23088, 0xbe1828ecd228ac18300000056e6f1db45fa91ef28053b622e72279a2d456db5b59f0a8d382b7b2a2f8698bc02154d82b4745a6f864145a3a212150e46f861cc5b6c7604c02fb7f10800001010b73794459dba2d456db0c8, 0x111392aba7902145a8ab4bb6d6d433cf8546add3859517c34c5e07fb6978c421b00c0e9473b8005c8f4b5828472d468ea2f2d4255b484600000af1db4a2d456dad53bca76c02afd60ad1d16c2a1c8df0c3b7f0508f4173ac, 0x47a5ac142396a34e11796a12ada44200017c1f2cb87f00174c3e07c000c943e07c00167c6f07c00034c33d8756c19c003540ce19c00596b321f0338000046f850afdb720d6f28210b2ca06b5701128892388b00a76d4d846, 0x37a3e0a18600001fc3013036020c300005fac15a3a2d37cd81b60f2b2c20cd58a02fa250db90361e20c00002b73794ed805bc76d17e884854391be37f0508f4685570c0040300000056e6f1db437c2857ede574a39dc002e, 0x4216423245b053e03052aa6aa6d07039002e314faa7a4d5a58b1a8a8b61d49579afa884230000040d42cdb908c9167c021a076097ede52ed6d2f1a91b86be6b80891101c111247536f228ad6c6976dadaa705a852433860, 0xa2b6d49357056ea8eca888af234c5f13e9c07e91f9e100a8891223b4f46ec7fa5c16eed81251b0202e42f8421680822f1cb3a418246c5a70c8a0338e12610101000023c4443380003c1803000059a568300000056e41ade5, 0xaa6cf0a3fb0540e7c0880e14567034bb6a4981053b5a94a43351aa50c1800ac25bb55c7b8100af474339b03a0c719496216ca719c25e02a49c94015000439dc8670000081a8596502242f04604201a81db9bcb60a7c070, 0x9d73aa93569b6d6d420a85532a019353a538ed9ae11f60241c951326ba080000020b36e41ade50bc1180aa459f0e2c0801d27ca6e950150000082f0464488ecdd8ff4b827d3d1fa16f6e41ade5042165945701128880313e, 0xb68094b5810002995c6353a3754675ceaad8d2d42a8053b4994d53a02ebe184b3735a5897202c5e6b9810c7e08c0006f821042002e89e3042002b9a244766ec7fa5c13e9e80ad110b34aa9ad1c53607507039020005c629f, 0x120328022a30bc07eb45890e020c000029f005433dbda22164db292af766d451f6b9772ae4ac45f35c04422256d4b67a2884f33da6ba960e0002dcdbb0ce002a054253417800020ae6c21121fa3980568885969207507039, 0xe4000e20cd1780014d22447673055162472c7260ae616898c55000b6097c5a0005348911d9bb1fe9704fa7a53847d2f2f35cc2123f0aa00037c42084001744ec8840015b2b981fad16243807000000ab60460415ce8dd51, 0x6976dadaa805349697cd68b1379af3ac45c5726e55cb1540042bce4b7160a7ace5024149b937643cbe05e30e612cdcd01a333858839062538e856c25e2d42162d06200037c428850007c2e888510a0016f0620c40016f072, 0x1c0b98b22e42c48e53198f4bc2a8570cd092daa271920920018ca6019a001121fa98312cb68aa00000841d6c08c082b9a244766ec7fa5c13e9e8fd0b73980568885900a240f08ca47e0103385e5476f67c0709b350e97544, 0x8c8911d9bb1fe9704fa7a6107302c8495f0c259b9ad2c4b914e02c41297979ae61082a930c7e958434248009012c0de0aa0000814d015a236d6db06269e20c232244766ec7fa5c13e9e85b9cc0b2c019c33916c411949b7, 0xc5535a7d733f4bd19fb404488ecdd8ff4b827d3d30816e7307029c612cdc8211f4bc6b4d199c16cbcd809075c82b8425af1e88241904a898704b50de00037c1903200037c570ae0004b1d58ae0000814d015a22d2c3134f, 0xb219eded2e5f2b12e4dcab9750d4d5e69b36d6db34ba895cd121bb0ae378b131c66e794e82f86e43c881bb70beb61d988510a0006f903206002e89ef206002745824b56e2720f200020c2bd6c04150d4d5e7a894b82f010, 0x5984b84182053579c31010aad535a7d734482dce61bb50a9f0248010ae3ca720120a4dcadc3765f13d45e309570680d199cb102b8390490015b0100159b350ea229abcca142480110a214000021060403154d02b4441005e, 0xa2218842de504096a89b4bad8b3041a9abce0402ca45aad6d2a6b4fae68905b9cc3761266980154215c7953a0a4dc90f2f861cc24821a33382d8390ae3106902544c0920006f8720e4000963ad0e40000ad11a276d9a5d6c, 0x4096a89d6c106a6af38100b2916ab34f4486ee88cd3003390192f86e55f67b2a95515eecc85d0ba000418573f40804296bb680403154d69f5cd1223b3763fd2e09f16e73184b3720868cce0b615c0c8254c406400001015, 0x50b4eab9883bce9f02492e02016522d563f45ac12d4d08c8911d9bb1fe9704fb0816e732888010ae0ca721b75f03810e2e46e458ac131c34a794e80ae6c617d1487293639cb68fa7fc0c80010e76a2b80000202a18842de5, 0xbe8a483c9b0e43ea0f0730fa48a2db813cc1cc002cb27a1f40011e2301cc000df0e41c8005d10e41c80032b2c4cd1292ef1463cc3e94e4eacdc39ad613ac459f8f46816bc390000040814d56c02a18842de54b4b328985d, 0xa22a692d5e72cb44c972cc6961242ea854f94e8190735f0c259b8f6462d8ce89ca9009844ec7e816e94868e47800c80011e238274000024f88911d9bb1fe9704fa7a6107300ad116702d88232936e3810e1d05c82b9b18f5, 0x3763fd2e09f4f4c20e6015a22c259b90435a5885b2e45380b1350495e73102ea298ac1cc000df0ba174005d139c174005b04b2124000020c420c0805910a916ab5e53f4080b5825b69535a7d6c08d5cd1223b4f4730dd815, 0x37c3d87b000d503d87b00037c5e0bc0004b1d78bc000b34ba8ae0009c44ec0a13a0011223b4f4c20720fa9090acd78a38fe274260ae0980006f8ae15c000960ae15c00197b9415c001aa04c0980008f0fd1460011223b, 0x5ccd8d319ca4d4124260300df16c0a0fa937210d7814000008702243986dd720f520e1c97c23b3763fd2e09f61005688c1e24428c9ac9b182051ae81400037c0a0140007311223b4c69e8fd0b70982762e0ae8a82f03d84c, 0x6000197b910600000108302018aa6b4fad8082b9a244766ec7fa5c13e9e8fd0b73980568885910a916da0252d7796ab032a64889c65e7a3b34544279a28d2edb5b50e66dd7c0e05c8ce1b93392c48c07a9ad3456098e120, 0xaac7e8b5825029535a7d730de0c02b82fa3e0c94d02f0014e28ea9d0640011223b3763fd2e02f02b446dadb66102dce63b66b805db4a1e5f0c39849042fc6b42542b5c87050d57005e0016f02f05e0006f83006000096030, 0x135224e0a1aae00bc00015a22a02dadb64488ed3d1bb1fe9705bde74455c0183b66b805db4a1e61c5f9b704c134704398003882c82600002147e9d2a1060000010e40416d0230fa1f64b6b6015a22a01a58621060402ca45, 0x398ed9ae0176babe184b3735a5897202c60241c9504c0015b00ad115016d6db34b3f4080b5825b68050418100c5535a7d734488ed3d1bb1fe971840b73983907d02f0e6a68330326b805db4a1e5f0c398497e35adb97204c, 0xc4d3c418100415cd1223b3763fd2e09f4f4c200ade505f45289a7951096a8c0014ca289721b74028419bca62c49614e02f0000503134f106042b602002b445a5a8005e130190305340bc005b5b6c8911d9bb1fe9704fb08, 0xb053914582c000a691223b3763fd2e09f4f4c20e630966e6b4b12e45380b104a5e5e6b98420aa058000fd5b404a5ada982f000082b9815a235b00a02f0bc07ec9832b6d6d43201400145289a79502a1e934d85340c800002, 0xc53a29327b040000010150b35cc10046028af54dce805e0b28a5134f21892d52602800141a9b9d01880000202b446dadb608c1640a29b57b5440855669f3a04b0204486ec2f064a5350ea229a4b57994282c5f0381b9326, 0xf60000ad13a280b140d6903f59ac4dcb524a2abd8730000bc0a867b7ad2689d140b29ed3ccd5ae289c230000040568a51350f3626c8046921642f29a0400b019281ae34995a2ad4f73e017800b276500f82c0000095ea9b, 0x2b45289a87058a06b481f10b39e7bad2620a8442800004052b82ad514bd400839a9c2ec0855610a000fd16b3bc2100001d9d604041800004050fd015a22164020679b36f42357056891956af93ce7a1625c8b9372839906, 0x40500ad14a261ec418854f69e6f2d711761ec000151061ec0a5701082ee6a885a49518f0085000052b80151062ec3d88410a27442800a8b45289a879ab4804e010a3139c00af513a00001014ae079cfd2460b27a0832ad, 0x288911d9bb1fe9704f9fa48cab4f38bb03a8381c810002995d427b01f31a6396216c380820760000751223b3763fd2e00f0521d8078006a967c3b0760014443b5136ee2fc3b0001be03c078003e003c0780001e26407800, 0x6808911da7a23e41ed79bb1fe9704fb08398215242292e038179b01612b983712a35b20972001435051140e785a1b8002244769e8e61bb8ba1b93191f5e65899bcc65f0006722afb05605b908500000911015a221eedadb6, 0x80ad110f76d6db0143f41643757048cab4f39e8176419a4a0e072d2c4229d002ea020d265b6a64370000040568887bb6b6d80a1fa4441d86b571112328029e147e1b93dcf8546add3826fb2a1b8000c64d67e97a33f, 0x22c719485d2c42da3b0e06f8c244c99c988d08120110007104c89900037c4c8990004b18c0990001757e8710ba0011205d638ba8b111f5e6174000df0220440012c0220440029a53210442800002a756dd26534a6420876, 0xa9d4600855610ab6cf75e610810408ce4517609b90125f01f99bb012c4044000024488ed3d0c602b4440a07b0dcd3eb82ad9d079cfd2460b27a08334b0ed46042d4e5b67baf3084082978085200ae6ec7fa5c13e2dce6049, 0x9a339042ab060c09157d82b02dc8092f80fccdd809620480011223b69ad98fd2463d0d2cfab2d048090002428e4090000020dcd3d1223b4f43188f90702b4443ddb60286ec7fa5c13e7e82cd7048cab4f39e89d0419a5876, 0x20f6d6db1bb1fe9704f8b73985883933798cbe00e02a6726b4cdc506d415c3b09773555a9005f02ee587216983c070002cd33a1d8002cb59a3a82b8000228883734f4488ed3d0c623e41c0ad110f76d80a1bb1fe9704f859, 0x2dcd08088004488ed3d0c623e6ec7fa5c16e076903a56fcf008a0727fe25439000174f2c390004ec0a8150005963f0150000040503734f0229ec1238cae20568887b002b6c42cd6108ab4fd2464ca31935a224488ed3d11f, 0x3180a0114d68883734f3f4bd19fb404488ed3d11f20f6bc0ad110f76d8dd8ff4b827d840b73989ec120017189956dd7110a918f44d61081040e0e05e6c05849045cc4a8d699016d209722109640a839010a3731c33029, 0x2a0507a30f43cd045b31d13ed44fb8240523450920062acc8120008373059902900000af2b4969e044508593220720fa002480900059f1300700011e16a0500000202b4440a07bb6d6d437011bcb3567405e55a19297011, 0x6900a4f20417fc1b83315436845839029000bf582b47857224b88720006e0150660dc002e98660cc000038660cc00197c0d0cc0008a9948b46d02080000404450b1c11ab4ca69ec2fa6dc4a5e56933a17eb0568e8b4df071, 0x69016590c9c3780a4000029d0ab6b9b4f9aaa69835e50bcd24088a16901658e1ec11ab94f5ad3168534998245b2bfc4fb1d0526460fcc508209000319082104002cb234104002fd60a1c45b341142c7046ad329a251a7b47, 0x200090002fd60ad1d168312e2eb84b8003800c4188004400c418800ba611c238001156c02384700174de10850000457eb0568e0dc7b0a10b2770de4698744f03b3fe0f60008f0e60ec000e003807000110038070000088a1]
private def sub_c_0_5 : List Nat := [0x68e8b4df071690166f2cd59d0d242f2bd0c8d2e8dd29a874baa201038ca6956d4d60d362b9a2250a1601205307eb41689c2410bf1838ff3b0d041b9b7414b64a68f62840a41c10c3221ec4284732825e6241a094395c943a, 0x5a62341bb1c1ec14c1f9c24102145c34108acee620fa2e10ac22800ba6e9c4280002b446dadb60226f8bf19f6d81ec0001169e0a412015a235ce8e25a2bc8dd2e8f20940017ea400a20a40000269e05688db5b6c0457eb05, 0x1a2864f383003abf582b4745a0e08619108a215d706f0843044c33245123021000ba62604c0005eccb04c0005fac15a3a2d37c285230336a2eb8b808500174c1983300022819833000a6408afd38cc15a39be0e22843b133, 0x13b07c2100023c51c4e800ba62644c8005ecb704c8000ec3e88842b0ec001992281cf0b42280000546c0801169e0a694a99bce69d115700481293f015a22ab6ab25d5b68e145b0ca0ca02c42b4af62f86987b0b13912d5e6, 0x53346c0802469e1296d84254010800002a5346d4cde74455c00804a55a0440ad11aac9741227e5b68e145b0ca0cad2bdcf669e0a67225abcc3450c9e734ea00182fd38c07582b471436205f0d30f6108228761303044c944, 0x2186444bc1a15c0016da7e67a2a8002bf53b39051800022bf438b0502b4442cb4b12c2925789d00000a94d1b048d3c08afd0e2c140ad110b2a6414de74455c02134b57a258522645173914425a34d4d4f3a1967b2d821000, 0x480645cdc1c2fc0c5d4831000042a6b4f1422ba0e0b51602cc4d34c170002e98b3166001928b3166001768b0160000590b51962d4005d316a2d4002f616a2d40032f7b22d4005d31642c8002f63862c8002fd60ad1c41038, 0x16420896a360400ed29022285a41163ce0c4720fb16a2cd8e1eb174198ee03100174c5d0ba00001c5d0ba0015cc5c1eb17400197c0f1700028d810a9a1642089644407694b4f022bf582b4745a6f80ad1117039cca125, 0x952391be24321a2fc574008b419865a405be7ae3115115c0000f1ed196000e00bf17e001100bf17e0000ed604500adff0bf000d3da41b80dc2e0ee86e00174c5c0b800001c5c0b8000d20a102a06e1ca549eb6f84363e0bc, 0x60ad1e45082070430c88978586507237c8347048b03800000a94d1b53579cb2811bc76d17e9c60200742c8cd12c105160311782b9140e71f72a4c3a1485c0c40000256288808de3b68075a7afd60ad1c50b480b21b839489, 0x140709040b3688611a08b53fe9506103100016408b4fa360400ea220706f0800a441ad2020b320dc508150370e47adbe47f08200294d1b022285a406e16a2e85c489134c8c4106e000bb4438820002f2548b8370104002fd, 0x2fccd5f00d1038b000e0006342c420800a9959d5083800000a8d81003a05688d29500091a7db50226f97e87160a285a405938c10aa3544a676d14d25abc6a24b2de74c88884e8a3acc2a818838148400de04122c2e98e053, 0xe2c1450b48128c7046ae55a6124a6ca20850843719125309021000ba6e2437000380108210004406fc21000004a20f3d7302b4440885948a99157a670200757eb0568e8b4df33245039c7d98785d1490a03f092104bec42, 0xa648881c5e7a86091a7db5022bf438b05142d202c9163cf5ce8e2457196d2f1a649a23c54412013a070210b2160105a0ae543cc71a20530380028e5e75104817ea4769ed2068ce6584109682d110c7a433042000bf518288, 0x478770860000457eb0568e8b450b480a60fd681c25cac1c7fcc4404c8c4ab43104001442fd60ad1d16d7caa7558319c92b8198dbb0709295c39000510bf582b4745a284bec9507e8098386600146c0852902b44540031, 0x2402744117d128c70f608d5ca58d6984929a506510421643484c8862884649688709ccd623b6b5841bc3c097104002e9b9312e002e984e09c0019284e09c002cf84e09c0017e87160a285a231d1f227daf35124a5ae0d087, 0x5fac15a3db4bc72261596c12e002822a5b336593788700174c4308600001d4f08600000a8d810a5205688a800634c911038bcf50c1234fb6b6d808afd60ad1c388a1690165c62479a2da28ea884609e68e2450e56d2f1a64, 0x17cc903d89760ad1c3b240002ab40e89992f0688687d15cd40e907d00174c570ae00001c570ae000cbe038ae000008d3529a374c9115e751c05688db5022bf582b4745a6f8508262d865dcb98430d0e084c228421f44c800, 0x228819038ae2ae434f142d93cb5406a055cafc04c8d27c01f40031a15a264005d301a0340008a01a034000020220c6a181c1054cd7ed32ae69210cd1b0214a40ad115008881c5b669e0913ddb546421d5a23810cb5ecd59b, 0x3700aa3e4083b8070002fd4908651948c48025c0000203946c0852902b44540031a648881c54303a091a7db5b6c0457eb0568e285a4082ae74cd242ad4328e11927b10d55800a4010eb5cd32b4b36c92cd0be0f61d84b87d, 0x4f204140038b6abf438b05142d204107d0842c858041682b950f31c68814c208005fa1c5828a1282b4c46b1c5a07087fa085b2d048b87d0000c6a1d32a360400e82469e0442c81c0facc91412412f472da5e31f72a47237c, 0x322eb20005f0de771de8420006f85096b2d4d44410006f89e57ea3037c1c5828a16907a56a80d5ca126511af2a7159a896a08400008831a8605688b4f038ec5b451cbc76d28dd29a6488af38249a2a202ca454c84804ed71, 0xb346e9481050007418d32a8688af38380395c5d8a479a2da28ea8846147122872b6978d3208824027420b324504907d8421c820a549940fa6460e01c00000808de3b68bf582b4745a164739241f6391be187084208ca125, 0x2b44420d1c6ea8c94c8410000080e01118e041a7b8c0720900ad11b6b6d97eb0568e8b4df29a9a3475442790c8ed9ba5b4bc6a24be8941f6990db8e4240d75a18380820008f2eb0700008f0e80620001234f022bf40ad11, 0x60ad1c1881c04805688859020106f3b06a354a2ca0d1278cf15e837bcc990f62af5a13902d042a38d72da5e30def7c1396c082002e982704e002d800704e09c005d30de1bc0008a1861bc0051da409682100069ee3012011, 0x82000089be02b444c201c69f6d6db55a4baa3ebc13a5af66d921ab17cdb03e800022056b9d71470091a7d11465390435276eac194d05a000091a781102b445c60390835442d2b055e99020800004d3dc603945088808afd, 0x53ab6e93051534dd44b80023c4d844000022bf438b0502b4442cb4b12c2925b05a0000081234f02b446dadb60222857eb48444106b8d733ceab50ca384909ec2d00148021c9dadb568b4c469e26391b85015908a1f40e810, 0x11025c1cd4ea301140854a2fc2b56daa01a24f05753a084b3051d690b40000e34f02b446dadb6022191db35c5c6f88340e415c2b8005d371e2b80001102b4454d2996ea2b400570ae679c08a190b4091a7afd02b44400a40, 0xad2a0018064bc6df07d8ae0015380854a02b446dadb6022bf582b4745a6fa1d9712fd231b5125160001a41e42780dc570005fa8e45a5e332825c005420c822000041ae0d3c08afd60ad1c1882437c05688d733ce8651c05a, 0x1a2b94571e7a389691ca37169391322bfad2a00180645c778c9299415c00008afd60ad1da434f2780dcb19ec4d26dc2d3063d6b9420801a9c3441ca286642bab80310380900ad11b6b6d858219a389691b8b49c89923e2bf, 0x69f6d6db2db9a7472a8a8802147c3235c6e81bc14a8b9c81bc0005a0380900ad11b6b6d808afd60a2b96dae19a7472a8810a3e1283235c6e978cbeb4340a12800041ae00701234f02b446dadb6022bf5a40012780e6a7037, 0xbc6990378970034605704a13a128005184b4a2e720ae000b6e8fd5102025c00015a236dada81c1101041234f022285a435c6e8c7046ae55a64ec1cd4ea3025c2525a24a1bc8d8d10de00001015a220442cb4b57a9900e024, 0x696a0c4385957a992b851c6eaad0432d7b36c92cd0be6d86ac2d0000b4106b801c048d3c08afd60ad1c0ad11095470f3a195b60041cd4e6648a0228101a25c6902e39184942500000405688db6b6a07044041048046da289, 0x48d3c0ad11b6a0457eb0568e8b4df0a10b2104250ada314989da9d5a6d2c46896148a0d2731c456280c205ab6978c4ec8a0505b1cb841000008089be02b4457e8a169e104250ada304ed6988d638280c25b6b6b4981229d, 0x2b446db5b510ea4544a6410cb5ecd59b17cc90009a6bc60917eb0568e8b42d0a02fa6dd02c336d86282d00000405688db5b6c044df02910e8ad48a894c82196bd9b6496685f36c3561680001102b4451bce44c821825000, 0x264d7437800142bf400a4082a1680000269e05688db5b6c0457eb0568e8b4df0a109400414887456a4544a6410c6996bd9b6496685f05a3086199a8a036e27c4a31c61e23484ad35fe050a53600940000101169e12814a2b, 0x5fa8c00e015a236d6db232aa2040210720c8ed9ae3744bb6d144b69b0420890027160000120115fa8c144041038d3c0ad11b6b6d982b4745a6f8509841405f44a31c36ecd446b0f13eb4c84aff02816919551020109db35c, 0x22bf40a8019d42c26bdb4bc62754ed267189eeb98b100174c580b000001dfb0b00000701234f02205688859094a2058001762bd4d30b1094002c05825136e433d11b7b6dadaaf90c8b12e40b1000008250245100d037811, 0x60579ae3744ba5f458ae240ad0c180007793d954aa8af7665488b10001280e02402b446dadb6022bf582b4745a6f9440340de2c68c232ae75453c8109ae10af1bb66b8dd1a1b69128808720386ba1bc000245100d02534f, 0x22bf582888a3425ef1ae26b8dd1a197d40a25c0001102b445d8afd0e2c1515db4bc62754ed267195ccf3a1995c2740006f0940701234f02b446dadb6022bf582cd146f39056a6458a222da5e313ac1851a22ad353940010, 0xb6b6d97e8ad4740a4442db094a213dd4e0203469035c6e8260139100940000ad11b6d6d40e0ad110045a78306ea0a68e0599c82191c264ae00f82500069e1283783000227456cd312e0c0000300021280e02402b446dadb6, 0x10ead17eadb51c9b96bd9b039669490be6488ac63a193ce10582b471421669352f53a1eda587612c2912709885f238378ef2b69184bb51334409224030de001983f912e0018d0c90de00008815a220c1bad1c0820701234f, 0x2901d8adb3ceab50ca3818e699472884fc9b9158875aead2cdd9a5254800806f4901f45031c5dc23572ad313225c4c0570ec0700011e12e25c0022055625c0001102b445a7824061470252327636dadab750028e0d3288, 0xaa6df52ed7b17c34c3dc2d08a1d9d2adf324845ff0853b074c2087878a104003540d210400059537652b8569176b1c2c030000bf5070394801441200000405688db5b6c0457eb0568e285a434f04807020830a38dd425232, 0xa21440059f1b814400015a220702c811048a6da58ad60ca81114d3060a14250000040568881c0b20441229b69676edb5b55e4a8c02afd474c15a3b4815b4a111570060ab4f3a19470161404f851759ac4adb003538080aa, 0x48a6e950415fa8e850b4815a889240510795c43483f5a2b94f49d88d6144002fd490284a431c2202356994d283074348004454a80ad11b6b6d808a800a379e9dd1b76cd71ba094290441ae8e3252144005d30a214400325, 0x6921640e51ba534d6975e744e9f8120000061640a8110382b688af0048a6e950410941441806950a006698030000080881c04876c0ad11b6d6d5792a300a2b6b8030a9cab51c37dbcf3e05506900000c0ad115e00702c811, 0x9ec1a95c83000000801a89b056d14d3560020e68892eb6c991791fa04a2414896b6c2d3d8335704800001003b7201288db6b6abc14c888bcc0913c3564fa35a9427450aad156d3f9f0a1801800bcd6e688db6b6a22033dbd, 0x2ed54d7c818b8755c4602400000801a89534d58008390497967c2e8a0424148a9564e992821765f2d66e1b141d209000002006a26c0d82534d58008394b409109b4f060c197d86157c9fdac02400000d4d3564fad5d59291, 0x8e000c3335082002744f85460c000002006a69ab001072a24120d64f065688a8b27d3902a25a2a0090000020076d144a9a6ac0041c8245173912d5e59f024148afd1428eaf18542f61a91ed1517c34d1fdb6b6ad452680e, 0x1ac518cace45161a40000207200c4232847014545de59c8a2034800b6978c8085100000d4d356002012f327da514b4252b49f0a219e4e4508a8145ce509400156a8d2468d4bb04a000d202f5b908e2d16c2e5152c71a0a08, 0x94128002f67c812800002006a69ab00107212ada0341acc48f388447286428de39137952427715c8e01a0000041a40184a512a69ab0010729e0cad115164fa720540685401a00000400c25289534d5800a7da50a1474869, 0x22af101602c0000135b06032982b4745aa8d1e82e6d439ccc99232c1283486f0e8d903b9160541e0150005fac15a3c898565b03c00023c3ac3b8006a81d03a0007641ddbb3b018235cc499e7ca1bc0059f1a81a4005d3, 0x540d3dad8ca4f0042a5247aa634543db63b6320b11c9626d444f84160ad1d16aa3a1ca4c38a39b1b5a14152db6a17815016414c1c1f97d63930d0208d22cd116984a29a4cc2581600174dc704b000d502584a00174c0b016, 0x4b4a1c1812157ad2d5034f00aa8dad8caa1d634b13050e276ce4a9368ec4da889f08211c0b5570302e6bb00e17c34d8ab6c2e865a170160000081a024b73445b3003534d5800839008a2e7225abcc9f6942851d20c15eb4b, 0x16d80907e068002dc85ea89445db35cb6d6d56c02400000801a9a6ac0041c824b72012f35114fb4a1428e902c0a9a5b3c57a0c00b000540a127282a00000801a9a0497993ed2850a3a6dcd11b6b6d8023560020e545ce4, 0x96002f1db45fa8e64230568e0e425ae784e391be1fb3821108b41a0960011022a096000012fd0e2c1400839bca0c1740053b6d6655aa054418425000b03609321bb4483187fa3b6e49713d2f813e47d9b9072c40d180847, 0xa2b28876077000c684986f00167c540690000097eb0568e28688b560020e5b58e1260d7c7f12d0d2b9d253fa4fadf29433150a0aaf2afb0540017eb05a23454620ec0d2002da5e31b2285a400107eb41728ff06e4f19184b, 0x4400110022044001aa043054000df582b02bf582b4745a5f4db871142c70f631d16cd050f30f348d20b18470a4049ab00105430034cdc9746d837cec0214883bae70f0aca943065874f409000ba6e783c0005fa1c582d11, 0x2c092da289534d5800839b05604ca8d608f444bb13e5f2bf450b050e378d1c84a4ee3b1099d7ae5211174a2096d440909f024000010a169011dab001072c70f631d0240a83b822975210e78138ad795be331024000e0022, 0x6f83917eb0568e8e6f19be142d22da001638791079c504608c000029083b0d85e58accc5be02a000008008390613e17417b52b6615a87f1a63597cdc36b2d62c18e90aa04c6d01300174d8d013026001928db02600001003, 0x512a69ab17602675c1182300000d4d3560020e40b024b6978d7ea39054c15a3a2d0e22852d0ec4268ba510d96a2b9c4f8c284e391be02307e820fdb4108910ca8bfe08612086cec7b96d811800ba610c2180064a2bc21800, 0xa509f4b0cf6094aa15cb57b32a4422000004a26ad0b109400000ce407210d7e87160a111502ccb283a44b0a495e11000352acc11157d720880017e8d6acc79d0ca48912110002fd0e2c15a78053b72ac2180000400c0b024, 0xbcb4452d2786c3390d98a360cb14082fa4fb56ab34f66aeb315ca95b140480000200605812289534d5800839047446db5b5088968184f830aa56cc02300000d4d3560020e40b024b6978c21823a229e17ea3902539162844, 0x60480a81c02d44408a9a69207507039112a24080230029927c51ba3534d6dd73518ac5402854434e981816000045c608fae608c00295a08a4551b4902c00001003534d580083902c09144db402408cfd0251204f8b5b4f, 0xdec1c1f8b49821bc001b7142bf54d239415264378000040480e01102c76c02afd60ad1d1680347205688db50e228544db4bc69911e8d005c8fe7235151627e558445bee6c258000226f97e815a226119a8a02fa11000002, 0xb6b6d8df0be1a69bdb607b0f6000011960f03c0bbc2e0c03b4b9c020f60000f0780f00016695d0f00027c03052a616cc04b0000480ad110380440181609609037a379c89914581600076c02afd60ad1d16a39142a68008d0, 0x50e1f68dd299ea04140293aa76252e87baf2090000020060480881c0de76c2ca9b02c9680ad11b6b6d850a9a5e4c9d45aa306143890a89392c4d498886a346e9481050154ec4a5d0f75e43e80013e1100e00502276c0ad11, 0x720480b0000380440ad1176208e9329f53ad2c0900000400c09015a236dada8164b4091a4a899f0a5548d9830a00c000020060592d01202b446dadb60222840e059534a6ced86f09648546a89392c4c025e6048221a8aa3, 0x9600050afd072838c131c11ab4ca693b256168120000720040181641c08edb5b54f0358122889d464d9427f690bf6b934b46ca7693023000009a4a890737967c29154f70ecc2f930a5d812000072839ac25650008c0020e, 0x4ac1402a8da04600001511072005a4db4512839441931d875e732fdbc68c2420240eea3ac158132a3593b84b6b09595f05a0009fcc98a12d6d44145e35fad20eb8ec0036d2b956846d49a97a9d1042557dc270a0154c036f, 0xde0017eb050e276c02cab920cc4c8b7c915170de06f00000adca890605ee7c5e502a5d9538ddb3170d5aaf91ac16800002006d250703902ca2400b56047444bb05abcb3e28aa98522a9d43d0ab30ad45f0d31acbe6e1b58, 0xd6046108a4207c3e8005301bc378000de232909d60de000015b95124f97eb0568f78c388a16905eced805b68054bb5c35f2358fa06532aad6bea8eb33662abcab4a004136d1d9429543796b104d46151fe466b7d0fc92, 0xb86d61400e96414a0378000056e5448f70464faf18a15fad201817bbca76c02cf8b68054bb00363616a8c2795d93fc37b569b8aa83edc35f23583299556aa0561599b3094136ca137a9556d0e46f820a093fa29a7356986f, 0xb6d6d43ea89bca0c27c17b30a89acc51854e1bc00543a801903e80000408edc97602aa24184f80de9f543946a2a3597cdc36b0a0074b20a501bc00002b7208d4493ebc73e0185e5b68054bb0f70de5428ad021acbb17cab1, 0x21250da08f916cd818e94a13ebfc4480017d6d6db1ab308db04400051000da781c4f01fc42d26506a75a587f0009ed7d36608021400518464beaa6810a42a4a981d652f3d83f80030b41accd985921f80000204600c37d11, 0xb681bd440231200157ede35d8ada8c0011a0a94d308f9a423c005d311e23c000076e023c00511b6c00eda87d0dea203f291b6808ecdb24b342f83f890690bf450b050e26faf1b4745a2205017d128c70db9ec5cac3c24a1e, 0x5a002db003b6a1f6da06f0461fc5f0d3120d217e8a160a1c4df5e368e221168a02fa2518e1b73d8b958784943c424a1b411f22d9b031d29427d7f87f0001bc0188f69ea968c23256cd9847800004b26db003b6a1f544847, 0x12c9884c45905a000d89b0a22260005d312c25800007666258002202f024c00002142c7046ad329a2503f28913ed457f96b028d809c0bd8228fc16d5a0dcd786882d0007001682d0008801682d000d501682d0000b415d61, 0x37c1c437a880fd6d01683f5a0709040a060e3fda0984404b65b60f0314d821390b05a0017eb0568e1bd18511b6c00eda87dbc61c450b48112a203f5b40465f58e1ec5ca12416b3563adb05b1960f03c04998a682d8213c3f, 0x1436d144943908072ad16b4f0041a8d1713e254b53357b6290002fd60ad1d16a3037c285a45b60076d43ea8807e28172b073080dcdba021ec264cb09331525a191f113a002e9ba01320017eb0568e8b688db60076d43ede3, 0x460b43e09d2fa2518e1b711ab956984929a2904998466ac3c4c8f997e2788e82d00174dc509e00167c4f099000bf582b476902858e16313224ccb18a4c50fc498005fac15a38a197f1204989300000adb003b6a1f6f19be, 0x132002e989d13a0000389d13a00197c1013a0008f139132000e006b0d60025fc1923a24c00354032064001c00740e8002200740e8000025fac15a3a2d0de8c288db60076d43ea880fca454487faf0976f19be142d2044db4, 0xa236d801db50fa1bd4407e522a243fd784babf51817d6902858e2e509229046ad329a6dc4a08905a0e982b4745b78cdf08f08f6d0c233561e27c7c8196a25ac1389352c7e42186b551398372c53e43ec4c9873142761f0fe, 0x1f2d1018800142c7046ad329abf582b4769058c4a03a0e36d4fc8910622587cb4416c135a0c591300c40035409a134002fd60ad1c35aa80dc2741883100174dce09d000bf42380369e10d7609134d461862af12200001023, 0x84f0c88590d3b6ff5a781c38e1ad540745721b80c800ba6f103700023c530268000042241683a0debf518511b6c00eda87d5101f948a890ff5e12ede30e2c1450b48b6808cbe89463823572ad3092534520990632fc4984d, 0x4b89e8d989f23e04083d5a068dc980af82c4cdc0c8001121bd44511b6d6d43f0030fb6d011b485fa2858287137d78d1834745a0b41d0310a60fd681c2410281a22e560e3fda09840320dcdba025b32583e04d7bc6583c18a, 0xb6808cfd01104a2401696b4f0d85a78d63662100836606339a7b2a806200001ac2562a3eb3d21500a76c503100037c1682d0004b1a282d00000a88db60076d43e86f5101f948a890461febc019376890630111203fd1da78, 0x5fac15a38a10b2916da5e34c9220d316b0505b1a889f074da463895a741340001102b444c3335074002a006406e00144003550bd690d1b4f02169328353ad2c1a000005446db003b6a1f54486f5101f948819af622447847, 0xa4cb1c1b84d07879d56a19470df54006b42269911adb48c0ccb8d6718ed4422c2d13e269d283a0a34ec373b641edb8198005fac15a3db56ea5b0133690dc001d42272ec1ac00015a234aab604d50013400015a236d6db011, 0x44486eb9d6c48ea00a4d3807550c320330000702ca9ba5405688db5b6c0457eb0568e28522db4bc69911e9a62d60a0b635113e2541d36907400001015a220702c81241ca6da580502276d7e8d00036d6db30568e286b8532, 0x546add385954de19000033a3088a8d015a220702c839536d2e68db5b6c0457ed73a555b123a802934e01d2454c8699444f8546a61385974de134005430c80e80001c02b446dadb6022bf42c8011a0049071db536015a5833, 0xb6cbf582b4737c285a451a09a8c92421b05c8fda889f01d4741d0649f0484e4aad088deeb8d534f2062872b6af21eca4d875014a463bb66e8da58e0e46f861c46b5d77d0b84b01e01c0000f1572ac556ae01e001446dadb6, 0xa1654d8113b746268815a236d6db2fd60ad1d16d89b34a0294d6c0796341ba325615c53cab6aed6540c5570203468eae376cd701706c6d2c54c398a06cec00c0000040568881c0b20cc1ca9b6974611100502276e68db5, 0x740fabca5daa60428dbb66b8dd1b497d128c70721b73d823572b5d63ab4c1c10a9480dc00002ae35cd5682e0000080ad11b6b6d82c8044de916cdd9855aadab881e0000381983903806151aaab2e0600000201c07019839, 0x660e4028113b74600ad11b6b6d8df1213920611301e06e2f869b6c32c1e07817785c18076c027080d80c00000546008afd05c91c0ad110381641ca9b696524e4921088014eddb5b6cc15a3a2d37c285a458db36a015b538, 0x1c0ce8c0390380540c0275d13e151a26b2e06000015a220440c26413e1100e0590660e54db4ba3088a68db5b6cbf544232ae74aab6247292a029c03ab6807a8d9df76cd71ba36904e20813800bce4800f00000427c2201c, 0x1c6994b03d4f000694232545636b42800300000101c0222840a833073460ed80e030d4413a324e67258980e000070198390222840c35147e05688859536d2e8c5b5b6cbf6b9d2aad891ca4a80a700eada5e32d68f413800, 0xa200c4f604e0dd3c05903946d4daec3ed6340c0000060ce8c0345f40dc005213ac85e9458ab1ab201a0000062169328353ad2c19800006d3c21aec01c6994703d4f000694530a42a896102c04e00144003068d3c21aec, 0x1d8bf51848460ad1cdf07106a00d3c0d60669de8c3664f3288b6427308cd45017d0300000106f51008c01d11b6d6d43ea89b6811c3f29111223c0cd7b06378d2e818020232ab29b5d96354000a4f003821812a3154d5780a, 0x22c025cd39cc1ddac25651cafac08190000404fafd60ad1d16c8437c1c450b4869f46290a795ea1dcb60fb84e38498398032e898e03f411129a0848032000e001903200110019032002f25613c8fecb782b744064001d7, 0x9b93400855aa42ab947cfe056000012fd60ad1d16c842d865c7dc271c24c1cc3a224b04c8c8fe90c09c002fd510004581a60ee07000002326286dcde33af6d0762fd461210b5b5105084da7a895103593bd72a9a042ad019, 0x5f61855f27f6b00600000200608c37a880156e41aa133263b0eba89b68d3d7e8a160a1c6f1a309085ac1435113e0600c99503946013ca24f217293a8105620a138e12606001880a000bf582b4745a3edd33980d0e8818800, 0x9a25ac140826a309c4f8950385fc158d64ee12dac2560a0154c1b6f0560003a8d50460ac000952d4db8118005fac15a3a2d0e22845017d6386dcf630f63a8785b341038001372c50320000ad82b026546b277ae48fa9329d, 0xae48fa930a35f6004431a69faa155f35506e00027ab55236641a8000053f6422fd60ad1d16cd11b2901a44da0028ad73c276f861d07b9d3c41482fad501b569da01039f3b81880032600c0522bb6978c761d71b26f850815, 0x14336815c8445cd444fa400e2c141893b328b4c0e88d020c72ad0535a0821454c21fed056c913056000011931d800c0522bb6978e6d02b2f475c6cafd02aa2668801032b5c18877a120d4a5837021568188000073446b277, 0x7cef2148a98a116615a8d65f370dacb581d2a14878f70560000101500602915db4513344c98ec3aebf6f18d90300656b82b79013c6b277ae48fa930a353f63015800004028c98034576d2f18ec3ae36668afd5120600ccfd, 0x2a0ad3c0471ac0c4c98ec3ae9def18d96cc8fa930a35f6d2d4027f6b00ac000022ec05415a781acbe40180a456a2423cd1002d5af2cf8790a454c2c5b86d647b8e950a0c40000200602a6880102ad58bb22b5120aef2cf8, 0x24000010030148ac15d11b6d34497087522a2423afd142c14389be032b5ecdb24b342f8440a00385f44a31c13e13846b445a64257f814294d800b00000602915db49a20440701602578c218120000080180a4576d144cd1, 0x9f1411f380a0000080180a456a2415d1108e4bada4d1002839a7a4f00a242692fd142c16f19db34c341a3c8845a5ac1416c6a2e5c4fb3530c0580002ba220493c0d600602915db49a2058fd0251085adb0b6653b4997d040, 0xb6a611ce82b00000801cd169e02a88af001c9e06b0259f0ab69524553ed62c8acc04a001a7a0e54ea8e8202500000edcd43a81445db35cb6d6d56c0160000280181501d445780120000080180a456a241581241cd3c0b030, 0xaa3681100000409401cd169e8380292100c7257e8a160a1c4edcb31a0d1d89b1545ad44ae0362e827e1701c74a39c15cdaa2b3f519b2e220ff88a03173a08a484111f0088002fd60ad1da42e71c40c4002fd60ad1d169be, 0xb30ad4158000045ec0a97669e8380280a006a9ecc2b517c34c6b2f9b86d60a7a9fa542ecdcd2f6154fc280551b40940000269e838050039a2094bb0150453e0182a72f76615a8be1a63597cdc36b053c4729f5e2c2a9f850, 0x69e838052a3056d6018cdd4f0a006b5313aa0dc000020153753c0d6a62ab41b000004054bb20e01400e7c03004b460158319ba9e2e40d611cbe4128002f600dac008a42a480fd860620000117b02a5d8065c3a54be55b8d6, 0x56a0e806245b1aaf01e521bcea394b4f606e001db35c31cdb81e0006b04202b03a0000081b803a300541283641c01850b4f39276d89b5113e070df0d655b5c98f27901145690db6b6a611db35c31cda41c00000746012815, 0xc7257eb050e276e598370020e06b2ada555c922a9f6b149ac8a795a80880001a28c6981c0000040541283641c01850b4f39276d89b5113e07002afd0e248582cb337c08805003a300dc1c278034518a80751aa13cd0d0b, 0x69ec21a3afd1a07241b837000009a7a0e3b6d200180a0454457800e6aca38d35b600b234ba19785ce947399965c83c883fe3a476a419c2158105dd037000d3d074f8060a9cc2d9804a0000102269e8380280a00605412921, 0x142094115110060297800e4f035adadb606cab589a456a20204fd21038ed9ae18e308da41e80069e83a7c03044c5ec1b80000408a88db5b6cd3d0700504a484651c95fac14389db9660dc1280000408a88db6b6a09490801, 0x242db4e4cb3a22bc0072781acab69557248ad6140592b236e141a9f9c80380034f41c02801cd14654a94da836b01640430db234851e01f04a0000134f41c00c11025a300dc6503d0440000103d3920f40000269e838ed9be, 0xd3d7e8251a0c15a3a0e3b62840080501400e9529b53ed629330db223597d57250091e888cc1d875e42ae7850309d2b0206f3196991629b0841b8005fa91c50b4811a7a6370370000097eb0569e838ed87104401405003]
private def sub_c_0_6 : List Nat := [0xdc0501b04a005ac03d1ac9e0ca856a2269874a5b07a0000435806e09400b5601406da7afd1a0c15a3a0e3b6284028034ee79cdca196fb4451c526422a014f9aa2e291921d3fb242ae168456a36e0cb3a513eab0a903d, 0x6fb4451c526a5ed2cd32c7b709f544567790b3020d3fb1aa481b80006e09400b5601406da7a0e0069e0cad1134c0e1472774fae0845bc89fb4981f2ae58f5ec20ab5086002e984108200003a4b0820017d8796b164d3f83e, 0x890630170988ed0f2f84f40899b91f2c441d8093202e0006f905044001a7a0e0240281102501c31688a781ac2ee9529b53ed62c8a8001c0001101201c0dc0700069e838ed825002014050030360dc1ea9b0863593b9b9, 0xb6c0580709f09c709a217d128c710f1094182357fc9a5a60501335d2201d82b897072da080814001446dadb676cd700b8a16e8c704a08d5a65341109f5fe0509935d04a001ae0176e82859b9be76d6d6db01c66a639b4822, 0xa62ab423db5b6c058072fd37c0500e0267500cc0c8875aead2cdb24b342200a00000404a88a781ac02a98aad0074bc0b039464da0324f804c0017eb0568e00c095114f00969780aa629215e53018e3590c87114279d785b5, 0x609697d31578ab69804751c050dd8b73f4890630ff5e88ed2e33f4f427da011f20f6bc130017500cd108875aead2cdb24b342f8443005f0cdcb1301254529b0014000028018394642ee6a82600000a888124f035805025, 0x4f00580700a0069040852401f4a9b329f0814980780000405005012a229e120810a48058072650023191223b4f447cfd0d6b6b6d9569e73d0919d40bb06603e2ecc60425897980f000008095114f0358052f0b6b6d80b00e, 0x3c0a51102c03805003a394a9b300847ca7e9302100002a9551c0060e690a9b010020000140254453c0d601400c0783904d4868e52a010a6c0780000402a88af002400407a7d9d469a7304756632a8e00f00005009511, 0x206997000f000008095114f035810aad0060641cd184641927c01900000807812a229e06b02147079d569be142bf5a400a5e16d6db01601c005203a803269819bc84fab5ecdb24b342205001c63827d72b514cc91a63019, 0x5af3d027ab702800001a3201e9dc0a0d602c038090195af3d027ab703200001a3201e9dc0a0d60140480d81601c219581950320000781601c00e9303e53a0500001602402801d115e09e06b01401e0851c0199aada292001, 0x28c0e4028ca690bf4509be39276d2831b6269b5a8ca413e6f40e1a1079484084ee9c63446706914cc757288103206c005d30320640008a3f00640000f02c0380900a00606d19277002359ab0145789eea401900c65547221, 0x55c0d2718100660000780a5460ac130000040500797602c0380531f650be4bdd9811c2f8698214ac0c66edc804a001ac0500aa368108000040280a4d501e05807012006ade7c12155a0d9580d64f05403a8d509eb5d52ac9, 0x4048a800a9aa00c1ccd11940ea7c02604c0000d81601c0480501a0493d0432b032a090000140245417e81b57802a6a80f02c038019460749e58db2804822c32b0604cdec198240000480501a4f000c27d0b52cad67b579, 0xa38a7e9301601d5c97d0400360000100f2ec0580700a0060526a81ba4d4614ea9fb276503cb1f5f2094122a5028002e1d840480000100a0293540781601c0495e01b04a35812026002102a4065194a74184f861a0ac0d800, 0x114628e572a629e418d15060d6c110173925884f9db6a2c4c0400001e0280a52a01c0e40635801004ac8b0d03f4c40b0000140529551c01e05807012002a7dab01b034c3522995070a3910a7f9f0f20070000060280a52a, 0xe378c7619560a8c2424a204e0a0060000b2c368e52a53e0201d2832a0028000030b2d602b0e961b34677b2a0760200000301404807814a540381ccd1018059418080745400180000400c074d10140529501650603c1c80c, 0x11c03000003b736d00088c9a8d60c99d7690bf6f18ec1b28d853a56a5e07c0600000400c2cb580ac0284605b9a939c060014acbd50734f28c84e8980a00000c010596b01582d88c0733bc1d25aa28332dc9933aea26da2fd, 0x3ad3d8060000060084600c9de03a73cd40b2d628b05b4f207e8c05e534a26980f756403c0000311939e6a0015ea0300700c00000d43a88a2c03800003004004464d41acd6289db92eca257c80ca2c16e7c2e103ea454d2f1, 0x1e07e6a0109c26a01c81226f532f3d1419894c09000a6a15ab954a57604800003b2242141d1601e00001802119350060399de03807a5aa301717d5141996e4c99d75136d17e871bc63b182a309452101402736d3d698296, 0x53f39160abf36c02800003a260326a4e1a8d3780829903adb462812a94beaf3b0b0240014c801052b846601200000c055720194c69535801c03cd401f9a93840828302490400afa9a74994c80f00000c055720194c5ac52a, 0x63c5eee1be75f34306b2b50240000180aa276e522815a394a93fa9ba2d38681cf841c0e5e40010186540780c0008856280f0014700552a5360e400a0eae54c5709b651e884060006b002ab900ca394aa9880f02407ec9591, 0x32a35ab92f9b86a467c1d732778c0c0ec14e0580000300400409513b72032da00a48a054bb00f5ae0506b5725f370d48cf84fe75cc9d8cbc68f8760a314f4980b00006a13cbda910280000100301944c0a976014839a7b22, 0x174c11022000bd9f4822000bf582b4774ab7dff01b00000c0b8169de0426883901944c0a80a9ef431572952bcc780c0000060080b4ef0200e68997601435aa6af964570c0b80000600809513b72032da00a48a054bb016, 0x602a89db902a914065b40240581ccef9a33909f0105fa284389bebc73b182a3968e8b40b8d532aa2c0c2b52f6c88181d71d80aa5117a45cb9da8c2718427c490e46f8634c501c34206dcd8220d8091b600c00167c67824, 0x2ea3d484e79ef6080829252ea3aa6d560300c93c82ca4c1880c0000056e433dbda234b293af9584b12c45c9b9d72ae6dcc030002734f62b0a5d5459b02e0000100e4b4a6af2de602c0000181d07204000cd49cebd409000, 0x3762dcfd22418c3fd7a23b4b8cfd3d09f68047c83daf044c04b13375f0c00d083c0480006a8756b8ed8991406c40880000e0021e85122461031932ae40926dd0820194c06c000030194700b34f01c02adc804a87502f3514, 0x400e8e018b697940524551f39ec101051c0928a13e3ae3b17e871bc6c16510250015340651c02cd3c0dd1d045462b98f1048000122fd1420945001c128c704f82211abfd6994d044000121be1aa1d4d083c04a0006a875, 0x21536ab02655d5ce992790520000180c01c096734f652eaa66a02500000801818bca0292280ca38059a780e04b3500854d04c06e8c279ae60515a99551d49d40ac2a7815ac3d88592094000039a94526f81524065413000, 0x3d823572ad05a6124a692b126064002fd4a08c050b4801c0340c80d0001753d1cd5aa8ec0680d00155a8ea8a052002cdd995220940000301406122d1c69e030070259ee0a547af59ec05d5459902e0000180ca38058074d4, 0x42ec197d829000aa15c81460d4c0160250000080180c01c05e6980103179405245a38059a7cf704aaa27b0290215440cab2a0e85d832fb0320000180e9a6095544f69ee0b57ea30002285a429169485d830345f69428a00d, 0x9a60068c00a0309140c824a289e6b9d7256a088bdd1d522042bc4e755c0640000200606406018bcb4700b82d5fa8c18280e9a6006f1871b680292281669e0553f9d71d9210140259ec0a673d8202009013ca20480000aab2, 0x5513dcb5828104ad5a8c27a1408cbf01600000c0501848a0666a010aad5340651c02c0380bcd3003461a7d144f35cc0a2ae5513de832b55220903153c0aca86c40250015cc0656bb12a042b53c0480000180ca3805807017, 0x180380900a02ca6e9509048abd40097602a84c09d161ef4613ca8f5655cab5d2832ab080b80000400c0651c02cd3c0700a030916f2db402e0b669afd1426faf18014600666a010a9b55a8e82502a75c760140ea35557484, 0x320000180c01cbd4008120140594dd2a48a05e8a0184b54600ca79ae605c0000302f450052450180397a8010240594dd2aa309e6b956b02808957281a701580ca914d94180c800af16355a819000048182e8a0c06000003, 0xa0696909d140f44de8ed180449e6b981700000c0600e02f39e7b8d89ec048050165374aadc8040bd7995182c5200c8385720440640000c01c05ef301951e05c000030180380900a02ca6e955b90bc0b0195e60db3da8cae9, 0x15cab980c01c048050165374a8482fd60a76ef1871b68015011fc954d041f8b62fad110e82300000eb95730149140b80c01c0480b29ba553de81ab54b45ec122910320000180c01c048050165374a80bce702006522890, 0x5340626980b00000eb9573a280655700c01c048050165375ad40d2a120bf58dd1148a6540a0d560ad1d169dbbc6286da0179a80429353c0ac02d5ad070601eaa9ac514b39a7b0d1550a9a8c81e04636424b0736e85a4a80b, 0x32000018179a80400600e0240280b29ba5405509b2263d4582d17b4f24dd5ad18b30a540a000006029228179a80400600e0240594dd2aae75c8ca80b42745a818f70b4ab962d5301600005245018038090165374a805a5a, 0xbcd3668a0046920bc2f29a044359568304f749940a8305802c0000302e02adccd9014000018179a80400600e0240280b29ba5424005814a289e40ca5a0f54600500001605005245018038090165374aa7c03003141a69a98, 0x176e68980c1395153d80ebcd3668a00469235ab32b403f6354bcf651f39c0854a0f406c5db4f02c0000180bb7344c0609ca8b3668a2815060b00a00000602adcd134f73668a540a4ca054182c018000018020156e68980e, 0x1426a15a31b161538085561373dc0ba9752561d2800d3d823572ad05a6124a692b1260640057bb34a480b8000040280180bb734528980c138c5ea2a7b0cf6f66cd110080580d5705f2ad1625c9b94ab43981600000c05014, 0x62e0594db4f0320880a4f651f39c0854a0360300000a00602edcd13018272a2cd90289ec0c822acc07c075e652ea52c50140000080500369202edcd14a260304e31702ca6da7abd0295153d80ebcd36402011ad35c1a42fd, 0xae37940c5030a2bd67080b00000805003b72d24025139b203af300c060ab46b00b5335029582208c01000003014009a48040180c1568d60176e689d14a580693cd70016000050030176e68980ebcd3668a3494f60304e545, 0x602800d13016af06b548018051a781656003cca80c00002805cf45aeadc278160000295e08b18a05000004004028018015795206b00bbca22c650309f05ed5bab5a180300000201401001815023452898834f20393d82e, 0x3e935031d53020030000040040280180b5780393d812bcb45a7080f55a3286b08b0740881053ba3a158084e73acbd67b2975556340a00000740c7ba8f01e0000180a00544e68cde2ec0318fb285f2d605588e03ebc406000, 0x32a6980a00f5ea08941ce79ee0415ad1e01206d4eaa4b280500000200800c0500ca30004070d6ae0a24ca9a602549a6a026118a041053db261580a000004028020035780300727b02804af2d165122413cd0301e3dc45851, 0xa98ac80a00000400c0701201946000d261ad5c00a03832a02670b4650615ac9a8153b4506600900000c055701ac038095180034997a8229cf3de8081056aa041d0090401e6ca009000008020030195c06b00ea3000693289, 0x63eca17cb581562380faf10280000100401400c0651801c04804aad028c484205169f3a058277a280240000201400c04aad01c0328c001a4c05007af54eea0ec151434ca069f01400000e8c0019cd352a3532020698cad82, 0x4fea7ef281600000c010041ad44c0ad18a4ca25489959f00f851a0e69e93c6601900000c04d1302b3780a0d60440328c001a4c5ed5acf7a1966547aae54b5550734f020a7d53cf0a7743d2781600000c0500201344cbb4de, 0x10018020180500b0791ac026898159bd462935e553f6514eac741c0141835b54648403305a1e13c389c93b6a5d5acb300e01c005d300e01c0000759e01c0000300800804d1302b3780a0d60440328c5266b00580cd3b, 0x2f741d4900c00002803a995340559d01a1ac0240000301949a8c009a260540a0d602c1e40397b56b432ccaa569ea7d53d8d00e0000180c0280583c8d601344c0ad18a4c01c1f29d58e839a7aa353edb462d8d32aad420807, 0x14eec4a920320000100a00603003a9a0134514cd1362e03841d461acab407a7b568050084e75eaa3e7b297b36aa1a7a9bb1b4f8d4281acc0580000301544d3d8d6107452a501b0f4d3c5d81400000c04807534a66a3545, 0x800803a9a533516a30160440457eb0568e8b405d7055a6d804d1301c03c062b4a28c6c50b17106d714d9dba7ca06b49a80333dd7aa8f13600436d4e020346a9b3614a818331b760e0fc24b1c97a2348cad329a4ae0b819, 0x1373dd49569b0e6a00600001400801807534a66a2d460320268a01604404689afd63603805d7055a03c41b4f161538080721373dd49297018ad00b8a169006c069ec11ab95682d3092534958930180011025103600005003, 0xb276528c25a1386a00480000e0240380001400801a9a533516a3009a2944c41b1702c08805d7055a03140862a7c0240000a00400c06007534a66a2d460320268a01604404689afd63603805d7055a03c41b4f16153808072, 0x13516a301a1acab4db00c01f44d3bb28bcb3e008bc8018001ac1a8b236495f8110000280100e0240240d0d655aa058bd3e0c403c000030154528b2770180000100a00e00c2c81501745289883ae0a04072ad9a618800818, 0x400ef2d1301e35804b580101592b5921d283802811060a8dad92100c72687b050e276e59ab5082020003580ac5eec32b5022000050020065d93bb1f650be67088e01f7226e80f000d60bda9203f6180780000602802002, 0x546a9c1c8060000080180a57b6516380900d3de8658d02cb28030000040280180701208a89abdb28b1e942b956605a739600200040ecd100c1600300055d5dd59a8fa5005800002009794049950613e01cbc86f204400004, 0x1e358032db003346722725160f8caac7492160030000080080180aa2603c6b00c0137940317b56b4328786a56ea9e8c006000010018020100268980f1ad384115e50180455ed3b00c1580300000400d5e80900cad68658d, 0x1c0481d0225374eeca0560180000500300801c0300e9a60040627b464270079d707cb1c2c1bb3987e91230818c2007fa2e4769e92f2712a602104ae435a6a62700800037c040080017451280800000c0380a00403004d13, 0x137967c2912f602289be7a18ad45f0d31acca02d8210100000100300e02802516bca0194480901ca04094d3030240009760a204c32d184f20200000700800c0100a012018074d30117968b4e15020306b2ad01e06003000, 0x2bf3d9a52ba0100000380a00744d3b8d65b60067781002b39119039426579a7aae3dc57c0400000400c0380a00802403289010b6c0083946496a89cef9c89dd098101acd3caf1953dcab96284a00c0000200a00600803289, 0x6d3d6d8014640212d27b01c9dc6b00907cc195000c9ecaca73cf7020ad42158804415a9f8090000295d2a809e0300027f5075880480000e00c052db0028c81cd139df3900aa771ac0200d2725160f8cab6d58cd3cf7306, 0x20073485fa28406b1b4a07b046ae55a0b4c2494d25624c068000040295697baf0ad00980000400c0380a012b6c00a320109684e01a02804273d46a8a359569b669e039830116953d95d011000ac96152802200005007, 0x4640e44e0c5198c9c0880001401c0480801cb6da52a860d4a27b2a25876500680000e00c0300a5b6005190084b49eda7809a28272a2d46034c5c6b014acc79c081a89ce26c08d3e026a4a83d8ab16aa0069fa3d091883009, 0x51539c0980000e00c050095b6005190084b40e406aa30d541c0d2771ac0340000701400e7b8095b6005190084b40e6cd80d0233480a317b1aa6c0680000e028032db0028c80425a4f6068d45660280000380a0060216d801, 0x109ec072db0028c81c80900a0340989c0229dceb8c50283581f2fd37c3b0ed87560cc1518485018d1d6f925a148b6143a92fc024002774f75b6b82b50280000380a0060356d8014640212d27ba8b5180d2921ad52809810, 0x2a02eb851355a03a69818016000040020097940600000602287809000018038020060296d8014640200727b4b40240ad69a9d5c04e1a802179d50aada8b518db2d267b3de83d19136ad2a9d9b58aaa27b00800000c05007, 0x56941c06800026358098000040280880300e0215680fa2603a69818026000010080160100180c0140194480d9f0a44bdab51ac21028839106a9d94583022000018080080280350f5236615ba95a4c0340000300402803808, 0xb314995b80d00002c010080080340a0d6034ad54497b9f0a44020000040200600a00801c07aad3cf3e15a17b0282110c85136a0e5708010280000400301b386a2a9202800004003a2c03c0000801602801d0f01a0686b00f, 0x16ac80c80001604d5701800001e8d01700000e738150000240901200002c09ab5024000048140720480a81703002400003a180600000b0265180b800018a9c0a8000180355181400002c098080060100300a2f6ad68786a, 0x3a0000d0110220000881ba760440001300602c1101b000044018089c200c0001903406800002034af40d00002602c0330d0340000a019032000044f80320000901403a0e40800102a05c0c0190355dc0a000014ae80d000, 0x120000083900600001801002000088090240640d01703a0780f80302c00c0000b00e06cb001600000c0580a02605801800014acc0f800016ae40f00001ea100e80000f34c0d00002206aca0110000440e81100004c05856, 0x280040881202c05c0301a9a206c0501001c0740aac20313dabb2c901c00003d2803a000052bc0140000537b0360000dd1d0340000352600c000078040a805c0001402c0580001301613c0b00000606404809000008060ca, 0x200080901400b2cc01000006014028000180140280001200c0a014000030ed814000024040710240000c80200400001121004000048190200400000239204000008012c140680000602004000018008068086b602000009, 0x40196f80200003404b4700c00002009004494028000080140c809028c54020000080640415c008000020019c8010000060120100200001e0119380400001c0300600001c050070000080880700e00003b0600e0000700d, 0x20180080000cea40300002602c3a8060000180480845a010000030080280180002602cd080a000024df00400000c0481c0060000189f006000018046a200c000082c401000014020064018040060000631300800002009, 0x280200601c04804]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 3394 89 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 707360 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 707360 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 707360 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
