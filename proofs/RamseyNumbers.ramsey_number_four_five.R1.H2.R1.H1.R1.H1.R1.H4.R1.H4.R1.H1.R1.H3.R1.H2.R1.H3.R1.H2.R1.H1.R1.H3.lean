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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x4b0630001b0630007624b0007614b, 0x650630004d0630006306300053063, 0x1001b18b1002718b0007806300069063, 0xc01b28b1c00f18b1002d18b1002b18b, 0x4947101402748b1803938b1c01b28b, 0x49671000416710005d471000594710, 0x51871000498710005d671000596710, 0x59c7100049c710005d871000598710, 0x5a4710005a0710004a0710005dc710, 0x568710005e67100056671000526710, 0x59481000494810005ea710005aa710, 0x498810005d681000596810005d4810, 0x5dc8100059c810005d881000598810, 0x526810005a4810005a0810004a0810, 0x5aa81000568810005e681000566810, 0x416910005d491000494910005ea810, 0x598910004989100059691000496910, 0x4a09100059c9100049c910005d8910, 0x56691000526910005a4910005a0910, 0x5ea910005aa91000568910005e6910, 0x5dcb100059cb100049cb10005a4a10, 0x4a0c100059ec10005a4b10005a0b10, 0x5a4d100049cd10005a4c10005a0c10, 0x5a5010005a4f10005a4e100049ee10, 0x49461800454618005eb31000569310, 0x496618004566180059461800514618, 0x518618004986180045861800516618, 0x49c6180045c6180045a61800558618, 0x51e6180049e6180045e6180051c618, 0x5a061800520618004a061800460618, 0x56661800526618005a4618005e2618, 0x5ea618005aa61800568618005e6618, 0x594818004948180045481800354818, 0x458818004d68180045681800396818, 0x45e8180049c8180045c8180045a818, 0x5e681800566818005e281800460818, 0x49491800454918005ea818005aa818, 0x4569180059491800554918004d4918, 0x45891800596918004d691800496918, 0x45a91800598918004d891800498918, 0x55c918004dc9180049c9180045c918, 0x4a0918004609180045e9180059c918, 0x526918005a4918005e2918004e0918, 0x5aa91800568918005e691800566918, 0x49ea18004daa180045aa18005ea918, 0x566a1800526a18005a4a180051ea18, 0x4dcb180045cb18005aaa1800568a18, 0x460b180059cb180055cb180051cb18, 0x526b18005a4b18005a0b1800560b18, 0x45ec18005aab1800568b1800566b18, 0x4a0c1800460c180055ec180049ec18, 0x526c18005a4c18005a0c1800560c18, 0x49cd180045cd18005aac1800566c18, 0x526d18005a4d1800460d180051cd18, 0x51ee18004dee180049ee180045ee18, 0x568e1800566e1800526e18005a4e18, 0x5a501800526f18005a4f18005aae18, 0x5eb31800569318005ab01800527018, 0x456520004d45200049452000454520, 0x45852000516520004d652000496520, 0x45c5200045a5200055852000498520, 0x49e5200045e520004dc5200049c520, 0x5e2520005605200052052000460520, 0x5e65200056652000526520005a4520, 0x454720005ea520005aa52000568520, 0x45672000594720004d472000494720, 0x4d8720004987200045872000496720, 0x49c7200045c7200049a7200045a720, 0x5a4720005e2720004607200045e720, 0x5aa720005687200056672000526720, 0x594920004d49200049492000454920, 0x458920004d69200049692000456920, 0x45c9200049a920004d892000498920, 0x4609200045e920004dc9200049c920, 0x5a4920005e2920004e0920004a0920, 0x568920005e69200056692000526920, 0x49aa200045aa20005ea920005aa920, 0x566a2000526a20005a4a200049ea20, 0x55cb20004dcb200045cb20005aaa20, 0x4e0b20004a0b2000460b200059cb20, 0x568b2000566b2000526b20005a4b20, 0x4a0c2000460c200045ec20005aab20, 0x568c2000566c2000526c20005a4c20, 0x4dcd200049cd200045cd20005aac20, 0x5a4d20004a0d2000460d200051cd20, 0x4dee200049ee200045ee2000526d20, 0x5aae2000526e20005a4e200059ee20, 0x56702000527020005a5020005a4f20, 0x454628005eb32000569320005ab020, 0x496628004566280051462800494628, 0x518628004986280045862800516628, 0x49c6280045c6280051a6280045a628, 0x51e6280045e6280059c6280051c628, 0x5e262800520628004a062800460628, 0x5e66280056662800526628005a4628, 0x454828005ea628005aa62800568628, 0x594828005548280051482800494828, 0x516828004d68280049682800456828, 0x558828004588280059682800556828, 0x4dc8280049c8280045c82800598828, 0x4608280045e8280059c8280055c828, 0x526828005a4828005e2828004a0828, 0x5aa82800568828005e682800566828, 0x526a280051ea280051aa28005ea828, 0x460b280051cb280045cb2800568a28, 0x45ec2800568b2800526b2800560b28, 0x526c2800520c2800460c280051ec28, 0x526d28004a0d280045cd2800568c28, 0x526e280051ee280045ee2800568d28, 0x5690280052702800526f2800568e28, 0x49473000454730005eb32800569328, 0x496730004567300055473000514730, 0x518730004987300045873000516730, 0x51c7300049c7300045c7300049a730, 0x5e2730004607300051e7300045e730, 0x5e67300056673000526730005a4730, 0x49aa30005ea730005aa73000568730, 0x568a3000526a30005a4a300049ea30, 0x55cb300051cb300049cb300045cb30, 0x560b3000520b30004a0b3000460b30, 0x51ec300045ec3000568b30005a4b30, 0x5a4c3000520c30004a0c3000460c30, 0x49cd300045cd3000568c3000526c30, 0x4a0d3000460d300059cd300051cd30, 0x59ee300049ee300045ee30005a4d30, 0x5a5030005a4f3000568e30005a4e30, 0x51aa38005eb3300056933000569030, 0x5e6a3800526a38005e2a38005daa38, 0x49cb380045cb38005eaa38005aaa38, 0x4a0b3800460b380059cb380051cb38, 0x526b38005e2b38005a0b3800520b38, 0x460c380045ec38005aab38005e6b38, 0x5e6c3800526c38005e2c38005a0c38, 0x5e2d38004a0d3800460d38005aac38, 0x51ee380045ee38005e6d3800526d38, 0x5e2f38005e6e3800526e38005e2e38, 0x527038005e3038005e6f3800526f38, 0x49aa40005eb33800569338005e7038, 0x59ea400051ea40005daa400051aa40, 0x5e6a4000526a40005e2a40005dea40, 0x460b400045cb40005eaa40005aaa40, 0x560b4000520b40004e0b40004a0b40, 0x5e6b4000526b40005e2b40005a0b40, 0x460c400045ec40005eab40005aab40, 0x5e6c4000526c40005e2c40004a0c40, 0x51cd400049cd40005eac40005aac40, 0x526d40005e2d40005e0d4000460d40, 0x5e6e4000526e40005e2e400045ee40, 0x5e3040005e2f40005eae40005aae40, 0x569340005ab040005e704000527040, 0x5e2a48005daa480049aa48005eb340, 0x460b480045cb48005eaa48005e6a48, 0x45ec48005eab48005e6b48005e2b48, 0x5e2c48004e0c48004a0c4800460c48, 0x460d480059cd48005eac48005e6c48, 0x45ee48005e6d48005e2d48004a0d48, 0x5e2f48005eae48005e6e48005e2e48, 0x569348005e7048005e3048005e6f48, 0x526d50005a4d50005e2d50005eb348, 0x5aad5000568d50005e6d5000566d50, 0x526f50005a4f50005e2f50005ead50, 0x5eaf50005aaf5000568f50005e6f50, 0x5a4e58005e2e58005eb35000569350, 0x568e58005e6e5800566e5800526e58, 0x5a5058005e3058005eae58005aae58, 0x5ab05800569058005e705800527058, 0x5e2f60005eb35800569358005eb058, 0x5e6f6000566f6000526f60005a4f60, 0x5e3060005eaf60005aaf6000568f60, 0x569060005e706000527060005a5060, 0x5eb36000569360005eb060005ab060, 0x5e6e6800526e68005a4e68005e2e68, 0x5e3068005eae68005aae6800568e68, 0x5e70680056706800527068005a5068, 0x569368005eb068005ab06800569068, 0x526f70005a4f70005e2f70005eb368, 0x569370005aaf7000568f70005e6f70, 0x569380005eb37800569378005eb370, 0xa9062010a10620109906201005eb380, 0xa146201099462010b9062010b106201, 0xbd862010bd062010b9462010a946201, 0xb1882010a9882010a18820109988201, 0xa44a20109c4a2010bd882010b988201, 0xbd8a2010bd0a2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd0c201, 0x9c883010b5222010b4e22010aca2201, 0xbd883010bd083010bc883010ac88301, 0xb9ca3010a9ca3010a1ca301099ca301, 0x9c8e3010bd8a3010bd0a3010bc8a301, 0xbd0e3010b4ce3010bc8e3010ac8e301, 0xaa0c40109a0c4010bda83010bd24301, 0xbc8c40109c8c4010ba0c4010b20c401, 0xbc904010ac904010bd8c4010bd0c401, 0xbd244010bd904010bd104010b4d0401, 0xa24e50109a4e5010924e5010bda8401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd0e5010b4ce5010ac8e501, 0xac925010b4525010ac5250109c52501, 0xbd925010bd125010b4d25010bc92501, 0xb4e25010aca25010a4a250109ca2501, 0x9a506010bda85010bd245010b522501, 0xba506010b2506010aa506010a250601, 0xbd106010b4d06010ac9060109c90601, 0xb4526010ac5260109c526010bd90601, 0xbd126010b4d26010bc926010ac92601, 0xaca26010a4a260109ca26010bd92601, 0xbda86010bd246010b5226010b4e2601, 0xaa507010a25070109a5070109250701, 0xac9070109c907010ba507010b250701, 0xbd107010b5107010b4d07010bc90701, 0xac927010a49270109c927010bd90701, 0xbd927010bd127010b5127010b4d2701, 0x9c928010b4528010bda87010bd24701, 0xb5128010b4d28010ac928010a492801, 0xaca28010a4a280109ca28010bd92801, 0xbda88010bd248010b5228010b4e2801, 0xb4e29010aca29010a4a290109ca2901, 0x5a883110bda89010bd249010b522901, 0xaa88311082883110728831106288311, 0x730831106b0831106ac8311062c8311, 0x5a8a311083c83110838831107b48311, 0x7aca3110828a3110728a3110628a311, 0xab943110ab1431109b1431107314311, 0x5a8c41107b5631106b163110ac14311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x62d4411083cc4110838c41107b4c411, 0xac144110ab944110839441107314411, 0xab564110a35641107b5641106b16411, 0x839451109b145110aad45110abda411, 0x9b146110aad461109c1c51109b98511, 0x62d441909c1c611083946110ab14611, 0x83944190bb14419073144190bad4419, 0xbb1641906b164190bc144190bb94419, 0xbb584190bbd64190bb5641907b56419, 0xbc1e4190bc1c4190bbda4190bb98419, 0x828e5190728e5190628e51905a8e519, 0x730e51907ace51906ace519062ce519, 0xbad4519062d4519083ce5190838e519, 0xbb94519083945190bb1451907314519, 0xbbd65190bb565190bb165190bc14519, 0xbc1e5190bc1c5190bb985190bb58519, 0x73147190b2d47190aad4719062d4719, 0xab947190a394719083947190ab14719, 0x6b167190b4147190ac147190b394719, 0xa3987190ab587190abd67190a316719, 0xac1c7190abda7190b3987190ab98719, 0x72906210629062105a906210ac1e719, 0x6b1062107ad0621062d062108290621, 0x83d06210839062107b5062107310621, 0xbb14621073146210bad4621062d4621, 0x6b166210bc146210bb9462108394621, 0xbb986210bb586210bbd66210bb16621, 0x62d48210bc1e6210bc1c6210bbda621, 0xa314821073148210aad48210a2d4821, 0xab948210a394821083948210ab14821, 0xa31682106b168210ac148210a414821, 0xa3988210ab5882107b568210ab16821, 0xac1e8210ac1c8210a41c8210ab98821, 0x8292729072927290629272905a92729, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0xb3947290ab147290aad4729062d4729, 0xab987290b3167290ab167290b414729, 0xaad4929062d49290ac1e7290ac1c729, 0x83949290b314929073149290b2d4929, 0x7b5692906b169290ac149290b394929, 0x5a928310ac1e9290b41c9290b398929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x9b14831083d28310839283107b52831, 0xab1683109b1683106b1683109c14831, 0x9c1e83109c1c8310b4d883109b98831, 0xb2d49310aad493109ad4931062d4931, 0xb3149310ab1493109b1493107314931, 0xb3949310ab9493109b9493108394931, 0x6b169310b4149310ac1493109c14931, 0x9b989310b3d693109bd693107b56931, 0xb41c9310ac1c9310b3989310ab98931, 0x72928390629283905a928390ac1e931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xaad483909ad4839062d4839083d2839, 0x83948390b3148390ab1483907314839, 0xac148390b3948390ab9483909394839, 0xb3168390931683906b168390b414839, 0x941e8390941c8390ab9883909398839, 0xb2d49390aad493909ad4939062d4939, 0x83949390b3149390ab1493907314939, 0xab169390ac149390ab949390a394939, 0xac1c9390b3989390ab989390ab58939, 0xaad49410a2d4941062d49410ac1e939, 0xab949410a3949410ab1494107314941, 0xac1e9410ac1c9410ab989410ac14941, 0x59082000510820004908200039082, 0x538820004b8820006908200061082, 0x6c0820004c082000638820005b882, 0x3a1020006e0820006d08200064882, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x3b2020006e1020006c10200063902, 0x6b202000632020005b2020004b202, 0x63a020005ba0200053a020004ba02, 0x4bb020006e2020006d20200064a02, 0x5c30200063b020005bb0200053b02, 0x4c3820006e30200064b020006c302, 0x6538200064b820005c38200054382, 0x5190a0004990a0006e5020006d402, 0x4c10a0006990a0006190a0005990a, 0x6d10a0006490a0006c10a0005c10a, 0x5298a0004a98a0003a98a0006e10a, 0x4b98a0006a98a0006298a0005a98a, 0x5c18a0006398a0005b98a0005398a, 0x4ba8a0006e18a0006d18a0006498a, 0x4c28a00063a8a0005ba8a00053a8a, 0x4c38a0006e28a0006d28a0006c28a, 0x6538a00064b8a0005c38a0005438a, 0x539920004b9920006e50a0006d40a, 0x649920006c192000639920005b992, 0x5ba120004ba120006e19200065192, 0x6c2120005c2120004c21200063a12, 0x543920004c3920006e21200064a12, 0x6d4120006539200064b920005c392, 0x5ba9a00053a9a0004ba9a0006e512, 0x6e29a00064a9a0006c29a0004c29a, 0x64b9a0005c39a0005439a0004c39a, 0x4c3220006e51a0006d41a0006539a, 0x6d32200064b220006c3220005c322, 0x5c3a2000543a20004c3a20006e322, 0x6e5220006d422000653a200064ba2, 0x63b2a0005bb2a00053b2a0004bb2a, 0x64b2a0006c32a0005c32a0004c32a, 0x5c3aa000543aa0004c3aa0006e32a, 0x6e52a0006d42a000653aa00064baa, 0x653b200064bb20005c3b20004c3b2, 0xc000000040006e5320006d432, 0x440000003c0000003400000024, 0x640000005c000000540000004c, 0x9c00000094000000840000006c, 0x57400000564000000c4000000b4, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x89c00000894000005fc000005ec, 0x8ec000008dc000008c4000008a4, 0xcdc00000cd4000009140000090c, 0xe2400000e0c00000df400000de4, 0xe7c00000e6c00000e5c00000e3c, 0xf3400000f1c00000f0400000ef4, 0xf6400000f4c00000f4400000f3c, 0xfbc00000fac00000f9c00000f7c, 0xfdc00000fd400000fcc00000fc4, 0x100400000ffc00000ff400000fec, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x107c00001074000010640000105c, 0x10b4000010a40000108c00001084, 0x15d000010e4000010d4000010bc, 0x31d000000ee]
private def sub_c_0_0 : List Nat := [0xa8d50ea180097166aa3996a95532a1800b3002a5c545970002cc00aa892e000598a86028004b800b61ec4806b160180000ab1801800583b0a0140000600963002000b0561002005b1162802000b05612c358400160803006, 0xb3244d89a78098da9a9add0946e881aeb59809456af1b06002ccae762750db5ae86a812d758246aaba4dd19d648caaa217f2fcd02a2800654d10e8d440016656eb11052ba4002794f0dad74000b32b9d742e90c2b9c004b8, 0x5cf666c1913626ca9a21006ad5111334a646d68252eb0c212d6eb382fe400002e7642ca9a21d2644bfd979002c6c8d923076b43f4252d820000173d996420dccbade646000fd9fa680c8800321644c8cdcb21001668052e7, 0xd95b33674f0d9400598b320288012b25e9e6b42fface23ac284d5a440000543b06c6aab1ba666c919117eb0a002cd00ab33556a9d54b06002cd00ab3244d89d43a8b60c8019d5bac44130615d6ba41e34a200002cd00a, 0x6ca09025312634c6800598b3366805571ad159eb9573aad5d2c1b34001662ccd9a014b9eb4567ae35cab9b65b07559b3575094c6d8d800634c6d8d8006d0da53c576634cd19997e634002ccaea5d6b79720615bab8cbf366, 0x634da0253195d4bad71861664002ccb326327e9713190012e2ccd466cada18cb320945ed752dd0c2c640012f15cbb18d0009716600559ab335a2b3d46abf54eb0d54ac5556b1d58ac9566b2d5bacd5718d2e45bc5e572000, 0x698d55ab3170705f5a132867ed000981300018589af4634b5c99163654bb0742d1332095a63173366640030f684664cc80097002aa317832c3f18119600166805598b335a2b3d69ad55aeb656dadcd96b7ae4ae0be847346, 0x3320025c59ab31665b2d68aceccabb547a9465aa6b135e95383c88ea9ec69b404a5d4bac30999026b4458b1162ed301c34265073c0980004a745a1330070c5c0001304ac3da11b9070c9993b636c865c09800b316697a079, 0xb3402accd98ad159eb4d6aad75b2b6d6e6cb5bc09b0c332b92b83555f4239a330222cccc58aed5f245c09800b3402acc599ad159eb4d6aad75b2b6d6e6cb5beb831915c201762f85dabe48b116001662bb1965e81e447302, 0x39e002cd00ab31666b45672266597a08e626da1b49cf25e9e45736359413425adf5cabac1231268ad597632a078bb4092fb6228980900012267168aed000744beb115d8002ccb686d2459752eb09673c0002406ed148b000, 0x5c02456899b372d318782526400184b644b0b8000599014b796d2e01f8b68002df5ae4c8b1b2a5dac25b225862e0003f97e5a2b7c0059a015662ccae7636d96b4567ad35aab5d6cadb5bab79136d204825b55ae0b94e72f8, 0xb30b9ecc91368c4ad8dd4666804db284d5e82b83c9cf0944c855aeb6aabe0129cf0001285592c59a2ac0059a01566489b130944b1752eb59ab6030b175b4c9d8c04d39acfc9907f2fab4499000b34028309135ae4c8b1b2a, 0x5cebd57c31922d602bf319001604bcb19000c62b8318000b9eccd7c156459752eb07409da104d096dad8c000a9ebb97000004e135a12da00002acd113398c08e7800b340288990068c4ac97aff63673c7e1000012e2cd00a, 0xaee666a756daf0730e7d6eaf2b644756faf41896d0275c15ed8c2fd6321289600e5d6c357f84b2c4ce16bacc0fc2ac002e7b336602512c156bad6c2cd5fa12d8fb382f40397880e0016657eb6b640ce425aeb6322b18c800, 0x372c600059ab32400e62d904eb68312eb63012c9600e63eb6186aff1fc58978b1901c001662d71ce1fd7f31900166575aea04eb69a136a096c60004b801566acc2e7b32402b45696cac6eb3d6aa8d51ea5196ad6cd2a6d6c, 0x5ce9e17bb27664bc58b333048b2da812d230bfd6bb225fe0005607b650ccc002e73725e968b2f1220ddad3320005e43d2f7634002cd2e72007316c8275b4189772fd01c129b5278158bc57c024694bec1bb5a5da24593ad1, 0x5c0cd99c3215babb80700097151ea533800166aa654da9ccd8002e7b332e2cd1005b21882536a66cc7425b1a680c197f8fd5dcb816ed47a95532a6d4e5fe001862ee634c19a033220440593aee000b5d6617d0fcbd999000, 0x11cb48312da5c6b759017e67ac897f800b3366173cb801d51aafb66ac0128472d20c4b6971add6d412d712dc2fa03800598b34038472eea98d859c32301c001af35f6c096177000b35664801cc5b209d6d062630bfc07304, 0x6bcc4407adf3a4bf97d8ac01c002cc3206d6ba16bb2a6be3f48c31d5ead1576afe5f603c0780061abc096aed612d7c0017e5aeca88119c61ac2496b5e00166590add5b85e4bf3045ae3f480b0d6300025c598b3351aafd60, 0x2044b9833092f2c8d9700e000c84bf3066443f48132f5dabb400323338c1d76800b35664e617f5c6b680059ab336616cace39823aafd6001e002cd598156400072e85fe7316c8625b409db5b2067212d8c338a98cd8472e0, 0x5c474d9503c6c866d88ae944ed28070003a65f5889d3001665712e20016656e35e000bfd83ae35b47ed9e97e64ec90dcada00166571ae30016656eb070012e2a32ff0016648000ea86c84078625ba6e8ceb245b4bb56bb2a, 0x5aeca88127825cda984d53646b6197179aa80017384aaa60016cace154d81a3367a9b53aa7800b31582a7000b3023aa6800b3357db3800b301e5b0000b302a855000b30bd1898aa6be0008000e39ec097fb665b41842635e, 0x20640986b06260c61a98256a6000bf322aac0017fd54aaa002a1b385e8bb6a6d5400166aa62ed0000399434215609ce82d9200002cd00a2262ac00100156039afd4f0c4135a3545a86c1cdd19d649550bfaed01c00183b21, 0x61a4c080b5e6200958c000aaac1d9080e650d09a9b183f4c899f9792f6c918c0005c755183b186300016bb1b256d7cdd19d648ca88130d60c4c080b186200958c0000144ac9580001cca1a1313a86c1cdd19d6495596bb2a, 0x9c8000e650d09811fb5c6b5db02f42f05f18db0764840985b0d64667080b086b0ca9af01104ac400880001404408800971518bc178000039a131815609c07827000039a1555636c1dafb18374674bfb24654b5c81103, 0x256d18ce84f6a8d6c13b23078d21ab000688c44ce99d000d55ab0276a60017382404e0008000e68409da3011256d958db685fe3f2a9b345e86718436004ac61aa811000b9c99318000b9c09b080016657599c0000287e0fc, 0x4a09800599b34c81890112f0b79921ba2f8b759d029398c45a32e8334ca008800b32c499032c67f50d6f32464a6e8cd17a5baca014ae86220440000e684ca0800110c41841319c6a673972ae26c0bd1ab2ce01c0007e31b, 0xa86c86c199a2260e92cb6861eb50472eeac065eafb62aae0e2acaebab4092aeb55abc7388030359645480000b3402973d9922609880355048bad6a0615bab7c81b005a8002ccd4404a89857adc5e65f481b0020000169afc, 0x72d102604f6d0d7ea78fc256c85af3466a8daccd027648d2191b2b2f2044802d65c444db030004c5fc57af30220008093062244c0000ab34cfc08b39658dad2c83a5b244d89b54200ba1953443a40440059801566accae7, 0x63754d7fd556d0d813cb02200d11a4a5832ed90088005ce0dccb8005ce0488000001c098803025b20e8130002f0c1daf1ba2fec916b902202c348000001c3f18db076bc4ac81b465ae0e8bf97d5ca0980035304a89807062, 0x5b20e8818003381840880e1f8c6d8392b37440da32f15ae0e8483192feb9813000971519b30250000380899c0c20e012b4caaa0e98db0704cd7ea79035ae5fcbf2e6022002ccade04c0000735344c094088266bec4d7a365, 0x1666cc365ad159c09d7f5c95d8cc9965e81e44701226404800599aceb5000598ad05fc0000e3380e030825022098819786c0c1d671ba074c3da334c6145fc13000b321353cadb3745f16eb115aa0a07f2dc2fe00007302, 0x626bd0bfb65636cd1b02d4aab5dd84012206d8c09879264b72beacd0962b9b4af8630048000256c0d9587b68258c616c2cd5f0c5c743275a26e5668005cf5ed6e000b335e899000b315e43c800b3402abc013000b9c09012, 0x6bec4d7a17f026d958dad404b54d7fd5504cda1b03020f22b8801325f0672b82cd02600173d6f59a002ccd6e3380000556d264002cd598ad81e40000aad60980059ab315a812800b335a409800022038ce0250c20e01335f, 0x5fed780703965474c1c8000222ac818125b418807aff6c6d9191825001668e60120000440901304a0988197863753c3104d60ec3cdd0110003f095b1b04c00008812026039a303a334c3d78d4512154db504b158b4c12800, 0x2213d7404d00004588ae9096d282600002289d13353096002a19ba60e0e4005995b60940000e022044005995d40440000e0222ac818125feb69908616bc094cc324072131879d067ace8bc80e00004455903024b6830ae2, 0x540f5a204f5d04c80000e022094dd061078c8426b286841e4be3256bc400271ce62040c0034067e5e48000001c044129ba642ca1a117c2f412da033f62213c3135b69065c3c80039a5e5890620000442604f09ad6c30800, 0x780a1a599a00166570903000038088250726e8cd06107840d8884b684671a9879050d7830800022038129ba6421e426b11654bb02604b05065d6b3476b43f8122d52005f03c8005ce128123120480005580f26467000011, 0x5b2c081503d68814027b396d6138ce3003986e57987f15ebf9658e81fcb28ce00001cc796797e5e61fc740e75fc7300011361ab2c57af33724098f19c000038088125fe40d6d0253f6740dc97a684b88cc32909cca988ae9, 0x5c074d93af65963f59f30d6021ec1e2ca600588e680064ec98bcacb000038088125fe0956d1b9334c457404f3a6000070ab60473cfd9033a00025c54839a000092da054bfc9903d338d11af05009cc7ce60000220385599a, 0x5a6b60b130c61a3f5668005aeb303f2d80000396aaca0f6b4c0001164cc9c55b020540f5a204f0a0c7d9c8af596bcd8217e1fa74d8693059a0016bb0007a74c0001101cbd055ad2024b68e62ff39a40c151d064352d9e336, 0x63e9e0273072fcb759b8fdaa62c18611569cbec139150002ac093065ba0001504e688b700001101cbb976d4e32ed9d6db3804ab6c003616c46616d80001c0957a2d259a6e583932338b68001cd5e82ad6932764cbd8802cd, 0x9e13c0000e022b5481b5f6265fdb2b345a954cccb6825e4540000e022bd9933271d0201651003f440c8ab5f6265fdb2b345a954cccb6825e2000000e022c9993af6100400fd1031d0b29792d0156742a68925db5119c0b1, 0x642c6c128616beb685580fa9a2a8e62ee5b6c7ccbb276bcd8480259120b296e3071feb5d6c04f09e0000732664ebd97908009e401b01fb20613c0000e0227e8e89035e6d80bf1151567416ead9a9a409772cc32e0f595d44, 0x61e7300007c1cebf83f8b066e7300000e594b3cbf8fe5de5fc0000e0fc39d82aca1fc5fc0000e2fc6e4beacf680c14743192025f4002cc5a25f480b052fc000072ca59e3f84800015603c9919c1000017fb380c20000880e, 0x1207316a0125ba4c8bf0e80febc03f80001cbfc818250f85ed682d4000bcd6882a5a0000ce0ab334c08bf17d60ebfd9c2eda9a5fc3e1cc650964e600001c2accd3023385f583aff670bb6a697e0f839ce62d55ded107f227, 0x33002c000115b8d20058276a202c0001165cd2005827680d48e700b000044cb916656c543d5525b80017391622c00008b426b689ccbb2e69002c13b406a47396d000b3002c058004b2245a135b44e2c188ad400074055b0d, 0x7a1fc0000e156c341ead0372404129d35fe73c1e800156c34480e8016bc056b2a11e24585b0907a5896b83d000038ce1cc5aeb8c5599a60439d7f2ef5fa404b13075aace19b2e0aa15456a32a1604c16d00b44e45d87b43, 0x64ec98bc917000044fd9176a6d7c09b6563689aa9d556d0ba19834462266c8b8003f62ace81cc5b2c14990902fc1f08b80001cbfc81b3b67cc858d8253f65ecbcb5f60ec94559d0338b64990ad000045b5b6aaa623c0007f, 0x9f556a18615db53566880372b445597a5aa3f97787e15eca89900009f556a18615db53566880156bfc090ad60ab5d9513022e000070ad22eb548a8ab3a00496cb05680cfcb12cb398240993191d05f8568006447ed9f917, 0x1fec9d932f65aab288007b1fe0000732104a6e47fb275aab28801020f6c357b130154c7d13000022b5d8003c6b69612cb643380000735faaa0e41283900003aa183904a5ec0000e39ed7da312b6045e012b073745e40000e, 0x25a45c0000e22e4c96784faab50c30aeda9ab34400ab01eb5c1eb2a2629e07f9005a24c8000e7016bd88000001cba1b42e32f25ec1c8ab01e048ce226670bb6a68ff59ec788130d60c0f4b12cb5ecb559f87b1fe000071b9, 0x2024c179b6b1d04ac05ace6be14183978aaac0898000022c1d7fb3866cc0976d4d5c150d68932aa62c18eaf75e03f4990006d6c819c8af5bebf89900001c13eaad430c2bb6a6acd1002ad7f81222e4c8bf1cc3f41f96aaef, 0x10003c3f918202d29688912f60000708f22e96427d55a8618576d4d59a2005580f5fe0489917d37274d6791360abbd9993200013eaad430c2bb6a6acd100b445580f0febfc0931126474c98b6b2602bd77932000ba1b4090, 0x158b3c481b960ab44bd2d825c4c80000e5aa9659412e62212c8c34a5f62449700001c23c8ba5926412da104faab50c30aeda9ab34400ab5de4b56a97b5ae2b4fd17b00013c30aeda9abfaaa8ab5de4c82588f22e966a1acd, 0x15423c1d84d09c669af03b00073d7f8253a0b8d9503c6c89601d84c6bc6e41d8000220f01e00001c0941280001c2ace7b025fe40ce68252f85ec0000e09f556a18615db5356688015603c3faff02423c8ba5926412da117b, 0x45a981339c9600000e594898000ab3343f1afaf4626d94571d06d066800011aa67400031b09e4ad9619a000bfcbc360024bd04780009f55427000022d4c268002641302600068c0ec2600015673ce817b604bfd71b1b, 0x22ac6c1292b2c6d7ea79ba604c1cbe0280a00a4ce35e69a3f81e2d6a889e00000e5aa670000110520a40012b154b38bdb026be5e0129ba60ec44281630000eda306111ebb5811963344ac8aa266ca960b192f3a02b4ce115, 0x4b213eaad430c2bb6a6acd1002ac0787f666b3cdc97a5a24b9710005beb28e9ae1000b293c2dd01eb7c002dc5bac156f0004f02ad6e80059623d6e0005a82b56d000596b2aa1ad4000b2827acb0009e01daca0001302684e, 0x13eaa8ab0c2bb6a6aef5fe04982d4359a200bf07e22e0008ba5909f556a18615db5356688015603c3fae25debf88990109646168b4a12244c0004faab50c30aeda9ab34400ab5fe0497130512040473ad15c400007117, 0x5db53578259122d29788005fcbec73af0000b458880b4f2bb8002e6120ba0002e55a8b35730005c8130552e50004b5712e4000d95b49d05c40016511325a0000704faab50c30aeda9ab34401135ae2b4e61173f44b56a913, 0x5d0bd97c0005ca9e1652e65e4bd80008026440568aee5e2bc80004b09f5545580fa8618576d4d59a1fc991185e21f19527926289d7880044e461a8a2700013ea18615db53566d555fe048559172fe1f0b119c0f800027861, 0x61000027d550febfc090ab59e240dc91760ab40e997a25c4b80000e59eb3c002fc5cc9e16faca5e2b41809b9606c100004b230c59818005be9e1802fc5a0b3081301000b993c2ca100c00002e64f0b7c3fafc000b696f2e1, 0x1f800008813026000149d25aec600004faab50c30aeda9ab34400ab01e1fc8c1d25aec5c003646b844d8800002265d87800600b996e2785bab942630a6180016707f5a0c45771312feb5d850005cc6e5848005ccb7d6512e, 0x230001ae8ae5fe40d8d8251544acbdaf46045f05700001c40c818006ba3f0e78ae6be2a8bc92b59c141813112f06e8128ae000c6d9a3686ae658ccaf425e2b9130ae000d159584b0527498bb185c6460e797961604d8d8fc, 0x5ccb293c2e55babc873aef25e0016e33f23000170b0459ec2184b2e618c3c570fc000c407e0ae09e4c889d555ff50db48ab0242a966880230b3d7719b2faca87f8ae0002b827d4326444db48aa59a3f1881b9330c45ada79, 0x5c63f0002dd5cabbd71800230b849787b2f25eccc9d2230001652593a400196b3561e74057199000b296eb005ccb70bc17e6545ec002ca2f05e40004faaabfc090aba864c889ae2154b344017e59803d6807f2623fcbc000, 0x7603c27913a8618447ae266c2a9702cd5fabd43f8e71fa5fc972f76542c05731261ec75a431f00004413b1d000b283e318000b996e2dd6005f58b8004f0b98e6310000b71733005ba5f98580059445c8c0005c23f17b118, 0x5f4c1c73b1d050141a6b5e078242a22d6026000260921560ec2791301ebc6a1ae205474c550ad5fab601500063e0e588b44124674dd11504a2480035f5e8c6c491151240018f8b15e8bf4130af59cb88281630720e4000ab, 0x60e001730fe5f4001732ec33a000578b1aa02bc000af5cab75700b10002499b0af000b2c30892000b296fadd5b81313c2e55ccc01661d32fe5f57704e0001313c8260001304904b0541340982609c4558d82515553cdd2fd, 0x640000262e45948498380009e18576a42aaa3f13426133a8480059a4168ea3319d001669090fc000be07e118616c418b9fa63004c1319c09c2bcceafa096c1d8fd5215e00096b1c63e00008b1463809ea9b5263800058d51, 0x124b291732d0001317225c658000262e4594c99938004d013c30aedaaa9c5933260003f10ea4e4851a993000b348750e8006494fa9eac964a002a0d3da7cb21920005942492132300024976892000131722686420013c0fc, 0x2c8cf4002cb5fecf0002e4596ce99d8000c2bb57f86710c2621c33a0016604c0980016604308600166033867000b2d9a33900018576aff2ce3b0c2be6668000050ec1d80019632d66118d998004f07f998000b347f8ff000, 0xaaabfe31c1245c3c0b5334674ed5e034b698002cd20b696000050f01e0000410938c6d280059812624c00598104208002e55a8f01a480067ad15a280067cd09f1b45000b2c74b42000028748e9000b2c4918067c0019e2cb, 0x2ced700033c0ced6c0033c0d4d5c005980d41a8002cb6785a9ab000672ceda2b4e6a6d51aac3569c001720936aa0019e0636a8002cc0630c6000490826a6001a4b2c660d31a70005c8b29a634c00013c30aed69560aa6d43, 0x6d60017f96a384ed9b5000b34708e10005c8249a534a00002acd104208001b0b666ce0008436282ad98002cb1d8d880000ab34420840005c8475b08000144748e8006b6d71aebb96c00019e1bf6ba002cd1bf37e0019e2cb, 0xa90002cd1bb3760019980400cd39ab3576c0d9ea2d486a8cf6a7545000b2ea754e00152c5dba67823d2a70000143d07a000b302ec5d80077ee907654b0012c6a3307a900016e2dd7dd51800357208d09a536ba8a00165b6a, 0x9eaa6a66800b3488d1180099aae66aaa8553445552b9000ae55d2bba3eae400297530a667d4cd00133a664cd5133300000460ec8190b2300cc9ea2b5467b522aa55676ccedabd57000b956eba5aac001658f0aa80019e1bb, 0x9ec6daf9cd39e1f48187d00013d8daf32c66e9899cd39e1f481af30000eda3279a9e23d8112b6cada0e83650000eda331b04a4adafd4f37414168d4f00013eaaa7143a93a364f5001612c1003b0e00c004cd9ed338004f4, 0x65e0ec0058293a01258cbc5480a00003b09ad19b2915636094959636bec08dd0295a21e41434d6bc0f0485445ac094000115d21e40008f04a0a41480009ebcc3e9ba2f8b4481829024135a682861e0f1af3630f266014800, 0xaaa2ac47ad95a150c991135c42a9669b90fe201661025ee40582acf5de1ecbc17d65496581999076ca030aed00688d3b2549ea0a2c149d54928d4525d4000f245a999aead13f4e409a002c14a50780018b31d5f2d1c3d30f, 0x11eb66a1932226b88552cd0fe1859b2e02825f1b61ba000044b197c000b9c2b16300004481915000b9c2890300039c1499a60413ea1932226b88552d9aaab416687f100b30812f799c1e46187d0013e27b8c40f20001284f, 0x998ba4324d05f27598e8246240dc560000220dc1b8005cec098334066440498aef6881ed2c99b650cbc560376b20dc00011048090000650c8bf574800b30228450000221782f0005ce1782f0009f13dd4d2d600013eaa8ab, 0xb3028450800b301bc37800b302204400001451ca380011eb356610160a6e567aef0f640981ccc0c2cd9701365dabfc8a88a31cdb8564415e6c18ba9c677ac4c0059a38c718005980eac18000112064d9c32f3000b34dcacf, 0x160a4eaa499800c2793222750eaa9785fe18447ae215688d76b365b22a93b2545c0b4166cf50fe200dc97d0504d9662cf6548c9451014b32e582aef51a1ee9652b332178ad31380451dff8887621bc50bf887c79589800, 0x5c04549b0b66d8d3400582948d180002509f5545588f5b2b42a1932226b88552cd372b3c402cc202bbc3e87f204bdc30aed00688d3b2549ea0a19b2e0b05275524cc99ca2a6791526c2d8dd4f85acc4d4b4d7502ad27331b, 0x1e0429b1c122ccd8c0058293a010a390a8c7219202457cb140f2b6300002acd10a214001d23fc110d7c00120138e91af000b302704e0000144809000004a13ea1932226b885555515623d6cacd0feb40402cc204bdc30b36, 0x1a034005825152945b8e70526696cb0209f5556854326444d710aa59a6e43f880598408bc17d6549657bb03202c143d9990768019425d33733830b365c050576aff2f93324eb2f61e8f5ac9d0048be43eb6c6bc45416b5f, 0x6d4fd5c423e088f9a5818b06090148a8c76d2fe842109eada00059a420840002e70600c000011088110004cc09f50d6955559a1fc5593899e4e48a9d67084e00028a5124e1d3cd20cc455c21380004549b1d6708d9400598, 0x2402709c368a9e3a91c138001338be04fa86b4aaaacd0fe2ac30b365c0506c149d008bfc993a77dae112e9e505b159f14374708e0002ff2c85966654f00160a4e9135c4270900044ca4c9344ce2f813c30aed5ff554090ab, 0x25000089ae213096427d435a55556687f100bfc090ab264bb8be99b3a6ca48090239cbbd7bb281ce26c4d3129e8c7461af9134002c104fa86b4aaaacd0fe2ac30b365c1332671412f8785b2ccf3a7274021135c44c934265, 0x5da7fc4d1ce2ccda9fab885368f9f318b060eda13d10426070d3cd34f89fa8f51f0b8551cb81c0000442e05c000b9c2e05c00001027aff7da794e11324bacaa671135c42a830aed2f88e1c212805af9631a4039c00005128, 0x598b40dc902606bde6749d5122de52ba40f230d7cb1d038c580e0005b2c0827d551ceb42a1932226b88552cd1005f8bc32a3361fd66102372c0e672f716ee903c8c35f2091ac97c4b24058287b650e9d2ea896861859b2e0, 0x8325bc7a2f339c002670792f839ec14cc604b640e04f26444eaad432f0b42682e222a2a9c22cd1001fcdc97d598ca8809024b2c157bb030f630cccaf93acc7412037624738002d960413eaad4326444d710aa59a1fc400e7, 0x462cbcf5800014538a70001ce0a4cd30209f55401a1d226b8899271b0527593178a862a9668805b2b40beb2a4b2b3080b050f66643f9b9204c0d7b86166cb817fccc39c071d24d016cbe58e8246240ddb28660a8fb4b51c2, 0x5fece176b0611afad1c000b30234468001ce0a4cd302b05274019135c44c9932ad9ae9c4278615da938bc555a862a9668805b2b40beb2a4b2b3080b050f66657fccc39c220353ed7cd0f11f1eb078fd14528929d349ff9d6, 0x226b88992710c2bb52758293ac98bc543154b34402d95a05f5952595984058287b332ca03f9025eebfe6600455a7ac781472150663516f1e86b844240471009e4beb1a6795d40b712b342269d6108cbcd7000b3034c69800, 0x650bfec14cc93a0107814721451a0cc6a2de3d12023f471009f59cb3cb3d53b3b40e4365fb3e77508f85b89507934226a313accbcd7000b303646c800b301c839000b3472ce5800014518a30001ce0a4cd30209f55401a1d, 0x60413ea1932226b88552d9aaab416687f100b30812f70c2bb57fc9d16c1f5d236c1101a9f33f505e0bc0000335d3795f0e70526698104faaa87489ae22649c430aed49c5e2a18aa59a2016cad02faca92cacc202c143d999, 0x47c0bc001ae1ce0a4cd302b05274019135c44c99317809f556a18aa59a2016cad02faca92cacc202c143d9990fe6e4813030c2cd9702ff99933817af963a091890376ca758be3ed0f21a8e73ac05e002c14cc22a39c1499a, 0x10a000879c674cfa44288500002acd10f21e00073829334c08278615dab66c149d0642200e1ae00039c1499a6045e027d55a864c889ae2154b34402d95a05f5950615dabfc01d8293ac98d702f9a0a240e4a51101a9f33f5, 0x60a1ed9419b6861fcdc902606bdc01c9d008fb5c41bd2cc6b9f323e47afd4572a41f87425e3504bb04a319aa05adb04dc8110a32ddc37b411489464bb960164428000221642c800b3032c65800226b8827aff10af42428a1, 0x37240981af70c2bb57fd8299933a4e80494c214e106a038e91522421872f17caf54bac74123166b27fdb5463302070004ceb05298be28994a2dc178e70526698117809f556a1932226b88552cd100b656817d65496566101, 0x154b34402d95a05f5952595984058287b3321fcdc902606bdc30b365c160a664ce0f230cbe2f96cac7412037624214000b705e39c1499a6045e027d55a864c889ae2154b34402d95a05f5952595984058287b65066da187f, 0x60413eaaad0a864c889ae2154b34dc87f100b30811782faca92caf76064058287b3320ed003284bb60a4e81c1e042a091ae00160a664ce5122de5281c22a215b617c9f13dd4d01c00039c1499a6045e027d55a864c889ae2, 0x8a292ea0016f295b180d3c2be57a8240c4d649c01c35c3c0a390a30259a31c8639c9184424047c625f2bc63ca26a2481c00039c1499a5b2c0827d555a150c991135c42a96688059840582be235c598e70001ce0a4cd2d9, 0x5ac50d4d29b2f8d1a6bab469b33d3f01ca394649a0d70b8dc83e8001ce0a4cd2d960413eaaad0a864c889ae2154b34dc87f100b30811782faca92caf76064058287b3320ed942d3336d0e6706166cb80a0aed5ff60a6649d, 0x216431fa989000708e21c3a184300010b21842a8590b0000701782805e0001284faaa2ac47ad95a150c991135c42a9669b959e201661015de1f582ad30fe4097b8615da00d11a764a93d4143365c160a4eaa49993398d83c, 0x82442c863f821600181132226b885504f0c2cd9702ff1e45a9fc1c30003c0790f1a1a3c8001ae142f51dba9136b4b0d700091504d489b5a586b80058294ac08991135c42a82786166cb82aaaff0072759327143b22a42a92, 0x481ed69b1262ccd5acb2806e26cf088599f341448b73ff2949c02f1d446cc49ae216a907e4129026a90252252882210829000c0827d4326444d710aa59a6e56cd550fe1859b2e01fac758b10160abfc01d8293a43ce31c3, 0x5e000278615db536aa8ab2644804e2687581e4000291d039d7e82900160a6600399d27402029334c096c84f26444ea19780c3555713365a02a9702cd5fabd44007f3725f43c8fd598505952f76064052c99b5f2c15a1b1d, 0xa875545588f5b24c889ae2154b343f880598b40dc90260609167b1d6240dd7b90160abbc3d9782faca92c999076ca16999b6860a030b365c160a6600399d2756b143534a6cf097c68c1e5b2ccf5149750002f16e3a8d710b, 0x63a0918903705f295454cf10b35d4b3139f0784a097c6ca0940058293aa90129135c413c30aed007555119324ec9527a84da862a83eaf515623d6cacd0fe201662d037240981af959e0a417ca5050ad140ce610a0001284f, 0x1badb8268005cab28141ba05e0017f2fd1860a00058293aa926600399c0942793222750eaa9780c223d710ab446bb59b2d91549d92a2e05a0b367a87f1006e4be828598b3d9510120496582aef6061eccc84d0fabd57c829, 0x61e661a432e686c74eb3518aac18ba885368879dec1b14226c002fc162b2a9652b0bc568fa87d10a00027d5515603ea18615db5356687f66cb81799d60fa00172afc16360a6613622a04e672fe1740be7c28da594ac2f15a, 0x989e0492e459560a4eaa400688d3b2549eb2c65289b9aead140ce61d00013c2e55beb756e2fc59413096b3c596b9972025b0533001a76446a2a67ca352d2e54784d1ceb3c9717f12074d95305262bc53ca5e2f42b994337, 0x5a8b756e2e60b8550be1413a6ca898af14f22b89810061ec1567b2e2f4cdcf09f17124c0000b15f8b516eadc5ccb942e1540262b4bf87e18abf9b90d73340026628a50333e8da7b3120028e51d55e4e00052ca56a3085800, 0xb053313dccf4fd390cd1d32604b9790e75de738001c3a3670c0051aa32af0e18005f82c56fae65949e172add99cb58be141b053309c2c43132e95dd1b4f733d3f4e433474c9812e5e439d779ae0002c56fafc5941313c2e5, 0x56b6369958fb2f64ac9d94b2b658e700068d60a51ce49ca9f0d70000989e0492e459533801a234ec9527a8e85ac42ec149d5492c412ab435c094001ae38673a8e2b84fd2e4d70005f82c56fae65949e172add99cb58be141, 0x9623a16b10b04b35d4da9913728e5d291521429a31aeb11628e727c9bea154253c3d73b69da9d9776367fd0852963ecbd92b2d64eca8250014ee9e2833d6000019aeb09622c5346b0528e664cea3d47e7027b508b0a5dcec]
private def sub_c_0_1 : List Nat := [0x9752be9dd3c554aae88d1053a820002e4098b28d72049a53453d9ae00013c30aedaaa7f92e22e8ca810004cc9a09ecd70001373c94229e93e3a0002a050b2884d8004f0b29720920989513b223b056124ecce007331524f5, 0x4aa4c742544ec88e79285944a928750b47cc4e9d29d1d00029c3136260029bd3658cc4c002ca1249e0262e44a68813a46d47c002cd2204400013c2e4098249650255269513b2239a737c4dce356870e8e0e85206b944a84, 0x522b0a5dd32528e58002fc162da0aeb966d40000885f6d00017385f0be001524fb968ab1b1800534a6e7d335000a2944caa6360013c2e4098249650255269513b2231d0a12552859c6ad0e1d1c35c3a0002785c8130492ca, 0x8706904423f82af2a36a0331c9c2363f400166901a03001668e49c9001660600c0000b716ead45cab2d9e3971e0ebc390c87ecf18b3bd4000cf16eae572e19dd7bac190e5c00598190320002dc5bacf1fabf63c6e5c004ba, 0x9f6fd270159223390a346d838934ba8f97d676437bf57621a8ac8000143e47c80001449e72000015668889110000287bce0000131652dc5bacf16a2e5124b2d724f572e4807810a7a819c4c0861802edfb0723925ccf1bbe, 0x1f2691e40671800a09a95649a2ee013a805a8adc23290cb3b00000a2ac55800598118230002c95314d272800162b28262fc5c824965adc5bab959e29a9b9470e1ccc4f6170aa4f966a5f0a0b6a72ca625da9195f2fd55cf5, 0x1249e17204c59488d3b25404aa4e71ab4387470d7289410a68745129f2cd4a0a049989edb1cdc2b33965d396588a4694cec7e93ee5a2ab2b20017e04c5c8b2d6a33c5ca2c4492ca5be4b5024cc2f8506701119c91b60e08c, 0x143a85a9d9ca0010429a04aa4e791592b20013c2ca5c8248260255268214d4f966a9513b2239c6ad0e1d1c35ca24acca2548d8e7dac4522a9e94b96a473d54a4c39909ecac800592a6291b960012ea57aaa6c60017e0b1, 0x408ad2664cf3874713da080009e17204c124b2812a934a89d911a085343a18d95947cc4e9cd129d8ad26b9590009e0492e4098b29524e554eab012a935353e59aa544ec88db1ac45234a5cb4f596948d0229498732141cec, 0x6793b68c863a340016eadc678fc9f71d9a320016eae574aea45dced000b917e300594b7c492cb5bab71732d45ca4108c8e92731960a2cc3a6208d217f780314628000144648c8004f02497204c59409549a544ec88e514d7, 0x18a0017e0b1098249722ca9eb3e67d14118b32a61a98528a32908c5000131652e4596b719e0925bab967aa839983168d10f2483d23641b1145d47cd367dcf943388274a314002cb678b51729640c6f129b00001449092000, 0xab959521a6e000aca08548095498c59d938e792b45813ee5caa718a00189aa095b3956053a9d80013c2e4098249653132b2821520255269513b2239bf4e6764e5558a9e5cac4a0831462800594131720c540933267a83, 0x93d37d562a754141271cf55694e0e1d1c576a05404ca986ad69b8c5000ad1524fda700013c2ca5c824826159410a9012a934a89d911cfa9f23151f4e356870e8e4fb558a9e7ecb9576b125d504502a027acca986a529b8c5, 0x104e969b00095332a5829856aaba90d59000a0254cca960a615ad37ab00029c2bda700013c0925c8131650255269513b22394535d022b499933ce19384f656400278594b904904c04aa4d2a276446565042a418aa414d363, 0x288bbc499640c6f01d48bd2880016e33c5bab95720927e476437ba910424e0155a46624c004347c4476ad0000144e89d0000144f89f000594131722cb5b8cf0492dd5ca8127ad1a21e4907a46c836228ba8f9a6cfb9f2867, 0x57135ca2000972565521442880013c092162c017204c594bf165b3c5a8b75728c5972abd4d49e52009549a544ec88db1aaca1b4127ad389c747a8fa3e9d85502e313a72da0aea9dab156541a87998e6502139a6c3b09f13a, 0x2c57e0c504aa4ca24fa9f2504be399972abcaccea548ad29c1c3270ab28750bab0510002fc1625242d395ab00017e0b12a8171cab950000442d05a000b9c2d05a000ae26bcea54eabe56b9900031412a93535278a22a7, 0x9d538d3e23e954c4d42ce5a72e5800278124b90262ca04aa4ca231b9f33e862a544ec88d62291a52e5a91cf5529321cccea9c69f11f4aa62681142cd0a72a0dcb00004aa4d5a27e3872aa61a7c4f7475cc80094535d3f159, 0x372ca982b0a4f25e85733761ecb8eb1e870ae64000b15f8c01652df5a8b756e2e65ca5242d28a5133466913622ab30e981315a5fc3f0b85fcdb4678b80009e17204c124b2812a9318a510acaa44a89d911b1b6c6e595c2a7, 0x5eec0c7187b3320ed113dfa3d47cd74ea000b296e3005bab993c2df25ab40bf17865466da192e1b0865efbdf000b99652785cab757887c732bc873aef99000058afc594b7d72add4f0b718004c5cc5242d13622ab3c97090, 0x336d0e8a3df394872480a14e0f8230b06394001652e42f1245efd587be002cc0a6ab0001802ca5beb996e2dd5a8b957e278514a2668cd24fb38d1f3135074e69d09b58f43a858b89905e16817e6546e4809024b24b982aef, 0x17140e641ca47ca8e8a0c50002c56a300594b956e2dd4f0b7d732fc5a06e480b055de5f8bc32a25c1ec812f74b2c0ccc83b3866ba8e9363d6729512a19e72cca2d36394001652dc600b75732785be4b57233c5a05f8bc32a, 0x6e0400000a020040004cf9a09f93e51f394001652e4124130e1ca240935e7ad2aa4eaba8e1595612f4a20004f0b902609259409549a544ec88c629442b2a91cb2906c6a2944a7d9a5346752b4a7070d562aa35d43a85938, 0x60239d6792e1205fd953053a69e49897a66e2b842b0f65c510002fc1624d88a95a0bc2d86eb6e4380013c0b1596bf1652df5a8b756e3005ccb94152fd5ea5e16817e598c040832a372c0d82a5925cbe43db1d04866589085, 0xa56178ad3965f2c741231206e7a0fab8c7be00058afc2b4178a485a19e375ba39600143286d0b5569f400278124b916a2e55bab71652df098bf1730255269513b22394535d022b499870ca252ca56aba8e1ca0208717f2f7, 0xb45e16817e598ca8dc901204964973055debdd8187b332f7e7ad2aa4e178ad3965f2c741231206e7a0fab8c7be0013c2df594bf058ad45bab71802e65ca5f8bc32a4b2b316810160abbc9707b3326e4813035ee5242d52c, 0x2625e99b8ae61ecb8f41f5718f7c000b15cab756e2ca5be1317e2e60265242d52aa4e178ad3965fc39d6792e1205fd953053a69e49897a66e2b987b2e3d07d5c64610009e16faca5c8248262fc162b516eadc600b9972949, 0x594b7c262fc5cd4ae964cc96a0410e2fe5eec0473acf25c240bfb2a60a74d3c9312f4cdc5708561ecba308005c824858ae55bab71652df098bf17305a292f7c09c619eb4b29585e2b4e597f0e759e4b84817f654c14e9a79, 0x5e34318a9052323a60a3c0349434002e4098b297e204a6d2aca2d0c000a2944cd29220016a2e55bab71652df098bf17352ba580410e2fe5eec0473acf25c240bfb2a60a74d3c9312f4cdc5708561ecb8080005a8b956eadc, 0x2c57e2ca098b916eae5678810ad01318e37474d367524f831893ab20016504c5c824965ad45ca810821191d31960a082348f0074800098bf16eadc5ccb7d650b15c8b5172acb408bf97b8fd60239c630b959e5fcdc9d3, 0x47ca8189d3957e3a4000925941316fa78600b997e2e418a9d92a223288a913ebdf8c28126152ba59439562a704aa4c084a1216a467cb63a0924665298a1b565682cc6026e4d39a1a18c0c821191d2260600bb822f81018e9, 0xb0f2e67551c1d20013c2ca5c8248260254a89d9118c5288a913ebdfa1cab074cf5a0b49e5650400aa46c3cd6386ab8628001249e17204c594314a22a44469d92a27d7bf43812a93a594ae30a041d32a085cd655c70d5a4e3, 0x54f47a652ba56b4dd518009c3355519440009e0492e4098b28628255269513b223288a913ebdfa1ca9d564a09aa3a69652b8c28126127f216ab8e1d1e5683a40051fa3aad085800594b904904c9eb4165650400ab1559ab2, 0x4f0b90260925943a4628255269513b2239af38d5223e62651151ca06c6ab1622b19cb2b68f3df35ca8c0053aa72a11ef8001249e17204c59488d3b25404aa4e71a3e62735d5227d1d2a0248ccf9d88129ccd253b3953fcb0, 0x176ec43509c1110e126800098b9058acb5cab5165092944812663979c04467215626b072368f934823126a3f804f211508680e4d40029d5454ca86800626f7d4ed0c0008f942d129f80027dcfc5573a8002a45593ee61000, 0x5f82c5722dc5bab956a092678b2ca4d0ca1b4f16153226a3b08e93e274936ad86a196321fc3c838c1bcf916f327381debec2eb434002d45cacf165add762f1837d59ab600047aff2d43c1fc559000b7572b3c5c824833886, 0x11c0e969038000d91988383f6cbc1c000678b756a2e55961bcb7bb17943c2ae8005cab5165adc5ba2499e2e40d4270440c8674f20c9973350fb20a9dd21483e1c3f88da8cce32708d95700059a41e83c00512a26a1289800, 0x49a0e8a684a00013eaad430c2bb6a6acd100b5c8b8ad3f46707f0ab5fe0496617f2645f57704b01e1fd9b2e03989e4e89136383f58b31d632d3c1c30f68e1f97f0914ba8c14549407400173d99b30c8995b2f094ba975838, 0x4469d92a1ae1d209549abd5772e9622b1566aca94cc2944822852049989ee5dab59d53f286d109b544c253f428c4d69953b542128002e4162b2d6ead45ca249652fc9444207611d27c4e8a0cf35454c8aed5cabb565e3086, 0x27c4e8fd935000b9172ad45bab2eae55dab2f1926920215054fd800098b29658925cab51724f59c04467215628d072369a4118f204c24d26a0026627b97f301622aea4c238000924f02c57e2e4098b2862ca0546ad0e1954, 0x3dad0065000162bf1722dd5a8b9565aa29ba5744c11d75e7ec210ca758f1878042000b7d3c3005ccbf0648ca5a0b31809b9606c497cb1d194000088420840017e0b12a8171b51fb000b284904c596b927a9357e84207611d, 0xaba32a0c86a1111621c26b3e82b8650000220b8fa0005c8b2c900f0215054f70005c82496eb3c596b28262dc5cd3d65124dab61a84e088196fe0ec9c60de5bdde975354329c6be88b07d11525b6810de139663da0016e1ee, 0x9989ee679ae7be575b44f50b8550f69201e0428f71bf21080cfdbf6194530351e578c2edde1477d6638650000989e1652df5ccb756e2084ba96ce642f8b074cb714c60a530002e65b909e249d52cccfd04000596cf04916f, 0x5a8b94264a24093313dccf35c4d5efaa29bb4467ad0a626574aa04219443c920f42751b20d88a4666a9e506a1382220cb3a214ebe038c9454bd6491af4b70bc2100059413058afc5c8b716eb3c5a8b94492cb26ac4e51204, 0x95386501ae26ac4e893dfa263a14faa29a742a6ea8d57eb0e834ba593480211851d859cd31a23487ec298c90b03287816a316f982100001ce74650005ce1602c00001ce786480002214c29800162bf19e092596b916eaca, 0x124b90262ca18a12a70ca0546ad0e18e904aa4d2a276447289024cc4f733caccfc0853ee5aa9f5454f1614ba592aa69a0420001313c2e4594b999e2cb12495111a761d2a8d5a1c304aa4e5120411d3d66627b99e5667e0c5, 0x54f2e6652c456b4129bcf598623800092594b90262784469d92a2a356870cd70425123a462825526ab2614ad93caf546ce19e4a18470005c813165204312128000e918b280254e1084a91b1aac288b0a8753c54410800278, 0x1d84f89d0932c818dd4bc0176128002785c8130492ca18a09549a544ec88d51ab408412a512a411c8f8a20c957a108005129f6a80648004f0b297209209888d3b254546ad0e19ae084a24748c554823a6ad38576a05404fb, 0x171320bc2d02fcc05951b9202bdd81a5925c66d82aef6861ec718c43320ed062227b424c002bd57947c47000594b904904c162bf165b3c5bab5172cfea384e15e4e19aa511512aca792b681aa150d245454f59673449b536, 0x288a896153c0940013c0925c8131652a408442c748c504aa4d2a2764461295a4e347c51189a7f126811454cc9a13b141d39094001802d45f8b296fae65b8b956e92d4f0510473134fb34a554d150745e9d4ec540b1e874d3, 0x5e2310002ca1249e0262e44a68813a46b17000297cc6514a2267a87a794e5630930016690c04a0014709c2b897210800025084094002931d2108254d75694709c1595712e42100008442c748c554812a50363558ac6874e1, 0x19e3246280022a2d89b36d1920016fb005b8b756a2e55f8b297312d4f031012ac9a7ca96a02c6990bc8bc2d02fcc0582aef372ca97bb030f638c72a59336665a183b442895f08c5000b99802df594b3c481b922eb44e9b99, 0x8d242885800098b293c2e45bab94492cb9ae12925a6e1711aeac4e44c8e5dd78f021421a0c40a1d03a40000a1e63a00029a66b3e66e29454d5007180018ab02568ca000c0172afc162a7a88d10292168620c559804c73afe, 0x222725ea3f60ce38c00278594b90262fc162b2c4917c28335d3724b0943a4c988c47e42c7993529901c2b88630adf07480002215c2b800162bf0a097c720530002e424042a34935000028c98f38343cc002e417139132397, 0x1c60014a2989b535552aaba223cc005009a6aa6503355303a400278594248262e4162bf16e2dd67935e510250081082524b4dc9ea664c499eb255c11526c24e6353e5022e0f58ca9bf45d41a879e338471b35965400a08e9, 0x4f0131722534409d2341af000b28d7042084000278615da44d7155526412925a6e8ce6b80002500801945cb1532b266253f51528155aa9a2242c0002594535c719595154713d4c6592aee9ed3f1d23ce6ecfa9d2aa54d4a0, 0x77682000278098b91652cb124b517280400ca2d1d2616962ecf68f02147ba331a2110f28fd800098b916533c5962496a2e50080185d8675168e930a4d1e84e9f39e37cc62c443ca3da000088600c0001738600c000165092, 0x794351c13830ae15c002e51aa3517e8d400013172278594248020065168e93088844467485223000b916e2dd6781a84e3f8870765110005ce148290005ce16c2d800678249658f02d462cd43347763c0002cb008018d11b2, 0x4e06bd458a61a8f28350888146749d10a4441a800278098b91652d45ca24965b3c5cc4b4020065168e930b4b7941a8444382ce765ddc3c33e91d2442a6b296835000015660938a6764298002d45ca0100328b72416c29223, 0x5bab51728925964b5730046969851d1af00ca2e345589c89c1321fb4103c02b90f27453e0cc0a14c1a8851c21a8fdde50887f8cd114c2f6525b82b800098b916ead45ca9e165092008d2d1d2618d1562722643f63c104006, 0x14c0013c0925c8b2d9e2ca25a130020065172c51d26169615cc988c47e1a89026482e3b0b3b347f878d1922b686ca6a21e94f31682b8000989e165092678b2d72261696674851c2668ce9dd86a000b2826278162b919e2dc, 0x7f8e91d94071027a40004c5c8b284933c00801945a3a4c219d26be627449c00278098b916a2e55962709000400ca2d30b4b7722ed26bca1e83540033c596b289684c1d859d9a3fc4648ada1b29a887a53cc5a1a8002cd21b, 0x162b757280400ca2d1d2616964804e0d48747b4b39d9773564c593a29eff1d23b08142046a0005941313c2e4124cf165add1384800234b4c28e8d78065172c44623f1a8354b51273d3566ae8d40002c56eae50080189d14f, 0x22a4d82151fa046be8c1eb50632a8b4df9e0adaa04c52bc18152a7da114402b91141e724530d44e0990ce98b82b064d10420001317227859424965b3c0088e930b4b1a8674c5a3f82b0e8b38d40009e0262ca5c8cf165892, 0x13c30aedaaa8e9a5a618c42980002500801871a8b9621082ba8a98ca6564ca0a7e3a53f2a9a04108000259892794b0570001317e0b1678b913c2ca124b2e6602500801871a8b9628e930b4b21624e6353e51531267a96, 0x4f0131722ca124094020065172c46a4cc474985a5cc6532b265053da7eae95cab555338674511528a8650d2e3d66bc718001249e1652e40988b92e1fe14c350000924f0b297204c04a010030e35172c42122e4b87f853042, 0x9c3a43e12f59e4b8481b9654c15852792f42b99bb0f65c7e0858e9000044819363ace1c858004f0c016a2ca5beb996e2e55ba4b4272ab2f0b40bf3016886e480af74b24b8cdb055ded0c3d8d81a07f0ccbdb07684c74800, 0x3724059530359ebbd2c99b1b034237b43426865ed8d8000b7d652d425aaacf484b5e31bce9a5922e2b4fd1d1338d0ca515548693205955000b296fae609cd109792e3d2001652df5cab753c2dc600131730b15f8180af202, 0x6de6e4d61b03a6ca8663c95e29e498a5e1402258ac828cec750cb520ae002cc089112002cc0a014000058afc026180af0ba1c8dbcaa800124b90262df4f0b71802fc5cab75652e625aaad4523a6962992f1555a05f966301, 0x162b756e2e65beb5172aca5f81317209225a094020066969851d28b962352660e35153126785752cb254027b26c24e9f1c335e6b8f5cffa3c3166fab6a81314af06054b444749151b08c8bd8132aabf97b8e71723f56797f, 0xa2aa0e798d81c639d7f02f1743a4002e55bab71652df5cc13058afc2f8505678902fec14e9b2a2f49e4988ae66ec3d971e16ca38c004e89f2a686c0005ccb296fb005cab512c92e25e39ce9b195fc2b4fd32f12231400278, 0x334e60cd00008415e514d7502a2812cda9f2a6946cd59732b555ac952b4469f54054a7b40053da7ead4d80004f0b284904c5c82c57e2e508415e514d7502a2812ccc3133126784a4969b964ab84f64549b0931707ac654df, 0x36c0006b85a19e8650d80009f5545580fa8618576d4d59a1fd9b2e00b8551b9a19000a2143cf341000058afc2825f1ca9fc0001082bcd79443a53d1c35027b4cd3359c2a2143cf33f600058afc594c002e1542825f09807c, 0x5046d8002d4162b756e2df594bf096ae54f0b982bcdd0260969f2b5a7f5015351029286d7f2f71ce3f56797f37274d952f1262c558eb525e0894db1b600138d5c1b73733ea79a959bf34d53aa69bb4414ed3b58c884db426, 0x3d0e2c748000224588b00008415e5128a04b35c74a7a3866c164d3e56b500db1fb5027b4cd19a0013ea54a953f60017e0b104a1082bcd79443a53d1c3360b269f2b5a80a054527b3f727a53aa6a23440a485a3f8820db514, 0x9326d8003115d8bc4e999a000b5058ae55bab716fae65941317e0420af289450139ae09474a7a3865502e1b05934f95ad4033527953511a205242d21b5fcbdc738fd59e240bf9b960a74d9517a5e29e498b1566e459971f1, 0x36d4f69f9b01c8578301c34f531263159460aed5ccc526e7f269cdf1e6a15424f3a7617c7115d6ee66800011a774f02f85f000b286c2949f47b59a9427fc7f00023c4773e8f68005942497204c4f209564a774ad3191725c, 0x162564fc0602bd28a69cdf1e6a15424f3a7617cfb95d71e6d8002785bab718004c5beb957312d124b51652fc162314098579af2881291715a7e83e1cc2fe5f43f19c09cc653c99a5fc3f825b436383f58b31d69e0e187b47, 0x1249e021057944094098c51d2668e9b2a5e24bd3c93159e240573055dec3cbd34865cca19bb1d01abc0db1b059295912cc645c7fa3c0e900135e510253869ea632c95774f69fcc4573314db0d85293759aaa99406d8002fc, 0xa7b4fcd815e0c070cdb27a65f31a6230f576ae4acb5998a0917c8e43f934e6f8f350aa1279d3b0be389bb95d0be0006c2949bacd554ca03f80017204c4f009564a7744b3192e1fe916668002df098bf16e2dd5cccf172aca, 0x602c0d7b99ba23440a4a1b5f2c74123126b20dd209f13d0fa0cd000361310e1a7a1e60016a2e55949e16fb005ccb716e92d5f82c474acc5a04058297b25cbbc3d9b9602bdd2cb032fc5e0cc83b65066c210579af2881299a, 0x598b4080b052f64b97787b372c057ba596065f8bc19907689594277336d0d3d2043869295ad401ca669534ad5888786f3e03340013c2df5f82c56512d5a8b756e3005ccb94aa17e2f05ed2cacc5a04058292e5de1eccc9b9, 0x3320ec2fa8a5023cd64ab844b4f8cd4cc31224e6784a4969b85c27b3d632a6fd151b0a0e79a94a803954acdc54d2b56221e1bcf802100025abf16a2e54f0b7d802e65b8b757204c5940942105794535c2fa8a1e6b269f0e9, 0x570ab68e05f0013325881051533c650009981081280400c15e514d751462667aad02017c003005a8bf16fae65b8b956e92d4f0b284904c5c80942105794535c749785a05f9663012f66e48099b5eec0d2c92e60abbda187b, 0x5163525885700017c1280400cae02baad4f52c42b8005942497204c4f01081280400c70e8e0579448b92e1fe1d34b295aae0ae0013c2ca098b910e8ca1d2000278615da93938c641940016484204a010034c60be32945cd7, 0x71c1f0000b14f0c016a2fc594b7d732dc5cab749685e2b4180af1785a05f9663012f66e48099b5eec0d2c92e60abbc3d9990becbd87b59048be4720dd6ec17c000b15f8178ad0602bc7e0fab8e0be0001280400c17c2bcd7, 0x5942497204c4f08b92e1fe8c83cc002fc162b296fad45ca180af52ca565682f05f0261f1789d315a1f97f0e41badd83e000162b28262fc5bab71730c50bc5683015e09cd103e12f4f24c56789015cc158797a65ccdcfc1f5, 0x5713ecdb000098b9165025008018213264faaf989857592a9e9f50e9caa969819a0009f421025a7b4fe96aa55414382b800124b297204c4f00940200608415e9ed3f0f8a2d2727143b28a6b8f355b310e195936147021000, 0x5c84910200099f244fe0005934fd5cb253341f0212aa00931262a89968d8e50307520a627d1b6000b297204c08409402006516c993e99a9c6ab4e19b6a7b4fcd82a59fc6680004c5c8b281280400ca2ccd4e355a109932a7, 0x1580013c2df5a0928000af00801912ced0c80a914a2e12e6f2091654900001522e602c7523b1212e25c002e55a8bdd238005f28ad8222e000c016622b000b956a2f54520013c02a0540010210f443065128005963d110800, 0x499515f4ccc36c95a6325a3f81901522e12e6f240a48000b956eba94b40019e06f4ac000492334980017c0af00801993cbc60ec8190b23aaf330db4c63f8921ab33baac1901524a456c0456304490001802e55bab716a0ac, 0x5f85793b8005cc5993b0005caba538000008c1d9032164601993cbc4909aea2b3da90466aa41249000172119232002661b64b9318fe26b000bf0589364b80005780400cc9e5e307640c8591a48210d89b093a6cf198f7356, 0x2c482ab9000b7d3c0165620005780400c89592a77667319db412526ca0e92962f71c94f8cd3f0a8d5525619a0016eadc7f4aa8002e55baecd5180009c7a41329966ea7c002fc262a64002ca460a580004c4baa4c000b1, 0x5d42b92b30f554bacbb176000b9975aeb000d218a99b5d600096b435d4001821d0532d41748005f13315ca5c57731c722bc48eb0961ad2608c556c0005f8409690005f82c47eac3000c016c2c2000b957f2bc0000a9172bb, 0x15ec10de2f15d22b987b4868e749790004f0801788004425bd6c3e95d60016589231cb60002cb6785bcb78005f02bd99ccc4b933e681d73384dc8c2e1608c96638604ee9d9381fc4d60100322519a6f158ad837aba551b7b, 0x3134728eab66620013c2ca1241317204a4969ba34b2b0002bd7c320646c8524333998010033274b934267a703ae9d8ce137230b84bb356aa8bad7930376ec9850c6a2ec001720a11420004908a64c0019cb3b406ed581800, 0x64292199a8a98c6da6600400cc9e684c74e075d3b0cd6ad55175b0376ec9850c6a6e60017e0b16d4da80032467e5796453f6d4002a0d422bccfc002e85ecbd80053fa80cc59a000640c8d90b33008c1d644c6126a7271b2b, 0x32ccbd879cf048aed2c53fa84b216c8000c0391b7a580004b5ac9cf000b98cd996000df19e08f11e002a488f68152976996644960559cf5b3534e9acd2c45e977acf0f623c002cb678df1be00097151dbe00015ebe190323, 0x646c8524333998c95822f65c6b4d6cccf988454eb08f53e9298097b48e2b0e919665ec3ce7824576cc6a02774b0b64002f815ebd971ad36085d99032364292199ccc64aa2a631b66d4dcc8a9d611ea7d253012f691c561d2, 0xc8d00bb0004ee961a0000562cc59880005a0fe31b31000b7c2603f07e0016faca05a0b4000af640c8d90a486673301522e4566f16cad9000be057b20646c8524333998af123ac2586b49822d962a6f1910005f02bcbb320, 0x5bab71730b15f874d820602bc314979e959e2413c93160a2b8bd30f66ecb8fc10b2bc00002307640c859180664eccea2a48aa8d9d12d1a5b2001903216464108cb42698920000af640c8591b25490cce66176668c896cb31, 0x59e5798e91604cc8a684cf3f8bc1b9b7c651318ff9f87046d8e7cbc662a59c3c63234458000b1234468002e6330e08002f8620b85822f65c6b4c47a9f6505ece937c0004b5a9373000b95782f0000b98bd322000b7d6504c, 0x206db0324357087a8f14d42060000884faaa2ac0790302d32e5e2985252e88180064a01003340662c609d3834b4959c68005bab71f938300151aab35b6300017c0af64a1813bccc57891d612c3602b498212f630c55861e9, 0x5ae7313ca4251245c569fa5aa3f855aff0245f58884b66cb800787f226bb18e0fd62c09d6617f632d3c1c19768ed0d1787e5fc246a9b694d1259560fc8c64dd7ed50aa354909582009296662a45373de69cf418658ca0a7c, 0x5db535668805ae45c569fa5aa3f855aff0245f4991cc4f2c4425b365c003c3f9135d8c707eb165981f97ed50aa3549a1afe0c82da1aca63d41b4b50c741cf65dc9e23103bdf10ef0000380893209f50c30aeda9ab36aa880, 0x5fc2ad7f8122fec6489aec22e7e96a8fe2fac4425b365c003c3fb1c1fac5813b4f0702464b4635fb60a528ef99a620a096354830c7780009e18576d4daaa2ac07ba56d8059520009f53dd4d18800003ac14cc09f556a1861, 0x74aff13e27e1e25268fd1e8569ec1700009e18576d4daaa2ac07d435483b1bc3c002ca900007e0c2bb57fc353d41b4b53d9772788c2d5a72400043098924e380000e0224c827d430c2bb6a6acdaaa2016b9cc4f22b56607e, 0x100b5c569fa5aa45c9b8fe156bfc0917d2647313cb11096cd97000f0fe44d7631c1fac5813acc2fec65a783832ed1da1a2f1de1f97f09192d18ea9b695fb542a8d5218e839c9166377330322a42c60ba7cc928f6a688ecd3, 0x4f2bb08b9fa5aa3f8400ab5fe048beb11096cd97000f0fec707eb1604ed3ea9bc08529fa75d1e4f6e540004f0c2bb6a6afd5fd5545580fa86b343fb365c0e953f4eba3c5506bbae41c0000701151213eaad430c2bb6a6acd, 0x5981f9071081d8475c93953773307600001c13c30aeda9b556a1acd100b5c56acc0fcbf455b365c1542a89173f4b547f1323989e57f8122fa44d8884b5d8c72a93952cae540000e02244c27d430c2bb6a6acd15a4caaa9cc, 0xaa40ba7d29a3c534d3e0ec1666edc91087dc9fa75d1e75c55017000376192661bb00003808c6322613eaad430c2bb6a6acd100b5c569323989e5761173f4b547f0ab5fe048beb11096cd97000f0fec707eb1604ed3ea9b69, 0x1249ff11d1660000701109e18576913aab50ea6acd100b5c569323989e5761173f4b547f0ab5fe048beb11096cd97000f0fec707eb1604ed3ea9b695985fd8c83832ed1da1a2f5124dc77b8e0fcbf848c968c6bf6a8551, 0x156bfc0917d62212d9b2e001e1fd8e0fd62c09da7d536d2e3a31acc2fec641c19768e1f97ed50aa3549a1afe3770d43696a1d8ee4df908ab4fb91d8163fc005c24cc0822da26027000b9c2084100018576aff2ce616ad0ec, 0xfe44d7631c1fac598eacc2fec65a783861ed1da1a2f5121f97f09192c3bc170279f4741b4b8e86a3b03696a7726fc8455a47734d3e20e2ce000070119f413c30aed227556a1d4d59a2016b8ad2647313caec22e7e96a8fe, 0x6d2b303f2fe2fec641c0915124dd87b476868bc7782e166e3a4b46304e59cb32a4002004004fa0c2bb4c2a3b8500042080100013eaad430c2bb6a6acd100b5c569fa33845c9b8fe156bfc0917d2647313cb11096cd97000f, 0xfcbf8bfb190702445998571d25a31afdaa1546a92a47350a0dd81623b0d5f706d2d46fddc82700044c27d55a8618576d4d59a2016b8ad2647313caec22e7e8ce0fe156bfc0917d62212d9b2e001e1fd8e0fd62cc75a79d0, 0x4849a231c9655840c77b8e05c2ccc28013e809cb34350da5a9dc9bf210e11f70160020007784f0c2bb489d55a87535668805ae2b4991cc4f2bb08b9fa3383f855aff0245f58884b66cb800787f6383f58b31d69e741b4acc, 0x2c000088190320018039f02c0016500100200027d55a8618576d4d59a2016b91715a7e8ce0fe156bfc0917d2647313cb11096cd97000f0fe44d7631c1fac598eacc2fec65a783861ed1da1a2f26ea243f2fe122741b48fc, 0x5260040b3045ecbc5a21e9622b8ce9308602c243d83b02c0017c323642c800200664f2f198b254ee5da3180152cc117b1185c6b4c47a9f65e5e5253012f6c3e4319639eaa4e84a16251414c3566ae895b02a302c2ec0cbce, 0x12a1b40b0005ccb716eae52fe1b4000af0f4df0134cc04e2d8f4cd099ec100082e00133115af65c65ed8430148e2da684cf16e09c002f815e1e9be02664a390bb00460ec8190b2300cc9dc6a489989ad2e4bc9a133cfe4c6]
private def sub_c_0_2 : List Nat := [0x5d342678b71de0017e0b12162cc002e55ccc016e2dd5a80dc1b800594b956e84c1222440004faab50d6688059c1fd7f812226d0da930a2fa66ce9b2a262244002e55fa0b8000af5b33303d0166f809c170b604c31667b2a, 0x2ce05800167aa859c00323008019ab2eb640c84b3b0376f1a850967000ce59dbb5210d75f324c00c42cb33b882829cb38005c829c53800b3029c53800b3481cb30005966a8858001623a8750009a133cff9030000a8bdb08, 0x64f51a8c91640889626b562ce0019e1d922c0017c0af5b3330bb320642c8c0200664ec953b86022c0581502e4528b92522b6025ed8e824612c10e93086242458b07b06eca0fc0b399e7f07790398c6da5e331526e1c750cd, 0x706d592b3e34b466c4b8c504e6a80017b02620c4a1cf6b40988035859ee08cd8005a8b953c1002000016cccc02d31d2e3342ecc819080400cc9cb3b61274d9dc1b5622d124b38005b33300b4c74b8cd0bb00460ec8190806, 0x61a4c4004a2962a2c4b0005f02bc023072ecb666601698f4fea03344b8b2263167354c604b8b604eaf06280c12cca80b00067803006000b30030060002ceb666601698e9719a176640c859180400cc9c843626c24e9b39ee, 0x6e48131e20400170b04532c31951962620017c3105c2bd971ad339ec3c572991542c19407b256001842e8654460580005c84b42605015400008b432562a9675536b265db2259a8814098ad75981f97f0b00a0000b1131, 0x9987f05d1154b80bcd50005f02bd964cc64a25c5b0275783140615e6554fea0176591318cb800098978bb0006593312e11a99ea4d882e16084ac988ae204c3cb135859ee08b3800600b9972a78098bb8b10005f8b9881102, 0x35c984002786968380004c5c8985038005942491d1fe000be0629766541f94503f65935cdfaad3134728eab637e0015e4cc08404292a1ca106fc2d0cf3b2db4df800162bf0a49d90014466eaa635527a56cf951a6fc002bc, 0x7ec94df95e6801f95e1bf000be06280400c258cbb2c9980fc2153fa80b22630932ecca83f2bc37e7f903a0e5166be92d35438a0e8426ba2c9ee8105a19e765b69bf000984c4d1ca3aad9358004f0b9026092594d2d30a3a, 0x3dcb64000926beb540054259c9612c0005f82c59face000c117b1182620999531132c4c4002f85ec46098b0420458967b22704ca0988000080184b1676588ad70a6b62133d49aa400004cdfa6b000be00200612c65d964cc, 0x28ccfcf73447a8cd110288190f84a30005c8261a200028d55186a2b608d75c23e2032c79043d4668880643e167e0013c22044000172ad478ccd00009210cc780035c614f8986800124b2cc2b0a0007f903a0e7c4d6dae2d5, 0x658109929bf4948ad8097b612659822f648e749842ea5c6d003d2580f74fd6403b65e39663093448c3d189cf3a0c496c94628c000a333f696d6d8f3e228c00172add758d2c00357110f8d9f8001242204400061a8ad82554, 0x28c000e9328526c11961bf5b2c366ba8146496da93582155519a357110cae20189a3852dafc8d6b00013c21a6be0019fb4b6b0001722ca0f2d480035b63cf892d80009896d190005948c8df8005f02bc0200602c258cb83f, 0x1fe3fc000af0080180b09607ecb19294699f31d49a770c0df1c39f828c0017c0af0080180b09607ecb02132532e5181502e45c5e52522b6025ed69b1d048c25821d2610c498b07b06eca149cc46b1318b02c8a84180fc387, 0x6b0d7c9ab8226a001c134b6d6d6db4b82000d5db20886d2ced9cb5d76ae08002dd5b8fd5b48005c8271b20002155509abb61104d400278094d7c0009259492dac0002f6398ff20e8e0a6060bcf18200172ad4634c6800300, 0xbe0579460080180b0966593301fb259a133cfe4c74e075d3b29398c9dc3036f650c41be1d252cb84bdb2a608bc809a991fec698ab1d1825649a9c3465470d80c10008ca8dab5a394753e232000add5d51c4640026ba32, 0x832689c6800596688d1000124b2cc598b000131722714e20016509249c9380027843a8740001103a0740000e736adc002e63566ac00510a224d5190005f01397b2e35a623d4fa4a6025eccb2473a433d97a2e61e090e7935, 0x7340918938806e785cd800678431cd0004f0b7c0f01e000bf0589417300019e1c238400021525a10871ca8006c80582101d26ae3a84525438e480000400c8752727102d1a8c588871af41c70001422ede690841c80da9334, 0x7520017c1d261031515a4a73ab8c3db28603331a6cd099ea4e15c504ece94002e635a6b4002ac557445cf800a1f4459039e000b9880b9d000be05797c730315251965d4c0523a2b608c215632003c9f6871d96e233d7cb1d, 0x7120002e1542f8e60098c5260b683f2bc05035db9130000b94140280002c57e1542a80017c0af2f8e61840c5456929ceae30f6c10cb3013a5289a934b6d2220f0c4661e73ce80245f2e96c132d658cc19cb5d86acf5aa3b5, 0x13942c4f0002f8e62c10051a825a58cb7b0ed34e1cd12614728ed024f8ac256ade0005f1cc1540b84c0bca4a6168ad8097b73a659822473a4c216f2e30f6665c4b2f61e73c122f91ae30db9130000170aa17c7307c4f0b89, 0x18a8ad2539d5c61ed821962f27484f35039e06d87b8865e7844f0005ce06c0d8005f02bcbe3983a4c2062a2b494e757187b650c0523b043a00917c87a5bd331a6cb774a27821b7113c001738430860017209e13c0004f09d, 0x1a92da5bb656e40017c0af3c25f1cc1d218a92984b0148e8ad8230873ab8c3d83b6505e66636599e7f25bcb0526bc546506a10b150fa72914dc80004c4e49c80027843e87c002fc162d95b28005f02bc851c27525f1cc308, 0x552844673d619c0017c0af384429cd97c73074862a4a612c0523a2b608c21ceae30f60ed941962f2e79cf9ad752279b932f61e73c122f95bd331a6ccf3f92de582935e2a328350858a87d3948a13c0005797c730785b9582, 0x996a3149d08422278002f815e74862a4a612c0523a2b608c21ceae30f60ee681965d533cff9fc423419461da98111527211000be0579d218a92984b0148e8ad8230873ab8c3d83b6505e562a1f4e52290880060291d15b04, 0x3fc008000b1290278004cc02c0100300272aa2dc74f99f4278010005f02bc62a2b608c04122f913c91dcc10a2f87418901d6e233ce138815c915cd8423a492984b0873ab8c3d83b650659754cc69b342679fc16e7fc674bb, 0xc0584b0c132ecb2661463acdf149cc44d68ad7b2e304c2c19283f084c052397b494658e907b65ec3ce782457696072b096080ed75224770b22631bf680741893576c82219da321a06ae4f2b752ae48010586de279c13fc, 0xb98d0948000be0578161829acbd80400c259964cc28c759be293988c941f84260291ccba4a32c748130b0456bd97187b65ec3ce7824576961644c637e00867554316e09fe1fe00400002006a9ced8850ce000be057804, 0x612c101daea448395a00022906adabb641108c99d8d06d92794abfd3fc7d27d0020000599280400c684d590a422e3912b8d72ab78d5800750e984f2de000b9090211000010033a4176e99e910f356002aa18b7f8e918f1a1, 0x6147f99a2de000b8dbe026160d5db2088464cec6836c93ca55fe9fe3e93e8d58005f02bc0b0c14d65ec0200612ccb2661463acdf149cc464a0fc2130148e65d251963a40985822b5ecb8c3db2f61e73c122bb4b0b22631bf, 0x84c94a30c13ac65dbe0265273105826b4948ad8097b32cc117b2473a4ba97187b65ec3ce7824576961644c637e008de9ab004000d59a15f2c79fea9593ca9a885113b2169b69ab000e916f3fd52b27953510a227657c800, 0x421b093a6e4e2511392000b956ebb1712001903218ccdc80000400c0584b167004421b0b623dc4e8c588828ce99dc8bb5f2000e110a74c9585d8c1748a2db133428c0016eadc7f0304000af5f00100301612ccb26603f, 0x5a64618200400c258b3b2c9980fc2132504ca4c5832a3d2c4667cc460265d23af90046fe631605915092c06045cdbd8e8240f0c481b9970002bc3c0601661e00000400c0584b167004421b0b623dc4e9ffb2649c931c9002, 0x5480017c07b5f2000b3aa454800135af83f4a90001975ec9ac003005ae65c002e32ce0017c00400c0584b32c99859d5230426265c959d0204b44b10134d6b3c4a4cf644be59400252c008003005a2b44002f802ca917b2e3, 0xb956eba774e0017e15c2b800187c208ee605d28002f6928c598c968e78000b15963c87900015ed58b5a7d73a0010210f44304dcd80015ebe03027702631473076578e1c061d7654ca0131d7000671132a45f2001522f9, 0x149e94526588ebc002f815ec052387a452e74bda4a32c8b8121cf63a189158f23a4bd971b080f6ca169b042f2959930a17d2bae1e10f74a572454af52646cd6ba9a1eeb04f8bb274e91d2800b05275d60006c8c85d3ba9, 0x9a02dd751d2612c103d83b206e79944cc74a00c033af9593025fb3904a42c2f15a3ea295f4a5231e3065e321640a4e26b3b8c69d815b9c76b0b1bc04902f0840b800022124248005ce0ac1580059494929000162bf0ad15a, 0x63a09081b1239e0dcc0b9b73842aaa21171c33466800008019ce3a66aed9175b0376ee70001fc0080199325617605df48f26aee70002cba963c8000af5f0c052387a452e74bda4a32c8b8121cf63a189158f299ebd971b08, 0x37eb8e6307b6d4e71a039d45ccbc1230f39ee78000600f0dbdce800a7f5016439c000be05780400c0584b32d9980b40104264b342679fc98ea5a632770c0dbceb9794948ad808b0612c117b13148eb8d753400f68a51703b, 0x780d9111bc0000009d980400ce6c0b357446ced9cb8276a4211180074cdad932567d2f000010aaa8846093b3000b504903876200096b4f74a0013c2024040017c00400c25996ccc05a10992979456c04bd8b05ec4c5239d2, 0x5a04c580e7578d01ce4c6404a282125818aca88c1fa3394fcafccc0041d854b8772a3302c36d21555108b8e44b575550a9000be2a251072aa9938a4e43b2b5e349b588e540012d912f18002e630460800002008019cdbb3, 0xa7ee718f95f98c24d61a0262cc75d2bb161ed1d2abc030459454b6f0908b29aa2d4e8a224e395000b90262744e80016522d45a00143a2c821271c722c000b927238e000b9c24048000be05780400c0584b39e04c7a596b25, 0x73831402006a20a9a4f4ad52af1842a8b9b53e871bcf0006d16221e84af18002e63686d0002e636e6dc002f815e05866b9e18a04c0200612ccb66602d084c95be026160ca8f4d4425e39c8c3173f412d752bc338d012c2fa, 0x6fd445bdaa60ec3324f0b313c502a73567a8030003a47dad6dea0005f0b3d914c80b14455337e740d5dbf00001ce81d000001cdf9bf0005f02bd928130f4af00615ea7f501611315d4c69822475a4c558eaf044839d679b7, 0x5321e8eb3cf15c91dbf1846f75383b09e1668fc0009247e334002f8026579a007e578330002f815e0100301612ccb66602d64a335cf01372a1e8eb2bc48eb096980c1ceb498215e59ec329fd407382b8dbcc6308a29e7cc8, 0x152dbc2422ca6a9d14449c1260016a2dd600b996e2e515a5f83f1555fc554002e5600c65ca8005f0b84271d16fc001802e55a8cc99900015e0100301612ccb5644c6514e780980c11062e6602d64ab3c5806d36e09970b7c, 0x2c25996ccc05ac95cf0cca7f50049893000be05781673c314060883160100309665b3301684264ab226309319a8fc8012f1ce0997084e664df9caae33f455425a025d4670672fa2be6098fac33025958b35a63aec5a3a55, 0x5c8b2c760cd000d6d8f0931520017255a1260017c0af0080180b09664acb416ccc01862c440939a133cfe4c752d3193b8606de75cbca4a456c0458309608bd898a475c6ba9a007b4528b81d82420673c6718101800002006, 0x8030010a602c62c440ce67a3359a35b63c24caf800098b91650a614c0000600202c0108010aaa8845b3ad91d8d5c44435200000020020182a40b00667ee907613a516e9aaeb267c8400000cd152cd1ab554316f8c76000, 0x3f0e1cde15f1d2f01cdaaa111574bf00059753caf8005f003001016008298afcd02fc3b13b3c019c62c670005f0009abb6411088e1aa762fc0000200c0042980b15f780cf4668a92fccd1abb6486a57c00356aa8d14bf000, 0x4528b98e82462473c1bb0f8f20d4cab6f0c69044f3e33847a239835000b2c31863000bfc3196477018c002e706a0d4005089b4a30eb80015ec0523a2b6085e45824a0180080b04264a010032770c0d0114a2e63a09189037, 0x3340185d9a247e654002e55a8f111f800978654030c03488b0ca8005cab51e2a2c000b2cd21a40002ed0e9a276e654002cb124590b20005fe600b24342c8002c131e688d6da9b556a90d04f00015e8ac98b042f22c180a4a, 0x7aca28fd9d706a1e8cabc076662c4454e06a0017c17b3a45e45822b5ecb8c3db2f0080180b096514008063301d235098b04494cf4a40cd356421b093a2c87baadb3f32a0004f58263cd11adc622c8cb6089952c8000ca825, 0x9980d4000af5f00100301612c33958b2566131d3b8606df33c1a8136801d95e387584bc81a8005f02bd80a472f674925309456c10bc8b05ecb8c3d83b262ba8060020080180b09664a5fa63cbba7f501ce3301a8395120e9, 0x378759be026160ba4570e537a6ac843626c24e8f717e54d27a56a95280655d424c142378eb8350004b64b9d70004b64999500144288a320b4db4bf0000080180b0966613315883564a330bf0ce0000100301612c33998035, 0x678b757209813000033886130fd6311081300000100400c3a40b10aaa88463188871af40672033447b9e6b4435600172ad4794338000af5f00100301612ccc06739c98c808272f65c6b4c98aea5155029fccc5620d406002, 0x6ae2604436400c8109d4955aa930fd8000184001a9ab008008530061d2058a33563166844c33927556ca30000184001a9ab02c0100314671af41d310f28c0000610006a6ac0200214c058031c228c2609d3a428c0016e092, 0x7d2ee4e11fb000b7565d5928c0000200664c93926392200000020067fec992724c7f8e481a800004058020060184001a8e9356519ab8883f6305ffa5622c93119392018001b4be63fc8c8000040180088003514c6ac0b146, 0x548a51722b6026041213139e60400092118230002cb3646c8002783fa7f4002e44c89040033c3c678c00100008d880b0064ac2edf4b566aecd11f8005946b8d70005948a915000200011b0b622100580324d7248892b146, 0x126bce1a2a6c53300104264ad58e13573c7055b047a778904fe9b28750460b88c22260441b9e57891d612c35a4c1098b1539e7150bc399109b4e2800998c95320b666531d3bb9e000b7572bb4664002660e416d31d32000, 0x65b330213253f69c50ea8b9ae8a8d71c30126bd1f9c57d2458f9438884904f843a3fb05c88a174ee4fe63d359e2a0ce28001624fc9f8005bab71fda17000249659933fa0019e1f23e40017c0af008421b080602c259969ae, 0x82eab5ab11138685cf843d7d055091d1c780c4095ae12627c00004c4def00000b124648c002e4ab0ed00033c0e41c8001fd1189b5cf0005a8b95e426d00133192a7727f31e9acf15067ec000af200011b0b622100180b096, 0x4527ec000af0080180b0963fd35d1531e6c2d888432d998008213253f67c1cf3c435085d6f36419109d991810ec7c0002cb3506a00033c5965cde2000597381cf00015e0118f1fe73c05a6b84264a019368c80e4ed2adade, 0x210d89b09c563c7fa6ba2a20002556b5f35156e0b3576c85b61d900000cf16596d2da0017204c4dc6a00000438a7f98f1006c2d888400602c25996ccc0047c15f2204e956e0bb576c86a1f4c2722c7ee249000002bc32165, 0x696d105da4d4e29390eaad8d4ef0e1809482688d91543c74728ebc8246f018812b5c24c4d90005ccf21e40008b30c0b73c80000100336922cfa460a4e3e00000b00400cc78ff24c696d5df4b6922c7140000400c0584b32d, 0x3e101c869c32a6439552bb3cc20c325088f6e19c20520a40005890e21c000589532a60000559a21a434002ca4f0248f81f000166905a3a8f47c0000925949e0ce99d000be0e280400c0584b32d9ae8aa039f06ac709abb60, 0x998400e29b240e83945a4d44557460946384d80ce852454204f83ab7b03a0e195421c8a28eb412dc48d0580906a000f1a418b282c002e62dc5b8002cb1d03a0002e55a8f24f800015e0100328b1828384b32d9980b421325, 0x6d41e29fd425901e00000400ca2cff221274059ab0ce176148a7100386400000af00801945a0e40e7f80b0961a81099288129c54e840093cc558f19af42e400000b129e204003ab80e204290005f00300200602c2581ab2d, 0x1b81c85a90e42f31491852000b98bb923000b956a3cb21c002660020080180b096084c943c2c345220c871cf1501e0000af0ec1922890e000be057ccc64891d3202a45c9291597b63a091823086242b01b8ef4b8f8cdfcc6, 0x4080300101612c350ff4cc7f8149abb647cc45a268643f60a91739b3781e0002f80080180b0961a933145a0e40e7f91093a4081099290024ef982911629c70c048812a854cab1afa574728e9ca2a27ac8c2e35c24c43c332, 0x246a9167923000be191123000010033e41269303c0000180080b00400c0d50213a21e8843c0b5200d58e1357778d2c5d8350000080b00400cda5ad9166a51348000015ed52660643f60a91739b3782d4000af0080181a93a, 0x3f67ec001f053e7ec0030432e460f80005f82c48a1140005dce29c50006c8e79c50004c4cb918364000bb9770005b97c2c22ee0017b16e000be0138c599820da404b608d1d6129657933c5b15300053cdf9510005eca7800, 0x5c84a4948002504a5921290005dd1222400065d12224000ba89899723065c000af3ccb48000af3d0a90000af64ada9ce3f13f09900020b4508a0001774508a0002225a48a0001972308880016741682c0026b62e82c00177, 0x3cec5c001230080184b32d9980b5c304264aa28a89fc9880a85d0832a6af1239c522839cfd8b9450bc167bcf4c9315522d24486de88bf154c4a656c5162e9c42352b4480017384608c000bbb1762e000cb9f078cc5c000b1, 0x4b1be02616082dce39c0005ddce39c0007c01bb9c0002c57e12c2580005832d15cd0505a2816e91e6788468200196ad16220a9a0953228d0400167682d04003246e6d040037e5ecc9000177622c44001f0622c44002f8, 0x6b4dcc001676b4d680016e756741ad0005c2df98837304c741ad1d00000300200602c2582100264a0d5f7888316709b007865b331124c66d4991f8b7c5a409a8831798ad049639c5a20a9e00836d4001d5b5a78000062bab, 0x98ca58fe224173311e7c4e98a76553511448000bbbd87b0001e53ab654f600011879400180827048aede4800246cb5b9bc078c544e2cc661e99197bc800053ce93c600059de03c00005b915bc0000cb66602a10654ce2914, 0x5d440d7881095ab113200017628545a1d668d88d13528328900000c004058020066d4844855544483343c35d6c07b9aba5f89a1e0002e44be97c001230080184b04265b331e412c15cc3de482a2a6451ad3d83f609932328, 0x532df1a8af1206f3cf32668a2244004cc00801910a040040584b02a45c604bca4a6168ad8097b63a091cdb092626fd8b12b98d12e29af134a9926242c4ce694002f815f33062b0148e74925309456c11842f65c61ec1d996, 0x1e70d9a5ccc40e354d282710631448b48096c11a3ac252caf2678b61220017c0c50040100301612cc74e83042624bc489e939eb3e09826532091910ae6506114b4cf12200057ccc0040100301612cc95821313d2244e7826, 0x22cd806a28b89a3399343605ae146a82a45cc058e81b6254202215aa14244004cc04e20c6295363a06ce8508608568f4d0a5320c4570d500004418831000be0020060042d51090f2748100b096384d8112bbc64c9585da24, 0x16ec251438d48ebc4979310005dc9792f0007c05783b25e000b39371aa0000200640800a269c26ac8945a80042242aaa225122000020060f02450890aaa88943c00006a220c580c0040100301612c8109d22116a245f6900, 0x5dcd29a50007c0d29a50009e0261a534a0014525d40120cd28002ee570ae000444570ae0002ee4dc9b80079514c9b8005f248c5ab640080190222121e1e00b096004ef1934361e73312e4cf9a0a586ab2804c2c188bd8, 0x16ad90020061228109d2210f00584b0022627088020741ca2c6a0ce998c992e43699f342639fc05aa586acc665009988bd826ec251415c48f42897aa920c694dfa98088076421310005dcdf9bf000f28df9bf000c01d09bf, 0x4b9342678d55727405730f07a414bc83d0005dc829050007c1d5b4820a000bb83d07a000cbaf807a0f4000b15ccb296f83d07a000824cc20a13eaad445d89641eb4726d342679ff07a000bb9d03a0001112e93a000091af9, 0x5f21e00200602c2580113a4082445ab64262d58c590024e81d071fe5163526625c99f342639fc1ab3181ec620a4419e685200048d7c82d52cca0133117b04dd84a282b891e8512f552418d29bf5301100ec8420c0017cccc, 0x5542d5ce4540bf42152ad28a0305088760008a13ba71142aa9518b50ece715db122281d8000af0ec1d8000266228a123bd84ee2582120741ca2cd2aaa5302d650b9c54ac4a841140beaee2a0e4142a8c8300015e7e05a800, 0xbe4918520f00100301612c00992b2d99897267cd098e7f06aa9698cca0133117b0c251424725e41a6b9590ecab4e1d1c56a1d8001235f2c940200602c1082909665a1e26625c98f342678d552cca0133110ecf613b802, 0x40ed852f9002155520c906000cf0e30760000080b00400c1483b07828c4192f8a124e339c49a22147b9b020e868cd18f052000d5c4436486a49c0005202c010030020ec1e0a343664cb60673576c91348300049c9c61b078, 0xa380240000400c0584b0520ec41898a7149c3cd45cd755a0252b1162de009de1c221483c801086c4d859a44963c906344173fa0240000400c9588b16f02c33aaeb563175509d232262000020060a4458b7876004d5db2449, 0x4520a961ad1158190001771582b0001f015ebe0560ac0002bc320640000240200602c258013306a8cf46a382210d89b0c110a40000200602c259928520ec41898a8b49c9c66b8f355b330e18093175501aa5c99f31cacab5, 0x9ae4189d23f7128749a134000939568f33873301e931269191f422a26800058934268000579d42620011934b6b6418005543160d5ab0090080180b096004a2c6a1319980f460a5c73734056100000be13b0ac0013303202e, 0x1586fd11900000be057a7037e00080364aa862dab0090080180b096004d519e93428c002c15481a8ce59db4c76ac808435d6d24d000554316d580b00400c400831342748fd38b89200002aa18b06ad580480400c0584b002, 0x823340561bf0001480603d02c0110710870451800035200024020069980f52e4d01586fca33646d6bad9cbc177e2ec1a8000133301aa5c9a06fc5603d20001111b6b672ceddf946000024c5d5406a401b21469980f52e4d0, 0x4cb5983543560080003501200a660640180f52e3b39a02b00100001214a660640180d52e0ac9a00d40005206a22080009004058020060180f5cdb6b28c6fcd135c6c4f05b4a565163041a80077e6fda21bf0013301ea5c, 0x42205996b2c1a8ccc93bb36463b1a101600003085554423609b3816684cf98c2d902c002aa10a00451c12bb376c4646580902c002aa10a00451c12d4867aecddb32c23232c0480c000b956ebaa0120000200602c25804835, 0x7b0098958002ee400800003644ac80000aa842908d826ce031aa3556a649db0016694ecc533236843b006000b0441198093a8c7f80b00000451c1280c02c4119800906a14806000678c18290005bab71f9835000032c110a, 0x1d8c8cf4800019330a33b330220c139bf16caf1239c53084b0571d400133e6818235639d679bf000b98d01ab00059cc118200066cc1182000ba9bf2f63360026612b28c3bc13946000eaccd9460013304b89404e2d95e100, 0x31c3d1f20f40002492020f00042aaa2116ce0303230d41e81d071ee3dc00085554422d9c0606400451c129e92567f6a30353ba83c0033c3ba774004cc99e3bd498943f0400fe8002ce7e0fc0004d6c40fc00021484493c63, 0x3a80303200204a7b80198e257298fe1fd94b2f265a9864f2e91198e0012c6512924460004890a422008a382524f18c74b2341f575554021e8c983a98e000b5165b3c5ca1d43a800b301d4babcb0ea001658f41e800030aed, 0x4544511f8002ee8a9150003e0c551500015ec68f700015e1e83d0002ee3fc7f8007943fc7f8002ee750ea000444a64ea0002ee40c8180032e40c818005f20326618e4b933e680ef1aa09dec0e704cb3c800eb234eccc7000, 0x762a64001674ec9d80032474a9d8001674e09c00032463e9c0001674ce99c0016e72a99c001670020040016e002004001675f4998001674829040004e0969040004e5ec138001675d0900001237b07ec819d41fe1e8f72f0, 0x4169c161b1622890133a76532c3da3a2f3f80f43221100451d742e97cabb107af0000eae4b2ec00059d74ae90009ad7c1ea5d20019e1e55d0000b394a29400288d103b2ae40016745e8bc0019b45e8bc00167532a640026b, 0x474780002ca4748e80004f0c2bb67bc9e9a68ea514d74fc8e8001673c07800026b3c0780002a8553509880002ce7e4fc8005f09acfc9f900059d833060005b9d5c0660c0017c80c99f340c70ef04e8fc00ab9482998fc026, 0xb98d31a6000eac718e3000af0170b65e00017c80c31c0f43221100451c12ccf9a07f07782747e901059f848299800a6704c9c161b162289d89629961ed1d17ab9294bc21ac5041ef95831f962150a502983c12999a893, 0x43c8780019743c878004494bf0aa2696f6d40000618e07a192aa10a42249e1ab22646d6800367152d81f12de64400073acf7b07507fcce1c73e27bad634cc558d31f0005dd8d31a0007c21131a0005dd8ab1500065d06315, 0x3a83fcfd9ee454451a8b1f0c9125caa0772a00091ccc5e009dec1d415c2d92398404c3fcfd9ee454451a8b1f6ceca073acf0c9519b529697ae365f010172b1657b95000b10da21e6fce34001776fcdf8001f0848df800177, 0x3c0bc013bd804c7507f9fb3dc8a88a35115cca073acf16c91cc703d0c95508521100451c12b1f6b4611cab5d6b87760a835742a5a5eb8d97c0405cac595ee540025f4c10aa2896f742001722604c000091ccc5e009dec026, 0xec5bd2b3bc74a0017c923019330f02f004ef60131d41fe7ecf722a228d44c703d0c95508521100451c12b9529713978cbc06ae8401a1d4e30662696f72a001b39dd89351903ba10005dca594b000888a594b00048c064cc, 0x3f691c131d41feb3cf7100454451a8b956aeba01aaf174aebe5ebb17903d8da3f1a545c8b9000779064523c8000288525281480010f91038eaa9d880015e71ce380016244088000004ba1ab80c31c0f43255421451c48bf1, 0x62cf19943950186381e864aa84290880228e095abae874a0d5d7af197aec5e5bbc83228dd28002e03d5f8bcb0002c47a8f50002bcb817000053d8439500048d7c80c9987817818e07a192aa10a422008a382504e2d9ec0e7, 0x6b40017c97274a8a56182a5a2c255d91462c5e4064cc3c0bc0c703d0c95508521100451c01b5a796bc4a8cbd79f2fca5a6458a9900014f4c89900017779ef3c003ca89ef3c0002506ae85e58002468a56182a5a2c255d914, 0x6ca5f1ed00015ed95b28002ee50ca180044450ca180015f3381e2d63c20f0002641225c9d280c31c0f43221100451c12c3541ef960105249cc9951bcb0009904897274a030c703d0c9332aa21100451dad1816d47748b3f1, 0x7c0f80000c31c5c895ccf1de09d1fa403f0254b900031c030324ccaa84290880204a781781724520a95dac35a245184b1262ce71d2a646b4f2dedcbc43a9c60cc4d2de5c8002f12a328ded3db000be6674cc94a0f16b143, 0x4028040004e402804002e55a8f093200015e594b28005f2905331f804c82d382c362c451202674eca6587b479984695e02599f340fe29331c8be659e01ccc192e800124234f00005ca1316e98e31c0008da5d754638002e7, 0x122ea1932561423861e3a541eea80016774ae940016e75703dd2800a829612c0005f2032662414cc7e01320b4e0b0d8b1144ec4695e172aa84280114704aa4cc74bc0a432c1a96576c99100b2775f2fd0e2c5a52d6800167, 0x2bc3807000059d27a4f00066d27a4f00059cad95b000b15620107960017ca414cc7e01320b4e0b0d8b172019332aa10a00451c12cbc012148658352caed93220164f2fe5eac57840015e02a2e40326621100451d0e3af, 0x3746e800091aa84280114704a14865be8470aa9273ee000b2d1c2380001d8b7a56778fa0002f9754905331f804c82d382c362c451202674eca6587b470545c8064cc422008a3baf97b4a9e595b49e9c9d2ba841e1c21e3e1, 0x8d4959fa14a8bc59418ba0740000e5bf3770fd0002cb6785d5f980067872ce58002ce8090100009c809010005f25c84880228efb9d40a164c9000655421484593a1d5731a8a508895b279120bc51f33a529ba310fc8002ca, 0x142e961e0df6472b55ca431be000b3a43486000cda434860000883606c0017c923004ba0290252e40a95e2583f2ea9e12404ce905331f804c82d382c362c4513b2992580326610a42251df08917e4c9d2721d4e2ea1012b9]
private def sub_c_0_3 : List Nat := [0x4a5c8152bc4b0905331f804c82d382c362c451202674eca6587b47019330a3ae80a47e5b7baa740042928361bf2f5e595b49ee946f8005f2905331f804c82d382c362c451202674eca6587b472e484401147122ea193256, 0x9995508521100451c12baf97ae810e3cb4054a8ada4f754fadd29700e0db9d40461cd066928210420016fa78042084001720193310880228e83cf03a80e0289f8c3c2cad5db5baa001331d7cbf97a8716252a7400017c802, 0x8d4d68002f90545c8064cc2148440114704a82cfc2414cc099382c362c4513b11a07c975ad0df042245f73a864c95850beb55483d0ec6a4ba0017c8df784905331f804c82d382c362c451202674eca6587b475780a8b900c, 0x3dc8a873acf2e48440114704a025d41761481c25fbf17d6aa9628e022083e5ecbe8786adabb6b378000579bc2200017cbaf220494ad419a523d87b000162494928002e44290880228e09448bee750c992b0a17d6aa907a1d, 0x75e0a8520466dc290001923214a4c80002460326625d7b00988011a6b4ebcea0ff0547ecf722a1ceb3eaa10a422008a39bc1968e0e3ba07914aa949b4378000579f57400009180c998975ec026200469ad3af3a83fc151fb, 0x454451a880c9984001f11a0f491c573281ceb3cb95542148440114704ad69d78f63786405241903e71dd887d97b340fe23f356649db14b6af170520002ee648c90003e107cc900015e1f43e8005941f43e8005ce07c0f800, 0x52d33c3e9846f20c47b190448f6a518a400148a840583200008a01f0bd23c7b000246149ec1d41fe0a8fd9ee454098800e759f331d78f697eea07007097d4a82f07d70c8fc563f41c00017c9234baf60131d41fe0a8fd9ee, 0x228091891c57381e83e9817e8de5ed830176891dfd0834407e0c81f00048cb900c9995508521100451c1282a4baf60fd8263a83fc3d1ee650400572474544681f0a45d0149b78092ec38048ba864c95850c3c64683c44402, 0x3251fc241920004290880249c875388f68d483cc9000098249722ca9ea3d8001771c0380001f06a0380001230193312e1727dc008a3891750c992b0a16b4ba108c3c41f0084432304a0248ab0148ef19e02d16124beaa10a, 0x22ad69d40095d0c992b0a1878c8d07888573008a881f576740702583246f0a5aa895b2e9e5a5d000c01bf9bc0002b987abb0f4008b93ee28e244064cc4b8ea12b0a16b4ba108b2687883d919cb22adbc128318bc870c821d, 0x68000bb94d29a0011114d29a0017e14d29a0017c82599f3414998e1581481abb10005ddd53aa0007c2473aa00053d18b7f0003742f15a6dcd40001235f229180a4778cca0bcbc02e40326621100451c128917dc63a67a5c, 0xf442908a5d006d9dd7bc65a2c2497b2872a51d0e52aa52879620de97eea9beb7f290534a5aa88bd4297403487c29d3018e785278b328d82af21850340005dde43c80006c9febc80005dde13c20007c1f03c2000b7d65034, 0x4baebd80a4778cca0b9554214844011476f2ec50e034a54720b8c190680017c1712e2001731712e2000bb9c8390000cbaf8390720001235f2032660a42f2f007003e2e555044379646ae40120f04aaed80a47234960e80ae, 0x5720d018be08bcba1e82a87caf84de8a74c0639e149e2cca360abc86140d00017737a6f4001975f06f4de8002eef85f080079517df080075e1c1f005e2b4db9f0000a550c4b8be000048c4400c998290bcbc01c00f88d2bb, 0x63cc29e13b92ccfc8003e57c48d1f00001248d11a000246be4523c04224292e97260291dd7abb019330bc8e02340f9a852978cb458492fa54879623aa297300e80ae97edfdca8de0040952c07aaa800db3b2828ec8d07888, 0x5892fdbfb951bcf1968b0925e878010254b01e88555442200db3b2828eea8a5834832534b8c5e6aeba1b03d07c06f5f0a8d93cbc4c73f6180676ab034000d11b0a07aacfd80017978127df92a814ef85f080078127de42a8, 0x451c12d2997ae802f15a31c8e03e8cb31eec5e083e000975d78a460291dca9797805c8064cc5763808d03e6a14aa948de0684942336e06800091af9018974b90a460291dd7abb9985e5e00e02340f9a84c03a02ba95529, 0x246f19944cc04a9c9fd4bc10aa4e678850002bc4288500048d7cbc665133012ac44e449a5fcbc5467f0a88523c0fe1f2bfa0002bceb3f800048d7c8a460291d68834228c49ce07a452f00121c54baebde33282e403266554, 0xf48a5e002438a975d7bc66124bcb900caa84290880228e0f842bfaa5487a0c98f2e23d51c3a807c000918a45a2c041a114624e712ebaf48ef19e030925eca0b900c9995508500228ee802f15a0faea081bb1196ed9fd000, 0x19332aa10a00451c1283e10b4a9d005e2b41f667903762639db0cb06800091af975ef1994395781330128711bd4a65e85e2b4a4cc707d9788e0fe08597e2140014f4a4214002f80e21c400123148c0523ad10684518939c, 0x134268002ca5ca2684d0001ba2fdd7bcd14281a428a40005dc428850007c2430850005dc1f03e0007c0b103e00048d7c80c998291e33280689708dccf06800091af9148b4580834228c49ce25d75e91de33c06124bd94172, 0x4506380010f2b4ebcb1000122569d78a4000be4918342e40326610a4220f52e3b399f340fe0ea15835475a2959e0f873a2878c5e52392f10a1e8a6b9c8a121e50cb06ae291e8206902f344d09a0005dc4d09a00053ccb9f0, 0x37a2b1a8001562991290001345caaa10a422008a38256b40d5d78036a0d9db002d7c0948002e70280500000c9a133c4d0342e53308500228e095d9bd01586ad67962750148f03ee06af95d782d31c605a818f000af12383e, 0x8040b5b7b790b263c0009a2e40300114702930048bee7500500009a2e4008a38a475005065814000268b90a400451dd43ee75e179b7052019330c78144a4aec0a0000189495e24747ec05290000193426789a0685caaa252, 0x4ba000c78a4028032684cf1340d26621100451d93256142d697443c89a83c56402766a597891037ad1d3b2404cec3d4ca52000050064d01340d0b9554422008a38259812c25d8917dcc992b0a16b40257443c89a83c440ac, 0x75e9740a00031e2900a00c99e2681a172999550852114a4ebc0185e6ce975d8bb370cb64f48140006041687070ce1800123562bc5c307005c8a4152c378cb452392f612ec40018f028032680349982b1d991037aaed5e0dd, 0x15c9c9624bf31e39c6f1be602df4ca8313470c42a0005cc68cd18002ee654ca800364654ca8002ee6f8df0003e06f8df00061e8c5a41be00059cc798f000139359be31e0016f8540a80004d17200451c12814012149f7035, 0x29727946be124a119b71250005dcca9950007c1ee99500053cc19830000326601422a268b910aaa884401b67004301b60cb7f0df0130b031cebc1a025978fdaab30741c7f8ce8544c92060a8ac2ca4425f22961cd4096529, 0x6f80985818e215551088036ceebc8a89a0685c85616597c8a5a85295892fd45125306545ec02124a000f00a718032e32966420f34c1800246be5452c404a638b2a294b02b08820261c39c1f3c660260d8492f43cef0ca971, 0x31cebe66110576d429552958837a5f98f24a0002a0020063006580c998051fc37c04c2c0c710aaa8845b3baf22a2681a17224aecde0bbf220c295db50a554a4d1ac497e808739bd2a2f202a0000a8008658520193300a3f8, 0xa80017c80c998051fc37c04c2c0c73af22a2681a17224aecc5616597c8a5a85291bc82d20a664e060c002f90193300a3f86f80985818e006ebc8a89a0685c80105424aeccc18ac2ca6065f350a5237905a414cc9c02a000, 0x86aba085000246be48555442200db3baf0193300a1151340d0b900228e095fc37c04c2c0c705401260dd415aa554a56215b24d2fc7383e514f1980951612e718912f2288795dc857550652c1bd29a52cb8c5e93cd5d46bf2, 0xaa8844c1d2aa52b125fa8a2a20842304600048c153d81ce7ec3d0263a8b3d2390015c6d0c237a854118230000193300a1151345c85205e6dc60c000250120d4291260001508555442200db389a068008a3927644d8191be0, 0x48c2300228e5c84d05424c429d780c9980508a834aa8846955295892fd451510540846f3d83f6b3c131d401a6d0800ae48e288c242a04200057af801a0340033c01a0340000228e5c84d05424c429d780c9980508a834, 0x87883e0108804a0248abc05a25440fb9c1c064a2f1bc29a150000210280a95d81f08c0000a09a0685c8064ccaa88440114775e1508512608c0845205e306e18383a07668a41537c7625c1cacbd85428c108005f82c579983, 0x7f0df0130b031c1192c32687883e0132357222004d540a87ed05a414cc528fc8df4e0e954b165146cbdbc8310a800284ac458b4b0518000193300a0212e424401147134fb9d42564220d1ad2e8143135fc37c04c2c0c7326, 0x2a207dce0e03246f0a5aa81bf2e870bcb95a030001771c2384002225e4384001771be37c001f07ac37c001236f80985818e1c27edd29f91480017c923004094b900c9980508a82112251c4d3ee750959088346b4ba050c4d, 0xd0882248b040300fb82042002c11086c40500f800208465a116476a050002f9004094a3a11019330b90341340508a821122fb9ad009750ba0e5b264ac2861e44d64683c443f8573009be026160638232580a8291e02d1, 0x41c7f86a0a6822d4cd235c6c4244413e619662d3209a000b51728821040017a0ab39ac0827acd5b6600413c5104001abb6b122001a1104232922c100c0420d1a989e24ed2c843626c21182a00076b045aa846000191aa034, 0x61e7140600222472d0843e41f1f635364086db4a58002f2b45e011283651c890005cc6e0a38002ee448890003e12408900004a290948f9836428002cb1f23e40000ab344485200001800812a5c99960924119208d082a207, 0x442ef4b9000246009e03c665ec3ce290a75e5e4060254ac52c5394d6de12290d2264e591543aa2e4708a58002ee5c8b9000795174b90002ee590b20003e05f8b20005c8994a6800246ebd2b326602b45ce312228f01e332f, 0x4b065d518b35b1a927033978de8c0151290648c90002ee648c9000365000c9000600e00c00000220cc19800246ebd10a04296009e03c665ec3ce290a2f2b440602514e535b7848a43488a3b272e4591082a87545f80010f, 0x483c443eb74c958c900075e030012e80a472db7ba84acfa591a0f1828747b47f0905f80000c004e99d40cb29600091baf78ccbd68bc0018008b115c442810a597e224840c93216c8590cabbc35a448001795a2f0006002, 0xebc060028d906d07aeb6ae709b6c7d8d410cda000018009d336e6ae32c440205d6ef4d18000220801000064c0cdb7192000ebca597e64c5f8003af2962852b00c004094bf1927d2aa9ab9c243adb63ec6a0865f80000c, 0xc01c09e90014ade0506a10ab0df4a037a385484b993ea98e68002ee6f8df0003e0f44df0005f248e57cba2c0aa0071640b0ab2831bc000039d180e0005dcb0160000888b016000000812d22018c8d07d081830f9691b8, 0x38ae540600204a5f8521291f2648d1a561426d10e820a56378dc3e96ae60c0700e00048d7c80c72200812baf78ccbd87bc038ac0568b9c624450bf0a42523e4da21da452f1ffbe96fe7097443e3c06f0e68583d2038b000e, 0xb00000881502a0000882c05800091b015a291c3d39c624451e03c665ec3ce280c0040952c35075e448bf19201c2907cccc3476092b0a11764f9d20206ae2221e00e000b91af02000048dd7b015a2e7189114780f1997b0f, 0x67e2907c86301c00266582018008128582b458910a042751d48524e64c9303abb77f844907858000cf5a13e5224000060020b0e98a5b571962207caeb68af0c2c000b0403193256176ffc2c0883163c82c00067ccf5a13e4, 0x67e3340ab30224709ab3607720588400e00003031be3646448002dd5b8fc031800018d519fb55b0429876320646c85a501500048d80ad148e1e9ce312228f01e332f61e7140600201c0b00a915998161d78dd2b4e98a58cb, 0x1c000bb9b4368000f8483368002c100c108d504f0a624ed2c8436130a210002cb30a614000615db18a0898530a0017e10720e000bb939272001111392720017e13927200091bc660291c3d32f01803842027b04d51aa89e, 0x99225a5b22375e21257cba0bf446a12a80be0005795a0bc7642d1e83eae30420005f847016000246c05239795a2f19e000c0f4cbdce31201c9709c907999609241196842100fb8240e8386a0a63682581622375e3742f180, 0x2c0002f3a03060580000cb04d4c4f01567e33598112384d59b03b902c4200a8005a2c04072bb228c49ce3c001800812a5c2720b266582490411a105f944cb410b5413c49da59086c261410800999608bcbc040e8386a1b4, 0x2a224c761fe286000bb939272001e544b2720017cd116c44202f9439b7374839fe8471f0c591c0005dc8390700065d099070005dc2f85f0008882f85f000bf0a285f000d840113e0180941aae83ba18e24b21058000ad016, 0x2f26f0fad11a20168de0002f2b45e000235aaa2139cd29a7d40017739a734003ca8ac7340031279f2802211c378002a0d420c06e00000c004f8df2a0f3000009182c6c2c05892475a2c25e33c025e5e624b216c81108e139, 0x56ebc60931098cba0a6c563780017c89760291d68abb228c49ce0660580089f015998455e002438ac3cbc80c04ae14a19dd70e600a89813706f190bcf5592b64f3cb2772fdf791628600091b616c4c0523ad1612f19e012f, 0x6c20b1789436ae709ab2e86c0d99dcb87642534549b82a26049c9cd238b20224b9378f2e5782c00053cde1bc000be0578c5456c1125301048c218eb1206e109239d2612bd97187b0766597530b2f2e15cd1e84fb441ab2ab, 0x300112a41e8d1fe14300048d7cb28882f961b92a254000060762de9588b3ed6ae709ab3bc238000010259782599384400048c4bb0148eb455d914624e7033015998455e002438ac3d84bc625e5e40600204a4209f362, 0x4225c0accc02cebd84bc67804bc06002058111789435d0775f682c00008580a475a20395d914624e703309702b3300b3af238111e30022865449bbf13064a023c512860000884708e00172128250000bcbc02b88109b937, 0x75f3308ab0148eb4584bc67804bd9400c004095741cb70a6f1f6b989ee47e24b2129a18dedbe341e0c07b5083bc002671433793e2a09de3780017c1df3bc000579de378000579e128600091ad16020395d914624e7123866, 0x8a20b0000af2d05a0001c0030d940c0005ce0600c00015e700e00005768a4848ed77277c000b11da3b4000b12124240000c004094954bc0c6c9c95000246c0523ad1612f19e012f01800978bdb254f8d0792a00048d7ccce, 0x8f1440c00001800812b56316fb5f183c2a32f031b2725400091ad16020395d914624e712386604225c0accc02cebde002438a8a584bc625ee5401025059338149de254d5ce13563befa00c3b92d0619f13db9780d538928, 0x2a23a40c0000580840709760291d68abb228c49ce06602b330060186c8cfe09181030000072bb5a2c048a3127380844ba470cc056664ce030e541482c02cebde002438a8a406002772fa0b41867daf8974181737048c194d, 0x4b3380c1091dae627c4f75acf688fc11302522310e99794ae911a551a4fd1acb9254a540c0002ee4a89500036501495000058b458080e5764518939c48e1981089702b3300b3af22a0309501864070831b857da06c1e508, 0x736fbcc19c26acba023c128a25340c0000182999f8a91d8d49903238c64a80010827cd89b093a822606312344990088f800246be4162d16020395d914624e712386604225c0accc02cebde002438a8a584bc625eca0bc802, 0x5764518939c7f04700b01848ef000600204af51f78cb110d90ae2214092ea1e24e64d489e182c28ee76a102c0005dc1602c0008887d82c00008568b0101caec8a31273891c0600212e1980accc02cebc1601823e47095181, 0x4a0b1d785e2b4e803eccc65acf823befa90198658091f60b0000a41f2ee07d800018ea5d23a7676c8c33000018d5ce1356122e9db054860f518238000300840700c088cb416951998604163576ad53816000042b458080e, 0x7480b0000af2be5200000c0fad5c48ba44b6fe2a44cc0fa0000607d748f503331e7f0ff266323a9047c3e800b0435196b2c13047c0000c110d919fbfc676fe0ff4ccaaccb09a07d00006010ad16020395d914624e7006002, 0x74c57c000020584f80c02124c0319fb616c442168b0101caec8a312738094ae3e3300c8cc58523bab799a4341a80fe6636d6de058c83af51657c001c26acee4ae00003008568b0101caec8a3127388a40602c0fa5219fa5b, 0x95fc148998cb6a400908c300b4000058d85b100227c4200c0215a2c04072bb228c49ce22904a57dfc14899952023185180cb00495f0000081613e03008568b0101caec8a3127380319f9262be2a5964cc02cebc5d93a, 0x7b4c54af951514cfdd236d1da571f1b233160c19a3b9a214214790795a0380000c0040965e3270c6e9dab95f00006010ad16020395d914624e711480c0040b08413e6c4d84af96824ccb66601675e4e8a5a567defc57402c, 0xfe44c99329686746a21d34f289c180005948f01600015e1a0108006460c688cd650135670a885427ac0c000246031e03c65a2c05cab0948e4bc072295764501231238ae701081805960a670030533308abf802c6ea7c4f7, 0x3301405730f65c5e99527966e0c1a40625eac75a8b5901e6e5682ef10d60a660044792891828a401294634dc68c681db41f0ca2521ba544728daa12a8974a3948d230ca000348689f21a00004faaa2ac07d430c2bb6a6acd, 0xc2bb6a6acd120c15712cf330140571f422e96587b2e060d20bd32a4f2cdda1886b053300223c01e1fd9b2e07ea430b51e50cb33c8a9363ace103280009f50c30aeda9ab344389022e9649911344d55455aff024c15712cf, 0x60abbc8b8506860c0bd32a15c9e587b37690cb98e8626a2bd4343f50ca430b51e59f5376531884183b4eb4a58454412f281514aae734ad8ab61d56ab451aa5692030000524f43f51da0009911310e89827d55156bfc09543, 0x15603ea18615db5356687f66cb827b4a5282a066ecd59c2a89444f30a0001650300600011e1135c44c9344d79442709025909f5545580fa8618576d4d59a1fd9b2e05fe0483c88610f60ac200444cb3c484cc4ca6e4cc187, 0x57891cc73d8450b3c718263a88aa7c4f75acca0800ae228f68d33512ecc540c3e3384d58ae0211330d20a82c6420c028062000b282805000013eaa8ab01f50c30aeda9ab343fb365c014266988282140005829af28827d55, 0x1330d20a82c6420c02803000048d7c80c67f60a661150073381500204a57c311fb480af017a589f13dd6b2950cb295d22025140865cbed178134e121d7a01880016728419400123018cfec14cc22adb40195f99c0a8f707a, 0x7f8c8c443a76da060180002ce18831000336188310005947b43100024760a6611599c0a80633f0c4bc095bd81ce7ec131d41feb3c719ee6504005722a9f13dd6b1147b4699a8b15060f8dc28182240c0004ce384d58ae021, 0x48d7c80e0600a8061157f0df0fd826416af120a664e08716196575ec5aa71143166853b13a532649ff86400048d7c80cb0533a66115060191fc37c3f609905a414cc0bd384f89eeb596186594ac588a276532c3da3862, 0x5da234ca3b80d00000600204b5219e8fb012cb09a06400048c07030054008128649995219e8583f61f48413e6c4d85dac11180cb004858000be4062404167e15e2414cc99c13270586c588a276532c3c2c3af1ba569d3058, 0x2289d94cb0f68e1e50107d1a234843bfc27c4e8bf0580007f8439f49b621c0016710e21c0019b10e21c001f44773e8438002ce1f43e8007565ba0087d00003175b3b672009dab032ccedc3447464c1e4002cb0d01a000061, 0x7790645081b000ebc5480c67ef8dc2b23316b7876093516d828401b0360000ab5502a0002c0340b000091af901c0c01500c004161ab8cb110d919cb3b0c93308abf86f87ec13240416af120a664e08716196575ec59bc044, 0x27c4e8ae14b7de958468004b62ec9d3a610e0000633f00433454ba42104f8ae1807c67759198b126b783c8002460302c33f01c0c0150159984ac8aaf019a2a5ec1fb3a83fcf7016454ebc0d9c26ac571f420e21080c7a352, 0x6c0700c004095d780313933196b3e24c3e49f08208e32dea058000038060020601619f81b0f221dd789c998cb09313e4b6e900d80022a0a9a80165782404e0002467ec48000018cfc43ba411ad8843800018009d2108, 0x6ac42e2491e29a2f4002044430b08f00099ce627c4f70ca958508bd2194ad47b270a02f4001238a4430000b123c3b8002f91dc344002f90ca194000021a24f9b113a2962345d88d000031ea3a4384d585dba62c4885de0d1, 0x4c7507f97659e7b9238ae1a28a8c20182122f4ae3bf216431d33ef4ac2f4000024084808f10c14e5349a10c000008128762de958873bd4e29390846a2680017c93b240002673989f13dc329001dc0300102117ae9910bc1, 0x6acba0be3e89f13dd6b4a5514344b1221408895de14d8a25d85818e1789625ca9511a000afa8a01800812ba67e22856712852b1465c9761782c06880099c030af82d6dacb66602a004e627c4f75ac19652bd81ce24006a8a, 0x79613593a4e51f1a884cdd09c1340016709c1380004e42a138003ab934424002f94cc344002f817a2f4002e62d22f40000c004fbd2b1342963e45e00001c06c2c15f65b3304e02d0540300102511b3385eba4042fb5c21c2, 0x820002c15f036cb416cce01c0a846b57018fb4109ba5ad295454f817adb1b208800432e66162408134131763f0df08044d01a7502093448e2b88598484e034004f79f00a801025160f60c720b4823452c27052ab0e5cb16, 0x18008128582becb416ccc138235ab8cb110d91c2aeb1788100693a2390f12732621c42c7ca256dec80c800d00016046b5700432c4436417806caf82d65a0966700d7313e27bad6241295454b952a104dc36f01a0017c940, 0xb00000681b01c030ad16275e11110a04274cb416ccc7f0df04802641690468a705865958b1144eca641984109ad901054e63cd6dab3e60b00000646a6407091943c22c1340000c11062ea7041000c9819b7a0660000d80e, 0x1382448436267611823000018ea4010470cc1906589c0000a9fc21c120af0468000b00340d80e0540300104465a0b6663f86f82401320b57890468a70438b0cb2b160824513b29961e648bf0a41f24f8d1a56176fa5d2357, 0x532c3da3862030f982c02117ae91b63b51a406a6b556410a027080d0009e16f81a034000b38580b0000b73ab81216000115018c8c443a76da0600c00001a06c0700c0b0ebc46ccc65acf823323110e9c230007ec031d4d48, 0x3b6188003ef89a8102c0002ee1182300044440823000246ca010800a835080c01a0005dc0c018000f28af0180000381500c01a11ac14ce998455fc37c12009905abc48234417a709f13dd6b2c32ca19652b1631e45048a76, 0x4a6f04e0580c54ae573274e218e1528a17840831000247138810005cc6b05e0000180099094d0c62354509c00048e2a88d000ebc063576c816032bed8923b83280075e031abaeb6c8008659340c442e95c2a4e2194002f8, 0x2b8fa04cc2729a23628a8a4e32f01600099cebc73acf7b00984800c70abac313ed0583b9454490c6c841600099cf6013021018fb47744964210c28510a100b14789c95aaac160002ee2704e000756f2a2209c000ebc06002, 0x14089c261132000bb8650ca001114c80ca0027d4f91c6188003af52b2e546d2b64ea2e6baad56070e8e27b0a000001025068056662f0034ebc73acf7b00984811505533871cf89eeb59ed1a662a2e432a95058709ab2e8, 0x1424f00204a069d7bd804c750230e759ec1d45d2ba1019688b9f17841d5338d972264003af0880081281a1ce14031307516a6e95d080cb4444ccb995aa9828000a22f2c4c89c50135670a885427ac4c8009412e95409c, 0xa563b83290c5212bc5c91e4f670d95d1e9c6ad8810ee000a9a80ab620547271b2b23c001564a09aa2e54028111d38c8110c000a81534df93ea5481000a0ea40774a09aa38d4008e9d23b8004d89b2ab077000a234403289c, 0xa12784c8ee972f2c8609c17841d55b8da5687527102058001d7bd804c750230e759e0319032164eab295b8d43cd588105864c9308e392218000bb902204001d59f08fc408002f01ce18801025034ebd5309c640c8593aac, 0x5033844e00075ef6013021088a582849e0a00004e3af7b00981080c20eaad8f8446c0a58280991dcd11b0b4b13200091c4a1dc0001a015998bc1ec0263a80a841905228d445b24715c611d782108c39d679c528c0b022296, 0x2a0380000e054030010250360341a01528d331780837b039c481d438a41413016228ebda881a058c8c4418b132142670e39f13dd6b2957b4270774b95152f031a71384ba1f445106a4a40680051aa3e958ee00128a6ba08, 0x360004d00d64f4a40b29c582c4e9ca83036000064ccb040380ab20646c8583b3369cfda68b566cc11d8c0ac02c0000758201805596b2c1a8cc03cb3d122e088f9086c4ed40a800018009d3ba96ae32c440630c805400034, 0x9f0190002c04f747957cdf536a3652ca4500a1a70864000c4d41d39a74b00280003864e13d847000c8591b2013405806d8200accc22587a554a4e19384f60b000321646c804d01601ac9c01d2aa52c1c0dce365670c9c27b, 0x48e270718ee1320013c20d1dc000bb8e31c6000f848c1c60009192f13800026262132000b3883106001359551060004d00d0040940dd2502c04016321646c8023b2b0a0a72719eb60eb0267064a3f46157a839bf4cd46a94, 0x594b90770ee0004c9092681f93ad0d26f57b23477000098249652e44f038c71800b34af68e2184969ba348e30001904d00d0040940dd259780b190b2002c45583cce5293dd6b4a551420e56818558f1968979042c2514099, 0x40893235099000ff1ffa4c2180003209a01a0081281ba4a058084bc642c8d90115a6626671cf1656a50e1cfa4f638e73d1c4fd2b5564d55212bc4181878cb44bc8216128a0772471383b8001771dc3b8001f01dc3b800278, 0x5aca62524ba5200b0002844f937c86000514a0256ca3558a6e6a8e300026806864a520081281ba4a058084bc642c8d90115018cace1a7b1c74768e4e24fd2b65caac56d356a089952933a7ca9095e20c0c05f2a2431fe10f, 0x1320006218e0b44541a3f86da0b06782e0c8000bb82c058000f81350580004d0160040940dcbc0c80b14e3135074e542aa095a06c00064134034010250374940b0109780b0f58ee50626671d1860e9ee8f0e394aa6e5190c, 0xa48a059a47738961892bb22847c000af1662cc00115068bc1c381816af19e48ee38ac3c8f000246cbc77000037446880c91c60004d01622a0306205a31c191c2b57548db44caf0452aec1f2c3228e71890c90002c57e0c9, 0xdc000579ec2a40004924929200005152284000492ca4a65000013b9aea3e51a8b40e838ff52a35e1409d800582ac09ad2a57cab68913b00011c2835f350d605c1350012b65caa625e0008a825a83509671b823c331b7ad1, 0x73c525f51312a41b8af9686ae321c28c12d256dd11610b72e9baa880bb4c82d8005ce1742e8002ee584b0800444584b08005f8584b08005f256cad800a4b4282c969000b956ebb02d00019e1ef2be0019e06e0dc002cc06e, 0xb2c491942620004d01601a1769552c582af989d395061740024168e9d84d01622a030ada4f74c5f9f58700ba0000d89a02c0409a80da143267fd080a0880a027408e00812d25978f2c8a80c1483e4942772850711f3c4, 0xb90a91520010e9f391d2a4001208d14167e013270586c588a2bc05c1e93b29961ed1c960021340580d81523e454068250ba780989496de0da92ac14e54d141b13a62af8243af865180b805d00059ca494900066d2a949, 0xa72174003ab936584002ca4a05480009a02cf2c0101b02a47cfccba510fcd742411a282cfc0264e0b0d8b1145780b83d276532c3da380d0180950794906cf8e92a2d5834d141b13a629d15f04886600de239e3ba8d0a9149, 0x9af375582813554006c27b1b0001208d14167e013270586c588a2bc05c1e93b29961ed1d6889a02cf2c0101b02a47c8a80d018095d3b6d0ba148e5bf33f2dbe5d288402ee0a41492d2b053915274a584ad848a554c95f283, 0x482345688260f49c161b162289d94cb0f68e174658886c80246c010a1456d278d229017400167290520003ab2dd034a4000482345059f804c9c161b16228af01707a4eca6587b475a24bde5a722a4424692ab55127a5d28f, 0x450e70c70d01bcc3c1b09c625278a5a1e22808d469207a520236b9037aa0c690d80aa102523ec8b67741b0000221542a80016255c6c00015e7546900002208c11800134058718020360548f92f796034060254167e15e02e, 0x1a54c8ab8000989d4b0800a62a0c69539292500ab800247120a48002ce1002000029e66ccb0400002680b11500432db7b570ba38c0d81523e4bc0680c04a042929690a0181c2a74280882913f86f8240133c65a22c077309, 0x78cb4420309450e707289c6252e48a2bb2aed0292ac143e9ca9a460506c4ca022047caf8a4a1075e00e950720e0300b31711e0ef0728007960985818e5a2c25e3040450270abac12c20428521e0a03796381d2806561fb10]
private def sub_c_0_4 : List Nat := [0x4ad5c65b852d2e1caf85d102a8c608711ca0016eadc7ee1740009a01a0580d8151c60088f92f276454060250ba0d9b69696de14859b871203941b0006f80985818e0182680b11500432db68a73c01480d81523e38c06825, 0xa1411c281351929d0a05089fe16c1b0345e0394783872d2e14f19491025a0370a01130f41b000124224448005c828050000712fc438949000030012e82be17440b891821c47800003626806d0a1933fe8401602045406002, 0x2925a430385a6678c6c2171ca000718021340580d81523e4bde585b01b4aa9608994411147ca31400029552c10335d47a8b946224002b055a6268e0810012ea57aa80b6000718021340580d81523e4bc8a80d0180949d810, 0x77a1c40009a02cbc01a0363d638c0101b02a47c9791501a03012810a4b428280c9a10395740527e6e14b491ea66361c48c10e2360000d86642d06e22921c3d46c00003626806d0a19342001025a4a058082f006845406387, 0xe34a90ea711b8fbd2b16f77a1c40000c0045c910a56836160a68dc000009f99cb0a4ba04d01606c7ac7181b02a47c9780c08eb00af8717de3726fa8f24135df6aad3ba00c388005603702e8dc000be4a80dc00072038971, 0x450b0538220005bd2b09a036054958163d638c0102577a841f418b26a4d09d94d858604a98b40454cc110005ce088110005cab51e613b000b98d4935000bc0c082716cf61239d43082b878000134034060025d0148e5bf3, 0x1a08a954bf3905c4a88b4054f6073a472a6098ea2cf450451a88ba93caac5e1076fc0880028f51a1885d0001745445a0001340580d8151e04ac0121d4e25bc1110b262fa21521029a3d8110002de2680b01b02a3c095802, 0x4c751678ba4504524f3515562f083b8d1680000d89a0f0600018ec19a2a50715c2920004d00204a0d00b2f0036054958d80e20d48ab87044600e13567d000c760cd152838ae0220002680b2f006c38c0101b02a47c97bcb, 0xe61cc002f80e81d0001e014f0f85a0000e255989d395061c4002f92b01c4000e30042680b01b02a47c9780d04a0d17812b1b01c41a8227e2524780b44e28862894d89b0a9ab022000bc1e5d2a97e5445a02a7b039d23953, 0x44db40dba706c7ac7180202a47c97bcb01a095c38744ace9838a173e41cd89b32506360f00a7a6a3d83005942008e90bde55039a579510e8000579f31b0000f58257e21c50b8b46641cc3a0000e81c8173130e61cc000af, 0x4ac2d1f58e641e4edf4b9e26a70989a245063e2674ef45230cdd0b40002c47c0f80000946c0d26267c85a332276558730d2000b2d9e0e61cc0019c2ed2ea651f58e6000be06c0d8000b98ba0d800093938a1d0182680b115, 0x7f0a0dbe53904c36c580b40000884d01606c7ac718020360548f92f0180943a3f86f8098580b40e685c38ba61b236d89d395061d00009a02cfe1be026160639272710440d8f58e300406c0a91f25e454060251a485c38ba6, 0x7d34d5fc20f0b23d8a68498bc1240000c1340588ab6d036e9c1b1eb1c60080a91f25e034128b44425ca0da561b253589c3c50662e9ad390b21254f0db8bc2ba18c9e59e2c1fc1841a2372a73da2ec2d0003a64ac365f7b13, 0x68e22c000250a4fcd9913b73c1d00002a0f47b95e24731c8a1678ba4552788a2ab178bedc69070b20000609a02c4541136d06c38c0101b02a47c9780d04a87538a4e0e8ba0291cb7e6dbc5a3322761c5cf3a662695941bef, 0x276e78458001340300d82274e0587180202a47c97bcb0932fca882a01b4a801baf2164c4d208b7f01e95e24731cf61678263a85d8db8ae11a610a6a6084e2340002a6f82401320b482344ada7074cb0c383167d6450a908b, 0x482344ada7074cb0c3808b62c369da114a669d84192c5334d587a8768e548732386de122304323f223619848000b98d988d0002680b0e300406c0a91f25e03424d2a018089d3bcb97e5442c85075e0d81287411a22cf0332, 0x74e38c0101523e4bde585b01a09424151021494b48cc6df488290b30921200000c004094150902b6e99550700920004d00c036089d381606c7ac7180202a47c97bcb22a0341284975f4aa5f8502a20a82cb7c1200993920b, 0x274959f483000059c4588b000c91e988b00059c418830009ad7c1d8106000060026f82401320b482344ada70586c588a276532c3da3a4f7ff009078590002681802a02cfe03d0795785d9ec0490000304d01622a089b681b, 0x18269d312074806c0b28f9af3ea7caad186ebc01a2934296cb28f5782164002d1080aac83995092000718021340580d81523ef2c2d80d0180c024b7c1201641320b4823450152aa589c10ea4e10ea2c4196570422c48841, 0x7081440058db1e12000364110d5c063390d4ced3683000038c0109a02c06c0a91f25ef2c2d91501a0301282274edb42403078cb44bc8406128a058247138224238de43ce9824c9e51a481d2059a4a5a5b78c01853e011000, 0x22a09423850190cc9cf1110616126700394762038a8db152927c0480a2df0130b00ac52c178de044001ab81b134058060345e02e59f8632a2158000af0a2144002fc16214428800022144288005cf644eb05126c158a09e1, 0x22a38c0a91f25e28251a8d9f05300184779616c1b1eb948a182c86a9c2a6e6baad2d20887c8501963202b37b2761c42b0005cc67c388005009fd40d1f0d40025e4a251e1640000204432c7189a02c06c0a91f25ef2c2d836, 0xb756e3f90d4001cf38e2230702c800134058718020360548f92f14014023bcb0b60d8f580c04b6126700394762146d8a9493e024286730145be0261606382c86a9c2a6c2b34b05230c2b0000040944d00d03603267016, 0x134059072073fc6bcf58e303603001261284174371680d43201b0000042680b01b02a47c7180c25e0d8f58a008e140110a41f24a0a105627c165cba610ba1b8b406a190088002e55baec8350000ba1a83885d000be0f2071, 0x22a030010250c0479b78521963010bba41b01cc2b3627761580033c3921580020e40e7f8d78220042680b01b02a47c068251484a02c8363869ee8ed1c56c11d3bd335074613f4bc088ac29483600149691a8b08f4a823800, 0x5174aa94ac055ea3e6f84700006c4d00da3d3fc64d0a5174aa94ac055ea3e6f85d000839039fe35e0880109a02c06c0a91f01a094e1a7ba3b4715b0470ad4cd41d184fd2f0222b0a5211c0009a02c839039fe35e7ac0d815, 0x8ee79c711182e0c00020e40e7f8d782213406c0a81601a0300102506c11dcf38e2231a20b88c6c41d09d830180e901a0e506aa2d4552997ef2c18000134059072073fc6bcf580d00409423a610ba9ee8fd185074cc2b525, 0x55a03023b97210d849d41649a3a0b6d5b0ac32136847000b296e2dd596cf02b0560012e2cd547a95530b98560ac000050f7326fa9fca4b0ac0000630a6b8d89b4b973c6501f384700070e8e27b06c0000120741c0c07c9a4, 0x6882ed26bbc43a1580011171ce78060022ccd74840596d229d303573c6ef9a588c63d0e8370002ac0300110b348159ae9086d2d5ce134b7d0d11268e649c1a80011171ce7806417688d85a5bbb190158004d76bed60d40b8, 0x80e338c58470000304436409b01d2605600003023b576d23048b047000d2dc48bb08e000110021340580d81523e38c068309445654505b7974a41b0470ac2907c9280b20c00000c2ac1a8370566b8d88d13696ae709ab34b, 0xc04d016626a0e9c82201a00812a8597811160d290ac002955290a0140000e30602680b3135074ea9ca9e0440080d81523e034064a29ae5654528506c16e79b5879628e948c955b369cc04721e8111094e0acd2d8f0bb, 0xac5702b0002ee1582b0005f065ce0856000be03485000000d89cde50611e9d5397bea79634a49a73b94d047000ab53f4bc08e0001109a02c034180470a01102b2614fc0d8180000ac11c1809a02cc4d41d3a0bb4613d856, 0x5e00bc1b00006000e670220042680b01b02a47c8a80c04a70c1b27b11c9fa8ece79cd2f13e17c73088d0ea7149d2914b8566ae32c443640c70f01a3f88d495817890420f081b0000362680b115018e9c1a2f070818c280bd, 0x1f21200005b94aa49480100200026b82551216e52a23524a6d6b010a4aa414c1ce4f84326f9eb50a11c0003000733ac20220042680b01b02a47c7191504a11c1b58855b62a5e010090a282dca55aca4028ca46f80985801c, 0x4a268068160360547191f0440c0018369ae11e520105152f13884874e0d095863384d59743e806b1449400d0000c00180204a0884d0160360547191f06d35c06847948041454bc49c9c406357196221b20638780d09a009, 0x250041d78039812fcff36027c04d11be2a21280df9465d30511f810000be009b045ecb8d6988411ea7d253012f6659239d272ccbd1730f04873c098005f08ad61013578e580980006887538be88371447a14602000006002, 0x9a40303333b6724f9a492615806c000100040965e327006c1d90b236ae32d9d809aac4f80d80001b3480600204a041d3b5719618c048ac1f28b00800001a054fe4a296e00812cbc0180d07786304ed5ce13565d00d4520f9, 0x98009cad0227de449d0146120004080000360d00800204b2f19380360ec85903576acd9db05460440000800204b2f19380360ec859000d9a406dab367aacc60600ac0128b07c81b00006c0800204b2f19380360ec859180d, 0x600d81b0002ce0d81b0004d67701b0002ce0c0180002dc0c0180005940e81800052cdcc1092c04cd041100001c034778270207f6684cf018c8c00be37b0a58130210360000680c0040965e4d2020c9dd781b06803877ccf, 0x62c4513b299258030084cf9a0089f198b00483d9f81b3fa958b7be80ec3390803a1ecac4a6b858a00c41d0005c8131650ca0740000601001a03a67cd01de09c113e3316cfc0d9fd3f8ebc01cc097e2a47615a5bc81df7893, 0x4f002c05800020034074cf9a03bc138223fa030010b07b082d208d14ce9c161b162289d896036074fbc2c0f440811ca69cb7e706e2a16206c0000145129b134e135644a11c0000e01a3bc13bd806c2c133a411a282d382c3, 0x3621e674a6730e91f68280a006c0000d018f8d9181599e038083af007300ad0797dea4dd037c0360000800d01803877ccf9a07f41381b044cfc1b0263f002d1facf3560e8018ec14c0380000c1d2e6c60d5d074001732e5, 0x36cb416ccf52c084132931606381b04875f300ad3507de0b914abb740c4561914738c480d80001c030010487da4f89d14b7de95824000018008ee9167de8102384800134267cce94c0bc0e0360000380680c67ef8d91815, 0xac1743335c02e001498500181759c863646695b4a0e0cc001731a70c60002800c82309d073217041740005001881da23826a4c820905600003016ab107e29828382640c8d90b310a2000843626c3044280000200340600e, 0x6288c896299586d6e1682006613419800018009d314b1963e5e185d000031930a14ac2edf4c3c2740802b00031c06c06cd01587f267834020ebe6005e2b4d41b702e4520a95d92507cb0de3179228c244e021624a4dce017, 0x5dc1c839000eacf8472072000bb833066000f8033066000260390660000d80d9a02b2678340200300b8415d61582e90f066edd499bd3f005c0000c01b34056034082bae6781002c43d0239b2746f4882f11a299c00a76, 0x66099be1ee4544526782152c1e8ea0ae02c384fe00c672158843b50cc3182b0002ee198330003e1078330000201440680c004ff0ff31e468e09bc3a476ac80fa0cb2cc0e650bd709aaa42b0002ee134268003e0eae3c04d, 0x18c070bc8b009a0000d80d9a02b0fe4cf0680400b00c0040942881759e2c0688262f27507082115ca582b32341e220c5b6d1e4ed8188c018c842888fb6df280269b855005c000100360d006cd01581440bacf61234458179, 0x400d81702b5219eb2c640c8d90b4c02e0000d8340200340600204b33e681fc15805e6700394d294be39809ae91b60cb1100b55883f1d2e6c2b3ff64c05c000fb54615910856000edc3a90e21e1d9550f90ac00267028, 0x4e6381b0854b01e9b3964748aa1a20c01bf204b306a000034e101b9a133dab357020058063218c6cc6090ac356604dfacf5a209cc70364501e9b0367738e11d231263cd11b944c0321a40001002acb596330646c863181b, 0x99e040370911de0881386e000034e101b99e0414b02104c2c0c702d3f9340012e86ae05806025158608c09bf39a2dd2c07a37c5915406e0001a4069c20367f2684cf6acd5c0801601800812c63663048c11ab3026fd67979, 0xda00184874608b848c2da3f4be8ce074000b4462b0c15cc3cc53486244503a0002ee1cc3980032e824398002ce1b4368004d61b43680016e02d0587104d0b9fe2970a1294388002ce1c4388003368dc3880001a7080dcd0, 0xda2b0388037d03a47a45119c2843480014c3b03880002e1a40106a29a1b8069c20367f2684cf5d0d59ab80c04a2441a0ef04f0dc9886da83508388a61d81b4004ce94ca50388008280d038acf0da1ce0ec6e34c3343a4f7, 0xb433dcb5290e761c02ccc98026439800386ebcecb960db4a89c073000b290d86d0007e010bc60548fc3500001a05ce101b9a133c080695267f4fc021122f18d58e759e1a40000d02e7080dcd0004ba1ab3570d21a8a686e, 0x59c33867000ead920af5f09ac33867000b91658670ce00030aed5fe19c432337fe43c9213a8e3261d21bb7c70d8f506f3ecf70338000c2bb57fbfc2104749d46e928ffc453a6376f8ead1ea0ce789ec867000ebc019d9, 0x4502702000001a05ce101b99e04034ab15e21a81329316063800bc65a210184a28138004000b031c034e101b3f934267b57020030150e70f482c688014e0b0d8b1144eca6587b4752c1f574d11a201cc2d06799d298a6001, 0x160638200e71a282d382c362c4501507a4eca6587b4752ca4c0100141ec8d743566af0dd9114d0d20003502616133d7898e08039d589fc99d29a528362f8e603383470819c001670ce19c0026b5f07883380078cb4420309, 0x738c4a2601905ae100580001a05ce101b9a133cd5acf15819c00b236ae040059bf5261c4058000020340b9c203734267810562bc4350261606382002a0ce1a41a0ac082ebe603500ce0000681002e7080d86799ebc435026, 0x683bcfe827044f961b928002000338016460340b9c203734267b5702002c1a0ef3fa09c388220160000b9c26aed59b0067002c8c0681b9a133c08016004244561ab59e63805bc65a2085142930f21b8c094d4c01e9b3c81, 0x99e00652003020008128341de7f4070276ae709ab2e8044fa03c0f40170de289e02622848700b0000d0073566ae709f40025d0534942257e202c0001001a030010176ae7097401b99f340fe00141e02e674a694ae6026ba4, 0x20036c14cf3f929a6717c73005c0180209a19c238697e24a00b800020036c14cf3f929a6717c73005c26c510d2000060025d0148e5bf37de43c6e06700002c0180c408285f7ba66ae1340029307edf1c203c02e00006d82, 0x380000580db0529a673983f933c00ca40200300b847384fb41e37c04c2c01b01c05a0a19fba402e00005803b040400680c4ac1d8238261600d816ab167ef40238000061d92b00b01b60a67810018084352967a0cfc23800, 0x2133806ca6038244fe4a599e00c0602f06c6e9678b0612098bc8336f8084f72964544501410f43a1d860b237febad9305d0500006384764c2f814028000eddeaad85220a0238002ee0a0140007567c23b028000ac4de82f, 0x6b60a00000b0020400682d5620fc178a602b3ea7ccd07304a81a0ac0a205c000010200340600204b60a6700394d290058171580704882805a0fdcd8e905e0e8608cb4ac15805800640c8d90b3105e00005801b052900b8ac, 0x180a020baf9812fc2f15a522db81802d05a0000580c004220c5ba476c3005fa1048eee1141a40cc0b4001fe41cf999cb5b76a0a00000d9a005c05810018e60141ba1580718f35b122f9820baf980a300e0002f86e9cc384, 0x200b428362526ed4fc02106c1982084605a0017c841082000bb8410820017c1b2154104002ca06c0d80004faaa2ac07d430c2bb6a6acd0fe200a2ad75982b43f0c75fc0d8000910160040e4f93fc8390380d3f933c0b810, 0x5a2b0d5acf31c0d81f0e7082f18bc8405b2084c0a9334a1e92c16473816d48a929814b08e04808f151abb56142338168005cc6d42380031c17c73bc62f2100109a5082000fc1825262981b0000160040e4f941c034fe4cf, 0x5aa1e49f362158de01b4bb0a61054884805a000b3848090000b7048090001803930900017e13d0820014c05506c0d80016706c0d80016e06c0d8003007280d80000b0020540e4f941c81c069fc9a133c0b81002c03001025, 0x5269c161b162289d8964291586fc3c83000059c180300005b818030000c01b80300000340a9fc9a133c0b80b002040060020393e5039fe05abc4350265262c0c7040054f603d20b1a20c1380c7586c588a276532c3da3a96, 0x2e0400b00c04a2b0d5acf31c0f873a2878c5e420021206a4cd28a63021e92c1647383b82db12898c3c1b1143ba714a597e7e21c0208002ee0d81b0004444f01b0000160067d20701a7f2684cf02e041059f848234418026, 0x1600416cfa41c81c068153f804006362060104240262f2750350ff76a1981b4bf5164e9268300000080593e06c2f8a583600133c583d831cf1820021206a4c280480000541680b6c40c00113e0033e90720701a7f2684cf, 0x2e0400b00c06c2c1ec31131cf182022804240d4984114c2b0c087a738c4a2635b748081abc8170a0740b0000168390380c00424608828348220c5ba476c301083b80820000b810018098ea02115ca59fe088062db41b000, 0x9a00581a0ef3fa03813b57384d58110ec6c07f8498100000340accf02e02c008100180b650cfa3fc0c00b20b3f0af0172411a20983d270586c588a276532c3da3a967f822018b6d02c000058019f47f90720701b286684cf, 0x42b3c070271200d0fe03d0040959032364318e092966ad2f0223af9812fdd001089a0540004c4e6040002f91d6038002f91aa02c0000101605c0832060e06e7d4f92f8e600e03401ce11abb566c00040000b0200340accf, 0x9a002c5b8b03a82b877827120030224b775f3001885e2b4e81c60170000540080d99f340058b759e03877ccc1600988009407a14013834018ce51935d82281e5110604449c0b00001a3be6600199f340058b716009880094, 0x2a059ab9c26acba1b041229a05d4b4bc088ebe604bf74004228810000030010a686ed2d1a34486805c0001500203667cd00162dd6780e1df330580262002501e85004e0300b08802e088530986960580001602a00406ccf, 0x42b3c0703407a0300102502ada40b4496c80e94b4cb446a625d01500013131816000e6c060026ae709ab2e8824fa0a6c514e2285c481500003477ccc00333e6800b16e2c0131001280856780e04e2401a1fc07a00812850, 0x53d1e8160004680a90002a0017c91b02a0000080d99f3400583d998008128ef16e2c0130212002500800302ac8191b2164f18e5e2960200000681094d339cc00199f340058ef04e240fe03c94a00e660b716009880094, 0x186e707731202c06e5d01c52229c65cbb0400890501b0005ed251965d4c226634d99f340ff8b779a08800177040080001f0916080004ba1be7a5488239760700000c0040954c54252eaa00b81b0005dc0b8170006ca04017, 0x7b18d4b02104cc45141fc10a2c017810998032674a694a5f1cc01b452aecc0829049049bc1c535a6183181702e00006ca699ce60be1fc94a00667cd0016c8d9032107b18d4b02104cc45140b031cf602008505e0400107a, 0xc2bb57fa421f90e20916a03600190b2364004006cd00020f40600204ac9e5e017037205a225f79b215ab8766071345601700000812b2797805d90b200200041e96640721450bd07a432c0d80000203667cd0016c8d90321, 0x2f207042a915592ad9acd33949f93e2aea3c07000177038070001f079c0700000d3f805e5fcc0006c8d903210020f631ccf9a002e6631e6b6d100d8ac01c6fcc0acf5a25e4c71390f4a45ce44c0360016527803606c0004f, 0x77042c1680001a05e603af2b47f25fb23640c840083d8c604267cd00173300600204a2b0071bf302b3de32d12f237cc70850f4e7077450044c41f48293900b4001770520a4001b28180a40014f4a2088001fc9a133dda9bf, 0xf4e707731204481a50cfa8980c130029040c40148002ee0c01800032e81418000642c800800107a00a0910b828ee05382f00005c01b0701a7f25fcc075ec8d903210020f63181099f3400580c004d5c65b3903859816c12, 0x3f92fe603af646c819080107b18c084cf9a002c060027a0d5c65b397a4070b301c00005c01b0701b301d795a3f92fd91b206420041ec6302133e6800b9980300102505af34b335d05e2b0071bf302b3de32d12f26f8c7228, 0x110ed90846c14e4a1fa3eb036000a7991038000bb81b036000f848a03600190b2000203667cd00160f40bbaf98006c14c850380b40b80005a8a55dac322891d890a505a000510dd200638130b005a0000d82902e00d8380d, 0x333006ccf9a002c80026622715878ae7382c0c707a4523a80a83d7360404881701830538a4e036fa4c581c0000400083d99803667cd00164001331138ac3c5739c1606383d2291d4245ec0153f803001413036071f4a0f, 0x70481d072923680a4000100020f66600d99f3400590004cc44e2b0f15ce705818e0f48a47509102a05c0639b0388743b0c103800000ccc01b33e6800b200099889c561e2b9ce0b031c1e9148ea0200f40e2562deedc0e000, 0x400083d99803667cd00164001331138ac3c5739c1606383d2291d42440a817018569d00c1052875273e93169c40d81b0000066600d99f3400590004cc44e2b0f15ce705818e0f48a47501502e040fe03d01800e5f850, 0x2a05c0638c7d20c650cb78a0a3148a06087368d2a0705200006cc075e568fe4bf006006664cf9a002c0a8170200f4060910a0305c120741c2981429211062cda26404ca5810828001446880130380000681c75f3000d81b, 0x2eebe6001c00606c960ae0207f01e80204a780168df39a598a6a609020bc0002d5515081680029e95c168000364b00080d99f3400582801cb3c1f228625300571fc97e39c110461ff3307522931c1e8200ac75e5682f003, 0x2b47f25f81b2582b800ccc99f3400581502e0401e80c0040a0750ac01c8a56798e07c39c6e8ff78c08814b57384ba0df02f7120c1628290000c1f58a42500c410030000be4b003100048e238300000066600d99f34005815, 0x672d90010cb0364b05730f00203667cd0016ebc149c720ab45143125761c2603a02b417a6601507a291081666ed04a0a8231589822b82f0005e46f82014e080002a805ab381782d0005dc1782f0006ca0702f000036603af, 0x5e72c110000364b05730f00203667cd0016ebc149c720a5e401ccc02a040fe03d0040bc102102cced9e68ac6887364094d05e0000d92c15cc3c0080d99f34005baf05271c828103f80f4010cb05e37c1780001800dab888, 0x20edd11d4d81100bc180220002bced03000048e2182f0005e400ccc01b33e6800b02a040fe03d37c215b202d0000366001b2582b8fe4bf61e00667cd0016ebc149c720a089689c89980540b81c2b40401e80204a6b416820, 0x48c495d81d1badd1e90cb03a00006cc075e00667cd001639c482cf7400381400e0000066600d99f3400581502eebe6001c2b4178fe4bf0364b05730f0180a4e3abb20a1c1e32d168e8a189022940a459aca10260b4e101d, 0x440396881d4506b523824624aec3d0dd05072c522102ccf4065b646ed04a408231589822b803000b451424704a081e92a8a8350872028000034fe4bf98128148ca1044ebcad05e0364b00800107a030012d105a8a108247, 0x200f40600201c959930a190a536441cb8a30f85620f12304d7580e00000c00ccc01b33e6800b02a0401e80204af4065b647a521452271408a8c070000364b000ccc01b33e6800b02a05c081fc07a009d7803980178ad01c, 0x60000180199803667cd00160540b81007a0300100e42006de91e014e32e440f6408e2407000004039081c20060066600d99f340058150200f52b3261432205394d251134563b87363980d8000060066600d99f34005815, 0x29f401800002eb0010000040940600100760924119208d082a0501a881d070a6822d4cd235c122209190cb316990008000020340600204b3301eccf9a002c0801502e00c0710f43a1d860b575d0245c4aaa15828494451, 0x4c5e4199d46f8d44f71144540340000375f61ce180c0274aa9493801a039be09004cb445822873863989073228aec060000065502e05a3b2a900738b01c000579f101c00001abc05c1cc0680000270dd7cfea0aab806000, 0x5593325acb422a4d8aa9d3608578bc2d06025ecdc9015ee964973055de1ed941990360ee46a1403800134269a1c06c000b80ae05c0027da7b4fd529c39fc6c00a800006764e19380da0400000d31c39c2000d000b3c58309, 0x9e17204c04a0553704a0849f69ed3f54b4395650f3341f0020069aa07002a7ab1162ac658ea5b6414f01da793c94ba90a5ed8d43cab5292a2c881c0016329701d0002c57e2d4594b7d732dc5cab74262e44f09f552d0e, 0x114b402a7a53d6225401db15642c701d0000940a8424fb4f69faa5a1cab28781c0452d65a280044000212ac04b4f4cd53f0f8010030054f5622c558cb1d4b6c829e9e407654294956a01b1ca0520088005913d6a525581d, 0x38016c458ab18c4e984e502e002634b263607000278594248262e44fa09402006a7b4fd52d0ea1e0542524b4dc05d308220393595ea949e2076c658ab10016664b53d6a0d4f51702e000020154c29f69ed3f54b43e87006, 0x1a87f85328b8684108b383046002cc0b2044000010050184e80fba603e0016501d03a0000ed1fa3c35c0e800a3f4790c81d0000080080501805d3d2ad9780700004204a0100327d02eb2553ab8a7d43a7dcd354a986a0295, 0xb956ebae046000012af03882c0280c6c4d849d01f068d4c4f35504408c14ce305a0bc1805f28807c002e63620c00001c05338e7d28d9a737d5002f000b5172bc705a002c10289ae0a400005b0e2593d0280000080280c, 0x200700eaaf05338c1780a02830e7ca8d9a737d5000a00000c0105a3b20140637174806482342028edcd101400000c0e05a3b2278113710460640500a0000080280c0145387410d74c0d1a989e044c35dd00a0000289980a, 0x626a769cceca1934a6889903e0000100501835145cbc03200001b25b18a9589d3053a050000020064515da0b01a6382d1d900a0306f21e021622c501c03a07c050d45172f012b25b18a9589d3053a028000030b44515d9d9, 0x64a05552ab6a80028000030b47640c82256d2e411a7c9a53444c82d0009fa71a8250ac4e9ca9d04600001d41a84a941100000400c008050196200e58a0280940c8299c607d4131353b4e67628503e000008030b47665e2be, 0x1cada8e814000032c458a03e0001284254f4fc0800000200cecb7c04c2c0c700a5a20a86781f38604036d1da380b412b2502aa955b540014000008036f80985818e3b282d1439c058c488a2bb01407ce186da3b47016825, 0x1c08c00002006014050140440655205a3b2ad957cb90469f2694d17f04552e3850460000100300a0280a022032a902d1d938603a8e93856d2e411a7c9a5345fc1154b8e141680000600412b25028a96a053f02007ce1cfb, 0x3b2e60a197c7100c40001c9c60a417cfa9732b54aaa09be0bc000020060140501403208c1681c9c60301828250ac4e9ca9d06000001aa40b47665e2bea1934a68bf822a971c283000070e8e00e05a0000502d03808e8fd1e, 0x5e2c0c706d05c035d50300460013c2140600002626905e00001ac157d4e589a9d04600001d2ca5604c0a000004014050140320881182d0380a67183005e0c67c83351b34e6faa00140025ccad52aa826f83300000d5205a, 0x622b0c8a39c6240380000100670ccd4fba38ab27eab395e0b418a8054aaea60d3706600248a895149ee68831000a0140ccb05a000010010060140600a0289c50ea4e1e6259459d958a08e7181c56070e7dd1c05aab1be026, 0x740017316c074000bb83706e0017c1973880dc000af4fa0d81522e07492915b012f6c7687b04048c21891e806e0d80002a05c928bd86c32c0e81d00025aca41d0000d6d5d3e83600000cec80e6f80985818e0da0b914abb, 0x5c25da983b014000bb83b076000d91d70760000180100408c0280c01405138a1d49c3cc4b19a044a2c2d1d903870c19abd9faab25680ea3aad93e0159a5346571154b8191c28365d20dd8b83a06ad809f5460660017c03a, 0x132654035a8c4fc1e00015ebe0f31e7a820ec001770660cc001973fe0cc000b15f85741180000400c008050187642d00a02887538a4e5163cc4b02306738d5f31353b4e5504ada1934a689154b81906238531c0d84cb6d, 0x800000080200a03138a1d49c3cc4b00aa1d2160981b5d60841e03d000b292203c000b902601b036000008030046680550f00a0301b03b074d801e1196843a5db353076000010050189c50ea4e1e6a2ccd03c068cf6a703c, 0x37c0ec0000200202a8739f9400140627143a9387989651743c0690707ad5420826160f60681be07a00001368046df010840022f181e0c6672d242080015e044088005f82c4088110000467d4f92c6504f0b8a022000579f7]
private def sub_c_0_5 : List Nat := [0x7adf0480265a22c11439c31cc488a2bb1c8389bb841000da01184016ae3c1e80000202a8739f076a0e50cb09232be502910760000080200a03138a1d49c3cc0550ea1e03483b9f9a20cd4483b07acf8d58e959ed54738d0, 0x10a06e6b95905144814000450da011d41a84b38dc03d738c488a2bb1c8389bb8440000080080aa1c0141284254e0542b81fb1810c0000100402a87d0e00a030cd21d4e29395f0f362625950539046da01d92fa83509671b8, 0x5000000843978a0989b3065a0640550ea1e03483b9f046da01437c04210008bc60944bc4da8a9400e54d03c9be56408800a83509671b807a128000010040985818e62202a8750f01a41dcf819978cb1982820884bc4da8a, 0x1c4ddc1e8000040040550fa1c0169e29ea721001284254f6300a81f0800000080aa1d43e9e29e73e0669ace303870e7f4fd072ad55ed419be4bd4d031940100004f99f44c01c80000202a87d0e08210e5e2820234ea9ca9e, 0x564ad6928280000041404007a0667181c38602a7f039a1ce7e7e83b0632be502b25214b01d800a835095a8410000080080aa1c0141284254e041928154ee1800fd8c62608db403d6f8240132d11608a1ce18e6244515d8e4, 0x42f181e10207c00000d0ea1e03483b9f04c0bdd503b00000406d0fa1c87818b0959e39c680de0920c400001a1d43c0690773e0f9678bc71a0c400001015439cfd0f0501001e8199c6070e1cfe9fa104978310772be99ab3, 0x9400162ac49794b295a8257ec4c268000020f40c80aa1ce7c1884197812a7181c5033f425000978125413130940029652b57e1240000200a0310ea7149c0f879ca20820000100101543a8780d20ee7c0280c43a9c52703b, 0x94083250f8150000435052f02180000343e87539a74a78298005880c41880000202a8739f07a064254af58ab1026d2ca5738c2881c9ac70d5704a0012be502910a20000083d03202a8739f094b1426cbc9c607140cfd, 0xf49d94cb0f68e90d68b9fa8532c97a839a202d44a2f0fa15400002014014060400a6af8208000040280280c05012818854516b14208280000040505308743a960540332f0288540000040550e73f38e7981c0a33f540851, 0x73e0140619a43a9c52728b1e62581790958a1042ab1357d38c0e2b39fa1540000105caf287d0e046da0710550ad50664aa6507482582bf0aa000172bc1c89dc303770ac00000d0fa1c904689f804c82d382c362c4515e02e, 0x68e90d68b9f62610c0ab2d1a8cb271cf102e072999c39fd3f4982b505b3757602f02e0000100101543802cb197809553815b1807c0a8000040041400aa1f439208d13f009905a70586c588a2bc05c1e93b29961ed1d21ad1, 0x9343d208d13f009905a70586c588a07a4eca6587b47486b45cf95b49e134a4049000094083250ac0b40000105caf0e1cfe0b85506bb7503e000010010aa0a00550fa1c904689f804c82d382c362c4515e02e0f49d94cb0f, 0x2e000008170aa0a00550fa1c904689f804c82d382c362c4515e02e0f49d94cb0f68e90d68b9f046da07101f05a0665e02965acb017aec51412497d41a841580b80000202814017046da15e02e1c407c0e50e05a06671855, 0x660a08288e90814b0188150000040100a0a743a8781703e0140609602a0f820ac502a0017c94a03e0000080aa1ce7e878284167e15e02e482345688260f49c161b162289d94cb0f68e90c2a8170a6150218402b693d62148, 0xa1e05c0f81507a0465e0050182581f39f038ace7e81c0000080080aa1d43c0b81f02a0f40c84a73e0140632d658cc0748119c6070e1cfe9fa0e540caf940ac94852c0220000080201543a8781703e0140605302acb46a32c, 0xa1e05c0f8150940140601112c0f65e24e046874069074e31a81e02104c2c0c731103207271abe626110978d07b0e7c19a8916e6f81180000200c0550ea1e05c0f82305040011800162484140005f2488118000040040550e, 0x6870230000448a81c0000080b8960320000280195805c000114b805400005998044000053f8030000050032d0050000040040280c01543a8781703e0541e8190232f00e4e357cc4c11cd29a2a0c028000040040550e, 0x8610c001086c32042180002a0700d83e05a101c284100000d52040000b7c2604507c00002bc906e0000680c02a0700f0300460a416839512e141e837060000028019660f4000110061901c8000067641680000a00659029, 0x320541a09506e715878ee08210c1b800087214250510a8e0c2180002e1d82a00002e8742880002e43c2500008611022849095204268430000090704d00005c01519094000010174be12400017408114000174e211000002, 0x2a0714483d06e1341b0d00460b42b83970a0dc000030b415c0000106c0d8000570aaf3426856aac134000574b4f402505700014420bd00ab559e68560ae000011080ac000010171761540000202ea2c208002f22c1e3021, 0x9a1681b02d072e140400000343c2d000594b7c1903200001495842000045e58080000440291f00e0000ba4e00c000028010080100000400ca2c0400757cab6718040000040283d07a000210259653115383d0005e45800c, 0xb81341b05d0bc17c31d5609a0000119d0c6000013670be0000133b0bc0000189d0ba000013f60b800008bf80b6000018110ca0dc000190140300a81c78c5e4108370520f417cbc0081442200600eeaa42c6a0101081912f, 0xace0c310640100000bb9b0c8000028111e01880000214c1580000a0180dc1185a1ceb3c5e0637b0098ea04612016c0a862a8c1902b31a77231823000004d883200002218831000004d803180002efa02f0000222502e000, 0x540e02d0ae0dc21b855a26381b040450135ce2bb6244501b8000222642680002200c218430005dc218430007c1e53990860000c80a0180540402a120f60738370b6099678230b4084800bc0781342e0430ba17823041, 0x140891e07400002cc505e0001b82302a0701783e200e141402800000c14028000028060370b408c0c83002a0d81d0630bc10c1782178c11820cbc04a04192818030000088180300002185f7075182084300005d12843, 0x640000185f0be000588f10be000013a10ba000088b60b80000a8a41f24a01f41b0861182144d0860000b96f08c000013180860000113e07c000060370460540e02507a04192a894ee18017b87074dbc1f02f000be03b83e, 0x43001900002a0701281064ad000800002a0b41c82f000044880280000280c8300180dc118180500be5e0040a2110030418d410c1e032042638130b00300000e0150332f02205100d1a8193850084981a8420b81751485f, 0x1202b8132d16fe2c07018e05e08c084bc012020000090a2024000440320241d809000668020060124281c847078024001770780f0001b28060f0000174420e4004bc082018020093c00ca0155606a024000170044e81a800, 0x5dc12c0787f66cb80e62793a244d8e0fd62cc758cb4f070c3da387e5fb542a8d525fcb88358cf6749112150e01e000172bc05a15c0c04d050000018cf03000008af00120000c80a018054180080300d0de8280b6aece837c, 0x2a0701185a03690c0fc6a03c1341b00f70a0481834900c00008965060000013390240000100301e03c0016701e03c0016e01e03c002ca01e03c0004faab50c30aeda9ab34402d722e2b4fd19c1fc2ad7f8125985fc9917d, 0x4823440481f5a20983d2584e04bd6195b588c588a276532c3da3a4349e5200480005e0a01b808000028060085780b804828046018084bc00c00020806088145208d13f009905a70586c588a2bc05c1e93b29961ed1c04819, 0x320000babe0200000b80510203c0000100b184008000140194503d0180540e05a0120c497d41a84b38dc00f074b45142474b00415db9c228c4804800022e7408000022068078000140194503d0520300a81c4167e15e02e, 0xa18028000043860380480900001c0451da389f00480000c0200400000b33c0400000c01c0380000b340038000080200300000208dcf8040000280601500ca280405a0120040204100e4bc07ce3020c4c2981900200008a83, 0x940a0140000300a01502800002cc602a000029b60280000300c0180000300464a0400a01000000d52814000016638100000380201401e0000480a01c0380004101c0427180e00005d5680e00001c0200801402800003, 0x5a0000101722c0ac000170b00a4000030500a00030148e33c4fa2e6244501400029e6301280029e08c11800594918118000042a40f8000043340f0000220ac0e00000a3bc0d80000815c0d0000080b40c80002803a5e015, 0x6c0001785476e0c4000174ac0bc000175d60a400005004120140000223a8128000340040c804080b45c281c0acf8c0f01f0460959a0280520ac16c4905e070000026c20bc0000305a0b4000af05a0b4002fc162b716e8ed, 0x738100121c578c084bc81b01a0cd4981c04a0a03201204630423031024000030040320a968a29586aec8a3127381000d8290240c5f483606eeddf3038074ed409000004d6c1d00002e0090183800005c0124c06e0000bb26, 0x52c1906082386b134c684904909c12824000009ae02500005c0136a0480002626a046000010500380000a81a0320441fb850220000891a022000bb81b036000f830c036000038040100180080e0320a968a29586aec8a312, 0x380000282700a0000182c036000020070100540081201a0cc2007a48e639142cf16006cd582615c084802960221900e0560480942305405608e09c490920440000401c0642002d1820ac1280002a0200701900201013021, 0x46aa811800006b481100002a0200e0010080500700c032aa692ad128ef1877021738df1498290440bc1b0237d20840001726e08c0001501005007006020df14987521d15c5382200053d2282100000c0981300005002022, 0x200bc1890e04e0a20b027000008d2028000b98cf027000b9136025000009300240016690b022000008b3021000054040010380100301401cb45ce37c526aa4a3d25027488108228ae4a45402305e1188701300003007014, 0x486d14801603a014000090446b80b4fa02c000012610440000380802a03c060090200380a00602403419b7c12009949bc65a20147739c61e71409cba04011ce58a4042088e682404a29c13aaa0461162a00600005007007, 0x5c6981b00005c6c81600005ca701300005cab012000020038051580d00683308c0c4088000a4fd00300000e010040150200300781903403419812022df04801b00c09949bc600a2c07718e61e71409cba04072c109cd, 0x100cc02834158018088125544a004805000020038100120280283401a0cc560061483e41f1421f61a02c832026eb4393b41190fc04800b303580980001001c0500900a2b01a00d0661281c83502404ddb85502c06dd6812, 0x30010000055780580000505c04c000090080040284e0020000980901ac5804800024b0c098000120140500d0249c0090000220980900000a7e00880000a9040680000a82c0500000a3440480001a0140280002005007007, 0x59c04008000b987d0080000140380801601c0000902a0214b00900004c0680968e0240001361e04c0001800a04d4c81300004c0b07a026000048054ec060000092280240000a5a20280001102a0214981100004c0b004, 0x11921b1c60260000481106c02e1b00b00005c5080b00005c7a0080000380a01c00a0280600702202408064010aa8031f90160d18300d0260180000246804c00002126034000023ba02c0001c00a040088081484a20a008, 0x48030300041140700200002408807002010090197def90018370c6034070000060380180015e5ac070000280380901000e04404806060020058750271441b82401b18801002000009ae80200005c09813000cf009813, 0x70a008000050680140000200801c0c81a6da0140000202aac40100001e004020120320440600a0120140380205e150158060bcf40018347da0341a83701c0080016701c0380016e757010070002ce018030004d6be0fb006, 0xc05001004014023bc0020000300900a01c040050000180280b01400001001008178030000060e0018000040100080300cee40180000a0240381103c0180000501201c0881f006000010120060080000500e0640101a]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 3067 85 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
