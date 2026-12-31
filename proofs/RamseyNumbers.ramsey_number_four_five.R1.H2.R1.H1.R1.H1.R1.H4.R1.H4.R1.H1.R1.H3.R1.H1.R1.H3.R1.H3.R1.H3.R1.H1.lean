import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 105120) = true := by decide
private def ptags_0 : List Nat := [0x1b063000470630002706301797423, 0xc02b28b1c00f18b1000f18b00076663, 0x1400f48b1c01b28b0c03928b0c03528b, 0x5d6710005d4710005947101403948b, 0x5de710005dc710005da710005d8710, 0x5a471000564710005e2710005e0710, 0x568710005a671000526710005e4710, 0x51a810004da810005d6810005d4810, 0x5dc810005da8100059a8100055a810, 0x5a481000564810005e2810005de810, 0x568810005a681000526810005e4810, 0x5da910004da910004d8910005d4910, 0x5e4910005a491000564910005e2910, 0x596a1000568910005a691000526910, 0x568a10005a6a1000526a1000564a10, 0x5a6b1000526b1000564b100055eb10, 0x5a0c1000520c10004e0c1000568b10, 0x55cd1000568c10005a6c1000526c10, 0x526d1000564d10005ded10005dcd10, 0x5e0e1000560e1000568d10005a6d10, 0x5a4f1000568e10005a6e1000526e10, 0x56501000568f10005a6f1000526f10, 0x59461800569010005a701000527010, 0x458618005566180049661800456618, 0x55a6180051a6180045a61800558618, 0x45e6180059c6180045c6180059a618, 0x520618004606180059e6180049e618, 0x5e4618005a461800564618005e2618, 0x51481800568618005a661800526618, 0x45a81800458818005d681800456818, 0x4de8180045e8180045c818005da818, 0x5a481800564818005e281800460818, 0x568818005a681800526818005e4818, 0x4da9180045a9180045891800514918, 0x45e9180051c9180049c9180045c918, 0x564918005e2918004e091800460918, 0x5a691800526918005e4918005a4918, 0x564a18004d8a1800516a1800568918, 0x568a18005a6a1800526a18005a4a18, 0x5e4b18005a4b1800564b18004deb18, 0x460c1800568b18005a6b1800526b18, 0x5a0c1800560c1800520c18004e0c18, 0x526c18005e4c18005a4c1800564c18, 0x45ed180055cd1800568c18005a6c18, 0x564d180059ed180051ed18004ded18, 0x5a6d1800526d18005e4d18005a4d18, 0x564e18005a0e1800460e1800568d18, 0x568e18005a6e1800526e18005a4e18, 0x5a6f1800526f18005a4f1800564f18, 0x527018005a50180056501800568f18, 0x4565200059452000569018005a7018, 0x4da5200045a5200051852000458520, 0x59e5200045e5200045c5200055a520, 0x5a452000564520005e252000460520, 0x568520005a652000526520005e4520, 0x458720005967200049672000494720, 0x45a720005987200051872000498720, 0x45e7200045c7200051a720004da720, 0x5a472000564720005e27200049e720, 0x568720005a672000526720005e4720, 0x45a920004589200049692000456920, 0x5e2920004609200045e9200045c920, 0x5a6920005e4920005a492000564920, 0x526a20005a4a2000564a2000568920, 0x4deb200045eb2000568a20005a6a20, 0x5a6b2000526b20005a4b2000564b20, 0x526c20005a4c2000460c2000568b20, 0x49cd200045cd2000568c20005a6c20, 0x4ded200049ed200045ed200055cd20, 0x5a6d2000526d20005a4d2000564d20, 0x5a4e2000564e2000460e2000568d20, 0x564f2000568e20005a6e2000526e20, 0x568f20005a6f2000526f20005a4f20, 0x5a702000527020005a502000565020, 0x596628005566280045662800569020, 0x45e6280045c6280045a62800458628, 0x5a462800564628005e262800460628, 0x568628005a662800526628005e4628, 0x556828004568280059482800554828, 0x45c8280045a8280045882800596828, 0x5e2828004608280059e8280045e828, 0x526828005e4828005a482800564828, 0x5a6a2800564a2800568828005a6828, 0x568b28005a6b280059eb2800568a28, 0x568c28005a6c28005a4c2800460c28, 0x5a6d2800564d280045ed280045cd28, 0x526f28005a6e2800460e2800568d28, 0x569028005a702800565028005a6f28, 0x556730005d47300059473000554730, 0x45a730005987300055873000458730, 0x45e7300045c7300059a7300055a730, 0x5e273000460730005de7300055e730, 0x526730005e4730005a473000564730, 0x556a3000516a3000568730005a6730, 0x558a30004d8a30005d6a3000596a30, 0x45eb3000568a30005a6a3000598a30, 0x5a6b30005e4b3000564b30005e2b30, 0x5e2c30005a0c3000460c3000568b30, 0x45cd30005a6c30005e4c30005a4c30, 0x4ded300045ed300059cd300055cd30, 0x5a6d30005e4d30005a4d30005e2d30, 0x568e30005e2e3000460e3000568d30, 0x5e3030005a6f30005a4f30005e2f30, 0x5d6a3800569030005a7030005a5030, 0x5e2b38005deb38004deb38005e4a38, 0x460c3800568b38005a6b38005e4b38, 0x5a6c38005e4c38005a4c38005e2c38, 0x45ed38005dcd380045cd3800568c38, 0x5ded380059ed380055ed380051ed38, 0x568d38005a6d38005e4d38005e2d38, 0x5e4e3800564e38005e2e3800460e38, 0x564f38005e2f3800568e38005a6e38, 0x5e303800568f38005a6f38005e4f38, 0x5d6a4000556a40005e5038005a5038, 0x55eb4000568a40005e4a4000558a40, 0x5e2c4000460c40005e4b40005e2b40, 0x59ed400045ed40004dcd400045cd40, 0x5e2e4000460e40005e4d40005e2d40, 0x5e3040005e4f40005e2f40005e4e40, 0x5e4b48005e2b48005e4a48005d6a48, 0x45ed480045cd48005e2c4800460c48, 0x5e2e4800460e48005e4d48005e2d48, 0x5e2f48005e4e48005a4e4800564e48, 0x564b50005e2b50005e3048005e4f48, 0x568b5000526b50005e4b50005a4b50, 0x5e4c50005a4c5000564c50005e2c50, 0x5e2f5800568c50005a6c5000526c50, 0x526f58005e4f58005a4f5800564f58, 0x565060005e306000568f58005a6f58, 0x569060005a706000527060005a5060, 0x5e4e68005a4e6800564e68005e2e68, 0x5e2f6800568e68005a6e6800526e68, 0x526f68005e4f68005a4f6800564f68, 0x565070005e307000568f68005a6f68, 0x5a707000527070005e5070005a5070, 0xa106201091062010890620100569070, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b14620109146201, 0xb4462010ac462010a44620109c46201, 0xa9882010a1882010998820109188201, 0xbd082010bcc82010b9882010b188201, 0x9c4a2010944a2010bd882010bd48201, 0xbd0a2010b44a2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd4c2010b44c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd8c201, 0xbcc83010bdaa2010b5622010b522201, 0xbd883010bd483010b5483010bd08301, 0xa1ca301099ca301091ca301089ca301, 0xbcca3010b9ca3010b1ca3010a9ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010b44e3010ac4e30109c4e301, 0xbd4e3010bd0e3010bcce3010a48e301, 0xace23010a4a230109ca23010bd8e301, 0xbda83010bd663010b5623010b522301, 0xa20c40109a0c4010920c4010bdaa301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd4c4010bd0c4010bccc401, 0xbcd04010acd04010a49040109c90401, 0xbd904010bd504010b5504010bd10401, 0xbdaa4010bda84010bd664010ace2401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010bd4e5010bd0e5010bcce501, 0xa49250109c925010b45250109452501, 0xbd525010bd125010bcd25010acd2501, 0xace25010a4a250109ca25010bd92501, 0xbda85010bd665010b5625010b522501, 0xa25060109a50601092506010bdaa501, 0x9c906010ba506010b2506010aa50601, 0xb5506010b5106010acd06010a490601, 0xb4526010ac52601094526010bd90601, 0xbcd26010acd26010a49260109c92601, 0xbd526010b5526010bd126010b512601, 0xace26010a4a260109ca26010bd92601, 0xbda86010bd666010b5626010b522601, 0xa25070109a50701092507010bdaa601, 0x9c907010ba507010b2507010aa50701, 0xb5107010bcd07010acd07010a490701, 0xbd907010bd507010b5507010bd10701, 0xb5127010acd27010a49270109c92701, 0xa4a270109ca27010bd927010b552701, 0xbd667010b5627010b5227010ace2701, 0xa49280109c928010bdaa7010bda8701, 0xbd128010b5128010bcd28010acd2801, 0xace28010a4a280109ca28010b552801, 0xbda88010bd668010b5628010b522801, 0xace29010a4a290109ca29010bdaa801, 0xbda89010bd669010b5629010b522901, 0x7a883110728831106a883110bdaa901, 0x72c831106ac8311062c831108288311, 0x834831107b0831106b08311082c8311, 0x72ca31106aca31107a8a311083c8311, 0x8354311083ca3110730a311082ca311, 0x8b9431107b943110935431108b54311, 0x9414311093d4311083d431109394311, 0xab163110731631106b163110b414311, 0x8b963110b35631108b5631108356311, 0xac1a3110941a3110935831109416311, 0x6acc41107a8c4110728c41106a8c411, 0x8354411083cc41107b0c41106b0c411, 0x83d44110b3944110ab9441109354411, 0x6b164110b4144110b3d44110abd4411, 0xb356411083564110b3164110ab16411, 0xab9841107b98411094164110b396411, 0x6b165110ac14511083d451109354511, 0x7b98511083565110931651107316511, 0x9354611083546110bc1e5110941a511, 0xac1461109414611083d461109394611, 0x9416611083566110931661106b16611, 0x941a611093d86110935861109c56611, 0xbb9441907b944190bb544190941e611, 0xbb164190731641906b164190bbd4419, 0xbb584190bc164190bb9641908356419, 0xbbdc4190bc1a4190bbd84190bb98419, 0x7b94519082ce51906a8e5190bc1e419, 0xbb985190bb585190bc1651908356519, 0x83547190bc1e5190bc1a5190bbd8519, 0xb39471907b947190935471908b54719, 0x731671906b167190ac147190b3d4719, 0xb396719083567190b3167190ab16719, 0x62d062107b987190b3587190ab58719, 0x7b106210731062106b10621082d0621, 0x83566210bb166210731662108350621, 0xbc1a6210bb986210bb586210bb96621, 0x7b9882108356821073168210bc1e621, 0x62d272906a927290abdc8210abd8821, 0x7b1272906b12729082d272906ad2729, 0xb3549290835492906b1672908352729, 0x731692906b169290b4149290ac14929, 0x7b98929083569290b31692909b16929, 0x72d283106ad2831062d283106a92831, 0x7b128310731283106b12831082d2831, 0x9354831083d283107b9283108352831, 0x83d49310941e831093d883109416831, 0x83569310b3169310731693106b16931, 0xa3989310b3589310a35893109358931, 0x62d283907a928390729283906a92839, 0x6b12839082d2839072d283906ad2839, 0x7b928390835283907b1283907312839, 0xa3dc8390a3d883908356839083d2839, 0x731693906b1693907b949390b354939, 0xab56939083569390b3169390ab16939, 0x83d4941083549410b3589390b416939, 0xb356941083569410731694106b16941, 0x7b989410b3589410ab589410ab96941, 0xb3d89410abd89410b3989410ab98941, 0x531820004b182000431820003b182, 0x439820006b182000631820005b182, 0x639820005b982000539820004b982, 0x3aa020006e1820006d9820006c982, 0x5aa0200052a020004aa0200042a02, 0x4ba0200043a020006aa0200062a02, 0x6d2020006ca0200063a020005ba02, 0x4b282000432820003b2820006e202, 0x6b282000632820005b28200053282, 0x5ba8200053a820004ba8200043a82, 0x6e2820006da820006ca8200063a82, 0x4c3820006e3020006cb0200053b02, 0x65b82000653820005cb8200054382, 0x5190a0004990a0004190a0003990a, 0x4210a0006990a0006190a0005990a, 0x6210a0005a10a0005210a0004a10a, 0x5390a0004b90a0004390a0006a10a, 0x5410a0004c10a0006390a0005b90a, 0x6d90a0006d10a0006c90a0005c90a, 0x5b18a0005318a0004b18a0004318a, 0x4b98a0004398a0006b18a0006318a, 0x4c18a0006398a0005b98a0005398a, 0x63a0a0005ba0a00053a0a0004ba0a, 0x6ca0a0005ca0a0005420a0004c20a, 0x4c30a0006e20a0006da0a0006d20a, 0x6d30a0006cb0a0005cb0a0005430a, 0x5438a0004c38a0006e30a0006db0a, 0x6dc8a00065b8a0006538a0005cb8a, 0x541920004c1920006e58a0006e50a, 0x6d9920006d192000651920006c992, 0x5aa1200052a1200042a120006e192, 0x542120004c2120006aa1200062a12, 0x6da120006d212000652120006ca12, 0x6ca92000542920004c2920006e212, 0x543920006da920006d29200065292, 0x6e5120006dc9200065b9200065392, 0x6d31a0005431a0004c31a0006e592, 0x5439a0004c39a0006e31a0006db1a, 0x6dc9a00065b9a0006539a0005cb9a, 0x4c2a200043aa20006e59a0006e51a, 0x6d2a2000652a20006caa2000542a2, 0x5cba2000543a20006e2a20006daa2, 0x6e5220006dca200065ba2000653a2, 0x6cb2a0005432a0004c32a0006e5a2, 0x543aa0006e32a0006db2a0006d32a, 0x6dcaa00065baa000653aa0005cbaa, 0x6e5320006dcb20006e5aa0006e52a, 0x240000000c000000040006e5b2, 0x54000000440000003c00000034, 0x7c0000006c000000640000005c, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x174000001640000014c00000144, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x574000005640000055400000334, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x894000007bc000007ac00000794, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a6400000a54, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0400000ef400000e64, 0xf7c00000f6400000f4c00000f34, 0xfd400000fcc00000fac00000f9c, 0x10240000101400000ffc00000ff4, 0x105c00001054000010440000102c, 0x110400001084000010740000106c, 0x113c000011340000112c00001114, 0x11840000116c000011540000114c, 0x11c4000011b40000119c00001194, 0x123c00001224000011dc000011d4, 0x1554000015440000132400001244, 0x16740000166c000016640000155c, 0x16ac0000169c0000168c00001684, 0x16ec000016e4000016d4000016bc, 0x17140000170c00001704000016fc, 0x18840000177c0000177400001764, 0x18bc000018ac000018a400001894, 0x19a40000199c0000199400001984, 0x19f4000019e4000019d4000019bc, 0x1a1c00001a1400001a04000019fc, 0x1bc400001bb400001ba400001a2c, 0x1c1c00001c0c00001bf400001bdc, 0x1cd400001ccc00001cc400001cbc, 0x1d2c00001d1c00001d0400001cec, 0x1ddc00001dd400001dcc00001dc4, 0x1dfc00001df400001dec00001de4, 0x1e2400001e1400001e0c00001e04]
private def c_0_0 : List Nat := [0x1592554e49c73a2b2ce99c527a704a094538800564937272b28009552e6b200093487a5c8009732ea69ce59db586b156395405a5500098f2a9192230db2a80028a58e512b18001d4359455620012e65503111e3e111d61, 0xace000a514553759c004c49d3598004c29c6bb5751479c93a4004ba44930a71aed0fc0a513ce40012e81394547538c004ba0505191dcc20012ea5dcb94a32f25ecbe97f30a60cbf00134e6a2519aa944004aa9cd39e714e2, 0x290a711c0009540a8162489ce002554e72928e01582a4928e0004aa53a8eca402b47139c004aa9c539a73cbfacc8deb44e60012aab42e85d55a4a323bad00001402b48d5a4005675d2514a329ead00025556747409c16247, 0x8e1732e804c098004aa470ba9748265cd39d150841049a0188009553891426704e05915828108ba41300049492e69ce59da0c40b02658e058004aa0fe8ad3502710091d7482c9c4002554e29ccb9973a385d539d1c94a, 0x48e0d65700004d2aa5acee4a33bc18a389652d1258009612c659a3800087a55cac95f2b8188009548e018826496b9eb4a2c10020d330260012a9258314700a9148821069a5258009540c51c22a49291c142e61040ad14a4b, 0x94f2a2538009db29a778009db3bd7a8321f224110ced0000cc7d0914453bc000341f624911ced00009925ce294b2fa51ce593d282730009555925dcbd9793940002693b27d28ca194b28e7100095d3d6578005dcbbe76a46, 0x58c91400245ad68f5221334a4060b8ade488000198325e4bd44783444f5ac0001648a8f89a2522e405d6f24500159013562ac72a0b801954e948a24a9ad00cc0b032570a6099d6a000a655c934ad0001192230db2a0004a6, 0x9f53ee7e4fd9fc91122d632e15aab12a7a012a014cff48800013564ac75aa54019ad4000768d65155a8000341f72a122800ac93be53d6a0692a0750d64ae1b52226e95294922a440009140b03204e05d62a450000cc14018, 0x98e002b24aa04c92e774f09e33ca79cf495f5952249d99939666cc099d30667cc39a131268cd248aa4819a44000a495813452400263a3b4864d12280095409ab224b9dd3c278cf29e73d257d659cd3be7b4f79f12fa72cf9, 0x28896268cd10009306d8da507344004aa02c924164d00012a92324705533c0002699c3ed420d75425109927399c002b2026ac558d421701aea9d5094499c0025549d47e91666800ac83e87ca841d43ec6ca8a9980025321f, 0x4b29346d4d100159013562ac6a10b80d854ea64a24ce00009a55564acb399224c748e91925cee9e13c6794f39e92bc7d4cc5e00d41b2221293365f4e599d3447dd6299a0025502602c91d420d75100716228799f3417587e, 0x95ebc9788f91200dd10cce0012a92256599b33a4ea3f5253340056495409a66af25e292e774f09e33ca79cf495f5967324498e3e5238374422540b24606b2fa72cce1f6a11410d851206d432c399e0ad7607e28934667000, 0x9548fd1406e95e00255244450998198164580c84a2f049c002b202695492e775659e13c6794f39e92be7324448d31e66a2599c3e848a2206cbc07c89049c91000026ac92a9224cd44b596734c748e92e774f09e33ca79cf4, 0x5e2bb9574cd55e1bd34cce00009a554b548889018a3849cbb9572ef55e9a51509406a8a52700095409a66cb54480c51c0934d01b84aaaf55e00133a66127334000269552d5222240628e1270914d48b04803355f2bd27000, 0x4a53b6534e5000aed5d13699c00153a7349cbc400244ac83e127000954911272f25e333a72a674542401ba2b488002554ce49cbc5792449a425523a2b06f394004aa5e4bc419095457348004aa04d2d5222240628e1272b0, 0x9465d2240da5c12bcf70012ea5ca2493727128a9a5368de624bf93f286514a394b33a72ce69df3da778002e45cd6f4f60012e91bcc497ea6d4d24357caf49b1385748e94403250a060b9ade9de0000b97148539800285, 0x484af27c4a248c91e7c8700fc87c6ba7128a0b164aec0340ad644f60012e9239345424cd504b94a295d2d8ea0de1c90fa4c4b035c6d1364e29c0164f90012ea5ca2493727128c9f94290a5156b58409c142ed0fc0a513cf8, 0x1b2361442841af3ec0014704eb3d678009ed3bd28cba44891923a2d47e1b4b84f74c8b796e0d9036068baa3b49498c6c2841aea201b8f9564b103982c054aaa7d0009df2ea5ca24937271289352693d950a3b2673de4fca1, 0x50835e7b0005e4a88138285da1f8a382944f3f400033064bc97a88f06888d790009748e92113853a3606ba849f80016f2dc2eb3ec004ef4a32e8b84bf9eeb796e4c59f60600dcc64dcb3d242cf0012e91da4a59ea8937032, 0x4ff3f4004ba9729467d0ea1b2a287c0fb55d3e8002519752e51249b93927e50ca2574aed1fcfc9fa8ec9b8d8538a106bcfa0013be5d4b944926e4e2519ed2a67d2cf93f2855daba94528e52cfb1d529e7e4fd4764dc6c29c, 0x9ed3bd28cba9f52fe7b8d99fca8a7f8d7504a106c0fa5123b077cc659131523247054aa56480d0388c2800009f52fe5d29e5383609ba83508aa0780eb593318a44c5472918154ff000364a3cfd53c360a32809fc0006b945, 0x2e6a11610f99f000277cba9728924dc9c4a33da801352693dd1da9d53d27e509339449095e4f848f3e40e0700fc87c6ba7128a52964acd2e73d8004ba9cd3e27c0009df2e91250045a9ba614e35daba83f14705289e80000, 0xfd588004ef26b3da7babe266a7e5d23a53caf522a241b09c8a31499f05c56156b48c91e804f80005c4bb2c95900b00dcf950eb509b0365474000003506eb867c8009df3d89acf757c4cd4f0d84e451a5d4b94a2a3d440ea, 0x48728a51ca594f3915156b0673f1580ea1f0a2a4d8009ed3be5d4b944926e4e25126b3de4fca148aaf95eca29464ce52a3a9f12990fd6bac4a3cb9ac298538d7687e05289e7c0002672e9121712ecb0930cc29c61cd76a5a, 0x1b03e944aa61d806c15ac85ac0024dcef9f09b86caa24a32e91249c2e12fd67ca898a0d2630174940cc0c2d659e0024dcef9f09b86caa29ed2e9122bb4873f17949c0013be7c4a99ed2ea5ca2493727128cf793f2851fabb, 0x9553524e00004d36e4d80048823d6b0009df3e24dacf9fc51d16cc29c6bb5678009f13da77cba4dcb3d1da311b0b3c002519f12e967a3f2e091d2349b9de9b86caa29ecb593928405635c7ca3a51007075add59006d67800, 0x9c8002552479c60025524748cb5d6c01a5ae002552469b800167d659af2766c9320db36913cdb0013740ccda000912b24dc9b200167d6593a5c24dc9c97335a614d49b135c00244ac935e6a00004d3666100095536a5c800, 0x2e68b671a805dabb0764e758d3d87d2a25000025522d47e91d39aeb2e00b16b8169df39112ad90fe3ad10cf6001592778ea2e09ce778004a2b5e722d91d63b5420d81d8a247d2735444ca7eaa19de0025524748c0680dada, 0x54637041aa04b05267c0005aeb6475cef0009cd679324ae5c16ba802e68b671cdc5b6b680e0eb03405a7ba8450493d1827f5873bcbb03606a89544aa456a1fc6d884550961360724fe0000b4f60573dc004aa4913d800273, 0xac4b083786e582af83817326495eb50005449ba76d62000bb1724dc9c60d579ae206e0ac0b4fd001595272d64e6b3e6dc9d9b89fc991705ae5cd168ec508a0d284ef1d73900d0164625d67c2c499f34175a7f0000dc1aa88, 0x9d80c64d4e19d73aab84e89c200270d63ade23d39a572895c00049a9c23e2b78000dc1bd5656e000a896106f0dcb043817326495eb68009548ad214afad8002b5080ad95a80007fad6bb44082944f5b0002ed5d4512b5800, 0x2cb700e4ea0012a923a460548fe69ce8944896709445d220015a2c9d40025524748d289144e128e511732e70553a00028a4ae204492a29c2002b2c9e9412883f1444af288002519a72c018ce12641b52bcd30012c269ce0, 0x48d3a974ae85d6b2c1601a02cb740dae80012a974cea47f34d23ce8944896709445d01fc1622b5d0002554ea47f34e75ce844b384409445d2ba04007f4daba4004aa48e91966acb0353ac004aa48e918154ea5d8b341581a, 0x12a8492284ce99a6903302c8b0190945e1348004aa4549a533a240620dd2422b06a242b556c9615b4402e85d0002b2090ad41feb756b5daac5740811d45c12ca4d1faa0a68a9f4b0ba4392e8000b05601385d200255247, 0x96a0025556448e9612bd6e47f2c0b80ea499345572af5403689b2765600006d9374e4abc0056e57e1cd5203512aac57289155c000135649543e1258ea96a890188d647095e692ee55cbbe66aaf4d28a8378355608a44a24b, 0x5624da75000ac895c7525b4d29406dcd22e09d4389375813a0004af57caf09bcd20012a912031960b5d1fcaf57c5cab725f560002555644495ad760314529a1330814ae89d2c02956096d164b51d53912ea5d000931280db, 0x580ba439a5955c0025556e53e91d232bf55c965269381b8a901aab152d3b157000124245532e50de24116a4f1f73b000564954892b5a575603a923a469d15b91fa2d2e13a83927555d34675000582b013c2a60e63e84a259, 0x54abcc7c09149f3a916d702e2a16b880043e8b4379335595c0000eb1aea167500006a25171ab00012a923a464495ad584ea55c8b2b728606a0d971aae0012a923a4603406d6656e0015925529f4ae3aab723f2e0ab8392c1, 0x2664e12923c52805c1bac5ae2000390715575c0004aaac89751256b5d82052ba2705291923aae4569a92d2b0ae20dd622e303407048ad159cb647524fae035c762945063715700045b5c037973528ba6b8000ac8bc172ac5, 0x96c8d86c0db4e84d121cb19668d8004aa04c8a25c2240635c4190335e0b1552a4996e0700bcb65b094899aba9632cd6c000954099144b84495ac18aee96f2d958d71ae4a152e1335792c659d7100005cb92ceae4001562ab, 0x4568d9532e55c60c849d71562a849a5724a48d8000269548ad33d704512e11256b0622516c2a153e9540ba524b88d9772b15a32dc9a4b65589c9558db2ec8b96601b4872c659a36001590134aa53ea84190335e0a625b8f8, 0x663e25b0164648e00baba4e88d8002a45c61cc19aa502c0cab880004d2aab2224062bb958cb796c8e15e07354825562af39cc3e13a2325b0000372524ce4d499873542af49a27400024c4a2e34b800255267ae08a11256b, 0x458bc16c2a45de1cc38cb75792da584b19668d80056404d2a9120311262556c2ee58aa957987196e3e25b232470aee732745b0002b883312ab95780009555901322897099d12031ae08d92e2d8ae2255782e558aa9579cb7, 0x6297557091124a996306f47f2c16c2a856733d762a92893852c9702709d54acd14ba000130722ea98929a4c2e1345399445b00015156d0de1b95f2ae0001fd1b2e199e974004aa04cbb1120314baab9142679700a51b26a, 0x4d299d1224606abcd2e88055c244492950de1b95ba5d0012a934a67100bcd25a240628fe582d84ae96577970106bc151ac05d24d94aa950001c841aa85e0001262589a2bbc000262884c939ad80012a8132f34969a533a24, 0x4d592550f89dc35948a519768925e49f9e12f6534a79e32f90fcf29813ce60cf49873d6624a948aa48198d600009ab24aaaca3e2b7ce01d52952bca31ad2ee5e4bd97d27e50c9f0015906b0f81f636548a910012a97422a, 0x4ea0325380046488c384b100009c40aed95200111ca158409c14aed94e0000c8174c928400268128245490805bf27c002684d420d490005e6bd44a2910012a9742694ce8912ed6a1223597aa5d0000d0492274463586b000, 0x49e9352d0dc97a00013144ad6bb0164bc000951512c20df2cc381734c72ec002c15d25c5444b30000680e2d3952002552674d327d34094122a4525a2b94f2a6b12c20df2c43801902e9c9602884bcb7969ae90303bd2a243, 0x4d29a148a4b4568a93389294ea48402a2584b7e5d86f9621c01a81c4f09196a8191d8b713c8ef93e001532e50de0b1512ec10329c004aa4d29a148a4b4568a933a241222524fca748d2a52a4bb9792f440aed5d80b24f800, 0x12aa492e80095489134a2a5d097515a6852292e4fa959789665ea4b0012a934ae84ba9a148a4b93e88d15a2a4cea48402df1ac9181aca99f2a8d4aa544c60b0392c99665cd4a800954b096fca106a9196f800954ba12ec9f, 0x49cb5939a5759eb624ea7f0009fd53a5d9b733e6e2e25d60d6682f406c9fc002a759eb1e7ea5dacb35e4ecd92641b66d2274ba0017224b4ba24d14a6806a2554aaf506c974004aa492a54004aa4528a4002e4496bb179ae2, 0x496359702e0000939724f7038b796e01a1dc8a5198830688b1610185d00025522c4580025556945820041a665c80013eacd4f8b2c772e2000b35764dc9c73ac0d02b5b80580e2df0012a818ad80012a9122d60015953fac7, 0x36b756680049c9cd67ad85d8b353eadf5c4b927bae85c0a5415a294663b96e01758435a5c49f9428e1204a70e28cc004aa48329c004aa4809000024404d2da5080004c9125bc9f00093919a820683c1612de0308cc00267, 0x5c80013f82c5d60a9148831049a659800954b3c0b49d48559515caf9665cd5dae80e699d7400059f276b2a74576ba039a67966002b10280febb5740002e12c1710004fe8cd6682a45220c412695be00175acb9a00b27b01a, 0x49c9cd67ad85c4ba1762e44fb2ecb9cbc4fa001612c90643580e2525104cd5f2bc2681c4392a44ad334baad39780013eaec4e6b3d6c2e252b29c14071976900b982b590b253e0ee4fa0015d2bbac41c5334bb000b9013aeb, 0x5acb61272735beb89744b34fb371142e02e6b9135292100b256401a4e6001702289c7371764af57c1bd1602b5d61fd64ac8034b90004aa47eb80004aa4508a0002ec49c9cd67ad85c4ba1722e09769f4b9a665843593e800, 0x5840cd3f8325ea3593308254e9fc0022a5acb6271a955c529e5d8712e69015e2a3584b204983606406d6a2d52eca9c0025d4549ce7b8845d69fc004aa4569cc004aa4548a80027f5acb6139aa758e975714b35d09740027f, 0x9c68a8140844e69a13f8ee5ba0600dac21ad2e24fca1470902538714fe00271a4e468a0c1a0ef584b780ba7f000975152d65b0a56718285e2b8a5d9735840cd3fae8064bd53ea7d00097671a95050bc5152d65b0b8a5d973, 0x45409c42268104a9c99000452bc567d6593a4c836a579b65c16b9735008b47686d000bc567a5d9c68a6b2cdb93a4c836a574520012ea954549f563a334f80ac412294520013eac749c8cd6b2d84babad65a7c4fe9f0004d0, 0x5e2b3d14aed5d934036ad8264b1d682339c68a92e8181088e139ca104f27d614b81ac1b400229264b4036aec5db341154a71089a0410715969000da5d0004c914aec5db39d66a33000bc56786d5b08a5762ed5c4ba0164e3, 0x9fca893e80059ea893c2841ae3e67fa884f8002552394720001307e4ba00036ce352b34d6b2d82648a51c25794327e5c0d69c220561070030b756f29002e5c5182c157e3c09ba2f51a0311980004d58d1480004c51099000, 0x53ca00422201b49bc9b1375808a80006d4bb38d4aa6d4d69900bac2064bc948a4e5000025523a47400271a955acb611522947021250a7393e09e5c0d658405c0c2de45400271a954dd3186ca7c0309f53f8001b0a25480fa, 0x45e8e94f280268b1c77000582b0039ac7000ba499abf4e2371178714c45d0baadd45e0011cacf4d898d102a71b8ba53da711b43b899a535501c87700059ea714f0da4de4d89bac054e00036cd345528967a39ace5291d29c, 0x9f65206ba7a1b8520002774609380bab85840c8a40000db34d19ca24ba95e71cbf989316b327f472b3c771485385297493345eafd38a634413ec780ee0008cd150ee1dc00036ce39a69765125759f2fd1ccc498b5987727f, 0x500002622334fe0025523746600036cd39c68cd2eca24aeb3e5fa39989316b327f1dc52174a2a474a9d4022058e3b80006d472b3d2ece352ab0160ae9474a714f280292b1d532630665d9612de0308a8002cf268a7899abf, 0x4f28b80e1714c6b25638824d68b80006d59eb016b25d4c8b7163a630345d11722e000b053c23149cae419ac20305c56f2cd0013710facb0dc36d322724620ae802cb0009e50f9490dca9936a641225c5612cb0003646c278, 0x4ca0015fa649f73716597559a988392d04d8b34000730e2afd680002e45d5644cf5929c00e0f0460b34002dd4ca0683926259600136a6b0e4990002cf5824cd1722e0001b54f29c474b3d60ac05ac9752b947500b2d668db, 0x4c40025522d46e9f06c27d4c43b1310009548dd67a2d48e9194ea9e1aea11412774fa4e077aa95900a9310000dab592ea5728eb3d1713453aa7899abf9f6b34a42650e4988baadd5960727b22e0009b1329722eab2131082, 0x1800036a6226495e69ca25b08e250c9f4cb38438081452249610ee5bab794817102eb055fcf626e06946a7d0008a25c2650001b4772d697e9752ba7f28e8b9370d94f89893ecc51d93193100095491d23262288b997382a, 0x26e0300006d019371311324af34e512d84712864fa659c21c040a29124b08772c12e2b714781a5d2a393e8000da988992579a72896c23894327d32ce10e0205148925849393e8182e405918ac002eb71478ef5d29d54700c, 0x94e5d95f2bc2684dcba28b1dc000772294e69893a06e2ec949601344fa002552424c4002554e645200271d6c0383b80006d9a63b9311324532892bad84712864fa6512538440ac20e00326e27d2e4b756f2900345c546abf, 0x5ba4cd5f2625785d438ad1064a94a514597929d47000450a7d5093459aaf49b240036b4419aa6050525642dd000b45694cd5a20025524359a00036892102b096580050a948491740001b52ba5d018b756f2901dc8a53e81c, 0x4fa5c966abe0305c66e2dc0363b80028a4ae030ba28e4faa3c99abe5793ed3e8000da3b92ba5d018a365381c4e69893e86e54294899a7d000030bb2be5785d54693726ca81468000da95d2ea8a59699933a282e83b80628e, 0x4683b80006d1dc4c8062d6acb3893ea8a9ca8b91c9474ba4d11014853c528a4000472b3c9a29e2668bd5fa714c68827d8f04400013e80c5148a545000018b796e17259a0600dcdc514000368ee26538d19a2e4fa000060ee, 0x4488a8a287f53c9689a08155a8a8002ed5d41f9102ac2681bd2da2a0004cc3725a4400003680c1dcaed5d13293b386b2a674cc1c4a40000da0307713259eb5ab2ce24faa2a7294745c91561239066521152e9572a9d27034, 0x2903654d29b99c0300006d290b592ea570183b95dae04553a67d2a259a365794fc1b20013722a4540025d4e948c87d151461008ed4f02b28abaca38814b68a8004e945ab3d1514755abb49a14553c8a8004e943e8b567cba, 0x4721bcb925f48a00128ad84cb2c24fcb29432d11c8000da0a440a2745e0000606d44e88c990d94a28b80006d2648a80056495a520000ee2903b8004aa958520000ee1dc002554ab1dc000060d91d4002b20ea1b2000060ee, 0x5843592fa2f00097c4826d0de2455ca5f000bd55c0910dc9b52f8000dab5914a5f2648bd610d65ea2401927345200036ad62648bd14ac20662451625f0001b4062d62648beb12d80325ce588d996091514ac14bc1b914800, 0x45e35929568066058192985704cd318000189446ca321ac94a74ac20688a66327c98a3ea5fab99f48bc0006d45a9b814a290001b4062294bb36d179324a236519019052b0ab10d64be3580006d0188a66da5d45e89eb1019, 0x4d09a9335829b80000c0dab3d288d94640a40cac245e359292d64ba0c9792b852a9b899934538a216028a4fa0709b2544a800163a7d5809ac38a8a0009e13a8db4fa0025523b4dc0003680c59e9446ca320320a561034, 0x9a9361318000da0306b4b893f2851781945c9756c2674cc8e51c0d94645cd5d2bb0e29500000c0da35928acf5ac98c6ca5d46406414a5245eb081a25402d3d91d0334dc4cd5caf45eaa25182bf1fa06d3224d4ec9816822f, 0xda3592ecdb45c06414a525840d2b403302c0c94c2b8266a340000c0da95014ac20688e46c8d64a48bc992639983e54ca841b09b8002f55303e86ba844c60012a4dd9b28bc6b239aca98e4ec9b472002b2c9d9392e66b4c2, 0x5883f5478005b6b680e0eb2ec8c14700001836476ad751a00036a5445e4c86b0295840d13722951a999470325eaa4419a2c4dc000368d697127e50a2f2649b914a8d5b08e12a0295840d1290164e698819a74ad0a380000c, 0x51333c0d0fc586ab40000c1da3b06dadb5043ad56000018364b82c04ec3694aa754b64dd538004989d4392950000309b28f1b25c15fa752713452d07351e000061369c73716b8ed51c3b141a841b53bc758dc4de069444cf, 0x53235d4fa5a530a3d2ca9712aa640028d508a086c2a0532a3c7e2965320000628f54eb5c76aad1d6b456d8ec5063686e26f51133c7eaa451e0016bcef1d73916d8ec2ea8c568800018b5c76ce39b8a09420da1d8ab1382da, 0x185cd289324f0b05601710dcb656da6b49e96877ae44ea1c5730004b29346e2e40000316bade5c0b916f9734bc91657ac148a0016bade5c0b7cb8a4557cb9000564992b7c004aa990b7800026ac93295680095532d53800, 0x5d20dd4a2f1000b9d7421f51abad4faa14b4a3c9a25958eba0001331ae9dd75800440ba160ae80004d037a5b5d0000061732e0b5d738000da031289322e6b98379724da9b12dadb5b41b93babf1e04dd3b2585a0b980006d, 0x1b926c0006d018b66720165b694553aad48b2c16c25d264b5e719732e48c55cac11d887d1006e4da9ad2d291122ba41ba94522001182210dcbc8002f10dcafd60ab80de0dd3625b56c4dd682585e20012fa6d4d696837a91, 0x4baba112ae79c6bc57925f50a1b8b8a6d4d69694886f1b2b015cae41280195a0060000326e4e35b20696dad75228b4768ec506a125128706a3f579a910001b4062d71da94553aad48b2c16c25d264a3e4da9f94400141a84, 0x5821bd3625b5704dd7a29606c018004e39b80d55a2f312a3f535a760e2ae0002e74da9cc378065820180000c466a9d56a259c73716ba452e6b9a5824e5b001978abf582ae00b06f4c89b12d89526ebd14b0364be0003680c, 0x56c3681aa825e63e6558000da9fc99227452a6947a9b00003036819052a694d0004a4b0a76a9a000a694da7f99d2fd3f8009c73701b8355e6ae4004e353ea614783752ea600000c4be36512ce39b8b9d788165e4018372bf, 0x4cb26d2c2964fe2515926d4d8a6d3f80001938d681705aea387629b000a581aaf41f42441b2224fe0000606d4fe4c94da5d5b08e2582e29423664fa324ca8a440a9a545372718929564d95fa7527036950a831b699400276, 0x52200146ae893ab3d75aa12683613c2910008815f06f26896d100005328940327f4fe0000622d51b38e6e27f02ca601aaf352c9952c895442ae07c97052296a7527f000bd14b8364caa594c00045aa3671cdc530ae57a297, 0x53a5c8ba8dc5909ea67a800009447526d4d61bd5c278582a9899883538a793c8db53800037891582b094cab80001b8999714aaa640000c4a236567a8053c4cc6ba775000009a280500000369475300017422045087eb2a91, 0x5303a94ca694d4b1c3713457e9dd50aa04acbac6e1722ea9e9644cf500001488704bab591506f570b06b4299596a6400245960a600006d102a440006d4ba97400291454a609aa804a287c7529c0dcafd60a772681bd4f256, 0x4ba8cd154dc124ad94e2b80008a271cdc06aae579a73120ad8002f452ead94e06e57eb049b06f52c8b01b29c0009a837891582ba5429714aaa700000c5c4a640022e4fe8a54000600c0014025d5acb61142a74541c148aad, 0x12e91da371b08880006d102a884929606abd07d09106c888408004ba8a271cdc500a715c0354969f57989553800142a3354eab56c2981d48a912ce39b89a93406f580b04b8a555d2a814a035496a4c38a7d4fa00112870, 0x53c00277ce453a0016ba8d9c73713e0ec52ca12510379dea1c0d2960003b1420d71d6a214b0005b6b680e27c0001b4992334f851ca38000189446ca3359f37116aa24f83e9110d8512a754f0ec03635d6427799e4e154a7c, 0x5c40003987f552ae40000c2e0ae00025a49e35d4f00028eb8128a969609756c2510008b546ae09b8b5d4b01653aa106c0ec542a812da8951e0d92c29e52c000062e045b371434e40365c14f2e90e4a78002a35620ac7d2c6, 0xb8128ab845aa34a3ce39b8ba06c2a154096d44a8f5d2a5477a5850cbad582e5294528002f0100bac0022d28ea354f2e04a2ae271cdc506a113c2501aea554faa1511345479371e0afd43ae206ab95519495d00015c884, 0x102ae1642be0341b94625a93698c0000c2e62040000645451d19a8000c00271cdc00c9756b2d8450a6548a9c45a2055114a56c9954b80600094516a8d28e5292e89256c98d7a4cc29400116a8d28ea784814a1223e92814a, 0x5aaa18baa970003ac7828c56c001318fa4668a92f8ea44b38e6e26d4d69692786f5c83e5532c0582ba4388835409d55180906ab556a17652e002b20ec0123bd458090008cd1525f1d489671cdc4a01bc48a3154c9e04002b, 0xfe0b12dac99a406945a970008cd152259c737136a5a0de90d532be57a0ac40138590a300d2e80012a91fa430de90c002631f48cd1525f1d489671cdc52e1b8482bf5829dd5286f4d896c4213753e961682765483715b035, 0xaca89671cdc4da9697406f122b9d74aa6518a484001a590b9c002254daba048ae80012764f4a05e80016f2df5e6000134a55be000134a35bc00131a3345497d53aad44b38e6e0fa52e2055c2de5bf5b17406e120af95286f, 0x44a240372a50ff37e6f4d952e8cd1525f1d538e6e27a59206945ab7542a806e0da504adc002e84d72d4370900de2455bab7000b5d7406f122a9841880590ba00000c4db3a0374d757eb049bae80008cd1525f52f31d79af4, 0x5380015d2e05d0000060d64a93766ca6e472365194d74cc99cb82ba5761c55d00045c9b9144e35ac8a8032e0ad88817888150aadd7380052e8cd1525f1d489671ae70dc2415287f56f33c160844f2bc9724d153eadc002e7, 0x4d15093354aaa81b8725a49580e175594aa8002e854caf95ea740e29a95189457c0017423e59a4d1668004729b8752b8464b9c0000c5748e5370d94645c12a4dd9b335d39a624e8988000ee2908a973a2800cba03829c, 0x4dc8a97a2f398e9fd788004ba8b9375655c1275402335a400077148454a712a0d64dc98973a5259aaa8198325eaaf8000ee2908a9372e71ac951292cd5d08c933a664c4b081382846c2095f134554a8150a3426637138aaa, 0x5260d41b2945e437129a760e294c004e39b806c0d2d45e40014025d450a44a52a25e20014e24e57c0013fa39538a7000006538b494e0001d4af96927f4fe0015c0ea4649b92eaf1466a01169474fe9fc0025dacaae075232, 0x266a7d2a8da2ec9bd6e882524b309900057ca712ea53450b9d742aa4c40c9372324a899933a74578a943882710929e5e274000a715f25d1dc521150d6124a4565cdc9c6bc5510704fa1b9572bf5829dd162692e49589ba9f, 0x4e0015f29c4ba94d142742643b8a422a4dc950ba2e759aaa819ae84c40c9332671040b266aa558a4cc0e2875a8b74190001040b1708820001b4062ba1ac9526ecd94dc8e46ca329ae999339704a48bc9923c46929c38abc, 0x4e9b0140005389747714845494d142674cc951372625ce5d1742cd4e84c8194bc04e0a01380004d2a9122ec2888d8188270520592422b47a1fca2a679709480c2c65980cc1b2ee96f2d91c2420e6a915da4112a5c40d2d3, 0x8f11ea414820015f02796a9040002745e96d1e80004e8bd2c23c00020899a364700015f02745e8d11b0004b69406c2340000c915147456a011780045e8cd1580006487c99800064894410000629b81900004e8b818800, 0xa97526a52ec000b76a75545ba002a354d5ba0028650da1c00a88803a20b500050ca1b43a878020040010a2158feaf0002428bf2213a20e832aec005553f29d000248aac94c00555aae92000555aad560f9a42001554f99f3, 0x5a8b500006d3b0760000263b07600029c3d0bb8002443d07a000217a8cf75fd2d400600c000035babbaa7550006002a9d51aa4bb80050140685e0ec5a3f8b74002ddaa951deebfaa235317650da1c00e88003001406a7d48, 0x821080004478907ccf98003df4e24e80053877d7a80048877cef8003df040fa8005a94328f51fa634e56e9ef85c842002ec3ea7bc0041783a825760005a943298d395ba7f0f7c003de002a32d45a8002a3d4e7bafeaa62ec, 0x7c0f8c4b93e002861f381d1220f1f68d5084fb9f481f1a8001ef819278001ef81d080001f34855561042283f1a0fcc1f00147a80c9e8207c4fbc22844002809f03ed0864f000a3d4060640d48507e249f98d3080fd1f4, 0xa072800049d93a0020fd0293a000f7d348d0002114688440016a5358d0002114688440020fd368d00024ec228440020fd3784400280c1f83e0020fc2283e0021049e8d508a110008427c211000a1927e07c228431a0fdc21, 0x181b4028050009101300500a00280d02a0741002d397f4bb101ca085c7940280000b4e5fd5013c4741019a985c754dabbc94000280d02a0741282d06a0eb76171e53aa840daa0900a788e81a97780140049d9412740041f, 0x5ce9764e2d6454a012fcb1000a70efca03d0760cb9817412b40003248b2b0000325312ac002d69aab58000325af2940029c93a016824a03bf284ec1e8374eea518000186e8dd000018692508000da7365000004c734e6800]
private def c_0_1 : List Nat := [0x558a825b00045b2ce5a07f9660016ba8d9c7371424a29dea747581a02cb1543837968001510905ae8b546ce39b8a12512d19de3ad2caa8034b1667a875720d559cb3000af9692e75ae9755d21f5cd2c8002ba45aae8002d2, 0x5b09765b22d51a51d282844632d259aeb53a9689b4d02e60025524648eac12bcae526a14b9872ae0aad2c93626c002b22b10de5cd392e9568a807c0db4ea5cc0000c5ae3b518a849c93bd188005ae51d7022d4d696259a8f, 0x2e5111249a11e3e111829068a8942971030b380b8005d4bb6b081944e1f90f0f846a05c0c25250a2480b800512b381981750a05c0027e5d4bb538d610520d1512852e2065672575b81f877a1e5043e00c80044a8cd704b0, 0x50a0d0760ef45ab28b8834000a15752ed46e51150aa027091d23290512b381b171526b0d16a3f1b406876a765b45c01a0004e24e2b0a4648e0a80c2a406aa180d01b5980a4002712709c06d2815043e00c0005d4bb538d61, 0x50b3e55917159cb28778170009f9752ed4e35851da49494898a22a047c4e00ca4644a0a80c2a45560d41b86f526b95168fa0300013f2ea5da9c6b081744a8dca22a05420a53d83412496c48aa65ca1bc4822d49e3ec0b800, 0x5ac8aa58a96964b5e719731d8b6d3e0eb02c8840b8170008b671ad751aa75420ec51d39112cdc544ac83f835586a1815aac02e05c0024402e05c00271ac2bb57527e02e8ed24a4a44c511502a147c4e00c0194f691912cec, 0x45c8b519a2a9c737136259123288762c65b420c402f0034b0c1a0350fc0011882a56a3e81a00053538d6ba311d8b6d6d01c1d65d91802a000af80c829000061420d71d63e5440190003607d0ec5120600029c5a4b9d2ec9c, 0x1f60007694a1f0001702515708b5469479c7370768d8542a812d8d751eba53ba582701c9592b106a3b40022d28ea354f2e04a2ae271cdc5089e1280d752aa7d50cd126eac55f8350e6ac87680004e0c83f08f0008965b2d7, 0x5621c838ac02ec00116a852883b112aa252251d704e39b8b19448804da9b16394a06aac5499372e60013626d564a51682654b052800225544a4516a8d28eb8271cdc4f03ed282a0528a5440035562a4d579440009964da9f, 0x50493d3b89058ab543f8ec1deb2145ccf9a2ae4ba80045a3e9469471f2a216aae41d8025262750e29d9600dc2eaa81459372ea001168ec46651d700ef012a2d5028f01200116a8d4668a927a5a5c85ccbb1760009b535894, 0x4da93cbb0912ea0240480045aa34a3ae01d687926a760129313a87101200112a2d51a51e71cdc442a7d2c28b0120696328c5d237175a764dab400480028eb8116a8f1b6a811080056c9946e29f43c001168fa44aa34a3975, 0x48e0015f28248c0011b8b722e8f91f8000655551d89a200bd91f0009c7372aa83a47600113a350988dc000329c68d4000329b889c000270652d91300045e88d1200057c0c813a834ec0256824c4b08851180057c0c8138f8, 0xb29f8004969288553d80000548d390003df489388008451a251c9c94ab5953aad9572b16c4ad02f2c65902911e2091222647e91923a574e000124aba4949452b80004e8bc1925f4a200019280494000192d14920015f275, 0x9632c81488f5722685b8c8610b2000290534aad1e0ca18aabd58ab42524915b2b900009d5f35d56c0015f2835680015f28456200013832442abc0002757c9315580004eaf917aef53400013a6b5200001923b5020011aa27, 0x7c71c5644644e111cf91ff7f7189022700009c0fe2714e49c0002bb5dc76001a42aaa9d20d4578d87e8fa9f4892bd5382714e47f13dc8c40f261641ba5b8b20004a0942ee96e0004fc8dd40d559392956b2a755b2ad6c017, 0x95d2de570003df43a5b80095d2b8001efa1b2b80041fa1f2680041fa770b0001efa74bb4002d45bab20004178f11e9215554e083a0ca7483515d752145911a21ac224e0001f0c2c3e8ba80047a8f0aee2a4174852155e003, 0xb50c3186000b50cb4b8001590660cc0001b4e69e57a67b8002443ca794000263aa7340006d5a8030f71df970734d21c4776690002d43dd2e8002443dc7b8002d40db2e25c80004c7725c00083f2de5b8005a880e5b800, 0x94097576c2c93b411d739e27c1de5dbae0008a8449e73c6d90f73d32aad8c3c4bb0000983c078000910f19e3000b50f39e7000910f39e70009104488900107c3b8770000983b87700107c9f13e0000989f13e00107cc3186, 0x4ba8a976c2c93b4106612a7432e0c33ae1e6219bf3781ea3489f4bc6c81e9b200004c1e83d0005a8e85d0196978002b20d21a4001225641ea3d40041f10c2180024410c2180041f1e63cc005644883cc798009352ba0e9df, 0x6c8975151ee49d276823ae6b03cc66cbb6c6e60aabae00107c668cd001590668cd0008a87a0cf6c6e6dbf3ae00107dbf37e000b50a8b7e001590678cf001591220f41e8000438787a6de00024410e21c0049a95d074efca0, 0x7a6335bf36119e4b9c11a4000f4dcbb613c72f1cc3d3000b50ad4bc0005549fb987a678de980004c4fc9f80083e290520005a82905200083e1825d800972bb6164b783b26a574a097477cd249c5ac8e553aad530b61bc245, 0x6c8001f1c2e3e4f4c003ed7f6861d7000921248ffa158731e90c213852d900029c8451a001ac8348d84002ed85926a5749da092de0eca097293a5d1df3487ba4e2395aca9d56a45530b61b237875d2ec430a40eee78c085d, 0x75cf4ea1cc1a7200a91d3a7d8fea80d22a7950a9ed40a7d304001fc42130260800a18f9e191f09800012141997c9d103c6c97e002204394312f800555aac90a0c9f9ab75697521491ad90fe1f38927fcfa3aea18f9de9a10, 0x7713100041f98730c0000c35330c0029c97f3080041f97f2fc002443c52fc0041f8770ec0006d6c90ec000263a0d90004784a690aaac174e08360ca74ab71b2ad1fa5d47d4fa449876d850eb649312fd03cc19189c0001ff, 0x7a67e20941841732c0036185cbd6504708451a23c47a9193261dcc298b1f90721b911328004708a7322648008c9231034c80013190747e42a8524acc600120a4421541b1fa630003b0bb9e94c5000a70efca097f0ee61ca1, 0x99721e4f21d4853320ca7497d3362845c4173280029c97f0ee501df9888e56b9a5356ee2668000186acd5800018694d2800aab2711cad69b938d1daa74541542caad530b612ecb102ea583f22596c268640c361d330003e3, 0xa2afb286002a1b438f9c0e3e90ca0acce3ed07a69000a2133a67000a22fea67000a2545289bfa001404fe539a474e9f63faa454f2a153da814f9f60006c30b97aca08e308a344788f50ee614c498b31a384ca42b2564120e, 0xdb35a6b00004c76a6b0009ab4726a80083f3566a8003df4766a8003df46e6a00048494e0ca74ab756a5bc7185d30a1dc7aaab08a502f59951a262c8743b306694988732f90c20785334e6980042482e2ccd3000ba9d7543, 0x82d054899ce0022d4b741f20643a1643723673000854f7d214e5001386402164292527100041a83e43ce10012564b2169c00025bcd69b53066f4879be000ec2ee9b73780043b984f626d8005393626d0004887b26c000, 0x9b938c2c8554775544d0c8186c3a77000538974492289da000f7bf37e6000fc41889f158f91fe89c7c2751fdaaafc0fca0f8b93ac0042093c7c2750007e516a3ac739cf381093ed8ac7e2748007e516a73a127db158fc4e8, 0x508a0c8c92520ad567980057d3b515a254553c135aef4989604f0ca1733c55d26356e1b86d88158296c37cf2000afa76a97442a114191924a415aacf1000af915a2a44b372718590aa8ee7726c4b226c614bd61c31a78000, 0x4baa4534aa255c1c13ea69000bc67acf60003b5404f5000afa6e4e30b32791dd553e87d5f6ced9e4a007c2e857451d1a29e9e73b85f89b4b2c354785253e058af1592a01042733b9e80015f147574bbd262581463285ca21, 0x81c0e41c800aaa99d3309a9e80024f4b7439262664c3aaafb4ff44699b12cfa1f59e93d915a2550a8a934cf94d69627986e102afd609370de96e7980034a975488a01569a1512ae0dc1c1b92c12e53e4004f644a8ae774f0, 0x45c8c9692e826a628c1a6755499a7a2cd19030cf005461ce781d8390ec3645c87162b29c2703b0012a9a48d90001b43b0760000301cd551ac9526ecd94dc8e46ca329ae999339704d44c81d2400e21c95e8390007bd3140c, 0x5d0b3c9a98a306aa9669e0066151d799a268a815095e2a0cf9cd03e0ec335be03e00159069876000098a083e000af94e49e48494eaa9f9ab7569f69fe97f0ee5ba1c93111a66c4b3e87d4fd4f34a8359372625ce0f82c252, 0x5d326c6ba95242ca4808d9000a00a3a965d0ae15d23b9c6104270d351ea7caf1592a0cec6980057ca791a5554b2a81638d852aa1141925200465920d3000af94e1fe99b12e6a4d597f0ee5ba541ac9b9312e70b0949192d2, 0x6142bc5780057ca792caa01462e46c312508a0c5212520a465aa932000af940147574a791a2965d0ae26e4e30aa8eeaa9f442c34c6ca59540b1c6c295508a0c92922200ca06980057ca00a3aba468a59742b84767d547a9f, 0x670334a0b3364443cc7b212bc002b210f21e0020f92d28200132ae826a000630c74da4c8002be93c8ee71cdcaaa909299f9ab7568fa1f57bcfb5400f85d0ae8a3a28468a78698420b32602d0160821382793251e9604db0d, 0xaf915cdc9c61564f23baaaf789092665040465a4c66a2686195660432c002be9daa5d744e309d27921253aaa7e6add5a0828ad1523b9b87d0fa9fa7bc4d47da9f1f4484931592a0cd4af32867632dbf39a2bc0002104f, 0x96e85a474ed44b3824a1f43eb3ca4c1324568aa6e0553f47fa5f95e4b2a80658420b413c9292124cd74610c396a9606580057c8a8ff2844a0494828c218ecb9ae8cd0eccf1b3cbc24a0015f3de196a114192520a465978cb, 0x24c49800564214498002be6ba30834a6c4dae156399d0d20014e2be9868aa5fc3b96e1d87b12324c9313cb9077cdf83e3670f8002b20e824c002b22441ec3d80006d39c4940029c57d38c2749e48494eaa9f9ab756820bde, 0x9304c915a2a3c1372718554772fe1d84109c32d5d2634beadc40cc334aee09287c0d24989424c5049e667a7a23242596042306c21870b31649b03e00093c26caf26c306000f795e2bc0020640d1345780041f24c498002d4, 0x91cf79f6bf39c13b457a2b44b3c9154982641f00b05a164c38c1a6b5de9312c09e1733c55d26356e204919280d21a4002be1849b12d8c34b12d459000538af9ef4b742d23a76a259c127a4a55548494cfcd5bab47d0facf2, 0x5a83546a800ac84686a800454d9dbf4bc67832c002be4549ad2625818c1f057b5d6ce2cc630005a82cc59800ac8354598002b8575500af000af8919225061f0002be9b885a4a4e30ab2791dd5548494cfcd5bab47d0facb7, 0x92923a4083b8793366a4d58967d0fa9fa07c1a67b22b44aa14d29ab09e975488a0156a883827d0dcab960b722e40ec002be9ec8ad152259b938c2ac9e4762c8632693072609930e0841680b04f1961d9ae9261aaccc27800, 0x8b713d0504f0000ee704e88b52de713f242d2524748143083e14bde8dd220f943d4011321e03e4391181d8003e07c4fa83e001382744e29d316a5bbf29d7279f9bed7bd5552125386904e151fe3f356ead4e68af2222e216, 0x39c000061b636c000ff19a82c81ccd0004247fa1699a000eba1a3de3fc8620b42d8b8814ae0009107e22e20a8247ca2643c07c872168cb001278fc069825061050a0001278f94ea8981a4004e54848064f41685a7e103a1c, 0x5392fe1da5d1dc521151ce45099d334f44a89b9312e7096161550c31905d1192e859a798c51930a8e89870790700e58a8a30a8000368790f20014e25d1dc522664c31ac24948acb1562d934aa236c9a03806e55cb05bb172, 0x5de9312c0ca0f82bdaeb67166160004e08b4fca714e59cd2224003b42d2524084f14104e5bc8eaaa7e465bae2b8668f9a0a8728724c4cc989131f11fa8e50b62e41a0a88b9374dc9c616469a2b44b3c1150c6164150002be, 0x9f23a098a0aaa7e46595c414eb8cd439439262718590aa8ee661f3988016263e28342c82c4ee3069b12ccbd17e2d18585202c90c2704115f5957a2f394ca3d4f9592c05419d8b20007bc578af0012a9848af000af91526b, 0xf8884353100b8a0d8f9000b00015f4cc5a4ae11a22e4dca026e4e30b21551dd553e93b8c18c44b2c386ca8f18c1054fb48686ba4bc8d3000b50358c6000a715f22a9c53951726e9b916a5bce6911381f948007685a4a481, 0x1ae8e82a00057d38a72a2e4dd3722d4b79cd222703f29000ed0b49490213e47413141554fc8cb2b8829d719a8728724c4e30b21551d8543e73326244c7c50b60d22a1648a112a1f5a4a011a29e57034d77a4c4b0160652c7, 0x60628c1980057c1527045a7e538a72ce69112001da16929204278a08272de475553f232dd715c3347cd05439439262664c4898f8a16c1a45c9ba6e4e30b2160a422b1dca015d1471f0a7869aef498960650a3442c6542041, 0x3f530e6244c00a1512e8ee2900cc6b092522b2c558b65e2a88db0704fa1b9572c16ec5c81980057ca712e8ee2908aa5fc3b45099e7a2544dc9897384b5545d1192e859a0ccf318a326ecdd11340f2a81508af2b25401c039, 0x2e8a155b84b0000e2518399d512625a0107600286002a1b438f9c0ca2b1aa670390007bdf2838000a727045a7e538a5bce59cd222402160772524748109f04c505553f306865bae2b882a2e19a3e70e50e49885b1c9f14cc, 0x108a901aa86adc0ad3c87c1344017c058000a4d4a0930a80001902757ca00258811dc5211522809e1b83fabf5829dd5286f1209b12d89526ea512c29f1b8b413b04f00009c192800962051426d4fa1bc4009154c13c0029c, 0x4e69b535a4f4fab90378c41342454baa6580ba5490714f2a8c3e0935f0a1c8001a4f4b2816058000af813a3506489c27a800962051dd551dc521152280aaafd60a770de9911626c4b64dd2c29f186b413b0dc0a82414baa5, 0x124000392eb57eb957107900089d1a8324775542a87c200be03800004eaf8192231f0ae97426b49896163935442a814214426e878482bf58ab883500057c0c813a2746a8eeaa8ee2908a91405550012c4084f0b05c437255, 0x5641fe760b2000aa5544cf1560001902757c3e15d2e8aaa88c350c31341c14127543c255320094f02800003204e1a87c2ba5d0248ba89550a3b04a8005441fd48ace58a2004a94a12a00013abe064b1c7c25028824048879, 0x5380c9361471f09649acbd1f6a7d722e95049dc392eb2702ac3fcec2e62d86580044aa8948a211f8a4c5b00004eaf94e0321dc8a0a42a7454b6156a98076161740f857028177a6c4b292c9acbd53eb9174a770e4bac9c0ab, 0x12ebbc4b800064af813a4d4d8ae121253aaa7e6add5a18832d12a1f50051d2ca8f53eb924da820f81c04d8973ea7d224c4c98834dad10d12e00236c6c3f634c0003257c09d360cb5001bd15ac14541b92ccbd19600013abe, 0x99e526b701609cbd84e1f51b27e82e46c63ec747d98f268064000fc2684d0001ef0084d0001efa0340a81d32a094cc7e00053930e5fc3b3b06e8f43bd1f6000f7c041b2001502871b0a0d420d71f23c1440d600009d5f22f, 0x528a281aa9309c00113a3545e09d5f214164b495c2428261550b26b4989616387c03228037a5b96a0640002745eaf91383246a9ac5cab858e961265553f28ed12a1f5013d51a01951e885302a01aca114193706a464802a3, 0x9c00cc592d2acaae04b8191862682e22543e8d14f2c75a0a553b070032000192be04e8bc50280456bd179ca652e13963ad00dc1bd3b2bf4ee96c9ba9f0a83702e00050a20519a2a4be3a912ce39b89b52d24f0deb9174aa0, 0xfc8945005c3e87d5f81fa41f1b03e45e96f2fc754984384d6344358440640029c3b07a0cbba326a0020f9881d400036c698d8d903e0005391262642294077cc0c683b07a0cbba00b80001922f04eaf90b49442890a09d55, 0x962a5912cb25ae968b94b32e60014faa15585c80006d03a0740000c3785700000c3425400029c8772fde914a0000e675449896804a200004e0c917a9c9c00cd0b4944282c9694e5aaa90929c133f356ead0199992c40ba96, 0x15900080100009d1783246a89e58a9644a05c48cb60fd2c96bad29663b14dada58c06975883586ad403807000910038070003e941a8493635c7cac51d63c14618800107cba174000b50ba174000098e7974000b4973a5d, 0x93c540590173bc76104bd38410ba501df29519cfb4182b8ed80ec124152c54b07e44ab4a56a2396c30e4e2d62e72c82a97427c1dce4b65968620048ec2ea2e4038984acb1875b631a85094138a19e4fd7c35a1aa005c3801, 0x9c085a4a214164b480c8380772c65901752c1f912cb61865124eb61a08760f420985d280efcad44652800bd21e6219ad1225049d56880100089d1aa9c0620c917abe04f3810b4940328501c1446c300019c9da087a01dad7, 0x5ea7617714a1a8001384b78e30ba6143b8f11e929a4241b0653a55bab534e6a4d588f1261acdf4f60666303b3fa761770fb8c71f2529ab2b8ef4590004288564a83b0000050147a8f125a4a2150320014e22f04eaf819033, 0x39c000f7bf6392000f89f7838668001f007c7d60e1f7326001f84583e87ee0d18a00090a38c2e8f11ea1dcc21a8eb8a1422940bd66546898a7fe4420e87282d0c42928400223c499827f53d9420010b9e9ccb3e7216444a0, 0x42a909fe24b3f07ca1419300100205cd69b536e36c6b40e92c0051f7cb0c1212400007bd1d23a00140690522a4348e92526a514a6952334154b29852da5c8e80051fa56f91198003defa117000334739fc9e80007e0f941d, 0xa2c7c0fb46d8507dcf91e85db1ee1619a3d0000f44682690891d4ae3d00020fcce4740020dc153b0bb80199a4968ea054494847a000003412f8ccd000326668fa9c97e27da0ac1b3d0761770037a682538a2e4749c920449, 0xa82950003ed8ac7a0fc19a8d04d2112523d00020fa4c4a40000150ca1b43a88511406f4e002104980025bc003b0bb8cd2714e535a6d4db3340022b3ed3267a0fac203e27deaaa4282d1b0fcc13832838f40007db15a8c517, 0x87730d2fcbf934bb65742c00b286501df77077c0027f4ad35a6c25f4be0020fa5f4be0003680c4be97c00026488740f11a977c97c0000c37e958002554ac954001efa80958001efa7e954002544aa950002d4a84954002d4, 0xa4e9a4002684d29a00041fa4c9a40041fa4a9a0001ef46699c00501a4148919d21a494aa94d26a508cc0000c3686d0002104c6bb532a660010b132a6500107e9e26500107e9ea63000b529f2620011a09a4224a497c0027f, 0x8f9555212154fb0f20c9f034a9fcfc9f578e7dcf34658e885148800538798f30005387813f800893130f93ec7e49f40043345c7c53a8004e29c933d24a589a2952694d49b80041fa529a8002694d49a4001efa509a8001ef, 0x3267a0e73f2523075f64ae9a93551d2404ea839fbc5daaa908fca7d8d87c0fb9f53d0000f44567da739f9193a869512ad2d96f0ee611df7a727252ad6356a9d56cab5b005d2fa624cc9c5394d69b4ef8da26e4809d5073f7, 0x912838590004e12dc591429850ee3c47a48555623c493147f4f427d41d2155e4883b0bb87dca52b8ef4d5c624e906a2ba024fa0012144988f3526aa7096e2c8a147185d066422749bf06a2b8194fa0022b3eda3150e8bd16, 0x4855562a4534faaed3a3e18328210747090a00d488008a914cfda7d0002c9b0c718e09c22a4534109c00036185cbd6504228d11e23d43b98450a62c87912839380008f11e9384b787730a170b22849f6114a05eb1a262c87, 0x2b8a9ddeaad3572ae312d842a05e58cb28fe0a4478551048984d0c352523c9930e0b605949a94460241713d92640015f02749ea500003253aa4c002350b616c000272644c8004d69b53794900046a89c2a8550002ca3c47a, 0x876761770fb94a570d5bbd5220021ac8641c9c000487912838c50001651e23d242aaa9c26a4d588f12548cb728435238c703147f4f43fb26506a2ba022840026143b96ea05215554e88220ca0e90b220ec2ee1f727252ad6, 0x4853526ac478929c1492914f67a0feab500090a24c479a935540d555243ed48a7b939294fead654eab655ad802f2c65902911e2091309a5549d20cc6217c1450ac950aa30d85a910008d5138510a20020a463404aa8004c2, 0x8f51e05914282f15229a7d4e8f85f541941083a3836188f124f92bd00721a1c3ae3feb0c590003fa7fa4b2c30012255bbae57a0020ec5a3feadc001421651e23d4b787730a174718e0874c52b58452817ac6898a5080018a, 0x92f2650e3020007bdfaace00090a3442286b11c592cd41c9c1f9c8541483def21a4311c24ba1b4e0002344224fa83965c35484b34001ef7e8b2c004688447261c1f14fa00129a42aaa9d2adc6cab47e8fa1f528400121555, 0x61c3b15a330232c4000235082c38003099392956b2a755b2ae562d861405e58cb205223c4122444c8fd232474aec340029c9b135a5d4b9332671d3b0a000b50ce19c000a726c4d69752e4e2256782c240000c5a8710e2000, 0x1f087c000270648950fcf50300600029c974c880049c94ab58ae1a554eab655ad802f2c65902911e20913310562a507d0ec1202f04f31f5aab69b81ad620000560ae8d6c7c0049c5aca9d56cab5b12ca529055263ac0b2db, 0x5280607f9231782790fa2b6660a14d099188cd59c00004eaf9a8b35000c9057370652cb87a0e419ecc1c8b7e666001178276c6cc0005641c8390002be04ed619700083eca594800ac83819480016e2e5483240000c813a80, 0x360002344229a93549a0ff1baad1b591921c6c19736814c3740034346c28d15b3366600013a6d6860001429a6762fc4d8c4678cf8a615d2b6d80ad80045ea859f00045ea7d9e00045e09d5f2e46760020b9a59c07c958a46, 0x2c9214688450d506c858935561b1f43ea56d922ce90646e2390582e6949a3331baa40518ae6e0d4d948dd00090a3442288f05cf90b2aaa268620dd1ba002344229a93549a0dd69e6c0890dd0015908911200009d5f34e, 0x57c8be5eb510008bc13a5969c00019228692000194c7670000594e04851a211449aab0d506c363e8b38fac8390b11c9a3381baccc410bd690d0c6e800485556344838442f224c3659c7d1a40003600a59980006409e7a9b0, 0x51a93d428f94da89448ae02e09ae71cdc4f126d75a64518b195faa801b33d5800d00006806ad301a000068f04ec0340022f57c09d778cb5de00019280096d8000349050a69a70cb6a2ba1a986f582d740003295ed4c00027, 0x5748a07c2ef50a88c3508058e2404a89243c3e9412770f28857122c516b9415af25c20d44000057c8bc1902744e8d5143605aeba15c2ef0d488c7c2855749cd36a4f4b40247ca1e1b803562a8c1000b254ab01000000622d, 0x62140280003dea2d45800954c31458009072145eb486862f40035d100d25482ab4785c163a280de36d1ea780008852508110488c37a28000af93c223000af813a504420011786a2e000117abe04e0c91aa275aed81742b8, 0x414869ef1f16207126a4d561a7f4fbc6285b22d912812b83755d33826692840af3456bd2b2a786ba2685b8bd5161402930802c8b05404761c1bd462c1580178ca86c68e178000b746ec494600046a11c2380044e14829000, 0x64c690f00045eaf813a9e32a0015d2e843ebbd1217047e9192386c0e2255600a81ba00013a641500011789512a00117a1e0d8001214688450d53847941b215810b282f11e24a379070daaa9f459d154fa9fa8d6ff90b457, 0x100ba15d2b81ba8e023a9a2b626c5f8c45629188e0ff246d3c23800574208caae846f1a2114d49aa4d1920ae43c11c218164c8158632e15e463c23800064d3179000064d357080044e1582b000064c6d3200046a10c21800, 0x41b20e1b1f43eab38fd20a8d611d0c3de7a67c986c07003198fea0891611c002708aa90a344228935561ac7941b0d8fa1f53f51ac5948359c82a42a3788f3526ac17604ff90d2163faf7a2bc8b3e27de3130d9c0c402f360, 0x3b4771d395b000b5098931000a70d24b78b48420e9fc0731252142093c1586205600112625a423e2fa5f585e188001fbbf941c178002d40ac158001f03e50860ea030ac001214688450d624c479a93560b8b2aaa9c23cc55, 0x50912a25a9d2e2614c112b02ca201b8370000dc7cab206e000b88eb45a5c40027757eb4532000018718e30000da8790f00004c9110f21e000768cc9ec7488780029c9752e44387874a7700006d5a856cad80004c56cad800, 0x4c84ac1b800964b4973a5d53ea85478374b20dc0029c57d2de0ec5a3fe218d22d29761dd0f2e74ba7f0e22d7964719323fb3e545a8bd18a3346862182256a59d8a9f5421f81b92c000af9692e79649916bce34baa295612c, 0x8b52ea6c15b31e77173b0996251e4e2d602f074fe0393c12b91d2100ac9765cba527ed8c1b92c000a71150865a52ee5d3ad06ee6dcbb7e06e0014e2be10d2de2d1a45a52ec3ba1e5cf074fe4d89ad2ea5c92c78295a59037, 0x1f4a6daab735b6b693e28958caa48281a5593dc4223050caa05496d1267fe4b49406866cb68000eee90b6bdb1522ba29c633622a4004688450824f2cb93e7c8e4beb7d2838f200004c74ce9800488790c1000538691694b7, 0x2ec014b07e44b2da598ec1f4a6d6d27c512b180d016558081432a4126088000220411e4100000180540a800538af8520865a52ee5bc175cf38e6e4a84bb2ea5cbc12d8b5e594b102e6954b07e77689492cb6966278480ec, 0x13eb1154a838953e00598503e0009b25c016acc05800ac89100580b000af9692e79c7372541c402ab5e590175a33bd4eb001d63e40d01658a0b010ac48f024c0faa303e0015f0a45a4b9e71cdc950974b69c402ab5e594b1, 0x9a93541c9823a6e9cf224289207cf00173885b1e081f000a715f4ba972e9e6a4d51492de0bad25cf38e6e25d0449b535a4f4b4b900fbc12d8b5e594b102eb4677a9d34aa78759051f20680b3bb44ab156db557000b0928ec, 0x538d866a4d596f16984c9c5ac8e553aad530b6122cd89752e4988b32b64b0c78f410e07dbe81f000a709fa2a3ca9765bb7e166d8c4307703e084f1803348608e9bd803e000131d10420014e4b73cb05c7a2d29752e634422, 0x8d91560b9fca1b438111f63f627e07d55aaf27e0f4478914560c510ab282e2cc1c424805f73fc8c481aae4097c0fe9f2d5f41b5809b0003ec7ee0940f3e07c625c4e3f827c0041081d555211f93e704e0c9f141d07011000, 0x83a79184a39938b5953aad530b612ea2a962a580b87eaaa8965b09a48ac291924286b38e6e23b5aeadc2b4ae474054e33fb3e04da8b1f53f545cf89f78a34661c51a41d1e4260b7610cf46312e698054001ef26c4d80046d, 0x343e944aac50cb6c75a824bb2716b22a9ac3d0679121cceb41bc791e6d8c8c13e8a2df0170685fe0dc0000c38268c0006d03c0780000c3466140000c0280500025a49e4f0758f958a5b4002be268d866a4d596f16908039, 0x1d68c17128202c2400a1a306ee08930f319ad548344a79a41c54b6327edf4cf42a362c01a28447951b2369ad06e00271cdc0981363c9b1000af94e4b78b46918481783a7f01c9e00ac8425723a5a4b9e71cdc964b5c762da, 0x6e5a63d4783280d00029c57cb4973a5d96f168d2309938b59154b152c8960e9fc0721584f4d897335a5d3c130adce598170fd2ca5b29b4ed38d6b8ec4f83e9634f73c0eec92aa8950079084dc5b406944aac50c24c1a2db, 0x70449866b7d6c64fc1a00057ca71692e79c72de2d1a46132c96bcb14bb2716b22a52c896598ec4f805c7d2c69ef074fe0399732ea6c4d6782614f03bb24aaa02b09e4212a25b07e9b8b680d289558a18498345b63ad18373, 0x1f4a25562865b63ad4107e96ca6e544d897335a5d3c10286153b03416021c313cb75a3cc433822243997fc7905c4622882e000a715f4b78b46918481783a7f01c9e0420b492ec9c5ac8aa6c4ba9720d0520c62b663dd80f4, 0x28ea583f0730beeed1292503d2cc482e25523b07d1725ca9f09581671cdf8988b32b663cee12c1e8df49f8206060800029c57d2de2d1a461205e0e9fc072781082d25cf38e6e4b25af2c52ec9c5ac8a94b2259663b16d01a, 0x5123ac9ebcd05c4b1414384383d043900854bd81782f000b5d16a8d28f38e6e25b4a03b1562da50c0681700057ca71692e79c72a12ecba9732dcd245a83a15a6b4d83f8c25852107820e64e2d79652c40ba6405c614f02d6, 0x71c07c0029c57cd849a03996f0766a4d58b4c264e2d6472a9d56a985b005cf04b9974b5cd281f02aeed081e44ba8aa58a960fd55512cb61345ce5924561490a1acdc476158b693c966241682c704062162ae51d89d83c986, 0x538af9b09340733526acba9732de2d41d0acc264e2395aeb58d2aa7454ab522a985b0976590173c007ca0b7e02aeedc70202da0540029c6c24d01ccb783b3526ac5a6132716b23954eab54c2d802e7816b9a597407c0a82f, 0x880014e2be3c68a8c11e51e8d60798cd6c6558aab9c06e001e9c7057a86e4b834001226444e741f1d01780016490aaac6884511e24c352851463584702aadde981f3f6b39d730292f21507a1b8e0080004538be8340f800, 0x5aca9d56a985b0975154b152c05c3f22596c57a5d4b996e916542d78b4ade6b4d87f6719e0b8e0284c58595b0d011c0029c57c21d2e9823ca3d0f18379762183b84474811c9818f738e0866837000098a00470002183bbd8]
private def c_0_2 : List Nat := [0x821040048991047c498000653903f00004e0c8ba85f00116984ca5938b5953aad956b625901705220a5888f958c29914b99b53595babd7f611dff1c6782f2ddd9b20ac2542380057c09d1796d0ac0015f29c4732791dc9c, 0x2a54a2465620610faef0dcb1d5d2e22e03b175ac619a2d80c0000642d85b000064a72760cd000af93b8a90012716b2a755b2ad6c4b194b2c80b82910423d122d912a17c3f29420a24c208410008d42084100005a25331, 0x6e002aa83a1344017c8370000d001c7041086e4b8340001463ca0e9a9354fac178b4adcc54d63d00bc1a3099392956b1a554eab655cac5b0c280bcb19640dc1488f4fe208b80be08e7c4208eb376ac54a0181d8279ba034, 0xbbc66a905568f0b82c76c08a0378db47a398000329dc3340029c16c2d80006d0182d85b00004c910df9da3d8f005b000939296582d65b005e58cb205223c412242e0105232474ae11c0027e19049c1b8410008d513837, 0x4709288909b2562303d8e81d00015f0e81d00020f8e81d00016a0e81d00012256404cf007416c74c659c28f7214469d3b8839e3a0000260f61ec002441182300003261e4ac000554fca06aaaab478abd5a12720048994112, 0x32e4ae64cd69b4665d30340008566647f256001b00812340001047957600e382ee3b03a1692e86922013c35d2145705b4c942a3363f8e800009d5f2e62140001047957600e382ee3b0a04239ba16d3250ac7f0aa399a4882, 0x44c23c958b72584f400c8d27e0008d2e89ad368ccba627a0013f0c86104b0000273064ac0022f04e0c94b0e800090a24c479a9356aaa748d67ecfac190402ca3ca0e068aec019d85dcf4e382087fd25cfe9e81d0469742b8, 0x936a086c0fa1dea24a380046e9e1ae92b16e4b0b600091d19d0415e0000064695b000bb8ec1ba16c558001405d09292894000127252cb05acb600bcb19640a46e882280001771d80068dd6791a5d0ae14c9971d0b6041017, 0x99e5c80022746a0680d00057d26c7680045e018030005ce0192728045abc51a0ed1aca3d4fa58936ba4392f01f4aa171ccf00c00113a3506a0d40022f04e0c94796d0000c8a3947000a0116a8d5e23b4a3ae051ea7d430d7, 0x3eab491ba81aaa0a0baa9a69c32cc10f06a22089998320045c548073600186c33c63a3e8a6b9430a5e2504a17725e0002423e71249297873e5e00029c3ba614002be04e8be6898300009d5f29530400013abe49a5d400032, 0x2ea45d40d55200c75a724285c338fd17d8d1064c2c2241a3cc719f38930d93f9a778e38c0011746e909409fa2030658ea0d2fa614930f31c663dc7cb819d17dda2ee19c0015f38431e0015f38230a0021dcc2986ef0c1800, 0x30a61cc38003def98be8009cb1441c27440f1b0bc0008f2c91a73515340a1f1c2e5a41e04386200eae0658822666c0a396d0520d44a33c4c20199d8ed2b2ba40d14548c2a46c138512a90b92ca3705e0c18e38aa38c00237, 0x5568f15c20855eb1e4bab15681949391521c63cc29860ca001a1a9016e2e23b19600061da1a9016e2e23b1870002d05cb491044ce2997d8ed1c16924a46c7ec698e81711ad5c2ab47881d63aaf92e19558ab422a4a48618f, 0x6a2504433c5d29840333b2b23b4c101a28a2a46c11727019144aa42e4b280e1b802c33a1049e17252c7fb8b01c5898e80e000a70ef0b90008d40e01c00061e1055532c2d05cb491044ce29c768e0b49252363f22e07446b, 0x503555840645568f1208c710492957ab1568464802f60c8000320c9050190002376484b0320008e42c87180e038038001ef7c8070003e32685e0328282eaa69a70b86a31da2aa2e1688dda4882266b48039b028e5b55c029, 0x1c60380022f1c638c002a05425507180065c338930d600009d5f35b19c001691f5aaa22063882266928d816d55e2344a2b1568530af8fd10a35dca8850008bd5f0d612800117aa011a0016a0651100012208d0ca0013f237, 0x8b4190002424e90641a20d9a93540745a57722186c724380380003448512623cd49ab5553a46b3f67d4100b250200de993f28055a704642b68550415e8e47f5fd96c01c19095a90534aad1e24115c2146b1171a0ad1980db, 0x931265040340009d2358209a93541a00e10b25c71a089300380000e4849d20c83441b11e6a4d58d60820b8b27c725d0415b3fe2ba441d85dc55a529401024f5741971c60010e4433e4fedf6a1915c0018686410a0025b803, 0x3f6039b0af506843a3cc7041125d0dabb3b0bb871847374b700700008eba12525108e001b0a428331ad068fd8b5220fe21c6043650b49056f08e2020421c0017a9d85dc38ca01ba5b83f4004ad23421471800064b8042800, 0x1d39628a742851b229c4940e4fdb0c983f8bb6161541c728c2380e00117d07a1b90e5500002082e2c80745321c761770fd9a93549f95694a5004093d5d065c070000031989f8008bf3848700004105c59242aaa9d235c19, 0xa710f15900130a1dcb7845312502f58d127262ad6066a9cfe2ad9585507518173c550004a5938b5953aad956b625901705220a5888f08f2601020f8ae85a49c911405500022f1402800048990e8701000016490a0b820, 0xaab39609d5bab45526a4d588f125e99f42c45b21abf359c83d054857bcc090c15400130a1dcb75243ecad847234ba0751352d80021dcb706677caf1ff08e7a1fdc984320824420f2c4000efc9c5aca9d56cac9845647515e, 0x5ea605cf16c00003a1d8b22a85b2714e13bf15ca021442c57a48954000550071628d05b21116c00090a2395401d2ddf1c2e1650d53820d8e52162b8ae0027fcb60009850ec7d940234ba0751352c4000074b785c2c929a42, 0x892f4cfa18f8ae8093dbfe3feeb8c7800aaa7d0c54b743affa4ba0208e86cefc7e92a854c78002a91e4c541401d2de3842e9850ed2111a5d03a8b64d49ab11e2495e4f6f4cfea0275d15e4ac974368563f178000469744a0, 0x4e07617718f9a935623c495249ed011fd8ae7a1489780012817a94a31e000074b72a91c23cc2e484628bc18f98811e4ba1d91083a5f4cd8b8664bc00048483905c198a09d0cc8002f05523c98a82803a5bc7085c90aaac47, 0x35a002aa9f443715e44202604fc1d71ff92d252660850b03984b88219a92889058000b49740580b00008d2b810a214004c28763ec2391a5d03a89a99e000fce1aace41486def45e430c08cc8002a90523c80e96f0b921178, 0x4fca04dc2905568f0b80c0146abcb6882562ad04690523e35ca615d2becd99b9bb07abf05180046a14cdd8005746e10fa240829192386c0e2255600a83700004123832ab41639b2304104dc00057c9d8d900087677caf047, 0x11eee051a4629895c758f90349bd6dac52e4708e63c3136000194ef298000645551349f940841568404942f91460015d5553e87d53f2811460a14d34e5de26c6496d104cf06b8ed48c404942f9136002aa9f443aff95d1f5, 0x7abf01e80096e16243d553e87d4fd0978ca26c4b80090f554fa2027fceb8ffc7e92d3304b91219a25c0004799846a3289b2ba002aa9f48ae875ff1fd8c72de4caba3eb30a1d89b59eae14cca51d0b60d29ab10405d1327f, 0x8af1950ece8932f781e83d0012dc2c47e90f554fa1f53f457442897494209778e68af1950ece8932f781ea90482b1c37897001554fa21d7fc928411f54fca0451a4648e1c4d92c023e4245419d2fc66c6009e0dcd09a21bb, 0xb08390e4720b000242c8833c1600000e96f0ba6143b2a91c0bc4e507b3102391a2d8ba07503d000908bc4139ca5520a00e96f1c23cc2e1655566a4d588f125e99f43ea7e8cc99e0b121cd6c7e12eb49740801029e1ae8cd, 0x1460012103d4e904c074b785c2ca3cc7212f388b148514628c0024207a9d20c80e96ef8c594689070890cc477a62b9ef09b14600108a0a8b026c004c287677ca011a2bcba24d0ea95c5b04b8004840f53a41982603a5ba1b, 0x1d2de1703d4e904c2c4702b625c070004840f53a41982603a5bc2e0b125c51a0d43b1e4c52b54e07617718f0b00001ea7448403a5b85892e82212c198270b851a0e1a9216441d85dc63e6a4d588ea493d9fd3d0fedd7132, 0x54eab655ad8963296590170522091308f8773526a95e448351232474ae398004471a83500023789028c5910719a350000b722ebec6680088f120508b20000c82c0a300138e6e4478900fc2c0008d04d21103907a001210b2, 0x2a80000749e96ef4e174c287639a114a05ea7f09946898a424892148f515e7093200003a4f4b77a6f8cfc4188250ba103ec3f950c849124291e89909b3f64c8001ef8064c800109428856491120007be0110900077e4e2d6, 0x2ba761770fb9392956b15c54eef556811956b600bcb19640a44108f44c2845ba8c148c553f3fc07657e198a4000805004952be00018811022000060110220027147798c5740000e93d2dde9c7026456e46cca8900e40cc32, 0x3a074004322f05f6189f42fc000f7be72f00000749e96ef4df19f883104a174c287708a654a05eb1a273cc5264000aa00e93d2dde9be33f1062174c28764c8524229952817ac689c53145200046f30a1dc4789028c1c934, 0x4fc86e55c5e5b081c0bcb1965264148b957220847bb6190074cc99b5b6674df8eb5520594a0743622d1840740000c8d89b10008d53e1bf0008d54719d0012716b2a755b2ad6c4b294a3b0d62b129866c0006d39466400031, 0x956b600b93231e63c002923b1268c7cae31e0014e1eb2640000749e96e2923cccb2a8f4df19f883104a6143b8409ec994478900e49a17e2fa0bcec2ee1f6829089f49392960dc4b5ac540ae1fb2bea9ddec637f8fba312ad, 0x7d20e0f90392a80014e1a41480000749e96f0ee6142e7c6f4cfc4128300f43a4e58f00e105039940bd662ce70411c83a00001d27a5bbd307af8cfc4188250b8aa0a48f332c3a18f31539e4447143a1d0001df938b5953aad, 0x22ccb8e780045e09c194b33940020c45656e7180022746a114228000e905c0749e33b0481cd457d8690d8800a8950cd200085e63cce800a3f48919d2331e0003a41701d3a8620c40011252149e1887c8620000e905c0749e, 0x3b8770001ef3b4770003e57cc130ed0003df03ce98008c11524e2d654eab655ad802f2c652cb205223c41226158891051c63ee8b8e7b435282e12b91548ecb8861d10012964e2d654eab655ad896405c148829627285a10b, 0x11e209130ac4e927a100453f67d22a460896828e31f745c73d4a3142983acdf9a6358dc4e3000938b5953aad956b600bcb194b2c81488f1048985624008b3526ac2093c4d8e89fb3a65f4ee49f16e28c593123a20011aa27, 0x528c50a60eb37e698d637138c000be9dc16ec48e88004e29c93a49e26d2716b2a755b2ad6c0179632965902911e209130ac958115201d1614f4e23c481462c8e317d3b82dd891c60012716b2a755b2ad6c01796329659029, 0x1a67d22a46789706d08a0a8ac7dd171cf528c50a60eb37e698d637138c0024e2d654eab655ad802f2c652cb205223c412261589d24f42008a90138a722684d8e30037a711e240a3164744fd9f48a912e0da0a8307dd171cf, 0x7cc768669de000d843a00e8406c623c4807271a29d5b3bb564fa2483ba0025ba712689c801ac88be902194e13ba0013a49e840115201349392956b2a755b2ad6c0179632c81488211e898561c60c8f4e23c481462c8e89fb, 0xe914672c558e481c620000e9168074206c229184c9c5aca9d56cac956c296c0179623a04108f44c890aa0c43bb1ae2e81f3f6779232474ae07c000323bc778001d33bc778001ef81d03271cdc93f11e240390b028483a40, 0x90e7acfd9ec3ba00106a147de7b0003ee7f8870f58003ba1d22d00e93cf4cd8c178406290520b8e32210c21d8831c08920d3f8fba238394010c9fe9f43c00000749e7a61d22d4178f00e01cbeca87510624e7825514ee800, 0x54eb6156cab4540001f845938b5953aad956b62588e810423d130a1158a31150003df0151280046a89c1f83f00081503c4043c000f7c0e8187d8fb9f88da780000748b403a4f3d3363080ee9e08f31ea394e121c82a44460, 0x4649147a00046e2dd7f245000ca51c9686f48ec0041f2ca8e4004228d0bd6509a8372f211a0005a86e4dc80083e6a0d40005a86a0d40004542141f8454f0d75190a15188cc000274648c8000ad1589b1190009388a96b017, 0x796934721481dcb491c9686423d00014371c331268005a850ca180004c50ca18002e875de923b000b50eb9d7000098eb9d70012817aca17706a1dd9e77a43d0108f4000bd6503d11e811650a3410aee1e1329476b493c35d, 0x476eec442d2294ee8dd0e72d7168703a03f817576c2c35cf1db98872ca0015f0e01c00020f8e01c0002b20e02cae0c70000ac839c738005a83dc7b800ac89107b8f70012857aca008a8dddc1a86523d11d9d73ce3d4f1b86, 0x742174108005a85bc720005a42143a417942bd65023425e085e10e435c5a1e4329472614108005eb281e94228d08eddd8f75a4220b2c9c5ac4f8b5b9825f2f1d035f0ba4bc004228d0330953a06f32e0b58005eb28211468, 0x5eb2801fce19108dd9231265c1745090f52090497ac70ce1e9d00670003d47988910c4bc9f00004eaf9ac92f00107c7a0f4000b507a0f4000910f08f4000b483a417942bd65046b08a8de368f42e81dc109e7776de072312, 0x8b46c60bc798e4311174e121c8781cc3a08a0fdf61fca8689508a2a10a8cd690211e63d033b4e5de208999b028e5b45c90f06acf0030d728a3b4cc92f242f41c4974042000369db25e0014e1ed21e0003a13e10c3cd69417, 0xf8c1c9f3481080f592130e4840044888e800f9c200729001429a69c2e1a8c768668b85a15f3c0d260c00741419e43c609c27b22b9fb2420009a2ee3b09c5391ba16c19c0007401d0824f3d33bb060fb4548db1adf19e0, 0x1ce0015f0660cc0012eb590cc1e9bd8660007be0740c3ec7e2300e4000b484287482f168fe0a39ac6c4798f410c4f9973121c85d0eb8b61cee208a1135564cc592ef16c001692569b5359e09a83723905b3a70f41a1bb8e4, 0x82f168fe03936271a36c479c30e919c8841cfb90047d7c67810abff2422d96925614736a6b0e477c6a194a391ce75de08f71103387a2ab48c8c8888660cc0008c1175683d0002d28d611636bd81ea199c42325564508232c, 0x21c7f26b4da9110e822c471460e4e320e466959f72d242affc908662e81dd890b61accb8440ba18cca5e0ba73721a1bb866000b505d0ba0003d155a46164464ba8b600003a4f3d346e084890748407760c1f68d715087045, 0xd0d4a0c61763910fa2b1ac345980e76fc2ec0002745ed9873800064c647200045e09d2d0c600089c268ba000b48440ba18cf05d39b90d0ddc5b0000421d00742093cf4ceec183ed15236c6b7c67822d1b182e8dc894e1, 0x93d08022a40164745461f42fd1da25c1b42a57d0521d8ff0623e9f83c084c69bff38c8145d8b86862d04113346c2ec003121740582d8486262ec650e41ac3448a9165622ec0021f456ae99c360102bcd63af40df595160d1, 0x44a7f01c9b138c2152b4547e2ffc90cda9ad25e368b6464a414d27858e329690860ef2ec673be24c354c28e031c2d80008501d279e98390e8359970f3652ef8ba0b64f0d745d8b600112223a7440cff100497411028ce8a3, 0x42afc512bff3f84841c9c610a2d8670d0176d75692ef2664548b2b10cc0003a2ab478460682b4660368a988d1a0001192ab482460552b1266454670000e803a1049e7a67760c1f68d705e2d3e33c0084334538e0819fe215, 0x41010e4bb151900840000e93c07de982107a07c000748b505c0749e840f8de99b13bb060f01f68d71b4108669ca0e1038397fefb1095430420001087401d0824f3d33bb060fb4548db1adf19e08b46c60b8668a71c1033fc, 0x7a60e6244472a81d010c642be80219c9542a0840000e93cf4e100748d67da0c039147122239549a93540f83d5dc7626b4da2ad27252ad62b8a9de02ad3472ae312d840005e588448c63a0fd88211e5f4ee3fd44c2c85ba8c, 0x1d020847a261642dc5d81637e3b15a22119c350c119727a06400032462338002271762ec0004008cc485d80004203a4f3d3073122239540e8199fe4c916c0040cc320320023348d40c2d80015f4010ce4aa150cc0000749e, 0x8a884908c798e43122c21443c83e2bc3a4540840000c3426f0e0bc60420000f80e93cf4c1eaee3b01d2104d49aa55223c480726741081926d35a6d156939294e32d68a756d53a37ab2ab5244ac9567d16c44b02f2c659044, 0xe91e664a154012546800048c91d2b8c40001d20b8195ea07c0749e7a60f5771d8374b705d80003207c0749e7a60f5773e30e905e101b17d87f2a1aed2130b251c9c94ab5953aad956b600b90f1720860c1e03ec89635c6d, 0x938b5953aad956b62588e81048980b88f0421d05083f1a08dc5b8da8d71910046691a8224ba7e190c546800007f2716b2a755b2ad6c4b102e3a04788244c2841087401c8dc5ba2a8d91990a3fc40f2613f0c862a36800021, 0xd60016a06b0ca1f5d08650000983e87d0000c408010000030080100007bc720e40010ba000e43f5030fb9f28243900040081e7e6061f285304902c987fe819efc8c42b1c8720008a71990b0e000127a101f63f70906d000, 0x1ce3cca08e70000c9a58f30000c99d0e70001d20b81f01d279e983d3b0bb80cca05eb28e52c182b8ee80849c5aca9d56cab5b12c47408244d1ac0b88f04319e2a0e0158116560b75181743286b1ac50467b300fa00019346, 0x1e66304387873e1e00007482e07c0749e7a60f4ec2ee0332817aca394b060ae3ba0212716b2a755b2ad6c4b11d02091346b02e23c10c678a838056045958194358d628233d980f30012716b2a755b2ad6c4b11d12b095180, 0x248059950871ee0011a83c10e0000749e7a60f41087403e066518d0ab09206d4678a91ae100d31c039108d434a8955312634cabb422c9c5aca9d56cab5b12b252c175eb281771d8830571dd0100fb1e664a1592a15473ba0, 0x2e3a0478824488992b91948e410888008cc430228ac48b395030b67fad84fca40288410003e301c7803a4201a705c0fc9e7a60f40c8e3938b5953aad956b62588171d023c412249640863ccc942a73e4aa94012155498fe, 0x11ec905a4796862e0680000e905c0f80e93cf4c1e8191c728e4e2d654eab655ad896205c7408f10489113021840342ac2481a636a35c678a8380560e40f03dd0b15b9c132088a4620845c3c0009c12716b2a755b2ad6c4b1, 0x3b11ae36c678a8380228e4422342a1a544aa98931a655da1f63ccc942b2564785543d0607995c1ceee80807d0001d010c678a838236c6b0f003a4f3d32b73803ecc842a87a3907d0012716b2a755b2ad6c4b11d020913017, 0x96205c7408f1048983e80e93cf4c3c4203ed08c680b70e905c1e9d85dd2817aca5830571dd0109581145628c0ba194358d628233d980d60001d229c7040c8224b8d00001e00f8199472941087482ebd65000e93cf4c1eaee, 0x93cf4c1eaee3b0f8e104a39392956b15054eab655ad802f2c45c8e810423d130780fa7da0c4232b8ee9db01003a3411b8b71ad1b212466428ff103c982589f86409862ad0c4b0993a60400001f03328e4e2d654eab655ad8, 0x158cb83e80046e1d20b81f01d279e983d03238c5dc9c5aca9d56cab5b12c40b8e811e209120c40431b23313f4291ea38bfc92881e4c0f45722dc3c07d0008d5138590f00002c8c824ec002c8000421d20b8195eb2800f80e, 0x1ac00233464218114560d046e2dd7f0d0001192334e540c2d9fecb9644d84fca4007327a030963e505c680005387b84b0000e905c0f80e93cf4c1e8191c62ec6249c5aca9d56cab5b12c40b8e811e2091211744c2dc3e90c, 0x6b4340000bb938b5953aad956b62588e81048983a41703e03a4f3d307a0647181711e890620215eb2808b87d8c88524a8d00fa002330d02091ac6b23716e8fa101fb7fa7783c2086c325c680008271452103828882611468, 0x1c000f203d0320003a02102139628c7816c00629c7040c040000bb938b5953aad956b62588e81048983a41703e03a4f3d307a0647181711e890620218400403ec798a65f664a153f7256358c32442b0860d002000013abe, 0x42000f789f03e002863dd00904639c747c880d0bc1d3e530270bf891117c0fa0e7d10ccf8804001175fb9f903e0000749e8411a09a03d8453a8f949f9a935624c4b0208400c80080d021008100000383a41703e04001819, 0x956b62588e81048980b88f9652b252cc287706d38a729b53589a2ee1ea7a4f508a87a2843e8f21bc41958ab44423383624920ebad6dbc948ef70b395911400013abe6ac1f4002714e44d1fbc0a3b0bb92587400007cfb463, 0x3bf2716b2a755b2b255ad89632c80b8e811e209130b711536cec43d07e2844f811086ef98a9b414c329b7a94344530020001420fc5ba379b5359894bb13ee90ac99044891c6690713e0001934a13e002141df938b5953aad, 0x8d882cefc74938b5953aad956b6258cb202e3a04788244c5791223f48c91d248040009c5394da9ad4b49a26e4eb301201e83ea7c225c49484fb90abf17fe865058048e8f4d1ba149160860da0f8ae1d0f942888b0ee611f8, 0x8c48de2f41a0431252103f7f881e4c4994fc8602197016e284643150860000a043102b85d32e897010c0000c2dc10c00031028050004ea3e07e8fa8210009c53952d2689b93aa403d0010f8c9f841555214193f27e83e41c, 0x57918938a729ad36a6f0430e881a4c2070451b40f8220007bc1102200125e452180e8000f452d2689ba602754800110702f0cf2716b2a755b2ad6c4b11d02080b88f4e29ca6d4d65dc7625295c78064c01bd34191d106abc, 0x3a67d4f80d389306d2101f7f90690383f1432613f0c862a0100048691283104d1f8e71d0c7c2f3e327e25c1c86712a073f04047f4fd1f748518a0ca1541b1fc21800a5a4d137275480011071933d1300178037a68323a20d, 0x3f1d000ce091a854114668c67e000800919002642063f11881100041939c0f8004e29ca969344dc9d6602403d135a6d00441c64c178039bcf4d0647441a8dd5e4620cf2716b2a755b2ad6c4b102e3a04788244c2dc11043, 0x1762ec002714e407133c748e7302710bb000039048398b52817a89f14c0026143b0f8229e889f000a70f288a0001b4e687c0007c8020648000880000e3ff50c00bec4213526a8040007a2969344dc90260275008191e9c00, 0xaf813b5c1e6000192be4c83c8004c4938b5953aad95930a1d8ea2d83900006d3ac3800019d1ad39c6d1788827d06f0001ad39d0c4755d4836158da0011da3ba0f1ac0025bc001771da73ce892c8462b3ed3f02ec0019d, 0x9632c80ba1b1bc368740b93cd2360a88211ef45130be1c0390620f24484743d8f430c5f032bab47679dd60f61183cc328003001a0980657523dca18650008bc13b671ee001cf3aa3003d0001d40f63cc922b11d83e96307b, 0x186488860d0208001771d85ea6e96e0f40011583d87b000fb69852ca5e1ec0000e5eb2800cc9e04429938a7233a0e0324008410ee611f89893160c49c94a5756b4762fa2ed5398a4f682d56c889052b255a1242ab61fe3ee, 0x380cc9e04429938a7233a0e032400841491342694d54a832c5a41838e0c07b3c07d8e9a2e8d71b633a1242325647bf182a81cf5a053e925d0a4418283d24e2d654eab655ad8962ae5191040ca001740c41d020977a24, 0x5281342c000064134268003df03e71cdc88f1201c8583e8285203e833a1321944b2302d0842fb09a0002604d8ec130004a54fc74e4f4202229187f2931d64a40b2db10e3b1959120009f8939075fa4440045a2ba5f85d904, 0x28e35ca59572c02e4f32467264444705800028e2444716432088a4648e4909487156cb00628a82260015d1754486c8412d032a448002ba5d028e24447841272528e8960b58412d802e23c590c8224ad0762db37e3ac0b246, 0x8302c8899b25a01c5a199648e2a886918210d4889800494209b00816babbd691110000395d2e807111e24066928ff05199d80127a101f83c07da320b68da80903c328972624cab90b021489113050d39778a22da2099e1b0, 0x9054d290494d804088258e1bc3280001d2780c822840192000a607067432c47890199fe104419060fc1e03ec162320b645d1b5253601028a041111226a4120ac70de1600000e40f2664c44789019a4a2028966748220c, 0x2320024f0655750811e2ab55eac47f2b4534a40fb46b8da81cfbc9893274c8a27e2523284e2f92280011a914228000f79142280020740f07845000032adc44c000321562ac000655d0905482cf0cc2d8002b853201d6c066, 0x3e87ee1941b4144b0000382fa7708bb2c25e00235c5d3f65f4f612c0005a4b5477254000061a02420008c838840452319218d7174fd97d3d845000206930ff5038d3242001fe3ee2291888cc9840e7ae309190008190dc5f, 0x12835c399e61f29801aa88156069518e028c5c889acc02c465001148142e4ccbb7242585ce92a2587d8f046b8da74d171523587d0ac44b72453c8a00089111d002ab47819557ab420e0e4ce8381470820c4632581148612f, 0x2c4a80006d3904640003845c1782f0009a93542c2904822d93c11400ec248a00001c1957423c5745b446aab55eac520a9a5201624f0190440e4cea130713526acda9ad12223c204f0b1cb800726e208ef9564acafcd8029, 0x614b60624b196405c890e811e41c6a1de1651d8bf0d39cf060fb1f78d61785cbd02324a9a1a9432c2b48ab525f649811b8725800018823046000368230460024e2d654eab655ad89623a04101711f2c8624a51243b0269bf, 0x3e807c8ac4b830becd31f60464da36c3b9846adde0d4000d0cd50aa6e24d8000322e24c00024a32a4bc978000628a49780001c4524f0190440e4ce8380b13526acda9ac28e244478412de5cb22006c264e2d654eab6564ab, 0x5a6edce593e2880011aa275604f8000270645d89b00015a8a0378df5801c52391821ad486f80001c0e41c29418cceccb0b233a28e2444793d08252a571886d95f9305b6b652f0ef9632c80bab41d0798838d43bc20a3b17e, 0x36c37c981445744d87c8915aa37c000ad4501bd6007148e460869086a4510002946863ac982ba5821bc9800093c540411f73a6d0c56a9418ccecd536f34c37d5d1441d637c00082528d0e4f4205740249b2231f22e575ac5, 0x33a84e6a4d52ad1826922e0bcd0e358ad4ac0e14a0c6676658594da9ad11c410df6c012d42aba2240245c9150d888c0698233241ddbb52242ca5b884b00009c1900d01a00117827064ba11004b096000070825283199db43, 0x2971dd0510e087182438343f67b0f584b0000390998a9ce82e6946191092106d598bb56c5684551852c004762fd39ca30003df03e240393e8fa0cec329ce37c0000e8412780c8228901608a0d43be7da369f73a67d225839, 0x2282c9a185833a84c51c4888f0820c20c1be5184ca371cc52e3ba0a22a43a4383c4547b23103c0008d48103c5ec0f00000e25e4524f019044a506333b164d0c9603933a0e051c4888f3526a858840350ef9560970606f946, 0x89111e6a4d50b0d0d4a0c66762c8cb04b2342155d4a52986d875adb07852e1d95e0780021049e3ed1ae368ad3367ddb79d334c7d22594b0000382591a57421652a941d6b6c762b45260589788293c064110390703199d996, 0x320882c039071080fb04b22912223cd49ab0ed491df3f057a4e0c47eeb59072a7910ab655ad896205c890e811e52ca900017c284a594b0000fc2890723abf0a58000731d9170e63ef1b42580001c4524f0190440e4ce838, 0x730c8cecd49ab36a6b0a388e2084909516842c8b06c48c134840165f6d484384a0908c856c5f45830043077976c2dd20680900001884a0940024e4a5254b588d2e85743a033082050884762db37e3ac0b24609a4a80049e, 0x33b36a6b447574120d82361722e0569820e441c5599976e03c9084d5623f88aaf66a404994b6f01e0001881202400006012024000859166a41340003101e03c0000c01e03c0000e574ba0950855a06c8e989c165120fa44b, 0x1e928c49921041bc3723d57e2a49b9846783702a0481a22e82334501e0011384608c0001383252e1200000e8412780c8222280f0fb1528da7dc950855a06c8e989c58e2c81c8589a9354ab05e4ad120fa41b8651ac1c04b, 0x33a0e2244470b1080fb04b2a51ae369f73a67d22592a10a03c1417569cd74888b81442b5692ba2dacf19d8ed48c1348380f0010824f0190444501e1f62a51b4fb92a10b120e99f48971ac2c03907012cce8a388eb41639b2, 0xab22c85bc5dab61145631201e00007175222ba1a72ba2dacf19da4622e3b41423741884e73a0b3142e2444d241a9222ed5915a436adafe08a12c0000e41927a1020a21c10e304870687ecf61eb0780001e11493c06411039, 0x40212c002d4a100f000019078064002d4a140f0002d4a120640000e93c0641105801efb2a19a44275160900f0000382c49e03208a1044789028c1c83833a4509600f830830a30df46e3981e47786482cfa46191092025a0d, 0x89d1140c9f10b00f0390380028b909a7b4230543b9fe91efc4f58190000ecafc448288203b8008451a24ed05a0c1c80049e01f3aa271f189842512a010b00021146893a03e4f41231f3aa85d058991380cd063e20f112909, 0x8d0c5464b434428e062a1f4561c9230920fa3548d8a3164000193321460021146810c33079b041a42480056420621800108230bec3900044e10821000a3efa10920b7e21600043d88886c1e00001c12db080f93d3aa85c4c]
private def c_0_3 : List Nat := [0x127073ad654eab6564ab5b12ee5886b0d60011385a0b4000070ba0240c01181630615e4e0e75aca9d56cac956b625dcb10d637c002350ae15c0000e83b30a1d8110842c809030046ef069000062a70180300009ecc5422, 0x17c03ce998a7f886c6f44c6c20f050a7b07e1606d48b9301463143f4e29ca0ec9e840349898a51bec542d01610e15c358851ccd0d4a12f10439d5d0091fc46d938df000d811406f0e4b01238711ce0002b887138315858e6, 0x45c9ec2581983082df8a157f803db0a0c7dc0f0e9c8831486c6f44c07e1606d48b93014538a728451a2100a117c37ccb0b818a3991c01643e2e82d22b1241f46ab2f1464403e80001c8b81c04b03306105bf142afb906488, 0xca270628c055eae958ab42364089234f0b00000700f3a612c0cc184188b905c88070629f8a157dcff10d8de898d864c43f0fa0a1a7111144ba15d16d678cec76a4621028c3e80057c09c518a30004a064b5714600007038, 0x8308320ec3b6c274d1720b315221f8a157f8fb90d83c1bd1302c15e3be3124e2d654eab655ad896205c7408211e8991214b0b00000722e07012c0cc18416fc50abee419221fe21b0b074cc50da9170813d87d520a6955a3c, 0x430fba45a001f80010f8c8142ae97422416e9192386c0e2255600a81be000839270fa2dc0002757cd5c3e80046a89c2c8590007bd6a0fca44f95f31daa462dd069175bafb90a3fd43a1664b85900003938a7207003c25819, 0x5b005c5cca52a12c4740829643c889420094051db81d332408048ff138be40a000938b5953aad956b62588e81052c958a2139495c8d902170c70559032040011a903206000bf8532060002999863c14c0011201eba8a58df, 0x4172202cce71d020a564da9ac84c2c4c26c23f22203c4fc49c6421d7dcfdc0a04a13a1a03eba410c619918140012716b2a755b2ad6c4ac6c2c04430760fac1c2505d2864c5bc84a0000983a84a00003a4f49c5aca9d56cab, 0x5b12c4890c4070d861020b3152202c8148871321e1f40780500000e0960660c20c4172201c18a426d84078147f925d0c21d917111000140000380784b0330610641d3bf0ed38a722bc3124e2d654eab655ad89624481c18a, 0x83b0edb0c9e2bc77c6249c5aca9d56cab5b12c4890148ef1d90532446e45c21c870947b1fe1eb0f12600a00090f081388388ed1de91a0d9c47f21f43d3e81280000e01e12c0cc184190761da714e4578efc9c5aca9d56cab, 0x25e6584288222439c2100001d30a1d8ba0240c011816306ef02b8110d6c4c2c80007e2850dc9817c14407c20296ad08411825028c3eb4314e399898160842e99785800084509477094000070584e29c81c00f0960660c20c, 0x7dc0f0bec8831486c6f44c07e286468da9302f828a7b09518a1fa714e5080210b20b46588b2ba6c0204d92d0084000aec764f69c5394228d02c8cb0b818a8e10fa2b124bf1978d50b400138a72084169898160ae39835b43, 0x4360f0288be9303686f48d5d51320a8a107e1612305908447c922fc1e6315a192f32c325158d21981682e81400107c2e85d000b50a895a6721740002745ed882d00001cad0258198308301c0142bb1d905c8242aff007b61, 0x67837076a46084578ef81894a0500000e0708300795d8ec5f50598a87f222412157f8fb90dc981bd130840a21461080000e4e29c81c00f0960660c20c83b08a343610285745dc762fa82cc527b87f2224104a42aff1f7462, 0x960660c20c83a0e00a2905348f12086516c9e0b82e8574b1c038822da77cd802911a574f30944c04de3b035034afd518732e452455acc1c06dcc181400003938a7201e12c0cc184190761db610280a0bab4e222ba15d16d, 0xa70542c08b0f471c2c94a054001225641e2164002be7021600041f0a614c0006025ac182980046a14c25000064108210005ae8b5468915d6b19718ec5092d14ecd00840001882a054001179730520014e00500a0000700f, 0x172ed4cc81d9623a04122611e0a6594ac0330610641d877309de0118451a210007122a507f2575263ac7c8ab5500596dac50545c8418ec2721089f2b4716accaa92e7443a8b3bd79ce82e1fc8991024ccc04a376c9cbe179, 0x1370f821c87902aa88e0526683a8711120220000723d6861f0453bc41939d05bd691322025166180e89b606225c4e9af04a001226441be0940001929b0840000749e0282282580f00b294db1500f92716b2a755b2ad6c017, 0x938b5953aad956b62588e81048980b88f9652b0258198308320e87c1150ee614a536cef008b6193d08200150172ed4cc82a6868851e898120108760fa156aa56dada37eb192b88402c8c0253c5274e2c973a22ccf5819a0a, 0x9d5f019032001fbbf817c475a801900084cfe42e028000070118451a007c9e0f88240288a5d92961dcc23f06adf93bc4cc6d9315454aa6912a00500003a1146893c12c0a0114cc84d315434aa9500880001c03c0a005, 0x1e014c7a714e508a345244d09a53552a93c9b9b0814a5a1ed0641d3bf2716b2a755b2ad6c4b102e3a047c3b2bc209122263cd2ca529b60226acfc05e3eefde0503c18930a101f66868844c0ec1f43fc0cbce3e939e0a819, 0x4d54aa4f26e31e0e008b6101f0826b4da0294b43da0c83b0ee611f82bc77c2f3f79392956b1ab36ca9d56cac956b6258cb202e3a0f30827783800c8181323f92b82a55136ce901900009d5f02a054000448f56a00a80000e, 0x8861166444d1a60e0143434428e1208c363e260250ec216db4680e90940011c21f6860a15d0814a21b9638d157e624c9184086101a284a00089c200400008d51384c086000fb1f88500a80000e00a9c5394228d149134269, 0x40d25c4c0ca6d06a0298070a6000f7b690a60015d133102444328b50961300014414412c0000e6c20660049e2a0014c78113c08b938a728451a2922684d29aa9500f8400aa751f88b48303da1292a7da359d33e911213a06, 0x3f034d998821543840298f45c9c5394228d1491342694d54a80782a9d51690607b425254fa44484f320fb4670a6a414a0c32403402980001c128028116c2066001e045c63c5ac9e2a06da101f63f11ac0782a3a67d222427, 0x1042d455058096445740665de128003331041642e88109612c003331048ad740664482540c06c0ba0014d06516c5c02c800528dd47585800012999a2b10414da71116a2ba0332ef0a600007011094d840cc003c074e1049e, 0x8bc138326c03e1428915aeba15c2ef0d4b1c480790960000736101f0824f0113ec066001f88d60a8f01d33e911213a06886014c7c674e29ca11468a489a134a6aa553aa2d20c0f6846268d345c0e0db04a098ccc29a2b, 0x50d0d10a3846c2546190b0d83412312200a0011936094a214892ba5d084a4a8a2170130411950a6d38b6b3c1ae3b52304d210130000c358e6089110c1a014c0036094a214892ba5d012d77a9401230c902231a06088604c, 0x9c07f80c80000b082751f48900440000e01f27a104226c31a0089f600a9c41c18f4e5491342694d54a80cc003c07e0151d345d16869c678d73a8fa20c8891361387b9908190944392f254254a56c0215742ba5724491904c, 0x46058c19bf94a3b0118004820a11b8cd0540000700502312e6a4d501f27a104480327ee0ac1b8512de22c4443b0da1ea095250c400ce03fc0640000e00b12225cd49aa03e4f4278350525bc458888761f437412a4a60001, 0x48809808010000788e81a9020f4cea9b5778040005104074440800083e00801000841278f844b89327c0124c02105d080020000380782800a904ef0118510562601907e28510c4b2108e1a18380551d23b0b40e42e809030, 0x81c9024f9f07d112d071fe7e21280000e050015209de0320462580f8988e24f42068626110cd49ab2ba140230722280121093e040fc15f94b18a4a1501d87f8e00c16da0c00029c0200400041f0200400006d01804008000, 0x93d080181f603e0e50804c93e57dffc623fc07c0000e03201408c4b01f1326a4d593d0801ca1093e57e311eb3fcfc42600001c03c1400548277808c4c0320fc50a218964201c4320551d23b01f8ad16e0c04a03e0028fc0c, 0x1f1308441b8512de2283007e135fe15f3bf294761bf02ccb4230460009051c02840e37e4c04d00003a5b8059a935407c9e8891210ec3687b06904a9240c0e13ac317f80ec1800001c0a002a413bc06408c4b01f1326a4d5, 0xa014816b1105a0014e03105a0b4002be6fe1780002757cd502c00001c03c1400548277808c4c07e286101fb93c7d910c4b211395fe02a2be8022846342614c002412248e10faba5d0d0c140950d89191090d00a77808c4b, 0x9c07f81680001c1192091247087d5d2e86860a04a86c48c884868053bc0462580f89842054ac708527a100981420fc29a0709b2de5cb2283a160018a50c24d16583d86e9f42f07c114008a591e93e612418ab1786657e3cf, 0x2312c07c4c3f614c6fc980608050046508c000140054827780c80f023131f71eb2971781800001c015209120508e10faba5d0d0c4a86c48c77808c4b9a935407c9e840118fd82d89109e0a4b788a0c21f437412a4a60001, 0x395d2e847087d20a216860a002cd49aa03e1011212a1b1231de023132259080322841f81f05a34e5b846046840afbfc1bf260180451584317d01f0009048902800a8e10faba5d0d0c4a86c48c77a1001f05a34e5b819, 0x90aaac263f309e361f43f47d42300001c6760c20c08a0000700f5d007c16c1d10a905a180593d0821446d9d40e49519d3ee8320c0300000166a4d5877308af0ea0464d01c10426a0b40000e1d530a1d87c114645d1023, 0x37eb6c0b0eb48c0b418050072009764ea09b27d65c374fb12c201d323c14884019142bf0600bc90607c0042093c7d80782d83a0166a4d52680e0019d85dc65c9ec0008b3a826a7500312e2284a0eefb8280000d31242304d, 0x5480d5431130569e4ef01189912cc201920f3526acae93d0801c88a420040af8d38c862c8685e0800011382b056002b200a014001681b267887c54aa51b82402a0300009051c2216860a00280f93d081742ba03e216528ec, 0xa8a9024035670345432f3226bd015d654f2778088198982841f9070800e021c320541363a0b403e0025531609a0000700f4820a1a181f6c0205681b200a8e0372c747aafc9b8300fe87d108a9456cf00505409094468884, 0x900c0688840fea913c835056a188982a00088415241050d0d681b247087d742ba12a1b0200002342155d4a52983b00d2da0540000280f050d0d10a3d4709050fa2b03ed8040a510dcb41639b257e2a49bb3c0600284207f, 0x5660c184d49ab125081428b50650484d17b2154585209a0001424103f5544d28117c1454584d0000381588a0f92817aca17720c00000c36a0ac0023843e8ad20a3d442d0c14246054b41638c448e6c89bb3c0141502006e, 0x102d0c370a9678b40d900a0a81219c2f35e95946881faaa269409f34800891f8430385f8578b40140000723843e8ad2882847a884150db482d8040b430dc2a59e2d03640282a048670bcd7a5651a207eaa89a5029083e08a, 0x9a14c0002a03e9091c21f482d0c14360102945681b2015130234b73bf10c20c4409a02800555135235014969281c06184d0008e10fa5109a9c49a2720153107a1fc8b40280004d2688e10fa2b4a20a11ea2105436d20b60, 0xa22f97b86000007d2144c08d2de21cc287602974555482150890ea0464d09ac3c0787d0bc05e0a80005d8330bc0000fa4289811a5bc43054904140418881342a00003e90a2604696f10c052e8054904140853be448dc444, 0x21e209df22604a4ac5f30b182309a18250000c4128250001b412825001276822098790e6502f543227e308680001500fa4289811a5bc43876028150284835544d2814e24d13929235a57a1e498224400300610008724411d, 0x485130234b788614c2a06104611e2249804a14c005553e87d540a42421269768d995c9950149d4c724a485044c47f509a094ab04a14a54a8a816a20684391864443b98477c28c9c94ab58d19ab54eab655ad896205c7408f, 0xc214c0fa424e24d1391fc3e7125200223fe5080e3ed7f706635a0c28cc3506c5f9100d10c86800014c0501f4710ec2a2712689c94915e3f87cd200223fe3740e3ed28c1840000e42126a574a05ea27c2a00001c0297401f, 0x41214c18361050269408470c12603a8004851753a1428d81ca214be0e600023a079301c8002429cb04c23a749311b103870000088ff86b0dc000f7c010d6000070530d08424d4ae5eb2804507c014ba0c898173e1a80000e, 0x23c1485f2f70ea000070530d08424d4ae93b4103701f0c2d841806a0e0825210730eb25e200780e60012121883081235c6d4e87e90f45f0ec1e0003e29306290e8760000380f82aaaa9040506a224400342109352ba4ed04, 0x5740a80fa81aaa905108610d08424d4ae93a0c2824a54123b0df8160d4448800738c12264387523c14a2fb263f61840000e03e0aaaaa410141a8891000d014d0849a95c0c15d22194a3b0df81693b41104828134a0644c87, 0x6901a00000e470d0d0fa2b54eab655ad802e240052ba443294761bf02c0a0200a95c407c15555482448800618b414c4d281412190ec2ee0e010c6ec748ec4617b0b42fc5e2502f57aa508fa46b8287ec2000001c14c05040, 0x1ba0723b17e4189ed089e80800000501f4a690aaaa388d0b3a114492847d209c6bab4376af1fbaba1a00001f0555552080a2244015d22194a3b0df816081210340400000a81424103f5544d281470885a1c8623c1497b8be, 0x14ba00fa42aab1682005c28504e0cc6b0d11a1674223e87ee1b41441a1000000e014ba00fa420b818429a090c838e001f33e4071061e83fa1a24b068000848ff4330d0000070618b414c0501f470100342091e87cd20022, 0x91e1e0002410502f83506a000038398409850ec30853940bd66289f0bd22643c778ea8383a8000800297401f485555208288d04d2422ce84408e249123e90d85f06a0e60000f82aaaa40014241134a042891d5ee1a800061, 0xaaa8e0144490f07d026bf037080a72c8c92a3750ac7641321e4006a0f00000fa534855683c4194e956c3c00001c1840f9f3485126252c3482028890730812de002e84700a03541a4e904c6ec31856824dc489901230570a0, 0x86b124f98400c29f61c4857e6b0d06bfb75c8683c07900125c3aa1b8561e00048e92e8090dc8d0ea0003080a5d116811a402081cc00061014ba0200730ea1e0118684804102000001c904051120e61025b8615d00a80fa42, 0xd01a000085014ae910ca51d86fc0b2e80540a12081faaa26940a42471124398682690d4119428271ac3c91e0a41ea1b0bd3e8bdcfa9010e60002002a0509040fd55134a0510b431808357b9013ea7d0fdc140f40000fa42, 0x5026940a38442d0e2d2091e863e528701d8374dfc7602c4613d8ba5ec2d0bc0d30e69d039466918154910c55f01c80001f0555552080a0d04488006105026940c6b8c87ec58c660aa4897c073000184298738443923445a, 0x23007d40d55482028341122013115d4a51d86fc0b0436860a163ae808463d1c21f456a9d56cab5b005cf33d11c02acca31d98c0b81aa742f6ec81700004e0c81702e00003a114686c207c155554820283411220018429aba, 0xc24123b17e8e89ed08a0c7da10c0000e482028341120c214c0fa428452817ac680e50ee6109f98a17a3bc754f60ba0c86a0860b80048841d1de3b21690010c0000e0a6bd65007213e1861146887730a6285e8ea0a910c77, 0x9040506822407d214190d40ba249f308018429a38051000f9043901221813ae3fb25a4a0a00860000701f48504c171f30a6186001f208690405068225064350404121e641b02418861ef0430000380f80a0d08e06e82e, 0x44304e0c86a0872dc3245a8c84d03cc369062f50d07223c7d1062f77bc124291f207c0591640761c8098bc9516048d9a8430000c4248490001003082848207eaa89a5028e1a1acd4f68390abf390b2545e0510aa31585872, 0xa11c24103f55521253054029740530c21003411205c7ce248434e850aadcb7ab5000fa04d3e47d4dc1fa9cb25c6ebae8a47f53d80a0000380f82e3e68e1a1a4289227a6a4d50555552080a0d0448800610a60a04d281, 0x430fc10149591a86e4642a42a8362902a0007d4f8c578bc809814967e0eb8ff02a000038054c2877279048fb3b0bb80e49c94a8316b3ed54eab655ad802f2c6590071d0a414a0821d62456d8ec19cbaded1fa45cfc50901f, 0x41d0580f80001cfcd6720c430f782180096e90a1102e8d110ccf21c930100004c287708a502f58d13141700001d2de4f2424a69d2add5aaaa07e3413407a726111fa9a935624c384207d01501f0007d4f8ac37dafec15075, 0xa69c49a01c4e4831f6c395241840f80048494d3a55bab5554fa1fd5867d64b1fa4250583080001c8268243593a14c0044c8920b82000001d2de4f2424a69d2add5aaaa07d810409a9354f9c493e87d4fd043412a492002a, 0x4194c10f52f7fe8482980001403a4f2424e807ca146c899124fd2f5844d86342091e838d3881c45d272528704e48316b1b63f8fb553a7b424ab508bf19592ad070185b10e40bcb234a7987c8eb79807c0000e93c9080f840, 0x5201c2214c1d6ced481965b61c8d319b6de110000a1145134390000186bc380000721143500000b08275011072114e99f63ef1b40880000a03e264479d41a00000e03e9093a1428d9132249fa8451a01120933a1151726e, 0x36ac55a3b51fc4a40eb2b03a0011381b03600032ab90e00000700a0a70800f80501e046141f60d527ce98d38961a26a4d52680e1170010067617704a88afb83b8679ad36a4e4a55ac68d53bc055a1c2564ab0a0b600c4b2, 0x15a5b42c33c676160002b148c418868580b00015d2e89302846401d1043a11b195570b1d681823642dc0e800574ba24c27e43e8ac6fab85332956c1502b805c5c93278c074759c3562b687601d001294a81f55b6b64761b3, 0x84000640f6574ba06ba2b10437d5c29994ab607588c5b6ad8761295681cc000c81420fd00c944fcae9742b148ca508304216e3143e9b259eae14c8b35b0c147b80729c8f421000574ba1039f207d116261f103a0a1a70a2, 0x3ec1aa4f844412724341d303312e6a4d542057cf5c983f6ffcff4564191409faea7c5251fe4660042283e0d302f2c4742b911e16021042000805211091ed2515caba1423202107318ccf19f0c529ead82d129166ad1158d8, 0x10000a422b0b03b8d81471b00d8440b972c0d80022706c0d8000324441600000a10b5964c3ff7c43202c01d4948ac412f40debcd63b3809c1200e80006409c2704e0003d8462b61a04982c00001c14c0fc2000a03c08c28, 0xd057cf5bff3fd1590645027ebaa4a3fc8cc0084507c1a62b40e8020000748880803a000fa9d388d2664c2ba5d00a0bab4e144d44b6b3c676534b00ed48c2dc1b06619620804058010000d81471723e8473960b0002b2008, 0x8ccb2c1fc984fc1c05f8a20043b9a481d290124292d802c0a14c8876ba3206fb150deb016097f33e18d9f8020000c9218280012a98c01d000038050420a607e1000501e046141f60d527ce98199a9354222103f712d049c9, 0x2b8a9d56cab5b12c803a905282fc568a22983ad6d9a6336dc00100001cc8a5c88a0f80ace23bf03a0000700a0a607e1000501e046141f60d527ce98199a9354222103f712d049c90d057cf5bff3fd1590645027ebaa4a3fc, 0x320a27503e0427f430c164f71cc108008991392115f00a129f70280011341f1f189874d210190320000700a03e14e1000f00b3526a86802312e141f60d527ce98191a611104a10596724af9eb7fe7fa2b00203b27252ad6, 0x9300f8ff0368990de2b0742be0d8001348d10881ca215689f86412706e0d9658693e40e8391070fa0d80044486c86c1d00046a89c1b0360007bc1b0360010320683a1344017c8360000080fa712689c8cd2923f011411001, 0x4131a01ea5f8447c8fc4ae9a935508010938b596c2d202f2c4038231d0a408908211e0241b44a86d1101f44586e874048001880f4f94688449f41b0378981a22184d08e0d8002429d47ae2595f06e0001e9f28d108a2348f, 0x8d108a6a4d54211680ac0095c0f4451ce0207ca4e4a5032b5953aad9572b16c02302f2c65902900e060742906763ac8905f06c0400000e03e0081088a4120263403d8452ba6a4d502127255ad655aa9c0100001c02a5b88a, 0x3e8fe2901f0013940f81f000ad158c8c92e8549485b92a1549132803e0000708a0f80acc18150000380146807a056114d49aa8400849e7e7555212534e91261ad5bab47d0faace3f40aa1c41660482d0c3de0200000700a, 0x200083245a8773080ac9c5aca9d56cac04607e26449940bd4108210001f0453d1042000050c4aab2716b2a755b2ad6c4b100ea408910002e3a252cb29580607585f52605814b3b48494d3a55bab4a04fa1f53f413423ce5, 0x2000a4f55548494d3a55bab40850806b14884c154348240da260548bf1b0fd21e0740a8000769320e80000e004085080a448494d3a55bab5554a11f40a836621c3c4040962bc984360d80006e8987f4fa0d905400007242, 0x7f92515387055a28a55cac5b008e58808088320040001d12716b2e8960b600b88f1049f86222424e41d7e844000009212740420da2fc4c0a8108004999300a80121d90e86e7283a314836169f10720153a1fa8a40e80000e, 0x8ad46655cac430b6011d1a8df2c414807188060198e8520cec410fc06600007002910108078050d10f66a4d50720dd0803a0000380502a0052624c83a085080078050d10762343d9a93541c83f02a8412949f939200afad6, 0x10290322100100000702a0040201d0334849d0108368991242a0047d91b2a1a1e4270480400001c02a1000f00a1a20ecae9a93541c8154208e92949f9d40664e4a506f458fc1d389d0fa22ad690545cafa1d54e7f9fe2ad, 0x9572b16c01802f2c6590074ae3e5498eb3cc3c9480167a2f30890e034a4005582a91024c8181f00083905c3905400121008268009201f3892410111ff284071f689728c0840000296ed860e80f48450a2481000003801010, 0x3d00bc08000839164ff021001226440d64e29c89a242aaa67623d244d09a53552a1bc1ec0a2129040500000a01ca052155502002138a72004084c79fc940bd62d43b9843926205e18807e4e4a58ef1d4bc2d636c62953aad, 0xd00e20e90487677caf49c94a3116b2a755b2ae562d80312c414807676a406a0722240040c9074260fe3a23719a008000100109c539002aaa90929a74ab75680fc1d89910e1e1f43ea5e0fd05e35b2601021c910050108d6, 0x3327ce744e3a6130afc8f8c47f80400001403807c1d8760166a4d50d12781c1043be57a4e4a5188b5953aad9572b16c0189620a403b3b5203503911200206483a1307f1d11b8cd0100000500e00402138a7202127807805, 0x2bc6b4a04988ed1d10e2139ce050f4010000008050084850765bc43832a06aa8159392956b2a755b2ae562d80460625882900e31023b3b5212604d1120c04000800001c00a1049e01e0143441d9a93565b808072841294ea, 0x94a01d4a0eb5b63b15a290011556588171d023c4d24283304d408c42804023b20e91024c288be5ee07c000028769c53901001090a0995e1c84100a0000040380424283304eaac1d8992de1dc430787d0082712f09c82f1df, 0x612716b2a755b2b17aca01141f0c099173e07c00002020021214198269c49a27202916a359fc3e6088ff81c3d0feca330d41b2222fa19068050000020200212141302807cefcc4208050000020152716b2a755b2ad6c4b2, 0x3e310103024091010e04193007c0000a01c0080a0108b48424d4ae0612716b2a755b2ad6c4b294a01d4a0eb5b63b15a008aaa07c621005212c40b8e811e26921419503220100930a2bdc100008bb2205f0200000380a010, 0x34b2c403a902245319d8c411504c3112e71a04872a3e0420000a01003e1501e8a604000007002014050080084850662d46b421268524ae93a0c28249c94a1b96b42354eab655ad802f2c6590071d0a414a08f1d6b6c762b4, 0x956b60148170200813f89f94b2ca560230303ac7cac501090a50449278696588e80be3396dcc228259dc602a0000080500e02807c0ac9c5aca9d56cab5b00a40b8100409fc4fca59652b0118181d63e5628084852822493c, 0x281f04501f8773080ac9c94ab5953aad9572b16c02302f2c65902900e060742901f253075882224b140d05f1223706708d50ebac1a8204fe27e50449278085d1141054e5dccbd72b00200000a01c0500f815938b5953aad, 0x408426b4da26819c009d85dd294251a38b6f00ae02000000a3215f04000224c4c94007c0000201c0202e0104851ae4f00f00a142274d49aa0e5080198c857c0a00001130a1d8ea0464d49a0100000280700201090a09810, 0x940494f98230000224f0110220000500802807d2149e01e014104d49aa056580f20120849a2901a8a480c80105007c0049c00eb596c353960084000081f60549a015000038010088d70824f00f00a1a0fb44e9a935435019, 0x66475674363e80cc0011f23720c1980017e2fa42830000010111f22690000e82f0000c40f01e0012940a811046b080682a00129442b6001aac42f8d800c2341a94701a000054a510ad807ca881ae2082f84b01a03400046, 0xb221577d55134a042427f0be8906e8954462a0c10ab2000d833c768631913da154052541b0000040280700810a20977a248321651588a4120ac19bf371a12428a0c25c33c1a4366405dc1b000064d001a0008930d4182f7, 0x93c80921449070000070088ed1d1063ed3fe7f53d8270000c813a2f01602c000329680dc000329440d80000a054ccc4122b10a0540c01104611a5001e3e66941b2ae5441380f00001402001015022118f982f20a90a09882, 0x3987de4abc438518812000062090120000da0901200000402807008aaa31080242826500f9cd49ab0644d28104e825080337e61450603886cf78239f443525c218390011a21142b4191bd0d48d93086643438392860f8c8e, 0x232ea0bf83a087264e28c76dc0e80000c2c60e80000e008088f91348001f045191972c88ce3a506600005008005280f9a4283304eaa89a5021fa6801a1884001c8040447c8f803e4fab3419c073eb12a0b1bd0a2090fea02, 0x6cb640d2874ae944672eb5680dc3f4d001601e504d49aa7cc92aa90480cc1d2103fe070f420c01600007008005280f983324a90a09d550748240e027418589f6c645860ee1983a0000380400a268fcc3e191418f790d400, 0x16016750111a80b40f0000040380402a5b63b158b33456a9d56cab5b00a59dab44a22082ca4201709a5bc43020310dc44493013412a712689c94900b00002807008054ccc410595b63b158a2b54eab655ad8052ceeaa89a, 0x3c0900000a1d60600f00005407999a2b0480a40588502a0b41180b000029998825de0b5572a209c0b4003331041202b09505a0000449e9d40441e86a3347e01480004c4ec120000140a999a2b104a9c2caad03d2ad6c007, 0xde078000050520440001f01602c0000b0480a80882300c02c0001e6c00194829425e448360060000280f3600962080303528ed3846ac71b0ac55a0d71e0cf1649372e4aa003000014b3c4286694aa507582a000054084a5, 0x56ee41480001420915aae5441381200058403406800014038044d49aa045214b702a09252adb1e4311998181d808441251568a417781f8866e22249809a09549134046000f98390087ca0001f00002925111090138412c7, 0x5d6aa08017227cb4c0d8160520b4f98394fe0f81113459a1f0453d4036000070080055544d242826a06114684129c63b2723f91913da1592a15c920c35f00b40000201090a0982907a7cc7a029000038d2a7f05e09c3e08a, 0x4126e138c444e4135490060000280700801601806818666209778240360565ba4209017d119820b244a6a4d503f10cdc44493013412a9226807c0000201403823242827555998820b21202f8f912237489095446b5454182, 0xe0000500e010208d80070235543e08a4128401581d772fce001212c883006932740e7c3136a138b382198d7c20340006d3b20340000a01c0200300d6660902405f44660841059224bbc0c00b48406e5b81f8440ba34443, 0x47e208c119558e06c0000e010044f9cd49aa840020670720100000a00403804011046118f9cd49aa0192141982602d4823c4f01642eac72da01c4108d05e6c06b9371f29fd5fa8801a19c1381c8c88341da144190ce3eac3, 0x67801000007224010020000040380401104611a359f3aaa02c0201b03e824110397e60741c1b892e10d041f48280100000a01c7c817c0094a3a25cb220ba2589b27f0440000101148504c9a02704407c0000201490a098dd, 0x2e4b280d87c1148250802b03aee5f981f01a69d30804000008070080227cd214198270d9068780710510401f000008070080227cc2302f4850660986704e0723220d076851064338fab0c0d80057c62003800008d399d96d, 0x5208908000705ca4a219b88881340380002211816807000022114680220547a04600c0000100a0100380882308d1acf9cd49aa018058045629194a018152abc25ca5100cf04102f28a6c06c0074fe2354493828e3bc1aaa4, 0x7e61f045210322831dcb9f7bc0490d0348005e80680001108871c6800e0000f004008000020069392c0742d65b001c47817008000070020140200f00400d2940c29302c3a0410c402290a099408451a104a714e4d86aa85d]
private def c_0_4 : List Nat := [0x2000b4020000140380400b022a04022cf234214330100552952f04602e01e6a4d53e66953f83301a00d049d85dc65c0e3ba27ae810600c800048bd0030000c9a08120000c40600c0000300980c000038040079a93548d134, 0x600000ad25d02004081e0020000400a0060500204002a90a580f293c03c028210133526aa90268a486a0190020a000800004020050030280781055548504e24c4c8451a07e8f494a3c8620e803008441293520bbd12016, 0x54c05000013006028488140000400201209c04c000044940480000c01a03d638100000108880f0000100288101a000018040141bc060000120800580000e054048000060100290a00e0000236000a00000aba00800000933, 0x400180d00a4c001800018068060000300314380c000058060192700300001018c0640000c01ab04060000300d40c00002805d518180000580a80f0e205c0000c01ab000b000028054050830280000206502a0000a00c, 0x2c0040227a0080000600409e010000030280580b00046a0b00b00001804139814000032b280c000030092f40180000922b024000060075bc0300000c028030000145be05000026948050000016700300000c02800d65003, 0x240381b0160000200600c0000380600c00005d554840580b818892040020040000340201501e8fc020000080500480f02a040168100000414a01000000804c260300000141302e0000200d2000580001701a91c06800, 0x5c0801602c0000855502e0000a0170280000400e41805c0000d022fcc0a00000c0240881100001c178110000100800901200004846012000030103e6018000040220400000b01a0340000801c8240680000c0100580b, 0x202000800064c94040000040200100001c020248080000080681801403001000018a2c0600002005c0500a00003c0a89a014000068020140080000a02a03c1800a0000680100200000a0c8020000412101a00004140818, 0x60649e00300000803805010019dc8080000180480a00c00009a7f014000058080100000707c0100000300900a0140000534a0140000b00e01c0000e00e0ac038000160080100001c228010000280580c00202200400800, 0x40100b0060040001219e00c0000300401c0300571a0080000800800c01800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 666115 105120 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2261 90 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 105120 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
