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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 746529) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 495392) = true := by decide
private def ptags_0 : List Nat := [0x5a4710005e2710005a271000558710, 0x5e67100056671000526710005e4710, 0x5a28100055c81000558810005e8710, 0x5e681000566810005e4810005a4810, 0x49891000494910005e881000568810, 0x5e4910005a4910005e2910005a2910, 0x568910005e69100056691000526910, 0x5e4a10005a4a100055ea10005e8910, 0x5a4c1000560c10005e4b10005a4b10, 0x5a4e1000560e10005e4d10005a4d10, 0x5a5010005a4f10005e6e10005e4e10, 0x55861800516618005e931000569310, 0x5e4618005a4618005e2618005a2618, 0x5e861800568618005e661800526618, 0x5a2818004608180045e81800458818, 0x526818005e4818005a4818005e2818, 0x558918004569180056881800566818, 0x5e4918005a4918005e2918005a2918, 0x49ea18005e891800568918005e6918, 0x5e2b18005a2b1800460b18005a4a18, 0x5a2c180049ac1800568b18005a4b18, 0x5e2d18005a2d180045ed18005a4c18, 0x5a2e1800460e180045ee18005a4d18, 0x5a4f18005a2f18005a4e18005e2e18, 0x569318005a5018005a301800566f18, 0x5e2520005a252000554520005e9318, 0x5e652000526520005e4520005a4520, 0x45e7200045c72000458720005e8520, 0x56672000526720005e2720005a2720, 0x5a29200055c9200055892000568720, 0x566920005e4920005a4920005e2920, 0x5a2b20005e892000568920005e6920, 0x460c200045ac2000568b20005e2b20, 0x45ee20005e2d200045ed20005a2c20, 0x5a2f20005e2e2000460e20004dee20, 0x49862800494628005e932000569320, 0x5a4628005e2628005a26280049c628, 0x5e66280056662800526628005e4628, 0x55482800494828005e862800568628, 0x5a4828005e2828005a282800558828, 0x568828005e682800566828005e4828, 0x5a4a280055ea2800496a28005e8828, 0x5a2c2800560c28005e4b28005a2b28, 0x5e4d28005a4d28005a2d28005a4c28, 0x5a2f28005e4e28005a4e28005a2e28, 0x5e932800569328005a5028005a3028, 0x5e4730005a4730005e2730005a2730, 0x5e873000568730005e673000566730, 0x4a0b30005a4a300055ea3000496a30, 0x55ac30005a4b30005a2b3000520b30, 0x5a2d30005a4c30005a2c3000560c30, 0x5a4e30005a2e30005e4d30005a4d30, 0x5a4f30005a2f3000566e30005e4e30, 0x5e933000569330005a5030005a3030, 0x560c38005e2b38005a2b38005a4a38, 0x5a4d38005e2d38005a2d38005a2c38, 0x5a4e38005e2e38005a2e3800460e38, 0x5e933800569338005a3038005a2f38, 0x55ac40005e2b40005a2b4000460b40, 0x5a2d400045ed40005a2c4000560c40, 0x5a2e40004dee400045ee40005e2d40, 0x5a304000566f40005a2f40005e2e40, 0x5a4a480055ea48005e934000569340, 0x5e8b48005e4b48005a2b4800520b48, 0x560c48004a0c480055ac480049ac48, 0x5a4d48005a2d48005a4c48005a2c48, 0x5a2f48005e4e48005a4e48005a2e48, 0x5e934800569348005a304800566f48, 0x526b50005e4b50005a4b50005a2b50, 0x5e2f50005a2f50005e8b5000568b50, 0x568f5000526f50005e4f50005a4f50, 0x5a3058005e935000569350005e8f50, 0x527058005e5058005a5058005e3058, 0x5e905800569058005e705800567058, 0x5e2d60005a2d60005e935800569358, 0x566d6000526d60005e4d60005a4d60, 0x5a3060005e8d6000568d60005e6d60, 0x527060005e5060005a5060005e3060, 0x5e906000569060005e706000567060, 0x5e2f68005a2f68005e936000569360, 0x5e6f6800566f68005e4f68005a4f68, 0x5e936800569368005e8f6800568f68, 0x5e4f70005a4f70005e2f70005a2f70, 0x568f70005e6f7000566f7000526f70, 0x5a5070005e3070005a3070005e8f70, 0x5e70700056707000527070005e5070, 0x5e937000569370005e907000569070, 0x5e938000569380005e937800569378, 0xb1062010a1062010990620108906201, 0xb9462010b146201089462010b906201, 0xbd462010b5062010b4c620109c46201, 0xb4c82010b9882010b1882010bd86201, 0x9c4a2010bd882010bd482010b508201, 0xb50a2010b4ca2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0x9ca22010bd8c2010b50c2010b4cc201, 0x9c883010bdaa2010aca22010a4a2201, 0xbd483010b5083010ac883010a488301, 0xb1ca301099ca301091ca3010bd88301, 0xbd4a3010b50a3010b4ca3010b9ca301, 0xac8e3010a48e30109c8e3010bd8a301, 0xbd8e3010bd4e3010b50e3010b4ce301, 0xbdaa3010aca23010a4a230109ca2301, 0xb4cc4010ba0c4010b20c4010920c401, 0xa49040109c904010bd8c4010b50c401, 0xb5504010b5104010b4d04010ac90401, 0x924e50108a4e5010bdaa4010bd90401, 0xa48e5010ba4e5010b24e50109a4e501, 0x9c525010bd8e5010b50e5010b4ce501, 0xb4d25010a4925010ac525010a452501, 0xa4a250109ca25010bd925010b512501, 0x925060108a506010bdaa5010aca2501, 0xb5106010b4d06010ba506010b250601, 0xac526010a45260109c526010bd90601, 0xbd926010b5526010b5126010b4d2601, 0xbdaa6010aca26010a4a260109ca2601, 0xba507010b2507010925070108a50701, 0xb4d07010ac907010a49070109c90701, 0xb4d27010bd907010b5507010b510701, 0xa4a270109ca27010bd927010b512701, 0xb5128010b4d28010bdaa7010aca2701, 0xaca28010a4a280109ca28010bd92801, 0xaca29010a4a290109ca29010bdaa801, 0x8b5431108b14311073143110bdaa901, 0x8bd831108b9631108c1431108b94311, 0x730c41108c1e3110b39a3110bbd8311, 0x8b545110bb1451108b1451107314511, 0x8b965110b35651108c1451108b94511, 0x8b9461108b546110bb1461108b14611, 0x7356611073166110bc1461108c14611, 0x731641908c1e61108bd861108b96611, 0x93d8419093d64190939641907b16419, 0xbc1e4190b39a4190bbd84190a3d8419, 0x731671908b9471908b547190728e519, 0x93d6719093967190931671907b16719, 0x939a7190bbd8719093d871909398719, 0xbc1e7190941e7190941a7190b39a719, 0x7b16821073168210bbd86210bb14621, 0x93967290b41a8210b39a821093d6821, 0x939a7290bbd872909398729093d6729, 0xbb1492908b149290941e7290941a729, 0x73169290bc1492908b9492908b54929, 0x939a92909398929093d692909396929, 0xbb14831073128310941e9290941a929, 0x8b14931073149310b35683107b16831, 0xbc1493108b9493108b549310bb14931, 0x93d893109398931093d693107316931, 0x7ad28390a45c9310941a9310939a931, 0xbc1e8390bbd8839093d683907356839, 0xb3569410bbd8939093d693907b16939, 0x93d894109398941093d694109396941, 0x941e9410b41a9410941a9410939a941, 0x5a102000521020004a1020003a102, 0x539020004b9020006a10200062102, 0x6e1020006d902000649020005b902, 0x5a182000521820004a1820003a182, 0x4b1820003b1820006a18200062182, 0x6b182000631820005b18200053182, 0x4ba020006d982000539820004b982, 0x6da0200064a020005ba0200053a02, 0x64b020005bb0200053b020004bb02, 0x4c3820006e30200065b0200065302, 0x4210a0006e5820005c38200054382, 0x6210a0005a10a0005210a0004a10a, 0x5290a0004a90a0004290a0006a10a, 0x4c10a0006a90a0006290a0005a90a, 0x6d90a0006590a0006490a0005410a, 0x5218a0004a18a0004218a0006e10a, 0x5398a0006a18a0006218a0005a18a, 0x6518a0006498a0005418a0004c18a, 0x5ba0a0006e18a0006d98a0006598a, 0x64a0a0005c20a0005420a0004c20a, 0x53a8a0004ba8a0006da0a0006520a, 0x64a8a0005c28a0005428a0004c28a, 0x6e28a0006da8a00065a8a0006528a, 0x6e58a0005c38a0005438a0004c38a, 0x6e2120006da120006521200054212, 0x5c292000542920004c29200053a92, 0x6e2920006da920006529200064a92, 0x6e5920005c392000543920004c392, 0x4c31a0006e21a00065a1a0006521a, 0x6e31a00065b1a0006531a00064b1a, 0x6e59a0005c39a0005439a0004c39a, 0x6e5a20005c3a2000543a20004c3a2, 0x5432a0004c32a0005bb2a00053b2a, 0x65b2a0006532a00064b2a0005c32a, 0x5c3aa000543aa0004c3aa0006e32a, 0x5c3b2000543b20004c3b20006e5aa, 0x240000000c000000040006e5b2, 0x6c0000005c0000004400000034, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5fc000005ec000005dc000005d4, 0x6bc0000069c0000068400000674, 0x6fc000006e4000006d4000006c4, 0x7540000074c0000072c0000071c, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x8940000084c0000083c0000082c, 0x8c4000008b4000008a40000089c, 0xabc00000ab400000994000008cc, 0xbb400000aec00000adc00000ac4, 0xdd400000cc400000bcc00000bc4, 0xe0c00000df400000dec00000de4, 0xe6c00000e5c00000e3c00000e24, 0xf0400000efc00000ef400000e7c, 0xf4c00000f3c00000f3400000f1c, 0xf9c00000f7c00000f6400000f54, 0xfcc00000fc400000fbc00000fac, 0xff400000fec00000fe400000fd4, 0x102c000010240000101c00001004, 0x10740000105c0000105400001044, 0x1104000010b4000010a40000108c, 0x1144000011240000111c00001114, 0x121c000012140000116400001154, 0x124c000012340000122c00001224, 0x128c0000127c0000126c00001264, 0x12e4000012c4000012ac00001294, 0x13340000132c00001324000012ec, 0x135c000013540000134c0000133c, 0x143c000014340000136c00001364, 0x146c00001464000014540000144c, 0x154c00001494000014840000147c, 0x157400001564]
private def c_0_0 : List Nat := [0x3077a84705d677ac007a9eb7b10f7a80058478c1c0063167786f2001996699b7840077de0784e766c0001180cc8026680058471664005846760800bcb0758561001996699b1918100180605820b580, 0xe3d81c0434599cc7409e1e56f67c9f6f9cf1241b5a5cf001617059e1e38f001be6e9cf441ca6e499c1400725b825dcf001ce59c0d03180738000f03e605ce001cd739cf35dcd00161c170400161c11ec, 0xe4981c857c1181c361c65e81ae4000c85c75ec1c070001203260792001915a03c0630160391001c173b9070390001c173d916343c2f1817483ee40007ab8f73c3d119c2750bc6b1d2254a06e9cf00161, 0xe5018075805e00c0740058565e4c791fdab68471e5000585655a068e4c00585d0121810f44667f3ccf468cfb09c2c71c330de40d771da11ff91001c66807de4000c1790743050030572dba70790e4448, 0x6f4b76ec000330159c3ce4400587056b9cc075ea1e56f67da20589f1c709c281d00161741ccc15ae70791074d7725106e4b8e5565e4c791f5ab68071074000601b6017703395003056b9c1729106e0b8, 0xe4c9800018600160600005b3c058005841dc15c1739ea701d21e5cf255656ec1606d8006c00587930141b635c96e09f1a09867c1b001616b8040158d27c687519f4401b255b7729775f49606c006edbc, 0x6f1b0268b8729b843c1b000c00257b6f000586f3bd03c5ddbbc2495c299d734711a832625b7001617079107705739ae06c98bcef40f1776ef092570a675cd1c47be498906c0024ef55dc000618159848, 0x300e86f1ca5a10f0d1c96483607400584ba734bc1c81d0d04a64dca1950f649c92f81d000c00e193128005858967071775961281d00161705ae73b050779106ded6dd815989327c68735d4254342f165, 0x7281c1f87f5c87e001c9e41a06a87c6800012c38729b7001e26c0e77759612db0001dc654496c0000f1b725598701cde48b8001617041b27b085983cc270a6eca07b41d779af6dc9a000ba734952f01d, 0x2f1d206168118346d84a361ca4401d00161269c106c9ec2309c2b0bc31660f1806eca02e18d118327ab0f12310c4b136c0715b804c51b76147e72db636110729b52647e001c96d097360007a818680d8, 0x6c00585d0731eac34185bc7266071e40d772b94268005841d741cc7041b27b08c270ac2f0c5983c1183dc359f1c9b01c79035dca6847f1f800585c106c9ec21660f309c29bb2809a1f8ba075cd72c95, 0xcf002054926b80200161bd0b800161bcc9a0033260181c0b037adecc13067343306dc10743e1f800799e77a0f907400585c106c9e6ef08c256628180c283cc2f0c075cc1f89a1e56f688181c5d266005, 0xccb331f9721f80036334c1d720009a2e2f5608d70c5ae06d99ce1d1cdf333633536000587363600059d8c35d9935c000081566f33c259acd182c1dae35c005870a05400ccb38cf0150081b00800c2321, 0x181c0702c0decc11b76f59a7340c0cdc90019a66c0c2e5bd0019e6e180ce00c030006780d075d206c176e0005b9a1737062e5b7001645b83368400c0566605821f97268000665ae11f077a972002f2, 0xf9737980e79c006a5db745e6001cf745af261dc7a9de001611e5dc001611c9d1001611a1cf00161c056619d815b9a1249cd73000725ca72d9e724000f01dce32d6032c034315b9cb0009a2e031bd5ca, 0x49291a8d5b9d53398d240037da2529aca8a0012adf68900383a228800288a268a47a880037aa1285c1560bc7330037aa128557f050016e79de80016472981c0702c0dcc0cd807b1ae7370411f06701de, 0xbb800a2124dea74af6bfe1282afc00dea82a056057ef1a0800a22a5afebeb9ee9582bf00288a2aa5afae9bb52157697a4d3aafc00469429cabe00385a2abd002bdafabf4a68a0037a9d26edf37da268a, 0x532669c92cbc000e1ecdb6c00e2edab7adf56eda002dde2eda00288d6364daf84e32bde3786b3b88b678ab3800e26cfb6400b6ed9b6947b3c00e3acdb3800b36ceb3d3db3400dae73bbc00bbaefbc15f, 0x99a724b2679a13eafc00a22e9bb560a16e74495dae28500358d936bb3adabc2e948535a473600288bbaefa0b58d9384b3b86b6adbbc334cd000cd2e955735cd00048d37a4735001224da96cd000a211a, 0xdea799e9489e800a237aaff34af68ae1282cdee948691a8d354c667afc00aff7acd336cdee9e0d3599e684fb3400288a466644f8300288af91ab3e669c9314b267cdc00a237a9d124aff34cda79a151a, 0x2889caa344f8500336e173600288e1764dad2c9caa344f8500288dea8299d35cd278a8d13e1400a237a98abfdf2bde128299d35bc6e9cd2a3a269357ae7ad95f49eb753aa19d143cd8009e92ccd000, 0xad784a0921bc6e957ae7ad95f49e74add43a855953a639be624bd2400288aff7adf3364f924af692e12829a135cd2e9b62a3a26b557aca4b52bb3d24003364fa63deb854c66e9d12455a859d6e751924, 0x50ee9add19bb000a46eb5727cbac00a2297a454a46abfbac00e0d3fbaacfa4941ba800a2383af7844fecf9b52d526c4ba800baaebbb15dafc00a2119a1400a238455800a237adf2bf49291e0e89af68a, 0x118c1345e7c6de002deb76df56edd0028846549afd1900277b62ebbac00bc77adf1489be75e0959baeeccd93be02c39895cbac00e077fcd800a22f144e89dfaec49e8fbb000a22f1df927a8530a4d44, 0x5d6e0c5cd340c391f80002883f0fc00336268b8bd5bd5916e0c736002dd60701c0b037b3046dede66c0c2e5cd340c3bb33600321602ddb7c28812ec0028807edf0028830cc300288c0580606dd0a01f, 0x6789e2801de2400248947378900119b7685afebd55a8acd9ae633806070111d807a8fe43381b7c287c78700301606dde085e7c5f10028813782002bfa296e685cd318d392b81002dd115eacf0fc42980, 0x7378a00387e29cc5916e268b80c6f5e1c00e1f8946685af556009808e8170100cbb092e2800b75cd340c3bb2ec002bf2d28a2a5ea6b0043f90c8ea3a0019a0098074c042781d010000100d74c0400389, 0xb76bd55b87e31bbc21662cb8de3800e358c669bd032ece3400e01cb6b99e6f6ece3400e1f08c241559919a16bfaf556a2964e01cbe2b8b13c5f74cda3961ce30005b9a10c5cde2c00e01cb679d32ec31, 0x573266d67c24e4364d76078217a17e380060abf2328a200d713c5f360457a8471ea0f35c00a20d936400afc8ca28806b98cc1dea1e8476044f17e0fe440058480200005848c23000608b26ef9000119, 0xe32df0a1fd85400466dda16bd55b92608d760701601eb6b99966d9a390d959f8217a15854006ef08c27920559974dae280690759d06c94e4800b77077a8fc42a36e4800466dda16bd55b8ee4391665e1, 0xa16bfbaaeb9ba74a9d57b8119e3a1539387e31bbc21662a38d85c00e3a15391822a1bb39000a20a82a000466dda16bd55b91665e10573266d67c24e4364d76078217a1739000466ddaf55685787c2180, 0x7a9083f24691800c218059b056b98c114177ab9400180b7ecf095bd669cd030c333603c1400dea679a13e9a00049285afd17a0a179866dcd1354fed8bac004937adf29199b83a26bda2956a0921bc705, 0xb7c177a84560782165f06dc005916e72981e0701c0b036b9ec6df046dc005928aafc477a8fe43381e0400a16bf4fecfa2917c230959815e51645bb8b13c5f0c5cd30ccd919ae368e52ee1ce5400b3c45, 0x4200074ca00759d06c94e04006df81731645b9ca0c5bb734946dc006de85afd3fb3d1700b0560025b7e3a6eca82bdfce040000980e263a05dd32780d0763a00285afd3fb3d17e55b700b05601ae63025, 0x51a78366bf529189f4e000288468d90021749285afd17bad499a334e16d3a493fb3d2da41b742391665e10573266d67c24d9380d7607821661635c00b3d826ef08c24a81a4af05599e07077a8fc42235, 0x57321fb0985800665aec1dea1eaf25c981a16bf45c8c17d2446949a42a2786cd214548421600161214850013fb3e6d4b549a41e10028544b9149000a211244800dea7d9f15c468009d73335ee9b9d51, 0x26030705deabac0060b08c24158d70c6ec69afc8ca288013c5f83e68bea7dc3707e3c1b2801db4c00c23090549a2e32cbdb2dbdef9be27d000310cdcd9a0005870b8d400a16bf45d3f4221700216, 0x4ce97a26b5a9532b42cba3cad4195d8ceb62156b83c5a1583a0a96d0f46176ce337e210a8003a8ee8a06100018099f60a42a8396a1bc618859c37c3d7502a001611bc6f00050671985b4526596b0256b, 0x35d17469499d77adf08c859826ef08c25662a06905599e07077a8fc85ea2b6112b4e7a5226e55c2a572630a800b4aa2a2880a4948609bb1a70859b0905635c3199e0707c367dbeb46d1deabad80afd4a, 0x1bd6463024b7ca82b5fa7d80d074ea3d8ee8381b251cd318d332a417e800a2abf05cfe4325a83800c21661bd8c5928a601bbafd9e74c9405cfe431cd318d3929f6001cb115d31bc00ccef157ce0a16bf, 0x9048420c3b0ec00b603d3d4f18aa2b22c3b8503b0016122c8b0016120c8300161210840005413c5f83641000815cdaa6a4825c5a70488200161204810016e06c178a000a1512a4a8ac2180599bbafd17, 0x20800ccef157ce0a1512afcd745d1a5242a6df7a9d6d85226e55ed25295c98d334cacb516b6a5e8fb427aa4a8ac230905635c3180599bba09ead1b0dd1dcd8a09430ccb6b98c05d0672c5f209e63f244, 0x2a0af7f08200308c24158d70c601666ec2accef157ce0a16bf35d17469499d77a449b7b627a5226e55d5cb4a634c933b41fa7ab46c343bd1dcd208838a094631cb798f53c62a0ec005848820c0058486, 0xc16cd5916ee2cdd17c540c61e734bb21000c21660ab33bc55f38285afcd745d1a5243ba893f209cb1bd9e74c830ec00b3f08c24158d70c601667ab0d05dcd590c33364620c00b3f08601bb5918c096df, 0x73494a494987088be8532bd890d03d67c530008722c6a84d91174af0016121c87000dd368e58648800050671916245263d871b4520028aafdcb17c4f67a680c61c734bb21800a16bf39517a42a24fde1, 0x9e9489b957572d298d324ced0b2e8fa5d45496b6a9486590246f59ab7dcdcb27d0309430ccbcb60114853168560e8af7f08722e130ec00625a90f5fc0028a034ea948af002bf3968a368865919a031bd, 0x158e577981624345bd9f0381d7489f260176e8942d09aa893fc149a0019b44a8a368a98b49a0009a2e0560002accef157ce0a16bf35d174694952a75de9bbc2309599800543b39484449b7a2a92b60da, 0x5dca7a981430fe0cdcd34cc6928b80000260285afd17a42a24fde1b34b87349234cca6b8177a9054324c2e00000980b3c25b7cc3336032498c72833604b800285afd1772564009bd66980736f566c0c, 0x2f1cccd757ce0a16bf45d1a5242a0ec9a2e19e5b802602df0341d8a01b279ea6306f6078231aa24fecf094597c02500285afc026000d074f644a8a838ea3180026a85afde7008b860112a2a3a6b98c, 0x4694a5243b85a17a8ad8449489be755715998ad24c131b2e9750e89ad45900285afd176796e009800341d8a01b3d9ea430c6a42a2786cd414ee9703b0037a09674cccd7ba6e651278366bf4614a4682a, 0x5715998ad24c530a5ecba2543ad42500285afd17469494fecf268b86ef08c2566054c6734c3250cde5164919ae211126dc9a00308c2415598b90c4823180085a1726800de8259d2f1cccd7df285afd17, 0xa800ccc250940035c250ab58d936b55ace446bde1adab6f88556d9bb9214d697a76f04b6bfaad40094000973335e82469530a800cccd7deb7cbc4259d02aa1459afd174694a5249aa8ad8449489be75, 0x3367c34f7b47d1e9ed30a377d450d70026ea7f7b4537d34c0053d58b98cd00135502974868a448594fd2ba589a00059522d5a9d2616400b5aa84a05900358d936bb391145edaa59554aeee486bcaad40, 0x94d3571589d2d54793fa0ee6bb55d53ae79913ba3ac14a137a5cd70002a09553b76619b535268d7382d534d5826800b715551ed65815aa8128aae9744af0b8d43b96b749ce00026d984254fd2bb32d0, 0x34ed55609a0002a26aeebbd55b754a35ce04629748d1ab594851edc0a80056928ab91a00137b368c4b11248eab460004fce04de8c4491838000ba6bc48d1800297b3123a7a8c4b4e0002ee556dd52aef, 0x49d159d923001434c2e8a552748c005795dbb4e000025268d7b596056ae6a81283811846adc50d30ba29549c9a001444c6974680098a8d45118000d7b594fbb54353ad7a85273800052147b70d700025, 0x49a97546a0a392f56800afe85ae2b344911ab67c55553bb9550037b47d1edf66bdf93ddfd3d00262a377bdf52300025382e75691aa52a04be62a377bdf51a000e0b9c254612848d1a468000952848eaa, 0xa142546958336e6bb4e050d4eb9e70a851e456b4a52b94453ca06974851a0002aafe850951ab9960b9d5a4613a7c15547d1e9ad304e676468004e9264a697b029c531124c29eaa9427c00048d3a4f555, 0x46c2a47e72452e7ba2ed4a127512c044aa5add1a46800a22be468004d52cbbc9a000250aabfa149a468d35715833674b9aed4791b53ae79c26455528a5d3cb16ca4d52bbbc2a00294a8132554000aabf, 0x9caa34591a0009ad92674e9319d13c00291999164a0000a82547d1499a7226acd4dd2e46a934e931b511a0002a0951f99a7226acd47a8046d4e46928a151a002bf4dd2eb92e5b3d2849d40aed2800025, 0x4e557b0df00011a0a8259caa3e151faf68a55921bba81581265555a7c11da4eb5a16ed472834e557b0d550015e5754d382cba828ea1532afedcba9f0002b6b9e85568004dd3aa61550002a0951a4a13c, 0xaf68a569567c285afe03a4666ba926476d6166b55754db2e8e4cad755ee0464e4e3b87e32156ef0859b8d2a0590013c4eb7b46e93df603000e07c13c4eb7ba4f7d7c00038291999264851da4eed47283, 0x1649a1640056ebda295626a919992147e81268004f09adeecddf52ea9aa55209a003834f09a47d1eb3680cd52e56ed4a814856c005551a0a82558059e0d1226a03ae6cda1735b9059001605551a0a825, 0xb413c4aea035d55002c3b2d504f000bbf65d9f68da76aafe85bb51ca0e694e537000d348d1a4c53ea8f85a668a4dd21bb91a00291e0d3daf68a55921a051a000d3461284c672a8d16268000a82546955, 0x7851a490006de172691a0012466415cc87ec249a002e9bc425b0d3cba957a82d834d48164000942a164d3269234693a5829199b834f55aaf68a475564867cbbd37555394c283b5d1c4aeedb11190a800, 0x4493e4c68ea50d355d4d9928f47125a9eb8a16bfb2117784590002abc55f0955a1651d99a724f946a66a64b8590002abc55f56939096e9a16bfa4859492d84c52e34ea555d25a3c5900285a4abfaf556, 0xa9ce4e3b87e32156ef0859b8d2a155002bd5582a4b2cf9b6794b919a4ae9cdd4d00383e153cd936b4b13c00385e0c2a99d2cb3e6d9e52e466e9b9d5ecdec64f00047d1ea01370002abc4254e459e0f85, 0x6ef0859b8d2a15b0002a09678b611d492e955400992704c93c0002abc55f0945948d57b81374f2bd5695699d559cad847524ba459002bd558254dee00aaf157d4d9991dba68549119b5a7e5211cadd25, 0x51ea14969aa4d2b53e6dba5196dc009e55b4ae96a153fafd5d002a7496a9a3d3256c001655ca3aa00aaf155d5f0955a5554851933ba52456ed251532b2d3300124a15199f91cadd25a9ce4e3b87e3215, 0xd936b55b6c446bde1b6fb6f88dc2d9dc5f0dd77680d4756f784af79a693c000d751d2ba869a4954700288dde0300288dcdf0000250aaf148d571655ca828e4f11e4cd12ac667575b76dc000aaf155cd7, 0x255695547131522cba81515680056d12af533559330002abc53c4e4595728e4fad0a812fa3d250966447ab1a9d4757661466e9ae14f56c00d936b4ad47000590aaf10952357157a828e4f11e6df58, 0xa92cddd36f7c370dc95a0028844d13002b056ee7ae0e06dc0047d3d9e1314f400096e9b9d51476a09e148574000aaf14f1391655f09664a3d1e4953334d5a44ab056ee7ae0e04cc00a1519afe7c45d5b, 0xb58d7164005682abc55f164254cd5734d5d4f1396dd25b0295491240015ba8ab14915044e949ad3e490000942abc53355cd34f1391655f4795a6dd25b029ba551347278b9d48a16d6afd474fde1b3f6d, 0x3815551ad6a4ec94a9144a667abeb24ad4cb3e924b53c00264a3d154cc00448590aaf157c2534d184e4d746ae9b9d1d555319ad154729549000b58d735c000aaf157c251653c4cd5734d5d4f5244491a, 0x39801a0003903b2e308c24158d70c2e70d7e94600112af5563938e46787e32156ef0859b8d2a0e4002bd558254a2e04dd4d99d3e001409b679529374f4000aaf109459491574cd3944abd5595fba6e7, 0x61806bdba5414d05dd52e9676f0477599264c405540060005534ba020be5e950001df780e853400586f3bd1801a095c2715675cdc2b0bc5b14c670cc5f13c630ec471053000585771a16f67c9f07738, 0x4183d556450617960d731a9d12060f7887087c017d60207801001611c07000180255796cc0e554055540058580075d20614c6bd555414d754ba735bc251d606cfa3e4177a56e0f0716559610155001d2, 0x104a36395b002bf3d8af2bc007a9d2739fc745dc6bde52855a002bfa28177a90c3fa56078003903b2e30859946cb32d44a85a49cd32dbb250c3c241560297afe8a6b98c1bc5472c5f9a04f7a9e605cfc, 0x59d9600161c415d00308c2415599bb7f1d1771af7b5e50f4a16715d5dda8699e31f07c000fa75b086ede975ca35d0105946a695a41d577000fa3e5e93e8000749f6ed891a95b68c6c2398e61c6457400, 0x2743a870506719187c95808187b44495e453ec01002976de02255916f83d7a6532762f7eca727400a299606252794eb6dc0058580039d4061ea6b0796a40d658a059d6e605ce0c73ace5960000d0f8a0, 0xc0002f0055fca7002bfa29981403d83ddb0e86127400a5ce444a85a4abfa283b2e1bbc23095998005635c31467372c9f4c3250cbcb401394da374bb21964092df0795a2bdfc1f1d1c3d5dc4b13c52fa, 0x29c30256341e0181298371c1c441c86d9c66d09700400584787ab3ccf4186033e5a39305dbbc257fc2c95c31cdc3478001611e478115891e000a5ebfa299f7417f0f4eb03818672290ea120c226914c2, 0x7367d252fa275d138cdf36c301e2342559f3d4f13ae510c0001605d884300029744a85a4abfa28012308026885609bbc2309598692a0ad60015905998d781c3307badeac35bf3f1067367d252fa275d1, 0xafd1aa296463024b7d9a394da078af569fc7448722c976de02255911605d84c1e000f23be2a25c004b0e444a85a4abf46a8a2308026885609bbc2309598692a0ad0564166635e070cc1deac35bf3f106, 0x4592aa94019f8300ecb8519bbc2309599cdcb27d60015250cb30f2d079cb17c4f14dae1bde67a8f53c4173f106556450617321c8b8a801000e40ecb8c216651b2ccb5cd30d12a169232dbb2530905580, 0x1b858000e40ecb8c216651b2ccb5cd30d12a169232dbb25309055809f52eafd1aa281e72c5f13c4514dea798173f1063d4f1556450617321c8b8a853000e444abd55a85afd3da491a4ce8a99e794b297, 0x431fa3f8e5368bb95853000e40ecb8c216651b2ccb5cd30d12a169232dbb2530905580a5ebfa28173f1065938b151cb17c4f221e60f555914185e5731a9d12048b83de21c21f160dc8322416c5800161, 0x645be6e83d401e96e5e42905b00297a4abf9550140c586719125602061b77b43a1121f16000a5ebfa28500f61c7a43a942533a4ec97c58000e40ecb8c23090554673512a16924ba97afe8a14eef161ea, 0xc4f14be844161911405d0f61c7a43a94c393b618950e111000c21666ec9580996061b77b5e54343d78cf75dc5800297afc5816c95808186de570e84411000a5e8a870506719187c95112027b41811000, 0x1bdea3f10691044002bfa28e536886160003903b2e308c24158d70c59946cb32d734c344a85a48cb6ec946027d0a91ab612ea5ebfa2af114dae394da374bb219640795a092df2beef7f07c7470f57712, 0x185e904401001c45f81104400a5ebfa289567c3d3d4eb286290ea0f8484e0e61489c5b138005848a16c000a91246ad8a16924ba97392bd55a8a0ecb8519bbc2309599cd0549432cc311365d981e161ae, 0xa2aa1add32516e4b080147d1e4527ea4ea54ba971108c2009a609bbc2309598692a0ad60015b4d998d781c3307badeac35bf3f1067367d8cc94be8850c09dbbdd129c4e8d078060500f5835fe0f1283a, 0x56d366635e070cc1eeb7ab0d6fd6b3f1067367d8cc94be8850c20f276ef0e9d129c6113a341e0180f5835fde9128110c0004f0e4490594482abc557095334e51ab613e572bd55a85afd5f35d3db5a92, 0x55a8abbf6ddb8536b8e5368dd2ec585905256824b7caf7f07c7470f57712c4f14bea1c1683a6de02255910f5e994c393b618950e10e400a5d12a1692afebd55a8a23080269826ef08c25661a4a82b580, 0x6d2495154caa59fac24ba97458300ecb8519bbc2309599cd0549432cc30e41e72c587d9ae7a8533f10691001000e444a85a492e0c03b2e308c24158d70c59946cb32d734c332dbb251809f697afebd, 0xc244400285afd174fe6d4643b2e1bbc2309598c605484734821bc9420dae0e80035ea70e400b9ce0ae0300012a4a6c0078001642abc55f09512af556491574cd394f28546abfa4ad8b58d74f53e570e4, 0x8407a0e4000042abc425ba6e657ae7ae527b02ba45a78510d39d14f539370c0000aaf157c590041e0c285afc3945d3f7866db3519a403a42085232f2111995c9ae6070717c547aa101e80100015cc87e, 0xcf73e66746d1c562148c6084e1a2f26cc5f151d12e99f8483d14000bc87ebd5721598113800361bbc2309055996bb811a43a002850eabf2321745d3f786f21126db35995c9196b981a430717c54215ea, 0xc1eeb17c547ab46c34fc42b477343c160952cf9216647341d05fdc5349c35f41016800a208f164006f9b35e5d1062120f5c27a5506c5d828858002dde40a8e4853001821f850bc9815c8520003ac1f3c, 0xc216659d6e0c5cd72d806eedd7945b7a85d0610b3fc9560e4704e048082705206924c409c00a201304c005e5ba0605d001a9795dc16c00a16bf45d19986dd23085149bbc230959853056350eaf26670c, 0xc4947346e00308c2415601666ee85afd1746661b778d59d6ee2f8ae005f150316b9cdcb0e5374c33432d878cb09c3d1861f749d117573254180a422810139141440e07920c409c000f40e2856818400, 0xa2df7c48200056bd478e37365b9e7200002496e1c1bd1e0005b802679800341d2798c8a1ea1bf02c0decc1306779a224cba6cc7000119b7685afd176ef085998009cb22a06e59028b7dfd09c0072d9e, 0x6cdbe061d129e34848902ac3d92637708fd12a4f20c00a20c1208000e6a9b02a246685afd17b8e93ad530a3e6ba6d1e9f05a09c8009c00203016008273078bb19e2780d0748000080c0580b7736631e8, 0x91cd1245d05fdc58d8180f4f13ac8491612240c8325d12063890a486ce0d3f5b571c6d0be1120c00a20a621000111996bb07cf3098d70cc35cd6eef25c981d1b47602dd7a90a3f2eb20859e48b324579, 0x161bcef4bd432634ba0154d21800b7444665aea8b077a90a3f33cc2635c330d7348330cd091c8300044665aec1f3cc2635c330d735bbbc97260746d1c3cb76a27a90a3f2eb4ed27aa6c09866d4b083, 0xb7c240a1f921c000e6a2466dda16bf45c8360b906ef922a08300285afd170e6a2466612148c4eec79b52c502f2111995c9ae60707bac5617c547ab3cd1906603470f083728685e5b3219d1716120f483, 0x8497b2242e5c02e00087b7736631aee00885b9e722000c05800a1811788822000a201f13455091ee22000b74871e321bd580159ccbb19e2780d07487001bbc21662c8a82b58021d645b831251cd21c00, 0x72f0905580b742e60d737461f0f5d47a44642cff8d8138081408c0a9260694e3f314f371de34402e00308599645b831cb32d72f0905580b74180a4227b5e57f43d04e1f915d1410146aa4881c76315f8, 0x915d136d02410146aa199624881c7610cc58941c1997607000c21665916e0c72ccb5cbc2415602dd60d737461f0f5d47a44642cff91c138081408c0a92606900c52701c6d82300308599645b831cb32d, 0x5916ee2b8072c5f150316b9cdcb0e5374c332f2d071ea7485b0f40e2856808c00c21665916e0c72ccb6a2b75cd341cbc2415601bb49ea9b02619b52c174952cc2e08c180a4227b5e58103d3c4eb04e1f, 0x599645b831cb32d735cbc2415601bbb74616a5e57a45b745ea6585d42d83254b391c2e04c6680a400282e0028826c660015ca153bb1ebf45c39a89199b54049e619faac20c87221bbc2309599800578d, 0x150316b9cdcb0e5374c332cd0cb42e7485d254b32a80a0f4f187dd15cdaa06029089ed8120004ceb36e458650205076961f810c7791c0a00180b75e57a45b0610b60e4704e048080b0500a8fc0a00308, 0xd1b47602dd6baa27a90a9866d4b0d12457f71636098220f484849ff744b06cc1400288d881300288d840b0003949ea9b0285afd17a89199866d4b140b7487221bbc2309599800578d5916ee2b8072c5f, 0x14ef217c54050c332cd090c1400044665aec1f3cc2635c330d735bbbc97260746d1c3c602dda89ea428fcbae619b52c0524720859e48b35e5b309829089d1822123383d714140033cc2635c330d735bb, 0xd675ad735dd7b5fd800b04f630500b0001460701599821faf25c81400285afd170e6a2466619b52c500506ec14050000eb07cf33dcf839a8919b75ea429063f285afd17984852326d503098d70cc35cd, 0xe005f150316b9cd394dd30cd08780a32e7eab02e071d20280020308601666eedd1b8b22a1640a2df7f41300039522a849ec045a85afd17a89199866d4b128aa41e50e95add304ed18a6ac75702302883, 0x6d5c71b42f6140a002f2c872c13b0959815cb43c6641474f07050007aaf2afc8cb3485599ab17c540f1995ca1074c7a0500049ec0a16bf45c39a89199866d4b140b7480c23095981504f8d5916ee2f8a, 0xadd1b4c27ca680a230851485a6ef08c256614eac600150eaf266635c1eeb7ac5f1530c7ab0d6fc7a3f10a734140f106160952ccaae485991cd07417f714180f4f13ae4584890320c92063890a48834fd, 0xa492e07000a8e91502cf5092ea48140015eaf556b76619b6f0afeb6501279e2b747d169d2aa50c0b000010aaf109430a1439afed8b56a245cd752119aa2dd9866d49c1e5012cb02a94a11609d4302e95, 0x4c133b2e64ad91c0040046123070005014a9b4140000a448010aaf1096e9b995eb9c0b02c0002c1402c00052bf36678511429d2a5ded14df4140015e5281407278458d9ad8140014450274b3d1f50a66]
private def c_0_1 : List Nat := [0x501e476e7b2938050000040aa12ccba53a078000040aa12879b13a050000040aa115f582f102c000042547d1ea2c0a000250aaf10040a44abd5580ba151a392bfb62d535d48b4559b82d25701407131, 0x496b208c0002ee73801e0040aa10254768b472e80881ca4ccd55d26496b2088000940bb9c014768b472e80780aa11394ea95999155615134ea0a392f0880002ee700425a1ee94741e0000102a840966a, 0x8c004fd4bafc220001400677daece51d3fb6a65afd4b078000040aa100b9dc250501eb9d4708aed47286a2c234e53a9a6974ad13bbe8a48414000010940bb9c22bb51ca18e00780aa101ca4d5756126, 0x9d4b09c0009d81729cb67827001c97a0276b8041e00c7343309c0000980b3c177a90941c2767833734cc33e4d09c00b3c02600177a9074240d074f03d25d09c0052541afc260001e050019dedd9b422, 0x74ddb73417c19c07780e0fd650bc00c0566681c97a180604019dc14078279942ab3d2b4fecdafc241542b181f40b8004b541b36924af5bdd36d0a5f0dbf72dc02a00359d6829000140067708d4909abf, 0x11000c058060549afc600adf713800a23016002c60463a42654884d07ebda2b84481f2110001bdae7a81710c00bb89e6eca82d9fe0e400bb9cd30cd68143000301599a0725e8c0b037b3046018167833, 0x73980604630b0444dacd4d04e552ef4aea29c5221341faf5f2e101f001ea4dacd414ee4d2dab768cb39229cd2ba89093d25b13800c05800b18118d66279ce7a844552dd424f45484ea5922a28fe3aa59, 0x1ea0741b4399e3e0390ee96a8934110f041ecd9792d0ec00bbecf4d12db34440003054813bb38db780c04c0044920a283900321602dfbb82c0c19e0300d6681d8a01b0e58c10c1f0c000a23015989e, 0xb768ca783b9dc144b4269944d0030160166681c97a1810f81d279ae05c1fbb92054aa2a412d0ec00004130c000c8580b7dcd0c03904e904d2cd0903b30ccb8041300039a4134b35366780d0743b8a03b, 0x2a8402d589fe7c52553b84530000102a844e825472cba551d456665615134ea0a392f148000067751e8b9a5134ae8abbd21140000500102a849dc259a81c51d5899d2bb3eef4b5414d692e0c4e0028a, 0xb86e24700b000140040aa1277094509a81c51d5756267b812bb3e6d0981c0000102a849dc254e53ab414714291a5c5347452a2c50000019dc0aa113ab41470500b1405214f83baa8ab85211400005001, 0x7bebf0702b7d01c002881301c002880800b000140040aa127702d589fc1cdaece08ada028000040aa100b5627f072860502514e7c47153526e2070000040aa104e4e81ca181402e7709783baa91a2921, 0xef6654a713c10797820001ea07696096bf3d90c9804c00290a594b09400af556c05809dc1402a8702c2099422b3e6d09820002bd5581cb36924ad41b3c2000301599a0725e8601814b424156cf4ad3f, 0x13400d636455ace446bde1adab6c3bbb934a582545ebf0ec0048936552900ec00c05666042f0f980681c97a01d279ae05dc06cc9f73d9f0d39324deaaf68a558301342007eee4810e3e04c4d2cdd9661, 0x4d2cd984cb4d952a892d11057140bb14839000de39a2214800b35ae1bdea3f10691050001cd0ec1368581590620e7215b9cac24151584da429654a85b778ae02bf551ae3945f39a2313800736f5251bb, 0x279b327dcf67c93601e86b8177a81fbb839438f813a6554add1305e0a051480217cc500001dbb8f87a90e4d2cdd926154a711112d3c1079784e003210ec135916e735a1605cac24151584d30c391884e, 0x6b9d12e81767d6f7000e02800c0566681c97a1806042f0f81d279ae6cc1727dcf7019f0d39308050006770500a07a8702c279941cb37744af5bb3f6d0a5f0dbf72dc00a00020c0566681c90bd810f81d, 0x725e86018102eee0703e0749e6b81707c1c0002e02eee552dd4dacdc0566681c97a1806059e74c3305dcd7a8ca33d054264b0700054934d926102c0002b01599a0725e8c0b037b304601811c078c1833, 0xb744c178284828a144217cc0a0001c08271070000bb01599a0725e8601811112bb35364b6ee0819e74c3305dcd7a8d53310e41e4e080000bb01599a0725e8601810f81d279ae05c4e080000bb01599a0, 0xbb90e2d552b74283401f4802007c000828a080007358031c2182420001eaa5825afd0c2d23e07c0002b0159982bc81c0030160166605a0725e80b80a734336783e0762806dea07eee0e4f84381c99552, 0x59b89600177aa6507e7705023099092c6cf41cae08a3c07c00baf015987873789600177a81f0b15435add549092c421a5922a28fe2a63907c0073580526bf0acd482c21002ebc05661e1cde258005dea, 0xe258005c1f078229c40b092eeb755407c007a80b424b1bb936552cd414ac8ec24001ea1112b41caeb35364b6ee438b58f422002770501e0a822b3c1e001cd0093f4aebfb342b3502432e0a08800baf01, 0x624270880067d6f0f40e07427001bb592fa6767d251bd630240038b9a19e6e03c6033b0880002b0160166606eb05c1f6319a66dd27780d625a90fc1f002ebc05805981f6780d2781d07c00baf0159878, 0x905664c681cf08615a758d4c1a96f67c12090000919475c42759a71cc24000e71d1d66a1aa1086a61824001d20759b08b01599de6009f8a19f24dcd0cc34624220005608868591bbc200c6014c0906a, 0x43de405800cc81600daf00c0007422604561a3086018a530276243c6a88d091a7754fa0a4007481d66d9e0902915a681a1647f308c246a60235be99d05f0c9f4941f30d09000c05667789f6a42900181, 0x27f9300c106000566dd2758723a00905af3bd2f50a84162ca26f867278926780300161bcef4bd79300d802199c6403c0c41b689d07101719c995e02a00393060033e5815a4416719011ca26e9ed6b49e, 0x161bcef463468c219b39de275d971c4f91059e69c311cd6203c065d97c5d57b26406001613e41d00dbbc230959980c28725941001574758a3288096f9905d4415886b6906969d890f003001613e41d, 0x58005dc060180008981628561a308531800759f09d890f0296997700c0603c007481d0183dc05662609f6bc06000fa759d20758d27ca36ef08599746000f0416c60d65104171a98b7059d0189456c06, 0x8a00f1a99d251a36102972c2b19065670290018763c6d0ac0003c226058a15868c214c074fa69c6d0a43d708461fdb50a40003cfa69c6d66dd108981628561a308531d2019c20587f6d429001dc06165, 0xac0580599816b99a6f59b735de624345bd9f039d203c986e822001d2074226058a15868c21808a00f1a99d250291b08e615a40ac3c3e8247540f0018e190656702b00022629d20758115868c2180, 0x34020a5825afce52d23202c00480200800066dcdc058059aee0b15435add084b138a9648a8a2a4da8b0240019b02e711112b2b8deb35364b6ee398b58c40b0019b02eee4d954b36dd2b0dd2c4e28b80b, 0xe2478011cd66c0c779890d16f67c0e0749e74c0b9dc1407a6508cb13894909abfb3d4b2b8de8c0040001f08b01599800119b779811e1cd029890d16f67c0e0749e74c0ce240b99424398b554add0a154, 0x669bd74b2c0372d7f061745dc750240000bbd4026001c6f41f08800010436301f002f51e01c000041580b000040eaeb02800c0404010005980a07164010010ec306f478630040001f02b016016660422, 0x2edcd0ac000a5cb59002669806600d0743d751b0118177a8290003ac1deacf33dd187acfb476643c6618c0f582751bbc244828235c019dc32ffc36fe9f6fcbec29000040098005dea1140a08b09055bb, 0x1b4105d42d60c306682d001cfc2309055d1601bb1a9661b08e5d02f750a1075a40f4a55d4120b5830c1996680f0bc0074d98bac6e10c30001dc1f5b40bc00c2166635af0f446d1f460b80076d99678b9, 0xc23097344d600152edb30ac432542d6a96f0e48d5c5a70483e001a65c0100e400c2309055666ec2e2841d0f42d0f198664305919a0b4002840f0c000c21666ec2e2841d0f46a6002f68cfa018a369174, 0xd1c2b0f58d0fc6811dbbc24a18d7006770cbff0dbfa7d10c29002fbbf043001986659a5903f000291583e5903f0099acb58076d986332c070320b4270f8000a564669db6603d0fc000a59e159ca0c5bb, 0xc24156ed8005c2407c2b0f9d2281e6038305a02e0c9d109c24000040080a08b09055800a405744ba5bc3e0000b0100202822c2415601cd1340c0a4052f1d15bc2b000560a43e0eb077ab3ccf7461eb3e, 0xf800009800282b07d9a0903e7480f6e816058000101611816000040080a6002b07dbdcb32d090226ec0d1845b0f8000900a08802c24158d70c6ed800adbdc370e0fb8157714c47130ac000100202822, 0xd1f48d3c4c13851bd74bd344c00004cf33dcfb46d1f481330d1434ad305100004cf33dcfb09c3235140005874e1380058749130005874211400587400fc00010160f83a74d6472c3e0000405b0711564, 0xd067635a11c80d6a40d00161cb1cd6000ebcef421b2d6eef628094bdd9ebe0711a6f976efa541bc64993761d9100400003ecf179541bc6c5b22dc53001ce2805100354d484e0000402f3ccf746d433e, 0x7343e7ab3c6004cd4746d1f3dcfb541845174de976c177459f254531340d2f01100004cf33dcf9d103583594111280d001616000e034ba7518d060327a9ac59879280676a40d001616000e7344060566, 0xd598a63757254110000b0103e7ab3c6004cd473dcf84ed4c0d6ed8abd429014ba7456f034000100b0f9eacf1801335113b53d1b47cf73e1845174de976c177459f2e9cd044bc255be1340d034000100b, 0xef25c9b27ca329cab2b48a8a3684f86c4000161c903b00161c8c130000a009800ac1f6f4010ec130040002d820701c000040fb3ccf73e2e83266011044000103e7ab3cd1b470f1d311c0d76c290f755, 0xcd364aecd084000cd812ec4c0cc004dacd1519b3744ca884e9c5121300066e8a3684f8684e0019b552dd170e28744c00004009800282b07d9a089bb059bdc24158d70cc3d5dc4b13c51cdcb32dc8813, 0xc4b13c51cdcb32dc88130ef25c9b27ca329cab2b03021b742c0a154342ee080623993409696afce517e2308000d92610b0000100a009800ac1f6f5cd6680c08b09054e25485cbbaef0b1543582110296, 0x4026000a0ac1f668226ec166f70905635c330f57712c4f147372ccb72204c3bc9726c9f28ca72acac2099671110574aecd4d92dbb8521882000004009800282b07d9a089bb059bdc24158d70cc3d5d, 0x769a50280c001a3754740280001001009800282b07d9a089bb059bdc24158d70cc3d5dc4b13c51cdcb32dc88130ef25c9b27ca329cab2b030209dc1407a6508ce21714909abfb3d4b15cde8800100004, 0x6497b040355e8090000b0103ecf346d1f3dcf9807ab0d140111a01c631ae6cc010f03111dd104d7974027765c4024370a814000043e80d0fb3ccf73e601d167d6f03805d540c109866500a04c0003755, 0x6cddbd54a10f42d0180c029d562010109d9024003a0e7788100000b63001052f56edcd0249504009000536f8100000b0103ecf33dcf9d17a98c6b847d1b470f014bd5bb6001367d6f76461014e8025d5, 0xbe9e20a40a0b98d6bddb194180f1925a98301c070000b01029788140244d0aef56edcd0fb3cd1b47601ea255d05fc187503d185980f006755c32f40a0000b01014bd5bb0343ecf346d1d8c0f00978829, 0xd1f3dcf9807a83d09dc2744181207b12ddb0a4437743c62afd05c0c5fc0c0016459d82251bb03000631986702b1916d5a80802000654641959c0280002c04052f59f43ecf346d1c091341b7a82b5b87a, 0x765c4650c02fdd001c0002c040fb3cd1b470203c01c14bd67d0244d06dea0ad6e1eafa041d93e81370cbe0280002c0401c090ac14bd67d0fb3c028100200c194382f96a5edc771819020000103ecf346, 0x21ead1b47cfc3fd0445d0f44d140764ce864811301bc5edc7594365e9c60640900004015655bc322f1cd0200002c040fb3cd1b47601ea051cdbd67d0242b1356e06c7abe80729c080f00a761923e864, 0xcfb3f0ff4111743d134564ce76298d660680f1db76006184060000401c0d0f9eacf180d1b47cf73ecfc3fd0445d0f4474408d175564d853a00967c275bc0e75403695d71d403000040fb3c6033dcf9d1, 0x73407000030103a66707ccb3ecf406000040f9eacf33dd1980cfb3fd1c3fd0445d0f440340700de20a745d558a64d8539c75649860183d76c51755a5104030000b01003788070a43e7ab3c60346d1f3d, 0x3e841195a76199464c750300002c04cf346d1f3dcfaf5c771502b16c6c0cc6b180280058717030005871c028000100302c2966d996bdd41a0306ec090000766c080000601c07000030119a5916e2ec31, 0xa59b664467ab3cd181812180d1d8a8a0b97372cbd40a1372ec7b1fc800c5e5be0040d12d1063db42dc0c0033ccbf30cc5b571cb7265746d1c85f01a0340000c040f58a66d9903c95144277a42f69984, 0x6a965625c90040c6a439235a75c41203400c216672c3c0eb07d1f460300002009744080000400c0b0a59b664090318d1a00f6ef08c25968d565c31dcc35bf1442f698fa69c7f1b5b50240000c0b01009, 0x1800031cd034000040600dbd03000008050200409c080000260002000010080200001019640040000c0801804015c90040cc21736a5800f40e074010000903415cc99bc2580017930140002403665d1, 0x1c030080000c0b0119b664467ab3cd1848d1d8a64a28194492e5adbd40a71b1e0db1f09f206147f6d5c725803000060380f6e806000010ac0f000010900e000080340625406000066ec060000101822, 0x20040700d9300400004060144b0040001001031c70040000416004000200500c070244a010000200d0143400c00008093a0020000600805]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 746529 495392 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 780 100 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 495392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 232224) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005a4710005e271000047063, 0x5e4810005a4810005e28100049a810, 0x5a4a10005e4910005a4910005e2910, 0x5e4d10005a4d100049ed100049cd10, 0x5a5010005e4f10005a4f10005e4e10, 0x45a618004586180045661800569310, 0x5e2618004606180045e6180045c618, 0x45881800456818005e4618005a4618, 0x45e8180049c8180045c8180045a818, 0x456918005e4818005e281800460818, 0x45e9180045c9180045a91800458918, 0x568918005e4918005e291800460918, 0x460c180045eb18005e4a18005a4a18, 0x5e4d18005a4d180045ed180045cd18, 0x5a5018005a4f18004a0e1800460e18, 0x45c5200045a5200045652000569318, 0x5a4520005e2520004605200045e520, 0x4587200045672000594720005e4520, 0x4607200045e7200045c7200045a720, 0x45c9200045892000456920005e2720, 0x5e4920005e2920004609200045e920, 0x460c200045eb20005a4a2000568920, 0x460e20005a4d200045ed200045cd20, 0x45662800594628005a5020005a4f20, 0x4606280045e6280045c62800458628, 0x458828005e4628005a4628005e2628, 0x5e28280045e8280045c8280049a828, 0x45eb28005a4a2800568828005e4828, 0x5e4d28005a4d280045ed280045cd28, 0x5a5028005a4f28005e4e2800460e28, 0x45c730004587300045673000569328, 0x568730005e2730004607300045e730, 0x5e2c3000460c30005e2b300045eb30, 0x460e30005e2d300045ed300045cd30, 0x598a3800596a3800569330005e2e30, 0x5e2c3800460c38005e2b380045eb38, 0x460e38005e2d380045ed380045cd38, 0x460c40005e2b400045eb4000569338, 0x56934000460e40005e2d40005e2c40, 0x5e2c4800460c48005e2b480045eb48, 0x569348005e2e4800460e48005e2d48, 0x5e2c50005e4b50005a4b50005e2b50, 0x5e2f5800569350005e4c50005a4c50, 0x569060005e306000569358005e4f58, 0x5e307000569368005e2f68005e2e68, 0x89462010b9062010890620100569378, 0xa4a220109ca22010b9882010b946201, 0xb5622010b5222010b4e22010aca2201, 0xa4a230109ca23010b9ca301091ca301, 0xb5623010b5223010b4e23010aca2301, 0xba0c4010920c4010bdaa3010bda8301, 0x924e5010bdaa4010bda84010bd90401, 0xa4a250109ca25010bd925010ba4e501, 0xb5625010b5225010b4e25010aca2501, 0xbd90601092506010bdaa5010bda8501, 0xaca26010a4a260109ca26010bd92601, 0xbda86010b5626010b5226010b4e2601, 0xbd907010ba50701092507010bdaa601, 0xaca27010a4a270109ca27010bd92701, 0xbda87010b5627010b5227010b4e2701, 0xaca28010a4a280109ca28010bdaa701, 0x9ca29010bdaa8010bda88010b4e2801, 0xb5229010b4e29010aca29010a4a2901, 0x6a883110bdaa9010bda89010b562901, 0x6a8a3110828831107a8831107288311, 0x7b943110828a31107a8a3110728a311, 0x7a8c4110728c41106a8c41108bd4311, 0x8bd451107b9451108b5451107b94411, 0x83d441907b944190835441907b94611, 0x83564190bb164190731641906b16419, 0xbbdc4190bbd841907b984190bb58419, 0x6ace5190728e51906a8e5190bc1e419, 0xbc1e519083d451907b9451908354519, 0xbbd871907b987190bb5871907316719, 0x82d06210bc1e7190bbdc7190bc1a719, 0x835462107b906210835062107b10621, 0x931662107316621083d462107b94621, 0xbc1a621093d862107b9862108356621, 0x7b988210bc16821073168210bc1e621, 0x82d27290bc1e8210bbdc8210bbd8821, 0xbc1e7290bbd872907b9272906b12729, 0x72d28310bc1e92907b9892907316929, 0x835283107b1283106b12831082d2831, 0x931693107316931083d283107b92831, 0xbc1e931093589310941693109396931, 0x83d28390835283907b12839082d2839, 0x93588390bc168390935683908356839, 0x93169390bc1e8390bbdc8390bbd8839, 0x3b18207b989410731694107b98939, 0x6b2820003b2820006aa020006b182, 0x64b820005c382000543820004c382, 0x6190a0004190a00065b8200065382, 0x4318a0006a10a0004210a0006990a, 0x5c38a0005438a0004c38a0006b18a, 0x6e19200065b8a0006538a00064b8a, 0x6e5920006e5120006aa1200042a12, 0x5c39a0005439a0004c39a0006e31a, 0x4c3aa00065b9a0006539a00064b9a, 0x653aa00064baa0005c3aa000543aa, 0x40006e5b20006e53200065baa, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x1c4000001ac000001940000017c, 0x33400000204000001f4000001dc, 0x594000005740000056400000554, 0x5ec000005d4000005bc000005a4, 0x69c0000068400000674000005fc, 0x78400000774000006c4000006bc, 0x7bc000007ac000007a400000794, 0xbd400000bc400000bb400000994, 0xc2c00000c1c00000c0400000bec, 0xff400000efc00000ef400000dd4, 0x102c000010240000101400000ffc, 0x10740000105c0000105400001044, 0x10bc000010ac0000109400001084, 0x111400001104000010e4000010d4, 0x15440000114c0000113c0000112c, 0x1984000017640000155c00001554, 0x19d4000019bc000019a400001994, 0x1a2c00001a1c00001a04000019f4, 0x1ccc00001cc400001ba4]
private def c_1_0 : List Nat := [0xa80004095d80176bc5e8541200016d404005b6f742022690ca6d1010037bb604be00c027380801afca2dd741c7c0032809172dc1200c86816cb6003e1f2fa5229000fb7e3f548fb, 0x5b00984d11394d87be136fd880061b118a3d618016c53750017eb626b0000155daf92a035f801daef772552a00753add8955f001f6a45e2f400bb0a8297800010542a005f2fd8015, 0x70b89c68a6b00180a46a29000c06ab5984d1133a986a417a9000d53634c8acb331e5ac006bb61ac793c801e4f37a271aa006231486d36a001a6d46a9e5a6005b10c860036b118a00, 0x40001009db0180c000aaed2a7f0f0bc0ee813b08ca6d698bc001c13b0c4e000aaedb6cb053a45e2f00150162f00055760a7d82d6e2f1730c16000f308ce6569878001c0f30c3c00, 0x6b021a61e22b2c12000aaed6c0801af812e66801db80636ae9884d040002abb5b029f6dd0594c12006b0bc10f1780241000723950009002d82abb6b0bd2a4d5d33008067302816dd, 0x16d12a00ec028864d2a19c24d33c9bcee8040000051040001761509048018cc6e2d6a6700623138a5a95000bb0a8309a00b4daad6ab21802d96db72ac14005eb01d4e768b514843, 0x3c9bcef063b8016d926a0016d91640000509638016db9630016dba620017eb5ddad400bf016f16a00012db60d6456c5861d1eaac00c663b207a3d00379bee04522800b6d96cd4800, 0x68954d8d33c91190006733caa5500200eec71e9dc00c86a64dae1c32b098e00ec028864d2a19c24311db1d90d43be4dae1c32b08ee000aaec5e7f01af9ae00ec028864d2a19c24d3, 0x180c000bb0201000c06735178fe7f954aa0005b39a8005db317406023999c006ab219c1e0433cd8c21330c7a1d64001a6793333c00d655a912ad33c9999c0004b55b6cb5e02dfcff, 0x3b818d8c867350aa045e305a4662232c2400016dcee0004a03b00a21934a867091dc10cc5d019aac836339a855022f1fcff690c192311db2cac5d8104800660eb0592001e89992ca, 0xe1f5bafd55a800eea652aa2e2a80029950ae001df80a6001dd4a800073cee770010c147753200ee00bb5def0ae40002f37abdab8ee005e8250095522ad6ac46304986c7dc02198ba, 0xb2ab15eb4b9ab800b500ab98800b459968ae00784020100788020100786cf64e374d5c01e8747a40100703c7c1e17138aae0075100ae545cd6280002d562b1001dd6ab50070383c2, 0x59b880077562b000e1713840002cb3880002cab8400b6cbb8000b6cc37c00bfccb7800bfcd37400bbceb7000bbcf360008021b280080053180012ea20188ae592000077530056aae, 0x29bb6e4000056bde718014dda568017ea64824000a64ca6400e249ac580cc5d019aa9a025cefc8e4bab0a95a56a5c0173bf2b55a003ba5d2e003bafd1c8e002fd26930060f0982, 0xabd320004b31740664154101d65a416410498dcb7004b8030d87c2acd26005d84020007130198ba03354089a49a5d3290ae2abc0c459153b1d9efab5c6e4eeb9520005a807b8e5, 0x5ff00b04b80133652eaaade6700596eaa72e801323bbf15000b500ad07600048c49a08662e83a0665b20aa564b950ce3b2ec082613002ec2613002b12e9a4b802e3754ca6800a6, 0x1832596446096c6f002d8002abb07abc0009662e80cd5643519cbc7f3fc60042a82192cb2230426542b0c49a9033976e96f54a64285e56800bc3c8197800bb0a8502800c763d2e99, 0x54001760d068016a351a801500a54aaaf890000242495522ad98ba03321a8ce5e354d8d248040b6932d40214182d8016c5a2d0015e5b5800012ba6601990042a821aad4672f1fcff, 0x608c49b062f95a04132a098b65d542c2e96f33aa532142f17800122a17604c44aa91569049dbee45a544001b081cc922442540016c012110800b5008e4720009408b4350c422140d, 0x5d019905504011aad4672f1fcff181b1a4c96595888c1189352aa455e7db0dcce66dbade6fb81c3022f104bc005b104820004b317406643519cbc6a9b1a4087f3fc60042ab259644, 0x6fb81c24d189595ab0498d8661a09951887020c30be7282041345d4823ae520069261a5c9cc48363300004361b000056cb52e17000bf5b12492003b9c0e0003b8cc66005e82424cc, 0x6a9b190d4311d4d547a6a38c4005a805448e002d4d46a002d402753a8016a62310017a12049792aa455ae998066ab2008d4672f0d8d22a821fcff18325964460e7db0dcce66dbade, 0x6217521725116a000d8797e22194421603382e0cc00b542a1400015aa2110005a86432008617d440d804107ea2002d87e3f0043e1a40510016cb52010000095e9512aa455b317406, 0x2f0686c33084007e5a82430be33002f42409662e80cd5643519cbc7f3fc600436348aa0864b2c88c109a5548abcfb61b99ccdb75bcdf70384bc1a120b06662268c4acad5824c6c54, 0x280016cbf5a92894005b144a2005fad8964b0040214182f0017a09093317406643519cbc6a9b1a44d7f3fc60042a82192cb22304625656ac12695522af3ed86e67336dd6f37dc0e1, 0x484998ba03321a8ce5e354d8d25824d2aa455810aa087f3fc60c965911839f6c373399b6eb79bee070968b65e2ea42e40d2540616192d80024bd2092ca24a28102844a002d96a50, 0xdc4a28362f0016cb52c9640009092f4a895522ad74cc0335590046a339786c6915410fe7f8c192cb223073ed86e67336dd6f37dc0e19886511139c8b0a5542f0016c012914800bd, 0x6fb81c2262d978c6860d188721b89970b3302d800a91492108c40004af42495522ad74cc0335590046a339786c6915410fe7f8c192cb223073ed86e67336dd6f37dc0e12f170b332, 0x45a2d002d8ee572b8002495522ac3463310e627222020400774097800bd0484998ba03321a8ce5e354d8d25824ca8c44aa9156042a821fcff18325964460e7db0dcce66dbade, 0xbe8360219110ae9a42002d4562b002d44422002ec1c0e002f4245a209450a75214886a398910800bd0925548ab2f18d0c1a4095ca25a42908c9352f0000264320017a5491d1c5a85, 0x2020400125e8b04819110ae9a4a0002424bd662e80cc86a354d895522ac08ce5e348aa087f3fc60c965911839f6c373399b6eb79bee07089960932f310a25a251084836800401c90, 0x1c8644462979ac94005e82424cc5d01990d4672f1aa6c692c12695522ac0855043f9fe3064b2c88c1cfb61b99ccdb75bcdf703846c4a4083a01041f838001007035217d070020305, 0x2f412ba66019aa95522ad90046a339786c6915410fe7f8c192cb223073ed86e67336dd6f37dc0e11313426312b310a8ad5824c665b2f978840e25172731d0d81000124aa915713, 0x5f6b838b75c914cacbd512b57add611400b66294dce4a0000b484200358cc8a198016cbfd18c00002d109800025c04c00ca631341c0004b199408662e80cc82a811a679679119604, 0x6b8782645179284c30216949ba72aea596067382d64b143a85897e2d97955532f8014ca02f0014c842d80176150395800bbd415400bf5b6989a005d854064a002ec2a025b2285e03, 0xd29374e55d4b2c0ce705871846f4d174ce62332b2e96fbf2a504844cd4428783b0460f051ca1400bb0884400b551a1000b544a0800774f1980077411880009090117aca7134cf233, 0x499cd5e020100194c602049000e699e466d709871841e229bd589a59040e80233800050e0100194122fa68ce85565f8763b0002424ca630117a0e699e466d70f04c8a2f250986042, 0x699bce6af821d800770f87c00c604b2808bd07008ce54699e466d70f04c8a2f250986042d29374e55d4b2c0ce705871846f58a09089a2e988cd513b0460a11003298c80071e5a66f, 0xb04988e498c454b085002d94c012c16000b65f9dc8e47002982e17002fd4c7b3d80012045eb4cf2336b8782645179284c30216949ba72aea596067382cb65ea820000ca630387679, 0x2eb1004567bbd938f5058710484088d47222a407cec90402151211002f412391a93c531924ca64c86448017ea600a3d0c00530a452005b2989e4f0001134621792838d70f540f617, 0x1d99ca8c4699e466d70f04c8a2f250986042d29374e55d4b2c0ce74d174c46608df954800880012045eb29a67919b5c3c13228bc94261810b4a4dd395752cb0339d3466310ecce54, 0x19b5c3c2f250986042d29374e55d4b2cac1322819eef64e3d4042a33df8b6210c39cbd4a0f8d86a540e4a8445d95d5c5a18002fd6a912e8017eb500a50440000a99301f000117aca, 0x9025a613131e4de3019909ae1e178734a45253089ba72aea59656033d9eee74e3d47667011502210589d10ea1bf410b65e108d46c18a512c3f1c2e1663b2e0d8080012022f5a679, 0x6136da01c0389d863d7b3dc6410089bc0e00653181204070092aa4558bc94d732b4416d0613984e567b3dc206f638f58693712bc2213000dce70408801b2da3704000c66503808bd, 0x78e18002d78a08000196bc4030000c77537080c00531df8206002d82abb2982c0cce179fc06be018016c530581c10cc5d019aadb363085cc31e8740c000aaec1e0c179943c03, 0xef26e45e2d8bc940b68309cc272b3d9ee1037a71eacd820141b4a40c143e463a9aa3c492e886bc6ba20a85d2e190017e013f0b800b65f804982a002fd2421002ec0a0500007901d, 0x390fe95050f8d81b002347c445d1bd5d1d461dd3e8a4506800ee6022800ee9d1d8017eb53e0dc00a6340d800b5388d40009022f5940e6304988aa0125548ab6b995a203498181018, 0x925548ab6b995a25e2da38a546970ed114fa2914640004811940e632f424c4550092aa455b5ccad101a4c0c080c07793722f16c5e4a05b4184e613959ecf7081bd38f5668c8d235, 0x1f8017e7d1d8017b4c971486e00150ba5c350002408c6652f424c44aa9156d732b4406932f16c5e4a05b98acc213bddec9c7ab40d235390fe941f1b0ca982e3255e88211900008bd, 0xfb115406040603bc9b9340206f63b0c6a373248475ce10d7e886b1080012045e8492aa455b5ccad12f16d842f2502dcc272b3d9ee1068334881e1d8849737a08fc42005b2fd4c48, 0x40603bc9e55cb97cce6834463282016941f1b084b2492d4fa3d411aa191959b822c0a003ba586a00633297a09020480495522ac5e4a6b995a20b7315984277bbd938f52d97a9436, 0x4b2808bd0125548ab6b995a25e2d82c3cc455015c48750d4c0a00650117a0e048498cc4550092aa455b5ccad12f16c5e4a05b4184e613959ecf7081bd38f563b0c0638498190ea1, 0x7b271ea1ea81ec116006d0cc670209ae8a40354bc10005f9dd1a0d00298c2080002424045eb280495522adae65688153466312b94e0b0f16cbcaaa8018001209ac96254bf0140a00, 0x532ec2b75b2a94860a3794c169e53831409fa91e31d8fc0a5d536f078441400530053e130002594bd020480495522adae656881534ac035f90882331895ca71792816e62b3084ef7, 0x2d8ee3e060014c014182800090231994125e838101302a695854570092aa455b5ccad153dbc0781331885e4a05b4184e613959ecf7081bc3cc71eb0c15520a0f20e03002d8ee01, 0x3781534ae53ab0a80601aa5209903dd028781e41c04000484994045e8092aa455b5ccad102a68cc625729d842f2502dcc272b3d9ee1068334881e0413c260317028c934238328003, 0x2f80c0007019080e00038c00e00018980e0001b4c0c00019e40a00010118e030031804ca618f462020002424ca630101c024ab1d48c31eaadae2f3292984d105b99a05613bd9ee10, 0x7397afc821484c9e567bbd938f505c6c3e1a120b27f4e2e02a6c0b0001d7a060202424026b8785e4ad29374e55d4b2cac1c611b5eef64e3d67b1b1202c00032a020001201ab0ce9a, 0x22f406120102c96d70e3083c2f256949ba72aea5966d7397852567bbd938f594574480f000044a0e002d4029b060000e06020497a020400c12d70e3083c2f256949ba72aea5966d, 0xd395752cb36b9cbc2909d610c2e9453834100001c0c045e82006120102c96516b871841e1792b4a4dd395752cb36b9cbd7e42208acf77b271ea0c0707c1e8695868494d078000e06, 0x1aca0287b0980259332e0500007032f424040102416576b871841e1792b4a4dd395752cb36b9cbc2927988231709800ee16088000e06022f406120102c96516b871841e1792b4a4d, 0x1792b4a4dd395752cb2b071846d7bbd938f50592c1e10098905c1b9582c0007032f408020900c260b2595dae1c610785e4ad29374e55d4b2cdae72f5f9042927959eef64e3d42024, 0x8d002000101d7a060184810090235c3c2f256949ba72aea596560e308daf77b271ea24078d6562a8e95e593b31040000401020061c6b8b8372b078000ebd0301024020400dae1e, 0x4e3d46a2407840022d1c84c29490acb02c582e4581e003b8a02c005b1dc9c150001d7a020301010d70e3083c2f256949ba72aea5966d31052b614002fcee7a0a0010c229384c00a6, 0x42f438d70f0bc95a526e9caba965959846d7bbd938f51203c9610068d5cf5baa99826005e8081203041485b1d080000e06020497a026b8785e4ad29374e55d4b2cac1c611b5eef6, 0x9f944976115a39094e950681a000381808120480c10bd0135c3c2f256949ba72aea596560e308daf77b271ea241a83c1a4b0804d0c22150ba3a011cc942c11a48040007030480404, 0x902406075e808080604005ae1c610785e4ad29374e55d4b2cda0daf92e7e5c2c0ec14889b02800070301010095e80c24020082dae1c610785e4ad29374e55d4b2cdae743088542e, 0x4e3d4020daf8ec973f2c170a40aa70b01f2d9b040331a008014c20080000e06042f424040100c12016b871841e1792b4a4dd395752cb36836be4b9f948760aa70b0b05b0bc6c1e00, 0x38180812012f406096b8785e4ad29374e55d4b2cac1c611b5eef64e3d4021f0602dce241658ca0849f0280007030101003048497a026b8785e4ad29374e55d4b2cac1c611b5eef6, 0x26e9caba96595838c236bddec9c7a8041c0a8e960b80c048000e060204804bd01825ae1e1792b4a4dd395752cb2b071846d7bbd938f50087c180b73cf048359d056c42b424701800, 0x2580c3424ab52cf6010001c0c040902004bd0182496516b8785e4ad29374e55d4b2cac1c611b5eef64e3d4020e05b9e56861158456849500c000203af40c040480c10d70f0bc95a5, 0x1402061980400046b8040200010497a06038103c2f2507185a526e9caba965958daf67ba71ea0b0087c1251]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 232224 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 349 70 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 232224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 636832) = true := by decide
private def ptags_2 : List Nat := [0x5e471000564710005e2710005a2710, 0x568710005a67100056671000526710, 0x566810005e481000564810005e2810, 0x5ea810005a881000568810005a6810, 0x526910005e491000564910005e2910, 0x5a891000568910005a691000566910, 0x5a931000569310005eb210005ea910, 0x5e461800564618005e2618005a2618, 0x5a861800568618005a661800566618, 0x5e481800564818005e2818005a2818, 0x5e2918005a2918005a681800526818, 0x56691800526918005e491800564918, 0x5ea918005a891800568918005a6918, 0x5a2520005a931800569318005eb218, 0x526520005e452000564520005e2520, 0x5a852000568520005a652000566520, 0x5e472000564720005e2720005a2720, 0x5e2920005a29200056872000566720, 0x5a692000566920005e492000564920, 0x5a932000569320005eb22000568920, 0x5e462800564628005e2628005a2628, 0x5a862800568628005a662800566628, 0x564828005e2828005a2828005ea628, 0x5a8828005a682800566828005e4828, 0x5a932800569328005eb228005ea828, 0x5e473000564730005e2730005a2730, 0x5eb230005ea7300056673000526730, 0x569338005eb238005a933000569330, 0x5a934000569340005eb240005a9338, 0x8906201005a934800569348005eb248, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xb4862010ac462010a44620109c46201, 0xbd862010b5462010bd062010bcc6201, 0xb4882010b9882010b1882010a988201, 0xbd882010b5482010bd082010bcc8201, 0xac4a2010a44a20109c4a2010944a201, 0xb54a2010bd0a2010bcca2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010b54c2010b48c201, 0xb5483010bd083010bcc83010b488301, 0xb1ca3010a9ca301091ca3010bd88301, 0xbd0a3010bcca3010b48a3010b9ca301, 0xac4e3010944e3010bd8a3010b54a301, 0xb54e3010bd0e3010bcce3010b48e301, 0x920c4010a4a230109ca23010bd8e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010bccc4010b48c4010ba0c401, 0xb4904010a4904010bd8c4010b54c401, 0x924e5010bd904010bd104010bcd0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010b54e5010bd0e5010bcce501, 0xa49250109c925010ac5250109452501, 0xb5525010bd125010bcd25010b492501, 0x8a506010a4a250109ca25010bd92501, 0xb2506010aa5060109a5060109250601, 0xa49060109c906010ac506010ba50601, 0xac52601094526010b5506010b490601, 0xbcd26010b4926010a49260109c92601, 0x9ca26010bd926010b5526010bd12601, 0xa25070109a50701092507010a4a2601, 0xac507010ba507010b2507010aa50701, 0xbcd07010b4907010a49070109c90701, 0xac52701094527010bd907010b550701, 0xbd127010bcd27010b49270109c92701, 0xa4a270109ca27010bd927010b552701, 0xa49280109c928010ac5280109452801, 0xb5528010bd128010bcd28010b492801, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8b4000008a40000089c00000894, 0x9cc000009b4000009a400000994, 0xa1c000009fc000009f4000009e4, 0xa5c00000a5400000a4400000a2c, 0xac400000abc00000ab400000a6c, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xe8400000e6c00000e6400000e5c, 0xefc00000ef400000e94]
private def c_2_0 : List Nat := [0x2329c7e976a15052003c3a9d26e75b988e0d485d401210da098b0b798a00cb6538dc7eb4649c592000cdd28b5701025ee190006a5f740027d401b97800f04720b2e2a008acbcf078, 0x4865e1914aec14f28580c18a72f34d2c6214802432f0c8a49e8e0dbd14e0322c045200648f4c4967a0007a4b69b2400193da34368e26b241829148011d214122cf775102d852f4, 0x858013ea00e5d4007b548129e0083c229e9f500140a0029251e86285801b4db31bd000f0789b4bc0090cbc328b3d8a42a762f2051abb053761820072dd1c372829052000a92d1a5e, 0x18de4005132b41a0003da2c4178001e07041685dc012141dd2ec003c120587b0c846169c3617a94003c078f77485aa4cd32a354a6347a9d22934aa5d329b4e02d3cd1754e944fe1d, 0x753402eeb475e49b4a001e0ec1789a088e33525e40078a5484f92291c924a48bb1ed065e3694a4ce933056ef7940a356e3725a9294003c0d4902c45de11a7c409989652685dd48eb, 0x26901af7c001e07130239d4914a1a40928f4312a4df7abd8d86eb4a500146ac205ec00a2558faf400a50b06921418d00078241d4327b458b06921911f24724928a4d85ea514a4c66, 0x6b9d82ed64497dbc942a85c017ebfd604cc63a1821cd73b5f801590f5fc00ef601b8b0ec6b9dafc003c0e2607b0ca51e862bd5ec6c373ca1c7575be5f41e6049df400c66182efa00, 0x35d2800788a8e2607c2091ded4a8310afa17be5f8c8606d3184c5d8905c00781c4c126db31250321b492347d7e001e071302810126db31250321b46df00078be8e2607cbf102f893, 0x981f02f051f0b080480b800f038981eee8947a189537abd9bc6c378121c277520000f1057b0e20d4a202e8be565c8f87c006dcc126920da50c4d66b851740020180b0ba20001deee, 0x5f88946006129546c012090009c2f07e94005b2dc6d15002e880d78c41800788bb5c00788b2e8003e981f0587b52dd128f420270a65e5c802161d611000078240f8007820c548e38, 0x2210a0f08579c0e2f87eac44afd001e24b25001e24924004546b7b001ed4b748320e2b4abd1497aa347dd4260b6ea243f7a001eee8a9332f5468fbad3c260b795e800a5610909ea2, 0x7c6000078978ec72a66d36cf803323d5541268b54577e001e24330ab8e41226405f400782512227143b1de1510422d96e2fbe000f166b3da2d225b55aed96db727d40840e2100078, 0x531f5b4db981f0c6644a2a806ca09345aa2b3e800f0fdbe331ee3b1cdf6fcda6da50c6fd004bc357e40603037e001e0944889c50ed0a132d96e2fc0800f080661108507842bce026, 0x2444e2966b91d8ee2fb9ac508d169434b85c001e227143bd9ae5678b45ed1738c211c0f632ac400b65b8bc5e003c1108507844ca8b52579c6635358d5057557b5584aaf001e07639, 0x3802164861b2bc00770c40d0c061b2155e003c4da733842000f13098cca6734211f2cf729ada6e737b54e2d73ab65b4284a660ee76913e8022714b727d40140a000f0fd3eabd984a, 0x485a793e800f05c981f263168bcca66429a1f490cc7b8edb4db4898cc93b4a069091a8e2c63a121332006a767ac8e304598c8760081ac860b200329b02b569fc6aaf588015f04, 0x118c042ab2ab299e2d323a958320d000602d7a89dc6e4398c0010274ba8ee300007c6a71381a446ac2bb299e2d323a55630118020f08389c28b52978690035582d2a62b81414fa1a, 0x241e62714b34bcec771180d4f007ac1414dd84c34b4d529ba1dc650d00227143b9dacd2f643c9ff02052ee210a2d360a6e77599446003c0ec725c271108507841c0e21a3ca246a1f, 0x804c68f54a45569356a5d329b4ea827d401c0080002ee182f0642515dcee430003094a2019000f04123c00600043a783a23001e2794500994828a00800f04e2e0ec721a54b306a2e, 0x195e0884e7b9c976670fbd4f21219000080b7b8c80013250b8f613005d834303c90e0ab4158c00010ba2f6613c089a0a4cc18000f01abc006e8793f20d38431d544463032cca8d52, 0x1c35440003c1d89ad3318f5b620602fcdcc2238e1aa3200080a4a910002cd743c92627143b0c000780d5e2ecdf008c2cd67b93a2e968b988ed36ab5db2da14badbc6570b88040013, 0xc9e492026a1d9a6551eafc40002b8fd80020006af0010106402000d5e002303c9f8923a11cf28a2001008007e3cde2ec9c11dd4082011800f0326a18c7ed36d12c40c05f9b98447, 0x191e4fc091d185e8a98c012ea874e87404003c06af1768b45c02673629d7a537a46040f53918420790108c6032132b156ae1b8040111891cc64003c14470c218000aa3d5f88c001a, 0x58330ccf0789b8daee7411d20c10498c7a974686c12004b3582c0900068f602ab82404003c008347bbb45a2f743c9f8863a7abd093186e82eea874e87404003c068f7768b45ce410, 0xa88c0157978c81420001e2af5aac1e4fc831d45a2f5bae565e919af46ebf1d04800021a010a1ba2e04d5c64103c90c92f5010025e1201bd420003c09a4283bb1f25e034596c24a7, 0x90d983c113d85400780d55eb009ba4bcf60353881f0107adfc767c5d964bc66683aef3147511cdaa4748546281048004157ba06874f411948b2e21d80046631ea5d1a1b118012cd3, 0xf3756013333dc26003caf5765e0aa9dea3b2c865001e909f16010333a9a1797586400bb36978f2a77a964ae194025c3c1b909f1608d40840cce9683ac9831520ec00bd3780def2f, 0x63038320046b1418190048679450f148cca90a800f00200868f21909cf132f078978146e6eb0424e87711c26000d0097a1390cc28a1e2919952130006804790a80432bdba4bcf60a, 0xba065ea1011804007853bd17b409f8eca444ba065ea10118ec01741188c00830f1ed5204baa1d3a1d22000f0a79ebc0bd3e37272ec197a841cce77591d20c946b141a3b000649e8e, 0x4020012a9600800bcbda0e5f76480baf0dd5f3ac500a00bd5bec8012051a9604a90744556bf0be01000c455016f1a812000b01a02020006802025e8242643538e9e8151dbc4a444, 0xba064120003031f20600178d8020005d723ebd0b2452392496f68397dd9163493998a528680056cb7970dd48a101081ea03530e95a0800800101b0325d9a64040011a96279911cce, 0x41cbeec8b0137c140303031029a60a90440c005ed077645809be200496c100c06002f6839780eec0a790185c8146a596e3d1bab418009780d160835b7c400a2d2f00c964d1581000, 0x80002aba85b5e300c0005c7cb900854228b008002eb91f5e8597b1a5d9068b9780404df1002818a70804d48092d864368e4b8fc020046a587a19002d96e37098005d786e840017b, 0x33655a8146a686245113cd782a03001160c0a9eef68301045201b468649e8e2db1d8c0f0c801160206054f77b41a40368e1f93d2e232d985c41b0031d8a0d1180040e2088002429, 0x410cc200090a8902500e23c2000331499808000042e8b03198a4cc03001160c0a9eef683485d40410033054813bc3c5e06e030011615485d4187bbda0c04df0504432095396c0608, 0x2411a230a80260944e3d0bc5308800f133040000c089e462e810bb4569406002e9ae10000180217040c184655432c3b21bb5d2f6a31223c20ec18859020800226f721109b820ed, 0xc0240035a51eee81800046601c07249350f2b1b830aa78b64a80e004c0f941a1095269b1e160dc92543c01a68068000e0d7c834008e630382c000493dbe16048018c7462c389616, 0x48000217034c0f931044d0120d85901088b61294f5743289aea9405cecc51189330e8047d81800f7709981a00981f2834208dd25e7b45a404c0263bdc4a1504b05760a0b035480e, 0x5086ccaef03b0c1ea45380c8cfa038003eaf60b289a128603c00cc0a8641eb156a19643603a140e00542d432268906c01300798126190044624740b001e8620a800f03907000f042, 0x4250635428e47a3f20508adb0d509004000600825ef7d660382a94ba1f0201a0b97588161309510a103c82351f8e4780e000081812f7beb301c7c2e8682ec40b09970540aa525f74, 0xb35cacf69b98184d6b03db4280f2daa412a5830580001b34c411349a846e92f09201a41507800f16c03800f16a030002e010306812cc7b83afa7c9884011340aa525e076d36e7664, 0x1080003660b1f245239249652170cdd1001b0e44e28e7740bcee2886969b0d52987c01138a1d8380000d983374404bc24e80122c3409660b826a10d8010715a506401289385c0001, 0xb05d2ec22bdd89476347d92ea0bb28580001b3058f92291c924a1fad372ba1710caec12d1158ac76411a0ef6a940024cca347dd417650f802e92f404baca2811800f16111000f15e, 0x1c816e6baa612a9d2982c00781c0900001b3488f8830cc8e2b249285e52221388e142d11002271494c28ec2300424642d8508800782087c0001b3058f81f0716eb4dcae948428b, 0xbba00122845de1ba02093a0260000d981774b95cc4c802d8541ed20e03c00160f806cd72b38882169b98980d6b03db4280f12460b6a8bba003a250482dcafba79beeacf4aa78a60b, 0x9204c000f00d9acf69b58180c0005806cd726e5cc1a2210428ea1c07800036605cbc1f223e48e492509b70401711c28240b0003c2c1f00d98f8245404e452392494172fba4a4b617, 0x181e0b00d9a82e8012f41207a203a87770d81c00e82f349e85303800020f94d9839138a050ef6d03818f8130bb9dd0152d436200a0c818012f0502800d86a94c2a00911f24725, 0xb34a40e1709894200b8c96a36a88f07e3e090d0317a020028640090002c020a7417804bd04bf83e1408461a4f429808000600d98f81b07050000b053f83e655e028000b049997a0a, 0xbd861000e01800020383c20e003000080d3101000034503000020201000f1320100003660581804750681e5e120080044070801c00118c01c0001b301e6a0298cd01002000081e01, 0x38243a2b12b8014000481ab4090001c1208ae024000304884120001006be090001c1153040000206a902000070304c0e00018064c070000a30100180c00020300433749780d6115, 0x151c1c000081a8c0e000080e0e0622c1800040081203038f81c8013079c20e000341ecc0680016020703c000b040f81a000101c180b0580014090380806bd1816c4cae058000608, 0x3f8100001035d40600068300204008000601030140200018200e03001e29c070001c0609a680c00070300698070001c0609a581c000e0101e920700038100f07000f148078000e0e, 0x80101090020001814028c00800161a02800060a]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 636832 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 288 40 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 636832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1564320) = true := by decide
private def ptags_3 : List Nat := [0x5a471000564710005e2710005a2710, 0x5e6710005a671000526710005e4710, 0x5a4810005aa710005e871000568710, 0x5aa810005a681000526810005e4810, 0x526910005e491000564910005e2910, 0x5ed110005aa91000568910005a6910, 0x5ed310005e9310005ed210005ab210, 0x5e4618005a4618005e2618005a2618, 0x5e861800568618005e6618005a6618, 0x5a4818005e2818005a2818005aa618, 0x5a2918005a681800526818005e4818, 0x526918005e4918005a4918005e2918, 0x5ed118005aa918005e6918005a6918, 0x5a2520005e9318005ed218005ab218, 0x5e4520005a452000564520005e2520, 0x5a272000568520005e6520005a6520, 0x5aa720005e472000564720005e2720, 0x5a492000564920005e2920005a2920, 0x5aa920005e6920005a6920005e4920, 0x5e2628005e9320005ab220005ed120, 0x526628005e4628005a462800564628, 0x5e2828005a2828005aa62800568628, 0x5a6828005e4828005a482800564828, 0x5ab228005ed128005aa828005e6828, 0x5a2730005ed328005e9328005ed228, 0x5a6730005e4730005a4730005e2730, 0x5ed130005aa730005e8730005e6730, 0x5ed330005e9330005ed230005ab230, 0x5e9338005ed238005ab238005ed138, 0x5ed340005e9340005ab240005ed140, 0x5e9348005ed248005ab248005ed148, 0x99062010910620108906201005ed348, 0x9146201089462010b9062010b106201, 0x9c46201094462010b9462010b146201, 0x9188201089882010bd462010b506201, 0x9c4a2010b5082010b9882010b188201, 0x9c4c2010bd4a2010ac4a2010a44a201, 0x9ca22010bd4c2010ac4c2010a44c201, 0xbd4830109c883010ace22010a4a2201, 0xb9ca3010b1ca301099ca301091ca301, 0x9c8e3010ac4e3010bd4a3010b50a301, 0x9ca23010bd4e3010b50e3010a48e301, 0x9a0c4010920c4010ace23010a4a2301, 0x9c904010b50c4010ba0c4010b20c401, 0xb24e5010924e5010bd504010acd0401, 0xac5250109c525010bd4e5010ba4e501, 0xace25010a4a250109ca25010b512501, 0xb25060109a506010925060108a50601, 0xac52601094526010b5106010ba50601, 0xa4a260109ca26010bd526010b512601, 0xb25070109a50701092507010ace2601, 0xa49070109c907010ac507010ba50701, 0xb5127010a4927010bd507010acd0701, 0x9ca28010a4a270109ca27010bd52701, 0xace29010a4a290109ca29010a4a2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xcc000000c4000000bc000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x89c0000089400000774000005e4, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xbb400000abc00000ab400000994, 0xcdc00000cd400000bcc00000bc4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe64]
private def c_3_0 : List Nat := [0x6c2681e3f003749a565697974bb2e1555e4f1fac47e006ea3872595d2ecc459003751c397f3fe004126a04c23c4f9fc32924b945560c2d9655ad23596400a8548ddfa006ebf4fcdd, 0x19080ad39800f27b3eb68d6006e9ccac412480232010080092b52f10c86006e958825e00359ae742b001ba4624b69b67c24801ba594713502844e86408934ba7cacad060fcaf1c, 0x5d98864006ea389afd1a204b23f219fc32934b804c0518527d909a021540ea4508dc02006e9346881499813e014d01c92b53591a371a321cc640f00801964b191f1589e5cb14a832, 0x64a9136686613c7c6b1623d20b763018287a6981800dd471352e1942a34961d6495000814688496006ea3802861cbf8b24d0ca5d14922889556ad0609400ef419f904861c8fc00ba, 0x6f9649a0612a343b0b7139218267313dceea7481800eb760f9da6b77304b64f0033180661f001ba8e00a1872fe7fc007ede6f9649a9d308951a1d85b89c90c13399cee9753acda54, 0x3c1747e735d0b93e612780198c0320fc00dd17ad582394189db0d93b89400dd7f20dbcdf7fc0216e272431cce703001ba8e00a1872321e1fc0c01003740286470e464fe7fc007ede, 0x5a02c08006ea053e73079d5b04f00374028e2693c6c814f81008006e8051c4d278d5029f0213c008a5380c9e006ea384a861cbfe030281919824f6c1d47e731727cc2635d09400dd, 0x471340886218d80cb5609049229804653eab7f9495a573c36008006e8bc8cda6d9f00c006e8051c4d1c98478fe41bfdd10020c06040681919825b12b280898278d86a1d162294e8d, 0x1914c086c0f2089a3c46ab5568c0605c00c7641bc08006ea3808011c8c802006e8051c4d4310c6c0640ad582412f12453008ca7d56ff12ab47c6d4bb182e010015cf0d812801ba01, 0x878082085c304e4949a58a24f00375089d8490c5b0584418920060b34ce43003742e8600bf9061e02080dcff80406044d2090d1ab53f918330549a5a0c518442478006ebf90601, 0x3533d2a0e110000e0b6881c00dd1d9013e3b00375fc837fc0203020f010410b8609c926e1a21502601d901783d4d8dc44a644a5158092e0396cc23502400dd7f20dff0080c082e86, 0x68275fa743537868cf6137d3e5c70181780e002091c200a000090a459c4828210275fade1a37d3ee0302f044a43a1a54a94122541cbf560507ad4408541c000208214221ba514a74, 0x70588edb0380188b82883800dd00bf9061743078086e7fc00690181082170c139249e090c9fc76ad4c0401e074f968ce0e03800ad0a459041c8e07002148b2b1050471021b81c14, 0x3b3480cb21b1b09c4246accb43a4fa4c1606003d0ca0f003740e017001040fd6f37c12006e805fc837fc0203020ba183c3485812186e1009c784927824327f4c8ed5a105901d6a2d, 0x4c86c0c006e8040e061c941040900801ba0700a18121e77bc1e2fd790806cf37a03d6a6b178fd7c06460310a811c01800dd4302402070f3bde0f1793cc1efd102d45ebe14bd0d63f, 0x6500c0aa701801bafe7fc020302418d09a405a0b2060e19931380c00375fcff8020d0b1d8fc7a401d1623568400580003198e48404fe2c0459a0200184be3204800021a038000298, 0x4eb38e41100362302b5404400dd6f37c20003590d3ab31703c000106961b0d93b83000010d0250afe418c8685305898188d0f874da966488406cc1f1a1480300004d6c163034f433, 0xb74121a4280c720c5714c1e500880c00016ec29c010783c5e4f30d1b91a855a30080f67c045f2fa7d85040354e28c8811003bd0efc0a001c0108542d7b0e87c4627148b8445076, 0x8341a00010180614022b982130ab0c08006e9182a000084c260001031fe0f08c0812060382d0a831340c7e2c0a001bb0108801bb000780004060183c18ae2801018006e8e41e00, 0x3748a030002404060380d0a0c41bfc1626078518e0406af82615162d18071340853c622ea459e1639269aa1201000021b0b00012020301c180b41852170d01c5a211588c482a00, 0xb2452a6f6495446a21202000901e97100cb180540001040200069042501000008281400051a92a0a0003024ae661d428006e90024006e9341800010d04ca0661c412001600d0204, 0x18018ec936864001501ad00600008140a001b3f42e0042a042a160037470150000a140603c2c210c703fc1e0404a0428085aa805a0a0000a14ff078180e81093310a0a04299a815, 0x6ec9434000100d7b0a910180f0b46a043270258282123868d1c00988280d71102b06240d8ab2a2c7a36b183200552a06a0a0000a14060382906160ba800a563880d1a1925aa95035, 0x301d06160a85d40052b04968316d370f4030000832035ec2a440685842472486b8035107fc9a22110dc4a05288ac1653160f04e10b584838f4090a02010006ec183c006ec9c3600, 0x90858120404000021806000040308385c6070b0d03aa046814ac0c09394126557035942e241e81008003741008000e08a9f6e128629b0400214060382106030b028060001064070a, 0x7f3fc0c0f0881e0503820103c3f83c241285408ecb4605e0f4b8b0020000403043f80cff0784605038207a0f09038107e3404a80160c329695cd83c02400dd20830000803032331c, 0x1c0817040000e0b0b01c00060381c000803018000901bd01c000482c1c0900375e60e00024160e04801baf20700008084182c000404025e2090001010f00480008ef040000608, 0x8000a045482c0008038085c050003404ca01000040602808000e018201a0c058fd682504000180606834000f062b8180001038180c000081c033283c0002071c41000040094002, 0x2819f8030001006017d008000200b700200040040e310080010023d008000901839ee0300024060e7a824000b00834080400361b22a02000080100801de8344028021600800021c, 0x8080300bec0200]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 1564320 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 165 47 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1564320 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 522672) = true := by decide
private def ptags_4 : List Nat := [0x566710005e47100056471000524710, 0x56481000524810005e2810005e6710, 0x5e2910005e681000566810005e4810, 0x5e4910005a49100056491000524910, 0x5e9210005a9210005e691000566910, 0x5ab310005e9310005a9310005ab210, 0x5a86180056661800524618005e2618, 0x5e481800564818005e2818005aa618, 0x5a4918005e2918005a881800526818, 0x5e69180056691800526918005e4918, 0x5a9318005ab218005e9218005a9218, 0x524520005e2520005ab318005e9318, 0x5a6520005e4520005a452000564520, 0x564720005e2720005a8520005e6520, 0x524920005e292000566720005e4720, 0x5e692000526920005e4920005a4920, 0x5e2628005a9220005aa920005a8920, 0x5aa628005a6628005a462800564628, 0x5e4828005a482800564828005e2828, 0x5a8828005e6828005a682800526828, 0x5ab228005e9228005a9228005aa828, 0x5e2730005ab328005e9328005a9328, 0x5a9238005e6730005e473000564730, 0x5e9338005a9338005ab238005e9238, 0x5a9248005ab240005e9240005ab338, 0x5ab348005e9348005a9348005e9248, 0xa106201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a14620109946201, 0x91882010b4462010a44620109446201, 0xb9882010b1882010a18820109988201, 0xb44a2010a44a20109c4a2010944a201, 0xbd8c2010bd4c2010bd8a2010bd4a201, 0x91ca3010bd483010ad2220109ca2201, 0xad0a3010b9ca3010a1ca301099ca301, 0xad2230109ca230109c8e3010bd4a301, 0x9c904010ba0c4010a20c4010920c401, 0x9a4e5010924e5010bd504010ad10401, 0x9c8e5010ba4e5010aa4e5010a24e501, 0x9c925010bd8e5010bd4e5010ad0e501, 0x9ca25010bd925010bd525010ad12501, 0xa25060109a50601092506010ad22501, 0x9c926010bd506010ba506010aa50601, 0x9a50701092507010bd926010bd52601, 0x94507010ba507010b2507010a250701, 0x9ca27010ad1270109c9270109c90701, 0x9ca29010ad228010ad128010ad22701, 0x240000000c000000040ad22901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x89400000774000005e4000005d4, 0x9b4000009a4000009940000089c, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xdd400000cdc00000cd400000bb4, 0xe2400000e0c00000df400000de4, 0xe6400000e5c00000e3c]
private def c_4_0 : List Nat := [0xf1007c6e197c00c9f1c9007d85f1007df07d00f016805254a5f000867f185280f000d6e506d300be0c060600c9d3e8061e49740600aab358e800e80c3b236e0c, 0x7dc1f2e81e499b743758f1178611a2adf3975dae66b1b76259a60600aea348ae00a25445a3a666624abaf300bebfc0c13b237c12f18b499344f200580593b00b, 0x189b050b62b0b11166a2a3b2546370952b436d43009bd6aa1e74170b0586b8b0115da2adb9ae5966a6b162b700bebfc006e5d5c485d47dc2c30600bebfc00685, 0xb993965a387806004449934300bebfc0d6cbcac11f4449aa1f00bebfc0d6cbcac1859bb71974170586b85a5da678b939385e874396631f0ab270b0684aa21f00, 0x6bebfc03b230c656e85127dc1c2c30a8b43c4e4e0e3e20c0005f1b8b0985d99b14d0a00bebfc006cbd6e0ca85e2c1e3e41f3b237c121786438b05b8b05d0a0b, 0x7a6c1c1a006d733d366a787a6c1a1a00a3b2503c00a25e64a3b2575189a926596c783c38009b050ab09864a3b24e0a00bebfc0c12fc243c3e5c4e4e0e3e21f00, 0x850cc91f9b06bebfc0c17c051786180af158e811ad0ba2ae641a995db562ba4a709c245773060018179b05b85db95e0a113899b13c1a0a001a246a703d307b, 0xbebfc0c9c11a9b74583717f18611bda2ad66ae06000cc91f9bbebfc0c1850637e0e2e3e40ab91a740517b8863978595aaaad0b11b005001e19aa1a005d60b80a, 0xbfc0c9c1060a7c74190bbc67bd118681831682844806003e256a0b0006d305e7e6e1e085bebfc0c9c112bc0a8b1e256a3e19930a0037f10a00d305e7e6e1e085, 0xcf3bd0e8d1d2f04c337e0a0600379bb3354f940a0005d37c14061f7f5356a40600d3bee1e7cee0e643cacdcc0600d3bebfc0c9c105e7e6062f430500d30585be, 0x800ba47ef00b005755a50b0005d31315860a0005d3bebfc006c10aa4567fa51357800600bebfc006c105d3f0537e7fa55713800a0005d3be062fcacbcccdce, 0xbb1a3b28bc650ebd30000a06051f1474300498891128a21f00828154300006d386720498891126a11f00049e9d6004000c0605029e9d5d17000605d38681140c, 0x9860999d6132a20eaf09084baab25b4142a7952121000503be10bcaf3b090893965b3a7932005452bebfc0d30a0bc1060514747c30192d848c462e6d32910807, 0x7b6d46331c7a920d07a607006c8a8c01602b8e3300523026722600a2a16721005452061f7130722d8d212726a11f000652541f7130722d74058b030a2c6dd386, 0x21013027728d2d0100520799065421681fbebfc0d30a0bc1056b347b6d0d728c14012b7c8e40609b0100291ca822b25c5f8e0d001f54520a0605679b266b3f34, 0x54170c1f0a06050e07b604016b347b4647ac0100011f54520a0605d33086722d2c748b8d6d34791b08100ea2010003b6af5b0908ab0800540c11010700545206, 0xbebfc0d30a0bc1055d03b97c3708005755170700bebfc0d30a0bc10605860c14741983844804000652540c1701a29a2107bcb62304748b320100a2a165070052, 0xe2d9dee3dae4dbdddc0c0001078897bebfc0d30a0bc1c2c319251aaac4b42008000401060507020c08a09b8b0e6523bd0700060502089b8b672823bd71110c00, 0xbe379b8b1023bc2812406b0400bebfc0d30a0bc1c2c3060501040797df880e08748b10a20cc4c558c6adc7ae0d01000f3d246d0d00bebfc0d30a0bc1d7e0d8e1, 0x100bebfc0d30a0bc10605df0c040719588b0400bebfc0d30a0bc1c2c305df0cc4060182148673931e09af0e10ada2a324884591313d877b1d07000a06018205, 0x27585031677050300012904900500012e2b8f0400010285758676182977030001c80200bed305060a018214860402039b8b9f10235cefe7e9eeb9e6eaedebec, 0x1770200060315030006028606000603140600060706000708746e2f070002016f0800020169070004060600012d2a8f06000304040001029076137704040001, 0x302018f01000205020002042c03000302]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 666115 522672 autsM_0 autsA_1 autsB_4 specs_4 [] 8 8 255 63 107 37 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 522672 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1817504) = true := by decide
private def ptags_5 : List Nat := [0x5a4b50005e2b500004706300027063, 0x569350005ed250005a4c50005e2c50, 0x5a9358005eb258005e2f58005a9350, 0x5eb260005e3060005ed358005eb358, 0x5eb268005e2f68005eae68005e2e68, 0x5eb070005e3070005eb368005ed268, 0x5ed280005eb280005ed278005eb278, 0x5b9820006b1820005b1820003b182, 0x6b2820003b2820005ba020006aa02, 0x3990a00065b82000543820004c382, 0x4390a0006a10a0003a10a0006990a, 0x5438a0004c38a0006b18a0003b18a, 0x4c39a00065b920006aa1200065b8a, 0xff400065baa00065b2a00065b9a, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x110400001084000010740000105c, 0x113c000011340000112c00001114, 0x155c00001554000015440000114c, 0x168c000016740000166c00001664, 0x16e4000016d4000016bc000016ac, 0x19840000188c0000188400001764, 0x19d4000019bc000019a400001994, 0x1ba400001a1400001a04000019f4, 0x1d0400001cec00001cd400001cbc, 0x1dc400001d4400001d3400001d1c, 0x1ddc00001dcc]
private def c_5_0 : List Nat := [0x20cc20086b0580882440d5e105b1080068e62340448b180ad052640201122c68e0408088204a508bd80c18035314a0342712012a61025388, 0x2e0100883010909a40a02859a010032209d22038208043134245118247808003104090e7d2130c0022e5310488023d42a74f1f3f8308586, 0x956088d261590e00e1cbb7a3479756c850d003520d004c52e1a0008b1801c39775f00bac2c0603a8df407e2c001081803872edeccab2c200, 0xb1988652002555b187164c640001041860e20204ceb21e6da236d0dcbb7af9934dc70018181011c204871b367d0a34a9d42855a9000105b8, 0x9b6ae5b0800d8f2e7191934d85801c0420400e0584212a688133839f1e5d5b2141000416e0808121c69fb23cbda656ee5dbd7cc9a6e4000b, 0x808e5204006021018100181040a08006181c08d0c0024a0e002580c0020e021860210273873e3cb8b56caf8abd3acdd]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 1817504 autsM_0 autsA_1 autsB_5 specs_5 [] 7 7 127 63 38 26 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1817504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_5 G hModel
