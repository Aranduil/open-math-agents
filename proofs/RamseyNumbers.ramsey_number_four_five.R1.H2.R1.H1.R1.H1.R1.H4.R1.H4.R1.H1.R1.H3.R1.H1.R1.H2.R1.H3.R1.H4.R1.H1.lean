import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 628384) = true := by decide
private def ptags_0 : List Nat := [0x1801b18b000570630007664b0005e44b, 0x1c00f28b0c00f28b1c01718b1c00f18b, 0x516710005147101800f38b1c02b28b, 0x49c71000518710005d671000596710, 0x5207100059e7100059c7100051c710, 0x5e471000564710005e2710005a2710, 0x5ea71000568710005a671000526710, 0x51c8100049c8100049a81000498810, 0x564810005e2810005a281000520810, 0x568810005a681000526810005e4810, 0x596910004d691000594910005ea810, 0x59c910004dc910004da91000558910, 0x526910005e491000564910005e2910, 0x496a10005ea91000568910005a6910, 0x568a1000526a1000564a1000518a10, 0x568b1000526b1000564b100059eb10, 0x51cd1000568c1000526c1000564c10, 0x526d1000564d100059cd100055cd10, 0x526e1000564e1000520e1000568d10, 0x568f1000526f1000564f1000568e10, 0x456618005eb2100056901000527010, 0x520618004606180051c61800458618, 0x5e461800564618005e2618005a2618, 0x5ea61800568618005a661800526618, 0x458818005168180049681800456818, 0x4608180051c8180045c8180045a818, 0x5e481800564818005e2818005a2818, 0x5ea81800568818005a681800526818, 0x45c91800458918004d691800456918, 0x5a2918004609180049e9180055c918, 0x526918005e491800564918005e2918, 0x556a18005ea91800568918005a6918, 0x568a1800526a1800564a18005d6a18, 0x564b18005e2b18005deb18005eaa18, 0x5eab1800568b1800526b18005e4b18, 0x568c1800526c18005e2c1800460c18, 0x526d18005e2d18005a2d180045cd18, 0x5e2e1800460e18005ead1800568d18, 0x5eae1800568e1800526e1800564e18, 0x526f1800564f18005e2f18005a2f18, 0x5e3018005a3018005eaf1800568f18, 0x4d6520005eb2180056901800527018, 0x5e2520005a2520004dc5200049c520, 0x5a652000526520005e452000564520, 0x496720004567200049472000568520, 0x45c7200045a7200045872000516720, 0x4607200051e7200049e7200051c720, 0x5e472000564720005e2720005a2720, 0x49692000568720005a672000526720, 0x45a9200045892000556920004d6920, 0x5a2920004609200055c9200045c920, 0x526920005e492000564920005e2920, 0x4d6a2000496a2000568920005a6920, 0x5a6a2000526a2000564a2000518a20, 0x5a2b200051eb20004deb2000568a20, 0x568b20005a6b2000526b2000564b20, 0x568c2000564c20005a2c2000460c20, 0x526d2000564d20005a2d200055cd20, 0x564e20005a2e2000460e2000568d20, 0x564f20005a2f2000568e2000526e20, 0x527020005a302000568f2000526f20, 0x55662800554628005eb22000569020, 0x5e2628005a2628005dc628005da628, 0x5a662800526628005e462800564628, 0x4a0828004dc828005ea62800568628, 0x5e482800564828005e2828005a2828, 0x5ea82800568828005a682800526828, 0x564b28005e4a2800564a28005d6a28, 0x564e280059cd28005e4c28005e4b28, 0x5eb22800565028005e4f28005e4e28, 0x51873000458730005d673000456730, 0x55c7300051c7300045c7300045a730, 0x5a2730004607300045e730005dc730, 0x526730005e473000564730005e2730, 0x4d6a30005ea73000568730005a6730, 0x5a2b3000526a3000598a3000596a30, 0x526c30005a2c3000460c3000526b30, 0x520e3000460e3000526d30005a2d30, 0x526f30005a2f3000526e30005a2e30, 0x516a38005eb23000527030005a3030, 0x568a38005e4a38005d8a38005d6a38, 0x5e2b38005a2b380051eb38005eaa38, 0x460c38005eab3800568b38005e4b38, 0x568c38005e4c38005e2c38005a2c38, 0x5e2d380055cd380051cd38005eac38, 0x5a2e3800460e38005ead3800568d38, 0x5eae3800568e38005e4e38005e2e38, 0x568f38005e4f38005e2f38005a2f38, 0x569038005e3038005a3038005eaf38, 0x5e4a4000518a4000496a40005eb238, 0x51eb400049eb40005a6a4000526a40, 0x5e4b40005e2b40005a2b400059eb40, 0x5a2c4000460c40005a6b4000526b40, 0x51cd4000526c40005e4c40005e2c40, 0x460e4000526d40005e2d40005a2d40, 0x5e2e40005a2e4000520e40004a0e40, 0x5e2f40005a2f40005a6e4000526e40, 0x5e3040005a3040005a6f4000526f40, 0x5a2b48005e4a48005eb24000527040, 0x5a2c4800460c48005e4b48005e2b48, 0x460e48005e2d48005a2d48005e2c48, 0x5e2f48005a2f48005e2e48005a2e48, 0x5a2b50005eb248005e3048005a3048, 0x526b50005e4b5000564b50005e2b50, 0x5a2c50005eab5000568b50005a6b50, 0x526c50005e4c5000564c50005e2c50, 0x5eb250005eac5000568c50005a6c50, 0x5e4f5800564f58005e2f58005a2f58, 0x5eaf5800568f58005a6f5800526f58, 0x5e5060005e3060005a3060005eb258, 0x5eb06000569060005a706000527060, 0x564e68005e2e68005a2e68005eb260, 0x568e68005a6e6800526e68005e4e68, 0x564f68005e2f68005a2f68005eae68, 0x568f68005a6f6800526f68005e4f68, 0x5e3070005a3070005eb268005eaf68, 0x5a707000527070005e507000565070, 0x5eb278005eb270005eb07000569070, 0xa1062010910620108906201005eb280, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xac462010a44620109c4620109446201, 0xb5462010bd062010bcc62010b486201, 0x998820109188201089882010bd86201, 0xb9882010b1882010a9882010a188201, 0xb5482010bd082010bcc82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xb50a2010bcca2010b48a2010ac4a201, 0x944c2010bd8a2010b54a2010bd0a201, 0xa48c2010ac4c2010a44c20109c4c201, 0xb54c2010bd0c2010bccc2010b48c201, 0xbda82010ace22010a4a220109ca2201, 0xbd083010b5083010bcc83010b488301, 0x99ca301091ca3010bd883010b548301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b50a3010bcca3010b48a301, 0xa44e3010944e3010bd8a3010b54a301, 0xacce3010b48e30109c8e3010ac4e301, 0xb54e3010bd0e3010b50e3010bcce301, 0xace23010a4a230109ca23010bd8e301, 0x9a0c4010920c4010bda83010b524301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb54c4010bd0c4010bccc4010b48c401, 0xb4904010a49040109c904010bd8c401, 0xb5504010bd104010bcd04010acd0401, 0x924e50108a4e5010bda84010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb48e5010a48e50109c8e5010ba4e501, 0xb54e5010bd0e5010bcce5010acce501, 0xa45250109c52501094525010bd8e501, 0xb4925010a49250109c925010ac52501, 0xbd125010b5125010bcd25010acd2501, 0xa4a250109ca25010bd925010b552501, 0x8a506010bda85010b5245010ace2501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xa49060109c906010ac506010a450601, 0xbd906010b5506010bd106010acd0601, 0xac526010a45260109c5260109452601, 0xacd26010b4926010a49260109c92601, 0xbd926010b5526010bd126010bcd2601, 0xb5246010ace26010a4a260109ca2601, 0x9a507010925070108a507010bda8601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109c50701, 0xbcd07010acd07010b4907010a490701, 0x94527010bd907010b5507010bd10701, 0xb4927010a49270109c927010ac52701, 0xbd127010b5127010bcd27010acd2701, 0xa4a270109ca27010bd927010b552701, 0x94528010bda87010b5247010ace2701, 0xa49280109c928010ac528010a452801, 0xbd128010b5128010bcd28010acd2801, 0xa4a280109ca28010bd928010b552801, 0x9ca29010bda88010b5248010ace2801, 0xbda89010b5249010ace29010a4a2901, 0x6ac8311082883110728831106a88311, 0x730831106b08311082c8311072c8311, 0x728a311083c831107b8831108348311, 0xb41631109b963110835631107b94311, 0x728c41109bdc31109b9831107b98311, 0xab5441107b8c411082cc411072cc411, 0xbb164110bbd44110bb944110bb54411, 0xbb984110bc164110bb964110ab96411, 0x8b565110bbdc4110bc1a4110bbd8411, 0x8b5661108b946110935461108b54611, 0x73164190bb944190b39441908b96611, 0xb4164190bb964190b3964190bb16419, 0xbc1a4190b3d84190b3984190bc16419, 0xbb94519072ce5190728e5190b3dc419, 0x9bd47190b3947190bc165190bb96519, 0xb31671909b167190731671906b16719, 0xb4167190b39671909b9671908356719, 0x9b9871907b987190b35871909b58719, 0x9bdc719093dc7190b41a71909bd8719, 0x6a9062109c1e7190acdc7190b3dc719, 0x6ad0621062d06210829062107290621, 0x7b1062107310621082d0621072d0621, 0xab16621083d062107b9062108350621, 0xbc1a6210bbd86210bc166210bb16621, 0x83d48210bb948210bc1e6210bbdc621, 0xbb96821083568210bb1682107316821, 0xab947290abdc82107b988210bc16821, 0xab987290ac167290ab967290abd4729, 0x7312831082d2831072d2831062d2831, 0x7a9283906a92839073169310ab96831, 0x82d2839072d2839062d283908292839, 0x835283907b128390731283906b12839, 0xab9483907b94839083d283907b92839, 0x731683906b168390ac14839083d4839, 0xac168390ab968390ab5683909b16839, 0xabd883909b9883907b9883909b58839, 0xb39693909c1e8390abdc839093dc839, 0xab549410b3dc9390b41a9390b416939, 0xabd4941083d49410ab9494107b94941, 0xab969410bb169410ab1694106b16941, 0xbbdc9410bb989410bc169410bb96941, 0x4b182000431820003b1820bc1e941, 0x6b182000631820005b18200053182, 0x5b982000539820004b98200043982, 0x3aa02000659820006d1820006c982, 0x5aa0200052a020004aa0200042a02, 0x4ba0200043a020006aa0200062a02, 0x5ca02000642020005ba0200053a02, 0x65a020006d202000652020006ca02, 0x4b282000432820003b2820006e202, 0x6b282000632820005b28200053282, 0x5ba8200053a820004ba8200043a82, 0x65a820006d2820006ca8200064282, 0x65b020006d3020006cb020006e282, 0x5cb82000543820004c3820006e302, 0x4990a0004190a0003990a0006e502, 0x6990a0006190a0005990a0005190a, 0x5210a0004a10a0004210a0003a10a, 0x4390a0006a10a0006210a0005a10a, 0x4c10a0005b90a0005390a0004b90a, 0x6d10a0006510a0006c90a0006410a, 0x5b18a0005318a0004b18a0006590a, 0x4b98a0004398a0006b18a0006318a, 0x6518a0005c98a0005b98a0005398a, 0x53a0a0004ba0a00043a0a0006598a, 0x5ca0a0006420a0004c20a0005ba0a, 0x65a0a0006d20a0006520a0006ca0a, 0x6cb0a0005cb0a0006430a0006e20a, 0x6e30a00065b0a0006d30a0006530a, 0x6540a0005cb8a0005438a0004c38a, 0x6c992000641920005b9920006e50a, 0x6e192000659920006d19200065192, 0x5aa1200052a120004aa1200042a12, 0x6d2120006ca120006aa1200062a12, 0x4ba9200043a920006e21200065a12, 0x6ca9200064292000542920005ba92, 0x543920004c3920006e29200065a92, 0x6431a0006e512000654120005cb92, 0x65b1a0006d31a0006cb1a0005cb1a, 0x5cb9a0005439a0004c39a0006e31a, 0x542a20004c2a20006e51a0006541a, 0x65aa20006d2a20006caa2000642a2, 0x5cba2000543a20004c3a20006e2a2, 0x6432a0004c32a0006e52200065422, 0x65b2a0006d32a0006532a0006cb2a, 0x5cbaa000543aa0004c3aa0006e32a, 0x6e532000654320006e52a0006542a, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1cc000001c4000001bc000001b4, 0x5540000033400000224000001d4, 0x5740000056c000005640000055c, 0x5a40000059c0000059400000584, 0x5dc000005d4000005bc000005ac, 0x664000005fc000005ec000005e4, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8b4000008ac000008a40000089c, 0x904000008f4000008dc000008bc, 0x9ac000009a40000099400000914, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xda400000d9400000d8400000d7c, 0xdec00000de400000dd400000db4, 0xe1c00000e0c00000e0400000df4, 0xe5c00000e4c00000e3c00000e24, 0xf0400000efc00000ef400000e64, 0xf3c00000f3400000f1c00000f0c, 0xf6400000f5c00000f5400000f4c, 0xff400000f8c00000f8400000f7c, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x108c00001084000010740000105c, 0x10d4000010bc000010b4000010a4, 0x112c0000111400001104000010e4, 0x114c000011440000113c00001134, 0x1184000011740000116c00001154, 0x11c4000011b40000119c00001194, 0x1324000012440000123c00001224, 0x168c000016740000166400001544, 0x16e4000016d4000016bc000016ac, 0x178c0000177c0000177400001764, 0x17e4000017d4000017bc0000179c, 0x19840000180c000017fc000017f4, 0x19bc000019a40000199c00001994, 0x1a1400001a04000019f4000019d4, 0x1aac00001aa400001a2c00001a1c, 0x1bdc00001bc400001bb400001ba4, 0x1cc400001c1c00001c0c00001bf4, 0x1cec00001cdc00001cd400001ccc, 0x1ddc00001dd400001dc400001cfc, 0x1dfc00001df400001dec00001de4, 0x1e2400001e1400001e0c]
private def c_0_0 : List Nat := [0x40918e2d9ee83d07e104648cb1794824d0d477c299fd40e40a2f8000661e4efc5e0003354824d15c42119c5d00098d320ff8b80022d1ee83d07e1044688f19232c5b8b91762f45f8c518230c5b00110e8650d001074ed50c, 0x4f80ca310008b481cf741e83f082234478c919526a1c0f325d3e49933726d5ec9d06d279074a09431840045a3dd07a0fc20408a15434638b71722ec5f4d31822f8008c09350e0798c0000841185207f43c8533bf1800045a, 0xa09058364160022d1ee83d07e104648cb17c9fa0750f1847f1e18b805c29a068c543a87a900d477e8803657e9ac3c0cc0508451b0f6a2200125a6c219440000cd0f277e8780006492d3610c5203362f50e00116903a56, 0x85492d4710c854000299f402e0c905c2a4c895880a1a0be8c4f587806cb02150002102ba182698550be1642e854000299f402f16a324653dd07a0fc2088d11e1142484d09d43d1006482e2e1088602ba1542c4d30ba17d12, 0x3369d8002892309913186a218a38cda5619a8ec57a3a4244002f21d85800288c5a3dd07a0fc205209361520f3fa81c8c264202a0944a06068a8940819252aae150008b51923286a3dd07a0fc2088d11e1142484d09c0bd12, 0x89b16e4cc4e8c726e2849d8a327a504a10649f1258fd4ec002155118b47ba0f41f84111a23c488947f503a764381e626c5b89d18e280fd8a29d80045a40e7ba0f41f8407f63246523099080a8624d0b11c27619a42d2b28e, 0x24c9d8002c05480655122906a1f4f4d130010b28942c00066c1b836a1eaf6890004969645f926a1e3351b2380530b00045a3dd07a0fc203f48107e9188c30a80045a3dd07a0fc2088d11e2444a8c91961527602e14e87c97, 0x85b0ba17c30a222b87f1084714440045a8c9194f741e83f08223447845092134274ed0a214c2b85a872308a71fa4990d511001168f741e83f08232465a229d90220d41c7e8edc2a3fb0b14824d0d42b8ef829a260d925a6c, 0x1627761700006633c3d9df85c0022d4648ca7ba0f41f84111a23c2284909a13a768510a615a0441c7ea1542e3fb0be185148584fc7f4618580014824d2114500045a8c9194f741e83f08223447845092134274ed0a214c2b, 0x8607f40b8534968690585b8b8a1e180002188d82d926202775470534170c00045a3e814cfea0720216d1d9dd1630bc0045a3dd07a0fc204c919232c4688f08a1242684f0a217256a1e3343c8534387f503901204a191d85b, 0x8b89d8002768594461724d52116a324653dd07a0fc2088d11e1142484d09e1443027e81d43c6202e14e2e510a1d455030f6a2c0d81426b4ec0011b12627e16d471dd4340d92da82203458001f43be1728a8004c916a178f6, 0x4087b83d8a74f29a4f423002e0921621a51c79c1b25b57e4046623648c2c6888004ed0ba2d2043c07b94824d20c2b137c300d877e31000030095484300008b917c2c85c00142a860bb0b00045a3dd07a0fc20a229d942a86, 0x57c8b9179e524c1f019a4b51c9ec8085f4cc804f41050480a15d2010011693b1e03dd0ba315161583350e2790f74580046250d16902276a2277c2983341e7a103a690be09515a323ce0654c22904c1b95dd160010b94345a, 0x5434600045a3d081c2da9d00083d068534260028b45a4ec780f70ac19a87134201578af68b8a73d08c03e1e70680d906817496a394e824050ae882a554b899c5e87d42685458a010008b91787ca2e0013445a3c066c3da7c, 0x48c1fc58a1aa3800117024050ae1582ba20b45d0eaaf0dd46c002768b47ba8aa1353a14c1ba0ea314654726c24d46800230a2a0a414238532aec2e01b0328954c06e04e779168bda320002da6c0520a035a9956006c0c834, 0x4cc8745885e5068f06651e0008068b45a4ec7828d22e45f470f420727e4982fa38a3a92d470702188728e0000fe1f90e26b20c1b437ab9a3a0022d1e545e8b8f01ee0a605cfa1df27ea1c2ea06a36a391b0364b6afd5e8cc, 0x42ca883ed1c00145a2d2763c07b900d1c33747a8aa9d06684d0751951c9b09320100145414d19050a655d86b57006482a983fc09e8c800337168f01ee45c8bcf28333e84fd03a874f89b00b85d04892d030284e28d55d105, 0xa207a10393f0be7d138c300daadd008008b479517a2e3dc780561060a605cfa13f50f4413905d06546d0351000080526c5a4ec781481064d07b856516a2aa75098290a69c95ca0e0b64981323051cae01b06c580a9066019, 0x48a9c91b10516299e8800051c92c83828570ae935a355324168ba55406a840d0c13ed4400027685c8bd172018b4780f71e840e4fc7e9260be92c3f2824f747466a388600022d2763c07ba8b201520934830aca388b9179e5, 0x5749ad1a905a2e95533aa12522f458a3ca360022d20650e7b81903657eaf5358cc0509193923615a2c508a670bc4151bd160011691722f85c794299f427ea1c2ea061fc934ef9e03dd440190360feafd5ea6b43433014246, 0x24d440002018b49d8f01ee3cb0ba18017a202b1268cda360c95eabca2f0c00024b4f83f68d8008b479429c2e3e877c7f24da2146c3807f51d4400045a45c8be171e50a67d09fa870ba8187f1e03dc8950d51651c41c142b8, 0x42614c1ba0e5209368a106570adc1351c00144218201a38a392591820e9350e07b4d346a8d000a210c22d01740883a8a9260369b014828533470004304031693b1e03dc2b126a1c19a29c3da304f2af55e07c3ce0d93e51b, 0x4d29e42f0254fea606606e48a7b8004304031693b1e03dd4428d51ca2a77d022868db1885387b4609a53cc2c0d91b0f383657e331232458ce416348174348040011820e99c808b146d1a40045a3c119233c6b8d31aa33800, 0x4d89343fc620007b92324546e629222012489d85f9ef04a7d0ef8601f89b12687f8600014729320c9350e07f4ec00155a9a1868040045a3dc9d8f043040283cf420753a29d0228550d1890e05f15879d15a323be06419a29, 0x8d4000f7276470a415d8fc43829c3007f0b49b11786f4ec00134c303dc62a31023426094f7a764fe8241aabc199074ed2760007ba3529a4ec4913b0003dc2fd1b05f2548ac53a2f462166350008fe08c118003e877c300fc, 0x14e794f0879a291a8002693dc9da3518a8c408d098258d69350e0a70fe7943507955c9d80018a2104195c8273fc8247dc6b0009a51c2901f8870538600fe169364313ca8bd170240de174f92994869f461d1749641c58a5b, 0x1628f2180001f88702d4313b50ca19c3486b0d87d9244aa9d8001ee4eca207da084703f10e2550b449218c3286676a1b43486a820001ee4eca207da7e4d262a31023426095040345791a90e1088d6972180cc83a76904000, 0x866768f443486b0d93b27f5111a855a453e64168802706b4694627d5564a23500004e0d40d28ca3400106a133fe090852b9a20000f7238438169184313d076933a5517a919229f3860869108170fa1b906a8c0351a800101, 0xa3b47e2102342609690209a400014427f04e0d54627d251480001f43bf4802d442884000fa1df1f81692a9da157480002775344aa8f80046e7cd1e8fc4389542d1058627a2882b904f474002084d27b91c0fc43816a18c32, 0x51148290a4646e8e4f9a3da343f10e06c0b48bd174313d0176912134fa7c10d1ffa2e1f457a5b42a2b4f800017e05d0aa0d0fa1b80d28ca4400290c4392c33290800a183305ec9786d2621ac328670d2908005109a4c52ab, 0xa284221a2bc4394803c9f00014307da4c4aa86c661060b2af5571e806d490002763e808d098251f66292352224895635a4440348c0050c8f52321b48b86b0d2900598f685a4486a90f488004328674800046a4109a4f727f, 0x86d0dc3e4393cf0ec1a03641aab81246a00128a4bd0c93126651c9b9492765349e94f28254ca1958839044ad4b800257a0d578af41a2080009a4f72088d4628f80fb4ec7d011825a1884d07523a4849290c3657e9721a834, 0x8834929043486b0da1bc398770f62050c0008724c4a30d54914da5520b4900012417a8e692000887258560cd49b2bc001ee4d27c2351f00011aa21c9615833526c6a0014305624d4383355eabc4b94828bc3414f0d4f4230, 0x4d8a0d400bf0fa0d525a0f3fe2b41221d4e642a928003e066cf750c4667be920333e877e21a760b41ed4423945e7a02fc42a42a0e9080092d10e1887919a77e2180004805d475240012be860ac49a870668cf0f725e511ef, 0x1569306607d57c9cc0023847b48c2f273570099398002482f51ed210007ba9043486b0da909f03374303d9e50667d07e276a4b1085ec420008bd172880ba7951bd250c07a00bd244969cc8086d4ceae082d250007cd1ba3c, 0xa454985ec7a8f71f03cc7d4391f8832730002ad2aa4c1f83311c4a220d28e930004708f691525a43488000fb0b286e928001f81690e4420007c0cd9eea194821a43586d1090e1df1f80cd09a3841c41a90aab45a06514a73, 0x56eae251a2e45e1b6938005209348347e8fb1fc7e1f442710e90aab54c3312323da4548d5c2b704c838f38530da7a1170a74248a460d230011ea1b47c86b4821a4430009ce4b0314e600018c43062000f71f0a189ce21238, 0x89d13e28c5e49a460fe81706492d450008887ea28a730007b8f850c4e6a41268fc20c7d23fc8742748e5148851522a90c8b5572364748f9212464918a210095571e141d1ac3d29a3d006cf800046749e4949392b25249000, 0x3fa0dd2581b532098142b9914002221e041a838fd460570adc1346b0004228a21c0f31800050d3e07ba224593c111a23c558ad15e2c4488951322744f8a2a2a30269514002869ee889164f044688f1562b4578b11222544c, 0x3dd1122c9e088d11e2ac568af1622444a89913a27a738baa28f7a0e9148e14805aa1e8708c1fd06e92c5f81b556a645e82848885834c8d001434f81ee889164f044688f1562b4578b0a2906a0e3f51ad1c2900b543d0e118, 0x89e9ce2ea8a9148350748d8c01a934a1c2307f45fa4b43466c1b07aa262fc0050d91a7c0f74448b2782234478ab15a2bc5889112a2644e89e9ce2ec8a0d477d0e1183fa0a5451ef41c2fc0daab17a9110b06917e002869f0, 0x5209341b106046a90fd01b2312290d28a001436890365209355206a20c77e222130a60a40cd133f4a5c3d51404cac2450000a60dd07290046a28001f43be168f8000a1a7b8f844488d154f045988f15a244578951622644e, 0x7c1361f28a81a811a1c218418fec540008e02d442439110fe9184c82c485a438a8000f71f017e14d4548a24c9b014a3891b109074545140000d828533234001f00a692d4702947016a2121c8887e88c48a00014c1ba8a, 0xa4ca280050d3dc7c05fa8a8a92291c2900b5108cda1c8891187f4474e695a2444f89513a2625600143435023439164834468aa7f623c562311222ba738951622644f89d2280028a17e7ba2a13f24c8e125a8e0d44310e454, 0x8690d61b1f4a4284c29829556795072b903206c1328e5700dc362a65448b51487d514002868bf3dc7c12b47f90f22244c8b51511a23c488a912a2644e89e9cc7f1184707f6358534ac00126a1c0f31500050d88548a46521, 0x514002189e58832300050d3dc95a189e0a410d21ac3617ea289f8fc4ec9350e05c3ca8bd1705302f224c55245731891b2773361b90d48b17a919088d21622b52da8a000ae63106e45922c002b856e1b644800a1b0c4f0520, 0x91814c0bc3c9134901219b0feae51b2774341b64586e4862f4690b142296c56a770010ee1e43e8780021f43f87c002869ee4ad0c4f05208690d61b4378722fd451068770f126a1c87f2328a85c0a60de90a0e55606c14a8e, 0x57a3321f00086283cf41e03ca8bd1748951462837a3853290d5d93f4ec83013a4253030545000912ae63106d04aaed1c02727e9d90628a001434f72568627829043486b0da1bc3917ea291c29027e3f13b21c0b879517a2e, 0x87923053a1c20c3f11c25600143618a0f3d07829043486b0d94551514e16d0e1f21f88e290aab45b0f8358255729b10707a0328a43728f4021f5232bc1988040050d14f0c55c2b704c79e4486f4248a5360c10fc1e9232bf, 0x4e6462300ae3fa9955c2b70a605c84a1a4967f01902606cafc3c0cc42229cf5232912a280050d862782900ac8689350e43519b0da1bc398770f62048c0f71a9562770014345f9ee4ad0c4f05208690d61b4378729dcf4201, 0x15e1bd1f9eb0003fe1e9fc4520d80caa487a0021f9fc42042413aba880000130365610fc0020a3d50f61f0001fe174fe23206c1e15fc3d00111257aac001434f72564ef1fe43c888a83345629088d1ae23c488951322744f, 0x50ae9580690687b5578274160010583687f0f55827505082c0050d4ac870561ee8b29de234478ab15a2bc5889112a2644e89e9cc8c2653fa2b866a908c02fc7f05302e92d05c3e8808fa1ea753d60d8142b03d6000fe1eb, 0x3d68680b92641c8340da0b5480a41b26c3d600286a564382b0f74594ef11a23c558ad15e2c4488951322744f4e6461329fd19aa42300bf1fca282d9eb41c83505829a300da1fa3e548a5c0d9eb0000d80caa447c00105a6c, 0x41692d3a81741c06c142ab548ae85e8693bcabd068bf0000d15101a55e0013628e24c9d4000320f48390d036036a9105800a1a9590e0ac3dd1653bc4688f1562b4578b11222544c89d13d399184ca7f466a908c02fc7f28a, 0x92e9724c0cf3d68442c8694f082c0050d1562f52a9eb001435451ee4ac9dc5f85a0d49b86687b92f12d2e49889511a240bf001434f74595149593b8bf4382b22345588f15a24457895162260cd89ca4227a73231180fe9eb, 0x336a280050d19a7b85719b851284ed9ee0002b08c2593dc002869ee4ac9dd452ac8b22fd05c468ab11e2b4488af12a2c44c8a83362729089e9ce300ae4f03305eaa617e001202110d29e00050d5589de210ac49a8722a06a, 0x55e0002c878508a280050d88911a23c488942fa0f41f19b25e5144b89b26651c5b84513a4dc248a12761327393d09e501ee8c2a2a31ca11fa66d2c9ee001436224a294711a23c4889512e524a69512aa564ad41d0a904259, 0x8549345f46e8f50f40050d83d1ee0f8cd8f90823e85a8fc9b83542a0014362244688f1205f44a17e7b94824d0d520243c8191016a2646b51513a27a738c0460572b856ea2cfea652120c8fe24b036aa85ea4042242853a21, 0x5049802e8ff43c970002935241bd49000a1a2fc5f46e88f1185647a180594edc410307921552044b0d21ac368710ba1d1278789a1498cd0e09b92e000a1b07a0faaf8550821e8cd92d2892e47a9461ec5f20b416002868ac, 0x6c0d28da133fe8280daaa4a6a647f80a512a609480a0001b28b86a946a480022e46029d37000a1a9705f8be8dd11e230ac2caaa69022586829e1a9e486c06109c384088380cc3a24e16d4ea2450ea4a1d8cd4dc0a53a87e, 0x14002868cd4170c4f00ac4b89dc0507b19e88cf580a00143466a684169b92e4313c066c3d8cf4f8af8f2a2fa2f0b90ba114f63f43e85f4c27a082a4056a090678004d10c65126e3c09e55eabc490a2e8b87c5241714e9e7, 0x1800028680a8627829025c1590d10e1e486a2f909aa75510d91181941c8182992853aa1467800a1a82e189e0a40971370ac8690d40524d17caa21b22314e7a11281b40c79c2e92a50e0280050d4169706680a17c88d4e07b, 0xba8280050d19f07a0f80a1802fa372a75511be3d4708e31ec564208f91c8f247d8e684e3f0198ea83a3b4798ef1e066800a1a3005f46e8f511e230ac4b907a3dc2a83e3363e1e48411f40c47e3de49d452221f62ac82a37, 0x3dc2fe4bca289b2665244e93729a284a84e72aa8a0ae4170a1058009392ae51a7817aa59138694160028680a19a870562ac88d11e2444a19e7ba25c4c89d13d39c5da282b87f28a4648b45e92448077942289a3484cf520a, 0x3d433d0e0ac3dc1762e2328ba1e02f0fe5089dc0050d41633c050cd4382b0f722d54c1e12e000a1a82c66aac0148705644688e33cf70cc17aa9920000a1a33c66aac4151923280a4382b22344783d07e1142484d09e2444a, 0x41e06e870be0007a9148350328414e000a1a829430cf19aab2324650148705644688f07a0fc2284909a138bf5124fc7f23c42e3da1429900082866aac40a029099ea19f192328780d217936a92001435050cd55881405213, 0x3c8a2c5f0003be790561184b27f4191e4001435050cd5588150680a4267a90e0ac88d11c679ee4eea194923245a2f54c9295441f05f0be0014356045a3c82b2231e088e2f85faa45381f4f683540a1750327b5044fc7f248, 0x8509e0f5000a1a33c050cd4382b0f71e4580971200be4647780d2a24521f0f2000a1a9712020b17c33c050cd4382b0f70783bc0d40d2a23c800286a0a0143350e0ac55911a23c4889433cf70bf4268345f44d89d14139d14, 0x15c420c52174890a07b00a001434678cd55882a324653c81a52e24017c0290e0ac3dca405f9ea1ec2b8fd2634c89115d10c2127f54a053050069080ae001435200cf19aab1054648ca0290e0ac88d11e0f41f84509213427, 0x4d31b29206c8ce0d95f8cc48c9163490517c0005628550c2fcb28320f74914726f050ae882a6240699c7f9ff4bc0d45700017e06056000a1a02867c1e83e3345fa1c5582b2231ee88ea41054648451961242684e900f2069, 0x46c0d81b8cd580980660b148c2f80000aa1a2fcb28a74349a24b05ca2a8e1098ac20c0a50727506c9ed60260202a1d1b0ff1629792307d06a2acf18cd0014340526e17e596189e0408a1a1742c8da29cf39e843446057279, 0x3ca49d4ea380529d41b0373c84608321a4e416c5f000014b01414313c033d300f60fa8c10f05b1fea1cf20005029787f8f60014350b22215633c0050d0142fcb2c313c09b85f1273e88e05620e3ca29d4ea1a0523f48c275, 0x4ce930588cc48c7b80050d0148e0fa0bf2ca0a53aa9a06c0dd412c03c8980f543b20a3312a2461fa2c51b1ed001434052b904cab55c0cc48c8f47da548d27a800106210ae55c0263c8000050bf2cb0c4f00be3be2b10220e, 0x1f6950f680056eae01320a00002a86c313c02fa9043486b0d85f92586f0e6909f44262b1071ed3ca7a02d9f24705953aa9a3c81e9041ee5732b813cac4192a47dca74a899d264a6163295234a219880c0050d0150ec82a54, 0x86f0e4b28293147a134a0a0f441a1da4b54a2b4661f247a3ed3390b2029d101800a1a02a189e0a410d21a8be86c2fc929f415879507213a428e21bc392ca7b4f40a70b67c90198a41441a1d9ee51eae86606f48c8f5100b1, 0xa425954d28e3da7bcf2c378730ec829ee4a899d2621b46c4046628847682d3f26906c0d0361f84fa09c2f24143c01c038008621e8cd9e85040d905800a1a02a189e0a410d21a8be86c2fc929f41587b4f79e541c84e90a38, 0x17c0028680a8627829043486a2fcb28be86c494fa238a4284c5620e3ca7b4f7a0353479003ab941409c3620919e3ec372544ce8490f0ad15e8d91d90100e0000550d8627829043486a2fa1b0bf24a8e0fa213158839019e4, 0x8cf1b63620900002a1886c3be7b412a0440600286c313c14807e4344390d492c363da0028680a862780559f44708f4128fb4087900050d0150c4f05208690d54328886c4907daaa4aa494fa2384260940c9e5416a793f034, 0x21009460a5c4ee888f2a9d0d80710e278000780fec650381a90e2770008390d05b3ca88932a4015e9292e0008887f52583648000286c1e0b307e10222001434920594171b8f052086b0d10600086c4910580086278102268, 0x3e67e53f22286291943a8553a16c9f8534608e11d20e3fc62860a4f5249c1351050fa9115a8ce5320000524615e1b81324451a338588d04baa480000a888780fd05904aa1d42a3827e9f80000a8b519143a851fa4fd1c23a, 0x42e93d4ec2f4449e00000a0347cc949de418a1d4293f4707e5232784167d412a0b0014340501a3e64a4fc9de4fc88a18d208690d505a8750aa649f8bf0308e0f2a0e314a742da754600dc1b2815801f50580001485d241de, 0x4d40d1250af4ca888831e553a0710e24d0f64980000a50ea149fa388b47e4f99de4f07e9071e13ea7f91105b53a8c014a7e4ea0dc1b2815801f53c000014a1d4293f47492127a924e09a88287d488ad46727e000028298ac, 0xa64fc7ea383fa78812a220b6a5117a2e0dc1b55d1e20000292301a3bc7ccfc92941916943a8527e8e9058c14f03f4930531587f4f128b44416c19a2f50217c682824160000528750a4fd1d2388b48392e126516a5413270, 0x3ca8c02da9c00119434a99000029230290508e1228fe4ce2bc7fa124e29b834a710000288c0fd15a99d1b0af21641c14a12570aed37069524000fc20215a9f80045a0a681cf128550c1790c1001fe809339184b8000050ac, 0x3e67e52e1f58b48390246448c1790c1004fca4938a9c54488a32a9948a1a90922915e07133a974969008402619cac0fa8000148622d20e408780f2a6e4608491485b15e0713926c4cea5c1b83620c0995a2a20008d922299, 0x8b47e4f99de48c9710220e3eaa1c9f8fd4709c4f2a9d0b68680d81c24c4203621c24c0000545a408a1c9fa3a4703f50746448c8894c9fd4ca0a457a444e24213ba4b4800dd302710011690712657430c132974e2000051de, 0xbc4010c27700002a2d1f948c778f99264b814d022874f07853b8000144fd1c053052838f081b0b6a5d472300dc0981b836566a043e9e100002a2d1f553a7a10228514e2b02f21249c40057a664b8000f2a171587d40000a, 0x84116a3246548c7e931a6415e888299df0d491521027444000052648b47e9039fd162404eea8627e16cfa2171588880000a416918ef1f33f28322d1264ee888fd2640a67e0fe8b124c000051263f27ccef2464b814cff277, 0x4242bd3c000a1a02a2d05340888a0f41f8409191c24527e3f813c61484070938af52ea51329074f00000550d83d07e1045a8c91949320b48c77c35245a3409d2128c1a0b015fd0f3369ed2c2594f84052c800a1a02a0f41f, 0x8b519232a0b48c9e13886a48b46813a42518341602580f29600000a8b414d0746442ca6522a370529c42f2184524000e26752e420132ba4e20028680a0a688a0f41f84116a3246548c9e01486a42ca651ba444e22c42f265, 0x178802184e200142c2c2008612c000a1a02a2d46424c82e0f46583f0811125840e7f48c0fd408a154346320316cfe2674b2859102998588dd0c1004440000506a0f291530027068a312c800a1a0292c92644507a0fc20, 0x3c400082a714e08800000a3be85a2d24648a8dcf125c4cc14c14a71408839439e149e9293a8363c2000051df8b478110106210ae15ba6f04c838f105340e7880000a3bf16933a1c44096138a871fa788f285b53a8680e220, 0x20a796172b75720cc121f440e4fd100000681f0f39e20000291145a24c82d232163be7868d0275187891ea20478a0d038371a4b00f08008b44fd022864fe14c199e858017c1a1e74400000528c8b4781102664be78868242, 0xdaae81286c3ca93c001e745e098362ba4e20013705c27e8bd4386d0ba9ad3800050b0b02f10043e9600000a4dd169602bf56666c3dab53ca8be1718a0661b54a1f417e49d278000149ba2d1e0a3409d461e2580afd2f87b, 0x293745a48c09d22a718581b55d06c314795220253e89c09f8d24d88800000a4451689320b48c7853722048a8dd279e251892538a580daae83618a3ca910128d23e89b09f9e10000293745a49e0d5462494b09c0fa271, 0x3360cd0229d4e20a51c24227e2bd43a834301792780001477d5ca97038a610e1064e2000051e21a0848f10003cb45d602bf06693c0000a8b49b91028c06a789602bf0f666cf2a2f85c0ccfa13f40ea1d3605d40c9ac14220, 0x4168590623d46e09cf686956eae54898a24aa610600001449905a468b4888f0a2042c77d2782746e9e057a4906a7893f9e1000b015fab30660990727f0000290905e50ea151d13f4f0000051df8b47814603549e789602bf, 0x14340512648c49290a373e605509a0f3ec7c0f00fc4a42bd33905214ade881e10014340520b24c7850622024805690a370b4494139e0a402fd4c4345290d43618a86f2315cc39878498002a75522fcb2a20000028f0926, 0x8b484cefa6e3c07d8fa20d41e8145fa46518a614a0d00d8628f9a2f85c85d5c87d0ba4fc841054169b110d163e60010b1f43ec1813607f06482c579ff20c3f94824824e82c0025b4c03f905800580afccd87b5070b89f9f3, 0x3fe925270d02303f928c2e85879c0da9f5481ecf9800015169099df4dc780fb1f441a2fd232373e61b9059052149a2339ff49d1b07f46d3e60005fa0b418999270af4160008c0fe4430b853a0c000949338af41600005237, 0x8608314f8d006c975060000f60c95225d1a08300000a3e877c2e0fe42e82c0000aa1b0c62245a885484f98000142fc931e18b484cef9f43e717c2e13f42f1847f1e100002a2d2133ec7d0efa0f40a2fd2326e3e617905900, 0xa3a29cf9800014499230bf3c31b9102a8426304fb1e1000028932463c27cd099f6418304ffa5315e7840000a3c22fc931f93be7d0fb0154168307e1f03c08300000a24c83507a461822fd0292950d17d3742e85879d0c8af, 0x4a80c0050d862780559f34730b87d9f30014340511851c01e189e01fa2f880a67156790f9a2f85c7682f8fb3c3474f20003b47811722f8650ce1a4358590d8929da001434051e486278055a0348a41549a091f6494f69e1, 0x4f6af47f87a4609781a87d3c68300000a50f0c5039183c014cefd154dc8be8b05d4180000550d3c88d85691851c01e188be3de7ce34a464067ad03836064afd3c8cc3e600286c313c14821a43586c494f59eb000028fa238, 0x8690d61b437872a3803a4f3d029c3d1eda42aa94d2a00327b94f1ea0687a80000aa1b0c4f05208690d61b437872a381b51c06e495605215347a8f724f00002a8691886278103a8706c831069e5a2a0dd60260162918558cc, 0xfe1fc0050d0154852a0ab1f68f4f5000a1a029474313c14821a4352307911b1f34190d8f52033d6494f69e14ec9368e87f3c800005118862781069e5a2a7a92785c3da7a80000a476a24588fb4ce93c0000aa1b0c4f0520, 0x20a9454d126426814ff9004a4002868ab20a8dd288008629c904a230b680cf2a4f0009c90493f4460000543144088d5401914e84cefa0c0014350d4313c14821a43586c7a87e07f3e600286c313c14821a43586c494f6a4d, 0x52a93c0000a14e77c29a072564a82fa2b4560028680a00f0c5471e44347cd0624f4a4951298bd24c84cefa0b14f0b8f2000a1a0292a26717a918932133ec7fc57a53001434054313c02ad2910520c91529000a1b0c4f00ab, 0xf0c4f01084703f07f20450ca161722b3d08c110853036179552a817a498f08d22568840000a3be9b902a0d41e7d92323c49e2bc589ff4170b0f38d251aa7c140324d8348000d01a4974690004948646905d4d881812028, 0x44299d1581b41e7a10101941894d0392a50c4fc2da033ca8840050d0150c533a2b49f48501a4c3ca0d54f28c0f409d362be2543311da4418694c001253d6954f0a4f001434052aa5502f5231264267d8ff8af4560000550d, 0x4aa93e90a03498794538be46c9b06187a48c8506607e57a2f80000aa1b0c4f222100e46133a2b036954f420c49f485262033c14821a43586f0e5078194a63f4951ef17c9f86643b55c2f8002071fa4a94325500079003c31, 0xa1a02803c313c07905f0ab3f0aa91092621084d1c2454163f082a0917c000052aa456498f0a4a42683c1b1f44d84ad10800a1a02a189e01569180d8c341e910fc10504eae4fc000015434f20078628848c26745606cf420c, 0x862790fc01b41e7a00ca0c5280995d0273c6808371184aa9b91721243c99d2787a15e9b11d92a3c80028680a554aa05e9263c284d07a0d3e80c895a6c3f00028680a862780559f8554498f0a1341e834fa0322569b0f2000, 0x3c8002868078622f9459e451c7e105a21456a5c0caaa5502f4930be0001b8132ba45600107a0d0648840050d86282cf42254580c85ea0d24c82c0050d8628303d1e544e0c85ea0f24c82c0023045c1e8fc00001401c5f28b, 0x3ec7fcfa028574ae082a6715e9191a9eb1fe814f2000015434f24313c082917019440a515082657441413a673c68ad372124302bd230bd1a293122000a1aaa9540bd24c8b80050d5170c4fc20b4428ad4a019554aa05e926, 0x15f0e690a468769306620c00002a1898a4707cd079e845c1ad1786f48630cf913f0c10b8f69f300006c1222e41a7cc0000a17d0c4f218a20e8e125a1a3e61ae171e527e091039e40000285f007862780f224b23091109a0f, 0x92f28a4c4a324b4851c5220d4418558cf4a899c34a9a31442d5d1e400001c5f1e43e68300d82852a2f80000aa1a01c5f1e43e70c4f05208690d5079e84148b9060195280995d10504e78d0122b2309553721243099e1ba4f, 0x8462fc601f03e61691c0230d51fa12c7d8867cc0050d83d07e100bf1807cc7e1258dd10e3ec7e19e1643c0694da7cc0050d17e3020f41f8407c0b2a3851408d0b21315686cf18bd034aa4f9800a1b07a0fc2017e300b2c96, 0x2ca769128a73b400286c1e83e2fc604203c87cc3c8311843f0928cf8861643c47d4db1f8348c20014345f8c083d07e101f03c87cc18a132cb488558cc4982f554c4318406a3ea3a3c71f8948694da3080050d83d07e10421, 0x3e6000052378c87d0efa4624e595431e4184a662e1f30307f1252401800005f92747230056a3c42a0600c0000c0408efa1c030060000ff860994f9800014a192326e85d0b053a194350c0f2000a1a882238c188caa0938c2]
private def c_0_1 : List Nat := [0x550a545e86d180a5069000014498fa1e148c77cfb1da24a815068c12528dc601f31a44fc959e41800000550d3e877cfb1da24b19106a0f83d1960f86a8407ec57a643f89286803657d43d5910a4ce4612592b4d809014295, 0x40b19106a0f27e18095a864508682e9022027fd3390a518a5c680244c09bd349050f678118a992040028680a86201c5f1e73be9b8694894207dcfa1e0a410d21aa941827d9212340344189429640c4161b24f25200286aaa, 0x52809cf1a024001b88c2554dc8490c26249e2bd1da461ec344f200040e8189512900002a86c3117c79c039e03be7d0fba104dd224691290daae8828270dc7d90d8c14402f4f090224aa1d0305d1a4000051f43be7d8ed125, 0x4dc848fc0c148c7c45e92a250931400d1418000051e48627815c2ba20a01c6921345c2f90728b06614c139e3404800371184aa9b90926249e3051da461ec345010000150c4f02b8574414038d24268b85f20e5160cc29a20, 0x1a40014a241182830001f80f52264643c404000051e48627815c2ba20a2f9070d20a67a003a1345ca2cf3a02418864618c13e49091a2412544183820619e93c2f2893c80000550d48c7c45e85d4369313507d4320000550d, 0x3d67c9230c32520000543117c8386920300e7993722e3be7b4299292120000550d8622f8f3a0e00e7829043486aa2c692130a68b8f412986d0dcf24390de8093612a3e230d0606d4dc848f68c1a42a250c2961f642413a00, 0x50e4a40000a862818f3a0e4dc8c0ef85f0a681c84800a1b0c45f1e741c01c692032124a5552a845c2f4f092540c8142e8d200002a18a0e406780948240a67dc61a362544ac9fa064eca20948000150c4f01e82527b47e060, 0x14784120538c547494800015436189e0a410d21a8be2130da1bc391a479d070073e9485019ea0a6a59459183d08094706f5710f0f748c3e417c2da7400e000054313ce839031090ba4a5439f40be14cf41090010b02e93f, 0x17c9411e8fb1a4002868ab17a9405f000a1b0c4f05208690d61b0073da3f0928bf49a85d2407b0fe0028680a8627829043486a2f9071e71a44261b0073da3f092a6e49e7ad3b2519124a4f42010c01fd1c9f24962b403800, 0x1eca051d85e15e848f2000a1a02803c310fe7d0fa8fc4267829043486b0da90a3886f0e4360a73d014c0e02941c7a94729a4140d81b9ee5049811b1012520005fa4d4389203d8fc001434054313c14821a43586c1fe90807, 0xa1a1fcfa0d21590c5099e0a410d21ac36a4201c559fe4980d4662be57866cf58000154361887f3e884c039e03c88f5422891567f9330351ec7900050d0150c4f012919e1fcfa213a410d21ac36a4201c7d9fe4cc9301aa5e, 0x47a1fc0050d0141fcfa0d215801e189f54267829043486b0da90a381f84a4679653d4790f5a4647a3ecff2664980d4589ed51c6281490b3d07c82d9014e833c0000a00f0c4fa8373367a0f925a0b62bd3ea120bc7b40000a, 0x574414678005209348324788d154f045683a1aa2bc483bf162250538b3134fec4e231142288cf0000283dc2e42f4783d800a1a02803c313c14821a43586c1fcfa238a4284c690ac19e2fcb29063d44314d2b904e7f8558fb, 0x4a0aa88281946e97069000014a1a18a0449085c679df4260cc29a073d017c3d214464af8f12c00fa0d5090d124c9dd550c119e0000526850d0c50224842e7813707b14f0b0679e83ce14c191f44f84ad0d28e20209014266, 0x5284c849e04908b80d81951c8814ba0b3f02f8371265343ec000078627d43f8ac0a67a14e8a71a43480000aa1a33e18a048da7823646750c9210b9df0a681cf405f0f4851191e71a433055a614cc4046900086284cf0126, 0xf0c4fa87f1a48114e8291f62fcb2a1324ca6884a7506c09813a8d4ee064858000147d003c313ea1fc6920453a8e0148fb4ea0dc84836580a085f965426780832524c07f87b0351f8000052383e801e189f50fe3490229d, 0x881121282160000507f1f688c84807862834f2a0404c4fd4ed1551a9ad43a6c0360641ba52580998ff0ff06a9247e0000154343f90900f0c4fa2383ea3490229d0523ed3a83706cb007e268572330858fb0000291c1f4, 0x4f949147028202ae9331050f6000050bf85c7d4939f4216000051df42e42e8a8cf19e0000543142e29cf426e3c014e8aa8650b0b236c6c8ce42c5f246218498601f649c2bd2c26646e4148580001485d2810548aa583610c, 0x4d34901206c06ca5d22a5b0dc2c50a86c001434050fb0fe01e18a231f8348ef8cf4e02fcb290ba221ed4325214eb0066266434918808b146c3340007b4f21ec0007b4dc9a24b1e017e594858a73d086866a0450d0b0191e7, 0xf629d600cc3d01b014024458ae8370fc00002a86926862918f0a133be7d0fb1da24a814601e641a83cf00cf2ca42c93a86a230b2369e70f71b23386c065491472a14660a0042ba568414832663fe3fc3600001429d0d246, 0x21201e189e041a7950203453b4568c83603849d50a2e0323f00050d0143ec3f90900f0c4f00cd1f8834f2a0404ca768aa8d0534640cabb24e880138be4ee3340000aa1a3347d87f21201e188d23be33d3727017e59485d11, 0xfe426188cd2184a4f2a0427ea753603619a0000510c19a1fc84807862348ef8cf17e59485a8e14e0d8f412900002a868cd0fe42403c311f8348ef8cf4dc2fcb290b14e7a112828048ae83722c0d82f486000a1a0287d87f, 0x19a3ec3f90900f0c4f010c1f8348ef8cf17e42c938a7a221ed049e805009119a6915c41921ab2484020040000141fc84807862430691df19e2fcb290b51c29c1b1e82180006687f2130c5069e54080d14eab106c430000fb, 0x3849c94037440a314a0be0d61b0ed23054a1f435800014858ed0000154368c92900002a8a9060000207d87f21201e189e01a43f0678bf21649c5390c4127a014024568ac0830ae15c00005511218000051df1f80000550d, 0x4cc869601010d88d83e8b100e000052460fa002868cc0d8000358cd1f61fc84c313c0834f2a0427ea742e1064d89c41b81947c8b893837000020668fb0fe42403c313c02b9069e54084fd4e85c20ca1c14828252a3535ab4, 0x84030a391f05511cd098198e883a3ac798ed1e23b87b0011123744506e1ac0050d8900dc0000800e0dc04000a1b07c1b80000e02004000a1b0780400086201c3f8fb0101ad118371a43f0678bf2ca42c93a5214e4303da86, 0x19e1ac000088470846780001001c3d83788c30a1007f4268b85ed254a286c34a9646e2f8928cd51262a8f8be0000291c0cd0014340552617c0005712617a002868bd15c000051f00fe0000550d83d07d1046f8f51c238c7b, 0x89477c000fb00e1ec9480000f2208600000f204858001f721c848001f7200808001a51107d80001001c35c208921fc67c6e06208c0b2901a400003c968961ee248be19e0022344a06e2f8000070d61ec5f03790109623481, 0x50b16c942268588c54c8780bc9b42f00001001e2d4648ca1ee1042284909a13c288530acf29060a67f50393f1fa7993210600002a179e60000221042d50ca162e1e5000028fa1e40014364d9e2001436271e00003487d86b, 0x4087994d0293fa81c7e82900001d071e541a8b80d87b8ca798f38be3fa7ea4fc4b4aa7980050d93c79c0000800f19633420a4b1a128a1b4981e0f300017e594f280001001c834208b5191098ac0a685d171fd40e3f631a86, 0x3da000358071f633e2da048c67ac0006b25201c7d82994528e4bc993c527467c640d43f02f2043cc7a14d2963147a8001273d07a00000a4ac7a0000073be4a4358d21f633e269e08a09ce514a392f264f149d8c87906685e, 0x3d64fd3e20794528e4bc993c5274f3ca03db09e3229a46c798194a1064000190ce3b70a01900000e0224c4993da78a1349d3ce7ba4f9f006f11a104218467b4000083dd12467c228487c00000888916a10c233dc00286c9a, 0x3c4171138ae24c84506c538a40c8000070f63f0ed05e0382b90720845889c3d1e2001436561db00001c2d1253b48b4570ce001436530320001ac7d8cf0527a95d9eb27e7a103a960640901420e052000948070d63ec67829, 0x3cc0003c06956c7880050da1e76c0000a1983300050d48aad8660cc0011690242c20c8c42e00000f16a324658b60c9024630640000400727e7a24b4a20f7290190ce8412a103a7c88d2a81b9db8952b6269e08a09cc7f461, 0x6481d43a0450c1703c8cc0a71707f86f5681f952a4b0d84600c1de2007ed2f03503000143a8e46c3fd0c2972143fc0000800f16a324651f81a8ed9e28404a0f32aa2ca8b03f2c04941b07f87d4ca2c47f80000e1ec570c0, 0xe01b01aa578969e8581000643fd4485d030000052121fe0015287e580afccd87000001d138c28881ed160180fe339098ac19a7a435070198a6813818000add5c98a19800003a271851105fa3145886e324650d4334301e8, 0x3ca89d550a718605cee87000001c0da0e0a605c3fa2720c05c0021b45806053a323b41c05586c8891192383789512c832043f546c3f07a57a0600050d1562ac0000745886d18a271851122307b06f1280c0fc3b484c561e9, 0xf605c672073d40007d86b25201c5ea2e182065071e70bc0cc678ce5401e0f48000147dcf3800014908f10002523ec0382915c2f4612374264907e4640d519414800014914610001f601d478290f01b00c07d3b41c014800, 0x3e8a582f1083f44200006b1f64a40387f4262f4678690f0a3cfa0001f601c5f8cd3c4a61481e94261fcf34643dca6d4c9f000001e2d1ea3da4fe2f9ee00086cf58182567a8f680000f1122d47fa4a944f580000e060f2aaa, 0x7e0039298ac7e0000d21f7154fc0008887f4832553f47dc0000719aa283c8691981b88521e4ca460fa8000d63ec948070fe84c5e8cf4369303c1f40004a4571e13e0000948071f63485f9f01981a87e21c4262f516869, 0x24a4a8ffa894d61641a21b4001c100a9e0fc8095a80901200286809012000039da404165010000148f5010005189248520100001d18a3245429d160c33ba06d0705320c1fd000000148ecff8003f001cff1f80014362b9fe, 0x41e86c6610a04e7b03d0a743c8c8048251fa024001f24d830c5686f3148fc1280000e4a4fc0fb1a4060f2aaa02e89cfb8ce19a3303fc890da628128093de024000078b2838f2a0d45c06c0c87b3fa7ea2c11815b150f91dd, 0x1f601d4c9f88c81690300000e3ec1486b5321a63207e19e7e0001df2523ec038d2901206261e089e9cc3fa133e8334fa8cc01209c361de0fc000ef9290d63ec690183caa8147aaa02e7f5139f719f130f044f4e6460670cd, 0x40c404001293e08180050d015484f80000521f8f48002521b8928a70000a47d86b00e2fc841f014e3f116a135327e0374644523fc679e90f0a98370001a43ec149f05564205fa064360611390a02e29cfd9ec04e29c00029, 0x3ca071551fd4aa7e80006e410060fc20c0001b90520b0003ec14807410334354870fd221050000dc82104800252494862080000a4038fb3dd1914c90c0004a45710b0004048490900001c1486921200080909216430539e9, 0x8987e10186c3c089d45c4f0669cd601184523d8028f60003fd0f0b0452000949e044a0007d8d23fa890001df89888c0006b19e870000fb4268640006e038858001293f48480000800f0822d1e419a178351fa3b42b80c22d, 0x1622bc298004262b0588000147d8560001f61acef9291a43d8fe20e410790fc2030a62b02f2273fa33e260b13c0774f944f0b69ce292338a614c000fb0d677c948d200e7f10707d3b879cf88ae0a62b02f2084147f4679f4, 0x40266c942810b2000039eb3ca8b8950fd3fea24618593ba801138704041b147aa04021e8608195623fd0706d4069d02c8001ec0d0fb0001a49ccf8800052804f38001ec064ee0000dc14c7b0002523487d9fc1ec14c5e9fb, 0x3364a1362943148a80006e0521c0940001f677c359291a47dc67c4c3c113d398ce19a7f5078270da7b03d0252543f535a740f86282c87000001c5e9eb17d130f044f4e61fcf2a2e24a070fe8593e49b06187d3fe1b147aa0, 0x3ea061191e5038175551fd3fe30cf91dd4823f43798a4e81bc000fb4008c00012917a8bc000fb1628ac001012121f485a094168310d9e419a848ffa323ca8590ca1c4468b913a240d8894ee12a54113cf39f13ec46160229, 0x1a046151ac057f150ed99b54a0712aa340002b85821b466001151012128ad17a094168310da303c8848ed0ff3ca8590e0be0d88b9139285407d40006e1a44a4378be0011105f44c3c113d398ff1f88d0f11254041b12628f, 0x3d000004007841168fda131582bcfe20d20c1e6324650d4a40f41273e60d86801b54249c0050d8b484e3241e8cb43e0f86a840a40fd92715e85d300fe24e000fda491a00d56003500002003c208b4880572330d892532a63, 0x440a31009e343609c5701541e1f4ed2133c81fc1905c24e78c000070d48dc0010920229d0485c2168bd0ba354328d4000fb1808d4000293d085c0000800e1a5100ce841168192343bc7683c83515e990fe13f1fc81d2c927, 0x60027ab866cd3f001d009fb3fd1f8009ead99c34c847f3f401cc3989318018009eae1a7dcf66cd4067d4b09ef3e67c23f0013766f4b09bf2c65acb347c0006926547a00069263476000949da4668e4000293c68e000007, 0xa7a8000183fc334959ea92c0c41880000e060f2aaa44e86c351802de3f0ed01c0462ac3dc553ee564a44568b27fa2c19631acecff0000067411f8009ea00c018006cce1a7e4c897000e8023f9fd2de61cb698931a594b4, 0xe4a4ef8fb201202409f489878227a730fc49484454214461329000003ecef92900e3491f069436060f2aaa44e05cfe9f70ff130671e019b13e4506a4e60c4ed2322301b114a84580a803e1ea0e09a88010000001d2f2c0, 0x42683cfd8af0d23f0f31fc064a303c8155689281401b52e1e0000ae24c1f4ef0d002a2b1098150004a47d80721033492c648ca788f686951e3083c0d1578af95919b0f0000948070d63ec804a219f28c348323f4400000d2, 0x1436891e200002003c5a0f7081600ac15c86c852654c67ec8c0274bc0d1072100bc498000088411683e9de04e84d07a0d3f62b08310a15e99d0e9fc2300d9308ac0003487d807252420669e224b1923287815c2f43e8c2, 0x68290c0000339e73c00007252238a72fe34a002614d49ab374d299d756e90df99d0008f91fa107186b9210003fd3a1ba23f37edb1080009d13ce74cea9e8e78ff00001001e2d4648cb080fea4b050789602b40d81a8ed1e2, 0x532790190b13f62bcfe2641f91943507821499c8c20d20c8c4f442c44c595201e246c8fcebb75360e30ceb9b7341e55a16924c8154312f1ae564e797f6223b9219fe37e6f9fea440004a5bac0d36073cbf99582a574cb983, 0x4c91954c86a3d00c91887850d0b03c90a25e89933965230445202f75687887d16946c91206a461dcc0988981488001bfc0d342915d51b648c000019b636c0020e3d33aa914000d200e3ec948ae3c22f50987d3cc4083fc64, 0x48e6b4ae997306f1cbf995682920004157e46d9238000529092219f48800122100488000948fb00e3491f23f3aedd4d838c33ae6dcd4b036a2b85e9e10fa84d069fb162520ac8fc3c81fcf310615e35c438988c8814811fc, 0x6e8e367824c9dc935274b07d730e684c498e93e65a5099b33a67a5100000e6625000000e64a4f0007fa744e99d73b1270000073b5268000073bd260001f601c9482917a84c3fc64532790191db1f91943507824c8fa581ae, 0x1f91943507821499c8c20d20c7a02e2262ca900f123643484518a3e13056507a3f9606b0d3a483fc9452739037e7612684e1e13b9264f19e494929c0d09a3b8eaaca8262852600039e6f9fea53000da9c51c84a4000ff4e8, 0x44c595201e246c76d5a28640a8fceba44498e69cd9691ae4bd26a483fc6fd29a44000f1dbfc0d3423b98113a302c45268001a401c7d82925275d223a6484674800ae3c22f50987d3cc4083fc64532790191fb1622bcfe264, 0x4a67f8d72472ba65cc1b4149c000df9c16da9340016535850d9624c000348038fb0524a65810015c784a423e2b22f5098fc10e260d2a4233a1f4f31020ff1914c9e40647ec588af3f89923286a0f04293391841a418f405c, 0x4a2960003dc48efc12b1cb36cf812b80082aff4e5a560006a0d4bf74a800014a3e078214d1acc79807cb734b03e000bf81f03e0000f82081a07c000fb00e4a4148bd4261fe322993c80c8ed8fc8ca1a83c12647d2c0bf995, 0x2908f8ac8bd4263f04389834a908ce9e61621f4f207f8c9194f41fb15e9903507821499c8c20d20ca642e2262ca92d10a690647f1201e23b6ad10d20f47e4557b90d498e69cda4d49c07d2c01f0012c1bc3844a895cd71d8, 0x8ca1a83c10a4ce461069063cc7a02e2262ca900f11db568a1902a3f4907f8dfa5378e434d614321ee71c232c2d4685a23022065a80040d734e6dbf9691ae4bcd0b0227460476b1121a000690071f60a494a44960400571e1, 0x442ad0f1269484674d2a4403e5a8da99f6ea6c12390d2fe6552734b37e5acff15d32ed040f800798434868001a401c7d9290529125810015c784a423e2b22f5098fc10e260d2a4233a1fe322993c80c8fd8b10fa2bcfe264, 0x2d6001cd39b3405a8003d77aa6d4868009873108000000e3487d8292532c11f23f2002b85e9e10fa84d069fb162520ac8af1f87903f9e620c7f13208713119102c655321a8f40320f0a182e1db24c429132672ca46125a40, 0x17a7ec588ae0fa2bd322130ff1923286a0f0429339152224614c9e63c87a02e1b53c22251316565c224001291a43ec0382915c2f43ea133f62c45787f4c91923286a0f04293391122abdcf080021b308b536d7ac738dabbe, 0x3f086c0c1da4647940e2aa44e7f4fb8cf8981b03f1e0540600c244f4e6461148700de8e4f5196330d04f08002523ec03829130828570bd0fa84d068b13c81fcf34648caa64f405c11241913149112000038292523ec6920a, 0x6a280cc520e0b20d160196330d042c8006d8e30e4a1a00007cdf96b47f308f0bbb39c705df37074c6b0d338c7c86d0f08001f61acef8292523480f9bf2d67f91f9b533eea5df38c360578e6b7834cf84448fc4262f5040cd, 0x1bc7903f9e63f9191029060811954cb0b0d47a0191650f0a18eda0326c4c5108365d09a55a01e2e2c500f00051ca84140d056880c0006b0523ec948d22bc3f1098bd410334fc21b030768f281c55489cfb8cf0d81f8c0184, 0x4e6461148700de8e4f5196330d0521000984db5dd8593c2001dd36c33e164001291a40a4038fb47e07c86cc237e7f8b59e13ae715df4006e06d4d63d6776e310d1a22bcdbc2c89813c828570bd0fa84d07a0d3f62c4578e8, 0x21ecb5258006d9309ba859358f59ce37034011c73b6f389036021cf399071c50f50a491124000014b89220001f61acef829252348af0fc4262f5040cd3f086c0c1da4647940e2aa44e7f4fb8cf8981b03f1e0540600c244f, 0x30e61c0001f47e078f09fe48492d258002523ec038291a47f8af36c21b309050ae17a1f509a0f41a7ec588af3c81fcf31fc4c9190831028caa650886a3d00c83c05c21489933965230900f12364906c0ec1167ac5a8d6143, 0x4308cced06a19a338190795202bcef0228407f0c398320c1791301a2ca80c1b2b45800a0cb99952ed948515e4369392700030e664b134249c000019622c400001999332000f20fc8b483d038602568b0f622803406800003, 0x4060d9602b432e6641434252e5748521b010000019630b400003a204308cced1de0451fe404810fe169098cd04eadd5c98a04400004007440861199de3b42bc3502219a33a100323f89912720d4089647f02200002003a20, 0x7e86a01a8007ad335cd39b3400a0000070ff168f213f03481216106462068000073c83f03d8602568b1140ae1800680000800e33434a2019c0ca1045a30e60d1a1da3bc1e54803515e7f0f42040b84182f02244c0682d165, 0x39e1ec001297ac4448c3c447e565219153aecb8300004a26c02f2106f4178001fe98440262cc749f32d281b575e944d810d33e0d5cd96a75c6a8720437201387805e0bc000052e10bc0025810d0506d4cfbaf734e6cdebf3, 0x3487d80725275dbd95947ee68da87f8c91943481a3c80c88c2403c48d87e09c0d41e03c92620c8c4f710d0bc5a8300ee09a300d0a4539eea8db3af75c24072043590180001290f6dfcae9973065fccab41180001bcb8b, 0xb842a0e2264ce5948c2403c48d9240607ac5a8d63704a411c738521ea910238001a401c948fb0528285ea133cc1fe322991622b83e9e48ca7a02e20d20c898b2a283f62bc3507821499d08a643f883c0fcc233e52430060, 0x27a3f80050d1e63cc000031e63cc0000a8bc3bc002895084a8cda831ce002868ef180000948fb00e0a46901f47e784ff36c21b309050ae17a1f509a0f41a7ec588af3c81fcf31fc4c9190831028caa650886a3d00c83c008, 0xde2c00e1fd4c6461149ea3363bd070195286293612a3fea3ce79b630ef94119830be00003a200d43f1191da0462b8602331e686d16a4915634068a654c6a8d602bf336a940e0c34aa774f90ce0bea249d8fe63608c00003, 0x1de66d070195286293612a3fe4447a1b922afdc958e226411c0000a63e4c80050d1c4388000032644ac0000a644454004117f4958888001a41ac038fb2524203c0cc0d43f1098bd3da060f2a2e3b47e86786c5408c913a1b, 0x2d41a8d60087381ecd0932000ff60a9c60be000359df0524a4690071f60791f81f3fce7925a474ae11c7e21317a820669f8436060ed2323ca070602aa44e7f4fb8cf8981b0f02a089e39d3993b2308a43806f0be8e60e1ea, 0x3ba7c83f1e006826c9544f5129ad398262301bd148f31fc08c3dbf283458df80a01e2c348a92222a000dd1a97344f4b1800738e58d613d0000a4c398304608c000fb00e0a40f90d98484c588fc0fe828304643ccf59e3c65, 0x798f28e2122000fc1c619d7ccee1d11aa376dc209bb737e729ee1150004a51f81e08e94e06b6c03f3082f93217a455041f80be0007d86b3be0a46912917a8210521b030800f20cd3b47940e2aa44e7f4fb81918633e26201, 0x3ca07050aaa3ba30c2f8001f64a4038fc4262f67437439e7f8798e6124060f28a345c5818689112e58c4880000625c4b8003ca56d550a300001c730f312428cb18920000297a16300000c518a3001434730e600072cd93c0, 0x12c086cd4200e7928cc736093c144cb4a0244000fb2528fc0f0474a7035b601f21b3088005f98b31d27ccb4a00a0da99f0c0ebdcd39b2d4dfc7e25475c68509bdc7e06a88aa4517a489c81c441106a011f83b48c80c091, 0x3ee064950cf898804361e0068a8227ac04e666c12a6c5286282380004c09d359ec254094128000148502f8002528fc0f0474a7035b601f21b3088005f1229090506017af59e39322d5070d61d5738e60d084700131448891, 0x4a7054ff1832ba65da0915000436610927345a9bfbd63426d5e6092000db0d60927082480036c0b26b1e3b9c342248000533ae11c23800052348949df0d63ec2387d15c821051e419a7e0ff85f42686c0c1e5038aa9139fd, 0x3604c8000d20d60a51fa533fc73e0e1152230552ba084146e4f20cd3f0fdced0181c43ac601e5038aa9139f719e1f8c01832e8ca891000a1a3ac758001f601c1492917a84c3fc64532790191db1f91943507824c73cbf995, 0x39849a0c99532e60da09220004a47d80705211d1f81e6d807c86cc212494cff39e2449089915e414164d60bd7ace71bc370426680ec1e40fedbe321cc8caa660c86a2fe60c190783b6498ca9976822480010d9845a9babd6, 0x3940011f81e6d807c86cc2200245210897ac5a8d639c6f0e10da1a179858c001291f601c1489208e8fc0f36c03e436612533fce78912422bc828448bd7ac84cb51e40fe6b23239c6f0dc232a993407603517f064dbc3c1db, 0x3507f9b6bf73826e8d4b7f82a4e47593b3063018d107000434b794831acecfe0007cc658ac9803d8680fe3d62de520c6b3b3d8000cd98e3f87f0001b520e5c1b01fc000681ecbb43426a03dbf03647b00019b35862cb435a, 0x10958e50001f61acef8d22520a4298fc4262f5040cd3f07690d8183ca071552273fa7dc0c8c319f131009f20d81f8f0034254a8073c4f5809ad3990704ca50130007cc658ac980718674839ca734e6cf61fc748f41d91bf, 0x20e0954a04700011c491222c68fc0f90d984400130893940a0ff4c598e94265a4f112000948fb00e0a42389224458d1f81e6d807c86cc24142245ebd64262c4b507f3cc6b23239c6f0e12329a10d4f31d51b3353069ee3f0, 0x78475dbf3c5344e6cd639d7266ccd8be4724fc0d31a1352ec42f8001f61acef8d22520a429a3f08e248911631121f457208414790669f80be84d0d8183ca071552273fa7dc0c8cf8988043607e3c00d1500e789eb013999b, 0x714e2372394002714e02c658c000039c258c000039c84880023e9badf9e299e20e0026ece56f62480001f21b308ebb7e78b030da9a37ac17cb51a2368df5cebe434ce7ce0b72384f71b89a9342ec44480047d375f33d6, 0x1f63487e21317a820fc1da46486c0c1cb0383fd149fd47246131a00000269f33b838a71201372396681de9c67e4e54db1a17a672c000183caaa9b8b9238672df941a36c2820a30d2c072c001a06e270e029b0834e48d89ec, 0x20e7108699f38a72a013749bce94491229c658ce31ec76e74db61d636a14dce37171070e02be53606da0d414400828570bd0fa84d07a0d1623c43f84d0781410246420c3654ca3142a2705088459a2840000a5b681000129, 0x36a67c839229c658c50bb83acdb1c61c708e0000fcc208f379d288912448a719636f6f088399f36b02e0537421a714e21ca6d8f7a011d638c284d43dc386f95bc9b6342f4c508002523ec0382908e22605c0a03f309bdbc2, 0x4812ed218000072e9200000072e51a0009a92c1d63d634ee69cd9a045a0011f3a5458002613d674c5a8d3a1500075c0fb6c718078e29c7784ef8daa140008fc50ba5400000019b71420000fcc208edd26f3a5112dede1092, 0x4964366119f0c0e687e24639e4560aa0819a7e0ed0181d6300f281c55489cfb8cf0d81f9500e730060c9c93b634180004c220131886a444a60a0cfb9a48c91c0025049f3292200021ae7a594b44588b65b1b596eebd1a1bd, 0x3bac10a53d33aab75e604a37cb41b7bbe08c255670460014345e0bc00000c5e0bc001434750ea00000c750ea001309bf3c53468500001f08e80086cc23ae8510a9b533e181bd860000348358293ae07c23a0042890c0f247, 0x1702e0000fb1a486c0884a606b58df0f86debdc221135c8110000030ae15c000fb00eee40c0173ba3a82309714cb15e9811296c0cdf39e1c22357604600000c4688d001434708e100000c708e10003ec948ea178ee40c017, 0x5286293612a3fe30d46072056314c698e7ac6802304458c05025304294f4ceaadd7983ac158000d63487d807252ee45701802e795139f719c4a8ff8c33ba3346786c0121a91905712e299e994b088b145c0eb6061100050d, 0xee529e99d55baf30758140003487d86b00e060f2aaa02e89cfb8cf6aac103907700000c3b87200001c359291f6349199fb15c060f2a2e44e05cfb8ce19e1b1500cd0121a9192654c64610da293d466d47c540e03bd07019, 0x36af4ceabcc7525fc7593937c6edcf3b32e84cc7131718a0000386b2523ec692333f62b80c1e545c89c0b9f719c33c362a019a024352324ca98c8c21b4527a8cda8f8a81c077a0e032a50c526c2547fc618de07eb180a04a, 0xe4a44689714cbf85c2ec58a38808b00706684d639811a0000194c1f0000038fb1a41ac948ae03079513a333f68b80b9f719e1b0048ce54039d32a632311500a0c57b0520dab047a65900a0000d64a5dc8ae19e1b147bd6, 0x8c038000070d63487d9290562b80c2333f67951701744e7dc670cf0d8a80668090d48c932a6323086d149ea336a3e2a0701de8380ca943149b0951ff1867740a0a67a66d4a5bd80ee5a86f03f340112580311f02340a000, 0x14345984400001c308630c4f580a00000e1ac7d8d22520ad199fb15c060f2a2e44e05cfb8ce19e1b1500cd0121a9192654c64610da293d466d47c540e03bd070195286293612a3fe30c7387f0282f03b94801c3146f1a0, 0x51e1185e3320c6cf1aa9871b80011f4b01665fd99baa0c45d19d0bc00000cbe0b30001182206c15c8fa5811b1f01843106311acd88f097000a3d9db542fe2340000332818c0000331e1880028f678d54c38610014346e046, 0x8c25c5e0dc25648c308620c6cd84b8000064dc9180000648c6e00008c1105706c51e8fa580bc1b8479a433b29418d998bc000110230ae0d8a3c5e23e960371991130c6d219994a1b800001973294000019572260011f06c, 0x16cc4c65800a1a2d85b00047d2c19d12318e4dc0050d18e31c003256902e091800666cf06e0dc0008fa580bc0c418c6592b236c599d14a1960011f4b066ccc49194a62c32c0050d1782f0000031962f00006c15c8fa58044, 0x1f6348358072522b80c1e544e8ccfda2e02e7dc6786c54086d32a63230338668090d48a51928f8a81c0f50ef41c06546005336a50c526c2549ac73c1c7a80ac0708a028314a405412e32c0280047d2c0658dc2942cc9b91b, 0x3233cf187e068010048004400585700419c0c82e06c27eb015fa07336071528040008805721b15605a230378940242ea6b5047fc368040d89ee2580400001d51abf336a94b281c18689d4a2413ba010020000148e804800]
private def c_0_2 : List Nat := [0x64c209385c0120007d86b252348148531f884c5e83f0a2820fc1da464060029e50383fd552273ee294450cf5a01bc1380e0003ec6906b05214ce7915222821051d3372790fc3e2426769190183647940e00555489cfb8ff, 0xf31c21a101c000948071f60a40f86042807823a4329d308804c6400434da9a3050f59ce3784885a8d01b4366785b81a7834e25bb9c87dc025c21a17626a4db1113a60384c20a11c2b85e95d60e1f509a0f13a7903f9e6, 0x78a6d5e13bb3820240012900e1800f8474004366124329c8500f0097526adce00e028908af09813c239838090003483582939e4560aa08414790669f83b4060758c03ca071552273ee33c3607e54039cc01832724ed8d014, 0x7e4e54db1a17a611c003e19a00ac0036c71871c0f0002521b80fcc2200024acb7474b31886a1478a6d5e1028112911003bb6d87040a00003f308800470127fa62cc742093c1accb4a00240001f08e800300096d8e300f1c7, 0x48933a6781e3ac285dc1c5394711ef40238c7b1db9d30566c023bf2834e54d51b6828f4cd0b884182b85e87d42683d068b11e27903f9e609a0f028204243190831021b235573a994228f09712d1a6c7004800738949ff9c6, 0x6f62e08995881cdfc2691f622b505983c0160a9a301f3aa11c2980083906cec84700061ccc96267207c0000a3f20500002900e3ec370f625207e6110021a024acb749bce96630143ae571bdc0a816f08491b533e48a71963, 0x17018c33452ba04c2e860026000052e30c00005d8ba82e174000d200e3ec7b1290528305ea130fe7923229906476c7e4650d483c588ae0fa799018365681e1cd39b2d2814f428625e35cfd8af4c8429339183c492893014, 0x8ca7a02e022364914110002526841501f838f4cea81f00001c7d8d21ec0a494a0c17a7ec5707d1622bd07a133cc3f03fc648ca1a8f229906476d01836494ad1069063d0171132860f08440a1132b103a0491f622b5059981, 0x3d0171132864228140a0097ccde8ce99f734e6c6b92f2d214c080ec026dd11f3a521a284b53c423eb9d8883c0166040fc06045068153941e21416b80b00106a0313c054000948fb00e0a45ea130ff1914c9e61622b83e9e4, 0x4c81e0852672307891b20d20c845f8bef0826f47181303e000052e0026000690072521b87d8291ec6d5060bd4262b83e9e62041fe322993c80c9078b11f9194351db4060d8fd8af4c81e0852672307891b24a56849906906, 0x1f81a8eda0306c7ec57a640f0429339183c48da0c81f0a03c96501f0004a47d8f64182f50784d03e6da0a1d508e07c000d21ec01c149291f61b9060bd4262b83e9e62041fe322993c80c9078b11f9194351db4060d8fd8af, 0x3b680c1b24a16c53809bf701e0a8000fb00e0a4948bd4261fe322991f9194350783c80c8ed9262e8534c833f0440006906e2523ec148071ec8305ea130ff1914ca0d20c8c4f30b115c1f4f24653d01711409b41e13481032, 0xe8305ea130ff1914c9e406483c588ae0fa7987e4650d476d018363f62bd3207821499c8c1e26a0cfc3982d5a20b4001d508e14c0002900e3ec691290dc3d9060bd3f62b83e8b115e83d099e61f81fe324650d47914c832, 0x6cad0f405c50c8156981d302736011c677a37898b1503a0007b0292523ec03a0c0442f50987f3c91914c8323b63f23286a41e2c45707d3cc80c1b2b43d08853485c0f083416864612b44bb81d7ec074000d21ec0a4948fb, 0xb88a14320d20c8c5028141721348f89b03e65cc18080440a829bb87a6710d917203a0f57493177a718e3c0203a0007b06e2523ec038294182f50987f8c9194c1a991f81a83c1e406476c9319713c579078b115c1f4f3203, 0x4220500481d6faf120740b3405a8090ec73867c1e02d07a0480000a5b40f4000d61b2e6c168001a41b8039291ec0a47dba54182f5098fc4a2278af1fb15c1f4588af41e7983fc648ca1a8f229906476d018364941e0931e8, 0x62ae1459981698e04ea853342680043aa712bd4d48f17c4050000d200e0a4948fb0dc3d8059b04a26b886cc236a8305ea1315c1f4f31020ff1914c9e406483c588fc8ca1a8eda0306c7ec57a640f0429339183c48d906906, 0x46cebdd73f31c810cde81303a000690f60dc4a47d8070528305ea130ff1914ca0d20c8c4f30b115c1f4f24653d01711400981c26d1314936a0c9078fc0d476d018363f62bd3207821499c8c1e2568a190296a1bc4c4b899f, 0x41a4190899f70a075ce03a05a0f42e8002523ec7b20c17a83e0704d342ea8d481d36c14de981d000348038292523ec370f64182f5098ae0fa7988107f8c8a64f203241e2c47e4650d476d018363f62bd3207821499c8c1e2, 0x2265620704d23e0502eb9a7364c9c38d725e074e8ad40f60f004398016000690070521b8948fb1ec8305ea0f0130382690d9846d5098ae0fa7988107f8c8a64f20321623f23286a3b680c1b1fb15e9903c10a4ce460f1236, 0x2e2c556a8b3302031a60123aa681b49c42a45e1a5089000e71c09ac0240007d8d200e4a47b0294182f4fd8ae0fa2c457a0f4267987e07f8c9194351e45320c8eda0306c928f428640a024da80b360944d709e984434090b8, 0x2625c5773153182cd9e34c33214c4e80005201c948fb1a43d9060bd3f62b83e8b115e83d099e61f81fe324650d47914c8323b680c1b24a3d0a180495881c47c2691317002d3207821499c8c1e25688166110d7ac5a86f131, 0x1f601c1487f8c8a647e4650d41e0f20323b6498c39996782e8000d21ec4a47d82900e8305ea130ff1914ca0d20c8c4f30b115c1f4f24653d01711409b06483c7e06a3b680c1b1fb15e9903c10a4ce460f12b424ca19028de, 0x8fa580b31aa4dc5b3251922e19d8b3001434648c900001d1f0b30d32c0a3a1b0307ac829e544eaa80b9f70fe3388c8cd177228a40d518e385988c52563540023e960c4d9292b1d43146a800014c78628000066205d800, 0x3487b0fb00e0a494cb081c8305ea130ff1914c9e406483c588ae0fa7987e4650d476d018363f62bd3207821499c8c1e25687a110a6924c275ec18c2dc2e829bb8698710a53b71666245432f20800850bea29a6419d002, 0x9608305ea130ff19232bcf13a5b9d53d336c2cc000d21ec3ec038292532c1060bd4261fe322993c80c9078b115c1f4f30fc8ca1a8eda0306c7ec57a640f0429339183c4ad09334c30e528c4bd383863050bea29a6419d09d, 0x488ef9dd9c00040007b0fb1a44a43700705202d060bd3f62b83e8b115e83d099e61f81fe324650d47914c8323b680c1b24a0f0498f42860122e08995881c47c44cb029021c010b30a66d9d518c2dc2e8010002523ec03829, 0x168305e9fb15c1f4588af41e84cf30fc0ff1923286a3c8a64191db4060d92520d20c7a02e22650c8166eb7447ce95e110021a0a1eb01098c91098840776ba4e011f6e0df4d101000002c014dd6e88f9d2bc2200434144c6, 0x1125225807f8c8a647e4650d41e0f20323b64986abd83185b85d0531b2f9a048a136507208c063a6364001b435c35a0a1b21b20020c4163b0358000f61bc101628d50003d886bd61bc101628890000a4039291a43d87d802, 0x9a1fe322991f9194350783c80c8ed926013411ec18c2dc2e8298dc3686b9c54e834740c1683d078370001290dc01c04be66f45384719d1b868d7fd03388e70d43a11b8001b53b8346370000fb00e3d8371290520260704d, 0x1ec025060ae17a1f509a0f41a7ec588fc3c81fcf30af8c8418812648caa6518a110d47a0190780b876c8522840699c1b1183c48d8058021180405c1132b10382689b1123646e0e0080b14010001f601c371290523d8a44b0, 0x4663450c2654c61f151ac057e66d5281c4ab12c670d93303345d98468437000003334364001290dc3ec038291ec794570bd0fa84d079f3036040001290dc3ec038293ca28cad8ae17a1f5099f3016000370fb1a401c14929, 0x9a413c001fe9d12c261cc498e93e65a50084f55eb4cd734e6cd0042000944ec3ed9613a1c80d6360eacde9ab7e6fd047842354e6dc7b8373a678278a07ae6c5ec9a10241304d2d1084001100ae4362ac0b44606f128af05a, 0x1e40027439b7352c1ba1a07b2eb8d09a80f6fb0d90dc0008805721b15605a23037894060f2aaa0388cd32a634ab12c68a180f8b006c8ce19a2ec2d2a0066839098dc9d0dd11f84214334dd584f2de520c6b3c140002744d1, 0x96130e624c749f32d280354a23c8d61a7720e71f9bf435e6a047baf7aee3cde1512c0ee1291cc8025e4df0e679b026070df3426c9cc38480c3ccad89a64ec1cb68766840d4004b04a33a1cd39b1b8eb5eb9a835efd1f69bd, 0x2560025839e74b2c91fcb47ccdea5b4b7468900813d545a414004bb9781d8dc4bd70f305b3cbe97f3008100033e69dd5ba437e1d8004e86e87f91fbe61432c261cc498e93e65a5006af54140350013a1ba23f7ccde8509fe, 0x7cc8fd1f05f21af5deaba425641ccf1d638ada80b00020a285f323f0be4ac8392d3ac6b0cfb6a7487142f80020a285f323f0be8f80c1073ae570eb40b81472cda99e748da8e292d0008fd1f4dd6f675ce93c56ce6d4e0ba4, 0x5e00201c0f3a2280000030d01a0000f60244f4ea05a83817c000f40a22956305a0013567419d03c0d40022002c2b80c1e555407119a1b15699531a5519c3362303789512c68a180f8b015022751e1685d8d91400d4828a1, 0x687f6261e089e9cc669da0d8afd6019b04a1bd4a18a4d84a8ff8de2308a44503f0fc0580480b81c5a82f9a06fae0dbb8b822673cbf9ac3165a0d8c1c0b50446b15e308661a9b596b8ce0340743b0505822c53420bdcc0a0, 0x3280467c4c0681b03f1e057e39d6016f89e66cc6a7304aa50c526c2547fc619dd140f603b88b1560003592919e118980cb140000ef8fb0d6348148f625201c37002020795552083f089c0d9f719e829191e44260650da01, 0x1149b0951ff1bc2ec2d41c39e751beb7c3402ec0018a3365a80493d340e0dbb9a33165a0d99b1721044c21986b82ec0006e1f61acef9291a43d81494b36a7951f11339e5610420a554790669f802e84ced23243689cfe9f7, 0x19e1f83407268436400010013038da8ab984435eb0bb1760007d86b3be0a4948d20dc3d804c0e3ca821052aa3c8334fc0174267691921b44e7f4fb81907e80467c4c0681b03f1e057eb022799b4e60948c06f5288a40b18a, 0x57eb00cd8250de059b6009016e0dbd035176a50c526c2547fc619dd2308a6071ae03c578c21987885addf3bd22673ca99ce12aff8740481b2c28e181207620d608d71b20007b0d20d61b814807020820f2aaa3f089c0d9f7, 0x89878227a730fe84c5e8183ca8b80b9fd231150670cd7b2f60b783131a6c1f317529c6459d03100077c7d8d20d60a4371291ec008082083f0790f2aaa44e06cfb8cf0fc84c0ca1b402829191da0687f6261e089e9cc6686c, 0x2a0000381551e9b45712418488a2d06a4263f00a80000e1a42a9fa3dc2b8ed06a0f2b0093015564054000ce0aa7c0980183caaa9500e70aa00003a3e960c4c8d8552461997f2ec170154000fb3be3480386b2528fa580cf, 0x2e7f48c45419c334352323b41b1479f48a714907019402a81138ad3ba1e81a0250de059600e70624c0b70cb0e26340a8e118a1542b815000029788550004a4038719601a80a8642ea1540a800014bb42a80000e1c4c6015, 0xd48c8ed06c51e7d229c5241c06500aa044e2b4ee87a068094378165800548c9480aeee8df97a2a864dd5975322cf40a8002365385b0570ae0000531d0ae0007d9df1a41ac948079601fc67c4c3c113d39a1317a060f2a2e, 0x3be3ec0386b252944678ce19a1a8ed06c89878227a730fe84c5e8183cb14e2920e51e7d1170194020d160015088118188150003ecef8d20d601c94a513fc8fa5807f19f130f044f4e684c5e8183ca8b80b9fd231150670cd, 0x6d667cd0b9a02a000039df2523ec7b0d20d60a437002020820fc1e43caaa91381b3ee33c3f21303286d00a0a4647681a1fd89878227a7319a1b15fac03360943781606a3bd4a18a4d83f4f78096f43640a89120005c000d2, 0x4368041a2bf5803be261e089e9ccfe99b19a8c812a943149b07e9ef0de0581a82f02e0545d9201cef59e219f17073dcd03137c5addf1e13804ca0a8c02761a434800014c8434800772dacd0831000dd0ff01539e6f9eb3b9, 0x1f601c948781981a9190fc4262f40c1e544e420f69fa19e7683621b0de2c15001c3fa98c8c2293d4520b798d674060001df00e3ec358291ec3483712901200805c0e020820fc1e555489c0d9f719e1f9051da0d879109819, 0x1ec348358292521b8010104107e0f21e555489c0d9f719e1f909819436805052323b40d0fec4c3c113d398cd0d8afd6019b04a1bc0b0351dea50c526c1fa7bc0480b81c0bc0b8150d32c0d73e62ea538c881802a0006906b, 0x1ec1b89482900e024011e501703808208414aa8f20cd3f006d099da46486d139fd3ee065008cf8980d03607e3c0afc73ac089e66d398255286293612002a4351f1482de634899cf2fe280308770c61519900200001cef8fb, 0x35cf9850c1532e60db201500001c358fb0523d83712921a8f8e79489600243f8cf3e8495098cd3e07e10520c0fc768f296f2fe1b1172a01ce065008345807f0c6863140ee4309be1f07f9a41ae2eaf98058001f61acef8d2, 0xb89a55a22804826d1b30234a3b8c0be67d46b8db17429a94429b483605b9ec2ee7a63800b8000dc3ec94807052434a423e39e02e324655327e8bf8322182b8ed0790d41e09319502a7f8df3b93185b99d80b0000a658009, 0x4148303f2023ca5bc3622e54039c0ca01068b00c68a011a1d18185419625c0b80000e3ec7b06e2520a4048020170388694896119232a993f40c8860ae17a0403e9da42683d068b110e1e4351e6034419018783d08c510836, 0x898495099e019a7c0fc44f4148303f2734048c8f281c2de1b1171fd54039c0c9184028a41a004580058c68a0754234db07448ac0cda88a7b00600006b1f61b8148f600e4a40110d47c520058170fe33cfa125426334f81f8, 0x64430570bd0201f4ed21341e834588870f21a8f301a20c80c93a3144217134a2804826d1b1a51dcf99f51ae36c9446b0533607620a1b25dcf606f0180001acef9291a43ec148f60dc01ca423e960026070170041fc679f4, 0x1ec0a6322998ca7e8860ae0fa026070bd42606906a0f3b40c8f3127162040350794068853482446c3b8832110313080bbd80ba6d42f39a03ade4040537a60bc0012900e3d8148fb0dc026070170052c0a40188c91954c9fa, 0x15c768080bd4267983ea0f06449c2e2280348345886a0f280d10a690488d87710646226c0b82f1bcbb84605436c8b0b10189845a94321140a008cf85e6f4020af0863610640a1b1274c300a0000a6f4c2a0000dc3ec03929, 0x3f44305707d0130385ea13034835079da064798938b10201a83ca034429a4122361dc4191885c45026d0884d03005dd502f1bcbb84605436cebc0a3ac1c66f4208130280007d8071ec0a43712975402607464533194fd10c, 0x2523ec14c64533194fd10c17a84cf30ae3b41a85887d98a6d8043e50820007b22c73d2ca5a4b696e025d78540bc8d1204bb1c66f420813026001d7bac1c66f4208130a8000da88c1120bc000f60dc3ec148072531914cc65, 0x1dc0501781398a10429bb83881501c05d77ae680e8316f2718098000125a89885e33e0e1c283d3420b5ce038000026070de2d467dc29a15aa0489d05e0003da6110098b318143d64885a9b79a07380b41e1ac07a15000007, 0x8cdb3e50700003701605e0003700403a0000387f028000948070dc3d8148fb0313088000981c05e324655327e81910c15c2f40807d3b484d07a0d1628143c86a3cc0682690640649d18a11442a182e2694500904da36, 0x313080b80236a171cd0837a66857db98288174001df1a43d87d86b05201c3712936a04c929f03f01fc6787e3e884d061e545c06500a0a4648081a44c3c113d3981c3fa4611480402c06004c0e33e1640f3be388ffce705c, 0x98405c2ebd607e2286f16a3401689e85d0003d82d05a0003d81f83f0000260705302629d031f84168c80a20c42c864f2a2e438808362a03e8770f39f658066c66a27446896279f1448461149285286293612a3fe30cee89b, 0x736170143d64880fc450de6de168e23f91d01204a2c403a0007b048090000098a740c7e00a21c3d27d10ca0c3ca8b8ee1e74168c9011f6446896279f142c8908c22903a0be0e06c540b00cd8cd44e4a14a18a4d84a8ff818, 0x3e44a813800a1b2102f000a1b20c2e80001205c0c01381d308800144387d053a2398b3190c8cd40c7e112a0b4187a627a024647950b1f10d88b913a245407708c1e74527d80e9285800bd4a19b3149b0951ff07014e0e05d, 0x8f8d6bd439e6d9d50370000a47b02504a0001482704e00003a208ff20243c869032203fc8290a3390985d19a7c02f21b88c0de2544c3c113d398cc21409d32a493bc4606806c8a8a8d602bf0f266d192a50da07061a6b, 0xda0007b0510a20007b03b0d4000c519b06a1a40f17a32671cd618b2d1055ac1c638a73a074013881a40006977cdc0d119e7ac1a4001c539d039ff9c40d20001b85d08c4c1f28e20bc4cd898610000a4ba05e0000a4b705d, 0xfa0001ab9b7aceec1f88a39c169b813d358685ce87a000f520e1187740d51b8fc4321a5cd0d70d420c36bd03400c4d0bd66fede4eb9141321e8880885f21a4001007741bce33be6da7383d00098a370378000a23d052ac3, 0x5260c4480006ae6c4301e38e6b20ab9c38c0c44300006ae6e0e36f0a2685ccb82358711b80860000d5b713d1d01204a0511e8295648510000d5cdccd7aa9103e87d0000d681b9b77437c3d23e06f4103d83f1146842d13d, 0x4248707382f06a0741c3d40c21a48007d98c0940001d7a90708c3ba06a8dc7e2197361f4433d07ae3d05299e2202217d0551a6235b7b703887160707d000628cd81e2f464ce398b2d1055ac0c0112718e73247f041046800, 0x4a7f9ba04f070184bd19337e118983ab0ae5d4c8b3d03a000371290ae15c0006e25255030800774f50df9cf79a0e0002380f809d1b9da1a2afc7e2c006642d061e544e859518c33e47742d9ef4328e51ea3b3360954a209, 0x11e6a04f85771ec1cb00570001b8a1057001352583d5050108000f604a09c0022c37e108e382500040484a3703a3f0ed0c143242d1720c3ca0740001d04e8e11b87c1f87688582f1a282506035774a8d5fac042534c73a1c, 0x5288e017a394768f48c1ea03a8b25839e9652d25b4b79a830cee83877409cdf8612f464dbd4097570385189b0ae8d011a400d2219cdbd534f2ec2b8009a92c08039e4a331d27ccb4a0108791a735862cb43f37e8e71c8337, 0x24a7c0fc1f44181fd099e545c89c0e20a46433d0106c541130f044f4e67f48c2290e00643f0cd7ce5d4a734f0d20007b39a73635c1d8835840ec001092028d509206418794f221945c770fa22742c3351b9da4381b150128, 0x19e808362a03e80650083458066c66a2789878227a733fa461148705286293612a3fe30cee89b4d61f8020189844000b80298a171cd39b2d40ec1004c0d26a1d09c477014c119b67ca170000f63be348358071f60a49486e, 0xd60a40386e2523d8929f03f01fc6787e3e884d061e545c06500a0a4648081a44c3c113d3981c3fa4611480402c024cf8596f40940b0003be3481486b1f601c371291ec6d4099253e07e1052320130383fa0c03884cf2a2e, 0x328041a2c033633513c4c3c113d399fd2308a4382943149b0951ff1867744da6b0fc0100c4c202e0082e39e75e059cd39b04a0ec020001ec79517019040130128250007954a1a075c6a0a83e77e6d3cbb02500077c690fb, 0x13525810073d31e65a4f02c00004c0e02f2c0020161da010001b5984025cf3af02ce69cd96a75c6a1f3bf337a058001df1a40a47b06b1f601c3712936a04c929f03f08291900981c1fd0601c426795170cf4041b1501f4, 0x2c079219ac3165a1f339c030610cc01967018c0e35b606094d08537300100002930e0940006e282070001012120265839e3c886509206418795171dc19a8dced21c0d807921be6030661ab82338c0c40c8002521b8af018, 0x4728ed1ea1e230064001012128d466a370088c8020002124051a9e442481906216432795170c33ba7711c0cd46e7690e06c54089d1ca3b47a460fa01d9613511639e3d44a017a940ae0240101781c26c020287ac940b508a, 0x9761d818b9a10c000148080100007b04d0fe0025839e4586fd1fbba0fc0007b1e20fa0001490a0f80007d8d23f61c0000fb41a1ac000f606c0d8000f6406170000073b615c000fb3cc0d0000fb41e0740006e03406800109, 0x3a0d0080570b80d8359060f01c03e21d15e99c8c07d46c42d088134689004323f757039e687f1dc0f4d0b852048b443000738e681683a3580f41e8002028b25839e9652d25b4b74689026a3ba03c6fce3bab8128b4041c6, 0x3282d17a190348dc668a70640741a0100ae1701b06b20c1e03807c43a2bd339180fa8d885a11027039e687f1dc0f4d0b7936435a0c0f009c18027000202425164b073d2ca5a4b696f350020194168bd0c81a46e33453832, 0x806505a2f4320691b8cd14e0c80e83402015c2e0360d64183c0700f887457a672301f51b10b42204e5807e81c1fc7704e7aaf5c6e83e0c01380000a5bc180001010080651b8cd14e04c3f4d410c1382700020242528804, 0x43a2bd339180fa8d885a1146221914013757039e68a11361fc7703507a25e0e05313e685c2b9810a0b5750a3000f41e49d313e00080a2f43223420900318174478ba12e0009494711e0009496211a0001492610c00080909, 0xf042c569a17344f4d61d33123d10838c6ec2b84f1b21b4bd45800000e2784f000014ca4570000525c85680021282c85b995d4214428002024242700403282d17a190348dc668a70640741a0100ae1701b06b20c1e03807c, 0x15e99c8c07d46c75e068ee0fe8a04e10b423071ea053770da816885160f40e9bc61ba0f8cf2c57362001e04d1600007b04d09a0007704d584134000f60780f0001012120d51b8cd14e0c905a2f43215c0e8340201701b2b4, 0x3ac2866ea3e6f6e91e11c5770da8cf0040004048484e0080651b87819a29c1920b45e8642b88606a2c0db09775425c0010920228c0201946e334538137747141aa0b45e8640d03203a0d0080570b80d8359060f01c03e21d, 0x7b27f83684e7a1056089b212e000d619e420e302723e78425c0006e4841380006e2b804c0010920201115a2f41282d0621b460791091da1fe7950b21c17c8b91386c250a80020002020100ca3719a29c0984e14675c4ba3f, 0x3ca8b8ee1e74603351b9da05e0d44b8a347cdd1bdbbe3580784b800012ee8df9cf3fcef82703782a28c001092028a80a1f443229d0320c3ca8b8ee1e74603351b9da05e025dd03503225dcd39b6f635c350833446fce7bd2, 0x212404538cd40c830f28144328b8ee1f444e85918237032870ed06c5404a14a18a3ce0bc1aa3947a88d12c4f3e2460f519b008024eb8137747144bb7037e5e8c9b746f6078c59686b004c001094544040a1f443229d0320c, 0xe91f31b0162000808612f464ce3be62ea25cc8b3d160000808356e0628cd98b2d13342c97a326d605180045442480a373b41b1060044a673cdf0612f464e0e0312c805dab3ab0c45d44bb3d0c40003712929c25c0022a, 0x1766d4c71700a65d44b9917443ccdb0fe7ec2dcd409017a1945f3060c40001497917c000038650ca001aeb4d05c2f56c0bd001434640bd0004a45b91d17a2dc0000a6402f40050d16e2dc0000337a6dddd1b5744ea4e00bb, 0x454404848143e886453a06418795171dc3ce8c066a373b40bc1ab9c02689d0b0194381b15012852830ceea3947a88d12c4f3e2460f50e76e0da83123e6e84000f4c648828dcdb7b1ae1a8e8b876ce2c1dd0172d40a1e20b1, 0x7f470df10690ca958be8f31fcc64328009badf0329a047cf59e23a5815030e38a33606d45bbe7350fdcd49b66d6e2ce30650002842cb873a2ee0e240238ce44d0bd336cfbdda9bd16e001dd3ab14228c003c37926b832800, 0xd200084901454050fa21914e819061e545c770f3a3019a8dced02f77405c0136c0c40d5ce01344e8580ca1c0d8a80942941ce01129a3e6e84026324405067dcdb7b2d435c35083380f11b39c4743005fd9a81cc4d45f06d, 0x14e819060144327951721c19a8dced06c54039deb3d816e5bcc68a0176000371292902dc001092028a80a1f443229d0320c3ca8b8ee1e74603351b9da05edb1dd035032010cfb9b6da35c35083380dedba9cf3610708886d, 0x5e0d5ce22742c0650e06c5404a14a0c33ba8e51ea2344b13cf89183d4011dd36c00405c329fe0d22ec6f16a07e228d01686de7104a9556faddce78bd399071c50a62c816980911038518c23430380001497f17a00084901, 0x45429c66a37032819180144323781f88a588308001092028a8538cd46e065032300288646b86a106b045d8009ac7f91f4d79b73626d4d90ca000371560b400084a2a2021880a1f443229d0320c3ca8b8ee1e74603351b9da, 0x322cf40e0002028a8848a740c8303101c0b47380a1f4432795171dc3ce8c066a373b40bc1ab9c026858619dd032011ff36d7fe250740489b871032bbb176e0dbb99f398f2dc50c26faf24e79c3838298b230a18400084901, 0x26a2f836b105ccfe8b382e386d75f399105c000371450b400084a2a20204c0a1f443229d0320c3ca8b8ee1e74603351b9da05e0d513a1c0d88e40ca3d446896279f1230a80f50620381686117a3262c128b903b0f98ba897, 0x3e44a8fa1dc3ce7d935a273ba16d180cd46e76817835032870362a0250a511ca3d446896279f12307a8198e70080785805a358ee929b9a7360080ba3e6f635c350832d44504c9c07acf117b18e2e07107bba1802fecd40e6, 0x3b41b1500e70ba118983150b400084a2a202050fa21914e819061e545c770f3a3019a8dced02f06b34d0e06c54039c0202e6e813ce78bd1d64e4df3b90ba1189831505c000849014540700981443229d0320c3ca8b90b0c3, 0x20205c0a1f443229d0320c3ca8b8ee1e74603351b9da05e0d5cd16b2d41a5eb069000424808a740c830f2a1c19a8dced06c54066c2d3d42de634d737a7cc68cba991356d783100021240453a064180510c9e545c87066a37, 0x4720651ea2344b13cf89185407a80a1f44328b8ee1e705e8589429431404c0e02e3fc010e78bd1d639c9c86283830cee8020d2208d638c6d8e640c184330739a0bff0e8144610d80d2000052eb184000038740e800084a2a, 0x5c000849014540b80e0143e886453a06418795171dc3ce8c066a373b40bc1a81900873e0e069774739ff36d7fe25074048358144e20bb18414400003706740e2b6c1840008490145429d0323041879513a1c19a8dced06c, 0x3213c0f3be33cf59ea8de07e228d107a0bee0c0287a0000d51f3749bd38c0f1630d20008c114132be0288002128a8808143e886453a06418795171dc3ce8c066a373b40bc1a82e0a28fa6f1639c6488491c06daeee734e7, 0x9a689d0b0194381b150128528628619dd4728f511a2589e7c48c1ea1ce01087082358146729220d273c5e8eb2721e82d0627727f8df051000405151090287d10c8a740c830f2a2e3b879d180cd46e768179cf8386b1b6035, 0xd3001df1a277a25074048176120000b04a61a40010121229d0320c028864f2a2e4383351b9da0d8a80739391d62f4e785a0c4ee4ff1be0c400084a2a2020b80e0130287d10c8a740c830f2a2e3b879d180cd46e76817835, 0x1321a5dc3a27aeef8e896a03c2c1c3bd63562c409800230689eb1b52202217c86900042480a2a0287d10c8a740c830f2a2e3b879d180cd46e768178359a689d0b0194381b1501285286291ca3d446896279f12307a83104f, 0x8392c01a9ac356e69cdbaf06236035083346f403681c000425151010287d10c8a740c830f2a2e3b879d180cd46e7681783542c30ceea274381b11c81947a88d12c4f3e2461501ea00804c0e02e0a2e69cd84847cdd1bd914, 0x712e8ccf9a17a4f5cd9b90468900170004592c1cf1bf05c6f5fa1b9759351bd0484a2760d81c97203c9ed99e374ee0238510006fce3b7a0900026a4b075ef7cdd36b7f811cd49b9738e69d71a2358049c19d305c0011536b, 0x272c11639e39e6f929c1c6d66fc13b7a7cc071ce03102eeb44fbd57aef40d49b980e4404402e14afd9ee9cc39cbe83b38a6ce45c098004592c1cf1bf9652d25b4b79a80b8debf47586e65d851356e71b53733506f0d4b9b, 0x803008e70760008aa583f475cf74de88b7be1244a8e95881a4000f6092124000fb442144000070f20b80022a202424020144387d053a234323350322546e8311844f3b48e40c9e542c7c51ea2e44e460ee0c33ce0bcee835, 0x21641908a31450e701881775af55ebbab3523741f0690f4da9ef8473761a40022a20242409a124128bd0c81a0d60741a2170208d40ca370640b82e0514d20911b1064628a03b1c40f2f2c4587a0008a8248951d2b103c800, 0x9a92c1fabaf1286b1cd39b350689d7094000e71b99a9128000411bb7d0248001bb37afd0410001ec1483d0002024251500445873e5839e37cdae6a01342482517a190341ac0e83442e0411a81946e0c81705c0a29a412236, 0x800004608b796250001092028a809a1241242d1786b20c8466a2190340741a2170208d40ca370640b82e0514d20911b06905a011161cf960e78df36b4628a1fe05308e3d43d0a6124fd5ef9a9128e69c1884074b0c49000]
private def c_0_3 : List Nat := [0x2684904a2f4320683581d06885c082350328dc1902e0b81453482446c42c832114628a03482d1241d8e204912a3a44a3d7062e68d603a706b04420690008a80e89407c1e4700dd7ac2500006b03a1001f3d607c0007b040, 0x184e689796962030800502736dc0cf3a27706ec610004543806ebd61760007da051620008080947c73c490bd32a8fdea0991600008098c11e1759d8990004a4ac0920001a40487e0d200080909454011164b073c6f8e7cd4, 0x208d40ca370640b82e0514d20911b036568a18859064221e0430b100902ce789217a6551fbd406b071dd1bf38b001b802d132ef85d8c2344e6db799e1d05ec9b3d515a4c58a0c20008a9df370800f59deba833c3a0bd936, 0x1000008490145404d092090208d517a190688a0359064620680ea170328dc1902e0b81453482446c3087709c0fe0f885a11176b1445bd69840b44019e09ae6c1e08000042480a2a3ae02409a124128bd0c81a0d60741a217, 0x6cad1430b1100ee1eb9d60a6754e7bd2814378b89313024e98a88000040484a2a02684904a2f4320683581d06885c082350328dc1902e0b81453482446c3087707f4502700490b20c8451883e176b14458806d4758eabd2, 0x1181e4143d6488dbcd11a07381e40010147c6b8e78bd32a7f84c9be77227000069012200e2bba74828440000212405150040268490483246a0651b87805c2185822f4320683581d06885c0805c0a29a4122361843b8eb809, 0x816df5e204b1d86801e8c200042480a2a0268491a819100f9834cc29a73466909e75605d04a2f4320683581d06885c082370640b82e0514d20911b10b20c8443f8ee38807c2a1b00a8002614d39a3348804c603a0f85d9b5, 0x6e23a0e1c02060000052d9196001c59a17a6766083ce3603200010132e225a08c500042480a2a0d330a69cd19a4201d581702684904a2f4320683581d06885c082350328dc1902e0b81453482446c42c8321100873c04054, 0x69c1141500000e1902280020242515069142308403e698534e68cd2030eac0b80202684904a2f4320683581d06885c082350328dc1902e0b81453482446c42c832110f0218ef00406012c2293218a321ce01205a6b01d0cb, 0x1ca314990c8738048169ac074dc4659c30921d8150002128a8808800d2285f30180268491a81913ceac0b8024128bd0c81a0d60741a2170208dc1902e0b81453482446c42c832114501e04303d19065c448226820a83ab07, 0x3800c4641c62c6db5ddce39ce48a7302a0000a4c103000040484a2a0d2284610807cd30a69cd19a4061d581700404d0920945e8640d06b03a0d10b81046a0651b83205c17028a690488d8859064221e0430040600a8650ec, 0x2e272614d19a73483c82a38e258e716b776ffdff19f3881247497b26ce0c16b9c1ae4bcb4b100540011502d0742116082d000425151011001a450bab02ef9809a1246a0651b87800930a68cd39a4308150bd06137a0537c, 0x776ffdff19f3881247497b26ce0c16b9c1ae4bcb4b1005a000692640c8000809094542003481342482517a190341ac0e83442e0411a81946e0c81705c0a29a41223606cad14310b20c84518a280f021858804142f99d5802, 0x726a1693053860b4000f60720e4001cf37c0c4470000dc5243c80000e2383a800212405151ce0268491a81941204117a190688a04b02a06a2000d06b03a85d1b83205c17028a690488d81b2b450c42c832114621e05896b, 0x202425150170d20a81acd309e4026308002684904a2f4320683581d06885c082350328dc1902e0b81453482446c419132314500104b02d38e9103081e7cc0a04b8750f267d7eb9a7365a8408d711cf104d87f3881343b3a1, 0x9a613c804c602684904a2f4320683581d06885c082350328dc1902e0b81453482446c0d95a28621641908a314501e05880448894c1419f734e6cb537b1ae4bcb4bc41d826ce2402742718d405412e1d584181274c441c800, 0xc81e03e2672304191310b4220100101705adb01c9e13801342c9ac21e1510abc27cc2044e002000270ec09c0002fcb295f22ccb44e0001ec920408000dc50c2a00006adec9911509a000809094540a816b6c02e00834835, 0x208d40ca370640b82e0514d20911b036568a18859064228c514078162ffdff1c41d25ec9b3cb128f5c6f171262c50168002024251502a10004d0920945e8640d06b03a0d10b81046a0651b83205c17028a690488d8380af, 0x4d20911b10b20c84518a280f02180204f00428c169c70c20781c87638825026bd7004001e596a358e70471a06fa1340010138c2f8c941504a234ccb40072000809094542003480214673809a124128bd0c81a0d60741a217, 0x7726f8ff015756f505082a0008a8849010268491a81946e1e01902e10c8240202a0048f8e789217a6544cbd4772054df1fe004001151012121a4150359a620009a124128bd0c81a0d60741a2170208d40ca370640b82e051, 0x42480a2a0268490490b45e1ac832114320680e83442e0411a81946e0c81705c0a29a4122360081e0430691000a8013be177309b840006cad1430b102e6d5eb171262689b78e82f64d98a02d0004051f1cf1242f4ca899, 0x46a0651b82e0f0218348800553080137077c0b42cbcb344e6dc19ac05a000849014540b409a1241242d1786b20c8450c81a03a0d10b81046a0651b83205c17028a690488d80207810c1a44002a004ef85d83e0fe3b830059, 0x4320683581d06885c0805c0a29a41223621641908a31450eac518a138e1840f0390b2134b50de0fe3b8d603d0c0dcc201a17821000022a03af25ebbd007c2ec459d4838ff07a07a14cb182c8002124051500402684904832, 0x48bd0c81a0d60741a21702017028a690488d8859064221000b96a051338cf9b599ede9dc09e3600ac258ec07a681c185303e0200b8002124051502d00804d092090648d40ca3705c1e0430691000aa614d39a33480122f, 0x88241902e0f02183488005530a69cd19a48bd0c83400405deb1b577014c0401a0d60750b8100b81453482446c3b84f1b003e07c001092028a802013424824192350328dc1707810c1a44002a98534e68cd220131816a44, 0x45400802013424824192350328dc1707810c1a44002a02ef58daba27708bd0c81a0d60741a21702017028a690488d88323145026c3f8ee0a66d80fbe60ea6f5fb0e4050b200f8001ec10c140002128a8808134248d40ca37, 0x9a40b40b81f75628de58a138e1843f8ee03cf481c83d3aa27c1882b36cf7c010006d4ee0d59a37560ac001092028a802013424824192350328dc1707810c1a44002a02ef58011b5770e880fbc475073cdd84703e00084901, 0x4543b4f281055482d180040320744d03b026010000f609804c000f6036010001f5004008001012128a802013424824192352168bc0801943207435a3705c0d00d1060f0170432174221453482446c1a44000205530a68cd3, 0x432075cd8d746e7900a0340781e0190b142e0b94305c2744bc1b2d456807cb4b110400007b02003e001ce39a33c06c001090047d51540c1da8fa6ea09416831181e40320110c89a20e04deb3d51bc2281fac502e000849f5, 0x8d41a9736e11c29ac078000013d6984ea5b519e734e6c1cbe936cfd5d71a8076000011cf459030db1d47befe4e183900000a5823e36c73df482d000008849013ea8aa6ea3e6fcf16060177aa3b485a2f02041c0d9da, 0x71e121b9048000009c23853446b1cd843000009ecbe4753309eb1af07606c201cf45903083b7b3a8e1c219d2774f40e69a1822e44d903b000eac518a139af42089a1364e4421800004ea6613d6036fa4db07e7eaeb81e040, 0x6e88b26340c6fce6c839ac34cf5666b9d762910d0b6f6dc7081d800004ea5f202d9840ecd984839e0e51637e344e6cd639339aee9d20a1072000013a97c86cc16cc27d26d91639e0fcfd4dd043352e71cd0126d0688d61c2, 0x3b01a40000271c3580737a3561640019e35ee282980046890026800202425151f536d31420be502829d0c8cd40c08d060c13ca8b811800756e90df84c00000a6ea3e458df9e29b6076688d53f67686f4258000053751f100, 0x64e094001010ba8304688f13a1d80000207212ce7bd90d32c2821b67ca6b6741fea06130509bd7a4ee9fb1bf35427dce3843421a4000027b273e611007ac08dcf4b29681fa5b3ab96e6f65d84d4a23c829bd70b26ca04409, 0x4a0001c84b3fc130dea519d01a4e79b6046285fb1007746fc12b9ba06e3e82d08a120adbd3971ac27cd8825000008d602b6f07301580000440484baa0bafd8129aa738de1291a073ef6de81af17c1d80820b3b43cc230e6, 0xd2000e78690fc6d811be5754400d686900073dd5bcd37a0ac80053046e783480039e40011cb2968eb25b4bb96e134298009606b4db3e50560000103909673e741fe4a2130de8259601f9d63cd1e414deb859365022049d8, 0x1261d8001aa356e5c2c80037a6f128ce820008c413f37e8eb1e90f2078101f2bd70900f0004e836435a0c0598266cc240000046bccf378080000dd03c27a0f00002d0901001c80007212c1286904a00034cd49aa0d4260a1, 0x7cafd8ddbd2090f24768596f07620987141282d061e419a768f2a1942c5d4bd04655404da39b3186b74060130003d80600c00040484cb012e1743090b45e234479da4322e83a8763c80517e8320e21c4000070e21c400007, 0xf80b908a864ce1709d11806c1f55a2361760e1eabd020e6bcecb870100001c171262c541c0000048f9e2cdd7b2f58839af036e44d08380007d484901454008129cf0721a4ff2510986f0debba0706fc3083c960174db097, 0x14e0c91a81905c8251781d4320d00805c06cad10ba861621e06b92f2d2c4409800004425151f520209409cdd47cdd1e2c0c0963b5f20393a805c85a2f0207690c81d0d61c11b9e40280d00d0af0f00c8830b142e02032030, 0x22599a20391640e40022a3ea424010cd14e0c904a2f03a8641a01046a0641705c06c1c0578640f01f1339180fa1ac83226072151a2039000029918390003d80881100002994038000021e841c3a6094001012128a8fa8cd, 0x8c00003898078000809093ea8a8010cd41242c53a2f0d641908bd74320681901d0680411a81905c1701b07015e1903c07c4ce4603ea36176ad1252170a29a5432261620fa613d50360807693a30204dcd99e04a8fc30038, 0x200650c81d0d61c01f0b105c0d00d10615e1f02e2174508c5088644ce0d9431185681f51b0bb072f25d387e47e0f1dd3d08386fc7a1b977811a8384859e22e833bda063a0bd9361ae4bcb4b100720007b04a090000052df, 0x1f87691923903242d1da3d46a8308c2123ca871552270d83055024905e7aa0e09f0fc120c019698a138130972ea6459f0390001b8130260004a437159090000809094547d5ebcc27aa06c1000819a1e053a090648d485a2f, 0x142eac128002028a8fa8022120e658020010f51dd3d08380944fbc874e120df9b93fc0de0a81809c27905a370788bc0808f19a864358a746a0d08330e6048c445bb412e1d5838250007d484802454404100089844001ca37, 0x46a0641705c06c1c0578640f01f1339180fa8d95a21750c2c51fbab1433525810073c094042510de05928042080ea4de1bd7a6fcdfa0e42ee4d01b8121da4e8c0b1702c000013a911c684073853560dc000200732c012a3f, 0x29e128001f519a825178700f02a8818380840011fbab1432c1cf4d40725a80908e79a10cd08400008fdd58a1960e7a6a3d97ac06c811a111ce141c8009612edd6037000404848023ea8a866a0945e8640d0a70640741a010, 0x9a0dc1c9bd0222e5d483e1761800b0004547d48480219a82517a1903429c1901d0680411a81905c1701b07015e1903c07c4ce4603ea365681ac832262168451fbab1432c01b9bd224ea45d8390805c42104a6600e40006e, 0x424809f54540591b8fc3b48c91c90b418795550c14920bc0b0003ea4251500247eeac50cb073d2ca5a4b696e0946687814e824192352168bc080194320743587005c0d00d10615e1f02e2110c899c1b1184941f51b016, 0x4768f48c2a03d4060c219867e1080006e2a2100001f54544240110146e8c8ed10b4187951381946a8490e06c4728ed1e9185407a9f20393b0735289c7308661ed17512e6459f8390001b8b08390010720a9b280d044e9837, 0x464ee8043d404aeac1b83996009dcf0400007d5151092028dced10b4180e4202323ca89c0ca35424870362394768f48c2a03d45d4c88423fc184bd19367a0e4001f545442480a3746476885a0c3ca89c0ca3542487036239, 0x3a63d0c4be215c6e45dbf67eeea4de84a0004a4ae8420007d4848024544040b3ba46e7691923903242d1da3d46a8308c2123ca8711386c5407a82007e0906fcc01963fc1381317512e6459f040000424fa90146e3f10c819, 0x1c3984c00025c3ab07096000849013ea8a8010167746fcff07e08033504a2f4320685383203a0d0082350320b82e0360e02bc320780f899c8c07d46cad08586b20c844430087a809456c1c82a6b42119736422608822, 0x6c1c0578640f01f1339180fa8d88586b20c84518a2810c77856845098d7cc602c0a83785dbb4752240228004547d4848cd14e0c91a81905c8251781d4320d00805c06cad0268e115c118108540003d8108210000299304d, 0x62ec3ca506f6c4184000070e41bc001f52126c86d2f30d20011518c18cef5df0950923a5638610003d80780f0004a4a68590004a45b0540004a47c04c000424809f545400866a0945e8640d0a70640741a01046a0641705c, 0x45e8641a21750c059dd1bf3fc1280c04846a0644f03c04a021ea41c0fc12c22b070e02bc0e8100640b82e036494165fb91c01e1502601a0c81e03e2672301f51b2b40d641918a2810c2c4858ad1bc18434b0c1da4e8c09d3, 0xe02bc0ea190680405383246a0641705c06c9283c086216778040167a809456c1c7741f8241bf0787f82509e03012c22b070981502cbf701e18426869294034160ae6782f007800014b70348002127d51510108033453a09, 0x8a8fa9092023345383246a0641704b0e8d842680000e198258002127d51500219a8240823545e8641a2280f029c1901905c2184f0a209e358151b28101280001808a944228000dc57c228002128a8fa90108033504a2f, 0x680405383205c1701b24a10c42cef30708c0445c85e3201800682c6740340022a21242d838b9124bc8230004547d48490119a29c192350320b904a2f03a8641a0100b80d95a07810c42cef04b09a0e0160ea15c11810821, 0x19a8d40cbab0ea25d04a2f4320d05386b20c8982283205c0740805c06cad0380af4941e056c1c042035838e11722b81c17e01a000849f54544040b0087a9070200250f02b40782119a8d40cbab0ea25d04a2f0e02bc0ea19, 0x9ef599a9c7168ef5df34b092738e6811172119b6b7807a3e41d12c0c0034000fb5ca180000d21f6b90230004547d40122f0d60750c83560e0445c89207a6846a38410a084001093ea8a81280802cf502000f06e0d66984a, 0x45410066a354128bd0c83414e1ac832260100940b3d401e0dc22bab0340c80e8100320b82e0360e02bc320780f899c8c07d46c9290ba8621684518a2810c2c4ef0ad7740d6698970ea128068de1500842585609a630160c6, 0x280d00d10615e1e0190b142e8443207c05ca193385c2744601b07d5688d8c08bb01af588381b73604c040002e24c58a80d0000081280802cf51dd41c01eeac1b80d960e78e3a511ac760d93e4828208040002127d480802, 0x1828e52482f44e0651aa124381b11da3d230a80f518032c120df9fe09c0984b975322cf80b00047c03c09800005309e237e78adf4d100f00000884a2a3ea404128089ba8f9e2c0c02e3b485a2f0207690c81d0d61c11b9e4, 0x4c001151f52121e0668a70648d40c82e10c8240423e0428fc583ba81a0941a8250007051f1bf96093432cdc04a001151f52132c03c0cd14e0c91a81905c21904c0e054084001093ea0091510146e3f0ed232216830f2aaa, 0x82001cd13d080000849f54543345383246a0641720945e0750c8340201701b2b40f03d0c48ae074000209cf058001151f500433504a2f0e02bc320780f899c8c2354320d05386b20c8988782a0540003724c0540003715a, 0x7a40e8201a10f6108cb88918a088cabe9704e10d50460007d51500801f308800cd46a82517a1906829c3590644c1c03c03020703a0687e04c08d1fbba7a89345682a0820980007e984400668a747e0b20e3997a80e8d0840, 0x5c8251781d4320d00805c06cad10ba860e02bc3c07c4ce2c4040462d45c4068380943e8150416fcf15be9a207000037121094001151f5212404014c22001e0668a70648d40c82e10c824043cb7b2f11d407e0908fc56cc5, 0xe02bc320780f899c8c07d5689283590644c8c5140089844000782608c0e0b51710942a815041756e0dbd1a008ae70d1084752d2cde9aa280fd1f1cc53622797e0260004a45c04a000405151f521200a610cd14e0c91a819, 0x7060040022a3ea0941300801f308800cd4128bd0c83446a064538780fc8fc2403c98a0b20e3d415a0e8201a10f6108d930c0822781d000007046031d0082001151093ea008668a70648251781d4320d0082350320b82e036, 0x3a1ac3802e068068830af0f817114231422191338362301f51b0bb752ef8480e4050258248e958e03c001f54544240110101033453a092168bc3587020c2bd0886404b30807826075039e580117a248b50380242a4d002a, 0x6a30cee8064768f48c1ea432022073cb2d42281f85f340e0dbe98b2d06b05e8eb6b40283a0010000297780a00001c030060007d4848024540200987e47eee8df81619a1e01280114e824192351bc42d17810032ea1dea19, 0x4120c91abd745e0400c8e04320743802e0680685787c0b88d83226706c1f48c00a0007d51500801ef2c008de002000849f54544040100146e76885a0c3caaa860a1b44e3f10b2320328d50921c0d8a80942943148e52482f, 0x7d4849014540091b9da216830f2aaa18286d138fc42c8c80ca35424870362a0250a50c5219472924fb0c33e44a935a3b47a460f50b5027038758bd12e5d4c883967501cb60db366cac078003ea8a88480119a1e0128a7, 0x402009c0e17a73de5bab0020291b8fc3b48c91c81943242c75a3b47a8d5061184247950b21c55489c360c1186a81249dd3e439cf502f0b64e419bba7a1071ea1ef0b4f55eb8c401eeb5cf1b904e6f9f1b7a0386cdbc00a, 0x27cc480e000004e6dc1b773586cdbc00f000404849f54540280401381c2f4e78011f87691923903242c75a35418848f2a16438aa91386c18230d502493ba39c179397a1071ea05a1e8295eabd70aa22005000454404849f5, 0x2021d5bcb0148dc12cc27aaf5c0d80f344071bc0a1366eb5f19a8014000849013ea8a80080a46e095eacc27ae06c3c0cd14e0c905a2f43215c0e8340201701b2b4010f2c0796942ea185892f1ae04e071cf7a10707a189, 0x6ca195a13e31203db797b26c3a18c80100040484a2a3ea0283f0080268fddd0160f0005e80cd14e0d412900059070192350320b904a2f03a8641a0100b80d95a18916285d4313e1e8f55eb81b1ae4bcb4b1201e00080802, 0x1223886cb001541e84509a1402400504a0a028000026f1409b7b7039802400001012020001092027d5150080260040507e47e0d5dd3d037e0586687804a29d0483246a401de22f0200641621903a2c41741c0681707a217, 0x6910720aa0c35a2ade9ba937605800008202424008024547d46b81381c2f4e790d0160842509246e825062301f8065090ab43220c07bc80d4169dcbd338611ddb06d01e0009491e01e0000400102742e0750273740dc19ac, 0x320b904a2f03a8641a0100b80d95a21750c2c43c0f427c6258b00f0000200080281c04c0480f340239d41fe02cf59de9b5752ef8d51cc6f002400008212404008020270385e9cf9600845b9ae46e5bdf31da12e5d45090b, 0x36803c000083ea8a88080198440004b9c7346b1bd0917060488681381c2f4e79aa34cea1f43f67e8378d8897142179c436c8380781cb6e19a1e0e1a0977224856b4801e058078000dc4680b000202424faa2a19a29c19235, 0x12f8dbbbe46f06a8078004547d4809090110380980901f2c010a371f87691923903242d1da3d46a8310d9184247950b21c55489c360c1540924f512805ea501a98a7381880480001000800809984e71cd1ac6f403dd4be4, 0x104048481381c2f404c0701e76128c1903006d05a3745e2486687843229c1905710c65462809000021151f520242404c0701e76128c1911204e070bd3b4064858eb1808d5062123ca8715506c54039c9c93b63406c00002, 0xb80d8380af0c81e03e2672301f51b2b40d641918a2812402c5e9cf02c2b4b8bb97a2f4cdf07a1ea299df3bd09225474ac90360008480200282517a190340419ab4b02c05800008002de9f34154862840980008431407800, 0x4547d48480119a82517a1903429c1901d0680411a81905c1701b07015e1903c07c4ce4603ea3656885d4310b0d6419088920162c45e81b36a2edeb00d038000808013ea425150cd4128bd0c81a14e0c80e8340208d40c82e, 0xf43d56b138038001151f5212404009cf17a334538320f08d40c82e10c6540aa0912403c09a2f4320680e8340201701b07015e1903e2672301f51b10b0d641908a3145006c0e1b407c2ec460ea82811c3d0a658c06c00101, 0x696614788ad6a4f45e981e042030000f6042084000521ea299658210003d82801e0007d515002012378d89312e30660901e6967609c00c828b583d00c00104a0c8f53b10500f0000028a80481d36a6d01f0bb7ad05098847, 0x45e0750c8340208d40c82e0b80d8380af0c81e03e2672301f55a24a42ea18431952161ac832114628984900b1622f4e781501e04c4f01b08a03006000212024009f50048a90c81a46c8a00e856274c300e00c7ac6c03cc19, 0xa7f8d08373081ec6013b63404c000080120d5cd13d02474c078002028a8fa9090100045e9cf19a1e053a090648d4490190160b8431950193a0ff1be11cee5ce39a1326b08037a1220300022a3ea4240090119a29c19209, 0x18230d502493ba39cf512800c4e54a18a026434058b72de6342d015156d55b006300c0009491302a001151f5212024041010188dc7e1da46442d061e55543051ca4905e73e0e00f06a0651aa124381b1500e72723ac5e88e, 0xc8f9e2c0c02e080da8ed2168bc083d63b48640e8de46e7900a0340f00c858a170600b94305c2740341b2b400c00001001202425151f539e2f4062371f87691923903242c75a3b47a8d50621b230848f2a16438aa91386c, 0x62900180000e1a006000010004010062027d5150092133751f22c6e8851bf3c502ede8da9b42168bc0c3d67c9020ed2190e068844a373c80505783b0441e0191970f897c0580b0000a45600b000008009092027d515009, 0x56885d432354501c0578780f887c58bcc36a231ec0de2625c4018ea01abb82b00c000008031f5454004849013b482c0823719a8d517a190688a1e608c14e85d4307015e1e03e21f5e003001b168381600180000e00c01800, 0x402c03008002405d4a370f03345383205c2191aa0b45e1ac83219068898189a101c1edc29ab364fa9f30d608a6b84499738c089cf013000404010013ea8a805806212024ed23719a29c1902e4168bc0ea190680402e036, 0x220000899d028e700880033a6b1cd0140007d48090900c025150083b482d17a190348dc668a70640741a01005c1701b06b20c1c03c07c43a2bd339180fa8d92521750c84458b8170a4e80b01107b308ce0110007d515109, 0x5c82d1781d4320d00805c06cad0380af4941ac8307c43a99c8c07d42ea185880d23e4e80ab4b11f308b5012342039c29ac01a00001008002055c038134605400006010684d0043a04054001092027691b8780182b409811, 0x960f95f51b235a2846b03702a0009484401c000848012020180480846e1e0568cd14e0c81708601af5a580b73180382f3e57d46c8d68a11ac0dc0680064a15063b3a01c001151f5212404048020100191b87815a33453832, 0x34204dc2b8434603000008734048070004547d4848012027691b8780182b505a2f432068668a70640741a01005c1701b06b20c1c03e21d15e99c8c07d46c2190881136a0345d8c601d2c00a85e0b26419d00d00001804808, 0x568030c086703e034073cc36a231ec0de2625c46a8031d400c0000800c008009a1026e15c21a301c00004002700e040a00d000404849f50128a80580800c008009da46e1e0668a70640b84320b018034250ed1922666100e, 0x83803c188053420dc3db857086c8d18d67526b8449c61804ecd5b9e7d41787113363000c0012946603000109202024030020028a8fa80b3b482d1ba2f0203343c21903a1c05383246a1f01a0af1620b90fa1745017143036, 0x36a6d8d4bd89a8fcdfa96a37a699f3378368030000010040200300370ae10ce9ac346e6cb53a93546adf51b6960eb8028002020180400100402c049093ea8a80190b018825062303c8848f2a1c5541b060aa049239c17835, 0x1c00004002002018da80e01800c0a37a368f92041b21ac6ba6110073408cd33ac022000070059846700280000c0200100101800de63aa36a6d9ec4b09a8eb0b539c028699bd3e43680380000601000800805006685e63aa, 0x46f4509b03b0e7dbc21a35604400005960038000050022dc06000006004868050000200100600202c0180c00ae71cd014022de9d49a601c4001189173c14c018000100040300c00ae700a37a01c00e581ae36c359f29b2, 0x20381582d36d3a0ff2517d4284debf6022de8d5b9c0246d4cfbc8736010d420c740234389c2166fecdd80400001401009006de27439c4a2e7dd82523506ee81b89a086cde40120240027438f6d2730e13bf02400007001, 0x22001151f5202424070050181782e8a74120c91a8590328dc1707810c640c633a028000fa909018404028010ba33509237438818ed2324720643620c4768f4f291855489d500e73d4280c681300000c0280601802004802, 0x809006010e142199d026000090047b0048000020026d409000008008033cc004000020067540440000600a010098147ca044d680400001807008002008018094a2fa5f50a137a0460e3f66f46ecd581236af21e79d3, 0x3ea8a80480e00c0108481501002d04a2f4320683581d06885c082350328dc5383205c17028a690488d8700365681e04319000e16485ba75fe3b4c08755dcd8c3a00800001c43807000044071010bc0540001301c044d2014, 0x140180000100a04407101024008faa2a0120180210902a02d04a2f4320683581d06885c082350328dc5383205c17028a690488d870036568a183c08632001c5890b1da4e8c0aee6681d0030000020140890102400806003, 0x20424ed01400003480a37020000030cd01a00003a1c016000049e50140000420c0120000380640c02000006212405090070008a8fa90102204c01012028038028a74128bd0c8b106885d43008352035ce0063444d281d07, 0x3caaa860a4905e06c0001602e0600c81a0140240390925001c000073e801c0000a010aa805000014424042270340000481942c064000063c8064000102128c80c0000207d40c8170000280a0085400580000b0281b00a000, 0x4720180000700c0300180d02a03da4803000028faa2a18203c0000d2020040296f01a000030130226a403000038018078060000180dc1c0380000880e36c06c000060360180022a3ea404849e419a8491ba063b48c91ca0c, 0x40d8022120500400c0081dc0080000a0480c0021160080000503277402800014025150c300a00003001016014c68010000580381700c0500581a0307a80300000e0348c0070000191d80d0000191e807000040849f5, 0x300203826001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 666115 628384 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1610 90 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 628384 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
