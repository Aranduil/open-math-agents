import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 628384) = true := by decide
private def ptags_0 : List Nat := [0x1000f18b000730630002f0630007634b, 0x5147101401b28b0c00f28b1002e18b, 0x49a71000518710005d671000516710, 0x5207100051c7100049c7100051a710, 0x5e471000564710005e2710005a0710, 0x5ea71000568710005a671000526710, 0x496810005d48100051481000494810, 0x598810005188100049881000516810, 0x51c8100049c8100051a8100049a810, 0x56481000520810004a08100051e810, 0x568810005a681000526810005e4810, 0x5569100059491000554910005ea810, 0x5e29100059c9100059a910005d6910, 0x5a691000526910005e491000564910, 0x596a1000516a10005ea91000568910, 0x5a6a1000526a1000564a100051ea10, 0x526b1000564b10004a0b1000568a10, 0x526c1000564c100051ac1000568b10, 0x568d1000526d1000564d1000568c10, 0x564f1000568e1000526e1000564e10, 0x5270100056501000568f1000526f10, 0x5d461800514618005eb21000569010, 0x45a618004586180041861800456618, 0x5a2618005dc6180051c618003dc618, 0x526618005e461800564618005e2618, 0x514818005ea61800568618005a6618, 0x45a818005188180045881800456818, 0x5a2818004608180045c8180051a818, 0x526818005e481800564818005e2818, 0x554918005ea81800568818005a6818, 0x45c9180045a9180045891800456918, 0x564918005e2918005a291800460918, 0x568918005a691800526918005e4918, 0x55ea1800556a1800516a18005ea918, 0x5eaa1800568a1800526a1800564a18, 0x564b18005e2b18004a0b1800460b18, 0x4dac18005eab1800568b1800526b18, 0x5e2c1800560c180055ac180051ac18, 0x5eac1800568c1800526c1800564c18, 0x568d1800526d1800564d18005e2d18, 0x564e18005e2e1800460e180045ee18, 0x5e2f18005eae1800568e1800526e18, 0x5eaf1800568f1800526f1800564f18, 0x5a70180052701800565018005e3018, 0x4d4520005eb218005eb01800569018, 0x59e520004da5200049a520004d6520, 0x5e452000564520005e2520005a2520, 0x5ea52000568520005a652000526520, 0x458720004567200051472000494720, 0x49c7200045c7200049a7200045a720, 0x5a272000520720004a072000460720, 0x526720005e472000564720005e2720, 0x456920005ea72000568720005a6720, 0x45a92000458920004d692000496920, 0x5a29200049e9200045e9200045c920, 0x526920005e492000564920005e2920, 0x456a20005ea92000568920005a6920, 0x526a2000564a20005a2a2000496a20, 0x5a2b2000460b2000568a20005a6a20, 0x45ac2000568b2000526b2000564b20, 0x5a2c2000460c200051ac20004dac20, 0x5a6c2000526c2000564c20005e2c20, 0x564d20005a2d200045ed2000568c20, 0x45ee2000568d20005a6d2000526d20, 0x5a2e2000460e200059ee200049ee20, 0x568e20005a6e2000526e2000564e20, 0x526f2000564f20005e2f20005a2f20, 0x565020005a302000568f20005a6f20, 0x5eb22000569020005a702000527020, 0x5d662800596628005d462800494628, 0x5da628004da6280059862800558628, 0x5a2628004e06280055e628005dc628, 0x526628005e462800564628005e2628, 0x494828005ea62800568628005a6628, 0x49a82800598828004d882800498828, 0x5a28280049e828004dc828004da828, 0x526828005e482800564828005e2828, 0x5d6a28005ea82800568828005a6828, 0x5e4b2800564b28005e4a2800564a28, 0x5e4d2800564d28005e4c2800564c28, 0x564f2800568e28005e4e2800564e28, 0x514730005eb22800565028005e4f28, 0x5187300051673000456730005d4730, 0x5a27300051c7300051a7300045a730, 0x526730005e473000564730005e2730, 0x516a30005ea73000568730005a6730, 0x520b3000460b3000526a30005a2a30, 0x5a2c30005dac3000526b30005a2b30, 0x568d3000526d30005a2d3000526c30, 0x5a6e3000526e30005a2e30004e0e30, 0x5a303000526f30005a2f3000568e30, 0x596a3800516a38005eb23000527030, 0x5e4a38005a2a38005dea38005d6a38, 0x460b38005eaa3800568a38005a6a38, 0x5e4b38005e2b38005a2b3800520b38, 0x5a2c3800460c38005eab3800568b38, 0x5e2d38005a2d3800568c38005e2c38, 0x59ee3800568d3800526d38005e4d38, 0x5e4e38005e2e38005a2e3800460e38, 0x5e2f38005a2f38005eae3800568e38, 0x5e3038005a3038005eaf3800568f38, 0x456a40005eb23800569038005a7038, 0x5a2a40005d6a4000516a4000496a40, 0x460b40005a6a4000526a40005e4a40, 0x5e4b40005e2b40005a2b40004a0b40, 0x51ac400045ac40005a6b4000526b40, 0x5e4c40005e2c40005a2c4000460c40, 0x5e2d40005a2d40005a6c4000526c40, 0x460e40005a6d4000526d40005e4d40, 0x526e40005e4e40005e2e40005a2e40, 0x5e4f40005e2f40005a2f40005a6e40, 0x5e5040005e3040005a304000526f40, 0x4d6a48005eb240005a704000527040, 0x5e4a48005e2a48005a2a480059ea48, 0x5a2b4800460b48005a6a4800526a48, 0x460c480045ac48005e4b48005e2b48, 0x5a2d480059ed48005e2c48005a2c48, 0x5a6d4800526d48005e4d48005e2d48, 0x5a2f4800526e48005e2e48005a2e48, 0x5e5048005e3048005a3048005e2f48, 0x564b50005e2b50005a2b50005eb248, 0x568b50005a6b5000526b50005e4b50, 0x5e4f5000564f50005a2f50005eab50, 0x5eaf5000568f50005a6f5000526f50, 0x565058005e3058005a3058005eb250, 0x569058005a705800527058005e5058, 0x5e2d60005a2d60005eb258005eb058, 0x5a6d6000526d60005e4d6000564d60, 0x5e3060005a3060005ead6000568d60, 0x5a706000527060005e506000565060, 0x5a2f68005eb260005eb06000569060, 0x526f68005e4f6800564f68005e2f68, 0x5eb268005eaf6800568f68005a6f68, 0x5e4f7000564f70005e2f70005a2f70, 0x5eaf7000568f70005a6f7000526f70, 0x5e507000565070005e3070005a3070, 0x5eb07000569070005a707000527070, 0x8906201005eb280005eb278005eb270, 0xb1062010a9062010990620109106201, 0xa94620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4862010ac462010a446201, 0x89882010b5462010bd062010b506201, 0xa9882010a1882010998820109188201, 0xbcc82010b4882010b9882010b188201, 0x944a2010bd882010b5482010bd08201, 0xb48a2010ac4a2010a44a20109c4a201, 0xb54a2010bd0a2010b50a2010bcca201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xb5242010ace22010a4a220109ca2201, 0xb5083010bcc83010b4883010bda8201, 0x91ca3010bd883010b5483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb50a3010bcca3010b48a3010b9ca301, 0x944e3010bd8a3010b54a3010bd0a301, 0xb48e30109c8e3010ac4e3010a44e301, 0xb54e3010bd0e3010b50e3010bcce301, 0xace23010a4a230109ca23010bd8e301, 0x9a0c4010920c4010bda83010b524301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb54c4010bd0c4010bccc4010b48c401, 0xb4904010a49040109c904010bd8c401, 0xbd104010b5104010bcd04010acd0401, 0xbda84010b5244010bd904010b550401, 0xa24e50109a4e5010924e50108a4e501, 0xa48e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b50e5010bcce5010b48e501, 0xac525010a4525010bd8e5010b54e501, 0xacd25010b4925010a49250109c92501, 0xb5525010bd125010b5125010bcd2501, 0xace25010a4a250109ca25010bd92501, 0x925060108a506010bda85010b524501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xbcd06010acd06010a4906010ac50601, 0xa45260109c52601094526010bd90601, 0xacd26010b49260109c926010ac52601, 0xbd926010b5526010bd126010bcd2601, 0xb5246010ace26010a4a260109ca2601, 0x9a507010925070108a507010bda8601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109450701, 0xbcd07010acd07010b4907010a490701, 0xbd907010b5507010bd107010b510701, 0xb4927010a49270109c927010ac52701, 0xbd127010b5127010bcd27010acd2701, 0xa4a270109ca27010bd927010b552701, 0x9c528010bda87010b5247010ace2701, 0xa49280109c928010ac528010a452801, 0xbd128010bcd28010acd28010b492801, 0xa4a280109ca28010bd928010b552801, 0x9ca29010bda88010b5248010ace2801, 0xbda89010b5249010ace29010a4a2901, 0x82883110728831106a8831106288311, 0x7ac8311072c831106ac8311062c8311, 0x83483110734831107b0831107308311, 0x7314311062ca31106a8a311083c8311, 0x9b9431108b9431109b5431109b14311, 0x9bd831109b5631109b1631107316311, 0x62cc4110728c41106a8c4110628c411, 0x834c41107b0c4110730c41106acc411, 0xbb5441108354411073544110bb14411, 0x73164110bc144110ac144110bb94411, 0xbcd64110bbd64110bb1641107b16411, 0xac1a4110bb9a4110bbd84110bb98411, 0x8c1451108b545110bc1e4110bc1a411, 0x8c1461108b9461108bd651108b16511, 0x83544190b31441908b9661108b16611, 0xbb16419073164190bc144190bb54419, 0xb3964190bb564190b35641907356419, 0xbbd84190b3984190bbd64190b3d6419, 0xbc1a4190b41a4190bb9a4190b39a419, 0x72ce51906ace51906a8e5190bc1e419, 0xbb945190bb545190734e51907b0e519, 0xbbd65190bb565190bb165190bc14519, 0xbc1e5190bb9a5190bbd85190b398519, 0x73547190b31471909b1471907314719, 0xb41471909b9471909b5471908354719, 0x73567190b31671909b1671907316719, 0xb39671909b967190b35671909b56719, 0xb3d87190b3987190b3d671909bd6719, 0x629062109c9e7190b41e7190b41a719, 0x62d0621082906210729062106a90621, 0x731062107ad0621072d062106ad0621, 0x83d0621083506210735062107b10621, 0x73166210b3546210835462107314621, 0xb41a6210b39a6210bbd66210bb56621, 0xbb148210ab14821073148210bc1a621, 0xac148210bb948210835482107354821, 0xbb168210ab1682107b168210bc14821, 0xab968210bb568210ab5682107356821, 0xbc1a8210ac1a8210bb9a8210abd8821, 0xab547290ab147290a4a08210bc1e821, 0xab9a7290ab987290abd67290ab56729, 0x7ad283106ad2831062d283107354929, 0xab54831073548310ab1483108352831, 0x62928390ac1a8310ab568310ac14831, 0x6ad2839062d28390729283906a92839, 0x7b128390731283907ad2839072d2839, 0x7314839083d28390835283907352839, 0xac148390ab54839073548390ab14839, 0x9b568390735683907b1683907316839, 0xab988390abd683909bd68390ab56839, 0x941e8390ac1a8390ab9a83909bd8839, 0x73569390b3169390b3549390b314939, 0x9bd89390b3d693909bd69390b356939, 0xab149410b41a9390b5589390b3d8939, 0xab169410bc149410ac149410ab94941, 0xabd69410ab969410bb569410ab56941, 0xac1a9410bb9a9410ab9a9410abd8941, 0x421020003a1020bc1e9410bc1a941, 0x621020005a102000521020004a102, 0x539020004b902000439020006a102, 0x6c9020005c902000641020005b902, 0x6e102000659020006d10200065102, 0x521820004a182000421820003a182, 0x3b1820006a182000621820005a182, 0x5b182000531820004b18200043182, 0x4b982000439820006b18200063182, 0x5c982000641820005b98200053982, 0x659820006d182000651820006c982, 0x53a020004ba0200043a020006e182, 0x6d2020006ca02000642020005ba02, 0x4bb0200043b020006e20200065a02, 0x6cb02000643020005bb0200053b02, 0x6e30200065b020006d30200065302, 0x654020005cb82000543820004c382, 0x5210a0004a10a0004210a0006e502, 0x3a90a0006a10a0006210a0005a10a, 0x5a90a0005290a0004a90a0004290a, 0x4b90a0004390a0006a90a0006290a, 0x5410a0004c10a0005b90a0005390a, 0x6510a0006c90a0005c90a0006410a, 0x4218a0006e10a0006590a0006d10a, 0x6218a0005a18a0005218a0004a18a, 0x4c18a0005b98a0005398a0006a18a, 0x6518a0006c98a0005c98a0006418a, 0x43a0a0006e18a0006598a0006d18a, 0x4c20a0005ba0a00053a0a0004ba0a, 0x6d20a0006ca0a0006420a0005420a, 0x4ba8a00043a8a0006e20a00065a0a, 0x5428a0004c28a0005ba8a00053a8a, 0x6528a0006ca8a0005ca8a0006428a, 0x4c38a0006e28a00065a8a0006d28a, 0x6e50a0006540a0005cb8a0005438a, 0x6d212000652120006ca1200064212, 0x53a920004ba920006e21200065a12, 0x64292000542920004c2920005ba92, 0x65a920006d292000652920006ca92, 0x5cb92000543920004c3920006e292, 0x5421a0004c21a0006e51200065412, 0x6d21a0006521a0006ca1a0006421a, 0x5431a0004c31a0006e21a00065a1a, 0x6531a0006cb1a0005cb1a0006431a, 0x4c39a0006e31a00065b1a0006d31a, 0x6e51a0006541a0005cb9a0005439a, 0x654220005cba2000543a20004c3a2, 0x53b2a0004bb2a00043b2a0006e522, 0x5cb2a0006432a0004c32a0005bb2a, 0x65b2a0006d32a0006532a0006cb2a, 0x5cbaa000543aa0004c3aa0006e32a, 0x543b20004c3b20006e52a0006542a, 0x40006e532000654320005cbb2, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x11c00000114000000c4000000b4, 0x14c0000013c0000012c00000124, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6b4000006ac0000069c00000684, 0x77c00000774000006c4000006bc, 0x7ac000007a40000079400000784, 0x7f4000007e4000007cc000007bc, 0x894000008340000082c0000080c, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xaec00000adc00000acc00000ac4, 0xbc400000bb400000b0400000af4, 0xbe400000bdc00000bd400000bcc, 0xc2c00000c1c00000c0400000bec, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0400000efc00000ef400000e64, 0xf2c00000f1c00000f1400000f0c, 0xf5400000f4c00000f3c00000f34, 0xf8400000f7c00000f7400000f64, 0xffc00000ff400000fa400000f9c, 0x10240000101c0000101400001004, 0x10440000103c000010340000102c, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10d4000010bc000010b4000010a4, 0x11140000110c00001104000010e4, 0x113c0000112c000011240000111c, 0x11640000115c0000115400001144, 0x118c00001184000011740000116c, 0x1214000011ac0000119c00001194, 0x12340000122c000012240000121c, 0x125c000012540000124c0000123c, 0x1324000012740000126c00001264, 0x13440000133c000013340000132c, 0x136c0000135c000013540000134c, 0x138400001374]
private def c_0_0 : List Nat := [0xac35740055dab7572ad800ab1576ae800870fe6b657e8255bec0d71b0d5cebad77b067f607d87b2a001fb579b06002c0d83b02002be4018020020457c81000237c713db650001e83c90bac980085f0b4f255700155eaad55, 0x4836af800aa755604401ab1656b6002adf5c6b9d75aef60eafc2e81e7f90a453ac27eac0c3e42c008003f586e7a6c0800aa71d23a9e63d10beb080081154eaad5800556aadd5dafd606c3595b0f58d0a1e48a757c0055f, 0x8030d9fa5538fc7f203c51aea7e8f3c74aee00217c2d3e35d400553aaafbe00d59ab600eaf0030015a9f7bef0015ceb7c648c6886320008bb17910d730011d2b7c698e285ab78003da7beb7d6f0012e2372163f51beb7800, 0xb115d61542840f6700020c9710e0f72113f95d60ad9b00154e3a1e4b267ea16c2eb331be1d46841b166cd1ffb340022b9e63cf1e2cd0003da7ba38cb94316640047d92b65ecc00040329251a14b2e0024748d417658003ef, 0x8d0822cd56f8a200906d9a00154e0d45daee88acd00086cfd2a9d55802fbc01d59ab75dd12ca78fb076cb598b3479ebac2d3c9586b1c1cabb19d0c1eb9708665d59b422ff20559c443675104beaee001111f74110dace800, 0xaa755ec99e485d6521d4688c957e28c598af5bcffbef007125024640011d0fd553aaf64cf242eb291a2afc51adf0690c40e3e1192584ae3e9190005538e879217593aae7ea3259a97f190004743f554eabd933c90baca43a, 0xb3c002c941cb3e002a9c518b315d08469876858ffbef8bb07623d9a44b5be5cc1a3d96780040781c81112426ade002a9c74aae7e8f259385d652321ed8d357e28c57adf06a2ea18b352e632000434844f7406b340023a1fa, 0x3f567a1f471b2962ac6da0b451662ba10b3c00232474aa6008fe3ef7f280a02c0c4147d104cbc8172fd0821d89b6850cda20012a654225b42002c7441b40002a9d9e00557e1c4693f87b624d8ab1b63ec859142167e26a19, 0xa82c1182a594b40dea0800b474fe9f8004913b69e800b474f29e000a874f29ed3c00168e74cec00139e74cec9d53a400539a754e8005a39cb69c005a39c9698005a3b49694004c1985690004c09c28a2d18008c954e3a557, 0x1bf6aed6800981306614c398931a645aa19a37ed5dac000a6d6c131b56002d44c098330a61cc498d322d4a840e2a245c8cc5349a0708dc60d6a8000e14be20c708000c254534921b52002604c198530ca80602409a2d4000, 0x5a96d1b2460ee1d931a6d46b6b81b8386116c0005ab99e8a268cd39a93566b9519b2a126d931b5e4805ca89b5e00267a2855aac86e289528541345ae1069f13d0b34be9ac5edaf000b255486517a9f13d25f1676b8000cd, 0x5296d2d72624c68c43bad6522be80c02b4b76d40029499f6ced88834c48c43b8385ac96c0c5b4000ac9378834be9ac5edb300133d140cc1b89a1830831c36c6d90004f89e859db1000a1098a4299e8a0980b9522c0941a94, 0xb716ceda5b74a294c1c251000a51592a917ab22dba6f4be196dc000b62195310770cea0adb800590b34b72c8000a52d9db1106988598674f6b3d410640ec2095b5b60016ad42131b60ab6d9289b6b6d4002b255a909424cf, 0xb6c9554cae928e5553429d0ca54ed8a5245a15adc00024e55d4cdb6000ab5595b2b6caa5641244a2b394416e4a200267aadb6caa5592c82489514a0bd4a2bec9a2be2dc54d2aadd02eba40a9554549a032a51000a5156ccf, 0xec944002594a40e091a4cb7600149294610ab07014751d6e42b2594980aedd00048e91015db90003306e29ab7000267a2860cb20660dc534b20002c899f6d92aa88b7006116db10ca98859a7b4d419091ace590001644cf, 0xc85b9675b50000d92916e4aaa0816db500133d145afb6a944980b9506a4898ac824b6dd31a6b0ca944002cf59a5b964000b6b6bed5ccf45094498db64aaa09642c5b70a52dd5bb0ac8b523db107020d222621c02cd7e27b, 0x467382de000b6aa5267a425120d8a81204b296919a68534a8959081b696e9235bb0caad41502b6056f00025f4d62f6dd80099f6d52103646694840a69b749551b062b6a000168185ad6e8004cf5916d516881b636dd3da88, 0x4660da704dc9aeb20322ce4a85b92aa825100b032ab6105364a9a685ba5540bae99b200159292528a88aaae053d6e45ecd900135e6ccd700136e6e4de9b800128ccf45134669cd49aa4c6dacd79b336e6e4deb7854534881, 0x2dc48d4426a0cb364000361be20516dbd000a116429499e9652d2334a4204b71234c6955412885620b032a5f17a994aa81553ab88a9cde000a114a4cf56536516a634d36ec1b1514a4b20b70655113640028499e206d8a7b, 0x99f7002b23648018ae080045a90831dc000133d140b91996c94d5bf0009652d02ab7c0013d27b0e96f0005ac99e8a2d6cd9172332d929a9b2002d64cf4516b528cd19a73526adbc508a48984d9242b226f5bd4f49ec322ce, 0x549252d9350ac0b148a4417d710000cd1be2f14ddc3000ab957934b7a002d64cf4513657fb00b796fadedc319a2e94dcd900133d7fb00b7d6f2dfdc15757082b2422a24854ddc300133d2da3648c0a815a355221dae1000, 0xa081fc165055041c6db2d8b880027122e9816f6e1dbeb884d2e2ab05364d81b282b8c488932ceb8800116a420c3718005bd9c56fa71a2e981396731345604d9412d6244498cbace9df39e744ee9d53aee28009c56f95924a, 0x45d302e194754892d58299b8b71d255c805806141242b6d720004e245d3012502c02ebe946a985e638066294b900005ea94b702fae380051ca343882d45b714004e245d302df5bdb87710a3aa4496ac02b134b8c8b52124a, 0xac04d6e5ce4ba8fc921564a6bcc0b5cf00005d7627706e2091c5ce00049c932ca5a2951670372a496d29adc02e55579dcd000a656b136b980006f8360fe8b6e58004aab3d41124058952e50009d33a275ceab92002e24e2, 0x5ff38a71a2e981396735c8490ab957ced9d3726e55cbb9a336db5c7508a36e2937497720005cc9c57296c5cdb9f734004e256abe8921374a892c165cf00138ae7dcd17a92d4028d2480b12a5cd001389172ff5b01c6e6a4b, 0xe21d936dcd00015816242504b58abdcd001389174c019b72a71ce59cd730cbcef9dd3a6e4dc5b8eac09b282244499675c50013891728db8a4d925dc500138a71a2e981396732ae55f3b674dc751b7149b24bb940026cdc4, 0x45d30066affb99714cba594b4b700aaf219805923a46031714004e245d30066affb9a9652d5cfb9865d6e0155e43300b24748c062e68005560dd7dafa0e20b136a2b0ed73c004e245d30066dc555692ae6a5b4560dd7dafa, 0x9ceb15425042dd4192950fa1343a8550bb88002e44d9b8938a71a2e981396730cdb9b71557a4ab9e92d2022b2457401b22d48419ee28004b294a7387f4da1d96b2fa32e0dd6e29802b7400002c504b58ab81848573c004e2, 0x55caf89a8624d5720004e245cc01810709817154dad80e29f93c8cc4c69885e06655cabd5f2812dc1885ead14d4a0092dc500037c1b22d0e2a39702e2520342e28009b338a71a2e981396735c45ff722e2a9b4d237c3f871, 0xb8a0013ca63199734004e2b8a965173006041c2605c80568b11b8cc1029e6e40009c48b9803020e1302e2dc81be0dae322d4841c4b70675c4b39311561989e2e28009c48b9803020e13014dad80e29f93c8cc4c69885e066, 0x9b3389175c4600c08384e3981396735c5480a0ae45d04d29e6e68cc1be2f1442d855cabca802d26eb3d4c955248ba92a5ceba20003887f5b1740004e758b720004e245cc0181070981715245c3b9173438a8e5c0b89480d0, 0x4540ad150002ae19d31278199754004e245d30066b006041c271ce59cc9f916a6319974ae9a994f0bb4330dc57d3a6ea1229db74c004e249139d5225224575000197030b753a22b2ac1895f5d3000902e40181b8bb6e9000, 0x9980027122e50818564262458a20599254fa9251502b5f775c004e245cc02e98719c730272ce66041c066a84bab7203fafc48018564290198989162881665553ea2a5f6a5d7482b32e061222ddb8e05d255d60003804128e, 0x9f4555392ef32f364000dc60cb9470038030912670009808a2668009b338a71a2e98130672cc29cd711813000e174466dd30e2a114806159131663cc9995756e407f5f9759345d7ba437165aed24a65d57274b81332674cd, 0x9fb3f05ca314d146e6727d4d48aa6cd1c0fe8a8005109c938e68cd3467352704d59b935a6c4da9b2001482fc454c186e2ad55851d15000520a12884e49c62e4408b35f88ae672ad9b36da67000a2139271aad5964867cacf, 0xa3c37156931242aea90800a2139271d1ba39479692e5a3e55e90ac5a454780008199c1fede4d95ff71000510a37471694d999c002884e49c62e5813004544c438cd19a73666a0819aaab66b4d81b936a6da2a001442724e3, 0x2ce884e49c73f433a820ecc027e4d99f41867cd21001442724e31728aae25215094786e2ad55948893ab15044d915000a21392718b9a37485355221b9471694d9a4200156aac28f488005109c938c5c8b34576e9215c0, 0x59f48400081b893398007f9b3478004cca2139271a2a17433c6faef5e1485310b94d08c5568161a23711f51e2aa55168a2a000b6459a7d4e148438ab9a420028822a4c48b059a7da42a1121077b74b592d9975de9d00b22a, 0x9a73526acd65b2bfd802ba19f6fade5c1b8800266510a3739271a2aa3d711695205b2bfd8051f32f475395bc1668a800510a374868e0710e01f97f5c4001442724e39a334e6ccd416735515a729ac65d77af002e950ab154, 0x144266ce49c734669cd49ab35ae24d9ba2bbd785d3bad7045d2320ac90115862b88001672cd2a9758002594b4056e9800a21336724e39a334e6a4d59ac65c67ad64e48b40a2520c454d2028405b7440051099b39271cd1, 0xb8930689d1ca3b30a8a51f98745690516a2f4628cdd132e33d78a995ac8b40a25aba773d2022bbaeaf89106245e8a8002d057c1803b27e57c000331264cd75c0022db9e0b5812842601c090a6fb9e002882ef5e146ae9dd1, 0x57c9014102d0ac968162e2ba605d78abe00144266ce49c69a45d51b57d71098ad2a40b668f952a3aaea68cd39ad3526aabe001335348ba45ab61420362425b9295c4000a656b12726ea115f00099944266ce49c746e88a2a, 0x533330002ff6016f2df0b346c159215c0242ae95d00045547ad5a9b5b0b64672995ac4dd5f0009994428dccd9c938d152bea3d6ad4dad2a40bfd800baa3f6fa8ecd19a76f26a5c19aaaea6b22a00144266ce49c69a45d22d, 0x4660da70242a3cbfd805bc57c00266914b5534669cd49ab6fd4a4dc9aeb20322ce4a85b95ba55058c08982b217ea64670175bb4780022a2293355f5aab7ea52d8abab564c440a845249ec90ac8260191671234c8ac4670bf, 0x56f4780b82c5bb704004e24949509251e0008a88a2be9c48ba665d0a48bfd80525b7b6fae30bb0ac92d5f0009c538e66ce49cb399525c89d22eeea4ed9980011511457d33e885aa57c0011511499aafad55b1998a6c40a7b, 0x99f442d55cf000452715c14b49205da4b53206067017484b74ab82c56f704004e29c7336724e59cd33117114b822ed572af9da2fee3dc9529410660dcb714156b9350e2a3ae08009c48b88a24b560a642b0ceb8c908abac8, 0x485700a8957590b395b8640588d6ec800172ab06e53a60d762ec000bb14eed55d8000ab2d8dbf107761370b3bb00029da70bb0002ebaef5b96aadf5bf5baa50695d700096666dd35e0bcad50cc02c8cd238b30308daeb800, 0x9a76c66a4d5bb29eede4e0bb42097fadc9b976e6b93050655529ac802c90916036106c22eb8005596c54c8834589b81c0b34b69ec2b076484adcabddb0009eede4e05febe95acdc0ec1926ba364a80b2ed000b622cd1b056, 0x46c0b41624fbb0002d8aff6001d2de2351660b11b5db0016c5390b39b29ed7fb000e9764005cf99b306d54c2a36b9661d1d0c347d425200e37600022a228afae0dcf53375c675d7000a6666dd7bb0a50692f05babcad54d1, 0xa334568c516a2eaf80022a228afae0dcf99b75c5ddd819c99059a4546d306d54c25b330c388615089140001848455d5bddc5ba3480ba4548a0009b02c538914695dc00173e66ad6bb1766dfa9417eac6ed930604a4898877, 0xbb0188b727b4f48ceed06606c209655d80009552da5259cb341b066b568d4ab82a512b70aadd80000602b2694b44c4165c456f75c002ef5e09c26b5d3bac1591b2550c5704005cf99b306d54c2a2346d6cdd198744e8e514, 0x45a3395f4d19a73526adc1b7ea50692dd5e575d7fdbeb781592da360548d43b2b70cc1892a2d02a0af8002be45b73e66cd19a73526adc1b7f75d2da36bb16bca80364836f80b2dcbae0015f5cf99b34669cd49ab706dfa55, 0x17f73130a905020b433255bae0014a0bf563762ec00045b7617fb00bb96f92d856bb00017fb000541d91addc0004c1812920ec4c536dd8000b594cdcf46c9c82b02db7e969492940582fd802b126175c0022a22973e66a45, 0x91515114b9f3355f29917775e60daa9854c972cc3a634be96dd81724c09028357c002e7dd7b54b9666cc198530e99531a5f4b54cab117f731812900e04c537dd8000b594cdcf99a8b668cd39a9356ebdd81736fd58cd6, 0x99b391408ce5ca92c0c056b9a9683f0175ba0b2df2fd5fe1c1150009c538e66ce49cb3988a0bb490abc1b0569da2fee4a944aa3306e1265dca1cabae500138a71ccd9c939673299176921578569da2fee65c950295493281, 0xb8a51ededca5fea04004e29c7336724e59cd3bd321472453b936dc959caf8004e299b38e7222e49051c912694da949681972a01813a2810001989326d4da000f08350309680b8395d89140022a22891516abe9c538d174cc, 0x99891525a8100138a71ccd9c93967322e50890838d245fec0292dbdb7d724a3cee5373bc0a4cc001389171e10c3412828715b055ccba405040d52d017058b755f0009c533671ce445437916a4549690115880502af8cba69, 0x4d29b4a8ace9dc00140ce245c8a86f1e19dd33030d04a0a1c677a4045619e660003c20d52d2520725b97e2820593bc004e245c78525a6706a9681cabe0e2a117e067058a0a770005fec02df2be001389150de3c2a055f242, 0x17aa04004e299a8b86e07e4c775c0002d058bf2e78009c533671ce445c92d2022b9dd72968aca1089fae78609dc001652d150f3892da5459d7301baae55eb245e8654bf73c0025549648ae60004da498a3aafb94000b7127, 0x9cca0466dc3536b61242af9da0d6e4a5b49690115d0424e49ae2d054a8b2ade8711080dd6a27702aa04004e29c7336724e59cc8a86f1e150333116cee06a9692403961173d415d754739d292c42dc4895826724819943261, 0xb5aa8c002a35028a86f4cd1749a4668cfa22bbd782d9ba374c1aa2b10133a6cd19a274628a517a2b459518005028a86f4f79f28f27e8ba4d233467aef5e0b66e9cfc06b3e915a70100a8c0022a1bc786714e345d336724e5, 0x5a36bad7000552b24925c50009bc70db35296b4004ee2dc949670354562003327b9dc001202829de0b677000b568b6664cdb5e546d4284512b4566131172ac9378e1552b24924e100144291812b573300028154738688523, 0xfc98eee800a37335695205fec015f51f06b47515dbc101760001e145b33266db0a494b57fb0057c0d515880b79496d45a9a5ca25660dcb60000f0a2d9993f666cfc9c33e67d4ee5096b898db00016c1592ad4df6b6e2a87, 0xb7930692cc298d312d70005028a86f1e15468b6664cdb6146eec5aebbd346774d39ad3526aaa30008b6664fd99b3f27d51c9f377490aad1724c090283bbc00116ccc9fb3367e2842636ba7d51c9f377556acc2416b8000dc, 0x1bd33d14521b5f761422422637812022b1009ec42066595780004cf06a0612d233bbf780001e11bc20115a6705a0e5412ab59449aef80099f6c01aa334a418eec0004808ac33db000148e922ff600afaec4cd06b32115880, 0xbc13f2f0cfa5460027bd043c3416ec2b93861cd413014676f13d8355788ac332810008a8f08de502a8ed75abbc1786604c1bc530a61a2a0001c430ab9bc400267a28a42336f0800bc130260871984a1261861bc0000f0dab, 0x3c28aa714e39e08ba66cf69c93c6f10619cb3c95cce69ea70c39dc9602a8eec25946e0ad488cc1b8b5ef00000c01f9665d80008a814cedb8d70d518001bc785154f7502a8d170715733bed82810013de7ea3c9f2378f0dab, 0x99e8a268cd39a93566b4c198454490a9bbc0001151e1503782604cf9a28a269cd49ab35a60cc22a24854da8100133d5ca420e60a519cc20002e866a9b982002604c1bc530a91d20a5b3128fd2e98d4766451b980001408de, 0x1036fd19a7b5280d9212472a3784e182852496d1b02b0ecb81472e21a17840024224333d144d19a73526acd62a335d19ce09b96fd4a2d656ec0433a3602699003291506348a82f3bc200123a940576e52680626aac803000, 0xbc600140a2abc338a71cf045d3367b4e49e218672cf29cd3d6e487fbc4ae6ec1c30e6a8d1bad66029652402bb864cd7ea9b1b865d44a742a178400281bc36b260510a361fe8e5e1000a05154cf9a28a269cd49ab35af00df, 0xbcc37c3fa8458b3fcb75d4a0140e80d029fc0027ba2ea0941438ab95b178ef2252bca18ef30005733de8222ea0a9652d2484a5730b72b7058c0d7e07006e8dd7d82bbca0027b8284969549916e55eb38935e4000b595b957, 0xb22d8cf7a0019cb723659c0a0325e34f6b6039d010013dd5ba55051400005e19ee8f27f4c3b496c540a2a1be2053da3306c9096406459c5b95ba550513fc005e19ee8f2824f95028aa71a2e9c93ea82ce50e33f2734fe, 0x47934669cd49aaae4e1ad656e0a52ca5a4669483115246d706dd017982bcd765bf06ea2564aea2ab3fc0022d4642ea7f000454a06f0cf74793fa61da49ff4055ccc23861cc5d4c15aca6d381975020027bd0146694831d01, 0x2c9d6818009ee0a52425226773134dbaa040027ba3c5028a9174d19a73526acfe9fe0d86fa594b48cd29284386b595b9520c57051b27cb7f6e80ba635129a432933262aed4329c5676fae3abc5aa4981baa89fe0027ba2e, 0x1be0027fa8457237e7f8009ee8f27fda498738e7228145470d6b2b7a048b48a0dfb86ab957d034968ac932ce2a4189324ff0013dd1e4e39c88b466d03a3c4900bdce5a2bcd75155a060027bac94a77392ea3a070c2177082, 0x5b173af0de35913dd2ad000309652d299b9e0b09903760692117afbb581c815dbf4f88b120865bce0027baef5e174eeb5002dd784004f7a0654d295ce00005014ad8a060027fcf74788a86fad819a33d77af0ba775a8016e, 0x5c574d3aae00eb6d80016e56e96540a2d45454c0c29926492117dac0e56fd3e2630caa2120acb17e0e14e2e9ba76d8002811be8b67fcf7454b62f1dcebc379cb7157b6c94967299bc815936dac46c9b40022a9fea046fa2d, 0x9ee8f140a2a9feb206f9c356f78cb72694a4b38998299fcab9579241be0027fcf75028a86fa2d4da0d92d2522dcadd2a82cb6d784a9ae2ba605d788df00037e7ba8145a9b41b25a9fe948b72b74aa0b1483035908f2db5cd, 0x4c6a443acff00037cf0a2a1bca0536cef9ee0d52d039594ae4e1a8247938d244e426648ae1a69464aad5801824899d4306617a9867f8009ee5b92aa829de70e778009ee8f1292ce06a955158800cc9eed24c3b9492d36800, 0x57270d414ff4b68ac405b60528b5194fe26692d325ca19e9516508406e9dd750151be0027ba3c4668bed25cc9876d80022a1be7846f2814db3bd5c9c39ee8f01aa5a072c227fcc39fd69122a3310177d3e131174acd808dc, 0x168e944ef0008ba695424789b536800a4750e68a6d00138a71da6b4f399175a5a7550a73ceca7941262d3da7d41a63d3fa13326a050a995506858dfa1d32d14d0fb980d5525c82448f0002814553dd1e0df3c237936cef, 0x50c196f4800b6297ef4800bceb8550ae326d7a0002f25e665ef38002a0481345e1001306e55df00168c6edca00168e60cc10008ce704e000170edc5c800168edc5b800168c5cdc300168e6adb600168e6a52800134669cff, 0x2a0a69165df5297aca8a84262acae3dec1a179d508bf48c0eadd5eb000b5132883bd800179aa21a04c5705eb00096d2c856bd4002efdc8528a0d49150bc24c56bab2544546f45e9b8e34132a971077a0005a3b8f71c005e9, 0xcb6b40022e9ff4a2db4d69af36ef5cdc9c1722efdaf1022cd1b03abdaa25421502636e9515eb0017a9174ffa516da6b15124218d512b402d7b1705ed0001cc14a33bd8002e45dfb5e8b120deb500196d8a5fbd6002e4241, 0xa5015a2c4821d4a85b14bea7c682654ea2f4a8ab25084c6f58005e6a7d4f800bcebc94faa10296eca3a4c53e001174ffa516da6b4d79b7722efdebb5b6b4005ad2a248534dad00098d4a28950854098a9a5656b6ddab5, 0x9b8480982839b8001174ffa516da6b4d79b93826ddc8bbf6bef45adbd691d215c010254490ab4564a8839ded51cb82e381649b370002470576e526dc7bda002d1cfebd6001174ffa516da6b4d79b77a2e45dfbd56b6f5dad, 0xbe14e69d5429a350ed2d3b47930ef5da90e2b06f8800b46372f8000bd1342d44f19e17bc005e89a1696d351b9c7472f5cc30ff302f7000bd134271cf0b4d3c6f680099f346f4000b473cad680045d3fe945b69ad35e6ddc8, 0xa9d53ea7000b47536a6800b4751ea3800b4751aa3000bd1342d2dee9e37be785f1bd730e624c6b8d302645f2be61fc980705454eaa15f4a794fa9fd40a82a0440a5ebe2002d18ccbe8002d18babe6002d18cdbe400141ab8, 0xa6346e88d13a394528cd2fa2b4b68b518a2f44c005a59876a544cc1b95518005e85061c2d2cc39a1512a3547b5352544d4bbe5306f9d4db949a6a7551a9ea0440a5ea880029cd52608c152ca5a06f53c0054ea87542a7000, 0x4a42cc0a5eb9f8002885c15e1702eb51800168e6ccd900168e7d4fa00170c98aada2e002d1cfc9f8002f45a598734141a410e04c134544a8551a89dd1a294540a0164b3458002f15de65e8a800b57742e5263a2800266d32, 0x4f0212a8000b47736a20005dd6aefa4e29c769a8c800a2146e7e5f09b74728c4ffb6d4a27e0009fb3626d5180014ea9ccd652b4eedb4ffa513f4005aba2b4427ecfcb8745d56ab9be64867ccfa9ff366945b6a3065ca9a72, 0x4a8b40308634e08f8005f41a2bbefb8009ef38efb5a6be97d8004e245d69671da6a093146fd0598e1c264a7499532efb000b4b542d34e3987548380605717d4005c39869bc9093150954800307be8ba16b8704fd510cbaed, 0x572b628d1519ad3566a5139a334d518001bf3da66ce39e08ba724f19cb3ca734f5b9372d51ab95b0545518004528f4b706250e8ac695f700168ee4a580008c5345f4bef442d32f05df38c0b5d34b68f82b0172aa552f5a58, 0x454b94992829e45595b2e50009692ccf006ebf6794f20001faf822c9e33c8002915f40ae788004b574c1ba975f44d6780009a6add201321a4a2e698002ac48afbcd19a6001518294ff344004cd1bea05152a39fc0a41b503, 0x9a24895ba8257f40c7112547e9ac0223f0013d4420374f0b52f3815a0600183b083c33d4004d147b3c27a8de9a20012d2599a60dd7d4f50002111585607296a698009c48b89aab055c924a382b4762cc4027e4d61d269aa3, 0xbe138a71da6be8b5edc5a79cc8b98423e1089e122997bce96d25a3bbec9d0159514b0b329ea3f47c002714e3b4d69e735f245d7c1842d65fb78ccbaccbed7611f150bce9d12c5baa7a96d25ae547e8f8000606021c53f147, 0x9c769afa2d70e1466f93080e28b6faa7e47c8fccbad64f02111f8009c538ed35a79cd7c9175a5a7550a73ceca874f2824c5a7b4fa834c7a7f42664d40a1532aa0d0b1bf43a65a294e943c385cc5bc1581a82848578d1f800, 0xa7f42664d40a1532aa0d0b1bf43a65a29a1f7301aab75484891f8009c538ed35f445d695845195af7c83823f57378ca8cc598f326652bfaa0ba0cba781662113ea3f00138a71da6be837efb4cb32e9f53c08457e0027122e, 0x4f81580c4d15c60e43aac45bebec325d3262999549249d800267a5446a192688004f68cd3d0350ca1912aad15a05b95f800b4b4ee61cc1bc5385520009c538d175a6b4b69e7323fbe14eaa14e79d94f2824c5a7b4fa834c7, 0x4d0c1070883b623840023fbe14e69d2a49ff4a2db4dbb877d260db29ae9a06fcecb6220d61abf9a22011b0350728f5620635084c5595c59d80011fdc3be89a2f84dba734e9524ffa516da6bcc1b656aef58e1586afc40236, 0x5420612aa360c438400147264489592d34aa4d86f82d516ae57e0e29dd3b8005399d854ee028405a9551b062a060029cac24a42001aa369d80029ca7a106c1161abf57e0011fdc3be14e69d4db5493fe945b6a317d260cec, 0x5d09d276151b8c96142018a7a96d25ae526c384004e22648a96e28a02a3412528b26c4d8004e29c769afa2d75d17da760004f0bb44227e4fa2cd52000b876ae7e5f49836e14d268a734e870aa4b656bd5fceca077014ecee, 0xb941fea923f0017a2d2cc39a145870dc326d4eaa14fda796a6fa53e4d14fc38540583504389313c29a6d55f226c00070da5be17283fab8aa41c09b0001c338a71a2e47f69ad3df49cc8f2f85b86114656bdf20e0a92f3997, 0x4d6196770004a49fc14cec0017aee00734ff3400027f454ad13f800a733bd36cf39b96b66928a582002f45a59a17b661a3fa4d49145000be37a2685a59864daf78602413f689a314d17451fd14a2a0500b25947e002d28e1, 0x1076aea20859fa0014922e9a17aa775b11661cd1b3025188a82b5be5f2bdc418384593b8002835248ba684ec9dca5131a699f8b3c928654d73b80006246c0b6dd0185220e8712679f93f0002ab59449a7e00059049431a63, 0xbcf40c00077450214713085520e15a00099e8bad8ad61a4adef196e0cea815a0bf0e69b93d92059ab383222800133d140b9260a0d495b71720013d2334f6a4a6e22e9d815814a5546cc094622a5a65483b5bc5f2bdc0a2d6, 0x46ab00002839dc195618835f270d48afd1c73b80028c454be57c80056845148a620ef3b80025e5181cd5a000507371172945244c6772334f53f6f5a47484b209286517334526a5e546ad281a970700dd838b90000580aa78, 0x59eb35642429fb7b0408b35a68d8a902d074b5972000be5306efa699dcb000028345ca4981df2be69a5512b2b62b00aaae053c4d14f000507371170b9be5306f9ddf4d36c6773035c8b009295553c2e400253590b0015074, 0xb573705ca9e262b014a2b2506195342b49dc5546f8b30ee9ee7ea910c8909672282a638973ab61a56f16fa280008ba6e0b953c4c560294564a0d7206556837e770b30ee2167ea914848a1720004dc9885fcee0013705ca9e, 0x53a1580b24c53c001595bb4500026e22e172a7898ab24516c534df25296ec5c80045d3705ca9e262a0d602944508b531a699d93f432acf5913f11400045d3705ca9e262b014a2e4b568a167acd59090a7ecfc450001172e4, 0x4a00005ccdc45c9f13d5b14688a2f95f34d28d0005eb260a512fa28262a114f2654ea2f5589472469493f8560e495528157056b7d140005903414f2f32aa05920a9e000a79290560289557912702c9414f0000c448ca9a55, 0x53c1d441ab54c0001175f29837ceefab24d29413da6059eb0c41305588a049329e4bc20d280009eaab14f0009a2191620824a6c193000099e2141ca364a6001590b3102b0982b040c62091a8374a77a9269245a219677260, 0xc77a935244246ac9268bd5800014a2b55a8ad120a892dc9554402c56ea955280054aac55912354a0005faa502a05af3aa154a0012cdea06a9105ea4d54a48d528000ca555342b4000a509806459eb2033284262ac8934ee, 0x1371172425097a898ac31060e1162c3000c2161ac3000a5131a6c1673b96000045c4c26e2604a8b395b07454ab01212845957a898ac31060e116260000ac94a29e60f3d45fdb55860014a16e4aa0b15bcf51068b131838, 0x99e8d92a8675540016a5c054b7a96a81554a0026e22e58620d7229e262a780029445cc215529e60e2fc938819bc956f585653c00164294564b918429e60e2fc6f881bd698c1b06547aa20b72e4000ac94a083b673b859ae4, 0x5c8491540394a696ef5a7702c051792660013b26829e000a51171309b89813da355801d54f2b55a819544aa5bacb0d4c2e44c00005fa882dc499672e40009ed17252baca146fae75877ac0a277586001550b302699d61800, 0x17eac95280052970031dea05a98c3a8655a8a39208d002cb897915353c000b703956e0b14a27b5817003a865bd40b52083751cb50680165c4bc8a9a77000b2268a9445c949670644f6b014f0750caa39208e05a8beeeb266, 0x1a4b7528800262945235b5056bdd288004c0a51171309b8b2268a662dc9541cab70589dc4129e46615a802a55101955a26a4bcb509180600c002d180600c0002b16e56e0b1528d25d23400aa4454a0016e953026b894c931, 0x45c2e4982344a0a5130006484a12f51319d8ac928a660ac0b52d037072add7d0620eb3b85c8004aa8d8312660008b85c9309b88d1280065084c5592429d97a9302949ff4a2db27b4662082b0294aa8d8425da4a22fd4c952, 0x8ba7fd28b6d3581d25b46c9544206246a9c5670152acbc51a80099e8ba7fd28b6d7066b0b346c9c82b2522a418d5ba8405a8d0004dc45c2e470dc3be97213429a2616fcf0abf5857013303a172002f95f35444c0004dc]
private def c_0_1 : List Nat := [0x534a9edb4d99ad7051aaac28e9a559197028bc52ca5a4a43440aa5024454d4325f4e22fd65a8700a944028004b28b5174ffb7f70e942314de9a1565b6262058a3dc15e2ac4cb8bf5c0a42df25100054d425ba4808ac31250, 0x748d51b27b108344004cf45d70edc4ffa516da6b5f054eab068a7b4661591b2550cc489670d10017c267a2eb86a9d561479ff4a2db5b8b837291a0054d265c0a2725acaf8390d10017c183dca45a0d2faa2e9ff70e945b8, 0xc0b1d29800b4d4ca71a5000168e98a350017c183dca99e8ba7fdc3a516e2db4d61a28b5215b159134529aaa46a9c80baf00268cd295c01a200267a2e9ff4a2db4d616619d19cd956f402eda3500133d175c3b717c1838d1, 0x99e8ba6cdbf1a2002f85ca60e3443fa2d00a0d29252da4b4bd1aa50be96e1742d7b8738ed3ce64b14f529a844c09a4cb8145da9652d2be06e70d8093552e9ac0a8754ec9e04200500051c99a4b57c159300002a29a6a2123, 0x4509a80026f173365175eb485342d8a9200c9c4000b99b88ba7fd28b6d3626d4db9b2386e1df000b7294d0d13c37ad565eab820d92d2524cc9a93493128f711262b702c0b178ae202e9bc005ba2a6a11350003c37283f881, 0x16618898dbb4c6b3c328060009c6f526f1733666e22e46c99859cec524a100322800c00138dea4de2e66ccdc45c8d1352364cd3b14928400c8a11a0004de2e66ccdc45d3fe945b6bd57051a0564a49a934931524a100327c, 0x9ff4a2db5eab8215867a5a4a490ca9ab9b740e67aaca5560e2e2a3400136459a284e434d14000b47485140001733640a8004de2e66ccdc45d3fe945b65289c6f55c14680181d056b569692951532e54c1c8154e4a2542298, 0xa516d959cd79bb37e700b31017ad7b5ea0e57713b800b469d93b0004ed522a4d4b4ec0029cce39cb39a73d4aa989d8002c14d49c4004f745d3fc5c8064de056945b69b136a6ddcab568a2f5a34b829980a2524d4001175f3, 0x57e0015faf35c2bcadf01457e0015f9c35c6a44692bf0017a9802be0ac8dae15dc1a4b8d5f8002a04814d2b5000a15442862dca9544df356800134a9b102a94005f22a2a2543000a4750969545a8e9daa6d4eaa353d174ff, 0x9bf5367054eaa353d5a150240ad49808360cbd2d71e149d782f5a5f0017a94a22e9ff4a2db4d657e1d415db14be904a812053e3413aa652a22f54224e49c00158a4e5644cc1530049c0014a22e9ff4a2db4d6506a48a82bf, 0xa729b4a812056a4c041a4e5e8a7c002a399a37d40a2a2429a4a8d1b9ad4ca6ad319a93fe8e513a5f746968cf2a665eeedde5e27856b2995da4c80b24c4ac4812b000a729b67fd28b6d50959ad2a8a9de6bd474c49f26ea76, 0xa9d546a7a5f53f70efa1305356fc418355e896adf0395ea97c005f4b869a14f800a7350938ad2a8b51d3b54da9d546a7a6d9ff4a2db2b39af3766fce04ee97d312815477ad2ca5653ea1944aa5be697c002714ee9f1692b3, 0x4f29f92f1505a2b31605ea47095c020040000ac0b0385a8b00004d2b4a8fe61cf657e0015a23fb5a8fc004f39e8ad0004e2a21722d45464e20029cd424da97ed2d43986b052f800a729b6a12715a55153bd4746c9f13b54d, 0x9960d914ae10013dc6fcc300a9b56380057f38ed35a79cc9629e804478604c81515081c4d59bbbaeb09318e13a4775e02c30001c0302b85840011e5d0a8975c380605708f0005cabe4386f12d85364cc5e28c4fe1c091a2c, 0x4bc3883f0705faa49461c35fc002d2d0498731682aaf98e2ee64ccb994bf8002825eebec005a3baabdc002e400c1f8388705fcba4004cf9c53de9c87f980b900025fbae98c382915f2a48e1ae200169470dca0fe01563a2d, 0xa0a3854a29b9a0ae5492c80e147931add072bf1558bd268a3a6c000560b228f4f749778d4cde6058348cbadd5ba0027bd04a0b6966187145b75c2b5ba6109681ccd00013de825051c2a52d2cc39c76985faaf5fc51c5daab, 0x9b20027ba524ab41271a2e4da922d35052473403fdca45b75d34818074bb6dd5f452498c384d00013dd29248247411175059c769936a5a4aa3854ddf29b1341412920581c17e26307218ef2cd000169661cf75fc92d58504, 0xa1aae5642aaa036c6688395f80b180abdb7c5ba87cc0000ae5644f75b169a6cce3bd6a2955501b6201a688395f80b15eadb2aead0002e49a569661cc09ec1fd5a4efb5aa29450009ef69a71cc3b4b3fe945b65b0ae6e75c1, 0x4a530ed2a330c77ae7fd28b6cb60a9dc19822e55a2be5680015a2b95913de8222e00cace83dc8a10a4a8550ca1b30116dea9b45b92aabd0ac96919dcf0581c81ba7c53cad0004f74a543e6d0009ee8b959d04a0f4228550c, 0x4a534261da546618ef5ab4074a7962a9e0013427ba5298769519863bd69692aac8b940e8032b757c70c16072606af13e0644fc19565df0106a794f0009a13dd294c3b4a8cc31deb4aaad016abd00c9bc5cdab468ad0004f7, 0x2a404d67a884b2495602ac980002e55f25b0bec005a3214428005a31ea3d4002c557f69a71af700097d5fac3568b140025fb4b31663cc9994b8571071ba01fd422e95f76c17ba6253c2cc1425e4fea04a9ad35680027ba55, 0x4072217babf5863d4855ca9c6386d3293be4bec6fdd05366acdd8bc7429214b2ae26e70d25bd40ac04d47a670581d91d23a00097ee807037cf51ea0004fe9893f2794581d8c7993604f5260084610be1600354b2f5000299, 0x2640012fdf0be8b5edc5239a136d204de26a9255802b264af9800560589752e800b70bfce19325f6ac1470be9bc002f85f45af6e0b71225604d57f9c35f6a126d800602a089a922561340005a3a55300005a3a52a3c0025f, 0x46a9429652b98138ed3ce64b14f6f85b8be8b5d2ea7f264c049a99f492ac0159479a17192e07f00a748f09c84d378df028435936c003085dcaa4a883750897014a5c0017d2f85cabe4bba68000be17d16bdb89bc4c89aab0, 0x4a1306f92fb9dd38d4dda74c1399244ed4b08e80025fbbf38a71da79cd7cae529b5f749292a58a7a4cca38bc4fec017fab051848c9ace7bb0929362624bc0a83a0b34713b8002ff6004d273800a4697e92525a4ca3e96d2f, 0x9c769ad3ce64da1fd15a304b6186f1258bb0ae69ea3b28e2ed4ddf2b8d3d039aff57c0ac0a28c5bd7d11d8004529780a5f44e93d0003019bd378005a321e43c00293528452798003d897d38a3aa494b66dd25a5ea511adca, 0xa5730271da79cc9629edf0be8b5edc4de26aac0a3cd0264b7945a614d61d27e000a4a186e328405a1dd1dade000b9118236456a2a71a6db4c1fd1dd044ab41438dd01c2ae6f92942dc49c5fa7f5577987123b000b911b28a, 0xbd5378e1135056ac05d9479f89843087f5097617725c5493d0cbde7030b4d72a610017c2fa2d70576e09acd04c29a5358740eaa41d32a49e8972f381800ab95308005aca927aaa400148e96d2ea494969328fa5e8d52852c, 0x1a201468800be1728f08d145a0d01b251b4b54a71a48b4d7d2a22edbce65c0c5d31a492c5da3db98488a8ab750870d6e28bb7c344004f3a4749296d25a5d4be9323551e9429652b98138ed3ce64b14f6f84d0b717d2e32d7, 0x97f6951d4f321e9851fcf798731671a6d98f69970cc99948e80023f99f3711f8005828fe71510b916a2a323f000b067b4d247f38ed35a79cc9629e80447854542071baeb0928a6347e000708d1a734e936806a76a7d28800, 0x49aa80005ea056c057f9c35c00596e2f35b8002e98d00ac96c15b0151cbfce1adc0008baf9a9b9ff4a2db234b829980a2334a80012aa5b48c999458404f69e92a0a51141398d8400008ad330664f6a2c004dc4d498400204, 0xbbea5126aa049cc057f9c3508a49471515b8b81208d02a0bcd27000bbea52f5a474856c4a89215401d541950240a8950000bbea51165e1506a19449215b8a8015db949a4d45eab249a00180aff386b81470d05e6a800b5c7, 0x4681cd312ff0eaa80005caa468baf9a9b4669c0098cf2a8a800052349c8ba82507a1142a8650d9b577ef9dca5b6bc53929b4689ed3d2704bc1d841953578b69649542a8001175f353699859a34bd68d00022e9ff4a2db4d6, 0x54576d5f22d0acaec00028386a114f16e5440015052345c97e82507a1142a8650d9b41893127c4e4194a92bb5e0b6577875ba60a148aa000148d1725fa0941e8450aa194366d2835105b944ad1b94b315ca54bd76c545aa0, 0x4500027ba5553c1596422ebd76c40a8634fe1cc1450057aa08030e3450054004f75b0ae6f95a69c730ed2cd9bd6aa9140285b6af4aba280013467ba554f61900aabd5780b00a800a46aed2aa5b46c5baee284386aec00523, 0x4bf41283d08a1543286cda0808a2efabb57ac054896e4857a82b02b4668b0310754f81000052345c8a119a700ac04ef5adb53c0a114000b477654f000a468b92fd04a0f4228550ca1b369502825777292a5ebbb60555c873, 0xa1142a8650d9b4aed5eadb2dc549215c154000291a5f45d3fe945b6080ab66b5c80800026e24e55a00291a2e9ff4a2db25fa0941e8450aa194366d040b90a815dabd5b65b8a9242b82100005f0b877cee52ad54000291a2e, 0xa2169a71ad95b601ad2a8a5dcbb8005524c6bb8000d219cbc16c8007de8125fa22406fd11d4cf45c984204f3b86a813bad246c9f2fa29f5344c2d9083608bd01aa5ab7c0e57aa3a00133d174ffa516d930dc854135a82507, 0x1bea051551ba27472e88cf32ea12ee9c35ac7846f5d86108ad3f08419e00125a48176c6c000122280502b2a35a6a58148bb5088c0a896e0ceb393f0665de0008a22d484a04a896e2ae19ef1ace4ce388930bb54c55c00114, 0x9acadd6b256546a0515269b882e899931b7ec054a289240541262f353a0ac03a9100e0012da5699a37d40da498931867a69174a1098d20990b4a8fd1ba3a33c000df99b692624c650233ed60cd990786708cf00096d2b4cd, 0x4518d8070e48c14fa63166a29198ba0002fc5da9654c65c712d60e40012daa399a37d40a2a9fc95867a3346d3fc400729a8b5a6acd600e65c66a84b7ea51449202a0a694eaf226634ada2469e201c000df99b3fe6a4d5, 0x2f7d2f38cf00099e8181719cb9d7303719e0005f8bb52ca98670395ac334000671749085d0005c819c59a844668bc38a8a4c09b54d87f1740008a157024bbc5d0185ac3886f03a9eac14395f04ce98c338b35949f433012, 0x59419c00114025511409fa19e10c2b2422dc19c900bf19a49d278cf000159722674dc04c692f25cf7d07122c2403819a0385fa0ad80a8e1721c4900005f4b195413524aa0c9000022804aa22815c89692c8ba19a33d33a2c, 0xb473ec3900022898d723055dc2e545071ba01fd422925f8640395e23746f925ab0591361e1885a3c64d4c2a64d005c91935bacb7c0b80017a4d1470850004500954450233d1d8671662e9422424fa0a4332d319cb5871085, 0xa1291a2e9ff4a2db4d62a2a7d1624e524c15822dc1c16e5470670004517706756e3886f4f560a778ee5f04c68b1720170e4af580a4d55b44a7d061b8ca26f50ba056b8c695e702e0005d4f79f22e8001509f14445d000, 0xe29b5425d00fe1857f2c85ba92d580e2a3cbf01601700045291d240ce8b531dea19f38d175a6a4b69ea24e62a29614253d05a2ed2586700170d4fa68462b640b2f119e00291d24502b7aed9c350819d550150505b929067, 0x5ecc18160375ea01c0011400d6943828319e1829ca6d98633c0011400c1c1491bb3561f833ac25f2748ee8df386fa5838e219e00174a2db4a1f8382c2610a497ccc31c54083380099e0180300022805c33a514c6b900328a, 0x46aa0d44a414a0b70a88cf00148d172ada0941e8450aa194366d2bb57ac04b7284484a26f55e91d03f46f3000529682704b07eca86f00033c6e0d93951bc00291d2da849b56952ea8b51d3b54da9d546a7aa300e3792d259, 0x1c037e92b0700a8b8715c354f4887000000f48c7022e9ff722944d6b6c38000007be148e96914a5f71830235570942e45b89c769e73258a7a2ed25ab00ac2f89aabe602a38e18e000045067d23a494b4038dea4b4bee3060, 0x51805c33a920fe33c0b800b460a516a329fc37499ce29c6a5676ce59d33986780047f3dd355a598738ed326db94bed841c31c4bf40b8004072208a01719e380030e1b4ab1d615c60c17c29ca6d9a44d803000a4749003df0, 0x174a156596e512b32e513100038068aed24e000714f51c0002fa5f01a2bb4714f51ba000695e71a20011fcf74d569661ce34db6980b8e1be97c068ad70e005c0023f9ee9aad2cc39c769a62cc799332a65a294da9783807e, 0x45949292d2651f4bd1aa50a594ae604e3b4f3992c53da241ca7d0ba506a15432c0bd571ae52fb5364cc91b005feb452b99e3706c8b395a2c6ecc3900002f48e96d2ea4949697a354a03769328fa594ae605120e53e870127, 0x4bc9e05993400034691d425a5516a3a76a9b53aa8d4f4ee8d93e0ba4f020c5d000a46c197a0e206b6f97a8ba00005e91d2da4949697526a5ea3d1aa50a594ae600dd2621f92f0721a29e059dd74f37c839000a474b69707e, 0x9ff4a2db4ef566b493b9369ae5411b5359baa0d42a41a6d37d605379c0966f5538bd7700145e05ec38c9b00045d3fe945b6a494b6939369ad4cd1ad3049d70edc13600168e9a1360001c80b8d11757c09a1340005506f263, 0x45d41283d08a1543286cda0ac04d785df1bd7012f23000148d17259466af921816070b016a5be5b4c0eef8731bc98d17800a468b927154a0837a83a5e4c742059a3ba1543286cda57770031ad60ac0ea612be45200291a2e, 0xa101ce85284a1818e86a52a1e18c005f3566b48a8121512484000e05582fd592b128e2fc000172688a6fa5f05a44d00013402f48c3922e26c93914d041a541e8450aa194366d22f460955331524e097aef8de45200291a4e, 0x1c093a82507a1142a8650d9b41ceefdca5374546997532ab59392344f69e92f09f0ec228583695b461839800a4693917504a0f4228550ca1b3686f2bb4589797eb01b800aef507300148d175f32429386f5044bc98e83aba, 0x55e2f5ea302b7a0b14051e102001464cb0e09783180044480dfa10800c05e9187245d3fe945b626849c5fdc30c61cea12b35a55166b950a8f375432769be9a54dd4d9c0206a754faa2018000170e44d093d2345c2fee1863, 0x45c2e6efdeb982acc202771c62c0842365ec4d2ed92756a70c142834829640b02b5c0378000811601c86f0001de3b63a8b0001696f910a1ea80e4425fbbf7297dce25373b9619ab377315d0cc73864de64a4b561328318bc, 0xc098d162de056c04c3000a46905432dc30c000580720e4001110037de80dfa0de4848b572175b8ca2a825055682c0390de00088801bef406fd2a98b90802c0841340e638093ab32a0b2d4296e2ea00001befaa77c86f4cf, 0x680003925f32ab16710349980d0005234bf49292d2651f4b697a354a14b295cc09c769e73258a7a656e52fbbe49814d99500097e91d24a4b49947d2da5e8d52852ca57300c329152470d6f2f9bae65400523bd549292986, 0x7de80dfa5531bc0d07a90abe40b03925f32b77ee52fb9c4a6cd59bb7420b49ba4b05800267a2e1737aaefcc10809dc71a365ecc182b25a0580dd7a82c00088801bef406fd2a983499e8b85c975080a24581082681cd5aab3, 0x83563ac6d8a3d92bab9a0497e80e46d96474889fa4cf4c21000302c0680b00055399e8b937dc30802fc581082680d000222006fbd01bf4aa60b2880344c2b48200b02101cc16000a2169a718729a4afef719506800111003, 0x8c87eacf46f8d157e28a160071762f45987515cffc498770750dbefade8960d58eb1b628f64aeae68125fa0391b6591d0060e40d0005538e955e321fab3d1be3455f8a285801c5d8bd1661d4573ff1261dc1d436fbeb7a25, 0x8771790d803409176abcaeae72fd01a227e9236cb23a0580d12fa719a42e416d2432b496f75c69dc0b00025f4e2afd7bce31ea42ae55a61037c97da9b3566edd093705a92c168004be9c66d8e15ef7285c80005954e3a557, 0x5ef316718f521572a63da69937c97dccaba0a6cd59bb7424dce1a4b0c68a85e29649004d33a9905a9f83b0845f004c000700fcbe4168008e87eacf46f8d157e28a167df1661d4573ff126a9c6483b5bd12c1a3d963ac6d8a, 0x587d25845d006812b9cbf44480dfa48db2c04ec758db140183907200097c5ca7102749296834a4b4bd4a235b9494260df25f73ba71a9bb4e982732489da960098004be9c66952432b496f75c69dc0d00025f4e369561abf, 0x45cc2183a2d06d3d57eaeb5aa332df2636021c05f8005ad79efa25a4b2adc9125247a2eca82415a13c4930375302e40029b4d21fc40800aa71d2abc643f567a37c68abf1450b3ef8b30ea2b9ff8930ee0ec5e4375bd12c1a, 0x172ac06f0bf5060dca82faa096fa82b036041c499a32a042e4004e3b4d69e732b7ba89692ca2e5602fc1bafa26a0ad562310fc378004e3b4cb56df0bfb957c9760bf000c054c4e3b4c8bae3a8e0e375c5f8bf00168e71ce4, 0x556925548371bc00291d24a4b4b69752f46a9429328fa594ae604e3b4f3992c53d9a1719300813036e26f5f0be8b5c9adea0561fc029d24d67841b3de0eb6e85ca375ca2fc004e3b4d69e732b7ba89212d25945cb5af3df4, 0x148e96d2ea494969328fa5e8d52852ca5730271da79cc9629ea22406fd2064f3be1342dc5f49bd7196bdea4c067ce102b26aac05d93f9f8204a8a8717ec2154a5c1bcb30e49db3ae9fca19262d8eb5da91517e0027124a, 0x97e80e46d66b2d175113f4b1d636c556faaf694098729e61851fcf798731671a6d98f69970cc999404c004f3a4749296d25a5d4be9323551e9429652b98138ed3ce64b14f45fdf09a137942290b8c54430dbe5b094c1b061, 0x2c85a5c780600133d30a2e54170d3bad246c9f2fa29f5344c2d9083608bd01aa5ab7c0e57a8610011d2a9d9e8d07ea37d5f8a285a3241d44b06801d55802fbeacd5babb592b2c5987515cffc494090ee2f21b0587d258573, 0x3e92f0098008c954e3a5573f567a37c3a8d157e28c598ae858ffc017de00e2ec5e83b63a24c3b40886ec6d8a0587d2064b0ae72fd01a227e965a4459b02733d172610801867990800c3fc58073268acd690e056a5d565ad1, 0x4cc1882b25a57c336f626719c0614b269266100004cf4c28cede0296000b0000619e733d308070582e89b00700133ea12615a5516a3a76a9b53aa8d4f45d3fe945b656735e6ecdf9c01867992756a485432a5058002131f8, 0xe62c2a25e910619499ac952e7845ead61a45494e0730008baf62ba16000267aa55368cc1b07300001c30ccf4c28bae55f32a8a6c6987200133d3086100e93917504a0f4228550ca1b36a799141beaed5eb012dca112102c, 0xa0f4228550ca1b36aefabb57ac04b728950890af502c4cc1882b27c57c90c0b5ec07098c32ac9074b5add1520e6b980b00099e98517007bbe18527504a0f4228550ca1b3695dabd2dc90980a840589982b2be0c49f144cf3, 0x602b8cb72844857a81602b4cc90c2b01600133d3086100e93917504a0f4228550ca1b3680b0725760e15e96e02c00267a610c293917504a0f4228550ca1b36a7fd28b6caed212bd5b7704a903800133d3086100e93917504, 0x2d72aefdf34a8ae54ddeb1a6a796d9c302c00030cf302c380204cf4c201d2722ea0941e8450aa194366d2bb50890980afdbd40b015a664861580b00008133d3086100e93917504a0f4228550ca1b36a7987202caec68abd, 0x4a8ae5145eb45699945db10ee9ed5e3010e8058004cf4c218403a5f49c8ba82507a1142a8650d9b4054b701500018667a6145c01d27504a0f4228550ca1b3680b0152dc01c004cf4c218403a4e45d41283d08a1543286cda, 0x4be93a82507a1142a8650d9b405520282450aeeef80700005667a610c201d2fa4e45d41283d08a1543286cda02caed42242602a46f502c0561891627c0ea0540001599e984308074be93917504a0f4228550ca1b36ae55df, 0x994b86798171be45016ad34c7740389535080b00001500eb3e7bcc34db41282ce3b4d31663cc9994b855a28251172af92fbba070c31a2a05a9893ca7e2aa1d93aaea5f02080b00000f6940a80099e01c0380045c98430807, 0x5805c8a2844841c41c5021c00b0005a3bba0e00001500f3de61a6da0941671da698b31e64cca5c29540b4f302e450162a256e388705d70fe1c57f4d8508bf15812310aabc0b00002a01e7bd04a0b30d36ce3b4d31663cc9, 0x2a4199650845aca649b81600005403cf79869b671da6a09414162b4be4206e82fbb94058b74c598f326652e13864cd488704c49f833062594990421525ac1000001500e058b74f79869b6825059c769a62cc799332970cf3, 0xe0591fac14e2afe71da6b4f3992c53d0088f2e31515081c5710381c37d2fa9e1b740b125922058002d1dd20580000a8079ef41261cc5a0b38d36cc7b4d326652e102c5b8162b4b957c97ddd010210031a2a05ab4d3127e, 0x46a9429652b98138ed3ce64b14f48a5f25f64c44087e18098099a2c4bcac1802ff51939c159354d89b83a0b34701000000705948e96d2e02d4929328fa5e8d52852ca5730271da79cc9629ea5d068a4d4a0bcbe420416800, 0x9bc4d5581471025454202d1ba2ee7e12256f3d6e35ea056aa52e5d806eaf91c81447cba00a00000e0b41652302d4b69752f46a942924f3081718c32830c0541318d15bcb8c2000000e0b67982ca474b697016a4949947d2f, 0x2c0b291d24a5b49a9752f51e8d52852ca5730271da79cc9629e82d080376f85b8be93796b9355602ec914fc56e050029e10280000382ca474b697016a5e8d5280409a14929328fa594ae604e3b4f3992c53dbe17d16bdb8, 0x68a0d491503863457182c00005803d23a5b4ba92525a4ca3e97a354a14b295cc09c769e73258a7b7c2685b8be9378995c65ae4d6f52b005651d2e0810fe014a8a6b3c20d9420755db6e85ca375ca0b0000144fe05800007, 0x5801c025df4913b671a58b4f3980200000e0b2885a657f38c16800a460b01600002c01e9252da4b49a9752f51e8d52852ca5730271da79cc9629e82cbe4bec409330580000381605948e92525a5b4ba97a354a17194a186, 0x316db43100086afcec9861000102cb0600003e42489b61a100000d219cb9c1b80002a05166ace986abd57124068000168040080000b007028056f90049ef30d672cd4dabec4093355eab8920040000b003ac14e201002000, 0x85c1d00002d7ff0ea239ee3030f5b73c52e01cc0002c00e6b43501f63c1c80000705a058163f991d234fe0983024fa28d6f44a29c313c574e078d49a7168c343186572c188005a31e6194005a31e018c0002d2e90ba0d16f, 0x2ae2eea98607f2188300000580100382daa7556ac22d1669cd6f8714851d030bff33e188390731310fa1bc478968707bc886647b805c6878a2a0c81706ea188000040e63dcb0b0d76402de2874292e52b79fc0e6000740c1, 0x9b0a48900e21660dd4c2fc4fb758492df26a0aedca680c01d5fc8409163d8238760c00000222d664c344e07600024877d583f680c3140c0e729251a140ea0007f84c140c38398003f07d25f0620000b40b02c0c81580b828, 0x8d1220f7077000ffe0c596b2e1d800553aab562ca8750000541601600e0b40a004aa71d23200602755cfd5559ef30e62a5259cb355a26d98f326652e15283bc0b8df0682ed25ab00ac10c14124a3c91d1687fba01c574de6, 0x6907b86ac887b0608ed36d1061dc000a614929841800bcf54df7c387f28743f596304208410004171e4410a4104002f3d9641626e3cb7744a636548820010fa1ba160fc0003b002aa61dcfe2027f21dc0043e91d57d09d97, 0x2a2a1038ae21c2008ea9849c769e73258a7a4cedc1c3070b0afa2a4beab5ef3dc603065d3a2e551a2f935c744562414115650e018bea7e0528f6a9c6402755cfd0760ef016060621047f21f43788f23aafa1c31c2687bc68, 0x4271a25a1ee0ee000fe2027f22c00000705a0100b0140588fd60a7157e8f0a8a84386a0838838584b8afa2a4bce559682d721e6f8b6085138000d7962104e1c42800b463ec41000028058168070580103023f5829c55fa3c, 0xc2000f720c8d02fc001923212e05e8000c30fa5aa0443cfbc308009682f50e061b2c26c30800968871130619082f05e8004164f5af0bc0008504f13f6be2e800060aa71d23200602755cfd0020ee2703140c8562c21f55f, 0x8c954c030130ea18160a7157f38ed3ce64b14f6e323c2a2a103883858470d1fae2be8a900c24b27665d3a22b1216e2faad7bceb9414dd32fa9f870933aae18a0642b174184f746f8d02f4ee9bb17ef3a4fc99342650efbc3, 0x5829c61d4683fe85a473ef586304000160280b403804058b0538abf478545420710708fd715f45ae6f8879c3504b09525e72acb40f746f8d06ec5e8bf180000b516c7102fc005a32122f40000400e0b00b02d8e87e83bc51, 0x9a738a6603a00168e7a8dca734e982a454f01dc660770014ed39077001192a9c7400c04c3a860aae7e83bc570c22703b4a418030637cba420184004578a2305084869727fd1321888111e44204417039f81ec18200016007, 0x168c82080000011a430d41612245877000058168070080b11fdc65829c55fa3c2a2a103883858470d715f4548061159974e89f84d899916198005a34fc8b41d0661093d46e3053c2201654ceb9ab10a883a0008ac1d077, 0x5a0a1d25a7e0528f52d5ea8e954df7c40870fe47c0660ee2f245bf609060872b17256468420993168790b1b6792db4cc8a2142e48600c16aa1dc005a3200304005a320630000463952418270a56222640008036a599c2084, 0x86e7f03b8001330744198e6e02840002d05862d0f1b63b527cc21b03aaf044c8000280b41601600e01160a7157e8f0a8a840e338ed3ce64b14f499a3f5c56e0e18385857d1525f55af79ee301832e9d172a8d17c9ad41156, 0xb3501a06c5d43a288000160080b4160078e818160a7157f38ed3ce64b14f6e323c2a2a103883858470d1fae2be8a900c24b27665d3a22b12001af397d4fc38499d538c804cfd5550ef560fda030c50305d4a314061c50c51, 0x4e21c41c5f51c31d2a99843602eaafbcc1ab0e05e2033f90de23b481422504a000b463d05e000360610eabbc174002325538e801809875aae7ea37c3e1442c0fe40c7f27e10520b96722cf6da214400237c579488425d1ee, 0xbcf3c8ab2b600c9683087703b192a9c740261d671da79cc9629e933beab5c0c1974e8b95468be4d68ac485d32fa9f870a3d3f42884a4518af2904f8a1406fbe1c2160ee0004817d02618850c0c30e2840000705a0b002075, 0x17692d58043a3cd04248600007f24648a41604c005538e87ea320060261803a8610ee7ec4e3ef8810e03107e4010322b8b000c0000a02d02c0100382c0c08fd60a71b8cafd1e1515080a438ae2b7070c1c2c25040eafa2a4, 0xc30c5fa1ec8cf2dc3ba1d0c50ac3000083b07112a1994a1dc004b896c8983080002a050168070080b00355385e798013ef870fe5fc07e41680809c3f8181884e4f7987315292ce59aad01a26d98e584af4c9994b854a017, 0xac0a09222d0ff74038ae9bcc611490e21c06bcdf037530750ef5d6784b7cc99354d01800055385e01a3c1e78ea00a159f497c24220bf9412240001fb3f8ffe24a09120002a9c2f004018f342e0c07ecfe43e86f12eaf9e7, 0x13e002af8618d27b44800000d54e178601207984a060001096131f8128002a986084c01a3ac781207d0fbcbb1200000a80702c0101601405a008300901393de61cc54a4b3966ab40689b663cc9994b854a0171be2ed25ab0, 0x7d8fc4ae960330668003d67be170cc00154cf3d7585f0b4f2475ac22890f4288547d86080084b090fb0a200018001006aa71d63c5573c90b84843e8e27f04f9ed870fda04a0c40c2844f80096b2c4fb8a10007f0ff3f6, 0x86e860670008110050f0cd0007a2129f63f12f44f800aa61804fd9319b6061f55f8ce86107c4c0c00003009f3d154e171f186364c010063f804df7c387f10fd0655f8e72e8f38c1b3907e102064323365f40b3ee7fe050cd, 0x1a70ba1f451870184fdc4b3cf0c5fa1ec96e1dd0e8628563540055385d0faaad631a50e2339fb3d912e189e71a60003f55d7df572ac8d200114403553aaa7a2c989f85d58cf8c0e19a879f7c5cab233aadc67aba3440043e, 0x3d90325c9f44332be571f71a40021f0608a201aa9d551a30bcf342e1281d4698d54181f8693ef83b590fda1cacb12e441e78627b25cc840ef598fed678195a0311f41b87dc68800ad32b86e00000d54c300d185e7984a075, 0x3da354005531a31d6ab8068f079e248608b30fa28d551a50e234861ab07ed083ff403016060d3412890fbcbf1a40024dc9a44834c005531a31d6ab8068f079e248608b30fa2887e802fbe2f41d4187ed12bff80106a52a01, 0x3f6812070d23c87b1ffc844163780041a7f489505c1d9107c06900000d54e1f0d18eb1e2ab9e71a4792170d5802fbe0d1fb19d000f80dc4192e4f68dd3ef2ba581f41a200213cb43e8374004690c27b46e00087c1f830c69, 0x1e03cc001f640f10478000aa755472c08ab165472800aa683071c417f282d00c8a80b030ffa0a1a72d4fb8e5000830f3d53aab564fdd5b7e9579024b5142874f68771c6002a9c75aae01a3c1e71a218228a16802fbc01a0c, 0x3e882904cbf9787dd0ec9b8bc8410dcb81ba002173fa3da82e5b4b87fe3306f000aa71d6ab8068f079c304591a31446f4711ca792171ed3de3cd060a11ba7de581f48468110f3ef1ba002a9d55ab0335fb4b14167de464bf]
private def c_0_2 : List Nat := [0x7e8ffd058f39363d108c841ea7b25d0f500025108077816874fc42b1ea00030cb11e8000fb1f797e3cc001e83cd0bc7280085b0b8f30de00034430006aa75563ac788b355cf38dd8711a6ac1fb7e8378f23ffb2c80602c0c, 0xab15647aa0cab70f6af55d40958e07557b2679dffa0b9087b25d0e31c60007a89f3e2812070f50010bcf30944083d61b43d1f61865c0f43ed2fe59a1d8390750d8f50008450d49b3ed2fd0ec1d94a8947d80081d0bcf31e7, 0x7f28590620b8e722879a009361800020443cfbc7d8001ca27c4a0f500038df78dd0c1144035531ea8784f8941c600071c380c1145f7a16aa60186e8de81c7c44a0754190f65a8c143afd07a800aa60186e8de1a218228d55, 0x4a4b3966ab40689b663cc9994b854a0171be2ed25ab00ac0a09222d0ff74038ae9bcc611490e21c06bcdf037530750ef5d6784b7cc99354d0374005613f434400006aa6182288d11ba378728e31ea3ee071f10ea7edf7c38, 0xac8b43f871bcca48701af37c750ef3ed212002a98060c07ea3a8f51a30b8010dd97e7d8fc0e341919c7a2118147b88042b3d640c004b43dd0c6159f12000025acb4abe89a338e3000054038160080b00a02d1393de61cc5, 0x1c2b0afa83a39077df111400154c030603f51d47a8d185c40e075753d21d484cbf2147d90649b1e88448180097f2d4fc1ec8571b4f390a0000540a02d00e0580202c1393de61cc54a4ad01a26d98f326652e152805c5da4b, 0x4092388a4f7987315292cd5680d136cc799332970a941de05c6f8bb496ac02b51e45a1143fae9bcc3881ba6716624d3e873081011f98a621013d879150000b40b0070580111fac14e2afd1e1515081c4e199d37eb881c282, 0x1ea40cfc9151a30c48d42e19a879063ef8b919cfda253d75de53cb84344680055385e1d6061ee4192da5c43841c812263f542e87a0e91a0000540a02d00e010160160c040cfcd5300c7ea3a8f51a30b8f48758188321c1fb, 0x5283bc0b8df17692d58056a3c8b42287f5d3798710374ce2cc49a7d08024c00563aa75547da048710fc8d55d40c7c6adc07ab43765a4af3d6480005537f30fd0591a0004548d4077ea008fe20c870454000603f554c03475, 0xaae3563c43118240c00006aa7554301fa1a31d6170f5ac640cfc91524024eac5593f756e44d5d8ce7b1faa1e4311703000002a050168070080b00b1f985cfbdfc21e7eb6048a3f99ef30e62a5259aad01a26d98f326652e1, 0x81884c80000aa7556ac559ab61800321e22a7eaabc3e24280e069e78f164c3141d9688709100024112cf39210010020c9fc240000035538eb5862e0de838896b1c1d94f57633a183d72ea5c21922a000035530063d63a9fa, 0xaa6306bad55ab1566ad8068ea4546f21eac67c6ae90a8ce80cf64891c6002a9d55ab1566ad80620648a071008eb5848ac31854304fc43d1c680c60800aa7556ac06000c7eaabc3e24357d0186181a79e3c0de1cb64c31100, 0x8bc79e06a033ee1d8f241a44a880674a795d2e50c9030007ea1f553aea180030628f079e0340d43a80cfb8763c87c21741a12033a5249b972842574b03e8188001fa87d64c8020393e18a4f4b44261880044b0ec79c80000, 0x81b2d4f39f98ab0325a20e0c4002a9d55ab1566ad8061835d431003abc3d63a9fa87c356171e43d909a551f40c4002a98c1aea180030e33f50f83121e20764c8041d4068910e4b40c4000608e30c4878fd553aea18003478, 0xd1d47ad55ab1566ad8deac7576338601827b8f38e397114202c0c42e7e22e21d97d2fd139000007b8f3cb88aa8387180081a1d9018c100154eaad58ab356c300060c50ddfad813f4346bac7585c3d6b1d5d8ce7b244a03, 0x1bc3d6b1d5d8ce402bac2f7f8fd5ff1ebb3842a5c45c8368951021a92b5dd01cbe9327d90a40a9487fc8a8002076710f10a00109612207206002a98068ea3d6aad58ab356c6f563abb19eb09003e27ae18cb83dc40000553, 0x1823d6134783e87de5d86200154eaad58ab356c30006abd57c60c5b3ce488001153f50de1f553aae18830006b267923c42e3ce2406ac0681b0660d1f73e0894674a74352ba581f424200031553aab562acd5b0c001a3ad61, 0x7df0e03f1fa1a31d61fbf81ea24c8ad757f9670310007de1f87a8937f10b88a9f1b030c6152163ce7da58c503dc8765a9150003d5f7bf9b2f0320c1f840a79e5f45043a4540006000d54c311153f555e1f121244184f740d, 0x24ea98068ea3d46f0620c1556ac2043f84024fc0e4067c61e8763ce3440055300d1d47a862aab5d449d584087f20709300154ebad610c4180033ef87efe1fbd9c21481a039fe8ab266519f73ff028498000c001aa9862, 0xc4182a9c0681a874800b08304000000200d54c0189f8eb1e2ab9e485d08cfa4bd3ee354fe0d17ed2fd03100000008fe01388281c688000c4180035538eb5846f0f5126345f791a87e7c6189e78a11550e9fe93f01d0f093, 0x44b29c6921a962860f84ae9607d0030007f482e170d29111c4f78d20012ee5e9f422a002a9893aae7e8300067de4022d9e780d0350e9f79772f4fa1000010e1f7d5312755cfd06000d57c801e78a11cd0a900000008499fa, 0x348310939cc348000d205b69c6900012618a718d20001881600757e24c0006000e9c431000a721803000005801d36abf0c0002a9d5500c180310933f555c805583f916e289e780d0360c9f722a3ed0e8c140764cf241a, 0x7d048c0047a9247fc91000417144faa059372c0ffd9a8f4484004758d27e90dc6a234002a9d557df006acd5b00d17c01c768eb1706f563abb1aa33a17200000300070580b40201412618ae80814788b5290340ac51d25881, 0x280b40382c008896289f08796590592124486a571239ef30e62a525680d136cc799332970a9402e3e4840bb4961582384d66a4840002d02c01c1600447eb0538abf478545420713866f0d22e2070a0870ac2bea0e8ee9ce, 0x95c85e1e12647eb06e327157e8f0a8a840e270d71038be8b095227e03049d1592b00179ecb1821367c4bbc306ce22c9380002a0501682c00e0127bcc398ab3966ab44db31cad1672c3326652e15283e4840ea71249800015, 0x98f326652e152805c5da4b0ac8b43f871bcca48701ba37c770ef3ee2420001681600e0b00220b47eb0538abf478545420713866b0d22e2070a0870ac2bea0e8e91ce7c84c0000160080b41600744b14658a043eb23891485, 0x59cb355a0344db31cad4c9994b854a0172103a86f8bb496ac02b04da3c8b42087f5d37999f8e206e99c5988c4fac2c2f05e0000540a02d00e0580202c44b145019f17f4484959ed4350ec912042613de61cc54a4ad01a26d, 0x8ec7dea9ca424279ebac28814812473fc3fe484004a47de00d018068bf1daa9c191835d4f8c2e1bd069fd45e44b1448d1210bc4c2449f02470f25c9ed9612b9029210000540a02d00e010160163e306a175759ef30e62a52, 0x2560000a80702c0101601405a00e009211384267bcc398a949672cd5680d136cc799332970a9402e37c5da4b5601581412445a1fee80715d3798ca2921c4380d79be06ea60ea1debacf096f98326a9a0908007de00d01806, 0x2b3de61a6d98b31e64cca5c29495a03452805c5da4b0ac8b438a9205037c3fde61c40dd66ace5604914c5d65bf6e57e0068ed54cf392baeb06dfe4a62ce6e48316135a3ddc2131000fbe00d538ed17cf3a25aeafd6039fc, 0x5497d41d1d55af79ccb8182689d172afa26c79e000c13e25de170de826f58482143890f9f29a4120002bac2826c0001682c3286fcefbc2268002470068be00df7c76aa64c6000c10bc7c62f0de2640000b0140080b40382c, 0x3f10f09b80042f2e657a1b43f072159ef2640000345f8ed54e3521796e86e0e1e63df0bc9080005a01c1600402cfbc01a0300d1d8fbc01aa64846e9fc2648fd60dc64e2afd1e151308a10389c3360b881c2821c36e2fa2c2, 0x5caa345f1064d6540a90001221107730f2a00027acd3286000168070581880a060126058020810fe0e116a525693b01b28400ac1ef22941c578c1b00000d17df7c01aa64ae069fb2428309943c9696589ba1f97c48400209, 0x530070225d6488b7c771b97044840000400e0b0498e147f789711530003480382c05a058310811261800207f45a0e2f503647e5452c2c25c4a129ea7eb717d0029c30524cca1ad7548a092d5ba17265c2722b2ac9d053287, 0x26200003476aa70be159e72aa00111cbe97e89caa00005a01c3002c1261880b014008400480068bf1d890ca594c54870a942a6949672cd5680d26c1672bcbf8338172104cd25ab04c637d490560504928f5e609e389a1037, 0x1669f4530e707cc2c9888b3cf0c4988000281880b02c1260b4020070c04862f0068be54d5a2fe1c2a500b8df0ce98ef30e206e99c59a7d14c92d66ab0a3c13c840037df006a9d7585e39d8588bb150c6c6da02627f10240e, 0x2d286d0ca219605b8004be97e7d4b48000903dc4d3112c800206c2c3f681200157000050168070c00b0310041260588009000d17c90c5e2a8554f8c761c254d4a25259aad17f06702e42125ab04c637e8f5e609e3881ba67, 0x8be4862f1542aa00df7c018ed54cf89310fe0d91683847e5452c5ea584b894253d4fd6e2fa0053860a4999435aea914125ab742e4cba2b2ac9d0532875caa345f26b2ae79e0d96e3f881207131000418271547f859224c3b, 0x5801c168041024000345f006fbe00c76aa624090c5e2a855498c2d83479e069573f61791fdc62a254d4207f3860e1712825857d01d27e5496e9159278784c90da0c8d2240000d200e0b0168160c42044986000840048006, 0x2a92790a41581d291023fc3fe4c4991522a655c990000280b4160070083854a27157e94966ab45fc3fc7524b5601581f51e658130ab8002a91261d96943686510cb0264002c442e7fc7c49880080cfd0fd92100005830093, 0x409038b700005a01c3002c1261880b0140084000345f8ec54870953528949672cd5680d26c1672bcbf8338172104cd25ab04c637c2b02824947af304f1c4d081ba985f8070225d6488b7c771b870455c00060b427ed01c91, 0x5a01c3002c0c424c0b01400954c70953528949672cd5680d26c1675fc19c0b90826692d582631be39d490560500f89251ebcc13c7132d06ea617e267bac2cc53adf4fac2edc9b811762ac6da035a3dcb0b842de001fe013, 0x717c80090b42484f392baeb0be16c1b26455cb716f0fe0d91683847e5452c5ea584b894253d4fd6e2fa0053860a4999435aea914125ab742e4cb84e4565593a0a650eb95468be20c9acb217091c240001fc409038b8000, 0x80d15a0369b04cd492525fc92c2b28eb725dc0002d008180409512a6a104c899000894aa491264850ba8002567de3c1323f44c8004728b4830990009692790612b0003480382c05a05831081126180020068ed54e00bef, 0x8d485a5aa152eb13d0a4a3132949672cd5680d97f24b5600fa8f04c1c2a50339771d415c2b80024858cb69111fa619c539024a15d3605700018803dea0c88e02b89d61415c00054096ca0c30000281881609305a01c30016, 0xaf57a1246a3d72dcf7d8a84a28ac6da0b1e3cec85917e367d108570007d903d8bb1d104798000280b43109300801c16060aa7556ac42d85f5d4480068ec5b8b83f543d0389b0f33ef1d65fa0786923898c3b4427ecf7c03, 0x9745d4005537ef0b617d757f042a03bf583f080b716e000884b74423c91d21fd9d40d2f8b700087082d0520287e7923b125b3b27895a0c3d686e5c96e0010d627a0124a0006680280e2880055385b0bc03476aab562acd5b, 0x154c2bbf78710beba89000d1d8781f797d2fd138a22dd27205a0c9692c8f796e00001a3b5537ee3c25f4bf44f10a1c42faea5b8bac8b416fd43f2164407d643c4c3de7f49596e00154e17d753fe8060ac9e25757d061ef, 0x7ef108b742426d0290f0a280efd60f98441480905c4f9164ad0eda12ea5bc1b1d52a2a10d81340ae0000a00405a01c4982c2a4384a9a942eeb3966ab41f23b8831672c2579c617500127895a0c4005d495800908fd8f5975, 0x87024229c4f2565b90621580c4ac002163cd2e8f68a144887a064bd3de4c8b700000d14e3b0573cf0c4f34758850e0484077eb08aafa159747b450a0a8187be58132256000168040581804089000d1daa9d7585f0b42bc38, 0x975228f6a0b90a4ac0043800d10a3b0573cf0c4f344125765d00c52418242a9a169747b450a1e30c3c0fb99597c7bd13c2632a000034761e07de5f4b444e654004bb97a89cc300080efd50116f00001a3b0573cf0c4f3475, 0x3ce242a9c2e7f0794f8a0189902d12a09843098aaa1d3780010aa0c80c6640016f00d10a3b45332a804ca800af914a089e632a00003476aa7105fc1e62de000034428711d82b9e71210c4f344125765d00c524185bd0b195, 0x8a713d129c485cfe0f8c0c830815122094192d65e0dd2126f00012b87001a3b0573ce240f31ed8eb2e8f2a1583c71000090870858034424161f8958578ed54cfe9bc3cc7b63ac41974796cba0c81e6f00012b00d10a3b057, 0x1a2945340276c00006885229059bc8f44ae1c4760ae79c4855385cfe0f89c44327250ac06419022ca9d70012ea5c9ec39200254c0440303102a0997d2f10e9c40010e0480068852290587e2571d82b9e7aa685a429bc, 0x2c24c160040282061c09000d10a4520b0fd1d82b9e73ae798f6c7588276ccccba972641131234a4b3966ab40680d97f4d81c292d581332785154a0670504928f28402e98ef18df072a601bdd64ceea85997c4fa9cc321d7, 0x4fa1904db7b6405f012bcf04a0001686200e1800b0930580100a08132089891a5259cb355a03406cbfa6c0e1496ac09993c28aa5033828249479420174c778c6f8395300deeb2677542ccbe27d4e61909180005a18803860, 0xa0e8e73e804a000168620c00584982c00801c0a08100d0e04844291482c3f1d790a48cc84764a4b3966ab40680d97f4d81c292d5813352819c140472494794229202e98d165e31be2a01ca985f80deeb2675be2cc159a6, 0xbe80141d27e5aea90e75ba17265cc13be45692e795d32ac9d0050ab27aad9682e56b2f448f01f760cf48b80a000204168161260b00386000801a2148a41675e42c381201f812a3f2a254d4207f3ba70cd21bb070b89412c2, 0xce0a023d1e50805c7c90e4c778c290df1500e5890374ce2cc4da7d014000690160580b403881028180020621260961c006885229059d790a6404807e47f718331514b054d4253d0fe774e18293486ec1c2e2504969615b8, 0x59aad07c9065fc92d5805608f4799a84f014000034760ae79c4855324b08605a0984c5550e825000050168620c00584982c00820403806885229059d790b0e04807e2472e41280a4a4b355a03406cbfa6c0e1496ac099a94, 0x884804928908ec79e1c195332028ff92baa6378f31f181906104c2984a7dc6e90943a34d054a92445d4158000280b41606000e1884980400d10a4520b3791e8958571211daa980a8ea378f31f1388094a90e12a6a50bba52, 0x4a4ad01b4a983cbf870a4b5281582384d1f24219a94500001a3b0900af0e0b79253ce654cc82b8eb10900d532562a0b71f1392796061ed0fd1450555f14245c0042e3e2796064180fc8250542984a374848a800015cb7806, 0xae5bc480068ec79e1c19533202895c42aa67fc92a010571d45416e22efd90587e2a5268781f72d20ac0020128a82d04a052d308d0eca980c2706e9262445480001405a1800382c1261880220b81906104a052d308c4e21d, 0x3cb030f687e8b282aaf8a11420000347612015e1c44f3ce654cc9e68ea5b815c4e2de02895c42aa6fd90587e28a2a08b9ed246814aa42343b019fa0dd13880093492246000994b02460025ccba24645c001f03df2e854000, 0xb2e0ac484763cf0e0ca9990144aea9c2e817010f89c91e082412a1b97a5565821d1ba865fa10940087a4900a0000ac2b96f25601a215531430ba059f141303050800056240034760ae79e1c1953324ae211e68ea48cf89c9, 0xaa63c0f88a87ed2d1059f70fd2c08b9ed1e0000034760ae028f34758845bc50d97056240f3c3832a666a9c262aa8746e9f7843164129179607b47800004b2e50dca99508941280042e89a544ba4360940000688415cb78a1, 0x5037c7103759ab3892298bacb7c9aa683006aa0340d40600cec98a36aefc158000ae24003476aa70e22112b056284051e68ea3c08b9e50fd1650100a000fd9029fd81245c000068ec15c051e68ea240f3c3832a66495c42, 0x24224015a3fb8c544a9a840fe70c148385c4a09615f41780e96baa41726a8ab2d02c02105080002c050038150080b4164f79869b662cc799332970a945689480b83417692c2b22d0ff798701d1aa7556ac1fb5d21c5492b0, 0xaa755405558ab356e3b0573ce3c1ff9fb81b04e0c0c13ee8390a55e30d26e55cb794884091800aa601a3b0de85d554055580ae79c908901507bd0ac691e0000408160c001c168040c424c0a02caa75540555800d1d82b9e7, 0x7c6a9d55015562acd5b00d1d82b9e712079a3a9e51aa7f22ca01b2d0ecfda121831aaaf126000286a9d55015562acd5b00d1d82b9e7878ffc91c31800798f79708d35789180014201a3b0573ceffc919f12460000343c, 0x3ce48448126b144aeaf13284b1aab1209ac7639f95963cb635119fb0567da0b23f2a254e5da125081fd02c833866741c2e23d8a09615f400b21c1d2d73907f0dabe18a276815800abd5809900024287460c293f6826cb12b, 0x3ef0346a800aa755405558ab356c034760ae79c908903e20ae27c183f7659049263cd1d4f28d53f882a2cc5197e7dd0e8d3abd2b1084ab05600095c2524c0004081612601c16804058180f8d53aaa02aac559ab601a3b057, 0xabd2b6134693de2840012314354eaa80aab001a3b0573ce0ae001fc41503815800aa75540555800d1d82b9e7242240158d543b09d02bfa81a7ec15800aa601a3b0de85d55405558ab356c2b9e7abd08e34a053dafea559fb, 0x47e15c000930c54f41580000d1daa9d5512015cf380aab0486acd5b0562846a9f11e11a8ccd5e9688740500005754eaa80aab001a3b0573ce484484262aa8746a800056286a9d55015562acd5b00d1d82b9e7863000f3170, 0x88b47800002c4cc5080000e0b0388900000ac480a1056000508d51e0284000609d63c0000f01aa000508d51e02840002c12601c168045683c0000601a53a06a80005a28450800b473a8508000ae0d0480000ae15c0002c, 0x2a40009182c1c2548000d528a5140002d102544a2800008a10a1800056240508f0242498959324fc4ac000d52644c800007058b08990000c450c958000ae4989300024601c020609b0498000362460003009300975c90800, 0xae76ced800028b34ed8000ae5dceb8000ae710e200002c24ef21c400024d581bc000011491a600018849a4b3320002b990320000020072461817f19000015cba975000050312522ea000160172dc000022942aa0002b952, 0x8a116a2c2158bf1782f23fb8c544a9a840fe70c148385c4a09615f40749f9525ba1725d8c6987456280458a66d0178005533e30b8050068e42a05400000d1aa349ef40c002a9d55ab0654ca8000ae7b0f6000028b38f6000, 0xbe80141d27e5aea90e75ba17265cc698745692d3a0a014c50572b5a51a4fc5f4094d67d4453682e22e9b83d993e2385410f6a8238005a31b02a0000160c00b00382d00820431093aa75d4ca80a00d1d8f8c2e1bc8185420c, 0x4a4b355a03406cbfa6c0e1496ac099a940ce1581404da3ca100b9081fe98ef184c1be0e59b83713a99d898b314c9f41c8001a4058038621260b4160810c0010f2a3fb8c5452c1535094f43f9c30524ccd20385c4a09615b8, 0x7d60a0004a49468506900001401a3b5538e07246f08e00154eba995014832282157de4001cc2e3cb16cfe55f87c0e40001405a188300161260b04080400e4000345faa617a1340caea654054763cd1e22c45e3cb0691288e, 0x47f718a89535081fce1829070b89412c2be80e96baa4172360ab2d1050000411af2c43606c000b466d48216670c3600001405a01c4986202c0104082c0c09495a03406cbfa6c0e14964cd4a028508a4af19b535e380ec9d4, 0x52805c7c8bb21692c2b0470a0cd83f80043a0a10f21696a0e8000060151ca328250700000300a87b1c9090d23f7109f7c76aa6379fb4758f1138fea1b813194faa1d96a85aaf828052000160930c4010168070c005840828, 0x1bd0263a9f507200225d963ca4522287f072002a985e84d032ba9950140181cc7287a239090d23f6fbe2116f0520e10e83a16157c3f4b53ca4521fc6d0fe0a4000150280b40382c0093de61cc54a4ad01a26d98f326652e1, 0x4a4ad01a0365fd36070a4b2664f14a1770ac140871116741081333e74a4bc130000530e2a9d7532a7ec0300a89565a1ec6a0bd09a060b042884c6ec2b3dd2da428399632fd0383a00002a258068940a6355530bd09a3b039, 0xc02814c38aa75d4ca9fb89565900c3687b1aa1347693a426159ee96d2c5072073ed2163ac7889c604f291a81317c1418b04c544a9a843b4748db1ab77e0980001405a1800382c1261880201600d1d8fb4690151e23ac6a, 0xaea654051fb87b0d81d0260c27b81b42b4388762f8260008450d49206c00014c38aa75d4ca9fb0bd0980502640912c1b46796f2d8f29ed85c098005530bd09814c3840801a3540c41c0e41b0001020b4020600580e82f40c, 0x5201a2116f4028248bc0b3ca79a3a87f0000b4c1842000180ea03a0000b0d783900001a3b02900017aa9d7532a0280347681909814c388d4098690c14251a65b88e1bc38d131e58b70f85802600001814c6a87154c2f426, 0x4028264e8dc00154eba99504c0a4050062ea640cc8562a4554b707f3f70da1ec4ab2c83100a098d502cf344e8ea37234a1b3ca5a4f688e43b2da119f521c14c281101ba23800004674374005538bf074f488e00009aa9d75, 0x1a60004097420000016881024048000571c638c001235f838c000044c637c000570ce19c0006005801c021230ce19c00026aa75d41480a00c23a3c1e61b9108b7a0141302c47000aa75d4ca826014018fdc4b895658fe20a, 0xc4aca194511d13ea9d7532a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa842103904c1781480a0ce37d338b34fa191398e302449a3c1e61bc578d293a200ed9d411c23714469a243ed2fe12909, 0x11d54eba9952a4554b71753206641a8e206e698de1c43ae76cf61245303416f9355421087003a072178148671be99c59a7d0c89ccf30de84a401e399f8524108491478445c0002d326450000603bc4240002c37c4100002b, 0x33ced08e1338467d50f9102a3008b88b616c000023a42e20000b1a12a20009594328a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa8470104212451e11330016221712f000204be11b0004aca1945, 0x22e0001698a1a6000158d300c4aca194511d13ea9d7532a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa84210e00740e41305e0ce37d338b34fa191398e30244988bc753ca4f08d96925eea5e695a, 0x34c6f0e21d73b67b0922981a0b7c9aaa11c00e41d04211d13c5b223b424722f41c3cc2380012b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d5508e01a645c8dbc1238000301d9236000161b5, 0x8791cacba158910d22fa032a85a4000060151686945004d1daa9c553ca37a0140943f17c92c3b4251aa392152a20000300a8b417aa9d7532b16e1f0b016c002a9d7532a0981480625650ca29522aa5b8ba9903320d471037, 0x8ce838b480000c02a2d0d28ed54c6f0268d51a50902600154c034761bd0baaad7532b566ad80a8b434a280260bd578609694251c21da15b2e4962f1772a880c130002e87ea3a4753cc5dc0047689479cba00000c02a2d450, 0x9ec4c538000ae238470001274784700001401aa9d7532a23a2d0b62a316c1307f04c0000321341b1a8a8800aa75d4050068b42d8134422df65c5b0002a20180545aaa75d4cad55ab356c131e5ac65a6af55d04c0000346a, 0x30c5a4bba158e52e9091690000180545a1a40a6352128d32b0fb1770000180545a1a485a3521244d2dcb480000c02a2d12b286514a91550ce37cc816e2ea6641a8e206e99c59a7d1a4280ed9bc11c1307fc5f44a29e53108, 0x1a0b7c9aaa11c0544bb8a71a645c8da158711a8fe21290f65e2517c314601df8a70000b4c0180000180e898a0000b0d517c0005a4133ef14e7f1fa8a70000180545a1a51ca5d2122ee0000300a8b434a2802680f03853a1e, 0x3ae76cf61245303416f93554229c010421c00e81c82601401a1c1fb3f90da25bf523917d12ca694a468ab9510005a45380214e000b48060151686945025650ca29522aa5b8ba9903320d47103734c6f0e21d73b67b092298, 0x7202a1e8383f6471f796900029c0512b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d5508e00040e41d0422a28321e8383f6471f79510004aca19452a4554b71753206641a8e206e698de1c4, 0x1c00180502614e54603c0e19a0e41d0422d28321c46a3f70d88e45f0068950e17094d2961f11a2ae00c0012b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d5508a704c54603c0e19a1087003a, 0x2a4554b71753206641a8e206e698de1c43ae76cf61245303416f935542380130a7234ef0a880005a5e88d000058688538000c07301300025650ca29522aa5b8ba9903320d47103734c6f0e21d73b67b0922981a0b7c9aaa1, 0x894f41f9bab03e7ac9f32025f114559e83f51c4d08000564aca19452a4554b71753206641a8e206e49a46d9627ceacc9800102630c60001020b4c097a00001c4c098000186429690000d90d4a594e894ab8000064aca1945, 0x36a6d80058cb166d400588b126bc0002b25650ca29522aa5b8ba9903320d47103724c82c9f3ab3440001592b286514c81992ea140f61db2a4554338df2dc0d4710374ce2cd3e8641c66f0471c43ae4914c0d05be0a8930f9, 0x3325d4281ec3b6548aa8671be5b81a8e206e99c59a7d0c838cde08e38875c922981a0b7c15049402c80e8c1d3d67504442d1d0105848880010ba0b9f13a8000db57cb20744001b6ad4732c79b60006dab558e398000d7d53, 0x80f144f49a10000ad0b92b286514a91550ce37df78982f45b8859903325d4281d73b67b0de1241c4a606803506e99c59a7d0c89cc2b1c424c630a13d2326684d1445111128fd0431da764c9800008cccec80025650ca2990, 0x286514a91550ce37df7898b2c82c7cbf01107ae028880004aca19452a4554338df7de260019753885b8c819906a3881b9d73b67b0de1245303416f9a642f29cdc9938a301cd09e3b2d0747c9e911113cc98007e70d6c09fc, 0x78ce9ddc98827c714e53dc91b1146b81f0863b5980430001806b8d700168c6b8d7001620d11e645200097c1a3cc689140003d64be0d1e83448180043a866868ef000111129f99eb25f068f41a2110002a99afb166880012b, 0x876587c84962210c0002b94c4aca1945320664ed9bc11c22027975388548aa96e06a3881b9d73d84914c0d05be69a529b920cfbcbd43d3bc19c6fa671669f43227326aa84718e024d129033fb7fe67d14229ade4e8803c5, 0x25650ca2975388548aa96e3206641a8e206e75ced9ec3784914c0d05be69a534a52ce418dcb841100025c06196cfbc9594328a548aa8671be640b71753320d4710374ce2cd3e9db378238eb96913064e534a520c220278a6, 0x1f2124b09ad136c499388842f29cdc80e066320833d24027460241d1d410445b0901c001c23110ba0cc0012b286514a91d72aa76cf6190378490712981a019c6f96e2ea6641a8374ce2cd3e8644e68b07000e066f0407000, 0x26aa847005d190401dc8c80000b4b9900000180e30c80000b0ce05d0007ac979e83df1c63b9fa0660009594328a548aa96e216640cc9750a075ced9ec378490712981a019c6f83506e99c59a7d0c89cce22df1c6238d3596, 0x85e4009d58b1de1144930f086002c458a2740009594328a5d4e21522aa5b8c819906a3881b9d73b67b0de1245303416f8e333c5687437e2000009594328a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df, 0xc641e3800320003ef3f70f49594328a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa84210e00740e4018671be99c59a7d11c55e5b06197010c0744a066ffdf9a1794d294b390609e298dc8c8, 0x91c4aca19453b6640de08e2ea6642b1522aa5ba0ec2f110868f74a57fe8947c84d20a1249f04d0000119a93e0004aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7c71cb69705a50b9611ee6b444088, 0x843801d03987a10cfe44b1901344413e96c1865c00e0671280700096d2e0b480e01c0010d2113dd00c9f00091d12c9594328a548aa8671be640b71753320d4710374ce2cd3ec003e27a44612f7f5128750f6136d0c44000, 0x3c410c0012b286514a91a60725547003a2dc5d4c819906a3881b9bc38875ced9ec248a60682df26aa84211517de7ee1b00e01c001f79fb25650ca29522aa5b8ba9903320d47103734c6f0e21d73b67b0922981a0b7c9aaa1, 0x15c0a81500005016807058054024f79869b662cc799332970a52568a500b83417692c2b22d0e2a4923b7c6420800a8000c032064000b463506400000e1803c87900154ebe56a08610c000433f6fd21b1e208600203450]
private def c_0_3 : List Nat := [0x3ae76cf61bc248a60682df1c669a463f99026b80bcb696e7bc871bd7f0e687b820001205fcc8c25650ca2975388548aa96e3206641a8e206e75ced9ec3784914c0d05be38c471eb1984be16c801d4104cf15a2c23dc0a817, 0x3206f047175332158a91552dc75cf690c6630b6bac2f07a39c5d83d000011948bb00000c6407925650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fb684840a66980d00012b286514ba9c42a4554b71903320d471037, 0x5a5ec6a00086c10c0192b286514a91550ce37cc816e2ea6641a8e206e99c59a7d3b66f0470791900801a46506010245bf89003d82383d4160c0001753206642b1522aa5b81ecb60c32e02810b1a80f40000466c350001db, 0x378490a91551c4a6047175332158183bc1a830e3c17304052c04baf07a3e42484764857c04800008cc8238002a4554b71903325d645bf890082c7b04707a0f4000572e65cc001237cc5cc0002d18630c005a318630c00081, 0x156c400e80025650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fa76cde08e07a1000e80025650ca29522aa388719db3206f0471750380763b81c0000580e01c0000b003869040000a8c3608600c9594328a76cf6190, 0x388548aa96e3206641a8e206e75ced9ec3784914c0d05be38cd348c7f32040b9ae96d2dcb59bd2187bdfc1611eee140b80025650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fa76cde08e3ae0764081796d2dc86052, 0x6000ca91d72aa11e3921143300e269ed1dc4eac58470004aca19452a4554338df3205b8ba99906a3881ba671669f4ed9bc11c1485583d7f03e42489b62411c001ed3df0bc1e8002a4554b70ef1db1dc1800025650ca2975, 0x3206641a8e206e6f0e21d73b67b0922981a0b7c9aaa1084544018671be99c59a7d11c0388e04386c7ec048200380740b8308cb6848404f14c11e400f909226d888090004aca19452a475caaa1b970430238470004aca1945, 0x9682b239cb53e60240012b286514c81522aa5b8ba99906a3881ba670ce37d130ac972d34870ac0007e25fcbe44e1a4004788ee7e8238008cb1c81281d0015bab68170015aab600e0004aca19452a46981c9551c00e8b7175, 0xb0030c0003aafc1080057cafa0e80000325650ca29522aa5b8ba9903320d47103734c6f0e21d73b67b0922981a0b7c9aaa10ce37d338b34fa3801c83a08454404a0c87a7eeb53ef01c4700bd71ae55d09981d06011c34892, 0xce37cc816e2ea6641a8e206e99c59a7d3b66f0470ea08222d8616b000186be22696e8401ec112be0002157f8107c901c4b2960002157f803020f920343b0d899800af903ec38f600010abfc0819a7cd024371da002bfd82, 0x3206f0471992a45565141242257e5a1130aa670ce0000063b65f92b286514a91550ce37cc816e2ea6641a8e206e99c59a7d9682c4b593a32762c9b99c001622c51887f1562aad8bb1864c0058e7f06200012b286514a9155, 0x4283f20757537a844afcb4226154e287e0000119c9c500000c9594328a5d4e21522aa5b8c819906a3881b9d73b67b0de1245303416f8e393715c8896d3827dac593a1d0678ad37f37a000018091db2fc30d7c25650ca29db, 0x68e08010000008e7ce3000b463ac7580025650ca29522aa388719db3206f047175332158b89c504e52c0000714628c00009af800c210c3b0c3d876c0125650ca29db3206f047175332158a91552dc1fa1f0612972fcce04a, 0x3940023c43687a8450a8611e91bcfb1bd0004aca19452a4554338df013006be00308430ec30f6429144518ed81d5d4ba990332128b70fcafe1f84c4083880d4710373ae76cf61bc248a60682df34c6f4d994b1d6194601c6, 0x1582b00012b286514a91550ce37cc816e2ea6641a8e206e99c59a7d03a0c0491f81592d0560008747d87a4b142c8180012b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d5508e01a645c8dbbf, 0x34c6f0e21d73b67b0922981a0b7c9aaa1006468538e004c34c8b91b77a8a00012b286514a91551c0698be18a7766f4000090063b499cbf0412882157f0fc5ea0092b286514a91551c069a3c1bd2f8629001ca8cc81908c73, 0x2aa3805602634c29cb71753206641a8e206e6f0e21d73b67b0922981a0b7c9aaa12346f47693397e082be0c3b0c3da00cb54546723ea164171464220f45e002d08252a92d11500025650ca29522aa5b8ba9903320d471037, 0x94410abf87e2f4845180f43392da5c46f1987da3899c0004aca19452a4554b71753206641a8e206e698de1c43ae76cf61245303416f9355426e8c7bca4600001698f31e000161ba374000018090855fc3f17a25650ca2952, 0x313146549853fcf4e469544131f4c4800102614c280005a624c48001020b4c598b0000b0d49a90004aca19452a4554b71753206641a8e206e698de1c43ae76cf61245303416f93554200c5611a14e026be0ed2672fc10412, 0x77af2c6c87c018318c2b4f2961946c80000e1803e07c0001806c8d900168c6c8d900000c7693397f5f0210c3b0c3da00c0825650ca29523ae554ed9ec3206f0920e2530340338df2dc5d4cc83506e99c59a7d0c89cce218b, 0x388614ff3cd91b1e44908703e08ec5b656304e80401f0000581182300001c1606e0dc000018ed2672febe0421876187b57f8030209594328a548eb9553b67b0c81bc2483894c0d00ce37cb71753320d41ba671669f432273, 0x8246cc5602614e468dea287e88bd0899c3526246c86e03f038b9d75118760e99e76caf6a3788703e0004097210e001b680325650ca29523ae554ed9ec3206f0920e2530340338df2dc5d4cc83506e99c59a7d0c89cc7188e, 0x1c40dcd31bc38875ced9ec248a60682df26aa84c01bd040000018091da4ce5fd7c08430ec30f6aff0060412b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d550a670ce37c7007e2f4260104a2, 0x136eba3e918b4242027b5864c4743500005a5fc6200005a2b056000b46310560006da1e8353bb11e0000382c0d41a8000070c01e83d00000e23c438000586d03f00000607c6a0090855fc9594328a548aa96e2ea640cc835, 0x6a3881ba671669f4ed9bc11d6848404f14cc443d00025650ca29db3d8640de1242a4554712980060242157f03e350338df10e23cb71753320d41b9a638875c682df26aa84c017a91c5304700b8fc2b1338b34fa4983d06a, 0x85f0b6ba8e71765cc0000325650ca29522aa19c6f81f10e350048ed2672febe1ec3b6640b71753320d4710374ce2cd3e8643ae6f0922981a0475b9a073ce4d8b90007e30ccf391d0004aca19452a4554338df3205b8ba999, 0xce37cb71753320d41ba671669f432273388eb8bf878818f210a07481cdf02c0580004aca1945320548aa96e2ea6641a8e206e99c338df1181e0c487800015cc498900048df1989000180e817f0005d4c81990ac548aa96e, 0x11c8b09308f3002b0bd0c47e92380594c0d41ea3ea092e44b8dc3586c32a09e118046c741e3182e667c2c07825479e2180b000058948780015f0018421876187b0edaff0209594328a548eb9553b67b0c81bc2483894c0d0, 0x8fc261a78f10ca3dcb8c8d3fc0f00002d04608c005a318e08c0002b0130220087e0dc4aca19452a45547000304c19c6f81f10e3507693397e10abfd7c2dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d5508e3, 0x3320d4710373ae76cf61bc248a60682df1c61b83f00b04662e549b80795d60f80b000026be00308430ec30f61db5fe0412b286514ba9c42a4554b71903320d4710373ae76cf61bc248a60682df0ce37cd311d3cf134d9a00, 0x6e99c59a7d0c89cce22df1c68b0701a624d0be16d7526d0401f0e781c444e09b3078500c28582a21b81907a00018849b3b0dc0000b1280b0000023990780009594328a548aa8e0006098103f4013006be4082ea710b7190, 0xd41f0350008035f09594328a76cf6190378490a91551c4a60eb8233161fa548fd29f0448008f000011d107e0000ac018091da4ce5fd7c08430ec30f625650ca29523ae554ed9ec3206f0920e2530340338df2dc5d4cc835, 0x97f5f0210c3b0c3da009260d528a4dc4d443686544a98f71f4a118b14681cfeb588864f0350000f402c9594328a548aa8e00060981001f1a8026009753885b8c819906a3881b9d73b67b0de1245303416f9a636623c6cbbd, 0xaf810861d861ec4aca19452a475caa9db3d8640de1241c4a60680671be5b8ba99906a0dd338b34fa191399c45be6990a185945048d99e979a23c0002b25650ca29522aa38001826040fd03d1e70ce37c0f8871a802476933, 0x1876187b40125650ca29523ae554ed9ec3206f0920e2530340338df2dc5d4cc83506e99c59a7d0c89cce22df1c0698130207e802c3d19f0d4850c288f945048d9bcb04662c620e71d44bc05800008e5c6200000607c6a009, 0x28a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa84c00671be07c438d4af830ec30f64ce2cd3e8644e64990a14030b28a091b34007a0c9c111fa58dc09182bcd5db70950460000181f1a8026be042, 0x8430ec30f6afe4aca19452a4554b71753206641a8e206e698de1c43ae76cf61245303416f93554202e1b17c3000801a4653f411cfc02381d5d4f4c0c856fccfec3941d2d1181ee97002c0002b006080640090855fc95943, 0x6011c2019f61c7e0d299312cdb8ad20076b26cb68340004aca19452a4554338df3205b8ba99906a3881ba671669f4ed9bc11c75c461f13d24be328e80836848404f14cc2c118000586801000000607c6a0091da4ce5fd7c, 0x119b86a000026be00308430ec30f625650ca2975320664251522aa5b87e57f06a3881b9a6378710eb9db3d84914c0d05be4d55080b14f0d8c0408040070338df03e21c6a0ed2672fd338b34fa1907181211d195f9c21, 0x28a5d4c8199094548aa96e1f95fc1a8e206e698de1c43ae76cf61245303416f93554202c53c363005f0338df03e21c6a0ed2672fe00a671669f4470560696848404f4462998986a856280c599f822db474096654f1404034, 0x1be5b8ba99906a0dd338b34fa1913998524c5000e01f10e3509988eb4242027a2a14cc3d08830874ea45a8340004aca19452a46980180b14e07c04d7c08430ec30f6aea08e0921406808c00009af800c210c3b0c3d895943, 0x428616514123660d2328473f07a1e992f0201a81f0e70f402c0000465e1e80002d0d41a8005a31921a80002b25650ca295234c00c058a786c026be0421876187b0ed0470390a4a240075caa9db3d8640de1241c4a6068067, 0x3f0114f440e8226147e963238f2c1902064aedcae02300000c048ed2672febe0421876187b40825650ca29523ae554ed9ec3206f0920e2530340338df2dc5d4cc83506e99c59a7d0c89cce22df11c158d300b14e08011c0e, 0xd444de98300004aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7cd30099446cebe41280202d1411726aa846980303e3507693397e10861d861ed020338df4ce2cd3e8644e60484722c1c00c0239e9, 0x8ee0d07519a0780d00002b25650ca2926af800c210c3b0c3d876c0e28104a514082a4554b719033275cba9ec3b64be0883e1ce3f4b186e64a1607583c068000018ed2672fe0412b286514a91552dc5d4c819906a3881b9c4, 0x72c2ddd486e27008c0002b0124aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7cd34a23670200182303e351e682006100405a2803838033a2c2380cabe41208430ec30f61da38c9340e280ea49e118, 0x3d86f0922981a0b7c719113825c4180000464aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7cd30099446cebe41201600c0f8d48030207188e0ce8b070126238f34190200600d2ba9f125e3a82099e, 0x8430ec30f681075caa9db3d8640de1241c4a60680671be5b8ba99906a0dd338b34fa191399c45be38e5141236608c060c630a0c20714b26c7c46012f1d4679ca80c0004aca19452ea710a91552dc640cc8351c40dceb9db, 0x2dc3f20080b4506988b8671be07c4393397f020c81753320d4710374ce2cd3e9c43ae76cf61bc248a60682df1c6238758c022244e4d9b373ae540e19f33c1ce159d40380009594328a548d300980202c8b8031da4ce5fd7c, 0x135f0018ed08430ec30f6018852075752664aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7c719a633e67a1592f3e20c00001625808c00009af800c768421876187b00c42903aba92b286514a9155, 0x4290389594328a5d4c8199094548aa96e1f90047000b2366988b8351c40dcde1c43ae76cf61245303416f93554234c99cbf1c62382b12603852ce2823366154080279365b41837f064459dd3c80dc0b80800010252419000, 0x1645c0f8872672fe041ec3b6070a59631d6301c33490fc17c0e0000063b49594328a5d4e21522aa5b8c819906a3881b9d73b67b0de1245303416f8e39412887e214936444e0971038000158030123b6be0421876187b00c, 0x4ce2cd3e8644e61d2008e001646cd3117388b7c9aaa11a75fd163ba7880bcc03ff0160000612b286514a91550ce37cc816e2ea6641a8e206e99c59a7d0135f0018ed08430ec30f642903aba9d70203a2088a00943f0d3401, 0xaea040740b425e0701186e0160640480002c0640c800056026be00308430ec30f625650ca29753206640604a2a475cde0ed42903aba8101680701186e2aa3a0c9c111c438cd42012dc4bc739db3d84914c0d00ce37c1a837, 0x96e8390bd878040400001001956c060000195aabe55902000006553aac03000553aa80300000baf961405800af802c05800aa75f46180b0000ac0192b286514c81bc332548eb9552ea026be042187618768f60188502540e, 0x40764612c26b3e88c0d00025650ca29522aa388719db3206f047175032068978190000249594328a548aa8671be640b71753320d4710374ce2cd3e9db378238690a00983fd8501c00109a0600b39874406597abcfce56a12, 0x3ae76cf61bc248a60682df1c6fbdfb8f735a428b0c1f840418dc16770807c005880064e8da98825e0249594328a5d4e21522aa5b8c819906a3881b9d73b67b0de1245303416f9a6aea7c4cfc1882d0343b597266fe5f9d8f, 0x36567e0ac0320c6e0b39fc7f83dcb0b8404e000161a705c002c412b286514ba9c42a4554b71903320d4710373ae76cf61bc248a60682df1c7046081b204e002c40032746d4c412b286514ba9c42a4554b71903320d471037, 0x2c2e10250007f90420a813078000a91d72aa7b0ed9631fae181a000b1106df8c1f2140c8005888236401800004f6200193a36a6209594328a5d4e21522aa5b8c819906a3881b9d73b67b0de1245303416f8e3b1e0bac8591, 0xb104e8da9880350c4cf81fb1e09c1803209567ec88ed8210a89b1631fa444b69c170e0680012b286514ba9c42a4554b71903320d4710373ae76cf61bc248a60682df1c6418dc1670680f0d684a094000a91d72aa7b0ed8f7, 0x4e0009594328a548aa8e21c65d4e216e3206641a8373ae76cf61bc248a60682df034678049a6af95a82185d81a48111203850618138000064aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7c719a6, 0x3d86f0922981a0b7c0d19e85b0bc738671be99c59a7d0d00643208e0547fcb18fd7eeff0bd098632d98231486440c00012b286514a91551c438cba9c42dc640cc83506e75ced9ec3784914c0d05be068cf1cc04efc6019ff, 0x6e75ced9ec3784914c0d05be068cf0671be99c59a7d0d00643208e0550be168e70610420a83c09417c7b961634da8231486420c00008105a6102f80000e2742500025650ca29522aa388719753885b8c819906a0dceb9db, 0x85f0b4180e7868668f404689f16ad091a450f365322580f0042f8300004aca19452a4554338df3205b8ba99906a3881ba671669f47181a0d0064ed9bc11c3fc5004c6141180012b286514a91551c438cba9c42dc640cc835, 0x3467813c2d85e39c230300ce37d338b34fa1a00c86411c0aa0dc0383e62c519631fadad8e14809e091913d201a0340012b286514a91551c438cba9c42dc640cc83506e75ced9ec3784914c0d05be068cf0090066989aaa1, 0x3ae76cf61bc248a60682df034678338df4ce2cd3e8680321904702785f0b4180e708c034831b82ce0d20841509417db514864613c07bd201a0009594328a548aa8e21c65d4e216e3206641a8373ae76cf61bc248a60682df, 0x168c7206a0000b0cc0300004aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7c7190637059d1103481409c003f18067fc1200036d5f0e8d9101e0009594328a548aa8e21c65d4e216e3206641a837, 0x60414928921de114f40407f60340012b286514a91d72aa388719753885b8c819906a0dced9ec3784914c0d05be068cf00daea10c049a60bb034e60244450287e96337200c181a20ce0481a39d2d01a877b8b08ced8ac030, 0xce37d338b34fa1a00c86411c0a80686d0446c98d00d0004aca19452a4554710e32ea710b71903320d41b9d73b67b0de1245303416f81a33c024338df4ce2cd3e88e34c036ba9a20867300785d81a09111027815648ffca6, 0x3b67b0de1245303416f81a33c034e8c2d85e39eba8091a40640188e0ac3b49993693d2fc888550f40c000016042084003160dc1281380025650ca29522aa388719753885b8c819906a0dceb9db3d86f0922981a0b7c0d19e, 0x1a516a2c1e808c0009594328a548aa8e21c65d4e216e3206641a8373ae76cf61bc248a60682df034678069d185e024690671be99c59a7d11d27a4e1130aa2c4b58340004aca19452a4554710e32ea710b71903320d41b9d7, 0x3b67b0de1245303416f99e3a30bc231f285a39eba8190ac1aa5e2270a64403d06a0004aca19452a4554710e32ea710b71903320d41b9d73b67b0de1245303416f81a33c034e8c2f0ce37d338b34fa238898551625ac35000, 0xd0678069d11a529251c2f85a500c285804e0841804a6ac5201a0463e5090e106a7a60443686e23e03400062126cf0370000ae1b4368000c4d003680006800c0481a01a4aca19452a4554710e32ea710b71903320d41b9d7, 0x1be5b8ba99906a0dd338b34fa191399c47a654408b9619432e5e019000180540110000ac0480325650ca29523ae554ed9ec3206f0920e2530340338df2dc5d4cc83506e99c59a7d0c89ccd31c45be4d5508e34584980c81a, 0x3ae76cf61245303416f935542600de8300008a11141b04e0000492b286514a91550ce37cc816e2ea6641a8e206e99c59a7d3b66f04749392a13c531086160680040801a4aca19452a475caa9db3d8640de1241c4a6068067, 0x248a60682df34c708338df4ce2cd3e88b1d5020068090064d5508e03a32925184609417c130a72347dc0c8216140691422204efbe1995a3f80c0170636f9238b08190004aca19452a4554b71753206641a8e206e698de1c4, 0x1c40dceb9db3d86f0922981a0b7c719b22c63f5be8210000249594328a548aa8671be640b71753320d4710374ce2cd3e9db37823a4ada109e2988430b0340025e92b286514ba9c42a4554b71903320d4710373ae76cf61bc, 0x6e99c59a7d1163aa5e9ec3b6190d31bc38875c922981a0b7c9aaa103206911027806090109cc29106eba8d383edac518190000249594328a7b0ed95a043134f31f708f1681380001a4aca19452ea710a91552dc640cc835, 0x336209793a84a7c4739b5b167d8c4207866886cfc04b2363e4648a1f2125058bb0320000492b286514a91550ce37cc816e2ea6641a8e206e99c59a7d1d422c0e49e0320640012b286514a91550ce37cc816e2ea6641a8e2, 0xb1f169fc84c1fe0f873b2b08c000ed990378238cc9750aa14e5e034000548aa96e2264425e0270000249594328a76cc81bc11c664ba8100320f82092f0320000481097b0200192b286514ed990378238ba9990ac548aa96e, 0x4aca19452a4554230ea3b6640de08e3321040c96e2ea0d4710374ce158338df2d61e859053000066040090064aca19453b6640de08e2a4554b71992eb6209793a84a6d6c59130aa7e0c420986a88e0e59f809686c8a28, 0xd400004c4f8b487d1441a0d0000d100c3d157a1e4ac3de1600012b286514c81522aa5b8ba99906a3881ba6703219c6f8b34fa1181a0272d62c65e0533e276cde08e0823a84581c12e815f821f89e7a0fa4441f212584849, 0x91a0540001603c0780004925650ca281906809c299f108c5aca91550ce37cc816e2ea6641a8e206e99c59a7d1163a8ed9bc11c104f63090d50b4ad06d642168370000064aca19452a4554338dfad4688f18983d10fa1e1f0, 0x3d07a4fa04704c29c8d2287df0681821f686684f3d99b291ad0c0150001b82492b2865140c83404e14cf88462d6548aa8ea3b6640de08e332104068671be5b8ba8351c40dd338b34fa38cf606a85a5683685a6f80543581e, 0x4fa22c0e1ec2b4054d11d14527a010c5602a0000a84925650ca29902a4554b71753320d4710374ce064338df1669f42303404e5ac58cbc0a67c4ed9bc11c1047508b03806a0400334c710eb9ec248a60682df26aa8470068, 0x3e22c65e0490b10b43415a02a7a02382614e469143ef83435c5606343eeecd0ca705c630dcbcb6fa17c0f0150000b40f01e00060ca74a403c0009594328a76cc81bc11c664230412a4554750671be5b8ba8351c40dd338b3, 0x3320d4710373784914c0d05be38e5e4bb2da705bf81a0004aca194503209c1a046810034019523ae554ed9ec3206f0920e2530340338df2dc5d4cc83506e99c59a7d0c89ccd31c45be4d55088e1c01047508b0380682996b, 0x286514a91a600629caa8e004c5b8ba9903320d471037378710eb9db3d84914c0d05be4d55091a7f20c03b1e77e61180c8e33e887e30c6021059cdc10003c0009594328a76c231ec2b4548aa9d71d00641380d2ea710b7190, 0x378710ed9ec248a60682df26aa84470674583820ec4f1a4132cb8ffb2d22d95849314600043b83940be0302f0000b0248490006b8d548a0920000a9a285e0680c8093e807902c4486565d0fc0503c000238153450bc0492b, 0x96e7b4278000124aca19452a4554338df3205b8ba99906a3881ba671669f4ed9bc11c3485004cb2e3fe1a04f210299898490000640a9a285e0690281e08c4aca19452a4554eb8e804e0d0068092dc5d4c819906a3881b9a6, 0x920001581e02a68a1781a25650ca29db08c7b0ad1522aa75c740198100240196e2ea640cc8351c40dcd31bc3884914c0d05be4d55092640a0bd0fc320930622d1e723515810ca494617c279407536509e02f00083d06cb6, 0x8c75e178e83b67b0ad00903206913bf303d0f02482104e0d0019902dc5d4cc8351c40dd338b34fa190de1245303404743e1a821db88530983fd093149662c4298008ac14c2c000831168f385300129251c4e09e88d0dcb3, 0x1021068619587b41780002a4aca194503209c1a046810024ed990378238ba9990ac548eb9553d868a178e82b40691381e05efce1e049042160260ff38a14d0981e0006880a82f7f3020fe05f25650ca29522aa19c6f84a, 0xa44386e83b0010209594328a548aa8671be1280c81a44e1180f1e63ae3a00a827068024019ec3b6640b71753320d4710374ce2cd3e8641c66f0471c4248a60682df0541606904c1fecad8a03b162c7c4382f9671bcf682f, 0x3ae554f60e82b40691382f9480842c04c1fe7140d0000320691384603c7989594328a76cf615a2a4554eb8e802a09c1a4080120bc108d29470162d04f43e0ee59a23b432991402f00076cc81bc11c5d4cc8562a4554f6c6e, 0x1401307fd976290f058a129580680056a01200c9594328a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa847002614e468f10300ec0bc0001525650ca281904e0d0230093b6640de08e2ea6642b152, 0x3782380f199034114a91551de5b8ba8351c40dd338671be2cd3e89202b0bce61d10801cdfdc143fe0bc0001525650ca281904e0d0049522aa19c6f9902dc5d4cc8351c40dd338b34fa76cde08e0350bce61d101957817c5a, 0x240002301e05e7989594328a76cf615a3206f047199034114a91551de5b8ba8351c40dd338671be2cd3e8920327e00a80d0c838ce21d7248a60682df05404ab51cc0181003955e7652b0b09ed8740480012b286514ed990, 0x370df8068000320680f1f89787d02302f3cd1822601225650ca29db3d8568a91553ae3a1138693206f04719908a3bcb717506a3881ba670ce37c59a7d124056040093db2ce5604f9490383982183126cf722239325a0d216, 0x34078fc4bc3e889e0400943f1300900d96213e5249b04203400019034078fc4bc3e8118179e643f1809594328a76cf615a2a4554eb8e80d209c069753885b8c819906a3881b9bc248a60682df1c6698e12226ff684b2908, 0x240340480393e878f9c5102a000068090067c90ec500240000492b286514a91550ce37cc816e2ea6641a8e206e99c59a7d3b66f04701503c068490ef08a036028d20e60340012b286514ed8463d80bcad1522aa75c74019, 0x2dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d55080323429c70026374078c7bbe042000301dc03c0000492b286514a91550ce37cc816e2ea6641a8e206e99c59a7d2202c5a981a00003401a1e3e70dc0c800, 0x89f2551406908e0a80000925650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fafce028d21403fecb9cc85f0740901542880a4c81997e06813a1242721c0d00001204a06cb43dd2e010a158a009c0012b286514a9155, 0xb164e8208ea1160701d80025650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fa0d0490340000246912b286514a91550ce37cc816e2ea6641a8e206e99c59a7d3b66f0470451de1cc1a00040565e4382f00004804c9e, 0x2410a158a01180004044f2fc200000124aca19452a4554338df3205b8ba99906a3881ba671669f4898b16a61000001a01200c9594328a548aa8671be640b71753320d4710374ce2cd3e9db378238692124260be1a834, 0x93210013cb408d2e024a1a087142bac2d04c29c8d03e1ce0704593a03e6d418188b30054000091a400c9594328a548aa8671be640b71753320d4710374ce2cd3ec03048840e604985a6d41f0e72740704584900163a40049, 0x3ae76cf61245303416f9355423822802614e4681801f04e002cc5968fa07c0001a01200c9594328a548aa96e2ea640cc8351c40dcd31bc38875ced9ec248a60682df26aa84338df4ce2cd3e8e0024054150d21403fd0a03b, 0x31460101cb44352e0dd01e31ef001500005409c0aca70130f50d4b04452786903486a496cb02a0000d02383400009c0aca701a00cf94b404286a5c02a000055f78090064aca19452a4554b71753206641a8e206e698de1c4, 0x6e99c59a7d34d278690a01fe0ee4f83e3e6811a9c5b1d6194539c60980b817000008e702600000e2b41f00004e05653bef01a4aca19452a4554b71753206641a8e206e698de1c43ae76cf61245303416f9355423801517c, 0x67c90184c4450f50d4b11e87c106c0e05c0001381594efbe0081a01a00c1502e3e480c2622287a86a588f43e08360702a00080d021f23e712c26000054055f7c0101a0240192b286514a91550ce37cc816e2ea6641a8e2, 0x4e64982f9fc07713c34d81b164e829c2d83479c2c18c758f482d12d933150fa03b0000aca005a0000aca1058000790f41ef3d71b02980005c0a82783b89e1a4238520000340480393f16cf984f00009c0aca77df0040d00d, 0xa40985391a0600ee5249f07c89d024be91c154899252d61a49d58b05c0000482e81a00c291e20544aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7c0aca734c09cdcbef802068338df4ce2cd3e864, 0x340340192b286514ed990378238a91550ce37ccc83e44e8125f48e0aa44c9b96bb164e81d800054055f781a01a0240192b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d05be4d55088e0ce37c7002e, 0x378710eb9db3d84914c0d05be4d5508e004c29c8d03004c0001702a02afbe0081a01200c9594328a548aa8671be640b71753320d4710374ce2cd3e9db3782381dc9f97e7f02a913163238b593727562c1d80005c0a80abef, 0x2afbc1d8260341a6278d21ff004338df094850204990340000d00325650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fa76cde08eb1611c9d44f0823a84581c0340000192b286514a91552dc5d4c819906a3881b9a6, 0x340000680325650ca29522aa5b8ba9903320d47103734c6f0e21d73b67b0922981a0b7c9aaa11c0055f7ca704e0b80d1f22084248a20387a86a5c1ba03c63de1815000055f783b04c0682781a0004aca19452a45540482a, 0x8b7248439b21fa070b88271d6d280e0000c001c3d82700015c0e01c00048df681c000034019f2024fbd01c3d25650ca29522aa5b8ba9903320d47103734c6f0e21d73b67b0922981a0b7c9aaa122838084904374078c7bc3, 0x67c8093ef4070f404c502660550d4a544a070fe44b7ea78e0d84d3dc2200e00002a04a52a25006035f784c25650ca29522aa380849a62087c8998092ea710b71903320d4710373ae76cf61bc248a60682df1c619c6fca4, 0x5be38c338df1c069a5acb108c6e80f1c12230040d01c0940a817353034002d18fa05c000038600fa0a80000474a07000057034068001237dc0680001501a024019f2025141f784c0340725c0f496c8890bca50240000d00d]
private def c_0_4 : List Nat := [0x1a00e5c01e1da7cc1820d87c118fe3ef03c0000904f01a00c769f341b1cc18000970048278098a12fc0d20d802856394b408e7e00f0000252fc0680925650ca2975388548aa96e3206641a8e206e75ced9ec3784914c0d0, 0x94a0ec769f30328123c46fad43b86f1d93d61145845a032000308120124aca19452ea710a91552dc640cc8351c40dceb9db3d86f0922981a0b7c7188e0ad2fc7a1112da7046e85593c3487fa1491e6c8b1b870760000904f, 0x1c66980c83008c6ea00bef94a7f106a2590b0dcf9cbf96281ce091190e07087019000048278090612d5132138db2be4f45a3e80c00001209e054068090064aca19453b6640de08e2ea6642b1522aa5b8eb86196c85c2810b, 0x676cde08e0ac75c769f38f10fa379fc1dd5a8ec8de08a7ae2d0b00600000f01209e0340183008d005f7a0d3f806a1f1f30380000904f02a0340192b286514ba9c42a4554b71903320d4710373ae76cf61bc248a60682df, 0x5be4d55088e0ac3822804f03c064dc81c0c32d90b8502160c25f8f4442446535921ba34c8d80f0ab2786903442884a0102f3d7129fc97c314601df8190000789594328a548aa96e0392d8859903325d42806102413c06809, 0x2a0264f81a0c2085068258028a00d0000252fc04c9f0320549594328a548aa96e320664ba81a9632d90b8502160ed10da194c8a00d0000240540492b286514a91552dc5d4c819906a3881b9a6378710eb9db3d84914c0d0, 0x240540c81a9700865a22a2a88a2533ef43e09a5f488b2c8240c80002a0340181a3e607a288fb4390f80d0000060340d1f31da0240940d0327880a81c87d1bcfe1e77df0be16a283d68aa5b04603c00030a0d0380000c812, 0x81a03401c017de834fe43e3e72d4f521a3dd06c1080002405410cb4454551144a67de87c134be9116590481e0000480a80925650ca29522aa19c6f9902dc5d4cc8351c40dd338b34fb684aa10814d278690a01fed440d000, 0x43e8265f01e0000640481281a7b8019e245086a0d8350000780c809025036280304347b81a49e8b411c3481e000064048d2092092179cc068002394b408e1a4180000240240f45009e0850ac7296811c3481e00006404812, 0x2a0241321b06e13c01a264272be36c9e8b47d00180002a0781321b06e048068038e72d4f980300006914009025034019e203c0640aca683885c1ecb906e0025ccba44c0980001a0240540f22806afbe5a0262a922253596, 0x480a815000058e1815000034a1812000024a280d00000ca90092aa19c6f80900015c0480900005891893bcc024000090250340c81a0067b81aa1a09e0341a02108c00c0001a0060d40900993d1682386901a0000f012, 0x7c0f8000624b20f80003701a0ec1d800008a1c1d8000680641a95606e0000a80356e0d4000150060841a03400024c310b906800009009034084108001aa0841080002c0786782100054c0f0000242400d00002a00d6b019, 0x9a0249904f0000689084d0000642504a000204cb84a000118248490000b6fa0490000680484608c0004982c00e0117104600006004a2b08a0000c841030060000810300600001a1e010400021080100000624b410000021, 0xae0240aa8d0b00002501809e104090340a41540c8560ae15c000040c024d728570001182b05600018016db80ac0002304d0341542a80000801c1682caa01540004d02a00d7e85200013c0d27e0a00002484a09e9d025000, 0xb2561e5b80f3d6fe6179ee96219cfb46987681cb49fc085618618670012e8149de40f21cfe042b0c30c3380008e1a43280006e19032000028b40320000b418d3285a0000d0108630c6000315d30c60002c05608c2f82d000, 0x44f2fa4ca0e96e854f50680d47cc5b45f80e890338009752dcf522730d08cfb1de40f21d0543544901eba9e53dd1ac3500044f1de1d9252a88922f4073e679611868000349094ba81a85017c9986a89d0f95497f29a01215, 0xea1b80020c96e83a04d873d602dfc9fb0e400104a0a90e1b8000090a41183206b7de7ecfe44a91c824368001aa1ac358000583603580097f2f91386a00019632da12a81a0000658b419c338001a484a5d40d8a019e4fc5b, 0x7f2370fd873b0d608370000cb0d6251540e5686be4010855d50a99596e30d075861ec1c80020939921ecb57541722e419fb0e6838cad821ed6183a000af95faac580aaa1cc000670ca89e5f06e86b1291207280f0207685e, 0x44e1ec0044a7f27ec3d0000e41d25b2272ae0da5521e0e80025f8740e800039cb6418856008740008450d49b89a7d8398004188560087200019c3286e97f0383a4358941c8aa21fb432990ad9296e03d0740289961cf59e5, 0x86a826cb3f83f6220002123a21a09f2114340f614c4d0fa7da4b887000848e88650fb1961aa0940b65a459fb8021fa08a1507b2d83e800af833202a0e4252843f000424744aa21fb43012484a642a0f5074b60fa0025fc98, 0xca1b9091d10e8838664a10f41ed0487db2cfbcfd87400019c3406e4241d1074a1050194e88cc0f421e178720fa222049e68de7784607d0000a504d963f68000748b8a805cf2d7bae303abd57243d5e2bb08c00074602154, 0x8c190350680ce1943686b0e8fbcfdc4a8908243d0000d019c3287404d1ce5ac3d42489ce8cbe95e838664a18130bc3d07b3f62210520983a038b783d3cd214140173e6232b8d74ae41d00015444885c144a60f600034067, 0x6181e80007a0dc8503a06e0015f0210021ec30ec30740000d00c85008a1e8350b132c1a0328740f68261a95489c84a5d06e0dc0000c8340a01142484f8035f21a43b3261ec1e9911572d9bd2150f60010d87e0f600004852, 0x96d2dc9f1ef86219c3700010249c3380008a1400485208c190328670d01a85886e89e5503d06d0d6fbe531fb44a85e1e83696c1c81b0000a01142003e0b00eebe41294514c76cb50e48465b4b13d61508892f85a22c1f8e8, 0xa844457b150f6000218268e6074661fa8da074000090a41183206b7de7ee1e8720f411c199e896c4bc9f1f18621e80004a0a01140c83487b13e25083b2c26cc106e3d685c97ca61165d8c6b650f40002785003212422872, 0x380230000d51102200001e3c0220000460b4140228400761601f40c0f50d8fd8434181ecf58331990b627c8042f078f747f1f02682407d10e00216c2e1163a01fb090fa0002304007c0ec2c05a0a12da5ba1121a1445549a, 0x8de378478001aa588460000a4154090150060241b49e8180e43d4363f6fbc0ea0c10f0e25fcbe110231f608e11f13ed0a1b9587cd0f451110000238333d12d897c294227b8f8c1511e0006a88e11c0000f0603aa23800016, 0x8a0d00c81209a124278091180e435bef3f712acb06e13660900a0e3d67460121794f17d0d08f12024c6a3d76de2542cbaf0b20006a8590b2000038590b2000301cf12a0006a8931260000f06039a24c0002c34624000478, 0x84d07441a1794d06a52c4c20e138b243a2d2540b84783ca1b80004507c1001d8580b41410604386d196179fbb427b85321b96d1fe4020e42e8024790609c5903700041816632da14372dd071eb42f0082c8000a411832050, 0x121e401fc40927c4c00008c1480486442a6e84a8bd7de2f0be09670a25c000d52c0258000d52d42540044ab2f658478000121483204a08a1182003e0b40ec2c0501100d9060598561b83593e7df2d8fda0e895659009d1, 0xaa01c0000053c2749f21cd39d1da3a9e61500021e1ab3a478451be439a73aa9d5585b0beac5593d758eadc67abd57451800346692a9d5585b0beac5593d758eadc67abd574518000ae18d6a09d000354420840000b042084, 0xe268cd2555ab1564fe55b1515bccd9c87c01c0001f13d703a33a04abc2a00058885c014f0be439b1d86b39b1785d1ffc313e21c4000703466923b4753cc1c0001abbe02a28cd179c538d175a60e37c916df45ae1c13f23e, 0xa00070805302748d58703f45f838d538e91d4519e63d10bc02800b110b8fd555ab1564fe55b1467a45440e4087e6af4ad146002c442e3c2fceb799d390f805180039a68ddd8710006ac709d200a7861ac3c1461c2c442e, 0x81a0d80809824a85e015870170bc029ee00a00023052012190250450a023e28098b2efe45e17c12c2125288394c014028000800f82d03b0a01180a8090241604e81920e138b24462d254002c7800a0000b02d10218016005, 0x13a00015944130000090700e0000158a10e00000c1990dc0001a01908a1402484f08e248be8d230e281b900b000220374501a48484789796e83a4cc5500a7ae0121786a0be4fc5b3ea014000880dc3490945011e25e5ba0e, 0x89885df9c1d0d70d8fdc7f0cc3e1004541ca1107730d7f0120330001aa198330000dc1c00d1fa142d80508000a01282286e0e00680584712484a5ba0e1302a41989d7e685e261fa142d804e8000564ec5080040365a401fb, 0x15485051c541503b802800008d385400028a284a18a3000354508a10000b04081e05a180508a100068cbd9cd174284000500dc128228520c8024230580760f82008800a02d0609d3a211c490368570bcf74b641c260548a1, 0xbc000330020bd038010008103b43a8a20bc198000090a4118320361100141347396b0f5091d11a47edf786b03a0e2131f300a000228460a01680481a0b00ec4400500c11c4900b418274e88660667a2c9cb696e7510890d, 0xb40602003e0a01140d05808c02401815af8108010c3b0c3d8334b597f0221640e4281784449e9443f908cb10a844457ba367008025c1111627474c2d0a6e79f28c80400000234613a0000b1b11100006a85e0bc0000f1d6, 0x1e4e4c02800008d50580001d22b2178ad00168c730ac000140228580761001f06696b2fc2157c00430ec30f60415d4f892f1163a01f8a29627ba06a1194526d0a0200001001f03b0b0168280542222bd860a20001540903b, 0x8ef634f28f381d2140981b001020998750300000a8090760f8200410240680c0450941402d05808c0d802c08af8108334bf96a082090758562b6178c3afe7bac34b11ec150888af4282799740e16006c1fb98327044d4a01, 0x94a80d0bc3d96c6e85e8b01600006a8bf160000219cc3a288812229875134ff89c00002402818b1006e59c0b84a8481b4058a086d0ec1c0360006a89c06c0009d58896206ec59b53ec6221d2070360009d12f9620a4fb478, 0x410d11edc859041b0138d4172f943f82e000354980b90000b00386c0d8000300b716e002d18da16e0006a8b516a0000f1ce16a0000b1a416800002355166000159461640002c05208c190049120300d88245043a889f7c1d, 0x800f802cb10362721782e1143a01f8a20360001a0190b41402c03b0941143801a0dc158230120aa13424809006056598ab32206c02cb12240621788a1d02c25e4261642b9b20b313a2605c46d96d1ce1e8b416a7d0170b7, 0x700023c4773ca2cc0000985e1fc0c1f686688910c50b420da328941600003fa0840f0f5fe9ee13a0002d0500b00ec2003e1143a01f8a20fe00004c2f0360140c4b33db02e12a1206d0162821b43b070170000b41402c03b, 0x121909d42f0ee8765e89db166d44a1888b482447bf91785f04b0840ee0005b1778627b84e8007df0760e2238190980588f4061dc000090a41183242f0360140c07f25e4e84e8b0b162ce074311a27b9fa8260705dc3b86b, 0x10a2d80006e08a1403801a9772f4590b16c82d0000090a01b8250450e006a5d0364192ee5ecb71642c44c0a96c8274000090301de2843606c7ee5ebf97f08243b8000a4118320090301dc3583683b0725ea230ee00023052, 0x158dfc3b8001aa5b01c0000dc128228640a41180481b00a0621782e0701dc1ecba3dc2762807612f2dc4c0a916880c4282e000354428850000b04288500043cb61bead4fbeb621d80c2d842d9510a0008796c37c7cab6c50, 0x3a203c06077abc274564b33da84908414036000081f815916892d9294c8490bcb7158000fc22324a2b0001d139810eb51fb87a8690882489a8a44e8000a411804864ad40601c03621e4106085d0ee1dc000d50ee1dc00159, 0x7de1310180611e0600008f8b423c0042f30d09913cbc8461fc9d09c31081d048b07e62cd12223840270001b5b1a0a4fb09c000062c41a2086730e880f0181dcc355e1388884e8241587b65602e0000140c01b05d620d11cc, 0x3d16209793ab267c4dac6d86206cc40971eb2d8ef1ee20606c004500300161e88f00c11c199e8b104bc9d5933e26d6189880363d4ef46b2067b8170000124cd0ebef0985c20743e14606c0000900a0600d82e1380da2821d, 0x5c06e2d0d24252e84bcb73d683a0121786a494179cc87721e4045b1bc5e82609c0521c40d8001aa1c43880003c204168600581c4388002f61c4388000586ac4e0001aa1302600003c180e904c0000ba2801800a01823833, 0xc11c199e8b104bc9d425b263d4f89b53f11b635c313112f4f721140e0f00280001206c028180520d81701d8ca165065a14372b043a2303a0000485208c1900d8180f41ac2cbef87a7ec17000266008148000240240c450, 0x3006c539ba12a2f5c18590003541983300001c2e0330003541782f0000b4a682f0003541702e00168cae8ec7020b8000460a40243200a03006c53882072231c081d00168c7601b000354ae818000024028180360a41b01d, 0x274de64f58b2f2348fb3cc0960c8000520761402d04a08a1602301906818c2b84007c7dc2a0af222c50050a70a67c444d882750c5a21b5b163a4c417d064f311122109724c1900025e7a03f9a285a170000520121902300a, 0x87c2387dc5115e0006a8ac1580000f0810c04d0560000641ea561ef10e002c44250f4000280450320d0050323f065858d8b27422cbb3690640002903b0b01682804909e0d0318570800f8050a797a4442a0af62817029832, 0xa074050a705c0bc1981304c7bec4087065094098000147c857cb510e000290460c80240280a14e0b81982f03a164439f281a78857c9f1470f8099fc1607bc663f896d670f70130012de389eb3d04bc58000024024f98ac, 0x440280d9ef4256209793a06e6d6c582331024800b0e3fe8402243a044000158230460001583706e000a39f1272225ad8370000c81bab60640002b0520060541083e0680c8190000c53c0190000586c0170000a419023009, 0x3d24be0cc0e82a22cf98e907e61a560a206400016822044002d18c50440000905008a0682c04600a0740501305c1b0114ba0b32dc581eb3d24be0c88b3c40ca168e902600002345064000230320dc068250450a00f8204a4, 0x220880501b14e2acf7d88274332c5cb62fa248868517782a1880310620006a8310620000f031062000090580761b80d04509404c0281d05c1b2520fd0647bd0912f0020dc118320001402285808c1001f0050152dc581eb, 0x6e3f5090230020040005208c0d00c85008a0240d058076248be80a03629c43bbc1ea24e358a82180c80005201204c0882200a028538590640c4580931a8ef0188000a40641a0450a01182c03e0800682080900a16419013, 0x96c7b509411026000280450320d02484f00a02800d7c266198104bf96a65858869b164e8459760a6db21685c3dd2c4008000a00483701a08a1282c03b00a0280e813044044188261567bec412f274330f258b0640b8364a4, 0x84c0c4000050b20040981d0156209d42f36b62cc40943e5034349e73dd0321d4b68de348ffa0e3f51501180008c148048640140600d8a7ad47883b0bc2f8259c00200000140557c0844cc3341285e30e5ad860b23d9074b7, 0x8a08c0285900204c0e80a85e0c4f703d81b2dcf90981532b03f98616808c0006e0941143801a0030bc118050b204c054b61302a4189f284d2acfb87f8df2f0fc8b215cd901880001204a1781d015034f3c6f14327cf99f9, 0x4a79c193ef06e10644ca43f8004000120120281bc893f85e82609c0e315e37a10082000230520121900501803629c5e17c12ce001b80008c148320090140600d8a710045c193820640006a966064000692120620003704a, 0x8a13c268490240240d0580761540980506e0280c01b14e09a449911565e82609c6f0f743881475c1e45410c1b62de5b0210003540a01400001c2d814000084098130000511e8130000140081303a0821782304c0c602c18, 0x34034018150121b81a82100a1641b84196c434559910020280c01b14e5e82609c0e22a02207923ceb9f2014232d640a000008e382200000201411c3589e1f80ed96b2e1040021b42f68653032046000290460c80641a050, 0x290fa4704486a86ed08324350065301d142896521220280002305008a0682c03b21a2ac0289b06a3dc2221bb420c90d4a68f48942200000201627925b2e7440e83d822110000046a00d4000520c80d00c8450a016023012, 0x80014108590292dc5483791c104b489a1ee0d42443e0020281910280207450ca424a85c41ca694ac44270530001041921a08929d0b8410000c90d4a508800021bf43dd0be169eb0820000481200a0842c83700202820cb6, 0x2404c0a80900a0dc108590292dc208a91300040501b14f238b489a1eed881a8538fc15a3ca170b6405d0013000058db85b0001b8048150ac16dcd8560000ac3c05b0000ac9e8560000ec2c05a034118048120941142803e, 0xb20525b8410265e82609c0e31c6378350650040e853b1078810176240f542d8130003542d85b000078301c70b60001a8328020746f1eb0ed0bcf385300010dfa0de3ce7ae178350001482306e08a1282d0500b00ec3801a, 0x120540280a02603ab681d7de0c80081b14e07c12da131a2982ca1b96f2004c0a908285e3fc791343dc2b3776c46080b39b02c0000b1ac02c0000280a02603ab681d0020c411c4f028000090190681342480900a0281b821, 0x2c0580005808c0f82005a0a0024090161f001409bef0640280756d03b01ab500109026810c2f7f279ecbc568de7fc50ca402c000280450800ec2c03e3d61f4108000a41183704a08a16828058076124278700340d00c812, 0x407bc09800014fbc07032ada07418c95b4286c0280000a028008137de0381956d03a0500b03189f6850d8010012ea5b85902c000028137de0c80500eada0760356a0292e80b1ee85f0b4f581400004c0a0059741664047f, 0x44c0c40982189f0164a9ef0644bc9d41c94e792c5a1920e13852c6b2a004c000190a4048318570260141b80a14e00513014436872d0832803070f783d0ed0be5b01c3ce05a28bce1a80840002c3760580008132405000588, 0x82484a0883d96c0850b47e00a0000481303b5f0050421876187b1330cd2fe0083200a0dc009f03df0389d411326852c5ca24207fcafa060431f8118001aa0841080000e0b031060586084000460800f82d03b0b014005001, 0x4371f25349442448a0621f95c1fd114be0420000c83402418c2b80144c0f65b01600a052334a9437194030472fa394483ce04a00000a1c42d074118001aa04c0980003c180ee81300002400a2600a0dc0981daf900419023, 0x51044118000430720ea1b04a0000c855012134248050028980a03d96c04c11825042856368354260c4144518101d45a8d47b6084000090a4118324120d60722d45b3f40d4000090028981ecb604609617c017df0740e021, 0x8227b9064b60420010dda10500000c8450a0024290460c8084028ab002050118284240c60886b0460000485208c1900c83408a1402484f85f04835c5a83011cbe8923dcdd81400004201400a2696c08d0ac6d06a84d09031, 0x39198f73f72140d40040e80e88018831000335061fb954fbd0f031000005131d4817045069f80f6094001ef0027c109a1282e08c000190681142804909e0145580144c0521782104a08e280288cb016108472fa24909376, 0x8400a0000190681142804909e084119ef25e004f843100a2ad130148a10d81446508e5f4491e46ed0e6310250620a600bef3f60940004700d0da280350cc0a65107497e801081fe40d604148000124e8da98886d140fd8a3, 0x124790dab7687262014c5506b16e071f93e72f6128f540e778108000aa0240944f3fc1784458106b0060e4a70388641a8000a40240181522e0c5f503500035418831000078301da0620003913e0c20a4001ef0027c10da1c, 0x35e0e8e61d101e6d6c79ef18684811c0543764a5321f04b1684e9fb96d0f506005000688329f80ef2f012800b09642c42123df030118000320d02285009213c028ab0028980a0213e07be1892f27408c1282889e0182397d, 0x20003a8020040000c8120120141300144d2dc2c80f8028550b46602c04c0a090126351df0010000641a0120120141300144d2dc2c81602605106a0c8b71404b88f00c11cbe890126ef80780000289802821aa75f2b5588, 0x260525fa110ff26c0b0000032e00a0000120d8098008a023e4fa0343afbc050000047cc0281d3e527c03000024024508050000180500501e0090645011e25c01000810008010000031c8078000031a80280001f02000802, 0x120e41c8001aa56c1c8000340d81b000008d2c1b00001a0d41a800008e341a8000b4140488290000ec2c0ee05000032009118098000520720940004610408c000018780840000200a7ce071e33e27a6ba92f00c03c0520c, 0x32140278670ac00007a1127c7ba3293680768510855000048048ac0a60000488e098000010168ae378140293e20d41b40e07209c1d03d7621040001207a0f40002c37e0f4000090740e8000d50740e80001e0c077c1d000, 0xaa1582d8790b8000278496e416c0004909af642b0000a01145005500005a3c00f04208c1282641804c0a09d4221042f84c0a72fc2ac2c0ac7c6ba9fb25e7b5f7bf696e15d058ce83c1040006408c1480486b0ae00022849, 0x9a125ef84d000180e58600000480481e03c0006a81e03c0004082c0c0078168ba03c0000902e05c000290a70bc000010180360882f82f06a0d40000905e0bc000090c80600c00008c06c0d80000405820c5a8b63482f84c, 0x93e1a43386b0b8000278496f21ac0000711a1a4000023e407431c9f0ce0e8268630000b4409940ce000011f203a1781701e0a61825f84d0c327acba02b2d0dc1b8627de18c000090c4188000d51321880003403265830800, 0x3618c33cbf93e0783004d0c21a42c8140d87b81b9fcaea4d9fe48e40e078000019021b0000019681a400067074134338000040d4f901d0360441384c06d27c348670d606c0000202c0842e01b03a7c81a86302209c26036, 0x320d0c387200000ac413a36a622188538547e0390130608300a2113dc0f2ce03c000004180300000080585693c180390740e4000018157d81d0000522081c80002505d16c388000a0114490630000082f01d3e40d6069e2, 0x740001697805a0000483606c0006a83606c0001694a06c0000b05c03d1e0319e825e7c41d01104e1301b45b8a3038140fb8af11e25a000500000b01e0e21723c1e825e7c6c403c0bf16e071d40260e81e8720ca1d01d000, 0xbc074f90350361343382a0c127c3582e058ebc038000120cc160000040a0168168f01c41d02108316a2d8d2b2e8082a8720984c41e03d6d201c153c200e0000382c0de01c000340325d81e80008a1404583c0000d00c97d, 0x28058000068a00601843e86e0703121a94b29d1281b0000190ebef4067f2258180010346081602c000048460a4190428160000082f01803a7c8030350360783382d93e1341702a0c0ebc3582c00c000010160500d816807, 0x1a0000239103600009090024000048930300000300702d16c098304180504ec2f3dd0ac340572ae058000060e201c2f85302c04c184bf4180504ec2f3dd0ac340650da0580000600f1400b01806006cfe56a7df0bd0a9ee, 0x3c08c3180d0b60bc050000040180b005030350f981c0ad27c1102f03c08c06805000118878230001900483803c000010163e60600900500c08c12826026ebc184bf072830068140368464d81c0001601d9110360000681b, 0x2ae0340000203a0161e80f3f611eb500e02f5c6b957400c01c365833f08165e00a000006568070015d2bc57600c0000380600a130050130608300a09d85e7ba158680ae55c028000040142602702201a2d8d43e602a4f847, 0x3c0001593903c000370b20380002284a15c0580000914604c0000201a07402a0c02801c4e81386c7ec0706c02f5c6b9006b068165e4bb412821fc3f70fe0340020c02815cab81300007402830418050038680ca1a82b86d, 0x320700e0001026380e0000a01145880d0000080281d0148300681400e04c4ec7802c7e00e00a0001b632da1446070000070292f03d4ac44e0580e1ed85f5d61681e04408c0b0000341c1ae823000114250890440003701e, 0x3401002000008d480200002a00df38030001184002200011cfc01c000008054500be130170138f07e01080f8b423d0109786e0510d01c94e0740f18b78204c0022344a0725301d03cf040e0000120c40f0000a445c0e800, 0xc203409c5b9480480c0d403808407c5a11e1c82a8560b60444b81443400d04a237e50d01480489ada40a81d010c28018000800d0040080000ec1a0c203a0001f0400960540005010c010004a70440740181e0f801001800, 0x85e04c0a818038c2c0880007c1001f81c0001402d08a0300002003e09c0540005808c41c098000a0114250830240000a0164347b8e61d1048044000460b02b4040000151400282101f16847d9712e7300b00400000805450, 0x3c089be0030001482e825000024320240480006a959048000f40f585efe6300180380740f02202608c094a6616054118000c80242904610808c00064012258110000a45f00f00008c2f00e8000101e808a153d404a52ca6, 0x803c478970060000100400a00c03d5e0192f4050108a002c2389f93c7a11113a8666d5039880080000280a0060403d00408e7a002000015140028039781e80200b08e7d0f441880a0210fc3240a0461e823ad40901281d, 0x460900200007c1601d84008a1403e8240001001f0480460001d8581ee044000450a026c078000941143701a01602c0002b01602c001473e24e444b5c0160003700801000015941010000250451480100000a00b14001807, 0x140140381097a166af5740d2032b900404a0dc0757102e0300059603e03c05da10320901282500013c24b7704a0002285014c090000340326340c8000320d0c100b0007dc192227df29653c3306e89402008b2c02c07811, 0xae004000010aa605c08000ad55ac080000040300180a00a10c1283701c05eb8d72ae80180a016b0603504a059012ec0802604e06c1431501a0001f0400a80a00004007c1441380007616086026000168280aa02000001003, 0x88604411b09016000278496ce0480000600602ac41a20407a00800000400c05005042030068327de0decb59741313e5e07a0d40490fa0594b299f857944404c0a806ae40421201803806d858060000ec2c0e80360000856a, 0x85e0100000202200c1900600a1640a00702c868fc41bb161fc9d01200000c193ef06e01802cbb97a4561200b01e1640a04443487e538110000064400f00000c05005b2c8140780bb2e8261907a43e0600e01b80a0f4091e7, 0x26601c000050055fc030000061080280000700402000004014018100080340303701c1b00bd74ae35c801800020010068030140140f80fb421640381644601800003064fbc1b80600a0440900f01965904cbc0d47d00200b, 0x180000200601a0dc1900e8fb6590480e000036d0a2301c0000380b97e0340000400c02c0280706e0ca4f81f4296864f154018000028031ec0140000501400ec3005000014010c300a0000186601600001d7c01400001802, 0x2fcc008000180140180b01401c0700d08e8050a41181c7a2bac2b3dc1fc008010000300380e01a1a21b45040084400c3a3ec03c000019600040000c00e0c0070000080180380a0060c81bbf401803834859028844f7410, 0x6c604c0000b01a006d080f9367d910c4d01e0002284a13c0480006e0220440002b27e0440000c0036841201908e18c1d0100200002484f6e8040000070180280280b01a00c3446508e03e5141042903a4d9f60ff15cc99e9, 0x28010000010080390a8040000300300301d1421b01d03c08800ca24220500400901ee140080008c2f4078000c80244a809000148dd00800002c0280c02008400da10480440921481c7f4078b37e0894040130020000d070, 0x401ca20060000280201a7e001000002018028000020150a0010000100700101a008058070e727c00800018008028070140100700d01611ec593a00c8520749faea8443fc9b004000070040060322d4a242201800004, 0x400c0380193c0040000301c01108803]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 746529 628384 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2381 85 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 628384 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
