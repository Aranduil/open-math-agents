import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 846624) = true := by decide
private def ptags_0 : List Nat := [0x4947101c01728b0000f0630007324b, 0x5d871000498710005d671000496710, 0x49e710005dc710005da710004da710, 0x5a4710005e2710005e0710004a0710, 0x5e8710005a87100056671000526710, 0x49681000494810005ea710005aa710, 0x49c8100049a81000498810005d6810, 0x56681000526810005a4810005e2810, 0x5ea810005aa810005e8810005a8810, 0x498910004d6910005d491000494910, 0x4dc910004da91000598910004d8910, 0x4e0910004de910005dc9100059c910, 0x56691000526910005a4910005e2910, 0x5ea910005aa910005e8910005a8910, 0x566a10005a4a10005d6a1000496a10, 0x566b10005a4b10005eaa10005aaa10, 0x5a4c100049ac10005eab10005aab10, 0x5e8c10005a8c1000566c1000526c10, 0x526d10005a4d10005eac10005aac10, 0x5aad10005e8d10005a8d1000566d10, 0x5e8e10005a8e10005a4e10005ead10, 0x5e8f1000526f10005eae10005aae10, 0x569310005e9010005a901000527010, 0x49461800454618005eb410005ab410, 0x496618004566180059461800554618, 0x5186180045861800556618004d6618, 0x49a6180045a6180059861800558618, 0x49c6180045c6180055a6180051a618, 0x5e26180059c6180051c618004dc618, 0x5a86180056661800526618005a4618, 0x494818005ea618005aa618005e8618, 0x45a818004988180059681800496818, 0x59c8180049c8180045c8180049a818, 0x56681800526818005a4818005e2818, 0x5ea818005aa818005e8818005a8818, 0x556918004569180055491800454918, 0x45a918005589180051891800458918, 0x5e2918004609180059c9180045c918, 0x5a89180056691800526918005a4918, 0x556a18005ea918005aa918005e8918, 0x5aaa1800566a18005a4a18004dea18, 0x5aab1800566b18005a4b18004a0b18, 0x55ac180051ac180045ac18005eab18, 0x5a8c1800566c1800526c18005a4c18, 0x526d18005a4d180049ed18005aac18, 0x5ead18005aad18005a8d1800566d18, 0x520e18004e0e180059ee18004dee18, 0x5a8e1800526e18005a4e18005a0e18, 0x527018005a8f1800526f18005aae18, 0x5eb418005ab41800569318005a9018, 0x596520004565200049452000454520, 0x45a520005585200049852000458520, 0x5a4520005e25200059c5200055a520, 0x5e8520005a85200056652000526520, 0x4d672000494720005ea520005aa520, 0x4dc720004da7200049a720004d8720, 0x5e2720005e0720005a0720005de720, 0x5a87200056672000526720005a4720, 0x494920005ea720005aa720005e8720, 0x458920005969200045692000594920, 0x59a9200045a9200051892000498920, 0x5e29200059c9200049c9200045c920, 0x5a89200056692000526920005a4920, 0x556a20005ea920005aa920005e8920, 0x5aaa2000566a20005e2a20005d6a20, 0x5e8b2000566b20005e2b20005eaa20, 0x51ac200045ac20005eab20005aab20, 0x526c20005e2c20004e0c200055ac20, 0x5aac20005e8c20005a8c2000566c20, 0x566d2000526d20005e2d200045ed20, 0x5ead20005aad20005e8d20005a8d20, 0x526e20005e2e20004e0e20004dee20, 0x5eae20005e8e20005a8e2000566e20, 0x5ab420005693200052702000526f20, 0x4d46280049462800454628005eb420, 0x458628004d66280049662800456628, 0x4da6280049a6280045a62800498628, 0x4de628004dc6280049c6280045c628, 0x56662800526628005a4628005e2628, 0x5ea628005aa628005e8628005a8628, 0x458828005568280049682800494828, 0x45a828005588280051882800498828, 0x49c8280045c8280055a8280051a828, 0x526828005a4828005e28280051c828, 0x5aa828005e8828005a882800566828, 0x556a2800496a2800456a28005ea828, 0x4a0b2800566a28005a4a28004dea28, 0x45ac28005aab2800566b28005a4b28, 0x5a4c28004e0c280055ac280051ac28, 0x5aac28005a8c2800566c2800526c28, 0x566d2800526d28005a4d28004ded28, 0x4e0e280051ee28005aad28005a8d28, 0x5a8e2800566e2800526e28005a4e28, 0x5a90280052702800526f28005aae28, 0x494730005eb428005ab42800569328, 0x4d673000496730005d4730004d4730, 0x598730004d873000498730005d6730, 0x5da7300059a730004da7300049a730, 0x5dc7300059c730004dc7300049c730, 0x5a0730004e0730004de7300049e730, 0x56673000526730005a4730005e2730, 0x5ea730005aa730005e8730005a8730, 0x4dea30005d6a3000556a3000496a30, 0x5e0b30004e0b30005eaa30005e2a30, 0x45ac30005eab3000566b30005e2b30, 0x526c30005e2c300055ac300051ac30, 0x5e2d30004ded300045ed30005e8c30, 0x4e0e300051ee30005e8d3000526d30, 0x566e3000526e30005e2e30005a0e30, 0x527030005e3030005eae30005e8e30, 0x496a38005eb430005ab43000569330, 0x5eaa38005aaa38005a4a3800556a38, 0x49ac38005eab38005aab38005a4b38, 0x5e8c38005a8c38005a4c380055ac38, 0x5a8d38005a4d38005eac38005aac38, 0x4dee38005ead38005aad38005e8d38, 0x5a4e38005a0e38004e0e380059ee38, 0x5a8f38005eae38005aae38005e8e38, 0x5ab43800569338005e9038005a9038, 0x5d6a4000556a4000496a40005eb438, 0x5a4a40005e2a40004dea400045ea40, 0x5e2b4000460b40005eaa4000566a40, 0x5eab40005aab40005e8b4000566b40, 0x5e2c400055ac400051ac400045ac40, 0x4ded40005e8c40005a8c40005a4c40, 0x566d4000526d40005a4d40005e2d40, 0x51ee40005aad40005e8d40005a8d40, 0x526e40005a4e40005e2e4000520e40, 0x5eae40005aae40005e8e40005a8e40, 0x5ab44000569340005a904000527040, 0x556a48004d6a4800456a48005eb440, 0x4dea480045ea48005d6a4800596a48, 0x4e0b48005eaa48005aaa48005e2a48, 0x45ac48005eab48005aab48005e2b48, 0x5a8c48005e2c4800460c480055ac48, 0x5a8d48005e2d48005aac48005e8c48, 0x5a8e48005e2e48005aad48005e8d48, 0x5e3048005e8f48005eae48005e8e48, 0x5eb448005ab44800569348005e9048, 0x5aab5000566b50005a4b50005e2b50, 0x566f50005a4f50005e2f50005eab50, 0x5ab45000569350005eaf50005aaf50, 0x527058005a5058005e3058005eb450, 0x5ab058005e9058005a905800567058, 0x5eb458005ab45800569358005eb058, 0x5a8d6000566d6000526d60005e2d60, 0x5e3060005ead60005aad60005e8d60, 0x5e9060005a906000527060005a5060, 0x5eb460005ab46000569360005eb060, 0x5a8f6800526f68005a4f68005e2f68, 0x569368005eaf68005aaf68005e8f68, 0x5a4f70005e2f70005eb468005ab468, 0x5e8f70005a8f7000566f7000526f70, 0x5a5070005e3070005eaf70005aaf70, 0x5e9070005a90700056707000527070, 0x5ab47000569370005eb070005ab070, 0x5eb478005ab47800569378005eb470, 0x8906201005eb480005ab48000569380, 0xb1062010a9062010a10620109906201, 0xa14620109946201089462010b906201, 0x9c462010b9462010b1462010a946201, 0xbd862010b4462010ac462010a446201, 0xb1882010a9882010a18820109988201, 0xbcc82010ac882010a4882010b988201, 0xac4a2010a44a20109c4a2010bd88201, 0xbd8a2010bcca2010ac8a2010b44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd8c2010bccc2010bc8c2010ac8c201, 0xb4e22010aca22010a4a220109ca2201, 0xa48830109c883010bda62010bce4201, 0xbcc83010b4c83010bc883010ac88301, 0xa9ca3010a1ca301099ca3010bd88301, 0xbc8a3010a48a3010b9ca3010b1ca301, 0xa44e30109c4e3010bd8a3010bcca301, 0xb4ce3010a48e3010b44e3010ac4e301, 0xa4a230109ca23010bd8e3010bcce301, 0xbda63010bce43010b4e23010aca2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010ac8c4010a48c4010ba0c401, 0xac904010a4904010bd8c4010bccc401, 0xbd904010bcd04010b4d04010bc90401, 0xa24e50109a4e5010bda64010bce4401, 0xa44e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bcce5010ac8e5010ac4e501, 0x9c925010ac525010a45250109c52501, 0xb4d25010bc925010ac925010a492501, 0xa4a250109ca25010bd925010bcd2501, 0xbda65010bce45010b4e25010aca2501, 0xb2506010aa506010a25060109a50601, 0xa4906010ac506010a4506010ba50601, 0x9c526010bd906010bcd06010b4d0601, 0xac926010a4926010ac526010a452601, 0xbd926010bcd26010b4d26010bc92601, 0xbce46010aca26010a4a260109ca2601, 0xaa507010a25070109a507010bda6601, 0xa45070109c507010ba507010b250701, 0xa49070109c907010b4507010ac50701, 0xa4527010bd907010bcd07010b4d0701, 0xb4d27010ac927010a4927010ac52701, 0xaca27010a4a27010bd927010bcd2701, 0xa4528010bda67010bce47010b4e2701, 0xbc928010ac928010a4928010ac52801, 0xaca28010a4a28010bd928010bcd2801, 0xa4a29010bda68010bce48010b4e2801, 0xbda69010bce49010b4e29010aca2901, 0x62c83110728831106a8831106288311, 0x62ca3110728a31106a8a3110628a311, 0xa3943110730a311072ca31106aca311, 0x6a8c4110ab983110ab963110a396311, 0x734c41107acc41106acc4110728c411, 0xa3564110a3164110a3944110b314411, 0xab9a4110abd84110ab984110a396411, 0xa31451109b14511073145110ac1a411, 0x9b945110a35451109b5451107354511, 0xac145110a4145110ab945110a394511, 0x73565110a31651109b1651107316511, 0xa39651109b965110a35651109b56511, 0xab9851109b985110a3d65110ab96511, 0x9c1a5110ab9a51109b9a5110abd8511, 0x9b14611073146110b41e5110ac1e511, 0x9b166110a39461109b5461107354611, 0x9b986110a3966110a35661107356611, 0x73144190ab9a61109b9a6110ab98611, 0x9b54419073544190a31441909b14419, 0x9b16419073164190a3944190a354419, 0xa396419073564190bb164190a316419, 0xab9a41909b9a4190ab9841909b98419, 0x6a8e5190628e5190ac1e4190ac1a419, 0x7ace519062ce5190828e5190728e519, 0xbb565190bb165190bb545190bb14519, 0x73147190bb9a5190bbd85190bb98519, 0x8354719073547190a31471909b14719, 0xab947190a3947190a35471909b54719, 0x9b1671907b167190ac147190a414719, 0xa3967190a35671909b567190a316719, 0x9bd87190ab987190abd67190a3d6719, 0xac1e71909c1a7190ab9a7190abd8719, 0x72d062106ad0621062d062107290621, 0xa3166210a4146210a39462107350621, 0x73148210ab9a6210a3966210a356621, 0x9b54821083548210a31482109b14821, 0x73168210a39482109b948210a354821, 0x9b56821073568210a31682109b16821, 0xa3d68210a39682109b968210a356821, 0xab9a82109b9a8210ab9882109b98821, 0x73147290731272906a9272906292729, 0xab987290a3967290ab947290a394729, 0x73549290a314929073149290ab9a729, 0x731692909b949290a35492909b54929, 0x9b56929073569290a31692907b16929, 0x9b9a9290bb9892909b989290a356929, 0x6a928310629283109c1a9290bb9a929, 0x73528310731283106ad2831062d2831, 0xab948310a3948310b3548310b314831, 0xa3568310b3168310b4148310ac14831, 0xb3d88310ab988310a3968310b356831, 0x73149310b41a8310b39a8310ab9a831, 0x8354931073549310a31493109b14931, 0xa4149310a3949310a35493109b54931, 0x73569310a31693109b169310ac14931, 0xab969310a3969310a35693109b56931, 0xab9893109b989310abd69310a3d6931, 0xbb9a9310ab9a93109b9a9310abd8931, 0x7312839072d2839072928390ac1a931, 0x9b54839083548390735483909b14839, 0xac148390ab948390a3948390a354839, 0xa39683909b5683909b1683907316839, 0xa3149390ab9a8390ab9883909b98839, 0xa4149390ab949390a3949390a354939, 0xa3969390a356939073569390a316939, 0xab9a9390ab989390a3d69390ab96939, 0x73169410a3549410a31494107314941, 0xa356941073569410a31694107b16941, 0x5a102000521020004a1020ab9a941, 0x539020004b9020006a10200062102, 0x6e1020006c9020006490200063902, 0x5a182000521820004a1820003a182, 0x4b1820003b1820006a18200062182, 0x6b182000631820005b18200053182, 0x639820005b982000539820004b982, 0x53a020006e1820006c98200064982, 0x6e2020006ca0200064a020005ba02, 0x63b020005bb0200053b020004bb02, 0x64b82000543820006e3020006cb02, 0x6210a0005a10a0004a10a0006e482, 0x5a90a0005290a0004a90a0006a10a, 0x5410a0006390a0006a90a0006290a, 0x6e10a0006c90a0006490a0006c10a, 0x6218a0005a18a0005218a0004a18a, 0x5418a0006398a0005b98a0006a18a, 0x6e18a0006c98a0006498a0006c18a, 0x64a0a0005420a0005ba0a00053a0a, 0x5ba8a00053a8a0006e20a0006ca0a, 0x6ca8a0006c28a0005c28a0005428a, 0x64b8a0005c38a0005438a0006e28a, 0x5c2120005ba120006e48a0006cc0a, 0x5ba920006e2120006ca1200064a12, 0x6ca9200064a920005c2920004c292, 0x6cc1200064b920005c3920006e292, 0x6ca1a00064a1a0005c21a0006e492, 0x64b1a0005c31a0005bb1a0006e21a, 0x64b9a0005c39a0006e31a0006cb1a, 0x5c3a2000543a20006e49a0006cc1a, 0x53b2a0006e4a20006cc2200064ba2, 0x64b2a0005c32a0005432a0005bb2a, 0x64baa0005c3aa0006e32a0006cb2a, 0x5c3b2000543b20006e4aa0006cc2a, 0x40006e4b20006cc3200064bb2, 0x34000000240000001c0000000c, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x7740000062c0000061c00000604, 0x9a4000009940000089c00000894, 0x9dc000009cc000009c4000009b4, 0xa0c000009fc000009f4000009e4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0xbb400000aec00000adc00000ac4, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x11140000110c0000110400001054, 0x1154000011440000113c00001124, 0x12240000121c0000121400001164, 0x12640000124c000012340000122c, 0x12940000127c000012740000126c, 0x1324000012d4000012c4000012ac, 0x134c0000133c000013340000132c, 0x144c0000143c0000143400001354, 0x147c0000146c0000146400001454, 0x154c000015440000149400001484, 0x157c00001574000015640000155c, 0x158c]
private def c_0_0 : List Nat := [0xa0d6d89dab40016fa97025564001ddaaf560001dc3b6c8eab8009c14402f4e910aa0eab0004f1382754f8a3817a6828d5ea3e2748002721d141cd000134274a784f00027dd10a3803c0e83161c1780005c0ba1795305d, 0x62c38078004f01703a2a1272ac95a191a153f285d1b9fb4328d4ffa334068bd03a0b41a83d08a12b04002a357e219600009c0a1d5f80057eb01608c65460002e01e542a54a7aa2000bad762ed2f2a84002a1544a8c2e05c, 0x9d21700f2c09a334e6a4d0540a347c0d3062a0d4c2a45480015230c5b2551520001fe27d5815427eb1d520004f13a68eb2f65c07409316614390eed1e56eae18c09a0620000781e0b8a942f01d000a91534fba214700781d, 0x29eb0564afa1f034e8eaefa3c3918b2b2062a9975d57328a2d79929410c2d6309d276abc18800618b64aa2eb0003fc4fa7b54c0013c32f65d3a55105c03cb0268cd39a853d60ac91f0a9018838618b64aa0310009e197b2e, 0x62cacaab8745f465145af325282185ac613a4ed57d5f0009e07255e0009e07c55d000cbd974e95440755201202cc5aae00027342164d5b0009e069d080009e269aed0009e268aec0009e197b2e9d2a882e01e58134669cd4, 0x1d1532c9ac400115a2cac20011622a6688b00032f65d3a42e01e062a09512c05d8bb66a55f592b4c3a139564bc0cc56051622c6b281abe001862f33315800003165ecba74aa20b8079602ec5db352aed08a3abc28f55e, 0x40ecbd04000375572af8003766e584d5c000b6eac55a616b60451502f45ec0032e65f3a42e01e062a08432a2580bb176cd4ab7572afd61ac4ac9619dd5b05e54089e136bc59930a32957545ad31ce5e80017a2f65e578179, 0xac60027c29cac4001762edaae0002e9795023190456018e1ec6405e044ac94a17aab607ca82994fe1dd0480061cb6ca98c800082186560aaeabcbca810f6a0d3e953a113a54a0c7000318638c85883180020941082000208, 0x5e4a92b0504ac40ab070009e15fcd19a6a0982cf85393509d2a160c00182b0660e6e5828009f15914d0c60ec21d40a995e20d2b28009f01754da81529352abd6358426c3baf153207eb20009f01754d87a13cbd2b1021, 0x250b5ab28009f05e6b229aacaa16abcd4528c1eb32b0ace0d00930a5ae541838009f0a494c93bace0004d89e664cd01c55d51b598004f82f3592b2a85aaf3514a30606ec1c4db326680e2aea8d60e000bcab060e05586b07, 0xb8c143d19760d5a010ae661a0cab50002741d558d680013e0bca08ac8a6983d66ad15a54dd5f60e0001b834ad35a4003326680e2aea8dad20027c27f5324eeb40009f0a6ab13063741e163a7aacb59800127acb59400129, 0x62acbd96953044a0c42aa39c0b084c85c634042b50002f28227c3075b2bceafa9a0baa054a4d4aaf5a984d6b0ee07d423070013e2afa9a0b8c26b1194042bd18a832020c6ab58009f082179d5f5341754a4d4aaea8d40ad9, 0xbaa06b507a32eac6b595003e9fc3bb0853e4e8112a15df56d838002f2b64cb85d5021e95895261ac5597b2d32854c113085064e842a965ccafc1956b0005e42ea816121dcca2ae2a15a9500225ea5eab500055c54010af4, 0xa040013c4ff9fe000a9d085935b8002781c89f6b656d0009e07228dad61ee7c29bad80013c0e4322a36b580018e0d8638000ba821860c751b5768e3310b95b007aa003f5ad57d5818e000108325e8c34cbd6c0005e56cb07, 0xac031c003075062757aadbac0c1c001401b4a35838000ba3193da8104422941a7d1b48240005dab05e5408c6412c1c63af519008ab6ab8a055bc638009f13ec2f56bade002ab9795295b941cfca173f6860859ff35281501, 0x9e00a2db06cb7d593233b81782e3220201746b20962c08983af26486547c28c5aa3947c00010aa184f88c618c1c000d601e7700f9515e4c30ca8ff518b5472a090001750430cab031d57ad818ca053da0960e0d97ab0e, 0x1b35c40030c5b2556b80005aab5872d020001782e014644c8c0831d4120d90480001e1756bb0a03e8257928b32a6ec9e3094120000a3233b8ac96d8f8560b644f8f80000516fab2646c882e8f85169ec3d93c610c24c90f8, 0x272b24aa94e623366b9000564b8177879610c249d576000a494a0d6aea0001a83663d5d000021044c5eb98000baa053d8140bc3e104d71ae40002e322646040078333b81746d5021f75c18b2c903e5017929b32a4e546295, 0x62f5c04f2811acbb8a73129ab3666b9ba0009e1791ba5161703ad6857ca857283263cc340f32b60eb24698ff5deb646b2e50009e00a05d0bc3193da8150d34669d723b604407813ae75d179193512a646b5759ab35ebb0da, 0x66bc8caa8cac43949cad56123ecdca8b5660000a05d0bc76c0880f0275ceba2f2326a254c9ba376a2eba939564b6d7007450c27d862d91185518b9ba0009e17905c610c24dd28b5caacd5193a9a334d58ada5c00c99301e, 0x28c899181001e7702eab05b2a5069ab306c27d5e89b61407c442f232aa32b10e51d04e5542cf592c24a707764944588a8ba2c3fa8aaf4a2821a89a87a2434c002781f01782ea941a6051919dc5b21719101001ec398e822, 0x2f2a054a0d33b60456c80f0275ceba2f2326a64dd13d6124e5592db13e34c002b15b4278dd0000281742f1ba644c8cee0f81a6826b8a8b4f650143aae278c21849921f00014389b50e00186570110c59438004f03e02f05c, 0xacab659a28b1f86616727c0f48240055f5e40d82f05d58d5953d8c61a6abcbca941f0bd56d94e65676c19b0363a650ed80001e074ed83532ebd0ed8001a75ceba30b3b6002af9985b6c38a71395ec3e00005d0bc052b90f8, 0x6aaad9a077066a247c0005e0bbc9d2e5000176b2a7b32e1e9588d74f80781ab0d566001820fc06aa31048003b6176afac6aca9ec630d355e5e42f05c5e4cad8855e4120781aaf461a65ced8000baa0407af258d5841b033, 0xab0abced87b51aaac7ed106568242e2b3412002b2a7b18cabd468d81faa0d6daf510b5b55c2ab000a0d3e8d83b60002ed5f18eb1ab2a7b18cbc82f0d306c171579795b2a507c2f53b6539049970f4acd58af81aeb953e0d5, 0x114541522ab00031eafb0c5b2820bc9405e4a02ab28318ca694989d9a0b6d5c9914120027c29a1f0002af85d18ebc9635654f63187c2095b25e557aab0f6501418c7000a347e8e95eab6eb82ab000176afac6aca9ec632f2, 0x9e271d110009e27231d0009e28d3120013aa75ab35565e46c56b5c6b6eaeaf80009e2762ab00157c638f851482555cea4fcacc3a1db41200275293566000cc558abe3e145565273342ab2835b6a143dd5a4f6bc96c559, 0x503448002ff53c0c93e0d71a8b2a8980060a172704ea0bd3414f29e00065cbc9501aab14ca321646c56b58162a4a055887aa240006c15359338800508aacbd56dd5ea1746e72b1263b44670d0c10b4668bb12001386714e1, 0xabe31c7c28a412a357c508506c487eaf2410c32ac5155b082400558aac17146d5f1f0a287ed5d5e54498c2a0613452b59945c0c88085150005486bac8a280027155f2f265e892f05deb94a930861a65289b216461eab5816, 0x1a6abd8595003e9fc0789b020ba16f51a5d00006a13aa32b2957995a340006b93d5954640008c0489f68b000ac227d6c2812f2be0002db507562ab05dab25ed57a854f42628fd2010a5e8a830bac23f504afe51a1d0bd800, 0x61acd1150fb1369e408aaf616549150005a84a197ac99d2ba16cb0c1b281ca8ac65dcbc0dd9395361741027a4fea643b2e8000b509432f9d2172b08fe5e8ca986ae82f2b60caaf251407c0980f5d0002b0ab018c27d3d27d, 0x61ab4eb888b1100cd61332668262b98001ceb647f09f1f6cd2b98001b28aa8d8c62503f986a2cae35c80027aab2b198581432ca36b88002a40855780f02356400281560058090e752146c001281b23ad582d918c3f87fa7a, 0x6757007af303c22d5e08865c2313e85e06ca6d82191578000940d945546c6327aae4b65735733ba39d57ad51f2c36b8d5906cb199a13d066c114493e276bbe8d800ae44a06ca2aa363193d28d4fa1eeb9a905aabcc7c88c, 0x9b336a6dabc0009e1908e461ac715e0fb458a406309b4f4ab02ed6c1a6c2d6c15252000140ab002c0d1482900009e1908e45b2af0632810ba0594528d4fa1e55e0004f0b64eeb1c61ac847227a55e174a928152cb198593d, 0x18c9e9662c927408984ac659e4ecdc94f55cbcd8a8883720002e8164f4a2946a7d0f2af0002782503668db211c8a407f2d95cc3e55e0c65021740b28a51a9f43ca900009e150a7a5501744ccdc52c0c95fb069a334e6acd7, 0x9f6a71504e59a139270ce352000072aaf6165497a192a328a8000d9520350dca2aae4b556c8e7372001480d4250364dc8fe5986e400278642c70720fb5aab30002786423916c9dd578a04632afada178dc991330a6cdc800, 0x5705e43a281558221160001ce3a990a2a000364941b91d4ac16c8c61fc9e82ea2a1a94697a14f59e54810aaf0295b56ea90372000940d93723a9580c64f41756c8fe458a856f29602039515014adaa40c91955948a800278, 0x536a044408b584b103a29c000a5945d1661c5e98b82001e0554b00018d56157979aca8b13d08c0ba9f55905e5285399688857aab073a96000b2674ad465e4a1740ea62ec34dc9983baaf07f2b15e6a6d039916168a84e2af, 0x1d44a14e198376c8d6328a1ce6500fa89598001798c60bb4594027a9d2b24bca855b355d4b0163b61d14d4d4ace0819732f544a58000c60baa00bcad95e745964ce952cc394e17a52c00179a9c5380014e02004603d4e000, 0x132aa1618f9110b598a8e7538001568ea562af8dca2a0003194b28baca9e979a2c1164a16caeb2f2ac5412af0264a0004e90b88b164d5855e5e49429c4f8cb80f1280008b164ce9250b316997a454c38cc2bc322a6c94000, 0x5175953d2c62502313e85e1a617157b0b2f20d96ca9445422d4e0ea5acb207393d5980cc07835020ba95d93e29c1d596b081104ed5708b000ccd9a30a13222161acc0008a845a7d18d5953d2081a6c2c1b30d06a03c19b33, 0xaaca6d6da83ab017179a08616b184eaaf4f45e54088b25157598a960e8b317829727a0cd503320644a00013baac1714e29f5300cc193325980009d93d612a70002a3508b0819899664a580008c1105e89400018cbcd04296, 0x5573ad66000250a0eac55652d5857c30b5b0175042cc58e6628aa9600159475abc598002ac2095e68218589d55e5e4bd85d4f4a147e89851ab8d7f4d052c00145a811d622cbd8005075616d97b5f0824941280005ed45d65, 0x4f49e43b4d10015ae72b1c00082579a08ab05ed45979aca3ad57ac651a1e574000ab0c2d6c2082f2b3140acf18d5b56f2b8598002abadd9a8a343a2de00155e6a3120e8b74004ea528b3c0005d598b1eaf998534a36b5b12, 0xc7d901dd9a200164a8dadec1668a9babea68698225e4b197b036aca9ec632af2f2a526a14eaaea8e698fc06b38d7b0004f8a303ace3000cd1750fa1aeb5a69800ade1740b0245355998655f0715a41bac7668a66b28fb, 0xa2c002ab5585064a14b2ccac2ba02ed150b8af2698fc522b58190fa666af00005c55eacd6f4e1a22c758e3051f01e57b55e9a34555d09c0f0c128a8009c864a8a8004f138c7228d4fa1e6720004f13b27db1f9d6041484e3, 0x642a595e00059ca32af01063ea5800558aaca0c942965995857405d57957955d169d6a696f4e59c2c768892800155941d152f217155ceb5bca168b07927ac127209c575458000c6560a054c015562b684e037616825042f3, 0x50aa695e50c5bb3f58fd0d9fead280d09a0741e82d06a1c0013c507a0e0015a50a568000cb87a562c849d1946114340050f59945eabd189aaba26bcd963e00285ce5a1ac7670d115d00013c50e598002b785c612c10ca0fc, 0x5e855269800ac24a00b2bc18ea2d79d65410b195e000a1d55955ceb25005aac29a515396b2b1d4f6a2e888c6330af270aaf5ea1e98fcd310a3f156abc001586ab2ab9d734685cfc25005aac05c1d69ed458c6abe31ccc27a, 0x619464002f25b0822ac30ca2c002b092802d562af97b516bccbc8eb55e2751509c0f0bd0aa2f05b435a8150e00158494016ab155a872bcabe5ed4da8b5e622cbca0850cabd884d34542143a2f5578002b0d5f5e62703c2ea, 0xaaea8d8f09d0eac25671941f8c897a51a58146c0001003cc368d00032ec8d5f1940eac203a800a3465d91b1e13865161303134c780030459c3f28d000aca3193dd195eab6c120166194640056518c9ec7e89d592ac812016, 0x5143f564d1b2f2b66ac2090bc1707c5659c45398832b9b335e6ad57546a146309d4f60583ab0959c6507e3225e9469600750008242f05cabe31c7c28aacaa006327ba2d466add08ae0090a701665943d92acc5d13666bcd5, 0xa32a16abcd59aec4195a7b02c0915909810ac943a8002f2b64cbd5f18ea283d2b11aeab44c085118c959580041217863d5f51546542ac92f2b66b2b0959c6506b8fc5e0b686ad026453440b4d94f62143baac620002af8c7, 0xa323e44caa9656001822da2f40555005e02ca1559085130c968c800656b695d8865a0c4c72b2b000a9d5d8e55760007c89954ecac0001e620c9d8800003c0c989ada020c400051b2f2b650485eabe31c7c28aaca3f564875, 0x662ab2aeb27000bd1640321f2a084caa75521dd53800aac1716cb0932882044a85aaec414acd5518a826bb2b660c9c43519130c3d7a88562000187cd961e00161ab20ee05940d19000b6584994abea2ab2a08112cac3ba81, 0x155955ceb9a24a00b5615780da8728aacaa2c3a9985780028d9795b28242f55f18e3e1450755e5449044e2a28bc06a9502f4c9c4528513021592875000c26afaf25b35610485e0b831c7c28aacaac95b0166209ed53877, 0xa0d41e84898569574cc50d9b21d56727a1af43a868005e06e86ad02a1c000bc8c7abf585795640bab3d408c664a27eb7556506ac8110d364f364002c95eb57aaed0b571431938000ba5e4642f5ade088a9a9451aa0d89325, 0x2f60002ecd95165e540a0864abcc4f8ff506b24113250004a00b558578b60bca8118cc6185d5da1aa2eb2a7a0445e9161502a4bc2868009a35582e558578c60940165b05e5408c6570aae75d579a8c7e7e4fd9ff40681d05, 0x10aa0d3ed081d33a971294aba5014409e0f4c111500057ca2009a880015953dd589c09f8a72830f6c1d46adb1d28a80050daacaae75d582500595e2d82f2a04632b8aaf3518597b51759475a7a044c95160742a48a97509e, 0x62acb411153328a0d78885136b0ab60003301ec9cadb526a4c001bb5644e4a04ea5281741c28a5269f46c29300054eab5654f6a202e88550aaf8005654f65e4ed953560ac80b288000822b2ac755ea002e8c70449eeb0a2a, 0x41159563d5f0ba31c11294527590ed87b60ea35892e4001562b0ad85273a6ab153526002ac5615b05e6b205d5021714a293ad465cdd15261b5b00f95001e9fc1909b5c8bfc9d293001562b0ad80ba5e5409973745483d32f, 0x2a75597228510a1715b2be1ae0413e2be000ac50456558f57ca98d7a2854aab27c61a170192be5cea155d05d18e08ab6a933b632183abe00155842ab2588ab43bd5ea17432aeb335ce26c9d560610b9c0022a2a75595f179, 0x46e0012ea5e4b92e92e0005c956157953aac822b2ac70f5451781ba5c05406a8c758aa143b99410aab190d5e5ce0010456558ec31722802f2ac03d1baa28b900020858e1741127b0f558c4f1ba5e956591b21ad6b900022a, 0x490978002384731e239a444c48d22944648c97400237a8495000243a889480045390494921a4400150d2124300090d2224293c90800541a80948002544728e4002524a72b51c80046f11d1c000a808dd1b80046e8e11cc71, 0x8de9544c4de0011bd328bc998002378b29940027822c45800252906975310004e09c537cbf4ba0011c239a8a9123c2524a89753123689515924a520011ce3c2664c40011c2398f11cd2225d9949951aa5e4ba00224c55, 0x2987f2004a77366709c16080c84105be581e4bc9c00046f01a030004f043c8780046f165222694c33122980048897639c8318d56258a4a39c2de248a237c9c5d100046ee89388004e06f8df0004e02885100046f1bea7a70, 0x495154511be73cf940023773ce78002694c3315d100046f1652226c4c87f1080004c69ae631fc0009112ec734731dd37c834cc99569085558bc87c28a7449ac912638a72fa580be48f28a3944621e7c1c4bd116224455067, 0x4c732a620004c6962424820011c63422f4c732930a579031e0002444bb1cd1cc77906994635582709b108264744f9650c7848e2de579380009112ec7390728624a471446fa37a718f00025d4b93971bc0023918d560589c9, 0x4ca911364598ea9152826f8ce0011ba318951e1224594cc91537a5098933d34a4e8cf1c917c590009bd27a6b89b1d1184c40014aa26c4d0008de2524249311e3ba598f11e00047846120a652618cf31117c7800120648257, 0x8e69b2a0ccf4d68fa42480495500002444ba90a39c834ca9a51e47f90291ea08004cc91137c7748b1d63d264a800012225d4ca8e6244738cf31267a6949d11a3922f8ce0012225d4731ce242654d693e24c7446131000266, 0xa860012225d4ca9091fc8399e9ad1f4848e892a018004cc995222c84d350a5fcbe9449ac910be48ef4dc59fd0d62dddbc0333ef4c003cc8e491ea100040448de5d410009e08310600099a33a6f48a9112ea65a8090a3ac83, 0x4aa9d24a2740009952226c4ef501334674de91535d4394692a2aa2e9351f11d24d9995140027045c8b800467a8100e3ba664de91532a4499f33935d434771f126c4994699262ca94e48ce4b5440009c119a330012123a24a, 0xa8b33e6726b49b50e2ac7c45d51400467a8100e3ba664de91532a444d951666c5b9688e923c9a9448ba29c844c751400467a8100e3ba664de91532a44a889b2a2ccd4749d24a24a96891e514a84c3510004a395298e4a000, 0x4cd19d37a4522ccb4fad40488974f4106a83129e9c549068c5e98008cf1dd3326f48a911640c6328c543babb39ef4ea2545a9f28e3ca637a6001330c63842a1d586b158eddd49a2392f3256a47a9e002a04038ce9952224a, 0x4e353c000c61508b9d5c5516f504001063d1505f280048897533265328c543bd5f1f155e6acd761e2155630a18cbcaac28a9071cd1cc7727092de9c9a4e8f9535a109282c4e4a4a8b6288df39e270002a1be545d125f2800, 0x394bca815521744328a5e83547e099a04cc2aed5900099a33a6f48a9112ea65a9f2fe2cca34d315224545a9e001331163ea70d2225d411562b2a02246f50e7be5935506a1d4f89153c0052118d2724222f16f1c0511be, 0x462b7c005560b8650ee55f5beb6d59322020a30750e5576b41041ec58cbc9688fd5760002e010518396afd5918c1dd5d8860f6bed50331576002af8c60ee27d5d8865e826598d5d130b55428d5044b1998800550aec6aabb, 0x158b4072b13628540560002f2a0e8c9983b957d2ec598a89722424210c2b17daf49347a19695058cbc87e0ac000975334674de916252df8ee9940b51939e70d4087d18ceac560b775272651a6b4c716e3ca2e1580022a483, 0x48b53d35a104c648a2c8a98a7152244be944f4c5f247934e2e4086b16e68a2dbfd45c2a40017957666054a8102a059500a90015582e1940eeab8631dc4bb1662a25c484660e79c364e7b14b0ac1522e1d58a9000650ee0ea, 0xa821ac550b710126a011067ca1bdc190b0de0013c10b2160011c8c6ab11bce2a47753284589c5001485168b8000995224568b89b05600048897533265abea2a8a2f02a06518a8d55a41dc42aac56d5607c4673ea45937c77, 0xab02658d0855588e537c7742098e29cbe9607505f24794443ce51f07130b4588911545323cc357362a0778d070e42c002781a0340002444ba2b118c484731dd378b88cab7d3326518d561362104c880891d437442a0e2bab, 0x41159454a6f3e644de910b00043cf83d21520012225dab157d452f2a28bc0a81941f155e6acd761e2155b099634c546aad20eeab0631c31522b16fa318901bc85d439622a0e70b77561bc0024424442c8580048899535a66, 0x46f11d2ea649071dd2114c0009952254090a9b0632398ee841325437451e8e10a81542a8002394de99aac10f3947c1d4bd115491dd5c6f1540012254090a48d012654d89762410b8f49923bcc499e9a52747f88c8bc89800, 0xabea29795145e0540ca0f8aaf3566bb0f10aad84cb1a62a3543baac18c91132a5d2701bea00ac90a9b1011232268e4554778a8531081c07451e8e51c589319858a2f73d278501c27521bc0023918c8c05147473c2c4e2800, 0x2f2a04632b8aaf3526ca7aa241718fd0d5eaaf973a961cb451780d55aac104f150621595042d010ac268cb189f93f67fd01a0741683507a12ad12206fa80975214739062a8550004b8995221ea21100d1e269a842a800558, 0x45a0011bba33d40012f2308e9211241dc0009713145a22673a5a1cf0009751c26d4804e23a24839c00136a409084e0004548b49748423d4d49111c2468e444c0023d4d5204840009a25eccc558578b6185d565573ac94016, 0x70e001582d913ce0c001970f4ac1988004b89895dc598ea9bd22b0f0008b518c598acaec0047590a925168004b8989210c6ab09751c1cf3b875860a2d7586f4e11ea91428917c6139e000635581402a0f548a3806f917c71, 0x4c3240e28004b88e51c25d8a91dc635588f4728e2c498aa2c52c4993842a1d49ca0006f8e29c500097241a428a85323ba639949852bc529028bdc4800411595639793b654d9885e564ad68a55e1ab42d62d0c329575c1aea, 0x153151c4c7a5be725184558e296117cca4c295e408a90009712ec5490532930a57921149179c9000972ac2394705312ec54712728e1adf38a7263a4494607140025c4728e12ec548ee318e2c498ab1c458a5845eea6650a8, 0x3730dd50a574003871b5101c0013c11f23e000df0a23a82f8f53a30009700b2080bc172b2a0224642dea48095a7e8e1adf48d2e637c6210206d17b50939205d502c0167a047c1f3940012e208aca8e137c7729897501123, 0xadf57a842ab9d6728002308f28cd1a9be1442155656502c9ece28a93b89713cb0a18c822ac1ca7472ee4791f3fc03885bd445f202569fa5be91a3100e0009700b05e0b927a3f49c386b7d231063d0f30fd45c9731bd20881, 0x2c091581792a8b617a32f45608007832020c6c720004f06e4741dd0289ed5805d4f4a28cb55c612b1c3b1932a8ab97d9512aa09196a8351a214722b70280013c0c64f417409814adb3b27da909d6050000d51f4b61d4800, 0x350dc8141c8319579791ae9e82ea8b51f571631525e8774112fb65e6600fad901e8ac190106340500056d9c6774000141a86e53d8e41aeb607e2f429eb40aa0235615880b56b5b8a40720004f61753d28a51d57163ce4, 0x82aa3c0027822a454005328af14533a8e8eb21547a8e0008de9945e8ae9252644c51e0011ba8ea651792e45f8ae8c51d48651c0011bd328af14533c5e89515924a4c898a38005219388be27c4b4a0930721dd0008de350e4, 0x89e9407252aa574ba969150009193cb0a8ecf252b9f39587185681a750d3c4780c05f0e94800048cc550485e18f57d455654f631942b0a5e41707c4c794c454e30ad73a8be3b49c75095cf406611f0a8f701a7fad3cd502f, 0x3d08e88aa9045e8d23b115000b1627a503e6391e4d2a51e68aa8d5276d54c339c673aa4000270aa0a3c002463baa3842abdade1700800f10c921042c74729094791522a00120a8e48c215561063d08ea60d3122b4c14822f, 0x708b403188f28a069ca95a2b2ba87e38322a059dbb693540be0a9aa0009c0ad15a0002155e9caaba3a56c08655c355690d75d5595419797060593d89e410b1ccb9120455bc2e010acc9212e11a975231231c35bf170ee906, 0x482774831e84746a8d5000460918eea8e41159563aae58a4f042abdade172af50ba187294182202159955ceb9f93f67fd01a0741683507a1342aae80f6146f85155f4729094822f8ecf251a2573e67c8f74c1958b48568e5, 0x9f93f67fd01a0741683507a1342998a8c028ba9c18164f631872ad0460288df0fc22a918749dc4b8b7cd545c3f51e124c4f45f271f2ba397647cff3d43540012e2df10aaf6b785c020822b2ac755cb149e33151844923230, 0x1595041237472ec8f9fe7a87cc0056541080891bd4246001852ae10aaf474ba937c289182463547ccd50004912324f24945f2b0e30ad73a7cc0056510aaf4e5283410b1d572c52795beaf50ba195742e02202159955ceb, 0x282a4070006146f8512303b89210456558e2152e2bd55d5bce50e9abc17141aab9f942c080229d73f6865669ff57680d03a0b41a83d09a14ea56293c662a300a0e55d4b407e38322a0593d8c63552e8fd2493e71d62c814, 0x41159563979663451781501aab152e0855101dd5611a01c038000852a6822b2ac72f2cc68a2f02a035562a880eeb0d5955e9a35582e01051839568086a17432aeaea13c265730fc706aae75b873b608a2a4834841bc071c5, 0x154001210c63842a00a1150007505f3ac028002b280e5c956157953aacb9d3da880ba2154280e000822b2ac701cabd400e80ba04d3da8c0f403800208acab1cbc95366355a8a00e50a174638224f627941aea13e03800153, 0x23e7f9ea1aa001344bd998ab0af16c30baacaae7592802c5e5408c657155e6a4d94f54482e31fa1abd55f2e752c3968a2f01aab5442b09a33595044ba970458fa8aa4b8988e7c5461e03891c558c28be4511597847cff3d4, 0x99e4211ea6a48d1c8ed8004b9151311aa8b2c3ce79aa0008de9945e4b917e42a2d88e97641a428ee964e7a308e08be48c984c273c0049293298ce78003f49722a26218caf973d6541156091a38492771244505bf2008acbc, 0x9654ce9b537a7d4e29ed3ba787cc0044d9721deab05c9168bcd14708c54869928f20478ea8b80788280309483da06dfab9834832da2346072688002700720e40027819632c00278204408004858acb7d18a5d8b48e1209ce, 0x4f4c2eab2ab9d6ae2abcd4a241718fd0d5eb3455f2e752c46472d145e03556ab0413c54188565410b4042b09a326a8edcb938a2cc54a4889a6896fc718a117117a4c4a039290a8faa3548f9d53354002a35219734fe45a41, 0x4c5151180c657c289739bf485594edcb98de71459ba11528bd2448b9391e4e1adf20c7a1442334b0eaa2e3cc92a9040dccc14ae80068e36a2034002df475171440004b9151312421544a00b558578b60bca8118c5eccc4d9, 0x8002ac1bf1447a80d8004b89885512802d5615e2d82f2a046317b3313653d30baacaae75ab8aaf3528905c63f4357acd157cb9d4b1191cb451780d55ab595042d02a0c243b885a326522a1aa01a03a2cb0f39e0340025c, 0x5a004007885a32c60ee1d618206c528a0758708e1c804932e4d10b31540012ea384b8988ee0c14855616c1989b357c631ea008700de8a58e2eb11786615038e4e1b405823e098a5001206392461c60011bb4014a00138004, 0x1a9751c0aa8b444ce74cf4dc9051680d0002a806a5d4709212e2624844a00b558578b60bca8118c5eccc4d94f4c2eab2ab9d6ae2abcd4a241718fd0d5eb3455f2e752c46472d145e03556ab0413c54188309328c2ab2a08, 0x63f344bd9989b29ea86af557d4498209ea28bc06a9506215950405c5cea5872ad010ac268cb189f93f67fd01a0741683507a12ad006a444ca1bd2ea428e62aa01a3c4d3204068004ca912a04859169b11e4b51540012e262, 0x13d451780d52a0c42b2a080b8b9d4b0e55a021584d196313f27ecffa0340e82d06a0f4255a2650de90a41c7348e46601d4490a9b267a3e4d750c378004789a6391190015615e30b5b05e4940165023195c5565573aeabcd4, 0x8b86fc5128e7383cc4b44512c0013c0f31e600231c504906a80047f9188bce12301511c238c46727484e01722acf60d10004ba036ac2bc616b60bc92802ca04632b8aacaae75d579a8c7e6897b3313653d50d5eaafa89304, 0xa241718fd0d5eaaf973a961cb451780d55ab595042d010ac268cb0413cc627e4fd9ff40681d05a0d41e84ab44ba1bd2e2574c5151214774727715da4624480885cad958920891c615af48a281a3dcd389180b2346896f9aa, 0x2104200023748911d2e45a8a8904d124621133d36a402711d12410800128a564ad4d533a67a4d3440011b9234ba91223a492460022a44849648c0000d9a25eccc558578b6185d565573ac940162f2a04632b8aaf3526ca7a, 0x9412b8f411f3fc42e56c4f490448e30ad45ef49d41450347b83339569cff49180b30b0880f0004e0504918005b2c24ca55f5155954f2ff54e48d95a8c03c0c989ada020078002b1504078083132460012225c47076d5d923, 0x473344bd998ab0af16c30baacaae7592802c5e5408c657155e6a4d94f54482e31fa1abd55f2e752c3968a2f01aab558209e2a007988565410b418487710b464ca3189f93f67fd01a0741683507a12ad0df8a2460e8ceecbc, 0x48c8e66897b3315615e2d861755955ceb250058bca8118cae2abcd49b29ea8905c63f4357aabe5cea5872d145e03556a8856134662e01e8c66aa38a4845f1f88acbc23e7f88581e0008e1222524b9150ee2df38642006a46, 0xee2168cb189f93f67fd01a0741683507a12ad2afc545be0788d1fa01c92638cad9584e1179c615aea050066151270831e811eede151ab28a06a0ab9505e565b491a00113d17a348ec4e0002384889492e4543b8b7c8400d]
private def c_0_1 : List Nat := [0x4889712945a226739374cf2820004b2523864212100d4888e1232394ae9726897b3315615e2d861755955ceb250058bca8118cae2abcd49b29ea8905c63f4357aabe5cea5872d145e03556ab0932854185565410b400800f, 0x58d044680046f0c8ac80012c949212384885eccc558578b6185d565573ac940162f2a04632b8aaf3526ca7aa24c24ca5145e0541854d10b8c7e86af557cb9c0800f10b4658c108386468eb9413b83040dbac14a2808d000, 0x91847d244ad3fc42cd100089d1c238912a434a9479023c7546a93c100b54ca281a0fedf45033c67032c5280047091116a5248404007d585b06626c8c63ae504ee0c1036294503ac37a70a4f22f8e111a90a8f11b544ac805, 0x4709112925c8a877116a3995b13917c9e22b2f08f9fe2166ac002384889492e4543b88b51cabe460e8c074bc91847cff2482172b4d50004709112925c8a877116a3918caf9738e55ab595042d0ab070a4f22f14ae8c074bc, 0xaa5525bed54a96282aad4d0286fc4b000977538df8004e151cde8008c72316f9b40008e1222524b9150ee23902003d045581504565e4a023e7f8e30ad7a4ea00d1ee45ed39ea4468e00b2994451e64540055818caf9739aa, 0x57cb9d4b0e5a28bc06aad5612650a830aaca8216807710b4658209e6313f27ecffa0340e82d06a0f4255a0964888e12925c48c9088d22d11b150ee1a23546ad2411222b278da22f4931c238caca434aa9928f37a40856d51, 0x1c0011c2444a4771210e55aa31852c4e8e11c489521a554c9479bd20478ea8d52a92f06a9d54a961feaad4d6fa6fc5001402800006cd12f6662ac2bc5b0c2eab2ab9d64a00b1795023195c5579a93653d5120b8c7e86af5, 0x47091a3b25c4a5344bd998ab0af16c30baacaae7592802c5e5408c657155e6a4d94f54482e31fa1abd55f2e752c3968a2f01aab56b2a085a05418487710b4658c4fc9fb3fe80d03a0b41a83d095691515da2f028038d501e, 0x250058bca8118cae2abcd49b29ea8930932945178150615595044d10b8c7e86af557cb9d4b0e55a03543b885a32c627e4fd9ff40681d05a0d41e84ab44888e1292468ec038469083ae504ee22f1820500d80e00025806a44, 0x360012ea5c8a89880b1795023195f2e71ca3556ad65410b40a823948c7715dc762448091790b88d2b65644f2e4448e30ad380f49ce9450342885034e14b1c1c980ba42559ec0140002580697b3315615e2d861755955ceb, 0x578c2d6c3182f2a04632b8aaf3f66a4ff63f40681d05a0d41e84d0d2f66626caf54f42155f512a28ad173b095e0a5872994a321dc6aad501a2580725d0de9713145402806cedb0f8b273c068004b8989210c657cb9ce28a9, 0xad01dd8487f000036af12802d5946aa8b5e0660cb8d759c1bc002cd5581dc0f000ab03195797901a4a00b5564f40380a561536c2cc8b25036002af8c758ca4c0a00018eb6445a8b1d60380012802d562ab05c5573f268ceb, 0xdeb586c8ea562b684e00d001560bcad855e35873aae5ae2683780001b57894016ab1558632af2f2b3c0dd655166626cac95eca16abb1f9aa2166bcda9b6078378d50ff465843095ca06c004dc9bb3783f87f000bbd5acdf, 0x4109e98583601a0004f87b0ea1fc005580365e42e8380de9e942d5713147d71d209a82143a2c90ea3f579b0b4101bc005580362758588a2f421ca82ae4fe0483780055eb604e81b0004a2ac01601b5780da814f65e557ad8, 0x454501962a265a07d4fa92278234001790bab3c3788d2733e14d86f0005e42ea8159f4203788bac35b946b0b1a6234001790bab3eaf8c79b35849caf2ac81bc00556ab04a006adb56406cbc86f59ebe14087f18ca2d79d65, 0x11a0006356511b421592db13e3f43fac75168202eb0b501560bcad90fe0006308d55e5e46c2b25b627eaeae311a002750c6ab02354a2d90baa006c2b25b627c468009d5594bca800ba34d45a09abf585712f2aba821872db, 0x5362800027a50b596abadd5173503db1f5922144b00001ab65582db56427c46800a100503f8009d53ad55d5e0ba1bd678da4f6a2c6307f028501578d311a4f14fb090224fd91a950260500006f18cabe75292022b5d57287, 0x56027c46d61aacabd85a0812c1753d285acab1eaf87b534c9c42b2c63ea89969505d2a481a0a90015858589f59e25ab20a9ad6b795c09600027c115645ea294548009d227c3a30e4fd384505119cac7452800ada178c887b, 0x5903a87500061ab207f10b000a84bc8d9566b206993a27eb61805612040004680d5b35855855613e2a47385d1a6b3d6f4e1a22c758e29bac957d790a90009e9400e91ceb58730d555cb5c4d8e70003a06b9ba1ce00006ad9, 0x5a84a0002a15fe4e96411a2f235d67a8a0ba488002b35b034c8d000abebc96356118eaccbc8d759eb656401632e04991915000b1d45902040cbc8900058ea2c121020015951610259e1741227a566a286355f27aac17990b, 0x22aa2aaf93d224bd16422c1fc091799150005e6b28d7224b51641152a64895688a1524540007a27ea055833102405991922000179492ee1d444aaf91541048ab08c7618acd4500d9c44a075000abe5016785d566a286b953, 0x2409010316244002b0838068bc96bae927cbd48a91500157c122f3ac20e185b03326454002b3234176b0acf18e551798ea0001794905c5dc3a88aab32341746983606758567aaf66831c1909c5169f06c8330005e56785d, 0x542bb875098524171512d1650350192d666800d4d823068bcc018004121ec1a0034f600c0027800600c00305ac44e8750005dc179490335443a8bc95259e45575922ab00580955f616c516bb2358d4087d033000bad79816, 0x2f20cc3c8a9066002b797927ca682ea9b330b66b0d645e40cc004ea9d6aad3f557542bb819a8d4fa2603a3059f23aa6b13a9f536042cda61d36c01b2a5908b06a4dc5521ec5008b06e00c004ea4fc0cd3ea8d0e93e67d085, 0x516820a8cf0aca358752c65a6b596acf22aa36679cd3562a0a7a0101f40013c4f11d40013c4ed14000001cea9d6aad3f28d4fa2603a4f99f4215870330bab3eb6a9b4f757c9e5651aca65632d303e0cc004ea4fc1d1598f8, 0x5120808a8001f4175598039d53ad558a09dc17150a8a1aab586b9155353ce784f21d43a8004ea52ab556b05c5433d2814f55b53d8190fc9eebfc8a80006600e754eb5562827705c542b3cbcab323434c1b56155e31d79a9b, 0x6175857982402aa48092d755c268090002f2b3e7513b538a7d4a81204005411b1502a000018331f4175599791d557c9d9154f43195800d27cb241211a006000bc9025e7596b0a7a18cac2ac00d61654c8d000aca35563ac5, 0x9c343e6809810abd40a8009d600d558a05c53bab0cef412bf80a0009d53ad55803abb5796d812028acd450d8006002754eb5575796dd5f02417567a8b1b40480055f9d53ad55d5e5b6c39599791903609f2cf4f431958558, 0xaac174630a92f20501989f5b6b7aaf0e99c34458eb1c53757d6356360cae80983500034eab0c65062a4bc8140ba82579a9b118054aa32f2a22214baae0220cc000d35075582e298026b816d56b0640d672b3063aba288acc, 0xecba5789511b00016d88d5645e40d8c80015602e8d30ff5594183550ca053dd572f35940a2dd111352ae8ff19005668319412bccaa2fbabc8218bac632a0d40055d1ff472b8307506320005579a94418f88800034c3fa83, 0xabb459924e80f23aa73ae09cc5518eb17a22216708fa00065584aa0326041910ea0013aa75803566aacbc8a059eb8e774ef1f159c1a2e15f84ec500001b0b706d00001aabd6c0c6ac2ac15cb0c632822aeac65bb34d6209a, 0x5003187d4d41f0bfaab879a00a367fd5d02404800012a1155806adbabd3f15ccfd024000632095e68214180d1f4a343a079572bc8c8d5a1f40006328301a3e95cb195bb5747d00001ab64bca095e682141d560b95796dd5a, 0x15857955d5355902e979536b6069a7d0f6261431220013827c07422a0027c4d41f155d428fa51a9f43c8fa001352abd589f0a14632b91f157d4d85ca11579418125b61e6ae8ea64664d7e29f0683e80028301a8256c979, 0x500a28635654f6488005615b1561792085933a42e27e9c356e88b1d9ca6455912813e1741c2b0500a29521291cc21d6b2c21d02258b928000c8d8b3220203a103a98518a449f92958e4a4002b25b61d2702860f627d79928, 0x10e9e6b4a985404fc948001f556146a7d0e84e48ace150a04a888c60f2c75582866385e56d922250002ab5615e41741c2805663e14188a9a0489522a366021d612841320d1991220013a6aeac92455856c1281309f41c0d3, 0x2400094508aac170092831f44a6af8796243fd532c72a664c3b156ad63a991812000aae85ab79d74316f0982ac0014f820068bc4a9800ab03195817925142009561aac17141a8a5e559474a081144a53dadb58ea9073122, 0xaaea14632b001b4207d2c929c3a8940000bca6aafaf7536090750000243aa8428d4fa4e47d0f855e1e4090000de4e49f4f85343e80055601aa0c750c65605e56c01bab5454750005002a4bc8ea0004a284283024a0054979, 0x1aac06320864a9eab2ac703c355780d7a28ab43d01e0004a0bc8a002557c8d0c64f5594812c7ab68200688d116b6474d6161622c0055f11758564b0b32c22c001282f2280092b0502036ad91a048468001791400482f4d4, 0x73fe805579a8222ad94e2a60013c4fe27c002b2a0858e5e406ab018c2a56c91a2535748d000a1c35ca92d42520006a89b0eeba578950234002afd615e4b1161ab513c1e8a82f465c2186a8002f2236af01e32207800179, 0x1d0b55908e61d0000a993e9fe00e8008810aa0eb290201a55aab5046405e4bd2b05b231a872bea281e8bd00029c2140688d506ac16c8c6ac2c2c738d32f4002801565d8558001565db404444d4a06558002789a45580013e, 0xac95b2ad3726500015301a4fa7f8032ad55a823200b9400445579a941683507a122155a283aca40aaf97a5003195827b048c32b0af25b05ed782ea56c4f01b80f068ccd7889910eb0cbd80027e3a1642ad1125ec000d4, 0x5003193d824070c30bd000564a0c06a8a4f557c63102560650bc87832e1d9849965b02704d3023300015aaac1ac65c0015327d3fc01d001102155928301a5ed4527aabe318812b03285e6698785b06598487656aab06b17b, 0xadc538812f263f585428755b23198f28102c0580008b515594941791400482f00d11aac16c8c6ac2a14548e75e42210401e58f3f1903189fa468bd2beaba1e9c1d145d439c0015327d3fc01d001102154180d2f6662b297a, 0x9d2a502e0c6516a6ead8a5322a0e688d3020c2d5c1525828b19508b1d639dc18a50008ad458fe4f8b209d2ff53a0c87380027a42d7da8b37622c0032965e26ca92c45d42783a8001400482f17925022d455651cf4207d55b, 0xeb59557a7b18c39c000da0ea2940000d2f2059582d90ba31ab08a963003aae875000a0eb08d36160883a81f2a003d7800e01c000bcce9528c397a80eac2296af87b5e5590a955b65e5415aae91360380017961c03ab0af5, 0x1745497955e0d469a8d1d75580a015234365432c25ac0cc4d8d613eba40a8002162a43a17955e0d469a8d2340002e86f0feabc69a7d51a4540a1391f4a6c3d90b000a6d409401f40013da8b0f63ac0005d06a322af0a5, 0x2500012e17909c5b5b591a000174bca5308e59db40eb000971312424bb15137c771b2531c49c94611552c4ca4ae98640c5245e3640025c4c476e2cc7539e9146c800aac1745497955e0d469a8d0280566a29baae1ed43015, 0x5a835168d1a56a8b14587713682188acf9752e0d621f49213db58d0290585a80f7298848ad2307bd22a4009145eb7dcac090c2530000d99749252ea5c8a898a30c5045e84d6f99e1c727a4ebf040085894443298001381de, 0x93afbd00128880530002424248c23f48c8f28bd0b9a346698e233f192a8009443d2f60013c0cd19a00006ad9ac2a0c69b0b044ac0072f006207c07a5d4b9151310d93b814cba11a1d75582e08dac8c94c8cd163157560952, 0x1ab66b0a831a6c2c112b001cbc01881f01e9752e4544c4364ee0532e846875a39aac17046d6464a64668b18abab04a92d41a8b468d22c516b3ca624695a924d3848436da0a30cd69c3dcbdc4e8c66d117a135be6790b0e3, 0xac8c94c8cd1044ac0072f006207c07b18abab04a92d41a8b468d2b513682188acf4b898a2a0d94727715d8532e83ac8d14c00527e26cab4466c90915a46091a454ba45e6b10fc527c2800a43f4290002995340054d401000, 0x4ca2b109a3133d214d126c4211e9d14bd34e86d119b28086a8002388ee990d100048499aafd6135887ea0217347048bd8004ca9751cc679891205623190a9b267a4e4d311a3922f2980012ed560b823406ad9ac2a0c69b0b, 0x4845323ba6f4cd57e68a17346331112191e72ea07a4734e69a563bd3050d46e4768e4984d30004de99aaf80fac3048991a681e86c7821e7792b523cba97212cc2c3700c371b08cb199270660004f03c0780004845323ba6f, 0xac26458c55d5e03516ad5f594ad43b89b5aea0eab05c48453137c772f66aa2a44834d214d126c4211e9d14bda8669d0da2336485a07c170cc91e5d4b9444928b541a8921b9173989344b4d30004bb584c8b182f66aa24454, 0x1f2142a26c0342a92391999e8f935d4303400132c854d88e537c773448423d3a297b50cd3a1b4466ca0ba479752e51124a0965a9f641a8925343703b2b48b9f9b3a8f80683036f034001380600c00013803b07600132a5d, 0xabeb2a5d4b94449282596a1992682da69960842a1c4945c16c0026596a9b02dcb06d85e229ccd4c69325185b0008e6b09916313450a9a1198330002658068f13491990291c370004cb58469b0b045574a92d41a8b441881f, 0x4991ad0999e80c168002654d31193aa398ee9bc3b89b59e9b1084b697b50e50c550b45e1119b245c8781d95a6b905e3e0a30d24c0223390b40011c86e8ee9bd329919a358469b0b0440c40f80f631574a92d41a8b468d2d5, 0x59f58469b0bac826d6b99163157411152458a2c2da474721ba3b8ac1709966883103e03d6a0d45a34696ad5f5949a42d222494332508532e898e3cc9a2ba0fdb285a00099534a751588e537d5fac216a58ca24d669d0dcb6, 0x35633135a638a6068000cc96233000543444928664499348b8660008ee9b0d13a23560012ec734731dd37a6529b2fcbc26c354002674cf9071cea254396a8ed23c7c942934bc0004ca84135ca299f3352614d00097641c73, 0x6ea028002378625f0002702f84ac002702563300055fac284ccf05a0b60011bc0a0b40012ec7347320d32d611a6c2eb21919a20881881f01ec62ae9525a835168d1a5aa8b145d5f5941dc4dad759e068374770b691c2d1aa, 0xa8881534a6f4cc916b219163087cd655d2a4b506a2d1458a2eaf81f01f345080532e89ae254be0b602907026824d68d099b2465693a3fa074680050003f92fd30a6998a0e8005405b35842d0cc25666dad17c7b40e805189, 0x56a1dc4dacf4ba52132a6634d20e39a394de068d621f48b502a206e4d31dc054bf97a689119b283491e56cac88d2a12521e2c81122ac177d40ecad0692dece5cd0a10140012ec7347320ea006e8eeb66b08d361608818a65, 0x4222ca5d8a80980010b0baa0d5b0d355e5e5582d9ac203985d6404407818ab82a00280d000aac1704680d5b3585418d3617591929919a20895800e5e00c40f80f631575609525a835168d1a0208b145d5f252b2955568, 0x1b3ac3aaaf5b0360635611fb5955cb0c5ba9ed418240b61a5952ea5d6168002af5b02703480001b585860c6560ad962154134cbd749510b60007485a0b40001a9965141680045428214c001db04c0e81d00045a8e06c83a, 0x49d1626722f477274840004709122845c4923f40023849e9daafd614889492e03a0a6771212304241d63ca3398f30d344bb36488d2f8a133c66a09a178f49252845c1b00011bc0b142001182358f21d40056fabc7282d2ab, 0x2de5c42926851f33aa8a4e89c8be3f21607e5760735d0cc5199f3ef0e005db79740009c00b8170008de3216f0009112925c0746c9119412a8002afd614889492e03a0a684ccf0a12820011c24f4889492e03a0a720256a46, 0x4b80e829a384ec93c6c17451c94256c5048c93918a1333c5522c47a2de8bd1b2329173050f9ac36e8a2040d80008e1279791a758585d641b11341103103e03d222524b80e8299dc4843f518a1333c420241a74365525dc8d, 0x3400011c25051c9112925c07414cee2422a92ee4696f2e214a9528fa67546a9536aa75529bd55a705d29e53d2f866e568eb36c898a099b0008e12224649d4fe2c19b0009c29f17c0009c29d9740005e469d6161759122252, 0x45e8ea4e19b00066d1c2504889492e03a0a69222da30374919274b4374002afd614709112925c07414cee2423bb13d17c9e42e68cd01a69766dcdd0000a45c4759b700157eb0a2636d04cd300042a88cd01a00006c8d0c13, 0x768c0ad35345f27a4e217346680d34bb36e360002384889492e03a0a677256cab49269d0dc5c96c8c50999e2a8138b6c059768bcb88528fd2741f95d6c06e8002444a49701d053470940cd9ba95b1412324e46116266c80, 0x3800023d47548468a38c4f4601164000f08e7000000f076569a99ba0008e1222524b80e8299dc2a92ecdb9b644c504cd800abe34eb0b0b0440c40f80f2a05e6b22384889492e03a0a6771210d833733d271ba49059c23c5b, 0x616548111916315756a0d45940c40f80f9a28e0ee2424466c8508cc256678cd1598e202c1d9c01a452ddf0ee384f85eb1f748cfd0ee9888b87000016d29323243bf4358708002781dc3b80049e45ef80b6961918d49249c0, 0x9f13ed91d6b022002b0ad82443183da800ba34d41a7d28142275294244002b0ad8ab157d58140aac4894327bacaa2869a830e82617e92200090ab09c3418285f00cc38600209be725a70c005328a27080025c0a7279178d3, 0x3784f40048d2df524de89e00126aa447d37a680b78320006247041a026000bc85d502a3007a2b0223f97928b2a407d7cb2f0ee089622a00f6044001790baa044f22b27b571458fe4f8b201094f616c9869813064a942e011, 0x70665156a8b1a957c3b9222f6aa96aaf2a2635d0413a4f4b406981101413c8d2386d68e5249b729258656b6848d2e0d60d06a004dee0070035281909e364fd0a00832b27a847011000949215612564f603c3841850000270, 0x5e0bbcb882206207c07d560b814a68b18aba4a4a92d41a804045aca61a8b145acf386f80db15a022468da032000bc1779714c490a2a00d560b64630a956a26d74d5611a64685a83070b3e72b1da233868655d9a2b5eb085c, 0x6207c07d560b814a4f22f9a2c62ae9292a4b506a010116b296ab0d458a2d67ad70645b4990d091813c089b6142d206612b7c6564700320005e406ab018c2a541ab5136ba41c0d3ac2c2eb232511a6455c148470970299dc, 0x61a8581c08b4b8ae0a40534188e0ee318aba8b145929410c4567a17484bbce01c2977234291710648987591a901231248320005e406ab018c2a541ab5136ba41c0d3ac2c2eb232511a6455c148470970299dc5e0bbcb8822, 0x10222c020391ae4ba0837541802cac839000cf5b08a71ae0004d88b19835e03b724188bdf408b0009c0ab8d7000ce9ab0a3116001785612f2035580c6152a0c69b0b2a4236b2325323346ab05c56a26d7482206207c07810, 0x4726466880fa341deafd616305c65e4a095d23d119b22960e4d61330d94c801534a4c22e9b537a725d29e53d2f835c1d95a424ce8508610d80029923848918238248a7f2b5230d700148e9288b00094922561616fd0fb949, 0x28020c301ea072000469919a2036ab05c979280d9007834f70701480008e1222524b9150ee24232334407d1a570abeb085205a02e5e48f3640e4411402b27a84713300062099bdd6d602c910004709112925c8a877124a42, 0x9a24a56500a48813c362384a49722a1dc4929091c80fa34b543b89b5ae48899b6b2343acb0cad6d091a5c0d06a03dca40137b801c00d4a07326aa447d37a680b7801000949211919a20e4d948d2df524de839000abc1cb71, 0x2ce911242524b80e8299dc4841763883b4246e9234ba97087cd6032812668d31b795c00400800aac17006ab05b223454a8359e34d57d6161759192a08322c455c2c101cbc15a82206207d8c55d2a48b145ad41a8aa968d5f, 0x3472741f95d6ba0040023848838c07a524b80e9214bb91e6c91183f2bb04daf17f48d0e25c361016380d60d069004c0055fac28e1222524b80e8299dc48527a4e217346680d34bb36e028005560b8034bcad901e66d1c047, 0x976138b69710a4d54050001a6abc069795b358585952aac1701103103e03c0830d512ac2b23250b44a56a0d40ba8b145d5f5945416ba384889492e03a0a677167a4249059c2399b0028bc0523042d18c278132e2148db9a6, 0x4a49701d0533b88c4aa49d9760fcae9710a4d741c8004a49112e03a0a68bd1c44d8a03f524a4c51c39290a8fa57546a952daa74b8f9d3048d4c63b4c04ae04c002384889492e03a0a67712103b46056a3f49e938918d048a, 0xac2c2c1103103e03ca9179ac88e1222524b80e8299dc4848bc0544d0268c4cf15493d274e14bb91a5bc1f95d13c5c429533a9552e9b54ca6f4e0ba53ca7a5f29fa468fe120d38396e8518333f567c05c3836f0140011c244, 0x2df27e95a4ca5b4c6975300d8001222524b80e9211b244704c33000919201248470008e1222524b80e8299dc0ba8c4aa4bb2e21481c91a07e8c2464804920e40044e8c29181f8004889492e03a36c898a08390004eaaf8d3, 0x95a91a314b809e87db58111a03dda80110009112925c07414e388754611e519cc74708e6532890baa2cee17959e909248488b92e9b406c48c51898cc9956dc1fda5719a18495c9569ccec940f71c020e0f06c000a392fc8d, 0x6aa044002524889701d0538e28c02ea8babe5e406ad91a758585d6464a9091c04742e68c331a6976044088002f20356c8d3ac2c2eb23250baa2d292444709701d0538e28c0239a301f5582e03b6b004186a123b8ac16786c, 0x5945411c1dc484044691719766c9118a1334184333be42e0c87748008e3d29088b8f69242716d691499cb06b022002ab05c01a5e56c8d3ac2c2eb23250baa2c1103103e03c1cc712b40ec9d2081a8b40a81524880442716d, 0x554b41868d80020281cc714240442902d0172ecac9b2256284008004889492e03a0a6034bcad950634eb0b0b2a55900f320aac1715805d01c0881881f01e04186b25630ac82d22c516b041cc71424569182d41a8aa894d5f, 0x9a0028002b232957808800aba260ca00a0015582e00d0ba05541ab256cb100d0d34888e1292af4b85e41d053560b64ee09bac203985a08ac8c941115203c16818a2c5a8c818c2b82525400fa8b582b5c07d5f0ee350082ca, 0xba0046327b560a1ab2979014b6c0a81a506650088d31b40040005d18c9eeb28855ea1e42d07458c8b1830210340028b888a3000c0a800aac174008c650d55c06ab02f29ec0551da3f47a9001113a06c42ae206a34d64cd4, 0x410540dd93b58eb15788fb05a002b0a08616bc869a7d51a2304f99661c07c0000101a17557ad818d5853dab0619595042c69a606c1b283034002ab2ab9d6a0d4680a9c2a1a8887b63aa6e7281100155c3a4d401400006d56, 0x4889492e03a0a68e007d6189d1c63804548c84ccec588a456450a4e0080e4d834909c4382700046eeec270004e036c1c8004889492e03a0a690ab08c64606f8521593d483019413870604c049e06a000d90710e72f419000, 0x448b0108017065496d32056031894af02a0cb8432a81caa32ab0c812cb0e810fb5e2c2ab232505a0382e00b05c0d4270610271407ea500cc001292444b80e829a2f4855846323142727a4e9593822a0bebac1420c830800, 0x7741c4002380271407ea50026001222524b80e8298a345e8e0ee242ac2c2c6323037c1b24f47e938918d04bb914750ff9f906a7aa1122606461e008700009c0f206c0009112925c0748e02e8e702234c0681a2f2b66b0b0b, 0xac88bc519031c61c22681346284e4f49d3822a038861314380508732585f8608678fe120d3b790c20011c85d08a595bc9830cee3c3380046ee08398004709112925c07414cee2424472ecb79d41ec675d60710641c400237, 0x64a0b410d561902580701f0b91363803fa434c9479bd3f3546a9549aa7552a5d55a9a72cdf9d43fe13a17a2609c0011c2444a49701d0533b88e6b08d36160b4108c604454197086550395461925fe175458fb5e2c2807979, 0x1488c11c1dc484319130c12420d43998c200e21df0650c7270388004709122345248c1c0002384889492e03a0a67700080d0ba39c088d30345e5c1ad9ac2c2c1122c2a4b69902b018c4a57815065c219540e5a043ed78d64, 0x34e230002384889492e03a0a6771215616165407daf16140b46318c3a87465da234bf3243187b20ee21df0ba3004bdd6b942ec20c002444a49701d24293d270d007b0009492156112029e09c9c0c618c002444a49701d053, 0xd86f91c1dc472084630865503954605d5163ed78b0a05a03cbcd641060d4f5223064210b7c9f1192b43392a11aed4338004f03244680047034c2e848118230002444a49701d0531486f91c23918c0d4f52264460ca4fb79, 0x4585497802d002e0d6d320042ac0631292a0cb8432a81caa30c92ffaac3204b2c3a043ed78b0a01cc615c01f5573ac3306109c1c0388671c00d5118f6976138002444a49701d0530ea8c23ca3398e29069d61616088a832e, 0xc68bc838700e23825038877c7184218025effc353932ca4c29544b06a001222524b80e8298a437d58585a383e47711c8c606a7a913032108ffe1718406a001222524b80e80685d1ce0446981a2f2b66b0b0bac8c941128b, 0x45e28c818e31c018c3986617a19c0023774a198000042fad14318004889492e03a0a758638c70426674508610005e56cd616168e0f92444a49701d0533b89091c9501f6bc58502d7065496d2b018c8c01a98c3a92ed1187b, 0xbe1a81400046f030350003d40101cb35072002b0b0b4707c9222524b80e8299dc4848e46306145e28c351ea2fa285064138704f4c0c9d0c2000608847ff0b8c206a0008e1222524b80e8299dc18c630059d43a72ed11861, 0x3b8139241f206b16d2786705089911c9f977234b79ff51f0baa8d5238d54c140004709112445b49f585859f24a49701d0533b8908c92ff18c184d90323632ee4696f3fe9a29528f997546a955338d080788281228681c88e, 0x6a0e4002393e471a17035000174738111a60340d1795b3585858225168b0108017065496d32056031894af02a0cb8432a81caa32ab0c812cb0e810fb5e2c2ab232505a0398c2b803eaae7585c4888e12925c4729081d053, 0x46258645b6b098184002654b89881d0541b29791ca5d8a85e42ed4a9409a26584e8e08bc7197208b2b124848499171b42312c322db584c0be0011c9790ba114b2b6808a00290a8f09d54427000a426f6a484e0008e65544d, 0x34cbcad9ac2c2d328d94bc8052e2620741512ec5404203eb205f06a19d17c4e48c116291720be00132a5c4c40e82a0d94729742e8e32e41165684834e185bcccb3649a25e0670008e52e4544c45e42ea490909322e368, 0x49c38e2322f0ce0012225d4725323985f000974699795b35858582101e9952e0d94bc8041c85f8b67e52442f39619e5b861a434ce9c537a6c0e4002654b89881d0544bb1506cc701c88bc7197208a186568610009c29d067, 0x18c8e52524b21b2b4420af1180011bb7e10800256ca14d733e66a4c1060006312720628c3987b0008ddc08730003653486a99f1dd3623f0e01c400485a801c0002654d698e2986a0009751c85f4bd1ce2426b5769b267a69, 0x9611e6a20a820ee14470000e09112ec73891165188ac11800038c7210620c0026f4ba03c462548a912121a4a8ee20d319770b329c2b9766dc20c004461b29bd2ea2f14640d3147316e9283d8831184611e4b08ee84046000, 0x1061c46ca664de9740788e4785dc2cc7742098c3808c1209142c44a494b7c2c0001b299937a459289542c4c86dc5d82c0001181c0564b05be91c480000e236537a5d18d33667a6c4981c04644a47e44457adf8ee92923a63, 0x11d1ba679770b268a6327313112117a3193015cbb36d13c000418c64942c62a22f14640e39084222260002764eb33c470004c51cd250830003652e871106162408264211dd212628e691c2c0000e0230482474c409813000, 0xbb2764c23b46815cbb4ce2ee165b68a90009762ac49106908338d9495150509ab8cc260540000e1165188ac142000338d94ba03e2d85889220d2109e3561c0464685be9284f0000ce9762dc4910690a3b9790bb2fe3326c, 0x586c81c1adaa043ed8556464a0b41080f2520398c01f07219c6c89e4d71262a8834851dc544481186ac2a26c3452f6331b24468be40c901520245b9180f6024002424cd5856fa1715887cd64126f660404c360120013b179, 0x4d69da2a8a8890230d5a6c34519917c819202a50ba3115887cd64123426064d43747672c6fcb30f62dc5480031862cc54bf0720001425daac0342e8e702234c0d179560318642d912c006b0b0b044a2d161525e054197086, 0x4911343080400028c631d30081985e8040003185190366e010128661b025c0200046f0d06c0004e009412800a554c82754da963240005f1c68be2345248c304002424ba34eb0b0b2a03ed8502d01e5e6b20d98ee9953309e]
private def c_0_2 : List Nat := [0x44a2d161525e054190001706b6a810fb614085580c6252cb8432a81caa32b2325190bc404839050974169925ff5584b2c301e0398c2b80b82a51c85f4bc19e2425c3a8aee5e4ae940152a70c11c0326380e420618c0245b, 0x30d2e81280014818a143f9320024000284bb5580685d1ce0446981a2f2ac0630c85b225800d6161608945a2c2a4bc0a832e10cb0d903835b54081092900898a39a5c4ca2785426b0080002e8e702234c0d00d2f2b66b0b0b, 0x14e41c88b8501200132a3937d586a1a3e45d2224d47c0c218c5acbaa80198d08660015013321f42b0483300047358463271388379cf07312618c330630008de180660009c076063000318e58b74e2184002660d66b138987, 0x9111f03086316b2d257a690c20011c8d94ca974632628a890850a308ee6ad084848e92405889814e41dcf44670a37412800472365329be4bb584c92ff6163190326b4ec024128664c5151210a14606ae42474920262230b1, 0x4c2103590304a00132a448b11493486b0012c0480b52311183d8670008e12ec544b89952a2438ee82100a634d709e299d497c19800265a801c25b26c0c60011c8d94ca6faa1a2e0c21b83849d4d88f2678610008e46ca65, 0x345e5582d903e3195c5616315586409601cc2eb23250444a545a2c7065496d2f005b408a80fb614bc597086550b0c108e55180a00206c0128e46ca664ca9bcdf25d324bfc128610e21603186e8ee8403306748b288888af, 0x6155919282d01cc615c01f4723653280904a290312548a890c2c54345d26aa41bd8ca184384bf0cc9a6678090009dd1d46b0cc0012ea6c36423a67bf83fb0a1fc98f0c20012a2438ee1990805800003400b200ba39c088d3, 0x4660b4004ca9928cc1280011c5e42eccf98c5dc2ca354673242b9766da038000e70ba0446980d0345e56cd6161608945a2c2a4bc0a832e0081b190001706b68df0284ba085580c6252219540e5519558640965874087daf1, 0x4910be55cad072120d3b790900025ccba3ec1300025c2f21742616b6d60b40025d8e7121182424ca17c464773569b0d121011d1d24822f01c0953902d2ee1642b80e0005e42e8572ec9c9b68570008c26746d49a8c653499, 0x44ac094d6464a07c6300170632145a2c2a4085782da01e5428132e1f6219852f1550395460284ba01004c738900392e0d93b80e860a010a85c82282d09092427cad958dad240352932e01c9ac8020100025c0bb2ea3784c, 0x5b6004002b050c5e4050140120000080daac1746401a2f2ac16c8c6ac225985d6403c010000e7002036ab05d02234c6401a2f2ac16cb8318d5844b30b0440106a87a1361dd810010000359005d1ce0446981a2f2b66b0b0b, 0x1eafc1a0996660240005d048a2963d650080002e8010de42c6328100817869ad8ac20d863a9b5e6556adaf561cb70c8801000004858c60fe1bc2ea7d51a4547d0142720100005daac0347380100834d41a8d0120ceb689f, 0x1f43e2b08385b0c38cb00e000059400c61400482f14e1d4c7c9ca86048cb00255f5e75841c2d8012cd18203432a075868040002800905e02ca00630ea63ea181232c00946eb08385e40259a03450807443b2d00800151837, 0x45001e00003aab01a0000040200e000059400c61400482f50800956d64cd41f03eaabd5f01c0457982065ccbc0a00400008d600140002826a5571f0059400120bca654207602200050004ab60482f01650031a842c9, 0x6101e09d2b606c001581792049eeaf824514c3074d615b00d40002d01c0041101f5655954519432e6603c0765926596c069134c08198000500855802d000038068280000040b02200007c630210000040f81f0000594001f, 0x2395103744a8889a63b9e03d12fc2404c4e89ac76c948b69282780046f0fc2600046ef14240002a60349f4ff00655aab50464017280088aaf35282d06a0f4255a2b2ac2b60cb0360ec64d623210f00418228c1fc11400309, 0x9e07a8570009493125c4bb1ce4286e4cd57cbc93e0073fe805579a81509ac1c8284c9f492e25b2682a0004c4971332522a64f801cffa0155e6a3ed2d84ca5841c366150002524bb1cd1ca6f4c497133265acb501229f5, 0xaaf35282d06a0f42442ab42964d42c3e90c3268831e825aee0308004a49892e25d8e61b91ca6f4104fa7f803a004b8a13b8888404f7c421223c1e037c0b2184002700f81640025c4cc4f801cffa0155e6a0d12944c9dc858, 0x640172abcd4a0b41a83d095681504a8570c219a221e803219e4dbe90fa5b1a14b0058150001e828526c338004b8998a993e9fe00e80088294201cd8660009493125c4bb1cc371792a60349f4ff00655aab50464017280088, 0x4bb1cd1ca6f4c4972afaf34115949f4ff0074004404f1592145c06e0a923a329e820a79a221ef8841847804f0008dde10610009493125c4bb1ce4286e15854c9f4ff0074004408550757d7982441003558179aba55aab504, 0x67a184159019732c25d34b086985254a594e9580c80090a9892e0ac27d3fc01d004cc25079a524bb1cd1ca6f43157d79a082a75582e088884510f6be679a404830489372382c81725ccd815cb03670504a8576fe12000252, 0x10aa0d59035acaa2aaeab02f2a00229962ad55a823200b955e6a505a0d41e84ab406c1d95aac358934c6b27932757d799516141e182321020a304cb00410c98278944de86056485090780f40190cf26df307d2cc33ca2162, 0x58934c6b27932757d799516141e182321020a304cb00410c98278941e69492ec734729bd0c265032916a226997d28a5fa472cc30240b8b7cc4bc7bbeb8284d80c8004a497639a398ee4fa7f803a009892e2662f454c06888, 0x902851058430908601484c09e05c1480046ed502780046ef7c2400019856e068430004fa7f803a009892e2662f454c0688810aa0d59035acaa2aaeab02f2a00229962ad55a823200b955e6a505a0d41e84ab406c1d95aac3, 0x4de9993295301a4fa7f803a0022042a835645e81ad6551557eaeab02f2a0022af341055aab504640172abcd4a0b41a83d095686581b07658934d6187860826593300326ad4a8b0a1ac9e5229f5a889d5349b894491cb306b, 0x8609c0400046ef88138004729703806e8ee9863b0270d550e588ef494d2e56ca701030cec3b00100011ca5c0e01ba3ba6f4cb1be5ccb09749a5250b396a769d98c58a733531a4c946120002524c49712ec730e01b80ca39, 0x4bb1cca980d27d3fc01956aad411902b22f2a014505ca00222abcd4a0b41a83d095686581b076326b1161b2109091d5a96c4b81c0372394de99932d5f132c003c010518bcca8b0a506860488f00106aa234724ea6e105a14, 0x32c0d83b2c49a6ad46b2790f0c11292624b8976398700dc06414808326b0d9084848e5b11ca6f4cb57d79a08132c99801516149d5349b894511a391f04168502604302e09c2a02b0100011bb570a80011bc3e09800131252, 0x6c64d90876586b11292624ba97239a390e01ba3b82909091c041aa4c21aaa1cb149529e24a5a45c8ce4b0080004fa7f803a002204295301aac141ab22f40d6b2d5d2f2a01450452ad55a823200b955e6a505a0d41e84ab4, 0x3e043de5027000910a626f0e04292ea42411594564b1462b7c8dc4879a928f7cad79443c138004cc7d48b3cd0320009f4ff006558a9d56a080368008810aa0d5917a06b595453200b955e6a505a0d41e84ab45605e540196, 0xa0b41a83d095686581b0765881e0c9b21020a32afd5d08abcc0402700600013a5c07409c0024227d3fc019562a755a82321a0022042ac3588822b2ab201ac8122070298974851ec4df1dc0c8ac462b7e2404848e09c354a2, 0x58628822b0c56a545850d64f2924e6b9f1562d9ce1c795b1e43aa464672e25309400f0f1a182c00e002412644c332813800034170040002a60349f4ff00740044085506ac8bd035acaa295817950055aab504640172abcd4, 0x398ec81580003f2ea378b673e0a40002d0440780d00e00207c040280429eeb2a8a5640cc2d55e640a1a85d0c02b55e6a4fc9fb3fcab505a0d41e84ab406c1d9620d94bb122399dc1803052e23014b5757a8033aa64d909be, 0xabc295434fc9fa16a85d0cababd4019d5640a280ad579a93fcab505a0d41e84ab406c64d909be0ecb11618a24b8364ee0c118009c0382948c0ae462df8b8a39361dd47439260531a554ae9852da5c01c0001f0500852e0b6, 0xa0b41a83d095680d83b2c40f0294c9b21020a32ae845618ad4a88d6410bd401c738909091810400e9942fc773568425ec903fc47d17bc63cc77c56540032428038000100a00d01e0020840701f4bb1ce242305649eeb2833, 0x320000701a03c07c008210440a2a027bacaa29432b206757a7e4fda17432ae8456188202d2f502a908f610a03209c0002d0440780d0080500380f8210029753dd65514ac81985aabcc814350ba18056abcd49f93f67f956, 0x9527c0878610520000401f0020b4df0a2acaa283c010518450569c6790e3ca38290000380d01e03e0041082205001d1c8d94f7595452865640ceaf4fc9fb42e8655d08ac310405a5ea056a00274c550c3722e9347a083019, 0x50d3f27e85aa17432aeaf50069b04726f640a280ad579a93fcab505a0d41e84ab406c64d909be0ecb11618a20f004146045618ad4a88d64101b8f41068ee688d5c7c04b2f5391fe23f25919cc618a765d31043ccf18ad829, 0x588f91e4cf0520000fd4345d2251c8d94ca9b1379be144688d5c7a92f2f4f810f4667f88fbd198c91c629d995f1bc59ba0058000110080340780080e03e0a01082d00e98aa1a2e9368e46c8191589953dd65066acaaf0a5, 0x2087983082c0000201681f0440a00d01e002084070194f759419ab2abc295434fc9fa16a85d0cababd40180747236532a6c5141158632002b55e6a4ff2ad41683507a12ad01b07656a5446b193642b0d62262a868b814c9d, 0x5007c0d01e002084070074729eeb283356557852a869f93f42d50ba195757a803052908d10d90322b137a5d514c800ad579a93fcab505a0d41e84ab406c1d962078326c840828c08ac315a9511acb0d0402c8f5150f810f, 0x9a93fcab505a0d41e84ab406c64d909be0ecb11618a20f0041463049a6115862b52a2359040191580a5211ab97a7f88f82c462b7cf610a74950de707212a2f0af058866e99069d97d32d87a21879b108f68190000b411008, 0xb542e8655d5ea00c03a391b2995360194209ae3bccf0e29091e1194c5205238070000200d01e0020380f82d0500841100747236532a7baca0cd5955e14aa1a7e4fd0b542e8655d5ea00d3608e4cc9bceaa5d640a280ad57, 0xa0d41e84ab406c64d909be0ecb11618a208ac31044d30f0c104cb2656a5446b47e93c920e38b04627b0854b673a924adcac72a515e48cda54008b79f522c7f88fbcb0320000d01e0020840727baca0cd5955e14aa1a7e4fd, 0x320000f9c7160e742400023e7f8160430008dde382c0008e12245c89e924148000440201401a0020840f82d01c07803a524f759419ab2abc295434fc9fa16a85d0cababd401a444b814d18238640a280ad579a93fcab505, 0x4f759419ab2abc295434fc9fa16a85d0cababd401a444b814d182383b8a2990015aaf3527f956a0b41a83d095680d83b2c40f064d90810518410df2c31441158620899e9380ca2f052799188439762f8ea04808e2d8e639f, 0x69112e0534608e0ee28a640056abcd49fe55a82d06a0f4255a0360ecb103c193642041461044841158620811c06527c790ea8ce61a689767f88f8433cc77e2e3cf49242884019000088040280340780082101c07c03a52, 0x2b7305cad3128b4c1e48cda554b297d2d0b00011c24448c93a5a05700007d284ad9009192745845f2724523a16c73266bb318a130000220100a00f81a03c0041080e00e9493dd65066acaaf0a550d3f27e85aa17432aeaf5, 0x640a280ad579a93fcab505a0d41e84ab406c64d909be0ecb11618a208ac31044d30f0c104cb2656a5446b0193b49413b84c49093c2b84845f278f610a0b00640001f05a0380f2315882c12428e56b2724523a48d2b024138, 0x3d84292b84c8b892656145792336950022de7d48b1fe23ef2c2400051c8e8724c0a5548a94d28a4949c2600005a0880401f0500680f00104203803a524f759419ab2abc295434fc9fa16a85d0cababd401a444b814d18238, 0x4f7595452b206616aaf32050d42e86015aaf3527e4fd9fe55a82d06a0f4255a0360ecb10580a5326c84e3a444900652955d5ea00d2e0534606f9618a208ac31044d30f0c104cb2656a5446b04845e56e4f49c9151d9c7a31, 0x37cb0c5104561882269b04132c98432b52a2c286b279abe9205804848d22a5d4b845e924e69f522d161c042447a1b44a1e624605cefb957fa58ccf85783a0c02400046ed6c2b8000440680402801c0840081f05a07803a38, 0xae0c00b80003e2d8e63a10b0000168280340781081f0100381100103201d2927baca0cd5955e14aa1a7e4fd0b542e8655d5ea00d2225c0a68c14532002b55e6a4ff2ad41683507a12ad01b0765881e0c9b21020a3082238, 0x5ea00d2e05345f1611e8480328c19028a02b55e6a4ff2ad41683507a12ad01b1936426f83b2c458628822b0c41134c3c304132c98432b52a2c286b279abe11e5d2313d8924e69f5743090368ab12848c0bbfd72a67cb1c1d, 0x9fa16a85d0cababd401a5c0a69499028a02b55e6a4ff2ad41683507a12ad01b1936426f83b2c45862891785897005c0b80005a0a00d01e04207c0400e04400403a524709112327baca0cd5955e14aa1a7e4fd0b542e8655d, 0x470a2822b0c640056abcd49fe55a82d06a0f4255a0360ecad4a88d64109180bc9e939229189ec2149602645c060708ff11f79e05c001f522cf301800001007c1401a03c0041080e00e8e1222464f759419ab2abc295434fc, 0x2f1fa55cad45e7c1249c873b084558913cc48cefb96052a39261dd2c0391ea9e141483e208070000201681f0440a00d01e002084070074a49eeb283356557852a869f93f42d50ba195757a80348897029a300911e40ca42, 0x420881401f01c0793dd65514a1959033abd3f27ed0ba1957422b0c41016990015aaf3527f956a0b41a83d095680d83b2c49a6b0c3c304132c995a95114a64d90af5006288df0074888e12925c0a68c00c8488f21d519cc7, 0x8e31c2271e6a5413aa554ba65532a68580b80000701f05008504565abc295902394bc71c5805737e2f8ea3af2488101605800007c140214ba754603af0ae000829048e2120002381b2064000538a89740b8000100b40d001, 0x5ea00d4532002b55e6a4ff2ad41683507a12ad01b0765880651ca5c4c405cee19364271c5805700eb0c22b0c410160219c22df4a82754aa96326a60430014ca300610000201401f0020652e017acaa283c55e64004146048, 0x5888e4ee19364271c58057484b0c22b0c41134c3c304132c984330156a5446b0303ea458d6bf676e4ac3005891e2f8ea39c0cc001381990b00001100805007c0d01e002084072b24f759419d5e14aa1a7e4fd0b542e8655d, 0x588b0cc9b210b88bc2186620a7b231c7f49210c0002d0440201401f0340780080e04201c0ca484f60ceb2ab2abc295434fc9fa16a85d0cababd401a5c02e10c82c634c44014532002b55e6a4ff2ad41683507a12ad01b076, 0x3bf18d24cac8fee54851457923369516f3fc47de78430000200f8220500680f001042038038194901853dd65066acaaf0a550d3f27e85aa17432aeaf50069700ba625141158632002b55e6a4ff2ad41683507a12ad01b076, 0x1c0793dd65066acaaf0a550d3f27e85aa17432aeaf50069700ba8a640056abcd49fe55a82d06a0f4255a0360ecad422b0c588b0cc9b2100e170ada6245e0651c9dc48482269878608265931511ac920e38b00ae10cf3059, 0xecb11618456188226987860826593086326c840828c56a545850d64f357c2e22f8ec8d021c4d8fd2b484a493e043de49df3d850e4ec8b0fa0612bb841561a048b987ea5a4ce3668320bc178000440201401a0020841681f, 0x926511201f522cfd66092b3cf08de18e20ae0012aa5f38410c000280340781082d01007c070220020651ca7baca0cd5955e14aa1a7e4fd0b542e8655d5ea00d2e0174c490803a8a640056abcd49fe55a82d06a0f4255a036, 0xa174300ad579a93f27ecff2ad41683507a12ad01b02f35091852d5d5ea00d2e0174c49083b2c4586115862089a61e18209964c21980993642041461ec2872764f48b0fa705249cd7551423d0ab16c4152c84346ce5e2d861, 0x2b55e6a4ff2ad41683507a12ad01b07658934d6187860826593193642041462b52a2359249cd8a08c64ec9e38229884baa8560c040cb70b20001101a0100a01080105a07c0701e00f1340ca7bacaa29590330b557990286, 0xaaf3527f956a0b41a83d095680d8c9b210ecb102b85997522d18c71026974ea8c005615c0000805a07c110280340780082101c06417a464f759419ab2abc295434fc9fa16a85d0cababd401a5c02e98803a8a08ac3104320, 0x8e00fe9904ea9552ea654d0b26fc5f1d40564910202c0560000f8194b89880b9dc4ba7546002b0b2000040280340780082101c07c0c82f48c9713127baca0cd5955e14aa1a7e4fd0b542e8655d5ea00c0b9dc00ea2990015, 0x269242ccba0560001100805007c0d01e0020840700789a0652e2624f759419ab2abc295434fc9fa16a85d0cababd4018173b8a2990015aaf3527f956a0b41a83d095680d83b2c40f064d90810518b0c22b0c41015d17848, 0x1641b5d3bf631a0307085868e030000220100a00f81a03c0041080e0320bd2327baca0cd5955e14aa1a7e4fd0b542e8655d5ea00d2e01700ea2990015aaf3527f956a0b41a83d095680d8c9b210ecb1022b0c05679a38c50, 0xa0d41e84ab406c1d9622c3aba115862089a61e18209964c219808a5326c840828c56a5446b2f5006971310170320bd2302b49071c5845b8c21865d24f45e924e69f5914425200303be7b24ec7a476704530184b330a59baa, 0x189102fa654846ae3ba1097a47c0a9fe04e2b0d126f4624163d1f021ef001600002f1212502b0011562da6b0300001682203c0681400e0420040f80800e9eeb2a8a5640cc2d55e640a1a85d0c02b55e6a4fc9fb3fcab505, 0x90291c0180003e0881401a03c0041080e00e031222650309753dd65066acaaf0a550d3f27e85aa17432aeaf5006a2822b0c10609c5602b3cc0b0138000340780080e0429ec19d6556557852a869f93f42d50ba195757a803, 0xaae01c1000c65e04400020028cb8060001400482f29b023599798370700d19a0070000680701e0020853dd6550cac819d5e0b53f2858a59fb432aeaf500601c062444ca17d2ea6c04f1250826b8ee1c667a4247846531473, 0x18cae40a0275642740d8a00241794302c01ea1017b17a2c1d83c9956120b00003806eca81780065e010068165003195c8a0024179431120408b179d5e1feb6c1600032357964827000b6d7a991028000500120bd35008a9b, 0x10a1d17aac9aba06c7fb0c633578021515e0bad7db1732a00c0000c0220100b28002809d593160e806c4eafaa2c64c0200002201006816500318500120bca195c8140580e17980c0180000602301e030000040220340b280, 0x3e02964af5aba2741c01ba2cc318cd1babc010a8af05d6bed8b9950080000f01a0020a01080e03e00c088220f20294d2b90282741c5160140000081e024044000210340781100105a038142864f755c0ad659a8a2aaf803, 0x9a85e8814fd27f3f1671910140000200e56401c0002802200c0d004048c301c007012054428040000040f01f0500440180e0080918603811558579079abe01d891025b6ba99a1b91f6b58038000500381680103c08808803, 0x3401c1680e0075856c033aaf350050142f440a7e93f9f86458230906e4f007ae90680280001e00e06800d579a809d64996582a28740140000880200703eb615680a592659792d4112028000040020440f02d03401c19d57, 0x14c30122c901a06c2dab655ab600a00a00007c038220d2270cb51603600006b2a5d4bac06800044038018210080040f833ac2b60052b65d40dc0783466626554ac31f2b5946078514bc873087614028000040440040881e, 0x99e1b88c8aa48e0c0002624b89952925d8e72be5d269a880bc0002d00608800a5c2dc1402a02c001595578c64f617450012048b60348fc5a89f011812000cbd6a2f42a2bbd782e51a84fd6580d0000880200e03e04401828, 0x9ed2c668360009892e05f4de99932a524bb1ce3a02f48f2b650a459620d0d5a3e05e000184498e88b93125c4ca9493605f4bb1ce67a6994291e40a3c8ee68812cc64e48ce4b0340009892e2654a49b02fa5d8e684135c77, 0xabe0e18602404ec801882001e041909516325681d82c05e9ac182240e218e5f06e2e214a3ba638f28ba4d9a142b050c4c3900c0d8480260a3205b50dc1a0d301780002200c1100103c9892e05f4de9492ec7395b1c8250dc, 0x4ec81292624ba97239a650be9bc17c490309ac1816e0a01c4384be0dc5c4294776d498d23c4e95b29c251a76f0d9c391af31251e001e27ea4ac660607220bc0002d0100a00380302207800a624b817d332654a497639a8a, 0x1223bdf20360000200882d0440040180f4b817e3ba104881aa5f0521181c132a6b4de99a5694d48a1293a8ac6ce2e0b146b6c4930284b606c000038010080a00700802200c0f82d070c30120312a2b955aa8a0ec08007aeb, 0x61809164ac1066bac06ad4028b60090d45aaaa94555f5960bd2125c0bf1dd37a444ba9981895156a1d81000f04ec65042244201a9318701182865f4790845c42915f6c67a41b09004c145229ac6d4de8b114a1a01c9ccbcd, 0x5a80516c0121a8b555528aabeb2c17a4206208007a5c4889953305f4ba9bc1b4498e85681da300591201ba4795b285229ab9620b00026f95f2e8d5a459460dc000070020880d02801000c0882d03c07c07004aaf35005038, 0x30b061d90921e0381c504800004401d5f070884d741b07e001212440be9763bc544202841b8008931d1180178b444c1d08c946945204cf06c0000082205a0380201a0500440181e01155e6a00a070c30122c95820cd7580d, 0x36a2fc1f848a5400a9644d9565681da300ea91a3dca49752e69696a0974bdab53045f4c645a880900000382802200c1f81947357c1c30c04809d8cb2009091a56a1b34f0602400005007c1081947357e5d4b944106cd286d, 0x980000400f9752e42596a06c0dc1d0170328e695002a59134ad03b4601d5ab47b9488be96c8ba5ea22985310940001680e0080a00880300e07c0403606e0641d0171828e41c30c04809d9003104003c083212a2ad52ea24, 0x1ee1280023769415c0003606e0e80ba2f02722d6f8500000b40700403e0a0040110060e18602406208007cba97212cb50194845455a89a2b40ed180756ad1e517a334b122e3f49c92a8c42145c6c2904264c349c8a4ae3ee, 0x9a80cc0503861809164ac15d60356a0145b03516a81251557d65aaa05e0b02403606e0e80b8312a2ad43b02001e09d8ccba972880b504b094130284718e0b7c1f52109c675ab372a94234ac06d192e60df88f2e21482bbe7, 0x82216032397260511fa84300001c140110060e18602404ec663819d4230242800000e0b4088030500380201e0660281c30c0480356a5579a809d8c88f1dee5dc30cd098000038220340a00181103c0b40f80e00802000d57, 0x3e0440182805a0380201e0140e1860240625455ad579a8b25608335d60356a0145b00486a2d5554a2aafacb05e0b01b03703212924cad15c6b91083a02e9097287613405626c505bf2023d15f4b210e4984c0a08bcf2c9d, 0x2200c0201eaaf3501980a070c30122c9582bac06ad4028b606a2d5024a2aafacb5540bc1604806c0dc1d03104003c13b19094884d70430a12ed119b283610c000080020881d95a2e2148260500008ddac84c0000041101a, 0x28b606a2d5024a2aafacb5540bc1604806c0dc1d0170328e52103104003c13b1908691a56cab43669c254bb2e21482844e45f1f8af8416c810c000070500440183861809013b194466ca0c04a00001c0082205a0380d028, 0x60441681e002020110580323052123107c11c2604b2d456046b600ae014703db096002388130b2000168030440052115f082d902c00000e0380d0280220100f00805a00c11001aaf3501980a070c30122c9582bac06ad4, 0x86154ba8580a123c2d8594621724f04b45f1c016000006044008220328c41f48093c13124a2f2b52e6272460b8000040010445681d84c0b60002c479032908282600b28c64049e08e92517a588e113a4aa460972e428000, 0x3641286483f34b06ddf8f351d1822e2304632301780001001c1100e0020a00881e0340100182d06755e6a00a070c30122c9582bad6a0d401a0500928aabeb2c13b2006208007810642aa96aad805e9081603606e0e80b848, 0x23af40028000060441681e002020112524709112e03a02e3052123107d2782622f2b11c1b252151e236a885700a381ed80500001c140110060b51c2444a49701d0173b88e6af83861809013b192ea348b8cbb37f28257223, 0xa402c174bb9410ec2518200a0000402800e0440182205a07800a524709112e03a02e3052103861809013b2006208007810642a296c3194101602d8058c71c5109ae45f27a4e48a0846850aa466c91d8a18cb4aefc9a69f4, 0x4ec64d21a78371e90fa311580bc0000305a020110014bb1522425c472124b424a4ca060ad03b09e0400002200200c040070220a06a28aabeb2d6c0386180901882001e09d902444709492e03a4729210e0173b80bc02855, 0x62852105f8ee840d126f4cc0e186024062080078276320bc1b0ac4620fa3d21b830124b404f2b45623335f45e1064804100001c140110060e18602404ec64d621f8360d8000070500440185f484284d126f4cc0e186024, 0x2b032e4804fa428bc1ec70054001255430308c02580000601c08808050976af8384b80641d239438770daa2501614a0c43b9406082400000e0a008803070c301202763286cd3c1783091d254af086000038280220b411001, 0x109092e8386180901895156aa283b55f13408007827632c80242654cc17c50a6f8ee6acd11b544a02d080410871e9188421586b10fc1a3f0fd00e04b940590154187ae6080e00005a078110010069bd210f0054d2daf95f, 0x5d6b50068140243516a8050209754555f5965455a8765b026968aaa04ec640aa421431dcd59a236a895084bd08210e3d2310842b0289ac43f068fc3f42962080e3753432689706467c0700000105a0a00700403e01c08803, 0xaaf3501980a070c30122c9582bad6a00d0280486a2d50580152e83104003d3285f03820e398180925a0ad03b09e0700000703e0041102d01c0101401a0060440f05f4de99932d579a80281c30c048b256083104003c16033, 0x1eb60092d551557d6582c00a9740801c4b8065312395769210e1dc182120daa258302fc1f9a50d06a65d41b48d2b02216467e348b8bbf97953a570f3192a3a3045c4608c6460050000380d0280220100f00305a02011001, 0x1692ea5c24906d2b0c61c6876040001961cc34d852801342257900f000059401960ecb617889a0100000381103c0681402d0060100702200207c045579a80281c30c048b2560827632c8019aeb062b50069510400506a2b5, 0x8a88e55d9dc1828946012002004a56a4943a052559a78df2ea0c0b6318ec80b00003e0852e0b422ee300a00003e0851c8ae220e280900002200c1081f00e0a12e2628a80655da39070c30120276409205838a2203c88638c, 0x4000008803044004168190be90a3ba100e01080e04d2d8099b14722bc0700001105a00c110010e0108462420be9bd334b0902914af4a22cc119af81c0009881b8190000440181f00e0a010a5d070c30120276409700ca62, 0x4400c0081f00e044140210be976398700dd1dd37a660714594530c04809d8ca083f620e3c820120145229ac92896d13a744aa6850acc86ecff20b0c200c1f8c73ae00c0000f8210bf1dd329aa94e9d4621264e430892b8e, 0x114584d2f1278c294501d4d61c40c81c8e60c03806e8ee98c030180402b25809096c2e02696c94511928a4c8d60f0ad85400c0000f8214cc996a2275188498100254e430892b8e0400000f8214b6956640c224ae3810000, 0x400000f82188d1ca50a6511d2fc2fcc6994315390c224ae389317899c8bd26c480571f2a1c5545c0700024247820e67c8447c064002628a88bc0c00000e0100f81105000c1682200217d37a654ba0e186151048cb8432c3, 0x400025fc4805691e5782000020e39caf48e070004bf0be99650c7288c0600cc773440700c80003e08650a6511c17c0e0c34e6080419788aa3109302571c4940e0000060b41100188d1ca50cbf2bc1011782b95e134b6362, 0x9032402696c48f1ce242308cc0f0ad8540400000f8210bf2fcd1477032994470208931d012a72184494130342f03149338e04000016803044004af040461120b30466be0980000305a0880081c2bc1001022f0d6134b6362, 0x8e6072a183447c0640001f00e0a00882d044004018386185440428a0332fe5e9b20be9bd33516134bc49e02404ec64d10204c51501b02f1588c41f47a436128b304609e56cac4666be8c0204900400000182d0440040c820, 0x17092a35ca34980940008c0be9bd33245a8b28c100004ca9a42fa6f4cc9740e24235623050c5448f2d522d45946070002628e751123cb50380000382d050004088030449952e838618544045165152fd12a6c03208121262]
private def c_0_3 : List Nat := [0x356098002654d217d2ea6c0e023012c031431dd315444c350e5888394f12539a2e46725812800006044168220029953485f4ba0713608c2cc118128a14c5511238ac0d60f8ad84f038000460704ca9dc2fa6f8a8080564b1, 0x114584d2f1278a280781d04ec812e8164ca17c030194d207012ccf99c08131454484284d58060000981054304000132a690be8211f23b3572223e02049b2c6249fb3961b0df02a0400011bc250540002fa654bb1cc46242, 0x7405d2120804a77dff42c300094002377ee0940006c37c8e1222524b80e8299dc3a87fc0c8200001b0df0190380011bc26032001222524b80e82995b0781300b00000e0041100403e0440182805a0e186151048cb8432c3, 0x8e08c412c9d93c7ace0c2c0540000382802200c168224a45791c2444b80e80b8c13b89081215165c09d90208a434aa9928f09d546a554ba99534df9d40407fe3899d04a4dded93d04c064918250008ddec8260009112e252, 0x938108d0b770540000882d00608800a524709112e03a02e304b9856484578203640580029553209d52aa58c9a980ac000070500041102d02200c1215165c0752225c4a40e82b23802e304b98163b880d210276408200e471, 0x220b40182200333a67a524848e12225c07405cee26891e8ec608562e605a36a3193c578203640580001402205a01c088030029491c2444b80e80b8c13b89081215165c07413b200ac5cc0b02a072750df82b8e08c01649e, 0x5be0c40000705004401a384889492e03a02e77121239070c301202763333e6726897723d119b20592ba5024d05e91a5ac5806d4fc010302f94f29e82c0014ca9a4b7a4c5d045d39a6d4dc180004732ae56a1d34e12817800, 0x5bf278f59c18580c00000705004401a444b89481d03861809013b194466c8180360040080001100601c142384889492e03a02e77121239070c3012027632c81119b206d06e5b8303105f21e1d491f2829e53d0600022e48b, 0x5c0c80001100601c142444b80611c25207405cee2424720e18602404ec829f83144200a5dc8d2df27c181d43fea3c27248aa352a451c63e27ace0c290620011c2444a49701d0173b8909044bb91a5bcea0203fea3c2cd51, 0x278c2812027632c8124a2195b2b23f8b038c0c9119b20040da0d8d730c4d0df43c72002c310340640011bb7306800003803050084008114a41091c2444b80e80b9dc4848e41c30c04809d901c2977234ea1a175e0c81b377, 0x651716fc9d93d1fcf59c143a0525d9d43ff0b00a00000e0440181f05008523239070c301202763288c1784a1606121d8e03a0051d88b90280001100305a07c140070220051c24448c2d12e2520740e1861510114584d2f1, 0x51e13a38d51a94b7ce31f193c7ace0c29060000108070020880201f0220a00182d00c9491c2444b80e80b8c13b89081c30c2a2091970865860228b09a5e24f18528a01e08c13b205523954601d4100601e15b06291a3b234, 0x4b80e80b9dc4848224ec9e3d68c0e0c708594a8271ffa946fe570c90620000382802200d2225c4a40e8d903861809013b194468e22e02906c91a9945d0520011c2444a49701d0173b89091ca08977234b7c9f060750101ff, 0x19c048000280428c03ac793a22e9da02f0009c06501200001c140110060e18602404ec65118120200bc0800005000c038110029112e25207405c1c30c04809d900303640a56f83e93c0c51800b8e00d0ce8310008e122252, 0x5b4545698064708e50432e10cb0c0428a01e09d900209406f8362444b89481d1b247a0742015e02e304ee242a2c2697893c61408d548e5518b040a8e00167481a3646ee188b814b0ca600080bb724048178b038c7c5c9bc0, 0x5e006c06ada2a2b4c03238472911970865860214500f04ec810401503220817847160719d781900007c140214b82d8e5bb205e0000d02105a0381400300801c088220020780fd579a80cc050386180916480556cbc00d80d, 0x114584d2f1278b69698060589112e25207405d1c239614a2807ac104ec8104014062094b7c700521b0df2300400fa574a0024b7c0c8140000680082200e0b4070110060100f01f050086abcd40660281c30c048b2402ab6, 0x69112e2520749081215165c07413b206ee058d903002c0012225c4a40e91c01804a5bd33c691c89392844f0520000d01f00e0041102d0080381401e006046abcd40140e1860245920157803356c06c0695165c074432c3, 0x5a60192225c4a40e81700b02e8c560b2e10cb0c0402304ec81548e5518a2807d16134bc58502a028905472381824f1040158e20c01001c3646fe5708206c0ac178109751a47211e16845c6238d020000038280220880082d, 0x1caa3169a8a01f4584d2f1614018150144749492225c07405d188424700740b00b0200f0ad82637c04d2448a3680c80b0000440040d00705a038140110060100f01f04355e6a0330140e1860245920155b2f00360356d151, 0x2b2711d1a102c4ddbb80b05c0401b0260400725d94b0160011c24402718d2402600007c108010080380d01e05001c0880305a0880503861809164d579a9270d0ac100abc019ab60360356d15165c2196180804609d902a9, 0x40000f8220420681680e05000c0200100e0440f5579a80cc050386180916480556cbc00d80d5b4545698064a49112e03a02e8c4212c165c2196180804609d902a91caa314500fa2c26978b0a054051472381829089e208, 0x70c30122c95820157803356c06c06ada2a2cb8432c301008c13b20552395462d351403e8b09a5e2c280302a0288e1222524b80e80b9dc4844f00ea3105202d184710260981e15b4908841945ba7e93c014bb91a9a11d4cb, 0x7c99c361be46008234cae9400480c8020009112e25207405d0449e93a7ad181c10172ecdfa670571b12023b99802c002384889492e03a02e771211d43ff0b00580003e088108070020100701a0220a00f00305b55e6a00a, 0x3c0a00d00e05a0840200100e0880f80302355e6a0330140e18620804809d64b205820155b2f003654406ada65cb4c11886552b0c72808518a2a8b00f134bc5850064888e12925c4720e80b82a0280080581804a0a4b7c70, 0x180202802200c0100e05ab24121026180e004aea6084fc0180000c0101980400001403d5e00c00001021050ae4028000340780182100e0441402200807c00802abc16a7e50b9fb432aeaf50480d58656508aa2801000, 0xc02002002030008000060100890200800001d5f006000018011f000c0000300a01cc8803]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 746529 846624 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1260 103 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 846624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
