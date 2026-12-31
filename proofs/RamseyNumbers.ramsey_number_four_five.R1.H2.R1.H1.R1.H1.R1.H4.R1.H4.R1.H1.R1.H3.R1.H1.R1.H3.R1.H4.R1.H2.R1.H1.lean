import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1624864) = true := by decide
private def ptags_0 : List Nat := [0x33063000470630000f0630005d04b, 0x3c163000710630006506300053063, 0x1002d18b1001718b1406a08b1404e08b, 0x1c02d18b1c01b18b1800f18b1004e18b, 0x1c02d28b1c03328b1c00f28b0c02d28b, 0x1801738b1006a38b1002b38b1001738b, 0x4947101404e48b1401b48b1802d38b, 0x516710004d671000496710005d4710, 0x4d87100049871000358710005d6710, 0x4da7100049a710005d871000518710, 0x51c710004dc7100049c710005da710, 0x5e2710004a07100049e710005dc710, 0x5687100056671000526710005a4710, 0x5d481000494810005ec710005aa710, 0x498810005d68100059681000496810, 0x4da8100049a81000598810004d8810, 0x49c810005da8100059a8100051a810, 0x49e810005dc8100059c810004dc810, 0x5a4810005e2810005a08100059e810, 0x5aa810005688100056681000526810, 0x494910002d4910005ec810005ea810, 0x498910005569100049691000514910, 0x49a9100059891000558910004d8910, 0x59c9100055c910004dc9100055a910, 0x4e0910004a09100055e910005dc910, 0x5a4910005e2910005e091000560910, 0x5aa910005689100056691000526910, 0x49ea1000496a10005ec910005ea910, 0x4a0b10005aaa1000526a10005a4a10, 0x5a4b10005a0b1000520b10004e0b10, 0x5aab1000568b1000566b1000526b10, 0x51ac10004dac100049ac10005ecb10, 0x4e0c10004a0c100059ac100055ac10, 0x526c10005a4c10005e0c1000560c10, 0x5ecc10005aac1000568c1000566c10, 0x526d10005a4d100055ed100049ed10, 0x5ecd10005aad1000568d1000566d10, 0x59ee100055ee10004dee100049ee10, 0x5e0e1000560e10004e0e10004a0e10, 0x568e1000566e1000526e10005a4e10, 0x526f10005a4f10005ece10005aae10, 0x527010005a5010005ecf10005aaf10, 0x5ed51000569310005ab01000567010, 0x49661800456618005d461800494618, 0x4d861800498618005d661800516618, 0x5da6180051a6180049a6180045a618, 0x5dc6180051c618004dc6180049c618, 0x5e261800520618004e0618004a0618, 0x5686180056661800526618005a4618, 0x454818005ec618005ea618005aa618, 0x516818005548180051481800494818, 0x458818005d68180059681800556818, 0x59881800558818004d881800498818, 0x4da8180049a8180045a818005d8818, 0x5da8180059a8180055a8180051a818, 0x59c8180055c8180051c818004dc818, 0x560818004e08180049e818005dc818, 0x526818005a4818005e2818005a0818, 0x5ea818005aa8180056881800566818, 0x5d49180051491800494918005ec818, 0x5d6918005969180051691800496918, 0x45a91800598918004d891800458918, 0x45c918005da9180059a9180049a918, 0x5dc9180059c918004dc9180049c918, 0x5e091800520918004e091800460918, 0x56691800526918005a4918005e2918, 0x5ec918005ea918005aa91800568918, 0x51ea180049ea1800516a1800496a18, 0x5eca18005aaa1800526a18005a4a18, 0x526b18005a4b1800560b18004a0b18, 0x49ac18005ecb1800568b1800566b18, 0x59ac180055ac180051ac18004dac18, 0x520c18004e0c18004a0c18005dac18, 0x566c1800526c18005a4c1800560c18, 0x49ed18005ecc18005aac1800568c18, 0x566d1800526d18005a4d180051ed18, 0x49ee18005ecd18005aad1800568d18, 0x4a0e18005dee180055ee18004dee18, 0x5e0e18005a0e1800560e18004e0e18, 0x568e1800566e1800526e18005a4e18, 0x526f18005a4f18005ece18005aae18, 0x527018005a5018005ecf18005aaf18, 0x5ed51800569318005ed01800567018, 0x496520004565200049452000454520, 0x5185200049852000458520004d6520, 0x49c5200045c5200049a5200045a520, 0x4a0520004605200049e5200045e520, 0x526520005a4520005e252000520520, 0x5ea520005aa5200056852000566520, 0x5547200049472000454720005ec520, 0x458720005567200049672000456720, 0x49a7200045a7200055872000498720, 0x55c7200049c7200045c7200055a720, 0x4a0720004607200049e7200045e720, 0x526720005a4720005e272000560720, 0x5ea720005aa7200056872000566720, 0x4d49200049492000454920005ec720, 0x496920004569200041692000514920, 0x45a920005989200045892000596920, 0x45c9200059a920004da9200049a920, 0x4609200045e9200059c9200049c920, 0x526920005a4920005e2920005a0920, 0x5ec920005aa9200056892000566920, 0x49ea2000516a2000496a2000456a20, 0x460b20005aaa20005a4a200051ea20, 0x5a4b20005a0b2000520b20004a0b20, 0x55ac200049ac200045ac2000568b20, 0x5a4c20004a0c2000460c200059ac20, 0x51ed200049ed200045ed20005aac20, 0x5aad2000568d2000566d20005a4d20, 0x55ee20004dee200049ee200045ee20, 0x4e0e20004a0e2000460e200059ee20, 0x526e20005a4e20005a0e2000560e20, 0x5a4f20005aae2000568e2000566e20, 0x569320005ab020005a5020005aaf20, 0x4566280049462800454628005ed520, 0x498628004586280055662800496628, 0x55a6280049a6280045a62800558628, 0x45e6280055c6280049c6280045c628, 0x5e262800560628004a062800460628, 0x5686280056662800526628005a4628, 0x49482800454828005ec628005aa628, 0x4d6828004968280045682800514828, 0x498828004588280059682800516828, 0x59a828004da8280045a82800598828, 0x45e8280059c8280049c8280045c828, 0x5a4828005e2828004608280059e828, 0x5aa828005688280056682800526828, 0x496a2800456a28005ec828005ea828, 0x4a0b2800460b28005a4a280049ea28, 0x526b28005a4b28005e2b2800560b28, 0x45ac28005aab2800568b2800566b28, 0x460c280059ac280055ac280049ac28, 0x566c28005a4c2800560c28004a0c28, 0x49ed280045ed28005aac2800568c28, 0x566d28005a4d280059ed280055ed28, 0x49ee280045ee28005aad2800568d28, 0x460e280059ee280051ee28004dee28, 0x566e28005a4e2800560e28004a0e28, 0x526f28005a4f28005aae2800568e28, 0x5ab02800567028005a5028005aaf28, 0x49473000454730005ed52800569328, 0x4d6730004967300045673000514730, 0x4d8730004987300045873000516730, 0x51a730004da7300049a7300045a730, 0x51c730004dc7300049c7300045c730, 0x5a4730005e2730004607300045e730, 0x5aa730005687300056673000526730, 0x496a3000456a30005ec730005ea730, 0x49ea30005d6a3000556a3000516a30, 0x4e0b30004a0b3000460b3000568a30, 0x568b3000566b30005e2b3000520b30, 0x4dac300049ac300045ac30005eab30, 0x460c30005dac300055ac300051ac30, 0x568c3000566c30005e2c30004e0c30, 0x5e2d300049ed300045ed30005eac30, 0x45ee30005ead3000568d3000566d30, 0x4a0e3000460e300055ee300049ee30, 0x566e30005a4e30005e2e3000560e30, 0x566f30005e2f30005eae3000568e30, 0x5ed53000569330005e3030005eaf30, 0x556a3800516a3800496a3800456a38, 0x568a38005e2a380049ea38005d6a38, 0x568b3800566b38005e2b3800460b38, 0x55ac380049ac380045ac38005eab38, 0x5e2c38004a0c3800460c38005dac38, 0x45ed38005eac3800568c3800566c38, 0x568d3800566d38005e2d380049ed38, 0x55ee380049ee380045ee38005ead38, 0x5e2e3800560e38004a0e3800460e38, 0x5e2f38005eae3800568e3800566e38, 0x5ed53800569338005e303800568f38, 0x556a4000516a4000496a4000456a40, 0x55ea400051ea40005d6a4000596a40, 0x526a40005e2a40005dea400059ea40, 0x5a0b4000460b40005eca4000568a40, 0x566b4000526b40005e2b40005e0b40, 0x45ac40005ecb40005eab4000568b40, 0x5dac400059ac400055ac400049ac40, 0x5e2c40005a0c4000520c4000460c40, 0x5eac4000568c4000566c4000526c40, 0x5e2d40005ded400045ed40005ecc40, 0x5ead4000568d4000566d4000526d40, 0x59ee400055ee400045ee40005ecd40, 0x526e40005e2e4000560e4000460e40, 0x5ece40005eae4000568e4000566e40, 0x5e3040005ecf4000526f40005e2f40, 0x569340005ed040005eb04000527040, 0x556a4800516a4800456a48005ed540, 0x51ea480049ea48005d6a4800596a48, 0x568a4800526a48005e2a480055ea48, 0x5e0b48005a0b4800460b48005eca48, 0x568b4800566b4800526b48005e2b48, 0x4dac480045ac48005ecb48005eab48, 0x460c48005dac480059ac480055ac48, 0x566c4800526c48005e2c48005a0c48, 0x45ed48005ecc48005eac4800568c48, 0x566d4800526d48005e2d48005ded48, 0x45ee48005ecd48005ead4800568d48, 0x460e48005dee480059ee480055ee48, 0x526e48005e2e48005e0e4800560e48, 0x5ece48005eae4800568e4800566e48, 0x5eaf4800566f4800526f48005e2f48, 0x56934800527048005e3048005ecf48, 0x526b50005a4b50005e2b50005ed548, 0x5ecb50005eab50005aab5000568b50, 0x568f5000526f50005a4f50005e2f50, 0x5e3058005ed55000569350005ecf50, 0x5690580056705800527058005a5058, 0x5ed55800569358005ed058005eb058, 0x566d6000526d60005a4d60005e2d60, 0x5ecd60005ead60005aad6000568d60, 0x56706000527060005a5060005e3060, 0x5ed060005eb060005ab06000569060, 0x5a4f68005e2f68005ed56000569360, 0x5aaf6800568f6800566f6800526f68, 0x5ed56800569368005ecf68005eaf68, 0x566f7000526f70005a4f70005e2f70, 0x5ecf70005eaf70005aaf7000568f70, 0x56707000527070005a5070005e3070, 0x5ed070005eb070005ab07000569070, 0x5ed57800569378005ed57000569370, 0x990620108906201005ed58000569380, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xbd062010bcc62010b4462010ac46201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd082010bcc8201, 0xbcca2010ac8a2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010bd0a201, 0xbd0c2010bccc2010bc8c2010b44c201, 0xb4e22010aca22010a4a220109ca2201, 0xbcc83010b4c83010bc883010b522201, 0xa1ca301099ca3010bd083010b508301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010bcca3010b4ca3010bc8a301, 0xac8e3010b44e3010ac4e3010bd0a301, 0xbd0e3010b50e3010bcce3010b4ce301, 0xb4e23010aca23010a4a230109ca2301, 0x9a0c4010bd243010bce43010b522301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb50c4010bccc4010b4cc4010ac8c401, 0xb4d04010bc904010ac904010bd0c401, 0xbce44010bd104010b5104010bcd0401, 0xa24e50109a4e50108a4e5010bd24401, 0xac8e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b50e5010bcce5010b4ce501, 0xb4d25010bc925010ac925010b452501, 0x9ca25010bd125010b5125010bcd2501, 0xb5225010b4e25010aca25010a4a2501, 0x925060108a506010bd245010bce4501, 0xb2506010aa506010a25060109a50601, 0xa49060109c906010ac506010ba50601, 0xbcd06010b4d06010bc906010ac90601, 0xb4526010ac526010bd106010b510601, 0xbcd26010b4d26010bc926010ac92601, 0xa4a260109ca26010bd126010b512601, 0xbce46010b5226010b4e26010aca2601, 0xa25070109a50701092507010bd24601, 0xac507010ba507010b2507010aa50701, 0xbcd07010b4d07010bc907010ac90701, 0xa49270109c927010b4527010b510701, 0xb5127010bcd27010b4d27010ac92701, 0xb5227010b4e27010aca27010bd12701, 0xb4528010ac528010bd247010bce4701, 0xbc928010ac928010a49280109c92801, 0x9ca28010bd128010b5128010b4d2801, 0xb5228010b4e28010aca28010a4a2801, 0xa4a290109ca29010bd248010bce4801, 0xbce49010b5229010b4e29010aca2901, 0x728831106a88311062883110bd24901, 0x72c831106ac8311062c831108288311, 0x734831107b083110730831107ac8311, 0x828a3110728a31106a8a3110628a311, 0x7aca311072ca31106aca311062ca311, 0x73143110734a31107b0a3110730a311, 0x8b9431108b543110735431108b14311, 0x8b9631108b1631107b1631108c14311, 0x6a8c4110628c41109c5a31108bd8311, 0x6acc411062cc4110828c4110728c411, 0x7b0c4110730c41107acc411072cc411, 0x7314411083cc4110834c4110734c411, 0xbb5441108354411073544110bb14411, 0xbb16411073164110bc144110bb94411, 0xbbd84110bb984110bb5641107356411, 0xbc1e4110a41e4110bc1a4110bb9a411, 0xbb145110b3145110ab1451107314511, 0xb3545110ab545110835451107354511, 0xac145110bb945110ab945110bb54511, 0x7b16511073165110bc145110b414511, 0x73565110bb165110b3165110ab16511, 0xab965110bb565110b3565110ab56511, 0xab985110b3d65110abd65110b396511, 0xbbd85110b3d85110abd85110bb98511, 0xbc1a5110ac1a5110bb9a5110ab9a511, 0x9b14611073146110b41e5110ac1e511, 0xa35461109b546110b3146110ab14611, 0xac146110ab946110b3546110ab54611, 0x9b1661107b16611073166110b414611, 0x73566110b3166110ab166110a316611, 0xb3566110ab566110a35661109b56611, 0xb3d66110abd66110ab966110a396611, 0xa39a6110b3d86110abd86110a398611, 0x73144190b41a6110a41a6110ab9a611, 0x73544190bb144190b3144190ab14419, 0xbb544190b3544190ab5441908354419, 0xac144190bb944190b3944190ab94419, 0x73164190bcd44190bc144190b414419, 0xbb164190b3164190ab1641907b16419, 0xbb564190b3564190ab5641907356419, 0xb3d64190abd64190bb964190ab96419, 0xb3d84190abd84190bb984190ab98419, 0xac1a4190bb9a4190b39a4190ab9a419, 0xb41e4190ac1e4190bc1a4190b41a419, 0x828e5190728e51906a8e5190628e519, 0x7ace519072ce51906ace519062ce519, 0x83ce5190834e5190734e5190730e519, 0x8354519073545190bb1451907314519, 0xbb945190bb545190a35451909b54519, 0xa31651907b16519073165190bc14519, 0xbb5651909b56519073565190bb16519, 0xbc1a5190bb9a5190bb985190bb96519, 0xab1471909b14719073147190bc1e519, 0xab5471909b54719073547190b314719, 0xb4147190ac147190b3947190ab94719, 0xab1671909b1671907b1671907316719, 0xab5671909b56719073567190b316719, 0xabd67190ab9671909b967190b356719, 0xa39a7190abd87190ab987190a398719, 0xb41a7190ac1a7190b39a7190ab9a719, 0x729062106a90621062906210b41e719, 0x72d062106ad0621062d062108290621, 0x735062107b106210731062107ad0621, 0x73546210bb146210731462108350621, 0xb3946210bb546210b35462108354621, 0xb316621073166210bc146210bb94621, 0xbb566210b356621073566210bb16621, 0xbbd66210b3d66210bb966210b396621, 0xb41a6210bb9a6210bbd86210bb98621, 0x9b14821073148210bc1e6210bc1a621, 0x8354821073548210bb148210ab14821, 0xab9482109b948210ab5482109b54821, 0x7b16821073168210bc148210ac14821, 0x73568210bb168210ab1682109b16821, 0xabd68210ab968210ab5682109b56821, 0xa39a8210abd88210ab988210a398821, 0xac1e8210bc1a8210ac1a8210ab9a821, 0x729272906a92729062927290bc1e821, 0x72d272906ad2729062d272908292729, 0x83527290735272907b1272907312729, 0x8354729073547290bb1472907314729, 0xbb947290b3947290bb547290b354729, 0xb31672907b16729073167290bc14729, 0xbb567290b356729073567290bb16729, 0xb3987290b3d67290bb967290b396729, 0xbb9a7290b39a7290bbd87290bb98729, 0x73149290bc1e7290bc1a7290b41a729, 0x73549290bb149290ab1492909b14929, 0xab549290a35492909b5492908354929, 0xbc149290ac149290ab9492909b94929, 0xa31692909b1692907b1692907316929, 0xa35692909b56929073569290ab16929, 0xbb969290ab969290bb569290ab56929, 0xabd89290bb989290ab989290a398929, 0xbb9a9290ab9a9290a39a9290bbd8929, 0xbc1e9290bc1a9290ac1a9290a41a929, 0x82928310729283106a9283106292831, 0x7ad2831072d283106ad2831062d2831, 0x83528310735283107b1283107312831, 0x8354831073548310b314831083d2831, 0x7b16831073168310b3948310b354831, 0xb356831073568310b31683109316831, 0xb398831093988310b3d68310b396831, 0xb41a8310b39a8310b3d8831093d8831, 0xb3149310ab14931073149310b41e831, 0xab5493108354931073549310bb14931, 0xac149310b3949310ab949310b354931, 0xab1693107b16931073169310bc14931, 0xb3569310ab56931073569310b316931, 0xb3d69310bb969310b3969310ab96931, 0xb3d89310abd89310b3989310ab98931, 0xbb9a9310b39a9310ab9a9310bbd8931, 0xbc1e9310bc1a9310b41a9310ac1a931, 0x82928390729283906a9283906292839, 0x7ad2839072d283906ad2839062d2839, 0x83528390735283907b1283907312839, 0xb3148390ab1483907314839083d2839, 0xb3548390ab54839073548390bb14839, 0x73168390ac148390b3948390ab94839, 0x73568390b3168390ab1683907b16839, 0xb3968390ab968390b3568390ab56839, 0xb3988390ab988390b3d68390abd6839, 0xb39a8390ab9a8390bbd88390abd8839, 0xbc1e8390bc1a8390ac1a8390bb9a839, 0x8354939073549390b31493907314939, 0x7b16939073169390b3949390b354939, 0xb3969390b356939073569390b316939, 0xb39a9390b3d89390b3989390b3d6939, 0x73149410b41e9390941e9390b41a939, 0x731694109b949410835494107354941, 0x93d8941073569410931694107b16941, 0x521020004a1020003a1020a39a941, 0x4b9020006a102000621020005a102, 0x6c902000639020005b90200053902, 0x5a1820004a1820003a1820006d102, 0x4b1820003b1820006a18200062182, 0x4b9820006b182000631820005b182, 0x64982000639820005b98200053982, 0x53a020004ba020006d1820006c982, 0x6d2020006ca0200063a020005ba02, 0x63b020005bb0200053b020004bb02, 0x5c3820004c3820006d3020006cb02, 0x4a10a0004210a0006538200064b82, 0x6a10a0006210a0005a10a0005210a, 0x5a90a0004a90a0004290a0003a90a, 0x5390a0004b90a0006a90a0006290a, 0x5c10a0005410a0006390a0005b90a, 0x6510a0006c90a0006490a0006c10a, 0x5218a0004a18a0004218a0006d10a, 0x5b98a0006a18a0006218a0005a18a, 0x6c18a0005c18a0004c18a0006398a, 0x6d18a0006518a0006c98a0006498a, 0x5420a00063a0a0005ba0a0004ba0a, 0x6ca0a00064a0a0006c20a0005c20a, 0x63a8a0005ba8a0004ba8a0006520a, 0x6ca8a00064a8a0005c28a0004c28a, 0x5438a0004c38a0006d28a0006528a, 0x6cc0a0006538a00064b8a0005c38a, 0x6c2120005c212000542120006d40a, 0x63a920005ba920006d21200065212, 0x6529200064a920006c2920005c292, 0x64b920005c392000543920006d292, 0x5c21a0006d4120006cc1200065392, 0x6d21a0006521a0006ca1a0006c21a, 0x6cb1a0006c31a0005c31a0005431a, 0x5439a0004c39a0006d31a0006531a, 0x6cc1a0006539a00064b9a0005c39a, 0x5c3a2000543a20004c3a20006d41a, 0x6d4220006cc22000653a200064ba2, 0x6c32a0005c32a00063b2a0005bb2a, 0x6d32a0006532a0006cb2a00064b2a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20006d42a0006cc2a000653aa, 0x6cc32000653b200064bb20005c3b2, 0x240000000c000000040006d432, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xcc000000bc000000b4000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x784000007740000067c0000066c, 0x88c000007bc000007ac00000794, 0x8bc000008a40000089c00000894, 0x8ec000008dc000008d4000008c4, 0x994000009140000090c000008fc, 0x9cc000009b4000009a40000099c, 0xa1c00000a14000009fc000009e4, 0xa5c00000a4400000a3c00000a2c, 0xac400000ab400000aac00000a6c, 0xaf400000aec00000adc00000ad4, 0xb4c00000b3c00000b2400000b0c, 0xbcc00000bc400000bbc00000bb4, 0xc1c00000c0400000bec00000bd4, 0xc5c00000c4c00000c3400000c2c, 0xcfc00000cf400000ce400000ccc, 0xd4400000d2c00000d1400000d0c, 0xddc00000dd400000d6c00000d5c, 0xe0400000df400000dec00000de4, 0xe4c00000e3c00000e2400000e0c, 0xeec00000e7c00000e6c00000e5c, 0xf1400000f0400000efc00000ef4, 0xf4c00000f3400000f2c00000f1c, 0xfac00000f9c00000f7c00000f64, 0x100400000ffc00000ff400000fbc, 0x102c000010240000101c00001014, 0x10740000105c0000105400001044, 0x10b4000010a40000108c00001084, 0x1104000010e4000010d4000010bc, 0x11240000111c000011140000110c, 0x116400001154000011440000113c, 0x119c00001194000011840000116c, 0x11e4000011cc000011b4000011ac, 0x12240000121c00001214000011f4, 0x12640000124c000012340000122c, 0x128c0000127c000012740000126c, 0x12b4000012ac0000129c00001294, 0x132c00001324000012d4000012c4, 0x134c000013440000133c00001334, 0x144c0000143c0000143400001354, 0x14840000146c0000146400001454, 0x155c0000154c0000154400001494, 0x15a4000015940000157c00001564]
private def c_0_0 : List Nat := [0x745d8dd0ba37fe1a1ff8008750ee0033086effe1c0c180f02141bff000f01e0907870001debbe20f0dc003a474ae8c55ba3000e71c4b8a73a315d180086f0e21cb307440037b37b6f6001d0ba27462add0800dedc55bdf15, 0x74a2adc538920cef5df14b77a001f0f1bec6dedeb717e35c65eb000ec6dedffef7df1be5f0be87c2001f43e97d48d5f4000ec6e85bdbffdefbe37cbefe53caf96f2fe61ccb99ba28721a2003e13c2f840039673a7861c800, 0x790ff9d915e2f43a5ef4267f89378d800784f0c83c00000ac212c2655effc003d67c3d8dbd9e03f6579e43ef001bf37eefe7acf85d17636f665f7fbe97d4671f48002bc5e9edbea000e98600e6790fa400763744e84343a4, 0xe5e0021dc3a660e8bb1ba16f7d97b3f69ed5dafb6f6e7c2784f2bf340104818f6f8003007340c81af20bd42584c937968008770e998235745d8dd0b7becbd9fb4f6aed7db7b73d67c2f6818f6f7feee200411180398a61ff, 0x8750ef80ba474a1a7808008770e998235ec6e85d16fc6f6f85eb771ee7dd7bbf78ef3debbdf7cdfbbfb8da36e5afd026200efafce08c003c83007340d7905e9ef41649dc1b82f04e5ef30aff01e07c0400162330f39e515f, 0x21841b8d997338e98ce00074441bb1ba10d0e95d20ab46af85bdbe5662431e13c375e52d2597a6fcf20b13cd3c8fccffaf17a5c6c0023546cf9598f0371e795f9b8e4007fcb13d2e06000af99cdfee98600e6791c0c00763, 0x1cc791e13c371c308b13cb332fccffaf17a4670003db8267ef8d800662431e13c375e52d25b7e790589e69e47e67fd78bd2e06001eb7636f65e9f53af218e9800763744e878086874ae9055a35df8fbf7eefe7c3c0df2b85, 0x184bc0ff40d7e478434bd7064f7d262b0771c0c000ab7def59f0f1b7ce92c34bc8808f94731e3784f0dc70c22c2f34cd3f35e27f9e8701001bf1f7bd67c2e8bb1ba1e021a1d23a515667034be96fe419d3703e3692de4406, 0x6737e3ef7c2e8bb1ba10d0fa5d23a571edfc5590674dc059890c784f0dd794b496dfb81bf3822795283df49e5f9e6ba6000f205594b6fcbc7819cc79af48612f0818fc434bd806505d262b0771c0c003c85e252de5bd0, 0x7c2301983d6742f6a0972d098801fd4167e70440d2af798f78cc015795df40076fefa0c426412ede001f7be1e65f25d78c01ccf23e50007c2e8bb1ba1497ccde47c90000d829068825ccc0038072030399000748e9434f01, 0x7f806000763742e89bdf65ecfda7b576bedbdb9f0bd6ee3dcfbaf77ef1de7bd77bef90ea1df01edefbfe517a75e399f0330efa0c5ffc16822ee02614c7e9cb5da1071d4e9de9198efa001f7f636f70ea1df01f945e9d78e6, 0xe03f2bbe9cd030f6a0915f098801e7018001d8dd0ba26f7d97b3f69ed5dafb6f6e7c2f5bb8f73eebddfbc779ef5defbe43a877c07b7beff945e9d78e6180f81980317ff05a12c11770130a63f4e5aed0838ea764ff80c24d, 0x1d8dd0b7bee3d95eb3e17441a1deef7df1d9bb96fadf6fa5bf99c218300733f5338001d17637421a3b2bbdeccf59f0b7bdefbe37d6fb7d2dfc83771ee4fbdd23a5156f09e1bb1296061c219c001bf3b1ba1338e9a1d43b, 0xe1e80385f0a769c2384bb4000fbfb199c8750ef80b30742defb2f66f945e9d78e6030f65d34120990da1aaf0768003b199c8750ef80ba1062ffdd30007acf87b1b7bdefbe37d6fbecbd980c3ed7dc8d40c000e19c3b86a00, 0x7acf842819c8750ed98427e1e80385f0ae11c25fe0007430ea1dbbde02131f48007e9049283bd0010ea1db30822fcfb1f016f69455841a2f4e43e4bb4001d8cce43a877c07b8bb4ee50a21c0501d6e2428000ec6dedeb3e1, 0xeefde3bcf7aef7df3b7bf37d2ed1f7baf1cd05a1ac36180fe80c7ca7b4e11d80ac7fc7840d1fd7bce6019b83000ebdf001a798660bf3ca706e9dbe14c0d2df9cc8ac034000838c3706df81a383000734afbce7fc003b1b7b, 0x86cf84603fa030e9a0d701f94f69d0bfe3c2068febde704abc0c000661045f9c26062eec83ba7772661c13cc066311c2382001d8dd0ba20a06721d43b66109dbdbfc822e9a0d765ecfda7b576bedbdbb80be17addc7b9f75, 0x2f4f6c2800006012e0999c001cfbac76c32c41433b800a0003ae75b034003b199c8750ed98050768fce08c277d2fbdd7bfc1cd0da1a8187dafb8fe818000140ce3b48750ed984277deebdc194cec7045f9be97f839a0b435, 0xee5d0ba5f44e8dd2391f4ae921400076ce2dd63a6774e85d10287460a0003a6758ed8143a2f5bed1dd39ef35e77cdf9d738e721400073eeb1db028745eb7da394730e57cbb96050001cc79f758ed8143a3f5deec6739915e, 0x3380039a01a0a00038a818e0fc5ba6f59ee1d93ad773ece06bbaf69ebddabaff6bec0143b081a001d8bb66f6ee5c8facf5a0a1d7028000ec5db0286f6ecddcb8b723e9dd5fa8f56ea5d53a9850001d63b6716e421437b722, 0x871d447374f7de0038abe12f4fa4000187b6ebdeb1966f6f8400707ec6415eb000e2a061583ff062e8783b8320a65833b807680039a3a174c0c5ffbb000108e122af74c000188687b5049013a2001c5ba6f1b70600391850, 0x320000c7157d292d583907900c056052743d55cab84825ccfaa06e804f8fa9f527df001fe0c578f0680a3cb75030e1380079aea86241a0000638af55ea9d4fa943875dbdf7c7513c3beba7bc7df657f7eeffdfcff00014c, 0x75ef5882ba1703c221bc38e12430a670a77ae278584c1da2b01aa008570c9e7c3686af21ed710509c4789713e2857c0c812798e49278ab7c0e60fec27000061d7bdb20b0e0863bd1daf21423d6702f29c8a4e0d2f79cc819, 0x804785f5bec75c306000e68670d0fef0d001c54af3c72cafadf66f63faff60ca4fe1a001fdc1749dbd80004c4050aded068876001c87323c1c1dc0c3a001c540c196700e43993d63c0e0614000031c55984117e6fa613bdb, 0x7df069cbc12028e78003cb75030dcb800708a11280c575c80a0970ee421a1d0b97e9a12dcf1e1096001f14023c3c8400428e1c149def0f0010a03770e001c55984117e62b01ac288270e8af716702fa1d0c3b8241a386a84, 0xa412faab95709049e3f54ea7d49f7c1a72e05018000e2a06213f0d73d04ccb42879019cf039573c00213f0d661045f9f0f706e85ca9e073c0c5ffb9e0000638ab307e704613f0d096e11c1ba1eaae561df547d4f1fa9f52, 0x825bfc373e3804ff060bc72bee79dabdf02093dd43cd028040002353c8ecde680b2c4df9cf000031c5600010016ea9e58140160038a818e3665882f3275e1b91b3da0960000c715661045f9c2773c92cbd2b0720f20180ac, 0x61da3b0020fa1cf3fc46cf6dd79050200000c715034e852597a720f23998528241ba011e178e57dea3d5028ff0003eb7d88d5cf000031c577bef8760069d0bb4df5bef7e6fddfc12d2597a720f20567333f639829400, 0x33006400330822ec0183b446c049fe3ed7dc8d409000031c55984117600c11b3e97e67940d010703c2384f0ae168021c437742f6dd790c298ef5c484c1da2b215c3279f0da1af10e23c4b89f142be064093cc3c893df0012, 0x340020540b50604800330822ed1d83f306006808438024f680ca00218531edb89e1a04000715660fce08bb00600400c81a702ebcf015ee1ae260d39733080000018e2a06baaf54703d4fa924b2f4e41e40ac712fbe0d397, 0x774e3083851000e55cf23640000178c34866bc018000e2acc1f9c11760ed008723e520494201a06031460a0077f000bd72a1ccf200800003031460bbf801ca8828e682680000715870ebb7bef83c3be5f403000101e04283, 0x7fe00028b8374304dedaaf843099d143c0200c1f79fb7de0020985155f085edb83743099d143c0200c1c0a001580cc733bc71641df7800706e8609bdb84b07c18ba287acc0082015e20c1ecc173f6bc1c0a0083239828834, 0x810e25c543bdf8000a61097550ec003e17b6e551b39e86e003a7c08ea10c00074781109e18431e87beb7e6fb8100038aef88620000c7448600038aef784e0038af4681000219430862bc203800e2a579f0be1001045eca01, 0x822eb45606a210e41c597a32c39a09f10001c540c01250806b91ba118a305dfef7df1be5f41e173ceb5c23b4158f69c806832d0f787800748e941970d000f19f9b8374304dedc2184ccc0cd43c744e91d28ab86e801ce71b, 0x3c2fd37b800e46fb1cf1e275a0d1cdf110000638a996703c6df518076dc4000715e4604009284e1fc41c0bc078252dc48ac720579f4bb6761c3c007150300438781250806b91f29defbe3956f9e2efa38c1e175ce7928395, 0x6bc3d2597a7ebccb99f10000f6e09a36404eb6093b4e1e0038b39e7b4e55d683506a0003433187bbe000018e2a04391f0f7ed025ce3f378c2b03506c332e69c8b7c32c423886f7df1be78bbe8727c60bd3e982708788a02, 0x760eb5db42220a0c5d44120990d8743aa76a58b88800e64e4783b890d5c1c00715031c59c0f177d0e878c719e35c738ef1ee3fc419899620a0d7993d4159c81c203146d049d7852496f2388000e2bc5b8bf18742e061e868, 0x7ceeb6112352c60c5f6c1284108c263f93c3015e524d0ce0038a810deefcde3199e21c4b8397a2bc601c341476c39b88800e2a060cc996e0e19c563847128d882bafe23c483380006c14a09712001c540c196790f45259e0, 0x7680c5d6c22771054b1755099d5217753ea5c44cb7071580d9c4905ea2ea1d53afe9e038fdbd101c0000c715768141d0831845d57aa753ea4fab838ac06ce278df51e9fc4400010deefcde3199e2019f87f117ea92cf03b0, 0x2f46038c422e2e0c4af4127cee19d984c0a50da1a9fd01c001f0bdb72a593880000a0e85d414c781cc8603f580cf2f890528430492683184bc1c0071503065885ba80ce0038a818021bdc283a17e7be1e3199e2019ded3e6, 0x2120c4fec1585c1338880071ae80cd3f280a799ed3eb0627f60ac2d099c4c00383e1af6df0f1b3c10ea04710158e25c424d21301b88800808f2cccf10001c577b850742041f9bc6333be0071086f81a833f0739ae9ca6710, 0x707c35d080e8781a157bc67e704dedf11739025fb39b1587ed26be8702e520240a7e205c733da06afadc60313fa4260ac2e09805c00383e1ae861e06855ef6f88b81728800567322c8eb789a4d808fc6018c03cce31ed3eb, 0x7e300cf33da7d80c4fec1585c131c98008781a157a4de27019f91e67b4fb0189fd82b0b426713001015fa1e2404fb389800065c35d080e8781a157bf3738fd9cd06b3f6936033f280ae4cf33da7d80c4fec1585a13388800, 0x783bf0003837b6fcf7e01783e039d206a400e738dc08713c4c0b8007e6e0e0ff1101c531c571300107ddd108e22001e33f370704dedf0d01c05f88b937c27838824d80cf34cd0170000cb86ba18781a157b934001af89c04, 0x706e861e0687b704df7bffdf8e050006b158e807338c213c3c1aba0000e0dedba18781a37e20015904df7bff0d701c1804c02efd1423a0808a0dd00007b704df7bff706e85f0f1b80e0c21804c02efd142390158e24848c5, 0x508a0e02035000e81c1ba18781a1d13db826fbdff8513f6e05000e61580d789b8c72613d78c2e06a00209f1302ebc47542ee260037e0c4e2600202c06509bf00070f06a0d4003db826fbdffb83743086133307450f1d1000, 0x828f38b294c18cf01fa8e60a20021e868303048263da2cae19c9f3386a5940043d0d0605ed15f2cafb5f73863fbcce17b93000f85edb952cae79c600074e31602bca5061440038374304e1e0687400d60383009805dfa6fc, 0x1ce4f7b8502cae30b2800e2a144cc908dee141d081087a1a0071812f5049d804c828f38b294c18cf01fa8e62ca000840ac0d4e2c6340673ea0dc9800e2a4237b8507420421e86801cdf38386a0a2735c61812f5049d804c, 0x8660c4629fd7b8ec80b016001bf0623db7cee30633f5721c49cf800754eccb038c001c540800e726144846f70a0e861e868df8310b2c372f5c61d8422e2e0c4af41284108df384c2f8ea4a6386767cce17c353fa59400010, 0x1dbdc283a10210f4346fc02d045da24f8400580000e021bdc283a187a1a37e283210145c996573f0e80b3d87cc93d1b3953c0fd606052824fd0189e17b8058000507430f4346fc506791ca9e07eb030fd852824ef5fa42e, 0x700e4de441ae24149dd4122f80c6130160000638a81001c058cb6f70a2596089080ce42c283a1509015fa0c4098eaa0a8318405f211bba496e4c003b477b08127c05508f21c80522ca0000c71532dc383738672031828800, 0xa0001c1ba474a2adc4b8ae225301a80070704dedbef7fe0d40ba01060eb4fd9081d8800350ac71605c003db826fbdffb837420d5986f802e05b7e3ade1e791f3017001c540c00edee141d081002c6582896582242085867, 0x7e6f19d03db83ee0c07199eaae721bf54400e2f8db93e9fd45c4b8a210531d43a0000cc5ed412404ebdeb39f216e25d0000030415cf800031c57a9393001c57a9b8b00108e120320ce0002806980907d270500010860324f, 0x8220d400383156f6d0071b810e24f04130610dc2838e7e6e2cbfbb46fe531c9c2155f07ddd1080a0000cd43b726001ed8ab706800f0050827c6c183f371dd3e1b867eabd51c5b93ea2e25d02af84266884baa782531c5800, 0x706e001897a844e2c007152f45e80019c748e9455b83000670563a474a2ac28000338e841a8007b704dc1817748e941a8ab8428038dc30746e29c4850298ffdde10902e001c1c137b6e91d2f0d1568038d830860e8c1a850, 0x338e91d28ab02eee9d13bc75e803939e0795c91d1bef7740038af257de0038af26794000ce39f298e29de00002ee91d28ab764ebdcf94c714ee8002003f6ec8003f5790e81d1000031c54cb3a0001c54af15e0000d558050, 0x670562007e8149d11e0738049e5000338e91d28ab77501dde3ca714e24a60e7784ef8a5bba000671dd3a474a2ac0bb9f860ebd003ca0010d21984d778000ce3a474a2ac0bbba71309dcfc3175e801d96f9744781dd000, 0x7002b1003be84f0c218bb2df2e88f03be000ee9d7817740e00373ca7defd5e13be296ef80019c06aebddd017740e00562000dc315ce1e074414a0903184b099fabf5000671000c5182e70f040d818935fa800780f04a5bef, 0x338e05d03e17d507ddb421000e995841f001c55f53ea000671d139f1cc05e187177ea5e9c80ac748e95de408000671d13be298dfdf78ac1cce421817ae2efd5ff800e2bc61fa80002eef9cf94c7deef80019c77405dd03af, 0x72a05a023e53c70ec0019c748e95de42f000f1d423a27ff0be1d8ec7fe000ce2847450bca637f7de059cf8e68090c1cac377ca78e1d800338801d943086e000ce284744e11c49e51cce7a1842f000ffe04421720141ff800, 0x3fe791fef0b000ed38570a001bd8743fd83293f85000e2bc2f84800e2bc2b84000339c2384f070006721defc18c301c4c3b000a10096fc000671ffba2876e11bf3892c6399cf430876000ce3a21d8531f7b9f86e39a1842f, 0x76e000ce3ff87614063408720e05d03e1302faa10bb72983180019c06b0ec283ff509bf0633f4180e0783c213c1c2384f0c49605ddd3312181a1e0bc0e14eb608c1de160c5ccbe07dceb85595f722e61ea9fe2f905c63000, 0x338bc61d84c748e9455bba744e3dcea4b0ceac0c0bf5845c5cbd9e07a8f54e670a6fce14758eb0007f1f6bee023c28007150220440043586cbc21d80076aea8b13ff000ea1d99617d4001db94c7def840019c71308428390, 0x33805dd1390e24fa9fff0a7cfc05f2c04185c39f98eb3fd0b78500080cf34cd70e000671ffbea02ee89c871246a589f2bcde0230b883f31d67fe1770a0006701aaf17450ec263ba748e94558eb4a4a1033b9c4963ac00035, 0xe32000ce7167cfc05f2c2d3fdc60001623fef4b8b0001d639dfcf14000f09e18c2e260001ab8674405c1b7337c700a1ec3c3c3001d70c1e22001c7bc70a5c3c0019c74405dc8712748e97850e680f0c1de3e872c7f385000, 0x7aa663898003380d4633a27c2e7c734088600c217b8e86ee540770a8781a204000338e880bf0a2f4600e6bf5845c5e180e670dc3f88ba474adfc33a4c81b03389f14e30fcf8c962334f9f85000338e95d23d209af4216999, 0x7201b485b890da001c53a474a53055b7e714000ce3a474a2addd25250819dce24b7d8000ce40818d09c6039f8630240bef97d1c5e1cbf52f5c4df5bece3094863bae7d60020540b3c5c60000353c2fd1e38682bf0f61e3d4, 0xdacc43441d0da000ce0357750582642684a05dcfbc1780ef9c48ac7401b5c897c7a6e487404f85bbdc3680006a671cfbc1780e80193922f8f44270e87e61b61719a0da0000c06d0da001e337b20a659c504c7e8ef542411, 0x730f14b03ee7c0784be3ae84a0c4cb000df90260540b01a4140019c02ee81dd3be73ee24563907030a37e06d3f60c1fb06d000671dd3be02ee7dc48ac850f05e03a0720efe0486d75c79a0540b01a1b40003577405dda031, 0x2fa0340019c7742b1df017740e69f88ab1d0e49cc99a2c5041d697e714000ce3ba158ef80bba032c309cd0ab09ce49ccbf1788580cc3de0665f1d6b7b32c001ec4103fedec0019c06a05dd03ba158e437e4097362ac27b91, 0x8241b0343e2802785c50003380d5f5c0818efbdc4bec18d02406a52824eb8360683c2799f6bee7c48d4cb0003381b40bb9f782f01d03ba77ce245639077fbf20490532dbddf9bc6714035cd8ab0d6e45cc3f22c23a1d6c0f, 0x7c82ae1c00e7330b8ffb9b0000d43606883ae68000350a0e29cd3de730fb4559e1724e64b13c67927fc2715f7a05f213419062e28000350a08d5ccbe07dc2acf0b912c2f19e49fe09e57de917c84b05c18b9a0000d5d6bb4, 0x71105c8384e70eec000035062ed1cd39b000531f7b8a0006701abeb703c1f84709810319f60c77dee261085032c7838624b714eb818bb475ae69cda35732f9835c387e70b4ff1960000d4ce3ef712eb818bb4734eb428398, 0x3ff0640a000e2a0600a0140001405584f722e621a4192f87ede9bc90000d4cb3f40d0fae040c60d8fce00b9b75c4300bc3d878ec1cd3c9298ec0003ad76c8d4ff24b7befee0bc0b036f240019c7e8e6dd824be30f7c1a2af, 0x9c001fa383736140273fb82e0cdd6a367327fdfec1949a06c00035338318cb3f47d6e29c4b830d01b200bf373614210bc7703021d83dd75c4300bc3d878f25c439220e051c383309ceb5db39a866fede8a4b3f702dcc81b, 0x20a044f0399022001fa38373613dfec19068eb4ff3fb82e93427800338050631967e8fadc53897061b1f9b9b0a01385584f7310651b03475a1380019c028318cb3f47d6e29c4b830d8fcc2842177f021c401b70ee6082c3a, 0xe0213c0019c87b0f38084e000671c5a002bce001b39d3c0e880a3b286f01dc4bef1cef09e194b036000ce011400ec8af42f7000d80a00033831a043eb702659fa3c7714e25dfc210a0e0c363f302813827b8872406dc3b91, 0x71e6042714b750ecc279097ce581ea99718d0148280009eecdd43c2700ebc1b2b00a08d4b038c3c4f546238e33300d2940c182931bfb857b857c63000338ecdc03af06cac0283d9822fa91a9fe71cdf9da8c43c63a9f8bf2, 0x1ceec0003d47aa731cd80033805c0db8606ce3cc084e73aac1c5905754ed4cb39b7a85eccbc227e892c75b97796fcdc7108e1cf94f1105000730b038e7ca421ecc11734e6c0070b1d6e68003b5750e30cb00002e06dc3036, 0x750ebde896071842602bcd4a4e300033175eed5f73c9213015291e181af4400331212f99e480033805dc5ab0036e181b38f73a138c0905708df9cd97b32f089d824b744414007127e9c3c759cd2c6e6ded3855605eddc415, 0xfa9e180c7ec000bf97b83a5fc007120dcfac003ed7dc8d5e4800740e002838c708df9f538c000e8027b31750f09c03af06c141c60c676afb9e48c471ce6ce615f6fee3f8c8c17a2e30000eb3f8fe5e880074013d98bb3, 0x74a139d897a300736110676fe9308340d818f09e180c018000ce37e708fa9cd817748e94273bc32efcdbf8eb20cf0dd8f032c47fde93b1000671f63a274ae91ce38e336cc5bf84ee21c3885106708e261bbf61cc3b5de3bc, 0x3c8fd80019c06adf9c23a286e05f8500c1cd01e180307d1c5dcf3f37ea58cfe17a78ee41de3b101800037068df10f1983b1000df9c23a286ee180670f39ae6df519787b0f083bb575458806000338e71bf3a286e05f88ba4, 0x7b4e891b3b32c2df026b8d49b00d420c17f2df0000500d8e19ed23684a000ce37e708dee104108220d8ccba471e135f63c401901941bc4000ffddaba046af9605800338e26108507010200038070c590b2000708f9c06406, 0xe1a0d9d8c12e24f687584c86b0d8b1b7c71a3a1dac0b74e039be0003ca79202ba7000ecdf51fd740f9dc68003383af868108163a1be3b374e585be0003380d786af055e1320a83102104474109784eb612b7e334591d8852, 0x1daea9d40c278800075f03e2cea40040d818309c680075ee11bf164810f0dffbb5816e81f498039a58a1ec22752df4833c401508c1b38f7d830406406818a0c050003380d5d7964e1adf0054118243ac050003380d5d7964, 0x7e45f927b8e7a600205b31816000ce38d3c2e1460ba5748ea5f9bc4662f100038f788730b0c0be328d9f69e17a2f10001992c2f9205800338e3dd2ba4788588cd3e646cfb8f0bd17a10b826bc4000e3df63cb744dfde6f19, 0x3ca78600809000671cdba57488d4b13cd184f2e05bf36f7c35eeaf12f6ee1e9800156f4d58067826bc5d1251497c8dce2f100105d781fe7e4f7527b8e2c65f9e9413000f4d00baf7b6f59cf8ec712f4c00413830e81783d3, 0x71a785c28c174ae91c839b1d6dedd4f0d32ebc404bb82f6ea4001e57cc588f23cd7a6000ce03571a785c28c1736e95d23c47a6f61f370d33665df98eb5e2025dc17b788001ecc1115707404c173fceadeebed1d2df8b1b8f, 0x2add7b90822f65bd80906505d781fe7baecdf68e96fc58dc7b7f7a4418b13c3e060240019c2c6e95d239b46a589e69e47e6def86af17bb074bdbc4000f11e9b3175304605bd82c4791e6ba90005f927bcd816000ce035, 0x670053dde1af7cb13cd3c8fcc759ff8320280019c46a585efbcbe1a78e07bf33fc0280019c06ae89c83b70a0dfa1bb9b7ecf25cfbaf014fa9f5ba9748e95d870f66258ccbbc47b1c34bfbdd2c2f2cf1bf31d6bc404809, 0x718e81c03af06cac0283846fcf25ff97f4a4e35261e1770e1460af1000671d00506fce6c1b2b071ee741917b7450892597f0006702838984f0c5cfb84737c3e1b96375ee79f5bb0df2e91d2b3132e5fc33a4b013c0405032, 0x740e317894b754ed5e1b8075e0d95839b7fe731ecb31210669d4b8f80b00cbd9e27b8f90afba9000e01d7836560949cbbcb752fb5ee1e2499035d4800338e95d237b81a789ebbe4e1af460842d09aea4001e1182e15bd800, 0x740e00bf81b7741b9e501b000415d038075ee31788362965fcbf800338ee9c7981700e75c1bc32fef11001e0744051d943780efbc7397f000ee9c79817005fd58383718ea5dab8e186ee1ecc11734f100033121100ddc000, 0x210bc40001b740e002820075ee3178ba906c948a5b8e788ea9da8c372ee16061603c2fb41b00071cdf862bc40006700d97f712fbddf252744051d94071cef09e194b400000ce20086e415d16f93c05fc0042786241400105, 0x766789dabe72127fc003b70180300019c06c05dc5a0076af0c0da52e221395817b18a41860c0d819c50f13e5e02422173d98227fcbd80006c06c0ba5271680388ab06fee14c0af171ce6dff97b2bef70bd800186796023d9, 0x80c318623bc028000629061820538a0140000d80d8174a4e2d00711560f0dda97b7666591abe9302f661137f21493062814e285ec0019c8240440bab04a4e8a06c0c506e2c0a3b3e22788063e73ffc05ecc1185a7f80a000, 0xe2e318000140360447584f00006dda01b0000500d81182a0d80d80006a1301b00006a0c40d80033806c1b01771694900711028e25c200c7edc05f2c043c60500003603605d2938b401c442717b296f080a37f30213c84be7, 0x7b443037380718000ce6fc738fcc280eb700045c580006a1a178800022e0cffba21cc80203a4c70a7f1f42520006721824c00004476a000003037e1813fe000ce39c302000828111d6fd60fc1418c39b7cba21805ec0019c, 0x334e48bd8007e83ac1b01b7b9079f23e400100e02a4d7c80000dc207b8bc615bdc0000d77c3dc000e0c278507b4e31788178790f4080eb022e01c33a92bcef1e9800338e05de0003385fc283802f4579faf17752001d03ae, 0xa1085c93b7702e0f7e1e07328d4b03ad722ed019b878561a0b2c1e020e04003830d81aa0f387000671c3a52000671c49ff0000447590573e5ed2917a06d01c733a2858300ffaf1df9025c5ef9dee141e9bc67d0785f206b, 0x706132038eb3c509c734317450d61b0c03fbbe5ca0c0000e0c283b7842e49c0bc67e6788e619a0d8e45c4bad46af99cc9e63c4001c1bb4066e1dc4800706141e33f301c1b0cd40380a789ec3e67325f91b3ad3c4000ce035, 0x2103df8b81728000283987120cdf9bde4a2e24001e20223adc181b06c141000c786b0d8741e6068135d63913fae621d38b815bdc3638183ce200017d49cf19c0800338e20f30007147fd290ab066301d59e20000d4ce011, 0x730eb1d6965724e64b01650000d5dd0ac73005dd0391184ed01a3e02c0f147438182f03c2600e02059598868856594001613c6f19d6000782f00743ab000044759ff70606ddbc21710eb81b05086a809c48c00682adc8bdc, 0x1d6bc43642b0d8001c18500220d1c038602e579d4bbc3c4001d0011028e020906e068000088eb3fee0c0d836842edcf1388782eb9ca3ab86c809c48c00682ae080100d6fce15a51508bc4b2c03036001dd0ac77c05dd0391, 0x20a051d23a5706fb033b846fc5fc063f62f4f24f2f017fefa9cb3e5808e377c8150180000a04f2f6ee9c08000223acbdb8a7c30840d9ff75aeda08850706f4c36236496f277e409dee785e33e40d6669c917b000e0cf1036, 0x7fe1ba1e43d20e41c0019c774e91d2bec73a19d25b880000d4374127b43ac261e53c2fe40a8003380d60401402e031d4b86e22141423846fce71e4a4b83f08e1237c8223ae090688030f21e9e1800eb86080c0006700bc08, 0xd01b883c3c87a80408009000670b13ae7b4e78b23a240002a17f013f6025f53ff2960240019c75cf69cf164744801c80eb0a4fce0880a817c05ec0092c5068b100006ae203438b3c041c088eb0990acb200006a1a0b23ea, 0x2eea5c30506fce11ffbea1d0054000350150200a3a0700141c237e2feffdf5032744e20374120990d61b0e801800204014018e81c0050708df8bfbc97fefa80abec71a785ed0096620280003575cf69cf164744e4100009, 0x71e138e6963736f68048130140038a81802604c000358100300bba970c141bf384014054341078790f4e681078e3ac0a80006b02006017752e182837e7080280a4127603ac2643586c055f498084709208b7c02a0020400c, 0x7e41377b1620650adc29fc20e0008319770af38fe162000671d2ba47e2f5c26f0d7faeec1910620e000758e78560c80019c80901b80815000e39e21e575c04c0000a7fefa8a580c0000520400a01805dd4b860a0e11bf015, 0x4a23a9ed4117621440001470c1400601301452c0abaa02a0000514b76a8d5c305071c30de48127340540b3e58061440a8007347911a80a296f0c61814710055dc41120eef5ed3a78067f39781500067208b8f74ae9083f01, 0x8228040038f2be590759fc79c5f00019c74ae91fdbfd09a5900019c014310093be028f69d73df20c428be03284705c83bfd496589d23a509a588000160dd010b10001d4311fe9070000d4050c477c051eabcc79af14afb88, 0x3c6ecc0a8003380d40a00c7d308e1270d014efa0fb86402fd1fdbb18223a4ff3b302a0001abc970c14005014018e3809815784ecccb3a846a78c620512c45f100bf420e1b8340168780300003577c3ac2901674500d28bb1, 0x260540019c72a04c0019c06ae182800a77c051e480c740fa60fc23849c340a813e22735be2848223ae097160d0f9e1e40180078460bae0180000a00c7d30921180a77d07dc305002ae38e6b7c78f044758150000280a8c3, 0x724f90cd1610005ec0bbba09ee31cfbbe036eb51b1ff0a0e81c8b982c2584003ef0145ec068c6000671d18c4000144bd81777ce7ddf868000029e13c3296144003bc02a5edcf81702a000633f5778029df17a752e0006050, 0x7005786180070cecdda9fe4020001a8520990d61b1fd3fc0006290a298052090eb2f805a01a8380ae4ccd1cd7985f00001471ee20e69622f80000541a72e730b10002f605dcfbbe3fe1b0280111d606e08ba07745845586a, 0x20c30485401712000be0c582300d272020005302890a029048738eb7b4ef86297c79c30d00b7c71ee203395f7445e901397834fb5f71602f8000ce3a56f8000ce3a44020000a4121d6ef80b40350630e02909402ea5e53bc, 0xa0e3806014824e25c6980300000c03f3300000053be7b2601cd814824e25d73953c2e51f11973000000a412014ef9ecc01300e6dca19772a00005394398ea1e80e9728000053aa7a43a9ca00006aec4cdb7f71a0002880a, 0x744e18053bee22faccb80070c1402881471c60075bf332ef69ca396183c50c00003380280a37f39ae58a590877707b86b960006700501432cee484f0d840e58000351d6131fc9e17dafb8ff394000141c738971a65c00386]
private def c_0_1 : List Nat := [0x8243ac0b41e404fcdfcb947c866884b936fa579f486be18605010000a265c60ba97dee50003860a003009851014ef80a180508315f7bae20a9337cefadf665d00b7c6fe19cbd6fd834e5f7f6ff2befb5f716032e000c0284, 0x87acc1d280006bd01d2000031c579fba30006739e39e0000638af3873a000ce70d734000ce7366fa000340151880680d0000350240d000df2414620c6182048c09e20d83ac1b3c62c280862000779c1f84709014fbddf014, 0x7c8e388499a75442c001e21d6e0c2800a700059d043c7680000d015703c3384f08e0f08e1239a74cf4ded38c2febc40bba52f6f64063b00000680ab81e19c2784707847091cd3a602278a090342febc5d280c7b2eb00043c, 0x49a30de638e3341480038b7b292dd338b0005edcf81774a0000a81a0d0e05d33ac1d7045d8422e19c2784707498df79bb9de73ce9cf73d746e93a09fc847091cd10b74a029cfb31000ef9f80168570f085ba0662ed1ca0c3, 0x6fbc31d3423849c261139ae11c1d2673773bce79d39ee7ae8dd27417583ae08b315e2e94053be02cea5c31970a4f91f29093fced484800740e002800a77c0501a38c0dc14875836794e89e781601892cafc037c9079c5c24, 0x71ae59c6800014051dc14b750ee4bebb8000051ddbaa2fcee00000a834e5cb03b6000e2dda000740ec1d8000758f21d8000212579d600002a579f495e000cc5df38b740000051ff74ae2c0010903492d988007020543401a, 0x770001d13860a00300980a77c051f7bae20bbe5c6f1272cfadd8c3c87af8decbfc74ce3400035762ec400035e66e58003860a00300980a7de4177cefadf69300a3ae0a2ef900b7c0ce5eb7eefedfe57df6bee76ce39dc3d9, 0x76400203c2f1cee4c003be77253198ba2786fcc85108e24664003be4025300a37c0ce5e885393840e6a0f108332ea084000758589e1800703049e1000768ee5dd800034425dc3b9000579df3ef2f692dd4f3274465dc6f0f, 0x3c0f25cb800014eddcf960000e0c0a388744145c9bb2018ee9be2010ce5e9c73c472f068be38f2c0f6426a4f06439c833ce7b457c268000283ac83ef632c3a5278006f88077b04d7fb0652784d000fb9f69602c0000ce3b2, 0x7389440000a77dc1df7f08e13c30bd24b700e8b8799b2c4135cb3eb87b0f00cbc3000e002800a77c051c739b336edded00920cf88cd80076efcc830eb824edc001632bef89db8003364238919b0005ec0bbbe2c0e7c0dbad, 0x7dee34bfa51000fb9f6b86792029df014336e89c424b3fd07dfa3d921466c003c97dafb9c30504a2029df39ce1e5e8cd99b000031c300a77c0520fc23848f65cd3b1e24e700000a77c5f1ecc1f4a25e9db25100094525f23, 0x662ef9c5bc8000eb1c8396000141c5bbe772530ccb31788135d13c5790059cb43c3320000d0527900000d068786f140001572e66de1800014ef9e1ba970cfb5f719b76c7f9fa0345e2f8ccd800028e21c180a6fe945db000, 0x3f6fa4004077cc665f3b96022fa01b3e6000e05c43e8000eb1c03e70003ae19c345e0f98003d77b0f94003ac0350e9ec0000a0f5c003bb7a4f48003c8768429e9000776f41e8000790f29e80000d0419e50007843acccb96, 0x72f0180001a02a7820200072c142000007caff1ff8007ecfadda24f7f8001d624f49e000ccb96662ef9c5bf6000f95f93f5000faccbbf2000f95f63f1000fac063ec0005eddf38b7d6001f2bea760f94003e67d2fa800015, 0x7a8f54003ac330f5000068034029e1c137a8f542685287b0f0cc198000735cdc1300102f87c0f000e5998bbe71702c0040971d028004007a3024003e866205c1a0eb808ebe0340878cf44b09e17a2001c0b8c8100000d015, 0x86200339fc2860003d57ab85c003d27a9f4de9e16800efd0a001783856003c07828500020eb6484b09c006d6daed8e12800ceacfb31c1d6c908400662f45074007b367ccf8007a2cb7068007a2f49060007a2cad050003eb, 0x1e43d17bbf87ef7e2fbef8deffe3fc0f91bdb6d6db6ebb68007c1db5b68007c1db9bd8007a2ce7ea339800efde43d1fa7f4d9cc0043af7798800430f759d19f43a000cf99fe7587200218f838510dc0041d85acfa17430, 0xb0c5540003504608c007152aa30800236792f18073f92c678601be4184669e600e0010e8bd81777413dc677ef77ef1cfbbe036eb51b3c94179cfd56da456efc4e87822e4f627ef70000d44e89d0000d43c078001ef7de6f6, 0x7f20001a85c0b80021d77ece7eabddfbcdb5e437b7be1725541387e916844a91d495d19cb9a3bb1458c007152a4548000350fc1f80003504e09c0043aefd9cfd57bbf79b6bc86f6f7de8a481d61848425a4699168ecb9823, 0x42122c11858b4b5d8c896a8eb19c0043aefd9cfd57bbf79b6bc86f6f7de88b1bf01fafe6480c242122c11858af3694b99888ea58c000350b01600043aefd9cfd57bbf79b6bc86f6f7c09c3f05c916844a95aaaf6620b9c73, 0xb0c0340043aefd9cfd57bbf79b6bc86f6f7c09c3f48b422548ea4ae8c6918b558a8ce0021d77ece7eabddfbcdb5e437b7be1e319c1387e0b8fe64599142254abbc732d4fe40043aefd9cfd57bbf79b6bc86f6f7de8a480c2, 0x3f6e7027800875dfb39faaf77ef36d790dedefbd10111d65ec0bbba77c581cf84f0f02741b3bf0367fdd6bbc7190560886c46cf2515a0bdeef05e000d01ca10b0bce2c713dfcbf016119e481553ac309082468c922cb5023, 0x7deef00a04f46cefd78c121d6059e341e2f831608c0349c13c004072163ae1d8343f6f8ddf80087403428f7ece7eabddfbcdb44f48b89d0f08ad05c4f46c0020380a7deef1df051028f69e9b8c20ce39e243d8790b009019, 0x826e380970c0327ec0043a01a147bf673f55eefde6da27a45c4e8783866a22217c0010e806851efd9cfd57bbf79b68053ef27a45dde09d0f0efa0384f40442883032216fc21db943f6e71e397a73670cd444409e0000680a, 0x7dc7f8be00001a029df04f752e182800c0264177cefadf6930cb851029049e390a2f8f677fc1fdfdbf4be00001a0280a3ef09e0da091fb7123142780001a029f785102813c1b41220c0d21e43d3c4ef383f08e12ef9e397c, 0x849cddecb9d76230f9cc1271dce87583673c05885f3d806f91d1a4d33403dd23cc755d05ff00f0000600780f000141d11fbe1e7f800013708e89f797f498e34731fb000034053be09eea5c30142f83ac1b10b5e2f691b3ed, 0xdb4805be38871e19cfd97a22e4f49704d73670cd41b59b242c00051706ee8cbb94752ec9f7c2fe2830c00051028dfdc78c1713c520904f000034053be0a205027905752e18cb80c0a004d266f92f8eb8ff24b6fb07e11423, 0xf78ccdd10c3706e4dd900c21797bd137465080b2fa9e49abe8002d846d82d26800030c591b0003f6aed45e034040000c2fa3f60001a82a054003d17909bc5f32d64f6926680077e6645f00043a0a2051df77ece7eabddfbc, 0x3c0001a86f0de0021d00d014ef807a01028df03397aefdeefde05176c45f39faadb44f426b9b710588279c3350669c03a205411d7d3160010e80780d76c1440a00a09a421df2016f819cbd3882c4fcc75c1220c13bbf7bb, 0x72af646190b026eddc03335f491816968b8f850eb9e7b02df40043ace7eabd1790efc96934543355366a30b66640038a9aa354000b43320388e0b3c612d0003dd6746640019f1688600711c4612d00001a81c0380001a81e, 0xc0c759bfaf25fe94ef1aff000061792f20007c8eb0c2a66dfc0043a01e035db0510280282690877c805be0672f4e20b13f31d70488304ef448d9c9ba25b0a7bbf7bbf7845f39faadb44f5cd84f3866a0cd328706ec8063e2, 0x27ae6c279c3350669ba6f4dea2a1bc9087e63ae0910609cca1f13957b204ddb981701e894f2d846cdf423c440de0797fa372cc5a2564403b491865d7bb9a75865800e2a598b3000875dfbddfbc66797a097a2c2879d58d81, 0x1c54b796f0010ebc877ef77bdbdf673f55ef3d16143e5604e794e40918a791ae239351be800e2a6b8d7000875dfb39faaf77ef36d33301a05007b88744029df2016f819cbd3b609a58861b830a2e4dd900c217979b7117, 0x710588279c30a24f48b9a862d11199ba2186e0dc9bb201842f2f36e334dd37a6f56f3bc4541087e63ae091067c4e5409bb730232dbee5f2f8df40043a402df033b88ce7eabbf7bbf79e883781e6fa5bd20827a912a929b7d, 0x744029df2016f819cbd3b609a58861b830a2e4dd900c217979b711727ae6c279c3350669ba6f4deade7789087e63adcabd93025a1990cb6fb97d5d8cb0010e80680a77c03d008146f819cbd3b609ae6fbf673f55eefde6da, 0x73613cd4673f55b68e1bb73024f48bb33f44c5a2206f03c32ced2469e680cf51d06ff211be8271960021d790efdeef7b7bece7eaa7b581238a166a5192d8df4007152d85b00043a62ddfb39faaf77ef36d33301a05007b88, 0x10ebbf7bbf7911037a016f819f39faaf4512e4237d15a3241fa41b9ac580003507e0fc000350720e40043a01a02807bb609a4200a388744e0c28b93764031df2016f819cbd1627e63ae091067c4e546190b027dfbddfbc, 0xce5e9c41627e63ae0910619703bbf7bbf7845f39faadb44f5cd84f3866a0cd3a2706e4dd900c7c4e546190b026edcc0b80667e897d0478880e58b37f3a28ea79b160010eb39faaefdeefde3163d073d025061ae2dae6b16, 0x72e11019d040f12dbfc8215a3243f03fb9b1f5311f02a54c8f8000875e43bf7bbdedefb39faa7094188e4d4a04549c2000875e43bf7bbdedefb39faaf44309084d9a04471c200087403407bb60a20500504d210ef900b7c, 0x87403407bb60a20500504d210ef900b7c0ce5e9c41627e63ae0910619703bbf673f55eefde6da666e8861b83726ec80610bcbcdb88b93d73613ce19a8334dd37a6f56f3bc4543e272a04cc0b80f21bdbdf7a262c0b62206f, 0x22e4f426b93210e6cb13b27e613cc08c30183addb9c335004c85c1272b9788336e09cf88cd374651bd37ab79de232e071f03ec7697d33205b11037839a6894d1d4612cc60adfabbcbea796c2365fe03400715030608c1000, 0xe2a53c85800e2a060c3908001c540c18a1960021ac3675630c000eb06cf382880002ae5de180a70065df78502fe04c003ba76c5ec07800875dfb39faaf77ef36d7a26660340a00a0a2ef807a016f8e0dc40677445e9c03b6, 0xa3a80c85b4a10e61e6d8b57de0280d81172e3ac1b22b82b1f40e0b5000057bf10b3a1e89260d616a7aa998b500003cd84130a2044f10340149440ba4b30e0001a88710e0021d77ef77ef0b514f2fe0000a9082175d8a7800, 0x1d60d80b86d2c0e7de0bc00367fdd6c1182a1b00701c5085842895f9b6d2847a1fc6b182409874829c10258c16a0000c30130e0001a88f11e001c0815875dfb39faaf77ef36d00f13aeb942f902d9e88d515201bbdbdf4f1, 0x8741a3c877ef77bdbdf673f5536c8e00fa3b3c443a033a11f6b95470a82d9f818a0000d42a054000055c0c3a46fdfbc81521965b14294f2cde88d515e01b9cfd57bbf79b6b7b7be27aeb80789d16a47009a2b7700280897b, 0xd0055dc00a0223add715e0267f0bd81773e06e0a80f2c0eb4ff86c780f060880e50858428f902a432cb617ff446a8afc070dbdfbddfbc9b66280f23a2c67c2a3a03170906b95823f662800015f45df8f537f3e0001c0815, 0x2a432cb617ff446abbf673f55eefde6da45627406ef6f7c2d4c534a11ebe92891c5e54740f23a8c97b5310b50010e9c080f75de43bf7bbdedefb39faaf78d2847a515e58d40f16a886be8003818755cb172064a20021d381, 0x2f605dcf9ff0d804475bae2bc04cfe01b82a470c52852cc8dc0e6358c03c45b3f05f4001c0c3a75d3b688a063140021d0150d0e05dc00a0223add715e0267f0bd81773e06e0a80f2c0eb4ff86c780f060880e50858428f90, 0x2bc04cfe17b02ee7c0dc1501e581d69ff0d8f01e0c1101ca10b08512ffe437b7bece7eabd134a11ebe97fa515e58d40f23a8c97b5312f20010e8b301c87ebfc0043a7021a007e73f5423fc877ef77bdbdf34af78435dc00a, 0x903180eb316000e061d00f75de43bf7bbdedefb39faa9961c57fc3f0fcc040043a0e281a3eaff0000d438871000054a6afa5f40000af902d832ca91822cd5c97d000e2a534a68000d10e9c0f7ef77ef086bb801404475bae, 0x1ca10b085182bdfb39faaf77ef36d790dedefbd107e10f1b8c517350a8dec346040675a4098a0010e80a868ce7eabbf7bbf78810e7163a7c0785b5767e03c478800874057c877ef77bdbdf673f55e8838a065ff3b43f237, 0x780f060880e5085842895f82bdfb39faaf77ef36d22b13a037c86f6f7de88a90cb3545b05a90d5e4be98091c62c3c67681c3151f45a8008741a1c081501eee0050112f605cb00eb75c578099fc73e06dd69ff0d8f01e0c11, 0xf7def0788710381be6316310e80ce810b9db18d1f0f10010e834381770028088eb75c578099fc2f605dcf81b82be43bf7bbdedefa1f0233143c40038102a1a21d3ae2bc04c07bb8014044bd8172c03acfe39f036eb4ff86c, 0x36eb4ff86c780f060880e5085842895ff21dfbddef6f7d9cfd50f142285e6307140d0fa4087e1e2001c0c3a0d0055d715e02603ddc00a0225ec0b9601d67f1cf81b75a7fc363c0783044072842c2144afc15f21dfbddef6, 0x47c08e3e86f2c718ce80f1000e061d0150d1e43bf7bbdedefb39faa238eb8affbcdb4844e9a17a8935c581d07e058c2b0f91fb6a8ce80006a1582b000e2a674c50000d0e061d3ae2bc04c07bb8014044bd8172c03acfe39f, 0xf77bdbdf673f54471d715f01fef0a698a33b35c43c7d8841bd790007030e834015f21dfbddef6f7d9cfd511c01eee0050112f605cb00eb75c578099fc73e06dd69ff0d8f01e0c1101ca10b085182bef07894d314598ceced, 0x1d6eb8af0133f85ec0bb9f03705407f90efdeef7b7bef781bc0f30110e08e8eb010010e80af7ef77ef3c847d40873a78c5f47cc040043a7021a00abae2be03fc877ef77bdbdf16321735e210875f4001c086802b0ebc877e, 0x874e040a80f7700280897b02e58075bae2bc04cfe39f036eb4ff86c780f060880e50858428c15efd9cfd57bbf79b6bc86f6f7de888e0f121abc97d06f03cc0508a1733b47485a9204762a361731e20003443a702ee005011, 0x21b0fc3f46c8be5cce7237afec040043a70205407e73f55dfa7952140623e40b010010e80ae73f55e89208278c1204e72fa0010e834015f21dfbddef6f7d9cfd57a22c67408599d4c5192a388f5e400231d4410e67400068, 0x1ca10b08512bf057c877ef77bdbdf1d342ec04b19d0217511808007030e834015f2074caf013efdeef7b7bece7ea90880f7700280897b02e58075bae3f8e7c0dbad3fe1b1e03c1822039421610a3057de6da0de0797d301, 0xb0c8f811c7d8be73980800875e43bf7bbdedefb39faa8dd1b03f3320010e80af90efdeef7b7bece7ea9019d02171f4f807e902c580043a7021a00a8f175c5780980f7700280897b02e580759fc73e06dd69ff0d8f01e0c11, 0x1e20000c30e61c0021d06801f204478279b73b886b830001a1c0c3a02bdfbddfbc770028088eb75c578099fc2f605dcf81b82a03cb03ad3fe1b1e03c1822039421610a257d7901e0df01f39faadb5e437b7be602c5999173, 0xd0e061d01575c5780980f7700280897b02e580759fc73e06dd69ff0d8f01e0c1101ca10b08512bf0560386df21dfbddef6f7d9cfd57bcf443c57906f03cc04a698a304599c19d642087d8b47d9b751c43823164946c4b0e, 0x2c61bc0f58aaee5cc2b4617e02e45a800874057c877ef77bdbdf673f54c051b81c9021fa3ec5f3a6c040017b02fe8bc85733f76096c3494e193c800bc1c371d8080002be88b798c184534c1166ae6bc800715030630c6000, 0x2a1a3bf7bbf7913e483f97e119c580f1000e040ac3a0d003ddc00a0225ec0b9601d6eb8af0133f8e7c0dbad3fe1b1e03c1822039421610a305461c070dbdfb39faaf77ef36d22b13a037d10b51e2308c616f5e4c05021ce, 0xde07a40b8311efc31b85670c0021d015189e43bf7bbdedefb39faa8972045687e9471f4e9b830000561d77ece7eabddfbcdb4810e70f103c58ec51730df18580800875dfb39faaf77ef36d01eb155dd230567e058c0043a, 0x603e40d540702fdfbddef6f7c3c4e810b33a74d1f26a62c072b9d7e3f6bc800015875e886118c2debc980f9035501fbf673f55eefde6dadedef9c30f13a042ccec653a68f8b9b16afa071c48008741a1c0e73f55dfbddfbc, 0xefdeefde06f70cc58b19630010e80af90efdeef7b7be3a042d8b1523a685ea23160010e8a73016020021d0152bf01fc877ef77bdbdf7bcf44308c61aa2dee257906f2c6c58e810b3a685ea22f20000561d7a2184630b7af2, 0xde7e61bcee2dc2d9b74eea6eec040001587457e03f7ece7eabddfbcdb43c5019d0216c580e57f2e71963aa460b8fc0b180002b0e8afc07efd9cfd57bbf79b69809631e274085b160395cebf8542e6fc232a460a80021d407, 0x822039421610a22d5797a260290413afa0de3c4e810b8c8c040043a02b9cfd50275f5204a6afa000e061d3ae2bf01c0bf7ece7eabddfbcdb48ac0789d01be8bc8791f29e57cb85446c58c3781e62d630be65fcb4dd1a06f2, 0xefd9cfd57bbf79b6bc86f6f7d13dfcc8b7e02c03f0232ab1912316ab0c55400015efc740859f070c0003438187405406bae01fdfb39faaf77ef36d09d2bc04d15bb80145ec089fc0da05cb00eb73e06e0a9ff0d8eb5e03c1, 0x4bcccac35892e6c39c2576160159f800f0010e80af90efdeef7b7be2da8f811c5f8fa53599000874057c877ef77bdbdf18a2fe5b51f0238bf1f4e717f0010ebbf18ace7eabddfbcdb5e42c317f2e632d9917f0010e834015, 0x5407ef918c414078007030e80a868efd9cfd57bbf79b680789d75c57806fa2f2004ddc22b014044bd8eb3f805c36c072c0e7de0bc00367fdd6c1182a1b0072842c2144af8b55e4c04eb21043ee18aa86f03c5fea3a53, 0xd03e42e4532c00003438102b0e80d38849605dc63c30687f2039e075e5842895fce7eabbf7bbf79e8bc81d642087dc31550de0782b17fa8e94d2f332b135d9870c60010360628316a00034381e280460900a21441a0086d, 0x39c5cd2346118c0000d015efc3c4e810b8c8318000687030e80d015efd9cfd57bbf79b680793d01be88368b571092cf028413a05dd7bc32c20d1c6200218144fe22b82cbc9f80c62c0151208275f41bc789d02171905a800, 0x13a03c5a8c17868ac1a1fc3c0ebd004162184f4af3cf5e457e03fa218c23c1385446c58c3781e62d62ac62462f8e0f2fe5a40cdd32f0540001a21d01a02af0cafc07efd9cfd57bbf79b6a298b618c1bc0f3165f5206c514e, 0x8ac34786709e11c1c640f51a16f4688000303d47a800f45df91d16f9e43440043aefd9cfd57bbf79b6bc86f6f7de88fb03918c6aa6cd641ae318004d4abe3446300002ae040d068874035c424b02ee33bf673f55eefde6da, 0x4a9e437b7bece7eabd14440df184c10c680e3466a1523553645b4690fd1507c707e11c278623a2d93c463000f443e0640d6b7c3e0000181f03e00043aefdeefde2548881be30982f21bdbdf673f55e888e0b39b328c6107e, 0xc211c68ab1b7f4c0c10c60010ebc877ef77bdbdf673f55e8868cd4abe470684d9e0e30b84709e188e8b7cf21a20021d790efdeef7b7bece7eabd1152355366b211c1adc1f84709e188e8b64f11a20021d77ef77ef0e8b84, 0x1a2000630c472e028cdbbe7283180043aefd9cfd57bbf79b68e8b84456f4c636f9302414096fc3fef85df39418c0021d77ece7eabddfbcdb4745c222b4a83184ebba6f6e15c797b7260500504d7b4e20e6906744e00cd04e, 0xefce1101fa29b230a7de73f55eefde6da13aee900b7c71e5ec0a00a76c1343391139b04cb7b8033457cdab7d05a3440043a02b9cfd57a2f2031868cd4355366a30b618c0021d790efdeef7b7bece7eabd111c167366a19aa, 0xfd204f840707235e998d00010e80af7ece7eabddfbcdb43186227b786769c2203f21bdbdf7a22382ce6c8c23186aa7d8ad1a31122986f0fd17cc10c8e0fc2384f0c2de59ab98c8000057c824c1903d4685bd1900000ac3a, 0x3a019c33800874057bf673f55eefde6da18c3113dbc33b5e8bc84d42a46aa6c8b61a0275dd2016f8e3cbd814014ed82686739a5b1c019a9ea0b43380002b0ebc87a29a86aa6c952efce1101fbbdedefb39faaf7911037c51, 0xd003c5a8c1787dfb39faaf77ef36d13d2bc037d179071092cf009d02eebc1a38c400430fe22b82cf3e0395f5e4150eb21043ee18aa86f03c5fea38b00cf3ccb98540010e80a8c4efd9cfd57bbf79b686327b786769c20c8, 0x50a5980e168c3d100ed2463d44367981200005875ba21d865de3bbe2f441c0901932c02c058008741c4680d10001a21d1113451006800011e3186400025c6d6240c6000e050000a77cf6b8915f09b04c620007020561d01a, 0x18f661e80b71c57c193be01be88091f25b035945d8140962c0f16a4743c6329da0160032fe5a6e8358000687020680abc3f45df8096143ceac6c08193ac048003810357530f23a032001c08158741a3bf673f55eefde6da, 0x53c09c6b4488d2aed4591c3b491a7ad0e2a474cf78ad1d97280580024c21e230ec0001a00ac3a702068078b5182f0c2a3a22bce43878c420d03bbf673f55eefde6da27a2750019838632068e5e01442828052878058183b2, 0xf79b6bd1790c28b20f90d707f6062445329c6a8fb5531e20000d0158741a3bf673f55eefde6da01e4f44e95e16a3042a3a2400e4387bc3188418cc1c31903472f00a0a50f00b0302140c9df790dedefbd140e016a48b7a41, 0xb9b5212990700006a1d0150d05f02a3a201e800050b5182f0caf390e1e31083052878058182bb017dfb39faaf77ef36d13d33070c4e8d10a0ec86410a065e88868ad0cf734859f21af4207c00002a1a1c0c3aefd9cfd57bb, 0x13a5785a8c10a8e8900390e1ef0c6210633070c640d1cbcdb8be6936e9bd37ab79de20282943c02c0c15d80b2140c806fa22de9047c1071af73529dd4a90afcc510cab03e0007153484300043a0359cfd577e8913201f98a, 0x46f87ae69eb3ad62c838000350e83400b01fdfb39faaf77ef36d13d16a304af054720e8b87a00786310831983862746880a0a50f00b03019057c8503277de895da8b1e2a787c0f80010e83401aefd9cfd57bbf79b680793d, 0x70203c5a8c12bc151c83a2e1fdfb39faaf77ef36d2007863108319838657c0510a064ef89e80df44274290c8878058180d1cbc02c7c0d653cb6083ab23d18780ca853ad604058008741a00d015702f0fbf7bbf79e8878a85, 0xf21bdbdf7a2effe07c27856944b8dae816cc05a73b6cddfbb9bbeebf0c14b2f9fb2f9a087c30e02c003c828b576a61686011f0001a8b40cf9a09b6052001e8bc877e53cb61a4a366c5a09471875858180b0000d10e80d015, 0x1e02dc98b51825782a390745c3de1a00188418cc15f014428193be01be8bbf65e1aca796c61e032a14eb5812aa0021d01a0d003c5a8c1786151d115e721c3c62106016139c9f7ece7eabddfbcdb4800cc1c3014ef89e80d, 0x583d67af2c0003d6fac2c00021d0680340542a3a22bce402800f016e4dd90b5183c3fbf673f55eefde6da400f0c6210633070c053be27be89591e8192aecaa92e36b320c51660ce2c1bfcee9fea78aa8000d00680ab81, 0x15a690000f1c5e0b4cd800030c1ccd00006a0f01e000875dfb39faaf77ef36d02d088808c100006a1102200067c5ffd968bc9b961a61810005a0bf97f001ecfdb3342fe003d9fb42d0000fdf901f0c387c0006ccdb372163, 0x1ae3c700a921ae0021d01a0d005739faaf21dfbddef6f7c1fb2f050787ef36d7a2334c34cda924825be241a40b31a46bc1b3b59094fc9d3f4872508d70010e83477ece7eabddfbcdb5e437b7be04f1223491c1ae91ae6d0e, 0x182f0caf390e1e3108510633057c0584d012f64273936f8804e183277c4f406c2e2c1ec7c86f6f7de886b1fb5165f349b76650dd37a6f56f22a378963d02498d80f8d046059ce64dd9bb5aeb77149a6f75b42d1660a2303c, 0xe1fdfb39faaf77ef36d2007863108319838657c0510a064ef89e80df45e40aa8d753cb61a4907c28110b32375174c2abdcdc9e768610b605b3d86b80070206a1d0682abdfb39faaf77ef36d016cbcdb807854744800050b5, 0x2bce43878c420c35e07016400028851982be02c268097b2139c9f7ece7eabddfbcdb470c193be27a037d179053cb61a4a360240a878e4fcf85f00480065011f058f10010e9c081a02a1a00b00f016e4c5a8c12bc151c83a2, 0x1884186bc0e01a0240b65e1ac5f349a00014ef805b9309c3e34136cd02498cc1b0ce7eabde6da3864f59401288c08d45d0e21a19e8c96a0640021d77ece7eabddfbcdb40a823a020240021d3810341a0078b5182f0c2a3a2, 0x77c02dc984e1f1a09b668124c660d8673f55ef36d1c327aca009446046a2c3390d161312a294d3a73b4a680087406bbf7bbf7841d1d01e8ca554007152d241c0001a8741a3c877ef77bdbdf00f16a305e1854744579c870f, 0x1af038048d62f83e349e82650db19ce81dd9bb4931b06efbac094460460c9232a32aa534c54c421a43e8d0090010e83401a02be43bf7bbdedef8078b5182f0c2a3a22bce43878c420c35e0700d01205b2f0d62f9a4d0000a, 0xf7d9cfd57a221641c094c8239310b60320640000af90efc5486594f0640000ab811845bec581200006a1d06802c03c5a8c1786151d115e721c3c62106016139c9f7ece7eabddfbcdb4800cc1c3014ef89e80df21bdbdf65e, 0x8740543415f065dfb39faaf77ef36d790dedefbd10d7990308d501298880c59cfba867686b8008741a1c08152bfdfb39faaf77ef36d790dedefbd111c16d310a91aa2d86c2a35883b480e7c8d70010e80a868f21dfbddef6, 0x744e410070f014ef86210633057ce180b726058049113440c8338b01aea15470f82382da621523545b276d483ce7396c52f0120021d01a02a1a1d115ef21dfbddef6f7de8a640c23545be774c43ce73859d2ea8ab407c000, 0x75933c338008741a0888540010e8d10320010e59ff90cc5df807ef6f7c05800009ce602c0680f0010ebd500d00193b2cb4a016000848090120021d06803405406f7ece7eabddfbcdb5e437b7bef445780793d16a305e1854, 0x7b2ffc368b5dc02ec7c0e91744185d800182fec83000768fd8748e9000f947c0f8000fac750f8000eb0cb0ea000fd45c8bb1ae2ec000c17fa35c000eb332e5998bbe716304003f67683a85c8000d02e45a8007d619c33800, 0x212a60b300077ce2caf0000263146280087473c6280078a598af01318a04c003b418a31400068034eb009813000f14af3b07d4598b30007d6600b30002ab018af0007ce140aa800740534a6800759504a6800776fd5e93f1, 0x39e0021d25439c001d01cd39a001d654a39a000c519b842d24d2000f20658cd800ceacfb296536b465800180302628c5000305f10c5000d5fac7583473040021d7c33020033980f2d3eb0c00008750b8b48002bc598b3000, 0x3f6001f5d013f60003413827000327966776fd5e93f17b2ffc369cf39c420f030e29f7a8f39f00000540d1d33ce0008394f29e0008490720e001d05f33c0001ddbf57a4fc5ecbff0db9f3499a47a0ec207bd5064534e69ce, 0x2e45c8006d5da9b4db1a37001c54df1be000054aba03001c54ab95700193da8bbb7eaf49f8bd97fe1b4338bb29a314f86b4d6ba89a16f52707ed0115b3e00000a95b2b60038a95b2b6001f5a02404001d64d2404001f29fb, 0xe8158ab1000eb2a12b1000fad4c298000eb269a98000f9545a8b000fae8028b00030542a85000e060ba85000f98faa7b000054fa9f5000fd9da0df1be001fb2e54a8001e440b0dc1b8003e65a094c001092e493000715, 0x7b2ffc3730e402df2bce0912079c5f5f5d22d699b2e5cf7eb0e1a115e52757d0006f88076fee013cbc800013422844006b4d6ad1d72800cd6eedfabd27e2f65ff86d8149506fa7b20ca1433a8b2fa6f862a98404ac45f0be, 0x62d7e8eb9e000004ceb9d7000cc36b6d76c6c5edbb16001a4b3db5061a0021d33360e0035a6b5604c04001e0602740f0000034054e81d0000f96d83010009310181667d93da8e7176094cb33f581eeede83d5064151e93f1, 0x7a4fc5ecbff0da7c1019be3c09dc5dab1516314f00000349dd3b80082906a15c18f4aeefd14210a8fd5d840f7a0f541942702ccfb35e4f6a39c4f820384b0df6bed646ef49f8bd97fe1b6052fa87b0f18b9e0602c1d869c7, 0x776f41eafa28420c82a4147a4fc5ecbff0da780c8067176a2ca6e9218ac1f5a6b5d44d0b7a9383f6808ad9e0000f207fa8b001c540c1903200021381667d0ae0c7a583593da8e71cd6fd5d840f776f41eafa28420c82a414, 0x6fa00180b7b6f60019c8366f6000f1339000f5d99b34000eb00d7326660018b332664001c0bda66400036316000be9dd301000cc5cb0505f4000af28e51c00084a8e51c0021381667d0ae0c7a583593da8e71cd6fd5d840f, 0x6ec2851749e7260000d38102a12c2580077cebdd6ba5036e40002fa02ee3c00013416e340038482ae30003882aa06dc480077ccc5cb0507100000995f70c001c23ce70a000759e2708000aa96170600204b7d6fa00200284, 0x1e16fdcf0007d0cc40bc087a2a11e2a1f11e4b9ce39d000cc6023af80cfa00bc0840c1522539b7380003412e25c0021d20640c0021d07173600351eab6d0e5c006dddbcdd5ca800662efa023af74a7fc2801b75afa00bc08]
private def c_0_2 : List Nat := [0x50ca18001092d85b0001997cee59e8a842c2fa00883679cccdc54d698a679d4800874678cf000d67ac9a3ba4000cc5df40475ee94ff86c7d005c1a0eb037045e8a844fcc9ef93a3000f99872d0c80e7c00331808ebc0b8ae, 0x4d4b42e2bb60000693526a000f99e8a7e66205df40341d7011d7bbe72012c0dc1164ee5571b9ed876fdcfe82d8fb192b927746eb8c3bb1000665f3b3371406dcb3e80220da0a982749acb599187525b28851c50ceb80043a, 0x65c0000d282504001b5b6ddd1b49afbbf000f9a0233177ce2c28485726e5761be802e0d075baf72012c0dc117a2d8f6627e64edad71b9e894ec5db682d8cbd88ebb775cef1d8800034979de0006ece8ddb8007cccc40bb0e, 0x508f160439372e5ff3aa0677ce2c2839b90aaf99fb956eba95d8e5c6e0d0b37bbfd27b31afee7787bd453a32904f100003514e29c003e6d86fa1988170683ae023af680d457628265db1f6312775c2b8785c07860000c32e, 0x726d83d63952d39cdcb97fceae6d0348567ee7461bc1780af9e26576c6d79d8b69d5af89f536d787a4dd8800cdef8dbd3ea001bcb79b797c6001f433102f021e8a8478bb49a16f4dca29d194827c4001f433102e0d2023d1, 0x4f4c8db66eeddfa09e239d186b8ddb3e2f66fb9f7800ddfbb99dbee00194b286c56b2f8800675ceccede2000030c8d918000349e93d0007ccfa198817810f45423c543e23db23be7161401a1fc808e4025b4a69d9eb40688, 0xd62adf2405620a0ef6cb54c4ff80001a4c49880043af62ff4003e65d6b0ae23fb00006194b290000693fa7f00193b45393699935fc8008741bc378007ccfa198817810f45423c543e23dc9809cd2d701a1fc808e4025e93, 0x158941423da82413019c381cd0da1abfa3fa785f68ac000ebd984117e813019c381cd0da1a9fd704f79578ac000ebca60ed6fd0da1a8ac3fae61ef033066001f368a7d0cc40b8341d7011d7bbe72012c0dc117161b1e8a84, 0x7b6f59d0f010620c4003c6661045de84c8642b019831062001f6bde55f09818bda82457c263ce062001d784c0670e07343686a7f419800661045f98ac46a791f6bde49cabe130317b5048f284c799cbc56000661045f9baf, 0x1129ac664afb88124660007cda2b593e866205c1a0eb808ebddf39009606e08b8b0d8f45422521561a860403a0e9ac1984c158001e8a8478afa1988178100d2023af2c2144afbbe7161b2f6d44196130000152160cc003af, 0xd02d81ae6ebcf6025f433102f021e8a8478a87c47b6477ce2c360500683acfe40472012dd79617361bf3ae76ca65fdf76b2d14fe53fb2930eef1acfb27f7a31fec3586c30cb012e2d30b5ff3993cc301d38311d0e62018ac, 0x2a7bcfe80002a548f280006a20c4180006a1d03a0000d04708e000dc1b7db39e1000025f433102f021e8a8478adb72d693681ac8bfe757368199e8e6dddbbf706df6ce530003e866205e043d1508f151589d902398003e6, 0xace679c1000662ef9c58507a2a11e2be84a12090a2282b682240d03130df8aca50000054ac959001c54ac959000eb23e37e000055142280000550a214000f983a0838b51244c1e53ce7f640a4e4a0001f31f54074d927000, 0x7d0cc40bc087a2a11e2a1f11e39804e696b80d075c0475eef9c804b0367f20a9610a39d5f139d67a30de0bc0dddbbf722be2887853d3235c6e79db44ad7c471280f419ee0928000b86ef13098270493303e1550ce080055c, 0xd8399287b32fefbb5968a6ca9fd94b3d30eef1a66e0dbf94f6836fda4fec6192e742434561123cc1ac55be480ac4141a72bdb2d51f01e77a53000381c6aef40001a2128f91f0000d10e88690d00023d0f92e894e84003e6, 0x66205c1a0eb808ebddf39009606e08b8b4a42b05586a21a302d5c3f3182b00043a4088100043a29c538003e66c8fa047b3102f021e8a8478a87f3de816b8e4c04e6929997db06eb0683ae023af77ce402581b8227f20ab8b, 0x810f45423c543e23db20341d7011d7bbe72012c0dc113f9055c586c2c21446614c29c81902675ced94cbfbeed65a29fca7f65261dde7b27f6ff61ac361865809716985a2b0741e60d6ff9f201e620ef6f6a3e158001f33e8, 0x78a87c47b6477ce2c284047639ef40809726d71b067ad542b19f6757368199fc851980033d809d02fa198817810f45423c543e23db23be716142023907de2b337be37d42a91a4a0158001f36816c0d7375e7b012fa198817, 0x7a29b5892d0b8cec4003d1508f15f433102f0210587825c45ca6250000cc5df40475ee940dbad716fa00bc0812688a2714c0001a08b917000cc5df38b0a0fa00bc08808e4337be37d42a91a4a0154001f433102f021e8a84, 0xf99f433102e0d075c0475eef9c804b036f45423c58107f20a9610a257e6316c196795ed44d50c3d2bb3db000e0688bda001b1f633597ac00198c0475e05c7a0b2b88f18003e67d0cc40b8341d7011d7bbe72012c0dc11, 0x72012c0b8347a2a11e2c083f830db208f77ce2c2821f9263add781b82a5842895f6c1bad3fb295d6ec5e344e7ac471ed8237b459d434c69e2795f680087459cb38007d0cc40b834808ebde8a842c214626bdb3ca67a213db, 0x7d0cc40b8341d7011d7bbe72012c0dbd1508f16041fc82a5b0659e57b4a1a78d761e8fe8003f3dd6fd0006ecddadddf98007ccfa1988170683ae023af77ce402581b822cb194eeb658001e8a7f503bad408007ccfa198c04, 0x77ce2c2821f9263add781b82a5842895f7dcfb540b2c7e8ba5d8bc67ad1388e3fa7b7318119677b4fb4003e67d0cc40b834808ebde8a842c214475bbe72012c0dbc58107f20a95f7f5318b3bda47c67a31bdb164f6c003e6, 0x808e4025817068f45423c58107f061a1f11eebcb08512be9fd94ae9762f19eb44e258471fd4c69c868206000874680d00000d04b096000dd9bb5e23fe000f99f4331808e4025bc07824480b8347a2a11e2c083f830db208f, 0x49292400015034770ee0000349d13a0007ccd71f4331808e4025817068f45423c58107f061a1f11eebcb08512beec5e33d689c4b08e3fa98d390d03b10019e32597f826001f433102e0d2041f708d242068007ccd71f4331, 0x248a597b490a2f7804e84647175e0b0008748e11c000212a594b0007ccfa198c0472012c0b8347a2a11e2c083f830c75baf77c06e08c152c2144afb8b0d8fe9edcc60b4678d03c6ac008d683d67b6001c0e3b78c0000d109, 0x47d18ce9800034054a91d33df4c8a90007d0cc40b8347a2a11e2c083f901d8726a5a1705680007cdb020233177ce2c28493c9cfa00b8341d6ebdc804b037045e8a8478b020fe4150d8f59a8a6d624b432fee878d91527355, 0x7a2a11e2a1f927031ae390096f041a1fc1861b1d8a743b8925ed9d32d832de31d3000f99b23e811f01198bbe7161400bc087a2a11e2a1f9260d075baf72012c0dc113f9054b085182c470a60f41658216816a2a569ac905a, 0x7d0cc40b8341d7011d7bbe72012c0dbd1508f16041fc82a58428a493df886b416a3de001f33e866205c1a0eb808ebddf39009606e08b8b0d8f454228065700cf7800e2a060c9993000f99b23e811f01198bbe7161400bc08, 0x49959ccf4cd27da41516ccc42db5af32bdd1b4201b55272a0e683cc34c69800109544a88003e67d0cc40b8341d7011d7bbe72012c0dc117a2a11e2c083f9054b08517165a943568acf4d43124c16545622935500001f3193, 0x2beefa681247f5318fc00002a7e0e98007ccd91f433102f021e8a8478a87c478cc60f939c9e7a6b9b01acc1369a1e105c0d808ef9c58509269401a3900967f061ac7818f01e08eb75e06e089610a257c361d33267bd4061f, 0x663011c804b780f040b8341d6ebddf01b7a2a11e2c083f9054b0851406930c81bec3ea1a8a93ed989e9b6e5fdd0d54fc14eae8bd8c1dc37e08ecfc00087460cc18007ccfa198c0472012de0bd1508f140bc08068ebcb0851, 0x1d6ebc0dc152c2145e26c06b2d36099a63a67e2b396a33c4d666b2327db309a8007cccc6023af77cfa1c804b03605c1a0eb7a2a10b0851c3e931402a2ace67a669359e83d0595c326a0008481a48aa00003e6cf4d6609be8, 0x87481502800212a94fc0007d0cc40bc087a2a11e2a2b13b240d30007ccfa047b3102f021e8a8478a87c66078416c1f2740dca6d92023be71614249b93cf49401a3900967f061ac77819db3abc1224fb5ae3fe818cf855669, 0x6dbb99aa139a2f3414b14e7b55f48e2149f84d4003e6cf4d65f4331808e4025bc078205c1a0eb75eef80dbd1508f16041fc82a5842895face5a8cf61f99a7e15113edc1ad9b6ee66a84e6681ae2b731acb91c40b3f152800, 0x66205e043d1508f150f88f6c80d075c0475eef9c804b0367f20ab8b0a058428b070f082f3ae76ca793a49b3e2fee4f34e7a15494061bc1780b1c893ed6b8ffa0640d26bafda6359d1e69952a034986fb0fa86a2a4fb706b6, 0x60ef6c0067bd24d39ed00072b9a5d8800012ddb34b2b000f98c13e866205c1a0eb808ebddf39009606e08b8b0a1021e8a8478b9d729e4e67c5fdc9e69d699eb509877788ac4ec9e4f4c8ed5309b4b7a8f3aa5000f98663e8, 0x288fb5b3c0cd72d3769342de81da412142b740e0695a3573903b0007591ea06800662ef9c5850808e403b0837331250c876000f45423c57d0cc40bc0840ce6dc98e6d4303000413caed31f6800656e55d8e4dcb1989ed7bc, 0xf989a982198fa198817810f45423c543e23db2034808ebcb08512beef9c58503f8e4025aa5736819cec85186f05e033f670af855693d6924f5abdb2fe4613d3236dab8df139e76d12b41689238cf5b2bf3dd9bb5fa680, 0x2f021e8a8478a87c478341d7011d7bbe72012c0dc113f9055c586c0a0e6d0339d81921461b3f670af9d8e93d689e991ae32ff4d1cf3e2499128a93b6d05a259eb65238fce24e800b408cf51ea000e071d1ea000054f515a, 0x3303b77ecc4027de64e60e1d8003e6198fa198817810f45423c543e23db23be7161401a1fc808e4025baf26a6083b0333a0568f5675c9ccf8bfb93d69a87349874562764f27a64770d740c325c50a29876000f99f4331, 0x30f07c000150347660b8007ccfa1988170683ae023af77ce402581b7a2a11e2c083f9055c5ae33ea7a952daa05466a065a52a50580003320e422bc40c000141110936c927952800dbfb81ba9ea000f999881730eb4161135, 0x26b0b7636c724f058c83230bf2420f9f582e5c0c6534aee5aa0b0007591e60f8007ccd91f433102e0d075c0475eef9c804b036f45423c58107f20ac16b86a020ba7a83f65143292a2105800109524a480033102f012c7578, 0x8440030c61c59708800018640c80003e67d0cc6023900963303b34a69da21283c060feb0b4e73cecf073a91267cd9047bbe7161400bc087a2a11e2a1f4161e2498343f830d63e7a726e57618eb75e06e08c152c2144c3bbc, 0x36f45423c58107f20a9610a25a943534a202c8b63a9846001f33e866205e043d1508f150f88f726e541a0eb808ebddf39009606e089fc82ae2c281610a26419185f6412420f9f54505c0d518caf87e14b4222d557e3983e, 0x1a2361b31808ebc0bbb6d8db1c93c241e82cae1c24001a2361b31808ebc0bc17406edb636c724f08e120f416570e130007cccc6023af77cfa1c804b03605c1a0eb753470b6424000f99f433102e0d075c0475eef9c804b, 0x3f9054361610a2a013d5948590b8f565a2e09057b0b58c96a9f80b21f313a170000d03e47c80003442520a41000e068b42e000e071942c000f9a136c3663011d7bbe7d0e402581b02e0d075c245009eaca292b0d868fec24, 0x224cf80b8347a2a11e2c083f830ddf38b0a124f3d39372bb0c75baf037054b085184d090b528685cedb636c724f08e8824c2d8a4a62d7f29d08c003e6808cc5df38b0a124dc9b957d005c1a0eb75ee402581b7a2a11e2c08, 0xcb5240155942e0a49208f9b0d868fe876000f99f433102f021e8a8478a87c478341d7011d7bbe72012c0d9fc82ae2c361610a25a9434648582c91daf689cfc2d50f91f2001f33e8663011c804b781a23d6169ce79d9e0e75, 0x811011c834841e1f2498cc000f99f433102f021e8a8478a87c47b640683ae023af77ce402581b3f9055c58502c214466076694d3b61e7ad10e4dcab070f082d287ac92630cb4ac7ce79d59f0aa82d0a3c1c22846b8cfa9ea, 0x78b020fe407444dfe0ec160000540d37f6fe00326e5869c940003647d023d98817810f45423c543e1d86667b012e4c7c8acc9a2b00033177ce2c283e802f021e8a8478b0119f337ceae6d034851f200198bbe716141f4017, 0x85a5a7d67aed11ad3d83407fb97d9bc1d6c7983d942c000a1198bbe808ebdd29ff0d8fa00b8341d606e08ea36ebb313f327be50980035cd7ade1b46ee848001ad6c6d8ed6611000662efa023af74a06dd6be802e0d1e8a84, 0xd97c94027485f7d083993a970c800381c710bc006927d0cc40bc08808ebe0321f11ee8dca8347a2a10b08512beef9d29ff0a03ac0dc110be6424f41f82e630b7d4920e0cebbc2e000424b796f001e891be5bf48d2bd2c22, 0xd4709355b68d00fa198817811011d7c0643e23dd1b75d4ae57593be74a7fc36050036eb5e8a8484d0b2175f286476d4027cddb27aca35d13e905cc4b51801ee1d8007d0cc40bc08808ebe030347a2a10b08512beef9d29ff, 0x876d91a844683a8d9384480be64192c034f91a6a496f20e0cebbc3b000e8dcab3177d011d7ba53fe1b00dbad7d005c1a03680ef45425f23b6a02d557b06656949152b231200001a4e09c00064fcf8cde23000cf7a49a5422, 0x37055d6b8b0a10ef51c516eb97752b4541283b67d96732a9855d947308b22a000db3b61b1c51000e8f51b95d259ef593e866205e0440475f0181a3d15085842895f77ce94ff86c1d606e08b4a11e87e116c3849aadb4680, 0xaef6acb78288d20a00038183d07800395690edd98bbe808ebdd281b75afa00b8341d7045c586c0a0f454245468e83752b981561a9ccbe445ac9aca5f25011500034876e7a9f433102e0d075bd1508f16041fc808ebddf3a5, 0x46e9c19881746d9ef49350747a8dcaeb27d1022023af80c0d1e8a842c2144afbbe74a7fc36050036eb475c1106d01c2f99064b07a019e34f8e62a49070660a1099f28b51a69c0823eb2641400002a30a2d00002a7c8f9000, 0x8107f203c0475ee9538236b841096c0c31b719e29c790001a09ec67000941cab4876efa198817068f45423c58107f203bbe7161b2023af74b15213b504e08db27dc22f81096c0c31b6e733a97f0517c940417af71500043b, 0x8f25bd20b9368a10a2a0003a056a99b45000941a43b73d4e9019be866205c1a3d1508f16041fc80e56a0b0eb808ebddf3a5037055d6b8b8a8285172a583b975a2a098f2e4eca59611ea9b67a09000fa198817068f45423c5, 0xa257e325470851f00033177d011d7ba5036eb5c58508f3a95baea341a1e9cc47a000cc5df40475ee940dbad7161410707b7331e4001ea066fa198817068f45423c58107f20395a82cefa023af74a06dd6b8b1428b952c1d, 0x3f9011d7bbe74a06e0abad822e2c360502c2145283b74131523d47cf448dc47c3b2e05fd06c64cc0f79cc2430d500d048003a0fa198817068f45423c58107f20396f4831f1a2c7c000f45423c57d0cc40bc08069011d7961, 0xbe5a94eda8068f6520642fd109063201e8a80021de927d023ddbb3177d011d7ba5036eb5c586c7a2a11ca98c85d7c8eda804fb206ca40c85f014502416603023241e73007d21800690e9019be866205c1a0eb7a2a11e2c08, 0x7161b182a61158d29a77acd865a739c2d1f294104b9372b152175aabe505c560007d0cc40bc087a2a11e2c3b2ff9ef4934ad87efb7b662cea819cda1f11eedc1a0eb3f9011d7bbe74a06e0abad822e2c3605072a63217243, 0xceb9d95e4a10014e2482cb5960029b5c5197240004046629a8f3d898a800198bbe716141f4017810f45423c5808cfb3ab9b40ccfe428f9000f983b3647d023d98817810f45423c543e331d20341d7011d7bbe72012c0dc11, 0xd26fa01a0eb808ebddf39009606e08a5064ef453f34af585a739bb111f021423c543e331d26c385a7f20ab8b0d8140b085192615c0f58c85e5c149241499151659f55c76aa1ac36186669ceda5942794fee0faaa59d65800, 0xce63e5282cb7271d8003e67d023d98817810f45423c543e331d234af585a739ec385ba4c1a0eb808ebddf39009606e089610a257dc58504a0ec53f3275960cce947aa931f22a203498632bdacb000eb23b454000f9998817, 0x808ebddf39009606cfe4152c2145cda0673acf4730c3dddbbd5f2c23c29e991ae8704fbc003647d023d98817810f45423c543e1d8660ac8ed9ef408097de3e4560001581d9f433102f021e8a8478a87c47b64694d3bd6169, 0x652d67464760d62ac3dbe480ac4141deb96a999f78007cda29ace8c7d0cc40b8341d7011d7bbe72012c0dc117161b0284087a2a10b0b99180e9c18a0e8076ad35b09bdb1d8003e66b8fa198817810f45423c543e23c1a0eb, 0xd4ad1f44680f58da0b4eec85b0ca173f9000f99b2076158b95f408f66205e043d1508f150f8cc749f10c08f9154d032fa610683ae023af77ce402581b822c15c586ccf7a05c9b5c6c19a726eeb7df9d73b17f7dda29fca7f, 0x3192bf54314be89d924df296a17cc816a03d1d63a8007038e65a800030c518a0006f128f776ef6ef2bc0043a67528c004768f4d2e3b000db3b511b47a001b6369a368ec0033de92695b0fdf6f6cc50edcac13d8cdd612350, 0x2fefa2043d1508f150f88f76ecc5df40475ee940dbad0683ae08999717bdb3167573681a5b236487b3121800d87efb7b6620d907616b182d300df27ac3c6a0d3886bd10e61a387a96d2d80006c72bdf8c14287499d7c1e80, 0x46d0b9bac246e1a961965d68fbb5afe8096c0033de92695b0fdf64d7a2a1198bbe716fa01a40475e584288eb74a06e08bc58107f20a88f8765fe3aef6cc4edd21cb64860033065746cdd7664b60019ef4934ad87efb26c3b, 0xcc5df38b0d8fa00bc08808e41e8ba7b591d4003e80683ade8a8478b020fe331808ebddf3a5037056089610a2e2f4967bc9b1d847b4a877b0cbfc754872d921800cf7a4a3b34ad87efb7b662c9b0ecbfb956979832be5c, 0x83b98c560cc0010003b0ac000f99f433102e0d075c0475eef9c804b037045c5850810f45423c56c823d0f876198e90567c45ca60582a611f2fbda534e412941c9c3b7f25fda3ea5d0edd521e576c71d435b267336a916876, 0x201348003e65c733c0066972acae5b00071e2c9fcad08ea002002d05a0000aa8f47f2002001551642c80033958eb1c000136021e19920b48719e27bef0005548da4300004d15a2d000d272935ad8bb11aca090019d59f237, 0xf9681d03000f5e4f503001b7f7036fa02001e0bc029140000364159390004511582b000784f0b37800009cea5ff533fe788d9b754d7000f05e0112224001c7cb699f3485e3b69a6002003b676c002001551782f000155, 0x1da0019f37d706dedc2b34712e321ac3657950aa5167a96001c2617a94001f2ef1de9bd576d412ee56e8b542000424bb977001c54bb977000e12aed41000f98fd51a000054fd1fa000beacb516000f9683d11000beaca507, 0x60fad2d8000cb3a499c5ab000beac1596000be9c858e00198804d5dcb2c1ec3000305ef2ae8007cbbd77a33e6fae0dbdb85668e25c65162b746aa58ed782f0089148a2f340b3d4b000e22684d0000e228bd170005559c8ed, 0x706dedc2b34712e3180a8d3041e0cf23b8cb8840010951aa340038482385c003e6590b2000790c957cc004007277ac003e63e578000400b9b75c003e67d0cc40b8341d7011d7bbe72012c0dc117168d82eb93b9a0032cdab, 0xc72001c260fc700000997c6719d59f66f3f17cd4b1776fae0dbdb85668e25c6173cecd230bb8f1dab1de0bc02245226814e2cf5cd7b1837e091b10e05c5c32d8705ac658d4003d78ef8c8003ac8ef1dc00384c358b80037d, 0xa0f52cfc5f3590a5b1ac3586c30d5e5427de59cc1638c7261d46881aef8e819e4ac969b732542000f5e4ce6400100136a6d000f98a964b000f9b2564a000568e863bb8232f250003a00ccad532c76001f315ac74002003bc, 0x712e30b394eb2d9745642571ecc8b982a3f0a99cab2bbafa4eb9b385ec60f2f3f068c91aa1621aef818f7621000ce4f71ee000f977aef4cb45f19c67567d97737d8e6648bb3b1ea6fae0dbdb85668e25c640971f782ebdeb, 0xcb597db6e3500004df297fcba2b1beb836f6e159a389718538b3d96b6002710e6fc4200009be5cba2b0bfb7d706dedc2b34712e30b394eb2d6c1bb693671979a336eb1ccc917507f67886a5e2100004df2b7d706dedc2b34, 0x712dedc650304f446a59ee3f19a7108007cb97456586cdf095beb83b1ccd199301f665ff10e356ec285175d7d279699c65e6dcd1aa5d42de9bd4bb9ee304fbde0bc0224522681ee000e3d9918751b5df031ee3dc001cadb0, 0x800cb140800800a04470006022759922d89e4d32eb3471385dbdb8c8a01884702e34d3d108286af545d4b062001000d31a60000d41702e0001a09a1340000550da1b0010013567400005508210001bd37ad0167d97628b34, 0xe2275ceb000f5e0fe87000f5dc8b91000eb1c8b9100104df6b4c2ffa3f3c000ce8e3d8733e413bd37a97fd646099938d6021e1bdb34a028b44ebef18644a802c74a71d710a1b0c4fb8472815d3719960007ccba574800, 0xa00dec61ac74139d9c687869188757eaf0000246645ade9bd73ab3ecbb35d8089d6648b50497fced1d50844f916cb3406e3380d6b3c366cfedbde26ccd80d37578006fae0dbdb85d01b8f3c089102e47439343806ea759c0, 0x7185bcb8237dc4001c2566db400180de0da940f6a80067210b6a000664df5c1b7b70ae18d299e9a3b4c0034168dac358800de9bd5bceb0000c1c049961990a26f4d7f0cd473ab3ecbb3932f341deacc916b0113afbd9a6f4, 0x60f9d59f196668ded9922d602275f78c30f0e3563c7589f34f3b112198825c4b8c6fae0da44289af37bc3351d5fac358938cbd39369ed5db516b71511dd2a1953518d5e001c0d18a30001c261ddd2001beb836f6e159a389, 0x800e79cf000664c0781f071c113f840006723807000067211b838006727df818002aa508a1000df2e3d91ccf76dbf0004004f5be4003763d5be000307012659bdb34664c051689d7de30f57e39defabc0040026bbdc00009, 0xa003b472c3586d52a508e500196272586cd2cd1c4b7bcb397b85b466dd9bf7a6f53f145e800ed1cb0d61b54a943c30003391ca39400346691ac7586a16ddc2c00334712dedc6709a2aa1b850007114568a80071148f84800, 0xe1a60b1c987b87c3400013690cd1c4e1fa2adf5c1b7b70ae3326e58cf0d19a096ade959c9ca0337d340a75745ec60ee1bf0477c3400384acf59c00384c3f87c003395d1c3000334712def37b466907e386517d42d077a6f5, 0x70acd1c4b8c71ed2004e75cec3319f20932dabf7c658cd33932f34168c35b7aef4a02c8f7cefc86b0d861abc48650b8439ee1439526167e1a65800384ab9c34006f9668e25bdb76e179bc72d15284f0061ac7e19c3472800, 0x7d005c1a036400f3c75bbe74a06e0ac1dab459f09e0f525c58003ac79ef3c00332603c4b89c4de280019c9f1e260019c83ee2400043f0ee21137888000d049b8800002685f870002aa4af57800664e358087860edf5c1b7b, 0xc9cd699938d6021e1bdb3418690f57f11f585a739e75198cfb8a717bc1b538c44ee320019c8dbe300032937d706dedc2b34712e321ac361872878bf17001001c2716e2e0020ef163545beaae132cfc5800331808ebc63961, 0x32c000d51ae83f0360f8007af036068007cb07e0f8007af07e0f8003d42664f41f40707c000351322640037d706dedc2b34712e331716adb5c68d562e000e12b171a000cd1c4ee9c5ca4b17000672b556a80060e65b2cce4, 0x344252524a0000540d1d65aa0019937d706dedc2b86668e25c6301690c1dc6996c9d965ad3509c99e9caf191dab1d6a99b8ebbf32d1ea02c5f20ee5dceb9db176b12257836a6706a3ac20ff1a33c5ab6993899c80cb9cf3, 0x6030343b84a96919315d398183b53bf1b782f00891488b145c0e0770010e80e01c0006722c4580002d47ebf0e36000340fd1fa0017d62bc560019a389c2ec0525177a73c64255c28d41778d000672128250007ccaff8c800, 0xb85c700065d15961b37e93cb4ce32f63971e61e12c5a5abc69a3676ceadf5c1b7b70acd1c4b8c603a1cb98772192d0611d60ee0019c83a3ac0000a81a184308001d6185190610007ccdfe5a000cba2b2c366f668e25bdb8c, 0x7caddb49b8f30f8e77c65d1599699c65e6dcd1b7aef4b0d9d6c733245cc0450e6f84acd1c4e173dd50a2d2d5e341dc2ef1eb858ad60077000ce5602c0000f5f8ef1e000f9cbd81730fc738e80072cfa1f381106d01dde2c2, 0x2e67b9604b421641e06190be6840cd292aec1dc0040021642c0001a02a42c858004bc42e9990b0018e5a3301a8475960464ade431600007595beb78007ccb0aa100071e61f1cb7b668c078f5c21878e8eb2438cf13cf7000, 0xa94b59452d60010e94528a000beb162d6000f996b2c0000f996c25e0010013810b000dc83b877000f972e8ac6eda4f2d338cbd6399922e6022877c586cdf09628b7d706dedc2b34712e31c7e3930e1dcb7a4104f7af43de0, 0x681be1b76f5de9976c733245cc0450e766f6e3c3ba362167b92f43586cbb7163eee34d843b8006ec7a9b7372dc7c680037b4bd0d404c369439bdbeb8370ad99ff2c06b6b58bbd41ae2683160007595c6b8800668e25bdb8c, 0x3dd5bc2ee87cd26fb918006dcd077c6a1e44002aee62ceacf86671f664c072c6970ee2851708fe4140f9080002687f900007cb63b8f800abb98b3ab3e198d6b3d6880eed2a72697c58001f2e590139d4bfeb4305979b966f, 0x4d0372300065aaee6271e608c3e3969066f3a8cc61d9d1a4ef767d8b32772396cc8f7cdeac58001bdc3686b5773167567c3333b182668e270bb32602d2390ce4cbc1dda370be45a8737ef5de88b44eaedc42b56f045a, 0x810e6d03054897ca40040000dca0003e67d0cc40b8341d7011d7bbe72012c0dc117a29f993dea00c0020d790e4e00c03794f31e5bcb803001e43c97270019c736b40e4c002aee62e4997e13a09e4a002aee62304fa9a0724, 0xa005c9af92f269c11b2d8e3a4d4001963055773162c671c959f72671e61f1cb7b668cc980b48cbf96b32b4068c00f79b0ece9bdf940c3cf5a4750e789c8d8db7ecb2848b44ef2ae5000200729e5400198c0475f019f4017, 0x7161b3969abe5d4cb35acd6e18ab978007a2a113d323bedcb8003e866205e043d1508f150bf2ce5a00388087893cb0006f8e3bcac0033177d011d7ba5036eb4ffbe802f022338a145dca78e8008004d49a8007cccc5df38b, 0xa05842890830fad75a342587bd6b3170c3aa3797e88cfcd6b9872ecd6dd5b86b9c54d64fd6bf914d7453ee73f40021d730e60001ae33acb3cc0003e67d0cc40b834808ebde8a842c214475bbe72012c0dbc58107f20a970, 0x367f20a9610a315c7d8b8b84ad41d2bf8c8432af5392ce928eed850740000a81a3ba774003acabd5780019c8af15c003e6d22fa198817068f45423c58107f2023af4010da1aad96a39c53530e1d6ef9c804b037055c586c, 0x4fcbf98abf074001f3331808ebddf3e872012c0d8170683aee0e1d59aa3715731000f9998c0475eef9f439009606c0b8341d6f4542161add8a8bbf2f000f9b2fbd1508f15f433102f0210339bcb60d075c0475eef9c804b, 0x82a58428e91d29cafd2e9261c9a9a8b07cbf9c4fd006cd6dc01d1562e1cc4ad2bf19d8a946d77a403ec030007cd0759fb3ece3a440366b6e1e934a7a5cb68ddf433102e0d075c0475eef9c804b036f45423c58107f20a83a, 0x4d499fc95f0f268d867000cb4cc5df38b0a0fa00bc087a2a11e2c046a1cb7496774562764383a000f99f43d1508f1598817810819cda370a8e8612c1d67ecfb6b0343f9011d7a0086d0d76bad9cade932d8eb77ce402581b, 0x40ce6ddf38b0d97b796fac0749e991dea074003e2181cb4fa1cdb3177ce2c28017810f45423c58081501d67b19ce874722b13b21c1d000662ef9c586c02ef45420cebdac3985f92be1e4d380ce000cc5df38b0d805de8a84, 0x21061f95e915ca15fd618133a1f8139e535611b13d6d4980e8000463ef1f4230007ccf45423c57d0cc40bc08069011d79610a257dc804b19c024ce9aba8e2e22bc4321a6040067bd24d28670000a8f45423c57d0cc40bc08, 0x78b020fe40475e8021b4357368182a3a184bb5b6bc1d5b2cfc03336d2be95a8c37cbe0e8030007ccd25f43d1508f1598817810819cda370a8e8612c2767e9a9870341d7011d7bbe72012c0dc113f9054b08512bee2f4903a, 0xcc58b19c39be47c979413530230dad054d106749a800801cb4ce80067dc9b1cb7b6684d46180669200c1d6c5d88d0339359d012bd9e6bcdd0d6cc0800f2194362b530740020000600c0032b7a4cb68ddf433102e0d1e8a84, 0x52bc9fc9a364bd8194f0002bca554a800760b3129f27f268d8fd6064ce000af1fa3f400084a9e3f4001e43133ee001e430632c001fabb081eeede83d50641504639b87c6040040b11823000348602cc99a37b32c60aaee39, 0x75b1762340ce4d67404af7e6cf1adee80740020587d0fa0009abb0a84a38cb26762600133b06831e9587166c0a99c003b046c7e92f60660c0009abb0305509473bb7eaf4207bd5690d6b44710360604271963ee99f02966]
private def c_0_3 : List Nat := [0x4b5cb40015e8160a4148002bca8550800776fd5e83b081ef54da92ec59ca00040b7d78b3160007598b31600087f3304a62c0000618630c000f94621fe000e40bdb317ce65dd11fe78bc3c6215f794f506200002ccf9a4803, 0x3a06cd37d608cc1202400006a12024000776fd5e93f17b2ffc36a633af92ad6f310001a05b0b6000eedfabd27e2f65ff86d7a0ec207bd5bde74396c91b917f4ab0e4a35180fd8c5e5e001da3f61c8390000132ac5580001a, 0x8cd9ac5f6185525d1eea85abe7cc19dad090001c0bdd7ba001d82a899f862330002bc9bd54000212aa1378007eaec207bbb7a0f56aee6267d9d41905402c609e93f17b2ffc36e065420a7979d716c90b98dad87f03b3f033, 0xe5e794658c58335c94603a0003060cc19000e060cc19000fd97872f000f217aaf50015773133eceae6dfabb081eeede83d50641500b1827a4fc5ecbff8147f91bc1483106b307a56a259929e0561832f94425dafa458b848, 0xdb7b71ba8480004d5fabb081eeede83d5abb9899f675064150c1016e4d509473d27e2f65ff86d814d214f31387b0f02707d7360e91bc1483106824728f4ad457a90884a59929e918cc2fb35e186eaaa4ba280cd8a16af94d, 0xcc44d5d8182a84a39e833e02d9d79303acbf969a0346007bccb32538cd99c2436fdbc68c2719661d8141d0007eaec207bbb7a0f54e1c677a4fc5ecbff814274899a3000ed08991300068c89913000cfa181130e310089800, 0x2624c4004b68cdcd8003f57a4fc5ecbff814eede83b081ef54e19c7d43cd4003bb8cfccf50f34000ed0a0f3300193805b5ad11cc8006978a3b6c001357600eb92b3833694cb3182a84a38cb30ec0ac4c0034984ea780055d, 0xacb708d39a7000e80d39a7000069d61a734e001bb6936e4d18d3e6faa2968d38007d7ce39c800758eab9c0007ecb6d6d8006ebb31e93f17b23a797a541f1066af9315400ce73d778b5cdc003eb9cf39c003ac9cf39c003b4, 0xfae85d0b000fd5e93f17b2ffe050b95b7ce7031b7483596ffa77e74001d05ffbfe001d654fbfe001d05ffaca0025b66934e96800375d98fd5e93f17b2ffe053b081e71db965d6c7cdd42aaf2fb0645cadbe73818dba41, 0x25d39cd3800c0a32f9b6752ff98f2f6594b466b2c1a734e003028cb7a10f21ee752fefd5e93f17b2ffe05663cbd964cd722debbd35832f6df9bd2d46634fb3326b4de75064bf2a0e735a7031314f778285a5a000f9685d0b, 0x7903cc79800e6bcd2aee62e6db6de804e8790f73a97f304eedfabb081ef57028cb34f04f6fe8f61e2746465ee45ac32ee786c79eb40688d98da876369d8069c000681d83b00006819032000736776fd5e83b081ef54d39b5, 0x35045c3e89d889198001357600e98399b4a6598cb30ec0ac4c003ea6a2968003073019d59f66fce1ac4d380026af41ddbb069060947542075c9392b38336a78b32536261383eedbe65cd39a9a72103ce2209dd43be01d000, 0x74c1c04e7567c4d5d819b4a6599fac0f776f41ea9a822fcd98984e0fb19b9d65e36a23c97443e76001a0b46e65ce8006e0dbfc9799000debbd1b7f250004d5ddbf57a0ec207bd538719a3300026afd5d840f776f41ea83a, 0x67d9d9fabb081eeede83d535045df8b480dd1997def8cd3cf32f0d6e74a25540a2889cf501c94ae88139f0000268110200079064b9e800816288510002bca254480036a23c97443e780021ec3c5f6bec0040b2bc08410800, 0xe880000d2684d0003a1827e86001211708c9d0c0055f35539eb20dae84001fb3b41b43680003a60e66d8713532c0273ab3e76094f7c73acd333f9fe44e8200004bb096d33f9fe44e80001e4328e7e0009a821074c1c04e75, 0x9c659877404039d9be07251d0a3c18217eb03dddbd535045de93f17b2ffc369fed62d05a30d6cdf9777aef45122a3a09c3889d082240e4777065a7434d12b062f44b03d0400381b03604003bb7eaf41d840f7aa6d4974e7, 0x90cbcba00008160ec1d800074c1c04e7567d9d89abb033694ddd9177eaf49f8bd97ff029e840f7abcec10f3e402df02707232cc3ba0741cbdd10e19c75e59a501c4f90c8139d80026aec01d30733694c04e7567cf439df3e, 0xa9e5c8003eb0280500000a77c051d317a308ea0a5baa2fc6160e0140005f4c241b30800004bb096caa267f3fc13d040006e012ec37c669e81111792a899fcff04f400000277c6697eaec207bf17a5cf501a4cb5f825024cf, 0x3f00a95140ec7d828f589548a38a280e20001a0710e2000f98e9a450000d44a89500004cf59eb0000618e184000fd5e93f17b2ffe053d0c818254002ab8a051315532e46a8bd0007405c8b9000034eb0849722e4000b9245, 0x7038418e00064061305249b8d725342e1000f9970ade000f996f17a000ec15b03b888f40bd1841c583944e345585d54e3eea3c254964451c400084a9c538000849752ea0038a9752ea000af2ac55800084aac558000c2320, 0x54e698e05e8218cd6da89476e9ba1baa000305d33a6000e070a3a600067380b1c000ec0cdb51cbead81dc444a6599ddbf57a4fc5ecbff0daf407127b0885e96f40e054b8719d795128ecf3b1cbd8d6871000182c718e000, 0x13cebb1da3cb072228007cd06e0e0003fa79e9b41b00004ced1da0000a815c1b820001fabd27e2f65ffc0a7a19030482a05605142d531d26a87c4e726205000201776fd5e93f17b2ffc36bd076103dea84408b03942c29, 0xf073781de7567c5ff3b2532ccfd607bbb7a0f54d41177a4fc5ecbff0dad203719661c805be072e8070e6bc44f0cd472fab6e83d132f6b16839777aef415038b4e89ed98ea80a05e82183944c454087ae4440e3ba8e256014, 0x5ce0009abf576103dddbd07aa0e8d41170fbcf07100026afd5d840f776f41ea83a35045d83bf17a40273ae7667dcec1d81409cbee3373ce7dbe32f669e74aa051444e7a80e79da24080500000926aec39dd428500e98399b, 0xe06c1c450010c33afaace6ea8001357600e98399b4a6599fac0f776f41ea9a822ef49f8bd97ff029a4014c9d96405b5a36a4bbd667a9b25a5ca97432080f398e209c65987609c675e573a8ea170a108783028001fb2e7, 0x9b320e2d5190001bb2c3f13fc08544c44a9ec8cf5099b0722622a29a9e00009a29452001ddbf57a4fc5ecbff0da315024a9922b56c18007e27fb04a7baf31150820492353c003f13fc64101e33af208544a1088b2450251e, 0xcb1ecf6c6d946e4d5e93f17b2ec1a406e402df048072a32aae8f483b060ec10b13a320022d2d52e54780015e556aac0003a60e66d8713532d93b2eeb1cbcec1299667eb03dddbd07aa6a08bbf169147aa7b13a320ec90583, 0x718500040b0700e000658776fd5e93f17b2ffc36c0a7a0ec207bd55565d1401eaa3d112d002aa9e316071e80894c3080000267a0f40008747a0f400002653aa78000280373983a60f9a8cdbaa67d1472eeb1ce0d4767e5f, 0x69193b3535aa330f61e04e5f6c5c3e88cc21852d045a420b56f047ec6807622c4500057a0581d03a0013de33c680000d015c678cc001d92af4e319800776fd5e93f17b2ffc36bd076103dead4f18a812f248d4c479652d2e, 0x6f81383909032d46641d8307608589814000eedfabd27e2f65ff86d8b4b5673ca91f473af7d19000f207d0fa0000e98399b02803739baa67d1472eeb1ce0d472ffb3db1b651b93576094dfac0f776f41ea9a822efc4ff3d2, 0x321840000c1b9d738002a864782633000074c1ccdb0e3019d59f13576094cb33bbcbd965a0b468cfd07994450000e9839357eaf49f8bd97ff029d840f7a0d200a2377551476ced8f66cfb2c65dd6397a22b76df071e33201, 0x82e812435ce00066d8706e76094cb33f57a4fc5ecbff776d6b3c64e8cfccd45f410916bd794179578f8003bb7eaf49f8bd97fe1b5d867a1bfccdcac663d42d6e761056d6a7221d13214d2e7000026744e88003ca79ee2d36, 0xc2c00322534321cec001357600ec10b13e02000373f57a4fc5ecbff77719f99a8be83b7c245f15e505e4369d0006033a86e4039d9be072336c399f3b04a6599fabd27e2f65ffbbbb9cd6b27467e67d076f848cb0bcb1f4ab, 0x3019d59f25acbe0533b13576094cb33f581eeede83d5350f49f8bd97fe1b6053480dc65987445402df0395ce39c3174ee4ecd4d69285ec1be79e335a93d42d780f3b56c7ae07238c2c5d01546588a00060e16c2c001c0e16, 0x7e2f65ff86dc9b96334b5a8a393ae70e28cea2ce70c5cbdcead10a282e80e32e160000e983980ceacfb3b1357eaf49f8bd97fef41ddc3d8781397d8e2cbd96758b4168dccd45e6fdebbd334de665e9def45ce0000e98399b, 0xdb0c5f4e800074c1ccdeb17c6d440a135691a449d3bbe67939ad6597e2f48cb30eb528410a5ada183eb4e8007cb432860007d7432860007684e89d00026af422284e0fa0e983980ceb9d97d81467cfd5d840f776f54d43d2, 0x26a659023bb7eaf49f8bd97fe1b462bd076103dead4f4a6d22d49e53cf4baf62b63d0c4e0723b6260001d30726a051ddb48d23ccf2735acb2811d819b4a6f432eeb17c6d472f97cceb9db4ec3d8781397d87d11838b0a6d9, 0x62f681082d5bc11facd5be03a3dc56cedc7c0003443a15a2b4003c81ee3dc00014074c1cc067567d9d89abbb7eaf49f8bd97fe1b5a40c5409a7628dce0dc65900b7c0e58fb3d313cbf969f536de66e5589800074c1ccdb0e, 0xf06c4f1f64dcb19a5ad451c9d7387146751673b2f73ab4428a0ba038cb7380003a60e66cc013576150a147836279d59f25acbead9e867688abec2743c87a050bf966776fd5e93f17b2ffc36f33c6b9387135a1191476ced8, 0xfa6033ae765f70f21eb3e2fe66dfabb081ef54d43d27e2f65ff86d69173b1a8e246f1476ced8626c5ed0210969234e88140004d5e844509c1f41d3073019d73b2fb028cf8cdbf576103dddbd5350f49f8bd97fe1b6a1428, 0x7e27f9ddc7f8fd12589c45000ed095313000fd5e93f17b2ffe053b081e71f7c3bbe661f44ec4426a003636c7074388006f4dead4c1d000074c1ccd980ceacf8d3a9e028050001357a11142703a60e051dde16e679384635a, 0xe5116a78c54092b1344840fd29a2f9b0954001ddbf57a4fc5ecbff0db2a9209d716d3ca27021908000c06754039d9be072cc6eedfabd27e2f65ff86d3fcec2441dd4292b0569ce88a1fa425ce9680ee22800185212e7000, 0x36b1bce11aea74708006754039d9be072cc721242000776fd5e83b081ef565345f361738003bb7eaf49f8bd97fe1b6053d076103dea9a822ed19a0ecf60e0507100bde9bd758980ced9d4d3f336ec71fa266326a805be0a8, 0x402df054072385116441b525c56ceea289093aa561d72762b67d9c2000fae754ea000eb2754ea000e8242484000eb2a8c840006033aa01cecdf0393bb7eaf49f8bd97fe1b5e83b081ef5405d4f18a812562684ef7383f484, 0x760eede83d27e2fd6079177b2f54d43ff0db2ab349c20dc1f61ec3c5f6cbe22d5118b7a2f3277384002d1da2451544003f576103dddf3d0c0a2e22445000f2030060000eedfabd27e2f65ff86d7a0ec207bd50166033b675, 0x2b613cb11a09891049d9b9001c54dc962000e802784f000eb2a904f0005782684d00006884bac2f6029dc24b09a588d884f09a0033ee836cad6760dce001aeb6634d954001a3341d9ec1c0a0e2017bd37aeb13019db3a9a7, 0xdead51f7422690cf9d83bb7a0f49f8bf50dc65826c0fe20f6500b7c7aaffc540720da6e6f89d139d6be5620345097644164a9e9a69d04d000304b2164000eedfabd27e2f65ff86d7a0ec207bd582e9dd3a5af95881056c88, 0x70a57d6ac5aa7d16c004004ae974006f96f6cd19190b46d7b859164e2030c074cf372000aa80e01c000088eb2f6ee81b3be74a06dd68178107fc36411400f05e000e80ef856c2364e771c0700033916cb20002ffac8c1341, 0x6f622c3c1b98a235a9f552187c41219642c80037cac799f70ea9000664df5c1b7b70ae199a3897199d4bfeb2304e3580878cb39780165367d2d991e76164974b27102384487296750d16e65cf2dc54f800013664df5c1b7b, 0x664cd1beb7b713be4459640f0e3787383718e15fcc4d70dc4061912a0133c074511ac470729679973422d6e23186e4268002ee56cca57c3720038a8183286500067567d94d28659cbd936110022ffac8c165896cc8d80b34, 0x7f26229f3f0b9c8e29d6160001a059dce0013c626823a7c0019a3896f6e31c7e1f50c60b1c987b86590006752ffac8c133e96cc8f3b003ca594f3ee83004db5ad4226cad66e7684789b99aa65d69d97b2cb416edbd426b01, 0xcec4499937d706e15c3389718609c6b010f1be61404df06d2191e5ecb2dd358b416ed9bf2eef5de803a804511ac394b396450d340fc24c35d072b3e16aa42c92ed3e8b6472a5ccbdc403800334712dedc62866fae0dc2967, 0x18733ddb00e9c99632eb76d6393805e7010fc3bc6164a9785b53bfe6d629518c9c01c001f2c9c938001ebc9c938003c3f88c2c002a5e16a960021d78ac2c0021d789a960021d78b2c80033ab3e96ccd1bd8c399e5ff592c7, 0x2878d407000e3ecc980e752ffac9a4182f1fe3bc6964a9785b53bfe14a8c4a1e35c7c00009b3260290d058788a18d40006828650c003eedc6d95bc3f3c3e0033ab3e96dbe78fb7b668cc980c2809be0e6f17fd64d20c1323, 0x86c30e50a43e108c5cf1671ca394006696fae0dbd8ede110d61b2ed943507869be4620033a97fd646099938d6021e38fc2809be0e6f34867d2db3b00e487c4727376cb13932f6b16839bf0fe3ef18592a5e16d4eff852a31, 0x7d005e043761428ba4ce3e00004d9937d706dedc295f9978d5b20ac996001c44cac6a001beb836f6e159a389718cc9c6b010f0e3da3341d9ec1c0a0e201797f7a6f5d63974c01a7c9b9a73c725955be407323c7261ea9435, 0x384001251778d5a74001c2664df5c1b7b70ae1983980199c7d9a30168cd07678141c402f7a6f5d639db3a9a76edbe050a2e7df884895008b4842684cbd086b88e08798d31800400c7da100033177d011d7ba53fe1400dbad, 0x7fcce9b06eb6740021d33a674001ae33acbcce8003073019db3a9a7029ac5a0b46debbd3678e201670980b32668df5bdf1f712331c1b8c70a395bb6f81428ba633efc4259c895008b48416ade0a2fa11251770fd4e74e84a, 0x776fd5e93f17b2ffc369ead3a80cdf4ea17a4e24250b3afa740006817a2f4003bb7eaf49f8bd97fe1b66c93816b3aaff95b3af4334e8009c8fd5e93f17b2ffe053b081eeee28b76e6671fa24c6000ed099132001979b2451, 0xcbc6033a97f34e051a4451675391d83bb7a0fd607917264f54d41b598d93b3500b69db1b63e806c1a75b6ea7dcad4f73b696bfb319d0006bcda347ea700005363ec68a238b4ebbf6cad4f686a76bda74006e6dcad1b53800, 0xc721e1c6b2330f54861a43e23c040037660e02f273b07a0aa173a8ea85a742719664781f53800776fd5e83b081ef54d871010fa774e8007caeedf93d076103dea9a8d3a45e2169d000d203c697d3a0035d6cc696d7c00307, 0x9bd858528006f0c059908714bc3b9f49c14a00009a2fe7c0036ced8697cec00348384ceb2eb70826d53403073019d4bfe8f6f3074d38147fdb9db4b5f96cdd9b9e4eda4d2f6380bf18592a5e169bd0a353b01664cd1c7b7b, 0x3019db3ab486edccc9a9c7402df0277440e465b6ced812146641a04b5a6307d4d9a32000e133acbb07583e5e3019d4bfe7634e051a4370827a3daa680e02de1b53eec9d9a9ae73bd8fb07c63c46d2591afd4b14ba9e146a6, 0x6be514003f57a4fc5ecbff814ec207bbb28a7266a945000ed0a29450012d9d8f01e80001f2bf27a4fb1ecbfc814ec207bbb38fcce71701000fae714e2000eb2714e2000fd5e93f17b2ffe053bb7a0ec207bd535045e0eb07, 0xe82fbb75b2de84514003bb7eaf41d840f7ab9db3a945393d05f76eb65bd08a2800761859562e99bd0a147542c11d08003c865acb400143391357a08007fdb95e26e7d82dc5b2eba392000a2bfedcaf11b46e7d8304db8b65, 0x4d0e21c000f9686d0d000fae86d0d000ed09b136000de3983eee84001ddbf57a0ec207bd535045c529c26759760eb07cbc6033a97fcec69c0a348695c40d86d8d3be302716432d52fa0145e7704f3fbc46d1a01aaee7, 0x7a0fd6079177aa6a28ce4ecd4517633d6d8fa039d92e36bd09ff6e5788da373b71379a3daf945000eedfabd27e2f65ff86d814dcdb2eb07ddd166c9c13793a85ec8409e9b8de0000349b93700026c4ea7515ba194350e745, 0x6f6e3d9a307cbc6033a97fcec051a408fe417af3500bd8cf5b40742dcaf11b46e7d1edc5afb2337830d63ccf8466f00040084708c00332e40c0447a4325d138de00014a7099d65d83ac1f2f180cea5ff3b1a7028d21d83bb, 0xcd1c4e17812e3d93f4299f70fa28008009fba1000668dec61ac7782f0097b073019d73b1126fae0dc2b48a33b8b6d63533d4640033e690cd1c4b7b7183b563bc178044b7492f50d08e8c80071145211800664e3580878, 0xc9d9a8593f9e8bd1b4008b435273729c9788d5773c9c000cc980c9c5d7d1c47281b89270000a3e7d233a3800672bad75800664c05f70a3e7d2724e00006a28c51800cea5ffa3413cfeda3a3000db1cedaf9c96d2de360f46, 0x83b97452945602ccb8f87871a6f24e243a33c47276f81428b9f78a5001b1b63f3ba320019d41dcba6f36c6d9602c1f2f519bc1b524e49c000cd1bd8c358ef076ced87804bd9938d6021e38fb8f60e6033b675028d22f5c4e, 0x3a31fcf29e78c66f0003d68a310c3f180cea8073b37c0e4f40273bb7eaf49f8bd97fe1b7271bc82e80e6ca8bbe273a531e7b9d134de0007e2f4b3c5af928c8c4f4aa378001ddbf57a0ec207bd50fbcf0a2800384c1c0a33a, 0x776fd5e93f17b2ffc36bd0cf0b281e53381c75d2144a6742b65509e95721a0bc630005799d33a000cc5d117b7ce6641826f5c78719d0007ecb29650003019d500e766f81c9ddbf57a4fc5ecbff0da7fa28bd68861f8de204, 0x81eeef9ea8b9b3710003f17a4eee0ba80b5f3cd45c7f0006033aa01cecdf0393bb7eaf49f8bd97fe1b4ff6588a39373c3d6cd2810e8e4b8ff18e5323e4c7cd8b94aac302793dc868c6002995c11972980064d7ad9622887e, 0x7aa6c03e8878846f0003073019db3a81469070b2f0a5c9b96334a50cf11467264e760eede83d27e2fd607917264f65ea9a836affc36945402df02707232c6f01d8218c71fee25f1b5e7393dcabc0e279544aa14a001fabb0, 0x8fe0021d79cb880021d79b8fe001bb7018c6001e830730029729e52844eed899177eaec207bd53506f0275f302996128678cbd965a0b46e4b2a9544cf09aa3aa11c2650001e41c2384000c3b28c0e708003bb7eaf41d840f, 0x7ccbb1760003019d500e766f81c9f89fe88560c41c839131696a95b3bb1aba40007600ec10e08e8a0036c6538446c393df3cea5fdbab70d74d7fa3355d079ffca3c4f2db9fcbf41dd7e6bcce83001075a7425b880023fdc4, 0x7a0ec207bd58446c194463cb2d3b2eeb1017b648b9a8378df100ed8121e763f84e32d712f9e76cea69da4683826d539df46393d05f76eb65aba556745e91ac1762aee93a0c0032965d837a48002bcab957000212ab957000, 0x938dc1aa4136500018398014b94f29422378ccb8730111605228ce401797b420e51ca0018398014b94f29422be6051d83bb7a0fd589c0f22ef54d41b037813994463cb2d3b41ea709a6f00030730029729e52028eed89bf5, 0x5da90e33b28a94b594516748b272a095b5ac001f2c9c9380017d5979380019a38951a7e384b28001a4790b76378003443d61ca0018398014b94b29c22378c059907871a39594243e22294001bc60e60052e52691a472eeb1, 0x5ac0000aa23446001e4189312001a40a5db7c932fb3802839405d5dcc4608661bc9c99783bf22e17a856b64d9559e3929bc0019bf7aef4cd2df5c1b7b70acd1c4b8c71e61f1ce76cead2191e1f2c7549ff43586c30db2ca1, 0xe6bcd33b675e45c2f7a6f5e4b9be552a8c3e58e67bfe384d961ec3c09cbed9787d13a62479e0730965d1420792858c0001540e81c002d6b46816cb800026815028007eaec207c443120cf03c4f3088a111ad6312001f2dbc, 0xfae851630006f1ddbf57a0ec207bd514a60aa128e691b6f9265f6700507280be6bcd2aee62cd258f2f74455133ce104e13a32064000cb19373c0a5abb98b34982378ec2a128e7e2f49e83bb691b6f9265f6700507280b, 0xb78001ddbf57a4fc5ecbff0daf41d840f7ab05d145a3a9e314abc610707640001a02a55cab8002ae76698157000eedfabd076103dead0a23939e85956b2e001ddbf57a0ec207bd59c458cc4d0a00004ca9989000f94b1963, 0x35594f538007eaf49f8bd97feeede83b081ef5741a7b5bd6f2f424a3ba9ded1d4f8c20741c604d06001fabd27e2f65ffbbb7a0ec207bd53b36f2f41dd4ef68ea7c61a600e341800776fd5e93f17b2ffc368ad18b12e7781d, 0xe120cf90ce7bfe2d8ec8002ac5bcc6577e420013bf2da69c240066fe8998de800bced9d61ec3c09cbed9789dd0747b84d0b4f6764ec800e8998dddbf57a4fc5ecbff0da2d88e1729c5a9f848007caeedf93d076103dea9b0, 0x7b2ffc368b62397fe716a7e120000a34814bb6c729bce4997d9c00be69cd464376b2f57731744cbcdcb37f22debbd331bbb7eaf49f8bd97fe1b5e83b081ef54c154251d9db3a9d90dc65900b7c0e42a20ba7b45122062cac, 0x28d2052edbe4997d9c0e501632350ef814a000de3bb7eaf49f8bd97fe1b5a40a5db7c932fb3802839405f35e69577310c86edd1331d973b276b84ce7d4fd02a6dce190001d054da9a001d654da9a003a2663776fd5e93f1, 0x9fe001f5ccc998001d64cc998001ddbf57a4fc5ecbff0daf41d840f7aa2d88e1d93126aa63cfa18b4fc003a09f53e8003aca7f3e8003e598f31c003eb9f531c003eb378764003ac98e6f00067501e03c003073019d464000, 0x70bc27a09532a6001ebc6de82001d646d8da001ebc80e12001f2d96b2c002000f91f2001d83bb7a0f49f8bf581e151ecbd5064ffc36d3f998558d5cff3b2316e753ba7e001d053ba76001d653ba76001f2cff9fe001f5cff, 0xe7d17a3167665c8c3f0231f3d2108f49000f96bf748000beabf57e0011c0a987ee8c001ebc708e0001d64708e0001beb836f6e159a389718cf807b32e46058ab6e21f36583f1672a7d14003e5026cc903301736df5c1b7b, 0xe98294000a502d97d9f01401ec1cc155d68198a0d003a7ec05993346fadedc4873e46e0dc6385e8bd18b3f49e968447cd9604fd3000332602cf80b6750e7c8fa574b000f9784f4a000df5c1b7b70acd1c4b8c02ccf807b01, 0x42279580ceeaee47083c42e9e75ba8000801d3ba78007d0cc40b83406d01ca91e577958fa700075958eb18007cc7f7a6800800e75ce80071e8d885a5ee3dd3000655cdcd4f37000ce59b9a066e000051a40a567c3236d8e5, 0xb8441e8e359430c432af51ea42ad7e7533cd678cf8d9699a4348b266edd0afdf54000c5afddfb000f5dc9753000eb1c9392000c59f2752000f97a8f51000f5dcc751000e228e51c000ce55aab5000beb08e1100079fa6e4a, 0xc23558b3e11000eb2ab55600079fa6b3471385fa7dc120e16a8e74f000cf8640e501ecd1bd8c373a1521b389c2edf5c1b85718ccb91b010e7c7e04d5dcc46080b654c9fd2ca9f4d3ce844b3f5052409f08c4a56a473a7dc1, 0x9da59c3f43686bc7d80e3a56a75a9f1078c86aeab2d107b957a8a5246a3a1f050450e758003e57c0f80002fa7c0f800014b6f70d61b0e81d0001da14b2960019a3896f6e319f0c81ca08dbeb8370a03cc10163cbd37a7ab5, 0x71135934800664df5c1b7b70ae199a389c2ead5e606b66155ba79e6a09d446ca691091aa414c22ba574003e5e9fd3c003d7733d3c003882aa302ab00062d00e8200062d0155a8006fae0dbdb85668e25c602318615199723, 0x2d9522511cc233b4b39d6b84b202c46035657444f514a478c6c4a70b0001beb83668e268e26920e5740011c668e25bdb8c0461fb0bb7d706e159f00f665c8d808738128e12cbf056a161985c129f410aea6b3569a42c000, 0x6477b82c00067c3207280f668dec618546fae0dc2b89718ccb91b010e66080b654ea81f8118588b4846f0748b8459ceb43f23816000334712dedc633e190397aa0230fc03c6185486d0d5beb8370accb91b010e7c7e04982, 0xa8320c1418f4a05b27b8f828c8f7cb7d706e15c4b8c665c8d80873abb98af70b88ae1f813f4b2a7d40b395d001000aa8b81700019f0c8304e3cc3e396f6cd00a016ca957731726cdd93c52b48217d311b0c3486162f9ef9, 0x9649081e40e3ac001c0d932ba0019f3480283207280fabb988c1016c9e29580b32668e3dbeb7b7138e439f2330ee0dc63850b105191d5218690c2a15d1f715c3f027e9654d089679dc160001551f63ec0033e01ecd1bd8c3, 0x1ef4207bd5064152a128eca9c9b376076466419043d8781383eb9be510976be91696c5dbb1d63a1cb6d6a113af7f5aa68091b2bd9e087d80758003bb7eaf49f8bd97fe1b4ff3d0bdfcc5319d7b5a0cd03d34b7505daa15d, 0x7e2f65ff86d3a1cb6610c5aa456d142144053ce63f2c247ae47c140b26001da140280001f2da4aa4001d05e99840000c2fe5fc0019f0c8305063d28587600500b64f82933d5455dcc59820d3bb7eaf49f8bd97fe1b5a40e5, 0x9849a29dde1196514003bb7eaf49f8bd97fe1b6d259b18b4eef08cbb36001d05e1bc200327b767a013a1e36d550eeea94c7e5966d140f6d733cc7c140b36001f2d9bb360011f5ce9e36900064f6ecf402736d550eedfabd2, 0xde029ca39ca8827280006828e51c00058776fd5e93f17b2ffc36b3e690050640e501ef41d840f7aa0c82a182a84a380b55dcc5c9b2a64f8290620d660f4adb4eb1965ea4217f04e28ae6e12ed7d22d2ec9e4bb3681ea90c5, 0xb27cb6610c5aa456d0a20298e48aa90000d04889100021193dd854251cceaf9bbb7eaf49f8bd97fe1b5e840f7ab2d2c9cf216c472999d935764c003bb7eaf49f8bd97fe1b5a02fe40f54862cc24949a2be5e133564c006f3, 0xed2184300010c33a87172b99ce39410911004ec30000160529453f40500b64f67c320c13b0a84a392f33aabb98b33848be6eedfabd27e2f65ff86d69039407bd081ef5419054e4c6597a84e73668f6f36f394d017f725, 0x9c630cd07d7370c0d1e7adbd64db79ca681c96cd91c1a648a1fe05c893243f16c08e6fc8647328a0020584708e001da3f61a634c003bb7eaf49f8bd97fe1b5e83b081ef54ec98935d31d010c517aac6cd800dbbb7992593, 0x60ec8cbf0f014ee475bc2794f5019054018429eca4f71c4a9ad1b13780c0000587eaf49f8bd97ff0299f3480283207280f776f41d840f7aa0c82a182a84a380b55dcc5c9b278a528a7e92f33abe799c2455260d81a1ec3c, 0x51d03ea10547b2f54193ff814514799d660c7e92f43d8781399d6060fae6e185f3cce630cd67ad420c1ac9a3d7364db79ca681c96cd91c1a648a1fe05c893243f16c08e6fc864730b0000af03006000198ba22f6f9c28199, 0xe206f37a83ae4b9e75cb426eda5b3d34c3ac001ddbf57a4fc5ecbff0db739e83b081ef54912022b86bcfdd3b18a6f0000132b8570003f65b85140033e1906080b55dcc5c99a40141ca03f2a64f14a161d83bb7a0f49f8bf5, 0x34672b6f36f28a0005299660c7ec0033e1915773105846e294fd01402d93cc13b0a84a39a469728aceb33df31ca03dddbf57a103dea8320a9c9b2a3403ac766cd9b0dea0eb92e79d72d09bb696cf4d30eb000777a5c72e4f, 0x7cacc903301737bd779a3214eec9e50007af229d9000668c044e9428b0b700038fdf2c8ef71d6000cf864058d1cd234ba3730405aaee62e4c0507280fc9e295d83bb7a0fd5471fa28b03ea1054674f54196673ac7ec2739b, 0xc721cc85f4ce4661d1b383718e14618543ad99d6e6de6def29a07259151604c82a76456d14c729de59c078007af1ca390007591ca390007caec9d900071f3485e5ee914000a2b3e690050640e501e059e56f368cf2800013, 0x3a6001c7a3621697a679803ac0019a389c2f025c7b27e8571cc000071f8e4c39d628a0025b32bb0ce55b26580e60033155d60e6002c00014a051a433e02c32327982aba3973100fe4c1611be8e28ac059933471edf5bdb89, 0xce7a01f433102e0d075bd1508f16041fc808ebddf3a5037054b08512cea18e99f9001afb63ec66b3b0d68b31808ebdd2bab400fa00b8341d6f45423c58107f1df01b82b01cb0e75942cfaaa96c3cb83d45626b0e7e4e9bf3, 0x240531e51f20851388d8007d0cc40b8341d6f45423c58107f2023af77ce940dc152c2f2a6d16fc27481433ca000fa1988170683ade8a8478b020fe40475eef9d281b82a5842899e2d556a9016f79400363ec66b3a23d6169, 0x3a08eac4bcf0004240d23a474001110938947e4006b2d66b0ca6000d8fb19ace80cf4daf41376d11eb0b4e73d86b4598c0475ee95d5be802e0d1e8a8478b020fe40777c06c7596160e46c3c64eceb2872cb3e3f383cb64d6, 0x3a08eab1d892d831c00331808ebd0012b7d005c1a0d4e2108b61f4e810ef9d29ff036eb4900543f31284108f79e8dde78000a8cc6023af18e585f40170680d9003cf77ce94ff8501d606e0ac8067f328b3cee482a4a99bbc, 0x508f16041fc80e3acb0eb2299a48bfd62cea794d505440ce6e248c72407e4638003e410a251f900048388422d86fa198817068352023af25631cb0a0077ce940dbad06d01cff8eb80d0202a1f9acce93a73cf43e8ddbfbbc]
private def c_0_4 : List Nat := [0x2c2146a919eabae90a6566aba001f433102e0d075c0475ef45421610a2ef0e823ad05625ad96cdd9bb5f9eeb5d4682b5d5d00060b44bbcaa400251b62d7d358000d407d125e7800efd0a3c1b31808ebdd2bab7d005c1a3d1, 0x662ef9c586c7d005e043d1508f14afc0475e584c832388d9772c0282fed1da1ea5cb8c99aec0574e9f6d65498b467a65028000cc5df38b0d8f4542432320612fa2744935265a90786400361be866205c1a0eb808ebde8a84, 0x864fcf406c3f585a739c2d1d67f1df3a503705608c07d249c11b1330500ccad5c26fe10a25028000f454233177ce2c365f0cf6d41b23ad7d005e043c52bf012196ecddafcf5d828bdca020ba7a85f6462328652545014000, 0x37055c58502c2144cf028184e576e6dddbd2d40f2e4b135b549173c4e0a000395db9b776f3375c92004144a8b55b61f9582e659ebee275252d400658d22cdd9b800cf6fa3964227a2a11e2b3102f0201a40475e5842895f, 0x2e60a9400828d358c00331808ebe033e802f021030341d60d9df3a5037056beaff055588003e866205c1a3d1508f16041fc80f011d7a0086b0db493a146e8d8999f94e1708a615a8b50ff3da13e5908b61b646a03addf3a5, 0x46f16a1f967cf6d4109f2c9ad08b61bcf80e7e51b2706c88021b4352bee2c285c22980a344e7ecef2d4d0432dd9bb5f9aeaad65b2b19f5c660a000331808ebe033e802f021030341d60d9df3a5037055e8a842c2146bed62, 0x37045c5c3faba0a25a987211a086135b0aefcf40028000fa198817068f45423c58107f21b4351d7011d79610a2609d214c33d59a5a8007d0cc40b834808ebde8a842c214475bc58107f1df3a5037057491330a8e6d033a1, 0x808ebdd29ff7d005e0440640ce6c45c22228498000682284500011424d1248a000c9f969a4d66001a4b3db507d0e6de8a8478acc40bc0840c15109f2c9ad0881a3cf7428de2d1fc80f011d79333f2d910043686a3addf3a5, 0x4d4c3b49d7a4a264d7b5ed77aef130982d65accb52c3ad09440040466358d9ea1b53964ac30009472bf75d63000cc6023af80cfa00bc0840c0d01b40774aaf86185424d3b72692b3d59f38eb95b5758cfae3325600198bbe, 0xcf9a0928b6b0afa01350007591d1288007d0cc40b83406d01cf92924825beb312b4a2ce33e6936924ac003e866205c1a036accafa1b435524efa023af74a7fc360eb037055e8a842c214603408d032beb1ab9b0c86d4e349, 0x1b9cd0043686a3addf3a5037056089610a257dc58508b484de7f2c845b0e6b0281052019fe58e2cec665167abb2d68a12b524edd93a7e2109aae3d491967d5265790500008426a4d4000ccbe72f605d99b8a037044ff987, 0xd87a23d6169ce70a3c1e7a6ecb4598c0475ee95d5be802f021e8a8478a46f59692cf65fc63e751041510339b743cec9982873831c006927d0e6d98817068f45423c5810818fe4070a8e851bc0475e4ccfca364e0d933db50, 0x236678b51d318e00363ec66b39e9bb6806d7a23d6169ce7b0d68b31808ebdd2bab7d005c1a0eb7a2a11e2c083f8ef80dc1580e58428c28f0631ccf16a3a61510339b60e5334961a742a4b9db64267874fc8c7001b1f63359, 0x14a03c39b7b66909c0a348cb3939281d618631d21f1118e001bdc3586c31c6380080031c63800d8fb19ace80cf4daf41688f585a739ec37d0cc40b8341d6f45423c58107f2023af77ce940dc152c21446398785aef1dbb07, 0xc40036137b71ecd19930196cdd991ef9c9b9e1b7eb645a275f78c399eed86380014a03e13b8f46c42c399453040398380e00029407c27216e3d1b07328a6082c34801c31c8db7601c00348e7a69ef588d800664e3580878, 0x800fe8e00007cb99095800d8fb18938c70003333ab3e2ffac8c165d9c9979a0b461c48277a6f5cb2cc9c6b010f1c7dbdb8f668d233b03ad84c3863d0145a275f7e2118644a8045a420b1e45c7589e7010eb2c0c5a9b753c4, 0x3a7c5cfa6d489c874003393e87d00015526674c0000f0b0051eb65201dae052b48236cc9c6e4f6719db3ac2771e8d885f1f6f6cd1808a145cfbde0bc018644863ac74bd8bba692be24700e98b27f3708e0000708ea4e9800, 0x1d93d9c38f6681605280f84ed23633d6d8e18b296b1cbcd90e064e43a3b563a5e782f03170c7e282c9fcab90c40005280f84ee3d1b10b58e97ae12b9000295b233271ac043c01401d93d9c37b66816007c3586c30d68a43, 0x662efa023af74a7fc283e802f021a82131052659600044487f4ba22000038c11c00c4cc9c6b010f005327b3848687788e4e5a20019930113a8b5f7a1d00005327b3801e294f573acb1979b21c0000cc8c138d6021e0d3814, 0x3ca86b293ef001001e53ca000beac8ba9000cd1c4b7b718df5c1b852d4e3e0bd787f262279bf016ae84000133d58d18087866482f2737d706dedc295f668e270b9900bf4e19671b8c913ccf10d22f33996000800cb196000, 0x7ca5f19c66a87309c85de08b58d180b32b56d22c72220f082f272136a0d91c7a364a19db3a9ea65971d403a175382c613ef044088003e5026cfa0eb010f0cc905b486fae0ec737b669b6963c3586c30d5e2437944822144d, 0xc68c05995ab69163911078416e3d1b64e4a19db3ab3471385dbd9803d40885932c32017e9c44fe36088000137ca94213b8f46c42ef01803d516b1a3326916391120b426d41b2301b8ea01d0ba9c16fbd4908bca4cb000013, 0xbe0aad55788b45a9f78220000500764f668ded688c35729745280f84e9799918271a69d9c37d706e15c3389718e3d1b10b82e9ed01a28c6971c11540dc4c82a7d77b3a8ecc1bf0044001f28132f8ce33543984e42ef045a, 0x6f6e159a389718e3d1b10b8b486e2802e9e85a91deda7e0d922da0b306cb000316bca82c000a501f09d9a37b5a230d2f00e3047003133271a1600a64f6719db3ab89c2edf5c1b85718e3d1b301cb3939b225010fc381112b, 0xb90c0000400504ae4000a501f09d9a37b5a230d2f2c701c608e033271ac043c05802993d9c676ceae25c638f46c42da42b9164974114d713a8b5adc4f7dc4d1965aa3206107ef1b7e08ef036e25394e30417a044001beb83, 0x7df5f37132c000df5c1b7b70a82db26da33c621f80b5bc54f0c83ef0000500764f71e0897b0a501f09d9a37b5a230d2f2c73047019938d34e8d885dc8bc6b792edd3501c6d26ba1dc54cdd08007cc9352680071ebb1802b9, 0x690fbd2ed33310fc05a8c547174ece5735bc5e99018453972306a4a7f4000c11a7664e35c78227f2038e022d6021e04ec4f7427752505802993d9c675cec29407c279aed6df71345eccd1bdad118697963a36216d212eb2c, 0xc9ece26bb5b2168d8d3b346f6b4461a5e600b1dd0a4a3ba9dd965d35bd8337129c7f52710db2c000cc8c138d71e089fc80e3808b58087813b13c0a64f67135d7b0a501f09d9a37b5a230d2f2c734edf5c1b85712e311b10b, 0x7f2038e022d6021e04ec4f0b005327b38ceb9d85280f84f35dadbee268bd99a37b5a230d2f2c76fae0dc2b897188d885b487defe92ecb44365aa284f405c0b800332304e35c78227f2038e022d6021e04ec4f14a03e13814, 0xced9d5beb8370ae25c6236216d226b89d45ad6e27bee658c80176e28b4e86bd96a2e6a0232de24ba0b800134668e25bdb8c6fb62b74aa36c93d105ba140a8e2ce3f01fae8400316742e8400381c62e8400332304e35c7822, 0xf069dbeb8370ae19c4b8c71e8d885b48044fe57b30005d9672736410fc3b2ec4dd63ac0916d3db5b8a2d1b9dd33454354fae60880001401d93dc78225ecfe45280f84ecd1bdad118697963982380cc9c6b010f069c2c338, 0x5c0002c01401d93d9c676ceacc9808a501f09cc142834e1e1c686238008af9bb1009379ade167dd52cb278cf1be3bc7b41cbdc80479a60440005280f84ecd1bdad11869796385802803b27b38ceb9d889062664609c6b01, 0x2aa2b90e800e3ecc980b643a7a474bef81428b847c678a6698003346f629407c27045d306180e38087431000668dec5280f84e08ba60c302803b27b3871e8d885f1f664c042c3b1cd3be050a2e43b19cf70773e9b538c453, 0xe9830d2185886a0500764f6710da50b7d706e15c4b8c71e8d885b01691c90d365e0ee82f9170bd43bd37ae6f13b19d76b28a9459c0e4405a26f8d3000760df5c1d41abc059688006fae3d0eac741682c001551e0b1c00400, 0x1dce9b326021e1c686289db5031000e3ecc9059f40c41dc004276c874de50620000b81101401d93d9c0a501f09dc7a36217c7d99301690188d345a4177831a077d42274f702e00004d1120b0000b99a37b14a03e13822, 0x91b10c170fa0dd7917d862000805be08805c000078587622961380e760978fd01469060872a8ea84ceb27b38b5602db26970440002c0a501f09c0a348668dec0764f67008ba643586c30e50a4305d965b20621cba5c0580e, 0x4087463f64b34c00007858028f5b296c7d8c29411307cb2d933b00e7eaec207bbb7a0f54d4117190f49f8bd97fe1b613b488b4b565a2103a27383107709c0b8fdc8d0422500040b1281dc003f57a4fc5ecbff7a0eee5486f, 0x190f49f8bd97fe1b5a409434c1b83e87787b0f17dc9161e7b84a000408746cd64b3dc0004a00f0b0051eb652d8fb185282260f965b267601cfd5d840f776f41ea9a8190f49f8bd97fe1b613b48402df02702e0e46591b5ad, 0xdb09da41a60ee805be04e05c1c8cb236b5a810e8c7e96479cd3000776fd5e93f17b2ffc36bd0922810e8cb74c52c81706e5f7680c60fa8866980000f0b0051eb652d8fb185282260f965b267601cfd5d840f776f41ea9a8, 0x7b2ffc3680f84e051a46c67adb1f2909407669a2d2d54208883b8c23a273831062000fc500b7c05c1ca46c7e4088880000e7602501d80f0b0051eb652d8fb185282260f965b26767eb03dddbd07aa6a08b8c87a4fc5ecbff, 0x46c253580c234d2b4e70c5bdf2256aa08b5a02c00013410820001fe3ba96e44def408b56d69a600020c3a442184001d82ae128cbb06094000fd97709400029411307cb2d902c67601cfd5d840f776f41ea9a822e321e93f1, 0x26b0f61e2fb88b96334b64cbdac5a0b46de9bd597d5118b79af4277044000073bb7eaf49f8bd97fe1b5e83b081ef54ff0a501f09d2f1fa0b0d201130734e3208b9a8ced96727364cbbac43100b361c434ea016f813839196, 0x3fcec12f1facbdac5a0b46de9bd4544882b67768d0c2b028e144c0e3f75dcf5a430011696ad39184002139fa7601ce67aa8646934310000b0c1f3b00e7eaec207bbb7a0f54d411719069c05bd27e2f65ff86d01e2943707d, 0x60f9d9be07276103dea9a822e69c059fe4bc7e80a348c9e702339c3486d932edef128b57585ad41026748b7291290c000741331104c80001ceedfabd27e2f65ff86d18a29407c277a01391b1961908042c307cecdf0391a7, 0xf19e37c778f6822672f4ad6c8698cb00085135e6f616600001fabd27e2f65ffc0a76103ddde52ca6c4cd8ce25dc000073b014a03e13a8ea847ed6880001ceedfabd27e2f65ff86d18a7385280f84ef402723632c32100858, 0x402df0271960e418b633d6d8e90f2902e94a79d1103b0427ec110000b0c1f3b00e7eaec207bbb7a0f54d411719069c05bd27e2f65ff86d14a03e13814690805be04e0e46591b06238090e339c35a335dadbee5dcc02a5964, 0x47c988a7da918c4d4003e668a318003bb2103cc9a873001cd79a3bb7eaf41d840f7aad903be91d2e1cb7c09d0e4000340c60e400213bb04bc7e839b3a0c4000073f57a4fc5ecbff7a0ec02c0a501f09c0a34860e3233b022, 0xb19db3aafb09d0f21eb48017cd79a00fe48fd5e93f17b2ffc52e58cd3a85b209dcbd2af9170b501bd37ae6f65fa0ccb00001cf40111825a2139d854251c02dfabd27e2f65ff8a501f09d2f1fa6919e839e0631866aef9e7, 0x34f22c11c0e3d03262596e0001a21d0c919200060dca34e000073d00446096884e51cd2005f35e6805072bbb7eaf49f8bd97fe1b45280f84eec12f05847d7393150a9c46a865e3429f9a463073aec6980000e7a0088c12d1, 0x89f62857a8048d162070c915e0000d0af15e0000a00f0b0039a400b045cd79a2ee14b09cfd3b04bc609475427a0b442764f32c1cf0319adf02773b6755f64d43e8e5776fd5e93f17b2ffc36c0a34d5d8b77011d9534699da, 0xdf01cc4ee063182bc199d018d195311dac954286987d0000500785801cd2005822e6bcd1770a584e7e9d825e304a3aa13d05a213b279960e7818cd6f813a1f472bbb7eaf49f8bd97fe1b4b71e5e9a79d080eca9b704d39da, 0x1961cebb00b000d205280e016089e81825a21383900f84eec12f1fa02993c3e81d070e983e80001cf40111825a21633b6755f605007b48017cd79a2ee26b93c2707d761509470e5776fd5e93f17b2ffc368a584e978fd196, 0x1e0381118251cec2a1062c9ed2005bd05a21383943c87bcd79a724776fd5e93f17b2ffc369fe84e978fd058ceb9d97de5ee45ac37a6f5cdecbd777320fa274568c5b4656ceed1a42881c611a6b02076259da4515373496c, 0x5e205ddc12a496445d1402729c3ccc1b03450f8310007eaf49f8bd97ff029ddbd076103dea9c7e663444e822000ec2a118760c050000c101e03c00381c3c03c0001414a03c073b0044609475420c593c05b3801c0000a0a5, 0xb1592ce807d000f402739bcb07a9fabb081eeedea8320a8f49f8bd97fe1b641c5a5ab8d21f920421124b18711be2d4395383201cc003e5b661c8003c80b61c400381034424343ac8750898e01010e1c4758118240d005380, 0x89038cb0007a4fc5ec9fe7a162888aa45456d3766ed26a5b80043d878ca89a80070363c888003cbd36a68af501628648007cd8ec57800776fd5e93f17b2ffc368c57a07693dc612af870151e881c294001904069303940c, 0x64f49f8bd97fe1b4074273f497807b64cb07a80a43d878139cd8770459edd8862ca41cc62ca95aa98a528870e33583e8a51928175f3f46b61c40007d3d403de83bb1925b8199d032d8706f9639ec480648005011869a02a, 0x44001cde7bd241f452d1911e3243e8007eaec207bbb7a0f541905425c6d61f8c9000fd5d840f776f41ea8320a86c38843e14a001cdbf576103dddbd07aa0c82a087105464971b587e1f40064f2f8ec2a13f581eeede83d5, 0x667ec00381b16700003f13fc69922ac022203c199d02de906999a7000304d31a6000e07111a6001bb376b673440019eca32dc6600064f7a10f61e04e0fa08b26e58cf018a5568167b28cb7196001bbb77b672dc000f5022, 0xed08c919000306ea243000fc4ff3f534ea712480fbc0b00e02223a069c000c1bac888003b42544a8001b125531095000c9efd5e93f17b2ffe051fe76103f26e7895466340a50363710d11a75385d407de0594b00e0560, 0x64151baecc23203c6d2c85b692e0c98c354e6b9ba85232001f2bf27a4fb1ecbfc814ec207bbb38fcce6424b000dd766363d33094f53bb7eaf49f8bd97fe1b4b7a4154139effc19262368ed72f1f090d429193a0aa679919, 0x4863e20c9d0552aaa79919000ed08d2a9000ed098130001095fabb081eeede83d5064151f89fe01e36af02a059092ce010650b928d5240e038147ba40000fd96d2a000131a12bbbe66fd5d840f7a4fc5ecbff81471de83d5, 0x947afacb9da48003c6d24b357c06a6dce232000b7a41bfe900001fb98d095ddf337eaec207bd27e2f65ffc0a38e7a8cb06e7a0f54190540dba049565234efcf40119827b29b1b5fd36900b7a4153f39effa851b44c0ed72f, 0xf20c598b00030568ad1000e070dad1000e06caa9f000fd5d840f776f41ea8320a8f49f8bd97ff02b2912ad02f899eca3f66fb8fd800c9efd5d840f776f41ea8320a8f49f8bd97fe1b6054513f67a8e3f3398d0948cb3d, 0x7c6fd5d840f7a4fc5ecbff81471cf53bb0dab694916f4829013c48435c43380adb5c4bb9646055a23dd6d000183771770007ecb8971000abf591642db000fc4ff3f576103ddd80fbc070103a9f590a5b02ad13163df80ada, 0x7036357e800790bf56d00001c1c4cb187c9e5f1d85427eaf49f8bd97ff02a07bbb2330772c65d38fccdb93e36807ed6d744a32bc740b3d947bbf773002320036ced86bac00003bb7eaf41d840f7aa6c3887015e200358372, 0x7fe1b6710df16acb20e24068b5368f1d047d5dabbb0a690001e430a61400060dd568a00060b2c658001c0e206580020ee7bd24941ddbf57a4fc5ecbff0da7f8c820349981e062fd1be7425a50b1f56831b0c548379195000, 0x776f41ea8320a8f49f8bd97fe1b4d871069000da04e21be4e85ab2c480d168f1d0aee6307d50c99256dc00007779ef883f13fcd20c820349981e062fd1be740b1e4b690001dde7be20fd5d840f7a0f54d81ead24f49f8bd9, 0xa9a668b61e5aec72c0000e2339ef492503d593cbe3b10e26596d187761509fac0f776f41ea8320a8f49f8bd97fe1b60541dcbaca9c0519e884b8da93a16b326ffa402f272d6acf77c656cbc8003d403b4967b761509fac0f, 0x16a4e2ffcc93ae56e8603a000eedfabd27e2f65ff86d32080d261bec0f3a86f8bda17210eba40000fc4ff1cb32080d26607818bf46f9d0a172d0e58003d5a49ddbf57a4fc5ecbff0dbd106f8b5658901a2dffa3c74131577, 0xb616c003c80b616c0039b0b70f82d80073623c64919000c38c3e050e2001d85427eb03dddbd07aa0c82a3d27e2f65ff86d81403b2797c0e2658c3919cf7a49d8a503d45e628bda2646e067652d8db1ce5c1a6800e920744, 0x1184651bed9db0c5c2de052105e4e59aa3cb1f862ca54c57fcb91da16b3227a920396001fabb081eeede83d50641521f55f24037d3dcc8a17168e58007ca80cc824c5fb6e0e84b42f2001fabb081eeede83d5064150c58f7, 0x74ec2a13f581eeede83d5064151e93f17b2ffe0500e396024111c7e66138339fb61c61cb3253c0a72c001ea074ec2a13f581eeede83d5064151e93f17b2ffc369fe01d9ef493956b4d432d17cca45992987187b0f02739b, 0x2cca5793f934bc0500784e6a0d908ce7bd9068d6a000761509e800e5a2d69a869239661c2739b3462335b8a55a8001e86054ce16c271cb000ec2a13d27e2f640703a397935ad240536b441d0002bca6d4d8007ecb5120000, 0xcb472d66253e4fe4cfd01401e139a83642339ec111a3d900e80003a02d96b27bb0a84f40072d4654b45a81cbd2461c1104e3960001d016cb593dd85427a0038b3295e4fe4d2f01401e139a8022cf6ca8003b0a84f40072d4, 0x7aa03b491c209de8a108a21ff81c8439bdafb5a1ec3c62edd81905484a8dde93f17b2ffc369fe8c37ea9a0c53ae2d8e81c08940a4c90007903fc7f8003243fc688ff0010afd14213c0a381d1cb000f41d800ea840e80b64f, 0x768524a4800857050e5aa851cec267d42776fd607bd07aa03b491c209de8a108a21ff81c8439bdafb5a1ec3c62edd81942546efc5e919282f6dcab5648dc10cc900081610c21800857050e5aa851cec267d42776fd607bd0, 0x99eaa1fac0f776f41eafa28420c82a6d784bb5a15a377a4fc5ecbff0db0280754251da49bb1c287b0f0273171443ff03afe32480cdf5b7404558ebdfa4ef7f4a48e45307829c97d3e6a14c90007ca780f00007d6eccf0000, 0x324001d84cf776fd5e840f7aac1fd6681361c41c018109ce50001f78cce000068202ccfb38ae5d69ad748b426ed9cb742d4678d6b4032a0003056a2d4000e07122d400158f76eec6ba7cc0042702ccfa0d414396db738bb0, 0x87b0f031062000f49f8bd9760e51cd33a742001fb2c6734000af29172800267a4d646ca8000c139672c00381c5072c003b0f450520c41a84309e15ed684bb5fd2c37396aa267b6d3247cdb2e822cc94d95394947bbb77b5d, 0x7d9e180b36d379b91f7800b366f0de00095f28db6682743aab77eeeac6dd9d84cf550eedfabd081ef55f8bd287b0f0271356042887fe0b335913a6bb84476be432047d8001f2db57700034de8c69aecc00699d14d31d3000, 0xb352350243900100b636c71110480078c5e233a0100076094d206857f8000f2f4daa6fe8006a8ac6fc8004af550ec2679cb6d9a09d0e8001cddb48bd00c4e99d9ca3d7d58c2739b012fd607bbb7aa0c82a00f51d0a3434de, 0xeedfabd27e2f65ff86d7a060983bf27490afbf428e20c4c7bec3cf5379bb786c2d5981154b02c805be04e2c8b6a1cd533cb66862ddf4c49a222c5b0006a8d753d88a00359eb20f30aeb30167499e9f8bd2304ff3a6c12, 0x814eec2a3b081ef40c13077490ae3a35a362188955538c6b6945e9159555f2098c8b60000b3bb7eaf49f8bd97fe1b42a3b081ef40c13077e4e9215f7e851a173d4dee66ddbc34c4044794c584e5b566862ddf4c49a222c74, 0x2d8794c5cc8aaf66a76932bc0b680ec8309d12441489000eec2a3f576103cc13077e4e9215f7e8500c342e7a9bd59bc3376d3edb72fa5e69355cec9ad910000c13077490ae2d830d0b9eab33768b60022dbf57a4fc5ecbff, 0xb4154fc62da7f908b63c3d879b1a45b0f9320000b6c37eaf49f8bd97ff029ddbd076103dea98260ee9215bfce9ab22cd5575b5168dc1b509d465cd87790722c003bb7eaec207bd07aa0c9e93f17b2ffe0505425405a621aa, 0x5b44ba2484ea3223244800304c1df942befd0a361cdef0ce933d3bb0a8fc5e93d076005a45d53354794d75579936692f13a5b597427451233270000167eaf49f8bd97ff029ddbd076103dea98260ee9215c5a3186b4dc1b5, 0x5a4a14beba8ab7266440007684fe4c8007d6ea1d4000758ea1d40007ecb4969000910059fabd27e2f65ffc0a776f41d840f7aa150c13077e50afbf4289bd227c3616a965924cd574bcb22a996c3606c4f298b9db66a4e01d, 0x6dad972fe713f4979b234291355f7467209d1699e39b0ef20e4e00079122644800636c8f05c89000ed0a09410001a0a09410005049eeb7282001fabd27e2f65ffc0a76103cc1307d645ffbf48802c94244e52ca07ecd8d53, 0x1ee4824e6c3d019ea644a99bc5bcc61adf0d54dfe2c891793d55b766d782f4fb2364061111a286dab5a440009913ee2d4a9000fc5e83bb76060983eb22fefc9d26b3857dfa147106263dc906c3283a026f69ff0d272b32a8, 0x4e8f41d86b22fee9359c2befd0a018685d019ea6f566f0cdadb6a77cbf9c5589fa4bcd08ca489dd19ca6149c87abe17c0007418024e0002af4c17ea80916001e93f17b2eec2a3f576103cc13077e4e9215f7e85122388313, 0x7eb16d2f1fe7b3a4b4fbff9101b462d30916a017c60e938a2749af8001a15fd5304efa01403f576103df8bd27a0dae4e5532d862e335a987b0f18149c0010adfe2cd591a0ae628948384a4e0007ccb356680050060983bf2, 0x77d011d7ba5036eb5c58507d005e040a145d2a6558007ce5ec0bb967d10220321710ebfe54800801cae4e0006033936a65d8dd1bc4dc8b0010afbf428d0b378c13077e5e1b404afd03acf591aaaaeb20b667a760eede93f1, 0xcf405b1c286aed22f4949c6edbe050cad45cf05e00c323097a78e9318ebd9cfe749956f66b80080130a650007ccf45423c57d0cc40bc0840ce6c1a0eb808ebddf39009606cfe41515c8e225bf01fb308004009572b400331, 0x2d9dfa144decf5a00c13077e5e19601ae5f0c059a38f712e6f0bcd7accdd993e92d3f90304c8b544be7052f8000be19a3896f6e3180b9be3ee3d99685857dfa144de304c1df978635da0257e81d67ac8d555759032cb63fa, 0x5f76832f8781198517c0007cb422840007d742284000efd9d4bfeb201ccfa15de0304c059a37b7121e1c663850cbe504cd7d27b51bb659a28001f2cd79ae001ebc939ae001f2af95f20017d5895f200215e8535555d640cb, 0xefd9d73b17f67dac80738d664ec1e83d27e297acd6935f72da3351e0010af429aaaaeb22f00cb2d8feb3d680305df97c675cec5fd9f6b201d451d83bb7a0f49f8a5e22ef6749d08556dd9b5cb61b4b532ce828cc3e92d04e, 0x18f9d2af276b8cc74c9e40c1338163a468977649a2760014c2484caabc0019a389c2ec0615ac0591783bf692d3fb5245c6e1f217dada5e693826aeaa2aba0017d626aba00009950a80000c13078b7223494880006090242b, 0x5f00038a9b236400342bfa857dfa144decf5a00c11aa2d832eabac85f08128f30795facb59bf2d03e19601ae910c059933471f025beb7be3ee25cdb83718e170bb86a815764e376df028656a2e782f02b311802d8e14351c, 0x12eeede93f17eb16e443d9d3effc368c5a614c53b8970010ad6418260f2bf40bf2602cd1c4f1273785d7c46cd3e17c4be0b50171d3126e8d025c004005f0be00033177d011d7ba5036eb5c5be802f021e8a8478a285172ff, 0x7cee580897b80ce29f43d150805dc581b06c21cb0c08823039f805142e5a8a819e91f6243e0570de8fddb9ce47e000b6a3f8be8fc0042befd0a0c1307748fcb42e80cf49da6f3fa95f54fc3681590b36abc5a2de630d91b9, 0xd1bb1f276805cbaed1f8eb022789e100a77cee598a6f215c41d13e932e031e2bc7188f65ea1b049e540d438e3525af9c2fd23505d01d0583631000682cf8dd9b5b956cbbae51e596c5cc1d517fd17cef63e4e5ca665ec333, 0xd763ac08bc2014f9ddf3b96629bc85143e20e89f4997019c3decbd43906c127cd58022c08b8cd23454351dd52a43a91f41727f3d405000759514a80000d02c0580007cda0b3e3766d6e55b2eeb947965b17307545ff45f3b, 0x1a3763e82cf8dadbb3956cbaef40199666f9dcb38a0367fc0897b80cfa1e8a844f51e608bad7a605c439613a483907a1764694428ba3d4632cd83046eb526d8a031d40033e376d04dadcab65dd7cc251baa2ff93b402e5, 0x188028751997b0ccdf3b960225ee0338a7d0f453d01771606c1b0a310f02208c0e45e85e4607c0ae0783dea376f624603754c08f9cc4bd13e0280068dd8f9f1bb6826d6e55b2eebe6128dd517fc9c3a87580a8670d1780ea, 0x4b459aa9e93cbe6a865aab6ed2da335b0aae3116a04ea3c4803c08c89a3a8003eb188310003ac9b83100067567d93405682cf8ff9b2cb60f8001f3682cf8daf402e56ece55b2ebbdd7cc251e4ecb2ea9b117fd17cef63e8d, 0x5f5630a90007cac048d67ce24ddb2713f000f5e4791a001df84be752ffac8c10ea664e359f6527f593615d533545b2abd14214003bf097ceacfb293fa2ffac80764d856609d83bb7a0f49f8bf581e45decbd53501f129a09, 0x1d4428003e52343a80067567c825ad693c9cdd84b80085660bbf097cea5fd9f6b2ca5934073fa1d4c05993346f6e243c38d7184296413faae8252d45a2dfa4f2fcd72a4ddad809350c65c4980070984ccb8007ca548a9000, 0x1b4428006752ffa0b3e68b6cad31ff69a6d8d8b2c9e2000eedfabd076103dea8977ad9f1bb64e360c4c8d13f000fac8d11a000eb26c11a001dfb3a97fd640399f09385660980b326fa1e1c6b83e1a25deb67c6ed93b8708b, 0x6b5a19d26917b44fdd83bb7a0fd5fe16655103ea9bd519719b0484e0c03fd178006fbc35c1a0f00060b4f3077484fc0009385660bbf6752fecfb5900e214ec1ddbd07eb03c8bbd53504ff34e583c49010499baa66aaab8c4, 0x1e660b7a9c49e69aacec156e9bc003b05d2ab0d324f001e4361e50d84d651f80012660885307749a473c3da7e50afbf4286b4d3f436819bde19a8e5f02c66107bbb7f88bc2a553dc06aa33d579903691780030442983893, 0x700f052802000f49f8bd950aabe0c8b9e72fd5ffc0a2fb93ddd86d7607a9baaf14ec7199655b5000a81c3458c27395b8007ecb993b0007a4fc5ecad250aabe0cbf57ff028beb5902cec207bbb7a0f54196584a0b2b3c34c, 0x402df03cb4a5e203f2c69e5425bd20e789558d12189e92874537800748ff327816d645fcc177e7eaec207bbb7a0f54193d27e2f65ffc0abe794b4367d47f940013595a5aeb28a8555e5f60c8b9e729bdbaa7638cadeadc0e, 0x7e2f65ff86d3fcf5869f8c19c9bf40b3d947bbf771e18ce70e621aa2d93215092e16c74521a6f000e06c42a1000e91fe3d6305dfa14002f07379f9786c2d52cb278c19cb2327816d67ac9ddbf57a4fc5ecbff0daf403106e, 0x7eab98bd1a6444925730007eb871a2a805cc001ddbf57a4fc5ecbff0daf41d840f7aa6d48ca016f80b83cc8d3a350299cb24c4adc00182efd0a0017839bcfcbc3616a96593a6ac8748ff327bf576103dddbd07aa0c82a3d2, 0x4df937404afd0300b636c75e008900b7c09c0b83cada91a810e8c7eb352c80e8f747d3b401000d8fb1b404af776fd5e93f17b2ffc369fed24e555bd193f4b98e88b05e1871511a6222915780001be9ecbd4f334ca8978000, 0xfd96fadf000fd4d3222492bc0003bb7eaf49f8bd97fe1b5e83b081ef56a01ee3dc001fabb081eeecfb98b1efc05378007e4e9359eb2efd0a0c13bb0a8fd5e93f17b2ffc36bd07f993c0b002f073796474df0d85aa5964, 0x776f41ea8320a8f49f8bd97ff028e3f330ce058fdf8363b2bf4012a5a2e391f31d000306e938e000eec2a3f576103de83d5064f49f8bd97ff028e3f330ce0581104e5b47fb4092ad009bcf72f048ab016f911538a930e31d, 0x3050a1f900263b9eb48e78745e0ddcd6602cee4003f576103dddbd07aa0c82a3d27e2f65ffc0af06e8ccc6e08ce70c952d171c8f9dc800cb593d04ba3000e933d691cf1ac8bff7ed0d9401835a6b26635d3a2000fd5d840f, 0xf07598cc6e08ce70c952d1536a4a5525e6c803d4d800749a473d3f13fda05a76957726994e00f381781dc8007e27f922ac022203d4e3b9000009f93a4efd0a0c13f563b9eb48bb9d02bc1a769558003d21a4163a001d277e]
private def c_0_5 : List Nat := [0x30c696f46b030c001fabb081eeede83d5064151e93f17b2ffe054a395ecf7406efddc4a8522d192c8f8b61dc2b29169bbb9000eedfabd27e2f65ff86d304c74e88027e4e93bf42876103de83d50641520567ad239e1dcba2, 0x7fe1b6051fe63a744e729b04471f99a016f8138338795b4058fdf839bde1b0b54b2c8ee740a6f25577f401e747c9893448db531160925a30c9156f911c30a914d80049efd5e93f17b2ffdddbd076103dea9a64925d6b004f, 0x5cc744e725b92e61922802000eedfabd27e2f65ff86dd019e9dc9d15e0b7d96345500ee4003d27e2f64ff31d548cb17ea7b772001f89fe34c44522b1d000009f93a4d67acbbf428304fd5d840f776f41ea8320a8f49f8bd9, 0xcf6009f96b22fee9359f7e850609ddbf57a4fc5ecbff0db028ff3b081ef4127bb96b5088d8bda06018867694d22058372daf1997500b7c2c8d583cd4b7c785a6f6506b2d535d6c1cb9b95b8b5d148c0366c7a3f497983094, 0x5379ec014a395e61b402377b40c03101667a1b96d65dddfbb900b7c6ac291800797c67e92f236129ac10dc96408746a05a0968008003bb7eaf49f8bd97fe1b50d9dc2b26e65d84f4b686c0067bd24d2a116bd30c0014de9f, 0xeedfabd27e2f65ff86d7a0ec207bd53f5d0d802e6000eedfabd076103dea84e0c59ece189d1a24f40006827ad9868eeeddf9d73b33b1a200215830acda194d8007e4e9359eb2304eedfabd27e2f65ff86d7a0ec207bd5, 0x355682b9cc41b40751c50c958494928007684949280006a0bc17800776fd5e93f17b2ffc36b06772c1800602b7c8e1dc80095f28dfabb081eeede83d5064151e93f17b2ffc36a36318c029798647119ce1d463b491a77b06, 0x76b996d3064bcc00c34673867efa23f2580e93401256a2b05972aed7d83702597628a7d1c1dabc4494003c863ca7c003bb7eaf41d840f7aa70e33de04bc059020320a8f49f8bd97fe1b4ff6e4410db94fa4a2ee0be4218c, 0xda608e8bd081ef56a01eb81d28d9eeefddcb98f0ab602c81257bf2efd0a16d3064bcc00c34673867ee6f125f0c4940000e02c0ebbf4a367bbbf771e17772bdd8182408fd5e93f17b2ffc369d17a103dead400047ae072b6, 0x1c0e9d24afd0128fbf33dddfbb8f093d0dc4950092500128d9eeeeddeeedfabd27e2f65ff86d074608e8caf856ec007002076e90371256f92ec521250000381d3f24929b892925000ec00703a0040edddbf57a4fc5ecbff, 0x34001ea3e97a8000347007d2000346ff7a8001f33d37a600084efe7a60003470278e001f33c278400084efd78400009f0463c0000d015df606800013e0ac180001a02bbe973000e0d039608000267d8fb00033917157000, 0x2524a4003e53ec7d8003eb76a7d8003d0a601120702a9e688f34e674a90a42f1054c54eaef0cb20a0029e5e2318414003bb7eaf41d840f7aa70e33bd27e2f65ff86d89e76911d3055c7d882ac15ccc180d31e784f1de9bd4, 0x34000099d43a8001d010520a001d654e20a00037201ddfbb8f0c2bd645ffbf3bb7eaf49f8bd97fe1b5e83b081ef54ff686cf719ce181a20a76a79a8048d9a733c0e6ea0ae080447ba1791839f3edafb5d50a252068003b4, 0x740081dbf274860bbf3f581eeede83d5064f49f8bd97fe1b6051fe9472bf4029b02ccf55b125ddfbb8f093d0dcb6900b7c149258ee1599767385801a6b5089899b120a7529f44db490381e5f374488d78afd92a93022553, 0xd22f689fc2befceee2d854d0da0492aa8460b206d5533545b065cc8c12a2c9280030442983c5bd0ceec2a09385755cb798c35582ea9a8b1a7311180007619e2b367c67a6600d4aadc0a24fd25e27ab691b60224a001d800e, 0x851acb59cdef0cdb7721bc02cad88561232080c0ea4d87b0f0273021456be43204214000c110a60fac8bf89327e8bdeb125669025beb8941f85c0b153c9f95044ef96b3d4698655aac96435ab521400117982214c1c49ba4, 0xfd95a22f00042409012000d6b626c56b2494004af3247e9543b04bd33ce5b6c654f434100e743a00313efa8442b4310a0012be519fa760979b6349d04e875500ed7d58dbb00999eaa1fac0f776f41ea8320a8fc5e9542, 0x120c9b6563214d250480324b9e99b3a47428c15700f0335911d26e37a4240c80074042484800759530848001820640c8002120640c80045fc66abd5837cab8003a47eaf49f8bd97ff028ff16b0664300781245fc66ac230, 0xd02294462ae000ec0c925e3f4f41544cf396dd99504e7362880c90ad0218b269a3d6e29443819000fd5d840f776f41ea8320a803983ae5e6bcd22010a000648fd2a876133d2f3bb7eb03de83d5654138e58a21ff82cc6376, 0x7a0ad015c1050ac702f72fc92ad00060ba24c808fe30a1ca595a00076847c8f800012eedfabd076103dea82255d58e51b5bdddbbcf09c31a2ab8000d113a3440006e7a0abb40e4f0c405b26aae000e6da4a0924bb0f3d336, 0x2cb69049fbcf9af80d28e72808544982851a03014de2540e15b7861a0ad32e894d6086e4b540408746d04b45680033e28ed6478500bbb7eaf49f8bd97fe1b73c367d74d355a27b08b428832851a77391e38e5680033c201, 0x8ce19c048163f60e807c2856d37a2de0203a3402240e054b07c32c10009ed6f642328c82ac45aaf6b04003d055c1391b37c402025fabb081eeedea8320a8978fd3d27e2f65ff86d81558e51caf6b7bbb779e114870e33867, 0x46c978fd35bd7cb05473945cc609608007a01396d016776fd5d840f7aa0c9e93f17b2ffe056810a84a8ff0215138081c2b61a07b84ac8d92e624f39dc2b2415730003ca62761bd6312001fabb081eeede83d5065a48e1854, 0x6480ce92568f415704e012fd5d840f776f541905438719c338164139f160ea851c05160800324067492ae012fd5d840f776f41ea8323861523386702c8255a6817a4fc5ecbff8144ab26af1d8db1c1704e4df9f0fdada, 0x5aab7977539b90654ca800790654ca800845b0d8e000032b076f9ea325a495a6817a0ab827236012fd5d840f776f54190544bc7e9e93f17b2ffc36c0a02cb6904e4dcf84a9458bbbcc316d127bc8371d5b2d501f5cd44b06, 0x6f92604435063d97dcf8006b0d4736ef36dec78003f576103dddbd07aa0c82a654111b1cd87103b22200040b0c21840043d87964d77000f2198804e73ded9ef4900df7cd292680046cec12f1fa7eb03e0ba775015ed26c5a, 0x7440020595e05a0b40040b1382700035a04c59852ec304c000af40b04c098003f576103dddbd07aa0c82a3f17a47ded939fe7fcf54586773e00349350cb4c8dcfb9f001a49f8bd0be7a7dedb95dbdb75268165dc1b830a01, 0xc0001dd8547e2f49e867a66ce9126b9f09ce6c2d88c04d6c852c98d87adc306925dcd408ce5fcb48ddac09c6a20b5f1ef17443f09c3b504c000ce45976a0000c0fc1f8001fabb081eeede83d50641527a920999168b7cf6, 0x12fd5d840f776f54190547a4fc5ecb06acc0c1d18676399e945ba40c0e500a0fc0019f1e83f576103dddbd5361a4cd2710302138fbb506b4b959b3a402ccf9e93f17b2ffc36832e4e00fc99fa4bc8c0cadf53a873c13203, 0x7aa0c8c925e3f4f49f8bd97fe1b74900955c1391b2b4d02b04f50fc32080d2657b8b4b54300165b4826d162fcf831544d2f01ead8300007a4fc5ecd66060e8d8e67a748181ca0140c00000cac13d464b492b4d02f415704e, 0xcd79e9bae6c32a19c5ac6793237ca69cfd963e062ad51730646ba8c16f3b80c80018376ce7800776fd5e83b081ef55e93f17b27f901a4c3866f8ae9cb8b49516f285ab0abc7e41932a001fb2bd1f80000cbf576103dddbd0, 0xcf8534003b0324978fd0190c0628d26592fe19f3e6826cadb1ff019000ec0076b2a84a38078670019d4c5060000ec0c925e3f4eedfabd27e2f65ff86d7a103dea8540640643000e0b0c1f3e2e5d69a89a4a092fe00c92816, 0xeee33bf57a0ec207bd5387cfde93f17b2ffc36c0a1e234037abd2d64231b2bd0011ce2216c3ca32c585798ca7695e80079102c788f1000cff34f7e2f8f6f3e2ae001b7b6e9a239e003d9b3b32a000306592fecf833b2b, 0x111227833582001ddbf57a4fc5ecbff0da769124ba92c7415e800026891120007600b4788f1000f40d184e6f8805ddc677eaec207bd53879f0190547a4fc5ecbff0dacd972a30d022215e82d8801be220b09791953aa30, 0x60eaf4001923f4ec12f019be6d24a6e826b758f76eec32afd1f9e7c776fd5e93f17b2ffc36bd081ef5404b7665601003edc55c70e339a3ca8805be04e149cfd1b230cf40c1ace81d1a1e478abd583250799d0be32ed3aa30, 0x1a0598b30002cc5a6c6166000073b0a84a3807aee000648fd3b04bc066f9b4929b9f34135bac7bb77619539e025186675dcc1b34230000d6db61a260c0015eeb47b6c1c0b692d33a05bb35d061a6f3d3355dc000c16b2, 0x20ca1415a3ca2490c5b2e6000f40076926ec0882764f5b4059baeba5dce90c13bb8cefd5d840f7aa70c190547a4fc5ecbff0db02b4092a5e3b1b5f47405c9bd7300f56d16f0125403a419428d02fa111d440e1668e2ef8b4, 0xa88c007067d245fc04e6709070e33aee3050a09f80400ae926f376044dd5ade16c9fae90084ea96b691b16416928e5781ad7da0144f8c6b38081c2b61a0b9874f2f1f0ea20c9292faa6a87819000eedfabd27e2f65ff86d, 0x6edbe0e3f3340213b0b64f46d52c0b2da5125932ee02129ac1b803856db986836812c1134021b7ad25bc654036b590028007a0950222858520ac2f62f088001fabd27e2f65ffc0a776f41d840f7aa648fd25e0337cda494d, 0xcf6dd8220002ffdfa14680d0b37ab37866db9c5a1672dd0cf02f000cbae8db8373ce21100000e51dac8bf8607e4d6dfabb081eeede83d50641500cb647a4fc5ecb94d23dfa14182042978fd3ff8157cc02e9f86199da4cde, 0xd23dfa141826ea1100b209cbadc336896d742d3403d66b39426f616a9659201681cf6ad0220006e12bdb46e5dccde85a000032d93489fa7a0ec1543766dacab3dee60c4da340096001ac8bf8607e5a4759f7e0881781829b, 0x7eaffc36bd081ef5727eba3d4ad144b7127b9ecc36cd0dc8d96d2016f8253010a4070ad90d8a592c20c3fd40410810e8c829686180037a6e5bd1a9341cf6534001fa7a0ec1543766559ec31096001ac8bf8607e4d6c0cb64, 0xd82a272b821760978fd1fe7a061b40ee50c4d29ae86e46cb6b66a016f8253010a407086e4b8a541020e51094000039473d27e2f65ca00508904daceb22fe181f935bd8395e51eee6baf580cb64d2260bbf021760978fd3bb, 0xc971f8a680001ca39e93f17b2e5002844827ac8bf8607e4d6c0cb64d23df9ac89653605904ec1d74251b4894000a3bbf00ed645fde93f17b2e5002844826065b2060d222594d816cbad5336b59413ae9b89827ac535f935b, 0x72825342b4930403b5917f0c0fcbbf4289bde1b0b54b2c8065b2691d012bf40c02d8e0142266b51205a09821760978fd06e46cb6817602070ad8a6c8de9a8430a57330c001ddbf57a4fc5ecbff0daf41d840f7ab501021d1, 0x654139cd8773252450248302c17802800776fd5e93f17b2ffc36c5a5ab1825b9ce3240000728ed645fc303d27e2f65ca094d012bf40e8569201422182042ec12f0196c8f433581630c139cd877b061ccc300051cf49f8bd9, 0x67c180193d27e2f65ffc0a032d934885423203739c300dc05b596b37e4251ad85e1280035917f0c0f403129bcf6dd84a0003f40380cb64776fd5e83b081ef55e93f17b2a39ca021305acb5997f0c00c9f935b00a250c32a8, 0x1281380a05ebe7a7eb33760bc0019f0607e4d6f59eb2032d934881608817b358960bc0000cb64d22fd5d840f776f41eab3e0c00c82a0054bc7e8073d27e2f65ffc0a23203739c301295081d33a128001fabb081eeede83d5, 0x40a8c0d715b3294ed6b2624d0c52fe85e000eedfabd27e2f65ff86d404ac45ea30000eed0d920c5912a2d21b000eedfabd076103dea9d998e6250d8007605b9fa2e9558698c300023268f640940000580280e032d91e8691, 0x752d99d186000015d825e3f40380cb64776fd5e93f17b2ffc36c0a7a103deab3e02c1802a0320bce91cd24d074053933a109d7cf33b9b0ef0c1a4894ca99bb3dede66adbce5340e4a6f26b1cf30dab5adb67d56d0d0d8c5, 0x7a103deabd27e2f642a03230ddf8c16b2749acdf92097465fdadcb612cdd955ae76e60059d680cf6cab38caf09cde5cd877dd04450d911000eedfabd27e2f65ff86d3fc315022fd2aeacd11c19222ab48880001cec2a124d, 0x6e3a8f52b68689a016b0000c19d9f717fdd0ab5e2370d57a8db32b3001ba3733c455a001a03ea536001b135b7fc88c0005e00aec12f1fa01c4443018a2fee8f594b6a84ce888800032d902f65dcb0015d825e3f4039ddbf5, 0x40bb9b5d355ca4b58e38d17fda0578ec661f77cf3a627717918a0e50007a83017f7eaf49f8bd97ff029ddbd076103deaab36f2dc7736ba788d57292d638e345ff681d5abc5a26c61cac3cf759a63a624f3a492ea41472800, 0x96caad9d32a076139cd87732560e418e50001788897c412015d825e3f40380cb640c05ff5954202888d4d8e596cce80a0000c19d9f73d05f613a1e43d2ff9772c3bb7eaf49f8bd97fe1b6053b081ef54f52b31cade5b88c5, 0x7fe1b462d83bc81fc52c22d87295312e6000ec12f0196c8f402739b0eeb9839d830e600082e81d78039ade825cc001cdb1c14a21c8280001c7e9d825e00a1780a186748609fac0f776f41ea8322225f00cb64cb0f49f8bd9, 0xd020ed5b044d3f99ce3f331684ab40005001a075917f748609fabb081eeede83d5064978fd0196c8f49f8bd97fe1b422413cae1cc372365b48070101d5cd6816a9927721fe070a53d708b61c8d420110003bb7eaf49f8bd9, 0x86ce81d800790c6c0a000032f41d800546fe8a0a421856466a128e074139544cf30ec8f038050000380cb647eaf49f8bd97ff029ddbd076103dea9fa4bc0142f658cba444be20902815019186d64e91f917f6b63940d002, 0x646ec267aa86f880402e070763242206fd69ad43c83b0010501dc2b210ec267aa8032d93d1418f4b0ddddbf57a103deaa3736a4b802bd27e2f65ff86d8863cd96376d22b97d60b069519340a636d8e3b41253088001d8029, 0x776fd607bd536a0c82a3647a4fc5ecbff0db22723d64a669097f1be3af03901037ab1468725ba06e0021d03706e0001a83706e0002206f0bc001be201d69ad43c844000ec267aa80320a421c890520020a3d00328dc8c84e, 0x9cc8e0d36d028d93d142b831e961bc2702ceedfabb081ef54da92e06415002bd27e2f65ff86d2b6775142b1b6e31525d9c5eac3467689f581cc00237033051e811909c0a464c2b0768e883b23834db5d84cf55005213816, 0x9c051ddbf57a4fc5ecbff0da75e15c1a5fcd92dd379ce5ac064b7c76103dea9b525c0c82a0054048c0a48c51f0782ce8b90a61560c8d78869103f8e4b73ad35ac9141814c003b422c3900006822a1fc004147a00651b919, 0x8570697f037828f400ca372321381483b20edb5d84cf028d93d1418f4b0de138167eb03dddbd506415002bd27e2f65ff86d3ae90a07073b75ac0299be35d57d29ac90abeb029800d126f02a80084e0599f671032f411b919, 0x7a4fc5ecbff0db0ac1da3a828f400c91909c0a483bb081ef54da80519217a321d706f09c0b33e834db738b2399e051b27a2831e961b92e06415029dc382f6dd25873d69ad5a16f50aab314ab0e8cc0dc00307f5833839800, 0x9902ece6e1029e14c003b0cf894cb33f581eeede83d5064150f86094980ec000197a08dc8c84e028eedfabb081ef54dac2b828015e93f17b2ffc36aa899ec8c1d9074740a46485e8c875c1bd7b40705e9a0370008ddddbf5, 0x5c2784f81c306e0021381667d0ae0c7a58340141be7c6a39c5d82532cc065a83d046e4642730ecd6eedfac0f7aa6d49741407614cc823a4ceb44840f360f5902204388610c003b0cf894cb33f581eeede83d50641501d990, 0x76103dddbd07aa0c82a3f17a49ec5f691b6ecd8c867b990a2c218007a00651b91909d09c0b33e857063d2c1a828fd5d840f776f541905400ad901be7ccd6c39a83512cc94f388435bc2fb48b36cf7a05b15639465eb776ef, 0x831e960d005cf8d47388196a19ac1be3a7a08dc8c84e028eedfabb081ef54da92e8280c82a3647a4fc5ecbff0da9ec5f043d2275d9b055cf6335458bbbf4050003e519a334003eba12334003f67683342a80002ccfb38bf5, 0x23213a1381667ceedfabb081ef54da92e8350501905400af49f8bd97fe1b73e66b61cd41a89664a79c40a03b0a66411d4c85162ec39b0dc2010d72d76d223cdbac999e36935c8f8d104a40a0001837602180084e0599f42b, 0x6f8e80a2a899ec8c148c90bc0ef413656c4fcdfa1f30a61c330b365cacd7d60be0280034db62695a045f0007e325a48a1c0e00021d0530a60001a8700a6001d830e2cc94f0483b0010ac1be3a032d93d1418f4b0dde8237, 0xad91f8bd2cb0826418966eda0b2900acf6d95b5e4b0b6fd3766ed40a4d6da037000065e83b00287e95432a09c46402b64d23a5dbb30761a25b416806d60a400005032d91e83b046fe8a0a41884f0ac8cfa567c13a1be60, 0xc96480eccf52d80dc0003702c065e83b00287e95432a09c1ddcdccf7eb03dddbd506415002bf17a4259bb30dcf7a080505b20a86db2b6bc96fd3766ed40a4d6da0530000525a0197a0ec0fd2a86541388c80dce61ddcdccf, 0xdba05a80300b64174121b6ca315f9bf4dd9bb4aba0526b62ada2100a600002ae560e065e83b00287e95432a09c46667a5e7eb03dddbd5064151b23d27e2f65ff86dc3841d1d03702ca2029894d90c373db4516a4160bd12, 0x702f7c668007ecb105f0006e0d0f5187700001572b077a0ec00a1fa550ca8274cf4bc065b23d27e2f640b22fc24a2029b62d04c344a3760a60000cbd0760050fd2a86541383bb9b99efd607bbb7aa0c82a0057a4fc5ecbff, 0xca402b3db656d616f766ed26a6543be5c3e62fb518cdd203920caaf520f757ea2540705eda189838028003f658a390003656c4688668007a4fc5ec9fe68e2fb46e9050aabd478cd832bf45ca0382e89b9cdb42a90705f000, 0xeedfabd27e2f65ff86d3f45bd20cfa39d7bae11da0aab041480000a0a57280a60ee900500006f8e80500a00001572b07032f41d80143f4aa19504e23203739ccf6c8eedfac0f7aaf49f8bd93fc14f2c65d412259bb682, 0xda0a41bc738886a8f28551614ce32a623b52ce4c0300520019f0c80c0059fabd27e2f65ffc0a3fc5ac19d7706e8401848e06e001fabb081eeede83d567c180193d27e2f65ff86daef81a2d2d54208be4c52f3b473af7037, 0xdaf4207bd50157cda4e826c4d6ce7bf4dd9bb404b76656654026dc55da444a33638719d72a016f813b408881488db9f8f11a00a42f1088882c25e4654ea0100033e0c0eedfabd076103dea8d00de0c8640167a4fc5ecbff, 0x41202983b36305a5c8c92e36a1381704446c0a6591d047523508cf2b5a3cc02000776fd5e93f17b2ffc369d44c7234198c60520000a0050099f1a4df3032d4340b0d568028003b0028978fd005032d91ddbf57a4fc5ecbff, 0x2fb5a542ad2032001ddbf57a0ec207bd535045c8d0140001832ce4e67c94005000efc1612680500006402804315084d2223d0401000005032d91fabd27e2f65ffbbb7a0ec207bd50287e92f004cf8d25a879024bb0f626c5, 0x7aba4f5a68bd052d9b2aa899eff83e36c7ad938051b0e2005351b7503326414814000d65fabd27e2f65ffc0a2963a79ca852fca6692829000dd5fabd27e2f65ffc0a750064e2819000d65fabd27e2f65ffc0a1f0ea05c9cc, 0xa6e57518586ead7e126d07fdaada9a4f789ba029800760aa267b2c0b0000023f57a4fc5ecbff814ec207bbb282dd8e3ce70a60033ab3ecbd965bb3723d59f337b6e681bd37ab5306e0003033e2fe628023bb7eaf41d840f, 0xdf071e31e5d5e2d7c69dce6a9a05b8d5fa6cd99b52ad210a0375ae955981f0429f0f8001acb75033ae82f2a80520a4003b42501780006067c050c517f01dac94da8e761508023bb7eaf4207bd57adb1f63519c9a0dc971b5, 0xf73ee00a00ed64a39d8542776fd5e93f17b2ffc36c0a0f8b9f5d3754eda8e0c8d78c6bc4bf2af55434ee705ee73489c70b10f80003033e028628bf80ed64a6d473b0a84011ddbf57a4fc5ecbff0db02a07829d47a3f3c376, 0xa1703275560bc0b545eacda72064000041761f0df5ffa9a9883e000176013683bb7eaf49f8bd97fe1b6054ea2722f47c3a89085f520a62a3f5355487fe6a1f00001401c180bfbbb0f837f99ea30332640c8000c05fcb4359, 0x1730646baaa1634880c8000c05fcb4359f73ee00233e028628076b253797d473b0a859d9ddbf57a4fc5ecbff0db02a07819014cdf3c451699b434cb5469c4c8dc66fca7a05b035cdd6fbb71b655d21f3a2190406930df1bd, 0xd7538901a4c2c6cb17e9d44a82bd4287c55f0643e0007ecb4c3e0000c0cf8c5669e80178000140c05fc076b251cec2a133e2d0629ddbf57a4fc5ecbff0dad67dcfb80339aa5b669e81ccf5d2f11a77382f3755a2e387c299, 0x65e288441905163b005000776fd5e93f17b2ffc36d5118b79af4277110001ddbf57a4fc5ecbff0dadd631ea50b1ae8f507c16a37e4cb456583e0e824c1735360c8d73a8a6858cf10f800231b75776fd5e93f17b2ffc369fe, 0x6ead235290830f0f61e3172f33886fc99176d147c54d838740795a40320000206067c050c517f01dac94de5f51cec2a16767a0eec0cc13d14c4c2f07c014cdd2865ed32d59a9363cdfbd77a725d98aa2679c287b0f0272fb, 0x558164c3b2dc10064000603159d99f64ddf0d99f736a777ccf293f57a4fc5ecbff7a10f0272fb13a17ade4bebbe3d82c8f54a41640040b14c1780000ed64a39d8542008eedfabd27e2f65ff86d3fcf42318ced461636ced8, 0xf96dc096000a39d854230ecb7040940019a5d8e6fce0dc83e0003141819f00aca5934020142fe03b5929bcbea39d8542ceceedfabd27e2f65ff86d81503c0cf10b9d93b456816edbe0e3b6a6cd535f76eb82ea013a2e9, 0xe81be0e3f335e373aa6e8ad02769b5366b2efbb75ed98a3b6367ae95599753c09487b0f18b8725fd5956aa6e14c2582cd1a53ea9f0680a000f96dd8a60000130429f12c2996a872acac30390008297cfa69e74202bed50a6, 0x3a031920867032fb9ae3668a3be36400a000011b6378033badae366d92064003b05d2ab137535326566bd0190000103033e028628bf80ed64a6f2fa8e76150b3b3bb7eaf49f8bd97fe1b60540f7a002b26e520339a83e4b6, 0x64823c2f3c41106517f4eac104080c193750064e60590c91ec0500087b0f0348590006722f019000060808180000503017f01dac9473b0a8462b3b004776fd5e840f7aafc4ff00a3126c353e53c9da046596c29eb4550ac8, 0x1819f17f3159d8023f57a4fc5ecbff814ec207bd0776050076b2a84a394d8530148de0a418835077318ce25de94dc34a98d0b745681c9a5a5ae360cf0d31f76ebf65b41b62e9558ff5aa4aa128581b7c3d8781397dea9, 0x2feeecc566346e4b9fabd27e2f65ffc0a76103d9f41d37005215804c9a9434501869950b4d01800062b3186067c94326c2b83aec00519b4a6598bf8045a3a294734cd3406000004776fd5e83b081ef54076b435045c62014, 0x67c969d8253032bc0d372d4925d427d6035c064002c02f55919624c0320000519b0c0cf8bf98a008fd5e93f17b2ffe053b081eeed1bc1483b98e15c2d25c6e0b481403131b270ced470b3d6375d69b32a128e0b006000060, 0x2ffac8c533e4b4011fabd27e2f65ffc0a81eeee28932371319a5395d46dd6126a57fdaadcba4f789a0374344cde0641990c352c76757390a6924ba8bf09e064003a00a614c003ac79a14c0018a7fc93c3017fd640600519b, 0xa6001f8bd2b3526902872000eec658f788e1a4003b001466d299665d2ab30c864000180bfea36e062959ee65ac1640000a76066d299665a2d683033e315cd8f525a2feffb55a4f5acacc29800014ec0cda532ccb45ad060, 0x7ea925526185c4b7c2f2f0e5a220000c1bba1780006067d975d800a33694cb32d1118d68c57363d40612d17f008eedfabd27e2f65ff86d7a103deaea36eadc3666d062e14c2cb780bc193759433901a4391e742177ed00c5, 0x4a7cd8f504ececbec29b6ece0b45ad17fd64061ddbf581ef55ff6ab49ef1159ead689a5c4431da80740f7207968c3053088000029d819b4a659968b5a314180bfeab789ab59f7363d4969ff24f566d1340670d64f49f8bd9, 0x6cbbac298000c05ff593b001466d2996667c62b3b0047eaf49f8bd97ff029ddbd081ef5547071e6d0f61e04e5f67a80c85338fccfa20886d4d9868eeb0c806400004db0f421ec3cdb2c5cc500a3361819f25acbbac0b33b0, 0xb1a8c83a3ac96d1434bfe6ca9d084a2236458960564032000026930a6028cd9667601819f18a96d33dbb253550b51e838009c2333b2fb03025cbfbbb7eb03dea94339028c348726f0da3560690001819f18a96d9d9f736b, 0x2fe0134d3d0d26ec00519b4a65999f18a96d33dc043d878eedfac0f7aa13b9e6d962f144466765f7ad00c3d27e2f65ff86d3a273af22d54c5422ef92019710839000030028cd86067c5fcc50047eaec359019d272da67b76, 0xa103122d094001136211e51100000c3b001466d299660c0cf8bf98acec011ddbf57a103deabf17a406407693d35ad04bcb655133dbb1a822eb51c043d8781397d878119cf36cc5162e1ca5a64bb408128444d24006400060, 0x8790f4bfeb4d34061ddbf581ef55f8bd235045c3c73c0e5b6628b17128812d045a5aa2c4390007402c458800759520588007a001349bb001466d299660c0cf8c54b699ee002717fd681e1dd9177eb03dea9a811806044120, 0x119ad1ddbf57a4fc5ecbff0da2202a8b0965234f3888000029e8004d26ec0cda532cc1819f18a96d33dc004e118061dd8882414206245a110001b5b68d58250003d03159d830004d26ec00519b4a65999f4b699ee017d84e, 0xd4bacb1d6b44b4fc4ff3d01100e57ea0382e2fb2eb70688ab5b2bfe0d27960e039000011fabd27e2f65ffc0a76103ddd9323703105f00003c0e607039000180bf872d658e8053d0009a4dd819b4a65999f18a96d33dc004e, 0x12e180bf804d26253403d076066d2996667d2da67b76550b51c043c87ba692d370689b4956b176ca221ff2100d21a4003e5b5c220000193140280c0970c05fc026936ec66cb33b067d2da67a53550b50396a3129a002ab75, 0x320e407542d6406400019030ec00519b4a65983033e2fe628023f57a4fc5ecbff81503f49e9a12f2d9544cf6ecb50396b2d478e9baea5129a00724192fcabf9ca85296ea01c9c52101a72e9b86c6a82b603900062805018, 0x9b3f37e765f6eedfabd27e2f65ff86d1b42d8982431f1cb45cde81ae9541c8000c0cf8bf98acec011fabd27e2f65ffc0a76103ddd819c9b961284512646e00a6b2d15a05a635c6c1a69f76eba84a3832019000180bfbb0, 0x77603b5954251c1c79b2d187b0f1ad64ddf071f99b726dd9bf7aef465e0e673c5a02463053207072000070190c05ff4cb3ecb3978053b0d65508cda532cca3968b5ac9adcb2eb63d366292d6f86ddbd1e80718790f77ab2f, 0xfd5d840f776f41ea8602fe0e75a33e033964026936ed9372c00a6b4e98d469a698060cda537a4fc5ecbff8146a8db3a8ac23a43200003397b2c81801466cc506067c969d82532cc5fc023f57a4fc5ecbff8147fa07bd0, 0x7502e4bec191af46d1e81400018002039d26cf8c54b601466d2d019cbc5ff5a6596ed9372c35a74cd0758676c3eeec8bbf576103de83d5351a69a667f8a39e267aa84a6598320141b44c08f92cac8ea0c81bbc1335465864, 0xc9b961ad36374da708b864029168db3a82964c0fb739a105f8f6c190140003017f073ad1ddb3e033964026936ed9372c00a6b4e988bbf576103de83d5351a69b1e9c8a2d30cd9667a4fc5ecbff0db0280a0b626047c588f8, 0x51c19c1d1c06ec0cc1cb4c358b2ab08640019373d01666b9981c8006c7a6f496936ec06326e7a02ccd733019000d31d368b6b40600000e60fad00a000008fd5e93f17b2ffe053bb0c05fd9f00a0300672c839d27a6b5a376, 0x1401349a8e0740e80000a028011ddbf57a0ec207bd5db1a64da8670000280a3f57a4fc5ecbff814ec2079b80c9a64320007eaf49f8bd97ff029d840f3700280a692776f41ea8048a2558b8abd3fcd8cdb3a81d3a6c0cd42, 0x57aa39d854207405126804d46162f9cb6dbccf80b726cbedbda031ede1bce8cb52162000051f349af41d80716b40c0310165b52db2c2a899ed9591b76c5fa0944d426581c80067bd0328db66eedded743880079063c34800, 0x46e0295e83a7eaec207bbb7a0f5419054008f49f8bd97fe1b458b7617db219bdb78ce70f2f9da9882fefd0f74c57d462000be600db68bf000fd5e93f17b2ffe053b081ef41ddb76e7fcf545e4d09ccf8510602262f80000a, 0x6642083d773357a8f3a3eaec390000132b0340003f576103dddbd07aa028190540087668cf101900011bbf576103dddbd07aa02819054008f49f8bd97fe1b5bb0becb1b22db8168ce70ced65f9897e85f8f74c57d463000, 0x19094d1bbf581eeede83d50140cb2c691d90cf8720e563db7a67990aa757d178e4000420728e5000fd5e93f17b2ffe0516b0675dc728007eaec207bbb7a0f54050327a4fc5ecbff0db6dc681dabf498a9d1ce1c950c72000]
private def c_0_6 : List Nat := [0x6cadcf5635d5adba02a8000140515e83a18da8c626b449a011e93f17b2f41ddbb0cbe2fc641664a6d61a8be3de3bcc726f2556b9dca894701a021ec3c09c3959785b3036eb049204106428455f0aa154003b00740132f8bf, 0x9c3100000a028157492bd07419c3200446fb662d16f3181c4390c60e40000b69bccccd44a000829069b68690000295e83a0ce1900a24d008eedfabd076103dea86936a8df6cc5a2de7cc3887235a3106305502d2db26e5d, 0xe41c42a8000140502ae9257a0e832376cb0058180be776fd5e83b081ef543915600997c5f8320a8f49f8bd97fe1b4c65b718919ce19da9897e87ba62bea1c80000a0600132f8bf7a0eedd86b7db9c429fccf30259929b80, 0x81ef572c69166cd1c38ed9d366d4338000d25be2d0bf014011ddbf57a0ec207bd57a4fc5ec9fe6ecaad73b95cf603983e9836a574e5c1759010d6a23e0c80000500457a0503206707415749376cb1a440b65f17e1a44a1aa, 0x7760282a0047eaf49f8bd97ff029d840fcbf9945f8698b46a832067370d8cdb66675052c981f6e733fcbf4193d21c9a6039c9b9eb4db360ce001d40e97eaec207bbb7a0f5405032ca95512987200015405004776fd5e83b0, 0x796318003f57a4fc5ecbff8146d9d40e976103cdc4252e219c0b0552feeede83d50140c85f864355935a60c6aa83925b3ea6da190003e6576390000bf02c029d8253590ab9544cf6da72df500918c003c83e20e40002a97f, 0x8f49f8bd97fe1b478d7b82e80d1424ea189a11f2621678261f4c46181f89d93914dbd0370839862cc003d27e2f65fabff815ce4bf3d0777cfd45c3d8794a1920f1000dd9baecb1d800336e6f6f2394003a018c318003ac, 0x760058724b699eaa0a58ecc9a299641cbc163c453000760058724b699eaa0a58041665996a0f1af60ef04a2814cc305300002cec0724b6070029eb0b3b57b2f411986ca6885980076133d5414b7eb03dddbd07aa02819054, 0xaa894d642ae55133ce5e0b1e2190003a8297ce474bf576103dddbd07aa028193d27e2f65ffc0a7db935bb2e7d9756ce30b3000013694258a2059f89fe7eaec0724b655133c728a67db935bb1cb2bab220bad40868f853000, 0x5b3cb4dc9addad5e7bd6ac1c630002ff9732bed2684dbf480b30012d9f536d14c000323f57a4fc5ecbff8146d9d41301d252c6336376103cdc425318eede83d5009144ab1710ce0582a97f0140c8d50a61663b326b4c, 0x354f41ea83218cd1da10e469bae72628701ec1f9a7359895a46980f000f49f8bd97eaffe053a82faa14f03b081e6e212bbb7a0f54024512ac5c42a80a3fda04e05632a27b0d900f594b02b000f0012db26e806e0eff378e4, 0x99e298599b7e7252c98ba82fb44c0e80f331a04d100e6cba08b32535a8428512016f8278078007760282a3f57a4fc5ecbff8140102a97f0ce0583906414c2ccdbf392964c4b8ba82fb44c5cc197612da67e5ccaf03cdc425, 0x8162182180000a154bf80a008eedfabd076103deabf13fc19c0b07296c03d544cfcb1075bb45a2df9ec07307d306d4e595d59105d6a04347c03c000552fe19c0b0720c995de93f17b2fd5ffc0a2e2eec05054008ec25b2a8, 0x7a4fc5ecbff0da7f807e5ad260e80b00e3050a215ba47e41cb3de819bd168b798c3546ca51caf034cf7c36eeddfa0010a89372786339c327b31068ada1a6805be5731488124b1dc48b4dcf3a68b9d23827c6b7ac10c07800, 0x14eedfabd27e2f65ff86d814f41d840f7aa6e0daed9db010e1ec3c09c188cb30273616c8288cb5a810e8c7ebd879c2780002c029f8bd20dcb6900b7cb402403ca0492210c000050aa5fdfabb081eeede83d50140c82a004, 0x58019c0003a856630b7c5a3040134980ecb4058053bb7eaf49f8bd97fe1b6051fe76103de80c5b415ccdc2894700080940e3d619000004cb4058053d009c1881164d0440001d42b3191680269301dacdd2182cb405807855, 0x7fe1b6051fe76103c62a04bc8700dc0860000140269301c0281d3f28570a26f7864d09891f1aa364630b7c5a3059680b3bb7eaf49f8bd97fe1b6053d076103dea9feae6315025e4bc66e186012c02ad8f440e2d48eeb0243, 0xdc805be079cb4b68c645a30405807bbb7eaf49f8bd97fe1b6051fe76103de81e74c49a03381d512008435a08a26e0091d13d72e207238bc6c32cd42214a1f8338000750acc616f8b46080269301d9680b3bb7eaf49f8bd9, 0xd6615500b7c0f30ae2d182cb403c050547a4fc5ecbff0da7f80ea8914a0483f2043a312a5c0b602400002804cb4028078225b41900b3f57a4fc5ecbffc9b94937867bbe19000005009a4c0700a074fca15c289bde1b59855, 0xaa60e03200000a19c1d1828570a26f004d26038053f2f0d85aa5964355acc2a86e402df03ce5a5b4630b7c5a74805807bf16b508bc640266f9a65567813c04ab9a0492905d27067000eedfabd076103dea9b50740134980e, 0xd8db1fa682e8fc0480003a856630b7c5a009a4c076b374860b2d01601e155fabb081eeede83d50140c9e93f17b2ffe051fe0441b96d2016f81e43235a8446c433af1be69419bc519559e00909eae6812494940fc80d3d8a5, 0x14011d84515941fb010a5070218000050740134980e748ff01106ecb4059f8e4dca4bc7a6ec6d8f234170670000e80269301ce932d04fb56191fe00a01e0896d06e856630b7c5a02c154bfbf17a5682b9c5103a0491fbd6, 0x373ac09d08388219c003bb7eaf41d840f7aa8de0ec2536a1900045a2ac8dc2780001e154050047e27fb2d693074038c142b749ace2d16f31813ed58220c81b96d3fc402df03c812408702492890cf0897888666e04800422, 0xdb02ae2422363168b798caf782f17c17406074950a50ce938434511b41f931c4abc43143380084402852bf576103dddbd07aa0c82a658cbad5b5813a7c620cdcc4110c001fabb081eeede83d50140c82a2c859400f2c65d, 0x64619f2960bc5f5ec432c81b40760bc5149c2953107ebc512862867001075ddbf57a4fc5ecbff0db68062e0baf7791644174c49384300000a0480b4b66460296d3b099eaa05300f7eb03dddbd07aa0c82a0047a4fc5ecbff, 0x14c13c36e80167a95815ad4087463f5ec3ce318003716d3ba059800b57a4983ae5d102180000f014f403384e73621c5286700001407bf576103dddbd07aa6c00b0643185bc094b699eaa02780a0a8011e93f17b2ffc36ada, 0x36bb636c9f36caf49f8bd97ff028dc65d14c1574c0c668ed0f576e660039000005014c1c07bd009c16dcdc3c87a0480b4b6008eedfabb081ef5433c22c9add8431b5db1b64f9b657a4fc5ecbff8146e32e8552fe8fc3218c, 0x2405a5b4cf0c8154bf86747e6a9fac0f776f41ea80a06401007c22c9add8431b5a3294d5404e0b659b04990aa6f49f8bd91c80395b05851ce50c10c60b00000281202d2d805004776fd5e83b081ef543380f845935bb086, 0x36a29818039cf5a6d9b0640000140900f0aa5fc05004776fd5e83b081ef540b4b699e19d1fc22c9add8431b5a3259929858700160000040ceeedfabd076103dea80a01f08809016c9add8431b5a321382c08c0b000002bb0, 0x17e94cb300f99ee00338000240102c65f0d22fcd500f7eaec207bbb7a0f54050320a87646471036a191bb69201cc1f448640000142c0552ff9500266577603c0505402597c348bf354fd5d840f7a0f54191d9e21b1da58c8, 0xaff05c4e00002677872000f67ed46300000a1b9be2010240102c65f0d26305f8552ff995ddbf57a0ec207bd509e03df8bd26b0d4736ef37c6d08546f10cf99d8f048dbda41bb73f6c6242dbc9f45219c003b00240102c65f, 0x1ed6379b42f6c319e806709c2300505b7370f21eb2f7c7bc5d82532cc1a4c616f35429b32bbb7eb03dea84f064151e93f17b2ffc36c0a556b9e1860932154e360fc139064bf28ce7252d4c1b6b74570725fd8c498862d36, 0x8f49f8bd97fe1b6050552fe03c0904f0b197c180bf0d2298d518c0c8d61a8867de79b5f1ef187b0f02732f736230c08a51399eb5bb36347a48dc120b753fc720c5bfb17d3100f0000142a97f0240102c65f17e191a8e6d, 0x7760282a3f576103de83d5065331e93f17b2ffe053632619982a8f85319e85c97d23ed320c9d951859a878580000299b004db225009055000fd5d840f776f41ea8320a84b8daccc02400002bf576103dddbd07aa02819054, 0xc2002058660cc001e804e6f8804023f17a5b6764090453276db8610c20000280a00997c5369166ccfb328550e20c03480f776151fabb081ef41ea832998f49f8bd97fe1b4090b6189a485f5b7bf476832000008cfb3280f, 0xccd0103afe11019c000057a01ba1e43d014e6dfabb081eeedea8320a99b4e532f0cc00002bbb7eaf49f8bd97fe1b47200a00997c5369166ccfb3280f0a8ec207bd07aa0ca662016f81383081216da484a5fd1ac240334c3, 0x7eaec207bd07aa0ca663d27e2f65ff86d1c818433888bfa2db6c8711902303080000a0280265f14da459b3a467d99407bbb0a8fd5d840f7a0f54194cc7a4fc5ecbff0dae6e1f067bfa2db6cec80e268c9069211000037004, 0xd9c320d19664a6d4500b7ccdbbcc480a893e8a64e82d08f8241680000a0280265f14da459b33ecca154388bf7e2f48326ce190185a8b58b759b4336f3402df05409093e184000050140132f8a6d22cd9d233ecca03ddd854, 0xce2a24f82d00001407bbb7eaf49f8bd97fe1b5e83b081ef5736ef1de6570720a88d419c00654d8ed2c3200000a0280265f14da459b33ecca1543883077603c2a3f576103de83d5065330308fad242f86b0bf0d2669f8ec8, 0x4d8d333edc63c768686dea7068c23a016f93044804700001405004cbe29b48b3667d9942a8710d22fc07bbb0a8fd5d840f7a0f54194cc7a4fc5ecbff0da1847d6921ac0b45b0c48ce70cd1cc4402df3880900c8d4736ef3, 0x17e0282c69105acd82ab7a7c61c5a88c8a7e1901680000a0132f8a667d994348bf015a459b0550e20b6f02d542011c6453f0c80b4000050140132f8a6d22cd99f6650aa1c4180bf01eeedfabd27e2f65ff86d7a0ec207bd5, 0x7fe1b67d54618a738e823ad319fabb54294661cd384e240e6c464490b00000533674853c07804776151fabb081ef41ea832998f49f8bd97fe1b4090b6d253eaa31a339c7411d04e5cb5d8c38470000140265f14ccfb32869, 0x7fe1b4f9b63d22cd9d20710606c35b8646a2d60133e3de27686822908e1616aa62bea2fb490fab741859104e04c000028a667c2fc050040ccdb5a8edc0fa68c3080029e03c023bb014151fabb081ef41ea832998f49f8bd9, 0x7a0f54050320a8011e93f17b2ffc36e5f9982fc5333ecca0b4f296c04db673305516d9eb48cfa23e4c0628f89da2e54641904c00002804cbe2fc1696c1967945333ecca1a407bbb014151fabb081ef41ea832998f49f8bd9, 0x7a0f54050320a98d101aca9918256a28b0b000007bf576103dddbd07aa028190547e27fabc82de7aa2e640550000122880f776fd5e93f17b2ffc369fe23e3685b634af20b67aa8b08e001c0d9005a0000280f7eaec207bbb, 0xc9b961541e51965b1fabd27e2f65ffc0a76103cd8847776f41ea80a0641502aa0399001228ccfcf6b500730759494c69e820c3a26abb6567a0e1fa43f4484d03f0668a419c0003511a198002e5d421840000f7eaec207bbb, 0xb00000280404c05b2c4517612da67aa8c9a03dfac0f776f41ea80a064151e93f17b2ffc36c0a3ca32cb61b108e1560ba030b132033a8bc12b29298d3aaef581c26387e1fa248c58c3778512da09c1540000501e0980b4b6, 0x8a2ec267aa8c9a03c053bb7eaf49f8bd97fe1b5e80470c5712332c80b18d05b04700003dfabb081eeede83d50140c82a04799016304ad451611c000048a203dfabb081eeede83d50140c82a2ca4a634eabbd60710fe1f07e, 0x710fc3ee34a780fc62c0e04e8e276ceeb9d781eb42561c4642703f0000122880a776fd5e93f17b2ffc36bd04c6989eb42561c4642707d0000122880f776fd5e93f17b2ffc368da16d8d03380000a0980b4b640615402658, 0x776fd5e83b081ef55f89fe7a50f61e04e0c4e6c8c82d1444287fc86d02e99d9ca395ed1d816aab5e8102380000a1540202602d96228bb096d33f2680f7eb03dddbd07aa028190547a4fc5ecbff0db05d018470ce1629b553, 0xcb11472680f7eaec207bbb7a0f54050320a8f49f8bd97fe1b56d30eb44f58628580fb0fc3f088000fd5d840f776f41ea80a064151e93f17b2ffc36c3e8bf7383e8007600741c6030b00000280404c05b2c45196caa32680a, 0x7aa0c9e93f17b2ffc36da21103145b45f8c01f84400082e9382380000a1540202602d96228bb096d33d5464d01efd607bbb7a0f54050327a4fc5ecbff0da0fc23ada6460eed1058af2f58628880fa2d83f46007e00002016, 0x7aafc5e903f3cfd342388d87b0f0270627364656a0a22143fe4368174cece51caf68ec0b555af4080fc0000504c05a5b05507e79fa684776133d543238cc2204680002d9341dbd6014b682c004cb114407bf576103dddbd0, 0x14053d009ce6dd801696d33d543f13fd5ecae99a14571485681ac6cf53a314138270003a0bf2270003f576103dddbd07aa028190541a70f81183c81c234000050aa01013016cb1145d84b699eaa32680a776fd5e840f, 0x1efd607bbb7a0f541905487f1b86d0a23962a00000504c05b2c00a009145e804e233095cde4d0c4f49f8bd907ea511f1660aaec25b4cf550fd607bbb7aa0c9ff86d139780e58a221521b40ba67663159ebeca5da095b09c, 0x7a0139cd88d13811c4e00000a0980b64d0aa0fcb33d6014f402739b11b96002451233095e93f17b2a51d84b699eaa1fac0f776f54191fe1386405407e8d8288ae9cbbc02700000501401013016cb11448cb9b7612da67aa8, 0x7fe1b61fc6016c220006c4d8ad642a80000aec01301696d33d5464d7eb03dddbd07aa028193d27e2f65ff86d0aa0fcb323e7ac2716d3230b023423da21103172045f3d008e0703f00001413016c9a0fcb33d647c1565b00a, 0x7a00980b64d07e1544e06207e0000282602d9341f85524af58026588a2ec25b4cf55003dfac0f776f41ea80a064151e93f17b2ffc36ada6461605287e87e220338c5b442700000f7eaec207bbb7a0f54050320a8f49f8bd9, 0x1ceedfabd27e2f65ff86d81403dd80c517c3108e0d3b9c4896a0c19d4598b61c1d0554d5d0c1000306ed0c10010fa249e51880021d25817c001d803f5cef49f8bd9556dd8b32535a82a0000057c42880000514c2700000a, 0xd30b95d82e77a4fc5ecaab776fd5e840f7aa0c8ff054d01aaa518667ac1f8609e52d83916a1191a726e24a051820001fb7672aec173bd27e2f65559fe01e794b62d405ab231a1cb4823900007e1821f460800d600132fe7b, 0x82732fb3d72ad95fa689d30ec173bd27e2f6555bbb7eaffc368540fc304330e423234d6a16c47c1f65f8be0fa001f89fee9a34e4dc4940a34c00376cf03b1bab4dd723900065d83a0fdbb67b0285fc510a8138c1c0200e, 0xdb3b60f9b950b6ec173bd27e2f6555905a3259929e09308641b280f7eb03dddbd07aa0c82a3ff0da794f3c1c3029d0905f79902cc5a0b5d6d04da58d3000029cd88714a3040003f6ed9ed8380e5ca050bf8a2151a09b5e80, 0x32061069c7e18b2953153c82e3c4904f516ba380430740928d02da6b682cdcbea560402000004d9e03dfabb081eeede83d50140c82a3d27e2f65ff86d9902d49d0089d4814ae5b4a1a4d8788000140132f83f6ec30443119, 0xe64e33b8f1000fd5d840f776f41ea80a064150658f787c34c0000500829b2f83f6ece55d82e77a4fc5ecaab01efd607bbb7a0f54050327fe1b61ec3c09c189cd9050b63044311946fb6628ed8a33974f99664a6231b2e09, 0x760b9de93f17b2aac1dec6d8e0b9dd80a00829b2f886a324b8712da0b0fd5ff86d8fc31652a3e1e35e44300000a0fdbb39501efd5d840f776f41ea80a064150023d27e2f65ff86d82e80e6453c3ae98a0d42b85a8a0b4d0c, 0x94a11f200c5ae83c7448f201c0b8003f62bc3c8790001d6ac34468958ca47100f2000f41ddbf57a4fc5ecbff0da8e2073b007eb9d55b76015029839ce1e34c99616b513a034136b1e20021d2b21e20000286e07edd9cab23, 0x15e34c432fd474218003b0a6421aa1086001031dd80e23421879a3aaf034c003a02a02180000500829b2fbd27e2f641faab760b9dbb395010c8c052da0b01b9ddbf57fe1b5e840f7aac721103bd8db1c170d310c624f3f4d, 0x14173bb7eaf49f8bd97fe1b4ea00414d97c1faab760b9dbb395010c8c052da0b02978840f7a0f54d806e6f88041df4dc1390011c0e3d0218c142b60e840676d98a3b62418901a60001fb7672a11de93f17b2aacff40c, 0x6ece5404323014b682c02e14aeef883f581ef41ea9b07fe1b4ea0d3ca44945880e60fa60c107e10c2204683cc5b0391c03c0000172912505c2981fb7672a028020ce7b5b676c65d3e6d97410b12ff941acb54d83b99800b1, 0x760b9dbb395010c8c052da0b00b85286e6f880407bf581eeede83d5064151ff86dca44945880e60eb974c6820886083f36b6cacf61f888d55bb3768c517c292cc4bb0ce74038086000014020a6cbef49f8bd907eaadd82e7, 0x1d5094732c11a000c13d27e2f641faab760b9c2c37c402dd9ca80f7eb03dddbd07aa02819054008ffc36ae5d31a082207e6d6d959ec3f111aab766ed18a2f85259897619ce807011a0000283c00829b2fbd27e2f641faab, 0x760b9dbb395010c8c052da0b00b852bf581eeede83d53601b9be20101e0c81e086076235838ce46fb6628ed8d9fe332e9f3120d48419646caf8e37d4bd046f8d2e165b737aa1428076001d803f5cef49f8bd9556dd8c108d, 0xcbef49f8bd907eaadd82e76ece559180a5b4160170a57eb03dddbd07aa6c03737c40203c1930719c8df6cc51db1b3fc665d3e6241a90832c8d95f1c6fa97a08df1a5c2cb6e6f5428500f00000500829b2fbd27e2f641faab, 0x7eb03dddbd07aa0c82a3ff0da0f0c108601cb974c6820881f9b5b6567b0fc44680d55bb3768c5b882f85219a9767424b07043819ece03c000609d803f5cef49f8bd9556dd8020ced315094732c10c000028080767dc020a6, 0x799485880e60e05172e98d6ba08221822fe1f9b5b6567b940446aadd9bb5ac8be1499465da553a035c380b9cf03e014c99010000028080767dc020a6cbef49f8bd907eaadd82e76ece559180a5b4160170a50dcdf10080f, 0x7a4fc5ecaab01efd607bbb7a0f54190547fe1b4ff0c987e2205b0c51c907641de04218d0e582d5240a40000500829b2f83f6ece55d82e77a4fc5ecaab014eedfabff0daf4207bd50101b96d323402df02c02e3602941d9f7, 0x5205b2f8bf0d22a29fe890520001fb7672aec173bd27e2f65558047a02732f8297361396d3230b00a40003f6ed9ed8380e5ca050bf8a2151a09b5e800fa0a41480000a0200503f6ed9ec0a17f7c4c1c0200ed30e55d82e7, 0x3b40f0b325307ec3b726014f0ada421a535c5dcae194988b6eba91f18a8132c65dbc9259713143b8916e481a0000152d03f001bb8026ef601afacb83c0000146883b0000149e82e0000161402d0000101fb76cf603983e98, 0x5d2ab194e0a0520037aef4684084003bb7eaf49f8bd97fe1b5e83b081ef541905401e01014e5ad260e80b00e3040b615ba47e5a1b3de819bd28e5781a67be1b776efd00a24109e160119ce182e9900ed6d0b6402df2ff8a4, 0xf39696d3f2748609ddbf57a4fc5ecbff0db029e83b081ef541905401e59929b5a3ef937406f838fccd25cafe882daff9da0520b896275076738581d1bbf13cf3895b351410283c0012e25e066076003776ef6ee0b8003b0, 0x7a4fc5ecbff0db029e83b081ef541905401f19ce192a8e97ff268f74eb04aef83b3ce7464683b0000134980e074e90c165a01efc5d86f8db8bc99b8da0cf4be4a0384092181c0000080680469301c0eb59abd0441b900b7c, 0x9bde1b0b54b2c8e91fabd27e2f65ffc0a776f41d840f7aa0c82a12e07119ce183b2551d3400f705d0e6ef82947c0e0004a30780100d008d260381d6b357a088372016f81e72d2da304fca1582d9bde1b0b54b2c8e91ddbf5, 0x9bde19fabd27e2f65ffbbb7a0ec207bd506415007838496cdc9fe4dcf00ecc81bebcd2113b844000fd5e93f17b2ffe053b081e03c023bb2557fc5d83b0000100d008d260381d6b357a088372016f81e72d2da304fca1582d, 0x7fe1b6053d076103dea8320a803c221d716c9892585827f9376f9b10cc4aaa68bb088001fabd27e2f65ff80432080ef350b176198003bb7eaf41d840f7aa03c0246738739c2c0000080680465a044b6b4980e074fca1582d, 0x76103dea8320a803df8bd24961609fe4ddbe0ecc8203b441980003a8560132d01a776fd5e93f17b2ffc36bd076103dea8320a803ceb8b64833b82c01dd702961f87e03a0001e0040340232d0225b40ea15bbb7eaf49f8bd9, 0xc2d52cb23a4776fd5e93f17b2ffc36c0a7a0ec207bd50641501e04418a7380e8660cf19ce192a8e99347bc12b352c8f381d00001004693cb4fc5e96f8db9b7d9be4d07619cc85a20ce0000201a011968112da074eedfabd0, 0x3bb6628ed8d93e332c65d12119ce185884546537c74d005992982916904c1e11d1f02e60c8d716f2deff9721607451e9da9e607400005cce0f0000040340234980e075acd5e8220dc805be079cb4b68c13f28560b66f786, 0x875e508022000e82fe029000eedfabd27e2f65ff86d01e012ff9da16b3127a9e50440000d0080746080269301cfca1582d9bde1b0b54b2c8af4bfeb3749969ddbf57a4fc5ecbff0daf41d840f7aa0c8078220dc805be079, 0x7e2f65ff86d81403c026d98a3b6367f8ccbb46411029383322ff8b5044001ddbf57a4fc5ecbff0da03c024c99082f4148002cc03c02172d260381d6b37490acc165a776fd5e83b081ef54900fa044641019bf9089dc149f7, 0xea158042cc7dc2c579a168402c0007eaec207bd27e2f65ffc0a38ee54c8174776f41ea8dfc1294d207903379482a03267c05b35c9938aa602c000776fd5e93f17b2ffc3680f009d12ff8b5088000042503d4eedfabd2, 0x1e01264d0c2b61100000f008eecc82034986fabdcea1f40a40001a0100132d69303b6ad281ea07403b4f9827e50ac16cdef0d85aa596457aeedfabd076103dea8320a803cb902219c4649704e088641019be05216071022, 0x7aa0c82a0df2700a4220b60b1b64330000340201d42b5aa6080269301cfc816cdef0d85aa5964d66e915ee5a776fd5e93f17b2ffc36bd076103dea83216c4c87d6d8f1810e1151987b0f027093604e6c462b6b5a5342c000, 0x76103dea8320a80a4227442544c8900fadb3b63c6680cbb31021858a32b886596c4f6b7d29ae112c0a40001a0100ea15822482b540265ad26076d5a503d403b4fbf205b37bc32bdd66085ddbf57a4fc5ecbff0daf41d840f, 0x9bde19d23f57a4fc5ecbff814eede83b081ef541905401fd10954c8db3a002c4af5beb782f0430001980d0080750ac112415aa0132d69303b6ad2800ed3e609f902d9bde1b0b54b2c9acdd22bd7eaf49f8bd97ff029ddbd0, 0xd2470c2200000a7ec2180000b9401480000b948110000340201d2bd009a4c076b30430af2d3bb7eaf49f8bd97fe1b40ee9fb560896aa410cc0a45e94708664101a4ca175ec7d01d0000680403a8560134980e7e49b92802d, 0xda03c21990406930df04490896d3b8587b433a5bed9db02402c000009a4c0703a748fd5e93f17b2ffdddbd076103deaf013872e9790580000ea15804d26039ddbf57a4fc5ecbff0daf41d840f7aab5520d0baf62d87d6c9, 0xd27969ddbf57a4fc5ecbff0da6410185e66f68b3c0c5177798330007eaf49f8bd97ff028e3140e72178000040340234980e075acd5e81d20a805be0797eaf49f8bd97ff029d840f0446c5ddb1363849401df3042e90c165a, 0x776fd5e93f17b2ffc36c0a7a0ec207bd50641500781dbe608892b1c052188d8b595b5ae82c066077960f53752802d72b8f8bff53474a6420c074003f57a4fc5ecbff814ec2079b17761b402451cf00ec5da63a9a0ec00004, 0xbbe3140100082795daf867000eedfabd27e2f65ff86d3d42d46ff33074af4bf804d2603b2d40a7a0ec207bd5064dd4a00f8e723a4e610650b56d5b00268a8f00100007ed6811062000015f50580000680403a57a5fc0265a, 0x806804693cb4eedfabd076103dea8320a80099be4d0760080003b8440ec000040340232d69301c6596d03a57a5fdddbf57a4fc5ecbff0db029e83b081ef54079ea16b7fc016ccd7419e4c8f817235d32d4d362624c5d9a, 0xd66af40e86232c1b900b7c0f39696d17f748609f8bd266e4fdf6caa32080c4f5a29288101d8000080680465ad260380e86232cb681d2bd2fe0081db3727f93655066004001fabd27e2f65ffc0a008178339c5932ea01d800, 0x1c0eb59abd03a188cb06e402df03ce5a5b4161d2182776fd5e93f17b2ffc36c0a7a0ec207bd506403d89c2207671cf53952e96aded0ce1a0640df044db3b60b18903a92dce75e4a7ac293bdde0760000201a011a4c0703a, 0x80d01d0c4161d82ec0080234980e075acdf93a457b0ac16982cb4fd5e93f17b2ffe053bb7a103dea83201e0ef2682238e7a9cacdeb56340df616a9659201519d8db1c9750bbc0842ac2b756c0ec0000200806804693, 0x100000d3bb7eaf49f8bd97fe1b6053d076103dea8320a803c02008cb5a4c1d00e3040b615abd748fcb5981d0b0188cb06e5b4805be0790040ec2192a99137b26e16a9659201412a324b85b6920709bc629ceb352c8f3802, 0x34f400200202d96b2f8bf0105981337672aec173a537001386083060ecdb4401d00001001016cb4099bb65f0d22fc07bbb0a8fd5e83b081ef54194cc0340209753fd2403983e89010001ddbf57a0ec207bd50083228c9b0, 0x760eede83d27e2fd40200f81e151ecbd5064ffc3681a004cf80b65acbf330136650602fc34b76556b9dca8082cc94dc004e73616c4660903ba4809120db2310f98c53093e937262b8d7dd60038aae640010007ecae01c000, 0x62d7c8190002aa410180002aa4f0130007095b80e80067c1819b3a4b30bd3255a503400199301e2604809000672f3c0900000b9b4078002aa010040002f6ee80bc0880c819cdba57c3011df1ff0a0d6a1108742f20002000, 0xe853937e674737c8d91b0e706e31c2e1786b0d861aed0a8e7757ed95b204ae2a7b034840f28f91050f8b3d96dc4074bc15c9e00981872a9df5d52602a3060e3473f016067a6a03a000cc9beb836f6e15c3032a924201c000, 0x76000098ac664c051bc1d43e23c7c83b000cf80b30dcbf9685fb5101f9edac6f30040201d68095ee5da16a5d5ada41d0006ece540b33e0c0cdb49350cbedb5ac6f374893736803834dcf78e65602cc99a38f812df5bdb89, 0x6fae0dbdb85665c8f7104fb2c16000016cb597c5f802076ccb91b01736310410438e11682700002d96b2f8bf005391beb836f6e159a389718ccb91b01736340df97303bb8827d7f08659c410c4088000028f90860000283b, 0xa33d2b8704400000a726c8db205b2fb58cb42fda8be3de2cf807ef3cca0ec0437d706dedc2b34712e31997231dbabc2a43586cbb56c84409c59c2c01d2b85e02dcf052409a7685e3ca098003889c217800384c5416c00002, 0x2d97f2d0bf6a2cfb32802076ded9a6d93e7e1a6f02d04c30f7e04e04c0020a5f39c8ccb91b01736e576f6ddd22cd926e7b09cd27a66826b6d88d104e0000599f33260397d8f0441f284f9074aa3221c27000664c0447882, 0xcf60982223621605b27b7b668cc8141f41861602705e000139ca93f09c001c7ccfdf2c8ee38580010001402800005801332e46c05cd84408684f9003aa3221c2200000bd2c1d000cf60099930161a0e81372011e10c13000, 0x2b5672d51875e9a0b3d6806d61f40037d706dedc2b34712e301e395db9b797206e0e05cc3c80070988c380007095b4370008012d4368007ccce4fc867001001ce066000009c7a362161882c04e09c0019cadd0c40000138f, 0x266e70210820fa9404326a8907411d5aaaee7d71996f0fa000ccbe72f605d99b8a037044ff99064e17e3b886000794ccbe780c5ec0bb967d1021033d15085840883679d01dcdb3371406e08b3fc9f1b53d32333d71fa71f5, 0x6c5eb218b5bdd9bb5bbe8078881ace2f40fa9404400060e665cb2707d0f9c0883680ef4599a7e6ece543e8c35b0b8ee387d000665cb2707ce5ec0ba36d259eda83e8810ccdc501b75a86a03217d86794089f14260da03a00, 0x9d0d61b0c30a8048e986633a19c4131c074627a09679ddb894906d0f2c8f1a08809c001c2088110000ccb967d0f9c0883680e5ec0bc083e2ccdc501b75a86a03217d86794f3e3bf7dbdb313506c884e08daa30f9f341689, 0x9c0033d8029c8cd1c4e176fae3c0b00804d93c2723782906215b4adf2c8fd285e0e61b744689064c14130008015483680000b0dc2f000cf609822016c9e0080433e9c8df5c1b7b70acd1c4b8c665c8d80b9b71e42d1b05e, 0x6690d61b0c35861500962e0cfc604600004c138014e483b9633db3471385d99723602e6dbdb8f0da0204e32704597da490b46c75a1ac36186150090283a619833882301d293d888304e90a662e0f200002ba30da00002bb1, 0xdf5c7e3930e0c84a800004e3d9a389c2f3932c327813d0b2ec1d665c8d80b9b304af5d23f2d665ff4036516904f2b88c1db33c46bc1780e784811823a19de5093000e11d7090000ce55f08d00000a72332e46c05cdb7b]
private def c_0_7 : List Nat := [0x737c7dbde826d6d959ee80dd9bb57289e2168d8eb07d186150141d30cc19c411801489ece95aa1d415c2b80012acd1c4e176fa0c81c05721093101d7b1483a8520008011f0520007081f43e8005ca2598009e00100165896, 0xe84c9c498950ae1f77e43586c30dce854025b636ce983e6b65b2877d018ba57b97166b0f528120013932ee58cf61df7309ed5dba1a20770000150487d00000a72026cb1027a138f668e270bb2712a1e42741dcf6ccb91b01, 0x5003000015066740063c90225edd29fc02eee9df3e13ff01cc3bd15081b0ad37f4e08dae15f0084b60618db7380300001541405400693cf8d402b8000f2098270029c99760ee58cf6cd1c4e17665c8d80b9b6f7025c789c, 0x6f70259a0953b6a020600c0ee30ea16f796992e88893524030003e575224c0002609d9ec013326fae0dbdb8570dc8d80b9b73a1536c6d933a7cc0aca395faf43b8008010c80a800004e3cc3f1f6f6cd199236019d32d50c3, 0x665c8d80b9b71f8e4c380c0be6403bb50217d306185405074c33c4a1058c8d5189c684ac06000004cc9beb836f6e15c3077db1b64f9815946cf7776ef6001dc0040085c1dc0000271f9ec0905730f8e41304e9c90772c71f, 0x14800359abd004cd076bc178046046ba4d005fdf91829c99760ee5871e42d1b35b0c42d03bbca82795c4811d13c002000280ee00198c0475e05c780aeb7c0a00067b02415c3c82609c00a7241dcb0cd1c4e176fae0dbdb85, 0xcfb51638a6151206ce09b33520acc2140180038fc093b69edcf0a800000980ed46647d19a389c2fc8f8f85f6426436ae87454632ce8a6000cd076bc078215e7265dcb1b336cb71695b48528a5001001e18a500195f2e370, 0x32f5c9490ac000e12ad0a5000009c7ac7665c8cfa0a6151662ce19a118002001260240003c82609c00a7265d83b9633db32e46c05cdb8f6680480618205aaf5d23f2d67378bf88cf0c3b446bc17804604f0a414a4bde51f4, 0x70acd1c4b8cc6a59ccba415258d0588b1001002b10b100000a7265d83b961beb836f6e159a389718ccb91b01736e3d63a1d1182b03bad548298ab996714b17cd508c0010740137d706dedc2b34712e319972331866852967, 0x71facb1c9870642c4000029c90772c37d706dedc2b34712e3199723602e6cf508c0ce2c77104f35508c4316716e80d3dc6c31982c1508c0000099a3896f6e3059d110542dc003d79522cc0038410c2180041d004df5c1b7b, 0x3ac15fa618205afc8b24dea97858060000041e59a37bcf60338fb324340486188d780f06110ce6b4c044582609d3920ee5871385f91b9b812e3f6c6d93e64bc4674264f33db2b9ed0419c4a8b1304e93599187942300037d, 0x4486980b9be4622d8e08c186235e03c19c99760ee5871e42d1b1d60c41dc2bc49e986095eba4d665fc8c3ca1480a48e8570005548a08c0001e41304e0053932ec1dcb19ef8fb7b668cc80621a844d58090ce7c630fc608c, 0xda8dd5638a6151206ce598140c22ab5a11400033db1c19c00f93b326fae0dbdb8570ccd1c4e17812e3fca0b9f2fe67cd47ff3bb6f4c0bb60a0540a8008009845d80000be585c800946cf7776ef6002dc00002668def8fb32, 0xe3edee04b8fcf609b2c41d09c1e40602263822d0d35a19c231e0bc01862342bed8db27cc978b702a6095eba4d662808c74264f33de539e0ce030000029c99760ee58665c8d80b9b71e6095eba4d665fc8c029794d7cfa067, 0x1400000133471385d99723e3f026ab74fea219c352fcb321e40031674e19c00359004cd1c4e17602e6dbec091561ac4502656b2912c857000f9413026000e117d16504c001a5422d10054000029c8cd1c4e17665c8d80b9b, 0xb5d45260758182f43a8007ae9445e80002685454000004cd1c4e17e3f025c7e4fcd69b589375cd9ae5ac857e9e1e50c8a6000e5572802668e270bf1f812e3d1fe89d109b5896fcd26a780b66b6eb9b35cb590afd3c3ca19, 0xaae54bf802668e270bb7d706dedc2b8c665c8d80b9b812e3c5374264f33f7e1d68341a41087507420c11bb2e9056cb3c720ea000bfe71ca80099a389c2edf5c1b7b70accb91b01737c7e049d5313d345461043107023bb2, 0x1bf1b5e8217a001ca97f004cd1c4e17665c8d80b9b812e3c3ae9308629ba132799e2732e88d73c2922512fda4dc5aaeb90ea001f28a614c001ebc8514c001ca8020ea05a0e87d3ad9f03a80072a0083ac1d0da7583a800, 0x2fee3f35b75cd8cf0628c8e4e00fc9ab95d8cb885a36b903140064faccd44640c80000172d8c80005fc01332e46c05cd821ce2305a16e718a002000c1182001f433102f021e8a8478a29d19482182000510bdcf9a4d4f0be, 0xe46c05cdf1f45cdd8508150ea001f281502a001ebc8702a000014e4e3eded9a3326020300730702860972eb52ffa474ba0b72ae7447bc178030c0a8a00eba005f0430c4314eb0bdf263240600000be486480000410c0b4af, 0x6b3df7ad000c60001a86306a001f28ce19c0017d58519c001c790b46c160648006fae0d9a38917c1bb710c5000e13138be00000a7200c02c1d748b36665c8d80b9b88d969a86816c528f776ef3c28b44e81514000001332, 0x406f05e00c30861886286edc43260d0694507e338bb219c59c31bf047055c680fb1a33de806721950aa1c504852098718a90b616c000058ae3440033471385ebe2fe0cb91c2df191a00037137d706dedc2b3431b71ebe0b8, 0x6f6cd180f0713b71f6406273a30c6b80071e42d1b1451a60002d8a00180583a8029c8c05ce942d91ca84e8a9000280014e40180583ae9166ce919f37d706dedc2b34712e3199723602e6dc7a2de07b236e72073a23f7cb23, 0xcc0368000a0005390060160eba459b3a467cdedc7b346657cf9380347fe4fca0b9f2fbe5918bfcbe34c85a365ca35c6d22de07b22e3b9d0c430c6b800004ccb91b017362cf40d63f33e6a3ff9de4023e408da000030014e4, 0xd10e8770df00000999723602e6c0b3b2668f01e0b3ece2e270bb7d706dedc2b8c4987e0370ce0c7b88b3bf09ee8e280530ce432a154380d6bf2820dfaac09815da10c60018b41e1be0006de5569636c00005cc236c00005, 0x3063be15063000009beb836f6e159a38971859f713017368e1214601c60000137b7e037d9a3c0782cf9bec091c69655abf8870eac65504c860984d0df000009bdbf01beccb91b7d8136fc653f850741184598bbc79c71800, 0x71e3ec688632b68528d03a03a2b4420248e5d20b381d000e05c38ad000df5c1f1fea2e4413233a08074c701d000009c78fb665c8d80b9b902cd1e0b3e02d9c5beb836f6e15c4b8c76418c5f6e21be2b5210e3b97182ba0ca, 0xb635c500029c80300b075d22cd9d233471385d997236f6e3d80a378280ec34f2073a23f7cb23187c30316fc03b6717a647b558e80e80002ccf86d6541b60099a3c07839c60d41446ee270bb7d706dedc2b8c665c8d80b9b, 0x4d7f8ca00003001332e46c05cdf2011e210568008003984200003a35c5000c02c1d401332603bf0120c90880ef9008f08618c0033f67d95332c51db3a45a5b36caba319a83b00001412024000c06f025eda83e412000, 0x6020300b075668dec548c30c7b704e81d048f01e085b1af39348b3667cdf5c1b85712e31997237362122d2100dc328b98be5253d46d4706939506392710e36c6d800caba319a8db000df5c1b7b70acd1c4b8ca9e59ebe8da, 0x24f5a8b9d26c4ea4874800004c04060160eacd1bd8a918618f6e09d03a0902d8d714139348b366fae0dc2b89718cca2d2100dc328b988217da0549563946db10f29cdddbbc6fb0069238c003e51be37c002fab2437c00002, 0x3ffa02b533666a5cf3ce90c4649c492929c6e4ac51b447441ea38ee000665f3b3371406dcb3e80220da0abd1508585e74072f605e04406cb1a459f33f88d95191900db999db3edecd027515b35e539e461bc1780d656c2e8, 0x6c30e0317b02f0210339b45627640b3fc9edd9c501b82b01d208270768d96c5aa201c734136c6b7a07766ed60ecd8a2377d69ad755118a47491518ef000665f3c062f605dcb3e8810f45421610220d9e715f666e280dc15, 0xd8f9e5cc46d1decd4870ab9bee48d08ee000665f3c062f605dcb3e8810819cda2b13b2059fe4f6ecccdc501b0220da0abd1508585e73d806641c840efaee8dac103b2ce1fa368ef00042083833332ccde03c172cfa1f3811, 0x6c83bab367c67061dde5f01d20010819972cfa1f381106d01cf29e73fb8ee0317b02f021033d1508585cdb3371406dd69ff7b0ddd919007b7b719f33fca999db3edecd027515c818b1ca461bc1780ba0880ee434d650c081, 0x180583ae9166ce91c7b016928dba66826c4d6f40eecdda2081d0e911016c000051d23a4003841d23a4001997ce5ec0b8e9cacc8f3e64f66ed92128e9000665cb3e87ce0441b4073faccdc51ff0d85ec0bbd1508795380e9, 0x73636c7185bcbf9946b6d90e24bc220826a23b807be3de3bccb99bfa002f877ee2088001c44e81de001beb836f6e159a389718223711aab2c3a4b382a8d83b800388a523a4003889ca22000002668dec548c303a16c6bce4, 0x6f62a461863078074123c078235c504e40180583ae9171e1105e4d227ced82de5466b9e79dc7621771c0e80000b9a02d8000180583a802668dec548c30c7b700e824780f046b8a09c9a459b33e6fae0dc2b89718ccb91b01, 0xc60020003e07c00198bbe808ebdd29ff036fa00b8341d60f845e0f07c000316d50c4000060029c80772c6f80441558e0240880019930145a274598240000300137b6680583a8a015230c31edc15bc300e81d000cf801334, 0x88cd1bdc9c1861d446c1d6fae0dc2b89718ccb91b0173618ccb96714a13cd508414020b89af80c6001c2555140000060029c80772c6f8049088223346f72706187511b075beb8370ae25c6332dc4a485296707d8e17c713, 0x939be0508756e4f8c618ad0881883187d2168db3e71e01c60816bf213d379eb616f1952cb200c00000a7201d83a0338fb32cb08b9bb301142cd1bdc9c18618831ef815a1d7498b701da043180001800a7201dcb1be012422, 0x304af5d23f2d665fc8c35b148f2897ed16e3ae9aae85121a00938b48261100000ccf96ac07016004ccb91b017361524e337c9af5b3c19dd026637022d13b19f9501d00000b8fb7b71ecd1993019c80300ee5883b97517376, 0x71e8d885b7d0c793f3e338c7261c4f063000c5af809e00034f413656d868831800665c8d80b9b84fb5b6bb3e02d951a5ec710fc3ba50620000300b4270fb9f2d580e004e3d1b10b6f6cd32c65d938dc9e0bc01862378f077, 0xc7261c46063000df5c790b46c2784600071e1891b10b665c8d80b9b6fae0dbdb85e3ecd1ba863304c1f596b37499e88d8081168680b08c152f05e00c327c4612f08d0efc29260ad41e678318007113745680067211854800, 0x71ecc980c1409042d1b22d13a0926b1a26b7a0982e39e9922861f2a15a001ba8090c61832f17f67d9372c6697ac78856b5201d9bf92eb268018c0070b6ace985680071edd4048620c77cc9f848cd2abab3024236cd983682, 0x75ee940bf2989630c780ae57d6f85a00001805a1387dcf96ac07002dc1b7c31998d022b4003750c73912869167c05a23060010cd856ba40c6001bae7a665c8d80b9b15a337410d346ed2847f20d6e21056800668e270bb7b, 0x69a337718d727038e681bf35c56e3644c1dc28800085107b8c770000180099937d706dedc2b86668e25c616733d45c6da4a2ee6caa80e3000e226f8db000db9a0e7b1ae001aaed16f4dbb580cd000ce6000b416800198c04, 0x4bc2378f0440eeaf5f917f6b62b45123f7ac31c480440019f007002668dec0e8c3e3dacde03c157a460bfbf27480b4c108d0ee032d58166fae0dc2b32e46c05cda2d13a0905a0a2d0337a51caff0dbbb77e802899e09f6ba, 0x6fb024cec49782f00938b427c3367db35d36d8d10f4f1561ac4902656b29d2c826000017288cd000554908b40005b9add637e82b400002665c8d80b9b45a2740a8a2000009bdb8f66805a1387d2168db3e00e03af05e00c3, 0x6031beb836f6e14938b42443359ae9bd5ad8d9e699cb8d0c78ee209e6c8dcceb19a00006002664df5c1b7b70ae1a6dce934a3c40043af3e38c0006887443c6b800004c0492ec310eccb8733e0520319a389c2fc8dcdf1f, 0xd76098003a4e4fe505cf9724bb0c018022160319937d706dedc2b86e3f0259a4a3d0268b87799f351fc130541aef05e00c327dc7972f9df3c43471fa0f42336811d2a81382a39b204c00340925d86d4801334780f059f029, 0xe0a4c130002aa3546a800004cc856ca3d03c38d13a4216ded9a0541aef05e00c327dc7972f9e21a38fd07a16a4336810b424541878c5a19a00006002664df5c1b7b70ae1b8fc093a5502705473643340012504c5b9b0b5b, 0xe071b8b900011036b3ecd6033490a2dc02b6519a2acc00c3ae4f24b9e9d2727f282e7cbf99f351fc01301d87a0443b32e1d7cd9a3896f6e31beb83e46e6c0af0704db206699d892f05e00c31aa2d09f4fb8b41b9260be, 0x3f0342be3201a00002200cd2428b70075c9e009beb836f6e1599723602e6eb310b0db7cc0192567d9eb61e6b15b28f40f0e10e09854e3482e8a37104fb8ec82be59d1aa0980033471385d9b2f4748335468d5000c585c8cd, 0x798d2d2cca404c0019a3896f6e335ba930e15e7a6870000f94718e3000beac20e3001c7c6aa35aacf80160d7001d446a82b1aa001f28d51aa0017d3de1aa0003a8026fae0dbdb85665c8d80b9be0680d1406e18aecb7104f, 0xc9e030013326fae0dbdb8570ccd1c4b8ce46c05cdf1f812e3f49075145b80136dcdbe8de0c41a85709e12ed7dade959f6911919d1876716df9c99a8d002bc1c6b8e318a2f8b399037d1c84d070ea2e44041e3aac7134608a, 0x2ff9af2780e60eb9438375cd9ad4015662161b5ad80367812b38ee86842680000c004ccb91b01736dedbeb8f668ae5975c811426a8d04a1861505f44c094000aa94a17c0019caef1340018b5fe11400348e7a69e1c000044, 0x1a00980000e60eb9651cafd5438c0004404c050bfe6bc9e03983ae50e0dd7366b5304009beb8fd01a2257bf313506213fa56783233a30ece2085a16e8dce31594b521a026800316bf0340004004fe314004af7e611013014, 0x68426804680d10cf1a96e7134001beb8fd72d2f5fb5ddd03158a8d01340002264f0180099a389c2edf604b8f04c039838145cbad75117f1459ac38375d96268041254dac4b5cd66190d676b6713e6d0871ebf6bbba062b29, 0x4cd1c4e17665c8ee281a82e0680042b831e940137b812cd05d806dee30c6800000a01803000004e3d1b42767c11215c18f4a32338e6b668e270bb1a0bd93f3a00cdafb58f9a376161c03ab75d241cf3600e02838f5a821, 0x857063d2e7467c8dd9a389c2ec05cdb7d812150030d14ac97c3f5049481a879800018cdb490750059d199723602e6dbdb34011adf870871521b9298c30a867437000004df5c1b7b70a068c806e1e46ac370007095a879000, 0x71e3156bb15b8c1b800044c9e0300133471385dbdb8f04cc691b30b1f68de0a41885709f6bed6f4acf8f98c8ce817b35e71134cdb490a2dc1407393351a0b94377acd03a3251b4b2dda2862b151e630d29aebb8c09800002, 0x1100600271e8da1389a66da48516e0668e270bb1a857063d285ec9e34172fac0eacfb35e74dafb58f9c1446e3ed858266fae0dbdb85665c8d80b9b1da94de0bc027c1b8b74a3d0202387087152068c80881e46ac0d000, 0x168364791e61561afa8ab53c696653880100000028f21e4000ce4551e4000060026f70d61b2d9dad7819a0c30a8ccb91866083558f34fd1d02680037515b9ea51b36d021b800026018009bdb8f46db5f6b01a86b0d96c81a, 0x1b820000044c9e03001332e46c05cdb7b66830c2a080daf59836925d86cf8cee6b0ddb83658a20dc000013346f630c2a43686a0982264f018e270bb32e46c05cdf1f6fb0256ced6acc42c36925d86cf8cee6bd8a1bb3609a, 0x190942f41a8283b5e03c1c9edf5c1b85665c8c516920e60380a336d6a1c08c37016841d468dc1e613c9ccee1ea59d2602a1ec3dc003d71ec3d8003ac8e23d800381a543d400388a563cc003889b437000388a402d000155, 0xbc00b27e748288dd9a0ed780f05660806fae0dbdb85712e3199723602e6c688271efb80f513e0e03a46824c1aeb9444015f5811cd58f70000099a3896f6e301306e4bc8dc4030173634413c2767c1120c42bf4a32338e6b, 0xce90511bb341daf01e0acc100cc9beb836f6e15c337527c1c19b0d05cbeb0868e911136d26203321030440006ea009beb836f6e1599723602e6d9a389dc46ac748471ae054748000880983725e84ecfb3580c84b06215fa5, 0x780031beb836f6e15c4b8c665c8d80b9bdc413c5a28d1e64e47a82a02a3d914967b000540000c004df5c1a4c406642060d01b9b886800062c340680007038f0680001ee1101306e4bd09d9f66b0190960c42bf4a1780164f, 0x5b80980000596c0680000c004cc9beb836f6e15c333408993c1301a0dc3b52f080782f011bc1483106a15c2784be959f0c80bd9af38888dc028b4907301c0519b6b50e046010b701a00546e4e62184e47781500028801334, 0x9fa5fc44000004031bedfb66894855d566f6f0076c350a8ccb91b01737caa2b703b8e102f06999fa5fc44000004cc980a2d13bca8370000a805406002602e6ef9c14034d259f03c09009b496de01c38cd16826b611000005, 0xbc0002a002665c8d80b9b0ea50b4886e66c1c40419dd6e2880000271e0559a3c0088c8f7c80c6fa42d1b5fb0ea5083708801cc1c308880000080637dbf6cd1290abaacdede00ed86a1519972360222383dc7bc019820699, 0xc497864862000054060028310af6bed6f4a7cf7e3650c5a083880e0c40000a80c004cd1c4b7b718c05cdbc01da1521ac360882211bc1885709e12ed7dac34413fa53e6b642f365145a483980e028cdb5ae8258601b74a3a, 0x6b39c410e91685c8b688731088491083a111d3c2d31f0d76c439800026f9580b9b66481b84b3471385dbdb8c7ac0202d0231115f945088000c59e3088001a000137d70624840f532a6684cf8db0e60000280700e0000a802, 0x1e20cc9cd0216800002c58110001c78bc9a571c420001d01880a81a67c0f024414be6d272a25e004e3d1b10b018cd1c4e17665c8d80b9be3e039838141c6cdb416b5d12d6c8c3f37e9bb37680739e68b401440941d51685b, 0x736e3d9a0e81da18af9c14034d2485a364bccf81e0480e7a483aa2d13bc309ff4cd04d6db63f4dd9bb403e8128812812671d1231c7136e108220868b4a0c822a03b2133380dd084000030013326fae0dbdb8570d169084db, 0xe542640000271e05422323df2031bee9200c42d1b5fb00c0000137b1db0d40a43601cc1f5aac32feb94c1054018cd1c4b8c602e6d1bc25dafb58688271347cf74b65475a080300600005406002664df5c1b7b70ae1b91b01, 0x1920002200202a018a1054665c8e7da030cc1bb7cb7d706dedc2b34712e32049679ddb8813e8e33d51a6ca601642d064000004054a106e13415199723602e6c3811bd04675b6681168000073070c226800002664c0781f07, 0xcd09e12ed7dac28803000004cd02f0847820180a9421321d43709a6fae270b9e60d6ad59971f81219dc7844647be5bd8ed86c15006383e4642d1b5c7bc019a7d841407a6e7f0c8192cd7488702379e8a98810cc001c44cd, 0xc2e1afa905e56b0d9c6332e46e6c20ca70cc2112ca390fb9372a3d6431d2ba4023082000637b668e1c33d65569a2100000c004cd1c4e1781396348a566062303300062c1782f0007030802f00002a030013340bc211e0806, 0x2841b84c89ab8e3636b699bc05ff2e041d36d1da16910e19eb68e54430dd3a502110230420800018008030b871e0559a3c1088c8c7db7ddf37ec3a9420dc268f30ab4a4dec76c3513371c6c6992ffb5b8fc09ea278d80b89, 0xd36d0b68b7404229c39bb210800009a320e60002080271e0187d8b802a031beb3401cc1c39ae57801137cb23bf61d45a066000009c78061f62e00a80c665c8d80b9be3ededbeb34782798768441570d77cb23ea294afd875, 0x19056ceea14a35543a51b21dc340688490920019c849092001ebb7e1a2001c25701a00000137d706dedc2b34712e3199723602e6dd902f106338a996719000001332e46c05cdb7414e1cdd90c100003349002665c8d80b9b, 0xc3ec5c0156f6cd37cb230c50d8618d928571c4c8d80005fc066920ea008030b802ad1da10702379eb2a0086a9a0651caf6d9b8f410c1de6125b6b4027e124004a395fb8eb1802010154063326fae0dbdb8570dc8d80b9b, 0x18cc9beb836f6e15c308a328bfaa808cdc48e86688a001acc06692004e3c030fb170055be8bf693950294a3d0218f3cb53de6ae59708a0a40000a8bf6922b73cb531b3bcf410526b6fd0290006e8d03798d90001040138f, 0x6a612b7a84900001820ca3d5a4b4016810100540669218214b59b8f1f6cd1c4b7b718ccb91e540c79e5a991ede6229251dde5a3386408c514bf8568d95248fc2900062c3646c8007038f46c80071149c56800004e3c7d8b8, 0x32a04625600200002801002001b1e9b66ad1f2681803000006066d241d55eba42fe1c33d65469818c0000271e0187d8b802a031bdb34d25a64bfe5ccae21024eb31b17cc223491879504074cd04d6db63617e9a3403852, 0x66812431801be60682234967c30f2a03ce98d334167a60c0602d8010001982486302a008310d300200400002813c7d9a0411d094855f4f3c8c05beb89c2e1aba9066092245bd8c3018d8f4de920ea0185c39b168061827b3, 0x1561ab4cdc7e9fd48201e46092a0462560020003300cd241d400e917499619f00271e0187d8b802aded9a5f3089b701e349186203a66826b6db1833f300efd34085b0940919ae711c5a6c29007000030336920ea0540137b, 0xa8c05cdb32e461f5eb19d74c271d982114e1cca3c4c00c00006066d240060a6d71b00040000c0cda483a841004e3c030fb1700559a389c2ec05cdf1f6f6df604801cb1a4403ef96461886c4351863a34d9424a4d1d9a899, 0xbf7270a106e13415180b9b665c8c3ee4d7ac67740ca3cb0ecdd334795faa84e0210aa266e3de08992083f922103c2a24a4c3cb07003800002058013346f60540d06218709c85b8f6460311b37ddf37ee4e64dcb05083709a, 0x2c068310c384e42dc7b230188d9beef9bf7270a106e13415180b9b665c8c3ee4d7ac67740ca3cb0ecdd334795faa84e0210aa2643f922e15125261e583806000002668dec0a80102c068310c384e42dc7b230188d9beef9, 0x71ec8c062366fbbe6fdc9cc9af58a106e13415180b9b665c8ccee81947961d9ba668f2bf555630aacf7410d305b37bc3616a96593c609c042266e3de0706e15c4b8c00e0bc418189f93c08e16718801c00002668dec0a801, 0x6f6e15c3723602e6dc7b3402a0040b4270fa0684e10b46dbe591862bf630e4e054285934370997ac26ae399d0aba06b1b3d581a086982d9bde18030072b67768d571aa06c80080000205a1387d004cd1bd8150341886190b, 0x67c0f000e65cbe03001301737c7dc7b34d25b78038e366cd8f3d666010d332a6bf6a39d1873576ce03f78ec06dfb445381528ef05e0057e9e1e50c818000015da815000e574969166c01c003950ea0180000c004cc9beb83, 0x66da484a0a20e230f87087df80e82200000205b2d33e004df5c1b7b70acd1c4b8c665c8d80b9b71e0f0030480302741202611030c5e4d2e18ed81d840e8c104b383a42210ecb02708000002f4908200002f450800000b006, 0xb6c9641646105800000b3e02d99422363cb597db680f01800999723602e6dbdb8f669bf33a30e18667424a2d1342504267a74c12800316801cb8248000020301ce7ad36cd81c800002cf80b665cb40300137b668cc980e91, 0x737c7dbeb63ccc0b22d5e05aa841105c7ea2174cd3181571c2cc752ea66142180002c0059f6656c799a2880271f96991b3471385dbeb836f6e15c6332e46c05cdf1f81210c2e8271235eece596ea29317e16746b5595a85e, 0x6e7a4b7880e60e0535ab42de629c0a947187bf05ee82dc2d940a80000205b2d002081be59f6656f6e3d9a0446c60e40434cca9bf33a30e09430c218491c02642900000205b2d65f0d2009c7b2367d9959a389c2eccb91b01, 0x281cf5aef36841980000c005c7d9922e4508ab49062de20398381467c1cf5a80fde6d0831800e3ecc82905b468188000527c616c00005cde1480065acbe2702000000203001301736ded9a33e02d96b2f8406da03c29075, 0x40769313805183eb5042b9406002665c8d80b9bcba1f5df922d011247208b0fe001beb836f6e159a389719340b3d1752c7e06d07d001c7e049dd3be148380000020300133267c05b2d65f0eadcdb6e92de203c07307, 0x4513e48e4fbbc030845000da5b9dae8800000083306260e6090380101da4c4e38f646050bfeb542856c31b3471385d99723e3edf580b42da41fc523704667ce09f516ca20035682f6fd4ad0b0e18cbced287f000d2fdc880, 0xfe0000a17f0ff9703300101da4c4e307d300083151a2b61c031b32e46dedb19f383ad94450a2d05bf21ac36170b645c00000200ab7ee23198ac5a1f8af62e000001004e3e69320a23830fc0b4001780610a200056d0a51a, 0xfc2e2f58a20c600009be51002e0003d7100200007a210087e12e6383ae6d0333f90e200007a293d085cda069022000006600203001332d24039838141c7a4d72eb52fe270108730ff973728801703b365b71cbad7b3c680, 0x628e78004cd1c4e176fae0dbdb85718ccb91b01737c7e04b8f894174408271953b8b3cd01695ecfc0d5c1878eab030a082af7a1024a40c000001004cc9808630cc1c03115b4294683f875142dda56af8d2603b408b7, 0x473b4b3cd0a822346193b17da4ad5ef5de8c1c0a342d6a1fc0044a8924703300001909400c51004df5c1b7b70acd1c4b8c665c8d80b9b1840c08e44910208c534ed2cf342a088d1864ec5f692b57bd77a307028d0b5a830, 0x718ccb91b01737c7c39a340617803f88104f1248e4ee2cf342a08a61382fb2d0c311a0c00067801800999723602e6d9a6f5de9c968019d277b2f5cb4d14c0000080c004df5c1b7b70acd1c4b8c665c8d80b9b14d1283311c, 0x6fae0dbdb85668e25c60c3a0023668167a94298fc0b4000e130a8a6000030013326fae0dbdb8570db8920d500fe0033c001004cd04e03fcb4076553c17804f80e8000041891451a2b61c006425003145beb836f6e159a389, 0x3b97c06425cf0cd1c4e17665c8d80b9b6fbbd77a7251684e5290ab0d5558f37522062e0fc0d51b32042e8b400000980b9b665c8cce801668e25bdb8c17144411942893ae4920b80000040138fa22c8ebdd793342e000002, 0x397c06425004ccb91b017364889c44913422c42881d25a0640c0dac6cf44c1b21a22e000001c9b9600ee5f01909401332e46c05cd87d1684889c44913422c40883d25a0640c0dac6cf44c1b21a22d0000020fa00726e58, 0xc2edf5c1b7b70ae3199723602e6f26e588a3094380622b68528d2281140c00e8a20fe2d3580b817c17440c492393b8b3c4105e1946c830000009beb836f6e159a389718ccb91b0173619a2508504647220ced2ce2f8006b0, 0x6699372c0700c514612e782b68528d08a1440772f84ab57a4e67c3586c30d7219dd97ae5a684a00000999723602e6f838a99022042500000200999723602e6c1801608914421a03094107a51e583810c000010180099a389, 0x600b0000300940c0000630020300133471385d99723e3ededbec0971ec0421a7b094cf80b044cb59961282c64733db1ad54410d61b666ea22ac35091e9fd48f22fcb42b9022cc00580013d86300203001332e46c05cdb7b, 0x736dedc7b341ac2741202611030c5e4d2e18ed81d8410742a10a6f17c60980041400200999723602e6f8f81a0e01881804ecb5a4cada14a34285174ad5f003851481d021f85b8430000173483000000401063059be72d016, 0x45a27625b34712dedc66e42711304182f5f08468182c04e0e8003e5a2c0b0000010180099902c086cf80b03ccbf99403026d25b7803b366c79e9a66546a2d5c07ef16de1cf688260000b02181600ccf81e04800396801301, 0x1d9b4b65e786e3974208000020542002601800999723602e6f499ea01d6ad1689d049a0625ca395ecf45beefdddc68ca83a076e934001dcba291aeeccda2dc41d00000aa6c1d8000047a812001d2603b40ca3665c8d80b9b, 0x6d7a00209f314810f2e99d1c810400002668dec61ccf138031bb692028004205ab60fad41097fd31027a13326fae0dc2b86e46c05cdf1fdac2932e8521c822d0d352892470914fc8b57816ace9a706f8218006ec2700080c, 0x7673b41092210713025000018051d30450007960e0430000541d01a0860e80000102a1001300c004ccb91b01736dedc7b346ed6ac20e82df99d1870c309267421800018ddb490142fe004205ab60eb9401332e46c05cdb65, 0x9f716af02d587f71c2e8630000541d030005be44e00ccb109400c51c9a0999a389a2a9302184a09d16af02d5a7012800002665c8d80b9b8924719a3896f6e30334ee04e1380000c004cd1c4b7b718ccb91b0173622c11845, 0x2054205ab01c0e818002665c8d80b9b0949ef83c4b0c60000138f02a0e818323df20072c451c9acd1c4e176fae0dbdb85718ccb91b01736128b38c940618c8e0c49f216ba6e1009400006425004cd1c4e17665c8d80b9b]
private def c_0_8 : List Nat := [0x712dedc6332e46c05cd9e53ce847a6e10a6d204cd24c04f5ec3800001c00859e819472bc0a83acb19342280c766d1f55001080099beb836f6e159a389718ccb91b017371304182f0e832a781e53ce59e2fcae4ba1940000c, 0x7ca1cc398007af280398000180040a840b560099a37b187c31e03c101c0e8186f913996212c51c9ae25c6332e46c05cd8b308ba05d99189472bc10b47d541949107089208e7687350c1c000381a3a1cc0000271ec8f7cb34, 0x71e0c19189c01996212c51c9acc9beb8370ae19c4b8ce46c05cd87389820c5382f89216e7811c2cf3f107c5a37d3a439800cf000628802668e270bb7b718ccb91b01737c7c91139893b401187e0b420ebc8731aa88039800, 0x3cbd350d610839a042d5631305883e870000f5c3e87d000eb23c07d00000800815080cd1bd8c311af01e089c0740c01337d706e15c4b8c665c8c39eb0debbd0291480fa5dcdf4f0e1a59c39800004004203346f630c46bc0, 0x9c22c11e81ac689d510df0860000642500314401332e46c05cdc492381cc2745abc18d02700001909401332e47c7e049d84833b8398000040541d030668dec060010816aca10c3df9c30076f9c9ae270bf1f664c0438073, 0x6fae0dbdb85668e25c640901d6ac3194208630c2708de19508c3870086002003847041c0003656d9aa0270000180040a840b560381d030005be72c64d6fae0dbdb85668e25c63326025086188de19bf038203e1a59c53043, 0xe60000665884a00628830004df5c1b7b70acd1c4b8c0e18e87501e5f3c85498cd2a466af02d5b4b8d038000060df5c1b7b70b70ce823a5f3c870396c499c356d99e0e0000aa9370c60000138f02a0e818323df20042000c, 0xc2ededc6332e46c05cdf1fd2413b40942116869ad0241871243088d2381c084056c747425a5340cc931018270bb5ec2b000002030013326fae0dbdb8570ccd1c4b8c1d41580f3f05f2a4c399521611696ad470ac001c0d21, 0x860544e001075962288300800980137d706dedc2b34712e3199723602e6db2b3d0c6fd02b30702826b5a8212711304182f9e059d450c49f04710e4fc0ac00000815080cf42180271e0e818323df20332c4258a39359a389, 0x11686809352892f05e005b244460a23289e01cd45043000e069687300000999723602e6d1689d8961c0000026f6e3d9a6fcce8c39ad0c30921b8370000860541d64d060009bdb8f66815b416fcce8c39ad0c30925082b000, 0x602e6dbdb3408733e1ac36186b90ce84a28426421800d97ae5a684a00010c0a89c0759372c678060004200260180099a3896f6e3199723602e6f8f856094c1c0a0e313460972eb50421bb41365dd9bb5fa1a20e1b2da6eb9, 0x18620c17a80e3694e3ee09422a4c1601d0000300081508010f49dab01c0eb26e58cf00c001332e46c05cdb7b6689ef83c4b16607470045d02ecde0198042377701380ca2e85abf70ac0000a83ac9b9633c03001800999723, 0x10c0a83ac9b9633c00108000b8fb346640750d0126b4f05e04aa27c074000150759372c01d0ac03000840087a4ed580ecf114418026004cd1c4b7b718ccb91b01736e3c22e8176666010ee09544e04ea2d8cec3a26065, 0xbe0c68130007cc1db49376662ef9c5be8143011c80178108bb7c00984a0d075baf09606e08bd1508f14fe4150d8140b097f68f9d74db9b40cd8c736570ba24813b75be0e64600b94e09c9d38317bce600fd9497300d2381f, 0x8107f20ab8b0d858428ef845c285bb01fd32d8f4d8260d61edf23dc80ac62f8270483653660b94905cc83c6503e001f36927d0cc40b8341d7011d7bbe72012c0dc117161b0284087a2a10b0b99180e9c18b9880624538b93, 0x180e9c18a0e80769d38b09be0098003e6d32d8f4db4c7d0cc40b8341d7011d7bbe72012c0dc117161b1e8a840d62ac3dbe480ac6141df0960998130007cce903b69284afa1988170683ae023af77ce402581b822f45423c5, 0xb50c240f8007ccd1f4db4d7d0cc40b8341d7011d7bbe72012c0dc117161b0284087a2a11cc8c074e791cc3190f57c258a66058001f33e866205c1a0eb808ebddf39009606e08b8b0d8142043d15085874cb63699a6c13399, 0x72012c0dc117168d82eb18155970330ae1e129d3969b685b47692ef504cbae002c000f983b3e866205c1a0eb808ebddf39009606e08b8b0d8142043d1508c153081fc9a8684582668fa6da682c0d62ae02ba77309c906df0, 0x72012c0dc113f9055c586c2c2144358ab7c8f7202ba72ca0b2f82414e42e74d82f1e11248e4ee2cea1aae6a14062757f82f0015cecfa8705e001f33e866205c1a076d24024bfe7557cf45423c5810819cdc251d7011d7bbe, 0xd240273ab9b02e0d2043c540c11b34c251d7011d7b9009606cfe4152c2146f82414e22e6cf0f08924727716750d57350a0313abfc328007ccfa1988170681db490092ff9d55f39b810f45423c540c11b34c251d7011d7bbe, 0xc7d08804c250683add784b037044360507a2a11e29fc2c25ff3ab9b40c010930c3782f015f02f732301d38310cac251b05d6321985569b15c3c2ccb4ccb8d0b68ed25dea09975c005e001f33d1508cc5df38b0d900df4076, 0x4cc9c45cc030201a9ee3a7960e641002f000f9b4cb4cd65095f433102e0d075c0475eef9c804b037045e8a8478b020b08512bee2c36309318c62019e34e369ea3833062001f3076d24d69f433102f02202390434ef9c588b, 0xd8584288100d4f720296547a2e4b8027526904334a70511807834c5b059f284a41555c93430cbc60a0003e6662ef9c5be811605e044047208683b4250683add784b037044360507a2a11e29fc05fa65b1b4cd360c6f8241, 0x40c119f6e6984a3ae023af77ce402581b3f9055c586c2c21441441e8068f0b28b92e009d20c602cf8552382b4991a4140007ccfa1988170681db49009ceaaf9e8a8478b0210339b84a3ae023af77ce402581b8227f20ab8b, 0x1541987802b0201aa029650580a0003e684acc40ba367d00d075c0475eef9c804b0370458497f7161b1e8a84806f90f1b19b32d332e25c685b47692ef65d700158007ccfa1988170681db490092ff9d55f39b810f45423c5, 0xd8f45423c57269cef83bcd645ff3ab9b40d204158007cc07c3b692013095f433102e0d075c0475eef9c804b037045c586c7a2a11e2c083f8d690d4221178f817bbcd65accbfe75736818021264ae30de0bc057c0a11b05d, 0x7cccc5df38b0d9097495cd17202729376accfa00b8341d7011d7b9009606de8a8478b020fe4154e6d26f83bc305ac94317fcea81b95cabae6f05e06c6d8e3c093bae05800212e92b9acc5df38b7d02860239002f02117009, 0x2c214475bbe72012c0dbc58107f20ae7adf08b9bb5942e6e2c50809ceae6d034abd105a94301eae604232a57477185f818305e00198bbe7161b0283e802e0d075c08808e41e8a8450199dbaa7cd9900c49010732e9c08000, 0x4f8c960182c000e0447827a420ac003e603e1db4900984afa1988170683ae023af77ce402581b7a2a11e2c083f9055c586c05194b3d6806ecdaab35cd05609c5c82c05e5ff4ceab6bc0a0003e67d0cc40b834808ebde8a84, 0xb9bcadb50e6acc30df98275ecafbc359cae659d4302b9840b2309912e6fc2ca0b65b16f8158007a2a11e2be866205e0467540d6720202cccea0190277b2978d3982c000cc5df40475ee94ff86c7d005c1a0eb037045e8a84, 0xb7e4f991ee0058001f433102e0d075c0475ef4542161ab855cc8598058001f33d1508f15f433102f0203b69201261f5917fcea819cdc28305011d78f484a0d075bbe72012c0d9fc82a58428b8bca59eb404dedf08b850b76, 0x7d0cc40b8341d7011d7bbe72012c0dbd1508f16041fc82a58428d732cf57101990b380bc003e60139a5f433102e0d2040461d7011d7bbe72012c0dc117a2a11e29fc82a58428b8b6121747306615c0b0b399ec2a931404dd, 0x808ebddf39009606de8a8478b020fe4152c2145c5e9201207c141871e860b5917fceae6d0302b43508845bed00849a558465ec30de0bc0cd2af81602f2e009d208e60cc2ba3016733d855262809bb6fc9f323dc0010003e6, 0x6fae0dbdb85718ccb91b01737c7c0a8400740c326e588a30973c043d2603ad585603a1c370198d0222d0d35a0091262d5e05aa4731a0b31af454499675263261f9900bb82c04800800010020007cc1da12be866205c1a0eb, 0xa3941400000397c6b0846a3bc80f8000130882297fcf0f580080c6ea0540ee5f081995a8b576c603f78b6f109b444d0c10dc0600e80002add40b198061a043709a03a00000e5ad266600768102a0000080c004cd1c4e17, 0x7acc3b3a422002031beb836f6cd33c0452fe07425070091be370677d6dbe591efc134d361ac36187a05d9ac313358e51caf6d8d1ee2eefddcba80f81607fb48142ce6aa0acb11be1a00740037d706dedc28c9ace67815800, 0x4e3deb422ce8c380e82bcb41019f66500f9dc14307d221c44a00700000415840cb407404bd60181c03700700e0000e80271e025eb30ece90880080c02d9601407072b6ac37693056001c7ef83d4e5424828000009c7809, 0xdeee3dc4e1760b50814446c9a0adbeb8370ae32e1e4416a32ee88a03ce8f8b3e8407c0b000301e9bc4b4202b000e3c5e4d2e1970c140000120300381d0e1a48073075cba2003800019adf3b9ea6ecc1f4901d0000240080c, 0x1fbb29af8de64d0a8178006f6cd2338fd7803747f42905e00204e885ca2ecc13346f719c61ef771ee270bb05a840a22364d056df5c1b857180b38d8fdb9f918f3a3e197a101f0a02ce0b000409d10b945d982668dee338c3, 0xb319181f043882119452a606a1201600062c120240007038fc24000874bdc230007cb6399937645cea4218007113141d0000b6cc9beb836f6e15c3334712e30b39a0c713b11f10c94c0c40000266919de080171385dbd82f, 0x9a5c31db02f00001c048010180099a389c2edf5c1b7b70ae3199723602e6e04b8f3059fb444a3268b945db0501da4b40a2d8cef05e00c3a85bdc63ec605196a2308dc9a0ec711386dc16c1582c05e0c41d0c431232cb61ae, 0x602275c4e176fae0f91b8f60abd9fc987d00fc8484af18fa073a30e4a76f41882e2680d4501e52d8be2cc03e994118003326fae0dbdb8570c678d04e006a001c78c5652ba6e30310000040138fc9a0e59f016ccb968320bc, 0xc700451f011000f5c08811000e59f43e70220da03bbc5854c8088000180099937d706dedc2b8631232cb61aab8253ea3a6209200002c2d090000013346f601c0602c60fa4a338c30120bc3a88d02c005bb693780f059922d, 0x18f2bd87253d020a09a035140794b62f807d815430110000b940ae9c8a0a000009f585a406307d2401c008025a00a33e0c7cb405846e4d1201200882bd0328d9eebe022000012d060edf5c1b7b70acd1c4b8c092280b399e, 0x95f9d18725307e0c41082e270db89a0351406b8d54d01e22901f01100047497c13d98dd41f0002aa33c140000580099a007018c1f49467782f01bd8c302202400b89718df5c1c0971edd83ae9302c2371c8b2176fc848680, 0x668e25c619e30636df81752b27451dcf407c00002cd305c001c78bc9a5c31db02c00001c04801018009beb836f6e3d9a02c60fa4a33bc178030c17b760eba4c0b08d08c046a102805b0ad5eba47e5acc484de2ffa0063f86, 0x8c000013341daf05e0009022f5929e7471ec3a11681ac60c651eefddc5133f4af6640334922d602274038016fae0f91b9b8121001703f11ba4f720284ba2ec9c36eb7a16c1f52e3ca6ba3ecd0882214140006fae0dbdb85, 0xe3f5081402d85611a6f2f6f0d6f424ccac025b14b5449e145ccf1a542d1063e8850500000138f7acc3b3a37d84411b40ca3cfd58c06692664e0dbdb8570dc8ecc6403ca84024544b386218a6480920019cae00900018b5ed, 0x94f3a38f61c0c77767e668e270bb7b5a173d82848ba19201682d001000f782d00001c04811845a06518027ac94f3a38f61d58c18801019a481665a02c0ff7213811ba4f3f33245ac044eb7d706dedc2b86e46e6d9a389, 0x2c009c78097acc3b3a37d706ccb91b017370252e8bbb7a0fa971e535d1f66844110a0f8004756683b5e0bc04a79d1c7b0e063bbf77144cfda05c4b7b7190278d8fd7e00b52e8bb4776f57b03e0914b8b602d000c59de848, 0x7ac01c0080205003b4982edf80b00c0180000099a0ed780f04048117ac94dc7b0ece908803801018cc980e92d0227516d639472bc18e7eddfbb8a202ccb5a4c0b08d07fb909c36e0511d42d82d07cb437baf685612414000, 0x70ae1a764e93660240000c004ded9a00900e0473b81d60ef5a11692df1b700c142df830c03800dc1b7c0a81800001c04801018009bdb7d71ecd008bd68459d18701818719f4900ed262f2690280220018b5f605000004811, 0x3a00003803be600406002668e25bdb8c602e6f8fb3201cc1c0a0e3d27ad74c17f17e0851fe5f02c0883912511686809352d043c9e0bc06ca470916ecddafd0a20092ee1cc08a9d012001c0d2c02200006002664df5c1b7b, 0x37c0740000100e2ff2f816c9a495eb6588a20099a301736154458f22380321288dbe6cc9beb836f6e15c3389c2e0122d5e05aa0a02c25d0bb51e1f99e058001beb836f6e159a3897197822d52fb9659d400a6050000aa8e1, 0xc9b9602ae781168689f01d30418750ea0c7261c1334703a0020002604c0000080717f97c0b64dcb19e092802668dec6188d03af01e0803be6df5c182cd04d959e863dd9bb5fa195052d65a668dd35b408c1396a80d66870d, 0x8b57816aa1210e67492e349f22a4958c323835c46d151260a0b3a385263261fbf03201730581800001c01332e46c05cdb3403bb836f818638675e0bc027c074006f813401c0080c005c7dc7b34664c04a10bf782f032f816, 0x8a24705fe5f02d7cc016f90060319937d706dedc2b86e4a661a9122344d97410048b57816ace9a706f81680003bbe04d007be6004060026fae0dbdb85668e25c6332e46c05cdf1fcb5a4f706c9dbe0600b337008c7326c25, 0x9dbb376995052d65a668dd35b401091868e48da90f1651b880881100001f7c09a0300045fe5f02d963269250ab71211002e3ecc90d012cf0cd180b9b1163cb918a905adec6180c71e0b0c16a1d418e4c382668e09800001, 0x4397c0b0220e449445a1a024d4b410f2782f01b284123848b766ed7e8570a24ec9d26cc0880000e00ef980101800980b9be3ecd1996f81340740c0bfcbe05b26e5824a1561108b43404a288f2782f008e0260c3a09b2b3d, 0x4405b2d65f17e044000070a80099a7b32240240000100e02411016cb597c5f80700003004e9202201c010558440900480000f7cc0080c004cc9beb836f6e15c3301737c7d9a011d24039838141c626b49eb5d319dcbf8bf, 0x21a0636e22d0480bc326746a294c07be3de7bc6800f109e6aa830af03a000013346f601c2a0c3df8d97410180000059f016ccb96b3d03966c1c40a00000205b2d011004cd1bd8070a830c0637672ba480733617ba0009000, 0x2800000811004cd1bd8070a830c0640967c05b32812cf40e40a3366c7a49d201d177bdc32024089b700900002c00406012cf4cdb490d67480099a0070a8f059f6657800e4979f302996b2f869022dec61b7d706e15992e5, 0x520000964d018004205ab6ec025b90a4043b3368b7104c0000964d018004205abdf00380a00203a08740824042003636c7696084004a367bbbf7735d03a000010070020482021d71eb1d9a37b0a830c46811ce8c3929dbd, 0x80875c7ac7668dec2a0c311b93408b7d706e15c4b8c665c8f8fde05aa84110877a5fa13a7be033459c12d7204a0000964d0122932e8016ecdd766002e3ecc91730114201dc784058ecd1c4e17e4740eeb892b3955992d9e, 0xa0605003a1d71eb1c04b3471385dbeb836f6e15c67237371442e827ae76728896732004230810000014080100010000801000004b2680c002102d5b760280260a03c6ebaeb6602114997414c5a04a0500001400401c00812, 0x240301365d84a040088100000462d0110000500964d005c7d9900c002102d5a2e602285bb00771eb1d9a37b0a830c4681171385f91de05aa8403b99a1596602e990d0e044000020259378fb32018004205ab45cdd9808a1, 0xcbe2fc08009004cd1bd8070a830db6efc03003f2a5637e7b85aa0120000099a37b00e1506180171e1000d08d58e8777cb2399f6fc08800004cd1bd8070a830c00b89c2f025c781208193446810d2606993f4299ee7808000, 0xce8c39a8b5701fbc40c691698d8c22e66d38211a10e3da3afc60ede6cfb002bf4f0f2864030000040400881601000404e65018cd83889403000000e9302205809006013994086546b2d332ae8dd22cd40a000003a4c08816, 0x11a01807692020ccb91b01737c7c0208b434b545482801e0000600601da480800900200b2d65fcca0203a81817e1c748b4c08b9500f8080000400480266801c2a3c07820040671f71fa4c08816cbf994040bf0240181e014, 0x401c0421d71eb1d9a37b0a830c4681071385e04a6d62449529dbd00e0000401602200803a1d71eb1d9a37b0a830c468100039633c00f0aa0565567461c94ede80f00003004016cb109400c5106000803a1d668dec2a0c3, 0xcbc03000001cb202400006cba02000006cb001c0000267c018000010c0008000020180040481000c03b4900802c04407ef800ef58126819472bf8d012cba2900eeccda2dc40080000e03c0401602204000e78954dd409000, 0x280e88b04800008021f70084000022d00840000a03a2840f800014c040e800021a8c0c00002a61c0b000014e3c0a8000158e40a00000202805000021ac809000021a90088000045fc0800001001c0480c6e403c00001, 0x6fa0f00000ac640e4000306200d40000a0601681880005e02b0b8300000281738905e0000533405c0001282645c0b4000010580b000005ca60b00002404e0a014800015a101400004a0990d02700002b8f82600002999025, 0x3e0480b0148267a86583106a0e41403e09479c25c0c0980c40000a098130004000981300003064c12c000440925cc25000082114053850920001e00a7061140004105e029c6044000029bd8410000281e01dea40f80000a, 0x2aab05c0000282f05b0000f0052b50b4000057510ae000183300ac000050890aa00005048090000050430860000503ca081500004b4d614000026096754270000150242580007802823046000dd40880e0300a41602d, 0xdd40880e0240500b021062121ad0460220000a8306241200000a0969b4188006ea0440701803e0480b014826d67dc8213d40a41603108c1382823e05053c2a0430901542b04a0ae1682d85c0ba0823282100012d3e85d, 0x46a17c0004b4f81780000a0ba1740031685e1740000a12a16c000440540a80000a06017c2a80001427c27000021a2824000062121ad04e01c0480a01608c0c4000210021382700000a25c270000020281082100001466021, 0xaa15400005cd41540000a2561380003101cd642402904904c270200ae0a82e05a0aa0a8000300141ac2a8000969b01500001c0480b0148261542702a0b615c2e85e0be170300610400800000a7c01840001096018000026, 0xb417c1903e0c00440003064a1800003c0140c819000060c442f8000639f007011d74d64240290aa09c12012028f582705a4061741c94f0bc178000440925b42f000078172a485d00012412b860b80001304b3b616800001, 0x10c17c0001d10e17800025e1c164000010420f81f00000a88c1f0000021641d800014040190320010021d8320000072702a0000181d829000018110220007a808831cf9ae80735902504c2401402c09013829d4a0a82705e, 0xc20002082e1861040004186c1800004186a17c00021015d302d00004266827000cf8038090160280a4038110447a8040090aa0a8190180760fb6c5196ead7c2c85ed4a17c2d85a5001383002047c0800000a1261800000a, 0xdaa1680000e0240882d05f0c010430864084108000250880281781d08a018248260841080040067210821000808196038ebc9add850a2e3d519d52c1de2c7c821453084000340e70ca000051d30c8000008610c200002ca1, 0x180b40f84ecf8038091ea0500e7a684a084168320650cc0e40000ae3c1980000100c028328650000178b86500002832064000f9409e93cb45f1993014562743223710023f31c2567f074320007cab5520d070c800005021, 0x1c0480b014a84198340690d61b70306e20e1302600003a2083700001540c368000429883580004290434800042b5434000014198330007afc703300000c084368640000042504a0000173804a0000200381104432c10372, 0xc81682605f0c019430acd05790b408480dada9b303dd7a1c0118d20e20e839023000110249670e40000504500c0e81d000014018178710e2001c45100e200022023046000172520e00000501558e1b40000a0560ac0005a, 0x19f0070110447a81f0420980adb36810840033e00e00e044111ea01032c1037201808c1f0420980adb3681046000010397dc130000010720e400005cec0e40003900e04411008196081b904a6180301681f09d9f0071ea, 0x6cc79d1f04cdd61c4398280861d43b05f0821941e87959a1c03d0d20f61f41e8000140bc5687d0000854e07b00002b1587a0000283c879000554a3079000111530760000283a875000ce5fd8750000284707300002940871, 0x5a0002498905600011e7c01c0480b01400e0441100803e0b5b900c0841681e82b0cb50ae09e747c1aca7866a6610c0f8000426302180001001db900c05a07c2105a09408f3e00e0240a758016028044111ead021202336a, 0x12044f503b07d465a904a046080158222d853c0c370da0dd7660550915082f8600cab642400002208816dc10841ac245330981200001d015b50260000140860f8480000180504208400200416084000249af07a000109aa, 0x941202aacdade16aa10660e000a9992f0d20e43887203e0001780601508c38800002028034cb0720000103905c4480100005cf003800005cf04330000143b42d000042b202a8000119f007012053ac00f82a00e0500b032, 0x32e1d4000215241cc0000ad5e1200001d015c481e8000159d01d80002ac3815800015bdc118000026901000000e044111ea0119f0070120520500b6b004607c0482a0640601d8206eadc01f02b2d80b7666d0a3253da903d, 0x878183d28d0fe000056e2100002b7d332ee1a43d07f0000181f83f00001c0882203e0ac1069301c0480b03b0281181e8550461042405f0c01843216c0e61d43907b07517c3e87e0000290e87d0001100e07b0000280302f, 0xfe0000300a0c418800055d26038090160281083f84a0f82043b0800d34cc210000f41d8410834f61d80000a10620c002fac5220c0000aa222080000a1022040033959e2040000100c1f03e00000a1f03e0000aab343f880, 0xe2d00d4919a3fac96bc80d000fa198817069011d7bd1508584288eb06cef9d281b82a59e0314e80ed015fecfb994e45715b2ee6527857527060e77bf048c21400049a9e2100004937e20c000490885e04100000c028228a5, 0x10000680d000f453f33102e8dd1b693cb4631d533ecba9e4bfeb2f66037399ea77d011d7ba5036eb4ed9ff0d8fa01a0eb8220da0ac0750858428ac286b0d861abcab459f09885ce0dc9bd67b72ba8f67b565009f1a96c3, 0x761180403fd607a82507c0c4dc8a388101a2000d87601a0002484f0360000381f041a4c070120280581901104408c2f8600c20201feb03d4192b787f10420c420720f41767806901a06c068000141dc0d8000020280680d, 0xabd340f82b041a4c0701202c0ec0a0460461042405f0c01840403fd607a832042c7403566834ade1fcbb95b3282103907aaea1cc36ced01a0004001b0875dc3d28d068000038110441540f820d260380901404610415816, 0x22000078070220880f820d260380901402c08c2f86001a1941a04c06c0c8216d85b20340004b020028210420010021304200002af5836000086f003400007c1069301c048038110440ac07f4d0fc034a780d00001c08822, 0x6cba08268000020542684d0000142684d000004cd8510000180d01a0000042984f0000434d0480000801f68207c000086b40840000380d03e0c9bb00e06c0d80000a0202c41b0000600559383200012c0574203e0000309c, 0xf01b40003c0140043c078000c5af387800001820040000190360760ee0001281de8e1d80001d0f01b00002571a1900001d146188000010ba1740000539217400010d1616c0000701a07c1937601c16c298000a206b3e84d, 0x44d582db596a81742006d08409c12003023ac02787603c1bc3c07a0f84883e8720721f84001b0866e40f0000b80066887e0000068c07d0001114b87c0000b87907a0000297c8780001100f01e00001c0681f064dd83687d, 0xd6007c190660e04bc0f06f40f8e8e82040701ea7e2032453e417063006000050630c60001707c05c000ce45d0f800010cb40f40000503807000024d400de0000684d0a603c1f0480cc01dbb02a638d2b6c87025e06828808, 0x8002a80f00000e035bb02a09e06804051044c701235609a14c2de826a8d65b285d0c400f8807905c00c0000701a13dbb02a0440901384d0a61080d051010d582db596a81743b86201e0f82006dd04d958e34adb212001811, 0x1401a4584d000028030451400b80000605e02b1c02200002b8c01c0000840304908a0281784402604c0001303804c003840380700002203859e1fd553540700060f2d8a4aaacee29c088000060140780f00000a0780f000, 0x81a0b80000701a07c1901a2d88f8398479217152604eaf6088000400da03c2603403c01c0681f0640680981c08333c1116c47c1cc2382e9202103924cafe04c0000701a0c80d00f0441c83d82e1960b4d760909a93011000, 0xee001c26250ee0002280a0e81d000384ad61d00000a17a1bc0000a76c1340003404403c2601e01003408eb000e0c80d20337c9320660909d5ec4006905c11c2104d0e811c0000a09a134003d78a81340000a28a11c0000a, 0x3c0000981e0be1803081300004c0784c0680782005300e0340f832022068044cf04411e480440d60b4d702e8d21d00f00001426c3a00001a06a6780703e0c82684fd041bd5d0740ee11022000092110bb0440000bc05077, 0xe035bb02a03e0c80d03409804c18c2204e16da5359db207a678479201402a02e0ac0d42b844096061ba826b6204c00026458098000420c81b02584b00002a6b84b00012c0502604a19c220000600283502e00017c302d9, 0x4c0000980f0a60f82006d09001c06b7605407c1904f03416a6784d0cc1c0116826ca07b986d9a324bc2c82607080d2602ec120e427080c160880000a1b40b8001d04741e0130000020780f00000aff80f00001e14c1f048, 0x9a0928c859030000050ea0480003606400e035bb02a0821948bc2203a0740002503bc440e80003a23c1100002614c0380d6ec0a82781a010061b802208219418c2204809dab05bd05c41ac85d0c40983cc5203000012f3e, 0x8219430c220ffc40420720eb3b4398130000603402202601c0681f06406a67825a70139265c5c128f81280001416012800042840120000431681100002603c2983e08401c06b7605407c1901a0301903604b0441b80eccf, 0x9a16f410176cbb1c0f0590bc1d80980001405c0b8007ae05c0b80072cfa1f397b02f022033d8e7687c47c9302e000c10120d81900784103a0708b8340991380c00000e035bb02a01e14c1f0400da04c0c0220480942f860, 0x480000081f03e00002bc403e000086ac03a000169aeade0700000302601c06b7605405c1ef4d09e069b281e0c40983cc520300000501702e0019c8d402e0000380d6ec0a80f83209e06807813304048070640d80f80c4cf, 0x54d48250170ccd2b6c87025e00801813e9a210394ed0e21cc0e00003000c0980701add8150170b4b342a81101e0202103e08007036e8203ad680f83ad5dba01202568845c1381700002822a6904e000082d604a0002499e, 0x360000380d09e0681b00302602008eb06ec0a9a904a02e10529e826ca0781306299e03c1f0480ccd2b6c87025e0081e855e9a0ca290630380e4120800869330581c0000042e4ce0480001b00f07c1200400d023ac003b76, 0xa33a000d803000028030960360001b00f07c120018130abd340380d6ec0a804011d60069a934a09405f6c8660e00089781c24406c390710fa2003481ec680080000a03c078002963f03680f0000041281c87e10006c219b9, 0x1800002837018000018090120000364d0100000180c00e00001003006000054e40060000380801a045bb6b00540d82100284400c2081802e0742501f683ba01280200001c06b7605400a1100f06c0f8210030260692986f, 0x680d1b59011000008018600be0801fe938a3bd77a00e008bb4090220681a00a56f01a430078000b80f2a380d0000280300400800003052018001eb6c6d8e0200580b0000240180c6ec04b3e00b0160000080b0160000080c, 0x321c80d8063f00440002f01401aa50060000281780614c06c0000a0020180c8190000151881900002b840180000400c8170000380901402c1180980001201d8e422010ddb7c3726dc03007e7c1c40440880002004408800, 0x22002003b7022000058200221442081dd260380901404602c0001108202c2881a0380740000adf80700000300401c0480b0401682f8600c20441603f0760ac09842d261200d3766c605f690646821b08beb0de8060062ed]
private def c_0_9 : List Nat := [0xa78802800006008038090401441f80f085a4c2401a6ecd8c0b81cda4191a086c0be18020eb0de8bb4309170180600c872036018fc00600002c038510560ec1f80e026049a935a02805b580080460440600f01e00005011, 0x440900300a04c0980001408446013000030008140240000600102c0440000f004d8c0780000a00c0780f0000434c80f0000300082901c000028120180000080e00a0000480200d9f00d3760020200080000201400800, 0x6a41642f7250519e00400100000407813d9800400009002050058050060480100c022069bb015010040020590440d03400a01b8d00b033b4a004000306120580000a07827805000020e980800002ac8c0a80001e04f6c814, 0x4004048046cc00400001013be00080000402403801e3400800004012005b5002000004040010000040180200a040008000020174080400001c0580e00201804802]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 746529 1624864 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 4178 88 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1624864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
