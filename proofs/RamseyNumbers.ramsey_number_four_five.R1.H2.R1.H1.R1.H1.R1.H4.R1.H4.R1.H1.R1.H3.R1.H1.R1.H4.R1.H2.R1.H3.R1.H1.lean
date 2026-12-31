import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 842400) = true := by decide
private def ptags_0 : List Nat := [0x4706300027063000170630000f063, 0x1c01718b1c00f18b000530630001b063, 0x1404748b1401748b1802b38b1c02b28b, 0x5d6710005d47100051471000494710, 0x49c710005da7100049a710005d8710, 0x5de7100049e710005dc710004dc710, 0x5a471000564710005e271000520710, 0x5e871000568710005a671000526710, 0x5d481000494810005ea710005aa710, 0x5d8810004d88100049881000496810, 0x4de810005dc8100049c8100051a810, 0x5a481000564810005e281000520810, 0x5e881000568810005a681000526810, 0x59c910004dc9100059a910005aa810, 0x526910005a4910005649100049e910, 0x5aa910005e891000568910005a6910, 0x5a6a1000526a10005d8a1000518a10, 0x564b10004deb10005e8a1000568a10, 0x568b10005a6b1000526b10005a4b10, 0x564c10005e0c1000520c10004e0c10, 0x5e8c1000568c10005a6c10005a4c10, 0x5ded10004ded100049ed100049cd10, 0x568d10005a6d1000526d10005a4d10, 0x526e10005a4e1000564e10005e8d10, 0x564f10005e8e1000568e10005a6e10, 0x568f10005a6f1000526f10005a4f10, 0x5a701000527010005a501000565010, 0x5eb410005ab210005e901000569010, 0x45a6180045861800456618004d4618, 0x4606180045e6180055c6180045c618, 0x526618005a461800564618005e2618, 0x5aa618005e861800568618005a6618, 0x458818004d681800456818005ea618, 0x4dc8180045c8180045a818004d8818, 0x5e281800460818004de8180045e818, 0x5a681800526818005a481800564818, 0x5ea818005aa818005e881800568818, 0x5d89180045891800456918004d4918, 0x45e918004dc9180045c9180045a918, 0x526918005a491800564918005e2918, 0x5aa918005e891800568918005a6918, 0x5a6a1800526a18005a4a18005ea918, 0x5a4b18005e2b180045eb18005aaa18, 0x5a4c1800460c18005aab18005a6b18, 0x59cd180045cd18005aac18005a6c18, 0x5a4d18005e2d18004ded180045ed18, 0x5a4e1800460e18005aad18005a6d18, 0x5a4f18005aae18005a6e1800526e18, 0x5a7018005e3018005aaf18005a6f18, 0x514520005eb418005ab218005ab018, 0x45c5200051a5200045a52000456520, 0x5e252000520520005de5200045e520, 0x5a652000526520005a452000564520, 0x5ea520005aa520005e852000568520, 0x458720004d67200049672000494720, 0x564720005e2720004607200045e720, 0x568720005a672000526720005a4720, 0x4d4920005ea720005aa720005e8720, 0x596920004569200059492000514920, 0x59a9200045a920005d892000458920, 0x5a492000564920005e292000460920, 0x5e892000568920005a692000526920, 0x5e8a20005a4a20005ea920005aa920, 0x5e8b20005a6b20005a4b20005e2b20, 0x5a6c20005a4c20005e2c2000460c20, 0x59cd200051cd200045cd20005eac20, 0x5a6d20005a4d20005e2d200045ed20, 0x5a4e20005e2e2000460e20005aad20, 0x5a4f20005e2f20005aae20005a6e20, 0x5a502000565020005e3020005a6f20, 0x5eb420005ab220005ab020005a7020, 0x45c6280045a6280045862800456628, 0x564628005e2628005de6280045e628, 0x568628005a662800526628005a4628, 0x494828005ea628005aa628005e8628, 0x5d6828004968280045682800514828, 0x5da8280051a8280045a82800458828, 0x5de828005dc8280049c8280045c828, 0x5a482800564828005e282800460828, 0x5e882800568828005a682800526828, 0x526a28005a4a28005ea828005aa828, 0x5e2b28005deb280049eb28005a6a28, 0x564c28005a6b28005a4b2800564b28, 0x51cd28004dcd28005a6c28005a4c28, 0x5a4d28005e2d280049ed280059cd28, 0x564e2800520e2800460e28005a6d28, 0x5a4f2800564f28005a6e28005a4e28, 0x5a7028005a5028005e3028005a6f28, 0x4d4730005eb428005ab22800569028, 0x4607300045e730005d673000496730, 0x526730005a473000564730005e2730, 0x5aa730005e873000568730005a6730, 0x564b30005e2b30005e8a30005ea730, 0x5e2c3000460c30005eab30005e8b30, 0x45ed300045cd30005eac3000564c30, 0x564e30005e2e3000460e30005e2d30, 0x565030005e303000564f30005e2f30, 0x5a4a3800518a38005eb430005ab230, 0x5e2b380049eb38005a6a3800526a38, 0x5e2c3800520c38005a6b38005a4b38, 0x5eac38005a6c38005a4c3800564c38, 0x5a4d38005e2d380051cd380045cd38, 0x520e3800460e38005a6d3800526d38, 0x5a6e38005a4e3800564e38005e2e38, 0x5a4f3800564f38005e2f38005e8e38, 0x5a7038005a5038005e3038005a6f38, 0x526a40005eb438005ab238005e9038, 0x5e2b400045eb40005e8a40005a6a40, 0x5eab40005e8b4000526b4000564b40, 0x564c40005e2c40004a0c4000460c40, 0x45ed400045cd40005e8c40005a4c40, 0x5e8d4000568d4000526d40005e2d40, 0x5a4e4000564e40005e2e4000460e40, 0x5e2f40005e8e4000568e4000526e40, 0x5e8f4000568f4000526f4000564f40, 0x5690400052704000565040005e3040, 0x5a4a48005eb440005ab240005e9040, 0x5a4b48005e2b48005e8a48005a6a48, 0x460c48005aab48005e8b48005a6b48, 0x45cd48005a6c48005a4c48005e2c48, 0x460e48005aad48005a6d48005e2d48, 0x5a6e4800526e48005a4e48005e2e48, 0x5e3048005a6f48005a4f48005e2f48, 0x5ab248005ab048005a7048005a5048, 0x5a4b5000564b50005e2b50005eb448, 0x5e8b5000568b50005a6b5000526b50, 0x564c50005e2c50005eab50005aab50, 0x568c50005a6c5000526c50005a4c50, 0x5eb450005ab250005aac50005e8c50, 0x526f58005a4f5800564f58005e2f58, 0x5aaf58005e8f5800568f58005a6f58, 0x5e3060005eb458005ab258005eaf58, 0x5a706000527060005a506000565060, 0x5ab260005eb060005ab06000569060, 0x5a4e6800564e68005e2e68005eb460, 0x5e8e6800568e68005a6e6800526e68, 0x564f68005e2f68005eae68005aae68, 0x568f68005a6f6800526f68005a4f68, 0x5ab268005eaf68005aaf68005e8f68, 0x5a507000565070005e3070005eb468, 0x5ab07000569070005a707000527070, 0x5ab278005eb470005ab270005eb070, 0x8906201005eb480005ab280005eb478, 0xb1062010a9062010a10620109106201, 0xa9462010a146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xbc862010b4462010ac462010a446201, 0x9188201089882010bd862010bcc6201, 0xb1882010a9882010a18820109988201, 0xbd882010bcc82010bc882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd8a2010bcca2010bc8a2010b44a201, 0xb44c2010ac4c2010a44c2010944c201, 0x9ca22010bd8c2010bccc2010bc8c201, 0xa4883010b5222010ace22010a4a2201, 0x91ca3010bd883010bcc83010bc88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbcca3010bc8a3010a48a3010b9ca301, 0x9c8e3010ac4e3010a44e3010bd8a301, 0xbcce3010acce3010bc8e3010a48e301, 0xa4a230109ca23010bd8e3010b50e301, 0x920c4010bce43010b5223010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xbd8c4010b50c4010bccc4010accc401, 0xacd04010bc904010a49040109c90401, 0x9ca24010bd904010b5104010bcd0401, 0xa24e50109a4e5010924e5010bce4401, 0xa44e5010ba4e5010b24e5010aa4e501, 0xbc8e5010a48e5010b44e5010ac4e501, 0xbd8e5010b50e5010bcce5010acce501, 0xbc925010a49250109c925010ac52501, 0xbd925010b5125010bcd25010acd2501, 0xb5225010ace25010a4a250109ca2501, 0xa25060109a50601092506010bce4501, 0x9c906010ba506010b2506010aa50601, 0xbcd06010acd06010bc906010a490601, 0xb4526010ac526010bd906010b510601, 0xacd26010bc926010a49260109c92601, 0x9ca26010bd926010b5126010bcd2601, 0xbce46010b5226010ace26010a4a2601, 0xa25070109a507010925070108a50701, 0xa4507010ba507010b2507010aa50701, 0xbc907010a49070109c907010b450701, 0xbd907010b5107010bcd07010acd0701, 0xa49270109c927010b4527010a452701, 0xb5127010bcd27010acd27010bc92701, 0xace27010a4a270109ca27010bd92701, 0xac5280109c528010bce47010b522701, 0xbc928010a49280109c928010b452801, 0xbd928010b5128010bcd28010acd2801, 0xb5228010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bce4801, 0x728831106a883110bce49010b522901, 0x6b08311082c831106ac831108288311, 0x828a3110728a31106a8a31107b08311, 0x6b0a311082ca31106aca311062ca311, 0x7b943110ab543110a35431107b8a311, 0x83d43110bb943110ab943110a394311, 0xab163110bc943110bc143110abd4311, 0xbb583110a4163110ab963110a356311, 0xabdc3110bc1a3110abd83110ab98311, 0x62cc4110728c4110bc1e3110a41e311, 0x7b0c41106b0c411082cc411072cc411, 0xab944110ab54411083cc4110834c411, 0x83564110ab164110ac144110abd4411, 0xab584110ac164110ab964110ab56411, 0xabd84110a3d84110ab9841107b98411, 0xac1e4110a41e4110abdc4110ac1a411, 0x8bd45110ab9451108b545110b41e411, 0x7b985110bb965110ab965110ac14511, 0x73166110abd85110b3985110ab98511, 0xb3d861107b986110b4166110b396611, 0x9358419083564190731641906b16419, 0xabd84190bb9841907b984190a358419, 0x6a8e5190bc1e4190bbdc4190bc1a419, 0x730e519082ce5190828e51907a8e519, 0x7b945190a354519083545190834e519, 0x731651906b16519094145190a3d4519, 0x7b985190ab965190a39651908356519, 0xbbdc5190bc1a5190abd85190ab98519, 0x7b94719083547190bc1e5190a41e519, 0xa3167190bc147190abd47190ab94719, 0x7b987190ab967190a3967190a356719, 0xbc1a7190a4987190abd87190ab98719, 0x72d0621062d06210bc1e7190a49a719, 0x835062107b106210731062106b10621, 0x731662106b16621083d062107b90621, 0xbb986210939862107b9862108356621, 0x6b168210ac148210ab94821093d8621, 0xab96821083568210a31682107316821, 0xab9882107b988210a49682109416821, 0x6ad272906a9272909c9a821093d8821, 0xabd47290ab947290ab547290a354729, 0x83567290ab1672906b167290ac14729, 0xac167290b3967290ab967290ab56729, 0xabd87290ab9872907b987290ab58729, 0xb3dc7290abdc7290ac1a7290b3d8729, 0x8356929073169290ab949290ac1e729, 0xabd89290bb989290ab989290ab96929, 0x6b12831082d2831072d283107292831, 0xab94831083d28310835283107b12831, 0xb4168310b3968310ab9683108356831, 0x83569310b3dc8310b3d883107b98831, 0xbb989310939893107b989310a396931, 0x72d2839082928390729283906a92839, 0x83548390835283907312839082d2839, 0xabd48390ab948390b3548390ab54839, 0xa4168390b3968390a35683908356839, 0xac1e8390a41e8390b3d88390a3d8839, 0xabd49390ab9493907b949390a354939, 0xa3169390731693906b169390ac14939, 0xab969390a396939083569390ab16939, 0xabd89390ab989390939893907b98939, 0xb3d49410ab949410ab549410a41e939, 0x93989410ab969410ab5694108356941, 0x53182000431820003b1820ab98941, 0x439820006b182000631820005b182, 0x639820005b982000539820004b982, 0x3aa020006e1820006c9820006c182, 0x5aa0200052a020004aa0200042a02, 0x4ba0200043a020006aa0200062a02, 0x6c20200063a020005ba0200053a02, 0x432820003b2820006e2020006ca02, 0x6b282000632820005b28200053282, 0x63a820005ba8200053a8200043a82, 0x5cb020006c3020006e2820006c282, 0x543820004c3820006e3020006cb02, 0x4990a0004190a000653820005cb82, 0x6990a0006190a0005990a0005190a, 0x5a10a0005210a0004a10a0004210a, 0x4b90a0004390a0006a10a0006210a, 0x5410a0004c10a0006390a0005b90a, 0x4318a0006e10a0006510a0005c90a, 0x6318a0005b18a0005318a0004b18a, 0x5b98a0005398a0004398a0006b18a, 0x6c98a0005c98a0005418a0004c18a, 0x63a0a0005ba0a0006e18a0006518a, 0x5ca0a0006c20a0005420a0004c20a, 0x4c30a0006e20a0006520a0006ca0a, 0x6cb0a0005cb0a0006c30a0005430a, 0x5438a0004c38a0006e30a0006530a, 0x4c1920006cc0a0006538a0005cb8a, 0x6c9920005c9920006c19200054192, 0x4aa1200042a120006e19200065192, 0x6aa1200062a120005aa1200052a12, 0x5ca120006c212000542120004c212, 0x4c2920006e212000652120006ca12, 0x6ca920005ca920006c29200054292, 0x543920004c3920006e29200065292, 0x6c31a0005431a0006cc1200065392, 0x4c39a0006e31a0006cb1a0005cb1a, 0x6cc1a0006539a0005cb9a0005439a, 0x6caa20006c2a2000542a20004c2a2, 0x543a20004c3a20006e2a2000652a2, 0x5432a0006cc22000653a20005cba2, 0x6e32a0006532a0006cb2a0006c32a, 0x653aa0005cbaa000543aa0004c3aa, 0xc000000040006cc320006cc2a, 0x440000003c0000003400000024, 0x640000005c000000540000004c, 0x9c00000094000000840000006c, 0xf4000000ec000000d4000000b4, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x61c0000060c000005fc000005ec, 0x7740000067c000006740000062c, 0x7bc000007ac0000079400000784, 0x9a4000009940000089c00000894, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xa7c00000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64, 0xffc00000ff400000fbc00000fac, 0x10240000101c0000101400001004, 0x10440000103c000010340000102c, 0x108c00001084000010740000105c, 0x10e4000010d4000010bc000010a4, 0x113c0000112c0000111400001104, 0x117c0000116c000011540000114c, 0x11b40000119c0000119400001184, 0x1224000011dc000011d4000011c4, 0x1324000012440000123c0000122c, 0x1554000015440000133c00001334, 0x16740000166c000016640000155c, 0x16bc000016ac0000169c0000168c, 0x16fc000016ec000016e4000016d4, 0x19840000177c0000177400001764, 0x19bc000019a40000199c00001994, 0x19fc000019f4000019e4000019d4, 0x1a2c00001a1c00001a1400001a04, 0x1a5400001a4c00001a3c00001a34, 0x1bc400001bb400001ba400001a5c, 0x1c1c00001c0c00001bf400001bdc, 0x1cdc00001cd400001ccc00001cc4, 0x1cfc00001cec]
private def c_0_0 : List Nat := [0xac75ac0252aa594ac02000ac507e0156900d5b6b556cac6002b1563ad401803000ac507eb45638055bab3d17ac959ab2d630014fea6d6f4351e2b88003f75be125700014fea8223ade00294d3ca7f534f91fb89b0f90d1fb, 0xac400218c024090bd01c0e81f01d0f41d8314b6070008630be1920380400294d3ca9b5420141f3e501d02d2d82c7c80000445d4b40044d87001a0f800a795c2b88068040000221000c002b10040080020141fad34b40356d, 0x7caa7005a9f5a80051700d4b63c565ad15a400566acf5a0001f284f59c0023994d2a11c5660010fa3c205aca0028bd18a340028c51aa30000f9431ac8000f943185e80e0756283758c0043180481217a0380f03a96c1e, 0xae727e2da329548ea02c2245681a4bd740011351b230829189034a145688e05d73001108ff9fd90f5c8001f43ed1aeb70003ef0ca18203ada000f953aa76002b653ba714ea9d000a2e00eb6000a355a6b5d690015aa8e56b, 0x8168b60557500083eb6c318650c2b743e8bf5d28b80689b19abac5baed5d00049f4652a91d4058448ad03497aec00107d6d8630ca1856e87d5d28b8068cd17d1b573829099055750010c619430add17e1f53aae401a26c66, 0x8847febc0008bb17e1f4498c887803437a2f100ffd780015de0d52d89a86a05a2d9272451657700127a96c4d43488a05d770008de4f49c46d2780054d93d0691bc9e0015b507d74aeb5d0005758330691bd750014b626a1a, 0x4961f542a8318d5f0004e04c2984004bd9f60b846241af60027d82e05c002674e7a10342bcd7a00037c792a3af20028bd3c00200d1180300083abbc5f89b19ab9d76ae60022b45443d1500045f87d176bc2328cc01a8bc40, 0x5a35f6564aeafc00255cac9580012507e50ca10632d10009a93406f5a0001682d19c093d30cad0de98ebecae9589283f286508319308004b84a15c2b62c55f4004e049e992be4ac95c97493ab756a58a568009592b656000, 0x50a07c1087c5e2a06bcac807a27d81581001381322d3afc1be574ac48f5fd278d048cb41638f259eafc1e84060caf44f89450ca143e581000b4ebf4e04c8b216384058e0013098630ab4ec00000e09ad3486fafe00270263, 0x96a0027024fb0160967ac81e4b20005809c099169d7e0df5fd684e549e9841e8406083c95facd60d606682424b3346731241be23150a4c04227d41582001381322d3afc1bd34d7f5a093d30cae1a12b12f247b024903d273, 0x484341235790fe9eac1800b0138256ad3afc1bd34ad049f2ba6825996134659cb596d2dd1ecb60012d94603206aa2ec12bd1a20f95baa024d2d80001d03eb86c100023634945ab806a4a55f5791e80f5814b60012d25acb6, 0x47b2de5b5819a090a68cac96b2c259a4f00138127ac858e3c9322d0b060f5832d3afc1bc202bd06aa307a23d13eb4abfcb6958909430d00fe91a5b0009c093d642c71e4b49322d3afc1bd34d7f5a0b3d5f4b60640d656582, 0x5072ce5b3005820c26300012223d7fcb6001316644c6966000400c6994a0d422c80600c97ecc599131a5800058aaf84888f1482857cac80012ad1e2c7001381322d3afc1bd6824f590b49638f2b060f42030657a0d5460f4, 0x574b041d89111eb38500a25f3614000c7b022465b2ff0640c5292d9b06a315f03b07ab29830f84dd6113a1aa03cb9ec08001a8ab958962b08000b82da4e80ec1e92a592ac493d83000c0160830b020004f0a2595320004ca, 0xb0eb66c1832b100c2580005113358093a4ea9e46f8d24df620002beb0760c0008d122b06c380099160463a615740c046ad9b07615462be07ac187926eb089e49193a58d61800585060b155f09111e0ec1eaca5f228ac2800, 0x13194328418d3180006f4a698463cc6b0360d6a2900f846d41a6f18d318001232d29d6c18001a037d3ad8100131a6458757b3180006f4949a930a3c97d2fe604c198530e622d1960a1863cc699160662cb3997332c303b, 0x602b880f2e45584f16880096091d34a684a09851e4be97f30260cc218ca1863d81b0690537a8d0e00d08da535a3322c3abc514b641e03f5f2c1183032012b156d17001200130a3c97d2fe604c198530e6206f4952c2634b0, 0x781f56658700061968a8658161818abc58a0f81e07d59227d6d01e2e0baac3000581319652bc13e0cd5f2da03c5c170d860000f81e2f95760cc3eac598c0001908e06ab015d07d13eb381f03c5f2b00002a3146af049031, 0x636217dad80802840e81f5d561c0003e078b303ea8c57c3484faac03c38573d8800131819d87078aed6b96c03cb8ec38005f6b605081d5af61c0028b58646c3ea8c98c001605870660c545abd98c3cd652c0000af16283e, 0x1183818028b3a6b00004e72dabc56e8202d89ad290091c42313723c000025210090008f25f4bf4c330260cc29609413426948e025252850e099491969b0697ac32c050c1fd68809000b02c388e06aae945abd1e6b0000587, 0x61624002d018e8f921a491ad2ac6fd795462947c30460a0f6c4000b0c92a5607995d61ec30004b69713126325161c000c710292531879b0c002c08df4b896d3a963960001402c0128a2d5e8f314ab2d60000500bc942a7f, 0xb16001252440f24ad31d8b0009a437d8818e2492558911962000269486924a008cb13620002c74d21bd684b0b0d6211fa44b144706c2bf47d5e47d0a3608c141ecb00009a437a4a47e910465891248f9218d5b14001802fe, 0x1196318026b069634002612d29540d0940120d046300b18002582c74d21bd68502b1761946d8a12831d21a4911939a7e503b12bfe72d0427b4067ecfe13aae67fab24b80f4b12b41280013486fb10a36c58c710292531879, 0x5e05c0d5af1044001462d40fa9554829b581639782ee1c008929822000a316a07d4aaa414dd8d54e3193f8e004494ec7000536bc9770c60f6984b4a555a81f53fa710446ad1fa441a2a9c6a9264a4a681a2a700006941a87, 0xb216440026b1289d4a025b95e4ea594b4b200014da8c534c004626e500388b6ae3b1e0025e809af96380026153739e7b4c258f3466850798341a600225812fa5f8220013de82d032742313aac0000a316a07d4aaa6d1e022, 0x688fd71aa72da0880029b4aaa316a07d044986c7591b1a318172904d69a6c62d00de9b91fa441a2a9cb6ada07a27ec92aeb1800093d921aa499295920005b55596c1c494ac900018ca313faa71c0a9c0029b05d2b2c7834, 0x4da9054ed8d4de3193da739573aa7bd069d7416765039db3ba77cf0b22941444f211d3cd4d93b068b656c29a1ee9ec002544801eec88001cc38d7858d0000796858c0009854da8c5209556a07d04563ac8d8d18d63038020, 0x54e0014da854fe1e520a6e5001c01a0202e28fd4d2d81eaa9c000f51eeb307a800506a1c3caa400008930a9b5181f6c7079482a1c3803418c8fd2229ab1e354b48205488f13daa747800273af15de6a97858c4d741e744f6, 0x5c1c01a26a47e9114d3001aa4ad368d14eead89d12b0004ad7d8a113eb24958000780fc7bac959827c9592a5684ac0023c0449854da8c54831942aa70f29053702e0e00d13523f488a680ead80780fc7aac92564a84fab4, 0x5b56300e2ee5e45a5538001420ed64a3c00008930a9b5188f15392b18c202c724105c1c01a26a4a6a6ac7afb1422916612b0000f07baccb1e0003c8c7509638000224c24ac3ccbd0129292c07025600153a3c044a6d46241, 0xb30000d58202debc1290e2b2e002caa424b896cb1d964c498c942620001e4b4a75b2c002ca583b2a002704aeb272b1250704d69a437d9400031930ce095c1ea562634961bc38269b26001308c65496383ea4105c9ad34a3c, 0x4e00711e0004829ad3486f58e98a7b4e89ef3e274cea9f364e75cfa1a33b279ced9dd3be784f19e56600026d48339ecc4aeb272b1250704d69a437d9300139d36a4153a48d3ad975e2bbcd52f0b189ac3827b1c69011f8c6, 0xf6b1e7b4e89ef3a67513a9d69de760d19da912774ef9e13c49596b542b685223c0005a8702532560014da8c4c208895a3c97b33e73879b06088002a74c29ad34809b141bd1fa44b30a911e07d47800130aa44da8f068ada, 0x4b72acb1cd29a761e6a4d59ad35e6c1622493653ca530f63554a2a75443e55e9d3276a59538000f6b42c601c9b73726e83b57c0c8472de54e000c287b0e0081352535c6b60b583c1ee9f16607d4e0000c2a6b4d21bd29a63, 0x46c63cdc060a597e93a4f235c6a4dd140b617b8e413ca866e000562bd84f4dd000c009d2791a8ae492ac557c1f01eabb9b80006389196caf56193a1443e43e27959c35092ab99b60013486f4829b53128d5213412125c, 0x1e8632d0285370a100006423d8013a4f23515c92558aaf83e03d1f2b326e00050c31c04a425a136e6e2699baaf446a965fa5089d5874f2350a1000562a841e2d81c961c001421ae9e4a100013c2895e2f70f823561cdd, 0x9562315cce69f940e72cfda094067f09d9feac92e03d2c4ad15380053a9a437ad04829b65ba62520a3553d9496b2ca57cac4949246307a4de94ca15872756244894057abfc510f913c0c95f2b355e495538004f29e06a587, 0xfb3194908fb0c8f86a8d3552380d5a7d0340013924304161800255034a30c287b5349c135a69128a9d6806f50e94c3ea921eabec1d83d53eb30698a455e91068a700009a437ad0a04a7553d8bb0ca36c50c747c90d248d3, 0xde8f00d13a4b896cb1a3c000a301107b50e1f5369855375ed35a690de94d3aa77034346c62445b4284522cc0340014da8c0f66140d1699c13956907d506a1e7308c034001461850f6a6d2a81a4e074c1a28b4d625153a87, 0x48491d424bf47930260a3c00031a654b347898e614c39888f00007e100b151e0005180883da870fa6154dd7b4d69a437a534c6b1d1e503601410e9d0558741847a3e486354a025c03541c0d0005180883da6d5375ed35a69, 0xde9626300097a92954800af6232733009ca0d03ca554e0001460220f6a6ebdac74d60684a58a18f3da742849ef3e27488c9f33e80d0005375ed35a690dea30111850f6a1d3681a494a111e08f3a73180d000600b1c634be, 0xa0b3180057b58f341214d14e0250110005375ed460220f66140d4c6482a1c380340fa9a929a9a60163d7dad8142081662751484e922594034002c5ab62c7650001622c6ae2c5800034a301107b5375ed3824750831d54870, 0x9f32d27c4f65180014629baf606937a400453193800950c31c492a96001c03793a4aa97ac7925b189d00d0000e01bd683001189094313a0fe9795e1250780f93a2ea04363c002c712962a7b50718ea1a5608c9ef2ba81d06, 0x1c05a945d9a000b856ca73b18100b12a2b32000630c750963c002ff5fa74a63000506a1463283000069202d0064a6c462ff5fa7494d800064a18638925521c01aa550feaf01e03e5f2a6c002c7958232574afa073ea59504, 0x649becc2940f6a416a2ba1a21f44fab94dc49ec92a25bc072c50004da9dc68a9b000a314da494d762863a49000a300d29b5062426313ab1eaa4382585a00243783548e9592f08eb05666cd0215ac27d7603c07cbe54d800, 0x537628472690680816c03c07eaed6baf65656304faf154565493a94b1400124a41afe8fd2201a4d40ca6313a5369d554cac95c9bc1858a0680816fad80380f01faf1576bd95959513ea5151127b140000d030536906bfa6a, 0x288502f914000124a41afeb1d54a3f4892b2574af96562935834b244ea81cfa9694127ccf69f16280026f4820693aa9b04023ac8ad85beae94403f13e3cc702b45b2506c9000492906bfa4447e9a93781a0653189d275, 0xb2c5c578597b18bc6cb8004ea9bc0d28312031849a475089b53b8a0b2a292cd254af820161d9a00006804d9a5c3631762a224aa516716fb3400037ad02566ad6f2ecb1966800032060b796f00003424d5ead91005c54a595, 0xde0d580a5e57a4f0200a5568924004e458e06924a414df6286309350e9b4484c627538d3ad9a9c5656708a4b2e3804007d5863dc002944a96587b96f5debc47058c5c23800029359c3dc7b80003424ebfa535302014a254, 0x30c90537a75b3431949a875a6242cb8810003dd468e04de20463a6350c1e4700004d43dd4681a18c24d49a54064c041824747b2b25758e4eb654520e01c0000498c610098d520900fab0d4980051a06abfa414b020568032, 0x6020c818d92102000408f751a06abfa585a00c8378356029a6c10e04bd6649e0215440f4202f91c000091d8057a1001f2a05d858c10a731c00007ba8d10248e574acb0098ebfa4118f63d430810003dd4681a49238129881, 0x4ad6095ea8b1a21001f0f356eba07b88c6024f07b8004c2ae1511262d6b4c7b80099eb1e684d14841e6cb241b295fd2e0e00002065ece09cf5ed46879b062040001a1eea34408e04d4aa51fa449592b8918794dea6c47598, 0x5368fc6881a0009b54d87b53600130a902d2a6c0026f4eb654520c64eea6cb1253568200f8a9459c6193180099e9666c2580009853198549200040ccf58f34268a4203438272d809cc98d6957f95a905680320de0d44a259, 0x49e001322d35a15fabf86f4d293c0d2554ad6008da8b0660d55f03d08020571821b18ba87b80003e0757508100006840ccf9a090963cd19a534c7ba9451a956bfa6a4b965124cd49ab35a6ba582c4974194c61189bd3aa63, 0x62bec408009c03dd24a6130ab4a5686f4d22041f24f5a0b6176031b18b5d318009c03dd24a6130ab4a5686f4d2b415e8810660d571821b18ba8408009c03dd24a6130ab4a5686f4d2b401e84057a204198355c6086c62ea, 0x1020f131ad85d80cc18821b18b84408009c03dd24a6130ab4a5686f4d2b404083c49e98d7d833063609318009c03dd24a6130ab4a5686f4d2b4019035b0498c0024f9c03dd24a6130ab4a5686f4d2b404083e4c60756b832, 0x78588b1ab3492002678e04ab5fd2e2c79a1346694d39a93566b4d74b05895c25db289a94681a1a23554eaa75200d092296276af47caa25683987183f5c2bec190d50002043c8f7000986700f7492615694ad5a01bd34a4f, 0x2c43455c25325058d3aa464f237cb488018ca3543834590af0190931440f17ca63000965282610132ae684d19a534e6a24f4b88fc68a4f0012ad308704ca1e4b4a4c48291879249504bb44f83d60c93c0001e042bad3983d, 0x4b962d31d795201e4b4a7549e0012e2631a28fd318004c202655cd09a334a69cd44a0965278c74c61c132a4c482918b48c61e4a080f0215d6a001e83cb16a844f4c85746183e12911aae16193c062bed2780018f34268a5c, 0x2823514c2610000d1452bc1a60f01fab21a60013080995734268cd29a73526acd69ae93d3486f9b09726c962b175e6cb2901a336929a3f0395f463a7410031ac2a8749e0013080995734268cd29a73526acd69ae93c37cd8, 0x4b8b1e684d19a534e6a4d59ad35d2c1624ba3552992449ea42bea3f57165146a420340ca6308c4f224d4c0d34d2984180f457493c0006f4a69d5682614f2a8863080b180715f27d06424cd5ae14c200095162528af95c832, 0x95a00040cc35a6001384c15a4001384c053600040a709cf346684c29833025f4bf528002672c74e00025eccf9cf5eabda6351a9913780010360d320001ee08946a63000204464fb51893c112704d6088004cf1c0956bfa6a, 0x5a20000d26a5a01c12ba5f4c0352710001032f673d969c2002c78c750d3800027010234091a5599c0013808152890a5f4bf98130661cc45528f0634b348f32a640005532f5418c6984a111e4b6478000484c698400040cc4, 0x1c048e70ce20c09d43c81a90283a21070098b45a5a6003c1bd792561c21300027543083a2fd8f5062f858b4b572588a69596e2d2c0001a41d17ca715a1a8d2db8a9d2923855434b000204382750f338525a860de1fd68a5e, 0x5895401b5b20cc17941534a5870ce40009c06859455b38c00294a14dc4000814aa5a55604c696000408e02473853a8795293812504c4d6250260001035b60a20aae90c4faa0faef0fa35a0694d5cc035178807fa3ac5d, 0x41d10a2fc5d6975e671b4b0009c06faac546078a22f260ac0dfbce30006a8cf992774fdc002183e0798ef3f7774001380f2a11425b88df3e23e0eb3043cf38d3a8a347c0f01fa6a4d0b412fa602b539150bba03e51139144, 0x4e01be5e8095a15fd4a24297d2fe604c1987312718d0af297a629255e60f01eb055e6001822f30800c95f2f30002040d2554ac48c6925e9c60013820fadb5de0b431ae87d635c1440d25d0543e94d5cc035178807fa40c75, 0x4d1388198dfaf2bd1519f1074c0e72800984c00188335ff39000270103316bca553065f4b4aa33d8785e33c6000734debc678c000021cd39a000021ec3d8000021833060025ea429c092abfcce528b404a34b5e6d2c00081, 0xaf40010c16229a565df50a00020538508a12dc66a4d09a734a7d8004e037e730001029c14a4bd4852fa5fcc098330e6220fadb5de1f431ae87d635c1441481a5357300c00e8b8019c092942d7f99cd2d35a4b78d30a72300, 0x252619302465161fc3c8e61aea1ac7a730fe002c016d586a24b80e348020139963254982c0000102b84d51705dcbc9459691ce956c000003c08570d7e000778f31f05426a9792a8b1942935a454c027ebfa6a48807463a7d, 0x62b657081e539600b6985512b50719860349016508047e47079a8f30a0016725430c38d33acf5300d07d28db0000182a535865b55f2ce4a84987191b538a754a8f259e4a55a2b9278a70000810621c019d7eb0095133ace, 0xc582aa05d81fc7d1d327ec05221d211a2457e2844fb2ac4e8f24da068708fa000a817607f30aa7129abd1cc0687d0e7546b6ca00fa000bb0d52a060a5c167186250b3d2207e4fa319434ab13a3c920a8d068a700007f, 0x60d600000311f40f15dad730aa717c9f15f40d17601e2da99d2a0e353046d4ed8007c3e800270b003406c4cf4b9600000815689186b8791249114358fb0000040a705e2bb4b48df4aabb0001d33a4c054e00057cb68b6985, 0x246a2d5dad730c38d652f12d4032c18a55584906a2ae018001382a05fe0d0a0246118249422865069e84f8c6142c0d832e8552be6bc840034955300f9516a60c30d4594ab8b512414a9e8002a14e629452800078be4f89f0, 0x5c8a91622e81a0ab09e1275720300025d27849d5aae80009c17caae5b2af5808f61e8a61448e6238b91742ad1a0ab09e2a85725a89328f51e000b18d7558ba00001a5323d9570004e0204f83035d03c80d28d5323807c8f6, 0x2880000ead80183d8000fa0636013d00c0180013800c5f4b6d5f83d55c37d77af1354b64f828f4a83e47b298018000d52e12d65b5652c330ca3c000814e0c055000c57abe56c83d55c3ca842e560637d47a544805c05089f, 0x98b90260001025a6bd000102069468e052e48d5c93e1a8a65740000343489e29752e001385795ca002614e49c53996dae42889e8002701e542284b711bf3eca20d0b02c1581d7a7eebc9542e0b184ed359624c03dabfa6a, 0x653191e00043046c8810367d39400270b029e8002944852fa5fa9b5a4b4e56a0fadb5de1f431ae87d635c1441481a5357300c00e0b497a2f100ff4818ea83a2145f8baa0e6457f99c919a5ce54d69813d4c55caa357457a, 0xae601801c97a2f100ff48141d10a2fc5d484a502624b6969913d14251a1300027097a9094a5814828f09d57f5529a80d218496a18290610133954ea6d222412c3b3e284508004bdafe9a80d29447892c290619caa9c1a300, 0x2d339d4a2690f21bec991b22040d9f58a000205468e0246b5d4fd805c8ab09f585000204b4b4bb00001772f03566a978b4b000069468f728499120d93aff3951e000102380a100041f5b6bbc31ae87d635c1440d0f9054a6, 0x57600040a8d1c048e70abb2d895ec52525323895d800034075352d00e095d3025f1a895c0008151a38091ce1034aeec501d4d4b41288704c097c6a2bb000205468e024738535ad0b156280008151a3800d2180a4184192e4, 0x5767a0ef8f23727c0f8b0338800138508a12dc46f9b91a1651569b9000b91561b9a14ae4dc800430538ad13e77cc04a09b9389004dc8004e0aec793026087c15d800102069468e02476155daf12d2b91562975723509f299, 0x60a37cf8b043ce6e44c0d0b28ab44c0004e0ba0770f23e2c107c10a4ea28c4c23e6b20f01f8b74bea194213e11cc044c000102aece228d1c0ab891d8a9c277cb4d805e295ce2000102a34701235c8ab14b93e57277c00270, 0x9c06fd814eb6512e23c000b40308524782616dabf9cc3dc771e79a07a0001b95a09e93ab71697426c61df5e2afc0e8e52de948f38004e03c8ef8004e0340dc8004e1344770003fc260a20980009c0e22da544ba0792e6, 0x77c95c002d00de0f52630613e5bc002701ca918684cf9a09ae68cb01ca00040a7005d5fd35a694d48f27b4e85e33de7c4e99d43ca7c8d09d73e93acec69639676a529dc5bcb64ef5a8b367803d9e33c9512cf24a9de798e5, 0xb2c9712d9631be00040d961a00007282e0e0001380df0e00b91e4e85e33a4100d04ea0b80027048c34267cd0b293ee68ab74b83c86fa825da5bd2e94e2b495d830a1500a5d268df0000f00e8f65b074d4b8004307c0f31de, 0x5a13ee680ee1a15e86fa3cb28a0abf86f1e4085262eb5e4a0139aa10780f4040355f6af81883351e020000350655f81a80048d6515bccf431630d019349c974a715a7666a93f0bc160d907900010237c6f8004d69a437d83, 0x4ae0f583257000b403801e55d399a5abb000b400f2755e46e556d943540727dd7f542994ef8402d6b3d5700051f6512e2ad000205384ac95e4ea5950396941282d07a0ca3c002d01ee1c00f5804ea6e67d8083be020000f7, 0x2040d5961c164d778e11c00010c2d00a4184f400803408920d7f55b3953ca9d2224106a33e57235ca695969ab98002d0010aec4628c9f73404e8ee5caab6ca57f0deadd2ca654aeae13a14006ac000400029c56892acf, 0x6806a56275040b601e03f564c18702cd67c34c7a2b459e49d638001035ed20d7f4d4a75368d396f2be5acb21a600267ac79a1346694d39a93566b4d74b0972ca162af29195c0d51a694ebe8d3000069a5aef1c63854eb3e, 0x9a4001384d28020004c2bf130002008f7044a341100048a90135a4e67d0040033e51a509323be4ea081788e067c0004092377c002bfa6a9580d156a7558e08178ad81a034c1e03f59ac19591271e8b3d9f000af6906bfa6a, 0xf53c9285790009c27850a00020677d0800020676cf90009c275cf70009c27cce1000b98110f7130a327dcd01dd00572cd355b6526957f56f3526acd64b135c000819af3580025d4ce49493ad49aa001384d69a800040cd5, 0xafc000580b150f35c002185cc9ad2024504535d2757f4783b9b8cf69d134284cf89d46e4efce19ee9d67d4ec040d2e7caf15de680c9cee3543868450aaf291150d7b29a565d9ae60009dd5809eaf6000b10d74ef3cd29a3f, 0x48c9d6bfce66969a9b8d093bf6040f1a03269ac102ef355629c08c650e9dcb12b4142fdd833f7000910632874ee2f858aa1148ad0a6959b07628001a0326d92c180048d5fd352759ccd2c382f13d007535d810002f05f287, 0x9a4adebfcd49ac9626aad00de9952bab8280c00194c6130001732189af5f9fb9b9b293ee6825c3be3babfce65b61c0792f25006a8cf992702d906306f498d9000246b28ade67a4e4ba2f85894e2b4d91b20005cd5fa6ba18, 0x4d6cf81a2c7040c95512d81a63d01e03f60c260002634ea905638205e2c940057e9ae0690c0520c2c96728c64da7a0000984c6904f428d4d6509323be4ea081788e01c0001b20f7130231464fb9a0274774015cb34eca2ad, 0x126e801400051aa64c3031120b154c8004e0334668001032c8f40001032bc7000041f5b6bbc3e8635d0fac6b828829034a6ae601801c1692f45e201fe9031d400a0e88517e2e84c958b984c01a4c6906bfa6a1c0ab53a9e8, 0xc15f92e8e03d00a1368c696e8fe5acf6a0f64d3dae651a081600280009c040d065cc00040a7b4f600137cac1c07a120d7f4d40690c10323644272a5347e200630c250ed788a8cd532ab41a0284eab1d92b74040b8e5a135, 0xafca01b80c105c00137ad02233ee681df1dd39972a3c960b6ebf86f05c02126259492318040004de6e4f3a750e0aeec058c2220013781a4835fd350280a418433ce553a4448211567a0a00026f4835fd3501a9589ac1133e, 0x306428002701e43c80000422c3c8002702141c00026f0109ac3802e9ccd2c7737134a680c9cd0a126e4efa46afe081352ef52e6a9832b2774ad0ae94e2b4ec8170004de1c00427537365156a5d56f5fcae94e2b4938794d7, 0x48d5fd352ef5e26a8cfd8c3249ac8b0315b00f159306774bf15a13e0f2001380815b6afcb4ce7696bc6c626b5de6aa68cd0246a503ca46afe9a980afa5120f071ad8540900060fa27e28539aa411a458000812fa44400081, 0x3bf3867ba4657f3ea7657f0ba080851119f29a978aef0f2cc67706034a680c99aa2da13e84254a1448d3ccd7afce05c00c201000137a46aff3950c579488a86bd94d2b2d34918004e02056dabf2d2d2e73cd19a048d4a079, 0x4df5b60a20a41f0c6ba1f58d681abbc3e94d5cc035178807fa40c7500283a2141a8bf174018989528b50ec058928ed194a30500b8042db4ea77cdccfb0100013782e0109ac380f2431399a58ee6e33da744d0a133e2751b9, 0xa2f100ff4818eb108040f74c60a0dca8c57e510ef9c460aa88518f83e28f98203f078b412fa664ce49c040004de98c7bcfb9a077c772bf5cb0044659455b34d5bd7f9a53526b2589aab4037a654aeae0a030006531814000, 0x550b90b584c0009bd6825f4cc99c9382e00083a2fc66aec0a00020fadb0c6ba1f58d683abbc5d8bf1521f41440c82a5357300c00c0449701000137a0fadb5de1f431ae87d635c1441481a5357300c83a2ec5f8a800e0b04c, 0x4306a8c91a47f01e40026fafe9a8efd096e32c01fb056060f4f830409e0013782e4c0ab16858c5e4b880e0324cab18b582e0000b82626758c0c98083027897817000098ae5551255a8b08b693c5c8130001275a8b109293e, 0x4c63dcdca8c57e77e84b719cc0babfa6a09e9ac1fb056067c0f51de0f2131630985724f980ae23a43d83c800430588a695c7802600026f3bc7a8f826b4d4ab12289f0f2b81792a81303d86393b4881e4002f24fa0744c000, 0x5cb006ca0a355b34d5bd7f9a53526b2589aa1bd328f8080bb567d8c2d6bc83c8004df3ee680ee5cb6515bd7f80334e694d49ac9626aad03beafd5081f042bb01eb0659a7a8ef0985705006b1265143e0005884d628c0026f, 0x60ab952ace25d15e97d831066b887b0a30009bd4a24297d2fd4dad25a72b67024aaff33942bc61249ad2583e9c8c16712e512400137ce050a9294a2d012939179a864e82481ab00124001378f74c61e67dcd03be3b95fce6, 0x5a4b4e56ce04955fe672850fe100f826b4969801f3035ca0692ace39c43e6bd4e478c248188335c43d83f800578bdcc302f5162480026f4853812557f99ca50490a35a02517983e566a883f8355f61fc0026fafe9ad3003e, 0x5ca06ac229d20646c8a35c1240026428352890a5f4bf536b4969cad50891e654b3984c001988f5fe28c0026f48492abfcce50aa510c2d00de0f523b045ca0692aa56af440c8d9145a22c46035c12400137a944852fa5fa9b, 0xaf40f2723c65d0bec188335c43d8a20004df381252f34961fd4a24297d2fd4dad25a72b6bfcce50ac1172a559c55ea722a378cba1722beaf8b30b812a14a48c0026f48492abfcce50aa510c092496980508b11463004fb04, 0x528084490210009bc4a26b124001378790fe90a7024aaff338491234c0a89680350436316caea0660f17d8210009bd4a24297d2fd4dad25a72b67024aaff33942af349648ca212300051172cc55eb308a20004df5fd2ace2, 0x5288600d1442364494ea6db2641279a8d67aa3c669694f335c600c664c334002181ae535a79690009bc0d0ee9a094d1f9444db64d4807a2880010c103228d00a20004de9ad348650de8611e2a703440c8d91468025000079, 0x5cd3d94a2d05e2a880e82007b6156017d0009bd6823c1dd340dca464ead2c1001e5e24480026f4d69a5680520c21bc328941dca51b8cf69d134284cf89d53867bcfa9d93e677508a153c67901c19a79c728cd0009bc774d0, 0x67c34c698004de4492097d306a341a01a5a12b069aad58e9d55102007a3d16c30607e34c0026f274ab52120a0009bd6830098c0c8e2000284990c18004de9040d29467c5f4be8004de5f6c62ee5e06a8be8004de3ba68507, 0x3733ee682423be3ba732db22491d570f85da10020000222428e69bd71891c0026f5a0710188335fe4480026f5a04480d2412fa60d468343888293a8205b00fc1e2cd60cac869cc84f235093a9d59e3d0698004de4492081a, 0x17e2f9b92871803e00026f482918dccfb9a03ba00cd39a53526b2582b877eca2181f091d831ea3bc2604c0004de905231b99f677e680ee9ccb6c50a4d500a5d238001487c1b9306180285438f80009bc69d7f48291879070, 0x180319c1259000861222a1af6570a6bb44ae0013781a67c9240026faff3412e8ee4780699f0f80009bd0c24148c938dccd79f7342ca25d3be3ba00ab729c56a734d39a53526b2582b8261768f8b06bc8d5192348ed04c000, 0x9909a871a9955ab1d330004de9666bd7f4308f0dcb714eb425a58203bebc577ab43266a8d225e50e285831ea3bc7c1fc265000300633824bc00137cd7aff3210c2494786e5b8a75a12d2c101df5e2bbcc99aa34895cb1277]
private def c_0_1 : List Nat := [0x3d0a1d36a6651238577183968a349d2c74cc00137d7f03446d1fa535442847a0a4b0ab5d832ea0682401fabc5c65b9448004de9b54381aafe9a80ea665e2a88c18a11e8a358303407eb61330004de0693691b47e94c40287, 0x4803e11e1b96e33da74275a133e27534b04077e70cf75e2bbe7d4ec3266a8d20e19f295e77579a114284c0004df5fe644ac1f0380f42594ca069330c647e46e5bcb59ed41ec9a7b5cca34102c04b20013781aaff322560e0, 0x19a64c0046a8d08386680041e0229e53fa9b07eb856f43401a3c02100083eb6c31ae87d635a0eaef0fabc45d8bf1500423605001a8bc40ad9108018013fd25e442068448d21182119a1004c0080009bc4c57f4b292c11245, 0x3e50c9700003e50c168800ad264e34d6458f01a261f658e002029938d30d932a17576b1c0056486f1c8fb2895331e15421a5760024f2a4550000f941a548002b4223532000f940c51200225c3642c994001f281696400021, 0x4000f941b6b8000f952b69e000f952a69a00202a59ad264e34d648d47d59f2ec532cc5a00005d907d702d14068ed98c21ad0cf505c6a67c0028ba0583ecf4000068f14b554331000b45702eca2f5c9760003e500976000, 0x473205c1000ac94d69b48a8dd1ccff53745ee060a23970200240d35702002b21938d2b80fac6869ad3e9daa86b8a9001236a58d7a3db64a6b4bdb8372700000025316e40029a5336e00000252e6c8000f94176bc000f9002, 0x6e0dc9a6b647647fa3a48a43c8623fb8000158e8bb4f6c864e34a198e0e81702d13ed5c9d90003fc802b23a0000d3e44c88430d900051769ed3c00441042335a780069ad3e9dd2ca5ed91a6800ac908208a1145f22a0a1fe, 0x6807d9701f58d0e0132c05474b1e1b2174b2cc5a6a996e4ee903c157808d11caa4a5b214ff4708fa879dd0008290891a3c0001081c0b7077400163c05ad264e1b2174b31a6b21f65c108cfaa098d081e54a997014b5c0b82, 0x77400002522a42e00002a8a5ad00005693271a6b225980b0d90bac76807d9c02e04caee9b20023fd4b5fbc7d8fea650f3b258e0015dd648f1212432a841289e354703ea8210d41378c881fb8003e5029e3000ad3590c9c69, 0x88000137a4287e00137d7f82e001fbbf80df0280026f4d2fe00026f4d6fdc005298cf1a29942f8607d5dd000ad264e34d3bac8d3db25190048668dd2da3b1e290299700ec9dd21857710a3f9f643cb823e9fe00400291c3f, 0x4df5fd262684d2b6e51a4e4ba3193981f5b00f01f3065d627d769aa5be4f0c2abe5985c0c28004de0c4e9834019109235824b9652518004df3ee684d680335269cd28a80026724688400137a42880b494dc410009be5fcbe, 0x3ce00137c42afe9a86981e1ca79c0026f4d679c728e50009bd1e27a0de0d4c28004de9a5344544b13ee731df5ca8f16dd94aff28cc2cc606abb54116f06a00137a694d13197583d078bee630004de9a53401db18b8e63000, 0x51813d5f84f0009bc774cf9a0a32688004de79c774cf9a0a30f38004dea51b88f7a1331a6780051aafcefcc60009bc7bc5405ca3027abf3ce00137cce48c34131a8c05d3981700030aa50f39850009bc774d03ce6e5a5a75, 0x9e00137a94484aa6644409c092d4329b4f402469ad20349a553ad32372b52987a50f32a599c496c024001e79a213e72a5809e00137cfb4c63de632e511965156cd756f5fe6ace50009bc8906f4d335c0026f30b3447b82e, 0x96732e664cd1a45894eab11a94180001a5733346a29d99a001378a39ce00137a4b4ac0013784f034b4131a944840244957f0debcd2b4ce4ab5e95601e1c2bc8c280030a13c278004de13d4a242013104dccd75a6b9656cc5, 0x4f4b952c5942deadd570004df3eebfa413beb6e6aaae5daa08b796f0011513d52a0009be7dd094f4dc6948009a20ba2a4e54b146c002414c74640003e078c120ba9487f106214ce5a6616702e54c12b52b28503538e724e7, 0x5d227d768d600eb7c1788e57aaf8b80070009bc1f57f9460cd2680711ebe4038004de13d35a3c07c9ea94ae5b28a840fa4255c77e732db1ac9c8a01295143580026f4789e97283e1ad651392a103e3580026fa533991e52a, 0xb283b939ce600e07d6dad85405014780003a3d96c0335140020bd06a3346d230072525c0000ee528358dc92977ca34948004dea3c948004df3406b0004de13e94ce64789e9728354d677d6dd7f07c90aca24e54207c0da7e, 0x542bec1d13c5eebac0026f4bb4ac0026f8a896272a6906a9065bd7f1a74180026f4d6089334b70009bc0d241aff322560f8492381331e818c8fc8dcb796b3da83d934f6b99468205809980026f09e9ae949dfaff109234d0, 0x4d2b413a27903c07156af25dca36bd2ee0009bd6829448402620d7f0df35d69cce4d32b579cc54e8b940f0e14ab601792f30005c145417a3346c27a46a5310947a4e25277e83454b294ac634e64b09f943adb5d606e518a1, 0x5aa00278cf2a5e00131942306efa51a779ff3ce8052c9e33ca970004de3b9b8ce89a14267550a9ef422764ee9f34b00026fa073f27ed049fd400002709fd3f8000819fb3f4002709ff3fc00081a0128c0026f4c6906bf8d3, 0xf53ce97ad59593622a52c96b2e25ccba976ae46a2924dc9d470cbc06023698a981e8ac2991ab5b27c5652af24c7c4002e350223e990000380c16d531000380f452c0009bc774a3a593427fad55aa00137cfc528b567ecfe, 0x4ee35279a9224f4bd6a9f153c0ed5f0320601f03e0004dec057e88c48d5fd3aa794783400d022492a9c8d8d24a68fd3bab90f43516a26e53074d6087c24d6183e0004debcd770d223698d20d7f4a68fd24a69a5ca3556a77, 0x54e024c1a8d55a1f08da3f18c9dc692874eab40680e15440f45229f5aeba8481ab5c6aac9e9f10009bc2781a0f861520d7f23694d1f8801a69a5682de57c3d01eae71a000137af35a098d7724149234abfa69a5ca3556ab9, 0x4ba3b86952a4b0b040026f4d4a7c0040a2e105d2aa49284ef9450004df3892480082e5c1452eb5290fe209f188533969a564c12b541ce79c92ce62ae54ab38ebd4cb546bca6601b99a294b11700009bc2781a30a906bf8d3, 0x51ab01a58e247c6ad56a90a5f3cd3501a4e961cb12445421e929cdc9bb36d798004de3ba83cd05dc00137aa75d600137ae70341f25ba4b5ce00027ac1480b9c0026f09e9ad60c424f46e53a8205e2bbc70ac10009bc27cd0, 0x860c9c69034a294f8094c72dd7e8d3096fe028b372369b4630ac160c81900005fa0690c23f18c9b47f10366ecdc0024182e0265b8d35ce9b575af35fa00137a41afe0265b8d353a9a56acf1038bc67b0ee9a0bb973593, 0x5612f1232751e6ad0100e75b23e8a0a9a9960013bab013f2f00023f4883465d80009efde0b8099734007c4a39ff2e80026f4792e40026f518a3000009a3346e59a469700027d8d65ca3ba5a800372cdeca4b30009bd2e337, 0x998345498004de13d35ac148028d43a540fb5fc7c26a4786e53aa77040bc5779aa2d6b525d88052694c8e0d1534a847d0a41a2000634cb99800137ccb0349048dd7f47f32c0026f09f4a4efac151e9ad3523f4892ec8e0d8, 0x4888fd3557956827c7ccbc60cb654b93b5f02780026f09e9ae949df48093922a4bafe3e13523c372b553a820696bc5779aaaf29115089e60c0f14b8f65f0234468002263c88518171d334000813026040027022644c002e7, 0x52c47271800568af89e09052b3880026f9bb374001aab18a8539a451493740016d2d6a3947000972bbd789aa4ead2c04ad509efde949df53e2346309e4e68fec891c5109404752f53536c0613b9b80013bcf39b6001378c6, 0xaf27c150d3300038427bf753e0766e27750f4a4ef8e351c6a922ab49bb38e9923f5b23e6998009c8fdd4f93b5105ac922544a638c8e29552c0c6990004df632720004de9a827a6b4a838e710a4542b649da8852a49018a53, 0x48f4f13328782e4a549a9f9b80752380088505c04a9f4f52dcf881ea78001fba4e48e91c002182c4528a6baba6800259cb509efde5c00953ea325d529972a4d3a9cd39077d6ab4b040a5d77af160c6aa66acd2da95167d33, 0x110923594ad8002051704d00f81d2f75ee002051704d007c0dadf5be00137a684d000137ad0a7800259cb809efde94cb95269d4efcc604160177af19b8634c91aa4ef4d15a2479bac1a991f05b34d0004e448a28695bf7, 0x5829516400057a2003f0905f228050ace1400016407e0fc0012801b97260d48250000b7e05170a7905d23249a36a5220a569ceb956988e95ac0262a49001028b84175fcb7d7baa1ad946d4a43f88333969a495cb2b662adf, 0x5be0bd2492999d0fe95c54a374652c24e00ea3e7313c18cb617da7e140290b500057ab64b51aa3569d5411294a0282660a0000a1d6c9aa356a093aabd2dc5a9284cb100281422c830690546c1759c2800026f55ab380004f, 0x3a081711de00013dfb96a9672e004a9f4313195f96ea520fdb8ad860ac0e7301d3e0760ef2e25e4aa9282ac31a649f89aa2dc0002613e4929400026f4d699c46249000b181a08c6002300026fa125b80040a2e14f134417, 0x29a7c01f13d55e99c0029f4bf05d2f8004de92124000066fddfc06f3bc00027bf753e02659d33a683de6896e9cc7781880c5c4b114e2495c85b4b70007eea7c0e8094eaa8c7ba494ce0fc7b2d8062a71248009700d14f831, 0x4b44a4a00c63be52c03ce656c9f95014d036280522ed31a649d596e0009bd2d25a001109232419f64a4efce65b6a700016a3bc13dfb97082ea521fc414ac92273cce5a62b45f0b04c097d72cad29656a62b6c5e93097faf5, 0x69adc9dd2c78fa5ba3fc1543082503c3c90699d57a1280c5b80022a443055578008414d5b8267000008033315331c24556969adc9dd1938d34ed0f2bb430c8027bf72dd05cb51703bc9a133d1b8849192729cad8a3e94d2b, 0x178c696300051402531cb71a6fe02fd6453eb802201a5a246c880fb668b1800002662a640334058f5a4c9c69ac87d9701f52dc7fa1ac3b43f0521e23958c8615dc854545b80046e9028916300000401a45564ad264e349f6, 0x6ab960b96a2e017029a8f4b10fe95a5a5b6502ca24e49a3185d1432b2555500a84fcc918701f15e035d399b0a6000cd9956ee66c0000433666c0000415e2bc002d15c15914529f01298e5bafd1a6111fc05f58c9b4630a6, 0xac864e3496e8d47d57018a53e77c27bf769adc9dd2d16e001a3753567d0881880c1f4c057d1c937f4c9641e248f335ea94327208da480c0000109c939000750eab06590002949df09efdd10aa4459252b24b9a549e803ce6, 0xa5277c298ee946a50948d69fe9193ad0082e1b949820696a7e99aef5e3370c54c635467d3ba3d21460599018018b601e3060726fd5a2c83ccfa8060005a2b80a19622b2e9cdf800a535a69d8026634ce6329958e8b24a19a, 0xa5691450a834c63de68d1b5186e67341757e9254f83f2da075622d80620600004f7ee00998d69a7644c7934000d1fcc9c69576a6563a2c92887a4fb4d6e4eeab216e8d47d568b708dd4d61c20b67d089154854430f210ae0, 0x12d427bf75a2b8122a609ce3de68a8c9ccb955faac07ec15819d43cc7c1820185e46a8c419f7d614c004e40300e54fc17a36959240a1030001fb97003aa5c1e0f6012b61504cf27e98c7bce666e6e52484c072002723f7, 0x4e0a525ea4297d2fe604c198731285cc598f43664d0e99543e88511a2544e8a51513f4596d08e11c0025a84f9a3399552504900025a84f0a69228d8f79a2a320bce6098925552500a60007ba8c4a0b89280007ee95a73a48, 0x14e5a84fac89404751b1ef345464179cc9242604c00013dfbad15c0a5004a56506b94b80a61729a12f88e2aa514c519a6c02380005309efdd68ae0490a5004a569c13997297014c2f179268036238c419f6f294000081, 0x4eea1cdfa455682866eb06a647c16ca490000304700c000238949b98a90fe72a5811c00027bf76800080347fad264e34abb662a6563a2c92887a4fa21ac85ba351f5a7614c262454c105c04d331ef3195f83f60ac0c4f88e, 0x58f4ed5dc7f4588864a21e93eb182780c11cfdd24c172d45c147c4248c93926a9c1750fe95a5a2522a0a015528aab9b3a5096c030001cd3913352800058d4a4ef84f7eeb45704b89672e549a7569608177af19b86a8c419f, 0x8d2030fac6a89e7d916a894591b90c43c55e8850fc15876824ff48311c001702d13fe7f64500c0007ca8b801002002b49938d3590010062dd1a8faae05a2030fe9ff91400800564ad264e3496e8d47d570002662a6403340, 0x4592410f49f4431f598c144728aa429fe58c13dfb9704d12442e16a82f04d7016e51f1092324e49aa72b60c61754ad2d129150500aa94500f3995b2505409f8ac81f01ae9db01964ac001379f268c940001f28105b800193, 0x9712ce99a491ef3442984c5caafd2283f60ac0c4f802000d000100100d592b4ac711d1fcc9c695768b24821e93e8863eb318288e5154853fcb1827c174ad46e1fcce0989812b00068000800806ac95a56388e8fe64e34abb, 0x309c53e2e23540c452a7f5b2af0638931185ad612d42764993b0180012325521b4492851cc969408dd18c9f098002b2569a7664e34ac768000800b3100c2395dc7f4588864841443c8e51547d93f214ff2c609efdd2b009, 0x12dd318530000620b839a360f80004f7ee5c13416a3bd05d4a43f88333969ae595b3157a03e074c0c1c8009672d65c00953e13dfb8f79a2a315fce65ca0fd82b033e0c100c248072060001f07ee3dd5f83f48aab04f8a1, 0xa2804a6396e34d7e81a1bf32d1fa4453abac6bd8d54437c0028a01298e5b8d37f0bf54f8a503431936a7723634929aa2100072722be5bc37c0028a01298e5b8d3252b384fa8d14a001378df13e000c283e51414c0488c, 0x2d8a75290e24ac002214170132b2962564f49925a01a5fb2dd46a0a1a6bae662484ee9200044282e0254fad55e24a57801d7f03969781a5fb36d2426db26a746328d1c49cce9a96276958004cb1a4291512480002046a8d5, 0xb1a6ad242d94ac002214170132b2962485429593d2649680697ecb751a82869bf85d73326591b4ee24d2993b5b44901daba49000150c4282e0254fad55e24a57801d7eefe072d2f03536cb113b5440ec1eaba24894d6611b, 0x5de6a9a5d293bead123cdd60d4c8f82d948e00046564034a292b2fd53e024630534da97c220d32364619b3f80d49900004f30abf52b0c64da069702d11f697c000df51402531cb71a62953aafd03532d1fa9d5d63547ca7b, 0xa56968948c628051403ce656ca813f0a0148bb4c42714fe0004604f7ef2e259cb948ea4d3ab4b040bbd78cdc4ec9dd3e0002c5591702d131450d38a760006a91d15f34eea5388000312ce5c29309efdd3a8209b89de5caf1, 0x9b86353baac294aec001623548e8af9a7760ab00008c474069452565faa7c048c60a69b4258d32364607f33b7f01a9550003271a546000ad081541800119591702d14c813e94a7c7ee77e0b96a2e077947c4248c9394e56c, 0x94329a40a058d0d3533b7257800106a835191a2352aa576000462aa09f4a5fb9df57705cb51703bca3e2124649ca7295a5a252318a014b00f3995b2a04fc280522ed31aab15500011813dfbcb89672e523a934ea08177af1, 0x148bb4cf98d75cbd40026f034906bf80996e34d34aa722017d6fae200046d030491fcce96f8000428222e2de00126251232598001122288dab1c001f2588812182c40007c902203864b1000004949219082c2000d9242a38, 0x2b2529d71d8000bdcb12b4602a1c50b063cc760f83f43b0000630bc158dfd80800488a86bd8a4568564a53ae5ee00137a065c413e94ce64794a93d2e506a974efd7f4b1650ac94a49cbd53f0c61782b1b7ae200006d39aa1, 0x5023853a0d29b079d1e0d31dc396681e70009bc378095a13c56acb09cc8f1790c7b1807540a810009bc774d08855fdb8d09528b5535cb737277d3a8205e2bbcd519f31a7613bb0148091470d79488a86bd9e600076122962, 0x4648d16649f5bd11a222068b8b88772945ab3422157f4d4798278d30969a42fcf1a5e070f3a814da3185e0ac644bc80005f09e068882df502001378d34d217c2781a3ce9d136cf32c4564a534a3ce0013786f01246c3e23f, 0x158c2c5d8786fecb8b28780002043c0780000103c0780000105d8bb0000683e11b18c8fd408004de819710ee528b54f34d05a013c25c422fb5fd3485f9e34bd4081c4da79c630bc158c88f38004df091623c058f0151d4aa, 0x24c4829821c0013810120200002101202001380ac1580000210e15800137a41afe0265b8d3502a9c3c0780009bd20d7f0132dc69a695ab3c40e2f15dcb98774d09ec9a82586c03564d4ea9051a4647fac0356685798c6, 0x2ca60cf8a8db18ab4159a14ea9dce999002cb65ce3f62564bd5d07c000b8d628e22d8a48d08004de3ba51ad59a13c697cff0393d28016551ab90b89782fea85e99242ca0004097f2fe000409782f0000db9c273300097965, 0x38e5c9e4172000a215d4da07406d509650009c08790f0009bd192068b879c0d241afe9a804cb70d812c69a690f0a1d3687c1fc46c620ad4a68fd858801584048cadf21caf83f03b07a2901c23e486c8d814f560c33ceeb13, 0x4b05e0bf81b726a85399251489515f0d427c4f14aa810009c0811020007c93784f4d74a4efac4834b052a240146346212464993412ed941dc9727352a00eab96da7e4b1364bf81b24a59550a7305e4f01d0a4100bed651ae, 0x4d6b107c9f0668c187e03c4d8b607b09152c001379aa4d413d3590f204a212a4e31c68fd224e22383e56c93b52aa5818a880001f4b5ad42f05fdc9a880009bd1e90f20413e2124e48d3412125db283b95ba5c9cd4a95727e, 0x3ab546c2f15de6a84f254b225b56a1782fee4c0e8003e49bc27a6b58906887d293bea1cb923d5035fc318464d40251e0f85aa6e678a754ee081a5af1354a21202452c491150a961f4b605126c2383f19a2df0009bd3504f, 0x91311a1d9f686479c3e04fa5277d35adf03ab05200c651e9a91fa449764706c2b09789193a8f356808073ad91f45054d07c0009bc468c651e8f11fa4403a361a5a7503a0013788d18c13d3590fa5277c8126a0128f11fa44, 0xb283b92e4e6a5401d572db4fc9626c97f036494b2aa105e4f01d0a4586bed651b238e5d5e502f0007c937c310349048d90b1f75fd3500996e34c222696661646c00080f134fd9f8864278001f24de8c9623c040d1720d431, 0x62e0bc001f24df0c427d293be07535a8747aa06bf8094783e16a9b99e29d53b820696bc4c51aa51066122962286551d30a30007c937c313eb0c2bbc1a5cf32e662871b013e949df58234535a54884919260a31001f66825d, 0x80b02d1a23a9548ca0d2f243523017c398888701089e86f170fb02f0007c937c8900cb1202a3a46906a05a1a9192a9193c086281a2e07c3ea27a181f686e8723d02f14690536d7f4d40265b8d30889a5538595e6318530b8, 0xd09250ac41468e917c141702e0000b844e8a873c46042822298b8000825064531ce00247c378e28250622d44d14c5c000845015152288e228c0047790c86644c8558401817c739428c03e0003e522403424588f0218ac7, 0x5028d917c3d8fc82503a338671114440443608513453586002314443f0a20004398f4a0503c6d88c87d1302141114d4080044a81e262810011ea3f2362ca0020a2c482d09296d6aa39468c9c571e600239ca990486644c81, 0x48cc05690929c01fd822d350b2b662912496980509232460028b806a314710d43e5ca95485111af45cd519d73d8785e8301000204b9973000012acaf7000012aaaf20010c60120485e80e16c2e464b5000238848b1051c14, 0xaff45c03518a3886a1f12305d3ee6830180365269ab79a53526b258156904380f21fb398b790a2e6e448882e00145c03518a3886a1f0ab1862dd318701e43f5ab8ab0009c07e8fd000010618c30009bebfcbe4852fe6729b, 0x9bc170091568f0619230009bc774d06e34254a4f69f13867d51700d4628e21a87c1c0790fd3be2dd5f9b037a735cd8c300145c03518a3886a1f0fd1e41c0851112e6e445b8004df5fc170ee52934055cce48c0b80026f, 0x176980002184bc2c12f00045a8763796f0009bd2582248a901270f8afe9e8dcb719ed3a13ad099f13a9a58203bf3867baf15df3ea761a535464870cf94af3babcd08a143840009883c80cffc2f1300010c47646c2624f898, 0x40b09d01c3085f29c200e10e03c87e8479f7341210ee1f0b9600d949a6ade694d49ac9626a90a2225cdc88470009bc7927a372a5123275afe1b9a58204d4bc577860086694d51924bca1c608a84c011c2c33808e0018c31c, 0x94e1004c47d08e8da0e1f340756e2d55c2de896254068aa8c5092098c01000002119b45c03518a3886a3c43e41a10102ca71c299ab8c273f42623ea1883c7e62f16f89515423a2786811c0026fa2e01ab8d18a3886a3c43e, 0x1dca51b8cf69d134284cf89d53867bcfa9d93e677508a153c67901c1ca068a211b4db64e79a8d55a11d3c95c2d2100002181603006332608e000108cda2e01a8c51c4351e21f20d4311d902d71aa354eaa2f2aaebde139fa, 0x9c0758400009bc108cda2e01a8c51c4351e21f20d0801e54a4be4853803f89297e92942a9bafeb4a672d395ac0662af42240cd25b009840cc0026f0423368b806a314710d47887c83502ca70809ad34ad00ce1bc28894, 0x4e03244c8003c0261fe898000010f20980001b83cb8c0fe0004097b0f20004086e0dc0000217e0dc000108cd08007a8b8470b025dfebd9132c302d8590260da24c527b8b6a988db1b46b5d1036000010ee0580009c076847, 0x3c2ff41b0004df45e8c51c0fedc684b9b080260774d0132a527b4f89c33e9ea0b01921cdc63bf0e83689ab6b7841c83f8001021c83900010247c6d0001021d03a0001021cc39800102478648001022c0580000085dc58000, 0x1e21fc0026f0423368b806ae34628e21a8f10f906a0584e80e1842f5282ad3ab4b05c9a861a8d64a9ac0f2f1313128d4b71a123ba684f69f13867d4e89d53de764f99dd422852699e2734de9b08847e62ab9b0800d83f9ec, 0xea00137d17a31471b8d091303ba682949ed3e270cfa0e4f5072879776e2498898000204900e50009bc774d052945c580c90e6f0d888720e40028b8e1132f0d960b01c20004091d1c2000eb9e17fa36c002700fe1fc00004, 0x5e26a4774d06e34267b4f89c33e8e69bda2e01a8c51c4350f8d80362022b03f8db0e41004b398108d55ad8b306c001378ee9a0dc684a949ed3e270cfa87ca34d8442a2f4628e3d90203843909872825c3ab5b0e400040875, 0x6b63283a8bb16626809b947b6d94648583d8385df813000010ab0e1000d6c3a8b3728c50648ca00021039897728f103c8980009c0778960009c0830720009c0650400009bc108cd5282ad3ac4a6960b9350c351ac953581e, 0x9c33ea8bd18a38868035718f10f906a0584e80e1843585e7fa3ec4a3f28623b1fa8388da2f2318aa0b93528d64a9ad3481e0a2bc4d48360801c84b013206a7536a902191bc86a5347e1e80980051a734dea7588486803098, 0x447842001300075cf63d00800013781a0803d1832f807a1601126604400135a6907b4c678858000ad17e2e80800028b806a314710d43e2e6444851b037a735e48360009bc108cd5282ad3ab4b186068774d06e34267b4f8, 0x87c7b06d836000206808220009bc108cd1dca51b8cf69a14267c4e19f430c0993a77ca34098004de084668c36e3424774d05293da7c4e19f53a2754f79d93e677508a142ac1726aa2e01a8c51c4350f80990a22364cb9836, 0x496a18e24b64dd61c598004deab49824213054dd609a000010af0980009bd51aad5533227024b50ca08e258c96ca003d00005d45c03518a3886a1f20a3606f4e6836546100cb98c7c21600000434c1000051700d4628e21a, 0x87c100cb98c7c23ac0026f042334174c60b01ea7301aa2e01a8c51c4350f8c61970813f2810224d46d17f89a1673f67f4ff4b83246ab004a60c46526b54e3d01eb061b600167ab42543280008149e3240026f034aa6644e0, 0x9fd3fd2e25b1944f41eab20f40013782ea2e01a8c51c4350f9210b3268260a43ac1de00137cfc4d60d1800c99ff3fa7ecc84963240026f0423368b806a314710d43e31865e250eb3a2711f126b0403b40051700d4628e21a, 0x1243286da759589084c153290ef02c0001036406d800a2e01a8c51c4350f820197318fc8650004de08466cc60b13f28102205c9aa8b806a314710d43e0f5398201973180692a8db1da324e20343a6a9d7f91b4a63bd56cfd, 0xa3886a1f1b037a734758920009be85cfb05c1ea62cad5a6b494dc401569e93aa8d4141e80026fa18aa6644e0496a19411c496d6314007a0009be810220423341751700d4628e21a87d3182c07a3ae7b0f09df4aa324e2034, 0x3ae785f70220009c06e0330000846682ea2e01a8c51c4351e21f205ae20ce5442845204c200b73063de702a90260013782119a0ba8b806a314710d43e0b142c3d4e608065cc625551a24a860b31de2687684000145c03518, 0xc04e4502e0122ad35518a3886a3c43e41a81653d024780880d18351a904202ad4529d65419731824a7e5039fb4127f0c99fe34c290673889706aa5b4d2a9ce9a3f228bfc9eab94f034a5b2794c2304508b161aac819847, 0x389b53a0bc180ca0098004dedc6848ee9a00267b4f89c33ea744ea9ef3b27cceea114280d26a2fa14934cf1038bc42f867080a753690422a3199fa821c4d2c2380046c46c88114684100002033ff0bc198004de08466d17, 0x3c0013782119a0b8048ab4d545c03518a3886a1f47841b5c502c273f529c09c7b914088773719ed3a061cd0a133e27501a9c33de7d4ec9f33ba8450a0670ca0f42846d1d9004354532dc3397d08e9a51fa449e217c8d8d7, 0x6c0002f8400440013782e0122ae5b8d34d29aa8b806a314710d43e53a9b5538ee6e33da744d0a133e275507b273867bae651aa427d4ec55ab00d81bd39b3e5a58369dc07a842f1a1438a78cf24a53ccb62cd07aad167925, 0x86b0c20e20046d1d8098004de08466d1700d4628e21a0271fc170091569aa3c43e40b5c6a8d53aa8bcaabaf741b09cfd4a70352dc698674d20788d9140451ee4fc1c3e680ead9fcab91d912c0686e8d1192098c01a88c344, 0x86a8801b0000423368b806ae204ea0542a8350e96c3e8f0814098000423368b806ae34628e21a87d1e102d51aa7551795575ee04ead425026000108cd24745c03518a3886a1f47841b5c502c273f404e3f8369510a114a03, 0x81d0260621e83a0d810c5045a8b24887a00106e0f415a5b01e1242e43400e060360421622822d4592442c000aa554606542a88816a2d47a91526a5225a968b2a60478c48e82c00080b12d079f789b0c8fdd6f84811c0043b, 0x82147111c1613145e8c09800106218c2f40706d6a0138041ea2ba004450d84c00085f0c501c024081620753a0f488e0b4244340d809c5712488a2587a0014b51ad4da9d068fbc57a2f462a7d1c12400217c3140700902058, 0x4703ccb2a378f001a0b2c41300bc51c3d4748cd04a075110122221f44d14c0402f0007c804008001225618068f14b6b551ca3464c02c5746ca044c0003e506c029938d3160fb0050007cab1d4e13153c028050010c601204, 0x46ee81702d113504d01c2242b011130a141281e1cc3345e86e30c530100bc0043d86e88512a598dc868508003e50644d0004703cdb216546f05a3c2c400c0be1123384226103c3d88cf00fc46605e0021ca8845e26000364, 0xb457056447090536c1753e0265b8d3088fe1758655e6318530c063a284002073ed112298080100005c2381e68663c48a46ee81702d113480c5089a00028503c3986686d12a598e4868508000f82e11c0f305e8663c48a, 0x48a2ad3b88d000b45702382b8588a1ba8156000770d688428427bf73729d4102ef5e2691a59a0354b82b218a9473fe8052914ca1c540be6f02243b89c16ad604207312ef14530001021dc3b8005a2b811c0c614c301bd0a6, 0x4670110fa5943b250385293beb457056411b39a5cd2a4f4b96834170c4a3d2c52bb28938630bf2b850d5ba874fc5685401b61ea84068a4750bb4d208d00028427bf75c1590770d68846e53a820696bc57798a3546905308d, 0x82ea7c04cb71a6111fc3350ca020005645cf331438a89962fd1c04fa5277c68bf7884919260d6a57650772b766f39a951452b41893f25861e06cae00d542ea0521a45da298000a12042354a43f4f4234000a109efdd1c422, 0xd921ec467807e223c6600c1f0004168488d4178000f82e11c0f305f29c4d3642ca8de0b478930b100342201026103c3d88cf00fc466010000b2a388448ceb23645c0b460221f43a0221ec3744a2345301a48246c7d914, 0x89089458c7291e865e047e14c0024f21a444964588004710891ac9e87b0dd10a254b32310d0a60008e2110f30f88650ac781307e230a0787b195e009a0007cabb8980008e2115640f881c469f83eb1ac3e0008771851988d, 0x37a6c1cc0be0005e08897371e2f0002e79982dc279020e03f468bf788539c6b0ee55c5e08897371e2e0005644700692091b1f64520ba9f0132dc698447f0cd4328b70008cd0fc218a6875134981660011c42246e8d453207, 0x4dea5121441274b4d72cad98a2e0003648f0b457023884559079c378e281cfb56e11b19c108b38fcf0247a2d4b22e050d292041c07e8bc98c2f8600c316600061a9487e9e861800a52aba82aee5cc30c0026fa06300001b7]
private def c_0_2 : List Nat := [0x1b8ad17e1411a2002b22385907a9f60dc000ac17c13b1a200027bf7a5277eb223898c30c600b855c3b864aee1acb9a210ca82e081a5a9f5e2bbcc5297354691832cd2dab3cf81ea3a8fb0668004deb00650004df3d864800, 0x5a2b816dce66963b86b44237305c1029f5e2bbcd51a43103446e1f060cac01e0ab5b03d9504dd27e2ac002e05a2b6e732ef5e2620d21aa1dc358dc84f7eead17e0fa156b606e03c27cbe86e00056aae4dc8dc000a856c8d1, 0x87ecdc7c24e1d63b9478c69cd4193f01b1da00027bf787e3e127564a56adca2b37a5277d1c2a55429ce7352aa0c0e92c2e9148571769a4310ea07580009efde94a464eab941a0205b8370001b737ae246880009efde949df, 0x5887f2148a60000211c0f3134b10fe416848b451bd2d4011fa4e2361340011c0f30110890882f134b81688a68f08650bb641668962448c40f0f510a591da2845b89a000b457004f2041c1fb8cd2f0444558d11b86e6ca0d6, 0x1c800129a3f0fc4100026f0349048dd7f47e3dc0024182ea7c04cb70ce34c3601a53a9b575915232bcc7734318c3591fa7b1c8389780e40007ca128f10011e23922245aa9249a1a1de0005321194285e3c235a5aa9059800, 0x4131a68bc631470ec1b2378e4a922e00646323c7210221e3f4831782fe5cdc810d0003f487d172054a6630c3180708db9b07324180001a48305d4f80996e1b0698671c8b9c8dccc1ee46129a871842006235f6524548210e, 0x975109272461ad4aeca0ee56ecde7352a2c057547adb4b03086311550e5025b0c46ea4740026f9aebf98025d2784540000813429a10211845015154295a32a44c1f821a8663922245aa9249a1a2240004c42280a8aa1ba0c, 0x53ebc5779a534e47d6c03c5f404596010104e1df2120022000021b5240000d792e104f9c9c88b6c62080000411622c0041753e04413be570e6bc088001f40c57d03c3dc7adfc91f0005ce8b97836e6c1c391e0014a4ef84f, 0x5dcb546b2e68846e46541708c0801a34b53ebc577b9a52e180d511c1f8c1966b342da2b04125459ecd9609f009aa86bca4569d2f0a604d0009c06608200013dfb8fda5277e8b9022f05cc8f2db9ccd2c772941ad10a0b820, 0x71225842000102484848004e042466000010268534a95a23c61042942308a02a2a86e83104c698c745c8947843201851c718ea8b50fc1f91ea922e1f846487518c341c813e949023be3f5fb91d0233185c1b7360ab8770c9, 0x2e6e403cb8f1982aa734b9a549e972adb82ea3d2c52bb28479270c62be4555b8c250e5025b15d188dd4550000f31e28b902a523ba51a941ad3fc3a9b91cb40084877154211ab0aa000dd1ad1091084240008412ee2cde3c4, 0x1acb9a211b92643281a020696bc5779a534ef9c9c88b6e6218005178f001a3aa311c813dfb8fd2054a4fc2a4155318618c01706dcd82ae1dc35a2141708c0d14fb9a0c04707e3341540028bc7800c3907ed293be40827978, 0x53ebc57786034a69c138fa062be81e1ee3d6fe413800a2eb601e2fa21248013be76a60b01380070e6bdf3bcd170424000043822e0000812f822c0004f7ef45e0f8fd2054a4034c61863005c1b7360ab9cc0ee192bb8431bc, 0x20487d520aa0e4218bc17371e1e445827975109272461ad0fe95d941dc1d15bb379cd4a81a9602baa3c2e2db4b0140610c6618455438af2812d9ba8270005ce8b97809efdc7ed293be4091891e5b7399a58ee1ad10a0b820, 0x42308a02a2a86e83254a098d345e10ca6a5277c26d648e31d516a1f83f1ca2e00643b0921a1f80224366302752ea25832cd3105b567ac83da7c1f6827000846115178f001a02a2a45b23d0cc7546239027bf783e3f6949df, 0x43f1711881123a0440000813429a54ca684328108c2280a8aa1ba0c4131a68b8ef43201a38c7504f09116a1f88507e2e0d687e7e10e8ee868ab80881100105e5c84f7ee0247c1b94ea0817789a940bc4d39aa696a7c040a6, 0xee271e904d0008c90ec8e058000f942804e0000409a95229859c2280a8aa1b8ef4188250cb641471d63880643e8b650c5c8c68c6478111c80440000813429859c2280a8a877a196c801a38a2d91e28e3ac374192a504c63, 0x1660265b84d51aa483a2ce056300e22754ef414e9ae65b2e71771ab25e7c53eaba01602c0008101602c00417432d90dba0a3849d53bb9902c4bded2ba5ac644922a10e800120c170132dc69bf800c50a971782feef8a3376, 0x1309060b80996eb3815a750e86dcd839910c0010cb6400d091620983ae7761d8c0389414e99ae09ab996caee356650c63f00e8000e9d2d38e7951bc24408759fd84d0009060ba530232190cb6400d091624775848d152008, 0x432d9003424588262b24463ec09d7024182e0265ba9f0971dd612345481b069bf80348fc628c650e2b5858ac2024659d10e57c4101d83d0702911f243604c18679dd62602e3408651a5e0bf97372002c002196c801a122c4, 0x5712ba5793a964b765a038000a881da6d9592ac1806f4820e09dcf353d3ca78086b12b8c102a754d3a2574ea9df3ae774ec9da0e00026d4824fce9ab8556a34105934c4218002bd5b26acb8af15c6a355383407000008c86, 0x4de0e01c0005a00c08d8d753a0e01eaa21cd63471aa7078acd7d93f062b841c000236a746bad00609041c0f954563471aa75ae0c6c4afb07ebf15a13a2c6ae01c000236a746bb0407039871aea070002560300709d572163, 0x1036601c0000232190cb6400d0916209887711a3bac2468a900421148305c04cb71a6fe14f81a0163548d91a53a9b575a7bb1a1e0634a3192bbac9c684893fd7328d1ae0e2800ca5446c1a583b07ae74712f639ee7805800, 0x1a60681c2874da2b46211b1eec2d299191004380590464602c0001190c8661da378eed9161006011091624857810d5144054232a91945c5491197ea4182e0265b8d30f13306346147e910058380f6a401c0004de0e01c000, 0xe81e0378003e54b4e119d3cb0903c5775881e0001d73186c1ec0780009bc6d86f0009bebe83f0002003ea9107000120c170132dc08c864331194fc3b46f1ddb22c200c022122c490af021aa2880a846552328b812c362fd, 0x1a6fe00d5648b87d825ae00163fd3729d15a3108d8f71fc94c1c10e8c31a15f1040760f4520ec486c09831e50de265898e12c2ef4058007f0af81da9f07ac19812196c801a122c48768dd52009958358a103f1dca356286f, 0xe8200b6a8e1ec94c7a8a24d81d00004f7eea7d2a24010024c522531f44714d0740000241c86f0008dd73ccc2e40e00024182ea7c04cb70232190cb64584018044245892163bbc086a8a202a119541b11943b46ea92232fd, 0x55ca813f17f2f0281c50a436f30a5b2be4d82008e28b10c000465293be13dfb83853f2e259cb948e10c31a7569608177af19b86a93b962488a843a2961c6a383d8860003e95f2d8078ac89e13e52a1ec0004f7eea7d2a240, 0x91905cb806851e1b52324e49a9a0948c61882b4284e655cca93f1780ee2d598327198049abb841262600027012624c000041bc24c0008c87802c2790221e0e1fb86f10d05cb51703bca3d2324e49aa70948c628071c03ce6, 0x13aa104c8001188ea5544d87813e9486f1fafdcef89853f2e259cb948f2e9498f84ead2c102ef5e3370d519f3506393b9622b291150bae0e84b8a58e3564a381e07b5b03d8ec9ef3a0f644c00011813dfb86f2048e51d4aa, 0x34656dda8320000c8182f6060001450094c6bf65b8d37f037c1da9f07ac1981256132068528c64ee348522755aaa9978cf13562812409a000a2804a635fb2dc69bf81be0ed4f83d60cc092b0990393906801c000319368c7, 0x10d27cf3c688c22600d28a14a37d2b01c5faa7c04a75134318520533e260cc826d4eea1c258d307aa347a11b220349fc0304a617c4033a0fc3fd1f24334274d6ca983564f53eab10645301600046c8c20a4a10640c800238, 0x13a7d44e80085b0b0fda0485f0c90189d000870012599228a916c239188c04c0001190de42abc470046532058d31a15508600023144ae08770d40140789b0f1b241454959202a654751ca1babc4732840880882a09c1645c, 0x3bebc5779aa4ee58950a440e838d4707b3e0c181e0f65b0245360f9ac892421aa40052514ca1a0e10923c0fc40229a1aa2d0baccc53000005590109f58b9144519e614c0005142e8cc7e051800464274510000432a91d463, 0x54800ab209814c87857a994350923c49840289e11a308912850345c3cc7d6234354ca8b44c0004392311842344e8e254ca567a27a26a0d1542bc0019f3551aa3418d3b02a8000189672e14984f7ee9d4104dc972d2d4fd29, 0x14d13603c943f02beb433d41a2a84c0009488e113ca915e002b204f7eea7c21cb8828a90012994341c2124789488051c22a952ccd138e70bb19a1a9f814c0000c2494392ce5c29309efdd3a8209b89de5caf15df4a4efc14, 0x4d83e4fa90009504c5304a0009bebf863674298000189732e027bf79669d4102f15de67d24a1c5273713b9aa6974a4efa9f82800ab21622b2911508741c6a383d9f01f2c181e0f6540b6048a6c130629d38c828700cb7230, 0x2c4a854fb4b4881d071a8e0f67c18321e3c466a4f90f0951aa341f63b2634a52e074810ca8a9675c0580b0000312ce5c29309efdd3a8209b92e5a5a9fa5277d78aef3549dd239625429103a0e351c1ecf83060783d96c091, 0x7ee9d4104dc4ee58a5caf15de6a9a5c14549592b433d47283634816928ec9161982a8965a6b7277412a351f513cb44c514374c05800162354634a53ad09400234818a5277e5ccb809efde59a75040bc5779aa5273713ba47, 0x9660613a8205274a4efa9f972bbd78b4b9b89dcb1244354a843a0e351c1ec4c4145495924a48c43c2be4f90f4ec10cfc2960c70ed0c9fe1543080048a430046430aa000b2cc32ca14c0000140789a91c4c0189672e14984f, 0xa5277e5caf15de6a949cdc4ee91cb12a16969103a0e351c1ecf8306078b625acba52ebe15000a98c3e5298a61ec2620a0021848b2028088e62cc0400044a724c14a442d2180417a370f380400002c00a03c4d48f2e027bf7, 0x1ec2620a2a44585520281044b2911d4aa46527e3e10f2fe852431022f0e400500089afde54c739428e8c21ce9482bc73c8e8def3232a1325c1ae23352324534083aa020000cd1989283080001697013dfbcb30309d41029f, 0x43c2be4fc7c4ec43c219fe52d0ec3180800000a2680887864c7e818a5213dfba9f9669d65cb4b3bf2e0102f15de6a949cdc4ee91cb12a14881d071a8e0f67c18329798c3e529976042d3c61016078b625acba5f0a80050a6, 0x86a804318004608ea1cc738448180b0009482bd1c49092e868080004b32451680a00091e5c04f7ef2cc0c275040a4e949df53f2e577af16973713b9624886a9508741c6a383d898828a900156480e0580443c04202a4a48c, 0x5e33713ba4713002031a2c4b30154ca1a93f25d12ca44748ca5500800105152002014a650d0100c727e552320c6000012a482804031a3a4ed0f202a2d92286a3c49f43228a1a8630000840142402c8e93b21280a8a916c86, 0x4648e21e49f8b8865b21023ce5e068cc296caf84028b238289328b21748b5ac8c700121623208144002244a140c260000024588712cc0553286a4fc9744b2911d2329541ac0004f7eea90014b89660625ca934ead2c102ef, 0x28001d501de18c9f8500a45dafdc0fc4256caba9597049b050012cc18e8c11d06393f25e02ae143c8c91c0ba45a23c4844957c201458cf878086bb4520c60008e21920ad661a8b2411214678005984463c0708912aa50898, 0x201cc17a3691894aae828a900106b014a650d4780c729057a384552a6028e78cc2f0c9c698d50f104219167204318000e145c7e9021782f0002a40d60294ca1a8f01c00441707346e949df48c4a67328f09e938b529c, 0x9292310f49f2b267c68a1180a8aa119f628b1a9d39f5310b446880033f052b246e86686640a385c508e351453eae9d689881a2002520af4712524ba1c1a0000010c79292310f23093e33c0000245887202c9f4748ca550c7, 0x458870aa1984b327d0f3b291cd35b93ba0951a8fac218268c46880082800831c4d19e34106c3cad0cf634a3901105c1cd1ba5277d231299cca3c27a4e2d4a70a00075407786327e14029176bf703f1095b1704b54aeb6564, 0x45800a268d55062bc6b0d70012911c0e795235800002ac864e3484a3ed1a04f0d500000831c4d01105c1cd1ba5277d231299cca3c27a4e2d4a70a00075407786327e14029176c4256d4ae0a56419e342b433d472836348d1, 0x9cca3c27a4e2d4a70a00075407786327e14029176bf703f1095b1704b54aeb6414458870aa19880a35c6da839482bd1c48e8e62ce1e46f04319509c46324535d88d700000ab21938d31a8fa89e5a2514c43a61b6000cc154, 0x4d00ea212b6a575b126c14ac835e4a21e15f5a102a39226836348de8d11a8a51f6846384acaf51ae0011c22792a384002058d2604fa9b382671dc69c8984af8b5880594f28ba8de00000831c4d01105c1cd1ba5277d23129, 0x9051b9120e2000046430e1000408bc3901bc000015643271a4fb14b13d1a0c6aac9188b0aa1981aa354002a40100e60bd1b48c4a5570d12fe43c0106389b4a4efce651e13d2716a53850003aa03bc3193f0a0148bb5fb970, 0x9e938b529c28001d501de18c9f8500a45db1095b3f72e096a95a4d8295906ad175063f4b98de1c80850648601839a380aa43d1f06a8001fa318ff43b38e0e1c41b09852d95f26c100471458e60010f070a6543038872000, 0x14029176c4256cfdcb825aa575b126c14ac945d418fd2e6378720211ce398550ec1a20023847c43c3b000002ac8b816880c28a62243271471284738001aea900403982f46d2312955c344bf90f00418e03c4da5277e7328f, 0x18d4ad2d12928001e732b65409f80f8a0148bb4318d71aa344c9c698d47d44f2d128a62138c8c458550cc0db0100006baa40100e60bd1b48c4a5570d12fe43c0106380f136949df9cca3c27a4e2d4a70a00075407786327e, 0x3b479468bff056cd18c8ac2102ec5a35d168000f91d3aea71cf2a373b4ffc688005a2b81450094c6bf65b8d37f037c1da9f07ac19812561328b06c06300000ab204f7ee0220b96a2e07781cd1ba52a3e2124649ca72b61df, 0x5988651c0a24ca7fd0c22d1aa2880046d44920240a081aa0000428a01298e5b8d37f037c1d81a5faa7c1eb066049584c91b4a629463277148a1c180800fc90ce9af927aac492128595591700a85a23ec224b854800a268cf, 0x8262d0004145480083580a020a64080003271a40428a01298e5b8d35fa9586328753efe06f83b07a0c00d3066042648da531001f91f09a3e227cd0d645c07da350a451a74d7c9b258d0f20a2a40042d03580a53286a3c497, 0x1347c44f9a151a00ab22e058c7da35063145198084943662d051000010a2804a6396e34dfc0df0760697ea9f07ac198125613246d298a518c9dc522870602003f2433a6be49eab12484a1652c6828a900121e15f27d1c8d1, 0x9292414ca1a3c30923c1d64330d5169c07f42d00024347cfe25c29f43c2e42db0a64232c843126744bc2fb9c93e0ac158003271a40428a01298e5b8d35fa9586328753efe06f83b07a0c00d3066042648da531001f91f01c, 0x8d30f0511f58d11a8258ad1fc0ac5a22c1a20ac0010b0b2ce468800514a7c04a6396e37c1eafd4ac290698c650efe01d830034c198109923694c4007e47c0704d1f113e685469d35f3590d60a54ee90c9eab12484a165002, 0x89aa0c058d61a119426a1587602c0022c514025318c74ca02c05800010a2804a6396e34dfc0df0760697ea9f07ac198125613246d298a518c9dc522870602003f23e038268f889f34290d469d35f24f558924574a92b2193, 0x8b91251622a465252484a453202c0043c010a294f8094c72dc6f83d5fa958520d318ca1dfc03b0600698330213246d298800fc8f80e09a3e227cd0a8d3a6be6b21ac0562953ba4327aac492128595051520021688b035c05, 0x1a002c0028a53e02531cb71be0f57ea5614834c632877f00ec1801a60cc084c91b4a62003f23e038268f889f342a34e9af9ac86b052a774864f558924250b2801494920a64f0a2d381091fd1d61440020a002ac802cfac53, 0xd71be3821914400005821010a294f8094c72dc6f83d5fa958520d318ca1dfc03b0600698330213246d298800fc8f80e09a3e227cd0a8d3a6be6b21ac0562953ba4327aac4921285950515200286b0ec5106b89aa0c268cf, 0x7f00ec1801a60cc084c91b4a62003f23e038268f889f342a34e9af9ac86b0158a54ee90c9eab12484a16541454800a26c075067e0578cf09b0ecff2018f82a85100054800ab200b3fc28a4a49053286a1247840202c0022c, 0x93e8ca5523a2301a99b010000a905106b01602c0000b43c0200e09a51402531c1454800ab200a53286a120af8f127d00a3089026250c5c5c47d6234354ca8b4058000168780428a53e02531cb71be0f57ea5614834c63287, 0x1298e5bafd1a6fe06f83b07ac098325613246c1580b5c0b44318441f604226c94918a0c57a3a2301a99b00800002d6880851402531afd96e34dfc0df076a7c1eb066049584c81a5c03eeb20440c6b188daa40040290d010, 0x1448061ac3b09a8764f84d0003891c22494921a46212144000f90ea1d30c84c800005136039f891e8ea0a4734251ca1ba0186b0ec0821d90b255062098b80ac004058448a0080008dd1c90900b001050015640100694529f, 0xfc8f8d09d35f3590d64145483ee0884dad081506c698d47d85100089b01cfc04f1be615450d37f00ec0d2fd4ac3193691b4a62953b8a4a780f4400300120704d09f3e2a1c3f23e34290d469d35f24f558924250b2983304, 0x93e654f29c77ac2640044d80e7e02781a30abf52b0c64da46d4553c47013413a0541b1a63446a0963f99d84d00000a26c074be7e29e04f1be0f4c2afd4ac291450091a60704d09f51a0686326d23694c403f80760c0f8a87, 0x18c9b48da5314a9dc5253c07a200180090382684f9f150e1f91f1a1486a34e9af927aac4921285949d56c9ab4fac180148f2301a98223a80b01e26c145495904ca5f3587e05128909b1ce08a121b31c900c358766f90ebde, 0x4eea1d821f113e1a81d91b230a35830304a62003f23e486684e9af927aac4922ba132cd82200f048b814489e09ae5e399b64251c900b6486b0ecee99037c875ef49f32a794e3bda01e000278df30aa2869bf80760697ea56, 0x5136039f89188e95236486b0ec084854251b80e81d0000920ba8a07346d6f83803a0740000997014c0c2935be0741200000523d1d40580f05152564a7813cc281a5142946fa560389057ea7501234c1e8c6148269fc26d, 0x4247fe3c80b0007d0fb4590700000821d8260ac0001d4330f010c558a47d0120008db1c50901d00000a4648f01725203c4d3f003d00c35876874078008292500148c0568e007c8f80f5924f81d3fc8063e4798e486007800, 0x1f122554031312851943c8b88e24fa190488b532c3790a79cfa20844cb805a03e07000236c714300900000a532a910d4780050911d40545a07500ae05a20900780001000ab249491923d1823a01603d702d10480ac1c437, 0x43b2923aa3844d2a41c00086a00a26c3c828a241622810c86240a384490540582c0000220a2a40055900580a53286a3c03880d132521f647083254c3c43209116c058a62cd134810160000580a532a910d478011050012cc, 0xa8b52443548130000f954710c000f954209a0029051d07c000040380170500156407289116a288eb2050c4373ed1711921d91c0e40000800559202a654750de551f64651701c80082800ab240689923cfb22d8b896629a99, 0x144000f9551132001042268682600008c8791c4088398ee0e40008c0051361e4145495921a82c0722621bc773ec04634d6840a0b00043b86b0f1b22654308a2225239028e1124a8928e010ec5c3ed1aa8d03e09a5baa254a, 0x4302611c22458f2a05a0c700146a19d4aa47525c054807c21826d45a882d0004a9902261043c680918c5a09800122a43ad14cb1a622c3a8874690b21946348e8e51d84504e902c77015684caf7aa628aaa2f2168000f9557, 0x18f1a4fb4374ca858ffa181aa8a240a2491899027d297ee77d3e4172d45c0ef28f8849192729cad94ad2d12918c500a28079ccad95027e140291769884e20b00000289b01c161f85a227a1e364828a92b22830729950b1ff, 0x160900522d53286932c9a02231c0002c879050012e001e0e51689804803c0022b4492844c00005896532a990720e4002e00590f20a56447403e02a2445a8ae1ac713fe8604c00f0002321e41400559226c07058278fc2d1, 0x86e38408ca182b215192cc8b8b7a4f9e78d11885e0390002305e01a5142946fa56038bf54f8094ea2904d0c60a6630c81974da0f47a30460c774eb9e17dc2f00008ca521c0810fd17877c61abf1802f85e0001180b21e2a4, 0x7c8e0fa5237003c407800878d920a2a40055901600f18e0e51d40545a8ad1249386b1c6121f83ea86235c69a474681f3801322faa9af7aa82897900f001568788be0002306382c878d920a2a40052a84c2594ca0e54ca1a, 0x42431c0000207113506c8f0430d50320e9430dd1d2120212041c8000430d4c9b640040d916a5980aa663c0bc0588ea50c6240c0e00044c94883016000828a900156487803e0344c91e0e0fb4938e31a54ca183ff46a52443, 0xf64b4e81ef3aaf5c640001195900d28a1be9597ea9f012318628534daa1c220d307a1b07a11b2202a1fc0304a617c403340fc8f9218c862055cb0b470be0010b2148f833c000218890d51d0c74240410648518e00222446, 0x8849192724d5395b295a5a252318628a8280514b00076d4c415015901c07db13a73383400008ca5277c27bf7ac8a7e5c4b397291d49a7569608177af19b86a8cf98a3509dcac96274e911509450e8ac87183c51ca816c0f6, 0xbe13c378c87ef05cb517051e1b43444248c93926a9cad94ad2d12918c3145414028a58003b2a6d4c41500b52b20380f99b74e3580008c8288e0014aa5495904c827aa7551790a25ef56d6885f09efdc644172d45c14786d, 0x620a813f0b501a07ccd9bf0be0004641454800ab205f09e1bc643f782e5a8b828f0da1a22124649c9354e56c4d14ad2d12918c3145414028a58003ce6654ad9882a04fc2d4ac80d03e66dd385f000230014aa828a92b22d1, 0xda1a12324e4d04a4630ae18a142732ae6549f8bc07716acc1938cc024d5dc20930a000046002955051525641ac17d6324909e1be0bc0a2d45c14786d0d11092324e49aa713452b4b44a4630c5150500a296000f399952b6, 0x4faac41914c0640004623809f4a5fb9df0a0a7e5c4b397291d49a7569608177af19b86a93b962488a843a0e351c1ec7c9f04a6c181e2975b03d8532f8396608bc93c370f382800011813dfbc4d3263f48106f41b05cb828f, 0x1001f91f1a13a6b657c9ab3949f5be1a310af98280001188e23ba2480a00a26a0d0a0069450a51be9580e2fd53e0253a89a18c290299f130664136a7750e34c1ea8d1e846c693f806094c4007e47c90cd09d35b2be4d593d, 0x3549dd1e962488a843a0e351c1ec7c9f04a6c181e2975b03d8534c65f072cc1178278d51e702604c00046238326085b201a5142946fa56038bf54f8094ea268630ae14814cc61f130664136a871a60f5468f4236fe018253, 0xda1a12324e49aa70d72682523186294000f3995732a5409f88f0b513807c504c25fec9c1d0a457c7280902960c1f5fe3847ba9444a8e812603984826000232949df09efdd1c29f9712ce5ca470cca4d3ab4b040bbd78cdc, 0x1e8c11831e53ba75df78290002307e90621e5ccbf8de0520004641400513506ca14711dc10abc91889202caa8768c603c35326d92b249f9315851355faba3402fae00651bc2804fa521bc810fd7ee77c134172d45c0ef28f, 0x828008078218760e226c8f41a0e463c8c95528630a2446301467c3704c9640780082803c1c8210040e2478c78c3112269936c8a92390260520980008c052069450a51be9580e2fd53e0253a8a41343182998c3206753683d, 0x43496649a2d0720023c49a4328ca3e03800003e0a002ac90dc130328492851c47790c02d00a19130b8168b4f878966b7193178098002994569641900086f2aa03c8f8e48050cae05a30f0fa0214191863ba134651f013000, 0x51a3d08db0460c94cf28660f14b0e24b666e0fce99ae248b657caca356759bf3fb1101f400078968198002194312282f80082800ab2001aa49644ca2494283502c3c11c8642800004c00a5500f828a90194a14712910a038, 0x3549dd1e962488a843a0e351c1eced8f93e0a5929b060280dc1e29710afce630e52cc619e88850006a8c914d7662140008c828834c9821548069450a51be9580e2fd53e0253a8a4134318574ac0a6630c199d4da9dd4383d, 0x9092662f45a0fa13c87bf710b05cb517051e1b43444248c93926a9cad94ad2d12918a2a0a01452c001d953105402d80701f336d99d394f04c000465293be13dfb86f8780854fcb89672e5238435263e13ab4b040bbd78cdc, 0x2123a10a31020000134140588ea028215480c916c938aa8690649a0700000148f0580c81600011803e0a2a40055925502607313603c8f9188502805f69f0f23e021326835194a14708910303882b01637c610528c40648a, 0x9268681c8008280421b80f878832394860640e00008c02003e0a2198e43841900f00003eb201043217c061fe0200001300f828a900156469f0f0109930588e90940502c0e226c0741a389008295c1268ffa0c8f91562f02b, 0x86e03e31aaa3ecb804f2018a52151300f000085074528b487407800004a920a0260210dc07b4f87864c1620c4751de0280b4608901c03989a83414c970160020a02601f0f01623a80a0421ba0c8ee02d122305480c916c97, 0x86718d550108aa278faa085a29920984fa529f1fb9df82e5a8b81de0c4a3e2124649c9354e56c4d02fe95a5a2523185414028a56803ce656cc3d5027e01a281388a45da03c0002b44c87500c750200000148c92923e03d64, 0x9901d3f9f857603d1bc3b40238a3921201e0000148f01603e02a3447526a50a3801e0023c00291f01e2680b01e86e4622f4fe804fc01d87687c078001191e00148f80e02eb249f92e8e11249a9292311a2cc46403d09016, 0xac905cb828f0da1a22124e49a9a295a5a18c3145405e28a581953106d42d82094d6cc53ca934c02c000022169488d51754d8340400000289b01e02c220989fcfc2bb01e8851549a8ee8dd0943b1c48040780000513611405, 0x9428e11a04fa52fdcef81653f2e259cb948ea4d3ab4b040bbd78cdc3549dcb12445421d071a8e0f63e4f825360c0f14bad81ec2997c1cb300608e193c79e0580008c09efdd1a0024752851c4158ee7f51226504281a30caa, 0x9327fd32b4f8de084c9a0687717814c5a3ec0324248a8740580d28a14a37d2b01c5faa7c04a75134318524ac0a660ccea6d4ee34c1ea8d1e8349fc30460c1983c52c388cde2a1d32b056e6cad9771368d18100002300123a, 0x1182841300009e074002594754a0014aa3f08061dc3511a1f103a164291aa37d1a43b5ac1f49f70149c0b52602c00291d25a480580000201e8ea50a340208e24d0100002311baa8005136b223447523250a384490563b810, 0xbc0001c8530a6000460dc0a60001c8500a0000460ab0a00001c841082000460cd0820001c8390000e0298390000243782c0700001588c4820b00041705600168ae004c0ac1300003a0ac158001182dc1580003a09813000, 0xa7c2d4000260a0fdd68ae00a61a03788e2d4254b8098280bfc5081f4e423c5580053e28450800056231268a10000e44c098000230758980005a8ef0950000ac4656c11c000529b90de0001c8680d00002f08c9741a0004b8, 0xa0321461f68d50dd0a0cc827085198cd0007d90443d9068586600046926a3c0024752840b2e05a209820850156320c9c364ca0440b0001180440880016a2d85b91e18e3200003920431c001f2a7a2dc000391fa2d8001f2, 0x232948d00000b00e0cf134fe04a051128000460941280000e89a134000460d319e0000e81c0380000e82c058000460aa154002b38024752851a4789348940b0cd3f08061dc3543e058000024752a91a2e05a209855841, 0x324694d50e21ca5887280011895c728001189dc710000723786f0001193706f0000bc0806e0001189d46d80007291c6c8000732cc6c00007235c6b8000bc231498d70000e46b0d60002325c8d60000e4698d3000340ef8d3, 0x4fc3d00003900e01c0008c00e01c000399cc3bc0002b118ca87700052937c758004df378750000723a474800118a3c74800056231270e80000ac4629c1ce0001588c48c398000941a6fdc6b0d71b03646db4b1b8bc5778de, 0x8e40306680047523250a2589b01eb19f8877178ff20140f1ca454841551844a3f71ca3987388e2d41b4740e92e01bd5b94018a319340a11d54acaeab61823aca68ee1de01c7a2a003605c7abb431e3b80008c70c3d40008c, 0x664038002701ba374000812ce3ec000811f43e8000042d03e8001732fe2d8771b0384e207b8000563d47a8004df3547a8003e42a0540001502a6188a80000e4878ee00158c0140789a03d1d48c0200591bca1468894770cd, 0x723f07d0000721d06e800118a1c498000bc118230007eeaa2b38024752a8730e711c5a84a86d1d03a4b806f56e6b8a00c518c9a0508eaa56514b02b61503ad880f51de01c7b8f4540bfc0d80e394d89f00fa12605c7d8dd]
private def c_0_3 : List Nat := [0x62000fc2374691790745a3eca31543f71a63b80729f1ac35c6c0d908c36da58dc5e2bbc6f1aa126388b124454237471a8e0f67c07c9db60c94c1e29714cb607b2bf3000c44897330c459363d11f40dc4db2b6101c407000, 0xf59e09641c000070081102000409e810200040cb11020007d0e01c00001c4ac1f40000ea8d1be0001c09f13e0004609f13e0000eaeb14a0000ea561360000e8df0e20000e8a508c0000e83706e000462fd06e0000e81a, 0x942032381f844d17a251f65191161d00e0620b01b8460e226c0e0cf53e318570db148269fc0a513e0f4498e2318674f883b23637d8230606094cf28780ccc025b0813a66b99b83f5b2be4921ab592b29bf1d60ec2207000e, 0x59b9016000012980160010ee2f2013ecb800800000403d1d4aa9188d226c07ac60400b2375503360ac779328590a34f01c0a5461f61991a80700000403d1d4aa4683363ba1402085a41d6380f1364601646f2660aaa8, 0x51864c07a3a95501eb183f4ca1982603f0008d10b2144cb20c3321f467012251f80cc000081f541104c330000051340728351803d1d48ca6e8d203d638ef0f4fb2e013c806340106c90d43e21f840965a68166e099e9b03f, 0x18a286959552965805c8ad6da1d8003f74583586b8d81b236da58dc5e2bbc6f19a1c4128aa04a0008b01882c03833d4f89a14a16c2591b1fc42d9c8660008e91a04c4729961b4778fe8e11bca08fc8542600000513407283, 0x9491e11bc3b3fd2123822701e0000144d80f58c07a344752a807283326a301f84c0ec8590a00c9067e2351f64130540700051864d1d4aa9188d2b1c7287b1fcfb2375c027a3f4683fd1c0333f7094398470e81d25c037ab7, 0x187e00700f5071a23528c3ed08d03c8f0988d910c364311cc2600000513603d630187e00748f5191a2351f682a82503ca907e7f9b243b86a87e02a5986ce05a6b8202cdc0260009148621b4834540fc0044d80e7e247d63, 0x5fedb8440660000e4898cc00128108c8a9027f840800a774e43e0003e54e03c0008d11a8075635187da11a0741200a47a364431ce4ac114b34d50f370764059a68760000380144dac603007a8309864c2600000513603d63, 0x9151d03322a11120c330004588aa46422422220005633fd22a3800289b01cfc46a8d01e03e28c3270161b21142b230408667ee3307704a1cc39c4716a12a3a0749700deadca01cc1434aca5ab615a3d4bf98171a7089bcb6, 0x15a0002600201d23eb19935181984400f86cb81109f687a1980008c1c22200028c0980080748f89b58c332e03ed1aa1ea0b44304e10c054661980028c0980080748f89b01eb19f88d11a8fb42341281c3b0058fe8de3f1fe, 0xcc0000780289b46ab58b516e0a40728394923e54c9794289d17c9480a8b02600000403a47c4d09819941ca48f022007a3715b2a650a2792923a3822c80b0d9178218b50ed072138ca03c002d15c146ab5826156140208f7, 0xa0106b917818e6dc56c989363b8e117f7141040021e87a7fcfec834331ea36a1d15a0023446a40e1980000f00403a47c4d80e2d68d28316f5ae520290988964a06644e7e100c988770d50e84c000b8168826156140208c8, 0x86c865b234d02cee855a2f4231cc5580091908133d376e14d855800098a300100e91f58e5204195289d04c948d48b0faa0880b04e10a330820000100e9481314600f91f58d12a389192521122745e198fa89e5a2098559f6, 0x114da4298002f0604638cc3906ddc58c80000e4680ad0010161122a1560002084c51803c0100e91f13603d631568b110c8c45f04639d35422d3c56b7002cd3648a1f02125905810000eea2737269a2b40004c32603c01259, 0x24c0d00005e0680d0000381943280043f9d23340026f9d030c0003911e23c0008c18623c00039114228000381142280008c55c228000c7198fdcc097819014c3406f2d4254740e92e14ad2d1ba280bfc5094571623c54138, 0x108d684e089716481e3b8e0fe1b80005e0a8150000380a614c0008c0bc3e02980018e33069bf790214c4508f186325770c019ab98e41b70de3287334b1b8a7c6b8d9068a5d788de742ac96698a3343889e1452aa5b5d2ac5, 0x1b4a843d8733e0c181a00035458950d640e6e98f1873000b81689d531050dd18730000e03706e0001b95f9c836ee7cdd8b810e1e4458776b41cc4bb89788258370007162c039b8e6b41fc4e3c70f2000c09787241d437079, 0x13607067a9f1743184d3f814a0f42205b1260ec8d8a806094d8b0800fc040004815a2fdc568d319831c1a0e757eb6d4f8531ac1a06b8d81b2150c097869637037395660bc5778de0e45ac2b98a3346a87125465e50cb10e3, 0x7f02941e8440b624c1d91b1500c129b161001f81a000020131465638d41d8331f682a040000410981e03e28c01e0080748fac604202c221568b110a3955f2664a0058ee7d90f9ff8d5244faad15d87f6400340620b01b871, 0x2e01bd5b940174286959452aaad8543671eb2d86400e0000d069bf75a2b814f8d61ae3606c8db69637178aef1bc628cd1aa1c4589222a11ba38d4707b3e078d643067d20f02a0005c00c4160370e226c0e0cf53e2e86309a, 0x5c2e9c482be2d6ae8119367be0340008c140040004809028200780000558c2628c0207d44f2d101c7dab900e000104260780f8a300780201d23e26d635c07da3520b82708519c0545887e4a0347ee150730e711c5a8740e9, 0x1c6a383d9f03c6b21833a3078a5d6c2a05f04cca83d574e08c0a34701a00069bf75a2b80058e61ce238b50950b83a0749700deadca00ba18c9a0508eaa56514aaab61503ad870ef00e3d15001b01a041b003a148664cb2ed, 0x8dad1caa85a02aac997a972f0afc0a0000bc1080a80002a0524f81400034dfbd6301803810c3c432b45701fd3fe02e0a22c58e3564a41343b1e406a9f1ac35c6c0d91b6d2c6e2f15de378c519a3548f4711432c4911508dd, 0x1a8055a2a6c22f230cc15474c03400039238054000cc4b358c0700b0110f4062ec18e34c56bf75a2b80feaa400501d4f8531ac1a06b8d81b21b86d8721dc209a58dc5e2bbc6f18a1846a91e8e2286589d33a72a83680a494, 0x1d0511c5630160221e80c0430f10caec5a2b80013f71a603602a659488e4664210283987388e2d4254740e92e01b437ab7280319340a11d54aca2ab60c83ac7a8ef00e3207a2a09852d80d810148bb55f18824e20128a8b, 0x134fe05289f9291b41e8440b624c711903e20ec8d8df1722a1830304a6c1c400f00fc90d1f0cb02ac38e99b35b2be4d593d37ce0d5892b250ae96512c3b4ff963c1343a41e3cb3472c0a80680003a6840a80003a18c0a000, 0x1560340056301c02c0443d0180861e2195a2b80fe9ff5d8a920a00289a03d1c00d0f95983c49a0520340056301c02c0443d0180861e2195a2b80fe9ff5d90500144d01a0c41603708c1c44d81c19e97c0a29f1643186d8a4, 0x8d5469418299348e11555a9009640a22707c08e37af243355222553a46265c000d00008c510230007caab0230000517b814000012ac014000b82b180e0160221e9ff018bb15241400513410c3c01aa321a2830522be4d216, 0x2c02a05cb660740001c8850820000e87d074000460e40680000700b010a920a00289b58d7000d3eca305aa8316e0aa3bc9a0180a4068004708a9064a98a689c150005a2b800700b010a920a00289b58d7643d0187fcfe80d, 0x42a059b234d0820011c02a952824150000051360380d3f003805808549052b1c158ee7d8ffa8c8690e85aa8315e2de4d0290682aa4520e425232554614588c602c5a074fdc770411cc238740e92e01bd5b8c51434aca2955, 0x820004c8beaa6052aa0235e40e80000289b01c069f801c02e0a03a1568e11520c4b30f0152834731a020a016c9205a6a1102c99c0b0000051360380d3f003a0a00b0740a941c684728321e22a4b28e055d63702e0840b70, 0x1d25c037ab7280319340eaa565395b0eb2a83bc038f454006c080a45da648cc3b1084001fb8d61ae3606c8db1b8bc5778de3246a8cc0e229a550b13b10880001882c03833d4f89a7f02942905920646c85b3c08400222523, 0x9421064121842529057a2a9291c02104100000a26c0701a7e00b46a507286548b516f4680700b01117a1eaa482880414c9a1568a913a3a4b32524746507c8c41d3800822ce3e042082000213f71a6110730e711c5a84a8e8, 0x10f21b22102c002b5d1a3260162bc364420380056300501e2680e828a900580801a7e00b43d8d51785aa8316e1051c415949268ff82915522a3e03442481a554614620340000289b01c069f802d1a94180e0160221ec14, 0x82d21296a27ad70aa8d20332715c02b5e46c1040000d58901da780683f1c80752d8f11fc0b19341a0a59ec760748da0e49f4068781a49444a0a40000d5890aa0a82767a64e1e4364420d0001f2a8150aa0d4340b4b60b029, 0x2e01bce8ab7280730630a90a6286959452aaad85cb0e1ea1588505424415dc70520000e4670570007c937b480a80004602b63e14c000391e41480000d58901da78068e03b02604c0008d90f49b8fb4b4260008e003562407, 0xa400006ac480ed3c030418e080e06a2c86c64d9eca80a40c41601c19ea7c4d3f814a16c2890323642d9e0520000356220381a8b21b02180ed3c0304183e83641c7044d128c9b3dac6031fb8520883987388e2d43a0228e9, 0x44f2502100001ab121e436458886068520ac000f90580a4000f903309800006ac480ed3c0341f8e01042605207f055018f181acf51619386c1040022707f20d0683f0000356240769e01a3805247089e4185200013029415, 0xd1c207a0383e084c99f9a35156b5d2d8f11f60e20d43b1da2f236084002b180d58901da7806018104261fe0ac64e8d56b0854b60b04100158c06ac480ed3c0300c0827f8260560430d61d99306907d06b3d8ec87e53842, 0x8467cd328420000d01480d58903e392020820001480d58901c032196c80d00000d58901da78060521064546e09903c1a00e44b4b639c1e4380a40000d58901c20c0f406132068428790d90db5e8394b42080001ab1203b4f, 0x6822006ac480f1fc2bd2d0ae0002b00567a15c001f2820158000340520356246e81a7f02600005203562407404861702006c801a37042438d720f52d08400014a1801ab1203a025c0801b20068dc8b23dc738734b512b5e, 0x71a1080053ba8610400029ac880c1a0003e50bc14800ad60168d0050001040680d0001080685701a00026059438034068000680a406ac48f7070fe00d0001082b82906822006ac480f4b42b33d32715d1aa2189616400029, 0x35624770230f41a2033f27d968a8c40146a3f56ba5a86a1584d2dc1051622540b12e29c6b423204210310580706789a7f02942491b1fc3442100001a868268411dc128660e61ce238b506f56e500e61c756c3d4c097f, 0x9bc0d26a01298e5b85b0961b02129d2324307fb380120011d22c23642c8c34108400006a590148b00500001b1dc088421620ca0a032000035620425c0d710052d4341302942e8565b810a3a45912c210008fd0d51004c, 0x5c10ba41c6b8c47fa168097ee0687308e1d03a4b806f56e2b850d2b296554b00b9188db4048007ee8e9160d61ae3606c8db69637178aef1bc6a8cd1a71c457caa16276c0680001d0120240008c0120240026f482026bf809, 0x5c10d9060579067f8048003e415c2b80032745e8c04ca8150aa0d43a89526a2d48a8e15c0051cac48680984b09800218c024090bd01c1d83cb502580001a03a96a1a014b121204d0828b21b49204264d071f941889c1b205, 0x3eca305a8b71791aeb720e40f0d8788114460c80000d0131fe3bc3d5c107900ac46c82ad4c8110550da0a021326838468bc45f16c190000145b96220383c0380000d8ef0f41900e434029620099205baa549144e80c2922d, 0xb2000f904b096000068098ff1de1e80e0648b5150525c107962201ac82ad4cc148fd0d5199f83eb22e35a2f40f25c2b80001a0d0fb28c16a2dc5e46badc81e08c201e288e0b0f35888bc5585200003404c7f8ef0f419034, 0x580706789a7f02942491b1fc344048000967d8052c484813420a8c40b1ad161f989680d68c92ad4fdc250e611c3a0228e90deadc630a90a74aca29550d29402c8550b4170250001180ad8d85c0000e05d85a00023015b1e, 0x84000e11c836e1082100022643c8139f0840001882c03833d4f89a7f02942d86a0840cc00013ae07e61ec664240ce450320010f63b8098fe15d162250641340080a0820196204b849078fb2033f2a3208c2040b1ac25031, 0x8490b9328213260d90284a857188f98320001290942d9007f8250004248524004a000034052c409a105164920035a804a024070d8c98133f309215a058be0ca3303318e3b86601a1ce1086008f2f0604bfb920640001c842, 0x28a5555b0b917a1687594d61c9c82c8ef03e0647a05502461dd8812000231bd8550008b01882c03833d4f89a7f02942d85120646c85b3c0a200006b5c83c8682500001a8b00484dad402a490415880c97041e82b4b512a27, 0x1f21e350bc01e0000683200a869160090940d0ffc1600688d4c87cacc0e9012030f11d912c368deb46540210267e514c5e8bf0d6250bc9151f428bf70883987388e2d43a0228e92e018837ab7280318548531421707552b, 0x402d91622993f02f1460664132a41900001b079702c45331e100b648be7e05e46a0240000680900a8b01921a024b12b20025330163c49a44b2864bca945e89e0a02a8be03cffae04027e1b246a17803c0000d8df0d10885f, 0x700001c8700a4000068090a20d0ff80f01c7da1a02a934a65011f988a0a80000d44e0a911d6694e0a8004780541481500001a03c072e083d055620ab004a663c0120550501904440f2864ba2f0a20022445b45e1100000d, 0x54237471a8e0f63e4f825360c0f14bad81ec2997c1b138c748c01747960e00000d16c149fb813406b45620e61ce238b50e808a3a43106f56e500630a90a61715b0480701687a8592225cc2732d6a02b0583910700001c075, 0xe226c0e0cf53e3186d8a4134fe05289f07a24c7118c3e20ec8d8df1a40c1298800fc90d1f0153a6b657c9ab27a9f55899e2b0525d7848000b1101c1c8be015fb8d3070a7c6b0d71b03646db4b1b8bc5778de354388b1244, 0xf81e0018343ff0d2228380620b01b8460e226c0e0cf53e3186d8a4134fe05289f07a24c7118c32e7c41d91b1be348182531001f921a3e02a74d6caf93564f558958292ebc5cb8533c0e0002c44070722f8380620b01b846, 0x6e1183889b03833d4f8c617436c5209a7f02944f83d126630cb9f107646c6f8304a62003f23e02a74d6caf93567153eb7d33c20df18380000364d00f01c88e5422905517d05c358bd12a2929958814501c1cacc02501476, 0x1c6a383d8f93e094d8303c52eb607b0a657ebe0e31d23005cde5b5104a094000392461380000d93403c07223acc02428a994051d901c035890711782a0061f03c45f95082d14c5289517a1a8488960e01a1ff1791f41882c, 0x1ce238b50951d0114749700c41bd5b94039831854a681423aa9594556c1707594d17a16877a720b23d00f82d032fa02a81731661c2a3ab28e064000d37eea7c6b0d71b0364300db69637178aef1bc6a91e8e22c4911508dd, 0x1430d47552b28a5755b0c11d6150a68ef00e3d15001b02ed85da18700e0000682a8be024288343fe03c0700593400d11a990f95981d4a85888090187845282e3b2d18070705e45289517a1aa2f9151f4240387ee138128e6, 0xf87d511ad1018bb1019fd8d889e5482500e0000682504c0940003904a0940008c1da0940000d0687fc5a8b71791e006565914a66b303a4302525383f7ee39637c341cc39c4716a1d01147497045a7d437ab728031854a68, 0x180000680751324d16a59406b4562005a5a882122298ea8021b0213f31780480001a0140480f00e86a9684d002028b7491082b1101a2d85c994c99f3169121090070000340780900a038288343fe0aa2f81900e1e14646a, 0x8b88ca5546342085a3948640a88e1f54045d50406000a7f5368ed200180000680709b24d4484145a0d12cc925880260b00c8a10d902d654048662fc7e3ec8762e80900003403c9345a9656200982c13420a893267e502c5f, 0x46c0321e00e430808ffc149148e5084a4018000022c201d23e3921001c0011ca298291c50000e0000128ba368788c0064a8aa1042179f68b88ca554634208ed172168e521a1f2294171280600000945e1e522a42032179f6, 0x940d0fb0054350591187c0f14681f00307480e0e00740e0123ba183ff11402000a46011c0004000012a8428950838fa42585f0c0fb469a2e0323b9ff88a8610148a84e8410ca3994885a02a244511b4020000087da34d17, 0x6880c01a230f81e0020133f30ae264378be848ff8bc9140100000d012b10252035a20d0038048990dd329ff4048b622c553ea0100000d0120150d2c482c88c3e0780061281a1f60091ac5e47f3fe80a2280400003404ac4, 0x1e0000680c00a0250d00453326a3c41600e02c015643eca305a8b71795ba35ad140e80650c9745f01516a1b0491c6229ff01c00006805012868022998f1590c98b516e2f22f9f641d1ac0600001a01404a1a00eb1025416, 0x40f1164b8244360380000d00a0250d00453326a3c00701600ab200c01d1321ba653fe8b62a8195d809650c9745e9fc0600003315a039f80320021bc4c0429940784b3eb5e2229f842c80a0b4224560640021a4454722bd1a, 0x82d1e24d00c5c00490083201c0850620e84516c46a2f008000068050128680229982d1e0062e04032680380e0231c61b22d01c0000680900a8680229993505a3c00c024b801920100f01805802ac899516c353ea27635a14, 0x8fae80fe44400e0011d23080b079620090000340222941c04cc982193f16e2d21d41a81541ca7950b10fca0985d125190070000100699316a2dc09c2458802c58a368f116c5e4934b28b40280001a014038094340114c80b, 0x2b45755b05c1823acaf8a762a3bd390f403e0400b8a4772bb4d380c0007c826009000034c9d1aad68b403a1a512964fc80700001006a2d41c014c98b516e04c1080746c02d621f95c10b9448094470ae55462acc8c85e476, 0x180c41601c19ea7c4d3f814a19c3511b228461a20050000111a3f70183586b8d81b236c6e2f15de378d51a434e388ae15f2c4ee40600000834dfba345883987388e2d4254740451d25c03106f56e500630bf4d02847552b, 0x1927e1cc5b43c8c8fe20d9551d91d22191a038000044388c22400c0000120e42b4600240000d00864e8d56b16a2dc0982186e838028079271c50d009446a66b303a5887e653ae085c09d04a003fd1da1d2364688ca2d4aa, 0x3025fdc9011000040430100007caa30100000100680532746ab58b516e04c0700a0101ad4ca364431e2028bc0880a00700001a01002813042b120b00e85c80cfcad183911a332364008363b00e000034022c482c04c049f3, 0x1a044c9d1aad60390d04d08204c0280a5890910282106c838f9c47822865034760240000680432746ab580e4341342081300a0296242440a2d45b82146e8862d49241c7ce334478565b8198ee19831c0d0e708430047978, 0x864e8d56b16a2dc0280e43413420d44a8a042a4549022870b754a00a0000200d00a64e8d56b01c868052c40420d809811025169103c69228011649243c05e3e42d3fc0440022c86c0850f21c8b48dd1047c89484c0b800, 0xe86911d668ec8090c2e085c80004c443e601c0000d0088d80600b58804e49a8900e80e2642b46001c0000401a8d802813438021624240190acb72304470bab32028ec0300000d0088d8042c402680cf9c2e0180300000d, 0x1a0292cc9345a0280000d00e64e8d56b43527c04ac40190700480001a01003805026b11019f385d0e5192129540300000d32746ab5a1a00e2d45b8135331e05e45b0500240000401a014c9d1aad604c10a3601802d62424, 0x32746ab58b516e0301603708c1c44d81c19ea7c6d8a4134fe01e99033a6881db0460c794f49dd7ea0300000909a104c9d1aad62d45b8d3018afc478421800300019316a2dc6380909a1046651aad63b8bc1812fee4806000, 0x2dc0040000d5894b5104244531d609a0000e000069930260140380909a104052c4019091019f340b0ba1cc624240140000d052b440484d08201c02813326085624248390ad028363fc0324521285d198fc80c00002426841, 0xf50be18a038048102c40ea300268ed42813032a1a1ea890760954506d4b513d470430baa4549a948b023c3646885a2e4854100240051ea380240000d00a0100b04d082006b522d9251410f544a8a042a454900f27d0e54a, 0xab100b00178d2450021c4580261ac4b9247d50f45c93e8d51bc7a3f8846158010007c8048090010c60120485e80cfe2009101603d00943946006473a3803912c2801200218c024095890d22382c03800540a3f50406000, 0x4355ae2bd1a0120000680545b0d800a2345359804ca894e8023aa098a71710e8090007ca130090000161bc4c4ca01c0000401a0156256a00324d44a2d06880e1b4925a201d0120083905a1ba364527da3ac5c43a00400004, 0x530711b43c4010d6389f54051720323242d18c0700000a01e1b00c40680968c71400030000058970d803ae080c8010b4710180000280401a0056222d89601c04a364680be0322340615a0e21a00e00006805002b1004c16, 0x230741704e53e0c4090610ce1000800003a078090008ab24e264375c02750a011434d7009232022000f941b93b26d1b012000b804e84b3eb0e91945f83c7e00880000a0122e4634640400000d0080140080c01e01d622d1, 0xe7f0080178f60440301000003400ac40270720b2033f888c13c398e681c0b80001a0150d56b9394691bc570260000280d00803901c0600eb810047142d0d400ac401803e0b22304e1f03c22b94e1580183a46c041049f5, 0x93f058fe2238e71ec1380644b0b851c6d88c8b5328070000100280d002b100380c01f05801a234561583e03a94e1e00720380c09c0843c46c8d24fa328c68261b81100c0ba3d8e50060000280d01c80d6200101803e0b003, 0x8fa8bcff4764231b619a2d40f194fa9f78a60400020483c03912c064691d90b43741281e30c603ee8ca2e00e00100eadd5cabd1eeb056101c00002ae00970b8faa6588c0300000401a014018165c0801b200158804c0bc1c, 0x45a0262580c4340da4e8921460300000501a01116c4b00e8d804803438059702006c8005624164462642b07cacc0e813d530f129d13d548a6bc8118140188ed0b82e09c0394f831024040308670800300023a9288120ec9f, 0x950030030000080883280c0000140680400605800ac45c0801b200746c870064358da7f014c033ea8c108a8c8b90ba11c4ba340181704e45403eb5d6553e0c4094a70741843384000e0000280d00801d1b00302cb8100001, 0x7ee3586b8d81b236c6e2f15de378cf9aa348388ac9622b8edc06000008a7c1881c19e1843389a14a1000600000a0100680706880d689f551946ab580302c801b200158886a0b22307559a0e00605c13a1f03119e04905bf8, 0x7203c078001180d4078001187980700000a03402001588a328d56b43505911d6694e01d01c1c46d170018165a2801b203a0680307308e0583a07486f56e318070a9a56568a295d126da06080c000232bf00e0000111b00c, 0x82d0711b21c8b900d0f2308a20180648541719807a9f01c0c40e0cf0c2269fc0a50924408d8fe674004000050088d8070d601c0000280446c3987388e2d40b0740e90deadca00d301c31a9595a56c3bc0794a1e8bd407800, 0x1002000001ac80240000500d090038000020080300000203401a9900a0000080a0060000280d008b100181600e80d012d14000041b43588d07004a360020000680400a00c0b007406b4500202068005621f551946ab5a1a, 0x208c91a4aa80a9fd16a013eb0d4088000060340580c0140380200500c03d460b516e2f22dc64465292332070200000500c00b25c0780001802a4f80e00002002236018000050058f002c0000801a0045880a0000100080b, 0x86a8b4e03fa022000052d1014000052e00180000380902004c0400301a02c0880c01403c092013ead921d8664662f232c5b40e028000130030880980002403d1c013000044028069480480000e0100100300101a01c05809, 0x19e0f4630db148269fc0a513ec10499f107646c6fb0606094cf088020890d1f0153a6b657c9ab27a9f55892b250b2808808010000008060080200700501e09a522324692a93f80800002c03809020034009d34026b8eb1f5, 0x40002f05d00a0000080f012018028087eea7c6b0d81b6d2c698dc5debc4d50d91ae378711625429106e8e351c1ecf830652eb816885031450e520040080000300401c00538a329540100000d006a7c1883708c1c44d81c, 0xe02c0481000200c068087ee364022013eb0d4028020040001c8020040000c4b3970a4c27bf74ea0826e4b9696a7e949df5e2bbcd52772c4a85220741c6a383d9f060c0f07b2d81229b07cd640860094c87045b091998fc, 0x11c0080000400c0080d8040000180100700c0001588c49801c0000400c3d00200000c01c63006000008028e900e000010051d00180000400a3bc020000040b0028000083ac020000063a8020000061bc0180000439801800, 0xc0140100900f00a0040100313000400002]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 666115 842400 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1854 91 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 842400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
