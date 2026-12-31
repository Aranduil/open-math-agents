import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private theorem hmB_0 : autsB_0.all (isAutWord 7 707360) = true := by decide
private def ptags_0 : List Nat := [0x7654b0007644b036ad9230368f923, 0x270630000f0630007664b0005e64b, 0x530630002b0630001b06300047063, 0x1002d18b1002b18b1001718b0005c163, 0xc01728b0c00f28b1c02d18b1003918b, 0x1c01b28b1400f28b0c02d28b0c02b28b, 0x1801b38b1802738b1001b38b1c02d28b, 0x1401b48b1400f48b1802d38b1802b38b, 0x496710005d4710004947101402d48b, 0x5d87100051871000498710005d6710, 0x41c710005da7100051a7100049a710, 0x5dc7100051c710004dc7100049c710, 0x520710004a0710005de7100051e710, 0x526710005a4710005e2710005e0710, 0x5aa71000568710005e671000566710, 0x496810004d481000494810005ea710, 0x498810005d681000516810004d6810, 0x51a8100049a810005d881000518810, 0x59c8100051c8100049c810005da810, 0x5de8100051e8100049e810005dc810, 0x5e081000520810004e0810004a0810, 0x56681000526810005a4810005e2810, 0x5ea810005aa81000568810005e6810, 0x596910004969100049491000314910, 0x49a9100059891000498910005d6910, 0x41c910005da9100059a910004da910, 0x49e9100059c910004dc9100049c910, 0x4e0910004a09100059e910004de910, 0x526910005a4910005e2910005a0910, 0x5aa91000568910005e691000566910, 0x5d6a1000516a1000496a10005ea910, 0x526a10005a4a1000518a1000498a10, 0x526b10005a4b100049eb10005e6a10, 0x5a4c10005a0c10004a0c10005e6b10, 0x4dcd100049cd10005e6c1000526c10, 0x49ed10005dcd100059cd100051cd10, 0x5e6d1000526d10005a4d10005ded10, 0x526e10005a4e10005a0e1000520e10, 0x526f10005a4f10005aae10005e6e10, 0x5e701000527010005a5010005e6f10, 0x51461800494618005eb31000569310, 0x596618005166180045661800594618, 0x45a618005186180049861800458618, 0x59a6180051a618004da6180049a618, 0x51e6180045e6180045c618005da618, 0x4e061800460618005de6180059e618, 0x56661800526618005a4618005e2618, 0x5ea618005aa61800568618005e6618, 0x456818005148180049481800314818, 0x458818005d68180051681800496818, 0x51a8180049a8180045a81800498818, 0x45e818004dc8180049c8180045c818, 0x460818005de8180059e8180049e818, 0x56681800526818005a4818005e2818, 0x5ea818005aa81800568818005e6818, 0x49691800456918004d491800494918, 0x49891800458918005d691800596918, 0x4da9180045a9180059891800518918, 0x55c9180051c9180045c9180059a918, 0x59e9180049e9180045e9180059c918, 0x560918004e091800460918005de918, 0x56691800526918005a4918005e2918, 0x5ea918005aa91800568918005e6918, 0x498a1800596a1800516a1800496a18, 0x526a18005a4a1800518a18004d8a18, 0x5a4b180051eb180045eb18005aaa18, 0x460c18005aab1800568b1800526b18, 0x5aac1800568c1800526c18005a4c18, 0x59ed180045ed180051cd180045cd18, 0x568d1800566d1800526d18005a4d18, 0x5a4e18004a0e1800460e18005aad18, 0x5aae1800568e1800566e1800526e18, 0x5aaf1800568f1800526f18005a4f18, 0x5690180056701800527018005a5018, 0x494520005eb31800569318005ab018, 0x458520004d65200049652000456520, 0x45c5200055a5200049a5200045a520, 0x4605200055e5200049e5200045e520, 0x56652000526520005a4520005e2520, 0x5ea520005aa52000568520005e6520, 0x456720005d47200051472000494720, 0x45872000516720004d672000496720, 0x5da720004da7200049a7200045a720, 0x51c720004dc7200049c7200045c720, 0x5de7200051e7200049e7200045e720, 0x520720004e0720004a072000460720, 0x56672000526720005a4720005e2720, 0x5ea720005aa72000568720005e6720, 0x49692000456920004d492000494920, 0x49a9200045a92000458920004d6920, 0x49e9200045e9200045c920004da920, 0x4609200059e9200055e920004de920, 0x56692000526920005a4920005e2920, 0x5ea920005aa92000568920005e6920, 0x558a20004d8a2000498a2000496a20, 0x5aaa2000568a2000526a20005a4a20, 0x55eb200049eb200045eb20005eaa20, 0x568b2000526b20005a4b20005e2b20, 0x526c20005a4c20005e2c2000460c20, 0x49cd200045cd20005aac2000568c20, 0x4ded200049ed200045ed200055cd20, 0x5a4d20005e2d20005ded200055ed20, 0x5aad2000568d2000566d2000526d20, 0x5a4e20005e2e2000460e20005ead20, 0x5e2f20005aae2000568e2000526e20, 0x568f2000566f2000526f20005a4f20, 0x527020005a5020005e3020005eaf20, 0x569320005ab0200056902000567020, 0x4966280045662800514628005eb320, 0x49a6280045a6280045862800516628, 0x4606280045e6280051c6280045c628, 0x56662800526628005a4628005e2628, 0x5ea628005aa62800568628005e6628, 0x516828004968280045682800494828, 0x45a828004988280045882800596828, 0x55a8280051a828004da8280049a828, 0x49e8280045e8280051c8280045c828, 0x5a4828005e282800460828004de828, 0x568828005e68280056682800526828, 0x516a2800496a28005ea828005aa828, 0x526a28005a4a2800518a2800498a28, 0x59eb280049eb280045eb2800568a28, 0x568b2800526b28005a4b28005e2b28, 0x526c28005a4c28005e2c2800460c28, 0x51cd28004dcd280049cd280045cd28, 0x5a4d28005e2d280049ed280059cd28, 0x4e0e2800460e2800568d2800526d28, 0x5e2f2800526e28005a4e28005e2e28, 0x5e302800568f2800526f28005a4f28, 0x5693280056902800527028005a5028, 0x5d47300051473000494730005eb328, 0x516730004d67300049673000456730, 0x45a7300051873000458730005d6730, 0x55a7300051a730004da7300049a730, 0x49c7300045c730005da7300059a730, 0x51e7300045e7300059c7300051c730, 0x4a073000460730005de7300059e730, 0x5e2730005a07300056073000520730, 0x5e67300056673000526730005a4730, 0x496a30005ea730005aa73000568730, 0x5d6a3000596a3000516a30004d6a30, 0x526a30005a4a30005d8a3000518a30, 0x45eb30005eaa30005aaa30005e6a30, 0x5e2b30005deb30004deb300049eb30, 0x568b30005e6b3000526b30005a4b30, 0x5e2c3000520c3000460c30005eab30, 0x45cd30005e6c3000526c30005a4c30, 0x49ed300045ed300059cd300051cd30, 0x5e2d30005ded300059ed30004ded30, 0x568d30005e6d3000526d30005a4d30, 0x5a4e30005e2e3000460e30005ead30, 0x5e2f30005aae30005e6e3000526e30, 0x568f30005e6f3000526f30005a4f30, 0x527030005a5030005e3030005eaf30, 0x5eb33000569330005ab03000569030, 0x5d8a3800518a38004d8a38005d6a38, 0x5aaa38005e6a3800526a38005a4a38, 0x5deb380051eb380049eb380045eb38, 0x5e6b3800526b38005a4b38005e2b38, 0x5e2c38005a0c3800520c3800460c38, 0x568c38005e6c3800526c38005a4c38, 0x59cd380055cd380049cd380045cd38, 0x5ded380059ed380055ed380045ed38, 0x5e6d3800526d38005a4d38005e2d38, 0x4a0e3800460e38005ead3800568d38, 0x5a4e38005e2e38005a0e3800520e38, 0x5e2f3800568e38005e6e3800526e38, 0x5eaf38005e6f3800526f38005a4f38, 0x569338005e7038005a5038005e3038, 0x5d6a4000516a4000496a40005eb338, 0x5a4a4000518a40004d8a4000498a40, 0x45eb40005eaa40005e6a4000526a40, 0x5e2b40005deb40004deb400049eb40, 0x460c40005e6b4000526b40005a4b40, 0x526c40005a4c40005e2c4000520c40, 0x4dcd400049cd400045cd40005e6c40, 0x4ded400049ed400045ed400051cd40, 0x526d40005a4d40005e2d40005ded40, 0x460e40005ead40005aad40005e6d40, 0x5e6e4000526e40005a4e40005e2e40, 0x5e6f4000526f40005a4f40005e2f40, 0x527040005a5040005e3040005eaf40, 0x496a48005eb34000569340005e7040, 0x498a48005d6a4800596a48004d6a48, 0x526a48005a4a4800598a4800558a48, 0x4deb480045eb48005eaa48005e6a48, 0x526b48005a4b48005e2b48005deb48, 0x5a4c48005e2c4800460c48005e6b48, 0x49cd480045cd48005e6c4800526c48, 0x51ed480049ed480045ed480059cd48, 0x5a4d48005e2d48005ded480059ed48, 0x568d48005e6d4800566d4800526d48, 0x5a4e48005e2e4800460e48005ead48, 0x5aae48005e6e4800566e4800526e48, 0x526f48005a4f48005e2f48005eae48, 0x5eaf48005aaf48005e6f4800566f48, 0x5ab04800567048005a5048005e3048, 0x5a4b50005e2b50005eb34800569348, 0x568b50005e6b5000566b5000526b50, 0x5a4c50005e2c50005eab50005aab50, 0x5aac5000568c50005e6c5000526c50, 0x5e2f58005eb35000569350005eac50, 0x568f58005e6f5800526f58005a4f58, 0x5eb35800569358005eaf58005aaf58, 0x56706000527060005a5060005e3060, 0x569360005eb060005ab06000569060, 0x526e68005a4e68005e2e68005eb360, 0x5aae6800568e68005e6e6800566e68, 0x526f68005a4f68005e2f68005eae68, 0x5aaf6800568f68005e6f6800566f68, 0x5e3070005eb36800569368005eaf68, 0x5690700056707000527070005a5070, 0x569378005eb37000569370005ab070, 0x8906201005eb38000569380005eb378, 0xb1062010a9062010a10620109906201, 0xa14620109946201089462010b906201, 0x9c462010b9462010b1462010a946201, 0xbd062010b4462010ac462010a446201, 0xb1882010a9882010a18820109988201, 0x9c4a2010bd882010bd082010b988201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0x9ca22010bd8c2010bd0c2010b44c201, 0xb5222010b4e22010aca22010a4a2201, 0xbc883010ac883010a48830109c88301, 0x91ca3010bd883010bd083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a30109c8a30109c4a3010b9ca301, 0xac4e30109c4e3010bd8a3010bd0a301, 0xbc8e3010ac8e30109c8e3010b44e301, 0xbd8e3010bd0e3010b50e3010b4ce301, 0xb4e23010aca23010a4a230109ca2301, 0x920c4010bda83010bd243010b522301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac8c4010a48c40109c8c4010ba0c401, 0xbd0c4010b50c4010b4cc4010bc8c401, 0xac904010a49040109c904010bd8c401, 0xbd104010b5104010b4d04010bc90401, 0x924e5010bda84010bd244010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbc8e5010ac8e50109c8e5010ba4e501, 0xac525010bd8e5010bd0e5010b4ce501, 0xbc925010ac9250109c925010b452501, 0xbd925010bd125010b5125010b4d2501, 0xb4e25010aca25010a4a250109ca2501, 0x92506010bda85010bd245010b522501, 0xb2506010aa506010a25060109a50601, 0xb4506010ac506010a4506010ba50601, 0xbc906010ac906010a49060109c90601, 0xa4526010bd906010b5106010b4d0601, 0xac9260109c926010b4526010ac52601, 0xbd126010b5126010b4d26010bc92601, 0xaca26010a4a260109ca26010bd92601, 0xbda86010bd246010b5226010b4e2601, 0xa25070109a507010925070108a50701, 0xac507010ba507010b2507010aa50701, 0xac907010a49070109c907010b450701, 0xbd107010b5107010b4d07010bc90701, 0xa4927010b4527010ac527010bd90701, 0xb5127010b4d27010bc927010ac92701, 0xaca27010a4a270109ca27010bd92701, 0xbda87010bd247010b5227010b4e2701, 0xac928010a49280109c928010b452801, 0xbd128010b5128010b4d28010bc92801, 0xaca28010a4a280109ca28010bd92801, 0xbda88010bd248010b5228010b4e2801, 0xb4e29010aca29010a4a290109ca2901, 0x6a883110bda89010bd249010b522901, 0x62c83110828831107a8831107288311, 0x7308311082c8311072c831106ac8311, 0x83c831107b883110834831107b08311, 0x828a31107a8a3110728a31106a8a311, 0x82ca311072ca31106aca311062ca311, 0x834a31107b0a3110730a31106b0a311, 0xab5431108b54311083ca31107b8a311, 0x8bd4311083d43110ab9431108b94311, 0xab9631108b963110ac143110abd4311, 0xac1a3110ab9831107b983110ac16311, 0x7a8c4110728c41106a8c4110ac1e311, 0x72cc41106acc411062cc4110828c411, 0x7b0c4110730c41106b0c411082cc411, 0xab5441108354411083cc4110834c411, 0xabd4411083d441107b944110b354411, 0xb41a4110b3d841109bd84110b3d4411, 0x9b945110b3545110ab5451108354511, 0x83d45110bb945110b3945110ab94511, 0xb4145110ac145110b3d45110abd4511, 0x9b965110ab5651109b5651109b16511, 0xabd85110bb985110ab585110ac16511, 0x83546110ac1e5110b41a5110ac1a511, 0xab9461107b946110ab5461109b54611, 0xab566110ab166110ac146110abd4611, 0xac166110ab966110a39661109b96611, 0xabd86110ab9861107b986110ab58611, 0xac1e61109c1e6110abdc6110ac1a611, 0xbb9441907b944190bb5441908354419, 0xbc1441909c1441909bd4419083d4419, 0x83564190bb164190731641906b16419, 0x9c164190bb9641909b9641909b56419, 0x7b984190bb5841909b584190bc16419, 0xbbd841909bd84190bb9841909b98419, 0xbc1e4190bbdc4190bc1a41909c1a419, 0x828e51907a8e5190728e51906a8e519, 0x82ce519072ce51906ace519062ce519, 0x7b8e5190834e5190730e51906b0e519, 0xab9451907b945190bb5451908354519, 0x6b165190bc14519083d45190bb94519, 0xbb96519083565190bb1651907316519, 0x7b985190bb585190ab585190bc16519, 0xbbdc5190bc1a5190bbd85190bb98519, 0xb3947190ab947190ab547190bc1e519, 0x9c147190abd471909bd4719083d4719, 0x9b167190731671906b167190ac14719, 0xa3587190ab9671909b5671908356719, 0xabdc71909c1a71909b9871907b98719, 0x829062107a906210729062106a90621, 0x82d0621072d062106ad0621062d0621, 0x835062107b106210731062106b10621, 0xbb5462108354621083d062107b90621, 0xbb946210ab946210a39462107b94621, 0x731662106b166210bc14621083d4621, 0xa39662109b56621083566210bb16621, 0x9b586210bc1662109c166210bb96621, 0xbb9862107b986210bb586210a358621, 0x9c1e6210bbdc6210bc1a6210bbd8621, 0x7b948210ab54821083548210bc1e621, 0x83d48210b3948210ab9482109b94821, 0x9c148210b3d48210abd482109bd4821, 0x731682106b168210b4148210ac14821, 0xab968210a39682109b5682108356821, 0xbc168210ac168210a4168210b396821, 0x9c1a82107b988210ab5882109b58821, 0xabdc82109bdc8210bc1a8210ac1a821, 0xbc1e8210ac1e82109c1e8210bbdc821, 0x829272907a927290729272906a92729, 0x82d2729072d272906ad2729062d2729, 0x835272907b127290731272906b12729, 0x7b947290ab54729083d272907b92729, 0x83d47290bb947290b3947290ab94729, 0x6b167290ac147290abd472909bd4729, 0xab56729083567290bb1672909b16729, 0x9c167290ab9672909b967290b356729, 0xac1a7290bbd87290abd87290bb98729, 0xb3549290ab54929083549290ac1e729, 0xab9492909b9492907b949290bb54929, 0xb3d49290abd4929083d49290bb94929, 0x9b169290731692906b169290bc14929, 0xb35692909b56929083569290bb16929, 0x9c169290bb969290ab9692909b96929, 0xac1a92907b989290ab589290bc16929, 0xbc1e9290bbdc9290abdc9290bc1a929, 0x829283107a928310729283106a92831, 0x82d2831072d283106ad2831062d2831, 0x835283107b128310731283106b12831, 0xab5483108354831083d283107b92831, 0xab9483109b9483107b948310b354831, 0xb3d48310abd4831083d48310b394831, 0xab5683108356831073168310ac14831, 0xab588310ac168310ab9683109b96831, 0xac1a83109c1a8310abd883107b98831, 0x835493109ca08310ac1e83109bdc831, 0xa39493107b949310ab5493109b54931, 0x6b1693109c14931083d49310ab94931, 0xab1693109b169310931693107316931, 0xb3569310ab5693109b5693108356931, 0xb3969310ab969310a39693109b96931, 0xab5893109b589310ac1693109c16931, 0x9bd89310a39893109b9893107b98931, 0x9c1e93109bdc93109c1a9310abd8931, 0x7a928390729283906a928390ac1e931, 0x72d283906ad2839062d283908292839, 0x7b128390731283906b12839082d2839, 0x9b5483908354839083d283907b92839, 0xab9483909b9483907b948390ab54839, 0xb3d48390abd4839083d48390b394839, 0x731683906b168390ac1483909c14839, 0xab5683909b568390835683909b16839, 0xb3968390ab9683909b968390b356839, 0x7b988390ab588390ac1683909c16839, 0xab5493909b549390ac1e8390ab98839, 0x83d49390ab949390a39493907b94939, 0x731693906b1693909c149390abd4939, 0xab569390a356939083569390ab16939, 0x9b589390ac169390ab969390a396939, 0xabd89390a39893907b989390a358939, 0xb3549410ab549410a35494108354941, 0xbb949410ab9494107b949410bb54941, 0xa4149410b3d49410abd4941083d4941, 0x83569410731694106b169410bc14941, 0xbb969410ab969410a3969410b356941, 0xab589410bc169410ac169410a416941, 0xa3d89410b3989410a39894107b98941, 0xa41e9410bbdc9410abdc9410a41a941, 0x4b1820003b1820bc1e9410ac1e941, 0x6b182000631820005b18200053182, 0x639820005b982000539820004b982, 0x4aa020003aa020006e1820006d182, 0x6aa0200062a020005aa0200052a02, 0x63a020005ba0200053a020004ba02, 0x4b2820003b2820006e2020006d202, 0x6b282000632820005b28200053282, 0x63a820005ba8200053a820004ba82, 0x4c3820006e3020006d3020006e282, 0x6538200064b820005c38200054382, 0x4990a0004190a0003990a0006e502, 0x6990a0006190a0005990a0005190a, 0x5210a0004a10a0004210a0003a10a, 0x4b90a0006a10a0006210a0005a10a, 0x4c10a0006390a0005b90a0005390a, 0x6d10a0006510a0006490a0005c10a, 0x6318a0005b18a0004b18a0006e10a, 0x5b98a0005398a0004b98a0006b18a, 0x5c18a0005418a0004c18a0006398a, 0x53a0a0004ba0a0006e18a0006498a, 0x5420a0004c20a00063a0a0005ba0a, 0x6520a00064a0a0006c20a0005c20a, 0x5c30a0004c30a0006e20a0006d20a, 0x6e30a0006d30a00064b0a0006c30a, 0x64b8a0005c38a0005438a0004c38a, 0x4c1920006e50a0006d40a0006538a, 0x649920006c1920005c19200054192, 0x42a120006e1920006d19200065192, 0x62a120005aa1200052a120004aa12, 0x5c212000542120004c2120006aa12, 0x6e2120006d21200064a120006c212, 0x6c2920005c292000542920004c292, 0x6e2920006d2920006529200064a92, 0x6539200064b92000543920004c392, 0x6c31a0004c31a0006e5120006d412, 0x5439a0004c39a0006e31a0006d31a, 0x6d41a0006539a00064b9a0005c39a, 0x6c2a20005c2a20004c2a20006e51a, 0x4c3a20006e2a20006d2a200064aa2, 0x6e5220006d4220005c3a2000543a2, 0x6d32a00064b2a0006c32a0004c32a, 0x5c3aa000543aa0004c3aa0006e32a, 0x6e52a0006d42a000653aa00064baa, 0xc000000040006e5320006d432, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x14c000001440000013c00000124, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1dc000001d4000001c4000001bc, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x61c0000060c00000604000005fc, 0x7740000067c000006740000062c, 0x7ac000007a40000079400000784, 0x9940000089c00000894000007bc, 0x9cc000009b4000009ac000009a4, 0xa1c00000a0c000009fc000009e4, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7400000a6c, 0xadc00000ad400000ac400000abc, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xef400000e9400000e8c00000e84, 0xf3400000f1c00000f0400000efc, 0xf6400000f5400000f4c00000f3c, 0xfbc00000fac00000f9c00000f7c, 0xff400000fec00000fdc00000fcc, 0x101c000010140000100400000ffc, 0x106c0000105c000010440000102c, 0x10a40000108c0000108400001074, 0x10e4000010d4000010bc000010b4, 0x11340000112c0000111400001104, 0x116c000011540000114c0000113c, 0x119c00001194000011840000117c, 0x122c00001224000011c4000011b4, 0x15440000133c0000133400001324, 0x168c000016740000166c00001664, 0x16d4000016bc000016ac0000169c, 0x1704000016fc000016ec000016e4, 0x177400001764000017140000170c, 0x18ac00001894000018840000177c, 0x199c0000199400001984000018bc, 0x19e4000019d4000019bc000019a4, 0x1a1400001a04000019fc000019f4, 0x1a3c00001a3400001a2c00001a1c, 0x1aa400001a5c00001a5400001a4c, 0x1bc400001bb400001ba400001aac, 0x1c1c00001c0c00001bf400001bdc, 0x1cdc00001cd400001ccc00001cc4, 0x1cfc00001cec]
private def c_0_0 : List Nat := [0x3b0df8000366e6df4003d17a4f4d0437c0001542b0720000d82a855000df1beb7e142154006e8e21cbb9b0360aad8c5c8d51eaf741b000e5dc437e6fb37a75c9cba90aa0039b72ee300d82a8727fe0d8004228470916d422, 0xdb7b776fbf9e30fe4006d8db7b776cedfe67cd788718000d639a7100000db98ed9000d636bed8001b636ced70000db6bb586b00001b72fdf80003939edd035b7d80006cd9f7400073d08dcf00073ae7c954230001c9be37d, 0x274f55ea1bff660002a873f64003d7fb0078e5fd88000aa0dfd8000e69cd850faf0000d9c07360000d9bff34000c598ac2fe6200215c29854c561500006dd139780006dcdf97000844dfb7dedfe300037e3f9e61b7c006d8, 0xf72003d783c8310581ea2ff6edb7dc0006b0567db80006c155b9bd47aa821b97b57800dc1e3bff6c1582dc04f6c002144213b2c5a0f7b60008203c3bf079ed2144093b2a96037b50001543c0730ac16e0e7b4001b69fab7c, 0x7b2dad35ee6001b8b726e6dc8002166ea1f25d5acfbf0010b216874dd40001b6e9dd5ba4007bb37bef7df0006b1ef3de800752f74b8fbc001b636d3f93afeec003a86f84e9eafb67a8820dfb8b7cbee56dbdbf7400116fb8, 0x7020dc9d3c7f840002afc280af901bbc78306f9d722a37ee25f20000aa15be0c2876dd020bada72ca91fefc20000dc2b3fef820002a8366c6f75d4fbf0e6dedbfb7537c285f26e77ee763724280afb989d3b6f80000ba9b1, 0xd82aba97ba5c7a2737de64e5b1959de3bbf76eecdd3ce7a36d7e75d1f6df3be91b779e74adc1cf7a66e1e7dcffa6f4ee9ff01ba3806f41ce163161f25d5f27c20adf061474082ee59152a474aff56d3e4000157a8405, 0x155fd3b506e4e9e3fc4000157e185676b0149d15a781f0c000367b8ffa147c262c3f20f3663b20f1e6b8b37c4e8e193f759f0c007c03b8369dfb61079f08003db7fa8bbe000006cea5ee971e6ef9377738ddbba7763e4, 0x7fa9b1523a53b235dc4fc6000c587e40f548e2c9f3a74d870df77c7000f620e1be62df15d740f4549b1f7ba72edf18000360b6369b37c40001541b3c1f861cfe20568120dfe2c0d07857db336b181f0c000360f03f1b37c5, 0x78215a13bb580bf101bbc78304e9ddfc7f900e0adb646d22f7e200062df1607fc80000d9edbfd1800edb37c70000d82abc16c6d95ba3806ddf0ddc85684eed60283778f063e27c602e4edc4bbd1f205c00055f8c1cfe3bdb, 0x74ff200005506cf19d0bc10aced60283778f0609d3bbf89f1fe40382b6d91b48bd78c0001b05b1b6d9be200006cf07e2428773f0de37c9f94d981d85a7fac5be2c1e78c000600da1f8f6fe500006c15c6bb64f920002a836, 0x2e205fe637f6dedd45093a6cced4600fc3b0dae0495f27eefdf200078d0a3e67cc0001541b3c17730241bc0582ff2c2d3661803f1b595f77e0709fbd7f980001b7c762c3f3e2b667b90781db8bf90f5de69d9f960009f9c3, 0x6f0fd05eba073ad905d0a16f2d95ba7c37e60001b36d6c6fc9fab7637c285babd76cbf0dfa00006cdb5b1bf24d8301fab766cc8a5170a182805df98007e4fcdfa26b7e40001b3e437ad8c5cee9dd9bb7776ef451bc5e0ef3, 0x846f1dbabd76ee0f0e138bf980001b4286c6db5f9c236f0d98603f30000d9f93f47eadd8df0a16eaf5db2c23174e81c60d7f84f643ac230000d9b1bf24582f5c4ba073ad905d0a17ecdd0dfbf40000d9dcb6d6c6fca04bf3, 0xf936d6d77e70a1b1bf2dd3bb376fcc7baf9cb89bede6f5c0e159de1bc80e00006cf9deec287e502514a2e80bf340e3e8f80d987e01c000070e17c07d0de83bbe8000efdc58fcf9a0001b3637e49b0603f56ecd98df0a1, 0x78cd940bc15549f29ca0170000d9bc3e91f8c59cfc2c8521e07b3677e60001b3f26f2dd4df3e80000d9f26dadaf0a1f981c6f0fa211bc12e2fa4bc31674f0b02d078700070000366f0fc9eebe72e26f9f4b750f0c5a163e8, 0x1f84ae15ba073a1cc5d3ea02e0002abf20b701615bfd0e60f1f53c037d08c0007862d0b20280006cfa1bc05b74ef6c0bba97ba5e00b8000aa0d9bc3e80ad09e1181778205c0005506cde1f405684f08e02837830d8df9971, 0x1f20f1bb3d9f9a16104bdb79a1e1f400006c155fabf66f27045eb894588aa0bc1806ee7c003f23889b06038b7eae7cdf22e174e31ce80006cde1b30c00380001b0557c8fcb6d6d76c6071f405684e05fe63a97ba5c611b66, 0x16c2c4217b23e5f20006bad8c9cb9d0001541b3e4db5b5df9017272db5ae81c73ae7cdf39e7d02e9b13a0742e305e92a06e0f1bb38b413bc1edc0d0b61ce108170001e03abcdde00001b39d038fc8df0ba6c4e81c60bd, 0x7f0fd535ef20000d82a81c0eafd5fb37973e2f5fa3c47ac0dcdfc187128a9f200006c1540e3f273c2e9b3ba07422f5bb0a16eef93780757b235e13c280ac1d4003db7fbf0117a2d831bc0000550b0f91ec8731f23de173e4, 0x73dbb376be4dddbbf78ef3de9bdb7c6f9df5ef0dea287acf05e217176aee9f9b7f700d9db78a11acd9a048c01f8dacaf93e77ed9c0005506e15a04bf30000d82ab9e7e4f91d4bdd2e2fcf790ba6cee807cc2c8521cdf2000, 0x17ee67e60006d6f6cbc7ca000775b092b1b6e65f2000142f75d4a297eedbdf236b2f06c5ed9dd6c3f34958db2bee15b78003868bbe6be400028614057dcced9d297237e9af7136b71e57c9f92b716dbc0005506ce740bee9, 0x7bbef09cf37e88f5b9c739e8db80acf3ae8fb85e273be91cf3a573de99cfba6f4ee9ff301bbf30e7025e3c27ea1efe1637a1f25d5c781e37ee940b80006cf11eb3dd752dedbfb806ea287dfb6f8130601c3e4f9470db092b, 0x4d870db1bf5172e3c000b9e028a1aebff2e2dcc000360aa05f7eefedffc01af7bce03cdf81bf2e73c139d706e77c1f9e73de7c078df3c96e61cdb38000aadedf507303c0001b055e2bc500bb9d6cfc4b6bf11db62e76eba9, 0x7e50b1b701837ce9dfaa6c0300001b35d17a9b383374142dc1ac93c74e16c2d428e0c0001b35d17a9b104370142db89f38974e8b1151dc811c18001597ff014b8be9e06002029711ead760280006cd79b937871fb5c001c4, 0x7ff019160180000dbdb35edfbbfb7ff006e6fc9be1bedae061ee0180000d82a856f6dbf77f35e0b6f4dc7bdb030f45e92080300001b7b6dfbbf9af3d3030f21dfbdb45effcb88f56baf4c004057ff0be0e959450c543bbb5, 0x854e79c83cc1eadcc0036302e355b38006b005c0b80006c05f7eb5edfdbff80367f6cdcdf937c37c061bc8170000d82ab5edfbbfb7ff006e7ed9f937c37cfd5363f6dafc0daeb9fe0c06039878f690addfbdb8503d41e2da, 0xe62fb935ba7809ec1e040f4550420c4162ec8b3dbbb17e24ffe6b8b70c3e9e8800f63ebdcf6d87fcea03c7b2f670abdd3f9f7cd9db993a71ef1df2c0607a8b1febe70b8e3c007af7fc1e1e3bd707ae2dfe9dc5b70a1c7800, 0x707ebdc7fb40b6e9de8fb97fae3c007317dc9add3bd17a5ec0afbd3824ef4dfed72bceef831607e2f04e0bd10005e381c2b859ecb830006b05c78180082eefbdb976777b5c0022a54b05de980081e8a952c187a4001ee072, 0x368ecc0483cfec3903ae6d05c1c7cc001cc7dd0be74cec1b50574d8f67df8006b4e187e0c085eea5b6bb00e816535bd9f74000510a16ddd10000366e3cf80007980bcdc0035880b014000366f1c1c000366f3b5c0035b, 0x27e4e9e1821000ee9dd95a829cc5e6fccf743f383bd085e8247d7ce042084001bd752fc5b6bb00b2f65fd9bf042e281080006cdcbe7000f742f87d3a67610bde71d94d8c59ecfba000e19ae8fa79df31ed3b837e165ecfcc, 0xacdc613be13b3f30000360abed9be1be6e470db593f772158eebe3f98001ac036dfbbf9be7b66bcdfc51372f746f8e1bf26d62e51413f71a501dc9d83baf8fdd00006cde5b60b94504fdc6b6b389ee8003ba776568af821, 0x77e6fc3bb71f9e0002ab5806dee82d856144dc1be7b60f2f21dfbdb2e20f01ea6c76b061b493a076eedb893bf9e001ac05506deeb7eefedffc01be7b66bc6f9f90b9e028a1c6bff2e3f303c8a26e0824e0bbf0790620483b, 0x7ea9b3dd00006dee851370f6a821b8fcffa0ff43c0770f30bfda8000780f41dc18fa00002d85a851f3c00036144dc3e67baf9ef703c7b577edc41e03d077063da8006b00d851370f99eeb7eefef69f3dffc2f4500f5fabf6, 0x2b2001ac036dfbed9be6fedffc01b8bddf79c05f91be7cede7794236f0dc40035806dbf77f6ffe01ed9af7ccf6adcbdd0b9e028a1c6bff412710b8b706d64fdd43bb3ba4f9b8fd17b6dc40031677a5d9df038fa20001b378, 0xf784e4bc1b1f94565bcb80000de6144095b4ed8afbbf27e771ebb790001541b38d6e4f1debb793b882213c080acdfdc0076070ef5bc8006c2efc6d92b2bee15bc8003bad85df8db256e14afc187c8a91b90006b0564b040a, 0x1f4d681c4168300e91436d04200398fbf6d608607c2f8203f01c35d6d40e9153e47b21660500006cdc5bc38037adadc68b973cd987e12b7b6e81b23791b61d8d89b0850ee604bba5b457cad41e81a3d9f20006b0dadb8ba9, 0x74ef47dcbfd846001fb3f54d7b5dee7070b6f6f98ba7db1b6b9bc2f7e21dcbb73e37eef5163c1814d6a05000e62ef4bb0bb1f4d7c1c82171650205000e62eefa20216b6d849fbcd410825eb821001eff98b6be0e08607c0a, 0xf7befc0039edb0ea3d9b8f6d62f9d10b97ce355fcb7cf9c4e8e13d5f7800211fb2854e3dcf7b40e4dae1126b17cfd5d10b91abef7da80071ee79ee40a0e508a11b6b4d62f9f73a2172355f88177521d8bab69846001ee05b, 0xdfdc33e6709e15ef0006fd6f9bff84700e0bc0b827cc000d63827040000db8070000015784708000d637feff0001578670c000d637f6fe0000db7eefd000d61ceb9d000e7bdec28172369d17ca000e7bdc8be7fae886e0b9, 0xe71f4bdbc082b68b5debfd77e76b73000e69cd82bfd2000e3dcf7bce69cdb6bb6cf5edac5f3a2173efdfc8d5f7b0ab75172f78001be37d275efc0038f73db6211fb2855ed5d47b3f781e3dfbdb7d9c37e505c1b8e777eb7c, 0x7f60e9acb5f277f58000593b2d7fea8004d656d16b997fbf4fea0001f6fbb98fd3000d600c819001ef1c7b9ee69b5fd7b6b17ce89c10b9256dedc0ee61b83542cbb47f3095be37d3b1b98007afe69ef5eeba9e5c1d87e6e6, 0xf941e02e36773a7789ebbf6e0e241c8190000d9b83700002e46abe770400373423f650abdaba8f78e3dcf3f984d0977eb7c5b5bf9d3fcc17ce89c10b92563d5f3b8185cfb40cf0de19c2fd87d4830e2bdbfd66da064007d5, 0xe7b6c38ff79b9a11fb5f650a80ceda7eaf8135f0774e1e3ea0d5f7adc40c019000d600c018001bf77f3a27084a86d7b77030a1c69de27aefdb8389073f50006e6847eca157b5f78e3dcf019704e89c20be254e9db5b81, 0xf94b6bd8be58130191638f000f73d93e67ece79fc0b94d908df2ada846001fec1c45efcdcc423001ec83c3736b6dcc0042a73c2e5d10fa1f70bb81b5d6e26f5b9b92274dcc0042a744e0dc20dae06e9e173ff1f48bdfeb8f, 0xe39c87907247804eb92b90172355d4f1000015792724000d63767b5000d6376f2300015791f22000d63917200000db9071c000d638e7190000db8cee60000db94423000065fb39e7f02e5ee3a87cdeca1538f6e708dd3b6b, 0x7ece79fc0b9744e3c3942284e05db89bd71a8a211ee6e53c6f8cf1de3dc7390f20e45ec20b415458a941d3692ba56dc23afe21ecbda3736b70706d37300108f736fe829bbb7efb0e47cd7daf10dd3ca78df33e33b678ef1e, 0xe05bf77f704001bf5be6ff275c01e037de05ec382709e0bc23810006e6065fb39e7f02e5d12db71e369d33da7cc16db5a6c74af64b9b8f000dcd6d8197ece79fc0b96b6e0c2d85c751095f2b6773a705be3d4274e3c00019, 0xfa0169fe85a0000d9bbb770000d9bb376000e81d08f7e660001b3666cc0001b35e6bc0001b716e2c001fc3a74d8e99ed3e60e4ed3828fa62ad6df7078e10001fc26c7ec2e60e3fdf648bdf738d2e7eece23aee08f2382800, 0xf80ff6082a47bc0005dbde83cfec2dbfd7b68ad158006ee35def7bcfa0ff56dfcf7bc001ce8171b3ef0003f273c2e9d0ba0254d99af3d96ec289ce8d9f7a1d79a800742e8095366dd1cc799c2fe063e5ae8766ec2eded377, 0x744e8c5d22b000fc9af39e175ba1d03a10b44a9b3735176ddd158777bcf6a110d70e50782d0007e4e785d05a742e8095366dd10bf81bde0f2d75b681717a365ecbde000f786bbda83e2ec2db76de0289b6bde001079fd85b, 0x814d79fb3f54d7b5dee7070b6f6f98ba70ee5d9b28bb6c828810f06272fc5e0bf47bc001ac1392720001b3646c80001b3656ca001f97160b5b638beda6f86f9e03d46faf57db2081abf381e3bf7168ac7d42f0f30142d000, 0x454f67db3c0719eca14f0385d074394016ce05dca2db1f4f6e0e80083ab6dedc241f6d9dca41d001053d81b127eebbdb1be795eca164057fdc0ceec2f7b70907d367729ed8007b07d7eca02bfe7c6777db0000abf0602800, 0xe49ae117070b6f6dd3f31814d79ef42fe061e5b6b9d02e2f5cfb641420860ebdff9b0401e05a00057be6c1d3886f4ebbdf7be0039b37427c821ad36a6dc70a0ec1d001075e0978e070ae167b283a001defb72c1053d8416, 0xdde003776efde30ac00055df10a400055df309000172e04f7c003dcf5e16df7bde7b6ff51683c820f780042fe06fbdee05ae621e5f735d6da9ac7a8bd6bcd90de8a1e6cdd02d9bf74eef60e839f9af780005a7b9b5dfabf6, 0x83105bdbbde001ebc1e40f072571acef8000fe1b526c2ece9f788007bcf73d787284416c2d3db7fb0701e3c0f700ed5222d6d503e0abf82e65793622f6d2eb9da411144f7c9d7036bbbe87aee973ded6127238530af7b6f4, 0x7dcf7010f037e2705e83d63b04e9d9bb3000f48afbd2000065fb39e7f02e5adfb1f68f7b80c0bdde8a0deb8d8160037ef00dffbbc003dcf5e1c82dbdeddfcc43bbeede29add39766b42ec7d6f8717013d83c081e4fd153bb, 0x829cab8d3cee5ad9c1d3bd410f5b7ceffdf20001d3fb0ae165dbc273b1bfc007366e9ec01d40fdf2001ac72c79c00398bee6d8f4b9a3de7b8feddefd237eeccbb42f79c4ffe77cd73a167dec27382761eb3b3000db39a731, 0xf9dc0010976e050437f8007bdf39b67347b8168bb1b085eff381fcdfa4e741d41771af90ad1d7708ec9fc8d6dd1c0800703272fc5e0a2ce0000398b8a77c3e8bb6f9043bfc0042ce06d99adb61280f41e093ff6e58211ee6, 0x1ec0afc04f6c0009fbcd7ae823d88006e1f390413f7abcb0007317dc16810857362fedd9700e09c00007317dcf782d734fa4085fdef9e000e1160fa6bce6c5cef9001cc5f73de4d6e9de8f346d8f49d9a2adfe6fde693f, 0x7683038238d37bbfc006f17b6ff517bde7b816b9a072df2d6dda0c0e08e34deef90008bcaff2c7806f49fb8d6c23037c8007bcf702d7317ddbfdf7bf8de29b1d397675ee9b7c872e01cb0defb16c3eda07a2c822e347e6f1, 0x7b48a387fd2829bffd81bd71905a0a83a6d2d7cad9d9774f589d7000000db876ff000fd9fc0b97de3e9fef0545eebdc6ef9f76711e43af001bc5febdb7bcf71f7bf84d88bdf76f90e9cd9b5072dfe57caf418df20002d35b, 0xf6505202f0e0000f43cbfde0a003dd9c43b7f39b83890f00e5fec0b000065fc38f74e9b1b9bf673c2e5d107276902c953aff650a9fd41cf603e87dc2e738e6781b1654bc01d78007b2d75fabee1f6e8dc38be2543e9fc3a0, 0x3b2d7dde83ae1c001ecbdafa4e836c387746d75d3bbee1cea5d80596d2d7cad9db724f5be0f0e001ef0df1c37d6fdfd90be81ee2d177c10009ad363f87ee6fbde00074fc38e27cedb46f787000724f589d1be768fc9f5a28, 0x721f57e0bd77064e9b9800854e9d17bfd1f50bb81f0ef82001feb5d74fc158b70e4d69b05e3a97f0fddd80bf4563e9ed7d677df51fdbbdfa476dc93d6f83c380003a2b6d67ea0007fad75d3bd9e002fdd18be2543e9ed70e, 0x73ae401d415712569c2381e060746d3a67b45cc7d3d977e7680e8007f0fd8defaf6d69b1adbfd7683e87dbda79ed8be901d7ca074001bd389f39c7800032fd9cf3f8172e89b9b8f74e9b3843af7b8ea1f2fb21af02db1b8d, 0x27c5ddd33fd3b9c20001bd6e6ebc007bb272ea5b9800f5edf7e713f03a001cf0197ecfe05cb73e69cdbd7b6b4d8e3dc681d7defb83a019000065fc373f5edad363f673c2e5d135b254db39a22845f08f73414e53c69fc9bd, 0xe8bd7f36e68e7914423dcdca78d1bd73a0ea094152b4e10d8f037022ec953a56c3f482c93f840f5c3a20877bf04003a2f5edb36bf34032e79fc228847b9b94f1a37ae741d41282a568afb84363c0dc092a6c24fdebbd0, 0x2b2001c6f08e100039a019daedb3847c16f60e9d17af721f5db08be254e59c4b81274569b13d77810547d9bff6ef6dd48db0b2f9784000708e04d8b81000e889fbd7410f15c4bbd2be2ec9507672ef74ad059708e94d8fd7, 0x1c181d05974a2ecdfb89e10001b4b59177c18001b1f6e5820a7b082b0581d22a6d3020000d57baea7831b10ec3e5acb79000065cf6d76d9ebc0ebf975ed9f840b91aafe3debdd752e00d89782b29add2b79fa4ff60422d, 0x254f65f28f70e506fd93c0f6057dcb814000d600a014000efc1eb6117cf6c6dadb7cbf64001742eefbbec0007f0e79b38192b2de5d138d810ea5d8b907084e9ebf087242881d059faefedb097417c4a9edb891b66fdf2fd7, 0xfb3f63ec8006f84e89fbbaf9c6c051706fb6001b3b6ddb3edf993c1e07f68003f82b2065cf6d8db4fe5b3b79744e35c8408708ec5d493a724f5feb814fae0000a0bb37ed7c0a000e104e8ac819fb1f64e10147b6d7cee2db, 0x73df5f7eefefb4dc7ee3a21ab088393dc75109a129775b4165edbfde59ee7eb800faee79b8fd971af046a8f5e8bcbfee0006e2fe0ac819810ec7edbd57a9c23ec93c37ee33ec15f77ff64003716f9c20d83ba274f509e1bf, 0x7b2fed157dd000164edb70e64003eb959032e7beeed91aa05f6c80073df5db98192b3f75b6940f9db66117320e5ef5ef3a884a5dced8d977edc1c4839db2001b9b716f308839425fb8367ee8000b276daffdc000fe0ac819, 0xf61cfa0c7db7eae9780adbe06f7bd90787daefded8200400005d9bf454e27ed800db2e89cf7d76e6fe0ac819fb2e63d8418e65f78517ce280825d8fdb7a9f64007dde0cdc0d81b12e8825ddfdb77ff39e02a4f6901bef000, 0xdb20000f159032e7b6c05a7ecfd7dd39ff68e89d40bbf66e05c0800855c07d93ea040001b8818030001cf7d76e7bf77f6ef041ef5b8c2ae020780f000db2e89cf7d76e7bf77f6ef7f05640cfd96da6c7db940e0ce63e70a1, 0x7bee040015903ce7b7eefedde081c08b903206114398f61b65c235de65f5c3937cf99c2b8626c382dc0517ce3bcf6df1ef1e1becbec8006f8ea1f293a382f53eb80083050381fce8221e3da3bf5485781dc066d4b6fdcbdb, 0x3b8e99dc0140280000f15973dbf77f6ef030081c0fd7e2c169fb3f5f75c5d358787b6d9c2e3810002e51438dfae000acefddfdbbc1001e030df00cb9e7022e5147cc731ec36cb5d709ccb8570cfae1cbecba57c26c386bbb, 0x2ead64ac80073db600c8f77443e46abdd1720636d01e001cd39b074032001cf6d80325640f381db4fe5d78b96cff5dd138d72108f73729e37c678ef1ee39c8790722f610555283a458da4d81b1776ee89d7d87aee49dfbfd, 0xfbcd65eb973274edddb8003b88221435f1aa3ddd17de001b606ac2102e1d9b8b59db45d45cba9fb2000958f7745d1c00358e8fcfc00055e7fcf400036e7bcf000358e79ce800358e74e04006d81aa05db8eda172f75d4876, 0xe9fd3800036e9dd3000358e98edc000140321ca02bfe76e8bbec83ce0ee587bba21f23545cbdd72c001522a5e8f05fd87d9000a9152c18e8e0000a7310321c9ff7c080ae21dfb97e8ee5becba273036bdbc28708d74ef03a, 0x1b6ba4f4b2b20021673173c0536c01edb4fa5e4bc83860780042c73dcbfa2c2d03c5661572ee71ce5c0f3be75cf39ef46e7ee580a019e03bbdd7f4871ae43a57b776ee13a6f43e99d0ba77b0ea2f03a91beea607800055, 0x3c565dbf338450646b01e000d7b74fb5e47bce1642de670adf93ea174edc0001e8590b40cc2ae5fcbb6c738e8bce7a3381e7fcef9d73ce7bd0202f41ea1d0fa76e2e99d35db959e02e5b77959001b61fcedbdc3b7770396, 0x6c44a9c481685bc01fdbbf7fa76b938000ec1d1e7c2d000d600b0160001542b7251ac761b1419001cd1f2fd20b30a1f4800f610560b2a5074da4ae95b776eeb88727f64f240001e854e78acbc8001ec87b6e82b20021642d, 0x76836dd18be1b4f6b9f800846fd777723f6bba794bf9dcdc6f8cf1de3dc7390f20e45c900a367172e3792f26792fa60cb6ce680ea0a95af5eee9da85974a6c1adb6b7688bc6df27e4e003d79b06d6d6dc6f34074db39b3a3, 0x7bded3a0800f5fba1b37d3180f6c6e0db850f97e973f000fd40a423dcdbbb91fb5dd2fe45cf29e36d9dc6f19e3bc7b8e721e41c8b92725e4cf279a736f5edb01d4152b4fa60cf27e7ff482cc27e4e001d2bd93621d1adb6b, 0xe7fbcdf2f48e4e001e0b8d7b9f17d942ae84d9ba1ada7b6ff41e7b8077025520d9e8ce24511d96e9d20000d91ead93a30007cd0a16dbdb7fbee7a1800180f6c6e2da851d0800072845bcfa0b662563007e3a07b636f79800, 0x173b69c9800e90d9116393451ee8513f472600393beade7bbb9ff23459ed5c6ee9173bcc0041282bec39f8007d48a3ebb8d783ba779fb5857c8f79800f75ed3a0bea7d40001b715e2a001faf27451f5dc6bc1dd3ed791c2b, 0xe35ee3c1f8bec80b8dc6cc2841cb7481bf37d81dc830f980f81f000289f23661b9d0c006f372709793eeee7fc8d167b571bba5c1382000d638a714001c9d363dc726e351673f451ee83c7437b6b69c9800e4e2f5c9ed8, 0xe2807c1cbf6f74e083c711458fd20303df610340f80071a2f5b20a2142d95ba7db83105fd8711000d63893820000db88839001bcdc9c257b9ecb93a6c7048a3ebb8d7822f7e2b647b6fb3a181703e37203366f600f20681f, 0x45af78afbc08304fd179606c2db5f88be0ecda4d83861f23d5b26f3001cdb9a17777e4fdb13d71ec821de8760e90b9fa000f5fcd374ee86cded791eee450e35e08fc7b636fa18dce8405e12b93001c9f8aef37b8e4fd9425, 0x3fbf5af6fefafc59fb3f5dafeea057174d60603c3677b61700f800029c9d3601fe69ebf6bb6c6d6e4c5cfd7e70e75c6f2e459054afbf47b9bcf7cb6177e36dd9ba37de3e80f8003bbec5e8076df200378bdbdf29adf73fd, 0x3e289f79bd7edb69fabea4d7b61ee3e06c81e0eb8bb7b7f3db2bea0002880fefd030dc37f732383bbdf2bf5e03d05f780003fee9c7b6b37bbf40c7cedfc778a0209ddef6db83d4e024ff78bbbf644f8bb73efa30b9d9800, 0xb0fdb6e6de7c1ecf706e2dc21600035e766fa80f8b96ba161b81c127ada42c000dfbbf9143b3dde081ef7b27d4d785cb5de0703bd84180f1d040c01f142da02c3db7fa9b3dcbe57cd02c6b8580007782c3bf80ca902c000, 0x855ef42cbd90ec1d2173b300007dbdf347dcfc43b39f00007dbdb6cf5edf3e737df7e075b5fbc7d2774ec3b40b00000f858f5fb5db638f6d66f40e81f00007dd9bea0b06f5ceb9f0b0001d9814dfad7b7f6d8dde083a0ba8, 0xdafcdb9a0147d2e7dd99771ec565edb627ccebceeb6177e4a8afb99074571c6b722b80002c01f6f6db36bfafe6dcd1fc0144d6e7dd99721edb89b13e617cd6db093f7d4001d1ee8db0fe76d8d5dbbef797738dc3b81f3000, 0x7b6dc87b42af7a165cfb6177e36c6e15f84b018eb83a71a160000598544fcef3d727ceeb81c2e7821d01d3fb73e000ae7af7d4dac2c01f6f6db36bf347f0d89f313f176efcafb994540ea0c372001ebdf536b0b007dbdb6c, 0x3ededb67afe68fe03b3800b3f75fd83a83105cad15c001ebdf536b03ededb6736e68fe00a6e22b8161ee3f1dd41db81b807a4ee82c9b0fbafedd903a1ad061b137227fc082c000029b8bd7bea6d61600fb7b6d9cdb9a177, 0x37dc05f936c0010a80f7b20b1ebc7b0736b8d8b7115c03bf39b59c30e6003973c8e71b636d3962b80002a8730e6000398f62e4d703980003efe39a7366d8dec2c15c7e2f74b905985c1d3eebfb0750620b95a0b00002c3ea, 0x791cbb9c6d86d9b69d7fd7e5fd15b387385407bd97afe6dcd1b5b72f6e0e9d48d50b2eedd13fb361c2216b7b000f2397738db0db36d3affafcbfa2b6785407bd97af782e35c00d56e4003973c8e710a80f7b20b0df377b7d, 0xe71b61b66da75ff5f97f456ce57039c2a03dec82c7afe6dcd1cfb90710f586ab6f7baea5c07b7387061b0fcd5484ac5fb992b8001e472ee71b61b66da75ff5cae42a03dec82c7af37db9dfbee42e4d71bd9c317ed85cf800, 0xe5f0a80f7b2e68f236c738e8a1cdb66da75ed9feb95c6e5edc1d3a91aa165c23fb2e40643b37b7e0078003c86d9b636d3af2b8f5e1501ef64d8b97738fae163d78bf6b6d84e113e74cec0ee7b7782f1cbc7c02b8001e472e, 0x1ebf988787100036c0176e3b69d7b8dfafeddd4b7b0000780fbf245616b6d39ddb0e79b78ba7404a9b3078144dd9360bb7b6ddc2e7cf6e4001cf6e8174dbc0001e1eadb000358dd65e00001ee065700001ef7a1cc0072e, 0xdfbbfbe635efaedf00f9be7a8f54e09db74a4ec9ebbb774f7f84f0ae1bc31cf80003c07f8b3f20b4dcb7eb5e6f9bfb6c71737cdedbebd47aa823e739ff68efc1e7d980cb6cedbdb71a8bdb9000db5f3bd78787110b02d39f, 0x764f21363df7101c82dbe3382001c407883ce20007af7b6fb02d9def64efdff03c7be0000fba57b25cdd98f76d4e27787d93bcefde4000f5e70504be17b21c9d9bbf079f66031c1000c558b3b27660021742ff64ec80001e, 0x5b676f99370790d7450bb26d0f98e23e9f80ff7a3b9c822e25de812030001d98fa77ae2fecbe900007bd7bdf74e3eb6c940078e2df3000e06d79b80f50b2d75e400003cdcbd781873ed7b7eefefae705b80a2142d75b4703, 0x84ae7c00372382e3c000184506f5c69c1000dc80fefd6bcdf37f7d7031f38e0b8f7a8dacdf1c42804fdaeb71e64779db3e33b0060001b0362ee9dd93a388003eb9bd413f38e080003cd79b96fddfdf5d1401ff5e061cf9c1, 0x2e6ff36d80003dbdb6b80003dbd2058008441ca13425f84b6cecc187fae255240a000d7b74fb57ec0000f0f57e80007c8f56c83d40015ce69ebc3b36d6bafa9f780003c3e47aba06cce7d8b3ea00007c5fbdb1b836c0bf42, 0x13d9bb3f69012003d163fc4fea4067adf55eb362800f45b17d500c018003d163ff51e8f13faef4fd53d27a6f4bb14006c4d8bb19a96c4000ff1ed22ddd40016dfc476db900038977a3e76e800fb2efdfeadbf88771db15b, 0x63ec7c00627ea8d3198e5fcb200004b3166200004b4c69800328651ecbdd7bc78762ec7f2c65f67594000689d15a2d97e3f00002406787f15e23c4f8bf1be3313800cb3d5006000f4402404800c4f8ffd4f6a019eb762fab, 0xda29c5300015441883000c7f1de3b001d972864fd8dbac0068cd1ac676300063f8f362800ca1a299368b000c7f27e8a001d958bb1f00189fc731f62eca344b170019131c34cd120032ce6dc4fd53bc78e684ceb2269d, 0x73db1313e3fdf393b809e3e059e8ff0972390fb850000aa25c4b800c9ac6381000c9a78cf1800c9a40f80800c9a1ff270000aa1fc3f80063f93326800c9993727326c9800313e3fd88e7b45ec5dd78ec4d11c10642229ef9, 0x6759b595a3fe5eba95a58347e0000f2ea5d40031fe8ce05cbc0072ff4202c0580063e02c0580063fe83978000aa26c4d80073d93b80c50e4e0018fc508a00001b4508a00018fe47c8e003676d0d9ed536780003cc0f89000, 0x6da07c5d3f24b6d31f7f421e2c29876cf01791768b3a1378b336f2755cba6c7234b06ad31feeb653d140031fc8b9140001e614c280001e606b36c4f42000b378936c73c07c5d3f24b6d305b260d9e99723e8be4e26f6880b, 0x27adf49000c7fb3f48000c7fb3745000db1cf0f9740571fa0766da07c5d3f27ded312df1259a8ffa2ad45a234f22ed1d9e02c4db3ae4f8b336ae555cacebf234b06bab1feeb6528fc002cde24db1cf0f9740571fa076, 0x4fa00004a9352600004a234460000f302e9a00004b02604001ac13526a001ac1512a20009a1b93a33e7a60006b04d09a0000127ecfd800ea998fa5800dd7d972663fca5d5bac008cc7d659075aebdd27a5663000027aef4a, 0x9060000f2efea600195b1bc69d48002ba395a86418449060002a844088001a9b52d8fd440009a0d75cba80003c7c07271fe12e4721f74f0006e4fd9d1e99624a8935e9b51911a934fb62af62b8e9c00004ab857000004a7d, 0xc83a9999a77000d600499e33c00004a5a4b40006704a87dd7400055094128001e3e039384da012430ffad800c9ac83a80003c7c05f7e4e62cefc1e0727fc571b681f174fc8def4fea11de1f0edae5d4641f52cbe923a9d87, 0x4c0b47a7483d9197b4132b56e51eb965d1d6c92640eb0018ff8165eea1d17a474bed1a34f1f01c9c1c9a929bd338d360ec6eb7afbaea77bd1450a3d2928e0000f16aa28001ac16a2d40029f947b134a6e8a5a33c5453bd14, 0xc1cd554de996a47fd82d6453600191277d48220869ef882a6c0005511022000321645ac53b800c9a51ca3800652c631b947001d17a463f2b8eec9dba57dec59043bf078db40f8ba7e5c04f1f2fe05d2f46f6865e7ad7630a]
private def c_0_1 : List Nat := [0xfbd8b2ae991a65aab0e5a983b208006449dd90eb2110434f7c41990001044833fc7ff63c830003b6b209aea310c8e4830001ac76c431da000f51087de20f28316410efded9d9dd5a29721e4d178fb6414755db3d852d1, 0x6f7b2a651346e4fd9fe3a3d335f58926dd36b309a0003b63bd64134268001bdc8f59f1b26026a26ba6477eca003a2f48011da36080063e020040002b81d9b69bd7dec59aab0e5a991eb3e36c1c9809a89a07fd323bea6, 0x3c8b90419083d4a6e41e41d4db05852d107e0fc0068bd14c59ed95c0ecdb5f789a07f83932c771db593052ccc1ac471664b692d471503f00007988b1100002588b11000025662cc0006e4fd9fe3a3d335f58926dd36b3477, 0x2e0001ac14428800004a4648c002c0dca4243b400248575d4ec38eb001d51302d165197d242baea761c4d0007dec583b0a12b8db40f8ba7e46f5ba20877e0f3783bb276f6d363a53b2f88393fedd4eab1f8ebca1a2b45eeb, 0x36f4fbb50006b04b49680003cbbbb3800012bb97700003c59bb30006b0598b3000ea961c76a462891dd6661dc83d375324cb63d940001e5e7a980001ec83904004f3b065ab2080003ca6e3b800b093d0b829b000d6004970, 0x1d53b2f66ecfe23c512d289e33c5acc446a4fb55cceca003c5d84447e30005cda8075bc5800012758eb00003de27c50009e3604b3789001d53b2f67ecc6d909246b14b33b558937286eacf8800145353524b624b4a2214, 0x7bd17a2001494c499e2e16112325aa09e8800358012624c480003c59cb38006b059cb3800b1565fb3a4cb5be84005894b486e3bdcc289e800074dd4d62bc46144b46f0e6641adc4b7c68000126f0de000598afb0a788, 0x1ac75932064000367b9ec8db499309bd1593b80c50eca0018fe46c8c003aa1bd1d797d752b4481d955c1caf1be83d09d157c849235598efe88a2559000a4d42de2f44003aa7a057de852d223b7bd9f0a5cd2ce513d17a1, 0xfbf45e4e13402faa2ba57072b2fb205d4ad12032bf43d3753584f118512d1bc399906b712df42003d0d834b46e6c2577ecfe840068b3a3d76bbfa05e3e840065bea3e3733750649a83d0000e04c773ef8d00193590320, 0x56890195f6ac44747aed7af41d473df02cfe97fd25adaee6db11000ea6bc5907a4000f6f0ed83c45d4cdca5fac5a9171622001d53a6ea6f11e8fb55b1ecc5210a1b7261507b50006b04c0980006b0520a40004b491acb7a3, 0x62cfbdf50a16cad78deb7481426805ecfea8821df83c78fc28393fe7b6fdb91eeeab22d932e47ecba2f809e3eb7b45017a1c4597f2ca48ea79b529fa558d6145b00003cbefd280013591fd0befd1793805f5462cf6c0faea, 0x17889752b4481dab09d623a388800754cbf9652466d58be952a585c44003aa2ba57197d752b448094d32f4dac560cdca53001612b31bc4ca000e8d62e9ba9bc42530001542704e000571fa0766dadb1cf0f974007c5d3f2, 0x4a6003aa3167de3e4ae3f40ecdb40fb6c7d4285b2b5e73ce805d3f237add2053db410efc1e3c7e148ff781d97c5ba9fb723ddc26b6780b16cb50699d409d91793e503c8b9129e22ea7d9f2fd665d4ad1201d64ca2d80009a, 0x7b607cae3bb1ccae2c261a4a688cde26ab9b4f325944284ab932d221cc000cf18948c96a8226500002533253001d518b3db7dfda929accc2760f0bf53ecc86d2fdccd48510730639e311cdb0e6001d52c2246447e2ae6944, 0x62cf6c0fae9568901970e6e9ac47b3a66ac98892fe3ed90c6da9765cb6d4190b224efb576b6b26643980062ac84d21a4b3fd7bd9400266ea948ac1dad5986da3bd6b25b8880025a48d6b691000372746c1a66001943aa316, 0x7edc8e15c0bdaf0a61213bdc8f6d363aadf5c2b783a53b2f88393fedd50637739f47e0ffaa0b61e2c29876cf01791768f5b403940f22e41cd97f2ca48575d4f36afa58c952c283f000c2b45e47ca0fbd876d10dd91405f54, 0x78b5afa000d60b596b001937c12e9000c7fbf2e700007973a3f000c7fbc8f1001adf5c6b9694398007a558c952c28b6000fbdb60f9740fd03b15c6dafa9af39e03e2e9f91bd62c285ba3bbdb7b75043bf078f1db2c0a, 0x3b3bab5baffd73ae972b27644d0f5c6d4d86c317c340676bd74ce2ed8e790ffd64d6e0018fe2ec5c000058e6ea8921edeb74b3ae193b25d7387164eb7000c7f16eb9000c7f17eb8001d52d65853668f1619cd9ef5a8986b7, 0x523ae5a5ac9d7187192a9100002c73754490c9f5c2596976b2c2e2d41a6cce6f65a7d8b948a9100002d7faf8d738b7177655f000313b19d1cca18de89eca0018fe2dc5a0032a62d6458b40000b47ebe87369d62c821dfbdb, 0x36c84bb562256071ab5d3de989d4ddd5b522001069b3aa5da800754b0d6b4e520d3668f2b5d3d26852287eb70009215d5865f0003aa68962c821dfbdb3b3bab4ea485742d8730f1017ded1ff7c5cfdffc02e9d6fe0f69af8, 0x62c0097feb955cc9f05eb7004001a666d682ceb5c6b70000780100200196736e9d67402faa1b642491bb558356071aa9275ab66ee7c99e29b3eaf62b8aa4001ac14d29a0032ce6dea86f548a5be24b359d00b5f48fd7c6b7, 0x1628351e0e5a1e2c40001e1ca3940014d2d54fc72800017d52c18b15602c40000bece6f6b71d62706f0f6cfab6287cdd8b14b356f5c68b640395424d2162000049ed3da001ac0092704e0000e63f1aeb5d9f9ed40019d712, 0x1f2e81fa0762b8db5f535e73c07c5d3f237ac5850b74410efc1e3c7e15a27781d97c41c9ff3dbdd5061b2c0a7edc8f7739f523d4f4ea5be24b359d00b5f48fea9002ed42c4e31b3b060080069d67402d2df54ecfd9ab71fb, 0x1628e800da7ac48ed2ceb7c160040064d38a9640001e00200400545b07d9bb3a3a9e8ae278de04248e80000b43f9b5dfa233795111d3415155e91d000d715e345a3a4d569f442de474002ded7736c2c400659cdbd51f7b6c, 0xd7187192a3b00196736f54d128218b1c63664b400e9d490aeba98b69e3607b5130474bb316b4b5ffae2bb3250020034768f3d48e80012d36671b2ce6dea8c59eda0803e96f892cd6753cec180bed46789a14d3cd5150fa75, 0x5080036a6d3eb68ec0068962c821dfbdb3b3ba91de9d59acebb526ad16c9f5cb3e5ff96cf87a43e00010468b64ec835cb4b67d96d9c1f0aec7c00033ae24c5b5c6b7697ae572aaec169a800316490aeba98b6c5ad2d64aff, 0x16c39805f6a523ae1a5eb9d742488ac4bca0c67b2e8f10642221001000e7b2770173f12c0031f73ee7c00036896e7c000551242480031664ec975cb4b592bff0e291001a25f7acd6749ab45b27d72cfb1a23b655a3b47f02, 0x59b60c00800ea800b4ea48575605488004b7c4b11002001d51f7b6c1f2e81fa0762b8db5f535e73c07c5d3f237ac5850b74410efc1e3c7e15a27781d97c41c9ff3dbdd4d96053f6e47bbb2ce6d004004f8284d3a9215d753, 0x1f2e81fa0762b8db5f570ae258fdcf3165bebb47172fd199434568b1067a9574c8c1796da98e2000fbdb60f9740fd03b15c6dafa9af39e03e2e9f91bd62c285ba20877e0f1e3f0a6cb02baa0015d4ad120291ea7a752df12, 0x740fd03b15c6dafab8568962cf6dcf01f174fc92df1259a38863d834689170bb539a5cbd1df02637a371a32a18e0032868a5c8ababf4d20018fd5b8c7550100e3f2fca1a2b45ae499182f2db5318e0002a840080001f7b6c, 0xd32c3101354ace7c000208907b20ffb5260b590f8000da9b4d948e2000fbdb60f9740fd03b15c6dafab8539e03e2e98b6f0142d79f91bd6e8765f120877ef6f7534c18f9b54233a3e001c6380063e01c03800c7efbdb60f9, 0x7b7bc1363a57547677d6ea7c41c9ff70a07fa2400e3f18fa74f868cdd7a351daec65e7ad95245d338d19100100082122f4fd907fda9305ae491400208d8fd44ffb05ae491400208e04388419083d59434568b990791721f0, 0xf9dd04100000b007c0a7bd7baf9dd4b71e5d0a839139f65089dbc2ce705d7dbb5971a3e41f8002b8eedf7b167e83e5b60766bce79fb3a06dbc8c0fbea174285f936537b0adba40a817b5e14c24db7b750413b77e0f1e3ee4, 0x3b7f71de8d73e0e6dfebdb45a9140042a2eae34ebb70e64825fdc06f9c7c02e03c7fa5d40031562d0b8f80001aad79b21d71b2f05fd8f52ea0002c73f0e50881038d1aad906cbfb7823e4638000b01ca111d76e1bbd04820, 0x77ff6463f3f2eaa11b0fce17feecebbdb84bf1142000fb20f2033c0f68a10001be2eafc8eb9c1f9cfdc2e2452ea001edbfdf729140042284a760ba80007e1600fbf818ef73d942a2eb09a12a45e8c365e0fdc18e0016db8d, 0x6c0765deb7075ff5e41fda0760000f0a207af05c68f5906000ae0016ba1d9c3b8d7dec594235f6e1eecebb9e8441c9d442684a2e9f3adb1aefddfebdb7368b5f380003e6f5f96dadb0e79f40ba456e806bbe7000e35049db, 0x7e157bd0b2161fc03a077ec20c7dd5481da173c162aff5df9de7ce0020bc0efba1d81d8007dec58ae0016bae35c38767cedf3dd9d773cd921107275109a128ba5b635df93fd7b60ec5fb66002003e97d9e7fee01db65, 0x7fa77aa90000b007dfc552f64fc43b42cf7a167eebfb0750620bfb08580005105803efe2157bd0b2f9dfd87685cc56a27b08050343915f7cadad35d520010183941c9a4d6db093f3bcf5de2a08a880006d8dc732e8c954d2, 0x77ff66b939c830dddedadb0b9019b0cd26ee002b97d917e8b5b0fd06d4ddcaf1c17ee2e9cf38375f5db997b480cddc0001ee095d80003c45c57db5d7200077904bfdf81f23ecbc5ab60018b15c03edb6160c77e9f65c6bbf, 0x2bf12bd2457c55e8007c627656dc4bbd1f35e80035802a05400228ddd5e00026c384e95ed173ab6001f937ce466f615b7478902bd840b78fb5e14c24df4e9202fb2796fb0e1baf000e35bbd5be7eeffecb83000d75c6d5b, 0x16cd0338eef0015eb80e4eda9b4f0bedb00026c909a586585c0064d2fb5e80001e0b42e5cf01f174d79fb723af0f06bd7c0f84b6df13e1e22f880001e0b42e5cf01f174e921135e7edc8e15ef4ded0a6126faaf1061e03fe, 0xcbb7fadbb4c64853521cffcda8c59d33ed72bc80072fc7fc0b46b2f5d89edf7fd962dbbd793205e2ce1415f95e20018b24b672bcb315b0cbb95998a436839b579000d1acbd8b69d496ce579662b619772b2ba66290f36e82, 0xee1abc00775c99d531f80ccc6c6327e50d5fac190b18001937b8e620018ff8168de5efbf6db2ad32cbd7627baf5c07277d962daa5796c39ffb1fa8b055337f97900012e470d04319fe00397e3fe05a3597b166a6c1d2f679, 0xc4ed3198e59d3aca1790007dfb6ebd701c9d8ffa2ec1e5fc0ba468d5e2ca979617d4bdcba866263195f57f69dde39b7a6f6ed8bc400009eddbd800009ed7bd00009222a663586ef001937586b000040c3f97d861ac00064d, 0x62cd4d83a5eb6fdac0068ed1fc0b88800af4fbf277d92b81d9b6b164f6bb197f0ae22d4d83a5eed57fadb8e629a0bb77c5bcae8cd1980062cd4d83a5e6756df36a43ed4002bd701c9db03644ffe22001a93055337fb85000, 0x7e45703b36dd33a97a8233ca9dbb36aeaee08cc00627ea8ad120291ea7a7583a5e59b60fb800062ccf9a5aff4afa77a9a485756f05b325d71db800754d9ebcb138ba7e45703b36d467c45752b4480cc3b5a91d3bd4d19800, 0x7e45703b36dd9ebc919fa4eeb8d35f2e56448e67fe9dd5096f892cdea187ebf2a946600326aa955200313e89ea9dc336f11edddc525aba6442db5cf75001a75903536719774db2cee200175770ee0003aa6cf5e589f448ba, 0x65e97b856c3d8f3fd198004bcc1da9bef62ddaadb8e6487bbf36eba67c97800754f49dd70f800c4fa27aa316d338d3d22e564ec891ce9d4b7c4966da9afdadd542ea480a4554000c4fa27aa3efdb75eb80e4e174c59f67b2, 0xc5a2db02000670a0b022a800189faa2ea56890148f53d3a96f892cdb06a4400627d13d53b8659cdbc470ff6e6559512f000c4fa27aa3efdb75eb80e4efb22e9f915c0ecdb58b233c2fb45792a8ee19b788f6ec3f9513daec, 0x4bc001f7b0a61db3f68e174a200130263d9fb470ba4b000b4469ecfe4e13869800174eb1f7fd97e45703b36d62db6d78f54c4fa2519a9e618d512f291cb39b788b2acb7e9154320496ce7025c14a2d2d7fdbc46600125aba, 0xc4e26aacacd1340018b30ae24572a93777e83e5b607673ce81b68ba7e496d30589ab20018b3ef2b8006a93831f2db1fa0766dafa850b656bce81cf0ba7e46f5ba40a7edc8f7725e017b05542f10015652df425500018fe33, 0xfbf27701af494525fd962c3ad90658486cad41699ed7c2b646c79fea08003effb2c5bd23385057e541000c7fc0873671ddf564003167de57000d527063e5b63f40ecdb5f50a16cad79d039e174fc8deb74814fdb91eee, 0x7063e5fa0766dafa850b6c6bce81cf0ba7e46f5ba208713f65feadbe89f10ee55b7d9eca0f97374afd9b2baf27ceb09d3c7f6105df140ae47bbb27701af48cc69a4b4a2bc44d63fe5fc0b46a7b5d8cbeacb42504033318d3, 0x1855a081c3e26c6ece89b99f25f40003689a40c0005507c0f80064d0fe40cbec310fe0012df42504003aa318cc68cc0463f106420c3749497d2baf251000220c590d86892c0000cca5d5bac759eb48cc003167de57000d52, 0x532bb17880064cb91395f35d80018635453d7d4e2800d82c296897d2fa00375ec1c7efbdcf251d15941302821d797f50eb1656c6d90e3ed4a5f59497d00007b26b1f2741c9cf35e0b425c8e1a00ff94327e485c983c1f1c5, 0x3410d8be80030c421f78834e4b93ecb16d123891ca7738b96f52af128ec17638972386821b30c00096f89353b52c14006ebc7fa2b282725c9a2df7fd962cc64bee891c4c6d1ca7738ba6578e814b7c49a9da92fa001a9305, 0x5e2c312df126a6c157623105d248170005c8fbfecb16cb795178b0c698c159f239c59134006c8d8e25c8e1a086cc300063fdd6619cf1087de20f60a51d17a2b287d962c5f58630a4c0b45410ebd63a8590e5b5e3b204b91c, 0xfbdcf251d17a2b2815c0ecdb71fec1dd620c841862fa92c17321d64c8b44b0a4c0b447597d000618843ef106945392e4fb25703b36d62d1341769938a389852605a2cad410ebcbe0b8003195c88a9f7fd92b81d9b6b16, 0x27c9b05000c7f242f1000c7fc7aec000c284d09a000c59f795c003549c18f96d8fd03b36d7d4285b2b5e740e785d3f237add20509a5a226800316d12a451ce59cdba398c9c5645a752df12d6f6a518800cb7953b71c5, 0xf24c1626c92ad16f1a183e258bdd545c84428c40068ac10af9631ccc655811c8c29df4611094dbac4b00064d2583080039e07c30a2803e001934610c20019341f03e00194fcd5bc001937ccd68000027cbc92000c7fcac4d, 0xaa4e0dfa36c1f2e81cf0ba7e41d9b6bea142fd9b2baf6bc6f5ba40a410e27a27d97fab6cee55b27ceb1f67b27c5f120f93a78fec20b97374a34f7c97d4a3a2b282725c9a2f91eee462269766cf016bc723f9134a26c90ad5, 0xecdb5f50a17ecd95d7b5e37add205208713d13ecbfd5b6772ad93e758fb3d93e2f8907c9d3c7f6105cb9ba51a7be4bee8bd159404190830caa04d6894960b8170006429dd9124bd6492c006cf5e2ca5540000025718b3ef, 0x75ed78deb74814821c4f44fb2ff56d9dcab64f9d63ecf64f8be241f274f1fd84172e6e9469ef92fa947456505c9a2d7909ad12a451ce8fcdac64e2b22d3a96f896b7b536a4000012b8c59f7d52706fd1b60f9740e785d3f2, 0x2ab4701f0006b0024aa955001e9749ebc672bf7482fd001a2b282e4274fbc967a5c659db5ec39636bf72a12c000c853bb22d642208698b8730e40023105c004ae3167df549c1bf46d83e5d039e174fc83b36d7d4285fb365, 0x5b6772adbac34a8c4173f66caebe053ecf64f8be241f274f1fd84172e6e9469ef92fa947456504e4b9345f23ddc2697600bc8e0fbc8ad5f24c1626c92ad04b1a1b48f35a497edf0432a1545da6bac8e4e8acd59952eed0c2, 0x5b6772ad93e758fb3d93e2f8907c9d3c7f6105cb9ba51a7be4bea51d15940d289b2420fb44a9187396747e6d632714170002b8c59f7801aa4e0c7cb6c740e789089b7e81d9b6bea142d785d3f237add3a213e410e27ecbfd, 0x6da2e9f53f2e88285b2baf6bc6f5ba02e77ff66b96dd78f0609d93a2bcea9d67bc00200069da9d9ebc41702e0008c4170012b8c59f7d52706fd1b60f9740e785d3f20ecdb5f50a17ecd95d7b5e37add205208713d13ecbfd, 0xe6a5f40036c73c07c4d3f21a6071f436ff641e1e592c0000782d0d30006f45cb5e134001363d903edb06cfcd180e79d022e6c22eba3faf7d703fd903e000e35b91bd0300b80015c62cfbc00d52706fd07cb6c0ece79fb3a0, 0x6da005b67cd07df67a3f34f5e16117366e863f1ed92c000db0e2bfb6c81641f0000020b9b67cd07cd789601c727f64e2bfb5b6f6dd38fcf8ad877c01c0003647cbfb38a001cf01f7e4070beb6f1740f05efd97320700001e, 0xe7df44960000025700e36d258e34e2afd3aed7be7732e6efeddffd9038001c6b6d8441ca13425fb876c2c8d777ae6d45afd000e191895b454da5458007f0fdd15a31001cd3d7859f9cdccebb9edd108a128d638a000ae01c, 0x71a0b8ef20977a4b39a736f5e1601c383830e6dc9fc07eeeb5d795a7764fbe8838000dadad8be75e0020c417452e4c0003807505dc1800002071c6a0977a7781715c6babf7ec9d77fadf3993707a81e5ecfbc6d64fddd93e, 0x7d0001cf3e25b61702dbd96db0785e81f4d9ec9d03ec174f88002457faf6dc9fd907870ddebc7412f880001f7f0e4c00038258004ae0fc1b8ff5edfd91800f9b6b83000db3d7858dd0d985f8fc1b8f6c96000038004ae35d, 0x6d8d79fb72373c07ebc3f2174e807c8bd2fa0700015c0020701c36c258e0db33e2f8a1e469be86da269f540a8722860eb7474e820e1bcd0020000f746872001cf3d97102f536072740f8c5d40a000b6c2db887d40000f3de, 0xf6ef06050007269ac0f873362e95d72db7fa57cb022d830f88001db3b2e45c18008450943912c0005701f35d0ec2847c8002b80f9ae801074165fd8a1000004ae36c038db41c366256d903b03a07c0f8000010b9c141c000, 0x1aa70a113f96c01cb7ec26dfc15fdbb696bef049eb600003edd18b91f8f746abf9f9debc3c41d000e4d3581f0e6161f141d5b6f942db5b75e3706dba37c4001f13930b0ff522fd945aebf9fb8a81470be741d0000789cf03, 0x84df39b81d9412e0deb8d76b24f1b5b5b87270ea5800726d805f3e2872001c3391276da535a6c7f0fdd15be2000e4d3581f2b8f89f8b603625ddd7360000e4d358587c4ecdec81f2b8fc43c6f20e6d6dd7fd3742e8e0e92b, 0xe7f053ecdf500007daf39e7ecd9b91d787e42e915ba0254fd8007347de286e0800aa41cc0bb7103e6f78a8396e41d6d4b82aa4002adf14b52001ac713ab6000ae03e1f275daeb70070827e7552001cd37e422259cc0393f9, 0x7eefe37c7bb6f8f57de6f8000e49eb1bedf0001b4ba50b3ba0005c1e7f813296760000041f15c6ba0eb19a8b4599480003e2b8e19d1b5d0700055283a6d26c1b5e1f6b62fd6d8db7cb8cc0070e6b787c005f582dec302000, 0xf8ae35d070005adbaf254e4c5ff0ae1cb6c6d3d974af68b9ef9000d7535a6c178ea5fc3f77602fd15ba0df1be5c938d387c29df8fa7b4fc3eb316df000152a2e733c28007bb6f9ef1ea209277f39ac8a2df200135a6c, 0x8103ddc33c7000e4d3581f6c0ec5b6c2c6d26c3ec0730b0b6dfec1c48a57d1687280fc4c6b8be6bed849e713000e19c50d9fabc4c003932b80f9ae838002dadadef82542ff7cf0a74dc386d6f90000f8ae35ddd1be4d86f9, 0x3dd078a00003ed81d8b934d6db616369fb01cc2c3f1f65c4df2872f69089fd72c3afec1e0d4478ea96a20000b01c9febbf3baf03d941a78ef1c000580e50880fbf8838efcee9de7aee31e39c2410773e236b6bf06c6a93e, 0xf6e5779ff27001f39b8208412e0deb8d76b24f1b5b5b87270f8980003ed81d88730b15116df13de7ecaa200003dbcf79800a88e4d3581f6c0ec5b6c2c6d26c0398587caf64397147e908b963863ae2f9b09c227ef5ea2000, 0x7afd0c0054407cd741c386776b6c2cb76e59cdc5f3616cdf20e17bb7afcdc0003e6ba1641c386760e98def0a1afcdc0038de26e756df346bed67eab83e4ef5deb1c46d6d6e1cf35387c29dfe1f1f4ecb8500017f0e79a800, 0x6ba0e1dd3bbb82005d83a66e4061fb38f37afe79faa50748b388737e89d1c0036be585dcebbdb77e7709fbd7e880001f35d070e1ae08017775139b92c7b2c583b72c3afd0dd83a645eff5df9c33b8f5f9b80017cd84e11c3, 0x6dc7f8f80003dc8390000e45c93920006bee241d76b001934bc9790018fcd83bb774618a292ed184bca33c2e90003a2f48e8a003a2f45001c1dbb26bed4003a395ce6e9af9b8006ccd9095758001be4d8747eac000ae03e, 0x771e54001742efec7c980007c571ae838eacebcd83bb6c24fc7cf2c6cdeedc93d7e6f7078ff757b7dd400174edddc1e6bd937fdd4003cd3b6765ebf700005dc3c0fb6b7db8000da3b8d878f80003dc678c800e3fc738e000, 0xe6907c39799001ebc2dbe87fdec1e17a1f484fcdf3acf42003d785b1a6f53ccbd77a07736ec2873a173d2000f5e16dff7b078434ebb13af32f5de81dcdbb0a1ce85cf42000ef1bd0e7e64003ecf64f843941ff2e0016dada, 0x86d49a85b717eafd00003d7eafd000604bcefd5fa001db757eaf001937b7f6d001db77b6f6000027b6f6d001baf80e4ed899ea7ffa100034dc4bbdf42dac9fbd478be65ebbd027c770ae6ddf2aee9ceb862b41d87bc02, 0xcdbb6d8db2ac69e9800689c58b458529cedfe90002d6622a86e976f00002550aa10000256b2d6000b3400ad1edbdb40030a5397fbb680003cc0d4bdd1bfc0028a0ea0d21fc3f8000aa1a434800bfd39c754e7000078750ea, 0x33c63fd5e9d685d4bd25b80000f9c78012b8cc7d5512f5600146ac6f4bea7d5000500aeba9dcef52001ac18f31e00380e4e774eef417a7940c6fa9634db6cabd4000ea2d4a7fec8f4e000ae3ba77770400b4c6a6cebb6fa4, 0xea6aebd47ab000005852d1539743d4000e037072715c774eec00e5f641a7750b2b685d43b97a4c2fd4b54fa7671976fd000e97707d97012b80f9ae8381f2d9aa5e4e65eee9dd8019ff7ea7387fb709685924cf4da0bd3fa8, 0xf2e595fe0ba7ca1ca0dfb2781e64affa1e97da77a76cdedabf315b8f5aa5fd34e725e0038095c07cd741c0f96cd52ee0e4e65eee9ddec7bf5eb3d3a999cfeb40032f2b8ee9dddc1002a03a9fabbf3b6d9cb2ad33eb000280, 0xf2aa94afc069a5348006c1c7fd14ae03e6ba0e3ab3af1f26c1ddf2ce6eeebb55c1003d20c317925da37466eb65e4bfb592a176425b0b6627f52fddbd7724e40dad59e4bc9390721e39c7b8ef19e37b9bbaf937b7e55ec8f7, 0xf7a6c0bb7ba3b2165ed36937fee8003fb7b20e8dfb594624abdd0007b6efc6dadb54b018afbbb76c6c3d70007f6f64dea2cb70f040bbe4e90001fdbd9b708b1c6db80002f46ab64b70000ae03e6ba0e1b0bbbe6e005edbbf, 0x3def7d73c171a3707e3dbf5c0000f3d76dbef7d70fb780f43988fc79bee810bb0774eedc31bf2b457f833d9f7feb8007957765dc10f34775010397bf27e4e9e1fbf000eecbbf3179af5c9e1d9717f360fb861f5efc0001e, 0x6f275cdf93a7adf140001ef9cd87deb6be0feb9b138cf617d60536d6f2e8dc912af76e81bc800256e81fcb796f20000f7ae273c0de0bd02c03eddffae00007bdeb6df5deecebb9e84435a12adb3b7f71ed8f81f6f37d7000, 0xcdb96198fd00005701f35d071d59d78f9360eef96758f7752f9bbbab820049576b279348ba1771f5f15e88ba7c61ca0f41fe15f18001771a75d9d9821f2af65fdc1efb216fa40733afec5c5fc51b8d7dc312af8a00039bb0, 0xd8ed3b6aed613c494d5c33bf400380d7ac9d97b61f50c2fa970b800b82571dd3bb4a3f4780d7ac9c0074edfa614b454e32b6853ffb7fa4d90c6fa964069db576b09e24a6ae19dfa0001544f09e000007e833af5597fe8800, 0x1dc342ff5fe000078770ee000078718e300173ce50c8a847c6698e722244ea0ce95135080001e1ce39c00001574a03a9dcfc2e002e095c774eed28fd1e035eb2732f0037e998faaf57e936db1b6558d3207a7cbace70bcff, 0x5450fd119d200389297674d30ae542ecc38e74951fad2d0eb0d420e44e6bca526241c003582624c4000091a8350000e3ecfd99c795143f2d2888ee1a091ac57d6000a5d9d15cbfd3a65a1113252be748006b0648c9000, 0x1b63e9d1bc7001068f81f0001eecae03e6ba0e07cd4be02eeddd57ab8294400b8fbf4b35a633a52fc4bb6edbc2e41ca42129d37faa12fa3244d6a2d0e3724d0564f695e32083800969444861bb9433649c5420000248610c, 0xe0556746ef420fdb3316f6d5e41c0015c07cd741c3af1f2eef96737775daae0801f7641f9fdf5c08a95157b0e21ec8bbbec7b62ebcabe578e41c0001e78ef1c0005803efe03974178e7c3d93f1780f47989ddfbad87e6c10, 0xc615080068aca09cb45dc14a20055295c07cd741c0f9eb152fe8ce9636b9525e5b9b6c314bf126a77cd86000d1594139104d16475a92999b736c00001d13e91a14e9001d1760dc12b8ee9dda51ed38fc1f35d0703e7ac72f, 0x80705d52c0477e774ef1dc7af00c000587b81ca1101f7e2fe1f77dd4d6f4e01b6b809cb0ebfb16c3f346d8da746c30000bb2b80f9ae83875fcddedf957b3b071fbba77770483eeb106421860e6a846604911586a41c0031f, 0x574a6d2325a447414b35ad604c0ee6e5f4f259800627ea94128296a4f36b6e6aeea0a003aa5fef1291ac24f42e17f800627ea8b316b5fa48c96acb5fe00189efd52433c534b550bb989e6fd000ea8624b350b1da9e6fd000, 0x189faa0ed5707295d78c5e6c0977583ad66e476800c4fd514d8ed5e6bbbc5a7d52778076800c4fd51662cdcbfa759478ef1fe415f7a2a0ac0979f885e6003139d159b4ff2fa79a0a00177a80b94a6c00627ea9c0eff2b8, 0xe7af70394221ebcb9dbf3ce71ce79d381e76bb8000587b81ca1101f7e2fe00a7410b5c0d863161eb00d152a46d30120a3bf2b6774ef3ba70cf5dc938de08823e235f1db8fc8468cd1a4247a80014c37c6216625a3b4a20ed, 0xf8cd87ba93f279e4fb5bdb177e55ec8f77f9e5c5d3e50e506fd9799780a97d871020e3d577702af5e847a800d898ff75ec510625c8e1a086cbb80005803efe17742a7f43d4393e54d6f4e068782eedac7a800029d002c7b2, 0x176bb89ff6b3bcf5cdfaee0002eddfaee54a57dccaee000d85df8da1b657e03c06454bb80015c360eef961742efe4de03792bfec3a47bf3be003269df20e0031f95c07cd741c75675e3e4d83bbe59d63ddf37775daae0801, 0x9704bc607a60015295f78aedc006c4c7e6d1866ebd8a20d2e097341181c0800d898ff27702af48df3d25c12e6822db0c0019351ba370005701f35d071d59d79b0e6eeeee08017b734bcaf1f278bb9ecf97ed63dd81000, 0xd8ec6e03a99cb749c00272f765701f35d0703e6a5bba777daae08014b46e4594ba43bb1d66b4c5340c293c366323872dc7780e7586a4cba0a00191277643ac84418b49317a03800f60f4e01c609e612a01800372872a5403, 0x7cd741c75675e3e4d83bbe584d0cf272eb1eeea5bbaed5705662cd19b3d264cba3782de0394f97996d12b19a557f80000916e2dc0068aca09cae0fb0781eecae03e6ba0e07cd4b774eefb5403a0b3cce8acd19b2ea84cc9, 0xa4e6789a514bfd5296ea5a9e8b58eb0d4a1732e03b1bcb6ba0006417b36656ef035d0c2b4ce8980eb74005623a66eec4f03001450cf68aca09c88212a2b936ca7cbaa755288d2e52c4682526c7699528000092344680015c, 0x703e6a5a5a16fe8f20aba5db97e56b4cb32000ae03e6ba0e3ab3af1f26c1ddf2ceb1eeddd0f57204e9ebf37b83daaa59df7b7c7c00cd2279dafcaaee7b23dc953b772fec1e07b2836f15fe302029b071fe50d15bac82083, 0xa97da8cf134a291d1662cd19b3d05bf045db2b72fb318e800123522f15d4c719ca9abc10005142b80f9ae838eacebc7c9b0777cb09a19eeb152fb5001b333d16b50b5db732c1a1c43a53f63830a051d18dc740005701f35d, 0x3cba7a2cc5acae279d0ba486e4592edecc4c3c55cac262a7894d505111835de8d90876f4000e965701f35d0703e6a5dc14b491accc5ba08b37b35095db48ad806b31d97b970002b80f9ae838eacebc7c9b0777cb3ac7bb, 0x1ee4a9dbb97f60f03d941b38e1c9e2bfc028c09c09b420eba32772fe055e91be8de967b13d9098e97a0c4a65e5d1dd76f3859a33655ae80013ce920b219129b9c000598ae29272e001d2c7c95c07cd741c72cf7752fb55c1, 0x9532763c079b796e82800b83ec1e015c07cd741c0f9eb0ebdddf2ced420f81650d14411395058071d00003e2b8d741c75675e3e4d83bbe59d63dd92f1eae431fbba274f5f9bdc1ed552cefbdbe3e0066913ced7e55773d9, 0x59a3379c883e05943451044e4c6664cba806c6d72ec79574f070a95c323840015cd1bd2c84a659571dd76f39000078b85e80004ab1f95c07cd741c3af1f2eef96758f7752ddd5c1d19cbc41c74ca1a2a79c60208745668cd, 0x8c19434504a2089c98cec79752f2952958060007bdc1f60f03d941b7f98fcae03e6ba0e07cf58a96ebdddf2ced438679a5b1651d3a5f39313cb8708002717a07bdc1f60f03d941b7f98fcae03e6ba0e07cf58f7752d661d1]
private def c_0_2 : List Nat := [0x213d9a55aedf15729242136403840015c07cd741c7377b7c7c7bdc1f6506dfe4d2c7e3e5ddf2ceb1eeea5bba598745668cd9e86f12d0b7807a3775f4b3d84272757a46e91a55c5ba08bb7b3704b601acc765e3d800041f02, 0xd1ba33a5909b333d16b0d45712b576f8ab06920db0a94b62ca6a9ec0005701f35d070ebc7cbbbe59d63ddbd7e6ef6f8ff95002bb9ec8f7b83ec1e07b2836ff31fd4bed5414709ec9e69692d8b28e93d346eebe96ae39727b, 0xa285701f35d071d59d78f9360eef9613433d707b5737eb152fdd9df9a44f3d83c5002eddebbdbe3fdafcaaee7b23ddfe302d838fddd1ec107c0b2868aa94411392dd4b62ca5d21c43bb1cf60002b80f9ae8381f3d63ddd4b, 0x775daae08011ea051c813a20ef5cefbdb9a4c0bcaf1f2786d1c0aeeed6f64950f77f8eddcbfb0780f17d941b38eba07099e269450f62cc59a3367a0b74a687346e8ce96427824ad5da384005c1107c0b2868a2097f90e000, 0x43a003cabbb2ee0879a731774ef60793c2b4e2de1c042741c9e83d71f8765c341f1f40840015f54903cf6000e0c4e89fbd66c22f8950da6bfc29ed9bf7b25d0da00025f8fcae03e6ba0e3ab3af1f26c1ddf2ceb1eeea5f37, 0x86c1a601800c9a3f47e800d15940ae03e6ba0e3ab3af360ee9ddae8702e04002722b80f9ae8381f3d63ab3af360eef9676a269450a6d3a1bab725d0b2bfd60dc0800c9ab716e000c9a3746e800d8bb10d02e8001a37461eb, 0x80ec6f2da9e001c0b456504e5a2f1b9473d1012799b9437526a4751539af87129e3d0003452cc3a2b371f6c055cb454e5daa90a4e020007a700e79c603a23343482d9b94e86ec030001541682d0006e45921b9b83747ed3a, 0x7a61300024107deedc91c9e05a2b28272b8220c9d3902b8d741c0f9a96006019e8a553ce3004c09800345e8aca05701f35d0703e6a5dc13722c90dd49975d446e8fda75c4a55a9e9b93a5a06b8a54002a1689c64d0a6e000, 0x3c3b4708002b80f9ae838eacebc7c9b0777cb3ac7bba97cdddd76ab820071fec125e385c913a27e6d1eb3906c3348950fa2e85dfe2f6b7f907de89ecfba1cbdf821e20f8fdb41b43a20f81650d14790e4a41702133626c5, 0xc4e7a14df1259aa5ee638100197f4eb2853600000aba3927a00001e5367240003e71e0049792d25e003608010163b55a2ea3664b497966000078b312f000078768ed00196736e27ea8ce946afb58d97d77aba50173876800, 0xf605ddedf957caf1ed8000e7fc4152d990004b4d9e27ea85701f35d0703e6a59c6002e3c7096625f00d7954833c6279c2cd19b2ac97800a542dc6a4f4a90000ae0df5d52b69500003c37c6f8005689e57538180600000f54, 0x3e4ae03e6ba0e1ddf2cf7752ddd76ab820040a01fb603870c8e6a84660494358be2b79c8000023b5752b44f2e070c80003c04809000e0fcfd52f10e897f8007372b8ee9dd8f907cd741c76ab820079fdf5c0966552a2a, 0xca17044192ded46cf13f54eb152ce37bbe6eee800f3ac33cfefae04bfd66552a2af645dddfbdb27e4f3cab92ed6f645d104024e420d9078e949e799d159a3354dcc7490aeba98ee1a02cec3d2700039aa11981249562ff3a, 0xeb152ce37bbe6eeeae0801107c0954650d15ce79d527c3263ccf134a29cfefae04bfd66552a2af605dddfbdb27e4f3cab92ed6f645d39020e872a52dd4b4932835270005701f35d071d59d78f9360eef9604ce04aa0f368a, 0x5ceb9c0031fefbce40062733c5701f35d0703e6a598fa94930567399e94945bac696d5280062759835320ca81bfce40015c07cd741c0f9a9741a790b758c32a5b54a0005701f35d071d59d78f9360eef9604c25bda8d9e27, 0x1369862e19000039b13d1433dd507fd069e496923047a0717fb3060c45ce40005508e11c000e64aa6e2a16bbaf42bf9ccf41a9276540ff1fe0005bf399503ff9c8003782de62c9d185ce4007395d2ba40064df03ce400739, 0x7743e796758f7752f9bdfeed5667d9604e7e8a8bbbdbf2af6552bbf27ee489e76b02506ed80ba72149c2612d36789faa1c65e5528730f1ef7df173f7ff00ba79c99832150b5d65af0d93abd237335d43c2eb8327e34d1e9c, 0x31349c6fca6153ce40018933d412938004b499679acc57d494d18002b80f9ae838eacebc7c9b0777cb02612ded46cf13f58a96718cf51432002cc7d4acb2b59754f4a4a9695f583320000ae001b820f9ae838eacebcd83bb, 0xe9bcf00015c07cd741c0f9a97cecb3e27ea9ce526597598b586a72e570627b352ab6384fa6d2a00189f9ca4cea93d23bd9731237d5f738b2e00313f54347ce5265069e46255f72ee711dc6ff3b00189faa4f35983367a477, 0xc4fd5123522f15c495d29be80003974774b491a822de001d5005af2c4e1811ff3a46eb7aa45e827062532d66e5c966c006000189faa15c07cd741c0f9a97cecb3d2a4b491a79d0459a337b373c1bebaa55f3d00189f11788, 0x72106cc873d1cc02cf32f20c0b78c4f66261d039ccf4598ae309f8ae242a54df414902ce85b28a2a3fea1255331418300009e839b2757a46f17428f483263fe7d8ff001b29a6331d3bd20000550a2144001b9165353a0800, 0x189faa15c07cd741c0f9a9637d75659a90678c4f3859a336558ff0005701f35d071d59d78f9360eef9604c25bda8d9e27ea9d62a59c6f77cdddd5c1003cff025feb336c152a2af645dddfbdb27e4f3cab92ed6f645d012, 0x1639a8a19ec8296a7a1d61a8ae26ce131dc2cfb3f04a8595d1bae2b55df40025533141b82000c4e570c9e5f59b9052d25ba1664c007542b8aeba9f8ae80922859930014509a7bb2b80f9ae8381f352d662cd19b1df82190, 0x3664b497d99b61ec8bbbec0c03ffbef3d5bc39805989eccbc8c9f40651c1344ebad7795da518ed719598f04c0005701f35d0703e6a59c63664b47f801b83eec97d99c4fd50cf190c8296a7a2d6a9402cf3193efaca3be800, 0x188ad03018e9a32b49c06000189faa11a219298c70002b80f9ae8381f352d5a0c4c4fd53dd989ecc4c285cad23443255cce59bc492daf80c0000ae03e6ba0e3ab3af1f26c1ddf2ceb1eeea5f37775daae080109871baa627, 0x807c12ccfb22eefb2fd000ea802d790e6c4e5701f35d0703e6a5f395bc6e4c4f66261c10c9d6bd75aed94712695a254deb863cc972b7040003e4ae03e6ba0e3b500103f6c2fd5fa00007afd5fa001eecae03e6ba0e07cd4b, 0xed4180de25a16e91a82766a543ff9ef40016180000c456996668d2a0005701f35d0703e6a5bbbe59daafd52a5681832c86000189faa0f92b80f9ae838777cb3ddd4be6eeebb55c100202d790601feb7a3b989598ae0c9dfa, 0x26867baa7bb2b80f9ae8381f352c7fc77320b586a2b8c8352bc561316402cdb0a9ea664e66b2820d2e26b1351fe00313d14ea9eecae03e6ba0e07cd4b3789685bd2a1ff60cc85fa00189faa0f92b80f9ae838777cb3ddd4b, 0x1d53e862733c4d26833a0168f15858a9f4be87f80003c3c8790000123c879000c4fd507c95c07cd741c3bbe59eeea5f6a0c06789a514bf43fc622b4cb342e5691a21934266acd4b64c0db1ca94f61ba98600017eb13d14, 0x7979af3001b040080b1daad175279ea8ae8e4d4a000f0400d0b00196656cd127064c000a6f765701f35d0703e6a5ab4cb23fe954ad27064000754fa029b138f2234350860ff31d2ac9833a99a02d1e2b0e996297d0ff, 0x3f67b6b5f8900000575740f0a00039966e09cf50a285efbd37c595554288e8978100000405ec11dababa077d000ad13cdcce80003608010163b55a2ea4f2a37d2ac6b97cf4001672937eb82000b974f8e65fa000d60a4949, 0x19149166f8d017e23c7967f1a0029252357de3c0023c651e065bcf71a1e34002fa26b62a6c8d0f02000ae1d7a1683579b8101742c007540e786476d4a2ccad13caea5e7e06fd6a6f0aa4fc5f67c27e24e5553ad67c579800, 0xea82cbc8510153e340015c07cd741c0f9a9789cc875433c62797138bd1eec53193f1a2c866d24574323c800b478ca3c0cb49f2343c080022329667931f20000ae03e6ba0e07cd4bc4fd50cf189e5c4e2f42ea14deee530a9, 0x2b80fbdd9935d5d51ae8381f352d6b3115e402fc69672635bb0a1ed1955aa660e3f2e00254525195e340015c07deec531935d4900c8627ea8d741c0f9a977a0cf138313e05a62f266202fc6ca6191493c7f882cfe0400627, 0x1a1f1800753ece38eb71ed3ad35ac50d0f8c00292ab8a4784bb37b60003a4746ba1d2003aa7a3951e34738ca57184a91f66f6200313f542ce63c98fa222232bd1f661c729bd1800ad5848e57a300133cf6d6a99838fd1000, 0xa97cdddd5c100264d202eaa17cff025feb336c152a2af645dddfbdb7d84fc9e795725dadec8ba024e420df81f2fec47300b478ca28aafa26bf1899198d75aecb4916f45e040000b1cd2a074fb639bf1ab51b63da72ac3cd9, 0xf2bf78e813c5dcf675c76b1efa2cc041b9f7ec91bd9903f42ce80001b5c7db0bd727ff780056e9987b7eb000c4e0f9c7d0bf8c00313f5433c624c77970003e4ae03e6ba0e3ab76a75e6c1ddf2ceb01303019014d89faa7bb, 0x174049c841b3a142e6613094a660b4eba2d2000dc1cd2653e252989a16000ae03e6ba0e3ab3af1f26c1ddf2c099d53b57580c029bc08f2219f58c854b1a985073627f77cdddd5c10024e8e69327ae77e52b027b7348c49b8, 0x33c4d28a198ea73435d0b167c6692deb8a2ac9cca6343a0000737542b80f9ae8381f3d63c090ca96353ab76a75e6c1ddf2c098180c80a6f77cdddd5c1003f1b9fe04bfd666d82a5455ec8bbbbf7b6fb09f93cf2ae4bb5bd9, 0x10ed122b50b10e0036a6d313742c00339697ae35db2464b95f44f0263ad1b42e6bd32cf19f6c8d8f8f5a6b26dad901ab4a7000398cc6ba334cf8ca6b8c68c9cca000c4fa27aa7d0016bc87310c234570d83ba77663a52ca7, 0x3294942488734fae593eb8596f6cbbd99c2ea5c43800ea9f41a5b3ed71a2d92b27e2395b1a32f63a69f3f896d367d5a89dfb8a69c00659d1025800689a85aeb5de4eaf5c4653b4b67d19f2b6b865ec7593e7fcaf9b31a096, 0x976374ca000614b46c5169001d58ae03e6ba0e1d79b01f3d6026060ed402d1e7545e5e048654b1a989c8d0f2777cb0c80a6f77cdddd5c10025a57523ffa1629689d31a1a24e8189ecc4c2664cd99dd04e8934957c497c515, 0x724900585123280007c95c07cd741c756ed402d1e7545e439b13baf360eef96758f7752f9bbbab82004ba177f2677eccb612746d1c7fc62543e88c3d67208ffb5bfcc5c32ec51ecfba7920dad13a634010e89a2a9cca8d3b, 0xd77ae1a519400189cae03e6ba0e07cf58a97e04790d4017d59d79b0098183b523c2d3a2593eb810eeef96190a4a650ca000ea802d7915c07cd741c75675e3e4d83bbe59d63ddf37ed4004ca3db9a5e5565aee5944ff36be5, 0x593f74e80002b80f9ae838eacebcd83bb7755e87cf58a97cdee080122c2bc6676b9f64f1b0cd21f45dfe2bd183e8dc393e334e0031395c07cd741c0f9eb152fc08f21a802fab3af3601303076a4785a7448a6f2e65193eba, 0x360130300a6f03e5ea58d4777cb0c87bb77570692994d15ae6bd1a7d767426913f7aee49816ef0282c11bcfb328003aa15c07cd741c75675e3e4d83bbe59d63ddd4be6eeebb55c10025d0bbf933bf665b09b48063ebe83fc, 0x9982b06558815e000ae03e6ba0e07cf58a97e046a0f2eacebcd83bbe59eef9bbbaed5704008e601621cca198d75aec8b0afed64f1b0cd21f45dcef9d03696220f9680e506c4380010e02c7315c07cd741c0f9eb1d5bb53af, 0x6ba0ebec838b71f75c9bf776063bea12a716d6c9f190000f5deb1be31c0007c95c07cd741c756ed5d61d79b009818053754a96eef96190f023508679710e2be928ca3993325293010e003aa10c1a83cb1396731e4c4c7130, 0xad4734d380001639baa1a71d3296678c839b48cd3800ea8bcb139a7f6c736b774decf6f57d0ee97069c00627ea97a0cf56ee5c7370a1a700189faa7b1f46678c4f8f191e4253194001bfb7edc125875f9fe04ca4004ae03e, 0xe59d63ddd4be6eeebb55c1002180530873789685ba46a5464d757c6e7f7faccdb054bec8bbbbf7d8f6c9f93cf2ae4bb5990174049c841b32839805a3c65069c9919899faeb5d9160c0000ca0e6ea869cc4f662612a074fb6, 0x6ba0e07cd4b650a44c1194971364cf18937743cc10002b80f9ae8381f352c770d01676f7a1514a266500015cea7d9871cb4a222ccc10006b0608b180003c21c438006b058c43800c4fd502615c07cd741c75675e3e4d83bb, 0x15b8dc1cd2658515c4f5b0bd98d3800ea87b4eb4ce14c312c2194001d5179627f765701f35d0703e6a59bc4b42de951829a2298ca753cbeb378958330400123522b03c495d65f328003aa24616f89d2d1bc5e5eecae03e, 0xb6067952fb22eeefdf63db27e4f3cab92ed66405d01272106c319b69a86ecd3eb8d6ed271b012001a2cc0237a0269c002b8ecfd9ba9fd01cc5701f35db8269c74aff0cfae8cc2559eb0ea312cb0a218f5c685cd3a2f81063, 0x1f352c5323c99c5a4db1ca9693dc6806300189faa753cbfc48ae03e6ba0e07cf58a96b3471f67ecdf43ab76a75e6c1ddf2c0981804380b2c6609797bbe6eeeae08019a34a853106b0960d334b45702c968f6da5fcfeff599, 0x2c660979627f7752f9bbbab82007a9f66ece38f2facd3280486a063b08311584ce36c72a7bd2f16667a5a76d4c1666d87b22eefb1ed9d0d71a2cc0237a3940957812000399a5acbd746612acf53a0003aa7bb2b80f9ae838, 0x6ba0e1ddf2cf7752ddd76ab028f3e34f7b60340e84b0d70678d3aca00021f13f542b80f9ae8381f352c00b8f288386a02934fb38cca0009a34a8535810c6003aa7d01f25701f35d071d5bb53af360eef967580981804380b, 0x7b639472800ea80f87c95c6ba0e3b554b777cb3dd887016bc8db1ed39418c860d4c4e468987d02c6609dd2ca188ac27b8b39606789a5149a0b370eb0ad130eb5c1d0b60510728e5001a2cc02afa390e80000bc4e3e4ae03e, 0xadc3a62b000a5f2c06843a000350790a61896116500010fd50a2280a7a74000627cbf33b890a61895ad33194001d5005af210f89c7c95c07cd741c3bbe59eeea5f37775daae080136c7b4e50631e446886194b33ec8bbbec, 0x971c4ba6b0a5a397cb51bb8cf5b87486788a0a2a1cc15183a4000e62b8ee9dd9b83e56c73f2ff30daeb412f58ce0000f4f9b125a8b500001639b13f54f763c86a2ca99d3355d1d12690e8fd9898ac6e0e69329f1158004cc, 0x7b7d53e82f21cd89c74d6b99b4538974d14c31083584961350c49bb34fae1a5acbd75848491984aabd632e820a261b428e9001d53e808701658cc12f2c4feecae03e6ba0e07cd4b0026e4e89343f70ea68d2a31229883613, 0xa97d53ab76a75e6c1ddf2cf7613030087024394ca2bae6eeeae0801e7f812ff599b60a95157b22eeefded93f279e55c976b7b23dc74c1b1d20001f15c7743e5ae838777cb2a588701658cc1177e6f707d93ecf762e9c8456, 0x305d5179627f7752c090e5152320860633f675bc4f12e9a3aa680a618961009000eac5701f35d070ebcd80f9eb0130300121ca21f13f54777cb3ddd4bed4004ca2ba3a03a4668ea235e2709d2a1ca000ae03e6ba0e07cf58, 0x328003aa2f2c4f456f419e3123a4770d0b154bd661940012c26c8b219a74e7c8e90012e28a8b31ca003aa2f2c4e3c88d0d4b088f28a99e3132c0770d0b1418c000f92b80f9ae838eadda9d79b0777cb3ac04c0c021c05963, 0x777cb3ac7bba97da8059633040495a32852218c71994024003aa2f2152320865814794549c1899ee74c684d9328003aa2f2f765701f35d0703e6a58631cb7a09c189328ae95c4b41dc34059d8a0c6003aa2f23282ccddcd9, 0x1d4a4400627ea9eec7190c3043115a52afa07efc4b3a1d5340ca000ea8430718c815389ec08a6305a98b38e7f1384e679d157c6deb5cf52606080010c1c6323090ca399e88c10000c021faa04c2b80f9ae838eacebc7c9b0, 0x92515800009f2d1580045689b1340031ff29158000872c6ca03186300184ab71cc874003d2ac6c24bd40003e2b8d741c0f9a9665313f54f763115a659fa1e956333acbfd4d48cd116e3c86a56eb106dd658003da7efc4ccd, 0x234bb367f91f24c1626c568ce942dec922de5b76896d0005727bc92a27454cf4920005701f35d070ebe494b033c69d6ae47924002495bd1682d769492000c38786d19240012823db7894000467ad119c0064df3119c00456, 0x243e4ae03e6ba0e3ab76ac4fd51d79b0777cb3ac54b09818043acb1e46505baca522aea1d6a6c26746b59b657c59c984f5498352c22f5fa090198dc1f8d8139fa2ae6e005dd7bbb325ddedf957b2a95df93f725ec9f65b0, 0xc65b4e52f52de18c0043ad4c59c73e1395e7449856b2de002669f19995b87396d0005701f35d071d59d78f9360eef96758099d531386010fdaaa58123282dd6529159635079584574bd7e8240875a9b0986359a5b431800, 0x623d3709abec2459c73cb62de00313f542de6f0eb291b08298b78008745bf531671cecc709cd796c7455f1b73135ae7a9b62de0007c95c07cd741c756ed4ebcd83bbe59d602606010e04965d4b32989faa0b71e446965291, 0x1cf2bcb78001f25701f35d071d5bb53af360eef967580981804381259752cca627ea9eec3196f574729287121d5a9a6ad6a3e218c00627ea9e26b59f14cd5a8530e799e940002cb07c571ae8381f352cca627f76bd4b7de8, 0x33c60178ed1af48ddaad009db91d5794f001b3c4da6134b3e56ae47d16603272378b8600006cf4a0bc5309a529e53c0022a7b23dcd3e476aab56d0d2f29e47548e1642053c0053fb9874548800af48de7da50000573d2967, 0x7cd741c0f9eb152fab76a75e6c1ddf2c09804965f540c7d9cca753ecc5bfc47bbe6eeeae080158cceb0a65f537a74eb2b8e7b5bb9fe04bfd666d813136ea97d9177b053d5dfbec7b62992024636c4f3ca96ded62c87514f, 0x1b07ba14f000c7fb9863000130ae03e6ba0e3ab3af1f26c1ddf2ceb1eeea5f6aea989c3008702465165863ea7d9bb396f29e6005611119560b0a0a63acae2b716d2626da7a8600012bc98d6e9a67b4c00000c021f1395c, 0xb8207cd3e8aca04a8ae03e6ba005c7f3f459ba03006329ea970234c5acc4529a619b6a7b44a602d2abc006c7d90681e9a61001b11746c57a669c0006329f8fd8c233e92653af0883169262f1a5000653a5194000027ae194, 0x7d869552bbf279daf0215b7b7e54c806329fce8d3aaf597f416a800674d0b4eacb0017041f38fc09a2b9fe504e407cd3f3ad164a8ae35d0028b3740600c653d52aaf594b954f4db4c3c49a9a9abe6abc00689c58d0965000, 0x4ab17e4900061869de9800b8207cae03e6ba005c7f3f459ba03001837b667d9038eadd0dd79777d86943194f5acc4529b315aac31a669d4c05a574000b8207cae03e6ba005c7f3f459ba03001837b667d9038eadd0dd7977, 0xe04a0b46e5f4c29ec84b2f5da89038871001704b4de81e5d37b3c61f121c6606d652a9fafc0710005701f35d0703e6a5969b747586a5408880cf6ab5066b974b48000aa0cc198003782de6022444bb55120001cd9c4cc092, 0xe2496ec1db71d6d4ebf58f5ca1c40064d54c3ac0003e6e4571ae8381f3d62a5ae8b8207c00b8fe7e8b3740600306f6ccfb2eadd0dd79777d869552bbf279daf0215b7b7e54c806329f8fc265f5614b45300eb5abcbd86320, 0x7007f9fa2cdd1d5ba1baf2eefb0300f9eb152d6a8716181c40003e6e4571ae8381f3d62a5ae80e391000dc10306f5c781fe7e8b374756e877faccfb275ea94bbbbf279daf0215b7b7e54c80f7836fb03063f5aba751bacd, 0xa4f2da780d42d200281a503125a40015c07cd7400dc171fcfd166e80c1cbf1ff02d1acbc0fb720306f6ccfb2071d5ba1baf2eefb2493d3c0856dedf9532018ca787159796176871001704ae00107cdc80c1bd71f667d935d, 0x1f3d62a5ae834b7f952bbf279daf0215b7b7e54c80f78378fc265f5e5fc0b46c924f6425120715749205b7530e20001f0186e407cae35d0703e6a58b6cdabb7c50eb2d259cc7931b595a926130a082d800237af45a5260ac, 0x4c238b2a4db633a6743b544a19093f000d1fa04713506a98d928000697ae3d2dc1003cffeca904e62d8c82db55d754b4800766b96f80b60017040f95c07cd7400b8fe7e8b3740606e4060ded99f640e3ab74375e5ddf63d3, 0x480000095c07cd76e0b8fe7e8b374038eacebd52b720306f6cc97777e4f3b5e042b607fa1bdbf2a643d93ec0c018ca7e3f1f3d62a5ae80e3bad57a7e0e2002e09a7e75a2f456502540079faa5c08b2b36c0758cce9a1169, 0x54cabfe82d64a6bb63b82400089336aed8eeb315c641f146e4591b615333557800596a995d2a60000f9b92cbf4ab192a75349161553000c7e20f75a37af41e8736714aa248cc45a5040032687a0f40002a87a0f40002a824, 0xb08abc0024836c2a5904bd4261c40015c0037041f35d070061b91bd1f3d62a5b8f03fcfd166e8eadd0eff599f64ebd5297777e4f3b5e042b6f6fca9901ef06df60600c653f1f84cbea1c412040107a37466eb212c33a5a82, 0x7d92d8004929512a0006143acae21d4f5ecd2a0001ccadc7b5e9d6a1c7248007bb58c328e64d37a6000dba4fadc6f09c1d6c28b0a7d58a5f4ba00074dece99ab59b63956056a8002b80f9ae8381f2005fb54b6e4b5988a53, 0xdadb55994c10018fe496143acae21d56eecc38c989b79eb48ec11b630c5b7468a78740003194f5963e4ae03e6ba0e39654b5d18ffdddc10032a18c74b467d2660994317d7a5400030d43a5b5039820000fb8f483667d9177, 0xe92653af0882b80f9ae838eacebcd83bb77462c7cf2ceb1eeea5f37ed40058ca3214f9821a0aa493339552a97c2f8fe2aee554002beced2c33380064d2c25840015c360ee9ddbec7b077c6493a7209240024915405055000, 0x1f4f59f5bfcfb683c0068a2b80f9ae838eacebcd873777770400ae40e4aa6769627b3078bbbdb5dcb900068aca106e0d2e45c8002d25c1002573d94ce2c36667dce92aab95575407b2fed07a0f0017058c060c7e18ca7a33, 0x83defd078002b80f9ae838eacebcd83bb630ee83063f0c653d19f49329d78c5f4be05a2b285c1106618260f9e59d63ddd4be6fdab0a4f2a46b58eb4c155598523ab946ac86d266041eb916dbdb2e85dfc99df7a2d849d241, 0xb485868e49f1822a80015c07cd741c75675e6c1ddb187741831f86329e8cfa4994ebc62fa5f02d15940260f9e59d63ddd4be6fdaae0a0f58c328e64afadc2ac551bc27075b30d844656927d9612c4fb1ec3eb2ee1ca02bd2, 0x4929040a5b0193c11fd20e156000ae03e6ba0e3ab3af360eec7cf6a775cb3ac54b0981821d318c7e18ca7a33e92653af18be97c0b28186f11eef9bdc141e63c98992a495b8de1383ad6130a2c29f42ce580ab15598524a32, 0x990eba588363018ca7a33e92653af08830c62d740aa8bd2dbc42c6398b0ab71bc2707eceb50e31e64a924fa1666ee580abf656650fcc4436a5e880aa0001831f84c2b80f9ae838eacebc7c9b0777cb3ac7bba97cdfb55c1, 0xe6eeebb55c10032a0c79313255b8de1383f675ac2614585248554fa631d2d198b21d4468ddcb6e92653af18b11144231b4c06039548b0a4f1514550002b80041f5c16ba0e3ab3af1f3da8d83bb775cdf96758f761831fd4b, 0x449613c5acc3ac3515c5961546e4592828872fe2202c1540001f372030571ae8381f2005fb54b71f9dae0f3f459ba0262d5b03d4fb30e31545bc550000c018ca7acbcb18fc2615c07cd741c75675e3e4d83bbe59d63ddd4b, 0x46f938bc8e6ce2954491988b42ac0003e6e4060ae35d070005fb5c171f8133b73f459ba3ab04c0c056dddbbac7e090c36ebbea517463af54a6f78817777e4f3b5e8d21207fd97437d8c33a58717b7e54c81651f352d57ad5, 0x2b8d7400f3f459ba0306042b6eeddd2a56e4060def10f640e3ab74375e5ddf6024156fd82663f30dbaefa945d18efc9e76bd1a4258674b0e2f6fca9902ca3e6a5dacea7d9e490c90006dc564be42a85f5e0c10018fcc36eb, 0xc0856dddbba54adc80c1bde21ec81c756e86ebcbbbec0482ac7cbf6a977f9df93ced6f6fca9901ef06f1f8aa1d661b75a37619938bc86329f16a76abe5843275318b0cd82b0ee575c41980001e5ec62c005c103e0f9c7e76, 0x306f7887b2071d5ba1baf2eefb0120ab1f2fdaa5dfe77e4f3b5bdbf2a6407bc1bc7e2a87584c30dbaefa945d19a3484b0ce961c51b96565e198b3dacb66324ce57dcaeb8833000b8207c1f38fcec571ae801e7e8b374060, 0x54bc43d93af2eeefc9e76b7b7e54c80f7836fb03006329f8fc265f5048618a2e8dd19bac84b0c46fd2c550eb156a98608665747295c0c87a762d29a24048002e081f07ce3f3b15c6ba0079fa2cdd01830215b776ee952b72, 0xb82004334d227e4f1c93c0ed6edc7afb0254e5c330001f3c183063f3605701f35d071707e2f933bfbcdb09b44823e9f1c1f0e41980015c0037041f38fc09cfdaea2cdd056dddbba070061b91bd1f2fdaa5e7603fd5ba1dfe, 0x9db62cb39313acae2c2d6eece324002534482ac0064d4602a80015c07cd741c0f90cdd5ba3b59254d849f93e7ae198000f9b820fb830603618fcc3066f645ddf64d24824fc0a3921ea198000f9e0c1831f9863605701f35d, 0xd79501479572adaccab8000e5ec0648eb41e8555d2a9d268c22d029125794648000aa0a4148002ce4c4a553e4600010a967b0b623b3a150013e27a98942a0016b1d61a8ae1079319eb3ecc4a0f00135c73d85addd9d07800, 0x37aeef887b203fd0dd79777d81831f82441c3e6a5866d18efc9e76bd1a42455eeb619d2c38d7ac9c2aaff3dbf2a6407bc1b0c653d537d0182bb4648ca3992f8ab96741e2ac007a21e4432b74cc3da83c0045a9f60a6f4138, 0x1f37040081f6e4061fb38f37b52f9fe04ceca95166e8eac180adbafe878fdddbbae21ec8bbbec048198556ebc9d5e8558e6ce2248cc2558b40900003e6e4060ae35d070005fb5c171f7d702676e7e8b374756098a94adbba, 0xea2680015c2f1bff74f0f6d8e3dae8731f20e2a5b70f9d5490419041c854003917acf5dd7f0638883800024462fdc558c93200007cb592b80f9ae838e0c4a9c9ef9e8ed84c713e1920001203e463d58558002b80f9ae838, 0xf9b60fc02ed983ca490002683995ce7e8c1c7ada6d80736eb653b2f59ebbc648291c0015c0e6ee40fb8ff90073e6c09ae49040042884e1c91800084f0a37db6c744e8c6b0d60001cc4d3720306f44d0000e607db609a, 0x763bc96df6e7b6b88002b9f6e5777f604dfae742cb694548b118ab9000b6fecbfd766d75c305954caa9b495bc08abdc7ab9000e8d18b8a554709c58bfe00abc0026c4d68c5550007b6e9cbb2a6000e0cebf326e0da02ba82, 0x8680000f6f17f400313bd27a60031fba3d88f4b8174fcf4f48006c4c7ee8f75ec53d4f18419fe12e47221bd2000e8dd110878c001c8b8d554daded93e766b91dea2c5ec001c6b63462e1a042e4000079d1bf20b4dc915fbd, 0x77afea02aa54582ea31bc3bebb9dd6b96dcbb8e1d000fa5f65c6b63075edcaeb69828d67d80d782c8ad153f78c6001d13a3db1b6b93b86360dad550bf868ec5ee7d3f64ff5e5fd9275cff713968740000f82e45e2fce1b8b, 0xe23ae597b4bce138c002db55cc9e5b6b79ae0032868ad16ab65b6b79a8003eca73bb12d8000fbe6236d6dc1e950000ae03e6ba0e1b5b6677ac59edbbf5b636f724062bf18c003a2746e376c6dae681ca1d369554f6dd98fb, 0x9a935c736b9476cfb1a344d762488ac4ba040001f3d3d12e8c00ce3a05cbd982b7a1738c0063f54bcbd1df026369f346de7654d4f1a50b0018fdd1e50d15a2f75aad96cc6cf53c6106d4f2dcc8a04001a666d9a935d9d72f, 0x699d517523f1db9b66a4d73c68ef5cb3e6978d35c2625a6b9ba75639a8001cf03e7a6b3400a97746571ae8386cdbe1af1d7722fd9189bf70cdacd813e8c6a95dfca8074a2cbb3fc1f6ecdfd0ba7c61ca0f4e3d12d3076e6d, 0x3604fa31aa5074a2ddfbb31f72a0bb3fa7f82e9f187283d38e814d4e80fd80003e746571ae8386ccd78ebb9170dbe1b593e002fd9189bf36118d52bbf1f6ece5439e7f42e9f187283c0e9459767f9c1de9f6dd12a5d66f12, 0xb3cd39fae24508c535bdb766ef4df9db723350000012b80f9ae83a54ae89e9f1259aa5fbeb867460e1b33f66d26c1b5e1f17eb6c6dbe57ec0001f39e7a7db400a9759bc49af1d7722571ae8387ec8c5c33a36cdbe0dfb6b, 0x78c20e21510000a954834b593ae2f5b25a16000ae03e6ba0e15536b70ce8c00cd47f6c59f7f3f9c7409df93e3bce466a000360579c513e6c236ddb4062bf408003fd7b738d35a319c60011422fe0f38c0015c07cd7400adb, 0x6ba0e15536b003351162a570c0e945b8a27ce2fe77aee68e89df9761f7043d83c37a77d7aa707950fe85d3addcfb9771b967eca6d40753575ea344af2766f8c3941e1db9b47350bd73aeb169f812445625e50633d9747a3a, 0x14471b33f683a069200068ed24715110018fd8c663e0420c841eaca1a2a646ad3de22086c41a200000095c07cd766a03ae688b145838554dadc32a57144f9df976746e2c7dc10f617d6882ea5689e5c0b810000f9d195c, 0x88558c0064ea55528000e6c7fc04f1f02ce27e04911587b4a800652c08fdb19e5fa94e0685e895a2c294e76fcdad0803a80ea6aebd450b0018fd6dd10fa0a015d7aa1cd42f5d09222bae716c4b64f94375eb86339be9250b]
private def c_0_3 : List Nat := [0xf60f0c2cb707f48adf1c3a7a742f023f6e7b00ec7b4251ab1bd2e89d3bea68858f001f4becba274639aa5650d15a2eb42ad4e6c6ec1e6eb1e0016db4b592a42ead830018fdd13d3747bae6e1ea106f1ab1d680007e049115, 0xcb76e2dd000d159411c2add17686dbec859e975a9590b70000ff09723910edb800d159411c2add17d4763acf4bb642d0800c7e3891deebb2c003e93a3744a09c6ab97658cd552db6c7c15163835ecde7ece527fae2c7dc10, 0x456f8e1d50bc08fd8ae3ad2741ca062315c5a76cb2805756eb97f026369f15bb30d1a7a1952422c98d2e2de5e9eafa94de029b4a4005df292852795e5001d4763acf4bb66ae2800c7eaa9d13a3fa5a2b75b226367a841bc6, 0x3d420de3650d15782dc3f6000c6e6465bbc00031ffd25b6c6fa92b7661a2b8168d485717a7ec859e975a959ab74003e93a2747f656da82706e355cbb2c66d8f82af6ca4ff5c58fb821ec1e1aaa458de5e9d10c7e165b83fa, 0x786165b83fa456f8e1d3d3a1781201e3ff48fd87354add7508f508378d58dfb000c7ff49d1ba2504e355cbb2c66aa96db63e0a8b1c1af66f3f67293fd7163ee087b0786165b83fa456f8e1d3d3a17811fb231a536eb4672f, 0x504ef5fb000706a09b18596e0e35d13a3fa4b6fecbfd572ec8ae705ca58cd712f6c08aa9163797163ee087b0786f4dfb00bd82bcd41000b1ff49d1ba2504e355cbb2c66aa96db63e0a8b1c1af66f3f67293fd7163ee087b0, 0x6e23e789bf60009256d7d22b8fdb9fe04a161cdd48017ec001d4b6d0b2a2c6bfd5fb9f51eb3d7776ee89d3a90018139faa42b8d743cb7205c8b0de83ac3eda4d83bb775c40bbd0b000c58ae35d71e1e4398f93afc286bb83, 0xe8c365f6fdc6c8d67eaf0d798fe5ebf0cf984e9dd70b361ec1d3b994d742dfe878fa6d6c1f80007a8b5adb8a17d42c0015c0e6ee5c7b6c038fcfe1fcb6cb05c0041882fec1f98000e6e3c0e3f3788f100015c492d743cbf6, 0x7acfe4e273e74e1dfe71c37623f1fd529000163d901f0e6b6dc9878edc5ddadbaf742e9dd1ef26c03f06c8d583adb7ee3f907e709e0bcc7aae289d7d47743f0000588441c9ee7b28550b01fc255b7099f073f18fedc0fbf8, 0x161ef07807aff5ef0005b407dfc0581b235dd1b9171408116bdc750ff7b7020000764ed8590aedd1ba0008441ca136fc5b6ff6003b3f6f4a42c8576dadb80fa2854dcc0bea6c6dc0037e2db6b2d7db21db3b3cc3ebbd7, 0x1aee19c1aa677aaa8b9b6918e0021107284dbf16db6efb3cfdc4fb73b6765ebbd66e8d65b2529389cc3ebbdb6db42c1fbf731c0fc0001e07e0fc0001ff7ab682c73f7f0081b235f3b7f6863fb77bcec5ad8be7223541f83f, 0x6e80001215c07cd741c0f970ce4557a8b360ef5b5b1645a709dfb6e000e19c893b55e001b5b7927c31c002db8441ca1303f1b235c63b837fb001d9fb771eef5c33a954cabc1f8008441ca132dbfb3cffdbb5d0b20f6a5b64, 0xfa4b6923fd97fafda114000e4f11ba2411ac001ba7af6eb7060b87371edd000073038db1b33e418105c003d7844570394265b47660b80107c3e41219007ed75c935f07035ea5b6670c31c5fef87b9ba319fb26dcf16067b0, 0xf742840003e745a29d1f012b8d741c5c15c5939c36765b60907c801e5f8ff8168d65fb133ce7a48e25c8e35320752dcb6e26eb353741b074ed6c5fbb1f4f5ea94800516ae5413fc6ea0018f9032060018fe3948e0004d0d6, 0x6c39b95c77770400bdb9a44fc9e3b778be67d87b281b0340015c07cd741c35bdf02ff743a3156ebedd0002b80f9ae838048e4ea226b6b6ebf740a170c5cec780007c571c33a3142d741c00177afed6d9dbe6ae45b5bdb, 0xdac4944f1ab8666ac0068ac7fc0b46f2fbcaad96db2f622d3198e9d657901abad9c35858003c2797ec3d9410bfc000ae00107d7047cadb6baf6dfefd9dd563edd40ddd0d66f2aaa1eeef6f28006d2d64e00bc6c2e2c1ede5, 0x819ec1e29e3b2d9030bad8a566ac006d5dac8149289e88185c0032b65565acb000d158ff8168de5f85cd5ad8c80cad956db3560031fe8ae05cbf4698756ccc0d5d2bc80cad956dbc2e000d83563594ae95800af5c07276d5, 0xb839396db2ffa385965b426e8cc51d9e365585f202d8a574ac007d01340059d1f7f4aa372f9ee501d4ea0e16001a2b1ff02d1bcbef2ab65b66c1d395c07cd741c35b17f63c123b130fc06e0e4e65ebb70b1ab7681c9ee7b2, 0x65ff419d342d048efa7b2ab8b8d2958002b80f9ae8380488c5c33a37459d96ddc1003a2b97e3fe05a3597cd4dd06c1d3b5bc3e2fc50a2da17f4ec793b385796ff1abfa14af386b96966ac007d0d158ff8168de5ead8c3f01, 0x57387dfea6b484ef9fe13e18efd95b3618443ee02bc3a569f2cb61ac68976e2a975a179cd58004d77176474fb8a00135a5d59f6692e800d158ff8168de5f65b1a353ea2d4ba7ec8c340034564ea558ff8168de5ead92126b, 0xe9f6580068ac9dc07aa2f23c785d35d29476989aa2d36898a16c2686ad68a95800ea8ca3e834268dae694800d158ff81529e966acd58002b80f9ae8380488c5c33a37459d96d8f9b820074572fc7fc0b46b2f357f6719a8b, 0x18699d0e6d764544939fc720035eebc22a7e04943dc340034564ee03d51791e3c2e9ae95e34c80b613434e6ad659a9dc5d72d292b2c8b4168000627b2ca5f897545e4b299d7d04f2ba99431ebfa8ef1b32cb8a003646c7, 0xb400016db4b592a42f5e2a57ac7b2df11655bcc00354672c972de42654d419ae5cde20011db54cc7a6f31800d156594de4ee03d51791e3c2f89f3034ec814a51de636a9a6f6e800d128ed92b54c6d98c007516a5d3f64660, 0xea8bc8f1e174d789d4dd96dbb8d294d2bd128ef31e1a4c4d5169ef16a1959a5e285b09a2d16f90017074564ee03d51791e3c2e9afece275b6006d061ac72a6ecb280dbb8d294e89476989aa2d3cc7bc5a86f3c50b61345a2, 0x6eaae5fee1f4d6efaa593e18ed987dc0578678f0bda0df3c494be39a578d3203535a1bf5ab65dcd6d2b5cb3afa09e575328bcf7f51dab7ca8ce7b8d2b001a28f1f01c9cd3b1433e679af75e1153f024a1eefd001a2b27701, 0x17f42dd893b274dc371396a56000ae3fb74a1d8d83766d6d6d140bf762f949d0721b6ed2958001ac0907cdc107c004ae375a57089ba8001ac0f9d168a747c04ae35d071d51796270488c6e0e4e70d9d96d8f9003f6719e52, 0x332b2298d310017074564ee03d51791e3c2fbf568353003ae6d05c5bfb976d0000670ce5905fd00189c00a97e25d535ce54675f413caea56f732d000007c571c33a2746d741c001c674ad6d8595c4da5141b0462dadade1f, 0x57ac7b2df116554c4001b05b06b29bd370017074564ee03d51791e3c2e6c313adbc734c71a529476b4da21a66a98a16c3563594de98800b83a2b27701ea8bc8f1e175b76819f7d06508eda26405b0d58d6531a62000d834a, 0x706d7dd168a747c07aa2f2c4e09118dc1c9c571c335dcecb6e6a3bddd0c58b99b07b6ff6dd02045af70e17b2bfd033d83c5a5678f0bd3153765b6ef53c694a731e89477bc5a82d334cd5321537c50d130d2ff696b270e66b, 0x3a29c1b759a8ef698ee862c1c8d83db844ed2dd619806ec4736b9fa1bbd7fac9d7729f2ff6d67db6f1a3446ea00003fd0d74d2ea100ab4129e53800575d4f0e5a000189c0500a000c7c0500a001d50038070003587c83e, 0x7f6e35165c500108896425b82dd77db9d6d96e800073f5efbdecbfb4d88b1f23750003580083eb826adbade562d4c7292b97f86ac0015c1ac0f9aecd477bba0edaafa62003aa2f2c4e5706b03e70ce8dd135dcecb6c125c1, 0x82cdb1b2c17f9f058003750e6e35c7b9181f7d41bc160001541b3a5459055fd8370ecdfc1b800bebcffd87d92bb059df95b3b8ee2078007fbf679fbdb0e605c0fb8f45ff01b60c08121d5b37b437b20e078c0000c5924bd9, 0x7c571c335d071704b99b06d700955633804001d1bb22b8fedd9b6b6b6aa85f81f762f94390db805b7778fb0821008003fd7b62fd16bf8de20002c7b203e1cdc9c228381e3b717775ee85d18d5dba000398176e3715ba8c0, 0xdfa4f8bb6fe6c2f0c7dfb08206ac0003ecece3d1895c70ce8dae838b8200552e33ca49adb593e6c2efd8b4a81f65d9e8bfc37ca09f1c1e0e5bf80015c07ce19aedc13604fb743bf9a9f677e8002b80f9aeee87b300b7c800, 0x6c33487d7040002acae03e6ba0e1d79b0e6eeec00bdb9a5e57ef2ee278f65fe76b1efc00000abdb1b68ae03e6ba0e1dd384361b89d7b96cedbfc0015c3576eaa941607d704126f9320d75d1b867229ae6a22a070dac63fd9, 0xe09ba09d4d454aefde19762efec20870b0005701f35ddd03e5154d4e0dc100015c360eee069742eefecf60210420005595c07cd741c3af361cdddd8f9b83c00bbf933bfc109d15ff60f0f800002b8eec1f35d070f020813f, 0xe74002e0979af5bac418668bfc3c005c10f593b759860cd17f86800a859c78170c001b636d0246e65701f35d071ba064ba2cec8ad55396762daf85ee21920001f676e16e3f858002b80f9ae838b82005c33914626c09f0c7, 0x7cd741c0f9b82049d7f0c360249ddf37e1bc3e2d0aae75bad1b814ab2e489f9b46c3349fe0faab20007315c07cd741c5c16dc049d79b0777cdc10a2ae1824b86f0f8b42ab9d6eb46e053ec5599a4e489ff4000020cc345f, 0xc84d2787800c6d909a7f0d001943453198740039a38de4ee19c1adb7466c1b5aaa17ff4dfefd977a5cdd973f869bc5d8af6e270ea95edd785043d83c2000e45c6ba3e68bd9b4f2770c6c1b59c217ee4d7b000157d007315c, 0x69393344e55644d1f55e4c00194190e27ea8c99a4e89645a7758eb2d56ce9a9b2c1cdde3bce30e85933bd348ef790f1bf7c664cefbf6caf0ddffc2780f0593000778c5f8c073636cfad219de37e8400313f54698cc5abe9d, 0xf08d27c36444efb3800627ea99419366aca8c8786e4ce1ed1f4d34ee8cd3198e596afa7758eb2650d559778ec91b39a462bceacc994e84c98003166d5dacc8b58eb2665d1800321d2ccc59162ce1e00328326e1ac8713f0f, 0x65e2a833da048997eda08f67c17e4049137219c0057ac9decb580e88b42aada1640bf17c550000aa17c2f80000e028058f11cd70400eefca1a2b45eebd70bcbbdc03ef9f4347ae76970ebbfe4cca99ffc033b680ba71b783, 0x763dadb5b5b01c70be9e3377eef4b9c02dd4f09e2fb081819f81083a842488a88f0ce000c310886a23c005c1f64b6c0095c07cd77b582476201c0500bdb1b681c0f9a97b3aa16bad779c72bb4a59100c97eb8fa1c4592656, 0xd75aef38e57d60d296440325e384326b8fa15c1922740568fd6e5a097d97d3af1252f7c4070000aa190320001cdc084188fa842485500015639b6c6da048dccae03e6ba0e07cd4bb82007a0604ab2e89d1b867228ad579b0, 0x1c0004188f1c2001dd977f8af44550000ce2ac0380a01639b6c6da048dccae03e6ba0e07cd4bb82005d13a370d9d9c8a2b55edb8569b0763dadb5b5b01c70be9e3377eef4b9c02dd57f96dbc2370f17d840cf642ab67542, 0xcbf8f9910ad0018ffbc779ef59419362fc61d51a5b4ae1f96f3233dc6dd09a432c68b90f6a6a9664ca342e590ce000558e6048dccae03e6ba0e07cd4bb8219c0701275fc30d80924aaeef9b814b602b4554d227ee4b670e1, 0x2b80f9ae8381f352ee0801dfe03b1f8125e4e05d13a3cec8ad57e33806ec5defd062d0096d8ada85aeb5db4b5feb275c4a7cbfdb59f644db6c9da263401c0034763f01439b77e8ad170eb5c067c999533db3bc6ed231b6b7, 0xb602a8a4bdb9a5037cafde5dc4f09fbd97cbdadc90f70e43d60d9862c9a329f14602400064eff156090ae03e6ba0e07300e25e049d7e3fe186c0cc3bb01c001c322b1d0ec4978001cc6635d6bb3323a00000701402c12373, 0x2b82ac1f35d070ebcd83bb0c18fc260f9b820049f9b46c3348951742ee3ebb5d997f8524109ec25fc0b97e8d28c5180032f4f7550a3000ca1a2b45a723c951c978002ce2acae03e6ba0e1d79b0e6eeec3063f09970400814, 0x226002e088330dc08d3e8aca0b293f4076379512200031e59cc95f09b45888891393e44c0000154a59c3194fc7f704a49b8e0420cc3066ca1a2b459a74e42da749b800000552dc1dd7a374630c65e9efa5dfcfa2bb4dc000, 0x59796060b1b5db4029f4924b452ecf9b80005701f35d0703e6a5860156ebcd83bbe6f035edfde1eeff0dc12a002a94b386329f8fee0f0210661833650d15a2cd39a54e44131511329691198b57597963356bc660bb50bdb3, 0x3246e1652e5636c9fe85a6684ce92624fa266e00000e31e570648ab07cd741c3af360eec12373e6f7047ced8db552cefbdbfbc005bc93ced7e55ec8f77f9bfc9881272403e06aa5254e5cb38600c653c262d6622cc5a6357, 0xe6eeec2602416639576d3eb6652d1ee28ee4cd3480e5001d2fe8688684ce8d78e596e4687280049893e7ea17000038c795c1922ac1f35d070ebcd8737b823e76c6daa96091b9eff262048c71463bef6fcabd92ce1803194f, 0x6188dcc7a17d19a3484fde1eeff206a7be96cbf359b872403d5292a72e59c262ca44839680de82706bed256ed10b7c728000c18fc3194fe97d17b4ef4ed9bdb57e62d19a3597e6bcac63c5595c07cd741c3af81a59cc91b0, 0x227baf46e8caf4c311b90965e9efa5e6b37039598b4c6aeb2f2c69dc80cac72800db1b68070c90c018ca79922b82ac1f35d070ebcd83bbdfe091b98f9a964c4091983397079b98e28c77c00b79279dadedf957b244f75d7a, 0x193bfc0713102463855baf361cdddded8db4004ce146724de49e76b1ca040080000025701f35d1922ac1c3af0486c39bb73db1b6b7f80e2623e6a581231ceecce1466f24f3b5dc13bef6fef79581a6603006329ef647bbfc, 0x156ebcd87377761803194fc7e092e080128c77dc93797b70340793cf2bf79772a5ed6f64950f772eff072f0210661833113ca1a2b4594a4e42d8d3cdc16c00346e8ccaf9b197e56cd6cd872800048dccae03e6ba0e07cd4b, 0x2ee3e8da5997f8527e8ce90429ee9f31b5bf694a30001565701f35d070ebcd87377761803194fc7f70400f0210661833650d1469e6e1a580f9518dfd1fa1665659776633493f13ced644c0015c07cd741c0f9a96048c7167, 0xed62ec95361eebe4c9fbdb81ae49dbf9501ef65cb8f7f60ff13dd55295a40a5b425960af44b22912040007d0d26bb7a9b395077e4a58002ce2acae03e6ba0e1d79b0e6eeec3006329e130120f9b820049e1bf6c3349bc974, 0x533e9e738b6000cbcae03e6ba0e07cd4b002a5fd34e7024000648ab2b80f9ae83875e6c39bbbb0c018ca784c01dbff6c6da048dcc7cd4bb82004c9131024638080b633444f75e8dd1995f2757a6188dd97f5031fd2d0b946, 0x254d87c9c0deea2ef9bbdbf2af647bbfc4f64fddbb92213baebd5c1c9c3e6a5814b60f947af010e45960d812f5a2d83fcffea7eb1406c85337e0090002b80f9ae8381f352e74fd1e029ed97bbbaf5707277add3b3ffa96c8, 0xb839380806329f8fc2600edb1b687cd4b002a3565fa558c0aed8599662ae91bfb28b506cdb8ac41f108b2aed08148cc4cada4a3503f8000c18fc3194fe97d17b4ef4ed9bdb57e62d1ba305595c07cd741c3af360eec00f6b, 0xdb4cc45b23701ee5c60a242ae2d80003e2b8eedae8386c24fdc932faf5707270f9a96052d8701f58a1673fa6f4e2d80074b1922ac5d95c07cd741c3af361cdddd8246e64a9b0f937b7e55ec8f7eea1834668d213bff75d7a, 0x1243975ed553f444c006d8db48dc07c5a72e304898001922ac0095c07cd77b58bb070ebcd8737776091b992a6c3e4dedf957b21834674b0fff4176e8d81bdd47bbfc4f64fddbb92213bff75d7ab839380806329e130076d8, 0x1ef7049fbb7db1b69c96ff01c04807b97f60f03d941b0c1bad1bf4bd1ba3206bfc4f6426bd010c7e1307cd4b662aeba98b6227e95632f5a7c3acdbced16c0036c6da01ee5d127b06e6f5f75e4e226306895e8271500ab6b4, 0xd189ed97d7a02018ca784cb822d965e581833f18d913622d334eb2bc80d5d51dff16c0036c6da01ee5f46e8c4f630775a37c9c89089957226000648012b80f9aef6b255dd4558bb070ebcd8737776091b9b61f26f6fcabd9, 0x7248dc07f9572ef67d80f7781eca0d8b62cabb7e82cb58c1fd98aba44844cdb8ac97c03c004ed9f63acc4d23226000008246e63245595c07cd741c3af042a976c6da360eedb093f725bfc0713c02403dcb860dd68dfc9e8d, 0x313e3c3f8000e7cd1c6b63724f5d047356f21701ebfde0a1e1e8012000004123731922acae03e6ba0e1d782154a18346e8c4f68aba59b0777bff75d7a021cdc3194fc7e130076d8db43e6a5dc16c3dd49e79327fdac093db, 0x2091b98ab75e08552a2a0218fc266ffdb1b68b22df0feb2c608b6699a75852d1539dbc3f800db1b6912512bd0678c4955b57cbaf51ad16c000080c909803855ed8db45701f35d0703e6a5824002cc55d7aa4483068919e, 0x836add8d87f16c44d65e9d182c2968a9cede892895e82abe2c07800e24a5d48913001b636d0c915613198a24020038ae03e6ba0e07cd4b048007d50c1a257a09c155a802d80015c07cd741c0f9a963243006329e03a74fd1, 0xf16b315c2d1538a4d3edec01e003a58c90c1a3346b2fdd60405595c07cd741c3af361cdddd86329e130076ffdb1b68123731f352ee08010428a93daa501e4abb593c0253489d1b42e85dfe2fd81f4f0decd9980a8dfe8ce9, 0x618e480a7a109800064eff15603b6c6da048dccae03e6ba0e07cd4be977040084c0c0ebf80745c7fa37461b00429ec07f68777cdc53909ed64f1b0cd26f23e8ba1772746d20ffddb32e40397d1836adc701133d0b57c669d, 0x6ba0e3ac6d8a97eef6d19041dc19d7860dfe6c31ff00777cdf817db043f6426316155f14bbbd9f7f015f180f61803c005c11f20f8ae35d071d63dd990e0cebea5ed8db5bff80021fb26c1ddd7a0c18ff8120e77ec089f80f, 0x3e821b08bfd8803005679cf491da9298240d4c60e4069f9ada066c69a44f6aa536622832fc9490229d089fc97e5180020840c27e40913000cab6132b685f4060800c9a9c45b000c9aab03f8002f1ed4260002b80fae08f9, 0x69ad235fad253b768ab8006c294da6331140c832fc9490243c53a113db2f62082704e003a581f410d845ff516a4d4da7ec8cd644d4c1206819b1a6ed54a6cc45065f92920453a113f72fca5800d15cbf1ff02d1a21197a1d, 0xd1a21197a1d410d846d81f17e2d83fe34c8052f2edfd2aed59abed6daacd96baa2cbd95f54b4d2cba975ff7269198b386afde9bdbb614b000b494edda2ca0032edfde968205b07fcd644c13ed6daab5d515de64997b2bea9, 0x6962524847f468732c61af000875043451cad0f5e0933f31fcd68002b8b9992dc8640be87710f31b2d0ce00041044f6635704e6680035622644c0063f1cdc31a1974000cafe834268dae4ab800e8ba2b1ff0228dd2fb4f2f, 0x7f8ee00f8bf6d6578a5b2a28dd2cabed3da85d14ead2d1221197a1d37e36c5b07fcbb7f4cd6283398d8d6b454a8ce8d78941cb2434147f420730f8dd5aaea20da0006e4e3f77723099ba5fc95c6bab2d2a7a5491d4d92dbb, 0xc5176cd6b45596ce8d7e6b663a09a8e883340034572fc7fc0b469ab01e1ccae35d134e35b938fdddc8c266e97f3b9b8df19e3bc7b8e721e41c883cdc57ed09e14230e69cd98b03a77b05792419720761ebb62410d847d3da, 0x71fbbb9184cdd2fe77371be33c778f71ce43c8391079b8afda13c28461cd39b316074ef60af24832e40ec3d76c4821b08fa7b4ff1dc01f17edacaf14b65451ba5957da7b50ba29d5a5a244232f43a6fc6d8b60ff7f4cd19c, 0x77af5d0436117edac7d3fc2bcf6a0af36e458ff97f02d1a8759788428dd2ca5b2a2afb4f6a19acac6b766113c50d2da51afd78d0ca3000696d2b5e9af000d3198e9d35a000da68ae5f8ff8168d35603c3995c6ba269c6b72, 0x5e589db938fdddc8c266e948021489c9425a7985ba659b30dc83106000d6009813000573451ab01e1cdb938fdddc8c266e97f226ae2bf6770d743c81f4610a213ee6e37c678ef1ee39c8790724832e40ec36262ce379a03a, 0x410d847d3da37efaddc36217edadfe15e1b64a9c201316dcd83f906c5052f35e5666a4a0d719c64176fa9924970be89adc8c41364b0ab837928e780a520c001a5b4a35faf1a194b00041b888843d644c830006ac27d03754, 0x2506ba5619a001a288332f661c4483000d146ac0787371e269c695c6badcb77723099ba5fcdc57ec8c39a03a82bb9b8df19e3bc7b8e721e41c8b69ed453b09e142d228dd51796ccc4fa258b01f452ef792419720761eb879, 0x3101e58b3bd410d8485427850b487d230e6dcd34507f296250da20613ed5a42e2a39c7e57331cc0d8bbd29b40001cc4d5c57ec3e9fe12a851a2a1387f2b8ee18b19ac54b9ae42fa3697a0ac5f6368002565381a86d00012a, 0x9b3428de18400052da4675370003448796d61cc4d5c57ec8c39a03ad15c47e81b4d738a33ae545969519d35667222924682370739a469b368001a034bcea738006b9f4a1e58b495c540ad735ef370000ae073135715fb3b8, 0x7ec8c39a03a82bb9b8df19e3bc7b8e721e41c8b69ed453b09e142d228dd51796ccc4fa25dc07903fc920cb903b0d898b3bd7ae821b08bf6d63e9fe15e7b46fc6db840262d83f9b4480c7aed9243718a9ab12835d2e09a984, 0xcbb9959ff50d2a7e80031d65b76cf400020c51baa2f2d99b5369e8a30877f3594bc519d72a333bfba6b2eb4e6819fcc2000d14d5b1468629795afeb36ccc77c00106d146ac0787371e269c695c6badcb77723099ba5fcdc5, 0xe39c8790724832e40ec36262ce379a03a77af5d0436117edac7d3fc2bc36f9141516c1ff69ed4d98b494e906309c08f41facd795b3a356bfacd5a1e28cb79934d33cea1a5483000d1452f14654ce4ccefeb43d347e8fd000, 0x1b5b6aad7544594da00053b89f44f545e5a285b073135715fb42884e1fd8eb1ee22259979b4daab5d51165308000a37545e4573451ab01e1cdb938fdddc8c266e97f226ae2bf6770d743c81f4610a213ee6e37c678ef1e, 0x8652103e9e10019343e87d0001543e87d001934f099c00189f44f545e45703989ab8afd9dc35d0f2dad8b38d461cd01d3bd410d847d3fc2bda29c7c1516dcda144270fedc96929dbb6670c26562978a0da20613ed5a43984, 0xd4e785109533d12103e8863f91e2438c235d1ac3e8003784e2331fc0004c0db1ed3391903e8868f07a00005510c218003613c23401319ca9d2ec829e100156a4202604c0002a82604c001b0ddb20ab9ae42fa1dd2ec6119c, 0xd14d58941ae9b328c680a59de7a00009f0de0d2fb1e10019342f05e0001542f05e000d845fb6b7f3a2a2e0a58643b8680863f8784430008d721cd71e100027c378340a3382c50b710c0002a86f0de001b08bf6d65785b3f9, 0x4a19acd964034192ddb3c2003aa2f26c22fdb5b8d6ba0e91095310c308b09e13f921c941ae9b3198771e8acc2180075448c2df13a5a5e57a3a6f679703b859dbd3d0001b08bf6d64a9fc8860bc784fe4873d02180012a, 0x63cc9192e693f800094335640c96edeb8a9c341620c2971458c91fc0001cc4d5c57ec3e9fe4281b62d91873684e1fc0f95c6966bf5e2c751d4cae99680697197305e2c376f2145d1a04a052c4f3d0001b09e190f5741a1e1, 0xb8afda14427e49065c81d87ae571dc31671ad7518734074ef5c201303ed883ca086c22fc6df3620c271aa202309b2b13e8982a8a47d3da37efadb5bfc2bc2d83f87d10c784de1383ac81b143443d07f03e8003f99af2131d, 0xc4e3b868538bd0678c4d8a4b491a879e1000571ae8796c2fe6ed0d010d90aa71291853666e9bc14b3c09c086000415734ddb923c84300028dd51791abd1403c39b7271fbbb9184cdd2fe77371be33c778f71ce43c839109a, 0xe33c778f71ce43c8392419720761eb906404d539b09c28d89f44f545e4ee03c81f6c4821b08bf6d63e9fe15e1b6e1009f2282a2d83f984d941f76b2d7544219109533c27a079129b939097307d0013665c1383d0003aa2f2, 0x7ae821b08bf82bcd9dc72244054cc21e81dc340f0ab85985a92da9b491d4ec39fc0002dc790d425390a4e2e6b920d1516d53080018b68a35603c4d38d2b8d7439b7271fbbb9184cdd2fe6e2bf6461cd01d3bd85109f7371b, 0x42ee12ed9055cd2eee40c25f47a08d0d493f4e0cf2240003b8685dbb90b990b800c4fa27aa2f20e607db938fdddc8c266e97f226ae2bf64610a213ee6e37c678ef1ee39c8790724832e40ec3622b8d743cb1671bcd01d3bd, 0x6c22fdb595e16cfe45b8f21a86104323c5456136a8872b13d0430000e6dc9c7eeee4613374bf9135715fb42884e1ff7371be33c778f71ce43c839138d2b8d75187340750545b724832e40ec3620f2c59debd7410d846de89, 0x85109f7371be33c778f71ce43c8392419720761b131671bcd01d3bd7ae821b08bf6d63e9fe15e7b436f9141516ce139b07f138d510107dd9a7f10ba24560218f44d92c66f09c1d6a593d12007d00189f44f545e4571ae879, 0x3096576b3563d00005b8d4253654c2000ea8bcb13bf93d12e0e99bb33c4e0c48e91523227b8e90019031a68ae1a85c82cde10c00083146c4fa27aa2f22b9a28d580f0e6dc9c7eeee4613374bf9135715fb3b86ba1e40fa30, 0x5e4573451ab01e1cdb938fdddc8c266e97f226ae2bf6770d743c81f4610a213ee6e37c678ef1ee39c8790724832e40ec36262ce379a03a77af5d0436117edac7d3fc2bc36c9572282a2d83f88635048e6f0a520a3a45b8d4, 0x3d054ded220e6c0c43ee4028d89f44f545e407db10bf6d65786d92a70804f9141516c1fc748b71e4350fe1055cd28ae497fc2027cac466026000fe6d6daa4a5515de3f80009409fbbd198ac1fc0001f72010628d89f44f54, 0xc69900f42202a604c770d024678786acc5cc5ab0525ba294d4098002b9a28d580f0e6dc9c7eeee4613374bf9135715fb3b86ba1e58b38d461cd01d3bd85109f7371be33c778f71ce43c8392419720761eba086c23e9fe106, 0xbfa22b2b31cc5ccf31ae3d65821a4c032026000a3627d146ac078736e4e3f77723099ba5fc89ab8afd8ae35d0f2c59c6a30e680e9dec2884fb9b8df19e3bc7b8e721e41c920cb903b0f5d043611f4ff1ed07f771a248307d, 0xdcdc6f8cf1de3dc7390f20e49c884d38d2b8d740fb16b8a1e5fb3b884e8c21407fe690641d39077b054ec0b67aed89043612543e85f8db7b4ff1b59bf2bc51baa0134c0ca185529e23f431a342d72d2d9f6b8536923a9dc0, 0x7b6218d80375b509e140566fe1d81d41577a769b0bbf1b036cafb8520c001ddbb870c369b093f3b8f5c430006e4060deb9d71a8a01d4120fa0000fbdb7fbf0117c1805df1db6031001a28d580f0e6dc9c7eeee4613374bf9, 0x18036beca2c5b4e2dd29dc2b6f59ebbbb7744e809800e69cd9ba85728c54c005e50e605e144270e5ebf9a7367de0c77db6c05c1f41d10677a8bced3bf28c001ac05506cde1c03e4451ca1b8eeeddbbb374f292e22e4deb6b, 0x17edaded9b01f718e02fd97867a0003b17b9ec87e3cb3d0002117d2b8309839efb71edb0f08006d81cc0ba4982e54c51230180fd1b22da17af64b8800d146ac0789a0e6571aeb8d71edcb77723099ba5fc8132a68c39fe04, 0x803f4bd85f53f80000f72a3f8000d5bce356001ac72b356003451ab01e1cc4d01f026db03aee9099c8f771718456e8f09e80e48c1ba2da48204c003d6844570393c484c0f87c8245b6765aeb5f07035ea5b66746e197b1e8, 0x689869238005b5f4912617622d5d6ce2547a00322fd2d15b3dcf75bda4699aa2d33c7c07272da4bcd331ce176898a1122370014ddab22400108b7dc265b5f48ae03e0e62686b3b9482070f47c37ae85c004228467f37dc26, 0xe6e0dae8380039396d14f0c7d5005a5edfb38f7463334cef51ba47d3a9d3449adea6c970ba24c50d130d7a5592d2f0e65657ac7b2df11654890002dafa5982cb2cf3434d13a00034cd5169e8a3c7c07e964e61c8f714346, 0xc2ea85abad935b7b94fa24000b696c3564d168923800fb278dcf701c9cd130d63968cd2f4ed96d87a24d6a80cc6c9766b526a3bcf2b2370002f0953ee7462fc5e000c8bf49d0e8ad9ee7baded26a991d699e3e02571c338f, 0x26800a04622a872c9e94f2baaa023700002502204000e7b453a1e025710bb5d71e1cc1c3664623e5b2001845bee137d2c9cb68a7863ea99152f6cf7227a1ba1e3eb7b4969b54c8e8918b0fba622f3ece334c48df14247, 0xca9919a2283000a0f6b6d5d6ad2b2a5fdd36cff646c769aa0c00333506a0c0065bf41951a727ed90a0c0034a35ed2f5e33b4fc001407533dd4f53d800134007892973fb4fd3a800134004fbfa551a91d3a0004f2baa9f247, 0x657a299062cd9f91d8f283c50a475aebdd78d0d4ce6b5477f5927a0d489f941800d36a7da069ccffd4381665546003a8b526a6cef6429f000cd74de566a0d0364299000d29a2656c8cc8d48800c8ea0f35e566ad7f591eb5, 0x449549489710020f87c824320d7579f6a070890000732e2e3cb8800ddc9ec399716e4a440067601e9ec0001329e18faa64501697b4572db746acfe21771e1cc0080f449858f4a374f2ba93a2754f7a7541b5544800322e9d, 0x36664c5b8d41ffe5e960ff001b636d3f9ea96b0d98a654b5a9079ca19561552800fa0ceb6c6da7f2a64e61f1b0b340e50eaad6a940036cdb1b694cb8d7f2573ebaf35460000f7be5320000994f0c602d2f68a2b9ba426723]
private def c_0_4 : List Nat := [0xdb1b69fca99b056b15f248153904dc8b29aab100019e312b79528000e7b636d3f96d9d50ae659fa09519d7a5cbe923a9aa51be21c7f8af38d520cf5279562c857800db1b69fca993262dfcb8afa0c2bc00659db1b69fca99, 0x36c2a669aee000923a9dad5be0036c6da7f3d50969c654ab128a18f5b3d4fb3adef119052d24ca0cb100036cecc38cb7ade001d5152d22c45419262d9001b636d3f938c4b5b6754e76b78b3f662600096224cc83cf162000, 0x6aacada3647c51952feb33d37b5b6aa675ebd435235169bd473df0239d9ad8f64a61909dec2ab5c1814b6800c9ab817000008810220b0c001a85a6ec86a59ff8131dccabd4006d8db4a65b624c36e9505620fd4cb7d6f5ad, 0x2da918db20fe9bd9eb5d6a3e25b4006d8db56c4db8ac41e83c000134bc02ca7863ea8893452a34f61cc57aeadb1b69202c47f23117701f532db32295cb59d4fb37671c6c82d89bc4a75b8989cc9ea7295c16d2226019d69d, 0xf1093320ad900160ad89cc3795b97a800db1b69fcf54d4c59d6cf535bcb6400754db1b6b8925b5bece9fca996d839d6f002b5a718db0a9ad734cf8a670008936c6da7f204ca786318897805e8a5469ec398af5d490162754, 0x6c76b3b3504a0663d6c800db1b69231b641f7a3b3d06ad44c5b1800db1b692d1b941fd37b3dacad66d9a78002cec312d0b2a0c678c4ca6a062a5860001ce59f532df5bd48ad6d0615262652b0c001b636d3f9ea8b556caf5, 0x7727718613f7aed3c001dc7ae638e193a758c300001ef7adf39a05b850b69c430cf64169ff1bd078f59df9dc0b40000f7340b70a16d388f7adf1de3cbf60772034097ac8b0deb76618001626d8db4fe7aa2d9188bb98634f, 0x6eb6a13c280acdfc1d41577a769b08d81b6e15b115a3b0e1392836000f5c9f3bb774568bbbc06e6000ae35d71ad3c3981fe69cff0222c6d256dddbba70d665d7f432ee419b18000e607cae7af0f3c145103d46016c2d3bf, 0xe86ee322e9d13ad5595e4720a15941b464a9e96d905600191ca7863db1b69202ea2b8db1ae876532e341d3fb77a07dfca5ed9ec4529d84b72759660d40a4d5e43c9c3aa8089b646da45fc5ad189426782b0000aa0d8431b0, 0xc8db4aed17f3685628e086001a2809a5e01653c31a245469ec39ed8db49017515c6d8d754cb8d69efe77371be33c778f71ce43c8391363075cfca98767f6359d7fd285109ddef24832e400db736c2f5cdffc16b8e103f81f, 0x3f4754000551042080069bea8cc422028ccb5693b29da7bb376192d6a31def517f3aa00113a25dac5fc001d54044da9c6d4d98560b28d800053c31f546621fc5b03a7f6ef76789d6aacaf23dafbfa22a424983aa8089b222, 0x6c1fc0ff4382a2db9b754c8bb3c2b248663d4ec09ca570320430d83aad536a1652485ffa0d84c45d342b0003b4d54b2ed42ca001aa355da67680025ed13604a7863ea8cc722ecfc8ec7992e563ab23e4208513820b6a6cc, 0x52b758e88cd9882180068a0269780594f0c689151a7b0e7b636d2405d4571b635d532e35a7bf9dcdc6f8cf1de3dc7390f20e44d8c1d73f2a61d9fd8d675ff4a1442777bc920cb90036dcdb0bd737eee0bb3fc2bdf05ae384, 0x13e0cf6a8d8001a283f8b653a6d16914bb918a03609f40cd5889c87080105011fa0820002a86c0d80036c6da7f2a65aa6d4d84a756912410c759660d4bad364a8136a6a21800354da8b494eeccdb1b694cbf9036f5c6c165, 0x16dcdb22ecfd1221b23ae663cc972b69b083b4b66ec3138808903406a26bf140d82a48824c08ab5eacacf74c394322668860003609c1d63da594132b1cca360005c82a14e0b280003c540a80002d65b8b66d02a000243d5d, 0x4bc02d122a34f61cf6c6da490fe42b0c438c9017515c6d8d754cee6e37c678ef1ee39c87907226c61d80fb8d07505514bbd7f7cffe942884fc920cb90036f5cdfbeb69e54c6b3af6e6d85dc1767f857be0b5c7080d83ff43, 0x7505514bbd7f7cffe942884fc920cb90036f5cdfbeb2a6d3c6b3af6e6ee0bb3fc2bdf05c207fe862db9b754c8bb3d7331eb9195a4795008210369665405d401346f260098003464a9e96d90d800004ca7863ea9d4d98e8a, 0x490cc7a988613ad5595e47b5e416fe88a9308886c62c63c09a479d45a4ac43e484da5994ce0b487e09800013c8e8936c6da7f253c319c6d1497805aa34f61cd2015c6d8d754cee6e37c678ef1ee39c87907226c61d80fb8d, 0x2b8b98b0c9e0820002b68a0269780594f0c689151a7b0e7b636d2405d4571b635d532e35a7bf9dcdc6f8cf1de3dc7390f20e44d8c1d73f2a61d9fd8d675ff4a1442777bc920cb90036dcdb0bd737ff05ae01fe87d5322ecf, 0xc8bb3c2b1c618809b4e89d6aacaf238d820aa0d88a53b72d5c5049c44483cb38e708221ae42f7f35a4c130004bc53c31f54016bb3c8f9260b1362b467d9eac4435bc10c003679d45a4b0e43ed22707585a51697630843000, 0x29e18d122a34f61cf6c6da480ba8ae36c6baa65fcee6e37c678ef1ee39c87907226c61d80fb8d07505514bbd7f7cffe942884fc920cb90036f5cdfbeb69e54c6b3af6e6d87e0b5c7081ffa18b6ea8bb3c8f9260b1362b467, 0xdb1b69fca99ea8158c04d325a718e578a0ac0036c6da7f22b0655b1b046f0e356e0ac00133f54db1b6b8925b5bece9fca996d8918db0a9005d9ed89b715934c01000e24008e356bad47c401000f35a4c20800d1404d2f00b, 0x5469ecae35d7f3b9b8df19e3bc7b8e721e41c89b187671a0e9fdf3ffa509f92428832e4039f545d9e47c930589b15a33aea48009b8933a4b6b7c20a670056b7b37671c6158e69313e26dec14af9ea7186211139533413000, 0xe04cb4a95fdd28d159e62ad44d433eb4df3e3600065dcaccfca900064ac7b2ee56169b234e33f687af46c0000e607d2fb4020daf6e2b007ecf685a000db1b68db0a9ad7330f8886000891b66d8db4a67450134bc02ca7863, 0x4b96bade2f7c3aac961dc5b46419361060018a34834ed3c59412c4288622c458000aa22c45800a7f2f94316500002fd294f0c7d5198e2c4bcbb3c8f9260b1362b467d9fd43cd79bf3a36323b546abb53616cc687adb5ee57, 0xe33c778f71ce43c839138d69e0986c0d41e4af8595225d9e47c930589b15a33ecf6ad8a083343b79af35a70267877f4f16b04a9f221443e7e2379b1060014fea02942d6002fedad0e607f5b6bd66ccf32be5bd3da8b8134d, 0x6ac41996b30d0d9999b08b00004ca7863ea8891b600b4bda2951a7b15eba839ed8db49016216dd4cfe4620e710d6b4dcd6b261e25771673953d4e64cf2185bd98e45f4b8b192e476aad5366267d85b52fe95c6baa677371b, 0x6bbb636d2997f29780594f0c6a8d3dee6e37c678ef1ee39c879072271ad3c578262da1cd752404cfa9baa2c418839c435ad3735ac987895dc59ce54f539933c8616f1b1e9598e2c1657f592e476a8d576a6c2d9822da2e2a, 0x65ad0da8356d6daf73aea06785973f90669ba0c1300004a516213b508e4180000bf4bb3c830b463d91daa355da8cb4dc0b40019972ef02169b233fb521680019832bcba2d3646c32a5af75e34320c00345013c8a5711236c, 0xe62bd756d8db4900b6a671ce59fd2ea6ea8b11fc8c45dcb641315c6d8d754cb8d69fb9b8df19e3bc7b8e721e41c8b22ecff1221ad69b9ad64c0e54f539933c8616f6638b06c08b16995b4931e66191f153546abb53616cc, 0x7f2a8d3d87315eba9202c404cb54c1086117a993356b36c72ac0813000bd4dbd6aadc7b445800db1b69fca996d8573a9f665bcbd52a0ac3002180022402653c31f540165b4137535bc098000134bc02ca7863449a2951a7b, 0x5a6699aa51e20c001852d16ab83883000744e8f62627d8a25c8e63fdd620de345372db88d018686c360007b74bdb05798b40000e571382eb022c0015c2f1ba5b635d6f60e02cf1304c003450134bc02ca7863ea88936c6da, 0x6ca4a8b7000b8220d28986fa292d8de5422ed2f5e6bd330248709170005b345e50ace6cabea4c49f69e8a74d9dd8156616d001a2f286a62ce62eb39b29da93127da72d80028be072ce5ac0051ec1cbe8b28005b66c0830e2, 0x5e78ff75bc61062d274e502fce8956e8b4a26188bfd14966d18de54370001641a0368000d834a33345cd00002b8004122f3dd78fc5a2d11c4b0a7483e6ba0e1ad8bf763a2f280f9428962e3117047bfe3616e09e66000364, 0x86c8020005f45701f35d070d6c120f9b82005d6eff76828cb707209ef7236023b8ca265d8d11e001002000c9a28c518002b80f9ae8381f3c4cebf0a1ae0073b5c15c4091c32829a9ba0d835b5b6e0ddeb167b62fdd88d8, 0x45675db4c392e6ef4830002b80f9ae8381f3c4cebf0a1aea0a6a6e870c0073b024b82b885a1b06b6b6dc1bbd62cf6c5fbb11b0bcf1fe8bdd7940bf2ad9d2b94833c6462e44e13a22cab44e9ac21c45acb616d5f4660dc57d, 0xdd44ea065c875a088b657f49f6355f048c1516a8a192a305b40064d4145b00064d04408800055044088003a3462419d40bf386e2db0fb845a41800231554b6dd193aedcff522fd945bcfdcdb8af6e709aeb8675ad87e7059, 0x9905f8d0694ca86618db19d5bf42927a5c0e6800010d330660001ef111104cc000f64aa968d42685af7453a27a7371572dbca0e8dd915c002c2b19b5d70cb8b9f8380b28a295a9c6d2d99b29b02fc2fc7d8a1c3eec778ae5, 0xd14ab74595c70cb6dd19ea78c20e641a058c32f5e848196001631ccd7b109640cbd29a40cc0cb000004d06bd67475546fa5d3b44140753575738d000003c754ea800c4fd51a133a51abed6369d5deae9405ce3aa000419ea, 0x2e6e8b2800168e45dda0727b9eca067b078a7aa880cbac7af3d52cb20c002a168a7470d0832db764571ae8385558cf9fd2b6cc3ef78bfc17eec76e8a16cad782cb69744f4e6e16d5cb8671feeb19632c003a27a7372a1650, 0xfa4301688ab20c003e92da7fbf679fbdb2b80041f0f904986455c0d3aed771feebf728b5adbafa17c28710a1746e19c19c220c5ceff0ab0000fb1feeb78d70441e769d2090ae35d070e1a6a6e8360d6d6dbbd62cf6c5fbb1, 0x1f2d741c70a1aeb88123a37b68c5c89c26c22fdd88d89d2e0d16aaadd0e19de973bfd940bf40d00986775e3f78ce884180155ba2c830ab370c29a129c769dbc3966d7b8c6fd940cf60f14f54c819758f2a6bc3682ac002da, 0x1da3b4001552e151876800d15941d915c70ce8f9f9492ced75711c10e60041c4d45b6da4d817e6d6d6f870bfdd4ec789aad1b0af8c78cbd8259876a79568baafd0cb00064961518196003e92da7fbf679f8261800f8ae1d7, 0x2e7034bf0bf76236274ae51565ad5f2c6398b08658ed1c4990832fa3173beaf9b200800345e50c155ff531b2abe4180068bc5470812001ca05718529cc15dbe8a74dd4d46306d5f26a758d90eda8d5fd1324fa243b40001e, 0x18ff6308311e23c0015cfa4b69fb3fdfb3cfc13715b523001f0f96ba0e0458240020105a004000b6b282adfa5a2cae3db7fbf679f8261800f87c824c3275daee3fdd60e3850d7746e19c8a315c4e0d55004384ef774361, 0x2d92e5497a45ca596e428a19600345e505f4c2a8f348da8992779b21465b2ee4b95142b40001f0e6160390ab8382ac000580e50880fbf87a3ed0bbb5b6d63ec5f3a1746354558001cc2488a80b0023a047c0315a3876708f, 0x1963871b165680b9744e3eeda2b4005421cc7e345eb800e02c1f0016918deca34067687d325dcda808bb6b49f56e7c70ea11d07be698e1001934800e8001b51aab18d55aa59c65d65d96336b311c200000bfdd17940d90a3, 0xe2b6a445824746f6d18b91384d845fbb11b001005ad1d12b9745eb8a8439b283869a9ba0bf40d55b8df6a340676b4c65acde2582c708005b5a7763b22d32b3cd0d1a196000ae0247624e9d6d421cc7e345eb8016ff5ed8ad, 0x2e77f9d165055b8dab3b40c6e3b769ad3201a77643226a5a648b80077ab9400e8b59bc494bb53d6f647c2dc74dac6cdce3faac41c800001cdd6da1d421da003e92da7ecff7ecf3f04c3001f1d71f2571ae838e1435dc1bbd, 0x746f6d18b91384d845fbb11b002d68e895ca74f2856722e6c88b800fa4b69fb3fdfb3cfc130c007c75c7c95c6ba0e3850d7706ef78ada9116091d1bdb462e44e136117eec46c004016b4744ae53a7a2f5c54245b35374386, 0x22ebe57d46c04628c67100d3bb2191352d3208c00539430a1ebedd957f01067000ca06c851d3950f764e8c0497433851800d160135c5421c2d23e92da7ecff7ecf3f04c3001f1d71f2571ae838e1435dc1bbde2b6a445824, 0x6ba0e1ed8243ae3e7850d7462e44e13612dc01073542124e89d1915d17ae005f15b5222c5fbb11b0e0d16cd4dd0e19de973bfd940bf40d002ab7d96dd8182afd83c52747e1d68ad3a6b4744ae51c23b5a46d3c6cb4c27b40, 0xd4ecc9a0eb2c7cc8813000696d2b87823001940ae7d25b4fd9edbfdfb3cfc130c007c3e4121d76ba0e3850d7744e8dc3391463350e16e86c30345fbb100950847eff76808c393dc008003e92da7ecff7ecf3f04c300ae03e, 0xcdd0eb37d240ce00345eb8a8401c058e6ca18ffb2af204d9532de64696d2833b3dd6b8d9a4345c6f90f54b3b6659f341b4e04c0000380bc7ebcb28765d17ae2a10e664208f2666acf6cef1bb4369190b1b356669b576b746, 0xcdfa258526065623f163114a6d32e263e6ae281a033b91d1ec518ab3f675b21d49bc4a5851800416833288ab001941a40a3c6da3593317c9e28c00329691afc51800d17ae2a1511c6cd01a0e3e11e00375e8bd7001fe834b, 0xc87aa59d8add40cd8880e144e9fe725df15042d5c59b1fc00345e50bc47586a54f9cb30c670fe2650c070800c9a50467000576a06ef8ad00019d24b8f05c571ae83a82a1f775a7aa843994768bd7002805b720f2c5a1d31b, 0x21778acda272000007354258fa2f5c15c492d743cb61232e3c17072e680ea0a87d51c01db96fbdcdc6f8cf1de3dc7390f20e49065d112a1b607c5fb8437ae439b650101bad5aa7a1479b9a5b4ae1f9bf2db3dc6cd21a2e37, 0x6878dda033bf09e1b50636c86b1db091951c36c39736ca1cd0406fb56a9e870900643aa5aab541c4384006b2d54ce5aa6a9200001b092ad179419b1102009fef10e13ac3523dd4f0a49be75e55694384000bfbbf3895c0a6, 0xf07e11a1e37680cef1b786d403848b941d63a7d9ce9e3fe2623a8e10004a99090f31b951a5b45fa0ca36a1a82472cca080001402e1d11022e00346e8f650c6f44910001a2f5c5421cc02c0380a1e3defbe2e7effe0174f83, 0x163c47315c008ee0a32496ba1e43981f85109c3931605dcd01d3bd6e2dc8deefb71fb9b8df19e3bc7b8e721e41c920cb90036d89eba086c22fdb5ba21f4ff0af3da37f940f213b7090543ef361003fbbdf7c5cfdffc02e9, 0x7d61901354258ed8b45eb80f2821b091951c01c0500b1e22ff281e4df7b9b8df19e3bc7b8e721e41c920cb90e6c2008bab54f428ee5f7b1bfdf173f7ff00ba7c18906871e8f31f697c28c000551202400068bd715080380a, 0xf50b5c28e232098708641463f811e6eef7df173f7ff00ba7c18906871e89a9f68da508b0d3912000345e50ca996d9e88c8ea6e4f9c8c1562925c8fe0003998b01f4921cb9a07d71e0b8ae35d07505514bbd6e46f5eb9bf, 0x66828c0000428cc583981f4930a213872e681f5c782e2b8d741d415452ef5b8b7237bbef7371be33c778f71ce43c839241972006debba20f2821b08fa7b46fdf5bb86c42fdb5bfc2bd940f23842b5cd84068b1cc3c40580a, 0xec29dfaff601fc003138e1eb5d6470800ea9d57ab8e100194190eeb56a9e851b18d5c2b451800dd69e95a86329fd148ce50643a2c11f69cd539b7a10bed9bdb57e621478dda0636cbace4806b115a28c00343691dcb216a7, 0xca0c847f063dd653d5aa7a9b89dd910add643f800650ea808f3aaa856a9ea6e5cb644ba965e581fc00051e271fc28c00650643a2faa023cd43f9a1b48d9f90979356595d19912cb1fc00070f54ca0bc71baf2e92ced65194, 0x6940a9994e6cd5ad05410b4a6d5c5059b8f6758b3000ca0c8745e2701897b1de77200d4da96a3662c8b5a644684594006c4f0ed371e10000194190e8b0c80a4238a31fd89c0625ec779dda9b52d46cc591644c64d087f000, 0x5e4b29912cbcb0a6d75240e2496eda992001a2d78e476905b4006506438acb2966ea808f3aaa85e53713bb22597acb5a3322cc00315965ca0c85b092a1b607c5f872e6dcd04068b0c7baca7ab54f53713bb22597a5b59118, 0x744d849531603e8a5f58fe2cc5b48ce5064236c5ff36101a2cd06eb56a9e8d96bc6940ab354e615042cdc6426aed5ba31a0001a2da4347c6fa69a008d8ea6e4e8d9a370001a12cbd12c88d9000ca1d50c9023c9868000754, 0x2cc0018b01f4921cb9a07d71e0b8ae35d07505514beb6e5bef7371be33c778f71ce43c83924197441e5b092ad163f8b31a0d8b8eda00fe00057124b5d0f2dc8397340fa0b81d38f82bbef7371be33c778f71ce43c8392419, 0x2ccb1d470a3146000b696636594190e8bd78d2b351a0c6cd21a3e43d546e129b5714123a3d8a42710f4e09660004c4dbc65382000d92cad689dd991b800059b28321d16d019fe37d90d21a6642e8cd58d0000d17b171db40, 0xe49065d1079410d84951e46c50543eb842b4e439b08003fa2c7f0a3c571cc989b78d25e4d7e75a0e5995427a1504635ee553646d7626c5c76a60904bf2ca7c851800ceb41e548a82cc001b092a03e2fc39736ca1cd040119, 0x37e821b092a17e4ef9b68bca11c8989b73991a6451792842907f232cab970fc9f405e5988902f0012ea1f02f05e0022fcf20803f800650642c592482e2b8d7439734074ef5b91bd7ae6ff7db8fdcdc6f8cf1de3dc7390f20, 0x5a413a3d142000daf45e509151c9191313983f8b2188b0524020112000c875e70f58ea3806318e97ab95aa7a15a2b40068bc55941909e4e6dcd04002f22425049ebd05e00315e506439d7352a86aed5b6af462006c889000, 0x72006debb62410d847d3da7f82409d8a305fa2f156506428a4dfbeb17edacf273610195456fa54a84484a66a6aed599a6d5dad958802d7252620851b2d9f91ca132cd98c419762495b7a05680063f9439a736c9e200ec1d4, 0x669b576b100364bb367af1550d0fa5e92f23e6bc946760b15a26965000820499f98e44480015c00851924b5d0f2ee213b710e607db94280e4c5817734074ef77db8fdcdc6f8cf1de3dc7390f20e49065d138482a1f4ad1bd, 0x85109c39b72df6571aeb7171fb9b8df19e3bc7b8e721e41c920cba20f2c5817072e680e9de9bd72006deba086c23e9fe3da3c8ee09db6282a1f5c215ae6c2000fe8b1478a8178ad2259a9abb562cbd1817800d178a9abb56, 0x2000021d650642ce7346b2636cdb259a0001a2f1543aca0c876aed6e8da1c8033036595954336cce4000065064390c56a77d6392d98966001d1775f68ed2ca77a772ed998b7b6af15a003aa66114600328321120010a3249, 0xb887582947b0a40019b351cba77c00659cd1985989d500194190c3acb99574590067f8ed651b26379b4e0800ca0c861d0a3cb995745a77d62cc4802ca67f8ecda800d178ab2832187597080350c766832b330cdba3cd92a8, 0x6bb0a213872e680e9deb716e46f77db8fdcdc6f8cf1de3dc7390f20e49065c801b7aee883ca086c23e9ed1bf3c9cd84068be8bda3b4ef4ed9bdb57e622cc6d456f72c6e508e0b114a675598b30637acb249df61498195d8a, 0x383e4bcd3058cf1362b1c1000d0d94e6c38200328319c4ec9990e5ccaacff1b3472ccd2744eab6446d400166cdb8b18d96600189faa34c6639674eb1b6518cbc7648690598006506420be1d0a3120010a33164921cc1715c, 0x699ac7592ecd9ebc723aea481a755da81f225094eb10f2574182f661c6b822696f8ad6c6339b7f35581a185200194190890d160be1d0a30a589cdae2a20075598b4c660c6f58eb2c7c704ef82f00190c56e275e4bb367f91, 0xd46a6d766cf5e391fc8b2ef24c1626c568cfe69a1f9bc57e759979fd099f5a81b5000ce5912cac898b323b2e69395851800c4fd50393622b8d743cb1605dcd01d3bd6e46f5eba086c23edc7c150fbbef45b114a6cc579659, 0x720c5817072e680e9de81bca0f5cf201f0fb05514ba20f2821b08fa7b46fdf589064214b13f54e6c20345eb2982aecdaf124b6ceb1631bb6ad4c4cc753a27c4fd9ff4cd878e3766ece38eb716f3820035963fc4fd5345e9d, 0xe49065c831605c1cb9a03a77a06f283d73c807c3ec15452e883ca086c23e9ed1bf7d62419082fc7e14b13e8b147ac4e09c10001cc17e3f00851924b72480baa144272b8d75b89bddf6e3f7371be33c778f71ce43c8392419, 0x6e46f77dee6e37c678ef1ee39c8790724832e400dbd77441e5043611f4f68dfbebca07919082fc7f89c291c1cdba159d65fcfcc8b25e3e69a0bc0000428c92439c2884e571aeb716e46f77db8fdcdc6f8cf1de3dc7390f20, 0x3e4001041ff130d4a3a9df0019b745e99cb70eb47687d1eaa1a10e24a0d53211c100082345b3ac4e97b1de3fdd6d09a98e2d32d504e2028f2148000900085198b07303e926144270e5cd03eb8f05c571ae83a82a8a5deb71, 0x951a5c8a3f40000fa086c22ff45e50240cf7151126a38ad9debc4a82523948a3e62ac524ba3e60034ce5b656c6f221f400007d0436117fa2f2866d4a8148e09dfd91b1f40a98875951a58948e5228f98ab1495265d120, 0x1940401e43e5a2cefec8d8ea60f9e54874cc18de5cc979131634d685b5723b49c559599a9fa00007d0436117fa2cf9e3b3f47c53f1128e42535eebc6767cc0068ba931d45588c3f47fda51afd78cecfd0008e5228db9ff, 0xc54d5cf9800c4f9e0f9000d179532d9df157b2363a983e64480034c6a78ec5580003e821b08bfca07904068b3e47d0fd0526a62671663b8eac6d2d9f1ca9230558a4224d28d7ebc232a3a5c8a400082089472a8faf014912, 0xe5cd01d4150fa6f77db16d179432e681d91b1d9831b59ca631c32b3e47cfaa2ea480bc998ecf5e391ca129d6217468a6a61d56c4dba54159318b3102cad2c8c690200094d88e8b0c78ff7594f56a9ea6e30a4c179da05c4, 0xe41c920cb90745cd84068b20477f4c9f20c78ff7594f3e67572fb31631ab55d9fa1c4275aaa608f390a469d366e8d6cf102000821aa09c4051e4fd000636caf1c1f3001d532cb31657a74f9000874dc929b1171e0b8ae35d, 0xe41c920cba272006debb62410791b08bf1f436db5bda7f85784802f1484488134c0a42af1380cd338ff75fd03f4cac7102f0010e98b24905c571ae872e680e9de9bf0f2daf281e4410dc8deefb71fb9b8df19e3bc7b8e721, 0xed6ef4ebfd932187c48652572ff0290001204a8d8361777e4c480006beda45d890000079e4052000010a315c492d743cb16d1794039c2877109db881f71edc817072df7b98def34e6dc6c4007d075c660abbde3bc7b8e721, 0x29e20eccc1f0427b039272f7ef8c071a734a04274fd155cc6c15407ca80a8002dbd1760c150906946bf5e255125ce815000411a2c97dd539824000214055ce8150000520ab5e02a000b6c7cdc1002518ae2496ba1e58b052, 0x9d3f4557407637952c18a412085147f3ad780a4020006946bf5e255125ce85200005eb6c7cdc1002010a315c492d743cb16ca076d047ce6c3c56d488b3206ff7413b55e181ddbbaeb03e9d78be0c78ff7597730dc03ec066, 0x156b354d2cab8eb9415000d17940ae00428cc5924b5d0f20bc00dc11f2b6c291db321da9071bf054823747ce6c24ed578601f42f8b73bb774ebc31e3fdd6ff05517730c198a78830427b13959983fefc393e301c69cd2810, 0x1f25701f35d071d601502f53c14be8fd0488b2d9882a0017054f7d059614829000f4a00593ac62d2a37d48520000f8ae689594b45a12d6622c2b0696293c39c560cab114593282f001704d392aca09c952001d1736d30b07, 0x75e6c1dd060c7eeecc30f572fec1e001410745035c608e8148005c1106618d392a62d941392a4003a2d7282f9b698583a9a6a77cc1780030d70441a9e0a5f47e8244596cc417800b8218375e3f30c20cd29a7ca04103194f, 0x5acc45a67d04c38fa6d8520d66789a21c9e8b752d010000004ae03e6ba3e78303875e6c18b4d2279dac7bdc17764fc952a40c03d5cbfb0781eca0d814e59d600800eed5414d1aedb081ac005c1254a907cf062b80f9ae838, 0x132815c0020fae08f9320d77830380c1d63b520e75e18f1feeb36053c41bbb775cdf961860cdc03ed821549f758b3029a4f6c070102784ffef76b7243dc950f5028e41cb9a734bec1e07b28360a92c8eb05fa2565342, 0x201cc0bb7103f715baa301800846d35b14416c2d3b9618effecc837f604000073b8a05db895c460300108da77216f8fb617ae774108004601cc0f8176e230010fde7ae4fddffd9906fec10800fbdf08ee05b77f01bec821, 0x2ecc5a547ba193c11debe3dceff1410720540a8003d983c6ffd93ca0540009f1c26d604000004aa4010000042b80420b03eb82090c835d746e19c8838df29ae6a22a6d631fecefe27dbf5e1b612edec07dc100080000215c, 0xdf0f885fee8c66ec6c7fd36dd5eaff6e701c2d30c82fc7fc0bd0a51fa203800619c7f7078172faf4c6fd0ce905e000ae36c6ba1cc1c215db1b694c990026fe40200f70ce44083617449edcb6e2dc7b95d1dc171adaf7e9b0, 0x35b8ff97a48ea6c9f811eb65e212dde82d10d2c4a0e5cd71fe483513987c5085d5aaea2007800ea80331ff4be0403000215027b636d3f9008db14cb8d2b8d7439dc11f203d3d838320e8dc3391744e5b716e3dca041b082a, 0xfa0d0bd2a15db1b6807254026fe4027112b8db1aea9971e0937371be33c778f71ce43c83913630ece341d3bde7e54dfdbf685109f9241972006deb9bf69e359d7b737705d9fe15e0fe0d80ff4382a2db9b0af364ce965e89, 0x7ed0a213bbde49065c801b6e6d848fb52fa004c027117ae6fddc1767f829d0807197e6e82965f612d06df656bfa16800331c89a2193b226a390b15699b76d1429000fa092054b20cbe84da0ceacad7f41780063f8e815000, 0x77bc920cb90036dcdb092a6a447c17f0203f05514bd737efac3f8b60b41481780042a04c295accbeb7184dc70a4000ae36c6ba8576c6da532e340702469efe5c7ee6e37c678ef1ee39c87907226c60eb9f9530ecfec6b3af, 0xd898ff97f026327ad97e7a0559e5672986a46888f82fea7d9871e5f962d06fee5601e0010aed8db404dfc80401cdb14cb8d2b8d75c7824dcdc6f8cf1de3dc7390f20e44d8c1d73f2a61d9fdbf6770d3c6b3af2ecff214427, 0x1c0910a80f4bc53c5786301e003e87a542bb636d00e4a804dfc804e22090ae36c6baa65c7ee6e37c678ef1ee39c87907226c61d9c683a7f6359a7f3f2a6ebdfb42884eef79241972006db9b61254f5ddc1b082ad0807e27, 0xe33c778f71ce43c83913630ece341d3bde7e54dfdbf685109f9241972006deb9bf69e359d7b737705d9fe01fe87cd809804e8b8ff97f68e04cc042b1bd1bb190ee8959498185342656c4529b4cc637131e9526ae09c13800, 0xe87cd809804324c8afeb205362252d8026a62664b852000854072c4db1b69fca996d85738933a4b699c015ad5bfd9bb38e3300158430ac194444989f11893d6669ca05e0000795c6d8d750aed8db4a640738f048fe77371b, 0x72006db9b61f82d738925b004d4d6fdadc6dab3b30e32492d001000ebd9902d0002b8db1aea15db1b694c80e71e091fcee6e37c678ef1ee39c87907226c61d9c683a77bcfca9bfb7ed0a213f24832e400dbd737ed3c0f8d6, 0xa40094da48ea76bc0100042a04f6c6da7f2010138e1e9265007b28d12c6d7500e4801482d7505e47d193ad92c6571b635d532e341234f71fb9b8df19e3bc7b8e721e41c89b183ae7e54c3b3fb1acebdfb42884eef792419, 0x4a5167acceb787295c0a59ab10702dd3222174b08298600080000e01e8576c6da04e9017515c6d8d754cb8f048fe77371be33c778f71ce43c83913630ece341d3bde7e54dfdbf685109f9241972006deb9bf026ca344b1b, 0x532e3c123f9dcdc6f8cf1de3dc7390f20e44d8c3b01f71a0ea0aa2977bcfca9bfb7ed0a213f24832e400dbd737efada78d675ff05ae3847705d9fe0130081fc5b766ece38d6f086188bb9079bc16e94cbfd6e9804c4e61f1, 0x9ea0080002f42a039626d8db4a65b6029260148756a69ab5a8f88290016b6b59b90a400007215db1b69b615c2df6b1261b74a96b42b74d0520001380f5d40390aed8db4900178025d9e47c930589b15a33ac45b2571b635d, 0xdb4901623f9004918db0a9053d9d6f08641e3100100042bb636d2996d80a7537a51cf5ae699f1052002b51f136f5aed8f4d0520010a82701c03d756d8db4901623f90040a46410c304311775acd4c59c73f890a533c981cc, 0xb59e971631b05e0080015c6d8d750aed8db4a640738f048fe77371be33c778f71ce43c83913630ece341d3bde7e54dfdbf685109f9241972006deb9bf026923a9b22b5e0bc00052d4d6b2b51b70520010a82701c03d756d8, 0xc7fcbf8133010ac6f6321dcf59e4151a2240d4813b114a6cc590029cac5493f629c6244d2a7a5b840080012a3617f48798d9620a400644c58d081380001e0390aed8db4fe4098275d490162002490cc7a9829395604622ee, 0xd019fec8698d07e862c63603c0015c6d8d750aed8db4a65c680e048d3dfcb8fdcdc6f8cf1de3dc7390f20e44d8c1d73f2a61d9fd8d675efda1442777bc920cb90036dcdb0bd737ff05ae3b8e6c04c0200f00589f6225e]
private def c_0_5 : List Nat := [0xe39c87907226c61d9c683a7f6359a7bafe7e54dfb3b885109ddef24832e400db736c200b1ff02d8d8bb97e8d65f9c08c19b69402b8600fcbb7f413b20ea692005bd737ed1da46d44c0c29aadc0052000951b021e63657027, 0x77bc920cb90036dcdb0bd737eee31ff2fe19c0b46ec665f8bb38118336d2807e5dbfa09d90248ea60a71b327649a272f260614ceee06bf6545d35502900085409ed8db4fe40200c01c090ae36c6baa65c7ee6e37c678ef1e, 0x5c2c8218600490244145c0b76cab1aa4d11b25813800d12c9f1b347691b501500042a04f6c6da7f20100600201402c7315c6d8d754cb8d01c091a7b8fdcdc6f8cf1de3dc7390f20e44d8c1d73f2a61d9fd8d675efda14427, 0xe39c87907226c60ea0a813008030010e6d74a3b9f9530ecfedfb42884eb1ddc34f1acebccdbbde49065c801b6e6d848c02901607d14bd737efafe0b5c7081fc5b7364c0c2994711fa0c6597b01693976e363604e178b0905, 0x90a158006a0d7d9efc37840a4000736bacd4d3b3fb3bd41afb3df86f080a80002942a04f6c6da7f20100600201402da56ba054ca013fd0bfad274d827000d2b2a36c01ce3d0aed8db4a65c695c6ba091fcee6e37c678ef1e, 0x832e400db736c2f5cdfbb82ecff0af3840fe6c20a8b6e6d95b4db1a2146219631d6aa3ff1a8960547e59e094cfe1496729869ba17c185633416c1a1bc2714281500090b5701a034000868a528c1fd7596185b000d584fa06, 0x67d8f41a00042a04f6c6da7f2010060020160a405027d70c9f44b28e22bc99364ac583c7bdf7c5cfdffc02e91cc571b635d532e340702469ee3f7371be33c778f71ce43c8391363075cfca98767f6359d7bf685109ddef24, 0x85109ddef24832e400db736c24a80fc15452f5cdfbebf82d71c207f7706c05b73604fae193b2620ba271664a651c44155fd069aeb2a2c751c7ad97884cd644c9433535cc82522482f8586e316896b43058027000d1b4cb3c, 0x6dd0c5b30169371b6a6cd2c26a0918e91e4350c25d3c42294ac4b9a2c4c81500042a04f6c6da7f2010060020160a57900a1cc0381215c6d8d754cb8fdcdc6f8cf1de3dc7390f20e44d8c3b38d074fec6b34fe7e54dd7bf6, 0x4faef17326d718d9a436c01ce3d4cb8d2b8d74126e6e37c678ef1ee39c87907226c60eb9fb4f0ecfec6b3af2a6fda13f24851067e0b5c77ae400db736c24660a8e651cb1deb9e40160a57901f4526fdf5b847705d9fe07f, 0x6c60eb9f9530ecfec6b3af7ed0a213bbde49065c801b6e6d85ebbb8361cd813e2ed76c98401e4d718d9a402afa18b387b1b3e8ba92032805e77f6a320d58507a865dcc9a8196702677a001380042a04f6c6da7f201006002, 0xe39c87907226c61d9c683a77bcfca9bfb7ed0a213f24832e400dbd737ff431631b5d490017a9be2496da9db50540010a813db1b69fc804018008058295e4398ae36c6baa65c680e048d3dc7ee6e37c678ef1ee39c8790722, 0x36f5cdfb1965f8bb2502fc6b8f5957124b6d4ee1836000cfda866b05e0000500b018c9f5c341696a6f5d62d01ec6f1771163203c0002742a04f6c6da7f2010060020160a57900a2b8db1aea9901ce3c126e6e37c678ef1e, 0xc959ab2b35613e8188549c90e2dcf34d10a40010a813db1b69fc8040180080582901409c1500fd12ca388b0a01c9817915c6d8d754cb8f049b9b8df19e3bc7b8e721e41c89b187671a0e9def3f2a6fedfb42884fc920cb90, 0x520281382a01fa2594711614039302f22b8db1aea9971a091a7b8fdcdc6f8cf1de3dc7390f20e44d8c1d73f2a61d9fd8d675efda1442777bc920cb90036dcdb0bd737e07fa1f36e24d052db53d6f70f2db2668cd544edfd, 0x72006db9b610043980580a052bc81382a01fa259471106c14817b26d70159a5ebacd4b1d47356dadb556baa2ba6008006b8c84d242b0002546c31764ac7ad488f9a205e428c44aa05e0001b215027b636d3f90080300100b, 0x6b20dc1d73f2a7f487d3da0360000702442bb636d3f953235a0b00a00085409ed8db4fe40200c6d8039c7ee6e37c678ef1ee39c8790724e44571aea9971a091a7b630ec0eb9fc1577afeca98b61acfd9d7bb884f0a20c87f, 0xdb1b694cb8d01c091a792aed606c139b0276dadeb3d745f87c6d4278507600d80000403812215db1b69fca992b8ee1b50da063715fb0270004a801215db1b69fcb6c01ce3f7371be33c778f71ce43c8391024532e34ae35d, 0x2e2028002152b9b61b66da6baa65fcb8d01c091a780201406dad82104e54fe93b87b45d80100004203812215db1b69fca305b4fd860027000571b635d42bb636d29971a0381234f01406dadbf96ea084108002b8db1aea15, 0x420000100a1f25701f35d071d61d0dc173db3f68f5b0360000139e0140fae08f92b8d741c7587a6031d09ad5e4d5767ed1eb60380021501403add00a0008540572d3561cc011fc71e85c0700042a00b7484ce4604c02291, 0x52d58d7021cd4ba93cd83c34b212b5d5a24a24de2239795307a1e6a800a4006b8262526a3829001cbc05215026ab99380273c0fae08f92b8d741c7587a7f64060016aa06d947d0042d275c0270009cfe833ab0797f2a322, 0x6a806c14b47c7386b4ed83645950070000157040139e1f25701f35d071d61d0b1642b6ea116fb84cd987df70a63f6602824462e180083f752ef8083c33c7c0727617e5e04d39aae64ef4db20bc6d78cc062dbed59db156b8, 0xee1f6602b860020fdd4bbe020f0de9adbcec976cb2979aeb401380042b6e80100a1f25701f35d071d618b53102600539aae64f08b7dc266cce847df70b83f6602824462e181fba977c041e19e373cf4f80e4ee5e03813a3b, 0x7423ee02824462e180083fdf7099d4bbe020f0fb839e026c9f1b00e637c4597e5dbfa09f4cb2a6aa8ec0700042a04d93e3601cc6f88b2fb7400a116fb84cad8050f92b80f9ae838eb0c5a98e330488c52139eb82d99d08fb, 0x743705cf215026d571b69b64cc92fe827657cbfd0328e9fb3f4e75b04e000060020143e4ae03e6ba0e3ac3a1b82e7b88fd068d9534a32ac8cd087311512512c138000157050adba0043e4ae03e6ba0e3ac316a63f6611366, 0xc590adba00508b7dc260145701f35d070d987cf587423efb85c1a63f6602824462e180083f752ef8083c373cf4c0768904e06f19e4e5b6ca31ff2fa55c095bb30595a35a6242b2c974148000040287c95c07cd741c758, 0x845bee1300a2b80f9ae8386cc3e7ac3a11f7dc2e0d31fb30141223170c0041fba977c041e1b9e7a603b4482703603009e99053f41a102ad77ae8d7834d70c98148001cc008050f92b80f9ae838eb0e86e0b9e22a24a2582a, 0x42b6ea116fb84cd99d08fbee14c7ecc050488c5c300107eea5df010786f4c0601301da241381b0537f72ee9b65dc47e832c684d24156b8d77ae99331dc6b95d9e75005fa83a780e000c9b2831a63b9fc1780062c856dd002, 0xb74c5a98fd9844d987dc050488c5c300107fbee133a977c041e1f70cc196ecb1e3c66d905e701c9c0316d81364cab51c321640cc7166176a00a71566a6960c4002685b0d5aca829000009cf00a07d7047c95c6ba0e3ac316, 0xea6af41b8e622a24a25837000028010f92b80f9ae838eb19d800fa551b57aae74d52773c1b800018028010f92b80f9ae838eb19d800b4b602cff3562e666a3590280ea78041b0000157040139e1f25701f35d071d61d0a15, 0xd1278d6dbd1456eb606701c9c0333b013c5985da8036c5595817920e9f326501d22c20dda32c9521afbaded1536a015edeb05e0010a9fbc557f72b31d018028010f92b80f9ae838eb19d9d0dc1002e7b356756667d590280, 0x5b79832ddfd0620bd98af2641b3f232bc495d6f68ad36aa98acf02f0000c4055c1004e787c95c07cd741c758742856dd316a63f66113661f70141223170c0041fefb84cea5df010787dc33065bbfad905e36bb2c68b97bd3, 0x42b6e98b531c66d91b33a11f62f2116fb84cb6c1223157892999e6a59295ace031001cbc0139e0140fae08f92b8d741c75862c856dd422df7099b33a11f7dc298fd980a09118b860020fdd4bbe020f0de9e89c66d905e00c, 0x1f2571ae838eb0c590adba845bee133667423efb8531fb30141223170c0041fba977c041e1bd3d1278f80e4e0199d817f12698a5f1cb53c5985f2db3a6837f405b0a5380c590280ea7808178000140087c95c07cd741c758, 0xe22c999562ec8cb28290000157040139e1f25701f35d071d61d09e3e0393b0be2c7a7a250a81306f659a8052692cff21326c5cb2b67e46eb7b4595b2ae220dc0062acacc6829000674d075c6566340dc0000273c0281f5c1, 0xa416f1566b6340dc0000273c0281f5c11f2571ae838eb0f4c06676742005a8335b2cc8389297501d4f0185b0000defe80ab82009cf0f92b80f9ae838eb0e84f1f01c9d85f163d3d1285409b4169365b3035067e7d34ce42, 0xb7508b7dc266cce847df70a63f6602824462e180083f752ef8083c37a603009e8905e0dda6331b2d9819065f3e6cc34cdfd64254b18e2e685b3f68f5b05e000f180273c0287c95c07cd741c758743c06e0e4e42a04f0b837, 0xb83939a9350cb78a99133f6418699083606c0010a81364e78c0139e0140fae08f92b8d741c7587a6e8780e4e018c6f88fd0d6f65b3065f662c8b0be996a0cab15642476d2429000004e780503eb823e4ae35d071d618b215, 0x6cc3e7ac3a11f7dc2e0d31fb30141223170c0041fba977c041e18523c6e79e9e336c82f380e4e5b604c1b596c72d4f2ddfd644c8199abc4959a96434a4ad6701b0000a485409b273c6009cf00a1f25701f35d071d61d0f01, 0x42b6e801422df70980515c07cd741c3661f3d61d08fbee170698fd980a09118b860020fdd4bbe020f0cf1b9e7a7c072700c0260bd93852e5e0db0b9ad5e5b3f23f5b6abb441780062c856dd002845bee1300a2b80f9ae838, 0x62c856dd002845bee1300a2b80f9ae8386cc3e7ac3a11f7dc2e0d31fb30141223170c0041fba977c041e19e373dc072700c5b79d809d4a054ca1796bbd746bfe8617590a435c00f64c0dc1a5fd062c81402bdbd60c400316, 0x46f91d3a62c64e0bc0000e05e009cf00a07d7047c95c6ba0e3ac31642b6ea116fb84cd99d08fbee14c7ecc050488c5c300107eea5df010786f4c06676026c294e2000638599472f6360dd8885d062001022a1a8c1740000e, 0xa63dc202fd9752ef8083c37a678c0702fd126b41b61701c0000702f004e780503eb823e4ae35d071d618b215b7508b7dc266cce847df70a63f6602824462e180083f752ef8083c37a60333b01306202ca781bc2c18daa9e9, 0xcd58e5a99b4332b21a565b6445ed9052e5780c400215026009cf00a07d7047c95c6ba0e3ac3d3d12c9dd0a3b03791daa02f000009cf00a1f25701f35d071d61d0f01b8393806422df709800a15b740fc1223170cd998b0fb, 0xb600164b4bc0e0d80000a07c856dd0021f2571ae838eb108b7dc267060073b2db01d38f19dc107ed98123a1de2f6c5fbdcf65033d83c5462e19df010bfce79e9e890a478f80e4e0186b70b81355cc9f741b06a0d582dd96, 0x2b80f9ae838eb00073b215b74b6e71e33845bee133836cc091d0ef107e8c5c33be0217f9ed8bf7b9eca067b078a0bc09b9e7a7a25573270186b51d9e377bc0727052e5e0c71564268f8680785b062003d2aca364b972a036, 0x55cec40abaddd1da829347d718a9ab66a368b20bf607d4c62f05d643a46e6cb5a752e5b2f90150000bc05215026009cf03eb823e4ae35d071d61e9e8955cc9c061ad3c6e8780e4e5b78682d82ad761480000ab82038010f9, 0x68fae3d2e07abe73c17800014856dd2db01cf6ee08021f25701f35d071d61d0b9e0039da71e33845bee133836cc0937883f462e19df010bfc2fdee7b2819ec1e2a3b026f4f44b270638d93202f3c7c072700c35b85ddeae5, 0xbfba6417e39b2cb3cd0d2802a0000600273c0281f5c11f2571ae838eb003800e7642b6e96dce3c6708b7dc26706d98123a1de20fd18b8677c042ff3db17ef73d940cf60f15e9e890260558dfd064e0c71b3bd5caab91d9e3, 0x37ae1a102f00002ae080e0043e4ae03e6ba0e3ac001cec856dd2db9c78ce116fb84ce0db3024743bc41fa3170cef8085fe7b62fdee7b2819ec1e29e373cf4f741b0e0393809a3bd12c9c18e366a80558df1165861d5b65d, 0x62009cf00a07d7047c95c6ba0e3ac3d3018e850a813c6d91da17d0651cbd8db2b6600dda6596cc054b4cdfd0c0000156b8d746bc290003c6009cf00a1f25701f35d071d61d0f01b8393b0d02fc8ed08156bb062001aab49, 0xeb003800e7642b6e96dce3c6708b7dc26706d98123a1de20fd18b8677c042ff3db17ef73d940cf60f15e9ee8360030098310a4181aa82f037f419432ec7fcbf8131b56fa3565187699658a95fdd33981679a1a500bc00052, 0xced6e96dce3c6708b7dc26706d98123a1de20fd18b8677c042ff3db17ef73d940cf60f15e9ee8360031aa81b684b2be834c5e4cbacb63fe5e54b812b7bfba374c987cc0b3cd0d280620000a80273c0281f5c11f2571ae838, 0x84ce0db3024de20fd18b8677c042ff3db17ef73d940cf60f15e981305ec9f1634cb2c033e8015dd06c31ff2fe04cad5bb30d1a548c3dfdd33981679a1a50180002150260bd93815004e780503eb823e4ae35d071d6007001, 0x845bee133836cc091d0ef107e8c5c33be0217f9ed8bf7b9eca067b078a78ddeee873dc072700cfa18b0302f20379196a32b34cc39a223dcd41800000ab82009cf0f92b80f9ae838eb0e8407001cec856dd2db9c78ce116fb, 0x48e877883f462e19df010bfcf6c5fbdcf65033d83c53c6e79e9bbddd1c07270310c0d099d14f03791831ad404e6998734647b9a8f90370620010a81305ec9993815015704070021f25701f35d071d6000e76b74b6e71e33, 0x77c042ff3db17ef73d940cf60f14f1b9e7a6ef774701c9c0c71ce1a68453c0de460c6d556a02734cc39a323dcd47c81b81b0008540982f64cc9c0a80ab82038010f92b80f9ae838eb00073b5ba5b738f19c22df7099c1b66, 0x2a0bd93b2603602ea502ac5cbcb5d62c068d2d7fac93337f413b20ea6af70e00e0006c15e18ca5c09c002150260bd9332702a02ae080e0043e4ae03e6ba0e3ac001ced6e96dce3c6708b7dc26706d98123a1de20fd18b86, 0xca99a990829e8c09c0012dea8268009eeea67400d800c7fbac418150000281f215b740087c95c6ba0e3ac422df7099c1adbb820041fe760488c5c33a16cce780980c01d38dedef1dd18cc5fbbe77af70087b2bfd033d83c5, 0x8ce0c74eb100c019ade037687a5c30000d15943322770cc0004da0124220cbc983ccd1701ba21d27721a1ac3d7a6bec62560c0000f788821b11c1b8003ddd4eb60310019411c2add1608f87a5659163017800ca08e156e8b, 0x1f352db33a117ef6d8b0fbee0e78120a1fb3015b5b860020fd189b0e08ef89f3c37a6054968872889d51bf54819943742387fc8add6aad3b7a2d766cf016bc723f912429d10089bf258b182a736361f2268278a1158178dd, 0x5b65701f35d0703e6a5b66fb9088394261aee845fbdb62c3efb839e048287ecc056d6e180083f4626c3823be27cf0de9e76e64054a212d10e9d40de5f5361803000000826ae092c2b80f9aef32fb9088394261af9d96d838, 0xcfcd344680004d8ff45e50875d97476476369f198689c58d24fba8daa8218006cf5e226d00b9e243940c1aa81fb1bb3345006e1fb58879000e7835c7dcc9ac43f0fd8a01c40056c8fa188358000aa18831000134012e092c, 0x62a6f67af12428044d837d2f998b6b43ce991d968a700009b28321645d18da8a400026ae0fd93b65701f35de64004fbfa5b075bc48800134007892973fb5269feb74f22400063f46e26800e4bc58ce8fbfa551b8f923e85, 0x20e7831fe8e3d22a8000041357049615c07cd77997dc8441ca130d7ced8fd1bf5404cb6dedb160703e6a5b667423efb839e048287ecc056d6e180083f4626c3823be27cf0de9e5055a76f4588611a9cc330215d4240488a4, 0x2b80f9aef320020fc127dc8441ca130d7462e181c36b361c11df0f9a96d996dbdb62c287ecba11f70149f3c3155dc1cf3d3819ba11c67655a76f45e3f04dd511b88d10c9cc33021338ba8488270d608f87a5659163035800, 0xee0e78120a1fb3015b5b860020fd189b0e08ef89f3c37a70337422b75b9d9b29dbe65a2f286cf01653d78e4724218c4df5446e510968870378593ae9d4e8d571631b04e0bcfa5b80e24c03c8a70d61c40065000826ae092c, 0xd17941a62971569cef02d06a7760578009b8b2ab18e61560003194f6308cccc749ebc650488001cd50ab1879000510968870369d54d81b0001804d004b824b16d95c07cd741c0f9a96d9bee4220e50986bba117ef6d8b0fb, 0x7cd741c0f9a96d9bee4220e50986bba117ef6d8b0fbee0e78120a1fb3015b5b860020fd189b0e08ef89f3c37a7ba115badced94156f320c01c40de3fdd64b9e307912385857db8bc1a256529c6148018885d036003ecadb, 0x7cd741c0f9a96d9bee0d77423efb839e048287ecc056d6e180083f4626c3823be27cf0de9c0ccedccb45e50269450a6860d129cea4d3a3443765d11e241783646b70e20004d001538c29005450c00004d004b824b16d95c, 0x61480030562436a5cb0d09b71402f0060001f65ed8fb80af0cf565055ba25398b0436a5e84db8bc02c0006893d44e83968bca15269d05e2c23765d11e241780a3d1bd6fb03ae8b0000268025c1258b6dedb168441ca1315c, 0x9a00279c6009413425ec71600004d15c07cd741c0f900952db35c1259f721107284c35dd08bf550f18122db7b6c5850fd91f7015b5b860020fd189b0e08ef89f3c3ee07a838b9e7a7033286e84708add6e76ab622f990b0, 0x8441ca130d77422fd543c6048b6dedb16143f647dc056d6e180083f4626c3823be27cf0fb81ea0e2e79e9c0cca1ba11c22b75ad9556d5b117cc8301b93fa2c284c60b7178344d00c7cc2959961b6f8282686000013425ec7, 0xb824b16dbdb62d088394262b80f9ae8381f352db37dc1aee847df7073c09050fd980adadc300107e8c4d870477c4f9e1bd3cedccb45e50538c290005d1569ce6454ed32d54600001345701f35d0703e40254b6cd704967dc, 0x134012e092c5b65701f35d0703e6a5b66fb9088394261aee845fbdb62c3efb839e048287ecc056d6e180083f4626c3823be27cf0de9ee8d17941543c63d41c430712e9b6e0600e2d13322f0699956d50766360c00004d004, 0x7b6c58508014e6e847df7073df6602b6b70c0fd189b0e08ef89f3c37a61c7a5eeb819ba33b1dbe65a2c600e0120a6d911eeea75b048000ca0ab56de8b1816e16829a6a72d860000ca1322f065bd1f0e86000087444038800, 0xfb835dd08fbee0e78120a1fb3015b5b860020fd189b0e08ef89f3c37a61c775f4b5e59437423855bccb45a731207a7e8583ca99a990a776440a7594c11200004d0242b80f9ae804b824b3ee4220e50986b8381f352db32db, 0x7cd741c0f9a96d9bee0d77423efb839e048287ecc056d6e180083f4626c3823be27cf0de9f4bdd7a2d79071121a256564bc5815b5c34b6939331b67f6a22400009a009704962db7b6c5a1107284c5701f35d0703e6a5b66, 0xe97033286e84719d956d5b117ccb45e4bc58ce8fbfa551ad271f62aa8ed4464ac9b189312b0aeb2035b2dda119e7f84bc4919e00190a6ec033a3a98e4d6235800654cd59d4b28c9000268025c1258b6dedb168441ca1315c, 0x20fd189b0e08ef89f3c37a79db9968962033d023115421772ca783d2baaa00cf000268025c1258b6dedb168441ca1315c07cd741c0f9a96d9bee0d77423efb839e048287ecc056d6e180083f4626c3823be27cf0de9e89, 0x62c57265574acc38c5c1506214545c00003c38c718002aa5c29e0e30006f09c4f48c21506b0000a814c28ed50a80037589a009704962db7b6c5a1107284c5701f35d0703e6a5b66fb835dd08fbee0e78120a1fb3015b5b86, 0x12002f45e4773cbc7679211f7dc3ecc056d6e181fa31361c11df13e7868044d8cf4e7ccb3b6eb46ef4fa5c0cca1ba11c3fe456eb5b2aadab622ced8c01fa38062c50976179108d699438c5c74dece3d2915958c21505c000, 0xee009050fd980adadc300107e8c4d870477c4f9e1a0173c48745e47016f4fa5eebca0ab7990cf4e62e0f4fd067560f2fe546442e00009a0485701f35d009704967dc8441ca130d70703e6a5b665b6e845fbdb62c28400860, 0xfb3015b5b860020fd189b0e08ef89f3c37a79db9968b0c1bac4800bc8e8dc5c43ad1ec6d3e1e9661a27163493eea36aa06000026ae095c07cd741c0f900952db312cfb9088394261aee845f860121b3d7889b5b6f6d8b0fb, 0x143f6602b6b70c0041fa31361c11df13e786f4f3b65055bccb45860c7e09baa23714e7a7477d0d0b0e99d021c7d9fb25b4d0c00004d004b824b16d95c07cd741c0f9a96d9bee4220e50986bba117ef6d8b0fbee0e78120a1, 0x18bc494bad0b982400068bd701f9261b74282ba5f5d518ab032087e001a2f15650b18b235eebcd6ba58491f866a78a454820fc1f80009a009704962db2b80f9ae8381f352db37dc8441ca130d77422fdedb161f7dc1cf024, 0x7cd74025c1259f721107284c35f3b279e648dfaa06bca00fc1223170c0e1b59b0e08ef87cd4b6ccb6dedb16143f65d08fb80a4f9e18aaee0e79e9ee8470d9556d5b11676f1627363609c17e5b0621f9a51afd785b6b1a9b, 0x3922e00009a2b80f9aef323b6b6dedb165d42b800fdc1af9d93cf54b83f65c30386d66c374024463a2f2de540636e1482c9697a754d8c5bc991d970b80000798be4fca0c9b13b033faceab8e2f67d930570005d42680095c, 0xe50986ba3170c0e1b59b0e08ef87cd4b6ccb6dedb16143f65d08fb80a4f9e18aaee19d9cf0904e839aa156378c2e08b89000026ae095c07cd77997dc1af9d93a5421cd58c6280b5d40053cf545b6f6d8b1db15c2e14dabd, 0xa96d996dbdb62c287ecba11f70149f3c3155dc1cf3d3dd19d8ede8bea88dc487d0171a3e1d6161cd50b5c0923f0d2e3f090000f4f282a878c2ae64079674706dc0b80001af280041357049615c07cd779900107e093ee422, 0x70c0041fa31361c11df13e786f4f74676ca0ab7990601541ac48063dd653de307912385857db8bc1a256529c6148018885d0c000035e5000826ae092c2b80f9aef320020fc127dc8441ca130d7462e181c36b361c11df0f9, 0x27cf0de9e894e7943990aadd08e33b36555b56c459dbd1609c179f40621fb4eb3d52eb425b09000010021842d1c1ac0009a009704962db2b80f9ae8381f352db37dc8441ca130d77422fdedb161f7dc1cf024143f6602b6b, 0x5b6f6d8b0a1fb2e847dc0527cf0c5577073cf4d569dbd161c5946894e62413a0aeb06a6f168900002681215c07cd74025c1259f721107284c35c1c0f9a96d996dbdb62c28400ba11f7dc1cf7d980adadc303f4626c3823be, 0x1f70149f3c3155dc1cf3d3dd08e33b36555b56c459db107bad1b8900169d31627363609c179f40621f8d796d0fc0000209ab824b0ae03e6bbccbee4220e50986be76dd68df2800107e09118b86070dacd870477c3e6a5b66, 0x80adadc300107e8c4d870477c4f9e1bd3ca02a8308254ea76faa237650a6c3f086d12c88188900005704d03e6ba00412861ca0012e092ce640fc127dc8441ca130d7462e181c36b361c11df0f9a96d996dbdb62c287ecba1, 0xfc9d76780b5e22189088d4e826c3307c1486722856c1d018857062000c7c570ae001b3f240ae15c0010089b24311c5700000826ae092c2b80f9aef32fb9088394261af9d96dbdb62c0e07cd4b6cce847df7073c09050fd9, 0x1cc02ea16b804c7e1a5b010be20eb78710c4003280041357049615c07cd779900107e093ee4220e50986ba3170c0e1b59b0e08ef87cd4b6ccb6dedb16143f65d08fb80a4f9e18aacec0551bf54ee0e79e9c0c3b618412890, 0x3f0d2c3d08312c1c735029daa8144f4710fc0004d5c102bd500212c5b6f6d8b4220e5098ae03e6ba0e07cd4b6cdf706bba11f7dc1cf024143f6602b6b70c0041fa31361c11df13e786f4e066763b7ccb45e5015418be8616, 0x3b6a6c38831392af44300000826ae092c2b80f9aef32fb9088394261af9d80aa37ea8b6dedb160703e6a5b667423efb839e048287ecc056d6e180083f4626c3823be27cf0de9e50dd08e156e8bfa18587300ba85ae013092, 0x16bc4908824e88071631b04e0bc18e6606fa4da1ebd35e9596458c0c00000209ab824b0ae03e6bbccbee4220e50986be765b6f6d8b0381f352db33a11f7dc1cf024143f6602b6b70c0041fa31361c11df13e786f4d3af54, 0xba1840009ab82090ae03e6ba010967dc8441ca130d70703e6a5b665b6e845fbdb62c287ec8fb80adadc300107e8c4d870477c4f9e1e50dd08e3b86766cae79569dbe65a2c3006b02bd511b8620fc7a43082514e20c436cf, 0x1c110831000134012e092c5b6f6d8b4220e5098ae03e6ba0e07cd4b6cdf706bba11f7dc1cf024143f6602b6b70c0041fa31361c11df13e786f4f74676ca0ab79963fdd6055e31ea0f22470b0afb7178344aca538c2900311, 0xc3d50d9a0d0c49d54d9ee501d4e9e861001d504d004b824b16dbdb62d088394262b80f9ae8381f352db37dc1aee847df7073c09050fd980adadc300107e8c4d870477c4f9e1bd38199db992eac2c39aa1026124454fc05f, 0x63715813c6705e0c43f343f35a4c0d800d7a6bd2b2c8b181f80001b0c0268025c1258b6cae03e6ba0e07cd4b6cdf721107284c35dd08bf7b6c587df7073c09050fd980adadc300107e8c4d870477c4f9e1bd3ced56c45f32, 0x9704967dc8441ca130d7462e1b3b0381f352db33a173d94156d5b1160041fadb3b7ccb458bf6d6f6cd83161f7ba3820a1ee10151c3befb24f9e1bd303618030aecd9e02ca7af10c7d511b9b3f23858317924e8c171644d, 0x1f352dd0b66de3033d83c57b68c4101c2796ef728386dd05faa255b117cc86c39e55ba2fe86161cc3c405d42d7009bbdf7c5cfdffc02e9f07e1076e37676d03c3636693a276a2776a9a7865ad04d40c40009a0480f8ae35d, 0xd178b18d860369c3f5e061537b3d78b43d7a184001ee50154430800ca05f956e8bca99a990f46358180300006acb6290860001d504d004b824b0ed95c07cd77ee4220e50986b8380039d96d81b048ec5ee0fc9c78cc1ffb2, 0xfb9088394261af9d91bf543b60e000adb036091d8bdc1f938f1983ff643e6a5ba16cdbc6067b078af6d18820384f2ea26e87fb56c458d870da2d3caea4ea1853a0e601750b5c1f8536a48f7280aa018400279ea9940bf2ad, 0xf22470b06110cc45a6331d3aa71852000ba06c006502fda2d568623682ac3031b10c0035eebcac61880009a0027dfd2a8d5967b940753a82184000041357049615c07cd77990313d21841880000826ae092c2b80f9aef32, 0xd527cc188006373232a0200000121155b2b82680083eb823e41235d2581c81c7323b7f716d83f11709aa58d773ce85b367670c8c40dbb17b8363d90fc9c6f6f78ee8c675101040c385ec1e5bc506218f1feeb02a53de31ea, 0x70c0c77426b9a82bc2edb815a662f0689594cc759321d5396d958310001e7285b8bc0b2b1f05db6e174006c4662d335085d001f480aeebc7e420312daca0ab7e806329fa2cd817e368219a63310415a3498ad331ac990e54, 0xd12ce96d6506d66c3740b8b71780188000360100e374038000024222b8762137d25b40c439bb903ee3fe401cf9b026b901c000012111d884df480aadaca0ab7e806329fbaf1f81b2b80041f0f9320d741c54b73dd61d0908, 0x6e8ab56d24107c3e4c835d07152d077586cce78ecba370cf19e90791220719d7a5364d0965e896620c45fef8a89ba319fd32fcef572836041950e0c3ad02d48d0acfa34054003a302b8ff75bc61221e43194f7a4b2d98b42, 0x71a2d942c5d9ebc7239e7692cb9881ff92017926566afe2c3a6a21268536a283100070cdf3617ee2fc5f3a30380000201be5a6aedd1fc3c27a1ba63fdd6054f501500018ca7eebc7e06c02422d17940ae1e10e4054f4426, 0x5b490400a8df4a0f87c95c6ba0e2a5b9eeb0f4d9d650320091b37c062c28719a3807fec1d4c0c03871c0ab835ecd96ad88b55a9e5755cb5920c744e9d644c6f2a0310005701f35d38fe9400a8d4f2baae58493664b46b107, 0xe406cf437484cb69208241f20f8ae35d07152fac36662c287ec9073d405496f5473cf4dd1801ca0ab745e5947425a1d021d12b2b67e473ced258862a25332e568ddbd15982e800009cb4d5dba3f8786110720367a1ba426, 0x3d0dd2132da4820041ffb007c570120f96ba0e2a5f586cdf018b0a1753033ec9c720e7a80a92dab622cd9f5473cf4db2ba3ca0ab7458d60639651d0960bb0e87e821997a2565129c8f8a9a4831000012dd72d3567f0f0c22, 0x5e391c30f91104377c930589b15a3388dd138f9a49ff0936330aa4c4a423a458310009cec1dc6a72737cd6904ee2340007a73db3d7892110514030800ea9a2d79071364b2b2a273b0617400004b75cb4d59fc3c30883901b, 0x8900c400650009cb4d5dba3f8786110720367a1ba4265b49041f1901f2571ae838a97d6012366f80c5850e334700041ffb0753033ecba31f6070e39073d4057aa3835ece79e9d5b116ab745b3af4aa341885f0f4175766cf, 0x677687892975a173030800ca0013969abb747f0f0c220e406cf437484cb692083e3203e4ae35d07152fac0246cdf018b0a1c668e00e1ea02bd51d1b9e55ba2c188e601750b5c11722a7e1790926979a814ed5dac8149289e]
private def c_0_6 : List Nat := [0x5fd7bafe66ec130414e86665b2bb26b40f41e800761ec5d8c3d00002bd53e82ea009cb4d5dba3f8786110720367a1ba4265b490400a7907c3e4ae35d07152dcf7587a6643458e601750b5c1175e409c17e5b67b8d9a4637, 0x55ba2fe001c62c28719a38063f40308e10f4bb367af1f23e4982c4d8ad19c3f0826878cb3ab1b062003e879ad27a41988a310400178ecf5b5a2c3f16d687af12b2c8b181f800754fa19411c2da55ba2d79071651d2413994, 0xb747f0f0c220e406cf437484cb692083e1f2571ae838a97d61d1b660020fc127b0062ec5ee7b21f9033788310000100df2d3576e8fe1e13d1088e3b743d4057aa07284cb692083e1f2571ae838a96e7bac3d36cc64012650, 0xeb0e0c00ce3c66ef572e5070dba0bf19041dbf556e8bc6fb519df51c6cd5065b075a182c47000ca05f96d2add17b3d78882369af75e34311a00005aecf23e4982c4d8ad19d78ecffa1a2c41343c659d58d882000013969ab, 0xdfa057aa39e7a6e8d56e8bfa0235790716518b0301b4e1faf75e1f4ccc454fc09211cd0fc1ae9f01dfd73f7cef63c470f49329d784410d3df1144800000908add72d3567f0f087284c06cf43745b49041f0f92b8d741c54b, 0x2bd51cf3d3ca0ab745af20e216c78d42d71deda5f7cca993173e7fefe73bc06365d2d27c1f84d129dc7333bf0c244006502b8013969abb747f0f0c220e406cf437484cb692083e1f2d741c54beb0e1800ce3dd05f8c820e, 0x62ff87d89012202fd2b9e5e3b3c9089b3cee0c00ce3c66ef7282add16b941b09aca90e98da3a14600190b224efac81b89a00024002422b75cb4d59fc3c21ca1301b3d0dd16d24107c3e4ae35d07152fac38300338f19bbd, 0x136487d2a8d147a25a4aa01490e8538c91bc0d818800977140110a70005701f35d0700051d2795d572efd84939f1caaf8221bd2ec5200000806f969abb747f0f09e86e87aa1107284cb69208f907c571ae838a96d9bac3a3, 0x79b67af140228c00015009cb4d5dba3f8786110720367a1ba4265b49047c83e2b8d741c54beb0e0db32f673cf4dd199041dc280083f04994156e8b3d441ce38317fdec87dce37fbbc719c0c77a24048ecf016bc7239e7, 0xf61ec00754fa02359408d000012115bae5a6acfe1e10e50980d9e86e8b692083e1f2571ae838a97d61c18019c78cddee5070dba0bf19041dbf413015ea8e79e9aadd16bc5797650b6b2be80606506d387ebdd787d04708e, 0x7152fac38600338f7417e32083b7e83104c05496d5b1166cdc1b665ece79e9b6555ba2c46b420f791c3d800d17941a487bc547834732ecad9d1a1e2bcaecd83d8002b80f9ae838f4ad24b5d5f0924c4db9cd39f1a22fe73, 0xf4a0d81b0000096eb969ab3f87844d8310367a1ba4220e50996d24107c3e4ae35d07152dcf7587a6e8f2807bd122685243a637a383d8000cd9981b8a4001940ae004e5a6aedd1fc3c30883901b3d0dd2132da4820f87cb5d, 0xeca2ad76647d13e47c930589b15a33dbc6878af1933a6938fb1535115a7f84b91c8920d80068ecfacc056800874c6f470ab00026f45e50ca99ab3909a687a266e632c8ecb5a4e56c54cd0550005b46d01b6bdd78d0c1b000, 0xcfa13c372bf20c1b80032d4c8d51a462acacd5934b359379542a1c88ee1ec006502b8013969abb747f0f0c220e406cf437484cb692083e1f2d741c54beb0e1800ce3dd05f81882602bd51cf3d3746ab74589b0f60d85543a, 0x9c78cddee5070dba0bf19041dbf41301525b56c459b3ea8bd9cf3d36caab745836d9ebcbb285bfa018175328369b4f87ebdd6baf0fa1f853f8d9aa348c545adab06ed0d9983d836001b2b52b320f600345e366909919687b, 0x4f2ba9975fbcad9d0da343c564a59b4ddcafa51508aa34008800689ea9a2fe863211aca0b6ecfc8ed0d96e740dc0001888e00908add72d3567f0f08720367a1ba4265b49047c83e2b8d741c54b6cdd61d1bdb17ef71c1801, 0xb747f0f09e86e9088394265b49041f0f92b8d741c54b73dd61e9b8370ce8cc820ee14d980083f04994156e8b9c6f6dfeef1dd18cc5f97e77af73d940c11c0d9728ded121bbd2a8d685b3f2389b540d26280a7c54088f068e, 0x6740fc1236662c285d4ba31f701606015ea994156e8b4f2ba81b29bd3bb3d7889bc8e1b837000c57a2f28342692cbb1565666c1bb042c9d28c859ceb20dc001cf05e1bb14037000501d4efb8360000c41301500806f969ab, 0x8441ca132da4820f87c95c6ba0e2a5b9eeb0f4d9d0246ccc5850fd902bd5000e5055ba2f1586ecb28eb42e7e874d3410e3e0dc0000272d3576e8fe1e18441c80d9e86e90996d241002a37d283e1f2571ae838a96e7bac3d3, 0x7c571ae838a97d61b3316143f641882602bd51cf3d300394156e8b675e954686e0f69e575036537a7767af1c8e5b5a1b2ece81b800026ea9a2f2ca3ad0b9fa1d021c7d92da687b0000c413004037cb4d5dba3f8784f4374, 0xb5a6daa195143f44c3f000ea6a001b21650b6b2fc246e9b6c43f000ca08e156ecf5e21f83d882c642a85587b0019411c2add17b3d78e472da1f9a1882ce8cb43d8000096eb969ab3f8786110720367a1ba4265b4904120f9, 0xecab283f0274e6a5c179f45a0d4eec022000057aa7d05d4013969abb747f0f0c220e406cf437484cb69208014f23e41f15c6ba0e2a5f58c660c41355b1166cdcf3d3320093282f2ecaca14d827501d4c3f6a63177e10d94d, 0x1deca385e0fda85868f9a82a376c3d800d9ebc49086e0000c413015ea80100df2d3576e8fe1e13d0dd21107284cb692083e1f2571ae838a96e7bac3d3747c29b3190048007282add160898b0fb1422f3ece330ddf403daf2, 0x52f7e03d80000806f969abb747f0f09e86e9088394265b49041f0f92b8d741c54b73dd61e9815ea8e8c518220dcbc818826595943b2b86e14d980083f048ab7459211a22398b0fb142f705e405fb2ea5398ba6d703010bad, 0x3e80bc410000f60c40ae50009cb4d5dba3f8786110720367a1ba4265b49047c83e2b8d741c54b73dd61d18a30441bbb2bd3ea8bc8132ca0ccd981200155ba2f1be4311cc5850fd90429e575328d94cc9a6eacd80a03a9f12, 0xd160100df2d3576e8fe1e13d0dd00a8a3045088394265b49047c83e2b8d741c54b6cdd61d187b2498d9cf3d3ea81b97903104cb2b2876532000556fd9c6608535a795d42083f29bf4aa3540753bee1f80026b5b4ce9a9827, 0x620000af5400806f969abb747f0f09e86e9088394265b49041f0f92b8d741c54b73dd61e9b8370ce8cc820e6cd94156e8b062098518220dcbcbb287b2498d83f3bd9a8c5b746fd0b65f8307d0369c3f5eebc3e8a7c11000, 0xf4bb3d7886ec7c26d0085bd32cf3639fe12e4722487b00002ae08021f25701f35d071d633b215b7404c0701b3d0dd3283a173cc8418eb1d640dc2d80042a04c07015ea96e8050021f25701f35d071d633b001501d4d5edce, 0x56f72c45800015704010f92b80f9ae838eb19d90adba0260380d9e86e8e85cf1fe12e472248820000988b88f0fc0010a81301c0571380ab820087c95c07cd741c758ced6e80d9e86e9a2dd080173cd19a5ac9d70d099d28d, 0x2b08b7dc26cec0072a43a0fcd0946fa511673d23e8fd1caa04580001d0e90a81302b89c055c10043e4ae03e6ba0e3ac676b7406cf4374d16e8400b9e684ce946fa5d9ebc72386ec7c26d00b55d3220ba88ad653a3d75279, 0x57b7404700042a04c07015c4e02ae08021f25701f35d071d633b5ba0367a1ba022d16e8400b9e684ce946fa5d9ebc72386ec7c91c4da016939644167e6524006488d0001ec0100a1f25701f35d071d610a81301c06dc8822, 0xac23c3f32869225b26636cfed442b0001161ed0a81301c05713f540040287c95c07cd741c758036e4745c22df709add676002b14e788d017ae18529c650d2447636cbfadc468000140087c95c07cd741c758cec00540753, 0x40226b2a43a156c6f47b290f600313e8b684ca2a16b86938d99feb7681b202d800015704010f92b80f9ae838eb19d90adba0260380d9e86e8055d080173c1ec4588d0acd0946fa5d9ebc43709b40216c2b000d1602c136b8, 0x2b89c055c10043e4ae03e6ba0e3ac676b7406cf4374d17941d0b9e0ac16f6780b5e391c3707b67426d00b55135a659e6c8d8e2082b000015704010f92b80f9ae838eb19d90adba0260380d9e86e9941d0b9ed9ebc43709b, 0x6a6b425b4d4dd05f8da05b0008540980e02bd53e831bca1b3c055c15e226c010f92b80f9ae838eb19dadd01b3d0dd1cf3a10dc8044d65bc4f08b7dc2655ba2dc1adb003b1fa8e7d52eb41544b6120ef58b05b0008540980e, 0x16bc723f9165de4982c4d8ad19c2de32c58d0d988410ac0036780ab820087c95c07cd741c758cec856dd01301c06cf43745e28044dba173c1b80af54fa189e116fb84d94156e8b5b6e1800b1b0f626b2db3c0b620b64297, 0xeb0e85cf06ed9f7073b5ba0367a1ba2f140226c4168b0ac16f23b49c55e9400a8d6740897527965c91c1b6a106fe68fc62bcaed455467d0fc003aa7d0d7baf1946cf5e2d0c2d80042a04c07015c4fd5345856fa0ca1766cf, 0x71d633b5ba0367a1ba68b742005cf6cf016bc72386e674a37d289b402d271f62a1041fb2ce5fcfd92d54351d1f0e864ac90639981bb36d400c4002150260380ae27ea802d76791f24c1626c568ce008050f92b80f9ae838, 0x6ba0e3ac676b7406cf4374d16e85cf3421e3508136b8ef6d27be6365ced03bfe37f003b574f83116000072150260542b05bc4fa2c18b426513735c349c6dadda063e062000072150260542b05bc4e02ae08021f25701f35d, 0x25223455866149e6d96f9dcfbe7c4f2058942340068bc5591f67aa811ba099b32ecac2340068bc55b3ede79ad22aa046e9266ba099b31bdada19ab88e00197b4e32911a000072150260542b05bc4fd50055c10043e4ae03e, 0x551a3c4b43accc0dd9b6a00620010a81301c05713f5411602d76791f24c1626c568cfa2f23b55ca1b3c055c15e226c010f92b80f9ae838eb19dadd01b3d0dd1cf3a10dc0c50089ad321582db49c54ce9b36c86a4239a1e2b, 0x71d633b5ba0367a1ba2f140226dd0b9e0dc0dfcd6576860dc002150260380ae27015704010f92b80f9ae838eb19dadd01b3d0dd345e50742e782b05b06222f6780b5e391c3733a136805aab491358ab4c88d1041fba8e7e, 0x2b80f9ae838eb19dadd01b3d0dd1cf3a10dc05713831d128044d037d3dd474587b2978abaa1ad6cc4a406cd940a0dc006a001acd9a1e5701a0010a81301c05713f54016bb3c8f9260b1362b467d9e02ae08021f25701f35d, 0xb79e6da1f9dc57e7c94a059b21580000ed1791d78a1502605713831d120dd5432d1579ef3ef5106e0000768bd9ebc50a81302b89c18e890f652f1575435a0df6b0966acc6f430370008540980eca1b3c055c15e226c010f9, 0xb7404c0701b3d0dd178a01742e78370316ccd908f3539b016c0003742a04c07015c4fd5005aecf23e4982c4d8ad19f45ecf5e20c74487b2978a8055c10043e4ae03e6ba0e3ac676b7406cf4374402e85cf06e35ad9855866, 0xfca5d9f2d096c241deb160b600007056550008050f92b80f9ae838eb0e85cf06ed9f7073b215b7404c0d9e86e8bc50089b06e20818815ea808800e9dd04a03a9aea4f34f43f000d9e02ae08021f25701f35d071d633b215, 0xb7404c0d9e86e8bc50089b06e20b45815c4e0c74487b2978abaa1ad6ccd933f85b9b24a493e8606e0000705655085409815c4e0c74487bea96e801422df709b282add160281f0f92b8d741c758706b6f3b5c10027ecf685b, 0x29cee0fd96c8d99d08fb1780dc38f5435b08b7dc2655ba2d6dfd004360f16e54cd59a53b829982158002150260380ae27063a242b2a806f0e98de8f06e00007056550008050f92b80f9ae838eb0e85cf06ed9f7073b215, 0xba000050021f25701f35d071d610adba0260381b89162d4c719dc1fb2d91b33a11f62f00ae27845bee1365055a091188011c21743d05b00003b2800a0480f8010f92b8d741c75846285409dba62d4c719a3802b89c18e89, 0x462e85b3364002e7848b161f74c45e7d9c669cd1c0560b7ae02e829cd560da50610863143104300002ae08021f25701f35d071d633b215b7404c0701b3d0dd00ae27ea80c4d6ed6daa8144f3a173c4947354222a248fc448, 0xea86b6dd002845bee1365055ba2c052db0480f87c95c6ba0e3ac2314d68e01382fccd30414e86d06cc81380042a04c0703702b89c38831d1202ae08021f25701f35d071d633b5ba0367a1ba422df709b282ad045a2d6d824, 0x2b89c18e8906e1c421866ea86b4055c10043e4ae03e6ba0e3ac676b7406cf4374845bee1365055ba2d6db86742e7813ee83605f8301b4d7bc3f5e66622a248fc0883de436228270008540980e02b89c18e8906e1c421866, 0xb7406cf4374045942116fb84ce85b339e644c853b9b2d64098441ef21a20c14c4105e001cf16e211f25d08290000dd0a81301c05713f540626b744e8b0e210c1306604e6cb2a66669730715356d0da0d990270008540980e, 0x845bee1365055a08b45b830488c7b53662dc005a5ac9d70384d92cb51be97a4a80ea6652e705a08c72e3e9d0a821ac989b79e48341b5515d5f641082100009c1ba150260380ae27063a24055c10043e4ae03e6ba0e3ac676, 0x4200315335caa73e3f84300085409815ea9d4c050010043e4ae03e6ba0e3ac67650189c1101b73c742a09933e246e680360000bc10e540420001ba150260380ae27063a27aa00ab820087c95c07cd741c758ced6e80d9e8, 0x7cd741c758ced6e80d9e86e8b6db3422df7099c1af672208b45ba1002e78178218742ad8de871060a4710791c2b2d9d28df4bd2540753383a04ca352ebd8d8cc354d52ca596ecad819741b1ed397346e7049086495a462b, 0x488c7b553d2606d8e5829d4c59cc5df89ea86d27dbd0520010a81301c057aa00a1f25701f35d07009001758463da800e76043f413c8225d54f4db5f7b0a8501480004e0dd0a81301c05713f540626b74480ab820087c95c, 0xb7406cf43749900dc3c8e1e926502d020845bee130625900053caea55ae0db20295009f74ef1215fe25ded40ab130079820000028008021f25701f35d071d633b2150260380af54043f413caea06f89ee0dba0367a011422, 0x6f89c189ad015704010f92b80f9ae838eb19dadd01b3d0dd2116fb84d941568225b6e19d080173c083a9e9d15f353741b010c080002150260380ae27063a27aa021fa0c6c055c10043e4ae03e6ba0e3ac3a173d94011676, 0x6361981300a0020087c95c07cd741c758cec9e5751adb836e80d9e86e808b284220488c7b5753ecdd9f4ef1252f4fc9a1fb3727c6a056e4465553e967a24852a81b63967be7b6b25a0c84fa02f0008540980e02bd5010fd0, 0x6e9f9a463704000085908cfa0dc0002f42a04c07026014004010f92b80f9ae838eb19d80af54043f413caea06389c11024463dab4ef1252fe26fc53f2909f5091f1aa65250a50e06c0010a81301c05713831d13d5010fd0, 0x3934f4e580e0008540980e02b89c18e89ea8087e831b04e6b4055c10043e4ae03e6ba0e3ac676b7406cf43745b6d9a116fb84ce0d7b022d16e8400b9e04042de30260cc0bc1b2806440a4fa654591af75e09253e7e23fe36, 0x3c0b1fe275e602c15052806bcb5deba35ec9d9331dfa19101a656bfa0540000a0043e4ae03e6ba0e3ac6766cc5bae080142a04e115badf70980701b02a088f4754c4e0c744827043f4175279636080358830cc0bc1b280, 0x42a04c0200cfa1cf40a801fa3a24157abedb9c54d8200000550a81301c0100100a1f25701f35d071d61d0dc173d89f6267a12e4700d81b000e7b2770120606c002150260380200c0143e4ae03e6ba0e012002eb08c7b5676, 0xcec0050a8b49d206c000200368540980e0080287c95c07cd741c024005d6118f6acec00593b1b0a5cbd7982100006d0a81301c0100600a0043e4ae03e6ba0e3ac676fa2080293270400000700a0043e4ae03e6ba0e3ac676, 0x4501d407000dcc011cf6e9099c8ebc3f2174dbdcadf5f600280035ee34010000017fe0080015c42a04c0100a0020f87cb5d071d633b00e0080541001b0160aa01e710020001081b01c0287c95c07cd741c024005d6118f6a, 0x3600be41de04e00000c1104800000bed044001be7af0b0075be81c6d60840002e1720800000178206c0000176405400422df8fcb9839edf709a12be0174e85d00d70260037e07301dcc36f8b90300380007303e0080538f, 0x2f1ba40d80204e0a5ea3d5ae44f4eda0974ae2ddf9bf1f48c4138000020a414800780ffde0fbb6faf50eda09f9c1e3da3bf80df6414800042055be01b0046f89d022749ec9bf024ae409fe738b77e1dc7d3886d1cc813800, 0x716e947d2aa06c001049c37a80d00037cf9c824a03d46d6070188000b0d81d4714f9cdaca002700006c010217e609dc9b60055ec817fb0062dadd3f145b6f960322a0420000f6d906200000c0e05e00000bf105400010815, 0x6c00d01b1c21b2fa5c4b5a2b60d8000365b6f6fe02457fad6dd7a2d17ee681b00003def7782da84f0a0ec03600006c10827063ebc0ab7c0680d8df3f7f72efdc58fa17ee8c1a000f5e054bc6e903600814bd40784f4edbbf, 0x2a0fc0d83703e0b8de8d97e4e805d0360010881b6dfdf709a12fd201c0541f81be5a6acfe40a6dbf706c8d75fae18b983700003a116fc2f0df1bf6e984d097982dafa40541f81b7e7cc8edb707a815ce273e74e081b6b7a, 0x717074df03e755c241b0006f908a02b7d3b1096137d207c0000f7cc06e000077d202a0fc0d9db5b60d86c8d705c8c41bedfe64dc1b405705c003e9015dd2d94bc057272da5c326b54c0dc0000e8440db6fb9edf709a12fd2, 0x2e404c0071801c0380042684a0380700001cb6c09fd202a0fc0d9db05cd7dc4fdc0ae081c713937adb4070007e6a91fe81b02a04f6f8207a9cf9b6b7a4540d9f4940384e9c100000270036f837e7cdf1fe8366b4a98e1360, 0x2542fbd776b41010c0036d0e63541f92b73ce805d3b18580fc003666c84ac1f8000b80f43c3fd07c00000b6d0e7ebf9a7360b20e9fd81985afc217c2e026080170d573c5641b000746e887b02e001c21d79b0040001ddbba, 0x248ac5fb6b18e10dd8012000005e83921f61cdb683e7aeec9c9bb10350b1c304602431ddfef8fb3ba1de973024001c323172204023000002ec839bd07aee4bd903eedcf31f6baf086d850401aed6f6c7b8bb5b6f640d000, 0x27615c0005c07aa98e18bf716158000526c2e2c1e8520004fdad85c035f202900003cf780d0000021cceb8366daf41eb83e024d99ad8431aab91ddbb00340480035b6c24f8218000021cceb8367a1ec9f6b6d07cf5c1fb92, 0x386fb5537b25b67742e857000ed9ff13fae4efc2e8000026c3743b22ec4ab7c35954c1641d05a76d0189fc2cae4efc2d8002547746dbbf70e1682d000fb2e66b915f726ebc2d0006da1cdadbaf6d64a9c9bf7df1dacc76e8, 0x17e198000521b84ad533647402fe16062000eeddd6fa2741840000106cec9b68730a4eedd885b1aad982e03d54ce2ce186000000439b6d0a4ec5ddbb270e159b085708c16c00001764db4398573605d82db610a44f9d898e, 0x2ec839bb117edad531b0dc81ac000010241cceb836764355cf6e90c4132127230ab0ac3340b0c4000336d70cc0000f6f50cc0002ac290aa0002aef70aa001b68730c2189d88666cc1701eaa671670c310001b84ad533a0, 0x7a159d18550001701ebfde0a3e9d903d00000430bb26da1cc2bba308c1ac373ad456fc6167b20f2effec87adf0f8b743bd2e61ac003a36d6a983d5020f40000f3db7d8b6d15fbd03e1e8000fb2ecd6c3c800df44e837000, 0x17cebde63db27fec82d3bf7e2ffab905a0000042bba3745b882ebb17e24ebd93cc0ba00000bb20e62fc5d36b54cfb4d81765b636fd905d0ba000008620e675c0906006cec9b6b9edd213391c2b8161982ac240c21ac2e01a, 0xe2b6a41cb821a6e78acc2e7e41cdb69d706c0f9b303fe0fbcb7c0bf2fbccc1f800f6e8a039b6d3ae0d8090600c4155cb05a0a40680d000002ec82e01a07a159d181a000eedc305207a14800001764175ddbba70cec09d0fa, 0x7e5b736f6e0dc2154df014726ec7d9ee2028001bebd47aa0f9047ce0aa000bc6e90301486a8170300036c0b9db5c59b8f171aa14800001f6fc56d481a1a60e5f938273c5661703f03ee3c5d075741ccc5e8d97b206800001, 0xb20e9fd8560000040c178dd21cc6a8466dadf02a9be7eeeb5f693af6404c177afe680d9d7fce038164d81de76cf8dbf055000005b68730b0e4dd8bf18580fb96370f9cebd0484608c003db81a030db439978dd3b61be0d3, 0xb8ec9d3973554f641c000360d742e8380b8ec9feba72e63e83c3d9716fa0e01c379a174001b06d6d6f7c3d97665cdfebfc1b4174003706f8eccb9ee8e0c6fdc8bd52ea8242d0000b22881d7ce7f60403a73e0200039a019, 0x174f01c27b0e1204000001f6ee1ddd8736db0bc2b0462f1ba408370070b6f992a67c4f402d811020001b80730b4f65fdfdd37ff65c5038e0c0e0000737e7c9dae9b00bae8d18b8a070dadadaaa3842fddffd3070000d8038, 0x30be08bf11a6df1e0bffaeceb5159be6faf51bbd724123e9c5811000007db81a2f0df3748180e6db46a81408c156178560215d9d6a2b37cf41ea3c04135cbe738b07a040000010e7eddb6c2f0ac1181bb7c70e041fb9be, 0x6da5e374b7c036009ddbb1029ec81102f37dec014814001cc9be7af6fa714df01c3bcdadf19b06fced80a000002f05ffb6de64df069bf18230bc1b811776e1c0a7b0f5edf40c9c5039078eeaa6022001cc709174eb40a000, 0x36009ef8777d4f995335a028001be36d0220500d7af0b0075be81c6d604400178dd2df0017b20440bfd80297386fbb701a6e0a100d00003f0abde8597cefec3b42e62a2882c3f8076f07d84060e508a0e1d73bdf380d000, 0x6de131f9723ddc0840001182904a09aa403a0000d5a90340000c7150340000a00403000008ee6028000070100220000800203675cbc37c031ba46a81104209c18faf02a0d00a22b37c0a5ea03c412efdc58fa020003d7815, 0x2b40d0006e60080083981f015b636d2990a40bf9fe04f61f651603a792da79315b708eef8813a7aee33b73fd81e0c400390e4a0bc0001801db636d0d51720a414800002f7414800030038ebf34042165b382700006008ee9, 0x79e0ec00002e680eb9b7af0e607fe00386b8e8c9d3b53b10a3e971f7f70b41c0000e607fe0229868fb07b3842b4ee46d9dd6c20e00007303e0ddebb920862fc7dfc07d836c7b01e03c0000f7ca03c00000bd006e001ddbba, 0xa40bc18fafe680ea0aa290680781c03c08c0642abfb84ff48188003b1065c8055000006108460000061783c0000d03981f453ebc010380783ec3c8430760e0007af6b8e8c9d1776d6d6f7c12a1f4eabb583b02c0f000001, 0x30802d00005e1cc0f802f608a7d7f34e6c0781d034071f49fd81985a1182182e25436bb5fc02763edd2b5c4d85ddb58340000061704600109e141d80700001e046032155fdc27fa40d0006e60080083981f015b636d299, 0x6eb6d5cbfd1f4fe9c59be386f8c3080002806007011f61cd02c7d204209d14f1b0521cc010177e5c64de83ae3bc7b8e721e41c90188340b6174007af05e00a13c2874c1681c419032f5dd13bd75e820b036177e3e82d800, 0x82bf038f83f00015b9fe04fb28b37415b776e1bb73fd77eb6d043d9ed63dc1f800f5e0f81f000021b980203f0240480001401c0600883c1a7bbb9184cdd2a640d82973a15b0273f549c6f8cf1de3dc7390f20e450179202f, 0x5c90201d0f774c35fa241a76c1c8330000280600880edb1b694c829e37c678ef1ee39c879072405e06dcedf574af87939be0620fc31000021b98021d70360ddeb812014355b3b9207c0fc230150260bb9a0430400e87dbda, 0xed64e9d58160380037300473dba426723ddc34df915937c1b83a000002f3037000021b98021d77ae0dc0db9d07cde5b58c74106c7b58660ac1183582ee10198000017e01ac00010dcc010eb81b73a0f9b59b12c00579ffb2, 0x362820e16e8ed6e99362aa1afc7c35bfd0ac3dcbbfb276d06839075000043730043ae06ce1874db03578db67db5c678ef1ee39c879072405e6fbde6e82bbc9e0afafe681591701c6c21641e046076efe1a3d905c3e1ae0be, 0x53b6b8ca99e3a06f8f71ce43c839202f0c48b1153f70ec6fbd90370c40000a01801db636d299e37c678ef1ee39c87907240520bc0d8730446f8090660ea1d800010dcc010eb81c7ae0dc0d8d56cee481f0bf086d6db0960, 0xb0e4f9fe04f648a9521f074af95febbfe4e774090790000500c00e02234c1e6eee4613374f1b052a678cb9d0360df8ef1ee39c8790722e480bc1c056e7f813d84055480e9ff0610c4f1c3b8000220500c00ec09cff6c71b, 0xed7c7c9dfc0dd03ed3635c0f65dc100006d6e9c2e07b0008b01d15d6d21e80001801c046139d70361dc3c87ae6808414b6707415a0ac1208c0eded3fc4520bbedbe10f200008df5f61ec8313d873ce545d07a0000440701f, 0x280380c011db1b694cf1be33c778f71ce43c839202905fc89b381b0ec1e81887e0ec000070110400fc3f00037c06c1f02008c15b9ffd9459ba1f59c4766daddf9c30400000d83e027ec8177340ac0e81dc15086080953da, 0xbeb813d87b25b6a903b3fd72ae507d8820000443c87703e16039f3fc081c96daa4750ff47e07e0000380c0110ef09ceb81b0f2b6c3f01f0b0e4f6ef3fc088a9d8bae2ba1e40001104fcfefafb0f641d9ec39e72a2e83f000, 0xfa5cfefae04549ec1febfe0f020dca3951f61e00001403003808fd2bebcff6c71bdb5c654cf1d036d9f8f71ce43c83920830e60c43d0830000440c00edb1b694c81bfa5cfdb383a02a357852b91ae20c000110fc1dd1873f, 0x8c0bb8ffc0110e9dd7b5b7ee3e07da6ced6d89ae3a5274059d581600004cbbbb6110000d89b002604c00018023ba426723ddcfc8430586de21800018023ba426723ddcfc9cf73fbeb813d8395174e4df2a2a10c00008ada, 0x741e00001101c0600a07810db638dedae33c778f71ce43c8391016e7f813d83fef641d9c9be54540580001401c0440c07810db636d299e37c678ef1ee39c87907240520bf91367037ebf9a7360b00ea0abfb4520661683c, 0xdd3c6c14a99e32e740df1d075c7b9a71c105c8441f200c3c90398310f417400011fa57d7d80160e41e3da7b2106f61cf39517420c000110300380b01f0b0e4f8a073e7f7d7027b045475d523f5037bbb9184cdd220db3bc7, 0x73cfc2e8770f3ec83907610c184000110f00583973fbeb813d82a40c4e79cab94175f105fbe30ba000088587261e39fe044541e5f28720720000d05d1a60e5f90837041f84136f0340000a01801c0440e85d82bbbb9184c, 0x13c0004d06203226c00097034fec4d00011e2404903a12e0004881873a2480008b05224400062e682400008e03623c0008d1160614c88e0002340c6da11a00045ed811a0003108804222c0001a0722200001a0c218800011, 0x1542b78f8ae00018bd78ad000068538aa0000601c8610420a5cef34db1b694c81b074fec0c83c08c0bb9b42df5e169ed70875e04c538001342485188e1210b4520000c5cd85180013c2844882e1440004d83c1420004d846, 0x1780005e7201780005e00e11bc845e000179c705e0001782340771e1780005e018117c745e000179c645e0001160600a71b1780005701a1682e05c8007c2f8d3626b7ee2e0000af110075148b400025c08c1515e000510a4, 0x142278098d600032c678d1000d60c50cf00031c600be11c3240eb73196000628ad6b6324000c515ad846380017e300508fb18a0005708815ff006000017c23848b9217e0005c8bc1222f44705517c0005501617a0005e724, 0xd89baf62aeb4f4ad5822ce5317307200003a2bc5b0e30002e45e87f1c40004f0a11c03840064d5c63800008d1b89206e8001b426c358dc00035c510d9176368000d812423fb58d900031c522081b00006b01a74a35c000c9, 0x37cf8fde1c3792e2f930fa744054000180221e00b05df5fcd39b021db00a76d39d53206c1d415824fed1481985a0f02302ee3e2e07205d000390700e51c80007287f1ca00313e3fd882db8167a608b394c5c71ca00313e3f, 0xe360a43980202f0a36d71937a1f41d71d82bc79148e4e381bb90838e4007b923b80b607800014030038088160f01756d7d202a1cb9fdf5c09ec1523fd10634c123c0dddc8c266e9e360a54cf1973bc778f71ce43c839202f, 0x48161c9f3fc081c9153e502a0000881e02a1e43b824e7fec83907610c0900001803c0543bfafe69cd810ed8053b69cea990360e9fd81985a1182d3da05dc21d78130480000a0180220380a8790ee1f8417afe6808413ed8, 0x70b297905a000c7fbb038000c7fbb827001a2f450e601601ea1026d70bf1472c7049bac8baf2c58d25a5e36c98d033f807000bad3d2b5b9609000010dcc010eb8370cc355cf1590442e9b7b95bebec00f0000220543c81e, 0x67419b2fa40568cbacc00d00033d242ba9ea1980035832e17400689d1791daaecf5e2a756916d6878aade79af38aa3cf05dc5992d9d314c7cd4406ad754574806800f3e03406800012b59abd360ba00004b5835402400027, 0x6c4bbbb6021b98021d70365820a68900e0343194f5a21c9302ca01294d6b4fa01a001ac1a40e400344810dcc010eb81b2c1050d897776c01f45827070169766cf5e391fc8b0b353e4982c4d8ad19c06e320bab19a4a54]
private def c_0_7 : List Nat := [0xe18bf1472c7b8c0340007d4b6b367c87e000d60cf87d00033d242ba9ee1e40007629e18c3c62c0bab192a33a0cd97d200775693c83b00001294d6b6594801dd5a4f40f0001ac1850ee00344ad10e4981650094a6b5a7d076, 0x748b6c2e1dd274f85b0a2c1b7cfdae01e000043730043ae06f448377ae078056d81aad9f6d03e6d6580d8c14dd08b39fc15e681591485908c0bb843dae3ff01f197776c034060e016c1fc3b0e6016b44392600f21f94de3f, 0xe43c839202f37cfdc114080ac0f01d82ee1007800010dcc010eb81b015b606af1b6cfb6b8cf1de3dc7390f20e480783d9b107dba02ca2ce69cfc0f0002c06c7743b64584fdfdbbfe625dc1f00005e06c2a81e03c000df3e3, 0x80a8b1d26e827456ddd81c000043730043ae06c0681c06e1d5cf00a2b20885d36f72b7d7d800d000043730043ae0340f39edd213391eee1a6fc8ac9be0dc0340001e021b98021d7037b606af1b6cfb6b8c87be3a6c78f71c, 0xe7f813d922a0dcfd777723099ba5b3ee82ba56dd88127744e806800021b98021d70360341f874db03578db67db5c678ef1ee39c8790722e480bcdf01c06c181d6f3fc084e81d28b7760f42b80d0006f80d82007815b9fe04, 0x4d8dacbbb5c1f6d850476b176eaddb3e305e3803f812684b2804a539f47596601ca29d375351803c308e655e04000000e0903c00000e0c0380003f8b61c18fc7370c58ebf1475c6024000086e600875c0d80d03e161c982a, 0x5330541a05bfa4fec0c846039730b0a1e9425a87702200003439810dcc0100101f015b636d6890c653d30017e37c678ef1ee39c8790722e480c4390525321ea0a834453cfc2dfd27f60641e04605ce979a73685bebf8ffc0, 0x437300401a0083981f015b636d6894c005f8df19e3bc7b8e721e41c8b920310e5d314c85205e08a8a0eaa313246102200003439810dcc0100101f015b636d6894c005f8df19e3bc7b8e721e41c8b920310e41eb9f852, 0x5321ea0a834453cfc2dfd27f60641e04605ce979a73685bebf8ffc04d8dacbbb5c1f6d850476b176eaddb3e305fd3010650d1401f75e3e208201652eb4f4ad404a539f4759660d4044966204c906a2ca5e16a19c3ba50820, 0x31e08800010dcc010068020e607c056d8db5c6f8cf1de3dc7390f20e44a640b852d130fc194bb19d2848d4c993e4d01100001a1cc086e60080080f80adb1b6b4486329e9800bf1be33c778f71ce43c83917240621cb1f852, 0xdb1b6b8df19e3bc7b8e721e41c8b92031d121c8292990f50541a229e7e16fe93fb0320f02302e74bcd39b42df5fc7fe026c6d65ddae0fb6c2823b58bb756ed9f182fca1a2803904100b2961009044964614a12343524fd16, 0x688a79f85bfa4fec0c83c08c0b9d2f34e6d0b7d7f1ff809b1b59776b83edb0a08ed62edd5bb67c60bf448203a60887007f024d09652c201207b53167316071661d1a2d58861020000040068020e607c050d0dcc010e9817, 0x621eb9f8525330541a05bfa5ebdd2a6c6d6fec0c83ce69cda1684605dc7fe017776c8a5f1e890c653c1034c59401c0902000018ca780d02e1cc0800203e028296e6009b636d299e37c678ef1ee39c8790722e480c43d415, 0x587aef5d78322cd2f4286f625162246d640e0a8005252d052ae303600009c1c767e9a3c8086e6009b636d29925a21d6af8914d34415000003844110000200343980202fb980201f015b636d71be33c778f71ce43c8391724, 0x3e02b6c6dae37c678ef1ee39c8790722e480c43d73f0a4a660a8340b7f4bd7ba54d8dadfd819079cd39b42d08c0bb8ffc02eeed914be3d1201c3f8b61c0bcb160e6650d707db61411dac5dbab05e0887902a06c73563847, 0xe607c050d4599b98021d602fb636d71be33c778f71ce43c83917240621eb9f8525330541a05bfa4fec0c83c08c3826503614bd36bf037000006b48360000815802707016878f7bef8b9fbff805d20400687300405f73004, 0xe3dc7390f20e45c901887d0f5cfc2929982a0d02dfd2f5ee953636b7f60641e734e6d0b42302ee3ff00bbbb6452f8f448200b401c3f827070bc9300726b83edb0a08ed62edd582f0543501b8c29433f45283700004006802, 0x6816fe97af74a9b1b5bfb0320f39a73685a1181771ff805dddb2297c7a241005a00e1fc7032804e0e1792b006f7a09c189045cb8968870760dc00001aea0ec0001001a0083981f014343730043a7b636d25b02fc6f8cf1d, 0xd120802d0070fe38194027070bc9300720fa96c1bcf959808af474decf3e92350fb7a33c9823f07b6b4d9837000006b683d00004006817dcc0100107303e02b6c6dae37c678ef1ee39c8790722e480c43e87ae7e1494cc15, 0x7560bfa64f757008af474da380f46103e000006b283d0000400687300405f7300403e02b6c6dae37c678ef1ee39c8790722e480c43d73f0a4a660a8340b7f4bd7ba54d8dadfd819079cd39b42d08c0bb8ffc02eeed914be3, 0xe60437300400407c056d8db40dd4da4802fc6f8cf1de3dc7390f20e45c90188cf0f5cfc2929982a0d02dfd2f5ee953636b7f60641e734e6d0b42302ee3ff00bbbb6452f8f4485a00e1fc702f24c01c9ae0fb6c2823b58bb, 0xf5ee953636b7f60641e734e6d0b42302ee3ff00bbbb6452f8f4485a5e4ca0038e00fe0dd4d8cf07cac01f8220557a00380004e0e0086e60080340107303e02b6c6da5327596601ca29d379712d10e0ec1f80004009c1c00d, 0xe33c778f71ce43c83917240621eb9ff34533cd82941506816fe93fb85b7a09c02206c350f2c4ac9414c1500004009c1c01001a1cc01017dcc0100f80adb1b6b8df19e3bc7b8e721e41c8b920310f5cfc2929982a0d02dfd2, 0xe69cda16fafe3ff013636b2eed707db61411dac5dbab76cf8c17e893a8b48272f1da3b487035524591c15037045d340e1d157c0f68b0c2054000086e60087586a44a0a61476a8370000403980202fb980201f015b636d71b, 0x32118178c22c208ba683d0387441f8002a86a4a8647d163805b5c807c0000380bc58ce80800d02fb98020020e607c056d8db5c6f8cf1de3dc7390f20e45c901885dd9e1494c87a82a0d114f3f0b7f49fd819078118173a5, 0x6b83edb0a08ed62edd58070540f805e2c674ed9f183fa397a0cf022a303802f0cdca1a2b1f10459d0c76384b0440000800d0e60080bee600807c056d8db5c6f8cf1de3dc7390f20e45c901887ae7e1494cc1506816fe93fb, 0x76cf8e8c19ea280707005eca1a2b259045af0cf6a8530540034480d004043730040e607c056d8db5c6f8cf1de3dc7390f20e4405f920310f50579f8525320d02dfd27f60641e046f5fcd39b42d05dc7fe03a54d8dad14977, 0x440000800d0041cc0f80a04435166689dcc0136c6dae37c678ef1ee39c879072202fc901887a82bcfc2929906816fe93fb0320f0237afe69cda1682ee3ff01d2a6c6d68a4bbb5c1f6d850476b176eac0382a07c02f1633a, 0xc58ce8068170e60400101f01414b73004db1b694cf1be33c778f71ce43c83917240621ea0a834453cfc2dfd27f60641e04605ce979a73685bebf8ffc04d8dacbbb5c1f6d850476b176eac178223acb30150c22c20d80e74d, 0xf809b1b59776b83edb0a08ed62edd5bb67c60bf44e2c0449643fe50d1792d7894218791d85a9d6aa6a5a4e2a6280aae92a244fb56c52076ac2d41b4cba6c5848d19e93e08800010dcc0136c6da5327586a4cb0540000380b, 0xd4c59c0e2cc3a34581e8c203c00367af1c64d0c1b0000ba9528302a00001f6780d02e1cc0800203e028296e6009b636d299e37c678ef1ee39c8790722e480c43d4150688a79f85bfa4fec0c83c08c0b9d2f34e6d0b7d7f1f, 0xe41c8b920310f5cfc2929982a0d02dfd2f5ee953636b7f60641e734e6d0b42302ee3ff00bbbb6452f8c0380b04402529820cb29003b82a04e0e176791f24c1626c568cecc4208360fe381a635c1f6d850476b176eac1781e, 0x411dac5dbab04009c1c0075d9b3c05f91f24c1626c568ce08804a5369996598a400ee0a8208361c01fc0f2be398b0c0e03ea29a9a8c03d18401c00001ac20f40001001a1cc01017dcc0100f80adb1b6b8df19e3bc7b8e721, 0xe3ff00038136b6ebc7dbab6b8568010000200343980202fb980201f015b636d71be33c778f71ce43c83917240621ea0af3ff5e1494c8340b7cd39b7d27f70b40c83c08c0bb8ffc04520bf44ba54d8dadf197776cd707db61, 0x491c47e826cd7295da5894d70c972b49563acbc45682f40b380200002a038010020000437300401a1cc0101703e02b6c71b0a5b6b8ca99e3bc7b8e721e41c8b920310f5cfe0afafe69cd9148340b7f49fd81985a0f02302e, 0xd05b0e23750e04d0845664da3b49950070000500701103000b4500c0c20e41082973bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35e5f, 0x30038060390c20876c6dafa00a5cef3453206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35a54824dcc2ee5f19e9215f4f5190728669d1e22b382569c, 0xe33c778f71ce43c83920160aae487db61411dadad81374a2ec35a48824dcc67fd00fe2d870160598744668040ba9515f4f539432003e7ed8fc0825e88d051181408a08930b4f2966a5776e4ea0626c96ef0070000540a011, 0x14e0583f8390c208414b9de69b636d2990360ea0ac1216cfec0c83c08c3836b6d55aea89895c90140000a01102a06007002d140332fb310c20e41082973bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe071b, 0xdb1b694c81b075056090b6f5efec0c83c08c0bb9b42de3ff038df19e3bc7b8e721e41c902ab921f6d6db0b732c004354e34c81d41a934ed41b5592b365aea8aef010000ca9aa7a0cb78d9a9010001b4b6a34201a0000c011, 0xe480582ab921f6d850476b6b604dd28bb0d6952093730bb97d98a4819fc443f8b61c010f3f6c7e05a200808a8c425015e28ba812286b33daab5d51312b920400001401c06008802d14031988a702c1fc1c8610420a5cef34, 0xed60f02302e6b604dd28bb0d69220ac1216c10c5388a8c425015e28ba8ccc2450d02e0000a00e0220634500cfa00341c861043b636d02973bcd14c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20, 0x750560968a16c29f9b094056122ea01e0000601c861043b636d2990360a5cef34e6c0e9fdc2df5ed850476b0320f02302e65e21084c5503800008818d14030308390420a5cef34db1b694c81b074fec0cf3685bebdb0a08, 0x74a2ec35a54e2210c5392613ed580e6546960784a50d8c5160228ca9ea078000186960e430821db1b694c81b052e779a736074fee16faf6c2823b58190781181701e22d1600f0000300441c8610420a5cef34db1b694c81b, 0xe480582ab921f6d850476b6b604dd28bb0d69220937319ff403f8b61c01752a01002e07b1464068db0d82298b8e0400001801c0e430821db1b6b4500cfa00a5cef3453206c1d3fb033cda16faf6c2823b583c08c0b9ad813, 0xd69b32fa4800e0435ca576962535c325cad2558eb2f115a0bd030453171c0380002803808818d140332fb3101401c308390420a5cef34db1b694c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20, 0x8c0f2094155f8a3ae30100000500701802200b45711019f40538160fe0e430821052e779a6d8db4a640d83a82b0485b3fb0320f0230e0f5e0bb9b42de3ff038df19e3bc7b8e721e41c902ab921f6d6c09ba56c2823b58bb, 0xcd795992b356400780001802205453816d141fc1c8610420a5cef34db1b694c81b075056090b67f60641e0461c0033e800767439b5cb3ec68d1b6a344d76041638070000440c06107208414b9de69b636d2990360e9fd819, 0xed62ec35a6c824dcd2bb4b1280782e81f19e9201072f66021521c9003e00120077a0608000015675a7565b46da207c00011030008060a702c1841c821052e779a6d8db4a640d83a7f60642303c82505405812d70bc98f00a, 0x7f60641e0461c06bda56bc04404015800d7baf1638220000500701103001f4500c0c20e41082973bcd36c6da53206c1d3fb0321181e7af82a0bb9b42d14fc7fe071be33c778f71ce43c83920160aae487db5b026e95b0a08, 0xed1c099868dcd6d5b20157655b5018800d7a04008000030044538160fe0e430821052e779a6d8db4a640d83a82b0485b3fb0320f0230e0d7808808010000060088a702c1fc1c8610420a5cef34db1b694c81b075056090b6, 0x6560d39781f0000574500c662d3322e40536d5f97e6b6600d8000180c3cd39b09307208414b9ddb1b694c81b074fec0c83c08c0ba16faf6c2823b59160620d1a264024c27dab458062003696d46500d00068a019d171ff2f, 0xed60b85d86b4d86b529b5714098e4e0310000500701103005403e8a0181841c821052e779a6d8db4a640d83a7f60641e415f5e1181773685a29f8ffc0e37c678ef1ee39c879072402c155c90fb03e0ac080310146b41b344, 0x7f70b7d78190790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadaa1221380c40512613ed5a2c8310000600a861e69cd84e35407208414b9ddb1b694c81b074fec0c846079ebdad81374b0b5b0a08, 0x6ae2824a03d0000601c861043b636d2990360a5cef34e6c0e9fdc2df5ed850476b0320f02302e24c27dab01c0380000fe2800fa2806031da5b501a157e5e0d80001401c0440c00c07218410ed8db4a640d82973bcd39b03a, 0x4b56da8451407c0000a00e022060308390420a5cef34db1b694c81b074fec0c846079ebe0a82ee6d0b453f1ff81c6f8cf1de3dc7390f20e480582ab921f6d6c09ba56c2823b58bb0d69b31ff2fe04cc042a43d1a07005253, 0x8bc094214f15700fd1384100e0000a80eb2f3d0cf04100000af55de63c0fc0001802ad5830f34e6c27c1c821db1b694c81b052e741d3fb85bebdb0a08ed60641e04605c499ad81374a2ec35a404d810d980850391564a0df, 0x74fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20e480582ab921f6d850476b6b604dd28bb0d7049b9960d140305b07f00e07f5ce2806d9171a03d4801dd942f2d9a029ab34e07d95199b20cb833d2408a, 0x440c01514e058308390420a5cef34db1b694c81b074fec0c84607904a0a838631d2c13e3f466bad3d2b5e92653af2bb5e0a06e5025001b440f81f001b4b23b5403e0000a011030038308390420a5cef34db1b694c81b, 0xc208414b9de69b636d2990360ea097af7f60641e41508c0bb9b42d14fc7fe03921f6d6db0b730ee823b581374a2ec35878d3aa6c1f00bda2d5723b2750617563346a4c02c00002636cad9464507c000070cf490aea78836, 0x1c175632545961981f0000220600a80e0c20e41082973bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe03921f6d850476b6b604dd28bb0d7049b9a400eead01b00b0fa96d66cf30160000c0110040395a039, 0x721841082973bcd8eb0d40a910021000ca1a28820410000440c2f1d141841c821052e779a6d8db4a640d83a7f60679b42df5e0f20a84605c29f8ffc07243edb0a08ed6d6c09ba51761ae09373c7e0980583efa00fc00015, 0x8a4130000180220541c8610420a5cef34db1b694c81b075057d7bfb0320f02302ee6d0b453f1ff81732f30ea6101aa2704a00006007015072184109d119a1121f045000060538390c208414b9de6c13425044000060070a7, 0xbc7498a284e0001181e0e6a84bf0268000220600103f0c3cdb45734ca020321e3707208414b9ddb1b694c81b074fec0c83c08c0ba16faf82a29f8ffc07243edb0a08ed610745c12016c6f75aeb4f41294b5cdbd23c98a070, 0xe3bc7b8e721e41c90148a702c1557882507ee779a01b074fec0c83c08c0bb9b42df5f0578ffc07243edb0a08ed610440b2708704914b5b026e945dbab0d6dcc17a591d61082284cfa00f873542d7013563a8e69667412071, 0xe37c678ef1ee39c879072402c155c90fbfa0c6f2a022198d2a26022000060538390c208414b9de6c12423848d781200000e5a2980394ef0ac0000a80e0fa96d66cee0a4000010110280380c01507218410ed8db4a678df19, 0x82a29f8ffc0e37c678ef1ee39c879072402c155c90fb6c2823b5841d16d6c09ba51761ae093730900881f0e6a84b1c11000028038088180041841c821052e779a6d8db4a640d83a7f60641e415f5e1181773685a29f8ffc0, 0x360e9fd8190781181742df5f05453f1ff80e487db61411dac20b5b026e945d86b824dcc2683e2ce39fe84306361972a0570000500701103009430f36d15cd32808007208414b9ddb1b694c81b074fec0c83c08c0ba16faf, 0xbb08782c800022060308390420a5cef34db1b694c81b074fec0cf3685bebc1e41508c0b853f1ff80e487db61411dadad81374a2ec35c126e60fb5c34b33b4b42c00002206001061e6da2b9a6501000e41082973bb636d299, 0xd64024321b80b40000a0110300540706107208414b9de69b636d2990360e9fd81908c0f3d7c1505dcda168a7e3ff038df19e3bc7b8e721e41c900b0557243edad81374ad850476b1761ad364126e6581660d40a9149a8d90, 0x5eb702d1c756bbac3880bca9f401da5737962c2d000022060010150c3cdb45734ca02001c821052e776c6da53206c1d3fb0320f02302e85bebe0a8a7e3ff01c90fb6c2823b5841824d6db9e1409a15cb38e7644c868b430, 0x220080a8185e3a281c861043b636d02973bcd14c81b07504bd7bfb0320f20a84605dcda168a7e3ff038df19e3bc7b8e721e41c900b0557243edadb616e6823b581374a2ec35a390868a5d59610a415b4eb22044094d6e43, 0xe6806c1d3fb033cda16faf0790542302ee3ff01c90fb6c2823b5b5b026e945d86bd148e728080c878dc20e8b08704914bab6e65856e0520ada7467aba6440882b858fa002d8deeb4f4ad6f0e124e1d9c2c85a0b20000a00e, 0xe41c900b0557243edb0a08ed6105ad81374a2ec35a39102c9d364126e61082284cfa00f873542d7013563b40afb6412704c0000440a01801c0081c861043b636d299e37c678ef1ee39c879072405229c0b0555e20941fb9d, 0x98308838520ada7467aba6440882b858afbf4005eeb5d609309219ecf509740220000080a00e022060270595e20971b8390c208414b9de69b636d2990360e9fd8190781181773685bebe0a8a7e3ff038df19e3bc7b8e721, 0xb8c130000110280080c00e09c1641c861043b636d299e37c678ef1ee39c879072405229c0b0555e20941fb9de6806c1d3fb033cda16faf0790542302ee3ff01c90fb6c2823b5b5b026e945d86b472c9c21c12452eadb982f, 0xe480582ab921f6d850476b6b604dd28bb0d68e593c126e6bc41283f09c164112b5dd61c405fd007dae02634b2878b42965f0440000881814e058308390420a5cef34db1b694c81b074fec0c84607904a0a8e6a84bf1472c7, 0x1cdae1a5eba58e0fd7e03f000060088390c208414b9de69b636d2990360ea0adc6afa8641f8000280380881802a008308390420a5cef34db1b694c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20, 0x74a2edd5b732985a2e304d000060308390420a5cef34db1b694c81b074fec0cf3685bebdb0a08ed60f02302e6b604dd28bb0d69510d2571cd71b5d2fc0980000c0a702c1841c821052e779a6d8db4a640d83a7f60642303c, 0x74fec0cf3685bebc1e41508c0b853f1ff80e487db61411dadad81374a2ec35c126e61343304d0000440c061e680e410ed8db4a679b02973a06c1d3fb85bebc0c83c82a118170a7e3ff01c90fb08704914b61411dadad813, 0x58cce82665f09a0000881801c1841c821052e779a6d8db4a640d83a7f60679b42df5e0f20a84605c29f8ffc07243edb0a08ed6d6c09ba51761ae09373098134330e60ba13000011030038308390420a5cef34db1b694c81b, 0x82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ae09327472088060e016c1fc2680b637cbc110000280600701507218410ed8db4a678df19e3bc7b8e721e41c90148a702c157e803f, 0xd90160000180220541c8610420a5cef34db1b694c81b075057d7bfb0320f02302ee6d0b453f1ff80c18350ea8a815c00002c69d49956d409c0000a00e0220600106107208414b9de69b636d2990360e9fd819e6d0b7d783c, 0x1761ae0aa5b16487b640591311502d0006a6d4b640590000500881801c054308390420a5cef34db1b694c81b074fec0c83c82bebc2302ee6d0b453f1ff81c6f8cf1de3dc7390f20e480582ab921f6b34668448a9d45a92ce, 0x9c0000c0110721841082973bcd36c6da53206c1d41282bcdbd785b531d4763c9313016c00736e69ebf6405913124c2d8000220600a86107208414b9de69b636d2990360e9fd819e6d0b7d7b61411dac1e04605cd6c09ba5, 0x721841082973bcd36c6da53206c1d4158242d9fd8190781187000cf5e0bb9b42de3ff038df19e3bc7b8e721e41c902ab921f6d6c09ba56c2823b58bb0d69b005e3fe5fc0998085487a348484e0ae162e385a0b6d4c4cc93, 0xb53446f85a000006b985a0000440c00e02a008308390420a5cef34db1b694c81b074fec0c846079ebe0a82ee6d0b453f1ff80e487db5b027049b0b730fab359d6b9696cfb5c5193021600001401c060088a702c08b4507f, 0x1997d5d06107208414b9de69b636d2990360e9fd819e6d0b7d7b61411dac1e04605cd6c09ba51761ad244158242d870043452eaf8df19e3bc7b8e721e41c9017cf6269452e3af829dd9f3f70212da094b5c93ac3529e107, 0xaae487d8438248a5b0a08ed6d6c09ba5176eac35b7305e5a17e06490c7343324c4afae82f0000300440a8390c208414b9de69b636d2990360ea0ac1216cfec0c83c08c3828a5c743c53b4167ee04170000140220540c00e, 0x533c6f8cf1de3dc7390f20e480a4538160aa0bdcef363ac1516b85eb8c124e6ac790c15000014022060070150c3cd01c821db1b694cf36052e740d83a7f70b7d78190790542302e14fc7fe071be33c778f71ce43c8392016, 0xe3dc7390f20e480582ab921f610e092296c2823b5b5b026e945dbab0fe1700665f574dcc67fd016c380bba1ed39a0b61f50e0596b42e5350ca502a5c9ba77a18906f092b1563c70a5e6582f0000280380c0390c20876c6da, 0x1f610e092296c2823b5b5b026e945dbab2eedcee4e055445581984958ab1e3852f32c1240064d5589c571dc70c00000a00e02206030f340720876c6da533cd814b9d0360e9fdc2df5e0641e41508c0b853f1ff81c6f8cf1d, 0xcbeae9b98cffa02d87006bd0b9f98269cd87d4329af4092150a621a51819aeb2c50920000a00e02206030f340720876c6da533cd814b9d0360e9fdc2df5e0641e41508c0b853f1ff81c6f8cf1de3dc7390f20e480582ab92, 0x659e822beaa21c02c000140300440a80e0721841082973bcd36c6da53206c1d41214e059fd81907811a0a85e0c1d379b42df5e0bb8ffc0e37c678ef1ee39c87907240aae487d843452d850476b6b604dd28bb7561fc2e00c, 0xe43c839202914e0582a80bcbeae9cef340360ea097af7f60641e41508c0bb9b42de3ff01c90fb6b6d85b98cfe22823b581374a2ec358780fe2d8b005a16417830049e05a0982308bb0c9d92dd7cbb7b75069b0d4cbc14281, 0xe39c879072405229c0b05573bcd00d83a7f60642303c8250541168a0183805b07f09df402c65f098b187301258e02c142bfd8e02c0000e02aaf960ebb050000088140300380a8020180e430821db1b694cf1be33c778f71c, 0xe9bd9e68f890920000c01501c09c1c6d8db40883b92d10f9656a82804400000e1b0500000c01504e0e36c6da9e91dccf1891be0881100001c0579c0cd94c2a4644f1044000088140300381c861043b636d299e37c678ef1e, 0x6c2823b5b5b026e945d86b47202e0937304e0e01124014c6cfe86590928f11f84eb543816e637c8609b42b3a69b9f81100002a0380c6d8db4a6414de81e5d37b3cd13f67b6bb9d326b3e8270000300576c6da5320a4140f2, 0x756dccb22dc5d7baf46e8c0fe04884b1bb01f42f40f20bbe34248000280380880203005403b2703e1841c821052e779a6d8db4a640d83a7f60679b42df5e0f20a84605c29f8ffc0e37c678ef1ee39c879072402c155c90fb, 0xba950274f857c13800001c30138000140220600100ec7e1841c821052e779a6d8db4a640d83a7f60679b42df5e0f20a84605c29f8ffc0e37c678ef1ee39c879072402c155c90fb6c2823b5b5b026e945d86b47210e09229, 0x480900001401c0440c63f0c20e41082973bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35c126e7f40270120ce1380000e02bd36f433a, 0x73bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35a3910202d3641209cc6d08f2fd1990d89314c552383866abd2d2cd7afe06bad163a8e, 0xca01071be43150a58251d119ab3a5f90787c12f63b4c1327d191277643ac8272f009c0000c01114e0581c8610420a5cef34db1b694c81b07504a0aabb503728270000280380881800401d9381f04a08824e3f0c20e410829, 0x698cc72f8240000500881801c0540163f0721841082973bcd00388164fb636d2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ac17b1b423cbf465cd, 0xdb4a679b02973a06c1d3fb85bebc0c83c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243ec21c12452d850476b6b604dd28bb7560bc1163f0920923bd8425cb541100000405403b2703e0941104901609027028, 0x790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35a394d904b1fab51d7baf46e8cb2a3800931bb01f4189b1401bb2d9500d000050088020300540700764e07c12861e680e410ed8, 0x85bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20e480582ab921f6d850476b6b604dd28bb0d68e536595b24c51306cd0480000a00e0220600102200ec9c0f8250c20e41082973bcd36c6da53206c1d3fb033cda16faf, 0xe37c678ef1ee39c879072402c155c90fb6c2823b5b5b026e945d86b00e8e440b274d80903f8ebc862ad89314d07238380240000500881801c00803b2703e08806ab004abc8308390420a5cef34db1b694c81b074fec0cf36, 0xf800582ab921f6d850476b6b604dd28bb0d61ff2802654fa39203280928fcc5a0f09c00000e26092000e31c7c7e0a00001401c0440c0020441841c821052e779a6d8db4a640d83a7f60679b42df5e0f20a84605c29f8ffc0, 0x7243edb0a08ed6d6c09ba51761ad1c84eb256013023c1c01241323f31683c1300002205007018072184108c4560095796d8db4a6414f1be33c778f71ce43c839202f050e779a01b074fec0cf3685bebc1e41508c0b853f1f, 0x5e4ac0120261d764ac02601665846f0499e0be8cf51893e334068000220080a00e0300e430821188ac012af2db1b694c829e37c678ef1ee39c879072405e0a1cef340360e9fd819e6d0b7d783c82a118170a7e3ff000b055, 0xd1a088000140220600100e02a01d9381f04a1841c821052e779a6d8db4a640d83a7f60679b42df5e0f20a84605c29f8ffc0e37c678ef1ee39c879072402c155c90fb6c2823b5b5b026e945d86b47202c21c12452eac1100d, 0x280380c0150040e430821db1b694c829e37c678ef1ee39c879072405e0a06a1d604a29c0b73656a100114440a61476ab4c662bcb2fe8c6360880001801c29c1c8610420a5cef34db1b694c81b074fec0c83c08c0b8620c6, 0x64e07c1282973bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35a391029b0178280458fd790c49a2c6d946cd5afa0f6ab5613f23811000, 0xe69b636d2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad1c8814d8c6d946cd5afa0f6ab5613f238120000280440c00e0040e43082101a350eb007, 0xe6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad1cc12c7ebc8127d0d0ab5f21ecd1c02d83fb4207e0900001401c0440c00200ec9c0f825c7ebc80686107208414b9d, 0xd68e440a6c05e098839e6050b5f6a85391d1023c3561bd5983606dd920980064312dc08140000300386a1d6db1b694c8299a20ec6f826000050070110300080680764e07c1286107208414b9de69b636d2990360e9fd819, 0x5f43b91f86c54b0f0140000280440700203001d9381f04abc8120390c2084068d43ac0a5cef34db1b694c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20e480582ab921f6d850476b6b604dd28bb, 0xe480582ab921f6d850476b6b604dd28bb0d68e440a6c824dcd790264801dc1a328d9ab5f6af480a72381403b3a64d4dda032d58d92db51d8609800001af80ec0001802a038308390420a5cef34db1b694c81b074fec0c846, 0xc6f90c252d752de2c83c4097814ca1ed535a02530072a020a0000140220080701802a0881c8610420346a2cc3ac01d9381f04a0a5cef34db1b694c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20]
private def c_0_8 : List Nat := [0x4c090110390c2084068d459875803b2703e09414b9de69b636d2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad1c881824dcc17e8ce5ebad3d041, 0x74a2ec35a391029b20937304c0a18dfd0068d096585d4a86b7668cf4913d56bed50a723a4435612811f598260000440c0a702c1841c821052e779a6d8db4a640d83a7f60642303c825054090670680000a01103003801015, 0x241818dd7efa096d0f342d860a0000140220600700202a09003b2703e09406ab80c20e41082973bcd36c6da53206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad813, 0x2a1841c821052e779a6d8db4a640d83a7f60642303c04809ba682201ab3003b2703e0955c767c26bad6e73685bebe0a82e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35a39825baf4607f, 0x73a06c1d3fb85bebc0c83c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243ec21c12452d850476b6b604dd28bb756035660d457008812026bd1d37b3e132c817c142f21bf0dc29851daa034000140220380c002, 0xe69b636d2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad1c8de0835f83f822000050088180040380a80764e07c12861e680e410ed8db4a679b029, 0xe39c879072402c155c90fb6c2823b5b5b026e945d86b4a62dcde2391029b2093732c00bebf2590feaa620650c861c037a77556c5113805b7f90a7089528716e461346a5c0f4cb0d0480000a00e0220600106107208414b9d, 0x411dac5d86b4d80bd2caabb7e2562dc8c268645a043e93b508888260000500880202a0600700764e07c128390c20876c6da01a9192d767b0c08814b9de68a640d83a7f60679b42df5e0f20a84605c29f8ffc0e37c678ef1e, 0xc861c037b1400b8a8135909dcd00c89af8d345b5984700a0000a00e0220600ae508661841c821052e779a6d8db4a640d83a7f60642303cf5f0541773685a29f8ffc0e37c678ef1ee39c879072402c155c90fb6b604dd2b61, 0x1a9681132703e0952302973bcd14c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20e480582ab921f6d850476b6b604dd28bb0d694c5ba391029b021c12452eacbbde8ecf6195c0242c238219e37, 0x26a0a00001802a03830faf07208414b9de69b636d2990360e9fd8190781181773685a29f8fd909dcd44cf62a680646a149d1ce2b0654ce04c0000c00edb1b68770d0167624120000280440101802a038038390c20876c6da, 0x3780a5cef3453206c1d3fb033cda16faf0790542302e14fc7fe071be33c778f71ce43c83920160aae487db61411dadad81374a2ec35a394d810e092297560bcb08e0c6f90c132599940a0e993537667a7c826000062654a1, 0xf81c6f8cf1de3dc7390f20e480582ab921f6d850476b6b604dd28bb0d68e60937305e0880282404d5f92c87f99590ce993537689e7cd3c33c50c140050000500880201c0600a8390c208403b2703fb636d00d4b4090110b7, 0x7f3283f841016000070183a64d4ddcf904c0000c01501db636d0ee1a02ccb559d0e4ae0248220000500880e030054010390c20876c6da01a9685b9bc00ec9c0f82973bcd14c81b074fec0cf3685bebc1e41508c0b853f1f, 0x52e779a2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad298b73788e4058438248a5d5b7305e0168a74d04409a6cb284c01cbe84fd68450c61161, 0x8c0b853f1ff81c6f8cf1de3dc7390f20e480582ab921f6d850476b6b604dd28bb0d60352980764e07c12a39824378208b60ff72513ecd651f41a103f0440000a00e0220600a80200ec9c0f82507218410ed8db40352325a, 0xe3ff038df19e3bc7b8e721e41c900b0557243ec21c12452d850476b6b604dd28bb7561adb9b284c01cbe84fd68450cb083f050000010140220600a80e016b301c861043b636d02973bcd14c81b074fec0cf3685bebc1e415, 0x7243edb0a08ed6d6c09ba51761ad298b737801d9381f4729b0146d406874cdda03b260a000018db1b694c8299b20ec770340000500701103000812861e680e410ed8db4a679b02973a06c1d3fb85bebc0c83c82a118170a7, 0x1f6d850476b6b604dd28bb0d6035298b737801d9381fda80d1018400000080a01102a0380c74da280e430821db1b6806a5a052e779a2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b055, 0x1761ad1cc126e60be8a74d0440a12c87fc6f90d84227c6d2f0a18404c01ca7e8220000080a00e0220601c861043b636d02973bcd14c81b074fec0cf3685bebc1e41508c0b853f1ff81c6f8cf1de3dc7390f20e480582ab92, 0xd70d2da4ebac6c03da063701e0000a00e0220600a80207218410ed8db40352d0b737801d9381f052e779a2990360e9fd819e6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba5, 0xe68a640d83a7f60679b42df5e0f20a84605c29f8ffc0e37c678ef1ee39c879072402c155c90fb6c2823b5b5b026e945d86b01a94f668b737801d9381f4729b321636628d441a6373a66ec3fd930500000132703eca3e8342, 0xe6d0b7d783c82a118170a7e3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad298b737801d9381f04a02ce882201fb5014040407d9e6c8ee1662c4058000040500880e0300e430821db1b6814b9d, 0xe3ff038df19e3bc7b8e721e41c900b0557243edb0a08ed6d6c09ba51761ad298b737801d9381f04bb5014040407d37b3cd900a3b8599d116203c00002028044070150300e430821db1b6806a5a052e779a2990360e9fd819, 0x28630a5e0280000440c00204a29c0b06107208414b9de69b636d2990360e9fd81908c0f209415e5e0498db42fa008800002028044070150300e430821db1b6806a5a052e779a2990360e9fd819e6d0b7d783c82a118170a7, 0x6b610d04373027dadd28bb0d6eac03b2747207c1280d3782dd2d2460178fc07a600e408820e43dd689d75a7a56a0a27e99ea29284028ee5996f6e6f6700a0000a00e03000b6c6da5320a78df19e3bc7b8e721e41c901781b, 0xdb4e754c81b075056093fb4520661683c08c0b853f1f00a2e0028000280440101801c0541c8610420a5cef34db1b694c81b075057d7bfb0320f02302ee6d0b453f1ff8005b8df19e3bc7b8e721e41c92092290aae487db61, 0x1fb3f1ff2fe0404746e40026cab6981400003294957e5e04c00002636044000e21c63840380b01b7200780014227802b0b01a000028b917ab480580000a07457a9d00e0000d00500a0000c011072187d7f34e6c0876c029, 0x48e414800120248010810440000132704200007ecf028ca369e28c80d100834b0360780f82003e0006585d0400006e0cb11a0800f8001720680f01e0003706ba570360005c81a020040000cb0ee0640008d1b89000b000, 0xa20004d8dab50138000a21b24102500002a2352604900031456c4c08e00051890126118000d9144458200001720681582b000d2c0d8390780e4000ad0752281e0001b835d3603a000240490940720000132205c0006b8dc, 0xa61502a80002a234458b20a8000628ad89c14c000ad075230270001202302080012028c4002b0003645104103e0007081402c0640f8210440a4170113e99501c8100561002333c03c0f02384909413a8205103c0000ad14, 0x8e08c000d11bacc40f01e00007b2868ad1607c1582905c044fa6540780780003c35ecf420e3607800002b480820002a8410780f0006b80721702484708c1075eebc09ca7c2080011a22c5605c0000e423041d7baf14f84e, 0x1160386685f000054458ea0bc0004580e1881740000e1162379c85c00022c468a90aa0000c08d36c1240008d48c11c000cb02a1f42300002a37046a5b0800032868a03e04415e8b0539a81183c0000e41e65b047c3c20046, 0x2441740001a1ad4802e00008e1542a800c9a5e82a8001b42d021bab08e000628ad14810c218001720680500a000a6c20046a0811c248550b81765305e0be090130610480004888e9ac1840008d04c0980008b04809000015, 0x1c53b832cf00b8174108220230cc11c5b0c810c2e00008636a7f04300028c4a86400022c468b70ba000550a309612c006400b81743206506e0981b8001722a85188b01c0dc1b80002a0396606500028c4809c0c80006c8a2, 0x2e40d0310620005c81a07a0780001e07803c0a6cf02c065940245e40dc0a00007802807ecf03c0514d84008cca3546d31c46242a8370440a408c5b9dd9a82585c0861281b80003c0f007ecf028ca354055312a6c20046, 0x3a53832800c69a641705c00005007ecf03cca3698315e40281b83c03205868989640a6f5433308c1002ae9907b18021c5b866128258001102fc5284a0002480107c086000480921320f4000a21b24981e0001462404f837, 0x960000a00f03db3d79016032ca0056d306212c120dd0b8d3833d04081b03640660d61b03002400007457a980d80004f0a16081ac0000f08c147606c80ca198300670002e45789e1422f40e8600c00005c8bd59c19800047, 0x98209000014046cc72f823000055a602300005012650d15a2c0f82b05204411e5405cc8425eb20cf3043706f6ae1c00a0000742b647070000248480a00de0006e08d4a61b8003560780dc338670002b462c520ce00001277, 0x821d8000156741d40068ad16053e86500560a41c81f04819f3504b875a3d5465f0e21cea16b8c6c1043a00002badc3980002ab2c3880000aca4378000042ac25800d16053e868aca00ac14839047a1e1d65405cc8425eb2, 0xca9b4efeb2ccba070000c50340700e000029f432868ad1607c1582907209033e6a0970eb4786f0e80b83b6810ee76b4c87a0f6d48298240003645111d0f6000518901301e800642c6cd403b800d16053e80730eb8daa16b8, 0xce14f45029ca00ac0f8749de1143b07c0002e417a590ec0005e09111c0bc1780017206822845000054b50740002fc508051e01bc000bf1100145a8670002f4028bf1a414c006360280938880f04602be83560398a9a5b49, 0x1f0378670a7a2814e5005607f4587d0fc11022c5b0ec1443f8801022084180011c208410000035ec4100019231c9b88100032c649a91000001d0aeb261fc000b90341102200001c0556687e0000540c00e3a21f40006f, 0x8e32c458280500002382f18424c0000219623ca188c000060468153722280006f0cfa281488610f6aad388510c0002389e2c221c0006f0ce14f45029ca00ac0f883b1d6243b0850856284300017206821042000057a6885, 0xce14f45029ca00ac0f86e12a2581407c10763ac487610a10ae9007131b3c1a0990680000c13513200045834068000478cb2a82600008815e89c4b00011a0552d0950001504568aca00ac0f88c1260a22043e9740b04a000, 0xed628210340000d0378670a7a2814e8b114100340760ff6484008112c260410850d00004703b130000072d612c0002a0401140d0378670a7a2b2802b03fa2c2144087d62834096c84200408820d0000508c06282580006f, 0xec1fe77d921002044b0981042141a00010c2501a62b0d01bc33853d159401581fd1610a62d8abd12744d89cd700d000018262270000c71924cc4d80017e0148a0680001bc33853d140a72802b03e0d04306812940677de8, 0xf800345029ca00ac0f8530ce1bc1a06e12a1f04988708b69c3a0850d15981a0000de19c29e8b0f820ec48850d026040880c8e1f0000cb0e4204000990d1b3c3400008e0bc9b0680001bc33853d140a7458861141004a034, 0x145788844220c0006e069a2b2802b03f3283b0939430c80488210127c2805fa30200000920a01400001533c20800034d140a40fe8b0d13283b0930f82000486e12d3c0370001960240480011c2466c88000020440647, 0x1100ca4f8540bc17e2d82612db3c1e87b01bb1f645d10d81400001a1ad4cc4b00012423c190320002484809d1100004006e069a2814e5005607e50de810527c2a05e0bf3f62dcee04c20c3b6cf0851000580dba574416086, 0xd16d544409f1402200003a15b234500001ae3713189f000208136cf29e01c0580d0c7720138383134bc4c89b139ac44e800154aac4e000172aa44d80001cae84c80003a0cc198001001b81a68a0539401581f9430c841050, 0x1362735889b001b07bd0a6000060469bb14a000638a4406280000c50a137c4e800196324479600a00004006ed159401581f0a023049887050250210458800cf6a83713a2204fec9016108000d60354d84f800d140a72802b, 0x4e0e04d82fa5e11842851d854e8320a709c2a1a800600c00057a96150000310be8ec29c0001802a4d042800d94034058d1ecda770e87510a2735a0a705e0bc0002f3ec0bc0008e14e29c00001af229c00015d4c27000099, 0x30038eb0330000609c02f0002340c1bc0500034565005607c4309305001a2002f00c0004908f06a0bc000421001b81a68a0539401581fd162304988705025022c40067b576503700e02c0689db901d0500a514c53c78863, 0x10c0006ba3e1000000294b0f0000520c740e1d0006d6daa1b83700015e0755106e0000cc1782806818ca782506a2042104e9f4190000dc11a9802700001cb442100002a6b41a800172068128250002346e0cb01c1e01a000, 0x900000d0d6a601e0000c932a12c0004713c3006495008e0001982f051a2814e5005607f45cfa10619e5088c9bb2ec4e8a5d9e298a78f10c61b83a62a0e01e01be6a13e12cb308010c0a8150001962346e02a05400023979, 0x9e0000c00e3a612c000060c80cc1402a08e12f6b6d50dc1e2c55d21060a80009e142c483c0000660bc1468a05394015e8b0e98ab2107008212c1bd4235e1e02408010c12c000be0c51cc4300001c060e60800002e40d048, 0x2c29ecf08412c3207800023848cd80c80006e0cb11a148290001163c81980001c22c6a02a0000544591a0500034502900c0a0178330541d849cf000c0034565005607c1500b0a7b3c2104bda70fc2782a00028c5504f, 0x581f00000900c0a01981fd1731c4286793e11c3e0980680d4128080ec0000c0153f619c0002a0661743386fb140bc000060540a01985dd140a72802b03fa2c3b0930a53c00488205f0c4224ee1141e28c0470d01f04c009, 0x1075984004710000007015030237a60800000274565005607c05853d9e10825ed387e13c3e0000f802c29ecf0ec12c3b000d159401581f0121140302a0500cc2e82905e1d83449f10421428c5d9f50f8418a5d9e036e8dd2, 0x23c490300600000e82d05a0000f8060660a00487611821c3e02f1001a02ee8a0520aac06500561144286711409b678a629e0347886310409eaf0381382184de1d961d981300011643043000030054f888200131e5d867, 0x500243b08c04d0fa5d02d061b1c3d00301bb035f088006003456500560240302803e09a1f0761192e81802dd8e1e8198870f80bc4002a0ba0a745d8a106296fa14f05818c380340dc1d1a80620062a00180017c18a3e062, 0x34134158001423018402a00025c0d5d70500004d0900d40980009e0d207c0000dd9e11c0180c05a0c363ec00f41082700653797f9780901200001752012000468dc1960383c806000300028a161e01400650d1407c15806, 0x5c1aefeb20d4e0a816750871a902a852054000510d921c0b0000a31202241500013424036828000388718e1b8f4e83e81f000014068031c438c7080c0880243001f04da635f828ea00a810829cbc0af81011cf6024000b9, 0xd7fd44168000120140686f08e00c7101f0a217a1d8280540b31b02d05e08419030da613c0f80003435a8e830000324658023020bc0005018b3b0168001802698302c0001bc0485e08e1461d82800a034018e2c69afb4c829, 0x880000d0d6a321540000900a11c018e205a19436059c6da6c178320891a99005f0f6c8e8c63509e1340000901bb3c378470063880649f09414a2d833115a743c06400c294220001b832c46856066000013250640000280d, 0xbb60a80002a0121bc238031c4386bf08a0801503c43b12c0a01400000a034378470063882885e0540b31b69bd7e0bc193240d727f5204a0a40a8000050de0a4256340aa0a02a80018a2b62885500000c7102f0421102a85f, 0xd761102604c0002e45eac70980005f01a098110000dc1962341f03e0002f80d05805000006ecf08e00c0604d05011832ebed801082700653797f97b2b00c000028031c438c220550501f42f87e0f01fc15083050000280ae, 0x395a00900000c710e308e03402ecf01207c030220998d32002de1a1b017859061a6c2104b065b4c26e9d09e20c2004e00c0001d0ad934138000d812f53426800d9e00c710e31c203009ed30638a1a20100500fb4e8e6, 0x11a0d80e800020033e8745c7fcbc0901eed1c0b14640d1acf0608100002f45c89e1422bc0e812024000110031c4030230400fc0a01eb53fa010c06f2f66007c1681f0002b41d49305a0006b8dc48607c000160320267980d, 0x2c0640482f03a21428e9d5374eb67e4506c01c05b5507a0a815000004c781e8000740682d8360002a8518b91242c017800006033a2812ed00f80900003e0880180cfa00401a0160320240ee9d53791541b5505a0006e0cb, 0xa81e2e4007d9e1314d83ec801135cb5606e121a581b05e07c0003a15b2641780005a07c110031c438c7080c0680ab2f8d10880bc1b0040540005c81a0080100000e58c0d8000c50341681780003e088018e21c638406043, 0x3e000010dc46c0b40002a03e018018e31c202c29ecf08412f69d3b09e20e1f84a91769c1302600007c030031c438c7088a0801503c5c81075fc2504587d8281302a000018018e21c63840602203e0b4090340540284a88a, 0x52048267d0c800780f80000638c710e100c09ae4007d9e20c1503403e1183f02d03e0006588e05a0b40001501c0627cafa0e44d70574d077834eb02d0000a80f806006388718e101972003883d9f5fd4d84a05a26422d9d, 0x4dcbc170610540580c82d092062788060000380c1ca0300000c13005a000072b00540006c90104c0000300b03e1331a00700007c030031c438c70dc800e20ebf8290998d00300000c00c710e31c2030135c800e20ebf81f, 0x1a02c000021b88d00580000e0a42663400e0000309300638b6783300e1331a00700000c7100612614b4e80c06a38c7082105c0acfa00700000c710e31c20300f80601614f67842097b4c1a84f00e084110290570fc089f4, 0x521332000d0840d40580afa0d381403ed81b200206b0d971c0200005200c0784cc8001f678061263887080c06011c40835014d3805fd00500fb606c80081af0500d0000a40180f0999000600b03c0640481dd3a1182007e, 0x180580c80903a0240000301803f678061263880203306a0282969d1c6387e802b07c1101080bd721202662e69790006b560780dc0c00b0002b462c58030000510aa198034000c71487940580000603c03ecf1c438c7080c, 0xae0300003a15d63005800144364848090002405188400e0006e08d4a8018000b90340fc0200000401001000c81a959100400000c7100612603c038040a402c04f2f0240440800300002c0180fd9e018498e20080cc2969d, 0x29f431b1da039900008290e201000800006090079da0b801767814e22388718e1fa1900010220520bba80390099534a07500cd09978070121040580c01a03800801000007118010000396100e000054072be01a0006281a, 0xfa18d0ed013da60c595628cb6d2c0db44bfba9f2b75063ac7334e2e1a2080018030003140d0170060001200f0460280a0010e797c0105c3b41df63ec80cc1ac36060002000167510b2198360600040001200fd9e388718e1, 0x2000008030100040000104a00c0000107000800014002004007d004803f6780104200c01032cbe1c59f6b90020001200300400410814e2203c1180acbba6d8e32c3b58d72034e0040000082104803f67814e223881180a, 0x800827]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 666115 707360 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3502 106 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 707360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
