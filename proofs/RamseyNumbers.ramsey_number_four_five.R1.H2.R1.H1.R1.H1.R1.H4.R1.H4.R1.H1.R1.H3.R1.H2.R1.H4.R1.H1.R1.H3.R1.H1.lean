import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 842400) = true := by decide
private def ptags_0 : List Nat := [0x3a0630002e0630002b0630000f063, 0x1404e08b0002f163000780630006c063, 0x1803538b1001d38b0c01728b1c05518b, 0x5d471000514710004947101401748b, 0x518710004d8710005d671000496710, 0x5dc710005da7100051a710005d8710, 0x5e071000520710004a0710005de710, 0x526710005a471000564710005e2710, 0x5aa710005e871000568710005a6710, 0x5dc81000498810005d4810005ea710, 0x5e0810004e0810004a0810005de810, 0x526810005a481000564810005e2810, 0x5aa810005e881000568810005a6810, 0x4d8910004d691000554910004d4910, 0x564910005e2910004e0910004dc910, 0x568910005a691000526910005a4910, 0x564a1000518a10005aa910005e8910, 0x568a10005a6a1000526a10005a4a10, 0x5a4b1000564b100049cb10005e8a10, 0x49ec10005e8b10005a6b1000526b10, 0x5a6c1000526c10005a4c10004a0c10, 0x5e0d10004a0d100049ed10005e8c10, 0x5e8d10005a6d1000526d10005a4d10, 0x4e0e10004a0e10004dee100049ee10, 0x5a4e1000564e10005a0e1000520e10, 0x5e8e1000568e10005a6e1000526e10, 0x5a6f1000526f10005a4f1000564f10, 0x5a7010005a501000565010005e8f10, 0x45c61800458618005eb410005ab210, 0x5a461800564618005e261800460618, 0x5e861800568618005a661800526618, 0x4d481800454818005ea618005aa618, 0x4e0818004dc818004d8818004d6818, 0x526818005a481800564818005e2818, 0x5aa818005e881800568818005a6818, 0x5e291800460918004dc918005ea818, 0x5a691800526918005a491800564918, 0x5ea918005aa918005e891800568918, 0x5aaa18005a6a18005a4a1800456a18, 0x5eab18005a6b18005e2b18004dcb18, 0x5eac18005a6c18005e2c1800460c18, 0x5aad18005a6d18005a4d18004e0d18, 0x560e18004e0e1800460e180045ee18, 0x5aae18005a6e18005a4e18005e2e18, 0x5e3018005aaf18005a6f18005e2f18, 0x5ab018005a7018005a501800565018, 0x494520005eb418005ab218005eb018, 0x518520004d85200045652000514520, 0x5a0520005205200045e52000598520, 0x526520005a452000564520005e2520, 0x5ea520005aa52000568520005a6520, 0x49a720004587200045672000494720, 0x5e2720004607200049c7200045c720, 0x5a672000526720005a472000564720, 0x456920005ea720005aa720005e8720, 0x5e2920004609200059e92000458920, 0x5a692000526920005a492000564920, 0x5e2a20005ea920005aa92000568920, 0x45cb200051ab20005e8a20005a4a20, 0x460c20005e8b20005a4b20005e2b20, 0x5e2d200059ed20005a4c20005e2c20, 0x45ee20005e8d20005a4d2000564d20, 0x5e2e20005a0e20004a0e2000460e20, 0x5e2f20005a6e20005a4e2000564e20, 0x565020005e3020005a4f2000564f20, 0x554628005eb420005ab220005a5020, 0x564628005e26280055c62800456628, 0x568628005a662800526628005a4628, 0x49482800454828005ea628005aa628, 0x51682800456828005d482800514828, 0x51a828005d882800498828005d6828, 0x520828004a0828005de828005dc828, 0x5a482800564828005e2828005e0828, 0x5e882800568828005a682800526828, 0x564a2800518a28005ea828005aa828, 0x564b280049cb28005a6a28005a4a28, 0x45ec2800568b28005a6b28005a4b28, 0x564c28005e2c2800460c280049ec28, 0x5e0d2800520d28005a6c28005a4c28, 0x5a6d2800526d28005a4d2800564d28, 0x4a0e2800460e28004dee280045ee28, 0x5a4e2800564e28005e2e28004e0e28, 0x526f28005a4f2800564f28005a6e28, 0x5a7028005a502800565028005a6f28, 0x49673000454730005eb428005ab228, 0x45e7300045c730004da73000518730, 0x564730005e2730004607300059e730, 0x568730005a673000526730005a4730, 0x598a30005ea730005aa730005e8730, 0x5eaa30005e8a30005a4a30005e2a30, 0x45ec30005e8b3000564b30005e2b30, 0x5a6d30005a4d30005e2d30005e2c30, 0x564e30005e2e300055ee30005e8d30, 0x564f30005e2f30005a6e30005a4e30, 0x5a503000565030005e3030005a4f30, 0x5e2a3800596a38005eb430005ab230, 0x45cb380051ab38005a6a38005a4a38, 0x5a6b38005a4b3800564b38005e2b38, 0x5a4c38005e2c3800460c38005e8b38, 0x5e2d3800520d38005eac38005a6c38, 0x45ee38005a6d38005a4d3800564d38, 0x564e38005e2e3800460e380059ee38, 0x5e2f38005eae38005a6e38005a4e38, 0x5e8f38005a6f38005a4f3800564f38, 0x5a503800565038005e3038005eaf38, 0x5eb438005ab238005eb038005a7038, 0x568a4000526a4000564a4000458a40, 0x5dcb400045cb40005dab40005e8a40, 0x5e8b4000526b4000564b40005e2b40, 0x526c40005e2c4000460c400045ec40, 0x51ee40005e8d4000526d40005e8c40, 0x5e2e40004e0e40004a0e40005dee40, 0x564f40005e8e4000568e4000564e40, 0x565040005e8f4000568f4000526f40, 0x5e2a48005eb440005ab24000569040, 0x5aaa48005e8a48005a6a48005a4a48, 0x5a6b48005a4b48005e2b48004dcb48, 0x5a4c48005e2c480045ec48005e8b48, 0x5a4d48005e2d48005aac48005a6c48, 0x55ee48005aad48005e8d48005a6d48, 0x5a4e48005e2e48004e0e48005dee48, 0x5e2f48005aae48005e8e48005a6e48, 0x5aaf48005e8f48005a6f48005a4f48, 0x5ab048005a7048005a5048005e3048, 0x564b50005e2b50005eb448005ab248, 0x568b50005a6b5000526b50005a4b50, 0x5e2c50005eab50005aab50005e8b50, 0x5a6c5000526c50005a4c5000564c50, 0x5ab250005aac50005e8c5000568c50, 0x5a4d5800564d58005e2d58005eb450, 0x5e8d5800568d58005a6d5800526d58, 0x564e58005e2e58005ead58005aad58, 0x568e58005a6e5800526e58005a4e58, 0x5ab258005eae58005aae58005e8e58, 0x5a4f6000564f60005e2f60005eb458, 0x5e8f6000568f60005a6f6000526f60, 0x565060005e3060005eaf60005aaf60, 0x569060005a706000527060005a5060, 0x5e2f68005eb460005ab260005ab060, 0x5a6f6800526f68005a4f6800564f68, 0x5eaf68005aaf68005e8f6800568f68, 0x527068005a506800565068005e3068, 0x5ab068005e906800569068005a7068, 0x5e2f70005eb468005ab268005eb068, 0x5a6f7000526f70005a4f7000564f70, 0x5eaf70005aaf70005e8f7000568f70, 0x527070005a507000565070005e3070, 0x5ab070005e907000569070005a7070, 0x5eb478005ab278005eb470005ab270, 0x910620108906201005eb480005ab280, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109446201, 0x91882010bd862010bcc62010bc86201, 0xb1882010a9882010a18820109988201, 0xbd882010bcc82010bc882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd8a2010bcca2010bc8a2010b44a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010bccc2010bc8c2010b44c201, 0xb5222010ace22010a4a220109ca2201, 0xbc883010a48830109c883010bce4201, 0x91ca3010bd883010b5083010bcc8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xacca3010bc8a3010a48a3010b9ca301, 0x9c8e3010ac4e3010bd8a3010bcca301, 0xbcce3010acce3010bc8e3010a48e301, 0xa4a230109ca23010bd8e3010b50e301, 0x920c4010bce43010b5223010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xa49040109c904010bd8c4010bccc401, 0xb5104010bcd04010acd04010bc90401, 0x9a4e5010924e5010bce44010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xa48e50109c8e5010ac4e5010944e501, 0xb50e5010bcce5010acce5010bc8e501, 0xa49250109c925010ac525010bd8e501, 0xb5125010bcd25010acd25010bc92501, 0xace25010a4a250109ca25010bd92501, 0x9a50601092506010bce45010b522501, 0xba506010b2506010aa506010a250601, 0xbc906010a49060109c906010ac50601, 0xbd906010b5106010bcd06010acd0601, 0xacd26010bc926010a4926010ac52601, 0x9ca26010bd926010b5126010bcd2601, 0xbce46010b5226010ace26010a4a2601, 0xa25070109a507010925070108a50701, 0xa4507010ba507010b2507010aa50701, 0xa49070109c907010b4507010ac50701, 0xb5107010bcd07010acd07010bc90701, 0x9c927010ac527010a4527010bd90701, 0xbcd27010acd27010bc927010a492701, 0xa4a270109ca27010bd927010b512701, 0xac528010bce47010b5227010ace2701, 0xbc928010a49280109c928010b452801, 0xbd928010b5128010bcd28010acd2801, 0xb5228010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bce4801, 0x7a88311072883110bce49010b522901, 0x83c83110730831106b0831107ac8311, 0xa39431107354311083ca31106a8a311, 0xa4143110a3d4311083d43110bb94311, 0xa4163110a3d63110a3163110bc14311, 0xbb983110a3983110a35831107358311, 0x728c4110a41e3110b39a3110a39a311, 0xab544110730c41107acc411062cc411, 0xb3d44110abd44110b3944110ab94411, 0xabd64110ab164110b4144110ac14411, 0xb3584110ab584110b4164110ac16411, 0xb41e4110ac1e4110ab9a4110ab98411, 0x83d45110ab945110ab5451107354511, 0xab985110ab585110ac145110abd4511, 0x73546110ac1e5110a41e51108b9a511, 0xb3d46110ab946110a3946110ab54611, 0xa3544190ac1e6110a41e6110b414611, 0xa4144190a3d44190bb944190a394419, 0xa3d64190bb16419093164190bc14419, 0x728e5190a41e4190bb984190a398419, 0x82ce51907ace5190828e51907a8e519, 0xab545190a35451907354519083ce519, 0x83d45190bb945190ab945190a394519, 0xa3d65190a4145190abd45190a3d4519, 0x73585190ac165190a4165190abd6519, 0xab985190a3985190ab585190a358519, 0xa3947190a41e5190a39a5190bb98519, 0xa4147190a3d47190bb947190ab94719, 0xa3987190a3587190a3d67190bc14719, 0x72906210a41e7190a39a7190bb98719, 0x82d062107ad0621062d062108290621, 0x7354621083d06210735062107310621, 0x7358621083d662109316621083d4621, 0xac148210b3d48210ab948210bb98621, 0x72927290ac1e8210ab588210b414821, 0x731272907ad27290829272907a92729, 0xabd47290ab947290ab54729083d2729, 0xab167290b4147290ac147290b3d4729, 0xac167290abd67290a3d67290b316729, 0xab987290b3587290ab587290b416729, 0xb41e7290ac1e7290ab9a7290b398729, 0xab949290a3949290ab549290ac5e729, 0xac5a9290a3989290bc149290bb94929, 0xb3948310ab54831072928310a41e929, 0xab168310b4148310b3d48310abd4831, 0xb41e8310ab588310b4168310abd6831, 0xa3d49310ab949310a3949310a354931, 0xa39a9310939a931073589310a3d6931, 0x62d28390729283906a928390a41e931, 0x83d28390731283906b1283907ad2839, 0xac148390b3d48390abd48390ab94839, 0xab588390ac168390abd68390b414839, 0xab949390a3949390ab5493907354939, 0xa4149390abd49390a3d4939083d4939, 0xabd69390a3d6939083d693909316939, 0xab589390a358939073589390a416939, 0xab9a9390a39a9390bb989390a398939, 0xab949410ab549410ac1e9390a41e939, 0xabd69410ab169410abd49410bb94941, 0xbb989410a3989410ab589410bc16941, 0x4a182000421820003a1820ab9a941, 0x6a182000621820005a18200052182, 0x639820005b9820005398200043982, 0x5c9820006c182000541820004c182, 0x4c2020006e182000651820006c982, 0x6ca020005ca020006c20200054202, 0x432820003b2820006e20200065202, 0x632820005b282000532820004b282, 0x63a820005ba8200053a820006b282, 0x6ca820005ca82000542820004c282, 0x543020004c3020006e28200065282, 0x653020006cb020005cb020006c302, 0x5cb82000543820004c3820006e302, 0x4b90a0004390a0006cc0200065382, 0x4c10a0006390a0005b90a0005390a, 0x6c90a0005c90a0006c10a0005410a, 0x4328a0003b28a0006e10a0006510a, 0x6328a0005b28a0005328a0004b28a, 0x53a8a0004ba8a00043a8a0006b28a, 0x5428a0004c28a00063a8a0005ba8a, 0x6528a0006ca8a0005ca8a0006c28a, 0x5cb0a0006c30a0005430a0006e28a, 0x4c38a0006e30a0006530a0006cb0a, 0x6cc0a0006538a0005cb8a0005438a, 0x521920004a192000421920003a192, 0x4b9920006a192000621920005a192, 0x541920004c192000639920005b992, 0x651920006c9920005c9920006c192, 0x6c212000542120004c2120006e192, 0x6e212000652120006ca120005ca12, 0x653920005cb92000543920004c392, 0x53a1a0004ba1a00043a1a0006cc12, 0x5421a0004c21a00063a1a0005ba1a, 0x6521a0006ca1a0005ca1a0006c21a, 0x5cb9a0005439a0004c39a0006e21a, 0x5cba2000543a20006cc1a0006539a, 0x5432a0004c32a0006cc22000653a2, 0x6532a0006cb2a0005cb2a0006c32a, 0x5cbaa000543aa0004c3aa0006e32a, 0x6cc32000653b20006cc2a000653aa, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0x5540000033400000204000001f4, 0x584000005740000056c00000564, 0x5bc000005a40000059c00000594, 0x68400000674000005e4000005d4, 0x774000006c4000006bc0000069c, 0x7ac000007a40000079400000784, 0x9940000089c00000894000007bc, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0xb0c00000b0400000af400000aec, 0xb2c00000b2400000b1c00000b14, 0xbcc00000bc400000bb400000b34, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xff400000efc00000ef400000e7c, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x11940000118c0000118400001174, 0x1214000011c4000011b40000119c, 0x133c000013340000132c00001324, 0x135c000013540000134c00001344, 0x138c000013740000136c00001364, 0x13b4000013a40000139c00001394, 0x13d4000013cc000013c4000013bc, 0x13f4000013ec000013e4000013dc, 0x144c000014440000143c000013fc, 0x146c000014640000145c00001454, 0x14b4000014ac0000149c00001484, 0x154c000014f4000014e4000014cc, 0x15740000156c0000156400001554, 0x15bc000015ac000015940000157c, 0x1604000015f4000015dc000015c4, 0x166c000016640000165c00001654, 0x16a40000169c0000168c00001674, 0x16e4000016d4000016cc000016bc, 0x172c0000171c00001704000016ec]
private def c_0_0 : List Nat := [0xab9546b0553abd5f218c593e75f40024045886a3bd7c0009251aa238ef57800551a9d54400535ab95700055eab9570005188a714c001fc9195eabd800a6b12abcc7941726e4ea3eaf400237c6d4315e40022b9152311548c, 0xafc001212449554f8000054470c52321a95b2ad21525001486494920012724d49d47d48c00523a4b0ac0052100c0180052391d4969300600146229c2bafa0140300500146229d3e00b4da9cd3d00a0029ad36a6c00290d35, 0x5113f80001d042a1d428719c80000ea869960000ea850760012bccc9b93927f03b962b000e8d42b69c40e80018a42c912ad9620012bcbba160ec480e04ba0ec004b199695d2b80046c92ebf4578b07eabf80085e9291b416, 0x9ae0000eccdb0e0000ea87b0c0000ecdb9b60012bcb39660012bcb29640000ea67b0a0017097d5e0bb2c1d8400056ec0582b06000d4581b040018730c34f6040015b0ed42d4dd800002ee85aa4a160005d0bb54d42c0001d, 0x64424ac7800564a3c3c58e00095c6a2ad2b73714017e5dabbcbed8d00095c6a58c0000753cd8b0009892d8c6b140013acd6b120000ea754ea0012bcd49a80000ecd19a20012bcd99b20012bccf99e0012bcceb100000ecd7, 0x4c5616c35879af6226c4cf9b33466d4d39a9356c4d8a2a2b56c5952194a553229ab196355828c0f163ac7ccb4b49bac803fb221e487299b240013125b21839974591000afd6dce403e0bc18afbb20000118335e81041f2eb, 0x556b68730424e96600001d9bb37400595b2d65ecc4b29672d13bd992216580001d4f16640001d4ee9dc005954cd6143dd9800007533266000075405970000753fd96000076ca595000a2143071b280012b8c5b260026da5b, 0xb316693a2814babbace1cbb36c00e52fc63407842a7d4ca9a03c59b0009766e2eeb34a2140a74064bd0202e5b36c00e52b55f83880f3225ae24132a680f1670001a72bebf18202e1c49cacd8000e20901a2866000cacd000, 0xf01e94e28500069ecf2bf25243d6759f000b6d7b15db3c0001701e5f967400257351669440325e8096c08d44e36701f2fc50a0794280005ca154303e064b657a161b380026e598b34a213a59b0643917a27307d66c004dc, 0x2fca72cd0005debb4bea9c00095cd4025b0235138a5d2c656ecda85556b693fb091b40913a285001370200e54fe9683e27f00095cd45811a809538963b36bba6e59a510a04192f4080a16cea7db3ebf0e53002beaf087a63, 0x9be0000ece29c40018758c0e4a16d104057cbd4193002520d13e2c82a5688000724e366942d9fb420cad10005dcaf57a4dcb30c26d007150ca24180215fd684004dc510a04afafe24a0c16327b2a5680002f45b2586cf800, 0x6001041f5a5b4d664882d3590546d28009c3380914de59f6148707b525698002579c13800001d9c33840059753938a6fb1a9c672ac2b1b0f60c5535a4b4a0026ed97b473783ed85b480012bcde9bc0000ea81b460012bcdf, 0xa16c158db5600153aa39641da59cb4b5400155da6b0c9d12eda8b313855fce019737949d0bb52002d32734ec9d2c58c9b500000ea764ec0006b8d94e769c005860761c6d30009ba0818758cb45636cba9cb349c419af4, 0x7c399385af2beb997097eb600012e2700f16bc002f557c48ed7000b4c0fed6800b596981f83162d6b0002dc4c762e70dac1136a8490876296b0002dc62cc76d609439421d8daa39c01da6f4ddb580018b31d12821d53dac, 0x218b7e5e8009792f65e00098242e6029797e1da5e4bdb620000ecbd97a0000ecbc9780012bcbf97e0012bcc09800017bdab5b8c598edad9fc98ec5894b542485d29353ea96594b396856c85a7c59a1c811dae2476192db0e, 0x5729cc3d0e4b54c88495b20000753f27e00162e70a639fd6c2d62f7b56b701859f6380fa703223e22495f307040c025e8724f842c892eeb4657ed9000b56afac6da49836c6605ae97f2f03b4bd4de319462b420f2f40017e, 0x96737c0010bb64b725b8335f16cc002579636c80058b4c642e715a3b34bb8af87a57f6aad60ba244a9671db0000bded5dacb616cad35ad6447c41eb07997390100306016b0005ac5b93f931d8bb656183927c21764ed1a7e, 0xfaba1378953e43959128b1c36d40001d4cf6d00008d10a99d338004c73f968da41240f9915b0000b027f2d1b589f0198235e96900058b4c73fac9db04e2b703903324561a6fb1c634082d20873956cd8dcb61132d551cb2, 0x20d6b9462b420f6dc0058b4c761a7f0201756d8a959357aa481f5b512a2ed912f5518230950e26316d8002631753fac32d1b4825ed603eb6abd419b221b0234712ba52f6b95a2a820e43137db600161a7f03e4b89c05d15f, 0xb580cd600724c76dec65b8590439550c804aae8650e24b69bd3807d04a000f8abe5743892e2704e824812a620fab697408d0f4a9c128002be9c06c0e25756e0004fe5a36b019ac00e5609872f857cbd4afdb4b6c9c14ba5b, 0xbd15e83024eb86dd0009c93f931db00836dd7a033060c76dc087b720015bab91b16e0002571c16dc002579db3b40001d9d73ac002579d13a00001d9cb3940001da0d41800257a134240001d9e33c4002d16447c567cfe, 0x9fcc3278d88b0f306604bf9793ca85509a1141a72ce79d13a6754eb9d93b53258652696ed7daa52e544632635196dc83ad1b5825019b225687c6d75af0013927f5b92a232e78270b5f3bc8895f4d96e81f041644ba070daf, 0x50a9913da83b0168d3f10f9be0027f5860e4a0d4210f5060027f4df4f81c812d8604a0027f07204162d31ac0b60b46d25ac07c0cd911f104aba56c2e8b545f8b1889538af97ab006396d2db5af04a0014a95bb04c35874e4, 0x51aac864da4001664882d3590546d1000b2cb756e8005bb6013f02061d68ac658d4e20cd7a04107cba56e800b34bbac00009bb696c35a60e4a16d115e53969d550325bab6955da9b1839ec4025b0f37ec9add0013fac3072, 0xb125446358b528afc1ea5812568800585a176943c89554ea345d28f52832c64aceb4e001532a4175694005864e20cd7a03eb45692c287b54ca905d5a20009c419af4082ba5874b29672d65b5b396eb3c4290e524b203c90f, 0x222ac975da93e2bd6d3800b0258ec62eb1c4ac0ae07753aa305dda900039465ada564446d38006456194a2bf590094f883162a2313125b19569000271066bd020d8607cc8974b0eb449bed3da4b0f66667cd19a534e6a4d5, 0xb19634ada71066bd18004107cc8ad12aab4969d315b44de3956d2be59c7284608d5f8a3c6a8c9575690003225d2c3ac65b412a7c550aeb0fb6d00032257cb3ad9da921f6d0001635d2ac83e96221ea52d980025369d37a5b, 0x13fad34cb07e0f5915b90013c14bdb6001622c3cc19812fe5e50aa133c679508a0d60c428905b96d0002ddb481cad3cf1b10c3a60d87041302855a697f4265e4f2a1141ad94df4f96900058c2b69c6d38005bb6181030e, 0x5321eadf000b1161d6ecc19812fe5e50aa133c679508a0d6cad24cb9cb39e744e99d53ae764ed9dd3beda5b63516567f5b95d6afedd95121a9895f2f05ceaa04895e54e9b83d0d9b796f40029a51e31ede00003e0bd7b5bb, 0x12f679750311183955b5c20013fad303fb2aac46ba5a4dd6444b87b5d1704002f05ae57ad72e63e5700002ad9fd69a65d952a29895f5be56431d5d2b051835c3ba6e4de578732f6b760c55a2e13976fc0010d5e0ac087dbc, 0x9e5422835b2b4932e72ce79d13a6754eb9d93b6774efb696d8d44feb4d656dedb7b7ea515f83f07b702e1ab20f05f553a8c4de1e8632e84c425ede800b2b3fae095e4dc35d5d1064df708862beb860015d5a62fa431315bc, 0x13fad34cb12ebdadd831118b5d5b0e1b8a002caabab156f146a6e9fd7143d5c657c25ee12ea4de396e100021831937dc6001699548315ec0fc4bae857c432e28002c208c6ca6eb88002c45875bb306604bf97942a84cf1, 0xa0e242dcaf605e0c58cd0900165533585177420001a8b4932ecacfe5bb39678d8898361e6050a97f4265e4e79e53a2844e9a0d6ca754eb9d93b6774efb68992db5bd2c3711370d75756f2c55c2b8aafad71515aeafc1ecee, 0x57ebd8a8dbf05e98979091b7e0015d0d74dc5792d28c5613fad359507f6f547d911cc1ed37dbd0001e2e0ab2b7a0027f5a69976555f2f5b5c544e5a9457e0fc1eb125aebc818dc6b86ae15d0d7a140027f5a699742042d06, 0x5eb6fc0010f5281eae1000b1c41937a5b0ef704004cbb2b3f95faf605f6fd5f2f52536fc005bf4c496c658e1564a3d6b878b7e0005d09151eb5c830774df6fc00595a156fede58a12eafedf0c7565428004cbb2b3f9465bd, 0xb2a9decc952b840027f5a6b2b4296b297b7eae9584ba1af639370c92bca515f8ba07f6153125b5b12ca598e6062bd5741cb220c7169cb996b2e25b50a00132ecacfeb7e0f6dcdc15e0b5caf02f4dc35d46dc25ccb8cf91cb, 0x3513bac658d2b7426855c2b65701312beb86bd98e5bd250b740026112b32e7f03d12eb314a28fb7a31ede8009fd69a6582f062c66e1800a133fad34cbb2a548952615eac6c18af66380f6dc8883e4a9d665bdb81706e0000, 0xb800016d2f52b96440025b1cd61a7f03fb7a988865915b448c951cb624a555a031194c0171a61350b743ca9f56800265cfe03f392d303f07ac12de800b72bae85000b273b94acee00036ec630d9c8b75874ee001692caadd, 0xb64c365bd0a00132e7f592b0b2ca59cb596c96d315860f14295a2dbb2170c65db2564a5473db71b763181ab40001e2854fe4b698ac35bd07e2498f5b755b63ae08e6974ad15dd91254a56e030e96f2e25cab40006a16eb07, 0x4b73fa772b020ca3d782b20f532d314e403ea44050ca21c9ba85000522c3d85d8c51aa9d3125b53e368d458e588ac00500a00095c0500a00096ec94fe9dd616594b396b2d9312b4b1c32e85294b7aad0000cb57ea6a720da, 0x52ea42d901fb872dd7d2b400096ec94fe9dcab665a62b0cad1782b0b1441947ab20f542ae2dc75aeaec6adbb07eb2c87dbf5903288726e56800265cfe07a3855faf62224a56d5c700132e7f29f52235487abb57e0f6e2800, 0xb1542a850004b764a7725d568ab419d859652ce5acb64c43557ca9552e08ee0da2600b7c17d0a0016c8954b75f2be4002ad4baac14658e196afd4a0e60f1646c792a592be800592b0b2ca59cb596c96e7f4cb9dcad14658a, 0x51eacac72f95e0a543d5a453e394002ad06761ac7da2600bf17a2aa06272872b1507c39400023040c3ec78004b764a7725d568ab419d86a1563d7b30007e0f410304a14000178315f8bec1058f00096ec94ee56898ac32fa, 0x1c363d85af496f2e01f4b95e60c57cd8a20cb115c0ca1c2001464ba5f2002724ee4baab4199a75f2a5411af40820f9912f360e0c4f88e1b3cac0708004b764a772ad4baad2c2cb29672d65b262b0d42872afab144186aa5f, 0x7c546cfac606408177aef00095d5eaf49b9650392855dd6846a4ce61ac3a6695fb40315778214f6439778009b8a017880096f3d578cf11cb3cd620004af3d07280056964ac2cb29672d65b25b4c561a7725d55a0cc72ce4, 0x3e22456daeb5a256c930c9b62acc924b7000b02d4abe3e22456daeb5a21f8930c952e49063ab35f4001604df9fc99177a71509632c130d040c318715d2bebc17c80058137e7f583b00bbed190f5de0016059a5e2a1567ad6, 0x1c4be18e31a59cc815d2b09dc72864d04636b6931cf40ee2267faa3a02be800257a053fc00257a073d00001da0b3b80001d9ff2dc00322b469c13159959eb017d26f20d2dd5f2da1b436ed59cb600ae8460c94c6be8002c0, 0x6608d7a0410176c146297b15408004fe580be4118729beb7019af407cb3d912e921f68d382eb5f4324711f1196ae92da6fb196a6c42f5b0e4a57187b016a4805800b469c1315999fcc897d5932176c956a845d72dc199f1, 0x13f81f2c94c625049502a0669d4f8205e8af493d05000a417e923a060017aab41b49c2810005eab68b12b4000076860e1001616594b34b764a5acb6568385625b252b4086dd8c9e2c36795b70160946d80052b6192eaad, 0x2a2b56c5952194b0168da7b720fc19acf5d2aa88700c0012ca59cb596cb1042db255ab70838901ce3859050db18032d6b2107c2592d00c000ab56e0e76413f81f32163f414a88cb5acb153810f222bc1712da2ba0318080c, 0x9c8b758750a001614060764b69886610bb849746dd0500098ac28761b642ca95055a65446d800b0eb56c41522b6a5682800b0a1d94adaf04636c004db4b698ac2d861b6032c3cd7b1136267cd99a336a698909a8b726ad89, 0x566b6ec60e7b116d012d8724832ed929759aa4c48d020013927f15f5c2aa6c21622fa3617825c0fa36d4987222499282800b0a98a594b301965e5a29c220b4d6a9511b6002c280c0ed4154aa64a1436e7f00c00056ec130d, 0x1b63186528e176a694a8bab18a3063000a1836d458ba528a69470761203696e2d111a3997aa8e00036ecba9c0f7696594b3969664882d35aa5468600003a9792f00024570a8280063739282da34e03615b1061b5408732ba, 0x5b4c543d893554a3471aaa0009b9550335540018db0951c0816ed9652b6cae128e000c2590b1b5fc6a14aaff61448adba5eb8497439033b323196ca6f2c0a380050c9b761ec44d79b13666d4cf9a334e6a4d5b125456a952, 0x62c6d475845e6bf81f59599636c17b1d5f74154ad82b18aa92d0e3574ad86aaaa00169818a8e57f612d203e614c54f958400169818b1bb2b32ecb0db05ec7682a95a14b758758c554a845d28c52e31edf2b2b080012e895, 0xb5760a86033b4f6280031ba056916ecfeb2b32d875a6b1b63282d095540fedcd8462b62947d0200036ed31f26120fc1e8971cca5150a6f56c3243dacb5cd6f03ba8cb14002ca8db9fd6981f89762b610002f6554aa8005a6, 0xb5b638122db2c49bd708dab2942042824000a3c3d0ba54f650005a6063392c92f35fc0f8d3824616c3e8658db4e08c19af40480027f5a606332c1781f9c8beec90009fd4255558e000bcd7f28535162ac32f407d62800285, 0x20cae873af7580216d925eb400027215fb4765c005025fd3927f25c4e057d7097d0fabc06da930e44448927cb14000121a761f392812701b03695b502000090d3b0f2be58970d02000c6e812f35fd62942dabb053f86dd8c, 0x54eaced05a000043d6daea2484383ca96b400015504212e36ec5000048c6e812fe5eb3927f58a1b168154ab652a57ecb8e620d6c96daba56762c738cc248bdeccad45a6100871285b3408005025eabf81231b1b0aa55b597, 0x1b76543925d4d564ed7abfb160fec5315b5e00087ad2530546d7800a0409151295636bd6c54feb401e9538ba1b6a4c390402a49a95e820b400027f5a3b6561ec5d8899f346694d39a9356c495118ea4eccad417425c200c9, 0x52aa8ad05afb153fad1db2b0f62ec44cf9a334a69cd49ab624a88c7b32b50390221929755b2b3b6e4917bdb06003989431557a2501f26ab40001852eb2b76c000502048a8ad32aab140fd8ad8a001408122a252a1e9538ba, 0x1920356b2932a36ec00502048c6d8adbb0400f9848e4128ad8832b35142e843aa56022144380062abd681024b0c0ec3902203d6c1852f657ec244b29253a21d8eafc250b153d8c7192acedd8001c82512cdb00014081231b, 0x98b3198daab5ea0c0f92d92fd3200002e064c6a6300098d31662800614ba84c0900f4a96df800b4021e81024b76c29849f2b760028130eb4021c120e63e225d55ab61b639039040644c7982890b6e97938d9a2165f964ae6, 0x4ae08cb08d44e258400034064c5e648000e41c544af508010a64289001320102fe0600c58bcc8000bd184830042bfa640000e4b593d0714f8c4188000991312633103e40f18fb100001c4395b74e832465aba4e732a64cc8, 0x5585756b8921c00f8203074ce0012bb2199299ce583063a7296daf66300847030d5feab4adcdc5005f4bf2ed1c000264af45b2c5c101ca062c358d31d2c20b5338004cf2ee6602d10a4893202d00099d4a9222549e133800, 0x21699c438000ec97a5e4bf9813066115b98742ec2a674ce002840220e4b0152a934ce1f04b2d906422144afe6369f0104c498a5441dcc762099c00072580a99523102a29f164da60e2a26721230680c987b1c9896dd390d6, 0x62ac7531d02602492594b39fcad95b90619641d65593968b156b076b22a0d5782007c4395eaaf0007c98fb213e2a700001d4d09a0004feb4140812087b76080af5860761c82003c63eb9adf8e6b60aad9129c2fa2414225e, 0x416ed50b10614c244b0870016981f84262ac40005a6a040918d8855eec758089005ea7265b150416b41f30955e002d0502048c6c43a634d12c842cb363ac04922af192b59695b296821c0002463768043a6810abdc4829c, 0x1ce000120875febce8131b1c8afec70c958e4892f27610a0f9470960014098d8875b0aa4722bf19225a7f27e0400f9848870016193f2760e56c93da7e00140ad32aa55f4201003e6122580050204968043da655f42e840db, 0x9a534c390229a89766adb7b12c28920946009a89403e57a2580002463621d7f30f5fe2595b10657439c6627e10e000122ff61ebf979d0263648a82a5eb322140f2a25400ec4a03e51c9f80029558021473d0bb2236d3601e, 0x556b692ea744fe9f9448e700165a8607204566d84a7e0000904b2f7198bfc43a5eb856643925d4e8abc73800b276dd4e2ca19800043d02048c6c91505b0e97ac408599ea8ac54d14e162ed7ad85c25f43e9115bcbb06da93, 0x904b295a053fa8450955ebfc6b800a040904b31d60239ca90d7b26b556992412c000739520482597faf710eadd569125b4b84f92bd2bc35d37020b0d698392741ae000120965ee21e8131b198ab473db2b2d432cd072, 0x10e9c12e0e71af40812096592b596290f5c21f46da930e40793d1120014081209659221ca8ad61ce9c08890f5c239c000d70482594ab1b1ce216858db0e41c53d0e700035c1209652b4098eb015fe0bd57a7aa161c86d8e7, 0x3e42606da93620089848e70000904b2c052a21d2e2702242603eada10e00043a704b839e8102412cb248910f0f4a6089000048259600871ae36c39274b6ea718aa70a04b248910d4b8a55762de5e04903b2f654a25089000, 0xb3eb9420096000b717bb0db19634add950e52d2d4096b3e1001f3071ae002ca830064bf84b00007732c1803204821c00024a042594aac01ae21ed30e75eac56d683e612c84110901b742c1200010e39c6b82412cb014ad02, 0x52b64caf00007732d2f0961cebdd60308040bd15e928224002db8904ba39c005874bd622c62714ba56ecd5805e2a144b020b2e39c2059fb420c84b00057cbd4193002520d2c58e700166978a859c538c42cb296635c4b090, 0x1129a0af00003a9948900010f32c3903b5e8b64100225e6c3583961610a70895b71ce579388420f8108000875b332c392712fc9c81daf40400898696161f69553293112c5d8e5980847c53a3131ac48d80a7a2441080025d, 0x5eac1d3fa7e4d02e94dd8cb4e9c6c05974ca002d34e44fc9fc005a4040c05801cb4fc00190265b6f64d6026500132c392724e221c1db1c4ca081804e44e89bad9580b2e9940027a4f831d3700060ec3c111a760099400031, 0x51c0019025e1cec89804e4b169aca88ba124a4d6da892c4ba14480034e57d7e2db248a24004cb084101900721ca996590e750b3ce59cf19696cad3ac04ca0025bd009652ce5aac496ca14004cb0841003903b22457932a85, 0x39542ed3098120c8070dada1abd990ce407cbfecad8d51c00265842080c80438720769952f27512c39d7ba8e10aa6d8e12406222531a65000c658d0305360001dccb0e4108203204bc39c4b3080409d443a695120c444a6b, 0x5bac255089555e00157abf9c8abc002af2544a567adb21eabc001cb57cb3887adb5d67281a31a05b608b195b5e2abc0028eb4c0901fdb95e6c5a725a404072d51300118aa80002411ac74e528e62cc62d6a8e00009046b1d, 0xa14bad72ce4b24bec1f1a71c0b9400024394c758c82d57e4a55b2dd350c35630d419243d54ae5000afc94d992440b44630e612a86c60d4126a354c8c956c0012b88c05a235478d41a8001550245b0bcd8b2af9c8bd98508c, 0x9641d92d4b396b2d96208555ab908387d4deabc0058c1b360986b0e9c83640028eb4c091552af5cabd96db189c872d8bb1c07d65665d96a0a0b40fd0a5a2bed85886b18a5edf2aa000abd5528eb4c090e503463ac668602d, 0xb1832156893000076ce0c8000bda7228eb4c090e5b176380facaccba0a0b40fafb61621ac62a752ea3049923b78320498009fc9686ca61b2d42acad9955ea9e65dbd03f3916da9d0f46a158ac6190320005951b765a840bb, 0x4824c461ca068c758c8c505a72c642bf56c4a56e9a8046af96330da0a7cac60d462632448aba52f6f04980004872ad34e4b24bec1f1a71c03200001d18a314002574c89746292a4f0314000245ed39049b1d5ff6ad86d8d, 0x72d8031c5ba0b449800b4c0341faf39c8a381208c394a89895a407b32c3c800554a38120935b0bce722f657e230e5034252a898eb19a18b74e5b0e612a857e58c1a87c95f2ce192a355d0791aab7d3780d01a0015528e, 0x996bcc102d801a090438724bc9d6c59515a843ed1a7050831c648340ecacd449ca0f20012fa5818e0d000024b4c0346dd950689fd79dad07d32406800b4c0915500d07ebce720794fd65665d9607ac7adb893602ab68500d, 0xa163640025d4c964c6a00010f32c3903b01abcc102f4080c803c8c82249a1528ba190002658720841019026501ab603c8c89789a25f87a98168d38284217306d3a6e5809cadb842000bcc068e750ac58129225f23200003b, 0x7cc5c6400010f32c3903b0843207025e4ea259328e75eec204282054ebd0202890629aec58ba2a24994c04200039d4e3201ce0013a83b996a6d8e03124962d328001a8366592859662165a07655ab72dba9c640380002a5, 0x2a2b413e1524f00006a4b250b2ce5a076b64a094227c21a9c80025e4ea382c595157ca4d37085130bdd370004ea9a532a6e0009aec58ba2a2a4d3280007732d4db1c4ca728120e00000ec068311903200003b996034185ad, 0x53a9e0000db57d6b8a8ae04c77185d2584e40013d2720f80001dccb0e421c2103e5e8b641002261a5846426e1a89e12fa7ab269c43e10b9689f6d187854d2ca598420000753ea7d0003506403b9960f93950b1b29a149894, 0x7732c18033048c74432780014306d83b99742c5dcb250a1da59885b64b725a8901312d870b20a1a0f8644b8642c7e5c87c4e497c5d4ba4b8389390004e49e131a5c06831e5d27200036c1dccb174960712700fa9bc6ad8f, 0x9c86a50c1b60ee658ba4f09f406831190c72d929553542811af4600106723224fc245563071b56a537a7d000ba56790f4fc0006da721a89e05d50c07732d3426350b6c94a8235e80f820b22016244adb209e33cd3e800, 0xb1a0cd412f41ca00265a95b1a0cc11d0c0760f820a79504a080032252a03418d0a600ba67227fb196f03d2eb55838941000b04c353f800644a568658db1856ede00b5d21e93ca701c49e40001d4f2b44912790013ca79a7e, 0x4eb664631514df62d6a90c01a0c4880305beb8c9187d1ae108000db9652cc1dccb0609d6cc8c62a29bd31a945aa0c6721102a4c7171a9a568588428981ae35c00042a1932c72a721a89f52c25f224a9d42db252a08d3f4f1, 0xb169b8a88225a8bd01f0401ce1e57bb0824c21544a690f20001dccb1ae1c84b0874bc034188c81cec20104e4600394002754bc0ee658dbb32318a8a6fb16b548600d062440182df5c648c3e8d71ae0001dccb08436c72a5e, 0x2ba1c971a6f2fc380000d75b4bd4b18d700072894abe34e6a17e0d70001083ccf59c33826f4dd10f3da7c4fb9e33cad903b99632010a7f610a54480c800008010b0e0420000ecfd10e0001dccb4bc9d46b87210e258700e5, 0x1ca0017fd8db56c346b8000841e67ace19c137a6e8879ed3e27ddb207732c3e0721b69c94a823b049fd7a30e6180f820db56440941a0d6016245360d757d67870034000c00a8a5f4ea2492e0cb1c4361362bab1964d8627a, 0x9f21f01a0009f93e83e0000841e67ace19c00ee65cde9bb6c86407c0681c8180331b69c8120d74f0a5445020b489614e90c1ac0d00058601b3f8100db048971385b51182e8afaf45b072edc2e21cb6a84a10c000c858c5b7, 0xa163646d8890e29a03e000048c74e50790000d286071084108005a30841e6c590f5a8b48a88420000d02150c0e368ecb0729683503ca681b21e83c8009652cc3c80006943038da35dcbb0be8420001083ccf59ec21c1a4f7, 0x48034949ca9fcc641687203c9754988d0f8000439262241f284a710e56186dd0b10aa154dad22481f00025d5443204483154f3f85d0721b64480008924c98064000084c055687924c1f14a90b5a8b48a88870001081a076, 0x2c0b8cb000010e1f0895092c76186d830a16c70429630000d021087a121f0890720e207938a740ec97a8590b52699ca8b005ac0c064a732c60001a042048034e5cfe638c001687203c9c52e88d4cea4c951120000d04387c, 0x58058c3b09055a97c42d171200000ed164be0001a2954a342e840d91b61c838a7c4d01f05789b332e34b180010e1f0891634ba962ca8720f80014aaa2b0c36c5d2a72c00c0940884c2960002f61b625d8e30005abd56d07d, 0xb069b800034084240b1a60b0c36d3490bb64a1556d0b2bc0340fa6c4b02400000d0629b0002601b742ec34fe4d0a6c198ba638a9caf1ca048578005992a4b55699514d2002ca8724c0000212714ba1d885a5e2c600021295, 0xb0a22153a8d5322e94a28f1929d4004cb9fcbd81eda607ec79801cbb73425874eea09656e11289e96c95ea925913fe5bb1b3e5404442dab0aa8d46877174ac1478c7192b2d398004c169011a7f60163419a7200010938a5d, 0x3a46818e3003626dcc4add7c89fcc59890001092ea729fd42956a194a872ce39b44f06a0d01897dc68000034084bd92ea72b733fad683d63c748ebd0a55a0353030e4e662cc2a757c86dd42d994ee54492ad64f0002caa66, 0x4ba982c326c9fd6913c27fb1a68000260b0d690118335e80f979abc24c9e000042b069c556a60a136186dda40460cc46af40480f8932bc34000021189b069c556a72a1262400034084bd92ea729fd6e6d683da14c79569d7, 0x1316622820001081a26e4c097a5e4bf981306c68dba17618af00d03e9b18e2724ea9f8000340849b9300dbb0c9a485db250aab4af01f4d89e17b2724f56b539dc04fa0014a2bf12e9e80007c3129e000189340624001a0, 0xa156b556b0712624c002899fd6980683151200021294b489fed395b4c008d56da2b0c36c19ad94f42301f0415eab695e3220fb6ced4a890001081a27d4dc9806da5e97942e5fcc098330a61a7e50531c5d26853407cc4a7e, 0x8112895125a521d9aa50000d02126e03f3f811a601b698ec58ba51cab6c6d83b54c35460d657243044a980000d00fcfe4c036ec3085066a3153a975e83581f041b6a9e586a8e000109372601b69e144af64f49c97acfe, 0x4083a5a0a8e0003f87faba1fe0001a04240886a9f4ad1209b93027d4fc24c0fa8e50b61eccd8b18d620a8a6f2b6b5888aa6564240000340849b80fcfe046665300db530a956b2a64b82e947297b1b6d1470001ac3255d2a6, 0x8486a9f4ad120078d3d864f0a507fac922458d34a6c2176c956a852bc24000586602448b0258061424890000840d00f0db34ea505d27ab0c945375823516ad4495b4e4c027f50939619822a8c5b43543eab21fea387f800, 0x4a258043a984e2974b187658b42c6c95125a5206d8714d02bc4db7a2c0001305861b6a605d2a217742550d8f530001300dbb0ca785dd0953b63d4c000084c3d4a2c92c6982c30db174a7a858bb0eca7556820a1258000034, 0x8486a9f4ad2c062544a9457e9b9302721b73f93d0bab5b42ae02ad4e6a7684aaa2c00027f59652b42956d951b76985d2a7518a5d528311196115f8c7b7cac955000b2a36e7f5a65ecc001f89711072d8aaa50001081a204, 0x849827f02361856ec68335e810405a69b64a14af2c400010987ce49fcad96226055e9a12e0d857431d62a69b64a155b00061f3915b1634e8b14638d8574b10004fe4c6abcb1a7c56c001305861b763c5d29d53c2ed57800, 0x140027f4e499607d87d9661656ecad8db181e130a7711022ed92a751aa44050ba534a3c648780013fa724cb03ec3ecb30b2b7656c6d8cb4c0c492928578a4561dad110b6d33085b7ca683d2f00f0a314edc6350b183c000, 0x616c3e5bceeb1b410e5dbd622b6d5a00a4c29992d1252514055e2915873fe7a59919454537a5b5a21f404a9a0120027f4e499607d87d95617634e5da60636f56dab4b2c56ec6088116a9d46a9124a9dc050ba12aa3d680c9, 0x1940002103461ec2ed3a60b0c56d568ca18eaed482c31977057810f5d6b6ec958f0661057a0ca0000f4710924b832c000db560ae9460771929bc6d0cb58c3280050b10a1e000033012028004feb4c0c6cb4cbb2b3900f878, 0xf6001372601b761928ab251f6503eaf02ea599334fe046bd01f0415d299800034b0c810330456be9980008c1120912d8003960281200a0001095b26e4c036ec32c401b3928526c55a0298e078194ac947d94174bc14810d, 0x3295b26e4c036ec32ad01499a8587850ac72c5a6c4cc0015b26e55a02865260b0c99931a9a4d8a418e26600010934db25200015b26e4c036c5d2a74b69983da66000ad9372601b62e9461064de1f571adb0f76f54e823]
private def c_0_1 : List Nat := [0x9fd656dcda6b5a1981ed0a1b6c7956a7a17475ce9509b80a3153b0e6003345789b3166d0e3b233c27ac68c0119a000690d100c344002571a2344001cb4a871e061c7000240b0090000108b02b64dc99a8515b9fcc3011960, 0x16306930e1a4002c62dd61a3480058cb04344000429b6334000424354fa568902c060466a78592a50b1a60b0c9a548112216a15362ad2bc240000423029e1448cdb489c93fda719a0001a0423029e144abf5280390ca20, 0x5121c53300059362ec9a89000b26c9ad5b32549330000840d1022519cb3c6c44c1b0f302c9cbf97939e79285b6f3a1604e91a29feda4ea1a53ac0f9999d8096769609df6d8a89487667840012d25c448b00005a4b5ac9912, 0xb6f351604d5b12b240f9a733362cb0151290ecd68000068999592c303cb240003408434ac9d874bd70ac44cf9a334a69db79a8c2a6ad892a2af949d993e225c390714d61d973a8421ab0c00593b32544a92d35640001a266, 0xb6ea71902954089440f1a7b0c36d3303ea1658190a8510ac043cad024cb48891485be000f29ce790b4800151252448121265a000066d879ae979685889b06066cac99b4b02db8cd0001081a1e1b1881128d8799f346694d3, 0x1a4000215935816dd4e29557cbd571a850ec21573b014ccb41738000696dd4e3204a207cd39999fcaf972a7c082c84f29ce7e8b9c002d02a2b908915d21ebc17280006810a5e50b97e36e604c698531261ae30000d2c9ac0, 0xb2654d4acfeb4c07d3650960254c0004240801ac9a955816dd4e2df57cc0d7aae75c6605428764cc54c42ad05c854c00042640349330064a2ba55f3032a244568153224bd8879e539cbc1ed9752a600290c125d2000688d2, 0x9e362260d8798164e5fac09796de792ec000b1573d93582b04000340856326b2c5b2761e67cd19a534e6acd45ce00021175b1834ac430cb69392c38d49fc08d6f800616c3ec6175000018a9d8c1a4784c09530000d0030cd, 0x57564d67ad124cb6ecf15f55c2540001da24c4400257a22c4000257a1ec2c0050ea1abf8000425cf630baa044a2a794ad93b8561e67cd19a56dd832ee9c962cb0151290ac83926b1742685737a15c0015130a124bb800042, 0xa294544aa845c8abc9226312a0001a2fd9c8ad0afd0305cb883f09500161a7f0204c5664182f407d6d46c09557c36ac0a6f2c568c3f284082bad910e257564ec62c00fc0003f10b2b6a543f0001b0254f93223e22454e8d6, 0x9c82252f58b0ec5444aa84b32980448002be435780950005d6724fe5bebb160d935816dd4e0951b2b8d340da048ad044adb1120012f268b26a55600d9538251900da0001081a0e19c93f9428765fc21585afda20c4188d13, 0x5d82b844a662c0544a40951c33fadba9c640af9693213d675531004000864b10225ec4917eafc36871d31000b0c36c100bb542a745d16200081128b066147c4e69e4790384000344096983886608ad4c4a800084b7d60975, 0x95b2ad29a3095838400006a429465053e95a950484ac92090c4a8004a88be5609000001690c714470c50d00400d27247d239348fd1f41884308e49251a4b4fa56a54aff0f65820449b0be2c23a42319e330902a65d56fac1, 0x8bc8b9184a36160028cd1a5fc0028dd1d94747e902eb0000104aaae8312316957a5c400002a355a400002a2355c00002a4912a00002d218e201a15a238628680209592528470a541212b24da435094ac02000a4f4a542000, 0x9fd654228596a4de80020a4111c1af800a895159180063751ea4b1b001512a431b00092abf3198ae7e98d00045c8de2c319000016a1b150000169fb12000c41053116200023746c430c440030b8b0c400045346e8e575afe, 0x6f0988000345beb053313e2a25810217547c589315b760cc28ee03c39af19310000685d4b12df5829989f15147c9896030661564cee03c79898800151538c81311ce3baf19310002a2a715f3213d6755312620000d10223e, 0x5a2c28005b7538a700003403e07c002df5825d51f2544095fa17d4d96093aa5a3963716191b5f8cc98a720899fca794ad934d362c391602a24f9358ba14c269bc2620008116fac147c998b015127cde93129e5442685d0a6, 0x4b89a06c4de575376c64e561939e77ce89db3a6764ea9d632c000340100200029c5f22453000c7980002100c0180014bacd122244005932a4b4de40004088f95f293614de8b03b271a0009f140224de80029c4c762c4bd93, 0x7b600021076618000d381f55162ec98d452a982c60db61ac2812b03b6eaa00001f9fc69ca8ad0790a554bd8c9bef313258861a02181af54c161edb8db59a2e84325c536359862a8b3caa000034196c30004e19c024865cf0, 0x5c6a7172aef000bbc05ae5000545e42a803f3f8d3af57e836d3040c5f36dd81ae54bcb8d71800550c3042ae55ca0001a4c68180015450b11ac3172bf40013fac5d934f89806dd0b614a15860855b96dc20b20642738eebf2, 0x638b55699245360010223e4c4bbc69266592b00b037a52b6dd4e3206073f86d2d057c97ec303e642774e73c64c40001a01e4be0012f8d25ecc046d085a2e368005a64d96b57b3030008111f01f34e604c938d550f6ca8bc8, 0x194b14c4bc6000b950221a4a92b11831047ca6dc68ca31221d62a9827c4b538b0ca16365340a7136de1bc0004f069dc680057ca4c4c29b00058d4da60a160300600008458d300dbb0c1d95688511aa14125c2b320c14d952, 0x19407e7f2ad01602820af4818000063786f0001bc5a67b69b06dd0b6189c5568786380cc055096f00001a0717b60027f21a4a92b1183105cade0a8ad678c9e1532744e09802095d22243ec32f0b7499dbc00008499d33800, 0x2bc9b18e00a4f06254c37800010885cb50009750223e52a6246519271a9f80f9819fc08e0615b9cb3c6734f250b39e744e98253ae594ed9676d89f15125aeca5a0000693be598000853b2590000853aa0900008456cad800, 0x5ae6608d3c11260001a03d96e0002150a96c0001a0590b20001a045968000b180c4c16186da695212d542aad2bc0353631c06602939b034b09eae000c00010939a730008692a4ac460c41bc25d4c161a5a2695212d542aad, 0x18a685d2a74b6a54ff20447d2d02ccb655a24c0501f0f6ab03d07d5e05bcb335d1260000629596cab406a5d4c036d4d0ba54e96d4babf4e4c0d3d4b7b73701901d73a4c39642aa60062cc292553a72cda2ceb2224df2147, 0x55a1e18e033015424b300001962d3e2601b742d8628555a1e0b30000189754aa9a4c16186d8ba518a9d2d8939fc9c88d03306035edc093000a567f0234c036d4d0ba54e96d4bd86638bd01f0414f20953f91a000975300db, 0x97e2226031c98330a61a824c40001a4c72de0000221a4a92b118310a6d4e69eb12a82c552342a4870a2512ae6355361ecb0a968111cb1b85f16191d4649cd7e332626f024c49800126598498002cd699eda6c1b742d86271, 0x396afd81a7ab73701902f53ae7498718e7c8614e38000185994acb655a975300db5342e953a5b2de0353128c52f41942b1ca0f664632d5066028da5c64deafd3d11096f6e5731d23d671c63000084989310004bd2f1522a3, 0x9c81eed6cb76081ec001664ba9806d80c5342e953a5b3d607c3dab852b2dac32d14f2c5c3d07d3e4ac5740e30f60001a5904f2000b325d4c036c0629a174a9d2da956069e9805c03d60000616652b2d956a5d4c036c1980a, 0x5700c052000b18344692df1e2af9541c700010ada0f100095c768ed00095c788e3000030b325d52aa69305861b62e9462a74b631a7f11a4e40cc180d7b703180000c2cca565b2ad18c6c4db8e318c000e387b1c6000f581f, 0x7b69b0f5ab21a4c0d7b2c096f6dd8f0c6000882268c61c6290520001487ac692661480000fce42ea7ac000ed9fc98ec5d934f8982c30db174c28e3aaf52a998d3d0b148bd58609e118235b52e41ac5743eaf04de57c838d7, 0x18d3f8baae7248bf5792981b4bf0105860440f15f1750000d01e03c000b40634fe396090930305a89eec98da000bb0634fe602369592c958608973b002a24a0190cc5240918308b110bb95388b000b014adb71b4368005a6, 0x52a491592fd4c00886d2fc1b4001680c69fca71602f7b26ac96a260078100930da626090ba9750000d01717500031a7f08b5a05d564ac052b6dd4e29b640b292fd861b60fa85a850f01e49303058ebd01008b00022d682ec, 0x62e1d800034085654390714d69a04c0850ecb703b0004c13f8d3822112a097a29553c9ac200cc568c196d8921240001a59d50400160295112a6cd3a7900022ca8ac1790b8d6029c2ea00045aec18d3f96817557c69c44ae7, 0xb6ec79901f23e2c84b68000260564681500031a7f0ed1c622c6d1754f364d590cc4bcb51300765ee72cda1280480c1418922d2c31cd26b4d446c410a7110e148d8000845a4b48000845b4490006393f84929357c1d820097, 0x1c63b5bd0c69fc46ec60d25be71ec427f1e26494e58755164c6a00b9bef313004f010248b487e67a4300a8d61b0e895995d248be96d96d070775ff81500036ec300d9fc0901f2fa2da1055b8c511a5b4004feb0cbcc102fa, 0x61846c005991b613d5b38d03eaf84c1635212d542aad2bc46c002c052a2604c0004dc625300ca4fa9f80fcfe0470301c15b9cb3c53fce69e4a1673ce89d304a75cb29db2cedb1510fc4306b0d857413c00042b060e00044d, 0x52a26285af56182355689800046ca8bdb4c09d0b1ad678ca993c18900046ecabdb4c09d138a5d2c6c3133ae51b29a14db8d194f1863aba1929ecb6ace07c2518491b0016541e04060a5b40004f1b646d3c0875309c52ed0b, 0x8ae9291247509e0010d2549588c24db1047c8823a246854ab849c7582c8121eb19414821af9fa8ae8922644d1480542784f00013c8d951312329e30872c6a602780031236c27a7871a07c4c1634d2a425aa852bcab4c4800, 0xa489f4000044355bc278934f013c0011b3129e0003114146240045e4612aa562532360029ad6aadb572b056e1260010d2549588c11047448d0a921ca200926d1f310a6d4e69eb12a82c5427d4a636c8ea3454afc8de2c1fa, 0x566002c5a7cb267ac001eb18c349330c60007d0fc41e5480010cc6f8da861518004a687a562820000110d56f4a88825647448691a51428a570621504f93b2013e893400a113f47caf28a90a48509e001162548ba9f800522, 0x4c00c9618ccb260917ba5e4ec4a0a6950506c3135a6a1642dc4438b59200019030048b0c0008b1b45d43b076000ac95b2b700022cbaa7956c000634fe4a698ec5a663d764d57ac033c604d3db75381059031f6427a8e6bf7, 0x5ed69a5a06c96eaeca595125ad555d8004c09a5484b550aab4af2d500094c632c9b18344692df38eb293f99e302a71540255a0f30a592d768b2400042982b0a605b297ea165e2d000163078aca00031a7f2b356e1d8baab6, 0x7056e72cf1b10262c3cc097f2f142cf29cf3a274c129d72ca76cb3b6c52ca892d7680e0000429822600007c03e69d71a601b626134a9096aa155695e0f8000d381f4ba58d7ca74536a98a8ad65c6000652534dc68162260, 0x19458d302695212d542aad530578d03035ec9ca5ba73608b74af0000185994aaee0013f9372605ab6186dae32cc98c5d2a751896c8d2720660c06bdb85ce001372bb070681392e30001f13725333c07cd39819fc08d6ac0c, 0x7142581af6b732dd6594d2a0d6892b00b807c84bad951e43864ab15c60017707c53657962ae700094ca595125ad554d8009fcb9d7707c19457962b0f10eb014a951530a6cb127404431cb6aba1929ed672c307cbd0b1800, 0x8eb0590184f00085151a538f88ae42a126231b234c6b54893217a5587ab24b1da601af6e5a06c0e036d73a6e96cab57180c2cc1ed4d0331742e1538b2110ced7380059258dedcb4b4c1b173cb655a36c3826c01aaed71a9b, 0x3dc7a6031ee0013f97707c19457962b0f10ea614a9514e29d0b126718e5b55d0c94f6b396183e5e85b4004178ec80d7380000886ab7aae09f2b6558e14a72760bc769312b13e8935048722ec5c428b9e93284a5684a36207, 0x29ef0d338009fc9552996d3dcadc4597556c9803b0ccb260c961af74bc9d81212829a4b941ad361853d35a6a1362c84437c5242d81129e33c691e18b60005b67f2554a698ec5a663d764d57ac033c69cd25b75381058fb21, 0x59e36d622d85ca02ca8a972b62e98725c54ca9800260b0d3f81184107c02d7d2cf2b643d3fb0e5b01f96c0004dc982c30230660c2c68d70f2c3adc2740003192aa53b18344692df38eb293f99e5506914e2d05260944894b, 0x4dcf6c6d86fb4c9b006a554a6030b307b534028e58ba4f4c0d53a8c5eab6ae00880faa75560d5204415a7ac40000d03786f0013f85b26754c9b93a00c2cc98d3011a1b6a305d0b60005b5372d59fc08d3a2f4082982c303e, 0x63eb305d5b7528a8946a8f2a2b74d40c958c310000db188b58788785a6c709287800036c78d0bb1a215428f100036d6b2971882e9478c400094ca692e192d515d0c420c409a78c40009552994b2a253dadad500031a5b2ad, 0x85c8e05b00016d699ed86c18c1bc3c2ee0f8b54af2c50f00005b06f18d6993606c08ef6c06a5596c9b956ac45aa1e0af29003ec71393035ec4a139db9189700f90780000d15ed861b60c27f0094c20c57b0bb1116e41eaa7, 0xa12f6c06b0e60062cc29b94eaf90d8a85b329dca89255ac6a0000c61ce9bad326c194c0d7b272b732dd8f3043a475d6eb0e316615fc8f1000f6c6d8c6b4c9b006aee0f8328af087606a612c2c01cf42c73800412864fc469, 0x606bd9395b93509cd485c06387c8940c41e2000630e796cab6d326c4dc9ca84af696f6e581bdb1b66a16edc05787c84ba8f1cc32537aba5636f14bacc0ee439731a8001699360c61ce9b9392f6b72c0e5bb1e3ae74a5b2ad, 0x4e8030b32634c04686da8c1746a00023f01af6c630db1cf2d9372ad1e2030b307b5340cc051cb3746e45d58e4f4c0d53db996eb69905c011075d6429d81c496c89de59cb98880f100031873cb655a9bad326c7b60347881f, 0x5ee9793b0243724a0a6a831245a58639a4d69a88c8811102c9c00550013f8d40e31db630688d25be71d655884feaa0cf29cb0eb401280b1a937d6c0922d3711300555e81f99e8330f204872b163d40ddfd8120013f95326e, 0x21eb780f0000480367f0326381c98baf45b2089869615fe21446a6b5402508c8005fe0341229353e4a84a2954d021442800b0c21416a955ea488f8d9999054ac5ad32a23940016d1da38e7f2b72eaad93007619964c192c3, 0x5eac8142b6a1ca2306b2e42ba1f5782e04de57c9190758e0794b2b824a0b40000d9fc0900f5861b60f86b9cb11ac717a0c505a08c0f00001b3f812072064c708c83e0800ec1731d5f60795f12a4c89f13d88d9be2156dd9e, 0x8d68e907c7584c928168009572b529cac4091195743d0f0012b79fa16d1be9b5391274f58954162b5122644d8d683e0c0f19fc048b68e31da15531d8b4cc7aec9a6055eb014aa791b669edba9c0822805dd0b6182885d31f, 0x25175518120012ae56a5385f2b00256f55d4da9c89341f4f60c31247e832a0c168acc551c54496113226a4a4563c613163024acc2a8120012b6558e18ec8714125395905d570045ce8122343d0f00b62bc5d89e824fbc56, 0x50487016c2f0240ee9b5391274f58954162b51233c4c4aa82635c563ee8e21f8120012ae56a5385f2b22e2096231a635a384ab0f564ae32c6030b307b534bbad300d7b61b0382741b62e85c2a71102c99d83b0012ae56a53, 0x4355bd57536a7224e9ec9ca472698923f47d50610c238ecc550002d3fc8aa1ea258d67de3844f4300b40021a55d512a3467898c6d1b1f7a951ad16cac8ae1e105cad89a8801680000886ab7aae09e24256cab1c294e0bc76, 0x8bd1ae37a123ec2811522b90e2800047e10a8cd1e45714000042a1482a82d04c7e10a0023ac8541684a0a88500111a10a0447f0803900047e8fa4f05500105e3b1fe88d0f512c6b6227dc278008b95e52a45d07600009004, 0x18a280004736231ba34c5b8de82e3f22a45631643a1449905a171f818a0011122a45717643d794243c40004f0e428188c6e8d316e2f46b8de82e3f22a45631643cab4281e20b43d4082800047690e8e521c7318a002399f7, 0x8e11a62dc5e8de8410f214a4d21c9141344c7d2174203fe48c0022f465278910001e310513a25960464000724003c4002224548ae5645d90f5e50a41692c7e078a4385d1a5260c50000495702d09e1550d4731411fa208f1, 0x434048168049389f49187890e85129212831288950780008b22ea544832ac9500055c8680902d0092713e9234412b655a539591750a12a3f10a4392043f50f6358780f00021042f3ff0a6171f744d1ae5825525400188c6e, 0x1f83f0002571e83d00026735048c005a67b61b1360c60de39e5b2c45aa4656b15e03ec0d7b2cb96e4640011955843d781792fa5f1b19190003255d106204415a7919000ab81684f4340ec090551403148cc750f0280002ae, 0x2e600293494926848b980002428291aae05a13d0d03b0088fa4f23495917506c5e8d68f2179f854907a2d4674090a88ccfe2465b4f70e31e83f15bab60ed64d61a76506248b09637485b8000422e658c000422dc58400257, 0x55d1ee3f52644517462d7e2dd106359fa2dc0011bd7e5ce5b80043d8ce840fa41618a00016812434ab8b70c51411f850000008048505234fa8681683b55c3163a9734291d20a9f83ff08050000a460ee2ec6e4905ce0c12a, 0x9389f50d02d077174b9a480f10a8789730005b90d02d076049572224572b22e9792f87e0d8a1492c84921c6985c930be0008e921e148f136200217c164528524397c00110635b113f47de101790000100949c4fa28016a1a, 0x93088106cad8d68cd1e42f2e60011a25493d2ad1696e0008681683b024ab8b717c8ea5ccbca143630812c4870f07fe0a87800089d004698527d92c0002f91d4b721a05a0ec092143f1056148781e26c40017c8ea5b802012, 0x10a00255cad3f08f903c765cf1b14108510a0003c0a04340b41d81255c82cb9a1436310635b113ee84a0a1730006c52a22085f1f12aa078ce6c4004ad95694e1797c4ab1da33a8240f1ecd880085f0591e17c00086957474, 0x5a0ec500782dd2b22ea0b2e67e20a88544091921c7c8551ce0a23e4011d8168008ba82cfc415958ab8024ad9562163e41e54881233c418549548ccfe2465b4f70e31f8adcbaab60ec332c9ac35ee9d8e19b9506248b1b9d, 0x2dc00171431a6b4de9d48caf54ec168a000004a9ad37a75232bd53b05a048005214589020c02d0000110d56f0240b442c9c126a8e2ea5495b2ad298120015bcb70788ba24d07d238308fc4280054683907c180f00000921a, 0x4b090e5142890a8790045e88284525c6736200256cab4389600003b42885a3a45e464872559b1000a8e0c2e28622810d03b024951194ac8e920121a149451d506c5e8d69092597c8b50f4fa1730012b655a424a728a56244, 0xb8a18812140868b72208308ca3a25495890c0256f1260ed3eaa32e66c63e214a4d2163aa1e40f1793cc672e600256a794a892d1bd7e82e7e93c80095b0c12a1faafc9e4002a3830b8a188a0434048d8c7547e8d23a4ac, 0x8eac4617c6b4a06c4000045c50c45021aade0493e8932e66c4b98003632b655a424a749a944aca549113d9b10014ae49a7b0000ed2a22048d1765647441648a3ad264a26c4000045c50c45021aade24c094182dc5cd3f173, 0x4a92b09129f40f19e3844d3ef1ae28a255440024ec9b8e88f9232438eb28928aa00000ecd8a548baa7e91c9d4f06c40020b1212714f80095b2ad29c5d5466c51749d4171d64e21616d1ae17a5036200151c9b93482d048b6, 0x1c63f159a63b16998f5d934c0abd602951b669edba9c0822ee85b0c1442b58faf550adb47288c20eb913787d566000b6cfe2c0adcbaab64c01d866593064b0d7ba5e4ec090942832a0c3135a6a16e2204db7f5660004849c, 0x60c598e83e2487295e9265e2b848595f5acba88702f0005f97515f222aa5498d80fa970930004ae0757bd8d99d336d5b0d50eb71440205e8be01f31624cb3e58a805025f8beaed05e0000e831042c754302f0420027f16d, 0x5be71d655884fe6054e2a8b0e69412ad01a898011ad80fcbd01982162c7c0e73f805e0012b81d5ef636674cdb56c3543adc63008417ad1216a014097e2fabb4108004ae0757bd8db56c3543b18042a201030e99d3356e02f, 0x3e9c97b5b996cab684b037b636c069f212ea3c8592424c220920004c2a8492add578498000c61ce9bad326c4e4bdadcb0396ec78f19d796cab58e1b738103c9200051aa646490b0003186501f03e0027f2b3351630688d2, 0x3e9ca5b2ada12c0ded8db01a492e030007a546df2ce55831c64aba07e0016b00a24b42569a614eaa144403d51a0f4004cb9fd69818af607a0fd8f5b9b6f65930a77176222d92a75322e94a28f1920f4000c61ce9bad326c, 0x1af6e5a26c18c1c0738db96c9b95683f0185983da9a0600285d0b84f4c0d53dc0136a959802f00031873cb655a9bad326c7b607d81af64e56e65bb1e3ae78c1fa734d2a42e013728cc70f93cb2500fc000c61ce9bad326c, 0x6da234461075c89bc3e8a20003ecb6a891f6000d40d21f600171431024941020a000969806bdb9689b0630e707e36e5b26e0185983da9a55a6ac051cb1742e13d2da54ea303e89b55841874b691f6a39d302807e00017da6, 0x302a715458734ab406a4df4c01b411ad808cd555eaf4298029678213de739d70ad766d4c0c018000014a18ad000288d458c38e9fd4e0251440007dd8b4c73f8b68e31f87aec9a6055eb014a8db34ea705dd0b61828856af5, 0x3eb1ad2802f07f3f8512a62c00615bab65d822cbaa600ec0c961d931980912f2765ee6ad41925618b4d35a6a16e26c442920449954f1817221b5d9be923a0fc0000532c1b4002a62c13f9022541a563068adf38eb2ac427f, 0x69806c000340a0140000340ac158004418d64de231f78e0860c393177650c0020425a605da13700148e4e8e1248001714310242810d1733620112a220958a811909024506210c9c41e9191f42354515d1d23687b2c233a04, 0x4d42c844292044af949a6512ea796d99e0fa1e955a6d20e3254581b8831ac284464084b4c0bb40360009709b3eedc63817f4304c5dd85000006e5825529e691e181b000a4a7f15016edd5c581b470caa4e4930ac1411f0f5, 0x5a69a8442920449954f19e28615aa24674aa53cd23c30ac000502a61c6b8a18a1a2e60fc924ad0252ad29cac4886c40216e41e9092c01b0ac001534fe4a6adc6d2b61165d530076064b0ec98244bc9d8a6a8324ac3169a6b, 0x2fc480d7ae681a371cd0f52a85a9dd827000108848f500095c6e0dc0000d013827000a9a7f2e28622810d03f95b2ad29cac0245ccd88042dc83e9b539a7ac4aa0b1556ead8459754c01d8192c3b260912f27629aa0c92b0c, 0x3df0151c49c9268fd1f4231b8001531a757ca7255cad33c3f071cfe4a72b107d8c4ce2613fbc55a12c233cc01a802cd2d4497e980340235b0248b1cbc0fccfd7a30257aa148600a042c598e9f11cc7bcf50274df015d8b9d, 0x3de7aa02a264711cc138009fcb8a188a04340fe5681295694e562442e66c40216e41e90a3a0a2906a992c0e303634ac60d15be71d655884fe6794e2a8b0eb406a3cc4c008d6c14b0fcbd00502162c7a8a1a6787b2c09b9a5, 0x351630e3a7f538094128009fcb8a188a04345cc1f92495a04a55a53958910d88042dc83e9b539a7ac4aa0b1554c1586958c1a2b7ce3acab109fccf29c55161d680d479898011ad829650c3f2f44ce09c054b01b80858b1a5, 0x8e07dc4f84e828ccd048dc000419ed8ee430131a40560000d02604c0013f813a63b163ec1296d3d764d302af580a56c30db34f6dd4e04117742d860ba63ec817aa851ca2317207d2ba9bd781072bea2c0f0d6060ae013800, 0xa6d4e69eb12a82c543d80c2cc0281983d396a6981a7a174bd56d5c054ea32c107d590aa85918b5584952d29d204b386e2c496119c5b870a88ca19da581868e19549c9264d4728c30005451f13d322efc72800b4d10635856, 0x4e6a456e827000c71802dd4fe62ccb920240000db9c07ce4800016f51898884a97b7c31d561090009a548285212000138c61cf2d956a6e7b636ed326c5c50c45021a07f2b655a539581b006973248049221b10085b907a42, 0x31873cb655a9bad326c7b60340629003ec7181af64e44a2dca73189700f903f000b8a188a04340480203f2dc09ed300d7b69b0630e71b72d9372ad18607d81af64e56e65bd0963c75cf1909174a3c90126110a34858c9, 0xb4c9b16d07d5588f87b05969c1dc000340c81900003f18c39e5b2ad4dcf6c6dda64d80340fb035ec9cadccb7a124245d07751e0f565b001937015d2b13e5705732cc21c07c000db174a3ca8dbc574ac06487759c9bc73077, 0x4fa24d152848bb4ad51c7318887a2f2791880017143104e8885021a00919ea2315187175038c5188002b7d36a7224e9ed4162430c000c61cf2d95681f0f672ded8db4dc0293d2f52cc0fd4d0ba518c0ee000d54e2214e8d5, 0x3c6ff88480004e8ae3a2e28622810d012008311235252494993e8c400009d15c74b4c9b01f8c603e5994d3db1b639e5b2ad0f672d3700a4f4b683eaac174a3171431140869114ac0095bc0916e487289288641fc1de4ec80, 0x1b7016412559c0fcb329a174a9c4429d1400cd5fdb964075ce5af5b0409cc703d5c50c50d2229588ac0256f0251d06249b8f824d15138077176402145464cd3c49e3b66408496e48728a4b20d8d6ee5259868ce31000197, 0x69eeac150170000d01502a0000147c8f900095c7c8f9000948584837284e039bb07bc428398000841cc398008e504def9383faec20b10a24000171431140868094182dc8c88580018c39e5b2ad4dc07c3d80a606f6c6da7a, 0x5342e806aa7110a76c8cb75b4b2092ace220b996baf0578a306ada64d81f5560a03ae09cc727507ab8a18a1a4452b1158124648fcdd9de95b2ac8486c204908c8017938558900d00e705a089c337a0a241b4e3fa3e61ea24, 0x96cab40f87b396f6c6da6e0149e97a96607ea685d28c60770006aa7110a746ada64d8b683eaac968a383980095b2ad2102800031873a6e96cab40f87b0660295fdb9008c0ded8db4f4c806210b3c672d7ad8232f7001f966, 0x3e5994d3db1b639e5b2ad0f672d3700a4f4b683eaac174a317143114086813a22958048022510c83f8140902441de1187387a92ebf0d046c2162bc6b3f41cc002e286209d1100414086ab7c9c127175519791a0000630e7, 0x5342e9465a64d839e5b2ad0f672d3700a4f4b683eaac95a40813a22958a9c5906c0249106210b01a22019804448b122b8dc41ea8c8480093d2729327d1ca0012309024520e9322a2709f472c9c1a00000b8c4b4c9b01f8c6, 0x18831873cb655a07c3d9cb7b636d3700a4f4bd4b303f5342e946303b800355388853a356d326c5b41f5562e28622810d0274452b0480e195b2ae1186c2044261e9fd9683a5a1909000b8a188a04352ac6301f2ccf6c6d83f, 0x18c39e5b2ad4dc07c3d80a01af6c6d83307e0f4e5a7a5ea63981dc02cca685d2a7110a756412559c310858731a12b5465a64d8b683eaac9564085906c0249100b8e51c242611c834a50590243d5883710aa0f8b842800017, 0x4452b0630e796cab53701f0f602806bdb1b60cc1f83d3969e97a98e607700b329a174a9c4429d590495670c42161cc684ad519699362da0faab2559021641b0092445888d86e4570f0480002e28622810d00404e8ad114ac, 0x1cf2d956a6e03e1ec0500d7b636c1983f07a72d3d2f531cc0ee01665342e95388853ab2092ace18842c398d095aa32d326c5b41f5564ab2041b00b8d51c242611c722410f5024b41d2d0c84800214b8a188a043401013a2b, 0x65c1f0000870f89b9305860706817b2729fd2d0363030e12dd4d8ca5960e00014d25c541aa0ca00094c6515e576c3c43a9558aa628494b2a24b538962618f6e858d94d026c5937e10e001714311408680202745688a560c6, 0x4f8b02db841640c844a08700036e7f253594adec5b0a4cd64c449a74f8b00cf181b6e105903213d4739fb87c00094e178380185994d25d52a982c30db1742e153a8c1362c92d87c9fc4693903306035edc0380012d036070, 0x701f1301eb2c02e2c62cab10352c387c000980f5cfe0ecad961d934bc9d8a6950506c3135a6a1362c85bb7c170001298db0f82e0b02b256e344692df38eaa0cf181798ed0a587c00098c438ba54e2e0004feb16c2ac99c7, 0x1ce36e5b26e55a0fc0f87b2cca68050333960f45d3034f4a9d462f55b57004418e0fab214eaac24ab386210b02e1cc684ad956910360b220442884c9e842154429208463721ecb007005c000384080e0000380f83181c000, 0x5d822cbaa600ec0c961d931980912f2765ee6ad419252a0c3169a6b4d42205b89b52408932a9e302dc836bb37d24740c0004340e255a461440bd53160030adc5c038000b8a188a043409d114ac456048025a601af6d360c6, 0x4e88a5622b0095bc091f76231c01789341e42e3a48093690d1f4a282c9441c0003fc8022602f000b8a18827444812178179fc2810d4ac45604802255452942584162f8936404272168e81c4ad48c28817aa62c00615bab6, 0x5c50c413a2285e8ac5021a02401213c284a294a41a240e683d0bc5d0f800235c4187b19cfa87300009d15ae28622810d4ad0701ce3a0900e40e0002e28622810d0274452b1232438501cc000188b07d57143114086a56a04]
private def c_0_2 : List Nat := [0x456012b78122dc42e3a24394494525cb007024e2e8b88ce7d21797c4532003e000a472751c838000b8a188a043409d114ac0095bc092040300e12207c1442e049a0f21748e4ea300300022eaa3170002359f53ef1c051000, 0x4163286ca7d53f2705b42f82c94065000a4c3409124495a36400526a509ee950d0000b8a18812496314650005c50c45021a04e88a5622b0240123a246a4b2b4922444fb49a9427ba54310002e2031106188a043409d114ac, 0x240622087c188328498c341ec546e1092147f62bd444ab19c0c000938240849fd16c7d22690a0010be0b2502120003e0c4030b8a188a04348fe118551203846e0000f8311710188830c45021a04e88a560120080ee2e8b8, 0x93908c652a21940017143104e8885021a00883c3c45d1940012acfe9592b6559232da7b95bab61165d530076064b0ec98244bc9d94192529ac3169a6a29e221490224caa78cf1a47861f000027456b8a18a220082810d56f, 0x8e04280042fafc8923e0dc000b880c43d88d0c413a221408680210b1951046cc6b3eec46380c3430c562bd44448328000b841e3640010b5c40621ec4602f0c45021a04e88a5622b02401125a551b304e2ba7d46e1f048232, 0x1b659a5b26e0f6a683b8ba55aa30051cb1fc9e9562da0fa048000045c50c4090a04355bc13a224572b00b81888d0f4650c42dd099258dc88280e4010a17024e91c9b461160fba113f515d120a4898a980a8040011acfba11, 0x4bc9d81228324a4b9862d34d69a8a40a711026dbb37703012198827000014550180014864881700004a7f23e4a298ec58fb04a5b4f5d9355eb00d39923336dd4e04163ec84f21dc80805400251b4cf6d360c61ce0fc0f864, 0x2a26642b857000944a43c20ae0000901554cdea7f25147d0580bab756c9803b027b260c9618570be9793b0245064949730c5a69ad3514811026c53b516ee1201380006817c2f80006815c2b8004c0a9a7f2b60ed64c192c3, 0x4011311544f3f48390cc754950bd2a2418c02900041886209d1923f4185ba4e4568c01dd1c0a08ab48052000a394785000000abf83b800a472764da3e0240555337a04e34ac60d15be71d65192538aa02bad052624413800, 0x3f2d02c8661b65994d0ba160a9c4d8a7656268004fe13498c7d8252da7ad77aaf1340027f2a62c0de8552b756c22d30076b26bbd61a76112a79351494d62984d0af6ec268000d25bebbc550008307dd88a0686201052488, 0x10fb8783ea8621321191080246c4f4541e0004183eec45034310082900348484d288ff4881548d11f8788af26d1b0780012704d20c14c8c8550002dc1de2b4604702822ad2014c001024169392764d89ab4cf6c6303f, 0x8510fe0c431009220ff48491a290622324183c51c456148000550c44251b62b2064a926ebf0c40012864c20aa470804282d18800188a061490592542f4a89063045f4182a90f4a8148001262268e82a80023447f5fa4d8a4, 0x55eb00d39813256dd4e04163ec84e69dc7e4468005a601af6c630e707e07c2c8661b65983da9a1742c13a2a711029d9c90b00091123c371940012a4628ae90d1247489e874620008308c90607214c298004410f1118faa04, 0x1952a12610b9fc4695337a23b64d595874bc982c458c2ea1d8662d4064b0d7ba832920909430c4d69a8440a715ee283c000234a991f20456c34868adf38eb28c0992798aa1d912d23a0027f23e40898ec58fb04a5b4f5d93, 0x4868fa0b10b9fc4695337a23b64d595874bc982c458c2ea1d8662d4064b0d7ba832920909430c4d69a8440a715ee2853000a3715052000831106188040f111a1fc284087d4522136228185352393b26d1f4164a285a420c4, 0x10a2e11820693a214004188830c40207887a810fac541481dc531f76220bd034882dc8ca4ec9b47d0584d2519441e000204830012140a69107fa46a8295a951194374868763a0a60008110996e6229511920686f48e4ec9b, 0x8ea80501c5114c0003c4588311061880490d289004884849465008582c8121e8a604e8c9064368a27fc428008628181683b546298530008dd1061882d409176232534a87da1b0a60008fc4282d93b26d1f0850008fd1a4aa, 0x54ea30051cb4c42204dabf6069eadcaf55b4c82e01e83a56083ea9d338615561a37f43a46f9206d248c0000511e480000051be37c002571be37c0020c40d1bc620000f11620c4418628105343d84c09d212514648fd06436, 0x50652412135250c30d59384d69a84409b15ea481126553c605b819526efa88f13d0000d26b13800010a6a93500010a6993300010a6912600095c801000010c6d300d7b69b0630e707e07c6d96696c9b83da9a174ab53a16f, 0x4fea715426004761c05ad80fcd497a16928cc095e90c2760cc10b163e2398e726f7945f86fae67465ec6f8000845dca30005942586a096000a98b04feb26acac3a5e4c162267d8c9a222cba87624c4cc662d4064b0e6a2f7, 0x5c89bc3e89e00115a18cfe1be98ec58fb04a5b4801eb1db64d302af580a546d9a75382ee85b0c13c2c57ab6c11a23083ae44de1f46f8009fd05923c2f4701dd75c3154c580800ed27aada6f8d2b18b7ce3aca0b425823588, 0x6189ad350881362bdbc8c4000a9a7f2b69be34ac62df38eb284b27f302a71542600466696c07e5e80cc10b163ce739f993d0013f931d8b1f6094b69003d63b6c9a6055eb014a8db34ea705dd0b61827858af56d823446107, 0x2470f61302714c0024ec9b1348f89180083081816aa32dc9f86f8008310c51923f418310b741693915a378774a291d1c2eb84d0bd271239fc37c4f2a62c04f6c9ab2b0e97930588b185d43b0cc5a80c961af750652412128, 0x798aa1df1392a80011f22ab4c035eda6c18c39c1f81f0b21486d96696c9b83da9a174ab553a8c01472c443034f4bd56d5c00faa75560d51e43d9a594c0000d02905200081816aa34b09f86200010a1e22c441862298620df, 0x8005300014c9fc8a95337a2a964d595874bc982c44cfb19344459750ec498998cc5a80c961cd45eea0c12135250c309c26a272221490224caa78c61562a8000d3a3e27c649df156000a991f22a56c34868adf38eb28c918c, 0x272b603f2f457b2fddf3020480ce5e11c2760858b28539c775f11153581fdab08f0344ec00034034068000056e4eb84788f0008aa91c9d9368f8a64fe2a898ec58fb04a5b4f5d9355eb00d39923196dd4e04163ec84ec1dc, 0x5eea0c971400484d49430c3564e135a6a2722204d8a75240895f2655260f14f097319679df2d702c63d9484801eed9f611f090001534fe454ada6f8d2b183456f9c7594258235881309fcc629c798aa130023b0f300c1193, 0x4f49852d5b95eab69905c024a7a0e95823421f54eace30aab06a9477243c84089d696f95bd8f30522f5920480012712c14c4547fa7f09e54c5520c93bb26acac3a5e4c162267d8c9a2368459750ec498998cc5a80c961cd4, 0x522f5b33241e62f4002571f03cc00004401235154181885311fc753fd0990e2324191810844f49515e4e4364b0122d300d7b69b0630e707e07c238520b636cb34b64dc1ed4d0ba166ab53a03d54ea30051cb11026d5fb03, 0x3d8398e71c14de5f9ee9d106f0259f115032eb5e4941032002d300d7b63187383f03e11c6d96696c9b83da9a1742cd56a7407aa9c051cb11026d5fb034f49852d5b95eac82e01253d074ac11a159c614a3b92102275f2b7b, 0x4d69a84409b5240895f29312e2cd6d87d55641db608113ae6d9691e01edc5c719401e0001a06306e0005e89e54c3b4804fe56d37c6958c5be71d650965509fd4e2600476656c1820161f97a2bd28c5a41210c0660858b31d, 0x8311061880410a29a4420091a7f91521c87b0986214c4648fd0625886d1d637c6a8c09290845789e1224900f01e0005ecfe13ca98800ed03364d595874bc9801bd88b18368ba876198b50192c35eea0c97024250c30a3169, 0x56561d2f260b1133ec64d11165d43b1262663316a0325873517ba832740909a9286184e135a6a25a28c440a770ca485d02253c604c93b20c6002232048500100cc9d9362a91f48d82c7fa440ca090000392380320003c458, 0xf6a685d2ad4e8a9d4600a39622181a7a5eab6ae007d53aab06a881014000408f61020027f5a60b68f822c46102c40f9b5f8b08dd1cc3b1020011723086a204004cbb2b3f9020e908ad002280047c8127f11a54cde88ed93, 0x12234283eb13a381fe42722007800831106188788b003e1f80a40c0b5518b84a69fa5580a001119024448511620c0040911a90652393b26d1823e86f058654883fc88646863b4c035eda6c18c39c1f81f1b659a5b26e, 0x55a025461cb4f4b683eaac204158428000681a8350008628220f80f9372691923f1c21203c00048012248c9f942944240004a4902488480014869ad5140d54e2cd7c01e002208040151ac079f7145142384264008464400a, 0x14c0004285613c1580009e54c2984f00014c3496f8d614c0006388b582358530004c63ec128d62daabcf589e0004092986a0ac158005a601a3180f8300f6274002539fd656d300d4d83187383f03e1a86d96696c1ed4d0ba, 0x4220192048101f275194ad95621529cac54c2995b8da56c22cbaa600ed64c662d4064b0d2f2f729a324122834b29b49430c11043d69a6b524b6c59022b601418419f17a001532531a563068adf38eb28cf2a85a0f30a5943, 0x64274cf4bfc10e00235c413ef1c005431009141000a26221e23b21100c9024080f93a8ca56cab0ac2145ea63b16094b69ebb26981600dbb6ea7020887174c859028a1c81580046b8827de3800a86201228200144c443c476, 0x8ae9111208513a1593825c10ea98532ec56ead8459750361dac98cc5a82f4192c35ee43d5a1284da0f0202d357a2fd8313104461ddc01b00095c678bd0002144ea5343162c7d8252da7aec9aaf58069cc399eb6ea7020b1f, 0x94c158005219248b91849a0f0001200d90e6000fbb1141f48403242925285172464a48564d4a08ac8c1264550ac0000544186201039c6b1447dd88c508e14d5002180f11da40a1101e01a4ea4046430e56cab62a94ea24ac, 0x83e2fd11c3143424256cab484310004818fa7f85f8009031fd000a600001928ca02a6b7d7608b15c224510009252851f23348c8564dc9a8ac8e91c4a610e001298560e7484032420f124a50cac45c8542449b9351a91d238, 0x1f124918523938154678004883cc7c00000d281288f300090039cab4a8358004310092a92002d09001a38c2b10e946505331450f413a3f83e8f8530c41954c067800a430ae4ed27a654a698d2ca5c328000058474ba96284, 0x3ca2c181065702880001b0151061880454c33e2c1f76234d507d2100d0ac8a8a21e69461e817a6609d1fc1f47c298620caa60288005218b124a50a464a52a2500174988f906c9b8d08e88a80003602a20c310ac33c6b521, 0xd1c6158871e69447f817a670f413a3f83e8f8530c41954c02b000a4324a50a5202e21d1f23093421c004fe14498ec58fb04a5b4f5d934c0abd60295b0c36cd3db75382ee85b0c174bd59008d118b90ae87d5e09bcaf907, 0x6069e8442f5b80a742b4583eec469aa0fa4201a159151e69447f817a670f413a3f83e8f8530c41954c00d8001440346301f0f65981fa9a7b636c5d2a711027404b031ce9eae029d96cab4e5af503602a20c310081586b521, 0x1e09c0001b87e02a188f304e919264a804e0000325102f16079a13a430ae3881b87f10618c90a601c80ca3f1892a11f20d4a848a3102700002a20c3100806c5100d7b63187383f03e2746d96696c1ed4d0ba55a025539cb, 0x3602a20c318b009c2b52122b24905072a4609c004463ea812188044812b52a07389d1c0ff47641508439420a4683407a7e0ac0022081b88d160faa040150c4020274812b52a07389d1c0ff21382909d0509042d2064ea7e, 0xac002231f50e4c463820f0e4002231f58629010244400821c6b45a89d5f4ff4764141ca91872001118fac31480810022530e7138ff4764148ba10c2093483407c5d10e001020879431ad232523eb09e382124991582b000, 0x1e63e128c3702f4cd1a2338422fc6549da60310050000ac09c0dc4188c8122243f0150c5200728d67d63821382909d0524842d176bec9d03224104c56014000398d64a61c8000270370fe2300a8830c42b0728d61cc6b253, 0x477159062128a009c005218571c4030041e69440bd334668d240c9d846065000a691a310ff53083e3280d8008474864e8064a205e998f38571c4024468422fc650c4a60064000048631040dc4640809c2b00aa4201a38c2b, 0x692d1c4384a0000144388700095c780870000d02504a000014d10810002a053c9c0c600100063b4c035eda6c18c39c1f81f13a36cb34b60f6a685d2ad012a9d461cb6069e8442f55b57003ea9d5583544085600121a4694c, 0x4ae40c3180046605c032544a729125456a432711820085a88638aee018598d429ab4c035eda6c13a16c3dcb60a836c04aad1742cd81a7a396a9d462f55b570044063147608d087d53a96840aac1aae5c228ab1d6cd43004a, 0x53c605d90163062d0a292f76cee05f8b4000014c50bf000075ac8b400095129cab094318319eb2013f931d8b1f6095302afb2636cd3a956142cc5dd0b6182897ab6f11a23083ae44de1f42500000a2d05100000a18c31800, 0x50aec81991c042c58ee9d97cc6d46b39f094000029b61ac000210052f433c0001f54d3f902017a43272388065d8add5b08b2ea9801b876b263316a0325869797b94027409141928618b4d35a6a25a220518a7524e18110ba, 0x8ac8490a45f0ac12a4d81b0008cc0b8064a894e5224a8ac81290c9c46080216a219571c42501f9fca983190016834ac60d15be71d655881309fcc0a9c55161e6019331ab406a4bf79802d300235b12f0968cf28c1f97a2bd, 0x12864900a037486230484090a92924f48d2800bc408ac8f9091f89351891804800002a17c37460122108480009591ecaf9388d4240005d3484022544a72ac0dc929428ce4e04802e8c20c42a91088413a0088d0a216a4c, 0x4171885a00049e91a2b2154251c23120b40f26c2500002f4842423f47d26c24000a432464ea3f0900000501ba4201250848095062154884012341394c46409c004a19254852924f48d2800bc5647c84a4d49b46082e3104a, 0x9106025490a603c2118551683fd08a138be06c004308d48c119a384752987f80000c944240171e748615c710083c11f01914c3107800000c944240171e748615c7101526a0f8c44090be1ba561691a8fba0d8c43c000209, 0x3609e50c9200d484054ae4a68ba5649a9361de8d84a02e2d12924a8310be2ba3b3f48523504a00123a48a519430a9290b40000285a23f83093e3520a41b1882500000c3e1214ae04e0000352101406c138f31f094521017, 0xb0e669680d44c008d6c07e5e80cc10b163ce7660090300001108a1890909a3124782d1d4fe8f0000b482523f47727117c564128322847043d222292444232885a000a472751804a0014840d8279241291849c9348f80d800, 0xb2636cd3a956142e45dd0b6182c57ab6f11a23083ae44de1f45880003f3f95310356ead8baa600ed64c662d4064b0d2f2f72924e812283250c3135a6a1102bc51b872060000faa69fc34ac60d15be71d6518cb109fd4e2a8, 0x419142384634650b8784521629460b4753f0886310b10005ba174849448aa3aa478c4850fc42f86e7fc818b15dc030b31a853569806bdb13a1483d8661b62c05d2a711028d9b8b1000318319eb2013f931d8b1f6095302af, 0xc00020b475406454002034428aa1bc8d40040c0048d8a0871064ae8ac8c85c80001406c4ac184760105a0b18ad1a9194ae4a690a5648484d2883ba13a371885ca168ea2c4001fd44886e178b90010611dad29380105a209, 0x4dca6ad300d7b69b04ecb40f72d82a1ba1b6025568ba166c0d3d2753960f553a8cb80b697a888146c396429d0fa6852d08124a354cc2ac72eb387481828ee24301b81804add537b1d6265b5860000cddca06017ad15b70fa, 0xc67ac804fe4c762c7d8254c0abec98db34ea55850b35ea2ee85b0c1442344636f5c841c3ea6f0c00004a8048302d11d8b9401118ff48422b0dd29c5f4211ba1c2329489296941b8ac832174288aa40ebd49c5dc030b31a8, 0x5240895f2934ca0f020097166a796dd9e3021f5732ab2e241d45b6f1fa0619c0146dae1c5e94572aed836814000090dc043028f5dcabf02c83000b35c02800021157180000020958302d11d8b94010dd29caa8708c8300c6, 0x97833ca307e5e8a141210c0660858b31d3d8398ec9c14de5f9f09e28206d46b39f0280000faa69fc7fa421154a72912542e5d8adc6d2b61165d5300370ed64c662d4064b0d2f2f727409141928376c3169a6b4d44b4440a3, 0x3840858b1ec1cc7653797e7c278a081b51ace7c0b0000082560c0b44762e5004374a72aa231fe9090e1194288aab4881d7a22a1800fcfe54c18c800141a563068adf38eb2ac40984fea7154587980b406a4bf01698011ad8, 0x16625d4f2db3021f5559076de0609008414ae7c8f04376cf34368bf3c075a010160004f0a23840860000faa620018e7f0d2b183456f9c75956204c27f538aa2c3cc05a03525f80b4c008d6c4bc19e5183f2f450a09086033, 0x11841d7226f0fa10c000953fd2105a20086e94e5224a954b4881d7a03f3f953063200059762b71b4ad8459754c01dac98cc5a80c961d874bcbdc9d02450733c9430c19e51a68ad34d69a89312d11028d4902257ca4d32840, 0x1aaab1cbace1d21d40c08414a441f40290b0d89a29720be3e843ba50280002116c0be0002c05f66a1600004200a1d43a80000a7b43000018c18cf59009fc98ec58fb04a98157d931b669d4ab0a1662ee85b0c144bd5b788d, 0x401118ff4848708ca144555a440ebd1159390dd29ca49549280a016086bb8061663509b94d5a601af6d3609d9681ee5b0541b6025568ba166afd81a7a4ea72d53a8cb72c82e02f55b4220519e80c0c396429d3421f440925, 0x4251a82180000a0a41480085092620c3f4720a40049c00840d0044640815a0d8160000280d895830b4a4e0041688ec58c2a91005104c568d48c8fbc380280004ac184760105a0b94011180a2040280004a8048302d11d8b9, 0x8d40a40000a0362560c2d20082d00a49d93653246816881212152518ea8860b22e8bf188781f88d41580001401406c4ac185a40105a49d936532468168812121525182d1d500c744428ba4e44605210e2fc623e80a400213, 0x44c1595bab62ea9803b593198b50192c34bcbdc9d0245064a18626b4d4220518a770a05800015024a986958c1a2b7ce3aca550a4cc929c5a015c488560000280d895830b48020b40292764d94c91a05a4e440052158fb20a, 0x3fa0540001202b3f95337a0acadd5b08b2ea9803b593198b50192c34bcbdc12283250c3169a6a110a481126553c6482b8120000280d895830b480a49b93b270020b429921246816854944090158eb3f95337a4420a52b4a6, 0x56ead8baa600ed64c662d4064b0d2f2f7292091419286189ad3508814e2bdc505700042c14cfe1a563068adf38eb2812d884fe6494e2a8b0e669680d44c008d6c07e5e80cc10b163ce77601856000a99771a80520020b475, 0x93b26c0948484c05523a2e16917e310f08d51490c85700042e7f0290ac15cf5a63b163ed302afb2636cd3ac052ac285d5b70822ee85b0c5eac7d90b2011a230ee1e55c8575782e02be5d8b85ae58ef814b10e0ac0027f37a, 0x47f2764da3e0280000200a0362560c0b45a52700a49d93605a4401290909a5101548e15821a564992980a00001406c4ac185a40524dc9c93a0100b488025212130159441582b8430860000200a0362540b488830b4a4e014, 0x8cc928218000140580a4308b001021c9d47f0624089500d1c615c924223cd288194274cc5302f18907e980ca05e0022c23e41b26a4da0a0372a12b2388d010c0023145f1880d800a42b484ac1802c0000501b12b06169014, 0x2babc17015fb5cb1c0f29621c0c16c81e0000a406bdb1ce0fc0f89d0f72d86da6e2cc02556a9a6069e8e583d174bd6e01a6590aa892a9d59c674a514e78815c000148b10c0fb82f0084550048d3fc8aa1344f4827e90842f, 0xed64c662d4064b0d2f2f7048a0c9430c5a69ad350885240895f2934ca25d6d87d0f4aad36907192a2da81010b00001a069082000634fe3d698ec58fb4c0abec9d861b669d602956142eadb84117742d862f5640234462e4, 0x60e5456e4e19c032c34cbd05c1d55cab51c41a4002f7b56af8a8adcb1964ed8acfb4644487ae80ea0012e2681c43626f2ba9bb632d8869000bded5dad644c58f8830062c1e7202060017c000c69fc0795b8da56c5d530041, 0x552080731c82be9bdec17e2f0b98170005ef6ad6e1f157cbd41703eb3e0c893d8d57ac3410020000bded59f157d6b17a9290beb718b30706008070069b0f622c658d5720b8712b505c0017bdab3e2afad62f5252c018e320, 0x3020694e2a82c0ac811d870fcb617a033042c58f39ce074f25d70ad05c0000f2b70d20001a06e0be000630639fc1606958c1a2b7ce3aca04b6213fa9c55161d680d49be02d300235b033c3f2f4048430199c61b00843cb1d, 0x4c01dac98cc5a80c961a5e5ee52412283250c3169a6b4d42204d8af524de4111ab57ca4d32897078a7acf181034b5df602a0540001a051074000050954a30980a4300ae318174fe0bf618348d2b18b7ce3aca04a25ac427f, 0x9080ea2aa168c40b90da4540928988d3518c0aa7f0d2b183456f9c7594096c4181034a7154160b0eed9680d415a145300230b8b61abaf457a4fc19acf042794e73c9054000029360a2000634fe4080795b8da56c22cba960, 0x1af6d360e707e07c2389d0f72d83302b1b659804aad534c0d3d1cb1602e96d5c054ea303eaaa136ab1961061d26adb33a81f20a80000a12b0600b02f9380511dca845f162182328707de31a0c0092b821c884a3098fac66, 0x1ce0fc0f84713a1ee5b0db2cc02556a9a4f472c580ba5b4a9d4607d136ab0830e968ad987c82b000050050958308ee5401605f27117a328712ba2c4303ef1540246341810e442168c4946131f58cc0b922a049440a814da6, 0x8607de31a0c0872222aa5142d09a514624087d522c6605c0a8158c60c73f82c0d2b183456f9c7594096c427f538aa0b05875a03526f93d4c008d6c0460fcd597a0ad0660858b1e739cf24150004a309902029b4c035eda6c, 0x4648be1c4ae8c610d0602a00001a490174a20b80000a02c0be4e014861160020958308ee5423245f0e2571f78c683021c8805505a3aa043f509a3121143687e2682a000010050958308ec0b02f9380525422f4650e257458, 0x29921246a0088d0a1020438e814520c3785e8752b4a80860022fc5443a92a5443e1541440003a48a906544604ac9310cc680860021bc2f48695a5403a0000280b02f9380522c0040540180b82e4a282a50a528312211dca8, 0x140521801605f2701549d93605c0900612b212134a24080544d056074916542564990f80500005e0521800a00810c0b91512b2200b8000540280b04312a94a480430000280b02a93a0522c02f93926dafa084150c002488, 0x18a7e12ac2f05e00005239ade0100bc520541564e0938ba0ecfc3113ed0800b80092948e9327d0540000523900889e46c7f4549623f23247d2500b8009580280224d4a2940684574fa8581c45244f23639a5845e05000004, 0x860002c1190cc0027f0580001443e0570002742880000a92618a4048d2b655a420860012a4ab95a94c1d00012b0c52056f014949240d90290a60ba3902e0bd1e23e0ab15e17c9b41a7e049c6f0280021880a93824e2e83b, 0x8529192642e05e00211c174640a03a80012b0c52003a1b32b00a56f0140101c09307717421c7482a1b8fc49849a0a213a1d3ed140218008ba5f0fc06e00025618a400743665600a08691a0bcab95a5f1172a48ce9542b866, 0x870f6a201502800021b1508600002d42086000178958629001d0d90295bc0500447210d230170550a42aa4d92c05c004ab95a8ba09c9a8e424d2c0158bb1490684300025618a400743640a56f01410c3aa390ab25817a4d, 0x3eb149139fe91a0bc0053402f249268f305c0001c2399381540b8000140529a03802e8e64e0550280021182e47e05c0000a12b0c5200140743641781784705d268d04fa0e11923f9384251c4564122da3846e8af5a461a55, 0x8198fd4520f4000050044aa89646a0088d0f90206600095655cad0ae1982b8000140122922589d236a221e08717ab48c30ea000050040280b84ac314800e86c82f4ab15e17a043f511a2920044b2340a0000140121ec67, 0x12b0c6582404ab5bc1d45785f2986cc690ea15d2307a0f9054fc03b12748e4ea0a0ae00117a328fe1f00001412b2c0054314800e86c8044ab15e5307543113912c2f0f51a52321d8e921d17a3224485909c968468f83d000, 0xf02103d4909432442422f1f10863f8558748024081900094921ca0108000034ab95a0a03c07800015c0303a95806655cad0501e00c8000af4d0022460f524250c910908bc2a81914d08c0c80000d2852887a00005005004, 0xf082906c680280002b8060140500c8775d692e494a14a41211bc9e4ab4d248ca09361e1182430091f512c528c88543c0008ab2990920a4668c63207800015c035340332aa562534832b648a3145b26c0c80003215e9a004, 0x10e0029a2e900d244244a00332491f49e9361e03c0005d2835051890367cc2b82e4992a119a308c41e0004688ab1a52b23c4612a02b80042284e3846c3e60640000a02815e9a0060321dd75a554972864925246f2442449e, 0x57e2e4000aa1620245b0000b0034588001342a8550000b02883d8aa00031a7f0a20001600f89a0001607388d0000512907812a21e4e416414625029f38d31652624685c230000950288f906c9a936828c481b3e63862ca40, 0x39878ccb9807e2380000cb11b6086a80017e3297a8cb000310551cb194000620ca188000512ad194000468c41880002c4b61880005e8bf640300000b6b2a36c4d27a17e0005b0bd17a0002c30317a0005cdb91760005b09a, 0x1f60002c03f1f40002880b1f00007c01e03c0007101e03c000288251f0000700eb0283a0781631e6585d00f4000108b28f30003887e0f0000388740e800095c740e80003887a0eb0000a44e8e2000050468bb180354c81db, 0x23b61c8e800b1133c8e8001c471c8e0001c4a708d0001c56dc8c8001f03ec7e1099ca42c871115a8b0c8c8f800014541919000144710762220007117521c0007158c2160012f4e6212000712b21f80007d0fb1f600071593, 0x10f270c49f38b2901230e110e002be8e031327a4b23e1e80000a2520f0232beb1131284a36a0893c380460001c03d00f0f81c00007c1192344988e01d23a3ec7c0001c4ad88e80023a0740e80003b3440e80003b3400e800, 0x59c2f40012d1622a89292f0004ac5b09a5904b4000bf11a2d85edc02560028dca52520022ec3446649c002400764800020588b10d0211f0012691f49c23c0000a2520f0254c4a0f8b2901230e11180000a2520f0254460f4, 0x25e5709d80026a4d895a9d27000099d951b62e89b0002564b47d13316c4d49a800144aa89a80025a3e84d29a2660004d12d25a0005116625a0005c92d1720002c4b725a0005e92d25e4408800017e3296d12f0004bc5f8bd, 0x4c03ec192c328ab50124bc24a4c9862d34d452c4429204454d4f18733ceecaa0000a2994a98004af2f8a28001c422ca20001c41a4a18004a4050550c41942fc5d8c02786b4e19e339f0209f8002202e49dae62780009c0cb, 0x765a4000052ca59400235459164b280010a078aa10b2ae570ae91c2bc61ccf1625a05909894b776550000511c4f30b20001c4aa0b10001c4b28af0001c4348ae8001c4b7cae0001c4344ab80010a0787c1432884388e911, 0xf02544611e10e47e0b23e93c03d88c443ef114fb12041a49c3b9290aa9f4682338e67fc6e4498da5525710b2ae570ae91c2bd395869872c4424cfad01a85b0b22600d04c5dd941268d61dc01302600028cdf2d8000b2c59, 0x64b0ca2ad45ee0925e125264534d69c338ac31cf16d4d46b85908813ee05490ba044a797a9870800f04bbeeb3cb6cac2e60fa59de8813000108ac1580001453596d000388661410003886d0da000389761340000780a252, 0x2865108711d222af87d8324be0896a02461e4949914d31067ddd158000051290781184784a88723f0591f49e01ec46221f788a7d89020d8da8ccaa4ae48649cb48f01d60787c1632c204c9a1432883688711d2229807d941, 0x42bdc6bd863a87a8ae15d31067cb900807cfec040001c4258b90002b04680f0f8061619300400785bca90fb28ab525e1252645358616d4d42c84409f7005c00015159ab30a9152000388b496f000ad9322ca2d20000f11c, 0x289483c08723f1104611e12b0591f49e01ec44fbc4527e0787c1f62411b506a332a92b8099580100fac31701f85c8ae15d2bd67cb117302600028ad82e6000712b72e00000f0f8080446cf83e0005608d17004872c19316, 0x77804c000e27e85600003e03c3e1300325865bc120fb28a4253b4bc9ca4949930c2b6b4d3514421c53c4429204454d4f187348ef08880003c5601f03e0004441f11c07c0000f0f8b0c5c07e1722b8574af59f2c45ccac000, 0x289483c0956235a507c598e090123258187510218870000512907812a21c4611e23f05a2223e41b27807b113ef114fb46d24049c3b92927e07809ca94780f888d861b65c07e0302ae570ae91c2bc590121873485609894f]
private def c_0_3 : List Nat := [0x91b224fe1770000f80a2520f02562ca0f42ac44fbc272f20212197a0012ba1ba532f20000a2520f0254bb45995283d0ab113ee620ea4272ee5dc001779610f92a977000930f79a57fa5dc0024048d2b4bb00023f11046000, 0x2fb16507a156231b4bfcae86c87921c852fa001299542fe0012003a48d2b0cf9ea7ec5f40001e2e1618b90fc2b836c1f030048574ac1732384681982162c55c85b0d04604e0bc760289483c1772f49001d2469590cd2c21e, 0x1f85c81810b2ae570ae91c2bc5901186806609272b0d2b04698b0212125cc860e64de5dd0291f5ce810fd1683a03a19e0102fa5da2cca941e85588c6d3104c4c14b087893113c852d00012a9a429eef0c10000289483c095, 0x524088a9a9e03a4988caf7386438a20144a41e0b18f00271da0b91512a5da2cca941e85551b118da7dc991f530e60a2112994a3a0798777312b45c1ad4628b60f1770000512907803c3e0b183e1e004e0bc7612b6186d970, 0x4e0b9f72ee0f80f1684c05bc7d81d24c4647c1099ca56d7b9c30289483c1631e11d8fa97f8850d4740f343ce60d6c3648c90cbd4855ce5a00001e1f05a13016f1f64267295b28b2f18603e06409161a7624ab4d35088, 0xb01382700011a5dcbb8001449b8bb8002ee0f809c170289483c1f72d07ea1397a4249001d246958020b400002705cfb97707d1d80a2520f0254b417d8b29001d2464b12b22e80889d5a5091fc84e47cb400041e8563697d, 0xb0c4d4bd1334872150e854146cc8c70000b01502a000b2b6189a97a26729e570859522dd138706612152618a0001603807000109d091834872ba1ba3145b078c280085d0da2e24c0ef2c253d2014060c0013625aa9cbd000, 0x300f8c131adb2b618271332f427c6d89a22a2562ca0f2fa7d4c2a155ce270c518e0190da2e1839521de42a272522829000c0001605100c0180025b2ad4dcf6c6dda60d8034061660f6a68198ba138a9c5908865e03000595, 0x30a0008fc333060012c21e90421c000130289483c47682e21cfb88c0189001d2462ec5a12c4ac43c7f24480c0009001d2462ec9625648d43c5a0000138ec21cb4177188050551c311a9483c0d532e3005dc173ee230e61e3, 0x100f8040003ee7d612176000030098144a41e04aa40074918bb4ac1b20a1220d04fb27443c7a3067f240a3f939058c520507d0b91c4694120204380047e9485512d1883285f8bb1804f0c29ba38678cef4113140002c58a, 0x180512907812a21e2ca0f62284cbea1142b5e4098d98ae1dc94a559525525718e90287a42c82454638000870289483c0958b283d88a15af25f62b8d90ee4a52aca92a92b80980c4268446827d93a8fe4e22f314020c7000, 0x114078b8172066c744311c2bc3f0b2157216c34aece521243063a8b234084730491d4d04638001c43a87500031c04c0a2520f00304a8878b283d88a132fa8446827d93a854c7c8147f2711798a0106440021e443214c7800, 0x322000c70130289483c00c12a21e2ca0f62284cbea111a09f64e9910d08c517c9c27e000438144a41e04aca98b25f507b110188450997642b5e62e4390ee8149493f4aa3c00f111b0c5c0639720d01a0000db07d61818024, 0x8ea8e10dc8d44f204c501e07c3e0c894321c475300325865047d8245ee5153b1289784c8a830c2da9a84409f16ee083400007c078859572b85748e15e9cac34b118734a46884ad01a85b1300230665cc183160427bcea3fd, 0x295a507c594800e8c19fc2d1148098004a40503c09502603043c5941e854beb11af2845098d04fa5da0e0683f912a4600c00004c0a2520f00304a8878b283d88a132fa8446827d93a856bc98e27f29e5717f9521a118c9c, 0xa692440324f4991ae5824b44b24a3ea3e10e0029a4710d00000601412a04e37a158b29001d1830d07f03c53a0074ec098000f021c3c000ad35ac438000f01e000536a6f5b03c00012a03009c6f42b164b44520d00004a80c, 0x2003e0678f328ce84a08001c4400800001c418c31800a684791f49b41606c2b82e8b087919c620ae00129013a692457480c0291bcf98878ad1a92308405d196570274a724a5323c27e0000a0135d21a0fe00c8a494a50048, 0x923280fe13f42a84a294500af2484382e497155758840ee0a006000026031295349224fd0aca0424051748683f914a2805792421c0346b8b14f813a4685c814a08aa1883285f8bb1804f0e19ad39879a0408700018c0f0e8, 0x28a9da5e1252924e9860844d4210000af146221c38840000f80f2c306036cb802423872c8d097042190005952665e89a82eb0c2bc5185466e15c000580c80b8000145d22562ca4007460c0980002894806013a68ba403068, 0x4a95a6becb09587f04ac529201f10e8571080002b81e07c3e0420876185b530033b0c5c07e0302b85748e0230f235ccc96231a4698c17362c764f2c010ae0009988710e00028a6810e0000f0f807c192c32600645bc120fb, 0x1080184ac6b8b29352003a9612b12aa448af0be2f205ad3094fe1f48a5139128840000504207727f1ae2c06012a09c420002822345d8c01aa600ce1cc0c07a040bf50c000126a4b5d64fc0000c0280a29f4588cb17926a4b, 0xaf94de9d44ba788969f98aa8150c8d800a8911cc50000752b10f07c3f92324597d0000ea5648d0f89603e0008a47f2b4c4b2de0022c83a9591ae2f4adad35f4619fc087148a094c44a1f2582272d00022754428200006014, 0x26210c70958b31ac0a16f2d0650b40000752b00601443c5f639c154608164c42f4a08a6429940012803d18e0000300a0849422562ca400752b0b416f43c5f63a4150952610157d1c046e3f88400046e90c538d71651ccb0, 0xb00c4188000b1698cc00025f6546d9330fa6580013625a6589b000144a30cb00023c5a05342d86a8990242e86e950ca80040029a3c1fc14c00225c813f86500047f3f9232459680000300988431c2562c9684802100000c, 0x4be089490891109a8448001c42244480003c4648d1262380748e8fb03a002ca8aa25a310998ca17e2ec6017a26c6589e18505d618da0af1463f8ea9b80a8c9e058dd3300012b8dd1ba000cb031558658000b13300c418800, 0x1f00741f0303706cec32600641001e0d42da9a9911522129d8640af146252729252924e9c42f65b656d69abd21a1f5832e62325acaabd424c000d3a51290665e01190000741f01e23850ca210e23abdd30032586af894024, 0x6186725e0fb28a09c000515ca6700008903a0f80f12604872c192f7042c746bd861b63f0ae15d10c6343205309a244451622326686089e1ccd1d458ef24c000710ef1de0002889e13c0009999a33400028a5c3340004481e, 0x40087a14ca795c89c932538803962ba3a27e0012124b9524980049e23c1553e8e550815c000141087ce3780c3f305551c6e412830b453400c1a03d4a191e47a4e13f3291602ba4404e908cac4047515d1099803c0747c126, 0x3f3055062a38dc8264f4251cb4991b27d8ae8c516cae27e87a2c43944e8105343e14c0023fc783f84fc000840287ce3780c3f3055065305471b904c148e74be968573288009fc398531612aa4b8ae395188570011ce0a415, 0x22061437d861b66004e1cc3c666ca3b8c7580603a083152421e702665cd782f0260001083a0740001603786f0002d8968fa1542c49f8b10002893a93f0003107d0aa2ef6546d8b107a0f4000a207a0f4000840287ce3780c, 0x2da9a844292044bd54984007825c1b09c644b6c3eaab0e8d940c08e1062a5e711678edf0a10360001783a074000388838740006589b1060bc0000624b852052ca88d2ee4b4621331940f4588bb18032c9792b2f43549a8bd, 0x42c094282463ac58860e63a070537b982fc1fc89bda11e0e40833c0200001a0100200000800e88c0400014597e0dc0001d03c3e0b183e1e003125c2902850c6d10e23abdd30037064b0c7d928678090a2a765a72f0a7b0c, 0x46f160080004812b85300c028210f9c6f3f305551a1e8b095525a278af0a50043e5ce8121b2318ea0987801e07c3a07c1631e60741b10b2ae570ae91c2bd3944c30d34858884cc05a03501b96c2c8980198232e72f01814f, 0x8de030fcc15418a8e3720993c0404731914c040004590fea8c4700024c1fe54a5546f15e3b4174828b60b4754061fc0025345d15e3b4174948da0b4754061fc00240028210f9c6f0187e60aaa38dc8250616893d2b80821e, 0xb20010201e11e25c859572b85748e15e302588c92d07645909f0a60003884b89700031a7f2b72eaad93007619964c192c35ee9793b024250534972836189ad3509b164221be897000388b008f0009003b9290ae2100a1f3, 0x7494e574ab43c8c50ec8748e9124b0100001dc1389502004000077028210f9c6f0187e60aaa38dc8250616893c900948570206502aa376331625724485321d0ec36409080228100002989b1960bc1647b04508a0002c059, 0x4be690c094f76c2980001e1f00758619c9783eca28570011be0aa0c5471b904c9e5d22e22f0028640e929a7d4632ba934164a209e43a2143d1f80100043a87e3f027000210060143e71bd519f98dd05504a0c2d00405c45e, 0x465cc1802162c7b0e73f612e0005359526c6582f06f15241474b4514c0002c4b41520000f08911e15c532952c855cae15d2a253cd218176c2980001e1f02240e83e1f63f0848325861001e4e50489d8a915b24a511832d3, 0x46c29a2c097210001004168fc92910c5814c41c002368ae29916a318b12b84b8fa00025eca9332f44d454d861b62cc4d86c65e25c000580d81b00001e07c0744485712e42cab95c2bb395869812c4424cfad01a85b130033, 0x1080000100c00d28508845000051079f35d20400000c028210082e923e2304aa0f8dea8cfcc6e82b11621a09419278010774804a47d0e582d5f8471084a32b88847690f1602282700400125a378ec4400057e11d2b883a31, 0x4c00c961840078350b6a6a0489d9911522123205909424a53672af65a6af4ad82260c140cf0500002142b88903a0790c0db2e03f0489572b8574a893129661ccf3bb22c0001d4ac1088464d49b2451d87090800084504476, 0x752b256a5821104e122084891d8970000040300a0069426380c819000008060143eec46b48100271c2be9fc3eb1410004512b1652003a1872b021941a8b520844258267fd0454a8e9205194ad10a0781f01d11215c7c116, 0xb0130260004548600f01d11215c978db2e03f0489572b8574a893127261cc63b81220000f0f80ae2240e83e454861300325861001e0d42da9a812276644548848c81284949d4e55ecb4d5e95b26208983187318ee097800, 0x1220010c22a2981f048d9526c6582f04c0a43b8793471220000a050118008063118e15a6bea183ea114fe0958a11652003a1872b02194125c8763a12246482240a2a1236549b1960bc130290ee1e4d1c970000b014829000, 0x95927640c7647e8c9098289392b655c244128100459526c6582f0a90d43a4813430500002c06a0d4002b4878a7400e9d8030004b80a0501180090c1f508a2562ca400755be2e893ad230cfe0432822448417682684d04476, 0x752b23392e004032be8e08db174fd42f2104bd04c749308750b21390a4b80049e8408d897800414836101080000502808c0322562ca4025c008141081c07ea40a0a41b08014000075176be8282100001420a23c0a00003a, 0x82884d518951b21ce2b8772529284723695d0da4e1151c121cb421d1220000a0501180644a80212316633a400752b0019fc89c0a12c12e2984884849c46d15e179fa050000488140a02300c8958b2900019fc89c0a12c22a, 0x6924440003e03c95488d861b65c07e0302ae570ae91c2bc590121a42b061c9894f7784440013e89480c9f800863164fd93e0009291b1158eb21d1421f85c4b800240074488000504090740601440b0940108c0320a107b11, 0x95244636c5a04c3c00f03e1d0074448571f058c7983621655cae15d9ca26186962213300c418d5a03501b9642d8980198232e72f0c1030042c758b2bd50a460121d4382765cc3e435209800111b2a4d8cb05e0981bc77105, 0x1c08fe4e0260000502808c0322449120483a03102c250040a107b1182884c4a8269612961e22645a9064391504c0000a050118064489224090740620584b0540102841ec460a2135462549708e95d0d91882790e4fc8aa1e, 0x82884c1342006d48e4c0e047d278130000a009a100020282300c82841ec460a2135462551f85593c5a23b0361b21ce2b87725e4a41b0000282300c8952448b6574a543c8da54c3e44e0d8000140a02300c80c40b05413168, 0x122002574a545e92a2b43e4702440020911c2380008e4631591d23887c238004378ae8bd1d45611c00109a112ec1cc000020281404601905083d888264140320ac983f284e369764220d8000020281404601905083d8880c, 0x1e43b9a39180000502808c0320a107826004c441b2098da481518951b30de2b87745e4a52aca90116549997a26a132c30b213e1b1998d9000140010141180641420f622a8c1303611d0590492012a245208d98ae1dd25129, 0x1421042000108ad0d3732108002571a634c0059526c6582f04c0a43b8793472380006c8140a02300c8910040a1078266220d904c6d3eb04e9327d546239050738ec481109798f28bd0f1fc011236ca93632c17826052, 0x2402548c4a91231b4fac13a4c9f4064252eca8c4720a0e71d92aa299611e51c2273f92348e0f003c0f87401d11215cc88f826850ca211d5ee58c79a60064b0c1e0fb35ae60b6a6a0489d9831bf13e2dc9915030e109ba08e, 0x8ec7d4902a312a0304897684a3648c4a911d0f888a3844e4a6528770067f246a1b2383c00f03e1d0074449911f04d0a19445ee58c798320786b5cc02460c6fcd825f30efbc210420000502808c0320a107826004c441b209, 0x26a132c30b213e1b1998360012a9204ae050000010140a02300c89505083d88aa304c0d9049208da7d4212050e623a5497f95d0d9178260009548888e0012c21e2380e6000010140a02300c82841ec441320a06c82636873, 0x22ca9332f44d42658616427c363330a0000fb0422550c62c9f9084000212053f305a2ca34459174210008830c416c468ba8111a416084000228024305fc140264140da0bc9d4268453e8d006c00104a2f0116549997a, 0x212b50640b213e25272925264535c0af65b656d69abd21a1f5830225cc61ddd9672b2f44698000280320aa0582c226ca88d1544b4621331942ec6012b2f43549a93c30a36cc81ad15078ccb9cf810e58418830008cc13891, 0x8ae92a0b08317e4687801e07c15c7c1632c234ce58325ee086c30fc18e570ae8203be190b9162644668b98391ccf813797e0720005f81e1f015c1f11a028814228024305fc14024060714d5d864c01001e0d42da9a991152, 0x4109f64f0e023e23009c4582c7d83905094a09e2ba4a1a11c909a248fc8790ec870840012382790e8850f47e04e0001343006c114012182fe0a04a80c0291d20ad2305481508c17411278078e0084480464a53ff1cc28091, 0x2a44256a0c81293949294d5ec56d69abd60c4c41118733ceec1c80023d27240a3f0840001343008a0090c0142fe0a01b03908505d09a118e63410f27d8f50724e1fc47f2041c80006c114012182fe0a04a8260180508f055, 0x2004e2cc69afa7f12012202e8e04817d8af05e40c2e4a08fd02c1602e00022895004860130148600e588d6902004e2cd7d3f890091450958878250421212ac4291603c0f80e8890ae980192c30800f07c0d42da9a812322, 0x62223904cb04701c00b8000e4226ca9332f44d42658613e2dc383340e00005f91a03c0f82b9912864388eaf74c00c9618fb2505b5350245a827c440b7264541c10720009025689006c0001c84512a0090c0260280d988d69, 0x9801208a4d05d0887200005c1c84512a0080a311ad204009c69afa7f01c45008489c210000721144a80202e1c9888100271a6be83802e0000b84504c0090541793a84d08a7d1a01c80003908a2540121802e0da2ca0f, 0x8e00401c80000486022895072108474b00e40e00b8170001144a8020728602108e96005c1301423d2720e23f2d089e40c7a3f805c000020728602108e02e1144a8260289f43949e01e38009c453f248094ca50ee5fe1a072, 0x8281c81443049689513c833ff0e518a1d94c0a00009543c0a116a828af0bd2013e05000240c7a3f81c80009502e0980a467149151078778da2e0fca094a70e64e23108a0001c802a4727505042000ba40c81900005c01311, 0x4a23d0098000320e40b82602823009c4541e7da368100000641c8420100200009502e008142098da0422ca402440d8484ac956022ca9332f44d43558616427c27333010000228260040300a11e9352720bc1c47e8d909968, 0x8b319d201228b5176179084ab2061821c004000065300320213e83902e0980157d1c11b504c9ea4ca1009c174274be968130000640427d1c00e40bd7d8da8264f52604c0300a0550270a5029f684004c000080320e401213, 0x2e0000116e028002bd80801927104c9d93604c094160208150941502600104a510208482b01300000a510100008fe4ec9b47c030000028ee02000014018008130170720644a8080215f4700138db1d20aa0240a7d8fcc4e, 0x7c078211641f63f16983224a090210001c4448210000ae2240f1510725901c8001c4f201c8000052181b000a689f40b80804c7f2460284a282e3a8170007f24644a0500000101904c0024ad260320016920c8b259519014, 0x4a2090185864c01001e05f1a85b535322212b506408812939492af65b656d5e90f21ac181126d5aeb98cca932a6324bf0a85561d145b6420820022ba901c1c8df3e908a0001a0440e40001a00e01c00028b4608a0002b889, 0x1d03ac7c1481e6584229cb0647257b821b0c3f2cc90b2ae574101df060190b930d644c503c8873345cd428d81ccaa53795f2fcb99ec97b06af4c419aa226185a9845000145b08830000787c04207215c4481d07d0891f41e, 0x10a00128d9526c6582f0a905c3f9470830009461123e46707a2b84511a268188b61940f4659361aa6589c05e17a184c00fe346539db8bc258451d33ed37c1140013b172b5c308008448fa0f4404a30540f03e03a2241c842, 0x95ca8cfca0c4880a0080364a211695a3050908a0f20410709c4280043c910082518292582288386d0790ea3e9001140008303c15c4293423a21c7d890106000710cd120000710ae10e0004190b2b85744298110a000711e1, 0x3f47de138910011b236813a689f62a45a12092c08026a4c848b2c944182400045a8a91b6365344fa214040263f9230142518ea86505c610c11ad09a0d10f088fb20584e2400046b4a2428fd42710e0029a27d458b48b2ca9, 0x2701785e8613006747f14a76a2f09611474cfacde0310007de0a427a568114241e15c0000a2425a492c934300749f8438b810e00169077458290930950002423646d0274d13e80804c7f01425148400c3b8a449716218213, 0x2f0f485c8000840e42b88903a0f80f1431b4475300325861041e0721f65b535024644c196a08813e2dc4a25f2a04c9c1adb2a643c3ea6d5563243a061516404390000a2d10308004a22344d0311542d86503d1964d86a996, 0x1c89bd5497e2beb99ec9781720d489b531781742e8000681742e8000a2d805e00003c3e01c8571120741f07221655caeb0d5a0b093216c4c00ccb9830042c743cb16048430100e635439137aa92fc57d730b90e4001299c4, 0x5a82204f8b712897ccc950264e0d6d95315043c3ea6d5563243a28b6c84044006174e038de3e901c0000f0f807215c4481d07d088859572ba26186ad05853013216c06e980199730612f010b1d0f2c581210c50a080ef8e6, 0x11b236813122b480b890a689f528a4212a0522f21310f19e582a33f22e13f4159522ba1120a82925916a3c83c0c40f03e03a2242b8390843a0758f82903ccb08720ba50ca20da23a980192c30820f07d96d4d409191306, 0x93a9463ac1640a17525a240c28ed1c4594640523007714086e904a601c0002ea24881158fd2328af1850d86100119e3323b0ba000b794c06289633c664761040046b8d48ec188008d91b409d344fa05c07010a4c84a4a00e, 0x26104b783110e945258488ea8aaa248d08689c61aeb0ee2400000802018526a2a44abae3a8774a01c80a46546421c0024748929839000005210308004268440804100003ab49f3afa7f23844e0260200649c08284d05010, 0x12b0b902c164a20405e0c795091d224638c41810c46b12000126a27021149088c7000944080140111a62a86016f196540b94a02f0002164271a05c8000042d05b8004768e2348950008c917c63122000f9d69af60200600e, 0x60522f2543f92b10f24406c21c0000e10f5f40bc6f6221040b80001c240438130831bc438001215ec0400c938c463746f4322444a96f0290b902c164a204043ca88d69103046310e002bd808019270071f312114048814, 0x4551610c44a1b20028c519a343606c8d800146eb454c1b20028dd4dad034e52a4946b2546c0004808b24a8d3001512b38d0000334680cd000016b28d0000016b20cd000016b08bc0015729c55dabe2400016fafab48b2c59, 0x8bc8752121e94b20125a7808a114004ae48449a2f51b0ee3800022c4fc0506c800afb4d13e80e2de21c040263f92303c003a7522c4853c178c4ab1540ac610c6698aa8b59aa40d01b092c6cc588d6878304ae10e0010e225, 0x5471b80980002e03820845af748e4ec9b0268fa378850245bc3094c01c000f9c1a8368144280001c1040bd7d8de21d519f9051054042125a40401b0d908a1dc94a4b24c21422800afa21d51828010b486c8e08de7e40b814, 0x10e124000e21ee21c00205afb5a4fe0080182a8620ca17e2ec6013c3766b4e61de80e2140049d936820228000052200b80002e038098456235f691c9d936d7c0700001c04c0b96f10e532bdd2393b26c30a3e024114001f3, 0x85c8144281e07c074448570843a07c0f3092090181bab0c9802003c2da9a9910c8128b6d8c10d35ab98bf17179e168000391120741f2053960c97b821b0c36ecc90b2ae574100300b45c84530d6284302488613c399a028b, 0x1e000122a4184a3ac0021841315a1b23b4705fc39c2d95b4803b8a00e60000f0f808415c4481d07c814248240606eac32600800f0b6a6a6443204a2db630434d6ae62fc5c5e78e00015f6b49fc0100324e1f38e011448895, 0x1e638039a3245f1665723b8783ae2bc37494b9c309391e0090e58325ee35cab95c2ba620c63b81e80002101e2724c47c0390ae2240e83e4300c2c32600800f06a16d4d4c8884ad4190252729255ec56d5eb0604461cc63b8, 0xee9607b800afb5a4fe0080180380bc9c0b482a0b9153ef274f9a183ea3d0428734648be2ccae4763ae1e45786e929738612383d00000eafb5a4fe0080192702d20a82e7d50c01722a7de4e9f303c0f80e8390843a07c131, 0x32c17842852b0c36cc009f1e41387bc564648be308eb86e7e84e3470343b00c0180002c4968181422880c00000428851000144db85100000a284508004ae3b0760002704d495b906680680d0004768e22cc2d4654821b0a0, 0x264285dc04e3080680000272a1380024a0200e42b81e21655d682934c85b05a8ac0b819032aa70342940d0000a2ce80d00001d5f6b49fc0100324e05a41505c0b9f31e9138ff22a93a8242e9153ef24aca88d2665e89b0d5, 0xca0001c8571120741f01e286369300325860f0b6a6a048c898308812897d6da930fa27155b680e81380024a0200780b8422720e42b88903a0f91520a924022b481a26850ca211d4c0b0c1e0fb4d4c18a2ad415697cc64bc, 0x4123d22705d4547f80c01e07c15c1c8421d03e09c8f31c03de2b23245f16630c2d0c633c75c373f515d25425034138859572b85744c30d5a0b08c64c0310990b60377700cc184bc0ca3d58e82450a7208bb9c0300012b8be, 0x7c42cab95d61ab4149ac24c85b1300330b85cc1802163a1e58b024218080f60863822284f0e41cca2d54a6f10e57cbf2e67b85d01abd06806a81a80045e87a3201a0015f6b49fc0100324e00e02e7cc2d20a82f274fb915, 0x2005181a9431b44757ba60064b0c2003c0ce3ecdd96d4d4091913065a829c440a312897ca013a70cb6ecf15316643c3eae64daaacb88c90e8a2db38fd100111e78350000d038a04088d08220004a70d80f0f807215c4481d, 0x5d728c3bcac07494e3284400005d1c23944f0f20bc8d3fc0d40000806205d12a550c32351381a85b2990042906a8c922c658ea8840d00006289c0d42d4010a60b81e1f01081c8571120741f4568c83851da214a71663ac36, 0x50891695cac48606800018afa1dc18c5806a1281a800afb26e4e8183e716235a2e0c12b81a8009372741c2375d60c4000080348244889585c068000170100c40d0355d72c0220774768bc2701a00129256a5850523427000, 0xb016c2d000afb5a4fe008019270070173e6078740f81e6069028e082d26ca60350c2504920431870ac3d28448b4ae562430340000f0f81e63a00c57dad27f00400c9380380b9f303526ca64150c25042183524830e15848, 0x226182e3490220012b8ce0b80001a011022002554ac4a60ea3285b0011951946485c8244a85a00006acad8626a5e899d7dad27f00400c9380380b9f393a5301a8a70b5234a092414615021b36186876480489589141a800, 0x10b5f6b49fc0100324e2320c10ba35a385d72992a8110007cc0c05b0ef5a4fe008afa0324e0350342142d0d511a602ca8db0bc4e0cb13526c4ac658b126694c59cae464180d0c2e8d6e3d1c095132bad04b924aa1bc82c60, 0x3f80200b80c9380600d03510a168088b745e87a2cc6b85d2343e23844a1dd758110007ceb49fc0115f40649c0300d40d0850b42684685b0ee0462cc6395c8ed04d1b0d51a82c01100016162058000044f98180b61dc0d035, 0xee1823581a06a8fd1649c0300000705893c5a11ba275d60d40016f03018008c6f01c8240d0350b0068000029321600046e06aa8c1a8008d31ad1c8350005bd16060af71ae34c5044e068000118bc5f40c00001d5a4f9d7d, 0x34000b781101c060040583f95ec018770c11ac8d8350300000c0118de5bc0701a0071782d83a3f82dd0f45d8d60da2848d4248960ac9805519c372100300025084a9300aabe91b0540000c0770c08b018c6b034000b7818, 0x2e45517a098da7d61a81aaf2904758612383a0248f00480a8000175ce8aa1b861482068000112df1bc0c4598ca068040b75a518e5700c9388264ec9b45c060000113f9232bd8780d000e9d48ba78879894aea808702198a, 0x860c6815000022c44072d2af60300bc9c31305e4e9f722a8ed04c6daf3158faa2f86a068154378ae8141ac3c0c29280d0002380781f01d07210878139262090e58325ee35cab95c2ba620c63b806a00007011312c460b9f7, 0x2ca0ea2e85a0000440c31141447a9a02a09312abe03a8ba124000116228280757941b1d50a0498407d8fbc29092001029fa85212400011030c44074590340202c1fc9180a10506800686106c9e0ee292308e58ea8dd17241, 0x82e7debc9fa0c726105a0984018c0021442509c31800092038fe57b0061702e00000a1702e000a4216e2ca354932642e0004808b24c85b0000440c31101c8288f0490b48602d9fc9181240001789c8a82d80005404414008, 0x87c928248003ee8fc8a83587d2c1250350008fe102380e11591922f9525e41a8004540d4150000220380c3110541260bc760b07dc2e0630b40324ec9c22a8c904c5c8db1583b9f54701cd75a0587c92830a2a06a06000311, 0x47e0324c41e4fa2b822a4c8ad0f13f2430ff2b8228009610b44723643d15e54a3408a00236c173ef2481a8459301261385a9610b44721e4872a62e05b06a00113a4c8ac9f921ca92f21680012a09289e5497943c124004b0, 0x93b2613ea120200d8574140934ad0228483c0d40001802603a0b9f7022a8c1400803405e369f50541864683540a1142d05b06a0002da2711d2c02d8009525fd0f4ae0b60009500c93b27039a320b40020bc6d3ea7de49115, 0x4595f23bc4a8968ad1547c0b40010011584e8f90241e08a00007011030a8c1401701004e4941706b1bcfca0c93b2613ead24240401b2008294ad4241e4081261383500003a0bc920220615182802e0200981a3ee0d4fca0c, 0x3ba194000e26f41700049b0b91f032c58880879134a70b48b14105a0001723e49b44f2c12ac570ca8792985a0ca0022f4394588765386500126c2e45e8b01dd162252521700021c43c1682e0000041682d000937486554ae, 0x4428a22b845000196ca9332f44d42cd8614e28c2a3360ca0000f03e0ae0e42e0650480c2c32601a85b5352d411029c51925274e14328000722240e83e03c72c192f70436187e10b2ae574101da2e4c34c998d64408cb9bff, 0x21655cae15d04866819b0d31a2284f02163a55873086182a2da38ef0a6002ca8aa25a310998ca17e2ec6017a26c6589e1850b3618da0a71463d8ea9b80a902d930dd0ce00113a37960194000450b48fa3ac960cac2d88440, 0x47ca8e2506703c0f80e8890ae0e4210f80b814d300325861001e0d42da9a812322212b50640a71466ccdc0949ca4949d3865ecb6cadabd21a1f5832e62ac5acaabd40a6000210391120741f01eb0c36cb80300c85c826853, 0xb0c5c07e0302e442cab95c2ba0cc1197361a64810b1631a764eebff0b80001c85707c07930032586350b6a6a048b50440a71464949d3850ce0023780841905509036020a8e2c21e45d2b89511e0a640d10c408ae93829800]
private def c_0_4 : List Nat := [0x6201805ba2e95c1140046f0108320aa1206c041518450a726e0f05a40880024845000a8c0446f4190550903608a04032c580a6879174ae2544782a053000172ca9332f44d42cd8614e28c2a3360a80000f03e03a0e42e067, 0x9552b9160490000d40c01308a8288f5344fa04551828010068070174108fa9346d3f28320aa1206d2583292a952879174ae0760000446d0552342d83b4580a80003501c0440c2a305005c040138de7e5060455a447a4da78, 0x760000c01308a0d5054143ee0455182806c0ec8f0080340380ba1e0925fd0e2820a71f11644044d29c2980000414cb28038b4a08fe4880a6000012d254614c1425391116913a1e45929c298005462e22b8774aa29029800, 0x22061518130500200b83508a0690511e0540ed0600e00006008aa30260a00701708a0200d035414478151f982a0ed0903b0000ec1a8180261150511e022a8c140080340380b8368287dc29c3087289d3f4b094e8950ec7c, 0x280440000e8871144611f1f44a65287745a60c0980001c231001fe91b2255747b23eba53ed261060442c05582d1f80981848241e528110000388f983afc1dc948180000390d22230604c0000e419164b29830740440000e, 0x6b2790901382c395288180b121d20a2b95d2963f21d46e25e2c03b00000a4b8350000a10d02a000038c183a050002b4c4b0340010480e1187da229f7886800ff47391b1ee44a1255c0448f49c47e82c2c08390604d0d220, 0x3fd1ce44d2b55c0a9424598f886515c8508a90522cae94a25d2545814c14c0000e30715c3ba4a2521140001706c8001d80001c230fb4453ee0441d8088a48300880001c230fb4453ee0440d20988647d74aae0551650ca0c, 0x2020c1dc1523f1cc2a98308a1de429294563702c8000a9296582534731602a80001d10e2288c23e1520b2338b08f05305400003a21c4511847d20a454952b84b8a68b01500000e119116218101060ed74c1a4fb0548fa00, 0x6fabd96d95b57a7148687d60c089731372d6565ea85c00016c0f01d1120e42114b0b850ca203c60c97c9b99e0b60002101e2960e4ab95c2ba4dccf05c0016549b1960bc1a8549021d2d0c2d8004563702d00001c23222c43, 0x1ded20268004ae3083000001c230fb44388a078478f80840e42b88903a0f808c154240404183b3ee14c0d02a23f1d957459432114be4580b72b9300325861001e0d42da9a812322212b506409b1102c8d98949ca494a6b7e, 0x230550944302020c1d9f70a60681511f8ecaba2ca1908a5f22c05b95c60c0f03e03a2241c8420b96186d9701f9664180642e4134859572b85741219a06608cb9b0d3022284f02163ac58cf9ce1cc7a8431377eca2c3006b, 0x3ee0460aa12886040418538ec0ec0d2ae0551650c85983447cc18450ef058be1298b01682dcae4600d426d9511a2a8968c42663285f8bb1804acbd0d526a4f0c28db3206d0eb98b3aa2a2059b9104e4c2280001c230fb445, 0x388fc1b4632764da3e09a0002284d08a002b4d4e09a000228450014da9bd5008a002b4d510760000708c3ed116219f702306a0aa1202020c1d8530351d95702a08a1502a92994a0d43ba5301f1780880001c230fb445, 0xae4170000554a71beb480e11847e0d80c4660202c02a48f2b92201031e20e28c434041640046f08b5a69c83b01c2308fae98b11912a46509a14ea9d3c40c1dd890082535012a8a608710d0145144b51226855000016af053, 0xa80172bc0430a9182a2575aed5de4f2300b020d28a4488663d014510a8000040554a72b80708c0d080915a1d88619441c150b01502a0008a2801108658e891521c850d000118a2f8fc1940005c0ca17000005ae619400005, 0xdc16119a308fc1bc0024748863c370004388965486a001512268680000388fc1c83613519c640ca0000880e1187de3783b0b354c2a0550001dc2aa538de116b4d3901c23174a7d12614e9e57cae003c94b1295d5c404026, 0x6b2011787000094d0523306b27a0b2088c009d2187100092d1285822082a4f0700010708f20a0de000074458de0ec32d530de194000778de116b4d3901cba429d3caf803c94b12011501010438a21a1152250d51625721e, 0x221543280e23e1c236d7908305d0520893cb491612911d2a529a3395d058280270e000013a4504e000072e94fa1dc088550cb1148fd6908b4e429d7ca7803c94b1201009aa02020861a0384a94a72b838c1708284c37460, 0x17e2ecbd13632c4f0c284cb0c6b55f89f1643b8e79c50d8c96050de098000072e94fa60c3b91fad214ebe00f25209a4f57e0e00000880e23eba42a8650de1c21a03aade94c49cae95716abc84182e82893c1604e15400077, 0x1300f0422620e44481d07c0442800e0aa60c4611fb0c36cb8599060190b90460d642cab95c2ba090cd03361a61c4509e042c758b19f3a8398f508675ea2c300ea686180000110a01540711fb2a2685512d1882d8998ca, 0x4101000000e0aa60c3b91f85e044462d24584a52aca92a92b82804c03c0f80e8890ae0e4210f8262181300325861001e0d42da9a812322212b506409f1646ace28949ca535c0af65b656c8687d60cb98c39676e6f44ac840, 0xee47e17c1b0180215702a2529551b46a9368e82600001c154c187723f0bc0888c0807de3787083748c8f49a0188e91b05806b1a975a4d0800002a81101c102378708384782000001d1142a8110de1c236d790821020bc9e, 0x90a910260000800382a9830ee47e17811118ba4fbc6fad21313e853af803c9480804c955250188d51620b23a0b41402c23095c16e21a028a31f035060000038461261072ba21a4440521628a000a000008c6fad20382a983, 0x82e10509c6d148042b4a5549414ebe4a901e498044ae8c080917c800b487a4281100003830445080154c187723f0bc08ae98de132b4845a729f429d7ca7803c94b120100992ad4040492a2c0438a21a11521c95c8c10f417, 0x458883baa603974845ad34e69e312a8010e2285301e021010680ef5f094a7d04c47d2522482c8da4f0404608cd06c620800020ba1124d2ba3024445f2164021e0800000711f5d20442a98385e1dc2006088a13037a0a, 0x861a02043049695512c1785e44243c9e473156345204308345046082c9142000001d11408b115d35a42980f0108093e82607754ebe11f0810bd29cae09905d08a440dd1801ac8045e100002534608ce4f41641009e3004c, 0x22ba588d690807e42a8080c014c078400000388fc1b018180002ae0551642a8000220388f84083906c8f23e41b26c0dc564748e23404000004588845ad34e41d80e88a47d74a7d0a754e9e00f0ef5f18900804c4a6a0202, 0x88a1900406bad2154fc86585e0a8c1877252955014515d21aa26d740b95c6b809383906c8f0ff63326c360000c80202000e88a046379f98d71a42ac4b89089c3580008003a228605a403e379f92cb164c183a0c800007445, 0x8a260e178772529562c06c95c8783753c0321c18924a4615020b8434892143422a08a0000320fa4481a92019032000320080d75a41506c95c1000711f88a154fc86585e60c3b9294ab1620e41b0944787f86e0000388f840, 0x3a0f9300325860f06a16d4d40919110919025272af62b6c188c98c0d6000028680d000003522aa7492930d38b28d524c950d000032d35aa219400538a9f5483280001d114320084041008fae90d75a422d390aa0a8fc865, 0x7fe0040003903c50c8e8671f65016a067000078ae9440bc0004689a16c0f4658d52702f44093030c539de8520001aeca93632c178170521fc3c9a682e0000781c8422721acb815c2ba464c606b0001080f1391f00e42b889, 0xa7400625c8c89322a2446c8dc194480bca787e434562624842b1d4082c33421a0741759aa2c9e1a15206c2258b00ba0ba3385e1480f03e03a2242b8390bc19c859572b8c356818c326990b626006608cb9830042c58ef9d9, 0x95d10c4b813000046375690c0020152ae01c47e0d8034aa8f0948580ee60c0a04d00600008c6ead21800402a0aaab80711f83600617c680b21341c1f985c04d1c49a0060000880e23eba6228400c80210104555d5a43c003, 0x4a67e62fc4312e20c2c23046609e0b040000046365698e00388f86000606c0445885e0a809823000046375690c0020152ae01c15401c5802660c3b9298c41288fc1b4748da3549a3f206e1701b0000040708c0b2135299f9, 0x4c0eea9d7c8b21dc9480111847d2522482c8da4f0453f310c418584608ce3104500003974a7d0231bab48530860980403baa75f03b929002150284620b08c0228000c003c218000231b23801940c0eea980101c2308f854, 0x8d80eeb4c700020384611f5d208ea98530ef5f0948408b0956178a60a910cfc82300008c072e90231b2b483baa75f0298772531c00ca060022308f84085e1c23101808a8c02c08324c01c2000001cba53e8118dd5a429843, 0x8e08641d80101c47ea98190a81de17870252955254588d50591d05a0a0161184ae0b710d0145189a1a82000001cba40d2a3ad214d57060010068000010220384604040006a290550340022804055c1000053589010000011, 0x1da128000e21c61000001a01cba551c590501002ad7c010180140000020440708c897121000400000040880e23f1c2365690460690c8430100a82041b0b260e178772528d92ac9b8d48e8118000231b2b482303410c0402a, 0x4de5cc100f82fcb98b53161c8aa4afb1d0486c84c4c006f2f1428790340040711fad20ec218080aa0a820092432129cd0d60a106c2ca073070be4d8774744a6352550400000080e23f54c3b8542530bd2a97b7ac140000e2, 0x4aa17c8203403a00028b4a0680001456903410c040554320040708c23f06c2ca0785f26e0c83347420d0846a0b05f0198000052541980006812c180000ae42c1c9575a09913030d5841781f01e2d80c08608903a0cc108e6, 0x16ab820000016aa81e0001081c8571120741f01e0020388f81a0515a41d843040020a18da23a15415260064b0c1803c1f68642516d4d4091913065a82204a25f5b6a4ca990f0fa9b5558c90e8a2c19d530a81de17929, 0xa75c03bd7c03c10eb8929aac0982e005ae9566ad0208b095525a258d01608823993c0140000e5d29f408c6ead214c2182607754ebe4590022308f84585e94c2a4aeab67e64f44346020c2c02000008002805000016ac005, 0x875a41d8080aa0aaa9a190ee15094c2f4aa68ca73bd0060001181101c47c3003300606c0446e8b10beb485505404c018000220388f81d8dd5a402860010154150038b004c0dc2f03a00008c6e0775a4072e94fa24ea9d54, 0x3493654a4495d189298130012c23423603400001a18022c441dd6901cba53e853aa610c3bd7c04c4a50885841127802ca94aa8e6340130008c2574624a60140000101c47c1181d1342d81e8cb2702f4018050340a098186, 0x100a95700e23f06c0081a95c94c2d98385f0643ba362520680001a4604780d0000c004409c700020384649d0b09100803548420d17c438c07e40d00002200d88d690020388fa183ea04e0d860832021042ae05416108810, 0xa4121d068a082d1812281b00004409c70006c46b480101c2308fc1b0c00215702a0352a40d84d95a1dc94a5514d10e0c9f945b1800d00002200d88d690c00215702a0352a40711f3070bc3ba5525206c00011006c46b4860, 0xa60eea9d7c0372a6382060100640088c93c8c02c0834a310c039f940518117c804540b80380003403974811006c46b483baa75f02987725204e382060100640088c23e95525c2f14c16221a373f280a4f44d4728962ac68, 0xa6b57abe45924c81907c9945c8de5480700003974811006c46b481a0a60eea9d7c0372a409c700328193e80111847e2f807508060042440b08f91804c82c7e413c4312e00400035a560200001102717c072e9006c46b481a, 0x3569954f18171c1b5db3ec242020002458ac8250a46800e0000080400a0000080300600001418006000072e923e04401b11ad20ec09c7003414ea9a060321debe1290372a4008074a649a4f42f0b092802c1641a00400518, 0xb109fcc0a9c550581595870161f96c13d04967c231cb042c58f39ce7922b5ab3b6038020000c69fc02926a0487c980f59602d364ec3a5eb116303b08b2ea0c9618cc5a809141af7292495862d34d69a857888136a49bc822, 0x8e2743dcb60c436d37166012ab54d3034f472c160b0174b6ae02a75181f55509b558cb0830e96cc6add40f900c000052504a328926c264090bc0b43e2470611da3f93801c030c69fc022c30691a563068adf38eb2812896, 0x3ecbae3422542c866290090008ee1f42d1688be1cc563f0826340080009465124d93b26e9185646ebac3b96e4869165600700002928ca249b0980325002d0610242f87c48d1fa3b93801c0402905769806bdb4d839c1f81f, 0x4000240000400d222150168300281c22747f2364e2253fd09a1651b4828703bcac95a8bc0400002d060050044a2942424a249a01803a3f4772700400985f15e530b445f0e62b1f800c0000525000891e1d2548732b62b077, 0x825064688a4858040008300100b006855220040665d61dc0480d4765309248d0160180000400d222150168301997587709c02e4694c3fc8fe1342c93890517cac01a0010042d4868763a0f145e02c000049110aa43428, 0x85522113c8d44a7fa1e80400094526ca201000003431830028024b04aa02215251909289128b98a41c86f80746483232007000028034b04ab0c60c0040cd22128c2694481217a474a88d0b702d00f2700446442c84e34008, 0x40805c04a4b87b0b28d8160ef26e560144188ed0fc668a28440580000201004c7202a0280000284c024000010060300b2068620b51a0b80100000080a00e0000200309001800001008010000020080100000a00801803808, 0xe00c0580d010029258119581de8daeb0932b81c2384648322b01100001c008030160340400a4960380125407526c3ba0c5d71591c0110000086f8020000061d4ae4a6038000028540340000400a01c008030111d60b115, 0x200c09a4b02c03c62c311b20440000700200c0400a0160461881349600a5849c9368e10622f8ac02c0000100a0100681722a04c0000100602c0401693926d0622f477158088000020200580d0232700b00286202c00001, 0x4260400b800006004038050140300b00b8cf2c1268c706c05c0000700602c050134960464e49b02e06048a324132b82ea42423194050000281de8daeb9488e00c00000e02809a4b93926d178140ef46d75ca447005c00007, 0x100580796509f0c41d45d89c81c058000060180080b0140300b1658620ea5601701a0643acb005e0280000100605c0500c02c03e1880b2ca0ea2ea0d0c6064000030020180380b014030b28168620ea5600f02e1d525b11, 0x1c058030ee5945200c0621064e01812203c0000500e02c01c5201b194078772ca03018c9c0308c80680000c00c0580a00b5bc0a45e46424e4ed232980300906101e000058054888781b00d00000c0080501404c0623e, 0x8024308150120000280701603407c520889351383601a0000580101a03c0a4ac95495129c388c70e8fb80f00002c0500100c00c0680f0280440627d02d49a33a1101a000050060269f408d260220000549c6be8be4e813, 0x308ca28cae43f46e560770020000200100a00c0580a01e0340447596128d758160ef2700a4ac43e86e2886141804a4e8010000100280701a0223a9154548a646a275d72983b83a01c03c0000b0020580143100400000805, 0x160040245585abacfb8770292b12a00e0020000200a00c02c0380300203c068088ea93408496a56211424541489f5210770712b65620c43687e268040000100500600e02c0180f01a0223a80149a0424b52b5089f41c20c, 0x40040180c002000008064fa00400001015498008000020240100000201c05a4b0020000580a01a0200480293804800c9d002000058010308bc00800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 946323 842400 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2229 94 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 842400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
