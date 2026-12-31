import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 846624) = true := by decide
private def ptags_0 : List Nat := [0x3a0630002e0630000f0630007c04b, 0x1800f38b000372630002e16300078063, 0x5d671000496710004947101802b38b, 0x3da710005d871000418710003d8710, 0x5dc7100049c710005da7100049a710, 0x4a0710005de710004de7100049e710, 0x5a4710005e2710005e0710004e0710, 0x5e8710005a87100056671000526710, 0x49681000494810005ea710005aa710, 0x49c810004da8100049a81000498810, 0x5de8100049e8100055c8100051c810, 0x526810005a4810005e2810004a0810, 0x5aa810005e8810005a881000566810, 0x5d4910004d491000494910005ea810, 0x498910005d69100059691000496910, 0x5da9100059a910004da9100049a910, 0x59e910004de910004dc9100049c910, 0x5e2910005a0910004e0910005de910, 0x5a89100056691000526910005a4910, 0x496a10005ea910005aa910005e8910, 0x5d8a10004d8a1000498a10004d6a10, 0x49ab10005eaa1000566a10005a4a10, 0x5dcb100059cb10004dcb10005dab10, 0x5e8b1000566b1000526b10005a4b10, 0x5dec100059ec100049ec10005eab10, 0x566c10005a4c10004e0c10004a0c10, 0x49ed10005eac10005aac10005e8c10, 0x4e0d10004a0d10005ded10004ded10, 0x566d1000526d10005a4d10005e0d10, 0x5ead10005aad10005e8d10005a8d10, 0x59ee100051ee10004dee100049ee10, 0x5a4e10004e0e10004a0e10005dee10, 0x5e8e10005a8e1000566e1000526e10, 0x526f10005a4f10005eae10005aae10, 0x5aaf10005e8f10005a8f1000566f10, 0x56701000527010005a5010005eaf10, 0x5eb010005ab010005e9010005a9010, 0x454618005eb410005ab41000569310, 0x45661800594618004d461800494618, 0x45a618004586180055661800496618, 0x55a6180051a618004da6180049a618, 0x51c6180049c6180045c6180059a618, 0x51e6180049e6180045e6180055c618, 0x4a0618004606180059e6180055e618, 0x56661800526618005a4618005e2618, 0x5ea618005aa618005e8618005a8618, 0x496818004568180049481800454818, 0x49a8180045a81800458818004d6818, 0x4dc8180049c8180045c818004da818, 0x59e818004de8180049e8180045e818, 0x526818005a4818005e281800460818, 0x5aa818005e8818005a881800566818, 0x5549180049491800454918005ea818, 0x51a9180045a9180045891800456918, 0x45e9180059c9180045c9180055a918, 0x5a4918005e2918004609180051e918, 0x5e8918005a89180056691800526918, 0x496a1800456a18005ea918005aa918, 0x498a1800458a1800556a18004d6a18, 0x5aaa1800566a18005a4a18004d8a18, 0x49cb180045cb18004dab180049ab18, 0x526b18005a4b180055cb18004dcb18, 0x49ec180045ec18005aab1800566b18, 0x5aac1800566c18005a4c1800460c18, 0x4a0d1800460d180049ed180045ed18, 0x526d18005a4d18005a0d18004e0d18, 0x45ee18005aad18005a8d1800566d18, 0x55ee180051ee18004dee180049ee18, 0x520e18004e0e1800460e180059ee18, 0x566e1800526e18005a4e1800560e18, 0x526f18005a4f18005aae18005a8e18, 0x5a5018005aaf18005a8f1800566f18, 0x5ab018005a90180056701800527018, 0x454520005eb418005ab41800569318, 0x496520004565200055452000494520, 0x55a5200045a52000458520004d6520, 0x55e5200049e5200045e5200045c520, 0x5a4520005e2520004605200059e520, 0x5e8520005a85200056652000526520, 0x4d472000494720005ea520005aa520, 0x4d672000356720005d472000594720, 0x49a72000598720004d872000498720, 0x49c7200041c720005da720004da720, 0x4a07200059e720004de720004dc720, 0x5a4720005e2720005a0720004e0720, 0x5e8720005a87200056672000526720, 0x49492000454920005ea720005aa720, 0x496920004569200059492000554920, 0x45a9200045892000596920004d6920, 0x55c9200045c9200059a9200049a920, 0x59e9200049e9200045e9200059c920, 0x526920005a4920005e292000460920, 0x5aa920005e8920005a892000566920, 0x4d6a2000496a2000456a20005ea920, 0x498a2000458a20005d6a2000556a20, 0x566a20005e2a2000598a20004d8a20, 0x4dab200049ab20005eaa20005aaa20, 0x4dcb200049cb200045cb20005dab20, 0x5e8b2000566b20005e2b200055cb20, 0x49ec200045ec20005eab20005aab20, 0x5e2c2000460c200059ec20004dec20, 0x59ed200045ed20005aac2000566c20, 0x560d20004e0d20004a0d2000460d20, 0x566d2000526d20005e2d20005a0d20, 0x5ead20005aad20005e8d20005a8d20, 0x59ee20004dee200049ee200045ee20, 0x5e2e20005a0e20004e0e2000460e20, 0x5aae20005a8e2000566e2000526e20, 0x566f2000526f20005e2f20005eae20, 0x5eaf20005aaf20005e8f20005a8f20, 0x5a90200056702000527020005e3020, 0x5eb420005ab42000569320005ab020, 0x456628004d46280049462800454628, 0x49a6280045a6280045862800496628, 0x45e628004dc6280045c628004da628, 0x5e262800460628004de6280049e628, 0x5a86280056662800526628005a4628, 0x454828005ea628005aa628005e8628, 0x556828004968280045682800494828, 0x51a8280049a8280045a82800458828, 0x55c8280051c8280049c8280045c828, 0x5e2828004608280049e8280045e828, 0x5a88280056682800526828005a4828, 0x456a28005ea828005aa828005e8828, 0x458a2800556a28004d6a2800496a28, 0x5a4a2800558a28004d8a2800498a28, 0x49ab280045ab28005aaa2800566a28, 0x49cb280045cb280051ab28004dab28, 0x526b28005a4b280055cb28004dcb28, 0x460c280049ec280045ec2800566b28, 0x5aac2800566c2800526c28005a4c28, 0x51ed28004ded280049ed280045ed28, 0x4e0d28004a0d2800460d280055ed28, 0x5a8d2800566d2800526d28005a4d28, 0x4dee280049ee280045ee28005aad28, 0x520e28004e0e2800460e280059ee28, 0x566e2800526e28005a4e2800560e28, 0x526f28005a4f28005aae28005a8e28, 0x5a5028005aaf28005a8f2800566f28, 0x5ab028005a90280056702800527028, 0x494730005eb428005ab42800569328, 0x4d673000496730005d4730004d4730, 0x49a7300051873000498730005d6730, 0x4dc7300049c730005da730004da730, 0x49e7300059c7300055c7300051c730, 0x5de7300059e7300055e730004de730, 0x5a073000560730004e0730004a0730, 0x56673000526730005a4730005e2730, 0x5ea730005aa730005e8730005a8730, 0x5d6a30004d6a3000496a3000456a30, 0x5e2a30004d8a3000498a3000458a30, 0x45ab30005eaa30005aaa3000566a30, 0x49cb300045cb30005dab300049ab30, 0x45ec30005eab30005e2b30004dcb30, 0x5e2c30004e0c3000460c300049ec30, 0x51ed30004ded300049ed300045ed30, 0x4a0d3000460d30005ded300059ed30, 0x526d30005e2d3000560d30004e0d30, 0x45ee30005ead30005e8d3000566d30, 0x460e300055ee30004dee300049ee30, 0x566e3000526e30005e2e30004e0e30, 0x526f30005e2f30005e8e30005a8e30, 0x5eaf30005e8f30005a8f3000566f30, 0x5ab0300056703000527030005e3030, 0x496a38005eb430005ab43000569330, 0x5a4a38004d8a3800498a3800556a38, 0x4dab380049ab38005eaa38005aaa38, 0x5a4b38005dcb380049cb38005dab38, 0x59ec380049ec38005eab38005aab38, 0x5a8c38005a4c38004e0c38004a0c38, 0x4ded380049ed38005aac38005e8c38, 0x5e0d38004e0d38004a0d38005ded38, 0x49ee38005ead38005e8d38005a4d38, 0x4a0e38005dee380059ee38004dee38, 0x5e8e38005a8e38005a4e38004e0e38, 0x5a8f38005a4f38005eae38005aae38, 0x5a5038005eaf38005aaf38005e8f38, 0x5eb038005ab038005e9038005a9038, 0x496a40005eb438005ab43800569338, 0x5e2a4000498a4000458a4000556a40, 0x5eaa40005aaa4000566a40005a4a40, 0x45cb400051ab40004dab400049ab40, 0x5a4b40005e2b40004dcb400049cb40, 0x45ec40005eab40005aab40005e8b40, 0x5a4c40005e2c4000460c400049ec40, 0x45ed40005aac4000566c4000526c40, 0x55ed400051ed40004ded400049ed40, 0x520d40004e0d40004a0d4000460d40, 0x526d40005a4d40005e2d4000560d40, 0x5aad40005e8d40005a8d4000566d40, 0x4dee400049ee400045ee40005ead40, 0x520e4000460e400059ee400051ee40, 0x526e40005a4e40005e2e4000560e40, 0x5aae40005e8e40005a8e4000566e40, 0x526f40005a4f40005e2f40005eae40, 0x5aaf40005e8f40005a8f4000566f40, 0x527040005a5040005e3040005eaf40, 0x569340005ab040005a904000567040, 0x496a4800456a48005eb440005ab440, 0x458a48005d6a4800596a48004d6a48, 0x5aaa48005e2a4800598a4800558a48, 0x4dab480049ab480045ab48005eaa48, 0x4dcb480049cb480045cb48005dab48, 0x59ec480045ec48005eab48005e2b48, 0x5eac48005aac48005e2c4800460c48, 0x59ed48004ded480049ed480045ed48, 0x4e0d48004a0d4800460d48005ded48, 0x5a8d48005e2d48005a0d4800560d48, 0x45ee48005ead48005aad48005e8d48, 0x460e480059ee480055ee48004dee48, 0x526e48005e2e48005a0e48004e0e48, 0x5a8f48005e2f48005eae48005e8e48, 0x5e3048005eaf48005aaf48005e8f48, 0x569348005ab048005a904800567048, 0x5a4b50005e2b50005eb448005ab448, 0x5eab50005aab5000568b5000566b50, 0x5aac5000566c50005a4c50005e2c50, 0x5eb450005ab45000569350005eac50, 0x566d5800526d58005a4d58005e2d58, 0x5ead58005aad58005e8d58005a8d58, 0x566e5800526e58005a4e58005e2e58, 0x5eae58005aae58005e8e58005a8e58, 0x5e2f60005eb458005ab45800569358, 0x5a8f6000566f6000526f60005a4f60, 0x5e3060005eaf60005aaf60005e8f60, 0x5a90600056706000527060005a5060, 0x569360005eb060005ab060005e9060, 0x5a4f68005e2f68005eb460005ab460, 0x5e8f68005a8f6800566f6800526f68, 0x5a5068005e3068005eaf68005aaf68, 0x5e9068005a90680056706800527068, 0x5ab46800569368005eb068005ab068, 0x526f70005a4f70005e2f70005eb468, 0x5aaf70005e8f70005a8f7000566f70, 0x527070005a5070005e3070005eaf70, 0x5ab070005e9070005a907000567070, 0x5eb470005ab47000569370005eb070, 0x569380005eb478005ab47800569378, 0x990620108906201005eb480005ab480, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xa188201099882010b4462010ac46201, 0xbcc82010b9882010b1882010a988201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bcca201, 0xbccc2010ac8c2010b44c2010ac4c201, 0xaca22010a4a220109ca22010bd8c201, 0xa4883010bda62010bce42010b4e2201, 0xbcc83010b4c83010bc883010ac88301, 0xa9ca3010a1ca301099ca3010bd88301, 0xbcca3010bc8a3010b9ca3010b1ca301, 0xac4e3010a44e30109c4e3010bd8a301, 0xbd8e3010bcce3010ac8e3010a48e301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010bda63010bce4301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bccc4010b4cc4010ac8c401, 0xb4d04010bc904010a49040109c90401, 0xbda64010bce44010bd904010bcd0401, 0xb24e5010aa4e5010a24e50109a4e501, 0xa4525010bd8e5010bcce5010ba4e501, 0xbc925010ac925010a4925010ac52501, 0x9ca25010bd925010bcd25010b4d2501, 0xbce45010b4e25010aca25010a4a2501, 0xa25060109a50601092506010bda6501, 0xa4506010ba506010b2506010aa50601, 0xb4d06010ac906010a4906010ac50601, 0xac526010a4526010bd906010bcd0601, 0xbc926010ac926010a49260109c92601, 0xa4a260109ca26010bd926010bcd2601, 0xbda66010bce46010b4e26010aca2601, 0xb2507010aa507010a25070109a50701, 0xac507010a45070109c507010ba50701, 0xa4527010bd907010bcd07010b450701, 0xa4a27010ac927010a4927010ac52701, 0xbda67010bce47010b4e27010aca2701, 0xa4928010ac528010a45280109c52801, 0xa4a28010bd928010bcd28010ac92801, 0xbda68010bce48010b4e28010aca2801, 0xbce49010b4e29010aca29010a4a2901, 0x7a883110728831106a883110bda6901, 0x728a31106a8a31106b0831108288311, 0x82ca311062ca3110828a31107a8a311, 0x73543110734a3110730a31106b0a311, 0xa3d4311083d43110a3943110a354311, 0xa4163110a3d6311083d63110a414311, 0x728c41106a8c4110ab583110ac16311, 0x6b0c411082cc4110828c41107a8c411, 0xa354411083cc4110734c4110730c411, 0xb3d44110a3d44110a3944110b354411, 0xb3164110a3164110b4144110a414411, 0xb3d64110abd64110a3d6411083d6411, 0xb39a4110a3584110b4164110a416411, 0xab545110a35451109b5451107354511, 0xb3945110ab945110a3945110b354511, 0xabd45110a3d451109bd4511083d4511, 0xac145110a41451109c145110b3d4511, 0xab165110a31651109b165110b414511, 0xabd65110a3d651109bd6511083d6511, 0xb4165110ac165110a41651109c16511, 0xb3585110ab585110a35851109b58511, 0x9c1e5110b39a5110ab9a51109b9a511, 0xa354611073546110b41e5110ac1e511, 0xab946110a39461109b946110b354611, 0xabd46110a3d461109bd4611083d4611, 0xac146110a41461109c146110b3d4611, 0x83d66110ab166110a31661109b16611, 0xa41661109c166110abd661109bd6611, 0x9b9a6110ab986110a3986110ab58611, 0xac1e61109c1e6110b39a6110ab9a611, 0xab544190a35441909b5441907354419, 0xab944190a39441909b944190bb54419, 0xa3d441909bd4419083d44190bb94419, 0xbc144190a41441909c144190bbd4419, 0xa3d6419083d64190bb164190a316419, 0xbc164190ac164190a41641909c16419, 0xbb584190a35841909b5841907358419, 0x9b9a4190bb984190a39841909b98419, 0x6a8e5190bc1e41909c1e4190bb9a419, 0x7ace5190828e51907a8e5190728e519, 0x83ce5190734e51906b0e519082ce519, 0x83d45190bb945190bb5451907354519, 0x83d65190bb165190bc145190bbd4519, 0xbb58519073585190bc165190bbd6519, 0x73547190bc1e5190bb9a5190bb98519, 0xb3547190ab547190a35471909b54719, 0xb3947190ab947190a39471909b94719, 0xabd47190a3d471909bd4719083d4719, 0xac147190a41471909c147190b3d4719, 0x9bd67190b3167190a3167190b414719, 0x9c167190b3d67190abd67190a3d6719, 0x9b587190b4167190ac167190a416719, 0xab9a71909b9a7190ab587190a358719, 0x729062106a906210ac1e71909c1e719, 0x82d062107ad06210829062107a90621, 0x83d0621073506210731062106b10621, 0x83d46210ab946210a39462107354621, 0xa3166210ac146210a4146210a3d4621, 0xa4166210abd66210a3d6621083d6621, 0xa3986210ab586210a35862107358621, 0xa35482109b54821073548210ab98621, 0xa39482109b948210bb548210ab54821, 0x9bd4821083d48210bb948210ab94821, 0xa41482109c148210abd48210a3d4821, 0x9bd6821083d68210bc148210ac14821, 0x9c168210bbd68210abd68210a3d6821, 0x73588210bc168210ac168210a416821, 0xbb588210ab588210a35882109b58821, 0xbb988210ab988210a39882109b98821, 0xac1e82109c1e8210bb9a82109b9a821, 0x7a927290729272906a927290bc1e821, 0x73527290731272906b1272908292729, 0xab547290a35472907354729083d2729, 0xa3d472909bd4729083d47290a394729, 0xab167290a3167290ac147290a414729, 0xb4167290ac167290a3d6729083d6729, 0x9b54929073549290ab9a7290ab58729, 0x9b949290bb549290b3549290a354929, 0x83d49290bb949290b3949290a394929, 0xbbd49290b3d49290a3d492909bd4929, 0xbc149290b4149290a41492909c14929, 0x9c16929083d69290b3169290a316929, 0x73589290bc169290b4169290a416929, 0xbb989290a3989290bb5892909b58929, 0xac1e92909c1e9290bb9a92909b9a929, 0x7a928310729283106a928310bc1e929, 0x6b12831082d283107ad283108292831, 0x7354831083d28310735283107312831, 0xab948310a3948310b3548310ab54831, 0xabd48310a3d4831083d48310b394831, 0xb3168310b4148310a4148310b3d4831, 0xb3d68310abd68310a3d6831083d6831, 0xb358831073588310b4168310a416831, 0x73549310b41e8310b39a8310ab9a831, 0xbb549310ab549310a35493109b54931, 0xb3949310ab949310a39493109b94931, 0xa3d493109bd4931083d49310bb94931, 0xac149310a41493109c149310abd4931, 0x83d69310bb169310a3169310bc14931, 0x9c169310abd69310a3d693109bd6931, 0x73589310bc169310ac169310a416931, 0xbb589310ab589310a35893109b58931, 0xbb989310ab989310a39893109b98931, 0x9c1e9310bb9a9310ab9a93109b9a931, 0x729283906a928390bc1e9310ac1e931, 0x82d2839062d28390829283907a92839, 0x83d2839073528390731283906b12839, 0xb3548390ab548390a35483907354839, 0x83d48390b3948390a39483909b94839, 0xb3d48390abd48390a3d483909bd4839, 0xa3168390ac148390a41483909c14839, 0xa3d683909bd6839083d68390ab16839, 0x73588390ac168390a4168390abd6839, 0xa39883909b988390b3588390a358839, 0xac1e83909c1e8390ab9a83909b9a839, 0xa3949390ab549390a35493907354939, 0xac149390a4149390abd49390a3d4939, 0xa3589390a4169390abd69390a3d6939, 0x73549410ac1e9390ab9a9390a398939, 0x83d49410a39494109b9494109b54941, 0xa41494109c149410a3d494109bd4941, 0x73589410a416941083d69410ac14941, 0x3a18209c1e94109b9a9410a358941, 0x621820005a182000521820004a182, 0x5b982000539820004b9820006a182, 0x6e1820006c9820006498200063982, 0x4b2820006e2020006ca0200064a02, 0x6b282000632820005b28200053282, 0x63a820005ba8200053a820004ba82, 0x64b020006e2820006ca8200064a82, 0x64b82000543820006e3020006cb02, 0x5b90a0005390a0004b90a0006e482, 0x6c10a0005c10a0005410a0006390a, 0x3b28a0006e10a0006c90a0006490a, 0x5b28a0005328a0004b28a0004328a, 0x53a8a0004ba8a0006b28a0006328a, 0x5c28a0005428a00063a8a0005ba8a, 0x6e28a0006ca8a00064a8a0006c28a, 0x64b0a0006c30a0005c30a0005430a, 0x5438a0004c38a0006e30a0006cb0a, 0x6e48a0006cc0a00064b8a0005c38a, 0x5a1920004a192000421920003a192, 0x5b992000539920006a19200062192, 0x6c1920005c1920005419200063992, 0x542120006e1920006c99200064992, 0x6ca1200064a120006c2120005c212, 0x5c392000543920004c3920006e212, 0x4ba1a0006e4920006cc1200064b92, 0x5c21a0004c21a00063a1a0005ba1a, 0x6e21a0006ca1a00064a1a0006c21a, 0x64b9a0005c39a0005439a0004c39a, 0x5c3a2000543a20006e49a0006cc1a, 0x5c32a0004c32a0006e4a20006cc22, 0x6e32a0006cb2a00064b2a0006c32a, 0x6cc2a00064baa0005c3aa000543aa, 0x40006e4b20006cc320006e4aa, 0x3c00000034000000240000000c, 0x124000001140000006400000054, 0x174000001640000014c0000013c, 0x334000001a4000001940000017c, 0x5740000056c0000056400000554, 0x67c000006740000059c00000594, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0x9c4000009b4000009ac000009a4, 0x9fc000009f4000009e4000009cc, 0xa4400000a2c00000a1c00000a0c, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbb400000aec00000adc00000ad4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xcfc00000cf400000ce400000cdc, 0xdec00000de400000dd400000d0c, 0x10240000101400000ffc00000ff4, 0x10440000103c000010340000102c, 0x10640000105c000010540000104c, 0x1104000010840000107c00001074, 0x112c00001124000011140000110c, 0x1154000011440000113c00001134, 0x11840000116c000011640000115c, 0x122c0000121c0000121400001194, 0x133c000013340000132c00001324, 0x13640000135c0000134c00001344, 0x139c000013940000138c00001374, 0x13d4000013bc000013b4000013a4, 0x13fc000013f4000013ec000013e4, 0x14540000144c000014440000143c, 0x15640000154c000014640000145c, 0x165c000016540000158c00001584, 0x168c0000167c0000166c00001664, 0x16d4000016cc000016bc000016a4, 0x17640000171400001704000016ec, 0x178c0000177c000017740000176c, 0x187c000017ac000017a400001794, 0x1984000018a4000018940000188c, 0x19b4000019a40000199c0000198c]
private def c_0_0 : List Nat := [0xdca259e981d7a28cc262c979f00c199ef85110d278e5796ef89d3e1000f85f1ef4e19c680d82e0911151980012a2584bbe312c001192334630951900077654f6a000da9b91ddbbb000b2965ac98a849c0012524c49dff126, 0x87f10059095dabb58240007f2fe9fd92512a001dded7db04df6cbcf8060ccf4458db512417848000f79efbe012a0b8006f4e19c680d82e0911140d8007760751984c59225b72bd3465061f096e27d115df1ef1cb10df0800, 0x12d1520bac903a8cc2604824a75de693e7bc93e14032896c6819c437c4f01e81740925c60146186d190590df12ab24003cb27508ce86f17aef78003ec826394928007771500ea33098f849bbcf80606c1982e85012527848, 0x3dc7be073e00004f8eb9d67bcf3e01c4081013419a91875000b93df0004f8eb9d679f00e200335230a1ef0007762591913727db97733cd77db9ceb9262a6fadef1d688074c5a3d17d40749f000dcaf516481f7bc0020a3ed, 0x3dec62303de000f8c9f096464f349ec1037cf82149718220751981f7b2741e7c0381006c199e805d0022ea4f05f0fe1cc443a2d6824c1a7f20009f0967c2f34ebbe27c6000eb1d3880f880013d275041f0800de2f65ec800, 0x2e2d660ebdf0004f84b2327bef349ec107c0f7a14c122e2d69acc657bc001dd8967bef65fcee5dccf7b738207c6f78003bb2a6935e7be3000f8c9f096dca0b9e881d8a71520881c594129ef3cd27b041e71714a310e141ee, 0x847044e801d79e8cc1001f592d640040f8205d20a2ca03e55119c5103b14c103e35940004b3d97bef8214b586b2001acb586b0001ad3588cad60003de27c7be01c0d3a07ae11be0000259ecbcd7bc4f89d4233a100cf7c29, 0x3dea4a1404d6b4d61ef44327c0021c9d34a1045ef00079f00c19a928010a04b17009504203bbc37e2d1df35a000a4549440524001ef13e12cf35ecb598527bdf040327474211b590008c9acc1212cf65e6bde27cb289d171, 0x52500c932327a504a140cf24f10e24713e25c45ef0cc7d06f8aabbe82213ce9c397bc001ddf0d05d1562f71019c0bf87bca7bc001ac4437a5101299d67db05071bd200074d284117a400372bd26b20009f3593aef3e01833, 0x9e12e324651c0f78003bb4644f9ac93778675de7c0352406cf79e8798f61ef3e06b05c070c4380e74d283ea3ae0022e82e24d04a141278871236d6d9db0f7de484b466f1c178cc8bcf80003bbdabb59ef800777175e781b, 0x7b4001ddbdede24f9ec1d7464d649bbc3823104f5c0185a4e8f43e88062d9fd0006b038e14c2a068fe40043b8790f548a91000eeceba3227cd649bbc324c741e7c030367bcf44296b104893c48db5b676c3df12af25e3bfc, 0x794f7a14c2d096138f446580613c5b3c07b40011913e6b3b5defef17b0f0ded0b387c2d5e53d73aef64f7831069181ef0003ae8c89f359786f7948ef17b1b5decbdf12af1dfe0b287cf69fcc1249efe825c293de0c41a460, 0x79f00c0d9ef3d10a5ac41224f1236d6d9db0f7c4abc909ef7919bca097192328e027c0009335882449e246dadb3b61efbc98ba0b82702f8cb0ea223e04a2f78003bb7b475d1913e6b24dde1ef17b1b5dec8b37bef5e1f0b5, 0x8a715129c0837e5c8aa42a7ca32de57087bfc1b6c6dadb2f680013e3af0a0939ed7d8f0c93293000a4d492920004fa14c016b075c93bec24cf0dde93c37c6fe081ef00104a211ed3ae001dda3227cf0dac92626e75ded1d0, 0x526d620981e7b4950e8454dcad65ea253276f39ed0004664f84b1ef524a4dac41303cf31ed13c79e08a29c544a7020aa40f2e04e608bda000eed1993e12c7bd492936b104c0f3cc786d64931373d0f3e2ef0be1915c1170a, 0xeee14c017ca93458c452dc13de03f900100e159757ca0004b3da7bc8c772b597a8f80ea2923aaf7614c2b09ef68003cc2784ee073ce3d27b0e8c2e7c0002104218448c5188007764dce84037bc0011989627c7bd493cc, 0x524f3372b59278f3c114544a0079e5bd1272fec00096524f30e8254dcad662a25003cf2de89397f4001ddbda12c4f9ef6e5783b9b75b59de1b9f76eeeddefe5493cc27900d268b188af0027c130431512801e796f449cbf9, 0x36f4cf4447db5b676c3df12af21ad04d873192328b41c0ff0f6800dcaf4dfc8007764f84b3da7f27bd492936b104c10bfa7f64dcf43cf8bbc301102e8a80bd284498890fe206da093b660ded83a2f7df6895164f6800096, 0x8527bdac0333af0a093820891b6b6ced87bea4d64c5403a93d19c3f8800bcea1d188906824ac90002540fa5179439465c2a526001dd93e7f27409bbcf5247b493c136b0a4e140333da0014913e788498ebbeb3db0009e3cf, 0x900009f12782625549bf809032e2204800006c1745c6b01360992788fb6b6ced87bef6a3284a466f1c178cd8bcfe8000950988cde504a1c1191ed00027cf69fcac97bcb24003bb27cf69fc9d026ef3de21e88bbc30171ed, 0x3a0f79e78353a0001dd93e788fe4931377bc7b5e684877a6f8dfc10090001dd93e7f2f78f42c96347409bbcf788fea14048090001dd93e7f2f78f470be14b258d45c3a04dde781b788344ebc56040121eff08db1c1b6ceda, 0x8a8085eebd43a8120006e57a2f70e9293000eece86e5dcdb9de08485924f8f68358069362284f8268c5ea02106912d18800090258e8359593b95e09ed06b00ceabcc462f809d83481c8c4003cf7802c4f680077612164937, 0x3a0001dd896091bc5ec2923de0d77913e783b99acef3dce754653cf5264f0a983177a499f612703c75e20bf71c2740003bb27cb24240963a1b95e0ee6dd6d67786e7ddbbbb77a3127854cb73cc77b114ea92606afb14981e, 0x27c7bf73359dce75601c2b27854cb73bd86849827bec52675c9e000776740246f112cf609f137daf00defbc824c2d9f63c004475debbc71667bc0003103d128eb800776123788967b0a48f78353a04df6bbcf780f7c5b3c8, 0x8ca740001d00904f89e3f9daef7c4aef17b2a49ec0308bf180190cb7947540004827c4f1fced77bef11ecef17aef1c5a1d00001237893e12cf61491d02790a600b587ca755e1c1224c49df613c000eece8048de2259ec292, 0xe1dc55f19ed2dd0549e000090f1893beb464f10734157c6569f99ed26e001dd93e091bc49e3d9788fe5491377b0740f442c066f3de00b8090001dd9d00904f89e3f9daef7f78bd9524f609bbc48062e1e01d5850134253da, 0x90eec19bc619e0c18d09684f1052801d886fad193c4170399e7c152a6fce240ca3a0001ac04a85310e13c414a04f800048776f19e6bd98524dc9e6dbdb8f25e0edd1cdb7a0aedf7c7b809b800776121e30cae19c378a448, 0x647b1eb032000121ddedbdb8fcf6e953dbd0576f96e1cd0ce2bee1dc7b88ea800090eece803378c33d8d0968867540e93cdb6f245c0e679f054a98e27e47400004877710de33eb464f105c0e679f054a9bf3890328ea800, 0x278000e01be37c000df1bf8206f800048776f189ba92851001ac44324efad193c4170f3cb9c152a711df98ca27c00024096066c69e30cf26ea48190320001218d03027c0cde30cf12c74093beb464f11fc8b879e7546545e, 0x7b30a4dfb588840800ebee82b058733c47c24e9651c00001204b3cd852d60bac4282a080df80012ca4a1440009a128df46577c130b93ce77e2dc9f000090eede313e24cef8df4005242da14bcf6b05d62141524e54c9e3f4, 0x9507a32c64098755e21261a2face942719aff5ff0e03a0001193e17d6f14719d5000120191be8007004b02003afba2a45382c3440fa51788f389d15481e740000483800c84b3cd77c4f868bc627c0002403212c4f09f3cd, 0x2b5109ac04d09504e0f4654647adf5c271c62cdff032000121dd8d13aa32b86714e2bc58b771882a54f73f19dcc7a0006db792754000483800c84b1be800a49ec9d078c7b468edb792740000480646fa001c012c7422104d, 0x3a4f2c9f0000908c9f0beb7e0384e800012cf35df35a24c951f5c1346470000048777109ac3c60360b9f72332a71400e4443dcf12098d02b4ff9e68b4524f2e0017027c000240960647009f1be3a1001493d93d0f19f7020, 0x3aa8c86570ce1bc522e02ee1dc54179e81bf178f6c153d60820f3c2884fac708d10001211989678cfb80d82005d109ac04d09907e3293e3806fa002927b2741e241324cfacea43a854934178d08a1029f481c27114a12156, 0x3de001e23be3a64e9e59e80001206883212c701ea93c79ef4067937170f11df13a380000688324662581993e09b0a1494291cc754650df8ac7000004882a082213580990a621c656b49509f0000900c9198966344f868bc4, 0x7763444b1c026e0ccdfa92851001ac04d37d10e0abbe24e54c934477e63289b800090eece00d1064259ea93c19e4dcf40b87b82d0e9bf93de54e0a96e1cdc6a2bbc71944dc003bbde9bd7833c7deef7c65707df3b5f7defa, 0x1964dc0004882a344001260662d92a24dde2f65ec0960660036a3cf806088193c43aa8c9ef8ca6b3b5f6c6dadb20cc0004812c0c9198d126ef19f7033041109ac04d0990a62193e8caa48ad40077c5c1de3cb1680c800048, 0xc658c4602a6000938331a23920944219e54c6ff1a05c6fe3045f3d833817bc5066000932327887a86613e784078df80024c8c9e26db2787a86613e78e078a98000910589f000db60b84a9378c117de502f2780022fc60, 0x121f83190000cc67953886499f62318c117c9e0ce59237c68c2b8b5b505b24d81ac60b889677cb24006f17b0c60003df6b08cb8d41805db5c178b178af95f1401592000df9c08c117cf4a31000122121c0000122129bf, 0x166f95e18327c0001ac4127bd044ba81d810f0de2be00001220f3de000fb067c286b0392218d13dc0d62f3cf195b51fa3da000f15e4a4f166fa9e880037e7021fc403a2f240025216cf01e2800090fb9e0000786fac0eb5a, 0x886a48eb3580970a1ef0cf09f00dee96e09d18ded0007765b8b700077c259e1bec37e8c5ed2927a2f8200c128bc0d4720ca79e345fa6d47b4001192923806fcf71e985300617b5827a746093e02e30420317549e345f5252, 0x824f78aabf82dd042079387b400230c338c62c44abfc1c0fe0003f077cfb04b3c316cfdcf71e988717dac0cf850fc0000b68bd180678ca851b6dfa0e47b093468bf70004985c3c379a259f800077c259e1bec37ef6818c01, 0x7e10498cbea6b4391ef04a6b2d60931bf380fb1ed44337c4f4f73cc8042d85a9d1856ff1488cf7be32b6c447db5b65ed0007d4f09ad12624e075e8bda7986f9f8000784fa98c9bf380ef84b3c37b4fc05b03179910dac04b, 0x7caefa0084f7c474deb3dc09c12e31bea000121eb3d600049819bec464b246635a19e346158b649ac604b0307b27a1ed00037ec65f53c26b4499f84121c8345ed01e7f0f10ad13d2ad041ad00024e079f5bbe24cfe0003c2, 0xb245b428630391268d17e0001ddedf7d4001ddede7b4000930337d88c867953886d62092c9198d69ed3ea12bb6ceabc77f8258258ce7e05ba01c0e16cf318c15749b12d648008c318c703f0000d61193df1bf0636b8b1, 0x7c2fdc004038740d4eb40182a0002441f80c001fc1263aa259648337d901a218312780d5e7bf73dc0d1eb3f7000498eaedb6b012e143fb16c13cb73cf80c0004a82e8cb191fd049794fec004658c8381fd000da85b868bf8, 0x6b05c4e8c127bc13cba9d57b3021290b1781058000487aaf5400233524ef1e58b3786fac4b01f49ef662a4527c60800f80077d0041a416000498ea8967e0b2419bec464fe1fba3379f00c1ac436b013827c1285101a0abd1, 0x77c12d19c1609d0aa0f8007a2f149313a83b078003e56b1101278b38345d5f43cf19e13cea8ca1bf15a0e8001a30e8ba41079db537a4178a40b80e41a0011462812782e001192924670580f93a3806fdea9ee3d24f614c2f, 0x2eb004f5c22096f1deb8b37ee0036dac924c0cdf62327f7106138e48250a127c22001b8771421000f3e0183509f10e10000db60b8931d57d88c868bfb857b51e7835886d6025c1285118519c1683e1262225183e0009341e, 0x7a27ae2543149eb24002c924c0cdf62326b104a142927a22da01be5da9004f5c4a86293e0f8005924985b3f0800258df3be7e000164926066fb1196dbdb8f04eaedd12cf69f53f07ef07c72412851159493d1dc708210c34, 0x85608867c4288e385f91ef03c33c003f779e32b6a3f27e4000243c67ee0007244289833cb74037e0001ddee7592000930337d88c9fbbdf7e0b24190ca6b3b6b6bed8db20cc0003383f10d649267d88ca01c2bda839209428, 0x7e6258939d589a399f8000de8b27737060660c867f07e10328f7f0b7e00036dbc819e00019ac9de9c1867ee6e0fc21efed71be7bc58c2be1632819800777c28f7800783b736ebda7d4498ea8967e9b8093bd816cfc068bfb, 0x24e6fa00153886d620c0df7f0344101e8462f54181e8000a484b3be37d000f413a061034f4000593bd3733f07e4f7c58ed77e0001f86f4593b9819edc791b744b3da3aafa85c6e07b2fc8003f0de9c1819c038565bb83bc8, 0x826d60734421a294858800163bc7796f31947a18c292066ef4df4012a6f7f6bb59464f4df8127884d620c8df7f0344113f2272f42068317a000118bd5062fc8000b1de3bcb798ca7bfb5df803312cfe5eca325242e1f5bbe, 0x864f8d28c523d000093c0d89494b6a42b89a5b8f4000dcafc3731e8dd300dfc6eada90ade9c1912c399f284f6b2c61f629352475e009d7000eef741e8000f7c198b1de3bcb6bef31947a1acbbd6308c8df29280254de83ec, 0x7f075d193eb78706093b582e710c0ec002a675c0029212c075e681d00049e09c43524258191e8274700df9ee27b00a072513a311225bdb86e1276a2338a40740e800524259ec83224f04d1944303e074f41eb27cf8129020, 0x8827a80f000466f7010a508a8084003ec826398eb800162fc019ee53ae0c86535977bc378a232e1dc55e98df7f0344f68227d904cf44068ca4ec7104b820f089c8df0008ca09ee57a6494273d477e4ecf40007e00ce01c2b, 0x3c0009f1d237ef54ea04a7bb18c2604c001101ee1d4094f5a3184c27c000a9c2904294218bc93d40840044a27c7a8108000662c5f83df1bfb5f6c6d9db432a159d724efae01ed46b0399f2c4278854c27c0104207825c11, 0x78649c9f1d4886074a9c2803a0001981e464f0c4b0b17e0f7c6fed7db1b676d0ca856399f2bbe3a800093b582e710c0e9538004f8003f0162f7c6fed7db1b676d0ca806fe36a42b06675c93beb03c0862117377b0002684c, 0x896566073f88c518c7001d00007419edb790258ea8327e100e15ed47f03980f1277d60862117309b0002602100007419edb7900c89e0963ab04e21a323d6335ad01e000fc019bdf16237f6bed8db3b6865403856079193eb, 0x2c4198b877a37c000212b02e000021099b50b77067e7c1c5880003c06c2600003c08410033000075e0021000075fb81e0000cdf801d12bb6de40960647549e021170f35eca4d1a23980f42924e54c66c4278eff0250d0, 0x274f86084062b238df68b6000258113cc79e2d85b00003c0840e82224e8c9e21263a895058c03064ef4eb939632f245a1d4000075f440716875c0002103c08893bcd8526f9de83209a54e211d40001338313e0000876a0e6, 0x79cefc5b9d4000130171d00000781081d04449cea3eb82449826bc477c6f8ad3cc5250a4721bf3a04f608c102ac3900002103c088933be7882d8f593a166ffc7200016cfdde00222b4f11f413a16c000df0e41a25685b3c4, 0x1682c4003e88202d09dbff37e7a94980003c08493b58885048114034a8f35eca4d82e5d0df9ea81a5c4ab4413da0000e9d0464f11ac1e83d8072074442e85d00023324cf01fb9d477a0c8104420607b2301e80006f89dbcd, 0x79ef400001e06af3c0001d6b4f1c003c07eefade18206b4001e23ec1c87b40002103c088720001be390930df0003989f0b12dcfd3838e40000781081d24e08872358825109193c424c2c4f683277a6f9e6a545264e58cbc9, 0x886f6def04e0968cdea00003d055ed80003ac65e48b3792000f6bd480e4e9df3d07acf3e1044387212d1984e7c5019ea00003af55eb0007eef00113d50000c8f6a3278e74de81be274f31ea0b37a80000ebe87a8001df401, 0x4646f8f6bcd7c0f8c0001d7baf80003c07ee0884b126786ef5194137b813c274651c412de13bc272f74002337d849a09bf712c12c27bbd8ca495edbbf276f70000487e2f6c000323da8c9e3bd437ef25e61be77cf59e7c20, 0x7d103466bf10001300f0213a00760b81c24cf75e69be77a081f9f06e0e0c9ad1533d90a6221741ca124b73fe8c8389f800063454ca980003c074933dd79a6f9de8326b48ccf404a6b01362d42919aff9febfa094001e3bbd, 0x78e8c858c136b037df02927c6129e68320666fe211d23d509e069717e00000e8217ba499ecbcd37cef41904a7e1b5126c030940000f1d00420760b9267baf34df3bd0400c9ad232039149f84426b104e1495a2acfc5f8000, 0x6b2fec113ec7ecfe1f58007b66fde03c43aaef9ef9be275b5de63e849a2d459c407f6001ed9bf780fdc938208a2fb1fb3c36b2fe0eabbe7be6f89d6d7798fa1268b5167101fc80009f10c1a9eb26efe00001d632fc800126, 0x7bdb5d26c037f60d5e50007c2f8a00bfb0008c9f5bf70360b9e002289f10c1a9ee8c116c18849466fe4003c082fb51edbf76b4499f5c061c7048938207ecd64703fb89f1902704b466fac003db37ef01fbbf98a0fae0904d, 0x7ed05dfd3fc1c113c2584e466fd8002326b4f036a3f704006dfdbd879893601c3a06a6f8eb4017f80005aa52874fec003c0da8fa49ea327ee06c4b358824f282741549a949ec3ca00025919359781b51fb81b466f2825bdf, 0x7b0499e1bbd46504dee04f09d01a3293b1c412e083c2272f08003c082fb51fb822036259f62326b4fadfb04f8860d4f74038c0934f58317aef618c8b37b0001e03f7044fb1193eb82efe5ac3ca824fd9fb00024efb1193eb, 0x850f785c0cc096f5119bdc7ec13a293fc854fecaac0980e4e0eb00003afa603800042fedfd8007f633a143fb000741fcbfc00007017c447f2000e801c7ec00010a4d7b80000f04f7b00000ebc2784001e03f704425a0bed4, 0x6b04f2211ea060c65eb8b4792000191ed464f1cdf9d637c4f5e6292792f46093588130a458bcf3dcf66013dc16b1360396e3ac0000eb197bc386048007e46fce00323da8c9e3bbe7a0f59e13cf52475a21bcc630d61ec412, 0x8a406c000b73a2ffa1f8b4842000243efe0707c003bbe01064003bbdf3060003bbe310540002103a129491266b5b51e4832798c609da4d7d30205bc080000840f01d099b51493dd24cd69193d38069352a6d763104def820, 0x811c660bf06dea129490cf798c637bf072767520ac18e2c0737d714df9bfb7fc19e0507c0dc136b10a0f63ee804124e8c368420000e9266b4f1a221ec7dc0000ebdb828395e3000090fb92a3c60360b89dc2179d1000e250, 0x6b102470bbe16318c9ec432dc7ba0742d00049a16000849094000df806f5211c24000499e3a3216304dac3f085037df00323acef6114230000749335a37c4e5e6a93844000191bf3ad084eb000098074e83dd24cd69193d3, 0x525000f60308888cdfb42d0000781084c03a74204417e0c49a108207e7c1deeb5a464f4f841efe16f7f6bef5def0637d6fcdfdbfe0cf0283e1294913b3a806c0e4136b10a0f63ee804124e8c3685c000eb3f2464f1e09126, 0xe2c0737d714df85637f6ff833c0a0f81b826d62211ec7dd008249d186c06c00127064f0ddea3237c561f60cf194f7549bcd2b000093a32826d61494287d8a4c9c9556330447129300075918c2d3da49a044210950b9e3c17, 0x7c304949b58887044000212b4a4c0001d03c7ad1935a24c7ba3003577c4f49d40c3d80009301b0950b9e3a928007b0f54603a80001084c03a741ee9266b48c9e9c08e3305f836f5094a48190cf798c637bf072767520ac18, 0x3da8ca094341c70d00041180c2c60a42d37e8c9e3c127d6499ac42f77d10ca99eb8630d0001d003a0711935a37c4e9e63ff16a2ce153ce7fa55065c0a8620000f04d85e0000ebeb7d60000ebdb85a002169d43daef9191ec, 0x12c8c9e392682c0d1e64436b0f6027412828fee1f3ca8a4f280001d794f28001be2ab005e59d387c001191be274f300fc3d000f1e1dc09878001f93c73ac8c466412850f461d800066258934343daefa16c0727b0e800126, 0x7521ec3e0007b5193c7874139f09ec77d05a1e8007ac8c9e3c43802d61ec04b52474e14427198f29fdbfa82c0000ebfd7f60000ebfe794001193c724c8ce1ebbe7acf09e53f688813a21bcf3d7180270007848cdfb3d6, 0x88af322780087d0b5e3c061c704a1d4038931146717381cf08001263da139193cc37cefa0b3d6784f3ca99ec8930a21697389438e25c142a85cc0001d7cd12c0001e7f11280042d78f0ae030e38250a222c4900008529445, 0x8290c62d0008acd6209033171115e645700110e14c558ac00010a548aa00212c53879150002323da49a2980084b0b1e14510007b5193c78750f1e143e09cf5216c0689e38de7c1282d114df3cc784000f6a3278eefa1a1be, 0x7c2b29ec82e000a4a14927464f94193c36b30745aa517daf849e9757ce34459ed487f0e77a6f5e0d05dfa4483a212c176f7e0e329ecc1883fbeb816fc833bfb7f82e000758191263daf41194126b10a4a99eb3d90b5f58e3, 0x94a0b2ca0009482704e0007b4932520005d5f02510007b5193c72ea0000f09712e00212c2b1a200228c54096328000df3a87b5191ec78f15e15be2065169e804e1704e8173cc096001192928520b9293c51a2f0cba896, 0x85a7500da317bd0ac668e28ac334003e080d04610833786000f6bc246515e1e1530971261683279f13de1000042b2d6580012e944720d18a9145e784e09710d6542d37cf0de62ca000d61490967c0f8cf68b583c8ca093c3, 0x8ab159ec9532ad108ad00003a079ac4292ac128ad2323dcd6a049eb8c00d5df13d275030ab00003c08609bc40445680001e03a085ac4297b701871b5a46504c113c479a340df15a77a0ca15bf181c934ab1598a4558003ca, 0x824f30103e5000b29e93e2000569ec3d2000759658e4784f7a2d3e116cf48708b6000949e93d20010b05b0b60010b1df3e100114e093de00056858bc2000568ad000784f0cad15a000334933c7464f80928e52b456800127, 0x85b03071c3987800212c06872001f6be187503216c0782d0300025227b0580042c89f0300015a1befb4001d60641385b4436b0f79f13e17caf9df68b60010b12902e7da0012913a7ce002163e57ca0001081e7d8ef9191be, 0x87d0b627bcf7b1158678000420742613c12c33c931d57aafd1f624d464c61e2c126b110cf5831632f5c5989600007810896040754933f3792935ec896000344192ca7911262a80085875624800098f21e40004a47ae1f800, 0xc65ea45b000f51ebc57dd90e8733d40009462bc57000fcde9c570008c9e3bf3000d65191ed7a6f81eb800098f4de9800099badea000632f7de48008aafb44b1d5632000ad13c3aa00067c23278000f6a3278f0e8eb3d4, 0x36000ad1758111740012678e8c858c136b037df004a8100720bc080007400e9266b4071199e87ccf6caa0b779c070003db37ef01fbbe681e4e5de83204102e210cb061181f30002ea06c0d8002eb0222e00079316f6bbc9, 0x3d07a0003ed3aa259efb18daf0ea2bb590000776bb186b2a49193d97baf55f63180011962a8e6e39b50004513af194000d1064759debe38c675ceb8002ea75ceb8008bc4e63180078f1780004ce371700045c03714868c5d, 0x7e9c71fa000858fd1fa0002ea569eec33000499e3a3216304dac3f085037df0461866f56041bf844f65dec4c064f7201bdd000074103d9000f01fb82077a4e4abc10040000933c77c0f19f71e8092f54001d00921240001d, 0x828082213f53d44dc193bd37c4e5e6be87fe2d01000085a6fc929721c9109e24221c8000109582b0000bac21842001f9c138b80022e1ef3de001ddf098b8001e0ef6782000263c1782000266f58980022e6d4784d6619bdc, 0x44088003c07ee8c926bc47d808811000464f6cdfbc07ee4981041324e08a2844289cfd4f50e049a4de0a159064f35de8b74a84e6203e81689340041009e4e548bbd49a0ca01a4d000efde70b209e000933db37efdc7284f, 0xe1705de145c49a95000421044391268002eaf18720007ec94610bbd7c66fc114630383447235878510c110002ea3907200003afc4720002ea0700e00037ef1d190322b0ef49cc1081e39203414162552098226b00880001d, 0x832fc5fac0b8befdcf512537efba043d30010b6039387ee0000ec1f7ea000e87027e2000266fe7b6001e341578c001ddf1778c001e22c9788001e03c4000133733c000056a17a91000fd1acbdc898f049f3ed3aa25b841ef, 0xe29054003f6466088190d126efc148830851020001752b4fc1f8000784f4c928cb888f74003f324a494001752b4f4de98001bf08e01be024cf1d193d312cf7f6bbdc82ef7458bf0826d62141538911337bc18df5bf1edeff, 0x1c310a220002b494a2542f000f0a063e288654def42888b084003c90366fde13ed7b895148c5c7ba0ce210e28111060f8008bc7aa040002ea388710007f6f29e23dd000f138cbc682e75ceac337ba25a0471682af100004c, 0x7c7b536ac40dac000ba8b4daa000ba8b7da8000bac2519a3340041f8a1184003c97daf72064213ab0ea0bc527c4fda2b2330628c620c0d87c5c2273cc8a0001e140c7c510ca99bf85b0be1fc447f7138000b516710213c45, 0x1dc3b8003676d19bc0066fee8da0007686ccd9c003666d0d9f38b6600114df5ebd001af75f6bf73ef44000d13ad19425c3985ab2b6b3e186838d4981f7ca07c0029224cf44599ed7a08c89d01f7fe0b8f581f00034466832, 0xd7daf8006be03707e16c6503e399fdc178a441c772b15314675f000793af9f6bdc819084eac3a82f149f13f68ac8cc18a318830361f17089cf335f0008ca07c650e67f6f2b5ec5220e3b958a98a33af80066f530a600066f, 0xd3cea800005755b64000057099f00071d00a0140067ce7bd5f6c758eac017acf5a00a0039ef51ea9b600072cca19400066fee1a5400771d27a5000693d29a55bce93001afdd06bf000e85cfec2d7e001b3e52ca4001e8ec0, 0xcc39ffb476b6bcd78006da733b4f6de9d711b79b2677cedb87710006f3b7f708006f6deb4c6df0019bdb16de001b4f69398db60034a695ca1a4f9ee7cdb2eab4f657739b6800367caf95c00005d29a5728693e7ae11d5397, 0x745cb1e8ee3dc8001cfeb5e5dcc399734e6cecb9bf39e71b8c006bfcc2edb4ee817319fc0069cca6d9330800722ed770b6bd01a29d6bb676e001c9e54d3ad934e3a173fb09db00076cedddaed176a00330b5eed1da5af000, 0xd9c00366ece76bb3400693d0dbab75800cded7375000e3bc7b8fee9001c8391725dd000337ee5dce00331e816b9b94006bf7a3a534ae58cadb89af3b572398332bb7d1b9fdd6e806e9a5f45360cd5b933f800728e4f2aec2, 0xddf9f3786b5dbdab73dbb16f1a0378800d5ddcf78000d5dabf5838cd5c00002bd1d9bcf79f772e83dcfa26eee8bd43a3f4ee93d33a5eef001b3b766edd3bbb80066f746eaf72eed000e41cc36ad03bb00066f6c4df5c2e63, 0x6f8e0739ef5000d7b95ef4000e6760393737b9f79800d7f9432c002cace4732ee4da2e89be394d3dbc8003b576ceb740374d30d83356e4dc8003ad802004001daebf7a398393391d81959c9edbd2bb9dcc6e8dd3bafadf72, 0xee5bbdb36b575ba01ba6986c0de32dead7299f3326b0000d99b43646c5ac3b9b66001c9b94f27dfc001daebfda3b3dca6e9cb7c83643add6bbe5d169edf60034e6536cbbe4003d1dc6e4768ecf744e534f37cdebd6f7b000, 0xe04001b3f6ae000037276b6f5b90006e4ed7a61bdee4001dadbcee4000ed75feb0cc594dd6eb0001bcb4abb5cffac1db39375bb034ee80722d99ba6e4ee5a0f58000de5a55dae7fd7ef4773ef6d80e637defedd1ba775f5b, 0xe675fb9bdb7a41ce6d96d79574f6f9cf8dd3adbbad6000339e74772ee80038d719ac5dc800774ee5dc6d37700033febf76bbc7796f3de9ac3726e1e01a01dbbadcc3a7381387d66d873e65bcc8e533f800eb79d749eea, 0x744df34f67f00194b5fedecc3aa37935e76bc0dc8e60d14eb5ba680de40036f380d51c0c003b8732e233069074add3406f2001afde8e7f6bcee371b99cc1ac34ee6174ba01ba696d30dc778ebccdae733f800d01989b06f1, 0xe12001b8ba2d05c180072c7a3cbb98731e65cd35a736d68003296bf7a39ff75694d27a57ade58dc4d79dab91de598332badcc2edb4e6d170edf359e7f001a033135fde4003293d1cffb0f79702d3bac1af391727b4767b94, 0x4660c518c4181b0f8b844e799c38002ca8ca07c6543c1ccfede56bd7bd1488d8eee1aa629170e00008560f0d001b3f6681b83f0b63281f1ccfee0bc522363b95fa98a45c30003786e9b1b62ba3e140036ce94d27a5783665, 0x1abb39b856fdac7888007a2e432a6c0d3ae6b4e6536c9c4000720d93c3c006becffad363652723c27753b5db3aff66e65d9fa55c9e9dcc3c0f77e96d0bc2b4170ce1dc38003c9e1cfb5ee40c8427561d4178a4f89fb456, 0x2fe001b0e7c6f99938d000eb79d74b717e3000357385d99b3b68682cc9d6ddd7126c1c55af6f1771c5c00713ca6e55b66c2d80dc1cb714d05c540000572fc50003a86e9ad3636d96f0ea7417130019cf88b7ed99ac5c0712]
private def c_0_1 : List Nat := [0x7e2fc4001d0e03be0006f87b6f6c0004cdfbbe0006f8831060003bbdf1be0003bf79c2d5df8006cf30e6180003c15c2b80003c218430001a2b2a328b67c25fcd6153612b50df55ce36001b3d5cab8001dd9ac358001dd97f, 0x3da8c9e3c3a16313dec44a09afe4000b18868c9e39bf8760d4f70e316b0a82680003a6fe0b8b189b04e2196e4647b9ad12606a0d40003585054c1a80003c740df9c009af30df3be06a8c6070312705c919c0b7f20d4006f8, 0x7dc254001757dcfb8001bf1c87aa1124e7ecf91e71547c8000bac228440022f1ea3d4000dfc2d3d44dcf50002ea56a11c23000075f7bef000121f7bef000d65ee3eddf0f137e8007b8fe77c0002b50b1fcbf900037c67c03, 0x8580d01a00082e7b5193c71bf0ea123fb896fde27bd88ac134a99eb3d9c06220342e70a1e70e349d0501a00079e7ae307010011704ab587de0022ba5112afedf7bdfdafb59e13ed846fc1ee45c8970a21b4177eef9092c5d, 0xdf8f6f7fc197e2fd60bbed7ee4e0aa6fd829c70b7938000fd1acbdc898f05f69d512c4fb841efe17bde0c6fadf8f6f7fc197e2fd5e13fb896fbdfbc0c8420d1f10e186b0de121d3e38001291d33a6000ad25209b0900015a, 0x8c9e396f16a38c65c2a2de001193c724cf2a168b31c24f613bbe0625bc000e6592f009f292dc0fa9ed16fe0f0acb74452ad108ab0008070acb742b0001336e6dd2de001fa0d16b2f72263c112c4fb841efe17bde0c6fa, 0x8a03456546516cf84d6153612b50df182ab85bc003c9db2e8b32652d7fdbf8d6b270fdbbb6700e36fb5ee40c504970eac3a82f149f10860aefda2b4c3466efc9c1562de001291562ac000a9a322ad12e0596f80704a22956, 0x7f705e290ee240a61625267b40035f67fd69b1b6ce5276ae4730709dd5c3b74ba2e0d993416d0da3c3f4b6f1726daf8869de31c2b6f3802de06e0fc2d8ca07c733fb82f1488d8ee57ea62913c0001b65d1664ca5afcb7e58, 0x1a75ccbea6bce4768ecf6f8e9f56c12000e4dccb5e7d4001ed3b3766001da3b2d8cf68006beca59ff5a6c6db2f01af399da5b4ded4505951940f8ca878399fdbcad7af7a290ee240b154c5267800000dc1f85b1940f8e6, 0x598b300066f3b2764001d0047b740066f04608c0000515fb700002158cb18000053726e4003bb3726e400005624c480042583907000048839070004258710e00066feeb0ac003b37a3aff30eb5e05a76096dbdb39f356c12, 0x1c0b2a1e1538b032e1c0b27c2f9dffc28838f781904ed2ba53633a4506d7963526c3bb708a123dba765682ccbad42d2b26143928c3d06d97e4500045394728c0036794728c0066f4ac9580001da1742c00048a1742c0066f, 0x31862ecde3c00010ac1582001602c1da2b04006d975fad35b35edc0e91d3ed1e1c001d7ed96bdcb35a3a474ef4768390dc000330114db2ebf5a35e748450003c9633982284651cd150688b687f1198901f794fec65439, 0xd7cf0209657d2ba53753d16246e48a70ed8ceb1af3a458348887f1e23c2b30ce8ada3b3f6e9d95a0b30d950bba95110fa0146e2776e71fa0a43c00453e3fc7c0001a58d29f8f8006cf29e538000420780d01a000eecd91b2, 0x6cf26e4d80000a8790f00003aaf15e0000914395e00000a44889000042af100800794fef696d3240b1293114000f258cc5003ef29fd8ca8723816543c1a22d8a9c581970e0596bd8ca39a292988a90fe234288383b9ef032, 0xba9985cd36cd01c7c00702d5bc6aea00063316e2801f195af6328e68a44522a0d116d0fe233ca7f70e4702ca87854e2c41c7bc0cb5a6c6402c0a8ee15225b74ecad05788790a586936046870003a0044088008a726e4d800, 0x84af0de1800d7cf02096577a31416546503e32a1e0e67f6f2b5ebde8a43b94c10f229439d635e749c7d60ba7a45b448f10f001b1a280cad7b1947345253007de53fb1dcb2a1e3ded2ba53753b376ae93302c1a4447b456cf, 0x749ad3636d9e44451cd71fd39aadc3f27000ed487ebe78104b2be95d290add9e60e19c7eea70ee4bc9c003b3e44e9f686d1e21c94003b574f98b40664d04d8391000dd5b7b30d0e735ddf406966d9c7c00778d5d43800175, 0x856eb35a6c6db26b18171f725c31d16642feb42adf2c000344eb4650970e4193bd3a45ca1472b001178e91d200041d58d1ae52001b3d1aa3400087c1f8ca39a0bc5253006e1681f7f63bb5f3c082595f4ae94856ecddaf27, 0x21e06e0fc2d8ca07de18e67f64960bc521dcb2d4c7276bcee394e9ddbd98687777d2cdb396680cc0e4887800632fd22dbb3cc206cdfc1f8ca39a290d1064f8e16bc324a94e204177ecf3b95c0827dc20f7f0b77b18f4ae94, 0xce006e0f9bf85a34632bc3064398bf92577af8c9f4178a494e31f087ed101e71efe57c2e042d0780eb1af3a4cd2e40daed0ac0c3f93800632fd22d8e627dc20f7f0bdb6c48dcd63780001e8ebe780ece09657d2b0af4a6ea, 0xeb7dc9adb61de1a333d8fe54ee529b69e715cb35a9ac60557398000753a01ba378d31cb00042ca6d4d800671ce1c9e280d15951962a0b67c2398bfc3f7cf119683c0758d79d2669721b376830a365583938007e8c662de71, 0x1228bd17000014648c9000014f39e7000fd18cd612d4663234de1a5d5000367c8d918003bb2d45a80030a365587a70006cf586b0800ce39c1683d156241c5b1532ff94b5fe95d28dab79b93de998f34b98dfdba374e86, 0x878398bfbfb795af47015387e6f9f3a938a441d58c38851162233ff7ec2c9df8cb5a0f039835e732e6d47681721b37a775418a797abdcf1328d28cbbf0019bd1a2340019bc4c89900116d8cb123ce3268bf570000768bd17, 0x814000689d68ca12e1cc2dea854e2c40a1c65c8684021a0000ba8d01a0000689d68ca12e1cc2d16d16472f54001095fd4500005d4728e5000c662dbd121f9532ef27ca59c34ae946d59c6280d15951940f8ca8a90e45b3e1, 0x14028001d004c09800393736d7b1a800792c65fa671ce0b40a9acbca5a574a36ad02e4df53906bd37aabecd7703484c2f0b9ea0605349c92a6b05249d90b0af116a68b5836830a502001b3e35bc400010a9a534001b3de2, 0x7f6380928e577af8c9f4178a514083c384a718d497087ed101e71ef2a9cacb91a1e16342042d0196f0140e35736e6334ef46bce477f4deaafba06909804cbaf74dcdd9a9f92226e8151fda280ac1206c001d00140280066f, 0x7e8c65f681f794fec838e682f149fb0d13ac12e1c8e087013c193bd2e518c594403a59c33897f342e4728cdee4e9f86940aa8a5a4878008b6fd1e4b197a243f38671ca997793e5277e06e0f9bf85a3463281f7860c87317f, 0x1178f19e3000c65fa45bd9a3989f7083dfc2df68d12b007de53fb3ac12e1c8e08702ca0bc527ec13caa0d01979c7382d0d2ba51b52b120ee4334e86b9bd6fb935b4dcd877868ccf63f95390fca54d793ba76fdab087800, 0x1cd05e293f609e550680cb8399c73813ee107bf85ad02fe06de890fd8094cdaba6ac1949c890f000c64a98b63ac0c9dec638119c7382d0cd3735c8a6eca5718d7ba418077c1355bd6878d838c2d8b1cc1425300074014028, 0x2fe06f605c64dc8f13f669723948d7ba45fb56d3f0007e8c64daba657f2072900a72348b300d27329d703a536789f800367bd694c001d00560ac003197e916f66bed1a254c5b1d6064ef631c0803ef29fd84b8723821c0b2, 0xfb468e70d2ba5338bd1d9a43d87a7e6d4e434368c6b643c003197e916f66bed03ef29fd8d13ac12e1c8e08702c8734178a4fd8279541a0f4487ae90563181915316cef4b9463811100e90cbce39c09f7083dfc2d68450, 0xd817af34ed057fc80902c4a1107c00391ca46bdd22fdab77ac003ed1a254c5b1d6064ef631c087c607de53fb0970e470438165101e0398e41b27641b951f4fa0f80026c9fa9f3bf000014e7a7e0000149b136000eec9b136, 0xab7bd183efebd7ba324800749b1b62ba6757b9ef580036ae9ab0652723420003f463316de4ee976afb46895316c758193bd8c7020734177ec07dfdbca0970e47043809f9c73813ee107bf85ad02fef4462b0f3cbd5ddfc1f, 0x64ef631c081cd05e293f603efede504b8723821c04fce39c09f7083dfc2d6817f036f45da90fdd307f24e5aca2f01cc727e41ba3646527718d77def4dfc43c0015316c758193bd8c702338695d2942334b91ca46bdd73a4, 0x2e518e040b2880748aa0d01979c73813ee107bf85ad08a05fc0dbd121ed79d71bcca4e6f60399cc158d890c95e1b4a755c605a3491e26f4e920a0f80a66f81c878006cf7a20f8003a00b416800632fd22dbed1a254c5b1d6, 0x21e0018cde8723948d7ba49c5ad2ad8c2bd00018cbfbcd26d6844e7e3d7a00015316c758193bd8c70200dbae379949cdec073358c8a3124de0022dbf463239a0bc527ecfb40fbfb794344eb04b8723821c04f06454c5b3bd, 0xa1026187f1e4debafabdc6b9e9d5758003ca79b66a6f000c65fa45b7da344a98b63ac0c9dec6381007de53fb0970e47043816439a0bc527ec13caa0d0ce39c09f7083dfc2d6817f036f44878994689bdaf5e8cb4ac483d19, 0x2a62d9de9723ad18e041d2ce39c168399ca46bdd66b4ab6c01838c2d8b389d18d2131b36e7afa4eb4219e64466e5b2b0300000d9eef508000f258cc5bcc79b0a98b63ac0c9dec63810f29fd8cbce39c1683a6ca4e4f605e8, 0x632fd22dbed03ef29fd8d13ac12e1c8e08702c8734178a4fd8279541a032e2041c27dc20f7f0b8a00cb386712fe06de895316cef4928e53a50223197221f9b175b5e60196b28907e4ea07291a121e001fa3c963398f36032, 0x7ce6f85b43f0645ccaa0d019707338e7027dc20f7f0b5a05ff2d65156241de072751d949cde63502e42b0ecd615c7937f57b9e2651a519502001e4b19ce1a574a36ad02e41e53fb19641ccc1b79bd55f640985dd73d40800, 0x146a180561059c7937f579160000f02c058001b3c8b60000002aff5fe001f681f794fec689d60970e4704381cd05c4ca34a3abac003f463316daf3b87da07de53fb1a275825c391c10e0594401cd05e293f609fcad653e1, 0x15875892eeda5378003f463316daf3ed03ef29fd8d13ac12e1c8e08702ca200e682f149fb04fe56b29f0be737c2da1f8322e70d0aa0d019707338e7027dc20f7f0b5a05ff3666351ce67293ac232aef5a2ebb9ebff0ad5b, 0xd299b331ba6ca5bce45800632fd22dbed03ef29fd8d13ac12e1c8e08702ca200e682f149fb04fe562da1f8322e6b2a1a1541a032c9f7083dfc2daf281916eb891ac5ca49e1ccb9b9bc2651a52650200338e705a1718134c1, 0x70face6f000632fd22dbed594f85498d13acf9cdf0b687f9c7380e627dc20f7f0b5a007de53fb82e5fde8e5aca2f03983c00010960d41a000ee245bae246b17294de7379a7603919160009312776ab008f53a9bc00338695, 0x2fef01c8e69cc0b048f4dede377962152d91591d1b12d87a097fde8ab86b0d869edf37780039474d94af40006cf592b20007e8c669353a1938feab96c1a539eef0006cf922ab80000a37a9d0008594ea93000761a737cb8a, 0x2da5b4003bb2da5b4006b4ce39c1682ffeaf8541600a9920b0005de74d9a5c8ba4ca3778003197e916f5fbed03ef29fd8d13ac12e1c8e08702ca200e682efd827f2b5950d245bb57c2a4df39be8799c73813ee107bf85ad0, 0x3ef29fd8d13ac12e1c8e08702ca204177ec13c87f2b5950d1e8a81916f85f3c1a37c2da1f8322e70f0aa0d019707338e7027dc20f7f0b5a05feef65274c4655de69510e9175dcde3c9bc165642da6aeabce21a40b000005, 0xab85a4003f463316c649e7ca5afdfde95d285a4d41b0ac139f5aa6f1a532498ce22d200229ce29c4001b3d9d9c4001dd931262000741f1a213240066f3e27c40066f1d03a0006527a3b8f61aeb00116dfa31903639a293ed, 0x3e4fa0bc52064759fdbcae10fd8259ef873c2c702d08390e05904f880550680cb21fcac5b3e18790d0b9c3f37cf9d40c8b0599b33191e580e9b293c07d49e1c8aeb2d3590b6d571a5488052349837181302c0006f8b4aff, 0x3ef29fd8ee1cd05e2929821e344eb0b687eb2a1a13ee107bf85e525d7afdc8ac1d9fb45853a27298672aad05a9960b48008c207de52ca8691947345223cb01d3522ca4e44878008b6fd18ce71ce006de8bed1cc5fc68aca, 0x9e5506813ee107bf85c1c4660c8879697664655da81a3a605d2660583b3f68bac614e9f0cedd3b2b5280e5543ee51e007f0e119e44131349ad4878006cf222440008a729de000085947d40800632fd22d81b8c3194166be, 0x3ef29654348ca0b0734178a4a61fd8eed7c4fb841efe1794975ebf732451892c6db2e730ee555a8b432c169000c65fa45b8c3195653e15266f8689d616d0fc0fbca8680b0734178a4a61fd8eed7c06c25c391c10e0593f6, 0x8388cc192ca16cf861a17387ef9d4990f6bc5a5d9919576eb940d1d302a0dd6660228c48dcbafdb558e756ea599b74ecad4db975a80e554ac9850e4829461c43d4bf21e0000f0710e20018cbf48b643daf4611a27585b43f, 0x447b10ad9129d4b04003bb2b656c0042544688c00048b3e88c0045e44687c00002caf9f1ce69e2d2001fa45b792c6630c6505839a0bc5253007de53fb1dc06de88d13ac12e1c8e08702c9fb04f2a834065c4027dc20f7f0b, 0x632fd22dc6103f194734178a40b1e53fb1dca608a3af2d243c0d8d13ac12e1c8e08702c9fb04f2a83409f7083dfc2e0e1d95a0b06458007e8c65d7c65372ecc689d6064ef63184b87207de53fbcbd9550fb9ca1795c6d916, 0x8c31947345282e07de53fb57445a8ec8b000c65fa45b21f184689d6064ef63181f794fee3284b8723821c0b288039a0bc527ec13f95c08058a607701b27dc20f7f0b228c48dcbaf2d322eb19282feb05608007764a094000, 0xc65fa45b037186328e682f149fb01f7f6f28689d60970e47043809e0c887bbd35f18c59440e57020162981ddaf89f7083dfc2dd72c1758e675a657d2ba53756e774d22f62baf60fa49b8b76d08e8b322d02ff56d60800, 0xac076685eb5219474003f48b7194689d60970e40fbca2b64a111d0b1b73a800661d39be6716b3d02e1f794e2001be730cdede5bc73dce2000e6b79680d14db260800917b164580074ce9f68ba4d69b67916cccc8e6a6f4a7, 0x582d7a8ee60228e935a48bdb2b0400319036b05af3a676aecc87c611a2758193bd8c607de53fb8ca12e1c8e08702ca200e682f149fb04fe57020162981ddaf8aa0d083929e45ba443fc33689b661f3067165572995e754e7, 0x7e916e30c65059af960aebca443c689d6064ef63181f794fec25c391c10e0594401cd05e293f609fcae042981dc4fb841efe179808a3916246e76cb5e2d2e732aad02ff58c8a0008c3194160e682f1494c01f794fec7701b, 0x5a148b0c89961eba7415c66246e53ad3eab60014c0f0a4547c001751e03c0003b374da732a69d6c9478003197e916e30c651cc4fb841efe16344ac1d60970e40fbca24b1488d2bd91747400367a3d22c0017523446800319, 0xd39af88a3996bce45da8d13ac12e1c8e08702c9fb04f2a83437cce2d3dacdca387da1a02add60000f45c86c057e46d270cb854495e14651cc945fb3ce2b2f36202501a275b95c0888db5a8f6527239828fe59ce2a69b017f, 0x59af87729821eb07292ebd7e451ccb5e76ae478651dd39986b06d9745993416f9de3acdc381b000b07294618ca0b35f114732d79c8d60cab9a9ca560000b07296bf0371863282c03ef29fd8ee1cd05e2929821f47729e61, 0x165100734178a4fd827a33064b2877298e0643e8e8b67c25cce995337ca4c8a02e3035709d0008580b8170003da4e9193c78b4b501702e0010b292114001be4166b321e00329e9c6c60b0004618ca39a2941703ef29fd81b, 0x1c10e0594407ec13c9f7083dfc2c193a6746bacd63022759656817f582ef795d24ac0e035437d27400350ea76c3580004651a26897bd56a48001650d116cf84a99beab8b04003a676b1840fbca7f7194689d60970e470438, 0xe41a59b596f77a494ac17257d22c8a8daa4f58ece8378f25bc003678f31e4001d003167400367c6958c00367a4f49c0017522a4540002157caf8003197e916dc9ec08c31947345282eafc0fbca7f646f5f81b1a275825c39, 0xb3e00337b726b8dab2a35c00116dfa319d7eed40dc618ca39a0bc527ec07dfdbca1a275825c391c10e02793ee107bf85a338a00cb68ed0727b009d6b6d3b9536cedecc2e0077298825a0b65eae6f0dc778b99d0ba4f74eea, 0x2bc0dd914e68d18f4a906c555b4e5bb9901d1e4070007e72de5b8003a01b03600025d77aef00038c776a15de000eec9712e0005d4548a90011790b216000e9f5fbd1727b3dd1650d69b0f5ae95d28d7373f2c730ec5d6ed2, 0x793186328d13ac12e1c81f794b28df3e124af34b79b61cd05e293f67f63821c04f2e42e1d3ebf036f449f7083dfc2d19c50065b0175a16358c0b6cba2d9bb3c8dabf274e01bee54d5c3b94c66157d22c549121b577a90d63, 0x3dfc2d198325945bdd3d9fd80bacd6302745b376791b275a772a00e1dcef5e60b67c274ca915305c606ae00e000fb40fbca7f6344eb04b8723821c0b28800c873417594ed5f0973868a4d27f0d8a44514c152000fd18cc5b, 0x3dfc2c68b126146caaf93a00195f4ae94857949d9bd1da0e436069dca9af38fe61d979f9cf36cd000b80000eca4e9f68ba6e1dc976580e000c65fa45b8c207de53fb8ca344eb04b8723821c0b288039a0bc527ec13c9f708, 0xda7b4b6069dca8481c2ac41dca6330d0e6d9ddf406857706cb0abe123c6f67316f000c65fa45b8ca3989f7083dfc2c68958a4f854003d1275b35c869dd785bcb7800d8195330b9e6d9a00b7800632fd22dc653723989f708, 0xd2ba50bf8d127dc20f7f0b5a10af293b376af45c071fcc3a7f60361d3d874ac729c6800232aca1a22d9f09535f26f8d2558c3a001b3d58ab0001dabd18c3194734178a4fd80fbfb794344eb04b8723821c04f5959f8b7edb, 0x3ac12e1c8e08702ca203f609e0c9de9252b1cacdf1722a75894d7291a43af19535670a9304aa4000d9f1963200195db0b81d3f8f40065274d95de8e34d3b751c86cdc680018cbf48b7186328e68a505d4c01f7f6f2877657, 0x1939240045b792c65fa46103ef29fdc651a275825c391c10e0590e682f149fb04f2a83406593ee107bf858d21317257fd5faae5b7240004a47e4fc8008b6fd18cc6103ef29fd9078ca39a0bc525625fc6893ee107bf85ad0, 0x56241dc86cd6146cb1ee9ed5ae034faa416d0f0b99d323d874a9a83ca60b35a9f9d643f953d34c919249b65a06f1a1e006e0ff26e6c9c92de0000f06e0dc0022dbf426c5b6d365a00114ed35a6000d9ed35a6000c667355f, 0x8559ab3001a732982c21ee2b406f16bb9e952000632fd22de57d2ba5230c652fe3447313ee107bf85ad0857949d980e76a06de881f794feceb04b8723821c0b288105e293f609e8ce28032594e9b6302e2deeb31a654, 0x70ba75d76151a58cb1b96d6793f8b78006cf8df1b800632fd22db988c31947313ee107bf858d12b114a0b81f794fee876aaeeed71d5e96ca8db077680c91924003b858849293e480005d492124001b4b906c873ae6b60634, 0x3ef29fdc651a275825c391c10e0594401cd05e293f609e4fb841efe1714019652caeecf4ac2b5a05ff4a16fda3b3f73e3ddd2c28d913ad3ca930ebbd7c6494ac72b8c66f8b92b32a75894d25da7a2ab1a39858848360649, 0x1d83b0001cc39bb34e68004a4891120007a3b3734659721c300033cc93bec006d1d9ee534f37c702cf324ebe001d6f39e49001d6f7233ce01a59b2b79ce8cf00075bdc8deb806746cacf00045b792c65fa00e76a06de8c61, 0x729a7b5e6f9702e9975efb6c2df171f0ccb1b3477298236afdd1d1dd8bc0f540b67c25cd121f92a6b50df1b03029e28155c39a9bd072075fe308760c0bb09a92d5ca1d800337a5a4b400002a6a4d400289d091d83b00066f, 0xd01bc5ba68bea8003416cbde2eb798000df20b087eb26fbc9c006c6d8ae8cd80007e916d8cbc92de03b5f393d81afc0dbd18c207de53fb8ca344eb04b8723821c0b21cd05e293f609e550680cb8804fb841efe17070192ca, 0xe9000002f49e9200002f48e900033f72a6e9ca3926e9d0bd1fa9f45e83d13ac00000bd17a2800ea7d47a9800eb7d47a8800ea7d4c00753ea60039f73fea7d4c0075be7fcfc0075be7dcf800720e47c8792000e49c8f91800, 0x2a6bde7f6dcab373d2ef69001195653e1a5ca4fad0008594ba97000767186328e682f149fb01f7f6f28689d60970e47043809eb2b2ce581dca628e8b67c254d6a1be303593ac80076ae01beeaeeb1d233b74ae92003a4749, 0xda06c00debfe4fd51c9ec0766badd6e7e6d7cc1ce6f4e93a75d83748c3194dc8e627dc20f7f0b1a2c4a2941757e07de53fb23675825c391c10e0593f609e550680cb8800cb750f75419656817feb4ef5f1f2b8c66f8da9a2, 0x773927ac800632fd22d80e2dfaf8766d036006f5ff2776bd51d6e7e6e8e4f6036b8c3197981b91cc4fb841efe16345893b35d7a79ce6f4e55ca392749dd3a7742f59d2ad6f4a67bed3d50003f48b6f258cbb51d8038b7ebe, 0x2db9699031db5392cedda900114ed4da9000b28688b67c254cdf564ed20018cbf48b71947313ee107bf858d12b14d7aa000d25a59b896f000e45c9ec01d8001da81b01c5bf5febe1d9b40d8727e61d53ace7c01c0035033c, 0xd6a43dc6d1e549ac9816d9d3eac483b6a2dfa487f2a7e44dd9dc75416d0d0fcc3f4038aceeda95c56a4000055c4b88003f48c23445b1538ca75825aca879a574a01f794fee1c8e08702c8734178a4fd8279541a107228769, 0x8723821c04f5942d9f0c3423c54d789be581560d1ec0ca9a778f8ee531b4b69d21588bc4003197e916c070eccafa574a65274ce93634618ca5fc688e627dc20f7f0b5a0ecdda81b7a314a0b81f794feceb2cad3994f7c82c, 0x3ac12e1c8e08702ca0bc527ec13caa0d08800c978bbd7c7cad141be36a54fabd5de3c46d2eecda7a2a9788008bc8a1140007e916d8cc618ca3989f7083dfc2c64e57d2ba5215e5274cecddac178a4fd80fbfb794344eb04b, 0x7c7cae0446337c6d4a9d5d6c097742bbaa78a013e53ea7a64d70577aead8f1580000a64cc980077664cc980000aa01400007e916d8cbc91d9949d33a4d8dc3b914618ca3989f7083dfc2c68eb46046b1d3bb303607de53fb, 0x766e99d22d02ffb1ad4eb474fc38d6302e45a09dc3716ecbc7158b67c30f3b495337c5b4ce557ab00dc134883380018cbf48b6f275a3b58c207de53fb8ca344eb04b8723821c0b288039a0bc527ec13c9f7083dfc2c193bd, 0x3ac12e1c8e087013ddc1bded355c003197e916e328e627dc20f7f0b1a2b416a657cb1afd7880063316dfa00e036f463081f794fee328d13ac12e1c8e08702c8734178a4fd8279541a04fb841efe168ce280325943b329657, 0x6d5b032a3916ef94b15ec4749b6762e2b000ed778e62d00d774c6ea7a2dab2a377d80e474162bc7aa931580076ba035fe1dca4e93916bbd8adb2d4e98c56003753726df952d48008c2b29f0c651cd05e293f603efede50d1, 0xd2b95f5fe583f207de52ca86919425c3c76af45fdc391c1070734178a4fd919c50065a5daee80d10ee2abf69cc64d8dce5a1dca636668f06f40386bc041d62aced8a000670073b5036f4630ee7aaf98b406f16bba637535c, 0xd7f55c003198b6fd2308d116c54e329d6096b2a1e19c01ced40dbd11cc4fb841efe170e62941703ef29fde2bd29a4f4ae57d7ee472c6c03f2ac483d8ade2b6ddc557ed398f4096dcb4db725b1eaae0022d81b8c2344eb694, 0xe5654c193bd37c4fb841efe1656092bb5d27a216df24dd39a07715e1bd49d642c7d9962987d6ab14000da9b6d9962800021590b20000051bc378000af1bd6f46f000042508a10008c3195650d116cf8578d572fe60b2be58, 0x632fd22dc618ca508bf8e627dc20f7f0b1a2560eb04b87207de512576b149fdef16c05e9dc6f4dfd62b73ac773049374527dd23bb3458a00116dfa3c9632ee23081f794fee328d13ac12e1c8e08702ca200e682f149fb04f, 0x82f149fb04f466ee37a6fec5798f73e811dc57b49e976da37b46d27b3a92e658519a91f04e65a000d9e65ccb000c65fa45b771186328e627dc20f7f0b1a2560eb04b87207de51258a4fed63b98249ba293ee91dd9a315800, 0x3ac12e1c8e08702ca20032aaef8cbfe57d7f9612e80e723b00a119c76af46c565ad00d774be986d56280045b7e8c65e481b8c207de53fb8ca344eb04b8723821c0b28800c9f1e57d7f9612e9d21cc4fb841efe1656092bd1, 0xdba7645d500cb4ee37a6fec5798f73e812bcdb74684c42694c0c53a15e000e80180300000284c098000261d0593b9a0b9cf15e06026000a071b80c018001a0378b5dd2fa61b565a0019bc5d0ba00006e3081f794fee328d1, 0x7ec13caa0d08380cb6e9d98cc13037ccb39e000e806f0de001e4bf4633186328e682f149fb01f7f6f28689d60970e47043809e0caabbbd2e42ca201d27c6670073b5036f44aa0d08385fca1657d7ee472c6c04baac483d8a, 0x7239636025d53441cd0e5a771bd37f62bcc7b9f408ee6bedb74468d39eefd64c6606e37a93a4ba7d6f4b69cf001186328e682f149fb0d13ac12c3606f97cb24003c96331840fbca7f7194689d60970e47043816439a0bc52, 0x88105db5398dd1ba766e866b7a30db30fac49754d53dc30911258008b6f258cbf415f184689d601d55d1401f794fee3284b8723821c0b28807487313ee107bf8595824a0c9f1bbd338ed40dbd182f149fb04f4671432bebf, 0xe564fb841efe16561f19541a032e938d21303bb1be542da6be9f28f5014f183afdbd7862e6ac94892f8006cddd3b1f747265920018cbf48b7a574a6e71a31947313ee107bf85ad02a66f9da81f794feceb04b8723821c0b2, 0x36f44aa0d0196ee163ef4dfc92f60391ca4ece5f00a468a694c6534f371a6002615e001b3cc09800022db197e8f25d26b4d2ba5373c6103ef28924651a275825c3924a39a292c777105dfb3fb1c10e02783277a5c859440, 0x36f44e7e95d282bf31680de3969aeec0d30e45ae652766e93626c5e45b6457800632fd22d99c39fa574a6e78c2346328e627dc20f7f0b5a02bceb01f794fec25c391c10e059440aae74a0bc527ec13f95925064f8dde80e, 0x4f371ac5000714e1754ec7001186328e68a505c0fbca7f6344eb0ee53140f0a9f9b1400362ec697d379cd557001b4f693ab97c001dabd1cc5a0378e5a6bba0b60697d3073dc8b5cd8b949d224b000e9dc8e5239e000073b5, 0xe1634457b1203603925ec0723949d219ccafa574a6e7aaee9f413766b65fd683b3770324f3bb57a207de53fb3ac12e1c8e08702ca0bc527ec13caa0d019710019360d0aeeb74b61e1ea91772c4b15951d5ec7d4f875f1a5d, 0xac1b1e5f6541dca63abe15a78f861a17314c90549a814820011a1c2a07d5c0066f3847080065276794e3081f794fee328d13ac12e1c8e08702ca200e682f149fb04fc3a69395d5d2a7b98003197e916e30c651cc4fb841ef, 0xfd22db1979206c074618ca3989f7083dfc2c688af62492ddc0c93ce671e881f794feceb04b8723821c0b282f149fb04f2a83420e032595b01c8e52caeecdd26955a05ff5a6945ffb9eab9acb1594dcd6d25dcb12ab6e6, 0xde9bf8ce3b53ac12e1c8e08702ca0bc527ec13caa0d0197100196955a05ff4a6e76d4e61ceee89bdba74375b6b7dc9b0e82de0a933dede766eb7296b4d8ce457f9ac582ef5f1f2b8c66f8db1a12a6c3e7e562152976e4d57, 0xcafaff2c6505feee37a6fe33905e293f603efede51d60970e47043809eb29cc4dedd1b1b749accd0a63158b67c254d789be303572b1000632fd22dc618ca3989f7083dfc2c688af624f4520edb03ef29fd90701c06d25bb8, 0xcc8e9d851b2744d7b5a3b8759a0373769ed400336e916bbda4001be6f66396fd69dcc0012941e83c001291ecc5600331ee7d03b79b6e76b140018cbf48b606c074618ca3989f7083dfc2c688af62492de8a41db6eb5d9d57, 0x8cd95500d18151dabb873aca1b134ac2b59c30f4a628bafb9cfe0581e89a84fa5938c8ed1d3988df5ca8700f327ddf59c8200819b74ac9e408ec0001e04203c078003a01602c0006046b2a1f70000e8329153720e57706cd, 0xe0e0c9ebe9d7b480416518d6665171d7125e59b5ae3e1b4f68003bb25e4bc003bb328650001df3907585b62b85a0c8df3cc16baf4733e787effd27c527ecf3b4eab1166fec83c467bec60a984e7aee80d1e52ab0f6b6ead4, 0x49f1047344652654f4ebdaed5ceb5a6c3d6ac24d8d5cdbb1bc0a042a3183c53966a8629c000e627dc1c193df630f5d811acab9b7637814a312286d770c1e59bb500014c72a80c8a00007810814028001b3c8a8de0007313e, 0x3318358037c0f5b43330006cf99b068000de1ff6907f0010b23f47e00001598b31001836e02a9475aa154800042aa5548003a004c0980084b80f018008a727a4f0006cf27a4f0007ff4eeb8d414b6f68005000646f9e63ff, 0xa32f38fc981a00720efa3b14fa7b63655cf865171b61df2d956a650764893293da2cd81c1bc9e08580e4501355235998d3601f1f83fedb75b99afb19d7372343f8006cf23646800501b9f40e936bec7931df6bec001c9b90, 0x1b1b2aef975bbc7406f2d30d751d8007e706c538001a20c9eb9d6595c0b4e8b67c31462484e2a78ae1f9be526f9c733df85baf61cbff7984f98c4341c674c598b5e0e93dfdc1e8a511a208e01dc41dfb2985630721bc58]
private def c_0_2 : List Nat := [0x6bced5c9ee7d03b334a35f6dae0587e95d11a373b6506046b2b82ee04c77eedd004889b9349d9c31212ce85299706c001d00a41480066f0a41480069d7403c1cdb5e76a8ed54ac724949ded000d01bc9aee98cf2de0162a9, 0xe107bf85f025c66533e3e3daafec65bbdda905d284527ecf387829817041d58d1a342e812ec1b552ed60f68123eb0a2341b000d9e91c460005d48f91f001ba9b6e94d0fa55c8650c1bb31d141e001b6c734175240c9dc28f, 0xc5ac0a24800740d79dc39b552ea488446585b9f666da7b4000ba9102200034e8f01cd05c193e34a11494c3bd171b55fd907563469d0702cf9b6ded41bd8d9551db61df2ed706ba56f9b4366390476000193d77903989f707, 0x1e118c5c292da84fa0bc40e0fc236aa503defedde452e16382281077eca61588a7871465e751a4ba5c9d01a185054e04459477a7b5982c768afa8c0a97b4ed554bb18a3b6dd687f001ad2248da04d028af0378cd144006b4, 0x3dfc2f282ff1a2c49e8a41db606d2599c82f149fb01f7f6f28eb04b8723821c04f594ecdd6e9b6fd58b31eccb143b94c394d761fcd651d16cf84a9af137c606ae00e001a74688323acf5c3fbc33ae335debe379039473125, 0xd36e976837cd643f953d3447600328169db2670006bfcc7b9f40d8adbda51c6e77d2ad7f2c0af00198b2d07f00006dda99c48355f2bebf01da737c90f71aa92c500e000c65fa45baaf95f5fe5801ce4457c618ca3989f708, 0x5a05fdb0e946d49076de90274e736869edb3ad1d2b74d008ec004618ca39a2941703ef29fdbea70dac87f2a7a68904006bf71ba834e3d101cd79cd8af721b363081f794fec83c651cd05e292b177006f2c65a339b6df5386, 0x7c7cae044633435e67e1e01534f04ca4b552000e1234a0092c0045e3c0780006cd275b41d2eb4d8db6520800632fd22dbd101cd79cd8af721b375fc6103ef29fd9078ca39a0bc52562ee09f7083dfc2c68b8dd39a811de95, 0x670f68002c3535119de000042b0d61800632fd22dc651cc4fb841efe16b28688b67c254cdf74e7400018cbf48b6ece3081f794fee328d13ac12e1c8e08702ca200e682f149fb04f27dc20f7f0b8380cb5a6c6358c0960bbd, 0x721b35af39b8c207de53fb20f194734178a4ac4689d60970e470438165101fb04f27dc20f7f0b065a556817fd28da9b0a41db7a49f535bd2dc4d54ba5da0ea74f36eed9c01d03bd24a5639591f2e4b0d4d3bc5ee34af1607, 0x23e3c1de3bc000ef16583324a951e1bbc00110a04441779170928e2786fef7ebbc000c65fa45b8c207de53fb8ca344eb04b8723821c0b21cd05e293f609e5506813ee107bf858ba5a82d89295823eef2288008b6fd18cba8, 0xb927217f8c2abf8628394b3271667a8be296001fa01f794fec689d68ca12e1c8e08702ca0e0327af1547313ee107bf85bdf6311337bc18df5bf1edeff832fc7827051a032e01440594f86b9f2b2a7164001313c355a2c000, 0xd7fa81e8b90d9a06c0735e7701ff4e3a5da0df1d4e9e8c3194d90d11cc4fb841efe16c29d401f794fec83c178a4ac4eb04b8723821c0b27ec13caa0d01971020e032740ef5f1925e566f8b91a150897561a9a5eeef22c53b, 0x4939f5b56922f51f8c99a98b33d45f14b000014d49a9000eecd49a9000fd00fbca7f6344eb4650970e470438165070193d78aa3989f7083dfc2defb18899bde0c6fadf8f6f7fc197e3c13828d09df59c5e47e000fd22db19, 0xd38ea350390d9ae6e3081f794fec83c651a275825c391c10e0590e682f149fb04f2a834065c4027dc20f7f0b064b29d2ed0752c28d937cd3d144a5942304f85e6bbd24bcac8fa844ba5c8d0ac35eeef2e4aff18573f0c6dc, 0x4760018cbf48b6ea23081f794fee328d13ac12e1c8e08702c8734178a4fd8279541a032e2013ee107bf85832594508c13e179aef4929588c647d2e9a15853f2230a91743bae4982000fd22dbc9632f440d80e6bcee03febf, 0x7e916de881b01cd79dc07f8c207de53fb20f194734178a4ac4689d60970e470438164fd8279541a04fb841efe17affb7b9b15e8edc169cd41db9d43daca1960ce6db7d452f631ac604609548ba5a82d89295823eb094d446, 0x1a3ad3293aed8cc08d638876607de53fb3ac12e1c8e08702ca0bc527ec13caa0d01960c965653d380b330e9bd643f953f5416cf861a1733f248e1fbe732cb167cd75150776e4d061328d10a503150001cab82d38ef000319, 0x1a275825c3942849480754554850001752004000001b7a31840fbca7f7194689d60970e47043816439a0bc527ec13caa0d04660c9650b67c254cdf1963475601348892e14c296b24280018cbf48b7186328e627dc20f7f0b, 0x779b9dc469f6c305e292b103ef29fd907d68ebb636d9db62a10a30235875825c391c10e0594407ec13c193bd7c6494ac72b37c6f0a9d5d4baa6a9e7295003ae9f7545c451ebb947000f463081f794fec83c651cd05e292b1, 0x7ec13caa0d0467140192cad69b1b6cedb15051c5b3e187854cdf1a3ab009976488ac20dcdc646d04851ad9470005a8b6686428001fa45b792c651dc611a31947313ee107bf85e575a05fc0735ed2ba51e881b7701ff293b3, 0xe41ba74335beefa32870fe54fd505b3e12a6c44df1b8ac251c003198b6fd11de5701cd7b4ae947a206ddc07fca4ecdde6e7711a7db0bae6d51863297f1a23989f7083dfc2d6801f794fec83c178a4ac4eb04b8723821c0b2, 0x3dfc2d683b80ffafdcd90fdceea1d2b90483b43493a96b7ab73ab614760018cbf48b6f440d80e6bcee03fc6103ef29fd9078ca39a0bc525624fb841efe16b2868a3bca595dd9e95856b40bfe946d4ef373b9871051dd62c9, 0xff194734178a4fd80fbfb794344eb04b8723821c04f595b3331ba96f83b94c6ada3a2d9f0af1302e81208007701ff4ae94477949d9bac21fb6dcabafdceebb56e7c713bed1d800632fd22de95d28daa3297f1a23989f708, 0x732e19bfea0edcf6b2c1825522e96a0b624a5608fa9a585118c100028ef440d80e6bcee03fc614779432b99cd7e43f2c3a5482e41d414bda0e0dd4ead2960000735e7a31840d9474766736dbaccafaff2c10f737834013b8, 0xd0398f6d0ee53107b62ec622caea8c182000c65fa45b76794b5ff6f297ad0a3bd1036039af3b80ff1840fbca7f641e328e682f149588d13ac12e1c8e08702c9fb04f2a83409f7083dfc2dc83a8d8daaf6cba9358c0b6ded0, 0x7a21fca394bd6860887ebf72b94b2be95d28dab73b9875db1b55ed9db6e1b4fb61cf6d6d1dee9745c3ca3800768ddb423b574fa1732360cc594dcea3b00052de8c6103ef29fd9078ca39a0bc52562039af3b3ca4e6cc16e7, 0x5a8001dc23b482aa400652caeebb4aee7d28904006b4d8c6091d800d819534ee61dbdaff78657d2ba53b96ead0da59d136cda3a01c9182001afca5ef9739b674f14b001afdcc90fdf20b369ed2d64e14a580001cd79dc01b, 0x37c9e4a9d5d4baa6a9e4465003bae7dc65dd3e4003826fbaa628800768ddb423b5d0ad81b6653768000d86c56b8b5176392da0ef1cb69e7b400366b92da0df1c1f3dce9a4db6372d2cef000680de2db34c2ec001be4166ac, 0x793186328e627dc20f7f0b1a2c08d66d901cd780d947d8052f293aecae5fd683b87a207de53fb3ac12e1c8e08702ca0bc527ec13caa0d0197100196922debb1adbb4725ba5d16d0e1e46d5fba38a35830ebbd7c6494ac72b, 0x1cc4fb841efe16b40a3ec001d05e293f603efede51d60970e47043809eb29c950616cf870e95337c6deb05618a2c4768506000c65fa45b8c31947313ee107bf858d13ac12e1cc5203ef289295823eb0a96d06000c65fa45b, 0xa099534a1f15303c281504001b7f6a8b437e74a16c2aa32494aba505434b6963912ae001e64000640c2305190005d45a0b4000750253f21682d0002a1545a6150800042a895100084b19232000632fd22dc618cb95cbf8d1, 0x810944acbcd4a0382320e58c429d65a33a08de5aeb6cab74b54ac461743bb2ce951a5a52f100b8f60ac21e1914e000e800b016003602517ecf3a151252b2f35e14404a0344eb6d65968cf6faa12af4b696652cae8a1d3695, 0xe107bf85ad0857949dc3d103ef29fd9d60970e47043816505e293f609e550684f96b83dd50375a0d98b406f1d04e8b66e8414fddf0ed0eac0df4ac8007a2e43602bf236939fb3ce1970a892bc21a20c9de97279075a2072b, 0x49d949b736b52a938006c1d84e414a8006e6ddb636c57469380000e6bc51c0dec0d6852d54e57d2ba51dc3d17b5b64ac90fd39c9dc16cdde2e8b41159000c65fa45bdb206c0735e28fb00a5e57d2ba5230c652fe3447313e, 0xc65fa45b8c31947345282eafc0fbca7f646f4ae941a275825c391c10e0593f609e5506813ee107bf85c1c4660c9650b67c254cdf1b7ac29bc15d026007c4fa0500a6f6a320008a72aded0003a014028000cde14028000, 0x57fa4b72700956a65ef12358b484ac800064ed4ac3e324ab0d284468a4a654c80085ad621e11f1e117165ac353511a55800632fd22db5e8c31947313ee107bf85c5282e07de53fb1a3b43416cb236afd273868c85622347b, 0x632fd22deb428fb000735e77006e3081f794fee328d13ac12e1c8e08702ca200e627dc20f7f0b8a505d6514bca595f4ac2b5a05ff4a2a92b39534eec61dca6330ededd5b66876ae5d9dddb0b92d2daca3dba2d9aed34211b, 0x1cd79d9e5228fb01ccbb48c3194689d60970e40fbca24aafb5a6d9da5b4e5f11a8f7966b038870baa255800632fd22dc618ca3989f7083dfc2c689588a505c0fbca7f63b94c48b8f60035fec5d8d2f9ce69eeb39f1da000, 0x7f6f28a3ec001cd78acbb3ca4e675a3b4db3b4f691208ca39a294175884fb841efe16345811ac77006ceb04b8723821c0b2880fd827c1c064b05debe324bcacdf1bca48af8a9cabca83ba3d8a9a78977abd653ce2a400159, 0xda7b4890465359afc0d8d13ac12e1c8e08702c8734178a4fd8279541a11009f7083dfc2c190a9dba2e9682f1cb39605b29877af8e8e9bc4bba7634cabdbce203f6a8152000e807e0fc0024046714d2ac003197e916e3081f, 0x710dc5bc6a8edda4dae6966d7db3804f916cf84a99be302bc6ae506000c65fa45b8c31947313ee107bf858d13ac12e1cc5203ef289295823eb0a234f9000fd22dbc96331840fbfb79451f6000e6bc565d9e52733ad1da6d9, 0x79aef4929583a4a252e97257d07eb1b445120018cbf48b651f6000e6bc565d9e52733affb7eb47a3186328e682f149fb01f7f6f28689d60970e47043809e4fb841efe16b29d4654d3bb1877298dbce0b6cba9358c0b69e82, 0xca5afc5497f5139672c680de3bc9aee981520018cc5b7e9418ac80e6bcecf29147d80e65da3a9da3aff5a01b8c207de53fb8ca344eb04b8723821c0b288039a0bc527ec13c9f7083dfc2c192ca2fe50b06e59cb0604af3e1, 0x2a83422013ee107bf85a338a00c96517f2858372c99ccb0604af6d3da4f85e6ac477a494729583a4a112e972814108acb4498707ef16dd39891b052893ce508003f3b70a24000056905640014701cd79dc01b8c3194acbb3, 0x3efede50ee3ac12e1c8e08702ca20032740f8d4ca5d15b4f5a40002ea2b456800d01bc77935dd30918003197e8f262d81b01cd78a3ec05d7948a5b99d7e2a5dc46103ef29fdc651a275825c391c10e0590e682f149fb04f, 0x65834ce6d3da448365b0a364d236e9d95e20605b1d726c79ddec088c75eceb800740345e19d719a0c87312577af8e0bacbda910a201724a0f3a293f63ae0022b3f06b10a1d0000632fd22dc653643447313ee107bf85b0a, 0x5e2ea27c8b67c3c6ca99be36faf2b0b9c623b2ceb800da3b3da42f1000c65fa45b036039af147d80baf2914b152ee1233a58c31947345282ea600fbfb7943b8a13991a275825c391c10e0593f609e5506813ee107bf85c1c, 0x3ae00232aca1a22d9f095337cc44dc56174000368ecb750e736cebc6900018cbf48b7186328e68a505d4c01f7f6f2877142036039af147d80baf2914b7322a5dc3f61a275825c391c10e02793ee107bf85aca48ce94ebad0, 0x15b4f44cf57a0c0018cbf48b65080d80e6bc51f602ebca452dccebf152ee23081f794fee328d13ac12e1c8e08702ca200e682f149fb04f27dc20f7f0b0643b94c1d7cc5961d2ad0690ea5d03bde57474df153d786897bd59, 0x3af9672a2d0a0d98b406f16eed774c142000c65fa45b6bd1840fbca7f7194689d60970e470438165100734178a4fd82793ee107bf85c1c064e95d4348d95b3dd030a2746c9debe324bcae04463da46f161ac42415ee9c9e7, 0x759a45d7c6103ef29fd8f78cb964bf8d11cc4fb841efe16b43709d60970e47043816505e293f609e550686cdd09c9c53f5bc3b9f34f1d7000c65fa45b15251f6000e6bcee00dc618ca3989f7083dfc2c68e525d6e64a5942, 0x82f149fb1d60970e47043809e8ce28032594f861a1f9232f9cc6abb58d3c69d6dc2094f84ca34a034630521c0220de51c740f548c003197e916c0d80e6bc51f60142766ee378e806bba5de8e986b9b10a5a46ca8ebb738a9, 0xd319fb48ad075c3dd5072662475f74ee8a46f8d2edcfdb8926981d700116dfa3c9632039af0a9284eb00dbb8d00d773f7263afba7744618cbbc7489b91cc4fb841efe163458901f795a5dfde981ee51d236592feb432a3d1, 0x8a34d0006cdda04ea92000d8043f4e661d6ae0b2a14b48348c003f48b6f258c80e6bc2a4a13ac28eee00dc6103ef29fdc651a275825c391c10e0590e682f149fb04f2a834065c4027dc20f7f0b065a0378a466bb9672a697, 0x36039af147284eccebd23d7f95cbfec07242a5d601f794fec689d60970e470438165100734178a4fd82793ee107bf8583275c90769b123734908dabfa695830ebbd7c6494ac4632e49754d4f91a5788b60de9fca68003a3, 0x284ecca380e6bc06e30c651cc4fb841efe16344ebd23d7f95d4d2d03ae00230c65036039af147284eccebd23d7f95cbfec07242a5d60e68a505c0fbca7f6a6b2a0ee530bc67cba0c3bb2f5e3af5340022dbf4792c6630c65, 0x3afc0372147d80509d9e5301cd7854bac771989c967e6d9db230c65d7f95cbf8d11cc4fb841efe16b400dc5282e07de53fbca9adb4e8ee531b7b57361d64a6b6898272daf14d0008c2e0a7cf6d7411936829a000c65fa45b, 0xc65fa45b8c207de53fb8ca344eb04b8723821c0b288039a0bc527ec13c9f7083dfc2c1900e6bcee0a3ec0152509d9bac3af98b29ebf72595d6817f534eb920ed36246e692534ac1875def2b37c54eb280e000c65fa45b, 0xcc86f8b91af4f2b08a9ba36246e5d7e7cacbb1362a5d7594fb3f6dc500dcdb64fea735169e16c493c8374e845b15b8c2942cf78e550147000eecaf942000ed5af4618ca39a2941703ef29fde5ccaa3b94c3af9f3991d00a9, 0x483b01c965276603854b96da14d35094728e0022db19792fd1dab5ed7e905c9657d2ba53293b37700380dc6103ef29fdc651a275825c391c10e0594401cd05e293f609e4fb841efe160cb0eb9677af8c92958e5718c8fed0, 0x27dc20f7f0b8393a91189868e614eb9850009bce6dbc3ae0021298530a000245a430a001dd97b2f6001d9bb58c3194734178a4fd80fbfb794344eb04b8723821c04f5943b94c4f97c30d08ca93302aed4095f000ed5af6bf, 0x82f149fb04f2a83409f7083dfc2d65396da1991d1b12372ebf3e6c4d8baa9d618543e784988b67c30fd7cbe736e692bdd705c2614003f463316de49282b71840fbca7f7194689d60970e47043816439a0bc527ec13caa0d0, 0x534001b3da253400229cb650200229a1742e001b3d9942e0012921730a00360392d7f949d9e5776ad780724128e57f2e39630bb4350d3428e0018cbf48b65ef5fe52766ed5af46103ef29fdc651a275825c391c10e0590e6, 0x3a70f36f6bfca4ecf54e57d2ba537542ba1dddf4b36cd5c0380d8e682f149fb04f27dc20f7f0b4671401915b2505f8c0a17e000fb7276c937a13b6850e35ac829a8192e719031a499ea6b2aa564c8d11815bb2fc00229a9a, 0xd7f949d9bb56bcee36039228fad854ed1304e5b5e0a9001186328e68a505ca3e5453007dfdbca1dda775b6c0d7f949da80e7053e4bf0a9c3a2a40031979316dfa461594f84df0d13ac6140fbca7f719425c391c10e059440, 0x8ca39a0bc527ec07de53fb28f9ec7f2a7ea851c0025128f17092b587865fa11bf03d50a0a38008bc5d4f417e00115dd9bc21a3195e18321cca4cd61941ca381f1bc827d18a1c6d4e1013e201efe57c2ca9b075c75dca3800, 0x8a00c9653afcc9b6dd66b4358c09d16cfd0ce4badf776e3a6e8737f70c51c5b3e18790d0d23a025454d88be7346804ade469f810c6d4a3c10028218002544a0f412a00199f06bb53d00012912a2540012922934800329461, 0x1cf4454b956d490773b9808797f633acdb6b27906e9d0dd6fbbe7ca1dab76f04300116dfa3197a3aff2be95d282a5b53958c207de53fb20f194734178a4ac615e5276ad78073f61a275825c391c10e02793ee107bf85a33, 0x347ad0ef9ac604e8b67e86725d6fbbb71d37439bfb8628e2d9f093087ef9ebc93000094898130000074d19a3000122851a3001b9dcc36acbfb19d66db593c8374e86eb7ddf3e50ed5bb7854800d7f95f4ae94857949dab5e, 0xd08dc50b800d4edf3ade75d27ba8a3800632fd22dc6103efede54651a275825c391c10e0590e682f149fb04f2a8340218ba8387675fe57d2ba5215e5276ad78073d127dc20f7f0b594ac483b956d490454bafcc9b6dcb3ac, 0x3b3b75d9bd1467140192ca7053e7548b68790d0c295340268e4d8c00220fac32643c4c8b1464d550788004254c899000048b3699000652766ee120eb63048a400657d2ba53756526bcebdd9e9d28eeb920ecdd24e8dbb6c4, 0x8b64c021ebfcaf949dab5e01d186328e627dc20f7f0b75f991cb65c42fb7914eae3c4b38f100026003b5fe5276ad79d7e6472d9710bede8c31947345282ea636001f7f6f28689d60970e470438164fd8279541a010c5d41c, 0x268001fa45b792c6630c651cc4fb841efe1607de53fb1a275825c391c10721c0b282f149fb04f2a8341379cd372c4a876aeeef9f3426aadd24c9d1f20a8995026298550001dd9322640000ea014020002450d4020018cbf4, 0xa8810c003678f0b08003197e916e3081f794fee328d13ac12e1c8e08388387313ee107bf85c3816505e293f609e5506826fca4ed4192ca53057e7c8b67c24d24d95337c08c3615f000740118230015858002304600129134, 0x1a275825c391c10e0590e682f149fb04f2a83409f7083dfc2e0e032595aff29657d2b0af4a043dba7645d130d80e48f165572db47686642366c1891b9402eb0e6a6f41d9f9b9aa86fba75d715f93a1c4364a95849f9f0934, 0xdbce0a7c9307539576339c74a89369ed2cfd42e4f388246dd02d6a8cee3d03f1342600021647d268001d9e5276ad79a466474bb6763130001a7016382d63acf3e383cc81b0003197e916de4bb56bc039e8c6103ef29fdc65, 0xd5caa00066f59eaa00073ad32788003c9632298615c22be0021651b2680000d80e0861b1d9e527511840fbfb795194689d60970e47043816439a0bc527ec13caa0d0175070ecedd76ad79dc233064b2b602ebca9a75cca98, 0x6146cb2aec6cbea627cd0016cf85121df39054cdf293a172789a04230288c1186e8cc598afe503c5b0d5432018793021000632fd22dc6103ef29fdc651a275825c391c10e0590e682f149fb04f2a83409f7083dfc2d672a8, 0x7a21b1d9e52260e4021664da0e71d2e55d69b642100063316dfa3d1260e4366c6103ef29fd9078ca39a0bc5256206c070430d8ea1d98d13ac12e1c8e08702c9fb04f2a83405d41c3b3b75da93ee107bf85a338a00c9653a9, 0x8b6f463081f794fec83c651cd05e292b1086ed5af00e036fd8689d60970e47043809e4fb841efe16b2b5a6d9358c0b326db752e8b4e02cc1ae0f4deb2551acdcc8fe54ee37aa0b67c30fdf3996aea30c0004376ad780701b, 0x1549128119c00065b1ab9bcd6d79ca1960019bb31b9c726d78cb000caaf476d19c7390af292411522a400042086ed5af00e03630c986da75fb9f2939b186001dab5e7a39936dba9759a7016652706e6f598af2600018cbf4, 0xca4905d66c6186001fa45b792c64076647a31840fbca7f641e328e682f14958b5e1a275825c391c10e0593f609e550680cb27dc20f7f0b838e6ccb6e7d02a634a36da01a5743a0ec1bba4ce30ae4013109ddb57832554000, 0x970e47043809f9534e95edbce2234ea80de1fa4cacf001b01d7654824b0800652482ecf2a69dcc2aa0000428c207dfdbca8ca344eb04b8723821c0b21cd05e293f609e550680ba8387676ebb56bc039e88c3caa2a76daa8, 0x7ec13caa0d0dbb070ec8ba01c4815e136426b0975a1ea1636911acf757b173215e8d21bd78ea14112e032eaa706df34e6cf74ab3c001d00ca19400005410820006de711aa1788008c207dfdbca241194734178a4fd8689d6, 0x8702c8734178a4fd8279541a02ea0e1d9dba039e8ed3da44815e136426b0975a1ea1636911acfcb3274ad86f8d284c003197e916c61ec076ad7821842550e67696d37a31840fbca7f7194689d60970e47043816439a0bc52, 0x86ed5af00e03610861ec0550e6509acfcc9b49d4e9c059ad5c1ba2d67acb66ece084001d7ed95d6b3c003b56bc10c210c355003b2aa1373884c0045b632fd061ec076ad7821842550e663081f7f6f2a328d13ac12e1c8e0, 0x5f20034e02ccc2e0f59a13000ed5af3b3759a7016383d584c00000ecc810821bb56bc06de8c618ca39a2941703ef29fdba9d380b35a86c706e8b59eb2d9b985c6ececddb4861ab120e4c1cde9f1502a0006c0550e6461800, 0x82ea600fbfb7943b9dabf61a275825c391c10e027aca7c2e8149981268c440001b08603b320a8caaf476d930ca465909c618ca39a2941753007dfdbca1dc41d58aca706be759ead6c74749a434596c1c003b56bce6dc10af, 0x53400212de58c4000550dcb78d1c003a5d8db15d43abdcec1c0000e15195732042086ed5af01b7a3186328e68a505c0fbca7f6ac483edb261949cd9961dca6109b07d40c467cd1d15fb1b56ba56f9b3c980008c319473452, 0x76ad79cced3584bae3081f7f6f2b691208ca39a294175882a007664084344eb04b8723821c0b27ec13caa0d01964fb841efe16b2877099cb397f4a8d2750eaf4a6c560f41b67928614d1ee6d393989f161c6224ad121e29a, 0x5ef1928ec78ca9a763e9105e32ee45813022000e51e1bb51f4002ad5650d22347800008556aad0011840fbca7f7194689d60970e47043816439a0bc527ec13caa0d01968d14c5c68c800010ab25640018cc5b792fd0986c0, 0x27dc20f7f0b83995363298622e949295842d3e767ac3496c28d9446154d1e9e95e2200018cbf48b6f25dab5e8c207de53fb8ca344eb04b8723821c0b21cd05e293f609e550680cb8804fb841efe16b291e2b20230d395a16, 0x27dc20f7f0b8380c8883a8757b16833a5d9ec28d931177b18d0b51d37892d4c4feb9a2a8880002602a00766408410e308d13acc45126599d4c440045b7e8f258cbb58c3194734178a4fd80fbfb794344eb04b8723821c04f, 0x1a032e2013ee107bf858327c64967ca84587b3eed30a5ff86161800142281e88a1000fd22db197924c3603b56bce6769ac25d71840fbfb795b48900a801d990210438ca344eb04b8723821c0b21cd05e293f609e550680cb, 0x771186328e682f149fb01f7f6f28689d60970e47043809eb2b2a6c6586f861a3a030249d6180085849c9380024f4a3312c576ad7893800632fd22dba58c8ed63081f794fee328d13ac12e1c8e08702c8734178a4fd827954, 0xc65e4930d80ed5af399da6b0975c6103efede56d22411947345282eb10070a8cab990213b87a2344eb04b8723821c0b27ec13caa0d0594a6808910142302322c375747762be1868e81121279d46072c811001191dab5e, 0x76ad7821811db4109ce65559fb67606b4d6ada9cdba5753a0768390022001dab5eca4ecdd786c152aa021000086ed5af00e0364c008e52550ecc360110004c36000ecc810ddab5e036e6769ed2023a7016383d67ac9c2811, 0xca078b61aebd2b0af3e6c0d28ac4839967263b94c6e7da2e637f6e8dd2013bbd0edbdab48b2baa30010003b37a2ec76ce62d00badaeb78d81a5f4c36a150001d9bb8db4e7331680caad75bc6d9d31b0dae0430000380dbd1, 0x8a505c0fbca7f6b29b51967263b94c6e7d19b45cc36edfdba374eebeb7d4d6d8c0cf9d07a2745e8fd23a56ded5b4745b3e12a66fab6910000eecc50c0000f440d80e02210daf0a8caae537a3b38c31947345282e07de53fb, 0xbb4458003197e916e329b91cc4fb841efe16345892ca16cf84a99beada49c00662cb0eb74ae7ee55dc9ba728d0bba790723e42458003197e916c023d1036038088436bc2a32ab94de8ece30c653723989f7083dfc2c68b12, 0x767186329b91cc4fb841efe16345896bf03ef29fd9d60970e47043816505e293f609e550680cb8800c9c037dd5dbc35474a22cd71d1f48eb0eb5dbe806bba634b2db18049ddebe3e5629cdf1b550854d7b89daf95017da75, 0x16505e293f609e550680cb8800cb4eea1760e8f3e662d01aab59ee16baddf4c696cfcb6c6012777bcac539be36a54d7b89daf950170a754d776098000632fd22d81b0222a1e880e086d7b2ab94221b01c8ed1da06c0026f4, 0x794fee329d60970e47043816439a0bc527ec13caa0d019710119b746ee55f3f09dbad74135957000c65fa45b7a206c07011086d785465572844360391da1b4630c653723989f7083dfc2c68b1203ef29fd9d60970e470438, 0x7666e49f7083dfc2c68b123ac12e1c8e08702c9fb04f2a8340192ca6dcb6c6012777a4950b11a37c6d55ed678f6b8415e592afa0249ac875a1402cd3993bb70c5130000704941d8a7c6280001e0b2164004611a20c9f181f, 0x81118cb91b55913fabdd3adb89bf1d98a3c4cb18e9ff4464c00001d2ae78800048a2255c003f4632f262d916221a873e6b3036044543d101c10daf655729b01c8ed1da1a75d1eaa2606c230c651cd14a0babf03ef29fd91b, 0xcf9a740d811150f44070436bd955ca6c0723b47681b08c31947345282eafc0fbca7f646c021b927dc20f7f0b1a2c48eb04b8723821c0b27ec13caa0d0881072280322619ef45eea1eea81bbb6bcb3a03ad3ad77a494ac72b, 0x4d6000688b68cbb85bbb5d59ba60938c0260003286d9cabc532be5932c458003d1036038088436bc2a32ab94de844360391da3b40d8116d3a4c0dab746efa5888000d01a15d6ee9e55c93941b5000fd18cbc98b64408b6a1, 0x8702c9fb04f2a834065c408380c96551d16cf861a1733f254cdf1815655936ec8d0344c3406887609af40ed1722a23601076db40346a0e098806edf1e0080018cc6103ef29654348ca39a290d13ac479601b0a428908950b, 0xcaae5088694d27a57ad916cf801356edecf1ac9b7676700dfb68804000fd22dbc9633186328e68a505c07110d29a548b29803efede50eed7f963498047a206c088436bc2a32ab947666e49f7083dfc2c68b123ac12e1c8e0, 0x19572e3a27378d5cc68d6d5a1b4c3712200035f80e0360134e02cd6bb672ab9c6bce500d043cd63b1d36d0746131c6b7dd50010006b1d679f026000cc3c0b59e7c0860032fe61e05ab73e01a0000440701b7a210daf0a8, 0xe16345719d60970e47043816505e293f609e550680cb8800c9def2b81118cd0cf6ae227d6ad42ba0994d0800d7fad74e653cc8f4730b8dcdce2b406e16ba440cb130ca84400066ecc8e50cb35ed80b09cced297ce1754130, 0x22010886b1cc9acdbe70cd2ba533769c71d186329941cc4fb841efe1634571eb57a2b29cd996c6ad7b2aecf39ee9cd6302d366845b3e12a66fabb1a1000fd22dbc9632dab3cc6103ef29fd907d63197599941cc4fb841ef, 0x2b049163d27510001650d116cf84a99beaec9ac006bf0360b00701100844358e64d66df329c618ca39a2941703ef29fde6ee19a574a1a1d81971ca35e770e67406d26ba481626791eea82981a1000c65fa45bd7e06c1600e, 0x53007dfdbca1dc481625215340018cbf48b7186328e68a505cd0a9803efede50eed7e06c1600e022010886b1cc9acdbe69c71c6509f7083dfc2c68ae3d6b94ceb04b8739e5aee80d0aee1af394caa6b18137174fa4935925, 0x467141c8ecf236afdb5a9ada6a3d5953a224b023d837028b0d590006cf1d96180084b7b560000632f26308d13ac07de53fb8ca12e1c8e08702ca201d21cd05e293f64660ca90d9d8f21463e4d4138ac8004618ca39a29417, 0x116dfa3190371840fbca7f7194689d60970e4704381651035fe530643989f7083dfc2c1600e022010886b1d66b8cca69c71dad7321a1511bc9dc35e729954d630274e9adf1a5ddd5a4db8e8fd2f14a0ba981dcdf366bf6, 0xd7e0440dbd18c207de53fb8ca344eb04b8723821c0b21cd05e293f609e5506844027dc20f7f0b83994f4e02cd6a44358eb35c6651c71a11dca61446eade5a4ddc35e729954d63026e2e9f47a6b24a56395ab2c91b020d9a1, 0xcab186328d13ac12e1c81f7944955f0e682f149fb3fb1c10e02783277a5c89f7083dfc2cac3b302206d19c501dca623d915c2ab1f69badd68e886d56306f1e6cea6b6f0dc742915001a4b47eea4d60018cbf48b603802664, 0x8702c8734178a4fd8279541a11009f7083dfc2d19832594f8c92f2b3a50215f115cdd970922b120fb6ecfbad51ee475a537893a6cd630214c78013387d4177a5b8530cd1e6658990a60022dbf463268407004cc8ee1af394]
private def c_0_3 : List Nat := [0x45c000245a845c0018cc5b7e83445b1538ca75825aca8783989f7083dfc2c5c8d258245494159b4c74800367c864540025245c198003f463316de480e009991dc35e729954d0ebf036f463081f794fee328d13ac12e1c8e0, 0x6364540046103ef29fdc651a275825c391c10e0590e682f149fb04f2a83420e032dba765e028f000fd0688b62a7194eb04b5950f16095b51e4548a8007e8344eb1596548b9441f251e00212a88510000245af51000212a2e, 0x8c319407004cc8ee1af394caa685650537c26c4688b6612ecc0dbd103ef29fd9d60970e47043816439a0bc527ec13caa0d08388ce2866ecb841f6de3575a19b5a3a2e19a574a36ad0cdc74c1d222a765479a308c7f117288, 0x970f1d98110370e470438164fd8279541a04fb841efe1707119c500640dcaf2c18de7654781457811864912a0274b49e85dd4b3370b78d3192d8e9d200116e328d13ac12e1c81f794fee283713fea218eb1ed30748003f4, 0x8b7185653e103ef29fdc651a275825c391c10e0590e682f149fb04f2a83420e12a3b2b04950007e916d8c80e009991dc35e729954d0badd68e8a308d13ac14c334651cd14a0b91553007dfdbca1dcb29f09b137c2d984953, 0x8c207de52ca770d79ca6550a70d386915255b6f69ed2d80a6975b9123ce8b67853000fd18cc6103efede51151dd19407004cc8ee1af394caa685650537c26c4688b661275825c3c766eb4336b4744748952bcb4d4e895000, 0x3a40018cbf48b6344eb2ca7c2f9c5b43fcc8e51af4651cc4fb841efe1607de53fbcdc65891ec0cb2e674ae942555b2789e71d0af0d88008b6fd18c9362daaf1170d22540034be98dd4da9bbe5422a000d0bb301c013323d1, 0xcc8e51af680cc4d75e8c651cc4fb841efe1607de53fb1a2759650b67c27e4a9adf31c6c4776f23a4e676039bd02e4366b0a365b98d8800632fd22d8d13acb29f0be716d0fe328e627dc20f7f0b03ef2b699235784d8f3d6c, 0x3631947345282ea628ef5bd9adf356b66ee5a57286ded546c86893ee107bf85b0a3ac12e1c8e08702ca200327c7b19420c05b67492ebf609e8ce282bca743248922eacf1ec1b95e35204e4022d001179169d2000c65fa45b, 0x1c10e02793ee107bf85d3adb84487eac056457a2c2be000075592b20001228aab20000147e8fd00116dfa31902214f406e101c013321a17a206f3135d22ade32ab946bce676039b32dbcb40b90d0fa5a3081f7f6f28773b3, 0xd02e4366b7cdc3a1c773b353147756b66ee5a572841c2a8341169d9dbdac8fb2be3644fb841efe16c2b641074671401b95e5834f4551f60011983706f8eeb04003f4792c662dc618ca39a0bc527ec07dfdbca1a275825c39, 0xad08b4ec9f68c4d25a2a893ae394003f48b6c65e480e00868408853d00f440de626ba455bc6558c319468832362ef4d101f794feceb04b8723821c0b2880f8d2e8e682f149fb04fe56bdf323946bce6760196de5a5badb9b, 0x3ac12e1c8e08702ca200110a79881900e008f44d0e806ba455bc655362f8d2ebbd8c639a0bc527ec13f95c081cb991ca35e7665506813ee107bf85c1c8a0e64e96c073665877298de54774b681d8cb6c60390509b35851b2, 0x8ca39a0bc527ec07dfdbca3ac12e1c8e087013cde1257c6ecc591541a032d4c47ba3a90b4eee2bb4bc53a013906b0c281f60005d44f09e0005d47b0f60005d4750ea0005d47d0fa000c65fa45b79206e3081f794fee328d1, 0x9990d0bb30a798b4035d22ade32ab946bc6c5debe324bcae04463344975512f71cbb6f69ed2d806f0902c45d685a980fa1d43d84f6965b6302b61e75fe0b55e1d93ed97ee365957a2851e128a0f160020008c2344193bd, 0xc65fa45b8ca3989f7083dfc2c68bb875d98b4066e6bac48dcd6c13c001e8e5fca9c3b6d853000fd18cbc98b60440701b7a31840fbca7f7194689d60970e47043816439a0bc527ec13caa0d01971009f7083dfc2e0e032, 0x1cc4fb841efe163456df5b00995f4ae94ca4ecc0880e03607de53fb3ac12e1c8e08702ca204178a4fd82783252474de672b81118cdf15313cd79d366b1ca6d987d6a6e194c1635dcfce92f5eacda59f075000728e9f290e5, 0x87e279af3a6cd7b9c72f0d343b4af5920589b3e9cb0a3642b317d3f3ce8dce289da0a300003197e916c689d616d0fdd9c651cc4fb841efe16c48dce7c24f5b370b73d01ab1cf02c342002163d01ec0018cbf48b7186328c0, 0x1964fb841efe17072f5920589b3e9cb0a1598bcf382deaea3ee68ea000c65fa45b00995f4ae94ca40440701b8c3194734178a4fd80fbfb794344eb04b8723821c04f27dc20f7f0b8380cbadadb1803a9f18f68b42d8b9be7, 0x3acb29f0be716c300026520220380db5e74d9ac728eada4b27906e9007a14d0adf3420018cbf48b6d7a3081f794b2a1a00ecd7c3402657d2ba53738d13ac2da1f8328ca39a0bc527ecfec25c391c10e027973ca42c8aa0d0, 0x45a00337a943ec001b835dca66f00067ed2ce91ae6c536200060004ca4044074618cab29f09a131da0342bb8dd2d79d366b1ca3a964f20342002308d13acb29f0be716d0fc026520220380d9a177027b402df342002308d1, 0x36f45af3a6cd7b9c729b661e6c4de680248b1f0a9f646e6316ed6a1800018cbf48b7186328e627dc20f7f0b1a2560eb04b87207de512500995f4ae947a314a0bbfb06449163d31c2a3c40547945a1c437ed246e001b3c75, 0x970e62901f794fecd09252b0301dc3aecc5a03376e16e0a89aee9c059a40260f771a4015552a1800023081f794fee328d13ac12e1c8e08702ca200e682f149fb04f343caca983277a6f8928c000995f4ae94ca4ecc0880e, 0x8b6045dc680cc401120e5201c06e3081f794fee328d13ac12e1c8e08702c8734178a4fd8279541a0b295f8a7868464fcac6a16878ffa1cb22630003197e916c02657d2ba53293b30220380dc618ca3989f7083dfc2c689d6, 0xca4eb80d81177198b4035dd20d7362bb3d891840fbca7f63dc074651a275825c391c10e0594401cd05e293f609e4fb841efe160c9653e12e6464fcbe731aa0e85cf13c24c4ff8fdbbc684d880003a684d080009143cd0800, 0x62475825c391c10e0593f609e5506841c3b2629dfedc4934150e00063316de4bf48ca3989f7083dfc2c689d60970e40fbcaa1636c530c2447779901bc1b6002129bc378000245b4378001fa3198b6f27ad804cafa574a3d1, 0x767b1230c651cd14a0baa003ef29fd8f7cfc6e4070d13ac12e1c8e08702ca203f609e0cbade7c319b20d8bbd7c687cd7a5d9d436cf821c1b6001fa45b792c674ae948c31947345282ea800fbca7f63dcdc93ee107bf858d1, 0x23244888d049cc53ca78000a7a51e8edb6d5a60c61af6bcee3316806ba630003d1d28da9d36e7730b27906e9d9fa19d26b4d8bbbcd7800dc0ebf35b5e1ca6300045b00995f4ae947a3949d701b022ee3316806bba41ae6c5, 0x7f63dd20c651a275825c391c10e0594401cd05e293f609e4fb841efe16b28a7d0b39687cf093116cf869e43f7ce6356689e29e0018c81b6ba0132946103ef29fdc651a275825c391c10e0590e682f149fb04f2a834065c1c, 0xcc5a01aee906b9b15d9ec4cfd1840fbca7f7194689d60970e4704381651022814f9d456ce5a1a43d188d894f000565a2da03620018cbf48b60132be95d28f472900e0a6eb80d81177198b4035dd20d7362bb3d891840fbca, 0x1a275825c391c10e0590e682f149fb04f2a83422013ee107bf8583229e9751a3e31ed1685b173232f9cc6abb87ea0e8589e3c24c5662d5c228f0a554313c0001094a2940022dbf400995f4ae947a39480705375c06c08bb8, 0xd00e9b70b5dd219fb930dbd09ba77409e3e23d84f0008b71840fbca7f7194689d60970e4704388387089421c1ec0018cbf48b60132be95d28f472900e0a6eb80d81177198b4035dd20d7362bb3d88300c646103ef29fdc65, 0x1c14daf3a6dcfbd1e8c618ca3989f7083dfc2e2941703ef29fd8d16b83dd50375d8ae9367f2add3ca3741205883aa989581b600230c65372038026520a63032be95d280440d81f794fec689d60970e47041c770eb920e62, 0x749ad362eef13c0018cbf48b6038026520a6d79d366b8c3194dc8e627dc20f7f0b1a2c4b2be95d2807de53fb3ac12e1c8e08702ca204178a4fd827832bd63ab67bbde5702231b0a3655ec7b000632fd22d804cafa574a652, 0x13d9b86ded297da45d7120589b15b9b5e74c3a8ac6150147da3cd310de3c51689e0019bb323ae74ed786d80001c0132905313db65d7eb46bce91d33a7da22780000e00994829e57d2ba504f35e74c36c7b2c9e41ba767e86, 0x1964fb841efe1714165664cdc36f694be75c481626c4d8ad79d23a6d9f9f9853476e77369ca7ce1b18a1a531694d30fb6371800018cbf48b6038026520a795f4ae947a3186328e627dc20f7f0b8a505c0fbca7f6344190c0, 0x794feceb04b8723821c0b282f149fb04f2a834065aca770eb920e62d0173daee905414c163249868b24538a700116dfa319792038026520a795f4ae947671840fbca7f7194689d60970e47043816439a0bc527ec13caa0d0, 0x7a2e9b358ea7497af936b4d8bba1ae6e9d0dbbc750008b6fd1e4b198ca3989f7083dfc2c68b121bc6e40fecfcfcc28d93472751fa7f1781d40018cbf48b7186328e627dc20f7f0b1a2c4807004ca414f2be95d280440d81f, 0x6b85ce31249d2da6092959654b6d50e0c1800032ff0e14e0022dbf4792c6402657d2ba532900e037186328e627dc20f7f0b03ef29fd8d13ac12e1c8e087014c4f0b9132348740c062437853b5e74c3ab35ba713c00029e94, 0x714130750008b6c65e4bf400995c6946103efede54651a275825c391c10e04c8e627dc20f7f0b17203b290a7625a574a011036f44594178a4fd8279541a032e2003274cd79dc3ae758ebf31680b9fad0d86c56baa39406c8, 0xdde5280045b7e8f258ce95d29b9e328e627dc20f7f0b17207dfdbca1a275825c391c10e04cb121a4378dcbb37a2d71b5375d8bb01d26cfdd2c28d9347275c823f6c81ece6b7ae9c059acdc514a000eecbb0f6000e7b4e02c, 0x3ac12e1c8e0870265890d21bda574a0e837227b293b30220380dc5282eb2b35ee71cb97d208eacc5a0370b5d294b12f5ecfd14c28d9347274a823f52c2f3c35f0d31274003316806bba574a14ad91c8345696dd2e935a6c5, 0x1a04fb841efe17070902c47577af626cfd14c287baa0274563869193f388a859db43d414a500003ef2965434a624e80000e0099485389e1804e920b5e1800022dbf4792c64026578c31947313ee107bf858b903efede50d1, 0x1a2c4b2be95d28ecc0881b7a39af73a411d4d7b316801cbb85ae94ad91c8374ecf749ad362b5cddfa5860000632fd22d804482d7b2be95d29b9f293b301c06e3081f794fee328d13ac12e1c8e08702c8734178a4fd827954, 0x294d79d30e5cbe53c003ae75997f2a6b4720e8b6694a00027802657d2ba53293b30220380dbd114e301d335e770eb1d7e62d01b15aeb5cd2da63adb70cf80b3560c0000c65fa45b1800380265214f186328e627dc20f7f0b, 0xa4d0fdf3c1a31a4a86e623c7e0902349508c000e8024048001e8b98d81b1dcd6a1058df3599cb001ba790634d91a701638ad63acdbe1b9001ad362bab2edba790634d91a701638ad59ac5be1b1001a51e8b5cddfa18bb000, 0x1819933714fcafa574a3b302206e3081f794fee328d13ac12e1c8e08702c8734178a4fd8279541a04fb841efe168ce280325943972fbae362e9367b0a372481623ab39798b406e16bba287baa0274b2cac0b8e1a2d9f09f9, 0x75db81af66b74e278003b37a214f8766474e6e5af3b875852b31680d69a19aeb71d3027800004cafa574a6520220380dbd113c303370466bcee1d73accc5a032fe54d68d75b5696d30dc4230008b6fd18cbd101c0132909e, 0x6bce91d3ed1254001e8b98170ecf326db74e6e5af686770eb331680d68d75b8e98180001c86e0d9b9936dba274fad1af3ac17000002657d2ba532901101c06de8846cab971b509e08c0004f663cddb804f0007a2e604f0db, 0x1a5375662d00d774b698ee4dc1b302ccf263400694dd44a89d66474ed79dc662d01b85ae94ad2da61d7371da7ad1d612a001a534eeb66cce8b42772294003876d975fad1af3a474ce9f6893a000f445c6e7181b65d7eb4, 0x164fd8279541a04fb841efe17070192ca73bb01cd6d2240b12f5e1516d0d0b995287fc378f11e1598bf679e705a6cbababc51f4f49422d001a53751f0ca6dc34c6926d8e776021c001a537535dd2da63b93706cc0b33c9f0, 0x8c0389565531aee1af46103efede50ee8ca39a0bc527ec344eb04b8723821c04f2a44791b8007e8c662d804ca4ecf2980ecc806c08e57d2a1189565531aee1af4618ca39a2941753007dfdbca1dda50689d60970e470438, 0x8ca3989f7083dfc2c68958a348dc003197e916c076640360440265276795f4a846255954c6c618ca39a2941753007dfdbca1dda51e893ee107bf858d1ca68b773ed3735b015890746e5628d22d00006c08804ca4ecf2be95, 0x8c0389565531aee1af694dd5186328e68a505d4c01f7f6f287742b7a2344eb04b8723820e450595b9f69ba6e21b1b66dd46cdc7fb96c0d2cac483b7346f0f0fc866a00af0fe53a4848b98e90700114ed6a42000c65fa45b, 0x3f20c8b98ee27dc20f7f0b6146c8dc920534af0561e74fd510d9000d28ecf42f726cda75d3242d9ee912e800d8c6c521000770d7b4a3b37a2e75cc6b5373b3742b90ddfb3f62ba446e001fa31945a06c08804ca4ecf2be95, 0x53007dfdbca1dc4fb841efe163473221c45a41d1ba5d3726c8ac64820e0018cbf48b6f240d811009949d9e57d2a1180712acaa635dc35ecc91840fbca5950d3869078ca39a0bc527ecfec689d60970e47043809ef84dea2d, 0x1ceb9d8110000380700001c0380000e023cf007000e75cb808800e75cb40700003603808804ca595dd9e9508c4ab2a98d20ee78160430080018cbf48b606c08804ca4ecf2be9508c0389565531aee1af4618ca39a29417, 0x34a63ccbcf537a001dd99732e001dd98f31e001dd9a534a0039d1a933264e7a9b2000014cc999000eeccc999001ce90d20641b44c8380000a40c81800e3adf1c268208c000ad3320360039d3a271edf34f0110000380880e, 0x53400024516534001dd9642c8000ad33f5280017fafaa88a3c003ed3aa25b3e0117b89b22613e45af07841efe1632541d7d326a2547000e746a4ccd515120039d2fa5d0b82eba8300063d0e22d001ce8d2997aa28700073a, 0x6bd7adc8e5255400360d9d57121ec180f54b1c83ced000caab78bb86bd7adc8e5200c00360b07724a8b29aaa001b074f3926cba71510003a01e43c800424c98fddab3f600398eb9542001dd9672ce00002a124240000ea9a, 0xe5ea393e282394a3ee02942c8cd54d57aa82848b392e5427ef498063f96ad5db27bcd6811b1c284c76705608570a380002146c8d80015a63eaec00006b0aaab6801556921ec187e01f1c8030003a00540a800d82aab78bb8, 0x57779ad0236385098ece0ac0f675574875540af682be0000767eabd000d65ee44c782fb4ea89627dc20f7f0b0223279d1121fa40cdee7c3655f5702e820fb729d6f7831beb7e3dbdff065f8bf582e9b00dee9e1f9902300e, 0x57cb19415c151c000ad34b58c001aca774daf72263c138fce9f69d512c4fb841efe16be9746f7831beb7e3dbdff065f8bf501dcbd4d2a13944c50f5c157ad10b22bed2698161df057c000ad32d586001acbdc82e802d5b2b, 0x2d48b68ba7338e9b50f5c3b60b356e80000ace96680000a9cd3980014c368615c15900017fae2b82af8003597b9131e0bed3aa2589f7083dfc2d3601b023ba73e70fcc811b9d53a2243f481edc20e324d91bdafab81472fa, 0x41170ed82cd6140039d2be0224d8b6993364a245f0fb4e671d36dc1a2e7857d206b876c19ab0a001ce95f011218b20eeae05bac249b16d32745d449cc43483539db0b86cd56e800afab8462b090000767fae10000479d132, 0x23ce916b0f612bfd712edbaec44000055dabb400193512c3c003597b9131e0bed3aa2589f7083dfc2f9d2c6504b75850005bac296e80061435c505f86140039d2be022c29849322d48b4dea7338e9b45f0fbb8345cf0afa, 0x65579ad02364b070aa6c263b20b704e0790f1c00a810287b4238aaa0a8d70c1aaed2d12e078e83091a761312562e633859463650c0066f3f0c6c001772f103d89000cde5dcbb80003c1502a0002b40ec1d80003c0ec1d800, 0x2ce369a23114e671c5026d4eeaf54d2a1332590cb9e1434c2570ae25da3ec62d4225c50f49a605877c0a18006b2f72263c17da7544b0da534878b3abd2b24fb841efe17bde0c6fadf8f6f7fc197e2fd60ba00b56cac1dabb, 0x63c00130011e744d8b69b217c3eee05175d081ae1db0688c74002e25db701300006b2f72263c17da7544b1c71409dd4d1830019f00db594d8a39853dc898f05f69d512c4fb841efe1604732361dd3c3c2373a01dcbd6e959, 0x3646f6a22e24c15054a2cd3f64b95eaa1d2659c037326b87f39a696b56aeef3258a9a61e07988d77cd80300061460dacbdc898f05f69d512c4fb841efe160479d29a5289818eb092645a8de8be1f77028bae841170ed8159, 0x424566d8006001ce89b16da2f70d06b44b607ec0067c036d653628e614fb4ea896e7450c533dc898f04e51834f8a009f7083dfc2f7bc18df5bf1edeff832fc5fac17023ba787e6408c03b97b1e3bc8350912fa2e3ec628dc, 0x3bca395ecf52b23eed8517410c280033559aa395e80084b819470003944c4f0d422860033e011e74fb40d9d512cd65ee26c8984f9e0f083dfc2d4730a286a013e0a639460c030d717e405305c03bab80fdae12645aa8bdc3, 0x3595454027c57ac28000e6064f5f8cbc6e2d055efb18e74b21305c017e7797429a358c0aa12804f95118eb1d0000c9ebaf217e7794d29a001194730d1064f5f8cbc6e2d055efb18e74b200893234a5a8cba2da82a013e0bf, 0xc06c7749b1e5b2c7f2531d000a879935ce69a59966bbe6cc7c00664d82aab65ed0da3bb75e3eaca4ecf7cb9a72bbc58f0005b6cab2531d000eeccf19e001194730d1064f5f8cbc6e2d055efb18e74b2008b0a63a592a0a9a, 0x5daa6950b1f21815349b265b79282a000cc8c787a0269df1a8bd0548ff1984c854001ce8b3c65358344193d733c4bcb231f65400212b1f63e000245b663e000689d68ca12e1681f7f71439d00ee5f546a119e2c8bfd812a1, 0x4f8a382a00000c344eb4650970b61c81f7f6380730327afc65e371682af7d8c44cdef0637d6fc7b7bfe0cbf17ebc1382c381643433e1945c7ce8a1b0a1accbd98811dd3c3c2300ee5e87144a8363a6b0b3b2aa82bc85f9de, 0x2879f0088544e671c5026d57ab6d4716d662566d820641145c7d8c5614b20de854001ceaa228f5db931850001b8d1197db040c8228badb00001a328e61a20c9ebf1978c6533e011e74f7f8b31882ab8ca1b0a662cbc2a280, 0xdd3c3f9d167688c758e800e75154891031fa6c8ded3a8ca398688327afc65e371682a32408ee9e1e75825c2d87207dfd8e08702c15ea8e51f511a232fc98ba058000e7401a329941a20c9ebc557bec607371978dc5a0aae3, 0x6540000db3165ec7d9300084ac7d8f8000916e58f800e740c9ebbdf63050efc5c12c8c0aa0a9a534000689d68ca12e16c3903efec70438165070730327afc65e3455e2d055efb18899bde0c6fadf8f6f7fc197e3c13828d0, 0x51e404deb1d0000479d0dc53545d0f2125b6a6800011e7486906adb534000030d18ca398193d7e32f1a2af1682ab8defb1832811b3e011e7450c2a53a2243f4819071609f136a8363aa6993208424ca82a000e7444881d13, 0x13e430808c55da6f6beb26001ceb6cf14d3c1500067c023ce8030d18ca0c8733d7e32f1a2abdfe2cc620aae30a89a84f9c64d0af45829a51c5b59895963b6c10f21aa2e430809bd18ac2803000023ce8ef20d4259328b8c2, 0x664001fa2cde7456598bed3aa25a9d16d6b2f72263c127dc20f7f0b0224307d90118a6f5853095009a95f332000821095b065a001fa2cde7456598bed3aa25a9d16d6b2f72263c127dc20f7f0b0227290f1e1434b768be4c, 0x7e8d65ee44c7828350313e7da7544b7083dfc2c0373a1aea534f33258ca084f8d65bab740001d664cc800048a28cc8003f46b2f72263c17da7544b011e745b69d3312b2b359332d664b868b93264c001f69d512cd6455332, 0x6940039d2ff5db709a48004d49cea0b450000767db3f000fd1f69d512cb186d2b2674001fa3597b9131e09327da04570993333ce8d4a0d40c868e613e3aa25b841efe16794035b058c368c1d78564bfc4f9fbaa2a00fd800, 0x6b2f72263c1264fb408ae13266679d1a93984f8ea896e107bf859e564ca68fd8d669429861542ae09a976dc33ca001fa73a00cd65ee44c7828690333a326664d49cc27cfb4ea896e107bf859e520ecfc500bf504d15a4dc3, 0x7fe5c09e8002b50b0678cf00037cf6a3285b01dfbc3d27b0161da926b00d4678002b50b02684d00037c67c033da8c9e3c3a16302e2fbf789ef622184d3d6134003597b9131e0bed3aa25b9d2dd3ca4307d90120e794003f4, 0x818f8a21b597b9090fda24627ae3666d3d7e47b2935e758b7400252e027ec003f4785031f14436b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf54016ad95abbbcd680e10cf86f091491d387ef321b427, 0x3dfc2f7bc18df5bf1edeff832fc5faa5409a4f49e8007e9a7b26682cc8d65ee44c7824f9f69d512dc20f7f0bdef0637d6fc7b7bfe0cbf17eb05c9ef31d8baa96e8cf4b48eaf35c4b04aed6629dc164f40002153aa74003c2, 0x84509cbe154696d31e725c740a740009a1379c1d00006cf38da60006cf519a5800cde5f0be0008bcd29a500003af99a50002eaf556e8006b2f720ba5a47579ae2582576b314ee0b53a001fa3597b9131e093e7da7544b708, 0x7ea03b97e4c2ceb1b4f5784eeda497260d26ce9351caa864bc9ec3a522fc14ea00b56cad5dc36bcd680e113d000fb5acbdc874f75e145c1c40cd48c427a6fc04b9d5af1a7a0bec5d54a761b2dd7ed175199bf85a0c1a521f, 0x656001acbdc898f079d29d56544d9d28238f7094e8007e8d65ee44c782fb4eaf3a3944c67ad7825eb19995c24eea74003bb2c658c003f46b2f72263c127cfb4ea896e107bf85aede74bff41664def0637d6fc7b7bfe0cbf1, 0x69503620c2776f610a614de63adf99f36e6af400023d291b05db8007e895019bc28b8d62212516b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf582ef922eadd12acaef32bbb577c0e28950007084cd09, 0x76f610a614de63adf99f36e6aedc003f46b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf57ee33e25b2bbccaeed5df038af54003597b905df69d5784fc22e3dd4a8d60710338842561b2dd7ed17519830, 0x2911cf270791046b75c652d7ef400002103c0480900029890362a40000fd39d3597b9131e093e7da7544b7083dfc2ca1c1778403b97ac6505c1ae1542d269cce3a77ae8f42063e2887085eaef8848fee25c3f1c303620c27, 0xd7fae03d0007e9a0b323597b9131e093e7da7544b7083dfc2f7bc18df5bf1edeff832fc5fac177850321d04d842f55f102ddf109221c877f712c2743f3f654e220e181b10613b13799b308f35e771bc444ed048183c09149, 0x154c9808ee9e1fa0b324177840189e96353a718a1bb7d3d5e0c1b692cf75ea0e935004bde82517e0f4e2e3dd4a825416b581c50da43c285bafda2e81c466f341834a81b10613a40c1e048a49488e79383d08135db4329079, 0x7eb05f60ea42f8516a45834b0050a65f0a9b1cb9983b2581979acade6c18b9bed0e70255d9ba4d70d79c93b8de225400652e72254001d00c4188003f46b2f72263c127cfb4ea896e107bf85aede74bfc860fb2026f4d90dc, 0x385534c4161e6d0d7536514b64f4003f46b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf512bcc4fe187b575355da58bcc254003f4d3cd65ee44c7824f9f69d512dc20f7f0bdef0637d6fc7b7bfe0cbf1, 0x8e1823048e8028056396d001a14a3a0100da8cc17bf67f819c1fe2a01a000e80670ce000e802f05e001fa6936b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf5e63cc9ae1fce69a5ad5abb64f79ad0258, 0x4d471ea193112b12e07c0b05b21c9eec1d48036d5df03e2962d05c40202ea3700d000568080100000781c010000fd3416646b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf582e0ed5dde6b408d8f89d9, 0x1ce97d2e8ae00e0003f43cac9808ee9e1fa0b323597b9131e093e7da7544b7083dfc2f7bc18df5bf1edeff832fc5fa806e7403b97d172183ec808c5154370d91bd612bfd7687a5285934f57458ca0b8316325d70749b32, 0xd65ee44c782fb4eaa823955e15912e07e001fa3597b9131e093e7da7544b7083dfc2f9d27c4da9a141838000fd1933597b9131e093e7da7544b7083dfc2c08f3a01a4d8f3a7e612694b518f32e0e2e1a7c4da9a10e00d, 0x3aa25b841efe17bde0c6fadf8f6f7fc197e2fd60bdabbe076d00145c1982f552a529000010a3928a001fa3597b9131e0a942c8ccaa19c7286001fa73a6b2f72263c127cfb4ea896e107bf85afa00ca0ea11c74ee4b99907a, 0xdef0637d6fc7b7bfe0cbf17eb12e0594857779ad01c22c2f10f2c2d290000ba9e53ca0002542e525010f28007e8d65ee44c7824f9f69d512dc20f7f0bdef0637d6fc7b7bfe0cbf17ebbe067961000fd1acbdc898f049f3ed, 0xa90aecbe5abd54800a40007e8fb5acbdc898f049f1d512dc20f7f0bdef0637d6fc7b7bfe0cbf17eafdde1258be15355d960b41c14e17047f6fbe064217c43861243786a74d0e0007e8d65ee44c7824f9f69d512dc20f7f0b, 0x6b2f72263c127dc20f7f0b1926f6be8385d0be883edc64dba787e82cc80181f87a38c50d4e963c98b19a214807e001fa3597b9131e093e7da7544b7083dfc2f7bc18df5bf1edeff832fc5faf3ad3cac9b4a1ed265210e5e6, 0x6548484ac4b81f02c9eea4286aeef325a2c2f10f2c2d0f4001fa3597b9131e093e7da7544b7083dfc2f7bc18df5bf1edeff832fc5fac17b577c0ed945c1982d529430000767c07a000fd008f3a7da7544b00d22440c7e9b2, 0x1a6002d06403b24f4003f47da7554a164ae8254003f4e74d65ee44c7820fc98967022fb4ea89601a448818fd3644fb841efe16324ded7d070ba17d107db8c9b74f0fd059900300ee5f9314a16466ba783d282e0c4bae0e93, 0x5764f6d5df0e0a717823fb7df03210be21c30921bc353a60340066f2b84f4003f46b2f72263c127cfb4ea896e107bf85ef7831beb7e3dbdff065f8bf578512e0593d5776aef81f138b424b08d37e11721b3581a6003378d3, 0xfd008e82cc8d65ee44c7824f9f69d512dc20f7f0bdef0637d6fc7b7bfe0cbf17eaf080373a64c034890fd207b70649b220e6f6beafa5d00e01f9672621e8b1b2f12aa74e320876fa78c1b69a83a4c978d37ee872f3548, 0x1ab897033165e2543d6dc4d4c44698005009f2e18950009cd36dc30f4001fa3597b9131e093e7da7544b7083dfc2c06ae017cb8808f3a2d4cd6bea9a352664c99122073d41f8006b2f72263c17da7544b0a650472959038, 0x7e8d65ee44c7824f9f69d512dc20f7f0b01ab817101145ac3ebe895000fd1acbdc898f049f3ed3aa25b841efe16035702e2023ce99896365e1e84a8d3b869a116a89afa1e8003f4e74d65ee44c7824f9f69d512dc20f7f0b, 0xa2e8799683f000fd1acbdc898f049f3ed3aa25b841efe16035700be5c4044d91bdafa41c003f46b2f72263c10224f9f69d512dc20f7f0b01ab81710954d49a01fdc32db5f4992cde745669d07a17e406e15173c2cb469800, 0x7e0fc00048b640fc003f46b2f72263c127cfb4ea896e107bf85806e740345f1dd0700fce38a04eecc8068007e80fc3d3597b9131e093e7da7544b7083dfc2c06ae05c40479d0954d49a2e196da7456566d7d26434c8390c, 0x1602554d33151c2c000425bf8254003f400c150068d1064f5e2ac651cc4fb841efe17ceb4f302358f7d8c0114e671c5026d57a1e8eea064117785851714ca687d8c53646f5473312b2c283d0007e91559903f1ac1e800425, 0x203510de943000fd0088060a803469abd1a20c9ebc558ca3989f7083dfc2f9d16a688a6b26103192b80d954420e001fa33165ea38698007e80182a73a01a344194557bec613e011500af43d3d78ca3989f7083dfc2cee9c6, 0xfd03d0060a8034688327af156328e627dc20f7f0be75a79813df6300454027c14caf4580d307e254a189f12a001fa0060a8034688327ae84906c558ca3989f7083dfc2cef0111a6af79d10751c5b69d15963b45d712e0, 0x7af155efb188ca3989f7083dfc2f9d1ac60577b8369303ef29fd9d60970e470438023a0b3203f1ae5919954317c3ec4f8fd5daba116b0f5911f8bd4dda8a2641f8007e8344193d78ab1947313ee107bf85f3a3bc4bfb80b0, 0xd3c2c1efb18358c0aef03f1accc85ff7032e664809032c7c1b4981f794feceb04b8723821c0b28391337bc18df5bf1edeff832fc7827051a004741664a84a0d7147e2f539aaf8ba0f4001fa0060a80374f07a12a2c068832, 0x65155efb184d4045342bd13ef5e328e627dc20f7f0b07ebcb9d16a534448819b220ea3c3d0007e80182a00d1a20ca2abdf6300441fb3165e1e93526851c0fc003f400c150068d18ca0c9ebc551cc4fb841efe17ce83d095]
private def c_0_4 : List Nat := [0xb811f86b97a657514838007e80182a00d1a20c9ebc558ca3989f7083dfc2c1faf27bec6008f3a4d427d340d357a1e94716da745644a93216145c8610137a1e80073a43ccb45800051f931712e0a88254003f400c150068d1, 0x20e00212e00286001fa07ae740182a00d1a20ca2abdf630a0139b0f45b195eb8e627dc20f7f0b07e67979770507b713f011d04da74981f794feceb04b8723821c41ccc8564b38da688c7ea1d5143481906aff2c6ac85f0fb, 0x8ca678688327af1547313ee107bf85af203ef29fd9d60970e470438165071efb18899bde0c6fadf8f6f7fc197e3c13828d0cc9ce93f6dc5009cd41f7045ac3c8394366258d978d663ed150d2065c4ac88647e2f539aaf8ba, 0x7af156328e627dc20f7f0b07ebcb9d0fb51c5a94d0952243f4819b212a001fa0060a8034688327ae04469abd161156328e627dc20f7f0b07ebcb9d16da74254995172183ec809bd1f6001fa07a0220182a68207eda74980d, 0x5e407de53fb3ac12e1c8e08702ca0e44cdef0637d6fc7b7bfe0cbf1e09c146866466258d978d6aa35058f9315c47750932a8fc5ea7355f17434c003f400c15006811e74254acb4451c254003f400c1500880d57a34c68832, 0x1549f136a83ee08b5878d3286564b38da68950ea8b1f3c2bfc972125642f87edc08fc35cbd32ba8a018003f40f5ce80305401a344194557bec60838954f89b587a2d7af1947313ee107bf85a8315473008e8207eda74999e, 0xe800440075beb80fc0000d0220340075beba0440000d01a0000680d001cfb9ff5e01a001fa73a0220182a664d0403468c6503f154191d61cc12dfdbca7bef5c9f439631c20701ef8390e38583f6d2bc8cf6930f441c4a9cc, 0x7099d739b80703a3080800cdfcf73ab626fb98f43385dd3c807d8001a7bd5af0d3000df1c4e731a600390767ea1d3c4a8000f42543d00000bd904a80000bd8c3d00000bd801f800023d7c08800022044000110220001f811, 0x1a0441ff61ec41ebb2f66e85d0fa2f46e91d2fa66e901dcbf6cf140a99555089567834ddd673772e25af1016e4d735e6c16dfa71d9e52722e4f688d3001d6f2ab3cce6e25af693d5c3ec80ed0e9aaa88080000a40480800, 0x6ea570006e46f7c033a36529000341664eb7a4ddd7126c0dc1af653770c1f78907001a0b3275bd27abb67385da1d37666d355440739f12e2ed7b39386202003ade936f6dbb3a6527057af78b5e77040400006d5dd6f49f3a, 0x6f1be75fe526df6a761654e62db33917ad97b45c33a66bc57000664d05d6d9e3ba6c19cf8917a6bc5e8003b871398b413926e1b04bd000d05d6f49eae2b8a877731e2b8003ad901ceba0b32693da1d3555107290dbb56e52, 0x2b994db836fd85a9db66ce70b9cb686d3e24e19af15c001a09bdf186f0ddc80ead2b800341664eb7a4d9e3bace6ee78c6ea2b8dc34e3b36f0ddf2910120f95358ecbda2e19c9b5e20e003ade93cc8cf38c6eace6eeb4115c, 0x1d6f57682e1e41cae3ba203949b717a1f7a5ba6b6bd823ec006bfd05d6ddd36ece9a4f576ea6dbb0b2a6a76d6dc9c2e72e63ae3666d3750e1f4017a001d6cae3bad04dd880e75d5add480800d05993adeae6f6d8339f18, 0xcaba7950b3c12aeeb39ef5202ee5af5a96e4d734e6c6d79b05d9b7420f94b48b9902200360e9ecabd6f49948554eeb39ef56deee5af69c766dd32967e73241c0075bd27abb3ae9670bb9f49148775bd5b07156bdbc5dc101, 0xf400008f56db1a4f9d00ee5fcc5ae03f001b600683f01a0001ff5507e0001f83f0000fc1f800ea20ffa003f001d6fa903f001ce80772fdd201b5775b01ba4fa1011e860ffa2f61e8dd8ba407ae97d97a67661a63edd138f, 0xca8ea583ba8d9e34c003b36eba732a39672bb0767b921f600008f56db1a4f7568476ba144ae52766e9ef5ecf74d97f2a6f96de34c00011eadb63423b5d0a0ff49eea01bafc3d6c1723b3dc9e5cca9be5bb895000e51be684, 0x914482400076ad789b1d27c26dcc0ce6290001fa01f794fec689d68ca12e1c8e08380c9eb80ddb1a4cf8a00202af1118e3410c808390700114ed990700117902101000047ab6d8d27ba81f8d36f5a15c18fbca5afdb6e9c, 0x82f0e48d9201dcc637bf081c041e0c1ef8390e37d70b165bf171af27b6d177fc197e3c13828d0197008a40485783d0789d93e87049415c9bb4ee2c1a947944e9f50713e3595f23f1e8000ef12fa7671cae00003a12024000, 0x7ea13483d0b1302e469597b747787a000023d58069d93e87049415cb6041c0004d7a6134003f4ca404766b6b52adbbab00ddb0de742bb5c1ad8772700cf9a4f9d0d15951940fc550647587304b33c651fdbca7bef5e2613e, 0x17234add2e9c8857221dfb2a6a494617a306001b3dcb2f4000ad3532b8001fa011d9b949b5a95eac0376c379d0aed706b61e743d1f6b594eea500d9d57b89b04b44c27d7e1e0ef7e10298e54183dfbeb85efc7b7bfe0cbf1, 0x4d825a2613e1b4f077bf088307bf7d70bdf8981edeff832fc5fa98332e4a0add0b43c86ed02bc2b917090a247e460c0001d9ca65c003f46b2f72263c17da7544b13ee107bf85ef7831beb7e3dbdff065f8bf509af09da898, 0x1cc12ccf1947f6f29ef8da7ae4fa1cc501dcc63840e06587be1c70b164b8d7944068b5c0d91e14ac98532d0ba8a4a07a00084b7dcd90007e9ce8b3959707a71d4811eac035dae0d6c2d7b3e6cd784fb5aca7752806ceabdc, 0x728dadbcb5e770e6f406c0706e3fab6d8ce8b8cca573344001fa011d9bd5b6c0d3d0da59bce8570794b5fe9c7500373e36b52adbb49635d3bb39dab5e711aa351e0d6c2ea72fec6d27ce87a1592ce60c68c6503f154191d6, 0x75197f727001a2b2a3281f3440c8eb3fb794f84fcbd7236480773e7370af27f1363440006883277b194d13a17c6a48eb04b8730b76a0e682e496202508a4fd9e7172850bdca9bd7e32f19e413ee0fc5a0a9beda6dbb41691, 0x19bc2a855000e6398e547567f80001e0c8190001d004a0940045796e7f897a0490802ca320d016001f9d9041a001f9cac4080022f1fe3fc000e808e11c0022f22f37a0000f0760ec001ccb6bd226dc00660707aff4e3a9, 0x7da7544b3df8afb5dee448899bde0c6fadf8f6f7fc197e2fd60bbd3771a01c1e9c766e6f6073a01dcbcdfbf24626f4bf0b48ba3881808ebf3149e580b04a19351ea83fcd718d85540928506800d9ba1913a040007402a855, 0x6bc6df69b9bd809dd4a3d3742ee372700ed3a01c1e9c767ceb48e6dda41d906c3e010404f50e481b12dfb01c2a88cde6cd50bc60012d66d504d8d499997c8724c07e010001f9cb34380022f008010000a9c567c503219bc2, 0xd809dd28b8fc1ba45bcbb8d00e0fab6d8ce8d874ae94742b88eeace010179c44d5d4a07172c5281a02c0400003c1a42f0002a7159f140c866f09f69d512cf7e2bed77b9122266f7831beb7e3dbdff065f8bf582edbb41394, 0x66d79dc6802b8a51e9a5171f835c1f56db19d1b0e95d292dc07e21b047d956a9bbc5a8c0595b0a519a359993b35982f0002ea350058007daf0a2e1d512cf7e2bed77b905df835885054e2424d0ecdbb413946bc6df69b9b, 0x908070cc8e4adf0f9f93120c959a35edd010000ba8ef0c80022e00f0c9884fb065d46a6e8057e01603c002070a4196508650010cdf69d512cf7e2bed77b8f09f845c6b10a0a9c48899bde0c6fadf8f6f7fc197e2fd60ba4d, 0x728d78dbed3737b01c7e0dd22de5dc680707d5b6c6746c39b74ae94d9bb4b727007429462bbf07a70ce2e6d7528d61ee2778511320b953def1220c24ddf41db7e3dbdff065f8bf5011701781e017eb5c2f1f44104b807cd5, 0xd04e51af3b8d22de74038336fb4dcdec07420220643a7a4c6221bdc4ee54e26a94bf6a49e600f8510fce98351c309c0400003a078df3fe7fafa09c9706b4fe8930b177cfb1fc0350005681a80f000fb4ea8967bef09b7682, 0x1bb6069e966f3a15dae0d6c2e0f4367cd27b37296bf6d7a714aba960edbb490f43440200d808000dbb48b79d04e51af3b8d00e0cdbed3737b01c7f56db19d1f69d512cf7c0426c631b5e1d457010001f69d512cf7de136e, 0x47ab6d8d27b379d00ee5f94ddb6ede63ae02f000023d5b6c0d3d2da1806e7cd9bce80772f6f3a15dab836bd835b0808766dcf4e6bf72ce572aa956edcdb493aed3bb382f6a9e65cd00400070ae235105e000fd008f56, 0x1dcbdd3e52726179bc374d25cd832e543fceac3485e000e4c08f56db0ed742b6ce7403b978656e9cd83f731e65cd032800023d5b6c693d9bce80772f0d3bb74eeced46d91c56620fc00399f350d200329bb6757cc75c065, 0x87246f840e03df0e3858b25c6bca2006524af8d28452a3eafc3f00016cf84a99beae419400011eadb600468476ba1469e96d0c0373e693d9bce80772f52adb02f655543be776b74d8c17800011eadb61dae85d2cdb34373a, 0xd0db34dfa314080c5198870ab2889c8003a021c438003e23d18dbda37e17c270f40019bcfa8f4000569a88ef0000783586b000fc12a5fa522350003f4023d5806ecd1a2b2a3281f8aa0c8eb0e6096678ca3fb794f5c9f417, 0xd63bf7d70b8adbf1edeff832fc5fa84d1e84e61f1fb87f0b4d144e616b4e0693757ea61e63fb897c73049ad22e4f4691970fc001e140c7a510ca9bed3aa259efc3a630f70dfc2d8290fdfc8e37f70a2221a2000047ab6d8, 0x531860f00003d1995ae8f4000fd008f56db00234205e729949d38d3d0ce9b63693bd6ecddae85703a5806ecdd39be729e5f6bb47b32eecd441f9f6b594eea500d9d57b89b04b44c27d05c6a3c1defc220643a843060f7be2, 0x7b9131e0bed3aa2589f7083dfc2f7bc18df5bf1edeff832fc5fa84d818f8a2b1fb3c07d4f0000cdeb44fa8007e9031f14566b2f72263c17da7544b13ee107bf85ef7831beb7e3dbdff065f8bf509b05e1f1fb344c2d5fac4, 0x6b29dd4a01b3aaf71360968984f86a3c1e107f8f7a60e16834003f46b2f72263c17da7544b13ee107bf85ef7831beb7e3dbdff065f8bf5818f8a2b011eadb63436cd3c06fd18a2c408c6c18a3310e2382aca13fc001fa359, 0xd2c023423b5703a142f394ca4e9ef5ba60fcdc3490f46c397d068d15951940fc550647587304b33c651fdbca7ae4fa0bc39236480777081c07be1c70b164b8d794400ca495f1a508a4afd4c2c4a42020003f4023d5806bed, 0xdb1a174b68601b9f3668d15951940fc550647587304b33c651fdbca7ae4fa0bc392363bb840e03df0e3858b25c6bca200652b0495f1a508a4afd4c5226bb98b29b70d24b1c925270bc001fa011eac0373e6d8d27b3469e86, 0x1f849ca11a6001292300fc001fa3597b9131e0bed3aa2589f7083dfc2f7bc18df5bf1edeff832fc5fa84d818f8a2b43a82f0f8fdc3f85a68a2730b3eb0349babf530f3304bfb35a348ad91732e194003f4ca4ecc08f56, 0xcf8023696cd76ae05ca685ca4ecdd36c6cbeeb1d20f40bcfb5aca7752806ceabdc4d825a2613e1a8f077bf088190860c1ef7c43bf7d70b8adbf1edeff832fc5fa86537e8c50231b0624e519b5d10e157316531a6dc34905e, 0x7ce52273abc3f2178003f4caae5808f5601b9f0046d2e74fb5aca7752806cc19d57b89b2fc0968984f8533c1defc20e54183dfbeb85efc7b7bfe0cbf17ea13483d0b1302e4695bab2e778920007e995408f56db1a5b4300d, 0x766ea3296c6cbedb9d2e92c6ba776f388d51a8c920d15951940fc550647587304b33c651fdbca7bef5e2613e87246c77318defc20704183df0721c6fae162cb7e2e35e4f6f7fc197e3c13828d019700a2c9be370605de923, 0x1d74f27a8a6290000d1cdd3827605353c29000008f56db1835daba7d0b9487a39126e001fa0327aefb62a8e627dc20f7f0b33cbcab8124000fd008f56db1a5b4300dcf8023696cdcaa179af60dd09b91bcf00d0ae0dcb69c, 0x732de729685766e0cdc69c79a9e4c180074e6db293cc4f08b4001c12507629e53e500834003f48aa990d18d23060022ad7017e77976948290001fa4552904a0ada64346b344c0b945d6f53f148000047ab00de745204c0b9, 0x370f86bbf2b2a68b8003f48aa2606922d45a00212de045a001fa011eadb634b05ed0db354a9377aefb62a8e627dc20f7f0b7bec616573a3580373e008da460cfa1c125076106d3c192298e551313e35875a609cc8b5af684, 0x7aefb62a8e627dc20f7f0b03efee28686d9a46d6573a3580373e2bc2507627322e74e6d9debccab90d05a9710003389329216af161931a8530060e97116a001f6aca023d5806994cf8023696d86bda11ccb79ca5a15d9b83, 0x872fedefef7e1046c70450631060f7c1c871beb858b2df8b8d814407b7bfe0cbf1e09c14680cb8044914a9372904bccc96430640c5022d2e279d06a642b73991738174e6d9debccaed0d05a8b5000fd008f56db1a582f137, 0x12c3f5acbdc898f079d21e41084995194000fd0a41282b6af0b8a121ae68cc1800e74879095972e20000ecec2900005ac653aa2d4003f4064f5ceb05e023d5b6c696d0c0373e6cde74fb47304b3586516501f8ab1309f42d, 0x7b7bfe0cbf17ebbf5fbc2d2c2794b08007e8345acbdc898f044b13ee107bf85ef7831beb7e3dbdff065f8bf509b05df6c0781dbf585c4be399109fb36a025300a69a8e409506800cde4fc9f80003b384db000023d58068d1, 0x7da60e9d1121fa40f6e19431468cef12f38e6dafc17b2b73d6a09313bab386f20d27112f7e96185a7451a1e94090aa80da045a852810abe3d510c1800042add168007e8fb5acbdc898f04ea89627dc20f7f0bdef0637d6fc, 0x47ab6d8d2da1b66a9526e345acbdc898f079d2827da25806983332c3ce38a03466d894183000fd008f56db1a5b436cd52a4dc68b597b9131e089627dc20f7f0bdef0637d6fc7b7bfe0cbf17ea1379d00d58ca095f417, 0x7848b84b833874a45f845c169108721bf844f90aa40445c001acbdc7da952063e241b0b5e543e16603d170004a9031f14562a6d65ee6fd848fecb9c3f888834003f44e671eded9759a664003f4023d580696d61f6f539994, 0x4e028fb141943148a023fbc2622b3cef18c09c0032866f8325101947e0016b417023d5b6c693d9bce80772faff6040a47304c09d19bf60ab1495cf369841a5892fbace09c0015a08a8e40001e08a114000d16b2f720bbed, 0xeadb634b686d9aa549b8981a44fb841efe162e566dbd4fc35f9d28258d6ec6100d1d65ecb24f52507846f6f7831beb7e3dbdff065f8bf509b05df6e9345c4e225c0fdfa5847442d3a30f8f4a048550c2d03385ac8e50a65c, 0xdf8f6f7fc197e2fd426c177dba4e899dda8209e03c0edfa0bd85c4be388cf2217727e114b5d67afe0900a4918e61c0138002b4114228001be4f33256608a05c9f93dc121140001e04205c0b8007e8345acbdc898f044b011, 0xace6218959c66f62c6fca10aa8ce6d03e07c0000ca3f4661546f800e63a68228007e8b34b20d112c35dacf3a58cf72263c1023d5b6c696d0db354a9371304fb841efe162e469282b767849419901a5ecca0c21d7bde0c6fa, 0xe621a79b03e0008fef0988acf3bc630c6000fd11cacd6b2f72263c1023d5b6c696d0db354a9372501360bf3a504b19f6e9301dcbebfd810288b63902508ae8ca629e5f6b6625c0fdfa58616c073a30f8f4a04854ce10a65c, 0x1303485cacdb7a9f86bf3a504b1add8c21d65ecb24f53c24a0cc8dedef0637d6fc7b7bfe0cbf17ea1360bbedd2603b97a3907c028fb13f89703f7e9611d10b6039d187c7a50222e8550c250b38429970a0c522803196cada, 0x3dfc2d5f6d8d2da1b66a9526e60c4c0b91a4652dd9e1def0637d6fc7b7bfe0cbf17ea134bd9283337e0b22cdb7a9f8139de68a0fad06443cc09c003f41a2d65ee44c7822589f7083dfc2c08f5601a7776c696d0db354a937, 0xe741785a8d16b2b194101b4d809d3ba94bf009c003f4e74047ab00d1a2b19aca827b9131e089627dc20f7f0b57cfb76c696d0db354a9373062605c8d232809eb3027000fd068b59e74a0808f5601ab19ee44c7822589f708, 0x11b4b6c5e86bda11d637aca5a175fb83751a702f00004e0fc08f56db1a4f75655cb9b041f3b574e73f42e52d06de44a83e000047ab00dcf9b6349827dd59b81fb5ed08e6dbd652d0ae0c7d83e000fd008f5601b9f0046d2, 0xc1aed742b7a12a09c00011eadb601383e0103974237ad0ae0dcb3a9d380200003e023d5b6c69304fbab2fb72d8a17b67808728e9329008000047ab00dcf8023696d86bda11d637aca5a175fb8374ba7004000023d5806e7c, 0xf808f56db003404361c1aed742e86d2c3d02f65274ce936305e000047ab6d801a021b0e0d76ba174b0f46f3a1b6687a722a542f000023d58068086c38376c6cd1cae9f29027d0da594a93707c00008f56db003404361, 0x4e001d86ad714e175183e0000fc04054023b35b836fd83a9353b9ad9db4813800023d5806ed8cf8023326826c3834f43b56c1a1404000023d5806ed8d26021b0e0d3d0ed74283e0bdba813e70cd1949aeba6d07b19d2008, 0xeadb6013bb5d080202a682d9adb9b6ea7d48df42f000023d5b6c02776ba1004054d05b374369649c0f8000080a9a0b32011eadb6366e85de2d8013e86d2dc2b29b706d8a54138000101501f827ca6de1bbec675bb4b6983e, 0xdd4da9bd65f7a3a03b5f00544e5f690b5ce8d8756b85711a885a8006fed9756eb270a2d40003e07e047ab6d8d27ba813bb56bcee3420080a9a0b6685eca4dd5bb6adca9a79beb8212ba8c2f00072adc3400950000f81f811, 0x6bc31b296bf6dcdb74f654752dcb5c03e0000202a011eadb6349ecdd0409ddab5ec1ba101f03f0bdb9c636526dcdb753ec2d48e67676d204e00349eea6eaddb2a0b518c000028b516a001d739b771a4f633b2758dcf3f696, 0xca4e51c9ea4d4edf46f800023d5b6c3b5d0a0f813808766e9dd369ecbedc1b065318c00013811eadb6349ecfd0c0fc1f6840bd949d3ba4d8db15b903e000e51c8ec10bc00008f56db1a181feebcd1a4f73827010def42bb5, 0x6ec3ef56b821be0001f027010047ab6d8d9aed7428dfd2dc289be5274ee986369ed5adc3308c600004766f56db0ed74283e1bfa5b85027011afdca393ca7a7353b606bad93389370000f813808023d5b6c693d9bba81f8c6, 0xdf8f6f7fc197e2fd426edd3b22e63593c0016eae02ce26e000ad3231be0037536dca831800008023d5b6c6cd07c31b4224ed2c0fc6fe526dcdb7526a76fa0f800011eadb601f6cd18da112769607fa4f7537bd0a09c04375, 0x3aa258b3ac61b4cfcb20007e9ce9acbdc898f04e52807da7544b13ee107bf85ef7831beb7e3dbdff065f8bf509a047ab00d4c04dc5f9de04c4f2de96d2b262acb941000fd1acbdc898f05f69d512c4fb841efe17bde0c6fa, 0x8264a36c81e385845584100074020841000d65ee44c782fb4ea896010047ab00de744bc4f9c60704bc003f4e74d65ee44c782729f69d512c4fb841efe1602008f5601a504b18d62c80e0ee9f4b2e77897d4125e001fa3ed, 0x1a590b192e2f64dd590bf3bc098f093ca781e4003f4e74fb4ea8961b459dacbdc898f049f7083dfc2f7bc18df5bf1edeff832fc5fa84d01dcbc08ecd6fa1140475601a27ce31645645ecf0a1ba79b74ec9f51732ae07079, 0x7e2fd42692fbb85642087917c35ae026017e77974826279911a32398b97ee0643a524a302b93717c001b3cc726e001fa73a7da7544b12fbb8368b3b597b9131e093ee107bf85ef7831beb7e3dbdff065f8bf509a02008f56, 0x8ca12e1c8e08702ca2045007c02008f5601b81d9032417f7ed96284bf02fc00425bde2fc003f404f985d4811d9adf5c16a376b837ab00de74f09f6b594eea512e0df3aaf704b44c27cf077bf088307bf7d70bdf8f6f7fc19, 0x7e8c81985e6282001fa0d1064f5e2ac651cc4fb841efe1667b9d2f28b007de53fb3ac12e1c8e08710707741759404706ebf04fd5b6c693d9b4ece12344ad1e05f8d7a0084907502a18ad08950117e001fa01f794fec689d6, 0x23705f5fb7dd478373080ee5e1140475601bb63498bf4e671c5026e4789852596166256566907287424530bf000344194557bec600fbca7f7140eb4650970e5eb83e01015008f5601bce8d932c2826f0a19f414d424b0800, 0x7ae4f98c7083dfc2d792d08b02fc4f9c64b2ac8530da1846f2ddb2017c001fa01f794fec689d68ca12e1c8e08702ca0e0327af1547313ee107bf85bdf6311337bc18df5bf1edeff832fc7827051a067b9d2f28b03b808ecd, 0x8ab1947313ee107bf85bdf63002008f5601bce85f9bc3ba718fa2c8a162fc003f41a20ca2abdf6300202a011eac0379d3316411896028017e001fa027d7f985d481176b835c1008eac0379d0be1a31962a8321cc5fccf3df, 0xe0a34065c02532f8491a243026e05fce63844d95e107000fd0688327af156328e627dc20f7f0b03ef29fd9d60970e47041c7bec622803e01015008f56db1a4f9d0bf2b23699650b3e24a0ec2883ceefc5f8007e8344193d7, 0xfd1f69d512cd6408f5601a348758980f24bc20ddc286001fa027752045dae0d6bc0202a6cd1a2b2a3281f8aa0c8eb0e6096fede53df7af1309f4392363b98c6f7e103820c1ef8390e37d70b165bf2203dbdff065f8f04, 0xdf5bf1edeff832fc5fa84ddfb12c9c40e3d26fcfab0b82f032108ce344f8871abf530584c08ce000d9f0d181000568b09610002c609a328867b1f5c1485a7ade39262a60ce18bbe79f12a1040d7f7116144001c255620961, 0x22436886d0c1605c5900b0000fd1acbdc898f05f69d512c4fb841efe17bde0c6fadf8f6f7fc197e2fd426c17784ed77ec4b271038f48ce4a84948f833828afd4c446306001fa3597b9131e0bed3aa2589f7083dfc2f7bc18, 0x783bdf844183dfbeb85efc7b7bfe0cbf17ea50cc18b085a4c50f31b5784487eb3f32e5ec580007e8d65ee44c782fb4ea89627dc20f7f0bdef0637d6fc7b7bfe0cbf17ea045dae0deac0376c6cde7460e16bf7408c6e25d0b, 0x10047ab6d8d27afc5867b07ede8636856e4ea35c0b0000fd35fee4e000f8138080a8047ab00ddb1a4f66f3a01dcbdbe84574631b4b6926f2daf1ae8552baeb2a3b570598706ea37522f883bed6b29dd4a1d57b825a2613e, 0xeadb6349bb56bc2f822eea07e3ef2a38272bacc1637fcc1975d6045000ed5af0b0ca4ecc1f02701015008f56db1b379d00ee5fa5b4967b6e6e21beb8208ba8b4e732720e5b9a6c2e6c1140003e010151d7375d242f80003e, 0xdb011742027d07a581f85eca4e9dd33a4d8c2f800011eadb6022e8404e023668b0ca4e51c9ea4d4edf458000023d5b6c045d0809c046cd74ee9b4f6ad728df5c06a216000008f56db011742ee108a0005865276609c04011, 0xca4e9f4f2944ee0fb49f3a01dcbc587316b99edc06cd720e8f2a054d240344f8d61a8980ff107000047668b0721ce80772fe62e8f2a00807dd5b6c6936b99ef9973417c117423b5d0a09f5fb94cc2a55ba7361f600008f56, 0xdb0117420fbca4e9f4f2944eeed7428bed9bce80772f161cc5d1ec67483d01f6936b99edc0390ca81534900d4b837c97ddc0821e46b0d44c07f8868007e8d65ee44c782fb4ea89627dc20f7f0b01009c08f56db0117420fb, 0xfd1acbdc898f05f69d512c4fb841efe1602013811eadb6022e841f7949d3e9e5289dc1f693e7403b978b0e62d733db80d9ae41d1e540a9a48068d44c07f8978007e8d65ee44c782fb4ea89627dc20f7f0b01009c08f56, 0x82000ba8f91f2001fa10721ad65ee44c782fb4ea8960100f808f56db1a4f9d00ee5e2c398b5ccf7b35c83a3ca8117423b5d0a2f87de5204ee9f633a41e9a793ba942861500692f2c6c80b20793825c55e11267f42c98879, 0x17c3ef296cde7403b978b0e62e8c13ba7d8ce907a008d3ce432a03ed26d733d854d24035f6b594eea50eabdc12d1309f3c1defc220c1efdf5c2f7e3dbdff065f8bf520e1e4e3259070106ee3496407f9ee8f9342800fe5b0, 0x7b7bfe0cbf1e09c146800804e047ab6d808ba107de5274fa797905407da4f9d00ee5e2c398b5cd2448366b907479507719e76ba145f6c67483d03c9d95a0af05fa1e0f2001fa53bb7456c3c8007e8047ab6d808ba11dae85, 0xe5e2c398b5cd2448366b907479507711b82eed7428bed8ce907a0793828d23e907915406ed0c20f20015a2b8a4241c003f408207de53fb1a275a3284b8723821c0b28380c9ebc551cc4fb841efe16f7d8c44cdef0637d6fc, 0x25e0028000a8d61b837c7721a001fa04103ef29fd8d13ad19425c391c10e05941c064f5e2a8e627dc20f7f0b7bec62266f7831beb7e3dbdff065f8f04e0a3406580804e047ab6d808ba107de5274fa797905407da4f9d00e, 0xe107bf85af203ef29fd9d60970e470438838f7d8c05407da4f9d00ee5e2c398b5cd2448366b907479507711b8a105ccf3b5d0a2fb633a41e81e4e38a047892c8692f2507605fc580f2000734175a05fd608550148cf03837, 0x7da4f9d00ee5e2c398b5cd2448366b907479507711b8a105ccf3b5d0a2fb633a41e99ec06a7338e9b91e261496504869b23e84a0ec32c8b06f0500007e802013811eadb6022e841f7949d3e9e082344193d78ab1947313e, 0xd244832a0ee2371420b99e76ba145f6c67483d160855dba02919d3b20e0dce0d01afe3681b8007e802013811eadb6022e841f7949d3e9e082344193d78ab1947313ee107bf85af203ef29fd9d60970e470438838f7d8c054, 0x23b345839001dcbf98ba3082344193d78aaf7d8c4651cc4fb841efe1607de53fb3ac12e1c8e08702c804027eadb6022e841f7949d3e9e5e5072266f7831beb7e3dbdff065f8f04e0a340658791aeb345047d0a80fb49b5c, 0x74609dd3ec67483d00469e721950208d18ca07e2a8323ac39825bfb794f7debc4c27d0e477318defc20704183df0721c6fae162cb7e2f27b7bfe0cbf1e09c14680cb0f235d668a08fa0dcbf9282b742d118da06e001fa73a, 0x748105c865407da4dae6924a9031f145617e6fd18a046360c5198870aa34c6b8000f2138330900be2805f8008a72c8500004a48143c800770eb3316606ba104003f4023d5b6c045d08ed7428be1f794b66f3a01dcbc58731, 0x25e000ba92224400008ecd160e439d00ee5fcc5d1e54eadb6349b5c08ba11daa046365f886855240001f9ca421a0000f08b1160000405406fb4808f56db0117423b517da15aee621f794b66f3a01dcbc5873174609dd3ec6, 0xd08ed45f6856bb98813c653aaf09ee44c27d05f7bf088307bf7d70bdf8f6f7fc197e2fd46b89706622e1d291885170901ea1c84bc1b8004a2ee1bcbfbdac3e4913c27dafc22ec5c8966fdac1540390a2083cd84462cddcf2, 0x7479501f6936b99edd9e617da3986881f8984fa0b8323acfede56f7e1012c8dc183df0e77d70b1c1bf20e4387b62cb7fc40832fc7827051a032e011522b0f8c92a5056714a8d2981ae001fa3d40101501bed2023d5b6c045, 0x3f1309f4172060c8eb3fb795bdf8404b205060f7c39df5c2c706fc8390e1ed8b2dff1020cbf1e09c14680cb804549f19254a11495fa9858f484658007e8f5004027023d5b6c045d083ef293a7d3db3458390e7403b97f31, 0x161cc5d182774fb19d2390ca8951f1c6503e335e1ed41ccfec8d8ee24b1020b8cb4a11495fa98a44340003f4023d5b6c045d08ed45f6856bb98b668b0721ce80772fe62e8f2a0080a80fb49b5cd2409dea0377da3986b8d1, 0x792c64680fbca4047ab6d808ba1366f3a01dcbc5873174609dd3ec6748e432a0d15951940f8ca8a82d9f08e67f6f2b5ec3f37cf9c8d8ee868f31ff8cbe1a93e9145253032c003c96323ef29011eadb6022e84d9bce80772f, 0x3f61955fa986167d46fe090ca001e4b198b6fd065bdc27dc20f7f0b899bde0c6fadf8f6f7fc197e2fd46840c7c5159f68373aa3ef29011eadb6022e84d9bce80772f161cc5d182774fb19d2390ca9a4dae43e6364e46b800, 0xcc2db31964102477a5d8cb000c662dbc97e8047ab6d808ba11dae8517c3ef296cde7403b978b0e62e8c13ba7d8ce907a390ca834065bdc8190862613e82ef8877ef7e1115a0c1efdf5c2f7e3dbdff065f8bf509a35cdf9a2, 0xfd18cbc98b619408ecde7403b978b0e62e8c13f56db0117420fbca4e9f630321a2f720b897818f0a2e0e47ec8cc40bd372195019a918846fe044603eaa610f953890fb5ee8e206e0234f29476ba145f03ed26d733dbb3, 0xd0af71f6bdd1f20cd48c427e105de145c01009c7de5274fa794a277d9bce80772f161cc5d1ec67481047a03ed26d733db8001a6fc7242281007206bcd31632d9015b1a89a84fa591a035cc98be000d9ea50d7000076770d0, 0x116345e13ed7b903148837898fc1e9c42dee54e0c448df5bf1edeff832fc5fa8be87c7a50231b16e5fa8c8559440dc001758bc2dc5b80003a6f89dbcd7d30085b8b7000fd18cbc917c1944b8321a303008f56db0117423b5, 0x6e047ab6d8d0c0ff49ecf04e17b2904574fb17633720ca00008837d9e0f804054eadb61d235ed08eb1b9e9108a0022db19792fd013811eadb6349ecde7403b97845d082c398b5c720e8f2a0fbca4e9f633a40ca0c84b833, 0x27dc20f7f0b1a2759cb69cd70dfdb96b3d659eb2a0c61fc407291a116a774971ac6044905a800008047ab6d80cba1370b5e771a4e30c651cd14a0b837d0ca800fbca7f63df73aca7c30d091a9358a2dc5f0008594c85b800, 0x101501f73a27dc20f7f0b16bb075269e36ee48d6302ca5a7022b7fd679e87f101342774975750960018cbf48b62f8020656bcee008f56db1a1370e808c207de56937f60df430f707fbaf346e701bb3c1f027011cea328e6]
private def c_0_5 : List Nat := [0x6fd5b67ed8d27a1832b5ed08ee370e80096ea5d2ec5d8cdc802000632fd22dc611a20c85f3bd3ad18c0fbca7f719425c391c10e0594401cd05e293f609fcae040040cad79dc011eadb63426e1d01a4c1be861ee0fc06ecf, 0x1a2335e183224af8f6a0e08800c8000044a0380000b5818f89f6c3a17d115e600f1965ce080cb000010aa8cb000f25ee0be000328278b50010b4df8d15942d9f0c3c86854e1fbe7850ffc2584f0000112784b00001008827, 0x7e9c209c8001f64f8920002064808180063316f7d12000040e0c10300040c8d903000c662def72360007dc4c2060007dc171fc000730be1f6000770e63aa3dc000e67da3b80003216a39800033196334700004a80c866800, 0x6e4560001031cc3ec2695500040dfa90300040df890300040ca9103000fd20c95200040c92143206001e4eff28600081bdb2060008192428240c003c9df8504001242764900045be164ec001243de4900012427249000319, 0x847bf625938820f75d9e52d8db148d4be733947600643001fccb97f0000c9f6c23dfb12c9c40e4a295019bc224b0460a0be82ef4dd9e52d7ee97636c5750aea5f1587a230d58b9b5e798d4c1f5c225c400011eadb6349e86, 0x3284f4cf5e2358001fa19933c000ad34f332000022b5328001288324a8a45f68be82e0cde11258230500e3cd847bf625938820f743218032e64800175230460003d1771989288324a8a45f68be82e0cde11258230500e3cd, 0xeada136c1ac000ee1d9e527385c7406620642f9f6bdd7a25fc8c37422bbc4c966dce2e67796c03586b00039ccc8e50193ed847bf62593881c9452a03378449608c14e38a445f4177a6ac5cdaf332da054c1f5721846af6cd, 0x2a4fc5fac177baf4dd9e52cc5a00bf9186e84573f6f13a4e64c96c0ce2ac579a983ea3c308d5e3704f494d03b026f0e3800632fd29d1bc0019bc949290000115c9b80000441becf364001d9e52738ee0b8e80dc26b008865, 0x3de4ee2611b830480a0bdb286549f8bf5523108a9c177a7afccb2983eb57b09e1127a4a4781b8b02af0de1d80006c9e8bb8064fb611efd8964e2072514a80cde11258226fe0a71c17c4f89c9ef2771308dc18240505ed943, 0x736774001ac364f45d9e527380c9f6c23dfb12c9c40e4a295019bc224b044dfc1417d05de9ebf6e84573f1d2733b0158af33b0d832c6956b7a534b36a3ba000193ed847bf62593881c9452a03378449608c14e382f89f139, 0xdcf98f4a2983eba5709e561e0601a61e6000f44193ed847bf62593881c9452a03378449608c1417d05de9bb3ca5aff636c5750aea5f0c3562e6d79e635307d7089de000ecf2939c35871cd96bf3bbb1b62ba86ef2f861e81, 0x8846fe114102a7171f8652d7ea60fae131e07b1a641f3007fb2b205000f252e1fe000569929ec000f25439eb0000c9f6c23dfb12c9c40e7a2f4f602f317d05d28a54066f0892c11828ac54881c79b108dfc2282054f296bf, 0x64f0a2e0be7daf7471254066a462125124b044dfc0884f05e0a01c79b089e9bfc847bf62593879d041f81ec83e7f9d067069860109000064fb611efd8964e2073d17a7b01798be82e9452a03378449608c14562a440e3cd, 0x47e000bf22c6362382aa1b446001f9ca8436000d93d1ca4e70193ed847bf62593881c9452a033784496089bf828a445f4177a6fc35f9d2733b0158b9b5e6760f3390d9bb40f599e40a84b2c2143fd07cec0007e837d0a000, 0x522fb45f417066f0892c11828071e6c4237f08a11efd8964e20845c5308fc78180698900003e28190cdf69d512cf7e2bed77b8f09ac3f085054e2444cdef0637d6fc7b7bfe0cbf17eb05de9a2337e392042c48c0c4cfae1f, 0x1c4a462140884fbf78e44b7e1aff2ce54751b3cf5a4b49c64a0fa504a0000193c246a70527a50000fcec424f00116de49c13820000223546a0006913d32e938003197e83486900006495148bf04287fa0fa4b00094419254, 0xda5b4f3f6cbd80b1189b6b2b89032ce544a1a55d423e4b6ab74a6cfc4f8e4f5acc4c092ef119246ab56e29ac0019bd8e2600000114e25b0000851f23e000ecf2925106495019bc224b044df9b2d8085a2e15c76a2f9f6bdd, 0x3ba000ec680752e95d46d13b0001bc3776e9a60ec0002b4d38e3800767949ce3b8064f0a2e0be7daf7471254066a462125124b044dfc0884f08f7ec4b27103a0bc14039c70a9bd3d7e6b0d93d138eed4ee9de230763306db, 0x7daf74713b3ca598b406f26f1a0b4c72c6bb947213993d9da532800064f0a2e1c74a8a45f83b3ca5950ec6b43ba96dca3a974598b4060d6f0ddf4c35dce2850ff40a4c800019254522fc013e64cb2850ff40a4b6001e4a82, 0x24b0460a01c79b108dfc0884508f7ec4b27103a083dd1c4f4d322983ea995daba904f993602eb733b4b69a6dd968fc8e9b41e07b139e42300994003679d09cc0017523a474003b3ca4ea5d2b484da000193c28b871ddc0be, 0x240505ed9432a4fc5fabdd1c4ed5d4827d05b31e8b6e23ee4368687d92e94da36ac9d3c19db272596b89600076794b406e16f1a0b49394de598c1bbd16d4e4343a6d0000c9e145c38eecf2939c7709452a2917da2fa0b833, 0x721b4343ba56d5ad328e9b2dedfdc30e9edc9e3b6180e004b0003b572047f682733689e0003b3ca40c92a033523109f6c23dfb12c9c40e5ecf0a2e1c74a22fa0b9258230500e3cd37f02211410e384f89c9ef2771308dc18, 0x7a2ed732682db7b3378b6e730eb746ee8d68dab74b71d0c6b00025106495148bed17d05c19bc224b0460a01c79b108dfc22847bf625938820f75d9e52d7fdbddc39c358995cded33a4e6536bb57524b013e82d98f45b7378, 0x17cfb5ee918235b188d000358d79d9e52728e4f68b910caf474636d6d5a5349e8dd2bd6dcc27915e79b5691a5040033e046d05835ca279000d7832bd176a6b36cbb1d69a01ba37822a6b0006f4767949af394727b477f065, 0x727b477f391358a09b711a3cce6346ee86d5ba7432834cca2369664de2ec1d6ec650400019254522fc142005beaa20003f400a0140015a00a014000056a8014003c9508a100000551aa10003c94cc998003f4586a0c00032, 0x8964e20730e5d6ed40e3cd37f022114102a7171ee8e27a799365f30de26c0dd92238e7752da983eb86c781ec51b908c028e000d9e75a8d001b4368b5e76a0c941b714cc6c144664e60a240035e0caf45d9e52728ed77a032, 0x24b0460a29188454c5f4177a6a816e62551e001d9e526bce5032ec0723b4368aeb76bbd1b7289d26a3b6c9b036add34b6ea6ef951470004a20c92a03378449608c1417d05daf3b3ca419760391da3b415fa91884fb611efd, 0xd17b65b591a360dd3401b575bd6f30749cf99ed47e94535a572c0f0300d3096000d29a5728693e7b9f36cbaadb5a79e8e576bce5344e5972198f34299dd3c814d0007a3965cc2990000c9f6c23dfb12c9c40e4a295019bc2, 0xda3b43459b061cafdba68036aeb56c64fc4a5aca256b51e00002144288001288324a8a45f68be82e0cde11258230500e3cd8846fe11423dfb12c9c40e820ecf296bf259bd1af3b50cae51416c05d6e4768ed061cafd47682, 0x3c278400319184308000377a2d79cdb90d24db5b5687538000960324a80cd48c424a2f0892c1137f021f6c23dfb12c9c40e8210538e0be27c4e4f793b2a7171ee8e282eecf2971400ae737a35e504ed5ca6c05d6e457fed9, 0x50a840003217c4f89c9ef276bfdf6c23dfb12c9c40e4a295019bc224b0460a29188454e0bbd3606ea17f6c5c60e895fecd5440001bbd1770ecd4ea9ed00ea15080077194b606547339ff696d3480a78001156e8a740045b, 0xda5b4c14303d8a991d4ba2de490178e0dcf79b750b615440032a69d976bc414028000d79dc6824a20c92a033784496089bf17d05de9bfc8284f89c9ef276ecf29037539b0175b9942c308f0ed2da6b1150aa2ca9a765daf1, 0x642f89f1393de4ef5a0c27679492a07651fa09ca2a16bcf455139bdb6799ccaa20004b0190be27c4e4f793bd68784613b3ca49503b28fd04e5150b5e770fb611efd8964e207251066f0892c1137f05de9bfcd7fb0061a16, 0x81109f7ef1c896fc35fa9e186763696d3cc09032ca50496ab5275e283e8d5598006bcee0089b2eace976c680d09b8555000767948192540ec4b147e82728a85af3b8544047ab6d8d27a13436eb18cdb5b9264d8aa880012c, 0xb026f102800258ecf290324a81d85f3ed7baa3f413946bca8551118554f4559b9bdb6799cca8f0000c947e827679492a076258e5150aa26bcee1553d153ba01d2ecf3d6f0a2e15c17cfb5ee9181c40cd48c424a2496089bf, 0x721b34f599e40a65925a12cb08140035eca4e65288324a80cde11258226fce9291884fb611423dfb12c9c40e829c705f13e2727bc9dc4c237060901417b650ca93f17ea54e0bbd3d7ea60faa05c263c1a648b27a4a4dc2bc, 0x4259c527192cc4571d43a5d9e940f5aad83f7891a9d8000d79dc0324a8a45e145c7e1bc5ada143fc5734241f3d6848006526bce71e88327db08f7ec4b27103928a54066f0892c11828a46210be82fafdcdaf6563b6dcc9e6, 0x750e414f1d8000ecf2935e738ee0190be7daf748c28f07c81760399da5b4cec240cc19b5d2ef13b0001af3b8767949ce03217cfb5ee91851e0f902a9e3b0db9e145c1c495019a9188494492c1137f02213efde3912df8659, 0x17cfb5ee9183b0e50c96c0726a08f339b324001da83217cfb5ee91807cecf292eb72281731680de2de335192324003686d1770eb77a289cfc6d7852050000c85f3ed7ba4614783e7a2ecf2935e770e70ec664de2e9768ed0, 0x767949dab943b0e4768ed0726c395f9b038e775b8ed96f096f326cbd01a154c1f53764892861b2d67b30496b000c6584a500004b0190be27c4e4f793b325ad06128f07cecf296c0726a08f339b3b0001d9e5251edb81f032, 0xda60a162303d8adc5bc264d09a014c1f5480be9d134847f9b4da1ecafb828b6828000fd0b696d0004b0190be27c4e4f793b325ad17fa8f4a295148bed82e0cde11258230500e3cd847bf62593881d0438e4422a6f762e3d3, 0x368c1ebe9dd3273eaaa09f3b00018cbc913e27c003b3ca45adaf39c7704b0190be27c4e4f793b325ad0f08c25fea3c1f3d16dc9452a2917db05c19bc224b0460a01c79b08f7ec4b27103a081bf7a6ff03b45c42ce676ded2, 0x3de4edd9e52258a3c1f36e7a264b5a2ff1845adaf3b87380a36069b737b6dc31e6c92e4366e875f4761d117fd8cea0140004a20c92a2917da2fa0b83378449608c14038f36211bf84508f7ec4b271041f83b3cc9b4364ef1, 0xdfb12c9c4104a2951488be82e0cde11258230500e3cd0506b9d9e52738e6f69b99ca2ee1eec5ccc5bc53686432c46b636c5040080001750400800012678ed620a40637ef64102ba53122c1000003a080100000642f89f139, 0x27104128a545222fa0b83378449608c14038f34141ae733a6dc36518846fe113ddd7fdbc1f36e7a20808d6cc720ea3686c66fede3b776ce0060032278040000193ed847bf62593881cf4dd4ec6d8a7798191a0000c9f6c23, 0x365b1b62971606080003b3ca4d79ce3b8064fb611efd8964e2082514a8a445f417066f0892c11828071e682835ce6f69b99d36e1810682539a4b73e63b15a5379702d2a4680360d00c001d9e52738e6f698327db08f7ec4b, 0x82e0cde11258230500e3cd35dad0d4c4237f0220745c7ba389e9e8204198b406e1312469e8ec022ae65ae8f9da7da4933167687b0de264c8e7d41000003b3d093000023d5b426d8234000193ed847bf62593881cf4c8d3a9, 0x5222fa0b83378449608c14038f34d76b43530389f1393de4ee213b3ca4d79ce0060400f9b76c0733b4d8b12c4cadc7421a5744beabe806001b1b62cbe258000033b3ca4d79ce3b80500c9f6c23dfb12c9c4104a2951488be, 0x25937981ecc51ce4c1000000ced5d9e5272999378bb80500c9f6c23dfb12c9c4104a2951488be82e0cde11258230500e3cd35dad0d493e2727bc9d9ac6e2de1476855fe6957d57d040000140327db08f7ec4b27104128a54, 0xdb3bd3636c5606ae9472f6726ac768e0fdfc5ad44266d26dab73e86731ba7740200005699496b000ecf29006728ed4193ed847bf6259388209452a29117d05c19bc224b0460a01c79a0a0d740e7a7aff326f1770083636c5, 0x723b47681b000c003410657a20c92a0335231085f4177a6bd9c9ab1d18da94d2983eb844b400000c195e8bb3ca4e50193ed847bf6259388209452a29117d05c19bc224b0460a01c79a0a0d76b48b85a2074427a6db81039c, 0x116de49c42e80022f22a2e20022f1742d0000ba9d4094000bac2e050000ba84a040000192545220cc5f4177a708df6bc24a2ecf296fd24b12e08c142700720840e79a0a0d76b400c195ca020d05b67636c5606ae8b46c0, 0x76a0c802a847851705f3ed7ba389f82515105081d550926648b65b70740022d936324001fa142284000190be27c4e4f793b7a6fc0d4988351540ba09c3c53c8bf8ab193510c480063232464800633c78bf800792c644e09c, 0x6d6463401b575bd6fa4e7cd3b9edd1eaa3120e8ba09c1f86a0f12ff0b6174bf8ab204a68d74740aa0e800099175728d70003a01742e8007e72c0d4000eb65d04e1a83c46b87e1a11f8001e4c5bbbc6b8003c94c66a00035e, 0x8b8d6128bee1c8494bf31b794154390648d63f0001d00e41c80045e43016c0035e76bbd1e88325082fa0bbed4a2f0a2e254066a46214232d05fa088280944f89c9ef276f75e9bb3ca5b0175b91db3b476868b10e5c4d8374, 0xed05deebc28b8fc35ff14508015ce3d16bce501d3930b7b47463916dadab4a693535a374af5b636155cc656cb09e4578646483f359e784a6411b1a34a4e060ba2a53126a01d0007e7654d40008b6820c4800042ac0ba000, 0x17c4f89c9ef2771308dc18240505ed9432a4fc5fa811eac46b6c6e1d27a1b73a030ba6f448a1c35c0000342d064fb45f13e2727bc9dc4c237060901417b650ca93f17eafdcf2c0f89695148a512fc0ce08c5d80f109d9e52, 0xd0fa579260ddd27500035e7700c9f80287a62f89f1393de4ee2611b830480a0bdb286549f8bf53d34652a2914a25f8253b3ca4f476039b0b7a4b31ef283ce97636c510088a5c9c400074040080000d79dc0324a8a452897e, 0x75a09ca1ae7a2d79dc0327e00a1e98be27c4e4f793b89846e0c120282f6ca19527e2fd4f4d194a8a452897e0941d8e21b7733b6f696d3d23c984722c3a8761323a963615511e8094cd74e2000da44b183a9dd0076000694, 0xd80badaf3b80500c85f13e2727bc9dc4c237060901417b650ca93f17ea95148bf04107098dc1fcb23490c34c8d26a5110007e856d0c0000642f9f6bdd4a31b90d864410000de1dec0879800319793b70ef00000d0b5d9e52, 0x17c4f89c9ef2771308dc18240505ed9432a4fc5fa9e98ba2d019c42785171f6bdd1c505dd9e52d7fb9dcd9bd123b0061aeb5e9b4b303a22584614e9e64441576e80a0a19670a21c496ab8f8abc454191110007e763915000, 0x30ab5519893503f0003d106495148a512fc2d05f13e2727bc9dc4c237060901417b650ca93f17eaf0a2e3ed7ba38b6ded3cc079b2c9bd1221918d8558dc8fc00032d05b3ccf1eb35cf45af3b884612918a54522944bf3d3, 0x237060901417b650ca93f17eafdcf2c4b4a8a452897e0670462ec4282ef75e145c7e1afcd73d1389b3cf599e445a5349e8fd2bd6f2c279cf08fdcc8c3cace6c2d864d242bf31b6dd66c6c2ab241f9a1db1c1f2084091a446, 0x94cd77936803a8ea58383a001980193c28b82f9f6bdd1c49450da086bba00ae28c3cc86c003b3ca40eb413946bc3f01ba9cd80e65e8bb8ca8991d412cd00a74e20007679481d682728d780342d064fb45f13e2727bc9dc4c, 0xd0dba3749c40000c941a665103f0000327e001a168287a62f89f1393de4ee2611b830480a0bdb286549f8bf53d34652a2914a25f8100b4094ecf2903ad04e51af3b81f80dd4e6c036ee67696d3d226f4489c463615511a1b, 0x649299041bc3bc326d022247f70d200008b69bd1f80079316ce6a22000ecf2903a6dc0f9ce35e76ae507e1c4da3b433067ee142a340205150001da83e76794b68ed07266c3602055d6814006937a2e4476726d81b9db5398, 0x2a4fc5fabc28b8fb5ee8e24a27f10e03b0b96b183ed14361700001e0b8170003192244480003217c4f89c9ef2771308dc18240505ed9432a4fc5faa2c4a8a452897e11cfc0143d33d346419c11094f0a2e3a86a59502aa23, 0x7b650ca93f17ebb4b69a2c4a8a452897e11cfc0143d33d3464100b4094f0a2e3ed7ba3882aa2394c191041bc3bc4108946b8e8173499d450699b935f4da286c2e000d000f9e883217c4f89c9ef2771308dc18240505ed943, 0x458944bf08e6dcfb5fb9e5896f4cf4c5d0402d1e145c7ba3883b417d00ed52005ccb2990963a5da39833f15c5188490d9e6dba0295e6140c8ab91505c001a01da83e766f476dec05d60c85f13e2727bc9dc4c23706090141, 0x402d1e145c7daf747105c6f04113392c6e99f9d2e62de39b4322bc37877afa05c00056997104000ecf290324a80cd48c4284601a1684a4620e81f3d1db7b017a0be27c4e4f793b89846e0c120282f6ca19527e2fd7696d3, 0xb8001fa16a2d4001b3d4939a001e4c5b26a4d4001d14de7369edcd26a4d40045b2504a00003a07cf45d9e52db7b002e3b86bce51c8ecb0b8000190be27c4e4f793b89846e0c120282f6ca19527e2fd40342dda5b4d1603a, 0x3d34661184a46295148a512fd174100b480e0ce213c28b8f7471417767948546dbda5b4c2e6c011c8b0e11d9636bd2e3654cb28f93a3b097c4a30a264d8a4d405118995208b69ab698d2c3266276ae95d427f39bb3edb96a, 0x7dafdaf0c3737b3373e81cc7a4f792834cc571465f2230001b703ed7fb3f689eb33ce51af0c3737b9f49a834cd7c8540000740f9e883217c4f89c9ef2771308dc18240505ed9432a4fc5fa80685afb5fb9e53a2fc0143d3, 0x7eaf0a2e3f076ae51c98ec2e222b326c0de2bad029c73ba96d8d85521ac912fc0a1140002e03a07c01a1682006495148bc28b8fc1d9e52d7e2a08c3b875ad79ca391cc9b33604de359b18540006dc461dab94de39908c000, 0x425960f625f83e820003b3ca4e65dc6bfedf993686c9de2e9583eb4d3671ceeb786fee1bb776ce007b12fc0a230000543b3ca40e9b703e06495148a5100d0b4bf0338220805f13e2727bc9dc4c237060901417b650ca93f1, 0x89846e0c120282f6ca19527e2fd5fb9e54a8a452897e0670441007682ef0a2e3f0d7e2a04535e733b002db90d9ba1c8c1eb33c820cb31b0aa86d9241f46895af15f255a5aebf076000fce4e21b0000f819254522f0a2e3f0, 0x6b0fce98e184e1700015a6820e8003b3ca40c9e145c00d0b41003a6dc1703b39c6bc3f1dab94d2622b401044cea200300007cecf293b175a817630ec761b9c450000b80e81f3d1767949b700685a0c9f68be27c4e4f793b, 0x766138fc85644927841127000078308610003456546516cf84c72df24e2a0003b5de3a0032bb3ca41d9c98ecda1c2b4b6ea6ef950450000caf4768ee7cd6e477f6ebd81ba5cc6e80ec002063e28acfb61d42117ca49e600f, 0x9a32b93e9dbbb56fd778cc001d6f3e378747aa9beb77e146c1f68be818a1002927506998eabe20c26fce03f246309007c5631c89c268b31980c467c4588e8cce88879a32b9349dbba16fd710cc000948f718e000fb61d40c, 0xe95dcba4695e8f943a29d3000019d9e526dce71dae80151031f14560c2fb4eab94de82293328300aa105f378de398832b931d9b036866a361c28938cc37e701f923184803f2a69d31c89c268b3062c1467a7ae068cce8887, 0x79d847039703664712193d84e8210e226114001e4b194468980009874088c0001d9d287000367b8e820001e53f4329e13ed8187561f43a7a48c62183146615442c9e40a001292263f4001291fa3ca003a9f5be83d136f366, 0x6f022bade7c150f09f68be819084eac3a8984fa0bbe207446c9cc568307bc900cc2a64eca0ed1dcf9adedb91dfc50f60152730fc7743f5dd2134e9ead40a6fe169a289c7ee1fc2f41afd94c2b1798c20faaf381afee25f1c, 0x4543456546516cf861e43487ef9d49be57fe12c5b0003f2fb60643a128139e00564540000f094128000328ec361b4066000767949ca065114ec5d6ec6761b9c761b0da0228003b3ca4e737a36e0caf45ca3b500d98b406f1, 0x728195da806d7e22b4a68dd2b9432c6d916da03788a822dbc868a407263b36866a24e6fd02e9d6fae033b08a000195e8ed1d02e45cc6c0480003636c5198eaf408d1000195d9e5275bb1b62bb0199bdb31e5140a6fe16866, 0x389bcb6075b4819f346ee8dd274f56a0537f0b4d144e87e7ef7e8e341afd94c2b1799035841f55e6fee25f1c2c2f386897036781c8e24384e4f50421c44c2a000367c2c34400065767948760cccfcdd05b000767949ce36e, 0xdd0ec374ead48674f6f658a1d0afbba4300197f8635b486000453b3ca4e71b70657a2e51da806cc5a0378b78150fb45f40c8427561d44c27d05df103a2364e62b4183de54c9013b282f6ca19527e2fd4268b6da39af93391, 0xcaf45d9e52d7fb4793391389b03ade7c486dab4a68dd2ae632c656cc62bf56a0537f0b75e9f909efb60642124e689153e21c7b154c2212c2ae92d9c400114d2da5b000d9ec4a5b00094910a21000195d9e52d7e90340e8d, 0x2a4fc5fa84b87cc6cfd2310628cc2a88593c12c000be82efb61d266784ed6169a289c4795fa989a845006049a5c12c003191ce1240001e04203006000d7b0b5fb41434438c24aca03ef7a1c3fb5962c9f2c4009607c003b1, 0x89846e0c120282f6ca19527e2fd5f14567db0e8ea9bf85a07e2712744813a1fefd41af326a04b1050362599f0b214644c9e25212c003b3ca5afc32e587da2fa062843ab0ea2613e7c42508d9398ad060f7920276505ed943, 0x508a0d330940970f913bf2463090078b306233d19bcb10eff25e4db6a06492263a2880324184b0002a0030b581825032bb3ca4e51b739c114710763b11982db7a3b5da06d533284727b0175f49d3b9fb300be27c4e4f793b, 0x767949ca04bcc9bc5dc0657a3b4766391761b036d9ac75bb182c800767949b73940caed4030b517c4f89c9ef2771308dc18240505ed9432a4fc5fa84d818f8a2b4177da75610bc2739bd0450a8762710760cc16d9fb681b5, 0xb8f08a2184c754baa996217ae1eeb6b371451000192229614b18000085448a0007e858c738007e8cc45b0007e806c0d8007929a0590007e82a0540003ac6fdf01ed464f1deb35881310cb71ee81c2a0003f458c228003b5, 0x7e2fd426be28ac75518831466ff0b942419e7441a00f7e42cde5c1631cee21d4d0156910595f80362d87396392a5134b4ae406510000b5818f8a2b31517d05c9f1393de4ee2611b830480a0bdb286549f8bf509a0c519bfc, 0xbb80415dcc5c74910a200016a2f89f1393de4ee2611b830480a0bdb286549f8bf5818f89f6c3e84833e0b85c7845100603bbe78e922144000eeb42e9316b086063ed87c2a05f41727c4e4f793b89846e0c120282f6ca1952, 0x2dc778d6517bf05fc5b1c4076aec505a03e20ec0045b3887100064ab5676ced693388001e4a6a358001e4c5b4fc5b80069316a2f89f1393de4ee2611b830480a0bdb286549f8bf5818f89f6c3e84833f78c17784510a2a56, 0x2771308dc18240505ed9432a4fc5fa95382f770e12343fd684a26585a471000367c3c510003bad262d5f69d587c8c7326f1818f8a2b6cb62bb405f13e2727bc9dc4c237060901417b650ca93f17eb090678347701361d144, 0x88b085f90e176ae5025e64de2ee1b70657a20e82e6bf7263b1a86c0d97b43982eb62a89c438cc114775b8b7810da4f42ee9e1e0ec37d9d3880415dcbf1327091a2563397cc1d800632f24ce19c000fb4eaa3117c4f89c9ef, 0x6c001b3dce338000021512a20012624ada6544000042a0540001502a3b48a80004a50c43780000c2d45f41727c4e4f793b89846e0c120282f6ca19527e2fd426c0c7c5159f69d587c8c418a337f90906783476794807a7a, 0x89846e0c120282f6ca19527e2fd426ed03f6c2c431dd11505cd12bf23dbc5dc3d12a60eb2a69d5307d7819a6192c0468a0820e26c83800531860a815155cae2be99cc62344d309b27a0d86146734c000e803606c00337836, 0xa9f7ccb0160000fd1979c400116de49cc34c00025bb3ca4e502ce6476a19476730198de1c9ec05d6dc742ee9e1e0185ac0c7c51581d9bf87f085f6c3a89cf30eac0d2e109c0fc2d41af3871961dfbc72258be27c4e4f793b, 0xafa63cd2cf5076000c99a99ea710003191fa3f400517266838e22e13985b4a86102660018cc5b7e8b6ce60008b6868e2000dd3c3c5f13e2727bc9dc4c237060901417b650ca93f17ea13464ae25dd45ee164c266699311c4, 0x286549f8bf509b031f14562a70841d4177db0e8ea85c6dc12f326f10b2e4c7603bd81b2f6873037f0b4d144e5d63303343f3f647b7e8e357ef30451dd6e2de206b0b7f712f8e06f33fa4f42bba21041d841602664487e9c4, 0x76794b49907da3a31c8b6ad8041c0006576aecf290ec199b40da907000195e8bb3ca4a74666c6d18ddc2c8000caf47296505d7a5760694726dab4604b000195e8bb3ca4e51da80616a2f89f1393de4ee2611b830480a0bdb, 0x818f8a2b15382f085f6bb3ca5aff68e8c723b01b56945359e34aedecb195b56a0509e6fe169a2d8a7ec71a98574c0cfa9611a2580003b340a6fc2792709e0005d89c1ab6fc99800632fd06a8d5000c645d8bb00016432bd1, 0x75adaf30749d3b9ecc791e87c89d01bf201e788708b3158377020ac000ed45a8be82ef0a169a223cafd5052e23c001d9e52d7fa514d69509f960c7800d04195e88b517c4f89c9ef2771308dc18240505ed9432a4fc5fa84d, 0x286549f8bf5818f8a2b3ed8747561f2034622801885d4664cc0045b3ce374000b5d040154206576a2f89f1393de4ee2611b830480a0bdb286549f8bf5818f8a10bed76794b6c859d0041fad933cf8581c98ec199b0345ed0, 0x738a137a04bdb22b02c9071bba03ad894cf8581c98ec199b0345ed075adaf30749d3b9ecc7eeacb24ccdfc2d89c478276fd1383cc248827f7350840580a11d01d8006323cc7980016a2f89f1393de4ee2611b830480a0bdb, 0x458fc918c2415003c708b306233cf3233068121fe05d0968fc2c88d11a0005e09da7f6f8b108d00116c9905900114c2584b000ed424caf0960000f08d092000030b517c4f89c9ef276fb61d40c767949da865728f441de82, 0x87e49f7e8e3246a81623cc81afec378b733e420748ac1783cc46800008500798008593805e0008594a05600016ba08cf1ebda7b485f13e2727bc9dc4c237060901417b650ca93f17ea136063e28ad05df6c3a3ab0861f203, 0x7700185abed875030eeba275221b06e62d01da42b9fe9863a4003d17679481db5e739a09dc00616b031f14562a62fa0bbed87475610bc2d7ed71b56ead81950dbb996efa47696d3d00ea1d4b07d8bb3f3488d37f0b4d144e, 0x8ac6fe1fc0d875139e619f17d05ca99a284238c37b99da4b1091bd1d04ee01d05c785afc961d853bb3f306803d649c24e581783484c137bbe0291f63320e0018cbc9130260000b57842b05e0f3178001d9e52076d79ce682, 0x24eea18865817995069098172a60588b1000568588b10002c6219538504c9dab512802c4005e9c6c478a00002f46048f1320000852411e000c645c8b9000019d9e52076d79ce08dd24e6f600b585bbf5fd9087da756063e2, 0xc7041c002524563a4003b3ca40edaf39c11ba49cdec0733b4975bd1d04ee0030b517c4f89c9ef277031f14562a705df6c3a3aa17210ebf37f0b4d144e87e7ef7e8e3246b11e640d7f65843799f2103a4961d820ea7730680, 0x843031f6c3e1502fa0b93e2727bc9dc4c237060901417b650ca93f17ea135f14563aa8c418a337f85c807bf2166f2e120cf7679481db5e739b49dc153874f0b5fe62cb0ea424b079799811123f1d336f67a490b208c79a18, 0x6ac2a0b900f7e42cde58e1737b01cced24586df4c3d1d04ee0a9c3a2587614ee60d9fa00cf049b6e8fc2c8232f15a6490240460034c3b3ca40edaf39cd04ee0030b5114777963a2753837407696ba850ff5e1280000030b5, 0xda42c61f22c7e48c4078e11660c519bfc11cd588394025876011a9dd0012474cbc046001d9e52076d79ce08dd240185ac2117d05c9f1393de4ee2611b830480a0bdb286549f8bf509b031f14567da75458c3e4620c519bfc, 0xca40edaf39cd04ee01181106eaa88d756dcfb84dbed8737a03436ba752dcb62823000ecf2903b6bce73413b800c2d45f13e2727bc9dc4c237060901417b650ca93f17ea136063e28ad05df69d5842f4446e92737b0175b99, 0xd05835d16bf02396046e93eb69e73c6d3cc6e676f656d5a13c5880016a2f89f1393de4ee2611b830480a0bdb286549f8bf509b031f14562a705e10bed767b1b62babcc6814dfc2d3447ec71aba530c20fa9611a2234003b3, 0x744f472c0b1539b032cb99dc44b1d429dd0008c003b3ca5afc11e94d2a0ef06811cb0f4749f5b4f39e32835e739a09d168f770018468b1736a65c2ec0187b8b3d84fde5981d28b1000019d9e52076d79ce023d1fa534ae50, 0x7e48c61200fda48b0fd0b306233d19bfc11c215ab4b19a6580ef2495792786900ab02500002523e65800002307cecf2903b6bce70030b109f964cb14000195b36b99162001d9e52076d79ce3b8d7fa0811e94d2b94306811]
private def c_0_6 : List Nat := [0x5e6c20fac4be3858468ab1c0e5349ed5e2800000214d29a000a002300c2d5bbb74d2c99a0606107cecf2903b6bce705f13e2727bc9dc4c237060901417b650ca93f17ea135f145682efb61d1d584265b37671d8049dcc9bf, 0xd2ae434a772d9ad9aea0b100008c1f3d17679481db5e738ee0030b517c4f89c9ef2771308dc18240505ed9432a4fc5fa84d818f8a2b1538420ea0bbed3aaea331680de250027a05cda6fe169a27330fcfdefd1c6a636040d, 0xd2dd6f320be27c4e4f793b2a6fb4eaedb721b37439eb33cdf2f8eaddbcd9b5977270da57280c71e6582ae1a929b59b162e218e000022972c0001af1217702d6063e28ac54de10d13706529318118e31c003d1ca59fc58ec0, 0xc2dd3326965069985892737efc918c2415003cc70b3062c1467c454f48cce8bfc2e431f6069dd6ce67711d3da5b4f3f1eb33c8b0474b19a676cb05bebb4ba858800792a00b000016b031f1456062f2d694211c2d79dc6f2, 0x830480a0bdb286549f8bf5818f8a2b3ed874754dfa316363a418a330aa232518c70005001183e7a2ecf2936e076d79ce3b800c2d45f13e2727bc9dc4c237060901417b650ca93f17ea136063e28ad05df69d5843a0378ef2, 0x3aa2c5d28c787d0fcfd92785a07cd144e81ac40fae7fcc1bf471a0d19ca61e66c0cacfee25f1c2c2f3b66ed0374bcd588972424cb0389b27a5204d8007929444baca09215d43a5c89c4dc4b80016a2f89f1393de4ee2611b, 0x11fd801982c40005a9eb8181242bc21074fb61d67012e850ff43e26efc93d0e11677745880028008c1f3d17679481db5e7380185a8be27c4e4f793b89846e0c120282f6ca19527e2fd426c0c7c5158a9c2107505df6c3a, 0x7e2fd426c0c7c515a0bbed87475610bc21379532fb9bdb6fa9c86f16c015f66e8774bb40248b124e6fdf92318482a00798e1d22cc908315a4c1467a7a9468cde58343847c5fb3fc0e412cb900c2c43cf0b9b8a522dc7400c, 0x17d05de1654cbee4158a143fdb37686330927ac051372c4001af3b8cc42d61083a818f882e0bed7e03c63a7acbe850ff5df136000a002307cf45d9e526dc0edaf39c7700185a8be27c4e4f793b89846e0c120282f6ca1952, 0x2727bc9dc4c237060901417b650ca93f17ea136063e28ac54dd9e528420ea0bbed874f0b5f94001998b2c3a51370f8271fb4490b4d144e104c437e8e3e38584b11f519ca6368181264ab4e0e3393c0d8060006bcee3313e2, 0xca40edaf39c7700185a8be27c4e4f793b89846e0c120282f6ca19527e2fd426c0c7c5158a9c17842fb40612cd8db15ccba8d8198b7899640a6fe169a23f638d5d2986107d4b08d10180001183e7a20edaf3b800c2d45f13e, 0x2d45f13e2727bc9dc4c237060901417b650ca93f17ea136063e28ac54e0bbed87508463c3e09c7ee1681f345139881f51c6834672982c2f3b43ed030269044a479464dcf8a581377481213200114e5789b00008c1f3b3, 0x26530f2a1dd721ad3683a5018001d9e52076d79ce00c77008dbc680753991d403e7a2db8030b58420ea063e217c15c99654db6fa9c86d074bad32e88a3ba501f900f1c22cd3d6012c40005abed875030271a43f222651940, 0x82101c7081f61067f7e8e384f12ce493fb35224ec826c81558b1162000fd0b396200008c1f3d1767949b703b6bce71dc00616b0841d40c7c42fa0bbed874171e16bf018de043680752ea332162cb0850ff5df47c9eb1980a, 0xd9c008010000edaf3b3ca40335f82307d9634ae94dcee6f2a6c05d6f44030b517c4f89c9ef2771308dc18240505ed9432a4fc5fa84d818f8a2b42107505df6c3a0b8f090a1febbe8f93d63379803cb980a06b0fa1f9fb, 0x7db0e85f3b301e4dc2722438220a4f082000ecf2903b6bce701183ed7e0332c695d29b9dcd8c3da40185a8be27c4e4f793b89846e0c120282f6ca19527e2fd426c0c7c515a0bbed3ab0861f22c4620c519bfc11cd5883907, 0xd29b9dcd8c3da5b01dc66200c2d6063e28ac54e1083a17d05df6c3a3aa171e1162cc800424ba960e4b3679eb20e6fe169a289d0ff7e8e3246b11e608281afef8e06f33e0281b1081798cc4c23ebbe0040003b00c2d6063e2, 0x7380185ac21075031f105cd7f9634ae94dcee6c61ed20021be2727a20f9910a1febbe004003b816b031f10be82efb61d05c78403cb9c3e80e68891a985882b069098c6777d1f06f000ecf2903b6bce701183ed7e0332c695, 0x739b4b69a2c46623837bf20460f9e8edbd80421759d131c9ea22c3a40a1574ec6e5e24484149e8e82b013082000f262dc7d1580005ac0c7c5158a98be82eecc150131a2208006dd3b2b4a5306f0000301183e7679481db5e, 0x7cf476dec021105dfb42419e0d0c700c1328d041659a387fb322adc39494bf8820000185a8be82e4f89c9ef2771308dc18240505ed9432a4fc5fac0c7c4fb62743e84833d1a1c20682662b04d002755188317679481db5e, 0x286549f8bf509a54df69d542886336ad2b8c77c132ee8e7598611a9ab82b00000616b031f145617c4f89c9ef2771308dc18240505ed9432a4fc5fa84d002fb62743e3aa8c418bb3ca40edaf39cda5b4d1623311c1bdf9023, 0xda68b11988e0defc81183e7a3b6f601085d7084544177f85ca120cf3a26393d654cb27e8428ac1b4214005c63be09a398c214c2f2dd8da000c65fa0da178001e4b1914c298006d2db62f89f1393de4ee2611b830480a0bdb, 0x4cbba358deb7a3a1248b7b027d81a000632f25fa0de1bc0032a69d6cdda1b46e56c4e23b9eaf158000030b5818f8a2b0be27c4e4f793b89846e0c120282f6ca19527e2fd4268017db13a1f1d54620c5d9e52076d79ce6d2, 0x19e2cc70a7a002031b73b8075ba902b1b0aa2b2537725a5a134b35dd000d10a0d2cc8af1d48b733cc1cf30ac000f245b8b7000a1d45e8416e0005a8be27c4e4f793b89846e0c120282f6ca19527e2fd41a04d82ef0add1df, 0x68b557735d6c1a5b3f664506ba8cf64a0680034a8067679485abed89d0f9f902307c0edaf39c7a3b6f6010817d05c9f1393de4ee2611b830480a0bdb286549f8bf509b031f14563aa8c418a337f908769b56da423916424, 0xd8042175c177f9085ab0a82e509067a7a77054c1d43a0b9afc42eea40ac6c2a8acd3b2980160d6c80d0af322bf66b2411a98df570150020000f9e8edbd81b485a8be27c4e4f793b89846e0c120282f6ca19527e2fd426dba, 0x16b1380082307cf45d9e52076d79ce6dbd802084280240bb880100000c2d6063e28ac2f89f1393de4ee2611b830480a0bdb286549f8bf509a005f6c4e87c755188317679481db5e739b4b69a2c46623837bf20460f9e8edb, 0x17c0080780101808c1f3d17679481db5e738ee35fb99186e6f73e81cc7a51afc1ed2ba3846e5624e0a80000101808c1f3d17679481db5e7380185aebf89c00861b9b15fb3373e81cc7c0b4a20583da5756e0d6f800800006, 0x3e226c2c2268cc0040002a00c2d6063e217c00807801046ecf2903b6bce71dc127cc19b5d2ef11040001183e7679481db5e738f44156dbd80bac030b5818f885f00201e005b76933a8dc79312ccc049c1a00000c2d6063e2, 0x8984f9f111b27315a0c1ef2404eca0bdb286549f8bf5076d79dc39c0460f9b73d1018004013cc01e5cc1ac3e09d0fe084071c207f7ec2779d12c156dbd80bac8419f0682089637810c777403a9cc9b442b9a411330e51929, 0xdb6030006d3737b6daf3d10ca0180000176600b6cbb1e75ad361aeb7a39434ae9400cd734072c74bb4368a95004000016d9e74f475a37822add003000002ecf296bfd3d95404759cf8008003b3ca40185abed17d03210c3a, 0x81aecf2919f85bbf5fd908d26f461097084f12d0681f79c138430be27c4e4f793b89846e0c120282f6ca19527e2fd5c8b5e771a01d49a41139902bcc3946898ff1293e2a66336ea0b1a584db6b04600000bb3e74bade8ec2, 0xc1aee34ae80ee5da778560d9c0ec006cdda7b49d9e52cc1b3daee35d000a81a00016b031f14563f6ec18be543c00a8000b53bbb4f6900107cde1b8bd1db7b0811ecb752e8b428230002d5f6c3a87d139e61d5818f8a2b43f, 0x104003696d3466238dfa2c7679480300cd04ea5d103bd9bb3d13887978178003b3ca40180882707c6c9d483b06800369bb3ca408f41691752e881a03b737b6daf05e046003936cdd23b4800bb3ca5b09b5b91235a10ea35e, 0x94cbc44288d8de3ccaf0d1b02ae0118008b64c44680016a2f89f1393de4ee2611b830480a0bdb286549f8bf5818f8a2b3ed874ecf29006da7b48009fe429582ddb8870a2175449e97cc6f2a089000948f2085000ea5d1685, 0x89846e0c120282f6ca19527e2fd426c0c7c5158a9c177db0e8eac21002ecf29006d8403369ed210c228ee82337efc9188a801e8b05983188a8cde5bfc11c5c8378340bcde1b8882cc9b2c2bb916bcd5844a9940ac6f4ec9e, 0x6c2ec14c84fc1aed5c8a46cc0178006d376794803001d78ec34f008cabaffac92c08cdf378ecb74a13c00001767948036c2da7b4b5f823d3daf096655011d65b0bb053213f3039174b837788460460005a8be27c4e4f793b, 0xc03340378d040edd103b000225af3b80bdb2f3f660752d77400ac0001781a001767948036c2019b4f693b5723b2f3f660744dadaee85d9fa01d8654d3ae01c29d3cec22400001767948036c2da7b4b5fe9ed7995404759, 0x7bf15f6bbdc7ba47471417784d61f84282a71212683337f0b4721ea811089fb01c89703620c2779a550da3ce44711939a452ef538838007a2005d9b5cdd42beb038870baa05b8007a3965b50af0002b044b5e770179d9e52, 0x771963313a9d05991bc371ac1db1dd38870ad87b76b26fe0d000001767948036c2019b4f69023064f092a3f08b8a442f1c73ba0d044b5e1580edd4e82cc8dc4f66938142dd2fa5846da581036b20e08c003ed7c5030ea896, 0x282f6ca19527e2fd52897e458c6cb888e0ab28444800761951dc0b5054fb45f40c842700eb0a8874f889c45601e0ec2f2331260a8001bf4621f818a33636155e005e000f24ab03b001c0372001d84ecf296bfedee45af11a, 0x11d65b09e800c00011bb3ca4018066d3da40d365ba974598b66ecf770ec1af6540540c9e10be846951f83d38b905d4888b850224df8e4810b114c2bf8c0c4cfab0bc30018000327842f92a2917e10a0a9c4889846e0c120, 0x52bb41d2e9b6ffaffb7b86edc03380651d68ea013bd1cc82d5f68be818774eac3a7c42182bc562804c8df9c04630907498e42ab48188cf4667443908c97328c429c2b9208c006e4ed80300000176794b5f82300da7b2a84f, 0xc00a800002753a09bc006767949dab5e7320076139bd98a57683a5d36dff5ff6f70ddb806700d68dc749e640460c9e12547e0228eec5c5227b08c40a0409611b107046000013a9d04de0033b3ca4ed5af399003b09cdecc, 0x38572406000046009d4e826f0019d9e5276ad79cc801d84e6f66295da0e974db7fd7fdbdc376e019c035a0277a2dc749b6a2df990193c217c951f808a3bb1720ba910547b20525f0406fc721d2202fda5a23311e08c0001e, 0x4600001006002ecf296bfedeed5d4b5e04fa0b323997a2de36139bd98a55d46d074bad34de5170cdffb700ce0008c5abed17d030ee9d5874f88430578ac500df9c046231e120e931c8556903119e8cce88721192e651885, 0x54e65af065722f448aa9d6ba3d027860054000192547e0228ee9fe428a4605060000ecc5ac0c3ba2182b8343fc13c000b5818f8a2b3ed87475661c4e87cfc9188b30633081a000d0198800ec1d84a772d6510540003291a, 0x2a4fc5fabd30940a0b8809945464448008b6024048008bc024048000642f9f6bdd1f295148bf085105de145c84694401006002ecf291bf1c885a0401c347035e6905316af09319209e0000100cd00de3413a2cc4019d9e52, 0x66a46140f909f02992218823050df81c845021e6b4b81a62cd4cf21ae77856000004019d9e5200396dccb5ed040c92a08b522945c8e711307042797e11215427800064f085f254522fc2141538911308dc18240505ed943, 0x286549f8bf509b031f145682efb4ea855dba029198314631821f30b85a68b7eabfe398241b0b7000008066806f1a09d100105596dd9e5200ce65af391ccbb3f38ef2d31b8731251064f09f68be846951f808a3bb171eec17, 0x2ecf29671cb7bc9ccf2c6bce4767e651582d5e13ed17d0321085c3bb0e9f10861de2dc1a0983832787a2bc7806f0ef60523ca2f1f80f0321380c8000080640c8008b68787a00016a2f89f1393de4ee2611b830480a0bdb, 0x17f158df9c07e48c61200f31c1f90a8b306233d199d10e424e5ccd810a0d0518a0278142e4bc03820d0002524040d000002760ddf4902a00003331680dc2de011bd122aa75aeeb40320640002a00403340378d04e8b66806, 0x7e2fd74ae94004ecce11283e2d2c240a31582b00045b1582b0003c726c8be790ac000eecc30a30000080301975bad1bc682744ee1af065e19a574a3b3ca40ab2a59f722f4766b90cc6457708b57da2fa061dd3ab0e9f1086, 0x7b650ca93f17ea008033ed7ba48a0bbd3846945dc35e0caf45c866375bad1d9e52d7e6fd18c5d2fc16c04b0c0ea2b10dedd01587127aab0ea000193f04a8a45e145c8511756ec360502f8a9c4889846e0c120282f6ca1952, 0x32de01500200ceb75a682745b35dc35e0caf448aee176794b2a65de18e42cfb5dd2ba51b56860680c9e13ed17d08d2a3f03bb171eec175230a07c87587c390f512f054000193c217c95148bf085054e2444c23706090141, 0x6495148bf08502fa0bbc28b908c721ea25e13c0000200c065d6eb46f1a09d13b86bcecf2965172399784ecf0caf448aa5106418027bed17c951f808a3baf7548c281f248a050d2430520c91a9578121a59f18447001a000, 0x3d1a54150000540080301975bad1bc682744ee1af0657a24540600176794b5fa510640d1e10be4a8fc1aec4c52222e1411b2a706224120282f6ca19527e2fd42797e636154869710ebb3d0db910e5b081a0008bc8403a800, 0x9f67535b71105a1787ee90680022984f09e001b3d8d09e0011a0f3bc20d000019770d7832bd1004019d6eb4767b85bc115d04e881503416afb6061d5874f88430bf8ac6fce02316360c51985593c885e0093d25ba9afe94, 0xea0005ac21818fb61f0a817d05c9f1393de4ee2611b830480a0bdb286549f8bf509af8a2b1d54620c519bfc2e403df90b3797116120cf1c221a1d00200c065d6eb43ba228153b8018ecd8d85593c88446bc08de24caf034, 0x466ff2120cf3a203df918e10c17210819770d7832bd1004019d6eb4018005d9e52cc79b9c9b500ae04361654cb2420fd1fe1b57a53800c0002d6063e28acfb4eac3e4620c519c3a770d79d9e5293c884fd3c0ca824dc9e63, 0x770d7832bd17679483aedd0145108a564018ec32a39342ad000857e4782b300810000011578ac00086008668cc8e880800016a2f89f1393de4ee2611b830480a0bdb286549f8bf509bb741a417818f8a2b3ed3ab0f918831, 0x76794b2a5c942a1c9a00851856d6399080ea0001a0b5843031f6c3e1502fa0b93e2727bc9dc4c237060901417b650ca93f17ea135f14563aa8c418a337f85c807bf2166f2e22c2419e0640100662a384a988675bad0ee88a, 0x62a33d19bfc2e40d0081c23b21d5d8663018e4f2c928ac91bcd480c0002d45f41727c4e4f793b89846e0c120282f6ca19527e2fd426c0c7c5159f69d587c8c418a337f9090679d1842fc87098e770d7832bd1004019d6eb4, 0x830480a0bdb286549f8bf509a76400e54cb3971842143836ec0800016a2f89f1393de4ee2611b830480a0bdb286549f8bf509b031f14562a621a0bbed87475401006032eb75a1dd115085dc35e0caecf2943e4622a212031, 0x75aecf296bf72642958e63760c5f2e99c0ac2689a0340002d6063e28ad0fe10bed874f30eac0d2e109c0100609c240331fb770d7832bad76794808393cc6ec32e9f93867cb804c3dc8144500100002f89f1393de4ee2611b, 0x237060901417b650ca93f17ea1360bbb86bc19400810781b740503609e5441a654cb3971841feb76040000b517d05c0513e2727bc9dc4c237060901417b650ca93f17ea1376eefd7f7031f14562a6f09dc35e0caf4401006, 0x7f654de135e76794b5fb91210dac560345fe671135002687f42b0a0e121401a00084e2d6063c2b779084d0562680d0000b5818f8a2b43f842fb61d3cc3ab034b84271c65877ef1c004018270900cc7ec5f13e2727bc9dc4c, 0xa20000100c03e2d6273ed8746fcb9bce818f8a2b43f842f30eac0d2e109cd10197702fa0b80675bad0451dd10d0b4082981c65843304f2a3bf78e04e120f001b13e2727bc9dc4c237060901417b650ca93f17ea134fd9f5, 0x7926283a80016a030d10be82e0640100675bad0451dd818218dfc2d89c07df6c3a2e6f38082987c508471961dfafec270900ccf09dc35e0caf4400bb3ca5afde004f069b0b28e9b214ac42b3870a24d29b0ed068000022a6, 0xb77908e18850002d45f13e2727bc9dc4c237060901417b650ca93f17ea4a6063e28ad0fe10bed874f30eac0d2e109ca9c17770d783280200ceb75a3b3ca5afca895010b9602b9f9acd9097f8850007043aa085fe2140045b, 0x3f6198b9efd1c6f304840d79cfee25f1c2c25c2138105307d41a12910b30d131c3ca2e448436b33fc26331f10b02800800016b031f145687f085f6c3a7987560697084e2f89f1393de4eca980200ceb75a3b806c214a22ff, 0x6940c0df13825303613bce376a351340a1a402f2c034000065dc35e0caf440100675bad1d9e5216afb45f40c842228ee9d58751309f4177c42188d9398ad060f7920276505ed9432a4fc5fa84d0186fe1681f3451382743f, 0x251963861ec7459901a000064fc1a5a8d3522fc000327851706900bcb0268000327842f92a2917e10a0a9c4889846e0c120282f6ca19527e2fd4010067daf749145c1c505e11a51770d7832bb3ca5afdfb01c8ba8cde6c2d, 0x431960f615dcc8f35d101ce18fb9920da001088141bf050000193c217c95148bf085054e2444c237060901417b650ca93f17ea008030197daf749145c75bad0ee88a770d7832bb3ca5afc1a0e45ba0a18dc363850284d0bf, 0xca2e450b36b159c26801771e53c85f8004a20c92a2917e10a1f68280040180c8be7ba489d6eb43ba229dc35e0caecf296bf8142686d0bf13400019254522fc2140be82ef0a2e3ed4a2065dc35e0ca008033add68ecf296bf, 0x2706ede722651a4fe9395117e5e12b980aa1c03720bf000040193c28b82f9f6bdd1c495148bf08506fe0442785b05c723f6846944143e48084e1e709a44c065dc00200c4881981c79b034dda8d27f49c1a3add68d79d9e52, 0x6705d1a527228a341a02a6bc195d6eb476794b5ff00cb1b934a860d299915e2561045baa80f61da0000809a4a20c92a2917e10a1f68280040180c8be7ba489e145c1c40ce0bc237706fe168e47c9021fb01c80903613bcd, 0x7962651a527228a346d0ed4bf9915e0821e8375b8d9c2f049ab78bd012000080327851712a2917e10a05fc5d5bbc704d4361320080301917cfb5ee922770944140b42a7121e9c4c237060901417b650ca93f17ea0268cbcb, 0xd68007320826e3a634beea6d5970080000540080301975bad1dc0104a20c9e13ed17d08d2a3f07a622a2e3dd89905c19a918503889111b2a706224120282f6ca19527e2fd41a0281342fc250b404117404a315bb4678e436, 0xa4f58f28814722858398ac00f5fa803870a2594516a0351218410bd17e532425fed500f0038003a00f01e0008bc8285f8008b6f24e30bd00116c970820000c85f3ed7ba3c0326700540000482a032ee1af0657a2008033ad, 0x501832c25f040f34dfc2d811034151bb00ea34038001b4944193ed4a8a45f84280500080301917cf74913c28b838819c1775bad0ee88a8460d004bb86bc195e8bb3ca5afcdf8e47c9021fb01c8090da06c27466f349f980, 0x874030df84e063086273cc2e7040b84270040180c8900cc219d6eb43ba025dc35e76794a61bc038270f28e70723c2732eeae0da5804800020065dc35e0ca008033add68ecf296bf4a20c84d3ed17d08d2a3f07baa4614122, 0xd7e065dc3ad6bdad03281000e2d4063ed17d0321088a3ba6fe16ebd03e68a271d5874f88270662e7bf471bcc8ac0c6083ce897c70b09538be5c223c27013b740505710a13f2c1513fc671042ff00e000038b5818f8a2b3ed, 0x736e97666d052a0040000100fa78043d1caa008033b5012eb778e8053a0240000100fa7b2a80876794b5ff596c3aedc8ebe360e4c04e5901200366e52727b09c8ed028fb7b81eae6f9a7b523a2e75b8c04800004019d9e52, 0xd67959bfe95d29b9dc86cdda0e8b4f36e4242d458c0c00c25c030007e8328749e57da666108df87d685f90e100c00008837eac0ff6c686004001d9e52d7e0040100600fa7b2a808eb2d8404b5ec1aee1ccb7c08db0b5def1, 0x7a22c35c011235d58ac6d8d27a18630090000075fef977000b5aec000c1ff78e56d2ba5003b9cdb3a7803000736dab49007000004016c0d7fbe74e0065f243f2b695cf7a51b50060000075fef9d3994c1f6b5d80e6d7c90f, 0x75fe9c771b85b5e806ffacf5967ad9cdbb6969e59e0d000001da7b4b296bfcc2e172a6a897c0a8006b3d64e140c800738b3f4f010000005e88b002246bab045db194b49e86d7e31b5c15801800000bacca5afdcc806, 0x3fc7561d44c27cf882b91b27315a0c1ef2404eca0bdb286549f8bf509a118dfa31151090c72034580c467a330ba23837ca60a24a1ed1350c52b42f8004a47dc2880016afb61d40c7181381e0790d017ded0460009490583c, 0x37e3920401c81af34ca98b1a00d0000327842f92a2917e10a0a9c4889846e0c120282f6ca19527e2fd62e3ed7ba38b7566cce0128dea03090684de073b4a1e40045b3e81cc001751fe1880038cdd59b3380b57da2fa06421, 0x4667444706fb8d6f17503b0000c92a3f04287f8f599e52307c2f800003aff5a94bdd59c34aef9021b4b3069cca6ee366834d09d6dadf72de1a47676b36ffa002fa51064f09f68be846951f82148b8f760ba918501887c879, 0xd7fbe4086d2d6a52f3069c771ba9b535cce19b01a0196ffbc4db83b06800000ed2d7fbe74e653d05a45d169ed54e1759b7fd0017c5a84617d0321085c4287f8f599e37e700eb231150f891604d27105a2b00f3d20ee02a7a, 0x18040013b8da7b6dd72c2d81adb2a69dcaf9876f69585743b57694eeed87756965d8dcdc9684d96e89cb69e0540000080277194b5f806d39be75a94bcc1c98086d2da7b6c0cb7f719bc4db82a3a99ec1a01000000401006, 0xb7a340432cc327500430000088e0430005d8e48428000039857639272db436883b064f085f2547e0850ff45c82e0cd4886fa108f93de32040a6072079000569a186f0002d4670c77db0b61f03b001ba9b565406800000809, 0x282f6ca19527e2fd42689a87c7ecd12f3562a9f148b10002d5f69d5818fc8540e145d7a84d000711b6928832784fb45f4234a8fc1e9a8400a850ff45c7bb05d48c281c43e6f522e169b560840781c391e690062ca9cc5d2a, 0x738008b4e95db5a735ae61549951b5398d30b2790086721ba75517610c00001388d3e2185abde1622f9420054287f9ac0bf8ad11ca9886000b89675bd17e0005abde7da2fa0628400a850ff35889905e2b11b2a706223920, 0x3ec4f89c9ef2771308dc18240505ed9432a4fc5fa84d7db0ea061db04812c6d20709600229d8f1b400337a96194000193c27da2f92a2148b8f760b8335225708ea4b23d788fb639a5a35463000002381dc680dc3bc756e9e, 0xcea04258001962d45f13e2727bc9dc4c237060901417b650ca93f17ea136063e28ac54e0bbed8750f8d21fb34528c6f9d91da00158af31b437c00367c24368000b517d05c651f6818f8a2b1530978802580016a2fa0b8ca, 0xf3951cc2c9e40e4374ecfd0c215ade5310da634637309631800695ee5bc00169f18c2d5f68be818a1002a143fc7561d44c27cf882b8492364e62b4183de4809d9417b650ca93f17ea2fc6584b1da6fd18a154120c519872, 0x4a20c866bc27e0a110a1fe52224a2e06fa109ed3924b9b88e42580003c248490001c000b4f8b57bc2c45f28400a850ff35817f15a2395316200000b9609794c25800002030156da012041d70340044eb56b88d3ce70b4bb8, 0x7bf15f6bbdc784fc22e35885054e24417684219f745d044a6158c2d067468780220005d46c8860000a80480c0200089d69e7385a74aeda770ebb56b8806831b60398593c81c86e9d9fa19adf72d31a33783730962183f8b1, 0xf21e4000011c1bc73136a0ff9ef366610662d5ef3ed17d031420054287f9ac1d582e26a2b43e87e7eca99a28bebe0faab1530368430001c00c866bc217cfc10a1fe044a462e417a108f93de32040a6072033000fb4ea896, 0x6cf37c630002ea424588001c02d5ef3ed17d031420054287f9ac1d58981e02bc5623654e0c447240505ed9432a4fc5fa84d12c6fd18a03062b4919dbd0ba37416cb1134000700b57bca44c29f99362580001e0f01e0006ea, 0x27e680630cb0000040169e10db03406f1cc5b9c3ce6c6bba433d35c059aa9beac91341e4000e0134944190cd784fb45f4237e0850ff2918b8f760bc280de2c432028a108f93de32040f34dfbe48110120693f3403184d000, 0xd801e73deeacd8d748789a59232c5abde7db031ac2913aa1e02bc5612c6fce023140689c18a330ba21c4d8790003812883219af09f68be846fc10a1fe523171eec178501bc588640514211f27bc64081e69bf7c90220240d, 0x76f79f68be818a1002a143fcd61489d582e1e02bc5612c54cdf9c07e48c45442488e3a4c704d1c2bd418ad219e8cede9d17f82306edc69476dd371282d920426800003a7087b8210c000008e0dcfa7801662de3a0370886, 0x74e0436fe3640000210ce5426ec009a0007039c0040409d1697701344d251064335e10be7e0a110a1fe52224a2e4170df4211f27bc653300504d0003805abde0b8a1002a143fcd62f609a000381c9396da0e54658b5, 0x75fef90caf45daed3db6a936066072212c00001d7ee735ae9edb2104003ac0540a8003b876ba01d267e0820a80002a0139f1c4efb012000156da018008048102745a5dc69e73812f7387909b983360d972ae4b60009, 0x9bb676324174c10400041ca4ee1daef10ca02741722c7ba7b635e848213400001770ed7406f1cc419404ebfdf210425ef3733a5f28b5d08200000bb8012ed432e62de3a0015652d7fbe42084bde6e674a697d2ad772b009, 0x1ec80c708b31f06844f8d6bfa034003f46323586b0004a48307b0001147750a1fe0f2366ee0ed000fd14a0d9000f253b879000047ab6d806fa181feebd27ce80772fcbb945b97360d20fc000e678413400009d6819420e52, 0x54092c7fc0d8c109ef244b39c544a8316b461d4068007e764c7f800002380730fb2060f80400907e6c9dc041235b8740002d68047068edd82e481667a21fa701bf56db1a1b49ee4e00034ee88a7bd031ac0572806fdf900f, 0x1f6398268f71dc3f892009d68774456d9082ee00701101009c1f0373644681ff56005cbf06ee1db0850ff0edd01a4f436ebd83b9f9b3920d20b0ac67a033b48069ae19afc22e3dd37f0b472291850570711d220302092efd, 0x3e41d4e935d1fe3b44200000892876800467b4e4708f1080000f0840d20000080d7a20275a6d9771be75fe57d2ad874a75b67800ddd6e9745c3f41718de2dc1b5034ac1b0154d34725b40018000839480800673203800001, 0x1dc0047b8fe24813466809d681076ce8274583430069d2ba50ff2144a2a45f8428051171ee8e201af44eebb82b892c8f28cbc4080051f637e391f24c4810fd94c4048c109c9c13f900234d488475cc5b2ee540692836de98, 0x3fc1834a084cc5a0370e84ee5bc07fbaeda7b9f493906fbbab606a773223ef0f27196210000e61dc3dc8195575c33548bf08508b85a40e37e0bd831d24676ec47edd3b32a4478007a20d34c67b6ba74f2e8ff0003ec730e0, 0x4a2035e89dd115b6420b6a6b82bf602143fc181bb3ae425b4f7388f73309ef0c08a466fdc945d823b416eb528a30d925ea74dc1be841010003ec7704d1cc0062e3dd1c4035e8809d68774456d9082ee3413a2d9b8374aa14, 0x19aa45f842801a774456d9083b4f73886d7e215cae52caedd90a1fe42423f68427a69023539bf0de0828427b202001e880977021728ec072a1fc428001f63b8268e000239804eb4108dc749bb8de3171ee8e219aa45f8428, 0x3fd785170b481c6fcfab06811908808001f63b8268e68b8f7471009d68774456d92039c10a1fe0c1785d708fda623c0000101af4404eb4082405d765200c52c808001f63b8268011cc40404eb4108dc749bb8de3171ee8e2, 0x6ecebb426e774421b5f88572b95f686c04287fa9a6a71961be8423e4f78ca6200a11e0007300111eee0426f101a0275a1dd11594480ebf733a7330e606ffacc838001f6134730ee1ee5562e3dd1c433548bf085194b2ba14, 0x76de60d3ae4b3090a000c65e4bf468e424000017a203804eb408201a0914bcba41c0000101af4404eb408241c47e5200c52c4780009a398700011fc41c04eb4108dc74988fdd4ee3788cd523171f825101a77420869, 0x13ad020b7101af4407376d08e89dc6f1db3b6f65d23724454000fb09a398aa8fe1dc3dc9225119aa45f8428051171ee8e2d69976f0a2e169042071bf1c87d54c5bb5febe86f10921474a8b85934c735281282da452c090a]
private def c_0_7 : List Nat := [0x6c0db3299180003987d8ee09a3fa2e3dd1c433548bf0850154052330b20c213859000398aa8ee1ee491d125119aa45f8428050774456d945c2d20840e37e7d4e95bb5febe86f109a2e164d31cd4a04a0b6914b0216400001, 0xd2a45f84282a622b6cbb8aff1b01091221989e2311424cb852596a0420000212624c0008f244da0b84a7126000c648610c0000854f8210003ec770e624800466a917e10a1eea513c630891c6c0c848c003f393e48c00001, 0x3fcf44070cd0d248eddaccdb2105bb684745ba787834d2ca45f84282a6ee01090c11a060931bc625606b71140300018cbc99564980045e4404300004d1c03987f0ee01a23c83e574280275a041108dc5e880e6eda11d10cd, 0xd260d34b118db2228eebb8de2e88856e9e1e33434a51522fc2140282a717091dbb3ea2e56640e8c146517138810c51e5c0437e5a00c1f61e789c8a59d4932080c0001cc5547f0ee013ad042371d267744500d11e41f2ba14, 0x398819552483dc7700d11e41f2b9fe4280275a041108dc5e880e6eda11d10cd0d2774456d90b2060ec928b772017fafa352696be818000398921551dc3dc268fe0820275a0846e2035e880e6eda1047907cae850ff059, 0x1af4407009d69b6420bb8109bc5b8e936eda1374ba2e1e06328e9bd800b1cc395dce060000e601a23c83e573fc85004eb4db2104423717a2039bb684745ba787e93068ee3789dd1144288a818ca8e63766e7da021842818, 0x1c2484598cfbc274569059b7745d7d1090420022dbc90b2164001e74fc8b2e7859000380730f720655477392da3b2f5fbde6b115a1d40c37f0b62718512d0fcfdefd79926e06b107f66e8ec97021391490ae12d408400001, 0x35e8809d69b6420810da6eb8080001c0004770f71cc3ec819247700275a6d9745a0b78ee9e1e00c0c3de6b11582e40c01a77445041d7ee4b2becbda3b410a1fe72a0eef1e540af4d3538780430f87498e7e48c61200f, 0x92c5dc080001dd0fa5c4c039223c000e01cc3edef3587e403c708b3bc2210000ee1cc5547f0e07bcd622b1538181661f1fb344c416e2a057f8902c8001dc380730f7206f79ac456875030dfa311d280c18a331181744d859, 0x1dc00c0c40c04394c2be9c01af4407009d69b65d16826ecee378f06d26f79ac4568747744504110ce089965dce1acc083ae4287f9bfb99da0e402c88487c13a1f83c85a07e2706881bbf506bcc2e112cdd42711e1c02c48e, 0x8ad0e806bd101cee367ee7724ebb4e03420e8edbfe86d67ac9c69d3cba500dfa3142a82418a330e419d4083c000dc5bb68404200000803013ad36cbb8dd2e8b8370fd05a4f78821d3804373ed1032dfc080001c00047b8e6, 0xb1a1377bd101c087668030300f02cc51cf60f000041013ad006bd101c04010ecd0060636cbb8dc3a001e390077951d7375d24160000ee1c0398008f720600c0c40c08204306a140b8f79ac009d68774451febc615f4ae94, 0x13ad0ee88adb2105dc010d9b8374aa143fda52f18210b1a101e6801feebb73e920b30f901a274620c51985d10e26c080001cc3f8aa8e07bcd622b1538186fcd11fb57ea8185adec481640000108204306e95013ad34a00d, 0xbc60d3738576c6e601e021dd2e8b878030003b8700e60023dc81e57d2ae55ef3588ad0ea063d1db3a0b3dba2d9e5d8a06a937e8c50aa090628cc3b8675020f0000e01cc004771031ee00c0c3de6b115a1d05c818035e880e, 0x705a03708464622a018a2e4673084000e00017c5aa8400a850ff1eb33d79806800cf8e277d80600038073001013ad020bb8db2228ee80d7a2038018187bd0302e3580219474d806d800b32bedb0fee574aa143fce1920e94, 0x1c0400c60508c0f0b505837efc91880f1ec6387083150a0e2ce2338541a0940448d0038003191d61a0003197e83702c0007e8d101e0008b6f24e5018000f253e010000380008b57bcd622b3ed3ab03004ec5d8cee34e2d4, 0x14c0601c24b1041cc2203c0b03419fd9c3c461c96c0f0200022da06088000008e077001804eb4db3b1b6d6c56e59ec2a3a30825a76680dda02174e382d01b874c2d4d582d5ef09a7da2fa0605c5080150a1fe6b07542bc56, 0xf258c81d03a0000ea8715455c0e800792c6455070000944193ed19aa45f8428050f0a2e0be7ba388ff214dc210404eb44960f0b5058bc33c0e6ed52f2f342c000064f0a2e0be7daf7471214013b1b62b72d301075a010, 0x7da2f9f80054287f948c5c7bb132140e21f21888d953831120901417b650ca93f17ea0402c1a60e0074f8a00079680e9189b38ce8070004a20c9f68cd522fc2140287851705f3dd1c508f5a03c2d5786ce4f045c4b60803c, 0x729041013ad1dc6da00db642a6ac2d3b1b62a416e4e8f6680dda02174e38cd3e039bfef100c000008060a80275a6d9d8db6b62b72746104b4ecd01bb4042e535a9a71d76ac771a633de617059b3406e101c0c866bc2, 0xd8a019dc03736195f4ae946e5a4b7880ddf2ef1caec000c00004ec6d8ba574a3723600df5669e01ae5842ed001a000008e0d9a10404e53d38b51bfed00be2d5ef3ed818850ff1eb33ca442b84912e4de1f3f21c22cef380d, 0xe40e696480600000762ec6d6800daf06576bbe74f006ca595dd36952eda5374ee7757c83642c99bc018000036bce45ca6be1980180000101200c036bf5a99441fb9976800c00009d8db14032412b001800001ca4027633ae, 0x6d9a0330065cae7f90a3de8181721d3580f17a62b05712c6fdf92311510903f0e1062b4867a33012ff049db72e4f00b6c8d250034003c98b675c04800006d7832bb5d69b1b62806d7f94b2bba6d2a5db4a6e9dcedc9d5aec, 0xaf1584b1bf463091018315a433d19dbc0121765702bd908b04713301c000268e61c03f801b5e0cb95cff21476b98006a5119afc22e0cb52222c37d0847c9ef194c8014034000e01dc3dc730fb2064907f155006d79dae7e, 0x714e636401000000401b5e0cb95f4ae9400d949d23b5da3b9f1ee9e01ca9330669cc338b5680e0003807b8e61f6490aa903d9fb44cf1eb006d7832e57d2ba53739fe428ed406b9a98398b402eccd232f70b5d7bd031ac078, 0xcb95f4ae947a20f066bf08b8f75488e2bce9d476d08c6e5acfb63b07e000770e62aa3f8703de818d622b1530650f8fd9a25c8bcd58aa7c520f0000e01cc3edef3587e403c708b3bce0c8000e6508016f301d000195e8bb5, 0xd4a042c00009a3b87d8e62aa40daf3a619afc22e3dd5230a07104184f021821bf8ba5c4f4addb410d8ec9d1b92150000fb1cc3dc7725119aa45f8428050f743222edab041e69bb300a342080009a3b87d8e61fc382f335e, 0xfd0ac854000398770f7ca400daf0657a395f4ae9474c0d1c80104287f80ee926b7a59b9bb5de2e01d25e62dc778b003f0a90321d0570b08c4271f9120f001f8001dc380731037bcd622b43a8190fc189bf46685504872, 0x24ac390fdbcb3c7641f80009a3ec730ee1c06f0b68036bc1972be95d2817d288cd7e1171ee864082a461435505109d46830624f2e790f31e546a938ac0e0000730ee1ee00daf0657a30321d0580ae8c4271f90cc241e005f, 0xca4f4729e9cd6b47b30b90d9a7accf01003a0ff6983f000398770f709a40caae52006d7832bd1cafa574a3a6068e40082143fc0774935bd2cdcddaef1700e91c3eb207e1503803c19afc22e291850d56f3a2e16901e071bf, 0x19afc148a5301c003286d9d3dc532be5915ee51c9e8c01a00073006006d7832bd176b94b2bba4d2b0af4a00e74c0d01763dd3dab41faec734e7b69e7eda4db1c2d0eeefa14f599e01a018000011cc00daf065c7b95cff214, 0xd01a0b3de8bdc2a1002ef25340350a1fe01cf7a060466b06fdf923115109007c5631c38418a2e19e9e919bcb05cff1a80060003987b9031fc490dfa27462a10028656fba845fe6003aa29225a14d3760b1aef0ea0b8000e6, 0x7e0003280dd68badd23a7e45b476582e05c0039d6b47a2eb75ab9ad80e41c9ed0ca4e9017000db24e97580d000004700f72063ec730fe2aa00daf3b500dafdc8e53d39be75f69e76ce4ef46d0747c9f556606fbacdc3ef1, 0x4268ee1f6398700036bc0181706501ae9f41371d26ddb911dd114f4653b9a069c9729e9cdf3a59c8ba46c0e1f2bbbad67ac90a1fe71b9872ee540be1c1288cd7e1171ee80e5230a071122358106fec27667022089bf, 0x1f6134008ee1ee40caac5c7ba38866a917e10a001b5e0ca0180683f09795cff214da4e9f65e826ec0b9b8ed3e22d85d23d1db7c88ee88a76b94f4e2a4a3ce2af0e9d45c2d080c0e37e0bd834084508cf21088dba76652854, 0xda5b4c07070d4fb1e5f6541003905a0202fc7a58dde15209d82acbf24609aed00e0003f8702985898dc400001cc3807f1551dc3dc921ded04195e8bb56e01bf42d0847c9d3194040144fc9c48081c6a4d2b134a01c0000e6, 0xd30a0710280a82c40733d2da6f05b357a11045f71bf7c80720440479b036139a00e18cb1e13f100a367b86801c000021461000000223d0e00007d84d1cc3b8009032aa94466a917e10a01445c7ba389af6cb748195e8edb, 0x818d7a1f07e31cfc9188a88482108e0315a433d19dbb126bfde005e1bc4a09ad170a8000268fb1cc3dc770e01fc00daf06500c035d383fd97b4b6984bcafa09bb02e6e3c45b08196fc7f90a7223ba229288cd7e1171eea91, 0x8966ccb84270da7786f2ccbab898a280e0003b87b9242065547f0e06bc4721d04e0caf452819235266a8ba3f34c83c3692827e13c368001cd206a2d3d0da2889e06d000380008ee1cc3ec7b9242065542e3de6b178e2b43a, 0xda1bc5c3eb3d64df4068000023f87b8ee2aa38073006006d78171dd11419406bb574fc8b413716eda4c1fed3097b2f69657748850ff00e7bd0302e43a6b115af19536c015f4285437f0b4d144e87e7ef7eac47990358bbfb, 0x7a3020181bf466855048720cf2d40700000200daf065df38f75f80d00000401b5e0ca0181700eca5afdc8e53d39be4068e574567f53ecdd9ee35bebb6d50e8c0300000203b296bfdf3a7001b5e0ca0180684b722ed7416d1, 0x1cc00daf06500db01e8e574287f80eedb71a0f02f83c0003987b8ee2065576f0036bc194036c072795cff214ca4e9866bf05230a0072318c10f90f82f61c8cede081dba7665000e000398818cd522fc2140036bc194036c0, 0x1c041b26dee0198b7238acedb9c07000006d7832806d80f45dae69cc61fdc5010000380730036bc194036c07a2ed5c9b90ca595f6681074ee9b4aa143fc7accf6c6d28075b56dbd25bc5c3eb201cf782e03c6b17a407000, 0x721b37641eb33ce600ee92020000770e620600daf065d7f95cff006d80f4419c0c87415c3c01089c8558dc9b0200007d8ee1cc554700fe7bcd622b1538181e21d6bf01f3021f1fb47c6897c1f51b4a6008000006d79dab8d, 0x2501cd19a817f818cb94819106601e00009a398700fe33c7af5fbb503a94466bf08b8a444586fa108f93de32990028198001c0399ef05c6b17a40e8001cc00daf0657a201b606bfcafa574a36a3fc851dae62de21fc08669, 0xd24dc36dee73fc851dabde8181721d3580ae1e22b03c37f1382743f3f6199e64c01210357c2627805c2f99d93f25af2083c000380730ee2063dc7f1557bcd622b43a81800daf3800cb95cff006d80f461f2154622a24d831, 0xcaf44036c0d7f95f4ae946d47f90a3b573ae7b73e92720dc3669eb33c0cc1e25119afc22e2911170a037953a109ed310209a46fc12408ba71818703c0003807b8ee206554730036bc194036c073af475fe57d2ba51b539e, 0x1dacc0869c05995b3069570fa5378b6acf60380000e006d7832806d81aff2965774fa574f6add28041d339ddce04000001006d7832806d8003b4e6bfca595dd3e95d3da500839d079b9f4fb8001c000268e62aa3dc01b5e, 0xafa622b04637e8c407a15062a2d19872934766de5bb5f80340000102003407006006d79d3ba45a99441e00001a03801b5e0ca01b603d176baff2965774ee934aec6ca3a51d307fdcee740800000200daf06500db01e8bb5, 0x39474d82c020000068036bc194036c07a3b476839001c000008e01ee3ec731032aa00daf06500db01e8bb501a03808653d39ad41e652729a7b536d9114774166dbca3959c3e954287f8306f1d01a51ef40cdc2da9ac0ef, 0xca21fdceee774db18ee88a3fc851ef05c6b178c1f80000c04001b5ede9bf9d203cca40f000001df3a7001b5e0ca01b603b57260f32b10f548e36c503c00000daf06500db01c980d7a3a574a36a481a337435bdd3a181e000, 0xb6a1c8f1854b7617c001551cc03801b5e079aff293a40cb95f4ae9400db01e8bb5ca21fdceee774db1866869d68774ff6dd2792fc258540005d45204b0003807300101c00daf03cd7f949d26b40cb95f4ae9400db01e8bb5, 0x4280345928a4e3770b2d52aa35d0d99a95c0b8abe8600001347d8e61c03b87f10319aa46213dd8b83892880e006d781e6bfca4e935a065cafa574a006d80f45dae510fee7773ba6d8c774451fe428071f70e4684128bf215, 0x115a6cff2144e2182ee17d07a5969dc7fdba0f4001d007a0f4000e62aa4907b8ee8964e20702f79c00daf06500db01e8af3821c700703cd7f949d26b4cafa574a3b5ca21fdceee774db18ee88a274e4366e9b6fda7db09fe, 0xcb95f4ae9400db01e8bb5ca21fdceee774db1834a51d68774ff0209887ab6e83db917317e83d000398770f72ab12c9c40e05ef3801b5e0ca01b603d15e70438e00e079aff293a4d6995f4ae9476b9443fb9ddcee9b631dd, 0x9a004730fe1c003801b5e079aff293a4d681972be95d2801b603d176b9443fb9ddcee9b631dd3fc8501fa5119b171488690be0826203d1c802837ab1c640f4000e61c03dcaa80107e33548c422a603801b5e079aff293a4, 0xcc7e4273c01201040004d1dc3ec73103006d7832806d80f440703cd7f949d2657d2ba51dae510fee7773ba6d8c4eb6deb43ba228ff21419afc22e3dd5221a6140e224410613c080606fd1982042a1ca5c8543c76ec1f800, 0x7bd0321d3580af158209bf7e48c612215238c5418ad219e8cc6f3fc0eed424d80925145c2a003000f262dbbf0a8000770e607a0fe0605787400daf06500db01e880e079aff293a4cafa574a3b5ca21fdceee774db189d6db, 0x1c03ec818e67bcd621f42419e7098d9d18ac638b707eb9e03800003caa03400003cc8018000e01dc3dc730fb1fc40caa924006d79da8657a201b6000d01c0f35fe52caee934aa143fd9474a07f73bb9dd36c6275b6c1e83f, 0x62aee1af0657a2746060a845c0c5e5a3301e63a1d5cf1260f32ae5c42a1c9cee9cd6a0b028b8adb3acf323810d72d5409cfb3e0f00000100639881955248ee1af0651d599077a8b72972a62e5747e05c3a96d2c60f0000ee, 0x1ee380aa8fe20600c008e66379bb323b86bc195e8bb5818f79ac45687c8c418a337f8fc870e55cb8e9d0ab9dca5a701659f68044028b91b63acf5881b07a0007b8ee1c03ec7310300200def35887d090679c26368c62b2d2, 0x1cc0049215520600c7743e462f79ac4565a4c55dc35e0caed6060a80628cdfe17284833ce893889603df918e2a6c6ce100e07877942664cdca2c1e8e572997f2965774da54945cdd289089ad642ff3248b9ab32e038000ee, 0x1ee3b8018fb1cc490819551c0d79ef35801ea133228b1df030541388970906796e3bcaf04c8657a315918831466ff0b922e79654e1d394cafa54696940136f0745a02ff440b69fcac926c7981204c368048001f63f8700f7, 0x2db95432ba7ca5aff5aba2d9af451fae905756a4099b2c7b0020d9f0a80000214e0820007b8e62aa3f8009241c0d7832e52d7fad6063de6b115918831466ff05422e79654caf0f3b76510f09b84b60fc003c94d80f0000fe, 0x79709067bf21c203ca9c3a2dc779423c0579990498991dea2f37009caae9f296bf221ad4166b3d62228b03a20360f366dfd07f590b69aa229572378c40a98400a2ab0af8f86c0090010b29c057000004921032aa00c770f7, 0xd9bacf5882b0360f069dfdcdc0fc158002aa40c920e0b948fdaf0652da452f316328805c79c6d0a8349ca6570a80007d9031dc554700f70063987f04d0028c5ef3588acc55dc35e0caf45dac0c1500c519bfc2e44e225a2e, 0x55a0fc6d1df0ae0022983f07e001b3d8707e000819241f6380770f70025547300387c8c5ef3588acc54049538182a117031796ee1af0ef01ea2c9c44bb945fc2a53e47e195daa337e4385d3e52d7fad4166d9114775d1110, 0x2ff6023681702e0007b8ee1f63807310324855401bb86bcf79ac43e01ea2c778094631598ac0c1504e225a2e062f2ca9dca47e5fc2a53e1e60af2a8578db4080b82b000398701032aaf78778657a2d622b15372995c69580, 0x27112d173cb84833df90e101e54c77a8b0568d0a2114ac81532aba7ca5aff5a82cdb2228ee910d67ac40d83cbfa6e12d8d13c2024000fe2aa3811a0990caf45ca657d2a8634a25602f826e8aad5aa3682a000206490aaa3f, 0x874b4807009cc8251e0192ac83cca202bcaae7b4e6b50340b1c58f4087ab3359b84b6e9804800003b649d6b5ca5afc158001f640caa8f71dc3f8018011cc3809243e0128c5ef3588acc55dc35e0caed6060a80628cdfe172, 0x37e89c5bb1b94415c000ee1c0398818f7771031ef3588ac8c418a3387424c2f05400000c00bb86bc19415e5573da7021b8701c000aa8fe1cc3b87b8010063821f2317bcd622b315770d7832c0c1500c519bfc2e48b9e5953, 0x3b8018012079c58d8657a2ed61f661e3e1e36049a42a17c0000300203b323b86bc19472de8e217536685e000380730037bc3bf2ae5b05c73dd10570ae00001e71d9bb3c2b8570002d6063e28acfb4eaa310628cc439c0, 0xcbc649d248dca40381d391b31b010a85f000fd00700e000578ade7001c000770f71c039801bb86bc196063de6b115a1f2310620273880ecc81502bb94cafa542fe9401200001bb86bc1973880ecc8e532bc2bdce1782f85f, 0x73d97f31e9c0597a1d338b099acb2937d1d9b4031800006005dc35e0ca1536982bcaae78160430c00007b9551fc3b8700031cc40ddc35e0caf45ef40c87c2a1ac4564620c519bfc2e4fc870c3acdb9c730094056c6de0655, 0x1ee3f8700ee006398921032ab0f82f860770d7832bd17bd030543588ac8c418a337f85ca120cf7e4384c743a0c7b6f69ed2cc99532c87e126eac77b941caf0362e523844a1d213591b6dcb686700000c00bb86bc194158ea, 0x7c0022d8600c0002160600c0000f69364613cc300000060076ded3da4f476080807c6c80cf69059a01c905f0000af6cf3a056000700e61dc3dc01c3e462f79ac456770d7832bd101217d690600cf9572e02bdb6024000fb, 0x721a574a36ad0cdc7b9698de0d77403b5706d7b5980771a1602c0001cc3808180124800c7b8eecaa0adef40c87c2a20b3f20220201f0370ca6c88d756004d7b70ed8d8248740693d0ce490182ccf43e0241921ba182b3312, 0x1dc00c7b92487c8c5ef3588acb4804c0c1500c519bfc2e5090679d101e63a1d655cb80af3266e0be0f9e8a150e41635fe52caf26dd38db50c7089435eb93221d619dd695997f86000000c00bd10579934e6b5058e8b66f0c, 0x1f63f8730e01ee3b801903248555e8e6ecc8f7a0643e150d622b2310628cdfe17284833ce893889663a1d19642a1cb2965793653f4a9c2251a509ac8833b5986e8c929034a6497f213737668ab0da0007d9551fc38073103, 0x1dc3dc01e640c10f918bde6b1159690090dbb032a659d2a1c329399728d78368001dc3dc700e600600481e947a39bb3240c7bcd622b43e4620c519c3a29e36dd735e76ba01216e16bae9367e8a37280c2ea2c11c28038000, 0xc041b4000ee1ee38073003cdc026063de6b115a1f231062f4436edbca99674ae940ff9486dbae258d79d23b5cfda01ae86d0003b8008032068cf6908e4599921f6bfd380b00cb83d00443b4b5d0c39e658a030fe000700e6, 0x628cdfe17284833ce8a2e7e4384c743a76ad79ce652084905cb3951d2233604a3724bd4e1128da1719801b04dc5b1d6604102000700031cc004300097bcd602e6640dbce8040652340083c8d9019b8740396059ab0451dd, 0x1508b9e598e2a70e91f2611b534d1a0f33ed73c9a88405a26d6481502a00229d9210800000f147a20af62b5cd31a59b875b0599f3560820003ec7b9551fc3b8700e600640f8a3d105797c8b005508f7a0643e150d622b231, 0x75da41ae6c46d5031ef3588ad0f918831466fda120cf3a22a09c44b45cf2cc7015b8c7044ca34a178500c1e111a0b6a1815000010a482d0003ec770f71cc490818e02aa3fa063de6b115a1f2310628cf4805d407090679d1, 0xda0af2f860739949d700987c8c5ef3588acb4840e806bbb848b695d29c51e8a848180c519bf2874eb08be906d480c2eec002a77c132f5937a70160510992a8350260003ec818ee1ee380730011fc00c92695d28d7b2fe52, 0x19f0eb4e6b5058131c68f60d59273e67ad64185ed02d4067174b4cd5061444209f47496adfc8f070ce97fae21ce5ee9e60e29a0b40045b3fe2100045b0a2144003bb256144002523b80b4000e01cc3b87b80320655400b5e, 0x87c8c5ef3588acb480485c0c01b54200505645b8a65fd2ba5040e806ba2081302dd7f949d33a4cd7b3cf599ec0a098000fb1ee554770e000240c7f0e6249b874ae9400aa11ef40c87c2a1ac4564620c519bfc2e48b9e5c24, 0xde5b85ae823d3195db8695caa4a8368000020b330a13d01bc9aee790d40000086005810c300001cc3b8818030020af2af146370fa1d40cd7e1e32bc9bd2a144c6ec076ae59c90c7da218000252432144000e01dc3dc018e6, 0x6bdafe1d40c72c1272ae5b946e48409b29368a43b8490003b87b8e01cc40c01809818f79ac45687c8c418a338740998d860cc81ab5f86d76ae5824b5e18f956518819361df612297246c8130004a484440800007aff29680, 0xd01bc824e55cb60af9136ccdad7b4c696758dc75a027000398776e1047afe1d40c0f0dc24de980a2db3600490003dc700e6007aff29671818f79ac4564620c519bb56bc31c24827cc99a89d392153b00138001cc3b801bb5, 0x6e3a572969275c5290a87293615c000ee1ee380730032060af36e647a39c58dc0c7bcd622b43e4620c519c3a0aed79cca1742a1ca4d8570003b8019037a39c58da3387db010a872934124000ee20600f38b1b87daff29027, 0x1ee380731030079c58dc0c7bcd622b43e4620c519c3a42a1ca4deb06bce51c8e6a0c0000770f71c03980180120602413027d01b8411eb5057991d166d7a39c779661637031ef3588ad0f9188314670e82b8e56bda1306b99, 0xcaee078d69f0dc000770f71f640c700fe1cd949ef35884833e060a845d1591883101f0ea4d81207e8d038bac6bce99d26d15161ba6301200000c7366d5081c66507100000c3bb5e738e673687700000dca391cd41dc000ee, 0x1f640c770f71c05547f00300239b406e104795f2967104f9874eef2e05a72063de6b115a1f2310628cdfe42419e744078a831c171d33a4d03b47678ef5161bb59ae6bb06b040e050645b42380e904038003c94b220400065, 0x4d9c404827cc3c0b4e31b7bcd621f42419e746064564620c5198a845cfc8c743ad01bcb708237a3ad424857cab9783069d0ef94b2b91702477ce400e6bceb15466dcf810d735d813e2f4408385641c50ecbf9461f007000, 0x4d9c41380e76ad7863812018e643be6dcaa0ac04800020124060020180000080376ad7b38e61d399480902bcc99b5c1bacd67ad1bfba2d9e04800003ca4d7b2f00c08aeb1546db152048000f71dc3807d95520600c008e6, 0x4603b2ae5c0b003800003002ee006680dc208f38ebf058e70cb66e221a972cb99d2a1ff4a00e00000c00e71d7e0b34e06ccd798dc1b9bd679732a38d7384c001158d70030000ee1ee38073003818f79ac45687c8c418809, 0x1cd7832eb57a3031ef3588ad0f9188314660242ae71014ff2120cf0b99572e02b1147742c340cc80f7376dbc0567c3f23c39e13f1f010370048000ee1ee38073003d7f031ef3588ad0f9188314660242ae71770033406e1, 0x1d949d366b1cb98c32e57d2a908383a4cfc048001551dc3dc700e6007031ef3588ad0f9188314660242ae71dbbafc0735e76a194091967299673266b05618c6668005ad74070001f640caa8ee1ee398018fe1c013400ebf, 0xcbee980966bcc618d1ba426bae93450260003dc018ee1f6380733de6b10f807c0c8ac8c418a330121540765274d9ad458ef76a1700928400b814090001dc3dc700e6006006063de6b115a1f2310628cc04855ce2ed74035d, 0x628cc2ae71015b74a9c3aca9b01d366bcc6394090630fc24d213a4d9e6e4373ab03272c1667e5eadcc6d0a055c7c4278270003b87b8e01cc00c0080e0cb95f4ae947a2ed72940c7bcd622b43e4620c5198090ab9c5b509e, 0x628cc04855ce2ed432bd1cafa574a012cab9704f36a024000770f71c039a063de6b115a1f2310628cc0485504d95013812770048001551dc3dc730030023f8818e001203832e57d2ba50283d176b94a063de6b115a1f231, 0x6bcee007652818f79ac45687c8c418a330121573880adbb090679d131c54f2ae5c05617f3266e07ceb1e8e57d682e10ae95745a5366ecf6d42798698123caaee683f382098000ee1ee3807300301d94a063de6b115a1f231, 0x5a208168001f63b87b8e000639800826024d79dc00eca5031ef3588ad0f9188314660242ae7101e17013e6bcc6e59d765f064a182c0791b3808190002b4d34190000060043639504e0007d9551dc3dc818031cc3f870012, 0xd80f476d116056a1338edd7e5b85ae88205a45dd62f502a054001551dc3dc700e60060980935e77003b2940c7bcd622b43e4620c5198090ab9c76e832d01b85ae8237a395f4ae946d427b4c65f6e0eb816e6e0640034ae94, 0xca4049af3b804c0cb2a3aecdd98c8b7147a3b000ae800d83a5cb3925ebb406d23e557718169c10120022982d05a001b3d8c05a000aa8ee1ee3807300306409a063de6b115a1f2310628cc04855024d7807652ca8ebb37714, 0x37f0e82740c0aced4a01b26bc0303c39612d9af60395024000019b27a2ee338e55cb80ac5c6640bfb3dd63a2d68038000ee1ee3ec81955006004730fe1c0f79ac4562a70321f18e463090188cf46674404edd0141573880e, 0xe41a2b74ba42edb140a80000794b38bb875da032a65fdc20ac118c07a395db542b02404800776d26048000e61dc00401c3a0126fc2740cce2159dab5e280030d965201c048366b5cd690767e5f744038000e61dc00f38809, 0xd9e5d9d26c507c0037486e033b239003d00000c00e6b1cb97c32e63ce20b34e0637146c750eb3748df36783200039877003d2997daf0657a398c0743a0126fc2740cce2158fcb9835eda80a8900ccf00130000cba036435d, 0x6b115a0600937e7ecd1153ca40f81be57d2ba501fb5e77004b4066edc2d742608271ab9dd669fd219f16e2a0d658815383e00000c1bbd1a3ce985c65f07e00001801ca59c41600ecd798c0935e0ca3972beb5d2a0981903d, 0x99c9981f00000200c1f196ca99c41669c06e0fdaf51e1d8e53326d0098e8dbeb8dd500fc000030026581be59d2ba5007671012ee1ce680cc844370b5d729a8759e796f81676683f000398008032aa3807f671059a70073de, 0x22073cd99dd745ac759810e18e383583cd2b35b4a17607edab5448ccf25f0bb85a9200fc0001e0fa0fc000ee00200c73671059a700700989d0ea0603e32c0ff35b946bcee1ce680dc208c61910ed3a875986171c1ac1e07a, 0x748d774502600000de8e71cab9704f36a07e000730ee00603a1d00937e13a066710ad0b77ec4b89c5cc0f83ecab97015e64cdc0ff2901274ed781f0001dc00c008e60579bb32671059a72083cc7378d5af06574f67de8eb5, 0x70e8049bf09d0333885601c0fb5f82677004b4066ecc6d7415eda06f955e88786e025b4c6c06d4038000e61dc00c1f6bfca403a1d00937e13a066710acd7832bd1cafa574a03f0f025b6036a13d97dd366304ce775a680, 0x6fc6bb9366cf7a7520b5e05dacf53e52dc27c1b865ed38e902368a05c0001737105c0000181100595f4ae94ca5b3f759d3d3a905af3a4d685db6282b74f9901b800d5dd6f3aede04c001e88b0023d5b75ed8022000730ee, 0x4cf79ac4562a7030049bf3f6688faa981be0df8d6e9dcfb03b9366d3bacd20b5e76a0bb40317288b13902c9734e1f4e02e000380730fe2aa00c0080e022009ef3588ac54e0600937e7ecd11f553037f60657d2ba5375026, 0x770c5dcd144589c816483e000380730fe2aa00408802cafa574a6e77bcd622b1538187ecfaa981bfa7330aa8d660b01f680dc21181f0001c03f8a9b1770e51330726589ba01f0001cc554700fe00203808802cafa574a6ea, 0x1cc3f8aa80301c04401657d2ba53750267bcd622b153818024df9fb3447d54c0dfd800df74f1a05da581f3b56bc8a554655724e5b6882e000398aa8e01fc04401657d2ba5373bde6b1158a9c0c3f67d54c0dfd800f9b6680, 0xe35ab759ba26ffb401f8001fc3b8701551cc03808802caeed5ef3588ad030049bf3f67d62702e62054cd101f8745cde729830291cbd1c185a33b668dfd81041e6170dfbc721f84e7246143a6d09366781b056c8a0f8000e0, 0xd29ba8136527bcd622b40c0126fcfd9f5344a621fc4e8745ce083cc2e109e16efde3912dfd81f79c54ddab1019c60766a47e345e8e0a2607da733086cd6a0ff5991956cdfe80ed011a679d124ec8a07c006cdcc3ad74e702]
private def c_0_8 : List Nat := [0x200c0f82e01c04401657d2ba53750267bcd622b153818024df9fb3447d54c0dfca50b74e661d6b47b4eb5e19ceb9dc6cdd01c6b70ea7cf7accc6846d2da41b8baccbc0f8000fe2aa380008e61dc00c1700e02200b2be95, 0x770e6b7a35ecc011f7f6e808c00001e60cdb7ac15847001a5375011005b01b6698d2cdc3b96a76cc118000e01fc554730ee874024df84e818038088027bcd622b1533f6688faa981bfb001f0740ac2581f8001c03f8aa8e6, 0x6bce4477ecfccac2f2293d1a46d8170002aa3f8700e601c044013de6b115a0600937e7ecfa9a25310b4a9e521bf95f60695d29ba81701f07c0fc236cd19ce9b4e9d3d0ba59b601f001a574a6ea04c044016c0dd3c6823680, 0x8ad030049bf3f67d4d129889d0e8b9c107985c216efde3912dfdc3f2a6420cf82e05810f59e646f806c1e06ad9aee1af3947223bf2aecf1147755fb0b57d824a213d2a1598170001cc554770030ef95415e64cdae89ccecd, 0x7399b4909ba2900fc000ee006e533511c3668701f8001cc3b80080301c0440102ed8007f5fc3a0126fc2740c3f215816043cc9b6c350900ccee1e003e000004731552483807f0ee0063dc0701fd7f98781011005ad5ef358, 0xce20440125119aa46210287e11828cc084666fc2a84901c000700ee2aa00c733de8190e9ac4560126fe16c4e2e70fcfdefd799041fdc4be385c0071f50220080f82ed80bcc1f65bcac0eb2093d1a40fc048000063b81fb5e, 0x79b9c54c0110041df2b695d29b035f810cc3c0b5ae9c7bafc1ce39b00f99336ee76dce51d6390d9bc69d11eb33dacf56df20c4654a2a622c98e4afab69160b800003de8d79ca393cc9a303b36e1f807c000e61c03b8018f7, 0x1c40b9f70e46481298d85bb300b80004d1f6380018e61dc3dc7f155ce204401077d8195b4ae94dd407d288cd523108143dd8b8389f83f68ba0b919be4a320c21b1f54c1904170001f60047f0ee006398920e04a23354881c, 0x745ab4cf1eb0219b5d639400edb866a9188454df802e2d77c8a2e3955a0e94c2b69178b861007000134730e001233548c428b8fc1f72dd6490da0fa56074000268fb1dc398700032079c4088020efb00048cd523109eec5c, 0x797f8038002b4cd0080001cc380019032aa3dc77671022008048cd5231083bec001c7a5799bf85b0207840d00e01c000031cc3f87000109a49338ebfcc3c08088020ef95b60695d280277501f737b9dc86cde34e73326b5, 0x4a233548c42050fc34e837cc274f8fb920210b42517e3d2c6d0205510f4665101f000398048f03060400004d00200c73671022008048cd523171f86bfd399875af0200f9572d82b1147773266d732d79c8ba7b3fa9dc7010, 0x744087491dd11596c048cd523109eec5c1c4fc1288b48bb0458da1537ab759271c86d7844c9a3578414170001cc3807700300255481807ca595415e6474ed7b3881100595f4ae94dd59b5d66b4744087493aed9b96e15809, 0xf95f4ae94dd594804bdd8b99572d82bcc99b5d3b5e759ad1d1021d31a480f82e37f0b4721d21e0a6158d1a20c3c95e0483e207c0004d1f63b8701031cc00c0fe550579c40880200f95f4ae94dd594b323a7cdad79d66b4, 0x14c0628583a0003f87704d1cc3dc019552063833880919aa46211bf811180fabf08b8945f24360510107229885a4940880200f95f4ae94dd4098949c13e21ce9d965c64c85305aa05c000268fb1dc3f8700032079c408802, 0x523108a9bdd8b8389f825137f0b4723e48103c00e2985630da30427a34bcc588a2d399875a82e0757641f1e30523080f46cc640d80f0002b40780f00003c1000f0001cc380008cd523108a9a51bb33641483e000398019dd, 0x2200b5abf019aa462e4428bab761b71c4a25f83905542ac6e08e57d2ba53291dd2c00601d65e07c265d65084a6d799f3a40f7b9c44818000fce5d03e0001347d8031dc3f87b955002490730e003e01f29671022008048cd, 0x20a1181f0470920a4098bc29b70aa19660260000a013d8a04c000010063352883ea161a4248007e765823800006004200f45780ac0d04600117912840000398701555231085d09997f7101483f00040c7004d1cc00c00e71, 0x5bb0db8e251822494bf0720aa8558deea7ba0fe3581320a3c54d8ac08d4cc1f0490d220c148bccbc06ae13ac578cfa9396e4a68d0098001f63dc819551cc3807704d0023f85a25119aa46210287e07a68cbcb81d045eec6b, 0x81d9c408a512fc1c82a84a46304401657d2ba5375026ca40a1eee9ccc2060098c10282643450897e598348838ffab4bdb8e9ee04c0066f3f0856358140003ec7710309a398008031c03fb38811005ad5f80cd5231722145d, 0x7200a4003c96322840c0001f63b8018e009a398818097e033548c5c88407a2eadd86dc7338a51822c900897e0e415403bdd0262c411014a10264098001f600caa8f71dc380268e600240df80cd5231722145d5bb0db8e1e9, 0x639b350464e579c230002b4ce42300009a40caa8ee1c03f8730b44a233548c42050fc0f4d1979704492a158ba00b2be95d290af296323ed4ac6550eeefa5814f1acf7acdc60809ee590c25979da101bb6ad07e00366e86, 0x20600c730097e033548c5c88407a2eadd86dc71288283d346738c11648044bf0720aac6c100b403e00803e57d2ba5375026ca4f747101347c9ec0c69ccc3ad40a0990d03a01f84608f978349dd98404c003ac748d7823800, 0x5580500004d1f63b8701031cc00c00807ca59c40880919aa46213dd8b8389f825103c1285a45d2fd0458da155ba15439324e390d809edbcc0a100282bbd56972f0997491adaf0b12180681f0830260007d9551dc38026801, 0x9a3ec770e6206490018fe1c05573881100401f2b8983839832966d057979d235e00aa134ae94dd402466a91884f762e0e27e1021821bfb4a0822e9e91ba430dea5e5bb42e1b10e46895a235d63280516aaccc2205000004, 0x1f63987b8ee2aa00c7f1241c002466e6dcc001f2902bcbce91af09200b9c408802cafa574a6ea523109eec5c1c47044c0144631821f21f05e7d47250b46791d4c10e1ba3258b4468dda40020501eb1e80a00000805802000, 0x7bb170713f04a398336a8400a0af2f3a46bc2480a5ea45c2d203c0e37e391f21251e00bcfac0843ea621b233c8e37464b16d20010f8cb4b5c058020003a00e40b0001f63b8018e07bb42e3710e1ea1422347a0080100004d, 0x87d020724605307d693e083700600004043e6fc0b0001c0554818e6d2ba537502619aa46211d9636704399bfb780e10fafdb76ce80a0001f6380730031dc3dc269551fc49081e7102200803e57d2ba537565201233548c42, 0xd29ba81371a7bb170711bfb422d0225e75642600c01e0003ec7704d24839801c5c2099c74ae94dd4099ee8e219aa45f81131783080c1bf168082f3a671037b9440b65797c0b7018000134730ee1ee3f8aa8e019aa462145c, 0x1cc0047700300804c0fe7102200803e57d2ba537502685794804bdd75811daf66a76a3978fe9d74c0de60e8ae347accf69cd6adcf3deb370ee30316800280580f43e85a3c00c50b028000268fb1dc00c7366a33c7af38e95, 0x85a02c0981f02200803e57d2ba537542bca5ad32f02bcc99b472ba26bdb3410837307a4b8fbaed3a0500000300204c0fe7102200803e57d2ba537542bca40100a6b4cbc0af320e5744d7810e9275da7730f1f72c010000fb, 0x8084e0dfc0881a86005813dd50adaf3b57499ab3008be3fa75d330606f3074555e33dad4d518834aa364a46837832412018c9404c0031918a06000003057993368e5758d780b00009a380018e600202528e718b801192411, 0x1ee3b801e5205595d288cd5231081424160d578d3a731904445753da167040c00009a3f8700f70063b8730012aa49003e5203e0500b67101294466a918840a1f845c008c91fe233a327d608be486c0d808802cafa574a260, 0x16000268fb1cc3807f0ee1ee5540180103f9c40880200f95f290094a233548c42050f762e3f000802d92218822ff20a1bf85af911981c8110128cbcd81a4e0fabce02887c0b013759983368180342c4d00c6008000730e0, 0xbc01c0004d1cc40caa8ee1fc3807b80300249004a5119aa46210282a7171f867102200803e5203e01328ec001c058f482f5e66fe168e47c887c7801c530ac60251a27002de769ccc3ad45282e07542eec8c2008000ba90b, 0x4d95409edb00b9f1cf174d5b9ef1ba4112a04c00695d28eb1af3b5d00e742f6e70260007d8ee09a3f8700097ba0103225124a02e08c14530ac68d00e000004018457a3a574a36a04c0133082c087acf326db6f81a823ecf, 0x5231081445c7e07c00382201d0b5fb820822c6d0ac044f6c9284234afc04db37720520533239655a67b405e2b00e74b8ee701c000730e00079540200919aa4402b9e2e81b71b827152050000031cc38022bd1cafa574a36a, 0x74cd79dc012759a034835d02800001845cafa540201372ae99af3b8758254c601300000c22bd1cafa574a36a0099af31a4172ce75af680748d7745013000134008ee2063f8018e61c0115e8e57d2ba51b5655008025288cd, 0x581333206a728ee1af00e00000401e5500803b5f996cc20b003f02099acf3237c729834038000060072a8457a20132be95d28da80765f027ad40a66bcc6905cc35e76ae900aecf0c66e40700008af472be95d28da802027, 0x28000700fb1dc0047315520600c22e5501d95f4a807d80025ee8040c894466a918840a1f83b875863409b9272d99368ed0508248c1c2d168080bf1e963689c43d1940336c5681300000c00aa80d804c000010060135fe61, 0x26d79d2014cc20b28f6b306fb45be0130001347d8ee00239881803caa01007657d2aed4c69f0d80025ee8648b8389cd39ecc9b4f6925d3d66780a0b46368b0f32bc028000268fb1dc3f8700097ba0103245c85a3914c648, 0x1cc380019242aa40f35ecf33c7af318097ba010320cd52310a2e0e27e0944250b48bb044f4a2c3ccb75abdb75790d91f9d9382746e681500000c00e6b72998dda82c0640f40a00000600403e5508a01007657d2ba5375026, 0x7ba2c4020644a233548c42051170df8e481007206bcd30068063016000134730031f60047f0e01ee3b804bdd163b3f31e6b008191288cd5231081445c0c6e68dc81537f0b47240803992206bcd1e6680630150001347d8ee, 0x6e1a2b3f5a9d540585a0208ba5f8f4a034f6b742ed19e390da68bcb13a95a84018430a10630d7336050000e600240c048cd522944bf004372e1750a2c11c060220483423f40c0007e72f40c00009a398700fb1fc3dc77009, 0xcdca134ae94d2080c2ecd3962958c90dda1173d0c6dd9040540004d1c03ec770032aa40c7300708a04f2ce95d2997f60655012f74020644a233548c42051171f83b5054e91d366bcc7b3dca08b0dc7ac0a0b10de0574036c, 0x4a21bc0b04a16808208a7b02ad774039272c061a9227c096dc569921ba8043a815000ed5cab5ed80e7dc9652da0eb1cb6d3caaebc0c0000063b87004d1cc40c921557e033548c5c8851756ec363a2944141e9a325f85a04a, 0x75d9bb31a8400ae7049015d380b03604cd00e3770b5dd3fa433e35ccf5aa80c42d1c84007d2a75414a8038001f63b8268e68b8411ee8e2168082fa267030000268fb1dc380731030064933700550998c04bdd0081922e0e2, 0x5b6f5f982d80058bf31b37a89c2a89110f28409800006115e8807057991d3b5e759b6f69bae5859535b657745a541094ad22dcc0380009a398018011fc38022bd10080262e0cdcaa01f60013cbf9674ae94028d79dc3ac, 0x7ba474020644a233548c42051170df8e481007206bcd3006d13981300000c00e6400fad0026d3da44b1d13a7042d7bb4bb875da0009e540a617c043960320b0040001cc00c00903771991d16cdda6010048cd5229440886a, 0x8227a4dea317a24968cb14068f2c148142503cd5e5252248b6900120003ec268e61c03f8920f71dc025f80cd523172212dd86cf74020644a20a13984188c0291a1f69014bcd48a31775bc0a00009a398700fb1fc3dc77009, 0x6366f518a8c5ba155922bc629c721b41f3787791a5c302e050000fb1dc398701552063dc2680301199003eb4012f74020644a233548c42050fc3373aecbf950349dd744e9dcd821c1a04b4a827d29b3c8e8130942d22e9ae, 0xdce0080000301199003eb4008ee0090110d400b5f86d72d95ddae55d2ae8b4a6cd043bab4901485a04c086cf0040007d8ee09a380818f70063987f0098b9990023b80d41b4ae3b57ba19066a91884fc12884a041174bf411, 0xda0e480100000600804695d280af2a807008d7441011000ed5d3010020000018010579578a6942edb9f74bab1d5b239001000000c15e55e2995c8b00e0100000180100e013320026bced432ba7cabb19ca3a6cafa574a1b1, 0xd66e65c701b0781ebb4a665077b80400000200c02002ca5afc1669c0560682184ccaa659c6f14739b01af3947239af683a36fbaa00380000601003eb40040af2aec6d8bc5004695020d79dc39c4826c008e8008409dcb6c0, 0xd7fa70160070119540635e76a1975a91011477758eb371c06c1e5fe0040000180800f99001652d7e011dc06acdd971cd80c000004018e600f99002002ca5afc1669c01233548bf001ce50cb35e770033406e1046443606a1, 0x28da80a800020f440a000025a5009800023a540900000e0432b8110000381181000003b7200e00000b8000e00000b3100c000021d380900001f290080000135f80700000800e53008000018011cc02466bf052201001652, 0x48098120001cc170130000037fc1200009b170118001cc0f0110001cc06c0d800008e481080002604bb901200003b4201f0000201081e000398ee81a00039845019000021d60180000200181417005c00014db605800013, 0x7700301382f23a94414828eb60880d812de00b8a1032068640c883606e0007740f06c000074f00680000754c064000770280500007d8ee7ba0bc0000ebdc0b8000080d20b0000e67e00a8000e08840a4000e684209c00023, 0x6e0e01c81c7dcb741d4360780f40d80002804d3083d00001c730d4078000023420740007f0ee038070000390741481c8000040066203a0000066b8390000441c038000f252a83800009c1575b04406c170371aa0dc0035e, 0x1dc04d8902e000d79dc00c04e0bc8ea510520a01537f025bc01102e284354190343206441b02200009c1182a4a20a4096f00700e40e3ee5ba0ea1b03c07a0880035e770031bf812de1d6c0d822048d61f10270523341502c, 0x4006f18320000441702e000fd19002e00039a06025001d6c0d0270529446682a0500b0110e71ac0941902e1380880000e9da0b800012de00b851c8504a14aa14800680d8128000227041b00001048c1a0002aa09412800, 0x346104000f7270100000040a20fc000372a608c128383f60e41d03c07a0f81f83c00001c7062907e0007f2a707c0007f0145620f4001555c80f000155028bcc1d0001cc6881c8001dd0f81c0001cd1581b8000222601a000, 0x5c000088810480000a80d0320680de7b6bcee00637f025bc3ade98044d601182404a098738d605c0c81b0340786fc5403f82c1002084208611051845044000770d008a0000a0131e2110000ee89610c00001aaa10800003, 0x2fc10a8c8446653602282c000010258450000503904400040c0a215084000819553d20f000016031ad1ac023078094131bf7e42a0194162420b8208420886a4190000063b8a404400000401547084000088d208200008a18, 0x1a025af3b80180540b017031ad00c81a745b340f01fd9fd6c09021de19474db860379ec1109f17a090190270460b2168e40160f41f04202400070007a6a1080000401602c0000d04e334162510520a0156b40340f05a020, 0x1004ef5817000011cb015000018068096bcee00601202a05c0cede7054380d01b03ee8b5a01e0312f809000021ad80f00002606fbb81b0000461581b0000075481a00004003a170320000381045205c00003cb805400006, 0x660cc000040040cc1980077008c1b8250a854c1c1fb0720b18b83207c1081f0001c0510210001fcb101f0001fca60190002aa7d41600000797c120001cc678110001cc7ac0f80001dbd40f000008db00d000021b000c800, 0x35b4e8701bd0a0780f822d552f81203e6b009c178e2066114720b408c11cf304803600001abc09000081a2c08e00081b1b08c0001f35804e1081942d088114000e01fd920220001cd1742100000c0480a80c770d781a041, 0x3db3c1982203efb8722dd6ae0e01e0b408f0d8f35b70901142484a06c11ae6845000554819d9094000aa9032488fc24800206744228001cca44138000079b412000010e980f00002c0640301202a031dc35e013b480be7e, 0xda606dc2e9d03db3c1981f0489446682305e09c458e2052114248420388ce1683008909c052350960c00000299012c000fe014028000fe7ec124000cd04e0a41182f1c40a80301202a031dc35e013b480b816da606dc2e9d, 0xa81500042c9c8150000110063b927053000020d685200039b8e0510000208c84f00039b7e84e00039a2704d000010c284c0003b87bc0d0960007ba3108a0007743a088000703de0840000301202a031dc35e013b480b816, 0x84d601f04404cee1af00902e0580db85d3a07b6783304407c0ce7e0344b0120450960e0263e785a134270e309ef30218510a45c02985484e0742b257b357cc2b81a00004c0a3270ae000089280ac0000101d03a00000802, 0x6bc02769ed202c05c0db85d3a07b6781f0440cc1804204a111ac0370350fc189bf7e42a1198471c2074471e60901281206701c0f8048000261401f00001c2800700020604cf88240003dd1701d00001809015019b4f69030, 0x580e80d81a000380038da0360002135806e0481281a0880180a80c0120380c81602e0e01f84608a06c188554660680000793606c000040f006800003cdc05c00013dce04c0000473a0580000473403800006024054063b8, 0x165f8b88460aa06c030000044340d80003408c0301202a0300480e0320580981bd9a0cc0bc2d1c802c1e83203a02c000e000f4680e800028e400d80000c0480a80c0120380c81602e10812b5806e54c0d1bf0727ec1e832, 0x180900901804c0b013000011ca816000040018a90260000735e024000063b501c0000680c0180000580601a0340000473c0340000901a02c0000605602400006024054063b86bc0240701902c04c0b81a4a23341388b, 0x180f81f0003994201f0000180280500039802805000078090180300000d0090326c00f0000082c40e80002e0540d81b00000f3501b00005c0aed00340000b815da20640000c0160540a80002c0301081700004c0c816, 0x3005c0601500a07d288cd04e0a41402305e3884902a0700f05a0202fc0841151910ed4adbcdb3240905682b0580441a041b7a044001240222e408800006804160000224903a82b0004906e82400040d1382200038208821, 0xe000704460140000301203e03405a5119a09c118111c8070020920540d02082004202811024008000038e0c64090000e647c08800007a1008400002998080000041cc1bc020000086800c0001fcafc0b80000c0480d019, 0x14e0400000404c05c0000401c068060190760580000a06e0440000404a02c000076b00280000408401c0000c0340640b00e0369446682305e09c1482803a044dfc2d1c90208f81c02e12de6818008028038f3008000038c6, 0x300440380403c02407bcc87e06c2581c0a4074078001dc00ccb81d0000208b81c0003b81a81b0003ec7300f01e00002044030000015ec0200000800100200000ec400200003019034e8c0800002c0180800600002001810, 0xe010030090020140b0080040da1684d1c613c0780305c3d2d380100000e8580300001809008010000043ae0100000500500e02c0f00401207c068170020401700f09a0e1f90a80390580e80235200800002a960080000a, 0x40000c80c00e0280a80b0220580980401c068010360020e07484515000c160310800191984301012404d1c01e048008001fc051558120003801680f000050810090003f91a0080003ec818e619e018000fb1cd09001800, 0x40040b81f00a034050100020000084100200000834]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 946323 846624 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3412 94 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 846624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
