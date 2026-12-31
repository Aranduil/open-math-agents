import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,6,1,4],[0,5,3,2,6,1,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 477984) = true := by decide
private def ptags_0 : List Nat := [0x61063000290630002306300007063, 0x4606300026063000160630000e063, 0x58063000380630006406300062063, 0x1002718b1001718b1000f18b00037163, 0x1801718b1007118b1005318b1001b18b, 0x1806918b1806518b1802d18b1801b18b, 0x1c06518b1c02d18b1c01b18b1c00f18b, 0xc01728b0c00f28b1c07118b1c06918b, 0x1400f28b0c05328b0c02b28b0c02728b, 0x1405928b1404b28b1401b28b1401728b, 0x1c01b28b1c01728b1c00f28b1406928b, 0x1c07128b1c06928b1c05928b1c06528b, 0x1802d38b1801738b1001b38b1001738b, 0x1401b48b1400f48b1806938b1805938b, 0x1407148b1406948b1406548b1405348b, 0x5d4710005947100055471000454710, 0x458710005967100049671000456710, 0x598710005587100051871000498710, 0x59a7100055a7100045a710005d8710, 0x59c7100049c7100045c710005da710, 0x4607100055e7100049e7100045e710, 0x5a471000520710004e0710004a0710, 0x568710005e671000566710005e4710, 0x4d481000454810005aa710005e8710, 0x5d4810005948100055481000514810, 0x5d6810005968100049681000456810, 0x558810004d88100049881000458810, 0x59a8100055a8100045a81000598810, 0x4dc8100049c8100045c810005da810, 0x5dc8100059c8100055c8100051c810, 0x59e8100055e8100049e8100045e810, 0x5a0810004a081000460810005de810, 0x5e681000566810005e4810005a4810, 0x454910005aa810005e881000568810, 0x5d4910005949100055491000514910, 0x596910005569100049691000456910, 0x5989100049891000458910005d6910, 0x5da9100059a9100055a9100045a910, 0x45e9100059c9100049c9100045c910, 0x5de9100059e9100055e9100049e910, 0x5a491000560910004a091000460910, 0x568910005e691000566910005e4910, 0x458a1000596a10005aa910005e8910, 0x568a10005a4a10005d8a1000598a10, 0x5a4b100059cb10005aaa10005e8a10, 0x55ec100049ec100045ec10005aab10, 0x560c10004a0c1000460c100059ec10, 0x568c10005e6c10005e4c10005a4c10, 0x460d100059ed100055ed100045ed10, 0x568d10005a4d10005e0d10005a0d10, 0x51ee100049ee100045ee10005aad10, 0x460e10005dee100059ee100055ee10, 0x560e1000520e10004e0e10004a0e10, 0x5e6e1000566e10005e4e10005a4e10, 0x5a4f10005aae10005e8e1000568e10, 0x5a5010005aaf1000568f10005e4f10, 0x5e93100056931000567010005e5010, 0x5d4618005946180051461800454618, 0x458618005966180049661800456618, 0x49a6180045a618003da61800598618, 0x5da6180059a6180055a618004da618, 0x59e6180049e6180045e6180045c618, 0x5a4618004a061800460618005de618, 0x5e66180056661800526618005e4618, 0x454818005aa618005e861800568618, 0x5d4818005948180051481800494818, 0x598818004588180059681800456818, 0x55a818004da8180049a8180045a818, 0x49c8180045c818005da8180059a818, 0x5e4818004608180059e8180045e818, 0x568818005e68180056681800526818, 0x49491800454918005aa818005e8818, 0x5d49180059491800514918004d4918, 0x5d6918005969180049691800456918, 0x45a918003da9180059891800458918, 0x59a9180055a918004da9180049a918, 0x49e9180045e9180045c918005da918, 0x460918005de9180059e9180055e918, 0x5e69180056691800526918005e4918, 0x596a18005aa918005e891800568918, 0x5e4a18005a4a1800598a1800458a18, 0x59ab180045ab18005aaa18005e8a18, 0x45ec18005e4b180049cb180045cb18, 0x5a4c18004a0c1800460c180049ec18, 0x55ed180049ed180045ed18005aac18, 0x4a0d1800460d18005ded180059ed18, 0x566d18005e4d18005a4d18004e0d18, 0x49ee180045ee18005aad18005e6d18, 0x5e931800569318005aaf1800460e18, 0x554520005145200049452000454520, 0x49652000456520005d452000594520, 0x49a5200045a5200059852000458520, 0x49e5200045e5200045c5200055a520, 0x5e4520005a4520004a052000460520, 0x568520005e65200056652000526520, 0x49472000454720005aa520005e8520, 0x456720005d47200059472000554720, 0x3da720004987200045872000496720, 0x55a720004da7200049a7200045a720, 0x45e7200045c720005da7200059a720, 0x526720005e4720004607200049e720, 0x5e872000568720005e672000566720, 0x5149200049492000454920005aa720, 0x496920004569200059492000554920, 0x45a920004989200045892000596920, 0x59a9200055a920004da9200049a920, 0x49e9200045e9200045c920005da920, 0x56692000526920005e492000460920, 0x5aa920005e892000568920005e6920, 0x5e4a20005a4a2000458a2000456a20, 0x4dab200045ab20005aaa2000568a20, 0x49cb200045cb200059ab200055ab20, 0x59ec200045ec20005e4b20005a4b20, 0x45ed20005a4c20004a0c2000460c20, 0x460d200059ed200055ed200049ed20, 0x5e4d20005a4d20004e0d20004a0d20, 0x49ee200045ee20005aad2000566d20, 0x5e5020005a4f2000566e2000460e20, 0x454628005e93200056932000567020, 0x5d4628005946280051462800494628, 0x556628004966280045662800356628, 0x5d8628004986280045862800596628, 0x49a6280045a6280041a628003da628, 0x45c628005da6280059a6280055a628, 0x59e6280055e6280049e6280045e628, 0x5a462800560628004a062800460628, 0x5e66280056662800526628005e4628, 0x454828005aa628005e862800568628, 0x55482800514828004d482800494828, 0x49682800456828005d482800594828, 0x598828004988280045882800596828, 0x55a828004da8280049a8280045a828, 0x49c8280045c828005da8280059a828, 0x49e8280045e828005dc8280059c828, 0x4a082800460828005de8280059e828, 0x56682800526828005e4828005a4828, 0x5aa828005e882800568828005e6828, 0x458a28005d6a2800596a2800456a28, 0x5a4a28005d8a2800598a2800498a28, 0x5aaa28005e8a2800568a28005e4a28, 0x59ab28004dab280049ab280045ab28, 0x59cb280049cb280045cb28005dab28, 0x59ec280045ec28005e4b28005a4b28, 0x5e4c28005a4c28004a0c2800460c28, 0x59ed280055ed280049ed280045ed28, 0x560d28004a0d2800460d28005ded28, 0x5e6d2800566d28005e4d28005a4d28, 0x4dee280049ee280045ee28005aad28, 0x5e4e28005a4e28004a0e2800460e28, 0x5aae2800568e2800566e2800526e28, 0x567028005a5028005e4f28005a4f28, 0x49473000454730005e932800569328, 0x5d4730005947300055473000514730, 0x458730005567300049673000456730, 0x59a7300055a7300049a7300045a730, 0x49e7300045e7300045c730005da730, 0x5e4730004607300059e7300055e730, 0x568730005e67300056673000526730, 0x596a3000456a30005aa730005e8730, 0x5a4a3000498a3000458a30005d6a30, 0x5aaa30005e8a3000568a30005e4a30, 0x59ab300055ab300049ab300045ab30, 0x5a4b300049cb300045cb30005dab30, 0x45ec30005aab30005e8b30005e4b30, 0x460c300059ec300055ec300049ec30, 0x59ed300049ed300045ed30005a4c30, 0x560d30004a0d3000460d30005ded30, 0x5e6d3000566d30005e4d30005a4d30, 0x460e300049ee300045ee30005aad30, 0x5e8e30005e6e3000526e30005e4e30, 0x56933000567030005aaf30005e8f30, 0x596a3800556a3800456a38005e9330, 0x4d8a3800498a3800458a38005d6a38, 0x5e4a38005d8a3800598a3800558a38, 0x45ab38005aaa38005e8a3800568a38, 0x59ab380055ab38004dab380049ab38, 0x5aab380049cb380045cb38005dab38, 0x460c380059ec380049ec380045ec38, 0x568c3800566c38005e4c38004a0c38, 0x59ed380055ed380049ed380045ed38, 0x4e0d38004a0d3800460d38005ded38, 0x5aad38005e6d3800566d38005e4d38, 0x5e4f3800460e380049ee380045ee38, 0x567038005e5038005aaf3800568f38, 0x516a4000456a40005e933800569338, 0x518a4000498a4000458a4000596a40, 0x5e4a40005d8a4000598a4000558a40, 0x45ab40005aaa40005e8a4000568a40, 0x5dab400059ab400055ab400049ab40, 0x5aab40005e4b400049cb400045cb40, 0x460c400059ec400049ec400045ec40, 0x5aac40005e6c40005e4c40004a0c40, 0x59ed400055ed400049ed400045ed40, 0x4e0d40004a0d4000460d40005ded40, 0x5aad40005e6d4000566d40005e4d40, 0x5e6e4000460e400049ee400045ee40, 0x567040005aaf40005e4f40005e8e40, 0x516a4800456a48005e934000569340, 0x498a4800458a48005d6a4800596a48, 0x5d8a4800598a4800558a4800518a48, 0x5e8a4800568a4800526a48005e4a48, 0x4dab480049ab480045ab48005aaa48, 0x45cb48005dab480059ab480055ab48, 0x49ec480045ec48005aab480049cb48, 0x460c48005dec480059ec480055ec48, 0x45ed48005aac48005e4c48004a0c48, 0x59ed480055ed48004ded480049ed48, 0x4e0d48004a0d4800460d48005ded48, 0x5e6d4800566d48005e4d4800560d48, 0x460e480055ee480045ee48005aad48, 0x5e5048005e8f48005e4f48005e4e48, 0x526b50005a4b50005e934800569348, 0x5a4c50005aab50005e8b5000568b50, 0x5aac50005e8c5000568c50005e4c50, 0x5e4d58005a4d58005e935000569350, 0x5e8d5800568d58005e6d5800566d58, 0x526e58005e4e58005a4e58005aad58, 0x569358005aae58005e6e5800566e58, 0x566f60005e4f60005a4f60005e9358, 0x5a5060005aaf6000568f60005e6f60, 0x5693600056706000527060005e5060, 0x526f68005e4f68005a4f68005e9360, 0x5e8f6800568f68005e6f6800566f68, 0x567068005e5068005a5068005aaf68, 0x5a4f70005e936800569368005ab068, 0x5e6f7000566f7000526f70005e4f70, 0x5e5070005a5070005aaf70005e8f70, 0x5e937000569370005e707000567070, 0x5e938000569380005e937800569378, 0xa106201099062010910620108906201, 0x9946201089462010b9062010a906201, 0x9c462010b9462010a9462010a146201, 0x91882010bc462010ac462010a446201, 0xb9882010a9882010a18820109988201, 0x9c4a2010ac882010a4882010ac48201, 0x9c8a2010bc4a2010ac4a2010a44a201, 0xa4a220109ca22010a44c2010bd4a201, 0xbd622010b5222010b4e22010aca2201, 0xac883010a48830109c883010bda2201, 0xbd883010bd483010b5083010b4c8301, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0xbd4a3010b50a3010b4ca3010ac8a301, 0xac8e3010a48e30109c8e3010bd8a301, 0xbd8e3010bd4e3010b50e3010b4ce301, 0xb4e23010aca23010a4a230109ca2301, 0x9a0c4010920c4010bd623010b522301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4cc4010ac8c4010a48c40109c8c401, 0x9c904010bd8c4010bd4c4010b50c401, 0xb5104010b4d04010ac904010a490401, 0xb52240109ca24010bd904010bd50401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd4e5010b50e5010b4ce5010ac8e501, 0xac925010a49250109c925010bd8e501, 0xbd925010bd525010b5125010b4d2501, 0xb4e25010aca25010a4a250109ca2501, 0x92506010bda25010bd625010b522501, 0xb2506010aa506010a25060109a50601, 0xac906010a49060109c906010ba50601, 0xbd906010bd506010b5106010b4d0601, 0xb4d26010ac926010a49260109c92601, 0x9ca26010bd926010bd526010b512601, 0xb5226010b4e26010aca26010a4a2601, 0xa25070109a50701092507010bda2601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xa49270109c927010bd907010bd50701, 0xbd527010b5127010b4d27010ac92701, 0xaca27010a4a270109ca27010bd92701, 0xbda27010bd627010b5227010b4e2701, 0xb4d28010ac928010a49280109c92801, 0x9ca28010bd928010bd528010b512801, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010bda2801, 0x6a883110bda29010b5229010b4e2901, 0x62c83110828831107a8831107288311, 0x730831106b08311082c831107ac8311, 0x728a31106a8a311083c831107348311, 0x7aca311062ca3110828a31107a8a311, 0x730a31106b0a3110aaca311082ca311, 0x8b5431107354311083ca3110734a311, 0x7a8c4110728c41106a8c411083d4311, 0x82cc41107acc411062cc4110828c411, 0x83cc4110734c4110730c41106b0c411, 0x83d64110bc14411083d441107354411, 0xbb984110a358411073584110bc16411, 0x83d451109b9451108b5451107354511, 0x8bd651108b165110bc1451109c14511, 0x8b9a5110bb585110a3585110bc16511, 0x9bd4611083d46110a35461107354611, 0x735861109bd6611083d66110bc14611, 0x73544190bb586110ab586110a358611, 0x9b94419093944190a35441909354419, 0x93d4419083d44190bb944190b394419, 0xb414419094144190abd441909bd4419, 0xbb164190b316419093164190bc14419, 0xac164190bbd6419093d6419083d6419, 0x9358419073584190bc164190b416419, 0xb3984190ab98419093984190a358419, 0x7a8e5190728e51906a8e5190bc1e419, 0x82ce51907ace519062ce5190828e519, 0x930e5190730e51906b0e519092ce519, 0x73545190bbce519083ce5190734e519, 0x83d45190ab945190ab5451909354519, 0xb316519093165190b414519093d4519, 0xb4165190abd6519093d6519083d6519, 0xb39a5190ab585190935851907358519, 0x939471909354719073547190a41e519, 0xbb947190b3947190ab9471909b94719, 0x9c1471909bd4719093d4719083d4719, 0xbb16719093167190b4147190ac14719, 0xac167190abd6719093d6719083d6719, 0xa358719073587190bc167190b416719, 0x6a906210a39a7190bb987190ab98719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0x7354621093d0621083d062107350621, 0x83d46210bb946210b39462109354621, 0x83d66210b3166210b41462109c14621, 0xa358621073586210b416621093d6621, 0xb39a6210a39a6210b39862109398621, 0x9354821073548210bda06210b41e621, 0xbb948210b39482109b9482109394821, 0x94148210abd4821093d4821083d4821, 0xa316821093168210bc1482109c14821, 0xabd6821093d6821083d68210bb16821, 0xbc168210b4168210ac168210bbd6821, 0xb3988210bb588210a35882107358821, 0x6a927290b41e8210b39a8210bb98821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0x93d2729083d27290bb9272907352729, 0x83d47290bb9472909b9472907354729, 0xb416729093d6729083d67290bc14729, 0xbb987290b3987290bb5872907358729, 0xb41e7290bb9a7290b39a7290a39a729, 0x9b94929093949290935492907354929, 0xac1492909bd4929093d4929083d4929, 0x93d6929083d6929093169290bc14929, 0xac969290bc169290b4169290ac16929, 0x93989290a3589290935892907358929, 0xb41e9290a39a9290bd989290b398929, 0x7a928310729283106a928310bda0929, 0x82d283107ad2831062d283108292831, 0x83d2831073528310731283106b12831, 0x83d48310ab948310935483107354831, 0xab168310bc1483109bd4831093d4831, 0x73588310b416831093d6831083d6831, 0xab9a8310a39a8310b39883109358831, 0x73549310b41e8310ac9a8310b39a831, 0xb39493109b949310939493109354931, 0xac1493109414931093d4931083d4931, 0x83d6931093169310bc149310b414931, 0xb4169310ac1693109bd6931093d6931, 0x93989310a358931073589310ac96931, 0xa39a9310bb989310b39893109b98931, 0x6a928390bda09310b41e9310b39a931, 0x62d28390829283907a9283907292839, 0x731283906b12839082d283907ad2839, 0x93d2839083d28390bb9283907352839, 0x939483909354839073548390bc12839, 0x9bd4839093d4839083d48390b394839, 0xab16839093168390b41483909414839, 0xabd6839093d6839083d68390b316839, 0x9358839073588390b4168390ac16839, 0xb39a8390bb988390b39883909398839, 0x9b94939073549390bda08390b41e839, 0xb3d493909bd4939083d49390b394939, 0x83d69390bc149390b4149390ac14939, 0x73589390bc169390b4169390ac16939, 0xa39a9390bb989390b39893909398939, 0xab94941073549410bc1e9390b41e939, 0x93d6941083d6941093d4941083d4941, 0xa39a941093989410bb5894107358941, 0x5a182000421820b41e9410ab9a941, 0x539820004b9820006a18200062182, 0x541820004c1820006b9820005b982, 0x5c2020006d982000649820005c182, 0x6e2020006da020006520200064a02, 0x632820005b2820004b28200043282, 0x5c282000542820004c2820006b282, 0x64b020004c3020006528200064a82, 0x4c3820006e3020006db0200065302, 0x4390a0006db820005c38200054382, 0x6b90a0005b90a0005390a0004b90a, 0x6510a0005c10a0005410a0004c10a, 0x4b28a0004328a0006e10a0006d90a, 0x4ba8a0006b28a0006328a0005b28a, 0x4c28a0006ba8a0005ba8a00053a8a, 0x6530a00064b0a0005c28a0005428a, 0x5438a0004c38a0006e30a0006db0a, 0x421920006db8a0006538a00064b8a, 0x6a192000621920005a19200052192, 0x64a120004c2120005c19200054192, 0x64b920006e2120006da1200065212, 0x4ba1a0006e3920006db9200065392, 0x64a1a0006ba1a0005ba1a00053a1a, 0x4c39a0006e21a0006da1a0006521a, 0x6539a00064b9a0005c39a0005439a, 0x653a200064ba20006e39a0006db9a, 0x6532a00064b2a0006e3a20006dba2, 0x543aa0004c3aa0006e32a0006db2a, 0x6dbaa000653aa00064baa0005c3aa, 0x240000000c000000040006e3aa, 0x540000004c0000003c00000034, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xe4000000d4000000cc000000c4, 0x12400000114000000f4000000ec, 0x1640000014c000001440000013c, 0x1c4000001ac000001940000017c, 0x204000001f4000001dc000001d4, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5cc000005bc000005a40000059c, 0x5fc000005ec000005e4000005d4, 0x62c0000061c0000060c00000604, 0x8bc000008a40000088c00000774, 0x91400000904000008ec000008d4, 0x9cc000009b40000099c00000994, 0xa2c00000a14000009fc000009e4, 0xdd400000bb400000a5400000a44, 0xe2400000e0c00000df400000ddc, 0xff400000e6400000e5400000e3c, 0x101c000010140000100c00000ffc, 0x10440000103c0000102c00001024, 0x110c00001104000010540000104c, 0x11340000112c0000112400001114, 0x121400001164000011540000113c, 0x1344000013340000132c00001324, 0x13740000135c000013540000134c, 0x13bc000013b4000013a40000138c, 0x15640000154c000013e4000013d4, 0x176c000017640000165400001574, 0x18840000187c000018740000177c, 0x18a40000189c000018940000188c, 0x199c000019940000198c00001984, 0x19b4000019ac]
private def c_0_0 : List Nat := [0x6b36b56b76406b836264300c00b6a964164437e36338c6226460006426ad6440006425f56d26d36420005f56136d26d534f6420006416a86ac6410006ab6aa64100064264164038264000064364464300064464638364400064764a648390647, 0x6386bb00c0006486b300c00b6a96416446b56b76406b864364a37738563b00b00037637e64e64a0006b300c00b6a96416446b56b76406b838c37f63b6480006b364364000c00b6a964164437e6b56b76b864736264663b35c37f622646000647, 0x61c62238d64d39238861d63b36035f00000b64661e61364763838b6bc64300c64864963a39036163962235f36661d62061f61c39239364d35f0006386bc6406b86380006386bc6b76380006bc6b56380006bc00c00c0006406b56b76b86b96ba, 0x35f36064963a39037d63961664e37b36138861d64c61c64b36939362100b00035f00b64661364763838b00c6486bc38f38738a63961c64b64e36538d62136636963b61d37c36000000b64661364763838b00c6486bc61e35f38f36536763961f, 0x6a84924730ba1c345838b0006a82f92fc57537c00065765837b0006a800c00a36636700a0006be6c036700035f6c236064364037636600065565265339236000064f65165039135f0006a800900c0006bc64764664800b00c63864361338b, 0x4632650ba4920ba00007909c0b64630e91251095670b600037b6596be6c03666a82942901e220716b37c38b38d5a004161349207e0a156838b00007909c5676130006a829032f29433458c38d0006be6c036608d12538b0790b64f54581c338b, 0x6a869568d6792651840ba5a705119026f47338b00069568d6790542731924740ba00037b6596a82942902681e60ec38b0ba0b60e92654ba0b60006a82942902680ec38d5300411840b64734921ab0a158c0b60006a808d1250b60ba0ba0004ba, 0xba5a761319026f1e24f50ba0006a06385db08d38b67919f66b1256a869568d67a2730ba56c1e226f0f61f14bb0ba0006a869f69568d67a66b06510920738b61327356c26f0f61f14bb6380006a869568d67a66b5a726f56c1f50fa4bc613000, 0x66b08d0655a05681290e91e24ba55323d6380006a069f38b07908d0655a261300069f67a21766b1150796bd2f96956a06790b668d4641e216b2074f44591c30790006a069f66b1251095a238b0006a069568d67a67966b6385db08d12519f38b, 0x18468d2656bd6a069f66b1251095664f41a26130006956a067a67966b69f6bd0b668d0ba2f96130412651840791251095664f41a20ba00069f67a0ba2176bd2f96a86a069568d66b6132c82736380790e91251095686130006bd6a069f68d67a, 0x6a067966b0b668d61307e0e91251095660921a247216b5325532731f158c61300069f66b11767a21b07e6bd2fc68d6794651e216b20745a4f41c507e00069f66b11767a21b07e6bd2fc69568d67926518461346545a2071c54f4613000695679, 0x6bd6a86a069f69568d67a66b0ba2fc21b11761304108d0656380e91e24bc5532c823b5a04ba1290ba00069f6130656a008d6950416a867a0ba21b6bd2fc67966b0b668d5661a24f416b5325532731f158c6380006a869f67a0ba21b6bd2fc695, 0x6136bd32f69567a69f0b66a868d63806910b20a2f92fc6391e216b4f556826f1f11f50fa2734c26380006bd6954630414ba5a22c86390006bd69f69568d67a5662651e25a06382c821b5a26380005a05322c86380006a067908d19f459613000, 0x66b69f6bd0b66a868d0ba1ab32f6130e91251095660692f92fc56827338b04118447251e1c50ba0006a066b0ba13309c6bd32f6791ab6a869f69567a61363806520745946418423b5300442c52c84634e514e6130006a06790ba1ab09c66b133, 0x1901ab53138b0006a86a06790ba1ad6bd33469567a66b69f0b65660692f92fc38b51e1901c31ab4725a10410410006a86bd69f2fc2f967a20a6a00ba33469567916b1845302c52c85b638b0006a067966b08d12519f45a08d0006956a067a679, 0x8d04106510920707e07945a4651841f538b4fa09c26f1f15310410006a86bd6a00ba33469f69568d67a0412651e238b09c6132c55a053020a04100069f67a5a15312176130006a066b6a81386791ad0a109c13345e09c0006a069567a679173, 0x4670b600068d67a66b0f51f026e4c10a100069568d67a66b2681e60ec4be09c00064064307907e35b08d00062362406507e0006256260650790003693686270650006bd3670413660410006a86a069f69568d67a67966b6bd0b60ba0a11ad138, 0x69f67a67966b6b34c11321135350951a438b56a06910b20a4676130006a067966b0921291a245b38b00069f69568d67a6796b346916f20d1eb45d4f718f16d1865343690006a069f07209956a0ba00004108d69f06e67a20d66b10d06910b20a, 0x18653362313211356a6250006b367969518f04e6a04760440926246240006b368d26e67918f04e69f67a66b4f821311362362450756916f10d06e46962400069f68d67a66b0ef1eb2694695a306e6240006a067966b09512c1a445d6230006a0, 0x4d104a1892691320f538b53404e18f4776250006a069568d67966b6b36250f526e0a14d104a1892691294690995340441864756250006a069f69567966b6b362504a18938b0ba46913211356a6250006a069f69567966b6b361304e18f6241a2, 0x6236390006b30ba6a069f69568d67a66b56a21311336904a09506e5925a31eb0446256383690006956b366b68d0ef67a1eb2690a169f67916d20a62661304e18f47663800069f67a6791722134f86260006a069568d67966b6b36252680ec4be, 0x19a08846e62600004108d6b369f69567a67966b10d20d09c0a10b663b16d6246266136130000b669504108d6b367a69f20d66b10d0a109c67963963a18663b0006b362562663a00009c6956b30a16a069f67966b4be12910b3695330ba1321aa, 0x69f68d67a67916d1e620a4f764800004108d6796a01a466b12c09500933e0070026b369f69568d67a2680ec09c1eb24662663b1b616517f45b52f2db4eb1130695bb64600004108d6796a01a409569f4f046e05f63b00004108d6796a01a4095, 0x696520006486b36a069568d67a6794f71a21866511f026e5340996506500006b33690ba6506510006a06791aa66b13269f6955a36236436406496a834634808d32c64f5bb30d30f2f55db6500006a82d92db2c25cc64f00035f376360649000, 0x6e0006a066b4d155913236900038b04108d6b36a067966b3690ba1321aa45d0ba00064604100708d6796a01a409566b12c38b00933e0026b369f69568d67a1b616519a17f6521eb0a14b610414156545b2fc04465165200004108d69f650475, 0x66b10b06908d67938b45b06e1b64f036900004100700208d6b36a069f69568d67a67966b09512c1a438b64665263b1eb0a10ba06910b20a06e0950006956b366b68d0ef67a1eb2690a16a069f6794674be09506e18636917221347609904e5a5, 0x56205f20010446e17f52c24652f46205438b00004100708d6b369568d67a66b3696520ef1eb0ba0a13690006465696520006a06790921a247564600004100700208d69f68d67966b0692e63690ef4754f01b636900004100700269f2e667a20a, 0x9c63906e2c82b233431b59f6530006a06794f056219a38b00004100700208d6a069f69568d67a67936926838b6525a31eb2e64f056219a36900069568d67a2681e653365200004100700200908d6a069f69568d67a67966b33431b38b0ef157, 0x69568d6791862684f709c00004108d6b369568d67a67966b0ef1eb09c0a165104418663863a04400069504108d6b366b68d0ef67a1eb0a109c6a065163909263865100004100700200908d6a069f69568d67a66b06910b20a2fc2e638b0ef1eb, 0x4710c40d048d4811f036900004100700200908d6b36a069f69567a67966b3690c465304464838b05f20010409c6385a32461291a24621571614eb4af18f09c00004100700200908d6a069567a67966b63953315731b46252c17517f457638000, 0x16d62436900004100700200908d6a069f69567a67909509c16f1cc3692fc2e64f316519a17f52c09500004108d67967a09509c16f0070026a004436931b65256936900004100908d67909509c1cc67a16f0026b369f69568d56205f20052c17f, 0x16f09c65012c09200069f66b04108d6b300968d29a2a400729461357811367a2130720026a067936912c5696240921aa0920006a00926380920006a067966b1291a245c6380006a067a66b09212931b46854922862400004108d67a6796254c1, 0x9900004108d6b369f67a66b07221311346809500004100761300200908d6b369f68d67a66b09529a2a409206910b20a2e656d09c21311346809200069f69568d07204e5aa56d25f09c00004100700968d61309529408d29a6a067a67966b092, 0x67a66b0f51f026e4b706e00004100200768d09227e69525f61308d6b36a069f67a67966b06910b20a2e60955aa04e18f26e4761a21b606e50f0991a404e00009969f67a66b56b5781321aa10b20a45c6384f918653316f09900069f07209956b, 0x7269568d04426967918904a0020e51dc4b706e18f47704e00004100700208d6b369f69568d67a66b6130920e525f1dc27e04e04406e57821311309507204400004108d6b36796954b718f6a069f46005f08859c62309500004108d6b369568d, 0x269f67a04e0920721652004f004e00069f66b04108d6b311367a21307269568d26967918904a4b706e18f47707200004e04100908d6b369f30f69568d0442696791892d20026a066b10411f38b59f33e09200069f66b04108d6b311367a213, 0x69f67a66b09205f10446e06e19a4f91aa17218f52d09200007204108d69568d0442696791890092d20026a069f67a38b33e62652f59f21b09200004108d69568d04426967918900269f67a1dc1652004f007200004108d69568d044269679189, 0x66b10d67969504418904a00268d0e527e06e0ba06900004108d69568d04426967918904a0070026b36a069f67a66b64804e0720920e527e06e6465784f90691aa17218f47553418604e00007204e04108d69568d04426967918904a0026b36a0, 0x10b06900067a69f04108d04e20d00930669568d0442692d20026b36a066b06906e10411f59f33e3485495801f000900004100704e0b667a69f08d20d66b10d67969504418904a00268d06e45f0ba0ac1e60ec46706e00004100704e0b608d69f, 0x60635904a00007e0796d234f04400004108d69568d67900204404a18926900917f25f03d46e00900004108d69568d0442696791890070026b369f67a66b04e10d20d0b60091dc1652280696254fc1720090006b369f68d67a66b0f51f04d1625, 0x50004e00004e0690096a804108d6791cc1c86b368d47a4710ca2a448d06e0000096a804108d6791cc1c80c10c447a0690000096a804108d6b368d46e0c10c404e4fc2a22a448f04e0000096a804108d0c40c16b36791d31d547a04e000605604, 0x3b70e407200044e44f45034d06e0000096a804108d6b369568d67a67966b17f25f03d04e0ef1eb26929629a0a106946f0ca0d048f03d0000096a804108d6b36791d31d55000690000096a804108d6b368d67904e1c81cc06906e0d048d2a22a4, 0x26967a1eb66b0ef0a10096a829a29669f06909905f4f130d30f5700690000096a804108d68d29a2960696956b326967a1eb66b0ef0a146f0ca0d048f09900006e6a00720920a409509500045145234e4530950003b33b43b50e30920003b93b6, 0xa10000096a804108d6a033833e58509c00000904108d6b36a069568d67a26f1f12a252e33834658009900003d0096a804108d6a069568d67a67966b0ef1eb26929629a06916519a09933833e5850690004b652c11f09900069504108d6b368d, 0x68d27305404404a03d69f09947105f4f330f3065aa09c00006903d0096a804108d6b36a069568d67a67916519a09909c1f52732a452f33e34858009900004108d6b369568d67a09c0a15801f026e52d09c0000096a804108d6b36a0346348585, 0x59f1ad09c0000096a804108d6b369568d67a66b1f50fa2732a40a126f0f61f14c20a10006a006909904e08869f05f00904108d0a133863b5643010a100000904108d6b36a069f5805623463015640a10000096a804108d6b36952db2d2679192, 0x96a804108d6b36952db2d204404a03d67a24e24153909900069568d67a66b1f50fa2734b906900009504104404a0096a808d69f09906904e08805f09c30663b56204e00009569f04104404a09906904e05f08809c0a103d0096a86794f3, 0x96952d92cd05105f46124e24153905100009504104404a03d0096a808d69f69567a08805f09959f52f21b05f0000956a86b333e2cd3482d95c30990000096a868d66b04104404a0e503d67a1dc0696956790541920994b819026f051478054, 0x6913811756c05f00000904108d66b0511526b315f68d67a04404a04e1dc0e56a82462514c405400068d67a04104404a04e1dc66b0e503d08d6b30096a80540514b84dd24e2411571614c405100005468d67a04104404a1dc66b0e503d08d6b3, 0x43a43c43b2e105100044043d43e2e204e00000909204100000907203d00066b67a68d69504100908d6a86b304404a03d04e0e51dc05115f15205405f4b92d22db4d600900009500966b05113369f11568d0f66a804104404a04e0e503d67a1dc, 0xfc0a100009500905465968409c68309c00009505167c08809967e68068205f0691f809c00040940840b25e09900040740640525d0880004204224212ac0690004244234252ad05f00000905105400065639505100003d04104e05105804e000, 0x65c65d6a069669d69769c69869b69969a36900042e4310820d000042d3f82230ca00004103d0a40c40000093b80c100000b00a0b60ba00009c2a40b600004e05405f06909c0a137b09c0000a10ac3d63d90fc0a10001631643da0ac0003d83d5, 0x1b039911e13b3ca3b60000843a539c1b011a3993b70002243c43f913b3b541208422139c3b60001f91f841f3b50003f642b08422139c11a11b3d33b30003f642b22308639d11c11d3d339500067a36938b00066b36936900065665765865965a, 0x3690002e140d4064443a60871943e840b1b240e22339d40211c22439e40b0003993a711e0ff3bd40b3ca25e39d40213d40b0001772243f940b0002243b53f940700042740d2754060002e143c34d40e4452753b640225e4083690720873b73dc, 0x3fc42000065d65e65f40b0000e30e43b80e30000a713b39c4070003eb3ec1943b600069e2e143c38b0720d042b3f64383953b30823694260a43690003b62e143c40d40644440e4133dd1b219440740125e40936907208740b3993a70e40ff397, 0x39d3a13ba3b237b66040b4213ae1fb2224084161ff42400034d0aa4444250000e33ef43f42b0833153993a713d11a39d3a13983ba37b1b36603e03ee40b4203b24164213ae2204234084240001ff17e1f83e317742300065c65a4210001fd1fe, 0x1b43993a73a913f43b25e43d43e0ff13b40d43d0003d837b65942140b3971943dd1013cb1776603bb43e0000e40a739d40613d40e43d0003b62e140740d4060ff40e3dd3ca39c19417742443b0003ef43f0720e34243dc4253993a713d0ff2ac, 0x3e144f11a0723ba08143227a4181f90fd3c63ab0006a666b67969569f6a16a56a26a36a444f0003b439667a66044f39600066b68d69569f65765f65865e65a65c44f00039d3cb0e43971943be1776603bb44e0000ff13b40d4400000720aa3b6, 0x45339e3a23d022037b66040865965a40b65c47a00013f11a3bd4530001b239813e13d3d34520002e145043445100006e3f142643343505a2e14343ab4506a708144f0723ab00042b4321993eb3ee3151b33ec45000006e3993a73ab2766a73dc, 0x1fd3fc1f917d3e03960000723ef3dc4064443b240e0aa3993a713f11c0ff3d839d3ba37b2226603ae40b65c65a47a0003ef39642606e6a744f0720813ab4333f142b45143f45243447a3eb4441b44510003ef08331540e4452751b43e13df1f8, 0x3ab00011c13f3be3ef0002e143c3f143543d0720aa3993a73a911c13f3d937b65942140b44044e25e4073ca39c4060e43a61943eb1773964243ab00043f4513ef39642606e6a744f0720813ab3f143447a0833153993a740e2ac1013e139d398, 0x43d11c13b4073a039725e17b65637b1944023ee65942117740b3bb6603ab00034e4454103c43d322213c40239c39742317b3ee43d0002e14353f143c43d3ab1b43df3eb3ee1941b017817b4063a63e20e41f839c3ef3c43d33d02221640fc3cb, 0x43d13f0720aa1b43a73961943dd10144e39825e0e439c3960003f13970e40a73961781773e03ca1fc1f94193960004353f13964243960002e14450a934d13d45239d39825e19417d39c4014243ee17743d0002e14353f143c3ab4440a734e445, 0x4263f143c3ab3153963c43d33d00334244104450a934d13e40139d39842317d3ee3960000720aa3a239965637b1b46594213ee40b1786604240003ab3152e14353f143c11a43d13f3d865637b65942140b3963ee3ec4531db3960002e14353f1, 0x44f0000720aa0a713c43f3a039739c3ee65637b1b025d6594213993a740b01e43e44e11c44e0000a71b113c39743f00044d4103ab42343d34e44540222243d00044440103343d0003ee3ab3154443eb1b13ab0004453ec1b33ab00044d2e1435, 0x3b63ec0331941b345340e3d039927517c3a54190e41f80fc39d3ca16443b0000720aa1b43993a73a913f44f45143b43e11a1fd3ca4164233a900043b11a43e3ca0e442339d41610143e0002201fb40d45100031522211c40d44039d1fb0e439c, 0x6893ea3ef0000580590810824323a900022222441639600044d2e14354263f106e07243c3963c63fc43d0aa44e3a93df3ee43b3152223eb40d4061943f03ef3a63d03a23990e40a937b17a39c41a6591640101f83cb06e0003df2e14354263f1, 0x67c3ad67e17c25d6803993a73ac4084056816821ff6836856873963ef3b20003ef0823ea68805868968b3f043b0a43ef0000590a543943b00040c68c3f00003ef05b3c23f213b0a74463ef0003ed42b4310a50a71b33f241a2e168c43468b3a9, 0x3a71ff1fb4150e40003ae3b43ef2220e44090e40003ae31522240d3ad0e43ac1fb4053a70e400017e17a3eb4050000e40a93ac40e2204063ef0003ae39b6563ad3b21fd3a745217c3b43b40003a64063153ec4451b43b40003b83b23b40723a6, 0x90812e12e242e06e3693ef0003b93b808736900069e2e143c0d038b0723690a542643508208106e0e40aa3b406e0003b44443150834453ac0a92203ad3fc25e3b40000a734e3ac4450853ad22225e3fc3b40003ae0e40a73ac22025d409405, 0x4510002740591933a43a400027719605b3a544f0001961953bf44e0003f34281fe4032221fd40f43e00041c40441041d34d4032244084461af3a63dd08640900041c3a53dc34d08444640800003d0410811f90ca3ef42c3f722140500003d041, 0x10110244e3c217a3bf21d21d00041022441f44f3a43de45141d21d1fb41c40834d1af4463a63dd08621d0003f23f734d21d3ea42c1774533e542d19821d00031531644645300041022441f2ad2791fd41c3f33f834d21d44642d3163dc42c196, 0x8141f44640521d39f0fd3a44083ef21d00042d3cf11d40800042c3ce11b3a400003d04144641f41008142940f3f640321d1fb2ad2773c242c11b0ff31642d3dd1981973bf21d00041f3f640927941c40441040343e22440840f4291fd3c313a, 0x4142608145134e4342e127805c42f40e3a63161974323ed19845100003d0414260814332e105a27643040d3a53161954323ed19645100004100903d42940f41008144321d0a53b805e40934e41c43627621d00041d43727840900003d041410, 0x42166040b60400034e0aa43d4453c43fc08540711c25e39d3b40000720e40aa3b40e40000950540a902f3a639810102f00003d0090414260814513b808243241847a43434e43327605b44f3a53ed19559c00027805d3a61971983ed47a00003d, 0x44d34e0a713b40739703325d1b01b13a73e01fb1f941541a6061016130001ff1033cb60600043a3c43fc13b3973ce3a01b165637b3e06594211f940b66566066166360500034e0a743a3ab43d3c43fc13b40725e3ce3a040265637b177659, 0x13c0fd3ce6040004183e027a1b13a71971993ec3eb31542400044d43334e0a74263f107243a4350e43b46046054243c613c43f39c3973ce3e003325d1b06133993a72ac1014156063b40000fd11841a42b1396130004354263f16133d0424424, 0x69e06e43a38b0720a53f14264330820810a734e4323b443162360441841727a38b00041a6054242783a53de1b06230002ad2ac41742400043243334e0a73f10723b405e42460441a6052ad2783a53a71b03b400041a41b2786050001f93c6, 0x4303c543a11d0fc3cf59c00004100903d42940f21d0a44263f108102f44608243a3b811805e59c4303cf11d21d00042940f2e127842f41645359c00021e08239f43a00003d0090410a44260813df59c05e1993b83990823ed02f43438b47a02f, 0x3ce13c6250003cf43713e62500005403d04121d0a137b42940f27a59c0a442a3f50811f81ff3c16046230a51ae62459c0003a839a0fd6240004464030ca62300009c04e0883c142166040b60400003d04142940f21d27a4263f14510811f8446, 0x42a42f0a43f143a11811b3ce45100004103d40f42921d27a59c05c2783a61974514462e144342c0a46263f51f81ff63840363900031622142d3f72e26380000a405e43962600004103d4510a40a542a0816253ea39a1ae4510001396253ef436, 0x4513b859c0a54263f10810821f84320993c547a1034343fb39939e0a917c0323a603200000903d0414513b842940f21d27a4460824430a43f54391f81ff6234032e163842c59c00003d04142940f21d27a59c2e127805c3a6197451446639081, 0x2784163dd40e1f81b33fd21d27459c00003d00904105404e3a93b808105843227421d4181931f83c50fc1033bc45142f3fa59c27805c0283a60280004303fb21f59c00005a2761953a54510003e03a808221d00000903d04109c42940f21d27a, 0x22008742f59c0003f50aa3fb25d3fa27640f22208743062300067967a6a059c59c00068d69567b68568367e68267f59c00003d0090413a93b808105802821e59c31642f05a2763a541540d1f81b13fd21d27402800003d04102821e081058430, 0x3fb62325d3fa05a1953a56230000090953c53b842a3164302e127805c3fa40e22125d39f39d01d01d00000903d0410280583a93b859c08142f40d3dc2e14511b14303fb21d3ed2232743fd59c00068659c0723f50a40aa4006232e13fa1fb40f, 0x43627602800003d04103205842940f08142a0a402840001d59c62331642f41527601d00043041627862300004103d05843241827459c00003d0090413a93b80810580a11ff3c50fc10359c01d43227421d1933bc62327805c1983a601d00003d, 0x63943634e43727805c3a61973ea1ae3ed3a839a62463a3c93d110301d00011b13c10040d63a00000904103d0a43f50281ff1f80a53b82e12764514373ea34e1ae40d3ed39a6243164093c93d21036390001ae13e3a840e10240900040934e41c, 0x3205842940f0a463b42a3f56463b80811f81ff3a80884036484213ea40b4516603c91033d11633c83bb17d6500001931ae43964800003d0410582744396460000a405843b63b00003d04100903205842940f01d4430a40a53f53b80281f81ff, 0x19621d02700003d05404e04140f03205801d6504433a908142a6521ff3c51030fc44642942f4534302783dd1973fa2213bc3f602727421d02700003d4463b165165200044340021e6510004033b10aa3b100005400904103d09c04e0a137b01d, 0x41339c1022213c340325d02700004103d03201d0276500814430a464641f01d00004103d02701d03205842940f62345342f41527665000003d00904101d44603205842940f6504430813a942a3b86521ff0272e105a2764303fb3a52233f6274, 0x41227603200004103d4430a401d3db42940f05863b64839a0270324134534121003c26501fb4030270001fc2763c265000042940f2781023c31fd1fe40303200000903d04144363b01d3db0a405864839a3b844642940f2e105a27641245311b, 0x4103d0093b86234100a42ac27641a42f34e3163f24181fc21f39f13e3c339d05c65500004100903d42940f4466530810823b805e62345342f41527665300003d04144601d42940f4430a441f0270322ad27841242d45365300041331642c, 0x43727805c1973a665300000903d04142940f65302f4430a40a50284103b805865502f00004103d08108705e42e65500004103d00965301d42940f0814100a402f0583a96233b865541941534e31641a6053f341821f1fe39f13c3c239c05a02f, 0x1b36793e219365d00041943343541b27667900042940f02f27a65665742a0c443244601d41934e1b16053e165865d0001931ae43465800003d04108165700044642940f02f27a01d4433db6531ae3ed65600003d0410090a53b80a445143634e, 0x4343f32ad3a94190c139a45113c42f21f3c244600042940f02f27a65665742a0c444601d34e6794193a92760c139a42f3f213e21f3c339d05c67f00003d0413a93a900004121d67b00042940f02f27a65665742a0c443244601d65d2ac41a34e, 0x39c39768168100008611d39d39817968100031511c42f2e12e23f443222208639d67f00044644365665d00004108265600042940f02f27a65665765d3ed4464302781973dd44600042940f02f27a65665742a0c444601d67b3ed67f41a605, 0x2e16980c131569942c4476566980000410a569900003d69769800042a41005e27a3a71971993ec69700003d05e69600002f40f42927a69500004103d05868d00042a0c465d31567f42f2e12e24353d34384323a968444167f0000a713c681684, 0x7205841031642642d69c39c22169743c42e22040a3f965942140b6606616651f80fc4043cd13966300066166366100009207205869a08442e3b805e69c0000920720583d53a069a0843b83a305e11842e69b0000840833b869a0000c468d696, 0x69d00031644569a42934d0e34106633c13ce3d021e13d3cf39839d2e269b3fc1ff25d40169d00009207242a0583164454106630821183b839f43a05e2213f939c69a42934d4011ff3de69b17e3ec66300040f3de1b269b00005142a69b37b092, 0x3d02212203f43fc13d2e23cf6630003164454290a869e11811b3ce3d039713d3cf39819469e00031644542934d08241039f43a2213f94011ff3de69b17e3ec69e00009208231644541069a42934d69d11b39f43a2213f94011ff3de69b17e3ec, 0x27941e6a20001f91783a86a10001781ae40469e00042a0920580513164450823b805e43c69d69e66311b11a39a39f3a343a3d03d322137b0883f13f76594212e219640b3f83a566017d2771ae3dd0fe2ac39841e0a869d00031644566339c3ce, 0x44743843c6562e242c66300000903d43c43c00009531644542a41005109205869d42642d69c69743c42e66311b11a3da3d03d33c437b2e22203f73ac3f265942134e01934d40b6606616651f80fc40469e3cb6a13bf6a205d17c3a643c0001fd, 0x11c4334184150ff3c26501fb4036a30a705d39739d39817969d00004138b6a300067f68d3156974264356562e11991974333df3ee3eb27a69d1b141e3a642b03b69d00004e09c03b03b00005d08642b3ee1b169d00068d6986636970000c4699, 0x16303300044803303300004103d44b08144844800044a44944831544800044b44c44d31644b00069d0c168d6956974356a46970006a427a3a71991973ec6a40003df4161992783a76a40000c167f68d69531569769d4264353a73996562e127a, 0x2783dd19739944a1030330003c51f840c65744a2e14303d244b44c44644a00004144c44c00011d43a44c0004303d211c44b0006573d142f11a44644911b44a00004143a4490003f14262e10c165d41b3a71f81970993c53fa3980fc0333ce39e, 0x3bb3e911d6a70000093696a60006a53bd6a50003d13be1946a50006a441e34e13e3f23c62216a40002ad44d3a540017a17e3fa6a40001f91023c644d0000410590590006972e142f42a0c469d0c142665643205d0334184162790330003f1033, 0x93ac6c00000872224456be00003d08708700003d0aa6bb00025e2233fe44234e6ba00039d3ff0a80a90c16b900005437b6ac0003d83d90ac3d90000c442a4396576991396a64316aa1773c73c825d25e3fc6ab0006a73ba3ea1da6aa000, 0x3d0aa6e20000aa05e42a0aa00013b13c3cc6e10000a66bb34d25d6be39c6c03de13b1fd41d40e1ff3f568d6556963d06c213c3da3bf6ac42140b6df1ae41a3f10fc1783cd6e00003bc6606df00004e40b40b00009c4214210004474042236c2, 0x13b6e52793f638b38b00040c0923f43fc3c413b34d43441a2e22793ce21d6e53b839f0a61183974111b16e600021d0824110a71b13976e500042640c0592743a86e40006bb6966e243765708705c42640c3de3a60386e300004e09c038038000, 0x4394376571986e46e30006e00a634d6e825e39c13b13c3c43bf6e317d6e80006e00a66bb34d6e139c3971b11796e33fc6e465767b41042a68d6e73f14341f82e23ce0fc3cd0fd6e800000938b6e70006e609207240c08134d0aa43441a3b839e, 0x2e227927441d40e21f4121003a03973d11790133a63c405c6e700009c0130130000093a03a000003d04163b63b0006e00a66bb34d6e86e33c413b39c25e4043f66e76570874263ea6e41936e300041042a68d6e73f11f86e70006bb6966e26e3, 0x6260000873de6573ea6e36e00a66bb34d3f66e839c13b3c43cc6964372e227805c40e3a61983ed31642c6e93a82741004126e800004103d6e96e900008143b42c6e90000876576e742e6554372e227842c40e21f6e800068d63b64843739f3a8, 0x6e841042a6e24456c244768d3c42233f913b40a39c39717902111c0853980210003de42e10344944c3be1183bb0210210000540210210006e36e00a66bb34d0873de6e825e39c13b3c469662643727805c40e3a62231983ed6e800003d041626, 0x3a839a3ed63a1396e939c3976ea25e17968d6e73984373fc05c02100003d0410813a44083ef6ea00011d10240e6e90006e30216996e00a66bb34d42a6e244568d3c413b39c39725e1b13fc39f1393ce2e23cf11c11d3ed6e80006e00a66bb34d, 0x1b01b13ea0213e73ff1776e80000872246646e70000093ae6640006606626646620006576e00872246a639e3f43fc6b925e3fe4076e30004294316b96ba3fc17e25d3fe39c0210a70c16e00000a66bb34d6e06e30216996e86570873ea3de1ae, 0x66c66d66f67067105f0a10690510006726716710000fd1394106570876e813e0a86eb39839d1b33a83e008411b39c3971796e800044144334d6eb00041008765713942668d3f50fd41d4376e841c4360376e800009c04e03703700013c0a6397, 0x8511844344113b6740000093a33a30000090e36730003d908711e05f67200013b6713a00c10a76710000a613b3a067100004167567000044809567466f0000954486733a20003d96bb13f05f0690000093a205f00004e00905105100005139b, 0x6750000513a266f6703d93d80fc40c41a41965711844544442431567400041041d41c6576724244423d83d80003166743a10ac11c11d3a03d83a365642644144368d0590a713f4393d80000093a13a10000513a266f6703166730863a00c13a3, 0x11e11a4446f100041c41f1006f00000696746ed0513a266f6706ec3d913d6ee41410310141d6ef00011e11c4456ee0000513a266f6700a10fd41f6ed0006571184476ec0000513a266f67006913967167413d6753a10c10a96740000a813e3a1, 0x3e41994374392796f200041d41c3d82ad69941f3d80000693d96f13a06733a113d6ee41410310141d6f10000693d913b6ef41411e11a4446f10001030ff41c6ef0000513a266f6700693d96746ec6ed6ef3a16733a013b6f16740006f0103414]
private def c_0_1 : List Nat := [0xa74332e16f10006996730a93a041a11a4246ef0006743a30693d96f10a14106726f23a16733a013b6ef41c3d83de69b0a941f6462ad42e3dd3e508619942b4362773d80000696f10a14106726743a313d41d1013de3d86711b041f6462ad42e, 0x6741396ec4142ac40e11d44741142b27743668d6556ee00040c41a6571184244444453156740006720834446710000513a266f6700693d96743a33d86576563a94104470fc6716994194444336ef3a10ac13d3a06ee4346f105b3d800043142b, 0x6ee68d65544411b44713941967467400042a6ef65713940c6ee0003d83da05f0513a266f6700690ac3a00a66716ee13e6ec4146f142e3c468d1ff3f567100027a05a4366f10006ee4191396ec6ef68d69642e6ee0004374362e24396ef000, 0x6730a83a067413c6ec40c6f268d63b42a3f54373b905c1ff3c44220000413b93b90006944223b967a66b3b90006a066b69366b00066b69f68e69268f69169066b0003b93690814143b90006ee42a43767205c42e6f200069665542e4450856ee, 0x6900031605f3da3d711d1183a140c4416730850a10fd3a001d13c6bb41f6740003d83da05f0513a266f67006942241065740c13967168d65542200041f43966b34d41c43627767100041d43727966b0003d83da05f0513a266f6700696713a1, 0x6750006e80c10fd13941065706934d13e0a941c44139839d1b21b33d83a73e000f08439c39717942200009c00f00f00039e39917c3d80000510693a266f6703d805f3da4220a10fd6ed41013967565767244241d6744243e041c1b113c0a6397, 0x1776810002e22e16573ef40c66a6e31776681f866666240b4216e74294313ea6aa1b442267a0004106571390fd42668d6e80c142241d67543703713c43f3e06810a742200068d41c43603703700068d42840e44263b1394392793a86481983e9, 0x3f417e6906924424163e934e4061940833970e400022269169200011d08539d6910000c13a768e68f0a969000063b08644268f0000090543ae67c67d3ad3b21fd68e0002e22e16bb0e40c10e400000904e0e40e40004296bb1b40c16566e03ea, 0x3d96ac67a42a4326810e469011869369439d3ff67334e39c44122067a00025d2223fe44234e6940003f43fc6b96ba6930003c73c825e25d3fc6900002e12e268167a1770e41183bb3ba1940e40001772e140c4261f866a66866666240b4210e4, 0x6a000008622339d6810003c53d16a52e12e23d46ab67a43843942b3f66bb1b40c16566811773ea69f67a00069f39544269f0004383b334d44169f00068122344234d25e3fe68100039d3ff67334d39c4412216810003c56a53d12e12e23d46ab, 0xc13983e96733160856e03974413ea1b06a000005c0854296e000042640c67a43942b3f66a02e13c225e22139d44142f67305c3970c168168f6a56eb03811e3a739e17a6a00004423dd1af6a50003f642b4386bb0c169f6814426eb08422139c, 0x6a069742a0c40c10333a940c2e142f65d69d3fa3c21f811a40039919717e3ec6e30006972e142f0c103305943208442a0c43a940c69d44265d3df6234163a71976a43980a96a03f611a22139e3fa17e6a000042640c6a06e4274059198193411, 0x1fd27541b4153dc02d39a6e367b13c3c71f94233fd6e80000416e36e300011808239a6e300005409502d02d00042f3b62e24324064413fe41642321e3fd6a00000c169742a0c465d2e142f0330593a943240c6a06e32212203fd4001f8033000, 0x3300042f2e24322e14380c44353b66e86ec34e40d4064416a01fb4163dd3a941b1b30a139a6e367b6ac13e3c863a1fc0e43fd0e400042f3b62e24324423ff40e21e2753fd4154236ec00042f3b62e24322e14380c443525d6a034e44240e3a9, 0x1034156e80006564264410596813f63c66846a000043031542f2223b63fb39917e1953eb69d00042a0c465d4303f44352223b60593c33d343211d69700022211c3c33b60000c169d69742a0c465d0333f44350e422005943208439c11a11b3d3, 0x68d43503311c3b63cf6e827a41b3a70fc1993be3eb1da6e80000c169d68d4266560334344353df4184151993a72760ff42765034e4036e80000330c142a4300c465d31542f69769d39e11c44b6a04320593cf6e841b0fc41841527769d000276, 0x19545045000067934e6054346f20006e80c169d68d42665603343443569539939e1993ee3ec3d81da1b33c33eb45041122044f3c23f213a6ec00069d68d0334344356953156e839939e1992223eb3c319517a4273c213a6e800069d695315, 0xa83b80720000722760aa3b83a70a91b23a60aa0000920720814033f62772e241108243a3b83b111842a3cf05e13d3d043a0006e80c169d68d4266560334344353f16953c239c05b42b6f24503a727a4184161f96f33c64500001020fd3cf6f3, 0x68d4266564344353f127a4184161013c33cf07225e0fd4033c634e0a943339805b17939707200000907207200025e25d0720920720006e638b40334e43460509200009207240c08125e25d4334191fa41a43a6790aa3fc27721d1b33a60a9, 0x69d68d0720c40c169944743c65642c41027a3a71991953eb0aa00069d68d4356e80720aa3a727a4164152ac0720001993ec3eb1da0aa0006ec6e80c169d68d4266560334344353f169511a45022007241b3a71993ee3ec1b34114031f9072, 0x44717e6563f93e81771fa0000330c11b01da4444270c41b44263ec6563ee19643106e3954340720aa0000a945207200004106e06e0000c103369d68d6950720c469944743c65644442c42d0aa3f44382223b605b3c33f339913a39739c17a033, 0x3a513b38b1190fe40e43a00039d3983d838b0003df4101b421d0000c469943c4471fa0000330c10aa3eb3dc1b444434d1fa06e42c6564476a36990a705d3f139713b39e17e09940243d3d84243a60aa0002e206e06e0004453eb4343f36996c2, 0x69d0a90723983a605b13d39e6e61b417e09940143d17a4243a56e80003ee3ec1961193976e60000330c144741142b1b444f3ee69d00003321d68d0c142643365634d1b043443a44741142b1b403b05d3ee3a619845000034d0c16a30a705d397, 0x66466042140b01400044801401400039903313d0c16563a70696ac0a939868e1b342167b3ee40b6600226616651f90123cd6ec13f4100220001033cd0126ec00009c01201200005402202200068d0330c10aa1fa4263f145065606e43434d1b2, 0x65601443334d13b4346e56ec4313b43b33b40000093b43b400005d27940e3a63151983ed6ec0000416e56e50000c11fa4266563f13993a70330696ac06e43434d13d3c33cf02244741142b13f44f05b2773ee3ed4190141f901239c3cd220177, 0x6f33f14260330c134d13d0a942739d06e0223cf0220000c142665603344041142b01234d42740d2776f30000330c142665644713f42b4113f10696ac43406e05d2793ce68e3a641a4211981f901240b3ee3cd6601770120003990330c11fa426, 0x330c16e83a73993b44400150c469944444734d65644542e42c08639511c05b39d39839739c1790220000333993a74400690c14266566f302243406e6a34273c23ce05d6e50a727939740e3a61b11793ed39d0150150004480150150003a7399, 0x6563f102203321d19927a3ee4402e169d19543402e3eb34d0a93983a63ec11931539742441705b41944d44000005409502e02e0000221993b468d0334504333eb1b044000002268d0c10c46991fa41044727a6563a742c1991953eb3b400068d, 0x6a011d01400001242a03339913f0c10140593d44323a90c431611b43044267a13d01500001242a03339913f0c40150144333d113b0140000330c168d0223b44266564403a739901527a01441843334d13b4340126ec6a30120000c168d3b4426, 0x1b043405d43a1983a641127902200001242a0330141b40c16563ee4323a90150c406e69d05b43402e6e60a939802200001242a0330141b40c40c142f3eb1b01954410aa3a901500001242a0c40330c139913f0140593a94323d401544134d442, 0x1f922141e3f234e02e00011b39c39722140313e39839d17902200062331542f41527601500001242a6bb0140000c103301242a0c40141b40150224260594323164423ec1b201200001501242a0330141b40c40c13a96564323ee02243334d, 0x6bb42a68d43c4476e23ab3ee0330aa43406e05d1984333a60a61b04243a50330000126e26bb42a68d43c4473ab03334d0a81b243339805b6e60aa0000410d003300068d01442a0c44003f44430123150834424302e105c02202e3c639f05902e, 0x39a39f1780aa0000126bb42a68d3f142643c4476e20330aa34d0a81b20724333983a605b13d3c417e09940143d17a4243a50330000126bb42a68d43c4476e243444506e6a305d3154330a61b03a539742413b1193a63c439d17c0aa000012, 0x42a43c44768d3f10333b44344453154312e24330a61b03a539742413b13c41a3d00aa1f866009940b4210330000126bb42a68d4470696ac21d6e20a81b23983a613d13e3c43d039f0aa66040b4210990d017e1ff1fe3ab4173b40000093ad0d0, 0x8343006e05c1974333983a63ec27967b4116e502d0fe3a502d00003343501221d42a44643231508343005c2e11974333983a63ec2793a841102d3a53970fe43a00031644943011811b2e13ce40b00068d69643521d0000120696bb6e221d6ac, 0x43a00013e4112771023dc40d3a61af69d0000853c33982223f405a39739c17945000013a1af39844000001242a6bb0c443502d0833154302e105c27943340e3a61981af3a539711a1003bf43a00001203321d42a4263f143540b44643243a315, 0x11c39d6f400042a68d4444106e83b63f834e42d44721e4044233eb3ec1af6f30003b64286e800011a08322039c6e600068d0c44266570126bb21d6e500001242a4320c46bb43544643a42f2e12774304343dc40d08519519644045011c69d3bf, 0x34e4474382e242c6f66f86a222225d3dd3f71981af44967b6f769800016334e0c160639d41e08503b3dd1981af39a6f76f800011b1003dc6f70000c442a68d42c4473ce3c26f56e339f17b3dc1fb1fc41e6f60001391184476f50004456be6e0, 0x42a68d44441013b1634356986e83b63cf3c334e42d6f525d44743844939a3f71963dc03a0ff41e6f400009c04e03a03a00042a69668d6e66f36a242544508511c39d6f300003d4254250004356986a20000c442a41068d6986630c16f46e6444, 0x6986e83b634e42d4474386f66f721e4044233eb3ec1af6e800042a43c68d4443c13f911842e42c69242d2e26f76f700003d6f76f700043941044534d43805e27a3a71971993ec6f700068d42d44939f39a3f819617d3dc3dd03a2ac41e6f6000, 0x6e800004e0540290290004293f42226e60000124293f46a26e00006e66a20c46bb21d6e80e46e022211c39d6a20003b64306e80006e642a44468d6966f32226be25d34d34e6e86a244742d6566a20006e642a6966f468d4444103c239c0a6435, 0x6e544744434e4450856e841003b2e23a61986f43f141a1f81f909940243d6f86e16f40000a60213971b06f800069939a1396f33ce6f400010013c40d6f300065743a6e544544741001269669521d6e06e63ab0856993d03f36f503b39a3a6029, 0x42105d65e0aa65f6606fb00044804e65f65f00004e44865e65e0000696ac34e4343f36990216f81b06f33dc39a39f2ad65817d6043e21f96fa00065743a6e544744434e6e80126966f43f36be6f83c46f96f400013b11a4446f900065701243a, 0x6fd00001269621d6e06fa3d01396fc0006e03d36fa00065743a6e544744434e4100126966e80a66f46fa03b6fc3971b01b13ed6f40000124446fa34e4106f313b3d03c46fb4021ff3de1b017e3eb6fc0002e20696ac0a602125d17c3f76c03a6, 0x6f93d03c43d34231393f16a30002203fc3c425e13d39d6f400003d6a36a300008305e4316a300065743a6e544701269644434e4456f44316fc6fd6f86133f36a361300065701208534e0a66f839739d1b111c39a3d010261361300013c13b3d3, 0x4474100126963ab3156f94453d03c434d2204014233f16046996f51ae39a6f400065743a6136a36e544701269669521d3f46e06e80836992203d034e3f26f527739a3a51966e80006e54474100126964316fc6a33ab31544534d0a86f439c401, 0xa86fe1633981b37006fe0004463ed1b270000001243a6e54450a834d0696ac6a34474106963d03c46fe09940142125d65e39d65f1646606ff3ed39a0336996fe0001ae3f14330aa44f6ff0001ff3de69b17e3ec6fe0000696ac61365743a6e5, 0x6583f102d2e26ec0aa43313c7030006136576f46fe11943a6a36e54474103ed3ee03369939a13913c3c13cf3b403b2e23f221f7014026731f81777023e23b400019867b3ed1001da3a570200039d39821f19844570070100043a6e5447012445, 0x6e54470126f46fe1193b47030a81b33983b40003b46136576f46fe1190696ac43a6a36e54474107037043987056737030006043bb66065f65e4210996c01f821f3e23f32797050006571984343f33cf69917d6f539f70400043a6a36e54471ae, 0x3f143402d03b6ec41a39f1f96ec0006991ae39f6046fe6ff03a1fc3c26ff0001781f93e16ff00019617b3c26fe0000696ac34d0a81b33a63982ad13d13e3d06ff60466065f65e4210990d01f81fe4193af6996f40000093af3af00061365743a, 0x3cf6f821f39c4016f41f81771da3e17030000096f46f40000e305b3a639a1026f40000696ac43a6a36e54474100126966f46ec7036ec0007031b11964333ce1397030003970a66ff4344332e27030001ae1393ba6ff00043a6a36e54474106ff, 0x2203d339c11b6a400002d3a903365d31544201221d43040c05943208305c2e11973983a63ec0386a46a40006ec43a6e54470127030a813e39d39870008339739c1797030006ec3ee43a6a36e54474100124453153ed0331393c13ce2e22773f3, 0x834171fd0d042165e65f6601ae0aa43305b6e80001966fe43339f6996130003f16041ae43a00065701243a6e54476136e83b46ec70339a6996a43ed3bf08331539739c4450a813d39d3981793b400002d01203321d65d0590834326a43f46a2, 0xa60a744639f3a30836ac3eb43a0aa3ba66065f65e4210990d042325e3f43c205a6fc00041101234e6e84466ec6133970834444270c405a4356e80004326fc6ec0004111b334e0120696e26bb4250a86ac42a6a33a639843a13d3d03c4613397, 0x6a34446130000123976fc4277056e26fe4316fc0003976734270696fe6ac43a7036991ae39f3ba66065f65e4210990d01f817d3e13e24247050004334342e27030000126bb0830a64446fe0000124460834444270c405a435427000397673012, 0x1ff6c04024216fb65e65865f6607040006573b467b6134114186e87030c46991ae44444539f3a33151196ac70443a3bb39866067365f65e4210996c01f817b3e13e24246fc0004326e56a34446e80004114186e86136130006fc1b16134326e5, 0x1b13eb3dc6134183f121d13b3d03c442309940243d6fb42443d0000c46e543442f2e27050004111b16130127040c46bb43444643505c1980833a63983a50fe7040004111b161341801242a4456963156954170690a613b6ac3a53d03c44241fb, 0x39f3a30a613b25e6ac3d06c066042165f65e3e20006573b467b6fc70470544542a4111b13dc61341801219843d6991ae3a36ac43a3e20853a63980fe3e200069669542413b3e23d03c41f86fb4023e20006570123b467b6fc70470542a696411, 0x34e6e54440126961b30690a86ac3a639843a1631190fe3d03c43ec42309942165e65f6601ae1784193cd0fc43d0006573b467b6134110126fc3e24326ec6966fd3e20006fc6573b467b61341101270470542a4456963e24343f36586996e6, 0x2e24333e20003b441165741867b0126133e234e1b36e843d42a0c46bb3f16794334464270a11f82e21963c54303a50100856583a60fe0100003cf4352e165800009c01001000034e0126e569644443d4463f46e03ab2203da4016ac42343a43d, 0x41167b0121b313e3980a84460853e26e56fb21d6f53e200068d3cf2e26133ce0126986bb6e23d013b11a4446fb00001268d69621d3cf3d03f46986980006570876a642743d0596130003cf06e42c3ce11a43d0000c138b05d42700042a4300c4, 0x1221d3f440005c2e117739842f19711a3bc6fc00068d6556a50006570876a60382243c568d4266ea3cf43d69938b42b05d03800039e43d68d63b0593d267a40c11a44113c13b69f42b3f64006a01f941e0380ff6a53dc0380006576e80103b4, 0x3ce7046960c170669913b6f06f00000c138b69905d42b7060006574260c46256717040000124103df0c46bb21d02f3c53d267a6fc17e6a23963bc3f11773960000124106bb02f0c421d3df17e6a23bc1773c83962221fd0e441b11b59c396000, 0x3de70800068d3d267a3c50c163b05970613c44111b4312e14363f270744221f3ff39d6737081971b43be7060003993a73ed3ea0ff1773a53be1db7080000a93981b21b33ed70700042b3f611b6816eb44270600002f6574266ea3cf42e0c43ef, 0x7090724423164410a71b06843973d313b70900042a65742e63b40c4314293f53de3ea70934d6eb08470a3fc3c61ff11b41c39c1fb7090002213fe1f91771f81783e770a00043942a6574423164416843d33d43c610368141d70870900010111c, 0x6f065770011b6ea6eb0c443b4393a827410041270b00004143b43b00065713c1b370063a11b6ea3a844163b6f000039665703802f6f068d3d267a7066bb67113c43641c2e22e11002757093a841d1b30a839839600043143942942a65742e63b, 0x67539d39817c70d00016411d4426754096aa67500065742e42970c13c4362e219443170963a11b3a84413e864870c0006ef43913b0591983c43a81ff6463b970c0006a53d203870b05c0a842970b0000383986f039d3d270b19817d3f670b000, 0x3c86936ef13b0213c417e69300042e13c4362e243170970d63a6933a86486930004311ff4143de1f870d63b4413fe11b08417a39770d0004314290c170d6730a867570e3c83ff13970d00025d17c3fe39c13963a3bb3a81ae70e000431429452, 0x47a3983a719703800065744344663b6ea70b0006a53d269367a6930006a53d23c503865739670b6932e105c39d3981973de1ff27840e70c4434460c422343640313c6930006bb02143670c00070b6a53d23c50386573964296bb70c3bb3be177, 0x42a68d3d03cf3c139642e69343c21e4440a613b3973ce1b02e23de0213fc6066060000380126e26bb42a68d42e3d03cf3c14312e23ce13b4443f27016730a844521f3cb7023bb3be1776930006570386930c170b7064266ea42e69942b3cf05d, 0x39d3981ff40311b17d6fc3ee7010000380126bb6e242a68d3d06066a26914473ab6fe69311a13b4446060003cf3c13ce2e26933fc69300039739c19425e3bb3cb1776930000126bb43c4444250a613b4453976911b00216910000380126e26bb, 0x6060383966983c53d26fc67a39600069842a0c47016fc3f41ff41b1f83c825d2223fe0e413c11b4384112746fc00070169842a0c40122e105c42f39811b4320591983a83ee2746fc41b1ff6fc00069842a0c40123c14351f82e105c41b6f242f, 0x3cf3d042e4494312e23ce13b4444331fa0aa39a3bb19843300002f42944669542a3c53d40c439644a6513cc44a0003c544a3f14000593960c108744b2e23d142f11a44a00040f02f1ff3960000386063964294466953d267a2e111b42f038000, 0xfe70b0000c46bb4260c105970200043365703868d6a53cf3ef42e4260c13ce42c0c46996066fc05d3c62213f213b3991971993be70100039838b19713b3a727a0ff41c6fc0000c142b05d47a3983a719760600003801244a6bb6e242a68d3c1, 0x5d6a43983bf1986a400003843365770142940f01d4466954433db3d23d40c427803205964839a4330004336570387013d267a3d42e270243670e42e05939a1981933bb7010002e213b42705c0a639d70b70c70e0001971b03a63983a5397, 0x3d06a26f939739c69317b3c00380004336136fb68d3cf6570876a63ef42642c43d08139e3992241993693b30003be3cb17c36900003d00904108142e3690a53b30810004330383d267a3d42e261342a42f0c411a6a439a1983bb0aa1933c1613, 0x27a41d4340006e568d3c10380126963d01633ce6e013d44511c42e44c4474312e23f34346993b36f844421f3ca39c1773ba1963a83ed6f41da4330003ee3bd1963b30004336133b30126980386bb0380000384336136fb3c668d0126986e26fe, 0x68d43d3d04336a539919939e0c16576e53c10386131953ce42c1196930006574266993bd1641193c042c3dc3e827617869e3f622444f41441f1f86130004336a565768d0381633ce3ef42d11c42e4341991953bd43d00011c69513d6e53a7708, 0x1b043d0001974330382e13d11643d43c142642c0c41194363dd3e92782790aa69905d41e41170b08443d00003868d3c16e54336576a54260c169943d39e3993d019969342d06e1973ce3dd3e91642783c017869e3f622427941441f1f8433000, 0x3964316bb43970913e6756a40000381641633d03bc69369800068d3d43bf1936930004330382e13d11641633d443d3993bf08705c1983de3a627843d0004330382e13d11643d465719743d0590c16a639a05c1933a63e93db0fe11901d40d3dc, 0x6fb4294316aa13d11d44240e0c46486fe6fe00010211d3a844263b6fe00065711c6a622463b3f444213d6fb00043d6574333c50386983d13ef2e23d46a46f411c6a622463b3f444213d6980004293de43113d10111d40e6f40006573c4399224, 0x3d42e23d11633d03c405922439639a7021981934363e91b01193e819400069843d4333c50381643d13ef2e26fe3c422417e3964313bd11d19417a1b03dd39c3c74062750847010c16bb19400041c40d1ff1f843c3b97010000381646574333c5, 0x6983d405970239a4371931963bc3e83ba1b21193e97080003d11643d470243643713a6980006573c50876a62246e739e42111c65e42d42865f66a05963b13d3d440c40013e1f86683f66661f96621771783e743d0006574333c503843d698194, 0x3842942e13d4377023d46fe6aa0001946574333c50383d03c422439670816470f6a443117e11d6aa3bd4281b013e4393f60c440c44170a6a40001646573c522439669805970243713e6711ff3b93de27417e3a83bd19670f000038433657194, 0x71021f39c3c76736683a668e66642165e65f6621773bd1951db3ed68e0004413dc43f1953ed7100001b41953bd70f00040f01d4462763164126fe00042813d40f01d1014136aa0001946574333c50386a46aa11c6fb42d6a40006a4194657433, 0x3d443913e70f0003ed3bf11d6aa00067066f3a20516ac03843319443d6a46571633d16aa6fe13d4370c470f4263de66a68e68e0006576a467066f3a20516ac03843319443d1633d16aa6fe13d4377023d411d42b6bb0c10c440c3f33c5101276, 0x4143c51641193d47083dc3e87023c14260fe4371f817702c3e571200009505402c02c00070f1641193d471169842c01d4430593db0c464839a70f00027644e3dc7110003c53d16fe70f1954513bd39e17e70f0003d13996aa05a6bb397437196, 0x3a81f81024137120004333d168e6a43c53ba3bd39717705a3c939917e70f00068e67066f3a20516ac03843319443d6a46573c570f3de40f6981957123bd39717e05a39e6980006a467066f3a20516ac03843319443d65768e70f3de40f698195, 0x68e67066f3a20516ac03843343d6a43c53d170f1953993bc3de05a27639c71269301d44639613e4122214036a40006a44333d167066f3a20516ac03819443d70f1953de27668e3bc39969842865742d3c570834d13e6bb41c4391ff0591933c9, 0x68e6983c11776a43df3c041b6791ff1780920920000090920920001f81773df6a40003a919339a6980004266e419368e00043303867066f3a20516ac65719443d68e69842d6a41643d470805901d44339a3db0c464819400019469842865742d, 0x3c970841b45142f1194301982783dd02d0004491f859c70800067931542f3eb1966790004303ec1986790000381631640923bc4333d419401242a6bb0c43c53c13d002d44942f44e7113dc41b2771f841802d0004333d419401242a6bb0c43c5, 0x67066f3a20516ac1641633d444a0923bc02d42640c6e466a05967939f17e3c91f866859c66666265f65e42170f42f3e819602d00069a2216c070f00000969a69a0000381631640923bc19401243342a6bb44a3d40c43c502d3a939a67917e3f4, 0x43044b31511d3b37123bc1773c14001933a827727441541b1ff71300017e3f405a19539771200001242a6bb4294462e111d43044a00043302d3d119401242a6bb3d444a0922e244b3bc3ba19519669739a09200019401243342a6bb0c43c5038, 0x2d3d109244a7137144323b32e205971244b3c13bc17702d00001242a6bb0c411d6564304422e22e113e43871400009243302d3d119401242a6bb03871343211d4302e13f40e469a22039c71300009243302d3d119401242a6bb0c43c50382e2, 0xc46bb3f143544940b11842f2e165843044c0380006570123b467b41101003834e13c1b13976ff0a621d4466ec42a0837050100000103b44116574180126e83e27030c413942a44444502d6963153d04171030380000384333c519401242a6bb, 0x4452234023f31ff1943de0856a239d3d32e21980583a617b3973a50fe05800003d0410580580003f70583ff42a0a405800017e1b03eb1940000386e565701043c44441001269611802d3d06e069113b1030a63973de1b009200001065701242a, 0x586fa1943dc17b1963f70100000926570120386960106e544965639a39f3f90586fa3a36ac43a43c41019441e1fb1ff3f72e23f86f66c21940000926570120386960106e544965639a39f3f90586fa2771fc3f719400043c4444100124250a6, 0x39a44e41b3973a52740fe4113a61b317d3f33b30001941641940004460853152e269d3f32223f405a39739c1961793a83a610219400001042609200001242a69605800042f68d01042c0380006570120106560386e569643c09244939a39f3f9, 0x69d31543041627969d00042f41527769d00044c43368e44b00044c40b40c4330006a440b3fb40b0004306a44323fd22340b0000380123b46bb4253c43d36be3f32e23e20000126e23b400003801205869605a2e10c443209205919439f711, 0x17e6df44e00021e1783e86be00001442a0120923c502d6606936a401d4006be68e3d44326924300e411b69a22039c69300002d3a96241933d44321186be00002d6606610140120923c540c66541b4001ff3963df6a217e69311843241869d693, 0x1b67f39739c39a17b01b00042a0c465d01267f45069711c05a39739c19517b3bf67f0000c409201b44140d3fe3a90fe6e239a3a641e1b301b0001fc22140d6e200009501b01b0000126960151ff6c200009203805944e39f39a6be3eb193400, 0x6ac65f42165e4330000920380126df45119541b3eb3e870817e4004330000580c43150382e101269611c11d3e23da6ac08544b40022201b0d065f42165e01b0000126960580c46933150382e105a11c11d3e23da0852223f33fb44e3c64336c2, 0x2e143044b3d23c30854503a16a022340339f01c02e00009501c01c0000580c443340001269643031503808511c3b311d01b67444c3cc6ac3e82231950d06df42165f65e44b0000126964300853150580c46a22220d03c33fb3b311d01b674433, 0x68700004168668600001069742c2e242d3b63b600069a22111a39c69700040340422467f0004386991396a66fa67400001442a4300e444e00042a0c40140126a23da6744300e408311b3a044c00059c68d42a0c40144430123f401502e038441, 0x67e01042e4260c46a66722246996ac4044211f965e66565f66102d3d011e68000067e68067e00000968068000067e6e867e00000967c6e800005404e67e67e00009509c68268200004e05468368300009509c685685000686687687000041687, 0x42e4260c46800124106e03d06743cd6656e866165f65e4216ac3a008342c4122773cd00068868768568368267e0104260c466566165f65e4216ac3da13910044741243c6e80006a41f90fc6e83cd3cd0000fd2743d06e8000688687685683682, 0x65b00001205f2246ac09965a05f00009c65a65a0003f401042e4260c46e011e6a667222402d6996ac09967467f4213b665e41165f6603cd6e842c3dc2776ec0003c101042642e3f431522067442d3f72e26e800068868768568368267e3f4010, 0x6ec3d03f408705f65b65e65f66065c68041141e0c467f2246726742e205b42d3973a56e66811fb3f34010190190000950190190000104260c442e6a669967f6ec3d06746e842c3dc2e22770ca41165c00065b65c65b00009c65c65c00009c65b, 0x42e6ec3d06743f40c443c42c3e84442e242d6e66923f33c33f80aa13a05b39765c00001042642e6ec3d06743f40c40876a622405f69965b67f65e65f66065c68041101942c31569a22142d3973a54014270fe13a40e01900001042642e6a6699, 0x66566165f65e4216ac3da13944743c69242c42d2752750004124132752750000104260c43f46ec3d001965c44769913939a3a31ae6ac60405f0190000103db42e4260c43d066065f65e65b05f0874100a11f86ac09965a05f000019012010426, 0x1042d6e60863f344065a0003cd68868768568368267e3f401042e4260c40124106e03d02756a40fc69e3a83e06991fa66340444442d0350866923f33bf4400203ca03500005402002000044803503500001268868768568368267e0104260c4, 0x1042e4260c468868768568368267e3cd0350876a66726996ac43867f41f41142165e65f3b63d039966165a6650fc0350003cd01042642e0356a669941141e4383f422468868768568368267e0c41da0204013ca65a05d3a64401fd40265a000, 0x2e00039c0140120152e105c3f244034e3a541e2ad65b00044c6ac0126a201403844e0852226920d042165e65f65a4332e144c00065a0c40926e53f46fa2e20593fb39a1936796df17e65a00042a05868d6fa0193d02e26603f803565a0003f4, 0x4326e468e1963e859c00001242a0c40144436a231508322044243039c59c43211b6fa3c62e105c3f213a39839d19717d3bf59c0006e468e1983e959c00068d42a0c401444301259c02e44c31508322044241643039c11b65b6fa6e468e1983e9, 0x3d53d60ac3d500065701042a68d59c00067e6826836856876860990100926880c43db4101f840b00068d66a42a0140c440c02e0a16ac59c3f44006681f866609942165e65f66268e43240b3fd2e10383fa22102e00042a0c401444359c03844c, 0x104144460326760000322ac27841242d31603200006967201d6630003d506941042a05865c0a168d6953f46e005f27565c0000513a266f6703d665b6783d942a41068d0fc3f13db6f53a369965644765c00004167765b0000416763d6000, 0x7037056a244743c6f70383d33e265a2e222242d3e20003c101042669913943a39a70500068d6963f970300005842a42e68d6ff00059c65c6f60003d506965c6726636956ec4433db43b6483a33a813902765c00001042e6776ec00001d676677, 0x44743c42c7031f83db1781773f63eb1967030000104260c444743c09940469e4216be65e1db65f6a76607030000c10104260c40aa39f39a3db1f93b54110993f542165569665e43c42e65f3e86601db3d03e93bb11c6f70006e56ff01269668d, 0x6a669642a70e0000c10104260c43a43ce44742b1646a56a63cf43642e44670e3a40006f70c10104260c47036a56a63f543942e6777041f83db4146651783af42165e65f6617083ce4361643cf70e70300019605a2763a57080000104260c4410, 0x104260c46f77033a83cd1f90fd4043f63a41f82e24104086a56a67044463a40007033a86f70c10104260c43db66568868768568368267e42165e65f6613a471142e3cd3d00876914473cd0000c10104260c405870e3b96ea3ed4517110000c1]
private def c_0_2 : List Nat := [0x4380353db05f6e067f1f93b64113b600002e0920c46f66ac42a40b42165e65f3e26ff0580121fa43c3150833a46a344542d34e2e23f22203f43c40a86f913d39739839d1793cd0000104260c43a46ac0693a36ed3db6ec70e0190353a40000c1, 0x65e65f3e23cd4084456ee4252753c43b411c39d02e0000123b46bb3c44446f96f83b40000920c44450584100126a22223d005f4022751f82750000920c40583f40196e003505f4250000920c444405801242534e3b64080000104260c43f4019, 0x1f01f00068d42e02e11e3cd6606616650926550c16996e53ef42d39511c3c33e21f817741f0fd44f3c03e200069e4041f92233e03e200002d3d011e3cd0000996e73b40000586a627500002e05800001202e09240b0c46f642a0586ff6ac421, 0x11d39a40800013d1b23993e200068d02e42e3cd66068868768568368267e6616650926550c16993b66e56f611e3e242c31508111a42d3c205d40839d01a40e4022791f841f01a00009501a01a00025e4041f817741f3bd27901f3dd408000054, 0x3d825d2224013ca42d3dd3ef42c0813b74270fe01a00002e68d42e3cd6606616650926550c16996e501a39e68041f0fc41122469e39968868768568368267e3b63cb4023e234d40840122002042c40d4060fe42d39739505b3950003a63dd086, 0x31639f3e817b1b01963f24060006573ea6df11e3cb00002e68d6e542e6f66ac3b442165e65f01a3f93953f83ef42c3f722001a00002e25d2223f742d3ef39500068d42e09202e6550c16993b63cd6e566066166501a39e22468041f4110fc395, 0x6e225d3fc6800000a613c3971b00213ed3c86e94270000c101d1984316fd11b40b39f3d317d1633c842500065740b68d3f54371f841d03740b00065542e4374362e140b0003db3f54396711f83c143b6464113a84061b21984374060003e96a7, 0x6f70003bb6a713e1024314373a605c6ee0006996576661f966839f66a6256ed0000c101d39a13e10268041d1f86a30000c16573db01d1b21da4373e83ba19742e66a42539a3a86806666684250003c168d2744374274362e143163a6e93c73c8, 0x7030006531954173e83166ff0003bb3e93e83ba1196ee0006573db01d4066994253bb3e90c13f56a36ed3c12746ee39f6f76f943734d0a84363a605a1952ad3a56ed0002e105c43670b0a66f90004313d36f76f70003162233e83c817b1633c7, 0x22439e0160006573db01d4066990c14253e93bb6ed3a86ee1b14366ff1964316a739f0166f70160004376573db43640b2e26f76f70006573db01d4066993a802d34d13d4366ff3d37031960163e801600044801601600039a1963ba0aa1933c1, 0x11b39c0200000a701c39c6a700002e08711e39939e3b46726a62200204410a701c39702000008711e22439e40600001a02e09242e0c46a66723cd3b43f56996ac42122465e3f43f965f6710161f86616653cd0003f566066202d3cb01608711e, 0x876a66573fd3c622439e11e6ed44231511d6a06f700034e13e4413d211b67a6ed0006ba3ff34e4413fe2216ba00002e6726ac3b442165e65f3cd6a663b40c05969f66a01a66866666266102d40611e3f53fd3d31f91783e00206a744169a, 0x1271100065770300005811e6ff0000584066fb00005808769f0003cd01a02e6a605963b69f40c0206f76ff11e02d3c53d40fd6fb3e03d267a43f11a4410200000203cd02e6a605963b69f08739e3d36943ff0a913e38b6ff0006576ba6f76f7, 0x4302e205c0383f42203fa1ff41869d0ac0006f60c40926e50694466724320590126730833a10381942e24307170000fd0fc4187160007037147150000144324463ee67971400065701068d43201259c6bb44641869d713000703432712000703, 0x44e3a32e265a43241871600001244c08322011b39c4180002201ff3fa3a300042a6930c43a10000ac6ac3a00000696f60ac0c402e4436720ac0000103a93d53a31180ac0ac0003d90693d56f64460c46e567201243271641b7173a00ac3a1085, 0xd03b300039908702e01068d3a92ac6df3a17160853150383dc40d02401b3f46e665a69243219401b0003153b301b01b0000ac0103a959c39d3986e61791af1db05a02439c67b39a01c43e02400005404e02402400002e01068d4302783f41fd, 0x8702e01068d7173f41ff1fd0993fb42165e65f71631503844c2e243201b00008702e01068d2784514300383157170003a039908702e0103a968d01b65f65e4210993af1ff3f42783b344b3c303825e05a6c001b0000123150834306c005c25e, 0x1f842341b3f401b3b341a7162e227605a71744b40d3a50854504403b300070344b44b0007034307170007030387160007033b33b300001b1031017160206e065701b00027827a3d271600001b01239e6571ff1fd02027827a3fb01b0003a001b, 0x881f841008105e3b80a53b53f605e00005865571d00005871b71c00001d0920c467170469965339f4171f971b00042d3e919771a00042c3e81957190000586e771800067e68268368568609971101059c3a96bb68d0c43af21e712446713715, 0x3de17e1b03e43b200004e0540093b23ae00009267e6826836856876883b33cd0997183ea7193db6861f871a31671c05e71d0a56646c025d17a3c33971190a500003d0410090540a467c67d3b83ae0a505d41f3b22790a500003d0090410a4099, 0x68568627444d3b800068d67e6826836856876866893ae68c0c443b6a13af3b200004168b3ae0000993b371867e6826836856876860923cd6886ec0c43db3ea1f871971a31671c71d6640a56733ae0d04243b241c0a50000583b23b20002241fd, 0x3b37183b840a66425e2236c04460a66bb43605a68b3c44371b213d3983b80002e12e243168b0000d00a50993b371817c3983a61fd4143b23b841767d11d22363b39f3b80004433ea67c3164413e81b067d0004423e91b267c0000a567e682683, 0xa568d3b371f3b20c463b4136483af1fe3a87200000d00a568d0993b37183b83ea71f0c463b6483af3ed2233b800009271e3b240c71f00059c0c465709971c71e00067e6826836856860926a417740c3a93af21e1783ee71c0000d00a568d099, 0x3db3ea01d0d067c0d00003b30997187203ea0d03b83e917c6643db01d1b267e6826836856861f80a568d0c463b6714377216f96f87226fd0d000034d4370c10a659c67166b41d3a81931b11983e83a53e942431672200005840b7210003b80d0, 0x3ac0003b340c0a509971871f67d72067e6826836856861f83b80d040a3af0590a94313ac3ac00009917e3f30e319717a3e53e44243ac0000090e30e30003ad3ac0e30e300041142b2747200000d06736c025d25e40a3b80000993b37183b8720, 0x3a82744141ff6f63c472300013b1033d16f60000c46f66ac42a3f559c3db0161f865f68665e68542168367e6823ad0003b80d06736c00993b371867e68268368568671f40c44367d67c3ac1f94173e017b3e83a53971fb1190ff6643c33c405c, 0x6836856864290a83b84397256e27213a83db6483b80001b06fd3977250003b80d00a563b0c10993b37184290a83f368d2e27233b80000a563b0c13b80d068d0993b37184460a83f305c68b4317237240000c443659c42e63b4293f57223ad648, 0x7180a568d0d06736c03ac3ea71f3b20c463b7246483af2213a84121fc0a50000d06736c00a568d0993b37183ac0c463b0c13af7242213b805c4370a801d3db4126481fc3a83ac0003ac7240a563b3af0c10c40d06736c068d0993b371867e682, 0x44131509266a40c02027569f6fb6ff3fd39939e38b2203f23b82e13dd3fb3d844d0003fe3f23b31950843973a50fe3b80003ac66844d6663e06621783b30003ac65f3ac0003ac65e3ac0000a50d03ac0003a04210d00000993b30a50a5000, 0x951321320000c40c12756bb4437290006e202d3d472713e1390924436bb70672800072634e43602d3d472413968b6ed72700034e4363f50206fb2e17247260003d43d213e72400034e2756990a940c44d02d3d46ed0fd13e3e03981b36e2, 0x6ce3673666a872d7317327337340004487337330006a830d30f2f55db73300009534673200009532c73100000b00a72f73000044830f72f00000a00b72d72e00009534872d00000b1aa72c0000540951aa1aa0000ac72a72b00000b13272a, 0x18f73f00000b73d73e00009c04e26e73d00000a00b73b73c00004e2db73b00000b73973a00004e2d973900007907e3627380006b85e373700000b6b46b60006b46b66b400004103d0b47360006da6d26dc34f34f0006d26da6da00000b734735, 0x21b00009c1f51f50000541751750000540951ab74b00000a74974a00074174774456c74900000a74774800009513874700000a15774600000a74474500044811774400000b00a16174300000a74174200009c0fa74100000b73f74000005404e, 0x3750006356373753750000ac73c74074274374874574a74674b74e4fa75049819a16517f52f75100004e05417f17f00005416516500009505419a19a00000a74f7500000541cc74f00000a74d74e00017574c74d0001f521b4fa74c00044821b, 0xac74674574374274074a75174b0b44fa4876347504af63500000a6086340000541c560800000a14e48700003d0410090990886bd37500807907e0bd23f0b42394870b40006bd0060080050076bf6c16c36c46c56c66086c7008000634375, 0xac63574874273a73c19a17f6c77550b41657567570002171154b875600044811511500044821721700000b75275375463734675500009534632f5dd3460004482f975400044830d75300009533875200004e09c5c658525f6c7000448301637, 0xb475475575b6c74f875c1865a363500005404e18618600009531b75c00009c27e75b0000ac74574275675975a0001dc1652004f375900044820020000009c1dc1dc00009c04e25f25f00004e0541891890000950541a41a40000541c8758000, 0x7501a456b75a75d0b421716f7595374c475e75f00000b00a25175e00005416f16f00063775429675d00009c6b32902962a257829600000b73275a00009c2967570000ac74674874374273a73c73e7406356377574987507581a418950025f75a, 0x6c86c96bf0006a875874f5157630000ac19a17f16565976200000b37b6a873973b75652f74d65900004e37b37b00005437b6591f10f626f4b837b0006a87527605a776100009533e7600000ac63575774674574874374273a73c73e7406374f9, 0x6c300009c1f11f10003750083703700006a86a96bf00004103d0bd0bd0006bd0060445e30440006bd0070050066bf07907e0446b435b7376c136200600035c36363f6c10006a86a964164407e6b30086bf6c160c6c33716c46176c536b6c66ca, 0x35935900007e07935b76600003d08b08b0000ac7437424714550d17650000410d10d100025f17f6ca7640006c84f10ba6c95706ca00000b2a26c900009c2a22a20006c46c65156c800000b6c56c60000541d36c500000b00a6c36c40000541d5, 0x5ef0006d25fa5f13877690006d26cf5fb5f25fa5f13867680006d95ed5ef37e37f6037670006d907e6b47666445f55e36413853636bf61b5f500000b6d907e07908d6b47377385e57665f436338c6276173613855ed3595f15fa3886b40006cf, 0x6ce3673666bf6416447675ee5e338c6036023815ef0006d937e5f838a3765ee00038a5fc38a0005f86425ef38a5e437d5f05ee6cf35a38a0006d25ee5fa3795ee0006d25f06035f338c5f00005f86d26425e576837d5ed5e476935a6035ef37f, 0x5e55f82f329351e4fe1be5ef00003d06306300001202e01059c68d6bb08b5c138129306202f5ef0005e55ef5f03813810003816495ee6bf6446413810006d95eb5ed5f35f738138060038100037d3795fd5f30006cf35a5f00005e56d95f45f5, 0x1a300065768d6550c169964242e3ea71971a6063cf1193ce3ba1953ba0003160c106e6063ce1196060003c102d65711e3d039e3992244041f941171931642d3e919764200004104f04f00003d07007000002e01059c68d3325c15f30005ef063, 0x75a56b74b7427407507594b825f17f7645807655ef4945925f36570631a35e56b43814762f304f5b63cd03e2af0c160b06430031e4461a300073c73e74056a5f34f81a34940000ac0bd73e6570635e55f807033249404f0921a36603db0163ba, 0xac74873c73a74575f5a774b75a63574674373e7407624987631a34942905ef56a1a300009532f5ef00009c2902900004482e64940000ac3a06ce0447380083750bd0796bf64164437042165e65f6351f173e73c74573a75f7617577485a7, 0x60600004e2c21a30006ce0010010000ac1a311f0e510411713800000a0fa11700044809c0fa0fa0000951381170fa5650fa00044810410400009c0e50e500009511f11f0000ac74574873a73c73e63575775f5a776175a1a30b42905ef5921a3, 0xa76b76b00000b63774f76a76b0000541d51c552576a00009532676900005409519f19f00000b73176700000b64f75f00004e64f64f0006ce3673666a86356426420006ce3673666372f05b66420004482f02f000044830663500000b1a3, 0x76e74f76f4fa77000009c29a76f0004482fc76e00000b34676d0000ac73c73a60664274574874273e7405a775f75d75476719f7695dd76b56b1a228576c50475875d00000b6ce3673666a816114e1574af76c00009c2852850000540951a21a2, 0x76f77000012c0ef10d56b75d00044810d10d00009c0ef0ef00009512c12c0000ac73a73c73e74074274374574613804a00134f07e60664275d75a74b75575276d56b7577704fa7716341380005254af10b77100044810b10b0006a8754758757, 0x5782a400004e6b32c82db2d25bb2db0000953483345dd3480006a84945d719a75476e76350f6c36c551577400010411f0e55637730000ac73e75275a56b77075713873a73c6ce60628576d4e537c10977200044810910900044837c37c00000a, 0x6a856325f0e559d73973b4dd77700074073e4f177600075075849f77500000b7747740006a87745dd3463482db29a29675c31b6c725f73932f5c377400004e2cd32f00009531b31b00032f31b58531b00009c6b329a2a429a00009c2a4294, 0x78000074073e4fc4980ef77f00012c10d0ef77d77e00000b56b4f91aa77d00000b7731040e511f73256477c00002e2fd20b5f35595f300000b24e77b00000a17577a00009c1eb1eb00000b7787790006a81dc1652004f17776c36c511f49f778, 0x78300000a76e7680003750080064991c65252ea3006b438160b6365f05f235135760a5fe0006d93865f20005e55f15f276839038f3863765eb5ec5fd38600038338263e5fd0005f25f15fd5fe38638600005417378200000a21b78100000b149, 0xa1ad7850000540951ad1ad00003d0c30c30000ac6b673704a73a73c73e7406bf6416443b477c7514e54dd25f17f4f177577e77f78007e07973814a02d10a5b67814c278249f5fe7845fe00000a6357840005fe7687835fe00000b00a76a, 0x4987760083750bd6bf6416443700066b67377380794e514a02d4c54991c65f36575fe2ea10a10c5e56b43815f845b0c347016c28802f08a0c106404008c42b5f30005001c67850bd73673c73e7404f516c1c14925324fe0d11a047640c29516c, 0x7734dd25f17f7767527743756b67377386bf6416445f32c30103cd02e2ea6b43815f02af5f262760b35235660a5f30000ac75a13877207e34f04a73e7527740b477956b1eb73c73a74b7707577734dd25f17f50077a4c277b54921775d740775, 0x4620d178600044820d20d00073c6066427720000ac3a073e75a75d75274b13873a73c7406bf64164456b75777077207e34f04a7737744dd0080b400625f17f42177550065e65f5f35251c66604995f30000ac77207e34f04a73a13873c75a73e, 0x47e00007e34f04a73c4dd25f17f78600600878507902d4c54991c647e02e01059c2c34e55b61272085327880000083750bd73807973c7406570635e50702f347e5b604f7873cd47e0006b43815f02af5f262760b35235660a78700073e74046f, 0x78800009c1e61e600004e2b22b200009c04e2692690003a00ac07e34f04a73a13873c75a73e7734dd17f74025f7754fc75775d49874b49f5f37846377646b67376bf6416440080b442177920d74e65e65f78678866014a1c64e547e2c302e010, 0x47e5ef2b256a78867e09968268368568668778902e3b478a2c378b68878c0003cd02e73e7403db3ea1f871a71931671b1992b04fe78b0004e55b614a10a02d78a00034f04a73c4dd17f74049801071e2c34e55b614a2f149978900020d1e6533, 0x78c00000a5f37720001921ad5a75f300005404e1921920000ac13873a73c73e75a5f363778477207e47e78c34f04a7734944dd76447e0000ac5f378463773e75a75d7521386b673a73c74007e07934f04a7377737384dd25f17f7754984fc269, 0x78e0000410a20a20000ac07e34f04a73a13873c73e47e7846375a772e7734dd17f10d74077549877249f7646b67377380796bf6416444943750b400677920d78278c2c30103cd02e7872ea78d00034f4e55b678a14a02e02d4c559c127208531, 0x3b478a6852c368668778b6887880006a833431b78f0000953343340000ac07e34f04a73a13873c73e47e7846375a772e7734dd17f10d74077549877249f7646b67377380796bf6416440b400677920d78278c2c30100923cd02e0a2787457063, 0x49878c2c30100923cd02e0a278745706378b00000a78978a0004fa56c1ad7890000ac6b607e34f73773804a07947e13873a73c73e74010d6377845a776172e7734dd25f17f7754984fc75777026978d78e78f2b256a78867e09978968202e683, 0x6404008c42b16c00000b78d78d0006a873973b5cc78d00073807e2c30103cd02e78706378c0000ac7886b607e34f73773804a07947e13873a73c73e7406bf6416445a776177272e56b75d7737747577704dd0b400678a17f7647791eb782758, 0x17f73e77577e74049872a7884f977075725f77678b6b673773807947e6bf6416443750080b40063700bd7791eb7814c278678249f7856c778c4e578d14a02d4994c51271c659c52502e2ea10c5fe10a5e56b43815f845b0c316c28802f08a0c1, 0x7e34f04a73e16c0e510477c56d75716c00078807e34f04a13873a73c73e7404dd25f17f7754f975777016c5fe1d378349f16c00000b1d31d30000541d31c35251d30004485fe5fe0006a82f92fc2e65705fe0000ac07e34f04a73a13873c4dd, 0x1f527352f78b00004e09c2732730006ce00730100000a00b78b7537546372cd2db29629a6c72f900044804e2f96b32cd2c52cd00030d2d92cd3015bb2cd00000a00b5d972f76e63529656478625f73932f5aa78b00056459e25f7860000ac788, 0x59c5e55022884f61a009240c68d1f83f579400073e74047146f0d179300000b7737784c87920000ac73e74011f0e577310472e4f12f97907910000b400130178e79000017f19a16578d78e0006a878b5851f126f52e78d00009c04e26f26f000, 0x79278177a75e79378c4e514a02d4994c523e1c75cc53179479523955933509268d3f508b12a3815f84be1875252fb01201403e0624291c700000a79579500009533e24654979500000a76079400012759c02e10a0637945f81c72fb5251c7000, 0x13873a73c73e74007e34f04a78816c7914dd25f17f7754f97577701c75fe76b1d349f16c0000ac07e34f04a73a13873c47e7914dd17f73e77577e74049872a7884f926977025f77616c6b67377380796bf6416443750080b40063707791eb217, 0x1251c77961380006ce3673666377937960006ce3673667547552cd33529676b33e79179300009c04e7887910005cc58c26578800000a33e33e0000956b333e34833e00000a2db76b00000a29a3350000ac1091255a11c700009512512500047e, 0x16c73c4dd25f17f77577f77f0000ac11f0e510479957058077079a00072e75a5d979900000b75379800000b47e7970006ce3673666a872f7532f573b1a35b647e0004482f52f500000b11316c0004481131130000ac73a73c13847e16c6064e5, 0x30d30d0006a830d30f5a730d0000ac73a13879707e34f04a79875175773c73076173e72e74877f11f0e558079b0000ac73a73c73e74073016c79776107e34f04a79a77f74274a74675174b0b44fa4876347504af7510000ac73a79707e34f04a, 0x79876107e75134f75704a79b79c75a74b79d77f74679e0b476249879f7a31380000ac16c7a116f7a27a30001042004c47a200000b7a07a10004482137a000073079876379f00075a5ef29059279e0000ac11f0e558079d00000b30d79c000448, 0x9c29429400000a3347a40000ac73e1381157300f673c73a76179707e34f04a79a77f79c72e74a1527517407a179b19a17f1657954b979a00049879f7a379b00009513377f00000b15f75100009c0f60f60000ac73a73c73e74013873016c797, 0x541b61b60007917697a800072e7947a47a578a78476833e7a70007581c34af7a60000ac1381527510f677f11573a73c74073079c76177272e79a0b47a414c7a54fa7581c34af79a0000541c31c300000a00b7a57a500076f0b62945927a5000, 0x77f73c73a1150f674075115214c7a67a75a778476833573e56b7745dd04a1a234f4af07e7507a92855047740000541bb7a90000ac79a13877f73c73a1150f674075115214c7a67a75a778476833573e1a44af7a807e34f04a77c1b64987a8000, 0x14c7a67a75a77847683357a87747ac04a34f07e7917677740000ac7a879a13877f73c73a1150f674075115214c7a67a75a778476833573e77c6c719a75c4987501895005a375b1867ab7ac00000b00a7aa7ab00072f76e4f87aa0000ac79a138, 0x7a874b7ac5647ad0006a82737411f51f10f64c27ac00005404e1907a80006ce00500500025f1dc4b67a70000ac73e1380f611579a77400177c0b415275177f73a74075878249819a17f16552e7a60000ac79a1381527510f677f11573a73c740, 0xba7427797b10004f150f0ba7504f37b000030100573079816c7ad76311f7ae4986c46c65157af00010d0ef4f07ae00000b1907ad0006a875372f7ad1751921ad1735654f226f7ac19000005409504e1731730001731901ab5371730005154f3, 0x79a00177c15275177f73a73c74076253749877b2411894c47a27a77797620001650053017af7b17847457b272c6c46c67b37791150f64f27790000ba6c95007b30004f150f0ba6c97507585007b20001657af3010056ca6371157b072c6c4759, 0x177c0b415277f7b178572e7947b47b100078a78456b2691eb7a750017f1654b67b40000ac73e1380f611579a77400177c0b415275177f73a73c7405a76c778119a53717349877b2417504c45001dc7b10000ac1381150f67740b47a674e73e, 0x2f303f00003d03f03f0004554570d17b60007b45807b40006a86bc1dc25f7b47b573973b53c24124e5497b40007b46a86bc52d5c324e2d232f53c7b500004e2d22d20006a86bc75276054d52f24e73b52d7b40000ac7a673e1380f611579a774, 0x7701381150f67740b47a674e73e79a00177c6ce04473877f74a75173a73c7406bf64164456b7847b419a5157b62004b978c5b603f7b701242a01408b38103e06242903f0006ce0447380790632f35e57b70006ce04473807968d03f0105e502e, 0x1157544e556a78c79a00000526864364064908d0e910912577478c00009c09577477400038d5a077400009c0e90e900009c04e26826800000b1387620006436406496a872f75308d2f573973b1a35b613800076272e79403f78503f0000ac7b1, 0xb28a7bb00009c28a28a00000b2d97ba00004e2d92c55a42d90006406437b87b900003d0410c77b800064364037e7b40000ec10b56a7b100009c0ec0ec0000ac03f08d60673a73c7517804e57a60000ac03f0057a474808d60676273a73c73e, 0x2651845047c100000a2947c00006ce5667bb7bd7bf0007bd7be7bd00000b1bf19f1844f81a21865a07be00005404e1841840000541bf1bf00000b7bc1aa7314f85661862655a07bd00009c04e26526500000b56a73d28a5a44f41867bc000, 0x1094bc7c70004482072070000ac6ce3673667bf7c02682907c21e67c35a074b58c60672e7c57c600000b7c47c50005345a47a07c40002651e25307c300064364064900508d2901e60ec7c178c4ba1e216b5047c200005416b16b00009c1e21e2, 0x72e78564364064908d7c61097c86062651847ca5a40f626850456a0ba7ca00008d2077c96406436490057ba5a426856a0ba6c97ca7484e54cd7c17827ca0006406436496c90ba08d1735327c17ca00000b2f57c90002077c75327487c8000207, 0x4a0990887cb22c48248200000948248200004103d0af7cb0000ac00576864364064908d78174573078572e7a47ba7ca19f1254a91331150f61ab7c10ba7c056a7ca0007c75a112519f4bc4f51e21ab0000540951ab1334a91330000ac0057a4, 0x73e4f100573a73c7cd25f75b5ae7cf7d000000b7ce7cf0007547534f87ce0004f17ab75b7cd0000ac74003f76273e4f10057a474878573c49f1155157687ca56a48275b7cc0006404824820000990886437b824948248200004a4826d9482000, 0x74873a4e50f66bf6416440a200573e7627a47b17857c02681e64ba1e27d420737c07f5df40c27f7d500004107f07f00016b7d37d40002071e24f67d30000ac03f08d60600573a73c73e7401157547cf4e578c7d20006d27cb7d100074003f762, 0x7d50006d96d36d30000ac03f00573e7627a47b174878508d60673a73c7406bf6416444f17cc74b1c37d004a4827d17b64570a20927d21c77d57ab4f85ae5b620a2602075944ba2b37cc00026025f04a26000044820a20a0000ac03f08d60673c, 0x78a1860a224778209255c7d80457d92e719f4587da02e0677db00003d0670670006d56d77da0006d93546d87d90000410450450005a15312077d80000ac26f0f61f14bb7d700000a1f57d600000a00b08d1a373b64364064973925124e23653e, 0x68d02e5df2117d90bb3f57da4580907dd00003d0900900000410bb0bb00000b00a3487dc0000ac7cc03f00573e7627a47b174878508d60664073a73c7406bf6416447684945b604a4821097c72077d16d37d520a4e57d67d74ba7b645755977f, 0x5404e44809c5a42c218f26e5a056a2e327e4f127e0004482e37de0000ac03f08d60673c74873a7db7620057a473e56a78c4e577f2687c07dc7b17856437406bf64164404a4827d16d37d51e67c27b64575594ba1c37820a216b7d47d809207f, 0x7407d52001e67815494ba1e12117df0636d45f84ca7e01553764985761cb29d5021e100064064335b6d57e00006d96d46d40000ac7487857b64570a20925df40c68d0bb1ec3f545854b09034f6d37d96d77df0000953172e300000b27e2c2000, 0x3766496bf64164437e37d3916d561e35161d62039239439364d4ca00036135b61e39100038a3595fa6005fb60139139239339464d38a0000ac0057627dc64030702e73e7a456a75b08d2682c22e358019f7c07855007de60678c7b17487b4643, 0x26a6d500067e68268368568609902e0052687c07a47857b46436407d10636d45ee5f87e03593766005fa5b738a4ca64537f60126a64d53360100067e6826836856863b21e751b64d00068d3db57640c1770c463b6485023a8288289622601000, 0x49f1c31e10000ac7cc03f0057a474878508d60676264364073a73c73e7406bf6416447db7dc56a7c026829078c4e57dd75b7de2c25005b62e319f1c330758002e1e167e0996822116836856866017b64570a25df40c6d51e75331e100042640c, 0xdf44661e08f47800003d0df0df00067e6826836856860996d922c7db0002e327b5807cc00009c27b27b0000541b51b50000ac74e1ab1ab0000ac74803f08d60673a73c4e54dd1091c717f5b674b4827ca6010000ac74878503f0051e11157d2, 0x51f68d63b64817718a0aa3a84af7dd02d4ad1392880276717df00010d1116437dd00004108e08e0000ac02e3b408d4827de0997487857b46436402057db6d45ee5f87e03593766005fa5b751f38a4ca71f64563b0a237f0c13af47845a603206, 0x7dd15302d7e10000ac08d1c70057a47b17487857b47b96436401ab67e09948268219a17f1b61b56837866857de4946865b65a14f57dc56a2493077cc7c002e3b447852c6d50a245a08e7df3765f806345f7dd15302d7df0000ac6d50c402e5b7, 0xa245a08e5b768d63b3af7e253352c64d2057db3db5766d45ee5f838a6483593a86005fa1e84ca64537f28960351d2061e80000ac63b68d0c402e26a3db57617718a6480aa4af3a87dd02d4ad1392880276717e20000ac2113765f806320545f, 0x5a17dc56a30775b5801e82007814b91e800002e0052687a47b47b96436400992117e11e809240c6d553352c64d2057e26dc6db1e80006d96db6db00064064335b7e20000ac67e68268368568602e6430992113b40052687a47487857b46400c4, 0x6dc6dc0000ac19f6d37d17a47b174878556a7c02681e64ba7d47814620d10a25df0920bb7d968d4587da3f50906dc0003833826455e70005e76cf35935a60735a0001e620a56a6db0000ac08d1c70057a47b174864019a17f1b57867de4945b6, 0x6bf64164429b29d37e37f29e1d050e50e0006bf6416446a874f1cd6407e60006604a67e500061637d61e35d61f61c4ca7e40005e96436403767e137d3917e300064064337604a34f5e937d61e7e17e100035a5e95f738035d61f7e10007d1460, 0x7e717055c7e800000b2367e70003a00ac02e48242165e65f35a5e75e804a6d334f6d96da7b400508d64364076820a2ea5b65597c72072e52474ba4cc6166dd2687dd3767e36de5924af53f7e47e54cb66a64550e6616696674cc0001cf6497e6, 0x7bc1e67e909032a4744585dd55907f0bb23402e5df3c57dd0d146b7e90000ac0c471f7d47306490f620737c7bc2685a41e60926e56d37d134f5041c36c675114c6166d77d94e91554af46b7e804f7e900009218a4f637c7307bc5df26871e4be, 0x37764a7eb0000ac3a048278508d7d47811e202e04a6d920542165e65f0057a47487b96436403c53f55480c47e97e340c3cb2ef01d1686bb13f39e7ea0000ac7d164911577f1c70f65041c36bf64164475114c0c46e571f2077e77d47d837c730, 0x34f6d90925b30c43543f555d05005000003d0500500000ac02e04a34f6d94820057a47b17487b408d2054cc56a7c02681e64ba2077ea68d6e56550925b75b30c17eb7ec6995ea40416a20622751d22700036b3553715f97ec00064037f643, 0x6d73767d953f7e51802270000ac02e6434827d50057a473e7626db55921108d19f04a7d134f7b16067b964073c74056a2684ba2076dc22751d46b7dd02d3c515368d5b722700073e56a6d36d905068d04f3f50c440c5df27f7d95637da31951d, 0x672e545a7ec0a27ed0005ae5707ea7ec00009240c2607ea0003a053f4bd6041531c94af4cc0003a00ac02e4827d50057a473e7626db55908d19f42165e65f04a6d334f7b17486067b464364073c7402112277684cc5ae5b67c72072f3247616, 0xac4827d50057a473e7626db55908d19f42165e65f35a5e75e804a6d334f6d97b17486067b464364073c74022756b7dc7685b67c72077d62474cc68d66a7ed6166d74e93767e31557d97e44af7e54cb64550e6616696672270000ac02e748785, 0x64073a73c73e7401e160177f0f61c77df1c31e804a4827d57827d86db55922750e7c75b67683077dc1e10000ac3a042165e65f65701068d3a159c0c473e6db7d17b160673c7d67812477d45c14ba15526846b56a04f55c2b32e75ae50e0003a0, 0x65e65f6d334f6d97685b67c72077d62474ba4cc68d6017ed6d74e97d92274cb22700068d34f6573a12274cb2b32e75ae6010006d91432270000ac00508d1091255b67c67681e80000ac79a03f0057a474878508d6067626bf6416447b47b9643, 0x48f30827f7df4141e100001042c4122767df0006b16d06b25f66b10006cf6d06d00006b25f66146cf6d13506b10000410b70b70006af6ad6b16ad0006af6b06af0000ac02e77304a6d93c53f51070c412356359e7ea4cc0003a00ac7484e5421]
private def c_0_3 : List Nat := [0x3f00573e7627a47b178508d6066bf6416447b464364073a73c7401e177304a48235a34f7d17d56db5591e84e577f0f61ab1c37827d819f2277dc56a7c02684ba7d420730702e2114cc68d01a0925b75b30500a26ae7eb45c6ad6450b76b130c, 0x3cb7ef00015e3611a73414ac7ee0003a048242165e65f04a09268d64002d66068e3d414415b5ea7c60002112345256164e91cb1075060e729d56d38d0006ce3673667c67a41a25ef5531e216b4f41e822700009c09538d1e80000ac7487a679a, 0x6db4ba16b1e27d504a6d97c009268d74878564364073c74002e40c4cc38d4d17c615561622653c7dd7ea5257ef38d0003a00ac02e76273e77348208d16b42165e65f04a6d909274878564373c1074061557765634436162267ee53c5e918019d, 0x74077304a4826d934f7d14216db1ab78165e4ba1c37827c722765f1e216b38d65759c30707f3a132a5251305b56164cc3540e77e57e848f04f0b945c38d00003d0b90b90004103df1a84cc0000ac76273e77348208d6060057a456a2681c77b1, 0x7856bf6416447b47b964364073c04a48234f6d34211ab7811e216b20765e1c37822277e965f32a7e56d77d97e80003a00ac03f0057627a473e76856a2687c073a08d60679a77f1c70f66406bf6416441e133f09268d7487a67b17857b464373c, 0xf609268d7a66bf6416447b464364073c7404217d51ab16b2072257d865e4d11c34622e332a65f7d15b561637654e5862327e92957e52320004af4d11707e90000ac3a038d03f0057627a473e76856a7c073a08d60679a77f1c70f61e17b1748, 0x77f03f08d60673a73c1ab7827ef00003f6436574cc6bf64164407f59c0057687ef68668568368267e78123223200009268d65703f64359c1a87144cc6bf64164407f3a900576821c21e2323af7ef0000ac3a003f08d60600526873a77f1c74ba, 0x64373c4ba7e82321304e932a5a12c27de19a7f023200000b7f056373d5a459d2b27f000000b25f75b59d56a73d7f00007a603f0057402324984af1b62320000923a959c65768d03f6431a87142327ef67e3af68221e6836866852320000ac0f6, 0x1e133f0923a959c6570057627a473e76856a7c00f668d7856437402321e667e4823af68268368568621e7141a85251d31b65002320000ac59c38d03f0057627a473e76856a26873a08d60679a77f1c76406bf6416441e133f09268d7b17487b4, 0x42668d40c43964668e41167c3164413e81b067c0007d134f6d940c7ea27f4b951b5df7f17b61b727f0002261df5067f10000ac03f7620057a473e76856a79a74808d60673a73c59c23275b4827e87817ef53e2320000ac6bf64164403f640307, 0x7e91cf1c923450629d7da04a2e322554e7f10006d97d128048d7da0000ac03f6406bf64164433f09268d3f50051c36d37d134f6d902e7487857627b964351b6607d902d7da4063cb23422644367c45f7dd1d37ee64537f13132b1a94ae51b000, 0x3673667a871f78277f5377857510f611514c6bf6416447b47b96437e709268d3f542a59c7f11555f861622623453c4817ea7d106304a5642e37f10006ce36736671f7821c36c66bf6416447b47b96436407e716b1e259c40c09268d3f54af4d1, 0x7f302d4b40f01cf46e27f0000ac02e03f6406bf64164433f7487857620056434067dd4431d37ee64537f1311d032b4ae7f300003d0b30b30000ac08d60600576273e56a2687b14ba6d334f7c009268d73c4e96d77f17d904f5df7f20000ac6ce, 0x38d0057627a473e76856a2687c073a08d60679a77f1c70f609268d7487a67b17857b47b964373c74004a4826d97d14217d56db1ab7817c765e4ba1c35a165f7e81e216b3f527f51b68e4397f223422645f4814b946204f1805df3540bb4580b3, 0x40c7c07a67857b47b96437406d97d151b7f446246068e7f25df4392343540bb45f4587f30b302d4b40f01cf46e51b00034f07e6ce3673666bf6416447d146f4710d17f40005a12c27de19a7f07e80003a00ac03f6406bf6416441e133f23240c, 0x7f265f7f300065740c02d3c56606612244006686667f20003a00ac27f73c74838d78103f08d6060057627a473e76856a26873a79a77f1c77b16db4ba2254b917f16b42165e65f7c75a10f61ab1c37d56406bf6416441e133f09268d3f575b232, 0x1e67d57e976808d60678c1737a472e53e42165e65f7626bf64164409268d59c42a3f568e66a2341f84396685597f366601d66102d7dd1d37ee64537f32b1314ea7f500009268d42a65765c6ac40c66a3f56a64066e705902d3d442143942265e, 0x7f532a5595801ec7f50000ac4f67457f750411521726f4c27f70000ac4f551e26f0f61f17454c27f700009268d3f508d60664364073c02d4e92347f54d154e1537f60003a00ac64000573e7406436491c37ab0ec73a71f78174573c7824c2751, 0x17f51b54b66002d49b7b60635f837615554e4d124951b00009268d3f508d73c73e7f67f104f54b7f51771f850654b0000054f676808d60676264064364973a73c73e74004a71f7d57817f71c37821737ab53e22772e7a41e675b2252e354b582, 0x41c0a81b24243a640b0003a00ac03f6406bf6416441e133f09268d3f527f23240c02e38d0057627a473e76856a2687c073a08d60679a77f1c70f67487a67b17857b464373c7404217d56db1ab7817c77ef65e4ba5a165f1e216b2252e34b9786, 0x2e37867222382055ee5021687ee0007b47b96404d14af45f1a706364558437f32b2386222380000ac03f08d19f7487857626bf6416447b40056436407dd1551d36167ee64537f13132b1a94ae72200043902854b00068d3f51f80590c172240b, 0xac03f0051c36406bf6416441e133f23240c51b71f02e3b467d09268d4433ea67e68268368568640b4313f51f854b4171f93c60fd02d40a17e64324967c7627a473e76856a27f75b38d7c073a08d60679a77f1c70f67487a67b17857b4740, 0x2e3b467d09268d4433ea67e68268368568640b4313f51f854b4171f93c60fd02d40a17e64324967c73a79a0f677f27f08d0057626067a476873e56a2687e82e378619f75b38d7c01c77487a67b17857b47404ba7ee50050d4781b6155238238, 0x68367c6856862491f840b43154b4171f93c640a0fd17e02d2381e75df04f4781c372264d46b7e00636d42380000ac67e68268368568608d19f7487857b464350050d47817f1554b94c42524780000ac03f6406bf6416441e133f23240c51b71f, 0x67d64570242b37f32b6224780000c434544340b0000ac03f08d27f73a79a0f677f0057626067a476873e56a2687e82e37867de19f75b6406bf6416441e133f23240c02e38d7c01c709268d7487a67b964373c3f551b67e3b471f6824433ea67d, 0x3761554787d56db7ef20051b4ba23544340664d1ab1c32320000ac3a042165e65f7a46db09266a40c7b16dc54e6687e966666264d00064332a7b464034570264537f62232b2353f62350000ac7d57a251b00064332a02e7b46403b471f40b443, 0x28226271302f4163f431544c23800073a03f08d60673c5b67627de5ae7642350000ac73a03f08d60679a77f1c70f66406bf6416441e133f09268d7487a600573e7627a47b17b464373c74076856a26838d23202e27f7e82e378623832a6164e9, 0x7d84ba65f19f26856a27f38d6572e75c13a17e51557e94d160150e1c70000ac73c5b609268d74802e7ed2ea6164e96dd1551076de4d146b24704f55c38d00035a5e75e804a6d909268d5ae7ec5706572600145c141b7e323827f000657014284, 0x73c73e7487a479a1c74e51095b676856a78c1c70003a00ac03f6406bf6416441e133f09268d7487a679a00573e7627a47b178508d6067b47b964373a73c74077f0f61c72325b623504a4826da6d934f7d14217d56db1ab7c77ef20765e1c37d6, 0xac03f08d60600573a73c73e7401a25ef23275f7d27cf12574238d4822175374bb77a4164780000ac7427457d441600029075b78f38d0006ce3673666a85ef3345a72320000ac0057457684e578c56a7ab1a21e10000ac03f08d60676200573a, 0x9f00019f6ce36736612577f45964d0005ba42a32a60100000104a34f07e3673660041921ad1751730040006a80040040006bf6416446601587e64af51b0000ac03f00573e7621c774073c73a08d6061e14787b15b62354826db2074ba50e000, 0x74364051b02d6436bf6416444062345594d17dd5257e679a4aa3cb01d7eb1a76457a600040c3db1a579a00003f0057547626436407403043765257227e678c0006604aa7220000ac65701059c68d5ba60109055964d23409f5486dc00003d09f, 0x73c53774003f08d6064e500573e7621e14787b174364051b02d4bb7d134f6bf6416447b47b96167a654868d0920507d246b3397dd5dd05000000b6ce3673662d95a04e61257d20000ac02e74003f08d60673c73a4e500573e7621c71e14787b1, 0x4a4826d934f7d14217d52176db65e4bb65f4161e216b20751b00477a56802d5376dc02e78c6160507a610754851d68d6e56554680925b33c17d20c10bb0be3547eb09d69955e5ea48422d05000004109d09d0000410be0be0000ac02e73a1c7, 0xb17f6ce3673666a83347477e873973b4dd7ec00000b16519a17f6ce36736655e59d24e4944b82d97e800017f19a52d55e0007a87824b851d0003a00ac03f00575408d60673c73a4e574374273e7621c77401e14787b16bf6416447b4643640, 0x7d52170056db4bb26805075b7737e84f17de2904e57427542c22e36c774b41677a6dc02e7b174364042165e65f51b19f6165f87e27a606354847068d0927d209d7a600000b16519a17f6ce3673666a851d7ec65955e7e825124e5ef54d7e8000, 0x73c73a4e57437421c77401e14787b16bf6416447b46436404217e87d52176db65e4f12c24bb65f7de19f2e341651b6c777a74b6dc02e7a630437678c52534f7e64a06dc0003a00ac73c73a03f64308d6bf6416447b460674073e7621e11c7478, 0x1d7d07eb33964571f1a73ea7a60004e64aa3b27d000008d19f67e6826836856866436406570103a971e21868d3af5ba60121e7e258071329d2885057a600003f7620057d07f019a78c0003a00ac03f00526805075b76273e77375429008d606, 0x2d7dd5dd5257e679a3ea4aa01d7eb1a76457ec00002e30407c5dd52533c79a1f85890632054617d000003d07c07c0000ac08d19f64009964367e6826836856862494e51e17b47b97a602e3b42196165f87e206320545f15802d7dd5dd52579a, 0x2e37ec6570103a971e68d3af5ba60121e7e25dd58071330229d2885057ec0000ac03f08d60673c73a4e511774b4bb64009964367e6826836856862490057547421c774073e7621e14786bf6416447b47b902e3b47d06165f87e222606345f158, 0x19f2e36c774b7a64bb7ec5047ed02e7d05f850020517f4b805000067e6826836856860996570103a968d3af5ba21e1e57137ed0000ac74b67e68268368568603f76273e7730057541c774073c73a08d6061e14786bf6416447b46436405a219f, 0x19367b6dc0000ac03f08d60673c73a4e574200526829050e7540506341c37c248275b1b65000500000ac03f00529026808d60673c73a4e57421c774073e7621e14786bf6416447b464364075405077375b6dc67e09968268368568678c7de5a2, 0x64364078c02e2ea2e56166dd3767e36de4e64aa2ef7e44cb68d1cd7e96455405077dd37f2440f37a662202f33c32b6715400005dd55920a7a600002d34f0102e77e54cb1cd7e96dc50778c00068d65701415a0f34cb3df02f71321e1773fd69d, 0x6db20765e7d74bb65f74e4fa51b5405ae27f78c3c14e63392425590500000ac0c459c02e02d34f68d2b30164cb1cd1807e950f7dd78c0003a00ac08d4827c819f02d42165e65f35a5e75e82074bb0056db04a6d334f6d96da56a4e57437b17b4, 0x73a5a703f08d6061ab7811731ab0000ac1c703f08d60676273a73c73e7401e10501091255a20500000ac3a003f00573e7621c774073c73a08d6061e14787b16bf6416447b46404e574274305056a7545a75b623550e74b04a48218634f4217d5, 0xdc00005004f09209a00004109a05000003f08d05072e75a76775f03f0000ac03f76200508d73a73c73e7401c705011577f0f65a77681ab4822357c056a7ab1a20500001e16c723500009504e09c3177881e10000ac0501150f677f74a1c773c, 0x61b37738563f4880000ac73503f1c77a108d6b607e34f73709a73c73e04a73072a72e31719a17f16559f4601044780000ac72a72c45546f0e531700036035f0dc07907e73667e0996826836856862592391ab1c70000094881ab00003d0410dc, 0x35363335937e5f15f236b5eb35762d6313835405f400039038f63e5400003813595f15e56d95f45f56ce3673666bf64164454037e5e338c5f93853885fa37e0005f43813595f160060338e5400005ed5e336136262b50e00007907e35b6c135f, 0x8d6b67377380796d437e5f15f26d63576d862d63138354054000008d6b607e34f73773848836062b5f437d5ed3595eb0793536d45f15f26d63516d861962e36e62d6313835405f500008d6b607e34f73773862b48835f07965461a38550e361, 0x65461a38536135162e61935662d3785fd6183650ae00036f37d62e0be00003d0ad0ad00008d6b607e34f73773848836062b5f437d5ed3595eb5f56273636335400b20c10be0ae62e5e63835ec62d3560ae00003d0b20b200007e34f5ed3595eb, 0x7e34f73709a73e04a72a72c0ec0be10b1414761861b612949836537800008d1a418907e34f04a7a116f4c45332283650000ac12c0ef10d5691290000951290be00008d6b607e34f73773848835f3600790ae0ad0bd5e53813595eb5f15f20be, 0x78d6180000ac7461527755fd00000a5f55f500076f75756c5f500016c7a14785400000e525f1dc4b74780000ac73508d6b607e34f73772a72c03f09a3011c77a14780ae37846845c16d37800005416d16d0000ac73503f4780ae1c730108d6b6, 0x72c4af4c11896c100016f20d1eb4f763e00000a23d6310000410730730000ac72a72c46845c16d62d0000ac73507e34f04a37854008d73072a72e72c30175a79878e5f57af10479b5fd6180ba6c956c61900000b6a81aa72d7324fc17f19a165, 0x7f311644313765461b36f13534762e4b34ed54b1bd1ca51e1350001c23e71bd28d5741bd0003853331374ee1370000ac08d12c7466b607e34f73773835f48854a66866666266102d6d64c849f1747880001521553606d60000ac37873508d72a, 0x5009266a68d40c02e42165e65f04a37854073807973072a72e72c1e620a16d63122863e6c112c0ef10d1294f775c75018956252c10417f2b25fd36035f4887880dc54a62b5e554666823f2e506323c1f866646154d66266133268e17702d439, 0x49410b73003f7984eb2b22c53320001bd28d5ae2c500004e2c528d0000ac10d10b7a120d20a4d123c0000ac07e34f04a08d63e4d112c0ef10d1294f775c18956252c2001c200000a1371bd00004e2c81370003a00ac73508d6b607e34f737073, 0x24925348c08800000b00a1c51c50000541c51c50001c51cc1d55071c500026f0f64dd4ee00073c73a5ae4b300017f25f4f03470006c87634987ae3320000ac73507e34f04a49408d72a72e72c10d23c1c775a2f933211f19a18949823c0000ac, 0x54075b7461cc1d548c51556c5746c964700000b6c51c375850757400000a27348c00000a1921d50000b42c54b35ae4ee7a832f5157851c50c70ba56c1cc0000880b45ef7327525d00c700004103d0096476b36b56b76406b80d56430c7088099, 0x4dd7a116f2b24c453322878800036035f0dc07907e73667e0996822196831ab6852396861ab0001d548c4f36c10007ae4af6b70006c47507ae4986b50000ac23c73507e34f04a49408d73072a72e72c03f75a7982f95f511f19a79f332498347, 0x20a5332b24dd5ab1911ab00000b00c08d0b676f2944fc5691a400c00079807e34f08d6b673735f30e02e1ab1891d47384883013607306c104a78805046f3651862b24764dd1915ab30462b5e50ad78800008d1a418907e34f04a09240c1913b2, 0x1912b278867e68268368571e68756e6883b27d00001a418916f20a5337880005ae1910105ab19100008d07e34f04a19a73016c6b54f37707420ba6c16b673773879836035f30148830e75c02e1167c049f1d44fc1891a47a51ab16f7887dd00c, 0x4a19a7306c16b54f30ba7427701ab51533235f3014881d475c7c04fc1891a47a57d010d1c77a116f3654c11862b27d50100925b102e0507b646947607062b5e50ad0ad00073c2da5ae7d500008d7700ba07e34f6b67371d44fc1896c104a00c, 0x5ab00000a1921754b936500016c07e34f04a08d79f1c71ab7a173c4781ab00008d75018907e34f04a25f16c6b673773873036035f4881c77a116f1dc4784c410d74619130e02e5ab1162da4dd1ab00051519119100016c07e34f08d6b6737738, 0x920c432d3f54062196ec4642092395687051e56717d000072e73c0dc6ac34f6b67377365ae5157d501009202e0c41ac05032d56c4685db06d10a62b6d62d03f54062096ec4641741f47056717d000003d06d06d00000a24679f0005074fc75b, 0x2d27ed0005ef7525d07ec00007e34f04a19a0ad1ab25f16c6ac08d6b673773807973673036035f3011c70dc75c75b7a11dc47874073e73c49812c10d7460ef5693654b95925ab10b20a7d679f72e1865337d030e02e1162fb4dd62b2da1482d0, 0x6a872f7532f56c56c31bf51e1ab00007e34f04a19a08d73016c0ad25f1ab7d07986c84b34987460ef5400b475c75b2c51cc1d548c7ed7ee5157ef57456c6c90ad00000a00b7ef7ef00072d7605d07ef00000a2d27ee00000b00a13773b7327ec, 0x2bc7f564277d72f7f67f500000b6ce3673667532f55b67f60006ce3673666a87527607697f17f50006bd6cb6cc6cd36736632f2bc2d25cc7f100004e2bc2bc00000b7d07ef0002f56a872f7530b62a228a5757d000000b1ab5740006ce367366, 0x26f2650e90f64bb7b80001130ec7a01e64bf46c0006400513a266f6703d964315a7b804a0af6d21430af00000903d04104a46c6d20af0af00000b6ce3673666a827319273475372f74b5ef4fa5922907f700000b6ce3673666a82d232f189269, 0x7537f82651847f974b5ef4f55922907f800000b7342f56ce3673667536a872f5f34f62942735925a73347f900000b7342f56ce3673667536a872f1387f61922731377f75a119f4f67cc4820af46c7b859256c3347f800008d1e26406436491f1, 0x6ce3673667536a872f2f57f77347f87a826f7892945923345db2732657cc4820af1e274d1257494bc7f900000b6ce3673667f828d26f7a87342f57536a872f1385ef7f75922945754fa2651ad5a27cc4820af46c7f700000b7342f56ce367366, 0x7494bc7fc0006bf6416446a81f51f667e6866826856837fb0007f92d042a5ba32a7fa0006165e232a7f900000b2f56ce3673667534f556719f7f800000b7342f56ce3673667536a872f7f87a826f7f77892945923345db19f7f94f57f700000b, 0x1b54944f27fd00000b6ce3673666a872f7537892737f82657f62947f57f71ab2f56bf6416447b464364019f51e1ad6085077e67fa65779a6637fb7fc1e267e0996e76823ea01d6831a768564568637f1e351f37764a7fa0006ce3673666a8125, 0x80000000b2f56ce3673667535a15672657ff00000b7342f56ce3673667536a872f7f57892737f82657f628d7fa5db1ad33451e5a07fd4827a07fe7fa0006ce3673666a83341ad7397a828d53420a5a42f575372f51e18419f5a07fe0006ce27b, 0x53442165e65f4a64266578007e51cf52332a2c042a8010006576d334f6d935406a6d84726d709004342a80000003d04304300004106a06a0006d334f6d968d18a80066053c5ae4a63540456d84726d709042a3f52054a600034f18a2b36604a6, 0x7ff19f6a872f7535f31c37f57f71ab2f56406bf6416442655752942735074f45a733433f8012e378649480200000b2f526519f6ce3673661c36a82944f42737a873475372f1386bf6416447b464364004a4820af34f7a07821f520a6ac12510b, 0x8058065220334443eb1b00330006573ab44969180600065744740421e8050006577b46436401704c415a1553d015464537f1d064e3ee15644915400003d0b50b500001242a21d0334443eb1b08040006165231cb80300000b6ce3673667fa7a8, 0x27375955e1ab3341375341e65076bf6416446402d37f733f4266570123f119f2f57b96436d934f7d16d37f448d4715d10bb3546d86d732a42a41018d69621d0690a36ac1131251044214bb65e14c65f4580b30b54b46151546606623d06651f8, 0x32a42a21d6963f11543ab8064493d011815400064033f42665764332a80401242a21d6964107b43de28f5225b83410a364515437f32b1a95f84a45241626e33d01540004624650ab15400003d0ab0ab00000b7f51387346ce3673666a872f7f6, 0x3300000b6ce3673666a872f7537a85f37f62737592f557527b7ff2e37867821e26bf6416446402d356c33f4266570123f119f64332a42a41018d21d0696ac1257491044214bb65e65f1548051f86655866621c915400064033f426657012643, 0x6570120bb0a34580b55224ac80644744969115400000b7f56436ce3673666bf6416447b46a872f2f57fa7537a85f37ff19f6408027f62d37f727356c33f4266571c31ab7343341371385341e650780323d7825751e22e378627b75903355e154, 0x6402d37f733f4266570123f12f55757ff19f5f31c31ab7b47b96431e278223d1e650780332a42a41018d69621d8040691131257494bb14c03304a6d97d127c48d5700732015d135415445a4620b31054b43d01031463de6078062ec447033000, 0x68768868a3ae68c10580314632a03300065701242a21d41009964318d8043e328f1ff40a21e4473ee3ab1a95226453411460004774fc07355e58220110500000b7346ce3673666a875372f7fa7a88027f627356c3341377f51385346bf641644, 0x34144434100000966d44400034134100000966c34100005466e10500000b6ce3673666bf6416447f56407fa7a86a872f8027f62d37f775327356c33f4266573f12f55757ff19f5f37341ab1387b47b964303367e4826822e378627b683685, 0x4825d16823412492e378627b68312574910468568768868a3ae68c5826d934f7d16d320135445f6d86d732a42a41014669621d1e55070ec4ba23e4620bb0a34580b51544233c440a12f21e64544737f32b62103300065701242a21d804154154, 0x692734f67b867e0996821f86831466856886871460002c02bc64315400000b7f57f77341ab2f56ce3673667536a872f1387b96436406bf6416447fa7a81c35f37ff19f8027f62731372d357556c33433f4263f16570120337a021467e105099, 0x37764e32b00000b64332a6ce3673666a872f2f575319f51e1c329026f6406bf64164433433f1464262d37f62654f64f48012ae4945ae14600004e2ae2ae00000b6ce3673666bf64164464033f26f2f56a872f65701242a41068d15421d3f17f6, 0x2f519f51e6bf6416447b464364032a35b14630d2732d34f626532b6577f94104443413d91050eb0f81e27824bb1460002656ce36736626f1250f67b80991f41e54bb4440007b464364042679a5b71a53765e26637b80996e73ea01d1a764537f, 0x51e1c350714680365732b33433f4262d37f62654f64f48014942ae5ae14600000b6436ce3673666bf6416447b46a872f2f575326f5f319f51e14680365764061637630d2732d34f65a82650c432732b32b00000b6ce3673666a872f75326f5f3, 0x3673667536a872f7f503326f2905f31465a15db2651843344f62734444820af7ac03300000b2656ce3673667536a872f2ae32b5ae4440004947de56632b00000b6ce3673666a872f75303326f5f32907f57f71ab2f56bf6416447b464364019f, 0x7540e928a7601a412c76956c4eb7335db0f61612f04f96c51bf4a94ac0000b436736675439b0e927b4ac4945fe4f326f19a17f0fa59e1330fa00027b1b54944f34ac00000939b39b0006ce3673666a82f575372f51e5b618414600000b2f56ce, 0xf64b41611574eb0c70001bb5076c51bf4a94b40000b436736613708873b0fa4822d20c728539b10b7540e928a1aa72d73113256c7335db4eb0f62f01574f91bb1c80000541c81bb4a91bb0000b436736613708873b0fa4822d20c728539b10b, 0x74b2f57536a872f13851e1461841375a00fa1c84821b532b51539b0001846ce16b20a5301c800000b6ce3673666a813727373472f0c77a020a5340fa00008873b0b413739b0e928a36736675410b0fa4822852d20c74ac1c85d01a233456c290, 0xb6ce36736674b7536a872f39b4447f61922734fa39b00000b2f56ce3673667532651844f544400000b6ce3673665ef2f56a872f29039b1921ad7f64442654820af4ac7ac39b0006406436496a800656856676e4ac00000b6ce3673665ef, 0x1a952064533b1a90006576436400c432733942a4aa18d6f54494473423ab64569539b33b5b800032732961e39b00000b6ce3673665ef74b2f57536a872f39b26f28d4445a05a85a21ad51e4fa1c82944821b57fd32b5151b50001922734fa5a8, 0x67e10509968234168312577f7416856863ab7fb1f84bc1e34cc65751f3392ce4263ab00067e6826836856866433db6575b81a96e532a5ba3ab0003db65701267e68268368568609964342a4102d018d21d6168043e328f1ff40a21e4473ee3ab, 0x7b46432945077e63ab1e274d3e30510693a20a166f3db6706570126016e569621d6e06f53da3ab0006630a14cc0a10006ce3673666a81257414bc3e300000b6ce3673666a872f74b2f57531b519f51e7e626f4f54441926bf6416447b4643640, 0x3da00000b6ce3673666a872f03374b2f57537f51b519f51e6087f71ab6403d06f512d3da6ac11312577f5205074af0ec3da00074b7e66045b852000000b2f56ce36736675303374b7f51b519f26f4f54446a872f51e6081927f71ab6bf641644, 0x3666bf6416444775074fc07346c0ec5d10994821e51f82e317f4ba58223e22c52f1e500000b6ce3673666a872f03374b2f57537f51b519f51e6087f71ab1386403393da6e00696ac11312577f52050746c0ec67e4af68212d6834aa685688687, 0x331b574b75319f51e19226f4446012d061635b5f86e541001269668d4f528d6081ad5ef3da21d3f10696ac1e57e618d8041a942165e65f6606626df02d6651031f83de8058061a90000991a91f81a900000b1253f127c7341ab1387b96ce367, 0x36603374b26f44428d6a872f2f57537f51b519f51e6081925ef7f77341ab1386bf6416447b464364060168d2d061635b1a942633951f6881a568750768568368267e7a01e65341a900000b7f56406436ce3673666bf6416447b46a872f2f57f7, 0xb6576ce3673666a872f74b2f57531b519f51e6081ad1925ef7f77341ab1386bf6416447b46400c432733951f1a55071e567e0994826822e375b6835654fc68517f68668717668852f68d2055ca3da00000b7a01e65341e500000b6ce367, 0x1e700000b66312511368d6576ce3673666a872f2f575319f51e6081ad1927341ab1386bf6416447b46436405071e50ec67e0994824af6822e375b6835654fc68517f6866873ae68951f7e035b1e36d44ba2051e752f52d2524b215a1584e91e3, 0xb6ce3673666a872f03374b2f57537f51b519f51e1ad5ef7f76bf6416447b464364026f28d4444f53ab1a96573da4263f040c2ce1e37e651f34f7e035b04a6d46162e327b5651e764537d5fc2ef4433ea1a71a900064064335b7b437f35c622, 0x12510b7e542165f65e03300000b6ce36736674b6a872f2f575319f51e1927f64441f11752656082904f41e304a7e679a0a16ac12510b35c51f33942642165e4a665f0a10002bd32742635c00000b6ce3673666a872f7f67532ae4945ae1e3000, 0x3ab00002d2d815e3d035c00003d0770770005344bf0be1a900006967202f0a100000b7341ab2f56ce3673667536a872f7f51386436407f703374b5ef1b519f51e1926081a97f62654442905074f47e61e304a4827a020a5340a10af34f8006ac, 0x6bf6416440bb23b6a87a826f75374d7a072f2f55751e27d16406437b461635b5f87891b519f4fa6086576d50c45a84441ab7b96ac1130e94214bc65e14e65f51b3c12294844810b724951f3f569e7e66a54af4790c135c1b76996453e74041ef, 0x3395492155d26a52d80c164569929e41f3ab00000b7f56406436ce3673666bf6416447b461635b5f86a872f7537a826f7895ef4fa6080a11130336576d50c444428d7341ab2f51387a01e51a920a5b33545960774763ab3ab00000b6ce367366, 0x9d54946147024f17f4d83f000000b7f56406436ce3673666bf6416447b461635b5f86a872f7537a826f7891b519f5ef2f55750336576d50c444428d7341383ab67e0994826e768227b2e342e6835fe5706855b32056866873542496883db51f, 0x5705b31040633f01e27a074d1e54212007c446055e4bc65e07747014e65f59609d51b51f3c17e623f4af3f56a535c0c164569941f40426d2890f42404e43ab00006304a6577b964364067e09968220568368568668724968845f3db51f0f0339, 0x55e4bc65e07747014e65f5960b951b4583c108e23f5b34b200000b6ce3673666a872f7537a826f7890a177f2f55750e97f51b519f5ef4fa6081136ac6400336576d50c45a844428d7341ab1386bf6416447b46435f861635b3ab04a27b2e35fe, 0x4143f000067e68268368568668768868a3ae09902f6e74d80c46e543568c41b62331542f4152763ae00042a41026c4d800000b27b0a10e919f6ce3673666a86081136ac0c465772f7537a826f5a844428d7341ab2f51e27a074d1e54217c4460, 0x2490774b23ab0006d222c7cb4814b200000b7f56400336576d50c46433ab2d03f56ce3673666a872f7537a826f7890a177f1b519f5ef4fa1ad2f55751137341386bf6416447b404a27b2e35fe5705891040632054b23ae6e73f067142e286028, 0xb0a11136ac7f56400336576d50c46ce3673666a872f7537a826f5a844428d7341ab2f51387b96434fa7895756085ef1b519f0e93ab3762d03f53f06d934f51f68868768568368267e1e27a074d4211a94bc65e20a14e65f5b351b3543c15d2, 0x3d91271364593ab0000124d86bb52000000b6ce3673666a872f7537a826f5a844428d0337342f57f51386406bf6416446570a11133ab29429b3db68868768568368267e7a01f53f07fe1a95a220a19f3e34f41e23ab0001a218616d5343f0000, 0x2f50c409f40c64d6570905ba5b80003d90a14d85ba57f09f09012713645958200000b6ce3673666a872f7537a826f5a84440337342f56bf6416447f57b46436403ab4d85200c46e502f3ae4355ba7a00157fe41b5a229b19f09078957f09f64d, 0x1ad5a80f44af14e66374d1e24bc6630006ce3673666bf6416447b47b94823af27b2e31411ef57058920506345f66300000b02f1137b964308e08f61e37d6450f44af45d0ec10b0775b459636f5e200000b6ce3673666a872f7537a826f5a8444, 0x5ef4fa60857564026a2ce28d7341ab1385b84d83f56576d54fb43b64818a0c16a63b93a839a02f6710285e264d0df66364528761e34f7e004a5fc6d427b0b25701042052155fe5d25b43585b80000772154602150001256ce3673666a84fa608, 0x27b66e5702055820006ce3673666a81ad6bf64164427b2e347017f66d52f67e17668268668368566e0001751ad52f66d00038037964b66c00000b7f56436ce3673666bf6416447b46a872f7532f50337a826f4445a83ab68d7891b519f582113, 0xb7f56400333ab26a2ce68d6ce3673666a872f7537a826f5a84441ab2f56bf6416447b46434fa7895751b519f5821135b85f861657f35b6576d54fb0c443b64818a3f50c16a63b93a839a02f66367164502828761e5b909e64d0ab66c35a, 0xb6ce3673666a872f7537a826f5a844428d2f51b55a27f81ad33451e5a07fd68c00064026a64366368902f0592d55203b964526b68a00026a68d66302f5206576d54140c454b68900068d5b840c65752001541b66300068d0c443b4d86a65b8]
private def c_0_4 : List Nat := [0xb6ce3673666a872f7537a826f5a84442f519f2e351e4f51ad27b6f52001053417410e94e87890004f259f17f6f500000b6ce3673666a872f7537a826f5a844428d2f51b55a258d1ad33451e5a07fd6d200002f5b952029c657414691000, 0x40c6d26575204326fa6e04381281184e83d774112800000b64064335b26a2ce68d6ce3673666a872f7537a826f5a84447342f56bf6416447b42cf3616915b840c65752041b6e03f429c1ed6d219f2e36017894f55497a01053417410e94e829c, 0x3f53a83e32262340f445f1f700068d5b840c6570124d852043269241b1184301f73d70e43e30832201e26c05b900000b2f56ce3673667536a872f1c360851e4e800000b64026a2ce68d6ce3673666a872f7537a826f5a84442f56435b96215b8, 0x27b6f51f71515b840c6575206e015100000b4942d526a68d02f5b40695201131046570636d54fb0c443b64818a3f543939a3a82051390f421502d4af0be1515d21510002d526a68d3c43d35b902f0695201046570636d54fb4140c443b6481f7, 0x6952032e1131046570633f57096d54fb2050c164866e39a3a80cd0f446b1f700000b6402d56ce3673666bf64164437f64335b68c1387b912815115100000b26a2ce6ce3673666a872f7537a826f5a844428d7341ab2f519f2e34e851e4f51ad, 0x7a826f68c19f4f526a68d6a872f5a84447b96431513535e41f75b840c6573a90124d85204326fa6e041b3f41181e46923d73e34301f50e43af70f15100000b2d56ce3673666a872f7537a826f5a82e32f519f51e1ad4f527b6f526a2ce68d02f, 0x5201130e96576d54fb0c443b64818a0c139a3a80df0f44af0be14c5e24591f700064026a68d6ce3673666bf6416447b464361629c6452d515166302f5206576d541454b0c415100000b6406ce3673666bf6416447b461629c6452d55f82f5753, 0x64415137d64537f2d51e76891f75b840c6570124d85204326fa6e041b3f41185b96923d71284301e40e43e30832201f56c012800000b7f56406430333ab37d6452d56892f56ce3673667537a826f19f4f54e826a2ce68d44428d7341ab02f069, 0x6ce3673666bf6416447b46436a85b840c6573a90124d85205ba6e041b3f435b61e2871e46452d54326fa1186923d74303e30e41f53af70f15100000b2f56ce3673667537a826f7f568c19f4f55826400333ab26a68d6a872f5a84446436bf641, 0x7a826f5a87f568c2e32f519f51e1ad4f527b6f55826400333ab26a2ce68d4447341ab7b964315102f0695201131046576d54fb4140c443b64818a3f539a3a81e40f464528769112800045d49807717f58406320545f52f1ea1e400064026a68d, 0x26b2a129f0f242967141c3c432113934d34324d42754922c0f200000b6ce3673666a872f7537a826f5a844428d0337342f57f51383ab58229468a1284820af7a074d1133f07fe1a95a220a19f3e34f41e212800000b1286ce3673666a872f753, 0x3666a872f7537a826f5a844428d7341ab2f51386bf6416447b44820af7a074d46c1133f07fe1a95a220a19f1254f41e22884bc5ba14e6570f21510006436406d50c44d804a6d935a68d43b26a3f50c16a63db41464818a3a839a4af0f46455ea, 0x6577b96401ff03242e3c46a611e67206402d10445412d1e400000b64364029d26c6ce3673666a872f7537a826f5a84442f56bf6416447b42ce15168c19f4f52885ba6576d54fb0c443b6483b93a82a164537f28962215100000b64326c6ce367, 0xc46887e63f56871ee68568368267e7a020055e5491e46452a141422408767239e11310411e4c402d12d1e400064326c6406576d50c43f528829d7b47b937f3426224392892d14115f91e44143b922408767206439e10445411e12d02d1e4000, 0x1e404a4820af6da6d934f7a011346c3f07fe1a95a220a19f4f42885ba6dd6575b33546de12800000b15164364029d26c6ce3673666a872f7537a826f5a84447342f51386bf6416447b468c19f2e351e4f51ad27b2886f56165ba3766576d54fb, 0x64374b1b577f09f4441254592987ac0905771ea00000b6ce3673667536a872f5ef3345a71e400000b2f56ce3673667536a872f29429057515100000b0337342f56ce3673667536a872f7f51386bf6416447b46437a826f28d4445a812826c151, 0x3761ea5f35a751e4f63347477827ac29b1f54c25671258007e55940731f732a55923417018a5381ea0007d16d97b964347945d1b71553df3c51ee2340007d16d98035234791b71f700000b0af4821842652f56ce3673666a872f6bf6416447b4, 0x417577f4444c21e91e90006bf6416441586a851e4f67827ac1f54c25761531f700000b6ce7f50af2f52651844821387347a03f04f410b20a6ac42165e65f11304a34f0331ab3673667536a872f6bf6416447b47b96436406574d80c46e55c1, 0x37f34259b43926d1e900012d02d0c44d815e3d02bf26b28760f40f30026b00033933b61e2870003341f75592340006a86a964164476033f6401f700000b04a34f0af4821842652f56ce3673667536a872f6436406bf6416442493c11581f75f3, 0x62241c35e33a61c26b00000b1ea3db7f51ab7340334827a00af1131386ce3f02f52651844f410b0f26436406d50c44d820a04a34f6d91e43673666bf6416447b47b96a83f51e955923412d30d02d3c174b0f34b217744407750a7ac35426b645, 0x20a04a34f3673667536a872f6bf6416447b41e91546a526c6160c137669957641f0ee1f17ac4f65f31754c21583c135c64529926d0f426b4c328724a0ee00000b7346ce3673666a85592345ef30d2870006406437b461637604a34f35a37f2a0, 0x29e59b1e900000b1ea6ce7f50af2f52651844821387347a03f04f410b11304a34f1ab3673667536a872f6403db0ee4af7e651e4f61c97ac5760ee00000b7f51ab7340334827a00af1131386ce3f02f52651844f410b1ea0f26436406d50c44d8, 0x7a03f00af11304a34f35a1e41842650331ab2f53673667536a872f6436406bf6416444f420a10b1ea6d50c40f20ee29b5754f62971ad00451f7e64af0f002d3c11ec5591e964515e35c3d02d63ce43612e0ee00064364029d29b0c47b437f342, 0x33456c7b80af27b4942e35651e300000b2f56ce3673667531b55a10f200000b2f56ce3673666a872f2651840ee1922734f60ee00000b2f52651841514e84f40ee1e30ee00000b1e47347f51386ce4820ee2681e50ee00000b7f54821386ce734, 0x3d90510693a266f67015a02f6724d80c46e53f12475494cc32a5b509412a45b12a00003d09409400067e6826836856876883ae5206573db2862975b71e90002882986161e500000b6ce3673666a872f1922f575319f51e74b2734f61380fa0c7, 0x42f41527612a00000b0c44266e564064315a1387b94cc32a5b51145d10bd15045b15000007311445d11400000b2e36ce3673666a872f2f519f4f675351e4e873433412a12a00000b6436bf6416447b41e574b6a872f7b96407a07827597b854d, 0x4261387b96400f01501143c55d123f11400000b0f22e36ce3673666a872f7f61e31922f527319f4f64e86bf6416446402d31377341ab7537b46431e51e97a07597b83d90510693a202f66f6726704d80c46e53f143512a1505491ec41b623315, 0xe910474923d46245a06308e5f85b73761e90000550a242615000004105505500000b1386436404d83df57f5200c46e51cb02f3ae3f14357a07597c455e01541b1ec54911467002d66f1303a205111310449811400000b6e564332a5b50c43f1, 0x7847645c0ec2160000410dd0dd0007b46406433765f80696ac33f0c46573f570467169934c6a639a39f42e1ae0286043db64a2491f937736b41720562c5492161ea00000b6576d519f4f627b5706ce36736678f51e74b6a802f3ae6727597c4, 0x3667536a872f0ee7f61922f52737f50f219f4f627b03312a57078f51e74b56c2e31e34e86bf6416446402d31377341ab1387b46431146571506d533f1e90691130e974945a08e5b75b33765f806348f1ea0b76a50c16990dd64a37137f5de62c, 0x6402d31370337341ab1387b464327b2e312a56c78f57021626c28829d61637626b4d85b50c44263f15866d92013545d17f421455e21600000b64364029d26c6576d55b70c433f7e01e73f56d46451ee2052a15494147a06e726b00000b6ce367, 0x6043c11c91534af2160004d83df57f5200c46e51cb02f4354af01515541b02d0f01cb00034f6d926c28829d6163765b753f6576655b56623546614e328700000b7f56ce3673666a872f0ee7f60f21e31922f575319f51e74b2734f66bf641644, 0x7f51386bf6416447b46436400ee7f61922731372d30f219f4e851e4f674b1e321604a4820af6d934f7d11e27a078246c6ac1130e97b87494bb1a942156c14c23d65e33465f2871cb6571506d55b75b345a0c43763546165960b34760b7484229, 0x6a50630c148f0dd64a37f64530c2d842e08e00000b6436406d50c44d86ce3673666a872f7f61922f57530f219f51e74b2734f66bf6416442d37347b41e528856c6163765b734f04a2e378626b1e500000b0337341ab2f56ce3673667536a872f, 0x14c3340a25960774760b74842296043c11c91534af08e00000b0f26436406d50c44d81e50a11256ce3673666a872f7f61922f575319f51e74b2734f61e36bf6416442d31377341387b412a2e327b56c7497860a245a1e908e5b75b33761ea5f8, 0x4bb14c1cb0a100000b6ce3673666a872f1280ee7f61922f57537f50f219f51e74b4e82734f61e36bf6416446402d31372160337341ab1386436d50c44d81e50a16ac11312508e04a4826d934f7d17a07821e27b846c5b75b31a94bb56c35423d, 0x6a872f7f61922f57530f219f51e74b4e82734f61e36bf6416446402d31377341ab7b40a10af12a2e327b78678f1140a100000b6ce3673666a872f7f61922f50f219f2734f66436bf6416446402d35203ae1e275351e7824e81ab7b41131257b8, 0x1b508e7a40fa5754f626f1845a10a100000b73308e00000b6ce3673666bf6416447f57b46436406a872f2f50331280ee2167f60f21922732d319f4f608e6574d85200c44350a129d28841b6f22a164537f30962241128903300000b6ce367366, 0x7a826f4f20fa00019b1800920dd0000ac6ce36736679816c73019a2e375c0b76c133268c5ae7f62ae0b70000ac6ce3673667ef0337987c973516c73025f27b75b4b32c55664d65d012c68c0a15ae0b700000564064364975448c1d508d7c91e3, 0x1305485c161659c22c1f840621568e50a44343906d45812a7091460c11310a30b56455221a70a30004293d30aa13f70914600004a34f6d954b3de1a75e92b535360f12a0000ac6ce3673667987c97301b57ff7727ac4f612800000b146114000, 0x1f84141031ff39e1140000ac7307f61842657c94f67424827d66ce3673661147824c217312812573516c7627a13f01514f420a1a910b6bf6416447b464364004a7d16d97ef0337985747b64570a209268d2b355c59429b7f74fc1cf1704c1155, 0x1002e0770920c46ce7627354827a13f064364034f6d93673667ef7987c97302327f60a32651840047e67721514f41284984fc77f10b20a12515a0f34561a959609d06d2b64583f54066ec11409e08f61e12a00002d3f50c163b6993c16ec671, 0x5e804a34f59643906d45808f0c10910a06171e51d83245214423166a00184ab1e90004480180180006405ea37f1e500009e08f61e08f00031909f6161cb00068d04a0c463b42a6486a63a839a02f0f46715ea3211ab0000ac57404a7d116c455, 0x2651511842325747d116c4556d96bf6416447ef7c97356434827b47627a13f00a312a0047e677268d4f41284f24984fc77f10b1250f34561ab1cb1e942a0a300004a6d97b41cb7f364065707740c2971e94431e90000ac65768e48200435a5e7, 0x2166ce5bb29a2962db28d79126b0000956b332632c5a521600000b72f7532f551e1ea0006352f063751e1510007c029057012a0000ac0ad0b704a6ce36736679816c7300dd0a33320a30000ac0ad7300b704a0dd6c16ce3673667980fa7f6, 0x73173258c1bb00000b74f7587a91516ce1a418975476e51e2f55a521672d73224610534113210b1094eb1521571bb1570006ce20a24624600000b2362315412460006bd6cb6cc6cd3673662312462415532310006bd36736624e251236553236, 0xb00a08d2f564364064975372f19f1841b55db5a033429a00000a15715700000b7581a474f1896ce7a91511ea5a572d73226b76e15726828d2871570001bb6ce3673667326a872d1aa1861377ce5a72870006ce3673666a80b62a228a72d, 0x36736679812a2c54b37ef7c973557416c30d5070ef4827a11a963120a29a4f42657b80e91e257048c7424bc12a0000ac7306ce36736679812a2c54b37c973516c1577e64827a11a920a29a29c4f47a87b85ae57048c30d00000a08d29a1ea29c, 0xac0b704a6ce3673667ef0337987c973516c7301a21866341c34e851519f1840dd5a04b34d61c85d048212c30d0000ac0ad0b76ce3673667ef0337987c973516c7300a34b32c54d612a1a24e85d019f18412c5a04821c80a30000ac7306ce, 0x7a45ef5db56c35b35c0000ac3e348c35b00000b46c33a0000ac6ce36736632c1570dd49812c0ef5077c026829032e32c0005d07ec7a456c32e0000ac6ce3673664b32c54d61577ec12c0ef5d05077a47c029056c32c0006ce36736673a797326, 0x6e468e6606623ea4256ee1961b14363ae0003ab0c10204294316ba3fc39f3ae3ff6b913e3ae00025d3fe6f86fd3ae0000204293cd01a05963b4317096ba6bb3fc3c63ab3996f413f7063ab00063b07268f44211d39d39817c3ab0006ce367366, 0x68368267e42165e65f01a02e3ab0c16bb3ae0161ae3a839a13902d3d043163a6900184093ab00001a3f50204293cd7232743d04141ff1033c43d000066b27734d41c3d00000204293ab0c16bb0696ac68668568368267e42165e65f01a02e3ae, 0x4396bb40c3f63c53d470611d4426eb34d70a3d70003ab02042901a0c16bb4393ae67c68e3ea3ae0003ab01a0204290c16bb4390696ac68668568368267e42165e65f3cd66a02e0166483a86463d066902d6676613ae0000204290696ac686685, 0x68e1df54b02f3de19d6071b82813e73ab00011e2243c93ab0000204290693cd01a02e3ab3ae05963b4394313d713f3d33d94423166a00180690003ab3cd3ae0593f602043163b4296eb34d2213fe3d90003cd3ae63b02005943167d4293ab01a, 0x2604b73ab00059c34f64419b0dd7f340c4b702f1dd4ce6ae7eb6ad6456b133b3293806153d700000a1ea3ae0000ac35b04a7d16d96ce3673666bf64164456c74a7fc7851f74cd09214c68d0554eb45746215a1301b716659c42a3f50693ab40c, 0x42165e65f7a135a64364032604a7d134f6d96ce3673667ef0336bf6417987c973557416c73033a1a963123b20a29a4f42657b80e91e235c5d05a03ab74b77f3ae4cd7e648751b4af5071300f359c4103d74550775963545b368d1ab3f540c22a, 0x4826ce36736628d1bd7307f62651841287c92684f479823264004a7d16bf6416447ef73557416c5754f53d77420041737f77b645729b0a259440c8003d70000ac04a7d16bf6416445754f57420041737b61f70922b32605943d70003a00ac482, 0x7307f62651841281257c92684f410b57404a7d116c0dd45579823242165e65f6bf6416447b464364034f6d97ef7353d70f67ac1f14c24f651b0047e67724564af5071cb0f359c41007759606d2b64581e93f509d1ab4066ec11408f1ab0000ac, 0xa368e19102d4db3c53d42fb1ab22662746314b14b00007e34f07950e3531ab0000ac73016c0ad6ce3675747357c93667987ef0330b704a0a330d32632c4823ab1bd2c528d7f62651841ab7d677a4f60a30003a00ac4826ce3673663ab28d1bd, 0x1354bf2681861bd2b21c249423c64759f36035f48811f19a75c4b76b56b74f31a41897424d614b19166036a2c602d62b4dd6d614b00009266a40c64066251016f55a6686661910000ac07e34f04a19a11f09268d02e08d6b6737738079736730, 0x73873072a72e72c49464720a4880ae4bf1861bd2b259f11f19a75c4556b56b74f30730501a416f74209240c7b666a04551855a0a366802d6666611910003a00ac42165e65f73507e34f04a37854008d6b673773873072a72e72c62d073050092, 0x7e34f04a37854008d73072a72c7501a418916f4c10ef10d00c1042001ab1c25fd1350ae46000c0005415392b21c200000b17f55e4b71321ab00007e34f04a56219a75c00c4f300c0003a00ac14b42165e65f73507e34f04a37854008d6b6737, 0x7e34f04a08d72a72c61900c0ec0be10b14112914b49818916f4c100c0000ac1ab16514b0000ac37819100c14b1a218616d1cb00c0004bf53472a1cb0000ac37873508d72a72c4af0ef10d4f713533a14b0002681864f71350000ac19114b735, 0x10d12c07e34f04a19a75c5fd5a31352c60001355a31a24f77c038d2b60000ac72e73508d1c775a1e90b437807e34f04a72a72c4d617f2b24984eb75075848714c49f23c0007ee32f79c1e90000ac07e34f04a08d10411f2f91910000ac378735, 0x15267e6826836856866bf6416440996b673773807972c0c432d05059c5db45c02e2e50933b45e537e7665795bc1f801d68d63b0556715c83af45e3490b922b63332c0000410930930007c038d3260005f52f919a75c7635a313530d0000ac08d, 0x67e68268368568609902e40c3b42051f83ea5e538137e4db16814840a45a16a1f91be3e716a0000ac73500c1c707e34f04a08d72e0b475a19123c6477307985f51e912c10d2b65fd17f7464ee26f5a332672a3780be4bf1b61ab7587502c630d, 0xac73507e34f04a08d72e00c0b41c775a19123c6477307985f51e912c10d2b65fd17f3781ab75875030d74667e6826836856866bf6416446b673773807973672a4ee32c09268d05516a65759c2f63a95db51e3af1a121e71432c00009268d71f, 0x17f3781ab7587502c630d7466bf6416440996b673773807973672a09271f68d1a102e16a3b42050e04433ea3815ca1686bb6641a100004103d0e00e000068d67e68268368568673065759c2f63a95db51e3af1a121e7141a100000a5a8349000, 0x6856862396bf6416443786b673773873672a72c5a30be32632c78a3491a10c432d05059c5db45c02e2e50935e57665bc57968d1f64db5ca1480e04651a10000ac73507e34f04a08d72e00c0b41c775a19123c6477307985f51e912c10d2b65fd, 0x7923972a72c32d05055345c24f0935fa5bc25063b0e33af22f0e300073572e00c0b41c775a1a11bd28d79c00c0000ac73507e34f04a00c0b408d72e1c775a19123c6477307985f51e912c10d2b65fd1b617f7582c630d74609907967e682683, 0x68d3ea0e01685ca6646bb0e00000ac00c7a109972e73073508d07e34f04a0b41c775a7986471e919123c12c10d30d6b673767e68268368568621402e5f52b65fd17f6bf6416442522c652f2057383813595f25f15e576679c28d5a30be37e1b6, 0x4654620635e54db1480e30000ac73507e34f04a08d72e00c7a10b41c775a19123c6477307985f51e912c10d2b65fd17f6b673767e68268368568621402e3b475030d2c67466bf64164425209937873807973672a52f2053810e309271f16a443, 0x6b604a73773837800c7a167e0990b41c76826bf75a7986476836411e91915f568564423c68625274612c10d23921430d2b602e7505fd17f1b60e01bd5a30be0e332d0505db45c2e50935e57665bc68d0554db46514800c00002e09268d05516a, 0x34f09307e16a7677961910006ce36736672e75a7670e05f575f16a15716a00000b00a1aa3677343664f96372f00e316a00000b6ce36736672d7317325db0e300000b1bb0e000078473076876b0930000ac72a72e72c73073507e07908d34f736, 0xe02502c61a930d00000b2b62c600009c1f02b600000b0f525000009c0f50f500000b28724f00000a00b23623c00075a00c72e64308d2f30e07671c77bf5a029026558c21400000c72c1a23264f81c70000b43661c73671a10000b400c04a482, 0x1c34f83d70000ac0e91091255683ab00063175e4bf38d0000ac00104a34f07e3673661f129076723c75f73572a53778177a6315a724f4bf32c0be3780000ac6ce3673667547bf2071091155306061847c51cb30d72c4874f84a91c332c0006ce, 0x3e345729b08b58d5f83763f100000b00a2a43e300072c0e04f13d90000ac48200104a34f07e36736676775f73572a1f17ac3781d51bd3d95537d42077682273780000ac3673660f678138d3ab7d410b4877d73d71844a93d900000b2902a26c5, 0x58c7c074272a73572c71f3f140a1770c441542500042a1092f37dd5ce4ad1844150004d649818a40a0006ce36736658c75f0ba5aa56a18a72c50f3f10000ac74201007f3f145a0420420000410420420000ac7687427b464364059c30707f0c4, 0x2f50006165d515442f0000ac6bf6416446ce7357675cc18426558c2ae5c611f19a7424dd1155a75671097c00e072c7ab6340421c376875c32b7b464364072a03f68d4255165113767b65f85d508b4270000ac68d67e6826836856860996ce767, 0x3db6884250420000ac67e6826836856876bf6416446ce7357675cc18426558c2ae5c611f19a7424dd1155a75671097c00e072c7ab63404202e75c32b7b464364003f4270925af6880c43763db42f61629b2f52f32f500000b2f57de5aa56d25f, 0xac6ce7675cc26558c7c072a73503f2ae5c619a75c32b3d904223c4780420000ac6bf6416446ce7357675cc18426558c2ae5c611f19a7424dd1155a75671097c00e072c7ab63404276875c32b7b464364003f67e6826836856872f57db4b97fb, 0x3780006ce3673666a858c42728d1377914350006ce4bf7c30be4270000ac7675cc2650e072a72c6ce58c7427c004248223c7d617353721723b32b04200000b2f532b0006ce36736664f6a85cc5a72651847aa5671866081094bf4a914c2f5000, 0x75075818977550015225f4d646c0000ac72a72c1d378349849f15245e00004a00134f07e3677350e076736675f3787f579616a78476826b37800000a26b26b0000ac00104a34f07e36736676775f72a48223c37804248c58c4352651e223b531, 0x72c45e10d6375a777248c1bd7ee56c4eb6c90f62903d74871414f849f1b645e0000ac46c37872a72c33576b2966c756c11f19a11548418949845e74645e0000ac76b5bb2b24dd4d67464840000ac37872a7457840937683352966c711f19a45e, 0x76426f5aa45e64308d2f30e308800000a0e30e30001a175a1910b41bd73c48c00c72e5bb21409345e08826f56c08800000a0880880000880b47536372db0880000ac37872a46c45e75410b4945a77642c57ee5aa4eb10d45e0000ac46c37872a, 0xc70007ee2d36404840006ce3677350e07677f536675f79616a78476826b46c0007670e000c4947de2db1c77bf2902db00049475a72e0e07677de1c758c5a02652db00007908d0887ee2140001a175a1910b473c48c00c72e08875476849456c, 0x68d1910b41bd09973c48c1d500c72a72c76810b7540c74ab0e37644eb79959026f0f62902984c35aa11f19a3ad1f45077dd4f11cf4b802d1df4a41583ad00000a6ce3673661c36081b67de5154c300064064364900576875456c4ab00000a0c7, 0x46c7b46166437670e01910b41bd73c48c1d500c72c3ad5bb3044db58c27b4f158519a3ad0000ac0e01c776700c72c0f62903d74f87bf1b64c34f17450e549f4db0000ac0c459c02e1a16bf64164448408872e75a07946c7b46166436407670e0, 0x1d500c72c1c74db4f87bf1b64e850f5bb57818c26d6454fb0003042f36164e80000c459c02e1a16bf64164475a1910b41bd48c00c72e4840880790e07673ad4947de1c77bf5a029026558c3ad0000c459c02e1a16bf64164448408872e75a079, 0x59019a0881542092f350f4f118c4bb6451f237f18e5af51a2813ad0001a10b429048c1bd1910c459c02e2142db6bf64164472e75a46c7b46437670e009967e6826836856866873ad6883db1f83b43cd3ea71a71931671b6550c169941f05e73c, 0x27b4f158519a2140000ac48c0b41bd1911a10c459c02e2142db6bf64164472e75a46c7b46436407670e009967e6826836856866873ad6883db1f83b43cd3ea71a71931671b6550c169941f05e1d500c72c26f0f64fb7687540c73ab7647995db, 0x2f330461651000000a6436406496bf6416440052d31375bb50e0001a175a1910b473c48c00c72e3ad08d09345e56c2cd4fb00000c72e72c0e076758c27b4f158519a3ad0001a175a1910b41bd48c00c72e72c0c459c02e2140e07672db3ad58c, 0x67e6826836856860996436402496bf6416447b42900f66c921409248468d71f1911bd72a72c7547cf1c73d75bb1b67bf4f15104e80e525f02e4d63a930210e3af02d4a021e1307d171453345516e09b5be09b00003d09b09b00064368d50e42a, 0xc77995db7644eb11f19a75c5aa10e6573b40887dd40c4433ea02d1f81585904571b408b4a408800067e68268368568609924909268d02e42a3a92f110e3af02d21e1307135331f820b58b10e0000ac72e1a175a0b473c00c4fb26f45e08d767, 0xc72e0b41bd1911a16bf75a6416442140924840884942db5bb08d63709345e56c26f0880000ac1a16bf64164421409248405571f75a19167e6826836856860b41bd09973c48c1d500c72a72e4fb26f29045e64064308d7b476709b4db76810b, 0x3f57d712712700018418507e16e00008d6b607e34f7377380796bf64164401242a01412708b7d77873814290620c700008d6b607e34f7377380082c90103cd02e06338137e3592b55f260b63635135760a0b400048c6ce2db1bd09b00073c48c, 0x72a16f4c175e54d1d56b607e34f7376bf6416440f677576574575826f00c45e3700060083754eb14f02d4c523755332d09268d0c765706340c5f836a4a012710c51e5bb7b712700008d6b607e34f7377385e568d6c97574fc0791be4fe1f816e, 0x6bf64164475a73c1d500c72a72e72c07e08d34f6b67ee45e7577373750080064fc16f5fd7754c176575e54d0b44eb12714f63702d4c55bb23710c55302e0c759c6e50c70000ac75a0881f172e20010437b17f08d72c25f6c97574fc5fd73c7ee, 0x2fb2ea5f818500075a73c48c00c72e45e0932cd56c16e0000ac7ee75a08873c48c72a72e72c74a56c78112717f14f7587824984c815212700048c1d517f25f50014f0000ac4d64b715277b4c81270000ac10408820037b25f17f1f10f626f6c9, 0xc77ee1272171150b44d64b774675e4c809b0000ac09b08d0882001040c71276376bf64164416e3703756b607e34f7377387ee75a73c48c1d500c72a72e72c17f25f14f5857584987467b60b45bb18501202e59c6bb08b38103e0624290b4000, 0x53300700000a00700700004e4480070070000b46bd0070070003662c83675bb0022e60b40000ac08873c48c1d500c72a72e72c75a09b04a00137834f1bd7a826f07e16e0e07674ab7c258c23c4f842716d09b0000ac08873c72a20010409b08d, 0x4eb10d0ef5aa56d25f09b0000ac30136636708d7ee0021bd00708873c00c72a72c76b20d10d4eb0ec1414f87a71b64f109b0000ac08873c00c72a72c09b3663013671bd08d0027ee10449400720d10d4d67a24eb17f2c60ec0be4984f81a416d, 0xac00773c00c72a7ee09b0e525f5aa4d610d09b00009375a00708848c1d500c72e72c78e4f37b278409b0000ac00708873c48c72a72e36630136708d00209309b2c64786c156519a0930000ac30136636708d7ee0021bd00773c00c72a09b10b, 0x23c37826f03f00772a58c4352651e26315320880000ac00c72a72e72c1d548c73c08809375a00704a00137834f1bd7a826f07e16e4ab0e07677c24f858c23c16d4270070000ac09375a00708873c00c72a72e09b08d76723c4783d978e007000, 0x34f07e3670e076736603f75a37846c7a828d48223c0887427c07d60934bf0be10b14c7bf4f81097c86344a91840880000010887c072e04a34f07e36736675a46c4820e000c72c20a16d4f80930000ac04a34f07e00136736675a76772e46c482, 0x4bf4f114114f08d1297a249816f16e00008800c7677bf7de14f00072e64064308d64976723c75a1270000ac72a72c1290b44980c70001a418916f5330b40000ac08800c72c1040e54f109b0002681864f80930000ac00700c72a72e72c04a001, 0x16d4f816e00072c00c09308872b16e1851910b41be4af1b609b49816e0000ac77e1be00072b6406431276494bf03f1910000ac0ec18500072c00c0930884f81a21b609b0c764064312764916e03f16e0000ac08800c72c4f81b61a209372a478, 0xc72e72c72b12945e49832f26f2cd4eb2c82c97752db0000ac14c2c90000ac74a2c800075a03f08800c72e72c7c075b29058519a4f12db08d45e2142cd56c2370007687840935bb1892694f921400020b64120b0006bf20b00000c72c16e1e6, 0x1e300000b00a5ef74b7327f072f37859f19273b13729c7ec2d22d200000a00b72f74b73225f17f5655154f20b66c326f3781ea08d2ae37800000b00a64364064908d72f0f27f619f1921ea1ea0007574fc5801a43780000ac1092e600075a03f, 0x6ce3673666a873d2a20b61bb59d5fe78f2b25a42d200000b7325ef1e37537547f01e300000a00b74b7322d276e1e33b459f25f5636f52a21e300000a00b74b73273b5a83782a23b400056359d25f37800000a2d276e37859f7ed08d1b51e3, 0x2a20b650052300064309240c68d50e1f842a5902f352200026f1dc1f152e52100000a4fb3411051dc78b51800000a1157410e549f4fb00000b00a1e34f11b67ce29429058546c00000b7f01a23b425f75b59d73f73d7ce3b400000b5632d23b4, 0x52c15813002d18e0006bf6416447b451005e05e00005e59c05e00000a67e6826836856876886860996bf6416447b46436405223db1f84105906e72f342e3ea52357850f71971a18c31664529e4113e041718e02805e05e00000b5aa25f17f4f1, 0x6081b61c356651858c26f5c652167e1050996823416831150e513210968549f68624905e0c46e518e0927db2d350e4d615802d11101471c4a07eb30237664540c4435f86163611101f81f23032263bc3df4cf17e05e0006436400c40922d34d6, 0xb00a09273926f7a86bf64164430721c07f5235782ce29b58d06620846506600004106606600000a1dc78b11000000b1e32f908d3b41aa1bb46c25f05e05e00000a00b1e32f908d3b473164f1bb1aa6bf6416447b464364075b27b4f81a2, 0xa00b59e26f56427b73959d73158c2735675d967e10568234168374977c13210968568606640c0ab7fb52f0ab00000a7db26f1053417490990922737a86bf64164440c5da7fb3b20523765115f86167b62260ab4bc4731840ab000041052052, 0x6ce1e305e2f959e6406437b47a826f73956459d75b27b7314f856758c6081b627311067e1050990ab6823410c468374977c13259c68568668718e3db7fb29b1f852f2a44107db2f351661637605e00000a17768868d40a41552350f18a18e000, 0x7b00004107a07a0007035b234100072e00775a76758c26f5cc1840ab2e603f00c18e5bb5786d50c442f1e329845959021c2f900005806721c00005807c1e30000584e818e0000ac7451100000ac4ee1050000ac0f60ab00000a00b6bf641644, 0x9b2db08d14f72e4f125f05e27b7bd2e676767e68268368568609964364024920b6447b47b91c363475a0073ad0ab26f1054db5cc1102f918471101059c3a971e68d0c46bb3af34121e08b44671345607b1f81df07a41b45f2841585fc4aa34f, 0x4150000ac46c46c00074248c11f25f4b946c0001a175a03f00700c72e4255163762ce6165bb3b44150000582f33b400067e6826836856861a175a08800c72c59c0660c40660000ac4fb3ad0000ac7422f900072c08800c09316e1a12374f81b6, 0x2374f81b66341c309b2db64064308d7b47677bd14f2e64f125f27b05e07b2f93ad1055150420664156883db29b1f65784b93b47db61651637604200000708825f1a12f91053ad27b67e68268368568620b64475a03f72e4254153db7db1f646c]
private def c_0_5 : List Nat := [0x34f72c00c09305e1a11a24f81e61916b673775b00772b11078178421452509a16f18945c4be0ae06646f56d16517f07b4b90ef0000ac10407b0000ac0ef0660000ac0be05e00072c00c09308800772e16e67e1a168220b75a683644685686687, 0x7e6b634f7370ef56520016e17f21409a4154af4eb1890420000662db1be3ad1894150005785bb2683ad0000ac10d2db00072c72b45c46f0ae21400000700c72e72b52f79f75e4d114f1be52c18916e0000ac12c14f0000880421c736636707e, 0x4940ef00c1911c714f0662db1be56d78816f1891dc25f75c52c1910000420ef08872c72b4eb1892694af16e1c70000ac16e16e0001b64984fc0e516e0000ac10b0ef00008800c72e72c72b09304205e1a275c1c74f83661a17c01e675b367191, 0x4b746c2521cc0001a15a726f2c85f51911910000ac1cc19100004276808849400700c72e72c72b1912681862b259f1c719a4f11dc21475e1274b94154254d61270000ac7464250001892695074150000ac4782140000ac11f1c700004220a088, 0x7a878a67e68268368568672b0500921cc2522ce4eb10e1cc00071f67e6826836856861a120b6445aa10e3b440c6161f63764b95167db10e00070310e10e00071f09268d67e6826836856860997db5163a93413af1df21e7132520000881c772b, 0x4d672c4cf2ce40a5164fb0001a175a26f2c800700c72b3766163af0c459c3b44cf5aa2ce4db00000c0925ac0504cf0001a17a80922ce4eb10e3af0000881a179919a72e75a0075a70fa00c7641c719108d27b0e376720b6447b464364026f2c8, 0x881a179919a72e75a0075a70fa00c7641c719108d27b0e376720b6447b464364026f2c87a878a51567e68268368568609972c7db4db2520c459c7184fb5164cf1cd68d43b50f6480aa5103a802d4e21391df02767125200005811151000072b, 0x19108d0e32e65a70fa27b76767e68268368568609964364024920b6447b47b926f2c87a878a72c72b1cc25246c1f64cf5093db06a23e01059c4670c410e3af58d2bd2084ba10e0006bf64164448c7d65ae67e7a86825156831766856864cf000, 0x50f5aa1cd2ce3ea42e18c10e0007d12e651567e6826836856876861a120b6440991cc0c459c51606d6881cd40a17768d50f5103b44e94a71841cc00005806d06d0007d109271f68d51634159c08b1cc00072e0071a175a00c0887647991c719a, 0xae46845c75e1864b97884254981270000427680884940ef00700c72e72c72b1270991a120b75a7547996445a776475c1c719a28d7a826f0fa23751578a2c863419164064308d7b47670e327b10e45c4551cc7eb3763af6456160c459c7183b4, 0x5e1a24be4f81e612700036636708d1a10426db0b40b40000ac77310e0000ac75d09a00072b72c72e00c00708804249410e03f36636707e08d34f6b673709a12717f25f77604200003f36636708d1a120a7684940ef59f75c1c719a7764551dc, 0x8d09a0021a17402b217f25f1274fc1eb2691911cc6db4be1270000ac7b11cc00003f36636708d00217f74025f1274fc2691a11eb4f14942b204209a05e1a24be4f81e619100003f36636700217f74025f4f14942b204208d09a1a116f1890b4, 0x700700004a72fb62b2fb0000582fb2fb0000583044a700036203f1a10d065e65f35f36073c01059c68d2c32da0c42372524dd5cc1363af00070369325200032a3195e52370000ac7432080006604991f600020d1eb4f919100004203f366367, 0x14a00003d09709700073c59f7404fc36273634f03f35f3605ae7d55150920100c407062b5e51c450c27c1ac56c2723f54e214a4632095684f61a014a0000582092090000920c43f501002d6fb6ec11408a0965ed4e20001600f802d4db000058, 0x65e65f4985ab4fc63475b1dc56a5924947941f606d45f4670ae06d00003f1a173c2084b97d636036259f3af2fb51535f7d50921ac56c0c45ae0dc74007062b1c450c2723f51f44db06d46114a06d00073c59f36203f36014a2fb59c09708b5e5, 0x1f40705e52090000580631f400003f1a10d065e65f35f36073c01059c68d2da0c42524dd5c61361c400000b00a72d7605801a000000a66d14a00003f36636708d7404f97841a11910426db1cc12700210e09a07e34f6b67370793624880d0, 0x2193af00036262b36a4af16002d4b01161c11d71ac50c5852932e500062b2da51e2931c150c1c100000a74c2da00020803f35f36073c2c32da4dd5b616011602d2c30000581161160000582e527200007907e34f08d6b67373620ae209467209, 0x1b619a4154af14a7c075b2085631a04b91c420945f07062b5e52722c30923cd2e54dd46146d21a1746601c11d71ac50c58529306d00062b36a4c04b01741c11740000c435f3603af3f56962de0c165469938540463f21a2d10c65a921a000058, 0x1c420945f07062b5e52722c30923cd2e54dd46146d21a1746601c11d71ac50c5852930b400000a78b0b400012703f36636700204210e08d09a07e34f6b67370793624881a10d065e65f35f3600dc73c7401cc6db0b41914be2694f978406d165, 0x1a205e04203f36636708d09a1a17401914f952526920a4be0b400003f36636700206d75c7a41a205e12704210e08d09a07e34f6b67370793624881a10d065e65f35f3600dc73c74020d78459f2004944b60b452f14a4f818926963175b4af208, 0xac7a216e00016e4af5071851270000ac16c0b400003f36636700208d1a174004209a10e12706d2681860934154940b416f19106d0004b67a71654f10b400012703f36636700204210e08d09a1a106d05e0b416f1894be4b622806d0000b406d, 0x36636708d17406614f0027400425ab4fc1a275b5921c400003f1a106d7a10b436636700208d7401271eb77016e1741411ac1c14af1b61740000ac1c11c100073016c4f36347504af7ae1c10000ac0e51ac0000ac1411410004984c4165174000, 0x3f36636708d1741a41a116f06d7a10020421c475c5805491dc1c400003f36636708d1741a41a116f06d7a10425925591e61c400003f1a106d7a136636700208d73c04217414f06642579d1c416517f1d74b979f17400016519a5491d700003f, 0xac1a91d700006d0425351a10331c408d26958075c5925591e61a10000ac5401c400006d04217475c3785492001a10000426db55917400004203f3661a136708d00206d0b47307a117475016f1a41d71c40667707a37594f34c41ac06d000, 0x9751562b1d436a6604b02c300007062b5e536a63f0715ed62e3580710002c30710c127504b09642907100005907109842b0710000923cd04b0c169904d07142b2c300035f07e34f08d6b673738536361b29300046e4750ae21a0000ac7ad209, 0xac0ad0ad0007307982c54c000000a2e54b00001f51757592e50000b41a108d14f1a406d4c12691276c47ee07907e34f6b673736216e7941c47300423f00d065e65f56559f7c02b217f3471d720922836035f48821a4c414129307159c30e, 0xf74bc6653854392664e226727161a0b20000583b94e20003a07053850005e562b34f0925b13cd1345372c70b20c16992664390b20000e104d63f3853636172660000410e10e10000b204b5ed0b200066a0ea6656676690ea0002660ea4bc0ea, 0x2d51549f66130e14d4a762b5e54d42263af21a0b24734720f704840c6656670c406966966a5b13854392660c104b04762e04800003d04804800007907e34f08d6b673736262b35f3600dc4887ee0ea0925b13cd0c41340b25535374701262c7, 0x23b5392b25a45ef33475c54d0ad0002c375c0480480000b41a108d14f1a406d4c12691276c47ee07907e34f6b673736216e7947361c47300423f00d065e65f1c719a4c44f04f32284b02f97c05344d12b24c036035f4880dc1f61c00ad1d447c, 0xf71f45f837615554e02d3c56601774a412600009268d59c2521300f70000ac7b80ea0000ac0e90b70000b41c72e30b768c0f22002ae4b70b20000ac0ad0ad00000b0ad12c0ad0006a84c11320f511315f1617781c223d20a0ad0ad0006a8228, 0x50746f4702152865d223f0b900d45808f0c10d60a009161737f1d85473e71f900d0000410d60d600005821521500042a5890632520000ac48714d00000b7fe13400020b6447b46436407987305b61ea4bb1d574b54d2c833f09268d0554577d1, 0xd00064364033b39108f0006430b44c102d13059c09268d3f56fb44373078a12b7b464000d34f7d151f47021568e5d24390b945808f0c10a009161737f64537d32961e00d00059c02d09268d3f56fb44340c0b44c94a01f81cd68e177252671, 0x770000583da0b90000580910a000065765c12c64012d1a579a0163ba0910006430b44c102d13059c7b464009200d3760525f84701f400d0006430b44c102d13059c09268d3f56fb44373078a7b464000d6167e251f68e43908f64537f33d64e, 0xf35891f446f4700775960d668d64843b1d80c12750aa3a86160df02f0f439b64500d00064033959c68d64843b3a82750aa02f0f408f6451d800059c3cd4e323f3f569e6960c169940441f2400d60f42894a80d600062c5270780d6000058077, 0x480331a13673660ad0b220b6447b46436407980b44c15747c91c47300423f00d065e65f07b20049414b1c252d6311e623b2b22ae29a4f41e20b70ea35c5a035b1267a813429c78a34912b4bc14d15802d13059c51000d0a03393270b951f4ce, 0xac0ad0ad0000ba7427707c04f11c51d449f0ad0007686c87540480001a106d7301c40483670333667980ad0b200d0b912b00d0000ac12b12b0004b37a17997ad52d16512b0000ac0b90b900016c17f7ad11f33208d2e32ae68c0f20b900006d, 0x4d156d07116071101059c3a92fa02d68d0c46bb1364d212b2180aa08b5374704db27071302f41b16c0153f401500070301501500070341816c0007035ad12b00036234f5aa4c116002d4d72fb68d59c2fa0972371364d25462182395530b9000, 0x59c6bb35f36071302f31206f65462e36f1d800070357d0b90000dc27c4db4730ad00012308b45f07100076804206d3f00d065e65f4f16c44f37d604836035f3660dc36707e07908d29334f6b614f1a479477073721a3624881f60ad1d45150b9, 0x6604990150000ac7d678177a7d46ce6313673667a826f73a28d7c138d4ba78021500020806d75436035f36636707e07908d34f7366b614f1a44152697373624881f61c01d449f16002d11601059c2fa68d12b07109762b0ad0b91d80ad000711, 0x75123700000a18821a00023b23d54d18800006d0425a456a2680ad00006d04200d10e14b1a13f00d065e65f37875c1cc6db5342682b21bd56a7680151dc2141c22083654b90ad2c55ae51535f21518807e07908d1be34f6b64157373621d4488, 0x35f01025271368d17721e2f73fd61b2dc2660007033df25200007907e34f08d6b67373621a414f73627210a5e55844580970ae45423d00005810a10a0000ad7a404206d75c52d2b210e14b3f05ef32621a4f81d76c46c620823749f21a0000ac, 0x5eb3803795f625a00054d1f225940c3f568d71d04c0c163f6990c604d4045d625a28600003d04c04c0000c413640c54d1f227100005808008000003d08008000059c07f0c413658754d1f226700008d79436051e23d59c2661365a726600007e, 0x3262761b5cf4a53295f05885eb38037a5f623a0000586ea2c700035f33002d04c3f56fb11402f0c967162e34a3316542c300003d0c90c900035f3601f225940c3f568d71d01a2bb04c0c15ed63f6990c604d4045a625a0326545f933b5f0588, 0x1f923a00069f09602f2fa0005ed62e3582dc00002d07e34f08d6b673707936248829362b63f23a3f56fb11402f0965ed62e35823a00008d7ee07e34f6b673707936248879429368d2b071d01a2bb53e0c15ed2396990c604d69e4045a623a2c7, 0x34f6b673707936248879429335f36052d28625a23a09240c68e7f368d2914434392fb09833d0c165409633162e23a00036063f62c33365437d33162e2fb00007e34f08d6b673707936248829335f3302c362b63f23a2dc2fa0c169904d53641f, 0xc604d53641f1780f94a55f05eb38037a5f608000037d2cf63f01a09804d4391f200007e34f08d6b673707936248835f3605ed35325a61a02f1621f262e4d329140c57e3301f354d16200033129254d57e1f21f20000582ef25a00008d7ee07e, 0x8d14f1a46b67370793624881f601516e20879473629336035f0dc2004940ad75c52d25f2b205e3f07c01e64be7ee2695ab6c41c01d447c50049f4db16002d4c52667817842670802715891f445f23a1622fa0c11f265461a36135363f5f7098, 0x6b673736236062b5f437d16200035f07e34f08d6b673716002d0797363600dc23d10a4db4584700ae10a00006d7840f95bb2690f900000b00a0f90f90004480f90f90002fc30630f5780f900036636707e34f0d065e65f04200d10e06d14b1a1, 0x6c41c01d449f16002d4c50f951e10a71101059c68d1621f336a0942dc45b5e50970800007035be1f30006bb36636707e34f08d6b673735f4f81d41c06c41a414f0797360ad05e04216209445b4584720eb26602f76b06f16200007907e34f08d, 0x1d80b90940001a100d01520049421a36636708d1a406d04210e14b3f05ab4f82691e61c20f900004206d01520000d4940ad75c52d25f2b205e10e14b1a13f00d065e65f36035f36636707e07908d34f6b614f1a473716e3622084881f60804f8, 0x36608036707e07908d34f6b614f1a473716e3624881f60f96c41d409400d00036636707e34f08d6b67370793624882081a414f35f3600ad7a405e04206d3f049f16002d4c511601059c21868d13654d1f36317d636a09454150045b2694db097, 0x1894b912720811600000b0f910a0000157a02b64f10f900000d7a10800420ad09305e1a24f81e632636636708d09a4be2691895ab09400000b0150800000541720150000d065e65f06d0421a100d10e14b0152004940ad75c52d2b225f21a35f, 0x23d00034978a06d04237810e5ab49850f0f35101d801059c68d09f34145608b21800070357f1d80000ac1a11c200000b1a11a10006ce3673666a81491614cd1a10000ac77f1620000ac37b12700025f1dc04200d7a110e08075e09a7a77ee269, 0x9268d2bd3f57224067eb01d6451a709100064920b6444fa1cd02d0f323d2663db6d50c401626723d0000583ba2670000580ac0160160000ac0582662660004b65aa7dd26600064920b6444fa1cd01023d1d85d037626a2bd50523d0007034cc, 0x4c31624b91c251b02d2181cd0917a745f7d14a03762ce6165f80920102c007101609100064064364920b6444fa1cd02d78a16208d5752e67b423d59213059c09126609100005809109100066002d08d18464059c79a6436496bf6416440913cb, 0x59d4940ad0934f87a47c052f1d523d09a7ee4b60910000ac7c223d00004200d7a110e08075e0d065e65f06d0940ef49476820a37810a75c75b1dc25f46c11664064308d7b96492e327b7e720b1277542c577b53064457578a3494fa5ae1c87b4, 0xac48c1091254f658c29229200000b2862920006ce3673666a876e13733472d73b72f5a428600004200d7a110e08075e06d1651b617f19a59d4940ad4f87a432652f36636708d09a7ee4b627100004200d7a110e08075e06d0911651b617f19a, 0xf01cf5ab00d00064920b6440920100a245a45721c7d16165af37630600064925f1dc51d23774b1272c820b6447a80d065e65f7a745f4af2d37d10920105af0c42fc1c90162fc0006496bf64164468d0920a24574657d10435af6163762fc000, 0x910000d065e65f06d04200d75e0807a110e0912710940ef49476820a37810a75c1dc25f46c11664064308d7b96492e327b7e720b1277542c51c37a874b5306445752c81c85ae77223c2927b42fc3062d35d05aa33f0f740c2663b402d4ad660, 0x64064364920b6445d05aa2924b92084eb15802d51013059c29200008d2e664064364920b6447b40d065e65f1d53497a874b51d23c2c823730633f4eb68d0f75102713c52920000582112710000ac1cb1160000ac63175e1cb0940000ac1dc37b, 0x5755302e62922181d53492d37a874b23c2c830621800064064364906d04237875c0ad75476808d6ca27b46c5754c32e67640481cc20b6447b410e4b95ae2082c87a81624fa51b02d2181cd2fc0920100c40163db2672180002ce2bd4aa2fc000, 0x1bf0155a42921a95ef75c1882fc0006a814915f1614a92920006406436492182004940ad21a1a23260804f821800064064364920b6447b408d04210e00d0d065e65f06d37875c2e31cc6db0ad7687546ca7641dc27b0912c50941161c846c7e7, 0x37a5f604c00002d29335f3600970c504c59c5893f52446fb54d02f2c367109240c2912702fb23a09833d0690c165404b33162e04b00003d0c50c500045445b0ae0ae0000ac10420049f1ab30e0000ac2fc30600000b6ce3673666a873f6c56c3, 0x7373844881f61c01d447c50030e4db16002d0ae04b62b5e563f0b936a2dc2fa0c10980c604d53604c0c413609240c54d2702455d604b0002932fa0c104d0985a65360c607e34f52d36043968d01a2bb3c12c723a1784a51f25f06545f75eb380, 0xd06d21816f20d1eb79f19108004b56d3471dc2145aa2087ee4b904b00004206d21800d16f1910803f01eb20d56b7946c479f09a6b610e0d065e65f20049463e0ad21a76b3351353ad1851e675b75c36035f3061d70dc07e07929320834f736, 0x1041902d27734f11aa0c50001c416f20d1eb4f049413563e0ae0b90000ac33a0ae00016555e09800000d06d04204b1651b617f19a59d04d4940ad4f832636636708d16f19104b00000b04c04d00004e05404c04c00017218f52d04c00004210e, 0x14d15802d0f313059c5895101f446f4700775960521361ec2493db3f50d668d0d60000923c13270d60d60004ce4c934f13600005209d09205200000b0c60c60006ce3673667a073452d73947e0c60000ac0c50c500000b0c50c50006ce367366, 0x1d7eb1a76450a00000583cb16000006d00d04b0427a13f00980b908d7c91c46406436490b22094940c62b229a0ae4f41e22ae0b41d76317987300ea35c5a035b0335d00b723b20b6447b40c55740d065e65f5ab4981267a813434978a4bc162, 0x2094940c57987c90337300b40d065e65f0c62b22ae0ae29a1d74f463123b1e20b70ea35c5d00d60a04eb14d2c94c80a000008d7c964064364979873035c5a035b20b6441267a829c78a1cd16266002d13059c79a0a016009268d3f52496fb136, 0xd00d00006a86bc6ce64f2364c11321490f515f1613f04b475776f28558c0d000000a2460a00007842f05db04b00006d04200d04b7a11c43f00980b964064308d6490b22090a020000d00004206d04b7a10981c400d3f00b964064364908d0b2, 0xd04a34f07e2f03673666377847f506d04257532e2651bd28d6420f50000427c07a55071a20d60007707572855750a00000a504209a00d04a34f07e7f536736606d79475276979623104b26b7680a05f52680d61c504b0000ac0d00d60007f1, 0x34f07e36736606d0421570f57307a17987c95740ae3f00a05070a00000a52680ae0ae0000a500d04a34f07e36736606d1570d60f50000a500d04a34f07e36736606d0427f504b5a520d7846372f05350800a00d60f52905075921a20d60000a5, 0x6461720006730c422125e12601d1721c563b0c16a13a839a6240a86466801260000c43f559c3cd42c18f6393f83b51c50000583ef18f0000c459c64817b3cd42c3a52761720002210c459c4122ac1fc4130863a86483cd7df1260000a500d04a, 0x1c531642d08118f43612600034d40e4282782ac0c444565742e3ef0876a642c69908127905d41141f0843b73a522022139e3f94041031011773be39d1790810000c459c3cd03242c1c518f22342d1c50000c459c63b6483a839a11b10063a412, 0x16a6ce3673665db56c7f12f029012c0d00d000000b75d12c73d5a512c0007a47945591f20007f55a55807846372f07707572855751ec0000c459c3cd6ec0810860c105c0a84371c50000c459c42d08118f4360810006730c459c12639c1726ec, 0x1ec16a1f216a00019a19b04a1f20000a51575a520d7846375350d06ca08077b7e71074982371c216a00005810710700016a6ce3673667d677a63175e79f1f20d05ef7525590d000016a6ce36736656c0d06c926f7697f55a753573c0d00000ac, 0x59c04a7d16d95a553551030b45f5ea0e710732116a16a00000b16a16a00044809c2131f056316a0000a510363b0c100d04a34f07e3673667d16d906d0427f515709a04b5a520d16a2840e76074c64b645f2830c818049a04b00009a7f50c459c, 0x6455ea2a132128356346e10718045f04d5104f904b0000a500d35a5e75e87b964364034e27640d0c459c04a34f07e3673667d16d906d04216a18a2d66455e930b28477d0f345f1075631f24f110a0483f017452631d16a0000a535a7b96430c4, 0x335743f00ae16a5071576407f71a504b0000a57a10b416a1eb0664c116a0000a56406432490f313816a0000ac13813800000b1381380007a01131384c11380000a500d04a6d922c0c459c4137d104204b6406437b935a2495e75e816a79a342, 0x1ec0000a57a164064335a2491385350f43436451ec0001576401701a55351740000a56731c517239c39763b0c46483a812639f0c13f559c00d04a34f07e36736606d0424370a801d02f42939602734e13e1394363c33d26fe1791033c904b7a1, 0x4d50cc0000ac11523100035a5e75e87b96436400c459c04a7d16d951045f1072186075ea28230b56341219b46e29e21a0003212835632180003433446452130000a500d04a34f07e36736606d0420b47a10335740ae3f01745071ec1eb0664c1, 0x2580460000a57e777b75e2371c22440007a45ef54d23a0000582ea0f40000ad5251a20d30000a577d3a86730c459c20b64404a7d16d937f0f445f1075d72181f26075f950f35928237a2996c40806c650049047b4814f22f97d60cc0d3217231, 0x67a3d03fc67339c1fb7011ec1ff41d25d43900d04a6d922c34f07e3673667d106d0420d66406437b935a2495e75e821321a5a577d26a4123165e00cc6455ea32121854910775e08077b45f15e0d30ef20a0f42eb48b23a55b0465d22440c04ed, 0x421261c563b6481720c139f3a839c04b05c06942922c0a86e967a3d04393fc1ff1fb41d7011ec0461576406437b935a1701a518a5e71745a55e851045f10721860728256310a1f20460000a50c43f563b39f6483a859c0c105c0691720a86e9, 0x4b0c170870c3f82780cc0d60006f905c3ed3a61980cc00002d3c91030c00000c459c3ea3de0464463ed6481ae3cd42b41104b0c13a470805c70c3f804600044647a44f43743634d04b0000a56730c43f559c00d04a34f07e3673667d16d906d, 0x3a80d60003ac0c44393f559c3ea3de6711ff0c06610d64111261c563b6486240d60000c459c08131642c18f27643740d34d1c50000c459c3ea3de0d612627408131642c18f27643740d34d0d600003266766a6691260000c459c3ea3de3ed648, 0x7b935a5ea1e52a05e73425f948e56b58030537a2b95101f245f1070fa5b00fa0000a500d04a34f07e36736606d0427a10335740ae3f016a1745071260000c43f559c3ea3de0d60281ae6991ff39a0c01390d60000c459c3ea0d66ec02763b648, 0xb00a08d1bf6c31aa73f6436406490052942902687c25045a448227b31b1ec00056b4f979a1c50000a52762ac00d04a6d96070fa2840fa0000a500d6073596991ae39a13902d3a80c459c04a34f07e36736620b6447d16d90420f5640643, 0xc459c03202804a34f07e36736620b6447d16d906d0422ac27641343631634e4370fa3212ee59d5631802b90e75e945f2a151056b1c533f79a0486c62181350fa00000b57813573d13500000b00513508d4f75781a21bb5a41350000ac1ec218, 0x41164804b3a404b0000a500d04a0c43f56d90d622c04659c3ea3de0281ae6991f83ed39a0c103217213902d1260f56406432490fa41231641340927839d39843734e6f139739c01f0fa0000a500d0f535a5e75e87b96436406991ae39a13902d, 0x3f501d1f867108100004b0c443959c3ea3de31608163b6480c13a812603903900004e09c0390390000a50d60c459c3ea3de03231663b6481724133a80aa10202739d39870c05a39739c01f1260006ec0810810000c44390d659c3ea3de3ed, 0x7234122771260000a500d04a34f07e36736606d04204b1570f51eb7a15740ae5073f00fa00064064324904b0003ac0460c459c3ea3de0d60fa04b0390817df66541263b6486612ac2760c13a80aa02d41302701870c39d0390000ac058018018, 0x77b54f61c5f648634b35e0e261d6213680f50000a500d0f535a5e75e87b96436400c459c2ac41313902d04a34f07e36736620b6447d106d0423212ee59d5631800e845f5105d733f79a34250f6450486c629f13521821a0000c459c069439081, 0x41d39c0f50f50000a563b0aa00d04a34f07e36736606d0420f50b47a10335740ae3f04c117453550706613135a64529f0f50000a563b0c100d04a34f07e36736620b6447d10420f564035a5e75e821a6075ea1e53593237eb3425f954937a75e, 0x64004a7d16075ea1e535934229e5f954958037a75e2605f648653d05605600004a32132360721a0000a50c459c0393ea3cd64863b3a80690aa12613902d3d03f50fa3ed1720c100d04a6d922c4290463de4122ac41301839d2230213fc70d25d, 0x6a33fc39d25d1fd70c02139c41d70121a0562812452465805631a510746e45f18025804d2700f50005804f91a52700000ac0587dd2580000a500d04a34f07e36736606d0427a10335740ae3f017450724600064029e29f6452450000a563b35a, 0x2700560003ac0c459c0693cd63b0aa66541366110202d39d3d04201260000a50c43f559c0390690fa3ea3cd6483ed17263b0aa3a80c100d04a6d922c4290463de0a035a5e75e87b964034f07e36736620b6447d104212613902d3d00f51f86a1, 0x217210390000a50c43f559c0390690fa3ea3cd6483ed17263b3a80c100d04a6d922c4290463de0a035a7b964034f07e36736620b6447d10426a10812746246a33fc02d39d25d70c02139c7010562452812465805631a510746e45f18025804d, 0x42d3c366121f6653f70f500068d59c71d0c13cf05605d05600059c01a68d71d3cf6fc18f3ce05600039943413d10140e0460000a50c459c3ea3de00d0a035a5e75e83f50460393cd06942963b6480c13a83ed0f53161260816246a305639d21a, 0x27605b3dc39c1792460000a542c3f70342460000580340340004480340340000584052450003de3ed47a44f42d3c342c3f721f10100000f13b41c00f0000ac00f00f0003ac3de68d59c71d01a69504627a41f0c13ea0327df3ed42b47a44f056, 0x2460000f53de59c01a27a41f68d3c10fd10142b3c62451010003de59c01a27a69568d71d3990f53c100f04641f0c11012454042463f839d05d10100068d71d0c101a24642d18f27842c3f73dd00917939724600000969c009000316086246398, 0x3968d71d01a27a6950c139969941f0460f51011f94043f617705600f24618f3ed47a44f42d42c3c203400f00068d71d0c124601a18f42d31608642c39827605b3dc39c17918f00001a27a68d18f27842c3c23e500917939718f0003c339d05d, 0x5a77484570a209268d26040c6570145c141b3762385e97e139137d01400064035a5ea3092d53445a518f00009241a2741010000ac59c0c41791af1db39c41a67b01c43e0f50007030140460007033a10390003ea68e0340000a53de0c459c3ea, 0x2800324142700000ac35a5e75e804a7d16d96ce3673666bf6416447b401202e01059c68d2600c46bb41b2387e35c173c0551a94577432460000ac6ce3673666bf6416447b46436401bd2c528d2b204a48235a6d97d10dd77a5e76ca5155e874b, 0x6996075e941f5f028128326441342b31603242c4143a719530c51950f3801ca5f72460006577ea0c404a0dd35a5e75e87d13f54062706071e528563b64847b0a20555a72700003cd6ec2b93234372850007ea0c46d93214392642b841f4113cd, 0x7b811300000b0e50e50006a816115f11313217525121b1f573f6c50e504a34f07e1bf2920e500075955e49f10411f0e55630e500035a5e75e804a6d96436ce3673666bf6416440a30dd6c85157a874b2466577ea0c427068d65501a2630c12bb, 0x6406550c16990e12852915aa50f15418d1a561650656b2980e100002e7d16d97b96436401112f34546221cf5062802841df41440430c6452f41d041151a1e02910006432707e35aa6162f32850006435e92d82700005db4f619f11f0000af482, 0x6436400a302e0e109240c2d30552805aa4572f31b75060e10000ac3a002e4826ce36736637b4ee04a7d16d96bf6416440a30c419b4570550e13f540622c1df6ec7056710e10000ac3cd0c402e1844826ce36736637b11304a6bf6416447b4643, 0x51d1662917eb3761c96456165073613192972a159129100008d18400520a6d959c1230c434f6436404ce55415a0fc7678004d62851a131875e60e53431d29100041b4003ff41a1fd2850000ac1846ce3673664ee11304a7d16d96bf6416447b4, 0x2073d74bb10b20a1844742916607e53548006d806a23c5536d74765410b50b32475585434ce24d7eb64529100019a4826436406491f126f08d2074bb0057c93d71c36c61132906c904a6d959c1230c401035a5e75e834f0af6bf6416447b4180, 0x1131f17725a773c1bd2d305511f1092072914bb52b1843762934a94874eb1584aa4ce18016637b29100000b2922930000056436406491c36c619a4821f111329026f6c959c6bb0c401068d0af6ac42165e65f04a6d334f6d96bf64164408d7c9, 0x7d10a30143673666bf6416442464b31a953430d7437517800e57a45ef0be56c1134ee11f2074ba0e16570102910554570e100019a04a6d959c0c44820af6ac42165e65f01068d69312319e3df01234f6436406496bf6416447b400508d56c26f, 0x6bf6416447b464364004a4826d934f7d677a63175e0e16ca5701b719b0dd26f1130f637b1f10924b35ae1662d31a95345aa7807a45ef0be11f2074ba18424602e40c2f36165063760fc4ce0e10006572912460000ac48275e6ce63177a7d604a, 0x64164424629124600067e6826836856876883b22d340c5d033f2910005db4c302e6ce3673666ca27b7644b36c86bf64164456c6c926f5ae09167e6826836856876883b22d340c5aa5d00c42f31a56165905ab2982460000ac0a30146ce367366, 0x48268202e19a7646834cf68556c68726f6885ae40a2d37dd5aa2460000ac0a30146ce3673666bf6416447b46436400e119a2e375c7642c24b310b4cf09467e6826836856861765157a874b5ae2460e100024671e2460006ce3673667644b36bf, 0x7a874b1c310d2f076c4982500e14577d104a2e35ab27b5677570140000a20555a70e10000ac6ce3673660a30140e172c72e75a76772a0e375f1092467d677a63138d20756c0be10b14c4875303d71844a90140000ac6406bf6416440a367e71e, 0x2e375c7cd73e0ba2500e07bb5a458c2b233f7dc40a1110e10006ce3673667580d00d000000b6ce3673661c36c56a872f76e6355250d00000ac6ce3673666bf6416440a30140d067e71e6826836856866871766883b240c1f27636ca6c851550f, 0x10d0006b86282460006ce36736673e0e315750f10d00000b6ce3673666c56a828a2a20b60e10e30006c31bf5040e100071e67e6826836856876883b240c02e0d00e14820d00000ac0d06436406ce7683673660a33d71c36c674b1f26bf641644, 0x27b75b24664064326b11129156a72c72e40a75f01400073e0e340a2910006ce3673666bf6416443f133f7dc26b00076878433533e58c2460000ac7456ce7683673666bf64164404a4827d16b678433e10d7f526b74075f7b67677692465dd31c, 0x25f27b75b5664e802e71e7d677a6311dc09120775651d28d7c15300910006ce26875b2c272c0e04f110d0000ac6ce3673666bf6416440a301476874578167e71e68202e6836856866871766883b240c1f20d049f77f0f67514f210d2e375c25f]
private def c_0_6 : List Nat := [0x920d00000ac6ce3673666bf6416447b464364075c2e319a0147540a309177617602e4e82467bf7c02680ec2904f30945000d00910006c47987e64f150f2507dd49824600071e3077d677a4f31760000ac6ce3673666bf6416447b4643115754, 0x6ce36736601475419a2e375c10d1156400910d025f17672c72e75a72a0e050f75f4f87e65aa1861c318a49f68848768738d68567e68368209100056a5dd73e0e35aa50f18a1a509217600010d6ce7763d92c256a5dd1862b20e35255aa18a1a5, 0x49f29324f48738d0d00000ac77a6ce3673667c02680947c274b0940000ac6ce3673662900ec2687c06317c309458c73c73a6067484e55a01090940006ce3673660147540a319a2e375c10d7bf0912f07552cd33529676b33e7910910000ac0a3, 0x4f36ce3673666bf6416440d072e7487dc56a17626b49f33f6c97bb50f1c909258d26029600000b24626b0006a86c36c549f2460006ce6317d63673660d026f28d58c7c30d00000ac6ce36736675f7bf20777a7817d653126518458c6c93d756a, 0x59c3020c42c20d055472e24756a55973e2501304c145418a0d00000ac6ce36736611575475a74b7ba56a4bb6c97c12c20000ac6ce3673667547bf10904a34f1157936404827d677a21720729675a74b7ba56a4bb6c97c12960000ac77a7d6781, 0x3660141157540a379648278177a63175e2170947d67bf0d01092070dd2c232c1bd28d24f4dd53156a7437486066c94350940000ac04a7d134f6ce3673661157546bf6416447bf1092966376406437b97b44824e87d677a63175e21720702e010, 0x6bb41b6162387e32960000ac2076ce36736675456a2506bf6416447b464364021775e6311151764e802e01059c30229115a1304ce55924717600000b24f24f0006a873b1377d02b65a453420a24f00000b7537547bc0d00000ac09104a6ce367, 0x2e3024ce1584d64af18a2c30005aa52518a2b60000ac0a30947676ce36736601475456a0e319f0d06bf6416447b464364077a7817d612509104a34f4f31762966574e87ea50f5dd1a517600035a5e75e804a6d901202e01059c68d2600c4319, 0x7d678177a6312177d34bb6067c52680d06372bc2160d00000ac75e6ce3673660147540a30947677ba12519f09104a11556a0d073e2500e324f2073f01760dd4dd4872c30d00000ac6bf6416447b464364021734f11519b0dd0927561662b64e8, 0x7d16ce3673661157546bf64164467e09971e4827db68202e2cd63776b68368568668725b68868d3b240c0c45d507c2194610d00000916ce3673660147540a30947670d04826377695dd0940000ac6ce3673660147540a30947677ba12519f115, 0x6de5782986dc3df4541b72190000ac6067676ce3673666bf6416447b464004a7d16d91157545bb5a55aa1bd0dd4f32966577ea0c41a51d345607c6165d52b02160000ac6ce3673662171152cd63779619f1257d34bb6062bc2161760000ac04a, 0x42f07c7e34564614641d30671cf18a5063cd1df2802843f53b92d869964537f25b62242b0680680002c115462225b0000ac1256ce3673666bf6416447b47b96436400be1a27a47d134f6d96da02e01059c18a31f3195251d36166dd0e31ec7c1, 0x5bd1cf1a50d156b06707c61659a1543f51df1ee4810670004614640675061df26c3f50670000ac6406ce3673667546570680926d518a5251351d31ec0680000ac6576ce3673661154bb2654f66bf6416447b464364004a7d16d97540c41f24f3, 0x5542a17eb6451350000ac6ce3673666bf6416440a30140910947a45ef0d07d678177a1767b47b964364021775e6311a204a7d16d911575419f7671257d34bb6062654f62162196570681bd2d31a930d0927430e52930c41f231c4575254f13d7, 0x29338d1bd1e86c957878117664364075e6311a204a34f6d96da6bf64164406802e4d85200100c431f18a26a41b1356dc1d36de6dd06800002e0106dc0f30450bb57a4680b31d30004724740bb0bb0007b96436407d134f6d94544d11b72473df, 0x34f6d91157545312651841e858c6c93d77cf29372c38d1bd0685a55aa0dd4f345613502e7ea07c0c46165d52b006800059c07a0c41305544d12471350000ac6ce0a30140910947a43673665ef0d00be06775f77a2175311847547d626558c3d7, 0x2e01068d37f1122d55c20680000ac0a30140916ce0947a43673665ef0d07d678177a7d42170670685310e91091844f60670000ac6ce3673660947a45ef06775f6bf6416440a30140910d07d678177a1767b464364021775e6310be1a204a7d1, 0x6447b42170be2151157d47a43ab4bb2651844f64e801202e59c6bb0c46403020103a96067b975e6315ef1a275458c1e85546c93d720e0aa7cf2934d172c38d1301bd53518a06864507c02f4290f32bf47504504760f0470003032f261e07c000, 0x13540467f1f84101350001f93b541e41f3f527a13500001967701011242c3dc2770190000104260c470e6990681fa67f1f93b541e41f3f527a1120000104260c431570e41342d69927827941e0680000ac7d678177a1766436ce3673666bf641, 0x2d11e21900065742b4114466a60591ec3c10fd06842c4122772160006e80104260c467631570e06842d69906e42b3f63f72210680003b641142b0191121ec0000104260c470e69911242c1353db4122771d31120001952763e641e1ae1d3000, 0x42b41165721632370240e41d2190c16a66a56ef4373f568b0cc42e6464146f61ff3c40cc00042b65721670241105921942e2bf41403c47a43721900004e09c03c03c0000fd3c11f91f84042bf00005965708731542c06e2773f34122220fd39e, 0x1400041142b2830cc0124470c46e56bb09244627441a1004304530850383a62774193dc1af03800009227441b41a69d0122e20380833153dd3a33f440305c1006503974191af1000001643980920591983a82741002794193a541a440100000, 0x3673666bf6416440a301411509104a6d934f6d30947a45ef0be0d07d678177a2171766406437b435a5e75e87d42150673ab4bb2651844f64e802e01059c30268d0473196167e37e464537f30962243235e69819361c3ee37a1b75f94f331a038, 0x2e375c06710d7bf1092074cd1a174849855315a1300f375a4ce59220e73e2c653504700000b6ce3673666a873f6c56c31bf0152462924787417444f30670006406431cf7b904a5e96d97d12841b746e4540f30470002f948c4b90380000ac6ce, 0x22719f12531952474549f4571334c84cd7a82264c25601500940006ce19a2e375c10d7bf0910000ac6ce3673666376bf6416446457eb1e76436401157540140a365701059c71e30901268d0c46bb2174327132d519367b3ee2741cf41b04719a, 0x4af2651840ec4f40d00000ac19b09240c72068d68e7d16ce3673666bf6416446377b464302e3046165f81117b91151253193f540621144343145f19d1662263de4ce0280fc0cc0000ac6ce3673666bf6416447b46165f864037f7b94547e61d0, 0x3673666bf6416446377b46436401157540140a364537f1e77eb04702e4e830411164e30509104a48235a5e97d121737a61c35e0940cc2276c41d57857e66340d07e71e216b4f42680ec1e81e65a01cb6060470000ac6ce3673661157541a1532, 0x9219b0d00000ac6ce3673666bf6416447b46165f87b90cc3f568d0921f24547e64164571330a25600cc0007b964321122645f0cc0000ac6ce3673662177542276c41d57857e66340d07e71e216b4f42680ec1e81e65a01cb6060940000ac6ce, 0x19b0dd09240c68d3f521145f1660ec6c46344af0cc0006ce3673666bf6416447b46167e26404f62651134bb7a873a50d4d60fc2ce4ce0ec00004a6ce3673666bf6416447b46165f86436407e61cf4f62651134bb7a873a28d50d4eb27c18a4f3, 0x1d56bf6416447b464364075461636131939155330366c75a5ef02f40f5557ba1ff5480d00000ac6ce3673666bf6416446377b47b96431157540140a36574e83041110915f861604a4827d121709419f1253190cc1a14cd7427454870d04541b7, 0x6376403073020477b47b96437540a36c41d57857e66340d019a2e375c09110d4985322f107c4f86062ae02f2c65b20f347808b46e07c0006bf6416446377b464364004a35a6d934f6d35e75e80d07e337d7e435361e0d000004a6d963735a785, 0x3196167e47e307c0000ac6ce3673662171157542271094cd74274855374b5ef2c22687c20ec0000ac6ce36736611575419a2e375c09110d1094cd7427482c25530d00000ac0146ce3673660cc02e71e2171151a101259c6bb01068d6bf641644, 0x4a35a6d934f6d35e75e80d07856344f47c05683196167e47e30470000ac16b2076ce3673664167d422748c1254c24a97a80d00006ce3673660cc02e71e21763764030259c0476bf6416447b46430140a307c0d004a35a6d934f6d35e75e80ec, 0x36736620b6447d107c4624b905507c0000a500d04a34f07e0140383673661270a064006d2081104b75700807540470ad2b61a207c0000ac0146ce3673666bf6416440a37541156376406437b40470cc02e59c71e30230721707c2071e216b091, 0x1407c1664f16c46c60cc0480ad7a45ef0d010007f6ca1132171505371130000ac2177986ce1091257542cd2271500000ac10d1130006a84f35157411154a910d0004714572f910000048c0554710d000000b1bf0cc0000a500d04a34f07e014, 0x1500003ac0a534e68d71703959c00d0a035a5e75e804a34f07e7d16d906d0421231130b47a10330a32032ee4605ea0753445d41130003ac0a559c00d04a6d968d03912319367b0a035a5e75e834f07e36736620b6447d106d04218f2ec2b8283, 0xb60e118f0000a519367b04a34f07e0752ec2b81760c607500056359d2622646071760000a568d71735a5e704a34f07e7d16d960718f2840b40335740c64ef18007546f0750003ac68d03959c35a5e75e864304a34f07e1300f37f758018f283, 0x3666bf6416446a87d10f919018f4f173d2a20b61bb3f01a174b5851ad4f347107f0b60004f16ce3673666bf6416446a84f25007541ad7e65251a15656403071a10006a86bc0b62a25004f274f76a6371a10006ce3673666a81aa6c556328a2a2, 0x5ae1500000a53ac09219367b68d03904a34f07e6d90b61765c30e70b45740f71a649811300003d3b11010000a509219367b00d0a035a5e75e804a06d04234e1011131500751662011de0b60750000ac0b60b600000b0b60b600034f07e6ce367, 0x4a34f07e36736620b6447b47b96436407d16d906d04216620122e5e96077e32d62b86161131233190a35aa20e3070471506c82c518f1305355d023c5ef11300040a4542441a653518f0000ac15015000000a6bf6416441ad7475154577a8055, 0x59c00d04a6d968d0391230590c105a39c6980a035a64364034f07e36736620b6447d106d0421300f315d7f756b6455ea3072d62ec2b80140471271592c50555d04b95ef2c81590004624851591590003ac0a509268d03959c00d0a035a5e75e8, 0xa53ac31671668d03959c05900d0a035a5e75e87b964004a34f07e36736620b6447d16d906d12332215907117024720e4540dd07c2ee5ea1e52d54864d60552084b918f0000a500d0a035a04a6d906d0a307c5aa2842d65e907c0003ac0a5, 0xa500d04a34f07e36736620b6440a07b435a6406d906d0426075ea1e53593097eb2d515d5f937a61c5f635e6223531901a11cb34055163124775e54121900006d0425a55d00b405e4eb1cb00034f2b52b360f1a10000a55c352d34075e551190, 0x35a5e75e864004a34f07e0c61762ee6075ea1e53592d55f919037a5f61130003ac0a509268d0460397173167162763dc0590c105a6984190f539822319367b59c00d04a34f07e06d04207510125d1fd39c41a11318f2192ec2b81760c6075000, 0x1362ec01407c0383073090476452d64d620823736551d4fa07c0000a512735a64020b64404a34f07e5ea1e53097eb2d55f94d637a0b420823718f61c5f65a536551d35e32834019016b1365572172da1360000ac2931900000ac78018f0000a5, 0x6bf6416446c41d57857e66341734f56c926f2900f64c27ac7ab74348776c5685ae4af7b42e37dd04a2960dd6ca1130003ac0a534e3167161936e367b68d03959c00d0a035a5e75e864004a34f07e36736620b6446d906d042113123322127159, 0x50654329d2800ce48d0ce00003d0ce0ce0003a07b964004a7d134f6d94544574f11c90555760921dd2800c43c170541f2810fd5ea1e54a51d015100016b6ce3673667841367d46c61c37580ba7707c050713600000a1511360000ac6ce367366, 0x3546d802e0000ac6ce3673666bf6416447b47b96436402e304a7d16d91257670a30140472071e216b1134167e74c84a97a86c61c34c248c73c1bd7d47683074f43d75a402e1e611130d1511b719b09240c68d2d305554146a2113f531931f616, 0x14c0f67514f57a86c602e7d40ba48c5a75ae0dd4574f10a22967ea65702e0000ac6ce3673661c36c67a82e304a6d37d134f6d97676bf6416447683074f402e2681e61111a946b4af4d173c6061c91702115375b77a468d04f3f50c431955c6d7, 0x4f0000476ce3673662071e216b02e1f17824f502e0000ac16b1e22070470146ce3673660a311313602e2277687d451e7a874b7ac56702e0000ac2e304a7d16ce3673660a30140472071e216b1134161251337e76bf6416446406437b97b40ce, 0x41b7eb2a16450ce0000056346c408d18419a35a5e75e804a34f7c00ba65701259c6bb0c46436406496bf6416447e616650729b58d28580031831d60e0ce0000a500d0a035a5e75e804a34f07e36736606d0424d62372441c223b53405e31d4ec, 0x6bb0c401068d6436406496bf6416446607e54aa6d806a7eb2426d74634766454000b324d54306a00019a04a6d959c0c465701068d4820af6ac42165e65f6931230056346c419e3df7c00ba0126bb6436406496bf6416447e61805074b929b0ce, 0x2434ba1d756c2c834951726523706a4dd02e00008d7c964364064973a00528d7c00ba59c01019a04a0af4826d934f6d36ac74a74e2074214bc4cd65e18477b23b65f4a96c46344f810b4bf72a53431f0ce66006a4aa5412ce06a00065701259c, 0x2e1765c37a15740ae1a63f050702e0003ac0a500d04a34f07e36736620b6440a07b47e36165e900f09268d0393de04602f1036df59c6436406d906d0421233190140a35aa30702e0472c504f1301485d005e7a45ef23c5535db53523b1f1782, 0x6223531a11cb1a632a34045446e12329928855158d63175e5ef53402e0003ac0a500f09268d0340463de01d02f4460391036df07540025d2857173167162763dc41922319367b00d0a035a5e75e864304a34f07e06d04207c22e2035e92a12d6, 0x464460393de02f1036df1936e367b69801d59c00d0a035a5e75e804a34f07e36736620b6447b47b96436407d16d906d0427172233167162764193dc07540028525d34e3c702e1802b86075ea1e535922e2843097eb2d515d5f937a61c5f635e, 0xa504a34f07e2ec3241760b60c616707c0000a53ac34e71609219367b00d0a035a5e75e87b964364004a34f07e06d0425e96072a15f02ec3241765c40b47a15740ae7f70743f05070f74691700750002ba2b960704f0003ac0a500f03409268d, 0x6447b47b96407d16d906d04202e05c6052782e139871631611b3c222125d10140002234e41904f07535928407c5ea1e53097eb2a05f948d37a61c5f635e6223536212ab0e20af19c46e4717e602e00071604a5c407417657b20125552d0af000, 0x2f90ce0002082374dd49f7a80af00045446e0f307c00070344a07500000f09268d0340464290590c102e3c339d05c02e0000a53ac00f03409268d0393de04602f1036df19367b69844601d59c0590c100d0a035a5e75e804a34f07e36736620b, 0x4a7d134f6d90b42082371762ec5ea1e55f97eb37a61c0e24df35e46d62205335361e11300035961c5f635e0e26226213530e200064004a34f07e0332d51765ea2ec0d200039720b64419c12307c7e618a0d01000af4d94d60f348d0d24e0501, 0x7d16d906d0423592840ce0d25c30f71131455ea1e55f93097eb37a61c5f635e32834062235362125c5571e22077e716b2331384c109413600478274b2275db76809400020b6441904f56c41cd2994f91360001134d611300035920b6447b435a, 0x67b35a5e75e87b964004a7d10ce19c0d21761380d200020b6444547e618a4d62080af4570550ce0003ac0a509269816419367b6e91af3973c205959c71622113e1011fb68d0390c100d0a035a5e75e804a34f07e36736620b6447b47b9643640, 0x67b42902e6aa1640756e91027173dd3c271613e04f2211011fb4190945e96077e32a124b1452ec6160d21307f756b17630704719c0143192c51501132d31735ae5172cf02e0000a500d04a34f07e36736606d0425355d023c5ef1130000a5193, 0x42209400004615e3996bb2583f556b1ff34341c07500009268d4434294463962d63fd7162210340003ac0a500f09268d3de00d0a035a5e75e804a34f07e36736620b6447b46436407d16d906d04205903459c03904601d02f4461036df193698, 0x5e75e87b96436407d16d925d0756455e90d20463233253ea40c6d53ff40218a1f846e41d2821010003ac09268d44302f4460390f70f330956b0d20003de1fb09268d03404640c6d507502d3c53d41ff0946bb39970615c6f43d12d6075000439, 0x6d959c3f54393ea40c4436d51ff02818a06970922c0aa09402d2584f96c40800af4b715000004a34f07e03309268d3de35a5e75e87b96436407d16d96455e90d20463233253ea6d53f518a1ff46e41d28213600004a34f07e03309268d3de35a, 0x3a904671201d4290d26526455ea3242d660571671731613600004a34f07e03309268d35a6436401011361501510464293962d63fa10100009268d4436d540b6bb56b39951015c3d43d17062d66f41510000a509220b6442d334f07e03368d3de, 0x4363ed3a844268415900059c0697093fc6a115000009268d3de7b964004a7d16d910113659c3ea40c6d518a46e28054b0697093fc6a110100004a34f07e03335a6436406d91364431513255e913600004a34f07e03309268d35a5e75e8643640, 0x5e915c0000a504a34f07e03309268d3de64059c3f53ea40c4436d518a1591ff54b0697091660aa09402d2584f96c40806c60cc4b719015900059c40c3ea09268d4393f53de35a5e75e864004a15054b1f80c00fc3d415b0fd6455ea2d61b8324, 0x20515900044309268d6436401516bb64539913f02d3d415b15100009268d64364004a0467120d22ec5ea10100004a34f07e03309268d35a64364010115913615c0464293960d26450342d63fa03400004a34f07e03335a6436406d9443151325, 0x7522120f3a61364006523cc3fd5d822c13e02254939d08024417947749c0d70340000927d13ea6d57ea18a18046e1670000a564009220b6442d304a34f07e03368d35a6d903459d1011513f515952d75e4b952f15c0340000ac74815c000058, 0x68d04a6d959c03904610112302f5630e70750003ac0a504a34f07e03309268d3de35a5e75e87b96436407d16d903416771159c3a90390467120f710101d02f4290d20f31036455ea56b6df2d65f018a18071607c31610f2387173c260505c278, 0xd0a035a5e75e87b964004a34f07e3673666d906d0420330340753ea40c4436d51511677c618a3f54392581074f956b56d59d6c40806c60cc21328019041c54b0d72ac06957841d17704819c3e50340000a506d0421e62681d70d70003ac092, 0x691462491245355ea1311010000a500d04a6d90a07c610725840c09268d64364034f07e36736606d0427ea2805aa0b47307a17987c90ae4c03f01d763120a29a4f41e22650ea35c5d01303f554b06922c2495390750000a502e00f09268d3de, 0x427c62581070751365aa5a556d56318013029d10a54b1010750000a53de00f02e03407500d04a6d90a07c610764064315a40c3ea09268d34f07e36736606d0427a13f012a1802091233f510154b1f81ff0c013600004a6d91234393f5643640, 0x53544210a11d1b83ed10100056335a5e75e86403f543910102d3d409415b1f85ea0693244372e14363d113c1010004396436402585a556d21329d41c54b29f0691466451311010000a500f40c3ea03402e09268d3de0a064364000d04a6d906d, 0x3fe21f12f0000c13a966a66866605968d66266117802d3fd13f1f81773993e50263d83f302600004e0540260260000ac01101100009c0110110000a544340c3ea09268d3de64304a6d95631016bb3253995e960713f12f3c53d45a570627113d, 0x5942642e69911447a4110fd4141760004461516bb43643768b1510004460a613c3971b01b13ed1510003ac44340c09268d3de35a5e75e86406bb0c139913f02d3d415b7065ea6f413d1640114423d12ee2763ed42b43f02671012f1360003ff, 0x57b39006b00054c63062f2531cb0000586f01c90001f81ff0c01a900009268d43944335a5e75e864002d3d415b5ea19c34d6ed13e43668b3d21a600009268d4422ee15117619c0000c144643768b43617643913c43f0a73973ed1b01760000c1, 0x2e00f09268d13643944304206d0341a62585a521340c3f564064315a1a941c3ea54b1501fb0692492ac70944104a6d91595e75e87b91316455ea15e5f019c39932413e0a83981b31c93ed31670a29f3ad39c20a0f42eb48b62c54206b0451cb, 0x35a5e75e864364004a6d91f822c24954b5354317091502137010c16a10aa1fb4417211315ea5475f032431054c1360000a500f40c3ea03402e09268d3de0a064364000d06d0421011363f51a615a1a954b06906b1461010000a53de00d0a035a, 0x36736606d0421017a13f012a6bb39913f02d3d40f015b7f764540b1010000a544340c09268d35a5e75e864364004a34f07e3f543913606954b29d1a97f70fc2133d41a643615b12a2e15ea18043732420912a0000a509268d4393f57a144340c, 0x1017ea2800113f554b06970922c2491360aa09406b02d26606b0003ac44340c09268d3de6bb0c139913f02d3d47066f413d1640114423d111d2763ed42b71043f02612f0110000a500f44340c3ea03402e09268d3de0a064364000d04a34f07e, 0x3fb71722312a0000a500d04a34f07e3673665ef7a471259c0a06406d906d04221e20e3f63fd53522c75e77b23a32023c31f31931a61210100006d0425925d02680750000a503402e00f09268d3de0a064364000d04a6d906d0423ea40c443075, 0xa504a34f07e7d10c652d56375e1081e553d4860550d20007123fd12a2e17163fa22106b0000a53ac02e00f09268d0a064364000d04a34f07e04203406b0390467120f702f4290f37f756b0d25ea0751014003963fd12a2e17163fa221034000, 0x6b39640065265144922c24907145f0e70d218012a0b67171083166075ea1e55f97167eb30937a27661c41935e34413662258075e0807a13532a148646f6215e10d40b600064064335a5ea2493445491360000a504a1802b90b660710812a000, 0x35a5e75e87b404a7d134f6d96075ea1e55f93237eb37a0e248675e77a52d47b1800e20001a90fc1080000580ac0170170004480170170003ac0a509268d3de35a5e75e87b47b964364004a7d134f6d971159c3a903904671201d02f4291036df, 0xe80000a534f07e2812ee5630c62091800e80000a509268d0b60114393f544340c3ea3de7b964364004a7d16d934d6eb70a3c66ed01710854b41c0697091502ac1fb17722c2493e539c45f1b31073e70e21240e80d25631671380170000a50c1, 0xa602167a2ac1073971b13e70e86075ea1e55f93592827eb29e37a7f761c5f656d35e3056225723b43531f10ab0ea2a91366211107813934d50e80000a500d04a34f07e36736626f12a29004279e5927727a411f1360000ac7ac12a0001240e8, 0x4410e854b2e11f81ff1086ba6e13d10170000a500d0a035a02e00f09268d04206d04a34f07e36736620b6440340b60114394430174423164412134373f540c3ea3de5e75e87b47b96436407d16d90697096fd1f80aa17722c2490c167541d45f, 0x7e36736620b64406d0423de00f09268d02e0340b640c4430113f543901743154b1083d40e834d13e4363d22e10170001761510e80000a502e00f09268d04206d00d04a34f07e36736620b6440a00340b60114393f544340c3de017442437316, 0x69f0206ff6fb39e1362203fb3f22e117600022e22f6071360000a500d00d0000c409266a34e44103444369f0200b66ff6fb3993d81973fb0340003ac0b60b60000587f20b60001b26bb0173993e213f11a72467a0340000a50a000d04a34f, 0x3fb3f22e119c0000a06433d41303c635934e0c444140c09200d35a5e75e804a7d16d90037b964006d0426bb34513f0c16453993d339e0a91b41362301683a63fb2e12782b93fa5c42202214244173e43a529e2800fc7da6ee0740ce56310719c, 0xce3fb2b919c0007290a934e0c444109239813e3d419c1a60174430721956bb13f3f239e17a19c00069f6ff6fb02031539939e3e90252203fa1a600005404e02502500034e0c444100d0a035a5e75e83c63d419c44369f6ff6fb02039e136220, 0x1b43a640c04a6d964006d04219c3232303fb2e12b93f25c322117a6d54245803e428019c0000347290a939813e3d43c634e0c444109200d0a035a5e75e804a7d16d90037b964364006d19c3251224431306ff6fb69f02031539939e3e9136168, 0x13e3d43c63a634e0c444140c00d0a035a5e75e804a6d96436400421760174431b46bb13d39e19c5e960740b32422d6ba3fe42417a3e428029d58019c00000d0a035a5e75e80347290a939813e3c60c434e4413d41764436bb13d39e136017072, 0x34e0c444140c00d0a035a5e75e804a7d16d97b964364004222117a4243e43a528029d7da1a635932358358007413040b56364510724c45f1a60000a06430c440c64029d00d04a6d928035a5e75e80425e960740b3245801a60000347290a9398, 0x1cb0000a805a3a63983973a50fe1a60004297094520c10a819c00034e0c409240c44166a7290a90343a639813e3c63d419c1a644369f0206ff39939e3b822003400013e3c67290c409266a34e44140c6bb13d3993d339e3b82201a61a60001b4, 0x2582091a718a57c38f25654507400035a5e75e804a7d16d97b964334e5e96075f03245835800741a756320910751045f2110000a57d14f946e04d18020900004a6d934e1592306075f03245835630742050002781ff3fb20300064324c24d645, 0x65303400003472601734e43619c1952e17273f500d0a035a5e75e804a7d16d97b964364006d0421b21a60c16990a909240c4413a639866a13e13d3c639e3b825d2211cb42441c3a528029d0fc2037da6ee20521135932358358007456310745f, 0x1ac21130103f00572b72e00775a21421921f5374b932f4254d62260000a577b21f0000a575e2190000a52142140000a51c41c40000010741cb2052110000a52052050000ac7792050000a52001cb0000a51dc07400003472601719c07444340f, 0x60b28500021130103f0050011ac25f1c422624909a25320823725626649f2530000a551d2660000a536525600000125f1ac21130103f0052144d621921f7ee32f53c25300021130103f00500117f19a55e2332192490000a57b523300000125f, 0x46f16a0000a51eb2a00001a05801a475229346e4fc6c60c30704704f02960ab07b4610700000a51f129600072e75a0502933170500000a578e2930003ac0160160006ce07e34f0447380066cf5ec5eb3863822855ed28a0006ce079375358353, 0x38836d6322ab0000656d12a900037935d4932a20006ce07e34f0065eb5fa37929800030120b6443706ce0447380050010b02822855f86b405032416a16a0005e53f520b64403f0705c52982692a07700f317f16a10e45f0c347048f6c60d1, 0x30120b6446ce07e34f2a263636c5f75fc3736ae6b16ad2a200030120b64437000837136d64e2a20000066ce07e34f5ed30120b64407973604473800837536a5fc2aa37d36f0df60b63628f3712986d05f05f92a263c2a94936093872ab298, 0x2195502ab00072c72e00c00775a32d5d526f58e27c0502931f44f12a90006ce07e34f0060440652a960a6d05eb35d62736335e5e662c3570650000066ce07e34f5ed30120b2a26092a96d05eb3795f72ab3802a20005f66b25fc5ff6b06ae2ab, 0x445eb5835fa3822b660c6363633742cb62954425525500030120b64437000836b37164e2b600030120b64403f0085f02ab3363712ff6022b62e02b453d52d2192b40000a57c52b600030120b64403f6ce07e04460c6363633732cb60254434c, 0x2b40de5f75fc3732b66360890006ce07e0797363014932960ab4612b40003933946022ab0006ce07928f62760b28e37460a28e0006ce00607e34f5ed06560930120b6443702a264b40d2212b45fa2552b62832ab2550006ce07e34f30103f006, 0x28a01d40f02f4294463966fe6f163a0c041339c08908900034e4362e10161ae6537271033bf13e3c327640d05a0223f503400837523f30120b6443706ce07e34f04473807900600116a3815ed2982a264b0656092a92551c708932428e2ab64c, 0x5c525500021130103f00500117f19a14b23321916a0000a514b14b0000163f51503fc1260360360000a50360360000580360360004480360360001031ff3c93c405a39739c01f01f0000a501f01f0006990161ae39a1393a834e4363f5034211, 0xa52cd2cd0000ac7562cd00003f24d1ed2c12c22415995aa7947527ee32f5372c30000a52412410000a579f2c20000a520d2c10002a924d1ed16f5994542fa2a90000a516f16f0004b645f2692fa0c95992a900028a30103f6ce044738323285, 0x72c72e75a4fe2931ac00021130103f6ce07e0440011ac25f16a72b72e75a32d4b721921f55316a00030103f0011c425f1ac3f52116ce07e34f04473800600516a09a2553815ed2a91f42c34b67ee32f2cd5ae1102dc4b916a0000a57812dc000, 0x2f10000a57a12eb0000a508008000015c7850a24572ea00024d1ed16f59946e2fa2c30002493010012554f110e6c426b2f91104f32a90000a52552550000ac7af25500072c72e00c75a0502931f44f11c400028a6ce044738301001323285584, 0x10443016ce7383811c424900607e34f5ed21120b64403f0052a907b1f44562c32ea2f109e09a2f21e945f53514f09e00010e09a2f145f2f209a0002fa0c95355992692f200009e09d5fc09e0002190802eb46f09a0d1100462750208498, 0x1f54b0696ab23903616a1ac3815ed1c424909e6c67584fc2692a00661e90b409a4f11f40360004984c110e2eb1e90000010443016ce7383811c424900607e34f5ed21120b64400509e1522370ab2314f207b1f42c32f14c409e0000ac152152, 0xac7922c30000a57821ac0000664251525fd26b4fc16a00000107b10e25509e0001081f83de69b0691a619508900072734e4363f503421130120b6446ce07e34f03f0447380790060050016990161ae39a3a813e1390890a839839d69b7001c9, 0x7e34f2855ed21120b64403f7380083750b420823710e26b49f7752a91f61c60f41f44f809a29510e0003ac1f61f600020b64403f6c61ac7584fc2692a07700661e90b42082374f12c31f42f246f4710d11e90000a577a2f20000a52c32c3000, 0x58432310e00000530109e16a21120b6446ce07e34f0060442855ed10e16f2c12a04fc4f06c40801f41004540d109646077d0b409600009e21130120b64404400510e2f410e0004c410a2f11f42f40000a510a10a0000010050443011e90066ce, 0x4243c667d70a10e00072734e4363f503425303640c44308910e03600021128a30120b6440440050016ce10e72b72c72e00c00775a29309b4f116a49875816f7504c421921f53754d26f3245006b42f91f47b610e00028a6ce044738249096381, 0x4fc6c40806c61c04721872fa20c57873079851e2725f838136a32354e1eb1870000a51eb1eb0007525805491eb1eb00030103f37520c10c4bf20c00005810c10c00005820c20c0000b42082372c32fa00034e44140c3f541c54b69b3983a613e]
private def c_0_7 : List Nat := [0x3f54367270360c16997090a965d40c10e0fc10829528c1f83a769b1956ee18772b72c72e75a29309b16a4984c516f03600009225321128a30120b6443706ce07e07973634f0447383750080bd00600500124909e16a4c516f2c12a02c22414f0, 0x18716a3fb4c516f2c12a02c22414f04fc2fa6c40806c60af2b93811f44601000d103400021130103f1274b75000af48c0af0000a512712700072b72c72e75a29309b16a4984c516f20c0000342532116ce07e34f07930100600500100837534e, 0x1870000ac2500720000a52c603600003425321128a30120b6446ce07e34f04473807900600500100837534e0360c472909240c4414430110a907266a6bb1b41b23983a613e13d3c63d439e3b825e22117a4243b33e40fc29528c6ee20c24909e, 0x40c6bb0a83f53981b31b27003ea70a2500006e244334e44140c7281870fc01e3c60946bb0a83f510e70a43101e00034e0c10a970738b70a13f3f509400072840c0fc6e244309401e7296bb38b0a901e0000ac01e01e00009501e01e0003ac660, 0x2ff0000ac1ab1ab0000a51652fb0003016c903607273e0012140050ba2c17842db63716e5702c60000a516e16e0000a503103100009c0310310000c10a939838b69b13f10854b70925000044334e44140c2500c109470767d09400044334e441, 0x6c67b331200073079857030f00030430120b64437003607273e0012140050ba7b35027583052554f37b278430600030120b64404400500107b1f44987b642530500003607273e0012143016c46c67b330400003607273e2142fb19a1ab56207b, 0x42515214f2ff3043063121d57852f21c675007b31a4c825931b3815893232590006ce07e34f0062851f45ed5fc47046e0c231b00000107b30120b6443700083750bd2110442595f82b61f44804620d12590000a517331a0000ba6c930f7b26c4, 0x50443012c62a525932230432732900032603607273e21449831207b32700003607273e16f1894c132600003607273e00121421130155e72e75a79032200030120b6443706c96ce04473803607273e0012142c621128a0050081776bb0ba066, 0x12c12c0000ac1471470000ac76c13100004a6d922c0883a83ea3c644309203607273e34e6407b935a0e204b5e75f05e83241f054954c1672a74c15471310e20000a51f01f000000b04e1f000004e09c26e1f052d04e0000a53f032c0003a8001, 0xa50b90b90000a51e62bc00072e00c75a5bb45e32f26e0000e20023663670e200020b6446c90360ba07273e04a08834f32c07e7bb7ef0e30e21571311471677846372f05750e20000ac7711670002db15214712c7ee32f2bc4e51470000ac, 0x32c1161851410ef0c70c70000a50c70c70000a516d16d0006c90360ba07226e2c17842db63716e57026e0006c90ba78f5fe26e30f33e32d31229326e0000956b333834632d00003607273e07b1cb14b4b72b226e1d732c5a42bc0b91294c426e, 0x73732d2a332d00003607273e32632d72c1ab1a216d1861b611649814132d00003607273e2140ba09832c32d6c41d450032d0000a50980980003260c71ab32e00003607273e32d4af2fb1ab1411ab0004af49814132d00003673e1a216d1861b6, 0xae0b91c15354941894f70b90000c714f2db06603607273e21433052533118975c5bb5622b21cb4b707b3300002db03673e52512916f1892bc2685413310004947687b033000018505e0ef12918500003607273e21426e35f6b632e0e307e34f, 0x52575476e4945ae32d00073e0360e00980e307216e40a24f1c72d200000b2d224f0000a524f1c100003607273e2140ba6b626e35f36632d3670662db14f07e2ff34f0b97376c42a31d45001850001850c714f2db06603607273e2140ba33000c, 0x7286e20340360ba07273e34e09240c44301e0943c63fd2506bb0a84363980891b369b1b21c941c10e3ea06970915003139c3290e221418564064308d04b6490e07ef0e36c95fe78f5a41c12b22d225832d18a5395aa1cb01e0006a818628d2b2, 0x3607273e2140ba3670e00e33666c926e7ef5fe78f64004b5a41c12b22d225832d0e21a51500000a50e20e20000e275c5595dd20a0e20005495d72000e20000c46990161ae39a0310c134e4360690d665302540f69b1a6094000058625031000, 0x7273e2bc2681d72ff00073e03632c0980722140ba2c178416e4c14f31896c42504af1411410000ac6b525000003607273e21426e35f3606b67371850662db42514f56e2ff07b1cb4940b94b772c6c41d42b249f1d71552bc62b57936a1c9000, 0x3667ef6c90e37bb73e03608832c0ba0721571311471677846372f05751310000360ba07273e21415007e08d34f6b60c726e7377384881c932e72c6c40981412ff3264947684f315000032603607273e32d4f74c12693260000a563e32d000036, 0x6447b47b964364008832c6d37d16d945f4c12d318a1674af05e0ef14d2c91427ba1473b418e6161577e33762dc7e44c26451c93425591420000a523b1c90001075705750e72e63b44e55031841570000ef05e7bc56619f14700004a34f07e367, 0x15775437c2f023430d2e61bd28d56c23274b3304fa3423396455ea3211f03312726167e47e33210003ac78c3310000a57a63300000a520730d00000a2342340000a52f02f00000ac30d2f00000a520a15700035a5e75e804a34f07e36736620b, 0x6991ae39a1390360ba07273e17715004a0886d934f22c32c2ff07e3677bb0e33666c97ef13164004b14225832152517418a14200013135a5e75e804a34f07e36736620b6447b46436407ef6c90e37bb73e03608832c6d36d90ba0720ef768, 0x7273e21415007b5fd20b6443700666c96ce07e28a0440081771393a80c134e4360a839839d01f54b3293062591261d57852f238c3632ee31a6035f960c31b36b01f0006990c134e0c443619c65302540f69b1a60250003010050012557b2150, 0x5e53811480b04637b60ed10c1c64f701e0000053220012c630430132703607273e21415007b5fd42520b6442110441f43054602f20d146212600001e0c46990161ae39a0316e20253ed1723de0347283f50941420053220012c6304301327036, 0x6990940aa01f0007286e203403607273e34e01e0c46990163f54360c11ae39a0310941426ce37500800100504430128a2c632207e0790bd23f21473820b30415032773623964407b0664255fd0253ed3de01f02f4293966f127640d022126, 0x37638a32324f04e04e0000a504e04e00000b04e04e00020004e04e00003607273e6ce00100504400630128a2112c63221262147383041503276d938107b42515214f32354a2c22414c809400013d3d33c61780aa1f93bf3e01b24082213b8025, 0x3667ef6c90e00360ba07273e1cb49478f4b75a42b210c0000e073e0360980722140e324f1c729125850f0a318a0ed0005aa0a30a30001851310bd0000360ba07273e6d904a21418564064308d6490e020b6c97ef78f6445fe5a47b45ee2b25f8, 0x17124c6450bf0000921802b34555df0d11001cd45452525830600040c03607273e7ea2144b704a1592803f56bb1b439e3e417a25900032432360719c0005e835a5e71850007ef6c90e00360ba07273e21478f5fe5a42b20ed10710c172000367, 0x1fc0a97003a613d3bf25e3d30725a43064b71592023f53fb6bb1b468b27839e17a3e429d0bf2a82a56295df2cc04549647524b40b18c5350bf0003c63e01fc17a3a55e77b934f0a925e34e5294dc35535722b32462960e5c436460d0bf47f48a, 0x7bb0ba0725ef74b0bf0ef76815775437c0f44fa30d2e62721cd6d74af6d815a4cb2020006e203401e13e01f44334e40c44109266a02509404e72810710c13135a5e77b964364004a36736620b6447ef0e02ff73e03632c0e31f43fe3c66ba3e0, 0x7a40bf0ef76815775437c0f478a22b2e62721ac6166d73766d855455c4cb19f7b60fc1b75030bf0000a57d422b0006e203401e13e01f44334e40c44109266a02509404e72810710c13164364004a6d334f36736620b6446c973e0360e032c0e3, 0x9266a0253fe09404e3bf3c66ba3e01fc72810725910c0bf1311850bf0006e203401e13e01f44334e40c44109266a02509436736620b6446c90e02ff73e03632c0e37bb04e1f47281070ba07210c04a13134f6d36406437b419c20258515c785, 0xbf00064064364920b64408d7ef0e07b909273e04a1857d119c59d7ea18025946e1cd2a500011720b6446c90ba7b34f30d01ac7a874b2dc5644c22312590000ac11711700041c6bb1b439e3e417a2020006e203401e13e01f44313d34e40c441, 0x6453de24b1a753520300044341c2020112910006e203401e13e01f44334e40c44109266a0250940bd08d6406436497ef6c90e30e03c66ba3fe13d7280360ba07273e3bf3e01fc0bf20229d2a521409878f5fe24f5a41c72b229125850f0a318a, 0x2022a503400004a40c3fe2912807d135a08d0e07b964364044309203673e10720320218020200010704a7d144340c09273e1f01593f50116bb20239e29d2cc1b816860720200064946e0ce18a1305c32cc0007b96436400fc07c3c918a1d0203, 0x1954363f26bb17a39e01e00001e13e7286e234e01f40c44313d3d30340c17290a83f543610e08901f0006e201e13e01f44303472809234e40c44166a02509404e0bd64008d64364917218519c3c63fe25e6ba13d3d30a90bf1b33a642429129d, 0xa900009266a40c01f18767d02d69f6ff03439e0890940a93c713a3bb3c817c09400018702d6ff69f39e03422017a3e80a90004413fe2210940006686660890003ac1600340003ac66201f00034e6e201e13e01f1873db3ea01d1b213d6ee3d3, 0xa513813800004a6d91850886406436497b908d0c40927ef10e5e925a32316019c0000367d120b64403f52d18025946e1cd16000035a08864064364903f0200bf2d63455a510e00005830c0bf0000582240b600009266a6ff6970b644134d, 0x46e0d10c348f1500000c409440c09264064308d00564910e00d17204e10e0000c440c64064329d08d34d44109404a1856d928017619c1b334510e7f710e00004a6d918535a08d6436400c434d4416455e924a30b25a32356256d1300331381b3, 0x4701b300020b6444715000d16c646f19c00000d30120b6442532110441a007075a17629375009b3171000d10700000a561817600073e0720ba0360bd2146ce0443012112c632212673820b6c93041505e537e64432707b0643700665fd4605f8, 0xd6ce07e34f07928a0063750200702855ed0bf06534536160960b3371b32cb5695a32691b30000583001b300000d30120b6443706ce04473825328a72938137e5f83230b10707707571b324972e75a58507000019c1d57852f258531a09f, 0x2372312f44f216f3052721c04f52cc0006c47504fc2a500000d6ce0792533010442022491e95006c47504fc29100000d6ce0447385e530120b64403f0792532112692a077075706654621921f20224909e2fa2f420300072e75a58558c319202, 0xd30120b64425321104424909e2a91e92a51f447149f2f10d12084602cc0000a512a12a00000d30120b6442530442912f92cc72b72c72e00c75a17629375009b4f17b61f429100000d30120b6446ce07907e25321104424909e1e916a2a549f, 0x3dd1fd1fe41e34d1b444d3fe1783e710e1b30010a00bd10e0000c440c72915000d6ce37500804430125307e07929573828c1b35e52032912960ab26f12a2cc1763001891b300000d30103f6ce04473825372e00775a17653716f219546300000, 0x75a1763372cb53716f18953323e1b30000a06ce0447382533010015e52912960ab26f12a2cc1763001891b30000bd15000115000001e4390c43f642b69f0a939939e10e10e00002069f01e42b3f64390c409440c0b63c53fa6ff2e13fb2223d8, 0x21125307e07920b03f34f28c6441b32692a07707570662030702852025ed24909e3452f45350b420823721921f2c30700000a030120b6446ce07e34f07925328a0060010083751b30702852915ed2960ab26f12a0653453612cc60960b72e007, 0x7b908d0c409223e17024a46e6451803455c37f707556b05e1a231d5104b12c300000500d04a7d16d90427b96431b313045f13807110756323e00000500d04a6d90427b908d6437f758056b0715101b30000c440c7291500a06ce001044006301, 0x1362c346e1801f04b712302500064903f0c409217018a5354c11302c30000c440c64064329d0057b908d6bb13f39e09409200d04204a35a1856d92801362c303318a2d66455e930b32320920900000500d35a5e704a7d118504264064364903f, 0xa939939e17a3dc1fc1fb41e01e00001e42b3f64390c409409266a40c72910e0114436eb34d6bb1b21b408470a3fe3f239c3c51781f911b13f3e702514639e38b2e13fb07064064308d7b900564929d03f2090720360e004e17204a1857d1280, 0x22600504430128a03f75a29309b4f116a2ee4984ff16f1892544c102500044144369f02011c6fb39939e19717a3a63dc01b0fe41e3970a701b0002ac1fd01b2783fb68d19942d3e431519542c01b00001e43942b3f60c40252214416eb34d69f, 0x6ce00130125324907e07928c04e2a90ab2314f22554f16c604e0000a030120b6446ce07e34f25324909e03f21128a0060440012ee6b428504e1f45ed2692a02032f134553504e0000a03010012910ab26f12a2cc04e00072b72c72e00c088042, 0x58008413056345f1070940000a50c60840000c440c1f909266a08901f1786bb13f3991b43e700500d04a6d92807d164064364920b64418535a29d7b946e1cd17018a0d023e22d6075ea1e53593252b95f95805cb37a3405f60700000c440c0a0, 0x3d401b6bb13f3991b43e71f84413d370b0a739e02504e64064300529d00d04a35a1856d92800701801660942ee09b24a24b64502500000500d04a6d97b908d6431b323e13003307156309b00000500d04a7d16d935a7b908d6436075ea32524c, 0x7b908d09266a08901f0720360e00e37ef32c2c304e07021404a6d92800940006c90ba46e7d104a5fe1ab5252580700000360720c409209804a6d91801661f04b712304e0000c401e4422233ff40c1f909266a08901f17872968f6813163f311d, 0x40c44266a68122311d3ff3f31f908901f17801b0252e13fa1771f83e701b0003d40201460250000c401e4422233ff40c09266a08901f1781f972968111d3d43f331668f01b6bb13f3991b43e702515009401b00064064364903f0c440c29d005, 0x1f3db01608909266a01800017802540c6656990940aa3a802d63a0184094131fe2ad39d09b67339c01800022109b41209b0006246a13c809b0003162234120181fc39d39c6730180003ac6610940001771781f91f83e702500001e0c4729092, 0x2a853b09b0000183c63f601e01b40c4423ff09b01d31611d4416a013c0c16f801b0000586f709b0003850690c46994370c127567505c0d639819701b00001e01b4394370180693856ba63b0161ae0c127539a05c0d66753981970180003f5018, 0x7b408d7ef6c903673e0e000532c0e30ba0720920a94c153525821335a1725fe5025251cd0c600008d6406436497ef03673e0e000532c0e37b90926d518a0700a900008d0e004b03607273e3c63f609804a35a6d922c1805e72134b71f055f124, 0xa63971b13a81b03de6f840c1f872941d09266a08901f73e0720360c60bd6ce00104430128a2c632212621473831237e2ee0c600003607273e40c09266a08901f09402d1771f83f604b09b0c621404a1852812826070c600064064364920b644, 0x21125309624917f19a72e75a0d60960000a578d0d600030120b64425328a0440050016ce0d007b2ee06116a6b409672c46f72b4980d17501000960002533010012554f172c6c62a90ab2314f20d00004423163c611d6a04413f613c0c1275443, 0x3f601e3fd01b0966992750a640f4296530a60000183f601e3fd01b0966990c40161ae3a82750c14376f93fc0a67217014e22ad1ff41d0a60000a67250a60003c63f640c44231611d4416a013c0c12757294436f80a639d3971b00c6017001301, 0x10e00000f0053012530c60010d007b16a20b6446ce07e34f21128a0060443de02f42901327840e2ee6b42851c41e91f45ed2f10c246016e0d12a01002a50130002082377754564a24540c20c20000ac01301300030124972e75a7900c6000018, 0x38137e2ee40e2784203fc39d1ff0b04fe2f110e20823726b09a0000053012530c60010d007b16a20b6446ce07e34f03f0447382110062851e91f45ed2f110e0b42082370c277526b10312409a09a0000a519112400007b46016e0d12a01002a5, 0x2f20d14620130003f66992753de3c613902d0c10c400f6ce0010050443012112530c60d073807b16a01309a72b72e0501c475a0c23814c408a21921f54d01300016f2a01760c20000053012530c60010d007b16a20b6446ce04473821128a09a, 0x39a01800001e0183f63c63fd01b0960c46990161ae1390314370c12756751773a802d0a63de01373e0720ba0361426ce00100504430128a2112c632212621473820b31230438137e64407b3272ee3704b742540e2b94203fc39d1ff0b0502460, 0x26e12f00003673e32214b1310b00000c46990180c12751510a600001342b01b66a03101e02d3d418709413940c0fd0893e009613c43f1b13d13970c105a09a00044244112f0960004310200310000920c401b01b00003101801b0006990161ae, 0x5f83270302b91550664255fd4374283f30c30c47292ed0b103e44313f39e3d838b3a61fd4171021fe3c603000003607246046e0d10c346d0c300038101342b01e02d3d449d13940c4420fd2ed3e04430e8030011030000054095030030000131, 0x6c42ff1424f373078476832632d14f0e20300000b00b972c2ff1310c70360721cb49432d1294c414200014f12954975c12900013132e0b90b90000b003607273e01303101e20b64412f6ce00104428a2112c61263703047384b73125e538137e, 0x4f417619f7a45ef58c19100037c1501760007bc7bf19f1500000301460300001460013012c632207b3121460000360ba73e1310c707b1c714632e72c6c42ff0981414f33267681460000662db14f5621460000360ba0b00303011310c70b972c, 0x1342b02d3d418713914440c7c65ea1e50fd7eb5f93e037a1d061c5254af35e1476223b414400076875457020300004a6d901342b01e10702d3d41391440924426072ed1064461517061510000e003673e1c70c50980c50000a50c50c500037c, 0x7a433f13422b1c15a40924c266a1802b322601f18708902d55203423e19f1814ce4a95e96ae1ca6ad5f76b13802490000ac12523e0000a56312260000a51341340000a52172090007a45ef58514700004a34f35a64064364920b6447b400508d, 0x5b626f28d35c4ba7ba20a2910000a528c28c0000ac7c728c0000a516b2550000a57ca25400064064364923120908d7ef0e00051c17ba4c224c00064079a0ba0056436496c920373e08d7ef0e059d11704a34f35a20b644036570565209231785, 0xba0056406436496c920373e08d7ef0e059d1171471c135a20b6447bb79a2492dc24c56474b2542931cd18702d0341815e91d11a76ee3e801d1973154281a70005047c125528c2912930000a52912910000ac6ce3673665327671254bc745487, 0x1590921f018013900064064364900508d0e00ba6c91471c104a6d334f20b6447b42ff7ef73e11759d2035a41a71503b418e6166d75707e37d92dc2b528c60f2af1a70000ba0056406436496c920303673e08d0e032c7ef0e35d71a75251a7000, 0x6436497ef0e303109240c1d13de41719d6f91971b01f95e96070c16ee3ff5f01b822f0a70dd25e1fe3a540753a41d39e2a729d24d52953535718a5081b80003f510854b1d100003008d0c504a6d90e001303142b01e1a710702d3c53d4187139, 0x5a55352710a900003008d0c504a6d90720e07bb0e36406436497ef0052ff03673e32c0ba6c91851512031441431391231b81390001b80161f21b80000133f56fb44642b35a01e43768b4362130e83c65e718504a03673e00508d0e032c2ff640, 0xa90c41230921471172592f200424c4f20a90000a500400400013903008d0c504a6d90720e07bb0e36406436497ef0052ff03673e32c0ba6c918515120314414335a01303142b01e3f54376fb68b4460e843621301840c1d13de1971b06ee0a9, 0x2ff7ef1501442726166d77d95df0d110048f78509f58514400004a7d10ba0056406436496c91471172592f200424c4f214400010c24f13900003673e03000508d0e032c2ff6406436496c97ef0e37bb0ba0720c504a1856d97d1151203144139, 0x310c44421441a71512727e36161440000c403125a4460116bb13f18139e1f01681510006406436496c908d7bb0050ba18514437c2032e82722e40f461014400007208d0e304a7d14556d334f0c40920ba0056406436496c914720b6447b40e0, 0x4a35a1857d15e71443f54376fb68b4460e84363c601821309240c4421d13de4176f91971b01f90c13ff25e1fe40741d39e0fc29d1366ee5934b71602e83065a401800008d0056406436497ef13904a6d90ba0e07bb6c92ff14717620b6447b4, 0x1510000ba08d0056406436490e07bb7ef6c92ff03673e32c19120b6447b407210c04a1856d92726167e325a4463253f54371592b94b71440000a903064064364920b64403673e00508d0e032c2ff6c97ef0e37b90ba07201303142b01e147139, 0x40f4366ee1b003400007273e4d65aa2581b80000a51a71a70000ac7c81a70000a518118100000a21b2e518100064364064920b6447b461637604a35a1857e334f6d37e46d76457d937f62235e61f61c60d37a15162060e3721600005f9617352, 0x7ef2ff03673e32c19130d20b6447b407242b01b66a61637616014b78f2e31c15a47ba2b24b71811a71b80ed2bd01f3db0890340c408b24916274b09f4562590006c90ba2355547851ac7b32490000343db18701303101e3f54371d16fb68b197, 0x3ac7222af0000410cb0cb0002581305dd2a900040c0ba0e07bb7ef6c92ff03673e32c19130d07266a78f1725a401f2b20894b72931815521a70451844722a80000a52282930000ba0300056406436496c901e0130310a901814420308d0e07bb, 0x32c7bb2ff1913b452521c0c431908b2a80cb7a45ef58c0cb0000c40ba6496c92030e07bb7ef2ff03673e32c1912e630d0725a47ba2a946b0cb1841a72dc5702092314bb0cb00020b6444720455df0d148f4740cb7850041cd7912af1620cb000, 0x24908c16274b09f4560180000ba0300056406436496c901e0130310a901814420308d0e07bb7ef2ff03673e32c1910e37b942b01b2597e23b452550e0cb3f54370346fb68b17218a44643635a5a52130cb0000ba6496c92037ef0e303673e0e0, 0x4376f902100003008d0ba0056406436490e07bb7ef6c92ff03673e32c19130d0a920b6447b401342b01b66a03101e0181442030cb6d96d45ee5f804a7e035937614b78f2e36005fa38a1c15a47ba4ca2b26450ed37f01f3db0346030890c4729, 0x11311600ba34f07e0030887bb7ef32c2ff6c91912727ea59d40c28018501303142b01e3ff0960210301234b71de08c6ff69439e02100044601113f1b43d83e508c00040c09a01303142b01e1d17f341d4170e81fe3c603000069f4466bb021, 0x9a0182140011311606430ba04a34f07e0030887bb7ef32c2ff6c91913b46d92720e364001342b01b66a03101e40c7ea28059d5aa0210891dd01f4b718a12350f3f54371d17f341d03002540f41703709b01800073e03607209a01821404a6d9, 0xb457803700002125e6fb3de40f34f7d107e6ce0a000d04206d6406437b935a18521329d5e71367f759858056b27151045f10712103756f19d46e10a18a5350370007d138f25753a53518018a46e03700025300d04a6d928002100003607273e, 0x6ce00504400630128a2110c60d073820b03f20c07b0613816442b92f109b4b726623703000030103f0c62110af4b725620809b0000210fc02503704a00d37500800504400630128a2110c60d00f429520b20c07b06164416a2f14c510e2c12a0, 0x13f39e0c11b43d825d3e50374243f23e41950a90000ac6a703700069f6ff22239e03400001e01342b0a601844240c09a01b0313f54370341d16fb68b40f3de4170e84361b06f93c60c10250a73ff70b3970301fe13b0fc39e0210376d904a00d, 0x53010c60d007b16a20b64421128a00604444209620c4c50a71b016f2a02c22413a54fc2fa4240803a610e0610a70001fe1fd4170af00003001309a01e42b0a64420344466bb13f39e25d01172940c0313c63fd0370a91f83fe0370004466bb, 0x3001e01342b0a609a0314460116bb13f39e3d80a70a908c3c61fe1fd4170e80000300134466bb09a13f39e01e42b0a601172901840c01b66a0fc0a71f808901f0cb3fd0a70001f93e00230cb0000a502302300005402302300044604a00d, 0x2731f50a94b90a900000a0fb7413d50a90004466bb40c3e04170261080963fa1b02763a50260003ac02602600003001e01342b0a601844209a0316d904a00d6ce04428a0c60d07383812ed4460116bb13f39e3d80a70a908c3c61fe1fd4170a7, 0x4466bb13f39e25d3d801172940c01b0311360af08c3a60fc29d6737da0261f90961b02136ee7f71b358059856b3191233250da2715103b45e96073fa2d61710754547a45ef3200dd62c0a91277eb4ab5dc5bf2cd28d0260000a50a90a900000a, 0x19739e0cb3fd1f83e54243e41b017a3f201100003001e01342b0a601844240c09a0344466bb13f39e0370af02608c02101800009a01e01342b0a64420340e834f07e6ce36736620b6440180a000d35a5e71601857b964364006d0427d10a7030, 0x7036c20300007034330260007036fa01e00070344c0180003ac03901300001e01342b01b66a09a0a640c0183ff08901f01169f6fb6ff3fd39939e0cb01100001342b01b66a01e0a640c0183ff08901f0313f32e103009a4460116bb13f1b4, 0x6b02603039c3fe05c03717d3ff39d13a01e00059c0c421e2213fe39c31665639a0313dd0373981fe03941e03700011b0fe39f4493a52213fe1b103900003d03703700039d13a0371773aa3e908221e39f0370003ff3b00a40370007033ec031, 0x3a205131522240040301c6f344140d67b27619341b3fd6a401c00042a0122e22e14324293f411b6920e40370003f47112e105c71631669a11b0223973c240e1791db39d67b10203000001171265659c0c404671121e40016c01801e39a69a221, 0xc60d007e07973807b2ed23916a3815ed1f616f1a403908208c58056b07106f09600072b72e75a16e21921f55354d31908c0007577707587505000820000a57a30390007033eb03700070301c01c0000374301643c36e642a0c465802d67066f, 0x4a2ec2ed6070a400001171159c01301e3fd0c40467123c616c4007171183167163f444b45001c0960a000d35a08d6430423f613c40d1300f115d7f76455ea56b2d610107509a0006ce25307e09634f09600004a00d6ce00504400630128a211, 0xa459c01304a6d912306d0420c404601e3c616c4001183167167113f444b45001c01f6650920a759d2600a700001159c01300d04a6d91230a000320b64418506d04201e3c60c40927126560d25630a62ed6070a700065768d2b82ec4320a6000, 0x71116c3f444b45001c59c0c44003fd0130960a000d0fa7b904a6d97d109a22c45f0a70960000a70012530c60d007b0a700001159c0c404671201e3c616c4003fd0130a004206d0fa64308d0a72eb0331385351300a700001171271700d0a0185, 0x14608d0a90000360ba07273e31671659c0c409204a08813135a1856d909a32c64064308d00304b0a41232600e36c97ef5492030a71a85254c13092d66450a40003ac0f70a700003607273e52d4b712309a00001104671201e3c6118717316716, 0x2d60a400073e0360724b714b0dd08d0b90e472c0e800003607273e32c2ff2b21d715732d1294c40e40000e00cb0dd00003607273e0c50af4b70cb0000ba73e6ce3670c52b236610c6c97ef20378f5a40af00003607273e0a42140a90a40000c5, 0x4103d0d504100004a1cb2050ba07207e07908d7366b614626e73725036035f28b0f10dc2a31104924a307f0dc0000a57590f10006d922c0ed00003607273e31671659c0c40920a44b72600e804a08813135a7d16437b904b45f13015d535645, 0xb96c964304b78f5590a71a81ab0a40000ba72c0e007e07908d6b61467370b028b0b93016c92020d500004a0360ba07273e01f66559c0c42fb1cb2050dc2933670e00e30c50af3660b949b6c97ef6437b904b78f12b5590410a71a845d0c5000, 0x6b61467370b07380b937e30128a2c62ee31209800004a03607273e0980cb08d6b61467374b70e473830128a2c637e3122ee0980000360ba07273e59c0c404616c40001f6653f41180130a40ed04a2140a914b2930c50dc2f00d53670e3186366, 0x3f41183fd3f671103044b71731671645001c6f301f67b6651db03709673e0720ba0360a46ce3750080010050443012112c632230407e07923f2140a928b6c932734f09820242515214f0b02c22414c801c00054955931f0b000009872c0e008d, 0x15e3bc0cb00003607273e2140a90e80a400003607273e6ce37500800100504400630128a2c632230407e23f2140a973832734f4b706642515214f5fd2b93814fd0d50b02c22414c809600011d08539803000001159c0c404671201e3c616c400, 0x14b2930c50dc2f00d53670e31863660b96c964304b78f5590a71a81ab0960000360ba73e2e171617759c0c40920960a404a08813135a1856d97d109a32c64308d7b900304b2602b90e36c97ef5e960730a0a614520345f5250cb09600002d1d2, 0xd0a000320b64404a7d16d91857b90fa06d0420a609265601345f0711450d26072b90d20000cb2eb56b5a526a0cb00053503326a56b0cb00064030930a6450c50002110ed00d04a0a600017759c0c401373e0720ba0360962110ed04a2140a9, 0x3c616c4001183f471101c03071703105c3983dd27841b0960a62e17160920a000d04206d0fa64064308d7b904a35a1857d10c50cb0a745f0d20e604200001101e3c63fd71211804616c3f459c0c440071101c03071703105c3983dd27841b096, 0x1e3c63fd11816c3f440001c0307170313dd05c17727839841b0960a60426ce37500800100504400630128a2530c60d007e07923f73820b07b34f23964416a1f616f1a41890824b62b938108c0b05802f108b01c00001e3fd01159c0c4046712, 0x3756ce3240426b42f10b009600030120b64428a6ce32408b6b40420006400a06ce07e34f2530c630109e16a00158154908221908021f4982fa03100071145171631671703119703000059c0c404611d13e71760501e00001159c0c4712046711, 0xc60d007b3010060440050a659c09616f2c12a02c22414fc77d5802fa0800730424600960000a659c0c40466400a06ce37500804430128a2530c60d009e23f20b6440310966057172ee6b40b008b2f10960000a030120b6442530c609e28a044, 0x73828a0060a666501f1770961a47947520970600425eb0d62b95ed29f4fc0800b04c42c224154d06000020823726b0b00007527941a407b16a20b64459c2f145410e0970b420823726b4fc0b077075778463756c09700070352a0b0000001253, 0x5f72b63736360220002530c60053010010d007b16a59c0c40464006ce07907e23904473828a0a67112e105c60571602206072b72c0c208c4983811892b94b602200059c0c404660534e4192e17162530c60053010010d007b16a6ce07e34f044, 0x40f42959c0c439640001d66501f17703065665201e02f0137110a60176ce00100630128a2530c60d007e20b07b34f6443700227173c33162ee7160376b405a2762854195ed29834e1b10f50652a241a67b39860961428e0612ab2b464c0de5fc, 0x5810240424607b60d12f24620240000050012c632230430132714f6ce07e34f00603607273e21459c0c40665810a95fd04473821104640066501f01371160541a7172ac3160984193dc71628508b0245ed4c746046e0d90c90c863d024000046]
private def c_0_8 : List Nat := [0x6b80600004887380600000a41cb0ba0726405e30b926e25036035f0f11d411050049f0f804200003607204a0881317d16406437b92c307c03700003607273e59c0c46ce0010050440063012112c632230407e2140a920b32734f64406642514f, 0xa914604a08864064308d7b90037d104e32c2c30e37ef46e0f32a116764530903700003673e59c03714b04e0880370000360ba59c0c40920370a40ed1cb2930420606c912f78f30f64308d04b3d90af5592d20a70370003666493676430606b6, 0x27a28041401c00001159c0130467120c465601c01d02f40f42910306b3966526514003c666501f01e02273e07203602403721404a08813135a1856d90ed64304b2840e74c45e96071305495353242d660571671731601100003607273e59c037, 0x16233928d4e60650003a641d17c13a39d06100005861304200001168d0920c459c71d0c16993f642b01a69742c2e142d68111c0370000582f802400001168d0920c459c71d0c16993f642b01a01c41f24503241401e0006d968d0920c459c01a, 0x41f2451fc2ad6654013e50940610652703592bb1b949c4b72a71e049e06100000113116068d0920c459c6430ba08d00308803673e32c7ef6c92ff7bb1913b404a6d92722e60e364034f0721b81745a52b050f5251f719b0ef7681577545d94bf, 0x4021953dc0422760612634b759d5aa16622d2704dc35932351241e2a706100001168d0920c403607273e21404a01e59c00113108d0ba00308832c7ef6c92ff7bb19130d71d2e603716021c0244660b669e01a3991990e36d91850c16993f642b, 0x22139c3dd3f226113a4b740213606100001168d0920c459c01a71d03607273e21404a01e03739919900113108d0ba00308832c7ef6c92ff7bb19130d2e616021c0244660b66433b46d92720e31850c16993f642b42d0ca31608622311d42c719, 0xda33062931d0610000104260c442c3f743c2216a54040c169906500003607273e21404a01e01168d0920c459c00113108d0ba00308832c7ef6c92ff7bb19130d71d2e603716021c0244660b63991850c16993f642b01a0612e119742c009316, 0xc459c00113108d0ba00308832c7ef6c92ff7bb19130d71d2e603716021c0244660b63996433b46d92720e335a5e76407d11850c16993f642b01a06138b68142d71a2e119706542c3dd2212613c24b759d11b16613622d45550f4024dc1701a5, 0x38b68136967342d71a0e714319741f3e52c73c12ad28326169e3a55ea1e559d7eb24a5f91f261e37a50f61c1cd1a51bc35e3304ae5ef06b2c806b00005806506b00000b6ce3673666a875431334859a06500003607273e21404a01e01168d092, 0x71d0c169942b01a2e119742c3dd31607c00006101168d0920c459c01a71d03607273e21404a01e03739919900113108d0ba00308832c7ef6c92ff7bb19130d2e616021c0244660b620b6447b46433b46d92720e364034f18535a0c16993f642b, 0x34f2ff32c64064308d0037bb0e37ef6c919130d2e62723b421c01e0240374663990b619906106b0e607c42d0ca31608622342c7193a640219502c1220421355d759d1431f779a2b05250ef1574ab4bf16233928d4e602400001168d0920c459c, 0xba73e68d0920c459c0a914604a00108818516064308d0036d92ff32c1221067bb7ef6c959d1172031911472b030d2e63b41c15dd4bc1f72dc5650420000360ba07273e01168d0920c459c71d0c16993f642b01a21404a0010881311851606d9, 0x8d0037bb0e37ef20b6c91916442723b42035250612702d818d18b2bb6453e86be4b759d37f7eb1a51cd3c016622d0145f97dc7b331a06b08c0002d437a61c5f66d06cf3506d106b0007ef03673e68d0920c459c5a517479a187267061000036, 0x64524a0a600073014b1cb0f178525056508d0970970000a50b209700002401168d0920c459c71d0c169942b0a41266d909809600001168d0920c459c42c0240360ba07273e71d0c16993f642b01a04a00108813135a1606d934f2ff32c640643, 0x1a579a18726709800003673e14b0ba07214f1a44986c43040a42ff32c0f13267680a600003673e14b02401168d0920c459c71d0c169942b5a50a62691894f01421cb1266d909809800001168d0920c459c71d0c16993f601a6406430052d80e2, 0x7b44d00980000a52250c80002c603673e0720a42931d71bd1811cb0b214f1410c500003673e2c632c2ff0ba0c459c64064308d0607bb20b6c91f719164431a7b44f218e0b200003673e14b02401168d0920c459c0980a664008d0050e310c50f, 0x8c14b09621109709872c0e00b908d04200003673e14b0240ba07201168d0920c459c71d0c16993f642b01a0982c60a42ff32c1cb1812931d72b259d75c0c55592c121264064308d04b6450607bb0c82d820b6c91911b84d66442e63b402d158, 0x6993f66fb02541402500001168d0920c459c71d0c16993f642b01a0422e142c00931622139c3f216313a39939e40e2780fe3a51b069541e0b61fe4020420000240360ba07273e01168d0920c459c71d0c16993f642b42d0ca31622311d3f3042, 0x3f71991973be0254021fe41e02b3a539c13b39e0240360ba73e04a00108813135a1851600036d92ff32c64064308d5e71366c97ef7bb0e31912723b42035250611a52705e03592bb2a653a02b00005409502b02b00001168d0920c459c71d0c1, 0x3673e0e032c0607ef6c90e30ba0c459c0a914b0dd78f0702931a517055907000003607273e68d0920c459c01a6ce04428a2111267384b73812b906100001168d0920c459c71d0c169942b01a3f604268142d2e142c0092213f240e2783a771a, 0x71a3be1780254021fe3e702b0a90610a407009702b00003673e0a914b07268d0920c459c0a41cb2930701b82b21d72f072c08d0b90700000a41cb03673e0a914b0ba0720702502691890f14f078407000068d09264064308d7b926c070070000, 0x2c024a5562340610000a41cb03673e0a914b0ba07207e08d34f26e2502690600f156e78408c00003607273e1d72f072c08d0b907000001168d0920c459c01a71d0c16993f642b04268142d2e142c2213f70240360ba07273e40e2783a7199197, 0x3f642b04268142d2e142c2213f202b34d69569739919900939c11b3f71353db1783c039e0b60240360ba07273e0a914b0610a41cb1812930970702682b21bd1b808c3670e07bb0e31390c82e33660b975c20b6c96406431766442d81a77b4645, 0x42b01a73e0ba03602404268142d2e142c2213f73f202b34d6951353db06104a0010881311851600036d934f2ff32c64064308d6c97ef7bb0e31912723b42035251a55d75dd76d7dc31d31c58c60e31802400001168d0920c459c01a71d0c1699, 0x56d71a0611f210a46e17402b00064335a2d830b64506100043941f27a0420000880245630010a000316004a34f07e6d901168d0920c459c3db6651f20944f102d6c40cc6c64f35001100ab26b4a914002b00001168d0920c459c71d0c16993f6, 0x920c459c71d0c16993f642b42c2213f700939c0240010a035a7b964004a7d10881a517056b45f10f06100001168d0920c459c71d0c16993f642b42c2213f73160240010a00037b964364004a34f07e06d7d108801a56302b24541f04229d3a7, 0x6af02b00001168d0920c459c71d0c169942b42c3f622100939c11b3f23f73160240010a018535a7b964364004a7d16d908801a3b524541f04229d3a741e19971a34d13b17840239e3c013610706146e19b58012e34345f64524a09600001168d, 0x7d609800001168d0920c459c71d0c16993f642b42c2213f23f700939c0240010a000320b6447b416035a7b964364006d04a7d16d908801a02b0963db03241466525a0945e92707e302d30a1075a512e1a53431f745419b58866c3803916b16ae, 0x42c2213f23f700939c0240010a000320b6447b416035a7b964364006d04a7d16d908801a0963db03241466569725a09439e5e96072707e302d0b630a2061075a512e1a51f745f45419b0c539124354d4c81620960000c43392425600c50000a5, 0x8802409656302b01168d0920c459c71d0c16993f642b42c2213f23f700939c3160010a000320b6441857b964004a7d101a3b524529b04241e3a734d13b71a40239e1f213646e06106100002b0982f901168d0920c459c71d0c16993f642b, 0xa016004a6d908801168d0920c459c02b2f909656306112002d1400c519b3db26702b0000010a000304a34f07e4f16c40cc6c64a90ab2314f20c500008802409656302b2f90010a000301168d0920c459c0613db1f24f126b6c60ab2314f2061, 0x20a0d20006ce3673666a85ef33478f5cc2730cb00000b27b0e91e22650337f56406ce3673666bf6416446a87317cc2e333f5634942000c95ef0be18878d4ba2b20be0007b156a2681e64ba0c90002d12d064e09600011e1633d2061000024001, 0x5cc2730cb0000337f57b80be0c90c90006ce36736627b6180e91e22656a80cb0c90d276e0c90000e91e22656ce7730d20d60d200000b0e92656ce3673666a82681862b213750773f6c56c31bf0152924b72007595ae7411154e50d60000c9530, 0x6416446a80d233f0d674b0d92942737411f556a7c77545b70d200000b0337f56436ce3673666a80e14f92f34ac37c2687740d90005cc58c2730d60000337f56436ce3673666a859277d29426875b2f35fe5a00d20006ce3673666a85ef33459a, 0xb0337f56406ce3673666bf6416446a872d33433f59229426875b5805fe19a27e0dc00000b0104260c96ce3673666bf6416447f51e764037f0c47b46436a861664e2c03770cb0d272d7320d60d90000104260c90337f56406ce3673666bf, 0x68368267e0106ce36736653f20716b5b74ac7541a24f40d60006ce3673666bf6416447f51e70104266436400d90dc3760d20d200000b0104260c90c40336ce3673666bf6416447f57b46a80d67325ef0d25902942737411f556a7c77545b70d2, 0x6a829429075b58558956374b7de2000634f575646e17f0630006ce3673666bf6416446a833433f59258075b0d600000b6ce3673666bf6416447f57eb01042668668568368267e0c91e76406a80d22907ac1f10d672d33433f5920d2000686685, 0x3e039c0876720fd3993a711e0613c003c2d818d64537f29e2d735a0960c925b0d219f7311252e30d60630d937856373b25f1dc5c666d0dd13306100074774459f0dd0006ce7de4944f456a1a20d90000337736ce3673666bf6416447f57b47b9, 0x3a20516ac1d343843a6993a80510006703d606300001042c1962e242d3f86e61950614122762773e606100000b0102e242d3f86e66fe22268668568368267e3c14260c40336ce3673666bf6416447f57b46436406a862469905b4030ca25e447, 0x1042642c0610420514122ad41306342e6740420000104260c41952766fe3a770e6266990630003c10104260c401d0fd6743c62e170e0ca69942b0510003c10104260c405101d67470e69941e04204200001042c3c14263db41267865b06366f, 0x64504a35a5e96d938330b2ef5e856b56d2833285f961c37a0420000104260c43c10426e806801d31570e42d6991fa06e0873f722040339e22125e17b11e11a41142b3d10fd1fc0513c03dd40e1991af3a741c03c03c0002792743f80510003c1, 0x7eb1e764037f6720104260337310422e30510d604200000b2e31257310336ce3673666a805129429026875b5855fe78f77f5a42d94e61a305100000b12573119f0104260336ce3673666a82e30be0d937856373973b1a325f5c64e677f051000, 0x5f635e6222c027c3535cf62127373b31456810906173258c26f0f64e60610007d10103db42656b59d79a12e19b45406100000b0337f56406ce3673666bf6416446a872d33433f59256b29030b0dc35a05100000b6ce3673666bf6416447f5645, 0x23664f47856d4945782a42901e643506300000b0104260c470e69942b7f56434392d864526c6260123f670f3154130420516ce3673666bf6416447eb1e764037f6720337b47b96a804a35a5e96d938330b3592bb2ef5e856d2830e75f937a61c, 0xb6ce36736664f6a82360630337f564347806e11156d4945782a42901e64350870007737a24c456322875c4d17b106e00000b0337f56436ce3673666a81aa73213223664f4780631117a24f117f19a16578d06300000b1326ce3673666a8732, 0x7b84ac09600000b0337737f56436406ce3673666a81c51114985ab16160849f0be0006ce3673666a87e61a549f59274129075b50009600000b0330637736ce3673666a823664f3f008714915f16177855e2465ab7e649f7a851d4e62ae087000, 0x2d86457eb1e76260126723db0337b964026c04205106106377308774b5ef77f09617f19a16504c1c511145f7d14de7392d959d49404200000b0337730103db4267f56406ce3673666a80960be73f6c31bf0152462927417444784f35007de290, 0x7737f56406ce3673666bf6416446a81b617f19a16537b04c7e811577f74905133f54925124e4b952e2865a87a805100000b6ce3673666a878b56c78d7aa75b05100000b0103154134260c470e6993f642b70f6ce3673666bf6416447f5643439, 0x56c76e5a475c78f37827b7de5760610006ce3673666a85c65a775c1e176e29456a08700000b6ce3673666a87397a828d2d074d56023b24e4bf0630000104266bf6416446a81ad0a24a54575f00640b17d15fa5fb5af3922d064e06100000b033, 0xf677f1150104260510c40336bf6416447f57b46430630875b71557de06e0f90630006ce3673666a80f677f1157490104260c461659a2c02731f57c75b708700000b0104260c40336ce3673666bf6416447f57b46436a806106308727313773b, 0x25f4f15630f973f75c5345a420a06e00000b6bf6416446a81ad0a27474a54572460644f106300000b0104260510337736ce3673666bf6416446a811577f0f614c15f74906125f2ae0631ad0a24a54577d106457106100000b6ce36736615f14c, 0x7de49420006e75c08704c04c0002006ce4943673666a81a25ef33475c4f878d75b08700000b0106ce3673662d956a7562685b75a41a306e0007730104266ce3673666a825f2ae2b206306e7de4942002fc7d21a24f829429078f06300000b2b2, 0x5314a918405100000b0104260336ce3673666a877305106106304c0674f127b1dc75b37b51d06e37877765974704c0000104260c40336ce3673666bf6416447f57b46a82e375c56a75476e74d5765155a82071ad53255615406e00000b7736ce, 0x72d7317321bb73464f1882360512941f574127317354d1f12172f528d4bf42710b14c5674f81097c76084a91840510007316ce3673666a872d73223618864f7341bb1aa1324351f126f2900f654d21b1752874bf42710b14e5684f82071091c3, 0x5f635e1bc6222c03535cf6212731373140610e91095680630006ce3673666a84ae14e4bf4e44e324006100000b0336ce3673666a804c1aa72d73173213264f23647878e4f17de4941042000514b775c2ae2b25a004c0006ce3673666a81321aa, 0x6446a856359d5d728373b33f5cb06300000b6d93f642b70f01042606316619b05105100000b3f642b70f7316ce3673666a872d73223664f1321aa35930b6bf6416447f57eb1e764037f1780104260c44390337b46434f150f2837e65f937a61c, 0x61d2dd5ae4e611506e00000b2ef3590103154136ce3673666bf6416447f57eb1e764037f6723db4260c40337b46a873f73973b1a31c54f150f2831a55f937a29961c5f635e62235361e6213145ae7541153135dd4e60cb12506700000b6bf641, 0x2c014010d76e74421b4ea7c735251c0870000104260c470e6996260122ef4392bb35919942b19542c3f62213c211b3c031542d6726ce3673666a85f937a61c5f635e6222c035361e6213141d906e5cf7474a54ea14006e0006ce367366125318, 0x6bf6416446434392d864537f42b19542c30b6d92bb6260122ef0633593f61fe2213c211a39e22440219911b3c070f3151da7eb1e76727b46a806e28322d0f94f13f053a6c56c31bf1d629262a4b735835608762261035206e0006ce3673666a8, 0x51550d31306100000b0104266993f642b6ce3673666c51bf01529251506111507d14045601500000b6a856d4f14f36c57445000f62994b508700062235e61c37a5f915128362047105705700000b6ce3673667f56400330104260c470e699, 0x3f23c24211fe11b11a65e3c039e65f22466140244004204c04a35a5e96d97d138330b3592bb2ef5e805106319b06706e1922731370572c035361e0872835f937a61c5f635e6213140151c550f2991a51bc0617a874b7820657497d84ae125015, 0x3f403505f6e011e67222402d6ac09966042165f65e01000003c0104260c40336ce3673666bf6416447f57b46436406a867770e11269943962642b3f61352d80120323db66564567241e3a717837f1e724a7eb6ac19919542c31522170f41342d, 0x2ad2833a55ea01030b5aa01000001168d0920c459c71d42c0c16993f642b04a02b01e69739901a31671a2213f739e02300939c11b1993c03f20240010a018535a34f07e06d6d90e710741f2ad2833a53b75ea01030b5aa01500001003c01542e, 0x41f02103503c10f04245f0100000a504204200020d21021264504200002400106d08859d0a06430110a356b26c03c00012e0350350000c459c3db79a1f245403500001168d0920c459c71d0c169942b0090240010a018535a04a34f07e06d41e, 0x39907c27826101025a5e960727030a2835a541e34301000001501168d0920c459c71d42c0c16993f642b04a02b01e69739901a31671a2213f739e02300939c11b1993c00b63f20240010a018535a7b964006d7d108859d01034d3b74022ad136, 0x50a45d0770150000a50ea0350000a51e202b0002eb0b402400106d04a6d901168d0920c459c71d0c16993f642b25a1076074b720601500001168d0920c459c01a2e171d0c16993f642b42c2213f20240010a018535a06d04a6d908802b01e697, 0xa000379804a34f07e5740ae7c90337300b401168d0920c459c71d0c169942b01a2e142c3f622100939c11b3f23f731616018535a7b96d901e69739939e19907c71a0233c02611740154c01d722615729a4f402b26503527c35c5b35d035412e, 0x2b06075f020604c1d722615729a5b34f424002b03535c5d30783104830510007301bd28d7f604c00073003c1bd4c028d2b07f60420002eb32c7980ae7c97300b41d722615729a4f402b26503535c5a030f35b03c00008802400106d0102eb32c, 0x5105722d5ea24a5354c112e0100002eb0b434f07e6d90c459c4b708410712002d05700001100108804a6d90240a006d34f07e1600030100150422eb32c7980ae7c97300b468d0920c459c01a2e171d0c16993f642b42c2213f70091857d12b9, 0x71d0c169942b3f601042d68111d2230ca0010a035a5e718564006d2ee1065ea4dc24a3115450150000240010a000316035a64004a34f07e06d6d908801168d0920c459c71d0c16993f642b01a2e142c00922139c3f73f20100b42eb033015042, 0x234a814d2c94cd01500008802400106d2eb32c0ae04a34f07e7c90b401001168d0920c459c71d0c16993f642b42d2233f36810ca0a00031850154c01d715729a4f42655b32294b708412201500004a34f07e0240332eb0b401168d0920c459c, 0x5e1cc02300001168d0920c459c71d0c169942b3f601042d68111d3160ca0240010a000316018504a34f07e06d6d908801a0b42eb7c90ae32c0152bb2b060704c2ee1d703c2261571c901e26329a5b303741f4f424039939e27d02b0b7719, 0x4f47687545b604200001168d0920c459c71d0c169942b3f60100ca04a60722d0240010a000320b6447b47e301a27001542d2233f36811857b964006d7d10882260371c97a45ef23a5601223b504b45f3db03253512d02502d0250000a56db037, 0x2f22091ac0630630000a52da0630000a57d706100064364007e0920c459c53e2962091ac04b2e63b428c5a514d0512c86c416233905f4e604b0003ac51b05f0000a50510510000ac7457422177824fa0510002915b625404b00002b30d255, 0x30d2552962091ac4f50250001bd28d4e506500001168d0920c459c01a04a6d92bb02508802400106d32c0a02701602b001571d0c169942b3f60100ca00320b64464034f07e0d71d71bd28d04204b0982dc2472343ab0610634bb2311625a7042, 0x1bd28d53e06e0002bc16d1574f80670000a57e70420000240010a000320b6447b401168d0920c459c01a04a6d92bb7e32701602b071d0c169942b3f60100ca64034f07e06d08802504220823718f06553454105e7a45ef0fa2474ba56002b, 0x1861bd28d0877687545b607c0004f47be08700023e18f1d70425307a45ef07807d0002e60b72bc16d1574f47be07c0000240010880150230a000316004a34f07e6d90112b002521908021f04206706e4ba23e5307a45ef0780250000a523c078, 0x34f5c65cc31c31831d60e09900002501501001168d0920c459c71d0c16993f642b42d2233f30240010a000316018504a34f6d91bd28d07d0ad7a45ef5c65cc31c31831d60e09600028d1bd7687542c55b627207d00006d0b72e607c07d268, 0x1168d0920c459c71d0c16993f642b42d2233f318504a34f07e0990a30b131c0be5b31a709900034f31c31831d60e0be00002501501168d0920c459c01042d0240010a000320b64418506d08871d0c169942b59d2ee1e55cb0b10000a52150a3, 0x9948c1d50240010a00030150ad5ef7a409608804a34f07e07c02301168d0920c459c71d0c169942b3f60100ca16006d7d16d931c5bd4e35b318709430d1f266506124558c19c41f27c0c90000240010a00030150ad5ef7a4096025088023010, 0x1e34d3e258a40d3a62ad06b0000990240010a00030150ad5ef7a409602501168d0920c459c71d0c169942b01042d31642c3f60ca20b64416018535a64004a34f07e06d6d90880780c959d52d2ee2725ea1e55f95b37eb24a06b22954106b000, 0x1577544ba02b30d0422550991165b67a45ef1d548c11f06b0007a826f4f509900002501501001168d0920c459c71d0c16993f642b42d2233f36810863160240010a000320b64418506d04a6d90880ad7a409948c06b0be59d2ee6071e525a6ec, 0x6993f642b42d2233f368111d20b64435a5e71854f65755681d52f20047722960ab0b15ae0c94c21223182ee2e809d20861d1e55f94dc6293890b10000ac64d0c90002723b45aa0960000240010880150230a000304a34f07e06d07c09606b768, 0x1168d0920c459c04a6d902400106d0a064316001502506b2c009634f07e1842650037540990b148c09812a31a4f50b10000240010a000304a34f07e06b18426575401168d0920c459c6d906d6431600150252c009609976804301071d0c1, 0x4f556774b0100006ce7a472e1846065a47bc26801e00001168d0920c459c04a6d902400106d0a064316001502506b2c009634f07e26501071d0c16993f642b42d2233f30031850880b10ad1a25ef0877c02901e80be59d5852ee01e60725a010, 0xd007b16a20b64421104401168d0920502f110e2080b046f0d11004622f201500002401168d0920c459c04a0010886d934f0a006d07e64064316000320b64401502506b2651842c004309601015c7857a433f0a201e5d047445a75428d12a23e, 0x3660982dc2f222b4f619f0f256807c7a40610ad37c01e0002f22dc0982651844f60150000c459c1873db01626701100001168d0920c459c71d0c169942b02401000d6ce3012530c60d020b6440151f40646b401000002401000d2530c6005301, 0x156c97ef1312ff7bb1601912720150002111cb04a34f07e36736603f6d90882262190a016027201501e05e02353404c0150000150a03673660982dc2f222b2260a301e0b70354ba0631bd4bb02423101e0005b62651844f60240000150a0367, 0x10707e02d36712036652d03f01500021902504a00108834f07e36736603f1274b70570630722370234b80a305000002530100d0a40250002f221903f4b72082372660250250000a530e0250002190982111cb04a0886d934f07e36736603f32c, 0x52d04d23302321f04206716023a2720ad75405006b48c53c28d09919f06406b0006ce76836736637c26f53c1d51bd4f619f06406b0000a51c80640006ce3673660b726507d4ba0500000a504d04d0000c459c21901505007b04a0010886d934f, 0xad0931a27a45ef31c4f855323e19f4cb0cb1f20d21701cd45f4f60d325811031a50e7b65bd0d20000a523d0d30000ad1a24af0d32580d20003ac7e50cb0006ce3673660b726506e4ba0b10000c459c10712002d06d0000886ce36736603f1f0, 0x59c01503f05706b06d1270380881f408003621f0422440670a00236401602720b137c0d20ad0931871a27a45ef31c1f24f855319f0d325605f0d200003f4f60d311031a4627b60555bd0d300002d6ce0a07b964006734f36736603f0c459c37c, 0xd20000886ce36736603f0ba0366c97ef1312ff7bb32c16019127206b0006ce05700d0a40570006ce36736603f0150c459c04a08805706b06d0381270d24b707220823718f0234b92562664c81bd1907c11c92554ba0570006ce36736604a0c4, 0xd21470d36075ea1e55f935925a3537eb37a01c61e61c5f641f59a35e2de6215c61d52e04f642c5c73083285bb56b26d0d20002061e04110d30000c459c2721593f568d71d0c169940401a1cb04a34f31c0be5b34022c422f60f60731e25a695, 0x4a34f3673667a45ef14727c0d359a60737635361e2de5b72092314bb0d300002b6ce0230370ad0500500000100c459c0571cb6ce06b0a01602727b418535a1593f568d71d0c169940401a04a34f08836736603f19137c2680ad7a45ef1e819f, 0x6ce3673667a45ef11f7720d20000c459c0571cb6ce06b0a01602727b41593f568d71d0c169904a34f0883673660150d202b2650507a45ef0d34ab31c5b31bd06e2912090500002650b702b59c1cb6ce06b0a01602726436401594043f501a68d, 0x7d0436432c01841bd0ab08802364068d71d0c169940404a34f1f403f06d10520815c0d305f4d645845902d3c104909d25822d51f5a55ea1e55f91f21a54555070cf2995970490000ac0d30d30006ce3673666a87447410e91091255680d3000, 0x502902960ab26f0350877681577540d21161bd07d0241842c06c40047720494c25c320833905f51f02d3c11a57e922d5075ea1e55f92990f341f0490000106ce3673660c459c0571cb06b0a016027203529008775476826f7720046c41593f5, 0x4ac1842c004305f0c902d3c109d10722d51f4d65ea1e55f91cd5072990f341f0c90006ce36736637c26f7547680244f61bd19f0640cf0000c459c0571cb06b6ce0880230a01602726436401593f568d71d0c169940404a34f36736603f01532c, 0x156ce36736604921f0420c459c0571cb06b0880230800670b12440a01602720ad76875437c26f0cf7720c90c90006ce36736674b26f0ab2900c459c0571cb06b0a01602726436401593f568d71d0c169940404a34f03f0151d578563453e4c2, 0x490006ce36736628d02315775409925518407c4ba0d60006ce0ad0871a20cf00048c2f902b0b72654bc0c900026f12a0500000c459c0571cb06b6ce0880230a016027236736601504908021f0420670b10c91a205029026f7cf7ab0d2049000, 0x1570500000c96ce36736605048c2f97301607f61844440430d600431a23e0a245a0500000a51280d60000c459c0571cb6ce06b0a01602721593f50883673660150492f948c7c00500c90cf7687540d65b61840434f500474b31a5670a223e45a, 0x3f59c02b26503535c5b704c1ea5d03761ac74b1f75600dc0006ce36736603f2eb32c7985747300b434f28d7a826f1341d74444fa78a5753ab1571c95b316202b2294cd4bd14d05f0d90006ce3673667982eb0b408803f0c905028d0991d729a, 0x330ae57479832c0500d90dc5750d22960ab0e41bd04c0244c218404378500477214d0d305f4f445902d3c11570f409d10755d51f0771664550240006ce36736603f2eb32c0ae0b41d71574f429a0e40006ce3673667987306436400c43f568d, 0x4d649818901500072b2fa05700030103f0492534b709b72b2fa1ac0500000720364b70490000a01420430006ce0246d904a1cb00d0a40240006ce36736603f0150c459c1f40571cb15904a0883f534f68d06b0a06401607b42720490b47302eb, 0x2140a904921126e08d29314b0702680e00ba0976c91867bb1912e60c87b464364078f1bd1810c459c4d65aa1b83b40b202d5591582714d004300000d2530d00c602400001502407e08d34f04a07b1cb04330103f0492530c616a05008021f057, 0x1664818a3a850f27418e57101600002473e0360722140a904921126e08d0ba0971392e30c80e364029314b07028d6c95fe78f1861815af23124c09b4de14d05f09d0000a50ec09b0000c459c3b42c05dd5250161a507700001502473e036072, 0x2680ba0971810c459c6c926e78f5fe64064308d7b47bb0e30e01391912e31a70430776163760167d12ea31a4f24701e301600001002473e0360722140a904921129314b07026826e08d0e00ba0976c91867bb1910e36436400c459c09d68d059, 0x3660480800cc6c46c61900d72f90980c90c52e60cf0770001310a004300001502473e0720ba0362140a904914b2112930970702681860160606402500b90f172c7847680a60e232d01600001502473e0360722140a904921129314b0701bd186, 0x3a80cc0000e612241d0cc0000100c459c02f27502069963b41f3c10191120c50000111f20b24f10b20000111f200104316004a34f07e3673666d96c407709d4f312011002d0c51400b20006c66c44f35001100ab26b09d00000104a34f07e367, 0x2ad1993e50d70000100c441f0010437b418501159c41d2792ad28342d3f341c1e51fe03456100f1771b03e40d70000100010431850110c467169921a1ae66b3a80d200001000104318504a6d90110c412002d0e70c50cc05667169921a1ae66b, 0x64304a34f07e36736603f5e92700bf5aa0d900002102d0010437b964364004a7d16d90881df6fb4142841ff5e90c02a10fa1c545f2580c000001002d04a7d10111f20cc2ea0c459c0c50d268d71d01a0563c10c169941f0d734d3e213d41c399, 0x68d71d01a27a01c0093c10c111269901941e00900001002d01501600104a34f07e36736603f08859d0431850110c459c68d71d01a27a01c3c10c13a76ff6fb39e69e0d932340203425d42d40e4012e205d70b03b42c0093e000900001a001043, 0x5aa1c526c0c000038559c40440239525e39e4013ca13b03b00001006927a38506841e42c41203a03a00001059c6ff6fb39e3953f84022e232342c06802d00001001601500104a34f07e36736603f08859d0b20cc0110c459c02d0140d70c03f5, 0x64364007e3673663b42710bf01e45f6451587eb5762092314c802d00004a6d900104316027c02108802334f07e36736603f59d1857b96436407d159c71d01c0d902d03a32303b1df1270c03b42710bf01e45f6451587eb5762092314c801c000, 0x4370be01c00001601500104a34f07e36736603f08859d0b20cc6d90c400901109402166559c66766966a01c3f51df12706904316027c1f20237b96436407d169f6fb02d5aa50f1c51cf1ee45f03a6452a118c3a702d00015b1d03c003a0007b9, 0x3e41b002100001001100909401601500104a34f07e36736603f08859d0b20cc02304316018535a7b96436407d16d90c459c02127c66566706966966a01c3f51df12702d4142847df5e92a11c53b427101e45f03815a10f37c3d10ad0cf2e21e8, 0x2a0ff41c3e41af02a0000110c43bd65002a41c02a00009505402a02a00005867f03b00001002027503a42c31542d05d1972793a603a0000102771953e403a0000010c459c00f02f0d268d71d01a1990c169941f0212ad41d3e51b202d00041c, 0x7e36736603f08859d04318569f0201993a728241d32339935927535a41c1af0193dc3a563806831511a05b28142d5f902937a4a55140040d84a14d92370040000ff65003a0000c459c27569941f63b02069f03a3993a76ff28241d3e532303b]
private def c_0_9 : List Nat := [0x8859d02d27569941f63b02069f0090b20cc0111f204335a5e71857b96436407d10d902a1991cf3993a750f4544792820bf15841d64532337f15b03b03a0043a63dd6730864533a542c4121962810f051450b0da00400001059c0d900104a34f, 0x3f56fb0b600939e2e23d142c11a00900001001501600104a34f07e36736603f08859d0c459c01c02d69f27563b0043f56fb0b639e0092e23d142c11a0040003d20090090000583a043d00900001001c0c459c01601500104a34f07e36736603f, 0x59d0111f20040480ad31c0800b20cc0b04b76c404316018535a7b96436407d16d90c459c02d27569963b41f0090d935935302a60f1cf31e4540c503b1581e026b5ea1e55f92311531564a537a6c844f61c5f642c35e31462101c00001059c69f, 0xd70040000ac01c01c00000a0dd01c00001600104316064304a34f07e36736603f7d16d90880150110c459c59d1f20b20cc2ea0040806c60480b032c2184b701c27c1df0873f53b409657826c00400001001501600104a34f07e36736603f088, 0x5ef76d07d0640290000111f204a7d10a22ea4710cc01c00001600104316064004a34f07e36736603f6d90880150040b47302eb0337c95747984c032c03c0e41d702b0b726503527c2261571c935c0c95d01f756c16274b4cd29c34914d01c05f, 0x31e0c502a00001600104364001164304a34f07e0040e33673667ef01503f08859d1f21600c459c2ff0ba7bb6c903632c1913b450f1cf1cd1a57b41857d16d90cc2ea02974b59a4ab7e35dd35302a31c02f60f31e02a0003673665047c119f58c, 0x1544b23f502d0000160010436400110c459c04a6d934f07e36736603f6430047ef1600882ff0ba7bb6c903632c1910960e301559d1f23b450f18a1cd1a50727b47d102a4f34712037b31102dc0a25dd76d31a31c59a1bd7e35bd3537b660f120, 0x59d1f23b450f18a1cd1a521c2e630d0727d14ab58c5dd19f05e31c47402d0494550d15bd1bd31a2dc4f356c1df2313f54bb2c002a00000104364001118a1cd1f21607b904a34f07e36736603f0c459c1200cc3c14f31702dc31a1bd5bd4e30d1, 0x6d934f07e36736603f0436406431600040ba0362ff7ef7bb0e36c932c59d1911f23b450f1a51cd01c02902a00400001600104a34f07e36736674b7a81ac02a0436400110c459c6d903f6430047ef1600882ff0ba7bb6c903632c1910960e3015, 0x3801600001009205968d68e40c66a27572901f18727408967d3f50694114171a90280150000c459c01100464420b3663010603676400020a00bd73e0720ba0360a42141cb2fb0a92504f308c0977845aa0040000110c459c01501604a001088, 0x254b60507ee32f21f53c02d00000630700d0a40f102d00030106000d64073e0720ba0360a40c72141cb2932fb0a92504f30700b978476826872c0a632d0e202a0002fb01c0280290003220c625302800000d0a401c0000ba09800d02421107b, 0x7f1a81007d108b49b04804103a0007035130480000100922d505940c6d527449703a00003f0250720360492140a902500001c00525302407b02512716a05050008021f75805749802500020b64400401502d6402c17842db0f101c2c602407b, 0x2d00002a02d20b64403f0040920252111cb1812930740f100d5aa0700a97b312f1107680726c948426818628d09d1ac64064308d7b978f4c20e024f0c80912c953e2e603a1840250000100040925aa50f5dd2bd18a1870cb0452ca45c03a59c, 0x720366c91cb07464064308d7b420378f4f20a90e024f0c80917ba20923124c53e2e623511014d05f18434108b47009f07a6167e24aa4ce2c30475250250000290160252f21d56c402a03f00521175002d1c70494b91be20849803a0000a514a, 0x303f08d04a6d900409268d01501359c0b42eb0844b71230250000160250b400c2eb03a30121103f4b752d1c70160002eb0b400d01c73e0740970a903a00001602900409268d01501359c02a20b6440256c41d57852f231a03a00d01c6340b9, 0x4bc18421f23a0ad76875402d53c0497c026f7a859d2e704d0670b120b64464364034f1305c35922ce29b6dc50502d0007a826f4fa0490001d502d02d00001600104300320b64403f6436400880040150921bd2d35c34eb0a7048000016001043, 0x6723a0ad2e74cb04852f53c15c28d4bc02d4eb2d52ce6455ea3613912ec60f2cf3797137154463f461c06c4232be4673fa24b02d00001600104308d04a6d900409268d01501316014000303f08859c12352d04209a02502324404821952f15c, 0x8800104a6d900409268d01501359c09a02502304300303f08d52d21924404852f4b915c04800001001608800104a6d900409268d01501359c09a02502304300303f16035a7b908d64364034f0460590c112314314052d59d04d21921f042244, 0x425ef16253c5320ad46128d1847c175409f0526341d82af1cd4af1300f35d056b2d56453912cf37942961c30a2be71604d00001600104300302d12708804a6d900409268d01501359c09a02502303f08d2190a30634b74b823704900002d016, 0x3804d1d505546220815c1100504b707809b74b4fa0250000a541605000001001604a6d900104316000401559c04831900302d12708809268d01309a02502320b6447b403f35a08d6436407d134f0460384b920815c1100d34b731a07808021f, 0x1600104364000409200320b6442d31bd48c1d503f16008d64304a6d908868d01501359c4d61305c35d03197a45ef08e0785a51d73071c922b55302d00001600104300320b64403f16008d04a7d16d900401559c09202502d127048319049, 0x2d0000a50480480000ac0e504800001600104300320b64400409205548c1d516008d01559c02d0b403802b30d25522b1904747681ac09004802d0000a52270480000880010720b402304308d18f0032371bd48c1d51c21c92961ac4ba7c1038, 0x16035a08d64364004a34f08800409268d01504659c0590c11d548c1bd0552d302d2dc21922622b32c1d72f054153404818f24705e7a45ef4004ba2651841904741ac0900b55541e87eb64524d24824b61558f3fa1ed2e25077173fb1ca22202e, 0x480982f22dc22b21900320b64403f64364004a34f08800409268d01501359c4d613015a5a55353022474ce04d0000010430036c674b7cf5a704900002d01600104300308d0880720b42082370234dd0a304800001001600104300320b64403f, 0x5c65a775404d2d564501407a30245657819e29725241b2a101400001604a6d900104316000401559c02d00321908803f2260481d728d4dd15c5c631908d0982f22dc22b4bb18402534f09268d0132af55401420101400001600104308d7c92e6, 0x16004a34f00401559c09268d0145ef0ad7542c50492012e709f5524640900140007035c104900001001600104308d09800321908803f2260481d728d2e62f22dc22b4bb02d32c2684dd15c0497c17c964364004a7d16d900409268d01504659c, 0xab23127f04d2320492016c60ad1552e74d64af4cb18a1870140000a574e04d00001600104300321908803f2260481d728d2f202d4dd01429605101400001600104308d7c92e600321908803f2260481d728d0982f22dc22b02d02520b6447b4, 0x7b416064364004a34f00409268d01501359c2311622c50492013761555544d64af19f09018a0bb0cb04d00001600104300321908803f2260481d728d32c09808d2f22dc22b02d02520b6447b464364004a34f00409268d01501301e2e67c9014, 0x22b02d16004a6d900401559c0146c97bb7ef1910632e604d4dd4bb15c7c174b5c60503190140000a50500500000ac43505000001600104308d0980030880147bb7ef03f21932c2260481d72686c91912e60630e328d2f22dc22b02d02520b644, 0x160010430035ef02520b6447b416004a34f00401559c09268d7542c50492012e709f55246409004800002d01600104300303f0882192260481d728d01414d2c94dd01400001600104300321908803f2260481d728d26832c09808d2f22dc, 0x308d02d0144dd15c5375ef1100d314d20803f4bf0480b12684bb18408832c4f47c90ad0e36402f931a6c97c105f02520b6447b416064304a7d134f6d900401509268d4ce4cb37604535454804946346807a0b345604d16904500070352804d, 0x2e37d7ef6455dd30904500001600102d4dd14d20804300303f4bf26808832c01415c31a08d0d311002520b6447b464364004a7d134f00409268d01501359c0b14bb5371845ef0484f47c90ad0450ed54837609f2af45604e045000016001043, 0x4909f04500001001600102d4dd14d20804300303f4bf08832c01415c31a08d0d311002520b6447b416064364004a7d134f6d900409268d01504659c0452962090512c82322c50496c405f20137609f33c7e34004cb4563532042e716861e446, 0x59c09268d0452eb03621f0425375ef0ad7545ae0492012e709f55246409004500002d0160010430030144dd15c31a08d0d314d1102f920820b6447b403f16004a6d908800401559c09268d32c4bf26804502b30d2555684f43190907545c6459, 0x3025e946445676d24d1690a746904d0b304800001600104300303f64364004a7d134f08800409268d01501359c37609f4ce2af45604e04e0000802eb03606704800001600104308d02d4dd15c0d311001402500320b6447b416004a34f004015, 0x4f404500001600104504804300302d0144dd15c1c95375ef15716d2bc31a08d0d314d1102f920802520b6447b403f1607b964364004a7d134f6d908800409268d0150461500375a430d6c90e306e7c118405f04e54804922a0ed4004ce23007a, 0x4af0510510003ac4a605100001600104300304523123702d20b6447b403f08d64300409268d0150137307ef7f60ee0494d615505000002b0b72654bc04e00018419f5a128c04800002d01600104308d4dd1100452bc16d1570487c97f6265184, 0x5dd0a71a84d646b18a0b30cb04d35405100001600104308d02d0030450ab2311622c80140882bc1c95377a415705015028c1840370e37bb2e630d03f5a416d2c923702520b6447b464364004a34f00409268d0150135ae0492013761555544d6, 0x104300303f0881d75a421f7a45370520000500160010430030450ab2311622c82c923701402d20b64403f1607b908d64364004a7d134f6d908800401559c0922bc16d1571c95377857a41500372e628c0ba7bb0e318405107f307474525, 0x8d6436d968d04659c4f430d2e64650900b304d6c40e36c600a45757825429b5c641b19e2a125200a00000a00b0e100a00001600104308d7684f42e600320b64400401564030764304a34f6d959c0927ab5250ba18a58c0cb7dc3541a804d04d, 0x7f3070522681864f400a30d2e61304657dc09031a5c658c0780ba3e300b0f36c425245719e00a0000ac32b00b00001001600104364000409200304523703f4d62d564504a7d17b946b20b64401530707f7680500ab2311622c82c901402d160, 0x320b6447b403f16064364004a34f6d900409268d01501304523723100a0493761557e34d63532d561e64537d00a00001600104308d02d0140030452311620ab2c804804e05105023720b64416064364004a7d16d900409268d01501359c768, 0x2ce6453912cf37d66c00b4290454e14da2f915c14d0d32c80764fa5c95ef1626c46343197ba0642af4af1cd04800001000409268d0150463f442902501600104318504a6d922e2303fb2e27163fa2200450007036e000b00001002d016001043, 0x1600104300320b6447b416035a64364000409268d0150462d52ce6453912cf37d66c00b0454e104d00001001600104300300a26f7a828d02d20b6447b403f16035a7b908d64364004a7d134f6d908800409268d01504659c0590c14d646b2d5, 0x2535a04a7d100409268d0150460590c166c05105345606a05220140024305100079959d4b305200002d00409268d01504600b4e10510006ce3673660877687545db09919f05000000104308d0032440b407203f08803753403700001000a02d, 0x5237d66c24305355545909005100000104364316036100320b64435a6403916156ae3806ad6b105200001600104300320b64416035a6436400513915f76ae3806ad6b105100001001600104300320b6447b47e300a7a826f78a08d02d01404e, 0x18f02304e32c13404d0375ef78a7c005030d28c1c21841c94be0516455e97eb35304561e2af05319345967b09027458d04800001001600104308d02d01428c18430d00300a7a820b6447b416035a64300409268d01504659c0590c1361051045, 0x8d64004a7d134f6d90040150920590c168d6455e97eb2d535304561e4d65bb05318f1c23094562557152af1b705000001001600104300300a26f7a828d01402d20b64403f16008d04a34f6d908800401559c0920590c10480720b4208237244, 0x3d0db03d00001600104300379875420923105005200a7a828d01403f7b908d64004a7d134f6d900409268d01504607220818f1c204d2555bb3023032af44640f4290170ce1b703003000001001600104300300a7a828d01420b64403f160, 0x1504659c04d2cf2f90455c931958c55302b03d00001001600104300300a28d02d20b6447b403f35a7b964304a7d16d908800409268d01504659c0590c10487987542092315a47a405005237d66c0304d646b2cf00b0454da5c903d31f1f3030, 0x3f16008d64004a34f6d908800409268d01504659c7987542095a47a45ef03d5bb5c330230331901d55358d02b03d00001600104300308800a28d03f7987545a45ef7a420920b6447b464305237d35a66c26f01402d16008d04a6d900409268d, 0x4800001600104364300409268d01501359c03013003d35a05237900320b6447b437d66c16036100a26f02d08d64004a34f6d90462ce04d2cf61c2f915c4293f40455c91d83195cd2652be58f7163a302d00001605200104300300a26f28d014, 0x59c13000300a28d01403f08d04a6d908803d02d5d05c30487a45ef3190720b42082375db11330d0511c201400001600104364300409268d01501359c03013000300a28d01403f16008d04a6d90885d05c305e7a45ef3195db07830d4bf5531c9, 0x1001600104300300a28d02503f16035a08d64364004a6d908800409268d01504601359c0301300146455e92d50455d05c37a45ef31908e0785a553530920e4464000262302e23fa71620f01400000409268d015013016001043643160030148, 0x6455e937f7eb35904520422e23044601d40f3fb3c83ff2ec2782e205c5f93a67163fa37a1971982211fb61c5f602e39a41935e0ba6c913e34055719130d01400001600104300320b64403f64000401500a28d01411073076830704d5bb00a000, 0x64b01d5c67a434056a3fe07203624b4c101d00005200104300303f0885ef16256a4c20720362434c101d00001000409268d01504601604a02500104300303f59c6d901300a12308859d20140064316032a14320b64418535a08d64034f0590c1, 0x2ec2782e205c5f93a63fa37a1975f661c02e35e7bb62101425c02d00001600104364300401559c04a6d909268d01300a12308800303f5c30a702520b6447b435a08d6400461107302dc76830759d50e5bb20104e26818628d40001405237d379, 0x2f202e4a95c66c63407cf3fe07224b4c102e0000ac13302e00001000409268d01504601604a02500104300303f59c6d901300a12308859d20140018626820b64416018535a08d64034f0590c16455e937f7eb35935304520422e23044640f3fb, 0x495c67542092315ef74b15056a30d0366c94bb4c17c124d2f254802d00000409268d01504640001600104300328d1bd18626801d64359c04a6d901300a12308803f5c30a716014020b6447b435a08d05237d37904964b2092310654c2184219, 0x16004a6d909268d01300a12308800303f5c332a08d1bd28d02d7f62651840d602d00001600104300328d1bd26801d64300401559c04a6d909268d01300a12308803f5c30a716014002520b6447b408d04659d20140002d05202e37d2082f915c, 0x1c94cd03d00000104300303f08805e0ef5a403000002d01d01600104364300401559c04a6d909268d01300a12308800303f5c30a716032a14008d0b42eb7c97981b50e44eb1d75db02b2652c91c91344bb02e00001d01600104364300401559c, 0x64300401559c16004a6d909268d01300a12308800303f5c332a14008d2082370374e57a45ef1d548c58c22b06103d00002e02d01600104364300401559c04a6d909268d01300a12308800303f5c30a716014008d02b7bb0234eb4ba208237226, 0x4cb30d01d00001600104300302d03f64300401559c04a6d909268d01300a1230885c30a702e0304eb0375ef7a423720802559d20101d16032a14014308d34f03d2651845c61d548c22b4a958c0383d72262e74cb03d00003d02d01d016001043, 0xa301d04503855304e1c91e801454105224301400000104300308d02b30d1e808704500001600104300302d03f64300401559c04a6d909268d01300a1230885c30a702e0304eb0375ef7a402559d20101d16032a14014308d34f1577542e75db, 0x59c04a6d968d01300a1230467a45ef5c95c62cf02d00001401600104300308d7ef03301d00000401559c01604a6d909268d01300a12302500104300303f16008d6430880465c332a0a702d02e59d2014000304eb07220824403732c7a45ef03d, 0x1001600104308d00303f00401559c04a6d909268d01300a12308859d0460252014006400142d55ea2ec44620402d0ad0e35a41867156435dd5251a802e00001001600104300320b6447b46436400040920142d564505237d35a66c484015, 0x59d02e2012ec0ef7681577542e74004460494cb20428d04202d5340040000100160010436436400040920142d564505237d5ea00320b64448401559c04a6d968d01300a1230257b403f08804659d2012ec40044620402d7ba02e30730304902e, 0x42e6ec2d604f2d843643734d0140000920c459c0090202d801400001000404a6402d52b85ea00a00001000409268d01559c01304601604a0010880436d934f64064308d16000320b03f6447b402500a1231431400144842d56455ea05237d01d, 0x7e08d34f7ee26918932f0a004a1be2110282530d04fc07b0800b04c42c12c224177d79475253701d0000100046ce7f500d64335a18504a6d900a0920c459c0143cd6455e904f2d72bb43742d43642c01b34d4530160000100040920c459c014, 0x71159c2fd6bb5a72094c22f27b608b38103e06242902d00000473803620b64475a74b7b32f24c824120954902571159c2fd0c46bb21d04909f45608b38103e0624290280000100047380f46b45e55f83810c30400c127503e08a429025000016, 0x2113702c63047ee26918932f32731273842515214f02802d72e7857b37b61ac4c202e02571159c6bb08b38103e0624290280000a579502e0000040ba25f6c95fe0050292c63043271524256ce04473831220b6443702110083750a90726c7025, 0x3c14e63cd2b001b0096ec08108f4145e926203000001d02802e00000401002804a0016d904364335a18500a0920140c46455e959c2d73cd42c04f2bb43742d01b43645334d0280000046c90360ba07220b64402925f5fe0a96ce375008005044, 0x1bd28d03071159c0c46bb09227f2b82b36073531a160f4292e903000000404a34f07e7bb0880010ba6c903603f32c2ff1912e60e31570721d728d0431606436407547680ef6d902e0152723b40c40115705a51f71a54ab4af50f16233912d180, 0x402e20b6440ba6c903002925f5fe0a96ce3750080050442113702c63043273120664251525fd12c72e00775a58502d0257a82fd7b378a2f22094c80250000100046c90360ba07220b64403f04a0010886d934f7681577540431d71607b4, 0x79454d08b38103e06242903300000471159c6bb16f1a44c45802f108b38103e06242903000000426f7a871159c6bb00d6ce04473802925f02407b00516a21120b64472b72c72e75a0c24984c475021921f50054d2f97b608b38103e06242902d, 0x402925f02407b00d00516a03f7a826f02d0335006c47852f27502a51244982fa20921f5f553575203300000402d7a871159c6bb00d6ce04473802925f02407b00516a21120b6442f90987702a549f2371620304980804c410e2c124177d, 0x6f0710317947525f50310007035c003800000401071159c0c46bb21d28a6ce2852ed6b47172ba03700001071159c0c46bb21d02f03702f00070369d03700000400d6ce04473802925f02407b00516a21120b64475875008203020823749f030, 0x20b6440082fd04473807902e03f1244fc7570314462fe60c2f736362c2895756370385a579432a56803700000401002f59c0c47116bb09227441b21d01300d6ce07e34f04473802925f02407b00516a21100620b64403f0373815ed2a1038637, 0x19367b27441b02f1030376c40806c60b01c04c410e5002c12a02c22410ab77d79475254d53708b0552df6b45f838147447d2b12aa03e28f0eb4e703700000401059c0c409202500d6ce07e34f02925f02407b00516a0061f619367b7116bb21d, 0x20b64400d0082fd03302925f02407b00516a2110300372f948c7704fc0800b026b4c42312c176177d03700001000402e02520b64400d0082fd03371159c0c46bb21d0130920596ce07e07973634f04473802925f02407b00516a3702110061f6, 0x2063b2bb00902000002520b64400d0246ce37504428a7380050f46b438103360a35735663600500035135262703300000402902525f02407b00d00516a21100802e20b6442fd03303772b72e00775a0c25a74c420921953700500000402e025, 0x39810200e00000401004a6d90200270150c404f2bb43734d1b24361951a60c111469963b05b42d3973a52772764114140863a639800e00e0000ac00e00e00009c00e00e0000100150116956ec42940f0591936533a80270270000040150c4275, 0x6bb21d0922602746ca56367b19e01a02000070367901a00001000471159c0c46bb21d0010a018501742940f44604f4517177163160170000100010a018504a6d90150c401102000f02700e01a3cd0697230591930aa2e20c13a84370a81b23a6, 0x1071159c6bb3f400b0c409205921d6e631508571601839d0371940180003ac03703700070365a03700001000400e01771159c0c46bb21d0920010a018504a6d908804f0267174002ed02041b66526201f6ca18002700000401071159c0c4, 0x13501903241e0190000100050250010a016075476804a34f6d908835300e71159c0c46bb21d01702700b3f40187170372e22203fa3c203e1ff41b0202e72e960f02000001059c0c409225271311b17e69803d03e0003ac6df03d00070344e037, 0x7e366c1607b964364034f07e7d16d908803f6ec2750bf0093156995a542c03b1f71a50193c13f80ca12d22203422f03241126444f0403c027218201e4545501200190000880b25630400000582160320000100920c459c6ec2756993cd1121ec, 0x40150c46d926028001b67103400001000404a2b80010a01852ba0920c459c42d35a6436d90882750bf0093156995a542c34340d27741141f2ee26304003200001000404a6072b80010a01852ba0920c459c42d01120b6447b45e905235a, 0x110c40212ad3e541d02c0210000100920c459c42c0563ce11904400001019527705b3a50420000114113e01ae03b00001000404a2b809200100f0a01852ba0c459c42d3cd6d92ee31604042c2641953dc27641428003441f71d6990c1034, 0x3a63a542402c00000401026409200f0c459c3cd0110a07b964364020b64471d2b01990c107c04204402127a02c41418329d46e1ca1cd1a551e07525535c06102100001b0920c459c3cd27a4142bf0fc3c002c0000920c459c01b69971d0c101b, 0x41100500000536630102a00236700200001000403f02e02500504a0010886d934f7d10a00ef76875407e1851600205e96070522b82ba0920c459c3cd42d01903200f03403b26404027201e02143734d1b243619504202c0c10050004460a805a, 0x45800500000401000104316004a6d934f07e00304c2b020b6447b47620ae7ef35a5e718564364000c09201b0c459c00900e3cd6ec5e96077e304f0523615f02b72b166c43742d37961162134d5f637f39443662c64c2cb38e36e595629277311, 0x38103360a35735663601b0000a579b00f00000400525f00200c6ce0af00d0090000100040022eb00c7300b404a0016d934f0ef15704307e1600037620a17ef4bf32c28d04c1e42651840d623e0050592b82b30c160735300e60f59c01706c090, 0xb400c2eb00502925f00908d01b73e0ba0a903a0973012c63040280a600f5354251522c22414c800200000400908d6b607e34f73773800525f02900200c7300b40a002437500630128a09e20b79816a64400f0396c46c61f61c051e2f60f46b4, 0x3040a632706642515200938112659c00f5dd31f5492c22414c800f00059c0c46c90360ba07208d6b607e34f7377307980732f646057508b28b58100f00030120b64428a2856b403360a35735663600900000402901c2b2293070005000004002, 0x151c400700000400208d6b607e34f73773825f0290720ba0a90050080063012c630400900f20b6c932738172e00c75a6440664255fd12652558559c08b0d57b64fd1c600800000400225f0a903608d6b607e34f7377380293750063012112c6, 0x400708d0080a030120b6446b607e34f73773800938102925f02407b16a2111e91f42f110e2082370b049f46f2f20d146200c00000408d6b607e34f7377380080a000938102925f02407b30116a21172b72e00775a0c24c421921f53702d, 0x8010e16e08b2a02c22411eb1a054d00600000401000c59c0c47116bb09207e34f02908d25f00802407b0a030116a0060070301f619367b27441b02f69821d0095ed03f6b67377380b40b001d1244fc2a103878403144602254621921f2fa006, 0xc0000080012ff0090000050880080000036c90070000060050030030000010050430060000050010010000066ce00500500000d00500500000425f02907e08d34f6b67377380080a002430121100907b20b16a38164400700c59c030006498, 0x280293b402a00000600516002900000664302800000502401c06b02500000f6d902400001c0e302200000300100801c19102100001c7bb02000000301c7ef01d00001b07e01c00000f34f01b00000504a00f00000100800c32c00d00000303f, 0x3a04202800501401400000600535a04200003a00f0be03f00000600518503a00000500600a00a0000020017dc0390000085d70380000020085dd03300000100300276d03100000c0085a503000002d1a502e00000664002d00000252502c000, 0x60055ea02c00000560702a00000400f0102b80250000ba00700903600d01d02002102201502502a0c401102c02e03003103303803900a58c03f0143cd0430440454370140000040242bb04500000401003a00504f0440000050065e9043000, 0xcd05005100004d48f05000001b61e04f00004d45504e00000f7d104d00001005904a00004238004900004235e04800001b61c04600004237a0450000310067eb0390000290243530380000060050311e503300003164403100000320b031000, 0x7116bb21d05205337305605763005836405905300001b60e05900000f0042b305800000c0021f30570000546290560000420065e705400002435805300003a35605200059c0c409202503302a03802c0395f904504604862104f7110070ba0d4, 0x2503302a03802c0395f90450460486217110ba00700903600d01d0200210550bc47205a05b05c05500001c1a705c00001c19f05b00001c18405a0000310550550000290b305700059c0c409202503302a03802c0395f90450460486213595f6, 0x6005c0df0cd06104206206362a3e136e0de0b82ad05404200005405d49505400006364c0630000310067b40630000102740620000421ce04200002d0311cd06100004d47106000004d05d46e05e0000067b905d00004d49105c00059c0c4092, 0x9202502a35902c0335f90455f603803904604862104905162a05305704a0ba00700903600d02002105405c0424891ef05e00001c30d05400005e59c0c409202502a35902c0335f90455f603803904604862139304904f04a7110070090ba050, 0x4e00001c2e604200000400f18002f00059c0c409202502a35902c0335f90455f60380390460486210497116bb21d01300a04a02201d0360ba07204e05162a05305705505c04205e02f06006102200000c4c10610000280f306000001d59c0c4, 0x2502a35902c0335f90455f603803904604862104904f04a7110ba00700903600d01d02002104205405162a05305705505005c4650b806215c04e47266546305b05e58c06006100900000316206100001b4ce0600000010031c905e00000114d, 0x9202502c02a7116bb21d01300a01d03607202202f01f18700902002104203004904a71544640004f05003d0090007036a20500000241ba04f00002d20e04a00002d30904900000800c53504200002813002100004d05d46b02000059c0c4092, 0x5f67116bb21d01d03607200900a0200580210224293f401805237305325c71705605902f3643fa62f03004103d00900004d46003d0000242300300000102e202f00001b60f02200000400f1a102100001c00c2f002000000122600a00059c0c4, 0x4862100902003d0420580210224293f401805237305371703705605902f0832203643fa62f03004104a00700004d48304a00000c0020085a404200000300114703d00002412302000059c0c409202503302a03802c0395f9045046048621359, 0x901d41b00900000501701600000701401400001c01601400001471159c0070c46bb09221d02500902a41b01d00700000402403a23801d00000426000900000701d0360ba71159c0c46bb09221d02501302a02c0335f93590380390455f6046, 0x2203066502702001f03101300001c04703100000500302702700000856303000002d03130702200003a2ed01d00000200c5bb01700000771159c0c46bb21d01600b3f401871703702f2203fa3c23a303e00b00059c0c409202502a7116bb21d, 0x17e3bc01200001019301a00001001a01300000700959c0c409202502a0387116bb21d01641b00b04402101371701f01d00b00000301c00c00600800103c01f00001400700959c0c409202502a0387116bb21d01301604402171702601701d400, 0x900000701f4f101f00000507701f00002419e01a00000700959c0c409202502a0387116bb21d01604402171701f01d01800000759c0c409200b06267b01a1870167116bb21d0133f401801271703702f2203fa0120007030120120000126a2, 0xad01600001202501500001301101100000901501300000b02a01200000b04300e00000900700b00b00000500e00b00001400771159c0160c46bb09221d02502a02c03303800900b06267b01301204402101871701701d02204903057301a01f, 0x2600001c0c90250000017c002300001c00800101e01e00002902427202200000504000500000401026402100000503402000000500c03201f0000050030190190000010035ef01d0000017a401a0000011a2018000001008023017000002001, 0x2b000400001b0025b303100000f31c0300000030011e802f00000100329002c00000126802a00001201001000001003a0042ba0100000130c402700000b00e01401201300900701701901f02003b02100502201e02302502602300000201c0cf, 0x100328d02a0000011bd02400000f02406d00f00000603502700001c26502600001c02b01000000b00e01401200701300901502701002301701901f02003b02100502201601d01a02602a02c02f58503003f031437004004000024004029, 0x500500001c7c900500000b00e01201101300900701401501601701801a01d01901f02003b02100502201e02300401002602758500f0301f203102402a02b01b02c0040000030b002c00000302900c00601b00800104b01b00000200109302b]
private def c_0_10 : List Nat := [0x401701700001c57401700000473001600000401201200000379801200000500900d00400f01201505a00f00000301c00104c0150000024f401200000600801c0e400f00000b00d00d0000042eb00b00000400900900000100c0ae009000004, 0x300100002d00305f00300001c0033ae01c00002802928801e00000602908f00600002d33901d00000374b01b0000031f700c00000c0085d000800001c35c01a00000c0080011d700100000200100629a00200001c0b70190000040b4018000, 0x100200f02500100000109800200000f00100100000b00501401101201600700900e00401301700d01801001902602701500200100a05e01a00800c02e56c50706101b01d00601e4cd01c0c504e]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9 ++ c_0_10
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 946323 477984 autsM_0 autsA_0 autsB_0 specs_0 [] 12 12 4095 63 4609 111 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 477984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
