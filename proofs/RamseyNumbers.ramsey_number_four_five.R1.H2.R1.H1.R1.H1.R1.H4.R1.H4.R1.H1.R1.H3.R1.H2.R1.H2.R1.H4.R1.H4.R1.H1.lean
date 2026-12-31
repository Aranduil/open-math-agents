import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,5,4,3,2,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 906868) = true := by decide
private def ptags_0 : List Nat := [0x55a71000596710005567100002f04b, 0x4e47100055c710005da7100059a710, 0x5a671000526710005e471000524710, 0x5ea710005aa710005e871000568710, 0x4d8810005d681000396810002d4810, 0x4e48100051c8100041c810005da810, 0x5a681000526810005e481000524810, 0x5ea810005aa810005e881000568810, 0x4189100059691000396910004d4910, 0x4de9100051c9100051a910004d8910, 0x524910004e491000560910004e0910, 0x568910005a691000526910005e4910, 0x4d8a10005ea910005aa910005e8910, 0x59ab1000568a10005a6a1000526a10, 0x4dec1000568b100059cb100051cb10, 0x568c1000526c10004e0c100055ec10, 0x568d10005a6d100055ed100051ed10, 0x5e8e1000568e10005a6e100051ee10, 0x5e8f1000568f10005a6f1000526f10, 0x527210005e90100056901000527010, 0x3d861800494618005eb410005e9210, 0x49c6180059a6180049a61800558618, 0x5a2618005626180055e6180055c618, 0x5e461800524618004e4618005e2618, 0x5aa618005e861800568618005a6618, 0x5de818005da818005d6818005ea618, 0x524818005e2818005a281800562818, 0x5e88180056881800526818005e4818, 0x55491800314918005ea818005aa818, 0x5d8918005589180041891800596918, 0x56291800560918005de9180041c918, 0x524918004e4918005e2918005a2918, 0x5e891800568918005a6918005e4918, 0x596a1800496a18005ea918005aa918, 0x59cb180055cb180049cb18005e4a18, 0x5ded18005e4c18005dec18005e4b18, 0x5e0e18004a0e18005ead18005e4d18, 0x5e5018005eaf18005e4f18005e4e18, 0x5e921800527218005eb118005ab118, 0x45c5200045852000454520005eb418, 0x56252000460520004de5200045e520, 0x524520004e4520005e2520005a2520, 0x4567200056852000526520005e4520, 0x49a720003da7200045872000496720, 0x5a272000562720004607200049c720, 0x314920005ea720004e4720005e2720, 0x5de9200051e920004d8920005d6920, 0x5a29200056292000520920004e0920, 0x5e492000524920004e4920005e2920, 0x5aa920005e89200056892000526920, 0x4e4a20005e2a2000458a2000496a20, 0x524b20005e2b200049cb20005e4a20, 0x51ec20004dec200045ec20005e4b20, 0x51ed20004ded20005e2c2000460c20, 0x460e20005e4d2000524d20005ded20, 0x5e4e2000524e20005e2e20004a0e20, 0x5e3020005e4f20004e4f20005e2f20, 0x5eb120005ab120005e5020004e5020, 0x4d862800556628005e922000527220, 0x5a2628005626280055e6280055a628, 0x5e462800524628004e4628005e2628, 0x5e862800568628005a662800526628, 0x45882800454828005ea628005aa628, 0x51c8280045c8280051a828004da828, 0x5e2828005a28280056282800460828, 0x56882800526828005e482800524828, 0x562a28005ea828005aa828005e8828, 0x568a28005a6a2800526a28005a2a28, 0x5a2b280051cb280059ab280055ab28, 0x460c28004dec2800568b28005e2b28, 0x55ed2800568c2800526c2800562c28, 0x526e28005a2e2800568d28005a6d28, 0x56302800568f2800526f2800568e28, 0x5ab12800527028005e3028005a3028, 0x5eb428005e922800527228005eb128, 0x49c7300055a7300049673000494730, 0x5a273000562730004a07300055c730, 0x5e473000524730004e4730005e2730, 0x5ea730005aa730005e873000568730, 0x5aaa3000568a30005a6a30004e4a30, 0x524b30004e4b300059cb300049cb30, 0x55ec30004dec30005aab3000568b30, 0x49ed3000568c30004e4c30004e0c30, 0x5a6d3000524d30004e4d300059ed30, 0x520e30004a0e30005aad3000568d30, 0x568e3000524e30004e4e3000560e30, 0x568f30005a6f30004e4f30005aae30, 0x5eb130005ab130004e5030005aaf30, 0x456a38005eb430005e923000527230, 0x5a2a3800562a3800458a3800496a38, 0x59ab380049ab38005e4a38005e2a38, 0x524b38005e2b380059cb380049cb38, 0x5e4c38005e2c3800460c38005e4b38, 0x460e380045ee38005e4d38005ded38, 0x5e4e38005e2e38005a2e38004a0e38, 0x5e303800563038005e4f38005e2f38, 0x5e9238005eb138005ab138005e5038, 0x4d8a4000458a4000456a40005eb438, 0x5dab40004dab40005e2a40005a2a40, 0x460c40004dec40005e4b40005e2b40, 0x4e0d40005ded40004ded40005e2c40, 0x5e2e4000520e4000460e40005e8d40, 0x5ab140005e3040005e8f40005e2f40, 0x596a48005eb440005e9240005eb140, 0x5aaa4800568a48005a6a48004d8a48, 0x5e2b480059cb480051cb48005eaa48, 0x55ec48004dec48005aab4800568b48, 0x560d4800568c4800560c48004e0c48, 0x5ead48005aad4800568d48005a6d48, 0x560e4800520e480059ee480051ee48, 0x5a6f48005eae48005aae4800568e48, 0x5e3048005eaf48005aaf4800568f48, 0x527248005eb148005ab148005a7048, 0x5a2b5000562b50005eb448005e9248, 0x5e4b5000524b50004e4b50005e2b50, 0x5e8b5000568b50005a6b5000526b50, 0x5a2c5000562c50005eab50005aab50, 0x5e4c5000524c50004e4c50005e2c50, 0x5e8c5000568c50005a6c5000526c50, 0x5eb150005ab150005eac50005aac50, 0x5a2d58005eb450005e925000527250, 0x5e4d5800524d58004e4d58005e2d58, 0x5e8d5800568d58005a6d5800526d58, 0x5e2e58005a2e58005ead58005aad58, 0x526e58005e4e5800524e58004e4e58, 0x5aae58005e8e5800568e58005a6e58, 0x527258005eb158005ab158005eae58, 0x5a2f6000562f60005eb458005e9258, 0x5e4f6000524f60004e4f60005e2f60, 0x5e8f6000568f60005a6f6000526f60, 0x5e3060005a306000563060005eaf60, 0x527060005e506000525060004e5060, 0x5eb160005ab160005e9060005a7060, 0x562f68005eb460005e926000527260, 0x524f68004e4f68005e2f68005a2f68, 0x568f68005a6f6800526f68005e4f68, 0x563068005eaf68005aaf68005e8f68, 0x525068004e5068005e3068005a3068, 0x569068005a706800527068005e5068, 0x5ab168005eb068005ab068005e9068, 0x5eb468005e926800527268005eb168, 0x4e4f70005e2f70005a2f7000562f70, 0x5a6f7000526f70005e4f7000524f70, 0x5eaf70005aaf70005e8f7000568f70, 0x4e5070005e3070005a307000563070, 0x5a707000527070005e507000525070, 0x5ab170005ab070005e907000569070, 0x5eb470005e927000527270005eb170, 0x5e927800527278005eb178005ab178, 0x527280005eb180005ab180005eb478, 0xa1062010910620108906201005e9280, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a9462010a146201, 0xac862010a44620109c4620109446201, 0xb1882010a9882010a18820108988201, 0xacc82010b4882010ac882010b988201, 0x9c4a2010944a2010bd882010bcc8201, 0xacca2010b48a2010ac8a2010a44a201, 0x944c2010bd8a2010b50a2010bcca201, 0xbccc2010ac8c2010a44c20109c4c201, 0xb5083010b4883010ac883010bd8c201, 0xa1ca301099ca301091ca3010bd88301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010bcca3010acca3010b48a301, 0xa44e30109c4e3010944e3010bd8a301, 0xb50e3010bcce3010b48e3010ac8e301, 0xa20c40109a0c4010920c4010bd8e301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xac904010bd8c4010b50c4010bccc401, 0xbd904010b5104010acd04010b490401, 0xa24e50109a4e5010924e50108a4e501, 0xac8e5010ba4e5010b24e5010aa4e501, 0xa4525010bd8e5010bcce5010acce501, 0xbcd25010acd25010b4925010ac92501, 0x925060108a506010bd925010b512501, 0xba506010b2506010aa506010a250601, 0xac906010a45060109c5060109450601, 0x9c52601094526010b5106010bcd0601, 0xbcd26010acd26010ac926010a452601, 0xa250701092507010bd926010b512601, 0x94507010ba507010b2507010aa50701, 0xacd07010b4907010ac907010a450701, 0xa4527010bd907010b5107010bcd0701, 0xac928010bd927010b5127010ac92701, 0xbd928010b5128010acd28010b492801, 0x8b163110734a31107ac8311062c8311, 0x6b0c41107acc41108b9a31108bd6311, 0xabd4411083d44110ab944110ab54411, 0xab584110ac164110abd64110ab16411, 0x73545110b41e4110b3984110ab98411, 0x93d4511083d45110bb9451109394511, 0x9358511073585110bc1451109414511, 0x941e5110bb98511093985110bb58511, 0xbb5461108b54611073546110aca0511, 0xbbd461108bd4611083d46110bb94611, 0xbc1661108bd66110bb1661108b16611, 0xab544190a35441908b9a6110bb58611, 0xa4144190a3d44190ab944190a394419, 0xabd64190a31641909b164190ac14419, 0x9b984190ab584190a41641909c16419, 0x6b0e519062ce5190728e5190ab98419, 0xabd45190ab945190ab545190730e519, 0xb3585190abd65190ab165190b414519, 0xa39471909b947190a35471907354719, 0x9c167190a3167190a4147190a3d4719, 0x9b9a71909b98719073587190a416719, 0x83d46210bb946210bb5462107354621, 0xbb586210bc166210bb166210bc14621, 0xb3948210ab948210ab548210bb98621, 0xabd68210ab168210ac148210abd4821, 0xb3988210ab988210b4168210ac16821, 0x7a9272906a927290b4a08210b41e821, 0x735472907352729082d272908292729, 0xbc14729083d47290bb947290bb54729, 0xbb987290bb587290bc167290bb16729, 0x83d4929093949290bb5492907354929, 0xbb169290bc14929094149290bbd4929, 0x6a928310941e929093589290ac16929, 0x9b948310a354831083d283107292831, 0xa4168310a3d68310a3168310a414831, 0xbb5493108b54931073549310a358831, 0x8b1693108bd4931083d49310bb94931, 0xbc169310bbd693108bd69310bb16931, 0x62d28390829283908b9a9310bb58931, 0x9b948390ab548390a35483906b12839, 0xac148390a4148390abd48390ab94839, 0xabd68390ab168390a3168390b414839, 0xa3588390ac168390a41683909c16839, 0x73549390b5208390b3988390ab98839, 0xa3169390a4149390a3949390a354939, 0x73589390a41693909c1693909bd6939, 0x9358941083d494109b9a9390a358939, 0x421820003a1820941e94109398941, 0x621820005a182000521820004a182, 0x539820004b982000439820006a182, 0x6c9820005c982000641820005c182, 0x5c2020004ba020006e18200065182, 0x652020006ca020005ca0200064202, 0x4b282000432820003b2820006e202, 0x6b282000632820005b28200053282, 0x5c28200053a820004ba8200043a82, 0x652820006ca820005ca8200064282, 0x5cb02000643020005c3020006e282, 0x4390a0006e302000653020006cb02, 0x6410a0005c10a0005390a0004b90a, 0x6e10a0006510a0006c90a0005c90a, 0x5328a0004b28a0004328a0003b28a, 0x43a8a0006b28a0006328a0005b28a, 0x6428a0005c28a00053a8a0004ba8a, 0x6e28a0006528a0006ca8a0005ca8a, 0x6cb0a0005cb0a0006430a0005c30a, 0x421920003a1920006e30a0006530a, 0x621920005a192000521920004a192, 0x539920004b992000439920006a192, 0x6c9920005c992000641920005c192, 0x642120005c2120006e19200065192, 0x6e212000652120006ca120005ca12, 0x5c21a00053a1a0004ba1a00043a1a, 0x6521a0006ca1a0005ca1a0006421a, 0x53b2a0004bb2a00043b2a0006e21a, 0x6cb2a0005cb2a0006432a0005c32a, 0xc000000040006e32a0006532a, 0x5c000000440000003400000024, 0x12400000094000000840000006c, 0x174000001640000014c0000013c, 0x1ac000001a40000019c00000184, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x93c0000092c0000091c00000914, 0xabc00000ab40000099400000944, 0xbb400000aec00000adc00000ac4, 0xcfc00000cf400000ce400000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x110c000011040000108400001074, 0x11340000112c0000112400001114, 0x115c00001154000011440000113c, 0x13340000132c0000132400001164, 0x1364000013540000134c00001344, 0x13b4000013a40000139400001374, 0x13ec000013e4000013d4000013bc, 0x14440000143c000013fc000013f4, 0x154c000014640000145c00001454, 0x156c000015640000155c00001554, 0x15940000158c0000157c00001574, 0x165c000015d4000015c4000015ac, 0x168c0000167c0000167400001664, 0x16bc000016a40000169c00001694, 0x17740000176c00001764000016cc, 0x17940000178c000017840000177c, 0x17c4000017bc000017ac0000179c, 0x17f4000017ec000017cc]
private def c_0_0 : List Nat := [0x48482e40c8842c76201bd78fe72e3f8007e8f510b1d840900df247f3c2eade121f902001d63c34428f9d4c7f0011fe40c2b001195dd3ba0010ad2d41700105d2d25a001195ecc9492e0023f49492f2825146593329653494, 0x8131fc003ac7868865300078123922a587e4f35109e1787294003d77da82e51000752f01ed3e34aa88de1bf33c28fdd5bc279aedd0fa27489026500007ae7f4f64817c8f8dfea4c444fce40800910f4e4c800774831f73df, 0x4792040020643f281fdbb4444905eeca50008e10da027e32800048e794ed120c81000eea3f48f92324e15c8490b21a43a0c4291fcf81fb932858ec3c075281240a0b7bd282449e83fb22a46ca294b298f0bab784edd0fa3c, 0x12b5ea4a53b12e0004aa95929400200416f7a408008fcee90621485723e48c93909216434878ff2b1d53c195b22244a16409229e03df9187c0fd9e83faf5e5120b7bd204f1bac7868723f8009029620a206437295f8c0d, 0xf0a563ac3c32f4003d77db2edea3ea41d2f0001cc91075e533ac7808b65d800958eaa56cb9974000f81e87eb2e40047f7751fa40bd83e10111b2427bd2e0003ba8fc8323fa01780f7e40cb83987f6563d795c85a5847f, 0x4b32fde1ca67590511a20643cfee5f0003c2789e6cbf000fd4f64bd758818ebc027aafc8fa4be000eea3f48f9232e249c2b909216434878fef60f83f5808909ef4ba9787f4f64ad97aeb11e1e13c4ede5e00097b2aa55cbd, 0x3e3026608008fceea5e20b7bc84e47c9197124e15c8490b21a43c7f3e07ee5d3f59332fa5c9cc3fafb6601e1756f09dba1f40c8f1eac093e32f8004a6758f0116cc0000fd4fdc7e77482def21391f24649cad7d52f9f6a58, 0x7f2fb6623c27cc758f4cc39840023f48f92324dd63c377482def20643d30e620007f91fa47c91926eb1e1a347f682909bd83f67b1eebd740f30c003ee7bc784f13ab784edd0fa06478f5a60bea4b2fb4f49f4819308001e6, 0x86e4ad3aa600a01453a4c51522d460ad320ca687a0f25009d00025f4da176628008589ce1bc370011fa563aa95b2e5ec20b3b4fb9e5a29486fd662000756f090dcc3000fd63f3ba416fb909c8f92324e614a67588cd1a22d, 0x98c2cc5fcc755b3207d0f44fe9bc0029f5803066400082e2cc5fad155a42e638004ba9ac2dcc600105c548b51823a1372d320ca914d2df180a953781f4de0020b9341689b14f01f5340020bc2c85b0ba17c308630ca1a435, 0x105e1642d85d0be184314e932137a601ce3a0598bf98ab4556aa333e4d02e28a50a4283f2da54eabc5580e4ea170004174df0b216c2e4c04d42ea8b4e80020bc2c85b0ba17c308630ca1a43586e98095a754e89be62852, 0x88b12137c2d85d0be184338690da1b8f32c2ad13aac84fa0b93a0008709f224a6f00105e1642d85d0be182608629bd3a05c98c9fd57a8b0fc170004173062d4850ab2beb44e11c359c9fc0026b53a2ac850004daa7c100ab, 0x83ca2c958f45689d618c324b62a536a9f0a407a0f8990d4974738b354eb44632b400105d42a9916907c0041f4b696c004620590c8004174fe1a4740a950507e18800338675542db1689fc004170b90b13043d87d0fe21c44, 0x10907c0041787b0f835ad313516e2ec5e8bf18230a7f53e588302c94fc210e34325a29a0c100d5b6a603526800105e162600b90f61f42d85d16e2ec5e8bf18230c3f88711222c484df0be184338690da1bc1883306e0e41d, 0x5729d4182b40010b13005c87b0f94c87d0d4b483e80082e1713a2c98589821ec3e87f10e224458909be16c2e85f0c219c3486d0dd5a09a0d6b4d340e84ba71463c314d000164a7e5387180ead15c003482c1f86200156288, 0x5a22fd4e8fa0f8a247d00082f0b13005c87b0fa16c2e99067435ab43062d568a5f17e708e187c53ab392ea891f21495d2752584b0004178589802e43d87d3203599d85b0b945cc753a1f4c12d138470c3e2ce4baa247c92c, 0x3070c568c334e90d164a7e86c1442901e01d0dd2da9c18c2a12ea8810696c00417258172162605682fc3e29d4ba58c2927e86200168abe278ad0004178589802e43d87d0b6170b54d0a2c9607d182609698fa33a9d400417, 0x4ba3d034a8b862039648991320020b8b553e1a8738b44ba26434a9856820c4c80050aaa03506a00105e162600b90f61f42d85c6752da685164b03e8fa3041f4004178589802e43d87c67616c2e8310660dc1c83b07a17c30, 0x17eae94e8f02c0b383e80082f0b13005c87b0f93aa5f1321f53e29f0d414473a7e2c69d14ea5b0d40020bc2c4c01721ec3e85b0b8ce99c5502d0602d24b60020bc2c4c01721ec3e85b0b92f87d53e1a8b10e74fc14429273, 0x8b908e10422842264004170fa7195798389d13c4ca5c1061f14a07d0011403e07c0009892e8a44b8000e32af0600413209953a2dc6326d4d49703189900057cb028159c0c84c8000fa70d6e133166a743e80055e60d6e1c2, 0xfb13a1244f13308ce11c3844ae8942890f90821087c00105c3ea6a132708e18bf5743c052a6c53cb380f9604d61f400417306608998b35669ac780a54d8a780fa6a00105c3e98555e70c4c933166a743e80082f16a2dc24, 0x148a740f80082e3a1408864b8a240f8ef53b06c004174ea1f159aae5142d49a8854da97019adc00105c3e07d1e04a052a894ea21945a8126aa8d3a80014c2d545a8100105c528f055e9cc9aaa34ea000530b555e9cc00417, 0x3e4cd352be0f80020b87d0f89d40faaf4e6ae89aa6d5809b1518e7168a2842a5c51208077a9d03e0020b9342bea2842a5c5120805229d4d80020b87c5b84d05a01f03e0020b87c0fa9b14f41b5464d4b028b10c9714481f, 0x4b81753228b02007c0041703e1f2274590fa266124238443be2b45526a5802dcc84b81ad3228b02016c002ad5a24089a800841084778008b115c3e80082e07c3e2ad5a24a03ea9a5662d49a8ab0f80020b8ef1489ac3e800, 0x5464d0782ae1669b15685b00105c2d81f14c4a4789332beab544aa314a2d15728a10a1740041703e3c45329f20914e2945484913c4cc238a30887785b00105c0f87c89d0922c8998461f6110ef8ad1549a85b57c67434cc8, 0x59e1f4004384fc99d32a7c0be1f0004384fcb0c0f0690009b5320b50ba1c0cf2945a86102e8004da2d42ead55246102e8004da9905a86d5aab50c205d00105e0c4190b60000f85b03e0020b8f125229936a9f0b6174850e7, 0x10e1379614fa99c3e05f8940ae262cf89a4dd462d01064cc0007d1321f01580a59e1f4001060341f13b0521e20021c43d87c9a55785d0d25853eac25981f44c87c0300ac052cf1e00000702e5a02640019e03c1f01580a, 0x10e21ec3e88110a2244688e9bd348bf3867092bcc859c3c0948a624c9b4788692c29f5662a10fab7caf99f2120794ea610c44ed4495f0010e1379614fa4cc2885205c4d135a6e5a04ec5380b56257c000520a213d82934, 0x20d3385101c9d94412a5709e0172ae0010e132a7c0c0a68004382c49f93226c4ea0021c0604ca1413ea791e49b000138524b503006c4c8a500726a00095c948a624c3d09a25f0c05814601d0caa75308004c49ac32960, 0x8770e958aba25040d7219d53a58c9e27e5121953201e0a4af5572dc000abd699045620021c26917e70ce143d87d1022144488d11d3795f2c49f961a6155eae89c26a250294c18b5560a253a8510a4a6935aae50ab343215f, 0x87d1022144488d11d379624fcb0d3518355ab445210803a9713586f0caa213200e832000e195f5630e1348bf38495d6e12914c4996fa9d2c64f13f2890ca97c289344f83d20c00014c410ce2a85c83016f8008710e534c3c, 0x16f064004388789a61cc198770ea1042184508e0e41d8510a55a10233a67156985278a505ba6b83c041320b70002714d42a83c0005b8e75502dc0042584d07400183836b460e000338674812ad3066096dc1b0010e134c3d, 0x57a06612800256ab0832e059eaf0cf93757b0900012955b0e1348a687a9b54f90487c1a478ac184a586121095a0714e22cc388000b0c24558714e22cc84a0009b9395a8af8598204d7090004384ce9f831c1e0001a80fa8b, 0xc026c40aca52819406a5c84c0014900983ea509589d5190c40012955a29936a9f0630be180000a40792e2bd5a01c89cabe85e0021c26914c4a533c1e1082704e9c4848a3213000848a7c7a4258480021c2ca4f8af0b1a7e, 0x14c9b54fc302081a6190008709a4534264be4d13f4302c458d3e2ca05b0c4004384d229894a9f3884115a90659eb816093733eb56180008709a4531290a20c49a27c8483d0e21340004a556c384d21fa1343053414133431, 0x566b6881c340010e0b127e0a213c290f460ac14004384d30f52b92924cab4c19858630ca19adf87d1021a44286111223c468600021c27e0f90c2249628600021c26987b0f96aa9403a1bd2e434000ab55f13c8660021c269, 0x85e99c3e09d0349717002084a0021c4252c41813f2650a3094004384db094b126c4fd0dc002b3250ad556aaf5170e1348844ce0c536a6c5949f15e1630ca0652e2c301b0d61b0005110d16d9035664a495ab586a0008219e, 0x4d3094948a656b09136a9f208419702cf57867c102c34b84dc392da5321c4830008709a45312956b091568f45949f15e16320c9f96983103297d618840cb0d52e00d8480021c269516acd579281821f956ab586d0de12a9f, 0x4fc0c13106513a2154e8c65390954412b56c9d8162b6000610c2ad65600647a27c84a0009d0f80c6a22120005924e87c2ac60a0021c2c94fc0c55e0000d407e1c25783106494926860ab582ad34f90c41698220ca6400438, 0x4f83d064000576ac613c5a4b50f620c3f8410861142383a60c94aad208b0182a8910699c18273520581722a81903200045a8489f98292957667081c33060ad93106513aa75482900011692d0e7508a40630f8592a4000424, 0x2745896827c03a06562105000ab544c5a0de20d572670601bc002898b4b249d162558b413e00a0a2ac1339050deb5837800576ac613c5a4b50f620c3f8410861142383a60d39904252b0144aad60a20d3383019097c28a76, 0x580a4081128148b455d29d2c6b253f0304ba21432a914b4001600c8576ac613c5a4b50f620c3f8410861142383a60d39a8955a1bd2f86513a99c829601ceaa0ce103574215420c65924e8b12d04f8b100ca90001168182c9, 0xc458d2e0520f8a4016ac72c29f55b29f58a2d40c2e03384096daad304b900019d034b815b00057709e1c26987b1061fc2084308a11c1d562968c180a33a0696b2900003215dab184f1692d43d8830fe1042184508e0e983, 0xb596200a0be9958280016a3a139a8153a218ce19d204b6d449822040015dc278709a61ec4187f08210c228470760dad1306ac55f2bc5c84e533a880a41447ba764f83cd7200057709e1c26987b1061fc2084308a11c1d, 0x4be415588864fea74520b3512414002bb8710f620c3f0f89f933c274d308210c228470748130553e968b106358e97c16b05000aee1c43d8830fc3e27e4cf09d34c2084308a11c1d33a4114e8a4166a244ea5f51606982b05, 0x8410861142383a2cc73902848ac46425a0de6752f89d84a3194208557440d5399e5acb109c2840010e1649622749f1622d00330940043838c21964a5f2c41453e4240010e134abb84f0f620c3f8410861142383a4082926d, 0x3f0e20d05b1df08a11abb84f075459834beb92121635781bc940a484aae8378004bea4442a5d0a40c93f27a1ef0940001f60aa12120004be1a80fa9f532b912d2bc2c6c15422c40004161c2694d6291312bb84f0f620c3f, 0x4b8c161ba910010e13f2670c50dc0028153e4100f28b5a003a1b00003f0682dc385209f03e16184ab213e82e8660015dab14b40380f2d084a0020ba8b0d407d7241a0b70e13f2c95781492e2ae250a455d0855220020b86a, 0x8770721d42084308a11c1d8510a61519d5a2af8c2a9413826d3228f5269980825c0c49f82881e4f8b401888005cb3079136554200002658550a8004174be1a80fc3883416c77c22846aed7242720907437a9186671819c36, 0x88911a23a6f0be99c070315a017c0019f586585614384fb0f61f2690be9940c0f24da2d56aa9230817c0002001497167862056b2c790008710f61f2695a2af8c19855aaa50382640d20403125c1360021c26916f3221e439, 0x385060af90a59cae87c8a5206a1569064276a24790005161a80fc388322007827c5820689a000588a452f86a03f0682da5738617c949268604d156c310f8608169061e4000e186a03f0682dc3887aa2e0c880137100cfc42, 0x3f0682dc3826870a0c15f59cae8ce928206a756913b5130dd49934000078292e355ca4c0006a03e97d622911e4411478691e40000fc1a0b64a47890458257cb143055a7121918220ca3c004171e4b1148a5f0d407c9a0bf, 0x544a3430a8d0010e138a7d4f23d47b0aa544b10000a5180a35668615320000f9c32beac49a00082e1a80fc3883416c77c228463c940c1d268aee138f200105c350f214c99060934580a649a00082e3c86086a14ca2d320e8, 0xc20021c2695baaa807a6c4b8b2832a990009ed390a54e40020b93556207e1c27e83416d4d05083660859abe20c194160814b8af54100d18507d7128d20e4a55b8c20009e61c2691829c45512a4fa3d43f2661027154cac4, 0xa20c52e29a53f0bc392d10c20021c2691821f936a9a0a09c53ea794e418404c1f1ea4a85529c032a355aae02101840029a0a09e54c8810c2a18950610010e14d0504cc9e53ea691027155600950ca49360a7168a0d50061, 0xa018559a7520c295620aa1840001644955818004a861540020b81f8710682d8ef84508d588c283b09a1406185241a1508114e0021c269516abc3f0c10c299c3e41e13a9b54fa5c05a068102e00c20021c2691821f830852, 0x5349952e4c80da1c834ae05622040c80082e07e1c27e83416e1e8f24daa682827114f10161c4203311160c4688e308948f54c22a884aad166b4e13019000a6a248aa1e82a80012914cad5368f41ea0020b81f83416d36a9a, 0x4c20000fab11544181692a4c20020b90833a6716d92a000ac55f2d127258d368a61c8acc818a55b6b68cd99e69cb806210800007e0d05b8700b440a6505a0009aab103e184c14261540020b81f8709fa0d05b1e406428852, 0x3f0e20d05b4c29b05f9c2387060af90a59d321369045744a081ad2276a261ba934c20020b81f1e50c05b8809909b44d8200e49713600082e07e0d05b8710f4791340329862044288911a23a6f2c532136a8f55e18416906, 0x9910a08199d852b494ec2a27627036a945ac610af80082f0b216a7285c2d53a80082e3c930c2c4c10b42e12c4b69c84d07e85cad0c18bf384a247d29d4baae8b18f94fcb34182610010b13005c87b0f83587e5a69c800417, 0x4c20020b81f57709e2d41a0b63be1142383a9cd7209b10c26c000e84e69741989b00105c792611d03053a81f14c9ce0d2af0b657c5b8809901744d8200e49701000082e07e1c41a0b63be1142383aabc791c283057d672ba, 0x3044213dac918e7154e2e033ca0c002db56640d3d80082e07d5dc278b50682d8ef84508e0ea7316a2988108638c9716493f4c2a24c1139566b785290337c6914f3772ba5740001f2503dd30ab94c20001927b0a49f93d0f7, 0x5749ac429be514d845a0ee546ddca00ee00116a31a600b8aa53a2688c89f9649830d69f16382c0d60004d06b53e4e0302950d60020ba835529a05aa8300105e2d3ba03e29a0d2bb0b709c77c228470745aa731365749ac1b, 0x8470760e0ee4e89b619886066970770002c70913a00082e1ac0fabb84f16a0d05b1df08a11c1d8389f9648304b8274770658483b80041703eaee13c5a83416c77c228470760e1c61900c12e1a33c69b4072ae5104a052110, 0x847074772b14fe4213f2c9578718e28844da4d55f2e03042cc32c354ba0347700082e1ac0fabb84f16a0d05b1df08a11c1d4feac54cae426a420c110800105c358864e8971368335320020b86b03eaee13c5a83416c77c22, 0x4fcb253284f0a40780709c0da9715729c5104a0521105749b8428e9150a2931a7006c0303eafd55649d4180082e07e0d05b83c9d2122c90ca0c12e26800105d54a680d62d43580082eeea2d2830d607e0d2bb0b709c77c22, 0x940d4ad0b453cc2ca003500105c0fabb84f16a0d05b1df08a11c1d16b0713429f5064114180082e07d5dc278b50682d8ef84508e0ec1c16a9b541abc532a0c0041703eaee13c5a83416c77c228470745aa6d53f07219a90, 0x8470752bbca7822d60e2834d104d368355330cc1a80082e1ac0fabb84f16a0d05b1df08a11c1d16b0713429f20867536a7e592af02905103c0392e27c4caa704eaae0da319441285484295d0e9150215532705429dd4501c, 0x8b50682d8ef84508e0e9358366089527b59271463ae05386788400082e1ac0fabb56309e2d41a0b63be1142383a9fc8427e592af0e31c51089b49aabe5c0194c14354b80342500082eee87906b03eaee13c5a83416c77c22, 0x5bc2948199d514a90d229e530311b9ac7298548b08f36ef031641b623e209afa8e21c438002bb20858c314278709a61ec4187f08210c2284707536a641d09cc3809c38cb4141139188a55639375140020b8a603eaed58c27, 0x2729ed6f43433a69152373188b1cb094c590ddcde2478266f00026d14c3a139a644ba218db00082e07d5dab184f16a0d05b1df08a11c1d7548cdd63c1986718431b45929714c8331d02988113f4c2a24c11395669ee0fc34, 0x97124e5e20b426f7a5f3ee48695dfacc2958f05d54ad43a8cd14cc3758f2de54c47ad008e69e63e2fb5fd8f20411687706b03f0695d85b84e3be1142383a0d55884a1d02984d9084d0438e3086368408db2c94c24fd44982, 0x546f01e7cb34988f0efcb474e7c511be5552002023b93a8a8c003b78047595100048482e022a00012523f1bc9552ae56cae9607c14aa9500090df73df48482dec216806f5d1f1cb3f8ef5f625852a0020bc7e91f245dd47f, 0x914aacfebd7416751e7a950007550b20f780fb90224241722e01bd79667ca5a2ab000a564a1bc9552ae56c7e552a812caaa52a002553ed3fa72dec3ce3a8aa80047e3792aa55cad95d2c258bf5540f79f71c93f72e4f2aa2, 0x85723e489d5780805024939092da42c8690f2264548b9672d25aab90012dd55ab7000aae32ab78d2aac004658ceadc004658d5039558009291f8de4aa9572b6574b09630ae47c9152a7550b20f78080649c8490b21a43c89, 0x954a8951ad55aa0025522d5aab6dd32d50012a8f09e239675ddbbd77e475123bb95968f16d80048e8f165ad5000ef1ed9ca596000de29556eb124a47e5527c1f73d8416b28004948fc8315cac40011fa554ab95b2ba584b1, 0x41890d6ea424170116e80082eaad2ba0c03f0e20d05b1df08a11aaa1e4b541004a5763a0720a613709d5890883a9a0e30862046d964a615126089ca7b868674cdaa45b6b740041733a3a2551e019a629a32db000aa9ef3f5, 0x82e6f23f4aa9572b6574b0594a555bac492890d502d53c0aa8100f24ae07e1c41a0b63be11423552aee13c1d16a60cc041c2d29a14f99d336629c42a90011f8de4aa9572b6574b056eaad6eab95527c1ec3ee416aa4002ab, 0x8e6e8e554ab95b2ba582aa416f60e49fb3faf76513dc40e855eaaa980a7ccf8aa257200239c758ef1e1d1caa3cc7c4e53a555200239c758ef0163c2950011f8de4aa9572b64a29556eb1165243540aa8790205521acde000, 0xb905e1109a0001ac3f0ef134000354380fc0003585b0d60003505c8341ac0005c03e1a80042c0b8170004174c10b42e06a0d62683f42e2589c93a9834b6b45448fa17e7094ea5d57458c7ca7e59a0c02e0004af1f9061bc, 0x6ca454000fa0fc1a83585c0ba3e40c8f2562b4d57c4051f10936c4453458a2344988e4b00006a0fd0f47d00082e170608a655e3e40006a0fc1ae0b85c4d90c06088016f3207805d4f8b040d05d0002682e4178462680009a, 0x4da1482881e01c9d96828855c4ac388000b84a094aba0ba0003587e0d41720b8f20ba3e40c92c3806a08a86120cacc4082d25029532a6d55b078b185057c9f546a7983e3d80680953c9714b0710320002e1fb4ae4a48a926, 0x3ab40318000d61f831a6701c9b4b013a0600755e8f60001720b86a0d62752e0ab83c18c1801d57a18c004170d61f83898330aa504e2655240293693c568a745f8710001aa0b87e0d6b445f9c2386a742ea8986e27432cc8, 0x3c04303a1ca552b5594c051287c4be32f0e80004d06a57709e0e98333a7ecc696f71e3d8004170b8ae47947e41808105bd80322fce19340c69cc5315f0320020b87e0d61c45f9c238617431a671eca50c1a890e4a7cb0030, 0x3003d9ec1d442682d5c8f24d09cd36a904ca9f219a7e03ca702925c592321570a44dc3a55085e01c2702e8855304a131a700186755301c16860c36ad69552ae56cae960e3cb212e158d28518be1aad1d9f187294e21bfbd6, 0x84f074c00f67b075109a0b3066755ccaa9572b6574b07ba1d0c30943c05a5c4074000f7a39ba3954b552540745aec9113f34808fddc1e1760f1d0f8940001ac3f09a0d505c2e47e3791cdd1a0c4ae0652d2bb56266e13c1d, 0x9607ece3bd877c82d099d41282b00009a0d41700cabb84f0755ca578fc830de4737472aa55cad95d2c12d2b133a66cc19801ecf6105a133a81d0e3bbe1285a4c53880e80004d05c0d51f8de4737468312b8194b4aed5899b, 0x83aae4792578fc830de4737472aa55cad95d2c03a1c610cb252e2991d0390530b5204985449822729ee1a19d336a916d8ac7ba2f9ec2133a82510587400105cce8e831a33da48be000ae52bc7e4186f239ba39552ae56cae, 0xe8b920e1353042505626d1c82993d99b416f60fd8be0320004d06b0d505c2e2bb84f0760dabe26a60a0e2b183c58c32ac94b87144200d5c10d4560001341a82e2bb84f0760e2e42101284a0001341aa0b87e0b80655dc27, 0x52b1fa39ba39552ae56cae960724fd9fd780f5d0b2153e6fd6022a249c7c603bd54428d1051d37cee9deea3f17c0000c9bc8e6e8e3f20b3a8fb9e79c90e80015c8194b20640009a0d505c2e2b94af1f9060f2032aee13c1d, 0x960f5cfe0cf3e49112c20d8061d1eac014aa71d25bbe17c00232c100e8000de2958fd1cdd1caa9572b6574b00321d05f3ee7b0f7d2b2167ae72c679f280f00d24406454ef52abdd77c71c0c8003fa7f1f60cf0001d00c9bc, 0x4e69a88a800032aacde2958fd1cdd1caa9572b6574b042875507bc07dc2f8ea0f6488960840742188ae03bb149e785db8be0008850f3b25968ac860008e70188400079afb0e50f6000065559bc52b1fa39ba39552ae56cae, 0x5281b0000fa0d505c2e07e0d64555dc40885112234474de58961a7e16e9a8931c33842fcc1a5f0baae82928914aab935a8559a190958000b818d341260003e83f06a82e17035abb88110a2244688e9bcb12c34fc298608f9, 0x20eaf93c01d03a0002e06a3867193a2c9258000290514ec4ac000fa0fc1ac3505c22aaee2044288911a23a6f2704ac948f4560a18c18600d897c360001f41703f06a0d6aee2044288911a23a6f2c44e13f2c3524b500706c, 0x184000352bb84e1b0000fa0d61f83505c5771022144488d11d379624fcb0c8a86c03aabd4592c0c03080e8000d41ae0f29a0a21800005c0d61a83f1624fc4a47a12b4bea68300505189f44e86550c0249b288212b4d6c92c, 0x4e6308848001341703541d0d8308401091840004d05c0d41f835c1d0d87095d05d8506756e103852a75672d28544ed44c375269904e06d528b58c21090002687d05c0fc1a835c1d0d91022144488d11d378f02c49f961a6a, 0x990425368692c29f42905103c971328720da1c48aaaf5980b9681375a8b58599390e40020bcc82142cc5fad155a42c598000d61f8354170b8aec0ecc82129b428a650da1492e0723860b57011500105c2e0a61d03047ccc8, 0x88911a23a6f0e499c3e09c13a06a2525c8982ac59c4d5c0a30e19c20ba1c8004171f41f83586a0b81c83e2bb88110a2244688e9bc0ecc82129b4349614fa0b415acc1660007d06a0b905c3f06b5771022144488d11d3781d, 0x5cb409b80b59ea5c3f80b0003e82e4170fc1a835abb03b32084a6d88110a2244688e9bc781291e21a4b0a7d5981f4392c20a312815a6789713167c4d010ad54b9330dc0ac000fa0fc1a83585c82e0755d9094db32220442, 0x80500515a5547cea203a4b218ef8f001d00105c2e06a57607484cc84da1c8059c30bf0c8e212955a60cc11060160020b8fa0b81a83f06b0e4aee2044288911a23a6f03b32084a6d0d25853e8f05984a47887d0561f13281e, 0x6843cc33a8c6282243480082e2683505c1f2aee13c1d14cabc741358366095f27b0564e61a2e05483101580013505c2e06a14c3e55dc2783a4d4c127b836abd649c518eb814e19e05600155a958e6e8e552444b083484074, 0x5a44ed3585201e0413f27a0c23e0078000b802c34a9f208a442f86e0002683f4170b81a8658a61d0954f04aa21309e0ea8116a9cc4d82b38c6d8431025929854493930507d682b34f6678cf99a14a40cc52a568a3106cac7, 0x24c1bc5f9c25b81840005c82e1a83f2b153e9685f9c20c61756e25f5bea74b1a7e0a41453727c4ec184308001e82a54f86100026a0b85c0d50715a41d33a1b0078804beb7e1301000105d4f81f8704d4ce2a814a39c602bf, 0x25241007abe2c69f8290514f89d87a00f0001703f06b82e1a84d2b12581bd2fc1e5342a8281064e220453c2a2c70a55f4284ff074390000b81a9720ac4be1bc0005c0d4040930614be70d5e2740200020b85c0d4184822b1, 0xb81a83f06b33a411588bf3843094e85d57460c81a8986ea4c3700001603c3006000026a0b85c0d4298740b583a1b0608b75b87083000082e1a82e06e258b906080f0200000581001e03c0005c0d41f95892c0de1c83028b, 0x530a99382a10382d0a529e2a01fcbab8631e64db88a7000cb9c10670fe000058100d21c8348000e4180390000b83e415a680e40000806f0200002e4174be9905306f00002c3505c020ac43006953e4114886e10004000417, 0x26b0bc188000161704d06a01ea7cc519d4da7825507184eb920e96914eaf14c8a700002c4d06a0fc1ac2e41701ea7cce87184f074c1a6d5c8411484334f81f132ac90a40380f09c0da2252e29c55c3189405d54821474a63, 0x7ad03d10a067d02a80005c0fc1a83580b5571954ac737472a9f73df03b03e5fbec1ec728f89e076c421e624b770ea127a4545cfd6010744429540806901ea7d368a75620c416a7e0f8ad8e1a991520002e4170a40c52e086, 0x4b29183a2aa7ea2a8842a2804788f01d641aed9e640f45e92d0f206770ea1f423d0d20c40801000002c2e4aa3c40b453ab10620002e07e0d41ac0580f4daa7c1882d4fc1f15b1c35320b4003d85571954ac7349c7c522407, 0x3be29c002a276e850eb1ca7aa07400019557194de2958fd1cdd1caa9572b6574b00208590aa0e7b0f583a2aa426750f890880491927bdf80e0750f40f0200000caab8ca6f14ac7e8e6e8e554ab95b2ba580be7b084cea0a9, 0x8ec2a8003c374c8e4548008e6e8c53800927212434850320023f1bc8e6e8e554ab95b2ba58295033195558103927ecfe9f3752075271f148901df5c0f46829d10be77b88f1073b98067500800078083d6aaa34968f1d3bc9, 0x1ce001ee22d79e92165cbf478f20738000211ccf29e43df0346000002029cf7bba8fd0ae419e416f035188be000040fd47e166fcd051ff7ba2dc00235482f7459800426852020ac0011d23b0ab00029de1a1c7582a63a478, 0x7b87865fbab4543e8000103f493923c0979a7a92bbeb1f2001e10f4476eb1f91d71f0001d5bc243c3d0001d6394f54788000212a8e41c9956ee5d4cad3de794fea9549d01c738f000039d10bc07928b51e2cb78e920f0bce, 0x4828f5ee8fa0007f4783ba0207ea3f3a93d0795d53a33de2b078bab1f42dd1a3ac3aefc9270f9812f70f523b78ef95290f9000795d58107467bcf43aa3faeea3f42b909216434871f0f725d8f97e43e9168fa000f0110ca6, 0x48eed1daa417d6f30e70fa000ee9143bb8d4419e19e3794905163a72160023346820c0023f3ba418041d19ef7547e87d21c464f05ddbab16e805142207baf112b1e382cf39001ce806f951d8fa000e8ddd3ac7e478d273b4, 0x3ac739ea9290011f8083a33de2b1dd1d83c4fd5d623416ef0c7c1d67f6498930008fc7e8f79157acf54f8213808498001ce3d4ea08a8001e030252cad3fa3e47d0fa000ee8081fa746ea8f7cba42c3e9ee10b758fc8f1a4e, 0x3f44185ba3475875df912c8d44cdeea574acf01e6a0148f0120aa00258001292517808312caa082a4cc000103f51f9ed3e34a4945e020c4b2a820a92c000e8ddd0103f43e05ba3475875df923b78e9492a3e3256000081fa, 0x1583e8933a91f2ee494bab2564b1e19d7268f689c13a8127a9eaa0d79afad2b8f00008a513bcd274001272447e4f34f622d7b84e0003c2756041d19ef3f530d1c202812f54f5134000499d4c7e020e8cf78ac7724a495bba, 0x7aaeb0f18fa782eede22014a28360b3eb4ac3e80021b408f95eda27456f2a0b241444e9c7d0008fc041d19ef1587e87c9d6252f55f8ba83d43e4003a3774edcec1e27eaeb11a0b77863d07c800180040fd47e1e0ee9d19ef, 0x49c7c5f940c7aa4ad15a44420f709c205824f1d2a0c000087d113e5270001e6beb4ae4ac004ad95c3e8000103f51f8780fa9547265581d95a3c0000f0180040fd47e774e8cf78ac1f3295d54ba95a7a1063a9817034f3232]
private def c_0_1 : List Nat := [0x91a528003ba1800423f42b7467be438f090921a4293c0003000847e8571ce419ef1e04ec000f0418805ef8f0001011502008243c0000103f51f8600f09603ea52cab774e8cf78ac7a67f4e63a93d0fc1fca34758785d5bb7, 0x1810ae47c918d441a49c8490b21a43c881e2809d53e643a811fa960000ee86047e85723e48c8e2948e23515f7cc4192a493908f0dd1c853c3219d548791922244c8a294001dd2388d4f088315f000ee89d93c9112264548b, 0x2c05889dc6a404419f84939864ec000103f4300a52952c0588f7bba7764edd593c9112249348a25722e04a2b43f0489d8007ccf09f2a522c4000081fa8fc7bc563d5774581dd93b3ac4f244160000040fd47e3de2b1eabba, 0x2764f12c24452a5bcf78ac7aa836584001f482ced4a579c7849d8000207e8603ba2791f94a9ef158f54a53ab44e835f816f0000414a9ef8e87923b4098f0528003ec7d695c9e000774300081fa8fd23e4894a52a7bc563d5, 0xf05e23c54a263c0047e1584eddd010856ecddbba53cc7aa0698d9068c45b98d000ea8f10f9758fe51a18d0000414a9ef30ae94f31ea812618000102767c4fa94a30aeacf54c1276000e51ce76a614003ba180040fd47e, 0x31a4f23f0ac7aa4ecb020d4b12c07d4a53c2eb1de99c7eb02d0621e7bef952a9600008d119bf93380009d9863f8ee8600108fc634e511539d295f8c0b772ea2571e4960ea90aa337e4eb0f198f472875ee3df48a95de518d, 0x252eac961347b44e8b7c093d4580000103f4301dd0a73de6349e13b2c0eddd296233e2cddb1e37588a90f3bd276000081fa18029cf798d2c058a3f0ac7aa4eddd42b909216434879103e5013c133e000081fa180ee8539ef, 0x24c0007c226934fd5064959303e4004657b23e0000103f51f9dd0a73de2b05f13b95af4e528f9258499dc9297564d07c3da78675cb024e488fc9e692b4b27a5ee0be0002f89dcad94a040fd47e14e7bc563d31f2499d4bb9, 0x40a4d1229622def39d8a2531a001df3dd3a25bc004a22c05880047e7a4580000f88e726c934932591d23b4784668c9d4bf58167890a3c3438f80e61f17befb122134482891f993b0009512ac1126800248492258001218f9, 0x752f010e9a800029ddd243474f00cf8001f11ce4d9269264b23a4768f0634e59e23c32fdf13c0752edd22231268905053f331a0009d8f88e726c934748ed1e23cc7b786e99271f28fb02df8ba54627a0e540a7bef8520a3d, 0x8ed26ddd4783506f1e1ba64726f0004748ed1e0e81bc4868e9ef9bc0007407cbdf43afd4ee2047e52c0f94af378002503e1784735f121c47280df918d0011ce4dc748ed1e09d98d7c06a0549e227600053c748ed1e0cf8f9, 0x11ce3a4768f04ede09a87862a50e13b0004ede0ca59264b239c748ed1e0c6cb095e6a10e1e77c46a00013b94b24c964738e91da3c3c131b2c257c9b3503e0931bc7c49511cbdf7e47a0ee3f5350001e0ca59264b053c74, 0x82e298e100082e304608000be0b4378000b81a80586f38403d4f904522a2c4005f0dc17c0005c82e1a84d0a6502a2e0e8600d8424e100015429ddd4931571e0d424347467def9e23e67c252caf258636581c00002f89d9a8, 0x569913526c38c9bcc12894e29c8e10000b81f930a720001a964a7100105c2e1b64de0002f8864d800005c170b8409350000161713da6400105c5aa600002683541d4b600005c274940002e05f1367940005f0e47100005c, 0x7093fa8500002c2e1044fe0013d1c42120ad252604b69e80027501e1bd36a644f09e53d0000be1c53c8000d4171722780007093a27500002ccea74000709322c00c07080005c016ac5320000de304e11c43ca9292da60, 0x90a8764348b90f22a44a910012a965bcc40c782013b9478a440028f4b6a3c001c3494a3c001c34f49a1468000b817d342680009e8e1a6451618ce18000be18c31800384a1532286516309458000b905d39a8b00105c74286, 0x3c0ed8eabf53c92c46042b52b2d24a2a01672cddfc8443f215f348643b21e45c89914a480001017c722553b93c4ee23f1d5808fd5d41e43f52ae56cae9602b078cb11810ad27295969251504b379cefd23a9140095e423df, 0x1d4310732c71e6a304c0896303980000b0b82683507e0d617c0782d53e9b55899d0e309d4841d0f8994c180e0da2616b2933026040009c954788b4889664a4c0001017c721d41fa9551fa55cad95d2c0560f1522e94f53b9, 0x86840d528e4336b6cc0800954788f024541aef5e73cc0d28b8348001341fa0b80b0b81a82fcaa3c4f7df321f77e82d55a453022986587221309c4dc1d16a9cc1590210c718db2c94c2a24c11395669ee0fc3414a40d452a5, 0x54a99c622c72c29f56401b104a99470b60d2aad0593c79c9249398145c65da30b26b4e24b2069000db1a212d162e11170000fc17c4d06a0b905c0587221309e0e8b514c9cc158861366d8811c6592985449825662953d939, 0x8fc3005f010390ee5d41d58092a8f13b83f52ae56cae9602b078a9174a7a9490e6804781db3f51d02986587221309c4dc1d16a9cc1590210c718db2c94c256144982272acd3dc1f868b416f11414a40cce98a5140c92f2d7, 0x1e2780ea9e27eb011dc29174aeda011ea42aa487306901e0b54fa6d562674c507184ea420e87c4ca5a42900e03c27044a5c12eef52aa217ca0c4348000be925eebeb47a25d153310fe5d44b80013417c0585c0d61f835417, 0x4e0a840e0b4286a78ad9147065d5c33310d045000192316dbc8a00049d008eb3b612e39800097492f751ea3f79025c003bd79c8f525bdd12e0000589a0d41f83585c82e17e3f0be9552ae56cae960040e40c03f42b1dcba8, 0x32aa95a10ea18836563b451e61a1463171124500000b1341a83f06b0b905c2fcaa3c47800782d53e9b55890433a62838c275c8a4219c1d4f81f132ac93065a42900e03c270368894b8a71570c6250175520851d298d4c2a6, 0x33a628cd87184f074c1969300e20a18001341fa0b80b0b81a82f9e0468e9e551e24548b565bdf7d833d0f3c847e450740a61961c884c271370745aa73056408431c636cb2530a893044e559a7b83f0d1680a5206674c528a, 0x40349ef52b1f85f4aa9572b6574b0390300fd1e03aa789fa8e674c8d0a19f57ac759d791477af390f2487783980005c0be02c3509a3c0fd51a3a795478a011083ac451debce43c88525bbc7be8355598101e0b54fab1, 0x7a0ef502be63e2ed6001da2c8000fb164770768b2000954eb1d523275629d26a337ea399262017ee560fb164770768c58003ec79e01bd042a590004aa14ef49043dc2165600011481a8990d3df28600112a1977ef78b7914, 0x75479dd33f23b865c00226452ea8ca800384a3d3a98b4ae780c51810de990c1969300e20c9000016628c500001666cc580095429d268e6498ee920a35166ef8e91e3286ea9d618b4668c9efbf575702d063f72c8f490aa12, 0x45c000b24aa782eaa618a749a399263ba48287119a327c4f0dfac0b3fc7d8f59dc39a78e01be177c65d1c3df76a824ed3fb336000c90a74ae399e53be32afd50620f921201e848892520a4381932e8d4cb80074eed0f9218, 0x7e477103a5e7eaf4cca9e87bea44002033ae8b92f000954f05170002c92a9e0baa98629d268e6774904cdbac3c6f29df22e7c49551ebf23b277103bf532af7d259ee44efeccd8004a894e0a24b0007f8fb1cd7e4764ee3d6, 0x4388cdf13c37ea79ce81e332ef7d04a047a665c004aa14eee92099b7ba591e0baa9869347324c75878d48be23a0734cbbe17be86d0ec0b7ea8e104a0476b001ea9da522002550a7774905d61e379466deebaa2c89352aa3d, 0x5229c89fa9251260806ab35bca4d4a1a4366a794b9525320003537352e0000585c206a500005c82e295498000d61f933a920001a82e28a5220020b85c4b866c001973c6ed0cb800954591e08a749a399dd24175466deea91, 0x1da0020b8b41680002e12856c0003587e55cad40005f138ad00006b0fc995580000d61a83e2af0001a82e29055a000e100f0de9b4372715501b80005c866aa00000b0dc1b8001c251ea153d1c34c81bd361c63ca9a8cda71, 0x7e493ccbbb47fe85109bfe800909e78ed8148f123c1527c000e127a50a9d546a8f386a653006f4da1b956aa8346abd5801e0a40395a29c336ad5440c656c1748810a4dc214d9b5e1d298d4c0ed54c9c15081c168a5d4f13e, 0x1080002f8ee1dc0007c2bc418a81e5bea39caf4003d07f080d5e00049a90dda3c03c6ae40021b3c24f9d4c0b32e8e09f00043678453a4d27cff1f8a14470f55da1cf27c00053bba4869350da533c3295011d99612bcf38cf, 0x3b504df9c0148e210420000b82104200082eee9d522904116879257794f2d19bac78330c0fc1a57616e138ef84508e0ea83562439721358366095f12a4fcb24e288458e3d5702b34f61b61a8a52069940680953c9714b064, 0x4d30f620c3f8410861142383a719588c83063c944aae1e4000f1923220d847900027e571bb8ef00029cf0ab98f02accbba93cc7a0423f77f076442000386784cbbc04ae29d5cba932af28e6a0c540f2ce73e87daf60771dd, 0x25097d36a620ca144002bb84f0e134c3d8830fe1042184508e0e9be3483bd649c64e61441825f4da1952ea6214820c002c938c9695dab10a41447900e03ca214e08318c974288008709f0792c91ee3cd3b0f2000aee13c38, 0x4daa7ce3104562ab81b8003c620c28ac92c64fcae0650a40dc25b0c06e0015dc278709a61ec4187f08210c22847074db43684a2192ea62148194002bb84f0e134c3d8830fe1042184508e0e9c60606f4d18c84e63bd5d051, 0x56260c052d60100015dc278709a61ec4187f08210c228470754fa5a14c2d47428138c9744e03350431163961500b140c2cf26e021562d056441c0400057709e1c26987b1061fc2084308a11c1d06e40882a6b14898942065, 0x14fe1fb9d90100013d1c33c265ddca57752655e50a74182b1504047da7681abfb7e20292380a0001702f90e0140003505c010020002bb84f0e134c3d8830fe1042184508e0e8374ce9f83e3050c458c0419d5140692e033, 0x986784cbbba482935260be752ee40423343af89e01cd32af28e7be93d0029063d68087680c0007a2fe0ec80a00070d3d0aa14f1e055cc33c265c7c21c4a894d5cbe139af01d4a5732af295e9e63d0211263b930afa004413, 0x105c0fa7e060970e341a0b60b14d26d03cab94e0a41869b80f8000161842580050a708371c4212a2d252714d896ccda604e4a24c11395660dd6ba940940000585c8680dc0005f0940d40005c0bea0c0d00015429e3c0ab, 0x4e44fc04a89304acd6f2935286914f2972a4060001c24b20802598426e0d42d9e5012a45490090001f83527c0b60002f894096000e12850947193228b09618d36aad550ac01605159e1280005f0da1440005c0fc17c0f82c, 0x466060c6a38960fc6579d93e4fc80c00051ea153d1c314f1e055cc3154021f11cd7c286cf081876873ccbbba4668755cbc04ae655063dd7d6fa5501e87963b9eb4153b27680d3f27fa9901aa474d87193540a3369c4251b4, 0xf85f29fa0400011d3c07be724f83a3030000550a77740624012c9040664381a31a021f11cd7c2f4501008000f424401a0002a8f0ca5030735f121c0108e4c6bf2960766579e63e2fc40c00015478652be14a686df113e, 0xc2000352c8106000352c70fa0002e1250c60002e05f2ba1880028d3869e8e12853c21bd3686e4c8ab5542af5600782900e090ad028a9c336ad5440c656c1748826e10a3a4542634e012c1b2b85f2480308000d61a83e84b, 0x5481886207d2c253041a973621880006a6ee1880028d51ea14e127a4ea70cf08a749aed1dd2470c2a18f2a8b4c09a83126f4d871a0aa715229c94928930403559ade5300dd56063348a906207d2c23cc41882382a39b110f, 0xb6abd5801e0a40395a29c336ad4632b60ba429370851d298d4c2a64e0a840e0431680d8a729e0c6500040000fc1a983863000a15479c24f49d4e18aa4c81bd361c637ea18f2a6a3369c548a7227ea494498201ab781b9a4, 0x782ea8040180007000400800130c0400800070ce12854f49d546a8f154786528a77740223f01095a7bc5f0fa3e093521cb07be0610ea5440865dda18576af59f61da40476506bfe806080768618141893006f4da1b956aa8, 0x414ef864000901208618007c0f411d4b07e0210044ab1280007d4af108002553c10108e9f8062000e99f94974869363f01091e7bcfd1f0857246063df3c88dc0cc87030784ebcbf910f4ceda13414eda003e9488184004aa, 0x1d077de13ab40a7a87a8e8000820793d63e67a1f80f50008212abfc7ea9351ba2e4bc784768ee1def58f81f31f0f45ffa0a3b6ef8790003cc7c5f80ef000f81f18103f43b8003b680276c7680076cf18f8a057aa3a0001db, 0x7e6891182312deec8740000c2e984a1cb7c49552a49791121d21cbf3c2789f924d90d216420c3190ffc7440c484f3c769df76cf192223c8243a00025449af09d5a051ea3b4778ed000935ffbf34aa9524ba433daf752b3cf, 0x90ef892aa081da3ca4348590830c643ff3e6fb9ec20b1d00024992c190fcd12230462ef9d91df1e400031094396f892aa543c29364b8ed78524d0292c1e432118bf31da00030ba67e49364b9e212872df12551d124c960c8, 0x1d075d0aa164bd2aa52bc1030f88044931e52c8964af1ea3a0004b09623d4001fc3faf58790000c2e9a4ba431d0f01ef9e21db295e84af9603a0001f03e63e121ab9780788768000c2e99f9497486934311e21283a2441cb, 0x3c6741d6a317be8e9fa9dc408fca581f295e438003f274c75e5521592e935218e820c8dde03df57278ce80ed74e3dd073dc40663de22074a3005f24164ac90a061ed20e91076800798739f59070011a9ed0f7000185d33f2, 0x9542f9019258d44180c3e221c4940020342cfd4ebcaa32a839ee10f780f7ce81250012a85f21d7548688710f000f0652bba14f26c934932586f1d24b221cea518bad39e3d6579fc3e4f85f92383b6eddea9d921c001d24a5, 0xfc90b2151db009faba63af2aa4ba2e7b465507128780869293e378873c951d17c8fb51b256541031fba2b43f04c9400092eee5e7a42254002553da32a8b8f196474eed0c7bc448888d28bdf7c9058f725620e4a0001d7, 0x250959504137ee89c9f80047c8ee01128000fd64b9e87ac799d5bf727ca809280092efc9d321542c75e550ed7eb00892a2e7764a0ca9357547a1eb1f13cc65dd5bf727ca807680079efb8e713e00086918bc03c6591d3935, 0x31ef11d3bb44a49450c24582cea9fc242416539fa15d2c6000f1bdf82c7412b16220e7b4ae80048889d06bf129c0025520f32afd4a60007768ba5549742a859073f58046552713532ee91e012a4a4f1092be339e745ee3ed, 0x1db25c9f94c2c6ea49abf83464fc004aa754eed17497752655e012a402949501a33d049506bcd7d84f8d1800788eed173e339e744b118d34600008185902f49e820e31a001ebbd441c614004977765307693f45d2a8f1964, 0x48693e5fbc046e8f8b1bda396f88b03dc02123cf79fa8572452381974a61a43c8991522e044092708ae091630007852c3dc396f80770103df2b4a54ab75689e044094448ae0a9630003b64ba2e27e93d1bab927e001dda2e, 0x380ee5519d1756f8df29ea982704002363eaefdf29d1380000d19e13c4ede4bbe0396581f123b784f1d65be137891d061625467d4df0003c2789dbcbf25491dee23b4aaf09e31df378000081ef0d268c001d73c278a4ba4d, 0x3967d1ed12b41af44e4a52266f1d1d93f000f8ce79fe3ece9ddf3d645e805e01c9000784f14bf25695ce7bcc2560024b9be20c784f13b73828edee24797f1bd2cc6e8d87140016076eea64bbc77788692920148ef1950162, 0x540f5a0a9fe478f54561e400068de8c9720d1ae36933392805503d682a7f91b3d5158724003c078e95ce2bbe7ba724e48008e4ef5ee1cf39200237c718e071400254476f1cb18001db25c9f9e23c275cb1ba976e68cdf1c5, 0x95a790001e13c525ddb9a32c67265f9e47c4f70832598d4724001f4256790003b72c691ce4bdc392001dba472c668e4b9f43931a8833e1404791e8a0c408f00e4800346ede4ba0d7a2725f09e4418811e01c900068de8c97, 0x107900013f1db25cf11e13ae72526a4349f2fde023747c810f23b674a8bcefa5a3e07ddf11c9000e963ebc201080a3e4017ad1e855bf8426ff5ec1ea4b40024bbcf4848add422f00078523bdc3967dcfa3d6404f09f0cab, 0x7491e0e48001db25c9f9c93c868d2d1068d51aca646d4b8e923c0ab32ef01d4a1d27e0025523949c915ee25c29c835d540226a811d4bdf3a09700046f778f6ce6a5c0012a80c00821ce91f12394b40025549749eae5d2237, 0x125c7693f954eb0559c9152eeca622e780f7cf2218448f11ee9d23c80024b8ed27f2a9d60ab3922a5173bb298f00b224e7e6e9cef40241a8560a1e446c81a021e4000f160b1dd44aff4f2000472ef454a4520d1a854800, 0x92e74859be37e69460b24244b011d89dd4ba0024bba746a905df25c000fd5d49d84b4000d193f1db25e553ac15672454a2e3c8869293f5752f110b2012c8779e93f34b4890f20007ba29cf5bac460ec60696f4848d9ef25a, 0x3c4991459832d29b556aaf560078072b40a29896b07f2ec99c0005f0fe1fc0005f112988004973c0748043c31530211ea417ba97c004973c8969132311564fc76a1a780f7cec1cc4b8780e925d1662a63c4084ba001efbc0, 0x74e905df23d7872ad33caf9643d52f80050a9e9479c24ea70cf12670de9b0e32863ca9a53026a3369c539291512a48c100d06eab1520ea18836c3e8f351898848b134ce0002f8911220020b8cb4d200147a8d3869d4e118a, 0x4f707e1a0a5206a29528ea18838d638f35182244b31701e0000589a0d61a83f05c9547880782d53e9b55890433a1c613ae45210ce0e87c4cab24b480e1381b44489603eb3d9897e01e0024992c92e89918bc07be731f025f, 0x74e905df25577af88679f648e074168009264b12d21d4a8812593c377af887acab01f2bd510cf48e07c0005f01e03c0009a0fd05c0585c0d52a8f100f14c32c3910984e26e0e8b54e60ac8108638c6d964a615126089cab3, 0xf8001e90f8418898ea2134161c9f696f47afc91a0f43b4739fdbe143c1c80025945afc91ec114a6f0a099da48f008390004832051a96f0e20024b9f2810904fb3dd0da000d1a5d1da4fcf24974b48992f81f7c124c96231, 0x48a2680041478094ce622e1120025120b4b2fb8430001f0905263d24161f1f12544ab045df3dd3a2fb52ca5810c1f0003d21f082d2a255442efa08bdd826fc8e8bde7dcfb640a1f48af82049e810c00120a529022cddf1d1, 0xe4f003e2544ab045173e07ba5bc433ed3dc2252c3fb79a758388007da9612c8107c42252a09b45cf5ce64bf426f3c4d1d475229cf9a4d7fe224002584b29510422e3992fd65a05134ea5fe23e43ce984d8003d0885f83a6, 0x1da4fcf24974b48992f81f7c124c962312540b4efbc3350954368717e70210a24e5440b4001a392e904b787142a85a010720e2000080f849c8ed4aacb54091df68720001c5eb871000f49098f841693126a41772ea438be2, 0xfc1a93e89b0001708689a000f85e31ca1000013a18a0e21b037a864d21f1a286c00105c7087c0009fd3207c4b63083609a1001b00000b0d41704008000105c5f89a0001c4c52743065a4beb860f8000059990e2000d1a5d, 0xbe0c4188004f4a3d429c23869d52a98a3c078837a6c38ca18f2a694c09a8cda714e4a4544a9230403559ade5300dd562d0134a90cd0ea188d143e8d92c23cc4d88351806c4126254ca39898a2120ca0480000be24048000, 0x336a71442b518c271370e91509c0258a257012c001c255e731efa554a8780360802448ed823b609a729f60a20001709209c000789d323b4aa3987c2563c0761fac0240a759d2bb648292639bef79c750483fd5160c418800, 0x1008eddb1ca7d89292d84b0de9b0e32863ca9813519b4e29c948a8952460806ade5300dd562a41881f4b08f313620c28049104a385112701a0013d1c250a9a0e62ab4aef7d3228b4da1b956aa855eac01801e01c1315a051, 0x51660cb4a6d0dcab55405b55eac01801e01cad13119b5381fd5a8c62eaad82e90a4dce18428e932698d4c2a64e0a840e0b427aa79b59520fe001041d57f012c001c348a9240680d000a153d1c24eaaad2b9cc3c0f7d2a86c, 0xdcab5541b955eac01801e01cad0cda9c56a3195b05d2149b8429b31d298d4c2a64e00705a29e2a45645100d0001a9bf0a200070d42a7a3849d546a8f3c4e991da55314780730f874eed91204b7ecfd6011d440aff448264, 0x3aafd8b01e7062000e10e63983e12bbdf4aa7803608006203533bf53aa12e48493924034001c250aa353d27551e70cf13a61cc7307c2577be954f006c100959f800d79c1fd20c737de12d051d47eafe6023fa12099145a6d, 0x8225bd22bce0620007321a462fcdd3831062000f020a3bd242493f592729818800384a3d3a9cc1cc3e0f018a01aef92abdf31660437a643065a4c038801a000f01cc1cc3e12bbdf01a0c639a24482e9c06800442fd4ec208, 0x7912d1a327e3b64ba3144c9764992c4be07df002d3b0a8018bc377af88f00cf3f83c9d3a587c29320920680807c001a37c07324ba269264b1503ee4aa034d4031498906024112def39dfa588264a1030310008c604031, 0x4b2839e03f8408a8c188003fa7f09e2475440750b3f80960024ba414987909f81f7592ad2d1a31da648ec2673c1011df23547aef5f11f605a03def9cc108fa522a0e968fe2598f5062001f00cf3f83c92c3e14230490302d, 0x14c8090abf8546a811e41214a001e8bd63fcfadeaa0a14c0012ca0e78033dfc3e01083d50ecb314a0015107f42cfe048000544edd0a1d68021fc0013f03eeb0f21a31db25d26241062ee4efbbe46a8f5debe23ec12df03e9, 0x59691df6a424573045a8004767d1f08a50000c49f81f7587912d1a31db25ddebe214a859fc20c428f00953f340877cea2237c0ff5df1fd0967b52b3ee096000d1be227eef4f201f7592ad2d0ed92ea89272473e92d1f08a5, 0x42a80c393f77c07d4f54c116a000083e045c2d47c21542c97a013f50e4e991a3f374e829039d314ea8208bed41c1c8000101f124249480927209f7c8490b21a4381a42a85901a5e7a2fde013f545cf80f31f18108d1d323b, 0x1eaf0259a0c452a8d501f57d412c0023b7c2295659ca48ef1cb125517e201e71df17e001f9256416ff45faa052a29d271084567a9f59ed7e6e9ce98bf000851063f33daf752abc07be7305f80042c80c392a33ea1c8003f8, 0x90cb0162418a81e71ce17e0024ba1542ca8d502367bcefcfa9df0e4f59d3a573dc5bdea9ff14a001e012a4a4804efbe57ace9cf70720003b4f201f062241274b427eeb255a5a34725c25a3b14af845a87217ef8042254, 0x48e58870a0d3ad1a8e08c200068e4b4970e495d062a35408d9e70cb3be5bdfeba73fe7b5ea8e1000f79df9c83a92546580047725c8324e9692ac611c1394211ed0f59668a4951d439cf5c6100092e950b1c6a7809645f8c2, 0x3ea7a852cc18124e9ed0c20007d48a8a50003b4f201f0622411d84b27eeb12d49714a308fa3db48e1c8eb3c74a4805e32a03bef383900092e1c870a0c546a811b3de0e4000769e403e0c44823b92e12c8313f758968613db, 0x3ea7b5ea9020003de3546c8dcb2e378e100091c70a0e8df1aa3646e1840024b84b20c3b4f201f0622412713f758968d1a3b0e4fe10aa037a2fdcfa0c21c2fb52b24277277ddf2554a2f1df21ca0e400123a0e5963dc70800, 0xd8002013b63ac1c80003103e790d193f1db25c4804b20c1c9dea47184385fc259204f01e69f44027585304b00068c769e403e0c4484970964189f87277a309e92477584cd2cbc0254f35009df3a875951ba777cf5dfea0a, 0x3c01c9274b4966e9e4b99295668c8306c7be730f70841ee2420a24741a3d5debd17eeaf1f1a517c87d4f5409120000f213f03eeb25584b92e648363df3982108325a4ce3b5274b49668edde8f5184fe0480003847812906c, 0x96722c7b00f096000f81f77c40c40013f1db25cd19e44b407dd6031096648ec2673c01c9274b49662405abe1476ef5f124719e299f020203e000ec1e00e52acfa3e216a0347a88416a000f225a27e07dd604b4ce3b4189d8, 0x956780423a71ea240f50b5460ff259a6716a001e03df399051069d616af185a8003da889f4c164ac2d4003b17e8750480001da07d27cb492e90c9fbc377b2ad238317d8f7cfa3e28fd23e56c2b9223e87a81990f2264514a, 0x2c4f5d2c20b7d4294000a53c0ed8eb1ce7e2ec4f50a5000eb0043c2810739183b114a0007681f49f2d24ba4349a4fc25a3e476f01efc143b07c0fb9cc48ef85f02032c4f48fa8b5758f092f9d614aff025800780f7ce61d8, 0x786ef418be2956f7e3f01091e52a15c9130c3e8e40197d83d643a589672255bc8a58922deb00f43a75917bb016a0000f93f1da2951f3c37c52ae568a500012c7681f49f25d21a4d27ef01ef9f0062f8101a53496f49f08a5, 0x92e90d269d6404ed9d2bbc3be8bc6100092e90d268cf3f89615b8b5184759db3a53be8bc5a8003f9004792c4428f44610003b0781eb3b63ac2d40049703e90c768a516a8f9e03df398294000a50963b40fa4f96925d2193f, 0x13aa44cdaa80660cc0005f13a274000654f4128250004f470c818650ca00142a7a51a70d479044d4428cda6f0ca1bc5226456a1940005c82e290520000d4170328650001a82e1052080003505c60a40c003e17ac80881000, 0x4084089f256484455ec21325924dfc20e7d20ec4e80050a9e8251c30767943786e4c8ab4d49af308abd5805256866d5aa8822c46db203b000a3d3d1c30caa3536a6f5167193883328a52d4903b080c381d800384194e1a7a, 0x954725d60ab13a0007681f49e12e553a47820202580092e07d21a4d27e3b4258a53eef7d1f3c377b2ac5acad7c003c613f113aed9e69df45e12c0004b03e9349f8ed92e90c529f77be8f9e1bbd16b2ae56be001e30a00bf1, 0xed8eb3fc80240d051ff77c40c001061ee581e8a0e14a7a8e73b1206000830f79663d4b021541cf45fbbbd578294f50b5762ed8e70c20007d4f540916a001f23ed4a2959df0a500125c55c78810861123be7ba74852000, 0x77a9451b18d7c6240f690300125c9f81f49a3b527cb409690d1bbdf3e07dde009d398291d61e0956210613a720c3dd13c14476ef50718d7a44120b256484f308291520a001df3eb4a27b5e43fd3a84140023640087dfa104, 0x3ee274ec1cc1ee291d64ab3c021061267206415fe21b44f0500f8004048360a10500125c0fa430968dde013f1da93c4ea4d7be291d64b43e07dce61e09562106126774e4187b9d8206415fe1d642a835e63d28289591dc16, 0x1843b40001f7b67a5de49720c12cd194c82894a09a414ac308708e10007a5193dc7da884f51ce4b4eb87080041c8b1e93f3414308004974868de0a09d000386353bb0960024b8ed27e07d26a4349f2d02590646ef01ef9f0, 0x4b48d12e22d97e3b5e91047cef20e88b37e6308ff96f206000f49ec7d83b4003dc77a4acf48e100125c8304b03ef6dde1e913a384f0a5a4683b60a2574b304dee0bf46a81df989d000274d1c9720c12c0fa5244304dee241, 0x1c240d2ca37780f7cec1f0398424f49fe14cfad012567c7059288e100125c8304b03e2750f0e14b240d1bbc07be730f84bf49a839e90c231a411e44162de909059ff7e8fccf51ed7d64240049720c12c0f89d43c385071a3, 0x7d92b4421fe1eafade8a56404f8d2925182c4580001f464386553aa9652944ea1e92e41825bdc41c580820f57ce3e88190946a434818003fe861f990d0012a9d516f228eb88480003f25d208c22060000f89d43d25c8304b, 0x46e8852d11600125c834aa748eaa591038d4eec8180094a835220e12068ddef9f03e6f44420f5206000d1c027a28050a3c08025908180092e90ca60e100125c8301f46412c4e8e1955295d54b22064592194c13a000f48cf, 0x2660011a924440fcc920003fe81cb012400007c4ea2a92e419191e92064587ba0d24890d1bbc07be788f81fe77af45eaa1e3fef948b00003f25cd1a5a7a27b1eb1d8402831e012400007d1909d3d240d151cb3faef50f3e6, 0x488fb5e74083a22cca60003a4529ea963000f724ba4d4868dde03df3e0f44a53d57e6749103be4ad059f6a364007b5fa14c000828ffbdd77c748a500092e4187bc6a77704499a5727e514003c07be7309f80003e8dd10a5a, 0x3a4f19df0a539c959e719900125d2e1d2166fcca516040681df198600007d1909d454459ee21e2988364ba4341e96a012344890205aa4c7db02515981000835ee01f92e530d1a5a7a28d110a5c7cc58de03c741e786012a0, 0x92e9052b2577da7aa00bae414774b03f442c8da0141646e40c0001f13a8a88b3dc248514998b516a000c0bc016af7c5a8003c407d1909d454459ee21e2988364b9cc30c8811a25a49a665019602c452a00a4416a2d4003e3, 0x7d1949713a8a88b3dc16b2a9d5103212274003ad448881df10900007c4ea2a22cf70921454642d5d2244954ea906c972064248a1627daeb90b242804fd1269dd80240c0001f13a8a88b3dc248515190b574891081a0d, 0x45433d21a2d4b44500009d93607d19497955295e081892720e590b524c4b07acaf2067a4fe9027be8108180003120c5acaa78240df122a49640c000189072a9e0a327b887901bc22c058a15be139c7a9d71030011fa158b5]
private def c_0_2 : List Nat := [0x22c0000f9e92062764bbe143c451f02027a2458a294c14cf59151fe7aa84dff21f457054530003b0811e014c000f85013d13d84cc8121428a000f619c7be811013d62660000fc974868312d3d63d84580010303f25ce5bbd, 0x34690cf83ec7be604cca0d7b44510f255040298003d57ac850cc80003f25c531a34867a4f83ec454f7c8189d4a8451de9813c4604004ad22c604004a5956020538103de2f8f824333ef01f84094a8810f53c37ac785013c2, 0x36c0024bba845e908f13ce3520010f3e192e7848a9ca39c909f03ce4968a8ce80092e040f79a316a90cf84832287a9d41c83024547a181000f71e1a2a97e604003df7d88a9ee21e4aa0808a00013a07e4b9e914d1f8081fa, 0x2740f90314c605f121e7c325d26a43382791659ca7846d92e9e045e978003c236c77d2e8007c4879f0254406580f21e4000f5e5120b454faa0a2593c80024ba4349a879f09ea33aef1151a936cf08ef9c1000e9de3220, 0x468fedf8be03ea80c5616014c0000fc9713a40c531817c4879f0a5e4b46a4f09ca7c07910199d45a2fc4e80003e2984e903302f892f25a4428d10f3e192ef09de3c7454648ec00d3c0f80f23a74067a926160353010ea1a9, 0xf0453c748ec6063c21c4668c9e1c0b2068e1f0903000f0652c932582b053c9b1f32c8c0bc34a8f7cff1fd95ef4e58981000e924992c15840df0933753034f1a3075a604004aa7827a4e6bc274a8e0818007c4968eb1ca, 0x47a87129baa748f85e14931f2f01259817706a512bf441724249181000739f6a58454fa8f8bf13b4842019a90012a9e08e68e726c7c9e3302f890e22075a604001e33a0f7cc0bad4468c2069810008ccf3bf5412811e9981, 0x3e2769f890300125d01a4b2c049a1590300068c4e81f39c29a550183503e5d724c3ea8c2050a6000f064992c15829e4d8f977440df121c4a8f01ef9093a4605f9a24440f747c80095429d268be774905eec9b498f05f1255, 0x540f91223f7433024d48007af0110b18100125d212367bc40c001a313a07df0be214c40d2d1d63948d1f03fb406581eba1314c000531a37c526c4e81f92f2aa52bc10306a101c839643e5d21602c4f5c81a421ea960423cb, 0x7f6efced25e0005810aa167f8fc5e8bf73ea7391321a75086512c16432000d189d03f25c819819025810aa167f8fc5e8bf74668990d1a9780f7c9f9f12c8290d480013afc64b90603e3dcc6bdc2c4fb49221640695921413, 0x14c6a50ca614848d9262657ea8d12e3f38147fce00a6000805064164ca0024b89d346298d4a1920c07c5625e4028320a3c03b0591f9a34817034f6a5f41a911eabb539c9840046a77697c000ac13a07e4bbf55410111a200, 0x92e970d4a618089a1208b346a7d8a19cf7eeee0ed1a900102934268000fce041dd49cee5dc1e34d00012e4974848d92610377f028e71c07cc9493080003efd51a25c13b25d5025e49840df9c0a3fe700d48003462740fc97, 0x3462740fbf374f028ef3a93d8985f09fc3ea4f9f520f27c000531a313a07e4bbf54687b0d4be139a9ad2124c7e6e9e051f57b0fb8eea2d79c6a40026a3ad2a80c0f94d6001fd8ac258fde49a6a0002980fbf53d88cd1a09d, 0x460e9d39963000768eebfb4e60008325f2c8f6d06a447a2ed1009637cc58c001a914c68c4e81f92e9089f2344b502d3090646c40d2fa653eaf6de8a0d27c00252caa7c2060d41fc9272ca5792c1ea9840024c92e908d48a6, 0x3520007ba5f1e4758b180020c735efa2641883dfba5f3ac4f8001a313a07e4b8a63524f8b1a344667b13590639af99ef9fc41e3dc53000434805fb9d6954ea8e680042c96a05ba981a984b216339a7d201bb83b473a40bf7, 0x954385d53df43458c0049720c07d1989d3d84f8b19a97be869109f4954ea89f0003c2759debf17ac838fa20f3e8001f8bf77f88d1fda138067d5ebbd83d883c0049720c2740fa333d84f8b1a261c2759f8bd67ee978819f5, 0x92e418531a31ef1a92f9ca398759e8aa254097a0923c3520024b90631a3dd2f9ca3acf58c680027c2740fc972c6759f8bd6394635efa2645afdd5025e7da7d4c680013afc49f01f92e86910bf77b8978c69f531a0000fa33, 0x13b25cc69a94bd2a870baa4e6869e01647e67d10c9033029a0c08008168c50d40a7805913980031a6a49f01f46868c4ec973acfc5fd9f42c0fdde8a0e44c868e53dc7806192f00014d25d5025e4147fd1e1032deefcfa000, 0x21a002553c10108e1d2181000298d189d03f25d1a23327c9ad2124c7e6e9e054084708f1173e077ef7a091d6394745223d17d68289f00003e8cd1a09d92e4f8c0a1639a58106214780fccec16427c0009f01f468971199a3, 0x39a581ee201440f7de21d27ba95932a3640100ca700019e7adf1a52440f7dde9d039a0012e3f33bc6a40018120c97cb24aa748ea91c24421a5806798d75afccef18d000860f5be331a000b2214402435f9bdf788890e93dd, 0x604b21a903f25c8325f42c384c6a2813a538e4bb4156778f1bbd3e88ed2f1607ee7350694e00125d00bdf3a4f752b26546c80201a5e0012a853a357e6861d53ac440ef4859f4000590d481f92e4192fa281c2858a724e, 0x2c03840049720c274533a534607e5525f756384559c9488f35de164470539faa342c64d5d7bf33d8528009603ba856023d12067d40080013a07e4b8a627c96a05bf5752858c09064be384c6a2829c8110e3df7b8ef4e80a6, 0x498f39dfbf381075d1e1d3778f84b02443f873df48e10002984e81f92e0052d23475e3849aa2675677ddca4246cefc008007804a90d1df7564d40009d03e8d1d7c9720c781d5a26434f7c9f9ec3a43dcc30b37b8fcd0714a, 0x1c2780f13c2756f0d13253442f809f8e10002745301f4b48d1d780174a68e4b8e17804a9109df7c4f0de13ab3d872e49be0258811011455409a8fabee1c20004e8a603e9691a3af466005d29a392e95d1322d75677ddca42, 0x46089204bfe77cf749a242478219df9d129c001f13c33964f80000b3304d400224414fcc70800955295e081801120e593a416a30d1d0f57be210f98a6000274533a5002386551817840040000114c68c4e81f92e9691a3af, 0x49496cc197b2e6e44c8800016644c68007f8ff8eb20b784819dfbde2de61800213428ff8b180092e005218a627f20c5a93e49a30c7093403e8844ec0a7e6851fe1d642a835e13b019e730a73ec3e25380025515725e3c408, 0x78673400008474952043c3468618cc0003c2789d81860007093ac97002936418b5186385218a626a2740f93f27c8852a94e46058cc319131a1bd430de1acd2ca700082e3586b00082e3786f0003849d4c6a4d26a99145a79, 0x1eaeacf0bc33ac9340fbdf27ef00f83e03b002129a037f8f851a20f81093ca600000325d218a649a2740fc8316a30c7094e7c0020a64b21ea661efbc039a92d29bc23acff1f8a3474f020e92447d23d40013f780210f14ab, 0x92e00521a4d03eee1213cf79c781d3bbe4585300000192e90c5309d1eaeacf09d6786fdca64a64a8955fe0ee3b0850e514e7c2080080f50007093aba926a8f926ba643cff0c69910dea186b0de6965380000192e90c5309d, 0x1dc0064ba4314c3d51f09d03e884c319829877c4024d74e5bd2b22429c760ef3fc42b00d031d4824581068cf29c000ec1cc7f8759d29f5478fb20920d3bc0004e81f44261a4bbb03acfdd0514e29c000081ef390ee0cc000, 0x77a539df3dd3c077ce3bb0764f3df11d644a7adfbbf33a671c00256458e9cf01df79e538000f500325d218a649a2740fa544429551f1861dc530efba729cef9161de4acfb4fe94c0000407c3ee7be9592abbe3bc0012a255, 0x48f048cc2227c4ff81692900125c0f89d002935218a61ea530e398677a539211f43bee9c94ba5760f30ec2477f885508c033e8000eb3fc40882494be27c07ac78929000619e43a8444895d3bf33c074dd83f73ac7d000186, 0x79f1f9213e27c0ee0e59290005307a80192e90c5324d13a07cc33bd38e7d094bc879e760f000f74e889ff3a8330f8816929000040f79980007d24b81f13a00526a4314c3d4a61c730cef4a71df74e4a5d2bb079876007a58, 0x1eeff1dea0d3ac539e614c000f71de9d02520024b8014869344e81f14c3d494bdf27ef00f81d83c0789f03a7468ff0eb1054046d9f13bd3d6539f48f50003d400c974862992681f2984a51a23374efce041e03be74d27a3a, 0x7804a48324d13a07d1a14c45871ce93dd430eacfa10b754530001d83acff0fa00003e2764b8014863d48323738e9351a14c78042d163aa77c860e3800468f009f9d83c43ddfe3bd41a759163cc38e001e04aa3c04fcec1e2, 0x3a478c8593f1ee9611420e8290211c24f7c69460b3c84847760190b00125c00a431ea8dde014c4b878def9d23c0935f989d8144a48301f4be42dd225841c93cf9c14470f8d28c16790908eec032160024b8014863d51bbdf, 0x3a47f9d3bbe468959163fc3e9059f6a0d778818f6bfe38e000858f503e880a625c29800085c9700290c7aa377be9340fa512488820b1f77e690903bb8806774a600092e005218f546ef01ef90649a2740f929298972053f3, 0x70d38a25000a3d302090009e8d29a50009e8e31f70009e9361f40004150e24b7e2e91221d800042e4b8014863d51bbc020c9344e81f27e760f10f729871d0e1f438e00082a4b7e2ff1222348107d0003c03b04fdefbe3, 0xa3536a74000128c21840001bcfa1f734a824cda254bc54544a654d09a96f2935289ad4f27328069400065280500001c352e9cc0027a3669ac002855669a8000652729a00028f304994000652a25440027a0caa153925e, 0x1d22a13b9a45009c00e2c6280a05399a5000194a92810009d5532800009e8d21a4000a153d2b54fe000e101e4fc0013d0c64fa0013d1b2364000e1aa84f8000e1aad4f6000e19c23ca1bd56aa855ea700f2760009e83706e, 0x20000f89d92e005218f546e42ce39064be762553df3e0f0126bc43a478df1bdd3e67f52b0c2149059e73ed7568d90ca0a400fcdfa1a513a000d2a645166113a06e4ec9ed3e1b24faabd580524fcad0cda7f4dca215b05d, 0x184fd8f01a5416fe86100092e95800a5845041dfb1ed416fe86100046b25c831e23a078e5525f248e9c94a18450ea85200000325cfe9fe7a652a3f3d013a0012f8f727e07c0049703e005218f546ef7de010b13a490a61d0, 0x92e4180f8a482c8d92889d002748fda5c77c8d1162417da7b606bf4400f409f9f37682dc0009d92e958523be7ba7485200014925d2125146a004923e7252f21143f0184fe45ba5c352528eebd08087cc520004500064ba18, 0x7ec8c9143ab7eef71f6bce39c815f28a40012a639c8393527a4e49d2980023f495216000f19e0414385003f37e88b0d2bce1ea001ee80192e9711222c7b8309053d327f2a9e23aa4383080047e7a0fd89fa1c788308003df, 0x242e50bd01865824c4a393e532544a7948fd919a327eaeadfbc0b42485dee21c40b04609be6488729ff9641660024b906002f7c0f89d14905928a3616e2cdee8c23c078c7ac7e217285e80c32c126251c9f2992a253ca4, 0x14890cd1a57002ef8f18b316e42e50bd018726251c9f3ce531fb4a894929c5980092e95d21801418a81fa99c45a2b1e71032de2dc0049714895ddf1e34862cd062a07ea8b5f6bce2de2cc0049714895ddf3dd3a490cd1992, 0x92e95ddf1e316e42e50bd018726251c9f2992a253ca47ec8ccf3bf52c0849043dc16600000c9714890c598c24187fdfa99c1480024ba4334600485ca17a030e4c4a393e532544a7948fd9199e77ea490b02127b830800497, 0x325c522374a42cc5ba01540fd51a221338970a520a15878df72362def20520001662911b9a30d80064b90b942f4061c9894727ca64a894f291fb23346479dfabab7ee580ac208398729ee3ec4202dc000a446e68d29001, 0x8245bc708f433a72a05bec4883d4001a31480064bbe278678a52bc1030986578081f260467a4249900605a2a16f0546100043e819fd0b700029000a344426705624c74e780f1bc316600000c978fc4b06181a03321c0d000, 0x43cfba05a0b47700c61000346f849619d25800206c0b476ee2019da7aafecf692c0006a1183f9248000d1be045d25d213ee1ea491e123c43d02c7a800346674e540b7c28f092000002fd50a24c7ff25d213ee346f81173bf, 0x2580013ab43314000961e049a3d4ac1692f6604b48004eae14c080051e5ecbd80051e5a4b480051e60cac000384628960003844d47a8000032c0524973462cdfa9d54283092a2554108b9f01cc3c43d6069241e8729f092c, 0x33a694e80ea188334ec0f35189884ab1519a000e187d3b00013aaa43a00002fc1f34a000e103733a000f1264516610bd9694e89ed582b44c42559816a00017c4a895000128b51690009347a9e02585a53206f50c3793498a, 0x2900d49718490d060b37ea2cc000a4002308311e22585a9e18c2000290008623c49364ba544aa8f8771cc19afc1ffa0a426851df1347bb001ec2283a2909e716a000788b506f3e87dd432091bc66d128334bca2532a68, 0x8148480022e7c04fcfd8001662900d49b00325d21a57324830d1aa07ea4991a2333388b40c3f015884cf124c786f39d38f4184730b51ca7b0879299d1814fad1e244824774003e1394f09e39e02d4001f03d44a6739f08c2, 0x7ea87129bf97c28808493f7a6748ff3be458755e12567da738f13ce21200110018212890e93dd212000d18b33baf7c5201a00325d050ac4268512124c7eb0591a2333d8e9dfd1d27ba81deba127c27a8fac0a4320010f23c, 0x1300ac0005f1302600005f0cc198004171c8390003c27c273859800002290599dd7be4245312c3e0788fd8aa7e093c668aa0002cceebdf0022900d4b0346425f11cd3fb29442109000290599dd3467edef81a00325d0c99c, 0x3840ad3228b0c09e536a4a55a96d57ab0306600072b40a20dc4c2d666a5c4158000be2341b80050a9d4e118b0de305431c41c87952529d4b698015a6c38c9bd38a72522a24c113934a0dd520ea1883443eb491e61994631e, 0xfa0000c0f44a678459bce166001d38187c04f8b50f443c848e540a793048e8a447d62340001a0022aa4ba437526711a0ac498e9ce9a1393668c9301845a831502573d8f89f68f43c2f38599d118494d0902b8241f400275, 0x4702cc0007d00206a5849b15525d219a375249919a2145a061f83e277a72cf0be0108ede55a387842340001a9362a800c9778090d2ba0c346ea5501264688ccce22d030fc056213498e9ce987d7b023459bbd3c2edde1238, 0xfcdd39d32720004681a154005d492a468670ef8ac74e9308480011a1f40081a9602a92a3e21672ae579e73f833ce5bf07c2ef51d238454ea460a34159029260c100102df899c4043040025427c021e18947e0785dbbc2, 0x3220000d10949a4e40096a182f8046c977c47f4f39fc19e72df83bd3e4960a74113d66650818226a0b5ff40344490a091820007093aa4d26a634c886f50c3786b34b26a0024ba132c700d1124282460800234338e9ce996a, 0x30ebecee83e15c7c0500ce6a8bc40283a5f0478004170b8280500004ead2cf800051e2b85700082e2b8570004eae44ee80001661cc38000b802c7d8fb000a3cb41cd000a155c1c60009e8429c4000fb8fabec7c29111e412, 0x70cf297b00006884a4d27223400bff3e725d213ee26a5a8553cf3a8ff8f6a202de77c7a87d4c8a2cac1842f69d0372764f69f557ab00a41315a19b4fe9b9442b60ba2708f0e91509dce227005ea601b1c639a488c08fb, 0x33689419a5e2a2a49448444ca9a1352de33a6956811f1349ace80c43b05847989b106a300d895536c9c66053314604c38343e027c5d1e57403f90c80050ac04f280082e1704f89f000a358418100070c418830001708f91f, 0x4d4b78ce9a55a047c4d26b3a0310ec1611e626c41a8c0362554db2719814cc518130e0d0f809f15c2e8f28fe224e050e16b0880002516b2d600142b594380009a80149a5a8ea3fe3beffc9c8f51541bcfa1f750c5ed048de, 0x10c00110a1e7f8478001ca7ac769ec4030408147f000182f80468aa21200526bff3e63d80d1353044e51016a1eb25d213cf7dc644ef9d4382e95f88807fc478379f43ee8654317b412378cda25066978a8a9251211132a68, 0x49a4e4c1220088828e9bbe0880003e9093048f80d24d272004b50c17c02345549726affcf98f60883d0f098610c8bc220004a8954773b81fc2187a00010c974ea11e40b00c430004aaf087a11e40a386019347ba5bc431eb, 0x27ab1939a8128000146aa1302000379f43ee824cda254bc54544a654d09a96f29352869135a9e4e6500a0000154ea40d00192e82909a142c7045ee9eb3daf60449f34850004480010cf0884800442879d808600006a4b909, 0x4e618cd2038170361782f219218c001c14322e05c00051ad010c80051ace8e080051adf4d20000fc1a9859820005013228b3089d0372764f69f0d927d0b6abd580524fcad0cda7f4dca215b05d1d22a13b9a45009c0c081c, 0x33a6956826b3a0310ec1611e626c41a8c0366884aa9b4e633029b160c600084a213b4ff8a01ed4aa991459844e81b93b27b4f86c93e85b55eac02927e098ad0cda7f4dca215b0e91509dd402703020701b13d58c60940947, 0x7e682909a1423c81601a42424f3def16f08800060be01541f42213e212729f09e1442ea51f24d4aa2340d00192e2249abff3e63d1213cf7dc5bdeb1da448ff8a00630de7d0fba86412378cda25066978a8a92512995342de, 0x814851153d682a8085b8440002343e8010352c24b8440202d6479ef3f468c7d49149b2ac0cc87911265052137bafa60025549ef0e01cbf3c276d223b60320004687d0342aa4b8c17c01109f2214aaea526a3e212729f0863, 0x5408d881bdd77e7440c8000322a800c9778090d2bba94688ccce2264b8fd8ff8ac7ba8d881bc93a2110000aa00325c0d4b00fa2340ccaa94a189e08181083e9d4a540103e5f13f0484930fe9fc4c28e022019000fb118933, 0x9e8da08d0012fcf0bb778c9111c412112000e10710e20024b90346cefcb7a57002fc00c9df758eaa5f9e176e701222388241f40046a82418c004aa7541100000192e2a80c84446e949d4a344666710d25c7ec8045620a, 0x526a504d0323a0a78622813b0584ab89b10606c24882344a6d470e5244d357b8b50522e1b00c11b03d0d5b7273069c7c8000945947a0000944b46c00051e5986080050ad605c0000b802c808b50009e819032000a3cbf8aa, 0x192bd57883a1f20020b8ca19400146b3d266001478b225a0020b8b21640013ab862120014797d202000f6a52394f95029f220c18ddf96f4ae1c4379f43ee235432090f866d128334bca4944a654d02a9352de530674d2ad0, 0x2e24d40025277e5bd053f33da729f2a4e80241831a570e23e53228b2b061080a740dc9d93da7d0b6abd58052098ad0cda7f4dca215b05d13837c748a84ee7113818105ea601b13d2bc718e69222123edabafb25a0f8998ca, 0x2f4a04848fb30ed5d7db717404b4bf98228e4ccee8ca19263978af20482edb515100002ccb18e000a3cb91820001289917f000a3cbd17a00070942a7a0585f4001c2318598001c2026594001c231c544002757185000004a, 0x434fd92916f414fccf6cb0956210e53e540a95c388194c8a2cac18426a4053a06e2809d93da7c2a2594b327d0b6abd5817d3a01493f04c5683a4cda7f510a013818156c1744e0a81324f53b9c44d67180e036530489631cd, 0x32c584ab9660cc26c41b1c036208d107a536a386612236461dd00ba6365dc7a3350ec361cdb7234e1e8001b46a05dcbb80051e5dcbb80050ad58da0004ead14d90000be1e83d000384198330004ead20cb0002069324b801, 0x77e5bd053f34ae68e4b4b07e01c40c88974ceb1274ab196ede008847f4728f91ed7ca915dea051f23d8a886f3e87dc46a864121f0cda25066979492894ca9a05526a5bca60ce9a55a0a4d4a11f1347414f0ea188345409d8, 0x7564e8258f782272cf40ef4ac95df70f07a2fe1083dc40af95e31d10fa001d4a1a4a525c83019002fc1fb2015401103d3b9808a8d0048175818cb79e14aeedde6a440f40024b906002ea50d3f6402a811b0634a41f526103, 0xea43d21d43494a4b906346065d607d4be3c092bf82a2765fb87d00006400bd0014798a88007528683d49720c9490e87d4be3c0caca577200658201108496021da24a001d593a1e00000cbac77325c833a9346004f0bb7, 0x3460043e9257a12aa4ba5277277ddf2577525447b019434fe03d1e12ee799e89da421011dea082ee0003ecaa3c325d293b93beef92bba943468c0c8017a0545fc3f71ec840ed3bd808820bb8004347a1fb15100080551925, 0xea514bbf0320064bbb779a3c09d2444b077dffc1578c829fc3f740a4e8003a90f48750d25234606400c977721f6551df77c9592b9257a0545fc0f62eef18e03f7420815ee3bd3961f40013a3cd049e8a1f40cfd0e0000, 0x2960013d1af0800001d86f3e87dcbda0933689419a5e296a49448404ca9a05526a5bca4d4a17753c700ed9dd0046b9cd8020009e8d71ae00070cee9dd0001a9bc1dd000a35871db000194a31c00009e8d5177000194a594b, 0x56866d3fa6e510ad82e91b1d22a13ba7008c0bc1f9c6604480010003da0093228b3089d03727b080abd58052568244cda7f510ad82e91b3885dca58eb2226b996055080000328550aa00146b7935c000328eb1d600142b64, 0x240e78649b504ee657a8031a8b989b1ae5d6150010000fc1ad741ae0001f83530d26c00146b3b2400013d1b023600146b7c222000251361d60002517608c0010824c00325d223ff004991459844e81b93b27b4faabd58052, 0x77a821d61df4b8815f28407fee98014aa4c8a2cc20462029d0372764f69f13e85b55eac02927e098ad04899b4fe9b9442b60ba37c748a84ee710bba804e06040e02f5300fc2f0eb27a579631cd2f47019733822221c2c11b, 0x34ab4149a9423e268191773a0310ec16113620c0d83f104a6d470e5234d342a0b508a2e17b8f4052e6c0100050ac0c2a0000021f526497346ea43d1034a49091b3bf2def40a8819434fe083063274fdced22939cfb10800a, 0x140003e90392e9091b3bf4a4ea50d07a4984183196f2747391487134606400bd02a2fe1fb80a7d8769083a6758ef6551df40a8212e3e5080ffcf90020de7d0fba862f68243e19b44a0cd2f292512995340aa4d4b794c19d, 0xc69620aba90f48752910377e745e22292de1c4379f43eea18bda090f866d128334bca4944a654d02a9352de530674d2ad0526a508f89a0645dce80c43b05844d8830360fc4129b51c3948d34d0a82d4228b85ee3d014b9b, 0x7592ac421f20149914598408c9d0372764f69f13e85b55eac02927e568244cda7f4dca215b05d1be3a4542773885dd4027030207017a9807e1787593d2bcb18bd1c06704442c11b240e78650275ea028004970fa9091b106, 0xba3a4880a84ee9c01783638cbf0910400008160aa5848ae9a5f9d9088f350e9e37880a4004970fa9091b3bf4a4ea50d07a498418319032de4e8ed002414fcc00bff4032c0e722943a065f2bdb3dc744f6a44788ff444ba6, 0x92e95d2b2414a48dc83019002ea43d07d2548690ea3620618d2c13a44f0540120a7fefcd224013b402814bf27fa7b5e98407592a8ef8f9004000f0caa788a65049840de9d0372764f69f557ab00a41315a19b4fe9b9442b6, 0xa4ba5746e0643600a7581025f84443afd5009dc7f0028002520d8eb25f9e3788100004974828dd0d2247ea6a40500092e9052923720c0640106c014869123f5352008003ac3c478d2f844768f1113a4443b02c05000, 0x14909f73ce2de100001a8158491fcc0d4620280001992e8dd290027baef80507d0d8748f1943758008004974848d881bbf2de0280023734694800c9748295c0100a7521e83ebcd254874819ce7d87a1e83e34147b9f9802, 0x7c41152607a3c52a80c10e080001f13c377a648ea80f05b0103d0004aa1140c1e27867549cbf5446114000453aa4e5faa3108a001f13c321c788228003460080d49b0320064bbdd77c748f01e374cf0dd613424c6a1f8245, 0x30225985038292c18d214216a350728003863506a0000d4de86a0004f46b05a8000fc1ad74896000a35ba0890001708c87d00017c4b07a000128bf0450000080c8010803a03112c47c789e18400000080d01992e68c20255, 0x4d6a01381810380d94c04d2b44f5631cd502cc4448873403941e30214044d7714b1941dc5aae51a80e0a130608a0013d0770ee00145a744f89ed57a7e0dc9d93e8524dc3a5402704c8611582b45102a0cda7f56c9dc0e2c6, 0x1d08f800a4f034935ffa13800661f106212833ce5bbd4b09089f13944658d1141279e77d23bb63f8f850a0f2062f613228b3081153a06e4ec9ed3e27d0b6abd580520909f95a07a3369fd3728856c1743e8e91a02a13b9c4, 0x13620d46050036134411a20f4a6d470cc24e6298b87730e14c1a08916a340ed842072bdd810bd22ed801880051ac44680000ca5205a8003b0584418d434ee85b91ad2a8dd84480050abf83b8004f46fc2400092e90c01019, 0x429001ec198484251f13cf27c33ce59fc1e45bcef93977af8511a5848e58ddb222824114379f43ee1214317b412378cda25066979492894ca9a1352de530674d2ad0526a508f89a0649ace829e1d431071a813b0584a20f3, 0x7da1b4003a9034064008ac014fe5d60f03c21dc001393be931dc86200010018ba93460040101a96095511be208b2ac9c8844987c9dcc003a81200013e166f80228000800080d01900325c7aa4d4863a03124f47cffc18a13, 0x8aeb0f09cf3786f9e120c25081431000090ef8189a30800080d0010c42cc36be00c4000008400040c4d181a090ef8310b303325c9f1340ee909263f30daeb0641be0da0000d3be0c468e4d80192e4989d92a7e01b4b7a45, 0x10872df1255268821df0c8540a8cefbbf4988f1ffbbc48818800031346100008020352c24b84877c18a559d33be210953b9484931ffa4e3e4eddf11e1268f392c84800010018ba90c48c4243be7ba68c0101a0320064b8b3, 0x62000010190800c4d1ba90152a9e0a547c4f0c8780a0000c4d18400040680c80192e121f93a63c2edc31045784955042a00da8f00540c75687c0500077ef78b786d00010018819090e98f0bb77e468c008020352c24bcab, 0x324ea5db877452729f304b7a284102bdc0f400000c978fc42e50bd018606a4c4a393e7a0a63f69512925387700041928c6a822188000184be4182400006325c0ca5744c649d61e23c6655e5040000a54539925563e1230e6, 0x32c2554ab108a812bbdd346e98f41fd7e00ac4a222762fe8ea0c80007f52b82b48a0ac000638244191cbe2128000e118b1120000cba63e493800c9f92e95c0524334642e508c30345824c4a320c532544a7948eb1fb4aa, 0x34e38cc10e57303c0d69ab6c03d40005c2303c0002856b83940028f2f038c0020930834037a740dc9ed57ab0060ad04c19b4fecd42e887388cc94c1cd1bc0013d030060001479801a00000cc9744ceb106243324a8d26139, 0x88eb0c93b73947b4643e640afad519df48a7c86f2640de7d0fb88d50c390cda254bc0cd44a924ca9a1352de530674d2ad0526a504d11f3a0a78622813b0584ab8f313620d4601b1046884c29b51c330913190a6221b9335, 0x4daaa138a7855aabc0f29c18c4282919b22e2582d1180001f83530f22e0002512e2200000598921e0013ab8821c001321f43ee66d12a5e5129953509a23e6d0818000945b47c80092e90c0cba649c83201257014fd514a26, 0x37a46c003bf3bf25cc901974c90cd19f21289160abde11295c7a0f9206824ac1841a01bd3a06e21c9d93d90f4fa16d57ab02200c13f2b413066d3fa6e726a21992b61d22a043a704ee12401918232000e12754c818145a79, 0x2fa4401827e5684904c19b4fe9b96d2885c2cc95b1231d22a0568872509c0c0a773401240192e0b451d731361a4320004171a43480028d67c4d8000650b41680028d6f64b8002856c24a00004a15a2b4001c20a24900027a, 0x7ba1e80001974c7c9274974ae029219a311200506496540fd6013bf7bc1b44a22648a8a5d604482a648659df47aa8ddbbfa74e728f68c87cc3d47a0f923240d0495830834037a740dc4393b27b4f846c878fb4fa16d57ab0, 0x65cad8748a815a21d381814ee568019175e60f06aae526c1542a80082e3546a8000945c07a800076840838c800125d219a34ae065d324e3e41e9060c87eb009133ac954649dbaa33949311b1397c4f85032057faf5d111ed, 0x344740418c42c27602a8003860d41a8000032c24ba43418fd513018032eb2558841e81e9f816b4a6ef4f4192546931ff9df3462252ba092b034037a740dc4393b27b21e9f42daaf5604401827e09ead04899b4fe9b96d288, 0xcf06a15434edc88c8003846787a8000941940480900125d21a0c7ea8980cbac32495c05001960062558840f4fc0f41fc7cc94ddeba63be41d23bb71e4a8d261395405ac7a0f50aa9901a9033ee2354316e44ae556f19d, 0x3da41d23bb70da9901a9f43ee2354317b1c866d12a5e06602544a92510b41328f54d4b78e829352847c190ea18836d4f1d8502584a20f313620d4601b09a68848a9b19838989af70a60a02103d2322d4edaec07227c2a009, 0x4e06053ba981320d8759cd2f4719cf10e24e698db8271f6d4889b546044701e2fb0120024ba43418fd513019758649504124ae02800cb00312ac4207a7e07a0fe3e64a6ef5d33bf3bef7951a4c27268e4b0cb7fe3c8643fd]
private def c_0_3 : List Nat := [0xf4fc0f4192546931ff939540efcef9a392c32dd34124ae1b5ef00a1127f0793e64a686dde8c87fa7b483a4776e15404a092b0610680460de9d0372764f69f42daaf5600c13f04f56866d3fa6e510ad82e87d1d22a0e226b, 0x74af09d82584708c6043af48273df4835001296558a7756785e1cc04a8ea5e02430500024ba43418a82093f544c06000cb04ae028d18197592acc9084012f8929be178e728048000032c24ba43418fd513018032eb255884, 0x4b2fa5e61cf06a002529e19569601a99f2beedc1a800454962529e13972ac53bf03ae809f924776f1f526c7c76d0063d1cf156fa5fc20a06a0001449306b1fa47c91050000144a595602053c9b24cf012a3e278672cf0cbf, 0x486831500090c64181a80092e90d063f544c0615000196095c051a3824024f11e178e94df14153960a042009001296558a79360a08b0354a894de03c2486498f0ba99800a00002822d296558087c4f0ce59e17840d65fa57, 0x12a853a437ea898ca8184be4181e00092e898240404ae029219a3032004830621ee12e350350c7045fc24246a0e43d3a67ff0010ba07422ef601247072000f09cb76ef1c1cbf740a841ee0390003bd15bd17e88441c800, 0x3d095c05062034830212a33f83c9263e6272ffd031d37b0ef9113b17fa0ed0390777a8402100092e649219a34ae06400a0c5469311b1397fef89099d377c88903bfd08400005001452fc03d1e176ef1d2223c798f24ef83d, 0xfa0010aa167f8fed1a07a0011ce0385500072c7904252a7c9d322d77a885e3a1e40c8148440347813c001924180f255a5700290c054b07eaa8c4203d06a108f0bb778e8f01e8000021e9f84974860663c0ab758649d4a29, 0x9e1f5e380a16a8b510bdc09e0003ea0c07813d0f89916a90c1e904346edc9f23c4770303e80052a1552724f76e2d40022d43cf704c8004180f027a26756e941ea9549c15516a347b8ebd109d33bef1cce07a7f639d03403, 0x800024ba4334606400839752fd4c920c217285e80c303526251c9f20c5312fca83c529dd64a40720024ba433460640084044c1201c81a0120f5d61e176e109f00082befc01c8004180f0279e2324108538420008301e257, 0x95b2c0eb84809ef892a25378e1f400473030a54ff1023d21552724f3ec1fc278008e60614a9862109391c3f278e8d110baf7c473c2400092e90cd1819002100c93f541842e50bd018606a4c4a393e532544a7948eb1fc1dc, 0x7a6ffce7a4479802400001960211219a3418a8004be04b20a20a809000458144a595629e4da544a6f01e13e1486498f09ca7532f4f48bf406f40ce20c426a81ea3ce39c0a00020c4aefa47bbda20c026398a70312acc9084, 0x76ef25e3bde0da8a51dbf07e491103bcc7a67441400001229e554ab1092c0eb9e1324a5639a0c48ca8ddba4449c4adde3f23d283cfaa027c80240020c4ae00521aa0960fd43688444d296559e23c2eaddb80920c8d4ff8f7, 0x24f0caa94a29c420019600240020c0fa024f119214e65521bf50120003ea59012f70140a79541b4048004b28312bcab1092c0e39d752a5892325a546edcfaa4449cfadf91f84684e43680041895c00819486029503f5, 0x4904e5ee23f396f75f51f806a0024b80103290d2b9a30140e4203a944c8a5f83f60880f5d61e1050edde3bab0848e0823e00500010603c3c278804a5714e0052180a540fd5dbbc97bc899d58ef06a8a5f8244798face8828, 0x4684e6554ab1092c01883c79277cea03d3f041c1e000442f91f42033d8f5c1e8004788fe0983c0000a0188a79551cdf7a0c956212582a254695d4a9e10128f01abbc4880e4001e152afd551bb749c8f02abc77788b51a221, 0x40a77dfdbbe40e0f0002953e31cdf78a7488921551f87ba8fc31c1582441929be1078000140317531cdf7a0c14ea8d2bcaa956a54424b05449382aa2d4684e41cbbd078911243e97d47e01c800050a55270554431cdf78a7, 0x14f2aa39bef596fac5b86d3f05a89c9ed762fe8ea07d000f7905bd83faf5df3a050da00239c758eea563cc7b0800001c828062ea639bef41829d51a57954a55271f10aa8b51a139078b2df59f855482dec1ec7b858873899, 0x412390198e21ce7d14925e5129953426a33aa60d2ad0526a50e829e1d4311409d82c255c7989b51806c4c29b198c602988863c2b4673356725fc6bb3c1ae00146a8f4f49bc738000ca570710008e6fbc53bb17f47505f800, 0x3be2252bcaa3ee991459583083406f2741e89d93da7c21c9f42daaf56043c880304fcad04c2da58c66d3fa6e6641915b0e910e98d38003092460710000ca1903200005029e551e14b2ef52b9ed7baa54f906e44aa18bda8b, 0x77af986b9f72363893228b2b0610680de4e83d13b27b4f84393e85b55eac0be90f1f64401827e5684904c2c65c266d3fa6e726a219906456c48c748ad10e98c9427030200cd004925c168a3ae626c348158004b2ef4140a7, 0x546ea41c83c80d00a552a276e784e547d0801f4b50bf4560ad553de4b21890fbe1056000144730790192bbef41829c18aa37520e6014aa544edcf09ca8fa1003e96a17e8ad4a8553e44e4449ed7ba4e111bbf12877d2c82b, 0x8fa101d49e10fa168fc3dd47ea552ca2d0aa7c84a0890000a14abe10c8ef5f122d3e41543200047a8782a8640011cdf7c9614e16905c81196f850305a0011cdf78a77b0fe8fea2b7aeaa90805a0000a12bc737de83053831, 0x960a88f8bd67d67592404277e0ac000390500c5d4c737de83053aa34af2a81e40676f00a3eaa23c27282007d056168fc3dd0c87fcce05517e8f515bbd1120ac0002b0511cdf7a0c14e0c551a570720f203402954a89db9ca, 0xf481a0183c0007854a88495afa5ed4b047475de38484a613dee03c00095c081fa7ba0a0539c89552ae56a9505693c2ac737de0c51a042272f25200390000a239bef41895c53caa9560c54aaa37520e4158101f4300e41fa, 0x79c0d43103c000a56559e106a93c2a83c30c120e588495afa5ed4b009e0d40004278eef09a22a7b81200021e43ef89d90103901080029506a93c2a9e19568b51a1390787cce5bdc268f1d29a1e822421d7a3f3e274deb19c, 0x52a0ad2785548c95e39bef14e82e40bde0900f00002814f2aa5583152b1cc084ad3900f0e51f1073019d91ea0720001429505629e554ab95a7ce39bef1f52c0081fa39093c2aa4641895c18bd67d67581cbb27608ad153bf, 0x7acf20f98090120001c82852a0ad278558e6fbd060a7954f843221e790f88049cb1120010fa067fc190001060c412c31a2b090000140317600e54a82b49e155234737de830f49ea078f60f98f77a8418f203c0000a018bb0, 0x272fe4fc03b80613c0008495afa5ed4b009e0f000039050a5415a4f0aa91a39bef41895c188a7760024ef9d4798ff91522b078121f0a1f43d054048000500c5d803952a0ad2785548d1cdf7a0c4aeec81e0487c22250fa1e, 0x39c7a9d90890000241c82852a0ad2785548c29e554ab8e6fbc1884f3947a4423da9608e8f23c939c13c0002852a0ad2785546429e550093c20e5234737de8312bcab062f850f3c87c4ef4ea03c454ff8f98f27d6f60eb1ed, 0x7ccef5028480000a14a82b48d1cdf7a0c4ae1088306209018dff20b0840001c82852a0ad2785548d1cdf7a0c4ae29e554ab06213c44be10c81087903c08400004839050a5415a4f0aa29e554ab8e6fbc189ca3d2212581e4, 0xc68191e3fe7b0ee201a223be815f13bd3ce321fc809000a5639bef090f851c0a79552ae580840aa1b60920b7fc13df59ed2727e201a057c479c1dbf90c600124403420815de84f0004183104b0c71a905a4882300d29210, 0x75e900f0bbd07af851c3e03e6f59f420509f00df59f807a000f89ce1840f41e8008e6fbc53a0b19618c0023a481044210000720a14a82b49e155234737de8312b8a79552ac049e1084ff0841d6960210f99ca090f851c411, 0x2721091683992c83018863792122351060c80f41e80021029d4abde77f048efa3875ef84e706400029e5529549e1551a1df75e78639bef92c18c843da8247cce503d7ac120240002111cdf78a752a93c2aa342732a8efbbe, 0x5693c2a8094684e51683948c8312bcaa0620d5de848416751e7048000a55278a79552ae39bef0907c4423e97b52c0fca037b100cfa84800093df0a38478f82019f340af5824000050a552b82b48d1cdf78a749e15404a34, 0x7de7cc423e91ef2c0ff1063c81200003d050a552b82b48d1cdf78a749e15404a34272109168394192aa558310c40d5dea1e78ef84f49ca108fa6581e422a7e01a800050a5415a464ae4201e8620900f4000288e6fbc53a95, 0x52a0ad278550128b41ca468e6fbd0625714f2aa558317c22650f03c77a72c1c80005095e39bef4180ad4aa460720f64b0350c612053a4f0aa0251a1390840c5e49e939c265e3835000121ec048000a552785514f2aa55c73, 0x511cd4a8a7062fbe554ab012aac7c25948c0407d06995a720fd0747532c00ea4e48815565a21478f240480005029e554737dea552b82b48c93c2a80945a8d09c84207a0d41c9061ee7cdf309943c72dde8090000d41e828, 0x49e03418800012eea554ab1f12b49fa550620424bc7352a7c6031ea39472110a1e764f18f0035000024158f88fceea554ab1f52c0081fa556fb0cca0d0620024ba957752aa558f895a300f982b000a193a06e4ec9f414000, 0x5129953419d34a740750c41c076079a8c12a9898a82b0000247c3ba9552ae5682b5560c43a2581ec39a5fc9752a9153228b3080d4b4a744f6ac15a0954c4cc01c8000945f01a8007752aa558f895a0c4e549752a0d42a8b5, 0x840023f295002660d1a4d7ff0010983d00016cec0315160e41e000050310fa0395040e40005f1020e40006f4e89ec18800012aaddd0f892f2aa55cad52a0ac188744b09147b4bf1cc0e4379f43eea1904a693368952f033, 0x24214aa94a298538a400400430bdf3e6f40424b0084000f10423ee9914598406a5a53a27b560ad04aa62660108000cd14e7883722550c5ed45a094d20cc739f44bca2532a6833a694e80ea188380ec0f351825531315, 0x7a040fd47e49e109e00480c31cc538559567207d4ad79f2c0f9a56416f74318f64809209cc064688add903d000ee0ebc030c60001ea4f032184308000572a85380a004904708180900001584252a065d30e83c40095c842, 0x44284c348690000acb519c428828e9bd877c7b11fbe70d2001d4bf53aa1900003d0121840081a004f409f8630011cdf78610011f81e8e617c1a6554ab0c32b41e8000132ac080fa3907e8604b079e0747b2480c200015809, 0x790955e013f3aafa43a40680487906c140e8001221f57d61d0000093c47865fbb74901b40002b012192554ab9602109f8690aae99f900a498908f11e197e72d051397dcfb5dba103dc7c5ea869000026554ab9602109f99c, 0x8fc4c0980000265525a4684e4fc07479eefcf11d547ef38408980e8000449f5130000fc23c7ca2240003d0132a8e3c734b501a0122a3acef076a1e404f89f186c27e2040002b0132a92d2342727e0e3c734acf751f86d, 0x4b48d09c9f84ac1b483a2a77a955e013f3aafa60120d132000159df4684e4fc1f51302645225649041c4c0000120f60b2214a4f88a29ec3222900002b07a026553dd7ca9590523882d049eabe3442910eb0cf7c4f3436099, 0x97eef5f10a4780754408810012a90086c5442900002b0120f6551c78e70192d2342727e04cbdd4ad05910c154543b5f12010d8a884c80007a026551c78e70192d09982c885294157c48a8768990000ac04caa38f1ce031df, 0x7a0ad2b20a7dc7b1ee3d77c48383d10645412c258009549691a13938f1ccfc0743be2620309947e205150a643cef4f11e176e1d0003c67ca738530000132a8e3c7380c96840a2143d0504080007a0265525a38f1ce030ed, 0x7c2080080810000ac04962228728f53c676477c4080007a0adebbe241c1883d0000120f415a5a096884ef13f3d8f5d019fb14af68c284b000024e3c734b412ddf23f7bcf9c369ec77af7dec2047c833d2422a80c12c00009, 0xdaf21dea3f0f47b1ec201408f82088a50960000482b1ed1cdf7a95780961223bd80c95510a1e4642044c9df3a8ef9e31de7fc828e53d67ca834f6bf914a00004bc079e4304c800012879e02214aa80504081102000409fc, 0x349047081803200422bac3c41140004b95471c3a0550960001583d0121924b4aa0d271c25855417204659d4468fb9e79393d87311fbe27da3b9f524b4b012c000090560f6551c74b41551a1390e812cf01df780f3d10a56, 0x3f83c816a2a7c24202799105a0001580907b2a89f85574c00822a423c478434a554a8f3ddbc123be8f040069000024f0cbf76e9103480000525c0501a4823840c001414ffe580197c4116558843967c9d304500000a4b80a, 0x780ee4ea40342c820ce0450aa0b4004aa547010f11d477012c000090560f4324aa95612e5808427e1a40c99c442851051d377c949f102d3960b40000977a1554abe205a33cfe22a7c24211c02d000025de85552af88f60cf, 0x76e008050450962cde1241414f8102bf37fe7c5eabd63dc12c0003d42c8210b99c08a1542580095418c1682d0000ac0482d52a12c00bc0014905053ff05a0014a801032fc1d34783c42accb84b0000241e86405a2b0259d5, 0x120b45384b0c6068368027800b4000090961b4243c0096000214aa14e065d33f23c6771fa869088eb51886d000026550a794a13def80243af04348000027a03b88496013c000090560f4168a7032fc9d30013c4785e03a9, 0x31f02d289d93b489dfe95d03000015809090f00b23df294fcc86a317ea12c004aa14e061e0be21568e4e48180000f40482b217284618610c606a4c4a3002066550027a0f7de049f13a1dca61607eb2a0ee4a77592900d000, 0x7be068168a7002065d60ab08812c549fb294f4ce925c77c860368007e11e025800056904708440000f4158090340b6554a509029defbc0002066580843fa0608314a2c897dffbf349c91600bdc47212dd60443c613de23b6, 0xe407cfda3920a4a5f12493ecfa40f80007a0ac0481a0304fc36cab1092c1e01d505a71d4aa4e804854eb47380c781efc9620c1d00fa4541a4a5e64144ac87a0b3fd43e07c0002b416800658740000241e82b030f00f113f, 0x75872cde00f00007c0c01a3c403453819014eb02200d0000600d06401aa54008197e099c0680007a07c3601805a03df000d3e4f880680003e0b51c80f01e0000483d03006816bdf7804fc36cab3c0754424b038ea5527402, 0xa155d0770001ac3f2660e40015b06d0de9d0372644f656157a890a49fc36800526a5153ab651631cfa2255a0a253406d0009d56c06400020d3a06e3029d8628440000f40480d03e0600d02d14e0040c8020142cc223e0, 0x3e87dccda254bc0cc3d161512a494409b106994270f30a01256f298104a38911276081340004a26e1e80003c050951049844e81b8220314ec3ad57ab00601315a05e4dca2039287150134911276081340003d1a845c11823, 0x6b42c40000944a5844187a1703046c0f46e469dcc1ab35ad80560000942c45480082e3704e8000be248490000944c0270000560241e83c03e1152a81801f2ac0d0019602100100d25477c4000a482829ffa5405a91426a64, 0x3683d0198c1666a20b0883530b784128e244064ea3fd272a4d4a29e502edcd10aa5a0a48abba911a1bc7b3d73da2b058aa32242cc3c08e724e758e0170082f173b600f21e40005f11c2380005f0f01e0001c231a2cc00285, 0x1823d1998791e03943c08e730e744b32b044010890b15fe0d01100050abe8588000560f41e00905007c22a5503003e5581a0032c04200201a4a8ef8800148292082d7fe93a00a053e4990fba250f47d0cda5e5129953509a, 0x7fe93a00a057fa7c9eb9ed76e6f13206f3e87dc4697b3368952f0330f4584aba89524a216809b106994798f5036125352de530a30e829b526a504d082344244750db198a7947313502488298886e4ce44e8a91403398f1b4, 0x192bec1f0915e200c1d2a31662785a9f00242f8002757162d40028f2e6278002ee5ea328488000b905c4f0880000241403c0560f40c00d01f2ac0d001960211d484f1ec1340f80a4824e40c92a3a81152a8023be2010502d, 0x34829ffa4e76e08904844062ac02f0722549d157a7e0da1b81826e4ec6115a2881509dc1b19b0de1dce22984fe27022a5503003e55cb0108008ef8801d6a1c910df098561d484f1ec4e40c9d4802815fe9f27ae7b465088, 0x5affd2740140aff5db9394a8959d484f1ec0890498408c1bd3a06e0880c53b0eb27aabd580304fcad02f26e0daa20390df0ee2a01726b4ee0d85f2ee24009c2739e43e89e090220000f40483c0560a00682d03e02920801, 0x192bc4628000b802c7f8c3000708c98c2000a3c5a0c0000db5b599417c0001584630e13dc397f09e000c40466da13c0000b3201180002b07a0241403c0320680780d2547500f8454aa06255801960210011df10002905241, 0x7fe958610fd6003b04faec3e030c57b572ead507c84e71c480090c515e000158091869d037a7b55e9f8368770a466ce22634ec1b93ea6e1d29c14001c560ad132184530300ac12d1c6d3499b5315e314b61400242bc000ca, 0x16e682090d42bc13ca38be6e23ecca2fb15e0f8578000120ac0520a482fcd3a06f4f6abd3f06d0ee148cd9c44c69d83727d4dc3a538280038ac15a264308a606029e5020bce312a39a10cc0a7f1389ad440a80b67b5d4801, 0x960210a081901a4a8ea0454aa008ef88049d00502bfd2721bd3a27c4fc560220eb0c81783906d0609b93b184568a2054277038b194099b0ee7114c1cd76e0d935a7f138a1c910df7522482613d0447c9eb9bc4a89599c394, 0x3369fc4e27e0da1dd372b00f64b4998b71921ec0028d67e2dc00009568990c213f6ae5d596b9410e6819a9110f61ec0027a0f61ec000280120ac1e83c09a0b50486e062abc1381f0149040081a414ffd5805809c06007cab, 0x7522489e9f27ae6f03d8fb1802f8600000de9d13dab0568990c206d0eeabc2919b388a613b06e4fa9b874a704c6030178df0b65613e3a949c3ec4436b5dc4806102709c425cf1751800001402b0129d03786e062abc18264, 0x2069053ff4120c55805809c06007cab960210a081901a4a8ea0454aa008ef88005a93a00a057fa4e437a744f8abd3f1580883ac3205e0e41b4370304dc9d8c22b45102a13b81c58ca04cd877388a60e6bb706c9ad43922, 0x58c9540c00f95606800cb01080080692a3be20016a41414ffcf91d449d00502bd70981dca08232b7048a3827032ff49ca813367114c1cd76e4f4de3a909a2bcb615e09e301b8b6e2cc2bc0002807a0241e02b09a07c05241, 0x3361dce229839a131db93d3e4f5cf69ca3789512b3a904656ca3c1215e9142793c6e2db8b30230000241402b07a0f00f8454a80292b2090881bd3a27c062abd3f1581d61915805e0e41b4370304dc9d8c22b45102a13b81c, 0x4ead1c578000500f40483c05607c05241002069053ff03003e55cb01085040c80d25475022a5500477c4002d49d00502bfd27282437a744f80c557a7e2b0110758645601783906d0dc0c137276308ad1440a84ee07163281, 0x149040081a414ffd273b741211018ab00bc1c89527455e9f83686e0609b93b184568a205427706c37c2284c01e4e40c9d44aa06255cb0108008ef880802815fe9f27ae7b4118bb5e032864af2074a8c599f015e04811800, 0x62abd3f1580883ac322b00bc1c83686e0609b93b184568a2054277038b1940bb706c66d3f89c50e4886f84c3e4f5cf69ca75250411aee122328440c9028bec5783e278594b31176e251c1180007a0241e02b0500341681f, 0x2fa088f93d73da729d489160c0501f01500c4f1d039026a090c139a6a2680030003840540a8000120f01402b07a0640d00f01a4a8ea01f08a9540c4ab0032c0420023be2000520a4820b5ffa4e802815fe9394121bd3a27c, 0x1a4a8ef88030882418ab0568a20220eb0bca1c9102d014905053ff49cedc3927455e9f83686e0609b93b0a84ee0d83799b4fe270260df27a08c900885f6064ea40140aff49ca7c2b01900e2c65021dce229839a9ac17124, 0x13c4d53a0b54f6198b2aaf5601315a096666238330001661bcfa1f711aa19048d63368952f0335129953419d3a03a8620d115e198b331b7401e04880051add40a8000780241e82805607c22a5503003e5581a0032c042002, 0x1be480442fb1923289c8197fa9ac171244f85f4111ed394951d49f015e638090c55e40f85d93c0cc4d41b96613c259d01470d0091d136a7345fc090003841a0340000be1a03400051ad044f0004a8f80598914c8a2cac184, 0x7a0f01681f0149040081a414ffc0c00f9572c0421f201a4a8ea0454aa008ef88049d00502bd74121bd3a03155e9f83687776e1109e8230dc01813815340611582b45103ac2f2872441c81826e4ec2a13b8363369fc4e04c, 0x1a4a8ea0454aa06255801960210011df10082816bff49d00502bfd3e4f5cf6bb7412560c22740dc11018a761d64f557ab00c80c13f2b40bc9b836a880e437c54277046480650c900c04859814546bc41d0060000241402b, 0x19803c951f433697944a654d42683797b80277c5998702a628500230000255192a3be939db80b30e0500b98a15240c728c102a0002a0b10680500005c0163f0058003846680900007a0241583c0500680781f0149049c819, 0xd03c056360668220340000788943d033666e603b0880000255192a2063946086800021c453270a8000250b605c0000482b0780a0032643ee8943d2d01ea7400c00d05a07c05241002069053ff49cedcb083352426c0da9b, 0x5107d0cda5e2c220d44a65530b784128e244064ea00a41490416bff49d00502bfd2729a949a9453ca05680f53a0a484d81b5360b9db9a21343cd460aa2aeea4469f27ae728548a00a86d0608d81e8ccdc937234ee60d5878, 0x802815fe9f27ae7b4118683e027c570d6174a8dd0366114449cc21c1725984b0230002bccb0d312c0000492a1e83e48188a0000a00483d0560f01181f08a9540c00f95606800cb01080080692a3be200032643ee8943d033, 0x666e80d58766c01a0000090560f41e02800c990fba252c20cd4909b0f4b400da9b3e866d2f2894ca9a80f8450243d5440f31061bc1c81a01e0292093901aea4468220324a8ea2550312ac00cb0108008ef8804140b5ffa4e, 0x5103cd462d005a08c8005431ca480b8454aa00840161106a616f08251c4880c9d449d00502bfd272a4d4a29e5023d4e809b036a6c173b73442a8ab86f2f60e5d488d0447c9eb9ed394a8c0a08a1e02b05c13c71acd060966, 0xf4694799f45129954c3f33da2783c3216662304f80044a7603d2894cab79b33982241d591b2b11c2780002807a0f00482b03007c05241002069053ff01f2ae5808401a4a8ef8064c87d0fba2533697944a654d42683d033, 0x51c48949a9453ca05db9a21ea74055157072234de08a1583c0460c113e4499532b11c2280003c0120ad129611061e85c3971e06b5b309f0007611287a34a3ccfa2894caa61f99ed7fe2784f878152c959988c118000ec225, 0x560a00c00d01f2ac0d0019602100f80a4149049c82d7fe7c9d48454aa008951df10093a00a05032751febd73da088032641223d82686f1ac7d0fba2533697944a654d42683d0335103cd462d00464002a161106a616f082, 0x13c19c78079004000e10670ce0002f8670ce000140343e04001a0000e0a493f274412a2cfa0e70608952f2894ca9a9498f550c740621d80f4b78b089b1060bcf80175ec2c41a0340007083807000017c380700000f40483c, 0x66a2079a8c5a00b4119000a81152a80210058441a985bc209471220327512740140aff49ca93528a794086f1ea740753b734455c1cba911a088f93d73da1a06b0911ec1344503413a2a46731e368c6c608d81e81e1b93a0, 0xc990379f43ee5eccda254bc0cc3d161512a49442d01369947a81b4d47414d89a19808c80002166054010000500f40483c0560600f80a4820040d20a7fe03e55cb0108034951df00c990fa1f744a66d2f2894ca9a84d07a, 0x4027d8fc3e27ae820110000120f41580d05a0094aa4e76e06007cab034a8a58084395009519e100c10239c0675225de79f84ac1683e8150011f4840060000241583c05003c0681f030068168010144a920a0a7fe939dbc01, 0x6266b43b0876680b80028f2ce08c0002b01200816a9549c0182000d76f1ce0301801f2add481f034f3d2b20b0441fc9ccb07f488c4222b7ba729f61ee0440000482b07a06806bcf416ee40c02d004a55273b73c207c0a897, 0x2c220c1987a5129954c2de104a3935293528a79680f53a0a484d81b5363301706f1d4a2079a8c0a00e4f08060811ce033a903e4e4b522311a2fc8ea816cc094d0b00008e54118c11b03d1df368154308339b26482f06cb9f, 0x72784030408e7019d481402e11c9c96a11a2fc8eb6604a6858000472a08c6098a1ca2a405800386288268004f46e8230000780ac1400d05a0094aa4e76e06007cab0342cd514b010872a01187016119321f744a7d0cda5e, 0x5a0094a9570de5ec06a4e76eda40a02102800146b090280001e02801a0601680252a9380d0b354500807987016990fba253e866d2f1611060cc3d2894caa616f08251cb407a9d076ea484d81b536331350505103cc3797b, 0x53c0cc3d2980040b54aa4e00c100068180342cd5100f05c054ea3fa8e655d6f2a308d018b08833621342b88251c475db9a23bea48239875103cd462d00164000a0d80a6d3c10b260160003292f0420001e1f744a5844189b, 0x780ad129611061e8561a71e0085b31ad046001cbb9b1e80840002b77af212296f1289580a8000127b4f73ee028001321f43ee894cda5e5129953500f0342cc1701501626805800078990fa1f744a66d2f2894ca9a949a94, 0x4ac051f2a888e70189c1e13e4f780a922415004b50940529145515711a9a949a9453ca042691d3442680586f5a03d4e80ea1e6a314903904627d518c11ac0d0548ce72405c800250a80118db9d0f005c0007e0d4c4812800, 0xf00482b44a1e819b351102b860b1b1701d8783660460001400907a0ac1e2643ee894fa19b4bc584418330f4a2532a985bc2094700d75207c0d00f27288c1680252a939db8189561fe58084394018200223a8fe8efbbe, 0x3be068ea0183c20182047380d2add481f0fe4e4b54b07f488c46a81108475df04d3e47292b20a1550040a1387caf784a01548a0a4090177d80dc6889112ca8cb31a77400845d0236363d03b0b863c0b80900082e1705182e, 0x42e5c3a8c11e8ccdce8780080013d1b802e0001e03d0500241580d05a0094aa4e76e990fba250f47d0cda5e5129956f161106088d100f4d42680583353020947293528a7837ad01ea7407529213606d4da881e6a30ab839, 0x52a939db9e102403c111df75207d11bbe492ef5321f43ee894cda5e5122a80d20a4ac2351a03352411c3d2655bc584419a24d4a4d4a29e53055cea0060811ce55cb07f4211408143e4728268257aaf95f684602e01102aa3, 0x1280841501709ad742b90063ed306c8dd5ee02c0027a0540a80005f11e08c0002b07a048078223be068ea01801a0b40129549cedcf0ba903e8d111bbe4ac925dea54008a88522087c0ff40e8140080001e02b03003416802, 0x4cab78b088304468807a6a13402c19a98104a3949a9453c0c9680f53a0a2079a8c136a48ab86f3be068ea0183c31ce033a903ea88520234283590b2047c07c8e501d7aef89f09773f08852a849120ef88e9b143e959248aa, 0xf02c04e66e0b80004a2e80480027a37202c0002b07a03c111df0040b54aa4e00c1000c4ab03e068090040172c1fc8844147c9df23d4a4f88020000780ac1e8280080480682d004a55273b74c87dd1287a3e866d2f289, 0xc1000c4ab03e06a583f9108828f93be47a949f101d0000f01403d05a01104a744ec0094a8310dcabc1826e1be3a4cd8445601780c00d49cedc9e8eb01e07c0d2a214875811812408f80171ca03a480650c9640c6845812, 0x1ec2f87dafb0f60f80180b0000241402b15a00c232f11aa00c0028b4e89ec2da642204d45b8460000f404c960721d1e04043aa0e4001250d80e4000652aa0d0000652b20b8000650b208c0002b07a03c111df0040b54aa4e, 0x4403ccd877388a60e680d05a0094aa4e76e0d93fa870304f4ef81a3a8784030408e701a55ba903e02c094b07f40744228146888d358923e4729df04d4ac8292489c28208c1704e068051debed072a8deabe541013091066, 0x4150053f89c2d47114c1cd06c4f47b0be1f6bec3d83e00600c0003c52b1cc128120b00740007e0d6ba8090000500ac1e03d0120110486f4e89f018aaf4fc560220eb0c8ac02f0720da1b81826e4ec6115a2881509dc0e2c6, 0x4a55273b70312ac3fcb010872803040044751fd1df77c9580a3e5308ad14447380c4e0f09f27bc054912af4e813037a7c4fc560320720da1b81826e4ec2a13b81c58ca043ba6b08666c4901d04e1344a15348a16027141, 0xdcabc1819b0de9d13f06d0ee7114c1cd4f81109e9581d61912284f0bc1c9372765102a13b81c58ca05358431240741384d282dc5b71660460001403d0560f004804412110758315601794380d75207c0d00f0164e51182d, 0x5307352284f28237dc537015c058f80250000a01e03d0120ac0181f01e088ef80d75206805939446ef92b0028e60b54aa4e415005db8189561fe58084395018030403a8fe80a1382d4f94f909405278402209062ac15a184]
private def c_0_4 : List Nat := [0xdc0c137276308ad1440a84ee0716302d49c018200223a80340c07f7f4a043ba6b80c10ccdba91240741384d9572c0421f23be07d11bbe4acedce5014270250a98363c2f780a84c27af950540104651d8500326a5a8149c4, 0x71904891205026631abafb740dc4591322e45e4a3b3d66632864af15e40f8120bb63ad8db50930e604991016242e44090000120f41583c0500094ac7303403c0593900882437a744f80c557a7e2b0110758645601783906d, 0x1f52bcf924f752f3cea2645169e43026d55aac15a2af01c148cda785509c55a85d10aa612525b2d00794e0c64dc3a5382b64c60bd5c0b454c0714f05b542178851830a2b594402c3d00dcb8bf97f4248f71523664e021be5, 0x3ca70292714f0319370e9542579ff8df74e8d12525b560ad00719b56a17442a98168a99382b64c60714f00c05e428c18515ac518d51ed6f8fe9fe9b02ec89c1fb9e04ebd5770ca018000e12854eb1ce03a959552adf7cb0, 0x53814938a7818c9b9df20a7fe37d2b25779e751582b401c66d5a85d10aa612525b2d027074a7056c98c17ab8542a202dbec2bc031f29226aebec5903e67a32864af55e20e80600050a7093aa645169e43026d55a16d542af, 0x56aad82e8854c6f3c1b3a9210751052b05680394c24a4b65a04e02f5702d15301c53c428c18515aca20912056aeff4a821f82489cbcbf90186ccdc959144030002853849d6554ab9603ea57a645169e43026d550ab55781e, 0x18c9b874aa14e0ad93185b80e93d51bb78040d89e9ca024fb8061ed7ca030002853849d5df257954a5639c0749eede55bef9603ea579ca7d8959f72640c0a2d3ca6d550ab55781e53814938a7818c9b874aa10b64f53819b, 0x7f43ea5780c458879553c639c7b5f280c00070942a759552ae39bef9603ea57806080ef92b25779e751fd20a7f24213228b4f29292d9830c09b556ab0568abc070523369e15427156a17442a982d0e18c3a951f62700f29c, 0x4a829c360714a4991459014e80313d84c55e030003be4ac95de7c737de75105295954420062a249f01d0f3c63ad004071ca39c7a5f53d77da838060007acf54fc80e0000182010877c9592bbcf8e6fbcea20a9552ae583f9, 0x3081bd3a06e0880c53b27c1d6abd580640609f95a05e3369b836a880e41dc54277038b180587f2732c1fd2234d624842281086ef80e9f239495905027029004269387ca505ef01509800c1194704a5948ba010180080002b, 0x1d08dc06000006018058000040f527a3e52a114030000069540200001200815bc008493d4a8010324b0258ab758ae4f10030000a01583c07a0b40d01803e035d480f95600a39a9549d018033b7080784111d43be01104958, 0x40207c0001d9600780000f0c2074000167c60680003d02cf800c00002a00c0123a02c00007a9502a0000a03d95e050000120272ac0a0000252a80980001e29c0900001a0640780001a00d1080e00002c0180c01a00001055, 0x454260840230000240125049a7e4212957807cd1d2407c60900002b01200811a0a048fc927a95002029f804b7801a4559e2258eb0118000328d053939048000013f3468fc927a957fe0041180007a955293e20440000e803, 0x79efb8ea1df8067e1f18a61ec3c5d8086454f7013800012008158247be901281604ac82deebd78067e0128000040f4158092c125811a5049a090213f252a29defcaa474885203e27b81d1ebc033f0f75f1a564143d9e799c, 0x4c0142b3676a0d5c0b982738cd83980500105c2e0a1040001f0820020040000090563d9e0232454ef49a255442878408994ac828ef9d4554fe5e33fe3da729f2828000008048247be90126a9547429e552507e410811960, 0x58c425981c01f6014650c95e84d81c0262922dc8892d02ed5c2682029abac028000120acfba8b4e89ed582b44c8611578303369fc2e9c4530ad9442764fa9b8542771b4f009a09c0989f0be85b2028852aaf05da704100bb, 0x268959e79d47dc88500bfe3da4e4fc4033e2f58389df475049052551ec7dd3228b2b06101a9014e89d93da7c4fa16d57ab00609f8262b412a66d3fa6e510ad82e89c1d22a06d1c42eea01381814eea601b03f27a5580e1cd, 0x620098002856b60700006e50c82512a8b3e85ec73a5e5129a13299d3a0b781926a526ff9cb0f903801d9caf60402b81321c22401c002856aa0980004a160080000652620700027a37605c000090571cdf785552a7cc52bc0, 0x52497944a654d02a9352de33aa60d2ad0526a504d1773a0a78750c41c0700ec16129e3cc4d88351806c1f8823442554da8e0423308d1ad0542f4d931530e14c038c11e8871c01123ca070208205dece40883404c0140028d, 0x4aa4223900538a8f003c0320c8207f0050011b2370070000ac04c737de1554a9f314af009a25679e750efbee050885d820a4aa420f88f67ca04038a017acff8f69397f27e0f3c0300a1b912a862f6a2d0487c06639cfa017, 0x4a41884494e020000010a79541090f00530c01c0002b012a542ac737de7cc528282107c47b3c04744d12aa56415049e7bee3a80151614e7f62250840300a0000482b8e6fbc2aa953e6295e01344acf3cea23a8240a110bb0, 0x14f2ac421f302208deea5629cf3df73dc3be01c530170000081580907a08cb025049a090213f252a29defcaa47490012bcf7dc750ef96f41500c139f87c62987b0077b88b1152587f24215481002200015809490646093ee, 0x414029efbc0258528041fb00e0000482b00458258011046109f93c00321214a8a74752ac9c8843e63d811017036f70b100500e7b4f0bb278c77c038000560240c8a729c9620881b000008158097e40654a960960109e0048, 0x4ac804409912100040000205602400a9549e109e00a7954f752b20a79e3c4ef88636c028000090040f40380152a93c213c0474088b001114e4e411c967c0f8c3a2017aeff8f68080000081580907a044b000749ea55ffbf0, 0x188840ca953e72a8213d623cff0e509978c77c0400007a0180601952a005f13dc402841153d62107c40380007a024158022c008c08807002a5453a4f9544e4213f27800891d0083e63d80dbdc2c4028f6bb23a85be01bfe, 0x220001580995418c11001468ec8ea16f7fc539043dc022001ff00142a02005008000f59fe1ea014001ebbd842c020000090052a8318060180654a842044004f98f600e8211080842a814029e130cf184c9df00e00001006, 0xc000018010020000300c032004538010000081e82b00c0300ca9547408800caa95618e4b007108f81ed3e39601d100a1541cf711091e7fcff004024272045f6a5645704c008000047b6550630840311a0117647e0ea3f4, 0x3a4e40d80000eff80c80000e021ec0110000200881802e020000034a405c00008022068088000027f8088000027f40400000e02008807000024063cf022000058020840300001203a7500400005607505807000004069eb, 0x2d044028000260080900f01802c028020000200c81900003c0681202603052819000004fe01100004c009cb01c0000200e0280600d01e03e01808819036028fc21500e0280000703801c0000b8060700000801402800012, 0x3806df28200420080000d01800c4302100004c78820000080038040140380c805042088031f803606c00008044088000097dc0880002b4ac0840000a01c00810215042080000011e4084000034100800001d0568280e000, 0x1f0180780001f1cc060000100280500001a0f40b01502400c0800a0000351500900002002805000025f60050000500201e00a0100020d00a02802800018025e680a00004ceb005000059ed0040000100500e02206401005, 0x7ac01c0000303e0140000203000c0000200803808bbd00a00c04802000020018030000f40e80d00601c018007ac66500a147c4fecf58070000080200e022029de80500e840020000040380881977a0140480a01e0280000c, 0x180400a00800801000020008010000041d80100002402807008018020000160340620f00c00004804006fec01800004018018000060080d00200000c0b80300001c04809000034009e90120000280400e01c00008]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 946323 906868 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1957 113 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 906868 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
