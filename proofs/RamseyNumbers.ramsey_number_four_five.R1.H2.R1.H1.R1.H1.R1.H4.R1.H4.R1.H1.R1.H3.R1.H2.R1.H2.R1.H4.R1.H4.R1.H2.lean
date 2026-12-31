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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[6,1,2,3,4,5,0],[6,2,1,4,3,5,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 64160) = true := by decide
private def ptags_0 : List Nat := [0x39063000650630007c24b0003b04b, 0x56663000780630003c06300069063, 0x5d471000494710000726630005a663, 0x55871000518710004d871000516710, 0x51c7100049c7100049a710005d8710, 0x520710004e07100051e710005dc710, 0x5a471000564710005e271000560710, 0x5a871000568710005a671000526710, 0x418810005d6810005d4810004d4810, 0x5da810005d8810004d881000498810, 0x49e810005dc810004dc8100049c810, 0x5e2810005e0810004e0810004a0810, 0x5a681000526810005a481000564810, 0x4d6910005d4910004d491000568810, 0x55891000518910004d891000498910, 0x55e9100049e910005dc910005d8910, 0x564910005e2910004a0910005de910, 0x568910005a691000526910005a4910, 0x4dea10005daa10004daa100049aa10, 0x5a6a10005a4a1000564a10005dea10, 0x4e0b10005dcb10004dcb1000568a10, 0x526b10005a4b1000564b10005e0b10, 0x5dec100049ec1000568b10005a6b10, 0x5e0c1000520c10004e0c10004a0c10, 0x5a6c1000526c10005a4c1000564c10, 0x526d10005a4d1000564d1000568c10, 0x5a6e10005a4e1000568d10005a6d10, 0x5a6f10005a4f1000564f1000568e10, 0x5a701000527010005a501000565010, 0x5ab410005a9310005ab21000569010, 0x49861800496618004d461800494618, 0x5e2618004e0618004a0618004d8618, 0x5a661800526618005a461800564618, 0x5d4818004d4818005a861800568618, 0x4d881800498818005d6818004d6818, 0x5da818005d88180055881800518818, 0x5dc8180055c8180051c818004dc818, 0x4e0818004a0818005de8180049e818, 0x564818005e28180056081800520818, 0x568818005a681800526818005a4818, 0x498918005d691800596918005d4918, 0x55c9180051c918005d891800518918, 0x5e2918005de9180055e918005dc918, 0x5a691800526918005a491800564918, 0x4dea180049ea18005daa1800568918, 0x526a18005a4a1800564a18005dea18, 0x55cb18004dcb1800568a18005a6a18, 0x520b18004e0b18004a0b18005dcb18, 0x5a6b1800526b18005a4b18005e0b18, 0x4e0c18004a0c18004dec1800568b18, 0x526c18005a4c1800564c1800520c18, 0x564d18005dcd1800568c18005a6c18, 0x568d18005a6d1800526d18005a4d18, 0x526e18005a4e1800564e18005dee18, 0x5a4f1800564f1800568e18005a6e18, 0x5a70180052701800565018005a6f18, 0x5ab418005a9318005ab21800569018, 0x456520004d45200049452000454520, 0x45a520004d85200049852000458520, 0x4605200049e5200045c520004da520, 0x526520005a452000564520005e2520, 0x4d47200049472000568520005a6520, 0x558720004987200045872000456720, 0x4607200045e7200049c7200045c720, 0x5a672000526720005a4720005e2720, 0x51492000494920005a872000568720, 0x518920004589200045692000554920, 0x564920005e2920004609200045c920, 0x568920005a692000526920005a4920, 0x5a4a200049ea20005aa920005a8920, 0x45cb2000568a20005a6a2000526a20, 0x526b2000460b200055cb20004dcb20, 0x460c200045ec2000568b20005a6b20, 0x5a4c2000564c20005e2c20004a0c20, 0x59cd2000568c20005a6c2000526c20, 0x5a6d20005a4d2000564d2000460d20, 0x5a6e20005a4e200045ee2000568d20, 0x565020005a6f20005a4f2000568e20, 0x5ab22000569020005a7020005a5020, 0x49462800454628005ab420005a9320, 0x4986280045862800456628004d4628, 0x49c6280045c6280045a628004d8628, 0x4de6280049e6280045e628004dc628, 0x5e2628004606280055e6280051e628, 0x5a662800526628005a462800564628, 0x49482800354828005a862800568628, 0x4d882800498828004d6828004d4828, 0x4da8280049a8280039a82800598828, 0x49e828004dc8280049c828005da828, 0x5e2828004e0828004a0828004de828, 0x5a682800526828005a482800564828, 0x59aa280045aa28005aa82800568828, 0x4dea280049ea280045ea28005daa28, 0x526a28005a4a2800564a28005e2a28, 0x49cb280045cb2800568a28005a6a28, 0x5e2b28004e0b2800460b280055cb28, 0x568b28005a6b2800526b2800564b28, 0x460c28004dec280049ec280045ec28, 0x5e2c2800560c28004e0c28004a0c28, 0x5a6c2800526c28005a4c2800564c28, 0x51cd280049cd280045cd2800568c28, 0x526d2800564d28005e2d2800460d28, 0x564e28004dee280049ee28005a6d28, 0x568e28005a6e2800526e28005a4e28, 0x5a6f28005a4f2800564f28005e2f28, 0x5a702800527028005a502800565028, 0x5ab428005a9328005ab22800569028, 0x4607300045e7300045873000456730, 0x526730005a473000564730005e2730, 0x5aa730005a873000568730005a6730, 0x4dea300049ea300045ea30004daa30, 0x526a3000564a30005e2a30005dea30, 0x460b300045cb3000568a30005a6a30, 0x5a4b3000564b30005e2b30004e0b30, 0x45ec3000568b30005a6b3000526b30, 0x5e2c3000460c30004dec300049ec30, 0x5a6c3000526c30005a4c3000564c30, 0x5e2d30004a0d3000460d3000568c30, 0x568d30005a6d3000526d3000564d30, 0x5e2e30005dee300049ee300045ee30, 0x5e2f3000568e30005a6e30005a4e30, 0x5e3030005a6f3000526f30005a4f30, 0x5ab23000569030005a703000527030, 0x55aa38004daa38005ab430005a9330, 0x5e2a38005dea380049ea38005daa38, 0x460b380055cb38005a6a38005a4a38, 0x4dec38005a6b38005a4b38005e2b38, 0x5e0c3800460c38005dec380051ec38, 0x45cd38005a6c38005a4c38005e2c38, 0x5a6d38005a4d38005e2d38005dcd38, 0x5a6e38005a4e38005e2e38005dee38, 0x5a5038005e3038005a4f38005e2f38, 0x5ab438005a9338005ab238005a7038, 0x526a40005e2a40005dea40005daa40, 0x55cb400051cb40004dcb400049cb40, 0x526b40005e2b40004e0b40005dcb40, 0x5e0c4000460c40004dec400049ec40, 0x5dcd4000526c4000564c40005e2c40, 0x5dee4000526d40005e2d40004e0d40, 0x5e2f4000526e4000564e40005e2e40, 0x527040005e304000526f4000564f40, 0x5e2a48005ab440005a9340005ab240, 0x49ec48005e2b4800460b480055cb48, 0x5e2c48005e0c4800460c48005dec48, 0x45ee48005e2d48005dcd480045cd48, 0x5e3048005e2f48005e2e48005dee48, 0x5e2d50005ab448005a9348005ab248, 0x5a6d5000526d50005a4d5000564d50, 0x5e2f50005aad50005a8d5000568d50, 0x5a6f5000526f50005a4f5000564f50, 0x5ab450005a9350005ab25000568f50, 0x526e58005a4e5800564e58005e2e58, 0x5aae58005a8e5800568e58005a6e58, 0x527058005a505800565058005e3058, 0x5ab058005a905800569058005a7058, 0x5e2f60005ab458005a9358005ab258, 0x5a6f6000526f60005a4f6000564f60, 0x5e3060005aaf60005a8f6000568f60, 0x5a706000527060005a506000565060, 0x5ab260005ab060005a906000569060, 0x564e68005e2e68005ab460005a9360, 0x568e68005a6e6800526e68005a4e68, 0x565068005e3068005aae68005a8e68, 0x569068005a706800527068005a5068, 0x5e2f70005ab468005a9368005ab268, 0x5a6f7000526f70005a4f7000564f70, 0x5ab470005a9370005ab27000568f70, 0x5ab280005ab478005a9378005ab278, 0xa10620108906201005ab480005a9380, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c4620109446201, 0xa18820109188201089882010b446201, 0xbd882010b9882010b1882010a988201, 0xb44a2010ac4a2010a44a2010944a201, 0x9ca22010b44c2010ac4c2010a44c201, 0xbd083010bd662010ace22010a4a2201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010bd0a3010a48a30109c8a301, 0xbd0e3010a48e30109c8e3010bd8a301, 0xace23010a4a230109ca23010bd4e301, 0x920c4010bd663010bd243010bce4301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010bd0c4010bccc4010ba0c401, 0xbd904010acd040109c904010bd8c401, 0xbd664010bd244010bce44010ace2401, 0xaa4e5010a24e50109a4e5010924e501, 0xacce5010a48e5010ba4e5010b24e501, 0xbd8e5010bd4e5010bd0e5010bcce501, 0xacd25010a49250109c925010ac52501, 0x9ca25010bd925010bd525010bd12501, 0xbd245010bce45010ace25010a4a2501, 0xa25060109a50601092506010bd66501, 0x9c906010ba506010b2506010aa50601, 0xa49260109c926010acd06010a490601, 0xbd926010bd526010bd126010acd2601, 0xbd246010bce46010ace26010a4a2601, 0xa25070109a50701092507010bd66601, 0x9c907010ba507010b2507010aa50701, 0xbd507010bd107010acd07010a490701, 0xacd27010a49270109c927010bd90701, 0xbce47010bd927010bd527010bd12701, 0xac528010a4528010bd667010bd24701, 0xa4a280109ca280109c928010b452801, 0xbd668010bd248010bce48010ace2801, 0xbce49010ace29010a4a290109ca2901, 0x628831105a883110bd669010bd24901, 0x5a8a311083c83110838831107288311, 0x7aca311062ca3110728a3110628a311, 0x8c1431108b94311073143110838a311, 0x728c41105a8c41108b5831107b56311, 0xb3984110b316411073144110828c411, 0xb2d45110aad45110a2d4511062d4511, 0xa3945110b3145110ab145110a314511, 0xb4145110ac145110a4145110ab94511, 0xabd65110a3d65110b3165110a316511, 0xa3985110b3585110ab585110a358511, 0xa41c5110b3da5110b3985110ab98511, 0xb41e5110ac1e5110a41e5110b41c511, 0x73146110b2d46110aad46110a2d4611, 0xa3946110b3146110ab146110a314611, 0xac146110a4146110b3946110ab94611, 0xb3166110ab166110a3166110b414611, 0xa3d66110a3566110935661107b56611, 0xb3586110ab586110a3586110abd6611, 0xabda6110b3986110ab986110a398611, 0xb41c6110ac1c6110a41c6110b3da611, 0xa2d44190b41e6110ac1e6110a41e611, 0xb3144190ab144190a3144190aad4419, 0xb4144190ac144190a4144190a394419, 0x93564190b3164190a31641906b16419, 0xa3584190abd64190a3d64190a356419, 0xab984190a3984190b3584190ab58419, 0xb3da4190abda4190a3da4190b398419, 0xa41e4190b41c4190ac1c4190a41c419, 0x62ce51905a8e5190b41e4190ac1e419, 0xa3145190aad45190838e51907ace519, 0xa4145190a394519083945190b314519, 0xb3d65190a3d65190b3165190b414519, 0xa41c5190b3985190a3985190b358519, 0x62d47190b41e5190b41c5190ac1c519, 0xa314719073147190aad47190a2d4719, 0xa4147190a394719083947190ab14719, 0x9b167190931671906b167190ac14719, 0x935671907b567190ab167190a316719, 0xab9871909b987190ab587190a3d6719, 0xac1c7190a41c7190abda71909bda719, 0x629062105a906210ac1e7190a41e719, 0x7ad062106ad06210829062107290621, 0x6b16621083946210731462108390621, 0xbc1c6210bb986210bb566210bb16621, 0xa3948210b3148210aad4821062d4821, 0xa3568210b3168210b4148210ab94821, 0xb3988210a3988210ab588210a3d6821, 0xb41c8210ac1c8210a41c8210a3da821, 0x72927290629272905a927290b41e821, 0x7ad272906ad2729062d272908292729, 0x83d27290731272906b127290aad2729, 0xb4147290b3147290b2d4729062d4729, 0xb3d67290abd67290b31672906b16729, 0xb41e7290b3da7290b3987290b358729, 0xab149290a3149290aad4929062d4929, 0xa3989290b3d69290b3169290b314929, 0x5a928310b41e9290a41e9290b398929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x73148310b2d48310839283107b52831, 0xa4148310b3148310ab148310a314831, 0xa3568310b3168310b4148310ac14831, 0x9c968310b3d68310abd68310ab56831, 0xab988310a3988310b3588310ab58831, 0xb41c8310ac1c8310a41c8310b398831, 0xa2d4931092d4931062d49310b41e831, 0x941493109314931073149310aad4931, 0xab169310931693106b169310a414931, 0xa3d693109bd69310a35693109356931, 0xab589310a35893109b589310abd6931, 0x9c1e9310941e9310a41c93109398931, 0x62d28390629283905a928390a41e931, 0x731283906b1283907ad283906ad2839, 0xab148390aad4839083d283908392839, 0xab568390b3168390ab168390b414839, 0xab988390a3988390b3588390ab58839, 0xb41e8390ac1c8390a41c8390b398839, 0x73149390a2d4939092d4939062d4939, 0x6b1693909c1493909b9493908394939, 0x935693907b5693909b1693909316939, 0x9c9693909bd6939093d693909b56939, 0xab5893909b58939093589390acd6939, 0xa31494109c9a93909b9893909398939, 0xb3589410b3d69410b3169410b314941, 0x390820a41c9410b3989410a398941, 0x61082000590820005108200041082, 0x4c082000638820005b88200053882, 0x421020003a1020006d88200054082, 0x621020005a102000521020004a102, 0x4c102000639020005b90200053902, 0x6d9020006d1020005c90200054102, 0x532020004b2020003b2020006e102, 0x53a020006b202000632020005b202, 0x5ca020004c20200063a020005ba02, 0x43b020006e2020006da020006d202, 0x5430200063b020005bb0200053b02, 0x4c3820006e3020006db020006d302, 0x6dc820006d4020006cc0200054382, 0x5990a0005190a0004990a0004190a, 0x5c90a0004c10a0006990a0006190a, 0x4298a0006e10a0006d90a0006d10a, 0x6298a0005a98a0005298a0004a98a, 0x4c18a0006398a0005b98a0005398a, 0x6e18a0006d98a0006d18a0005418a, 0x5428a0004c28a00063a8a0005ba8a, 0x6da8a0006d28a0006ca8a0005ca8a, 0x5cb8a0005438a0004c38a0006e28a, 0x539920006dc8a0006d40a0006cc0a, 0x541920004c192000639920005b992, 0x6e1920006d9920006d1920005c992, 0x542120004c21200063a120005ba12, 0x6e2120006da120006d2120006ca12, 0x6cc120005cb92000543920004c392, 0x5ba9a00053a9a0006dc920006d412, 0x6d29a0006ca9a0004c29a00063a9a, 0x5439a0004c39a0006e29a0006da9a, 0x6dc9a0006d41a0006cc1a0005cb9a, 0x6db220006d3220004c32200063b22, 0x5cba2000543a20004c3a20006e322, 0x53b2a0006dca20006d4220006cc22, 0x6cb2a0004c32a00063b2a0005bb2a, 0x4c3aa0006e32a0006db2a0006d32a, 0x6d42a0006cc2a0005cbaa000543aa, 0x5cbb2000543b20004c3b20006dcaa, 0x40006dcb20006d4320006cc32, 0x3c00000034000000240000000c, 0x124000001140000006400000054, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001c4000001b4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x67c00000674000005e4000005d4, 0x6c4000006bc0000069c00000684, 0xabc00000ab40000099400000774, 0xbec00000bd400000bc400000bb4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xff400000efc00000ef400000dec, 0x10140000100c0000100400000ffc, 0x10340000102c000010240000101c, 0x1104000010540000104c00001044, 0x11240000111c000011140000110c, 0x11440000113c000011340000112c, 0x1214000011640000115c0000114c, 0x12340000122c000012240000121c, 0x125c000012540000124c00001244, 0x133c0000132c00001324]
private def c_0_0 : List Nat := [0x5b8c297059f27abaed0000abaac83b04558411d9e33921f67c0055d0ecb083babd57c0c81a2dc66cccecf885102b696b89b5b8002aeabe564aad581512ab4d69b301a6f67c001ec3dcc56cf000580b043bd9d0014d151d9c, 0xeeaf55f59f0640d19b3335bb68042883560b6c4dadd001576ce8765841dd5eabe564aa9579552a74d69b302a6f680002dcabb6743b2beb3cc297059f278bb2cf800abb6743b2beb3cb72d02eab3ec296e000aba1d95f59e, 0x5654d69b2b20015755eabfb3cc58f6b15578548aa30057c002aeab2b3a1d95f2c20eeaf56eadc10aa91552af2aa3d29ad366054dd5e800abb6743b2c20eeaf56e2be564a9555ab02aa3ca9ad366034dd6e000abb6743b2c2, 0x2d0b858a80056454185800abd672a7d4e57b4fe9f2bead8afeafd60ad35a0562dc136c2d6e8005642016e0005655ad5f800a794f55f0005655015e800abaaf5592b2000afecf3163dac55592b11042116b2b2000afa9bd5d, 0x5ca548ab318b420018b2cf60967ed0000abb67acf80058c38c722dbb3c0029b8f35d75740013d27cbb29b8005a2b6471ada588b3c712c55a03d98b0005b6b64712d900157ace54fa9caf69fd3e57d5b15fd5fac15a6b430b, 0xaaf562acd5aab753aa8551aa7552aaab9aacae40010121ecb59f32a6528492532b652002d19ac356c0ad1800574c04d52bb5e007ed18003566b182da200157ace54fa9cb758ab16b41684d5b0362a0015955d3546ad82950, 0x355554808f15ecc14d5d55000acad0d533625417b555000ac878950aa75500055d5ca5498bb183db54c002b2ab955d545a3ab15669a55aab6ca55c9aa6046ad64d5daa767840329001575729522a8c5ea980056557154534, 0x5e5564003346675c9602c1067560002b2354c16ce5571002b2a9d74aed5d6bb901136c94b516c66d55c001aa60a6aece2cc59f67c8090faeb5d2ab8005646aace55460a6aeaad40abf4fe9f2c957d580878acabb67aab000, 0xa875a2b556badb5bab7d70ae3560b5331ab8ac6b90b05fc0016c2d61c55c800559b3a1d822ac2ab611eae000672cf2ad10fa6956c002b2a76a8d5453ca7b4fa9fd402023c487af2ab4002a6559ab2002a6d5eae63c48090f, 0x5fac59859685c2af40055eabf672a7d4e57b4fe9f2beac03c487aff5fa002af55fb3953ea72bda7f4f95f56062a43c78addb44b3d822fd5fc6a858ad059e0015959c653550d52fe5e15590a55757d4fa9fd40a8350887b3b, 0x5655097f8005655057f000aee26d6e800648c8cb696d000b2d5659d038b4400213428cb967800abcb76ce54fa9cc5478acf57ab456c8e35fab695e8001602baadafd00157ace54fa9caf69fd3e57d5b15fd5fac15a6b42dd, 0x6494f958d3fab96757f31e5fe0c8b6543666c8c005721c6abd6b81f1c4aad9200057b566ce1015e443ebb2cc5f0b3d96af6424b457b96d5baaa15f572a7d4fd7f2ffa86c8c71ad76460017eb15662c8c0009f13accd8a800, 0x5e207167b2d4920015ed59b38c8c78d4eaa1546a790f57240580b29354c08d5aba090bbea92cf492cad24800674cf487d52000aecd51ac602c04002b2aa553c002bdab367080af221ec8ed12f6608b3cd55575eec15542be, 0x3410d5381a0009255ed350874da9d31fa7010c002b2a734e0002b2a70c7c002b210026d70843000af6b0d7303410c1831f03400124ae4a9e00124ae3a9c00124aeb65200124d376460015ed59b38405918f1492af2ae59d, 0xabd57c42d6000092562d5f0009256255e00156c21d5c00006ace55b001542a8d52aac00124d53aa40000d2bcaa20000d2b9aa00000d5395841dd5a54ca9a0000d539584a943b8855495300001ab3a1da9c8004934eea654d, 0x15a4f6d75a9cc4abb800492c669bae53dab9189313228c48005693da7b18c57500006abb57400092572d73001586b02ddad75b0002495cb5a5632d91095ac003176327b2b4800492b86b0800646ca6a713ca9f536ab55c, 0x6327b2aa000b3a1143b30f58411ed58000354e56159d0640d199daa000cb6d3da8b520000d2d1b500016a2d91c769c002bdb4b698002b236369400316b4768ad2000493682d1800492c598b000ac15b2b5d73ae95dc565a1, 0x589550002bd034b2ad2acf5aab715430b5f1688d53045aa00124abd03556d65d54a6f57575ab9278c2d722e15c65a29d53863f53158d35a6d5300055b49206965aa6b3b4e56130161755170ae52d16a98f04508ebe8aa5ab, 0x5b2b5471ad5000b65622da5fab54002bd034926d2d4c616aa16e59eb4eb68430e22060016a88610c002aa08603e218002bd034b06d2d540ec06d532b665840d522b410c218002492064157610300006924ab054ab7082d9e, 0xb640000d2bab62000710e45b4b396e55259c0029cdaeae438ed7ac95ae07c712cab600000d2afb5e0000d2b1b5c000d61abb596b4002b2604c14a85ac000926aeda900006980d54001699665a959ebc5659035aac8c81800, 0xb60a99675b2b6cb256e5b754c00124d9eb6e0000d249b6aae55e553b6c002ada495cb6d021adb58d678422da62e20ada80049206972ab05b14e5530e3108b5d8bdb3b68001532b61056cc005b059cb280faaab6238eae2d9, 0x1612625bc0016e19eda6616bcadd800aef6eab9b1467ac8c88b2967a002bbb1449492d9f5ba0016e185db90016cadbdb8000069545b7001686a8adcb64002d210361755167539aa2002a85513556a6d6d5454cb3800539, 0x501702834cb50370400497998946e0000a0941540dbf00136d27cd6a2696548cd7b7c0028a51252336c00578b793664dcdb4a136a6c800a1f44548cda0015e24dc9b0015e2dec9a9d9369374999b29466c8004da9be75dbd, 0x147a8da83b8a0014da9ca3947d41dc400170534dc300142d45dbeb820029852e5416f800531a66a8285800af16f67626e93326ade494b7d706e15144a33592ba59a17385384e100093e6b2574b34b695270b840027c5bf, 0x94573c004bd960a2ee2519b9c002c824cb9a0025edcbb980013426aa6172c004eab0f728005789353152d5c900096ee1d84b90002624c54b770c004d99376f6764e1b872c930dc79c2002e25c5b8ca6ae3800a3947d41dc6, 0xb7d42ee9dbcb869412750fa25706ea000af1646e9dd300164d32dd3001642c8d910015e270dc8933726de5c3b0b72ae64d95175eabed7e50696ae7dd1ba40028cdd0ba2002e229aa3d740005cd9472c65aa83b9d4653edc4, 0xbb16f2ec000b9a96ed31035b96dd85dd55f175ab95d759e2e5975d83ed760004bd51742c702117a1760002cf424cb6eb800ae438eeb000034b457c32d59f754004c74b5320004c898f315264c700096d2e4c898893264000, 0xa6d4d80055ba6b4d4002a0ae75a6ed9ed3d470556318bb94e43904f3d8df2ee800035676ee0000355c8718845aeabd5b0e20f0ac2ed800bb55ceb49eda9cc607b1eca9f768003236535389e155a9f768005adbb1764005cd, 0x2d14e98b000034aed5e539bbc001505dd646ca49e11827353ea69acbad5c96b8e0172389cdddd000ab2d71ac3574d6d630263f5869c536a746b0002bda754e800536354c0982968a6c001803032d14d800535a6d4d40055b, 0xbbac0a9d53863f4d6efd73ad255aed9ea382c62d71ecbb94e43904f6f8558005da62c6ad81561bbb4ea9c31fa6aa8191b292784609cd4fa9a6b2eb5725ae3805c8e273777c001aba6d774005daac3776ef535ab8c7d8b538, 0xaad766ee800a721ddcddd90000696139b000a818b3236524f08c139a9f536d75d6ae4b5c700b91c4e6d8b0005415ceb4ddb3da7a8e0dae6317729c87209e7b1be316000a86e6dc897aa2e992a0b7932263dd9ac37698b1ab, 0x609530001abb4d77d85de059ebcad4d57bc755c0001abc578c0031e5c0548aa5ab5635caf08e361eb5c575e20015c8585e100006aabd57000af6f05e0000ac8d89505ecc14d5de00000695cb0461777c00316ac15aeae5b1, 0xeeaa872557aa55300f5e45dab1ef35e700006960de6000af524d9c58378c3b32c576aaed28ad1c4bc10a5e555ea929b84358cb04005e561221440b18bca0004e0a06437940001abc77900059d03978c00249597532a9da2, 0xab94e2d35ae5ef4eaf3800034c929d00057b56eaad380009269ad35000b86a9d366086ae9a800357586d35dfbc155d6796c64ace19b80064a5a91bb3764a00155d54a754e18fde7a6b6b8710e45aec7c002abaa8e6cd5daa, 0xb833366c27c34d7527ea609b2002e1da9ba80012b258a574a1385a900128a5827e34c002ea2a151f36e6d5cd98f322de5c897aa2e99156bbb77eec1aa34c5ded4dac54d5518fb37bcf772ec87209ed78ab0002d168d82535, 0xaf13666c8009296f270dc8b8696ae4dbd9b33f666cd84ac962ea528a576fee52809ed28a51cf75113640028250341a81a70b940026cce1af16f1284db9fa002bc5bc9c370ec2dcab91726dec99af55f66cd7e928a0ee9156, 0xa90ab40001a55aab4005d8a737a5cddea00006acede908a11d9cde900150ed5331bd2002ec5e8bb00015eaffbd0002ec5ddbb00015eafebba002d95d8bb0002dbce19fb74aec000ab74fae9000ab74fe7e800034afa70800, 0xa02a02f98009b37c6f9000a3d46d2edf1001366f6df0001366f75ef0017b54ddee0017b14d51aa3a976f6800a3f4712edec0016ee6cb394777ac005d8a86ce59c800b65762a2deaa8f6b956d7262acc6f08ae672ce4002ad, 0xacc002f08ae61f7ec0001a5617e8005515b8c8efab29bed7e2fc8005654ed51aa8a794f69f53fa80540d8df7bf00017a8f55f04088232cbee0017ab032083cd7c2f5000925765f6000c8c9e329bea00141280a057d000503, 0xace5a6ce5fc000ac9803032a1670000f41ed7dab3800035596b300055eac02456500168982552a7169967d6400006ab1563000af524d9cacf59ab2af6592c2c71ae1ae4b64b42ddac55dab1d64ac400159563ac600159566, 0x55f5942231c06ac40aadff5bebac7930e6065ac220001ec5556fdff0016cad7dd95aecd2ff5fe0017ead7b1cbf9598f731d6220c4235fdbfc0000d2c0bfa002dbd645bcc8d842acb677587131861b59ad3086ac775d7bb1d, 0x2d8cd1813052d0c08005b8b64c2efcda6bb7756d1154bbf6b0d56000016e2d930bbf369aeb572bb76bd6bdd91c4c555b5b3bf421afdd6363d75d655fe06ac419adff0017ead783306b7f58e8446200000d04408800124ab0, 0xc0c002d9572c0a002d95aec08002ee539064e6d9b034c0600124ae85d0002d92adc040019cdd8a8d51300800b657e6ffdae6056a9705ff0016cadc60061769ad75d5bb968aef9aa2a56b2abb376040c9863020005a8d5236, 0xb4d7e6dcdffc03809b4607c0a364668e210ccb564dad5f084905a027b8da0005b2bad81c00606bff6e6d35f350340b025d5bb818ad6d36320da1b4000a72e6eeca9b0d867db43680017ff00e02bf2ba301e04c0a27c4eb36, 0x2dcbc48160c6405b800213204c8706000ab25b879ab91e2c15821ab2dc001752fd61427c4eae65cc00124ae45c67bb058000349255cd535794e5612a50ee3c95d2eb1ed828005b8b6b824005b25af820005f350340afa29a, 0x62eb997dd656500740e800594c74aa835592b9c0e968580cd01881d000c116495136cb2973800492c5d721515cc000b730a13e2758ab3646ebc4798f5600c0cb42370004108132046e0017313c5d8ba57eb0a13e27573a37, 0x1c66d1649552a6c156b8e25954ed582af5502c0572fd090c9d8e035036c01600335800019ab382d0c00001b4592554a9afc5fa00124d5b034b2b055b5a6ebac9e2c5086b6152d3956238d6be0b46e2baf0aaf5c6b90aaae1, 0x1e254171ae427d83c00082108b5841000ac1572b5e0e0016e2d95d65ae38adadf5a9ec8ea731703b830db60d000cb5649b22aab2b06000b6559705000ae421071ad7a76aa0da2c92aa54d82968580c284f89d66759400572, 0xa7b4fa9fd40a8350b07e1027a4f96faec06a405842f222a43d8554313e27599e0f000acb07d3bae438d6b8e2560abd51aa8a794f69f53fa81506a12de06ac256f93c22cbad8510113e2757933321f50f080005654ed542a3, 0x27a4f96faec06a40478af2c2043ca9d43592cd19790646a4558f0f1000ac982b03a775c871ad71c4ac157aa35514f29ed3ea7f502a0d4227a4f96faec2d20d480b345e550c87e10000aca9dd721c6b5c712b055ea8d5453c, 0xacb078f1a775c871ad71c4ac157aa35514f29ed3ea7f502a0d425be406ad2ec5c8baca81b15ea54d6481f368cb88300006b50d9a32f46a1218533b160404002b2a775c871ad71c4ac157aa35514f29ed3ea7f502a0d42, 0x15c404002b2a775c871ad71c4ac157aa35514f29ed3ea7f502a0d422784f975d5aa864059ab3013e45985106000aca9dd721c6b5c712b055ea8d5453ca7b4fa9fd40a8350b078f120c4f175d5aa864059ab0913e459850f1, 0x5dac9d96ac92a2120d8afc5c654c9f00063ab282415122cbe97dade2d64f8001162a6b257d9b62a2b288b0005dcbe8da15164eb28d9116000ac89eaeb22ab8cd8df722a001739552a6c148a800a864059ab3013e1218533a, 0xab4bb09e9152a0b857196827c0d59a2356142c057116090b7cda2c92aa54d7e106000c99941b25be0015953b546aa29e53da7d4fea0541a855c871aaf5ae389580822035689f30027c001590e21c627d850b015c4f8d901f, 0x27b58c9f000bb46aeef60e2a75398c32322b5ceedd4c22c6d49e80003411d772d12a84580001aa72b0ace84508ec9823800aac41b07115000aca9dab1ae438d6b8e2560abd51aa8a794f69f53fa81506a108256c3c483101, 0x16c89f2d1b5d53196de45c80016793ea98b44005b8b657596b8e2b6a4f8aa93e0017596b8e2ae4c8ca85f565382d1b9550009269baeb278bb162df85b8540005b2b717596b8e2b6b7d6a7b23a9d586f0e0dacacb9771b6, 0x14e6a6ab5c1e002d9106c1a002d9542ab40018db07acb508000f31eabe87980020441193102000bf6a12ee5fa0017e953650b24db5420016caf0d410016cad7b3a0016cafd3300016c8aab2f0013657ab00000af4fcaf5, 0x53b8540052aa50a770a000492add5b800b656c3098006736eed9323653843089552237d707d4f60cc688a9b203b84800611a76ac55859d0ed8440053415843d632c5a6e4f175e110016c991df5a9d53f07885b5cb5c71610, 0x729684005a14dd5ceb49cabb76ba9ce187361670c8000354e5610773da96c281c16e386000258c298552a5c34a093b0b6170009592c50ac2c0012da54b9570e52c9694496ad4dbf50128e4ba62b320012a5994a800295d2d, 0xb6ec2f0d5aebab7729cdd909f689cdb040b25dcd5356b5860cbb800b437e6a8adcb6ec2ed326e4b775ab92d71723107108665b58ed6af84247d5973c93f78680026e4b76870cb23beaca6fb54f230486a6daebad5c85c8c4, 0x3ce728f6b843060000d5395856741903464068c0026eb4cc2eeada26086a8d1dac6c660cc1800af15e6cc800c298552a551001612c3587938d5800258c29856cca54b876152b61799a5dec3ce34b00012da6eb4369aa8adc, 0xb79546c22744e52a0fd8004dca7adb983b5d75ab92d718837471363b6b6998588665b58ed6af8424839973d93f660c0026e6477d594df626c485d13630016dd3729ebb94e6ec86f7376bc2cdd6307532f201e08e68d85569, 0xaf801dc215698f5fe6dd814a160dab5227b2f64003d953ca7e953d900148294cd653b72e6bbd90015fac058200f60c03800afc01c03800a2144e63ba2000a4949d14a23735c2000b096f2bc591b277b543cdb9b531db1800, 0x84972c0058498d6f2bc59137c8e2c1217b267190fc24b42001591c638c002bc59147764ec10005646f8df000b653652c5bcaa2a7ac8d93b335f1ab584a5260cfdccd2acd8dc23a2a0ea45ecd7e4ca9768cd8000170ebc599, 0xc2e9a2804b0b8925000584b0b61d272509b98700022a3b090ee5c9fafd85e69e1aaf55f70d80043e8ece3429c34001151d044a9030be1700090cec42bc2e001591d03a0001591d83b0002bc590b2285ec123837d64ce321f, 0x94d25f0ba6aa0134e4cded6b987c005397361dcd5a9b33e1b1ae35c0012fa99a8bc3c00266956b976852da509b736b0da83b9c8a8ec243b87872c2c94c3534f0bca54d09ee7761db1162a4a0004a093a79e1d00172e4a499, 0x492ae15c000a7387edbd545b840c81800a72e6eecda699a55985acc5e4b7270dafba575a7edd5bbb68af45dfbd26aad631f66f686e5a5b4a0140bcdc39b73692d61b50773a4a61ec3e9f6514a5b8985e8061f00186d41dcb, 0x1b2f3d06000b9b720ec4c8b4c40d6730b598b72d75d65ae388a80865936b6eddb3bf6bc6ebaf72db386e94fdbbb7a1794cd2ad50e4a22ac3690f0f283b9d87d3eca692f85d354d393386a4a000b9b28a52dc4c2f4030f800, 0x32200081da659cc2d662dcb5d75ab92d71c4540432c9b5b76ed9dfb5e375d975cdb9131c5bb2d3ea8317949462acc521dbc3b132266956b9d4668028b97c9f653497ba87412026aa45265384e938c8ee273cf001712e3a0c, 0xbaebdcb6ab8bf56be276216a609c3185c8577f414215450159c09bd3bf0c02b0006d5888c43536da1502b5fd6a6002ad8e9c44002ad90ac420031027ba67880001a90eadb710000c3b62b0f80038c8ee2761b000194c8b6a, 0xb0a5b55c5729dd6230fe20a649793351aa66158d6bc917c2ede89bd3be0881bbcd8be23c2b00057a7fcef800034d2cde80057a6b4d68005646b4d6800b4cb3985af2480741662dcb5d7596b8e22a021964dadbb76cefdaf1, 0x30d08c5f0005937ead78630777f58e04406ac745d80093f6f2ea4cd2ad49d384e2b4c40d6730b5e47412061bb27649662dcb5d75ad7ad71c57e8a80865936b6eddb3bf6bc6ebaf796b7225a1a00da6464bcae65a7d45be1c, 0x59cc2d7923b38d335272cc5b96baeb2d71c4540432c9b5b76ed9dfb5e375d7bdaf2ad3266a4514ac2fb0d9862865f9b536d0c6176fe8be00169985af247786e0f14330c00159143286002d75d65af7ec7123e1768f1b5188, 0x2acf3d41cae93f2d65a28b3401b4c8c974c52642b4d3a0d882990be4cc2ee99856000b3985da6598b72d75d65ae388a80865936b6eddb3bf6bc6ebaf7bf46052f51a30c7fc5db536a84748f5f6176002ad90b3fe002d3103, 0x156d5e8f91760024b5afbfa1616bd8b01d621e645170429025c2137a2a4520002076996730b598b72d75d6ae4b5c7115010cb26d6ddbb677ed78dd765d736e44c716ecb4faa0c5e52518ab314873370e1d8990bdefd5af, 0xb677ed78dd75ee682b932e16ecb4faa0c5e52518ab314876f12824eb0a760b6ab82ad40269d05956a0ce323b31b2ba8d36a51763c30d8ebfaacc2c0f214962ac44d47049593882809749e149bd114355e50bb72ae8c8b84b, 0x1719440bea35475418be00097a6ba9952b4b294a7017c0012861d8ac635b5061bfa1198e03306acd452000991736e405692d28a66cc7c38982e326292f26ad310359cc2d662dcb5d7596b8e2bf56bc3695010cb26d6ddb, 0xb5f5c9794cd2ad73663cc83b16f2e461c49c2dcfac9462acc521a0c0ad25a514a54c1719311a00db26a4b84bba87412061b9d327938522517465418a417c635b542104e18454c2bbfa6f50a80e06f17c070009933d05f0be, 0xa514a54f00e0003894e8dc41cf782b0006ad6f2bc591b277ba8cdd3b0748825cd653ca7e9504b00098257d1f4d098a904d753e12c005a6206b3985acc5b96baeb2d71c4540432c9b5b76ed9dfb5e375d7b96d65ccb55c5fa, 0xbfa0380031c669598b4b1d0ac002a1da1096002d310359cc2d662dcb5d7596b8e22a021964dadbb76cefdaf1baecb996d7299a558074db4a034d04292b7944ebc599b22a46be593afc976bfd8109747942d19ba760e91056, 0x2d6cd42b000bf4b5ed7b1c5bd598f731d62211afe831a94cd2a4d43a8951822000b4c40d6730b598b72d75d65ae388a80865936b6eddb3bf6bc6ebaf72db7ea70dd29fb776f45af5e5334074da4a012c2b03566ac7419844, 0xbc22baa12fa2d6290005af5af764711ac0ac0000749808800266da6206b3985acc5e4b7270daeba575a7edaf5af774715e8bf4540432b6bb76cd64dfbb5abc6ebaf72da03ace56765352c220560969426dcda92803800035, 0x1c6b6aaf0e264757edb0f6616b4052000ac2b26ed0a4aa577b075af5ae15aecdfa5b16d9651ac646ca6a713ca9f82d1bde115d5081996bbfabf00dd6664e06c00561aa183ad7ad70ad7656c5b6358c8d94d4e27953f05a37, 0x1f2c60f654f612451938ad5ad5208bd46a88474000a013ccd48b800034af6add395855daf4add5feaa15f2fea7d4fc81800ad629191d391f353aaf5fa632214520000349269cac20eebad5a1ed5ca4f15ad4d1f2000d62d9, 0x5566040001b23abbc8f60ebad6baa6539bc8e6efd01e1402c4d184763ac25851b8036002ab5b1bb2478005da23b83aa85deaa44740001bac36de708a4bad74ad754c9fb7729c903bc9775cddfabd0078501a308ec2ab49ed, 0xaf500a010017365f4bdb989a24bd2e4fa9e6514a5a0a2f9301ec000af5031b1000925751a0000b596b8af3220015e98630c00159186362c4d8a1ec3dcc60c300065aca995a1230c0000d5395841dd5a0f962ec6442951, 0x50773906a6aa308340023b5eb1fd2b00048e830d8a43b9b29a4bca34e134d06a8396898a4ca3b5eb1fd07000ba14010680057a8350600036290ee6d279d2a2e574bd97ca0cf649992c8ed7aa7d94d28ee85004808063e208, 0x276385d7a0e0009a13dc9641c002669564b69426dcda99131f0e24ec2c822e6a0e41a9c24fca55077393ecb197d74145d1941a002669564b69426dcda99131f0e24ec2c82123a0c36290ee6cd34ad5ea4cdc9afa7b2bf28b, 0x487734d031b5dcc8ee8a8393f2d120201b883689ac8741d3052b3a9c444a5e1c0a92c3b0a30c3240981df51a2845f0ad3a07ce240be000564508a1000564518a3000ab63b07600011e3303ec638628552b000b9ac8d0761e, 0xbbb7a2f4dfaac3334ab25b4a07066dcda99131ee6a433638712761641b38a9128bb9f744be2839a727e5a23b5eb7106d135566ea4473fc4508763097c0002304750611c000ffa568f8acc0055b57a3e92b00099b36e6d1b1, 0x6ccd14ab9290016f2bc591b26bd6c24c65708e2c12beb2a90100c7559c002bc57957cb395f000af766ec8d9459c002c859a57c0015e9f45700000760ebad6baa65e4a72e6c0f0476155a4f6b1b302c8eb5ad6aa5386e94fd, 0xb2364d5f25d9f56552008f2ae9040010a7f8874ab800ab7239fb90a2140023acfa01cc2ab4b23ad783a70dd29fb776f45397377a55bd6199a3f2819291d73c20f4c72845ecad4dba270864745e3b61a548a4111e22011429, 0x16f2bc591b27612630275a0b644545e110089a03451cab740055b1ca3940039f77c3a16c800ab63a074000b08570adca85a00004a09112200048893a3e244005bcaf0d5ac2241a0023c533fc21486a8fcb745c90400578, 0x2d3532ee032bc807823b0a37153d8daee6475aea95fa56f5863a811252244770fd21b1ea10ad09244290d10a00156c8690d00156d5e8fd1fa002ad8ee1dc002de578b2364ec24c647160920ba9122ff1682dd5b34005e891, 0x708d58b4d4f636bbaa95614011ec948911f843281ccb9e03ac61cc777d36e8997f0d2a4602b662de3f0000fd21b1e494800b795e2c8d9301d83ad74e1ba53f6eede8a72e6ef4ace9f4976802f5b093195c238b05335c2356, 0x9e140861cc779136c441db0d3179c315a288ef894800b795e2c8d9301d83aeb5ae9c374a7edddbd14e5cdde959d3e92ed0099a55a8c981bf42c6a601e651770195e408ec28dc3092148fd91d6b14cadc1eaf5b093195c238, 0x5eb612632b847160a66b846ad7e858d4cbb80caf201e08ec29941b8612c6d771816475aea92b7ac33e92ed002140f4530fc25243048add238fddcf88a07a002ad91c238000075693dac60c0b23ad754a9cb9bbb358666ccb, 0xb240701b63847b075d6b5d4e6fd0b1a99772f2321064e6c0f047615794c8b28370c26a7ad630ccb579ccd3405f2c25bcaf1646c983dbdaa1e6dcda98e0f40000ec1d75ad74e1ba53f6eede8a72e6ef4aceb795e2c8d93, 0x3834e5cd8504b6bb9918b14c1258853a92184ac926221ccf0ca4beb6a041c296180a4001591c420e000731078383980055b248490000cc19c29683487402428001eda72e6eecb634b6940281c19b736ae25c73c41b1bc0fc, 0x1f97e858b28370c24b4d4f64cc6cc0b23ad754a70dd29fb776f45e9ac25592da5041b36e6d4c898f735219b1c3893b0b5229c4a2e8cdcf50727e5a0da26a14a8d22e1cc491d4bfc11e23829000b9aebe0009a13187873000, 0xaf964d7aa5da01466e98e6a213c148cf125633848add238fddcf88a07a0029cb9b2ad31ebfcdba27604ed86952360e910e6a514a54f0e60014e6ee1e50dea75c60e60013340760ebad6baee032a997929cb9b03c11d85569, 0x1c06d8e2b7ac3334ab2c923d83a70dd6ba56baa64fdbb94e6f25dd7377e979b2d6437a2f481e163548c083208e61af2b23614b58c8d6bad2bb98db283da6e18c54f6120f47e052b096f2632ceaf1666c8b84b048e15c4fa, 0x99ae115bd61a723f07310c20611c852aba0136969ac75a56091c0e44a154857ace5dcc6e784f125633848add238fddcf88a1220000d2f0b3a1d955ac20ee07af1a14582c9d8d3264940c84e30a6126e086000034aec85000, 0xa5612de091af1665c2291af9440730910000398cd613db5398c3236255ac8add92062445654cb5f7584880001d53c0db1c6327b6a71146120f6ed2f0424c851adc3af1646c9dd75eb6415c1b56475ad89318b335f003a5d, 0x2ad6112725041b85a9110a001334ab29152744289cc7b0894106e16a443980000e07b7680db1cac3334ab319a9f7d6b5d733db5398c31222845578539bb23f08190aa2a2b2d7dd6a98848dadd7218c8563ad2322bb87a1a0, 0x952c82d7b6e2915bd61a194b26b1828044a4b94141feea84abfd0508549f88f14d09414000034d389f800ab6af47f8ff000ac89f929000c8d94df523d4b14e8dc26ceac6e00053ca7e9691e00148a8450753e470004cd, 0xbbb6bd6b85646f7a2fd2caacd784571015facf97e1021e6c5cd960c642398855c3af1642ccd917096091c2b8af964c03a5d5eb1d9d112f1a2f666d11c4a0952c335659cd8ec44f09e3400ea8651b80a13ad2d4e72a2c5028, 0x6155a4420910009240d31e5e2b86a9d4c572370d596c608254b40dc0014d84aa3613ecd16689d1b800199b3546a2540024a496cec4880001c0f6ed01b639334ab091aeb5cd91d60beaca6a75b79c37daa6dd23593f6eb572, 0x1ff75978056baf6d46e323bea92aa754f1078318b883000cf99dafd10a20d6dad815820c001aca997908e000bb406d8e561ae95b2db8a42066b0488ff122002eb056acc3fc0001b6382446e2f05f2ced0960e322c86b909d, 0x14eeac830136a9c180000ee1e1612c30601dc0009d13e2c057332160000f708510243d6b8810014d05610f5cb4dd6210f0009257118600055ade2ce6c75e2c8dd39f5466c9a5d2f80000db1cb74246ed32d23969c565b7, 0xaeb76cc8d4ea9e6b0861140ec0006e323ac17d594d4e1f2646fb60b2a66b11b9045901e0005ba62ec64c35692255cd85329a9d580409915b1844180760003887189f13ac559b0b046ead83baa45540c2ce876556a947b030, 0x1c06d8e03d1221d86e0526477d6a75f62a6411770520000380db1c07a2443b0dc99a0a2dd0832f976ab5d731587b6ba9b5b6f76eda54ea9ebb8d611c0ac4507a32121868163ad20a4148000dcb757683b078ad75cc561ed, 0x2220cd76113bf0408402c458a278722a95963d43c00057a148290005646b82900001c0f44881b6383703b05230d5a583d7361558082045ae427c2280049206a9baeb278bb17731b1eab2d56102b3b4e422ac26140d022800, 0x98e93b0b4e24766c521af55672d2e261cb0ac5d8c986ad2c1cd90f4ae61e194df5234204f1911a9b7e96c61190038c5c89fb116bf0f86d7160424bb974bc71c4651a86f1050d0780009243c078000aca9baeb5bcb8d5a13c, 0x8d6874ad44182450c4000001c0f6ed01b63892925afc35777b070782a75398c32322b5ceedd4c22c6d43c00001c0f6ed01b63892d252fc35777b072f099a0a048dba1065f1284db9b5734ab28b4b7322e7dd150727c2920d, 0x477734ab28b4b7322e7dd150727cd8a435eaaceed24a496bf0d5ddec1cbc25a5c4c39616b0b1763261ab4b073643d2b9b29a9d7d48d1113c6206a69029017e96c611b1038c5c89fc3f6bc36880118e5dcb1d50cae2c3c000, 0x6d5028e899e32925e8d2624bd374720003563701395b716daa0940a3a2678c119492f46a6ea5e1b800235c63112241e90dc00023c3e4638828a04d80008a1e00703d12206d8e5ba1073341417c41a9426dcda98e93b0b4e2, 0xc3893ae8a8393f2d2e204549492d782fc35777b070a427ac5d8c986ad2c1c3c1b21e95ce69b2165353afaa40402444f1881a9b218812edbf4b63088e313eb4ed786d13637072463451106389d13ef25c0700035609cadb8b, 0xa737643386f9b56beeb54cbc884c239a36155a6ba9e73b6e3014000b64a454edaebad5c96b8dd1c56d991df5652344979367560a00000e56f58666956036c701edda050246dd0832f896d284db9b5321459b198f73521dcf, 0x1c421996d63b5abe2eb83d65cba2e5da1b9170c5c9f6b0a5dec3d8908aa0466a037981e0004cfb14114005a8bc95caed89f13b6cd8603d0016c92c584b78d5aa8a9eb009529629d3067ec224cd01ce11d150c5220a263ddc]
private def c_0_1 : List Nat := [0xa169e072000b1b3cc6e0004da9be770d10007190fa3b85026c00578b7b26ee1da99b0941274f31220000d0816026ad4035a32063a81b0431820c005bf501419ad190102002ec5b8b64ce6dddffa8951956b0bbf369aeb572, 0x22c0027dd1e4c4a1a65cd64ec44c002461ea8b61610f000a714d51ea369187aa2d8583d8002b23c03d4005031c93264aa91c3b3d47a4b2534a1e7d8e4000a3edf50b4f03d00025e9f7282c2e1db0f622c60dc50f2c947dbe, 0xabb556d2acf5e4bdef13242d8574b52b112acd881a4012226ec9d911a23926c0f6ba92d88e10f9953d6798dc5096325051eb0a98ac44ee122001200f69652d8879134bd3b67726222c9a2df50b4f0470005174f14be5f2a0, 0x1ed2c92dc96944d65311901c839000502481684e82254b77264b4a91376a70ecef9b09b8720007369fe5f278a166a03a35f1b8002bc59113764c4a80049356d5e81a106205809ab94725dad19095540cc6143b40c1021d53, 0xaaeb3cb632567020400083122a0a81081aa8e6cd596844b68d82535ab94e2d31d05e4bde9d5ae2061ded0a4012a370724b521f47c8e4b233e1b1ae8810006ad2ddc392d289acd854c064267d8723800281240b42741129ab, 0xb6b7d6fb323ae56f2e45c317246ac2977b0f62422a81254335cb0810016e2d9339b7769afcb0bbfe1e2d75d56054e6d12e073777f019aab974dad0dc32f2142c2a5a2ee206c3d890c81143c0003575518f881ac369aefde0, 0xa02a0040800b656e03c5d65ae38adadf5becc8eb92812543344ab564dc31090b9e1b8002d95f5becc8eb95d64b62e48d39612a0015f091b2a244004d96736eec8d935eb6415c238b0490100c75122002d95b80f17596b8e2, 0x7375cc0f5696587b448df3502190ea0e46ac96c281c16ea1e0001eda72e6eeca6e0b2729bf0e40016c99cdbb0f184708573ad27b6d7539737766de5c8b87864281c1b0b61ec4845502750323751b80003c13e1022446e503, 0x278470001ab502641ac93c000ce6dddb2b5d4e5cd864bb3845408280f136308573ad27b4ea081b78371c21db0d2e188e0009b736ae68dc0007b69cb9bbb296c281c16ea20400339b776c83c081b5d533088dca73766f2610, 0x748470005b8b64ce6dd91cbacb5c715afbb35c866a81b4d7e6ff886bb76cd96d63bf76b57883d424ba1975cbb427d901dc8172f309e000b656e19cdbbb5d4e6ecb9b0c8472d35f96177fd815d55c180ee5da1a6d72028179, 0x4a18766d4db50185e8313c0016cadc339b777596b8e2ae4472f98280f13609f5b559c24591df517370d94a5a23187540128196e5c9e000b656e0140789b0a048e5d6ae4b5c668e22796d591df5bec4a84adbc1b8e1069930, 0xb764f2d75397377708e0280f1362d35f96177fd815d55c168b01ddfb976869b1aab86140bca5ac3a20c310830016e2d9339b76472f98280f1362eb5af5af7647113cb4d7e6ff886bb76cd96d63bf76b57883d5d172ed0dc3, 0xac8f213c00090cec22ac34470005b26736ec140789b0472f993cb5d846ee53973620ea6610bc807ab9b2cad35d5670913da70528050b86c612d24ec3a748ae86210220c00539bb8a0940cf33a4189bb15d0016cadc339, 0x6165b17c5d7baab3eb1dd6304b28b6cd89b7369219d845447274a472788c21696d000ad88216e20800196ad4b51570712d7304002d95b89b36ed9ccd89b7369219d861768aef9aab596c18fb3745447274a472788c21696c, 0x2da5baca9d02080026cabeb2b646c9d904768e1204462dc002784f15045b4005d34a949cb6000b716c985df9b4c5b2eaaf8bad5caedacfbaf6bd6bd63304b29975d9b677e88216dbfc0d588335208002d95b89b36ed9cda6, 0x9b736ae6dc898f87127584990410ab573ad35d4f6ddb382c62d754c367770279b5658834aeca592d288f626051771a93a624e125edfa802ba0026cb39b760a26c15608841128292b096f2633a2b22af8b61be52364dec9c6, 0x5957582b1820016caddb392080a26c1569b736a63cc8b9b6112761cb9057591df5c20ca708ad82317589f0b95ae834c12825033cc6592872e574005cd94b25a511ec4c0a2ee35274c49c24bdbf500608005b2b76ce4144d8, 0xaf16450b9f4b0564cfca1f8bc40c00561bb4608c356bae67b6bad77a9cc62a791520a40d652f01581588a5db61153050213644bd0b58ac00060aed323beb53aa79b62a66d17a1860017698cd69ae6c8eb05f5a9d534db1ac, 0x19c5ac62cd74e32545508a1871796b2151381ee1c87b001366dc323089532c839f1d0482011a02ea5c98256483ef00790aa8122a8005b26477586292273e3140031a640cd04f0a05a4c245696b000af481903001612634c4, 0x2d275432b800b016811dfd8bd0dd0a88f8d84fc090120017626cdb20882b2b0b569b136ac8d937096429cdd97377ead7de9bad532f22cf42884d7aab808e68d85569aeb5dcdb9db1f353d6723b470c6191cf09e240eb592b, 0x4a0d8dab5c3708e8948d91b27666be1562d801d2ed9008803a8056156e2b03ddaebad5cad7ad71a638afd5b503f6c191df52aa07594d4e5ab53f05de12222c0e49b45fa41880b3c60cc999704859c8ed1c2f5570bee784f1, 0x1762d9058b5d5329cde47377a40f047346cb1852ceaee160005b2bb1366dc2beb2b646c9d90bad5cad7ad71c57eadab23bea55594df6c17784889016788ed1c2ce4817dcba98c3010642c000b717626cdb205136263cda, 0x2db6542c1d0b4c71afc9be616bc8b7543a8a1eea3d6a55a2a8809202444feb8982bd56bad9ddb13b7ed9887b00006aac18200006ab813f000af6b792200156c90120000acab7120000af6b690100156d5f8aa00006ab407b, 0xa1e404904969447b1305c451771a8ca6250735e8d295202001412819ea480005cd527358551ec94725d45a8a4c54665a283202001402829e82a8004d9bb16e2d90289b170ec859157c951c259374535a8629198f36928012, 0xa7376433daabc97ead7c7608ec2ab4d7536e76cb5b8324408d6b45e22e8561c13f0002b44e309244002dc5b2b5d7596b8e2b6a074aa90615d11c808006720a26c1560f76112d24ec3896d2810108803968a0d67a1ec00512, 0xb64b457acd8522a495bd61b6b5ceb4d753b67b6eddaea996a2ee539bb219ed52138ec11ed7b837185ac1183f05923c160005646e89f800b644fea65d6b5eb5eec8e22037e80f901001366d92d15eaa495bd6142884c80ddc, 0x673366dc5b2b2364d68af557136148a54a1a2b11c5825255848093f25300874180b48c12a902c6477d41fb29a9d53f05e0f25f6baeb5722aab5c69b15222389d0ae7114c1a1bc3b4420b000323beb53aa79d507e0026cdb8, 0x5eb6200902c284406011292ea5c98255227f842b9d693db76d8c5aea996a109c7608f07d2223c83d128a20120016ed9cdb8b6554856611bf56d6eb155b60c8efaad7bc263594df615c40a094143fa4fc002b2386404005bb, 0x6736c991df5c200fea754fc1783f08dfa39775ad78650b4e0016000b77366dc5b26721ec82561051360ab250525612de58698cd59d1599b225b12a58247016148d7cb2601dec96d9e13c4072734ea2b168ca8b154355c103, 0x36b1dad796b244b5963917610450103280400000d2bd08cabd64acf041694833180400000d2493222bd575725b0119588b1568430892ec5d43c823000b656e0165b5ae75a6ba9edbb753ea75ae257766d78ce18a0b0005bb, 0xc237e96c12f36d758aadb003b6bd6bde1223594f306506150879afd5dc1217d98d18b1790a9068044fcb90120016e26c8e8284fe21da3220c0001195a6c4314005b8b642b2dad73ad35d4f6ddba9f5398c5aea98414d9dd9, 0x143a795cd0580026cdbb6736cadc0289b05588256156e57528292025612de58698cd59d15912d8952c12380b0a46c9d2c7b25b6784f101c9cd3a8ac5a32a2c550d9aeae081af5b100b010323beb84194d4ebed53f05e0f, 0x156c91906000af4450a33f318051800b65366eb5f5becc8ef75ed268365cc9040000a12a0912060b1c21030000a12a09105837081a50188d5881800beb7d86e250b08d59d126e24231481800b6575991b291a64bdd08c5, 0xac2c8ea7155bc350aeb2d84e6431ca0e880d888c298c72e48c6318f77e43000339b776cb086112ab786fad4f64753ab0b05606bb9735652460019cdbbb7136500a404e6bd51dd5f11428c47a2244ee5f1110680cfe47410c, 0x2be48e6e160218002d95bb6736e26ca73477846eb2d8abe2311122772f888831ff4ad018743947f2228a2000673366d95bb4babd51dab7ac22510e9bd0440301bc5e27e002d9339b77366dc610c224f900a405ea8eefad4f, 0xa64994a2000b64ce6ddcd9b7184b086115b13b48213e5eac8d949552237d6fb5e11e753eb0d4ea8440b05dd65ae0c2d7dfaabf29a51c974de432565009f09765a1e30da4fca24410a450ce9c7162e075029b28dd05576961, 0x7e5c886000b7970cb91772e4002d94d96ac2e6fadf623496eeb5af0cac8f07dc3b0a96ac3ced2085c92ecb496a5b4b90009b2194b0cb197c5b532cb0a334cd5097200078c36b8b2da0026ca7d97a51132aa0a325840052f, 0x9452957aa3bac29765a9e30db1050e93f8c12ad201860016ca6c977b0b61e76a5a4d65d58b144304002df50b4ca5d4005b26736ec09610c22b609f103b7970cbbd85b0f62422e1c4b42e6fadf6235722fd323c1753ea710c, 0xac261a802704811805182372a3a2031853186371112362ee5ab293d18cc9964b4876a6d80b3caa587c80b0006736eed9611bad6befd11503a07cd92c95db769db98d2b0501f218d0014ed51aa81d23aa8118d0013659cdbb, 0xb77366514a5c218456c1046477d705b29bacb5c185af27d7eaafd4fa9c05900caba009765a9e30db1049f816000ce6ddcd9b716ca52e12c218456c10427cbd51db23beb82d94dd65ae0c0aa911bc36befd60fabf53ea72b7, 0x118889cb62220c7fd2b4061d0509ca88a7d048e31247a4e99460cae97b2f92e97b30c1d4f5d0082c631c8027028635e600c0280025d4b953878c36b8b31a0000d34c318001591dd30c0015e923246001591af246002d9339, 0xce6dc5bb9b2bd51dd5f4cb2ba5ecbe4ba7ae8024080c3a1ca8a344489222923000ac8e60160016ed9cdb89b36ca514a5c218456c10427cbd51db2365255488df5bed78479d4fac353aa1102bad6befd60fabf82d5b816, 0xc237e96c5d627c556d7ad7bc2444185422076f2e45c32342e6c2a5a2ef61ec4ced476bd482045c2443252c964df25cc10140a450c0b123a4e9c2829d162f5957e87d5dc121cb13d3ff6c17dbb880c5a4ac0e87e4e5445014, 0x15ec257709c2e8b1dab96930c002c5d8a2b00010fa308c448c005b29b25d58b2a128843000539737764f68284a8244160dc708940ed8696ac9b8e50597060c0005bb6736cadc4d9ac204814323beb84194d4ebed53f05d5f, 0x2a8328913a9905888939064e2f04d03ac9ae3b076a88a2163476000b77366dc5b2672976d75d9b5e5ae4bb2c5ea8eede5397366f429b72285020c2986590b58ba0ca138d11aaba966a228131ff4ad180c30002d645d84114, 0x1b0002d9339b776e26cc979457ba52b2c5ea8eede5dbb5d766d79ed48e83138123a0b2ae804f82d65612ecb526a368c30a11642d47611761045057b09892bb84e14258f020b49748342c8005b2b7176ed75d9b5e369642d6, 0x21a3b205bb22862cdba98c0c04c8005b2b70ce6d75d975e3b87e90d78d02cc598abcd4ba3ea7920c002ddb39b716ca52a4095d28ade5aebb36bc6c3af1dc3f4868ec816ec8a18b46ea630300ed00156c990ec0003606d51f, 0x4ba4ec70d0048080476ac85ac550830dabd92e94bd2c26461a031422f6dca1082314f1818422412500049000b76ce6dc5b294a90251496287889ba8270c1181fe18c436222189860016ed9cdb8b65295204aeb5d764770fd, 0x12d25a8da14e0019cdbbb656e26c814ae75a6edd4c3dac60d99b565804ade619b87616c3ced5ea8eec4845c396ba9cb9b0a0706e45d9b5e68c23d4eaeb53eb5db556f584144a592d28937982bdd25c595274cb2ba5ecbe, 0x14e976805194cb2f45927b94d28e4bd2e4808046d0bc4df7c46b2d658e332a93d312650cc29896ecf1c300b431824c005b2b76ce6dc4d94bb4668023bbb76ba031422f78621082315118184a241270004980097b2f93e8b2, 0x90466849800ab64386b000ab6af4800bc00156c780b40012f65f13b1500019cdbb9b36e2d90920295ceb4ddba987b58c1b336acb0095bcc3370ec2d879dabd6c4845b5d4e5cd850383722ecdaf34611ebadb556f584143af, 0x673366dc5b2124052b9d69bb7530f6b183666d596012b79866e1d85b0f3b57aa3bb12116e45aebb36bea7575a9f6d6b08281262a1328b417835a8cd274ba91d0649f14e48e061242d6685d4d64198f19642d633648a8d2ed, 0x2282bd84b1b13026a9989a0016ee6cb3947687516462192002ddb39b71366d932c5ea8eed75d9b5e2a1328b417835a8cd274ba91d0649f14e48e061242d6369d48cc192b58a21220fcbb59345d08c2a0002b2294368005bb, 0xad376ed75d9b5f530da9ed6306ccd1d4eaeb53edad6105024c540994cb2f65f0e1126002ddb399b36c9962f547746693a4741848cb58c98002696b12208cbb44c800b644884cb26610118230009b225c4c9441320008bb08, 0x1503692e8ee1fa436805194cb2f8590e194d28e4ba404024d605cb9286dd813860925180c621c1110c8300009692d49a8da0013665ecb04ca4d68ccb54ba2a0005b8b6536409014b79866e1d85b0f624228924e73b6e4573, 0xbb27b4095bcb9170f0c9c10a1616c3ced0c17baf69e20d8de0300009b2ce6dddb8b656f2e1812029866c2d879da43049573ad376ea61ed6306ccdab2c5ea8eed7539736140e0dc8bb36bcd1847a9d5d6a7d6bb6aadeb0893, 0x1500013d093a02741202258502a0005bf4f424c0001aa72b08ba874350a84d5ded33ea6c3636c1240011813c48f0a830000b640480a573ad27b6edb18b5d530d99b56580c2e18604b4050005b29b2052b9d69bb76ba9cb9b, 0x50b815b5aabb94e6ec84f064e6ed7834baccdaeaa1f0c14da870772f247293cf24ca24a5725da017b5ae034000741202258502480001a47687ce35a1a72b083b9ab2ea249509a80e8510544a44b6140bcb5e0ee0013e0a8, 0xa4a9ac76800b656e26ce009da71985da6b5d756ee539b4577cd5152b58c7c7681caaecdd0fa362d50f00e000630c36d301c064cb58f2cf0380000e03263c0700001ab563b4005b8b656ed9ccd938c8eee1dc8b78c2efcda6, 0x1da002d95b8b773659cdf9b4d7596b8e210d58ed6b2d616be01eae8baecbab90ed9457ba8025d95c996938a84d62dc004b0b97316d08e22a0218ba94438c8ed0fdee1c0844544a416e7d9e80a800136537c974e62c932d27, 0x1da002dc5b29b36ed9cced38c8ed85df9b4d8000e5d6b5eb5eec8e2b677e84332dac76b57c5d707b7f1652e806ac419aa1f0c14388e4f21242dc0e0009b22de4b2731da996570b24bb28e4bd004c82dc004d9a4f494baa7b, 0x65b58ed6af807aba10f860a1c2dc8e0c29e42dc000443a0901128c21da9bd374ea9de26c610009dd3ac4d8ed000112e5da659ecb4715d71849b4fd0ed9483c277cec136308000f64be9868fd1a21e3c0005c34b42e4fabca, 0xb716c80a30bbf369809028b79722e1d854b45dec3d89c393b422834c00070f7302bad5cad7dd916eb5ed9b151c57ed8f5fa10d75eb1acabfc0d58830e038002ec5b8b65366ddb39ae47191ddbc6177e6d3544a8cab471086, 0x16c99cdbbc23842b9d75a9f6bab48f9bb36bc6712b7520d4005cdc3d4c53c8340013d64ba934c53740e000b085dc0a0000240503c0120016c99cdd8b76052fc81cbff72ea22e8a8cab701daeb675caed89f13ac300a000, 0xaeb5aeb0dd9b5f259baa624c0148a19cd0f125e8d3590689c5344c16f6151b91ad285044b817128cc10b98b70f8b5861bc07b02585589085a258005b2b5d7929cb9b03ccb2ecdaf77cf0c6199c7b704d048b7000ac8e7878, 0x24e7fd2b1a08af21c890c3000ac8a78c2000ac8eb0b7000ce66cdb8b656ed284db9b455b08e10ae75a6d70fc51746541d4c1078700a00e4282b12da5ab9e93ac2e1fb11352f2539736079961b14860a10461d382140f6b18, 0xb5f770418282ac3f12861c49d8770fd229b536c0a5884866c54580e9a973e8c8ac50727e5a0a71b40701a27106b2584b2624c09a02dcd7a354c949a790badf03c0b7184d7861ba9194b596387faa45cde336f33816c00339, 0x1e000133a6b9803b400589b0e30c004d93db4e5cddd9bdd7b4f106c6f025800339b7784708083b876142dccdc3361ec48450b6002ddb39b716cae1a5ab0b84708573ad2706d75397361412dd75a9e3e4f6d4cbc8079965d9, 0xa036287685b0003b5280dc1da0026cd73ad296e9cb9b0a0706c8d9312d666be1ed6317644182899b4270cd7e4ba30ec28ed93a3c0ba8743d49adbd8ed001366c8d934b777014057391860768f04bf7baf88ed00148a8cdd3, 0x51586a6610bc80799605bb096f2c34c66acb3a50ca8b236091c0ed57162ac9d885ea080072619f4974782692ea08000339b77366c8591b048e15c217b26bd50fc5e1da0019cdbbb656baa65e4a72e6c0f32cc238402d891, 0xb716c99cdbbbacb5c715afbb220ed3044bf37fc435dbb66cb6b1dfbb5abc41eae8b9770ec2977b0e30c2285b0016c99cdbb1076b810044bf37fd812e0c0772ed0dc3b0a5dec38c308a080005b26736ee6cdaea72e6f08883, 0xb5f7e80701f03b5948528b2ac96d2d5cfba2a0e4f8fd9a68ed7aab396878d27588039711772fdc3b50994911bec40879e1213b82eec88090e22c1e0952da0fc0e0006736ed2020190e3f40058510787e66977b0e1147b000, 0x9b536c0ea8b4866c6b2dcfba2a0e4fcb4b8878c368fd9a76551daf5b28acec913f038148b6c4101e22c4a81c0016caddcd96736e041dc3b0a3d8618140b64faeb2d71c56d4aade1051361284da9b690cd8b23a9d586fad4f, 0x27d6d591df5bec4680e59112364c824fa4ba3c0ba93a1c0a85cd03c0016e2d95bb9b2ce6eb2d71c416eda955bc38484eb23beb82ea7ad5a9c4fab0d7217296efd5afbb220c145c3b0a9687b0c30293600710a2ac9430e81f, 0x2f84187813e4ba6f8e34fa2dc740100009b3656804fa4ba418004d907816ede591b27666be4a16ac20c144cda12986bf0f04ba400004d9b79646c9b56106558baccd4d216c005b2b71364105d65ae38ab908305096c5c85b, 0x4b44026626a4cd27480000520a31d110000136441b560797b5b1a6199a0f000339b77366c24c6b788e15f05b47620c141061e09767d058480740df1c688c0f0004d96736ec418280400f2c25bc98d6455f5930b748880363, 0x16cadc2a14b775ab90e05ae2e4715b56477d594df6272469cd10d001762ddb39b657e6ffd44b97519742adc076bab909f13acd84f8000514266d25020c0026c83c4b6080145eebe328a5829a4f65d691265a674c53eca3, 0x3fe958924062850910fa1d135000870009b24352d03c20c4001459913f5f08657e1e0974780009b36caddb390784188025b05170eccd7cafc974781755433004f90db5d846ee539bb38403939bae6142b49ed3827a9bd90d, 0xa72e6eee01507c0ac993af80025c1732026a0019c8bc1ac49232bfc05a0b911b33264002d94d9b76ce532cc1b5d766d7d397362844410e75e35a26c2715e0b98d90e0016eed9339b71366d75d9b5f84532d19476321d4e22, 0x26a6f45088821cebc6b42705a0b99009a000378874358682808700012e0b99010e000ce66cdbbb656baecb7b4cb4c9962f53476be9cb9bbb98468ca5d93e438de81507c0ac9a932800ab5d789ac02268005b2b776b8d1b2c, 0xce6ddcd9b649968ca5d1b5846d75d9b5e29e4fd3213447dd787e0feb583f0009b22dc3c10721c4908fbec23e002ad92d23e002ad91f21c0026cdb2b76ce532cc1a654652e8dac236baecdaf14f4e5cdddc93edec4d2d6, 0xfb0196b2401954143f000b65366dc339b769765aa5b9689ee4b26292e706ecdaf14f4e5cdc9f4ca8ec708c01bf3096b09a28441dbe05e102148a1c067689006550525a0019ccd9b656ed2ea3b6e408c299bd1422221209a, 0x33779a8d2ed3342cc00339b776cad75d9b5f8447093b75e4b4004d9b716c99cdbb4cb4652ea5b1b4cb17a9c13db846d75d9b5e29e9cb9b96b2d24fa3b1061f93dc964c525c96baf2764908fcc2752df04d05e28420429143, 0xae74e5cd81ead35d47cd4f3dac603f531a674652ea5b1b4706ecdaf14f2d65a49f47620d39835a5325d3161804614cde8b3198ea4923af1c3304508888482cc00339b776cad753973607af25d9c22b216b0de166f19e397d, 0xad23e6bad4f1b40808356156f77027d4cbc95ae9cb9b03c7b58c07ea664b6609c196b2d0a10b3135259310b3000ce66cdb8b656eea6180ac80481410d4b40f0865222fc509328202004187856156f6baee04fc23842f256b, 0x16ca6cb39b776e2d754cbc94e5cd81e658bd708e10ae75a4f69a3bb2adeb0a3b06a9e682a40403018a1e226ea09dfe46043a4c8005b26736eedc4d90240a086a5a078432912654b640308e10a32974785aebb36bc53d73, 0x32a518aa0de8b0f188a0ad328c217db1a11a57e48042000ce66cdb8b656ed962f5b5c11f088122000a291265a3297486a5a1e00f12ddd9b5e29eee49fa4e8ec1008380d1f711188084ea4662c85ac550c38de846f1c55842, 0x612108004d9b76ce6d95b80244352d4974cd6baee53907870427b760bb325270f02000a291265a329765aa5b968988104964e7359440da658bd4f6847347846ecdaf14f27c8323b10610900a569f0ea5219b119901d642d6, 0x428ff236bc62bc108005bb9b2ce6d901207896c86a5a1e0400145224cb4652ecb596925d314964cc369962f53827b708daebb36bc53d3973777027c9f47608041b760bb325274cd2ee108ff83a753210660a55acc20568a0, 0x9f8470854cbc95aeb9d3973607ab4d751f353cf6b180fd4c699d194ba96c6d32c5ea704d1dd9b5e29e5acb493e8ec4193292e98a4b2739aca2021052287018ffa407533dc660a54866c5642d661101caa0de03628046995, 0x3db8452ea5bb5d766d78a7a732d65a49f47620cffa40753656ca59213498b0c4960a6294dec481424f0003239655ceba9c156adec7093b75e4d4004d9b76ce6d95b80240a086a5a07843291265040400830f0ac2aded75dc, 0x5148932d194bb2d52dcb493eadeb090647608041daec23532ee539bb213f085e47376beb5d7303c29eb4d753da3e4e0d4f6303683f533a624b6608b326410a4b9354c441c3c618279118298a137a108003399b36cadd9c1, 0x156002ddbb32e8d20558c6810f20fe0ab000bb97d2fc580545879350016cadc5b564753afad4f3c782efd5afbb3259e481f03a74cb6c4101e231e40b300176660cc20ea7adc8053000ce66cdbbb6404886a5a1e00f086100, 0x4c5888ffa56729018740b3000ce6dddb2b71366eb2d71c56d6fad4fac2c8ea7155bc350994911c242756aa5d96b2d2d7dfa0da4f97ad7256e8ec9f84d0440301bc5e04622859a62794e540f81b63892d7e93562eb7c558e8, 0x6535396adf6a9f82c4ede1222460799e32055082993f1566f45e8d5166148a19351d1019da412480230bbc71c388267c1b119ef5c2100072ae51311350016c99cdb89b278efd5afbb25b62088c04e09afe825a0a1964bb97, 0x424ba19711c43f3e04949f94c00e52a5d4ca5868cd33150a8401800b656e26cb39b760487810d4b40f0831004b68ec100830515855b90ca4499693d194bb27e5a4b508575ab913eb5eb5c5caf51c57eada86d6477d709155, 0xb76ce66c8121060a11d83c4b64008310d4b43c0215a60897e585dff38c5df0e003b5cc0aeaae0c064710fd369f01dc4952293e9952ed19078002dc5b2b773659cdffc02ab4e330bbf36991ddd6ae43884332dac76b57c03d, 0xa76a8d5453ca7b4fa9fd40a274412199640d0282a0007361501c37c6501e05b9148ae0e000339b77365cda401506b5b90546f81e05bc4e156001202018f82a0002994e34a4210009b364ec8dc3b785dc68cef07a002dc5b2, 0xa6470509de408e852ee04fa72b4669c9f4029025a1b14862b15ba4e9d36164b83592c9828d0beb1e9e41a042b1d35cac293b1135055a3a070dc8a11076f8174409436b30282a1952e0c10b9c23082915b24213380d0002b2, 0x228c205032213c89d17ac87f9248aa62247307a4715a0680026cb39b656e2dd8120500f01ecd82ad48ac9d91b78419284db5176baecdafc2220c22610ae603aa61b7a9d722e1e1c4b573ee8a8314f5a47e020aeb53c6d20e, 0x1060f01e84401cb4669d93b23720095bc20c0a26c156b8696a912509b6a2ee7dd150727d00a409686c521e1c0416bb08dd9b5f5310a213bc9842b99b708e68eb4d75a9c29c7e54f1b40d1314ee92c97939835a3535944488, 0xae56bd6b8b91c57eadadb003ec8efae122aa07594d4ebed53f0589dbc2446b29181e678c812ee65122c242fb07050c3c1d30fb2584abb84c0490a0d1a7d66707f416024000f1dd92da09e31c414500e0004d9b76ce6d95b8, 0x5b0554585af27d7eafad4f6475395bd6107134d1daf58f80d0004d96736eed95b81060a00902007964ec8dbcb9170c8325a07b3602200e9a65592861c49d5855b8ac5a348a6da8b4866c6e7dd150727e5a2404020d2e25d6, 0x5aeb3848de12222c12da502342e6e181c95d2d25a902a843ce6acda9b693ae21e3028a2d219b1ba3428ae80ea546d94a81da35595302ee92c74cb686501e0d0ffa4072f34c462f51000d0005b26736ee6cd73c21846eb2d7, 0x347766d7d75a9f7d41c5b5a9cadeb08833fe901d4cd31982943f2d66114cc468de078ebc1e00021c491fbbfc43a0f00024958c0e0005b26736ee6cdb82ad58409083ae6c8efae1065353afb54fc1f846fd2d8bac4f8aadaf, 0x6733664bd693dac608ad3973620aa65e403ccb167050382244d1847bb95d6a7df50715395bd611068ed7a87e8f8ace998522ae999bb4c904c095900420016e19cdbbb65366b49ed6304569cb9b105532f201e658b3828091, 0xb5f456f201e658b3848a5b4a170e5a4b51b429e6acda9b69380a28b4866c6e8d0a4105740752a0404154ca9541d46a994c14c125a6b0355100f0214d34032208a308140c884f2275ad18c6d89042af76341f3028002d95bb, 0x41920c649232d60d18403c7f84904cbaf06a002dc5f5b6a06c5022720ac881e000b64450c8b091380d00029952b35a8d286040002dc339b776cab08121060a0ab034ad35d4f6d4fa9cc62fa9151056d41c539bb23f2a639b, 0x6a002dc5b2b76ce66cd75a9f7d44181499b5a4f6b1822a20aa65e4a72e6c0f32c59d86409091b87616c3ce31863d92d85007a7044b10c95c9968c828a4f356dadd9b5e29ea70da96b2d17a9a34775841ac974c408295247, 0x99a0f55bd610240a2b4d753db53ea7318bea454415b50714e6ecd4c7376bef201e658b3848a5b3821430cdc395d2d25a8da14e25ac290c4ca30ec3d27a323da7183592c98a72c974e3415381060fd4ce9892d265304a109a, 0x293341edf6234412e190c95c9968cb23a9d53cf185327e5dc09585b0f38eb0955bc35080e2d7160bd70923b56f259314e592e9c682a40402108de8bd72a2cc7414380c13c005bb0180de3a8420016c99cdbbb7136441814, 0xa840716b8b06524457ae0fc248ed5baee64c140a99d35925b4b94411666d8078631182f6febcd37a02c05800beb53f0831703a6c8280006736eed94d9b700d6b9e10c224f848cb5bf575ad7ace4b72d036df5abeb605c883, 0x5ae2c17ae0fc248ed5b96d2e51045983b1182f5cb9bd4ac108078009b2ce6dddb209e0d6b9e10c224f848cb5bf575ad7ace4b72d036df5abeb605c8830293341edf6234412e190c95c9968cb23a9d53cf185327f584aade1, 0x2e6e5e2e40d1188a4f7c6e0160026cb39b776c81ad7364753b08611ac37d6a780baca1419495522375ad7dfa03a07d9384f27c2465aace4b72d036d5f5b02e44181499a0f6fb11a20970c864ae4cb464f185327f786a101c, 0x2ab6bd6bace122bd6f091116096c8d0b9b86072574b496b50881104b0a5dc862650da78ec3cd5a4f46429ce327e13c05d6503a1400faed592c9d7324b5f863c078520f0756224974c40829524741805a2994280d020ffa3e, 0x16ed9c90a0400026ca650380026ca5d0280026c88301727e7d599b235f2c9d7ebdd7b67900fbe202c0028550f43c07800b656eedc4d9673584090830500526683d4760d6b9b23beb84194d4ebed53eafe11bf4b62eb13e, 0xbb278c36b90042002de585b0f38e8c81c97d2f6915eb64c58538c964d4085c9b7002c62e27c06080058004d9b7050820000b79616c3ce30397ad9806e0817f6419f27943044503b8ce08410800b646301d800b76ce520035, 0x5c80a041812173722e1a5a21802c0a500a320725f0202ee05a534a52c2058005bcb0b61e71d190392fb04df5a9ec8ea74bd3d6cc03ad225c8c0309169becca479dd903b83705d614e00d500d2d34405a51a950437c80b000, 0xa61520306e0016e0c40540012cade3296757648b4be96278c36b7a3801e8a0801734ef07b85381c004005b89b25f8298009b2510278009b25d410800b7981f040e2c12c8ea75f5a9e07597d415fb586ad60a15cb559d605, 0x6b02082ac466a271446000b7050c41000100100ad3e31020026cdb81d0200005bb1421f8004a49640855084f1269f2f98355412d80a5bcbd6ceaec86e3801b40e03b0aadcdac0400dc002ecd17a3078c36b7a0da0025ebbc]
private def c_0_2 : List Nat := [0x4d2004464c53801b40e08d0dc0ecac8e70aa0bdb9be638a0040007e11112c4140608056a1788d0012c810a6956f7ad7230096c0525dca454213c49a7cbe60d5008425416f309b3abb3584bb06e0f41f84406d8ea3dc40c06, 0xbe60853e016000b91805ebc0f8207160965e2b99833a64753afad4f03b5057e8485f7587052ee64cca6fb1021e756aece0dc2427705ad5c278155bdbc02d2da524b2028084704bb5429f09d04fbe69e849aa006a8063f042, 0x2ac94168cda9b642945a83ba373c070009b364c1d800c0f82071609c0ab900089102c0a0418121e040c1d95d4a9362c20555254ae9686d0f6f6678a759e0004005bb67239836800b76ce4be055000ce6dda0d076002524b2, 0xbe64ab028cd502c8f0386d11936d490d3260e90468009652913e06e502a2e8152e4f42300027ca634cd5006e00136a782920da00139274a461540003bb2370c0725a01c0026cb39b7602c41828b260f6c8cd801d6f2e45c3, 0x486278005f5becc8f02e07c28a786e937760268005f5becc8f02e079d38548f0dd26eec04c8001a33bd37269a176f93c4d29a2a084a8009652901dd91be6a053e4a5a04a013d05511b36068cefb809ba6588d0017d6fb4a4, 0x9642344a8a114b33adf893b82a00940cba0c1566c4da1a64c1493a45020040050bb7c9e05280012b7d6fb6055429f09d0e0132286dfd06500284006051c17d6fb13a542cbea0a7013536147cda9b6278d88fd1420019cdbb, 0x1a33bd30a6e9dc97d33d1616000010cceb837d6fb32365381f046059a76fc49a8025032e832810ab3626d0d3260a49d20ab0016ed9cace14e002d956611a00303e081c582591d4eac37d6a781dc157d994e055c8004074a4, 0x172a82588b90014ca92aa04b34985c80052ca62958b30017d6fb323c0b81c5cdc8234e6458000c0f82071609beb7d991e05160a849d0e01437bef80d9268eb450800c0f820716095c803850c981a29a6778a1000084528ab, 0xc0b7c06cdf5bec4d05832365381f04498182356df928196e9c6d0004f69f6830d50017bef95f04e02fa6c28701f36c540c10013659cdbb4868ed7a8a83622a0002965314a05f0009b22e45c8005357b459d272eaa8658532, 0xc0f8207160964753ab0df5a9f828508a7c0b7c06cdf62682c25f81c17330d4d300bd6cbea0e0b660ceaecab775aeb83a9eb1b49846a83540210a3f37d4f6702510da0001d6ec8d59453f8e00146fb2d4288d500029c48def, 0x56e0d500a701821085f2618fc36e8bbc41cd061049f379d1d43f0db00066ccd5281cc002f5e07c103899833abb3814f4a7b944e9ce008f19a1f5bec608661d50c5187f68746d8006723586b000b702d05a000bdf7c972091, 0x52ca62718e800181f040e2b7ea0065ba81cc00172091c0f8207160964753ab0df5a9f828508a7bdf816f80d9bec4d0584bf1b44905e0b4be40705ccc3534c02f5b2f15ccc19d5415fa1217daee65240879d5ac2427705ad5, 0x963461f001402a8265a418380145be8fe0e61f8440b5bfb09df102d344964a75298b640c6a8006736ed239030016c8de8fe00130e58517788700a49621ed060cd99a9c63d8002e4ac2824f9bce82022073be51ec00130a5f, 0x1b400000defbe4b9048e07c1038b04b23a9d586fad4f03b828508a7c0b7c06cdf62682c25f81c17330d4d32f15ccc19d5415fa1217daee65240879dd9c1b82d6ae12c26adc6d0b4178358920db1cd261308e84be3d8f48d5, 0x1b6002f7df25c824703e081c582591d4eac37d6a7e0a14229f02df01b37d89a0b097e0705ccc365f505770ae64cca4810f3ab58484ee0b1682f06b0da3e636d0b4363801ea629041ee368004748cc2f8818db00104234959, 0x1612fc0e4c31723544c07f1b436d30a5f1cc7021b088044861be8f60eb45dff02b27e354002e456f5868c3ff0564fc7b00098b28a585854f630c228e600029c48defc0b7c06cdf5bec4d0585f2534c8d94c981836fc940e6, 0x9609f485000a664126e51349ea42581060014ce98a8c20800143a859b836800607c1038b04b23a9d586fad4f03b828008a15c824453e1266184d978ae6755057e8485f65a6ad09dc177d96add9c0aadef7df0be43649a29a, 0xbeb7daf8134c0a36572300bd6b240eb23a9c6d2a7884660ceaecab714e2441aa011aa284584bf4f02e661d33a629c06d84217c9852f8daa122a0834d79984293c9c092a4365a814a2e7ac3ab7d1b60012ca55a52434004a2, 0x72659db814c29d4a88c000a2f46151118001366f7100b912965827d22a0026c900bda20c142540583714390000127c8a25400c0180057e93e4448a000222450888009b35e48a0009b35f0888000037bef929ac0f82071609, 0xbeb7d991e05c0e3815093a75a4b4005efbe57c010d3022b2fd2a52217c468005efbe4a6af80b900c0528bd184fa456811184f34c48c000214a6aecab7ac345c8c4b33d21d53ed0250129e4c2544c23a1ab1c06fa08826c36, 0xbed7c09a6051b37bef9323652cbea08ae1e7586a754fab58484e884660ce88c01c26a2cefa13eb782c2539180004f01613e0003714393c0017d6fb5f02698146cdef2344b499254b782c25f9350017bef95f017d48899000, 0xb2050e665d9c1b700e0051a2693623840203008a30e5052d40150000520aafe8290016e0728e500056473be528c0026c901202002ddb3947050c005bc16129ca1000beb7d991e05c0ea046692a74e4d400607c1038b04df5, 0xc0f8207160965f5056481d647538da2eeac37d6a7d5a15d7db092ca660ce800e055c97ad805efbe17c86c93453436c8c4f994733281935285640802b8279262792611d097ee6b5627c950154a29609ec1090626407015000, 0x7ac2263542f2b809c4415968a544002bd41454000339b76918a7800a394694d14e0014768fa9a2940001dd919df29ef9df450236e665c09e132d37101b8f38289a9127c002fadf6c0aa6c6c93426a404004a5a06a046d800, 0x77646de5929df8496532f15d50591d4e03b7d6a7afd11abecb4ac9368bbab0d5a13b57b0288467525ca8cc59445d94e51ca3e541ee0948e0571dc41b0fc54400497c12c8ea701d6617655bd61b8070028ccb4dc725b980d, 0x592ce95bd6198b28a4b29c4c67268e51f29e540a915928239e17b961028804487e91857013bb468e03406800abcca4a93967703dcae3cb8c8250a90000f41f84441b10457212952000b9000e07c1038b0482a01c4f900835, 0x2b0000ac8e728e208ae3e42ae00073ae456f584a394f2a00de05881112519a802b28e002dd83706e00073ae456f584a79508f102c06081112519a802b28e002dc0ee112002dc081102001591471020017220106b6f2a755e, 0x500034e01572b102c408892b45763202768a1f84442601a000ad2b7ac20ac4a162940d407bc037961f8ae8005c8adc06037806568002e42a053d5bd611045723202b128560ad346796030ac0000fc2221295a000204b1459, 0xa9c6d197d41294538a795001b228068000025297214e2a053f03e081c58241500e27c8041a83bb236f2c94ef65e2baa0b23a9c076fad4f5fa2357dac9368bb993561ab58484edf6abcca70288467576706ab750233495151, 0x125768d8fd9b02cc5f27001200143cda9b6278d88fd1fa000ac4d850f36a6da832ba0014c151c2aa50ac000531850a88005360240551e4e02fa6c2879b4278d88fd01200172001c0f820716090540389f20106ab240eb23, 0x10461dc436b0b85800015e32f02e890822b85821f15e0016e0c915e0009b806a9423d39c06800c28a7806d2901a002d918301a00000e07c1038b0482a01c4f81dd9159207591d4e3682865fa789decbea0ae401aa6d30901, 0x1326130a6e242310a514e29e5424500da4e578b04de50736a880c501200149a929bf445419600009c0a514e29e0d6ecd09b8f37e6f06a3b8578b052a2d54a0d105c6d6578003886ce208b50002c0d9c2e38d6d6530b0000, 0x97e9e259d17a314c4210753d6695b037d2825780000e1a326015000c0f8207160965e2baa0b23a9c076fad4f5fa2357dac9368bb994df61e7586ad61213b814422ca660ce800ae456e0a81d80e9df6449f0354022865fa78, 0x1d6002dc0ea1d4002ad8ea1d4000748ea1d74047500057a810b6800b76298530000037bef929a5c8c02f5e07c1038b04b2f15d50591d4e03b7d6a7afd11abed649b45dcca6fb0f3c0a211653306757655b89106a8046a8a1, 0x944eece987a88c5b4004d9b705ec7500094f3cae6ca3a06d59775f66605b4534837503a87dd02993254e9a732ec9366b35ba2876827388bfa12853000b768f4b6800b2050efb47514cf71d416d1d5056078eb1d6002dc16f, 0x6475380ed4f5fa2357dac9368bb9933291e640aaf084594cc19d5d956e050af11894f3ca81ca3b2050d5c0eb0227f8531452525da4ec950a23edbbba80fa044005b82524a40033abb3008200ea2da70028c466b6514a2800, 0x220025700722201c000010120aaf84984c2d5936a6fbdf7c94d2e4022018488d54e12ba5a4b50089e2e10a8a2841808800002024155f0bdf7ca4c26d4c2369ab26f53581f040e2c137d6fb134c0a36572300bd6cbc57541, 0x6a80450c7e97e9853c0c11723ac005911220eef9df020229800009002b90150110b096ae1891200044004d9bdd7c54d4b19464548525bb901602c000002024155efbe57c24c2611d09b5ab0da0222e40e00702857a5382c, 0x56f5863215c04f080ad08168a1f84442610200191b29c0f8206b93326a35c002e456e0301bc78222002de141381314a90fd000cbea09011fb3614c151c2a9c07d8005c981f040e2c1229841b2fa837ad805efbe17c880df3, 0xc137d6fb32fa8358591d4ea9f5696481d368bb9720010222987583bb256f01aa010123447d94a29c53ca848a25455f028cd503849650ae5fa2357d969abc35e7e2801022509abdc1124b14540b74a57069bfa9b624040800, 0x19a4a87e8819b09d044e154e020400274c28224002e400381f040e2c12044532c903ac8ea71b41d60eec9035402024688fb294538a7950222cbea0c8a50220efad4fc0a2119833abb220544ccb396169b988100181f040e2, 0x93f7cc80a8119a4a8a50899b01b6e3cdb52434c983a40120013a089c2aa50448005c800703e081c5824088a659207591d4e3683ac1dd9201234597d41beb53d7e88d5dc2b993561ab57db028354023eca514e29e54245281, 0x12000303e081c58244089029d27c9e0810000501d80e99d64541ca70da045408900017d6fb605294a6c6c9342793f8a128102220400506a08a0008800c0eb27040e203b82591d4e3697d6fb001c0ab900481114c3ac68881, 0x9d139d3a8fb0016fc08a80202a06f814a29d346690894df36075800c0f820716095c8204480eb0b129c089015037c0a54d127c22537cd8102000070584b570c2c00057c29acbcf21d63ac00590b309307580022927e790a6, 0x675767040820f01f5e137d74e524b187524aeb5f489712e000d2b23a9d84aec915a0c74dbb863bfa1c5b01592ed0ce4a82522a002ec86507eddc8a8009ff3fa8ba7d1fa00266cf805534a77a614dc528a75c79a203684a94, 0x425dbb833004001720a7a9c2465a1c0abcceaecab7ac222db0071bfa09819c331103f89283e7f724494833000ce4ff9290016ec1f03e000adeb082b2c6d1892800c1056473c3323057045bc2116000a49627ca46000329, 0x2024408910b181d64e081c407704b23a9c6d050cbf14ecbc57541beb53d7e88d5f6bb994df61e7586ad61213b814422ca660ceaec8eb99b2b47ddefbe17c86a81c1b24d14d25fa674c4d28fd0292d25a9c00a245682a79, 0x5012606d5efbe17c8458970000aa68cef4dc368005055c820448858c0f82071609beb7d991b29c0b4184b8cb250406f814a29d33941cda52434c983a412e0024c033bdf7c2f908b12e0012fa611b422c0002a9a40cc002e4, 0x400303b3ac10b240f8e2660024000010120084080200025c40811502204002e41022442c607c1038b04df5bed8164c08b99c0aa77a614dc4846214a29d71cb04daa2031440800bdf7c2f908b1160017208112216282897, 0x13650f8eb001364e30da000a042b60412f77035e10ae75a4f10c50ac002f9a816d015b02097bb81af08573ad2788628d70007b69cb9bbb2190ea38918a0019cdbbc2225c0060700435c04e090ac002d905601200001009, 0x2420015eda5b58484d5dde616bdd7c212428cb49080057a06924da5242c2d542b9576ae96e53957967eaeada5a8b180f8e2594484002bd0356954d2cc5eec117b2dc428c917c2b133b6769c8620d6da4908006736ec49115, 0xb5a610bd3582600014d51c53627e5a4aec0d7fe695c0bd63687581c1733d83011c008010005bb67218030000bff81825ccb9a293d28d14a22470960009b36ed9c91c238002dddd809612c005b9b4ca02d62f724375cc82f8, 0x9b02cc5f27026a003035ff50e03e6d921258002ddb39c2e4840029aa38a6c4fcb450128c41811502484960044de4c002000bff807015b9b4c4c29cb301c5756d69aabbe4c0005ffc0380afce04c0e3899d33010c1442d2c9, 0x124002f7df0be435ef5a810ad7ff030da1d6456dfcfe0080504d800534a027cd1cbff8180203544a7409a89b4c2346778040013659cdbb13626c0029b26b46e8f10f26a003035ff3a08941a90f21e0019cdbb21e43c0012c, 0x5895279132b9a070831060016e2d90a414800191b29beb81f040cb250a01d413e0000a041a5a4a770c780910589509a800bd77ff030da1d624849000be781aff89222b416832801240019cdbb1242480028250341a81892, 0xa657f416952000df5b00c228a002dc0c218400010904160070a1000b782c25f8b00017c2f7df226b2607425f11781f0432f15cc02f5d902862455c02c4a841a790908ec4b6e681449a4ca89d12038a3a8b890000085ab091, 0x6382357ee0815cc3cec8505dab7d94df62057697e561ab43cf0909dc16cc19d5d92a455efe8178e8858ad436830308ae0002ca5927195a0001982eb886b6208ab800c0f82071609beb53eb0b23a9ccbea0d5ac24adc1782e, 0x15d50479defc0b7c06cdf22664b4a281c9862e64c0e892b53aa78ac23ac7046afd61e765428505bf7697e561ab4cc052300bd613e8b9522ae572fea093e605e3947624a1f80b800c0e00804e0965f50591d4ebeb53c5611d, 0x6a05a9f501504a17c2946f02e0000e4c36ac5685e15c1ed0d843887000af4ae15c000ac8d815c0011d20c15a2b40000e4c3b4d826fab00bd71da0807e1783d9d70982ae00303b3abb369801009c12c8efae0b6537db0432f, 0x61e766f7df250a14176adf6537d8815da5f9586ad0f32678484ee0b660ceaec8a4c0b7c06c93556ea6a4c0901d129e62942384144bc12d1600705ccc328a05c3a87334f462fe8310cc55c7c1f310e261e2bae290588c9924, 0x1584758e08d65f5057e850c102ba885130cc1980009e36320033000b4d81c01009c137bef93236524cf02df01b24d54d24d92a4fa4c0174c205c0035649b256d360700402704b2fa82c8ea75f5a9e2b08eb1c11abf7040ae, 0x12000130cd85305470aa700cc002d360700402704b23a9d7d6a78ac23ac7046b2fa82bf4285efbe4ca499e05be03649ab005357ac0bcc927d26130b5612019928cb01cca4299d3003805c005a6c0e00804e0964753afad4f, 0x160000f6d39737764458d19de98537059394528a71609bd71e6d0693b6e0c5300026b69af7df25357c303e0500436404e09646ca4998174bf2605310127d6f2f9811120a4543cf302e000334cfb0f6165025f9b054459a70, 0xa26a15488b01f0a067d8623a4e1c580001f829a4c5397377726d06950ea48edd1050aa44580f85033ec311d270e404001edbb37707b4fb0c4749c30f80007b69cb9bbb2190ea3861ec000f6d39737765412809f6190ea386, 0xa72e6c32281be0528a70899b0344724ef1540029cb9b1f829a4c10116136ee3dc40d878ae2a9a50a2a94992018b3d679a8014c000550f89e93cd408aa0014e6ee0623a4e287c0002023f053498a72e6eee06950ea48eddc7, 0x18a9c08f52c1600030a52953c314002964e53ec5800014c2a808df33db4e5cddd9bb81b0f10900c4748330660017cc08866536e254138a9a0a693251ba3d360ac0660007b69cb9bbb2a04321d4154a6c361e27122a8001d4, 0x3db4e5cddd997f4c03a1ea542e387c00005020d2d253b863c26c0300600025a10a1cc052985181542a8004ed9d49945500014d4e5cdddc1557cc53866be02c26c0d19de9b82c9ca9dc97e7da800c4749bf866000046f98b0, 0x12f842b9d69aea7b58c06694e29aa78f90717659d2b79f12b47e0ba236e60959294ad3f8210141fc2f467bc87a47c4808009b23f07e00092f2d6588fc4bb4153e944a2ea8132cbf1f80024bcb59629753ccfe2889f47e000, 0x1366ca15e0000d6f58eb44b180ad000a534b12a27094e55c004e39ca9c4a40005c98104be10ae75a6ba9ed63019a53cc992a50926a709ae434a2000c097659d097a0a404671420017bef929ac094e5cddf00d8b91805eb, 0x4e20d6f80a699b7c87429a3c41b2f5d4f1f20e15b8b9a309c00a509151662cb15eb241089f8fe1522f4b188239b0184004067e08e3022144d0e8b20002c10b013963001812ecb3aa7225dc4b8a256339cc1600016ec548a9, 0x2d4002d91912d4002d92d62ca00302097c215ceb4d753dac60532e40cd336f82616ad7c92fd397361b0f10f80394cc731484ae55cb216400025f0254cbc97659d610ae75d69cb9b03d585725693dac60334a7600804ad16b, 0x2b2fccb800012f842b9d75c094e5c7d693dae6ea601ebc97659d04f2dcc8017443884280b780012f842b9d693db5d7025d96754e6ee38f05b10e210a02dc00277deb2cb808b560190a45c58b082da000b2e022d580584117, 0xbc97659d1442c8404670ca2cb8096396a2db806a92ee6368508bb1c1625c256b090f04fc4743f11c00302097c215ceb48f80394ce8c4a7aeb532f2539736078d18385c97659d38f0e930c9f96f1bee70170b424910dde88e, 0x880098b8000a72e6c0f5e4bb80e41d3260720026c90720e00264c9528859000497998934a2000c0825f08573ad23e6bad4f3dac60532e40cd336f82616ad7c92fd397361b0f10f80394cc7311b5354605cca76000e2a601e, 0xaea0e15bdd96754e5cdcf895a4fcb838f2de1d02f27b71532c2907c7304a4920427383f8600cf790f48f88520001f43e1650f80004be10ae75d6a7e04ad23e4f6d397375300f5d967441c3c16007314058b080362810a322, 0xbb2ce87c01c173462998141cc46c474d02c9700290354029c0ad5092d62a2cc5962bd6489f8422e03f9c796f1521d0b187c730491ce0df2ca270914435da11823000c0825f08573ad23e00e5180294ce53ae46017acf6b18, 0xc093424bccc5c928a582814f72924c0a6be03a14d25f20d29c234c5968a4126814a2144e7f8a80a40017260412f842b9d69aea7b58c06694e29a66df04c2d5af90e84bea68f15397361b1805eba9e3e41c54c03d7915bd61, 0xfae602787c5405825f85d038e3a8bcc32e04fc2e800948b91805eb92f332538460fb2c027dc05194428989e36223854800672acc4700012f842b9d75a9f812b48f9bb2ce87093b544e703e8009df7c84be10ae67b58c575, 0x1d0a692f85d1220b12a1069e401ae68141534600e522180a8429000a414852c8c00013303ecb009f7014651315200277df29492612f964c0977035897c215ccf6b183c2a687cc97aeb53c2911bad7766f5cd05c929c230a9, 0x4f72924c02114d7c07429a4be41a53cc59692fc5b0140385967fcb30f40d50089608414800097c215ccf6b18aeb812684ef5c8148334b20429f029000c083e64b897c215cebad4f0a446e77df23dac62662e4949260535f0, 0xbb53aa08a95dc4f4010300016c9600a90016c87885d0016caed85200134277c97998b9302097c215cc18052bdf2ca520214f80c0002e499925e77e0412f842b98303dac62badd9674c02f5cd06acadef905217528a58281, 0x12f842b9d691f35d4f6b1814cb90334cdbe0985ab5f24bea685554f23729c3e84f5409e65fcc992a5080e28c17335d3810d108002f82616ad7bef925f5352c0550e606008537cbf9ba071485330ba000186050a421191b2f, 0x5429ec9950303842a8c05d0017c09a817c096984be10ae75a6ba9ed63019a4c261bdf7c87425f14d3701809120d3cae6d134a2a3a580300017c130defbe497c4be10ae75a7025d96741745d2519ba9bc180461080c000604, 0x519324182799462a400030be04d40be04b4c25f08573ad35d4f6b180cd26130defbe43a12f8a6a9e3e6ecb3a1220b0830064a80502e91b1742a427d17518070600060017bef929a5421f4995180382a4005efbe4a6a514b0, 0x49f32e6b2571fa43651cb14f29f42782a00093e6b2574b77092cca7a5b4a92a10d001812ecb3a12f418958ce4eb4b6952541e22e88db981fa0025acb10289b07ecbf0383c4005a60b00865f81ca674c4548df0017bef929a, 0x3932e6b0b9a309cd2ccd5a54435061039f0326418452de5ac838783ae0d0b045204a0e47ec2c072002dda421fa0026c92308a00265356c0825f08573ad35d4f6b1814cb90334cda9e3e4152644da9bc22ccf1876164ea5b, 0x7c3f87c000bdf7c94d04f1532c41c8302094c00e03900013ef85a60b12613088b94f6f2b0b00bdf7c94d5eb96205c18251c0825ea624dbb94e6ec86bc217924ab9b6755cc0f0baad35d4f69e208c3e6a7b181f09bc1511b, 0x1841fe34bc475a030a49621fa4921810e04e23dbbba7750a083f800492fb4870009b24387e800960b90488a76477d705dd956f584440222b28607c5174f13fa7f8fd5040fdbb8f80013fa7f8651fa0015b9257fc35a4994f, 0x64753afad4fa82bf4242fbac382977329bec40879d5ac242756add9c0aade581c00fe59c4c3c475a524b10bc2a451a083600181fc00609647539720a79607004880e97e0eec95f5c178499833abb2adeb08f886c57083878, 0x7c0f8002497e02f8002e41220eec92b706e031dd0f80100293804d16a2f9b839368653077d28010001722b702a0fa020f8001364610c2000af4fc0c2000af50788f000b904880e97e0eec90a7c0f8207160965e2b99833a, 0xc0a366fb1345341fcf480e97e29d978aea82bf4242fb5dcca4810f3ab58484ee0b5ab7660808f1783080c0083801ea5a3bb1d4ece0140e1440200056156eb904883bb240881b80e86c261a10082925881f008000ade130be, 0x15d5057e8485f65a57755abb38344ee0b01050473c364682608c03e052d2417075bfaeba5882d1ac5da26008000fd1fa85107c0017209115981d9d6081c4cc00f8d50776495b83701982591d4e03b586fad4fc1400450a9b, 0x65f5057732915c40aad61213b82d5b80c044020298542cf0da349413be30a068080015855bae41222b303b3ac103899801f1aa0eec902206f82591d4e03b7d6a7e0a0022854de051b37d89a29a0fe7a4074bf14f84b09b2f, 0x1fc7003f44c1eed482f8247f6fc50f2199da030004bf6530d8e007a98aeedcc8f729258a34be917803000607c1038b04b23a9cce99801f03a2b2b0df5a9f828008a11aaa6f028d9bec4d14d07f3d2b904880e97e0eec90a7, 0x3a2b2b0df5a9f828008a11aaa6f028d9bec4d14d07f3d2b904880e97e0eec90a765e2baa0afd090bed7732665240879d5abb38370909dc16b555b80c46859c4c36005e0b80c075bfb041d75187c00b46b0fd248054a84b4, 0xbec4d14d07f3d2b904880e97e0eec90a765e2baa0afd090bed7755abb38370909dc16b5709ab701850473c366fa460b389805e0b80c07576d7f5d74b1a30054168d62ecd062607e01800004607c1038b04b23a9cce99801f, 0xc103899801f1aa03b04b23a9d586fad4f03b828008a15c824597d415dc2bafb3291e756aece0556e59c4c36005e0603ad187c0054a80fe04400004607c1038b04b23a9cce99801f03a2b2b0df5a9f828008a11aaa6f028d9, 0x5341fcf4808018220ac82204806009801000c8ea71e9c241d439dfd05a0a409c7302600172091c24d187f1492c4fa6399242a14613c4fe9fe0b41f82d000925f782d000ceaecb7d6c07005a3bb292589f48240002b303b3a, 0x661824468756477d597b29bed504572fc1e669cbc36001000303e081c5826fadf6158ce99801f0024d3028d9536b9048b23a9d586a781dc142846a80e97e0eec90a7c2584d978aea82bf4242fb2d2bb9933291e756b05ad5, 0x73042c7d0e980c074003390300600055b91afcc85818001812ecb3aa7225e519193404b89380c1a0329d3013000464d016558e5a8b69171e4bb993105638504881086bb0687500c000a8703802002ceb045da23a026ecb1c, 0xa629c11a5097ec2a08cd133403409392e74c074002e46017ae53897c215cebad4fc095a47cdd96754e5cdab7ac22e88d81d7302002001f772505f182369e0d82644670a7380e800b718880f8006736e00e81d000af6adca7, 0x2445ac11000be18104be10ae75a6ba9ed6302997206699b7bef90e8534c0253d4f1f3532f2539736078d1dd9675584651012ae0d500a712b535cb5922138c9976b3506954984117430b200ecb14f213d5113b5212fd3c0b9, 0x717659d5618fc092303d41d62bc8bb080480026cdbb146090004efbdf7c94d2e4c0825f08573ad35d4f6b180cd29eecb3a154074115052023380e8005c8c02f5897c215cebae04a994e5cd81ebb2ceaf256106a8063e95a, 0x12e329724ef6017adab610ae75a4f6b18aeb53f020f9a994e5cd81e0717659d5e4ac20d500c7e048568b583424427110b085da45cadbd480c2282043a39a6f1ba44606c090002e46017ac4be10ae75a4f6e04a994e5cd81e, 0x3da7885c181a9ede43e80c0100002c5bc9309854d4a35209f665a6f29095cabcb594eadeb0e0412f532ee539bb21aed5610bc8e6d9d56bae607ab4d753da788238f9a9ede40987d1702203f1650300741202702600268271, 0x1f353c8d8080000e5480df5436982c4bf03930ef7df21737c24c2611d022e53dbc56f5858029abd728e5aa7d02932e7f26f06a8053815a085424545130118104bd4c0277729cdd90d7842f2022736ceab996558e07ab4d75, 0xb71364c00170016125c49c4c204c005a6be17bede0589309846f8081cc020000dfbe16982c4984c37bef929a072022588174a38104bdd96742e82326f05532d3d8080000e6d305801005f02097bb38419d5731755a6ba87d, 0x1702205a9658bc060680231141e5bc84d092d340c00012f842b9d75c095329cb9b03d7659d5e45c9586c81431daae0b5c7624406000097c097659d0e1b4d532c82b8286c02f587d1cb0080b853030ef40b800b715900c000, 0x61e3ccd3978820d805e04d17ce4cef008000022f813c1233cae6defbe4a68034b115213d4851399a3a2872544c24195093294642809900b20ae0a1da656f585805ebc0825eee539bb21af0833aad75ceb4d753da7898c017, 0xb202455c13c20001a794cd94604e58914b9a3a13090a1520527c50e20c13d2a2a14faa40994cba04071379484ae55c0c607004ceb040acbb447404dd9638cc30488d0eac8efab2f65353afb54fc17504571333d6bf57e102, 0x49e43409a6f4fb35e8ba7503948009800be0985ab5efbe497d4d4a3962429278134fa13e8baa00384c80c0006ad32e8126f29135d2ba712ae04c005f0278246f7df253401a51df40113352f8060016995bdefbe4a6af8008, 0x15976804dd98eecc30488d0eac8efab2f65353afb54fc17504571eb5fabf1878f331e6fdbe84ebfa18c12024001764cc0686ce090004e3a549540e8000317c130defbe43a12fa9a0274600e11aa44175508c0026001ab10a, 0xbdf7caf5cf299a452e6a5f1d09840a4f8a1d451ab25403004e665034de436514b093a174109320394cc0ea739ac0930209702f4e6ece1016ce6d9d56bae65946908816b5a62f07a0462284b04d69a12809800c0e0099d608, 0x2604c005bc9a132a67a6fb15626c2cc549f3592ba59a5b4a9380130017c2f789127801809df4be733278a81b9b28a8151402f36130a6f6ad32d278060009c93a52ba509500b80000c244805f02796415c143b4cadeb0b00, 0xa08061725ffc0c12c9609003000282017be1698030a70b02424c08b030002f7df2be035c4d811124b905381750024143a859e605c0009b124b9003011bdf7c2f90d753528c098c116736143a859ea0c00b80053528d2fa61, 0x9b6a1c148000316280bdefbe4a6af80235c80185385893097d30813011328618aa49f614124b14f213e5e27d03932c5ca6f4e135ca42714af4a40980093170937cd74b29c4ab8240017aeffe061b43ac8a8230017bef95f0, 0xbeacbea754fa822b97ec820a00a8005efbe405c2c4984bf6f14d5f04c22ab02097bb2ce85d0461080b8004980549bf03802996ce804dd9661824288656477d41fd4ea9f82ce13770540000bc98bdf7c94d0fc1e20b4004f8, 0xbff807015b9bf2a6b03e051b23887008665ab26d6af842482d083e005e00009d9557d6f28301802f7bef929abe17aed33000b12612fa610113285524f05a0aa6ba594e34a69620c2060bb03802c102b08e80963982446b23, 0x13f8182584494e97d30dc815406000017bdf7c94d5f0bd6062c5013053656832beb780a9725b9bff818220da1d647045a5f1d0986848c3154182c2a5b1720725fcbc0429e417e04bab4d8180130013659cdbb0ee0c0002e4, 0x6c0941332004a00256ae46017ac4be10ae75d6a7e04ad23e41c5d9674adc5d11b7304ac94a569fc109a50bd19ef21e91f106c001802012b40a8005b82d0060000170260617200694e1600980002740c0bdefbe4a6af85ff]
private def c_0_3 : List Nat := [0x6755ceb4d751f353c5d11b04b4146712b73009400601c0425c65610ae75d6a7e04ad23e6a653973607aecb3abb97bef906bac20629ada81d77c00bae400c1624c2614bf6f14d0aa94ec0009deb17446dcc1294ad180ad029, 0xa9f82c4ed4115c4cce1153ab4c3ce8b770c2042fe8268671804412924afec0c000c0e0099d009bb2cc3048510cac8efa83fa9d53f059c26ee0d8002e400c162b081794e0a816df0930986f7df24bf6f14d0aac0825eece10, 0xc2042fe8268662207f12502b1bc08000be005d720060b126130defbe497ede29a15529d805610277af008181d780ad202a95a0b412e07c0a0086c8361c4ce8565da23b4167f330c13765653050a2c8efae1265e5e194d4e, 0x12e33895b9802a001720060b00b40bcad0317c24c261bdf7c92fdbc5342a95bd6102781f028021b20d99d608158292ed11d0134167f5d962ab298e330c12050468516477d597d4ea9f82ea08ae3855697eafc61e5e0e8b77, 0xbe005d720060b126130defbe497ede29a15402253b00bd60a416810c0825ea602ea73766d56104dee6d9d2e003c2eab4d753da3e6a791b02b4166582549e04000604bb2ce84bd1113c6c4474817305a865025001812ecb3a, 0x280965f81ca2eadd80201bd60d65d04296206302097a9808aee5390d76ab085e42cb82163b9b5c02e0c081ead35d4f69e20fb53dbc80c01800010916542094004980484364aa6f9ae9652a9570480028a51115005400018, 0x4e135c061484e295e9480c000b90030170b129c0820106b7bef94984bec02f580cc0e00b040ac23a0258e60911ac8efab2fa9d53ea08ae5fb1f42800c0017bd72006be4a680bdbc0b129e4c25f0117c1308aa020054124b5, 0x352d800c00002b708080005c805ef7df200c1624c25f0117c130ca7b78a685501002a93c124b196a05012cbf03945d3e80c9969bc060005c80180b85894e042f7df2b792612f808be09854d0aa02a0925a81404b2fc0e0b9, 0xa9e46c12000c0e0080c33a012c8efadd966153aa7e0b0a21d4e11eb6fa060005b8030060002bd49356c0c043b3cb68715b5b4ac2d66018000af40d25cae438d6baaf1c56d5585a510cc2e9c8750a2cb6b15a25f08496517a, 0xa822b8e12fc1e65e0c79456b61c431dfd04a00302097a994e6ecdaac21791cdb3a5c00785d569aea7b6418f9a9e5acb50342362706f30866ae701e218248fcc128004f608699818c0825eecdaac20ce9700baad35d43e8f9, 0x10e0b40029ac0825ea65dca7376435daac21791cdb3a5c007ab4d753da78a418f9a9e5acb716a0682703c3088800f0130009309b01282500009703802675820565da23a026ecb1c661824468516477d597b29a9d7daa7e0b, 0x4c332e6b2731729669520c2075842282409e096998c91d181f02802002ceb040a4bb447404b1cbb2c559a330c1223428b23beacbd94d4ebed53f05d4115c4cce155a5fabf0810f30a05e0c7aed28ad6ca90637fd7f45a031, 0x213fc0a0070382e6f826160158409deb99735939a59a548308184519209027825a6609b03e0500436416809c137d496df62680900000cbdf7c94d2e400d6f00b85894f2612f808947331378109fe0500381cbd604d805f0, 0xbb94e6ec86b660ce9c4b8a10a098005efbe4a6af82a109e09702097bb94e435e100e409ab98250015a6ba9e23d4e3c13000c0f814010d9013826fa92dbec4d012800bdf7c80629a5c801ade0170b129e4c25f01128e6626f, 0x2801e56a61027826b5d73ad35d4f69e20a553ea7318c095308dddca73764359b5736cea408ba27ee60131070f02ddc544e07409800604a72e6eee5efbe41ac0629a9fe0500381ca6604cb7b8f4f617a828260f80980029a, 0x1b200597ba8c117688eb1ca822b8642ca11abf57e10261e3cdd71b22f02d05e2ed78b040c999a3e705c00800b64b601680002f7c172006b7816253defbe52612f80853403251ccc4de0401482449f4444f300bd66c4474ff, 0x6b6060003df7c282412800bdf7c80bae400c1624c25f0100326626fb797c13082449f3552bce494ea6a518100534444f300bd66c4474dc9fe0500381c1732b47408b0274cc128266477d708329a9d7daa789705a4cf03802, 0x200a41224fa22279805eb36223930cd54af3fc0a0070382e409b23beb84194d4ebed83ea7e0b12ecc01693338581c010d9030cbdd433ac102b2ed11d09f504570c60a2c71650f311abf0bc1450e2066fe82518f414c7863, 0xaea7b4f1052a9f5398c604a9846eecde436acea408ba2d41f4278de7382d06b13823e680893088b406c50019158c262ec2215a52d768010016ed2281900005d720060b1262f7df24be020064cc0029b2f85bc94ea6a51a6f, 0xbb2ce84b96a0682d84e1226101f584b225da8ac1e109aa45021ec1d104040000175c80182c498bdf7c92f80801933137a9a9477c130ca7b78c02f58100533fc0a0070382e41224fa233544f1b14af39000a6c031826b9d69, 0x5c007870d69aea2587cd4f2d66e408105036c7058834bcabb8b28cc0f4550a0bb977a1500400012f812a65e4bb2cea9cb9b03d842d52e0aea5aeb48f93da041943261624898416522e04000318a9f812a65e4a72e6c0f047, 0xa827ad7eb7d62e6fc0080002eb90030589317bef925f0100326626f026006515f04c33154d4a394f2d00a4ffb7839810cbf0382e53801d4e735a8c2b76012e6f58354021080ad610552c302097a994e6ecdaac21791cdb3a, 0x5342aa62cb49460512d4ff94e08c0300002f7bef929abe17ad5bae460001ade05893129d2fa6101928c00cb098b2d0730140433fe5ccbf06a8040e042a30023038026742b08e809bb2c719860911a1d591df565f53aa7e0b, 0x4034a4124020004b29480853e0060017aef7df0be405c00da6b737fc4fe060961106d0eb1163a00325b94e08c1491ca121805c81c97e0855084f5400bf025d5a6c0c000800be005c008444c37bef925fbff8182589f, 0x94b2980a11c1654380e060a3200f025d5a6c0c001800bfe36af5808c0c3ac4fdc301896ae40121060a000d009f00508e0079692d68481c0c149e9252d542a6692807000ce6dd80c018002d0a5049d43e892433b08aa1480c, 0x6520120513e80a0071e09501652ba5a5586e3842d8942c2356744a45ec86d9e29d43dcd64dc01c000030036f262ca54b5298860b2a32070038000037aed35b9bfe27f030da1d602014083b9170d2d00c00e08e7d4f2, 0x5923887fdb56477d4aad4ea9f784572fd8fa14004000b76ce6d95b8036c72915aec23532ee539bb3842f239bb5f5ce3eb2103c38458d69aea488193091f353d6b2c73228c49d8d8aa4c6d773af1dc3b1e34012cc59e97008, 0xd7200714e24662d850032912d00b0284328c81c0405dec3812a000a291270a5b4ae5f4bd06b584152016017acb0a712152580426f15800b02097a9808ad561042884f042e02db5a4f68080016e2d901b638022eb2d7, 0xdeb82b4d753d479dc90100013d679a8828898a4b4d64ec030000f451b3cc058004d299e6780800000d720019480a00900714e24662a5a0164300a519a00072910204e05de95d2d9aa02251c9752a9be8ed1e50ca666b007, 0x92c9793b5259c89c30a010c0e00809809c1204c00605504a06830a51c17d6fb13a4fd4c93d2a002736146a8f9e604c0028250341afadf6c0f820716054ed49538614a523749ba9d76204c0029d5418104bddca736ab08072, 0xc0a00870009c12c8c4d32927201c0000100e20c034b2042a8427a7a0100580880b9b000d7209196c051504bd03946262d61054698060139985114401501800011ae4a2144c540150009e8040110173615051854269931113, 0x23d85696010c0f814010e01ba02704b236524e49b3b002000150e1418a04303e0500438004e096462699493901800001ae4ac20040388300d2c80b011042a844882a09f2f53d2a003802005cd80189de93270c2831408607, 0x4b6244785846ac950b602ca574b5293a2522f6436cf14ea1ee6b26e0020000380100c0592d85b00c0000802154213c038035c800453a5b00d29008a7a01002e6c0060000855084f006b92b08010500180b4a40220a806270, 0xbb2cc3048510b4c8efad4ea9f82ce11cb6e60400000700c00653df35037d06d8d1b813be65a6e01c0000380694e5294d8d7a3c020000011060381e84400e00001d9100c0000083b006000008035c801c034b205020c095c8, 0xb5aa98c8199026e6eee5d90c41a5b28120016e2f381300001c0300194f7cd40c9f9b01b541cdb52537a89a919be04302097bb984033812ae60480000700ca4a53df35035a47b1db0240000300794f7d06dca6c0e0099d009, 0x2b02245801400001c0414e5305454de15a369c074498b7e044020560240000300793f29ef98080242240400000c0040380e94f7cd40d02be836e5349f9b004836da6bf36e6ffe0650736d494cba26a466f930b58bdeebaf8, 0xb9302097c215ceb4d753da1998c0150016fd400149ff2cae80140016fe8327a4f81ba9728b028000008d14c33bc0900000e0200900d294a60a8a9bc2b4793829a1d13fe7f4985040340000100e0524c0d101b3bc06800, 0x80000380d0253614d80f2bb46d42a9a50f2602b0159e781f028021b202704df527d7d89a01400001c0694a0252626c00f01e0000394a5374794d00850ea1407cdb0284b02b4f302b81f028021b202704df527d7d89a00f, 0xc0f814010d3c102b08e80963982446b23beacbd94d4ea9f5045712f5fa14244a801964a1d28160000126dcdab8e0500000429c03c092839b744d4901200136a882920240000380f01a0214d812931360aed1b0284b0025bf, 0xb7e04540817b4d6e6ffe06031812eaddcbb218ad6d3632066433b6502c002ffe01c056e6fcda6500a4703e051a63347108665ab26d6af842480903bda0300000a88102e0000929150a03c0214e29e0201a90f5c8054a8201, 0x112fe65cd69bd71e84a949d149d3aa780320cc0d80002d81aff8f50320640001729e8b519c2e0320019cdbb49005c002b23d005800006b780500000100e0494881452405a4c0d19df35e6626e9973593a81200004949016, 0x7f53aa7e0b3b8e200e800c0825eece106755cc6a569aea3e6a793103a07400604bb2ce84b92b19ce980e80000601ac9003000004068129b034677a6e9dc97c024fbb140700000600e0065900d02536068cef4dc010a700f, 0x1e0200214e9f043c0ec975c8806b08359dd316c2d8803981c016081597688e809594c730488d6477d597b29a9d7daa7d4115cbf6ad2fc2043cd8799831e6fe0a9473e103c1000003b81c0133a013765986090ca1a991df5, 0x5c85410091103b25d2a820c0825eee539bb215f0833aae75a6ba9ed3943e6a7b186e24c4dc9bb042e14110238ab150588200016ec20823000ce66ce2104400124bee042000030010060500380d02536068cef4dc93e4b4df, 0x9a525d3c5275294aa9425504000003014002034094d81a33bd374ee98b616c401c92c010a700f4ea9ce7452a528084000060060500080d02536068cef4dc93e4b4c59dc03c0214e29e02273a94a134a541cf89be0d487ab7, 0x292c8068129b034677a6e04008a65c9649e0800000100c050068129b034677a6e9dc02140a820220724bdc2b11316c282200001c030140032c8068129b034677a6e9dc010a700f0112fc0da4f98b25ac2d8803808139821, 0x3a2e201385c87ce34afb6b296536948020000040400d02536068cef4dd3440780429c43d7220199725ae04ee4be05540607c0a00a7d8c415802466e097aac8efa822046e780a800254ba5761260460026c8bb04400000807, 0x4c89b6774ebbd81b0f13790120000080429c03d4a00821eb910095056f5841a80d02536068cef4dd3b92f94fc0e0099d60815847404dd9638cc30488d0d4c8efae1265eca6a75f6a9f82c4ed4115cbf4ee0f361e14244aed, 0x5902b50c1412a9226468ca0fce99dc81f0340005883465008c00001029842b9d75a9f5a4068129b03440214e5debcc58834bcac25771652d25045c35768c3a811000a72e6c2ca6ebb23904140b6c23a80d0000354e561372, 0x10010a700d02536068cef4dd34487897c215cebad4fc097727705706a53d72150402446b49ca0123e6a65e4a72e6c0f1a308e7b6b5dd96740555bd6199725ae025f03409e3222d056250b582242808d840a022ec2591165, 0x99725ae051202a0084be10ae75d6a7e04ad23e498ddc9dc15c1a94f5c8541009114a272804dd9674352a65e4a72410565da23ac858e034162bf2f29ab282595ab8b81005fc753bd8162fc6401f73a00c0000102800c0380f, 0xa12a0e8a5124a20540160412f5329cdd9c21791cdb3aae60786a569aea11c7cd4f2620685611d006c72450090040019c8760120000180100c0500382096403c0214e01a048044bf9b034677a6e9a29e293a94a12a0e8a10f, 0x1c0a00600200a5900d02536068cef4dd3b80214e01e0225fa815040440e278b1149ec2a9498b426e02839bc00c0000600e004104b201a04a6c0d19de9b80780429c53c044bf9a332e4b03521e9e2e02e4a4e54100a94, 0x964034094d81a2010a700f0112fc0d8fb4f149d4a5095074528901d0137000100000c05003801964034094d81a33bd374ee98b616c401c92c010a700f0112fca20219cea5284a839f137d3c24d2089ee58532538a3258809, 0x40640c8004f81b93c530a5ca800c80000f2600a8000120540c80900000677819000009348150000046880900000852803000018038019652fc0400d01e010a70120060080c90fa4f3394a5c7a120080000600e00401020, 0x96008931023a3e9801080004761c118000033b4118000296141100000d3141080053ca7c8f52a4e0080000020022540f80000f2900f0000043d26d01d0000080580b0000093d01c00000c0d52fa649e00d800004a840d000, 0x4000c0d013049445288255112c65182604a0000127f04c0000100622c0940001449e0900000100c01c010a5c0d7fedcda69ad41d3800ac2a9e297aa097c4c2d62f7baebe2d69a834984c09b9bbb21d03836e02600010c96, 0x89c82d00000414899058000148021c00ac000280560a0005b2b680ac0002805a0a8000280500001402a050000148e2054003025d90520001460805000303e04bb20a00000697809c000019cc0980001d01e0780fcd8, 0x5c0bc18573ad27b4189e7722088000023d40c40002b0e00c0000020561d01780005d8401700005c0b80002d12e0b8006076740b40002c7360b00002c05800015d39058003026076740ac0001a0540a015b23058ca41682a, 0x4a089314cb048a22888220000740781e03f3601000303547c1126099608c12270a2201528a789634c8130220000095002600001802805000006738230000740fcd80400640181a04732811286a0e9c2928264f009c1502c, 0x5100900000200c08c120004fd2f53c518a64a8011800028018012810229f94124f240946519165100880001d01e0780fcd804000c0d02104a08a8ba78a5f481386150540b01702f0615ceb49ed06279dc882100000c0d021, 0x53ca7683cd75100280001d01e0780fcd804000c0d02104972a928264f00941382000001a5e8270000800181aa4b8553c52f0540b01702f0615ceb49ed06279dc88260000740781e03f3601000303541e9482253b2c012508, 0x1c034b60085380200001405012a70c2941d4f00a0000048f4e80429dc1280000370283a709d14b14e8210000500300214aa8527dc0a229fd28916962a200a00000c00800cef14aa865e9a692c9e13000aa3e9c30a0c5, 0x2e4840ecd84ec04c108130000080080702d29140811bff8184a81724243c1127e4ec04c0980000200a704db1e805c0000200381aff80d01e048a78f545b3600b0d14d33bc0b000a176f80a01600181aff81702c8ce17014, 0x4c02150040001720130000108780f0000740781e03f3601000a026090135ca0140000380421e05a5201301404c000070080180110f02d29141013999314d3023288a228801300001c00802c0d7fc0b4a4502a084a811, 0x1402800023242028000054e00280780d04c0780f8050000281000f03a00c0d50900a0313c53200a0000100c018000078200420881a82404b190100000460111682500008d1282400181ab0823000010a782200004d00821, 0x49f00480000424c028000060240a81903607005cd80140140180004c0153800500000c0481702a0640d81c0173600289e06a0840780c04804e3180500008d1501300004cd880f00000c0481503206c0e00b9b00140bdff, 0x50008010000040a455802000a041602e01b5ceb49d401e03c0002b01e03c001eda72e6eec86952476dc300f0000ac3200d0000080600c0009f03727a5174b8060000033380580001a07adf805022028028000aa02405000, 0x18184fdff1072da5914f1ea8b4028050009f0375be02801400011502016dfa800033fa7fa6200200000cd200200000cd100a000020160080000180203c048028020000047d80500000c0280b03f6fc08cd80180266d00f, 0x404008000024008040da02c0000901536004800002038050000120080180501402400005004070048000080068100500000c0128100800000802be600c000010040080000700d29c010000060080201e02200402801, 0x24000030db02400004011998020000010057d00880001002548808000030024cb01c000018050160080400901c014000290300380000c01144c040000160254900c00002004cdb0160000580800200c0600800001c4600c, 0x80000200c6ca010000090166640980000400cc801200002c04811022000158690220000180201a0340002d00f75403800b4c01c0000e0140200900600e0180000726001c000110020180300000d2980300002200800812, 0x8020010020000700a010004018010000a408003000010010020000240180201603c01000b720140302c00f6b00681135604809804]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 480904 64160 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1708 107 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 64160 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1046688) = true := by decide
private def ptags_1 : List Nat := [0x5e2810005e8710005e4710005e2710, 0x5e9310005a9310005eb210005e2910, 0x5e2818005e8618005e4618005e2618, 0x5eb218005ab218005e2918005e4818, 0x5a4520005e2520005e9318005a9318, 0x5e2920005e4720005e2720005e4520, 0x564628005e2628005eb220005e4920, 0x5eb230005e9328005eb228005e4628, 0x5eb248005e9340005e9338005e9330, 0xb9062010910620108906201005e9348, 0x94462010b9462010914620108946201, 0xbd882010b9882010bd862010b446201, 0x9ca22010944c2010bd8a2010944a201, 0xac483010ad222010ace22010a4a2201, 0xace23010a4a230109ca23010b9ca301, 0x9ca25010ac525010ba4e5010ad22301, 0x8a506010ad225010ace25010a4a2501, 0xa4a260109ca26010ac526010ba50601, 0x9ca27010ba507010ad226010ace2601, 0x9ca29010a4a280109ca28010a4a2701, 0x40ad229010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x33400000114000000c4000000bc, 0x5740000056c0000056400000554, 0x684000006740000059c00000594, 0x6e4000006d4000006bc0000069c, 0x774000007240000071c000006fc, 0xac400000abc00000ab400000994, 0xdd400000bb400000aec00000adc, 0xe2400000e0c00000df400000de4, 0xe6400000e5c00000e3c]
private def c_1_0 : List Nat := [0x40411f080054642605003601040008757b0501044b010034350808000602037b05044b36007c050500363708030006020302000337750103000803364d0103, 0x7b7c1f0c18451d00011e2f282a1f2c3435090733301d143214006374091f001e011e002f280a100b3d0974331e00120b3c48090b000513080800081e42431f08, 0x3d2d110b001e100a140b19450b000d0c4e4f230b000a0b0a000b3d094748210b00343507070014012a152b1d2c54193e17164c4d221e00190e50512519006364, 0x214947200600484a2006003a3b120300362f100202000a280602390365741b020001140764651d132b01001e141a01070b2e2b0f15311354380700071e100b3c, 0x6a7d6e44595b7e6f5d7f705e80715f60817227618273628324463f1c020001362b020754193e17164c4d22010003103c3d120700362f02030602000906060006, 0xe5f7d277e7f808182832452532501000405082b07030277781879457a0c06000603100a03000508751d1639090005080165666b2967556c6816566d693e390e, 0x201030100010428010001042f02000405080102092b07555657585a0676165c5d3e5e]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 1046688 autsM_0 autsA_0 autsB_1 specs_1 [] 8 8 255 63 46 46 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1046688 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_0 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_1 G hModel
