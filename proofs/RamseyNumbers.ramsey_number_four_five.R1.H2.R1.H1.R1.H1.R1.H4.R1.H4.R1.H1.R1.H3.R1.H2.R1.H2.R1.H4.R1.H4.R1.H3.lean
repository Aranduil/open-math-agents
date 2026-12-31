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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1526560) = true := by decide
private def ptags_0 : List Nat := [0x1002d18b1001b18b1001718b1802d08b, 0xc00f28b1c05918b1c01718b1801718b, 0xc02d28b0c03328b0c01b28b0c01728b, 0x1405328b1401728b1400f28b0c05928b, 0x1001b38b1001738b1000f38b1c01728b, 0x1401748b1801b38b1801738b1003338b, 0x1405548b1403348b1401b48b1404748b, 0x526710005e4710005a47101405948b, 0x5e871000568710005e671000566710, 0x5e4810005a4810005ec710005aa710, 0x568810005e68100056681000526810, 0x5a4910005ec810005aa810005e8810, 0x5e69100056691000526910005e4910, 0x5ec910005aa910005e891000568910, 0x5a4618005e931000569310005ed210, 0x5e66180056661800526618005e4618, 0x5ec618005aa618005e861800568618, 0x56681800526818005e4818005a4818, 0x5aa818005e881800568818005e6818, 0x526918005e4918005a4918005ec818, 0x5e891800568918005e691800566918, 0x569318005ed218005ec918005aa918, 0x526520005e4520005a4520005e9318, 0x5e852000568520005e652000566520, 0x5e4720005a4720005ec520005aa520, 0x568720005e67200056672000526720, 0x5a4920005ec720005aa720005e8720, 0x5e69200056692000526920005e4920, 0x5ec920005aa920005e892000568920, 0x5a4628005e932000569320005ed220, 0x5e66280056662800526628005e4628, 0x5ec628005aa628005e862800568628, 0x56682800526828005e4828005a4828, 0x5aa828005e882800568828005e6828, 0x5e932800569328005ed228005ec828, 0x56673000526730005e4730005a4730, 0x5aa730005e873000568730005e6730, 0x5e933000569330005ed230005ec730, 0x5ed240005e933800569338005ed238, 0x569348005ed248005e934000569340, 0xa1062010990620109106201005e9348, 0x91462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xa48620109c862010bc462010b946201, 0xbd462010b5062010b4c62010ac86201, 0xa9882010a1882010998820109188201, 0xb4c82010bc482010b9882010b188201, 0x9c8a2010bc4a2010bd482010b508201, 0xb50a2010b4ca2010ac8a2010a48a201, 0xa48c20109c8c2010bc4c2010bd4a201, 0xbd4c2010b50c2010b4cc2010ac8c201, 0xb4e22010aca22010a4a220109ca2201, 0xa48830109c883010bd622010b522201, 0xbd483010b5083010b4c83010ac88301, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0x9c8e3010bd4a3010b50a3010b4ca301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xb4e23010a4a230109ca23010bd4e301, 0xa20c40109a0c4010920c4010b522301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd4c4010b50c4010b4cc4010a48c401, 0xb4d04010ac904010a49040109c90401, 0x924e5010a4a24010bd504010b510401, 0xb24e5010aa4e5010a24e50109a4e501, 0xac8e5010a48e50109c8e5010ba4e501, 0x9c925010bd4e5010b50e5010b4ce501, 0xb5125010b4d25010ac925010a492501, 0xb4e25010a4a250109ca25010bd52501, 0xa25060109a50601092506010b522501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xac926010a49260109c926010bd50601, 0x92507010bd526010b5126010b4d2601, 0xb2507010aa507010a25070109a50701, 0xac907010a49070109c907010ba50701, 0x9c927010bd507010b5107010b4d0701, 0xb5127010b4d27010ac927010a492701, 0xb4e27010a4a270109ca27010bd52701, 0xa49280109c928010bd627010b522701, 0xbd528010b5128010b4d28010ac92801, 0x240000000c000000040b4e2801, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xbc000000b4000000ac000000a4, 0xf4000000e4000000cc000000c4, 0x25c000002440000022c00000114, 0x2bc000002a40000028c00000274, 0x2fc000002ec000002e4000002d4, 0x3340000032c0000031c00000304, 0x3840000036c000003540000033c, 0x3e4000003cc000003b40000039c, 0x5740000055c00000554000003f4, 0x5d4000005bc000005a40000058c, 0x604000005fc000005f4000005e4, 0x6840000066c0000062c00000624, 0x6e4000006cc000006b40000069c, 0x73c0000073400000714000006fc, 0x8bc000008a40000088c00000774, 0x91400000904000008ec000008d4, 0x9940000092c000009240000091c, 0x9e4000009cc000009b40000099c, 0xa4400000a2c00000a14000009fc, 0xac400000aac00000a6c00000a64, 0xb2400000b0c00000af400000adc, 0xb7c00000b7400000b5400000b3c, 0xbb400000bac00000b9c00000b84, 0xc0400000bec00000bd400000bbc, 0xc6400000c4c00000c3400000c1c, 0xce400000ccc00000c8c00000c84, 0xd4400000d2c00000d1400000cfc, 0xd9400000d7400000d6c00000d5c, 0xdcc00000dbc00000da400000d9c, 0xe0c00000df400000ddc00000dd4, 0xe6400000e5400000e3c00000e24, 0xf0400000eec00000e7c00000e74, 0xf6400000f4c00000f3400000f1c, 0xfbc00000fb400000f9400000f7c]
private def c_0_0 : List Nat := [0xc4f172968b95cee975bb5def1692d97af2c0b58028d72c4e5359c5ad586b760ae57ebb5eb500329c5d65cb1359b45a6d56bb65b6dd6fb851e914aa5d369d4fb8a8ad2006834475d9, 0x1ac42e00072b98476f001e10316b700175d9b49d54c3a5e5ad5a57acdaac4a83bb0cf16d7e935031b8b1b6da0056aead96db6800592178a789a6f80d08ce5682db40119660b2d800, 0x3ddb000fd9650858944f4ceda00ecd66d4bab49d54c3a5e5ad5a57b11dedb70165b242f14f134de5d94d08cc556e5b0003a2babcb2a83abf5e04d8dc84ac6d265ba096f46b1e487a, 0x720cd1b24b880208dc7322d1b0f920cee20021a51b8e63ea3591700016cc17960db400baecda4eaa6acda874bc3bdad5a57b12a15e59b610ede6482958e06db6db987044a235b8c7, 0x2cde659daeddc1896c004b3b4434a1fdb9db0048632f14f1c687da0015cad053239042e695956f200ecda4eabd3baf14d59b515c9b628daa1605636966dd04625c2424c155c44329, 0x2ead8d2ad5a54c75ad801a4ccacda2e589ca6b38b5a21d6d695c2bd75635eb157ec360ad00175d9acda2e589ca716e769b55d0eb75535daef78b62f4eebcb6ab4af71b13f1602a, 0xc562f198dc763f2044af0e964c72057c00b36410abc00ada59a559b962759c5c55a7178cc6e3b1f9064d714cac2d1fd855d00259a572e2eb2b389c562f198dc763f20c92210d695c, 0xadae6bb693aa9eb36ab158ec8572d2b2be0069766ba00ada5abbd9acdcb13ace2e2ad38bc66371d8fc857d4ead3aa02c07e46321863aad801883a5e30cbd600025bb372e2eb2b389, 0xed8c8fb260e80244328148cfbdc0022cbaef4276cd85639c8a0b2b1940a461d0e8024b101976c003ab61f0f6c5b600130da48246c326878cad8002b1ce73610031c80b25795ec000, 0x1d474be539b2443291db1b69349586c2003f1f58b6c00168ea3a5f29ed81ded9b0ad1691208652d91a4e047e0e8024bdb191fa4ddb001d54e3a5f5b1a594c4b143ada10770d90f, 0x5cb4597693ad854eb02177400a75d0f6c200adae56a7553d85915e2115d60b50056d72b53aa9ec03a5f075585a30b0ac2001d3256a755395d62a80e96481618d4949a4c29146881d, 0x354cfc400652bc81e1001d6c2a83ca9cb242578e9a4be62dcbbfe082958a926ef801228e7278000eaa3168f3de36158e705473926c203519a14ef050a5e1df004964c32ef0016b5b, 0x67f656a00eead6b6b93ad854ea83c96959dff08ebc6be58f891c9372ad401df3ad85505a3ca9c74be58b17c48e72881c840ef1b0e7349b0c8d518848a4baeff18020a568d4109a4c, 0xe2e2b8d6ac5f1ec563c6722c98de4d971dcab363f9767c864799930f87c00310fd84b6648287c001f144b43e00189b49ea7188016ad0688eda000adae6bb693ad7d74b55a8016b69, 0x72161c6e6459aa135d00579c68b8498cd4e6af00082587218e086c39c92bc006c105e24c8fae0555d002d5a3e11db2d6042ad8016a3d2bd82bc3b688019fd914002b368b962729ac, 0xd5d80008e31d56086c2ac3abe00adad5505a5657476ca57b0cf8de12578b03f72a38c70436156495d001d5b0e345c28c66a7357800a82d2b2b6755ab2d60c44c1f994de11576bc8e, 0x994c50760002d476caaeeb32989b95a2b347a452a974da7542a75be2e7f41a1d168f49a5d371b8fc8e4f2b9773ba5d6ed77bc2b1867c6f091b68b71d7ef7ced3deb9a6cd4c6b5445, 0x3aad6c51a994c4d89d41c35fc3639986236300481962db10016a3b65576b7c5c4eb2d194b9566ff80c0e0b0784c2e1b158bc66371d8fb016b0ec0c41f0c6de122451ce86de4b2645, 0xd5117576000378c70a45b8ebf5f005816a3b65262bb5be2e275968ca5cab37fc06070583c26170d8ac5e331b8ec79d4b58760620f8636f091228ec964ec64559161b0e330d80005a, 0xe69b3531ad51175763005775994c4dcad159a3d22954ba6d3aa153adf173fa0d0e8b47a4d2e9b8dc7e472795cbb9dd2eb76bbde16a3b6558158c33e378495fbdf3b4f7ae69b3531a, 0xb032d30caaeeb32989b95a2b347a452a974da7542a75b5aab1887e6f089276331d7e135f005a38bacca626b372cfe8343a2d1e934ba6e371f91c9e572ee774baddaef78bdf3b4f7a, 0xb9566ff80c0e0b0784c2e1b158bc66371d8f3aad6b75db032d30caaf96b0ec1c41f8c6de1124d1d92c9d908ab373961b0e330d6c005a3ac6a3f32360ad3a83863f8686139c46c800, 0xb22b2086cb2b60e7248759876c7601eda20064304fb660010cab24b28012c754037abb6021916586c2ac92c8005ad7cb0b374092c0005aac9ce22af801b0e330d7401c5c4eb2d194, 0xb2b44015b68aa0b4ac222596a3b63b0cf8de4a892095e36596c800b97175959c4e2b178cc6e3b1f5b4b64ad194bfe030382c1e130b86a3d22954ba6d38eab5a83472753aae1f1063, 0x2205932c8001c6518cc44989f965a800433fb8ece004b2d476c74c48c6c359256d86c0451fe2364001f0f711ad8016b5b4b345505a56112c8c862260fcc76f0892a9384c12bc6c, 0x2ac66d4005ca594c445a8ed78c7b25a9867c6f2544904856453e8b88d90003b22201bc9512246cf6ab5002d5918c8b3213271932d4001ace2045545b8f220054c06d59078c64df6a, 0xa9d56cc3b5e30cba28002e52ca6222d6c8bd642618f6a4037ace954988b211c9891502a8b200054f18c8cce301954090790002617ab9531116ac43f3792a2282424b88b77b8c5443, 0xd66531372b45668f48a552e9b4e5ad42a756ab95c78b9b19d4c75879914568298b78456400299585a688016a28acda2e589ca6b1a347532e69096a552e9b4eb232486b155a96a07f, 0x620ad3882095a845056f0d0ad42b5000eaf3158ed61319498ee0347249cb03358da800b5798ac76d0c4dc997678fc69f0121f1cdb52711159bc12005892f1f650aece0068b403e28, 0x6f15ae30458dc09921b500076b0e6767ba0082b7868542b43e874241f64003b1164456fc989d8ef707c73000f38d9c8da6434cd722002da09e790003403eb51dd9160d1141d4b4f3, 0xf8a172bdc88ac9b2e94a34690484a2dc7112af9000d16807c51056f134acf33a9b573e1b7413c6008b4a11be100168f0b9b8002c8d15a8eda01f145a972bd3c31321dd4e3ce3791, 0x79d1be7004121222f315498438cf9c00b174887cc0097cb9342274cc099e5002d6d5e31134476d00f8a189e43abcc564d974a4c6348242516e388957c8005a8ed896af1889a2d0, 0xf22d47770625a9a01fb22c1a2285cb2e3475363cc252815a1cc71f994c51e12002d47770625a9a01fb22c1a228f216d18f3159350fe5f3ae5966382424d8229fd03cc34501064fe4, 0xeebcc57e546f865c22eca1e5e9af31b2874250a827212002f5f865f300208b51db105731117650f324d794d8bd7e197ca009fd0068a09cf9400b51db11a2d00f8a0ea5b5ef77ba00, 0x1a2cebb601e32c06a4063680d27889f40600b95a0f40c7783000a8c4d64b0036d49d16336100c005759d7cb2b300415bc4fb50014cb91e59000b51db403e2868d91616ab8313c812, 0x28a91545c32b680c006807c501254590ea037980c00b515b403e12c4f172968b95cee975bb5def17a546b2b37fc06070583c26170d87c45f2fb7e1db0450753618e092c44da84529, 0xc2e1b0ea860e232606532e57a5722831f82b79e44c0de03000ec777c360860c000ed82a8641d4c6f315919392c989b044de4621e19321a2691f39778cce6066481800a019ca94a41, 0xaa84960d1640a0b677a83f1de044bb26e2de11191c950000ed902b8d8d0db224bb26422aa8002a15309001a172e2eb2b389c562f198dc763c3e03c92d47628b4652ff80c0e0b0784, 0xa3d22954ba6d380606aa84960d1643e192767e3bd384d02478995371b71142162368f553000196a3b685cad08805312a6005a8ed7ab96807f5994c4dcad159a3d22954ba6d380606, 0x88d4c00d0d66531372b45668f48a552e9b4e0181aaa126887d6a3b640a172bda83cc575321a5d63178e0d067904e41623cc3fb12a0005ab403e28a83cc563b5eae75994c4dcad159, 0x146b32989b95a2b347a452a974da72d4760364019a355092c2a0752d3cd882ba9b26e3298b888f50fe61b1051601801bdd926f30003419c9ee2001dac19097209f62f1c588d06790, 0xb49afd8c1946ce59941533cc003781867783cc5b710034313595a96408de0619de0f316d4c00d00f80d5e0668e26b2b02c961c68b6196ae0b963b2009500022918c303001a01f, 0x8c378202d79840005521c9fb200652d91a668240cab71003403e0357b4450b52d5c172bc63d4ee29747b279953007305b2a1b0d64fcc0046e4236164ab9800b8f31e71b1b1b64771, 0x58b8db8594839594c70dc10ad1b888b46b2a08000863f655c4000361a2da01f578a16bcc58b25705872dc4f4105c9d4c6f382588aa4c8c84000d00f8a329685aa3609d92a8d8ad03, 0x88b8d40559bf9000592c38fba0001b403e285ab7a0a362b14a53378092506f38c1d4da7a5ccd18e8d0d802a003033456b5361a2c20244d42c200001b0d16d00fabc5194c4ad42171, 0xc4dcad159a3d22954ba6d396a0609556ad701e592aec36558ceb583d3cc8b6203000060668b403e285aabea0100d893c88b6196ae0b93ff31920600093bae532265e62d954c86c4d, 0x36090379042d027e365049e737111ac6a0006f414ac1b00019a2d00f8a35994c4dcad159a3d22954ba6d396a5709556ad701e592aec4b198eb10ac8091bc100034406d00f8a35994, 0x5c9d5e75031d8d39678d3e0d86a39cdac6005cd40c6062d3116ad00f8a0eaf31680d86d197ca0486c8d137c68597269d3302658c00062d3116ad00f8a0eaf31680d861057b46090a, 0x582f4b20cb380006bc6807c5190b18415e0668ad604db2c963ba0c58af798351b1fe37674e3f6ce00164ac46948559c00d00f80c20af032d4b4c461891b6592c57abc006807c50b5, 0x18415ed11406dbd05f194a5942f0924daf3b3802c6d00f80c20af0334450b5c859c36de82964a4b01b442a6819bca686494ec866694a9801a01f14642c603082bda2b5af2f2ce24, 0x37976077000626b3026dcbca08d8bc74080400092152f4cd9c0153b1b403e03082bc0cd1142d6cf5e5e5c160bd2c832bc0012409b6362c77636b116f325e7f4cc2ae000a9d8da01f, 0x61a140cc45a8b6a763082bda3e1025c25c9a734c2e24ce67664f10a128008004f8da21cc00341a2060f80c20afb1d4ebc8a622d4505b798b586850218d1abc63c752e8f64be25223, 0x1b31c8b1b42cc5348f74d8aca060000da01f14652d0b5688182163a9d78b68a79b11862d42d9c0904855417970ecac446e67493662fd07010009f1b502e0006807c515e2dbcc068a, 0x28be22e3f080037fbe0700008d00fb0713c5ca5a2e573ba5d6ed77bc5e951acacdff0181c160f0985c361f117cbe80d8028e7f43a3d2e9f53abd65aab2090a2b93849d786df837d8, 0xe0edac875364b1136a12409b63656576c04c298f23311651ec0c002b966beac00011a01f60ad45a03602a08c9c964c848de42cc534e9084e53e368684000036807c5055532c8ea73, 0x3d2b000c045b0afd0e639e991231a84000046807c50b560819e71b1b1b61a060001808d00fb0406c0545678b72d66531368d6ebb5fb0d8ecb67b4dbee373baddef37a0e5a84381b5, 0x9501800351b44564006807c08a801b000c8cc4f172968b95cee975bb5def17ad6566ff80c0e0b0784c2e1b0f88be5f4216a45eb75dafd86c765b3da2cdc760274b08bb5db0f194cb, 0x31a9972bcb215c19926f2f7276b22bcdfa2d01801a01f026278b94b45cae774baddaef78bd2a35959bfe030382c1e130b86c3e22f97d01b0050b50323116c2085a8c8f3560905ab2, 0xc76cdb498d8085168bdfaf27e1d91ac73e3e0f6944bb0a07181a81000d001da406006871713acb4652e559bfe030382c1e130b86c562f198dc763d6a1f1400c0987546200c99, 0xb9566ff80c0e0b0784c2e1ad387606211863021796c7c1446d0a2f7e010003636c345000018ed9b6931b011826023ce5a7c1c0d98eb688259e40699bf84a5d610100003172218406, 0x5c2b000e6981214c001db36d1c5d66531359b967f41a1d168f49a5d36df71b9dd6ef79bd0751e914aa5d369d6909012ab563cd5f21abe056355c1d3ea40800018ed9bc5c4eb2d194, 0x8ea5df0c98f1d84afc24921d2a60000c5e2d1dabc4ccdb4cbe50a697269586c7ebf0caa60000c5e2da1d086ca09cab00003944bd4c2558ab0d448363c634945300006257ebc92868, 0x11cc85e2ea229800039ccac482e9929800031d89808a857a98f2c74c2b04ab28ec61043696810002d164cd640058b247eac0000c76cdb4811505b57899e790168bd4c637ebc91ac7, 0x1076cdd66531372b45668f48a552e9b4eb4b1d6412aab01187c59ad584c93dac800035346c6e2f962d400031c0a2092c79a256600018ed8e04542bd14ac820e06ea65900006a6, 0x66f1713acb4652e559bfe030382c1e130b863ca5b0ea8606211d2d17a163ebc002c876b98d9e4f8c05c80006041d8be64245ccc50ac084a2972004d23e7318781c4cab852a8c7eb9, 0x99e21189a0d2ce1b375c4652c7c30845ecb90000d64041db36d2b95b2f2362f964c848bd60229bb094d19672fd2a9cd4ab9004ca591b4621663174d19672fd501b21b40c82f40003, 0x1076b25caf56a795e300f8b20000c08381b4125938450bc0c2411ccd7a0001ac8083b66f1713acb4652e559bfe030382c1e130b86b4ae47036824b27118450bc0c24c3aa180c2, 0x460a166fe3e1756c04002c85a041dc6e5a245ca28f30a63a3123095e0019bc5c4eb2d194b9566ff80c0e0b0784c2e1b0ea860620f88e63ae40003590b408bd164b688241b8d670b5, 0xb4e278b94b45cae774baddaef78bd2a35959bfe030382c1e130b86c3e22f97d141b42028005fad46d473cd6600018d87024134e16400018ed9b69022c85ab55e0e2092c4501980c2, 0xa75a566af090f6aab300148812563a596600018d870041db378b89d65a32972acdff0181c160f0985c35cee975bb5def169c3aa2f588be5f566c7143cd3123b526449381400076cd, 0x57cfca4c300440f4a9879497a0066f175968ca5678dc7e472795cbe6b78f104882379d355794a690f4d22e16bc0000d8f234bc85922e1650d6a0066eb32989b95a2b347a452a974d, 0x638d800031c0d8502d17d0c50000181164de1b0e076cdb48a166f336ad5792661ada4a70140019bc5aceb32968c4dcb9fd0e8f4ba7d4eaf5ad2b3799b7ae9790af4f11a40d03b09d, 0x59336b3c5b96b32989b46b75dafd86c765b3da6d58fb648abe6eac500b288b2004bd1cc78ea6164008dcb208cde2e275968ca5cab37fc06070583c26170d875401b1144504dd1c91, 0x162980003020a20a26120ed9b68e2eb32989acdcb3fa0d0e8b47a4d2e9ad304964e05f1b1b20757aa592591da7946a55ee5284de4a911b000063b020a20a24134b05f1b824e06c81, 0xdd6ef79bd0751e914aa5d369d73ba5d6ed77bc5a636a6590497896475ef4f7a61f138636006a3846c27701e4dd40b0c00c7aab2580c23daf000af58961ca8e63ab16400018de88a6, 0x26cbdd059738a1748e2147450003219ed2a3678e8500066b3c74240000c0828828904c36168be64040000c6c04144144c241db36d1c5d66531359b967f41a1d168f49a5d36df71b9, 0x98bf50a62848d8009c44bea126442cb86c00020a14ead168a0002d99271132f85190c0fa168013c8785224c5317e19c5a00020a13c4b7415c9aa272cc4c8ba489123e2800012649c, 0x530a000a64f4c4769c26a39cf1c2029800a6904c4884973a98009c26c75ce8e248ed4c004d9a46cad321d4769e24bf5ce4d51002632e4e0ec00364f4c5388997424c85e7c8d80036, 0xbd15c9d9dbe29efa75bf3cacab4748e84610853100024e2eb32972c4da2b3b7dc6e775bbde6f41d690227112b2e0411baa72daa3824e618009a896eac80024b4810509b5129d7493, 0x365847af2658e9816b42bf19a0061330fecb0030e5828125a408dd6216d04a75d110f2f28b1b194006ecb04968e2eb31394b95672b96cbe63339acde72e774baddaef78b4811519e, 0x5cbc874755f308c2c300092d20414415872c652299aa73abc900cb1d302d6857e0a0008a540938bacca5cb1368acedf71b9dd6ef79bd076b75dafd86c765b3da5a40846e06d783b6, 0x68002631f48b3c01447f1cd9a00144b63624b481186dd6516cf2a72b911e41d57b1c80c300092d1c5d66272972ace572d97cc667359bce5a408a8cf15f3aa7323280024b48111480, 0x8d892d204a832888a75696ea0001446d2d2d0237500d1568e98e912039ea000144b63624b481186ad681112cdd688e98e912039d860062b24fed1004b25b1b791d59acf4ecca4093, 0x5a78b6864c5abef692846c00048900f6daaf800072d8d8e85cafa9d10b28e1b8d5cb2649d78002896b29871b125a4088a2d9e608a72bd4c74b12a932895d0031d5e40a9800512d, 0x96c6c4969025755a57af2c4224c321d68855b0390cef648844004028c96c000025755a57144b5955061c6c496962af9624ca2156085a40d811d2808903c011005a78b687b4942211, 0x375cf6380d90f84056d8c00dd55962c8e8b2001ecd7349d97d640029556612ebd9560028ad14aab20184def6b1800eacdb1002bb37504992738ae80136919c495415d005418628, 0x164b1e5203aa9d74564c3758e5a1eaa02200018a2372d61d400c2ea20deba0600045bb50618a04969025880c88453140c0096c6e895db158ec400b1a6d22e87b19d4ebe211d9ef63, 0xa98004989e2e52d172b9dd2eb76bbde2d204475eef479568f55ee52cd4000bac89b4c8757bcd52ea17b4d0cec30000c6e35aece24cba90a6d2e759bbd8e0280000c7406125a4082e, 0xa9b0c00ad5caa15eb32c959d0b90015c7b6a7415085235c8007406125a4082895c6446c3a831d23535cb295ae7200a00024d66531372b45668f48a552e9b4eb4812aa12a9a9d5a5b, 0x1ad06c600018dcad416ea06c600c4f172968b95cee975bb5def169545ea0057be3a2fa540840ac400b49d6d65b5b3012e8c7bc08e5500001848045cb0d50c03e31d6d61b5ae40079, 0x4e124a53fb100049c5aceb32968c4dcb9fd0e8f4ba7d4eaf5ad2045c9b4ebd77976139500029ec24f2345972001d0184969020a266235caea426d3ad415b62b1bc85000b1c127081, 0x94cfc409f964e09a547458c00be53a0938c5963c816566e82c01623a96de4ad26b9c40e8259525428000184969020e82228a82a15f6208802c4a75d124a4408bd88006d3a96de4ad, 0x16914f262a201600b129d74be0581c0e0003a86c69f964e09a207381c00a1a0d00de9e77a624c5639b5ac600b1a7ac89f2b50680e703881d0070041259252d13530d67b9dac800, 0x6bd8c0075791b6088105ca282649986940729bc95ee904c33034008b4a28138930a4353f661c130ef0d0014ead2d8a0001103092d3c5b95a2b204a858962af1429c0e0b82374ac07, 0x770283c158d927e01a0150e2d700800a26f6b5900004125a450070881b8b59d6652d189b973fa1d1e974fa9d5eb1b4ebd779068acdd4082fb14158d8e80299f9c0a2d60d000a872, 0x6da6014f700802d3042d5cad1375094a4cda4c025ed6500044081a5f092d22803374b40b79204029fb2081cf372900400e89c152c800018938bacca5cb1368acedf71b9dd6ef79bd, 0x204416011401c0cb3b22ea426db1ca24c64494cd66000081049691401c22062b15e08b358abc1721290fe4a1a000104969140440d72b406974be0095a085a45316ca209c0c8a925, 0x881849c5d6652e589b45676fb8dceeb77bcde83ad204038a0021a6e96816f240f01669f9445b82b157965d0d7b2a3881335b1a0eebe0080175213b8fd6d6500069ba24b4969e481, 0xbd308259dbe5f40ec95e2cd4eba2b86802000d29c9f6591770a4207386800983dc8e1832b2800da750d260f723860c83400369d434973dc8e18325980244f6380680161bf1b40e00, 0x6515c8aa796310da3787490fec400325847f6e8696600ae56834003693d4e11000184968e2eb31394b95672b96cbe63339acde72e774baddaef78a3d22954ba6d3ad20408805519e, 0xf172b96cbe63339acde72e774baddaef78aae7af59dbe5f5663a62374210d1ac3a487f59800060400892d3acca626e568acd1e914aa5d369c12aaacf8b8ac5e331b8ec7e4b2606, 0x91a5c020082374acc4000040c24e2eb2d194acf1b8fc8e4f2b9789b95cee975bb5def169020479ab3e70f2fcdd3c5eafb7c598000824b481823acca626e568acd1e914aa5d369c12, 0x688eaa6ba125a4b428d66531372b45668f48a552e9b4eaa8495e596b9dd8e6db1dba46fc4b92648b51b8180003125a4080600acd502862168f08a688eaa6c75d1b6dd2c2b0dec724, 0xc4dcad159a3d22954ba6d3aaa12020a2a6af5d164ea5b6bc14c86972acc0024b4eb32989b95a2b347a452a974da755424041416914d11d54d5eba2cb5c0d05321a5ca060000c088a, 0x5d2565b059ca0994e1201262e515a8010a7c8e32800b31d092d3acca626e568acd1e914aa5d369d550901050013a96e0a953246d6ad67219d6a002cab092d7779dd6a00125a75994, 0x2a442b8001d0a508c546388a8428c5700169b95a22eef378260609001ecf8c5ad00080528b9249133688000c24b4eb32989b95a2b347a452a974da7554240414005663a64ac528b5, 0x2d9b6c723b38e98ebd4b8de48060032562c5209f5c567002d40c24b4eb32989b95a2b347a452a974da755424041400575534a8e992b15f251a2e1ad026b93395a158a5d45b59c473, 0x5e80006755a8deb8355e8b230bd0000cb23a1baf621053d1921f6f28af401217893492fca11beb8009249cdab50000c4969d66531372b45668f48a552e9b4eaa8480828032d6b875, 0x4bc997a0001892d3acca626e568acd1e914aa5d369d5509010500103068883a12ae98eaf3a96d7b675a8dc6b5c170b286060010cfedcb38000659129117a43b7b71327b8286e1e52, 0x7b904fadb1024a672b49990ab1b72494a55c0032558973dbddb49099d7f235c0000c0c24b4eb32989b95a2b347a452a974da75542404140047425a9b1d7475790b89b5e95c84ac35, 0x142f592b1ae2e97d530ebc89a4caf3dcecf656569b49048ccc3a0020db1b69249ccebc00125a75994c4dcad159a3d22954ba6d3aaa125eac59206020a0ea5b793149a4cae31dec77, 0x1039252401977a466c04800964a2cccdc8e148824120002092d228a990874e264db2b80058b2558767bb5c82bd003d9acac560000c24b4eb32989b95a2b347a452a974da75542404, 0xca626e568acd1e914aa5d369d55092c5921d0300408ba5f54d7a632d570126a04802d25a1402630f0191c66c6cef43eb409005a4b5acca626e568acd1e914aa5d369d55090a412e5, 0xb45668f48a552e9b4eb48105155090183a091d096a6af59ae8b3623ab5de591174cc0c000e8184969d66531372b45668f48a552e9b4eaa84992b1049d558777bb5c820900092d3ac, 0xc763f2593020e84ac063815747c4c5aa17233d8d6481d0002475acac87458fd3ba8df805423700a0001824752b998dc6a46a1ab53d6b7e07400031727266090000c0224d66531372, 0x5e800f68b599b6d52d2f2710afc59802450d192cc00a75d2f88d2d08d97b92210149acda2eab00003125a40368e2eb31394b95672b96cbe63339acde700ca8cf674c699c562f198d, 0xcc667359bce51e914aa5d369d8ac5e331b8ec7da40992032a33c12c9e7532630eb2578c25601800ac0d115e4ac002b166bd860ca470d3eab0006db54b48c9c5a3c8fee12c35dc460, 0x2f1dc9ce16b9601a00b0ab09cb370809ec776b964b0b401002c2b3708092eb452bdcb20d71008007b2f3d966000e8ca4b0f3dab00126881f43a0000892d1c5d66272972ace572d97, 0xcd66f3973ba5d6ed77bc5a408a8cf5e98561ce9d5328dbe3cafa07bf4b60a8901302d6b35b330f8020058404cc1ead01a0200035307c7b981584e9343c640d00385c45856001eddb, 0x192b130407b9ca4c772b358640082bd8ee706bc9436ac0016484547bc98ee566b0c8003d4b1d4c80772965c9e033bd81a0034a4dee07000180224b47175989ca5cab395cb65f3199]
private def c_0_1 : List Nat := [0x732cdac521fcd16c205980049c5d65a32959e371f91c9e572ed26de6f38ea773835e6859102bd66000e95966777bb5cb24170a94baa5003d9ac972c8fdeee25297d66003aa581b05, 0x5ecd136b3004d5ca545e8000824b481804282d8c998c53ac1566a1b1950341b5643cf6bc000938bacb4652b3c6e3f2393cae5da4dbcd0201804282d8c998c53a8054a8d4a06b9d35, 0xde8397864d3f1386b38dd4d635aae1647e496bbbceeb300391ac67ae000344d7956801a8e111b815300092d1c5d66531359b967f41a1d168f49a5d35a57864d3810042836acf50a1, 0x5d6978d63bb5dee9720ac557506d414ceab0016cea282c926c4d7829dcc8ef984b920bc00010496903008505b19330eb68e2eb32989acdcb3fa0d0e8b47a4d2e9b6fb8dceeb77bc, 0xb49b65099e2eb32972c4da2b3b7dc6e775bbde6f41dc0e09d55e290daf1ec7b4836852003b9c1ef254baf001636b500e0299f8a400b301092d2750216d8a06c4dc8503266055e481, 0x3786e4aab005a6e56834029b7022a0a40004125a40428030078bacca5cb1368acedf71b9dd6ef79bd071d4b6c519331661505bc903c055c6cdb28e0a656333149647eac0a8000224, 0x4b16485e07bbd8ecbc00259e479b48a01681564151d3059b94b3e0723d8ccac0024cd0f7598012cf240da41679628a1568e980a5ee4249b95580062da4513314bdd3042af3d9af19, 0x2d004c67962a585059efabdc2e44597441022a14e0b44f0211deac001e58a96b48a1e4ac5e415564ca8108a84a8c2ac0169b95a1aee2055400096472f1ca9b49b91ee403b3d97800, 0x30082aba3cb16c2b14b2f849691400556632d1a958e5a84ce569b39b92c0ab00396a1e22626d272072274811fa8001c48b2fa19c2f049c15a350000084969020182abab0af962ab, 0x125a408021405575615f258f2ab102f2b505b1358ecf76b9080400558100c020aae8f2c5b0ac52cbe125a4500131968d4aca8164844b57b9240204e4bc4000984ad38738d2b00004, 0xe371f91c9e572ed25957aa6c23d0ac6cdbcdebf3bb09902814000303010043a569655f61519dc0225127175994b9626d159dbee373baddef37a0e25919fbc017706616a4c8540006, 0xe03f3822eb54c0c8150000c0c04b08040425127175968ca5678dc7e472795cbb4c6f226d99f345dce792342a00018115a0101094740612716b3acca5a31372e7f43a3d2e9f53abd6, 0x46a59746d944d93837a1080000312a65cce54dcba529c28bca5696162e9fa69100000605022b402021281849c5d6652e589b45676fb8dceeb77bcde83ad3612b8f5ae776b0548c49, 0x230cb6ba0a8000601010947406125a408ad0285550af102ae672b4c8ddcce528a6e68ac4b5800a005d46cdaac0000c4a2e163c9fa8d4b39974483bbf1560001ab44a4910416c452, 0x732595e400a9225637b000400038bc7ca22e958540003008084a3a03092d1c5d66272972ace572d97cc667359bce0142aa8cf3033a8c4ca35e42e99cad12371ac400a00010e84969, 0xa8000704960bd034479ca0da150000c5e05238ee3e90030026520490140003140de092c450bd02de94575e71b3681000016431c7c020000c0824b48040c021d0940a7531a9d7561, 0x6c19c0c0001896d259140102a2e963c8705a3634250064149dbddd6787008004ea1265094d8700003b49645058ca6263206a20e2092c0a96914816f4a0dad859ce25e5023ca64a1c, 0x8dc9c5e9098c250a13ee890000313095d2200000c02ce542c15e5858b980825b49645189b9258f1046e8e06f1b938bc0d318491d0b32eea4826b75b0302a004d242650a5b21cccde, 0xc86400198dcb51c190000c7d692c8a329891c4124c8a39141bcf39b8643200018f8b2282c0be58f2900e06e752d11db13134242152743a39bcab0000ed25914626e4963c4107037, 0x1c0de4e1412168f0f20a00002b057964b0a8675a450b1100082a3e09adc260001da4b2282c626e5680cba5b86447361e60a17cb070379384c485a3c3c82600854253624005a448ab, 0x5b0516e763bb60040001964b1691408028196f1e4b68a79b605e6698c250a140000cb258101911cd8799985f319611c70379949d24190000ed22810626e4e96e1911cd8799745f2c, 0x72164b0285888026b70a054323b8dd1126375584c01379c1415600018b855311d80006381a4dc320001b7a5a8a1c4102a001d8ac28003b1ddb0130000560a8672bcb258588082a13, 0x582a19d690a08534665c10590b73baf844ab6f1e55ef3c845e5e6e43c0966005d3cc56af0000cee1596bcca8384b4995600258ae551737054000258b9842140000c0401582a19d69, 0x20015001675a560591416005506c1d9de2b79a38f2dea980002cec4f172968b95cee975bb5def169b6991bd500000590c920b7000c31a45c542b99b0c012d9c8ac6717618000401, 0x1d8ee65a992c2b2f5d2712c429054c000379bf92c421712a4153000a044de3c96f20f3980ac94ef9799440000180802b05433ad2592c0a16220a9b9808963c411ba380646dde2b, 0x1011c8141054f13c5ca5a2e573ba5d6ed77bc2beda75af3d8f15e0000ed372b441616548c10598b81c02a215e0000c4220a9bbc552b980cc6e5392a58f19087c41068b9542d3753, 0x58012c4205c81c24c05800964ac8cad2c420694decfe931cebe0000b3ad2a85800808e40a082bc4b254cebc0000b3ad2a85800808e40a082bc79214163054af001de01675a550b0, 0x20c5d703437ce4160000b3ad2a85800808e40a54c400b3b1dccabe11056672d251525404000059d69542c00404720504153d65c9df5e1126ebf2f95150a7039585816af8d9d6b95a, 0x182c26b30a00802b05433ad3acb937008b72110598b81108070348bc955e2b3c16cdb3387c2e50160b0025b39159be2e200004d66140100560a8675a450226f16d86dc021e56eaf, 0xa9ae8ea5b3b99e0a54381b62e2a9992dfb404e04c000200ac150ceb484d660b0b54eb4425d19ebc0b0000cb7052a1c0db17944d854091bcce864baf00002c85b812b4001130ea600, 0xc160200ac150ceb484c5022a9ba5bcdc2da282caf799045eb78f8311add06000160200ac150ceb484d62dc0b1056e763b9957cf30a84c0003662e044201c0d24a8d3c4102c00, 0x4b1e51c763bc14a9268c0e0ac4b5f39e6663173c826000182c0401582a01813213216e963ca38ec7732c1616ab2a2fa4d18810dd0d2b060000401582a19d691408aa6e96f370f213, 0x3b9056e200000c2c5b32414e0380cc951a160000d5ef317cc63e8d0b000180b0100560a8675a426280aac5b87947378260001b0d323b958cc6f370a8000601582a19d692c90990b7, 0x9ae88444641e51d050d9524c130039c765b32416f2709b84c0003058095001675a4181310055745b32414e06d8bc88552b1bcde4a8d06000260c0580802b05433ad2b16e05974cc, 0x3ca3884c5194156e295f04c00ba661dc82b71000006164b1e51cde82908a8389305800030109476130c8546f44158be62130000c323b9bcb0662fa2054000200ac150ceb48a0b2e7, 0x2d8e1ecd63c10e09211312898dea195018000100560a8675a7296805830260f10a6970b16e1056e775f08956de3cabde7173740a548705800180b0100560a8675a426b16e0585020, 0x213d98a325b9697c0a07c151ce4ad268d50a050015001675a4b4b7620a4c75a07800b0ef15830f20f96b782c0c0000c705409858009621498260047089c80f0000dde2b2c2be3675, 0x26d0c1e0001805605905b59ec027782854a83c4104a8d73010872125935fa0c0002c0401582a19d6958b70b00c052e8eaf66b0681400540059d695800816b16e0305058b95a12c79, 0x7f03c26566683c005438d101e000180560a8675a450590102dde0a152e8ea5b7b35af20c6403c411b56484a92219cac4a929c030000325936594312951cd053208000435ac84a64b, 0xa102800030102dde0a15010560c61cb442250c8100003110983215a20dc18000180816ef050a802b05433ad2280610990b74b1e5ec322d03dba253181008004b1081e4b26c801e00, 0x6ea40ab2714800060b82cb5142b1783c2a2112cc41e00018e06f390a8000704a109467390780006381a02c5c2aa102c00030502e6625058000638960645e219982c00031a0e0562f, 0x1c0e000032c03e0b2d45208f22b17aae08b37213273302992a864c00414b0ab9c954a6dd70a3204b3724c11e4a8c2ac008d31bc96600149325c8d31bc95600482e0d4667e1300131, 0xb00114816f4fc2c6d79b34000a1a0e186de0b1515e6d66db90326a025c9521618021f103d20e30cd0016cf2af61802851a961e12c8d57b90b66d6f2f4a89a8850e670b432ac0003, 0x2c2c4760c1580056169889800031785800031303c00040100560a8675a41eb16e16098381a02956c394b361e16050002cde2d9e5e616000e208162a3ce205b369e9172685a3534bd, 0xa18ac002e155085e00018b85c0000b3ad2b05402850c8212e808975a965c8144794e553525ab05600018dc320002008020a1103c32268d8ad30c805000040a1103c320400ac237e0, 0x2188000a800b3ad25b3a82850b025964089c26b58eeb71b9520a64ae0dc012aa023cdae4829906e00540059d69050a008025832084975d3316a5b19864566482950db1617c85384b, 0x582a19d69050a0b204258dd3079f04620a541b8015001675a414285812cb2025d1d4b637793f440776b3f0342a95de44b2c1b800062512801747525965e4fd3bb59f81a15067b420, 0x2c8113079f02de0a54099593eab3b1a9ac7335000ecd62d310d4639b1a800044c00560a8675a41428159e4b3e08295230324b0ddfc4c253c8b4c459b9028ab003f97c2e260005601, 0x158dcd4ba8d9d4a81a5ba5d9921170a9e4fd7e1e09470624a51a1401001745b3aab236283be45ac1b559e034c4468966d33198bc3400794992ecc908b956001580560a8675a41428, 0xe7f43a3d2e9f53abd6e371f91c9e572c9e54e6f5f9dd823641e67532358e0047920588e1048287110929e82800663154a0a000244a09001e11ac40200002ceb4aa16002020285059, 0xa3d22954ba6d380412e2e7f41a1d168f49a5d36df71b9dd6ef79bd07556ad570a46c8dc0d5d6383aad3ea4280000b3ad3acca626e568acd1e914aa5d369c020955548b721164afc5, 0xb95672b96cbe63339acde733d9d5b90a37add76bf61b1d96cf6846daed835b7dc6e775bbde6f41dc0e085964bab5190560059a660a8c44b84340000a916e42675a75994c4dcad159, 0xace572d97cc667359bce008299eceb0548b721164afadd76bf61b1d96cf69b7dc6e775bbde6f41d698d91897c0daf076c1a15bf6586c0d00002ceb4808aea42c8518368e2eb31394, 0xe2d675994b4626e5cfe8747a5d3ea757ad95cb65f3199cd66f3973ba5d6ed77bc5a548b72c908299ebd3073b7cbe8689fd7bf7608cf33ab58e122861e8280000b3ad1c5d66272972, 0x5506afc2b023c9ec8162024143887c98f404000059d89e2e52d172b9dd2eb76bbde2d37abedf0560000b3ad3acca626e568acd1e914aa5d369c0209322ab22861e834000115c02ce, 0x63c8868526b1dcec5c5f368423381c92cc040000802cee2d675994b4626e5cfe8747a5d3ea757ac4febf608dc6e3f2393cae5f379c142bdcee975bb5def16979e44ef6d39358b252, 0xe572ed24fe6f5f9dd823010ea6379b107a5a6430456424c1f834107414926e732a69df33858aaccc902000044f0a15c02ceb4eb32989b95a2b347a452a974da7048083d6455530c1, 0x115c02cee2d675994b4626e5cfe8747a5d3ea757adc6e3f2393cae5f37afceec11a372d1ea65904249ba012000a008ae0167716b3acca5a31372e7f43a3d2e9f53abd6e371f91c9, 0xb45cae774baddaef78b4def897a1b80008022b8059d69d66531372b45668f48a552e9b4e097172b96cbe63339acde73158bc66371d8fc9322ab93cf11b3b1b969093293740280004, 0x59d690502405c5d6652e589b45676fb8dceeb77bcde838083d8d91b81c2e18dc28572c92cd48d0b2c9756a321a800e7964c8d8656b234006359b582c775d1a80001676278b94, 0x5826a675a41409017175994b9626d159dbee373baddef37a0e020f63646e070b86370a15dd08d8298118a559300cb2c579b1f86a002ca624942b694a003226d74e70b126628d, 0xe2edf71b9dd6ef79bd07010120a1ec6c8dc0e170c6f580a55aae04000059d690502405c5d6652e589b45676fb8dceeb77bcde838083d8d91b81c2e18dc28c1352cd321682ae8c014, 0x20041caa8526e621c4f48028d8341ce560e0015483190a0002c8b2fc25f0d84d88a64a94f0fe3e0e0038e225505000b478790240001675a75994c4dcad159a3d22954ba6d380412, 0x675a75994c4dcad159a3d22954ba6d380412aad5851570b561672c410e1bc6404b7478f20503948b70a1f5f1273982800dd0b4b214244d89a621c0a360baa35b0f828000b3c9bb2c, 0x3fa2e4ec00cb2d70262f889fb05438500001675a6580a15838d89f60811841988c0d1887603f44350132e8280079468d81000005837e080681d6661438660e003264833070000801, 0xb498c084e0d2cc20fda82e95efc3b3e2cc94610542a004c810021644a9dc3505216168e912868000a1583808020a0595a896ec109c1400028560e00b0404ceb4cb13e4e081b1ba14, 0x538476b0fa86d96e3c120cd40c266074140000b064f393e8958424000541401608ac1c020a266d48c6021d9d693181286fda82bdf94237070000a00b04560e01051336a463010ece, 0xa3d22954ba6d380412aa9e51cde0a0000801675a4151b79990dade2d8ac1c0a000100401675678b72d66531368d6ebb5fb0d8ecb67b4b4829822b07051336a463002a1c0b271121a, 0xb482cc8994729d90986383192c2b302c0022060ec18000a03802c1050099d6996da8da9f08a30fcc0642dc16344b30a1e104417dfc0b000ac1c0e000280801675a75994c4dcad159, 0xd56ae8f48a552e9b4e0955720790600078452746816000200802ceb482828c10702c196a3f3216e96a8042c21605000160a020059d69322651ca7642618e221303000140501002ce, 0x5831bc0f073750202000059d69d66531372b45668f48a552e9b4e0104aaa0b08374f00e000059d89e2e52d172b9dd2eb76bbde2d20abdde805acace7f41a1d168f49a5d369f51a9, 0x1011a40a0000408040000c720400006d21f010000202008019d59b45cb1394d6716d39fb9d1f4174a4686eb4ad15da97a3bbd374978a76974c0209010157bd3deb5155146a755ab, 0xb095c7a75322b08c1112cc05c140b00028156b9dc28006b3f092150016496d67e9dc280002191452f7412c2200018c01e000082c180e06000061e07002753b4d830013c9ea6c1600, 0x690695896470342003260b979302d095ba1a0001002160fb4822ba4b2382003174c04a1472cbc961a0024d36a60a00008010fb48ea640a00c5c119809422000189c0600008103ed2, 0x408280fb481e160d0349b2c080384a96732e8866d938709251a103400045d391366772a8c401c0000408280b03c3ed2562591c0d0800c982e5e4c0b425820340001020a02c1f, 0xfb492c8e9400e34090ccd84ac46807400040087da41a5d2591d2801c683336128519f324f06800010207da43232044ae4d0809544e59912c3400008103ed29b398321c249468410, 0x800595a754b01e0e7e303dc0e00022eac28e6c8340004049e4b6ba0480008011407da40d0d075751b3a992500304b104b360f26e6870290cd4609004d57b632b8780004008a01a1a, 0x13e36460ea7a5efa34874012e7c99c3a00a3d202c00022b8aeec76964120000810120d3a991b3000b2b40eac0d26e0c5e42bf25c030380003073021e5efd01868000404834c8d9, 0x138022513460980004b4b19b300a78268c160eab449079da304112a5d284800023669f00b4b1936699d419fe8c2f44c414ba50595c5727c6c44a53589000d76b1644400a653a9a20, 0xc85b1b1a0acbc3615800ce70808d800d3158ac00016a0ac072c991d08efc15800c072810d0009b348da36302f1c2023200005a8d31580e59313a11dfa30003e9f24715802954b, 0x740e2364926bbe580f0cc3a4e5f1fb5472003915a7038005a69e09105182c271b800080112038176963098574f048828c16138d80001020901c0bb4b195aaea30584c271053c5632, 0xa30582c0000812d2c61203816321b2fc6e396fb4cee67738ee3656384dc480002005a96969134972c7803c32568749cba416a8ec000400da58c240702c6cbf1b8c9a4596a380ee69, 0x98864ad1b93c449684993c2569205801d4eb2c8ec00041901cf28e568f46c597234cce3900395a8691b000080103da5a4244b239b300048f41e1656c684c03175246f30058946400, 0x20040f691cb19a40b6a0d8ee690734e7ae86d8e0571b24935df2c98cc83327888610d2b0580008011d8580f691cb1864d22cb4cee67723681c5e05b9d7e2710546a956abd60072c, 0x7f5117a933408d6e320000456198d00c5d301580003369583c5d1a158000807b483064396302c6ebf0c22816008a455181800010023903da5a40b568ac1c251b398b0d37219c1600, 0x3403400132a04c0004008f52c07b4b49e4bc018b9f638000100207b4b4816ba4b238562507ca006cf192766520498c800010202d749603da5a48e158941f2801b3c32a7b0c640a9e, 0x2a3941a0000812bb1a0380ddc1f690b9269b0a49a6f445082c000403da5a40b5d2591c2b128ca080d03800080103da5a40b5d2591c2b12a9c700d3cd86355d018b9f6618884da8e5, 0x1c59dc1f690ac4a0d5d2b1442d568449a0d0000408078d00ddc1f690ac4b041745aba0d53ab4da89a203400010201e34037707da42b12d745d1605ce25e0da213496e8068000231, 0xf26e6870290cd461000010032801aea005b08118200000810261f69095740d561b4225726b65cc5b21c9c385124d0822000081174079600e2cee562885aad089342600008100f1a, 0xaa082a2110001174100887020000e8d8b2d37219c3800008102610b4b484a077700d746b9b0463646730d89653a1844001e4dcd0e05219a8c22000081174133587da42508cd8211b, 0x8b1b6221a4899c42b60d00002079600ddc759bb9d40599c35cd21a000117413358415a111406a00ac08000021a4dc18bc85973f0061a000115aba03832d224632baaa8a0b0606e27, 0x403b95a1f223485d1e981fc341c9739cb249743f92623342dc1a0000810200d4ac1100ad224b006077707da42e98478fe1a48a6c431c5b4bccc9e7f07000010201e58037707da4ad, 0x7406800b7521083a00008341f349400c0e250ccc6481a4e8aa64054991246f0739b880b60e000020d07ca006109acc9429ea206800074985247445084000010201c1a104acb20803, 0x7c0022280e000020a020341e199b09600070d07c38ad1422a127c2f3d0340005244ce215b07c0001020281a0f0ccd84b280181d4e1c48a6c43225b4d6646637074581a7f33c9644, 0x5d0341e199b09650033a87cee677ecd2629e1146c3e002b149ce2200004081a5d1d4380d07ca006fc0fc6f22561107c00010501034ba0683c333612ca006a24f4c83e0000810340d, 0x5d04cc8740786423242b58e4697913d0e0130000414020201c180d07c0251550ccda481a632e8381f16c6cac740f58d2523068000404411197e3baa05aa227100b4000105010381a, 0x53ab55c740b3c90018a489c6e20a8d52aa1c39285eb224c078010d919f838000083c260d0701cac1a48a6e44e85090a461a00004ac0f098341c071139e44400d0000801050341c07, 0x960b8061303d74174426ba0844b8e82c0001020341c130f1914e1a0fa84a5384d82dce4409800020406878c8a70d04c1d3748a6e4b642207c000101010260d0701c18ee01cb01e1a, 0x701e5904018b9dd1e3202c88803f852233748a6e3938740d4841d8e9c53c4c05800020a020340e0e9600ddc641747a081322200ff11500ce709b0a39c984037ad82800008281a0e, 0x382c1e198b490061067911ba803fc441600008280e0b07852451601864260d0706a649378042466e152d820004f276881a00028020b0781c332409901235b6d050000105010260d, 0x9f096793d4d02c0002020300e0d0982d74c68d991dc24088b6aa0700010020a098341c0705a9cc8ee01cb032109886a649334bd416000203416a73201d22677a040000a0084c1a0e, 0x203c33244bc8844a11443a1a7d0980022f54bc89e87008800e47791bd12e110002802079603c33248b4165b390d21504058484020008749cfe10005244e0d00008123b060000e0a, 0x80503c740fc8d2f225b1c02000039c942fd912793a909987c000a03cb033390d26a641e00028422a95850000a00812580f0cc9174103a044272350c8a027b870a0ad63080001401, 0x8c0b40007122407ec4748c400010501c08ba96078e8f2080641e703bbf53c9d99c65346612311bb0a13a0c510c1680078436a89c0001050641e783fc3848000082808ba960641f24, 0x50105a105d4b0320f93c64e89d153ca64fd391de30b6518f890313c43a1a84304055a22188000e0a62425d27a11aa862000501020ba96064281e3a3c85ab6518c6329d993f51e72, 0x280e10960660b2d9c8690a0584a003400050100f2c0cae8202d1889e0b2d9c8690a058489020000081c14049603ce8f212311bb095690d18e98524846b7391a21a271409c0001, 0x13846441350c8c2600008280e1a084b0320f1215844e780900b322742587af2168c5068b02c2c44000501cb2405538074232d2da06d16a974620045231c02d000114ead3a201e424, 0x4d20e04220040e56840f800020a2b064280f91284a52354909d09a81cad081c00050809054c0e56840d000020407a9d5a7479258221f14070220000810212c0786844c484a9d5a7c, 0x384258190784c281e08b10341c4b0f5e4221240c3e61862a4b4d16a844000a0987a581008864341c4b3c8e8145b014cc9e4ebf848000504258130f044321a0e25828a1292a43e05, 0x8c9232964e8a9e532902616c130fa10470e3cab4841d5517020000501054a92404d3501848694ead3104c00072494a5a1a0000414070c83e730374b107a5230c31aa5a09800020a, 0x4140499042581907c92322c08a5975273a159f9633b9c204b78b9e8220005012652c0cc6458107947c22ba939d0220003874807c51c14365c74408a811000041404960641e10, 0x382a58190dce5892b81842621c8f9ed304008c81466516074220000828320f3fa5a481c000040807084c6580f4d045211777c7c26ba4b111bae84010a0b235086c00072f1c20a13, 0x300008aa3a3f026772f45d6ead479520411000280807084c6581908a9d5a5e7e3bce8623e4b67229938180c00008280e04960641e1b9cc0cacc44584574747958cff0d921e02200, 0x84c65819078e8421d9cc0e56c40e3ca3e744c102408655152050d91994b5616984400010501c081098cb0320f030e8433981a2d54115d29c3a4262164a9230e40a1b6179194b4d3, 0xd00008ba53874221b0e2a546762e13154422a12e301c0001036a75d04480525b45cec4926070000403cb60aa75d045641b0001c0c1008aa481178f94889056ea002200008280e04, 0x8114ca93913800160d105242437aa048015209048000403a9d745968aaa0b2d111f90f1d120000f0596a084400a78483c00020040eba4b29e00d907da89e8096919950f54868811c, 0x8294e0c0b03440ba0e0384a2b4b06aaa1e7309146080400004010502c08a7060581a205d0701c2515a5835550907aa2e60eaedc8a913994110381394a6080001dcca97222ccaaa, 0x81c14a75d4165a1b0709457392220066e1429f22e24000100eba538748059550720b2d3f1250f1777c60dc1c000100e0a5396574402945c922a7f4ccd02510ba26e560e0001604, 0xd8ba57330c8cc9b649bb58ca1e00010140753ae85696223583d006cda89e8096b848cca0f00014043b2e8569653d543ce672195ca4213952304b253f83c0003cb4444b8e89c0004, 0x4d47a167f14000160d10554b412a8848000b06881bf0faa96825511380014856d37c288a0cc3c2800050114eba0f09442110db9c9a56264dcd0a19c07800040081c14a75d0781c11]
private def c_0_2 : List Nat := [0x4b00c4a050280016040501c02088b8a83824538302c0d102e83a1e92a584e28620384b308580d174355150520005810020753ae8889604070480c0b034401d0f049b20e08d926e03, 0x6f9ec28000509443371480014010a03c5f2b128866e1400010140153ae829299f8840736088382800050053c2a90504061400010020a0407048b95d45d3c2a0a0a41e1991466832b, 0x12cd80a00050bc532b1400016040501d7496538302c0d10074101c0f0645e29139f216283da2de3103889c0004050040eba4c09172a70a0645f1a9300ce2f17d8a4560e622c8b50b, 0x2800080a53ae84a2108b9c9a2800010020a1229c1e560a09442e713800080a00a9d752b9b0b81c110a000160400828101c122e54e0c0b03440ba0e8780a144b09c500f8b00c220e, 0x5014113306064662f0600016070081014ba53816662e08838569604070480c0b034401d0f09e06141793d42d9a18490d1006000080a0407048a702a846627144ae062ea192d0caa, 0x6800020a07864280c00010020a53ae84a110d80c5c08078668208000284a111708ec938220d543258ccdd20080002808a75d074101c12014182510845ce4c2b1a05338508140007, 0x8f05000040081e660c53ae8231aa1838881a25a7a614211208a50b54a8d165d713c4fe11000285c2ca18480004008280e08060e94eba9c852564f170b0234307151436fa13443ea9, 0x49a4a8f06000080782ab4a47051820000a008100eba538147408060346a1299844064d9803836c49c2c9730b0a4993042928680a006214952a373a2cde65703edae5a0d0012c7f, 0x1a832591aa18393d30a1021048784440fe6278bf0de110000408079980e600e824e112ad82c2c9a089b830fef130846304b4f35e7e7736be41800478356c492eaa422008bca51e0d, 0x9fc5e18b77ea5c2e0d92428f0120002802070883c33369ccac1c74170b020fc7e9dc2200050040e3a088b85812960d41d399b1c942fda107d530f24189cd6a088000e0a008ea672b, 0x54b05d2b824cd120856c149b64088301ab706000020705412582e99a260b2b019dce4f9061b4673f060001433040200007008280a11078666d3981cac1c74170400cf27e514e077, 0x99caca6e9731182e0003a793b330a000020a018ba600d000041404038465904018ba672b44ab60b0b26d90113706278920d47c94fef130d8dad403b9b5f40c002de3072068000807, 0x50a827215000040e0c070342214a185cee7282cb67285302821eaa31228a6d97495c2a140001c280d08a91fa757d05c34e90d9525a170001dd2e62306c000a15120a6a90f8680007, 0x38142212060381a14a10568613383f02f0395cd90caa88128c4e6b5030000a038cd465228ba42e00008280e0c0703429420ad0c230596ce50e3355440966274bf0a2135484c0007, 0x4800154186d00666051a908e1100004140c12cb05c03820141c6da0cfd4033041c270a3453bc470d302dd483e07000020a06096582e01815f2fb3819a6e0e0001e0b2d448340001, 0x8281825964101a2e01815128a048a66e9a1a4e016b62f19a18fb36824000a4846642354c2dc160000828040b06096088a960341c2e0181542709c268461136becd030048dc2d49, 0x6096831901841f931382422e09000041404038304a0596410062e068255a0b4d4dce00829504db6a6982000010202812ad060965904068b806059c590e4542ba91a83536d041600, 0x439fe1401000040e0a02cb60a08078304a2e0801a62214d2a6642c43aaa050a2822a180600028100c12814e809170400cfc989c0ee218bbf5522c5ba907c05000280205041d0320f, 0x30080914010000404260080002020c00c0001020097e02000280e0106094100f0c8160b2d035063203110421d314d242651f]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 480904 1526560 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 959 65 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1526560 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 645792) = true := by decide
private def ptags_1 : List Nat := [0x5e27101800f38b0c00f28b1406c08b, 0x5a671000526710005e4710005a4710, 0x5e2810005ea710005aa71000568710, 0x526810005e4810005a481000564810, 0x5ea810005aa81000568810005a6810, 0x5e4910005a491000564910005e2910, 0x5aa91000568910005a691000526910, 0x5e2618005eb210005ab210005ea910, 0x526618005e4618005a461800564618, 0x5ea618005aa61800568618005a6618, 0x5e4818005a481800564818005e2818, 0x5aa81800568818005a681800526818, 0x5a491800564918005e2918005ea818, 0x568918005a691800526918005e4918, 0x5eb218005ab218005ea918005aa918, 0x5e4520005a452000564520005e2520, 0x5aa52000568520005a652000526520, 0x5a472000564720005e2720005ea520, 0x568720005a672000526720005e4720, 0x564920005e2920005ea720005aa720, 0x5a692000526920005e4920005a4920, 0x5ab220005ea920005aa92000568920, 0x5a462800564628005e2628005eb220, 0x568628005a662800526628005e4628, 0x5a4828005e2828005ea628005aa628, 0x568828005a682800526828005e4828, 0x5eb228005ab228005ea828005aa828, 0x5e4730005a473000564730005e2730, 0x5aa73000568730005a673000526730, 0x5ab238005eb230005ab230005ea730, 0x5ab248005eb240005ab240005eb238, 0xa1062010910620108906201005eb248, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xb4462010ac4620109c4620109446201, 0xa9882010a1882010918820108988201, 0xbcc82010a4882010b9882010b188201, 0x944a2010bd882010bd082010b508201, 0xa48a2010b44a2010ac4a20109c4a201, 0x944c2010bd8a2010bd0a2010bcca201, 0xbd0c2010bccc2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xbcc83010a4883010bda82010b522201, 0x99ca301091ca3010bd883010bd08301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd8a3010bd0a3010bcca301, 0xa48e30109c8e3010b44e3010ac4e301, 0x9ca23010bd8e3010bcce3010acce301, 0x920c4010bda83010ace23010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd0c4010b50c4010bccc4010a48c401, 0xacd04010a49040109c904010bd8c401, 0xbd904010bd104010b5104010bcd0401, 0xa24e50109a4e5010924e5010bda8401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010bcce5010acce5010a48e501, 0xb4525010ac525010bd8e5010bd0e501, 0xbcd25010acd25010a49250109c92501, 0x9ca25010bd925010bd125010b512501, 0xbda85010b5225010ace25010a4a2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd106010b5106010bcd06010acd0601, 0xbcd26010acd26010a49260109c92601, 0x9ca26010bd926010bd126010b512601, 0x8a507010bda86010ace26010a4a2601, 0xaa507010a25070109a5070109250701, 0xac50701094507010ba507010b250701, 0xacd07010a49070109c907010b450701, 0xbd907010bd107010b5107010bcd0701, 0xacd27010a49270109c927010ac52701, 0xace27010a4a270109ca27010b512701, 0xb4528010a4528010bda87010b522701, 0xbcd28010acd28010a49280109c92801, 0x9ca28010bd928010bd128010b512801, 0xbda88010b5228010ace28010a4a2801, 0xb5229010ace29010a4a290109ca2901, 0x240000000c000000040bda8901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x5a400000594000005740000056c, 0x674000005e4000005d4000005bc, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_1_0 : List Nat := [0xc5001808c12e28014ec4624004627b6f1000b60330985c33db0e00a05744186005001829c2802f183c2002800c1960c014ea781106881e8300178b6580080c0ac3808009b538fd4e, 0x53a80467744a35e81c0dcd6683246802bc8d53a1512a0094debf3814ce660a209a34009b511714400516320d043b41000a246e2b17394d97ddcec35e3001379c62c008cc50ec4ac2, 0x3d4c31800860262f22081e24f1b0cce0008dc3081085a3f5068543a2514dadb0f2994e89118d5e22c834dc010608c5410079141800a28c4c01408084520c000904e60a20061a081e, 0x468830d37462a5085a3f5068543a2514dadba35211223c60d51cf115c626012084e25d150dd280e4f8da5c918c0007f0ca75308d40203f21283422d50e894536b6c6a1d788b27012, 0xa150e8945a35231938a6b01838da5cb25c0d9c002954ba652c002e16cc31a00c607d1a20c34dd18a942168fd41a150e894536b6c46357883457388c4c03610994549e976892e7000, 0x42168fd41a150e894536b6e8d489c2294c1f4fa76983c118d5e20d15c62618c3338412b1861ac36e6450022b2ea513d2ed125e30014d60d2f1b2c970369800468830d37461f90941, 0xa2919b64fa548e5c1246802592e06834018646880fc84a0d08b543a25168c6da436e6e8c454e1134ca6d2e592e06a28014d60306962e16cbe9800118d458f19c0011a20c34dd18a9, 0x6a283e1e52aa9253614bd9f432b5de2f36abd91af915be9cafd22bf824e3807e058250c068001a8a0fa491b36a50a49ef6468003e1e52aa92540a0d0a098a3f21286a3790f68819, 0x8a43010070e06e3aa0005001aa08229d4c7e44a286b258486833349313c24920ebd2186e5000191062323400c87b0d49f31990642c000f2341b40a0d0a087e4250e8945a35201a00, 0x468b2594a31e2124143736c1714860200e1c0dc75f4001a875e3097a430dc6e0051a90aa0003680a7531f9128a8223458a0962800140820354ea6421f9128a318b140db23248280b, 0x5329e863ca205941455cc10120a90a8001407d230fc84a0d0a8744502a81a891e3094e8a164b29463c4248286e6d82e181b9a9f06f2550002807e425068543a2281540d53a99128a, 0x4f8f51a0098cc832a30029d521e4e8014c1f0f29546a02fa653a3d4c801369f1ea80008a06a826cfa643d865785329c2c7f294c6641906800532c971edf40006a2a8141a1224fc84, 0xbadbeec8d4c8425b2f08bb02c004d99cc8ec760014c990fa493200b85dee372468026c8a643d8656bbc5a9329d0b2342c00453208d787b034208d9845c12a33e94a18d93f9a43e9b, 0xa01f9329d082350941a150e888c82515554a610ba6063c42483e14448b0dcdb05c3037269a8d184006130076c2005025b2f08a305c2b60234000d454d82c29afdb2db73af276e96e, 0x42275321046b083c1144cc0c62c491bb104651b6c6a0d0005a80c20f224789d5c8241521370001a1645500fc994e8411a846104660630f22458143736c170c0e06e6a2c000342c8a, 0x687906a20a1b8006e0f0348d51b05414c3d4402e400803c843c000f03566169b0f69e98531b0581c6c824152237000381b9a870004f51b8cfa2c00500fc841e858008a0685a807e, 0x1ed42b151acd488d5aa9d6ea84faac3aac1cab900cac42e9714a16005381a83440f4189d05281304047174b8a50e0029c0d0f20cdc1c86024140b91028014e06879061d0e070014e, 0xecd61656083405800a703418160fa993a0aa826d315135919dc2c59c38801432a38ba5c81a4484ce08072181b3e4983c00068313a099144cf01c005381a0c4e82a095c41a214016, 0x380651cf82418122ff390b0014e068302c1f532743c3d59918172003c7c928e380b0241485bd8321b27ccc3c00a70343c3d5991818160fa993a0b9001e420a8f9251c6f4892e181b, 0x53274150416048210c8a344361d03cd5b10e94150dad5415448237a82d4b42c000799016068313b301606c3b2a160001a0c0b07d4c9d0541218d93d1a5365a59bc0db2003c863f0b, 0x58160d0627413223c2cc24140f82a5c634da60cb1216244e8727c8b0003f25b3858000f03418160fa993a0a1602417228745c3a12083d1a3153a12d2212005383cc8068302c1f, 0xfa993a120a430370b03c801504b95c6281d9a9f24d3232a60c770b6a36df6e058029c12068302c1f5327415040482e44b33c47ee57116040390b3286436989998ee16d46dbedc09, 0x439598cd013108a902773a0b40a00058241404c303a0d0627437350f02816ea0e318acd54110c72b1058001a0c4e858241404c30361d05ba9e735302c4722661870014e048341816, 0xd8766a0b084500ed8050718c5621b54120005034189d0b04828098606c3ea60584228076c0766a7c30409fc770e0001a0c0b07d4c9d05840241404c303a1b9a8781504588e55cc3, 0x2c915b78927582400a05835528f0d3a0bcf208999a40b00580140785c6e421002be5227206802c00a4724c0f1b909bc10910580012a8050001a0c04824009d0b07d4c1e09050130c, 0x69c981e1d00354961c05250081c0035496f4040580f0b083e5a2ce3903d4a830d8e838000486c3600c322d42200d8015296020580183190e81a1200025160d0010de9353e15a64d5, 0x5871cc7c3ecd41600361ade01c003d0860b3e95e64d52b16088da26e0c141256870fe930ec51f24b392b202240580021269484456870e801e87d9904906ad0e4503a6616ac03800, 0xa762c7a0004a84580041a484623005387a2b003d0fa7c0595488d522b6c3a4eb0480141e90c340ea947844e2f90f801aadb0ed8014084aa443272743c8ce1069078014e2307400f4, 0xa7548a800a75448c007a1f4a07c2abadb42b6a9344640020330c9211800560a1616990920798e5b2c082a500081c0b57a40000ade87f470cc460416034b43d644e8c73b884f04600, 0x48864e46f7e970005536115acd52b161b4232a010198649150007816100b48e819bca800a7a6d30051180016f43e1f43eeb119b29f504c39058462a55ead532e5503e00a7554b800, 0xd8a5ec030007de80b2a951b6f075959aa1d2711ac12088540145c8fb5a120753aa51e1a071c5d0d27900c06006db543b60053acb9215901c72a754a3c0c1a38a22001b2e0001095, 0x650908c00a75c0b8006b08dab208812c10160ca8dca1223168c6c82a00106b3780191c6f3841d945e230003ef405954066b22359aa456d9e43b6090440141e9081d4e80030e1100d, 0x36acc741b2000190922e8e8240dba0a6e65e003695ab7598e00cbd470b8def52e800580a2016926c851840c65db6a36dc400053ade5d0035846d5258202c1951b9424ad56118b4cc, 0x258202c0751c7c24ad59ab0dacc650902c0005369aaf42e12c10164fa8c24ad59ab00c8e379c20eca12170002c7a452405e36acc741b2e000580a6d3d1ac232a5cae25c23450805e, 0x131c0dd3c10000590b07c00581f354860b8611c98dd0b000a0557302c00f4059543e032bb54ac58223689a16018002d78c185800da7a0285840361702d1a0ca0070365e85800d5, 0x31134e8cd09001b5840500daa4d861f4b6d61184946a75481424006d430fad611e101483568e01a3d9cce8a8469dc517b3c2e8b4c6d311800b61c64980b60021870810c3e955cc47, 0x2c915e060649dced07058008e0305859aa5686134246066324ee0b003c1c06239b30240001b6824581f35486f00598a18cd3a02c0003093a4866080b24ec1200368061221955e10c, 0x86131ba783cc8880002ab98f87d9a848000b21870810c2aba5cc7c05800161f0188cc0ef780acc4d5642488c768195a18122682c008e6203c8c000b32446003b9da0e160000c8e0b, 0x781740b60330829143d83e0004a403c0004a0416000187c1661222458e4011b54c04523c30aeea6d876c1200507823213881de4a70d03a06c43b80c0073273848e00059ac8612, 0x6287c140b3089d0eb23a16cb80008022285b0000c3c0b0e3b48e262a43046cc838acc2f02b8008e38731f0fb352a001683b1e30c8e00058785062300996c400007816623a8a16623, 0x1388c000311c303c62058a166882b87c1520909280ed053aa42206869f072d65b9acae000187c141e0595cc0c54785a0a10681720ecb310a046b38a1b496079095c00030f15cc08f, 0x839844ec3591d218387f408fa570007816601311cb8001180c3c0b2041cc0265b15c001e059844eb720000061f050781677310a04688599020a6d9015c10a903c7c0c8e249215c91, 0x2e0703e000182c3c1f0508cae3c2e9b0d61c3041c4eb2439d0110c8a0e822f6813ac701a60b5c52669780c00030595c78230f1715e85839844eb243814ba001180c3c0b2b9b0b816, 0x780acd4c820000066821b14c0230000c3c1f11988d507643f0c22b343bc3e000f07c2c0311c1c5040343edf07a1180006f05b1a45efb200003c0330901e028189a0c0fc118003c60, 0x42818c000261e5ba5e0000cd0432e33cf47b9817400592c354b800119003e0336114d4c82d3b4d0436995c015d16100001f0188c3847200985e6930bec460078100c4400000c38ed, 0x1dcd21b290aa9802105ebdc4a0100321a86978188b55d5085000136a050d483750d42600099a504e91a04c0085579992e060c36e1c6a330000a176d434d26600582400a0419400af, 0x1aab87681263c0d2c711061388e0085402002c1647cd521b98ccd84124444349acd1d2520a9a538a66a4a40e103daf5ee250a80030521aa0ca4006c1ecd4ea780d4d2ae59b1c4434, 0x691a8620c442cc145e300ed041386c58341511800151c7f81cbea772ba030150003014080e00ccb1c0e804a6365604c00ed731982614353a86a014180400d56c398cc1376850d4ea, 0x668884600054362c4c0a86434a90d8003e0b2ebc006692231cc2400e06c18b311830000a381b63ed68f1300ea75485ccb0d118003e572e88de01f0000c384717950461f3491260c7, 0x103e0b2e871e044019a5a41297cc18e61068a510b35b074c05e11465040c09ba83604005389e0c0007c165d78110066969030381297cc18e6100a48081b069bc52af1181000ae, 0x302d8140401bc0d244639ec8cf12c970a00157178690d09aa420197bc70e4010007c165d7800cd24463984393097b48f612c28281a0414b1110b35b164bc010d84d52198e3fce404, 0x349118e610e2216660008895c820e938cb2086c8434070aa9cf8066b00400b34407c1a0a05975e044019a438016a1643a4e475aa4006b5b75ac0c03cad5217008003e0b2e87110b3, 0x9d4ec14042c8483a13b527ad610193e9ec120007c1a033482c88c730900405d0e1803a4e115a9056b328ca22f61484c00db065e7037ac14f4533e8c4fcdeaf09000141f05975e003, 0x8007b3a9ddce7908baddc26130053aec13000043e0b2ebc006692231cc2400e3b41a3d9d4ec24133d8a6790f889bc24000485026000f834165d7800cd24463984800110071da3d, 0x250c030061c061f0597438ed068047a45354e5905a00800081f05975e003349118e6120071da0a068f6753b00880241314b51ec590623af37a0ecf5c3189f4fd5e05548400f15, 0x6007416db1d4cc6d340d0dd180d0061c140a000af120b0000406051e320501e20080dac16d8e9b2f417b4e2e4c048000803c38ad905a140b00a00c38040804000253404000040603, 0x280179223c06c000ac3b6ce7073a38a301b03a9d49800c06001156f99c36000080db21e7a1642a2f5593179223c05401308b9e898cf0a8029d7e0a0029d7c0900008030561c78c1, 0x6848294b550b04c1682814000a970b51a140053a88120053a860d000130e3d14ce42609000100387018f00a090e82c1adbbce047a3abde0a72d909082fa14bf85431220d9d04d07, 0x2da812151edae7232103d80a000261c06051e50583420684a8a2c1305a0a150000f0e04028f06209a0a2580c1a1534280da584a8b49a38240004c380c780518826828960306854d, 0x80bd22f93908c00031305870fe3e9f26a22000170e0a5987d4e798fc780e20005a4381f0001510b303070014eb406c014eb18600187020f67213318242a00020acb4c8048030e04, 0x178c2522d000280a10948b8ceac7810452000082806d9110e2171d080bdf314390a00004c380414030a8f67213b0daac56b0c592cb66b386c3e20539fe40d9038e0451f90c2cca48, 0x3f89a0e275bab87e340000c70220f0c637092603cb87f19000fa7c9a8c400050080d90886c8e05a1c07c24fa7c9a8b401870282802036c8883c38539fcb05c57334722803b785314, 0x168006c792644c5a0002014061559a207b393008c3a6d640b4f2321a0d43cf4178da264c11800b8cf1b0000605642204c16839184eb7570fc6a000181510c816accf232301ec1ef4, 0x879e8561c090210b9481ccede12000060a02879e8561c451f2078e8a097075609048000280f0e0a0f161662d17bd070332b42438795384228ce0392e3a2d00004062d6c8e06726, 0x8c09a0531200014100cc4a3a07190030e0a869ec1ea714065e71d0801da0dc210b4000193b9cce28000170e03640ed5cb759a203c2d3d83de8a719958487926b5a1a6412000060a, 0x9ab8486db0daac56b0c592cb66b386c3e2053b664038198880e1e8d960e08e140000a0101e1c143b572dd6688640904c221a88599076c918e8792c358a30d16be05e281929d5252, 0x280d863b2e2ac3000028130e01018282ab31ece426231d8a03b61b558ad61806592cb66b386c3e2053b6640381101e6a1e85c84ac2f2da082600028130e0101828463b0aacc7b39, 0x90320da200002a69350607c0f0b8dc742020100001408489bce4f17c9ecf4d41000008010284d5a155b30d663d9cc81bc6d20b3558ca1287c00050184c30c31d8556679262f03600, 0x53aa4181c8483c1cc8869b4ca200004c3c181015440000181426c31c8787615598c66935062b44079262f0400002014060a9a4d4181e09b0c761559a207b3910160fe1c5e4240e0f, 0x118714e7f2c07d22070447418000280c14019a4d41813618804ef5180ec2abc848880ede8a0a44600c3a9d520e1100008050080f0e136185566881ece43c180db647255100c66935, 0x569e460b66f450822e5606c01870181414010985566c31d870fe4956a9cf22013bd4601803b7a28290c000150b8e920b6910c0000a03c382826c31c8804e3b0a860365518cd26a0c, 0x1d9816c1c539fc92ad0c064361f1734004e8119f5b52532008000a2402122230000c0a040985566c31d870fe4956a20c0b6562d4041f0053804020000c02050985566c31d870fe49, 0x3aaf20e730100008050184d8620138ec2ab31ece472f51803004bc0c479766d1741e2873010000a03c3829863003aa5001125340300001e1c0a0a0203026c31009c72f51805510b3, 0x5552c292d1784c0187018b04c16828480002c3831134d60b00f40e0a41296aa06800180409030000c0203418000661c0542060000587a08300005018042ab309b0c762013809b279, 0x68ed18c308c2a242a1103a28199a02d5c1513086028e3a16164d032109b80d0000c543b0f3d09a3359358c8150002805878f3001b12088b9180d0061c180201a2570c0608369a12, 0x280a02018070e0d1da3022085fae83a0784cb066d9071b4ea2c038000605020ed86246418c1c00c3808060a1d83518085904454223201dad1d198664e070000b0e0a02014071e, 0x420d7e0f36b202a00c3830080a02808063b6184a8a0d462cd7e2b040397d2f0a0bc260002810da5a5983400030282819870104c76074630c34110942a8a085f874da0e964b85407, 0xa2834261d074bc5e0897424203353b65e8177ac34e801000300587050100ac3095151807974bc2810538561b240402d7c833683d90080061c040c020280ac309515181a0bcc6340b, 0x95143a08068380c00c380814895381d1a1004000072e960a80e00008100a1c030ad06060061c18020181c02895c301834d092aa972f0a0bc020001014180a01e1c02071da318612, 0x4482c000705031540a0001c1945050000c120380002026081800030161c0c0505004083b09a3186bf08848f065038341c0100020082b020000c055982001870100c0a0c0322476c3, 0x10100c0c2f00800040a9680800020202c1e02000100a83020000e0804808000a008080c1400800020260004000a0652c1400058069a0c000040587]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 645792 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 360 42 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 645792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1822496) = true := by decide
private def ptags_2 : List Nat := [0x566710005e4710005a4710005e2710, 0x5ea710005aa71000568710005e6710, 0x5e4810005a4810005e2810005a2810, 0x5ea810005aa810005e681000566810, 0x526910005e4910005a4910005e2910, 0x5ed110005aa910005e691000566910, 0x5ed510005eb31000569310005ed210, 0x5e4618005a4618005e2618005a2618, 0x5ea618005aa618005e661800566618, 0x566818005e4818005e2818005a2818, 0x5ea818005aa81800568818005e6818, 0x5e4918005a4918005e2918005a2918, 0x568918005e69180056691800526918, 0x5ed218005ed118005ea918005aa918, 0x5e2520005a2520005eb31800569318, 0x56652000526520005e4520005a4520, 0x5a2720005ea520005aa520005e6520, 0x526720005e4720005a4720005e2720, 0x5a4920005e2920005a292000566720, 0x5aa920005e692000566920005e4920, 0x5eb32000569320005ed120005ea920, 0x5a4628005e2628005a2628005ed520, 0x5e66280056662800526628005e4628, 0x5a4828005e2828005a282800568628, 0x568828005e682800566828005e4828, 0x5ed228005ed128005ea828005aa828, 0x5e2730005a2730005eb32800569328, 0x5e673000566730005e4730005a4730, 0x5ed230005ed130005ea730005aa730, 0x5ed238005ed138005eb33000569330, 0x5ed240005ed140005eb33800569338, 0x5ed148005ed540005eb34000569340, 0x5ed548005eb34800569348005ed248, 0xb1062010a9062010990620108906201, 0xa94620109946201089462010b906201, 0xb4c62010ac462010b9462010b146201, 0xa988201089882010bd062010b506201, 0xb5082010b4c82010b9882010b188201, 0xac4a2010a44a20109c4a2010bd08201, 0xac4c2010a44c20109c4c2010b4ca201, 0xa4a220109ca22010b50c2010b4cc201, 0xb4c83010ac8830109c883010aca2201, 0xb1ca3010a9ca301091ca3010bd08301, 0xac4e3010bd0a3010b4ca3010b9ca301, 0x9ca23010b4ce3010ac8e30109c8e301, 0x9a0c4010920c4010aca23010a4a2301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xac9040109c904010bd0c4010b4cc401, 0xb24e5010aa4e50109a4e5010b4d0401, 0x9c525010b50e5010b4ce5010ba4e501, 0xb4d25010ac925010ac525010a452501, 0xaca25010a4a250109ca25010bd12501, 0xb2506010aa506010925060108a50601, 0xac5260109c526010b4d06010ba50601, 0xa4a260109ca26010b5126010b4d2601, 0xa25070109a50701092507010aca2601, 0x9c507010ba507010b2507010aa50701, 0xb4d27010b4d07010ac9070109c90701, 0xac928010aca27010a4a270109ca2701, 0xa4a280109ca28010bd128010b4d2801, 0xaca29010a4a290109ca29010aca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x774000005fc000005ec000005dc, 0x9a4000009940000089c00000894, 0xcdc00000cd400000bb4000009ac, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe9400000e8c00000e7c00000e6c, 0xefc00000ef4]
private def c_2_0 : List Nat := [0x6e0016b064528d6819019e54a6c521d12a3b622b0942f5b36c00f4793cd04b6001112a6b3a2914a006db71ba7552001d2ea759e4f20051a914a1a51801eb0c42ad400b45aad872b4, 0x85a554a3b6233800b54041946b46e2254838181cda4d405a111a8400291a47330255023b420019ccf681a502004020508f4400016b064541e1109852d1b6dc5242cd8dd002252c20, 0x83228ce3c2928d68d44a80816193cb791c771838d08003a1cd48730041914a35a2edbae340210321367290407456964cecf41859969d3519c00cc6c9719e005ac191507844261473, 0x51ad0ce3c4235496b6098c11c67002d60c8a338f0a5078442614a35a1cd2a1947081488485b2d008400355c66c658016a67292560c8a51b51080b62178fa84003bde0f13e9f400b5, 0x2d60c8a51b8958121da21d200061ecfef168000f0773cb3c00675a2019c27181f5bcd23db51c46d67000cf0651ab51c0309831bcce002d4cf064528cbe3c3ea581884002d60c8a, 0x3d8e20ca35b379a47801b89b84a23a2058ec6005ca88f540e82e005aad0ce276941946de01b708a783e9ecfc2c73ac0f42c002d508ce62b3ccf0651ad0f2454b031a0de710bdd2ea, 0x52348ae306285c00b51619e0c8a51ab4be3c3ea241838002d42f064541e1109852d1b6dd1e1151d0b10290580033c1946b4423398acf7500d1c271c05cfae93d85c00b533ad04e7d, 0x313b4ce000bc86452335b61c271238002e2e5b13460511b29c70000bad44c7d8d47a3f1951c803c0c172598a3c30a0458001385d6af7138002eb57b09c00b483228ce17160e04027, 0x37b0cca5b57210001713c86452367b8ce66b2c2edf0a05713d385b6b9e000b50b89d9e2c718b96c3090a8c6f2291911100255201a87335aed48f82696070d86511ce2b21d2995c4f, 0x92c9a4f2894cac172c402fd506219b3108005a85cce37678b1c62e90c8a46444403d460b012d8612d974924b2693ca2532b962dd54361d2996278422ec3c24501e000802a13d28d9, 0x678b1c62e90a8c6f229191110025b0c0f0b296cba49259349e51299599c172c5383c3ca03b35d7a3324ac51e005a85cce37678b1c62e90c8a46444403cf08c32a8c04b6184b65d24, 0x3ad8612d974924b2693ca2532b96300e61e501d9aebd199256284002d42ecf1638c5d21518de45232222004b6184b65d2492c9a4f2894cacce0b961e14e842a2ece68f3c0016a17, 0x1bb3c58e3172da4322968c147239711248889280a4d27944a6566705cb0f0e66001d08bb1c151a6475eaa0de3a19a31845b180016a171bb3c58e317486452322221466705808f0e6, 0x339cc52d5400b9c4b690cb4704d972f0bc58408a400171baa04c293eb04f829002d42e521baa174bd110e1aa263e1f4ce000b8dc60ac170e0672196cb8bcca64194b6d31c0002eb5, 0x43a5048d5174865b2e2f0253865048016a171b949100f049f63c0b5193400b50b8a4a8372922060ac04979470e05c3d8045718b89ab604801c4ba401cdaa38002d42e521b8c158a8, 0x148002e2704899761e7c4606e305628138242121c52000b8244c7d8d47a32a30f0312c26002d42e37182b0a409130b0fb1a8f114f9198e2e8ad1d048016a1714950a437182b0704d, 0x6c328e4762138daebd19925662c0005c4eb504899761e7c20548201b8c158e21c1287a2953908a0ca148016a1718098702971025761e8c28c94b609201c6371d09166906c1c02ad7, 0x8c43a1f198d3e9f8fe7fa9041018140e0905590b09aa02b089ae9e0a934001704899761e520806037532cc92560005c12265d878e47671b5d064d0005c4e09132ec3cf8398dc60ac, 0x8b1347b17441b824e31620db2c82f08956a8200b00017048997673180ddd0d924889505e0005c4e2904899761e7c0dc60ac650b0cae1160016a270b8dc60ac04899761e7c2045260, 0x58a80449e06b4c9a15253a044001385c6e30560244cbb0f3e102688c28ce6880917906820ab35b49e4d1689a000b89d6a09132ec3cf88c43a1f1088a0546a4398dc60ac5b44e2915, 0x182b012265d879f0811498148e1730d8dce3160004e17180dc443a598244cbb0f3e102ac2b1247aa8160004e175a8dc60ac04899761e7c204526052082302c1738cdcde591e8e4e5, 0x104606e30560e848b3502e41e65442407a1b0d0114c9948b0c90341538048000b89c5209132ec3cf840a9041181b8c158221d091402c07a21203d0d8694c992988800270b8b04437, 0x44a387c20003e0ae1e0005c4e37182b012265d9cc3ca48c3e040a3408a4442443a9c7a880c83d72764f2f434994da7c7e5d559c808e359b0866090005c4e22148244cbb0f3e102a4, 0x5a8242e734a949126e041e5560136196328d8d09452003cc6c06a3130004e1e2e4353424002d412735c9d84495509483689110016a27049cc3889471483cba40c3440a36002c4400, 0x1480012b544a38790d51a04400f05b001e0004ad50e7311090380f44ae8a424002d4122739a54a4890da8448ad679c010ab13004d8a47c0a534e7310900027048a55a1e2ca045200, 0x22ab458005a8242e894714878811029c5295440743ea4148016a0944a3878811029e0068290910e0f5d0a4c2b76007cccac5581c52005a89ca4ba86c3a1e386a9ac96fa7e345fcff, 0x18149761019be0761d468c000b586c39470f0634088c07112898b6198002e275aa1c521b0e09110970ea9230f84f2061c9a2c43c58bb082e4ea5b4faf956061f9c58e30002d41241, 0x638d40ce103000131b1328d5a0c2f9f4600013825f01e56898d829000256a2743890521c0d8c12aa1292ec20b919be1f23b7da74b6ab041bd5a632fbf5c8240009d6a17438a43824, 0x138256a3b2922452bb181115824620d5f0f97dbf4bead12829460c252d898c03f39cf4c30281928d610a2cb606000256a524487036a11da751a245d841727510a897c861f8c088c4, 0x19800d6a48c24c3e44440cc004c17a205e005a8240d0d8743e21112228ca48919b40207e7127128e72519a24ad02a693c5b0e00012275a85ca4897c0ec52bb1811158060e8180017, 0x2922566b112c0002e25b1280200098645e331b1e5a0d571b2cee015224d88744a8f47681008000636719ecfef11b000060c718d800d4710ccf31b369194888858750a8a83c22130a, 0x4f1c00239142bdbe691930c2c001385d6a09034361d0f8cc69f4fc7f3fd465244a0438bb521655a033991032244e250ec7250814023957974d29f610c82c1470bb8c816000242eb5, 0x11045ec2e7b8bdf01e5680cd879088016a1940c3a1ea5621a0c0ad6f00c5e007a3c90622002d44e170494838bb034361d0f2228d02891229232fa2cc69f8ad7f00dfe160d888109a, 0x11a91f0a05c9b436103ca692ebb1605800170309146194aa203a23502e4202b1c06000170c4612a880e85800095a85ca489034361ca387c4089110e2ec2d1265929c411030016a13, 0x1189540b90c354c27e33305ca414e86808924c30c54342438030000b8256ab90b239123c86a82331a032204a813420096d841bb5980d20a5c30000b89c0c240b28c30194aa20e61d, 0x8d204b2681208c4aa05c81c34d54012db08376b301a2820a181a0004ad42c8e448f21aa340818c27e3337982c309105da9a0a86800b50b8242c8e448f21b198d2054859340184888, 0x521b4308e1e204d0061203c0e1c5cb8506cc6b90442a80e00012800b2240c240e13d50c11407000b5048591c891e204d006123b5982820aa038000485d6aa4368602c8e448f21b19, 0x5e80800095a85c2c8e448f21b198d2054859101b4300d6a984f6c0332700e1a0380012b5068591c891e204d10d12200961c4e250d4ae660c8424f23ae0500d002d412164492d000d, 0x6000800095a8591c891e4361d0f884448aa30300a246b25a5574e3059ecfa02000256a170b239123c86a8d02680309149192cc680e955d008160f129edbc9c4a354246a57330424f, 0x2610a00065681480692da995ec96b8c40c00632740a050002404ba2115512e228198d4e163274de0e6b01800095a85c481644a38788186c3840688791404c4562006a2d71b28c266, 0x28005d032030004e09012d630a37c20548066a9651c194ab8c84c40294094696c26d927650b5c28070005c4eb50102630f88743e331a7d3f1fcff519ed74e22a94094896c2d99419, 0x5d164f6bb6a92ca24365018002704be103185181900e2621a0c08e5680c26de030002e275a82404068c3e21d0f8cc69f4fc7f3fd02a352355c65937238329503a7036084f2ad8670, 0x138259ead7c2040ee330a900c6d8c271406638b981600138259ead52018da738c28df00744aec18136f01c00b50112ca2436501c0017138256a028c3e21d0f40c6634a40333c88ad, 0x101a30f88743d03198d2919e4436ab40ee33d984160d44951827e31b9934710234d8415020016a270480a30a30cb3d5af84081dc66152018db0e8791036104d25dcc6324b941a00, 0x6246146ac16ad8247340356331a12a68d4636539ca0354baac920b0005c4eb5013e102a40316008c48c28d582d5b048e6806ac6634252915086c14ba7194630ab200e000b89d6a09, 0x4035418d86516c809e5f83816000b89c12f840a900c58022b1882d5b1cd00d58c46634253081d120b0d83938e7331a9900d60afc9807000089c4970834001713809f08152018b004, 0x31ccb004622b1002d0fb556c1203a395a0c0280c16501aac8107a4e394800e4b81000095a85c4e028c28df08152018b004563105b0e87c4223138a4562c07472b407175b0480a73, 0x2439470f88446240603b2d004b44aec2206001ecf87d0380008b586c3a1f1088c480c44253880c005a8102e0986c3a1ea340ae8d61d56220d0194701800270b82404a48c3e14681, 0x7e848001102019f6110001808277c844000f0302c601000034128907800120b032d4788e568c08a0d000240cb505a395a29132ec8a0b0009d6a060f0f1760b004340c060005c12b5, 0x92868001a0b842481a0006415220d0002e155a8605a4a4406400160786430000528c2c000903c160a05000280771054000b0381c001367850001304ab426000902c0c5f098002011, 0x440740e0005032580a00028320395828000a01ca832000505833290500018036f06400160784c0603000581e0b06030001a05066500a000696a1293868001a0b8424c1a000696a12, 0x29000a0005064160c0185430040784c0abf531f81ce669a84105b10a3008000304c300f0a0140a000d05c081d020000c14560680007032d476060001c2a022805400070c0102eba, 0xa01010e40200010241aa90100008022980800060400c24140b01c02010002024107f820001008849fc0800018267a0300010054601400060983c1008000142ac3030000802]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 1822496 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 202 47 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1822496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1303712) = true := by decide
private def ptags_3 : List Nat := [0x5e671000526710005e4710005e2710, 0x5e2810005ec710005aa710005a8710, 0x5e681000526810005e481000564810, 0x564910005e2910005ec810005a8810, 0x5a8910005e691000526910005e4910, 0x5e2618005a2618005ec910005aa910, 0x5e661800526618005e461800564618, 0x5a2818005ec618005aa618005a8618, 0x526818005e481800564818005e2818, 0x5ec818005aa818005a8818005e6818, 0x526918005e491800564918005e2918, 0x5ed118005aa918005a8918005e6918, 0x526520005e4520005e2520005a2520, 0x5e472000564720005e2720005e6520, 0x5e2920005a2920005aa720005e6720, 0x5a2628005ed120005e6920005e4920, 0x526628005e462800564628005e2628, 0x5ec628005aa628005a8628005e6628, 0x5e482800564828005e2828005a2828, 0x5aa828005a8828005e682800526828, 0x5e2730005a2730005ed128005ec828, 0x5e673000526730005e473000564730, 0x5ed130005ec730005aa730005a8730, 0x8906201005ed148005ed140005ed138, 0x89462010b9062010b10620109106201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0x944a2010b4882010b9882010b188201, 0xbd0a2010b4ca2010b48a20109c4a201, 0xa44c20109c4c2010944c2010bd4a201, 0x9ca22010b4cc2010b48c2010ac4c201, 0xb4c83010b4883010ace22010a4a2201, 0xb1ca3010a9ca301099ca301091ca301, 0xbd0a3010b4ca3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010bd4a301, 0xbd0e3010b4ce3010b48e3010ac4e301, 0xace23010a4a230109ca23010bd4e301, 0x920c4010bd683010b4e43010ad22301, 0xba0c4010b20c4010aa0c40109a0c401, 0xb4e44010b4d04010b4904010b48c401, 0xbd0e5010ba4e5010b24e5010bd68401, 0xb4d25010b49250109c525010bd4e501, 0xace250109ca25010bd525010bd12501, 0x8a506010bd685010b4e45010ad22501, 0x9c506010ba506010b25060109a50601, 0xbd106010b4d06010b4906010a450601, 0xb49260109c52601094526010bd50601, 0x9ca26010bd526010bd126010b4d2601, 0xbd686010b4e46010ace26010a4a2601, 0xb25070109a507010925070108a50701, 0xb49070109c50701094507010ba50701, 0xbd127010b4927010bd107010b4d0701, 0xb4e47010ace27010a4a270109ca2701, 0xb4928010a45280109c528010bd68701, 0xa4a280109ca28010bd128010b4d2801, 0xbd688010b4e48010ad228010ace2801, 0xad229010ace29010a4a290109ca2901, 0xc000000040bd689010b4e4901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x56c000005640000055400000204, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0x9ac000009a40000099400000914, 0xaec00000adc00000ac400000ab4, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_3_0 : List Nat := [0x2a1050b5a00060429cac8007f551ed5de47f1856000321b216ae00743a5d553aa0feaa3d180acff56000c86ca3aa800c66619550006337062a6009fb85c5473e1f425520039cc060, 0x1da3b1d00562232921d6400703b10eb000303a1d2ea75bb5e0f1ab562b35a4e56cbd5c2ed74f80205332ac00020319b5d0028d924aae000c154ab845387c25030268563812b600, 0x8c0022d172b1dda8048b000ac586a45c00c03b16004d48b0027f40a0d2293563041e130a85c562d178c466351b8e47442300d579925d47454009647070acc04700056960e0b5775e, 0x783c46c3f8cbc8fe20182790a4c532cd4c009f9807e3d500d47ca653000663d51c64011138444013fa05069149ab1820f098542e3d2091c924b2886c3a21598a9990b188a800bb16, 0x4b04c38bb4b000c6704e5650a5d8b3b8005e76214e070003b818df05130e070001c4f84e0537ddc002ed74f80205331d8009fd028348a4d58c10784c2a170d874422315743a5d8ee, 0x4924cce2d08b8d766e0806c7e3d351e4fe2f0f2c8bc265c0bc00f87dbe54c008aa992c6e4b0027f40a0d2293563041e130a85c361d108f482472492ca1dc214e564611851844567c, 0x8b9e400522290d5cf000070349277000f33f5d9dc26630d0b524b8004fd74c03b044c61c15a48f2009f990c02faad71666e2e97aba7c01029982f003f67e60323d1eaf67ba9ab62b, 0x413c8011631868ac8178bc400f121bc400566a161847721011547531868cf47083c4013f32180f2321b2157079002e174c01587124b800069dc925d8b570009f990f2b8773c10a5d, 0x858020467810026f367d8027e60324d5e8f59a3d9faf7533c5f4fc7c801fb3f30191e8f57b3dd4d52179e6ab5c2ec59e263603043858792512468410a888e6719d024f100070b045, 0x78cda733a9dcf27af47abd9eea67fc06049c37434f87d06359badb098484423722f9ae974a1a8365342aa4baec27a104d10001489872070556ea22994c013e05434005420d69462b, 0x16d38d14f09540fb51788018af87d3f5f8c5004fd2d46305228141a4d0a8b43a2258013f305492c647a3d5f2f67dcd9ef38533c5ff018142e2155ab8ad2c00a925a7e64303e5f738, 0x178027e64300feab5778ac07a2f70b887c2d4a248d0800c84988690ea6cbc275c8bc013f300fd74c11e8ad3a7f498747a009f980c8f47abd9ef48533f5ff01a540a962ba6385c54d, 0x318f524933387176c2600b0ace4712042043211d47a004b0be7e60323d1eaf67bb1630633c86974c060870b0f24a1a1042a22399c674090f4013f30191e8f57b3dd8b55ab8bd70f1, 0x4a1a8365342aa512ec2792c1c72178027e604b191e8f57b3dd8a2f1ea70dc5e250f9d8851e8007c236f8304a681f001246712829be3e004fcc096323d1eaf67bbf54cc5179e6b918, 0x15af07a009f9812c647a3d5ecf7628f5602f2a106b4a3788bc00961ecfcc8607a3d5ecf762ac269357dce6753b9e4f54cff80c085e9c37434f87d06359badb098484622722f9ae97, 0x47258002f79991465f1e9723d21914924d273cbb834b46124926673f8904ade673716a092c9d54447238005e5f79a48ce2d08b94fe003b4a4f2001797c7a920e0b57a3d000bcbe1a, 0x5a2490286129583ec91e82400f330191e8f57b3dc8e090d1d5f054048005ef332478f32193c8a4d243a8008ef34924cce1c4b30cac814515230b46109084de6e1d412090016cb81f, 0x512f59cb52c8740093493ccc06404d50ea1d8c159141d000bd0a5221bc10286572d1844e1215592de5aa44be270eac83a0079980c8f47abd9eef8ad11c00f33202482523abb83443, 0x5030be136cb1c1c044294898723a8005e9c598f03a0079990c009aa11cea1d8c15a2cd10396cb0043d824002f0491c3a7579980c9544294886f0572d184772706592974a17c2624, 0x441489c73030009a4f3981800f330192a8090e831badb0519cfa224ba50d4750181196c7760481ce65f06d68534492ca07201800ea0a062152252261c81c0666a8806146800c002f, 0x1e19064a3aa8fdb6cb118e514a01c05000f3321807c0e14188ca3103001e66004874c954019a0fc7c0536db824348189e85481489c7302b20281573058060005009d8ca278001c06, 0x370f07e390aa6d00c60f0a97e15000fc709e0a80034586005000037999190a224824002f79990c0090e80c0c6e1e0fc6555518504a924588c72ca500e0060017bccc009018740c6e, 0x6230555030c90a088d829693cb21d854002f01979e6641281924230ad70be2b6c0540092799802a362e9b83454602d828160a8003e1c47858002f49251e660323d1eaf67bbe11614, 0x513c086c23ba9c26115e9f4e45a02b543c008c065a2022b1d8320002160ee19000bc06f330191e8f57b3dcbc4a0ad510a0c761f8f8f87d02804777e229a4c666345fc5708840b100, 0x15b94262d340e00028799802a1d341dc3832003e0a82a000bde6600a8740664aa11c335c4297ca4a20f30182762284550bc09965206867090500017bccc80323982a819ae17d0a52, 0xa301828f413c82c443a02dc027112d82c0079980c8f47abd9ee150e80eb82a14071801a49a591c246d0b05cbd1700050f3300543a03323d1eaf67b8e2b8197c150700017bccbe7f, 0x2d87cb85f16871cac2600acb486219094a2b000bc50f3300543a03323d1eaf67bd7054162ebe9f8fe8040834146022c3816003ccc0647a3d5ecf70a874075c150c8702817251241a, 0x49054002f79990c0150e8a02c5f1e97064092d8b890311c0e4f00b02b380a002c9194839001b4c41f1c0005ef3300543a280b0f4be092d87cb82b4921c34c060914b244520b8002f, 0x17bccc803ae17c12602e0542d540f21580c12296550900986cd015000bc2a5c79990075c2f8243e2b4921c34c060914b24452058002f2e3ccc803ae17c1205241250a396cb045a1a, 0x69848aabe6106d2a8c11165349b1d058002f0280de6600e979be5f1e364dc13051f02a001780de6643057078150e9b8940642818002f79990075c2f9802a3daa11c3c765e0442a00, 0x7b8a8335402a492c1c5b858002f0280de660323d1eaf67b874bcdf0a85aa86e11d5604f87d401f8fe0a8002a0501bccc01d2f37c0c647a3d5ecf776029f0673e1f4ec04aeb1d16d1, 0xe3c8d082222a4e8120d801e660320182af47abd9ee2a0cd500a032f37c46924b0716e03003ccc06403055e8f57b3dc5419aa0142c1a0a3019a1c2ea2c2c0079980c8060abd1eaf6, 0x30191ecf7030545419aa00cbe3d0496c06000b00de660320182af47abd9ee2a0cd500a1b4924c38b1600b0acda45098ba8e01801e660320182af47abd9ee2a0cd500a1a0a30182c7, 0x48011c1a0a3011e1c0a00006210f800072c0f00007330d8002cea0c00006150b3a42c0001855d0160000dce150000c30090000c6006000bc062902801e60301801e803018005ef5, 0x54622c000bc2a3b15801366d101240e84150000620100002b2f140002b54108005e039707000158406800090c0643c639585032000a8d828000281812180d87a652b0fb24ba14, 0x6d83400c91704d64bc5414022e03e9e81a0d000bcbe2e000be1e2d000561c2c000be182a00056122100060821a00024325c2a06a5b070e084513010064002a158b164a21001cca20, 0x558cc98981b0005e151e0c800090ca1435070f4ac430a2e0a8582d8890c1a30188cd3a0d000547e310000ea6300002432850d1703d2b83886142a160b6224361914e2ac068309870, 0x958241a1f38178cc6e1884d5633262782600188d49c9f098002a1d068001219428683d2b0686eb1321b18ce0c917045ca13389dc8a090006864c91b10d5635229393236000698045, 0x7375b650052244e2235868008551814280019051460b0004c331e0f4ae0e21850a8582d888241a4c6db709c710602c603119a78a21a360184a870300048264386800038f864001e, 0xd03000050305026198f07a560b1841c430a150b05b110483418713f1f2240a0144db8c64c13420ad5f90804000f4ac0c142e8241a130cc781630760b80aa20d030f80208b3c0a00, 0x9687008000b3ac0800048343d079588614130cc78542c16c440c0b18051d85d0701404dd6d828967c3eabd58046a31c24be2226468a1060dd0627111ac04006d8281c6f308ac46a2, 0xad540c000100c0600018545e060180078290798c0c00014180a00014a808000483404040f9280a6601000120d0101094140c0800a40421940e050000c2e0500008300476cc1de28, 0x280404300080005140100006020201802010000410c9008000531030000805018180a00]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1303712 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 208 53 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1303712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[5,6,2,3,4,0,1],[5,6,3,2,4,0,1]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 626592) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a4710005647101c06c18b, 0x564810005e28100056871000566710, 0x56681000526810005e4810005a4810, 0x5e4910005a49100056491000568810, 0x5eb210005689100056691000526910, 0x564618005e2618005a261800569310, 0x5ea61800526618005e4618005a4618, 0x5e4818005a4818005e2818005a2818, 0x5e2918005a2918005ea81800526818, 0x526918005e4918005a491800564918, 0x5e2520005a252000569318005eb218, 0x5a272000526520005e4520005a4520, 0x56672000526720005e4720005e2720, 0x5e2920005a2920005ea72000568720, 0x5ea9200056692000526920005e4920, 0x5e2628005a262800569320005eb220, 0x526628005e4628005a462800564628, 0x5a2828005ea6280056862800566628, 0x526828005e4828005a4828005e2828, 0x5e2730005a273000569328005eb228, 0x56873000526730005e4730005a4730, 0x569338005eb23800569330005eb230, 0x890620100569348005eb248005eb240, 0xb9062010b1062010a90620109106201, 0x94462010b9462010a94620108946201, 0xb188201089882010ac462010a446201, 0xac4a2010944a2010bd882010b988201, 0x944c2010bd8a2010bd0a2010bcca201, 0xbd8c2010ac4c2010a44c20109c4c201, 0xb5083010b4c83010a4a220109ca2201, 0xa9ca301091ca3010bd883010b548301, 0xbd8a3010b54a3010b9ca3010b1ca301, 0xbd8e3010b54e3010ac4e3010944e301, 0xbda83010bda63010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010920c401, 0xb5104010b4d04010bd8c4010b54c401, 0x8a4e5010bda84010bda64010b550401, 0xba4e5010b24e5010aa4e5010924e501, 0xac525010bd8e5010bd0e50109c8e501, 0x9ca25010b5525010bd125010bcd2501, 0x8a506010bda85010bda65010a4a2501, 0xaa506010a25060109a5060109250601, 0x9c52601094506010ba506010b250601, 0xbd926010b5526010ac526010a452601, 0xbda86010bda66010a4a260109ca2601, 0xba507010b2507010925070108a50701, 0xb5507010a49070109c907010ac50701, 0xa4a270109ca27010bd927010a492701, 0xac52801094528010bda87010bda6701, 0xbda88010bda68010a4a280109ca2801, 0xbda89010bda69010a4a290109ca2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x14c0000013c00000124000000f4, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x89c0000089400000774000005e4, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xdec00000de400000dd400000bb4, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3400000f1c00000f0c00000f04, 0xf6400000f4c00000f4400000f3c, 0xfa400000f9c00000f84]
private def c_4_0 : List Nat := [0x47484011f0a48000753b0563e00461a40e5c66a89471d8f47dbcdf70385c4e327b912ee51b81c001e0b2023e0059ad0891e00289471c8e801249317c70003f240ad16cd00334b85c, 0x82414b90391b8a00b570c09c0de6f81c006903c16405c90a89464e3147a3a303e85a4724918010a861549001052e23144a38ec7860194b8dc4ca591165892300325945b910007e2b, 0x75bb1daee77bc1e4f38a98524933d0f82e79460883c91252958ac6079d4ec0b778006f255b92a4c0016909132500289464e91800d6f58a8021e6188445d69489bb62aee77c440007, 0x215cea7605875de83020010e88153bc00c56302c1600751722d1175bb1daee783c9e715309082c4f933bcf47a003a8b8eb761857c92499e848cb660e8f400188e17cbe0017dd45c, 0x4800fc980b89d0a86108840092498f8b4002e3acc2ec0b940fc0b003a5d5056681c006903ba9d6618b17240ec889b1daee783c9e715919e91cb35a0c06e565bac15e4a12168fcb6, 0x280c1362100414b80b04940609b0e0020a5c8240dc5005ab8604e06f37c12000201cb80b1f8ad9a5a46a2cd10481824a0e2802d5c30270379be0700154fc170e19a3e0952b158c21, 0x3399e21003d8e71f0b2b83800074882c0003955620b00158aab20380008078e82dd2ff10810000403c74385c05885c50070b807e178085816008ea006e160eaa42c006f37c7e00, 0x1f24cf02c1e9b42a723d2a562892b021503c1da7476000a18c8480010d132a9001a10682288c52a9813a0000f63419a3e850dac4847b28809067a003bca029429a000ef150a50c50, 0x2b94906aa7788972bc2408800953dafd80584b1f04a25002c564441d801a0f633884d0668f850563b491dc586336854ca723d06d6242400080a9902801a0f633884d0668f8505679, 0x108ac9c3b214705822521204a903c1318e8f103bc54294288000623e1e63e021a0d8f6ba3f08040008e1385e8f3b9319050311f0f31f010d46c7b5d9f840250010858384c0c44a51, 0x341e4b4668f8500a20111080c7b288090605000acd079210945863372000c364d0180060348684a007b47c2867161b82a7159088ac2200050583d3722410a81e04d3c2200341ec67, 0x46a281020592254a0f110bd96cc1d0d000101c89cc02f002150c1b110000c512930982331000084193d81800d07b19c422b341e4b42c02a2c90a41c26062364101400f6338ada021, 0x7dbf1fb0784c2a170c86845fcf51a038d87320844009c571046800871d4ecc96504422007b19da0051088040002d24d24f6901a8d2201000068b11a880400046accaa35003da3e07, 0xa130009249980d42407b2d983a20801d46c39904720030bddf011502849c6c0a0ec4a60349ec3c24292e06800089d4ec6b38054d87320844009433baddaee78bc9e8a430bddf2fa, 0x1cc7c283e3495472002e1c162b22b1cc7c5000021144e4924c7c3e000c470985c12c9c0075044c24e382c564a52b130e64c003a8c2f77c044731f0a130c0695b0903c525c1380041, 0x3a8225c75bb0c24c212c56456398507ca5449046238172607c00359c0844c003a8b8eb761846238272609a2e36225b0d92eb69b6dc6ead81c9f1183cbe0e003a8225c75bb09850, 0x662c0b655578e4005c75bb060111baf96e4c1a12a4a2000011ed1f8e880680e0e801d4617bbe0b8eb763399ed26a359ae111c8c4704e07261703e1707916890e90d0e8859ad0360e, 0x121bd2e210d00d021d00289463b12001ec67180dd2e1015880005c30b399eeb760c1eed208be1a8376b2ddaebe10040d63408000942d6c365125d6d36db8dd5b0e420243004000cb, 0x470b442d0071306804003d8e65e9206162b22b0b400f6169b0212308001ec6715b424621310905a007b4905263901cc30b1591584800023d8ce0b39c7e40600e0746e20763ac56d0, 0x8fc800e693507444b2219ec0652613046607002c46a433d944a4c2608cc3a007b4823e92499a8d2255881d140844a945e0f65b307407003d81c6b1a04000047b19c3a6990040b51d, 0x901a4200b1287004205fb00b025003d8cc673e20860971b8595c142389400f68f8503a15371c88c14003d8da712287400d07b19c4324120a4586008001ec6702169249308340422d, 0x8b3b222ed773c1e4f38a934d920301a42e0a003d8ce07053ac22ec1001c00f633b40420a3847cc8733306014007b19da02102094e66605842488c0c12414ab05001ec67680840e2b, 0x34a32432024825aad368884cd243402c60104b89987222cb101400180dd2e10001700e0a02101184904b55a6d1109a6406634492425a4713c329713294b21f4882c005c03811d661, 0x258b8d8898fc80861061304304259ad0a6100025cfa230c0009e745800c1eb6080001421058000e5c0500008e9753fe0c2c188e13007000100e0a754148049460100007021701440, 0x382813074a38a10e11fb802000020280e3808389d8eb16025c2cd7048c7e180b87954090006046cb6627cb618001fd0e8815060000a0201c70314c2e058eb30bb5dcf0793ce2a4d, 0x2028203104c3c587e0c4402ecd0f84000040504062a251a6e3c4f0f800080a03840622c3f260130f1fb81c2e372395cd1273c4e29178c4663418323a03000038a44e668dc7c3000, 0x358a80009070380004050c4520004880400002028702700029d82600025a8250001c1211088000eeb0f80012d20c00012d00b80020f80800012077b8400007050242116888240007, 0x5000060b058000e610580016100b8603e11128984e206b0a5700e6b87854a0508b446ef2f9e50803171edb003000107a2e0001014231180070235f0e4a2193d88c00091d8b40007, 0x33ac8ac8a042254a2f4c0c464825fb00b008003d8ce2c02b40422b3347c20981c0f148ae2422c287c0101962b22b04000311b20820000500c1c0e00024480e0002c140a00028082c, 0x41074628a4c03470a75704c1a007b090cd1f33ac4e23503008f8820a0c51498060e14cae0903000f61219a4063042c4321a5982000f61219a406304064348d5a15810007b090cd1f, 0x8f82c000e01820100003998100007014f806000101523028001604020000809028100005683d8ce21158b048660847c10854303036b2068080c8d5a1540a007b090cc720ac80ce7c, 0x80001c0a4c038000e1483800020680d020e00030080a038341a00048341a005128cc63b0c86966b42203400080381c00079001c000e02810fe0c00018100b0100800080582c0007, 0x4800121c0480006100680c00095603400130680c44030004022120285010040984c00090984c00f68f9c95a131427d920f098001a0342850000702028de12000340686088001c27, 0x180818050a0441c040080400070518c0a000301404bd0100008120583c0a00040100a9f020002008058581000098240c54030002009]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 626592 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 205 41 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 626592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1048224) = true := by decide
private def ptags_5 : List Nat := [0x5e6b50005a6b50005e4b50005e2b50, 0x5e4c50005a4c50005e2c50005a2c50, 0x5e9350005eb250005e6c50005a6c50, 0x5a6d58005e4d58005a4d58005e2d58, 0x5e2e58005a2e5800568d58005e6d58, 0x5a8e58005e6e58005e4e58005a4e58, 0x5e9358005a9358005eb258005ab258, 0x5e2f60005a2f60005eb458005ab458, 0x5e6f60005a6f60005e4f60005a4f60, 0x5ab260005a5060005e3060005a3060, 0x5eb460005ab460005e9360005eb260, 0x5e4f68005a4f68005e2f68005a2f68, 0x5a306800568f68005e6f68005a6f68, 0x5a7068005e5068005a5068005e3068, 0x5a9368005eb268005ab268005e7068, 0x5a2f70005eb468005ab468005e9368, 0x5a6f70005e4f70005a4f70005e2f70, 0x5e3070005a3070005a8f70005e6f70, 0x5a9370005eb270005ab270005a5070, 0x5eb278005ab278005eb470005ab470, 0x5eb478005ab478005e9378005a9378, 0x421820003a182005e9380005eb280, 0x539820006a1820006218200052182, 0x4c2020006e1820004c1820005b982, 0x53a820006b282000632820006e202, 0x6e3020004c3020004c2820005ba82, 0x5390a0004b90a000543820004c382, 0x3b28a0006e10a0004c10a0005b90a, 0x5ba8a00053a8a0006b28a0006328a, 0x4c38a0006e30a0004c30a0006e28a, 0x421920003a1920005cb8a0005438a, 0x53992000439920006a19200062192, 0x6e2120004c2120006e1920005b992, 0x43a1a0005cb92000543920004c392, 0x4c39a0006e21a0005ba1a00053a1a, 0x5cba2000543a20005cb9a0005439a, 0x6e32a0005bb2a00053b2a00043b2a, 0x5cbb20005cbaa000543aa0004c3aa, 0x10240000101c0000100400000ff4, 0x11340000112c0000111400001104, 0x13540000134c0000133400001324, 0x1684000016740000165c00001654, 0x17640000169c000016940000168c, 0x17840000177c000017740000176c, 0x187c00001874000017940000178c, 0x18a4000018940000188c00001884, 0x199c0000199400001984]
private def c_5_0 : List Nat := [0x878529bc00040dbc01bd7a1a0d0078791cbd006a690cbc0004b402a8786e0d7e0d000a086e6e0004b67814019d57a800a870a5a700a6a5a500a7a6a600997070, 0xaa0a066b6b00be629d402d5abf00a79db1adbe77a6357eaa0048a6a7a6007048a6009970ab7000aa70a1a67000a79d34475abe00afbeb1b2b1006fafbe000a06, 0x4734257d3400a79da46564ab54a972a51ba2a348009d4835267e1b000da79dbcb1aaadbfaba9a51978791b19000dbcaa19b1adbfbe626b1b73745319000d7a19, 0x5d3f0a0402a86e7e02000c0d5c6a0b5d3f57340a7ea641720a000a08850a00991972a6267e340041207e19000ca70d196a0b48bfadb1af0a08853426770d009d, 0x1f25546b009934487e843db28d3b3f1f25543f006271acadafb0540081802b2c843f003d3f8e3d00994740624800a6417234000401bd7a1a0a000d0c6a5c0bb4, 0x2f31953f000d0c02bc0ab1ad3f7b6b7a4e7e3d8d593b4d8a02004e79824e003d8d593b4e8a4e005a84797a00798d8c3c79006e3aa08a4b79009d9e9f6e0099b2, 0xbc0ab1ad4a7e794e5a54a0884e004b905462424495540025496b54007b6e3d8d3ba08e8a4a5a7ab23f5436256b4a006b846b009c84840099918400999a9b6b00, 0xb4a607a8725a20470700208d543c822000548441577b051f62540043587c2107625400548441209d7b2000969552840043227c5400587c080800020d0c6e577b, 0x37d8b09a61505256a64200b536503008d3d8c209420007f872815004742710315137803004295965142005a47624295965108000d8d8c3c3d4e70087c587e82, 0x964f1097100021238310006f82133d591846730e003a8e3c3f623638096f0e10760b002580812b0900020d0c6a5c640b655d3307000d4e70020c8d8c3d3c0708, 0x5a03700703005ab34808604466974f07007b1f428f1003000c0d024e700307bc0ab1ad0b085a47620e10593d7ea6727784501397150200505274731d15004c46, 0x96236380a090067b90a00b32f31660900b303088d3a8e09622f31660300088d3a36096b09003c3e8e08005a0362080300086b7027496e7ca0080047257b0800, 0xb505a180077eb1bd090b00b3b616176009002c2a87070002b369050682050002b36903095a077b06823d8d0a3b0300898a4d0a00095a704707620700088d3a8e, 0xd0f0300a1800c0d070b0003ad020b3d05a10d07866c29816d120500b3b57eb1bd090d0003ad02b3698d0b0c06b101bd0f0b008da18007b1bd0f0c0003ad02b3, 0x3a79d02b369b51b0605087e19845009970800b345436009000302b32e8430505e97320800b369726301bdb6097e110f5e050002b36903ad05088d0b06b101bd, 0xa2a3a4a7352e7204000308a1a2a3a4bfada702b3ba69b5b10d04352e010100b3697263050106bd09b62a1c6c0100b88509000401b5bdb6b704000401bb780400, 0xacae0400019da735a65b030001ac0200039d08a1a2a3a40107866c296d1e1d340402752d408b010008010786298702b3242266020008a101076c86296d1e03, 0x110f760800027b063d4a8d1f3b7a0a070001025b5f7906000305067b266b559893565392050001040370a6265b3d0c060002010399267b48a6610500010404, 0xa03b0a8a614b06000502be07000301050500ac680500020103056e063d8da03b0a8a614b0300020105620370a647610500040305b107a67e3d8d3b378e083905, 0x604b104000703060208060014bd741a080005015007000301840500020106410300030163010005010261020007050647050006077007000702016e063d8d, 0x604030183010005010243010003020145030004010522040004010324060007039703]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1048224 autsM_0 autsA_1 autsB_5 specs_5 [] 8 8 255 63 148 29 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1048224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1029280) = true := by decide
private def ptags_6 : List Nat := [0x5eb250005eac5000564b50005e2b50, 0x5e2f60005e9358005eb258005e9350, 0x5e3060005eaf60005e6f60005e4f60, 0x5e9360005eb260005e506000565060, 0x565068005e3068005e4f68005e2f68, 0x5e4f70005e2f70005e9368005eb268, 0x5eb270005e507000565070005e3070, 0x5eb280005e9378005eb278005e9370, 0x6a1820005a18200042182005e9380, 0x4c2820006b2820005b28200043282, 0x3b28a0005cb820004c3820005ca82, 0x5438a0004c38a0006b28a0004328a, 0x5a1920003a1920005d38a0005cb8a, 0x543920004c3920005b9920006a192, 0x5ba1a00043a1a0005d3920005cb92, 0x5d39a0005cb9a0005439a0004c39a, 0x543aa0004c3aa0005d3a20005cba2, 0x5d3b20005cbb20005d3aa0005cbaa, 0x10140000100400000ffc00000ff4, 0x110c00001104000010240000101c, 0x11340000112c0000112400001114, 0x1684000016740000165c00001324, 0x1874000017640000169c00001694, 0x188c0000187c]
private def c_6_0 : List Nat := [0x4c3072a1803d7c5838026fe0160c013ae0a180ab54100805a1d8af0c1803260196800b6c28005392800496e5d04012adb978102012a64a, 0x12ddc104e007112afe0162a008bd7c5870093292810c1da8c1cddc100e000c99494d990e4ea07013e8d3260112ab811399481c987013ddaa, 0x2c45235064404f789c02744aae29088800e2e91480a8509972d4292700fe01648d42886c2c68352dc516009c935305c9aaa8480121c48008, 0x1025bb820080020808043887c2000444214040111a1c120c29ecce886a1000e525c2b5100ee2814e5b8d080028406a1c8a060111a688d397, 0x81843c0c0458c7c1800e081002a08182005c9833951503001ca822f0611d060039293292826a90405069ae0b50e450200888823050735, 0x183820400101367128806080198308e88004d5540e001013369655ad5ec590c002010c14002020d2a008100018f21084012e683000c081, 0x201043c0800605c01000c0ba0800182200c00104e5b8f060010402300800a09a82]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 1029280 autsM_0 autsA_1 autsB_6 specs_6 [] 7 7 127 63 58 17 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1029280 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_1 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_2 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_3 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_4 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_5 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_6 G hModel
