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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,6,5,4,3]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 447920) = true := by decide
private def ptags_0 : List Nat := [0x56471000524710005e27100c01728b, 0x5e6710005a67100056671000526710, 0x524810005e2810005aa710005e8710, 0x5a6810005668100052681000564810, 0x5e2910005aa810005e8810005e6810, 0x566910005269100056491000524910, 0x5aa910005e8910005e6910005a6910, 0x5e2618005a2618005ab310005e9310, 0x566618005266180056461800524618, 0x5aa618005e8618005e6618005a6618, 0x56481800524818005e2818005a2818, 0x5e6818005a68180056681800526818, 0x5e2918005a2918005aa818005e8818, 0x566918005269180056491800524918, 0x5aa918005e8918005e6918005a6918, 0x5e2520005a2520005ab318005e9318, 0x566520005265200056452000524520, 0x5aa520005e8520005e6520005a6520, 0x56472000524720005e2720005a2720, 0x5e8720005a67200056672000526720, 0x524920005e2920005a2920005aa720, 0x5a6920005669200052692000564920, 0x5e9320005aa920005e8920005e6920, 0x524628005e2628005a2628005ab320, 0x5a6628005666280052662800564628, 0x5a2828005aa628005e8628005e6628, 0x5268280056482800524828005e2828, 0x5e8828005e6828005a682800566828, 0x5a2730005ab328005e9328005aa828, 0x5267300056473000524730005e2730, 0x5e8730005e6730005a673000566730, 0x5e9338005ab330005e9330005aa730, 0x5e9348005ab340005e9340005ab338, 0x99062010910620108906201005ab348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0xbc862010b4862010ac462010a446201, 0x91882010bd862010bd462010b506201, 0xb1882010a9882010a18820109988201, 0xbd482010b5082010bc882010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xbc8a2010b48a20109c8a2010ac4a201, 0x944c2010bd8a2010bd4a2010b50a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xad2220109ca22010bd4c2010b50c201, 0xb5083010bc883010b4883010bda4201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb50a3010bc8a3010b48a30109c8a301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xb48e30109c8e3010ac4e3010a44e301, 0xbd8e3010bd4e3010b50e3010bc8e301, 0x920c4010bda43010ad2230109ca2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010b48c40109c8c4010ba0c401, 0xbd8c4010bd4c4010b50c4010ad0c401, 0xad104010bc904010b49040109c90401, 0xbda44010bd904010bd504010b510401, 0xa24e50109a4e5010924e50108a4e501, 0xa44e5010ba4e5010b24e5010aa4e501, 0xad0e5010bc8e5010b48e50109c8e501, 0x94525010bd8e5010bd4e5010b50e501, 0xb49250109c925010ac525010a452501, 0xbd525010b5125010ad125010bc92501, 0x8a506010bda45010ad2250109ca2501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xb49060109c906010ac506010a450601, 0xbd906010bd506010b5106010ad10601, 0xac526010a45260109c5260109452601, 0xad126010bc926010b49260109c92601, 0x9ca26010bd926010bd526010b512601, 0x925070108a507010bda46010ad22601, 0xb2507010aa507010a25070109a50701, 0x9c907010ac507010a4507010ba50701, 0xb5107010ad107010bc907010b490701, 0xb49270109c92701094527010bd50701, 0xbd527010b5127010ad127010bc92701, 0xbda47010ad2270109ca27010bd92701, 0xac528010a45280109c5280109452801, 0xad128010bc928010b49280109c92801, 0x9ca28010bd928010bd528010b512801, 0xad2290109ca29010bda48010ad22801, 0x240000000c000000040bda4901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x134000001240000011c00000114, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001bc000001b4, 0x33c000003340000023c0000022c, 0x39c000003840000036c00000354, 0x554000003dc000003cc000003b4, 0x5740000056c000005640000055c, 0x5a40000059c000005940000058c, 0x5d4000005cc000005bc000005ac, 0x5fc000005ec000005e4000005dc, 0x66c0000062c0000061c00000604, 0x6b40000069c0000068400000674, 0x6dc000006cc000006c4000006bc, 0x7740000070c000006fc000006e4, 0x7ac00000794000007840000077c, 0x7e4000007dc000007cc000007c4, 0x82c0000081c0000080c000007f4, 0x89c000008940000088c00000834, 0x8ec000008d4000008bc000008a4, 0x9a40000099c00000994000008fc, 0x9e4000009cc000009b4000009ac, 0xa1c00000a14000009fc000009f4, 0xa5400000a4400000a3c00000a2c, 0xaac00000a8400000a7400000a5c, 0xad400000ac400000abc00000ab4, 0xb0c00000af400000aec00000adc, 0xbb400000b4c00000b3c00000b24, 0xbd400000bcc00000bc400000bbc, 0xc1c00000c1400000c0400000bec, 0xc5c00000c4c00000c3400000c2c, 0xce400000cdc00000cd400000ccc, 0xd0c00000cfc00000cf400000cec, 0xd5c00000d4400000d2c00000d14, 0xd8400000d7c00000d6c00000d64, 0xdec00000de400000ddc00000dd4, 0xe2400000e0c00000e0400000df4, 0xe6400000e5c00000e4c00000e3c, 0xef400000eec00000e7c00000e6c, 0xf1c00000f1400000f0400000efc, 0xf6400000f4c00000f3400000f2c, 0xfbc00000fac00000f9c00000f7c]
private def c_0_0 : List Nat := [0x7d802661625916c5996a59d69008005b97b61da76f9dc7d8140080b1004a3cc020008c2842002c000080b4b402000530d01423014001ff801f4001527c1fd7c5f57cdf47cc007f5fe7f8005497321886, 0x54d5464002555ca7919a6659265d9365002001a77d990771be66c0275d976499464c020019b69dbe7d80275d7d61980611810080061da76f9dc7d8026e5d75d1755e9765e5775e0020017b61da76f9dc, 0x7d971009cf5c9d37c1fd6cdbd6d9bb6ddba6e002001f6771be009c87fdb86cdb76d802001be771f6009c8789f26a9b06b5af6b802001b16f9dc7d802729e4805a6675a567da3681a10080069dbe771f6, 0x9e3008007d97c670027a9736c9d076dd1769d4761d575802001f66717c77002549fd745d6751d500800771f65f1527c1fd711c7725cb671d173002735ce008007d97c771cf7fdc471c0272402001dc, 0x1525856200002595610000258d52000022348d00086585ed7b9fb7f9f37d002008007d9616c9ee7c402008007d802585735f19c6c9d07a1dd79de07981479402001e378814001ea7d9527f59c775e0, 0x1fcb02e105555532582431494300051e56659cff478855b000154360588a59c004ad3a0b01542566000022ccb818c652a4902b9550901d54c94550002195355153000022e1650008659d640008659963, 0x35c3c5b800599674242c0313359800008b8490b31fd265516c5b8242408a1096c000024907f4987e2c0c0238051e56e0550903171368f81056e0000c1ad335c400218f046d21104523896e00002490b3, 0x260a92405f090ae2381d260000087f4987e5b0b81088a090c0238051e41d5b8b401c9845098001144246b4cc6a0acc1450000d92b4e86b0d51434832450003549808098001265c566424d5054204853a, 0x2187f4987e5b0b826063194a9240ae0901d2dc94080c41d47b6d1c57913e6d9c6051b7781b8779ba6f1bd6fdc15b8d70a4334349800086709c34501510521388525b8000d81540914000021fd265b0b8, 0x2e07f498985b8634145f41c3f37068779ca724c52582077cc471c757149800024314c0238051e41d598ac31400218021fcb82a49017c242b9070743f2dc8e250dc0806e1a0c4530091d40c4b96e00002, 0x9de5dc002183f0fc002e08d315665b9716498a5c9735d195611885d576000866197500002609740008664d730008660172000865fd71000022996e0000264566000025f8c500002658b8000860096c, 0x48822b14c0317c0005e0a07430d7b0000225896001765e5261781f41cc310074375781a57a00086100400017617c2041cc40fc5e1d4dc5e0685e4005dd68791275901478163549615e0002181405000, 0x2f083170ea0c17c00002250940005f41c3f178dc1c468535775e0753ccc43dc205f135130ea14de1051e55f5e75fdeb604b72b01d05000008b72dc00031ec60400009e95fc00219e65f4002185314c00, 0xfca03717d274940e83d4286e3bd7f0f8bc60400104c11357f00165074102b8d942842164a45f4002616c595765e9522596158d645a17b4981417c752b9073e8f3310f70743f1309d250dc0f83a0f50a, 0x8a729c005497c5b0200f52607cbc104c8178672a57d000022a4a90009022842584005f0985b08d5489658563591685ed2617c753ccc4604fb124a03717d2503e0f4c82f0415480021849124002588d, 0x29d711cc4930d930003f640c30804913d264f87d00d3f644000fcca30c5f10049375781a5900017c5843e2609d5b17d61d7d000be61c40310ca1285e5e0dc1a187000861284a000a929c73118ca61c00, 0x5f4000801f17cc41d5945e1c60a433435960019161c20499935ed945e1c60a834439870000271594000c52a5711cc7430d93000b7595912a593644002609d2dd7c585525b1650f97d644a964d7d000c5, 0x2f0e80ad970000b07c3e4982065892315715c8755d1830cc534352d4f4290c849534a020807364c0119870017c585522616c594b72757d2398707d2608196314a95c4735c8755d0c460c720cd0347815, 0x3717b000a95d842548005b1655f1525857d0740b26040248204997b651787182a14d0e260005b0985497c5857d5941d61c0b314a95c44265c20498671d0c326000128d726cd41247437010365131706b, 0x58cc3590745a0f7001525945f5ec755f0f70504c3e81400042585655497c0745f1d4c43ccfa0804c251400983e0f4491d1812f0c81057c0016517cae108145f00017d685e16458d6208196640ca1a05e, 0x591635881f718ca14c2a438f7001655b09827d52051262d85e074b73dc1f30c745f1945e1b67197d6e1ba605bd61dc0130034fc98000866fd87000026f181000866dd7d000026d17c0005e258945883e, 0x26ad81001652609c3600c549242cd551fd534989655024250d53002c014794cd7d000022ccb30015217d7b1d56c37c3f124fb54800178743ed6c001263805e100f71d04a3ed5200040179945a178, 0x37c281d06730c280017d315715c974579832a48d2616518c7f29d2637c1d1d4491480b4f45358000218521480007c290cd0d57c005f4c55c48d54ca926181490b355dac18d5956d05571605755e57d5e, 0x29c1d2d8201d4d4580005f48d578c55c5725d18359498270d8030a95d86b5355f580283781d644a737d930a0002616037965270d80317d2a55e5d86b534c55c5725d1832340b14c5c1292d3a02a1749a, 0x2dd0c058df000d7498281d4d4124df280dc0780a04cb74ad670711e378005c57b31498001652609c3600c5f48d314a95c5725d15e5d9831ad4d57c2827d155812637c7e174de0a000315712356564c74, 0x5d01e60c8b1497b0001f5c594260c5719225e05e1a4343297d0002803509058df20c9144c5e1c4643c4a7010064c17b0002849820260de658c55c97460c3357d1e434df2d0164300d20d4c5780007813, 0x5f4995c572104745d09e60c524b07161d3b0d5095442c068c24a4065ec0061c18429291e187000f1019290693d4887c61c00008a85f4005781f0a00d424165ed4e5f4744c4c34b004178f1314735c8a7, 0xa8ca15c005ed0c36c9c5781f30c5e315715c97460c9b29c642751d15c57000c3270280781822c5b5451d0d06426cd43bc0826c000a0161549c270005781f5e8285ecb72701e03c9125c8b2e45e074c5, 0xcd1e434b4058044acd30c8b4000282dcb4078b40002826d26080981d4de124a03701e028132dcd34ac160f11e2700007c745c498314f737578178690a8ca26c005781f5ec571d171260c545d7817869, 0x1d44a38113000dd0a01e0201d0448b264d93a04535cc00f4e8000dd044d944c5d1142b300e80f42c2f4e8000d40d13d3cc521c88b29c1e5780008075350de0009c0a126080981d4de50196315725d183, 0x174803a4ef1504311102270000a17a15c9c2d07f07cc317867315065c5725d1833795e128e002c413a0b729c9d44c453c4be0583447c57000b42701f30c5e315715c97460d845d5885e8280118b5018c, 0x572356258d645a0281d44a498a13745e30cf22701e0201d044ad4a41806839488c01fcd91604328c9c000572356258d645a0754985e3c8c3129520a0b72503e0e4253591d4289d0f4160b42f2f534, 0x58963591685a56a54828078aa0fcc33ecf217c40148a13756b07411254ad508700683950d1f354352d0000089525400078a01796c17c40284dd074111a4ad28d4c1c870104aa5340d2a8002a8ab078aa, 0x99e2c000008b0270000a0572356258d645a09c1d049498a03707517c1e028133ccc4251352d02615c000e830428b4000570a09c500b42dc94010e80f8d40f495348032700034cd60f4e80009c15c8d, 0x5ec00219a05e8002199f5480015d240a08d250e83104044c7e4947f090d32f40a144a047400100574909c0a1263747f1a51243c0d44c0015d240f426359260907a3a1290b83045ce80003a0e1223a000, 0x1252d280341fd19470164740015c9c6a5812c11d54d526b1555e8c55ed71125910a92d0d1a46a1a5698b0000a715d24310651c9264187f1912561c462202508cc8644001fcbe38c251108861c00009a2, 0x15d24101132307e0757a5ec000a0b0078574911d555533a152498a01f8495e8cc018054fd1d000022c97a00028078574907f1e9253007e1886444cad2bc1d548000a0b0078574909c6048d315ac5c42a, 0x949423953189875550644c0015c9c0a13e4fc04474002488c44c4a235b55f113000574909c0a0b00791d3117b31571124a022c7f1e825494c01f8625f41d231910591c14d222c00015d1947c5364400, 0x6b1711244a370be0a57c000572713e474035ec0015d240a1261fd2544d52094232549923d5307862554a744c0015d241fd251e8c01897d5555254c94548002c11315d244987f4947a0740947449128be, 0x3881e2508854c435550644c002c057491131ec7e5e97b1244a2f8d83600015d812c12444c7e4947f5f15554d7a1ec9c0a08c074092511d0f8492f4a03700a04d2b4ccd8030d8000d84245536000234c5, 0x129254757b14152224232c000360b015d81498dd61d523a1ac0a8d800057270a1374090492a06c1547d87000b015d241ec7e5f17a1257b5f000360b015d241ed135f00015d240a07e099253007f18ca0, 0x208823844138f15480015d241fd252c02830064188c33c8ad0cc1e2511d000574907f494b00a02508cc32549919153078a7554e800057491261fc9c0a1910591c488533600015d242c17c498d81fc7a, 0x284b015c9c0a0165494038015048034a8e00002815c9c2c01654940011244987f4300d43d1c360e0494e8474784e8542257c0d4d4354330a52c380004e93c0ed7c00057491261fd1c360e3285873a11d, 0x43112464d8374a1494b050004548e8474784cd7c4b0f21a08d5f55e0a4d8000520708b0f03334cd60c57c0001206c034a9520005738119360a1491261fd252c1873a11d1e00823864188f943c00360dd, 0xa016055215410b1480c44ca0371302f81e0cc2f2502800057490d81f97a270280100338109058154e8e000057490d81f97a270030a0040340c4cce0000e043d1f360d800057491261fc28270e04240d, 0x1fc4115906458881a0390dcc827000008b115c0015c280a000271242c0d81f9255e87f381401ed7b128284251947937030523690b44c5605cbe220390a0002c0e050057490d81f97a1ed7b129251fc9c, 0x274ec13cd8000ee148ec2c48c2f81b0e42f4e50a1ecd8000260f49d5fcb1000283b853171391ec4a2009d5c4984fc1d3152501840184ae2c0000a0ee4f937210175453914875128ec15c7e4951136861, 0x13c524e0b1000ee074052303d304413b0524e0811253f3a0003689c458e014c5c545391487b2809d3641038000270d8074170148c0983d428100c0830bca03a93334851380003b8d84e15106c8c098b1, 0x148c381514e4521eca542807041342c0000a0340ecd53582c0891538000250d806c34230d8001514e4520cc7b2f857080d80009c368b0380e8360b12301b4e47b200574d0981d0b1000ee098b1274ec, 0x283b89c2c0601f8b1360534e44a200f43044009c92270001f8b13608c360000a07e3b86009cc120005501393609d2044f210b44d50a3ac83360000741b15d39260752c40027128368b02c4d807417, 0x3690900028270ee2c0b14d94f361f321017251514e4372144a35922284240249d30456180da3a000270b02c53653cd87cc8405c94545390dc851d4d6470570909c000027dcd8000027bcb1000027f0b0, 0x1e481489341a0c33e4330f06025915035120002843d714f8c52013f4b8811a5341a0f918109368ec170d927411040af43c00128a13b0e4074096305762c7462175611093e45e315745c90f0002818041, 0x4180d2154d40d491a09c00128031f8270e81381b14ca1138007e128030e8270ee545394385243d12128a13b0e4074094247f3052238c85109373e1061e84e3e488178234944e000285c53e314804fd2e, 0x78cf29161050222cc9c000984f8570149b001280304e4a90b2841d0254026c494f87813c9d13c003909c15c7426c001d09b5a08d5896458c7400028390ec3b90b1812a4a0781fd3e4dce31d0422cd02, 0x1340053cfd54143215035246813c000a0ee4a00c1390b1812a13c7e1f1404e49b1249c274571d0dc3a08d2505f310270e8d64dc3e134bc13400080be0a596535061ace8000283b0ee07405230a54dc3a, 0x5445213c4a3cc40235060cc6122cd72e8271092227c1c13c000a0f44fd2e1dc042cc9f260f75a04c371642e9630a56213c002c0b153cd87cc373544e000284a0ee0304e42d2a1804d13c534e4801293e, 0x284a8da1685226cf44fd2e1dc9c495625a1635909b0004054c3355498438f70a91632868270000a0da1704a3cc40315065c8615d125455841ad756218b634e53988326c000a12a7e0603042113853, 0xcd254444a1ccc6088774b4d30a89b00028134034a84f3685a5449b11cf3129714fd2e31477494985a1225908558d4f5889c13c000a04d00d2a13cda1695163d8e7e0c126cb02c54f361f305c372509b, 0x41d0114d4f540fc504851a14626c00134037e12a13c9b2704f0009c3a1012105353c9c000401c9053a0000a0c10844e14d514044023506414331ccc6270000a12a3685a545011004723576418f43f105, 0x270f051c1220870530f32484a0c42a334e8000f451c122094c51417270f32484a0c42a3349c000401c0a7304460dc882700026c9c3d10151c403a0825d90641525118633649b0008414d4f3d0003c0e8, 0x448000a13a4807743c00284dd048e80004f134035140e2086c538e7238ff20c410bc2d3a8d22f04c1253f270003c0c106c3b2309b00028134037e04f0309b270f0180e814d4f46d50215214ec7413c00, 0x47c0015c985e475250c40e91e0002813c4d00d0f21521401124951b19c7f1dc573081d08838230d50d11d000281810f215214492544d1b1fc7715cc2074220e08c35434464001806149513001214ec74, 0x106e0fcf1518a50711e000731c9074740027084465190004f3a04d00d194747e199074781d0394c3651f114a54901e2ccae19d1900107294dc07868290ae41444490000fc454144500176178680fcdc, 0x1340326d190312a2101b53c8c380ff474722b80d0113326c000a12a0ec34358cd18109380ec0f849348e00004d00c4f26d194a88406d4f2303b0d08d3351e424ec0fc52124f246400514ff474722b907, 0x13c4d00c0c38017214ff1c88e0dc39349192f8bc47856488e42747f47800198723688e158262751e00052124b0464cd7f919000867fd1900028405041846b430ff0015153c523b1093fd011c8e00004f, 0x3852a0309c51c851c10f404602700026c4f478e1270e0384000a11e26d5113c4d00c17215192208e158581c8ec4050418061108e13840051d510dc39349193b0be2f0301054c4042a1a48d4640026d51, 0x16119030ff36821138332f827375223906f0a8771fd103e07419cf905c000a09b5444d00c9c3c01730437220581589413df851ce1368e90844e0ccbe0a94d530834640004831230e10002826d5113403, 0x239d37500d36dd83e1933fd1900086758ff00086754f800002764db00002748da000960b0d50f83d2f858000284cc77130db13000034044cc560002813403270c13c09b5444f7e017214372508823856, 0x36833250d5074a507896088db368000a03d22cda250d507896088db368000b02b454db0000c0a8da4454d4b9d402c20034db3e01d391d8238ff64cda000280f40c1482109cd5284e40cc2a074da5352e, 0x3041753c523b05851d453844c20cdc4d0746047b3683d230be0742515c1700028250d503cb32582236800148336b0be0a87b000523b00303056130580ccbe3690e3ad2d20d0a4a47b160000a0520f519, 0x74b90785802c9326c6127cb61089808092100c55c97460c53544191494539810270002b16e1009b000ae2a44024c000a0b313d53554a95b861160000a04d2582213c0000893134001340313c9b5449c, 0x1608d5884d2584f58c2c27cb65910c2601417d691d4a25b16a3cc533d14f5ac592154d4840e1f8d91640005cb7074b9078582708d5884f58c9f2d9642601417d691d4a25a8f314d415ac9c0002805cb7, 0x54522148330708b164000a0c55d97d5c5721804a5d09e60c4714cf311c000a0172dc1d2e41e1605902c9326c612d89808092100c55c97460c5354419148333796001cdc4a41005c00270172dc1d2e41e, 0x1641759551148332f88b0801c488ac0009c05c47100ac14c593cc981d459000b02c54f7cdf03604a7e0f32dc1a2b00005d6502c4710092080592c0b153dfd7cc2a3610e7e0f42dd500609c0001759453, 0xd01f57d0d20c325300d2dc1a4a408018d3384000a16535d90368c55d97d5c460104494b0d430cdb29c9d1906e2d4e504c6a4546e0001a044084a4db0008927821368002f8e407cc1000520ccbe2b800, 0x6818488753cc5f315745c859000281649c05d652b034144985e4753105f5f4601c89e29c41078ec2d44907cde164000d0ae594dd38cc11746e57ce153482530513c83f5d97d1a851000491452f14400, 0x569782b0005f4a71c8ac0005905d652c0b153d837f5f37c0d87e0b7061502106e4389c1a4c55d1721b8000a10141061270000a0b17c1791d4613ccfe17c6e000175949c164b02c54f60df37c0d87e0b7, 0x554a62a0b21806e0002805c591b8ac14c342b8f8315765f57118460278413b0bb124224e0c21dc5900153559583855f640be3e00056978384001b85954c17595511483322c1e0709c2b15617d5843869, 0x180590002805c4c2557a084d508c57135f85954f138185404e0002805d6554c596046e5e95555dac3157d565711815b3b9053f15c010761c91d188f1404570d01831d0a5746c03c4c130000086e1b800, 0x5c4c2548d5957a0844d3543d08cd715c4e16551148394282d03c2f5346c439474b4eb1f04a158cb13800044692486c0002805d65130955e8213542315c1e0f4d7234532301a428110bceb1483f400ad, 0x235902f86c000561308d589635904e5a01725565164dd128f410053540c453c3d06094164001308d589635904e5a10e4b475164001308d589635904e5a017255651d45f3116c0f4272d4940785600028, 0x5301a354210aca6534720b0c034c06068002b4b5178a60007c1644c234c41008c0446c05d650f8d3019290e41a5441a0005905c4c2548d594b72503d310691006c0f8d3011283440d0ad4d1f0001384c, 0x4408085514a4c0298851c9222702b000281644c2356258d641396805c955947c0781a0f43135421298b542c741796c0ecf210072380853013c0181a0002805d651f01e1644e13095234c41a44023011, 0x120c2298001308d589635904e5a01a128172542b0f46c158a1164db04408545290e49c0004c2356258d64139680684a15874124e41f0000a0561308d589635904e5a01a128a11641725565250d5078db, 0x130950ac3d2356258d64139680684a1b03e2f459595374a4ef010820bcc21b4444cc9d1d8254586d0007c270b705c4c2542b0f48d589635904e5a01a1286c0f8bd158a63c8e4178a600017595383c804, 0xf4302f0d24a50a150781fd200680005c1f0f8252590a2082f4d0e91504b521310341a000171308d5889558d6413968158590684a0ac3d1b07c2983953c6d1488039025428820bd3405c000a09c2dc17, 0x1ccfe418341c9040ac0005ce43b01a0e4852f8c30f43a178bc48976150671050206800390a13741a2dc1d045654281e0948b0680005cec06816155675948a054e80f92a340030680005ce4374ec068be, 0x2dc8e62d931cd8c070f10101a0001d0796513000235622516307411591654a568020aa12c0005c28068e4284ec2142b07c8d250d51781d064da2b49515041084f612d0f0ac00214be30c8b17819234a7, 0x374b715c251fc942208e2cce354c7b05844554fe11000068e4284be30c8b130571fc642cd252381c08d223483a1e0ef0ac00390a1374ec0682b12cc107c2a30c8b5dc5e77cc55d9715c974611756204c, 0x5e84e22c560e4254282b000e4284dd0682b1101d0457a138560e4254281a0002835495084560002805d65605531ed551b8ed12c16138002184b12c007b5555f98060985619896291c3f86112c0005d81, 0x3882b250882395310c63555060ac0005c7f370a0068ec098242f8bd2b8960bc39154134a52b1e42b000dd3901a1d1810ac571107f1e8be22cb3071224707b250300e929068003901a1d0a13741d0444c, 0x2b068ec260751108d2a9650501d290440001a3b0b70ac981d4442349417cf33116c0e826280dc428b420cea4d4140100a5002b0001a080be2b81f2c0dc7f4291100005cb7068571f97a494151fd1b, 0x641e230a42a42a108eb414105510a0680011181099ac0ac8b29429074eb13859000440ac1a0981e22ca50757a1f8560e50a0442f3ac26000281102b06965258b3074222948c354190990a0c0103ac26, 0x78b90757a2b4600ac000a0172c5537c155315725d1855d5890981e0ac4444c603f97a0581d2e4260016e62844000175f4fd074152e42b00028160a92cd8a18426000ec0682b11181099536b1551644c, 0x988d0fc2b164ab1601e0ac0006852420262343f0ad071a4dd11059199652b41e164000a01a148262343f0ac4418059594ad0782b00017068521101d054a15407e2151a1640005d7a46c15110000a058, 0x2d44107c950d4bb3543d1b400068520ad831643f1b0310c4000a0170ac1a148912e4ab074ad1809e2d44107c87254355410b16c361a8bd39c310c4001301e284a2050a41b000314ed5d1721640006852, 0xc44c7c1685896458c2b001831643f1246d130a11d45f3ec4c001831646d5941d284af17c6d0001730d8316416540152b46d41c7a17ca11b40005c1641cf617c043752b1a4110354c1e8000a0171809e, 0x1a5070a8c42ec542249e180f91d88033c3e0e423324bd3bc9d004010008600401000172c583164312dd62251630f964258d65a4165a9505ac355b5705bc4c001f05a162591630c400068522c42b60c59, 0x68522c5831643f0c44930c015401616c3c228010002805c1a148b160c590c4b00ac3f124c3131fd54d565615b570b7054013695d15001000170a02b2dc150685260c590fcb02c431124c3131fd658dd, 0x54df012c2b000282dc58078b90757a1b953134950841a00017068520acb7004571107e374315401513894254230040005c2b00457068522dc441f8dd4201616cb32283c0d82435c940a831000170acb7, 0x2013e024000a0092483d250d533021201254e82201896024000740915c3743d3a4953e1e40900057250230dc000a1655e8951583d084d732c3e010ce0c40005d50110150ac951583708d1a0ac000a0b1, 0xd8d535c240f4574690a14c52038f32f12a1403900028604010ac531480954dac0cd5522cc55c44a4f0f34b42a35cd4029652cca9184224149a118630749d0dc0005c2b14c8d100f3128310540933403, 0x370057165098315c6100f75e05314833438dc0a86832839000170a0010683705885594b30543954d55314a95c46112905474631ccfd4290714c6f4b437000170683705965054b321401234961003c, 0x8105b0020180e0216000219f4140000a017214372e001100c5599762a571648615cc9f6545516c530cc8b2e92d580363703c4a44b29c731c84630cc8220810f4d313800074072d8de12c001bc1029c3c, 0x7f5fe7cdf01642a140d85b0584605b0a4688149141cc3008491b529040832dd174d46e1ddfa33d322e83d030c842402001f87e46e0002805c8101d353e8b71ac6181c9f820552e86d000028180200086, 0x26c40184c42d820064000a01d0044e07893064391283714c333cd2d101761844b4a4ef1bc190001700439128022e415540520cc8b1380005c020581c2dcb9074020002821437138f331034080b02c583, 0xe44a0096511c40558c45b158080e10a9180a46830c91028134d402000170a0010e44a0dc02064b70555014cf31017629c721190627461195220080005c2800439128020dc1d1381e24c195418305459, 0x2344058963591681296c064dc5a56a3cc535ad505108420d42064000dc010088d1016258d645a04a5b019370a05a56a3cc535ac1c04d4407000004370088d5896359168128400fc493ec190003700553, 0x54d552a4614151d1cd030080005c0106816594152cc8d25836354380f82415d0a0b80e5254d1a0102440200017004370088d5884058d645a1691296a3cc535ad6d5bc1c258190d84d5c0010003700402, 0x258150f903318604851b1d033000170a0010d896358160d421069211d01c000170a0012c1087f5272356258d645a56a5b56f0643635835085211d05e3c8190004d5c019000170a00106816594b305402, 0x164dd43868168f22f04909c000ed0e080270684409c000a0010a4371a0c640c39181210dc00004283c8c640c741801a11039000593f583068261105729c620dc0005c2800419234683c81c134d505965, 0xe11a0640005c192c43354df00a4370d82660c591a1562455856d5c5745559c8a2dc1e0640005d53068265541615ca72a4b318c26000170cc190dc2706816055650dc000042935c2a0dc272c5f060c20, 0x35c2a080344383b00153559583857947d071006937439000285d8a9184370000154c0206556560e157c263e040328681790d0cc00008190a8200d10e0980005c010652c43474068260581c258b335424, 0x58044074b6080d7268361180005c010a0a9594b729c151cd03484601100005c010a0332a43b594025d81957c26580d70d89a074b729c151cd0348460098000a01754c0206437559583855f0e46124036, 0x7cde578dd020114a40800017058182dc180000105c333157100976065650ec9f154261181f434440740b2d85312c4a080493cd2d268a00f0360c94c21d4d03026000531293d12c0005c3b594020cd76, 0x44020208d5896359168064f212c3f22cec390551d53d50018594a427c1b13d3b00c19000170581e2dc18000010208d00874178f20440005c28008190ccc55d97109816060b7078b9074475f4602d474, 0x200005c010208d04402258160604d2801c0fcf20080005c02020360f8d500800004170450d008082356258d645a01907049134d535cba22c160f4552589f2f0380910a0c02e040ea2745c0080005c01, 0xa0010088d040220f90c2500f0c82c0794c4b10d538741a41a494091581d294af0fc11000170a0010088d35835085204847f0201a5e809040570741e29410000012343f3c8491f4ce0400000474178f2, 0x809024000050d0600000817044d50f8d60f44d23425020570241e2ec8c0757a0c41628c540600f44069064dd2b46603c001a0693ac190000203c2d5200f000bd2ecc732442060000043f124f205800, 0x560110008d5896359011134d50f80f0602f06568058a004c1e08c4c0100a500241d4e403c000044b090000092b08c003583d024bd064230717a054190001705415000014841c000d915c5d078a006400]
private def c_0_1 : List Nat := [0x1287537426000281dc2f0015304419099060b46b0b826000024302e000281842d000190606a53509034132e48709826000b70781d2d42123c255b839098000a060094000a021084005d83906400558e1, 0x5f5060ecf01cc0329d30014050000140c3b0001a054335e97d0e0251c0c70e4000a0da0e0000c4e90cc3600017150330000152431000014b0300000f54c1f06029044c55c4265308308c2e5342f20932, 0x303104832259ac0a42600002520120000f09981069ac0a43006005034230b87d03c0054d55315710c049061816b01a538e60a8362083901470048414150710c643640500070248125e838094c704800, 0x24c9b0b42e0988d258080c8180980003d652dc1d2e46c24c9b0b4b60b81f08018268320980003d65098122dc1d2e46c24c9b0b46b0b8120002603d650540c0c4120c896240191ac120000f5958106815, 0xf8223540f0000f07c2e098960f8223541f00028088220000f07c2e0dd65098150d95357c110980003d65098150d8120c81f57c185308307c0003c8d258080c8180c800009500d80003d652dc1d2e46c, 0x980003d53088d707c370800804418098270d01f0000148c260000f35d536041a049556b0342a42a0b41f098c61c41f00002528260000152c1f000020ac120001207d8103c056b02903c0003c1f2cc96, 0x642035c2c09c1d2dc150a0250a43b108481c4e607c0005d140a400009200a00003c1f0b82035c2c2cc1927c0b24cb610898378741241820ce5170bc3882109c002cd65080b60983406c360800000922, 0x81060bc255e8150710b1fc0c15c060393001800008f10800054d6507c900802d0641a554154151d1cc3b07c0007c8a241650b8b308019269611ac1d2dc150a0250ec481c4e60800003d6507c2e2cc9f, 0x2e84909c00008fe04800020111a0180440003c0c2440a03000004f20300007d53069550180c048200882f2fc06001535541a04905031061c80e324340480000904038004151d1cd7d0ec15030000682d, 0x642d0802f07cc5049065c57209574611756218b630270880e1c8a70788b124de0915e37429004990a80e000170d42a0002542c011a88220130004000051200400054e842c290000e324340380003cd0, 0xf0284922c0e0000f0042e07c061c4910340005cdf018000042e07c300607406805034050000f07d53018190b4200bc0c044c504906039712dc1e22c972e449074de0915e264dd0a8010040003c06, 0x180d2448b0803f02c010000f315710042e07c0c03830018831c48b02d064942541445188d902c0007c0c0042e31571038301c5725d01960c0b0a0110940b00002408110000f004de0902602c5106c0b, 0x6965258b3054220b4bf0bc030080b000024e802000010140f0682001165258b3054220bc11354d732cbf09c410f4162f00a0000503c01030040fc8b028303400608810010000048d0140003c1f00405, 0x2c040540200c0c494230280d1cc3f1c4f522c3001c7815c020000103c1a254150312502c0408c092450732013198313a00d0000f0040b0282d030c608810030000680b01023028671c418030000040a, 0x1c0001c0559007000070156301c000056201c0003002008004940200c020000f00421354d70f403000010140f031250680b010230280925415008253203f1c48b0c41e3a0571f802000010140f06895, 0x100533cc0d0000c0d80d0000c024333b00d03000014070305a128403cc0d000030240f2f00c0000803c0900c1c3882a0ccba00c000201802c0000805020080000903c8b0280001c05058090000201d68, 0xd0240f2f8070000501cf301400038070087501c00038050085f0140000c01354060000600c2200c0000c01358030000a02c0e008100181427c060000d024ec0400003408024e40380001c050344a, 0x14010400203814004000180101001000030044d00400024230180002405034ea0140001807014082d0050000902c830240002408428090000e0207e02000030080700800006014070e809]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 480904 447920 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 651 48 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 447920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 499360) = true := by decide
private def ptags_1 : List Nat := [0x5a471000564710005e2710005a2710, 0x5e6710005a671000526710005e4710, 0x564810005a2810005e871000568710, 0x5e6810005a6810005e4810005a4810, 0x5e2910005a2910005e881000568810, 0x526910005e4910005a491000564910, 0x5e891000568910005e6910005a6910, 0x564618005e2618005a2618005e9310, 0x5a661800526618005e4618005a4618, 0x5a2818005e861800568618005e6618, 0x5e4818005a481800564818005e2818, 0x5a2918005e8818005a681800526818, 0x5e4918005a491800564918005e2918, 0x568918005e6918005a691800526918, 0x5e2520005a2520005e9318005e8918, 0x526520005e4520005a452000564520, 0x5e2720005a2720005e8520005e6520, 0x5a6720005e4720005a472000564720, 0x564920005e2920005a2920005e8720, 0x5a2628005a6920005e4920005a4920, 0x5e4628005a462800564628005e2628, 0x568628005e6628005a662800526628, 0x564828005e2828005a2828005e8628, 0x5e682800526828005e4828005a4828, 0x5e2730005a2730005e9328005e8828, 0x5a6730005e4730005a473000564730, 0x5e9330005e873000568730005e6730, 0x8906201005e9348005e9340005e9338, 0xb1062010a9062010990620109106201, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xa18820109188201089882010ac46201, 0xbd882010bd482010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010b54a201, 0xb54c2010ac4c2010a44c20109c4c201, 0xace22010a4a220109ca22010bd4c201, 0x91ca3010bd8830109c883010bdaa201, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0x9c8e3010ac4e3010a44e3010944e301, 0x9ca23010bd8e3010bd4e3010a48e301, 0x920c4010bdaa3010ace23010a4a2301, 0xbd8c4010ba0c4010b20c40109a0c401, 0xbd904010bd504010a49040109c90401, 0x9a4e5010924e50108a4e5010bdaa401, 0xbd4e5010ba4e5010b24e5010aa4e501, 0xac525010a45250109c525010bd8e501, 0xbd525010b5525010b51250109c92501, 0xace25010a4a250109ca25010bd92501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xa45260109c526010bd906010ac50601, 0xb5126010a49260109c926010ac52601, 0x9ca26010bd926010bd526010b552601, 0x8a507010bdaa6010ace26010a4a2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xa49270109c927010bd907010bd50701, 0x9ca27010bd927010bd527010b512701, 0x94528010bdaa7010ace27010a4a2701, 0xbd528010b5128010a49280109c92801, 0xbdaa8010ace28010a4a280109ca2801, 0xbdaa9010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x25c000002440000022c000001d4, 0x2bc000002a40000028c00000274, 0x55400000334000002e4000002d4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7740000067c00000674000005fc, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x944000009340000091c00000914, 0xbb400000abc00000ab400000994, 0xcfc00000cec00000ce400000cd4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xdf400000dec00000de400000ddc, 0xe4c00000e3c00000e2400000e0c, 0xe6c00000e6400000e5c00000e54, 0xe8c00000e8400000e7c00000e74, 0xeb400000eac00000ea400000e9c, 0xed400000ecc00000ec400000ebc, 0xefc00000ef400000eec00000edc, 0xf1c00000f1400000f0c00000f04, 0xf4400000f3c00000f3400000f2c, 0xf7400000f6400000f5400000f4c, 0xf9c00000f8c00000f8400000f7c, 0xfcc00000fbc00000fac00000fa4, 0xfec00000fe400000fdc00000fd4]
private def c_1_0 : List Nat := [0x80643254a1e52cf3051487d994e003f5fcff80c0e9b05a7546a10500208ea1fc90025138a4e3b21910063d6e511e20b200022191058f0043ab014c6e3800fd1892ceb8d005602814, 0x955450b92c7cb726b771654fe54cbb6ca4c4301055b98004a32929951d8a796cb8003c634ce580128ca4a6544425addc45eca801fa70ca0007e445be4c0129964aea2007ee45fcff, 0xce801fb917f3fe9d2942cab31394640a75048341f33933ae6904292a66dc59c6d1498ac0298f954b12e931bb98001a44aa0ce000a8675be6c00823a88b340038c2332007ee469d29, 0x239387eb768000f0990c919764c589387ec1678017ed1292ec00fd7f3fe018dcf2e89c6f411d734d01b89d40a10301800fb67ae836d05d955740047a20a59f003e5f46fcf002b15a, 0xc6dcee99dade7926927f3fd0b5196a32059f822ea0d07cc8189cb5d09d450295839887a2004e1a082d001742004924c3ba00033cced000361b26c678019e3e682c48a4c1ead56a00, 0x364d0475cd68ca8b7ce368a4c56014c7c1b6a211541907b200c00411d7345413add426bd1802518ccfe8800fdc8bf9ff98c6e76e79eaddd3450080e4a064e836660f98003f72398, 0xa54a6963c829e43e296669400b7710f07d8c2f65c7fa36d9498841302b7480094652532a3b150c81f4d68c00c2619887c007ebf9ff389ca3201024924f413a94a16092ad141a0f99, 0x94caa733a378690c8d518c050f365b844856219c97cb020154248020002532a4b92886b674a8cac0a6a21caaa30069405a0d38025149a600b4c02002ddc45bd3001fb92d263e932a, 0x4715934595583820f1200000a087395800409c6802f9e18bf496fe7fc02532a9cce90c8d2b28c388747154aa007e8c050cb7090cd0b073838ccc72b00271a00be7862fd25bf9ff00, 0xa4b69a518001cf57b1b90000d01c9346402bb1da6d39000a2863115d86d22a1c801a00e9593455559450e625ee30a8680003820f12a801fafe7fce201a00be789631201543a87, 0x3f48014d01c82e6f0d67896315eaad000e6ebc80a124d28d0e610a00340bd4d1900aec769b57a0028a18c4c3c61517a00203f74017cf12c6268392ad000e6ebc40a9a519810c72, 0x3f8340695d38006e25693cc00be749d5e2f2002914a3a7880104753214468b774800883c4d2dc68a4528e97c0087c40e4007e81b4f8e0a637259d96e7ab64e388d0f23c94cb25606, 0x1a1d75a000a8c8fbac0005866783a0ef5600d48f16faa0001488ec769b75200871c0ec7288c4b4f13c86a0018eca1ca231289e3de59e259d504f1cd631e6c759a98582a57be1ca45, 0x93d03600076c418e87a06c3600060542e0e7a6c401af29314a85b55ec000531d96955af002035ccc71015318c2a3358a3b2eac19a002e1499acd003d5ec2dd7002707ed5eb1f817, 0x3b1fb41aad96cc0ab36ee301ccc2a6d18a526d23cd8f4476c8003b2997555b400699c480d980271a03b1fb5aa452b374c054c63360da4788de88ed90000a0a0dbd0001b6eb902a11, 0x23bc4cecc16278926d573b85e653e2441209003c53c3adba993c003388198d6178e1bfb7006d6707e226d9dbb600438e06d76110ea8278888d6d9db000ea8278889b0d9366d40138, 0x7295006b33500046c86d2345a260837d566b35288d4000343b409e03003502f24a78010e3b1c36a4b1e1e5e2347cbe8de49004e0fc76d96d478b73c911e3b6238259ea8660b05e00, 0x326c801138b45350004f438ec70030bc2f9e59b74978c076d1565462970a4f86d034d878470ac38a435289be001b091a8a20043b40a452bc4d48e6cb243a2d0923528de55844d29a, 0x381d8e5118944f1e8274e68a38c5ca2d6604db803650e381d8e5118944f4017402acc8514d34d4a7c11074f63712b484a001d09c72a469889a600871c0ec7288c4a2790d020198e2, 0x1e2af76001d940b4aadd001fa1725e4b7200871c0ec7288c49bfa84f0182f9e59b74978cda0976f198ec6f7000871c0ec7288c4a264bdb85c1cab32145342269bccf87b0eedc010e, 0x974c26333c665f46cc6ba001c291812b7add4b81749be004a328760b0c09474de80005a07ec1773badde98604a02ea4f0976e83452b0de001fbb982eec2c30251d37200dd304a25b, 0xc0deb83c2005fafbc08743e207088dfe2513e0801fb5bbff0001289b5f0ed37bf1faff7e005d2eb620058ac161b0802b162b1001fb74add7ebd5caeefc01a501681fbbc94caa572c, 0x394462513d45e23176e2003870e381d8e5b2dde9a231289ea3204432463400555c641d1b6ec7757c3003f74a02d06fb3b7396d6f7f61b1e1b09c294cb257c3003f73b73add8ae978, 0xc61fd67c9252c508b0228641eef6f01f9200871c0e5118944f8dc7e42041eb17b91454ef5301c6edee48008c3b5b72001c665f1c005031adb8c00871db3b73c2713057ae0f140194, 0x72b78543753728010e381d8e5118944f8bb2258971fc93abc70ee91672b8a00411d61cd352e1f358c59bcd4c7b15395eef80183d2bca00438e04b3a9ca231289e3d247ac3ba7342c, 0xc06001158bc54010e381d8e5118944f51c58c6ea33ca8dc770fb7d36408864072af8a00871c3747288c4a2692499e83b87c7e9896e9cd1d5058c3f8b0a2b35ca2c8c0758ac08a0f, 0x52a607403e61d5d417e68000a672220b98009c3451e15e58022511395d6b7788b8018d189c1fa733d9dc3e21118945524930c1e9181dcd110789a5b8d1f4007c86030007d5612493, 0x16332b4009c1faf339ad5ce7ac67d4622f3bc2c5796bee6b61b38c3620956172d8396f8702a622e009c1f97db0e69f528205229474263aa383bcd002f82bcdd5e69f817e68002aa4, 0x45002707e3944624ca8dc5632ca004e0fd855f6b548a51d1d42fa602a6319cd6d23c4615d8a39940a08b9194009c1f82e4b3aeb548a51d73801383f249267a460770f9a258f0f222, 0x8bce0fd5ac2f3915abd63f11400c2f3a707e9cc7548a51d32a793ea050a8745450f17cb73ca740a8a002914bae1d4e0ea8055b880a982a6c51e8a2922801383ea5114200ea951c26, 0x1d643418540388c8be558e800ca871c1144b8b9d793851a2914a3a1d0022e92498762e00c285e2e0045438e07288c4b51138cc6f95858eead7dbb7485d94009c1fa008a7f3fd1400, 0x19001bf17ad5d9fb5bbc5d800df8bc3b0070c1b72f176006770759ad002c576c045c00dfac5c9be00b9e0dbe00871c0ec7288c49bfa8dc70f65c58c0e9940045438e07288c4a26ca, 0x7cd60329209802c01309802e232398021d80c19c0ed4d633729f50a954ea955ab0cf0a1819802e233abdb86600c4dac6433000c8e6fc0b0cc9a74190002e34271d4e6000a8c89873, 0x43a701e7c802517cb0345c200bce7c2ad15e149a200b361edc73b1862c10e93ca2701300f20e8810f1cc014ca480416e10080030137ceb0e813005809527d6002c030873e40013, 0x4e806c0bb68df1aa6329ad93a0000b75545a4cafc2a940383dc6d5003557e525f80050bb65aec00530f5e5761547a20a4bb00260e88129ad9f360d9078c69d4e801761544a3ca5b2, 0xb2a240073b5e25316ec60d948a5c03d5ec2d27801fb741b5dc6c004c1c5bae17eebef29d21ad93216d607912157d93c6c961b00112902922400986eb86f29d0b1d1021e4e801ba98, 0x2d2d976000b13502740f27401587ece6f33b94cfe5740965065f449851664e199a5800fdb049651388f4923f239048a429000226e36427802b433dfd849e330013d1371b213c0163, 0x8ec4a39148d458e600b0bf6e95b70d8ce21809e26c001944e391c640b8400fdb093ee3264825af8bbb75a951686af3146e63310d54e1000a0b4784c811aa007ee253bc8e32055404, 0xdf84c03c714168f001005686673dfc3a1f10c060ce07688d358cdc8953e29508b54a35538e552ab5670dc43033006163b57195b9c200ad5849e7370c3a1f10c060ce0763d4458cdc, 0x83c2121c70b385f24331a049e0051b99f2002219156820283ad16ab6b8400282d354f168b6836d490003f5fcffad56f0690944e24cbb80c220707831cc015ab8863070e944e2934c, 0x6e44a29168d4723b87d5f1c560d3c1d07633000cc038527c3a1f10c060ce07688b19b9128a45a351c8ee1f57c715834f0741d8040001ad3f6e95bdfbfac2ff279cd2d7c5dc060706, 0x490600e0f6f0657e4c5893878c1198038eaa099342600ad61466fdba56f7efeb09cdff644b5f1770181c1a0f0827a41c3c77c858866340858016eb813c010e87c430183381da22c6, 0x7fd86b55bbe4060706838cf0f08b7e26d969b3a2416132865816007e8a0b4784ce5816464901c1ede0c93d2eac0f82c004e1e3049e00ad56dfa713be2719afcb04c50784c82c8d83, 0x7f3fc1738bca320504c1a492685830603b9f83aeb33890c8a16a0b00664327329864004f38e24e6665b1343284458fc32005532c9a730042312135532c9a4f00084cc9909801fafe, 0x9b5eced839bcb5fb2c9582c00df8bdd8020100004172894cdaf676c1cde5afd964ac0200bcde8160000858170ec060ce0763d24926c66e0603ae91e11134b71a004015a7edd2b7bf, 0x4e2727ec1cf58cfa8c4ef0b0f8872e23128aafb9ad86ce30d8ab4116c2e0e5be1c0a98278024f490b5e02c0087532ea1600568177ebcdf7810e87c40e111bfc4a260b0002e5129, 0xc66f747976b85c979227802519494ca8ec9249a143b8c059c72444258fd6e4f0061f359505801be010585b0794279d96574bade002006f8589e7327801bf5ac1e538974bad6ef073, 0x380250763aa0c524c712a0cf9f4c1dc0128ca4a65585de9c5f81547a2129a26130cb062473656e1de6111319a3980251943b05c96313a9c4012894e52552b961da5d309893f0b33, 0x3a492685466643b8932950cf9b4d0c40e0094652532a6da08a465220fd7065004a30bbd659c5f8d70aa3d1094038750e8e2c01c01287e055299494ca92a0d07e1cee44758100ee3, 0x180000328949db292a95cb00f7396dd2c581bc5faf607004a328767f3fe532a27ce6050439cea0c07838c00e00941d90a8ccc94f12665b2646030004a32929951d9fcff814120d07, 0xa1cfa85400380361af47a70182b7c01c000103a282d0e381ca2312d40eb3b73e2462f582e08040030a65630372ac85b837a0b001fbc2828c124930ee48963c3c87c52cc180030bb9, 0x1633044d86c9b00e00871d8e1a0038f16e4402bb1da6d038021da03b1c00ea452b374c054c63360da4788d1c0a0d81c010ed04e4ec70c3eb41ccc71015678c2a5204547a301d8d3c, 0x1d858010e381274017cf12cec6f0e1f11c390b29046c8693691a26081f54e2e7c2c0183b2537596b63306c010ed061c1cab36349b4203ea9c182b7c058010e3b1c00fb51e1e5e387, 0x1b8c23aa511a399212088b5f0f78d96a33155125d3243038030e0e063e0560d4b9e076300043b406ac3839561611361b26c0b0021da03561c1c76380591cc90ea5022f8158352e78, 0xd006c0a03d33bdd5290aca98e43332b05a00c4b7530a80abf1adb0296f5781b00253401466389e8115e87c2c0046a38d81100438e0763944625c5039274017cf12c36160d1ed1a94, 0x3118588c2c6150a4dbcbe885a421fab82400d00040e147e859000e056a74cb743104c46061ab47e0a00253400103851fafe7fa001c29c38b57b0046a18d857472dc141202b901400, 0x40e147ebf9ffa00507420cc7101411897619273008123a7487821b0d6598336a0e588422180a0508546ae809000141dd00040e147e83821870901410e308003400e406996e87, 0xc791273023aa0a750414c1a0ecfcd19d3189d1153339c6d1498ac00ab74ba0c7c040000103bf5fcff0a00b400a080483acc710141056763796864802390e6c3597db4e42c6c5100a, 0xbd858000a0081dfafe7f8402539804ea532a221d46373c258b0378bf5ec20007ee4b1e4bade742400050040efd7f3fc2100c9640794a3cd2c3f05660a42000050040efd7f3fe532a, 0xc9690979dc24b6b7c2964a6560b0001dfafe7fce601029d4a6092a8341c2d8d5bb8852751f630165ed10ff33098542e190d6eef42afc05801fafe7fc02532a9cceae784b1606f17e, 0xcf12c4bba8cc6e3bb763b740a1305144449a0380156ac2d90d720a0063b28010a64b1a3ccedcf3dc23cdd37f841a0cf0c07000040efd0502e5138a4d63218d00800140103bf4200b, 0xce368a4c560055ba0c2ebe014005be8531383f3d11c0a361adb4a1290984e9b05001981b07028000103f0c0e00c76500f293b4a8292bc6cb25a070063b2807394462513d469f4017, 0x3a8fc1400e600dde04219990210004e0fcfe7fc02532a9ccea05048341f12ddcce182a167e6f4160003ce0fc2f7f3fe0129954e675028241a0eb7226871308cca6319a2051e50429, 0xc6e782d860080014079c1fa729249a3340497f4eb1affcf3e9650242c1345065d41c3399142d4160003ce0fd39008bdfd3a7fc020529824aa0d07050fb19a22a330525e058434199, 0x1bb93e057781270763f199023b25118907865865481b1709d5a190000c18e01380196a4528b870a96a08c36009c08056da6dab4d82e471ec3a190033d8eab0704c000a03ce00214, 0x800160a03ce0fc013b1242f9e59b74978c076d1565462970a4f86d034d878470ac38a43528802000501e707e058049217cf12c26193ea3d28200ea951c2605802707e080643200, 0x3d46f4a3050dadc01003f77490cb33814000f950f207003280c01e1e977c02cedceb7bfb0d8ec966c403998e23200400079c4e4fc0a05e2403a0cc925fd3ac6bfdf4b28141e0906, 0x94caa733a030531b9db9e7ac5bfbc5ed2c0a00329fa019c3f9ff0094ca80d61b058ec973b35893178c63440e00653f40c01c70531a12c9676e72dcf56ec574df93af161b2599318c, 0x7f8067139804e80eb36ee88180a7c0a4bc0e3c804002806974f00a00329fa019c3f9ff0094caa733a03d7ebd5dae67415028241a0e06debf02ba24c0ca100700329fa019c3f9ff00, 0xd881b6541126836000082c28050e389000b003f718010a0080ba694ca82151d14b77c1c003f5fcff03c034b8dcf02c018c00ca2532a086880da3038025088489480c0003329fafe, 0xd80dca0c638403313018021c70cf12d3c7d4a0683a7c699a11e8e1306c0001c602e1c703b2780bb3cf12c36940d074aa7c55b4ca89a0580006ef0263020664fbb9023b25120f0bf, 0x7f3fc03a59c402523e952dc89a113800060b008500ab7d98f83e0000c38ec9e02ecf3c030731c36940d1540600871c0ec7288c4820198986c009e871d80205d99c33c4b3944624ab, 0x3f5fcff018045ba513c000e07003f71d8dcedceb762ba6fef00b0fe4a5b516aee878f9458105a00ced6dfafe7fc02f6960f8031b9dadbf42444d082c000b0187c4f8dcf00c00fd, 0x7310c02000a01dfafe7f80c03a513ce51900814eb37298220a5506c9c1f321c0001c061401680280001c393da003800020303c38ec9e0285f6603000040e1402ecd6ee21f2003807, 0x9c5271d900080028077ebf9fe030e6373b73cf56ee8018040725032741b3307008000e140e636e774ced6f3c010580d26927ebf9fe85a8e325b02d1411750683e649cb53a8a052b0, 0x955473192c7cb56ee21f1787ea8cbe8c0cd7086f5ba070000730fdc8e373b73cf56ec574df8b6f1610fd93241296d989d514c62f85ba1e6117396c310f10aa0500c00077e8500328, 0xcf94980156e82818f80180002fdc881e733a01d3a532a7f3fe05048341f30445bb887c5e1f8a551080367dbb8b0ae21f986de8580c003c9d47854944a40d2a0801800fdc880e9d29, 0xcf84028001f2616fa109000650805801fa03014a655a009819663ee62dc0e009cce9fb299500f419f08374140e063e00c007ee473003a701e733a031d5042967b8b35a1ce261b454, 0x94ca9fcff814120d0705b659ecc076230c16debf02a944423c3a584387000010180b41399d3f6532a7f3fe05048341c0e0b09685c40e0a2a31588c305b7afc7593086b10a002532a, 0x7e81f52b7710f87e0e5401b3e540ab59f852deaf00c000a01c0207000071789008000602d04e674fd94ca9fcff814120d070382c241ccfec42b887e61b7a16038000602d04e674fd, 0x7eca65551034b65d3098cce6807058481ca863a766afc02931d6b12181800cc711902400cbe8daeac2502c0129955465b2e984c66795c9aa32fa36db5ca5bd4437420070000c05a0, 0x259020bba01015bab30702956f8289718a0200004078ed005f3c40828c5fa4b4d28ca2ab0100006fd7f3fc05a00340367bc02e76e7c200d6ee984096ef0a0ed5e1b10010000c05a0, 0x441480200018071da00be7880fd014a65551974c2633325aaf46c703034ba072510d6c06001d1021e038000601203f71c0294cab4017cf12d566458398860600005fa03c76802f9e, 0x8eeb426ddd806d1e0a0000c0c078900c00030301e22030000404700380002023b0180001011c8060000c3804007e80c038e206802f9e014a65551974c26333030398eddd1e5c20db, 0xdaa00b65a628f551b06d23c20dd0beb766a452bd0468e0a0000e06008ec86b62502d8c5b5ce85bbcb26f3550120000c0207036a23080783c816000181c0c010144e2bb540462331b, 0xda84dbbb00823c2800038082414058558edde60412804403d5080f078000e0600ee8b69a5cbc4081602000e881108580003008180fa8792002f19ddc6f571d0a8000e060080824b1, 0xd685000070782c2ac76ef300804003d5ec6e07800020703028240f5505016503185532c76e88798a4528135c0a00018020a0903d55b5400535aa478a5c48da6c7342800008180e02, 0x71d5e22c0200004010300c140f2d8122715da85231a1d32682ef10986cfa8f1001000010303c1412026d429a10869826170200002070300b6ba10869928170d154200003005ba98, 0x69a68a28f4709814000202816040001c0daa0be78960b000180e02008281e041e1e41649d31136c4704aa01400018180e0a0244c17902582c000603804083c071e5e22c050000204, 0x30041417cf01016ab67838320c59be0a9b462949b40f78888180000a69382b52294d22373a88de0f00004047d4a23c3a7c470981c00008180417cf01016ab63b7436673ea503a7c, 0x363b1b4265303f63cdd7014000203004080b5582b660c073d11c7c363684ca6358440a56740d41e0001c4cc80c0000c02060381016ab0503226253214774b92198d6081068280007, 0x280006010381808050538893137967896ab3a945e39a63bcd4c2a7c035088b1d8100001028101049db331a00a0000c0f13c7820000203004080b5582b66050633c1cf43e0451c08, 0x259d5059a3fb1de62c530a95ee52280c0003038140c040082a279079061bab3259d5059a16144fef3530a95ef81e9758a0c000140207036d4923c5b82c000401004f40a0001005a0, 0x1024020004010048c020001001029241800040040a03db02c000a0380c8807000180a79030001406038f00c00040040bb50500006050402000030301c0a0400828171306641e418, 0x60382c1804050140203]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 499360 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 430 42 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 499360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1305968) = true := by decide
private def ptags_2 : List Nat := [0x5e4710005a471000524710005e2710, 0x5a8710005e67100056671000526710, 0x5a481000524810005e2810005ec710, 0x5e68100056681000526810005e4810, 0x5e2910005ec810005aa810005a8810, 0x526910005e4910005a491000524910, 0x5aa910005a8910005e691000566910, 0x562618005ed210005a9210005ec910, 0x5a461800524618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x562818005ec618005aa618005a8618, 0x5a481800524818005e2818005a2818, 0x5e68180056681800526818005e4818, 0x562918005ec818005aa818005a8818, 0x5a491800524918005e2918005a2918, 0x5a8918005e691800566918005e4918, 0x5ed118005ab118005ec918005aa918, 0x5a252000562520005ed218005a9218, 0x5e6520005e4520005a4520005e2520, 0x5e2720005a272000562720005a8520, 0x56672000526720005e472000524720, 0x5e2920005a2920005a8720005e6720, 0x5e692000566920005e4920005a4920, 0x5a9220005ed120005ab120005a8920, 0x5e2628005a262800562628005ed220, 0x526628005e4628005a462800524628, 0x562828005ec628005a8628005e6628, 0x5e4828005a4828005e2828005a2828, 0x5ab128005a8828005e682800566828, 0x562730005ed228005a9228005ed128, 0x5e473000524730005e2730005a2730, 0x5ab130005a8730005e673000526730, 0x5ab138005ed230005a9230005ed130, 0x5ab140005ed238005a9238005ed138, 0x5ab148005ed240005a9240005ed140, 0x8906201005ed248005a9248005ed148, 0xb1062010a9062010a10620109106201, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xa188201091882010bd462010b4c6201, 0x94482010b9882010b1882010a988201, 0x9c4a2010944a2010bd482010b4c8201, 0xbd0a2010b4ca2010ac8a2010a44a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd6820109ca22010bd0c2010ac8c201, 0xbd483010bd083010b4c83010ac88301, 0xb1ca3010a9ca301099ca301091ca301, 0xbd4a3010b4ca30109c8a3010b9ca301, 0xac8e3010a44e30109c4e3010944e301, 0x9ca23010bd4e3010bd0e3010b4ce301, 0xb20c4010aa0c4010920c4010bd68301, 0xbd4c4010bd0c4010ac8c4010ba0c401, 0xbd504010bd104010b4d04010ac90401, 0xaa4e5010924e50108a4e5010bd68401, 0xac8e5010944e5010ba4e5010b24e501, 0x94525010bd4e5010bd0e5010b4ce501, 0xbd125010b4d25010ac9250109c52501, 0x8a506010bd6850109ca25010bd52501, 0xb2506010aa5060109a5060109250601, 0xa45060109c50601094506010ba50601, 0xa45260109c52601094526010b4d0601, 0xbd526010bd126010b4d26010ac92601, 0x925070108a507010bd6860109ca2601, 0xba507010b2507010aa5070109a50701, 0xb4d07010ac907010a45070109c50701, 0xbd527010b4d27010bd507010bd10701, 0x9c52801094528010bd6870109ca2701, 0xbd128010b4d28010ac9280109c92801, 0x9ca29010bd6880109ca28010bd52801, 0x240000000c000000040bd68901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x8940000077400000664000005e4, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e7400000e64, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_2_0 : List Nat := [0x572cc21805e9c14e754935f0479663b0b383003fd783cc100303045e1158c5102a4924004221a1581002140f04c0002c00abf80116954c984e17e73130e4d230800dc49b0459217e, 0x67800626106dfd661045e0d5d51a96117a70bf1b8ea64808bca2d7c11f5f4cf401599851001f4fef13e8010c515e2dc8a51004098c2f178000f0484a1f08004b54aa40018a2c1b7f, 0x59840a253c02f4e0a7bf1d59e924c2f1090a6e021407f11b316e56288016064313e94000288c4c20dbfacc208ba8e12a4bdbf1b8eacf808bd78053ea80a6566914c002422b316e60, 0x9b259ccdb8b130e44f6914c008638145160dbfa7d4ea4599b8215faf14cc35b84beeba0591c91612593c98a6003aa19084f6e331402404260c2003f9f599012794c0031459841b7f, 0x3e84309045e9b8eb6317bed796502915382f0059ecc7d00255337e30800625342a1ea15184d48c2954cdf8a6000681d6661000c57a5385212a15117d48dc53001c0628b4314d2b7e, 0x914dac17f171846200188be6d7f308bc0031458bd2a99309c12ce68b130e45f690bc002f298c5160d5984209805e9c14e755e1158cc90290d382f0014ca23145d46a5683083548b3, 0x1fc3d1a8f8a2480031170eaeb7430800a23117a2c1a974d2cce02e0858ca7646d0e81a00188bd165106a5d6670082f4a651006030853000c516954c984e0967345898722fb48a200, 0x40be56e0018c585d61b1d8ac8a0b2940fb51b45494800458bca292068c4e0da4fc585d61b1282fc5f73348989f002554622500006296645f8dca3320a1de9f0036a007038000c2c8, 0xc0a120cc4161c0000d4422a26510045a2f18a8546b752ae4647422768bc002f2883516346418548706d2f8e40d00034a23117a2d3ea4483216ea32817d82d243956088b000a1e283, 0x2f3516a2c5f0022d178c21d0b09a8544ab52504653e002f9556c55001122c0d800ead36aba5aeeb6cb6dbadf70289c178c57fa2d1f714baccecde560152e005e3fcea7747b811600, 0x282814743a20a28af928a0cf8cc5c928bcd45a8b13e00224581a974fb157c5528a82c145a225c00448b2f18a555028e87445f5157c008b45e30223f46686f99ba0cf938662e4a04a, 0x1fdb2eb6db75bee171b92cee78162a7e270607019680e00458580f49ad09c058527c000d17a5d3e8442c1b02336225c009722035789f800e87f69ba452ea8f28bfd3e004b8345f16, 0x224580285282f19a22a2514a297628a1f2833e09598b925179a8b51612800073f2bd2e00068bc89164b8390a505028d3ef9141f98a0e0025546254f8005e448b4007a3a8a5a6d574, 0x8b5aae96bb65d6da51b75bee0a047bfd0906638b094008b5a428140016074144a8500116068bc1c4a800ead36aba5b2eb6d28dbadf70500f51e707f83801698a5c434b3500001a2f, 0x250001acd7fb65147735b4e0ad75113404a9268022d178c2f6005866ad26f3846acc34be539dd08d95f0022d002c3351abd8331c5838b0b62c4713238dcc775f00232645a0001b00, 0x802f4284a4a97cb049b55d26ed6b65d6736d28ceadccc9ddbee04d423fd168fb8b81e44b1224448008331c584d000397a0d8045a2f1825234b0cd5a4de70be0f85c9a8427b1d2843, 0x4c9241c008b45e300d25542a35ba9572335daf57ca2ff4695ddacc409280024074581a504ab34027aa2514a2ff25138bccc41ab8081f4a0e486f2620f094006a2e0584a0003a2c0d, 0xaf946ad57ac564484a29acc095a25002a15bae546a42f8b45e31005e96168cd250012a992489001168bc601c24252150f50a8d6e1352ae54e335daa57aab5fab55eb159ad2cc0e95, 0x63a88401f092c56200a0a9d8c002545a2f1806c66351c8f144d6be6697d98793188578c40045a2f188c888c8bd5f000a07a669ac000e8b45e300da8546b62fa9572a719aed52bd55, 0x4f22d78766f2b00a9e00400844326a780c9e004010981381347b73b8dc8e000800e91a4d7fa119e0006c018916254de733a9dcf0748d2c4f92abd66cfd02ec4544d8c7733b65084f, 0x91c924b2606c9cd64a003101d4207000940e8b0353c85281ad9b44a2946087e78be5060e003122c4a9bce6740e06c016344a29459f6a9edb27d6da05b98d6fb81c208ff47dc540b3, 0x912412d23924964c0d93ca6572c4695ddacc3f20df2b100145fe0e912412d23924964c0d8227a4f2995cb11a5776b30fc837ca78000e912401a5035b34fcf17ca0d3c00074892096, 0xb441e894058a53871000359a0e9125920482b97978dd6a354e25d7a24cd2687397400af7983d26a62086a2a93001441d2248035625035b352e7e7cabd06cc2f3514c0f58800a20e, 0x4b48e492593034a2ff4f2c4bb2784ca6572c46a31db113e1b1f2e54997400517fa79620e91259200d281ad9a5d6620df27146a312711729b0ba003a9a5ba930003a44ae06bc91e8e, 0x6d11d147a452a994d358c1fed9451d0906f89bc104a20604954300003a44962eba28947a452a994d35a401a8d2ba31db15471f106d766288de0c5e2686030002ba9e6b0003a4490, 0x3a44904b48e492593034943042a1e530995974def93f335da58180001c4a182150ec184c89200d37a5d9aed2c1bc000e91259200d1227c4a58769bc00e896174005d074892c90, 0x801619a96609c44846140f5ae9e4c2fc3c69582b0d0a6001d4e87673a78000d074892030801619a8d4b07c941a37af48c944c120e2003a9a5c66f000c01d224b26c50bd3a9a5564a, 0x66a352c753a1217adf1421190ff230312806000341d22480c2005866a352ca6019d4e8bd6f8a1909b38ab5840601800600e91035b28601c1586984502dd8b01480c000d074892030, 0x93a109c786ca84901251014000d074892030801619a8d4b2b9f26ba680c0cd94241a140b289b1d8df6c2ecfe69378f960ba4d8140600915112d47a6522940b000341d22480c20058, 0x7c30321a7a8907a06005f40c06001687a174a81801314d014000d184001d224825a472492c991a586680e4e6440bb1151302b7ce84731365424f09288060076489209691c924b26, 0xbc5e6f57bbe01816bd6f8f49c788a5f5eaa10cacc0c00074892c9006924c8cd058001d2201a412d23924964d27944aa5974bb5def179bd5eef92e980141a308011cc4cb50b380cb3, 0x45818000d184001d224825a472492c980606573e5d0f22e9451e177f8907ac814334921942419be6c01802532b0c8001d2201dd01a30802412d23924964d27944aa592ebb4c2ee05, 0x184001d22484280c8d2c33506ec45145e0d331364aca206021349c118180030074892c753a37cc400068c20c038003a44904b48e4925933a0ba5136065bed85d9259a8376330824f, 0x18060d184001d224b241fed945144ea9e82bc1d0bd3d96172cd12830000601834610007489209691c924b2642064ba8d2c33506ec451460af069a18acc15108c109c03000060d, 0x46a3c852c97452603f028959a5f2e2d81800068c2000e91259200c46a3e28066697c925c5e9087eb6030001a30800311ae828a3e28060183a44964820d98485e108481d0d2bc9406, 0x181816bd0608d9a8312b20503f7b00c00300302d7a0e912412d23924964d27944a81b002f962592e980147a468a0fcb8b611800600605af41d224825a472492c9a4f289500c1b00, 0x60000c0b468e990287b20506f905802d3748a23c7a0b143222e22bac628919a3386934aa5d38d683762201861898441600582a4d00c003d9e6810580006251eba40c00068386100, 0xc0c0b2f979aa6068ad418c81d08858e803000503f19ba8180003030882b642887e0b058000c94058fd90b68b850746117888b918a23a23346a4d2a974e35a0d98886a138b6fe, 0x2f979a2d5300380014058743eb30d3d81a07838241a005f2f54e693bb8c1a0003050165f2c332d574b5dd4a02d5f2f56c4c2e384180001a0c16ca74a54b40b0000d028374ab82e0b, 0x68912b372c4e2e850baa205a8926c4d08115e2a4e60c0000cbe5e072e058338903c00060a02c189506a88bc0e07ae01800018505843b0d8e2562b2204408d50bb01e124e83c0003, 0x46a3e17147e1b834bd5981016000181819224b02c480d5117cbc0e243557098300d994ec46a3c830b7e1b0f8e25e99c0c00058743eb30d3d8debd0481e0e0d00018280b0603d98a2, 0x6407938b213044003f2e3216c46068001722030743eec4d2cc263d0d336285806002449603090161d0fbb166130d33492bd0481e0e0b0000e449612019445f2f03890cd5c2606cec, 0x40055e80c0002e4496033341894230dd90921a030005e24355a0983011854b50600244960302c18a22f9219a98210ddd80b0002c0c0c5197cb00d8a0451e0c0028e44f68a0f4b491, 0x5e8240f0706000261087830000391018180b66a8c3e9a598f434108682c00030602e44062f9601b141e96934ca0b87904b205800060b91018185f2c2501a468a268b41765209f4b2, 0x60000606912581624060359a075e9b8eb12081c9560b0000c0eb30b811f807000680e107e81c000b9125a472492c98b0495e941f727960641a00912581624030743eb30d0319a49, 0x9c4e675178c0199a58285d276bdbac6e7a4d8ecf89d1fa04818c4b90b456a2c06800161403090180d66960936a5edaca00c0001cdcbd0680017178c466351c0a58ebf1eb257ab75d, 0xb8001a890585019379c4e675178c01ad53bb6512373db6d1a3b3eb75263f40b7d2a40c6b852e9c6b08a8d408f0bacc341087844005f25b324291415c5e8b00a8440003058501937, 0x54c4ce606000f4b491068007e5c5b030000b0a03418bd4c81c0e0001834180b0a018236389590e4585428c200c000341614064de708908a35fe17088002e850b8000684c0c0d8e2c, 0x801e818000181a00ed28542a22fa948e49259349c0e25653e4a47e8482c00c8608a0f8f9038000c0b0a01c7444308bed57466db2ea5f285b5296eb7dc0e0bc064511e0d7f879106d, 0xc0d0076c892d23924964c1164268501403be50a833e3f1729e6caf02c8e51454bc5920ad40e000649c2800803b44a0d93be4507e61044004676896000c42be4507e6283400ed, 0x230ade8c8519a0d4345594c1600033b6000b03c5c882f114610a0da1d1232bca2855f2283f3140e000181a0085769f1f8b9339d952e447055fe886a0442a000193a07063d1f15c11, 0x1410aa35e120c6946604c2c000181c6323923200b251a49a2528954b25b2f0a8000f17174623d1a8e034000374b280e31033e5dcae172252c6e6d1410aff0b238b31572251988c, 0xae58eca160000d940718818160d4b4dc8822174e6c7129d590693c9f4fd8c1551841669d0f82c004b283682a00038181a1523058c87a6d03400060b368927551af1304f3c84d9816, 0x5806dfe87043f1863b04000060718819940ba8d6ea5683e85a472492c9a4ef9772b8326e9636a5b2f02cc88d339a279789804a1c3c1a84a7164a313154160093c25f27e0d000622e, 0x182c0e3103546b752b41f42c08890d1909b61118209f24955b4080001c6351a956ed07d0b48e49259349c325d05819126e96b6a5e0512918105f2428d78980482000034a33104f7, 0x32582c1b642686912449b96eda51a1408ff7e2e51ce47b9941600040581607031193e1a6d21578483a27928e50987dfeaa0e06c0003189d4dc988907c20b30d0000c5024b682c00, 0x4202001087c1e010000381a6d50b00044801000041500008000606038c4100b220bac3638958ac83406cde733a9e4fa7ec60da91b477392fc0e0018841669d0f86c00030402c0e31, 0x1c0c244aa666e5f9c14200084485d98ff05398e44c690200003038182a77652f0ce8221bdd924005000060603a5449379c1420099b0d8e2562b21c9cc153bb28ce081c2318ed9, 0x10c72216490052f40a8026f389cce80e17043994ec60f85414940e0b5fe0a0025144211ccf6813e0e0000c5f281312900169c9a415001b968ed06800be0a058000e5e072e0580a, 0x34de701706b31fe154a2f03eb35394ccc10570301a00038297a50058200c88448b5a8ed4a0443e0d0002c11178c01c0c0d9b82a70770baf0382d0500198ff0aa51781f3a9dd4e1c, 0x30201361b1c4ac564b29f4140c082cc3e0b2f9781eb80d90c10004a288420b00546d1520500011178c01c160a5e8363211662885a6d04af012001098d28bc048440007052f41608, 0x352f082296482c000303804109612239d2fc8a20808b059860160001804109603455ca8e364381400008212d23924964c07030525089374a97b2c429e9fe8c2bbe19880048000607, 0x6482400030380410961225c14933abe4f8677e2e7040a003fc02084b01c140b6617890b85e10414000480410960b01d126e5ea15fe0a05b30bc485c2f0820d002300ebd0302dc8f4, 0x42589063510340007008212c247402890753a279ce73781a944130fc4d5412058000607032f1b28c8aa38810e648d81400008212c1603818120d76c010a0a441b623135e3648235, 0x8212c240321702848040d8e1019a6c16000181c02084b0900c0a42e0509005ec0d8e1a1b028000304804109691c924b26038900c0b0a4a0272a06af1b20a9742e603c028280001, 0x50000607008212c2403026240a05bfc1a1076831dce84195d98090000c1a0a05bfc1312038041096122cd361f19839989415105d60d0000410960b01d704e23aec1a00018262407, 0x380410961202820b30f82d28a24dc8e4925930264e192e8c88a2902bc25f2d06000020803a58480a0826cbe5e072e0660b00004109691c924b2604c9c0e24033b6009784810f8ae, 0x4b092472492c9813270500a246e5ea24a6b3024252eaf4d864ba0613be1183e87810000305004109691c924b2604c9c0e24082cd36af0f82d4a0c64b0d3833138099709819500400, 0x8080690008000335018000316010000607008212d23124924b2604c9c325d0500a252d449ba5ebd0294d661f0232580453a26002000181c0208]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1305968 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 274 44 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1305968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1759904) = true := by decide
private def ptags_3 : List Nat := [0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x564810005e2810005ec710005ea710, 0x5e6810005a681000526810005a4810, 0x5ec810005ea810005aa81000568810, 0x526910005a491000564910005e2910, 0x5ea91000568910005e6910005a6910, 0x5ed510005ed310005ab210005ec910, 0x526618005a461800564618005e2618, 0x5aa61800568618005e6618005a6618, 0x5a481800564818005e2818005ea618, 0x568818005e6818005a681800526818, 0x564918005e2918005ea818005aa818, 0x5e6918005a691800526918005a4918, 0x5ed318005ab218005ea91800568918, 0x5a452000564520005e2520005ed518, 0x5e2720005ea52000568520005e6520, 0x5e672000526720005a472000564720, 0x564920005e2920005ea72000568720, 0x568920005e6920005a6920005a4920, 0x564628005e2628005ab220005ea920, 0x5e6628005a662800526628005a4628, 0x5ec628005ea628005aa62800568628, 0x5a6828005a482800564828005e2828, 0x5ab228005ea82800568828005e6828, 0x564730005e2730005ed528005ed328, 0x568730005e673000526730005a4730, 0x5ed530005ed330005ab230005ea730, 0x5ab240005ed538005ed338005ab238, 0x5ed348005ab248005ed540005ed340, 0x99062010910620108906201005ed548, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xac462010a44620109c4620109446201, 0xa98820109988201091882010b446201, 0x944a2010bc882010b9882010b188201, 0xbc8a20109c8a2010b44a2010ac4a201, 0xa44c20109c4c2010944c2010bd0a201, 0xaccc2010bc8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd0c201, 0xb5083010bc8830109c883010b522201, 0xb9ca3010b1ca3010a9ca301099ca301, 0xac4e3010a44e3010bc8a30109c8a301, 0xbd0e3010b50e30109c8e3010b44e301, 0xb5223010ace23010a4a230109ca2301, 0xb20c4010aa0c40109a0c4010bd24301, 0xbc9040109c904010bc8c4010ba0c401, 0xaa4e5010bd244010bd104010acd0401, 0xac525010acce5010ba4e5010b24e501, 0xa4a25010bd125010bc925010b452501, 0x9a506010bd245010b5225010ace2501, 0xb4506010ba506010b2506010aa50601, 0xbc926010b4526010ac5260109452601, 0xa4a260109ca26010bd126010acd2601, 0x92507010bd246010b5226010ace2601, 0xba507010b2507010aa5070109a50701, 0x9c907010ac507010a45070109c50701, 0x9c927010bd107010b5107010acd0701, 0xa4a270109ca27010b5127010acd2701, 0x94528010bd247010b5227010ace2701, 0xace280109ca28010b5128010ac52801, 0xa4a290109ca29010bd248010b522801, 0x40bd249010b5229010ace2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000b40000009c00000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x89c0000089400000774000005e4, 0x8ec000008dc000008c4000008a4, 0xbb400000994000009140000090c, 0xc0400000bec00000bd400000bc4, 0xce400000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xe9c00000e9400000e8400000e7c, 0xefc00000ef400000ec400000eb4, 0xf3400000f2c00000f1c00000f04, 0xf6400000f4c00000f4400000f3c, 0xfbc00000fac00000f9c00000f7c, 0xfec00000fdc00000fd400000fcc]
private def c_3_0 : List Nat := [0x50061f24c3e8e56a2a108e99f620028d5044b08005421a2ae68f4700058a23a3ed1c002a10b3e8a002e8f8a6b9a20028e9e4fbddf018a1801f941a850a8945a1001f941a850a8742, 0xb1b5ace0009825bd66000fc8ac0b2801f8fd7f3fe7f4fa050a8d43a81ddf5643da7ec41bb20027f4fa050a8d433bbe9f9507ebf9ff44a085a8e84b0d8ec8009fa82c41f50d8c013f, 0x6b7ed000b23e5f93fa7d41fafe7fd128142a350e827b4f27d02187d13432783f51584374219c0ccf57596cc7d4659ece009fa81f94fa83f5fcffa25028546a1d056aa84209cce1a, 0x9fa829f40a151a8750a29e070fa57589420d02b7c1a007e4fe9f507ebf9ff44a050a8d43a0da2d4a1b13e8eef93c51584b55519ecad63ea304f6b0005ad36a0000818deb48002e03, 0xa350c1a770b51df484b1834016b7e3f5fcff9fd0282f9068303cde5081dde4404db01a003fa38436c005adf93fa7d41fafe7fd128142a350d400d54212c61f033e95c373f1341a00, 0x3b935f28d3c516d6aab0594dc8cb1000ba5367dac013fab31522d34c9698a009fd3e8142a350ea1417e3f5fcffa2036c22a10d168eb97c8e09ea206801f93fa7d41fafe7fd128142, 0x5e80c00fca2582c6787d580013fa0505f8a842110cf635c8580563004fe8141b5aa95084b019d9f6a7d58c2c02b000004136f00800772685eca8d373351813b50027f6850daac4fa, 0x3b8598b53a200e8ea354110d4007e512bc037c930ee163ebeac7451d00c01627e5127f60150868af65c9e0704f7d1f0301a50a553a1e01b7d820f5b1594aa935191043d1d2beca30, 0x180178a3151f0015eaf9a8013fa03f28350353e407568bb1246d28cc9635268ec9e3d28904a4f12a2a00c0121481e0013fa0505f953a200ec22a10d15723827a8806009fd0282fc, 0xa8546a5178cc6a371d91d563d2590498f127944a6540d3b8598a4f003498854068027f4fa050a8d43a0bf2a151a93f5fcffa2552af58acd6ac8f9b3836b75d019aac27ca28e09ea2, 0x1b00c013f01a1564b1353e46cfa0b8dd126a004fc0685591dc2cfa440e4d4009fd3e80fca0d428551a354a86038b93e329f40c6a37554b034eefa6286c06009fd3e8142a350e82fc, 0x78830d4007c3de7e7a404361d0f8800c6cb3430ec72890c9a8f9114ec50f8008944d3a009fbddf036430613eb31c80de0f1061f0002b06220180068b49a66e3500006b1591a9eef8, 0x3f274004c1a058fa9d004fcf50d8743e21118944e29339a9f2733a9dcf27b3e063c468164403001379b1f0013f3d2021b0e87c4006f77c1f168871d86110b34f06c6e6a88a7628f0, 0x1ad10e351dbe910b30dbe4309e0634d2e25438027f4fa0031f8fd7f506a142805468d01a95220754a4c12af4a82d62974cacd36b49dad8300149ae5393b697ca82d0a10c3e89a35, 0xa19ddf4031a505f87d41130a0bf2214486c21b000073f3505cee347d22036164f85c006a01cfdf2367d0d512170ca782e007ca1cd53f4000c6cb3430613e0c692604e36001aa7e80, 0x1b3e67e9f4f061f54fa005e8546a186406353f13514fc7ebf9fe9006834013fa7d002f42a350df8fd7f00c9e0c7f830013fa7d002f42a350ceefa1b06c2c9f1b0027f4fa005e8546, 0x7e1e8180001cb02a0b05800020b7002c013f0180c0140a780c2efc7ebfa8350a151a86367c8313c9f0c3e86a193f1360b04818349f018000c000d8dcfe8017a0bf22f1a8c93c000c, 0x7a0acecb27a8c0d4000f82ccc92b59e99e1031bd10e002999d847a002803e994d1c19e1027998c6927a174d4004d2650491143fd123627801fafe1b0007c0d0b800064425b081a00, 0x570dc6200639f92e524b801846767b5acc7d4609cb2c0361cd5e97000a9e8323b209ea6245000064b198695067032e5ba1043800060b504c8d53143a09236b3d4c25acf978425cf3, 0x39924fcbb751380200110ad9a9d001f518224c001f6621a9340035269f86a006119d9f6663b592e3b411659a76313c8c4005ad855497188dc00313ea087e310009d9a8c188c2caf2, 0x44225423d54019ba180d135ac01002803ea10c2206e89590f6c2aa18934001f448ed10b31e2a08867b32e46e0006ae4201f43b08020650b7430d663a286e4d5d2fd304241300769d, 0x67841ba1863958b2a5618904a73362bc480005a8184060687d42676780420dd0c3edacc7268d09c2a1ea2514005ad844e4c27000fa8c1389c007d4113084bf268001ab90f840030c, 0x3b2c9ea3057000f4a9440d076fb5a0e55200679c01aa2472a4000d45308ce0604ae4201372a88001f0e21d10891da28005d1f23820137a1c0000b5007d42c203229329a371c1aed8, 0x182e65315007d04910bcc25eae0d2bc7b4429cb5732e08225e83b3b2c9ea30570003e0b43aa1123d1e8000c676eae420af0000c173298a46612f41280d47a1233c032d084b9e8a9, 0xf805329a2796924837f8a06c880080016a00fa847a6a06b08486757b3c0218083edacc779bd09a2b19138020001ab816a0258695eba438f5103d0007ccc92a214d721031bd17400, 0x27800763c59938004d0f8d50ec2338199e106e9883035000353e9e429ed024d0fa1e8ac25a99c0cb908599ba184bb5862310000ed88425d149a006cb5cdc3d002c5663b1200016a0, 0x231888c003401d9ae6089880098410fcb40060378bc4f003721635000353e9e82c1a0e351ba510908272d11c676113c44cd158c064f6110013e9e442cc4c38663541c2f2a39d4c07, 0x610d09867031f572090804dca31000353e9e18c1445068391928c61ba1c4400844261435279193a5a351c4c4a72f91800077799c128e350009e3b1196858b803919de6704a388c00, 0x3488dbe7e539998c940e874009f4f5b1088e2719d12c23c8e8b4b30d89870cc0703de446000353e9e3b8d0b41b515b1088e59938ce2644b0870cc0703de434000353c814a41514c6, 0xfa827e1528001287f330e9045700260dc69119f94e5528144ae1f4a238b8550024d38572b801f6c62819948821c940007415ae1046911979bea73c9998c5a001488b6560378e8b8, 0x82c1a0f0884c2868352322944c27d8280c18740280098229483a5a2aa35702c2829c1414504322b16914ae7f6c1f11096c2050000a0f72850001f0a02940e09f85414002f940a257, 0x4fa79524b3c85110b30d870fe8e270987089660381ef20a800763a449fc3e140027d3d02a240e080d110290a7b26a1e8ac25a99c0cb90837430fb6b1304e0909b941400188353e9e, 0x42a781c7a679c01a374702800030a82a03001b2153e9e258746e7f470389cb35a0a59a2b180c9ec0e001fd1c261c14ccecc4a0385ee77b01c9e0e0014ce0b90e800060a80c006c85, 0xb3502a0005a0018011022448251e82878171d8a1640e5405412c00e0e42cfb0e800160c0088112241e2002ea3542a8ce3f5cadc261500510a6b909bd05c2d7a8380015054060036, 0xa800160c0088112241e2002e251e8282a230114ccea801000160c0088142b909875bc0235008001c0b3503a000e82d000c008811224128f4143c0bac81ca80499d4cb90ad98dc1c, 0xa800160c00881420a0705ccf665c854001c0d859f60e0002c18011028500890b89078024d0282ab90983acc1c0d859f602000f15144073d1602e03b39bc770e06df60e0014ccea8, 0xe07444b94d19c02000583002440eae4ce6f1e8880009102842766072780c1072874000354308661c00248cc6564858000b060086cff0a85400030583004368040605440aaa18433, 0x2f98024e472adc8a0f0000d1c84405b0383301269b40b131ad4a566525590c7322443c9e4786080dd5c03c160001369b2d7149b54c592a3201600378f40400058300220010542c0d, 0x2a2980e6d343bc1e0047009b49a0602dfe36420990cb15989052990f27d2c944783d84144eb3422327b03c0029131ad4a5607a9ce61566ba422120c065e40f000e836c70a80080b8, 0x30020d42238160f33db0f4125a02910291d2319a32183d9cebe24b009e4265828000c068041f6c42049120b050781400120f0240005a39080c7f8086c9a07b65ae29440793e94, 0x4fa6c1e0804000104331adc1000649948261652d8acd60db3580113b01c10e604001c054649948261652d8acd60db000e687783c00913310d948c2c951b60d0002818010b94d1c0b, 0x1f3802c0f48b243c0d4802010003303d945b2cb69b66e07800060a0600416808bdb2324425c69c11c8f47cf00806b24b60f0580086635b83c0041309616c0d0000c184b700581a1e, 0x4fa152c152d8a54c07343bc1000018cdb226598e93acd7b0442a004ca2052140003db2262c1ad4a0f0016c526d5303c012306a00bad03b1d5e80d00490540d0000c160a06004884b, 0x6814e6ed07801409e0f034000c051f0180005806700c0002c11170580014018c02c0008060280001958200001044322b16915b02e010000c020a058211c7f012681a0f700cc281e, 0x182c14141f03d084b61024da4a4605400030582810011f03d084b6133c3aa00f81820a176b74e64a0c3b918d636050000a0600c16081f12d840f1b4d1ff33a283c00080084912ad, 0x39a8118ee03125d6bf2282400010403dda72031addca04f22c1a1d23a857c0e08b78220004051400d03a840e0000bb9d8710a000060a05804963e6103d08140abb40c6b2422c1e00, 0x180010a80e0491209000500e090201c00080f811420400004161003375c21a2eb0812000780410095c875401f0304142ed75b74e61a0c3b9ac6c4611492bf030001e0104044126d, 0x2000040f470080002079fc06000100c04000407c1a030003c160801ae40c09298093402000200e03502781a1350b781c030002c100c018040eed0307c08092eccdc6e29a2b15630, 0x601021c4020001005da010000802eb018000802018140400010201a030000c0408448080003010055a040000c041201800060202008000a058d842ff]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1759904 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 241 38 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1759904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 711328) = true := by decide
private def ptags_4 : List Nat := [0x526710005a471000564710005e2710, 0x5ea71000568710005e6710005a6710, 0x526810005a481000564810005e2810, 0x5aa81000568810005e6810005a6810, 0x52691000564910005e2910005ea810, 0x5aa91000568910005e6910005a6910, 0x5a4618005e2618005ab210005ea910, 0x5ea61800568618005e6618005a6618, 0x5e6818005a681800564818005e2818, 0x5e2918005ea818005aa81800568818, 0x5a691800526918005a491800564918, 0x5ea918005aa91800568918005e6918, 0x5a452000564520005e2520005ab218, 0x568520005e6520005a652000526520, 0x564720005e2720005ea520005aa520, 0x5ea72000568720005e6720005a6720, 0x526920005a492000564920005e2920, 0x5aa92000568920005e6920005a6920, 0x564628005e2628005ab220005ea920, 0x568628005e6628005a662800526628, 0x52682800564828005e2828005ea628, 0x5ea828005aa82800568828005e6828, 0x5a473000564730005e2730005ab228, 0x5ea730005aa73000568730005e6730, 0x5ab248005ab240005ab238005ab230, 0xb1062010a9062010a10620108906201, 0xb9462010a946201089462010b906201, 0xbc862010b4462010ac4620109446201, 0xa18820109988201091882010bd86201, 0xbc882010b9882010b1882010a988201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8a2010b50a2010bc8a2010a48a201, 0xb44c2010ac4c20109c4c2010944c201, 0x9ca22010bd8c2010bc8c2010a48c201, 0xbd242010b5222010ace22010a4a2201, 0xbc8830109c883010ac483010bda8201, 0x99ca301091ca3010bd883010acc8301, 0xbc8a3010b9ca3010b1ca3010a9ca301, 0xa4a230109c8e3010ac4e3010bd8a301, 0xbda83010bd243010b5223010ace2301, 0xba0c4010aa0c4010a20c40109a0c401, 0x9c904010bc8c4010a48c40109c8c401, 0xb5104010acd04010bc904010a490401, 0x924e50108a4e5010bda84010bd24401, 0xbc8e5010ba4e5010b24e5010aa4e501, 0xac525010a4525010bd8e5010bd0e501, 0xacd25010bc925010a49250109c92501, 0xa4a250109ca25010bd925010b512501, 0xbda85010bd245010b5225010ace2501, 0xaa506010a25060109a5060108a50601, 0x9c906010ac506010ba506010b250601, 0xbd906010bd106010acd06010bc90601, 0xbd1260109c926010b45260109c52601, 0xace26010a4a260109ca26010bd92601, 0x8a507010bda86010bd246010b522601, 0xaa507010a25070109a5070109250701, 0x9c907010ac507010ba507010b250701, 0xb5107010acd07010bc907010a490701, 0x9ca27010bd127010bd907010bd10701, 0xbd247010b5227010ace27010a4a2701, 0xacd28010a49280109c928010bda8701, 0x9ca28010bd928010bd128010b512801, 0xbd248010b5228010ace28010a4a2801, 0xace29010a4a290109ca29010bda8801, 0x40bda89010bd249010b522901, 0x3c00000034000000240000000c, 0x94000000840000006c00000054, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x8a40000089c0000089400000774, 0xab400000aa400000994000008b4, 0xb0400000af400000adc00000acc, 0xcd400000bcc00000bc400000bb4, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4]
private def c_4_0 : List Nat := [0x589c0261779b3000952c1b100212bc34de9d121703c1d43b3000c6660b0b85c00325c25c2e0026b3607bf1fa639b801168d914c022010938a6c0008069fa0f46226453000849c535, 0x2e2580ade0a8b57c5c001703ac9150b1e45c004d81ecc31829fa119c09d2a533eb30013908bf41e563e9f4007e461601efd9c800d8702c0892b38004d81efc7c8459827361c4b031, 0x2e000d271200ec4d04471b400cc0d1726a11464e0d870079612ab11485de65c00330201a2e3f41e8c44c363b300d849945c00330201a0889d189507960fafb29964429d86890da88, 0x380026e5c0898dba6d472556227098a4e029004dc22582ba011c003681d1a0808b98da0072bc01e08469b4005c01188228c0383ddef17418c20f9368861a65350eca4793c1f90034, 0x290280104108ecd270001f8a5173d0f400297dcda6e5c089c12a583620042594d2761a65582d1267d121bc543b05391c2c93cb94083d0e9cc3a0014cda6e11139b0e2585885c5ef5, 0x9b844141a083ec7a8c2e1b04e214ec34ca244407452f0598105ade0e80076772d079b081301312a29003b1da040e8026e5c08cd852fb0e9b40e0a783b47a708699476793c0d0d480, 0x1087401048b1942200051a4d8580794865298219420008b9f01e009b8281400088281e8c4686814009b970220a0d04118fb0e960a4c18b954d518444104319383c00e049c3901400, 0x27d40311e800200a04a281c27359b842f83194df6c32b0a4012904824000a0809cd6580e840001d86ca4421d000443a6e108a23f2c59c7a5a1b971dc771997c603a00984ccdd34, 0x1971c2362209924742007cea36000a47a0a08025140e4b819bc16110c5c899218560614158b928b12e0d888923a1003e753280142a8270f1aa7530170008b3405205032290d5043, 0x81b1dbe640fac4ea401fa41584a22000523d128282009450392e066f059c8364590c290363b7c5e1f589d4783f548d8000a0802514294b8181ce41eb782c155f40c282b1722528b1, 0x8025140e4b819bc164cb117c2616055288b0a31ca04d3aa84704556098002229a605600148f44a0a08025140e4b819bc16328d8c6440a0ad128b4d854160b0000c16e1058007b02, 0x199cd60b2996466c42b0e152030026186bb05a657c2a05800146b338e0ac571cab0160005040128a070a52e066f058162b72098b2574c0c4861581b8428034480c000b148f44a0a, 0x2000a656618a4001182c1865075206c4e000582a2e7c2b14d80260027938310800006fc7e98c160005040128a0700cb06b0789c7a5212be1f66301800200a04a281c294b819bc16, 0x523299b09181056300984c6662d234ca683b8539a165b3a8f11f0c02000220b128f4060a3188939058309a0e270d8a548d0650c082b1804c2622d454c876ea3117de09b3a8fc0866, 0x500c1604339acac221d290a2256012e3a830180014043599c1656110e8065319aa84a000580c4a3d08010ac2213b0184590200186c42c88800110503c080b128f407058341c3708, 0x5d8ec8064213b9eebe1f174727350834d01c11a3c0800341d8381c0000dc00a202d0160064380b60a00044084965389763b20109dc3e2ea9408000188870c87014080a65a0f00800, 0x28a9064c05f9406ecf5595016000181074a42887190ad058e08e646040c971d4184c3278020004438022915a1c02000064a570e0445164108161c000e08eba0580022040592594e2, 0xd99e1a9d0f0b58c270509832b93f15034fd3788c460001b4c4ce00109ce4270018878a3338084ef12f01d0a2700020c08613800c8133f22432178189800da6d9844a000880c08a3, 0x32284c195d89000b34b880369d120785ac611801b2d73082c00030228c16222809446d96b984080001a8c46602d381dd22139b00c8a13065762300080369a1380006a37125d6820, 0x8810054e3360861d0f1500176263222a060607051bc2a0000c48c851b2e3a83138e0383a2489976290000c48a30e2b4380002089805213800060428888a00b11980b4e0774884e6c, 0x1809c0190985e04020002004077800800031228c521c1c089804b0e00006291232146040e0e892b35d968544032488cce37740c4c2e451b80c2136070001101924b5199144a3111, 0x132280c6c0e884202e0200006e318800223b160003829138e892bb158015aae250a80003640a400035189c00240e094a01c00044061c020898027193ea527707229101a458084800, 0x1c0705249122ce04be1610244ee0e85c308b0e0017cb314a290606362000a96179b83a1b650740049322f8480002130a0a60e00008240e09c5238150e8922b59990584081c8c62ee, 0xe80034024587000042c8cc382a1c088244c28a9c2400610a852475e99091027f874241200048ee4b8ea0c240009229064b521481c240900006fa1200030193c8740004199647422, 0x2802c4a2686c8836014b804001213888a00b128711288130ac5e330c85c18f6130005e1d0c81966330000dc02f000484e222809408593001d6cf0310ac0023070200c1d1300006e7, 0x129dc125061148480e4522034023f808001213888a02505804ce203625cb460913b9140600800242711140162502164026c4006c350d44a20562f0b8618eb2060143a01000484e22, 0x8db04aaca06470244d2a35904fd30835082200005700f8b9ed6e1709000224106000231a02000231901000080100800b21213804a20212814a0c200800223202800242702164a2a4, 0x1b380600008162f18010b18237078884ca126b01841227031aa18439d83834241c85e0a2f3c030000182814000083e2e1a0c22056150c00006f41580006ab1300002058bc600404, 0x8c3040437160123603279cd42557103238126c358a8617ea101a03000040a0f018944e2924b508e173a00c000102c5e3002163041e18138a492e22a80c9ac23d9382ed5811900600, 0x4e88800030925c401b0f2743000088ecc0ee1f174e60636080369a09000020c0183d82b8090149219059b09a20689185a910280023173546037194b8ec0a00138a49204000040b17, 0x830060d230d5a2c60908ca89774a88405e4a83400019800ce6a12a05424234bba5fa20069ad2a8b03834013068b58c284690542a009800c311e62c80449716180baee0c000401e, 0x9800232606800020c9800c0b210c03426124bad4406b4a81d128b0d01401304105426000600c1a13231cc2a1636080362d4e83400019800d78d17f048c89780880d6130ba242600, 0x10881940500179daef310140003060100a25068b03004000605e5e783c4c418000052e304a979e0f131060013098c91b8af994962b0e06c3e4e139405627140680023110a8002310, 0x20099403598b00a27200c52a3d08084040001811662c0289c80ee1f48805182eb60e71203054d8130d830040087c3818000181166051282c2405000040604598b00a951887c7a10, 0x8e80c09070783424170900022287fc04c8120040a066408801128b0d03400021009c522a1811e05033201400118301000118280c0001018116605138a48095010ba0503320080001, 0x8800120d0a05c32110a000120d0c0385e2b0401c2c1475850008a440703000090602400010844929954ac367707229101c0c000040101811481b838152a1214ae0c028710480001, 0x8020307848d22f4a8647a1102000041204a90d2030241c96972d4883006773b0c06213bbc543f01800040134824300e12050d60f1e9492e066f0742c111487cc025048005c11, 0x4a8647a11040000406021a4380d04a912ee225865022f0501de00a000300c1506000180609830000302030180001810d4060000e1a040000802123480e2e0f068101007783c4c403, 0x401c0800028052a0100020080d020000a01358200003030400a29180440a000300c20051287c0a000101818095202097124b9680c0000810106b1ea0c161f04000040134828102f, 0x60102008b4010000419120180002036c00400020300c3c0300014069d0180008010118002000102148770a008000400bc1e262020000801]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 711328 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 216 38 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 711328 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1824416) = true := by decide
private def ptags_5 : List Nat := [0x564710005e27100c01b28b0c00f28b, 0x5aa710005e671000526710005e4710, 0x5e481000564810005e2810005ea710, 0x5aa810005e6810005a681000526810, 0x5e491000564910005e2910005ea810, 0x568910005e6910005a691000526910, 0x5ed310005eb210005ea910005aa910, 0x564618005e2618005a2618005ed510, 0x5e6618005a661800526618005e4618, 0x5a2818005ea618005aa61800568618, 0x5e6818005e481800564818005e2818, 0x564918005e2918005a2918005aa818, 0x5aa918005e6918005a6918005e4918, 0x5ed318005eb218005ed118005ea918, 0x564520005e2520005a2520005ed518, 0x5e6520005a652000526520005e4520, 0x5e2720005a2720005ea520005aa520, 0x5e492000564920005e2920005a2920, 0x5ed120005aa920005e6920005a6920, 0x564628005e2628005a2628005eb220, 0x568628005e662800526628005e4628, 0x5e482800564828005e2828005a2828, 0x5aa82800568828005e6828005a6828, 0x5ed328005eb228005ed128005ea828, 0x564730005e2730005a2730005ed528, 0x5aa73000568730005e6730005a6730, 0x5ed330005eb230005ed130005ea730, 0x5ed338005eb238005ed138005ed530, 0x5ed540005ed340005eb240005ed140, 0x5ed548005ed348005eb248005ed148, 0xb106201099062010910620108906201, 0xa94620109146201089462010b906201, 0xac46201094462010b9462010b146201, 0xb9882010b1882010a98820109988201, 0xa44a2010944a2010bd082010b488201, 0x944c2010bd0a2010b48a2010ac4a201, 0x9ca22010b48c2010ac4c2010a44c201, 0xb48830109c883010ace22010a4a2201, 0xb1ca3010a9ca301099ca3010acc8301, 0xac4e3010bd0a3010b48a3010b9ca301, 0x9ca23010acce3010b48e30109c8e301, 0xaa0c40109a0c4010b5243010ace2301, 0x9c904010bd0c4010ba0c4010b20c401, 0xaa4e50109a4e5010acd04010b490401, 0xa4525010b48e5010ba4e5010b24e501, 0xbd125010b49250109c925010ac52501, 0x8a506010b5245010ace250109ca2501, 0xba506010b2506010aa5060109a50601, 0xb5126010b4926010ac526010a452601, 0x8a507010ace26010a4a260109ca2601, 0xba507010b2507010aa5070109a50701, 0xb4927010acd07010b49070109c90701, 0xb5247010ace270109ca27010bd12701, 0xace280109ca28010bd128010b492801, 0xace29010a4a290109ca29010b524801, 0x240000000c000000040b524901, 0x54000000440000003c00000034, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x8ec000008dc000008c4000008a4, 0xbb400000994000009140000090c, 0xc0400000bec00000bd400000bc4, 0xce400000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000cf4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c, 0xf2c00000f1c00000f0c00000f04, 0xf4c00000f4400000f3c00000f34, 0xfa400000f9c00000f8400000f64]
private def c_5_0 : List Nat := [0x93ca1bd1d8fc7a432291c81bee07ca2df6fc7eb098e92719d830e560ad1cc5273ae8aea81e3a0f45b0015cb6d66c9c4ae008e369b7244a2542b200037a3d288fc823e006f3dcf2f7, 0x371c59d37002c998569b0002e486b4d4007d4407dac006f2d0ec4927959809900378ecb23718c88b14e301101e140d01e0754b249649192649200741e8f4002715474a95a0023895, 0x9148e405f24b717c152b9d42eb16b2088648188d93049001d4ee786e1d4005f2bae0ae008e4763d279416e52de95cb1bee071391cce73d2523f219148e40dc5f2c26b36319bd8072, 0x3b80088054416c011c612482649004724f286f4763f1e90c8a472094cadbee04a16e58b471391cce73d265b9379a9266c8e370596216004724f286f4a63b1e9596e58b44aa523f21, 0x6f4763f1e90c8a47200b124b6963c06d7cd6222c999362ead4b60009c90f0008e49e50de8ec7e3d219148e401692bf4b6f97e3ecb6006f4d9326e3196d7cc0931c8ee5b003394428, 0x15001f2fc7d858011c93ca1bd1d8fc7a432291c802c492d9d828dc5f35898482502d0c963c1e93031152090042058003c28549e800ad560a01c7c3c00016ad14040f80b004724f28, 0x3701800b04d8c0600028190409b06800d6c0389400c644d8954c34132fc0c00149c430493bb64dc0d68b340c0600124b06e4132d44091a26c920059330b04900472030e282d51a13, 0x4c0c41a0005c724f286f4763f1e90c8a472094cac2cfd970181a06004723b1e6f4bdf3007dbfdf8fe06802390784c2a170c86c763c2a45a412895282d51a760c3040c0d1819da8d1, 0x9647e432291c802cd65a02c3c283d2fc86759b18d802a4a071320749b70644847080a0a34002416003f941604824000de075092000050633854006f110980d3d058004c9b0ec909d, 0x481c1e1167920006c36b1c3c008e018fc793e204741d00259281b0b001e2ef0580239278eb7a3d2894c7e57219148e4006962d02cd605a04381d4b018011c93ca252de8ec7a5606, 0x2f99d6005004702c1c0e818f27e753add8ed7982caa3a54925089213124011c031e4fcea75bb1daf3058e8aaa90f1782c1b419266c4a0bb6892009b274624a001b996483ab009200, 0x75bb1daf305a412a1d21ac4eb3604921806b6112c68185426cae1d0012638160e0740c793f3a9d6ec76bcc1684490e44c8721ac4ea349b3700e3252268409062b180a5212acda89f, 0x63b14d6050001638063f1e4883b9b2083a3819835b40d0029548370e80238063c9f9d4eb763b5e60b0b0700a1d4387840170d3700a009b30090200012638160e014368e031e4fcea, 0x1d894011c02818f2bc3f49e552b96cc263329982c3a0d100b1b0d73903400cc6018c40000307466766e034011c6d36e68944a85416008e018f27e753add8ed7982c0a0d441f43a24, 0xb01da6d23782c00de3c818011c031e4fcea75bb1da05643b9e0f379014011c031f8f32702af2552b96cc263329982c1a250b12440173b3700a0007b61ae722480238063f1e5047d, 0x161f06828583875232a81a1448024d61a49024010f0b072061e484110ebf358e924be40a385a5150274120900078ea140db0d246b0a0021eee5a1a9da815fbb050ea75834010f, 0xa001b0d73903400f71d97cba425c900b4ae05800c0615d024010f033e9f209411f476060043c0cfa7c858380b4e978760924b31544f0a2411c5104800169d87819f4f99b1581209, 0x5383562533d1c5c6a97299446e6738689a3d5722d6e7209b340813002c0ec13602c91a5609801d0970d001ee3b04a70987c7c2e91a402d0214eb00c834e2a932b3ce4d5568c07a9e, 0x7b9803413031d424b10b10c3817439883caa2d2f59265118000af7098188846260ed98f8058591a1c0da39123d0d001ee0503208fa442313076cc7c1f9bee00482d748d0a100b42e, 0xb071022e58afcc41e0897cba8b5dadc3625490f8a8ab088014eae3291d9ebe3409400053f0583881172fd628d0d8451c586a8948ea8131a13611002c17c6812800060a660280005, 0x2f0241200031803423052a8405363b14d60a00015ee230898026062d034ac71051f82c1c408b9624356a24180a00180340608aa8405363b14d61100014c01a09818b40d2b1c4147e, 0x60000a1303028121a06044466e0d8482c1c0ba1d5e62328797aaa0782801360dc402c1b00015629c3a8b9d2160d81d5e9a1908c00cc9b12436007b81486455884400ba5c97c1800, 0x7b84c0c0a4e80c2c1c2204954630f21c223a090000af7052742606018580e1c3703c92480632454cb22a1cf889190b94a34132497c865a1c91cce1e1bd6012001c4180c001cce8d8, 0x2bdc26060527406160b9b838630f21c8acb08848b23f5386c2a8c4894844005c310a41b00015ee0605274dc130185838630f21c8acb088480e9a5d17082a835b158c541127c3400, 0xa1f86c07003dc88d3691bc0e0002bdd54c02301800f702818260a4e9b888030b070247e03aa818cb228b8f803003dc0a0a4e84c0c030b01c386e318790e4508b2c3459113240e00, 0x7a3d4163715a819c6f0580106f60580006160e124f8291c07414000301c1488648581e070000c0e880b1241456149f81400018702e493e2c8523924210140002bdc064603ac8760b, 0x731b9ce9c33268b212490419ebe541bc32d05111dd0120000c4e695184800c7629ac1e0001c0a0e0603829100b14c2016007b814064606408fcea0e8edd62c593b01a44383b5e0f2, 0x3f3a9d6ec76bb840335e8392c10428588c751c13cb29c04328ecdd5bb0c30214523d300100800060b0f21d520f120483a0b0001406f707890190283b7c5e368438198e171be5cafa, 0x6828862010001406f70082cd4875487dd21d12030fcea75bb1daee100cd7a0e4b0402c463a8e09eca3b0d5bac35b26c306b10a291ea84c00802000280dee0b3521d521f74874480c, 0x8d4640e00018080206062a416e93f0740e4e1c0b1380d384d8080001bdc0a01030bc8ce94402804007b80c161f353a4fcea0ea1d52eb1c09018ec76bb8407519af41c964a0041004, 0x649ec2a8c48948080000815ee450200002f72600800037b82c0206062a40404148da200a4401df2fa3111138b204804000302bdc0801030a621178c01c17118944e291b8ac580e00, 0x7b810741102bb9daec753ac0c0000bdc0602020e9c2050e8e102064405838050000c1e2403001eedf7001400010200dee053f3e45efa218459609062c80c200f03c48664d164363f, 0x1808021100800050f0100006017b8e80600013e006007b8040602020e80a061b35902160e0080001]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1824416 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 146 45 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1824416 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1564592) = true := by decide
private def ptags_6 : List Nat := [0x5e2d50005a2d500005e04b0003e04b, 0x566d50005e4d50005a4d5000564d50, 0x5e8d5000568d50005e6d50005a6d50, 0x5a6f50005e4f50005a4f50005aad50, 0x5ed150005e8f5000568f50005e6f50, 0x569350005ed250005ab25000569250, 0x5e2e58005a2e58005ed350005ab350, 0x5e4e58005a4e5800564e5800524e58, 0x5e6e58005a6e5800566e5800526e58, 0x5a505800525058005e8e5800568e58, 0x5ed15800569058005a705800527058, 0x5ed258005ab258005e925800569258, 0x5ed358005ab358005e935800569358, 0x5a4f6000564f60005e2f60005a2f60, 0x5e8f60005e6f60005a6f6000566f60, 0x5a50600056506000525060005aaf60, 0x5a70600056706000527060005e5060, 0x5ab060005e906000569060005e7060, 0x5ab260005e926000569260005ed160, 0x5ab360005e936000569360005ed260, 0x5a4e6800524e68005a2e68005ed360, 0x5aae68005e6e6800526e68005e4e68, 0x5ab268005e9268005ed168005e3068, 0x5ab368005e936800569368005ed268, 0x5e8f70005a4f70005a2f70005ed368, 0x5ab270005e927000569270005ed170, 0x5ab370005e937000569370005ed270, 0x5ab280005e9280005ed180005ed370, 0x4908200041082005ed380005ed280, 0x69082000610820005908200051082, 0x421020006d882000650820004c082, 0x621020005a102000521020004a102, 0x6d902000651020004c1020006a102, 0x5b202000532020004b20200043202, 0x652020004c2020006b20200063202, 0x6db02000653020004c3020006da02, 0x5190a0004990a0004190a0004c382, 0x4c10a0006990a0006190a0005990a, 0x5298a0004298a0006d90a0006510a, 0x4c18a0006a98a0006298a0005a98a, 0x6da8a0004c28a0006d98a0006518a, 0x6d992000651920004c1920004c38a, 0x6da12000652120004c2120005ba12, 0x4c3220004c39a0004c29a0004c392, 0x53b2a0004c3a20006db2200065322, 0x4c3b20004c3aa0006db2a0006532a, 0x10240000101400000ffc00000ff4, 0x110400001054000010440000102c, 0x11240000111c000011140000110c, 0x121c00001214000011340000112c, 0x123c000012340000122c00001224, 0x13340000132c0000132400001244, 0x13540000134c000013440000133c, 0x136c000013640000135c]
private def c_6_0 : List Nat := [0xdd7f66688cdc004a4c83dd00db4a7e67668ddc00847f764b757e25db001a1719d8c2d975da4b84d8004a4c99da002dc3d900302f7bd800c0181a00141a179117, 0xd3a5cfe51b858940e60080771be500e3ac6b6d8ce4006a6c8ce300758331324c9ae20032347ae1001adc19dedddf8c6766ace0006968acdf004d4b83de00dc17, 0x3fcc85c8cc001a1719c2db4a3f757e88c3253f00d31719c2dbe24a75d300c331e200d34d4b83d300e1e24a3e9ad3004b4ae4b3e6777a31d3cf853e408f3e0033, 0x7b493396e900e9ea6a87e9008a8147ea00178d191682e900c782e800e74b4ae417788124e7007e7521e70074cc7cd8cfe600c7cfcf00d198d8001ad8d4cde0d3, 0xe9710a3ce23132c2a2083200757a333497a29f5e3c9c3c00ad71728c6b67aa71006d69aa72008a816e498f834771006e7172b86e00e8ad171909c2e275e92478, 0x101000201170100cacbb800c01815cd828200c01518c97200e77c3210a65e00c7171906c2e2753cad5e34969e10350eb710007b783349965e004f4e843c00e8, 0x570057a897174c3477570057815700e24b4a57c6acc522cb00245797570002e24d4bc199949b33340b5ba2c10002e24d4b9994330b959d37c100c0c10200c7c0, 0xcb00e702e25704940b5fda333437a29b5bcb00959d37370095a8220cac78245f00e702e24ac6c53322ac2478970c04a1af5d040002e2cb940b565f574d99ab23, 0xc015188b5e00e64d4d004d7daacc4d005e721a82e8b8094d00cd1ae793e91719094ddb4a7ea75609004d4c844d00dee44a4c83e9000174cbcd00e7c118cb9115, 0x1916c9d0cad2240024db17814f7e75212100e3cdac83db004f4eacac005150accd006b6d248cab78172400514fabab004d175e84c23ce275cc0016198b8400, 0x1679390072042400c01815ca7904004dcc21c0021a16e2917ccb5724d5d7af0339944f04030021c057cb0b5f962f95379dae39390021c00b50515f5f00d4d5d5, 0x3c57757ec3d9257f888d50432b26b0783f707c9206a75b9f3b64a3b50e03002bc32b005e504e437e758384c288c32543003c7e6b6a8d5700191639d0d1390019, 0x2b9e605ca02b003a38a32b00503a38b76235b3a96c2600043323345ededd9a0400a51bb3e9720404008980064085b0c7e91a0e008980440600174d03243901c2, 0x6c23cd770400264a4c832600de262d2e9a2600757a4b302f9a26000477262b9e3a3b0400615d5aaf3b005150a83a0026502b9e3a2b00605c58af7f52cbb33a00, 0xcd810797a8e105a5c2761b7ac425c67e1b00d121290ee1b031278f287750519a27000e292900298f442a772900757a4f4e33349a0e000e0404000426725eca6d, 0x8a781c0500907f760725977a2c27007cc71acf1bad71aad832e123a6770749971b007cc71acf27921b834e4fe4b365e581a507e1971b00cfc71a275051e4b365, 0x257a277caacfe3d87f882389804825001a257526d4dd3e7627001ac2d9e2c398d4dd3e7f7e2525002403047c1bcf8980068cd16e5051a592e4b3b0702705a807, 0x1a5ee80908000324059374250827260a0500e8ad181908710a28302fa20a00777a492e97280074932498d409dedd27a80a27001ae0ded3b37881a51c27001a, 0x2a1a2700c7c9d0cad22a007ce8272ad62700c8cfcad22a00270a2700d7a62700050308e1277cad281b9280074997080073c71a9298711028000805d409d37d27, 0xcd05000380836968ac050003c0040400047e67668dcd178304004e4f3c7fdf17668c0400030508047c1bc7801a5051e10e9a310300030827012508000327d426, 0x270002e24ada94330b372500606137a833da21000b0da10d00676920ab781b0003040519390e21860500291708677e87420e008a8145080003055051df8c6766, 0x19168e160003170405151a91b9babb2402e267691bab7378341c0ddabca8559baf210d00e0c70179cb7d860e02c1e221252733969e38210002e2959a0b34a1, 0x7022b673ac131b12008077161600231f791600030405151a91b9babb2402e2170d81088a4f5116866e416f94992373b10b5356302fafa29dbcbd5912bebfb40d, 0x340b0ca201008bce160077801f140002e20813944eacc622c51300c00b181591140c3a8077231300030d052402e204151a868e165f5051949cdfc61289c56e40, 0xb7a41106007e751d0500030201e0e97d040001721a82e87db80902000304051a24150d120669680813cd1473010100c7011686790e02c1e2066968dfacda9433, 0x81714f51830700260506087a772d2e9a4f49ad0600302f1f9a804f49ad0800067a1f8c808967666e48b2060026054e71ad2d2ed91dc28c0a1fa677549e35633d, 0x8767668d030005908a6720877b461e7f080078812007000417060003010204e8ad06739207089871e1979f0f36b7040073c71a929810e1719f110800c71a5507, 0x6010302e7010003043903000501e8010005017d0600030419050001020306dc2805070847]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 1564592 autsM_0 autsA_0 autsB_6 specs_6 [] 8 8 255 63 184 44 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1564592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
