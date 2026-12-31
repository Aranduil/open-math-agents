import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private theorem hmB_0 : autsB_0.all (isAutWord 7 187040) = true := by decide
private def ptags_0 : List Nat := [0x2e063000390630002b0630000f063, 0x1000f18b000780630006c0630003a063, 0x1401748b1c01d28b0c01b28b1006918b, 0x51c7100049c710005d471000514710, 0x5e071000520710004a0710005de710, 0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x49c81000498810004d481000494810, 0x564810005e2810004a08100049e810, 0x5e6810005a681000526810005a4810, 0x51491000314910005aa81000568810, 0x564910005e2910005209100051c910, 0x5e6910005a691000526910005a4910, 0x5e6a10005a6a10005aa91000568910, 0x526b1000564b100049ab1000568a10, 0x5ded1000568c1000568b10005e6b10, 0x5a6d1000526d1000564d10005e0d10, 0x5a4e1000564e1000568d10005e6d10, 0x5a6f1000526f1000568e1000526e10, 0x5a70100052701000568f10005e6f10, 0x59661800516618005ab21000569010, 0x59e6180051e6180045c6180051a618, 0x5a461800564618005e261800460618, 0x568618005e6618005a661800526618, 0x5188180051681800454818005aa618, 0x45e8180051c8180045c8180051a818, 0x5e2818005a0818004608180059e818, 0x5a681800526818005a481800564818, 0x454918005aa81800568818005e6818, 0x45c9180059a9180045891800514918, 0x4609180059e9180045e9180051c918, 0x526918005a491800564918005e2918, 0x5aa91800568918005e6918005a6918, 0x596a1800556a1800516a1800456a18, 0x45cb180051ab1800568a1800458a18, 0x5aab1800568b1800526b180051cb18, 0x5aac1800568c1800460c180045ec18, 0x5aad1800568d18005e6d18005a0d18, 0x568e1800460e180055ee180045ee18, 0x569018005aaf1800568f18005aae18, 0x5da5200059a520005ab218005ab018, 0x460520004de5200051c5200045c520, 0x5a452000564520005e252000520520, 0x568520005e6520005a652000526520, 0x5e27200049c7200045c720005aa520, 0x5a672000526720005a472000564720, 0x454920005aa72000568720005e6720, 0x4609200059a9200051a92000514920, 0x526920005a492000564920005e2920, 0x5aa92000568920005e6920005a6920, 0x5dab2000568a20005e6a20005e2a20, 0x5e6b2000564b20005e2b200051cb20, 0x5a6c2000526c20005e2c2000568b20, 0x564d20005e2d20004ded2000568c20, 0x4dee2000568d20005e6d20005a4d20, 0x526e20005a4e2000564e20005e2e20, 0x568f20005e6f20005e2f2000568e20, 0x5ab22000569020005a5020005e3020, 0x5e2628004606280051a62800516628, 0x5a662800526628005a462800564628, 0x454828005aa62800568628005e6628, 0x5d882800518828004d682800494828, 0x51c8280049c828005da8280049a828, 0x4a0828004608280045e828005dc828, 0x526828005a482800564828005e2828, 0x5aa82800568828005e6828005a6828, 0x564a2800458a2800556a2800456a28, 0x49ab2800568a2800526a28005a4a28, 0x526b28005a4b280051cb280051ab28, 0x4a0d2800568c28005a4c2800568b28, 0x5a6d2800526d28005a4d2800564d28, 0x55ee280045ee2800568d28005e6d28, 0x526e2800564e2800520e2800460e28, 0x568f2800526f2800564f2800568e28, 0x56902800527028005a502800565028, 0x4da7300051473000494730005ab228, 0x5e27300051e7300045c730005da730, 0x5a673000526730005a473000564730, 0x496a30005aa73000568730005e6730, 0x5e2b30005a4a30005e2a3000516a30, 0x5a6c30005e2c30005e6b30005a4b30, 0x5e2d3000520d3000460d300051ed30, 0x5e2e300051ee30005e6d30005a4d30, 0x5e3030005a4f30005e2f30005a4e30, 0x556a3800496a38005ab230005a5030, 0x5a4a3800564a38005e2a38005d6a38, 0x5a4b3800564b3800568a38005e6a38, 0x51ec380045ec3800568b3800526b38, 0x526c38005a4c3800564c3800460c38, 0x5e2d38005e0d38005ded3800568c38, 0x5e6d3800526d38005a4d3800564d38, 0x5e2e3800460e380055ee3800568d38, 0x5e2f3800568e3800526e3800564e38, 0x565038005e303800568f3800564f38, 0x496a40005ab2380056903800527038, 0x518a40005d6a4000596a40004d6a40, 0x5a6a4000526a40005e2a40005d8a40, 0x5e6b40005a6b4000526b40005e6a40, 0x5e6c4000526c40004a0c4000460c40, 0x5e6d40005a6d40005a4d40005ded40, 0x5e6e40005a4e4000460e40005dee40, 0x5e3040005e6f40005a6f40005e2f40, 0x5ab240005e704000527040005a5040, 0x458a4800516a48004d6a4800456a48, 0x5aaa4800568a48005e6a48005e2a48, 0x460c48005aab4800568b480051ab48, 0x5e2d4800460d480045ed4800568c48, 0x5e2e4800460e4800568d48005e6d48, 0x568f48005e6f48005e2f4800568e48, 0x5ab04800569048005e3048005aaf48, 0x5a4b5000564b50005e2b50005ab248, 0x568b50005e6b50005a6b5000526b50, 0x5a4c5000564c50005e2c50005aab50, 0x568c50005e6c50005a6c5000526c50, 0x564d58005e2d58005ab250005aac50, 0x5e6d58005a6d5800526d58005a4d58, 0x564e58005e2e58005aad5800568d58, 0x5e6e58005a6e5800526e58005a4e58, 0x5e2f60005ab258005aae5800568e58, 0x5a6f6000526f60005a4f6000564f60, 0x5e3060005aaf6000568f60005e6f60, 0x5a706000527060005a506000565060, 0x5ab260005ab06000569060005e7060, 0x526f68005a4f6800564f68005e2f68, 0x5aaf6800568f68005e6f68005a6f68, 0x527068005a506800565068005e3068, 0x5ab06800569068005e7068005a7068, 0x5a4f7000564f70005e2f70005ab268, 0x568f70005e6f70005a6f7000526f70, 0x527070005a507000565070005e3070, 0x5ab07000569070005e7070005a7070, 0x8906201005ab280005ab278005ab270, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xacc62010bc862010b4462010ac46201, 0x91882010bd862010bd462010bd06201, 0xb1882010a9882010a18820109988201, 0xbd482010b5082010bc882010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xb50a2010bc8a2010b44a2010ac4a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd8c2010bd4c2010bd0c2010bc8c201, 0xb5222010ace22010a4a220109ca2201, 0xbc8830109c883010bda82010bd24201, 0xbd883010bd483010bd083010acc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbc8a30109c8a3010b9ca3010b1ca301, 0xac4e30109c4e3010bd8a3010bd4a301, 0xbc8e3010a48e30109c8e3010b44e301, 0xbd4e3010bd0e3010b50e3010acce301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bda83010bd243010b522301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010bc8c4010a48c4010ba0c401, 0xbc904010a49040109c904010bd4c401, 0xbd504010bd104010b5104010acd0401, 0x8a4e5010bda84010bd244010bd90401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e5010b44e5010ba4e5010b24e501, 0xb50e5010acce5010bc8e5010a48e501, 0x9c525010bd8e5010bd4e5010bd0e501, 0xa49250109c925010b4525010ac52501, 0xbd125010b5125010acd25010bc92501, 0xa4a250109ca25010bd925010bd52501, 0xbda85010bd245010b5225010ace2501, 0xa25060109a506010925060108a50601, 0xa4506010ba506010b2506010aa50601, 0xb5106010acd06010a49060109c90601, 0xa49260109c926010b45260109c52601, 0xbd126010b5126010acd26010bc92601, 0xa4a260109ca26010bd926010bd52601, 0xbda86010bd246010b5226010ace2601, 0xb2507010aa507010a25070109a50701, 0x9c907010b4507010ac507010ba50701, 0xb5107010acd07010bc907010a490701, 0xa4527010bd907010bd507010bd10701, 0xa49270109c927010b4527010ac52701, 0xbd127010b5127010acd27010bc92701, 0xa4a270109ca27010bd927010bd52701, 0xbda87010bd247010b5227010ace2701, 0x9c928010ac528010a45280109c52801, 0xbd128010b5128010acd28010a492801, 0xa4a280109ca28010bd928010bd52801, 0xbda88010bd248010b5228010ace2801, 0xb5229010ace29010a4a290109ca2901, 0x728831106a883110bda89010bd24901, 0x7ac8311062c83110828831107a88311, 0x73483110730831106b08311082c8311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0x83ca3110734a3110730a31106b0a311, 0xbb163110ac143110abd43110ab54311, 0x8b58311073583110ac16311083d6311, 0x7acc4110828c41107a8c41106a8c411, 0xb3d64110b3d44110b354411083cc411, 0x73545110b39a4110ab9a4110ab98411, 0x83d651108b16511083d45110b354511, 0xb39a51108b58511073585110b416511, 0xabd4611083d46110ab946110ab54611, 0xa3986110a358611073586110ac14611, 0x94144190bb9441909b944190bb54419, 0x9b584190bb1641909b1641909c14419, 0x9b9a4190bb9841909b984190bb58419, 0x828e51907a8e5190728e51906a8e519, 0x6b0e519082ce51907ace519062ce519, 0x7354519083ce5190734e5190730e519, 0x9b1651909c1451909b9451909b54519, 0x9c165190bbd6519083d65190bb16519, 0x83d47190bb947190bb9851909b98519, 0x735871908b167190bc1471909bd4719, 0x829062107a906210729062109b58719, 0x731062106b1062107ad0621062d0621, 0x83d6621083d462107354621083d0621, 0xa3d48210a3548210735482107358621, 0xab9a8210ab988210ac168210a3d6821, 0x829272907a927290729272906a92729, 0x6b12729082d272907ad2729062d2729, 0x7354729083d27290735272907312729, 0x9bd4729083d47290b3947290b354729, 0xab167290b4147290ac147290b3d4729, 0x73587290b4167290b3d67290b316729, 0xb41e7290b39a7290b3987290b358729, 0xa4149290bbd49290a35492907354929, 0xbb9a92909b98929083d69290bb16929, 0xab54831083d283107a9283107292831, 0xac148310abd4831083d48310ab94831, 0xac1e8310b35883107358831083d6831, 0x7358931083d693109c1493109bd4931, 0x82928390729283906a9283909358931, 0xb35483907354839083d283907ad2839, 0xabd4839083d48390b3948390ab94839, 0xb416839083d68390ab168390ac14839, 0x9b1693909c14939083d493907354939, 0xb35494109b9a93909b5893909bd6939, 0xab9a9410bb989410b4169410ab16941, 0x521820004a182000421820003a182, 0x439820006a182000621820005a182, 0x4c182000639820005b98200053982, 0x651820005c9820006c18200054182, 0x4c2020006e1820006d9820006d182, 0x652020005ca020006c20200054202, 0x532820004b2820006da020006d202, 0x43a820006b282000632820005b282, 0x63a820005ba8200053a820004ba82, 0x652820005ca82000542820004c282, 0x543020004c3020006e2820006da82, 0x6d302000653020005cb020006c302, 0x543820004c3820006e3020006db02, 0x6e5020006d402000653820005cb82, 0x6390a0005b90a0005390a0004390a, 0x5c90a0006c10a0005410a0004c10a, 0x6e10a0006d90a0006d10a0006510a, 0x5b28a0005328a0004b28a0003b28a, 0x53a8a00043a8a0006b28a0006328a, 0x5428a0004c28a00063a8a0005ba8a, 0x6da8a0006d28a0006528a0005ca8a, 0x6c30a0005430a0004c30a0006e28a, 0x6e30a0006db0a0006530a0005cb0a, 0x6538a0005cb8a0005438a0004c38a, 0x4a1920003a1920006e50a0006d40a, 0x6a192000621920005a19200052192, 0x639920005b9920005399200043992, 0x651920005c9920006c1920004c192, 0x4c2120006e1920006d9920006d192, 0x6da120006d2120005ca120006c212, 0x5cb92000543920004c3920006e212, 0x43a1a0006e5120006d41200065392, 0x63a1a0005ba1a00053a1a0004ba1a, 0x6d21a0005ca1a0006c21a0004c21a, 0x5cb9a0005439a0004c39a0006da1a, 0x4c3a20006e51a0006d41a0006539a, 0x6d422000653a20005cba2000543a2, 0x6c32a0005432a0004c32a0006e522, 0x6db2a0006d32a0006532a0005cb2a, 0x5cbaa000543aa0004c3aa0006e32a, 0x6d4320006e52a0006d42a000653aa, 0x240000000c000000040006e532, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x224000001d4000001c4000001ac, 0x2740000025c000002440000022c, 0x2d4000002bc000002a40000028c, 0x4640000044c00000334000002e4, 0x4c4000004ac000004940000047c, 0x55400000504000004f4000004dc, 0x5740000056c000005640000055c, 0x5a40000059c000005940000058c, 0x664000005e4000005d4000005bc, 0x69c00000684000006740000066c, 0x6c4000006bc000006b4000006ac, 0x7ac000007940000078400000774, 0x89c0000089400000884000007bc, 0x9a400000994000008b4000008a4, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xab400000aa400000a6c00000a5c, 0xadc00000ad400000ac400000abc, 0xb0c00000b0400000af400000aec, 0xb2c00000b2400000b1c00000b14, 0xbcc00000bc400000bb400000b34, 0xc1c00000c0400000bec00000bd4, 0xcdc00000cd400000cc400000c2c, 0xd0c00000cfc00000cf400000ce4, 0xdec00000de400000ddc00000dd4, 0xe3c00000e2400000e0c00000df4, 0xe6c00000e6400000e5c00000e54, 0xef400000eec00000ee400000e7c, 0xf1400000f0c00000f0400000efc, 0xf6400000f4c00000f3400000f1c, 0xf9c00000f8c00000f8400000f7c, 0x101400000ffc00000ff400000fa4, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x11140000110c0000110400001084, 0x11340000112c000011240000111c, 0x115c00001154000011440000113c, 0x12240000121c0000121400001164, 0x125c0000124c0000123c0000122c, 0x12a4000012940000127c00001264, 0x133c000013340000132c00001324, 0x135c000013540000134c00001344, 0x13940000138c0000137400001364, 0x143c000013b4000013a40000139c, 0x145c000014540000144c00001444, 0x149c000014840000146c00001464, 0x155c000015540000154c000014ac, 0x15940000158c0000157c00001564, 0x15bc000015b4000015a40000159c, 0x166c000016640000165c00001654, 0x16940000168c0000167c00001674, 0x16cc000016bc000016a40000169c, 0x16e4000016d4]
private def c_0_0 : List Nat := [0x493526a680049092a4449d985526a5d4c001516a554b0002a8761014e3528004a79a20bc0aa86a92001242460a5520002a74e351aa3800a8a306a30008fc842a28008bc84108000929226a20008d1222610230d84050ed43, 0x153aa7d50aa20712417baa42ec5822c462a0d44d530340d4190ab54aaf4810284f15500013b1e6a32a98004fc9fc745520012740a93445b54400545169540002da5b05eea78005b8b6cbdd4e001522a648893b3082954b, 0xaa60009d8f2aad55c002bc5744d2ab000a9d53ea855449f5440e2482f6a0eaaa8906a0c896aa0aae406ab2a55c554c38906458935410b8aa600096902aacba2ab00025a9f0815565d755c001070528e2ab00053ca7096d55, 0xaa154516a312682ed2026f2775680054ea9f542a881c4905ec14abe58a0d419024338a59765580504191da3145c8dc56559000af55181a2728b6ac0002f753aa7d50aa893ea9d574de9d48393458aae4ce05f5d8ba93406c, 0x2f757574d58064b401a2f2372a954c93b2035591629d1de31536d5e001542a882842c8b4389344d128e5206caba0000e17ba9d53ea85514f89c6a90bb2688b10a93b54aae46385e5a09781855b47957000215458172ad800, 0x53357880a5f42e2883626baa6002a9d4ea9f542a881c4905eeaa5574de0a5629020da946aa000a9f53aaf5574a755c0013b0c155aaf000a9d53ea8551038922a9d59ab406aae028abd56141832aa6002a754fab5542a8a48, 0xbe948788ef1e0a82ac8004dea96a90c7190b4eab800aa753aa7d50aa214923554ab00c819ad3aa8000138265915500054fa9c072aa559aa756aa9800a9c06aa9d4faa15440e2482f7566ae0285d3560190345a0bc8dcaa5, 0x20aae15ba8c1df57000559a9d53ea8551aa8922a9829590af8ce0325d75601455a00153aa7d50aa35512455342d56414ac857c670192e85d75603655d0e2889330a2ab2002a7d4eaa08b49a216aa28c5205572a4ae15b939, 0x4aa8d83f8812029994c86cac293d26258aa402805000a8a02805000abb580790604a7584002bc57557eb00005b4b709a55f00018479a55aba002ad54eab206aa7d50aa35512455305009938aec57c4d01a832480a9541152, 0x4e69b54e8f1aca00127a4c1d02d50aa5e10359000268444206b1800372b9552ae9a9d53ea8551ac2a6480a1753a1b2b107f0c358d2622c1d1588002794de31430a2cac6001312500c0316b026d1e1588001b9a9d53ea8551, 0x4900a4122c5aa800123a450a554c0054ea9f542a8d53aa8922ac81aab557174d580640d169a835e26e552ae501558ab1d650d854ab25564589003f8c54c49b4040ef4a4028001b9ac61b127d64aa41fc582505323a062901, 0x8c31889a4634e31903656500154127d52ac42050921915b590005504c4940618c54248a42ed602a49cd5c134ac4002a2c60ab8002a2c5fab4002a754faa15440524502d54d24035060b42ac800a9d53ea85510149140b553, 0x54b592b0d675235883f8614d55583029100156aae5500d8b96b287d522a440055343e88840d670006e552d50aa354eb1d5aab9590365654e2b9519a362681f6b3564000901568f0acc00156ab956e8f4a924055c0cd56800, 0x52a957286c42e4054c8f31e555927000ac8b004025f4c49385106e18893d14a760bc3a11624e0008490c8c415c9feb4000ac4848408804c5590000c51889feb1000a9d53ea85510149140b553490b4d5f2835a00a4dcae9, 0xfb5a400559aa8a96a754faa15440524502d54d74ae249c4eeab22c4802ec9a27c4f23155b29110487c3624e00093c3025f4d628948800a9d53ea85510149140b553490a441ad64580a16b408049c94d2fa621041b962ae7, 0x5debb41856900153aa7d50ad3592b2000ad759169ac01001c1315640015aeb208157c98837d640008490cd6aac4af941904ad600142ac020b5a8002a5a9d53ea8551aa64eeab22c4802ec9a27c5221c50921f18a1b15b2df, 0x43e866ad55c5122b6a927f5222bab2a3651200129a895181809690515c9f4832994b21f544800ada94d44a8c0de4b56429620aa58000f252c411641050e0956b6800ac05495dab82695b0002ef5da6e57856906a91ab5800, 0x14afd272895220001a82657ca24002c703206916a312722e136a4e00153aa7d50aa202aa9a4502d552acaa549d592b5a89277559162401764d13e2910e28490fa191701f45725e59ead90e07f014002a8551aa75b14b212, 0x58f56174aa3aa69149c9380609c5162d016c9cc2da6a4ce1b2ac800a9156544d5900002aa9a454900c01aaf157ca0c791044a8864305594d69a43ed590001c04206154d5640026a4d628aaa000aacac0a9296001542a8d48, 0xadcaac8206f4335bc000ef0ba866b7000aa81f5112671455b40000a57f542a8a9148a0c2a4035506a58792540c1552acd6cab2002a403548a0c1772f1ac95b0000820fa87eb2000014afea8551a900d5418f24a8182b5d59, 0x2f605d6ca402715c0002d75b04deb8800ab2b5d6c5702704dd5d570000ae51e952032902b800002e4d92055900151645ad00000295fd50aa35201aabe506a46a9a45060bb978ad0ab29bea90b04a95b6b7d565604d948800, 0xb656b97bae4001084b599a16860ccb54e1b2350008d31aa3480042122e45461ae00722fc60ae00010848b9151a63546b8d91b522a1e4795c80e2224801700e0000320716c81c0008f10f22147e16eb9000ae0add5c571, 0x95b2ba578aa8d48746081cae42e40d21245291c9c1390a4ad95e248ae21765897b4d49ae590a20fe95178ab11da0d55a81c0015cab8210917228554b448a0725a8c150c0690e85a482066b981c0008dd1da1d1dc16922573, 0xaa6914182b026c8b1598c8ae800148ca7a90070052bf51293ab9800a8b1aeb8800a8b1b15880042122e5a48a9a02aab846d99f1b235c698d40712b01c0008425a48b9155c236c6c8d71a65acd099f33665ca89532aa55cac, 0x4c820d66000014afd48ca75a00716c570a9122a36835562af941accae31a6b9d5348a0c178d6f0fb5d6ba2b049e5482da2c4982d9488001e4952b6860aea0015fd4806a914182f1aa69bea90b04a95d2b7d6dade002a4035, 0xae60010801c168b3160a63032061242630008400e0b44ac2a91990615e9b5091385784dc2ea634c60007890615e9b47880053aa6d1992d46ca780ca525040cd7908006484d3526b48c2c0510524295c0002d45b698cbdad5, 0x9152324748f182b3248491924b0531d73aec91d228529269211b12d06a06d425760000a15eab60655d8002bd468921230170a40ce49ac446abc95b10258e4ed15ab555631d09a2a1003bd292b6000bc5792b4372ad56a93a, 0x4da98eb9abdaef5e01924748a149318004688f877d780009011b0f0aee0010801c1689585548a91923a478c1920b0648c925995c0830af1e29b531d73aecad923a450a48d9220f0aec0015eab6064ad8002100382d12b0aa, 0x4200705a25615498c60d76520a754da3325aa491b0334c6002bb2104c63055681c168958550af59841ab85760015debc55304e099765700009b6bbd78aa60655e832066bc166000aec8400e0b44ac2a960accae0418578f1, 0x672417949156d2495b0004200705a26352522a4648e42e9211b576182a19608af0d841878a6d5d2b9c7819c578ba8778295388d496d7800123d56d77aec0010ba9d5368cc96a36032949410825821b038ae95ce40949000, 0x6a31d15ab6000ab419aae5e03c0192a047c3bd5b000af154d492920008400e0b44c6a4a4548c91c85c0cab618338247aad9c21b2b82bd598319490000328400e0b44c6a4a4548c91c85d432c10d841878ca4996af651ccc, 0x4c72915e83318c0d17803248c8e4290171de8e96228a4542c08127994800013acc04c411232a04723c01a2a65da0c652000420ba9764700d91be34c6e8d71b16600055aad977aed57a6e5572f01e0a80779045708f937152, 0x1055e0002100382d1490aa50c98c0cca44a4a08414a40000650801c168a485528618298d5b4a4ae009d660262089194faa04348e42901725a1bc1a25e436bbd7687e9480015ea6d18d5c0002105242a80e0b450c3040cab6, 0x5debb41ad7a592b74388284764b52b87e4433843657b00084151add2711c0362408df1a63746b8d8b7400248030b6cbdd7906484013107546b75651388e01b12046f8d31ba35c6caf4001782ee57c6e483abfaf200129282, 0x5935ed242ef5daaf4dc8265ba8ed0e0285d8bacce0700dcb292f17b5ba00082acc54cab4782dd0015ed240185b6a34bda8eaf35e8192c95debb56e9b90508ec82acc54cab49c2c900092270286af00616da8d2f6a3abc832, 0x168a485528618298e52248af6b256e88218c0d01923b5e0bbab32de04d5c07822c48830c2d24b4441fd648004200705a292154a1860ca44c75ed6e83447759924032592b7a382cc8de416375708d83c235a448d21696f000, 0x522b6c052ca57e98ea455348b5d01a8304deb51581525788b05b2c94c89302dadd0015201aa45060bbab607d43e1c42faa35920000e2105b4b705a2630008400e0b44c6a4855286182b2523a45ad2208632120380010801c, 0x57eb2aa1d4806ab5141a635b6a2563ae9032b78779384582d85c27e4f22c14729d202a24000194daa8c5c034462b7800291014afd65543a900d56a2635baa25638195bc4e136aa31700d118add0008b1598b81909e56f000, 0x160b98002a053c4056e800a9a0a6a982aa86bb16a0005d8bacce291000a46a65480541481b4d1a869257302f4920001a82957ca440000a57ea45652dba8698ea403557ca0d6a2dd51354d228305dd5bebaa89000b754880a, 0xc2acaba000aa887d11080144b49260b64584e030ab2ae0002a186c43e1c4414a4ade0016ed5525a4054fd6600150d421084388d96e873202b992786c43e1c65208153420aa4000508b99692a327017d5e2751e529000552, 0x5d6ba1360700bca8d5488150a4d9628b74fe070578234775d0002610e01795eac45522049b285ab20017526c4d80017627a15aa814f1014d8002aa2455a55d10a8b61709b126229ab24d956212010020000a24982d916138, 0xab2bad745744d11783622f4488981181a46c95880a2f0008e0bdac516e06d17a2f0015e40da3845e2b51c0005b4b71460b415a9febc80045887175ae84d8952acd744d01b1320b94629fd278231608d950101ab20011621c, 0x5b806d6a835060bc6ba0004255d114d5349091c0e210168b680dad926e4e55dab45785481aab5af2002a9a4848a91c0e2101835a4414d4168b713281b102991780a21009aaba0009a6b3a6a0814453500023b4622be2f000, 0x18cbbd769b950ab01670b45b95d1412bd20b5e40001816e9211502726ea8eba00042091d22d74af35e9430c118d5a6b4800ae954d242470388405a0b95b4b640dd7a0015d1080aa15e8cebc800aa692122a4703884aba579, 0x47492123052af8001080c1ad2072bd9b95092d5778b40660d16e24847406e6a000038b6a5a569420a6460aef59d2d419cd449096c0c4b5000bb577033064922bd800af534577d690695e8000c105e842bd000ad2071080c1, 0xaf55181a0304dc9ca429460011a80c58c001080aaad207060ce094d35178285580b385a2dc4aca3abe56b5df5f50d8181069212321344009c128ba9c329551a2b0d928c9bac60b4aec0600c0015e15e905afa0001a032, 0x4f31ac9a8738d2aaa350724d75d80001a1729b49b9394853500029b91123e532ad55ca14784a6000a6e44232af75d818ca6001294dca565155f40c24649129813a764f23094500002e095604a600128c13905490a080c4a5, 0x4e14812ae79a8b656bd762748fd15c6d99e2d45d46c4ee84e35c699531aa554ab9592b6574af9635f12c92d4b12c92c8001061c952d7c0015a41924848c0942902742122e454d0038b6a5a23e4551b6678c41751b10a22b, 0x582b58550af42ea754da8225a0605bd744aa8d94f2464268a87905226e8ad1fab2546320420284e089921809012002b4a10916b664501a154a1967000ad2071082f250ab016b0b49172a25a2da59d228554d094a0c924246, 0x1deaf15d9521e0ad52aa363722102f05c0660d968a14496af5218b5031351490004549212ca46062bc429569066071082ce168a19608095aa2a8140c74688d5702144569e41288420eab12a8f39a8002bcd690388416e286, 0x6609d6029d0008424528091923a47ca655a4b51aa9dad75dc7803355ca00002101835e531d690395e81a56b5da6e542ac058c4b48428a154a494e2c60002aa4429291522c5a2dc91923ab4a9b15f29860a5958241878a6d, 0xaf298d602f02100c925248160a751526d26e3bebc29d0015a40e2104df5e460a79494bbeb5aed428ab4dc87e5e0a15600831e609d33a6a4809102d24a0008411aa3a154ab40029d494098192a45dcbc15f13a372afd25000, 0x50c8745a05a8db1a63646b8d6002b4a4804e965230315e214a47828436bb2be48f0009212ca460635a508027050bb16086f1680692948b209228552955404b64780057aa8c9baae0008400e569182a005500c25aa7d6321d, 0x5e21490823f4871ae452179171b05a0835ab5ac002104688e4554a60015a52ca48066ab9230315e21480e2102748fd158ba42723d21c6b91485e45c6c0b42d041a65012b45590a216a17525c8f0008992185a8d8001080aa, 0x5408689688396b22c0024848c14915cd44b20c6b4833420a19608095a22a81427926a8d570102576a4c78d6b0015a52ca480668415748fad60a1608b4034b6647800490918292ad94c3c915d6b16084eb580049096523031, 0x5d8ba81410643a1c4362174b6999340b4144a19110c1598ad95b0004c75a50824649014818d7b18322e532ad25aa55494d400123d152484b291818af10a55a419a109a82e90a56b16928c0d48b04e0a14148a5d82a882295, 0x668d91d8aa182001080c1af298eb481c5002a80612d53abbd769b9580421452800008400e569182a005500c25aa7d6321daf298d4ecd40660601957856c9b4778f05488b0838b1494a740001cad498eb4a1020b35013018, 0x15494978a9851e8ecdc87f168b394ca669693400dc5f8c118667c6a4b0a00811075483c9158b01569dd400001020cd72aa50504e876a8018a2b5162720c22ad0a28000092d3c8ab500002b481c4203056328050b5ecdcaef, 0x5d1522a1a845cd5bd27d54ae0020402124335a0620234fc2d9178004d867175ae84381ceaca2f8bc08d452104908e00d97b58a08c0002348e8d81410157aa81400ad4fea280001c4aa3052ca63ad2840198814908d80c032, 0x515552b800810158909008000a12b35430d887eb3871948a28002845d159aa1a6c0d887d11071145291338804d8002aa570010202b426c000a12b32e6a8693c3621f4441c65256354c8e02f2a9470001532c026c8e000291, 0x2704055629b1de8bc00284acd50c362224701c65226c0009a1330a2470001425665a4066a1a1c46c4051d828034958364a44d09985122f000a26a682952350d31abe014925422d448a09162ae8a9159917a384d88d880a9a, 0x155355fa84052b214882a338421742854aaa3039ae649e1b2b1a385a41c55185e2735813a8f25120000554d51292414abe52350d318080648bc0400045eba17519c45e00169019522a12b322f2104b53621605006951a56, 0x53a00060d5050ca300054d5d2b9c1499c5d4a240054d052a44362ea5d067124800a9a0200d80a001534050085b8b6aa82894920d569a8306c6e54526faaeb990aa54108020002f15dd542a8a96aeaa28000085b4b72a8551, 0x5909f137d43aeaa29582d05b2b08a948a0308b15e10159293c4205b4aa961260ac514000642e642a950422c80015341a83658c0a4152e358c001782f2a8c022a681b58b54c0c2c704e09971ac600150d4eaca58a00253d51, 0x8c52c631aed95d17a544ad9532b2554ab514002a2caa954002334658bc002a2caf5da00163a8bad4b50000301841f908acc0015341aaf25e00200dd75566549582bb5700c09a2455b206161000a9a0d40401b372bb978d46, 0x58e062b4ae906a8a53c9375ccb2159a8e50a3c080a33584002a683501006d452855e0bcaa329d5849bea92e64a95b5662d40302dd22a124524e6b7271578aed520ee0bc3c037a8142a88919ae91d15683624c8cf57259461, 0x5e0b5922d7504ca922f000a86022a681b5dcbc6baaa456009882152466865202bc1d81c52b45e000022a681b514b2aa183558e06122d69060bb978ac216f54937d755609d0a92c9566995278845840000454d036a2965543, 0x6a0200da8a06cb01782f2a8cb16a981804eb1d45000a9a0d40401b514b2aa1ac28bc9bd6b1b9590bc460a8a000022a681b59550d782d6ad551aa92e64a8b52b681816e8651486f26ea916b000a875341a808037178dc830, 0xa9a0d40401b5140a552291a86b096b1b95dcbc570d46048b21228188bc93d308820e2ab9450001081b52aa154228605645e000b0aa682906a0200dac050a670842e14a80c03987e42a8450c0ac5ac00015036580b080054d, 0x1568c657ac755c0605b8814255200054695ebb0370704989a03ecaf001598830285d4864384af0015193e24facc1f574a380e317800084ada854300c84deb580028aa9a0d40401b052b096b1b9528b84810244a917961000, 0x3695096a5554117aa90c845955c1355916e984380814faa08835480008491485eab2002aa808a9a06d62ac75d2062b354b47ab2938939aae0000454d036b081a9b95dcbc6a32c5514a51522e15ac95096a5554117aa90c8, 0x4249d837ad4000022a681b5840d5782f2a8cb15428605663cca92d456006018245aae0016128aa9a0d40401b372bb978a94a8cb16a40845ac9550aa225603205607d4de9302dd48001522a6835372bb978d46514a5161008, 0xa90bc978285584a280401b4a84b62f2941620c06122842356e2f0000115340dac206b521782f2a8cb1542a154441f535ad44a893c58d620015341aaf05e551942ac0584a280401baae9bea92cc1623a14a2d42060605bae1, 0x57ab101a23145c2d961000a860a10b07d0e28891c28a0015341a808036b0945036580bc17954658b54c0c02758e0d8002c25155341a808037521602855e0bcaa32c58bd5b6abad44de8b1662942063b95128a00158aa6835, 0x540622f2bd067520002e3580a98402d48bc00151abd270b50002c606d5341a808052a46a181c5846e5772f15c209122818514af41a2160fa209112385840001b54d052a46a181c58c0d4042f05e4b8cce2e10609140c28a, 0x1715c1122140335300c032506bc1792e6a8d5c00054d0100a45babf4fe0d4632f2ae0002b4214a9a0d6b7800aa431eb4000ac529e68d43aa151960d6200096460d6200155e2f2a310356c0005e0baab2ab800a9a0a404553, 0xa955d800570ae809c1354cae8002b82544d08910cd4d20a0a6ba2bf06b5d0002f05e4a5ea307d5cc93eba0004c2b0153138ae15d114a241715340402916e9feb48b9a86b2ab800003209aa6574000985602a627095136aa3, 0x26a16d28a720008411aa9915560400248064bc978ab454809ac0215458186c00001863153ca6d4ec1c836a6a49617ec0000afd5f4608344602eaa957f00006d242460a55f80055348e9200dd7d001516bb577000a714fc61, 0x44161836271b060011005a4a09a8515860016155506c0b688133080b0a00175a7d339614000ba1889e6c20004e0b009dd830000a013a7db04001150325e4bc419a724e40013927f4fc30d39000372a02c092d1e68b061a72, 0xafb5fd0a580066bc81923e4e43112c827b0b61173a760e7618392aa26a16d622510322b142a510008813585a0d89c6c300049091812d850015f91593aafb5fd0a580066bc81923e4b28c139582b07610ce0735ce942c2872, 0x57aa095b2720015f6bfa511749caa903291e8a928800afebc9789b9afa0cebf0baaa4a02c08b14583cd52a3f56a9c93900025a2c48427a20ea614e0ec4e4002bfd7eafa8511593ab000cd28aa65804ed28800b075f91593a, 0x5060000e4a79a350ea854658360400008428952a92e65060c863d585deb553207d50600169adc5b40caa8558afe0012a54da988500ca852104b574d775cc9ca53d43aa0b294e0004215a460a594c73514901850c2d16ca51, 0x4280c917a855b8b685881aaa08c517800b0354863abf45e8bc002c05d4bb2c0d660d8b9927d7400098534570ae8a0d1254d052afc1aaf05e4a72b8000a8c022a681b4c29a10907d16e93ea929c00156aae29c0315fd41d81, 0x448865090b90115a85c0b7b029fc5c800ae09852a22443284aa680816e9b9570c65e40d55fad51729ed3fac01702e40002a21008d428b84f6001092244d03194e5524f73467024f9c21b0630004a95d141827a98060042be, 0xb8890005625e55bd5f8b94a831aa6829522891602ea54d5d2b305c5cc93c2e00057f53414a910e32901908048a9a5338240bc1715485c00153414a91ac4318151083388d94d2e82028900054353ab04630004d0986b822f, 0x4929a038a5c4d2891572a30be1795e22400150c052494b885d340715124054654d052b092a008a9088aad9084489b1692a351e061179394b800005008546ab95e2bb4e84e0a90b706c9d6aca8442a87058a2f00002841081, 0x1028a50a8b84b8000dcaee5e35193087149eb986456642aba83826c0006e570aee5e35193e2ec5cc3214a21546240c55aa095e984002c258c022a681b06a6e5772f1a8cb15522d6030b1d30a8a4f8bb06407042a97000008, 0x4e83213e24f0e29d00027f4595642f0b755eb3c9b2740015341a9b95dcbc6a32c258c0d80401b58e0613627f4588545bd594d80005c0c84f29b000008a9a06d61035372bb978d4658ab181b2a45ac9512e29c4d8b1d57137, 0x4d81bd522e15c617481905452a505c5755169bc58a74000865090ae4d8001612c6a9a0d40401b372bb978d4658a971360264e88710aa220fa9ac37a194242b92e000a9a9713602606a6e5772f1a8cb09630360102114e081, 0x5949c575a570e01b89a2364cd186ad55c4f60003707020a40d2ba57000022a681b5840d52e2f05e551962ac64388883ea164e8099450345c6b2a52a740015341aa5c5e4bc163008036b0aa32c54441f535a154380d922830, 0x4e3192b30c6001344178c605e002a180aa9a8915fa8358c0d52e569ad8a705cac90e28bd63a24000bc9789b95380000454d0309ed41800014b093dac74f60013a008a9a06d610354b8bc17954658ab181b01804ca2ab92e3, 0x16e91514ac926e4e55fabc06c4e02e0000149517302f5b23194eaa94f6b481a05cac60cc2e0005cc02922aa9592afeb403052ea5096aa900153414824522ba2b32c90000292e5675a4aa40055aab8a74005558c31889a463, 0x9c12680046891129e4ac9892f254005459312600049a9332640048846b2900054d052a4554800014022a685c4c954253ad9ad206112000014022a6d4344817132569aa00616c8c60000280421605e93d2a264aa4b982e01a, 0x8c318aafc634e3190365630015324d4df5d8099654980652bea34e006885aa400093537c3e8824448e2700005e4b95789b995e00251d584c7260002c159551aa727c92eb28000baaa525c0048a92c85d6849892f258004d1, 0x5b097d29800ac65ed2f8a24d69a62fd658c097c002144568c16d17b276b6d6c015421558302534be28935a698bf182b28f246a054002304568516e2da02a842b0a35ac6182b0152576ae2afada000b69310a24ce9aa2fc60, 0xabe2ec0055102a8fd6c1341769c516828034af52f834490ad4190c85a62ec0023f2689c516828034af52f8344908555a832108bc96c000aa48fc9a27145a0a15e834066ad5790c74be002a2815aa494c5821b94958cbdadb, 0x4a696c002804c75a40c0265042ed29800ad2071082ec5d40a08321d51e1c4360b44b62ec0000aa9d53ea801502a002a2815aa55445da1b4422c22fc60aab186311348c69c6325765ba4b40a8004a62ec3055eac05495dab8, 0x10806c0056949098c0c28204c0700d8285d84152a87049a21172d7a44e002b4a484c6061410264de92913abf5ca4e80daad20ca191dca51e6ab00d800490070dcaf106a851568841069a52aa271e69012205a44e002a9827, 0x49400123abf54a0549d25103689c5d2440008a93701804caf5138004280615e8260368c01427c5d6bb0ce01b000a095e81c56c9545da5b0e606c0d8004c75a40e24804c0614156a03689c14579012bb172ae494a0d52aa14, 0x4f4060132bd4dc0024d4dfa9891123d484949352f80093537d239b916cbc50a21ba8cb99455665d29340049a9be6e4422f142a88aa32d61912d83eab04572d02da96498981328b616c0024d562580a997928a5a80d270216, 0x56e3b84100002b25d6c00057ab1c0aa515ac00115a7a276b1d4b00093537d23d4ca909112f83252d589602a6ad0b513d25f001531238324889b90a01b10820d31a224d69e8362e952c0011827c0509e800032ad031c64263, 0x172002b4a1004c4111a2a01542e400247ac4b015301952cb596c08257e20800247ac4b616001954d5a17182648c05c4128259e4110d06f1729783f08200091c132f2ac40d10b22daf01f4411044429994ba390fc3c076281, 0x4d2954968ee474ac07606047e2ec002470676040cad65049e96c2bf37232167a7db0405c8323745c8e855a2e00091c19ad65042e53d0bb468002a92d857e6e6b40c84fb6088323a160a814a12d1760015b0b91720005d8b9, 0x47609d29c8f47c90a3581c001514550aa0002091a22e48e0cc5dae9ab0b2d6e10103084c5ba795b0a3858566176002a9213454851158604260004122e48e0cd3d0bb5b0afcdcd68190a4d78a7d4e16090b22d0fa1c510a38, 0x46209d3d54c5b0911645685308dc00247ab0b581981aa988c118a441908c400581ac551855286aa12d25b25d470204384984680024d4df48e97c4123417698ea30aa0313524581c45c0000e21051e2d143a804c75a6518c1, 0x4ec4dc612b3560b80770345288e9730c2000b693c8b74760024d4df48e8dd1dad64629583ea5f066065712dc3720617058546e00110d4c4449104225f00091c13a7aa98b61220265906e6b40c85c2a810aa5747600123a86, 0x57ca280c2ca4e2bad6c93447f5d54ba9f2068dc0054c5ac0600ad7f49ca194728d5bcb989c2794582e05c00048e09d6b019184062bf8c200091c13ad603361509a3b5b03095f8c20008eeb42f2184308002855a62dd3ca6d, 0x30b280aa3149d5fc5b00093537ea624448e9e8135684ec2d926a1b4c22d80049a9be91d3d2d8a980992256857c0616caa45e4a29652712688fd2057552e41479a8b4ec0024d4df48e8dc6154c4882e13d0265b15a1522f2, 0xab55deae2310001c839d544d28b82d49e462002a2c9f45c002a2ca016c0024d4df48e8b91a23716c09d74ad6202065652714f88c6ac139aa4b6136abf0162dd6980b0015140580b0008ba4d4df48e8d11bd4c16cba56b101, 0xc2002c28735cebad552652a416c362bc4cc17c9d80045685013aec5580a03093b460955568f31e600179299106938005544d21b12680004e67173d66210b9942a9a4600641a2bd468000ce2914e29e118a14436885730ab, 0x2024ec19c9857ab800c8315b89180c13b00091c1399c5ce8d10da3a0e693527034930a380aaae0e43cc9d800afb5f928a2717406d2422b4283cd5eca35460645ba790c23cc0013b5d8ab1751520c2aed552650be1b436266, 0x501841a0335e4a69432c054c0c80d24642605c622c44da3c1292880bc2008124d43618400247930af551a864ac0643eadc442061572200e4185520f345620d422e6acc18400230474b9ab32310012852399c04eb9c5b231, 0xe499d1a00098756a5b4c4ab92d2314648c693800247050099168ec47f3111f2214401811c80048e8d17382804c8c11d2395cc8d00023442886d7310253e8d00006d0e49a933d5a96c1f6ae4b450d5951a00027691c80a31, 0x98eb1018102af5410b94ba00123a34b0358aa30aa066a1aa84989692d91ca5d5228e01407143a8d0002345229c51cd5a96c93aae4b48c352c2d1344ac8d0002210e499d348a24720009d861986ba91a2395ce9391086d, 0x9be02d1a54c94291c40cb649c1b25a0b62028752b25d051542ac034064bc94c2f15686e54cab51e42040049a9bf2d83622e96895a4f1344ba002a649a9be91d10a224721cc512385d499c80a5d4620a2abaa306420525081, 0x664ee76cdc188b015329a4da05c784dd4a49a8400170015153c2780013626b4d74f0002a2ce84ec002a2ce54cc002a2ce44c20024d4df92c02c40a9147356a5b24eab92d230d4b4ba9c553d460160002d1344ac9740049a, 0x11b63746f27600110c708e28d23922214487a398c400091ead4e1ab938a30a614cd52e7325d9ce9da74ceb9a73b26aa789b4a3138a2d0d80a12b5580340d00baf05dca615a1b9532ad47901700091d2b55806553123213, 0x5c16146100048e2e12f8b800099d348a24720024ac96ab5386ae4e28c2986a5a5d5188b5388280d8b592b01a46800005c9602e8e4622ea5d0670620008d35c558a395228846213b47e8783024d4ce28862000570ae8a921e, 0x4428e64b469ae2ac6368b89c699a734e74ed3aa75adf106bc1771b91700024ac9648e02c622348d35c558d4b276a32380b85949c49a0b80012552380b1888d24b231050b580d2860682e00cadc0303085d8b8000b88611b9, 0x5cabacce25f0012ee5ecbe9809340021605f27123ad8189264058b89732ea60d4b9772f12b4bf034b646200046b555730c40008fc3021e184002a2cb81700024aa470163111a2214722e11fa1e0c002c0049548e02c62234]
private def c_0_1 : List Nat := [0xb69412d2584982b056000372912a62460629100049548f258058b89732ea60a4d46926a508b645d27a5e4bf9512a6554ab9592b6572ed57e9100aa46454946580ba5c44d53d25f57751a35a6600030531d699160a0132ec, 0x1040024aa4792c02c5c4b997530526a349352845b22e93d2f25fd4b46eb605dd485b21b11881a4ac2b00049548f258058b89732ea60a4d46926a508b645d27aa58604cc20c5656246e20aa424a104001220845e2ac2a307d, 0x16c002a2c91104002a2c8c0c20010b02faa83086222b93891e4c80b1042e0394b9974a46a5cbb15805c30c9a02e0010ea56aa80a24c0600696005600092a91e4b00b1712e65d4c149a8d24d0824dea94418acac5519222f1, 0xaaa2eead55c8c318a31a475b09900d2d926919138d66188002342211760010b02f48f5506149c1888ac300179148d64b2d0936186474901052485b12d1da8d95d8bb4f4b580ca3babe84c0c0170001c8812aa17600119493, 0x1880014faa025a8b80029d949184622131d81690ed494ba05e5a8c118ea71098004e351d53cd101884c0029d8c350d23c9c93202c5c4b9975306a586c9788752b01797e06931ad91743100001749e3100b80042c0bd0dae6, 0x58cb092e283444ba50f86f0e0b8d108008d085e34d715624ec6200aa971c238c72426a116328344491639a541444ec000b045c84c000c48d085d10a391852ee4e4990162e25ccba1880014ea13161556308c445c2a876271, 0x45a8dc2e2680e2ba573829338ba89d8001603111b8c74b8b311da37000a5d4a12d4760000502f468a11732370000295fd4d052a4542231acc1b57423400153414ac95229150c028acc40973a310011a06200a4a8a111c8c7, 0xaa68f50fa404441782f0002771a10b8c4a9aa8510a13154a252523946e8591685f43e8e0132225d409c2f8000de17d542b90c017c004680155342e2680e351c2fa3d5060995fa91494002342171895349da214262a876271, 0x15a001782f2a8cb15522e3aea1c137a19425548568ad000acd580ee26c0009b0ee5023b80000aa9a319122a957e0d81aa5c538bc03e85fb023180027caa41782f80018802aa693b0be17941a8457e2c2b302952217800468, 0x426000052bf50691418136a9a0d52e2f00104ed57216ac84d8002ae58e0d05b9374524ec0000a57ea0d2e54d06a0d9632b326c4ec9b0000140210e297ab22b45bac7276001782f2a8cb14569044321beb6a545cc9f127871, 0x18159ab02a4548000c601553554abf506b181b0354b96054e2f04f817d62d6daa41f49b2164e82b509a970de9b10ca7d20a17c0054d06a84d098000140dac0ac258aa0d2283053897163008548b8d7093b4e895c56a97, 0x7cd27a5000111a239fd49e0010224a3a712625a0d49a0022644d41a9280041882c76d20000835064eda3d00155047a370015342704e0011662ba0e44800288d13a2c0128b804000972a68354e81c43805caa8b8c37a21, 0x5849701829c2a49bea92640769d16393b556acc9c03b00085817a45aa61711b890144930743f93c67b1fb03b19ec601d800aa4391320004ae968dd1ca7d8968003ee4ae6e92d0007defc0e52570007cd281cb88b10cfea54, 0x3d821c0005caa82780554d42c0bd1ba3d4809352a3bd10e9681dabf5080a47429146359836ae8076000940e81d0002a690f072c00740000115341d8184f60ec0021605e9142e23747a9012a24d83c78aaa00a0115341b035, 0x4ed18c304089980024a8608c40013b4a10a8f20003c50da1b9ec276000031382700027d138270001029f53c90809c00000c790038009dc4e1fe807a7a01a9b539a78018004ee7fb45e88d12a2a4e0005117e678a19c35, 0x37eeed408007f66e8e84174fa001f63ee3949f00009e1143a07400010e01c9c13b3c8999343fb3f49a4e83fe4f09ec002763e110e1d500a0280681d054f00027e4ff4ec000032054d200133c458887cd34000889108fea67, 0xfc0014412813ca29f4c1351aa280028b7da6fe0ba4d4a8ef54680010e7089d9e44ccfed3e9ba50305d45800512a2945000a9a280963080a2a280045d8b883d4480010e3a12ba7c3844ecf22667f69f540a5a82ea20001d8, 0xfc0010b02fa9a0282e55413c0ed3d87e5080d56125c506914181524df5493223451cfa609a8d076002a6a8914039c28afd51c0004f2344ae9f145a3400153445039196bd51a0004f75354523406a9714ba3b25a0c03f218, 0x51cfa609a8d07600063a9c0bc3112e2f00fa0dac084e076172aa09e1c95343f2f807c8f5202640760006204e1c80dac08c75381792e2f00fa172aa07e19e345324190fc0004f54d49a951dea5a1140e465af54c8001200d1, 0x5395b5228302a49bea905e0fa4d93a0a24981f9f0bd58b0011dfbd17a47c8250e113882d4493819e99e214451b01084bafc1c8001e54443e433c002240761f8000c406d60463a9c0bc9717807d0b95507204e13c0ed3da34, 0x3f693d4f800416928ff4498968354d000a474814c80051c33d44a96530000fdc4388a7f54b0004d201101a344c90e62c9f151c0009c2694f10e5320004d280e1e44a8908351a0000bf50c052bf5075a4632c6a9a0d52e2f0, 0xada914181524df5482f07d26c9d05124c0fcf562c0047c23914c138a4aa254c85114039d50aa9480390000c406d60463a9c0bc9717807d0b88dd542a9000312a68d107cbe55400053e01292c05532a840029a9f47b4ff441, 0x562001fd9ea3d90dd5880052d111580000bf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea905e0fa4d93a0a24981f802138a4aa254c85114039e02aa9480aac0005fa860295fa83ad23196354d06a9717829c, 0xa9a0d54e25c5e01f6aa0a00a239d5980456948291d2552c1f95aab74ae9f0e12b30015341cab756e000450cb5ecadc00458008f6c679c256a00202c04076ad0002b33b9445f93f33d4acc003fb7f47a959800562fee1b1ea, 0xbf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea905e0fa4d93a0a24981f9eaaab008390e1458512144500e7560a59dea0b7787c15a2a9570ac5548007b7014dd2b8000a26021ba8048f559ab4000ac42f0c4, 0x47aae9543d44c89e100c42778b1154800a554b4dd2be888744e64195880000352e57c0002fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa4144500e7550aa00023747aae800006a68ae4004058186e95a000, 0x7e24e228d8084be84b842000ae8f52c55740021b4373d8b140043046282d5d00055217ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d520bc1f49b2741449303f3d55563922c00451c9a55a2b900b4ccdd531, 0x7a810963a3d4806e8210001b07c221c457787f4ecbbd58e00133c4488a7446c0000bf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea905e0fa4d93a0a24981f9eaaab00870a2c2b8568fecf92c54cf10a220d5, 0x7f4a25ea1df51caa5639f24030715980089b130eaac70000109c00751d0815480047a9012d0e400017ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d520bc1f49b2741449303f458008f54721c2556aa6102ba, 0x2ee6d9549df126eb8f91662c099e2235588a25cb000000c6d8db00000c5dcbb8000081092b9c20bf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea905e0fa4d93a0a24981fa2c0e48010155a2ab4b4ace0cc1a, 0x126cccb30000081092b9c201417ea1abf5075a4632c6a9a0d52e2f05395b5228302a49bea900826c885090b75b21783ea1920c958ab1a14e82892607e8b00d856a9720aa98770f055f00202ab4556968d9ab17f6a25ea2c5, 0xaa4b146a83f126bdd6500011f5486885e0fa598d9cfa5910aa0f1ac2d076525170360eb4b30009f474527bbc3585a0ecc302e06c1d6ac8000360d99d1887114fe9b30010aa0f1f23b30092526989312d069b3001549628d5, 0xad2914181524df5482f07d26c9d05124c0fd160042214242dd6ca1920c95a1541e3b2929de1681b0014f91f04d3151ea2a83580027d1ac2d05c0d83ad2d00002fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926f, 0x58d5341aa5c5e0a72b6a4506054937d520104d910a1216eb642f07d4324192b2741449300207e8b01092b9a12ac7095996007c344479664b4b28d61d159110e229fd0840006305fa860295fac6a9a0d52e2f05395b447a83, 0x5ac000dd4173a0a055d1c27e67a8f2c335a6000031f5598002284f15940015983b5900022dc5a41cacc004fa3da7fa101ac00001a77cf02cc000ab1a12c08f5201ba2c0000e8ac8887114fe9600000282fd4357ea0eb48c6, 0x4990ba160de08e8358d847000458b1b7c22c001339cf5be0020b4182b85700044388a7f56f0002cc4e0d62c88a8b2944adb5ba0014b1fb49eb3169c025b4010e12b15b60016b4133d4b14e143386a7b16d0007f677288bf3, 0x5b21783ea164262b54a23b52e0da1042b3b045a1b04731634dd53351bc57c49091112d402380000c2484900000c5846f000014afd4185fa875a6a68355383196325c5e15b5228302a49bea91364429d056a974d81783e8a2, 0x4422880421216e978ae41737efcd6c85e0fa864832562ac9b16f0461b625d6f8474faa05ddc30462380eb84a63611c0000a57f5341aa9c0bf50d41d6918cb192e2f0ada914181524df5489b3fb3108853a0a20108485ba5e, 0x6054937d520104d910a1216eb642f07d4324192b274144930b03fb37505df99bf5bab78239ce502eed189d608e000052bf4b95341aac6506a702fd43ad23197856d48a0c0a926faa44d93a0ad52ea51fd9ba82d06089836, 0x2ac6842127414493023ac51aa0fc4988949eb78f6968598b222a28957411c0005fa860295fa83ad23196354d06a9717829cada914181524df548230db12ebe8448000840282fd4357ea0eb48c658d5341aa5c5e0a72b6a45, 0x6a9717829cada914181524df548250e1138bec8980058b3e8d62c81229a62a2893d434c0042059915144aba1220000505fa86afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa40209b2214242dd6c85e0fa86483256, 0x7bcfb9cd80258c001f27a8640b01f87c0f4cb0985768580001f17fc738e81cf834584001f83e4ff9e99ce3a06fa0d1600007f93495c59057c004545127a8ae00087644e24c4b41a4580005fa860295fa83ad23196354d, 0x2a49bea903e1a223d7b8d100017ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d52800f547203e1a223d7b91a0006414b83b590f50f9160887114b511a73ce18c28f57a6f74f39f941c77678c012c6b7dfa8f5, 0x54c3b8782af5442892f24c528b146a83f12634e221162bf080d68f5234ae9448d12c058cdd1d082e4680040c59058c001b62ee6c8ba3ae2c000068a3d4806e8688000bf50c052bf5075a4632c6a9a0d52e2f05395b522830, 0x498b2047c54550a255400089312d069880008f5201ba2d4000d61685902444880008e0282fd4357ea0eb48c658d5341aa5c5e0a72b6a4506054937d520104d910a1216eb642f07d4324192b156342108b30364e82b54b905, 0x5395b5228302a49bea900826c885090b75b21783ea1920c958ab1a10849d05124c08e46a1541e1231113e96a3b2928c41fe4d2aa0238000bf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea905e0fa4d93a0a2, 0x3a2b79728003fc9a5542e20013ea0dadd000b748d2e2a2948c8d000a23491710005c246a88d1323400170d11a26b8400522a24b840011aa234856e800a594808d000a234ac4880001417ea1abf5075a4632c6a9a0d52e2f0, 0x1a8d2fd00092889afb00017ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d521aa0fc498d11a20021ac333d8be4002dda22fccb52e25cabba0f2f53dab31542f700074527af5000765252ee001445f9c23, 0xad23196354d06a9717829cada914181524df5486a83f1261783e9364e82892615f5f7462932fd61146e941f511293cf6acc590570fa8008827d4f6a053ea0016415c40a000031f53ea0028ed2940a7d6209f500001a93b08, 0x1dc3c157aa2144021090b74bcb642f07d20c95926294342558239c2a2224689d16234b757baf91aa0fc4995f1a305d7d9f540b1107ac4108e000b32f05386b4e80f52c7000b02893d43d4000895bc8140005fa860295fa83, 0x48a0c0a926faa43d46a83f12657c44a05792b3044800794ef5662fb22c9a4af8007d27aa2ec5c41e3d4002c87c234400042014afc2fd43506914180364b95341aac65395a4632f0ada54937d5226c9d056a9744286482aa6, 0x894e94700b38922cc001881c2710005527a49287089c65e6b4005451782f00015f52cef505a4a3fd12625a0d2c60027d1ed3fcefcaf80086d0dce20f50002256288900095c2fd43014afd41d6918cb1aa68354b8bc14e56d, 0x3f4ff8df0e03a02cc002d68347647000018c17ea180a57ea0eb4ac6a9a0d52e2f05395b5228302a49bea905e0fa6b49b2741449306883615aa5d10a1920aa98772a20108485ba5e5bc1186d8975e6cb40eba831a645b11c4, 0x668804f19e713a7acf61c0000052bf18c17ea1ac6a9a0d52e2f05395b541a4506054937d69aa41783e9364e8289260d12be8850c9064ac021090b75b25d01b25e2b0f54b1a892c02f03a1ad3fc2cde541e19f110c43df, 0x4762247a8b3076f50b1be92ee6d8b037a1781d0d69fe1c0e89d499703a4a9051e785c620c683b00017ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d520943844e2f431a001f33fe33c6f8bebb62553c62712a, 0xaa41785e07435a2240054d014afc1aa5c5e0a706305fa86b1ab6a8348a0c0a926fad35482f07d26c8850c9064ac1080421216eb653a0a249811d2b8d12e86c9f78ad52ea51f810d06c978ac16620aa98770f055ea890b213, 0x112001f5bed39411c004fa7721080005fa860295fa83ad35341aa9c18cb192e2f0ada914181524df5489b2214e82880421216e9796c85e0fa864832564980d8210474aefc1f79581a20ecee2dd3fc224b03e87d258c1d800, 0xada914181524df5486a83f126be85e000a2200400800358770e3d1112344e8b434234be4fa8b30000ed3e05fa860295fa83ad23196354d06a9717829cada914181524df548afbc1784ee4230db12e7f9e8bd20943844e2fc, 0x5395b5228302a49bea91fe166f05e10461b625c009dc1ea2f2182310943844e0e01120002fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa41186d8975f83800005fa860295fa83ad23196354d06a9717829c, 0x3ed401dea06322000fda4f599008951bf82e900b01600007b5662a82c00014b1fb39693c95000784a58800005125dcdb3a071066c804f19e713a7acf61ea0004483b7dc11d3e3ec0bf50c052bf5075a4632c6a9a0d52e2f0, 0x26c9d056a97528fb8868364422880421216e978ac0474f886482aa61dc3c157aa25b21783e9064ac930b3089590345ea9853443d4804fb9fc581dea0b4945c0d826973eda9651941f6644cf502a0b4101b000a010f4cf000, 0x7f8e9c02112001f0963076002a680a57e0d52e2f05383182fd4358d5b541a4506054937d69aa41783e9364e82892603b4f80d83f3db06c0001d8427d80295fa5ca9a0d56328353817ea1d6918cbc2b6a4506054937d52, 0x7b6fb4213d515a3d544a9f076580568002709a5660ee840efe1a1c71ea001edbed084f55de8ad5124e134acc1dcf2a1043438e2b40009123544689d165f27d4770007b6fb4213d55340ed05a4a4d2226011bf82e901710ad, 0x14afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa410856bc25bc004800461b625d44a6900e3d4568001eab145e0f500017ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d528608c4250e1138bf07a800, 0x506914181524df5a6a905e0fa4d93a0a2498ef62224a3f4434ac0d119f161efbfe37a7411ead62c00013e96a3b25600005fa860295fa83ad23196354d06a9717829cada914181524df549628d507e24c8990d000f542fd43, 0x1782f0005115cafcd20194000f542fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa50815d2895985816f17008c36c7a960000b784b970001081eaaba512b3056836a9a0295f8354b8bc14e0c60bf50d6356d, 0x5ee6880005fa860295fa83ad23196354d06a9717829cada914181524df5485e3bd49482d44807846be46a83f12644c898000bf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea92965bc5c0232891b601cca2f9, 0x38401c68a8956aa68d10002262b5ead4d014afc1aa5c5e0a706305fa86b1ab6a8348a0c0a926fad35482f07d26c9d05124c9f4aacff0d13843b97b9600002b5ea9602273e9559a25120ece10ee5ee44c004fa59801ddf8ee, 0xa9a0d52e2f05395b5228302a49bea92c51aa0fc499ea40aa248b2692c0000898ad7ab534052bf06a9717829c18c17ea1ac6adaa0d228302a49beb4d520bc1f49b274144930b00bc3440116e9943fc9a57c95c178001debd5, 0x7beff8de9b05ac8f4d90004d2762251b000017ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d523107102509c1c06b4003bd8890a8c41fa2b034467c587beff8de9d05ac8f4d10000bf50c052bf5075a4632c6, 0x8946ca2c2031a2ad0b51d13440005e11315a0daa680a57e0d52e2f05383182fd4358d5b541a4506054937d69aa41783e9364e8289261b21a26d9fd9ba36105cd90002d46d8db0003a2bd56f1ed598aa0db0004d312905203, 0x4b8bc14e0c60bf50d6356d506914181524df5a6a905e0fa4d93a0a2499160f90d15685a9541b2000f54898bc2c02b41b54d014afc1aa5c5e0a706305fa86b1ab6a8348a0c0a926fad35482f07d26c9d05124c4d26896f1ad, 0x20c9593a0a2498f54569131780ee7d4fb55634cd62699fc59868a89594684ab1912d111a151fb0760005e11315af54b01a2512a59583bd85482cc41b20769f4b52e2076001ea913178580d128952d0a9580ada9a0295f835, 0x14afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa41783e9364e82892603b0fcb227d1ac2be770598ee7dabdc5680001417ea1abf5075a4632c6a9a0d52e2f05395b5228302a49bea900826c885090b75b21783ea19, 0xbc1f49b2741449301d87e590b146a83f1268148b3bd3fc928868bc0002b42fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa41783e9364e82892603b0fcb216e9943fcbe46a83f1268157dbbd1660002fd43, 0x7e1052897d24340026787834d052097d3175580d5000f4dff1bd3b075e0d0d3000ef62242a19e344fd3e9534a24688007a6ff8de9d05ac8f46880015a17ea180a57ea0eb48c658d5341aa5c5e0a72b6a4506054937d52, 0x1782b41b0d15bc5c0230db1ea354ff0d50000d82fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa41783e9364e82892603b5901f8568b33b82f068ade1b65c0230f535b129018d521af4dff1bd3b0b591e8d5, 0x82e3840005fa860295fa83ad23196354d06a9717829cada914181524df54a104304621287089c2b11116f0e01c00002fd43014afd41d6918cb1aa68354b8bc14e56d48a0c0a926faa41783e9364e82892603b0fcb20599dc, 0x4df5482f07d26c9d05124c0761f9641c2178380ff0e177b112151882b02f00005fa860295fa83ad23196354d06a9717829cada914181524df5482f07d26c9d05124c0761f9640ad1667085e0e03fcb78db1ad7f7128dd1d8, 0x15a002a680a57e0d52e2f05383182fd4358d5b541a4506054937d69aa41783e9364e82892603b5901f8568b33b83545e0427847f96f17008c36c7a83b0002cc5685fa860295fa83ad23196354d06a9717829cada91418152, 0x18c17ea180a57eb181aa5c5e0a72b6a8348a0c0a926fad35486588a1670c11898d178000e443686e7b0598005bc2b45680006d5341d83918c17ea180a57eb181aa5c5e0a72b6a8348a0c0a926fad35486588a2e01186daf3, 0xbf50c052bf5075a4632c6a9a0d52e2f05395b5228302a49bea92890a228073ab71c0000ee1f20fd1606d80006d5341d83918c17ea180a57eb181aa5c5e0a72b6a8348a0c0a926fad35486588a31a9286a80006d5341d839, 0x58c0d52e2f05395b541a4506054937d69aa432c4543b3106346580015b1101d836a9a0295f8354b8bc14e0c60bf50d6356d506914181524df5a6a905e0fa4d93a0a24982f06ac1e8827217c8071b6381644541780001d836, 0x3e4384e9a038909e106c598787c473800877104e98e1000900e00db001534052bf06a9717829c18c17ea1ac6adaa0d228302a49beb4d520bc1f49b274144930700d51aa001644541aa00056836a9a0ec1c8c60bf50c052bf, 0xfc6b0ee5111dcfcc6d8300000103f525800a646d87e0000ec1b54d014afc1aa5c5e0a706305fa86b1ab6a8348a0c0a926fad35482f07d26c9d05124c15a2f065a691c0354ff07e8b10006d9c01ce8f456800a22a6692c44, 0x60b081d80006a17c635544721b01b000a9a0c014aea5d06701a80006c0ec56cfa0604e2888041dcfcc6d8300002b67d03b06d534052bf06a9717829c18c17ea1ac6adaa0d228302a49beb4d520bc1f49b274144930700d5, 0x1ea0004989c60c3b8000d5a22fcd7c9c31c1000f2be43d4380005117e621ceebde1c0002888db7e67217c8d5000901772f588232c00511a3efc45e00000d4785680058abe40387e0000ec1a85facc1780003b014a101d800, 0x18d5356f17023c119829130000d82f80a060b0942035acc31aa6cfa5984e134d1100944e8b5185fb46c568bc196fcc702f907e45c498f577a93c4b91e08cc14868000140c1612840be0d6b3117a9a0fc1b0c6494128928ee, 0x85a57c0041a832734a9000833068edc0b8187889b000a22fd2122df22c0001503606b534180290bf50c6306c4448e039871ab61c40054d0600a56105fa860280455305406169032066b8c1500006c17c05030584a101ad66, 0x5b29d52e8ac000028182c250831836902048860120003a00d42f9680a44412c10123aa6c2900006a028182c250817ea192d2208d9a49012200002fd43a9a9150c03c220c08b400000c660b000026d060a91f277cf4cea9c7, 0x640cd79024000c3c1824953ac16229138880d81205f014b0942035acd53414d432208550e0a34e42c48411c5f4a6c6a4612021585626c452175552ac2925119502400110e22949292000182490bf50c6300a0115340c0ac, 0x74e2b0000350bf50c8091d46628c0005f06a654c1160060b0aa180a0115340c2d95a41756a9742ee559d385d0000d060a160ba0001824960a44e221ce3a00d96105fa8631805008a9ac3c46852144092a9818078b4986034, 0x480402ed69146958562d92c8564b63540cc235d18523202881782400085817a4559353414d530b9550042154389b08445e23aaf51793905e001571395589956a139000a8d5e939272000400c55488a6b711d0005d0bb956, 0x2212c8148000bf50c0454d014b640c56906ab42451010540d81802911c2350ca1269c4701782366e35011800a8a2941780021a44e221fa3e4f4ce38040be0d4ca9160026096e96006c028182c250950c63008a9ac1588249, 0x5ba0d8182c25095981181005e449a488e11a8499b8b71a89fc08000011535913800200400005fa86022a680a5b20612295d5a1228182c259b2a16ed1106a08da982953b2a630caa9572b256cae5db2c25882300074015052, 0x4ac40451b23020000150350bf50c360964448e01180004843489c443f47c9e99c700817c1a99539d1148b001304b7534960a860280454d158b640c1642d80403609643e0400005fa86022a680a5b2062b48355a1228809d0, 0x23e0a9900010000189082a000020052d92bab740251106c17c182c25080d6b3114224865a708e6a60904cb0d0520000309b0480028885f0140c16128406b59aa1a3363e4501180021a004021138880d42fd430480401185d, 0x8887e96ea69a221c60b9163d9086193f1392740af9ce7791156f801819034f1801000040869138887e8f93d338e0102f83532a740009825ba9a4b0036a860280405dad29150b03a082100119014ac2b16c964052d2446b4e, 0x7c0040000360be028182c25080d6b30c6a9a0f88a88f6040200010da9a0fc05030584a102f835acc45c1b0c612644dded115ba9a6208014800f88a88f604004000d54ae436a683f0140c1612840be0d6b311706c31849913, 0x7e028182c250817c1ad6622e0d863093226ef4e42574f90ed3480100f110040230546e817c17074000e81ce88293c178008407e9fe029822ff95d1f27a90313d82a0007396fc45052000e4810800ae8f5be70460013d9e3, 0x6c17c05030584a101ad6618d5341f91712644ddec440030ece40074d29f12bc203f40e872023862101fe1368327c8eabfe85ab7ce1c45083000291e57c8004002ba3f1144290004f6775ef0410006e8e841708000086d4d, 0x52d150f9ab30e200229a893e71503300000265003c304d31290505c7fc761fda3d3ac1740020140716a2da020750f02e0003e27be2103a0000d82f80a060b0942035acc31aa687e07e45c008f54d2620251251dc0040010d, 0x18c6520f2de2e01c44688e12c26cee4303fd1282e3fe41117504c3c4ce7e44d8003b90c04c9fe89426c001d63b08f5fd899000890f98960015342303b0bc4781b0c6800f54e88e407222887afe11c0014b28911a0016f066, 0x1a80002f03b06c31aa6d355f23541f89322e29456417800458f11c93c6f80528003d4a2456000480020528000bc0ec1b0c6a9ab78b807111a4782308e12c28d62af93b828c0005e0760d86354d07e24c8bb051460002e836, 0x147111de85e0760d86354d1a80e44510f1dc4062a4003b836ce045847a7c8709080001781d83618d535448a0258145809010003502f03b06c318771dc448138740ee0001781d83618cf5d599c209c9f0740ee00095d3e1c2, 0x1dc2cc4dbbc13600059a5758a2b0f12b3448f50ff1f88407c9e9bfe39c6fc724131360002f03b06c31aa685d13628e1dbbd888294842c51660fc4991715895d3e110827000201e2840acd121fe0ba000b50082200002e89b, 0x89512d0191c23ea5846bd441434c4d80023afecec41182e828dd3e923e000e8a3d2d4761f4bfe4144740054d08c0ec2f11e06c3188983911443d7f11c00095c841d12d444c003fb4b47620b908000174008a3876ef6220a5, 0x18c6520f2de2e0238468078609a42144a896471051217fc760ebbfb8347444700011a829348425bc80e7b2027c316cf84423ec47cb32b43a25a8908009e33ce7a91f0001741b0c61366520f2de2e07cc4b2b33b90c0ff042, 0x2728f42e8003a680e251390001781d83618d535628b307e24c8b8e4010020000010bc0ec1b0c6a9b16090c008a8770ff2c5166f441f89322e9f0881210002b144ac583a7e0ee3d37fc470908007af008df91c00026c2e836, 0x14600297d30a647f8f69dc84026c0005e0760d86354d158b157c8d40722288790111c0002f03b06c31aa688e00228dde8a50ba2b1628d4072228879010ba0002e89b11c00451c3b77b11052921801150f94410103506d9c0, 0x2ac566911560014d69b959000484908002425128a1210002469c52a122000519561460029ad362ac000518a300028cab0a3000484a25382ac0029ad212880029ad20242000518a300028c90d221460029ad132420029ad12, 0x6c31aa69564f83512b804a6a5128b2f9a300fc499175fa4428d8e015a2f0880002b22b45680000d474ac8002b2510a20005c25640010da0c354774008a836c4d8a3122af8ab0001234b4488001224844880024255890800, 0x358580001101660213e257800a2d59a24358440001562b257c00506a0e564001562ac000ab156000558acd092ac002834fc2b2002834fb2ac0002e90d83cef4471101660213e257800a2d59a243582380010d11d4182f03b, 0xa4af08f9c4388a7f4ba00080cf70b41be2d80020bc153b65a00008e0ba1781d83618d534ee1ed5f293c1f89322e25c8f04660a0fc0008e0ba4342f03b06c31aa6c025661392a28d13c4a12011511e0f9819640004ed59a24, 0x3b87f8f6d351966340010d00949488177800f546d8d43040002f03b06c31aa6a2409ca284f1284804544783e6065dc005355324400008e0ba434883d57d2580b203f008259121c23c45d0fa1e38500fc003ed8b25b290523, 0x8a85915984e1d0a20721951d00001f88e0ba434c118d33104cd0bf33b83b9eb9643040029aa543b8accd080011c6552023da6a950ee2b33300004705d0bc0ec1b0c6a9a4544783e5ea7b55984e13c4a18199500141a00454, 0x2ef0022a3d58b09006da033a2bd52bc2e3e4eeccf19580c780cc3fc400a060fc153fa6ede283f00115a2ba033e5070f01df3c30dccc000480744b216832a000e91642c8000de9be790590001820ba4342f03b06c318d63d7, 0x11443c8083f0001748683f5122387429f8044aaa68510bc0ec9603618c2812011511e0f9821820000fea685d21aa242885e0764b01b0c61414948817780a9008a88f07cc107400011c1768315f9fc4341f9828603a292910, 0x11d000742b3358770ff3f31eabe4c10000bc0ec1b0c609ca28740002cca2505a9a4950096511c3b08182ed00a0940847000a0aeec2e8000bc0ec1b0c6a9a1748688e07ea247416653ef5e012ca25460a0badb238fb53e039, 0x3b09d8d1448873414e7443a0340c7a80082f0616f9d8879121069a20000fc2f03b06c31aa6a4a13812892846888742101dc3283d57c8f50000d82f80a060b0942035acc31aa6ade2e04782330708c0020b83fa0c57c86cfe]
private def c_0_2 : List Nat := [0x1ea0001fa894162362205e0760d86354d88aef0f8bdf07222887901388002794f43647e221c453de6d8003d39ec6c8002b34f6f5e0128b51a9f0d69ad0015342884e0724b08792863c6b40018282e0fe09c001d0acc7a9fe, 0x7fc9e067ab37c26b4000360be028182c25080d6b30c6a9a9681c90f114bfce200032801dfdc2a35b110d68003f474208bf87fc82cefbff35a000c116682e0fc2f03b1ea23544c445346b56511c41f154db45a3887c0fc3d3, 0xe0d82f80a060b0942035acc31aa6bb93101289289c08d112151fa2b06b4ecbfb3a105dfc3fe38877c67ab37c26b40010d772622a684a0140c1612840be0d6b312506c3184e046888004ca007854560fd1ad4808f4e21d0, 0x4950802512513811a221fa3babb91ea403a0711ff3c23e4561f0a045660c00010d002650039ad4d3082a6a4a094028182c250817c1ad6624a0d86309c08d110fd3fb3a105dfc3fe38877cf93c2566561f09dd00043400994, 0x4d217c0003580a890bba7b06a0020b83f0bc0ec1b0c6a9a6087a80106065003bfb06b1102fa4a1381289284606a001349d887217c004173a108214a6939c6881a80021a004ca00706c17c05030584a101ad6618d534d6a69, 0x374770d60467846b40024d448608002894163d400035a6a0fc2f03b06c31aa690d0020c003bfb86e17c4e04a24a118e2444854f08fd1d0374fe1ff0cf3c0f862da4d0600001f85e0760d86354d1381289284608c00125188, 0x5fe0d40003f0bc0ec1b0c6a9a0d69a9100606b5251883a622601413a4a23544ab11d0ad46a03911443c808300000d41f9ad4940c0c40891d0890740000600d69a83f0bc0ec1b0c6a9a270251251eb04e001c449a609f4ab3, 0xbc0ec1b0c6a9a0122c0d41b67001c88a21e8f473a4a13812892aff1ce000ca0a514a0001803f06a390ec9bb3a8f34740000600fc2f03b06c31aa68db3800e44510f47a0d5251883a60d40003f0bc0ec1b0c6a9a27025125, 0x82a6ecea3cd14a0001aa7c07e0c0042572b0ef0c40e45dd5341f0c606c23c1d85e22a7c8ff0e78b0f502709e250c0c770004ae7e1e9bfe39c6fc723fb1ce0002f03b06c31aa68ee1a80e44510f203150739dc0720001803f, 0x600d4721d9310294afcfe77874577008854406011fe1dd496139102ef16101bbb33c835e81c138cff0040004ae96a0a9d05024040003006a390529d15bc294000a50600d4722574f80fe220390110a8ac3bc39c3ba0125a, 0x7e1781d83618d5352011511e0f8ecaee3100d5ea9773fcacc2709e250c0c1c8000615341f0c606c23c1d85e22aa245012c0a2c101a8000600fc1aa571c8bb8ec988778744740080720129a9fe82b008e72810100007403f, 0x7e0201c83547a0f9eaa89416928c41d30100001803547a0e69a80807e60926ab37fe7714d1ac7d25a8213c21121192503e0000e40403007e1781d83618d5348a88f07c76577035310f5444a2409c2789430306a00004030, 0x6a00000c740102ed1c8c29772724c80b0612e65d0080000c05c0300015165b8300011d10b808001534630360761781f8300104340085f328270251253b211803a4047b112151c43f4741e13fe2d47c9f0ab349a00400030, 0x99c128004b3968118000019480ee3a2391852ee4e4990160c25ccba07e0001da1b0760026f4a292950ea2547072b401f03e0000212e83e0000201b0390000045501706b1842d54b4e33865c8810600d800035ab80d40055a, 0x8c000044ca0773881f8009bd37c1d800016022aaa2e06c030000010772901f83506d1851d549939264058309733065d4bc97e11a6804a09d5500b80c96a20d4e00b0001b02d46a4e21380004a09c1280054599e13800545, 0x170002a2a921540000080b01005c288461022940000899417a5cccc0609384080099532c2f00000202c0449448f555730174568c0230f243c1382d0284e2144002e95ce41cce2ea09c0000086c9c52681dd470b48fc7921e, 0x3122c74000992842624c599131a63c8a91923a484919242d8968ab50a8d94f0331609f9318c1168a3c57a820308aa478b8000b064456915e41878a6dae62e0782bc55d23c190af0012212cd6946ca78198ef57a06245a42, 0x25a6e52ad7b1082e07400042886d0845f8c091c5c4c31d15d8585521822d1492861700010a21b42117e3012d1563a230d4a51ea805a0b04fc3a00021b25aa150a0ab48e8411b29e0662c13f2631822d147ac115e1b141226, 0x3005ae635a00000a472ee000060e82b00026f4a2a861f486aa70fa0000405a21a0000407d0fa0000603f14a304742d059c3b8780f100002c04036102874230f0001252450ee00002c0400118358ac0a47519540552d5, 0x205cee8001e29843e9583ba6b4fa9fb40a8490f27121a1f40000c0163c9090000101b1028000028acfd80001802c271f50003c5309772b06b4e21dd000710ee9eb050a44e200001802c839eb000005181dd0000053d1c4, 0x42685cd69c43880003e83e40a84cfaabd55c3cd139eb42c2dd3ca1700002c060b042c0001f1774260001f07d3ea945028000fb53aa7815aa05dea89f50003c53087d3ba2d0ac2569280e43e800a8a2d05a0009c82d05a000, 0x3468ec0000c1de8e80000c2088e4003fe7a66f51c00088d11cfb9f70007e0f83d34660000580c2508bc0000b01843d148004328712aa210007101f0c143e000e2581438000e203e4308650c8000189c90c8000164b50c000, 0x7c8140c54c032918bc95d04eb0018a93430955248f35d88489b82849897159084492000008088d89700000147e93000186334eb1248000184ad228003ea1f50283e2b48a5bc2bd4723cd0923a3f6ac8d6d621826d54e36b, 0x1881c8000010d81b40001b47c9192421444e8415eca316e9e43910243488083c5f46b182314630d961439ae7b0c1b0002cb5800c57006d4d41b161c640d8001232484203052cd6b55aa1818ca6524b80811020001f4faa13, 0xdb174fb9ce83073de1bbe0e481c39d02a081b400500a0340c398002bf3f8390000fa0f8faa05426accbb22f2b436e0bc023a0f5cdfa2946711cfb9cf8ab060f8a38476060bcd4c6ee06522a4955c3cd1386d0e41b400001, 0x45305cec28137e7428295a0db00144a0f2f42de2a90288d11ce79f13df0611c3dd3948691c8f34247ecd6d8156cded1000040a85d41249434000fc23336516a7a4f22040000600b2582dc000db82f008e83d737eacd45847, 0x7ae9f0db28b5666d8002692ccb2a013d73a705d40c00512b6cdb41e466570e12c536c001348045f27f8ae28b5668cc0016659483e2aa897af008df8f511cef0391f836cf4e2d1f036c000fa87d42e0f934aca80474deb8db, 0x36c5a91dc15376924f141e3a8765e69b6000974f11e2000571599e23c400162af91a8974000e43a2730ddbc54920013e3d72d5009409bf39c74127bbc88d11cfb9d98ab078f89ef7bb168dd9c37e2351629e42b88ec00269, 0x3c49b4368000089f06a23b2d49b080af58549b4002494bd079360004f85a8ec9bb3a8f352f00036c9a6011d37ae36e0bc05476761409bf08ef7282a0e0db1403680080a8811d800448a2d100004d3008e9bd72ccb291027c, 0x95e0aa72202a04e71f188e9c8003f77f87b1390008b11590726f00095d3e23b00835136a6c7ef00cdb3fc80c779368004f895cb51c136c6d8001b63a3078ec9da7a06d8003bc790764e941e36c00134bd780474cdb06d, 0x1b4ff0041a895d3e23b2d49b52f1c12d09c93a1608b080ddd99587e764ed3d04760006c0294e8000e71cf7909c80006d3fc9b53e2574765a8020d480c9bd01a7249297a1f9f23e311e159f03927b0f045777d0b10025e, 0x8207993a0004e89fcdb1b60009d5fd8d44fe0029abf34ea000020d44ae9f12ea722d4704ed8d87ef040f62748b08909da740007ca159f18b2f58f81f74e8000564134e40000351aa3d471368004bd4468b25e0014528aa5e, 0x4244dc1424c5649704201900085cfa87d40a0f8ad2294723cd0923a3f6ac8d6d621826e4dc2f16d868cdc00036c36ce01d347a8ec0006d3fc01134a571a88ec519104b497a92d194da6d9fe4144e947cf627f4d86d8003f7, 0xfc45cb28936829d00000b270b329abf349ebe48b9651265b48f0976809700000c1549300029c10620c000c64283180000c26e8e40000b002b993d1370001f4faa174260f902a820315300ca4604eb0018a9343095479aec, 0x314ea9e00002c2f9251385cda129d0000300591e532001453bd524a514b8000189d14a000785110ca0077f70a93e9fa51ef853dab3524000f91d07fca3c0000c510a28001384b94d5f9bbd4e8a200000b0be5cc4e125, 0x9fd05cdfbed52e4e1f9af93d4a5c001665942396dbbd52e001ebbe92c6a24b1800514a5d6f16d53225d4f2a454ca280019400efee1826936010a254174146e9ff2037c29ed59aa600003151aa400002c3f1172ca24da02a3, 0x140a594f0cf53c00005a9e53c0022c45624ca794f00053d1662ba0e53c000062a8554000058a02f44b14baa45668914faa800002c9429e548000bb09e686a78005065430314b92a3a6ef52520b52e00150c0c7c2ae28315f, 0x548aba063e13a6ae20b96639c471654457be83cf8c55550000ff2ad55c001eac5856a7ca150ac58aab4002a4566890ff2a4000a28022ab826a25552b120070956000570a35122ab000a28b1a9e53c001ebbe95122dcbd2aa, 0xa0b10e80d035840013b438a00b00002ac514a2446ab7200ef505a9a494622012bc3a705d6011c384b08ae2c556e001e3c2a3a0b08003f27e67a96000051aacd5e000018aa15b8000164b0bd0a0550ac14b3bd416928c405f, 0x7870dce32c3001045fc1e7592001452b78270015e2ac37505cd12de2daa644bac3590b0c0000c58cb200000b58a45cb2893680b18001bf7cc7e140bbb4628216180037505ddec44081080ff1d8344b08d10004ecb021c9ce, 0x12645cb2b405a8001669bf7d2b48001bd37e95d66800a6a9d60b91637e7b1f34323d0b2c0028a56f04e002bc558b0cee5354eb05d7c91637e7b1f34323ceb0c0028a56f04d61bed7846fd6f16d53225e089f859099dfc2c9, 0x5c0b78b811e2dad0970000017111e10403750820b9c239c652111172ca24da0ae0000030059255b60015628a56f04e002bc587175659dc51affcdfbed344b78b6a9912eb64d1000018b516c800016b48e73bb50275918c2f, 0x158b1e0041351a6fdffbe641079de7925138d35640009f73fa801fe3db0f9618003587715b800558a295bc00826a355e2c38baffd659dc34505cdd0427847f96f16d53225d64231860b6c4e1735c26880000c5c0b840000b, 0x3454195628a43100209abc56eb0cff5352894593aac882f4617c9bf5fab2cb2d1b15a2f0f63f45c2834b8ae2704ab00000b246b880002f77675ceb44d5c20000600b22eb2c0000b01858e9aadd7e49d60bc1882c7f88b893, 0x566ffc8ec207a45a9f69bf273108f91f87fc474001cc3dd0209c800a6a4e1deade4d24e42144a23a47400535270ab1deade4a8b215600052c745ffac800017d26a9e558000eca0b7fea780028a53c689562895546880029e, 0x7c27e947ae5000475eaa3d7fe4a9de85f53cb8c0023da6a01c9c11d49aab17191d000b8e22442272b8c003ff5668f5719397845a9e51fa51eb8c004438707e134a8f840b8c001ff3a90215600047aab29a807270ef56f254, 0x3b2474002de3a2b8c0053500e4e11e91d7aab8d72ade5ce4a9744423e0ba610269361129ff20a23a0016f23d0be82d73ac04d3081744423e0ba5738003f4741ff2e90007d8e640f5d0001031d481eb9c0023d888f08b53ca, 0x5da8f96a85a2bc5daaa23713ccf97800045a98d2148f5da00172d065d2a25760001402dcbd2e94808f4951d377a82d252e900002c062e85d20008aae75d0000af08f67eb9c0050623ab31348cb5ca0029a93823ab8dde85f, 0x56668526bbd49a0008e8a3a6a24488506a4aaf84489b5dd009de9cb5eabec002405e0acd122f75f4002831ed3fc32d7b80001600404555250454772d092891ec0d624c6305465501542bc96a804aaa094801817122e47884, 0xa6a608b196a084f08e9ade0e2234ee3d5840951ff939884a3cfc1390008f48eaec77af08c12fc2d4f562c3d75306080024a3043d5eaafc000b78468967aabb0005065cabb1eaafaa6a4417dd2547a2255b9cb49b08172800, 0x3174afc00002c8b965126cf5748000160308aae500002eaea9800002c76a54000004610c2001604d1182344001729825c6951debd53b26202fae9512608002f05c6acd123bd3b2bb8c41fe4a8001201393040011e91d, 0x672c0c002ff5b6270b9b3a604001251883a6bfc001c05ca23caf0d85c69f12bafc329078e11d95dcbfa151880bebfd782b34487f97f0008a87c8ff4585fe00047ae53b217dde2893f0738500b7698bf8002fc58abe46a2fc, 0x1281e40024047a33a9a8e4b029310c255889078708b3390640a51d01a450dcb18c1f0cc84a0767f2dc4ed9627ea250000080ec1d800008118230000080ac1580054519c338005451a4348001c9382fe5820005bc5b54c897, 0x17c000ee8391dcb42a85814988612ab527d42544a8000101e03c00000e774691eb770e71c28673401d9a234666cf0ce3b527d42543b00017c2fe228b200151459094000018b788c0010ec7222911490037b3a0ce1e42b08c, 0x5da2cca18d2888384e85624460c5402f1af89515794a5826421d97704ea6138009496a091549c92d26c3c972118250993611482c83b078688d18c18be88ae90b5876000390e43044814d4598071b2254b51c77806ece1bf5, 0x302d643b0000723b968172118cb85f0bf001115ba96b14c000060a6128000060fc0f2000eea6318220d2fa1d0723b968158aa02bd2621846c96e478f30df6052a8a24c06897f24047a390452292b4c0981c1e390c129a8c2, 0x4808f47208a4525698130383c72182535184bb4599431a5110709d05826421d9d3280338bb827ac488c18af1af8a613828001292cf5a2a42ca0a4e4969361d83c8946d0290593b80f02986cc432d6ce5b48bd17ed3dd197f, 0x17ccb0b502b7d6e74e182b0009011e9d3544776a83b80f0bd05f9326b8cb00f82b73a2fc0034f7465a8c281d7d62fc00001634250001dd4c630441a5f43a0e4772d02b154057a4c4308d92dc8f1e61bec0a55144980d12fe, 0xec103b41d89b130b582b7865a9ebbea51e81cfc45c0560012023d87674e26c4c1be1220f0e4390c129a8b300e774694441c2740c8229ac40c55122a42c0e4772d04981104a0a41643659cb6917a2fc7db7463823099095, 0x4c630441a5f43a0e5260ee5a0562a80afb028612a8a24c08d92dc8f1e61bcd15624460c5402f1af89515797704ea61380094967ad412ed58230a4e496936bf92023d1c94d4452292b4c0981c4483d0ec708b339074ca5143, 0xa8a3746b800a8a35c5f8005ca7028315f9fc862c0af58550786a1d95dc0129a85f2cc7f97d2ca8a883c470b22f05a1bf8be00002c948b2001514648950014192023d1c872ce988a4525698144149e5b54c8976721d8001dd, 0x4c630441a5f43a0e5260ee5a0562a80afb028612a8a24c08d92dc8f1e61bcd12ed1840ae83076380b944795e4f895d7e09527c2f96614817e375774301a80129a9663dabe9654545122c8bc0a067e0ac000d7298d786e800, 0x141934a574f88cc6a16058b000561290014192ba7c27c254a40bf1ba2c93a8be1a8929fda7d1c272e0b8fc00075966bbb1c20013ac301a82f8002cc4ae9f0590d42c0b16000ac164001660045f27b4ae28b5662c8001dd, 0xc540a8000a8a38871000819034f196f000b78b6a9912ed00ae0001f8572101601a91045f2f949e5b54c89759659449b401f80021024a1a8b6c4e1734eabe565965126d04b00004ae4a53a8d47f70a92d24f82e7394095c, 0x2ca24cae43b4d22b20028b566890ff17f0003f12ba7c27c2545f16f1a8b16102cb2ca24cae4440809c8150232de000025355f305d65965126458ae44405e0a4b78e229c5c8564132de000a80e56be5c80054500c39472800, 0x58abe46a1810006052ba7c1589ca0025a51705d59a243b0b08ff18300095cca0d47f696a0ba813a073a152de3020007e2572de5fcca41e1a8b78b6a9912e421fdc4a4b49a60b88d5b25bc002574f85fd62af91a85fc002cb, 0xde6147eb5c3161919b23300074e0b9bd3b0d18c280051260450183000a245b97a678604002db1385cd9d16f0003f0b79811f8000c096049460cc2a94328fec6a1810003d60998500095d3e25a08105c709830006054a183, 0x1ee0002f988494569148d53d69559d09d0f0091bb36a39467cc0c133a705cc31bd3b0739f5c1d340721da8f7316e2c3c0000183dc7b80001009012000452b887e920798d719d9ca3005b9d312000002c9012000074e0b9d8, 0x37a7602e87877657ce81ce9fd11a80501a06174000fc1148a4ad16f0be60e09a4a31074e0b9d837b000a60d71ab605262184aa0e4772d0607110e81ce83a722150d22868cc4e89a2401e0460f70f000012181800268b7350, 0x60e089f88bb17103980001112209cb2dc00088303343494900003a705cde9d8776740e724f83b078e40f700060e0989d00035534807118268000b386023000506876c0c3c0001f85691488a2de928c405f30704ce9c17, 0x2d2dd424000016464cf800002c64c080053225da28fa000354461431a5131149eb0723b96824c83d106221c82902fe0eb610ac4c99d0fb6d01947d3450ca000452292b4354460073070022644d82e4820f16e3906020e96e, 0x91e3ceb15814aa289118315e2980379a20561747e15a4522286ad7c4a8a894c2704967ad152161ef136260481be230691432dc6f4178656063ea2041d2902fce43613021589933a69e3ece136708e62c3201f6690944c19f, 0x3f2728239c938507de71800c800181c44306274e84113f1174fc9901a49310c581786299df1c214860104b5b79c630e1c2c0ac000ee8c24c630441a5f43b2701cc969369310c2801dcb40ac17746c09ea82c115e0252daed, 0x3e0004eb038887420b8ce307044c80394981bcd10274e07ad0c5813f05ae2ec5c0a07e4730563947243239783e0dcc60f8300826163ba2c4629c0b660ca46031b016902481b8000102484900001844432800307044fc45d, 0x6f05c901cb88207c0002f1c20dc000394981bcd10d5118348452292b41e04d18380027413a7045485ac0a184aac0e0f441888720c814a3a10441bc4388a1106c9f9656d6c0f98c7ea73600a0e13e7c62b1dc5668bcbb33b, 0x17a158fc9f7662d1e2e06301e000060a90c60022ec010ac78c31b7d1bc1580000c54818c0000c2441580000c224140001d382e7604902430acd87e98c6b8090000394981bcd10fc1148a4ad07813460e0009d1aa230a181f, 0x37a760709d039d11a23a4f08873c6cc1e1282cc691436c20909800f79870e1618c6b819c3c98501e0001ca4c34435527c1e16634a23c461148a4ad0781ae2690b581430954772d0ac403c103686b83e47c3396e81dc28369, 0x10697d0e8394983b968158aa02bec0a184aa289302364b723c7986f34558911831500bc6be25455ea88bb8275309c004a4b3d68a90b2825dab046149c92d26c7e0d51148a4ad05d0f0268c189d8001200f9d31ae5320b95d, 0x3e47c62381f0009bc158440000920e1e13be7821b82b00080d00a0289a0900022480b010e00200001f5029f542685c1f41a82904d4497a16e6e1410180327ad1c8c191f22d13a3e484858868c644a03c0f800056775318c1, 0x250dac2e80042685c1f1eb04c8e6c0d629a8de42b0003a073d281e488e7c0281bf37cf2c280008ac011ec9c2796729e61ff3ab07a0f9c90a0000debbb3a0738e7c470900011d9b60da7f93481f3a60820c40682e9bc221ce, 0x2ec8bc280500001f4faa8916e5e9bb850000814fa87d07c07d1d9b62b48a4369fe3a60820bc053b05d91784882c140223bb37c158798194248e8fdab235a19060a9c0900000580c0c61900015a34643c2e863000890da176, 0x2f4db0418003a69a609a8936e4b0bd36c0f2001f5bd880a5b1070770013e801803000011ed97441c19c003f5a3e194000045be0a623c193e11662bd1f3bd07cea8563946f9e6056000f0de59c20ac001120500a00003e9f5, 0x8bcbb09e6762500008a4525684609d00e1e4002050fa7d41f0f30328491d1fb5646b43c8c15380640000b0181dc3c8007d8f603395a21e68c018040ee1e60008351201c598920ee0021824a24a6c4b9b6a124000db92c, 0xa6a2f86a2c58409c89b1fa3e4ff85480014c5687225a82e298000984803929a88a4522304f8073062922a1f23b916053000128acd121dc14800220a4f2daa644bb3913e0020bd354b42291488c00e60e00094566890ee098, 0x1148a4ad08c00e290c1c001300020b879130968ad07900105e9a87917c35162c2059659449a7216457011c440542983c80014c8f4548a60002a51495a17a2285480082f4d43c09f13a268fd00717cff9629f226c2f400417, 0x200004c0be0f2968520d4008b74a20a91c0be5f8d42596594498bda7f4f86115c883110e80a400001a9d8c20002f4610bd00001aa08c200001aa00bd0002a69d0a90004845480058b081659651267405915c888290000d5, 0x862ff2221cf0551160c9363aa7ca169c3083000291e57c8040000be1a8b161027216408c1502a0002904c0be4ae1e4025355ba510548e05f30c9f8d4259659449a7217b4fe9f0c222c570e4823883110081c73d3031e99f2, 0x3802291495a47a1e0e982a000040151c01148a4ad23d0ec27d81c4414c740080000203917288f2bcbf21841e1a87457aae30094d5de2cc3db0081bc153986ede282a0001e44c0be1480406a2c5840b2cb28934e42c81195c, 0x2210143b0000e2234ff40012c1480002a0204a4bf841000040150e45ca23caf2fc83c7457aae377941966249203008ff004a4a35088415132104f94584488bcbb09e67c0a80023d777070b24064de780f0bfc082000080db, 0x2de274c1aff8000804a02a000040150411148a4ad07813460e00094566890ff0100000a8082570829d60f27f1a8968844178950b8d82813a1415279ce83073e158520e41d8399663fd099650663cc39e2a9e008200292896, 0x36c8a4ad23b03e12209a8956214202c5854228d019e1560978f95194da159fc065386795f29c20327ac1323918323e45a2747c9090b10d18c894150190000400202a4f895c6a2208010147aa895feac4150000202291495a, 0x3e10f22c9f10a00022c2243e6120005065810ec20c588ac7fc20800a0cb021da0d8791113c1f18b21040001fa1407c0001f03e0000f81f0005640fcfd03e000ab01f0540028350803e0010ba054260f83e9f54d21b4ff004, 0x89680a2da784cf10838a0a5734ce98ac0084744e605647af88d81c181d0050386500001162406480704b41d177c75e1f9da0ac002830410a01c56f048580b7506988878171339f14c916c29000a0cb016f04840712a1ca0d, 0x1402905000001a8685200001a8605000001a85848000064212dda0c01420ade0a02582407100e14a2520a0b912d0145b4f110832c00818ad0fb25a360f8859bf839477df1c3738c10400019a0c1056f0480a014a2505c, 0xca19836bfe36073a0623d0ca0028305c3e112e2da020da001599f30cc0000cc4aa0d0ec38a0a05407c208480a0599604424cf43a1e50f0a481cfb06540080a2d4514d01940045b4d0f5a00c003821940051023f13a7b052, 0x1c81e0001f50fa066832c00ca8361e2673105cd6d8412ccb78b6a990cc1c43b1f93f01e1f39ca7c881a001d11c81980007d3ea8a4ad3740f000228a069e31383b0003e07c62d871000acd0206d0000668344a876b7838a0a, 0x825980cd065809d832a0d3110f13386d0cd10c39d050b81d8fca084151742e0000ca064c406d0cd4196020d87899c209665ba1c43b1f93f1174039fa8542cd2b8780f2198005064ce1c42140c8126e8e72df8301e4001d9, 0x23f022794f40ca001ea3ff8a42cce042a8007f0388000334193b2c041b0f1338412cc170c4065a0a1ce21add3b81d8fc9f88ba7e8334093b21e2090b33a50a8330004ce7e0fc9ce5bf048330004061d8fca0841517432800, 0xec7e62907100099d019f1a0a1ce218710ed14a279f940d0443c0005347e20887600099ce72df8141c4002043b2ab0330000334196020d87899cc40415ba170ee1664ec19682873886198f81f13e41c54d1f88013d8ea1d9, 0x3fe810330780e310c39d050ecff8fca08415174328003ac760a9076000066832765801042e20d878194ff9884081983c2675ba770389f40ecff8b09ce5bf0aa0d418166968388003f27e22ebd43f42ce1507600099c38bfe, 0x3dc968dd0b37d4fe1649ca86ef74e30780008f60987600141846c3b1ea620398000e2ff8fc20a4131743880039c760ebc1a0e2001338667fc7396f9d8834198001f93f082a2e86600017020819a0cb013b20d3110f133865, 0xb880e8343b5bc19a1e0710ec362098780ec0000c86589482839d060b880e1dade0cd0f104871884b00210760f0730b54077d4800e0c010ec0000c86589482a8305c4070ed6f0668788262e8730e310820add3b810a00417, 0x3e0000cd065ba1081501f580104b30480a0170ee0658950ed01ade0cd0f038c42a1d43c3b3fe1a6148ec1d72267d903bfc803144f18190000668306589417101c3b5bc19a1e20a4121d8ec1d78281d8000190cb12905073, 0x2de9282800040a85d0ca1c38887d1083e3ea1f4ad229032231250414bebbc0e03946ca1d2d84891ebb45123e21a9a84516f082000008081701200021f3ea1f420a9c0820000580c0541040015a21e68c59892054000e2562, 0xa8ea3083028504bb40c06600132a6186500002c060520b800041a890a4000008bb99417a664cd170129684d01dc1280020542e8650e1c443e8841f1f50fa569148194bebbc0e03946ca1d2d84891ebb45123e21a9a845010, 0xc8442000db118000058ab114000058780f20010e8c150c0692ca954b06e43fa5f4aaaf45883342a1e00000c1e01d8000718c21c40000806a1c4000010160300403f14a98c78a5118291c230650bc13840cc49983b82d2d0, 0xfa7d54e05c8a8accbb22f368dac4b00001623c4a0008891084688f0007f4b491988ada4d708d00087c3e9f50a0a706a84100e8a4ad1a30b82315b98d5665d9179b46d62300021f3ea1f42829c1aa10403a292b468c2e525, 0x800700dda4083274c4c0000074f4023d87d819cd190f2b42622c0773809029b539184f004c9c183474c150070a515046c443e4276208770009284d09d000494d89736d4268003dc7860e84c8004485d4931b46d62600021f, 0x4ca069292820de0d0402e41000016c27a1320000580c0ba2600005d130f6c2e8000ba1dc01d3d008729ee26f1300a84c8070a5000e0240a6d4e4613c311a7c6210980000a84e80783c148e41c3800700ddbf613200134852, 0x4504d552a3fabe3b05d27e1829654a9b913e001192464288ac2da2813e8f04055f1d80615e834064a55790c30668544f8004609044e8c14788ca3589f00129e4ec680b44d13289d00009d2a90510016a342221000001426b, 0x91d0806e2f69548199c13e0950aa4844517c52460064a6c828ae4f20c800461abe3b02d21d4ca20251a790680c862af20640010845f8c05ed2a8b51628d630d5f1d81685d2654fc4d060a5996a320520002f68c84f8b5, 0x8c719a328320001b8bda5533891c1905b16a0d05d27e18296553cd40300cc9a93a5760c8002a54863201421557a0cc1980016a5ed6e2634e29f939a2d0504d40d2bd54a0d063af15e46e41a0004288ac2dabb2741813105b, 0x36e4b04e89d0005e8bb37313a000031460c0001120043e67d222c472705205fb11068e1df4998512f492520b0b6002a2834068000648ca7da0d00010c21cfb4198000dc5ec194688fd2224eca79842762f85b8c02d631467, 0xd4174000060f816c000060b2164000770084eaa585d25e56806bdb2e819d121b42ec4a1379960b6f0992d252701808d52a80654c4eb2905d1722e999024eadca17c01a0000982e744dcc4f82e0000187f89f0004a0da289, 0x164000031921620000318915c000023db2e89bccb0677dae51c7984148d74718a6a4a4e08d3e98054a8df8ab15600201c172f856dd58ab000f0de11f414c002a2806180290001508b9174a887c0001642d85d71e1a800006, 0x7b65d1379960cf5195387c0064b89f8a6a4a4e08d3e98b91769503433300dc793c14816dcaaf62f8049d385b000c9c0181402517001800006012a33271562b84f8b1044dce2e0b217401d34bb7006000031af174000031a8, 0x88e810fa3bd0b6000a40bf622160003c27827cc19800050266a34af4361dc0213a54e0cc069a30ea0b1ed9744486d09426f096c002c05b13a4e1e11f33e911406800008f6cba26f32c1a912176a8d2bc2db0b05c16c00004, 0x4493e806c4388b0e8fea0477a034004fa4487cddec444087c224c563fe0340000427486c14099a8ca9e5787701af69f70473944fded9743685d89426f32c12c1993813afa41a0380b016cf9b250c05159480305c00c003bc, 0x8e16c2d80027c4e90da691ae5306e89d0b616c00148262524f985b88816c0013e1d4154f805b0c01887a3096720382d8006ace50588600001f0a39f864af4c1c05b0002fc6d4448847ccfec4508e000039c213afa419800, 0x3fa80e22c0c3a27320c860000010e13d58b0a24db92c2f40ce901baa470082dd250b60014b3bd88882cf81f283b0a8f505b001015201a622a579b78330000110da2401a0cd332690b6275f483401a0010da6913afa4e11e4]
private def c_0_3 : List Nat := [0x2d246622b7235c1d4003e17a47c9254448846c4b9a013fa5a5d9c4535c19c000607aaa242dbd24169282d8007ab160020607c280d3228936e4b0bd033a4148e92a96888f28f90600011600205b2709a4029ba4f111221439, 0x67615c0032861415c52000068f3e0e0383e0368a4b110ee00025bd527486d00877894f3c1c3280ae52d853260e818816b8d6b02c416800402494d89730ea7c0fd44388a524fe98e64ae401c01d798f8d03077001112211fd, 0x4949a61e44941a15c0000d7ab1600213a436069411270961802d93800e54072c200ce0d09f02d85e8c52544d89877cf53bd326535c88621e81dc5200e03a15daf8dc14d108fb08d7c80b0168003e0368a4b5e14c00099857, 0x8b00109d21b0340d09f3930aea24db92c2f40ce901baa4700a928e309a0e94b31288aef622055070039059f87c6ebd0302c79a0b00006203ac25928550aa0009f0348af165eac580084e0a80e5074d7e228e3568b21dea9e, 0xa401c1526911e9e22cc573e30f1002028900b0000044360a04cd4654f2bc06c587aa0b62cc5732c53c163e10aa0e867a9651201d1a4207a47c9251253625cc3a80d00001292938234a26951b72585e81985500115e2cbd5, 0x701ac2cbcc7240742b800216425c485b0006e8f83d43f05e8db89543a9580d282106ebc7a109070e39b207b1c629c6b34b81621445af30ae00222c44884a58b69f67c8728ab90c6ea0e80011e23711016800008568d190f, 0xae15c0054b43a9580d2825401562282d4ae2562c0043e115dea14f36e4b0bd03337415c070591c613589057000ad20595434c455b785900095cdd1f07a85eaa5aa025870aa321d0ae6903a1a033aef9002020b6c75bdb3c, 0x8b29e0f8443292ef0fe85b417078f543686e7b0160008b1164f825712a010e12894d3080f90da3f4ad188b63070075f1a0f7cf004e085b00152d0e828a8ca9d504580aa0b12b93e10009d2b01a5055aa2282d0747c22c996, 0x4806ea06c1939a16c00004385164f84434f0b14ef96535215e0305ba246e8f625e7ef4668fa6d0ae000021c280cff0dd05b000734e79a72d0ec0dd15e83215c0045800952d5021d0515195385505895c9f1c20ae99cf898f, 0x40275e268570000102bd252354aa0316839e15c004593e00113c44329216ce02400ae548e982a77e01cf93d70ae0002dc593e110cfea780084f8e10950ae0aa150dd1b415c004593e110cfe8044aeef0e105783d0a8ec9f2, 0x8b001013a2c0ae658f8a67a4a4e08d454a5438c26a4038095c9f1c212a16e2b82483877cf0437048000a79ef624d5c1c01d78816c004008b00111645909615d33d2527046a2a52a1c701920168382701f809562e0e1dda03, 0x4ae568d190f11a124004008b001015c54271112214453987460ca4037495cad1a321e23c158001c60ae2b94f0ae80d0144d77d07c249243c0724ef32484f0948c82b000135ddc1c3c27821b9c54ae4f84a83862415c00400, 0x7340501c3130280004f85d8b08447a10c21419cd238e0f6d29cd03862604c110336602143380077cc5900202070f30338001642e9db8600009da1e50040016c0015a34643c5982a83c9a44d43c8928002b8003a2902059ba, 0xb26e80a00013e174020ae8b04e2229f08ae0694154b5400b472d4654e540038490ae95dea13e12a7e1af8a71ac16d348b10c019c0a00e62604c1985937412400269840050d20746eacf0b38140009a4492c5352edc5d36c, 0x50551a57aa7a96a811602b80116002454270542229f08ae53dcc0490290f21c2000280004f85d0082ba2c13888a7c22b81a50552d5002d1cb5195395000e9a45882a8401812bbd41b47e89f0956be29c3381401cc4c09833, 0x5055a81454695ea9ea5aa04222003824b0490022c00404e8b0cb02b0287ca2391b3e115c151c24aeefde59c0040728e0c1a78c74c1981400016e830330010ae101e03bc80e1342c400ef8e4c2a85c5a4b89237060a80001a, 0x12a704b43be62e75c1c3bb00a0022c805a5e0101525727c2542b44588eef02c201070eec028002b468c879c011e9015f52aa5a0a8004fa00b1153c4443a27320c9ba4ae568d190f11e014001f088b11c9c1f28a80800001a, 0x82e6fddd9d80540000a02037506a0c9db0280000a240040000d31152bcdb80a00000809d1654b43a0a2a32a71001c125a114d4a8257a56034a0ab5458059000120148b212c100058853ea92938a5e46a2a02aa5438d2bc06, 0x200080300a00013a2ca9687414099a8ca9c4007006492d08a56034a09500ef2755a84221b4d52bc0200301a015121b42ec4a031a573844ecf22660289f53402a270274018004484a0bb1b40089a2929382354a810413, 0xfa8650e22143e0f86aa292b4104038503722114e57b18c128241a342c32130a870b889c330390e21da4787905006013253114a4575aa7504b3c3806e47484525aaf1182504b1dc0c82600280d087114028000160301200d, 0x2ea499bf02b0002549f1b42ec4a00a0873844ecf202a4fa9a0150009f4791330472903741500000a064722ee01b0c20f0d45c6bd4021ed0480010f9f50fa0147229c34c57972a5d352b2cb2b6d01a001099c403e85d029f5, 0x9ad2063bc8d9af20a3c4909b120e3cc919b32123d4929b72163dc9390d1f081c878faa14208160000c46187f42a104002474900f0198006ae1a83101d624135e984f256c041900041c5d4933e06fc7041600037676def20e, 0xa96a800d282ad4b691e9a622a5781582c7bc728863e036a0507f3570640798901109ae85d897d03c0008a814022c481c03232cf4e0384f256059900140005ec0b0250671a23f48893b29e614d19a51fe3ac899ab2023b48c, 0x82e0f4681bf0641a0cb0fe7a60742792b022c818a2f82281520c01d000dac3a33b0d2d5c3502e03abd98082503a002a2806150094001ba7a8acea5aa0ad49008a95e0560b20abde37e728863e036a050190fe028001ea2b3, 0x5043bc1382b0f4e65b584d01cc48070007c00ad9d80e2aac4810b570585f87b37e056001b2b5a22814d9f02c000f8031364042c617c0880560001454654e0a9ea2b339455c863e003a6d40e8000515195394e1c42549f1ba, 0x838ba9266f2dac3d33b0c4051ab82103a0018c2f811005000028a8ca9c9f095a96a80152b31c4538b90274582000d282ad4078dd01482e0f46801d7bc838ba9267c0690070f46c81a010b18628be02a00e0006fc1e81a, 0x282d958a0fe0220500880003421829b14022135ccb510f404c0001e1080843407a6ae1a83130e67804809c5c0240000d2f80221340a3511fc189ab821000dacda87a6f2cece50147ba1340a00004a079af81e0000187581e, 0x34a0ab5028a8ca9c4008443752d5013e12a0a9598e229c5c80715a34643c290118268f4e000e0000694156a0515195388010886ea5aa021e5689f095566388a717204e8b07787037436e0b83d1a06fc0e8120270620b187, 0x2c060550220001f21f44207d09a1c0fa7d502a17388864dc88418c85913c8f030a091d2af4a61c2bd84850e0e5308660f222813076050bac3724b4229a967a860e23202529c00a95d3e00e4400380000800203807000, 0x8767f80a0004427101f21f42607d0287d3ea8650e02401d000dc88418c85913c8f030b3d4157b090a1c1ca610cc1e54e00503201008c581a9080f944488499d6f0120260440000b07404c0000b0180480900023246e22012, 0x5fb46c568bc1c032d7bacc8040500021743e8841f21303e8650e1c400a9f0dcd7b108121438714ae9843b02854e4f84a82401d0000894e1c45c9448145b40440029a53ea580a41e82e7aa88ac53b80500029a52cac0e8441, 0x2882a53a8e04bafc6a143217a77e9fbd3a7c7a46102322c08400005032ae86a2754ba7a80e80000a065449e25749d46a0140000152b8191c80357741e4d90c171af53a23500a1cb7790541b80d0005129ad165ba0100cd18, 0x22034072b4800048068004427101f21f42607d0287d3ea8650e0113722106321644f23c0c2cf5055ec242870729843307900a95d3e01981896a0b9bf028075ea0211a84e21004088910933ade02404c0900082e0140cadd, 0xfa7d50ca1c03203577a5f0380e54384846c96e47a3e5da4345126a0209280280e1c8582a826049895d3e0f5598a513f8408891093399f02603c001f542e0f860c8f916bb51f10d44a0380780e0000051300e0000152ba7c, 0x4328710fa2107c7d4e207d0320153e25712a0352faef0380e52623650e96ea804801d23d768a21c88f88693e4d498008160494b6cb989c01f0011006d3da53871172826102224422e067cb4b4200a00110a1f42e7101f205, 0x522028001105dc474ec98811349571bc214697a8ca6d1b074e0153539c034fc3fe19e7c0e1224366f54562c501a0008ed358b8a262ebd57d2890e11f07fc7e406bfc3d0799fad1f01a000ed1db83e7a0f33f501a00102a17, 0x9c40ed23c9a06a0da30a2e22a1180ba1d4ad606b1263182a300d48b59cb5d2895e504af40dab62080281425f1721e05aae41e6a45759a637232077aaf006115e51c285445cb29a96da00c000c401553541826508afc58566, 0x1089096a85a2bd5511bae90148909417613ccf8050005a01840800000202d71bc21b138a4d03b0063baaaad022a1180bd81ac498c60d50170996aa237108b54af2e90148909417613ccf8078005c6ad62c1b30140000080b, 0x600280000b00217a66065989329238eeaaab400804e91d2404149216c4b51b0275d441c052e64f402800001017554274ca48e1966205e9983b96801091d2404149216c4b51b0275d40988ad81ac498c60d5009495647c8b, 0x34b392895e2f4a095eb7f56c034005351464404891d0148f49cd062bf4955f1cb3a73f8b309b840b2926bd55126449543e77a818050000104769aafb5c6ef4ecaee01a620449d383b0080500a00003e6505e99802a5ca4e, 0x25a8d813aea20e4dec0d621835402525548821168ad52b65e1bf81100002c040012584567104693405ec0d624c6306a80b84cb550420a05aab9cbd00f00002c0400106c8b88a92c1033882303b02e8752b247b0298c60a8c, 0x1052485b12d46c09d7502620e4dec0d624c6306a804a4aa91247c8b108b45212d52f016aaa0a05d004000008016004b32403b217d44aca11c83cb441501b2507755548eb4008115259238078650bc13a624cc92020a490b6, 0x41e040069680520340000aa0c044f69fe196044005062bf3f8b300a480045deaf5598a26012ca41e0400696832a74170812022000ff3d78046fcec3bb024000008080172507755548eb400812c01f2383285e09d31266490, 0x4800424a55548ebc1730174568c0230f243c1382d0284e20400000800202c1b08145d3882312807605d0ea5648e98c60a8c034b3928976504af4820284beb90da020020000b300a4800446c2e377a765771880be7f944aca, 0x519540078aa5821942704a25b3101425546c2112dad55da578bd05a6ff55050ae8024000f844583a7c4561df80c044b40110010aa139d0022001120100200000524001af54082b35eeb8dde9d95dc620ff00d00000405808, 0x34050108b0f54022401b0b8c013bd3b217d56a897af008e10118b27c6229ce2d004801c3686e04c010008b315cef0130000200680a004901718d8008204018030000040400b9283baaa85148eb408a92cb03589318c1, 0xb03589318c1aa05a007a8c5822bc3284e0942aa6202825a9551b2801082412da825aabb4ae97a0b4cfd128a0004000040010160109c28906c205174e208c0ec0ba1d4ac91c07a6318206967251504af4820284beb902a803, 0x2c3f1172ca6a5b800400084d02a174328710fa213887d43e80507c009308b4518b041c82820c8d94825b09123d768a23048f886a6a0060000400b0020292000d008041ea802270a2401c941dd5542881248eb408a92c, 0x352614125f53801005000016012831385989a69abf35f245cb29a9014ef5279ae2da479b8004000928b99b124adc405000016011de85f24a5ccd8a920fc45cb29a96e20100000b5bc6b8b682d008a982f9252e66c5b9004, 0x1449a9441702da4794eaa354c03c0000b0020200600207e295318f1b02028772d04a23054655015ea405c24750406247a3e916bb42d0aa25a9545126a510ef54927401a000008080180081f8a54c63c5288c148e0d878286, 0x14a98c78a511836052380a1dcb41465501542bc96a825209540c0b891723d768a247c1693528801ab780780a0000040400b0180081f8a54c63c6c080a1dcb41288c151954057a9017091d4101891e8fa45aed0b42a896a55, 0x9ef3e67c01000002c2f9251385cd70138a6afcd7c9172ca24da080f00000c0500d00084d02a17432870e221f442014fa87d07c029308b4518b041c82820c8d94825b09123d768a25148f886a6a014000058010100300103f, 0x6705c008000550a26063e157059807a69a0c109601ba82e6fcd82817be8193c4f18b403c0000b818f855c166550a2407bbd4b8b78b816d23c0420bd3500f0c1629172ca24da000f000ef5f082f37f109ef9f69e247e2d1b2, 0x4d26c225409406048002b88b0f494701100002ca80e50be4944e1734e8650080077f6338a0011571161549f219f108b81192d2d08080001c4539b0011000650a80e582f014eb0e229cb0934ad63b850a103603a033466444, 0x5ac01c68c2a0800400000101603d54289ac40c45822b1daa88083bd5bc5c0b691e022a8cca3fb00e03c003bd512540728112cc388a70127a404defc0937e044002de51265dae99b9ec47d079f60451098a9f009914809800, 0x4aa8d940282012a400c0b848d22e47a2a5da21018a3e1601696aad1456894798ed0d8a895786f550a247295051003d3dab3448f50b30e229c0416f1700265b48f23854665003a9d8609a50544a00e001443bd888f093a194, 0x8a2404ab052cef505a4a31003d5740c7c274d5c4172cc470e72ca7bf115079f18aa0100000b51227559a2453403c0000b512a5c4eab3448a7c04800010004058029283baaa85148eb42c0d624c6306a828c5822bc5512d, 0x3b892a9abf35f26c48b965352dc403800800fa609a8d448acca74447846e89f41703cb480b11439c0a5f344509e7e59080700002c0400100401c1b08145d3882303b02e8752b2474c63054601a59c945412bd2080a12fae4, 0x860494b99b10ea01c002c53ce594d4bb2024001f4ad202c450e73e6776a042792b3ac92a26ae1412c84088000167b4d624f3b8684b691e35cfcd7c9172ca6a5b801000002e003e9826a35122b377a01e832c33587f8b8923, 0x3ac8262681000002cd09ba0847f808c3058a45cb29a96e00440000b494494b99b16e4044000010169452381b16089c7923f030af413a3604c2d53bc007d304d46a2456601c082de2da6b808c17822684dd1f80847f809231, 0x69403006000204031aa71ee6c7f13d1d2079c5006000018d5806001111e11ce37505c09000017001f4c1351a8915991b05af1cd62d23b905e9a81100002e003e9826a35122b3020b78b682d35c0460bad239cf99dda81, 0x1602d5370c80500995b2274ee09d16215a8e3c87786e46c1c11faaf42292c1b14e068a5403c5d0f9171ea199020018fb9ed888f082000600002005bbd06d001f4c1351a89159811025419619ed41a018ff12389ae30d8806, 0x3f3174bc99a75801c000010160fd288a518358ac0a47372bc40328252606096c8f4549545808418c01800004004304030f01dcb414655015e0180000b002022b11b948f5ec60a51800fa609a8d5668907148b03006d67abd, 0x1385cd7000700002e09d357e6be60b89322e595691ce78e5b48f0976800400000b800fa609a8d448acc03d063da6b0ff24f3b9101ded357e6be49289c2e624c8b96568201c003e9826b7a22c447846ea0bad2052574c33e6, 0x4528040040fd23a5100c01d5ea824bead85c8f046c09c0100001000405a51183606003e9826a35122b348e062a648b91e8a976a3e1e62c02d06c18c89413807020770d60122e05b48f2d482e6e8211fe58c8c618125, 0x426864dfa81776822269d74130600721a4b60f027a45004c84010000184500100000a84cfaa0507c7110fa1701c0040c261168a09462c120c0040000c0020040003f14a304008e85a0b38770f00020000083f48e0080a801, 0x84fb4ff1bf82305e9a9dc56ef096f1f85325b6212673dcf0e040047f107162a0859659563b8181478c010003ce71a1b804000015ea80a826a34009ba00505df31bf004000dd4177ff060011cf0807e2238020007101f217, 0x180240380040a85d0ca1c38887d108050067d40207d0040f92faef0380e51b2874b612247aed144aa91f10d4d40180000d004a24020000060080100000a028013e9004000029f50fa8710c80a00304deaaab51aaf1ff802, 0x1a038e841a83273cde3be41875ceabbda0abb0f7072a054100800001a0083980e000941e500b00003400801000010010b7014000020020fa7d4bd00900001c028020084000400043e014069f50fa0080180653801c03800, 0x52e040058000040100680555aa58080000fa7d50c80943802806803004010029637ae5d91780b3e49be2b38441ef94084177fc044091f988a02c001fa3f0fa54481200141a9a91027149444a9f5750092681100000401005, 0x20ac00480000886404a1c01400c0080543e1f4fa80d00458deb80b5601115097645e045c241780d05907be5378049df1fc77a0194e00c00c0000600f0180000100401cac0391d73aa6780900001a0140180200858deb80b, 0x82e02c0000901c0280688901400005005494028000050040347a80a00002802bbd00a00003802008a580500000a0340400600601c05220012024003d7804ae15e00a00003402803004011eb96300c8914b80900c00001004, 0x1001801802008b4c0100000201c059cf002000050018300040000e0080240280701a4080280000a02406aca01a00003802008ac00380001259804800016030031bf01c0000280d8040300000900401002a9a00a00005003, 0xa004014470020000600d]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 946323 187040 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1977 96 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 187040 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
