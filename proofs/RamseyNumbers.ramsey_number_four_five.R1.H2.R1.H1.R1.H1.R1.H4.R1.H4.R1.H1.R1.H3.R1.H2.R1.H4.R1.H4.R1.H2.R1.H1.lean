import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private theorem hmB_0 : autsB_0.all (isAutWord 7 1755936) = true := by decide
private def ptags_0 : List Nat := [0x2b0630000f0630007e44b0007604b, 0x78163000780630003a0630002e063, 0xc01b28b0c00f28b1002d18b1001b18b, 0x1c02d28b1c02b28b1c01728b0c02d28b, 0x1802d38b1802738b1800f38b1001738b, 0x494710003147101402d48b1401b48b, 0x498710005d671000496710005d4710, 0x5da7100049a710005d871000518710, 0x5dc7100051c7100049c710003dc710, 0x5e0710004a0710005de7100049e710, 0x5e671000566710005a4710005e2710, 0x494810005ec710005aa71000568710, 0x496810005d481000514810004d4810, 0x4d881000498810005d681000516810, 0x5da8100049a810005d881000518810, 0x49e8100051c810004dc8100049c810, 0x4e0810004a0810005de8100051e810, 0x5a4810005e2810005e081000520810, 0x568810005e68100056681000526810, 0x51491000314910005ec810005aa810, 0x518910005969100051691000594910, 0x51c9100059a9100051a91000598910, 0x5209100059e9100051e9100059c910, 0x526910005a4910005e2910005a0910, 0x5aa91000568910005e691000566910, 0x596a1000516a1000496a10005ec910, 0x598a1000518a1000498a10005d6a10, 0x5e6a1000526a10005a4a10005d8a10, 0x5dab100051ab100049ab10005eca10, 0x5dcb100059cb100051cb100049cb10, 0x5ecb10005e6b1000526b10005a4b10, 0x5dec100059ec100051ec100049ec10, 0x5a4c10005e0c1000520c10004a0c10, 0x49ed10005ecc10005e6c1000526c10, 0x4a0d10005ded100059ed100051ed10, 0x5e6d1000526d10005a4d10005e0d10, 0x59ee100051ee100049ee10005ecd10, 0x5a4e10004e0e10004a0e10005dee10, 0x5a4f10005ece10005e6e1000526e10, 0x5a5010005ecf10005e6f1000526f10, 0x569310005ed010005e701000527010, 0x49461800454618005ed510005eb310, 0x4566180059461800554618004d4618, 0x49861800458618004d661800496618, 0x51a618004da6180049a6180045a618, 0x49c6180045c6180059a6180055a618, 0x49e6180045e6180055c618004dc618, 0x5a4618005e261800460618004de618, 0x568618005e66180056661800526618, 0x454818005ec618005ea618005aa618, 0x496818004568180051481800494818, 0x518818004988180045881800516818, 0x45c8180051a8180049a8180045a818, 0x51e8180049e8180045e8180049c818, 0x5e281800520818004a081800460818, 0x5e68180056681800526818005a4818, 0x454918005ec818005aa81800568818, 0x594918005549180051491800494918, 0x596918005569180051691800456918, 0x598918005589180051891800458918, 0x59a9180055a9180051a9180045a918, 0x45e9180059c9180051c9180045c918, 0x5e2918004609180059e9180051e918, 0x5e69180056691800526918005a4918, 0x456a18005ec918005aa91800568918, 0x596a1800516a18004d6a1800496a18, 0x518a18004d8a1800498a1800458a18, 0x526a18005a4a1800598a1800558a18, 0x45ab18005aaa1800568a1800566a18, 0x59ab180051ab18004dab180049ab18, 0x51cb18004dcb180049cb180045cb18, 0x526b18005a4b180059cb180055cb18, 0x49ec180045ec18005aab1800568b18, 0x460c180059ec180051ec18004dec18, 0x5aac1800568c1800526c18005a4c18, 0x59ed180051ed180049ed180045ed18, 0x5a4d18005a0d18004a0d1800460d18, 0x5aad1800568d1800566d1800526d18, 0x51ee18004dee180049ee180045ee18, 0x5a4e18005a0e1800460e180059ee18, 0x5aae1800568e1800566e1800526e18, 0x5aaf1800568f1800526f18005a4f18, 0x5690180056701800527018005a5018, 0x5ed518005eb31800569318005ab018, 0x514520004d45200049452000454520, 0x496520004565200059452000554520, 0x4585200059652000516520004d6520, 0x59852000518520004d852000498520, 0x51a520004da5200049a5200045a520, 0x59c520004dc5200045c5200059a520, 0x51e520004de5200049e5200045e520, 0x4e0520004a0520004605200059e520, 0x526520005a4520005e2520005a0520, 0x5aa52000568520005e652000566520, 0x5147200049472000454720005ec520, 0x496720004567200039672000594720, 0x498720004587200059672000516720, 0x49a7200045a7200059872000518720, 0x49c7200045c7200059a7200051a720, 0x49e7200045e7200059c7200051c720, 0x4a0720004607200059e7200051e720, 0x5a4720005e2720005a072000520720, 0x5ec72000568720005e672000526720, 0x456920005949200051492000454920, 0x518920004589200059692000516920, 0x45c9200059a9200051a9200045a920, 0x51e9200045e9200059c9200051c920, 0x5a4920005e2920004609200059e920, 0x568920005e69200056692000526920, 0x456a20005ec920005ea920005aa920, 0x458a2000596a2000516a20004d6a20, 0x598a2000558a2000518a2000498a20, 0x5aaa2000568a2000526a20005a4a20, 0x45cb200059ab200051ab200045ab20, 0x5a4b200059cb200051cb200049cb20, 0x49ec200045ec20005aab2000526b20, 0x5a4c2000460c200059ec200051ec20, 0x45ed20005aac2000568c2000526c20, 0x460d200059ed200051ed20004ded20, 0x5a0d2000520d20004e0d20004a0d20, 0x5aad2000568d2000526d20005a4d20, 0x59ee200051ee200049ee200045ee20, 0x568e2000526e20005a4e2000460e20, 0x568f2000526f20005a4f20005aae20, 0x56902000527020005a5020005aaf20, 0x5ed520005eb32000569320005ab020, 0x554628005146280049462800454628, 0x498628004586280049662800456628, 0x49a6280045a6280055862800518628, 0x49c6280045c6280051a628004da628, 0x55e6280049e6280045e6280055c628, 0x5e262800560628004a062800460628, 0x5e66280056662800526628005a4628, 0x5ec628005ea628005aa62800568628, 0x456828004d48280049482800454828, 0x4d8828004988280045882800496828, 0x4da8280049a8280045a82800558828, 0x4dc8280049c8280045c8280055a828, 0x4a0828004608280049e8280045e828, 0x526828005a4828005e2828004e0828, 0x5aa82800568828005e682800566828, 0x4d6a2800496a2800456a28005ec828, 0x498a2800458a2800596a2800516a28, 0x566a2800526a28005a4a28004d8a28, 0x45cb280049ab280045ab28005aaa28, 0x5a4b280059cb28004dcb280049cb28, 0x45ec28005aab2800566b2800526b28, 0x560c28004a0c2800460c280049ec28, 0x5aac2800566c2800526c28005a4c28, 0x460d280059ed280049ed280045ed28, 0x5a4d28005a0d28004e0d28004a0d28, 0x49ee280045ee2800566d2800526d28, 0x4a0e2800460e280055ee280051ee28, 0x566e2800526e28005a4e28005a0e28, 0x566f2800526f28005a4f28005aae28, 0x56702800527028005a5028005aaf28, 0x5ed528005eb32800569328005ab028, 0x5d4730004d47300049473000454730, 0x556730004d67300049673000456730, 0x4d8730004987300045873000418730, 0x5da7300049a7300045a73000518730, 0x55c730004dc7300049c7300045c730, 0x5de7300049e7300045e730005dc730, 0x560730004e0730004a073000460730, 0x526730005a4730005e2730005e0730, 0x5ea73000568730005e673000566730, 0x4d6a3000496a3000456a30005ec730, 0x498a3000458a30005d6a3000516a30, 0x568a3000566a30005a4a30005e2a30, 0x51ab30004dab300049ab300045ab30, 0x5e2b300051cb300049cb300045cb30, 0x460c300049ec300045ec30005a4b30, 0x45ed3000568c30005a4c30005e2c30, 0x4a0d3000460d30005ded300049ed30, 0x568d30005a4d30005e2d3000520d30, 0x4dee300049ee300045ee30005ead30, 0x5e2e30004a0e3000460e300051ee30, 0x5a4f30005e2f3000568e30005a4e30, 0x5a5030005e3030005aaf3000568f30, 0x5eb330005693300056903000567030, 0x516a3800496a3800456a38005ed530, 0x498a3800458a38005d6a3800596a38, 0x5a4a38005e2a38005d8a3800518a38, 0x5eca38005eaa38005e6a3800526a38, 0x49cb38005dab380051ab380049ab38, 0x5a4b38005e2b38005dcb380059cb38, 0x5ecb3800568b38005e6b3800526b38, 0x460c380051ec380049ec380045ec38, 0x5a4c38005e2c3800520c38004a0c38, 0x5eac3800568c38005e6c3800526c38, 0x51ed380049ed380045ed38005ecc38, 0x4a0d3800460d38005ded380059ed38, 0x5a4d38005e2d38005e0d3800520d38, 0x5ead3800568d38005e6d3800526d38, 0x51ee380049ee380045ee38005ecd38, 0x460e38005dee380059ee380055ee38, 0x5e2e3800520e38004e0e38004a0e38, 0x568e38005e6e3800526e38005a4e38, 0x5a4f38005e2f38005ece38005eae38, 0x5eaf3800568f38005e6f3800526f38, 0x527038005a5038005e3038005ecf38, 0x5ed038005eb03800569038005e7038, 0x456a40005ed538005eb33800569338, 0x458a40005d6a40004d6a4000496a40, 0x526a40005e2a40005d8a4000498a40, 0x51ab400049ab400045ab40005e6a40, 0x5e2b40004dcb400049cb400045cb40, 0x45ec4000568b40005e6b4000526b40, 0x460c40005dec400051ec400049ec40, 0x526c40005e2c4000520c40004a0c40, 0x49ed400045ed4000568c40005e6c40, 0x520d40004a0d4000460d40005ded40, 0x526d40005a4d40005e2d40005e0d40, 0x49ee400045ee4000568d40005e6d40, 0x460e400055ee400051ee40004dee40, 0x5e2e4000520e40004e0e40004a0e40, 0x568e40005e6e4000526e40005a4e40, 0x568f40005e6f4000526f40005e2f40, 0x569040005e704000527040005e3040, 0x456a48005ed540005eb34000569340, 0x518a4800458a4800596a4800516a48, 0x5aaa4800568a4800598a4800558a48, 0x45cb480059ab480051ab480045ab48, 0x568b480059cb480055cb480051cb48, 0x59ec480051ec480045ec48005aab48, 0x45ed48005aac4800568c4800460c48, 0x520d4800460d480059ed480051ed48, 0x5aad4800568d48005a4d48005a0d48, 0x460e480059ee480051ee480045ee48, 0x5a4f48005aae4800568e4800520e48, 0x5ab04800569048005aaf4800568f48, 0x5e2b50005ed548005eb34800569348, 0x5e6b5000566b5000526b50005a4b50, 0x5ecb50005eab50005aab5000568b50, 0x566c5000526c50005a4c50005e2c50, 0x5eac50005aac5000568c50005e6c50, 0x5ed550005eb35000569350005ecc50, 0x566d5800526d58005a4d58005e2d58, 0x5ecd58005aad5800568d58005e6d58, 0x566e5800526e58005a4e58005e2e58, 0x5eae58005aae5800568e58005e6e58, 0x5ed558005eb35800569358005ece58, 0x5e6f6000526f60005a4f60005e2f60, 0x5e3060005ecf60005aaf6000568f60, 0x5e70600056706000527060005a5060, 0x569360005ed060005ab06000569060, 0x5a4f68005e2f68005ed560005eb360, 0x568f68005e6f6800566f6800526f68, 0x5a5068005e3068005ecf68005aaf68, 0x569068005e70680056706800527068, 0x5eb36800569368005ed068005ab068, 0x526f70005a4f70005e2f70005ed568, 0x5aaf7000568f70005e6f7000566f70, 0x527070005a5070005e3070005ecf70, 0x5ab07000569070005e707000567070, 0x5ed570005eb37000569370005ed070, 0x569380005ed578005eb37800569378, 0x990620108906201005ed580005eb380, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010994620108946201, 0xac462010a44620109c462010b946201, 0xa988201099882010bd062010b446201, 0x9c4a2010bd082010b9882010b188201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd0c201, 0xb4c83010bc883010b5222010b4e2201, 0xa1ca301099ca3010bd083010b508301, 0xbc8a3010b9ca3010b1ca3010a9ca301, 0xb44e3010ac4e30109c4e3010bd0a301, 0xbd0e3010b50e3010b4ce3010bc8e301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010bd243010b522301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xac904010bd0c4010b50c4010bc8c401, 0xbd104010b5104010b4d04010bc90401, 0xb24e5010aa4e50109a4e5010bd24401, 0xb50e5010b4ce5010bc8e5010ba4e501, 0xac9250109c925010b4525010ac52501, 0xbd125010b5125010b4d25010bc92501, 0xb5225010b4e25010aca250109ca2501, 0xa25060109a5060108a506010bd24501, 0xac506010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010b450601, 0x9c926010b4526010ac5260109c52601, 0xb5126010b4d26010bc926010ac92601, 0xb4e26010aca260109ca26010bd12601, 0xa25070109a507010bd246010b522601, 0x9c507010ba507010b2507010aa50701, 0xac9070109c907010b4507010ac50701, 0xbd107010b5107010b4d07010bc90701, 0xb5127010b4d27010ac9270109c92701, 0xb4e27010aca270109ca27010bd12701, 0x9c928010b4528010bd247010b522701, 0xb5128010b4d28010bc928010ac92801, 0xaca28010a4a280109ca28010bd12801, 0x9ca29010bd248010b5228010b4e2801, 0xb5229010b4e29010aca29010a4a2901, 0x7a883110728831106a883110bd24901, 0x82c831107ac8311062c831108288311, 0x83c8311073483110730831106b08311, 0x828a31107a8a3110728a31106a8a311, 0x6b0a311082ca31107aca311062ca311, 0x7354311083ca3110734a3110730a311, 0x9b943110b3543110ab5431109b54311, 0x9bd4311083d43110b3943110ab94311, 0xac1431109c143110b3d43110abd4311, 0x9bd6311083d63110ab1631109b16311, 0x73583110ac1631109c163110abd6311, 0xab983110b3583110ab5831109b58311, 0x9c1e3110ab9a31109b9a3110b398311, 0x7a8c4110728c41106a8c4110b41e311, 0x82cc41107acc411062cc4110828c411, 0x83cc4110734c4110730c41106b0c411, 0x9b944110ab5441109b5441107354411, 0xabd441109bd4411083d44110ab94411, 0xab1641109b164110ac1441109c14411, 0x9c164110abd641109bd6411083d6411, 0xab5841109b58411073584110ac16411, 0x9c1e4110ab9a4110ab9841109b98411, 0x9b945110ab54511073545110ac1e411, 0xac145110abd4511083d45110ab94511, 0x83d65110ab1651109b1651108b16511, 0xac165110abd651109bd651108bd6511, 0xab9851109b985110ab5851107358511, 0x73546110ac1e5110ab9a51108b9a511, 0xa3946110b3546110ab5461109b54611, 0xb3d461109bd4611083d46110b394611, 0xb31661109b166110b41461109c14611, 0xb3d66110abd661109bd6611083d6611, 0x9b58611073586110b41661109c16611, 0xb39861109b986110b3586110ab58611, 0x73544190b41e61109c1e6110b39a611, 0xbbd4419083d44190bb944190bb54419, 0xbbd6419083d64190bb164190bc14419, 0xbb984190bb58419073584190bc16419, 0x728e51906a8e5190bc1e4190bb9a419, 0x7ace519062ce5190828e51907a8e519, 0x734e5190730e51906b0e519082ce519, 0xbb945190bb5451907354519083ce519, 0xbb165190bc145190bbd4519083d4519, 0x73585190bc165190bbd6519083d6519, 0xbc1e5190bb9a5190bb985190bb58519, 0x9b947190ab5471909b5471907354719, 0x9bd4719083d47190b3947190ab94719, 0x9b167190ac1471909c147190abd4719, 0xabd671909bd6719083d67190ab16719, 0x9b58719073587190ac1671909c16719, 0x9b9a7190ab9871909b987190ab58719, 0x6a906210ac1e71909c1e7190ab9a719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0x9b5462107354621083d062107350621, 0x83d46210bb9462109b946210bb54621, 0xbc1462109c146210bbd462109bd4621, 0x9bd6621083d66210bb1662109b16621, 0x9b586210bc1662109c166210bbd6621, 0x9b9a6210bb9862109b986210bb58621, 0xbc1e6210b41e62109c1e6210bb9a621, 0x9b948210ab5482109b5482107354821, 0x9bd4821083d48210bb948210ab94821, 0xbc148210ac1482109c148210abd4821, 0x83d68210bb168210ab1682109b16821, 0xac1682109c168210abd682109bd6821, 0xab5882109b58821073588210bc16821, 0xbb988210ab9882109b988210bb58821, 0x9c1e8210bb9a8210ab9a82109b9a821, 0x729272906a927290bc1e8210ac1e821, 0x7ad2729062d27290829272907a92729, 0x73527290731272906b12729082d2729, 0xb3547290ab5472907354729083d2729, 0xabd4729083d47290b3947290ab94729, 0xab167290b4147290ac147290b3d4729, 0xb3d67290abd6729083d67290b316729, 0xab58729073587290b4167290ac16729, 0xab9a7290b3987290ab987290b358729, 0x73549290b41e7290ac1e7290b39a729, 0xabd4929083d49290bb949290bb54929, 0xbb169290ab169290bc149290bbd4929, 0xbc1692909c169290bbd6929083d6929, 0xbb989290bb5892909b5892907358929, 0x729283106a928310bc1e9290bb9a929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0xb3948310b35483107354831083d2831, 0xb3168310b4148310b3d4831083d4831, 0x73588310b4168310b3d6831083d6831, 0xb39a8310b3988310a3988310b358831, 0xbb5493109b54931073549310b41e831, 0x9bd4931083d49310bb9493109b94931, 0x9b169310bc1493109c149310bbd4931, 0xbbd693109bd6931083d69310bb16931, 0xbb5893109b58931073589310bc16931, 0xbb9a93109b9a9310bb9893109b98931, 0x729283906a928390bc1e93109c1e931, 0x7ad2839062d28390829283907a92839, 0x73528390731283906b12839082d2839, 0xb3948390b35483907354839083d2839, 0xb4148390b3d48390a3d4839083d4839, 0xb3d68390abd6839083d68390b316839, 0xb3988390b358839073588390b416839, 0x9b54939073549390b41e8390b39a839, 0x83d49390ab9493909b949390ab54939, 0xac1493909c149390abd493909bd4939, 0x9bd6939083d69390ab1693909b16939, 0xab5893909b589390ac169390abd6939, 0xab5494109b549410735494109c1e939, 0x83d49410bb949410ab9494109b94941, 0xac1494109c149410abd494109bd4941, 0xbb169410ab1694109b169410bc14941, 0x9c169410abd694109bd6941083d6941, 0x9b58941073589410bc169410ac16941, 0xab9894109b989410bb589410ab58941, 0xac1e94109c1e94109b9a9410bb98941, 0x4a182000421820003a1820bc1e941, 0x6a182000621820005a18200052182, 0x639820005b982000539820004b982, 0x6c1820005c182000541820004c182, 0x4c2020006d1820006518200064982, 0x64a020006c2020005c20200054202, 0x4b282000432820006d20200065202, 0x6b282000632820005b28200053282, 0x4c28200063a820005ba820004ba82, 0x64a820006c2820005c28200054282, 0x5c3020004c3020006d28200065282, 0x6d3020006530200064b020006c302, 0x64b820005c382000543820004c382, 0x4b90a0004390a0006d40200065382, 0x4c10a0006390a0005b90a0005390a, 0x6490a0006c10a0005c10a0005410a, 0x4328a0003b28a0006d10a0006510a, 0x6328a0005b28a0005328a0004b28a, 0x5ba8a00053a8a0004ba8a0006b28a, 0x6c28a0005c28a0004c28a00063a8a, 0x4c30a0006d28a0006528a00064a8a, 0x6530a00064b0a0006c30a0005c30a, 0x5c38a0005438a0004c38a0006d30a, 0x3a1920006d40a0006538a00064b8a, 0x5a192000521920004a19200042192, 0x539920004b9920006a19200062192, 0x5c1920004c192000639920005b992, 0x6d19200065192000649920006c192, 0x6521200064a120006c2120004c212, 0x5c392000543920004c3920006d212, 0x4ba1a0006d4120006539200064b92, 0x4c21a00063a1a0005ba1a00053a1a, 0x64a1a0006c21a0005c21a0005421a, 0x5439a0004c39a0006d21a0006521a, 0x6d41a0006539a00064b9a0005c39a, 0x4c32a0006d422000653a2000543a2, 0x6532a00064b2a0006c32a0005c32a, 0x5c3aa000543aa0004c3aa0006d32a, 0x6d4320006d42a000653aa00064baa, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x59c000005940000058400000574, 0x5cc000005bc000005ac000005a4, 0x5ec000005e4000005dc000005d4, 0x62c0000061c00000604000005fc, 0x89c000008940000077400000664, 0x9b4000009ac000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa4400000a2c00000a1c00000a0c, 0xab400000a6c00000a5c00000a54, 0xbcc00000bc400000bb400000abc, 0xcfc00000ce400000cdc00000cd4, 0xefc00000ef400000dd400000d0c, 0x100c0000100400000ffc00000ff4, 0x10340000102c0000102400001014, 0x1064000010540000104c00001044, 0x10a40000108c000010840000107c, 0x11140000110c00001104000010b4, 0x11340000112c000011240000111c, 0x115c00001154000011440000113c, 0x1194000011840000116c00001164, 0x122c000012240000121c00001214, 0x12640000125c0000124c00001234, 0x13340000132c0000132400001274, 0x13540000134c000013440000133c, 0x13740000136c000013640000135c, 0x13a40000139c000013940000138c, 0x13d4000013c4000013bc000013b4, 0x13f4000013ec000013e4000013dc, 0x144c000014440000143c000013fc, 0x146c000014640000145c00001454, 0x14b4000014ac0000149c00001484, 0x1504000014e4000014cc000014c4, 0x1564000015540000154c0000150c, 0x158c0000157c000015740000156c, 0x15c4000015ac000015a400001594, 0x161c0000160c000015f4000015dc, 0x166c000016640000165c00001654, 0x16a40000169c0000168c00001674, 0x16b4]
private def c_0_0 : List Nat := [0x8d9084614280010a21342700109a138a484c0024f49f940db64f000f03c03e5f78ef3def7a702e07f33bf6f6efeffbc07cd001c0f813ebf980037a77dde8003b96f4de8003806ffe02faf80000f95e07bbfcb001e07ba7ca, 0x8500024f71f8510521349f14904e150489432886f426001c7e1441484d27a06c07e41c8791723852120534a19450446f0c388308463f248d4a4881c5593e0024f71f29c53e20c428270ce088dd9432886f8498520be43292, 0x867044cb82f90d0980049ee3f1021ec121bb286510496db04e1542882854219c1105e0b24348293f2821149f000310814699400038f94e881048a8433822a4a2384b09d22a4f8006da12452c1184031d1846a85e19015c81, 0xe3f03603c4087b0486eca1944125b6c2a8505420a0a58410691842f05721640c9ff9ce7e4bc280006be4ffce0005c8cbc5593e00250c338220bc25c8688e65e1400093dc7e03c268810f60949f1bb286510498550a20a150, 0x1bd0fa20b6d84d01ca7c358670451802f90d208cb86520417e1747695329a40c69180ca8614468a505c0848600127b8fc2790a1220ac2a1ba2921f7cf90a0020a43d29df3c004a194521642800e3e1246f41390a0021349e, 0xf9e0001504890525c0049e84f0a4244a1944db6364211852180071f80f034b940c83430d084218500024f71f84f01e1342890b0a4244a194437a20c8682829a08c1a1c11acd790392f0980049ee3f09e1448585212250ca2, 0x8d90886246c001c7e03c0d84c5ca4f42790b0a4244a1944db46f44187d0a05341429f0ba4321088e8cbe7c173ed11462c468d41948105f94d206548108a4ca8ccc3c87c000240c28d24087fc828d525e2902f18125a3f294, 0x4e840c1545490a0022ac8345d1b4002d05a31f2360004208b8b944787c0038fc0d80f27a1317287d1021ec121bb1b20a0a581906863a108db0980071f87d04a2049e87a37650ca209304db6c0781b098b915081812e23a10, 0x827214a71508812140071f1490aa03c0d2e42960642645d11e1f48588030e3e2188640b94cc318da9cc8045e8ce1902548190a0038fc0781b09a1f0a48450aa0997214b0311744784e31e3e2141830bc15a965290c636c96, 0xfa129e39b9e1811ca3d2cffa200236c33207f4000426e3f03603f20e43c8b91f24e4bf3b93727f9e00214c2a149218000a614b0a64280084dc7e06c072e50f9174478d908e42c128530a053428001c7e03c0d2e42945240c, 0xbf294004a494b299ceca4001c7e42c1af9f0a208c0d80e29209c25fa253c60c3f8f51f06043893ff38804718f40038fc868710dc174380010a38fc85823100a87d186d0dc15fd10010f6207cf85109b8fc0d80e65e4ffce, 0xe3e2921541390419081c40186402338e01bc12a464818d2b454bc7094a0021471f8250a6108a61870463d000e3f21a144858231ea0914f94b0dc17495928ca61b800e3f1ea0948583521a1441184f03603c9ff9c402524a7, 0x5290fe4b02afa60038f8a485429608c1a81b1b65284d8370821ffd018ff4c15c319025ddcf4458eeb421f800fa51b45341a823c7fe848f904401cf0dd1c61360942f9471a4522d084106cba014887f4c00454865f43e9000, 0x850296104118d91ee1342781a53c61c7cfa9f564102a05ca662b4318da845391008bd1580004809b28e228de3ed10fea8000c817e3484a8ce4007f4a9fa80038fc7a14908a1542814b08208c2684f100639508f884a17a96, 0x94a1221fc40186403e9c67946382528001864006f467fa600214433e3f0361346d20030c63fd08ef17800428e3f09e3647a14a29208c1b8270abe98c38ad1f3ea0e088719cfb10088b15426a999051580071f8f429215413, 0x3321902fc528ea8c508c5c8b80038fc0d80fc8390f22e47c905242a82629652c9e09120a50ca20c817c250de94d207e702b8350bd082308412940071f81b01f90721e45c8f92725e4c2921541314b0fb93c11f9d0694946d, 0x851c7e06c07e41c8791723e48a4a198c329f09e52c5c82f1700071f81b09a147d214d0cc61c6d20119c7014f8b91dc32103883f4e461998a45d21002d86320518c5c0007d8619008ce3838fc2718eb4620c45fa7f5645c82, 0x186402338e08bd107e9c508b90560a800851c7e06c07e41c8791723e48a4a198c384d1b4804671c117a20fd391928ca7c270911701502e94b0c63549c5a329a34c45369170004670948c60bc52333298000640bf23a52800, 0x8230de0afcf8f429209c22fa2304a7c7c18f0e24ffce2011c60a80085109b8fc2781b01f90721e45c8e2b7245250ce0ac4082431ca843ffa02923542a09038c1548982a00214456e3f03603f20e43c8b91f245250ce1346d, 0x86665e1bc4785d04e0882c87e12c7ec438de7d86e8e209d13243c19e5915a2e0002e66622a456000a48cbc478340b025c7f0c018a54c3f001c7e0ac1429d106118c218b1f21c00082bc7d4946c8470dc00428e3f03603c85, 0xe4dc9e1441582853e1999786f11ca742e8830461ac271843162e42982e0bc271749051be2306520417c6fca9902041954520200038fc1582853a208c518453e2142784d0e206c07e41c8791723e4bc9b93f28e53cab95c28, 0x4e484a29c4336504c0071f82b0521440729e53a1ac3382310a20c1332f0ba1bc478700420c17784d0a41643f0963f63f8ff8d314db7b2b9040400002f09d208814698a6db99548a84c00213438e3f03603f20e43c8b91f25, 0x21100a84118250cc1640732f0de2384b8fe18a17c3d826374714698dc6c9ce8c08831823c2128260020bc4309710400428e3f0560a01088054208c128660b20399786f11c25c7f0c50be1ec828d40bd958c08551f830460, 0x82454219c1132f0dc1644785e12e3f8628270f6150608c11e5090c48870b8ba0100000bc2748a87a0021471f82b050084402a10460940786665e1bc470960b21ec238264087ec6987edbe1548a05f04c004158310a38fc14, 0x8f2a66090006569ca29a128865d0d941818a3120cc2e3390480001081b03400715e2dc5e06800021c5603800e3e0400800080f03790721e45c8e144158280439243888104a1b15086704416010001c7e0ac1485101c08440, 0x1c43f64e1b6000cac52c1209612651c132050520a901884376350c553306223c6b36c6d80040793b1a0d786242511e3ba9982a00232c352032722fa2f82800229c8146304c0032b05e0b052c7f0c4182302728a640a09478, 0x11e23ca998500000832b9032a41782c14a3f4dac42832a663cc6b01412c050008ff2820540f4e485617c690146ca2180a0012a519c9d6df272278fd36067215c12000cac161b685f148a70621fe1821ac428a720654a33, 0x832a64db0008cb1803147f09612609ca373f17e4e01382400203b2b05e0b217c520c418230177825204d900a8508561b0c18850b8ce41986ea663746b1ba12e2700a00102e0c8c086e000ce197928670004438821264ec36, 0x2e83778f42f90e6607fc908a6a5c6e800e37c738ec3f0010378c42383c8561c0005251b211c360010340840705829798746ea925397f48eaa0bd95f18e930aba574b36d02a0780a4e50483047f096126099b48a06bcce46b, 0x14b0da2384b8fe18a1e8608c12a63cc381bb060712722ef0bc0542e18322a21b6f3651a4050008311fe078e21fe6ca17c41424388004538d2cac7148a1c400206c388feb3d0ac4383d03f8c8c418bc6a2142e8331be1f8fd, 0x1b83fa17438001d58239b600103408407e31c678d756eb3c6fadf5deb83f400010e8a2fe088dd8520be4a19a52d05c7100080f044cb82c015250ce02f81637400407058294db19786d11c25c3d0150a80500080e0b0db197, 0x8b714e40b6e8de85862c3214c00254b9d20440633c3287666628c2d2e71762da328b60020b9f6870e74dac408cf0b6171021c103e071758b80020bb9d36a40633c4f81e378bac0e880000084173ed14e409756dd03a50c67, 0x84e13817c820be194532968eccaa548dc90a65ccd73092b02397a9445d1762d9f889d119b72119030c8da0c08891086f19a001062050c28b6001951b685213817c820cb09c2fc1714c6685300095305c5304e9051720c40a, 0x8a70c4bb0ff81038800407e5dcbe31c64e609c87119783d0cc5217681038800407e5dcbe31f304e465e0f43c05b14e188ff1c40020681080fc60b943382265fa2f541c4377aac2935e3f417c6b9286686e80002101cdb429, 0xe67cc63d00002101e2f75eeab09faa47132f1c4004070205ca2a8fc2006ce5245f811d80304a8fa06dc2fc0b8e2003af75f8be00206810e302fc7e0fd8d63722f00080f026170dde5dcbc7173032f0ce1e27483c29016c1c, 0x1f920e2a8dc46527a508488940039741f84f2922d05f8fc002038101c5cbb97c27e6065e3d4308aa3f1cf4a4e69166392168491cc2fc4a001cba049794e90b60f4622a029218c1c05a5da184174248523f44a4230c00072f, 0xe751b39dc728471ee4839d0c92a24800083f09108c90000043974638c91f9390fc83d2145241a17f085092148fb15463a998652240040d021c622f0bf8bf11fb00dc90e002038101c502638f2ee5f12a13f3083f18ccbc7e, 0xe765cd17c2d88d284a821642212db70e08151da34c0801c038000101c512a43f2e8122fe36743847d10520dc8431424e04c8111a6229b293e000080dc18640235c9c00004203c87e5dcbf9847a84f17f9a760e6c3739bc47, 0xe611ea138fc88f0686e49eeafd639af37e73cef9e73de7dcfc714a10970a64b85f8edd00710000203724f0e309c8be080e200004203c091c512a28c87e5dcbe44c27e611ea480fc93f11e0d0dc90b27babc1eeb1cd79bf39, 0x1037af427949c623947e8b285a124730bf06c0040d80e0405fc6ce85c63a1f2fe89cc06e1979063f1cf4728120000845190f243970e217f1b3a1c23e892146e41b8a02902642188b1a64e1b28103880001080f21f9772f, 0x73c6ce5275eeab02213f540c465e0df348f45ca38c2a8410942fc2d8d31c93923385f23251a9409110e2784a3f1060fc0008d314e2540f830540fc42c8e40002682e9051280040842ab3c6245388703c15a9785f2311842d, 0x1c08ca39c0e8c72053a06183c388000101b9d5bacf5a1fa3811940e85f18c15a7483d1cc00407020373ab427eb3d6babf581fbcbf9847ae6bcdf9cf3b93c38c2422f82038c0036f6dd2860480002101c7140901d1ac7e100, 0x93eb3d0a8c488707a1700d85e3fe29b2b52f0ee4f8009131fe0c1789143fcd942f88284a4f8008a71a595b6f9152280040a81e5e24480090a18608c1c4647e000407020388fc0dceadd67ad0fc1fbcbf981978ab02471ca1, 0x80e02a1382c14a12e3fc3d0c50aa05c100c06723049f8f30db98746ea925249484e5fd23aaa998506638c7498a30afa574ce9dd3fa8752ea7131684182f06d64542800110e379f66de8be2644c00101e1ec0b821224ce47f, 0x21d5bacf5a1fb288074a11bd024711f88d32062641e90b0451940e85e0acfc00002101fab427eb3d6babf581fbcbf9847ae6bcdf9cf3b4e885a19c4632e5ce28c4c000e79ce9f883c9d219c118c10a11841c3f000206810, 0x853038178fe1bd15e4046814ca522600080f09db70e201c8ca19c118512161482f8a817c32ca973b1a640b2a531250cbc4b188a5e07c584e513000407e5dd0823c3e82211c00010eadd66514a1eb43f4fc4638c88c0fc000, 0x42039af367d7baac4eea86dccbc332e45e62d45a00038823c4c84f0ce08c2890b0a417c3d8a86685332a0be1954b4a98af12dcec0881cb3e299758311a00044b85c3062b80081b01c7100e89918f8c0dd87d0321984b, 0x87b208cd0a60be19628a968bb1d8b9a1188c6680004784e8b93a41e8c52164340c8b45e62344e430844bb47683817c30c828a60ba2d0001c47e02380e8991a1174638c89ce0f485819168bb44342884a12c791483fa0444c, 0x8f130cd36e8b48b91927483907825861819204bc82b89f0bc6f04700101ccd36e898388fc04784f0ce08c288520be4105f0cb17654b9d9031a5952989291d8cba118a3118b9c5a001130711f808f09e2d4338230a21482f, 0x101cd7997907130000e208e6691744ce8211c004071c411ccd23545d18d39a328c91f80741f09d0320f1af2ed10d0a21284b1e4520fe8111300022e3f08b8000101fbd822f9f80010ce089b609d0a21499a000388071f8, 0x73c18a1482f0cb252414546548d240a3400120634a988fc00017a993310663400080e11c7172ee5fcc227a738670462d48589e0020399786d11e2d0004e89ce31a7300101f9772fe6011c7141e90b030cbc4c907165cf44f, 0x80f09c160a58fe18a35c36e61d1baa49492521397f48eaa0bd95a99e31d2605c10e94670cc74c89b0afa774fea1d4ba9a2f8d51bd684182f06d629c6f0010be0702c90000203c0d89fc60238e21bb11cfc43e866a4ba2c0c, 0xe307e21f43308e37623a92819147a2c27ea9d57a3748e93d2ba674ee9fd43a8c68928caa29c7e4688d00040781a8d07144f1bb0338c04788e7e21f433525d1642c5001c385b6a338151807f4802eb0200546f46800206810, 0x92b250cc8e2001d0ba2a9208e0020381081a0387104789fc606e9f881914623c3e866a4ba2f46ea909e42f48eabd27a574ce9dd3fa87518d12501629685305d1a39e73a6ca54c1881417d688c48f00380001081b01c7144f, 0x80ee78071b13edd1798754e5fd578c45e3f10fa08c6090a5d2054801fe8d00040701c6c5cf4a93ec11e139b290d062054368d83fc63730e5e84208c609005d0630003ec17c7141888a1364146a5326c80046c530a4a4982a, 0x9203f22780095320e2a85f45c9ce2982e9051511aa34000039cf0c690715517273e5d07a430610c92160e1742ed1920d2354311a86300080ee78071b13ec31a35a3432f068db4858143fe401748c08b939c1e18c0000840d, 0xf9d0682380089fcbbab75e8da17a27800e5bc7c7e05e35f0302f00089f1e241c5545d07939c4f000040071f689f060d9a178672407e47800085e23a2e83c9cd0b8008d88410bc1e42e0000842718c038d8c8690a8d0d9c0c, 0x8c08c0a780081a0438c1f890921c6e0bf3671acd980081b01cfc71887d13c23c2718c038d89f682237642c188f111c712988fd0a6298628c127519c8400104423c273350a21482f90417c32ca98f000203f2ee8bd7823829, 0x8386cc0048552d0d817c94362000084901f853c0001080e6c46344f08f09cd9f2fe6065ca7a9286d06e43485365032548fc18c0020381089e11cd9f2fe6065c071b13ed06a23c858310290bc789203707194f1f928a50c80, 0x42113e4202c0152523782f85418024c9d0520020b9b390800206c0790b0db9872fe3084220c2836713c004339068ba0f27329e00397745eac0a6368290000386314f81818a0b9b3ebc1782f0005a121614c233630cd08214, 0xc0000080dc1c72847004b8101780001001c3182f02990e2ff97743e883724186082f0224e0290000405ff2e8d908fa1f4401c318308a48d30761104a8872714b21285e1800040781a178070c68180a64294f86dcc397f18, 0x83c0a40000e18c0a60d4470bc6da4294f0c10a01604b45c9d21e860001cba0fc1e4e89d00002983511cdb48501c3182f14f84f106044298b613817c820bf2a5ce8fe0c08ba1a97781f14c6119b84d0ec3000083c9ccbbc35, 0xc20000800e18c37071ca11c11ce044530c30f4000108671547e0dc8cdcd21100080e0a4070c636c17a428dde5f07b9827332f0ccdb0000207e06e8dc0c0000070c605306a239b690a178300628521942748205f0cd17273, 0x90d0f430c178110710a0fe73ce74320ff9231e61899b52f12a2286100101c14c538b26bd1a0fe82d0f0168fe00101c14f2fe6065e3d4224e707a1ec8684e6d8070c60c229229c5983b058159af4683fa17a3288685109425, 0x81018a1297284117baaf5432f29213c2a0bee7a29c7259ea5e16c4392d230152308770bca802b81e3fc004070c20a797f3032f1ea26483e68e7a0d8fe0000a43072e0c21840040784e6d81480e18dcbf981978f508939c1e, 0xe8bd7a2600e001034084070c20a4070c684e3fb8c0dd2e42fe2f4718d7293aac2a73c403aa05f81065c3142084a3fcbba7242b0be0c46909413519c439051aa4601601c00203c0d0200a47f0dd8e3c605f8618d603863100, 0x8463f80004a906184630000200a603997e61d5397f551bb1783080005301c2380e0206be5275594fd502f9b773f02e0d903e683763d04a0000a61384700101c0872ee85d5baf04787c0a4148008db0cc7e0290000a43080e, 0xa51741e4e640c0000e08e04014ca48bf29fb005f8524006e10386704614100000038238292012925385f90c8b93a103000038238290212925385f90dd57aa0c688f1687f0bf1ff0cc800000528420f2731fe00014c6c, 0x1c02fcb94220c30682f4850972020f4292ea0be0c40a4265405343a0960008001001c0a4238dceafd605f8e394238204c9e8bc40d39c7346521a42c318a714a31c1c834540321791481864bc2c84b258fb99988b0c062172, 0x90d1f82682d0bf20a3529905a000080bf8d91ec16a9918f0c90c2118ba0b400029020038238bf8d908e4347e09b2163e47d52c30e3fc8d85edb41541342485245c2005a0b40010080e04014c5ee5fcc23d0dc1c7d5e50f58, 0xbc00025c0c09a000081001f812e4182d0960000804701c0a46344790e2fe3647b8472181686409b20a2a48f090a5a51c678431f024a1183b18a30a7205a0001484790c0a8172998d412026c8809a0000802908e2fe36423, 0x8ce0b20b9998a10b86f40e46118080c0f8145d41680002101c148c688fd5cfc758e5e2ff9840c52521619c1e4e62fc0002990c3740002983c3700000e0c031e31a3242919c638002f28611ac4618e000258dd18600025c11, 0x82102d392316572261ac128fc4047180005212c070c6819216238fe1ff0ce2d02f3632524ac67059210ccc5085cdb46f47e9000b4bab9f8311dd688e30010360382901c31816c0c90b16b9872f3f1c621f44705e6c64a495, 0xea50d3a995000012c148c6819216238fe1ff0ce2d0e381e3f017c948a90c9951028a63f00002909631a0648588e3f87fc33853040050fc00101c1480e09631a0648588e3f87fc338b5cc3978bf1c70a61502c0151fe29494, 0x80e038238290c303242c2905e17e4145409013a4f4a388f168d9c84e6119e10c77365cbdb6a105a30ba370de42303a328140280000802980e4002384b18d11e064851fc2fc7fc338b438e0f746e91d27a574ce9dd3fa8751, 0xe9c85400010e948500010080fd2508000021d20db800053d18db000053168d90000970ccd7800053214cb8000960a46340c90b11c7f0ff867168a80e35332519504805914d08c2905b151cf972000038162960291d024000, 0x5231a0648588e3f87fc338b438c178659280b59545305a0007e17218d11c269971fc2fc7f9af36438c6e1b636e8410a74c42bd3d0c22e2a11a918a2f52d1364a4684660000747746200023f5145c00203900ea086000029, 0x5212ca794f0000a6149760009cc6e0dd46865c268c70c21293a2322eca594cc085a30963c8638a60b94ab298d2dbc2648b09800060a945a2b440004b878b440000e8cea640000e8fea58000298389d00023305a8d00004b, 0x4039cc2200101f9bc200004039ac1d00011c1541b00003a4dc1a00003a294160008c90929982400014c078f50380004b82ce780002983ae7400407e60dbc00029e5edb4001761ba40ca785e52ab44000290970a14a800, 0x1480006e9974680582600009a0586302b0001342f04a0c230c63a7309840d68b6d8c4291b7b9d73d0960741282d18c1597946b14e18c460c84046221190506a48c7b836059b741d88b080fbc2289109f9e81600011f9e427, 0xfe4803800ec3e4fdb00700e0020d78af67ed60d000f1becbda41a00013015f81e01f2fbc779ef7bd1ffef6f98371398e335ea553a2728c91952e17611c26d3339e82400014d1573c0002388e11c003b967a3ee003c0ed8, 0x860003c0f00f97de3bcf7bde8fff7b7cc7e4fc389bdce250b3b342d7c9daf863f885e003b3769ecf0b40042c85b0b00041becb0b40042c8580020df62858003b0c1b83600003ebbf8306c00007ec201c006bbf17e3a0d790, 0x81f028da4458806c6264808105d62000009715e260000526c4d88000c240c2f1012050ee22c4a3691320b43a2e916e20c3b00040c2f29514c6662dc0889800025c3589400025c2e88a0002599a8860002581487a00025c78, 0x8971123f0e1362000819af0c31142f2952ed0c22182f905100d8a99882299b74168fd1a4bac4b18903cd8800206178d7a952ed0c22182f905100309b189912e4040859e5d634c536dcca94b1b100040c2f02f52a18621c3b, 0x830a594cb2a8b714e4021389e00025c2b898000b9a1188d110001972066bcd8c441c47da0c0e20006c48185e35ea54bb4441c4388000471c43880002909713e22000206178d7a952ed0c22182f90510030c45363062050c4, 0x6e0dc001972066be182952ed10c17c828810f610c996dd0840000e931084000100120240041b560ac00036d6de6bc2f1971b86ca11a954e90850985e0000a610c210000a611c23001c438770f80315c003ed7d9c0a2a800, 0x8948462348929d020f585e8aa291582b8a5739c1d1a7c1e21c2ae248b20000b1972066bd4ac3d1c45da2182f9041963b45d4e8371394644221862244c0bd12a234892f106004c7073b0841d4590740001b839de716400047, 0x202ec5d8000204007c0f8001185b7c61000db630800d7fa59d1c5f001d9bb445eed517800708ed71780004c057e07807cbef0371399af1c6a561e8e22ed10c17c820cb1d93a2728cbf30474644b8e7904779ef7bd0d8f06, 0x1b838d399af52a9d1394648871961e8e22ec0be410658ec8462317883084c5344a91253a184408d9186bb32204fb066e09f8dc0002382704e0020db2264400235c8e6551b00000e91b1ac000f817719a3400001d8a633000, 0x9041963b45d4e8371394644221862244c0bd12a234892f106004c7073a11822f1408c00023843086000803827040020398f31e001b6b6f02c65c8185e35ea561ec302ed10c17c828811b0710658eca2d454578e20002602b, 0x8303123843088113db1b6e426e742f4617b8f04524688dd1c58d98f8cdc4dc105b7254cb3a04612c209a14feb051ca340008371ca3900080e74e3900008e2584b00002d0842184608c0000b1972066bd4ac3d1c45da2182f, 0x401c2b8500106cd746e00101c801ae35c0001584cd7ba53c0f00f97de3bcf7bde8fff7b7cc859179f270b7c317dea8dc4e638cd7a954e89ca324438cb0f47117605f20832c7642311a44c4a2986c4a7408825c18f5978, 0x126c89cf4d44c89188d47ca931f52300002c65c819af52b0f6181768860be414408d8b9c0d6d78fa0002381a0340025dcd29605663e0001a033f79c7b0011dc2e5329b82ee3d0008371ce3b8000204007dc7300106dc2b85, 0xda0f075d3d51b89cc719af52a9d1394648871961e8e22ec0be410658ec8462348989453030c44898538bc41842629a1d1341891c21844089ed8db74084b8e744705e843185ee0a48d11b9c285c72b1eb3a09f0751ef89ec1, 0x76db586e0e34e66be182952ed10c17c828809d1394648cb0f4710658ec8462317889ed8c52457e1116523395793b062c800836f41ca8000980af5ee94f03c03e5f78ef3def7a3ffdedf321645e7c9c2df0c5f76d04b833bf, 0x2bd0047a8fa00025d598f4000080af15e003696d3da8f1a34000825c1bc0f00f97de3bcf7bde8fff7b7ccd7af05dfed776d165ee711d810b1f245e8b20001584c825c1bc0f00f97de3bcf7bde9af5dfbffdedf31e0ed7, 0x8f72f10fa20d692100002b098371398e335ea553a27289519221c6587a388bb02f9041963b21188d224a717883084c5343a1891c030c4489817a10ec1793ade3ec7ec1e0ea3da1f97920c000842529465e47e00011c42084, 0x11c17a094551487df88ec076ceee34483740f074c3c990921e3ec7ec1f220006b6de7ad1ec4870000ac260dc4e638cd7a954e89ca3246587a388bb44305f20832c7642311a44c4a2f106062470861102278618891321083a, 0x1891c030c4489817a10c7d8fd83c1d47b43f2f2450000561306e27335e18471c4352a9d1394658c90f47117605f20832c76889133c0f00f97de3bcf7bde8fff7b7cc8948462348929c5e20c21314d0e89a43088113db1a5c, 0x8c91961e8e22ed10c17c820cb1d908c46913128bc4181891c21844089e1862244c8420ea3db48979ae12a1609fd2300002b098371398e335ea553a27289519221c6587a388bb02f9041963b21188d224a717883084c5343a, 0xd30f26456f39192423d254c1fae10115eb6f240001784a8582dba54000290fb8af91f6024800091b1c8de10991d23c0004ba7323800010212424004073786f00041b251234000102504a00002b098371398e335ea553a272, 0xdedf306e27335e38d4ac3d1c45da2182f9041963b2744e5194474644b8e79044597f504b833f8e28f92443dc8ae1862244c8948462348929c5e20c21314d0e89a1b18107ae1844089ed8db705e8aa290fbbc1d8cedb6aba0, 0x7f1c51f24887b915e486c1da320de4bbf76d22b79c8c4051e8768d0be669c68000ee5b60fb9091a04af3a5b71ec6f29a0d0000040800ed1da000264462f10612a60fd70808af5b74040001584cf03c03e5f78ef3def7a3ff, 0xac26781e01f2fbc0dc4e66bc71a9587a388bb44305f20832c764e89ca32f79ef7bd1ffef6f9823a3225c73c82030c4489912908c46912538bc41842629a1d1341891c0d8c12e0d020f5c3088113db1b6e8aa2922cbfa, 0xd16709d9334b432280036e766cd6d0e5e33b16400407200674ce800f03c03e5f78ef3def7a3ffdedf30fbec1d30f05d06c6daaed92a000f03c03e5f78ef3def7a3ffdedf31ee7667c9c2dfd6c1d303d901000d2fb01d40f6, 0x35f0c14aa744e4e76178d00b119232c3d1c45da2182f9041963b21188d2262517883031238781e01f2fbc779ef7bd0d894e8107ae2044f6c6db9ffef6f99154fba024a8feb5ee948bcf05dfbe4d91c2ddb3e1da117df4459, 0x570b0ebb0f8920e142e62434f656739bc0eb60e48a9ac3b2400041b35d1cc749a09612440010080e680d0000200040748e900011c3a87500003b2cc9000106d46a8d00106c5f48c0000405f0be0000ac26412e0c37071a73, 0x5f20832c76423118bc41842629bc0f00f97de3bcf7bde86c62548929d020f5b9d7ffbdbe608e0c217a186bd8bcf05dfbe4daeedb686d648d2412300085917bc0f00f97de3bcf7bde8fff7b7cc8abaf5e08a43ef23146ab0, 0xd39265da6a7c7044819a1a96b1640002b2eda5a4c3e6d4e1c487cc19320034b3e692d6872f19d930000190ca98325800403805b26480000561305242c914f26308dc4e66bd8dc12e0d0bc71a954e89ca324438cb0f471176, 0x42311a44c181891c0d894e8107ae1844089edba3625c11d0862a9f7d81241ee459d512664c3a5225a735fc9b7cc8691f4c1c700622c80008e0600c00009753e4d800384ec99a5a19320002602b89edb8a717605f0856dc59, 0x170afe3ec7ea9949b22283158070c1cd0b2a48ce3cae90600008123246002039833060002381c038000080ac1580002602be0de07807cbef1de7bdef477fbdbe63f8e28f90d7861886a561e8e22ec0be410658ed11226134, 0xf03c03e5f78ef3def7a3f8148f246e0e34e66be182954e89c9ce8580c310e32c6487a388bb02f9041963b444899bdbe644a42311a4494e2f1061098a68744d22046c4b82382f4618abb45df8768b2eda346c6907ade42208, 0x1c41963b21188c5e227b630490b24509548cfea41878782fe38a096dedf31f24898950606247036253a041eb6dc84c2f1f77b83db64e97911aa1db2c357f26634526158a6a6851e1f01464248800003b0c4840000ac26706, 0x42629a1d781e01f2fbc779ef7bd22044f6c7185ffef6f990b24509548cfe9fc7147c920de0c88d8cedb684591a00002602b825c1a178d0f03c03e5f78ef3def7a3ff1b838d399af860a54bb44305f20a202744e519232c3d, 0x9050f80040787d0480040de3091800781e01f2fbc779ef7bd1ffef6f9904b8342f1a115f88bdc1a00002602b825c186e0e34e66be182954e89c9cec2f1a01601244a8c910e32c3d1c45d817c820cb1d908c46912538bc418, 0x1c65ca23a33469065cf9768a61894c41814a000258290c41880040702002a1446f058294ce44786dd524a492eaa0bd9599885504228c4d093224bc4533686d64ec1482a18a290620007e12341235e30c26c4352a5d817865, 0x14c8d20a80080e01ce99cfb4674c0004c05638ca80fc4688ccd925c2ed7cc1639092914d95c1400101c801a33460020395c2b8001e0bbfda26700002b14a30e109724688ce26c9a8326c0cc000186134cb9f848d048d7c3e, 0x1487de419bc91161453c8a000040538a700012e9ac88001656308af90600025d3f8c20002602b14a7e236c158140b19543e89f04e2c800056130529f88da5da1ea3409c0be54c828770f80004c05702a0c4169000b061176, 0x89d22619482f03c03e5f78ef3def7a3ffdedf32450f43c838861c551487dcd19bcc496154fc9800013015f81e01f2fbc779ef7bd1ffef6f983422c8a53f11b416176468138d89f66550f6549b4902dba271e41c430d23455, 0x8a65de2514e09d205b744e9130cbc0f00f97de3bcf7bde8fff7b7cc3c9208710c38aa290fbc8a1e9262caa9fb0b850cec8a000130158d014a7e23682c2ec0be2ca343627da04246824caa1eca936914cbbc4a29c13a40b6e]
private def c_0_1 : List Nat := [0x3627da04246824caa1eca936914cbbc4a29c13a40b6e89d226190e28ed20a2e8c3f03c03e5f78ef3def7a3ffdedf322a9f791523d0247abe63d24c0000980ac680a53f11b41617605f1651a1b13ed021234126550f6549b4, 0xc2327c0002b14a7e236a468243894ac7687b2700002b148f24680a53f11b523412f03c03e5f78ef3def7a3ffdedf322a9f72b868cde414842d95b1b5d52c74e4c3339340002602b14868c6815c14a7e23682c2ec0be2ca34, 0x1c508568c43860d95b1c9c6ba0be4144052d13d951f68a7138bc1e486527e454a5741298001f848d04861ca1b2b20c57918945290abca500101cab95700012e9d4a400012eaa4a2000918ae1ffb2b284003e47b8aed5c2b5, 0x106d2751500101c801ab35600254370bca8fcfdc849b8000803706e00000761f95000014c2a8540006344794e0002602bf03c03e5f78ef3def7a3ffdedf31ee42ceccf93603b68d0291e48d014a7e236a46825154fb9b1, 0x76d1a052202792340529f88da91a090c38aa7dc719502e43f11a23394e6c92e1768550654c2c75a0ab01617392714d4cc1692914626b90092c11760138e12746244a2e899e6e1ab704e4ac85f3b9055e8aa4c61ec46eb4dc, 0xa725d22449f51d4e9c937d9502b0fed3f94c00025d57a7e002e462261ee15c1635a7400144aabb90e49beca8a720020da0da6a0002602bf03c03e5f78ef3def7a3ffdedf31ee711859d99f270b7f0fe87b6a8815063866c0, 0xeccf9385bfa7f0673866c076d1a1010d014a7e236a4682430c5249a94c38ca81721f88d119ca736503d2e176832b1c160622e6a5a0b4949250626e45189ad891435e656c11686d1026d624ec70c2314c6248ca6aac1c844a, 0x362680d0e18000684d16d634200007654b6e00062c188ea7d860408aa853aac80009710aaa0000970aea7800857c7a15800883020610c20014eb8d53a0010378cd3a0000ac26781e01f2fbc779ef7bd1ffef6f98f7388c2c, 0x87a30a4143b3d713db748165505a4a17487ec6d73c4aa9e310a743aab24e2234703c3264e856b209590bd4883a00020397a2f4000081042080002640a1f048ca3db78c3860e84f73a00000b19720710cd7a952ec0be41430, 0x3795ae441043a0000238921240002387d0fa0001584cf03c03e5f78ef3def7a3ffdedf31ee711859d99f270b7f0fe87b6a8d80ed852202792eee43c0a831c32340d014a7e236a46a7504861c553ee6c568c43860a541787c, 0x859d99f26c076c291013c977721e05418e16fe3864681a0294fc46d48d4ea090c38aa7dc7b4dc362b4621c3052a7401788e87a3083e82612520a1d9eb89edba40b2a82d250ba43f5cf12aa794e8755649c4463c32ce7d13c, 0x8960289c0c587f10c61446a9e7acf0cb39f44f08e472ad65fd3ccdca7a0000b1972066bc308e287764e464dc00012e9ec3b00101cbf97f00012c1480a014000238881100001584cf03c03e5f78ef3def7a3ffdedf31ee711, 0x362a54ba0c2c3e0002602bf03c00447cbef024bbcf7bde8fff7b7cc7b9c46162021a0294fc46d04dd99f26c076c291e4bbb90e1f785bf87f5b4605418e191a12353a82430e3044a202310a744f90104d95b2a5310ea4a4a7, 0x52c540b90fc4688ce539b24609721539092927651d11026878ffa3b4a383e81289c5379754050ca800195ae0769737148000980ae050a53f11b627e1f82d201950df90387c0004c056294fc46d89f02a0c24682504d4c4a7, 0x14ce6ec8c9ba003c0f00f97de09713a97d9640002b098743c0f00f97de3bcf7bde8fff7b7cc7b9c46167667c9b01db0a4404f25ddc871a0294fc46d82b02b85bf87f5a5d234128aa7dc3e8921114f70fa724cf0f816295, 0x925ce29b0493b14251c4c72040409c4a8e099cba448a739781d88ca67375582b825c48f0647a43e04c00047118230000470760ec0002b187064b9c4c14a7e236a468245d8050a4cb337440d113fe9469865e00011c40881, 0x9260002602b52d953c0f00f97de3bcf7bde8fff7b7cc7b9c46167667c9c2dfc3fa3a1b47603b6148809e4bbb90e340529f88db05605418e1891a090c38aa38ca81721f88d119ca7364970bb42a832a6163ad092924c0509a, 0x836d133a000836bc178000056294fc46d05f0ea1ec7648d04a2ec7d92633876923cbc32c760acbf79780001019632c0002b14a7e23682f92830d234d0ad614cc0a79b1d874d1e5e000040670ce0007e1234121871ea3095c, 0x792eee438d014a7e236c1581506234246a7504861c550266c4714215a310d4ab651840be4143d87c7acba4948bb1b23b44a87ec6ca754f8751109c0c58b1118f0e5e40888d2ca56b0378d61abf50cbc180611c859d009800, 0x81e6c47136e2ea6d23b469882044088000980acbb43e4686c5b71f68d230b2a000056294fc46d48d0494a80a0c48d2059d000013015e54f03c03e5f78ef3def7a3ffdedf31ee711859d99f270b7f0fe8e86d1d80ed852202, 0xc239d00997569f90ad927f395638561fda7e7280041b1b25d4000101b23640041b45604c0004c057e07807cbef1de7bdef47ffbdbe63dce230b3b33e4e16fe9fc19c1a0294fc46d48d0494b416026740bb43dca88d254c5d, 0x62ef71f26c076ceecce4871487287b48a408aed5c2b55078473a01369f90ad92f15dc6a6f1e344c03d2a61ca001e07807cbef1de7bdef47ffbdbe63dc7c9b01db3bb33921e340d03f091a090c38aa29368ca5576ae15aa83, 0xcbc000521f737874cea184ce9912f180080e73ce78000980ac680a53f11b41617605f1651a1b13ed021234126550f6549b48a65de2514e09d205b744e9130cbc0f00f97de3bcf7bde8fff7b7cc3c8506360e28ed20a10c5d, 0x864728e79bc9301c5999d3bc7691a7c4c5bc4d31b65e5060440004c0567dc681f814b1b41617646922999f81e01f2fbc779ef7bd1ffef6f99164271b13eccaa1eca9369205b744e3c8388470c348d154524833795e2550a7, 0x57e07807cbef1de7bdef47ffbdbe63dce230b3b33e4d80ed852202792eef85bfa7f067243e971a0294fc46d48d048619f70220b1953178b25da1ea3409c0be549b11c5085b29b43ed1da29c6c903020bbb6e895138a7489, 0x7f0feb604a6022f176899ce18eda342021a0294fc46d48d04af18e258e38ca81721f88d119a5c4cc8bcbb42a833844160629194d54b49492506024b2b608c556849d8a6e42e43926fb2a0561fda7f9e80002986d78c0004c, 0x65466e0b458017b4800176186134cb9b101802e07c2618402c0040701602c0040701c0313945290029a2d80c0010b3b30d03f0290fb9ca9146f0e9b33d760001584cf03c03e5f78ef3def7a3ffdedf31ee711859d99f270b, 0x52db4db76bb000130158d014a7e1234128daa561ec5d5a20be21c82861103c0f00f97de3bcf7bde8fff7b7cc11c6c6167667c8f729d0c39031a59549487ec6ea7e46888a36196d2814308629eb88d844f0abf9cfb4c00432, 0x3394e8618a465505a4a43fa9f110f09ea865b4ad900b8e473e9ece8d7600015ca6023e07807cbef1de7bdef47ffbdbe63dce230b3b33e4e16fe1fd2021a07e12341214b9ea53ad188626e4e6bb93f9e8000d0938291e4ebb, 0x8d07ddd00d014a30d230a4576ae15ad9bb10a854d29f94f876c9e18b360002602b1a07e123412887e07807cbef1de7bdef47ffbdbe649c5771195abdce230b3b32b814b1b54ac3d8bab44179b17c9b025301178bc2dfd3f8, 0x3f11b417a4682510e41430881273c0f00f97de3bcf7bde8fff7b7cc7b9c4616766cf410da78a4ce9299f270b7f0fe9013c93efaee40b6e52c728d1c7239e6f24c59b930003c0f00f97de3bcf7bde8fff7b7cc7b8f93603b6, 0x5e91a094439050c220295363e07807cbef1de7bdef47ffbdbe63dce230b3b367a086d3cbaca67c9c2dfc3fad2e291013c93eecaa2c8a639522a409f68e473cde3330e2dba0444eb492b4f20a9af07280004c05634052ad1, 0x8d0291013c914b1b52353a82430e2aca7362b4621c3052b2701788e13720a2043d8bb260e529682d251b741387f1a6a7c44865b4805c0a8954f4610c52707ae231e194b2ce391cf2792d09e0000980ae4c0d014ab44fc46d, 0xc45cd4b41692924a0c451092cad823155a127638453c84311c801c8954e6e46722e86a8d1c489cc9fc9e0000980afc0f00f97de3bcf7bde8fff7b7cc7b9c4616766cf410c681f82eaf93604a6022f1785bfa7f0673863b6, 0xac26781e01f2fbc779ef7bd1ffef6f98f7388c2ceccf9385bf87f5b025301178bb45db0a4404f25dd99c90fc30680a53f11b5234121871573d67469e4f2f18e258e38ca81721f88d119c0f4b8999179768550641609a, 0x824fe25313ce18670088406ca35a43bc51c6540b90fc4688ce539b2da29713322f2ed0aa0cac70580284d06252d252494dd83012595b0462a23040ad093b1c229d117207fcae539b91398d50110000406b0d600011c20040, 0x859d99f23dc33115452229080d31ac3401ad90b394dd5e2bb9c2b821197249e13c00091a9ad15a674444093c0000ac26781e01f2fbc779ef7bd1ffef6f98f7388c2ceccf93603bb76dc2dfd0a4404f246819814a7e236a46, 0x30143571ca0000ac529f88da0b14b246f03c03e5f7814811046081c23445582c32b939822000056133c0f00f97de3bcf7bde8fff7b233f9838c680a53f11b4d92342ec0b24a32b8a6e424930413491a0900a2a03f12e172, 0x83113228849656c118aad093b1c2298c472112ae41743551209e0443942226e92e27553022000057e07807cbef1de7bdef47ffbdbe63042ec268680a53f11b5234120150a9ee6978aa290fbe599ba1f688a3bc5340ae55e5, 0x2786d40017836a66e2993c0000ac260a4793e07807cbef1de7bdef47ffbdbe63dc859d99f26c076cf175b8d0330294fc46d48d048618e32a05c87e23446729cd940f4b8999179768550656382c0142683117352d05a4a492, 0x91597838c98000340cc1f848d04bc0f00f97de3bcf7bde8fff7b4551491f65f49344e820670edbff260000982812cce500008e2604c0000980ac529f848d04a36a9587b1756882f88720a4e1b1a7430e2254f87f2524ac59, 0x85c30470000e0dc14f54a6000130158d014a7e236ad105e91a0944388c6d61929587b1764143088026fc0f00f97de3bcf7bde8fff7b7cc11d270d8d3a187132a79342810fe4a4956551645329490278e383563946aa4c204, 0xeccf93603b6d6e660619f6da51060445390238006296894c5c60c706ad12d41c9fce8d77215b230912c0002b1c5e07807cbef1de7bdef47ffbdbe63b68d0291e48d03f1154fbc8a94acccde49ab3b12c0036e1c1204da44b, 0xef1de7bdef47ffbdbe63b6d6f1a0680c38aa29252ca19ce68cc220850d71e4d0000980afc0f001a07e12341288711be5f78ef3def7a3ffdedf30f08a58dab44179b5864a561ec5d9050c22046c938d94711b1148f25ee42c, 0xd80ed9e2eb7deba5ccc44636b0ca4c4a63c312e0544f270d8e598f723d26a4fcdd69f12c00781e01f2fbc779ef7bd1ffef6f98f71f26c076d1a0681f848d048618a457127f3a0132eb6ca9fc722ae7f6c9cdd001e07807cb, 0x9051021ec5d8968455dac5864302acc4c8147db691e3883022738e03d5138088000980ac680a53f091a0946d52b0f62ead105f10e414308811b38309bf03c03e5f78ef3def7a3ffdedf304749c6ca388523c97b90b3b33e4, 0x88c846190c0ab3132051f6da51060444e1c0808000118ae291cabc94a81100004c056340529f88da91a090c3f03c03e5f78ef3def7a3ffdedf31ee711859d99013e4e16fe808f06dea110d88e25a310e182959380bc4709b, 0x8bb10e411b1655b4a4a40a2712ce418f734660ee3c9a001e07807cbef0aed62ce793000015a0214a7e236ad105e91a9d0c33c87862cd4f9290fe258000980ac529f848d04a36a9587b1756882f88720a18440938388d88c3, 0x9ce8214349a8a72040636e8b0a594c999915021998b99663d253624b2a68e4d00005666123781e00290fbaae53f81838ce933a546fbd02447298004072a25440002b09830c714a114a7e236ad105e808dac3248d0494ac3d, 0xf99154521f72b868e391cf3797cc7a49391a48c84d3794c0002602bf03c03e5f78ef3def7a3ffdedf306849c14ab444709b404784f54983f0d94523c97eb1b4179b586491a0929587b17621c82861102360e236230e2a9f7, 0x6cafd4d8c2c1873a6443330e20674be3ba86fdd8d8263f3af26ec9492b819db2370cc665056c99750208d91b00011c33066001a4fb34dd0000ac680a53f11b56882f4046d61924682510e41781e01f2fbc779ef7bd1ffef6, 0x3c2291e488e8aa7de499092365464dcb5a860648d8000980ac521f7f03c03e5f78ef3def7a3ffded154680118aef25017cc3c3270529f848d04a36a9587b1764d20492642491ad1136238f54b305f10e414308811b141c98, 0x8ec39908ead88c3a0bc48983053909c3a14d070000a53f11b52341233a546f2dbf5bc5ef4e539000130158d0938294fc2468251b54ac3d8bbe07800118af269022d105f10e414308811b141a02f97de3bcf7bde8fff7b7cc, 0x408002901d07030c0c8500521499a05f20832c5d8f0390746ad1cd10a174351800320790284d14d9547f8a48c0ba470882b3c81000020402038290c30321401485266817c820cb1763c0e4e5f07a0e7304e50da1ac64, 0x14c050000102000a606c1ce31c678d0618190a21499a05f208328148f03923b1028a30ae1fc9492a2999519981116cda0e08a7138bc1778650d4740e6d5a050000290c30321401485266817c820cb174814324225ce23102, 0x9040a81743986314c728e7d56050000102000a40701490b032088c70c09cc3084a90c39231c644651fe33a1284b1e431c536520ba1e454864398746ad0c600081c330280500040d052186064288520be0e718028a48d9c94, 0xf984e2054381c46c4fb4081c0a5a408f402315e161f76661c40cea0d2eecdfbbe9266ff62f7147f0c937ad676ac0531582a00012c0a0140000408002908e3900a48690b0320884a0c218139c6218e18cbca3588c8463b05f, 0x36b0c92341288720bc0f00f97de3bcf7bde8fff7b7cc1e9154521f709e05028df3d2f4551d9337fa0b82780009754c170000980ac681f848d04852c6d52ab4417c439050c2200c34046d619781e01f2fbc779ef7bd1ffef6, 0x7ffbdbe6138815b4a0780c8b02384d9e13d5260595541870e0fb4081831c0fbc554083d0710e052d4e67482a62ed94523c9bcb91d1da191ef7cf15b821a6183459107655843180001d98430000056340529f88dab4417a02, 0x2364e0590f481f02aaa00c3edb4a1c45881038060a968e14e67482a09e18c0c69cd5cb74060000980adfaf81e003424e0a53f11b52341252b0f56882f88720a184408d80462bc9a50646cd8c5d4046d6197cbef1de7bdef4, 0x506812a649344e820670af1db7fc150000980ac08c57148f25fa8d014ab444d9f88da0bd011b586491a0929587b17621c8286110236781e01f2fbc779ef7bd1ffef6f9823a4e0e236230e2a9f73c27aa4c49a506812534fa, 0x92aca98bc5914ca50ccc53902792381776dc72a251aa1c20aa41c8a39e6f253333b4888dd9adeaf15845380c000130158d014a7e1234128daa561ec5d5a20be21c828611023649c331e07807cbef1de7bdef47ffbda2a8a4, 0x15e3b55358ec3b86027800836da4150000980ac680a53f11b56882f4046d619246824a561ec5d88720a18440f03c03e5f78ef3def7a3ffdedf304749c1c46c408c573314e861c551487dde4b65019132a78c02685021fc94, 0x8a7205b744f3ec5de2744a2f031e190c700091a9d4439046bc30c3082d2521fd4f8890c86380b894394000ea1d9b586380009755831800057e07807cbef1de7bdef47ffbdbe60d089680a4e0e214a30d2345514929a49c83, 0xdedf31022431ca588f254f8b30fe4a0e50000ac710d03f091a090a5187e07807cbef1de7bdef47ffbda2a8a43ef286419a337874ef62291ac18c748c71ca000cb90335ea54bb44305f20832c3d1c51da2ec308806c472b2a, 0xf03c03e5f78ef3def7a3ffdedf306844b14a7e1234128daa561ec5d93838861c551487dc27a041cb20d998c83792202780002032064000056341010a53f091a0946d52b0f62ead105f2729d0c3f03c03e5f78ef3def7a3ff, 0xc2e408001006e63980004c057e07807cbef1de7bdef41a0294fc46d48d0494aad105f10e4143088030e054381c46c4fb4081c0a598bbffdedf3225c3d8ba23a4e1983ee81111ce79142e599bb35bd5840a0a7bee3940002b, 0x2704d07a40a8987db694383d50224c0e052c39653102506ae153539c16ce99bdb2b3acc006000057e07807cbef1de7bdef47ffbdbe60d089729852ad111d270711f848d04861c551487de50ce7b2b7cd61aae53ee1473382, 0x66f5ef1b2771ca0001584cf03c03e5f78ef3def7a3ffdedf306844b14a7e236ad105e808dac3248d0494ac3d8bb10e414308811b04749c1c46c408c5785866061c551487dc4d80c4a8e55febfa055af74a45e783b21db04f, 0x87ab4417c439050c22046c507f2fbc779ef7bd1ffef6f98aecd8c5d186808dac322691309c40ada50e0711f68103814b317019c1808c57858660fbbfa055af74a45e782efdf22b8dafc2ddb2a67c3b436b60b8be7d19633a, 0x8d8a0c710e052cc5e408f4019c1a25998149c50ce3e4571b19db2a6d81243686d526027c8160bce8d748db4f204002d963435246c0004c3307e01a0cb67f3448100008e0d01a0000980afc0f001a1270529f88da91a09295, 0xdacdb0fa60bb26ce99bb2c393674bc80080500f8591b000130158114a8340529f88dab4417a0236b0cbc0f00f97de3bcf7bde8fff7b7cc2695512341252a6c61ec5d1871309c40ada510e414308810e0fb4081832715dc70, 0x1a0294fc46d5a20bd011b5865e07807cbef1de7bdef47ffbdbe6134aa891a092953630f62e8c38984e2056d288720a184408707da040c1938aee38481019c1a258e28af0b0cc1f7d7b179e0bbf338f915c6d7236ed95345f, 0x56340fc24682429636a95362b4417c3d8ba30d011b5865e07807cbef1de7bdef47ffbdbe61348984e2056d288720a18440870388fb4081c0a587a00ce0d1b24e0118aa7dd41d391ca409fc6942f23940004c05604472a54, 0x40888e45333204a7f1259534639400578bee67481000056340529f88dab4417a0236b0c92341288720bc0f00f97de3bcf7bde8fff7b7cc1e912c710118ae30e2a8a43ef29872ca1b2b7cd582ae53ee1473382c2e3940004c, 0xc717391399a0000ac71585af0cccbc800056133c0f00f97de3bcf7bde8fff7b7cc1a112c529f88dab4417a0236b0c92341252b0f62ec439050c22049c1c46c422198187154521f72704d07a40a8987db694388103814b0e5, 0xe01f2fbc779ef7bd1ffef6f9834225a0236a294fc2468251b54ac3d8bab4417c439050c22046c11d27071198a7430e2a8a43ee81111c833785e4fc8a79112a9998710326681128662f39e4a18c87f53cd480008e08811000, 0x1c4b4621c3052b2701788e9051021ec6c8bb12c067061ca6a649ca621320d5da83424544fca199112a8388194600f513b6397d13c6a9f6aa9020a080c00011c1e83d0018e30228646000015c9ba872d40ca1200013015f81, 0x2a03f0b94192e7146090e381e18a0c19845f0a94b0498e0312251745a0111ffef6f99154521f72a28eec4c1435639a420e50001301584402315c6819814a7e236a4682430fc0f00f97de3bcf7bde8fff7b7cc8aa290fb9b1, 0x36525195c5372129d6849260897008c573efa51fd3f84a9c50ce2c77c9b19db6c0daac8472dcab7eb90ceb70b6f624d599c000130158118ae3412300c94fe07807cbef1de7bdef4d28fe92a2c714a7e236a342ec0b20b0c3, 0x4b81122a8a43ee670383b3a0a8ed0cc141cc3b715c7a1a46700004c056340529f88da0311a17605905bc0f00f97de3bcf7bde891a090e381e5ca0c862830660a80fc45f0a94b0498e0312252671865ce289747ffbd919fcc, 0x16a348640e4bee6700001020039072000056130680a53f11b4062342ec0b20b781e01f2fbc779ef7bd1234121c703cb94190c5060cc1501f88be152960931c06244a4cefff7b233f986ca4a32b8a6e42493041865ce2609a, 0x14a7e236a468245c91a4192ec18a0c2d02a03f0b982c82c30e288e381e66117c2a52c126380c48945d224781e01f2fbc779ef7bd1ffef6467f30d949465714dc84926091304d00a4b87df832673380657051d5122e2a64c6, 0x8a6e424930448d048b94190c4268a80fc4b87dcce26662b720d50113528c872870022000265059da54519000053216e6d050326a4003b376804408800023e07807cbef1de7bdef4d29a81fd3f54a80440004c056032538d0, 0x4685d81649465714dc80c32a03f0b94192e7131234120c50612e40f0886622a8a43ee8ed0cc141cc3b472c7a3380005a8d2bee3940004c057e07807cbef1de7bdef47ffbd806233f9838c680a53f11b4d92342ec0b24a32b, 0x1a0294fc46d3648d0bb02c928cae29b901865407e1728325ce2624682418a0c25c81e110cc4551487dc0899cbca3907349b8282d46921e3ff7f808800056133c0f00f97de3bcf7bde8fff7b00c467f30718d014a7e2369b2, 0xf97de3bcf7bde8fff7b7cc8aa290fb84401838ca81721f88d119ca736503d2e1768320b0311739290622632b8a6e40089f9542a7c53de59363985a8d28297f90f00c0000ac26781e01f2fbc779ef7bd1ffef60188cfe60e3, 0x1c4b4621c3093880a25c3d3687db1202f11c26e414445767aa364418102d3694e9506382384810a2a59ab6a662f6c93ba27b942d40004b8681100019814a34aff672165270088000561306819814a7e236a4682430fc0f00, 0x88302240b56032382d929644ec5ee5011000130159f7148398ce8d048c29d4f9f9f0203217ef5e0dc03e5f78ef3def7a3f2330294fc46d82430dffef6f991574c49b72aff5fd5f343c57008d548981109bc0f81438ce81b1, 0x3f3e040642fdebc18cc0a53f11b6090c3e01f2fbc779ef7bd1ffef6f99154ce8e616aea550df394f8910f15c362b4621c3052b2710144b05e2384dc828810f55d9b58d9176192834240449c5548990285a1ea3edb4a384e9, 0xc963dcce00001d96c5a8000980ac680a53f11b5234123efe07807cbef1de7bdef47ffbda2a9f902379550ca752b0f56882f88720a184408d9f304744b938291d48a753e84a49a831db8905a0000980ac682463ee29c5229f, 0x2379550ca75a32710144b6660bc4709b36b0c85a138269552261ea339260088000980ac529f88db29d6882f4046d619246824a561ec5d88720a18440362fac61bff8147db69441811204700c152d1c18bb5616aecd6f561, 0x7b8e834bec17fa044000a53f11b5234121862d09b8f388b12b0f9d0ca85dd4b4536542d00004c81f028719b18605dc7944a168000158d048c7dc539f9f0203217ef5e0c294fc46d82430f807cbef1de7bdef47ffbdbe6455, 0xdaa670001501f8970798000980ac682463ee29c5229f3f3e040642fdebc1b807cbef1de7bdef47e4294fc46d82430dffef6f99154088b4936ea550ca75a310e1829593912c1788e9051021ecb54251b038a83b2b29a2b806, 0x46927008f81e00294fc2468251b61ec5d409f2fbc779ef7bd1ffef6f9912c7108e3ee29c5229f0190bf833f2187155d4d953792a83899cd82ff4156977b915f6404f09e0000642fe0de07807cbef1de7bdef43eef05e2ba0, 0x3edb48f544181139c7020850c2e54b54496c0674c48a72a0440002b022341231f714e2914ff81e01f2fbc779ef7bd0063f214a7e236c12186fff7b7cc8aa5da1ea348ba38a4e44b40813f4c48872a6f2ca84f0000ac68176, 0x14a30d23698c28e545a48309e0002602b0190bf83781e01f2fbc779ef7bd1f90d014a7e236a4682430dffef6f98290fb9f914e044799b11c4b4621c3052b2710144b05e2384dc828810f4279b58bb1b2192042704d20544c, 0x2f26747359eb3b7cd6f2274777291900052d8ac5aade2f2000158d014a7e1234128daa561ec5df03c03e5f78ef3def7a3ffdedf3225c9c1c40440642fdeafc8cc0c38aa290fba044465e4ce9bc09eea599c83bee2d027800, 0x9e29636ad105e808dac3248d04a21c828611014ac3d8d91740642fe0c26fc0f00f97de3bcf7bde8fff7b7cc11d12e4e0e23620477abeb33030e2a8b42704d2055548987db691ea88302240c981c03054b47062ed5881283, 0xde8fff7b4551a1f3225ba909e8ca499093f0031f919cd820a9fd42fe0cff5998a58dab4417a4682510e41430880a561ec6c11d27008abb506848a8caa0321c71e697c0ef71474578bd0b1090000980acfb8d03f0ccc523a9, 0x8aa7de4990991126ca8a320000ac27f81e01f2fbc779ef7bd1ffef6f9834052ad111d12c7100c85fc19f90c348d154521f775267360bfd46524c84a129066f2534aa8ae1c5ee6974240002602b1487dfc0f00f97de3bcf7b, 0x9e84b7a8b446b3a5f96987fa291caa4682510e415e502839828df3d2ef70984574a8931448000975492a0003f091a090a533a546f2a35000293c0f00f97de3bcf7bde8031f9212d30e5427bffdedf306844b3f091a090c3, 0x3edb48f54418112064c0e0182a5a38317914d5941a359d2a251da19be7674731a344f8ae7d5db02e13c0002bf03c03e5f78ef3def7a3ffdedf306844b0190bf830a55a226d010c33f11b4179b58648c89a44c3d4238fbc55, 0x12c14c6f1680002602bf0203217ef5e0dc03e5f78ef3def7a3f21a0660529f88da91a090c37ffbdbe64551487dcd88e25a310e1829593880a2582f11c26e4144087a6d62ec6c86413d0969872a8c85a13826902aaa44c, 0x33091a094553ee349095e51cd0533921e4640001584cf03c03e5f78ef3def7a3ffdec13d19fcc1c6340529f88da6c91a17605925195c5372030ca80fc2e5064b9c4c3a10620781133091a094551487dd1da1982839473212, 0x8a103ccc22f8e03122517489113008c553ee8d51954c170356bca1919126d1900005613052781e01f2fbc779ef7bd0063f2d30e55ffef609e8cfe60e31a0294fc46d3648d0bb02c928cae29b901865407e1728325ce260f3, 0x51200015b2b3538a5d9ea63520001584c0190bf8304f4665c91a419f03c03e5f78ef3def7a3ffdedf30680a53f11b4d917605924a4a30462a3cca80fc4cc38d95c53721720d54a73a10616817382c30d234120142d215049, 0x18fca17f0602213c719502e43f11a23394e6c879c0f45e998bb42a8320b00509a3a02d02497382d252494188a11c22632b608c55680c48a7129c8174b91120d523275267360bfd7f46a4a8a1951284aa600c0002e06ad79, 0x187270719502e43f11a4a781e8bcbb42a832120051d01685ce0b41809314568470890310ba44a09000025848090000060a43efb7b403a90220001584cf03c03e5f78ef3def7a0a43eefff7b7cc1a0918fc0c314b04a36998, 0x82aca4b3b690000ac61329000132052c30001320c232000120cc2274115e509000f03c03e5f78ef3def7a77eefe6a4000a53f11b5234122a11746843d33800015a951a00010117246906427800056130cc0a53f11b523412, 0x3665da5382f36b0c8d980005212cd99b3000ff50abfd0000a7a6bfd000dccdbbfa000043a3b730010dd012346d8000fc1f7432918fc95133813c52c6d825e07807cbef1de7bdef40231577b3fee0c999090fc3da341192c3, 0x8b3c4a4a42905ecadc71a785504e54b770ac14275806001e4388c28852003817037bb0a00041183d094007c1f850780041182200208c1cf45f1208800f15e320e000823e2bc6411001e93c5c110000ac529f88daa594c82c, 0x87e6d9fd210429d31fef4f4308b8d9806466e396880600011e4bb8e0000ac261f83ee8645223b48c7e4a88a58db04806781e01f2fbc779ef7bd0d55c8bf039afa395753a034c455793bda2b8067fc7b5f7c25f1dbd749415, 0xf03c03e5f78a9f1461f9b67f48410a74c7fbd3d0c22e03ee398249492a0b22c93c2ed0c84c14097c4f00019814a8cdc72d171c0002381f03e001b61f83ee865231f92a26629d0a5187e07807cbef1530a00b81aaa24f554f, 0x420853a63fde9e8611738e34f7dc720e6be26a94493c7530ac670afbfc0180004bab50ac0004ba6c4f0001f83ee8645223b48c7e4a8998f9be07807cbef0db00313c3d478544d58a6842403000056294fc46d48d4e861fcd, 0x52a6d41789811d20a1ec328ba5009a2044475e0b144b34f53f7b5f787eff87249492bbd6604593127b6ae93c032018000486d87e0fba191488ed231f92a26629d412187f3406781e01f2fbc0061a42cabc1e1a9f0fcdb3fa, 0x563f0d8a9689eca8fb4532ef160c2af5b670b80010080e03c078003f091a09044187130241982c481111d786d80002602b3f07dd0ca463f25442419814b1b69d412187f3406781e01f2fbc779ef7bd1b60061e66c568c43, 0x50776c0f017039b7b79c55decffb7af803530bf3a0ce8565107bc0abe87db6945c70a398d1c08c5d7e85ca7db2e03c0004c056294fc46d1f8b4417a46824a54d88441871321736e902cab69494c3e60e2c5b45ef0bc0004c, 0x2a2123e6f81e015e15d80f4050651a00f0000ac267cdf03c00242463ee7e4fc2192a35e15d8066d9048220c38982911d99814b1b4067cbef1de7bdef43d45cece8fc6c20f4d88e25a30c14ac6a05e23807c408653a688c6c, 0x52b0c0711b13ee8645223b3f230cfb6d28b902060c701a72cc7b8b9be965dc28e65617e81534f6a1c521b00009906205144189532380d386a000264408680022a48245f0c40002b05ed840004c3629f4001f83ee865231f9]
private def c_0_2 : List Nat := [0x476544fca196d9446191b1aa8033bcf7bde976c0f01cdbdbce2aef67fdbd61ac363066164ac350000ac26781e01f2fbc779ef7bd0066de8abbd9ff6f5f9a120cc03b14ad4e220fc5a2261011ea9307e23682f8650c523412, 0x82411052c6d187130244441f8b45b0c311a10c13ed543edb4a1b4081830dc0004c8b90d80004c056294fc46d48d04861806898110247cdf03c00cc00f6a71107e29587ab461802f8631023603bf97de04c2023d5260521f7, 0x8995502419814b1b7c0f00f97de3bcf7bde80462aef67fdbd7e680f076d4e220fc4fab46180d0404d844c43d3d50c6194988691b21aa839cf0de380d3966511619f6da50da040b901e002aa437464b0c62437000660fc246, 0xef7bd008c55decffb83494924c542200009e91a9d0c3f03c03e5f78ef3def7a0118abbd9ff70631c7a8f6d4f8b30fe4a00f00013c61f81e01f2fbc779ef7bd008c55decffb837cd00c03e261e100c000fc246824018220c3, 0xf006a7e680c464b0e2ca960890fd01353a9eb46218d036adb8f0b6113023a1ec3e86520618c988d787ca22888952cec3d831884d07a3a95071c376c2b1a633876e3285ea200004cbc6d4c0004c36480800781e01f2fbc779, 0x408290065877530c8cc4314328ef7af80352398769a3b2e9faa50f41a65e4bc80005638a1c80005613a1a8006d2018078a43ee8ed231f92a267027848330294fc46da7504861f81e01f2fbc779ef7bd008c55decffb836f5, 0x1f3424781e00a20e817611df2fbc779ef7bd008c55decffb8336900c03c4c04f18691a9d43fa9e7864c23486a9f4fb41714a7e236b6136b0f6549b4339b4a299778b10221c8e052ca52384128951b0fb9f92a2a1ac1a83, 0x3f230c240a53f11b61ea7d9526d236286b0eea7769f681105db084f36b0c8cc19c863f34477061310d51dd3a825bd7c01a987f53cf0ed293114c7017752d12a2c2948e05e6fa0f79670ac7a0d319c4aa1e17900003b3843c, 0x9bf108279b5864660ce431f9a23a1aa19477bd7c01a92683d22636c3c3262c1c7050634f158e6be97187bc2f85633a2280005606621000019e07807cbef1de7bdef40231577b3fe1487dca8a883a05d91a4396d201807a46, 0x1ef2ce15cbe34c33895223879148001f848d049441d02ec8d13e8a58db0f6549b46c25e64a32a8a65de251f682f2554a00cf03c03e5f78ef3def7a0118abbd9ff0a43ee5461cb6900c03cfc8c30911b143587753bb783098, 0x824a20e81764689f452c6d87b2a4da3612f3251954532ef128fb4178110e4618e0019e07807cbef1de7bdef40231577b3fe1487dca8b6900c03cfc8488d8a1ac3ba9dda13cdac3233067218fcd11dc184c23bdebe00d4df4, 0x432da40300f510740bb43d4690d5b089811d2a53ec3936a6d0fb4328d905e04286af361dd4eed2f32524ab2a52838222c5270a398769a385765ca02b0898db2fd1e1ce80a9aec98b07c52382836a152a17006001114fc246, 0x86eb0ef31e1da47d999c9886d022380b9b2f39d5829f408a0efd5f8a959d01535d85fc51a82880000ac0517900013c2419814a7e236a4682430fc0f00f97de3bcf7bde80462aef67fdc1b7af80353f34060a43ee544fca3b, 0x97c698670af40888eff288000033c0f00f97de3bcf7bde80462aef67fdbb4529f88da91a0917987a5da54a34330671b0c318691b0279b58729f7e688ee0c2621a80609030f7af80352290fbb851cc3b4d1c2b2805107bc4c, 0xf97de3bcf7bde80462aef67fdc184c4351872cce5144898b0f691f686d0205cb50000660ce0a53f11b5234122f25d9b0c314689f61eca9f9be078008ef97de3bcf7bde80462aef67fdc184c048dea03052288be83de59c2b, 0xe0023be5f78ef3def7a0118abbd9ff7061306702784833030f7a80c148a210f1ff2b965da81e134d130a04be6d2811118edbfca200004ba80da400198338294fc46d48d048bc9766c30c427a3436a9f61eca9f9be078008e, 0x34d132ff1404092fa22800023f374c3e2330670529f88da91a091792ecd8618f81e0023be5f78ef3def7a455decffb8309800c030fbcbea043def30e40a20bb4b93f27e000529f88da91a091792ec8d21ca7d87b2a7e6f81, 0xe0023be5f78ef3def7a455decffb83098187bd7c01a988b2cce5144898b0f691f69036cdb71ca000291231ff3f087852c6d8245e4bb2344fb0f654fcdf03c00477cbef1de7bdef40231577b3fee0c260ce04f09030f7a9e1, 0x80e5b8b70000560780f0001487dd443a972a018ce1983f091a090a5f03c028a93f446729c28e6bd4728000a42b8a20fbba972ba61e4811f9af8b88bcc14a7e236a468245e4bb23468f0f654998338d8618c3409e6d53ef81, 0x12ea8452000290fbba972a294fc46d48d048bcc3d2ed2a51a198338d8618c348d9f37c0f0011df2fbc779ef7bd008c55decffb8309800c1206180c408a0e88cbe27e0787bc45a9579a4690933b2389f8008365ba22800, 0xdecffb8309809e30c0645433a3909e140898785a84e78a8000521f7510ea4cc19c14a7e236a468245e4bb3618628d13ec3d953f37c0f0011df2fbc779ef7bd008c55decffb8309800dbd4065e61ef2ce291a619029efbc54, 0xcb0728007cdf03c00529f88da91a091792ec23be5f78ef3def7a0118abbd9ff70613067027998186a20e513f8a888e5f140898785a84e727e000521f7510ea7e6f81e00294fc46d48d048bc97611df2fbc779ef7bd008c55, 0xdecffb7a8a53f11b5234122f25d91a43586e1204770613013c61c4c3c3262380d3330671b0c311e90f654c348d86d61ca7d00de00d480c1487dca20f7587790fb6d21cd05e045f11723810f1ff2b939f134e6878a0c0f3d9, 0x9e30e261e19311c069998338d86188f487b2a61a1b5f006a4060a443c5728acfa511bb5b4c2f1db8c9a800000c294fc46d48d048060a43eee55d481e8a58c80a385bd4a20007cdf03c009f934aa9f2fbc779ef7bd008c55, 0x510003c0f0009ff3461c4c3c27e123412f97de3bcf7bde80462aef67fdbd7c01a901829376c2b19c3b617e3285e003e6f81e004fc9a554f97de3bcf7bde80462aef67fdbd4529f88da91a091792ec8d21ac3709023b83098, 0xe004fc9a554f97de3bcf7bde80462aef67fdbd4529f88da91a091792ec8d21ac3709023b8309809e30e261e19311c069998338d86188f487b2a61a1b500c030521f76a144617ba968e07944452c6404e9a81419029dc2dfa, 0x394a2141ce750cd422a21e3fe572bf9ca001f37c0f0011df2fbc779ef7bd008c55decffb830983f091a0900ca230ae17c54000018529f88da91a0900c1487ddd481e8a552c84c2f0007e1230ce15e3b6ff35000072be6f81, 0x8da91a0942b97b52c0f4540007e12321e3fe572bfa88001f37c0f0027e4d2aa7cbef1de7bdef40231577b3fedea294fc46d48d048bc9764690d61b84811dc184c04f187130f0c988e034ccc19c6c30c47a43d9530d2360a4, 0x90660529f88da91a090c3f03c03e5f78ef3def7a0118abbd9ff706debf34060a42f25da1ea3486ad844c08e9529f618c348d84fc9a0f4aa91321b9e19311c0699ca40939da8286511150a22c33ed05e040b9172000529f8, 0xef1de7bdef40231577b3fee0c660ce0a53f11b49fa2f0908463504f36a38d012342ec72a4a32b8a6e5cd9c2a0932742224682403217eedbe815217800a234080b81700013244c100000ac161ca0010ca0836127e000ce04f, 0x18290fbc2f8b9189d4c52bcc39217800f03c03e5f78ef3def7a0118abbd9ff706330670529f88da4fd178484231a8279b51c68091a17639525195c5372e6ce1504993a91a0900cddb7d1c34620001328945c001e07807cb, 0x8240300f6edbe8152358003f0918670af1db7fe33800f03c03e5f78ef3def7a0118abbd9ff6f509e294fc46d27e6d51a42a2ec6cc24c9d40472822492f9b2518219c4b9c18cc22f090846350e365714dcbdc80ac01923412, 0xd728e8232899040525db02e0f6178ba8cf1ae5e0d21656040b80014a7e23684f27e6d5012342ec728227cdf03c00ce25c925251825dbf97de3bcf7bde80462aef67fdc18cc22f090846350e365714dcb9b38541264ea46, 0x171530690b251005c000483303545c580170000278a53f11b45c93f36a8d0bb1b38541264e8c33385ce28f81e01f2fbc779ef7bd008c55decffb7aa02394112497cd928c112e7063308bc242118d438d95c5372f720d3056, 0xa01105c00009940c2200033813c2419814a7e2368c348de07807cbef1de7bdef40231577b3fee0dbd7e68a41726cc9fa5c4228bcda9738d438d1a202899144bb42a3941242249492527595b048a6e5ee41a602e878ff95c, 0x17200015819032002815ca03206400781e01f2fbc779ef7bd008c55decffb7a8a53f11b52353a18613f830173d553e1f9ed8b3251b0c2a5a25d94b04993a03e497cd6083cdc71aab9015871c1565704c03412019a4af3377, 0x3fe57129675b283b42a0b2962018000a43ee2e1d4f81e01f2fbc779ef7bd008c55decffb7a8a53f11b52353a18613f830173d553e1f9ed8b3251b0c2a5a25d94b04993a03e497cd6083cdc71aab9015871c122f31ae3145c, 0xa7504861f81e01f2fbc779ef7bd008c55decffb836f5f006a7e680c1487dc0b9ea3da03e2654f8a28c961c158b30fd4b494924d8595b0471c5da152d18266a824ca71e77224ead034c15880c4a2e82e1d4819dda0f45ca1e, 0x6c30c7e688e1310e53e93f090820618a4b2e570d1e261ef2cc7a5c63066164a8170007e12341214b1b7c0f00f97de0ce779ef7bd008c55decffb830064cc3f06804f3da8c961c1565259c0780000c13c2419814a7e236a46, 0x53e064ce9bc6d23df0b5f866605c0000ff03c03e5f78339de7bdef40231577b3fee0c019330fc872121040c33f0030fbd87424ccc0c800019e07807cbef1de7bdef40231577b3fedda03ccc19c14a7e236f0600c9987e2d1, 0x6c30c7e688e1310e49f848410918062b03fea7c0c99d37985b0dcfa1eee140f4b3b8c3d05c00001e660ce0a53f11b7c0f00f97de3bcf7bde80462aef67fdc18032661f8b45b0c318724fc2420844e30d2300c1487dc0b8af, 0xef7bd008c55decffb830064cc3f168b618630e49f84841089c61a46018290fb817752d1c5c5803466f2ffd871ee29c9e017000290fb817752e5407998338294fc46df03c03e5f78ef3def7a0118abbd9ff70600c9987e2d1, 0xef3def7a00614a671ff7064cc3f1689f848d04a36c30330d8618c34a7430c27fcd02e786a7c3f928caa29a6892a9f77a9a6f006a4060a42b868ee30b830abdb768b800003af90b800003ccc19c14a7e236f81e01f2fbc779, 0x9030c060a450605cf0c4c2804d05c0b915e7fc5d4d46d20780b8004082c941d4a17400007f81e01f2fbc19cef3def7a0118abbd9ff70600c9987e439090820cc2271867e0060a4b2f601a38b9001e0408c55dedc03e5f78, 0x41013d2353a187bd4060a402f39cf0c4ca9e5009a43f92a6245c0b915e7fe6a54a6d20780b80001e294fc46d48d04bc0f00f97de0ce779ef7bd008c55decffb830064cc3f06843d5a30c0cc3618630d2367cd11c2609f84f, 0x8b06249f8c309e78626134280290cc22348d04a181a66a13521c80c3ee2e5b4ab053ee55d4b4703c0671919d70b86c0600001ff37c0f0014bf2fbc19cef3def7a0118abbd9ff70600c9987e2d111c260fc46d6c29f49f848, 0x44739cf09a62c9132a7b508b05009a43f9a86264a32a8b2030d19bc032a7f0603768fbccc29d6cb00180000ff9be07800a5f97de0ce779ef7bd008c55decffb830064cc3f16888e1301210401740939d3eef53f11b5b0964, 0x1c69ccd78d02ec9d04c08e4d09c9cf4658c89700300009837006000f03c03e5f78ef3def7a0118abbd9ff706debf34521f748c7e0618a58254ea3699809013cce0064cc89d040fc27e9f568c306c22604743186803c0ba04, 0x9903c5c00003205c5200001e1840c80035e03c0b84a01e0000881794e064520170001307f8a4000132118190001300b8170000a50b81700013081811000130a780f001e07e5f00ef1de7bdef4f9a0462aef67fdc180300c, 0xf206cde4a17000fb9edede366001e4ba93526a8001a9807a69da3b3d586a400711d37009da69a3520005200f2a1194680f729e0005c8ba1ee0007181135e9f4bba7282a2e80000c14a7e2368b887d14f0fb2aca8a585c800, 0x6cf0f6044a08f2734f7c70b5ccf63f8000995663c80000cef5de6808f0001e43c6daf1bc00457e22f723580080500f88c6200029217c3e0009182f42f000e7a11b9e00106fcc42300106fcbb9e00106fca38e001e2bc5f8e, 0x8251b63f8b992e3403d2348542e40000c14a7e236a46824f185c9ca1a10591a2499150aa4b80013a9ae4348a00013287c86000030ce0a53f11b5234123302e1e344a8c0404a7453656caa18c94874a5901179ca8db93ec43, 0x1a09f59519963cba60414e24051ab649c000044d78d087b0e4bb4436c320a4c4761ef1962513f42311a081b529c0313a43a2f126919213022000158a693400015865930000d7c43860340bb36186920a3f800018918fc0a5, 0x8b0846234102f053870ca68112845c80005613227ca6000290078b91c63421e8118ff10d3ec9c52d059b74138d266d4ba1358705e3cca18e1270003c639acf6504a100128200ca00007bdb35ae9400005200f1722ea250e3, 0x889130a289c4d52ea8780008e2704e00008e1e43c800e250a61480000cef5dce80a060036ebcfe250a67300000c29007a17e0118a2bbb68d6f738946f8f1b5c5c8e31749f61cc438fe342254652ed0f5b0c829311da4e48b, 0xa1e728680e34052524932b5d0c72ebd1200003c0ca482ed0f51a3610f30e408c829311d908c4488d130da91fa1f43c0001632e40cd7a954e83713944a8c910e1e8e22ec0be410658ed17508c46912538bc41842629a1d061, 0x2330eea00000204648c8000204f89f00087c29007819a243f0680f78c813e9d1766c31603ca7d65466e4a43fa9e7b8e64f7a7a000264f79ee0001589fa72000a7d12a6d448000a429e8be219981c60329b00014803d2426a, 0x1ef1293ec7f902db94b199810538278a587b1b0bb0798727b8e6540aea635899068773723bc8c53586ec619d20c0000301929f0faa004815841a71d9327954145d352a25eee79060009190520b8af5400041ba815000013e, 0xe07f32733b7a07b5f68bbe7cb0a5fae80d1fc1defba1d29a122fbfbcfce8e890fc27e9f63f8d02ec3ddb0879a7312a32458a7b205b729694c665829f48105389a90689847ca2cd120c000264d19a2000078a400d0f80c8d0, 0xf34e632458a7b5653e84f903131b71ee398a5a7b199ab2000078a4a243f0680f78945d83c93f23e51668cd029d564003c8aa7b46ab000786e973f553000f71f7eddaa4000030a401e0650bc25f1cf2631457354e545cf02, 0x44c81ec05e300003e1f32ab5d7edecaf615f5c6e380029e03f5ed9b6988ab21d0e5ec9c2d75ed70b4380000eccd6b80000ecd566c004073907200002b843654006b4d6cf66ad00014803c0cc628af4487e47f1a05d87bb61, 0x8b112a3fc6c9050c2caa7dd7db7754556d7eca8ccb058a7206044f66dc5389a9a239055e870f99a22b08cdc73463b5c2b83a7dad4b15f2bbb5613fde3a1c0021f14f00c290fc1ffa2a8f2f1deaa9c052f900081b01f8c166, 0x8731fc6848287a3de4c46c8ed1122c4643f013da3b3c3dd4394b416928d5609af35ce66f21cf7310c00d11c8c5e68dc2db2c638a4c4000836d731480014803e1f14f00daf5f2b95da23407bc3d8731da224643f0cf1a384f, 0xa1cb340000f148018a79f81a05da21c6a9316555aaafc1b78d11d58be5438006bfa1cb36fed25086b340004ca4f4380014f14803cc41761a05e47e40b2e6620000a429e03c036bd7cae5768bdcdbbaa2ab7144690d5b0a7d, 0x42ef262bf007b9c0b81906354f3f6ebf5d00f7f5ebe572bb47e66a8aad566ad714aa5a3e3127d8fe044681b568ecf1688f76c34e625458311132a794587f2524d32a332c1640c086dc5389acd115846474dc73463b5c2acd, 0xac4308600101c0680d0008cc16c2a2ec3182699788e5ca120ff35e0b14b0491c70643141853114dcfc9d2a03f0b9c5135a6b3895270000a6124240000ac5a50e0000ac480900002900c80f87c01827d3a090660529f8, 0x8aef705f8e32e43f11a4a7405134060b88329aa9b176854ac5560483a1218e517912143824a3282a55d0e4949251c1684f75d8c70625278956dc068e9b8f4ba712b88e55fa72043b8e0021f086d6963440c72961392465c7, 0x8885da152b189971ce51791214381308012725024d2e656bb24ea0416575c2d4d748f6dc768cf97d7cb2cacd0018d32a5ffcb2000080d4ca8000080b7c680008037cbe4000158801000001582604c0000c94f87c03c52451, 0xd5155aacd52d1f1885284859a5c808ad11814e62618859a0000c8a401e53e1f006090660529f842ef262bf007b9c0b81906354f3f6ebf5d00f7f5ebe5d7ce5768fccd5155aacd5ae2954b83c6259a38c7e23494e80935536, 0x8e2620000a429f0f8078d01ef12a3fc3d8d90c35febd4d46d6083730189d0a71b64e05e2682e74642b074a1393549a38db73593dcadd0cbac09e3880000c065e490642f15f803dce046a9e7edd7eba01efb95f99c0f5ebe5, 0xac0d81b0000ac3e07c0000ac3a0740000185200f03285de4c57e00f738170320c6a9e7edd7eba01efebd7cbaf9caed1f99aa2ab559e2954b47c6259adcc061b61c62e9a9a7d886044684642ed4e4c444c892300a2c46, 0x171af6be4723477ec74d6b2975a947027cb72fc0994b00038d1a0dd1b85ca120bf3fa872bf65b0004b892558b8e000078a429e064bb0d01f85e60597389838c0604885543824ca32e42fc1b8cea5d35c594710000ac312cd, 0x365da151ca1a05e68741617e38cb90fc94e80a058490182e135536562ab24a4922e6b3651c70656c7226232bae310aba1c48f1292ec71af868cae5fb1d37cb2cdc72975ac200dfc7e37c0000f17e38c0621c2ae12101492, 0x310000078a44685d87180c3a08c85c0fca6c5ca15179a1c126380c48942fd0e239c120b80994b00053c078191490f80310672af262ba17e00f71e7eddf99c0b819aa7eba01efebd7cbaa2ab559ab518b5ff14da26203a07c, 0x93a808e5492928c7253a985a1130d53cfdbafd74009009066158a6a1be419cafcc7bfaf5f2ea8aad566ad714aa5a3e310401014b9420b2570aa15acd791a4289214bbae60972d90a4f2a074df26f5556e41881000020da63, 0x188d0b94192e7144bb1d082a8c85c5368545e6870498e03122500d94eb4254590a4e52c0043e29e0645200f00c85de4c57e00f7381a342ec38c061d082bc09190b81f94d8b942a2f343824c701891292ec192e7144068a5, 0x1a52d5429da3052c00006588aaf8394b0010f85200f29e0647e0e30188d0b94192e7144bb1d082a8c85c5368545e6870498e03122500d94eb40242b18ae52d5ad2e10d635729a301a0000761c5ca0005200f29e0647e0e3, 0x182e1355362ed0a8529d03945e44850e465252490496391c24e8c4894200a59573fa8e52380dbe4dc6f300d00029007c3e1c603052a342ed0a8bcd0e0932747e5362e51c2539d0464a61011ca929066435d70ce1d829182, 0xd06fb12380010052df7702d07a01f6a47001d84a5bf67c7a00a5800d30fb9ede802960023169a100000a780f87c018520df72af262ba17e00f71e7eddf99c0b81906354fd7403dfd7af9754556aa5c1e310e32e43f11a202, 0x88a0313a270b8e0020d93ea5c000078a400d0f80c8d02ed10db0c829310e40a0a78e328ec661b8dd35c0041b58528c00006b0f85955c7100101c801a85560014ee99764aa0001f7d3091d4e80010052df7247d0091c00247, 0x587344fb1459ed130f763f000066044d03ec5167bc4c3dd8fc000a401e53c6843d8725da21b619052623b0f709f11a32211c3800007c3e00c064a78a41a10f61c976886d86414988ec9f4e41ba9ae4f31a52eb0f238fd02e, 0x97f9840041b3d3978004073d27a40000623245c83cc0cb6000030a401f1fe5336ec383421ec392ed10db0c829311d87bc4aa720453ec5742fc01ee3cf8c58fe7bd261d2334d6ab555f9af06b43686000520191ef12b1f94e, 0x4e08460817829c8ca53408426311aa9e28e0d0c3e0530ce1df2dcdc8dd97a396219f523040e616860000b1972066bd4aa741b89ca254648870f47117605f20832c768ba8462348929c5e20c21314d0e830c448989a8a289c, 0x8e599b10a1c5615f33500014b0bef8621a6b998000a429e03c0343e01b8706843d8725da21b619052623b0f78951fd3e8df20ce55e4c5742fc01ee3cfdbbf3381703354fd7403dfd7af9754556ab356a316bfe280313a464, 0xadf5756c023000b8982afb52d05adbc1335a66e7beb50000188b919cb73535ae5b0019e83568fd6a0002386a0d40001586dcf40021f0ed15f7ef3800001e2921f1f81a05da21b619052607bc4a8721f0298670ef96e6e46e, 0x728d0c0000f14801806e1c886340bb3619043de2547f87b1b29c8114fa37c8339579315d0bf007b8f3f6efcce05c0cd53f5d00f7f5ebe5d5155aacd5aaa5c1f47c626867e0dab478b19ab1f9191d245c838cbce196c11eb5, 0xe00f71e7edd7eb54b47906e05a01efebde06f9754462f9955b5f8df01aaa2e3e1c1a10f61c976886d86414988ed4e408a7de2808c562a95358fc33877a30ae32d99db0f6332f02300001b0b61b68796c0041b686d0c00100, 0xe2808c1d88c0e78fc561070ef9a8de6b5a4ab215aaafc1b3881b82300003e1f14f1483421ec392ed10db0c829311da4620ecc20b8a8eb50000180c91920e4f33500000d978f44f50ee0005200f87c06403395354f262ba17, 0xbd51491620e14e322fd0df000040800f50ee0005200f00d0f9ca9aa79315d0bf007b8f3f6ebf5aa5a3c83702d00f7f5ef037cbaa2317ccaadafc6f80d55171f0e0d087b0e4bb4436c320a4c4761ef12a9c811b2a9f6acd5a, 0x1490f8030df8a43983be59d760000301987dad6464a391d61f2f6b50000640343eb199789e587c69ad40001900d0f9582a0b199789e587c699a80000687c7e0cf1bc2a237d03de3560a832ddc70000185214f87d799a1877, 0x1480640310642fc01e4c57354e55e7bdcaa5b7781703f98fd74068f7bfaf5f2f14d5155aacd5a01a9f61cd958870c06817687a3ddb0c829311d95402373a7e1a3dc79af9ab5a9fad766236982e2794b80680080e59b69800, 0x2de000a7c3e148128b79f905c1900036d6df03a0ec2084556613973e7b07e324638adcf9391b0ab4373a01970c91d23a84d5a012a3b04a00003a3a47400011f9fd5a0000a60fc1f00011f9dd59001a0f40bb20460000794f, 0x13c0000301987ce5653cd7d6aa683265e39123ac9c8c0c8000078a487c0180c94f72b29e6beb553e3407b976c38046ca93cc694ba474720c91306ad8006e87da38cf3f06c232064001c038116f4b84d25e1b0001c038108e, 0x83e00007c3e1480191a1761c6030e82321703f29b1728545e6870498e0312250a593a7ec53aa42dc6c23bd2e0a114af518881c000265073600020d96e2dc0006304d32f11cb923305b0907f8e31b92381716e2dc0001589e, 0x88e3f87fc338b5cc3978bf2cc89903d792cc000a78060328d0b94191f85ce260e3018120cc0bf8ac5ba47427cbca249e4630000180c8a429e38c0619817f4b8ba93ccbdb4ed445284f1580021943507e13800d57aa7553b2, 0xe0ee5780425f1d0a5db478d9c41b5a4620c90e45f8e32e43f11a00c1714d8bb42a14a660241d02f227a8723282a126380c48949ae07463208390641661be8da3a665b511b8320003f004cbad3f8e80002582980e31a06485, 0x886d86414988ed654de19d72a7e0a8b471be822f1ab053f96e3a80087c53c52006378675cac395622fc7180c14a660241511be62113de3bd4cc1a1e5f81c00007806148065e480de226ab403df42f157893ccdb4fc349023, 0x9052623b4750189d1cec6409497108c102f055a83c4c29c8c89a40818870a38496ab5799a1877bd55391620e14f7e83200029e999346ecdb99f9d755a0000644725c8891309a47ea0e0005200f29e01a1f40e94e3421e976, 0x5388791283fa3884940ae55680002b13626c0000f0320185214f87c035e4c25f1d0a50bf0072aed8d5478d9cf934b906e22f335a712d00f7e2aeda7e1c1f490230c8676074a74fb656218111a1870bb43d1eed844744a, 0x1976c5ae344b8e68ed5d7c562d10000a548d7ff342b1b8e0000343e03203c5214f6e6030db0e3174d4d79b148860446861c895190bb2740949720817811d13224a3226941d09eeb9350004dd5a9368f920e8e28099a5f55a, 0xa6c8f8ab2c4563142382d083e5d0fdd865567a5a20e6024000076256880020d9e93d20011a17284831a23ac47ec7a5558e31ba370528bff14721deb4487636639db1672cb2fc6655427a4003bd48cb1003bf61867e0748ac, 0x8ba548000470dc1b80014f87c064cc1f884e120a89f9af56155ad85000290078e34682e0bb14e202728bcd0e9010ea09b2bb8e00015c809000005200f29f0f80c80609e660fc0f7394340bcd0e3a1058b90fc94e0491923f, 0x91d96c0000ecbb8940043e14803c0c94f14ab44473611a11fe1ca7d3307e21384fa74121b73679031a59519b928b0e1fb29a9e7bcf0d8583e1b8fd1529bd5e95ad8500030c269973f091a091af14b4ea1f9b2a9ea54a943d, 0xd1c29647445a7f7c074eaa0000663bc6e91da380001420f9ab3500087c53c521983f109c240a746c5463a65d91883a9fe6a0015eefd46ecba0005200f29e01a1f0198ff29a1ca7d83ea74fd3b23876832f2abb1989646014, 0x42fc01e4c25f1c03614f11798419db6b472b1e3673e4d2e191f96da7bfc49eee8bab413c2419814a7e36bc5784e04a25460b8e9f61c9b56c0b45b0c58b0aa58cce5b46c544fce6ad55a3a4661bb18dc222df08c00000c8a4, 0x87d0e4fc0141ccdc3475aecd487155e66af2aa73300014853ef561b41db50000a429e0642784814baeef544541d64f109a2d76000521f81ccdc2d7666439aec00006686e173567300003b39e6a00053c0300f87c064521aa, 0x8b07e1b047f4faa5a53199ce799a0fa9d7541b9d91c3dd626e7665e391b4ea050296c9640a5eaccc000078a487d9ce218a55a2d864143909e1235da9accdb50cfe660019ce1c84814a7e36a0e66e199ad732cccc00052006, 0x1eed844746c8b1999b7367902ca8cdc94586bcd8a479ce7aeef50146e20baf848c2ea7f50e5fddb00000334370b8cf5d80029e01824198a2a8b107259311846eda8b60191b3980001e0180c94f14813cda8d01ee29568b61, 0x1019f8f4c00b2dbacc31607b5770b00006ee140d86f4000018078a487d180d5217e00f2612f8e01b0a788bcc20cedb5a3958f1b39f26970c8fcb6d3dfe24f7745d5a09e294fc6d78ae9f621c7f0230c0681b56c0d1d68c3d, 0x2ec30c269f848d048d780a1681264e9501f85ca0c97389b13119c1f1006a77ae65dec86864824a88b73566ad765c1400047434324184b6dec001bbb78d5bbd40000ec2b8540043e01e019012342ec72a4a32b94eb107e0e3, 0xab4294cc04f8c1b60719721f88d119ca74043cc5c5362e65da152c4563144e517913d438e804982d252492328e127595b045a031229c4a2e89af7a5e5720581d92a4c2ad0d55877bd565ac322c3106f38280d0002951a42a, 0x84be39e4c62e231ac323cfe05c0fe669220c580003e5d7ba51dbc5fd72fedeaedc20c00388c6b7eb3983200087c064078a429e0190bf0084be39e4c62354e548300de23c4a14bcc76d1e35a6ce7c9a5c323f2db4f7deee8b, 0x65724a0b7008c515defc55e04f7079b04e25b02e5a6b7c86c352818db000003217e00f262b9aa2c0f3230680d24f7f6d7027e0f7389160000f31e4c57354fcb6d3dfd16f77893cf7b8fd76ec60000018d5395d500350bf00, 0x1f85ce288e3018741190b8a6c5e68742a0931c06244a2e929d680a517e85c406d8d00ef5f92c43d3658d1b446877caf5013ccb9b9966d800003c522342ec2787180c3a08c85c0fca6c5c8bcd0e854126380c4894808e5494, 0x5a124852bf2589855a1aab0efc1af5596b0d86916988379c178700001d86b0d000837c1b8300046638c6304d32f11cb902d8483fcd7c192ec18a0c2988a6e7c6e2cb41b7ab8300029e06407c3e00c2911a176395058b9419, 0x8e46f2318c8af36a314f1000003ca7a024685d8e549292838c060482e4a19042bfb940616e520e1e000a781901f0f8520064685d8e54162e50647e1738a238c061d04642e29b179a1d0a824c70189128ba202928cae29ca7, 0x7e0f9383ea5e1fc4155ed3bcdc380001901e53c520064685d8bcd0e2e50647e17389838c0619814a2ff88715e2c0f913e54ded79b32b43e20000030bfe2a38c060a5b00cc32fe65687c5800006c539d2c0715000064030bf, 0x1a1f4a75620350bf0079315cd5395799b6387460d01a49efedae04fc1ee712db0000078061488d0bb09e1f94d8b9179a1d0a824c701c6030e823240472a4949414bc022bbb2549c3b403dfdb5c0b40bdc1e6c13896c0, 0x4dd81f8700087c018520e3018120cc0a517e0350bf0084be39e4c628ae6a9caed8e231ade7d52e05c0fe64e67ebc1c83714d50aa06f98840e89af54776860bb875f8191b60000c609a65e239724660b6120ff14ea841770e, 0x2cdc3b2ff16c5328f2ef1600029007ca71c60311a1763a08c968179a1d7e30a83e7fd45b8b00009945a8b00000cd0ef9393bdbc380041b4568ac001f8457c39158001f8540631724660b60c97389a8bc7184d32e3721220d]
private def c_0_3 : List Nat := [0x14853c0343e42e6ab404551c6030cc0bfdb109d1a1763a08c85c0fca6c5c8bcd0e854126380c489472a0b04814a8cc06f0084be39e4c628aee5788c6b79f54935702e0739b47f071209751f1fa20da138a6a846c54515a3f, 0x931c06244a2e929d6844c0908cd0bf0079315cd5395d011578b3cc7bfb6b813dc1e7c49f8707d2408caa23f3f68ee319661a8426ac0b21eb610d38fd00003b098f50004006a0d4001034080fde303d45b8d4bf03500000f, 0x1f0f8034a75888d0bb1ca82c5ca0c8fc2e71447180c3a08c85c5362f343a150498e0312251745a0fca306152a8aaec36130002900c80f29e0187180c3302ff6c4274685d8e54162e50647e1738a2741190b8a6c5e68742a, 0x2f343a150498e03122517494eb4158a17e00b11f9460024553565861ccaada2012000018078a41c60311a1763a08c85c0fca6c5c8bcd0e854126380c489472a0b217e01097c73c9db03f43246047e7ef098fd000290a7819, 0xe29aa115b770a1c38aa5f134c0480004c9d6550000061fa38c06217e00f262b9aa72af30096807bfb6b816817b8544727128c6fc383812000290a781901f0f8033cc1fa8d0bb1ca82c5ca0c8fc2e71447180c3a08c85c536, 0x186605fc271fa8d0bb1d04642e07e5362e45e68742a0931c06244a40472a4a32b8a62964ec168325ce28a3342fc0212f8e79315cd5395025c4635e94d32191e7d524d5c0b81fcc9cc8d91d9511cda03478904baf94b323e, 0x83038e078fc2a05ce26a2f8540b14b0498e0312254511b85a4b696ce245b0004072d25a40004c9e08ac0000f14838c062342ec741190b81f94d8b9179a1d0a824c70189128e54162c08fcfd8120240000c80f148018a78e3, 0xc53c0c8a401e5810bf0084be39e4c62354e54719721f88d10100c8325ccbb42a14b144e5179a1c74024c9493acae298fd6ee1400919e100390b74560c827b7a22b2d8048000c609a65e239724660b6120ff35f064bb062, 0x83e0350bbc984be3bc938ef2ce7b804579cdbadee3aad81e65f26cec260005243ed1cdc275c45be00b8fec8cc433c00001987da3a4748cc436314d4eb00053c0c9738c11323000029e2912e134937180004e6852fd47e800, 0xc03e4449b37a5ece0a234ad6cae8aabda6c3ee070e00003c030a403204a181604fa6780a3bd1a05da21b619052621c9aa72b3c14ebb2d581470989bdb14b81748e88b84c000069572db69ed8000018b01aa72aa75d96ac, 0x6c320a4c4761ef12a3fc6cc38046caa7d8c11922c1f8a7584db034737b132a793487f26e4a2434ac6658f408bb051969d4537a0005214f033181f26a57b8787871331e80baf2c454468124761437aa82bf9bd0000645214f, 0x1e2921f0d02ed10db0c829310e6f561ba6b84c0000614853da1b8571b9bef2a238c00021f006032290a780f42ef2612f8ef24e3bcb39e72aef47ef0001b15dee6c07c9b3bcc9aad4bc49e63f2db4f7c090d087b0e4bb443, 0x42fc0212f8e79318a2b9aa72afcb6d3df1faf73601bd02985006464820970895e5d2ce3538dea37a000078061490f80cb9577af93676a51a10f61c976886d86414988ed654fc36068f182f561388b4d54de21b266830a000, 0xc2984da1de6c2c823870001490f80c94f01e29c6843d8725da21b619052623b47f8d83df0e011b2adcc0604a8c86d8bc44c4225ea5310f192d9f0363b5178500000601e53c523cc024340bb4436c320a4c0f7895870b000d, 0xbfacf38d0000322900344531123a2952ee32000520063f0678de5e3bcd1483bf1700003c520061a05da21b61905262184394fbad4cf6138eed0c175e6311c580000f87c0185214f1a10f61c976886d86414988ec0526b8a7, 0x8aaf7f6d7020465bdee712d80fc1f2707d4bc3b8d00c095190bc44c4b92989a4b56ce0c037018c7750d7d9bd00011c1803000003c5243e1a05da21b61905262184394fae54fc347e2ca694ff17d1dc66f502e6e13c246175, 0x87c064a780fd011fc6843d8d85d9b08f7c3804621d95e34030254642f1131354a628ad565b8300dc0631bd455f7c68000061490f80c94f01e04a3f8d087b1b0bb3611ef87008c43b2a58006a17e00f262b9aa72af30dee80, 0x8725da21b619052623b0f72c00350bf0084be39e4c628ae6a9ca9bde231ac322a879f54a9cf02e07f3273680d1fc1c83714e340526b90414e6e36a4778dcd0e1dde6c2cee503eb8019191eca69db86f4004073706e0000a4, 0xc3904006178464312380ca22420053b298ff2993ef008afa026b956e3470800f1b8d6f730a71c000290078d087b0e4bb4436c320a4c4768ff1b3807026ab8df01a83e36000bd15136cdcf8d00001e0645200687c0486843d, 0x354e55b980c4e9190db17882084579a3294c538890c465284db70808e1268848a7195c70323f21fac51e63dcae5c4b1a077e3b854e171c0007be00b66b4bc740043e29e03c520d01ef12a21c3d8725d9b0c829311da32211, 0x7e43f5b03ccdb4f71eff12d80f9352ece3f48df8f29dd3644ac2ac3cb67db8f00087c290a89048e997646535a7fc78000a429e03e1f006024050de8d087b0e4bb4436c320a4c4761ef12b0e47f4fa5810bf0084be39e4c57, 0x3f3ad78f00000c6f40916042e6a9e4b95e39c7b402a82a335f8e0008aaaa011bdf5500005200f00c53c090d02ecd847be1ce386d62c1bdb2a7e21381487b0e621c829311da2527d2c00350bf0084be39e4c57354e55de864, 0xe3c0313a04a8c85e2264104228ca5314e65284e4d4e647c7e90d720d6bc68e171b8d6f71efb67abd8ed7dce60003489a0b2c07c800000601a85f80425f1cf262b9aa72ba9747f1f9cd0a5f7ce6000f71f26c0e3e0021f151, 0x22581b980c095192ad1b62f113108d07e4129b75b6713781945a0b1798ed69018a913008cf200000185243e03203ca7f1c37a0486843d8725da21b619052623b0f78951fe3661c0236553e96042fc01e4c57354e57402a8, 0x23c80a8eaa9184cec64883c04cc000a487c0640794f00c6a9cabc98ae85f8000d84be3a730fde3fa94debbdd9c8dfc938ef2ce7bcc812b2a8686843d8725da21b619052623b1fa0c8f31f96da7be239ee71c8ff1b07be1c, 0x7b9c7deff12d4bb390d799267a6d1f55a8b07e2c2b6052d96ccc80d0002900780629f0f80c9aa72af262ba17e0003612f8e9cc3f78fea537aef7672370243421ec392ed10db0c829311d8fd3dcd80191e63f2db4f7f8e61c, 0x1e07b9960000ed9ddbc377dbe899800dadb55e30fd000f2409064001b12310120002900794f00cf262b9aa72b097c7217f25c01c779673c034b00124fb0e6cac431a05da1e8f76c320a4c47637b399de8647e43f5e66da, 0xdd6f3f897207ba58382776ef1defbcf210010a1db3bbe03c800000677c4cdfad5ae25de214160eedc70004e6df6fcaad00000dc00b0776df1debbef7c9cc000b01bd2c0003c0f8237a000b0160000580b0000f94583c2160, 0xd00f26313958d01907ebc8e43b0b88bc67eaf3f68edd777c8f92694d21011fc3c0d2dbb348edc75dc84003a38bf9f9e03fbdd7bb348babe48001d0ba6e45c8c003b6777a1f9100000c1907ec68355a01e4bcc7e5b6bbef1c, 0xdaa9252480029f0f8031983f109d1d9513f3c7a1caba81859a318e4212352ac4331a37de2d0000203446880002040078c3300012c14c0718d03242c471fc3fe19c5ae61cbc5fa032c288abc40c00054653f1e9afc78001aa, 0x932754c453203128ba44889b130568cc1d77f4808000204c49880000fdca42df7000fd9f1bd0dbd214002342e5090634471ba3fc71c0f1b82961517609a6bc050b40932760c862830a62299018940b20b0fc2a11a1246d6, 0x1f6000085f0aae3ec7d8001c68d06e8dc14b0a8bb0c609a5ca124471fe6bc050b40932760c862830a6229a33700e076b0b40005407e2342e5064b98c688e376120ff35e134bb062830b422882c82c38e078dc14b0a8050b4, 0x20b0ec940008364f89f00080e7709f00087c290030c814f030b30dfbcda9555f0fe204a0000078e62fc6ca342e50905f1284931a0718dd1b8294634471ffdcafb93127db06316c42022d07da6349c962ac0d900012c800fb, 0x562ae8719721f88d06c8b8a6c5ccbb42a8a2728bcd0e3a027a0b4940928c995b098e127568453189128ba26bde84a0b702ee2e62009b30bcd995a19280010f8a78198723f0b9c4c563b69db70072a4a0de40eb29a949f1c7, 0x4c6000078a487d0c13e8a5e2ca7f8b9dc49c000030a4033c641752e27914b699dc0010f8a781901e2900339535403790c680c83f5db7007c4f2791e9be22f31efeda7e5c49f87078b413c2419814a7e3493c88c515e1cb53, 0x8fed1d68b6149d35f87001002003570a53f091a091af1861354ac3d8ba65cd8d3a4c6ca94b416928dba1fa928d353e3b44486402e25458337028890c200270800800d5c6bd4a99736314e40b6e89e7d8bb9c381112800910, 0xabd0cd272921cce000000ecaea480019e2f493aaf4334c60000764849c000e133476569494000d0fa15d900b00029007bc901bc85f1711798f7f6d3f2355c49f8692e0e192340fde47a6ddb7008aee54fc0a58b44a253c43, 0x8c515cd539576cf89ddf23e01c478969b798f7f6d3f27e1a4800b730186d8718ba5e6c0d3ec438fe046180d0c3912a3243d4e9040bc47929c8ca53408426311b73673df26a3800b250e026be1400200007c3e6a698f5aa75, 0x81c0021f00672b1a1d0ea583e39053c0a17e38e538c801903852998091168b30df8140005200f8d0e860f90972a9f4088d0c3935c841760166f03c88795d0280002b10e21c001ba377b580580014803c068641fbc86343c9, 0x1eed86254829311da3a80c8c955e08178422539194a6810311b73673df1c09440a000290078d01ef12b0e4304fae55b980c4e9190db4102f0bcd8194e464e0109c9aaae001cac5a8ea7723a80072a38e538d9019038b745a, 0xd28e8e3a80081cfb36e67e75cecb73e947cb038006e6d12f65d5c5fdb9b9df440e000290a780f002034320fd791c86343c98c46a9cabcc7bfb6b816e679fc49f8707d24efb3fba183fa960540e4fb0e621c7f1a1870bb43d, 0x35400377ef0ddcf6006800792004d500de22f3dfaedd002000d500de42f31efbf2db40340000101a1907ebc8e431a1e4c628ae6a9cac0ad85c45e33cfda3b75f7bc3d1ee860768a8ebb9b44bd98bfb71f41aa000fb1f2e7e, 0xd28ff9fcbd27a9a474b6d174b95c00006002015f77c18d103b716dd2c0f6ddf776aaf920006fbef155c0000600a52f406e18ab1d40078a8143f75940e000f69ecef1814003c541c00a6abc80050006abc6f8e354003c578f, 0xf41e7b87000366f25e7bb1d5fa5de8eaf001e2bcceafd5e003e080d8d1e6bce6f0001dcbc8795f6de47ca6ef00104777411001f07e1eee00001800c0ef8302b593c800afba343cf807bc7796487c4eec99f23d01b71d6e90, 0xc90ec73fea0d2ef0ddf3ad7aef476e707d61c522f3b87f1b6b2400000df06056b28d103802bb6e47c0350697296eb7786f17afc3800006e01f0402c11815bc75842c35506b593c7ddfb05cf3dbde1abf7dfa1ecdc3b78000, 0xc583bb64800106df1be3001039cabcf00106dfb3cc00001800fc101a0160740a858fbb593c88eb922013ccde3ac1e7bb178da5debbd1da317b2bc04002003b3709cae00003001814015f7475f83aca1646881c0372bf0e, 0xe27c840000f1490f80c80c1c78702544c1a05d85d46402228f8cf2100053ca4a6e971c640002b14628c0045ee2dc5c00702e06f9df2f14e2c001cac75e20000037c18d0f31e7c0a8ebac9d8f23dc5b75f1e4877d55e3a800, 0x2ec24792f260010f80c94f01838f0e04a8982ea320112689725af250010f80c80f148018a780c1c6340bb06e0238702544c21e2ea3223e799c436f3e3e43c00489344b92d790800056244488007c7c5f813e7e43c2defc28, 0x1a05d837011c3812a2610f1751911f700e4dc5f81703e33b01d0f287bf0a389f28001c2f63727e50001dbbb97cef9768f2700003c5243e03203071e1c09513068176175190088a0e33c64000471402800000f148030718d0, 0xe55ca796719e4200395ec11edcb000006d31a01e672b00001800beedbdca80014f87c064078a400d0b39080c1c6340bb06e0238702544c21e2ea3223ee5052dedec1e523db8cf28001d9b8572900053e1f01901e290060e3, 0x1edcb80000629685c7b6c1e5a000a7c3e03203c5200601838c681760dc0470e04a89843c5d46447cf33885f7dbdc01f3f26e05cb00076be17ca00014f87c064078a4858030718d02ec1b808e1c095130878ba8c88fb90f28, 0xe4dc0d3ec4a82053a047023c51fcbc4a66ab155f70018870f63ca321891c1b99b66a7125ced957683db41e7ed6eb6f97a692892daa203f50a62ec0a0416553b9800080e62cc580007a0ff8383f0019ff6ebaae5e0034c6c1, 0x4fa0446843dc382ea324108f3128bc2321891c02544c8d85d9b0d9596a07ea1ad8c871ed0fd4ae680005201901f0f80314f0182ea3223e1c60470e04a89843c681760dd0b390f66e33b01d0c6885bca3e0f2ce5bcbb95700, 0x36cd4e24ed1d6fcd4971172655ac1717f4f25c107593e6c0021f01901e53c030a4755cbc060e31a05d837011c3812a2610f1751911f4436c320a4c7344b20ba3bd2ebd5148cf968a69cd40043e03203c5214f01838e21c7f, 0xe5dc0000b1b7ddcab93702e06d54f13dfe4ef9786730d51cd9e42e790fcd497132ad60b876170b6f2382d1c2991c840000f1490f8a78198d1f079600c1c60470e04a89843c5d46447c3413a17846484e4d44a82053a04373, 0xe42000078a401838c68176e010a047725e4c000a7c3e00c03c5201901838c681760dc0470e04a89843c5d46447c9d0bc23242726a2541029d02221b619051fe5339d8609f5b99b6859c8616f66e33b03943a18d1f079672d, 0x8e1299b714e811b576b4a1e6c00003001367cc00000f1490f80c94f01838f0e04a898340bb0ba8c80444e1454d52df9680029f0f80c80f148030718d02ec1b808e1c095130878ba8c88fb90f11e25c9bc81aa84b1a362ba1, 0xe6cb9c060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c86247094cdb8a74088d85d9b0d95942cfb6863d808531a2ccbc8209f9c80075ae935c73700003c5200c1c710e3fa7d0223421ee1c175192084798945e1190c4, 0x8c88f871811c3812a2610f1a05d837721e5b15ca5bb4803a5b2442c6e66d9d0f36f83097c7217bef06b94ec1ddfc65dabbd73db7aabf99f34ec579f9ce6fe7b823ddcf8fc39ceb8797bb1330982812db9c80014803db99b6, 0x77ab9de3eded9eec579c04d71b41a4bcbc7acbed299fcc4e239d704dce23b92f3900003c5200c1c710e3fa7d0223421ee1c175192084798945e1190c48e1299b73ba6719739d000200e21c40001490f80c80601e53c060ba, 0x8d1b21dabbddbdce8000a487c064a780601e0305d46447c38c08e1c095130878d02ec1bb90f2d8ae52dda4438fe9f61ec108f3128bc2321891c25336e29d021b0c826e66da009ef6cda5b9cc68d79b1fe0a17e33b21d43b5, 0x6e66d9a984a8931fe1ec6c9904b45dd5ea3e9db9f0000204b49680001e2921f01929e03071e1c0951306817617519008a661305025b73d00001b6f3bddaae91e0e7cefbcef82778ef3def9e000dabb59dbf3b00001a2bf30, 0x87d9f34a00c1c63413a61c175190bc23242726a3fca682712a0814e6e66d9a984a8930f6364c1e7e4b49bd19cfc9d9343f9ac95134b30de80000080b1e7e0000c80f1490f8060e31a09d30e0ba8c85e11921393512a0814e, 0xe7e4b5fcd19d2ca6d3b26dac95454518f2e083ac7f4100106c98931000064078a487c018060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c86247029c12a2639db2a22660f40867cfc69e340ee35700740000064078a4, 0x645200601f0f8a7f2de7515f98713c9052e1600c1c63413a61c175190bc23242726a2541029d021b99b66a612a24c7f87b1b0bb27de78f8d81bb5e53b576b3a47727374a67c782eff83f3de7dd037e8917db3073f131, 0xa3e62cb3a76a89d000004ba835040040730e61c000102724e40000f148030718d02ec23b92f2500003c5243e03253c0300c1751911f0e30238702544c21e340bb06ee43cb62bf30e27ce4a5bb4e74e87a0ec1798f8f6f73a, 0x79351da480072b235e49cf247509e480009750aa100076fc137f778ef2effbdf7de82000078a487c06403648aae030718d04e98705d4642f08c909c4a82053a0437336cd4c254498ff0f63667ce813239f12d2722ecc3d41, 0xe4bc13a03e5693b43637416920021f0a401e53c0cb7336d0397980c1c710e3fa7d0223421ee1c175192084798945e1190c48e1299b714e81012a261766c29d2caf3b6a8f95f59e25cfb43a0eb87b2d26da63d8e45790e8cc, 0x67cee73e73e782efc20f07e7bb7448bed9839f898f3f25afe68ce965369d936d64ab8a291620ec12d240004bab9570000068ae52f9be48692ef76abc1cf9df79df04ef1de7bdb4900001a2b94be6fa5398713c9155f9eedd, 0x1e2921f14f0182ea3223e1c60470e04a89843c681760ddc8796c578589d0bc23242726a21c7f4fb0f608479894312384a629cdccdb3538931b1ced95296ed398713e73ce9d8f10e53b078cba8e6fa51a4b0376b1a36aed6, 0xdbbcf771719e069f62541029d023811e28fe5e25344387b1e5190c48e0d53e6721e5a9d35eec6e58f95d0ed0e76ef79ce98d5000601eeae6a4c817270d2dafdd2f3a000ed1d0683e7200380725e05c99eff13e4c0000c806, 0xb024c902734e680020db10620000078a487c064a780c1751911f0e30238702544c21e340bb06ee43cb5a4f26e01c962bc2ce2fc09dcf3ae7400007c3e03253c030a40182ea3223e1c60470e04a89843c681760dcd2780725, 0x1f0f80314f0182ea3223e1c60470e04a89843c681760dcd2780725dbbcf7757034fb12a0814e811c08f147f2f129a21c3d8f28c8624706a9f31b99b66a71253a39db2aed341e7ed2cb6d349444e15125b28562062c1fd46, 0x22a4540000601f0f8a78a40320305d46447c38c08e1c095130878d02ec1bb90f2d8afb05f7001693c0392f03e04f9768a7d895040a74083c51fcbc4a68870f63ca321891c1aa274e6a4549902e2e123a1d9ba22a00052019, 0x8c904008e98799c1c831484da9539a00000d00df7106e0e6e80000f1490f80c94f00dce8060ba8c88f871811c3812a2610f1a05d837349e01c976ef3ddc5c8796f268af0b38bf03e05af76372c7cbb0400c037ddbab9a6a8, 0x385299b7355b3e6e80000f1490f80c94f00c0305d46447c38c08e1c095130878d02ec1bb90f2d693c9b807258af0b38bf19f99c0f816dde7bce88abb7daee87681bae69b05da3cccfdc1dfa10622a000030a401838f0e0ba, 0x2f129a21c3d8f28c8624706a9f31b73619050c2cab7336ced19ae83b3eb6ccfd46cb88b1c662ee6a000078a401838e21c7f4fa0446843dc382ea324108f3128bc2321891c0a740894cec99a1bae680005200f8fe9f4fb1e2, 0xe4bc0d3ec4a82053a047023c51fcbc4a68870f63ca321891c1aa7cc6dcd86413b466bcd6cfc771b6530cfe64e6a0005243e03203ca7b490182ea3223e1c60470e04a89843c681760ddc0392f034fb12a0814e811c08f147f, 0x645c43966f3d29af5dcbb7d6ee8768734e6ba4b9ec038bef55fdedce580034973a8bef55fdedce7a00003698799a8b494017e7af76e3b779baeb9d00001e2921f01929ed24060ba8c88f871811c3812a2610f1a05d837700, 0xd51b1b9a3a1991b407c0bba3ea6e934a80a5d0000694d7bcd22fea8d24f55fdedce7c0005243e03253c0300f22aea80680c1751911f0e30238702544c21e340bb06ee43cb5a4f26e01c962bc2ce2fc67e6703e04dccdb3cc, 0x9904e6b04c40453100000f148064a780687dcb08abaa0182ea3223e1c60470e04a89843c681760ddc8796b49e4dc0392c57859c5f8cfcce07c093a17846484e2541029cdccdb353892e761869800300df7539de7cf9f2f27, 0x8ba8462317883084e2548929d0c22044f0bc109b3d269a02efa200087c064031e539fd0857ca46d2467a180003201a1f58eb2eaa7a100080e794f280001e2900300c1c63413a61c175190bc23242726a2541029d1fe1ec6c, 0x934db9b0c826a7126364307cbc9f633a1e77b439cec1806c6df7539d2dba9fccc4e68cd74ad9f33e6e32e7436f43c9c4db7c5ab917081a4f5d12aecf723b3100001632e40cd7a954e8371394648870f47117605f20832c76, 0x3260005243e03253c078066e66dba03490182ea3223e1c60470e04a89843c681760ddc0392fcc769a0d6de7e22aec7963aa01bc8796f268af0b38bf19e069f62541029d023811e28fe5e25344387b1e5190c48e0d513a213, 0x811c08f147f2f129a21c3d8f28c8624706a9f3390f2d8af0b1b73619051b21837336dc5f93115755cb3a03b4763a0d6dcc4d29af59abb976f67f5bed133e6e5d0f35cb9ced881936003caa055d22a0020d99332600203993, 0x951306817617519008a3e21e1bb90f2d8aed2780725e05c0fe6115e55cadda683373b05d43a0e7645400006799c436f1b90002921f14f01e0180cb490182ea3223e1c60470e04a89843c681760ddc0392f034fb12a0814e, 0xde2f639a80000dcb000f2adbd189deec41faf239600037307f4c3b4750e836aba46933136f73c7839233e700e77c0dee721d8b0b3960007b9d9b603e4e42001d4c0e9880034f713d39005a480001e2921f01929e03071e1c, 0x2900794ff831a00680c1c62e8684642ec9212887910942684800053426848007a2f5b2bf4400001800805366fbb6f455dc3cd78042cf831a006e977a2f5a2f657805a81d9e7ee2cedb6aed6745a85e6bf3ddbd00006f2, 0x2e43f11a4a72e65da152a18985e7a388fa3730c597460000ac387470002900c80f76613c529f8e07c0a2aa7d8730c0681b5666b447bb61895160dd41781053a2df453363814b2de60d57fa3000e05c0c9af450001322dc5b, 0xf83c0b81f3ba12660fc005859c5c06f44006ee5dbeb1e4fa51d9c5f7abb4753f4619029fa40d03743de0444a221d240043e2e43f11a4a7a6c5d965f47a4581c21f4800106d65acb00053e1f01901e29027848e07c0b80746, 0x3c520d01ef129d90c82206ea04749001f079dbe77cbc9f546b0aacf4f5fd5600001800805366fbb6f455dc3cd61600df83d0201be2cffc0b81bdfe77d13a4ebdd60f95ec3d3d4fac75fd53e800021f00f14915770f35, 0x58ce5dc3344aac0005200f76413c529f8e07c0a2aa7d8871fc088d036ab461e8f76c312a2c749e947d8dd2325872999a0c48f31c0dd000148064078d01ef12a184394faecb8145582f0222df4529c66c7029660cb76aff4a, 0x1fd0000805366fbb6f455dc3cd7e08038591a006e7fe05c0f8bbdfe76f45df509d2fc1c52c03aadaf74a3b78bfac5eabd8d4eecb3f3fe37438cb90fc4688ce53a02a6c5da151ca2f3438e84940928c995c7093ab4229ab3, 0x74dd000000601a004029b37ddb7a2aee1e6b0b2ab3aa9baf47807c18d0ed9f16c0dbe0000300100a6cdf76de8abb879af00859f063400de81559db3e2dabb5b60744805a81d1692d42f35f9ee0cfdcedd66dfaac000030a4, 0x912538bc41842629a1d0618891304f9454d52e84f80000c004068057dc6cf6f455dc3cd6ab3aa75f9fb6ff02e06f7fa4c03795a7aab000f83cec06f3500b0b1d54dd7a3b7b85f277cbac3863d87a7bb7a03f3e920034b6bf, 0xdbc03071e1c0951306817617519008c438d00483ca4823f43f9189fe230a38e3f2c91bf36fbdde09de3bcf7be380037e77ddbe0022bf1213e27c0001632e40cd7a954e83713944a8c910e1e8e22ec0be410658ed17508c46, 0x8f25e1190c48e1299b7176251ab9da07166bc74ab74be4bd340078a370e8082109378ea65274b0000ac3887100003c5214f8ae004060ba8c838c68443852fd687eddd6ef2ba500001e2921f01929e6e48af2cd83caa2b801, 0x6e66d9a984a8931306817602310f8e425f1c85f8074a7b823a35f126cefc9db6b7a0fd373e68c7bbba1e5eeb1365013374ee380009a25c97dd380000f148064060e34fa3405d44ac391920814e8107bc8ac1f8871fc08c3d, 0xd6fc70000a401fc70dc915e59b07954628ae03071c7fc382ea3217894cf738fc6bd8bc4b52f146ceed3a6e96d47013a80000243f7a500087c0645200f00c53cdc915e59b07954628ae0076f55601838e3fe1c175190bc4a6, 0x1c71ff0e0ba8c85e25336e1a112a0814e8105d93ec29e05c0daa9e279554b6ebf5d1fc1dda071cfcffb46335b3e55ba5f2dea000003115373cb360801aadcab6f457e39d2a12f8e42fe4b8038eea1e5a14b9e7ebb75e5799, 0xaade3bc938ef2ce7b8e45500203071c438fe9f4088d087b8705d4648211e625178464312384a66dc53a04702e07d41aa9e2f33bcfa8bb9d68f61a41d5b69d4000799d6fd44000a401e06612d56f1d15f8e455e004560f80c, 0x2edb0364f27d29cd3573b40e2cd6cf956e97c67aa0007c4f9360753001c038e74aea0f8ba96c07d5d48000a401fd2a31457e38454060e38ff8705d4642f1299f171f8d7c4b52f146ceed3a6e96d47013a900001e29003425, 0x148064060e34fa3405d44ac391920814e81078a3f97894dc71aa91583edb8bb734d5ced038b35b3e55ba5f2deac0034f69c768ecb5775500003c5201901838d3e8d017512b0e46482053a041e28fe5e25371c6aa4560fb6e, 0xeb00000764dc9a000078a487c030718d04e98705d4642f08c909c9a895040a737336cd4fabd644ea5eb5af570002900c80faac004060e31a09d30e0ba8c85e11921393512a0814e21335c821b8379342b5ca4037d5c0000f, 0x859377a9f027bfc0df737336cc6e2ac1f01838f0e04a898340bb011ea900e9cf5528bd5b4a3e7e4fd5dda758ea80005200f0324560f80c1c63413a61c175190bc23242726a2541029c5d9b99b60e2b6e640e4e97935159ab, 0x3203c5243e01838c68274c382ea3217846484e4d44a820539b99b66a612a24b9d861320720a749d47c2b2b5a33d5000006ea5cc10bf4aea40038e115e01d4a164ddea7c0b81f54e77d48000a487c06407806e39c008af52, 0x77fde1ee3efdfbd539b3f1e1b9f89bf57abc39053a4e71793f0d28deb00000764fc9e0020db8b7160008038b716000078a401838e21c7f4fa0446843dc382ea324108f3128bc2321891c25336e29d022021f36d56c3ab800, 0xe05c0f9df580002900c80f87db14060e3c3812a260118ae514681761383f76247f175190bc4a6dad10d3ec3d8211e6252321891c36ab3d29d020e6f52e384560fa74427269b99b6c90f8d81e98d82ed038adb772e933e685, 0xb23d740043e03203c5200c1c6340bb4436c320a4c61c0951305d44a86004431deeeb7d700046823e3ab6b75b001f0406c688fcedbad47e001e2b59f5a001c0381f1fd3fc4dda69ecfcd25f9ba2cfbd6400457d8bd63803dc, 0x7c9b00060ba8c897071c7fc385e2536d68869f4088d087b0423cc4a464312386d567a53a041cd8d0db8bb3619051b2caf251c9d75c565cb7ed3d70e41eba0000794f87c0663437336cd4c060e3c3812a24f5cb827f94518f, 0x83e5da21b619052623f97894cdccdb3530951262627486004780455eb3cef8116fe3e4d12e3e4d3fc4e3f6c07681c56dcc4d3cd24a3a6d748cd7ae95647055031f5c3b7d6c56b82c3b6455775b000290a780f6e66db60b22, 0xf0fd8baf000ec3d8faf000ebbd740041bec9d740041bf0dd70001bdf0a6f4001bd37a000de9bd001d70def7537a003c0f83eb8000a780f1480661f115eb10b26eed601838c680ba8958723241029d0213eed539b1a3a971c, 0x8600942d564c9a393b000008e094128007defdf9775f0002900780c1c71ff0e0ba8c85e2536d68869f4088d087b0423cc4a464312386d567a53a041cd1fbcdbb5f0deafd780075debdd740041bf11d780075debdd740075e, 0x37bb05da0715b7d71dcba4ebad273e685f130b790bbfebda53abf0debfbf7aa0f828a2eca38d7e5d82b358a02929b8ff0ad0a52ecde800ec1d53aa00001e290060e31a09d30e0ba8c85e11921393512a0814e8ff0f63639d, 0x769d5000698d82e83050000322900300f87c53fa971c22b07c060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c86247094cdb8a74086e66d9a984a893130bb39d861656346d5dac3f4e6b3deb10b26ef5b2c0f8d8194b, 0x83fd4b055f7e3803071e1c0951306817617519008f027cfa8f4a75beb8270a2a6a76fd7767f6000003c5201929f870b9c4c1a05d8088a34dc5265ff5d000f7deeecbeb80021476be250b61675b000f71f56c0eb00034fb49, 0x457a975437bf060fe0abefc73ac760e07d800000f1490f80c94f37bf048ac1fea582afbf1c01838f0e04a898340bb0ba8c8047ac702ec0f9ddcea3d29b3fad8a02929b84e1454d52ffb000001e2921f01929e6f7e0915, 0x1838f0e700e39d63b169f768340bb0711231545d4642f1d813ec4a82053a0467ee27a79f9e7d384550edc436c3208d3a6d28f1fe53335740faa4c36e4e8d55f3e5cd9e391b87259588e02ddeeec6001f56c076cef364762, 0xc382ea324108f3128bc2321891c25336e4e884ca737336cd4c2544973b6542087e9ab234768af213d92b1e23ce2a29532b866ed3f04f6500003b11e2300005e178ce8f67e22604aec8000078a437bf048ac1fea582afbf03, 0x6c32082544c0236553ef031224d1f5758ec515f49e9fe26ed038adb740cd73f69ed9051df9edbcfaf34e13ab2a869cedf63ecb2b072104cb94f1a8b372ff907b18000974f29e00001e2900cc3e01838e21c7f4fa0446843d]
private def c_0_4 : List Nat := [0x1c71ff0e0ba8c85e25336e886340bb36190565472104e9618caa21d34e76f2e53c69e5ff20f670010f85200f0326f7e091583fd4b055f7e01d838e455e20dccdb32201838e3fe1c175190bc4a66dc3422541029d02221976, 0x826db8a746c2ecd86cab7336dd95a423d97923476d63ce2c359bb4f5c39058680014803e1f00640434109c9a2ed10db0c82930d4d86aedbb7529342091da2beba6260eec340000f14853c0cba0f8382afbf006e66d99100c, 0x94c12a260114fa2449a25c7d5d63b1457d27a7f89bb40e2b6dd0335cfda7b641474dbd9f929562a869cedcac61a7898680001e291f9eed0182e9ce87e79b12871e1c8c9040a3c438fe9f4088d087b1e4bc2321891c13a4a6, 0xe5bc2fadf6500170aa3477ce2000062731c66bc682744e4e74bb43011c15b81d740010f80c8a400c53c07f6337bf048ac1fea582afbf00ec1c722af106e66d9913cc01838c680ba8958723241029d022219766c320a3f978, 0x3253f8e11583e03071c7fc382ea3217894cdb86844a82053a044432ecd86414304fadccdb75237bf0705322bef15780760ec6c37813553c4f9f9a6ae7681c56db35b3e558cff4bcb95d0794b5ce296749ea4ecb018de800, 0x1c6340bb071769097e0f8ee38f8e2a9158871fd3e81187b8705d4648211e625178464312384a66dc53a044ddd27a921640580da8d9ab0d2add4b81703853d5bab0003ed37749c2c7b9c4b88f1dea400392f6561a0005200f, 0x87dd58deba86e66d88ac1f5b6030718d02ec1c5da71c7c715591274c382ea3217846484e4d44a82053a0447f94ce753ef02e06d54f13e74805534a566119d72463b70e748694a9aa5200071b6e48086ecfa4000003c5200c, 0x14853e1f006f83c41b99b6644f30de91583e030718d02ed10db0c82930d4f0e04a892dc8735ec40093f0eaa9ec189ae2b43ec6001b6b6f02c65c8185e35ea561ec302ed10c17c828811b0710658ec9e53d468ec00005200f, 0x6c320a4c44a82053a0439d861d96b36948eef7fb59d9c9fd5216b721ccf72165ececfc4927a4d4577b42d1d9001c4789401ece00007c3e0322938000c17512871e1c8c9040a704a898340bb011e045bc9a4c1eca0000c80f, 0x4e89ca324438cb0f61c9766c320a4c476423118bc23242726a2541029d0221843494d65719355446a4ae315eed0000078a429fc40debb6d6fc71f1c5501838f0e0ba8c85e068176122551b99b66444560fa7446484e4d443, 0x14853e1f01900c6f5d43b4f83c71f1c55e20f308ac1f01838c68176886d86414988ff8705d4642f1299b737336cd4c2544987b1b2cae5c6e439af620043f7fb0ea83553da2cbe26557da00037336c60cd180c1c69ccd78d0, 0x6451fd3e81187b0423cc4a464312384a66dc53a0439d861654ecb35ed0d3f174778dd2b42e769e3bdabb4000d29c2f5ebe23b768c6c538958e9020ec173af8e9d70087e786a7f6a00012e9c538001c31f13dce27da40000f, 0xe20c8a3fe1c175190bc4a66dc8ea94bb6d6fd8fb43e780adafb2b35b4f8ba3752900003c5243e0326f5d47560182ea3223ae214a5db6b7ec638e218d02ecd864161c7681c78e3e38aa5e04895434efa9b99b622b07d6dfc1, 0x4da5212411f0c6c340000f149d58060e31a05d838bb4e38f8e2ac7fc382ea3217894cdba2541029d0213ed29e4bc67817036aaf9cf130db3fc999ae94a520005200feac6f5d437336c4560fadb01838c681760e2ed38e3e3, 0x29e2908aeaee38f8e2a80c1c78702544c17519008f02e06f9f9a6947bfd53ad9454d49529480001f0f80c94f149c71f19bd22a03071e1c0951305d464820340bb0117681c5d4756a5255b92f19e04f9d86e9ee4c46f85ec8, 0xc3812a24c4c8ff0f6360ba8c912a18011a524d12e7250a3c9904756a879c5324ddd270b1ee2605f7c4ae0d451f34a40000f1490f80c80c1c6340bb4436c320a4c37336cd4d3a97a8e3d58000061491483bde6e4c0021f019, 0x3c52115d5dc722a80c1c710e3fa7d0223421ee1c175192084798945e1190c48e1299b714e811d4b49f02e07cd3ab000d4ba8f52405d260021f01914803c0314f22af3347b7336cc8a0f80c1c6340bb4436c320a4c353, 0x930dccdb353686e171377a0000640343e8e397651f750002900780c1c71ff0e0ba8c85e25336e8609f72e59fed069bb50000189cc71c4335e3413a2728c91961ec392ecd86414988ec846231a734bc0fb400080e400d29a5, 0xd014419756ed4d541db4fe05dd5de29a53fd393ae2eef80000c80f14801a1f14ff82030718d02ed10db0c829318705d4642f08c82544c022dccdb35370b877bd491c688244b74ee9c000078a400c030718d02ed10db0c82, 0x53e9d6c762e347d3b0e853e9c000e39bb2a9df8000a401e01a1f71c7c7154060ba8c8c3694a41cfc38f0e15622af3347eaef83c41b99b66446f60fc438fe9f4088d087b0423cc4a2f08c8624702ecd864149894ce76cab53, 0x6aa78acff4e001c40def1c778edb5bf63ec60005200f00d0f80cf1c7c6c34060ba8c838f0e5292ac907ab77c8ab9f88abccd1ff078837336cc88dec1f1a05da21b619052623f97894d655a9f6a6aa0eda7f02eeaef3bf29a, 0x73d21e14f127787bcecd384ea2f2c51d900003c5214f37bc70060ba8c838c68443a1f549e5751772f2243c87000290079bd0182ea3230da528e9208e3c3855b8e3e38ab1fcbc4a66dc3422541029d0213ef56e9dd8f81703, 0x33f04dc1bc948c340000f14801a1f01984bf07c771c7c7c41e61bd22b07c060e31a02ea2561c8c9040a74088fe5e25337336cd4c254498989d13eb0dd1f4a4ab241475df3a721becba4df3e94ed6f7faa42d859e49c7796, 0xd5d9f56db357fd93f46343c2b4a54364a00003b255290002900780687d07c060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c8624702ecd864149894cdb8a7408b2adccdb353ed5d49a7f75cbab6e51ab0c5ddea43800, 0x49d21c0043e14806407806e38f9c060e38ff8705d4642f1299aa8d02ec244debbc7c7156080112279f88411583e424538e4e20dccdb3224e88c909c9a8869f61ec798943123814e810d4c254498d9dfa521bced4550651e2, 0xd0f8079bd01838c089d92118705d46482044fe091583e424538e4e38f8e2af106e66d9913cc1a09d0bc23242726a21c7f4fb0f63cc4a1891c0bb361905299a984a8931b1de09161b21c656ae0e2b6d9ae4a2a9464d3a83, 0x1c69f4680ba8958723241029d023819e27cf1fcbc4a66aa6f4089d921044fe091583e42472455e20dccdb3224e88c909c9a8870f63c8c48e05d9ceb0ded432b570715b6cd4aa6a3d2993c4675c8ee1cddbcd2c940000c8a4, 0x751af7573dfe69d53add0f90e0005200f87dc71f1c556e66d9911bd22b07c060e31a09d30e0ba8c85e11921393512a0814e022764720a721121f817037cf929dcf395cfabab6f348ef2330d1d900029007f1c7c721f8100c, 0x8c91312426e23e5265df4e00003c5214fe046f78e00c175190718d0886f7e14713eb743f8800001e290a7f0237bc708a80c175190718d0887a51eff54eb743f2500001e290a7f03e05c722a9bd22a0305d4641c634221bb9, 0x1486f78e11501838f0e04a8982ea3241089434008c437c7154ecc6849047ddb702e06f9e43e4ae69c43ab50fd3bd54a3c034da18cec80001e290060e31a05d8de87922b870088bae23c2e160a39bbd3bab00087c064a784a, 0x316c509e77c000064078061490f8a7915d1f07c060e31a09d30e0ba8c85e1192139345da21b619052622541029cdccdb353095124ab19f2f59347c756ac979853a08c2dd8c00100723d5800698d82ea34e80001f0f80c94f, 0xd3af7df646876c4560f80c1c63413a61c175190bc23242726a219766c320a2541029c12a2647f87b1b1b99b66a6ee5d46c2d4bab9f73db637c0f9a69cec735f476b54eb5907c13925d937be55d6e4c0171e53efe00003061, 0x23f10e3fa7d1a10f63cc4a2f08c862470d5da3c653beed5b74059c021d293c080001838e86f11f000000b1972066bd4aa741b89ca3243d2ed10c17c820cb1762b89c4d543686800053436868000322921f00601fc70de9d9, 0x307c6827446484e4d4432ecd864144a8205382544c87b1b1b99b66a6fb9edb1bf03c0f9a69cec7a3b5aa75ac83e09c92ec9bdf2aeb72600b8729f8100003c5243e03203071e1c175192080112264560f8e437a12a26468, 0x8948c8624706dc53a0439db2bc0e43e4ae2078b60f34d7a006ab6ae76eed19aebab3e6ecde4a40724aeda0390011ec1ccae0720000c8a487c01807915d5c76752f7fe386f74ebdf01838e3fe1c175190bc4a66aafb2343b6, 0x2f08c909c9a8871fd3e81187b0423cc4a1891c25336e29c12a2646c6e66dacf95419407eb213925d4d2ae98b8f60021f0a401e064060e38ff8705d4642f129b8e3557d86f42544c02247c681760f24560fc434fb0f608479, 0xc391920814e8111a1db1760f2923c03dbe06789b99b683fe056d871768c6fbfc7f2f1299aabec0951300891faac0053a23242726a21b619051eccf80b379936520f82135900580087c064078a400c030718d04e98705d464, 0x2724b8a3e4d456390f2d34016000078a487c064de80c1c78702544c02247c681760f29d05d4642f08c909c9a886d864139d86067cdde4d3563e02d4af8f60021f14f01e2900cf1c37a7674ebdf22ba70060e34fa3405d44a, 0x40802c0043e03253c078a400dc70dec6876c7674e80c1c6340bb079175191243dff00f6f81839e4ef953ec4ac39040a74083c4dccdb11583fe056d871768c6df604a8980448fa742f08c909c9ad3802f4ac7b2a8222680f8, 0x23e2ea322481a05d83c9d9d3b55800f1c22b07e21c7f4fb0f6084798945e1190c48e1299b714e810d864137336cd4e24c30b2afb1aabdfeffe01edf81e06ed0389e2016cd6cf95633e6ecde65c9495d0790af213d925ad7f, 0x94cdb8a7408250cd75747b0002900780c1c71ff0e0ba8c85e2534434fa0446843d8211e6252321891c1b314e8107bcdeb6e2ecd864139d861c74cf9bbcc43e42d4af072000078a487c064a79bd8d0ed8060e3c3812a26011, 0x83e030718d04e98705d4642f08c909c9a8871fd3e81187b0423cc4a1891c0a704a898e761837336dab86503270098d782d74575781313125d58c1900001e290060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c862470, 0x4562203f2d7abce00972d700003c5200c1c63413a61c175190bc23242726a2541029d57898937a6e5509f38000003c5200c1c63413a61c175190bc23242726a2541029c39084a4e9ab0cd6b80087c0645200fe6118a2bd56, 0xf29208fbb6017c0b24303e61de22bc6202427fc03be790e98f7b66df8fc1f96eddfaf2c1cc7b0641c56dad733e6ecde24e9490cc2b10998202c0043e03203c5200c1c63413a61c175190bc23242726a2541029c12a2639d, 0x951309a1762df55a0f9780e3d9484f4b9aa8ac3e8320010f85214f01e064de9d9d3b55800f1c22b07c060e31a09d30e0ba8c85e11921393510e3fa7d0230f6084798943123814e8105d9b0c8294c12a2639d860dccdb468, 0xed70b616712065aba4b71d2ac67f935e614ed0f6a0320010f8078a400c064de9d9d3bc71efe7c7e400405a178ab9f9ff6ede04f888ac02d3dd01fcf6b85b0b3893cb01838d3e8d017512b0e46482053a041ef778edb5b811, 0x1e0645243e00c6f4ece9de38f7f3e3f201685f813bc76db39f100c1c60470e04a8984d2017401a05d8b7c5522b07e21c7f4fb0f45d4648211e625178464312383619052625336e29d021b99b66a71253a39dcfda79fca68, 0xe80ef1db3e2d9cf901974ded3c4a0242ced70b763e9e74c0c80000f00c53c521d9e386f74e80b42ef7f813bc76db388a80c1c6340bb4436c320a4c61c17519208011cf8fc81911376890792e8f0a3c993202ebd51dc19000, 0xcbd1cba106800003c5201900c03071a7d1a02ea2561c8c9040a7408384e776d3abdda50c9e4dacbc794e40961241da7a876000ed1d96ae4c80005200f00c6f4ece9d01685f8e11501838e3fe1c175190bc4a67bf009b3f02, 0x1e2921f00c1c63413a61c175190bc232426e7691d260d62ee5626800029007c3e00c4560f9bd3b3a76ab37336cd4c1900b42fc0a35bee01838e6beb553fc71de0d02ec5be2a801886d8641498c382ea321780a61a275f7e, 0x8958723241029d0208aeae38476752f1c37ba7405a178aa9933f032aac0060fa742f08c90984a8985d9ce8116e66d9a9f022deef09a3b68d7b5f5bbee745a3e6bec6d6aa694f8767fdbb5d5868a461f435a68efdd0c34000, 0xd3a02d0bc5583e03071c438fe9f4088d087b8705d4648211e625178464312381766c320a4c4a66dc53a0437336cd4f52eae384cd034355e69daacff031c8dc9de3e27c93af859de0d00000c80f14801a1f00c1c69f4680ba, 0x66a6f5d437336c4560fadb1a05d838a64e387674e80b42f155b744a82053a044436c320a1ec6c8609f781703ea0d54f142cb3f374ab19fe966e32e5741e52d52ce7162064d80540aba1d80000f1480188aa64065c70de9d9, 0x36cd4c25449bd88f527a005ca3ec562d700106c7d8fb00003071d956e66d9a7b4dc7368cc9a6800003c520190ec030718d02ec1a03880b22b07c5d464c3855ba5f254b20005200f29e0180c80c1c71ff0e0ba8c85e253068, 0x175588ac1f1c710e3fa7d0223421ee1c8211e625178464312381766c320a4c4a66e66d9a984a893655b90e65af7b19ea4f40087efd8fb158b5c0001901e53c5243e01838c68176886d86414984e98705d4642f08c909b73, 0xd3a02d0bc55aac0048ac1f01838e3fe1c175190bc4a61a05d9b99b66a6990340715b6ea19a876122eda35f7ed9cfb98df434b29a3b50e45afc943400003203ca78a487c6f4060ba8c88e8343a83b3a740087676dadf6bece, 0x1a10f70e0ba8c90423cc4a2f08c8624702ecd864149894cdb8a7408095131ced95ed567c723720a239bb29e23bdc0fb43bc1224d1db46befdd4b92eb77dd5011d4c0bd80fd27a1fcdf7c1a18760002900300f065c70de9d9, 0x1a10f70e0ba8c90423cc4a2f08c86247094cdb8a74082ecd86cab7336c1d9aab4de059f1f146bea4fe58dbe469f91ad39930ec0021f00f03253c520060641a34a71c37a7674e80b42f156ab00122b07c060e38871fd3e811, 0x641a34a703e4e03071a7d1a02ea2561c8c9040a74083c44574e45583e9d0bc23242726a219766c3208723720a2550444c81f02eedbca84f2964000a400c03f8e1bd3b3a7405a178ab9f819068d28454060e38871fd3e811, 0x5ae4226b8ca0e2b6dd46952a99376885a1f01ce680730010f807b7336cd4d342755b7ad56b80001e290060e31a09d30e0ba8c85e11921393512a0814eac99347c2680002900300f87cdccdb1bd3b3a7405a17ea0c6f8e702, 0x5b7d94aa0e414e69d27519506964000a400c03c3b0320d1a538e1bd3b3a7405a178aa4560f80c1c63413a61c175190bc23242726a21c7f4fa0461ec108f31286247029d020bb39d860dccdb702e07d40f13e5e4efb98da59, 0x3c477bab67d9b8ff954e150ec000030a403203e1f00c1c60470e04a8984d068176e382443b06837a7674e80b42f1548ac1f4e82ea3217846484e4d4438fe9f61ec108f3128624706c3208a737336cd4e24c6c73b25b57071, 0x4eab6f5a8760002900780687c965b99b637a7674e8328d6c6df700c1c6340bb71c122ef03b00b42f1573f068d284560fa74c382ea3217846484e4d4438fe9f408c3d8211e6250c48e053a040a721135c650715b6553bf64d, 0x3b3a76ab001e384560f80c1c6340bb4436c320a4c37336cd4f0e04a8931305d464022ef0489344b8edb5b8761c8dc8288e696a8eaf624f4003ef0e8ac0ec0000343e01edccdb1bd3b3a741946b636fb83411583ed4c3b268, 0x534a7d3ab721cd876b22e71f16dc398001480180780c17519039a411c7872080112261a0191bd3b3a748ac1f886340bb361904dccdb46be4afb98d8515ae1d8001d937bc7039bbc76c1db670730000640794f1490f8059bd, 0x6402cde9d9d3afb98df634d1d2c3400014801a1f00f0641a34a1bd3b3a7405a17aac0078e11583e030718d04e98705d4642f08c909c9a2ed10db0c8293112a0814e022dccdb3530e644dda076e05c0fa87277dcc6f5aad7, 0x94c12a261760229f48af1c37a02f803e3d3a85f984688c40483ca4823ee9bc009f7bed9cf7839d0b1ec0580000c6f4ece9d01685c19068ea11ac058001480180781922b07db99b60e65e8060e3886340bb361905870cf868, 0x8e05d9b0c82931299b704a8996547dd3fc3123439ca4b7b1c83b0001b436f8a073000290060e3c382ea3241002253538d3f0d000286e9b072000033cc0640021f01901e2900314f01838c680ba8958723241029d0223f978, 0xa026f40000f87c0645200c1c76545d44ac3812a264438fe9f4088d087b192084792f08c8624700e611b4b4a66dc53a041288beecf5436a9a44540043e01e2900c80c1c710e3fa7d0223421ee1c175192084798945e1190c4, 0x3c5201900d0f8060e31a09d30e0ba8c85e1192136e66d9a9c8e14f35ec63f212b28d5852f12a0001589512a0005200f01838e3fe1c175190bc4a66ce02e2541029c340bb361887655b99b6c285ea65e3b0607640004c, 0x2f08c8624704e929a09b6e29d0202544c2ecd85ced95003d2a310126ce1e52411fa1ef201c89fd2e7bc346960ec9b8b8dbd08c1cc8af146d46f751cd204d2875d3cb0fc7644aadfc76868180c93bc0e4004ad9972e0b81de, 0x297cade67008abd8b817037cfaf74a70b772eddd9115d24e55f9ebadb8f34ec80001a0177142c7a31788a800768ecf500950003f5e40680010f80c8a401e53e340058ae02c060e38871fd3e8111a10f70e0ba8c90423cc4a, 0x8a57d11db800002900ca54a705a56b800148297e0a364777b138800d30f8f801d97ce93df5259e170b3b5c2d49e0022bbdce23c4a00a59001a61f3be38aa76781f5bd7ba5385bb222ae55dcf3a49e00003457e270044ae98, 0x997368d5f56a79798e41bb40e89abcd010002921f0a53f17a514a0abf33680043e1f02ec6b5f9996000030a414ba61e67264be952f48f890e00003019149a63e0b95798398ceb701c89c56b939278e023d80000caac52ed3, 0xdda3c28d01a020000314f149a61e67264c0952f48f8a02000a7c3e03201b4c7c172af30fc1988f740613a36476544fcccb1a94369c13c3cb1ec000a4f8241084ca2a1a0000c8a487c01a3d84f14a7e34c3cc90e410538c8, 0x928cae9780014803e1f14f032030718ba0223430e4642ec1292e4104822383744c2272d49a50d0000185243e01e0678170076d1a34c3ccd031ec060e317510c088d0c3912a3217609504120b6111d1308994e9044d24c4c1, 0x5a2d87881c42a51664a71c0000640343ed30e55e664aa70796c393cc69c40000a4032018919398564f369e4a00003c0c8a400c13c52e9879921e97c435a2d864119f5ae4e49e452da75d00000f1c68d119a022ecde0e5453, 0x9238e0c862830a6229b9f93a5407e1738a267ccf6ad73e0000314f01e06427848330294fc3cc84e7e91f0fc27f0e415014e9bdd6261c1ea00020f90fd59ab5d929d7c715741f4d00053c0784f090296ba1fa4788f87e439, 0x223130e550e0930e8540c993acae6d3998a64440043e03203f4c75009f4e82419814a704e244ca9f167a68a81930fd4b01192838d1a39f6565da154da8a6125ccc9dea40011982d8545d86304d32f11cb94241fe6bc16296, 0xd80ed9de468f82e575bd01765a8b5750d14a13e3df1cea1d4888a7d87310e3f811860340daad1029d3489b61898b0f691f03ed0e2040a98e36295f11100053c0c80f09066052bb2d5da88718fc4694bc5c5368885da15113, 0x85bdae80e89cfef9dfbec1e1ae81dcbe5dabc0de2960e0fdd9fc7789cc444003b349efb5f56c1740ef36aed67739f1f8bbf783b71d83aeddb404003b3769ab12780014803ca781900d0f8ece98798f8f8024fe04fa92ce97, 0xed00001589a134001d86de766ed1ef763db9a41fff6500093dd03b0dbcf160073bdb9ba1d7763000e9d27ba0760ea7593b000001b95a4fd83b2de63a5dbcec1d4fc1d65d48000063b2445da24f7662574bc01e25a8616766, 0xf22822c78062f8e13b2d9c099115f340c0de040000601ec518bc9462e0000c8c0598ab6261cc3e5393c000029e01a1f3a0783b55e2c041c65c87e23494e92537176854b115089a143477b476aefe00015869ed400026510, 0x49ee82343a776825600ea1e25a5dd9eb2ecba273e3e47f0f0772e85daaf45e2eecefe044680f7f03870bb4640941e4502484dd1308f949977d94000a401e01a1f47f1a10f6360f702310f4b9f814a120279b55a2ccdb0361, 0xd08583bb3b000001888bcc801b073f3bd78bb55e0ba4cf9a81ef1d9000018ec911e56ed127bb312ba5e00f12d430b3b342ded7d49d03b0dbcf3386f6575dbcf743d17cb9f1fc3c1dd9b55e291100029007c3e29e065d86de, 0x222fb5f567ed82ef36aba4773a833e3f1f040034b911e567676f3b0f8303a05468ea5acbb2933d13dfc006a0d58f79d4e7ef8303a053c3d65d94003add61bc5d23d7d83d4800006dbdcaf4bb95753a6e167297efbeeabbe4, 0x7d79f9ff6ecf09a59fcbd5d7bc35ee864000fc5e6ebde1af97c2000dc7b91f63ebe09e0c00395d83a63b2f65000e91d4ba8d59d940000676cea5d4684cfe581df776ef058000468d2e4460740aea5acbb2933d124cc00697, 0xd7aee5d16cbf0800360f0d748f97b5ebdeca0023477fd2e44499b95753b074deac7490b1d6ed5e52ef8b0064778f4783ce6dccff9f667e26600006b958d0f2032698ecaea527ba82c1ab36cbad77db8fc1e7f7b4ef375f04, 0xd13c0afbe48d83de1d24e67fd9fbc342cd85c4a00f86001a2794bd1dcde175ebf8e1af83456e7757e1800401e27c3616bf8ed7e14001117d99f9f9bfee27c4b50ce6859de216e48e07e135076b7cef9786f84001d95f3f6b, 0x8d04cf4c3e37d515781703cfcf9f9dbbee0efcf89f5bd7aee5dbecb266003bfe97f044cfc33e3e04455f39330000161600dd83ca5e8f5ae6af23597860004ce3477fd2fe19fbbbed8b0b394f177c64cc00697223c1f75784, 0x811dfc0004c9a734c003e44b3ca6161d900001899bcc3b3a6099800efe44499f84d31b05d03b58aba0c99800267097e0f8eeffa5c88be37d5157817038539f9f3c2ce2efdf83f847e7c4fadebda06edf65f84001dff4b911, 0x4683407bc4ac390c23fc394fa2803cb6186b010dac58efe730f94f93ec66e1c4081c0528a711052cb7592567f08000264f99f20021f0a401e065b0a341a03df0e1b58b14ea250114fa2803cc4ca9e47ca4c3f9a7250a7199, 0x5d9767c4800776eeb6b7880000185214f01f011dec687fef133e3a4dabe10bb1ca1a038c7e2024929ba4a492656c8d765d9f0e0005200f87c064a7a340f2280088d0c383dfc204a8c91312426e23e5265df8400003c52019, 0x77be0b4b9d9e08447b3c2ce5300750f0de270b7b5be5f0f9fbc4404f0d1a3c49761ee8d03c8a0f080470e6acd21a15d4f85dcaf4776781095192262484dc47ca4cbbf020005214f01e728680e31f880924a6e92924995b23, 0x73912ae2df62e88fcd09694ab6402229b113481678007911a202784f125dbc6000d43a45f03f3cfde1c00006d304cf3fec177be0b4b9d9e09d9e16401e27c3616f6b7cbe076abc17499f3c080000d0f80c94fd304cf3fec1, 0xd2e4cf3f9d9223a6360bbdf05c13b3c2ce53e07503a4dabaf7c3f8ce1af8343bc88d1c00bb42a394340bcd0e093e2437c161c65c87e23340492605c500182e29b26e929249668a50911c195b235d88ca4eacf59314c62399, 0x7491150778f3993914daaac080cd9ab2f9c2a594cca6384ca94a1f0b5b20638368f1e000158330660000cc3ea750b394c4ca9e5261fc948b27c2ce542177e3c0014f03292137173821130a691f97702c0000603253c078a4, 0x3ea7c0fb19b871022408c11c0442382966d0b77c99cc89847ca4cbbf22000a7c3eb5acb5186385367e988ce4a8d233c98001480661672929a51e5dd5c23e5a6265423e5e44000a429e03e16729023873c047f8729f760e98, 0x23e5261fc948b27d4f84b0a84687ca40b0010f8520193f10b3949cc3e5392464b01d9e52ae5422d3e540043e1f02ec6b5fcf28000078a40323407bc2ce520470e40b8b1193c044a8ff0f636430b2b0e53eec1d30e93c8ac3, 0x8ff1b2185954faf20fc1b5efed822c1ccf1f3e4fb19b871022408c1220382382966d0b77c9f9100003c5243e00c53c0c8d01ef20b0e4300236553eec177ba61d26d58d10b394c0b8c9160fc53a6c1e3fc89fe43be562654f, 0x791e1fc670d7c19fb43bff9ccb3d1a4356c21e45027d8720446861c9050f47bc988ed02fa777f3987ca7cf913e0b3c000a401e0180ca3486ad8760bbd8d1a61d26d50f30b3948a01a10f61cc829311da05811c39e007bc4a, 0x84be39dac1adbdbbf9bb9e7a3e67c6000d2e4cf3f9d9e01b074c78276be08002cfd83a6099e7fd2ee8205f82dbde04006c1d30ea5d0786816000030a401fd9e16729d2e4cf3f9d9d83a6088bbd8d1e0b82781d40e936aebd, 0xf087c3c8c59399252a7c3ff220005200f1a03de2547f4fb005f01f0d419f9192c394d3e5d23ad652311b7335d7a70a383f9b3fb69aa791001ca760e98e27c3616f84f08001e43a4f09daf5ef8400101cec1d8000e936afc1, 0x2d2294d5c2ce53a5fc89765a2728e80e31f88ce53a0246492137494924a62fb3235d914eecb9cf220021f00f033a5d67ec12679fdde6de817ab0889d9e09e1de404fa74123b3f003b10b394e984690d5b08791409f408f80, 0x5e6b9fcadf6a2a838c45dfc54a195a599f2e001c2c91ca3e540000eca39440000f03253e1f0a414bb04bb42a5a2728bcd0e0927407e4a782d1424ea324dcac5565c75a17da253852e8b96c69a08a0000a78a401fb05e4767, 0x75bbc0e7f918d1ad1e8c50468d845007c4fb0e63f8d036ad1d9e43d1ef16236797655164ccc813e0dbb89da985b863b2daeb66e15a734bcd31400041b69cd380000f14853c0343e033b78b484814a760d59e5859ca760c94, 0x76bab36f3a475bcdf5a3d1f220005200ff03ab167f67859ca74b933cfe767806c1d31e322800c1c62e8088d0c385d83c8a0e9dd94000a401fd9cb484f3f1a5c99e7f3b3c00ec1ab59f0b394ec1d30ef37df04dbd02f563a4, 0xcfe767c0eac75bbc360ba4859ca780765f23141b980c36c38c5d18f5e60446861c8c85d93a04a4dc5e05044c46452509c9af2f1a22800001e290718d02ed10db0c82931b043e0115cfe56fb26cb6e3b0d04b0f2e002343a0, 0x3c5243e0331b8d5c2ce53b05b980c36c38c5d18f5ce64d3e8111a187225464ca65d8254101d22803e44c29c5260456a9a47cca3f0d9a40005246e356294b4c45bedd94000a487c53c0c80fece6ad67f82dbda634b933, 0x6c320a4c5f6c548310600000d0f80c93ecbd28d5bd999a40020dab756e003c8f8c8a00005200fd83a63c0eac749d9e16729d2e6ae2846eecadcc061b61c62e8c79930223430e4642ec9d0b88a0b929b364cd20f91a3a7171, 0x4ddb79b99b65e7b043e74e8d0b9fcaa0ca843e0918bb28f7dbcbd68e269b0128aca4c8300000f149b06342e71c634109c9a8ff0f6366de5e6d4cc9cd2418e087c651ab868074a6cad52bf63025418000078a41c6340bb443, 0x73de65e8eeb7f33e4fb19b871022408c11c11c2d6b68f22001f4e7e7e2fe75ef8c000f69e8f839a4000a780f0322921f00c1c63413a61c175190bc232427268bb4436c320a4c42ce520442544c29312a0814e8ff0f6360a0, 0xda50fe40d4f6dc730ea2969e6667690000c205d010d02ec1e47bc656c29f617d3a09f0fcdad4fda4730ea4f4da4000264f49e8002222484a31309491f973e540000f14806600ebd1a03de254308ff10d3ec25f1ccf20d6ef, 0x9f27d8cdc38811204609101c11c14b3685bb6b59d78ff27b48004680c205d010d02ecec443bdad58e936abc8da5b8f723eb7d9c100b8000c205d010d02ec1e61eb53886d86414988ec3de328118fe9f617f958c91629d04f, 0xecfa5c99e7f3b3c0167ec1d31e07563a4f05b79d6ef02e30b394c5041813e9d048330294fc3c8e09bef56c1f222d4d0143f4fb10e3f811860340daad1a9f0f47bb611401f3c21cc8d912a2c780802f835ee7ef2205f75bf9, 0xe53141061f8da46d9fd210429d31fef4f4308b827848330f23826fbd5b07c88a3486ad87c227d8fe0446849492b005f07801ef26995199528b775ee7e895206044707f2db888368efe732d6b3af1fe4e4a80087c29007819, 0xddee7bccbd1dd7b06280a00f92564a800d83a5f4c133cfe76780767859ca567f81d59141e4782dbceb5d21110c8f4775f8cf125d83e495141e240043e01e293b3e972679fcecf0059fb074c781d58e93c16de75bbc0b8c2c, 0x2e30b394c50418294fc3c8223b48db3fa420853a63fde9e8611778984be3a0d6ef73de65e8eebf19254bb2d139438c7e4944dc92195b235d97664a800d31e07562cff05b79d6933d2fd9e16729f130973f9d9de1e3b8041a, 0x3b3d9e167299a5bafc6700de05c62820c09f4e8529f8791256229f2a9f0fcdb3fa420853a63fde9e8611777f2ecb44e50e31f92512432b646bb2ecbfa0010f8a780fecfa5c99e7f3b3c0167ec1d31e07563a4f05b79d6ef0, 0x484912250b747f74878a7812d4745b800099420788000960408078af17e3bc800716eaf96155b1e37d5ca3916f98785b800056ff5fe80035e1bd4ac2a468ff40001987c53c07911d2e4cf3fec1d31e07563a459fe0b6f3ad]
private def c_0_5 : List Nat := [0x91a4c4a4c4c3e567105298bed4552c188ab0b080041b4b09600043e00cad1572be710e0bab622530000a780687c290078a58a0f20e50d02f3439fe9d082c38cb90fc46929d012324dd0a956494924a6024b235d9276ecdc7, 0xc53cfc2f1623911135dfb9c8f16600087c2900301909e120fc42ce535089693917635ace4a3560b3307a26c5212ed6165391504b28002ca5863216500101cb096100012ead84b0000661f0a400c13c52c2ce531de4652e, 0xecf0b088e98d827678072959fe060feadd58e93c16fbdbceb7781718a0830fc53a09f34b75f8c7f51a35a0b72ed0f47ba3486ad862527d8731fc089b568ecf236458584594f954f87f251951995bb0216614e22159c5b800, 0x80343f86ec3daae90e696567ba9bab965001b074c3a4d582de05f3c773a273e3ed77efc5e0f07cfcfbe80e912ca00003111d2e4cf3f8b7798fab95ede79ee57e0c0ae1dd4b59690776fc73f0b70010f85201901e4cf3fe97, 0xe0efbf48b7336cc0d6de1c095130089452ec2713a17846484e4d44a820539cec309915782843349c5c40000f14853e3445701603071c438fe9f4088d087b8705d4648211e6251784643123814e8112981ce98d821a3620b7, 0x749ab34a2db753cf181bb9d13a173e3bf783c1df79711c829c64a4e460e2dc535e6b1980b880087c064a780f14802fc81aa84a0305d4648d038e218d08af92002df72cbc4687ed6d85d2b4c6c1749ab1d4f3c7739f1dfbc1, 0x2f08c909c9a6e66db26c845148300001914853c07c3ee019200580c1c63413a61c175190bc23242726a219766c320a3fca64fa0461ec108f2dccdb3530951262646cb2b15c02f90bee6aa12c682cbb0b88d0fe95b5b4c6c1, 0x4e98705d4642f08c909c9a895040a72685f493aaf4336f80005200601f0f9b99b6e005c4a580bd58b6c060e31a09d30e0ba8c85e11921393439053a0c7109387aa826bc000078a487c02f560a71c8030718d04e98705d464, 0xc382ea3217846484e4d4438fe9f408c3d8211e6250c48e053a041766c3209a984a893132ca9a586615eaf4aa5f40c2b21452722ef89d341b0794c5967af5510fd3910002900300f6bcdccdb7002e252c05eac5b6030718d0, 0x42726a21c7f4fa0461ec108f31286247029d021a984a893132ca9875f5590a292d2722ef89d341b0794c5967a88868fd57a7280000c8a401f0f80314f017ab1be19d6bd9f342e896e66db80171296b6f5073001838c68274, 0x31f4dc9f1932e15190d1fa20434f8203c7c746760e0a0a0ef33eed5dacefc1e000b2a0ec1e7040780001583c0780000c8a401f0f80314f017ab1be19d6bd9f342b7336dc00b894b5b7a839800c1c63413a61c175190bc232, 0x1f07055f76bc0000c8a400c03e1f14f6e66db8017129602f562dbd29cc0060e31a09d30e0ba8c85e11921393510e3fa7d0230f6084798943123814e810d4c2544973b0c2cae89d0b9f1af37c33ae45ca55e263cfc96d64, 0x1a09d30e0ba8c85e119213895040a74088865d9b0c82b2adf019cc813816f4e4844346769b9932e151869800c56408ce93ea6edf00000f14803071c438fe9f4088d087b8705d4648211e625178464312384a66aa34f820d3, 0x1480640780c1c63413a37336cdf2a1537644676a35bf4b4e440000f148030718d017512b0e46482053a042746e66d8c9970a8cdf0000a400c03e1f14f07834cb8f0025bcfc98c336e66d8c7a8a29602f562dbd29a80060e3, 0x8205382544c1a05d9b0c43b2b9ef4e3ef1aa2731c4c80667f00043e0320180794f2e2dccdb18f079c00a580bd58b6f4a6a0e6003071e1c175190bc2326a612a24c100230cc9892d1a6e44fd1fccf7a7343bef2719fc69800, 0x86a000078a429fa5005ea001838c680ba8958723241029d0223fc3d8d85d9b0a74887657b309c4d53201839497f2d0b83fa00028013843c78e500043e032290078062e24e5b99b6e0052c05eac5b7a80060ba89438f0e464, 0x45a5c10758245a0000352ea0333e8080087c064078a400c030718d017512b0e46482053a0437336cd4c254498980453e91f15a4676aed69c67368080087c0640300c1c78702544c02247c8cc3592a002736d5dadceddfef9, 0x45ae465db910010f80c80601e53db99b6e005c4a5adbe60d4c060e3c3812a248ba8c9655241fe43a8de1adfc722de5c8800200de5bc80087c064078a429e030718d017512b0e46482053a0447f2f1299b99b66a612a24a74, 0xe274b9af4686e66d8a5adb01603071c7f1a10f6361766c29d221d950110d43cb9104ee510d543a8c9680400001e290034952e24e69700c1c710e3fa7d0223421ee1c175192084798945e1190c48e05d9b0c8273b4042d841, 0xd58b6f4a6a085803071e1c0951306827417519008d95514c28c78d3abb4b89c9fc7f4020a0391cfe86aa1a5a4af5440400014803e1f01901603071e1c095130681766c204621d951aa5031c3910002900780629fc00b8f30, 0xe60030718d04e98705d4642f08c909c9a8871fd3e81187b0423cc4a1891c0a74086a612a24c4cb2a022b226828a4b49c8bb33ba7389d5d1b062e9a1d82c750cfd21aaf4020000a403203e1f00629e0f1b99b6e005c4a580b, 0xc382ea3217846484e4d4438fe9f408c3d8211e6250c48e053a043530951262659501061d7d5644d0514969391766774e713a68360f298bac059ea21fa4355e80400003229007c3e00c53c1e37336dc00b894b017ab16dea0, 0x448d54258d51a60021f00f14802f5600c1c63413a61c175190bc232427268bb4436c320a4c47f94cdccdb647a538b0c3a82606d8d14102bea8906980003229007c3e00c53db99b6e005c4a580bd58b6f5073001838c68274, 0xd41ab16d83c6bd1a0040e414e831c47561a63246569cd0d43f9d8080000640780687c290060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c8624704e884e5304a899655b99b61a6c5142e15c257e39fa82450d8b15f07, 0x6dc53a0446c2ecd86cabe3e53b05ca3a4dabaf43cbbce9d9fddf3c59cdc1dff1eb6c4fe24cea70780000c8a401f0f80314fe005c4a5f3001603071c438fe9f4088d087b8705d4648211e6251784643123804a899655b99b6, 0xc382ea3217894c340bb361886dccdb4e6aaef318a363d838e1e28d500001a626dee78f33608d30002900300fe005c79835e8d0dccdb14b5b603071c7fc382ea3217894c0219ac2c01710d3e8111a10f6084798948c862470, 0x169f4088d087b0423cb530951262646c2ecd8621d95cf7377438be72858c6987949047fa74bb41c8b3039630011a1f1bedd839fdd23bedaa58c0041b17c2f80014917c36b038be0002900300fe005c79864801603071c7f, 0x1a05d9b0c7f87b1b13e81117519208479016ef9182480f3132ca8be72861e5df4ec0e838fe00083661cc38006b8d764f1870000645200601f0f8a7f002e3cc1af4686e66d8a5adb01838e3fe1c175190bc4a666aece16648, 0xe9d2ed0722cc0e58c000a401f0f80c80601838f0e04a899c00b8f306bd1a05396320adccdb14b5b71fc5d4642f12999ac2cc9034c6a9fce52f32fbedea13bc5d6a0c00003c0c8a487c018a780c1c710db99b66a787025449, 0x836bfd12000dbcea5d6ef04180000c8a400c03e1f14fe005c79835e8d0dccdb14b5b603071c7fc382ea3217894ccd61600b4fa0446843d8211e5a984a893132361766c310eca8a72c6415063e3e53b045f394749b543ca48, 0xc53f80171e60d7a3464829634c060e38ff8705d4642f12999ab7336cb6c6abbe0951300891f1a05d83cf042c6ece1600b6a71261ec6c6c304225443b2bca5ca1fce9c8318a391c7089cc3d44c787e912687aba4dc9b800, 0x5040020dfa94b4001147a64ae001142280008a11400045095fc6a28001f07d1a57001f07d122800001b80171296f32fbede75af3f78d092c600003008e005c4a5f30c900f0699377997df6f509de2eb41e00087c0645200f, 0x2310c43bdaf0696bcaec65f0001e53d11ec96800006e0107d79af8f8203402c1181daca3442c3550692bba1791bbfd46acd82e792d3ad7dcf6fd56f1df6a0b57faef63d9bd7fb04ae001412fa5040020dfac5f40020dfab, 0x895040a704a8985d808b7336d1a3632e7ebf9ff75afa138516680ac1d349945298b6ebe80069716fa59fcbe9cfcbe80043e00c03c5201929fc00b8f30d82030718d02ec1f0a580875ae92167296e66d9a9e1c0951245d464, 0x297cc360ba401838c68274c382ea3217846484e4d44a82053a0437336d5a2469232e15aea118f5fe000c9d49ada5c0b80000322900300f87c02380171297cc360ba4d7b0b394bb3016030718d04e98705d4642f08c909c9a, 0x29e0f1b99b601838c682748ff8705d4642f129a09f002e252d2b80875bcc360c2ce5307d9a80b6a612a24c4c87b1b0bb36102310eca87c5f0be9df24823ebfd6b2e43f8e471c0a83f489ea22f800003c5200603202380171, 0x11c00b894be6058f60ba4859ca41e00c1c63413a61c175190bc23242726a3fca682712a0814e6e66d9a984a89313008ededf6eb52bef05f1b579bae77b5e0d2d129d8d5a0568e9ca2e0adbca851495c0043e0320185200f, 0x3f80005200f87c0640314f4afc00b8f3001058f6094b748ef76abc501838f0e04a8980463411f6e66d98a42ce520f20fc7f175190bc4a666a02da9c491a05d9b0c43b2a3571c3913f889c541faa883540001914801807c3e, 0x86110227b9d8421178a0431b52ec228001b6115b547c08a000078a40330f8060e3c3812a264438fe9f4088d087a2ea324108f3654058be2f1299b744a29d021b99b66a7126362743f95ed3828ea9289c0024fd59ab6d39c2, 0x6e66d9a984a89313236176887654b1f29d82e935ea5777b1a36a87949047c6aa765a62f8b82274581146100002c65c819af52b0f4711768860be410658ed1753a0dc4e5191088618891302f44a88d224bc4180131c06114e, 0x6dc53a04008079ab4613e3d82ed5d2468daaef33fbbe78b39b83bfe3d6d8a4c808000064078a400d0f8a780801838d3e8d017512b0e46482053a0400b079ab4e141fe005c4a5c7f2f12999af308589d1192139340461ec79, 0x1c710e3fa7d0223421ee1c175192084798945e1190c48e1299b714e811ab75624f384cd38ef13e1b0b7b5c046d47ced383c00003c52006e005c4a5f3001603071c438fe9f4088d087b8705d4648211e625178464312384a6, 0xa1f39b83f137e03540000f148018a7808e005c4a5f3085802c060e38871fd3e8111a10f70e0ba8c90423cc4a2f08c86247094cdb8a74082edab75624f384cd38ef13f0943f4b8c200003c52006011c00b894be610b00580c, 0x729d3b4bea6a1fc4e00ebf4e12ee971310e62fb1e0a7620892ae8be0002900300f29edccdb7002e252c612dbe61b04060e31a05d83e42ce5202005c7fc382ea3217894d0f63636102310ecab3526ee51de74ecffa5ddf3c5, 0x960564aded526e0033de8577cf773ff0477836c000a403203ca7c3e00c355b99b6e005c4a58c25b603071e1c0951300891f17519124730d82f20681760f90b39480801710e3fa7d87b0423cc4a2f08c8624708d8d853a595, 0x19286a5671933ba9938137ce209c5f00003203c5243e00c03071c438fe9f4088d087b8705d4648211e6251784643123814e810dccdb3530951262646c4e9656679379194b898873bfa9eb18b104495749b8008366ba39cbb, 0x1e018a7f002e252f986c101838c5f32f0663546135e6e66d96de1c0951300891f790340bb07c859ca40400b8871fd3ec3d175192084798945e1190c48e1299b714e8111b13a39d861656009ef6cd2835fe18cd63e02d0db, 0xe600201e3cc7c77df6f40ea13bc7793d4797daf89c2d010000047002e3cc21603c6bd1a05f736ebdc4e1683c00003c5214fe005c7986c101838c681760f90b39480b1751930e0118862fb89d0fd2e283a70be0002921f019, 0x3e531710002922516300003e1e95b00003c520d026e0005247f1b6000524431aa0005f3cf1843080000872a0f284ee218400019008017921f1df7ef1b7be0c0e0791a33fbbe17c003e0c0e8d0ed81e00000dc00b8c2c, 0x223421ec108f3129190c48e1c09aa224dbdf334226a095130a2976138dccdb3226a712636361b2bd7753734d44b6d9ae37e378f141a9f68b8351380000cf33817cc7ce6b91200035db7a056e135c0036f680753a0d279ae, 0x464312387026a853a041e2f9802f42713010dba361766c29d1b99b6e69a896dbb366b8df8dd9f5f629ca9d452a60000c94f14801807c3ee25c4de600572a02c043dccfefbf753ca01838e3fe1c175190bc4a6befc0e21a7d, 0x1f0f8a780c1c71ff0e0ba8c85e2537038869f4088d087b0423cc4a464312387026a802f420086e66d9a984a8931b0bb361c6fc6d7d8a73f55152b80014803e1f00c1c71ff0e0ba8c85e2537038869f4088d087b0423cc4a, 0x603250d72d2a60000c8a401f0f8a980c1c71ff0e0ba8c85e2537038869f4088d087b0423cc4a464312387026a853a041e2f9802f427136dc9d109b7336cd4c254498d895d3b0185b65ea90ea2b3f230894c75f00000c8a4, 0xed689d123e3beebe36f40e5f0000033cc7c77df6f5097a9bc57c00001002dee3e4d2e89c0000f1490f80c80629fc4de600801603071e1c0951306817617519008d9500bc4afbb957b8270a2a6adbc89113953d4da8c51af8, 0x4592edb180001ed85af00001ec89ae00029e921880000331317f80087c1297c00000cf300400be2654e167665f089f3fafac90f8efbf78dbdf06073be8d054c00006799c0b81fcc4486bb5ebb7773b2d7d00000cf33b342d, 0x6b836cbc1716bc3578bb63723a9f9ebcf66b8f1ed80001eb6de780001838c9b9760f3870088ba141d39c880002c65c819af860a54bb44305f20a200dc4e89ca3243d1c41963b45d423118bc44f0c31122642108cdae2f0da, 0x2a60c8616de17c0305d4641c64dc6ac28e05c0d126bd76eee76bbdb85915f88bfa7b6000a7d0f7f4000060e3c38be17f81117dc08190c2dbc54e14224d7aee781bb7dae47c5d4646204dcbb079d751574a734017a11b99b6, 0x8fdada4ab45c7ad140014fa0f254003ce79bae63f000745a49dfbf3db59fb6e3ac8f80000cc498e600007b5389e00007c9a880000a7c7e86a000a7a5c82200007ae75ce000190c2dbc02005bdb76cef1f56c8d2ef71ed800, 0xdccdb032185b79ed808eb1b22342e7d79d8a2b80c1c78717c2ff26e5d8089341751904741186afa8a98be8aad7005a742f08c909c401b65c4b1c1029d13e39b5e1ab657536cf772e91e3b3ed8f906009481b55d976c7c, 0x86131000032185b79f53db011d60a9b7336cd700580c1c63546da7d0224dcade1c175192084792c65e1190c48e05c5b714e8105d9af468d90b9da2c056d79059f6c693d004f7b66d2d6f4f9ea7da0e95a2800d8db1e00c9e, 0x842000060e31b64dcadcc72ecd786a8350359042f00002d0841a03506a0000b1972066bd4ac3d1c45da2182f9041963b45d4e8371394644221862244c0bd12a234892f106004c7073a0d81aed706a00007c6c98e000078a4, 0x43a00227ae72ff41fa1d080000669e5070000c8616de7cf015f500c175190044111c60470e2f85fe4d09b97611c2fa2a80bd7fa59d2ea7843c1f48d0128099a5f42100053d332660002604df07a02001e13f8db99f36d3ac, 0x66ea28c7d19aaa5c290a2db058626ed5b950cb55329bc798080c03fa305c00043e00d28ead80001838c9ba74c382ea3217846484e2016382053a0437336c5c29dd210011de87e01a320021f48ca1e0021f28a514000a7a1d, 0x1751920800806430b6f3dbeb1d88a426d2a7005b99b66b8fa9a28db2f05c767b6b0bdb562bc2c5f0bfc9b97626823a08c350169d1192138803553e95b8f258c6247029d021af48289f1ce63b9db2b3402d841a11906b5a1d, 0xb1d4200000c1c636f0e0ba8c85e0b8832185b79f53dbd9edae02ed568abe17f9372ec0440413411d0461ab6e4fa56e084796e66da27c732c6356cac212e0330568e924382f36d5b951dea1080087cac25400001838c08e1c, 0xc382ea324108f258cbc2321891c0b894e73a361b30419a191c0000c1c636f0e0ba8c85e0b8ecf6d7b546137336cd709b9761aad7a414984fa044adc108f313d7c4735ff654660ad1d390705ae72ff2a30ed0834748400019, 0x26e5d8089341751904741186afa8a9b7336cd713a17846484e200db2e2db8b1c1029d0206ab5e904e766227ddabb3e02b6b0bd087681f3a425c323dbd35a7bcc7e788ee17248cb0b6e5fcb800001838c6a8db4fa0449b95b, 0x188c9190000307193717458f0e46482053a042746e66d8bf959b899e0000063cb9b4000c2064afa90f7acd60021f2aea420021f00657caf8000c206556e5477a842001a280806430b6f3dbeb1d8a2b80c1c78717c2ff, 0x8f258cbc2321891c0b8c4f2db9b4e798fcf1d0d73eaf67d5ab180d8cf00006103201838c6a8db4fa0449b95bc382ea324108f258cbc2321891c1b99b689ebe239affb2a33056919d0dabf386af000067b26af000065b4e86, 0xa02501334beda4000525ecbd8000525eed6c0023747701838c6a8db4fa0449b95bc382ea324108f258cbc2321891c0b8b9d9894ee580d808c172d66d067babc000c26e66d9ae03201838c6a8db4fa0449b95bc382ea32410, 0xbd89b5280d808333d2800006430b6f3ea17d1540580c1c63546da7d0224dcade1c175192084792c65e1190c48e05c5b714e8116f602a50d4db70943fbda49400000c175190044111c60470e2f85fe4d09b97611c02f83e91, 0x1838f0e2f85fe4dcbb0110104d05d46411d0461a832185b79edf588afd89a29708ef9e1c2c6e858fa9b99b66b83546da7d2b70423c9632f08c8624706bd20a4c14e8105c53a39d989abcbf95939b525b1ed0c821719f6b6, 0x1aa36d3e81126e56f0e0ba8c90423c9632f08c86247073b2a290ce8bf81077800001838f0e2f85fe4dcbb0110104d05d46411d0461a832185b79f537336cd706ab5e9052606da7d2b70423cc4fc8382d73ca8c3ad8c00153, 0x4a0000060e3c38be17f9372ec044041341751904741186ae16374772e0d14190c2dbcf6fac7628ae54c6a8db4fa56e084792c65e1190c48e0dccdb44f8e6e76cae784a033056b6308dbc3bd55b57d3a2fe0414a0000060e3, 0x8dc02db71766bd209cecc408cd8ed83a280ba51b18000ba17353b630005c0190c2dbcf6c047588ae03071e1c5f0bfc9b9760224d05d46411d0461abea2a6dccdb35c1b65e0b8b5e1ab13d286181d324757846e86b9d9f641, 0x1c78717c2ff26e5d8088082682ea3208e8230d610c6e8ee5c1a2bdb2a658e0814e810dccdb44f8e69f5286d6e6c3f4e6b639c92c056a50000030718dbc382ea321782e23553e81126e56e084792c68c86247067a53a041cd, 0x8e0e75b99b6d5e63ec7ce8c30106fe5fc000030718d51b69f4089372b78705d4648211e4b19784643123839dbac5b6c7ce8c30107186af000dccdb44f01838f0e2f88e6bfe488ada939e00014f3fd2440014f4588b00000c, 0x2e2db8a74082b292a506f0b1f9b4e798faec4e491e862b200003139272000060e326e9d30e0ba8c85e11921388058e0814e6e66d9456afaedbc00043e177abc0000c1c63546da7d0224dcade1c175192084792c65e1190c4, 0x7b7d622be6b8431ba3b97068b0b3b13ea2a6dccdb35c1b65e0b895b98f6552801a0bc119b5c5e4599e01adfc2b2068004218dd1dc6137336cd701900c1c64dd3a61c175190bc2324271006a8db4fa044adc108f258c62470, 0xc38be17f9372ec0449a0ba8c823a08c357d454c6a8db4fa56e084792c65e1190c48e05c5cecc48ef1ba10e6b0346ac7c05a9681182e582da0d99e3363034000060e3c38be17f9372ec044041341751904741186a0c8616de, 0x5fe7359e8160ca2b40b00009837071d7e9c81183280002c65c819af52a9d06e27289519221c3d1c45d817c820cb1da2ea1188d224a717883084c5343a0b63e8d6caf02c0000375606a000b8032185b79ed808eb115c060e3, 0xdac1959f337d74d0b37b3a6b5c1c0b00001838c6da7d0224dcade1c175192084792ecd786ab7336d907058650ca0021f2790ca000060e31aa36d3e81126e56f0e0ba8c90423c9632f08c86247029d020b8b7336d13d7c473, 0xdb4209e04d5db84ac328002e0d1404032185b79edf58ec515c060e3c38be17f9372ec0449a0ba8c823a08c357d454db99b66b83546da7d2b70423c9632f08c8624706bd208b8b9d989654d5835714169c14e808c17ac1016, 0x2f08c8624702e2db93a21329d021cee011b0d9820c6680a194e6b3d78d6c02080006430b6f3e780adccdb35c0bc2fa2a80c1c636f0e0ba8c85e0b89638205397c2ff73a4decaed0dac1950eb3e1992eb5d26d2daf48deebf, 0x1891c0b8b6e4e884ca740802c105b5ea68cd004f7b6694317c946d0da4fc1fde7edb8eb1eaedad74ee40b00002c068b83450100c8616de7b7d63b13ea01838c08e1c5f0bfc9a1372ec238a98d51b69f4ad8ba8c90423c963, 0x6dc53a044013ded9a2f928da4fc1fde7edb8eb1eaedad74ee43280001838c9ba74c382ea3217846484dcecc48cd4c82d041000068b8032185b79f53db2a62fa2a80b01838c6a8db4fa0449b95bc382ea324108f258cbc232, 0x345c0190c2dbcfa9ed953016030718d51b69f4089372b78705d4648211e4b1978464312381716dc53a040466d7a9820ca10cbb400d00017c0c8616de8aa030718d51b69f4089372b78705d4648211e4b197846431238171, 0x2c068410a667acbb686a63e60580000c1c636d3e81126e56f0e0ba8c90423c9766bc35720e0bec02980000b01838c6da7d0224dcade1c175192084796e66da27af88e731cbb35e1ab8f303a7608307c4100087c9d420800, 0x6b83553e95b8211e4b1a321891c0a735e73b13d9eb3bda0fe369496c78104bd3cf0355e7368a6000066c501a0005c0190c2dbcfa9edb7336cd700580c1c63546da7d0224dcade1c175192084792c65e1190c48e053a04171, 0xd4cdadf3e7c14d9047163c92da9f693f814c00005eac01838c6d9372b731db99b65a4b4f9b69c1c4000190c2dbc02df56a67cf9f0060e31b78705d4642f05c5b5eac02d56cb83db011d622b8115f0bfc9a1372ec239b99b6, 0x2b20000400c1c636f0e0ba8c85e0b8af85fe4dd3a59566a86f4f830193c948180068a0c8616de7d4f6c0475801838c08e1c5f0bfc9a1372ec238a9b7336cd70058d51b69f4ad8ba8c90423c9632f08c8624702e2539af39d, 0x4643123837336d13d7c47398ee76ca8184ed4630103f41e0028780b01838c6de1c175190bc171464be17f9372b731cbb35e8200446ad956e66db1e1595a79050eb3e19952507c5f4da520b69bd0002903196d00107f4fbcf, 0x7e0000318730e000060e31aa36d3e81126e56f0e0ba8c90423c9632f08c86247073b6570151807e9e40037336d13c060e3c38be239aff15086ea325000053cfd21b000030718d51b69f4089372b78705d4648211e4b1978, 0x2066f5b5c5e458ae01fe9f2b2ecf3f69e7e8fcd36948e0f535ae987c700580000661461c0000c1c765516032185b79a8b7336cd706a8db4fa0449b95bc382ea324108f258cbc2321891c1cea0f4a18093c98707fbaa9586a, 0x2e2db8a74085f0bfecab6bd4d1786d576943b403283f0005c1a2832185b79ed808eb115e1676201838f0e2f85fe4dcbb0112682ea3208e8230d5f515317d155b99b66b802c6d9782e313e39b5e820356ca816a1f56e540a6, 0xda4fe00b00001603071e1c5f0bfc9b9766bc356ca88237b8f2878e2c835a8660650000c8616de7b6023ac45702dabdb99b65145c2163ea2a6d700580c1c64dd3a61c175190bc2324271006a8db4fa044adc108f258c62470, 0xe7af3d9ae3c0ca0005bbf48fdb701f8007b654c190c2dbcdccdb35c01002c060e31aa36d3e81126e56f0e0ba8c90423c9632f08c86247029cbe17f97673a2389a7587d515fb13452e0059456af07e19481ea67cf9f24b6a7, 0xe05c0d12354e7678b5ee94f82ee5dbf34d740fe2fc06da01979eb467aaecd9adb4b3e6f00b00017c05b81032185b78a9c28449af5dcf0376faea2ae94e6802f423db6e66d9ae00c1c636f0e0ba8c85e0b89372ecd786aed0, 0x298f576e3fbe0fa49f7bcf766cd78469ee378f116250104001f3bdfea7d6384065000f89f569707e0005f032185b7a2a80b01838c6a8db4fa0449b95bc382ea324108f258cbc2321891c0b8b6e29d020a9bdb02d0a33fe84, 0x2e304cb1c1029cbe17f81110500e310a62370b38b949d955d8a388200003d900a600002f3fead06430b6f3b9d74f9c0b3df17d155b99b66b8030718dbc382ea321782e29f4089372b70423c9766bc58c6ad958bf01b606d0, 0x773c0ddbebadaf9fe2af340caefb8388280ce462ff178c50b032800237a9e2fbd57f7b704100002c2f8190c2dbd15404065e07cd1db8820ca000190c2dbcf9c0b3df17cdccdb35c01838c9ba74c382ea3217846484e200db, 0xa8dc6c649030000200580c1c636c9b95b98e5d9af0d5b2adccdb3005e190f1bb311c4000a7a6e18400032bf5e222f8000067dc1940000b0642f8616de02c0ff812247be1974a0160002f805832185b780b03fe04f7d126bd, 0x8c804450149184fdf30eead38f44712762f4f3e6beb52060000580c1c636f0e0ba8c85e0b8a7d0224dcadc108f365471250207c6c8d8e200053d0d11b00002c060e31b78705d4642f05c53e81126e56e084795f0bfecaa50, 0x2e258e0814e4fa044adc795f0bfecaf1b0603268fcc8d5e6f4000166e66da2780c1c78717c4731b64dcadcc74ec5eb5acd72e000007b1b2a60034a716017a834267f02cdccdb44f01838f0e2f88e6bfc6d9372b731cbb0ba, 0x73b311283cf37a2a10da9b4d1590ce850d5e77a9302708c1e42f046001a722be94017a100b37336d13c060e3c38be239aff2e06f45421b6f89a10799d4a00000cc8e41e0034e457016030719374e98705d4642f08c9098db, 0x2f08c909c402c7040a737336d13d7c4735fee76621bd150a6d3456433a14357caaa4c1782f00008e1c82f000d8da722be94e2c02f4200c1c64dd3a61c175190bc232427100b1c1029d021b99b689ebe239aff1b656e63976, 0xe438f0e2f85fe044a2e842c7040a7137b2ba3cb82570603266417000053d35072001a538b00c1c64dcbb00bd414e742008c38be17fb7336d15f4e15308c4c82f3cf2e0118006c6d3915c05e84010030719374e98705d464, 0x6aafb33f8d502256e3ca321891c1b71766e66db50694a73c9df2903d4e119f7f072e0f3cdee8c6c4ff8f5dba08c000060ba8c802f500721c78717c2ff022514b1c1029c4decaa57060326641bd00002f3fea07de0305d464, 0x1838c6de1c175190bc1716dc9f4089372b70423cb7336d13d7c47398e5d9af0d579eecd9ae37e3767c0fa832e06f272d7f0746f40043e53e5c00000c1c69f49b8ba2c78723241029d023819e2017a11efd5600236cbc171, 0x2f3f8087be2f8236483bdcc3bc468e94ef82300000c85cef00001838d3e93717458f0e46482053a047033c4f7eab0011b65e0b8b557d805805846e686f7546927cbaf5dcbb7d75cfa01ea179afcf6e04600002f42008, 0x1c78717c2ff1b64dcadcc703eb8580671a92674994aa4ae0000b008016030718d51b69f4089372b78705d4648211e4b1978464312382f85ff31cbb35eb2b8ddca3009778f03987300142771250001921daf788d1b55df217, 0x993fd34000e2c03071e1c5f0bfc0891f175191881372ec1e52800bd0858e0814e6e66da27c734e8356caa707a61cc1811b66295d344cd4d5234710e200053c0cf954d40006d9372b731cbb35e1aa2100e6434d00000400c, 0x30719372ec1e70e2f85fe0448fe471751906a80bd40feb4e6bde2cc4381e7f02c9d0bc232427100b1c1029ce76cab7336d9fb6e1121c5afd369489755904489351463d3422d4d472c39845b58cb42280000d97935000, 0x7e7afd380730603248db3145a38ab0257b6824cc39a33061793c845000031398e335e3413a27289519221c6587b0e4bb3619052623b21188d040a717846484e4d43a0c311226430b2a3489a6328663cb81a7900053f7b22d, 0x2f05c5aaa7d26e58e0814e81002005e7f02c11b60bb942fc0cf1698d0982b9da5037af16343bee0e583752f85fe0448fb102ec1e43437336cf3d3a232427101b739d1ab6575eec2d4040f8b3e57f5c3753e9c08a9a4a23fe, 0x852118007cc35c02f3f81601838f0e2f85fe4dcbb0ba8c8045e287962047f60f2a17c27e1404600002f3f8160100305d4641c64dc6a846d82ee50be84e0782b9dc6808b0a389f0d7f4f97ad845000fb0060e31b78705d464, 0x17c000037b913e0020dfb7126000033bd0e6003950800bc0002280bcfe02023648ef0ef82f0d33bdd2b95046001dc8a5e80f206aa0e78b00f2163469877cfd76285e00011405e7f02dc0fe61ae08dcefe0c25f1d82b953f5, 0xd59a11d81c2668e93247787dfc4f6371d0bc0002280bcfe05804046d5bab3423b2c90a77bc3be0bdb05d273cdab03a12f8e0e6ec20d7907de24f77f0af8027dcf7bff762f871046000018710e200106fde0e2001e67df7bd, 0xd3440c0046802c007956de8ae1cd13ece08c00005e7f08a11a347c184be382f001e55b7a14bf508a002347c10179fc0b00801838c6a8db4fa0449b95bc382ea324108f258cbc2321891c0b8b6e29d0234c6c1c1493c39ead, 0xe53cddf2495d81b3fccb9eddfa0df0be6d2c46c0001601002db99b689e03071e1c5f11cc9b976175190088d58d011b4c6c1c141cf566de748eb75a495e6ef208dc2ce5289f89c9e08c0000b0084b240c8d800d31b05d024f]
private def c_0_6 : List Nat := [0xd4dd5ca5be17cdafca5800d21ab353c002899fb6e6e875c52c003a9f8303a343b62880000b6c1d301140404676c03071e1c5f0bfc9b9760224d05d46411d0461a80b6e66da27c731ab097c760a2361ce0d6ac49f0b36f3a4, 0x29f0f85247d37a0000338e30e0000780662852c0004502c0236091b0d052cecbe4d89ca61611b0001140404676c46f6a816d83a6005ba4d585136f3c101838c9b8ba2c78723241029d0213eed639a36cbc17167dcec346c0, 0x771b71d712bd168b5e7a3c43e9406632d0ed8ed32afbb941d80000c1c636d3e81126e56f0e0ba8c90423cb7336d13d7c47398e5d9af0d5c109eb2063d5dc9400014f43e87c0014f4788f0000a48f48b4003d57d3b70ec800, 0x82053a040db2f05c5b99b689f1ccadcc76bc9d06ad954fa119db11b003cab6f4578d6967a514b7b889db3bf284be38399ded2fc4b4df14f24f74f7987dd1e59e5b9eea3e6a4a9bdf39ae375f9f801e84ecc5fd7fa5b4624a, 0x1b65e0b88d502256e3ca321891c1b5065d40fb1b733d65daeb653cddb8fcf691c276569c9580008a02005e977c81d80b6c116fca5de3b9859b548191b00003071e1c5f0bfc9b976022020229341751904741186a05805963, 0x494001d922744e000060e31aa36d3e81126e56f0e0ba8c90423c9632f08c8624702e2db8a7408384cd2d3a270001d9ef84501002f4bbe48d70b3b36bc76db25dc816e2917a0270901838d3e93717458f0e46482053a041f3, 0x25646c0001608a02005e977c9c503b3ec01838c6a8db4fa0449b95bc382ea324108f258cbc2321891c0a74082e2f7e35ea0859d9a2f6bc808da8f9be576dc2764bb925689f50a4acfdb71d1bcdeafae8e692b0019f750bf3, 0xd5bab1279c2669c7763076dbceb48df3710f2566af991da4adcf651a59bbd531aea46f8429696da10103b00087c2bc9580001ebcc8d8007daed411876000058228767d846df1698d82ef1dced576b82927e8308a0008d801, 0x3f484eb2d664b128000010059ee70a7c9c4c060e3c38be17f9372ec0449a0ba8c823a08c35d83a602280b4e85e1192138803546da7d2b70423c9631891c0b8b6e29d021b99b689f1cdcecc4dabb3e12f8ec141cd73c1a, 0x11c1146d9782e2db8b1c1029d0213a4bc9aa882d515e2bc0000b00bd5982a3437336da61e7845010030719374e98705d4642f08c909c402c7040a70db2b731cbb35e022356cac8d4a095eaf22c5c2c0320a2c000292ae257, 0x72851376c0839bb79f6be4d4c5c59f3c7e270461ab6ecfcfe75fa6d290f351615e074942d51bc074000060e31b78705d4642f05c5b739d0741aed52208e49400004c9e48800000c175190044111c60470e2f85fe4d09b976, 0x3071e1c175190bc39d0cc1ae7a4f98e45780000c1c765405816010f73850d526e5d9b99b6d31b043b3a4d58f3daf0db2b731c5d16308a9f408e1c8c90423c978464312382f85fe4d04714e73b9f1e0e0adaceff69496, 0x5f0bfc9b9760224d05d46411d0461aec1d30114058d51b69f4adc108f258cbc2321891c0a740898ed79ced956e66d83b3a478fab35367c289829e7bc1dbd1a36b7367da735dfe9cddbb4a4b394074449d76dc7f257a6083a, 0xc9011bbc4577de118000063661180004502c02005e98d820eb3ff02d13921d277842efbfe005e8afc2bdfbbedabf0612f8e83424f7789f73deec5f0e20740000b6c10100e9db3bc08c0e80000802cf73853e4e2603071e1c, 0x7c9c502280c1c63546da7d0224dcade1c175192084792c65e1190c48e053a041718af0b398065e5517a2ac046d47cf84c02d4089f696a17f0fcf6d67edb8eb0230000100e8233dc7c515f9503a0000e80084501002f3ff02, 0x8e0db9b99b689ebe23997625017b6d3cbde7254af15e0006cf4b67e7f6578af000766eb36e0762bcfede16bf36600376e91800578006bad731e03b00007402f4b8087c811bb342ce251adf93f0da4178000160160eb4b808, 0xd369640b7144e884e2036e6bcdccdb696b4b010bd6a3c77850d9d5e44e00007afe3660001d00bd2e021f2046ecd0b38900c1c69f49b8ba2c78723241029d022359ef1b65e0b8b6702c0e52c801e281146a8112b71e5190c4, 0x7e017b76c9679689c894c10d735495d2c506ad6af6060821780000c1c64ddf695e17458c228d51b69f40895bc39192084792f08c862470010be17f9342ec238a739dcf817a4b03a017a5df2046ecd0b3894088d67bcb8b67, 0xdb4579e5be9dd1aeb5fbba08c000060e31b78705d4642f05c40400b075a5df2046ecd0b235b67d37c4800af85fe4dcbb01126823a08c3508a9d1192138803553e95b8211e4b18c48e0539b99b689f1ce63b9d7da57b3e3f2, 0xe04020ef730073c44040000160eb4b846cfe02022f02c91de1fb81616fca616103e22594040000160eb4b816010f90236c116fca616103d881a0230000160eb4b8087c81140b00108dd9a1646b4b3c481c85edbc1cdf967c, 0x13c59424c1693b71cb1a6b47e6c113800148ff4b280001f438af00014803cbc8d500003ce505e000020cc04f0014d86a8fc08c0000083207fb78228000101201d0000107e01c80001013c0b0000102940580002c1141d046, 0x7d3aa33f3fb4ca0000b00801611913a7d1b60449b9b55a256c7bb5e8b0b754b4166dd04e34a2c52eb0e3cb298e07bc9425000029007b2a52c3407bc4a2ecd8621a7d3ec66e0448b1bc8b00000b76438d1a1768541786a95e, 0xcecbe0000066c0bcc0000b0118594ead25a60021f00640eb48000a4bcca7400006686a540000f654a28006a84da9e76e3ed7d3a2f5ff887741cf5d26d000fef5fbc4785ae93c80087335f5aa6d000f7deee8b4d20034b406, 0x3d012f800002d68b5e2f4f3d36c942f400007ade4da000058460740e4042d16bd2086d9372b731e1cbf0003ab932a69d509db6d3cb7589b4bd19de3525309a8a52ae3629c816dcb4d79a795f1b7112bed46a5e80000e, 0xcc0cec00006c52cb8000c609a65e238fe1fe6bd1982d2ec02a15711e253284e80a000318a80fc2e48cc16c192e71347184d32e3705fa19434c810d000d57aa5d9b2000003e2131b0010f950b1400003d95b0a00053cb9afe, 0x1917e01eb2e9cd9955ab8dc245e8000160160e804046073c491a1760bd05b888d52bd0a824c9db8e58d358e35f1251854532e51c0e80fc5fcbfe53a33d37a5e2bbb3628c6f4b520360e71608bc4345440560445639197527, 0x70a171cda50a2a6212ddf10b800003188310000265174a00000b04609e0e40583acfe1174de97e25c46314574a1a45f817a2e43f11a2335f0bf8bb42a5fe1786a95e13c1264949d8e0cef57276031481608bca3a0282c0e4, 0x1f8bf97fca7cfe1174de97e2515d2de06676a316099dc08cbb1cb4532c65800019b50d140000f518a300000b072118b92342ec354af42a0931c303665582cbb0233b00013c1c83a2ec354180c8a413285e25b0000214ab8d, 0x4cbb6a0b49493af2dd630ab8f14cb1a6b0b865960b3b68c770ceb51e4c620cb0001497a9a88004f3b71f6be9d17affc43ba0e7ae9a300087c7e59d80087c29d6080008c0e40b1724685d86a95e854126382f80bd2538889e, 0x6c600004439e3cd747219d3b8d7400008873c79ad2c1c26b4d4ab5d00002005f263100b9a8c776b40005202e05c000058082f59fc22e9bd2fc4b88c62aac004718fc4688cd7c2272ed0ab48eae4d3aa02f0d52bc27824bf0, 0x4d595cd80001e09813000099325c880008d8ef1c30f71c00007b0f61e00000be46f8f2f6d3df7bbc11be000de7bb1e8b7c00118b4b3e9cfcfef8a3e4e0077809068785b45b30007e59fc22801d229a754265db4f2dd6346, 0x6dd04e34a2c587695949c22f40000584f072118bd67f08ba6f4bf12e23188cb27d1b60449bad12b63ddaf1636bafc979b63764d99be6a571c0c06439b3ec8c9619711891e59a47032c0009b8f72c705e0414e8b6519c8a2c, 0xcfe116313b36cda4513a7d26e6d568b671eed794b1638b0a28cb1994db0208814e28d5958f00001ec78cb00002c0200583908d9fc22e9bd2fc4b88c622f4659d9b66d2289d3e8db26e6d568b331eed7b1dc5863a6454b416, 0xde6df36e6bf785ae9e4068d727797a251e017720897a00053d28a51000fef6e3d6759badbe00001ec258480002c02005e7f08a9f49b9b55a2d9dae8f76bca59b19638b0a28cb1995baeca0411029c51ab2b340000580400b, 0x8c02c0435d1f8bf97fa342e59ff4bc117c9a952de04cbfc3d3295163ccd000019b44c78000065569940067f08ba6f4bf12e231880097a63ccd0718fc468be113976d229a7543630bcfc132edadbd252493cb758fb584b0a, 0x6ba38d7c2342ec17a4a30a8a729ce82325a00076f3092e4354af42a0931c24e89e1f8bf97fbdfe24fc348f078af55952377669c03429de5751692dc680249247ab5a0d0e2c82e656c6414000a48e8d8c0043e574ae800016, 0x61227919bed7e1a4783e978c515eab105d2d9f9ce3f971c5459dc5a8c7c007233420a000058086ba38d7c2342ec17a4a30a8a729ce82325a0354af42a0932777a7066b586960b8e0000582300b011a6f3f845e225eb483f2, 0x6bad69ed951ccba39f700029f09ded800011558008e433a399c73bd7880000c93c77a0005238071c0000365466800005808e25a6f3f845e225eb483f26ba8d0bb05e82c354af42a093276e39634d638d7c49461514c00ede, 0xa410700038d0b83d78a2ba7c9c01c6800033145fe80001013c1c846017c440097ad20fcb6f3dfe24fc383e7f08ba6f4bc576ba5c91a23394e5d8e82325a0415ac32e668f11f72c119181b32ab671a3d48280009e0e40400b, 0xdb4e1a80087c7fe1380009e1181d67f003c44bd6907e5b797c2342ec17a4a3099242786a95e20ba6e53b142e5c49f87078aeae95b700a41819a631b6b38db022866b2000030d4842000041763a08c96805e1ea9395b31b, 0x160581c808cfe8ccbd001e23a41f96de7be414b923494fa6d8a17613cbe02f494613070d3c161f8bf9fe8d52bd0a824c9db8e58cba1d0464b43893f0ddaf2eab109191085acd843796534342786b10a358001490ae21000, 0x7e5b79849728e02797f905d36c5119bf0ddaf2defbedd221174bc62aace360e1a78d71ce3c2ba56cd67805204330445931ba86ad800584b286f23c0000107411905e82d2a159e1adb8fe75fe9674ee97688a14de94239800, 0xd20fc348e9b8ae5c87e23494ebf8bb42a628bfc6a95e13c1264eab61c8140055201780280004601605804039075c491a1760bd05b888d52bd0a824c9db8e58d358fc5fcff4ba0e35f12518545394e741192d0cfe004bd690, 0x33a02968b5e20acccda9379890e53ef11e245eb483f07e5c1e2b8013ec8b20bc0856ca58cb63b6b2d62e8e38838a1ebcc6b000291c6c1c000019558a5da68eefa38d00053d15359000064702b60000580583a20bc478917a, 0x9d51c0d3b42878d080003909e022ab0e633a39000a266680f65b4ab8391cc0000644c898000390161181d00a1b64dcadcc75a2d7882e9b6660453ef118af1ad619718f2d9f0363b5171ac0001607202c2784601155b4d8e6, 0xab6aaa3d47d000066c9c7a0007387ec780000e4058080741180b69be225eb483f2e24fc383c73aac398ce80a26e3dcdaad16bd162410db2b731c00edecfe24482b334fbbb5e5bdf8ae8c3023cf57f25303440332a51b3b4d, 0x19c4625e3420010fa6e4850000e405816075a6cce8e40144dc7b963003c44bd6907e5b7b3fad112256c82b3302236e1ca7d7bfc49f870708ba5e2bc736843023caff5867da044ea28c780f0cace00798ef5798d004a3c068, 0x144dc7b9b55a2d7a2c482003c44bd6907e5b7b3f89102236d3e905e24fc376bcb7be1174de978af558ce8e68d6f3d8dc946851f54545933230240cea5fedb8d39e03c3c03719de6a45843ec68025b163c068878ab642a1e, 0x2c1c81607411827ad16bd20b3f89102269c5ab4d6a5c00f0aff1818195fab5c094601ec7d0000e4058080741186d9372b731d68b5ed36ccc08a7de2315d619718b31e5b3c94c0cf3d45e3b8d60002300b02c0e804039, 0x810c6d5b29632d8edacb4dba22d4a89a7b3cd08000390160580404609ed08051371ee6d568b5e8b00078897ad20fcb6f67f1224174db339890e53ebdfe24fc348f078ae7d916417810ad94b1968fb3a8a897cba38edacc7d, 0x4ed25342a8a32c665f2408e29a8ca7146294c92025770140002304f334c2f1ddd16b26680014f334668000390161182780802c02968b5e9044174db3336a4de624394fbc440097ad20fcb6f3dfcff15da146b3ec8b23ec17, 0x9d5adcde07d9f66680004c9845e80002b11622c0002b0841080068c7e4fc383905000058058390100eb897118c515c00e97d379fc2297ad20fc9f86dee0ef7c8280a4fa36c9b9b55a2cccad8f76bd31cb1c58684ceccd3cf, 0x7e1bb5e599adfbc09a93429d5b60ed13e69b4dccd00000d4b9a68000161180b0395a2d7a414c44fa67cde0b534ce25c5db3cc19d1a100002da173e08b26e3dcb1c0829c046ab0017db9f8bd3f9269a8d7fbe4e3e7847b3b6, 0x3798967ea651100000467cdb16823ec35a5740a8220540a0021f006c691f400556003adfa8bb673dd2bcb425f1c61fc934200002c1c8088c44dc7b963810538052d10e3c4789146768e44216964fb15eab001dbcf7c45e7c, 0x7be0aafbe85e05d63a0405b4c9aa393bd3351f50280003365ccd00008c02c1c8168c44dc7b963810538052d10e3c4789146768e45af4828af55800892334fc979e7c7bef77bef2ce09ba3bd888797de7247036841f50299f, 0xe2318a2ba76083251454403332053bb6e20a2235717c40a0c9f967c7bfdf796688ef722fbcc68025b172472092a0000400b02da3a1ccf0c26d454d44590b3ae3d6189160021f53590a0021f29a5340001cc39aac0076f35d, 0xaac004d66de6ba815efdf70ddc038116f4ad3aa5a9e1268bfcd600029e9592b0000733113e8327e4bced026a41f43cbad19b046b0d600029f5424b0000160580403a676b06ab17026e3dcdaad16bd1606d95b98e9f405712, 0x3580000580802c0e42303ae23c49da26932c4dc7b9b55a2d7a2c0db2b731e31457aac0076f35dd240aafbbf0c73c03816da40bd61f53cb778ed9d3611d75271476cc94000007b2540a0000583a01013c0b35992cb449b811, 0x160580404f0752559dac1aac5c09b8f736ab45af4582c636d3e80ae25c4631457002a2a2c9963332060436e29c51ab2d457687124b359358991d92a24d3280193f2d51bf36d3cb759bcdd56ec68c9e7606dce80fb5f468b, 0x7681c74b71d33f9887cca097464c09975ce32e193027e2864c004c152064ec11930000e804639c5d9c545c6e90b60a6080007482d45d45974000a7a0b4160001c83a0101186d9372b731c1535c80d8e738a8b90b84650000, 0xd5c02a31001064fcb546fcdb4f2dd66f3755bb1a3279d81b73a03ed7d1a2da300003353e50000010a414800087d4e9480000161180b0080729f49b8db6dd1a5162c36527bc7b9b55a2d7a2c29702256e3cc7090458e63cc4, 0x52c36e0b413458b0ca72d16bd251ae82e7e452da6d60992000040390260a8ba82e9900014801607202388b674fa4dc6db6e8d2b0d94c62e247bc9443f94002b571c1e3ad19ae82a6b968d3544577b519a6cc2001c4789269, 0x6bd162411631b656e63cc40229f405712e2318a2bc95358a5a0b4946dcd9e09c69458a5d61c796531c0f799398532264c4590b68ec119f416a2e5d5c11f26b00000b5a2d7a4a4c9064d7338d46788d36648000164dc7b963, 0x64d7338d46788d366500008c02c0403a02cb45af0db902a2a4a22c9912089b8f72c656e63cc488b214c45bdb0482d45cba1f3704cfc956ba83ca5b4da89308000466b901b2349500002c2300802c0e99dac126e3dcdaad1, 0xc8c2e502a8ed993340035d0e722e72800025b15d34dc00002c0401608c4dc7b9b55a2d7a2c1632b60446da7d015c4b88c628aedba40c695148b14bc945871e594c703df30a64928994d7666b46d2d3340002ed5053266800, 0x1d8466b7e709d600007b026040000580802c0e42303a582cecd63339904dc7b9b55a2d7a2c1631b656e63a7d015c4b88c628af55a66a962e2a28cb199810538a35659747126e425f1c7799629a9cb0a780609372fabac3b6, 0x8105186d95b98e9d999eae5ba414cb2c1677322ab3302e10e6314570020c8dcdf77bfc038167ceb0ed9f53f0e80ef234646ddb0176bb2c534c096cea35a8a3988e094173aea4157a115fa3920b00002c232d16bd20808918, 0x100e41d1ac666ced609371ee6d568b5e8b036cadcc74fa02b8971199a9d820eae9285f16e905416d7672bf28d004b62e7ce40f7fbee48d11defbc84100002c0b0460720e80471126e3dcb1f1236ab45af4584fa1064a199, 0x6bd162411631b656e63a7d015c4b88c57582cecd6333082101acb6752ca64cb19981051aa2cb74ec9dc28eae2f882c197263110d6a8bbd69a10400711e24415aece57e51a0096c5cf9c81eff7dc91a23bdf7941600005816, 0x529204f64706c8ef707c7d4ee000058160720e8040460544dc7b9b55a2d7a2c0db2b731f88c57aaca5a0b4946cf04dae495630a2d77673c2351a87a0b00044d619f682f020549ac0001180b03909e0e80580826e3dcdaad1, 0x470175beccd24ea9503f0dd6eb36e1ac4169de20037682a8d6a49f4160002652d5a8000040168c4028dccdc84b55bc74298ae77b80758e80fa81920b8b29dce227700002c0b00808c4dc7b9b55a2d7a2c0db4faa2a20459, 0x764aa340ee87baa8c0000a101370ef1a9e25c4534b46d029dc0000b07213c2303a5a2028208809b9096ab78e85277b8008e83e86d510db26e56e63a763520453ef12e2318a2b8010646e4153eaeb0f7e2af40742ef05ce81, 0x352c51058000161181d00ae220053e81126eb45af48208307c401a9437370ef20b4efb7951bdf359a0420800010058ee35a33ea8c0000a101370ef70084b55bc742983fc4b88873684ea93bbf2dd6a8de5a770006a440001, 0x8d1b15d0b640000580584f0720211a1760bd0586a95e8541264edc72c69ad7c4929282787e2fe5ffc021441160950c970d2a8b2dd87830b958d91330f0000581d0411f8bf97fa3301507d3bad4150a8d8c00029e8f96a000, 0x8a65ca381d04652484f0fc5fcbfd1980a8c4c6160b3b546fc9b26aed4a89d526f420b9f1eff7dd11defbce48851045824cd936e40995cb2dc5f58c00014926e4d80014979666800074be11a1760bd24b897118ae9d9879de, 0x160580433b58217a0b26b61514ce8232170a937a1b0cfd72f933640ce5f56a98886b22a863bd04ed348ed490ce000030a5472913933640001180400b02dc4820a342ec17a0b7111aa57a1504993b71cb1a6b1c6be24a30a, 0x778eda02c68dae2e76606783e2016a2761514bea1f2625c4c8c45510820000b04607402c042342ec17a0b0d52bd0a824c9db8e58d35af8928c28b94709243f17f2ff1c6b059d867d5c9daa1dcb25c4ca97d51e4c62033800, 0x72ce2535a9db826211328cbcf97e99c7719209ea328c0010f96591d0000581d00b01002b897118c515eab0411f88d253af85fc5da152ff0bc354af09e09305a4a49293b71cb1a6b416c60191b9bef15780428eb104582740, 0x720200584faad7dcdcc55101c45efe81e240c811e927e1b69d66dcd0507e314288afc03ac74080aeda340b9d98fa8719721f88d253af81e74bd7f2d42ed0a88eaff0bc354af09e09305a4a49293ac29822dcb8f14edf963, 0x6c80000c80687d61c9e6342780001c80b0101181d29002cb45af02a1b7c4789556bef0a3804628ae5c62cb6792927e1fad59bd280f0b1800003c0cc3ee0080b0e697d80705d0ba6e8153f63c0587fc2fadd3aa1ab5400016, 0x2c0223100a373c4789556bef0a22bf00eb1d0202bb68d02e7663ea8aaf7c1904100307c40681047a49f86da759b714627d8724dd6896f0dcc60fb1c43d8d92044e52171f5696868845708580003361e7280002c710f613c, 0x10996ab0011da4ac674fd71d3fc0000687d9667e80000c7227900002c02c0455600267cde151e4cb4e1aad29d666b4312b9e0000030779d60001c80baac004848a7208c358c00003201a1f0e414e32238e5d94629c0000b, 0x1002c195560030e56882a6bd2098c4f02789a932c359e53fe84c7d69a466388071cc57286b18000292fa50d0000640380700001e1dca47a001c000198e31c40000b01013c1c93c86af12827757b7424000a48a541000039, 0x103f2ab0018fb3ad9a1198cf45e8cf268430d522330a3f48cae517000066dc5230002925151f0000192224400002c71af84685d82f49461514c6a95e8541264ec92a5fbd0d85cbd5c0628c8001488e91dca2a2e0001c846, 0x4685ca120c688e3747f8e31b92925115c1ba0000b03a09e0e4042f84685d82f492928c107e2fe5fe3cd19bb68d145de24ff77a5f4ab5bfa87410d38b21a4b4913581a2e0000580878955800c359ffc9a2123b9fe00005839, 0xeb0ef1db6d78d1154190418c400485b181f88d17f176854ff42f0d52bc27824c1693b71cb1a6ba2e390848c8209085869c86d256a215262b842c00019949498000062ccda4000a400c0647180cf82376511c82b8da4e4000, 0x6bc5bc38de83ed1625c2539f927040ecc1f2000264fc9f800007c80900000a7c44a58000a7a4da2e0001c808aac004721091904121095a2b910a8fa44390003435269e4568000160160e404711e2555afbc280146e62bf00, 0xbd8870fee701f20021f1fd3fa000035f2a5a0000583901155876801a1ab49134674a60000404607405805d5691aed33f428e00004ae51547745ea8924aa8bfca3126a58786406ed1f8fc1e127d1b73109bad1db43e47bc08, 0x391558008f92b53ad9a119842cc199e7534749a91cf21f200004039aac006994272b887b4315a9e54d465d7c2b40021f0aca6a0000400baac00621435489a1a8f9a31d37b2990000160e4046d78d1558008ed19c3e529d2d, 0x101181d00baac4ae468014a74568bd51248bfe960fc87387713550ab80021f00655354000039016022ab0018fb3ad9a53243ccc286d7986b4c8000390160219a4eb8fb55800dffceb09d99d0daf30d6990000100e405c68, 0x8202b897118c515eab0010646e6fbbdf8abc0214758e80ef1db4056851a0859a93903e4ce8e66e09c69915a19d4b2f61fd4399c0858000101181d00bab8996ab12b91a004ae515a2f544922ffa583f21ce1d33554296000, 0xaac338768014e34b2f61fd4399c2960000720206712b91a68074c3b88b1cab01fd4395f2bb0001494feb00000330ee1d800003b78ef4557bf18a0f880352aa340baad51a49f86da796eb03b6dc7f6f0b5fd5c00002c1c808, 0x48a914007789ccfc9f8707b2e0000403921610405712e2315eab00184be38ef429e00d0aae1c8b0e569a6b34232c36c9d3234639a934219e4cc199d23b26000041dcd548dac9800aad5dac3d870007229658700002c1c808, 0x43c8ed28da71f8b4599b5218e1c6995bd96ca55c2b8b07b9bef18001497c2de80005631c6380000d78ed38000740e40b0088d155800a4948b2461c81166647e992ff884750e6427a1168800008aad084ce8e6a654c80014f, 0x4075385880001155800d60a3f456f40001f892528d1fbcc0000b00b0111a2ab001b4578ef28fc168bfaf62ff34646b4344286b78c00039016022ab00166631e995ec88468e1ae86bca0001c80801613c00edeaad09cae515, 0xaac006f1de6bd4cce3bd0f69a5d6fd19daf69aa39686bc60000583901013c23016dbb1a000edeaad7993e8db26e6d568b336a456c7bb5e0e331e2c532bd09162115c47749a5b0b10440f7229893775e2f500081a0438c0b1, 0xdbb55800de31c832210deabcc422d113f0229445a442bd8621c2dbdb440000793f27e0000583a02c02148468aac006f34395a2d7af424592310a1395ca111e0e64599412521fde60000e63bd0f2eb7eaf50000731a391edd, 0x23f05a2491b2bfaf42ff19846ad151543d6f7343851b200005808aac006f64423470d7435a200013c1d03901602234723dbae8400edeaad689aec5ad4a3f1198b449294551dec1c8e146fb513111680003901002e34723, 0x8848486c80001084a1aa1200053d092120000201d039003b79a901187355a936862110d6214274774225b0b1554d83015e600001aca83d6c1ba9b000002c021484688f07322cca09290fef180002c13c1c80801604a34556, 0x3519a19d5b80000180c9a8350000801a835000203e75b706a0d400001002eab1091db23400c722b86f22d0b44937b22d0004fa4dce88f7a6e58c9345a00002c1c8080251a2ab0018b436568b5d666d7838d32bc7798ae1bc, 0xd70f2f768767e0d99e167c759b72c98000241a26e0000720e805f11003b79ef90b08202b89462aad64e34012d8b37391f20d35bf3243f0b2fbb77e8d91da4ac6745ab710e568b5ebc74215519ac4c9946c80001613e340b4, 0xf33e6fced9300011805839011370ef001dbd1579cf008aeef38fea5e2918aae3aa6ba38cb90fc4688cd7c2d42ed0a95185e1aa578e80491c83224a2328e164d856bf8a6b39ce351bf404d67000003b79de4dc3bd155efbc7, 0x59c001480f72c6bfe5013487e5ea4a14e333021be000011558008e4212412f55e82af49a1dc72208001b337c59c00085841015c4b88c57aac0076f0d99b9097c71def250a780187779e5b6071f73cb3b75593f43e7c6c800, 0x59c0000400b072059efeda7979f0ef455e0115f6734284b55bc779230fe59cf79af39e7fd0f148c4b3b763aa7ac99352e8d44e9f61c8119884dcdaad16663ddaf16f0e22122c1046f8750f0cfc3ec8b20bc08736ad936a96, 0xb38ef7008af096ab78e853c7f600d90e6d0b88bf221602b89001d4aeab75bcbdd1bb1eeb66cf8ec9a35e600077b8045784b55bc7429e3fb006c8732169df88bf208202b89462002f7f3e6da797ae9676bfd2ce95da346, 0xe2238421048b0df0ea1e19f87d916417810e6d5b26d52cb38000080160e40b3b4d2cfa4ef700cf9b69e5eec754f5b46a274fb0e408cc426e6d568b331eed78b78711084122c37c3a87867e1f645905e0439b56c9b54b5f0, 0x7373f0000080160e40b1de84b55bc779230fe59cf429e0036439b422169df88bf208202b894628ae0076071fe29b3bcd79cf3fe85675e6769a59b33e9be0f777467d796f5775baad1889d3ec390233109b9b55a2ccc7bb5e, 0xe2318a2ba271b6b4599b5e0e2238824fc52d05a4a49f6cf04e1fbcf327280f0cde2a33f0000390161181d04f1b64dcadcc7506b45af2f3666a5a4a36779e52e4fe3669f27c0000b010059139371ee6d568b5e8b09f4ccadd, 0x2c104858d94ee1cd999043bdc0212d56f1d0a56888e0141c5af0db59cedb67712e2318a2ba9682d2524fb678270fde7993940544f0cdebcc000058395200580400a76842c6c87384b55bc74293bdc01673b6d9c9dc20f12, 0x93ac117a5c72c69acd821a2acda515ddb3ce0926fcfc00003c120240000ac120240010f8032c45880000b0080160e4053b41b21cc85a77083c4b88c624fa4dcdaad16663ddaf071209162f31994dae6ef80000160e548008, 0x3d2399b8271bf8000031e93d200007ae0be20000400b02dc446cbf2e24005efbdddd0f2f7580a769096ab78e85277b80073684106314fccfb7c0718fc46929d7c0f35fc944bb42a588ff42f0d52bc278e874709305a4a492, 0x8400005bb43bdc02ab0011c63f11a2335f03cd289760bd2524930a6097c629dfcb96e420a0e6b7f8500000f1490520a000016058042342ec17a0b0fc5fcff46a95e8541264edc72c65d2539d0464b4162073aac004ab586, 0x9e028208d9e22fc885a7784b55bc74293bdc0039b427bfc4800bdddd0f2f75cfcc29189da1371ee58d3ede68b27da041466664116887129ce44210db515205b7440754415673b6d9cf922b888950abd596110265d421cb8, 0x4efc45f9041e2518a2b8017bef77743cbdd6eaa7e105c289f46d9375a2ccef30f70e2238421045151022c9638a67da0414e28ce444904247654509511a262212f2134081080004ca348100014f4082200000b07411804039, 0x5881786a95e13dd1c24c1693b71cb1a6b360868ab23b46c978f4a0eaf23a465b2ebd99b9c28420010f8a78a40911d32ec8c41d4fd07000011558008e66e09c52f0000160e40403a014ed212d56f1d0a4ef7001b21cda110b, 0x93b71cb1a6b5f124a4a09e1c61ccef45744fab9a32dc360c3c181045640007e3f25a97f35722741c0000b00807202c858d90e7096ab78e85277b802ce76db393bf117e4104057128c4005da042cf97c0718fc46929cbb42a, 0x854b11fe85e1aa5784f1d009305a4a492465275853045a171e299632e89ad072b2cf8f7deea69dd1bd1e5ccd3d3badc85864a2bd2ee17d75f72cf480001613e31711e24028208d92169dc2120e4685d82f4161aa57a15049, 0xd541040004602c02c1d008072b45af4828733224599f371b523bc6e05d0ee42d351975f9590000723208220e00002005816085096ab78e85277b800d90e6d0885a77e22fc82080ae25188008e31f88d119ca75f03cd7f176, 0x7581080000ae25c4634012d8bc81df648b2e10400712e220286cbf20831a0096c5e47c837e6dfc90f7deed97e09defbc80a00013c1c8082163653b84101555a12f8e3bc1ce14f0059cedb670423d2839593db2a28d92f5ea, 0x8b3325354358c1455674bd19c8380001900d5016700009e0e4043db2a2ced1b25e2097ab55277000ecdd92693d20038a0017bef77743cb3b3a59da6a54d2ea9d76b8db8ee085800cf9b69e5eba084fb5dd6e81b20033f6dc]
private def c_0_7 : List Nat := [0x1cd25266b0a72114d070000160e40403a0641cd3b9dee0155800c395a2bce258841368395029b58322cde1b8a108380004602c13c058080724dc7b9b55a2d7a2c4823bdc00474c44fa9deab20e9166f0cf1b83865f27d613, 0x8277b80425aade3a1480a8ae38cb90fc46929d7c0f3170bf928976416bfe0a05e13c96c768e692924a10a2d5e8c689b57226c00007b1a634000059e97be1cc191dee0155800a694ee838718fc4688cd7c0f34a25da0a05e, 0x4cb3c96766a8c033a3a0000993623000007202c0b00826e3dcdaad16bd160422f366636d3eb46515164ccc81386dbad06254cb0500029002d2521fbcf297282949d44cb3e9a300002c02c04712e22005efbdddd0f2f4dbf2, 0x11cbcf4db331b70e788f128aeedb8ff9af39e7fd09058c5b0200032e287674b3cb0e6fc800bae828674733708e8a5a0b4134591ad5029bc3b0500000b0100581c9371ee6d568b5e8b058c6da7d51466640c086dc53ad026a, 0xb409aa1acf231ab3a5b5446371ac0003a016a814de1d9920001c80b0100589b8f736ab45af458108bcd998db4fad1945199902dbb12a65b413e8de3460000e41d00b014b444d8413bd096ab78ef2461fcb39ef3221380429, 0xd708389b2d15e712c4709b8299f5a325e8d64d800039016058041371ee6d568b5e8b1a6d99cc48729f788f1208277b8045784b55bc742976dc7fc9187f2ce7bccf9af39e7fd0905002390ce8e66e1326359f645905e042b6, 0x903021b714ec4ad1a75b460001326db46001a6c20a5e8d68380000b07202388f1208277b8045784b55bc742976dc7fc9187f2ce7bccf9af39e7fd08017e402a000731b318b60032e28f7deeee83b3a58f490579642f4dbb8, 0x5a2ccd798f76bc2384dc5841cd18f0c14902db94b171c4a664eb2659f56d81ba0e00002d68b5e5148b16fc944d052d32d2982800007adf5be0000580802ca409b8f736ab45af4582c6238088db4fabfe5013487f25145199, 0x13c74024a5b82d2524923293b1c185304634b42e3ab3bc058e1ab692e86f2cb0d90000200583902c13c05400db918820c25aade3a149dee00edb60457e3e0cb8a1d9d2dc4b88bcbd361cdf979230fe59cf7994fa36c9b9b5, 0x8277b8045784b55bc742976dc7fc9187f2ce7bccf9af39e7fd0ec0015c4b88c620020c9f94000e7c506cbdf7ba42f7469b7967674b1e920a4db6e3ae4d39f5070e32e43f11a4a75f03cd7f17685482d623fd5fe1786a95e, 0x104ef7008af096ab78e852edb8ff9230fe59cf799f35e73cffa1d81c4b888011b3b7b83bdf8abd61f8366cf9b69d63b379610b47bc20eceab4db5d1c63f11a2f81e6944bb05e929249853045e97703b00002c02c23008, 0xcfdb71da3ae4d242c000413bd096ab78ef2461fcb39ee010a405712e2318a2b80176de676071ff35e73cffa10edafdfe4067d3b738a3d51b2fc882e7c7bef77740760019f8f4842db441400001dbdc1defbf0cf9b68210d9, 0x9deab00187322d591bc3705c14d50841c0001d0320e69dc821deaac004ecc39916ac8de1b8540a6a841e90008d17c30f2ec17a4a4925b8764000390e60c9608c8208410000017bef77743b475c9a49b000002f7deeee8, 0x3e0a9e9000411f91dee0115c7e23494ebe07997641617afe494924765825f1635a32e52662dc0000b1047e59f1ef8738000c8ef7004ee7a74620e1c63f11a2f81e6bf933176936bfc2f132929248b730a62a5f6e6932, 0xd2e1c788f1201500085c4b0230e53ec6226da68820017bef7774457e3e64de7c94881164cc9d6811294440b396a82c000390160200b1371ee6d568b5e8b01c63169a66636d3ef12e2315dcd9f63327a4b8c94826d9cc9993, 0x980ac529f88da0b0bb02f8b28d0d89f681091a0932a87b2a4da4532ef128a704e902dba27489865208618f42317cc769a3945290ab82f00002c0b0080744dc7b9b55a2d7a2c0413bdc0212d56f1d0a4470320ec1cf673e4, 0x11dc7c39d560028eca8b3b9bd2a84449f05e0bc0000b07402388f1201500020c25aade3a149dee000c83b073d9cf934bbf2cf842defc57e3ed0a3100126da68821322dcb462587111c82d1d95167737a5508893e0bc27000, 0x3bdc0388f128000c83b073d9cf934bbf2cf842e25af31b69f4270017bef77743cb68518a2b90441ced19987105e64de7c9451466640c086dc538a33911861f675e2533a39a3a04e000132628c300002c1d00820877b802d1, 0x160580404f074b44371371ee6d5af4581b69f73e073064a2a20459333204e24086dc1f76c6661664ca3e837a56a809b00081137a750b32640000cc880fa0000580802c0e49b8f736ab45af4582c60284d84184b55bc7429, 0x7202c0b04601013d6886e11d12d799379880446dc394fa1cc1913602844d619f6458710bbc089d2ad932e66c4acc49b0000330e0bb80001002d480165a2239af44b02236c9b29682d25209c3f459281619c12701f49b000, 0x5a93344d80002c02c278390100e820c25aade3a149dee0115c190760e7b3b8ff11e2402a003e4d2efcb3e10b776005efbdddd0f2f6bb428c49f49b9b55a2bcc7bb5e1371624e04e83e200d4e8226cf6ec2a96cb666427000, 0xd5c6c3a390b00002c20c25aade3a149dee000c83b073d9cf934b80a801c45f97128c59f1ef90b09c38c7e234466be0799768541786a95e13c1260b49493ac2ae3c532c6e413589b2dc9a53bccdde81380000b83e200d4ef5, 0x7e4415f68733bdc02314571c63f11a2335f03cc5c2fe2ed0a97f85e1aa578e80499292491949d614c118d45372026c8210b7b65599da5e842da472d4c13600005a342ec17a0b0d52bd0a824c9db8e58d3589e44e38ceca64, 0x8001cf673e4e3fa5fa004e20afb417880352ecb45ea87d00bc00008017c478900a083096ab78e85277b800320ec1cf673e4d2e1384dad16bd001f9105896fb62b90441ced03882f326f3d36c9405e0000583902c02027c00, 0x8520076f3df3bd15411e927e1b69e5ef3ab8a309b8f72c636cadcc783eb443770011cd78154628afd63a03ead042014b4946cf0fd6ac95940098c81e19592a89784e0001d8209dee01096ab78e85202b897118c515c193f2, 0x9d226c0000802c0e805e9b353c478902f083096ab78e8520076f3df3bd15411e927e1b69e5ef3ab8a321ca7dd024144041f01413a2c9ed388d91deaa08fb3af1319a34613800039016a400b69b353c478902f083096ab78e, 0x7f91173e45f4a1b30508e500002c0b0080827780082fdbd15788bdfe01096ab78e85202b8941f1006a74de81047a49f86da797bceae28c4fb0e4089375a22383704e029d34d62ff3827844df505a6138000466bd20932859, 0x2bc27824c16929275855c78a658d3585c1ca770720c8ccad44098e500013c1c8086bb55800bdb476cedb48e51c842610c421ca000058084685d82f4161aa57a1504993b71cb1a6b13c38f8a001dbcf7e31c56e0e36507bf0, 0x2160000b0080720e87e2fe5ff0d569369b063205954321600000ede3bdc01aeb18eb0ef0828000160e40404e0827780082fdbd1543b70084b55bc7429015c4b88c62d2e115f26cee28e81ae8e31f88d119af82ed0a82f0d5, 0x58725070cca9846400004f080d646c4b72dc000ef001dbd157802345f03ccbb05e13d252490676084d80001601677800ede8abc00828e31f88d119af81e6b50bb05e929249853045b914ee5b78b7e69c85a9db94e5d8a8d9, 0x84b55bc74290020bf6f4573bdc02352a3eb02e63174080bb31f5712e22bfe1bc702dc642041469746c70882651d918c800096f2b0b51b100053cb516a00002c0401626e3dcdaad16bd160b1a7d09dc4b88c628ae7bcfb199, 0x8c515c85aa24365c160a9a8d4a8fac3bc173d036bc05d984da1c8db0224dd6895b11c1ba63a763204d25acaa362220d39c76a1420ad1a38fb3af110b900053d119b100002c0403a08c4dc7b9631b656e63ad16bd3203b041, 0xcf86d0000e31f88d17c0f32ec17a4a4926084d8c8000018294fc46d6566711f2e076972c9b000074ed02721b582c52538db26e64cada7698e42c0004601613c1d0160101380082fdbc1d8209dee01096ab78e85202b89711, 0x2160001c80809c104ef00105fb7a2af0084b55bc74298ae2e79cb42216720c83333694c91d95a4a74b2968b900002c1c8080827780082fdbd1545cf3909c42ce43b4e22f7c057125a2cccc9b5e0dd4c9e7ed892940536bf0, 0x3b7a2af00aada3c85c396ba417ac170582a69de1b4e4d0d5693bd3353acd1e2636800005d56002399b861d368000058e31f88d119af81e6998bb42a0bc354af09e09305a4a49293ac2982315b8f14ef016372e9ad4ed19, 0x5f03ccbb05e92924985304be372cda0000160200b1371ee6d568b5e8b03962bc62e23c480504184b55bc742905e1385c9b40e277b8008e0229f5da001dbd155ef9936f8f3cf0c944da6667520b000b04e41d9000020059de, 0x924c2982453417a3d8ade072e94e86c421cd085058001c6be11a1760bd2518545346677800ede8aaed39cd32cfc569cba53416000728b909c104ef00105fb7a2af0084b55bc7429015c4b88c628ae6d1da7393b282c71a34, 0x67a58e500013c1c80809c104ef00105fb7a2af117be1db80425aade3a1480ae2518a2b8e51726d1eda3b67682c82bb4e734cb4b3424bc5687cd8780a2e40000b01077800ede8abc02ab0e34688cd7c0f36d25d82f494, 0x3bdc0212f8e85315c7c9056ba5c14d758a10ef07c8000160200b2d16bd0e4270411726e0a899daac6f0ef00105fb7a2af117be1db80425f1d0a4057128c515dda7391cba5b3f342326f3e4a4594da7b73e7427f25c07c8f9, 0x61514c4f2331f81385c95133a0bc3b0413bdc0212d56f1d0a63169708af9367714740171ad7066a2b04645fa0261700004e05e1d8209dee01096ab78e8523e74b8457c8d77673a01f20021c84e0822e4dc55637800417ede, 0x1410612f8e3bd0a78002fdbd154270b9378674a88f91c68d119af81e65d82f494924c29824530b85f6e5bb4216365cba9d86a89a91e5f6600280000b072023890f94685d82f416e22354af42a093276e39634d638d7c494, 0x29c8fa1d04ed4ba920305c000524504ad09c000058160108d0bb05e82c3f17f3fd1aa57a1504993b71cb197494e741192d02acced6a6aed1e8ff4a5894486ae31c841c81040043e58e0bc0001601002c1cd5600318b88f12, 0x4688ce53a028a313357176854728bc9d0a1c1260b4944651c195ad001314e253782e88ff4987691d6a06d009000f8df52cbe0562df3876001040d786185e38d209781a06d5194152ec12909a164e4d862623193512a32851, 0x35e3421ec392ed10db0c829311da2ec300c30bf400e433b23a4652eb187e4fd373019abb47ea536c9c9fbf7c4eae76320504231122344c01213ab104e0006bc30c2f1c86760805c0187e0cc0483387e50c9b545e8462223e, 0xe27a7cf2d38176362c529f4ea7eb1354496b28d04a082d059c18050b0400b1c6a76be0080005c84417000100e701700005c0520a4000b90520a400029e660a400029e642e40005c6da1700036f0b817000407e6217000006, 0x4000030e41cce55c000c35e38c682744e512a324436e66da1782983b0802e55987ad4cbb3619052623b21188d040a717846484e4d43a1891c204061889131cec30b2a677be5f7e01a0155e5e268fa84725cd2ef89ee457, 0x1838c682744e512a324436e66da1782983b0802e55987ad4cbb3619052623b21188d040a74088610d0bc4a673a9f7405f78ab978ce802e059ff81b557ce5a0f1452481a9b4a0a37bf0a3b5f13d450b42842ce247a27709c, 0xd978276807c6fab813e7e07154d78d02ec28e1ec39886d86414988ed176184344fa390ce80c4e5129cec6442311804c102f053a534086aa789206947bf0a3b5f13d450b42842c95a01697002004000031af1c8399cab80, 0xcbd14afa634a5d89a56a000a3bab3f940012003403e37d5c09f391572a398d7b8d01838c680024e80080000685e6bd55e5ed006761cc431a05d9b0c82930139f1beae04f9c011f83f28641557b9464547339556189801000, 0x1cd156031af0c30bd55e5e1c8675b98290186da0e8e36a7082218d00b85da1ea74ab2d8451a7290512a324988ed11108c4c88d040bc14e46484e4d43a0125a33fedd0a32b51048c75f3876e29f4138980100000d26217aab, 0x7202b9806594e0bf957027be10519d56002390ce8e6788a8e75b344499d785b30004c78048001480080100000d0bd55e801c8f8df57027ce454733950047e052ed37017d0ffa1ecb200800006005a01f1beae04f9c8ab95, 0x8e473cde06163d97d328b90000e42e32eb46184000066ae1700000b011c0d1a1760bd0586a95e8541264edc72c7c092e88f5f124a4a2331c6a8f93224311a5385b23ce2b73572642ca1102700001002d32c3553a0a40000b, 0x2c1c80853b97d1304e0000e40400b46602b95065aac00464330547c99f543544c9136052377868cae5ecceb4b420800072020054a705fcc3954550cb0b2ab001e05c5def8410120a4272c1212322108b9d0c0240000b, 0x103f005730e01ca832c2c082f6cab33b5a9377a9bbc3b297a10cff77a1040000b072118054a705e8ccb972a0cb558008411c8399e22a39d6cd1f511dceb9d1a0611082000054a705e1942084e52a0d696f06c2f8794d041, 0x646ba2ec8da001cc395455e010b0c83b69bbd4c208000168d0bb0d52bd0a824c9db8e58c2f4161c602b98700e550b0048418d0925db6d5d81b587ef537d41ea2f7141b2284048000983646c8004df012880d900013c1c816, 0xb20414e790b000066d590500002c0404f0736f5b95c2c5cf6c8000001002d7c2342ec17a4a4926463f0612491c6c2a298b846755800c7770ae72b00daba43ad1ddec1f2000a780f8d038c7e234404925371763952524932b, 0x2bd0a824c9db8e58cba4a73a08c96802faac006c810539e59c0000b02c0e40403a09e926342342ec17a0b0fc5fcff46a95e8541264edc72c65d2539d0464b417c492928bfc17a33aac004613231f36f4801a1ce8d8c568cc, 0x7b659c0004f02c02c1c8081f8bf97fa33aac0063bc6e70b580661683459a2f621e3260000cdb12d00001c80807413c0b00b1f8bf97fa33aac0073a36315a330b39a2b7b9a1c2967000020058164685d82f4161f8bf9fe8d5, 0xcb5580090b2cf11642813c22d002e0dd377623369cfa46374000160100e42781388a3f17f2ffaac004b40cc1bb0ee468dd00002c1d00809e0e57c2342ec17a4a30a9248cc71f30e55157801673276f480372600a3ae5dfa, 0xe4eedf4a70bda3d1c613231f2110803db2ac8ecba843a64da4aa4423be426568dd00002c040460720580480ae611a020f02e07cedd42342ec17a0b0d52bd0a824c9db8e58d2ef2a7bf0b38ba4994ec517c494be2ed017972, 0x23f4ea22cbb87e7fa4a4598f1292c70af1f2000058160100e427809015cc234041e05c0f9dba84685d82f4161aa57a1504993b71cb1a5d11fca9efc2ce2e92653b145f1252f8bb49247407e2fe7fa8cc71c550cb558008dd, 0x4bbcedd40dd23a8934a70be8f018220da7b65587cd7b44010c2080029e03e3446e1f30e5a98fc4682d124a6e2ec72a4a492646ba2e28f90002900794f0330fa3946872b29c088d0c385d87b9f26c228c3cc4ca9f127a7149, 0x8e031225174890ae15ef010580001cd56ce8cb832801cda73e9190b001157807179ba6406e8000160201c81609f29c04b147688d0bb0d52bd0a824c9db8e58c2f4163a03f07180ae61caa2ac2caad1a020f02e07c5def88f, 0x4665c8718f3608f92e5d337b65592f09e1178aec49a7e8e550168000739d25402c0580001c84fab6cbb8034f059830160002a03f0b923305b064b98c688e134cbc241fe6bcbb062830b422882c82c38e07c4d45f0a94b049, 0x4308b906a8ea8c22c00039aad9d1970014d51ca9186200002c0404f07205aab00ae61caa160091ba0b021f0069e42e2a841e7329d8a2f84685d82f494be2ed20b0fc5fcff46a95e8541264edc72c65d0e82325a0c2a4902f, 0xa6a0b4000080160e42783a02c5d57c2342ec17a4a5f182c3f17f3fd1aa57a1504993b71cb197494e741192d0d2917acd74708622e5695613c0020d88b1160006344709a65c7f0bf1fe6bcd90e31b86d8dba10429d310af4f, 0x1580011a1728482fc748ac1977f44f00001002c0b0390150b39872a012374208658abce4ecca76288d0bb05e82c3f17f3fd1aa57a1504993b71cb19743a08c96802faac5d48582c05bc0b81bdf0c427ac4224e4e6e2c843b, 0x8c0201caf84685d82f49401529c179720cb55a374458e42785f9a02ae6086e5c51f60a299e1104c8a46b5481fc000078280500001582805000007b281f6000520fb1b800005839aac006930ed19c6a0828ac17e00003339, 0x2ac8ed1b1006d2a55c2d0d1160001680ae6002795455083ce653b1405e196ab0fe1fe59c5f9cf3796207f0000734d465d7e2ce0000b00b07329c17865aac004dd9a09e5622bd9ab39ecc196523cd0171c2e011fe0000b00b, 0x1ba0b445ec0ea6c8f817037be2412eec9e4fa53a38447b68ed2f532c5c5694aa530120001d04f0720580400b05a02a16730e540246e8410cb1579c9d994ec517c2342ec17a4a5f19248cc7e5560023fa8791d90a22d473db, 0x1cc56a1084100129c17865aac0053283505b48ebc9bc0820021f02d05a000033439477c954e1e05a0000584f0720211a1761aa57a1504993b71cb1af80bd24a4a41694e38c05730e551578006585955804bb4be2c5020f39, 0x65822f340dda5a22c00039016022ab001cd19d4d022620b434ae0dd0000e40400b659559984a705e194009a31dae08731052b585cd0157232476428dc116000230390160200480a94e0bcb9065aac007033400b81073a8ed, 0x9c675e21dc6680098f0410000e4041d9aac9967595aa08ef4675a737837400039016766ab001660cb045e681bb4b445800072020059a31cd69f9308b0000e405065aac1059832c116a55c28dd0820001c80b0cb55800b30, 0x3b86747f80009e0202303901419420ba001222c6eca705e5caab0017b65470334568017135472a463f800008582cecee35a33a3740072ae600fd127027bf40f5e88b0000201c809d2f29c05065aac76420970676c50458dd, 0xbd05871bb67c9b576b0fd8bdc503d0a11b25a000697015cc3954558580fe03224cffc0b81f177bfcef506bd1b4e8de1e7e1fc0001c80b0120283284174022c7f0ff20039064295cca22c000391fe3906404e200000043ee, 0x150b398700013a5c458fe2d01947f9001fe00005a342ec354af42a093276e39630bd0587180ae61caa2af02e06f7c4825dd40257a38442000001c80b1fe400720c852b9947f800016926342342ec354af42a093276e3963, 0xbd24a4a00a94e0bd198fc2e5cc38072a0cb0b2ab0011171a1248fe2d19ff81703e2ef7f9d8c2647a81740ff7b68eca8b3bc0cda51485c2e775ae28266ff48286f471cd97c4580007202eab38552a19400b400b99d4b9800, 0x5348cd19bc1739d4644eb77a3fc000390145ca5382f01222cbab2e216194310fed2fcc38072a858401f5168082e802080009e020230397b65459de06b1035aadd37af239132df81fc000278460100e405809d2ebe11a176, 0xca0a47e2fe5ff29c17d5600204d97674a4668f3aa9506bc1af3e171162a3930fe0000192f88b001ab7563b20820001c80b01529c179720cb558008091165d5976742161887f0411fe399e26759d60240000b072196ab001, 0x82b71198d52bd0a824c9d1c6c2a29ef549e3f17f2ff94e0bcb90651fc4014e84e11662064e716b43ec1411dc234cc6b026a8a42c000160740e4058081f8bf97fa9506bc1b0be011508a7935e7310400000160720201d00b, 0xd6a4f01526acdb68cb980007202e1cc71eeb56c15168c371b8b4000033630b400002c020a91c492916485800015cc3954551f80260fe8308242d6a0090000580580809e1181caf84685d82f4949240260f80ae61caa2ae83, 0x8bc6600000ae61c039542c768255d9e97804f7f44be47d517b8a65780865c0004f0740e40400ae6019795455012d94b9951436f6e1cd560025a0720e6279070c100001613c0403a07286dedad16bd0e741a4f08242cb4014, 0x920e90da15ab4547c639b700002c0b00801202832d5600323476a53bd94b70c0c7ac10ee229b400053d1b9b20000234bc55cfd9fcdd7177eeff350f07d2cfccce000d2e02b9872a8ab9fb8042cd41009efe96d139f1fcbe4, 0x8d1cedd09e50001b9689501f88f8a8000072608cb80ae6019795455012d94b9c2cd2e660ce3ea36e6dc0004f0720e80418232e6634ba1b0141979872a8aa025b29737b74caab23be010b000be4ecd17b8a6bc8086c9db696, 0x36e86c05065e61caa2a8096ca5cded982a655591da36e726d0ad2080000e4050096cbcc3954550cb5580082a3a67e79c95a1da4ac671fe3fe0000583901169e86d2dbd855cfea1caf87f800468743b01f5702e06794fc800, 0xca004da51fbca6d0001b7015cc104468743b0104f02e067950480009e0e41d00830465d0d80a0cbcc395455012d94b9bdba655591df00858005f27668bdc535e404364edb4b4907486d0ad5a2a3e31d0480009e0e41d008, 0x76c6dc0003909e0e80400b02cf6c049371ee6d568b5e8b0029b28114fbcc395455e00196ab0014365cd1d9513054c8cbe7e36e540ffa084131a0d93a1daa6d1dcf02cf85bdff70742510884b7c3c2552751f63040000480a, 0x15cc2161829bb1a0dbf02e07cededc1f2a2cecffd5647602568b5e904044328016bb4c9041b49228762148d25633b380ecc315f21dc7236800398700e54ea36af53773c09040000720221aad244d5e4ff800e61c0395753, 0xd41a5dfb99cd1e65cda0000160e42781601002b9842c305376341b7e05c0f9df2a7bef6e0f9516767feab23b012b443280136889385ebdd2828e033b9375aba9907188523484cad3e43e7bf9b400002c2300807413c1c816, 0x1ccf123ecebc4c6d00004f07202004c39014196ab0017b660a0f9516766d1049681c83989e41c3040001c84f010f6ca8b3b3ff5591d801a64e82210ed4a69c696a0900002a161829bb07c04f2a0cbcc2341b7e04f7cda67f, 0x33ab4d4a835cc082c00039016024050656ba0aa1c96814ef109e34d2729ab36d374160000400b3040261c80a0cb558009705826d014f26416b48d19bcc4cef6759b400002c04029e4c6696920b00002c04c39014196ab001, 0xcb0b000b5d36882f4b83f80dc0b81f174499fdefebdd28fdddcbb78be6eb83ebad42fcde6edc07e00005846072024050656ba0a968b5e9050e5058c89e04f284a6acdad349cd374160001c809014195ae82a304d961ca0b, 0xc4c66932a0b0000e40455601448e46982012d9432d5b57d816fc81306b54529a4c41a0000420b4d5114cd55157c5a6bd20b0000e404537cda5a4cd551ab604ebda0b00042491c8d8e473cde53736800004009015cc395455, 0x2c78eca71b358757d16210000058058084fb0e49b9b55a23ddaf4585ba5f24a3cfe3c7726ba0f00000506e8641c00004556002570de4423fe834000390160241fb33304029b2c390cb55800c8d1da4ac9190936882ccea0d, 0x32e66005730e010b032f2a0126734bbe4ecdaf1db45e7d5c5202657920e9199d3226e3dcdaad16bd1624136502236d3ec55aac005d120fd75b5b6563b2b4721e695314c6cd778ed929960cc8f4810840530002ec3dd1a35e, 0x88b1cab05089228500003a01002c04c39014196ab001c3aaaa48e26bd8a568adbd4280000b0085207b4f54599412521fa1000002c0400987202832d5600256a468ed2575db0e9fda6b7b2b05153660000580802c0e42303f, 0xa2ae15c15e73300000583907e028328096674cb9872a8aa65f3f2d16bdc0216556d2e660ce3e47d5d9a2f714d79011db657920e90536a1494fcfc3f07366841070ed428298000160100e804c39aac0064692b42986063c3b, 0x8aa65f3f18226e3dcdaad16bd161b2c394fa67665deaaa2394cc626ab6afb02b2e367c1cf618d8b38b24a3cf14c0001d016016028008654ca0261ce2657d56e3466d4d4046162aab1f860e4e1d5fe82087cdd3660000424c, 0x7413d4d468536a9a6ee0c69e6cc0003901002c0483f666029b2c390cb55800d3241683935265cdb0d62142714c186bd2bec4d7e0730a6000058058390115580503f0ca02599d3200282d074358849328ac274ca29b9872a, 0x7ecccc11371ee6d568b5e8b036cadcc7014d961cf30e001961600152a9941a99a8e473ce98610260a8bae74a6fabcd9a0841717a6ef144ed519922149288540043e51a8500004f074d3d5c60c4160000b58fc3d86104000, 0x6ca196ab001cda6ace7969d0d23491d51a2a04d29e0152a8580000b0100e4532c1aac5c00483f6666080536587219400a15c4c68c76b85704398cd6603309ab36c352eb10a9b93942a000058160100e41d0a6583558b8009, 0xc3a3d82ece897009838b1bc766700000b0100e41d04f2ea04c532c107e60804ad10150b2a8468537374219b797065c3899700002b95730e04f7e164dd83e02432e97cffa81fb99cd1e65ccb800072020052beab71f4c1009, 0x24633aa8a4c4a60d416e018d0cb8cbe1ec3031e8457c1ec0d90eb379776c8219e0e2e6700002b06c0d800008072058058460148555f55b14cb06ab1700120fd999825a2d7a41365872006d18132eb4dc7c19741163dc2e18, 0x8fb56d5f68691a48c6755149894c1a82dc031a197197c3d86063d08af83d81b21d66f2eed90433c1c5cdb8000720202781614cb06ab17007e608050096cb0e798700e541961600142b1f6adabe42c6723726a88b1cb4348d, 0x429250d980029e7e8fd0003f49dae11fa0000e40400a304670ce80907eccdb2e6002779cb49e036f56ccba084140021f20a3c00001c80809e05aab19c3782996097007e608050096cb0e798700e54196160018dc9aa2299a, 0x42d436c151549865ec7e18c3a3d82ece89700998ddc107e000058160720201d1b7338676ab0a62e00241fb333044dc7b9b55a2d7a2c0db2b731c05365e61c02166600260a997674bce780b4a0a36682105c5e9bbc50fd324, 0x2c1c80830402804b65872196ab00114c5c1609b707e6ac7c03570589aadad257d60a868132ea932a883f0000e42300802c02cdb99c33a29960d562e00fcc10095a2d7a4100a6cb0e4328013671dd4ab85c4d56d692be, 0x36ad7a2c1631b656e63b650230e53e865aac004d583570429b134a8a4309ec150d0260aa6408b029d3489ad35ff0dd619ac1569d8e09f6d031c2043df1bda5277da452c098655cfd50c906f00001002e3ead253b4100a0a6, 0x8aba0c20a4f83e0249b8f72c6d96620111b70e53e865029d3489aff86eb0ce09f64585de38c083582ad5b6818e0f7f4a0607ce32b416a87ca2ac0000b0720201d01608c0256883f83e02b9872a8aba0c2086e49e6089b8f7, 0x1022cc443577ad349cd5132e0001c8080160e82300ae61caa2a83fd0693c0498215732168c1f0821b9af4826cb0e432d56003c9845988bcf1dd4ab85aa32e169e26d5e175514a8c225dc000390100580584607e02b9872a, 0x83e60804b650ca3781347dab6b495f0a6a08a5416814c027e409b5104c0001c80b02c020230de012b441fc1f015cc395455d061043724f304d7a413650ca2ae642a32ee67ccbd0469a4e69bcad2d228c144b704d91813000, 0xaa2051a89f9232912aa8090000e40455604d1ca22a6a8dc02b9872a8aa0ff41a4f304025b2c390ca0046f0ab33532254521c022ac0000807202e3ed5b5a4afb00d04054051a88de0000e40400b07e02b9872a8aba0c20a4f, 0x84b55bc7009002195fac57f24f70c3eddf2cf29cf75104c0002780b46602968b5e014000a7c3101400005808aac004057300cbcaa2a8098726081fc1fd0693c208268dc9aa22c721563e01ab8214d89895c27d0d435a688b, 0x468be05c2fe2ecbfc2f49461514c6f04e1c839f418ab0000e4278c819307c6f00001605800ede012f8b813df8ab5593ec390224dd68814c4d4e56997083fa0fa6e84226bfc371ac586706779f61560003982607e000ef700, 0x3380000583aaac007981ab06ae0855982872053136162e086e0f98200013c1c80b010f6c00ede8aa025f15561f85df2fa26a1a8ee0fe845a8608000e35f08d0bb05e928c2a298b81c839f4197700005800ede8aa2ac718fc, 0xdbb7e997674af348ce01b7000022ab00158242610a0e86a0a62123b3660001c80b01155a1c814338b04848c8c2d08532a0e3380000b00b0284dc08c394fa02400ede7c507c4074d082bfce0c71359a65eff023bd1a3a53a1, 0x493cec7e233aaabf97f8ad1996b2fd9a21ca000d4a4fe61a0e2a8e7000608ce0e3468be05c1760bd2518545336e390738801000001d03902c608ce0fc5fcbfc6f2330120076f3e2aac6ce0f8801501056a02909ca55c9f06, 0x15580090500e04484007000ea9e569e33800000ede1ceb05d01c83040001c8080160e827816aac0076f0801ce424642c1a6483a1ac4243d456138e44cb7e19726abd4025f17303563e1c105c499c0b81861c4c3961cc68, 0x34ae2d443524922d2de9b70000201c84f02c02cc14dce9404a34457aac0076f0e721232160d3241d0d62121e65c9a9068e4bd4025f14038abc0b81bdfd85c9f4a3b3cfcf0f3fedd339ba99d35800e6eef1da36bd49d68807, 0x9514230e9a31ca0000400baac0068aa581008b4768e5000292f98800000e40400baac0076f0801ce391609091914c90726586b7e22132e84e394c10129b801cdbaba39189afd38500e0021f2b7390000040390177de8ae12]
private def c_0_8 : List Nat := [0x100e4058e54922d0dbdbd0263940001601013c05c68aac0047e249168bfadee6e5ff454665eca3e3b4db80008c0580403a0171a004d560030e408ad16bd4e43cc82bc66b47d4af18e4233fbdc7c4e288c7001cb6f648e21, 0x160e408ad1028d7afc5e31910ef4d1080827e80003902c118058080cb373a50128d115c1900944cbcd973341c63f17c249168bf9fd2ff0bc37a4a49261514cc9dbde0b214725fa3c000005808aac005c2993bd9454c9800, 0xf25c020f9877b9e5b97b9eea201c000070cb15c04bf506500e34012e95370729e058307f4d3a10823940000b072022ab38552b1ba3b8659b9d280903201300c009e03f49245a208bd99d213dff3c00023424916864d04000, 0x2b54c8fd00001115404be28066e9d90fccfd449e19e000041b68106000025f17027bfc0e2ac0383e6a74d684d32ec872ebd76f17f6bba120db4768406208001f3be5d5039400009aac004038657eb15c72c25f1c77839904, 0x8c02cef00104db7804c5784b55bc779230fe59cf751795c02a9707208f8b6ef027bfc0e2ac03449af74a3b78bfaeb6bc0620c780413a14c9a3f3f3c3a243f21ccc45a2ccdaf4823f4fedc9e26d7ce0cf000004d55895970, 0x94e09aab00162961cad34d6694c88cb306597a33a95734641505000072118059e03bc004136de01315e12d56f1de48c3f9673dd45e5700aa5c1c823e2dbb0e568b5d666d78fd482727898d18ed334569354f259c82000039, 0x13c000040264eed68ee19d4280000580804d5580092b84e56a86b4d23222cc4244aaa82000008012004136de7c477b80425aade3803c57f2461fcb39eea2f2b6ed52e0e410f0208466e4d052776b4770ce9e00000e405808, 0x3786e05fd90a6a278003b3e8e1110a00002c02c042342ec17a0b0fc5fcff46a95e8541264edc72c65d2539d0464b401780104db78ef0097c5c09efd564288908ed9a8dc9aa22c720c42785f9b834055ddea71bd8d3526551, 0x83e39f41e840bd4bd6a494925c985fadc1175141300001ec845f80002c0200580104db78ef0097c5c09eff038ab558718fc46929d7f1768540bdfe85e1aa578e80900930591949d5a171cb19744ba27904b14429a52c4f27, 0x35a01c133b913c7835ed907ce820dc0dd3b95e9eda15000027804577b9c09f3f03352aa072a080010f9561e00000041fede1cee804f000016020ef00701355800826dbcf8a2a9e03563e01ab8241189a1cc4f1f88d04f176, 0x10f110b1b32a35390c0007886ce7fbbd42c0001c9b31906cc0000687d8d103cbe40e0001d00b02c0280404f0720247d01194e8d0bb1d0464b402f41627ebf9fe8f88aee6254dc72c65d17f8bc1ae0041fede3bcf8b813df, 0x120041fede7c5c0f817001f03ea2b93f022e617f234952bfcbb42ab8e4b82f1d012058e0b61f4ba8563ead240e88c739824135390380001402c0083fdbc77804be2e04f7e2aa1883fa0f42699deab51d929dd2416111800, 0x5a21247e4702acb1aa2edc21a3940000a010a400b00b0120076f3e2e07c0a2aad27cfc58728df83fa0f422a838267ce20359411654ec3f928559af0fc5a237c0000809e02c1d0395a51f5e21511be37c0000a02c02c041de, 0x41256a468ed25633aa89fea2a39400008003b78ef0097c5c09efad28fa37f5ee94772568729513b341072800010a401d00b08c05800ede8aa025f141fd07a11d91c1389a4a502325871661fa96929249af0bf5b8a4cbb42a, 0x6ae4d046ddd7a439dc95a4460000404f0720e9eda1b5a83f00a16842a0000400b8fa85a0fad20134116a1501f92b168d392a000004001dbd55873982740824ad48daa34de2290d0000e404001dbd1f6ab0e51ce609d01bc, 0x8aba0d692231f94bc3929d8ae0d4868000140200b00b07413c1cad2ab71f4ef00935a0076f3e28aa39486a1683fa0f4215042a88c7e52f5fca7414aff52a2a064b1ebf4cb87280001402400ede7c477b427027bf1f4088a6, 0x4460000501601002c1f8e55a51f4ef001dbd15404be235b07f41e84447410a82d42163f1af2d14460000400b0120041fede7c477b4241faad1f4ad12b1db54086f505a95d87e61d87288c000080160240083fdbcf88ef684, 0x720201f8e5aa11f400ede3bd096ab78e0126b4ad48d1da4ac672231ce608d45378e47f926457f2545cc3f51f2c89cd400000d08d1380007202c1fd560026f0dc508af90e4561a8350000042d28fa0fd11bc436685a82151, 0xa1b7ed0f038000058058390100e827a342ec354af42a0932747e2fe5feff6ab0018cf9d50f0389782c869622b026981c0000140580083fdbc77804be2e04f7cd6c7d1ca6a1dcebd13c37d0b41fd0854086a151be00005016, 0x1aa578e804982c8ca4ead0b8e58cba5909e4680ab8382572a213d0d31089b3ae74681826c10cb8e5a19a688baaa0e00000b072020ef009003b79f17034685d82f416e04354af42a093276e39634ba243805565ca0e1130ac, 0x7c477b813df773af78b5563563e01ab8207129f132d16ca4ae5452184f4e68688b3110d5220e5d0d1ca745820860e00034d2335547280002c02c1c8080021cf6f1de012f8b813b97bf55a1c82f3c03f11a2fe2ed0a9fe85e, 0xe04f7c6f826070435dc89e8afaf4393e74103f1ae90d0000280b0083bdc00049ad00201c130380e715f6f3dce04f7ddcebd7ce821d035d21a544ceb5a21a00004456a6e9aa22bbd1ca434000390160202780104c1cf6f009, 0x33a1dc0004f0100e405d56002f6d1d9516767fd0b4eb6680e2868e60700021f038070000036340ef7e01c000010024009de07fb79f17027be81c6f90d00e0981c3b913daf5f3a0846cd68ee19d04c0000083fdbc77804be2, 0xaac004ce8e6788d3675d3788b54526197a1a54000026012f8b81f3b7bf15c090df21a4340000a01602023398952fb234703e4fa51d1e7e7879fcf2eae3743f11a0727f50a8b285a96e43400012d85b0de30df000021ad1dc, 0x3500000415026326c3e9613500000453705d114a800000e026ab001dbcf881c07721b7df8110d0000280b00b07202000ede7be025f100735b5583bdf7449af48695006bc981488b310898cbd518ce6f1a6e8621a0000400b, 0x2a11168ac850266ee9da074922d0c99012020000400b0751a21c8c78f57b248a070000581c80b014098049ad33ba38a817536eb469c851958770000097b86a3801a800005805008016024d6be27146a11a99d4b00b9a8c77, 0xaf2bcd971b72020001c8659b80481950f2eb5ecdba6a5e75e4a800002c0281c80801609a3400935b558009a8cffb75c21dc2031de879756a26de22d155a2d7a9c879bc72bd039010000281c80802c09a3400935b5580082e, 0x4bae8c225d00de06357007001c03813dc2a00000580821a542dec77d1c0b8a882e0000e404485027608a800001002e37445b7a4340000a02c13c0403900e098049ad21a0c832bf58ae04ba54dc202f6ca8b3bd1c5429ba6a, 0x192382e0000280b04601613c1d00704d1a0049ad807558009011f03ea2b812e953709f811730bf8393107f438d1a2f81692a57f85e85571c6b8bc82d252491636142fc17032befb781c1507c5155ef8907cfc0f61694, 0x2020000b04f0160e40446801300eab0011c63f11a2f84922e17f1765fe17a4a4926142fd74453baf52075bc81997b33421e1d60000400b0cb55800a4c1174348080004d1a00480783e0b820ba1e95cc3953e2e05c0cf2807, 0xa726b4088fa024d7af1caf18f0e66e457aac006f64919c7876542af27e0c903e218dc64c0000ba1bba92293f0000e40580800e09804d56003cc032f2a1f00d5c13e21cfc0b81f3b2023ae1cb33c4c4ae13970a1b4ca1aa0e, 0xe4feaf65541d617a1395ca2a8786b8bc92924a7edffcd02fd7432e1980d2eb0dc3b80a0195829769aa46e8635000007a913b80000400b072406ab00187264e13a1ec4d7fd799a80000280b00807402c1374a8d0b443c809, 0x1697b1038000100e6ab4272b887b8ad803b80c9799b73b800004039aac878ae4270120076f19a7c50e76edb8795ba8ee00002c028230080740e42780b0124062bb9895209a6e74a0251a0d6d560026a07e4a75f09245a5c7, 0x45c00004009002f71f1118e00771169614460000cc613b80000b00a0100e82780b07209880cdce9404a2bc680126b6ab001350a5532b933b881e1c8115a23e9af5390f378e578c7bd92450ee1d9517f71082a35000005a49, 0x16971d8a51faa833082edde46114dbdbd0264140000807205804d56002fd6d1334842cc2919053964140001601602804009350e12ab0ed34609880f4a02515e341ad002045688fa6bd4e43cde395e88f6ebf523da1a21435, 0x1de36ca2e00011805c68013558008e31f89245a5c77f56f4b185e0657de0b6de2a1155f10907cef7f81e944ba850db80001413c05839010024d4384aac01c809a91cce14769a38aee62548269b9d28094680028ba53a49, 0x35068dc2b8420b09e8aa3b36f0e46d8115a331c7d35ea721e6f1cafa1031d3d491b8b6f41422fa1945c0380045f7dde6231dd4ed9df6dd45e00372effe02fb118800ee5dd3bba2e77c8bddb6e5e02fb37fa2f001dcb7ba2f, 0x4fa7da0bc399890215b29618ef2168c680f23dcb1d15b8b6f414205bee0aa86105e4093066ec33500000766c20a00004f4ae61ca9f1703e05cec8080002c0280403a01609a3400935b5580080720315c0974a9b86a5cc4a9, 0x794cfdd0cc97c4f7df9287581b7717d88d12f0d6c23c462298d4000352675d9e4b4620000403a0164dc7b9639890e53ed562b909c00f0076ca9b81f02e8af7cdbe2434c6dc0001987d20cdb8000160e404011244b0d16137, 0x10119688268d01e46d9372b731c04d396bc0447d4c48729f6ab21e2b909c03d5b35a005e45e395f4206391f2449e95549155b0dd61c703ec8b20bc089022b95b4f652c6a23729570a6df2473045dde2cbc57d879eead4e6, 0x98e0269c8111f49f6ab5152b801eadc7d04d1a0d6c030021e4d4012859cc032f2a57c931b2be2e05c5def9b74d5a1a46cbf04f534a9c948806660414e9a247d7f9cc9c73d8571a800013e745820866dc000160720280583a, 0x93b71cb180100f29d626de7c417a0b2fe5fe38d6947daadc022af03e04974483dfd840106fbc6e4e8ef5d69470685075a1825c8600000804c404d45561f0e09260eb4620000500b0100e40b1371ee6d568b5e8b058c6d95b, 0x8fa09aab00194eb12210ed4a60d4094dc40e6a0000390100582780b04c406345560034550f1a81f89257f2ff46204a6e0b44317dede8dc70a333340dc0000580580804c404d40fc0128c62b8729b80491a1761aa57a15049, 0x1b801d6947d35b55800c5702578e579933463b5c2442446fd76e8260000280b00807413c0583935009880c685a21e404d3935a0447d35e02578e578c79b90e46e007ab6004c9dec52b2450ee21bfa0a8c980001037003ad2, 0x4c0001c8080751a15f55be61caa160097c5c5c3280700236c9bb6518e56f00e1e98e04d3d2aa923baae2dc35e209800008017558008075a43701306506ae0a868070000580400b01409880c68350b443c809a72d78088fa, 0x12f8b813dfe0619403a3494ebe0759762d28a42f1d0c03252492320c42fd742d0a77198d1727b6e1880000b0720201d04f02c02800865a1a01d5f02d2031a2add569d710891a9504c3f075afe2d28a57f8ad19987abe9a2, 0xf5580099ab01c561cc4f05e17300a342ec17a4a49217ea3b1a82d00002c1c84faac19400d0d9d710891c8d52bcc39542c012f8b8b807ab6af816c68202098312d16cb4e43ce0199e10c130000720200b00a2031a395730, 0xaac00686a954cb3ae2148d2563389182605b1c8e79b483e39c176840c404568b652e74e437504969d348708c5ffb74e08591374086e02600053cb10dc0001947e4a7a5eb50179001fc18800039075cc39542c012f8b8b865, 0x20056b433b98e473f5ebe72c50e47e52f5a8d68558ab00002c1cf30e550b004be2e2e196ab00194f89968b659514869c9b72c40000424431022c9c8e52000014ad2dbda26c0000b07205805730e550b004be2e2f15780065, 0x73558de1cf8e4404328012c50e475e751ad9d1985a32c4000040ab04d0d4c408b0ca01eab0014884004da532b5a184f1bc42c26c0000804cb4a1a988117cab980097c5c09eff030ca01eab00183e39c176843ca9104da53, 0xa737b6545215ff9fcd41ee3cbd547580009f1de374b4b0410cd4000072020958ceb4e64c0000a09e0e40410144cb48c408b013ca9f106500f00eab0013785894acebbda859bfeddcfeed1b919cbcfba9edb3b4245880000b, 0x3353ae391cf37885999da3ce810d05dfb9c86881300009f2a290e09a4a10cb1000072020058162031a16943531022f95730012f8b813dfe070b38b86500f00eab0012c464f4334d9d64e6aa8eb87204568b6518f8988f91e, 0x7cef9455c1f1ce0bb4206ed5070e77bb21560001cd5670a01c7335dcc0ccc5580001d9dc4d8000100e80583909e05805730e550b004be2e2fc0032d5600209a1aad244c2ac4dc682023ad24c9143b0e568b65a721e4b1626, 0x928c2a298d52bd0a824c9d1f8027953e2e6107c7382ed09bd56a0fe1d60000b00b07213c0455670bcab980097c5c09eff03859c5c328074fa36c9b9b55a2d94ad8f76bd4e663c5896810c13e352a725145459333205b709b, 0x5e38d9a3df8aa01eab0e61d6c5210c84432850758000ca0e07f8eb0000eac163551c3740000894e8d0bb1d0464b4017d5670bcab980097c5c09efc2ce2e1940382c8ccf9c758e6c2ec506e82c00002c050e35f08d0bb05e, 0x4cb0d736c4269a4e4558e31f88d253af82ed0a81785e1aa57824c94925275850bf8a60b06eb401d707c7382ed09bd56a29d1ba000058080728d0bb05e82dcc004f2a7c5c0f810d52bd0a824c9db8e58d2eca73a08c968090, 0x1da004d18ddd0ccd1b2b40a463ac00039074196ab0ed00268f4347d70bcc39542c012f8b8b807335c5416c3989e0bda0234c025d82f4949242fd4763505a0000403901402eab02670a3b79872a858025f17170ca01c00a6a, 0x8fad36759396692a2908ebc0204f3a04369e0b2d927d1b6046621375a2788d30fe2b63de9cc08c0131cb1cbf26aa0cb488ba942ad3f9dddd4bfca06ddcfeddaf265a7b60980004f0746c444600b026987f000072196ab026, 0x4c0b004ad1a730e5265152b909e163e2e2e01c0099a8fb56d5f68691a48e5f843c02a54535511ce424168000108ee0f9730580000583a01402027839e60027953e2e05c0e16717e0019403d56002098d18ed70a3774302d, 0xe601979545504c0b21ca4ca2b09c03801157547130e4190b055f5f91560000400b05b9b532a6aaadcc032f2a8aa098160095a34e61ca4ca2b09e163e2e2e01c00c77a1f79cdb8e657d8986e80001002c27d56e6019795455, 0x498027953e2e6115432ad1a720b016a6515707c73e840dca740a50496e4e41680001002c16e6d4ca9aaab7300cbcaa2a82605802568d3987309e163e2e2e0046e8abd5e6deade263303985580001002c1c82dcda99535556, 0x84e5710f5a7013ca9f1065e6107c7382ed09bd43129d0c40000403a07202416af84685d82f49417f24a5382faac0992621ea2a5739872a858f8b8b86500e0054aa65b9348d4732ec022ac0003901002eab02684e5710f5a7, 0xb8e58d2e8901f8bf97fbfd94e0bc71d5604d09cae21eb4ef7e2af000ca01c6e8e41cd3f6a70b21a57f9441a605e0000400b3a08c96829d628852420dd0000e40400a01638d7c2342ec17a4a30a8a6354af42a093276ab026, 0x7202004d56003cc032f2a7c4098ae21e05ad942e0fca4699417a3b83fa116a02600002013009e54f8b9855605a3f05582f47707f422d405a0000b00b0720e8278080c48d0bb05e82dcc004f2a7c5c0f810d52bd0a824c9d, 0xd7ba51e1ba3cfc3ac003b7773b5c738001c86cc6e8000c40fc7e065156194002090702ac0002683e6a4172d4082194000095f08d0bb05e9282fe490268ae3f0390078d0405248125d02d2e20620004dc1780001300c16800, 0x30fe59cf0098afc01ee7030020ff6f1507befb0328fc8063743ba24d7ba51dbbb98be39fa8c0679554b839061d74483b8000c477813425aade3bc9187f2ce780083fdbc0262b9507befb3803dc0caf20ecf510eef29126dd, 0xdeba12e0adc0c400005a342ec17a0b0d52bd0a824c9db8e58c048268ae188ef150e00f7381a5d84b55bc779230fe59cf00107fb78483df7d8196538e30eec510a09ed29d45f3a0ab0f3acad077000188ef02684b55bc7792, 0xf1c7781ff922a1b78c3bdf411e5b4cebd73cec9dce92ea2411e50eb0001ddaf0bf0005d83b80005e188328000160281345700e024718fc468be0391768541786a95e0932524949d6142fe298623bdc0032bdc0ef07cd482e, 0x2a600234101012fd73fba1807d00190269b804b81efdc903ac8267e7f6f0b68904000098090ff771de76177b7e5df4820007d8faf820ff0019efbc0eb00009a0f9a905c10475c68202e841700004c6a41745701355800c25, 0x36ab45af45802236d3ebab7b1a33bdf79c91f33819a252d059b74138d28b14bac318aca6381e23aad51a45b43440000580802cf609b8f736ab45af4582c69f54519960abd60413529c4aab89a20008d0bb173000f09fded1, 0xcfef71f13bbdcaf28dbbf2d21badd9042d23aa1e1279d86f2cec80004c04880ba6012fd73fbbb9b8007613a378da53486bada2ffdfc6dcd22eb8db8000ee1e4d9800efbba7469a8352000b99a23500000580802c1189b8f7, 0x40e000134dc003aeb61bcb410001e3724da281c000268ae027803dcf999ff3f3c33b200013012203559d31d9bee77422ec2448e8f4a045000026ab0010657df6f3e27bfc08ee800202098093a605c18a2b809806005aebf5, 0x3b847c842ff936371050000160200b02e0c44dc7b9b55a2d7a2c27daac824c29d6ae28240001991e8240004504d3700910105c18a2b809807558009d9beed75fae7f7b8f89ddee5cfcf29ffe90dd681f61208785a47763ab, 0x30a82c000160160200080904d15de56e5de681c228625a2d7880812bc71a03c82e26e3dcdac582c74e408a7d80755945459332c160413529c8267986c41442493b9141400005a070c4b45af10104c04af1cdc8d004400d26, 0xdbef7f729a2dd3defbce48f99c0f906c3414f18d100041482d0500001002d4801600202413457795bcc312d16bc404095e38d01e66e1371ee6d62c163a720446da7d52d05a4a41387e8b175ca05867b89114e95e49e93568, 0x2c118311371ee6d568b5e8b058c04d3902236d3e8268af00d4b416928dba09c3f8d28b14bca05867b8629226532be380d825036000405809b4505000002024134578d040409207e47b75e56f3743ab8170623bad75f96fc, 0x3330208814e5baa29e372301300c22e969b80b9aeed1431bf1ffb17cfd585f4141dfa36000009807a59dc67e42cfef7ea1800002c040160c44dc7b9b55a2d7a2c1634fa3614519960ab760413529c442afa1600002c04290, 0x34400004c6820281dd09a27eaefb479a20000223410140ee8757026025c8c04c0308ba5a6e02e0c5558d16c21bef19056941b17dcdc9ba3440000580802c1889b8f72c71a080a07743ab8daad16bd1613e8260241e6f18d8, 0x46a0000b2fe46a00118a310000bc7e2310005cd3ea230001dc38a180000201706204d15c04c03aac004d1425f1c7781ff92e005436f35d30ef722abdf7cfe5b81ebdd28e79dc8e776f17cdd799d7501b496ae794208833a1, 0xc4b469c9370229f601e3f0a74b0ad52659d1c82980000277813425aade3bc9187f2ce7ba883f05d15c8c8e92b54b1230002e7311208000ee2704e00046f1612000046e8dc00173010058daa37000ff511a3544600118a35, 0x48f020a7745abe14c0000f60c91c0000848c004ef02684b55bc779230fe59cf75101315ca803fdbcf7c176bd80a14cd0157a597a0ad34d0a600005816014918009de04d096ab78ef2461fcb39eea20262b95007fb79ef82e, 0x30fe59cf75107e0ba2bd2caec9280000b010058ef00107fb7a2ae7e01300f4b0268afc01ee09e84b55bc779230fe59cf751795b77819507be608311371ee6d568b5e8b058e9c8db4faf0c298e7e4f4f74a4816dca58cca6d, 0x347420830000160fcef70004d15c0480113d096ab78ef2461fcb39eea2f2aa97077b9b7781950dbcf7e2a9820c44dc7b9635a34e408c037681c74b67e7f814c833b7d9f0152515a27a50dc8853000004ef02684b55bc7792, 0x4d15c04c03aac00612f8e3bc0fc4f182f25c00a86de30ef722abdff2dc0dcf75179554b8385320cf9f5ee9476fd1a2feba1050182980007202c0409e07e6092302e0c4cccfd439aac0052515a8fad3675d32bd18994d157, 0x608b9ab63f40021ca342ec608001732b45680002b8825680009e28a418000114685d84f00002c02c040625a2d78d1053202098095e39b80b89b8f736b160b18114fa488a714c8110ecccc4532b252a33cf1040000402e, 0x8e11c000470be11c001731b697c00173072bcd2f0000725cd99a5b00088cd13ebd0e0b74b0651ee58c5fa4004d15c0489c483010412c37227d8cd9f420c56a042ff3f44d5232962f53d58288cabfa8d36a4a000058f7246, 0x209a2bedd795bce3473b743a1e6e25e0643dcb1a5f08f31c5fa401380b768bb7d84f774a9a8416a28ccb059030202f93529d57cbd3914da5f01d906b409a57f98c318000236454d20002783b076000b9b6e0be0003b80a, 0x4769dc0003909e021eda75000020a89510000fc823ebcfcffc0080904d15dfaedd795bcc32c68e766cc5f82dd8978f3fba19b80c8d1218495b44c63c2dd3a3346bab49400111865012fd73fa1805c96c1f9047d79f9fff7d, 0x65b126e1533526cc5fde31ee58d2009c483b44c63b7417b094528c332c15efc0826a5390487d9e669836055100e45469060d80000436c51a00005880100000050770aa154000770d81b0000088b2a3000008676a1c00008, 0xe766cc5f826d8978df58f72c69012fbb7416a294619960b204fa4080bf3e09a94eabeb7751da60861f40004f08610c00223aac0b92527750e5453a86501209a2bbf5dbaf281fc68209cef3fba17d7a1c00ef3cfcffc16e96, 0x35000003776412000d41a800001bb99a8001de3bcf7b0fa0001724a2a29d41f9047d79f9fff7d002024134577ebb75e56f38d1cef3fba1d0e194d98bf05bb12f1e963501b20207dd86f750b6940d80011182dd2d01032c68, 0x7bba510c55605c9293ba872a29d7be87d3503dcb18bf48027161b913368248312f5228b54692f0005cd0b29100002c040168aa4dc7b9b55a2d7a2c1631b69f640b6e52c66536a4781053ba2d5f42c0004f127412000d4209, 0x2a66a4366ae319011250bfbc63dcb1bddd85a509794c52653a1dc805348e2b012f00002222a9a0002789129300088c16e960ca024134577ebb75e503f8d04139de7f742faf43801de79f9ff832d89370a99a90d9ab8c6404, 0x2c60446da9682d04d162eb64cb0c9114e2995b54f800447011f5e871ee58c5fa40514a30ccb053e90227c13529d57cbd26d119a8d2500005ba583280904d15dfaedd7940fe34104e779fdd0bebd0e00779e7e7fe0cb624dc, 0x2788412f000278050e81d00003280904d15dfaedd7940fe34104e779fdd0bebd0e00779e7e7fe0b74b032d89370a99a93662fef186cd5c860c640425fb0ddba4a53e1b00017353ea7c0000b0100589b8f736ab45af458, 0x2a00007b27352000170650023a09790e5826329320d1d000004421318000b98083744100006517e0b417026013558008327ea0fc826ddcffb139dcdcbc61b07412f21c32160deaa4d0ee3906c0000e4640c80002788710e, 0x7c4098d10530244043102e6664dc7b9b55a2d7a2c1631b656e638114fb15e01d56bee0a8ee9508abc0f610dfd28ece2fa163b2a29161a90e2a5a4a232586db9aac3f79e05462b299411c0f11ee2dd67e6099d18a0021f015, 0xdbf9fdd0e87ef3decdd00002c02c040c5012f88312d16bc6882990104c04af1cdc05c4dc7b9b58b058c08c5780654381bdfd85a51dbbb38be85b68a8a458c9a4a2c379e488a643ba8d114b70000160201ca900741180b009, 0xdf0c59250000160200b046014b0d161379887761ca7d3ed0215b2961ee6d568b5e8b058f7e6fd282c5ab0a160000661b1dd000f01e1efc3b200004801dbcf88130539b804880c687d8f7f6169478cecf68e7e7f6f01e1f07, 0x7d1bf4ec8000160200b00a08c68800ede18a5bb241ba012f88130539b804880c680c44dc7b9b55a2d7a2c1639890e53eec2d28f19d9ed13b39f9f40825867d9161dd810ad94b26d42cefb83f78df0928a0d61546003bc707, 0x29e98130000cffbf5da3fb42caa00000b0100582300a5868b09bcc43bb0e53e9f6810ad94b0f736ab45af4582c6ef9e1f07ef1be12567b282e86b0e89766820000269b804880c68002f18ecebad86821ead97db5b71df3f0, 0x4584de621dd8729f4fb40856ca58cb001dbcd4b240097c4098d10530244063402e1ee6d568b5e8b036cadcc78ae01e01a08cffb777e2a87681c5d0bca7d193ab2eead0e6763993bdb008aa264531098122b015c375954000, 0x374025f10625a2d782990104c04af1c680f20ba9c9379880461ca7d8af00eab0825867d9161dd3e90215b2963b33e15431b4dba273e3b4742e4742ea3277de2a909696c49f6c435379a18938000160581c80a08c020312c3, 0x3ed0215b2965a2d78d1053202098095e38d01e47b9b58b058c04d3902315e018016369b744e7c768e85c8e8528a5185e93bef15497fe9577cf28f717c9c7b61552ad54cd83081d900002c05046010a8cd1001dbc314b7648, 0x8d00b86d9372b731d68d399880461ca7d8ae01e01ac33ec8b0eec0856ca58cb1d94119ff6eefc7681c5e564eacbba8ceb7228a4ef6c2ff044258f75449dc914868c500002c050160100e81c8460c4b0d161379887761ca7d, 0x26e3dcdaad16bd160b18db4fa09a2b807806a8c6294e8107d8cc971928db9b3c3f21af3e506373dced2d2e6233a3140000f6064340000b0721180500802c0076f0c524fc51519a22dd920dd0626a4025f10260a737009101, 0xed1d9e8924e00004be204c14c091018d100f4b7407679ff44bbe786fb1efefad85de393e48e0636c00009003b79f11a20a6406018c5d2dd01d9e94d12f7c628000160201ca9008c05831001dbc5b9a90097c40b8d1333, 0x1005813012cfcee8008098afb79f16dd795bcde36c27be0b8311371ee6d568b5e8b058d3ea0f7568590594e333020a280001209a2b801dbc049e36c27be543243e22031a33fe8977cf0f75597cfcf2b4abbadcdb9dd593b, 0xe2e8475bbedf8fe73f3badfafc34a9452b653a041f63332521f90d94098cf722b18a0001c82634414c094dc18a0076f0db414025f13c6d84f7c93c6820315ca86488084edd08eb77dbf1fce7e774189a91d942c56c0000b, 0xe064135725b4303a062a912a2a28cda9645617c9d9dab3e3a0001736aa4ec0000b010a400b02634414e6e0122031a01706226e3dcdaad16bd160b1809a733113ec578060076f3e218a36e02c04414f1b613df2a19209393b, 0x1d8000044352b6000b98140280001c9736a4514001736ba3a00002e0d83a0298ab3441b0002230021b36f3eccfcf7c16e960ca3dc5fa4004d15c0489c05d1a36274a9b9b086fde3786f19e06ddcfe82bbeba1d29a1c3e9a8, 0x8d06a12f84798e3dd202418ae01c04801028b048498c41a83a9315b25e3b149c42cfeb0cb73ef3ec66cdd22e2b5020ec9ee15d45cfd6c2b88a58cb0070000ea489ee0000e93d1d900060a841ba0000221396e0000284f0ec, 0x2c748e9000aac0b93b8263bd373a546835115c048017de7d075a0836482c0000bbd88200000a6fe7d00003919c6580003909e0219dd56476f6c008384a74ca2103800088c3282eaad7dc7425b17e098ef74a05bb12f1cdc, 0x17e0b936bcf9283a00006517e098367023bdd2816ec4bc7372ab5f78ae0244e02e003b78741454b601c6295150e9dcffd32071109329961db23505eddcfef2904a18dd52b1c8cab3a4a4c1edb28764f81c00009e0f41e800, 0xcfdb45f46fd35115f6ebca45c9785ff4abc63dcb18013ce8354994ca4d0ee390e80005cd0b20d00088c172872a2004048268aef2b7986517fd2816ec4bc73723409caac4ad04c5a9586e8f3a0baf279c0003a55482c00065, 0xbef37016e96d88f19056941b096c00c57dbaf2b798bf62f9ffa55e31ee900a8a874ee7fc740142124bcc6526a96614740000701b004bf5df8fc8137023bd37016e96d89b09e320ad2837eab5f71b03a032e7f4300b92dbff, 0x4b63a00901458242497deaa4d0ee3901200002c04c0334414c808c57eb9ffa03b406409a6e01205c18968b5edf8fc9ffec2cfcf19056d1d28209f421679e9b64a01200088c3282e0120e1fa86ce04778136fc7e437f61556, 0x41401c0002e07e2ac6282e000048170071ba1141f8070000481300900214dd9bb424f9fdfaede00ef7f81ec2d29c9c038000ca2fc1682e04c026ab001d2c1b3811debefb13a54dcbc60e1fae7fdf8fcb610df78c82b4a0d8, 0x7ea0fde5468d89d2a6e3bbe4604b4b67e7fe54f75e90d23bb1d5801000004048077c5b781fc6805a09b6274ae4681dfa83236eecdf9690024000168260120040900705db13a54dc08ae99d9927cfefd76f3dfd85a51e30db, 0x5f71c29800482114228000160be4e8450000e01795e07e0006a8380000b61502e0008d09b82d0000bc71826000e87aa81200001e2ab95815b8404800e000c8d76def98e541e0070000040482605b15c03be27b9b7b72832]
private def c_0_9 : List Nat := [0x600000915e05f0781f3b8abb879ac68006035dcbb7eb9aeb65e94e16f35e545f7aa04b539047645941302e0bc0fc328900930582204547e14cb1803001c001f82e092114299630bd05831702e069743280046304431000, 0x238e0420019f36d3ac0240000080900f15780032f8203770c68e6a00df53b6eb1d887ebced7f0140919c75e00c007c1dadb5770ea6745a9deaeeddc0efdfdf3b085b68090000020161600900e89001ebded70a216f13, 0x5823908498c1b63745c829d0c37c0002f1722e4002315a83740003218a35453aff1b036c000163823600000b072608538a7000278878d50000e4b982a18a000008c84ea1b0ce88232e4e6820ab0000216b8820000224386c, 0x3ba4c00009e260454000163c243c0009e6f8404000770dc1b80007711c2380002e0f40fc248450a658c1340192e1e80000100602403c55065005e6c7ed29bcf76bbf744fcf3f3b44c8048213b71bfa0874000006024190ab, 0x17e901209011b043e5515422a7d8cd9308104c8a71fa2bd5954b31d3440001d2762bc001118010ddc00470f717e901208078aba0fac4577d5b006f9011b043e5515422a7d8cd9301044c8a61530000e90d94c0005cc2300a, 0xee0282d85b0001b8470c85823906aaff1b043f2ecde36e6880000100fc03ac69e8aba0e2bc2c8bdc4df56c0d9fa503d0c511c1b8a9a5b344b04720d55fe36087e5d9bc6dca9800074ae0db8004463dcb1a5f08f31c3708e, 0x22a7d8cd930810538fd120722a582dae9ad8644e0a5b74941cee9583bc784f3a07af4828d1000074a6d0500030402f102070000201ca293ce0001d00892c7840000bd6c7780014f2b0560000162e7860ee8000334e0e0800, 0xddba49d71a20000076b0fd00fc03ac45785917b89bead81b3e2ae9e2a66881305e41a838328dd924c2984adcb9654c0005e41b2510700005ebe10680044600403c55d07c005fa411ee9006288e0dc58cd11011b043e55154, 0xd0437d0794c2a23753ba16024000c1008e2085800008ae883c00001447b587ef138ae00c04832769a7c211a277e04b9d8dfd04e8b4a07a17e9047ba4022658d619073ec66c984083f45194b2e963b5b02100013c44c89800, 0x4a68b8000088ce94c00182e848b80012b2dd47d14800a4d47cae21c000020ae15c0000201ca1c4360001c8cb1960001c8ac1580001c9736781080000100fc03ac4577d5b3c01809065b58a9bb4085a7cd16f377eeb80973b, 0x3fd1c90da2ea5aa6d041fd3fc000041fd3fa000c100bc3aa6c0018201789917000ab7542bf21b001f04210ac19686d0e0ed45c5710452d4a698d3b0cb0000216927600002e86a63001f04210cb436871148ac45c6e932d50, 0x72a0c89596e884aac00173880aa8002e76b98c554800f823b495996196a8ebe265aa08b954000f823b49583272a32cff15c5466e932d5045c7f8007c13351f6a8686af865951800304668cd000f823b495996064e54658c5, 0x8dc9aa39105a5a3a55192b2dcaaf4352655861dde3ead9eac8002230023dc5fa4052c66604299e0058d2f84798e90781703851d15238fee2752a16a7f5010b35a792f3261d13f9630e0001d27f4fe0001cb345580023ea76, 0x18a0cbe0b951967f87692b5511c90da2e52b4b554c945152042f996befc036f04798e3dd202b256cee718e2fe04615de6f3eb0bc62bc5e858adc0000f5d4ad8002231ee2fd20296333af7b5832f82e576f5f784be3862daf, 0x3c0d81b00088c00832f82e5465df7e01b78628f72c697c23cc717e900cb12b1db234ff2a88e486d17295a5b9c154c945146655548181017ca72b740b015126317787653df58d8d6bb89925802c76bb92500088d2f8bf, 0x9506695c0004467c4c8d7756e0000b1f13e2000ad900d0caa000125065f05ca8cb18a570d1c7239e86ed61fe3ce9ed1726395062122167bdb2bc2da7b0013ac1ac42310912f6a7b00002122244000020c41880000e46b1fe, 0xd0c9ec00032f82e5492aa8196af50f16e580932be5503fa8baf6b8257a0000424c498000045155800000403943c87800125065f05ca8cb18a3dc5fa404c7109c134d2324e7349e756f4ed4d2b8bdb7f4feabd0011c93555b, 0x1f4003606de772f1e00e947491f36847edb95a5f9af2ddaaf40003a51ca38002230023dcb18bf480314197c172a32d54c94333020a725f5152042fa8c24b7df806de56c06d59405448815de3eaeb1b022bf134f6af532ceb, 0x4be11e638bf480aa64a28a3332060405f29c9ef18a05564f1ddcf02778fabac6c08afc4e1645e51d7f69a9fd57ab1d6754743cb012662fbdae093d8004be11e638f717e90178aefde6b380025fcab5b07d2c7000278050fa, 0x1971b90da9545d2a2bf1fd58f251454810be5b9319678ee4976f5f708f31c7ba40050816582b2036ee6e19504ff15f79aa830ab440000884eb9d3f5c358e0021f27e4fc0011180124a0cbe0b951977df6f455e003147b963, 0x297c5ffc14f6e141939518a32e3721b52a8ba5457e3fab1e4a28a90217c7ba40333020b726331059e3bedebee58c23cc75a35255b1d9564f9ca8457e27b1845946aaa59c0000811622c002234be2ffe0a7b70a0c9ca8c5, 0x652b440003272bb7afbad1e04891dcebd4f6b1c00001eb70a389a7b0000cbe0b95197b7afb8c54be2fd3da958dce150da2e9515f8feac7928a2a4085f2ceb4781224772ac8b38000037df8003272bb79de758ec4b4400223, 0x5ced70a72d1ada789a6d0f5a4b57431fd8e55f959000197f056a2a32b860ea3ad50005b93f5475a80007b9634be11e63a412b662e21288110a0ee454c1e4b480003a506a0c0003a11022000008510a200000631662c00173, 0x5afa18ae47239e98ed62443fd51eb62ce5ba000769a3d0cb5c00032f82e576f3ea778b9dae2d25aa000236415a4001119671d34b492832f82e5465df7e01b78628f72c62fd2025fe05c0ddcab20be4ee40c6951466e4a2c3, 0xe2659c74abd554ee5e3d2d5ba9a8ade6d4376b2bf4420b87f97516ead97fd8eaced28bad4e3a45e63997c023d5ab740000a6ecbe00000b3058597980008d8f575800072d01750000721702e0001d34b492832f82e54658c5, 0x328a8d7f96e18151d819fd5640002360b6060017f0c01800001d09e1803000002f2e4bf80000144697c23cc7f837df802c7564f722bc2c8bc0c9caede7d43145f8cb779b3d6ac9456cb49470f748115492a8a2c66660414e, 0x1dc3f87f0001dcb7add00003d71ace00000511fc158e59c74925064e5465df7dbd157800c51ee58d2f84798e2fd202b2778fa9ee6cf8afc4de3c2c8bcb564a28a332ada042d229caf5472dd69a4e6b619159d4ed35472, 0x2c6900ccc0829caa94628a58ef9ca87138aeb76029671d24978047d69a4009cab795f4ec2dc6e4d4a6a392b85472b8b75210ff8075c1e7501556a69fd63ac0f630c057690d7fddb21e0867382100053d21a430000e95dabb, 0x5a406d5b2c77ce54389c572ce3a6969254be11e638f7480b5f4315c8e473d31a1bb586212208b45c7faaaca895f1debf05b3b37276331d0fe00000a23065f05caedebeeac9123ea18a2fc65bbc5ab25102ad2036ad9670f7, 0x4be11e638f717e900b38e958eac9f3a242a0ef1f52d58afc4e4a2055a4ad80d8210fe9a8ade6db59108ff1e75d45b8ae2c095f4eebe05b8ee766e4ec663a084000010420cbe0b95dbd7dd592247d43145f8cb778b564a205, 0x5afa190415c196003e0c7d2328a68f99a2b832c000082ae1fc007c172a0c8659250421fcb3ceb2328729324434698c10800f83108ada445ae871040e92ce003e0a1e2dc572be526a6a1fc0000124a0cbe0b95197b7afb8c5, 0x65f05ca8213bb3c83f8cb0844ac76996ce154117295553251454810be3dd2019981066b6f5f72c66055b105b5c890953bcde7ae4929295fe55c0009e2524a4000163a8494007c11964ac76a082b86694dd50196003e08cb, 0x772ad8a862f8ae616166f38bcbc4b3800447f04193950427767907f196b1c216debee3152f84798e3dc5fa4032c4ac76e70aa066917295553251454810be55f17e3130a817799055e2ee62f15085915cab80044697c5f8c5, 0x20baf54af6b4c67513b22e30eef1f56cf4360012fa8a90217fe09a32b855c193950427767907f196b1c216debef097c70c540a59c82ebd52bdad319d44ec8b8c3bbc7d5b3cb38000100e5131d400088d2f84798e3dc5fa40, 0x3bb3c83f8cb0857df6f455e00316d721b7ce8916ebbc7d4b48c0ed07a5bcf5c8843ae495132ff488a8c0009e2689100004c9ac898000163ae75c00077108210007c1346570ab83272a084eecf20fe32c216debef097c70c5, 0xb86a8c007c13460c9ca8213bb3c83f8cb0842fcb3c945ce60f179670000cbe0b950427767907f19610b6f5f718a2fcb3aa3772adb813bc7d4b48b380044659c7b96317e900ccc0829c97d454810bea33e09a32ae0c9ca821, 0x2b83dd205c330aacb79ab2001f04193950427767907f196b1c216debee3152f84798e2ff81150778faa2bad285881578c5e5640012f8bf0427743f832f82e56790cb547251454810bfb79f3bb9436aa4007c134657173983, 0xa6a4655bc424ec62045d4d63b66d6a8350b7961171628fd95cb1000014e296a800073e515b80044697c23cc71ee2fd20185de7ae41b9843aebfd132443080002783706e00111aa917e084ee87f065f05cacf2196a8e4a1a3, 0xdbd157800f72c62fd2025f2b868cb3aa3928a29461999030202f94e553c096e950778faa2bf135d4ac8c0ace56c06f6821b64852a029842c52e41bef33ad5c72c0f42c40000509e1e83d00042c4bea2a4085ff823dc5fa40, 0x302ad80dcb92cef9c82ebd70bdad31987200f722b967001f0410cf22c4e5419157d0d1f4cd16e9d67743f8cb58fb7afbf022a0ef1f5457da1b3d542630abae35cbd22ce00000a232aff04193950427767907f196b1c215f7, 0x2afa1a3e99a2dd3ad561dd0fe32d63842befc036f425f1c315f3bb920baf5c2f6b4c661c803dc8ae400002234bea2a4085ff820867916272a0c8abe868fa668b71199d6ab0ee87f196b1c215f7e01b7a12f8e18a3dc5fa40, 0x2c5a1a3e9193344024a2e75a808400001f820867916272a0c8abe868fa668b71199d67743f8cb58e10afba5f08f31c7b8bf480a2a4085f2cf51d3fef32005422bf135504e577a63a90e08f3e30200003e08219e4589ca832, 0x51aaff1968c90685e9248388045776855f4f8dd5b883edf8aa192b54b10aa0000226d16200013c648c90000be979570008c48010000005a08100000058658cb00029007acd196000190bff82e54109dd9e41fc65957, 0x2c17e5f3080001cb2e2ce0002360726e0007411d23a000741371d00000cc471d000000807e01d6389c577d5b03678e8025b2363bc702400003f00eb0fab604550240841305e41a83832c92614c245569e1bab72e5812, 0x42c7057f11dcda4dccb96743600017b1e32e0000464a30e0000086c33a208cb939a085a00003215600c04ac11c8424c60b92d06f0a8e860522e4001732d05a000032156b047218c00642404afe23a2e49be862ce994c20b9, 0x79b1fb79eed744fcf56e7e767a7c558b92d08f0a615130e858e0afe23b9b49b9972ce0480000900f1541921b744ecb6867e7aafef76a1b0000062b80301201e2a832d5ba9deaef3ddafef3f3b3d3e2ac5c968478530a8987, 0x5fe8342f4920ca83b803b44c8ec8ab9a25b8376dfaa8724e24276821900c65bd4325caa40002f09c1380000b550aa0000a4bd2aa0000e85a0a8c000468e086c0000100efa8018098abc00196cfd81d622bf13025a990dc5f, 0xd06ac9687470dfab95480000217a0b03f05c124228532c69ac4e82641cc2a298cb3605451b22b56e77966852914b400000a702b340002fa4eadc0000846c8d80020e6148342f49204cb706edcb5640000083f05c12422a35, 0x7e0b8248450a658d3597413a32d192a341cc28135cbbe219d8c61ab171b98c00005f4658c00005e19c3380041cc28132e32fb72d8780002c5f4be800462b8d7180002c559718000bd0581f82e092114299634d627432aa9, 0x2400005a9d53a0011185e82c0fc1704908a14cb197413a32d192a35c63760f867b1786a3731e00088c2f41607e0b8248450a658cba0cb464a8c32f00d06c3d8c287b171bb0d0e66e0c698c0000109c58d000446c3c2f416, 0xeb06880000100efa8018098abc0019012778eda346c8dae085ee2fe05c1786583f41c47432e97e51c2c24c16464c2616845436a8e16053ecfc48b187a13a9af662a9630ed0ab9a27e19f1eeb1e550e494ea76c2a19d52682, 0x7d5a98ab86523aed34a76b0071578003258fd8b601113450b6346d7859c483d26bd98c7833e1a52b1b82758b1bc5f52a54325c19c000a44a89500002e13abf81f84943632d19065769c0033aa4d03a09ee867000f8f803b6, 0xc32c78001825a6b4c0000b3051c5548000021060f8bf1b02a885aff0d867ccf80013dd34cf80002c028cf8aa00001df56a6e0083832b090cef705506700088c0085e82c0fc1704908a14cb19741968c95180741cc251aaff, 0xb4d1b83380001d98d0b00008c0221ba150000e8540a80000e95110b0000045fbb400601e2a83255242d0aa162780b3369fe3820b0001730580b0001822784f00000176801c1920f1be050cfaa95a6af81ab1e552000c100b, 0xecfc498c067000004338077d5a9b4a7008d0ed8d1153e270046500000288c03bead4dc01da06717e9047ba4018a084b1c6876c68b67ed68afd501614c21683c6f8a802844f4099f42ab0ddba1b3ec66c98682195020fd216, 0x35c6e7e63e116eaa40002f2d8a88000e862844c00001778edb646d77b9ca385c2d859d9f892d0194000177470dfab83780000201df500301315780032d29a9bb58671940850711d0cac2559754d46f70d175885ab1f6bc2c, 0x8cd1bacd2a25537ddf1fc1dbcc520740a3bcb37592a20000bd24b14001d1dd983f05c124228532c617a0b0cb04c1955488d8aa1111fb145520011188d8aab433f1517e65533e9da62800341a4f5a00001588d11a00000832, 0x8aa195073095641bd8782661514c65a32546bf81f82e09286c2291dd06fab800caeb1c4f4fe9ee7244e00ac9732a8a334e18dc32800223002474196940bd0581f82e092114299632e80990730a8a632d192a35fc86dccac9, 0x54caa40004f66ea980009e16c2d80003a54c3280000100f157418677d5c00132fe05c32c1fa0e23a19424a32614c2422a1b54714d5930f0de32a343b6345b3f6b153e27a7c3d2c9732e9089aa28cd3863706f00000433807, 0x336459400013d1e593800006316fd38552a0876b4684820278030354cc872d5f86f4aad4db2600013d9d32100032905d18bf00f58f00007332d8c000446ed8470f717e9032ed7b0289a88090f9553a66f03d1942daceb03, 0x5a4764c09ba96068c63a9b4080000417318e31c0022300201c10c6834515f803b6dacfab600f72c623862a5f08f155548aabf4c614ac6e63cc9860327576bfd61a043ec7c565408b04ca0901e72b05b502000304ca194000, 0x5865e8cd9303e24548ba9ca0e774ac1c95365b5651e7392001ca8c5064e14d1ad77051f4cd4a8a43805650004460878046876db592f84798e238628f717e90003bea00602419204ab743e542b836ea3a8c0960ea0f7012a6, 0x345c4e2bbeae00edb600f72c63145fa404bf15741a87582724a7148901020fb1992e325209b5c2b2c7ea2e393ce5640009e290520002230022fc7ba4000f1578008ed06b04808032e0086341a28aeedb6b3ead8058d20809, 0x8ae0b0a994c41e0b00009e35854c0000144619c03c55025b71f5700065a0c378bf1ee9001088e2c71a1db1a2d9fb58a9f13745005f9e7de11c1f4925b430e91022c13925648094e1b043e041543ec1bc0022300201c10c68, 0x8bfaff67ebd791c8364153000004338078aa04b6e7000641bdda264765a4b5102c04c0b82f20d46a0fd070652ae37424c925fec2984adc08b14c29b962c61394e8de4c283ea1a548ae4b837800446005323b400e086341a2, 0x5a0ecd32113e8ec793088d4ea110d60005fcc6c89aca63c00016d225940005fb0a612098311134c372d3aa640000bc27f484c20001f82e092114299630bd05a2b8078aa0c8a9bb247fa0cb40b935800000f13d4fa49fdbf3, 0xe28ce40007708c13dca3370008399632e362cd00004f3626c400237b98cb800046c6ecb00028e2a2a1c9bd7b1806517fb2800011b1e326000f3d36c944c8003800077d41bf4bbdc8af0b22f0678aa04b6e02641c474329ac, 0x18d9561d4a88cfc0022341c3dcb1a404bf2042fa96333020a704798ec4783bf36195959e000003b07053a4779b559d8001ee58ca70f467557c0a2c1bf4ce8000f72c653b3f2411e957c883397f6e333eb3a001a9df23ea, 0x8105399d649028676afa4422abfc4119421f5ed9d83280acf04a08200088c00a0e1ee900cce97668f7389c5711ccfcd8dca2b67513b08b6855158e991d7b401d229c129b2273bb654caed818940001dc4a09400011b1c342, 0xe008392f84798ec0341b286699f8416a680afe760e0acf8ef1dced510400000f0041c97c23cc7601a0d943341046a74c33b10400111801d2fc010725f08f31d80683650cd1ee7138aea399be7e1ee58d204810bea594c999, 0x7e9a4409000003a0f8067e41c97c23cc760020862894d31b070532c8d0edb6aba4d4cfe73e690773000d708200013da78940000078020e4be11e63b00d079f9943341046bb958327ff00360e0ad20e92346d576c20800001, 0x59454c0006f5fc2888e913e8eb28378000562885100017e96c33a640de001070c564cd7102c940ce000008077d515780032025b703386fd2ef722bf13859178d60bf18a086343b6d9fb59d16ad2a6ecd2da6464c20a2fbf3, 0xddaa71e6e36cae2514e0005fc4dcb3aca41a17a4920ed2ef722bc2c7fdc1d4e6361293775e7090cced9fa31e50c82c3300005b4a98f000358c554329c00011b022860000e9431ac0000057f05e41a4745149263da7c0c15e, 0x4a0e9d37ec8672ed9d2ed00cc000278300600000083f05c124228532c632d192a35fcb29073096148342f49282c09b4bbdc8af0b3899372ce19b6e29c4ce265fc3f0bc14599c83b0a18ad6ae4d908c395f2860cc000b3f07, 0x2a60005200f1a03de2527d80aca8ccb255d3020a512029d5b8a980000201c093e77d51556806fcf9c034bbdce270140483204cbf81705e07e8385111d0ca44ca984982cc2984aca08a14cb18664ea0c2e5e9c8029ac4eebf, 0x2f9a7146199554a502f8183e286ed23682a6000af018180aed7f97b21f3780c00046e54ca98002e654ca980014803c681766c23de1e8118ff10d3ec058c9160fc02a2a6a5a0b36e8271a54b99b5871e594c703e67359edb0, 0x4803141088e2a696c33cc7cfda59a4bcf030ff9fa15e929a449ba8c2f956d5c1f10c2a183300000288e3424f4b6ed1d98324be11e638f717e9004714476db7bac0fddabb59f5713ec5a9a028672a7afde7adfd4f0064a481, 0x18a3dc5fa40483ab0193ea11da5f533dc8afc4f4f8ab0ce5780c137a1e1bcce9512f858969e92724060000ab14e4f13566da6f68cff06f00000511f0000efab4bbdc8ae049f3c050060262a8325a01bf3e06617e11c7ba5f, 0x1727dca61514ee4dcc396738265f368180000c85c9683ee000338412a60020d9f77ecf42fbeded071543380000219b800077d5a5dee713024f9e02c550640840c46876c3f76b6d5d7f1f00c00044600795be3e0097c23cc7, 0x3ee2ac0000871c7dc000011561b0c395115600005982eea61c0000103000c03f007b868bac2c78d02e45c8000111ec5c80003004a02807e0115d2cf58e801980000100efa801809e000cb4bbdc8ae19b4f8185fc474a98ab, 0xcc060038127ce00e2a8ab83e19f40823059a8b4102e0bc8351a83f41c1946e9570932497fb095b883edf845150325c4962046000008180642e74f8df1565a05580050e00c048321ba36c628ab156000558e633a1bc9e34d, 0x3f2ed8d16d6dabc4df9f071564046c10f2a87d8cd9308113a8a71fa4c8e91d1296cfa814e4d6755343c370004461b8470f717e9012fac11c83557fa151b043f2ecde2a8ae15d99b3e368d0dc816d02ac0002f3200b000001, 0xcd0b0374dd0250140c023769a5803c55cfcb438003204296d0c46876c68b6b6d5e27d53acbf3749c1caca040cc00000a230250140c023769a5803c55cfcb41f3bea006027800320582fd208f74803141088e4b61b8b1c68, 0x5c1250d845226474090a20dd0174b67e013c00193f3592e6776bcd157d505cbdceb039864ac71b6820370004628e86d800014dc864800802b26420b90000fc1704908a14cb185e82c09ba3a3fa3d9f44487e8b82ac00001, 0x8e16f1b40c1001007adf132b2000033cc16fd9e16111f8203634475dbcf8f80455cfdb879abaa9baf47603b6e05c0df3f49803d6f898df000004018078aa08d680660ca83985018768c24135f1b969de298cb464a8d7f03f, 0x4680320cd364dc5da151ca2f3438e804992924919470656c8d702c9ba5620ab0da00003c5201980d1a06d27d87310e3f8118603430e1761eed8451879895d38fc04836bdfc157808b0730f94f93e07d8cdc38811204608e0, 0x9ba444338da94e9f621c7f0223430e1761eed8451879895d38fc048a746d4157808b03824d32a332a5240c706dcda2de0da0000654b41692904e1f99ba9eb0ce612228f4f07000087c53c5200f80d0e5a9acb54238cb90fc, 0xc2900781980d7df803b6e07c09e6395dbd1553ec7f0223430e1da3e05d87bac394c28c38879244db9aaa20e9d6d0dd9f819d2906700000c2921f00f1bf7df803b6e04f31caede7ce5675ebb9e06edf65f0becf0b05bba1, 0xd9630452e9f85a3385a770ede294003b7e4faf85a76e19c003b5f6ceda2d00000614837efbf008d0edb813cc72bb79f3959d7aee781bb7d97ae9e6f0becf0b05bba19ba4447c8da35673c670e31685b12480cbdc29452800, 0xabe26c72389c921200014f01ef20718fc4688cd0100c4dc920bb1ca92924995b235c0ba229dd27029c6e2b85182000670b4ee1dbc5a00000cf306fb95dbd7df800b7ecf0b2343a176d377817037ce56785ebd80cee5dbf71, 0x14bd9e163a19baf336f5f7e00edb813e72b3c2e03703d7bdc5e43b7d962d216e9f1823407b9766c3870088a30f3d38dac58091e00fc02a8950c23fc434fba522ac816dca594cca6332a516f3063e1022380dae8a539b446e, 0x76d37781703dbaf9cacf0bd7b019e8bb7ee3bcf65bcd1690b74f8c14fb1fc088d0c385d87bb611461e62574e3f14e8da82a6671602432a336c7d4b4941c0db9aab225b673ced5b4c72d002400000c2900791116e37dca867, 0x1e2900cc3e8feca94b36e8d2340bb3619283de254394fa73cf818f586484a7147ad69f0bfd8e9482bc4d800802fc7b5be7e05b69f53d2e181e4000061490f8079111bf7dde6395dbd1573f3c37902978006716fd9e163a1, 0x31f2924692321358c4d80001f0f80cb2aa7848c5dca4b2260d3e56815e0000300f148340bb0dfbeef31caede0911bf5ebe72dfc09160f7895871e46d714b157b389b15e26c000197902dc88ac324251e9e1c737655057800, 0x91b2216ed7785bb43c86765426e4a2db1360000300f148064680f78948b16194e7901236b9218feca94b36e8d25d9b0c946458721cbcc1bee5488df7dbd1573f3c2ddb1bc338b7ecfaf5f3f022defa84df0c7a5df8579cf, 0xdda1e75ebe7e04294338b74fb0e63f8111a1870bb0f70e3128b789b903025b702a667298e71f681053ba18afa7835891ca437874c15000230420bd0af0000185200f16e340bb0716c237efbbcc72bb7888c55cfdd9e163c8, 0x785bb43cebd7cfc0852f000ce2dc150e32e43f11a23394e8087980c8325d9509ca92924995b045c114ee5b814345591da712cc3b47342b1a80a80000614803c0c8dfbeef31caede0911bc88c55cfdd9e163c8d910b76bbc2, 0xbddc332337b7a4bed76871022000062731c66bc682744e512a324438cb0f61c9766c320a4c47642311a0814e2f08c909c9a8755c1490ed1e1bc43880087c03c520061bf7dde6395dbc122379118ab9fbb3c2c791b2216ed7, 0x1e291e476716e294888df0ce0aa3d80c1c6340bb4436c320a4c0488df7dde6395dbd1573f42cd910b76bbc2dda1e75ec7fc382ea3217894cdac08f007cfc082544c2690409143d8d892e255956e66d9913ea0c63e0a38d7, 0x22237efbbcc72bb7a2ae7ee0019c5bf67858f20246c8dafade37c2d785c1f76879d7af9f813ea0551edb980c36c38c5d322b2b10e3f8d0c39190bb43d4b85e1b0c6c94cdac08a62454937232fb616bb6ed80c0010f80c806, 0x220000080301201e2af00064fa80940503008d683b4d2c1981302e0bc0fd070a20ca44c24c16614c26f8b0f08b72c29a754ee58cff86ee27da5ee1a2eb0b1c06468dae36c6c8526343b4734423180300000614803ca78a5, 0x4ee7fe2e0544c606275c4225612b9df3946d4b4ef04a0000054aa7504c8398545341a17a493a81b677b5bb7e192ba2ea65dc2e08c150480940001d2bf0900001cf150540000b1860460000441c0300000539a02400118872, 0x5f49ed8e01182c0fc1704908a14cb197404cc2a298cb464a8ef8807e042422aad02261948ebb4cfdc0c01809064fd0096dd79cf28255cb429705810aab9f62d4d06300000779eea07e0b8248455a044c328267699f93a951, 0x1360001d0b20f2000278d20e400255a2b1241c40003a09ea2437000014e103380041c8342f49263809808df1768c2ae819c0941280003f05c124228532c617a0b7077f6ffb4ae8c47e19800223003c4d0720d0bd24806224, 0x8b81295b8670301ba211090e3d1c35d8bd2a77e9a0720f226c2500046226c4d80008c058040e813626c0014f13626c0040d3f1c604dbb447c55b55aa14335e04d80081a7e38c09bd5aa850ce03136000fc1fb47f80f56219, 0xde6129c33d54c7afb4aa95472edd1fecfc34ea064a0809400000a23769c0389e7ed2c8390685e924c7013011be2c2ae80dd0cd548ce6f35a054489a753fe9de0b03f05c124228532c65d065a32546bf90da355fe19781f02, 0x226475f9ac9544f34558630000041f82e0921142996304c839854531968c951df141a17a4941600e033810908aab408991d7699f91270300602780032e26bebb5a7b85a0458e42c0c7a5ae84064ea5453b8dd3fe19aa919c, 0xd7aedf5d03f05c12422a0d0bd24832826d2c8ae0305a04a1003f70bc5b170088663bc32420000d75b41ea86600013c2004000003112428d29af5d2009e05c0ddbeba00601e2aad00ca098482144eebf81f82e09286c65a32, 0x88c7b8bf480a28cda96464b0c2f93b5a367cf104a00001e2abb4cfcb4006224e0400c1305e41c19448416be212a14694d7bd1d0a2387489d4a8a771ba18f4f04008000111801019c0c03f0212032e2a9543b402512428, 0x88c7b8bf48097d4b05f8d305a09a9708e66d61b274372513f35c9d6aacb77000431a0628322c6b52e1b85c623376b3b60dc5c07318c5e696c3880083fa11d086e0007b833158bfb5fa3706b00013d0e866000a421f863, 0x9401ac389d95c26004d8ab70a2bc021701cc63179a5b0d60021f0af15e001c10af15e001582aec3c2bc002239d6ab0196de7c7c0010c681ee58d20a084c6288aded576dc0c7f54ab8c3c8558002e6cf851000bfb5fa3709b, 0x4be11e63ae11ee2fd2019981058d20a084c6ad8aded576dc0fa28fea949ff753be5c89a45580070a1c4388009d6aac1083215e010b80e6318bcd2d8710013ad5596e9500cb6f3e3e00086340c54be11e638bf52d25031a7e, 0xd6666044eb558aacb74a8065b79f1f000431a0629634be11e63a413b2b8438a6315656c4d981daced837703e8a5c07f54a4ffba89fbbe4119fdd40af1642ac001829ca2c8000163762bc002230431a0196de7c7c0153066, 0x2dc98cc425f5152042f8f717e900ccc08554d376f3e3e000846296308f31d045c358ea013feea174ef1ee6d5dad15c901391175545d0009511a381703773ceed706e77c2d0b867faf62bc5d000072cc05a0004463dc5fa40, 0x77c5c33fba1751ab9798b233c2e80004f0680d000223065b79f18711563dc5fa400d6666044eb2dd2a3800218d0314b1a5f08f31efe89b8dc2e8ac24327ebfd3fe2f06e2ef8174548f5284d80011c9125e0bb00088c194eb, 0x5df5b2b52bd40a26c002231563dc5fa400d6666044eb69a5b8196de7c7c0010c682c697c23cc70e298cad9881361981a208b869ff750ba7d4ed85ded5dac0a0904bb0e20011bdda17600111aab0431a019241e05c0f9d86e, 0x3dd3ad562ab2ddba917bbe19a6c41dcbc0aa98d0415b1742e800046c203340003a55a30400223002086341ee1ee58c5fa40333020a72aa514d34b7032dbcf8f804554be11e63bea76c3f76af5815d15f89d474524e53fef3, 0x65b79f1f000431a07b9634be11e638bf480ab0359998102ac389ee19426f81703e8a91f9d8c11749fea3d4a19c6c46686b0002788f0ce00088c10c680e20cb6f3e30d62ac4df02e07cec608f717e900ccc082c7d17800ca, 0x5501c400223065b79f1c550431a07b8bf4812a0b72ab0d7108adad7d0d1c838c1fd0601168041a4273dd0ed633e2c90509bb1fbcf7518130a916e186b0000e95009b0011c955ca818a0c8b81bcaf62c92d87100088d5596e, 0x8d0314f706648aa6efdeea58ef285d3dcdbb9a4670d0000029c98ce00013da08ba0006214a9a31160d4e9ded5d47b8335fb1640006283277a29c5580000262275a957c715410c6806507f418045a022c1a99fbdaef4d9014]
private def c_0_10 : List Nat := [0x52b3ae211880e26f055a5b16515c682080d0b1f623dc2a1c0d123b9e7634b5eba8cfe33af68d44d968c5c0d62d6b44388002e62783b8d61ac000078d61ac00015c261ac00027b591a8000075ef1a40014a832dbcf8f80021, 0x45f45c6800044696c196de7c6086340c54be11e638f717e90381703449cecd9d0c051717171d979e34a4a1ba4da6074a75c1b400007ad61a4002f6e601a83400027be222c80006b065b79f1f000431a06299a2b868e3922e, 0x70a56d32832dbcf8c10c688ae0113b8e653a68b81703449cec590d03dc19abe0da1b7b75d406740f79cf08d00013cb81703cffcec6d0db000058e58da000270196de7c6086341a2e05c0f9da5b1ccb00d1b8518a340338da, 0x17e9022121e5803421624c7057b4f70664877f6be6692b01717fca018018e4a28a518aa94a4811b486c707136d1afe02c5e51c6df18e0c5c25f83954c0d6003b30df36f8307000009ed306f80002d1e06d000002b010f1a3, 0x2124be930e000088c06703e0410010f3b75001e2aad04b631520bb40060241904a522b047210925e7ff2e98cab71083595c1a14986d00002c028d08d00000041906b0e2995171a370a56f6f3e3e00086340c54be11e638f7, 0x3fe38d452911c8424c64421e600111a9682d2520986333728115a461c600000a2308008406703e05cec528bf00f15568224851a51323a84b63147ba4076800c048aa1c0a454519b63f25161b5c2918bab1c7714a000de0af, 0x3539c717188580a55c2a630d60011184013803381f02043cedd421800f1556825b18a3dc5fa404be905da0030120c871a8a522b047210925e7ff2e98cab71083595c1a1498358001391556825b1ee2fd2025fe04a1ca8a77, 0x79e53b27d668ee3cc00702e06ede2aad0208a474aa8a53e2940000ce05c0c200213caed112428d2836852e9e0d61ac0004017e01e2aad00188934a264e07c0810f3b7508612d8c576800c04832d2d01b858f30d62a870291, 0xacc3cc0022352c858cca958dd896d7b211f200000a23e26031122faed70b616702e06edc10c68e766cc7b96300f1556825b18a2fd2025fd2db10528f390217d4b2163331ba044f829dd144697a14a00111a8a3366a64a2c3, 0x4f7c4d0c0078aab412d8c54be9045fbb4cfc00c0483215e2a8700a57e2fd36ebcadd43cd32104523a554529692817c9db5ccb98b9c60a500088c10c681ee58d2d8c517e9012f8f90bf2054519b1e725161e646b8f3ca7477, 0x18a0852da182c71a39dba83661af89afad969eddb89c14a1286d4810bea58ccc08b4c53ba2c6e4d4a6a392b842c050730c92f441446866a18820f0d172dd4977519a41610000001019c0b81840043cedd406bd96edd122fa, 0x96bc0b81f453c50206e0000742f05e000074ad46d0002e62985300020aa9990a69616b9188e5315e000050770a2144000010d63e8e08a5000058051ad0d600000a2301889381f0200602403c55064b41da04017e3dd2fa40, 0x4d5cadf1c55e009060fe8306010656a0f11b15c0d254382958b54b55fe1e4392449bd803819a603400000a238ae3dcb18dc0343838971128c7be0401a000419232ff1c0000c101a03400111f001ee58c6d0bc9bcbfc6e10f, 0xd86edf51f3b8d011e63803e00398288c915ea563bc6e95b6984689616806a60170082068000399fa104000320284f0ada6518a9d6820a6558d340d06f00ae54730b4bfe98cb701a0000051183227856d3ad0469aab1328a6, 0x4bea28ccc810be06837a164ea2355426003400005f2611a00000a958dd6993aa9d5509803780000288c060f72c62fd20199811d152fa8a90217c03f0248e101126944f63141976b851c4e16c2c042010538a5e0679747bef, 0x1391a00273b3ca29f47d52034a5a0b49482618ccdca05861bd231c1412523623a60d0a4c250e34389d428a4511a068000163981bc0022300210006224d289ec62832ed70a389c2d858084020a714bc0b819e5d1e3dc5fa40, 0x940000083f05c124228532c6bf90da355fe1281488d4a8144ea12ed1e65e5a830094000008294a8ef49d0510009d4fde5d094001118010188934a76b851c4e16c2c4f610381f0200602403c55e000c85f8f74be90062821, 0xd1f3acae25396b2f0350510000be918dc000610cba651920011aaff14a378c21974ca2bc00039ce8298002355fe128528decbab045441f0940001797714a0001f82e09211432826e00128ab850d061107327503065ddeaac, 0x43c128288000160bf3a84a0000042000c449c080180900f15780032d290a13df13d440681302e07e474328900221242284a2ce298578512ae143418441cc9d40c19703400000a355fe3253a82911a95028bbd1b89d8976ea, 0xa658c288310523751feae0620011aaff06259d563bd1bd975608a883e0c40000146abfc3283fe002bccbbbd4ea0c5a686c11b2d62b8b23104b808d5106200052957d0639828bbd9d6ab0cb84a168144002652b67dd31aac, 0x190b074318c0a20000b1c40a2001118f72c62fd2003251466e4a2c36b853b27a958eeb4eb32c10620002000ce07c080381a0620863473b3ca1bb571040340000d0400188938100301201e2a83205c1781f91d1201260b045, 0x3a89502506c17829ac104e00013c6b86c0000051181a15410006224e07c080180900f154190bf1ee97d200212c71a39d9e50dda7f5768f2a26f08217c77c0a74a6dd4f6f2b7983190217d4b17133291c28c0829dd16af90c, 0x9c1b3516ae851af5dcbb71cfceb5d3a18bfcf6036d0034000133b22ca110360000020990730a8a632d192a35fc0fc170494368d57fa0d0bd24b4a76b8509ef89ea2022c7216aa88580495bdd05498694ac6e70a1394e8de, 0x81a53534284f70187df13022c715401219d7894e98809c00000807019c0848065034893818098aa0c8366a2851af5dcbb7e75aea2ff3d80da9c2000000203112703e0400c048078aa0c82001a1541450711d0ca2417197d, 0x2c65d01320e61514c65a32546bf90da0d9244740601acfe89003c55d29a9a1427b80c3ef89ea2022c7028bf4cfca91bbd8bc351b827000d2d7895229ab161440000104c8398545341a17a4900303454c0667f4480c8ce951, 0xe07c08048078aa0c8826a2851af5dcbb7e75aea2ff3d80da9c2700000206806224e07c08048078aa0c81705e07e1260b0450a658c2704047fa8a146bd772edf9d6ba8bfcf6036a70800011180109c17a0b03f05c12422853, 0x4f614789ea21390b6166c3aa7b11fa67e0d8008370ab33a5f0e18312e304cf48020003dcb1b4d0524726786e0002789e8290000c814802004000628324ea5454398714e0089e06c0001dc518510000042000303454c06224, 0x9c80a3173cf928a2936c810be8591275876c0a00067f4d436c204f50800000b1e808000214694d7aece2fe7e7e60c40000144600c0d1530199fd12703e0401e2a8320802fc7ba5f4800863473b366efb8384ed29a9bb5c28, 0x72a0c93b47d8843b531a95bee3162b8f72c6904145508d0010f720b4b6823838c76fbb2f5d39224d980b68d40500011180572a0c93b47d8843b531a9555756efbf00dbc3162ba5f4822fd4dd2d1a11a0021ba4b71cabf034, 0x3e99830f4b61a81b18ddc10080001d28b0d80003b80a0b21640002800ae54192768fb10876a6352a65955df7e003162bd508d00103420b19496f626eaece964a83cae07b779d8ce183980270df0080002360d09c00000805, 0x4b689389afaed69ee1689c859b0c3768632c4ae4690933401160517aa3430831ee0ccbfebe06f00800002b950649da3ec421da98d4a8c5ab77e802028befc022ba5f08f31c84ba050e1a3627674b254381f3b7519fc67059, 0x3c2353008a70012be5f9173c23512b57aa9ca1c518001386cd230e05ff33c3608d0002788f86c00088c4e0f717e9027acf848c666504940c60a000001006068a99bc2a2674190218d00333ff03e05ceddf707013ba8d9802, 0x2a60092d8c544802403c55e0101828831e26bebb5a7b85a2702042c009b0ddb86e05077437aff20c1b267c8d0e3a193b15c8840100009c3663dcb18288dca6a392b8d0c65895c8d326424468a31f429e861ee0cd5f014000, 0xfc1704908a14cb185e82c09b533b34299f91fbf4d4fa59fd8210000080181a2a60333fa24e07c0803c550640863473b77dc1c026a6d2eecc8267ed4efd1fde96008000008320431a00601acffc0f8173b77dc1cd9803, 0x92401c0670212000c0d15300444c3291dcfe893818098aa0ca340e7741b33646b7022c71f7f070430187d828081789d9812b931de3754d0a2490dc30db254d4370001d01442880087c1d828800cfda59fa0400008c461028, 0x6068a98022261948ea0ecfe89004c55064ba1df071e0e086030fb063c4c08b1cbac6214d2c0080ecc2899dc34a55c2a6306200118b100e20011180100817a0b03f05c124228532c65d01320e61514c65a325468d57fa0d, 0x1201e2a83280c3ec203b3d290a3ae71376e0458e3efdd41d828c6e535726f1012012000ce9b8c351bac91ee3b21c586d482481d80003a15a1c4002230020102f41607e0b8248450a658cba0cb464a8d06c9200e03381090, 0x2261941367f449c0e2a8320dc0c79dba0013a9810ecf429c1ddba757dfd7130f0800600111801006068a9802019c0f8106e063cedd00040bd0581f82e092114299632e80990730a8a632d192a346abfd06c922264773fa24, 0x800000802bee0c9f1ede815f075940e3726a2abc6877d9fdddedc00b0b395f527afa43796f1780f535ef6b7970b789803000030010020000051201acfe00801a7bd2e4cc4ac06d2c00800007019c0802090006068a9802, 0x64ca5d6197b64eb450d9e26a967c060002e6cd404800003b69d6ede7c7b05d23b5dab1a34e80700e001d26da75bb79de67f77c85e7300700000c015f7064f8f6f40af83aca071b935155e343becfeeef6e6a6d20f51e06b0, 0x2202a724eadd226952d9ec034630060000335040d00000288d2f84798e3147b8bf480010013e3e560cafbede815f075940e3726a2abc6877d9fdddedc75bac1e0007767c880183ce08a5a0b4940be026098636b91a4cdca0, 0x8c52886e00003d7c8510000ac418310000074c6c174808400001446010013e3e560cafbede815f075940e3726a2abc6877d9fdddedc75bac1e00077660f3820bf1ee97d20163018a2946199554c1536c0829c4d6af814, 0x4c3fc47a5d08820c000017660841902641cc2a2983f05c12422a0d0bd248d45f77c755fe080d00a6e76f46862903818bad814ba1df6f1d659fc2886e59af19db3bbb87ac78267e706f00ef6da0ec23e2e0310000212a876, 0x11d980c00000800e9800800001021006000008320046a2fbbe3aaff07959b9dbd1a20740a77dacb3f8687760f36e704006011d6bb3d61c89e33c0d9601c062fe23bd1c188835945300100007e0b8248450a658c2f416, 0x162c8590001497d459000014e5c5780005b46c5580005eda45380000201001021c15b5634113676ed9063ff801398518a3000004196985fc237a3a8612a0f45180005b4744a8001d0b10468000040074e8dde7707f05031, 0x42fac47a5dcfc8513aa3f063ab7051132a228e346d514e5533f8ab34d001df0af165c1c5a0bc58dc02e4079184316bc8a52cf9755c9b7e280c40003805b30c6280002c638610001d02f05e00001ea105e0001d0ae85a000, 0xef0ffa730c800000800821c151a36a8a5e079fcd440077dc1fbc3fe9cc3140000100401010e0adab1a19dbb6e0829400002003b04518000020111180207e0b8248450a658c1320e61514d7f21b46abfc65a320bd05ba3bb3, 0x14e406b800002008020a37660873f0c5d3bb5439f3976a6a0648c5000008023b3cfc08462e8335032b3f8cee083243ebffefa314000a3778ed76a8ce00028cd4400190325dac68daaef865000e09bf83ebfeefa32400707, 0x1fe0846e0738011a36ae9d76d9fc6e000446010188c51fefb02f41607e0b8248450a658cba02641cc2a298cb464a8d7f21bdbdbf864bad7fce59631a80cbc0c6b83c16436cadd9668868c6e0001d036c6d80087cac46d800, 0x62315f60211fe39f7f03f05c124228532c617a0b747767c0cd407defa3e51fe8ae583747d80007e0b8248450a658c2f41604c99c4cbfe1e63e40004ca0a3cc0000100428c39c68daba75db3c5cfe39c000a3002008188c5, 0x62315f60ff1b839f6f6fe75a3ec528d70c4c101e0db1f9ab51f8f91fa9d8add963463f9a21050b16fc8419e062000264ed21000007ada20a000ae1a3b8c3f8000b21e61607e800002008020a3d3aec79b8fc000010010a3, 0x47e3e77f2bc1f788f8a1a37c9652c68fd38db401e00002c71c7e800002fa34b3e116e3ec000e83c037000468daaed862800009d1c528000040111185e82c0fc1704908a14cb197404c839854531968c951a0d925d1dd9821, 0x20ab287f1c8b296348e83c00101ce291d0003a08e11c00003d3c11c0008a3d290c00028c02002446084628dc1ce0c42f41607e0b8248450a658cba02641cc2a298cb464a8d7f21be8eecdf68d7dbceb47e03c289b6b568db, 0x11d686200088c518020020101885e82c0fc1704908a14cb19741968c951a0e614836497475fc099d98211ce189820c584a3701e7c1c144333f41fd07e9c1600719d0b356bfedbdca51fefe75a36df2214b962302b11c, 0x464a8d0730a46abfd06c92e8ebf813623b283b48f11fb9647082922b1a372346d562882ddf0ad12a8783703d24849800046c1e4900003a15a2b40027a15b51c5680023a3f76a922000058c511f000020b091e001f07580fe, 0x24572ec691c20a37149468daac5076a0b77c2b44aa1e0dc0f49211c0000209792f0010f90192f0010fb9f92e00088c010041460841e70019c6a018baddb4ecf3f3ffaae0fc1704908a14cb185e82c3f1d4ead47fb8cba0cb, 0x5944d26912427400027b312680034d6c27e24cc000e853c3a0002230040105183ce004989782119c6a018baddb4ecf3f3ffaae0fc1704908a14cb185e82c3f1d4ead47fb8cba0cb464a8d0730a46abfd06c92e8ebf81311f, 0xb96001500005e02f3c93f000008022233900c76d0cb464a8c1f82e092115d98212663409e2e570ae0b0f13d0010f95a13c0000105180200307c18baddb5b8c7e7475fcecc108e81b91a36a933416efa16095e520f44b286, 0x464a8c1311c34a15aca21425e470002230080081083ce00338d403175bb69d9e7e7ff55dd485e82c0fc1704908a14cb19741968c95192625c7208e13ab1a4f612f8e9e4683c801a5cb1f5c2b82054470000020020a89faea, 0x5783ef11d94e1ae148f1227c076ac6e9a1d0e089302a27499444e12456678108000554613295b1342c89d0001463723408d41755c930004460080203f05c124228532c617a0b0fc753ab51fbad078087800cee080c4ba0cb, 0xece22f393a0000212c12600088ccf11c0000110a08900028c34068000011d482a000008008a300888c18baddb43f01e021e0033b821a80bd0581f82e092114299632e80990730a8a632d192a35fc86fa3bb3753ab48e0d7, 0x27bbb0a2588414b96c78d0266001118d01a0001119be2880010730a04cf6828dd427a0001f82e092114299630bd0587e0030c43f8156ad47e0c76d03ce0033b8202641cc2a298a5196031c5b8f34a15b3f1541124cc8e126, 0x3904f2c782100028c6e0dc000294060310c5b681f82e092114299630bd0587e0031fc0ab56a3f1f236c10c723465720f83ce0033b821a81968c951afe4368364920e8d01a36ab145d04eb11abc3919f9ff933aae4f0e7bbe, 0x800f2e2ae00000802f0c558000a32a654c0000f5d854c000a37904f400002003a749e000146f149d0001461cc398001460139e1330000f3800311968c9518030c43f86d8213471c899c25f1c373c82e539ede4d0623, 0xdbc1cd8a20e3504cca993ddca0fc1704908a14cb182661514d0685e925058060052adac35942c2aef639a958d62bd0ac86e2c2f3ae1962d2c149e9c8ad7a59400001e2658800004146968b0800014e1cac80000200b94958, 0x201ca222cc001119642c800111974214000d195c079c00d400319c0849993cdcbc101f82e092114299635fc86d1aaff1968c82f41614a0980612f5784b916880d0e428d2856954224de23fd5a22400003079c0067021, 0xd0e552e1bff378b600e598d5a5b295a652b68fc125c02d800017b9f2d80000537b2d60036f08d0bd0581f82e0921142996321432d192a3101888b21664cb3acb416ab036601b9d407d2f41f000010d40b500005e02f39168, 0x15b51ee18cc1a05aebf16d14c5a044800072d38b680009e330660003465700183ce0033810ede0e6c51071a826654c9e08ddcbc101885e82c0fc1704908a14cb190a04cc2a298cb464a8d06c9214a0301f38f34a158b5e7e, 0x2d6201031642cc0f8b616a9509fc5303715b51c6657e4d5662c089a5587525e8ad0000bcb616c000066da96c00000c1e70019c0876f0736291a1071a826654f7283f05c12422a355fe8342f4922b868e390892d84ae5427f, 0x4a72e438ce21fa7721992e07c070000a30f01e00002b0f01e000691dd8eacb600005b4c068000db4fff3f0d757988c66000dbc1cd8a46841c6a09995311a17a0b03f05c124228532c642865a32546bf90da355fe836490d0, 0x6405bc0000422644c0003805b3181f0002ca2240183ce0033810ede0e6c523420e3504cca993c27423772f04062099854531968c951afe07e0b824a1b08a8d57fa0d0bd248060adb869fc0e2f4198340b609a0f01627303d, 0x8d57fafe12a0f8898a82de0f800165079c00d400319c0849993cdbc4e846ee5e080c41320e61514c65a32546bf81f82e09286d1aaff0bd0585280c038878b706e248330b62ac47a3e67303d12a0f8898a82de07000004, 0x14a6a09993a2780f8b281c1da22439b148d0237728cb464a8c1f82e0921151aaff5fc490b621e06e1625c8719c43f4ee43325c0383880001d89c0700004c8398545341a17a492f42b21baea0cc0002355603e1340f67303e, 0x38330b28ed8d04f09d08de080c42f41607e0b8248450a658c850cb464a8d1aaff41b2484d024db5398b60710b05b93fd4723552cad878b300384480e00088cd30890004bc9722d0f000018803079c0067021dbc26b6d078, 0x4008000046c060840000400e01c000a376a070000a541cbf80183ce006a067021dbdb949987311a4e89e13d2a6c500e03e1980384a8712483401b80e00044c4d96f0e20001e003e0033810ee53504cc9ea0e2a7b7839b14, 0x2744f33f83e0000c4077023500fc1704908a14cb182641cc2a2985e82c29465afe01800c5a01c8d1b549e67f274ef803f071d63204c8f94cf9f93aa3f298087456ad156599c7951040421328c2b900f00000f0400800002b, 0x4c032ab8710f0c55f789b2c4fdc75ed5d9f097c741adde89c8d6c6f321baef3f47f3a582880007e0b8248450a658c2f41604d0053589d3604680016227aefa4f0eb0000040170a13600118a660f000000bb00e20036f133, 0xee21c438001460139b85100002e5483c0001cc9d6d50620000183101dc08d403c07c3f33f8510e64eb6a80e0000fc1704908a14cb185e82c03818f023500f01f0fc0061887f02ad5a8fd076e60a2f6b3feda614836490a5, 0x88ccd97800088cbe17700088ce1174001d87dd7c9f51eabd4965000564b295900001be416500001be39590005644f89f00001bdc15900106fe3153000297e28a50002945280014a2940041eddde34528000ee2604c000, 0x120240022364e600002233c45fc002233ec5f80000e08e0f07b8bf48056a041798b65f4bc2963f45e4000044da5f40000e1ee2fd201742ee5e4be00001c3dcb18470782fd2000c2b50222d94e26a440bc55f3f4c154b179, 0x608c718e000066cc98e00088cf198a000038062325864216897430e000b983968e618000a3084108003f47f3a58c200001c3dcb1a5f08e03003f7d0fa3ff8217c2f25f8bfa325865c4621800be0250dd9f6a860c00004, 0x5ff280a006396d25088199810640002233326640009e280500000163d465c00003063b78310fe0e2fbcb100ccfcf8007098055ab47b96308e0f05fa4030e5f8bc130315020a71fa220a586197d8fa0a4c756525ebf197190, 0x118d9900000384c003063b78438621fc0ab56c1f1ee58c2383c0186413a94c47866cc397e810538880c35591f4c657923861c000982b665d7f9292812f4cd80001c26001831dbc1887f02ad5a3dcb18bf480640ad997, 0xbf6450004a8a4363c8a000020450080009732ee469a2000d348ccbb3420002650b340000018fe01c6216019f3414293819f0001328a1a0000a68cf07f3fb390cf800011214cf0000080cc198002e60cc19800146013b519c, 0x20f2ecd148d2b92c8838001ee58c5fa4002041c0d55d31241c0022331262400237ba647400003dab0976f0621fde3a0d6ef44fe640705110ef682102a83e618d923c341429381a13454d474810ce006a5913e3b0474d1914, 0x32f3c8cdaff2dc57094d7c95d4d483800dbc18801ed50a2f6807087d9e67c0667e7d1b41dd11420e41c0000edbc14443bda007b54310fe055ab52f84798e2fc8eb1151c41c3f9fd9c91c8d0cf32fc41c0004c9fc684001a1, 0x7efb3cb100c3099f883c9ed8cfc200efed2cee9f46d020e0000667e0060c76f0621fc1c5f7c57dab0960d09313feec7178edde89c4dbf7f80588070980a221c211864be11e638bff322fbdff047c1a58c39903380cd9b907, 0x344bfe301402280000cbc93440000715a81116c2383c1ee2fd201783f400c7f5a9b66774b699bb5ce1433e6933e0001cb4b3360000b1e430e0004c0f717e900bf19992818e5012532e6848a0000060c76f0621fc1c5f789b, 0xaafb78310fe0e2fbc4dbf7d9f15f6ac252182960d02ad5a0304995313e564b2a8230661083914f5bad0528000199f801bef136fdf67be1d2cf9a2b80e13014443bdadaa108310fe30c3dcb19142b50222d94e30e67c92c72, 0xd9e29780683f9823883be1d2cf9b6d1840525f8ccac39285388a0639ab280cb9a18e46885280013c4e08a00010ef687b9638113eca74723a468a3034d052430148000040048610c000066a110c000020b9c4b20e00001831, 0x2fc5d09c2325865c4621800be0250dda16c454c002233d64e0000877b43dcb18bf4802601497e332b0e4a14e22818e6aca032e686391a205200007003063b78288877b41887f0710543dcb18bf480032ab8987df15c4dbf7, 0x14a000020a32c029400003063b78310fe055ab43880e1ee58c2383c17e9000605114a6a380683f98f70471077c315c4de967c9b3df36da3080a7839532b50222d94e220504bc1fa52c5f58b561052000070f72c697c2380c, 0x17e90006003d2cfe75e94663b594ac80013c0581d7801d60005187c0f80003b87c0f8000518048a02dc000771402800000116e1c40000c0060c76f0621fc1c4148a57de3ac1480027bb7815557df66a052e83f98f85ee6c7, 0x859a58ac3e97c82833f1ae9a42df7593d0f8fe75ef6b85a58b638eb2caa28bc2969288c96185f01205568a1b2e867c5b800447c74cf8000740540a80001c3dcb18bf48097e4085f52c666041102b25940017d01c3dcb194e, 0x4be11e638bf4805f8ccac32e305a4a14e2280260991b60f5c076a922d7944691d95c99c1a13212ca000020a31a434800004002580b000072a58360960001b78018621fc0ab56829cfe0392f84798e3dc5fa4001855f4d871, 0x30d9fd2fcc7019584111ac62230cd083364c59cba8132db51ad994c3471c8d36028786885b0579a82d80000a0ee15c2b800074119181a60000201c8130260001c9752ea0000267a342000018621fc5807f80e30d9fc7b963, 0x4be11e6383c17e900ad4088b65388817830e7e94b17d16cab23eb4d9d64e529d65322bf08626a8e463ac012f25c5b93fd4a16c001119913220000715a81116c2383c1ee2fd201783f4a58be8030c43f8156ad2c6440a741f, 0x1b78018621fc0ab5693d2c5278b070035060f8209b8ae0a73f80e1ee58c2383c17e900063e11ffa5b719652b50205b45b29c441fc978d7a7e8a32962fac76b29650000a73f80cd2cfa76f0030c43f8156ad01c6187b963, 0x93c58380186b527747ed9bb6666cd800009ecb4d780001c97c23cc717e031a1311ace5d4d4b2635a000010013526a40018213c021611a9000038ad4088b611c1e0f717e900bc1fa0061887f186642172d69ddb5d66dc11a2, 0x2c5278b070013715c156ad83e038c367f1ee58c2383c17e900ad4082f316ca71102f07e94b17d2b2fc4f8ebd7f2688d69af3616b8b59dd8796b4cd95900000c310fe8aee08d180e2b50222d8470783dc5fa402f07e89e962, 0x3706e000046010b30dc0001460100b81700003c0b81700028c3206400097c23ac33001f09ecc717ecdcd33429f253188a9a36a474db00002c7c8da800146b9cd98000063f80756b1d9946dbb823600000667e0061887f13d, 0xd5b07cc30291ee58d2f84798e2fd2000c8ae26cb149e2c1c03821a83065973f1592fc664ba2325865c60b494188600a705f01304c3191b437280cf86fd7afe74b31f2906c0691b366e6d8320179f259cdc1b564c56400237, 0x2ca001119f3250000070bf1ee900ccc940c7281231632fcb0d190c44be11cc021b2e305a098090be5d1ee7001381f09e80cd344a27bd3d2c066c7ec68b3b3c87e80009ed60b00004464a09400001c1f09eede0061887f02a, 0xd846aa128170000392f97101211e638bf8585619bc940c7280018621fc46e0b4130be3dcb1ac329c1f09e82a83e6192031f3606ce340170dfbb27a9b679b1c990daa02e00000802e1a6e40017e250da8b2965000011119fc, 0x2bcfc6561ff9c13400a1e1230632f504b3604980b8000040052b9b00002902584b0002788c1180000387b9632fcb0d190c44be11cc021b2e20242f8bf480667800030c43f81567f018521f0e7e7fcfc75ebf92ca6e40bf90, 0x61887f02ad350b0ac696d5bc00d4183e08fe60267e3723ff718b616c0036f0030c43f8156ad0539fcacbdce006a0c180e1381f20f8f72c697c23cc717e9000617e3325d161971928538048639409187e9487c205f3f190, 0x8f31c7b8bf4806e1921ba376000017143740014b17d0061887f02ad5b07c071864be11e6383c17e032346cd84be38211b8f216bab39ad70ae09ba1750b9980db000dbc00c310fe0540334d42c85a2db5ef6b1fa000066de, 0x4805e0fd2962fa00c310fe055ab4b191029d9fdee7001381f09ec1f30c97c061f17c39f8bcbfe7e3b8f5ecf6794fe4eeeec36c1bd7f86c37641ab3c77382687284ac2384180014e295234dc9be79a7040004c99c6f80025f, 0xcfe11c1e0f717e9012f80c0f8565ee09ce01c10d418302e56a0445b2f07e94b17d1fa7c5f0906cfc5e49ebfe7e3b8f5ecf6794fe4eeeec3776b9c2b74ca005c000041464f49e8002e6cbc9e80001c56a0445b08e0f07b8bf, 0x2b50222d94e2205e0f89fa344a58be9ad4ea0cc830275e2c482615969a4c64695bade068c49060008dee71590001326604c0000385f80cace475a693131049aa7106000f71e57831fa0036f0030c43f8156ad83e038c3029, 0x20c5f8cca325865c60b494188600a71480be026099b3436c7cb2d6bda03a890e67b6e19c83000dbc00c310fe055ab7801a830603014e7f7c39f9fc8170a2f687e962803b184dcd2f07c122b80e1ee58d2f84798e0f05fa40, 0x16cfe60217e3339fb682c32e305a4a0ff228ee8a705f82618c8d9b360f282b81251db6ab289dd16c0036f0030c43f8156ade006a0c1829cfe05c28bda1fa26e6916201db54211861ee58c2383c17e9012f80c7c30073f3f9, 0x480a28bc494464b0c8d9b329cb448a4d52a63b77f65160ede949121000589f0c0135db1b77a27b27e6bce1060000a73fede0c405c28bda1fa26c07003daa1087f02ad5a6187b96317e9012f80ce01c13c1cd235060c83696, 0x782fd2000c7f30133f6d020ef9890c810bea58cc97d8113ec881a33076bb7f37aa5adc5dd43cc972784a3115c8b48438002fa0387b96329c2fd2000c282c5ab09830000333f00edbc14443803daa1887f0f72c611c1e0bf, 0xc40a73f80302e145ed0fd13621f67be49a405c00029cffb78310170a2f687e803dab0960d0fef1c0ab5680c16de788369610fb69f377d35c1f4d408700026df200e11c58b6f05110e00f6a8420c43f8c30f72c697c23cc7, 0x810d08a71104eb584acb4d272620459b00c8000326e50a200014e7f01c3dcb184707803001ede0c43f8156ad16e05eabefbe0e294d43dc11da0c4dbe17c9a5b67c047cdb436d3f92a6484ad4088b6440fd18352c05c006de, 0x4bd9fc7b9634be11e638bf480031f08ff1f7a5b4f6dadc6fa58bbffd4e1914517860ea5a4a23258617c048153005396891468486d6c087ae09ab36c8d2464300a8004472644380001c3dcb18bf48097c064810bea58cc97d, 0x7ff9f9f08fbd2db129ebe90c9a9c0a8000063f80b8e7e080a40609b2c40573f3ffdb5badeeebd7ca21f56ea7054f47728150000387b9634be11c0617c2f25f8bfa325865c4621800be0250dd9f6a821c004570063f87380e, 0xf847de96d4efa4908004466345b8000089905b00000896c5280001c27001873daa1a23425ecfe2fc063177ff9f9f08fbd2db129ebe90c9a9c4380002e1cc018e7daa147820688d00392f029cfe2fc06015138f2b75b17, 0xd95b8d100001c3dcb194e0f897c23cc717e032161a92b159d9b8a91d6698c68002ac0392f84798e2fc528b66846b001ed50f81a23400c3726e9f9b37623b10759a65825c2b29243fc29b1c97c00028cbc97900003d73179]
private def c_0_11 : List Nat := [0xd86688d6cf50bb9432b0141d959e57d0f17a6d82e800004004db1b6000608db1b6000066ce1b60001dc0505d0ba000018e7e001cc3400e4bc11c1e25f0191ba3913eca19580a37dace94c989dc35a0012f9dd0df9597fc77, 0x2759c8e8a92a35e42e8000180a73f80302e39f82121cfc0387b96317e9012f6ad14a2d9a114b9286660414e554a31450879cc97c23cc73585e5858150e7b5428bca2d82703107ce001a2341562f8fed89e967e67c4c6ec2, 0x2fa11c1e00cacf1dda6931ca157c8e189a68634002233d82f40000302e39c14f0410f3980a873daa145e516c01c97b3f8f72c697c23cc717e900066ad14a2d9a114b3582de4a28a332aaa0414e2439f82eea77f6c4d93175, 0x2e8b60af1953fe6590f54b17a0002364432a00007b1931a0000667e7f60387b96317e9012fc810bea58b89992fa2f4f8c0829c440c699560357c8a9312182f40022332a6540000e1ee58c5fa404bf2042fa963330208814e, 0x2c62fd2025f0e61a001ed58d02729ec810bea58ccc0829c5f76207c08f31c0630b2f35947c0e028d9567b1dd286003790031cfc000725ecfe3dcb1a5f08f31c5fa400183ef3f6874f22f54517831aa59192c3012b44a1b42, 0x18f28b60879cc175d58bd3726e8a1be17e79f82e8007940384e0030e7b54344684bc3dcb18bf48097f6253d90217d4b1992fb020881436845d05296f2860012f84798e2fda1275268564ca9b831022d775cf2e8000070f7, 0xaca5bc919740000224996f0000e4688d10000385fb420c8025452960c80000725e4be11e638f717e900bead82bc5dd4b49401252cff99517a878a180046f77c5e8007c2fcf3f087000054310170e600c73ed50a3c1014e7f, 0xd3d15c0b87300639f6a851e080392f0bfcfc485d5ef2286190ba3170c800006029cfe00c0b8e7e099f8908ff0ba58843c5702a18b8000e4bc3dcb18bf48097c3214b16ec324a28a51866629c8130f0202fdb929c441128d1, 0xa40b87300639f6a8510ba0333f96202a5b043e9ee08485d5ef22863fc323ff8ae18b8000e4bc3dcb18bf48097ca58b76186364a453902a30cc85f30f022dc94e22089468d652de48cb78000ba03014e7f2c4054b6087, 0xa6850c0007c4be11e638bf6849d49a15932a6e13b1884fe474920a01d65bc0000302e39c323ff9cc17406029cfe5880a96c10fa7b4b09b0e7b5428f0401c9792f84798e2fc90be9757bc8a196f6849d49a1593706208e921, 0x185b043e9e0c8ffe73121287ab7538a516cd08a5b0c31b250be19929d0203200000639dffce62d9c0039ed58d00392f0f72c611c1e0bf48097c063abde450cb794b16ec30c6c94333020a7110aca3e09c92dc9d57c8e189, 0xd2c0387b96329c00f6a87c0d097eb28f841251b2aebd1d8f4cdf0ec00003801ed50f81a07b8bf48097c060b76195947c139413956590ec3ae6f8908000ba5884dc5702a05c398031cfb5428f0401c97814e7f1ee58c5fa40, 0x98ec5e731ac554a5146179048055d58842c515c31704e001a23425e0539fc066962423b18eafcd7af4f59118abe3fcc386c32c4ad29e0e4cad5adc9210002103e1be3b81b092aff0d80003e43325c3448c16a37c4600000c, 0xe001a234029cfe3dcb1a5f08f31c5fa4001852d8bc949cca28ccb11810538881217c2f3b59118abebf0c486c91a48eb186200005c398031cfb542885d136191e8ea701c3dcb18bf48052e4a199810440a725f5152042f847, 0xd4f15c0725e0523dcb1a5f08f31c5fa400c4d093a8330125654b1881166648ec0804e4425c5068ee16c360330000040106c0d80000586c0d8000525f60d80000b87300639f6a8510ba26c323d1d4e038421628ae05431704, 0xc40002e9621360540b87300639f6a85101c1f0344681ee2fd2025f08e030323d1109a9c1997d2eea5a0b4940be026098638d25e2502975861bc929805a33d10dbce33fa5b5ebd30660000b87300639f6a8510ba26c323d1, 0xc400c323fb8085b35e884802c74760640000387b96329c03001e96acf004a56bd0c80000725e17ea5a4a009296d080480001c3dc5fa404be11c060032fa2d94b416d5a17c04c132ef1a4bc29758660168a1b33faf602165, 0x2c629052ead22000c73bff9cc1cd2f84798e5e5888640c8000070f72c62fd200620126660414e554a28018e77ff3992f073cfe97c23cc7018d08bcb110c8050880a9631a46f5087618feebb8a40000387b8bf4806660428a, 0xe600c73ed50a3c138046801c97814e7f1ee58d2f84798e2fd2000c02a1762b89b2c40cc7de7ed0effe73062012a28ccc0829c2913a8a5269ab4880642de565e898823ac0578d5fc843440480001c3dc5fa400c4024ccc08, 0x98e3dc5fa4001800c14e7f02e1cd2f0e78d01a36af040f81440495702ba5b623e98599fb439587fef44504e6dd65b075bfb37250f568a516cd08d330c50e0cc2e9e70120011bdd10ba0002363b0660000100159e05400017, 0x25c3448105100000c0bed527802414e7f0631a1df7077fc0387b96308e0f05fa402a656a0445b2205e0fd18352c0cc000a37780a4000090180540e6838aa05c000010058280a8000060249e0fcdabb78398090000392f847, 0xd0603882707373a9df9bfcd2c0380000302fb549e0090539fc18c6877dc1c070f72c611c1e0bf48097c063ec8aa01cd41457fc0cf456ad14a2d99602060e434c4c94332aa92540828260c0a0a9c961453285996601c000f2, 0x180034b071e000273ffcc080024000877b85880480002a1a0156b281401c000030180240bc68daa4f014e7f062efb83807cfc320d4702e06039fdbe5081af53d8030000240380c02f1a001ed52780a73fbbe0639f8641a8, 0x20c9e0ec106400001809d58fee0267ed4cfa40be89f98fb0d403e0400000100181605c003ff801a4007000007a5838809350039f0e7e080ffb4800900000f4b071d5805634689cfe101f60ff019de1df00e000004020d3, 0x2b1a0d43ed0180cddb685cf82fc238f74be90052a5e62f31da11902bc5dc2ec94514a30ccc8130e17e7559e0c45b677864cdb5eebcd5b10e000010010c819000008eca190000771141880000479e174003be27555c19800, 0x7d9a981f01702e0000180ecfc080dc809d5805744e7c7d2fc019157d4e39f6170010e21c00003d58056341a87da03019e7c76dc10438265fc0b86583f41c44c4c88d0928c98509508a86d51c530a0af06b8f510e00001eac, 0x214470280e6b0c1100c0b600000f560158d1a273f817cfc038643bedaa03052017000008548a900000760e0a778ee76a8a900028ddc8a400000df6becd122280000301203b3f0877cda99f4fcc02e6a043800007a27563e6, 0x81017fa28ebb4059d5605c3a7a1ad21091d94d06980044676876000007ab0528f717e900a89776683ac000163da34c00003cfcffb3e007dbc0997f02e0bc32c1fa0e2261944804982c8c985045436a8d634530a6e58b1e15, 0x372fcf621ba16c2fc528d39283ac2ea871044759301302e00001a5f08e3dc5fa4052d05a09978586603564940ba294758a91d6000b9f1b1d6000018f72c7ab0528bf48097c03edecf82a781c28e01a414528c33291e408d3, 0xf53157013ab00a868d65cd5e76bf808f4f538fe75c29358e7c77e05c00003d5801c0a86801221f6f08acfcffb3e690148ff353017d65ac1e980900000c04eac00e21f6f08acfcffb3e0a902e6a0106907f9a9c0a868, 0x1d68c96185f276a90c02d14364e0bfb62b743c8000b61ee58c5fa404beffa4085f52c66523b1681053ba2941aea34c003fe04c0b82f03f1321944804982d45822a670a658c5b00014685c4380000849c41000dabb59df820, 0xf562872bccd08200044670c7e00000697c23cc7d582945fea6153c594b4941d64ec2ea87658c008eb260263ec00003d4c22804eac02b1a1ff3f8d4e08014882cfe291df6fa10fc0c5b0bf08e3dd2fa401a6a28bc296, 0x4c616476000007ab0528bf4be11e639043fe0f07ba40d20cd0c82d81d86c41dcb5a040502ce25bc8171c4860220000019102316815605cb4874c7653ea68424760004d59b45bda30c39097511800000cb38a6b419085b910, 0x98e58c7da8a51866523c811f90202ff452087fc882771d8cb04a32651d5ec9b994180bfc7600000601f6f67c1522900ac68daaefa730871ee58e047454be11e638a517e902146c2e07a33751905b03b0d8ddba942dc76cec, 0xc2a6f275993d0c05c0000315f8547dabe479212f23891f800001e154c71f476c421f600057858a2c2bc00003d5805403ede1e59f0526908d1b55df4e610e2a7537037ca6e6146c2d4fc5b466ea02e0245f8471ee97d200a5, 0x2b69d933d86378674c9e15d0d3ac76000007ab003ede1140240ac68d4c05c7967cd202a4526d577dbaa7368c10fc0df29b9d4f0a3610ec04c0b82f0cb07e838898651201260b23261411551c530a6ddcb190a1f856d3b586, 0x4c8398545307e0b824845114027560158d0e582c02005220b3f8a416cef843efa0b00000182e07e1242285804c8398545372c9946588acf9a40480af4d01948f05800000c2f41607e0b8248450a658c850cb464a8c89807, 0x5c124228532c64281320e61514c65a325468d57f9135fc391ba99d4c76185b0f20dc8f23ed4e0e41e42704e0000e8790f200053d000f200013d0f8b600000c45009d58056343fe0400a44167f1482d9df087df42bc00003, 0x8a644c2f2fe115b70270c2bc02f055990a52391baa630302d879544082060000031968c95183f05c12422a355fe44c0384ec2a3ec7e47d2b88f044e8621353839079510138000fbbc88f07e00000601f6f67c15217a0b03f, 0x27618d444a04c61bcd1ce2afe0dc2c0007f9afc273f409c00001eac02a05cab007dbc024340ec0b02bf480187f9afc273f40300000091109c00001e90d5801f6f67c148056346d577d39843865153c0f466ea1200990730a, 0x1d6a28cca4781053ba28413195d45bad74c65711e686a9c4242080000e0507326316c3c91e041a9c10400003d5801f6f67c153a40520158d1b55df4e610fc0f466ea0f897c23cc714a3dc5fa402e0828822475066254b494, 0xd21ab003edecf82900ac68daaefa73087d182a40c25f08f31c528bf02e5582c0eb08291c441b1042cb0602ff51a5ec20800007ab00a86801205f4804e00fb7b3e0a48d1b55df4e610fa33750a90303dcb18a517e900ab08a, 0xdaaefa73087e07a312f84798e2947b8bf48022010ac150e5788254403e91cc4c949ce0181080087c0194280600000f560158d1a433e0a4daaefa731b111021f460a94be11e638a517e3ac10a47180cb17fa8d2f608400003, 0x48055820a659d6164108061d6a294619948f14e0474597c0ed961909d86fcaae86a9c42403000007ab33e0a9d202900ac68daaefa73087e07a3160a872bc412a201f48ea0cc4c949ce01803000007ab33e0a9d202900ac68, 0x9cda3043f0309db700315b3a89d81090448ea0cc4a96b024ec0300000656f560a500fb78759ff5186fcce993319a1810800007ab003ede1140543400902fa40276dccf8292346d577d398438a90303dcb1a5f08f31c528bf, 0x2b1a36f08a0302fc238f74be900033fe0400a44167f148efb7d087e0634d4517852c8c96185f276a5cc02d14364e0bfb62b740180000303097c23cc7d582947b8bf4800540b95600fb78450090d11a33e6901522936abbe, 0x3b813c94880c66bfc792650df6027120b0b00004f00a1e013c0025f08f31d6c0bf37e5ecee2ff252104ca84e00013c678410015d4970d10a380b2111e4ec2daed8210005387fb0526b5d40c000008b7c0b80000602756007, 0x2fd168bd10013c2780000697c23cc7053c107b8bf48058c0b85d92866604018d0a57803ee55b0539464810be6401e0a5e01b737d0213121442759e4253a8b30570b02d9168bd10013c108000f82fc038158d0654421d7, 0xd0ab60af02130e14427d9e33a1385aeb2ae65ac76e5202e000018bf0bb251461874be11e6395e5b0aa87ba40528664c807c14a0a4038158d0895ab21b1803057f97b0de7fe7505709e2d87905832b3884204f00053cae858, 0x825a8b46b21de1040000702a1a2a1a3c45a680400ef09c00017c0c03000001eac00e018190e702a08018e7f053b978270001c024340bf08e3dd2fa4014a9798b83c98e58da10d202e17629c8192817d46199810538a0818, 0x9211429963215ab089afe12a670c802641cc2a298cb464a8d0d81562840003ee5e099ff800ff57835f428f50601a87219d50c062c22ac23e138688410712f4370180000b41c4d90700001320e61514d1aaff20001c0a868, 0x50c59c9b9560ae3406606e10015c0003a37a15c0000307e0b8248450a658c2f41622601f72f04e010cc970d1070974b26852040c020800007b701320e61514c65a325460ba8b08f1eadd44016816c0e0000030bd0581f82e, 0x62840003ee5e09c002b8382cd45847e851ea1a87219d09d6108f83800000c1f82e092114299630bd05889807dcbc101c25d2c9a148103007000001818d5844d7f09502ac501702600fb97827000d04bce451611fa141806a, 0x706942b5164ba4bf42d840601a8ced2b31813a6a0170000e85804e00000f5600900c038190e702a08018e7f05205c17099226bf8468950bd0581f84908a14cb1a670301048519c3200990730a8a632d192a341b24a342e8, 0x83b70273cdd4fafe0200600001051f6309c001f0be6d7e104000684b3b101c00000601807009d5801c0a83204039c18f00cfe0a7826e502e0997f02e0bc32d1a83f2262344c84982c8c97f89508aa8c2996321499c0c041, 0xb0002212631da15c0066d4d4d349c90c09c0033f6dc75c05c00003d4c55f5600702a1a33e6901521076f04e01d9f804800007ab0038150d00240300e02f9f34813a063cec526e8e08030d47030710b0ac7217c8588abea6, 0x378750c41ff50e579a111d6221c8000070b0164959b43266682bd5b57ca541a86f0ae000008020de1bc001820178a8378002b89316068691a48cd805900001d352652b79b4270570b156d5f1b60b000003a772dc8b873198, 0x73258c5c90a6ee674285890c820910154118024000163b620800003d5801c528580e4ab23eb4d9d64e43e19a2e17e2bc99d0e40003cc722181f0002233a21e400003d581612f84798e2945f806e0f0b0ac0070b215f43442, 0x172429bb99d0a1624320824405504606400000f806ac02a0e2161587c9a98abc6876dc84b10c500c01c346dbcfa024196de11405dfcebf7e2fd1e6e9cdc21c8132fe05c1786583f41c44c24c16464c2822a1b54714c29ac9, 0x114191e6ebf808fe75381701200001eac00e057800c58d0ed804f3bcf80cb6f08a00dbb41c42c2b0f9353157e42588346e1db8fe75fbf17e9a734887204cbf81705e1960fd071130930591930a08a86d51c530a6b25cc963, 0x14a9798b83c98e58da105d2ee57a4a28a51866629c8130e17c28d9e09e06000003d203ff42eac00fb797f11311a2680c0953a80c14301800000c036ac00e05434468e00315db03885856390be42c5a9804f3bcf80cb6f6ed, 0xafa1a210843a891443b425c822400237baa21c0022330a21000077122190006f3dc6f6028800007ab054e7c7c8ce7530177f213c000030126a0036ac00e056343eddbc031db0331ffc1342ee5d21a440c0bf08e3dd2fa40, 0x4be11e63eac0b001caf1701131f49c99a0f823c000033b0230e7cea9f61a8460004467bc4600000601b48eac0b02947b8bf48001cce9772882263e98c3345c04500000697c23cc7d58160528f717e9000370700e05634059, 0x79bafdeac2c2b001803edee0e2a73e04f0a3a1448bf902fa4753bf709e00001eac02a01f6f029dac2a4048ce00dc1de6bd88585634a6a60f455ba23f714a1902c08a1186a447a121201642bc421220015647daf224000003, 0xe01b76815db6247480321cfb574880ecfc2fc238f74be90052a5e62f31da10212ee578270900420000193a063cec1967c12200001c2c2b001b560150d0f375fbd509e0380be91d4e0c5f23f706539827800007ab00a868, 0x6281b824c16924ba17a0451999442996b2c62012e82100000f5600700dbb40aedb123a40190fe01233873ed5dd9bcc34468d0a0857f05e41a83889b1411a268374925d0bd04a8ccca20c056a863791c8e78610c200001eac, 0x5d7c3700000601b5601501c1840be7dd222443080000601b5600702bbcf6d961123bb0308000070b0ac00900dab0038150d11a0b104fde7bb76d891d21bb0193d1daa338abea679dafde98617bba701082e0bc8341fa0e, 0xadc08400003d5801c0342c2b018776f070dc22b6f14514a3dc5fa404bea5a0b4940bf04c3185d2f128044d9f48cd349c93e2182240006804c0b82f03f6280ac248a182c1146c8532c61ec000a30560ac0002b0f60ac00001, 0x114184000f72c62fd20199810539453242955b8278000070b0ac00900dab0038150d008430edee0fbb4148ce1521b827ed6e439f3489b90a205dd73d52c3a5b9a8717e3a503d8bf1ee900b188951466574b248105389014a, 0xd1afc38bf41539f1f8a5f08f31c036edd650b0ac468adc09e6999c0681874e0727c9b9178bd1ad2baccb06100000c38a8c3e23dc5fa403320876e3f4d5801c076de1539f1f882900dbb40a868d650b0ac721139b9277961, 0xe400001eac00e0876e00edbc2a73e3f91ee58c0a868d641605fa40053b58048ce00dbb5451995d3020a712009e6e430b4d91ba1ab48840c2000018f72c7ab00a807043b70076de053b58048ce17e900ccc0824053974a8a, 0x2a0a76b0ce00c1a1fcebf0e2fc5fa6910c2a5a0b4940be1ca0985d8d25e14bac330052168a1b1122358f9b9250daad806100000c7b96317e9014b25f82d04cbc2c329c17eb20142259372e38811a001119cd112000518a2, 0xb200001eac00e0876e00edbc2a414806dda024d40c802a1a35942c2b0294320580c3a535376b7c8fde16ee4d0a589e8bcb114230d488f3fe2402c85788415c00003013ab003821db803b6f14514a3dc5fa404be11c54e7c, 0xdb9a47763ae01c00001c2c013ab0038150d00876e00edbc0a4670a9dad9f02b8265fc0b82f0cb07e838898b40930591930a08a86d51c530a658c850597f21ef5f9b97e2e65648b933b612c49d804200001e94ed61ea16962, 0x2844b26e5c5aa15c000f717e9012f847066a5a0b05f0e504e3497852eb0cc02d1436224945b06d40cc000f72c62fd201995d30202792006600001eac02a1a00c021d881c41c4570126a0030078d1b78066e501c0cde567e, 0x24097d454810bea30f89ba08f31c4e0a5071a1402b370c33bca899d2b22d585b12716b572606a000538ce06a9a6704308000063dc5fa403205de7785d00000c7b96314a2fd2025f52d05a4a05f826174bc31f586520a7564, 0x1ee900a29b90ae665461f10bacdcb1c08240a2a29838d0a0143506131098a77d062a2014000031ee58f5601501c0a76b00919c2fd200180d00876207100d15c54e7c065c1df7e9100fbb40bbf128ba51fc83337215cccc08, 0xc02467032dda06010c5702a1a362071e0efbf488177e3a51fc829dac0e0199b979a0177200500000f560150d0024070ce053b580c021d882a73e00700c0cb76c570e3c1df7e9102efc74a3f90666e852a5f08f31c5f89c, 0x1200001806d5801c0a86801206010c57d881c4070ce1539f019707ddafbf488177e3a500287b04cbf81705e1960fd071131686e424c16464c2822a1b54714c29ac973258c5c90a33b612c488200a00001eac01c2a73e007, 0xf21a674d681d06f7814800008ec41080000da0fe60180000149e01700001b4380e00001b3f00900001403006000011da00600000f560158d001802e89cfe024526d5062efb8380500000c02e7fd5801c0aede07c244d4703, 0x74b14308000088602e80000a0180ac1ff8236c6e8dc09a20c2b8001460102684d0000b41784d09a000bb17218c1343806d0d3ab1d8ba8a4813400017006018b16d502b097e0f8e0530b0ac3e61ffa5bdfc0117db1818800, 0x17e9001081583f541050703b337cc72eb154478d29890e36fc450000084143880087ca943800000a05c398150300736f021f821a65427f606bacb6ae20d41b400046c861a800046c101a40000518018485aff9be36030800, 0xdbc0875c6ef44f07c18e7e080328c24047bbdf7686c60fbe642b8bf08e3dd2fa401301742118642131c3086daa0828ec88a9bebac4608d9280c40000f5ec234000082a42300001700a97c23cc70e60736f7c130c1082e8f7, 0x60180bed502a060d407303955fe016284bf07c702983424c4ffbb1c5b7810eb8dde89e16158e09b9fdfbcb17db184500000601802817daa05612fc1f1c0a6161580306a03981caaefdf679570ddf00b141a12627fdd8e2, 0x2fb5612fc1f1d0680a818dde89c14c2c2b06a03981caaefdf679570639f0c267e0dc588453e0d2cfa3683bad8fe676f021d7107c5f8471ee97d200980ba108c34c7118bacec86d1801857f9970c20008d88d92823000005, 0xdbc08418edd0620000180502e01b6a87302a0600e6de043ae0d455784bf07c70298585620f86e7ee588abecf0639f0c267e114f834b3e8da0eeb6386104cbf86d8dd1b81343c0860da3cc3a8310000b69206d00000c03005, 0x11ba585f404f7fa53823dd05200000ec8d8ef1c4680000c00dfa401cfda507fbeb0fbbfbbebf81140000bf5a0c22fc21186118bac369b3928184000a356c1b400017eb4bf86d8dc10c0ac3686100005c02ed502a1cc0c01c, 0x5c7b8bf4800a76b46811ab89758870cc234000bf0d4234b308d0008deee88d000007aa08a00005c03003eb5b7418c2502a1cfc741a0300a4d401cdde24e166deaae89c4f9580dcfdfdd962f8055c71061dcdd076808a, 0x97c44980002e00c02edd136fdc450293cbb9a2bed68d1d68188bf08e3dd2fa4030c2326388d2b8930b72c011e1b4ec89052d5f03908d00088cc089000005d2f84798e2fcabf5a5d61981a32117609d88d0cd7616c3608f, 0x59c2680000f610264000a378e2540000500c0982f20d41c3743c49261424d8adcd0f00000b80300a01b801a88af0b04509b053b5b6e83107dc10f2891cf9bedfb95711a0982f20d41c3743c059924c2849b1530973448800, 0x13e001ec0f72c62fd2009551466574af58105389012aad22640000602e00c02edd1140c4488a4cf80c814820e0e1e07b963e005145fa40cfdb9b6b75a12af64c308d119b9c3509921a26a4a1998105389012aad21a8000a3, 0xe002445267cdcc0c8107077ee55c35184d28165e5eeddb62343500002e00c028311222933e03205208383ee6115b5b6e87817e3dd2fa40130174356ed132a5a0b49482618cbc4a013e65c3500000c0154610892836031ca0, 0x8002a76f0a4cf9b9810184ddba51e58a900005c03003dbb0004dbf72ae1a8b1029eb40c4150183502343eee7144080c26fed28291e5ee615200001e7cefa28800005e07c08f289100005c030038af0b0b109b053b5b6e831, 0x17e9012f86a1140a76b6dd06226054e7ef986a03e8a206423455ee6132a5a0b49482618cbc4a013e65c46800149d045580000c05c1486a1539fbe61a80fa28810031065bb76d88d11a0000b806007b744dbf72ae58814831, 0xdbc0700c0000060c76e8290d42344c68c9cc247bc1a80520000b832041c1c4c00002e1b9f7958d8b0b04680002e01401806053b5b6e8318ae26c4542c0d4244d407def0289fb88d2ae1643c1840d40000b80300a0182e8f7, 0xfc1704908a14cb185e82c098432523402180002e10c21779886000029ce09b00000c188989cda33bc0913502440000d2acf283506a00028c020f60d40000281705208418f3b149c0c1f1a807c0000282904205439818, 0x5c179068cb07e8398a0dd0561645a02809305a4923261424d9187bba41150daa38a66e5eb09b7f214c3d5c2cfc58c552f87c0e3c85086c46806909a00fc27e430a91576243f0000105a45580000828c740a90000b69409f, 0x524579784e1a926785680014606c0d8000622e06b2d11123dcb184707897c1489596068075055bd62ac0009e29a2a400003d29dac4f80000c0140b803d8b0b0ac157052ea8068210620fb3e032041bb76f702dac254132fe, 0x65b7b8110d52db58239802c63586221b67a38568889078ea806820dda2545581b15a2bed50a65d411ad618f1560002364008c001119a415e0000b8050061745fa5f8a6a2a4a0639403625681408f31c1e6d6bd6de863a4e, 0x5a22242398098e51448c681567b922a4336510856aac8fa08866d023901d2720a900028c3a0740008def08ad00000c0300502e2e03f15717e97e29a8a92818e500d8d8b0b0ac0a00ba3dd2017836a880548290420c41f67c, 0x1bb581889517114cc00d65a23114517811286d4b0e167a2a4ae21eb542a40000600a00c0b83ecf80837e87e052174abec58585605fa5f8a6a2a4a0639406d46c0a01703dd201784402a65690e0420c4196dee044376b0d6, 0x16c68c42667524de85d8001ee2fd2025f12a5710f0ab16017c39413cce5e0ee8b616e0012f8952e217c395aa16c0014b43c332696d98b0000b01263857041b05580000a00c0b83ecf80837e87e1ee58c5fa404be11c14baa, 0x79c08148210639f0196de28a2fd2025f12a2ed4b171332ba60414e2402f0770af0ab6ccdf13e3b06283a1a9218898968bb000a59450b0878211bd6521780002383c1ee2fd2025f12a17c394138d2a28bc21392856886889, 0xa3dcb1c0829c0a410831cf80cb6f70212ae15c10555f1980df13d0e99a67d9dd27c762d60c100000c02a5f08f31c1f70205208418e7c065b78a28bf1222357db0b4d2ab0ea03d17a2f8000088a82f40000300a3dcb1847, 0x32cba85f0c152d2503906308d280ec89036b5fad655b950798e799a1520000180502e3dcb18bf481b14148210620fb3e032041bb76b46812aa28ccae9810538905691083042306618422d31c429d630400237bb030800003, 0x82d2014528c5d2538904811766a669d6e0980d18930021c9a6b4b5b5de118608004467c05d80000a00c0b89111a0fb3e020dfa1f92f84798fc08148210620cb6f1451ee2fd206c5858560abbaa01bbb76b4681522dc5d8a6, 0x154118000f717e90177991ad26a48612318a0000b1f51840000180600a05f62c2c85a27c4888d07d9f0106fd0fc3dcb1a5f08f31cac157141c08148210620cb6f1450ba2fd203aa01bbb76b46812ba58199b979af8054e7e, 0xc05c01805d8b0b21689f1222341f67c041bf43f0f72c611c1e70205208418832dbc5145fa402aeea806eeddad1a04a8c17ad011fc8a93739fa0b4807c0a2946199554ba4a71203f4308c50c5ad87f87c14608c6becf060, 0xe8000d18845255c2198a900097c2fc69586b4454b4816c1f800017006014148210620fb3e032041bb44888ddfbb583f0bf08e3dd2fa4008cf604ca9682c17e09c692f0a5d619805a286c448a96902d82300044675454800, 0x8d25e14bca0586361231805a253871a1b1125225610e0fc2a45b21e0e89f83aa695587501e8bd0e80012f84798e6b0c599a0ea0007b96317e9020b25f52d04cbc2c329d25086d708664c48ba922192bc2aa6a27c1d03acfa, 0x98e1747b8bf4818f81a1af37d8e40e95e5b34700e8004be11e638f717e901793113741d400017006018028f72c60fb810290420c73e032dbc5142e89c17e9012f847754034106ed1222377eed68d0a5a0b4940bf04c3190d, 0xba3dc5fa40052ea8068210620fb3e032041bb76b09570a19c2aaf8c9994cdf15e5b214a8e0520003dcb1c0829c11c1e0bf48097c0e97502629ab55491796cc700fa3dc199c2834b935f4f081d00088ce30340000152f847, 0xdac0c45fa400e866604120514ba44a94ead297e4085f0520841f67c06408376899554a5023cc7e05b78a2baa01a24446efd8d0088d630b0ea0746a0521608785498848b7580e80088498e758a900005c018054be11e6383c, 0xcf80c8106ed1323dc5fa4033211e63f02dbc5142ebaa01a24446efd03a1480fa833133ee752880aa36054aff3a89d8600cd03a00001805e040a410831cf80cb6f14517e9a5561d48842b50f11eb661480000300a05c7b963, 0x514665748999030202f94e240074d18841795a4cb01d00000c028174be1183a28a90217c18ed60520841f67c06408376899e05b78a28f717e901d500d03a3b4cb0b003a0000b80300a97c230745152042f831dac0a41083e, 0x1535b0ad939d0c1d4002233ac1d00000600b250718631b12802a80000a019e705d21c07d04b910a40004f12c03e0000b80300a3dcb18470780fb810290420c73e032dbc5145fa404be119d500d041bb44888ddfbb584a874, 0xbe53ad98754422997534a70a19c5f21bc6a42c56a8f04f4780e800074b205680002e00c0283112bb101482107d9f019020ddaf607b96308e0f3816de28a2fd2025fdac2e16197e2f04c03a408902480fd296160ba5108be, 0x14e98d008520000040113f0a40000b80300c014230297540341083107d9f019020dda24446efddbdc084a8bf08e3dd2fa40138174a2cc72c6075e73d8d89a5a1615885a27dfce7e0a41554528c332aa94a4539021d0c5408, 0x1222377e8520ea5a9c79a50ac5502900000a0a4108551528050f288bfc6943a8003a89d8668550000140303f05c124228532c60990730a8a632d192a35fc86d1aaffdbc2d06e9b10765b4688df0892d42938f1bc2a14ae23, 0x716695bd06cb29710c41265802104d2e4bb629c000170060140302903a3750709308c0450685e924c701330a8a7740095c15f02a8188950420fb3e032041bb5d502b628f384303f05c124228532c6bf90df02dbc2d06580d]
private def c_0_12 : List Nat := [0x6f41b2ca288b884981189a5c976c0880002e0140180641c24d8520d0bd2481f82e09209b6b1b12da37f1d6390f4f834a5cb0f6c00dd0b600000c028290420c73e032dbdc084a8a74024ad40875ba86c46889aa9429c00623, 0x520841883ecf80c8106ed1222377eedee05b5a340957540342301d04cbf81705e41a32c1fa0e628374158111681260b492464c2849b1c08a86d51c53ba014de70122c621ae090a5f01481805014e2d82a8752d44adc59a5, 0xa658c8502641cc2a298cb464a8f816de168074233861dbac828000006017119a5b2961018046000058e0030000bf81f82e09286c65a325664af5901d0000fc1704908a14cb185e82c099ec0854a46800900002e00c03005, 0x6141150daa38a614cb190a0241401a046566807590a90ea9d8c42600760b44950c12e25b5182d0000b69882d000e18578549e86801a201b280d000017006014188950520841f67c06408376b140560482f41607e0b824845, 0x4ec668180842b96748f1a53137182800000a0841d92b2e056cff8aa060633430460004acb70a90760000b8050060460f8290420c41f67c0640837689111bbf76f702dac254132fe05c1786583f41cc50158b42261260b232, 0x605c1483107d9f01906a02307c168a508c2fc4882112a9a93285845db1362d5b0906d8f31f1940a3031c940ea000028170ba1a8108302b82a53190e36899675cabd8a248e920995814800005043b78a28f717e900ad9d4, 0xa0460f82d14a0fb810290420c73e032dbc51435020dda24446efd08c140290753340f63e951d0c438cb085bfd5fcd283d000020588850000152f84798e1747b8bf4800a41099a8fa6b34310e9560f6cea693120f400005, 0xde6782906c50e352fc846000678e45e71a9980b38a6c181480000300a2441683d0521a9c2867090be008c1f14a0fb810210639f0196de28a234f08da15a1b0668132c198028000ab612037848000b5ccd47d08c0000b803, 0x60141486a0420c41f67c0640837681183e0b4238f714a0f0b183d1dc2bd7c0462dc5c0c668688456c088000060140b82907abe0168470780841883ecf80c8106ed15e1a9c281183e297816de28a24423058d8a19c24050, 0x420601f67c06408376b1405604b816de169653119a507a0000b80300a0a41083112bb581f67c06408376811d0aeab7185105ac50158120220005f8471ee97d2009952d0582fc138d25e14bac3300b450d8890fc0b400017, 0x15157aa1d5d2845983c5cd0aa08c000170060141f82e092114299635fc86c14818022229d500d0420c41f67c06408376c574022ac1e84608c0011195f08c0000b80300a17a0b03f05c124228532c642865a325460c44a829, 0x69a4e4d801d00005c0280300c0b81f84908a0a4108310300fb3e032041bb41331412a0ac231a00a817a0b0532c642865a32546049070936148d57fa0d925c0b6f0b40222286e9005fc246340300477504d2e452469619d84, 0x1960fd073140562d02c849464c2809045436a8e2981d70cf3559e96c46fe73f07871fbf40e80002e00c0284607e0b8248450620ac0c31404c0a40888a7540341083ecf80c8106ed8ae254d00540460f40e83b2b662045e86, 0x1ee58c2383c0520600888a7540341083107d9f019020ddb15c770af70ae08558238851f42719a951484378300006204586c0460000b80300a018148210620601f67c06408376ede02315e1608a2c5c0848ed612a0997f02e, 0x7d9f019020ddaf600e8f72c62fd206dee04a28bc2f7928b0c8694e03ea4ab843303e0000b80300a0a4108310300fb3e032041bb5ec01d1ee58c5fa404bfb7b810b88a65380fa8a5ef25086a92ae10cc1e80002e00c0281d, 0x2b88785b8b082d2014528c5547e80f80002e00c028290420c40c03ecf80c8106ed7b1c0b6f01d28a3dc5fa404be044453aa01b15c1e81f90217cb8874160884cb0a92b662045e86272d34d801f00005c0180505208418818, 0x1a0ec0e820dda58a2b83d15298e469234ca1f0cd55b57c1bc1e80000601414818022229d500d8aeb012606c07a0000180502e0c40c6d60520841f67c0640837681d06007c16847079c0b6f1451ee2fd20011114ea806c57, 0x4ec0f5175219507512988b31056c106ed2c51de371b036c4e43ce8608c0000f81802315d4a8350460f40000500607c180310300fb3e03202315c148214c6a541a83d03e0000b80300a0a4108310300fb3e032060044453aa, 0x1480600c0000223380c000006014188290420601f011cf915c450327540340e83003e56cea27631022c1ea2e4a72a2908460463e0d59b036cd36396860220000b80300a06008c57052229d500d0620fb3e0320600741081f, 0x1a0000282107a000029e50700004f830019c12163dd85a58818800007a501800002e4cc148000220180b80500607f8079035509762868d88f8743e7e351c10061e5d339f1f880c0000441c25903a07c0000100440c0e800, 0x4a6e08d595bd0d1c82404a0a0ba824000004004280500000bc28050000066df050000035171b6a421200001700db5b6a868d89a5a163f90b21180001100afb40e03e038000020a3e720f80001700a00fe080deb41a9d508a, 0x6a94dc11ab858560ad8dbbfeba8284720944c49f53e0940000280300c05c0882641cc2a2983f05c1242289341a17a4941f1bbc0032e81d07c7d823eb1ae58adfe8273216b7a04a000034459881f06c287b4d2ea7513b035, 0x60180888b3103e0d850f69a7513b0354a6e08d595b0900a8250bf08e3dd201860797fe909b68e414780681d0641df653e31c4516197e2f04c2040b309000006c7269a4c49f53e0a20000682a1166207c1b069a5d4ea276, 0x9586d813814a4214affe22bd41550f088100150000040aa15400173664154000050060440ba5f08f31c2ebe4cf82902550f2eb1dcc42761b0652560140a5856f561254e4f55db030a8000af14cb84148000a3e581280000d, 0x149c11f215709422cc40f836143cbac773561742d8545fe356564b71549d4a65fa0a80000181702201406a5f08f31e161580901cf6a832cf9cec527047c855c2d85d5aa128459881f06c287c777046ac1aa763a83602a4ee, 0xa81404a0a6cde15400016324150000050060440b806094229f6f21d0e1200000302e01408c2c2b012039868dabb581967ce76290257047c855c2a059058104208000080b01600000605c0880585856024073daa0cb3e73b, 0x92410411c2c2b06206e8502aec8c4ddd20a00000688b31010411c773604e4ff1d44eca5529b858dd0b0ac15b0abc01c592d0b01405316dcde1400001101a208e7d3e0b00000281100c0346e82641cc2a2989305835df0dd0, 0x4eca5529b858dc56cd412d0aa4ccc35ff9506d8ec1cfa7c15400011006034208237170b0240501166223b9b0d5e4e4ea27652a94dc2c6e2b6338a28a4c019bf3e1c830c0c8db68639e1540000500c0990730a8a624d0685e, 0x2200cc42763a856e1608b2b010411a958ef1b9c2a533604e7578480a0157803e42ae4542c1b636f2a2ffe2230c8780522eb0239c191b1cf88b452016000058051a70140000b80d8581202808b31010411c77361abc9c9d4, 0x4ec94c0b01fe01e40d5425d8a1a3623e1041b541967e7e3a6403eeddada51fc833372f37724572b6b5f4322e3792a0b803ab101040003a55e0e80001701a0580ff00f206aa12ec531056e374720d864c7d05136008c0000d, 0x1740b40000600605c0880d02c07f8079035509762868d88f876a8a4cf80801967e7e3a6403eeddada51fc833372f3772457130980a28643109d8ea253082d34d80fa22a5203622670ae2c1be6f06e0000300302e044069d4, 0xd86c23b823000018018170220340b01fe01e40d54250d1b136a8a4cf8080196c57c39f9f8e9900fbb76b6947f20ccdcbcd8ae0b47eee414a261303f43109d8ea15b06ea567586c1f46c0bad0f91a6db430ad0746f0925a3, 0x2a02085a5940460000b806022014ad9d44ec0580ff00f206aa12868d8bb11f0e8701808c1320e168c240211e2cd6040b0000080b4020004624d81680002e00c0b01fe01e40d5425d8bb562b9881499f04c2600460b4358e0, 0x7fcffc03eed02444d073090bd0581f82e09211429963214099854531968c951afe436fc74a07b372e65648b915439ac483b0f208e160480580138012f23d6100380002e0442f41607e0b8248450a658c850cb464a8e2bec5, 0x4dda2e902700e0000b803039b545267c0080100001102e00c028067db9f907309126c290685e924098346d56280ac233f100fa520fe830f6fe46e80437449bb45d204e0100000602e0580681100a00c346d5056c51f6e7e, 0xf4084158206281a0ac04a04c8398545307e0b82484512632c2f67e058119fcb9900ea68932c0050ac8abafd7e9937760aa024f37719a0342205100070000140b806daa0ad8a06800803216158094375070936148342f492, 0xbd0581f82e092114299632140990730a8a632d192a35fc86c346d5dacc50100980561641907bdbdbf8dc8211b601c6bbe05781183c6ec02588c1a00700005c0681100601403004cf9b54196de055a076b00c8581643d9b9, 0x2c617a0b0261429bc78821000014018060080321604a1bba53b591a85a5881000000a00c0681600c01c0a8040e7b786e0db09ba04d4557094375070936148342f49204d734798220240000181700a03408e7c0080321604a, 0x336ec0c800072cd81580000a03401806cf8048038150081cf6f0dc1b6134103f90190b0ac04a1ba83849b0a41a17a49026ba43c4138230000140680300d9f00900702a01039ede1b836c268207f21286e83f05c12422853, 0x1bbc104181200000c0680500c05c08816008032161580943741f82e092115072fe04d9f0038150e637340ede1b61347cefe024081fce960426e5f0023026678930285641118191f0ac2b0158191649940380005e0640c800, 0x190b0ac04a1ba0fc1704908a14cb1a0e126c282f4161960987ff1f7c8588abbe1d2cf9b4a6cf0b29ac4e895dad742430540ff3dc0900000a0440300700803216158094080093e405855df0be6d2c0480000500c01c0204a, 0x4c900140000083dc130000332501180002e065758210000640688c040000020bf0320000beb8026000020420240000680430c01c0001100a05c0204a00e04816700e086a0f29330ae0100000502200c0b80602467003804, 0xaa01c30603900001816e49082000068ed07e0000692b076000020140280000355f074000131350720001314e06e0001316304c0000205f0680000240805e00016c8105c0000225f05a000143050580001419905600002019, 0xe006a00c02907a03b82038062025fcc04372f741cbb70c20eb75bfc0760000bed007400007700031c101c0123500a40383d01804dec820042348d98235140ac1602e05e0d01b8390755c40a03b07e105c4379b377ec2e19b, 0x92a294602b0582ec1784d06e1400a0410a2e2c0c00005a01b2805100001ab3850000034021a909a00023af10920002302d98e11c0000408e1180000d23611400017d72110000190841080006d3672502100000da581f800, 0x76000030380080a0088190720e4002232020e40000400a1741c00000804447031000045f202c00005c08f210520038000e350060067040520c61603807a01c0903b7ca5601f9b97ba0e5db84207411010bcd0e211772023, 0x1922881905a00007e160292c4560163dd0b20c02c80076ef941d05900007e16048062a282a8230c72802a0560ae160000060705502b80002243c2b0000505e02a80000a3602a00003f0b0240315fe0e41d853000010028d5, 0xce0002c02e068a58158390be0513286707200001e250ce0002c02e068a581582f06ea641886507219c2b0390000e00180426419c0003800c5e8328000076802f8000089782f0000082942e80000da0c2e0001480600487d, 0x30000089060b40000283e07c00006f8e0b20000becf09c0000bed50720000c01f858120298540b00b81a2960562902c85a350170d705d0bc0c82f83909cb05438670d01a8120240000581c4b60d40000b5440d00002395e, 0xbca583685fad81c00002863a17c0003c0087e82f00008c0f01e00004c4802e00004c5182d0000085682c800022f841f000022fb4120000120600fc2c2b00a41679e2ae0901c84e1cf0940e05907d0682d1a807e1f5fc8a2, 0x8585601615707c0fdf304e0600a4b10702fc8c9618740ea1181a0784361c0002239421e0000460080b4c0046000098620750000b4b88740000607f8240190b0ac02c2ae0f81fbe609c254180292c4164178378b61682e055, 0x2ae0f81fbe609c254180292c40c43d0120840840f045046a281587b0be0bc1b85aad82b82e0e922c1103e07d962078000281081f40000dce01f0000045541ec0000f03c0780001100841c3d00002fb583c8000303fc1200c, 0x5e0d01b85a0635b00a0102321c02587a71059a1e01d000035c107a0000582584b00001816e4e0e00000356506200001e810520000c01e03c00001e7c03c0000c0240e01e43981edbc0600000707a0607f8240190b0ac02c, 0x3c0301201c013b11f88590000743c8592fc8c9618740ea1181a0784360740001d0f30044a85905e0de2d85a0b81542f2960da17eb60590000780c4010642540a8120381080e829dbc0f4038610421c4228235140ac2f82e, 0xb208d4504f05c3a4081190681682587571659a1e033000035c28750000b72b05a0000102784f0000a1790590000784a81d2c46e42cc2c85a27c19c040b40fc1f3f101207400017d94168000958080cc198000080cc19800, 0x2a0480e0420580a4226de07a01c30821dc61c42284f09208d4528c0561ec5d82f09a0dc2856e0282b874851bf61d42480008e9fc27800007a642200003c0600e8300642541987902a0480e042053b781e8070c208422045, 0xc2000021450b2000088040c815800003d0a14400018e001402882c0b255c1f0530a81582d050000010018389d41680000300a2282c80002e0478f8510000116e8500000a14a04f0000780c0333746e41f81d0642543c83a, 0x8afc44320610ba0000205d0ba0004f1490ba0000b8195a41100001805e0de2b81f019c44220510481582c8610ba1903a8540f0bfc3c83b0ca07c000110083d03c8000062d43c00000a2a83a8000060101c4ef0c80000209c, 0x4203c0780005a0640200f01e0011b80f01e00007c2e01e0001c00609813000006080100000476221e40004704e09c0004751c184000180920ac1785c06e0fc199b95182ed451ba03a256b71750880b02ef000a2bfc26854, 0x1001b04080f0000356008100005aac0800000364687f00005ae007e0000102d85b000044020620c4000021b60fa0001c4e10f8000239940f40000c03f07c1001582f06ea2817034098d34988650adb782583d00e478b36ec, 0x1760740fc2c09003cab84d0980ed7f87a0fa4335780f0000780c01d0560fc199b95182ed4502e06807e160483740c824bbfe0e1743c86104e03c0a03b5fe1503d0640f81f43105b0ce530f0eaf0b41f88611e52b3ac3f931, 0xe080d8000030c01800001803e0bc1b8640ba188cd9fe0b40289f078218050988650ba0000880a01400001da40ba0000213d06c0000202704e0005182704e000b983604e000199ba0ba1841382b05e0dd4502e0680fcdca8c, 0x81c80f80003c0c824bbfe0e0ccdd1b907e0744aa8a5180ac3d84f05c2ec1783406e1702801f01e04813c686420d8ab84809b34c078000082802400006807e1604806c0f82e8750a8bfc298c0436da0300357119682cb38, 0x1c15021f0008803c0026a0a24f83d0442ce14cb6db2088000068a60a600006c720a200029db008610c0001804618e5029682c09c2a82c0906d4288530a80b00003800c88029800008b442800005b1a41b00005b04c13800, 0xae1ac2d8530ac1640600e0000354c0590000e27005300011c2905200000f2685100000eb2050000098a38260000a18f8440000a048036000124199ba07e25407a9682c08c1a01f04e18c1b055940b0c2808905855c1f058, 0x3b210c00003abc0cc0002860e0b0000110084501500001a0a813000022fa40780003a2541f8333726e82480f1a41b41b29682c08c1603403e09c319570aa1125003e5861600703704dc002a0500860523729a27c1e828852, 0x1cfe40482480803c1d3bfdfdb781302900e0f4062c35181d0230370550581181f04e114160211a410819c6802810c22049716e20280510a407c000040de1480000da421440000d950140000170d21240000349c11000047, 0x861100280000c0e061844000010a00430000780c01d060039fc80903e0a8bf00f2ae168320620840000203c0780003bd01078000142ef066000141910580000284a00a000089870540000203c26009c0001e0300c80e830, 0x1d011fc80901e0e82e0370540c8126de04c0a4ab83e01825438805ad80cc9c92d0e00683ae6d084014000041f40cc0001e03e5f8178370640741800e808fe40480f074eff83824dbc0f4029b90580cf7603c0841517f83b, 0x781901d06003a023f93740241200f019b781d03d00eeff8381f2fc1541382f0bca583680504204a340660342041303300a0000208f06600006a4c04c0000b80403221c0d0000300780f85504e5f81785e52c1b40e830, 0x2d40a4000084840200001616409c000130480801000004c014098130000901e8260000680eede0480000f81d03555c0f8000386a00f80001c1cc0e80002a0601481c0000380a8150000680600c0000380e01a0000141c80e, 0x420001000b00e09810812000090038070000380900b0000300e01d0340380f8201f00d5c402725e478b31260ec0201480b064394198160100000b54b02c000239ac06600006a880640000200b016000c100bc5002c0000d, 0x6a5881283500011c128250000e27703500005f648170000ccac034000032160330000854602f0000ac1a02e00008c1702b0000a41b82900009c1782900008415827000048690240000854502300008411821000048071b3, 0x3409c0c0230480f804bfe7e3bf8320620b40281404101400014189050000040230480fc3802a06a0001781804e0781083506e17c180647f21880485a0540a8000332c46e616c0413e0dc000050680bc1095702e1206105f, 0x2ae0a0010000680140f01c0180a42402809a1301400002201bc60280000540281f0680cc0f02604e04c1daff028028ab817090fdcdac01003bb0011b97a4008000030080e27880200000800f850020000ac1f02a0000f01d, 0x140a0ab83e0c41683293e0184c40853b018000089220180001c4ac0140000601d0340701382e0300800f80a2724b42592f23c598018324ea0583500d0060002382201a00001d9e006000069230140001a80200400005002, 0x1767c4b11b902e1ba1680113fbb1e9001000090038260400701702702407c0280202800c0600a0540941f962051004abec607c0342e8404ea038342ac0040000c99501c00023ae401a0001182404e0601480501c07001831, 0xd584060000040541d80a0000097f8020000080a854004000024f60080000901b00e0000402304800c0083f0e00dc160010000083a803000020118290480080083f06e0b0380140060c4010000260980f03303e0d00282f, 0xe0240380000c00c1f007000010ab80600000c0080a050010000080460900182103c0041380700a07c0903f0e00dc2f8307f30100480f0740d802025d8c0340300300008c12003052028060069d60180000605b92c03000, 0x56da0010000040210d8020000840404f0100001087b010000010c0004000031b900c0000201206c010000060080e80200000c04c043d200c0000200509c0200000804c01b7600600001c018067e80180000703cff804000, 0x80080180b00a00417027b5a00400007006079f880300001801003]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9 ++ c_0_10 ++ c_0_11 ++ c_0_12
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 946323 1755936 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 4941 107 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1755936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
