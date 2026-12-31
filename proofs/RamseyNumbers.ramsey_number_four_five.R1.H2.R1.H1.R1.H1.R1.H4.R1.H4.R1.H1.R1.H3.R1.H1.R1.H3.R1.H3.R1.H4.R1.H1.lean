import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 746529) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1218480) = true := by decide
private def ptags_0 : List Nat := [0x7904b0003d04b0006b04b0003b04b, 0x516710005947100007624b0006e24b, 0x526710005647100052471000518710, 0x5ec710005e6710005a671000566710, 0x49c810005988100051681000496810, 0x56481000524810005a28100059c810, 0x5e6810005a68100056681000526810, 0x5e29100059e910005ec81000568810, 0x566910005269100056491000524910, 0x496a10005ec910005e6910005a6910, 0x524b10005e6a1000566a1000564a10, 0x5a6b1000566b1000526b1000564b10, 0x51ac10004dac100049ac10005e6b10, 0x5e6c10005a6c1000526c1000524c10, 0x566d1000526d1000564d1000524d10, 0x526e1000524e10005e6d10005a6d10, 0x5ed110005e6e10005a6e1000566e10, 0x494618005ed3100056931000569210, 0x5a26180049c6180045a61800498618, 0x5266180056461800524618005e2618, 0x568618005e6618005a661800566618, 0x49c8180049a818005d881800498818, 0x524818005e2818005a28180059c818, 0x5a6818005668180052681800564818, 0x558918005d4918005ec818005e6818, 0x5e2918005a29180059c918005d8918, 0x566918005269180056491800524918, 0x5d6a18005ec918005e6918005a6918, 0x524b18005e2b18005eca1800564a18, 0x524c18005e2c18005ecb1800564b18, 0x566d1800564d1800524d1800564c18, 0x564e1800524e180059ee180055ee18, 0x5650180052501800564f1800566e18, 0x5ed3180056931800569218005ed118, 0x5a25200045c5200045852000554520, 0x5265200056452000524520005e2520, 0x568520005e6520005a652000566520, 0x45c7200045a7200045872000516720, 0x56472000524720005e2720005a2720, 0x568720005e67200056672000526720, 0x5d6920005569200045692000554920, 0x5e2920005a29200055a9200045a920, 0x566920005269200056492000524920, 0x5a2b2000568920005e6920005a6920, 0x5e2c20005a2c2000568b20005e2b20, 0x5a2e20005e2d20005a2d2000568c20, 0x5ed120005a302000568e20005e2e20, 0x456628004946280056932000569220, 0x4dc6280045a6280045862800496628, 0x524628005e2628005a26280049e628, 0x5a6628005666280052662800564628, 0x4968280049482800568628005e6628, 0x5e2828005a28280049a82800498828, 0x566828005268280056482800524828, 0x5ec82800568828005e6828005a6828, 0x5a2b28005e6a2800566a2800564a28, 0x526b2800564b2800524b28005e2b28, 0x5a2c28005e6b28005a6b2800566b28, 0x566c2800526c2800564c28005e2c28, 0x5e2d28005a2d280049ed28005a6c28, 0x5a6d2800566d2800564d2800524d28, 0x524e28005e2e28005a2e280049ee28, 0x5a6e2800566e2800526e2800564e28, 0x56502800525028005a302800564f28, 0x56932800569228005ed12800527028, 0x45c7300045a73000516730005ed328, 0x56473000524730005e2730005a2730, 0x5e6730005a67300056673000526730, 0x5a2b30005e6a3000564a3000568730, 0x526b3000564b3000524b30005e2b30, 0x5a2c30004dac30005e6b3000566b30, 0x5e6c3000526c3000524c30005e2c30, 0x564d3000524d30005e2d30005a2d30, 0x5a2e30005a6d3000566d3000526d30, 0x566e3000526e3000524e30005e2e30, 0x5a3030005a2f30005e6e30005a6e30, 0x56933000569230005ed13000525030, 0x5a2c38005e2b38005a2b38005ed330, 0x5e2d38005a2d3800568c38005e2c38, 0x520e380059ee380051ee3800568d38, 0x5ed138005a303800568e38005a2e38, 0x564a4000496a400056933800569238, 0x59ac4000524b40005e2b40005eca40, 0x564d4000524d4000524c40005e2c40, 0x524f4000524e4000520e400059ee40, 0x56934000569240005ed14000525040, 0x5dea48005d6a4800556a48005ed340, 0x5e2b48005a2b48005e6a4800566a48, 0x45ac48005e6b4800566b4800526b48, 0x566c4800526c48005e2c48005a2c48, 0x5e2d48005a2d48005e6c48005a6c48, 0x5a2e48005e6d48005a6d4800566d48, 0x5a6e4800566e4800526e48005e2e48, 0x527048005a3048005a2f48005e6e48, 0x5ed3480056934800569248005ed148, 0x5e6b5000566b5000564b50005e2b50, 0x5e6f5000566f5000564f50005ecb50, 0x56935000569250005ed150005ecf50, 0x525058005e3058005a3058005ed350, 0x5a7058005670580052705800565058, 0x5ed158005ed05800569058005e7058, 0x5a2d60005ed3580056935800569258, 0x526d6000564d6000524d60005e2d60, 0x568d60005e6d60005a6d6000566d60, 0x525060005e3060005a3060005ecd60, 0x5a7060005670600052706000565060, 0x569260005ed16000569060005e7060, 0x5e2f68005a2f68005ed36000569360, 0x566f6800526f6800564f6800524f68, 0x5ed168005ecf6800568f68005a6f68, 0x5a2f70005ed3680056936800569268, 0x526f7000564f7000524f70005e2f70, 0x568f70005e6f70005a6f7000566f70, 0x525070005e3070005a3070005ecf70, 0x5a7070005670700052707000565070, 0x5ed170005ed07000569070005e7070, 0x5ed178005ed3700056937000569270, 0x5ed180005ed3780056937800569278, 0x8906201005ed3800056938000569280, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbd062010b5062010b4862010ac46201, 0x9188201089882010bd462010b546201, 0xb1882010a9882010a18820109988201, 0xb5082010bc882010b4882010b988201, 0x944a2010bd482010b5482010bd08201, 0xb48a2010ac4a2010a44a20109c4a201, 0xb54a2010bd0a2010b50a2010bc8a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbc8c2010b48c20109c8c2010ac4c201, 0xbd4c2010b54c2010bd0c2010b50c201, 0xb5083010bc883010b48830109ca2201, 0x91ca3010bd483010b5483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb50a3010bc8a3010b48a3010b9ca301, 0x944e3010bd4a3010b54a3010bd0a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd0e3010b50e3010bc8e3010b48e301, 0x920c40109ca23010bd4e3010b54e301, 0xba0c4010b20c4010a20c40109a0c401, 0xb50c4010bc8c4010b48c40109c8c401, 0x9c904010bd4c4010b54c4010bd0c401, 0xbd104010b5104010bc904010b490401, 0x924e50108a4e5010bd504010b550401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbc8e5010b48e50109c4e5010ba4e501, 0xbd4e5010b54e5010bd0e5010b50e501, 0x9c925010a45250109c5250109452501, 0xbd125010b5125010bc925010b492501, 0x8a5060109ca25010bd525010b552501, 0xb2506010aa506010a25060109a50601, 0xb49060109c9060109c506010ba50601, 0xbd506010b5506010bd106010bc90601, 0xac526010a45260109c5260109452601, 0xb5126010bc926010b49260109c92601, 0x9ca26010bd526010b5526010bd12601, 0xa25070109a507010925070108a50701, 0x9c507010ba507010b2507010aa50701, 0xb5107010bc907010b49070109c90701, 0x9c927010bd507010b5507010bd10701, 0xbd127010b5127010bc927010b492701, 0x945280109ca27010bd527010b552701, 0xb5128010ac528010a45280109c52801, 0xa3543110728a31109ca290109ca2801, 0xb314511062cc4110b51a3110bb9a311, 0xb3565110b316511073165110b394511, 0xbb985110bb965110b3965110a396511, 0xab166110a3546110ab146110bb9a511, 0xab986110ab966110a3966110ab56611, 0x9b144190bb9a6110ab9a6110bbd8611, 0x728e51909b564190b31641909b94419, 0xa4145190a3945190a3545190a314519, 0xab965190a3965190a3565190a316519, 0xab9a5190ab985190abd65190a3d6519, 0xb31662109b567190b3167190ac1a519, 0xbb986210bb966210b3966210b356621, 0x9b9482109b148210bc1a6210bb9a621, 0xbb967290bb567290b35672907312729, 0xbc1a7290bb9a7290bb987290bbd6729, 0xa3949290a3549290a31492907314929, 0xa3969290a3569290a31692907316929, 0x62928310ac1a9290a3d89290ab96929, 0xab548310a3548310ab14831062d2831, 0xabd88310ab988310ab968310ab56831, 0xb3549310b3149310ac1a8310ab9a831, 0xb3969310b3569310b3169310b394931, 0xbbd89310bb989310b5169310bb96931, 0x9bd68390b3168390bc1a9310bb9a931, 0x939a9390939893909c1a83909bd8839, 0x421020003a1020a3169410a314941, 0x621020005a102000521020004a102, 0x539020004b902000439020006a102, 0x651020006c102000641020005b902, 0x3a1820006d902000659020006d102, 0x5a182000521820004a18200042182, 0x431820003b1820006a18200062182, 0x631820005b182000531820004b182, 0x539820004b982000439820006b182, 0x6d18200065182000641820005b982, 0x53a020004ba0200043a0200065982, 0x652020006c202000642020005ba02, 0x43b020006da0200065a020006d202, 0x643020005bb0200053b020004bb02, 0x4c38200065b020006d30200065302, 0x6210a0005a10a0004a10a0004210a, 0x4a90a0004290a0003a90a0006a10a, 0x6a90a0006290a0005a90a0005290a, 0x4c10a0005b90a0004b90a0004390a, 0x6d10a0006510a0006c10a0006410a, 0x4218a0003a18a0006d90a0006590a, 0x6a18a0006218a0005a18a0004a18a, 0x4c18a0005b98a0004b98a0004398a, 0x6d18a0006518a0006c18a0006418a, 0x4ba0a00043a0a0006d98a0006598a, 0x6420a0004c20a0005ba0a00053a0a, 0x65a0a0006d20a0006520a0006c20a, 0x53a8a0004ba8a00043a8a0006da0a, 0x6c28a0006428a0004c28a0005ba8a, 0x6da8a00065a8a0006d28a0006528a, 0x6c2120004c2120004ba120004c38a, 0x4ba9200043a920006da1200065a12, 0x6c292000642920004c2920005ba92, 0x4c3920006da9200065a920006d292, 0x4c31a0006da1a0006c21a0004c21a, 0x6db1a00065b1a0006c31a0006431a, 0x4bb2a00043b2a0004c3a20004c39a, 0x6c32a0006432a0004c32a0005bb2a, 0x6db2a00065b2a0006d32a0006532a, 0xc000000040004c3b20004c3aa, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1dc000001d4000001cc000001b4, 0x5640000055400000334000001ec, 0x59c00000594000005740000056c, 0x5cc000005bc000005ac000005a4, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x7f4000007e4000007cc000007ac, 0x88c000008340000082c0000080c, 0x8ac000008a40000089c00000894, 0x8cc000008c4000008bc000008b4, 0x9140000090c000008ec000008dc, 0xacc00000ac400000ab400000994, 0xb1400000af400000aec00000adc, 0xbc400000bb400000b3400000b2c, 0xbec00000bdc00000bd400000bcc, 0xc2c00000c1c00000c1400000c04, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd6400000d5400000d4400000d3c, 0xd9400000d8c00000d8400000d7c, 0xde400000dd400000db400000da4, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xef400000e9400000e8400000e7c, 0xf1c00000f0c00000f0400000efc, 0xf6400000f4c00000f4400000f34, 0xf9c00000f8c00000f8400000f7c, 0xfbc00000fb400000fac00000fa4, 0xfec00000fdc00000fd400000fc4, 0x10240000101c0000100400000ff4, 0x105c00001054000010440000102c, 0x1114000011040000108400001074, 0x114c00001144000011240000111c, 0x11840000116c0000116400001154, 0x11bc000011ac0000119c00001194, 0x1214000011f4000011ec000011cc, 0x12340000122c000012240000121c, 0x12740000126c000012640000124c, 0x12b40000129c0000128c0000127c, 0x12ec000012e4000012d4000012c4, 0x133c000013340000132c00001324, 0x144400001434000013540000134c, 0x14640000145c000014540000144c, 0x1654000015440000147c0000146c, 0x16740000166c000016640000165c, 0x16a40000169c0000168c00001684, 0x19840000177c0000176c000016b4]
private def c_0_0 : List Nat := [0x8f51ec0047a8f0834f68518f4000f620c0a11e80039c73b1e40004508c8563c0002664d13c477000fac0b0160002304ca208ec000631094411d4003ba8e71d00039b3b91cc004718e1132390008530ce2244589512624471, 0x8fa001e51f3470994542854d4eea3e2784144d00c20d8f8001e510b2669413820d1ac0612a21528c0681227b8f8001352855069a485bba00080c64a554000852a800754eea0382004000054068040788100008e6e7905c79, 0x4d24323e800442f28f9a381791f0abc7d4d2784428884671f90601d41a7b427c7c000f289984e41a7b00ec7e000f28aba834d31f50610b266949068c81b695005a1540a11e3e8007940750690c4a836c64a5201485502847, 0x7aa7cd060a803aed137a5511af663e3d7134eadd63b375aec5d701d000f28f9a384ca2a23e2874d91f63f2854d44463e0007951f93c20a26805d0647e000f289990c4de831280171aa855290190460313dc7e0009b143a83, 0x13a235de3bf77c0740026a2ae9a54190c2b09951c3b34a87d86da521369005709d4f6274001582aea0c862541b63252900a42a8140627b04cecc0040848e955d880075f025d73ab758eb52a8004d455cac2954d29951c3ca, 0x8eeec60440a81703206c0e2222685e13426623510a5410a358671e14a0ef80520e42011ddf00004081cf304704e855d9c0f1a68892d86977c0013227e212ecc003bc77eef84e80003ae6cee01d00007532a38150f01d889a, 0xbaec8f53b476eed5db20e0009941001d2669a4abc772688e0543c07622694291113a235df254756358673ac4a0eb5d73b0764ed1493bf40e7982a1ed030838f20260d2a580e800014838f20460ba7b5df8000402a20a415, 0x17855d0701877c7a8f604e3c882942bb1134790000203c6efcf681842a7a8f201a09c3590821f04c5193d9e4000854f220508e138fc204414318f20000ba21d19bbf0000602321577c002399e3756eb1d6bae41a7b5d8bb0, 0x8e678dd5bac75aeb80ea3815079134bbe3d91e106bb176c269da3ba52a560f20008e678dd5bac75aeb8272333d414043bb73daed5db2704dc82c123be0011cdd8bb0764ed8003b476aed9da8004ca08239a383c62340e8a8, 0x4749d8553c70011cdce39d82905604409796835cf3cc8f0275e6a0c404f09e73c379ef19e83d17a47906420a7a6efc0020078e790002650411cc0ea3815078dd5bac75aeb8f226a2ae5614abb476c83106c782b000132820, 0x3081d41bba01636d2a28300085423a054283223c2077960010b3a678e0011c2650411cc5e1581510220489a03aefde009d11a884429e18290560540b8190360726978e855080474d2000f081881e850fb82776634d10109, 0x7ce560002650408e2398a88290205e01d2b0e7204c15814e744d40b819036073bf78027446b9f442e8442ba43c2e9534bc78ea8f85ea3c79703d418aa04e9d80e8004ca08239a38151020ac40903aefde009d11a2690a478, 0x4a43386aa5044495413a594ba1a91100040a82405a550002f44e23c4a04446aa52138001e51f34711f046a6c8fa91e3ba0c02e80105215192119019f30009b143a854d4445238008111cd23a797c50252abea7c8fa5f2be8, 0x4782bd0927404e9a8002693d805d0a9ea08e13d0826900017043a334d20023aa373c208239b9c82ae7469b9f742e91d2bc71388691123c4d23552922428a5182e0874588880025504e815090174d20012ca7415295400111, 0x48ef004e88d442214443ab4667add605c75a7b1d747802e065db1ed76813d48a1004c074002384ca082398bc3c2075360a8828268f9a878fa91de009d11b1d5113ab758eb5d73b6768a4d349ed4351e13509c2668e84e000, 0x8f0110f920b08e110000513e479c2204703c32cf6a018f6074f9a380201100039b738e75cf132214f89d8be37caf991106714e8811b8d34700013f24c1a68880005318e884f98004709941047315007536158134270f9c7d, 0x83d082114244d87b43505d5269e400022030a4d3600003c558ac9f81182652606d14ea45350002147cc4e0004ca2202989c3f21845e26946e1b8541565221840008d134935348003c47a446a650011d42924700005a3ba0c, 0x4d40023a9e146e078aca654c21b9349f918e42926a790011ccf1bab758eb5d73af48e1844e01d4f31d8fc23703c91c004733c6eadd63ad75cebd23861760ec9353b346e1b453c1476aed14b29182e0720c215832ede0dc1c, 0x7fd00200c024d87b43505d5269e4002478e678dd5bac75aeb9d7a79110995350c621293036a612b2070faa8311a26910a6a000221d8a1b17ca0d2185e5060004385f506915d88003d6220292193ea2f9418001109951ba6a, 0x75aeb9d790a4429fc372611111d8f093246e06d0abb0764ed13ca8300091e399e3756eb1d6bae75eec1d926a1182663b24c1101b453a654c2ed00e27942a9a8003f58e678dd5bac75aeb9d7bb0764ed5fc29676efe5fdbfc, 0x4ba180562615060011a9f50369a8004733c6eadd63ad75cebd23a6a03a4c86390a4fe884370884c31d8f0a370367d5418a876291c003b110e17d0c24617cec4001ed4351e05f1ec488179d880048e78d3501d18f1cdd5bac, 0x4caedd4180018e8840823876e0000b2478e6ef1de90a13a885193c0782f0de29e4506788f90a88f09fd011591b840d130674baec50082401a9ed4180019a24d353b10008840b47308e07900a7f19a414541794d486c48a26, 0x402ef40d89a4c29fc573c70009a80b4732b2079309e24ca7a4f80931b91e100a5f406094119034b6ee8000168e611123a8303a558ac81e7ea789329f27ec2a1de47877a7c10909a2688c9309110d6a302200002d1cd23a83, 0x4be805de9030364290f00a0188b940a7b0ba1b131a2e0000750a01e7740000b47308821c28a6a774075e384741691ddbbbc402ef44e90a7808853f9051265e50c89044896c300ab4c21100001d4d405a399e24ca7a5d8bbc, 0x402ef44890a4d488466845000114fba373f0058439f34d42f90c0604c21b4362763e600022bba8e683523a2e406994f9a380207cc0004541a91c43bba45c884f4a25214040881044709391700008a8363988777431c66bbc, 0x187c92486c04a9d91700046e7e02223e02c11d0a84545c21d41a0b4181402280008e05a399e63d877e3c8be4d47cddbb9e45c00239bbc402ef4668ca442830851f30008dcfc0168e6114fbbba41a91cf99f23ce11ddbbbc, 0x888f82281d774558ac81e8f0fd4f12653e0848f18507ec9a9308a81589dc2200046e7e0220168e6114f12653d2ec50081b45c21d2728378e998ab045000058438505067c90647849c002399e24caef1de89a4027c118478, 0x7ec1153da8101c794ef0935060011024c0cea040001d2b2370228168e6559fa9e37ec2a00f22e1267792713419684901c7808a001dd2770489380021d3ca03812a4c45c00135261126874f280e04a9302280046e7e00b473, 0x2c7ad0a9e55071cdd88cd20a7890581e76eef1de89d214f013fbc12f2f0de29e479640c482034ba8f0110c84e4f2c0021540496e3c0214069c9e38c93eef2c001de3ca245e380002d1cc0e9562b2079fa9e24ca7a4f18dc, 0x1cf3481a0301a92d298241b89593f8a808800239bbc77a2690100c4a29286e0234fe958543cd0008dcfc04450605a399e53d6779e5a213d20411c3bc77a42905bcc4051e101a0d196f2c000ca1208f1e60000887791b9f8, 0x8e6ec4469023f28812622e0c41bd30a7f220ec4001e34be21481a204063700681d49609130a562201a13fbb10008dcfc0163ca77905bcc4051e106a03196a0c002373f005a39844506f2c239e24ca7a5de3b177a8752f89a, 0x79a5ed45a7421a9980028d4ec439e680001c095e601b52a11c0b26a4cc2b826a333da7fc2e8ac13c9f53300001a09146bcc0009510480d7960010e8168e64411c2617568b9d60d375a999d710a75e8e00021d01c06c23816, 0x8c4f680d7a20000e95608e7e40701b02d1cc5429104a2b9353cd79c5ede80007628740701b08e8e126bcb2068b930a584cca44bcbcd79c5e9e78005169d086bce0008886986f4409980021d45c99869a2e00003812a66, 0x18881250234c2958343cf134440fca560009493f8dc79e0010e81b08e05a39bb179eef12fbbd20680de580d13492cfc824220985d880043a038238168e6f3c0e9f92ac189f33e57a09a5f11587c68cde88863d88bc063cf, 0x4980951c00003611c0b21d01cec52b3cf470f49172667a6a44811794988b8002074a4031e980049a9fc6e062440f480004702d1cc0e9f97a055846a697cc81df11587cb1e0063e33da8791988679e002399e377880842bbd, 0x5060011b9f802c835d8bcb000094122767620011704702d1cc0723803a7e5e80627a48804d09f20aef5353bc79e410652094251e13300001c06c23a384ac4413526113e095e62093fe2451c0007a6f2c8225600033482a61, 0x3bcfd85424d13427d403cf000110fc23745c99822bcc00006d3d84702d1cc0e9f92aca004d3cc11a114228003f2059268ae4d4f323c20977432de600040e848653cc0008dcfc016088e794181b4cc9ec12bcb8ee8313a023, 0x49c4d109274046f4c0001d03c7e40b4731b823500bd37751e109202194f4c00051196899e98008e6ef5fd3bc7a00011b9f802d1ce3c8445061340ebcc79e078f29de3f224d4180046e7e00b47303a558ac81e7ea7e5e61eb, 0x7c44cd1d210790f25f1a0220680d2e82449c0001180a518f8c0023c4e82adf10008e6a012688d1268054000013427d402800008dc221f803a078fc8168e6559fabf6150fb1f6bf77f2f404d3d249a565418857a60393d825, 0x506f4c0004c0b419d322830011d63b24e5000011b9f802c11141a4e0a61353520b03698412bcb7c51dd2700046e7e00b47303a558ac81e7d8fd4fcbed7ec2a1fbbf97a09a44e89a782935e18dc78a791e9a6a4c2a0012a4e, 0x40632df4000784f01e1000794f5639bbc77af0df3be7000f51f3bc07ce001ddbd47aaf05f3800776275ea000794f51e50008e8265f30008e8ef5f28008e82f1f20007a6ef1f18007a678df08008e8ea9ddbca7c2fae03a80, 0x3c71cdde3bd288a04828682f27a53f0d90b4fb4492352209ec131f38f0835018cb3e6001011f33e6001271e119811d05bed0009692e0217d4001ddbe908c831010c87d2001dda0d406325f48007d11e106202194fa00020d, 0x1262a11ac097da001f420b4f0fa500473778ef4f1c78406411f5105502511f69797f5024070254f6fa80024d4fe36a048007771ccf186714e785fd0004b296c10bed0011e1019047d082d3c3e940078df50683e6885f5000, 0xce29cf0bea000fa105a787d280239bbc77a78df520c4051dd06c7c8fa1a0f9a213e6001f420b4f0fa52d20041880a3b90441a9781147d00041082a81288265f6c7c2f29652e8228f80013fc090b68d4f109008e7f23e000, 0xf4d01bea000f4df43e80011d1ea3e7000f4de13c20011ccf1bbc7cef59debc37a8f09e0be84f082cf981d2ac16df50da4c28d63e09304c7e5e10008f89de3ba0c4ea08e3e0002f60913aa0d2671f0002213d251023a7e, 0x904001e99e43c8001e9a0b902001f1be57cef85273e67c8fa23f3c050320082bb3902074fc81e8fc001f1be57c242826a219020023a0a79000023f47f8fafa865a138fc001e9a028fe000820ca7d48463ec7e000f4e3c47d, 0x9a9fcf1026493215f54862069c907c7f042031254850011f92fbea4263264300003403543c85000074fc81c908001e9a01906001f1be57c2939f33c28fd209e2281900249d9a351b31f8003e37caf9de048178c9e0f23e9, 0x492a2c5586b3bf224002724ec08a450008fd20d2fbe37caf85273e67d484c81c7f0429293a00c91044524a8d1581b0f04890007950e80c910000f11f909b21c003e37caf85273e7781201d9c7e90697df226a46a5664210a, 0xf4deac8c000f4d0548b0011fa42a78913214003d3913224002014befa6448008fd20d2fbe37caf9df0a4e7c8f024048590e11e44c868fb1fd088c890a0013947e906f8df2be149cf9907c898fb2281121151a03488a1d, 0x49cf8df2be77baf02404857ccf35e717a79a00242c7e906f8df2be149cf9a44c8b7c0f5e403db4e4925e6bce2f4f74003d37b6f6c003db8ee8353b0247b600106274046f6c003e1918f59ebbdb7bef75ef3d7000f4deebdd, 0x7c2939f247e4bf20deec8708ef364347d8fe844643cd0011fa41be149cf91eec8708ef8df2be778120242a0f4e4f353a134427229e68008fcf3524c837c2939f23dd90e11df1be57cef02404850465e908a76268f34003e1, 0x21d1f80000f13478a3e0007768050ea498f89e1ef8478fc08e3c27541a4d1ef8004187c02847e000eee39bbc77afe93227e0a4264f0bdf0011d1e1bc300122d36bdd7bc00203c7804283537c777ba001e13e8904f11e7000, 0x9129e1ef135788075e185b2ac43d008007771cdde3bd7a897d00bc17d29e1ef9791509913f1f921e0992490f000eed00a5f7d29e239bbc77af7d39c7c8fd208bd00c518f7c0047e7768310110d190a313997a90400147277, 0x2b0fa4003e37caf86463ce402eedeb4898eeefdefbc403af0c2d95621e804003d37bef7c0020d8e69e10513591429d2704446e7e1ea47a45cf7c001e33d71ed23bd4000f4ddfbbf000f4d063bb000f8df2bcd7c3231e73d6, 0x123dcda83920edc0801d0ce559ce0004fce6dce39d73c19c53a2046e318338003c27a0464900001342d81d91e000638d403b238003d390d234003ab759218004747e12140047475b208004747e31f00047475d1ec003d3, 0x1928fe4a80092524c49a4d9280023a0a89260023a09a924001e9a15922001e9bd490a001db9097cc939f90007cae75f1bb7000fa5ce39d000ebdf947b8f920a42c8d738e70003d3738e70004737dcfb24748f4ca885ce39c, 0x11d1f6bed000f35f0be37caf9d00bc07e4a04664943ea24a4a80090afc940c9176e9389904c18c074f0c83784414663c53ea7924a4953f25e40f3b39280024a904120fa92f23d04432139c950011fd2e47d042fa939891, 0xd0fdd26bf9134f41cd800214268079f9134001109e901f25c0047d3c28582388e42521cef8c8926151082734ee08a4b0007c2fc9e684c440eddf3bc0265254663ed90f21023a353c2249f6800924fb5f6800926fb526bed, 0x7c6f95f3bc07c2fc9e684c45afb52fc83264faa3ec7f7a087c0680b28a875249ee45e1ac12a8b7ee0000ebf245aa064b3e490121dd98471b87b9cd80b04892de80007a6e6dcd8007372113db9b000e6e4b84d03a16dfabf6, 0x3c07dcff88719324a49c884209cd460217ee0024b3e37caf9de6be17e4130993c045a8bc054914007748189b930860ee80003afc916a817c920243bb308e370f739b01408d25498000f4d002000011fc821034bf25800201, 0x77621e5022b0168a00049f8ef280003d341b27c003d33d92780047d0152711508793a001e99ed938001e99ea936001e9c7a934001e9a47932001f0be379a805f6be526413241a5f7cef01fbc963ba40e3ec9842c78447847, 0x4c21802f01a4f890d22a7d15e1ac004740c01800001b0c1240300000481ad31a4a4f836c358008e92865100013223053a4c9420023a40793a001348a880e00203a0c3d91dddf27041a8293682241400119c999368a24ec9e, 0x8ee9c0002284672664d2789372164f3bb41421e5047793b28835a1c19128c23ca494a2225306b00088d13a1743623e5300040d1fc814a50011d2484a40011d251ca30009950388811a8590d1fd17b28c0008721602d0f86b, 0x7a728e518009471e1069ed3fe13d19a1610e2f50c4a3000830f61fd09c8cd0b08717a86a518008e89964d8007a69c1380004671ce4808842e9c1380003da7f8438bd4329c0002704de9bc003d34e09c00026e0465ed06270, 0x91c896518008e8231d080073c9c2473a373e0023a280500001cf39f7429c00022873cedc6390a09a885378008e91e51400090a8ce4cc9a4501ae3eca04df276512700d600035c7d4672664d27890a9c023c9b94622138000, 0x4a221ca29464592a8003f70d68a1cf3b74e0e8e47a80098111f221773f299d0a234de074ab3f220623e52a5147e21c2a0c947a9a04dca84592a4004a728c945420d595000129a861ad29c0039d947294002284e0a01d1885, 0xfde54bf70001ad1426f73c9c00ebb77e4e8d4039f91e55826223088f91d0ca642f2a529caa956239342191ab2a043a84458516548001902391ecab000fdc35a2873cfc9dba800989c1d1c8f088e8654a5373ef92534a5, 0x9352b4003a273c8a254a78939280433bb4552aa5600090b2680621d954001053de7bc001e9ca995200254c7841a7b427ca9000830f604e952001f0bce74097e44ba674eea5d43a20008a24639e740f59f1ba27cae91d2ba0, 0xf4e0a4b20011f5cf22893d2a5052334392884380b4572c4003d395f2c0004af8f0819088c895e001042131932bc001f94768fc238bd3f92b8003a273c8a25647d95b27915886958001f2bb77c6e79144859520353c229, 0x81105205415816ef8003cd3f0e86582049484cd09c7d40d2c5dbbe694493e5900b21694c823be90b0542d26b50836c6d800266ede514b2969279df3be000f4ddf3be000edc42c1596723a5a00092e8850ea492881b5114b3, 0x17a2a50da750d43392f4b50012a127c0e42281a0a818426820674b10009ad430ce0168220a80004205c0527c81c001e9c2081a0023a41c816001e9c0e74a001d1ba474ae900047481b02800474831020003d377cef800473, 0x44e979422190d451443a2c1aa00242a4e7c87893249110ce9a121e03cef1c8206d4932c65b02796c0025b22394e51928a841ab2d80041181d2d44d9463be8f529a8610c1a40c1e04b82a86727796c00128a840b855cefa6b, 0x47e9d499cb90001a65bcb80001702726296e0010ba2396c2a8bd23f4ea4cc550004bc9dc64cb6001215273e43c49925b22342f29881cab10e821341e504f2a06a8d500129c6aa254b894434945459298438d50004106a88e, 0x94c21cf28aa4d12a253a2c28a2a8003d31542a8004730882f05517c04f2e658a7b95e93d11c0e74d2e1032113be35c858a94f82a80042450488d0bcab40c944054b90002aa08c249720280ba84154001d342497077c5e8a9, 0x448894828d500121647a28922edc262830b4939324b2780ef9f23e682cf9e061e28109c2473a1815065d222174b06c8540f8170420ec0d844355288aa8230911640e04e8185500044a97034a2c001215273e43c499248a23, 0x450215cf27076ee8e470aa44626c6a80090b23d1449176e354262830b4939323c077cf91f33e7818864f14a54e1239d0c0a748885d2ba621503c470bd82093e0941313703a5a827423054f005d13600242bb750120df5104, 0xda2b4ef06d000f36521f87c8e86582041b68463ea1341035511b9e45127254a334392684408701485d0f2192089553406d1b600130a58032085312680011f46aba176ef9a5124f964029289049692724c84f46688c00485, 0x888dcfc22e4da001e69f81b683e4521c900925f4c9722095526a680011d111a55000264464764981bd118000daf34be0253f036e4020f7d285dcf26d450f750521c00031c8524d42e001e6c85450939cf3a176efc94024c, 0x22091de5bcc796000fc04746e05a39a4e3c6eadd63ad75c11123a6875e8b88524d15cf2e3c2093fe245e580040e7f4483cb000134639e34d0001e5c77220001e6a6808eec64da490a60388826d4cc935d0a7e4401bc29800, 0x8faf34298c773c039efa2841414c003cd1b611e4db9e4512a519c9a11103a07ba17d28824000e4c8f6d3d86001c0023a47681e0011b9f87969aa0700049c8dcfc01608806de5a7b4c299923c7a796001272373f005812be2, 0x3f0f523d22e82c000ff1f826a8ed1e8bd82a0023ea0a111275ef8008fb215f0ca97768293c4779452b89a853110001e6c7d0a63343021177611dd8bb721485e4da564aa9ed1b81b0a6001e68cd19481c239f840ce8430000, 0x83a795058cd416000221f846e06d172664f6f8812c1d0001111b9f802c335353e24d11dd1f276158f88003a273c8a254bde95905a0b000744e79144a94f1215efc9d9452820ac1608e4d4fcc16000f4e0b41600093822237, 0x8b0604003d37e8e88003a273c8a1ef22a8fb2b64f22b10c8a8003a273c8a254a78934f7914c85939280433bb4540311500082ce89cf228952f793c49a90af7e4eca293f2820a8cb08e7e504935416f78002373f005822268, 0x116dad9818c6000c3b238b600219c22848000c3b08844000c3b02310000c3c5b8c86219c18700061e319870011919c41d00074ce841582c0022abdf30cc9e0a8008aa619fa0008aa625ef8006a6c54c0bde0011562b181, 0x3786f9cc9b33acc68c9391959298003de71671a5600032a659b1ca8000654c0b5932cf7e0ebf4384db8c11b1634728c9331716e60ec4a600061d8d31a0006162a985001229a5981948000c3b0c914000bf19562918cdcc7a, 0x70266ce038b34ae48d8b1a8c664a5a000702621c037837d2c4001cc95f2c0003de394c68dcb8b6ba63cd3cad680e54e04af000d019d1c295a0020b37a310605a1ca46926165338194c000ca996302d64cdb1494cd460aca8, 0x624c665a4af95e001893193992d0003df83b1ea534166f5090c43f43032c1989a29692e4c2b143732ea5acb0000d0db79b272e718d12ff974001efc1d3032d0c2b6f304e5e5a9b1682e54c94b9000c6a3199296a000c44b1, 0x7bc741b2997656d6e5d00030ed425cb41362e38cbb64696dbce81bc6d4e66339b362460195b0d8ca6ad8432b000ce5a819a972000c0b438486acc43de82cf7e0ec7a6f52c1b7caf602675c5cb5362d05ca99295e000c0bdf, 0x9792f65f4bb372e2ce5b19338c1cd5b783932fdc9992362dc657800634e4dca9b197e000c44bd3352f8001876272f4001d23a32ee54463978001893013392ec0018895e748e8ca868318e5d1c4362e5dc998d95e001b1b8e, 0x7046f263000678c10c0cc50010cd84cc4001090d61ad70930c0018b346cf66100030ecca608002fc659bacc0000f7e0e98195f1e9b7cc095e002604b5716e5cd94c00006e4d8b8b6e2e54c94c00012bcc0b437bd059fa3df, 0x99932c004335fedf5c19bd99800261b4232cdf619aff60ed01ef9c099264a6539831671cec3546386e2658003866c0c2316994001efcc83b0e599b184992000c3b3666c000c3b359900021d43b87931c004c36fb0cd7fcc5, 0x2fd092199969972f65f4406b0db8ce1b3674c1e654c96e0690c5b9488200219aff8492f65f35888067220b07884f7e21ccd34910000187658cd4e34cd00130da119698d32e5433a3a26b9bd4cc996002634c33a532cd737a, 0x986df663c3e875311a117e866c1cbfb3a68132a201c06e532e673717bc6be20000380709b8cce000cea21cc98812b665b6f880000cb9946eb32c004436ce74e64800884d98c0c4300061d9644200130dbecc787d0ea62342, 0x650d86324678cad8400187674d45b199c3a2c0a69000986df61d4c6988d08bf4418806b9c1ccc360751bd33d31733ce91d19753462080033d341a897f9a200180b1233d340004335ff0925ec4397d2e4e338a72e72667800, 0x8490ea20b7532c5fe201ae707330d81d46f4cf66a1d297b33cce1916331000032b9a318e6a0009a534ce8b5071d2e5a09b1656d95b81d037ad91cc9818b06ce2bb12308cac00187604d865dbdf65874196b6730134c00187, 0x3a66f5ef34435f32db7c4000130e19aff6f4cf4e94cb886dbcde44000130e62433869091beb422fd31a2043886f0d9ba9962fec1cd7383998751bd4d43a52f62199c6332d0e5b978720021c439870002634c3988d08bf37d, 0x5ff09263399306c1cd74c5384dbcca441992d9667cd4001304d31c873533c0043a882dbcd79bc7bd31800181328629aa31c371104004c39890cd7fb3e68e5f9ba97f60f100d74c53a66f1a19976a8dc0d833e0010cd7fc40, 0x6765fe6c44000135a6bcd800060cc136e9ae00232466671354bfcd600119dbacd500074e21bde98b0cd839ae33d1018cb99394734eb1c372d100004338690da1bc38986bfe634d4732de8e0cd40010ce1a43686f0e261cc4, 0x729368004bd97c671ac4d90005fe6c4d4000cfa61cc487260a19c3432aceda39c13a50d9cccbe86f0fe1c43e98f100004c39890e4c1433868cfa1b437871100bf33b382749cccbe98f0fe1f33e00130e624d43a710ce9440, 0x67c000e09d2733318e9bde8846bcc0b6f9b600261cc4866bfe1233b9a865983b6e9b336ccd31a3946918cb319b46d1bd38733f3680042486730e6233b9a8c1e6cb6e5fed41ac4cf3386d18d1a49b4de9c399f9b6000e19c7, 0x98c00261cc48490cdccc4068f35183cbb634698d239288000219aff8690921b43787131a1d1d037a71e204c57bcdc0d24d066c6022000098c6f4e3b9488000261cc487260a19aff868cfa204da382db8cb34786d36e1bc38, 0x9ba609cccde330c71a99a8344740e9b92982e3a6f9c89bc000c3b289be0018838d37a669c04de00061c014dd001319ef9808b6c90dc4dc00061d9232400061d86b0d00118cdacda6df32e6d80098cd70dc4da00061e22320, 0x62ae38e84e10006b4d73df684d399d9809b865d8799c30737a14c448c9382329d18da74a33c6870b1b234c6a9bc000e89d28dae3a368008c93827000030ec4d8142986711232c678d11a63519a8d73800019c35cc14d6b0f, 0x69cd1cc198032f0d61b3059bb0dce8182870d4dcc9b8874c74e3b0f0006b4d73df9bc5fd87b03300cf670ce233d38d87800988662224c66426e5c6ce30006b581c5b64ac54ce1b93a074dc2cdf3a3388004449c0660e89d2, 0x88060d83cbb624c6a5e9b434ccc66d996676738e8ce47bce2ce3440000d8dc74e498ad34e81976cb390001ae9bd389a74e400067a68351301388001ae61ac14e83de33d341a8b0f9bc000d69ae7bec3e19c345ff310bfb42, 0x3293640018c724698c73409b600261cc42fc60d894d036935daf4d9001310bf34d68e6526b80067d30e624393050cd7fc24880ce9b1b516dd35e6c9d199e670da4db676c68c94ac9a06e262b873a1100004c39890cd7fc24, 0x62516cda1816bacf8004d97bd0ce1a4c3989100bf34786d0de1c439304bfe124c78746f21f1c687ee4ccd1a46350f80043386930e624402fcd1e1b437870ced9f439305090dc4d973331cd7c3e87e66a5f31a38936db8cda, 0x67f0da1bc3898e609bec390010ce1a4c686ad19ab19c6f600219b0687b30e62434684d1cc14356f70da1bc388750ee1e35500130e624338690919f4c686a669a3b552fccf8004c39890921c98267d100bf4d987ce64c1cbb, 0x32d0c0df36c86200217c308630c0004298790b21f44060d0f8004c387f31220000986d1d9f17e68b0fc0033e8490ce6331e3350f80042a8570f000192981305cb4c267d0e61d80098731219c34848c1a1eb5532c655bdb75, 0x9ccdc9a099a69339e60b9631739c001da354c65bd19c356c1e738007bf074c0bde87d396730008530f21f98285b0ba6ccdb8c7301b6b73379394001b1372d48bf37586465a1836c9b6001b14319b200214cdf2fcdd61935f, 0xde1c19bf9d60025cb4937e6adc1cea000fd1efb72682db25d98b396cc63100032c6561dcd29d274a2f4618760025e9888c1184d04628c2000c3c5c9d20026f9d13a4e3a74000302d765a9b17bf075ef4167e91e98a43b, 0x147b80048709811cf894d0008a0d5c964dee793828073e075f93a30b4eeca514d26e4e57b94a0009351086891eeeddfc7777600035a289d8e79db86b0006ad1426f73c9c1cf81d7e4a01d18850b4528a6a2126e4e57bcec, 0x79b20c489f5198fa0293f244014800132098664d583b3dcf917bbbb3c2efe768479dcabc4084a532128001f23e211e7700008010a21ced0006503b873564efc00474168eec00474162bdc003f20988b4a6c8710e11d179ee, 0x502f349904c7d440ca504a103260f084790e850f7493192415082739100852504a0006adf24925eeeed1088577e7b8003e17c6f95f3bc07e4a064a4833bc248408007d4f85f93cd0988b4254910a4028f022f10e128003c7, 0x907200492260940012627e272898000d91988d49c8007cef35f0a1f3cefc8261327808980e87320a37241a7e01afe9248250e60011386849a4dc9c8730e6000d58850ee1cd610730001adf1be57cef01e0bc378a791f0bf2, 0x23a4556222d0011d13490f0011d04685b00060435be17c6f35f284a918f59e74894f122df01357ae075e205b2acf0c8784a00060435be37caf9de6be17e93a20b3f2250130993c0782a05e1bc53c812a3ec968fe1cde8494, 0x304658bf192730e45ba98b7ae0022a9863126e0ddb1f788000d719e9a0d4587aaf311090cb1d1330d4a6338d372b080034c61a6015780043091031299000f924905b21e88516bcc18c4263aa4c0de8b4003bb5eef90d5932, 0x75aeb9d790a49ab09ebcc535a0d88fbe097b3826f99c976741a8bdf65a6008995e67abacb52c200061d96b2d0007449503f558f80002c298a622454a43a2f7cc0c1582cf120eb12686d51c39b530a6f0ce9ba732ced81b1a, 0x6746225ece09bf10a699d01ec65996c5d676d08c04e91006fcc1b549dedf8dc31e3353c00018710c1c46eab79de000fc23702c939ea01b08891d3327b04af2d351344ec8cdd89ed0d49c823bcc4168b8652078e678dd5bac, 0x6a53a4c00806953be79cd3000ce1efb066146ae798007be7449503f9e45fccb3149e331a6e1b86b93c8003df268d4a78cc69b86e1ae11805caae790003406e8dcc24914e34cc4f1000ce980cf03a2ced8197f9e000180bdf]
private def c_0_1 : List Nat := [0x8c91a5834f00008dcfc01649cf5123bcc8e678dd5bac75aeb9d790a416f2d3504445c3292901b4cc9ec129344ec8cdd89ed0d49c885a502f696c23a0940eb0980b3a7bf3c27918897b3826fc429a66b0d01d01ec65a2eb2d, 0x60cce1efb0a3573c18031b00519a791a2716cd0cc1c86210b1961d067a6026ac688550ac0100030f191833387bec28d5cf060000a33317660660e43156507419e9809ab1a21542b85b0ba17b916d660e7900062f1118b800, 0x341092452af3573c0003df8b64d1a94f43726221248a6b24a81f9ab060abd559189ea001a933b3413d0001d11f2201959889c137ccb45d358680e34e99833bcd50029e0000c3c64670f7d8330a004cc99a9a2004000c3c64, 0x915304d41c87351bc004298dd1be37000268744c44bd06c47e6932b32c460172a89ee00180b3a7bf16e784f63a23e44032b31065a2eb429d26fe77b3f64466a78000676c0cbfcf6000c05efb1c8b6ce9ef4f09ea5fccb314, 0x19481c9a4f7676c0e6b46e9f0d467ccbd8b60fcc0c1582cd647b37a35c480cfb497c0e1c190f354a0c8001343386e89283b3104a81faae9f20019dbde9ec659893278de740c0b7a6b66b8ce4a49f0001ef45b638670e3188, 0x8e82503cd39e00c8d69681d8620e8cfb6a2c4a7a9962c43956d03200011d03a099e06b4c403f3a2f78cecf9628d4a2dcd63030560b4f81ec1e67d3499f6000239ae06ea927d00010c1c46ecf79f0000c3ab59ee001ef209, 0x9a0661c295e889318dcad664237a7800030eb596b00010c2f85e8944808782e8a050f34c002373f0059273d448ef32399e3756eb1d6bae75e42905bcb4d4111170ca4a406d3327b04a4d13b2337627b435272216940bda5b, 0x948740a08f6973318dc13b1deb4e7a8006a0ce4bda4d35a5a0760793373d67848a948f7e5445d83b3a67c4f0000d8dc73de3a03d9b2cf532f291aeca89ea0021213835c4112e38e9e0f78e81415a53d4001ae61b0908219e, 0x6c6e380dcd304a5ed2d8869e1391ef1d01ecd94cbcba950cedaeb4d1746e476cde9f516e6e01529222566015000f7d8941d302d6e5435d8ba3cc3dce91121c67d88900061d5b4fb000d8dc74e432d3d4cf4d19c7390004c5, 0x7be2e9a836371c5ecf1a5b1a6a540ba928e6eadd63ad75cebc8524d9511767495d59931a6e1b86cac90949d02e244d76cde0004d0dc923072225660006a0d8c9a4ba8b66e4918391122e8001962300b954889000ce5a84be, 0x4a41a93910b4a023cfd817532a241938e6c6d400ab017be2ea6f4f59c931a6e1b86b80c80033a6ee66a121ab698c34c04e40008dcfc01649cf51e5a6a03611123a664f64d1d884779882d170ca40e0953b2333da1a939032, 0x1d0b4a6f00017516dad981174002631b82763bd9235c301342629d02823d9698ba0008dc2224e3f005923a337a806d3327b7969a89a3b13da21823bcc4168b8652073c60953b17b4b634d4aa3e4131cdd5bac75aeb9d790a, 0x3da1a929272216a25c70ba49af78e81411ed37a5dbdf5d86e4cd3256eede0bf95d23ec3cb535d5d665e2c1138af3c00038e7bcf7d8e1c662e7409a27670ae18dd1252d8c94bf95d6babb0cbc5822715d760008492909c1ab, 0x3706ecdbc4471adc8dc99a362c85bbb992fe6b4eb3429f8000cb8e66a8b40dc1bb26d111c69b9642d5cbfcf50008dcfc0168e6938f1bab758eb5d73af7a891de620b214f2d3504445c3280da664f60949a2762f696d19bb1, 0x9c266190b4e0013d0bf3036286827e8003706ecd0b8d55f391879a10013d4c033d6a86867e00060ac58d0cf5000f7dc70ba98b290e81411ed3d5a19bc9f86018b1b8377111c68043345fdbbb4d35a0100018700801000354, 0x19406d3327b04a4d13b17b4b68cdd89ed0d49493910b512e385d24d0093f0949d02e2684cb91a2c6bc002000342d38d71ab6ef39219c22358e16621ba2fed78d08007bee3a7e1d0654abd87cfd6ef390d638569c6e8bf4c4, 0x2c939ea01b08891d3327b04af2d351344ec8cdd89ed0d4f3105c733c6eadd63ad75cebc8522e1949493910b5125ed2d8ba9e0012684bb948010004f046e7e00b47349c78dd5bac75aeb9d7bd448ef310590a7969a82222e, 0x8e3290382e2312a1c7134602c485d3de3a05047b34e35c0dc76b3d5a465c9c35d867088ce91f5502e800312602684c0c5b9152eda700069ad74ce9a1000c49c74d03763d2629d02823d9c32d35984ee630ba000e38fc237, 0x226bb402000268b31c29ba24a0ec448890007e11b81649c78dea3cb4d51cdd5bac75aeb9d784448e8b9e620b21406d3327b268ec4650254ec5ed2da333da1a939252216a245d3df1a611d03a9502ea4926c5b598bb176000, 0x112001c72373f0059273d403611123a664f6095e5a6a2689d8bd9e345c3292d8d308ef3105a0752a05d492337627b435473756eb1d6bae75e42929272216a2526804951176748ba7be5757608998d370dc3546484a4e8171, 0x8002124a42706ac7419e7bc740a08f65a43d00038e08e329039349500b08b0ba3744941daa91740009a4c6112f7a2d9d02823da2abdf302619a735d35c0dc7699d5a4aa09c11f8442e80019e3763d09dcc53a05047b2d3, 0x3a24a81f9816b66545d1710004cc8b02c5562e8001f846e059273d403611123a664f6095e5a6a2689d919bb13da1a9e620b8e678dd5bac75aeb9d790a45c32929272216a24bda5b71c0119d3511743d0ce4c611316dad981, 0x32c2e9760007bc7447c8803113826f9ad976741efb0f65ac38c04ef6cec89662ec000010fc23702c939ea01b08891d3327b04af2d351344ec8cdd89ed0d49c823bcc4168b865207674d45611713393e4c41d15520025ec5b, 0x356abc004f63413d18a17f61e0015480446e7e00b24e7a891de64733c6eadd63ad75cebc8520b7969a82222e1949480da664f60949a276466ec4f686a4e442d2804741281d612ec9f2c49efcf635a6221248a2540fcd5aaf, 0x7969a89a276466ec4f686a4e411de620b45c32903aec602f7e721d19c137e784423a0cb4c03676a8b30dc1bb71ab30004e09bef7def31c3a071996cc1300d9cc618e7353c00030f310abc9503f32c2ea720007bf092452af, 0x361113327b762826399e3756eb1d6bae75e429170ca4a40953b2333da1a93910b4a023cfda0706401154acc97b318b89d12540fcdc2c25d8c91ae30130001000196174bb0002a90087e11b81649cf500d84448e9993d825, 0x648601809d33943f18caa507aaa400424948660b880083a4d27e988849290958403311118f9ba24a0ed5712a00136a7ec24948d30d583f000f7d57b0f98d3722d9b86b80c8002373f0059273d47969a89a23e08e91de620b, 0x40e4d01f99723458c9531a97b318e50ef6325c55497e1cac516d96d07e001b433b6a53d0d6b1a97aaa5a033a95b338e53738ba6d274b19306aa4004f497acecd6b689b8c042112b556aa55480098d2f58d04705cd6cdc0ef, 0x2561005d03f00011c65207036094bda5b1a6a540ba092689341941d07ef78e98421f918e7e9888492926f12b3563a0a0b4c61aa91bd11a2c604c08b298525f4088002fd3e155864022bf808800065074650252f696c23a09, 0x33136a629d3174b30ca3625b60016113b598000dc0ef584b08000fc282b4d61000680cea569c099cdce2e9b49d260d8ccb4394e545d00032a0fc1f80019494885a500d40954484740e044cb03f0220001f98897b3d01f800, 0x35b090b4047048824d74fa61a74cbaaec5fc3756a95d9c8f796a80033c6622231f9c8000c3c64670f7d8ab2a6586618b9a266acd0e42fe0006b6124c5628cb8cebdf302619a9b1f330bb00033b6a53d0d61ad97b31a31b84, 0x7c0001ef43307e4d27e92a60cf7c1a9ac23d109953e0254000c4424948d04201ab1d070186b409fc74c7e4fa9fc0017f17e606bb27f00049ad499dadb311092523410806ac741c0698d016a99d1f8f79b4171328d596d800, 0x6ace9b3d381338c09948530f1a7b6c85a6621731c85e689a780007f0cd7fb7b25474d664639faf818319a2540020eb227bef8000433268f78dc12a97ac91f017e606cb9763df60e4a80043383ac19ef835358479953e0, 0x9fc4aa7fcc53a74027e97e98d18e6d32f598ca61497d0220009a2768c9075efb0a003374d611e2ba44dbd2eb2cd40000187002004000e869ef797f1989fb31a7f8003564e0e98421f8b4a7d141680d3da780069f3826fb4f, 0x7be5780083f1bc4a8001875b00fc0000446e7e00b24e7a806c222474cc9ec12bcb4d44d13b17b3c68b86525b1a611de620b40ea551f3b14131cdd5bac75aeb9d790a4a48ccf686a4e442d2808f3f605d4928949a0441fadb, 0x49c7e00b247466f5023bcc41606d3327b7969a89a3b14128f8f6c733c6eadd63ad75cebc8508645c329038254ec5ed2d8d352a94835272216940479fb02ea6669862524935bc11d2ccb8175afb0ac6044b2b25b00027041d, 0x2689d8bd97345c11de620b7628247d8ca07e7b5198758e678dd5bac75aeb9d790a4a41a93910b4a038d44ce09bf314a08423108f8479fb4b634d4a85d40e5f85f8cf5b00d4d611e54cb88140d153c0a00000498a74c22237, 0x8ef310581b4cc9ede5a6a268ec5048fb04a9d8b9c733c6eadd63ad75cebc850ca4a48ccf686a4e442d280862f68f9268e30eab715d8a32b62001430062266814000008044e92373f0059273d403611123a664f6095e5a6a, 0x53334d4928905117e748dd0e33bc1f880142574adadc1823414f34269a704c09948790b216acc85cc70cbb6b85e718140003582d4d6b78560474b30565c2a780000402274a629d365ad9e5e98846e7e02201649cf5123a2e, 0x500011b9f8088059273d448e8b80da664f6f3105c733c6eadd63ad75cebc8524d7969a865047268ec5048254ec5ec020113a45cc7dcc53a6cb4953678c33826f9884668f8f688640e96c69a954a41a93910b4a023cfd817, 0x2bd3101f8dd05000076cfa1a00009c1ab1d0b4860800008044e918846e7e02201649cf5123a2e08ef310581b4cc9ede5a6a268ec5048fb04a9d8b997b1951ccf1bab758eb5d73af214936629d36cecb4950289ae6b0d6b84, 0x550a980000402274a704df3108dcfc04402c939ea24745c11de620b0369993dbcb4d44d1d8a091f60953b1738e678dd5bac75aeb9d790a194949199ed0d49c885a505125ed2da4d05110ce9842282cb46092a1a0e11839ac, 0x7e2005095d60e15a62bde8846ade237870c6682b0003a538183b2d9bf2f4c410a49a11c21141182b60d60b5340de15811d2cc1597dacb01251d4da9e14456dabb543321580034269a705a01971cca8d6c0002686b41b11f, 0x216940479fb02ea654924d022748b98fb311380141958ba0b08b4e954c158e992e98b10a2abdf303158953075e0374d583f8b456e2c81100074a704bd3103ecb990a9a6940350255125ed2da5208e81d26b2d25437438cef, 0x97acb4954b99de2001600098af797f19898d2e67a0803a43ee778280000111b84449c7e00b247466f500da664f6f2d351347627b44304779882d170ca40e78c12a762f696c69a9547c82639bab758eb5d73af21494835272, 0x1f8dea629ab16a0026b11e3583289a02c6f46ae628425584ac514be16a0027797e096d4051000194094bda5b08e8262ece905074c210fc058cee7a3693592f495b480ac4681400008e32903934552aac180560005ece9173, 0x2f678d170ca4b634c23bcc41681d4aa3e76282639bab758eb5d73af214949199ed0d49c885a5011e7ec0ba9249a0a0cb375680d201a9ac8c117a748b53a65d4971c398a6ada2115328581780280006b0650252f696c5a8fb, 0x1d030586b3d6f4504a394700051dbab6232c51c004672fa45594c669f01e5a419605caaca380098af797f1988dd31a2342c87912224c4b8980e4dc92355c0e4000110088dcfc01649cf500d84448e9993d8257969a89a276, 0x3f0059273d47969a89a23e08e91de620b0361113327b762826399e3756eb1d6bae75e429170ca4a40953b2333da1a93910b4a023cfda892f696d038283107489584007274c7e147914605a1cad32c460172ab050000851ab, 0x550a98001879a474981086100a78ce1ad6b1180cd33f37ed0a2f45c5361c46eab753c000c39d2604219a4340358706303428bd1714d8711baadd4f0008c91999c17f32b3554d80008010a214c57bcf7e7214700004402237, 0x5fab600018756b0cd842b500061c278860ba15468ae71d81e55aab500061c6104956a344001871a21555a8550003a83ccf8628674cdb585960022eb3b9d23a83ccf8550000651343a43ecc44bd35a0d88fcb953c6588c02e, 0x758eb5d73af21494885a5011e7ec088393a63f0680861a6a540ba999a6a482ea8949b22a2abdf3025260eb43692708c2aa832cdd5b72cb606de86e871304474b305556ab60a895a5d0bb86291518041968ad027e30000187, 0x40e9341c9d31f8340601ad06cced818c516a3000033b98a74dbd1205580da454a4302655a48c50007e11b81649cf502224745cf3105bcb4d43280da664f60949a2762f696c1400476211d03a333da1a93923e4131ccf1bab, 0x49a0a0a3aa61804b8958c41a06225ed0035b2e58184b9de0a0000280220111b9f802c939ea3cb4d44d11f04748ef310581b0889993dbb14131ccf1bab758eb5d73af2148b86525204a9d9199ed0d49c885a5011e7ecbda5b, 0x37248ca62e90280006512b1892f677cb9096300000110088dcfc01649cf500d84448e9993d8257969a89a2762f678d170ca4b634c23bcc41681d4aa3e76282639bab758eb5d73af214949199ed0d49c885a5011e7ec0ba92, 0x4b634d4aa0749a0a219c240287487daa660ee11ef9ac885310e982c0280021243326805183b847be0d4d611e6773126b0c0558100214420280021205d2686b41b11f677310cb4d6180ab02004297b315ef4b99f2051ac2e7, 0x6760b26b0c020c0001a91e5580b0004c3989090e90fb05910ce9828000044022373f0059273d47969a89a23e08e91de620b0361113327b762826399e3756eb1d6bae75e429170ca4a40953b2333da1a93910b4a023cfd97b, 0x65076373493563a060aa4282c40cc4636b20d0d012355c0d00033f08e82465207268cee6b0c03040e4e98fc6f46adc10c56932b4180e632ea8ca38001944d2124c39880a19d9069ace106003623eab08300098731212134, 0x886504e98c16ced24ca0e66ea0c00018730265d963673a639800030606c50d69a069131a319989b4d24cb83000011c652079da94885a504124d0a39ad6900ca0e8c007274c7e0341cc0c01800008e0c0cbaa3060000d6b48, 0x2f696c180353580b25ece06c310e5f4c928274c7e0c128e399a6b5916a569661ba6420b0004e398ac38e8141298568003df788c7c9d8ef5a6530003756b0650ce34395a51c001ac2687489582c05800023a090607487db61, 0x4a9d9199ed0d49c885a5011ea24bda5b40e934fd80402205276906058622523413a44acd58e8072d31a79d31f8abccb8c16f5074a0c6e620ca4b8cf88c6d643c9b167e0100024d08e32903a094a442d284ed20c1a812a89, 0x7bc6541691706a0c02112c5540b4001d23a20c25403500118e524bb0600012321a0c40b0001f849cf2c0b3d40280011b9f802c939ea3cb4d44d11f04748ef310581b0889993dbb14131ccf1bab758eb5d73af2148b865252, 0x46d24168392fc6558a4633720b4001817bef78bdb5d69c0e4dc8fc2c12f6319721c4b741c80069ad0d9e3693a6740e2b626e9056451ad358c05bb469692c2a3446565260cc137e072000c0bdf05ad75a71b93a52f416800, 0x58a2526bdf302fd20b41d05a6ad9e9152c00e45ab879d03d8a08c10280011e1b90744905ac638bb3a4890291c42d40018754e388001b924918d778b216ab145a8008e82945a8002d848977839000f7e0e98104a5ec65a5d, 0x3500e4003299d00b4001792644a0b82f30580024cc857c205136814000f79ce4a246f2742224e9328ce429f80369993d80404a9d011c9e10c5ec0a2354ec32d2e8d352a11c228c741281d1e0692149513910c490238fd818, 0x2fa0b26f82d9d0de81c8b5712c708318b2cc5b0c2b93304dcdcb9928c6dc4d8839000e50c1398354e04d89be8c6de0c919b6ba5b00031a97e615ca396362598004c173472883000344731cd0b500105593b1c3006899d39a, 0x40c08d5300049a9a4079f94d20001cc64660a64d10390010759a3df532001ef03982c740e9b1c8b6689cd1a8602ce8c8299064638cb4c16bb194dcaa38d71a6350390011a233aa30013a270a99000470d59657bccf582994, 0x80820ff09146a4ac9a118556460002063f8240652355c0001ca1ba362e1dcb1992d8de96c00091516e7eb496b26696880083ac619829954ef7e4545b334b400041d7bec19851a254e00134a7b54c4110425e048a980025c, 0x8c6649aeb3b6d26845d16c1c20c4cc8e92308f53aae11565ed6ca354ee590932e25b0000bc9323b04c0bbaf65c4000ba0232c28196c8fa5b20013aa3d3f32113da6101f1f8bd0af4e6a291f84f21832d0fae1000f4d70478, 0x9492ecbfb5d69a68174000072b40991f908e319ef1d838c62a6f82d9d0b45efc16968b61c53591e06641f17e67ad74d08e1174a8018ad80000e4c53435a2614ec394304e61ef3df96871a0ac162f24c8fc8479083196c31a, 0xe25c5ae86580018e181686615ef4167bee25cd4c134c768c44a47164197431269c6a4ceca86f47457e800728e60d92e80000e5683de5b0e6a609cc3b4ccd7433a34d228c0c156866f1c7b91304b60003de398640c7463, 0xc00203af514a59164898116b34610e95e6294003d33a4659ea1f908f210f62063f8b80430904eab84f6a352f61053baaa232d30004c12cd30997800638605a19857bd059efb895fb309961663b4c64d09928c7290ce2fd, 0x2e8b651aa772c84b4932f500a001e9c747bcd0e56bd490ceb5d73af18c4ca03c843f211c84a4c2f2a9a50a4746665a31ca43626a8cd372692018708312fd3f4cc8e953e0b4941706991e01d9ed410a804310418687852809, 0x97a418028007a71d1ef48675aeb9d790918c9301cbd448e8ce50c07265210fc8472f2a996c31c302d0defafd60270a5698582ce25681da632e480335d69a6e4d919b3552f631b7400a738708313323a48c23d4eab845597b, 0x7a71d2433ad75cebc848c64980e402c6488b196242a38931a62544c7e922a2d99a00a001e9c7490ceb5d73af212319260397a84ca03c843f211cbcaa67bd28523a335b0e258e3df303059a19855fac0597805716cb0dccc2, 0x8fc279298a53da8c82306240ca1881818408278003d410c1a8f625801840d288a500051806a51518820bd1034b02780000646a0254709e01a7f81c800158090ff0090000193b97b4eaa30868060004d08727551c5ec03000, 0x7b8fbcb200084300936146000f4e001260011d1fe1180011d1fc90e000f4dfa8c2000f4ddb01400126642be194405063132212015261f9908874bc84701e9344f48e52a03c003d313c2780024c3d0f500ec739425e41ca61, 0x4d826406a9f13440863a3249921037a9151c090440008e82684d0007a6f454f800794f56399091329b44c800754770f1bd490cf55d6a4775c875d7c9713493511a6d212319264750de9b0003eb7d8f59ec4737b2fc5ed3f0, 0x26a4b51faaa232464000418fa84423a1222a14d5512c258000fa406132a594842384b09a13c2851c8112c825132000828c640a83c23a8e0001a602a928081704c8007c32364147b939215d10887e7265d83b201eed0b221d, 0x96505e0441983702e0f40d90afd2743de8fa1041794693c2184409909c7d88c8bd3f611c6d928264aaa421175220901327722e000178418faedd0d919258846070474aa8490b9190004a0992aa47e45c9600005e1063e92c, 0x14a0004349e933221dbc8543a2691847518c4c884a4c0dea313b82314a294003d314a2940011908e4b1043a126a001f51f8410318960007d48242d8c73f24640022a76e03df0c8d9051ec0a3b4184fe0873fb230ff893401, 0x4aa028fc20508e8fc003b720821a42c9e9332210e89a4602946704f47e9b63a8c62644252606f21ea3139a3d4762a45280076ef912aa175189cd1ea3b1528fc0008693d266443b790a8744d2308fa29536a134aa11d0ba14, 0x554000431e68fa87a4f84f4f014465c8853e001e6a90451295cf29000079a3ea1e90aa400749f4f032e55290001215e69e643cede4ca3f798f91d0be63f293c2380a408a40003cd3cc87863a3f44a8fc003cd76e4290ba50, 0x520001e9ad85b20023c2d84264c80ea140389ec130234eab60004788e611d32a144d04289924d4468dc0da7b04a08d3a2d8000edc849327c32146324f014811080475a0001db9e47cef09e03c559a000f321e4bf22252c99, 0x79a3ea1e7d479d4fb9e93e8a027c854f00324d21d55411d0485b19a7e54f8007d4821d08cc3f0aa8001e68fafa9ceca390a46423a08258e854f80010c878f347d520a7ddb909554b363a8c694a35527ad001813c85ad9, 0x18d20d120003cd1f64e24e7c878047a1e464074fca3b192b342381e9229913580a900359f4a827cc078002133e2131668003cd1f4f049c43c13512a1918e281f1a327ca429190008fb27c64a7875232e553a074ce9dd42aa, 0x2228c80047d1924d0289e011e8d0fa0d602e8d9310a015e9f4288003cc8794faaa91126652be37caf9de04830189263e9f711e890362630ba17d2029517d23d41a18432f91120003cc87a444998fa0796693209885112047, 0x7c720df280c7ce925e03c1046f0de2a241921442f9e011e8e5190ac0be000288c9046aaa4cc7d0d88c847a344fa1742fa670be000a2911792f211a1ff420f909924e4680002382641e9d4992340003251a1f41ac05d3ea62, 0x94a0291a3c27cef01e2bc87928ec9924e7cc24856a4c4680011ca351b0919f21fe48a9a91c8003fe9180e2460008d0ff8473fcf98490ad4988e4004921262b926a3400032c6488f1228e5120003cc8794faaa8fb2224cca5, 0xed14914500017cf321e53eaaa3e8c9196890f02344c29c46c06a4fa444a28194c48d8108a93e84440021e1968d1308d84fa51464a713cd21648ca5042f092ba3278af25e4145000890658c976e79a3ea1e473216489f5, 0x454edcc0be190b2364ca2d90403e3d81476845e4e13510c2964f2900be878888e31f67dc47a24046360bd1f422e001e9a792f40000647d3ee08d3d8d803298cbd0af5108d8858d8000ed0a2819522a542ea632c45cd6e224, 0x29b231d04a07ace98478bd4be7911e8e5784f18728007a67cc728004509bdcf2705007e5cdba310b2cc1302320897020800744f8642c8d93920a3e84105f1ec7288893a16d050144d8fcdda16405e000729041f6a8472800, 0x73c8a242c9c4572a406a78453268178003020bd1414a8fa7807285273c9c1403a315426c178008fa781141ab1cae7de6964098536773e45eeeeddf8e50011f5d04a074c23c5ea5f46cfa04881946a5900047d3c07b820bcd, 0xea7bcef9649067cc2387790ef917bbbb5640bc001f03de11cf980020a330481ee3ea8d642164000605153b79d8f9de03c1786f14f23cd264075f904c440fa81790310c17c888cc3ee850488520388d41780005ef95dbbe3, 0x7e8c4016c159d0bfcbf38767e664cd4b0094000c29816bb2d5efc1d7bd059fa1b19cf3a0de43b6e4d05b646297666a5e396396764d5319338c1e56cea2fcc86759ab0948a9db9179d8fc9e684c26488017c7d92d1fc39886, 0x83a604cecbd634748e8ce8951175a73429d2608da399378dbcc63937246a025000638fd0c0bdf7bcd75c5caf96a6141784a378e64e10776252ecc91b3848e0660b963460bc001c26252ecd9b410ee000c0b5d7bf075ef416, 0x2c8cfa1c84a00118def3df83a6065eb1a606cedbd07732c64a60117356d0cc296439470998b6e346609cc164000605a19858c6c68c93de97b056541c85faba0e31db734590003e06b25f88b800606cecbf07700118def3df, 0x1693f480781205370250b400135092502881e02600b4168003b792c1cd1580067edf8c61c27268900033d6a8665050008b660631bde97ac69a04ad1746d0c93973e6001ef4167e8f7d80b12094590003df83a6763184a, 0x5e6e6633df7e8c6a5e964394c642530741518cf99968bb3a4e933b336892731b26e66160eb31984e60ec96c0d6f8df2be7402f01e0bc378a791f0bf2502f349904c2951fd15bea7a1246418819280e8660870f8a682d05a, 0xf920e4c1e142c11c47c87428782498c90a89d539a10042084003e37caf9d00bc0782f0de29e48fafa881be17e4a05e6932098414f748792b260239e10f8001f54963baf3a4fa5f91240d3c21e91014428800638605ef416, 0x520e82885100061d4c051000c70c082f37318defb1a97a590e53197bd059fa04a3e6658e933b336890d937330b0762ece9662c1e734c2730764b64c64141adf0be379af95f3a010984c9e03c1786f14f205a8fafa828903, 0x449398d937330b07598cc2730764b63b79d92651693218d1d4fc87e06211d5f2a04083b8358000b411c6da0618c1680021240e31c2d0008fa8a9db9b993c79a7614a79a1cc261320e21ecf785192280023a1242032028800, 0x60e82a319f332d176749d267666d124e6364dccc2c1d663309cc1d92d88addbcec9328b47d0e45781ad088474247ec6388e40a1ac0031c302f7a0b02f373319efbf46352f4b21ca63212983a0a8c67cccb45d9d27499d99b, 0x984e60ec96c4551f428886456ede7648d9051ee4c9ab6921d01e22d01e2225901476830a0bbf881043a0cbfb83646205bfe83c49a06c0128c2642705a2081ac1e0003ecc70c0bde82c0bcdccc67befd18d4bd2c87298c84a, 0x7e8128f99963a4ceccda24364dccc2c1d8bb3a598b079cd309cc1d92d93190547d0a221915cec0792141e000638605efbf47bd058179b96352f4b21ca63212983cc641518cf99968bb3a4e933b336892731b26e66160eb31, 0x78edc288860e21ec294ec90a4d452a900be1681080083ac646e8f39f6168003b7372fa9f3bc0782f0de29e41ba40c794fb0a4001153b73cf270f04ec294148728510008a9dbb1c3020bcdcc637bec6a5e964394c65ef416, 0x6f4605a4ca6358148001a2662730d43010a2000d599906ae1c1e0005201ec794fb05e001ef31c7be605fa41683a0bcdcb1a97b31a319643a47298cb31094c1cf9a0a32ccee2e99b9d2890d94e66e7308c2b983b25b010a2a, 0x414d4a3d4cb078b443e0007bc670c448a9481d20b3876a467cca8520a4000e903569c1d000433848c1cce073001075480dd0e20865ecc68b718cc082f6ba6541e33e8721ac001816baf7a0b3f40781441a852078001ef416, 0x85ef06b9d22062dc637e917416cb538cccc358003721f192bf4102001ef021969074359b90e61f214c449c11943f2a36a51a63546d8d81ac004648dc5f83f0007bc0865a0733730742885260274ce633138cc42744df, 0x32b300c94d47226f040cd21f65294f188972204004d23a45280039162f16cdc82170e6c1cc1db734204e418897c3ba1cccb4142040045b1cb3f5a41ae35ade8770008b72296899a614394004b96cb090ca1996dee04d8881, 0x294000e91ce674d45c899c388d04f70003a13058b9b93790bcee94a3a51b4e717e674d46364660046721242e8d50b551c3c294002609b997cd9cb617e004cc0ec9dd000cfe659b16e25b0003de3a0f7e2d9b964a5fd4829b, 0x5728b40007e638f790b46f968d44bfa2b000c059d17f42c000bfbdf4008059d351339229a09a8366e4100000982730833903b260dc8a01001304c41dd95a670d3351720709000003a1304a51ee3107765699c34cd45c81c2, 0x3ba00260b170d6f7e2d9b964a5fc10bde3a0204a53874006f0d81dd45a418e42323352e58017e102000dcb87521091a09993806c5bd3786dc3a83c8751c6ae5190007bc7422da90456ce9a8cba33867c3a8e3962de875079, 0x3ba00192b5d0fc45d8e3de9d0bfe6f9dd1ca689004c164e720bfb9a6746a0728003442d6609c840000192b5d0fd37d7fce862045e2db1c7bcc99c717e5a274ce63399726acd10b570ecc5bd17f9a8695c89b07026c4e036e, 0x734cc1169da464cce1fc2d85c8d00042f71e8c800429879305cd3303b4cccc139185f0fe16c2e45a00035bdf8b66e59297f042f7a608819be394eeb3a6a2e38ce1c8914e68d408100137d7fcc162e74c8320a39132d9317e, 0x4c0740e3393378919b53993aee50d1b7a358e04eb36d2fd0759a3df4ce00214c3c9d2c0d8a3299870b216c2e4728c8e3393378919b51ac336e24b89958ba980001bc71ee64ebb8072868d2300098af78cc2390010a61e4c1, 0x67c9b0002608530f21642d85c99db126b8609b2194d64ce001302674d6d8a14c3c8590b6172324725f8cac1d064f7db03343b0731ca3929949b00036285337db53992fc6560e8326d8d80e026b0010a61e42c85b0b919239, 0x98116c298787197fb626530b6174d9630a6d53c634ce99c001b1372669a934153699c004294c099e124c368e9b0bf1954dd0758c330064669efb466353759a1a63b0e49ca1844c000219cc360d3119d97e4dc0019fcd6, 0x372d493ccbe335091051948790b4cbccb85c632179ee4f2000ecb52520d540120a326e30ccb783902007ccef4f200035bdf8b66e5928217bc5fc409c6620bfc729a2315229baa713345f8c68021020011a42938c99e74271, 0x372c9440c29867112324e08ca1f951b528d31b63546c0d600035bdf8b66e5928217bc205a935d9d0740e33179829e59839a4fc730c81da3b66519d351718cf4cf8810008d214c3c87f0b51cc2e38d3a26ca604fc00260b17]
private def c_0_2 : List Nat := [0x7e0fb9f648e50655a47c900ce995108100200010385b18e7e45500040ce84631f810200035a9f3ce21835800454edc358869388a14027073e13042ba349d26c553e474211c20a060d6001151e694a87a4cc9c9101adefc5b, 0xf43c4359c664c2a87c00010d3a26f87f1f0b00550008c840e60b300ce1ac000861fe76441ac10ce001153b7744fce3e06b8fa2045504790a8a1403f24de9c1cf84c10a075d186d0208894b02745809c003d302004000473, 0x3b65e1c62df2ded44c817f6ba404003259d0d48bf97e3baa040037564a1f881bde1ca2a8c53633ba7740007e4589e400429867112324e07e91962daa33731a5a946a8db1b1160007befd03e222000085ef46483af7e2d9b9, 0x84f7e0e98133e341bd33d686684ce9c230a654cb192628db9ba982316e61410008e81843080050296d3a0ca5020001197b40e97482281000cfa1c9780004107c0217bc6e43d2221e2c953c87c50271a60867734730ed101, 0xd381819250400263351624f7e6e45b6a86e0f980098c6e22dbf4302f7e31bde2f8f6c910475032f58d1ca632cc4b7a8260e82941a9895a7cda19a22de000be11a2c6bbd4c0007bcd48cb19295ae2da19a2506001ef0fc, 0xa21d1a186170e590250fc2e52b4b08e432cb7430800442f3526a553f011e072370369593d97c502185e64c697ac68dc3de8b718def9812de7ce0ab011ec504cfb7a986674d68c16a4d0d414a830a6f2561c8702e3cdf061, 0x2ace994b3be819029d2c1082304805c1350c0607c00004e8a9db8217bc4c9378c721485e42c994429560726d46e7e0651044cc06c9aa544f71f42982404b2792ea740d29c8862485123e080cbd8b718def9817e9058bc4b4, 0x2032364cc9e904f323dbe4944050fc97208e36c808007687e642295522170131454e61a4b900076e8a14024e4e0e7c42be47472ce4db9b2080901325e202001153b7744fce3e4859228a1403f24de9c02601d746e9036810, 0x16a00212306334a08004bd98d16e31bdf32b0741e33e8720f00022c206219150217bcd49aece8302740e325625116d8bcc11e21e8582341fe76441ac1458000ca0b0228b1c580008e82c0580008e82e12b0001f11f5153b7, 0x863241d7bf16c009b945820e6b00254e635980020000841e22264a1f9414d60f43c4818863342d54198d1fe20d6088300061e323387bec318433266a689418007bcc722d9b9334c96451a216ae68d43016745fcc835d, 0x1ce5856e80200009c0122c0f81f0000210788899287e0f85fc3d0271e28a9ef17e6ea774e81c64ac4a18b8b01070919f1781dc5283e00076e424633de3a09589420a1062c09b8e159c20c0047410620c0013c12e41d64883, 0x3811d153b704e4063a84c91b20a3dbb07651f64f499212319260217bd288b93b4522a54120269712dd49a7703081081cb64a60348621d5140083e1b997b31a2dc637be605fa4162c85e25a20a2e83e8e9051094d0e56996, 0xa585a82419c0023e9fc768a59498181607e85a80012e2386b2064ba09458000408964128970001380ea2a52b238ab3b44825e655a754b41a4418008fa7f1261724772b8bc88e4e6811278690169d5298ce0f80000e8f8, 0x7bc6e58d4bd98d16e31bdf302fd20b1642f12d0e61d20a212998b4338d2b4cb33b6c466da498c01e220b93b42083e87229152a090ba4b75ba5840780049002d29a7d2080912c00b0003b9024ab1dc0024eca23f67e8238ee, 0x134b844f0b50011f51510176f1d42649e0f47198b9283a12364147b760eca4c90918c9307c4b816a5e4b82771dc0613e80d218875279041e219d3f19422857d788b5000ede3a84c620bfd3f0051100023ec9e10c8a9db821, 0x8fb2783d1f908e0083e08397126410bde1dc060059031e294c3380d43a220e30b562ee691a35d398014bf22b67cce40280003a3e00e047454edc80c750992364147b760eca3ec9e2123192604e1072e25b8b52f6a593d979, 0x212319264750992364147b760eca4200f8fb278fc8470041f041cb819c3b80c00b206085ef07a444c953c805982718788e59d02a8c53526be5f80280004e3e1153b72024246324c8ea13246c828f6ec1d948401e88992a79, 0x8fb278848c64983e010bde3f3210010470f820e5c0ce1dc0600590300b1920ebdf8b66e43d0f10d6719930aa0040007c484454edc139018ea13246c828f6ec1d910918c9301080f00b16c1e1816ba014000271f08a9db901, 0xc20740100520840c05c9c14a008003b7450a013839f10a355d1cb3016001153b7744fce3e1353cf21443010136fd86100500009d153b720231a3a90949800a4905b21e884378020008a9db8272031d42648d9051edd83b2, 0x7361a01225e030001f539d93b288960474127e46381000125a3ea2a76ef9de03c1786f14f21037c2f34261327e520c2f8863c08c4f8cee29a23c238687c92490a3d2192905080171ac90c0780f000a11228a001e00115027, 0x786f14f23ed90603c0847d8fe061f2492926785268471b8848108c804a84139a4904403525802000f4c108210011cc633b3778ef410800454fb407bb77cef02418108faf85f93cd0988809901d90e11cf7bfa10cecc6e227, 0x9c11b41380004f1ca2246c04e000308278671a813800042184d602100009e19c690c20021482754609c004708ca09c000217e9228108008e404219c44330084003f70040400022a76e009f0bcd7cefc89904c780f040ea20, 0x15400010c2213600010b0611000010b38106000308670d730d9f44087ad561b17e0f49b21c18298edf43e0000430dc3d0009873103580087d0d4338000430d030800042bfc1380004209e380610ee084004708dc18400027, 0x9ba3fc000837bf109954c86687207d0000c219c35827136f78081d07c0cfa20178708d563197e22f2e665c411dcd9c7880004333c770000f82204d8b519269072000042cc0648000433045a8000f820def8881373219a1a4, 0x4de074808052064100580500041de01dd00057e4917200057c839092c200083bb72be000960f10c219c9b914370f90a514d5944b0004741765340047416c528001072424dc001072604b000107264450003f745441c00021, 0x8e8f4c4e80b000014028002be41dfba285009c026085748939d33e400b2944300b43623c208f81aa014003f72be41c02ca510c02d4004c49cf9042c9b450e7c20847102104003b7450a01cf88544e02c0015f7ee41d4004c, 0x44400083ae2436000af907766790000f8202404001070984040000579a3e00015f08243c6a8002e4586499dd016204428d5498884378850001042d8d5000104af9078ea2140004120e318408007c2104000052be02c05800, 0x48600120a4348200020c7b486001208419049040048d482001154844580011548545400113a2a45400002c83454000029077da89c000057ee0600c000228074788610ce4dcb09b82e42146aa4d016404eea201b87910d96b, 0x2644849810918c930bc96b2eebd9360000f820def8ff04e9687b8df53a978000411ee3dc0022a4b4968000412be9692d0008e8a992d00020f2652c0002be41dd925300041cafbb048a0011502b0560011504308600115047, 0x48220521843056915262534f29f4bca917689f80022a04c9f40024148a94d2c07c1f43c4308674bc8753609a76801948a790008a84d09a00041caf89a1340011526c4d8000838412be9b1360008e89b13600037076250a6d, 0x2f40008397a2f400020c9b4fc0002095f4aa9780015f083289110002bef98960000f83e8139c7106f7c7f9142588880c1f94589f92c08148610c15a614fa9790e89a0723e80022a0720e4001612281f041bdf1fe060fca2c, 0x82e84bd0001f0960bd20f46e7e13f28019aa0921a844f6a194c0cd0008a940a980008a812a860008a91c2840008a80da820008a936a800008aa0727e0008a9e620f0003e120a454a64b11125e498ed13f17c4865e86da0f, 0x3e87c24148a94d2c07c106f7c7fa9d41e7e51612c2f488921843056931da2795228d456a7900057c8384142ea74000f84b01f041bdf1fe09c6697a41e8dcfc27e50044d4c2825089ed4315e2eabb54d00020e4a54c000, 0x106f7d954423a33153c86b2fe3fe6182737a611bd34035ca68000aa0f820c35cc304e26dbe9836f89e4e30b57206993c8000f820c35cc36fa60dccb7c7be3c44dcc565510a689ae37e3b87d37a4f20007d0f85343553c8fa, 0x9a26b8771d11f4de8308001e218433a7935e1f04186b2ff3594d8aa7be2201389b86c1ea1c43a38c628ec4c5655109b89d137ca69ca1a431ac69508610006e1c61ba6a330e19aff35edc4db1c0730d00de9ae6f4a840007c, 0x1360026439572c61444000042c843e0000421ac3d00088d0b225c3c89112435800042c40338000421843080030ec803080004f30c3e0837be2a8721c6655108309d167609c0007c1061acbf86168cf7c78cc313731595442, 0x3f0a01412844f6a18ba9635e05b00010722a3e80004120e31c7880020e57c850e400009e62bde9c867a290aa00009e62a3962e68830afe0f5130cd44d89ccfcd8c3e356d28c58883721f0c13de788e30d5342706648c296c, 0x76e8ed321567469c114499798e85f324c4500014c3b779a5f012a7921e36c9a23b4e69d51e8a9476000073db9165f012a794e67e23bc80422f754c0004269dc1227900009c7c2584730f8ca0671c83c47d29d5308852f237, 0x4b439c7baa21ce00013a3987c650338f71c2a8907800082384708004540c41880010a3546a8001f0960b612c2d80010792c7c84b0000f848291529a5841e8b09617a444931da2914502b51a92c0008a914228000075e6a98, 0x8c00002bea41e00002bf701e03c002271ce39c000054be39c0016c2c24512088148a931298d53f28b12184306239cbe179768a442180041e39c7ba1d1ce001150f71ee0002095f1ee3dc004744d23dc000274730f8ca067, 0x4248a1430c847a9cd0800d04492c110004548f51e8002be9ed24c848132491e8002d85848a04344e0607390101e875f20853c283d2184601a849142314963211da73086001fb86a47600002c7f4500011500d01a00115046, 0x8a226e211d19e82a9a40432fee1cb61bb08600010b1f2d800013a390c33157f07a89866a26c4e67226e211d19e86ada51b90f8859a4022086000b61142c207421a5844e0607390101ef90b90853c288107a4d486370231e4, 0xf8c36711d26a45f9b21c8984e05ca1be15400013cc5356cf421b0d31026cc0340674700c2381136000138433108e430cc55fc1ea261b97bcc04b61d2376e1c4d80004e8e430cc55fc1ea261b90f9135ef19a89d13d9cc50, 0x718e5cdb8aa00009e629ab086c34c42390c2bf83d44c3721f18b9a287cf799e994137392713df3a5321a93872fd350551b772edbcc91b168226c0002708662262a3962e689ef09b9c8f7e6443e356cf4ca0615fc1ea261b9, 0x9e62a3962e6883389b38e22021b413101857f07a8986e4c91ce6a4220000271368e4339bd62e71e629ab086c3430afe0f5130dc87c7bce30551bb3045b1cc98415400013a390cec5c4d9c70c33157f07a8986e4d13de, 0x376710b63529a85f81100004f314d58884721857f07a89810dc09b170019d8b89b38ee51a21a27bc764d2cc8706f7ceb4d09c8d001102200009c4dcc535610d869885fc8e43d44c0ce184de8aa1106c5cc9c036661189088, 0x78605ae83c00009dcc8880ce26def9983706be453436fe6b27b33b6c0d01a8cd8328670cab5c1540001082d13600010ce811000010cdf08600013bde98a8e4d5afe0c219d8b87a8986e43e04331026ce3888702089c6398, 0xfdc29325638009f01172fc1f9a84cb457161ad3105fec9e2b9992ff351a23603086c0c5390982e44ed073000fdc1e0027bcf7cc0bf4624c0439b5d6b21488b851636e24c6852000c6a2dc63078604c935d078001c5c5b, 0x62e740e3b5d078828ca1978789c59d35185a63237c2e4210bcf703c000e38c44bd3392ee5cb77674f7e784be8846ece8386420001fbb526ba009f046e6a132ce8b5e37a71c003f7004f81ef4df3a07199eb6762e664bc1bd, 0x35ed0dcb99338e00013b1787d30839800044f7ce99d008619dc71be732149cc1cf638e5cd7852000088e80433a6e38df3df15516c1e1b60a4001fb8027c01cc1e33e6aa0f0003f7004f82264717bc1498e0736a53a0e34c1, 0x6352f4309c4414662453436fe650d22604920022d83c36c8ac000277bee6039a0a3dc0418e03c326760ed9646b22d5cd35170b3c0e42100006e8b21640005922d96400009c39a0a37071d8b391301309b59ee00009d05198, 0x1b87913800020e740d591c2ca0b01600020e4713480020e4a12f800914dfcd222b000088293df420755cca2b1546f1249b64bec5c399c6718e52641bb6a33f24537f348840000274146624534332ed01a899c4be000139d5, 0x19a9793ea983f0a694da790008a82129b0008aa7d29a0001047b2980001047427d00009c111ab2285852fa694e0904408d548a930fca2c4a60b1da2914fa5a4ba2f34f200011027228074b080b030404ee97210a8801624d, 0x1228083e08b6d0d15ccb16b3f656088534000139d5732840293df534828cc1b835ed0d50a493266d9c6249001321c9a2b542000113997be19d8b873378719ca4c84573f1a0279534000110274f23e12c12c1c83c54ea21, 0x4540dd4d0004549252480008e1087e2a449200010b3338800011027420149ef9d57329240831c8b6f80e61b6898e498d87a414394d59a2700c145a980348db8c417e388d4872800044041f045b914a68de0881cb3f6658e5, 0x5225a4ba2f325a8d456809526978abc9c524118672a293c5a4003f70d2a880022a19c338003f70ba9780022a0120240017c2f2a45da24900041c9792f00009c111ab1f0960960e41e2a75108cd4bc9f4fc280492a6878800, 0x4d24bc0e969016060809dd7c85c8429e144093521a9a1b8ab4f201f2cabd00580004e3c497a692c2450d5a4110235522a4c45894d249692ca5d97a16900009c110f12c2205261141aa8b120a454a6924fca434d26adda295, 0x6386600f80004e088d59d67be1cd829983000418e45b7c064cec1b36b2711a897e384dcc0f80004409def852420395cc0733dc8280831c8b6f80e61933b0e41ac8b5388e68bf18c6bad09b99a0311291578ba3563c48a161, 0x441cd050e591464cec1db16a711c8b9a3493c8e39bc5a22207880072ed0cc98e50000881380b3ace61ef9d33a073c2189b0ce221c731c990e5cdf1c835e9adc79a3316d102900004409c059d6730f7cd5b4403e740e7867, 0x6c46f03a000044709891b50785909780004e758eab990a4660d78f10a400150b433023c400010638e25c598136cd640f852000c6a3198c03e000138227be02ceb39803e14839a0a1ca70878b1c3706d58b35130002c00027, 0x984e0db5b6d32265ccb3192e26b1a4b782fc6f98dcbd3741d000027016e5c97810638e25c59816b207cdd319322d00d4b8335a6225207432a1d0003df0e8605a198598b059fa35269c684e131939469d8d4c136ce626136b, 0x712e2cc09656b207cdd1a0632622589913a4728b4b4016a9e6613620e80020b424310fd0c0bdf3366d8dd35922ec498ccb405a708e5389379304c6b98984645b5969000c48b216500009c05b9725e8284187438ee45cc9a3, 0x378719a18b53028ac290003ac755cc89b2d2d0cbb1af3ba0000835922e07dae9b62ec0004409b32932db117e2d2000ec1db0e81d0000216621d0000210a2144000527301d02900004409d0500b72e4bc3a1ab330e0c0831c, 0x31c0c93480004e68cc5b44420001cc394304774001d611026db13602fe14800022016148e99d03ac02c0002164e758000220161483086762e1ccb61ba38ce2dc61bb0a40001382201620d050520a21d1cc1d63aae65ca1dd, 0x4e088cc34335e709ccaa10000859329a00019c4d9dd630041741b87189ac000220ce26c2180b3a6e39349cf72c720eeb18020ba0dc38c4d2000110273a6149c71d682c2203389b086c72641983912299a1dd4203b9cd33a, 0x54c660dc2a1686e1dc318235ee44d1b7a6f066d5300004ee384406713610c0811770cd88cccc2702de05aaa3348a980002120ca8c000270ce9a50508813610c05b9872c9ace438e534608b4aa1020d640f98c9fad0535800, 0x8602cb4aa654e0408bb629842d4e438973476d5300004e19d050433306e18b2a73ad054291809153099d0ee54e000138220ce5a4cc34335e2204daa1384609c898b6c4db1b599654e000138674d2828b4a6b11026c05b8e, 0x4f2ab400027106f7d53873330c2a4526b3b0cd2641a454c00041bdf914c285a8c93489ac000210020040002708619c442694d6a9841a9a7bea9ccc30a9146b1bd1a316a324e4269000041f02a700009d358674d28284409b, 0x6a239400182306e49a01a654c000113373887193580004409c00a693a01e839c4c3baba18d8ff000089349d001620d53bdf1fe0055339872c60d56a6b5647199a00100020defb0a9146915900004409ce81ab9f8d11a04e2, 0x54c000110270029a4e800b3ba608f73919843940002204e005349d0017229359dd1ca1cc3a1b530471cf73919841d00007338edb1b6cc03dc001c99af25ee64da80004e08800a693a077439a0a370c58c02a61ca7b8e11b5, 0x447403998b330ab5a19bc1ca000138224d2740058ff4146603a0b572c718c5cc872af7cde1b555a3967487400008813a693a002c3a3df302f11a19bc25ee6472ce963671156cc2714ba03a0006d8a99568008ba658cab75, 0x55a001a1a2b3026d400381700690da0000441d1349d00173a58d9c44d6719ef981788d5072b9872c6d4da399378dbdb898c1ca0001392f3683c4b6198368000d93861fe720df988606680da80097ac69c338a3903fc00027, 0x30471cf73919841d00002204e9a4e82ad0e602c3a31a16a718d1cc8702f7cc0cbb5421d0000270449a4e82ad0e6660728740166d0da9a3378e45cc98325e1d0000270443943a0014d202dcc3963046d0d59b5378e64c192f, 0x21d00844c0f4828729c4304e44de39732645db98e500009c112693a00043a0108981e90500b38c68cc5cac638e25c0bdf302595ac81f3746827eb199d6e0ce0991348dadca9bc1ca000110270029a4e800b1caab439874, 0x4d202c729c738c68e5631c712f7cda16572a708de3991ca000138221ca9a4e80010e80422607a41402c5a9c438e7b8da1ab36a6f1cc98325e71c00010712e68ed9ee000088e20107226f1cb99322edcce380004e089349d0, 0x4e02d349d00021d00844c0f4395cc39603e718e21dd3046d0d599936ae307f9bc374e665a183002000110270211303d31c712f7cc0b5903e631a0b713493f4de12f38ee64df81f0008e4e837870c664e380004e0883a010, 0x1a000b088144e39c8080f25883d21a8608c8f50922801a32118a4b4e68ec0680000a4b0960002be41df3bfa7804b0000f825896072800228a747c0740000840f81f0013a0e34c13b4765cd01f0002d4ed1d973402c00022, 0x4829240a01400041c0a01400009d538108981e83a0e501a585101011aa7e52180f0620f86e0e154003c000411e0370000741ca58406a20202354fca434589607ba5a43a0f80022a07c03c0001d1ca204068183c85c86e24d, 0x202ced1d9710e25c51c634407d38999136629a2117686b45ae9a182d054dd4ad01e0500c0f81ca9601897a5008dcfc27e504a1040a7b01e0011516f102000209020620000a08110a0600c00019a450b088549806116179, 0x1c200008359002635ae9b6706694d04b11b80001382201ee598d2a70211303d001016e25ca1c608626cdf11710ad74dd0cd000e21c2885370f79c49cc10a001c338a39a214000223025a6641c61020001382254e0422607a, 0x356665c50e13022066448a6b407e7e80f00004000b59686635aeb4d3746d8d29a06e8622450e17bee1897b1937c69dbf0e100008807b3672cc695381000202da20816b2334c68dc6ba74c7096419a000111d33a0759a8980, 0x37cdb1c39af364e08780002fc609a10e700009cc080f00202da21ab914336641d9354cd1ca30e304d08c917e9b4dc8d8c4c6b41e8dc0e100009c111c631419c2920a3a6334000270440040581054f1303d00f634e599b0cd, 0x6926f8cd3996e051c9797f1c20001382201e004059811c265265c3e3312287831a103321851c603e669b131831a20400027044604078e13290f8cc48a37132c0080b3b26a9ca38a61c39d8533497c7180fb620a4a68c91d3, 0x714e18e490200009c11354106e1cdc9ba70c5b18cb12330a84df1889e93f4c79471ee0001101f968e1cdd0f000009c1139663420407801017320e31a203e10c4d867914d0e7a1b835e3867e98d614e28cd0e1000089a1cb9, 0x732e58d898f000730e339a982630bc000899134b900097a6ea704df8984b0ddb863a110cbc16f4724b0004440d65bc0018897b2e4bf4e09bef79ae9d3302e198e1bd398718ca39a62f3061f9a438e4b00016c624a848a000, 0x684e5cd51a500072dc619195ad01cb9c1342001fb8022fc74a5f35589c5c8b79984733826fcbd3105e0c7a24342608e598e72f2b4bc0002fcd56271722de8e4c6224734608d1b427186a8d0800983320d19816866f0e1185, 0xfdce918897b2e4dd19c9c137cbf12c0052f8ddb5589cd78b916f472660e9b2d6f05e0c79cc38ccc660b9a30076656b8c68664c010006bc74a5f3559c137e5e98831e684d29bc3852b5c80e6346d35c61aa31e001bf982, 0x204000838f01ee000bc9b82425ad7a8f00000883a00d1ca585261742dcbd4708000823506a00004409c4080f002c69cb0e17bf059e20f01ee220811663626e4e4914366e64de0f13313403e002004000e9002622c025f002, 0x82ce50409ba70e220e718897d2ecd54ea1ce1f081102000088810140303e01897a5307e09629b2040011512c25800020914258000239b81de0f5529140000883a03e03a3940696126e97d1024c2023546a22c1c2a44b80f7, 0x2c2880808d53f290d041fe1225d0000741ca034b0a20202355161662e85980027b4c2434652512e8001151662cc001fbae12cc000110140303e12c0312f4a00fc0fc5364b09600004409c008023b203de238a3b4f7d8c883, 0x458241112911c22b496a351200003a0e501a585101011aa7e521a2c07c0746a2954b02410e89a0722794889000057dfb84113c278000220e8394069614404046a9f94868b0b30e125a8d4ba04640c7f0480900001d07280d, 0x70863c0018169ad0cc2cc6473059efc1d7e92f58d3492fc1dce71d1666e19bc1a3364e60bc0000425d0ba00097ac69819ce3a2ccdc31b2730e0cd19740007cd8099d25a0001112c0e80f80e8e501a5849ba204984046a8d4, 0x77cf3094366000209077ee294528007ee1ecd38007ee1c4d28007ee218d0800454090ab80048291529a5e2af2714904619ca8a4f0ce00041cdd98f294684c78008e864cd08001784c8e8128170b24c980098a8e4cf33e, 0x1ca034b0a20202354fca434580f80e8d452ac64418611207589b98f49897cb72f52e0339499572f7271041fe4ea684d2a3b34e294d9a733686d4c78000b46d4da8007ee17cda8007a66d0da00049042d3e01742a810239b4, 0xbaa4c3542384b09a13c2851c8112c82537a001e390408e81cda8007a663cd38008e663c23a654128513418f00084d040c631e000113190c2240eb07407c0747280d2c297d1024c2023546a22c31ea44b80f71ee00011074, 0x6e3b55604923f0917f0711bb3dc248003f69100b9ee0012e24f47d2332706586a4ec790003b779b2ca0bc0883306e05c1e81a309fc10e7f6461ff126802990fc01b52a9c91d40680b00c4c9bd93d2723e9dd0007d14aa91, 0x80124800003a6218822043112f6214be35a6722abdf3021c9c6c1d632d4d9e1b834c73671b8a7183744210040c21000187570818001d2080c5024a04000124fe049000410d68791d90927c41d5fcf7d821fc00021882379, 0x21080084000400d44be3367498190000074cd41d2606cb8ce9ad302e3612353678660d40003106a0d69a800074cfe10097c6a0800003a66225ec42338f7cc0b8d632d4d9e198350698e69ae9986d9cb39530a6a0001d2, 0x32a659ac1cd000a0d88b183904b8001046f4c0d9d9ae240ab01b48a8aaf7c3941d1ba5f95ab502a640000047412411039b997c66c7931a98c7482037a394c0c249ae2403f156036849228ccbdf54ac64198490004b842084, 0x69a888004c52f6c399131c1bb2d01f95d41e000c44bd3386b4821ae1dade87dcfa085109ef98183ad4e71bc49dee184020600011d0490440e7482010033a6b43c8ec71b090974f89d2736521989f43f1973533027f00045d, 0x7be6058cb436b2d34d31c2378614ca8e30ea889ccb833aa3f4412bd092000c3b136053819433299b154c4cbb302888d59a3678d0da69c63846f0c2b9972c754d8b983966358cb897146ed110008aa6260e98160ec24d717e, 0x208400d68791d84ba7c1000013141218897b2f8d691f06c6715617341ef7d8ccb4396e2c9e80004811d0497b04a4112da0721492885a501081a9448860927f0c44bd9c137cd691f06c6709eb8d40d314210fc5585cd6120f, 0x4b91cd03a4a216940479ee150a482488427a7498a3872000ed8d4c68b6728913df55cc64cf8336f4a9076033000e1da92373f005906c7333453c91c8a948ba5574557be604c319532c54c1db756cac7c8a8b116eb141d800, 0x660ecc44bd9c137e5f19c71ab30198003a4c51c39007886e2454c63340ec002373f01111701b4cc9ec12a762f611c22be20488248225b98a3f02101641a9d11f0ac4d4134f1a334527b469a950d49c8432180ba42831287, 0x76101024fa1f80cc004be40c0ec001f80888dd1701b4cc9ec228257c49d80b02441a5ed3a23e1589a8269e34668a4f68474124112d8d352a1a9390864301748506250e97239a0749442d2808f3dc2a149049108a2662842, 0x396f7d8c8b7000d359d9812e683c248003f01111ba2e4cc1140da7b04a9d8120477c4824bda7447c2b1351044b681c0b20d09a8ccf686a4e48a48524a2169404321810878c69a5c8e6a54478623dc2a14905d50e124198ed, 0x2f611d049044949d035272216941449e340e96d1f0ac4d42101992b1886225ece09bf2f81d9ad338e3662acc7c0124514e939a2dd81b0e7be6058cb436b2698e118537838c3aa22706e655d9b60fa3f55e833000c518db25, 0x6bb3bcbf04b97212c004bd310670d6ce09be5ec128470488248225b40ce3662acc7c01245130361cf7cc0b19686d64d3185444e01c1b7837e0ec0004446e7e11726608a0580da7b04a9d81220d09a8ccf68864308a4853e2, 0x2523108403b37253c9184b2991083eacc6420ec0032d97a620ce17b4e847cd6ce09be4112e25b884b318f8de2ba44c1f9736f46b8b52eb0fa002704df0ba2dc25c42638730e34c1734764989555d412c004bd310f7cc0c1d, 0x4949d085a504b9155ef9818ad0758f8dd9de12ce997598ad981f9ae8b46622cccc2b66097833f22c12c0018835b3826facc98a6b9bd37810012c004bd310672704df2140953b17b08e091049044949d03527221694144a5b, 0xeade15d8800920008217b108378ae83f1080025e9883386b60eb199de698403396f088842000884d4cc087d0012f4c419c35b3826f86a2f6411252744e442d44a5b2b412e2107d3a012c001044b73826f98835b2f4ce15a, 0x923ec7e3036f31083e9ae7bedea0eb1f9fa6619fccc3040ec004bd310670238254ec0910490440e0d8bda7423e6b6704df4941a93910b4a02192d84b0fa740212ac2e6212748b7372818e684961cf7cc0b196b2699110e3, 0x33ac54cc44463e1f40030d672cfcdf0f5702b78ae04b001314d72373f005906c73676ab08fc245fc5f99cb3f6946f9a09969aadd63299422a2c5a9ac63302e58804900042812a762f611c1220920896cc44bd9c06b4ce03b, 0x686d2e451c28ba020094557be1ca74ae683a164a88dd52ebe00393f56801c002373f08f85626a2567483eb03628cb8d419d7be6e58cb1a3941f4004c535c8dcfc23e1589a8bd84935a5a2122fe1bab58ae84b2fcda1a9181, 0x556a90a082e026ca6673410e23749f4f75f21e4aa37e0260019db5233a021893df301229869ae0240019d8474123b0c43683a61087e12b5573e81734b010000c4368676d480604741206c5d19d1d8d44e98421f84ad55cfa, 0x5d83756b04b2fcda1a901230265cceb5662a660090000ba31c85221328455b42a931001c09013697228173df60210895aab024000ca2a9848048c436867611d049040182180d9ab1d04e18697d301075809d30843f095ad2, 0x3f011d1b84445c06d3327b04a115f12760488248220702c8351f0ac4d4134f1a334527b4bda5b1a6a552e4732149293a06a4e442d2808f10c860311ee150a481983b080749448fc98a6b81b8ed0fade99eb0535a5a2122fe, 0x8e681d4aa3e452429252743da8cc3527221694047886430188f70a8524a242e8ac4d40cc1d9d2256100090076063141b8ed9f474c248070005ec238244124112525c40e0952d9ad1d8b56454a4302d24ca91600e02003800, 0x11a8ddde203036ef4852300188753d90420a0952d813000989dbbe191b20a3dbb07645164eca2908010990120000313da8803242d310080008dcfc01b0889993d8254ec5ec0b22e08a0910684d3c611df120920896c69a5c, 0xd4ef44e9097808bc5380c5129ec858264ea0cc001f73be2f8ef0473de84c2602e0007dd0693209a84c099f03be11c5f1de026001069324267dc09a153bc7940b8be4f8864050934424284fa8f0260009947308e788f48bc]
private def c_0_3 : List Nat := [0x18c1793c20c73c13a3ca33026001e980a0140025ba0d3ee04c0ea1405c0cd0a9de3ca05c48a7c4c479c0505d4c61a85624852ca206410d4c25646d2944b85e40500042807506cb78e611c0e213098784f89e80ba23131bbc, 0x8fa444fb88f0be2440924043c360042aa0141b00f2cd0260940500044a97037bb30c40b8001e643ca7c2f9111b00223e9f7122aa80ca622169e80900a0d80796681304a0480025b20a3309ca5c46a7d54a0200331cd011e6, 0x25674823a4779882c2222e19481e768040369993d8252689d919bb13da1aa399e3756eb1d6bae75e42929272216a24bda5b692079ef2fe3311ba1631087845458ac6172260458c103c001a49ab3a63f1bd03403c0014f9e6, 0x5b73fe7f0340009b981b3b2fd075ef8326153fa7f8330008dcfc01649cf51e5a6a25674823a4779882c2222e19481e7681b4cc9ec9a3b1672cfcdf34199607a61b8406c47d5601e000ce59f9be6828dcfc01649cf51e5a6a, 0x99d291a08d06fc6acdf37803c000e904740f3b41297b4b6218718752fcc501bcfd63531a319983703be62aba3a63f03d91470c0ec1d800394721c403b000094bda5b08e81e524fe1d058d5cada0c80dc0026e83af7c1930a, 0x18250594b622fa0cc002373f0059273d47969a8959d208e91de620b0888b8652079db1ccf1bab758eb5d73af2149480da664f60949a276466ec4f686a4e442d282892f696d04a4d03c9b819834076b6ccb91a6d0158e98fc, 0x5125ed2d88649a0cc71875068538d611e606b9cbf1538c9075933117be669954c68c674d66034000094bda5b08e81e7f2af06f0758197e068000e90252f696c23a076a4ced6d99b3583a83c9979484ba7c36835674c7e30d, 0x61c6905756c0ec001d28670917fcc329c47973953972d92634633a6b301b8003a4174350254a442d4497b4b60d219c245ff30ca711e988ced7397e2a707588bdf0646699537b8c674d660340007482ea5221694035025, 0x7bcbf8b8cf898cc50dd1b971a124001d20ba21981b7a9ac374389d31a2155b22e72a6114001d208e81e7685d4a442d2808629c6b08f3035cf3586e8712a6d425cb64076c6a634633a63f0e51523704ec779145a6be8a0040, 0x4af2d351344ec5ecf1a2e19496c69bcc4171cdd5bac75aeb9d790a49a01054292466ec4f6a950ba94835272216941448474127489581e06932c1b833081290d58e808a1e4249d31f8d3c60832283076374f8652078004a4, 0x29c6b08f4be0660d0b9a3e69ad0c719c2378b70b10a36d6b108a8400002284b0b45a40dc004bd3100d27e834000c0e5e9889e81746513497335a778c00b0b9c1a0003a6f818f2cc0660011b9f802c939ea01b08891d3327b, 0x41e5f8ce3426807042000046e7e00b47349c78dd5bac75aeb9d7bd448ef310590a00806c222664f6095e5a6a2689d919bb13da1a9170ca4a49c885a8903d10e704df28274cbda5b1f80dc6084741234d4aa5031093454292, 0x79882de5a6a0888b86501b4cc9ec129344ec5ed2d9e38e6eadd63ad75cebc852337627b4352524e442d4481e88674e704df97c0ce2606b5983f0a08c108e82469a954a062126804150a48a71ac23c0d0b9cbd0806047330e, 0x1a00fd8395d03c0000f4be46e7e00b24e3c71cdd5bac75aeb9d78447a891d173cc416429e5a6a19406d3327b04a4d13b17b4b68cdd89ed0d49493910b5133826fc43067130e986b59810265b590800011b9f802c939ea247, 0x2c939ea24745cf2d350ca0369993d8252689d8bda5b03d10c7e1d39c137cc404779882d03ced3c634e39bab758eb5d73af214934020a852494919bb13da1a93910b4a0a254aa0997c538d611e0660d0b98400513126b8dd, 0x3da780200913e48d4238cb426124001054b808239bd449c1004922546a778280450009383408c4ae1000019c00ed441a0003cc8780629f554edc88be15b31f64e4990bf348e90071f6621a44b953c07a648280008dcfc044, 0x9da12c8f01e99274895aac06cc1c1937b68060ce037d6e470cd835402c0009a4c398909219b8460c0d88f84b4dcab06004b000748b98fb886210e984b00041082a5c0411cc24c7840e8082388c3f01240010420a97010473, 0x411cd251e644a0302027b3c62300b11002c000fc23702c939ea04748ef3105bcb4d4111170ca40e06cee1e3756eb1d6bae75eec1d910a49a010543b452a9993d8252689d8bda9202e81519bb13da1a93920998731212433, 0x9c137e219d06cecb4f321e53eaa9db9418c23e44025b0bf1f4889f712204d9d4ad2e6058950c19ded0e748768beaec718200009d1321044b64146ca5c0411cc2284902c21c2a0864669382008c3d280823c784260580025c, 0x2e6704c44e09bed0a6193a359139800711ba0fc5095d2e41ad1c9d0282de0192fb560194190008e80dc1900043017d4f9e68fa444fb8910262007c9d13113801a33a680080b99c132b175a14e93593be79b0b254080001d1, 0x249006b21e554edc6c21805ca1c063e15b242e4e49946a020ca9162960c80383471cd44c442424a6e8a12e529ec462616f472224e80f66ba304c0c8a064000cac5d9d27990f29f554edc8785f8fa444fb891674d00e90fb, 0x5008019037068ce8e90fb9933826f81e89cc00b903f02c0200003f0d60fc0033a4732b4e9acc28271c60b436fe604ca1b16390f1b61c685b0be1703f000620e938e6a2ce87a037000029f202853e79a3e9113ee23c2f891, 0x554edc6c3e44300b94380c014f856c90b51296c044bd98c748e894271cd459d363112f7a2dc633a03d9ef99583ad38d70c16f0cf804000014f84f321e53eaa9db90f7c803088ad9216a242f8d84b71f4fb8910272724c808, 0x216a252848d9051edd83b2009274a28cb4ec01c0435133e04a4503435b3199245b606cec4487e64e57489aeb010001fa41682ae1ca08f6374128054c6024000dc13b1deb4c0500053e79a3e9113ee23c2f8910249006b21e, 0x35ac39e686d438f6ddba172d431c852214ab038900260dc9b540b513393199208964e57489aeb026000d74c579a1b50e3db76e85cb50c72148852ac0e2400982686e4669b5321f8036a0469a953c927811a748fa46482252, 0x140878100003d67851b81b4fe8cc2382015c8d4129ed4351e0121ec40e9d82e13450a8d85009443e0a0000203da86a3c1ec3fa81c5e89448487c2e0a050a080000864307b23c1ff4122f44a24243c17450287040000d748a, 0x10a4be828000f4c100200011ccf1bab758eb5d73af03a4293f8c726491d199eb760eca3b1e146e11c0d820151051da41752aa460c02515d0651ac1b83907a1002810c1750c1ec50ea4e3c0230d49d139421268814fb8c8, 0x7be37a2dcfb1de0fc003d341c0dc003546480a27482d064e1c1a03200131a5eb1a9d2c0c16cc34723d8a080a18316e31bdf30317496b4332c72a56b1933a0d0004bd3a4744f982e674c066e032001318448158c66562e82e, 0x9ca7ddb8349d0748e89f370c0567482e674c066e0150013192910b49a5f0352894a01394f93376e0fe0eb011ba2240acfb07718cca91629630c79ae502a001aa3240512f58d3870680fe0e85a1ba72a7d9f31e60d0004c6, 0x2aca540249d06e2be46c828f6ec1d9145936054318700e3075efcdc1bd16c7793b05c079c39d29d07cd9d08902a0020ebdf15e5b453351586acc4a81603c6618501e00061d6b82e000d519202897a94885a4d2f81a944a50, 0x9d07cdc307b71807980889958e2d989db03c002633df9b916d9d08903c001e68db01cede4ca3381e8dde5a6d79831c8501b4709ec23c0e49a5f1408ca266ec4fba7609c8614fc9c4a442d2806a5120c9aa32405131a5e820, 0x8b72a1efc5d83b3a41703f000e38e806a10c3743882e9f6284ae87b562e183313c5f80b8000bc3702d96483b001315ef2399a067a61cc468e5fda3037000a294610b068000f69ea09e0c8003546480a2634bd634738e91d1, 0x45a0b8001322420ec1d80097a744e938e624d45efcdc8b7368dc4a86a9174e84e9472caa1f83700024484a2610c4110f1ba1e65b65e9d13a4509c70371700fc90c638b72a1efc5d83b3a41702e000e38991d02502e01dc63, 0x95a6ada18400002f0991d239cc05894a8634672124a43562cc8e2c807e0001b9c606e00214cc17348b4ed1db728e3dc61b006e000824298780b81b9b9630214e88801f26226fcef34131216a3985c740940b8076e24e3232, 0x3b06e090930594114004299d0174820867bc0dd4cb89638e2e2abdf3021c8201d11003e65ecef08848ca78bf19eb901b80030eadc220006baf7a740b82507408203f3112f65f4b9976de07197e32a3ecb9adc16e588ce307, 0x8b83742500006e981168bc2650a61e1b82422d8c9aff6530b6174d95321145d849000981168bc264f791c8b6986c0e1fa9908a2ec1b8001784c84310443c42e1482e9d00dcdc12116c64d1ccc39890fd9829917611417000, 0x1003e4220400002f0992341760ddef0b608a0dc0023485271a740494ce0dc000862088788590949e4c80e86294e0b93003709299d4cb89639154c0ce56283c83d9b909518ccb1956ea0b800187646d6cc31890e51759c2b6, 0x47330e1fcc405c0009901d20821a14c3c532e258e4553025242043f1ba1c616c2e08918e6035d1e41ee7d8400006e5ae97e9810ca1836a6d86c422000638605ef85d20821a14ce954d18cdc92329ec51c5ae40801205f9d1, 0x8808e614b039d05047b1d09bc305871816866f1b600a71318ccd1b148c0d0000862088788580c3ef0a6482132644246301d42893c0e08f52a9ecfd05d04c08c5e2935241a81a02e43228253837532100dc12116c12674193, 0x336609ca380346128004299d136530049000a66202398533a5530340806e09d8ef0900b4200002823d8e82d3090001c4b1c8c6f7cc0c16372c51aece82823da6f0c13586b65db436932b4e91731c65896e0400013a553299, 0x4a08d49a5b0d4a242004b7bc99ce34e805c0007f0ef09612c001d837050ca213b5a812c002348530f14cc4085a8e6170400925047b1d0182029c4b1c7be605a184430b2f631cc06bad38251d20800019db6238c6f1c4b6d, 0x82f0620cc1b83907a10247466f523c1ed05c7d2031bd032a4811a960d501549c040ba064002474671e0f68868e7219d6bae76ced1ea1584690a41918f208878062d82160b823a654289a08513240a93511a37036a553d85d, 0x9bd18db61ac36291819000687100224bd8c7301aeb4e094748200008520b42482d0008d21484b7bc99ce34e80640005ec261604146308c79e8f88510c196950170008e7219d6bae76ced0ac3f57f0fe5fdbfc7fd00200c14, 0x8813a553463372c51c5b5d0692f81fb936e26c41a000378919b61b107e000e883f0680011a4298784146308c422f3c12bb121432d2a10c5120c94cc4085a8e61702d3a05047b0c1014e258e3df302d0cde1850813a41a2a6, 0x9c7da14c3c048a4c0d29596e1725c0ab8468d61282e06425c6b25d04a5f1089fa2640dd3ba998810b51cc2e05a740940b8076e258e181068448a40448c7301ae9242a00fc0d00030eb8c1f800638605efb891704a0e8299, 0x3b6ce9c4ccf7ae038003d3032064001588291cdea48648eeb519bae76ced1dabf582eee1fc4187f3065fdc1b7f9071ff41e801082008193d8218f689909c0694b2910d2a486b81c26431d08a0708e0640001d4240700e000, 0x97ac680749946613a4f0db76ef3607a37036080ab295430f306390a49a9b51c27b2f84cd3b3b13ee2be46c828f6ec1d900493a5140bbb981c3292910b9381a944847502d519202802a079c387b70c3fce4019316e6883191, 0x1b12742da404f696ca28d602c6548b14b6a4cee7a1b937530cc412e71a4ad542e638e54c0b000288b6c0b4fe9fb3fe3241d98af7c19b0a334058003b702a425f324e02a001dbbb33cd1f52622620a84d12bba09a054004c6, 0x32a1d47187e2fd2920e9ae5fd345ef9d08dede1bd0ea0f2ae4060000bea7cf347d2227dc48a1e554edc064a55b32364e4820d51edd83b202ca251310b4e40300006a018aa9dbad97671f4fb89111e425f32134e50380201b, 0x4d1f48ca550dc9b6070cb47d270fc01b4660226986298a481408d352a79011a7420894885a894a09d8099d3084d51c380e5586e4959479be0300a8003cd1f42f91143ca7d551f71220564e3e1018d459d19c375091a9314, 0xda871ed8c776e4291084d93c08d3a2170dc955368268fa46482252216942070cb4ed270fc2336761f80a9b83773198838d6a2030cd0429ac3146000c0006ba451ad61ccec3f06d438f6de68c776e4291084d93c0d932217, 0x763270352722f69d1369a720894885a894a02181340e5020300a8166a204e224e0112745c700c0007487d9733a72f6704df1086716619a71a058001b83771126331071ad44e80f6334748b988402a000d748a35ac3a62bcd, 0x79a1b50e3db76e85cb50c72148852ac0e2409d8bda7447c7e03726d76269cdac8a35a0d98700c8b6c70ce4b46a2574e98425d644d9692b3a4ab00600035d228d6b0e98af3436a1c7b6edd0b8c72148843704d4669d92a9f8, 0x79aedd0b8c72148852a9f8085038901a72081364e23e69a3158187716437438cc0588ad48a9536ca058001ae302d0cc2bdf83b314d683669a04c1acbd338c665a1cb34c6a5c5b9872c6d80a800606ab03b8c0026000d74c5, 0x240394f012000f7e0e9ae98b058c0bcd76e85c6390a442956071204ec1364e06a4e469c82252216940021f8084054c44249484ace93bb02c068ca916038bb9620a4038000e91d36d207000349596068001883a46ba524c5, 0x28a5a8431ae98a02006351302fd20b01282a67c44b5487d1197b91588eb11dd8080006ba62c167be991e68c776e429109a742e9551f04d9387e00dcd30c49d83527220894885a894a034d4a81c6a30541834e33e3da54195, 0x69a44e2c457040000901ae32e4680e01c000480d74c57be6060b31233ed508d01c03c000be16a2c6bb80e00093ef35098479361364e21c4ec1a863bb721469c8225242e9551b8234b634c0249d3ba42d44c8d9051edd83b2, 0x8b7368040002406b9e6a1393e69cfb84776e31c8509c93685c26a554672711ba6d036998821b54f694811ad94385a92d8044ec34e4e86a3ba42d4480803d228d681c040c4a5dcbd98d16ce888971c0900030e438574bfaeb, 0x2d44810e49c4ec1a93901c6a867c0f3df7e8f118f8153330900a80098b228d68206332d0d34c803c000901ae79a14d09c9f34e7dc1204776e31c4e21793695426a374da8cc0da6636a9ed6c80803c072451ad9eccee5d996, 0x98a74c210079a61880a80c7be605fa01283af100701635a0d8ce01363f3a1660070006ba628cb79a9be428083a726519c9c0ba410c44249484ace93bb70e058dc81a70c6548b14b2a6b980b00035d31465bcd4df214041d3, 0x24001fb87801c001150530180008380700e001dbbcd42e42910a553f09be42a370372653327b4389b60704741232d3b17b91b20a3dbb076441103ad9009274a2a339381a84321e4e442d44a5047ca0469a9535c4800416a, 0x25ac04ba077676de8bc1922e23dc0a0181f03952c0312f4a60720075008dcfc27e08c03141243509279038cb4f6684070eb024afdb181302a001fb87f02600115012024001e6a4d4425f03716a2c6f6ddba557984748d2ee, 0xeed24dd9d05302418080800e048658466c72790381334203875abf00e00115008010000111d33a07580b00004200c0180030e00c0180004409c008023b2e50ed08101ef7e0b3c4106c65aa38a2052f4309ce330e1c481d6, 0x97c6aa750e700600013816002008ec80f3b4c64ddb8a106e500a8033042065e86139c662451aa676e0cc94da00ee1c7b807000088039d63a64b00380004409c0c0141f05e8fc2375043952c2805089ed21a7e1c80c4cc083, 0x95a6693cb4900e00013801004765ca08139c6225f1aa9d51380400004409c0a801004765ca0817146e5c381f39ccd0c44be3553aa758e7356c380380004e054008023b2e50ed08101e20c01b19376e280b007374e1ce7188, 0x823a40700004e0500c0f81ca9612097a010a0122a373f09f929a8250844d24a7b2bc5a97580800041c8e80800009c1100302a004011d97282040780b00e6e0dd8670f4e34e31b1372cd03e172010d48c917e2fedc5a0b51, 0x2a004011d97282040780797a184e7198370829c3c8a686c75c51803646aa56b8301001c000270101d01f01d1ca034b0a204984052c0d51a8038fca2c52a90c1581253837d0e89a13ca440303946a2b4040004540e009000, 0x34204809a3b5c0069399b40240008181a034000718fd57a068003f710404c003f70ea048000741ca034b0a20202354fca434589304d0060728d4568060001d07280d2c2880808d52945340700e00041c2280e00009c11003, 0x220440022a07a068000411a604c0015f08212c090003701d01f01d1ca034b09374404052c0d51a88b0070125225993600e0001d07280d2c2880808d53f290d1603e03a3514aa584985b90d80643a339499572f727104275, 0x51a4300f0007ee41cf201c0008a80d81b000fdc839dd0360000c0141f05e8fc2375043952c2805089ed20a454a692521a7e1f40c4ce4932c00457917b03659d3b2ee19646d048e20380440022a0540700022a04606c00107, 0x601ce99d071c1482189b0ce220df1983712298e9aa6773d8c92166a2dc8043833053519a00e0280607c0e54b09041897a024a0122a373f09f929a8202690d4201a2269254aa7b02206c0e28903c5ed3a28b21600800276, 0x4e4078bda7451642c038000300507c17a3f08dd4101352a90522a5349290d3f2585000711d01b9260111e274152010001070080100000300e00c0002185601c0000300600010c2a0060001102700202c07881004765ca015, 0xe060728e40283e018a1087c660dc00e01e0440a888034000af841090054001b87be6060b3876a8d0cdd1af624c64e11916d60440015f27603c000411de038000180283e0bd1f846ea0872a58500a113da4148a94d24a89, 0x303e0728311c80100381a5320b4e829803602808389014000af8410140280015f28206c000270440080080b346760ecb1a990f7cc0c16106068080dc6b2e04c6cbb9fad74e59ba632068000270440080080b3b13218d004, 0x346e0cc1a33b07658d4c87be6060b011686724d792f70cde1cc9b1334e040e00004e0880100101668cec01054ec71c4bdf303058ecb596346346e35d7026e8b2cfd63272c0d00004e088010010168421f00385b0b8ec014, 0x3026aa2dc8a33008c004298790b6172392f25fa18b753a05c0941968c66e09096b5ea08c004299d2ca4e81702503c231c5d32a659ba8200005e4992347bc8e4dc1212d71014c9d82605dd7b01e00009c1100200202d0843e, 0xa6408cc3988d1d9f17e68a044002994c008008ce9606c50dc9ba340e24e6971022001302990410a61e42d85c8e66db89370661c50119153d2189d02e04a0780110008e4100230400018d23930408d9db626da6f1b9b97, 0x20f06c1500000a41e0d02800041c8c02600041c20819032000209078320940015f082fec120002bf0201180020e438100002be41c2081e03c0021f10918c0452601e000078992348526e09096b5c4046741703a04a078011, 0x43a0901281904c0a0150050560ba0f40106051a10c9c4bc8ed4980a0000c206830000f4e0f8300000b89302e000f4dff82e00057e0582b00001415805000104afbfe0560000295f7fa014003f77720a8000280540a000041, 0x82ea45fc02300c08012a1d0480a00c8260560a802c1e05c0c200c2128d2712f23b5260080010702200800001016008050010008421f00a0e80f80e8e501a585101014b03546a22c184a540d01c03d2c948bf882e01810023, 0xa000138010440c66118b38ad0c0280659e028000411c00180015f26c014000270446e001a3485b0b8010140300107c0e500e0c4070e401e0540902d5320080007407c0747280d2c2881261010049606a8d49648b061295, 0x5269224988e3f60a41d0e200c000a814807e068003f70b80640022a0c0044001b91ca3e24e006342694528111ba064030007ee0bc0c8004540440880020e8fc088004540180300020e1049a806000088188152d2014032cf, 0x4146000280004e004110180083e120a454a6050bd1f846ea0924a721ca961402844f604d4a8e437001c0783101c0544409b4869f801198024a640538a00ad0ce2b873720182300c2af27903811196448920194789500d10c, 0x1ce028000010446164518095a6b40437a018000dccbd6343dcd31ca602028000013ae751cc80b722710c1006000004110270046e0cc0140300107c0e500e0c4070e401e05421806192a8c029d682ae39a1c8a1dc7159d316, 0x1c00000827044014011b8330828ca34330b228034c27140384db0e38c9acd54c800a0000082268675cea39930b2280538c70e07e641aa39c39e5f34901c000008223ae751cc985914c58dccbd014600064ad3a4744d6b63, 0x532324e300e314221a19c50188280100062cc74e780e00009c11001004660029d33a1058e2816137229a19698b0038c200b01ee5dc118a35ae699d19000a0004d98215403c0034391402cc54c81e26a8c13820160022ac57, 0x97ee4cc11b172edcdb8992016000110270041843d3170ce7194cc4c3721f21f0056863c4c0982016e5c0280004409c008020f4c5c339c65325ca261d087c184c29b7914d50cd194693138028000020881399837000802883, 0x8986e43e43e3a0014d5b3d32802ceb9d4732608c2cc89846ddc638739c620d53422e52fa271926569e65697f89f14228c548a61d01f01d1ca034b0a5f4e09306a8d40587e51629552290c7092746a2b4048ce52602400299, 0xc219d8bc3e0f4740e34c2533130dc87c00a6ad9e994016614dbcc8718e1ce71883540240a0180083e072807062390070020000840700e00057c2080e01c000d5b7a9d03d8a08c101c0000082204e0083087a62e19ce3299, 0x1c000009b836f0f9a199401600013822002740d59989eacf58b9c60126ecb6180308d01a8a79012000139980c2014dc873356009c63873b2726643787bf2fa681d20120001387a00b13002800042c780280004409c00802, 0x1e7653580956460a451a4022d25b697e0220001100104e75cea399012616451d067a02c011d956469135806692de2610e7390e325ecf1022000110b599071807800044004e806162f0f83980538c650dcb43718614eccc8, 0x72282a1799485c00e1680300009c110093a00099e80b01c045a198132932c078033b2ac915c2d4d6608bf42e72edb4e342f01600011001004024e833d016038c29d73a803d59006023104cbb6b022000009d73a8e64c2802, 0x258c64048009866ae5eb1a3e604a6e30135a6765248a70e639fa1ce662e30d18120007ce619ab97ac699d1ad33b291c39ce3a2e31b19a9346631cd012000650cbb6b022000110273a0d0cc080f3b2ac915a6b304e5ce3317, 0x680de8040080000041382201219cdc19811010cc29c5414c58061d61212d18ccc83940280000104e088011d001202c019853ae6dcea48a01ec59aa00e732765591a44d6018d1b8c022d24739ad9e32b65e8ff024600051ca, 0x140000480500a0000101001200000808004088c280663871803000004a9c0400004e0880100908619ccc00a686604041d371c148e419416b3206680200009c008090ce66005343303228dc088414c58b4997106c28c21ac, 0x4e6ace80140300107c0e500e0c53ea981c806c062d2008000af9380180001100500402c04803686e24ca2710060000502700a82805800044008138093a67420b01671c0f02188863916cb235161eabe451a216a720c7388, 0x1ca97d380d500e9580600400041c991ab0184716400c0011d05980c00009c110060060103a0e54e0354fca434580f80e8d401a5852602c522a54672932ae5ee4e2083fca48d08a536605c039fa11e01c003f752001c00022, 0x4409c048021365a48bb59008f7cc28516e6e24bb3956e26300200000201405009010008138220165a44d9176ba10cccb05360c722d8513446e8021806a2010000214020100000600600c0000300800c0002701408802074, 0x85000080000200500470e01000004014c580680000610c0600000e0200280500000c4400800000c0400b2d201c00004012029c300600000c0200400002c040882d201002804000004010085a2d0cc280500002005801, 0xc0100130a00400004004c700100000800c0180000a0240600600e00c01373712720bb3950060000180201201c8b80500000c4d8030000881380600a0300680b00800828808300591a8804]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 746529 1218480 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2008 96 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1218480 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
