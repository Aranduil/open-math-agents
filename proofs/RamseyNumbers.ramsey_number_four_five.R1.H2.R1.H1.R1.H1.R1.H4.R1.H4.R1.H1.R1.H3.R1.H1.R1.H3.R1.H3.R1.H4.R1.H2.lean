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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 1581345) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1624864) = true := by decide
private def ptags_0 : List Nat := [0x1d04b0005304b0004b04b0004704b, 0x7104b0005504b0004d04b0002d04b, 0x170630000f0630007404b0006c04b, 0x781630005c0630003c0630001e063, 0x1002d18b1001b18b1804e08b1404e08b, 0xc01b28b0c01728b1c02d18b1c01b18b, 0x1c02d28b1c01b28b1c01728b0c02d28b, 0x1804e38b1802d38b1801b38b1001b38b, 0x49c71000496710005d47101402d48b, 0x5a4710005e271000520710004a0710, 0x5aa710005687100056671000526710, 0x5e28100059e810005d4810005ec710, 0x5688100056681000526810005a4810, 0x554910005ec810005ea810005aa810, 0x5a4910005e2910005609100055a910, 0x5aa910005689100056691000526910, 0x5a4b1000526a10005a4a10005ec910, 0x5aac10005a4c10004dac1000526b10, 0x560e1000526d10005a4d100059ed10, 0x5a501000526f10005a4f10005a0f10, 0x5ed51000569310005ab01000569010, 0x45861800496618005d461800494618, 0x45c618005da6180045a618005d8618, 0x4a0618004606180045e6180049c618, 0x56661800526618005a4618005e2618, 0x494818005ec618005aa61800568618, 0x45c8180055a8180045a81800496818, 0x5e2818005608180045e8180049c818, 0x5688180056681800526818005a4818, 0x454918005ec818005ea818005aa818, 0x49a9180045a918005d6918005d4918, 0x45e9180045c918005da9180051a918, 0x56691800526918005a4918005e2918, 0x496a18005ec918005aa91800568918, 0x5ecb18005a4b18005aaa18005a4a18, 0x49cc180045cc18004dac180045ac18, 0x5a4d180045ed18005aac18005a4c18, 0x460f18005a4e1800460e1800526d18, 0x5a5018005aaf1800526f18005a4f18, 0x569318005ab0180056901800527018, 0x4965200045652000454520005ed518, 0x45e5200045c5200045a52000458520, 0x526520005a4520005e252000460520, 0x5ea520005aa5200056852000566520, 0x4567200049472000454720005ec520, 0x49a7200045a7200045872000496720, 0x5e2720004607200045e7200045c720, 0x5687200056672000526720005a4720, 0x454920005ec720005ea720005aa720, 0x458920004969200045692000594920, 0x45e9200059c9200045c9200045a920, 0x526920005a4920005e292000460920, 0x5ec920005aa9200056892000566920, 0x5a4b20005aaa20005a4a2000496a20, 0x4dac200049ac200045ac2000526b20, 0x45ed20005aac20005a4c200045cc20, 0x5a4f2000460f2000460e20004ded20, 0x569320005ab02000569020005a5020, 0x4566280049462800454628005ed520, 0x45c6280045a6280045862800496628, 0x5a4628005e2628004606280045e628, 0x5aa628005686280056662800526628, 0x4568280059482800494828005ec628, 0x45a828004988280045882800496828, 0x5e2828004608280045e8280045c828, 0x5688280056682800526828005a4828, 0x456a28005ec828005ea828005aa828, 0x526b28005a4b28005a4a2800496a28, 0x5aac28005a4c280045cc280045ac28, 0x460e28005a4d28005e2d280045ed28, 0x5a5028005a4f2800460f28005e2e28, 0x5ed52800569328005ab02800569028, 0x456730005147300049473000454730, 0x45873000516730004d673000496730, 0x45e7300045c7300051a7300045a730, 0x526730005a4730005e273000460730, 0x5ec730005ea7300056873000566730, 0x5d6a3000516a3000496a3000456a30, 0x5e2b30005eaa3000568a30005e2a30, 0x566c30005e2c300045cc300045ac30, 0x5ead30005e2d30005ded300045ed30, 0x460f30005eae30005e2e3000460e30, 0x5ed53000569330005e3030005e2f30, 0x5e2a38005d6a3800496a3800456a38, 0x45cc380045ac38005e2b38005a4a38, 0x5e2d380045ed38005e2c380055cc38, 0x5eae38005e2e3800460e38005ead38, 0x569038005e3038005e2f3800460f38, 0x496a4000456a40005ed53800569338, 0x5a4a40005e2a40005d6a4000516a40, 0x5ecb4000526b40005e2b40005eca40, 0x5e2c400055cc400045cc400045ac40, 0x5e2d400045ed40005ecc40005eac40, 0x460e40005ecd40005ead4000526d40, 0x5e2f4000460f40005eae40005e2e40, 0x56934000569040005e3040005ecf40, 0x5d6a4800516a4800456a48005ed540, 0x5eca48005eaa4800568a48005e2a48, 0x45ac48005eab4800526b48005e2b48, 0x45ed48005e2c480045cc48005dac48, 0x5ecd48005ead4800568d48005e2d48, 0x460f48005eae48005e2e4800460e48, 0x5ed54800569348005e3048005e2f48, 0x568b5000526b50005a4b50005e2b50, 0x569350005ecb50005eab50005aab50, 0x5e2d60005ed55800569358005ed550, 0x568d6000566d6000526d60005a4d60, 0x5e2e60005ecd60005ead60005aad60, 0x5aae6000566e6000526e60005a4e60, 0x5ed56000569360005ece60005eae60, 0x566f6800526f68005a4f68005e2f68, 0x5ecf68005eaf68005aaf6800568f68, 0x5a5070005e3070005ed56800569368, 0x5ab070005690700056707000527070, 0x5ed57000569370005ed070005eb070, 0x56707800527078005a5078005e3078, 0x5ed078005eb078005ab07800569078, 0x5ed58000569380005ed57800569378, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0x9c462010b9462010b1462010a946201, 0xbcc62010b4462010ac462010a446201, 0xa9882010a188201099882010bd06201, 0xbd082010bcc82010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c2010bd0a2010bcca201, 0xbd0c2010bccc2010bc8c2010b44c201, 0xb4e22010aca22010a4a220109ca2201, 0xbcc83010b4c83010bc883010b522201, 0x99ca301091ca3010bd083010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbcca3010b4ca3010bc8a3010ac8a301, 0xb44e3010ac4e3010bd0a3010b50a301, 0xb50e3010bcce3010b4ce3010ac8e301, 0xb5223010b4e23010aca23010bd0e301, 0xb20c4010aa0c4010bd243010bce4301, 0xbccc4010b4cc4010bc8c4010ba0c401, 0xbc904010ac904010bd0c4010b50c401, 0xbd104010b5104010bcd04010b4d0401, 0x9a4e5010924e5010bd244010bce4401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb50e5010bcce5010b4ce5010ac8e501, 0xac925010b4525010ac525010bd0e501, 0xb5125010bcd25010b4d25010bc92501, 0xb5225010b4e25010aca25010bd12501, 0x9a50601092506010bd245010bce4501, 0xba506010b2506010aa506010a250601, 0xbc906010ac906010b4506010ac50601, 0xbd106010b5106010bcd06010b4d0601, 0xbc926010ac926010b4526010ac52601, 0xbd126010b5126010bcd26010b4d2601, 0xbce46010b5226010b4e26010aca2601, 0x9a507010925070108a507010bd24601, 0xba507010b2507010aa507010a250701, 0xb4d07010bc907010ac907010ac50701, 0xb4527010bd107010b5107010bcd0701, 0xbcd27010b4d27010bc927010ac92701, 0xa4a270109ca27010bd127010b512701, 0xbce47010b5227010b4e27010aca2701, 0x9c928010b4528010ac528010bd24701, 0xbcd28010b4d28010bc928010ac92801, 0xa4a280109ca28010bd128010b512801, 0xbce48010b5228010b4e28010aca2801, 0xaca29010a4a290109ca29010bd24801, 0xbd249010bce49010b5229010b4e2901, 0x62c83110828831106a8831106288311, 0x62ca3110728a31106a8a3110628a311, 0x8b1631107b943110735431108b14311, 0x7b145110bc184110bc144110828c411, 0xab565110abd45110ab5451108314511, 0xab54611083146110bc185110bbd8511, 0x9c146110abd461109bd46110b394611, 0xbb144190831441907b144190a3dc611, 0x7b944190ab544190835441907354419, 0xbb9a4190bc184190bbd841908356419, 0x828e5190728e51906a8e5190ac1a419, 0x7b8e5190734e519082ce519062ce519, 0x8354519073545190831451907b14519, 0xbbdc5190bbd85190831651907b94519, 0x62906210ac1a7190831671909c14719, 0x829062107a906210729062106a90621, 0x7ad0621072d062106ad0621062d0621, 0x73506210831062107b10621082d0621, 0x831462107b1462107b9062108350621, 0x7b946210b3546210835462107354621, 0x8356621073566210831662107b16621, 0xbc186210bbd86210b39662107b96621, 0x7b148210bbdc6210bc1a6210bb9a621, 0x7b94821083548210735482108314821, 0x73568210831682107b1682109c14821, 0xbb9a8210bc1882107b9682108356821, 0x6a92729062927290bbdc8210bc1a821, 0x6ad2729062d27290829272907292729, 0x7b12729082d272907ad2729072d2729, 0x7b92729083527290735272908312729, 0x8354729073547290831472907b14729, 0x73567290831672907b1672907b94729, 0xbc187290b41672907b9672908356729, 0x7b149290bbdc7290bc1a7290bb9a729, 0x7b949290ab549290735492908314929, 0x831692907b1692909c149290abd4929, 0xbbd892907b969290835692907356929, 0xbbdc9290bc1a9290bb9a9290bc18929, 0x829283107a928310729283106a92831, 0x82d283107ad2831072d283106ad2831, 0x8352831073528310831283107b12831, 0xb3948310735483107b1483107b92831, 0x73568310831683107b168310b3d4831, 0xabd68310b39683107b9683108356831, 0x73549310831493107b149310b416831, 0xb4149310b39493107b949310b354931, 0x8356931073569310831693107b16931, 0xbc189310b41693107b969310b356931, 0x829283907a9283906a928390bb9a931, 0x7b12839082d283907ad2839072d2839, 0x7b92839083528390735283908312839, 0x8354839073548390831483907b14839, 0x7b168390b41483907b948390b354839, 0x8356839073568390b31683908316839, 0xb4168390abd683907b968390ab56839, 0xbc1a8390bb9a8390bc188390bbd8839, 0x831693907b169390b3549390bbdc839, 0x7b1494107b969390835693907356939, 0x831694107b949410735494108314941, 0x4a9020003a9020835694107356941, 0x4b1020006a902000629020005a902, 0x6b102000631020005b10200053102, 0x6c902000639020005b9020004b902, 0x5a1820004a1820003a1820006d102, 0x4b1820003b1820006a18200062182, 0x6b182000631820005b18200053182, 0x5c182000639820005b9820004b982, 0x4aa02000651820006c98200064982, 0x64a020006aa0200062a020005aa02, 0x64a820006d202000652020006ca02, 0x64b020006d282000652820006ca82, 0x5c3820004c3820006d3020006cb02, 0x3a90a0006cc020006538200064b82, 0x5a90a0005290a0004a90a0004290a, 0x4b10a0003b10a0006a90a0006290a, 0x6b10a0006310a0005b10a0005310a, 0x4a18a0004218a0006d10a0005b90a, 0x6a18a0006218a0005a18a0005218a, 0x6318a0005b18a0005318a0004b18a, 0x6518a0006498a0005c18a0006b18a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x6d20a0006520a00064a0a0006aa0a, 0x6c30a0006d28a0006528a00064a8a, 0x4c38a0006d30a0006cb0a00064b0a, 0x5ba920006cc0a0006538a00064b8a, 0x53b120006d2920006ca920005c292, 0x4c3920006d3120006c3120005bb12, 0x6539200064b920005c39200054392, 0x63a1a0005ba1a0006d4120006cc12, 0x53b1a0006c21a0005c21a0005421a, 0x6c31a0005c31a00063b1a0005bb1a, 0x64b9a0005c39a0005439a0004c39a, 0x542a20006d41a0006cc1a0006539a, 0x5c3a20006caa20006c2a20005c2a2, 0x6d4220006cc22000653a200064ba2, 0x6d42a0006cc2a000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006d4320006cc32000653b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000b40000009c00000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x554000003340000022400000204, 0x594000005740000056c00000564, 0x67c00000674000006640000059c, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xdd400000d0c00000cfc00000cf4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xe9400000e8400000e7c00000e6c, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f4c00000f34, 0xff400000fbc00000fac00000f9c, 0x102c000010240000101400000ffc, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x110c00001104000010b4000010a4, 0x11340000112c0000112400001114, 0x116c00001164000011540000113c, 0x11bc000011a40000119400001184, 0x13440000132c00001324000011c4, 0x139c0000138c000013740000135c, 0x155c000015540000154c00001544, 0x1594000015840000157c00001564, 0x18940000187c00001764000015a4, 0x18e4000018d4000018c4000018ac, 0x19940000198c00001984000018ec, 0x19bc000019b4000019ac000019a4, 0x242c00002424000019e4000019d4, 0x254c0000253c000025340000243c]
private def c_0_0 : List Nat := [0x9a40010f21d107344002004020f66800043c874504cf0001521dcce00080100853876000011df3c62a8018008390ecec80200132a668010020000080200669000800994ed0034cd00069402bb5348018004c700a018d2805, 0x7f4ff1ff0a67f40014c9a93580000285878216c2e85f0c14929133734268cd20c5356194344fc9fc3a8353cd0cc004318670ca19000524a44cda559a73526a8004c2980a5cd4000a45492563365312acd300086d0e083, 0x464428000029b0339152061d1364002684984d26c00000460039a8b9ae2a87990444335c0020c42058883a329ae0000142c3fa780ff2670507fc550f33be8841690a4fa9f119161214000f1a0c05a7fc0042c0ea0d4f31fe, 0x23f37c00002514a0c820843c68301b0bc3d881068cde0004b879a0c9ba000428d240d370000841a28126d80000433a6ccda0002a85e2349b2001254338587808543b3cc7b03aa679aea2941cd050a1d26c904418848b1108, 0x16290d221f423e7ce7003c3b49c9058283b4000011e33be2a858a4348847ced040528a4d392320509b8b082b42e7a4419da0002086783c3b4768000023c677c551f39c13840026750a0b11920a07e214f4ce000048121a44, 0x3c62aa6f9f38773841e040474338ed294527381104e243c874419da0001892b94c4c2980a5ce2000008ed1de3be78c5543d87c2f115a945269c86819b05080d05a6e106480f49f34640ae7000000477cf18aa87b0f85e1fd, 0x3fe0b479a7d4f8980109ea000008efc2c3c10b61742f8613592ec313fa795030121d0800f50283fe0b479a7d4f8984109ea0010b26f0363cd378000028587826f180516a14ed10410a0d9061ec178349034de000008fe9df, 0xc53592ec31215368efcce3cc7b26dcdc9ba985302213d49d539930214000314d64ba428f507130293cf50000050b0f043385b0ba17c309ac97618cda3bf338f31fd9bc93d0fcdb507371429ea140791020321d0804f5828, 0x7e348f84330010b0851ea3cd338f714c8767f519a6706a0c527a4a43e3d12324523e828f5a7507e348f81eb000300159f03d600050a1b438280f500085878001cce3cd33c8521b438280850000050ce161e085b0ba17c30, 0x10b0851ea3cd338f714c8767f4f582805882a6f21f06b3826928306641cfa9eb0008710dc2c99d0ecfecde9c09293503150a1c94183e1a27be6f00006aa141a1083ed3800042c99d0ee694334940d54183320e7d66f000, 0x19d3691a213428588f5800524a466923e0008710dc2c2147a8f34ce8767f4f01ee2987ac798f94ba82c9782c4153792521f4d4936198312089014291f0e48f9150d13d60021643b06b37a6924050a4226f0005068f883cde, 0x8554df3e682a1d82c46699c85a4d0000085524000000a0f23e00000a0e9eb00000a161e085b0ba17c302147a90d1e6877338f58670c47ba6b25d8650c66d2925230d0cda7e4fe7f885000004428f542c3c07ac5523e, 0xc0824ce9be7853f0002147850524d4fd1141383b49a000ef9ee0c20ec004488c31c01d82704e000138304d009c004ce8767b8160f94669f80020a3c29005543c4850ec162334ce3e47a1054a093400002154936210aa, 0x2147ad1f24d9bf07d200f307688544a4d00000a0ec1e4fd1863146a50ea24fec638d71b01890b5107d21046f843089448000050760f27f8c318a354ce8c71b0f0a889bf08237c21844a240046e8daa200028950ea20c0287, 0x8f31e903a1e43a20d038000051c0fea9252266d484718e51ce3a4758ed1de3cc7a40e1c2212211789f53e1614649990a8a141e81c0020f3004203a2524224c07a26141e0012a1304a4980838731e883d078009a618621000, 0x524a4638c7d3fb3423947e17881c142334ce0c506cd14181887c90b4a083c00470524a46681fd2151f63f20705099c18a333361c22128d518940c00621e8929068f841a0000129252266d484703fb1c6394738e91d63b477, 0x6c0d8000021d299d061e33fe2f0b144841495236800402800fea5449493e36cd01a4a0d158324a800120a8523e0491fa291a31b4002549a0905429084a80011fa8320e9500007130293d2900043c8740a21100000885470, 0x7f50020102204400002154830f18bc2691b62427a4f6801008298dc000168374cf1b40000241e339260aa41878c5e44806d338311dd41c3087a2794664bc1b00000483c6724c15478c854d64ba985302114a51b50f9ec, 0x640b51a4df8411be10c2241a001002010640c80000221483c670360ce93038077154a2945a67468600b10bc4d20d80000241e3381b14c8dd361342334ce2f07cc484f49ecf19fd99c584f0a7921204418a4f0c43d107036, 0x9bc83c0021525e985302119bc0007c1051e893e698000c53592946e00000a0ec1e8c318a352878c71ae36071510838829f48411be10c2241e000010362150760f06741a204380773dd1863146a514a2d33cce8c71b0f0a88, 0x2685890541d0c535930a604ba0c00a4ce3d80c00001440818d0321215c050000e815a81908014028002308300600026f21525f3592ec1d0000081b20d3be42944a0c8db0760f18141e0c2671e18dc83a699f446707c9a162, 0x3c482cffc5300083a29c5000000a2844b00000a2d41e00000a258360000d8182210ce530ef82799c784fc20d41f0f479a0c2688cd339099a69192291f0600000143e41e000974dd41937d0680006c429069df51283107a67, 0x8da8853f0003be09e671e13d68f944cdf44307e6ea8900077c13cce3c2774fe8302147ad1f20f89315a1ec4a8af1620f83683d1322dc4d89d13e25c518a534d3f0f34429f8004508a62be2d1de4ce7fe6980021334e2d000, 0x8674e000000a1fcde0009f81810a3d68f9061e351209d07c498ac7f66743d89515e2c1dd3c307c1b41e18534e2645b4f31362944e89713e698000042f144800060428ef82799c774f0a7e512832298f815e7e0ef20d, 0x3c42be7200048c9148fce30009353f03021478905cd31028d09a4d53dc0b67080051258a242793fa0a26a8002151c23e9fd8fc0a103cd30009fa69a401550f21ecdf41f378f9a42414a262043b0589a119ce01e91066aa7e, 0x2c430d3c9de0500c00027e214936718f41f097430c5a06009e731fd99c81ceece09c893272a7f00099c85470524a453fcd040e0a10380049a9f81810a04f338eece49ca884a60613f1398000708da0dd1a27f103394001de, 0x4fc7f61d82c4ce0c54387051aa32732894693814929188466d2823a1e89192281f49a0013d27b2c3398001eb47c7b81d94c83e975210f44fe00013cce3f400126ce34fc0c0850f48b43e133a5d0c29fc1d9fa40f3811a289, 0x4c2981338284fa9f010821000934fe90a3d68fa0fc2048000e6d06184281e110310e0a35462501e89192281f9c20022424d4fc0021e4709b49340010a9c20c0f09fa4fe9361e4488e136818000215384181e13f49fd0524d, 0x50739c00283452345418009ce9261d9fd3f47dc309e91401d0f426a07c0c541ce80007e84283f3d27dc30ce70007ea709303f89701fce10007e92d1fb07d3840024d3faa2670c3d4853787a4409ac97620ce04689a07c90b, 0x528a4d260bc25c8b06822a3de14c199f23ee9287b9f7000008fe83c87b0f8ed28b3c01c0f98404748c84082c4d0a5149a4c4dc2f099961458929360d00667be7480006a0c5354e80010ecfece749241a7403443e9a874831, 0xa1ec3e3c07de1d9f39d537c5e2349d2350ef1f70008d1060879d20000143d87c769459e00e07f41e4e99be7de750bc468670672903ee000ed28b0e08841d9f829894d2f14b9d4000011fd0790f61f1e0080a4040a68, 0x7e81810a512934fec3b0428ce6982c0513826d2324fa9f134243489384a64e72613a0ed106490a284203e0e07a010800004769459e087a1c21f43f8807dd33a4b50b36040a9147666d1d1da000a4620a3b3369547c23b, 0x89916c3844d99e78e2746d89e80100c4b8a28ec6192f3bd359291ec490589191f70009214183249000142a2b1a49200027a4f60a51d800005364fb8002147ad1f1fa04283e2445687b15e2c41f0073820f0618b693038021, 0x89916d46a8c89a6022724f89e3d225c508a4084000213e6900fe90a3ef381492918e31f503cd08e51f818cd35128cd0607051aa31280f448c914831f7000084f9a402147ad1f41f3fa0c11a1f74991262b44a8af1601b41e, 0x3fa8d1284e040e9400027e0427dc184e34688322d4e014334cf12500009026fa4d0008cd339208b538cfb800042428f5a3e3fa7ce0fa403ee530309ec3c68326e8c22691262b27946699d3827a4f712a2c01106d07a36831, 0x8c80c81da540a80a016ce54fa9f0b0a698d31a12acdf3e6150000028cc954000028ca9500047040e7f5280000604293f0213ee935281629aa30d449344f30ecef45625e2843345799e78cf64e04991b92a0210009f810a4d, 0x41f1593cc3d8b04be0fc1e9ac88930a608b67b05e8704907791901440e000139eb47ca0e0fc201e7085109048d508a3646f50aa2000002510a140002799d37cf9a830009413382106042840cd80e01da30c62514a2cfec63, 0x46a2f5038008a67785e8ab46b0f8000214420c21f0a10ec78a720f843e1d8000213dc09e6743e8a73907c1ec87c000184cf0427b813cce214198311ec3f09853001487c00010a672687b8139fd40e0b6672212c4428f5a3e, 0x1e89200020751077c1d88188b119344470e08d40023441820503800042429280543bea2103a0c0a800133821060428f5a3e268588f722104f33816a070ec8c8f9c1f841086114230e109267c2584d09e1f0660c47b214248, 0x4a07ad1f4208420c2114230e109267c258dd0fa1f8004a042810a35490a2013cce87a7cd079f725c0b43b26700042810a35490a2013cce3d68fa0f9f83e6530fb87605a940000212147ad1f1ee0765309a41f4ba8ccfba42, 0x158891110004e6858422220000851085406133e371812149d50c0a010a811250ac9ac04d1301300042810a35490a202a22106e1d8c08302c50fd34a790e04be67cd644494a1f07600042810a352c4921440544420dc3b267, 0x220da0f03106f1322da8d519134c044e49f13c7a44b8a1148098004ce940851eb47d0821082146a921440270a80c110837302801008764668ee114230e109267c258dc77855a4648a04d110290260010b22214092903064, 0x400804a60533f0150000028ec0c0000028e80840010a3d68f8108540271c1492918e3340cdc729a68ccfba7f4740de0fa210c3374098000a80848523549009d441fd4a099c0994c0c33749a4498ad3993d27b4f28ce25458, 0x78101481f70011c0fe8130ec428f50673cc79c2003c520428001e029800e6710a3f08307990a00000a161e085b0ba17c302987e21892e214002381fd8fb1c63947e8e60863a8308ef1e01e05487618506cdd3e61d8001f9, 0x8fa19a3f4718e51cc10c750611de3c03c3ef0f4f99f49bc3e2201f8882920000133ef1c0f01e63d533c01a480cc79c3108210c95c33000400804299e73cc198330008e07f42083c44492000293528a40cda220011c0fec3b, 0x2c43011c27f000985300634d2000410cf40499c0010a8e11f43347e4a0830099fd8e31ca398218ea0c23bc780787dcf5a3e83f08210c2384893e679dd3c3390b141d4a4001201044429400008284a77867a4f00004e381fd, 0x84709127ccf3ba7867210a4a083144a6743c87534a0e1e88985727f4cd0fd3f8000271c0fec7d0cd1fa38c728e60863a8308ef1e01e1f799e774f0ce440280085289442898c08e845260083a499a08c014a6e2c50761f800, 0x8f00f0fb9eb47d07e1042184709127ccf3ba7867210a4a083144a674428790ea6941c3d100a004fe18d120ad1d08d8148bf47099884181456948000138e07f63e8668fd1c6394730431d4184778f00f0fb9eb47d07e10421, 0x3ba941062894a46705825c0c68912d0d1160000cda5a4991c1111fd078801008533b31f6388d21a6778410863c286a3947e0e08750f06344c2f0582341600020e1d93b2001290138e07f63e8668fd1c6394730431d418477, 0x4981c230c6a8451b237a8516000009c708e31f4fe90a0cd1ca3f4730431d4184778f00f1240b00e0885260871a8778330000271c0fec7d0cd1fa38c728e60863a8308ef1e01e1eb47c7dc8541f84108611c2449e8790eccf, 0x5123d103a4249a9200002c0509c50a0000cc04c5842c3d42f0851fd4347e81e0409c47666d1ee1f282c160284e27640014c4ae3e47a4e34783e4002134280b0ec8008582f21d90a0007a8f30bc0007ad1f08183f08030c21, 0x3c0198339f39be81d44ce30267f41e0814987b92c0370e03d14528b48691083248000198ecc3c3c0204099fd078a514999b3f48512420b48691033a4c0e01dced28a20c19c000663b30f0f0081528a4ccdc3d41e3e4f7258, 0x4c414e210c764001df00678cf9a4d2980021e02700619c000663b30f0f043d3fa205078673e90ed002013e737e718f840f168fc2890c20ed2607050ea2945812024000ecc3c3c019d2414c0c27e0338003b30f21ea0f, 0x45c8b47428500004a1e9f350683e71ce44183d144a614c00513f80002533cb141d4ba000090674028002a4dd4764d02a000480a212900002404c414e20c46726b25d4a09621e4489ba188002945273412800002533ceca48, 0x4946048422b0340000101a03400100a0002419809a7f3b3369204e01d28ed061de2c49e497a614c0961088823b200009066026a154441c41d38cf09d93bc34c67a3c3b2000090131e82ad30a603bc844414e24b06720e000, 0x4b806c0a00000406c0d8003c40490601310497533a014000501922b4dc3a014a2446c84483a494943480a0003c40490601310497533a0140019914a6c1d00a51322b4700508401a4946700a0004483a142a214b53400d241, 0x298805000660267b0ec9f43c4949062483c20526d4e01848ed2841d10405000221024830f120140004c0a25033892a711814ba06814a6c46c41c0a0004709b88401a000a15109e202419809a67104050c0a4a33806908a26, 0x402800f31e12403e1061f80284d106a3b0c400009067876789241e103a074001e24901890d1eb47c048339f483e8750f201400198ee94c4a4832718544ba9a40a23b9b43091b0294702b80ea2603a000568f644830800012, 0x3e707e102528428302a0149ac0752793447658897a79028002114238484d00001d02419c312483ce7ad1f43b1f07ce0f866298949060540293587a013478940ce01d0001892401d02419e1d8f89c87b07c00003a04833c3b, 0x5082c900f99c61512c0f419c0000e81302419cfe8140783e42a2581e88f51e1200c40000119c0827b8674705207f41e05400004c090673fa0501e19c528a4ccd81d0000483386602680100c3b29818a67a483ce7ad1f0f8, 0x4340500019b9a2a40409ea43404c000130cc0480a01d9c0104ef81200004c090673fa0501e01d0c53894a2939a20740006219c82c7a062000050090673fa0a00983c058588a62720823d00001d026048339fd0280f138a32, 0x1e86706925946618c57a2502600125266266308672301e80005f931448338000123be19c310413da7e5002011568ec14a0d442198001810340a53623620e0a4000124968cc8486200004a679ff2c47b50a8bd03a000409ea, 0x4d47ce002819d0f21d99e77d011fd435339442353ba7867181d0cc3d055a33338929331331843391b013000049101ed0820c636a8d5181c87a00002404d474e002819d0f21d99e77d0121a99ca211a9dd3c338c0e866, 0x3b4a2858a4348808009800024a51498f43368885843c4a03e41dc464bc97e2394b0e0928fc0353b40d0c01f0454340978000250f0fecce5107ce718f8156880848315023e40024348847c7c00045a8b8680f40007a90d01d, 0x8767b4fc8e90c27b0eea4c4b4284381e28d44ce359f3160080000f62408fc998000249f8fe83c496a44188b050f0f43820f4d0a241000002404d112945273440e8b025f0f21e9fd4a083d44a074d093541870484a1c18a20, 0x4fc7f40999b9a33400e83c4960c5438704d0a35464d5512602732663c60000927e3fa04c1021e43b33cec83c4960c455037508a34390200009f8019e387a2a907a685122a8000124fd0ecf69dd1d2764000124fc04c0e820, 0x10f2380b03c6000090134fc080f1a0d03a838f6a00402764509e21628d061a89476080000124fc7f41e24b5240c45828787a1c107a685128380001204078d3f1fd0268790eccf3b20f1258aa0620dd4328c0e483400012, 0x2607be740d10509cc9980002492cfe9f107c8c0151309d09d414133000048f19ed8767e50020141a1841ea4c4b41c23546b1607d0f98af2667b01e8000247b61d9f90761852625c0e11aa358b05107d0f9a4115e3dcf620d, 0x404cc33a1e43b33cefa023fb338ee9e141a2bc67a331822f50a820000049101ed0620dd46a8c0e48340001204004c0e9e33fa0f41e24b062a1c3822151aa32210613002c12f25f296928fc21f3f50cc999063e48c42982b, 0x3b20000981d0400523847d8fc1c060a2110e1506a1de2660022107618200033ccf26677c09cce3ba04c000673fb33d0ea1e02677d014ce41a784578cf4663045ea15026000339fd99e08009ce03b20f1492919a24cc00013, 0x2605099a9252266c0ec708fb1f83824b3fb34018a8d518601252668e31c860a215129ac141fa3b285841a180564c8fe1de000048fd02002605099a9252266c0ec708fb1f83824b3fb34018a8d518601252661820a8989fb, 0x3e47c80001204004c0a133524a44cd81d8e11f63f0704967f66803151aa30c024a3bc775012031a0815128653bc0000902002605099a9252266c0ec708fb1f83824b3fb34018a8d518601250a00c8815118d040400009020, 0x3b27e80981d0400523847d8fc1c099a4b3faa4948cd0062a31468c1410418f92253f8340299db3b6000091fa04004c0a133524a44cd81d8e11f63f0704967f66803151aa30c024a4cd1c6390c1442a24a59323f68e429a40, 0x8e11f63f0704967f66803151aa30c024a182778509dd3f476c419d93f8770a58d0446284000123b208009814266a494899b03b1c23ec7e0e092cfecd0062a35461804cd1c6390c1442a242982b4124191b9f148076400012, 0x1d24cd4929133692cfecd0062a3546180494998988bf44676400012266080098148e0a4948cd03fa0763ec7e0e11c6390c1442a25258314d60a119a8d518601138a11562c522a4620c2840001204004c0a133524a44cd81d, 0x8e31f4fec728fc1c060a215124cd25a92523340cd83151aa30c0266494284749d93b68dc832392643011281400008009814266a494899b03b1c23ec7e0e030510a4d4808e8ed8000242840981d0400523847d8fc1c060a21, 0x4a241c39a103b8000320f642076c000124407b41b9d90002845810a3d40a109ce62660013ba784f258450800528a4ccd82000083e1ec564c515e2cc6083d1722ec5e8be0740001384a05000020026050098000240500ec70, 0x6205546a8c42407c0a8004fc780f8cda3e50c4fc1fb00000a181f800000a179f20010b6171f10000492f25f3f052cef0000249f907c3d4808d0509fd007338ec8e91867b0eea7a4f7398088378da0f14a2933368c9331db, 0x41e2861e8284804cc01a7a4f68ccee4ce51aa300a9304b266d2081f420210ee8e91a288c0a8000249f8fea0f87a4cc01cce3bc7ee701dc4802841003c4960c543a5b3368fc0a9dd1d2349128150000480982807892d19a5b, 0x9f8fe9610549d90c9e8106281498aa078530000129c09f8fe82007892c18a8702aa266d1fb4d0780fe2333021c0a602c0509a80a8004fd0f541a0f40ea24fe0005133811a2682167ec000124fc7f67002007892c18a87, 0x1d27b0ee9db4a21cc552100060011926620e2a80001202b3813f1fd5133691a2683c07f1269f346420c38287062880ed28a1622a841800486910830aa0009f8fe94c4e885cf402b3d220c502941540f0418004ec864419e8, 0x69f8ef2563ee20c0001202aa253f4e00073691a1ed3e82c4018004fc83e1ea4003b38001a3402a054000125129f8f6a0040230d1d8150000493f1fd9c005441a0f1430f41424026600e731dc99c8c933062078a0818a20, 0x8f51ee3e24b524a4418cd020e0000901316220d3f0038fa054fec3b3ee92d492910620d4cda8790ea061a486865214fc1f23e31fe420c320f206410c300000a4190700000a400c300000c41c4102a9fa1ec409bc2c400012, 0x51c66c0a8000269f8fe81551200e38c7d1062c5200c34182f0f5a3e8e71fa100218431d49a0308ef1e08383c49e00c00013024054588831869f944a404182f0f5a3e8410849a4253fa00e3ec7e8e31cc10c750611de3c479, 0x514a2c1907600000c099f73bc0763ec713fa1c4f39e23d68fa39c7e0ec41410a218ea42c184e38ee90a3c42049f0849a07600004cfb9de8690c80ec713fa7e0f91f13d68fa39c200430863a93406093e3bc781060014828f, 0x2400c0a81d3fb3406183c3be92d2b03788288441cdd02a000094703fb340cda9007892d2b03150f0d058c32442304f01f13f07c8618000e01de690b10000540e9fd3ee0f0ef07688220c3b00087b1026f08300020d43876, 0x4960f0979ea3c0a4c202144bc97ca5a4a49c8800a9800689b0f29f00c6070f222a054411051f621020c0000203807000012006778fd25e4be52cfc83503a87e198760000492f25f3bc52c1aa4a03a0003b2925220540a800, 0x4be9783b24b106204439070ec0010da1c0c641c00012007114fe9f93bc1d9258400788512f25f296929272203f477c0aa9325e78041a6e2609b0199e43de18c0e1e54580ac820aa3ea20c00012007114ef1fa3be7e4fe876, 0x2a7e8ef8763b42048388749620ca62734ea4c03b0000247792fa5e3f27f54a03c49620ca62754e64c0ed0000580a27414c0000492f883106000090033f2978ef01d2967e81a83e43e7bc6888300000c094453bc7e8ef815, 0x3ce824001e84a881c000768d08140007686280c001e8006a21010000067b8fe0003d07a4fd800442932701e90011c00a9e800076a1e1e0506770ed0000061d81d9dc0001d8799da0011143b076000048019f94bc97cef1fd, 0x51621d0da1c0e48580007625c854001e826684c0042c3c678c001dc1022c108a8325e0f4fdce50784bc0000307a0f40000325e4bc000760c2844001e81602c0001e81022040001244083800012496834000138587f418871, 0x4cc865250e9000048990c044a864002093fa8605e10a06a1001e2814300003b012006780f89f23f10c5048153bf376672173d2798f69e730221933a8143000001c2c3c13381b8bc4433750b8000250b0fe90a50e0c525a8a, 0x3fa9f1062203da0f018828524a452b27050f0d058c324daa348318047289d3324a2651f112c7b1a11e511c771ec0c11d1f83e47c639c75042084000124693814827e3fa83074a203da0f018a92522a1c58a6d51a418c0239, 0x607a8851e60507dd39a921860c0004708fa3063f0704420c0002349c0084ce29252266c108000249f8fea349c09f1060e904235125a925233401882850e8cc58a6d51a418c024644e2ac1080002604874a349c0a413f471, 0x8587f4850283d4798f02344e6990ce08707886d0e20b0e42a8608c350292818a534dc4c8608000247e8c08334409b8f782b3e07d80c8c30000080c819000048551fa51a9bd160314a64c815a4a3ec0cc561ef182002381fd, 0x264084001fa154350158e93e07d9250ac0667bc748003f40ac991f649241874800462994830d4000049060214f80c11a9ea858798fd1fd2148d0cdcd210e92c189fe0ee99936a8d20c8e4fb02b1a00000927c04283018235, 0xe40cd402519a418d248343e07d8842320547bcfa819066000019fa066600fa8c31540cc0028d5181c8390009c68f01800046e084108000243046827c042830182358587f4850283d479874a6c0620d540a664940f12da75, 0x3c62f0fd1fc3b478109a15468858f510a3380f10c0870428501820e06682c558340c62f9372391587d41520a4cc0780f0000068b8318000068b41a00002400e161ea3cc7e8fea3421492d1004007821c10a1450286d0e20b, 0x49482c0e204428191018000068910a000006811020003d00700e0002107dc32a0b00000d131f700000d031080000cc33c621863a47b0000ed1907480002409d43a09496a294584106430c000769ba304000033be0cc0012f, 0x40538c558af4cc89cce10541a8680043c43278221a15888864000038787800aa35432000ed1fb3f8a0d0110440682c0042c3c07c4f91f84071a502a5540e7f543a0941a8394528b03c600190331823d81e1fa528a4c101e6, 0x4047ec979fa3b27cc7c4e315e2acf61dd3b68692d0f44b89047ba1a00000c7a0f40010f0f01dc4047f4979fa3e6864fd9d91f02bcf61dd3b6868c0a0d43a67055073420868000124a28740043c3c07710c9fb3b27e8f98f8, 0x2404c01a4b464998311812127fcf11ed0e22f51410900004e2a22c0007a225a2b0001da27a2a0001da26a290007a01b2260007a22c22400000c33066000048ff8bd3da8880019c040880000123da8780043c3c0864fe9dc, 0x9a066c0f8a1051399192660c407c0001200692e6819b03a7f418815076782691fe4cc07c5e1df9ba0dcf481f00004801a8733692cfd02c3be7b9198b125c3cd46a8c042584152393ea07c0f8000068d41d92e06e7a41d800, 0x41f12450c3d26677e671de86319cfc2553e4950f8c6446b1294446206d13226c4e89f12e294500c442458a224f49ed1993015688c688be3d87750306506c00001a8545a8b8f61dd108195082121582c4004e62c4188001fd, 0x3cc830fea1a1431262b2228948913d27b44d07808c4c8b68a62722a457149164550784241b2331628fc579303367b40d81b0007a00d81b000049129ed000904998f53360000925b266000092591620000900303e96c0a9fd, 0x667e833a1a3cc774f0ce3036304fd9d915f14ccd8cf528a4c0ba1002c4210901802c000010180300027181723e8110901602e000f401602c0000101702e00106a333024245ea6a33600009871212000199fa3c338cee867, 0x5040580021a1a6999190304e2888330160302810221015a058001084240600c0000ce881332320609c5110664a0058fe9db0361d50728206206c00266302874550734201d4004e33b62ae298864cc1d50e8aa0e68400d800, 0xc60d122a461582a80000350a06c0020c2c486833a014008780b01817a834609fb3029a8849e287c2ae718180002851da22030000339fd02c33c1e21e02c000199fa0ce7f5102664640c138a220cc9400d9ec02c838ec831, 0x68a1030000667e90602d03006cee9ec1545885799b41a6051390920a788ff0000667e90602d03006ceea1e2c48684319c3c4214cd8000c60d069a3f0329050908510a000318341e821120a1015834c002320ea76c57800, 0x3d87750206406c00001a212c4001060673fa0cd069ff8da0c519a8c51a2ad22a4620c418000340c62f8168004180ccfd16205a0610d01b1547b0ee9fe40c4250699b4cc8c9091db43a060000769ae8480010920a78884800, 0x7ed069810667e8841f71ea194589ec4941885080000736c310009c64801b000030830198671421893d27b0220b40b10606c0b4000333f419cfea0d434878ec9ff0625894628d1826013d27b06c998589302667b4690be, 0x2494c5f0000a80f14a2931e8284000334180b50a9fb3b206106a338da6040c9091560d80c800006a151383600083016a153f6834c08184660ccec9fa06c915232423c22840ca044281907a9ec4944cc5f01900000e6e0be, 0xce670698854b47cced8750009b10e9310c40000ca0c05a854fd81817c348a5a660406701000006676433a1a0ea0807a0cf41a2c4c081f1081890fa4126681108065158420100001a621458c5310c3d0000be4dc4c869000, 0x38420fb8650380000c8334180b50a9fb3b2190a5a043ee070320000261c4388003021c5408710000650602d42a060199fa0ce7f40da273d8774509090400c83126610c1d4f10200000ccfd01b3ba7b00ca0c05a854fd9d9, 0x307e8339e63c23e03301a528a4cb081746c05c0001906683016a153f67640c1fa0ce0800b0ab19f14d1024a0e2348310320a8a514981c3ba7843206546c070000031841940000319c1900001906683016a153f676432214, 0x1541d4f601c0c41900020c05a854fd981032060199fa0a80585781b3ba188000d20c46002a0003b80cc850200007690c8c105a068000333f419cf31dd3c28080bce302e00019a0c05a854fd9d90362ae2981919e0580e181, 0x67a07c884000780fa0650ca000098821040010581a0e2838199fa032190678ab4400c03a8004160640b9fc04e7ececa183020dc0e06515538e298cf4782183880004009cfe92f404064fd21e0c833c55a200601940001b, 0x1e8000f5a3e1a6000428ce1a40003b42019c000428c11840003b4211820005793417c001058858900b4fea1315e0021e08510a000f00843fa4bc428004160ccfd0170321d6298861040c00e0623d806c339e00ca21042000, 0x282f8610d21a70b0fe8f40367ecfe0f83f48347c9e63d8284831e72122187a000416188848004160708300015e214380f90001c05e07000000c308700007ad1f41f84108430c224421c03080003660504a271f0001058aa, 0x300000010b4168000010a3146002568d29103d0d41b0798480003be7887347a000911226454b69172c2578d20012da56ca618470dd39cd1840024bb8c7386a0610000282f8610d21a70b0fe8f403407906a091f08185f000]
private def c_0_1 : List Nat := [0x69e784f13043ba0003b1293c40003b0ef3c2000f4190320000eeb523ba000f19fd25e781098f1258c18ee8000ec4b0960000ec3c4788003c67f4979e0426604cdb053b60003b0f03360003b12b3020003b13c278000f4189, 0x1e400105c9724078cfe92f3c084c5e1fa3f88551a1802792da531e631cc1d9212d1dcd38f38000ec3b8770000ec4b4968003d0638c70003d0654f300041725c901e33fa4bcf02131787e8fe2154686009e4ad94c76cee990, 0x42dc5b8000042985300010b2b65b1ed92e6408a91a64c7cc001e83307b40008515e28c5a1dd3ce00105c9724078cfe92f3c084c5e1fa3f88551a1802792da531dd3cc638f38f269c3b8943033ba0003b1282500003b0f2, 0x15f2998b3122a8818000af95b2d8f6c9732055caeb7a404000428af3e725e569903e92d8f6b0764c57c5d92d2ba784889f76246a05b1283fc7fc000035d87f80000216c2d8000035dc7dc000021762ec000a616ec10fa000, 0x96d2b65349760c7fcab95d3cc63983b236f0460889546288080008515f2da56ca692ec9d8311822455caeb23626630aa3793fe000f418c3180005788596d2b6534973207b4f99ff2308098b2062b455088b7864a638f9800, 0x94d25cff915234819bd95a17256d8a8b72b0850ff800006bb50a0000042e45c80010a2bccd98160a8480008515e809034b695a46a4b91594cc1d9315a318c51bb953420000428af96d2b48d49722a55caeb1540c000428af, 0x10b2da56ca61462d0f381a4187cd0111a420448ff9e631cc910300010a2be532103367cd0120696d2b48d49722adecff95a3c4c54ff80010a2be5b4ad3e68088d49722b299081e6424c14ff95a3c4c550800010a2be5b4ad, 0x442000f40c8190000010c8190000f40cc198000010cc1980003b13d27a0003b14128200042cb695ac907734d69c5210e8000ec520a40000ec4910d0004162165b4ad94c7750101a418469081ff224798c732442000057a0b, 0x6a43b89e8f164628d132e81c4888000021c4388004a692e4f512ae744c0003b13e44a000f40c9448000010c91920025b4ad94d25da79e12824f5a934e198321728a3444c948c22200125d1098c69cc9077222000d3d931e1, 0x5ccd3c9f0c90000086d0da000214578a316876ced8000ec519138003d0334668000043346680015e2151112b4440025349744ad38c63501e04ac000761e03c0004882564a4780ef6143c0004b695b29a4ba22318890c834e, 0x19b2b64b9e73b6324ca941330000f419532a0025b4ad94c654cc35232a000428af4172da4b9203c61c0fd1fc2788551a1804443365319b30289ced8c93c27889f3193b60003b14327c000f4076192324004a692eba06d0c9, 0x146639a73231dc3c0000af10a8410d4b694d25d0e98c31c28d108c91e00003b1451920010588515f25c904b695b299110cd3da661061521e032451a1232a3c496306146000428af95b25ca093d6a4d347818c1e00025b222, 0x3b6000010ca194000a29981466600008515f2b65b0f03db25cc84a61e44b464b07442868cc00015e82c784972404f10d1f33ba830a280015f2da56ca6420868781e614652064b521e00005788542086a5b4ad94c3c07911a, 0x12da534973b6798c719869c775132243300025318e3b72da56c97290325748cc1c0d3513198000008700e00001d87614500081a5b4ad94d25c781903da330a29983b6638ee948192ba47800092ed41a713d3ba000f40ca, 0x5ceb586e8e22e65b5a12f72f07cc000021ba3740008514c784802d63ce000f40c6330000010c618c000578858d28152aa078c480c748f000021457cb695b29a4ba061e0514cc0a31e44b4a40c932ad48c834f3c2789858a3, 0x2d4548cc2243207cc9ea065d2b5c540ba2025e0b730c6d25510800010a2be56ca61ba29c5cae51502e9862060000085d0ba000008540a8000008538a700082c57ca696c3265694892e48051980468854fd9fc04e3c0b5198, 0x4162bc42ca696c324968f292e28ccc1203008d10a9fc04e3c0fd96a3cec2d091e216e29d73a1200021457a0b96c4b47923494d25d85958654cace1a1200082c428af94d2d864cad2904b64b9201466011a2153f67f0138f0, 0x2406011a2153f809c781fb2d479e5b4ad94c521082123da874538b940cc289e8b73e67cc0020b10a2be56cb6420848f6ca619252096c9724028cc023442a7ecfe0271e05a8a91985d2b5c540ba2025e0b730c6d25510e800, 0x2406011a2153f809c781fb2d479ca94b694c894942265ae8905b9012f05b9853692b48400020b15f25c900a33008d10a9fb3f809c7816a2a46625b4ad94c374710b95ccb65129782f6db9a112c4200010588515f25c51998, 0x4162be5349724028cc023442a7ecfe0271e05a8cc21243a7cca94b695a5049636e2f65cda0a210006045cad743a001058af4207ce4b9201466011a2153f67f0138f02d52da531782dccfd09000416214579f342125c51998, 0x2a68480049767ed049ea1000082c57c9724028cc023442a7ecfe0271e05a8a919896d2b65321243a884f997b5b0db85d1f300082c57ca692e48051980468854fd9fc04e3c0b5198424875081f32a4cfcb6b416d6788f9800, 0x3e663a5b1e692e48051980468854fd9fc04e3c0b519895a5e0b72122e68856cb3f1764a1aea120002be5b4ad25a521aeb3e2508840020b15f29a4b9201466011a2153f809c7816e96c5e0f998e3cc7ecb51524204b5aeb6c, 0x62cbe053a1200082c57c9724028cc023442a7ecfe0271e05a8cc4a6424874f99f300082c57ca63e676e4b9201466011a2153f67f0138f02d4548cc4b695ab5c64a212f65cda0b6b3c47cc000af5f4db85d22100082c57ca6, 0x95abe8700ba5f0da0b6a2100082c578853e65164b9201466011a2153f67f0138f02d4548cc4ad94c849b72212ae29d8a36b2008480020b15e214f994592e48051980468854fd9fc04e3c0b51523312b6531022e6dacab8b7, 0x1e0848bc1013e6514fd96a2a42dc5336c628569108004162be4b9201466011a2153f67f0138f02d4548cc4b695b2990915a172884bd9736d8be05ba1200082c57ca64245505cc9724028cc023442a7ecfe0271e05a8a9198, 0x92f2b4900a33008d10a9fc04e3c11097394c848b71fb2d4548ab9536d08880020b15f29a4b9201466011a2153f809c782122dd2d8bc1fb2d4548cc2215f22edb4b6c2a68840020b10a2be5b4a692e48051980468854fe027, 0x1184780f000088663cc933e67c004c7990884004cd3e730e624c57cb318d1bb5424002604c23e60010588515f25c904b694c28cc023442a548fd9fc04e3c0b51f328a848809782dc88480222628568aa369146001058af, 0x4688e0000af42a8d8000af2a68c4004ad96c8a11522b45d29914a215b4331b033531c8c00022c45ab691700015e2e91680015e4b11600015e4a11580015e2d91500015e551148001e05ed1400010a3c081a220003c0bc221, 0x82c16040000048201fa0582b11ba731a04c52da752640b00000385877c5e03543e9286883e3de4c4000033f4584152394ea7bcfa83f1587c0560004160841e0000247f410a814949981e02c2c24c53aa5903e0840020b, 0x76a68df3006008598b2a8d2640025f19d2620000d21121478cfe81e41a3e51b0354120f0204e806c8ad154a64532da56a2844230a668a397c7ce61c97240d9859af05a03309c1226c0b99239e631c31da70d00001d8a48ac, 0x34844851e33fa079068f946c0d50483c0813a01b14c4568aa5322996d2b51422114630a4b92097c848cfbb5346f9a669f39863409936e24c2d56a8d000049c0f8b14e6498930002669d49392700028c614972404c50919f, 0x42278c7ca382147f40f20d4120d41e0360813a0560d01c6388b299d46e5a5b32f0166340000035fc8dc001e832c674004b624e33656a2844529910c976c0641af30b292594000851e0400a480015e2ec9380000438c71800, 0x82c1823f0012d8938cd94c8a64ba31444884c618e6bcc2ca4a3d00082e29a3c0002bcab23a00082c0ca3900082d062370003c0bf1650012da56a302908a11522b45d29914c9746288451cbe1844810919f76b3340d236, 0x2bcaba2e0012da56a28445299108a397c30a4b92042467ddaccd4528a915a2e460520681fb3f8594139fa3b23e40ba374721d51d23c3fc218410cd1c649d1ea3f6a8418c410968e7b12b81b1d6359812f029e599b70d0, 0x1a12da56a2894c885ae36031c910000d096d2b51422294c8864ba2c45a8b91823d4808956f1db482ce4c830a6bc5252180010a29d2080015e6045cade48000042cb695ab68640a566ac24f6a3d000008528a50002bcaea30, 0x99a1a12b85595a19e34a054aa81c74c620347ed682f00b05f03724e49c00001aba49c0003b0580b000009889112000098680d0000098550aa00131c2b49a002144298549300001384e9280001384c9240048891322924000, 0x49a30a668684ae154448da16f2b4700678d28152aa071d31880d1fb41834a440f4262ed4cfa122a45a92716d2dcdacc08b95a49380020b0321d62988202e218180333f4070311ec0360b4420d319c3049a249494931268c2, 0x95a3806924891923433c6940a955038e98c4068fdc882e06a0d82d05e093c9ea252f8408b986e676b3036a5100004c3686d001239fda4f00082c0c8758a62080b8860600ccfd01c0c47b00d82d10834c670c12689252524c, 0x10834c670c12689252524c49a19e34a054aa81c74c624ae068fdc880aa1a1271704a2b417819b2024f4b9b3b49c001058190eb14c4101710c0c0199fa038188f601b05a210698ce1824d124a4a498934614cd0d095c2a8da, 0x40e3a6312571a5220cd8a7230405290eb5902604b2b84a4000614cd95a34a442d25c83e82f2c8570259290000ec1782f0001b52b47008d126ac92880041636a568e01853340c8758a62080b8860600ccfd01c0c47b00d82d, 0x1a5220478960b81b159ad21c4958000760b8170000d2910b1c47896566b2054a53000008548a900082d2725110829a568e01853340c8758a62080b8860600ccfd01c0c47b00d82d1a6338609344929292624d0cf1a502a55, 0x1d82f85f0001d82d05a00082c614cd95a0643ac5310405c430300667e80e0623d806c168841a6338609344929292624d0cf1a502a5540e3a6312579103805b8da14c93928a524a63ac7d2565866045cae457017927000, 0x152b21631114a2000f407f0fe002568d291017d288960b8b842d14156cb907185f00034a442b54a2168498c9570b8871a51000b855a85a4a2000694881c437528ab60beb897013d0be002440dd1a43884685a566b882fa51, 0x8c405c0c8758a6218410300381892b8d291017c7587b11aad4710dd14ead92989822ab242f80095b2204689311e2a162ac9224234002b8564374478001a5220478960b81b03fa510b41a83db370f6000f407b0f6000692b6, 0x82cee0273fa4bc168841a633860c221503c4812d30d4001059dc04e7f49782d10834c670c1844168352d10b4001059dc04e7f49782d10834c670c184466c539015a41ec0020b49c30a66cad0ce0b634a05108955038e9, 0x96a01928bb57d2ee4cfa522e222109156370ae4a916a6d43602f000026220440007eafd8dba520003d074c9794c6a0d83cc4a2001c70931d2000dc3f47e66dc498003d01e03c000024cf4478003d0200400003d000d1a88d, 0x1723756215e2582e9662df360160772cb0b0001059dc04e7f4978190eb14c4101710c0c0168841a6338609340289252524c49a30a668680381892b8551132b61101a0e2838fd81811a1b8400980bcb4c47b2f1c626c72078, 0x10834c670c126805124a4a498934614cd0be1a00e0624ae155274ad844068fd88d910160370802b65e5622f21745cd6985800082d660803722000000357820000488258505622e13021b80020b95a770139fd25e2101688d, 0x844068fd87149c17c448550d01ec2d06a0bc1604b05c0d81fc372d265c2005c8e20f1239e38064a2ed44419f572848b508f028000cc0b46b223c0001312e200000126781b80020b3b809cfe92f0321d62988202e2181802d, 0x29e98d870fa0be00009c380bc00009c370b8000f44360b4000f44350b00003b4320aa001058d29112b6574b19652d12448c91a30a669dc04e7f4978190eb14c4101710c0c0168841a6338609340289252524c49a07031257, 0x46e3425b4ad45088a532213e730c718e224ebd0b33685f453c5aa630be3e83406a6228f43606e0002147886c0002147706a000214890680002147820b8587f4f89f23f01542c05a0b817a1c8c299b25c9021803c839060cf, 0x1000011f8c299a28e5f1f398725c3d8fa5c498c6d0b55ec1fc0020b0603ac7d2470f60025b4ad45129910af05e83743c00092e30a668a397c4810919f76a7ecfe1d93f409c7c8174721d51e0861048fc831093d806c6b014, 0x10a4544c0000f12da56a2894c884614cd1472f8f9cc392e3686eafa5bc2d4422254c6cf87d13612cb884b80010a2bc478960001d84788f0003bc94b0f11e0004299b1080024bcad2821b0900c294c599b414f0fec3588868, 0xdc30a668a397d25c9021233eed4fd9fc3b27e8138f902e8e43aa3c10c2091f9062127b00d8d64ae8dc684b695a8a2532213e730c3c166100da0a78975b41a89ea250feb79a130d4824d84c2e261e26c3700015e2dc4d800, 0x15e2e45a00015e6044b8001a12da56a2894c88451cbe18525c9021233eed5220cc0dc0691b2113c63e51c10a3fa1fc0f20d4120d41e0360813a0401696eadc4d806e0003425b4ad45030a66b610f02cc400003d06643f800, 0x30a668a397c7ce61964264200000be1472f861497240848cfbb599a1e0400d641c8781d8ef8580ccfe1fd1f28da740f10f00013ea7c2c23c4000af1de3bc0007642e3bc000af0760ec000763d00ec1d80015e56869800, 0x22a3549481441a83a1605f19e7f49a2204e2079858f103426cab1612d00005795b2c200042a0b15e7f0139fa0e0830f1158428558000852224d0000af18525c90131146848cfbb599a5a4b41624d6854948006d0be85a915, 0x2c27ecc40d92d018c000f02e85a00020b654364004a61692da56a284422017d16806818c000a318525c9013142467dda9a37cc0d0318d90680025b4a64432b5140b4100be8683683db25cc80971a6888614cd1472f8f9cc3, 0x92e0691b9fb2c25a10a0d90002fa530b412f2d8698d095a8a1112211472f861497240848cfbb599a7ce61a400d85043c0800c6da17d1156b83549498c31c05106a0e66f0b02f8cf2927f43422045e98d3881e1f43c40d320, 0x94c88451cbe18525c9021233eed66686e12e2d0318cc1c0d70c618e6725056e0d93c64547c90a3fa7e80f1fc41a8d85620906a8e01e171080dc6741696c2dfc599845c2d3c9c0630007a0c7971000214581150012985a097, 0xf00025b4ad451299108d048618ca40c90f0331ae33931c18c000be94d2d9218631932b4a406e1a08a11122118533451cbe3e730e4b87847ab784006a1bada17b0d516a0509485f41a1e0000af25a1b8000be1a12da56a28, 0x3c8343821506a8241082c9d00d97936316685c0008515e82c614972404c451a1233eed66681a422854f18703d4428fe81e41a8241a94c0428cc1610e41538ccc80010a2a0cc0003b62d1b018f000214780fe1a00007816d, 0x3fc90c000f02e09240049795a330cc0631a129a5b22145025db018e6108c44218f1c01e051cbe1844810919f76b3351b19942e89d1c31c486620dca0d4885a521800006bf122000416c6d218004162bc4281a422428f19fd, 0xc63403c4b6445299108a397c3089021233eed6669fb3f8595248273f4765260f91ac8e5790cf310671a331c0f61ec0020b652930000af3c4928004ad3312d8718cc0c6341144a6442325128976c06398422a4867ecb2a49, 0xf12da56a2894c884660e031e90c3dadc2821ec004ad92e380cc0cc0c63403c4b6451299108a397c3089021233eed666b393b6798c72dc6104f5252290f68d8cca1727c8e18e19d310911069690f60005f4ad92e380cc0cc, 0x97c30a4b92042467ddaccd3e730cce1414949016f0844867ecfe0273f47647c8d602e8dd1c875478bd0678861008fdb72fa29e2d587a631f490c004a610925d2519c46c4f913a4348600105b19486000429e13380024b863, 0x919236669f39867ecfe24904e7e8ec8f91ac05d1ba390ea8f17a0cf10c2244023f6dcbe88314f16a42531a571f4c455f8980bac3e474ac48901e033f57ec6a82e80015e561220000261742e80017c1ee5b4ad451299108a3, 0x1472f8f9cc34801740d23642278c7c90a3fa0790683d06a0f0204e8102201b72fa16a174000be6ccbd0598810008241888107a0f4000be94d2d91087b95a8a16f08448018e4bca79512a6554ab1472f86112042467ddaa48, 0x1a125c3c228445299108c299a28e5f1f39864804036e5f43545a8142530b106a0e3fa33c0f26345e0691b8fa3f653cb2a49622c34422314548ad6e1fe4488e4669276161740008514c8e4000be0f72da56a2894c884614cd, 0x125c3187896c88a532214860ec698975b88904da3966ec2cf303b0002f83dcb695a8a2532211472f861497240848cfbb599a1757a0811ac8390f03b1df0b0199fc3fa3e51b4e81e20ec000be96d2b42e9480d890c3d863, 0x2143c6740ef0007f0388273f43e44080010a1043d8003d00c820800006048f702799c7a51a8bc41841143a09496a29458410640c8004a696c8864b8630f12b51403b31e640ed8b46bc9299b8c91363891b2443f67dcb285d, 0x95a8a2532211472f86112042467ddaccd07676c710b431e640f6b5e49426d9b8c90ba2351c2378581ec3f9fd44edd40f20d2d23bdb30b35c4df89c1842080ec000af10a4ac82000102068779e33fa3bc0001a46c844f18f9, 0x270630c824740cd346392b00082d8c12b0007a0c89040002f80d1e33fa3e50890a03c834a60ef94d2b41da2d96c8a110a2c48125d170630f028c6112097c848cfbb5346f9a669f3986dac930b55b0174000be92e18c3c4b6, 0xba4c9b18b35e876daf22432041095b396e689c2e80017c069089e33fa07906a091de8da534ad0768b65b2284428b12023092e8b8318d00f088851cbe1844810919f76b334f9cc32ca924b492b6c685d158b33b6b4daf122, 0x4ae30a668a397d25c9021233eed46b4a695a0ed16cb64508851624045c18c3c1f39864ac4036b16a4956c12b000d8d699222560005f4a695a0ed16cb64508851624092e8b8318781853340d23642278d1c1fd03c83477a09, 0x102836534ad0768b65b2284428b12023045c18c680784442002fb6b4980025683b0ba7f0139fa1f28dcc78633f692516a2c4548ad0324300000d75a060002bcaf18f0002f82e88141a7ecfe1d919e880139fa1f28fc83109, 0x99a28e5f1f398725c904b695b29910a2245018c3c0d00768b116a2e4609002e9fb3f8204139fa3b28347c8cf46e8811f92b4c690d2636329edad898fd0760005f24325725c614cd1472f89021233eed42e9fb3f87646b014, 0x5b632052b0866c7b42e80010b2da534975ba890533386147989580015e1765b4ad94c5e0bdb6b6d06045c92c174b783180015e2165b4ad94d25c801736d04b05d15d6d25e081a4047a8956f1db14ece5851900ba0005f0c2, 0x468854ac1fb6aa5e5140001e02165b4ad2903c85410247a888004b694c798c735d31c000578bb25ab75108001e02be5b4970bada4f10b71764b56e8630002bc42cb695b29a4b85d0c6da4ad0bb25a575b5b682024089593d, 0x76b334f9cc35f2b74792401dc0d06a8b5028bcc2fa0d4125a4b126b42a90c0008515e82c784a696c3265694831d25cab901444c30c81ed198d74642280fe5c503215294c6db91794800003b14a294001058af1e125cf14a6, 0xbe154000af96d25c668bb6bad7cc624d000214780af96d29a4b9e216e884c724319a38854b5d318ce064a404503b8b8a4c3f6104bc95842890c000af416854a5318498000428af96d25cf10b744218c6112026228d0919f, 0x94c4065b4970c690d268554483685330a31c4b495adb27a160000f04162bc428c299b25c901311467ce61cb65f20d06a8b5028bce161f13fa7c8fc0550b01682e05e8724a506a0e03c33d0626329e3e98788f2224ac79221, 0x76b334fd9fc2cc09cfd1d95e61c06b0170321d40d8aa8a67b00e0860c4178000af1e02142d4b695b29a4b92d2ba8849eadb190cd8f69e6618d708105c00021457cb692e8905b8da14cc28c712d256b6c9e85a0003c0428af, 0x176935ae98e3c42dcc6338192901140ee2e2930fd8412f25610a0410003c0428af416162531011853342d05c0bc06908a153c61c0851fd03c835048350420d8164e8264bcdb10b30b0000428af41630a4b92026228d0919f, 0xb400179b641662a8000035fa23c000af1e02165b4ad94d25cf11575ba3256e33714e641b030c204168000410b018c2a8550002be5b4a692e334710bb49ad74f10b7318ce16e0c90b0000428f015f2da534970b0334710a9, 0x334000578854161042c4b694d25c6e8a70b81542d05e3c24f50a93e5b63c8a531a252000428af416104c70580b4d78614cd92e4825b4a65ba3256e0a70aa1780d21142a528f18702148d0fe90403c23d069661f02a878ce8, 0x92e480988a342467ddaccd96d2980d21527c78cfe81e41a85cb4b7311e70c2e00010a2bd058410b030a66c972412d82e05531c1682f35e0348450a93e31878c3810a468d74fe99a03c23d069661f02a878ce80aa000f419a, 0x4162bc428410b030a66c972404c4519f39872da56ca6252154cd918224b70a085c3f67f02f0273f476431af80e00d06a8b54180640c07102c33c0a2f329e88117a630be0707d12d2ba1510830d4ae4d8542e40a8000578c2, 0x1c12da5315a2824f56d2db1e41550a93e294c682d00015e3c24b8da95a382530b93027ecbe05440c6c02a800006bbc2a00015f2da534970821602a22416e369af1e631c4b59c2db27a104000af96d25c2a1e24421682a000, 0x1e2000428af41725c530da16f2b4704b694c5686112026228d0919f76b3356d8f22908f42a81a422854a51e30e04298d1fd3500785420d4120d47c169042d897882c1673a02a800006bec5400010a2bd05c9714c3685bcad, 0x60070311ec0363580a2f12cc18d7b94f16a98c2f8fa234c79869882bccb02a80010a2bd058c292e480988a342467ddaccd96c06908a151e278c3810a4687f4cd01e150835048351f05a410b625e20b059ce81500003b13f, 0x670930a51116e4c78b49846c4d3c599385a2160000f010a2bd05cb694c104ad18e30230a4b92026228d0919f76b334f9cc395a8905b8da14cd7d269ed0b4cdc808551dc2a0fd9fc2f209cfd1d90e005d060190eb14c43082, 0xb0168990635f22d42c0005e6d885985a00082c578f010a30a6681a3c67f40f0704224290694c46725c90131146848cfbb53d48541aa090420b1054e321d3a01b2340ab2da530412b4638c08cd1529342c35d3c4404c6171, 0x2b430a6692026228cf9cc33f67f0bc8273f48503820c03256126add0bc3c831af929e0d06a8b56c80502f83400021457a0b0ab2da530412b430a66c972404c4519f398606908a153c61c0851fd03c835048350420d8164e8, 0x94c1045c98196c56a56add5b6840f09413c432052936620d757211a3da2e9840340002bc4285596d2982095a92e3b89e8341e21696e8cd6bace0c60340002147924c0b40007820b15e216530411726042ac9727ab70774b6, 0x1ac050ab24d0bcbcc1a0635f23c8a78b50be98c888fa6200d00020b10a2bc2c1fc04e7e8380190eb14c4101710c0c02a8c299b25c90131146848cfbb53f67640e0623d806c6b2f30bc18cf9cc35f22d5318fa41853d2b834, 0x42a0841c99252d01c2c03900004c3e05800000e19855000214548f25b6104000af416214614972404c451a1233eed6669f39872da530412b46045c8550b07ecfe0273f4764380174180643a95b8a621841030038188f601b, 0x3e730e5b14e166db0990aa5a03342b1226be91c1c9334ea48c1c8003c67f4978bc3f47f0ed10a03c834188353c084d0a82107e7942aa343d44111203956e1603ec07072000f19fd25e2f0fd1fc3b44280f20d0620d4f0213, 0x6a8241082c9d00d8a60a318448098a1233eed4d1be699a7ce618a6072d909936c24c2d4f383900082c428af0684a05b4972a60690890a3c67f40f20d0e08541aa090420b27403629830890131146848cfbb599a10803004, 0x4661600008515e82c1a12816d25ca98c22404c451a1233eed6669f39867ecfe1692cc09cfd20d6d81c00b8758a6218410300383e83126348e7b09281b5aa2d41f8004162bc428f092e0d0a981a422428f19fd03c83438215, 0x146848cfbb599a7ce61cb63f67f0139fa3b21c00ba0c0321d4a7c536d8c54430820bc598180cd1fad7d23a63318489bead018a1780008515f25c1a153184480988a342467ddab646200fc0d2113c61c0851fd03c834a60fb, 0x684a05b4972a630a6692026228cf9cc396d2b42c05e0348450a9e30e07a8851fd03c835048350420d8164e841453859ce36d8c5452132154b40668e3270d7d7298c290cd82f00010a2bd058580684a05b4972a630890131, 0x92e7885ba210c600057cb60682d8940410722ec96adb0720010588515e0e41a0b692e54c0d21121478cfe81e41a1c10a835412084164e806c30a6692026228cf9cc396c1602f14e166891b635f2643357883900021457a0b, 0x25a2ee5315a0725b80d2113d4428f187042a7f40f20d06a8241082c41538e740361853364b92026228cf9cc329c2cdb5ae02644e0912f35cc91d120a418e7d03e80015f2d896ca692e4f512a21448cdd9c1e60f800057cb6, 0x17618c3e07d1b43751085c0b8001058851e02be5b12d177298ad0392dc0690890a3c67f40f20d0e08541aa090420b27403629828c614972404c50919f76a68df34cd3e730c3eb63264dac930b55b21f40020b1e021457cb6, 0x30885d92132148be03e80010a3c05785c0723fa5316e96d25cf10b72a6168668e20fab70c60c96701680008519a2a58487d000214578f092e54c5b9e20b80e47f4b65ba5282d17035023c2d0001e02be530392dd2da4b95a, 0x9d00d8614cd92e480988a33e730c551326d8be45a87d00082c7808515e1682e0391fd298b701a4227a8851e30e0854fe81e41a0d50482105882a71836468664614cd92e480988a33e730e5b0cd1c42a5af98c4481f58e954, 0x2cd18543b7e3fa2a8c41514968cd0483120a42cf5a0040338d1f23b4850821142117a0024bb9f71e6b45500095ae0c5400017a878ec8283b87f61d08f00082c578850fa1682e01a422428f19fd03c8343821506a8241082c, 0x166b49a5166308e041b80041f1213d27b87a7f5098334180dc0881100042cb620920a7ac469dc48a91a71a3e29e09c1ba4219c801009e11828ee111e22d4c11f2be6220304001e80241d89880676925c05b9e71c625c096a, 0x6bc6059b93e6e85a408b640220009880676823d06811308601bf1f32d330e623b598a67e63011000835c096c2cccdc988a817a505a948800ced059a332163054396a7caf98cf804022789af0b95a40dc9c1374c204400122, 0x9d00d8cc8c299a480988a33e730e5b0b62501058814e62a2917b2f71c60dc0020b10a3c05781a422428f19fd03c8343821506a8241082c9d00d91a0c292e480988a342467ddacb695b2981c96e0b81683ea246be7b4f319a, 0x3c67f40f20d0e08541aa090420b274036298664518c22404c50919f76a68df34cd3e730e5b0376d2498a70b56202a4792d906e001058851e02be4b8112db2b4b9900034844f510a3c61c10a9fd03c8341aa090420b1054e3, 0x1e082c428af1853340d21121478cfe81e41a1c10a835412084164e806d25c0896d6c42ccc74ad2e68d0cc92096d298548f223446178ad41904e1ae9ed6b8c809618466a6551283900082c578f010b25c0896d2000690890a, 0x722d8940416202cd78af01c60dc0020b15e2147801a42278cfe81e41a8241b93292e044b6cad2e64008507042a0d41082c9d00d8614cd96cd88598390b4bc5780e307200042a0b4692da4b8c814ad74cd31a6306a02d000, 0x41a1c10a835412084164e806c30a66b611661697885c0012da568cd1c6d75780c80b40025b4ad6bad70f683900082c428f015f25c0896d95a5cc8001a422428f19fd03c8343821506a8241082c9d00d8cc8c299b2d81b932, 0x99a7ce61b6824c2d56c85c00082c780af92e044b6cad2e6068f19fd03c8350aa34184480988a342467ddacb606e55ca98392e2170b4b726e27341b800416214578f092f2b4089732da0dcab9530723200d21121478cfe81e, 0x1467ce61ca60b84c9b08b35e2b506d0dd1904e09135c48e640f6b363ba8986385c00082c428f015f2da568372ba4b45dc970225b4b981a422428f19fd03c8343821506a8241082c9d00d8a60a318448098a1233eed4d1be6, 0x1a0bc43e80010a2943800015e57c2e0004160601b8001e02be5b4970225b41b8bb25a1705b1285b60440020b10a3c057cb695a0dcae92d17725c0896d2e60690890a3c67f40f20d0e08541aa090420b27403618533490131, 0x17c0ec0888141a7ecfe1d919e880139fa1f28fc831094ae30a668a397c7ce61c97240848cfbb51ad2d89386e5a84da56a305e28411508f6d0294000f02e623c000be18533451cbe92e4810919f76a0ec089fb3f87646b070, 0x494c503e80010a3c0808c10002147810217a0005f4b6076044fe0273f43e51b85c0dc49c614cd1472fa4b92042467dda9fb3b235a530781669257987c1b47f85b00096d2986983b92e2943c0b30c6dac528001e05b859800]
private def c_0_2 : List Nat := [0x78067c528000262704e0000261a43480017c0ec089fb3f876440a0d19e8811f8273f43e51b8c299a28e5f497240848cfbb51ac7ce61cb695b298699270dc8c02e07d14a3f45b2f14543686eb120686604c0bd2d0bd0fb8c1, 0x1aa6d5c3bbe3463c40049773ce75c738d3563b8003d974e68c6a80097d2fe60cca9866786700082f25e534ad1852de44c8a34b2e24639a9732365d4bb7eb2f0d40c580d01ce08c700123a5e8c59263140048f92231400388, 0x1dc309c38d571c6e1fa3f336e354000ee70e35467005342691d68fb1e2ef1e11c93a0ec46a800794f5cde0f8744740d73c21f6001cc3cd33e3e0000d519c018d1bb477c679f399f1dd220691b0386e39e88f135ce5077000, 0x71d32878ccb1f60025f4bf98332a664c498a3c4000a592f2b65b0c296e31cd2cb83af2e60dcba39a7625d8d5786fd4dc3851dc740cfb8418e000771d27b0f74e41d07283e0de0ee000f41f09d07aaf74e31be7283b8000ce, 0x184e9dc38931f6eddd1102726eb4808d534ee85ef9af39ee2dfa3e33b0728d93ed81c70c828001263edc6bf397d2fe609b635f30de5ba133c408003bc784740808001843edc53853a03e1d89bc392e507f00098e67cd24c6, 0x70e24c7dbad1fc704ddbaf828681ddbdf35469df9bde36cf2cdd1af80642c880001a5221cb39c38642c000c270e24c7dbad76ee9dd1393204414859b635ef2c8280077af0dfa1b27acf6cea9cf39872a0d9c439d02485800, 0x309c38931f6eb480ba71fc444d03ce39e448d3bdf224000613871263edd690174e3f8889a079c73c893de224000613871263edd6ba779cf50eb9cf7db050e19ba91100889000184e1c498fb75ae65d79cf222001d38c2, 0x81b038d9102000e9c613871263edd68fe76e404829a034c025d79111aa73cddbd3764e25d139335e409e19b23b0729f6c0e3863f8000c270e24c7dbad2024148811279ce70eb9cf828f7cd3bd47bc6bce11ba786ffce7105, 0x2626d0e338d7b467c8280014ae147d9d0708408000c274ee1c498fb1fc3e1c43b1204355d81d8394fb5d4395386416073f43643f8000c2126408db105796408000c2126fc8d79a921700e039c120a001e1bf43b0729f69c3, 0x126e31e21a324600063bf07e6294ebc1b82c760829cd3a62a0883e819c445e81c2352701ec1b1368fe8890001a522085931798f44e191100003a4e4ad93326c8800095b2200700e000fcc528fe1aa695e81021266b5df394, 0x3526b5ff92c00031c89417246fc1f98a57143ecd2b9025306dce1af7966d8d8ba982071494800224e28d28fe18e3edc241739a4a1f41d43ab0489480018efc1f9912150440671117a0708d4bff2500006a8ce150e34e68fb, 0x3626d20612d3864dcea1cd825044eaba534ae42639a42240007f3ea264695c6b9a74a67cde3d326e001ecba72624c80038c78869498b9a74ae34cfbba7a66f09680022431df9bf025824e0b9287a0354e6b8c78868c94000, 0x24028e5f21233eed4d1ccd3e730c030fd0d2c5d6109c13ee289406900105c891b792f29a568c296f226451a5971231cd4b991a6ae5d4bb7ed2f0d40c580c4a00012922444800128224448000c722505c91bf07e624c963cb, 0x97c7ce61c976263f4520ed6d21e1b624a136b589680017c30a668a397d25c9021233eed41d8113f67f0ec8d696d2b518a2a6d823c3c2f05e238c9480017c0ec089fb3f876440a0d19e8811f8273f43e43aa3c06e05c61497, 0x3e730e56af1454321b483431cd747e88f3fe7b5be188306a509f80010a4608c00010a4689c00010a3c89b80010a2a4948000761a494b6925a3403480017c0ec0888141a7ecfe1d919e880139fa1f28fc831094ae30a668a3, 0x87ce61cb695b2983e8692524dc9c1185a83ac9f8785e68904db5f6d87b4f30fd404c80c4183528010000be96c1f434929076044fd9fc3b2205068cf4408fc139fa1f28dc614cd1472fa4b92042467dda8d6346f9803004, 0x5a0104a48eb6201a4000be18533451cbe92e4810919f76a0ec089fb3f87646b4b694c1e059b64136bcd790e20d20005f03b022205069fb3f876467a2004e7e87ca3f20c4252b8c299a28e5f497240848cfbb51ac68df3006, 0x3f43e51b8c299a28e5f497240848cfbb53f67646b4b695a010a786924e8c05b2f14540d1b088f0080005f03b022205069fb3f876467a2004e7e87ca3f20c4252b8c299a28e5f497240848cfbb51ad2d834b624628a915b64, 0x1361b187a41182b787e800076044fdc972d12b44794996c7f0139fa1f28dc2e23010283451cbe1844810919f76a8a86407061ad717f9383207b4c40fd1fa00105b2b1fa0025b06e24e0ed1522b5b61f4000be076044fe027, 0xc60005f4b695a8c01d8113f67f0ec88141a33d1023f185334020fa10009cfd0f946f25c9007d06823c7eb6829e4f4004b6076044fe0273f43e51b85c95a8c03712794c34cfdc9729223cb40fd5b61a89ea254567dd868e0, 0xf825c5a1610a80500003b92e2589587c0002f81d8113f67f0ec88141a33d1023f185334020fa10009cfd0f946f25c904b695b298699270dc8c02e13d0f02cc682490c61f1b59fe29e8a86d0dd61a884cc06c17a2596f084, 0x10283467a630c6010404b60284b5b612926e9284dadd0280005f0d092e1e01d8113f67f0ec88141a33d318634408fc614cd0083e851cbe240848cfbb51ac050139fa1f28de5b4ad94c53c2f92926e4e08c30d4588b51718f, 0x96d2b65bcb89732ea53137192c41600984726702fadc0c12edf70ca318640e69881a61800020b65034c000af10a328650003d02586500014e2e46530112c0019badc3b6180000130c017c000be1a125c3c03b0227ecfe1d9, 0x41a33d1023f99a3e8831094ae28e5f21233eed46b1f39872da5307c5c04609b3106826703e00017d25c9003b0227f0139fa1f28dc61063008201b614f3f676440a0d19e8811fccd1f441884a571472f90919f76a1d51e089, 0x92e4810919f76b2da56ca60f02cc682490288c514a2a456db0a78600f83349492b6bec40c418c320261aa0d339a050000af10a4ac958001762a58112b0002fa4b920076044fe0273f43e51b8c20c60104036c29e7ecec881, 0x1f28dc611fb3b2205068cf4c618c020800280d118b6c29e8811fccd1f428e5f21233eed4d1be696c33495b5f31063149a947006286980017c0ec089fb3f876440a0d19e98c31a2047e30a668041f4200139fa1f28dc51cbe, 0x20c4252b8a397d25c9021233eed43aa3c1128de5b4ad96f2e25ccba94c0d118a294548ad1d36c08253c2c2c026834c3e0600be30496cbb18eafdfb06d27a1600040f8206c89e8001e05e49680017d25c9003b0227f0139fa, 0x46e05c034b695b2995f3100d64e08c39461e5704b8b4452151868700d41042a000076044fe0273f43e51bcad4588b4c78540a8001058160c00005f014076044fd9fc3b2205068cf4c618d1023f185334020fa10009cfd0f9, 0x4408fc139fa1f28dc614cd1472f8f9cc32412d82a14f0ba8a915af70822918a8540003c02e85d0002fa4b8582920501d8113f67f0ec88141a33d318634408fc614cd0083e8139fa1f241851cbe240848cfbb50ea8f044860, 0x227f0139fa1f28dc611fb3b2205068cf4c6010400140c615118b6929f2b42c08f45c0e46424a1363651023f99a3e98705d0d48896d868001299873110d0174000be92e160a4814076044fd9fc3b2205068cf4c618c02080, 0x3f43e58824a45c26d188391b2c386405d0d41b16d0140002f82c014076044fd9fc3b2205068cf4c618d1023f185334020fa10009cfd0f946f25c904b695b2982a24a45c26d188d96d253c34138230c442a00017d25c9003b, 0x102834fd9d919e8811f9062127b01ba3718525c900a397c848cfbb53460193180410018c2a01429edc0738e57144a00200017d2d82a12995a38e4b85811e5240a03b0227ecfe1d910283467a630c68811f8c299a0107d027, 0x95b2d8718c299a28e5f497240848cfbb5076044fd9fc3b2358478780b4bc1150390002f81d8113f87e8138f9102834fd9d919e8811f9062127b051cbe18525c9021233eed4030e71cae28940140002f81d8113f87e8138f9, 0x4822d1850540002f8614cd07604440a0d3f67f0ec8cf44009cfd0f947e41884a5700848851cbe3e730ca703792e4810919f76a358d1cb694c33471129028dc0b30390a8bc9688b33381781c80007725d1209b6be150000be, 0x2f8614cd1472fa4b92042467dda83b0227ecfe1d91ad2da56ad4290150478785a6ce9788cc45a8ac6435c0a80005f4a696c30a668a397d25c9021233eed41d8113f67f0ec8d65a8326569485e68907009b472151721e6, 0x44009cfd0f947e41884a5700848851cbe3e730ca74b692e0e42a080082db12509b462b757cb6926e290683130720005f03b0227ecfe1d910283467a2047e30a668a397c7ce61cb692e5243c3694628a915af70822918a841, 0x41a7ecfe1d919e880139fa1f28fc831094ae8dc614cd1472fa4b92042467dda8d63fb2d81112207249c3705c5420942a41b83475c1c8001472f861497240848cfbb500ce28940540002f8614cd07604440a0d3f67f0ec8cf, 0x68200172a152e4d84e05a04a000093450b40005f4b60dc49c1c83b022205069fb3f876467a2004e7e87ca3f20c4252b8c299a28e5f497240848cfbb51acb505b0eb0fa3f41a0340001520dc1a3ae160000be0080ec08881, 0x3472983c0b35f20d02c2d744826daf0cb068000093430b000057a1d0680005f00407604440a0d3f67f0ec8cf44009cfd0f947e41884a571472f861497240848cfbb599a1d51e08946e358fe9a33e730e5b1270dc1702c025, 0x6d892918b406d22cc1a00094d2d864cad2904dc1c8250d22001d8345ee0fd1507061c0d00003904a1a44003b0232b65349707ebdc478da1bacf91303f0000e4128691000ec0888141a7ecfe1d918525c900a397c848cfbb5, 0x3f876467a2004e7e87ca3f20c4252b8754780dc0b8c292e48051cbe42467dda9a399a7ce61cb626e0d01f9251dab09b805f13e1501a00002615c1f80017d29a5b0c9072094348800080ec614cd1472f8f9cc392e0d05a841, 0x102834fd9fc3b233d100273f43e51f90621295c614cd1472f8f9cc392e0d01f925082db12509b5ba0d0000be072094348800080ec614cd1472f8f9cc392eb645a8416d8d052503f0002f81c8250d22000203b022205069fb, 0x805004e08110002fa4bca695b2d8610a32413365f1f342530ccfbb53460ec089fb3f8204139fa3b28347c8cf06e8811f90621295c0203904a1a4400341c63880a37016a4942d148192ba40200017c0e4128691000101d811, 0x93d282508fb7f8fb0129ce0686a6021aa204e10809bb072681d73b234a094003e37bc69c1c80077ae18670340000107dbf294528e520257e6409c21a93a0406049c838cf2dd41a104a000d54a504a001c63c426205000403, 0x7e7240a1b570a749e19a935f00c888410004c8e03967984c41f80000875c528f8354fd0e0b95362721e51a6776744ddc097587381d800008349f63fc04a3e0529aa04a000020d272f064ec014126fc80891001f2664dc9d, 0x8307600a0937e43ee503b19424c5f13d1077014d78343a4739de4a2812698e3bc901e000020253af060ec0d272e050498fb7624c5f13f214a3e2653bf97f306618113826a9fa1a9076694cf3940827201d800728e69ec3cb, 0x9832c661cb39692d42b9ce736f40cf05700104a089bb0ae000884041e8705cd3cf3443f9c61cd0a8001291b8076000020d201efb5fe82535b012029c101e000023f37e86dc128000083488800f93326e4ec9e022e5c129d7, 0x3a8711ec05e0006945400e22033898911386f41ec9ad380e51ec1b40ba000cfcc60b40000224807624c7a48c37323485c0691c6c5e5b953461600000f0a9220e0b9a79e15c7a1a21fc42cdc857000010078a895eee2654bf, 0x910160543b89952fe60ccb222052618f1386169c9ba133c17de83cb7a6e402f1d43686de08412822714eabc17ae6982b8000082a2653b897f3066189302803cd299e0bae69e585e37e17e0785f000e15d29b4366fcc2f800, 0xd0000f181e3fa18c000811de0691b2113c63e4f510a430824fe8480a00d4210280788cc2020a0b04508e10e54a1780020b9c61600000412615c7f3be262019cd1ac7d66f5d29b4796e54d18570000104983b0ae3e007854, 0x9964440a0ce1e270de83cb7a81682f9d4368e420941136e755c8ba57ae6802f00080a9207a48c91a6e485c07347239e59b10d20005f03b1fc35666bd00bc835070cf4403946f0d647e2ac31a3c1381a044ab30bc00009891, 0x7a817c34b9a0d41a80006a378f4dd099f0d4000351d6758f74cf86a000010498fe77cfa8989ab76af4ccf86a0000102f893348681daba1794444de1ab37efa83480074af5cd005f0000102bc059100ec4980f0bc1a4544ca, 0xe00012411149e2a246c8c0d80000203b1261b0408ef0348d9089e31f27a8850634127f4fd0480a00d41403c466101050582284703685000082d5506d0002f906a0e0c63946f0754782703406b0d800001abb0d6001d1c05, 0x8e8e028930fae942f9a479ce84e29ab14a1f4001bf0faef83e80091070cdf8701fc4c9daa1233e1f4000703f67f0b41650f009cfd0f946e1703e2446d81c0000af2a41f0000f02d41e0002362944f09f238208600cd350, 0x1fcf40ea07d2166e435000008fa208c123aa1f4000041f6e6dda9320bc751f43ac824754350002224c8dc85e0000100789307615e02c880bce55cdba33626d03505038703e0806c0fae69e786934ef39e31c536e2942b800, 0x3626d847c0f820245d609b37669dd73de34026c003ac376eb8d03e3776714d50a5136000e71d68122440040f82072c478001fc694033952646d840000784e283511080a7342a0fe34a019ca93236c1a8004883861a8d29a1, 0x7141a81c89c34a019cab9b0286c4db08011e1784887d072000020fe2166e5f407d3ac2700000401e15c353c27143edf940480a1504009b34a685d8bd07966c4db08f81f040489c5764681e08393546edc2039000201cab9b, 0x15cd48111462d0e01112160185a00014615cd481174c2d05a00016644485806168000e11b90fa0ec521a9166000d89b47f4290000573520447f006262445df1af146001c539a35a1a8000047e40ec2b80000803c2bbf2, 0x79273cdd8f8196000e21cc8123240038b3b024dfa38f7da4c8e19ca81b038d90c8000700ea3d17386886380016c694d08fe786700ea39c182001c33bd3422d8000390ae6a40886a1462d0d290b138708e03cf148f60d0839, 0x80e5f9bf404ae28658cc34a272024053540e4000041960e412b8a7842d9fa3f372ae6ce21ce27a324eb413828754660000080e412b8a7842d87dbf47e6305c7b8b07e738638fe827050989d577c32064ba8364ea8d03e3, 0x3f6765291d80d02184f882060070311ec1be39c3586b00082cec2190342c0f18bc3d4428fe9fa0a41200f21341a8541a94c0628cc1082c4144788a2aa0a4000021a570ae38671317a0f2cec1c8028f45ca1b637e4c865800, 0x13e000020641fc0e4078930a4e31e81cd19c2a0358000080e4079a519624c293d019c68c542510c8000291fc04e7e8fe8641784bc290004166e0291fc3f47ecec8190d714c320cf1568801806400082c0c817370148fe1fa, 0x36c34c0000406834068000786749c2bf37e86dc68000809014d50cc0000101c80f7e81907f06b1f62708840480a734e0bb13aeec9e089f34c680583851dc32c000d519c2a1cf1b91a442d289a3160000020fb794404e33a4, 0x1361ac000040bee6dca9c4072fcdfa38627a748e70c90c80000203901e32c698a57e6fc0919d70c81ade83cb1fc3ec4e1d83906c5c240480aec8489d037617def05f000010dbbf2198270d2b8e19cf40683cb3b06c40a13d, 0x280fce185f0000e42fb9b3b01902806b0a0000020390bee6cec06b1f6ed498bd1028e85f9395388720db1321221f4dcc05382f29ca09b0d6000020390bee6cec3953887207f38c12224dc33f21f6270053a1762eb202901, 0x340f8de49d73763e0488007506c9edbaa340244000041f6ed5f91a9022444e11af0d61ac001a98061add31b17f423ce606b00034a4405f150ed4320fb0d60006948895c19258c9d96527a5a49f96a6e83200093126832000, 0x262708d784177c17c59891000010488fb0a00e44db8e34a3047f3bc3a6e71d89c213e26c000910a00e467034786340e90c177826c000041f61401cbb50d6fcdfa3867167381f9d83a4325c2bbc750244639b234f04e0a3aa, 0x9a8765068cf44095c6380014ae345999f7b43040039a728718598000082444980f1362a07a0d5346735c609f00001048825076140d48119106b45209301e3382fbd81360000205001efc84889b3520464409c34ae3867111, 0x1040c00e0623d8068388181401cc840e8180399372f52fe1cc0020b0341c5070673fa0643408904032c508200003786b2951960000c8203f4878340891048801801c0c47b00d8de1aca54100001e05f06480017c7ecfe081, 0x76a01c448200840b811200402195280294aa621192071ec35839bef2be668bf35800e001058333f405c0c8758a621841030038188f601a0e2060eb8734083a05f9080e8279372cd2c01cc0020b3ae0ccfd0170321d629886, 0x82000a917a2b60a414800300675ac82900011023a980400000988b03000105b94368948290333f405c0c8758a621841030038188f601b0341c50706705b1a5029fb3fa061063d07b0104543b473c348320c136e6cded19f, 0x40294032843300955038f62d40a42082481f040e58160003483215a3022e4aaace5ae1bc769366d2b04398ff04898c12000024ab4398001a4d64ed9e60c8db97d0ba0c80006917b2e6e097c2240c8000bc16f5ee3345db5b, 0x7f4dc2520d00600b12f3d44280f1e01781202220d4267e81a94c0627f119a150420b1054e322843d4e0160007f4dc2521a406019817034830168193f4218491fb2a51a5028820607640e0623d895c0d8df02c36010200, 0xc47b06fa520d01480d80735af41cd8ce150ed0448d603068d288d27fc01c00003568060002527286d0038b074ce54d4c039103482f80802c01c0020b80634a443a0160e50da0758a619c543b576c944cf9a7424f480b016, 0x1040c00e0623d806838a0e0a4948340df00e06dcd9ad35300e440d2148e982fbb576c690038004160ccfd0170321d6298861040c00e0623d806838a0e34a35c450180360010581a0e2838199fa02e0643ac5310c2081801c, 0x18e324139fa3b2834fe8f919e8811b83700e8fcc784720c80100a50212198258450fe6200c81c1d6435562a83380640009104a0ec281a90226b590aa6130070000273f43e51b82e044d5c0c8004160ccfd0170321d629886, 0xf87ecfe0811921e0139fa3b2834fe8f919e01c23a500fe601ad0200002f417aa4038000020be0a0244129ad0766a45209f136044541b921669460bd83ace94d9bda07203ce689336efbce3bdb34cf4a66c0680e7ecfe081, 0x126304dbbef38ef6cd9bda99a3d01008d4708de1607b0fe6007c9ea21418cfe8ac2781202120d07a5301aa33078101050582284381228c51a5ad998bd05ea90100002fa1e1998240000105f09112603c7a0250760e51b18f, 0x3f40e8289f61ee47c8e93364407c0f800024ba8178001220941d850352044d6b6d6de8b81680034c2441283b0a06a4089ad666499ad36d45c0a4000041220941d8503526b45209f072f60eb0111362a0dc90b34ae94079cd, 0x910a31469752d60a43d18405a498a70b5046d106502f54007c42097060afc0e0000262401800041675cf19fd25e7a8850bc3c084cfd1fc42a0790683106a0841620a4681e42b01f54a474791f655614ca02b003e001059d7, 0x1362a048825076140d49ad14827dec01a422428f18f90907f4089b92173342106341a531199ea46c0f41a83c0808288a05821c070558ef4701fc5602034a304eb3a5366f681c80f39a24cdbbef38ef6cd33d233f01a038f4, 0xa614424823052a686e1003c2b74118004160a5550a905200001aa3052000019ef046001059e33fa4bc850bc03c8341a83106c531199ea3c084cfd1fc42a0841620a9c62ac2a93320e080588d1042000092230400005f004, 0x3c63e4f510a0c67f4fd0480848341e94c06a8cc1e0404141608a10e0381dc10a1b43887c4a81f53a08c1806d0a213014a9e5363dc248845620700020b3ec0a4000f010a08c1180041675c7c1fa1a44748191a1e42a4fb2a4, 0x3ac42e03c0634ae94609b336f259ed3ef33e71dd21bb032072484089252564a01900001048825076140d489b150044dcc0780c27cd68a421669460bd83ace94d9bda33ee90dd83901e734499b77de71e66c880348d9088ac, 0xd02241602c0010b14e82c0000104883904a24c2901920a140d68a37286cc1d9a914827ded19f7486ddf5b933760464400f11efe4e19c77de070000041220941d8503526b45209f7b003c4d8a80229224648d1260e4dc9cd, 0x7de07d4e83011c08c3684c53ea782481c00082cf19fd25e781098bc3f47f10aa3403c835018d239a668bf14a7d66ee039772084f99c01e00006831a0d3c67f41ea114368703902d0000100d1e33fa8448504204a3e42403b, 0x3e0000201c1220e4128930a40648285035a28dca1b30766a45209f7b467dc9ba436efac7f4cd7b026c5401101e0691b2113c63e4f510a0c67f4fd0480848341e94c06a8cc1e0404141608a10e0580850da1c05a87c4d01e, 0x1d6ab15794103e000020be038205068191fc7f0139fb3b233c488250767f41c8933f43e4038474a0620281a9022148829ad146e50d98a413ef68cfba436efadc99bb80e4110020109e8811f83720c198ea89b150a9d8f898, 0x48811d2810431007c170226ac064000be0082441c8251261480c9050a06b451b943660ecd48a413ef68cfba40387f0139fd3f43e4038474006ddf5a0109ee4c231fb3b2205068cf4408fc8310918e7547f4cd1362a00881f, 0xa003c4889304a0ecd48119106b4523a60beed4cf8b4728305ed1b3038000020be1220941d850352044d68a407224c2909f0323f8519057286dcd9beb7b467dd239337701c0e1fb3f8204b40273f4765069fd1f233d1b807, 0x4706009e06341a2b03f82404400002050122094d681916803c4983b352046440a474c17c04039038058319e31f28348a90a3fa531198a84a269de91ea3f47f11b03d06a0f02020a0b043c8a0440901a04629c03e00002019, 0x1f27e8fe01f05a2a128a1246c8e0c013c0c6834c810480e6edf58ac0480900004e23608c11800416aa4118000081404882535a0645a00f1260ecd4811910291d305f0100e40e0163c63e4fd1fc03e0b45425176a67d09236, 0xbe2d0040a84a2ed4cfa120720700b1e31f27e8fe01f05a1e11b2383004f1ca1b7366f21ea8247d66ee0396827ccc4120000080642800f12224c1283b352046441ad148e982fbb533e2d1ca1b37aaf20db8080720700b1e3, 0x10944cfa12038058f19151f27a8850633fa7e82420d07a530fe0354668d89e03c470100c020a0b04500f82d0f0088118247d5050528b37906ee039042d04f9988080000101105001e244498250766a408c8835a2900cba6, 0x106a0d9d782e448dbbf17e824c9638c788694989a37342a1e59ab3626d20240c91322a4648d91c042484939240640000801e03c0041582d05ceb80f000010078390a02444982535a0ecd48a40232200c8b474c17c543b5, 0x820714110003806a45b01f00003c0440073906e0d3d13ae4c454006734e280c8250762a83524872b230d8c8d91c0700011236f06a0d9d782e0664bca695a30a5bc899146965c48c7352e6469ab9752edfb4bc35031603019, 0x326dce182c35a6a5e51b3816e4c0f01e000736460d591af2cd8c8e81524249c92058000079b939a0701200001e020020a81263a5f90fb00ced5c6bb31fc270e68110160720dc1a30075df03c233c07c663cb7e86c4db40f, 0x26ab9da78c605c000530b76000b80048897c430110ea690609a79243e8b84538b960a088000021440880000401003c0d21121478c31a0d3fa0f51b0bc06a0f11c0a80443d0c5980016031e2a4804a0ec120fe42467ddab8d, 0x97c50c970f328c8d0c8996044054a6802242d20c134f1d87d1708a7172c14010000042c801000006444a194697c4b879cdd0c28d2160153226581702f304d3c7612426a7d1708a7172c140a8000043101780097c25817348, 0x4703245607f06c0e4002364700c419b2f06c000f41850660003b1390620007816706000007a364704440a96827c4109905e044528cd1656700b8000041500504987d7d07581100010a2bc0a8150007a03b00202a00088c88, 0x612f822236470528cd165660110001e83041100000f0100111b23803d2f8c002e2203d049bf202332a658f10b47341c81c837068ebb8a78407c1d04136cfcdfa0cc086001e5b9519c104003a938af71d59a007400018236, 0x4e70cc982750500000925f4bc9f53e130092000078042204c47a093072114d28460d62002400000802008bf37e80d0661ba38104e0a0c8837068e7846000e69cf394264114228000107260dc1a3ae1140000f03c10c7f031, 0x3f414cf79f515a3510502b05600001c8832c444c88023d27b813c698d09552a0498c430e32002001220ba1796bc1240048822c4658503200004801a350650b0011fd3f29792f9de09252c839fa05077c43a4b06a07441a1f, 0x24d2c0e80015e214010020007a001002000446440282b056c0100200004801c8832c444c8832005114fca5e4be778a59fa3be184f521609241c43a4b4120d40ea8c43f0cc159e53e07d8390ae1ea7910520805400800003, 0x3f80d1e34222f08506341a0d43b82143e7f41ea360788e0d280627661c99030004074151447ee89cce92d65c0080020d050cb4bb82a000049a48280000690890a3c618d069fd07a8d85e0350788e0cb9473980740e800, 0x7346ae02488913228e182c150338991117966fcda3a505600009353054000078040108d91c01e97c600171101e824c2201c837068151d7714078000431fc0781701a422428f186341a7f41ea361780d41e238090008c982a, 0x1e8d91c0444a20c419b30088000078432cc2a12884400132a5f4bf98330cb196450e10c000042621e00583200003c020080385959a20d910444859c300cf31c70782d8f941519f3b0ed41582a000448dbbf47e20660b92c, 0x34a0189d987264075fba2733a4b59901d0008d91c0c91581fd9982a00003c0201a3c68445e10a0c68341a87704287cfe83d46c0f11c01c294668b2b34054440e68fe064f64e184401ae489d987092cc0068001e058c24800, 0x2881142580003478d088bc21418d068350ee0850f9fd07a8d81e23803acc4b417722011202405054354e08fe08a4ecc382803a000093510880000d1e34222f08506341a0d43b82143e7f41ea360788e09f1442200a87f045, 0x288441cd1cd837068eb84f0000200e81a0c68342641b83475dcd38a35c709e20442d813c0000803a068f1a1117842831a0d06a1dc10a1f00412c2641b83475dcd38a35c709df0442d81380000f46c8e0a519a6a01300013e, 0x4c000f402f05e000078be41a3bd978500a2335bb2bd1701400000f17c83477b2f0a014495b7657a2e02800015e144288000ec4842880010a140280000ec3a82800001e0202701a3c68445e10a0c68341a87704287c2793e, 0x80a098891a5342331e5bf436c6c5d4c1038a0980000f03478d088bc21418d0683543e8d8fe83d078100a61ea76b2f824836012140c30262669d43712a59e0980000f4147e8179860704cd3a8f72744a814ad359e38c132a1, 0x41a1dd0e21b0424f8881cd19306e0d1d713a0980c89304a0ec9639f0280980000800803c0d1e34222f08506341a0d50f94427c440e6c1b83475de7a364701fc089420b6fc80fc0504c150130000100107dbf23aef3c08910, 0x3fa531199ea46c0f41a83c0808282c0ab43e7e82240480a7044a85479e24cd08fb736e7e5f04906c1400482f30c0e09994b2742c4102d30520f8718e1006eb15704d00600001aa2006000092e30520000780401006908863, 0x40000780851f80740001a42218d0687743886c1081d09c13c1304c0446e4648030060000404c837068eba36470440088ac0fe00ce11c079e2d80f8570060005f00800803c0891009906e0d09d3ae068319e34222f10690a, 0x39a1240ec1b834050eb89d126635cd3c27e4d340f859040fcdfa0cc03a000020be01e24df94ca97d2fe60cc3034844f510a3c62f11b06341a7f41e835078101050582988ccb91136f8c8c17998270bc1922ca1b6334442b6, 0x16018028fe3480a8e6bb571aecc3c41b834e300cbe03aefc8cf3c203e331e5bf43626da07c1038a00c0000f01001006a3647000c820112200683f21121478c31a0d3fa0f45e03507864c3ba1c4372f8240fe0543245607f, 0x2783c488011126169f938a7840081c81f074104db3f37e83300100005c0690890a3c618d069fd07a8d85e0350788e07f00209064c0100001e0200201a422428f186341a7f41ea361780d41e23801a00cc99042200440eb9e, 0x1007801c1b83475c010a801a3f80338a4a20649e3b542467c0100001003c020a8837068eb81e0068d91c0241922b03fb920164f128bc400c014499a47840e91399d25ace4068000100120dc1a3ae07801cbe99532c17014, 0x97c07410236470084218306b63f9180c90fed6810000660b50178210001d89a8200002bd0d01d00003c020022ca8d91c19a2940780181a3c68445e10a0c68341a87704287c541cd1fc0192884b27802cb41046700340000f]
private def c_0_3 : List Nat := [0xd8ed5c69b11aa0b0dbbd8352fac11c0780c6ee0980200003c0101c2ca8d91c19a29407801cbe0400741092924ec1c0680001e07801a36470008a519a2ca0365f02003a0849492760e0080008528a0840000f05c4400f003, 0x9192340180c001238018030000224800392400c0001092600c0000401003c0d23642278cf510a0c62f0fea0d3f40f4a60354660f02020a0b007801802038034541cd1fc019c70e94a20941d93c08e4500580c424920e199f, 0x107f0139fa1f28dc2e03710235415b703b0030000080082a00e41b83475c0600600a3f9c61a404824ddab8d022fc9e11a103ef2c663f436c6c5d4c1038a0140000401003e0dc1a3ae2a1c739a04a0ec0c9ad154e55241b1, 0x1aa0ac6b0890586ddec00735a6a5f580c08ee5209a50366669ed19f7266ee03a442d0651af807000030722b20180000989901800007804150014e68fe00c945c71650047f0139fa1f28dc058450641f05500c01600007804, 0x71c0941d80b4912324680336201ddab9533e6b4351a9728058609b37b400c000040102f8078a800a7347f00671c0941d80b49123246803363220e18023f87646f0273f43e43aa3c02e24874ccd46e170b288141a33cfe912, 0xba4c47a0070002f80200f04a24c011fc04e7e87ca370b859401cca9963c42d1d910283467a2047e418300370144c4180061e8d9c881d8222e68351592ecd940380015e5400300001e010011fc04e7e87c8a800a7347f006, 0x146fcc6400b000010078023f809cfd0f946e170b280306e20403bf2714e14ec1d31fc4c818006386d9e440ce022341e81a900e0000200817c03c01cca0047f0139fa1f21d51e0173b224c1283b1243780382b1ac224ec018, 0x1a7344982507624807110720378e191136e06dd487078ce445a1b30d201c0000f1fc270e691001a000078070047f0139fa1f28dc2e1650060dc4093106069403367016445221686c80300000f008440e68f426470ce53f8, 0x83607008846352104db1b181f040e280e00001004007837068eb80302824dc53f2784072654cb1e21687f09c0221180f84136c6c5d4c1038a0300000417c03c01cca9963c42d4be0047f0139fa1f21d51e0173b201c060fe, 0x784fc9c50022246947f09c02207c208cc7e86d8d8ba9820714010000080200180702824e0dc1a3ae070011fc04e7e87c83746e2040603000c039221686ca1ace10347fe6e8e041382873c010000100100180702824df941a, 0x58fe81a00000d1b0190000300801706a0600000602c3e40b80000c78c0b00000c0388501000000c0321101c00003a0d0180000306300e0000181a00c000011620060000400400732a658f10b401c0e41b834050eb893, 0x40400d0572261a023a9901c0000100305a0080000c00e8cc0600003404006017298030000060b00180001600c8280300000c038f50060000580601902e0400704002c0000c01703206c0b0100780580001a0180181e81b, 0x37804c0000204ae19c5b8a70a748088000328e00700000c0300101a0200040210e1121080880e04a270d2b8e714338680020000200200c00c0400d00202244887089084039fa0cc22e12809a9a0220000989402600006006, 0x401dcd8410220cc1893139402de613e2080a00900000803c0180e010008038330624c40885702624c0a0f4294668880122227609f1042580a008800024d300900000200808ccb1e216835b8a70ae8420b9b390749ca3ac, 0x1fc2d012b8601a7000e0070000080780326204409b8671601c1f81522002c7a01c08c00c0000400603801007026fd1f98330620486601c27c41014007000008040110ae2d0209b102506e0d01436d03e081c50260000180e, 0xa0140000100803c014be9963c42d0031fc02804807082e6c041cd01a7288809304a6d1cb0707201a4dbbc60060000400400401c208031fc0720dc1a028088498247e4118d89b681f040e2808000004014cb1e21680180a, 0x33e0280000a0b40240000900e00c07a5100e0000700501e70c0700001b22007000010024010030161145500d000028020fb0160000480a34802400003004ed405000006009db0090000140780739a0200000315001c00003, 0x226038000173f403400003034040038470140000280274c0240000500e00cd880500000c2b80700000c0100471e00c0000e0020340786c00a0000680f00e0040287000200004801006028088010007cdf24c498a0440000a, 0xc010018013760040000200301c00800004006030030000080180735200800005004e54010000080220a0040000100441300c000048060180280681a020038040040460100000b00824c020000060180380c]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 1581345 1624864 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1560 88 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1624864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 2090144) = true := by decide
private def ptags_1 : List Nat := [0x5eb250005e2c50005e2b5000057063, 0x5e6f58005e4f58005e2f58005e9350, 0x5e5060005e3060005e9358005eb258, 0x5eb260005eb060005e9060005e7060, 0x5e2f68005e2e68005ed560005e9360, 0x5e9368005eb268005e6f68005e4f68, 0x5eb270005ed170005e7070005e3070, 0x5e9378005eb278005ed178005e9370, 0x5ed580005ed480005ed180005ed578, 0x3b2820006aa020006b1820003b182, 0x5cb82000543820004c3820006b282, 0x6b18a0006a10a0006990a0005d382, 0x5d38a0005cb8a0005438a0004c38a, 0x5d29200064a92000542920006aa12, 0x4c39a0005cb92000543920004c392, 0x64aa20005caa20005cb9a0005439a, 0x5d3a20005cba2000543a20004c3a2, 0x5d32a00064b2a0006432a00064c22, 0x5d3aa0005cbaa000543aa0004c3aa, 0xffc00000ff40005d3b200064c2a, 0x102c0000101c0000101400001004, 0x106c0000105c0000105400001044, 0x1124000011140000110c00001104, 0x11540000114c0000113c0000112c, 0x12340000121c0000117c0000116c, 0x12940000127c000012640000124c, 0x13440000132c00001324000012a4, 0x13a40000138c000013740000135c, 0x146c000014540000143c000013b4, 0x1544000014ac0000149c00001484, 0x1ab400001a9c0000198400001764, 0x1b1400001afc00001ae400001acc, 0x1bc400001bac00001ba400001b24, 0x1c2400001c0c00001bf400001bdc, 0x1ccc00001cc400001cbc00001c34, 0x1cec00001ce400001cdc00001cd4, 0x1d2c00001d1c00001d0400001cfc]
private def c_1_0 : List Nat := [0x62500820125288b904f8c8e010082250128905f8b568d555b5d545e51534f0082018b01008225285f4f8c015b5d5e010082255691554f5052544f0056822856, 0x89595a5c636a6b6c72797a50525e646d735460656e745561666f75576770760268020058626971778125282902032e2f1302001406302800586971770b192f35, 0x503002c2d05030001025978797a8a8d939092020001020200940259798a8d02009402596a78797a83848885878602008994028f6a797b807f7e597c7d020081, 0xd00163e3c171200011913260d000105470b0d3b37120a0006070a3107000a3432090a002223244e0500022603153c3d18040026291403000203020003042a2b, 0x20a0726031203000608333109060007200a4c1f0a00070a4b1f0700494a200a001e4d040547070a2f0d1a07000d43411c0d000102191b0d2645121c403f21, 0x70a030300060309042f030001040a1e0720050b460c363911040001070a06201f04092f0b0d383a100400010b0e11483b0f0d00010d191d08090044421c08, 0x5010408010004011d010003010100010227291943411c0100040105190500030229050003022704]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 2090144 autsM_0 autsA_1 autsB_1 specs_1 [] 8 8 255 63 48 34 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 2090144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
