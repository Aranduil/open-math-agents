import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 846624) = true := by decide
private def ptags_0 : List Nat := [0x3d14b0007904b0005d04b0003d04b, 0x270630000f0630007554b0007914b, 0x1c00f28b1005618b0001b06300047063, 0x5d4710004947101001738b1c05328b, 0x4da7100049a710005d8710004d8710, 0x5dc710004dc7100049c710005da710, 0x5e2710004a0710005de7100049e710, 0x5a87100056671000526710005a4710, 0x494810005ea710005aa710005e8710, 0x5588100049881000496810005d4810, 0x5da8100055a8100051a8100049a810, 0x4a08100051e8100055c8100049c810, 0x526810005a4810005e281000520810, 0x5aa810005e8810005a881000566810, 0x5d4910004d491000494910005ea810, 0x498910005d6910004d691000496910, 0x5da910004da9100049a910005d8910, 0x59e910004de910004dc9100049c910, 0x5e2910005a0910004e0910004a0910, 0x5a89100056691000526910005a4910, 0x496a10005ea910005aa910005e8910, 0x566a10005a4a1000498a10005d6a10, 0x5a4b10005deb10004deb10005eaa10, 0x5aab10005e8b1000566b1000526b10, 0x566c1000526c10005a4c10005eab10, 0x4dcd10005eac10005e8c10005a8c10, 0x526d10005a4d10004ded100049ed10, 0x5aad10005e8d10005a8d1000566d10, 0x566e10005a4e10004e0e10005ead10, 0x5eae10005aae10005e8e10005a8e10, 0x5e8f10005a8f1000526f10005a4f10, 0x5a901000527010005a5010005eaf10, 0x569310005eb010005ab010005e9010, 0x4d461800494618005eb410005ab410, 0x4d6618004566180059461800554618, 0x4d8618004586180055661800516618, 0x45a618005986180055861800518618, 0x49e6180045e6180055c6180045c618, 0x5e2618004606180051e618004de618, 0x5a86180056661800526618005a4618, 0x494818005ea618005aa618005e8618, 0x498818004588180049681800456818, 0x49e8180045e8180045c8180045a818, 0x526818005a4818005e281800460818, 0x5aa818005e8818005a881800566818, 0x5969180055691800456918005ea818, 0x45c9180055a9180045a91800458918, 0x51e9180045e9180055c9180051c918, 0x526918005a4918005e291800460918, 0x5aa918005e8918005a891800566918, 0x4d8a1800498a1800496a18005ea918, 0x45eb18005aaa1800566a18005a4a18, 0x5a4b180059eb180051eb180049eb18, 0x5aab18005a8b1800566b1800526b18, 0x526c18005a4c1800520c1800460c18, 0x45cd18005aac18005a8c1800566c18, 0x5a4d180051ed180045ed180055cd18, 0x5aad18005a8d1800566d1800526d18, 0x566e1800526e18005a4e1800460e18, 0x526f18005a4f18005aae18005a8e18, 0x527018005a5018005aaf18005a8f18, 0x569318005ab018005a901800567018, 0x45652000494520005eb418005ab418, 0x458520005965200055652000496520, 0x45a520005985200051852000498520, 0x51e5200045e5200045c5200049a520, 0x5a4520005e2520004605200059e520, 0x5e8520005a85200056652000526520, 0x4d472000494720005ea520005aa520, 0x596720004d672000496720005d4720, 0x49c720004da7200049a720005d6720, 0x5e2720004e07200059e720004dc720, 0x5a87200056672000526720005a4720, 0x2d4920005ea720005aa720005e8720, 0x556920004569200059492000494920, 0x45a920004989200045892000596920, 0x4609200059e9200045e9200045c920, 0x56692000526920005a4920005e2920, 0x5ea920005aa920005e8920005a8920, 0x4d8a20005d6a20004d6a2000496a20, 0x5aaa2000566a2000598a2000558a20, 0x51eb200049eb200045eb20005eaa20, 0x566b2000526b20005e2b200059eb20, 0x460c20005eab20005aab20005e8b20, 0x526c20005e2c20005a0c2000520c20, 0x5aac20005e8c20005a8c2000566c20, 0x45ed200055cd200045cd20005eac20, 0x566d2000526d20005e2d20004ded20, 0x460e20005aad20005e8d20005a8d20, 0x5aae2000566e2000526e20005e2e20, 0x5a8f2000526f20005e2f20005eae20, 0x56702000527020005e3020005e8f20, 0x569320005ab020005e9020005a9020, 0x4d462800494628005eb420005ab420, 0x458628004d66280049662800456628, 0x45e6280045c6280045a62800498628, 0x5a4628005e2628004606280049e628, 0x5e8628005a86280056662800526628, 0x55482800494828005ea628005aa628, 0x458828005568280049682800456828, 0x45a828005588280051882800498828, 0x45e8280055c8280045c8280051a828, 0x5e2828004608280051e8280049e828, 0x5a88280056682800526828005a4828, 0x496a28005ea828005aa828005e8828, 0x5a4a2800558a2800498a2800556a28, 0x49eb280045eb28005aaa2800566a28, 0x526b28005a4b280051eb28004deb28, 0x520c2800460c28005aab2800566b28, 0x5a8c2800566c2800526c28005a4c28, 0x45ed280055cd280049cd280045cd28, 0x526d28005a4d280059ed280051ed28, 0x460e28005aad28005a8d2800566d28, 0x5a4f28005aae28005a8e2800566e28, 0x5aaf28005a8f2800566f2800526f28, 0x5a90280056702800527028005a5028, 0x5eb428005ab42800569328005ab028, 0x496730005d4730004d473000494730, 0x498730005d67300059673000556730, 0x49a730005d873000598730004d8730, 0x4dc7300049c7300059a730004da730, 0x49e7300059c7300055c7300051c730, 0x4e0730004a0730005de7300059e730, 0x526730005a4730005e2730005a0730, 0x5aa730005e8730005a873000566730, 0x596a30004d6a3000496a30005ea730, 0x566a30005d8a3000598a30005d6a30, 0x5e2b300051eb30004deb30005eaa30, 0x460c30005eab30005e8b3000566b30, 0x5e8c3000526c30005e2c30005e0c30, 0x45ed300055cd300045cd30005eac30, 0x5e8d3000566d30005e2d30004ded30, 0x5e2f3000566e30005e2e3000460e30, 0x527030005e3030005e8f3000526f30, 0x5eb430005ab4300056933000567030, 0x5eaa38005aaa38005a4a3800496a38, 0x5a4b38005deb380051eb380049eb38, 0x4a0c38005eab38005aab38005e8b38, 0x5e8c38005a8c38005a4c38004e0c38, 0x4dcd380049cd38005eac38005aac38, 0x59ed38004ded380049ed380059cd38, 0x5aad38005e8d38005a8d38005a4d38, 0x5a0e38004e0e38004a0e38005ead38, 0x5eae38005aae38005a8e38005a4e38, 0x5aaf38005e8f38005a8f38005a4f38, 0x5ab038005e9038005a9038005a5038, 0x5eb438005ab43800569338005eb038, 0x558a4000498a40005d6a4000496a40, 0x49eb40005eaa4000566a40005a4a40, 0x566b4000526b40005a4b40005e2b40, 0x520c4000460c40005eab40005e8b40, 0x5e8c40005a8c4000526c40005e2c40, 0x55cd400045cd40005eac40005aac40, 0x5a4d40005e2d400051ed400045ed40, 0x5aad40005e8d4000566d4000526d40, 0x566e40005a4e40005e2e4000460e40, 0x5e2f40005eae40005aae40005a8e40, 0x5e8f40005a8f4000526f40005a4f40, 0x56704000527040005a5040005e3040, 0x5ab44000569340005ab040005a9040, 0x5d6a4800596a48004d6a48005eb440, 0x5eaa48005aaa4800558a48004d8a48, 0x5e2b480059eb480051eb48004deb48, 0x460c48005eab48005aab48005e8b48, 0x5a8c48005e2c48005a0c4800520c48, 0x45cd48005eac48005aac48005e8c48, 0x5e8d48005a8d48005e2d480045ed48, 0x5a8e48005e2e4800460e48005aad48, 0x5e2f48005eae48005aae48005e8e48, 0x5e3048005aaf48005e8f48005a8f48, 0x5ab44800569348005ab048005a9048, 0x566b50005a4b50005e2b50005eb448, 0x5a4c50005e2c50005eab50005aab50, 0x569350005eac50005aac5000566c50, 0x5a4f58005e2f58005eb450005ab450, 0x5e8f58005a8f5800566f5800526f58, 0x5ab45800569358005eaf58005aaf58, 0x527060005a5060005e3060005eb458, 0x5ab060005e9060005a906000567060, 0x5eb460005ab46000569360005eb060, 0x566e6800526e68005a4e68005e2e68, 0x5eae68005aae68005e8e68005a8e68, 0x566f6800526f68005a4f68005e2f68, 0x5eaf68005aaf68005e8f68005a8f68, 0x5e3070005eb468005ab46800569368, 0x5a90700056707000527070005a5070, 0x569370005eb070005ab070005e9070, 0x5ab47800569378005eb470005ab470, 0x5eb480005ab48000569380005eb478, 0xa9062010a1062010990620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0xb1882010a9882010a18820109988201, 0x9c4a2010bd882010bcc82010b988201, 0xbcca2010b44a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0x9ca22010bd8c2010bccc2010b44c201, 0xbda62010b4e22010aca22010a4a2201, 0xb4c83010bc883010ac883010a488301, 0xa1ca301099ca3010bd883010bcc8301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xa44e3010bd8a3010bcca3010bc8a301, 0xbd8e3010ac8e3010b44e3010ac4e301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010bda63010bce4301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xbccc4010b4cc4010bc8c4010ac8c401, 0xac904010a49040109c904010bd8c401, 0xbd904010bcd04010b4d04010bc90401, 0xa24e50109a4e5010bda64010bce4401, 0xbcce5010ba4e5010b24e5010aa4e501, 0xa4925010ac525010a4525010bd8e501, 0xbd925010bcd25010bc925010ac92501, 0xb4e25010aca25010a4a250109ca2501, 0xa25060109a506010bda65010bce4501, 0xa4906010ba506010b2506010aa50601, 0xbd906010bcd06010b4d06010ac90601, 0xb4526010ac526010a45260109c52601, 0xbc926010ac926010a49260109c92601, 0x9ca26010bd926010bcd26010b4d2601, 0xbce46010b4e26010aca26010a4a2601, 0xa25070109a50701092507010bda6601, 0xa4507010ba507010b2507010aa50701, 0xb4d07010ac907010a49070109c90701, 0xb4527010a4527010bd907010bcd0701, 0xbd927010b4d27010ac927010a492701, 0xb4e27010aca27010a4a270109ca2701, 0xac528010a4528010bda67010bce4701, 0xb4d28010ac928010a4928010b452801, 0xb4e28010aca28010a4a280109ca2801, 0xa4a290109ca29010bda68010bce4801, 0xbda69010bce49010b4e29010aca2901, 0x6ac8311062c83110828831107288311, 0x83483110730831106b08311082c8311, 0x728a31106a8a311083c831107b88311, 0xa354311083ca3110730a31106aca311, 0xac1e3110ac163110a3963110abd4311, 0x834c41106b0c411072cc4110828c411, 0xa3d44110a3944110ab544110a354411, 0xb3164110ab164110a4144110abd4411, 0xac164110a4164110ab964110a356411, 0xac1e4110abdc4110ac1a4110abd8411, 0xb3545110ab545110a35451109b54511, 0xabd451109bd45110a39451109b94511, 0xab16511073165110a41451109c14511, 0xa41651109c165110a39651109b56511, 0xa3d85110ab585110a3585110ac16511, 0xb3dc5110abdc5110ac1a5110abd8511, 0xa35461109b546110ac1e51109c1e511, 0xa3d461109bd46110a39461109b94611, 0xa3966110a35661109b5661107316611, 0xac166110a41661109c166110ab96611, 0x9b986110ab586110a35861109b58611, 0x9bdc6110abd86110a3d86110a398611, 0xa35441909b54419083544190ac1e611, 0x83d44190bb944190a39441909b94419, 0x9b9641908356419073164190a414419, 0x9c164190bb964190ab964190a396419, 0x9b584190bc164190ac164190a416419, 0xbb9841907b984190ab584190a358419, 0x9bdc4190bc1a4190bbd84190abd8419, 0x6a8e5190bc1e4190ac1e41909c1e419, 0x62ce5190828e51907a8e5190728e519, 0x835451907b8e5190730e519072ce519, 0xbc145190bb9451907b945190bb54519, 0xbb585190bc165190bb965190bb56519, 0xbc1a5190bbd85190bb9851907b98519, 0x9b54719083547190bc1e5190bbdc519, 0xa39471909b947190ab547190a354719, 0x9c147190abd471909bd4719083d4719, 0xab1671909b167190b4147190a414719, 0x9c167190a3967190a35671909b56719, 0xa3987190a3587190ac167190a416719, 0xac1e7190abd87190a3d871909bd8719, 0x72d0621082906210729062106a90621, 0x83d062107b9062107310621082d0621, 0xa3d46210a3946210a35462108354621, 0x83566210ab16621073166210a414621, 0xac166210a4166210a3966210a356621, 0xabdc6210abd86210a3d86210a358621, 0x9b948210ab548210a3548210ac1e621, 0xa3d482109bd4821083d48210a394821, 0x6b168210a41482109c148210abd4821, 0x9b568210ab1682109b1682107316821, 0xab968210a39682109b968210a356821, 0xbc168210ac168210a41682109c16821, 0xbb588210ab588210a35882109b58821, 0xabd88210a3d882109bd882109b98821, 0xac1e82109bdc8210bc1a82109c1a821, 0x72d2729062d27290829272906a92729, 0xab547290a354729083d2729082d2729, 0xac1e7290abd87290a3587290a394729, 0x9b949290a35492909b5492908354929, 0x9c1492909bd49290bb949290a394929, 0x83569290731692906b169290a414929, 0x9c169290bb969290b39692909b96929, 0x9bd892907b989290ab589290bc16929, 0xac1e9290bc1a92909c1a9290a3d8929, 0x729283106a928310bc1e9290b41e929, 0x72d283106ad28310829283107a92831, 0x83528310731283106b12831082d2831, 0xb3548310a35483108354831083d2831, 0x83d48310b3948310a39483107b94831, 0x73168310b4148310a4148310b3d4831, 0xb4168310a4168310b3968310b356831, 0xb3d88310a3d88310b3588310ab58831, 0xa35493109b549310b41e8310b3dc831, 0xa3d4931083d49310a39493107b94931, 0x731693106b1693109c149310abd4931, 0xa35693109b569310ab1693109b16931, 0x9c169310ab969310a39693109b96931, 0xab589310a3589310ac169310a416931, 0xabd89310a3d893109bd893107b98931, 0xbc1a9310ac1a93109c1a9310b3d8931, 0xac1e93109c1e9310abdc93109bdc931, 0x82928390729283906a928390bc1e931, 0x835483907b92839072d2839062d2839, 0x7b948390ab548390a35483909b54839, 0x83d48390b3948390a39483909b94839, 0x6b168390a4148390abd483909bd4839, 0xa39683909b968390835683909b16839, 0x9bd883907b988390ab5883909c16839, 0x6b169390a3d49390a3949390a354939, 0xac169390a4169390ab969390a396939, 0x83549410ac1e9390abd89390a3d8939, 0x83569410ab169410a4149410a394941, 0xac169410a4169410a39694109b56941, 0x4b1820003b1820ac1e9410abd8941, 0x6b182000631820005b18200053182, 0x639820005b982000539820004b982, 0x4aa020003aa020006e1820006c982, 0x6aa0200062a020005aa0200052a02, 0x6e2020006ca0200063a0200053a02, 0x5b282000532820004b2820003b282, 0x53a820004ba820006b28200063282, 0x6e3020006cb0200063a820005ba82, 0x64b820005c382000543820004c382, 0x5190a0004990a0003990a0006e482, 0x3a10a0006990a0006190a0005990a, 0x6210a0005a10a0005210a0004a10a, 0x5b90a0005390a0004b90a0006a10a, 0x4b18a0006e10a0005c10a0006390a, 0x5b98a0006b18a0006318a0005b18a, 0x6498a0005c18a0005418a0006398a, 0x5c20a0005420a00063a0a0005ba0a, 0x6e20a0006ca0a00064a0a0006c20a, 0x6cb0a00064b0a0005c30a0005430a, 0x5c38a0005438a0004c38a0006e30a, 0x5b9920006e48a0006cc0a00064b8a, 0x649920006c1920005c19200054192, 0x4aa1200042a120006e1920006c992, 0x542120006aa1200062a120005aa12, 0x4ba920006e2120006ca120006c212, 0x64a920005c292000542920005ba92, 0x543920004c3920006e2920006ca92, 0x6e4920006cc1200064b920005c392, 0x6e31a0006cb1a0006c31a0005c31a, 0x64b9a0005c39a0005439a0004c39a, 0x6c2a20005c2a20006e49a0006cc1a, 0x543a20004c3a20006e2a20006caa2, 0x6e4a20006cc2200064ba20005c3a2, 0x64b2a0006c32a0005c32a0004c32a, 0x543aa0004c3aa0006e32a0006cb2a, 0x6e4aa0006cc2a00064baa0005c3aa, 0xc000000040006e4b20006cc32, 0x540000003c0000003400000024, 0x1140000007c0000006c00000064, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x5bc000005a40000059400000574, 0x604000005fc000005ec000005d4, 0x67c000006740000062c0000061c, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xa8400000a7400000a6c00000a5c, 0xabc00000ab400000a9c00000a8c, 0xce400000cdc00000cd400000bb4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xefc00000ef400000e4c00000e3c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x108c000010740000105c00001054, 0x10d4000010bc000010b4000010a4, 0x112c0000111400001104000010e4, 0x11540000114c0000113c00001134, 0x119c00001194000011840000116c, 0x123c00001224000011c4000011b4, 0x1664000015440000132400001244, 0x16bc000016ac0000168c00001674, 0x170c000016fc000016ec000016d4, 0x177c000017740000176400001714, 0x18ac000018940000188400001874, 0x199c0000199400001984000018bc, 0x19f4000019d4000019bc000019a4, 0x1ba400001a2c00001a1c00001a04, 0x1cd400001ccc00001cc400001cbc, 0x1d3400001d1c00001d0400001cec, 0x1ddc00001dd400001dc400001d44, 0x1ed400001df400001dec00001de4, 0x1f0400001ef400001eec00001edc, 0x200400001fec00001f1c00001f0c, 0x204c00002044000020340000201c, 0x205c]
private def c_0_0 : List Nat := [0xc9f499712d058ab0aa6583596b8c00553ca0b3ea62d0000b3d682ceb28b3c002e15c4b8ecf2e2000ae71d540cca00177663cc8001762edb5198c002b9a63988002b9a77938002b9c9eae80064e572ae4002b9574ae2a4ab9, 0xa55998002b958b4ef332f25e749aa62e25e60015cd31cc94c96153b5e549979ac1cceb7d6555e5e6001612c1a7d539592dfa4d99c002b9a634eed72e8595609798005e6bcadb2f2000ae698e64a76ba571e66000ae57a532, 0xc8d48f06e1b01386b0be06c8f8230660b0120030be18c2e00322605012024002b95e6aca98e64ccb4fb33528576b096cd8159f9a158ab6ac35516ae69000ae698d3b58aacaa6544a50b5974538cd00015cd3ea50aed6ce16, 0xc3802800605aa1540002e45a357ea4800c30b91720005734c732665a76b1579ab2cd2ba69a2bb58560567d4caaf86ea4ab6a70ba16ad275e6002ca58756ab56a4d4e5635240061858d86c00644c318600053901386000644, 0xa8b51ab2d47a98b3ec0e1f5d14dab3633acc0015c2afc66002d757158387c002c35895d6a3800c318dea300057187ea2800ca8ae15c000a8b51aa3ab857000319633aa002b03634c1182805000aa18c80480ac2f87b0d61d, 0xae8b0eb90005734ed79531acd98eafd32c9f499712e0c6987d67e50a9987c002b9a6359b31d53b0387f1a00057359a98d3bc3eba2b65a258387c00566c4f8caa4d66000ae6afd315acbba9dd40a558e6a4ad9aa18d805638, 0xa87523132b35660015ce1fa76bcab3555a636dab8ae6ad78d2aeab05634dea46265678d0002b9ae387e98d66cc7556afae2c6eadf1a5815c18d0002b9a6951319d73ae9502952d9c6e0015c655ae80032b572ae6002b9573, 0x5e16d178000c9d98979d40cc9575682e2acc0017a2f2a800015cd31a76bcd59ae9aab86d65e05aaf51d798005734c69dd5facd55731af2c3f8d1745a8ad8b9ab82b3aa75755bae2a694e319d73ae9502952d9566001582b1, 0x668cc800331664ccc7c331000dd1bab76434c68003596b4d6ce9319000c618cb1a108c60002baacd943292f0c3eb3f29e34000bc70fe1f000aea99664aa4b172861f000aea99664aa594161ac4aeebc4002f15e0bc0002ef, 0x6e80007c0f91f4cd87d0006b4e758ab1809adddac852604c4dcb89e502cd1cb0c66b60018ab1809addd99b590a4c0989b9713c0d580b5a00021042b1b6b2001bbb15628c0d0d09f626c04280346c0ccc00036604c4c5909e, 0x628c0d8089f10a0004208510cc704200055aab155ba45560017ab1862adb1bbb146068684fb136c0c04273a426a14584afa146db0003756d8135b600073ee81d0aab6ea002dbdce5eabd400315630135adb966061407d302, 0x3a8749af1d2000ddd8ab18664dd1b6359070c0989a1a13cd8580aab09edf04308503ae2d560006ee2158ab18722930430336c4135c5052628c0c4f8c8668218003186f4e05c184d6c40e1818b1168cd0430003e0c4c4201e, 0x10c0018ab183a60cdb13770a0c09898c613ccd15600062ac60e98336c4135bb81d10ce2555850714c4c1121a62875000315630ab1b11d309a075bd1d3000dddb135a708215adb146067c47d09f648cd0e90c869a74c001d3, 0x626df44f035602ab00001d066df87c8005587518ab183a60cdb13776f8d307c084628c0d9989f73ce119a2813e2321be8f8000749813131f0278c2b0364ac059181f1f00007c0f96683e0002ac62ac60e98336c413443389, 0x2400017a92010a0018d33110c275820851f02118a303016080058005eacd198b2e72448010b095f402c05800634cc44309d668c098989e1f0001bb9d33a82187c085724ab126086000c558c01d6ee0cc7cb84666d6429302, 0x4367c981b2e3a6cc0509d4216d3c9ab696d613c058005ea4d49a8005ea42c85800676c241cb610a414dc61d4000214f9b3b6120e5b085209e14dd21d300002d8931a6622184eb041080800f314606cb9c9085042c257d0a3, 0x26a14584afa14674c0036a6c00d81a39e3420dd800a36122149ab4f3a600005b1a6622184eb34608211813131f03e90db12240d30e918764ac98110f8000aac623616be0d490000634cc44309d608bec05b12240c09898fa, 0xb74211871d2bb77718d3181f4c900f1d4722e480e9ef62aab000085042c257d0a33a80010d21b6ee74c002f5b723e0002f5b702180031a6622184eb0466802c7c31460686c7d09f626c91963123a602c001d30a0139d23a2, 0x6705d0ba8002ec5d0ba000068dedaf9f130cdf5ae281344e795680062602c430f8b7576eee319bc578d8c01e55a214109745f4ce05703473ae781999d61e5d4001752e8d28ba000634c61c8b9203a7bd8aaad00002c430f8, 0x634615ae18462a74d7b8fa13cc959181f558000ba10f672ce81c1d30005d58a08462602c430f8b74c358930c30a5d80000b10c3e2dd1d36265d442312618c38c317500002c430f8b74c4c4230e3a4ab17c175698aac272ad, 0xcdd828356240017add45580017add12ec0017adde2ea0018d00b10c3e2dd3192eac504230d626748bb2ac6ee611ae30f55abdcba10d672cdc1a80b0003e85032564c089568002ec02c430f8b745d58a08461a74989b19, 0x64131bfb140005d19c9d261cc618c80bbc0beeedddcbba5d6efdd02ed74ae9aacbab759ae30f21a0e1891856260d53faf66c02c555b25044c99a704d628dbc1100013ac7aed5d7bb37618a000738e7857039600be888313, 0x64e620001d261c210113065ee61d56b0f044000e930e630c6405de05f776eee5dd2eb77ee8176ba574d565d5bac5d19c82230861d9edd762ac4d4019d6c8088000354fec51b23601f2aac26b6f62a0018db1cbc97d6fd81c, 0xbb77700582255a74d832f73103e98632503e92da5b2309e3104f3616f80d4d03660440012624b72492c001d321ec20e9800044749870845f776eee00b6b8c3cc43062e8ce41c362674c4c9ca7f6c0ab4001856f26204e1ee, 0x6c0ab426dda6dcc4c0034e6fc6815680010a4d48834f2200004221a60c5d0e910f610ce8ce838340d11b05d7556075a6b9709a870f8b927162140634a0180017a80c0180019fb7126e8700021a438de50d0003a4c38422fb, 0x60c4418c319ba05dae95d3559756eb10f6b8c3c86b49bae486ec34ebb24e589b13000088e930e108c618c80bbc0beeedddcbba5d6efdd02ed74ae9aacbab7590d306018d718790d220d29a4dd7243762ecb13272d3806000, 0x626d2886b5c6186118d2ab26ed35a581f0180004221b60cd28869d26c0681a41a1634be5858a264a08c0fb506340010db6e6c074826aad03a7d2ebb2567c28851b226340017dddbbb802ef05dd2eb77ce930e1080880621b, 0x626000c4a1a610ce8101a206ce49b024a556df4880005f776eee00c61a21183af81f4c90ea30e6b8c3cc302064cd445118a6f20880031863202ef02fbbb7772ee975bbf740bb5d2ba6ab2eadd63a4c384202201886d83110, 0x3123e90d3246707518d0206280781a38506ec5cc509c64e75000313434ce00630d108c397d80b7240798a30c06c619c337906e6284e3006340000630d108c397dddbbb85d183af81f4c90ea022220491c901e244c3182986, 0x738e7857037600be88931a000c69b099f636d382685072cdf01981e708c680002003ad31c104e0a00cdcc31b000aac9db7c69c0818d00030cc159b8346708690d8004368690d0006260318688461cbeeedddc01644583af8, 0x6260318688461cc618c80bbc0beeedddcbba5d6efdd02ed74ae9aacbab758ea35c61e0888721b634c6d9c036224d25855d706e0759db863dc5d8000852244d5a7912000bd98289e648080f839210a0858531b000c681b034, 0xbbe0318688461c449a51383a8750002f5630aad8cddbba0c3aee1d2ba2c35a65d2ba7752eadd63a8439a4b4abae4309093b69c7500034b618078ea0002ec0318688461c02ef02fbbb7772ee975bbed701110e224d2811000, 0x2ec0318688461c02ef02fbbb7772ee975bbe449a510e6187515630a3dcc3d849120007b810b41676d30c4aab09c145b0b57346c3c0032769e30985000436d84c498a682ab0001a2346d210d8002ecbeeedddc017782ee975, 0xb8b7f4895c12eb708bb0005eb70cba8005eb71089000bc202c26000b8173ef0de4bf660cf730a064002f25f5bf60701904c6fe070005cf0180880000c0440300030d108c398997604444983989434c219d33806c08800022, 0x644d4ea5fc1385d98730f6260000580c3067bae3b27b8c270895c12eb70987800b80dd6e42ac618e5586b0e000cc58c0af066c1186800734e6dcca7f61800198b1809a30d822ac0000309a90bbf8c9cbb0853a80000600b, 0xa2c980030969a92c6130a63208c7d324634d8583a802e8df17b85164c0018e2805000013fa8173cc700033b6128698d31b21ad7887b226822898d000670c181bb1b000d019089f634001a6afe046c640024a49692c0004c, 0x500d859919e6bc681b43863e8ccc003856ce7c599000612070063263397d9965f764c0017adb8b736eede5f6b7b7e2fd5f9658000c199c67667000309038ceda6a4b64d80f020ae64ec64118fa648c69b0b075005d1be2f7, 0xc0842c42b2715cccd9f13a6b2c917bb5a670d6cc298862c61c27311744140c40006bcc40c384e62ee882835b00092d99b3e648a01b0b3233c0d18835a0004d6fddfc2ec2159f051274bddac80064ed3c63b3e00092dbe34c, 0x689726e55cbb99735ad3796827c48634e242e45c131906e3e981331000c259da1a63692cfa34e308431bc3646947c556b8b6984ddad0006fcd88fa353001701400396f8c0c288fa604c980034d496c989adfbbf980da9976, 0xd3525988b817057ddc22ea44ae2dc6b8ec389ab09676c99b0a1a636cc5ad051272c09ad8c63100009a8c7644d6c005c069a92dbe34c06e685810fa166c6593b5a000c259db61434c6cba30eb80c6198b4d496d4d86b0c, 0x61c4d584b3b6b8d31923266cc3e863b616fad4d81b0d046c3193b695f60000600b216671b48000997017ddc1b845d4895c5b8d71d87135698c91930c718cd859121a272c6db3000b8092dbe9a3072c0c7d0b5604c9c10b5c, 0x498489a53202164945832773a2cd0e000724e40929ee682930003086740cd55b7d72e1350e1863e2d2d918c4438000423075f06250d0fa610ce9921a206c441263606faaac88000098620e95c0b82beee1175225716e35c7, 0x6a67d7e35d13c310c236d6ae1349aba24980014083960031da7885494e000e8ae65cc380038d71ce3d2524a000ce8503226902841cb0949800085a1b4360017e80c016c60c4a1a610ce9831a2066871b034c16492dc181d, 0x308821c67286cd12fd1f4be18c34c498c189d34a6904dc1cb0b5f431dd1ba409ac2c0000c4366899d318274d3c42a4a61cd19ce39e26e0e5d1b98600134630ae6084e80019f62ad74c230e0006899d0a05f29318739e, 0x6004e863b0969e270f732d2740008821c6726899d2fd1f4be0063184fe2818aaf94fe000d133a3e4df85004d0a4dd5b79846a8c54f9b5b6c6d58d1b15000cc1c30c7346d3d8a80060c489a53462164953fb2769ed8063a7f, 0xb7a9fd9132710a9fc000a118e2b9b1a7f0006899d0a05f2c55a624c4980008719f68c4e800318220bf47d2f8438ce4d133a6169fc9d0a062abe4880004960310d9a260c4e9cf34833e495a813a0000310d8fa016a041cb60, 0x502d313f800674280f92f96fc135bab0a3e6085b830926aa04001a26740310d910274d74c2174016c617eb061f42817ca4c6062187c5bbb789fda61f26fc135bab0a3e6de04f1f06469300033a140be555b6f09adf80ea4a, 0x498000101f261086c001102e8030059a2436ce89d35d3089304231c6709fd921f2502c2da83273e02d5bc3031384e8001f3042de1849f010ae4185800690e1842821720c400f2810002100600b6303e9818861f16eede27f, 0x3e608584885720078f831601a0009d361556d3088318724078f831460a4389c24c4fe0cc0683601a001862ab2e803005b18686e5826b71718e88c200d6ba670068005ea03406800674df8c204d6a89fc003656da0cc26b7e, 0x694c2c0013a6c2aada61f301abf47d24b22003005b186f2de0c20a06a8be426a7f066c31c1b696ba439a508527979596b886c77985721b6537a2f75e9bdb7a940deb6160017adec5020017ade74360009d361556d310d80d, 0x1a0009d361556d3185b923e00357e91001802d8c10e270c552635d306de5bc0a0640be4068004fe0cd9000033ace8c20a0498be526000618d95b4b276ba284c237962a00006afd274d8555b4c220c2c4f1f0646e4087085, 0x9a9fdb700d000e49c802110a7b984b0b000d8555b4c040c517cb0803c0d1bd938694d188593c164d3c42a4a3ded94ce8af6509300013a6c2aada624b630034f930867407419b8301a0009d3612200318580d69442c9e34f, 0x24892d559396fadf8d11100002117c0fa648441bc98613e4e97e01e03c000c309f6464e80018a146c01938212200008817401a6250d21c610ce99c03601a0008817401802d8c13a6c2aada600d60cce12630b03cc501b37e, 0x24ad759534f21831db00b36d0688ceb445f800184b3b6420e459b7d6c0aad7e0001662c1b433b73a42cceb5d4fe00125b7e6e66885937d66014c92b094980002931462e13c29b4b6aee8c9110b26cd250e000344c709d000, 0x1382cd8232d1647b9c324c00092d0d1106c04e9be9242223e97c189438629ae90c688675bf05262813da5b5724414da4b0024a2cdc321c00092c88360274df4921111f4be10e24c4fec8d7e122438001259111f4be17e10b, 0x5564e5b11a26fa4e9bc9863e26280f000696c8c6218a000628fab2769e31c9d0002223e97c21a31203005a4b248441b013a6fa870c3379314930913927207b8880006f292d82b3709e2c1b8852498c9d909254980007d00b, 0x5f80007d0b55fac9c10a7f0001318481c676620e934c6483e86393a3460e57c17463687088b5e21cd019089e498000e900d694d788721c0007499234c6c2df40f34e3e8de4f89863144e80000d2226250d01e5fac188834c, 0x26b7eefe17610a03085b5967cc45922fd040c2c0004c31074984b3b03893125b7d3460e53faf8438bf088b04498001af34e496c240e318676be0ba21c21cc6da03493e47c090b6265ee04198af5fec10002f85fc67c88b5e, 0x73cc2c0004c5f6620e924c26b7eefe6030185db0210b10ac9c5730b03c035b0911344e79b419f6ba430c233d498000262fb4984d6fde03c0803085dfc2ec215938ae310749a735e616d3199b7d50067db03856ce7c185800, 0x4febe0ba21c21cc6da034926cdd46130a642279922fd042c54000fa4fec913f8000989317d9883a4c2d84b3b03807806b612220e583b0b0007489ab75bf77f301b1801807806976c0813485b612222158a1a260ec9c1a8ae, 0x185db0204d21621588b596bcc9da8b4c15c92d8ab7d248a01843603e431c001d2698ccdbea8033ece1c2b673e0c540004c6169317d9883a4c259db156c2df50d24b636d319213918e319910c7000c240e33b3a468c1cb5e, 0x310ce54024c726beee45c1b8f70ae3175224620003276142b9c9afb000749a62806c0930d136870c7c9260006bcc44cf83873c930005fb3a4079af31130c1498b3a209e6200004c3107497da4c61631c9ab75bf77f301b18, 0x6120718c33b556749a624b2e88709db1b222d79a710e3e4d01a4b623e0485c1b910660857fafd15e3e997b04000c240e33b556749a61a34febe10e13b222bf18224c000130e92ab26a4f2fddfc6a45d88588564e3257c053, 0xa60312619cbecc5981b2cbee6200004c55614d85974636c300e00c6983e864afd06ee4d9630d62adf9b11f262c0009d8c8644c54002f860e3e90d2fd6c00dd85800310c2429a4c556749a63045f03e864afd64e08526000, 0x4987519db164980007d01c556c5993b1a60e5d17b82106edf18b0000980315599c342c31b037c7268699630761ac55bf3623e4c580004c31014d7f0c91f4070062ab698bf410b272166719db16498000261d2310c259d81c, 0x620c258b0003109318800004421485b4f4980018993c3100006381f27800155988498c249a93cbf77f30180c3a85d8858c910abf992884496d31be280672c599919e6a0c400f81f0002cd8160415cc580018803814d7f0c9, 0xd79ac10d272d29978005fac9010b2e000089a781c630aac7d319640d61930c65fe135baba3188cd05732865a0002632c650001ac32b18cc98001d20380340f1116c2c1c1cb20000132e2b1c001706e13170017900e032, 0x6a6ccc002ac746cc98105009cc51990001883199a33200008afb328beecc00004c33867000309278d8da7b2d65ccbd7bb1b66061daf35830a141b931409ccbc0013c6f2dccc28506aec5027330000cbc87b4a26e435abb2f, 0x274000112ab278d8d8481c65e6718633062ec34ba912664ccd8e3463460e5a82fe0403e9810200000898481c65e6718633061a4f19937e748e715588409cc0d8a3011620819893a040000265c76a0000265c668c001beb61, 0x60ca00ba33966200011363346d3d97b09600216f231c2ec44afe17562e2b9941a30000841bb7c65e000110846c642cce309beac301bb7c6c0e4d9430361a4e8d1b736fc7c8d180055868dd19a300032062b34346001ad35c, 0x69ccac64333000d8cd1b021f4c0d84839662d859cb0434292d92b3313cd018090e09ed29d2346608001beb39276d180009e3e0c8da00006e4d009c333000df1a61a13420019cb61612d3d8233260800192afe046cc800360, 0x62813da0800346cc5a8341644d28502fd5ee61c86b5e6a0000d1b31496d3d99b506a0001803631f4c94e9350140cac88b396160e5a80001f4c95803636f2dcc4f346654c841c90e60ed400024b600bf57b9d221e4919934d, 0x44c598b975224c718813c040ced821a3434c09b00fa166ccda0800612d3c883326987499980069e68d25b50434d81832802e8df5a0b331f4c957c1106bcd60c30526e4c5027910000d05910a264abe0c4b5e6b061829372, 0x306c9d8533e146c09818846b20001900b01860d8c375bf8d48bb3613dcc3d40327b9027186393558cf9d139560413819b145580010d032016030c1dfc2ec7b987b27b9028c4e394606a0042360604cf9a90000987b9a8000, 0x222d785180061a2d1ceb34162cd000032016030c1b2767c285b033e0000c80580c307706e1175225714f7327558d85bea1a6b228d25b60606d304230260c2cdad30d340e75af19e6b8001cf34833c43daf35a0000c80580c, 0x242d940004c06427059b026b80002601f6260c8420375f43244e3036680002603201860d89b2767c271810a3108325818b50000c80580c307706e1175225714f73276b8a019f302108c0c5a8a360ecd1cf386690499a699f, 0x306aad40334672d70ba30064e14db3b34000c197b9f31f4d317f1d26ce0002601f6260c806183630aadb0280668c18ba3396b8c01938533dcbe185a4a6ccab46432221ecadb300003ad9486b5e21ec89840a26cc001a5349, 0x682d4051b4f16ac9d9a1246820002601f6260c806183630aac6489cb82c0ee10840a65d581112143715833603dc5d1403396b8d3125b2503cc45a881d248e0da430d248001ad30d340e75af19e6b80002636643407c1900c, 0x898b3172ea4498e310682d44ce13c040c309d30d738684001a36043e981b63612c110d3601662c190b01274d30d099e6544e8001a3434c19b1a4b2744899284f646dc8c313a000130c1b51000c58113172ea4498e310, 0x62eca05736b000c598c36a000c3d919a1614da00030162d7f2e4176620c3dae30f000c04d08206764f05735c6b800191b16666441a0b4c6b80018b13c3463e97b974220c69be339500d040030162cda591800342c5998301, 0x33ade5841f103ae40ce8006004f1b1a1a6367d1b918455adf9b219d33a001a7b003a4cc85133665627c87b786e4be4c20c509ad55b90006537b9bb0000997adba0000997a5b68006c2c1c1cb6c00008af231c2ec44afe175, 0x6026859193c6c62b98034f664d3493b6c3e2289bcb7700008885988498dad8034f640d359924b24e3e99236c33a7d5b20000444f1b1de4638448bab172ed7f1940ae494c62f2de64377a1b6dea6e8a06f6b766008698d90f, 0x5fa68087b3a144cd86289f6aed7ccf382000d9d7c174702001b0b7d3eae00003606f87cdbf800098271bd000342c0591b686d4aac9e35c6c693057364494c0195b5864ccb8e934d6ee49dc836c03a7d10d3086364e4fa000, 0x700c29c1800064031a8b4f6a0dfd8e280224e00bab176f4c01c1023706c94e901e01a4459cb82000a007d2fd5ee68087974674ce4513365f2314293a47060001900c6a2d3da831c2245d58bb7a6fea01c03677025d07d339, 0x6cc00019382626e11c2b7a248c09b30a114200189b84064031a8b0064e14dbfb67668e140004c6fe0c8061836ce5d17c0fa5fad69b38006b4681af10d33cd1dad000064031a8aac70628d4030a6fee1000032018d45560a3, 0xc8daf358704e1800032018d45a7b50638448bab176f4c01b337f500e006438104614992b143a413da62fd7467cc61b0666a5d0583396be619c1000064031a8b50638448bab176f4c01558c65fabdce917469a7d411b07, 0x700e25c61a066ce786299e6aee34001a1646da9bd3276a09298037f7142858a0840420d80eb8b6fce300037f698a00e93805fc321c58006fe2841b821068d31cf1a071400191b2b6b0321c4800342c8dbd0a170acadc3388, 0x646c58f9353000d3c42a4a63068db9b583e4df1a62803a4680c3aad60c074ba10f672be5a98a264a7c80024b24ac197ba1a30e7c87d37e64a034d11116727c8001a371ae38001a16d0c8dbd300710085a61d2664cbdbfa80, 0x700a00630c3648cd4e934d6327d458b076be5d0c2b3872a001ca30172ae50002f5c02e540030f62d809ca000722da197393000e45b4332724001c7b23600e44003013423085737a620cedc7800342c3db58c26f4d8c61000, 0x60ec919b17424e48c58b38686c899b90c30ad7493000064031a8b4f6a0c708917562ede980021556e01400840a0c5027357746e557c93926cce10d307222d3493127720d24919260000c8063516a0c708917562ede9802ab, 0x138c018534d63292c118fa6f8c1c289745ee4d80032364ec005a1a26642d0002ab24cc4c288a35f4de8930005562101900c6a2c61a7b507009298e2802245d58bb7a600084933a409cc500e8f9720df8d134d6327d47d0b4, 0x46749a6b9b0002850d39b5fabdcc39743a6c1dcf800064031a8b4f6a0c708917562ede9802ab7003e98cb9a33eca9ab8c4736000e91a201a445cf307072e68000b56feaada69363eae64003615000c80580c306ab09a8a3, 0x5eec40002f5bfee8800316342c0591b687404f1ae3633e42b9b2300190cc9d0800342c8dbd327718499b32ab7002d1b1280600cc9cc8a2736e80000a15560c80635169ee014039f6705d1a831c2245d58bb7a600e6d83afd, 0x646e3d95db8000c8daf5b7000da092ba4000685ca36862cc8db51d2742c40613006643e99b13c6b8d8cd19f26c8bdc6290f746be426b3b000c5998369621801d15febf8c29a813c6120819db2f15cc8995910666d307d10f, 0x18632659100197d7659000168ed25a55d8bb00065859d63c0058fb21645672ce000ae32ddc600186322dc400157ea7e1bb8600302d58b84001c7b35b82001b501db80001c7b6a646dcade800722db2dd00071ee26dc800, 0xae971b24573caf97324d8fcb39772565acbd92ec8660b2368ed25afb220015c5afb5e00157daf5cab1e99d545796bc005a5a7b6bc002da57957ad280055ead2a75545a4abc002b8c9b690006615df68c005afb616c577aef, 0xa260017a93126200026211b600030c21142200026217b5e0030c21742e0015cd25a4a000061122eac5d8890b6ea000063186b0c018884d6ea2b994311000ae713d2ab48002c8d35b460015cd35a6a0030b626c4f8cb1d5c4, 0xae02b857000ae0d41a8000aeab32f0a7950292db1a4eb76e20005755997853ca654ce9eaeab6200189b845755997861f59f94e9e540a4ab8aa6e51a65991752aa9c36bed84de262a8e2f5a85cf6b6daadb3d757289917, 0x3a4e79a435a5fc6781a35d654c50860c503ad25a5aad62ace50d20367944ee21a80af726d71cb0f6f51c3800b90bc30dd835c94d7322e9a6560692ab65ad63abf2ddb9200302d72b8f720002cec66ad2acdc7000ae15a2b4, 0x6fec71401127005d58bb7a6000841bb4c3a46817f39e33cca9ab8c56ae00093084064c4dc23876f432581b870016455d5665e187d67d3ca814957154d24cc4dc228f1080c806351630c01938216a0dfdc3b4c494a001b9a0, 0x1644e92baaccbc29e54035015ee4d13104745eb5ca000ae5eb3d6000aeab32f0a7950292daeb30b7689800556ab15d5665e14f2a05255c587d67ad141ca6ac1a95411391c380009883907000064031a888424ce1da7b50, 0x494bf4cfb076baca8c50390461841a90c628d159e8f9272ce04f387b956c6e22dd54aba8411d1b3cf716d9b2b67538e4079528f9573da8b0172c3c3fcb987a1d9d161828a647229001860608c10001304bdcc000131095cb, 0x656678640a273aab5840af242c7dd9800064031a8b57142aad14b4f7367d5a69d203c8a4005916ae28555aac064031a8b185755997861f59f94e9e540a4ab8aa6e51a834c989b83146a01bd30a732c01a81d203c035cd111, 0x81373400032018d4589a80706cd0923276a05dafe2ab5f414db3abaaccbc30facfa7950292ae2a9aa3dfe5ad5b765d68a0eb06818378667eea6949a039af2380004c40c8180061b5c960dfe000556c9d800216986801b35e, 0x5f414c1900c6a2c9da824a556d9c10b4c3a4bf8cf39e766c1c1b31468ed695d5665e14f2a05255c587d67d325cf23b02dcdaad570db0633801b1efc8e000aeab32f0a643b0b38fac3eb3f29d3ca814957154dca39906b14c, 0xbd4801000007495d5665e14f2a05255c587d679b67be6f6e83e17ee1e8eedb3b6924d20bdf000130bf5d000019831d83afab46e78003a4aeab32f0a7950292ae2c3eb3ce006c5b7600db0637bf73800313500e0d9a124, 0xaccbc30facfa7950292ae2a9b505efd4bb00358a61c90f4f8480ba77eefee49ba7000131064930016455d5665e187d67be12f8b3ae459234c00c49bd474e155d380057200c01800570698d30000985f0be00020240167101, 0x698748cf2fe73ce75a38c806cecc57aad628c1d8fb356524e090b7b6bec2091c8eb9d73dd382a0df6796edb1b3a04defafa000aeab32f0a7950292ae24a287a7dbdf000ae10f21e000ae128a51001646e73072467497f2ba, 0x74e0017a932264000e921a03cd78cf98668ed7dc1b83000ce1b0137706001802ab632be0e921c5fa445af32b21c319b2b4e43800189832018d45af3185755997853ca814970fa80706aad9a1245f4c9d958536a0d9d25021, 0xae5710840b20e5e739e0da0e18a5d2000ae0d21a4000bb968d6512600049890b28240002b9a76bca98e64ccb576a9ae2cccb415be4fba20015caf3a639929daf45d3575712d0c9ef7e4700074f4d1ef800cc760ea9ab7, 0x600145cc9d25fa3e90e380072d78cfb9e070cac6334e73a2bd8f921610c51c1b3524031194976bf8ca0992a417f239efaf25674fae8d5d5c5692a629951a2420b10185e6f24f1abae424cd61a431d0b2d9dd21526b68e9ad, 0x9dc728d5800098602ea8005e793a472f2abab8ad253e567989efdd35a38d6ea0005736931ce65a63475d3ad11275431b638a8d74c002b9576b670b52aa3a003316645e754d67e65c9c0c98980c6a22d5bfb50494aac51b7a, 0xcc599179d5359f9397955d5c553146da454374732832018d4589aab146de9c03006a092828b993a4bf47d21c072d78cfb9e656e7457b297065dafe1bc3572785d29a8586ac00665064032eae62cc8bccd5d72aca6b2e5db3, 0xba86acd39b7afa706e91ab000bcf2748e5e5575715a4cc42d5bfaa156774732832018d4589aab146de9c03006a092828b993a4bf47d21c072d78cfb9e656e7457b293570be538e28586e4e0aecb3a6e8d580091cacc5ab7f, 0x9be1f4fc9ca3940015cbec39400026214374000d6e62cc8bcea9e4e064c4c0635116adfda824a55628dbd3000a2e64e92fd1f4871c00396bc67dcf038656319a739d15ec7c90b08628e0d9a92091cf7d792b3a7d746ae890, 0x5d0b1edaae6b51602d32dcb3967968d9c000ae698d3ba674f57449e001994dd662cc8bcea9acfc9c0c98980c6a2e645ab7f556e0051b7a600d41250513a4bf47d21c072e0d74aa15e4aceaeabb5c5596a6666b96a342ccee, 0xf55eca5565b2ad86a94ba9f27ad35862cc3ae0310100198b32032626031a8b9916adfd55b80146de980350494144e92fd1f48701cb835c8a86e5d9c9dd698002b9a76bcace55d5854fa932b2b380015cab4a634ed6fd27, 0x352051e7492000ae5e73ce000c4c5ab7f55628dbd032018d4595b80600d41250517327497e8fa4380e5af19f73ce7457b35070c51c192018cd398f921610243329bacc599179d5359e2799c32968e5f0db90159d81713550, 0x5e7996aaabb8154756cae2ac102800662cc8bceb2d72c2d54d6792221c7497e8fa064031a8c9256b52319ab6aeb61ebf0ed5ab0baa61061aa52e0540a000bd48310600198b322f3aa6b3ce9594b0d5f55b1de5a752249058, 0x55628dbd3000a2bf5c03504943e90e0396bc67dcf32b73a2bd9a838628e0c9009e35a6ace5662cc8bcf32b38188dec6334e63e48584347120406aac0a5775945eda4ac0b885e800ccb9881900c6a26f0dcca785c2f45e800]
private def c_0_1 : List Nat := [0x656e7457b35070c51c192013c5dafe1ad3566e8e50bd40cadf02e2600f55eb92d9b8f4a17a2059256985e8005734c69dd58abb94327ab7a714b9742dfa7b698002a45513c249000c30aa1540007327485ab7f064031a8b13, 0xa80bcf029ab35a8127120500186148204000130d69ad001861021ad000131001ab0004b897ace25e0017a92e25c003316645e754d67e65c9ce64e90b56fe0c806351626aac51b7a6001457eb806a09287d21c072d78cfb9e, 0x93d6395b50400199559af3c9d502aeae2ccd98b322d0575692a980c630652e81c152175aebd9d4a0934099dda08774002b849a934002b9a634eebed9756f54d775d7bae001732edb5175c002b97d1758002b9976a400064e, 0xbf8ca125572acb72e6f9db3f2776771a736f74abe9a700198b322f3c9d502aeae25a0aeaea504b49995bd032018d46160e2baf0beeb5d50db3bacf2df9dc00026094bae0015cd31cc8bce9dc8e5e5575712d0c9eacee8d53, 0x59f53332b1466a482473dfa7cacd50ab751a241029a72642fe0b1a700198b322f3c9d502aeae25a0aeaea3df064031a8b7a60199559e660b3746a99d25fadfd55b80072d78cfb9e656e7457b35070c509009e188deda8176, 0xb2e3a47016f82e774006181d23a4002f52084100003216ad40bb5fc626dfd558a36f4e000635160092828b993a4bf47d21c072d78cfb9e656e7457b1f706319a7038242c20f7b6fcc599179e4ea81575712d05742f497d53, 0x146de81900c6a2cadc03006a092828b993a4bf47d21c072d78cfb9e73a2bd9a838628e0c900c669cc7c90b085e6acee8890cc599327540abab89682bab499944f338188deda3976bf8a90e52d9576406b2c0a2086e4e0c2e, 0x6bc67dcf32b73a2bd9a8386284804f662cc8b415d2a4394c7c6334e242c20f7b6f17a4bea9acf670311bdb47650406051043286f2403e00500a000662cc8bcea9acfc9d502aeae2a9881b02d72b4d71d028006262d5bfaab, 0x15ecd41c3147064804f0c669cc7c90b082ed7f0d39ba5487296c9ddb5f249028900500a0001a7064c4c0635116adfda824a55628dbd3000a2e64e92fd1f487332b80072e0f275402ed7f0eedaf3752483eaf3abab8ad22d9, 0x9242f40003201685006183434d49524e76b27d5a6b7d3a40794035e670618cfb376be4dc48000cc599179e4ea81575712d057569332b993a42d5bf832018d4589aab146de9800515fae01a824a1f48701cb5e33ee7995b9d, 0x2020015cd31a76ba73183201685d7a0bd55986d65e05c4c022abd7200f71d62d5356f4d16c89042969a49007000ae5560320174c69dab35e8ba50bd55cc786d65e05c4c022abd7200f71ea3e50aa793d5bd345b22410a5a6, 0x56cb82ca2b5a6f4b5732dca7469c002b906402d0a531a76ba731a175e8ab2c0c9259e240ee8005734c69dae9cc62f69c2e8a4f4f56a90158ab0aa658159e69c002b906402d0a531a76ba731a175e8ab2a9d5d59eb7c48492, 0x21abdd0b80057360d70531a76adb19d87b295395aa055cd69e982d25b967502800a494e96e205000ae698d3b5d398d7a0bdccb4d0d39ddc9f499616505c554ea62cf34e0015cd31a76ba403d83cc6bd05e9a73bab0aa9d5d, 0x13cc90e60003a4c01af35d6546d4e64a86a473000032016030c1aac26a28c4e30061485d8c9d233ed79aeb2a36a732543526b200254851188bf5a90005000c80580c306ab09a8a3138c007d0b1654c84cfb4d496df192051, 0x5580c80580c3064d451b0a13999698d3b5e8ba7319a75c601d59583aa75755daa43bab8167d72120d8502c9e2024db0b548afd6795aadcb26d64e6007000b7140032016030c1b003a4730d49c1ba4c1cba10e670cdd909f3, 0x6402c0618326a28d85380694c499bafc42e85c005b5b6cb1cee800ae55d6ab2bc013888e60005700270b572c2f8870d620c3987b0e809000ae41900bccb4c702e06400a315de0874f828809a70008494fcd82020015c8bd, 0xa7601d7955d5c5997335a434f85ae9d48a6d6a10929f2033949bae3000ae5715a406402f32d31428831d39375dd5f6a9ab726e0015cae25580c80580c3064d451b0a700a00fca023fcce1b021726ed7d352529764dc002ac, 0x6ae79cea614eb32d308005736005eaac06402c0618326a28d85380500dfd46d3b00ebcaaeae2ccb99ad21a7c2d74ea45315c6bb6a9d6556f61950a122033949bae3000ae6c00bd5580c80580c3064d451b0a700a01bfa8d, 0x63199698ab4b394f33455d5c5533335a434f85aa45d351a730eeae6b00b8c990bf548e9d772a1aa7594809db3f28089bb382e8be011859073449f6261b3ebb6d523aa284dc000c126906d768005eb8609a134000a003cb14, 0xaa8b549b80057201e98e64a764dd67acaaa7606db2e6b015455f137000ae69d8075e42f698e6426f64ee8ac5a98b8a93668564ada9f5815844dc002b906402c061835584d45189c600c29c02806fe1469d8075e42f4f724a, 0xae69daf2a6399162a61b02b0960e67a7caca932e25bf532af2ca4c20015cac5a76bca98acfa98b8a932b256b4a2a1ad65cd4dd308005734ec03af217b4c73266526f652e8e67a79605592cfa7d4a333668576b6558d61, 0x6ff5314689c600144f724a63160d50a1220276cfca026705d17c0230b34480c1fe9cafb09929917e1e576b14a280d435047450dedf435fa20784ff0005734c1715a44187f9f43e90da7f80057bb14b6960800b5565ad2abe, 0x5ea570ae00006402d50a129ca8a0002b917b4c73200726e9869daf2abab896864fccb999565a434f85ae9dd1aa6ad6a42b6afd5cae380959eb07112dab3b8ceaa2e8b6cb9a982df57d5d6b2832016030c1935146c29c0280, 0x42282a780c1268a866b8ba26105d508005ea4c0980005720c805e654294c73253b5e5575712d0c9f54d67d4cb499995600c30628d853805007b92509c60076cfca026705d17c465046164ae5127d905d1d01a1c513150800, 0x57cb9960e225b5674ff214548241145a7542a794c4f030426c4a4d73f28099c1745f0165f63e80f21b58a1370005f84a4301280030c09b1360030c1823040030c29e53c0015c8320179950a53b5e5575715a4146271564e5, 0x5f119083cad734c38480005ea41c838005720c80580c306ab09a8a3138c0185380500dfc28d3b00ebc85eb18a63993329374c3576a9dd15c4b3f335a45a153327a8d56a69f0b572acb74ea45c756d8cc04d7eaa8b7d745b6, 0x700a01bf8515fa3e89bc9ea7601d790bd3dc9298c531cc9996aed53ba2b8967e66b48b42a664f51a69d5b616ae5596c7582ba6851520905d15f9145b640ab9ad3ad2b2ca854f131530a82784e94226084d8949ae8099c174, 0x1462718030a700a01bf851a7601d790bda63990e92fd1f44dc482c53fd4ca932c25c56baa62e85956080380057327a98e64ccaac958d3ea519995dac25b3606b0ab65ab608ff0005727481900b01860d561351462718030a, 0xa6399179d65ae42404e5c779727824048000bd70c1641380017ae182a0240002b909801c0faaba6399179d5359f9950a2a49ce02c0000718e01c00032016030c1aac26a28d8500769a4d8fa807000ae41900b01860d56135, 0x5c569183a1a5574c73255359f9949929917ea9d76ce34185fa310480900015c84ca6399179d65a772397966509106c5689b1d32225919817a2924ac2618e1200061838831c002b8148290002b83162f40061815a2b4002b9, 0x3ad11a4b1d6fc02e472f25674fae8d5db06b883b5a45a15332785f3faa20d3e161261227398012e8327193053b1862b57eb30ad8819d010054aa442f864f215a93e26b55824000c303649a800572132822f3a772397955d, 0xae089903000d25a5121276d39bf1a0126000262b900e07c1900c30649180053556c9d89b67042d30e92fe1f4dfdad1ee2ed7f2e29122eac5d96280494c6298e645e754d67e65a76c1d0d3b3690e78cf0346bcd758a10c, 0x6280d1cf39d6be681d9b5e6566145780b63f23a821215e4ace9f5d1611576c1ae20ed6916854cc9e17d441a7aca849f89f92064c94cce341918a2c141016000262b9b494c7322f3aa6b3f32ce74187a671d0f26040e2b103, 0x7f56bd5407d9e002c0004c00eaac0f83201860c05b346febed93b3e192c098188400e000262b900e07d8983201860d8c2aba6399179d5359f9969d924600c9c299ee6fe928bb5fc6ce085a61d26b4bf824315126ab49c01d, 0x815215ad862cc3ae0a0400015cb19ab6aeaf10a58400001003259303e00332af3c9d502aeae2b48b64190b56a05dafe2a437598b322d057554d67b13018d45ccb7f556e0051b7a600928289d25fa3e90e039706adc33d28, 0x5001c97e62cc8bcf27540abab89682bab4954f32b356284804f33868ec60dd2a4394b6405d55080aec5ce16ae571ea42b50b06a6be9c10daf3805800cc599179e4ea81575712d057554d67d4cccac52aaabbc2c07dfd05b, 0x4d81f4f12357ed6743680b000ae67d07d00185957048000adccf9d256a6a6be9c1ba41000003216ad40bb5fc626dfd558a36f4e000635160092828b993a4bf47d21c072d78cfb9e656e7457b1f706319a7038242c20f7b6f, 0x146de980350494145cc9d25fa3e90e0396bc67da3b9e656e7457b35188dec1c3147064804f338244319a731f242c20f7b6f63193b312f3cc954d67d40abab89682ba05001c05c8eba94f959ab703e1002454856c9450f57e, 0x58b9400f80059f60e9f21e070c51592b6b1d650db86403e0a2aed40593496925ad5b607c002e25b16931cad1aa18dab2e38a8c0a00003862874abf2dda4b502aea6c0fa8d6ce9c10daf780f80016adfd55b80064031a8b13, 0x69c87928bf007e326ad5625695f9362350fa3ac00664018c63198269686593906494469064800572f4832000572fa8240003a40c80606158afc0d59f9ae410319996aeaf68d8840000ae65f040000bc16781f5754cb32552, 0x63e485841ef6deca4870232ed7f19458303f60732078a6b72d4f840a9ab896c525a814f02c8483f23ad469035687e967593b1756a6d0c925e2e5f6c5b02251c8b44082a3480f800b06b62c757e57eb5eaa10300153571664, 0x907ee6d295082fe420800cc80b83c07419369c0b0eb000ae67f0c90014f85ab7f556e001900c6a2c4c51b7a600d41250517327497e8fa4380e5af19f73ce752880b5e0d1d958af66a311bd838628e0c9009e6704886334e, 0x1f48729f65057416405af0b03991c00396bc67dcf32b73a2bd9a838628e0c9009e670d1c87176bf8106d84e2269180a42ed8ca26478dcc00c01800032626031a8b9916adfd55b80146de980350494144e92fd1f48701cb83, 0x146de9800515fae01a824a1f48701cb5e33ee7995b9d15ecd41c3147064804f2c5ca0a36a6aba5c4166d20063f212089a90bac0ac0300009882889800a9ab8a92d40064c4c0635116adfda824a55628dbd3000a2e64e92fd, 0x6000e4cfb9e73a944e92fd13c311bdb502ed7f1941ab3b67e6b9633aea230bd924080123290595744bc0003201972c15895842790f3da82480002617f12a0002609505600005af0b039929f3993a42d5bf832018d4589aab, 0x64031a8b7a600145a824a3a4bf47d21c6bccac6334e7000e4cfb9e73a2bd9a838628e0c9031f242c2005af0b039918c347188dec4f3382449450f0ebaa594c97976bf8ca0203f00aa0fc20841000dfd55b80064031a8b7a, 0x18d4589aab146de9800515fae01a824a1f48701cb5e33ee7995b9d15ecd41c3147064804f3292ed7f18c13728e185593daa7863cd254098f5b5f983026e002e14da40c51c0028c07f5c9ed1a426e0005ab99626dfd558a3, 0x6a09290f3801f48701cb5e33ee79cea51016bc1a38af66a311bd838628e0c9009e6704898f921610c62c0e64a6a3ac03552ca64bc20dcbb602549b9483c879ed4006000ae6489480002d5bf80b5e16073255252ae64e9032, 0x5b1526a6da4a574a558adbaef4c1619b10bc715ed12f000bc167af156eadaaad5bb1cafea954c5ac1040053e016bc00f80659eadd5d532cc954962e5003e0029f0b56fee64e9032018d4589aab146de9800515facac6334e, 0x6a2de98003933ee781c3143a4bf5ce8af66a2799c1224a287875921610ca594577ad89c8649e747a122d3d693f6228e291d0c83ecd23a57b42f01e85e96f27ee11901f60015c0fb1f60004408aa90228002f0b039929a9d2, 0x1992a9032018d45bd30007267dcf038242c20f7b6f3a4bf5ce8af66a2799c10e1f41647de335635caa6dc25c41c503525b49501075d63f051c958b68b65463040e1363ec0004c13626c002f52564ac00664a6a0c98c00c, 0xa573910701f000afd5edb426e002c1af0a7d57c20d81cc94d50f032018d4451b7a6000e4cfb9e73a945a39d25fa2bd9a89e6704898fb831f55deb65714e4ba864d3c47a8f07dda7b40af46a94b23b6d2058f14823a6260d5, 0x64031a8b1355628dbd3000a2bf5958c669cd412521e7003e90e0396bc67dcf39d4a202d7834715ecd46237b070c51c192013cce09131f0465dafe318a7c07eaf841b023ac97d8340ca4c6ae33aec4dc7dd3ca814957129c, 0x2a00010f03933ee79cea51070c50e9032631607320eb25e164d4864296acaa6ae20506eee9150b3b6791a92f000ae64795000157d6c54d562ac2bb94b00160732535b974f2a05255c553695840a924bc005c816adfdcc9d2, 0xc675d89b8fba7950292ae25394ae7220e00c00167ab75754c978e64aa4b17281640017210f03933ee79cea51070c501931825eb3ca92b70ce81a996641d74d5fcdcb25e001679505754c978e64aa4b1728152000ad95ad94, 0xae15781f00172005af016adfd55b80064031a8b13146de980350494145cc9d25fa3e90e0396bc67da3b9e656e7457b35188dec1c3147064804f338244c7c6334e0465dafe328b934f80f92fb0681949964b0201aaf8d5, 0x640315d5665e187d67e53a7950292ae2a9b946996642c81904abf00907e4b20005755997853ca814cb3217817a1206adb02c80015ccc21aa0003c074b5007c005c800d85b13d74b8d5cf2be5cb1f9672ee5acbc07ec8006, 0x556b7451b80a4ede8cfaea600cac28afd1f431878a1c69c0e41186103ad95c1b9e73ac513f0af63ecd5949211884818437b13cce09101f2c80401216648a7b46a88a3f30edf9a411076ac0800057340cb300057009012000, 0x638448bab176f4c0195b82108085c5aab0a0319c0314648a00271d2746d358c8c33eacd5838b12e8d7d9c185020002c8832018d45af3185755997861f59f94e9e540a4ab8aa6e51a64c4d7d0b5732019a837f3a400ed8a4a, 0x452d7800b5869e139a831c2245d58bb7a600cadc1084042e2c00800064031a8b5e6b0d3da831c2245d58bb7a600cadc10840a00858a04e746e5427000b228a4080015f40180080057200400800064031a8b5e020d61a7b50, 0x832590006185ea5b86a80043c2285a8cd0003eaa00f749028c5a8005730f451800570334450004aa29ab90500016455d566b8944ee48320005d1402baaccbc29e540a4ab8b0facf2c4b4533d832ae9823f80c0000c806351, 0x2cd679371655b731ad982b4263be0c164000bd4b2965000aeab32f0a654f0192eaa81496d15a85bab9ecf5ad5b65980059157559978532a780c97517450150292e1f59f5046adc95c96c6c1da85ba5b1302e7b3d2116d8ab, 0x6643e97b974672dc9bc89f654cd99a90d19030dcb80c2c8d34b700015ca00ba33913ecd99a8af5755997853c0643de992ea1f42152561f59f94ea05255c553728a273e2e400ea4888a360475540a033584156b625916e96c, 0x64aeab32f0c3eb3f29d3ca814957154dca34cb323465000e52d30729e5ce3d17e2ff1dcb31692cc0030c2792fe0030c26d2fc001258fa64a7492531801acac503796107c00eb902f600000b6315cc01a79a36f8d31401d2, 0xb5712e425d2a71c02d0005ea54ca9800b22089832f766e2797b0ae5755997861f59f94e9e540a4ab8aa6e51a834c975173b456a23d0f15ce600bf8ad8656b6da9075b60c23a3ae78e1682d000c3066cc00005ea578af000, 0xb4441be34c500749990fa634bdd9c9740b4001b48016c62b98034f63068d5d5665e187d67d3ca814957154d10a7c8b724b24ac197ba1a1f4c94bdb462cca001ca5a5f8b44af26760ee6ac194f6bccac8733713ccd461b96, 0x69a49db621a636675af35821adc89cb3f6107c40eb900020000085abc8071263090b400011001346d8c2d3176045d47d1126389318213a434d8059b33338c31ce30d0b40001105abecca2fb85a000004d1b636d22b9a7b00, 0x500c01b621a6367480e3285755997853ca814957161f59f504ca0a92752109710294d4854c93a000974c90a78584e8002f52d42cc000220024f1b185a55608085a4c69f7912531c2ecc60895fc2eac5d940ae600cb5971d2, 0xa9b4cae25c843c22b19d5eaeab74b0a012745baaa1565691fec598331686573cc899d6a1269e84809ba7e13a0018612d98b000aeab32f0a7950292dacb6cb6cbf8d590a60c0024bcc83b91f96a2dc0015cc382d4002c8822, 0x2740015c24f2c20015c00f01e0015c0ca194002c8822216c0193b2e3a4d3493b6c6647d5bc89f66a2bd400854940718c1f17200758421a636aeab32f0a82004bb5fc638448bab176509d059abbae4b670facfa7950292ae2, 0x5b387d67e53a7950292ae2a9b945971d269acc92592704689db621a3eac6dbc90d13e7c59ab90186075b8308272df14019e72e4e866a481ee00ed8c455ba3606559ea9c2d4e015601e4564246d7829805e961af6f42c5869, 0x15b1dc831692b56a173db58320c0718f1758f1e180680b66f1f205b000bd4ad15a00008ac890b64e21525300038c60bb5fc638448bab17651796f321bbd0db6f53745037b5bb2baaccbc2a08014e8751ac32b6bc2cd5dd72, 0xb6002c8abaaccbc2a08015775c96cd9e0b7712af6330b6002c88225755997853ca814956daf6c3eb3d7154d29e42d93b0003875196b2f10a5dafe31c2245d58bb28630caea0801166b6729e51a65991751738f45f8c017f, 0x6625ec9db4660e0e40e00004442d8001c3a8d6193885494c6195b5e5755997861f59f4f2a05255c55349d0fa65ac65979d2704d31bca4b24a619beb1b6d8a012d17b3e02788739066a07490b430b6b7473a36b6287845436, 0x6560702d8e365c749a6b3224e289b601c0000888598869e3e9968a0632c6ce912569838c00022216621a7aab190cc8e934c65c4945031b0b60001110b6bcc0193b2b038214ea3580b6aac6432f664e08e9379698cb8c324b, 0x3c4ed83b39072448000226c8aacc424cbc842db5b0069ecbc509f2494c60bb5fc638448bab17651796f321bbd0db6f53745037b5bb1846e0de02685b66cbe49d90c67a6244fb320b600011188498dad8e5e4216d3dac375, 0x1f042c9d5e4beb6f8430000442187c10b6616faf2df3bcd7d10d93a000132de10b000132dd8f80002187c08600008885988498d3ef236b038c01b22ab65e284f905b6f2449990fa190cb97bb362e827d839d3038000e900d, 0x494e42dfb0003a2198a5e86db7a9ba281bdaddaf7b351f0dfdc52806bce0085b2e6983e858021702dec2784f000748cf3326f631485800556e01400f865c749a6b993ea139cd9261f00007d18a188cc9bd99f1f000011086, 0x600440e93324987c9255bf19030c43355bd17bdb6dedbd4a05ba13a0000898b36a660da49e36315cc018532e698441261253e492adfb1b10c282f43796da27af53356e830d40b54bdb7bc88000044c59b53306d2c29a837a, 0x9e4f1b18ae6004415582065ad912632e6b0929c81d203acc9a682324ec1d0d0a2636c209c93a000c5998369278d8c5730061468c881d26643e97b9746827c89d0c866adb05109f6f2440000226d4c59983696144f1b18ae, 0x3420899193a62092af9b90b7f7d00e88609ec297faf9bd0485b6961bd57b5ba28109e0018b3306d24f1b18ae600ddaf7b1f0b6d91b9aab276cbd8f0fa65cbdc87961000c599813abf85daff6007444e8003166d4cc1b4b0a, 0x6fcce826987308db826800342c0591b6a62d7cefa30a278d8c57336656c009d3225f2d902db7309a449d1b3218a4e800022602c59b532334292af9df4b7e21af436dbd4dd140ded278d8c57376614430b093a000c05b5316, 0x2eaaadbf8a10420d9a639e21e2c18e84d000c59c02806fe499cfb9b6707d487b4d03c5d4001a1646de980364556cbc5096100068591b166f4cad9118809aaac9339b3ead34e901e09a000d0b236d4de98037f1420841b34c, 0x6eecb4e932e0400018b1a16025daff6007442840002262cc05b51a1646c41255f3b7f7d04330abd0db6f53745037b49d37a656c01bb5ef09ac517cb8a218aad8f975310134001a1646da9bd300656cd80e84d218c7cc4161, 0x1e906887800342c8dbd327600cb8501f313cd30630c46e22d0001a16d4c5991b7a64ed4125300718aac933806cc2d1bf36203ac51d01d2312e68068b106abf05880062cc04d0b231437f02684f278d8da78ae60044155820, 0x50002c783066a09286334e310d94b5d4800cb01782a66005d183823be77d292d4021f490885af5513c27120d0c2fbc88000646c58d0d401f4de993b50be77d1255b6b6b50c7b24556506a2613444745088000a805d07d16f, 0x2d63c033d8121f5c2a1abd1f6318002cf0cefd83380062c68591d91162cc42737a64eaadc028001752003350be77d15da8c3574fc882e25bcb6e9252d565536aeab656eb26ca110000c5ac89a16462c59884e6f4c9d55b80, 0x33ed7c27280017520035c8c0d820885c35bd693050c618c0018b32334364458b3109cde993aab700a0005af0600749970c46bc67dafd4800cd41250c669c621b2b062e8c1ef9df4b91526aaa93c3681aafade5b283a92d3f, 0x162d79830c62e86197c38670a14c623806be67c63000342c8ec8b7a64ec00e932e1f4cd458d48b90cc5832ab09c5d1c031e50001805af018d4f2a0d40577496e1ade18c002c89a1646de993b003a4cb9988c4162d7955b80, 0x1ad5489d5303921e96dd29b9e839f0bf72f85bc006641f43b0b3c09274003272f3a8157488000342c8dbd327556139c03995003ec00323342de99a8b164ec00e90c6042d302705118c001919a16f4cd4e90b464ec01970fa, 0xb22b8958d4d56cb3c885c9a7cadec1d8e5baafebf5525ac60c00591220bc2a0d2b57602800976001646a416faed5df1996f00068591d91044b88882f0a91722e1adeb934f820d81cc94d6a6b076f4c9d803321f4cb96194c, 0xa494b55954dabaad95bac9b28670005915c466295afac1466c005915c4442e4d3e5655355b2b7a9d6396e99800164571110a918cea2976563536b1acf56c60d6f2bb580bbe9fd525b7992cf56830e624002d25b5608c3800, 0x3bd75e649b7000687325a41f553aaa0ee2d479d18cde33aa62ebcdc34e0015cc3533a000d0b23b22621bd3271f6dfd803321f4cb940380668d69af19e18ad7c4f85370b522e4606c10b88882f02de624cdade5774fea0adb, 0x4f491572d824ee906801ca001532929a7abcb28d38006d56900e9216103e87419d46a78ab14dc261174e013d3880015c13d27a0015cc00380000d0d4c59e33e92d40b48879400faabaac4d3aca4bead2af57a4d08d68519d, 0x4a2621bfb001f4cb940380668d69c282143caed77e655e0b029e54c19eb3ec0e6436e710d3e3356359ead56e568728e9a0e535370db8003a75cb02d7eb30b18e98005715cb02e06c115cf2ae46a474e706e47c1982ce9800, 0xb91530e22cfb03990d3e33acf56ab72b4395662bf59e5caa4d032d42036a0d380009840480800646c58d0da46f4c9da85f3be88394d4dc394001b532362c684d5b7a64ed42f9df451972303608b4982a92d4049407490b08, 0x33b2511a049000da8d0d4003ac513e849add6d4e707f7bafd0d209b3db07c248006d49167a29e092811fa5b035b3602480062cda8d0b23a4b502aeb7a64ed412501d242c20c437f6003e997280700cd1ad38504287af9df4, 0x6d468591d25a81576e43fc6f4c9d803321f4cb8c2b5049407490b083dedb9bf99e500e019a39d4a214d839886ca48d8a38504287af9df4b7e21af436dbd4dd140ded6ecbc0d385f0936badb2bf39c1feaf3dd7e83a0d71ec, 0xa9c48c00316342c8ee4606c116930537a600c9c7db7f500e01990c86b014d83b50494d38c43652463e99735e33ccd1ce98570b7cefa28c3566ddfe2faa7c33d5928809398b323dfaa772c3b2cf7e35302f84900008980b16, 0x36e0001130162cda8d0b23b22bc1bd327600cc84f8fa65cd41255f3be96fc435e86db7a9ba281bdadd96c87ca7efece49ea132f860f1a6132002c893757ab669f9ae000bb2b4ae45a357cd3800566bc167d81ad95c56baca, 0x18ad61a735f730621c285303a878c289f63ed9410b14339496d2540c14126e1d4941ca6aaaa93c3681959ce35e0b3c3353cb02fdc67e642478cd589a7aed568d75621334d1441b745e5a8e20be1320015cd0e3880015cd0d, 0x3380015c2efc843186300018d8e863000c774e71ee41c7d9031f8c6001644d082262cc0591b6a09a13ea45c8c0d821bd30064ed41255f3b7f7d0435e86db7a9ba281bdaddaf7b35162d78633321f4cb87db7f500679c00c8, 0xa5f4fea0e3c2d63c06306d5c4b796dd24a5aacaaed4d592adebe86d000da891525a9843d67d240da0503e829c875e836800646685b530a700a01bd300b861c40a8445bc1f6d2029c15525072d9aaa31949a06c87392bcacf, 0x68591b7f500e01bd300668cbdc30fb000685b532362d64458b5e614d412537a601522e4606c10aac270fb700620289d250067db332e168ce00300b69c3e8622f003a879b2a1c6bee618a122072619cea51338aed6063b, 0xc1552507049aaaa4f0da0656738d782cfa7960467a8833b4dc701678060d8002b8252124001a1646daac8d4843c0d98a37a60172303608092b88c482a0de1b08819bb3d67696af05768d4215419e4a20210001602c9cf0b0, 0x65c749990c86b06218f83606c002c8b23342c2836b7f500e0058b5e6a0929bd300a9172303608160cb8e919e6b4cc9a3b9e73abdc640c57660d928884042d61a735f60e878909856107bdb7042b861bc0a844a4b690dbd40, 0xaab86d2e9535671f9782cfa79604a266408494cc6024a6f50ce2ac80c91f434044000ae63304200068411316602da99184f09a286fe020614de84cb5060092adf886bd0db6f53745037b5bb5ef66a2c436b7f500e007d8b0, 0xb22685b553e220bc09e36315cc001ca4b6b89312525304b50695c361c5525dac3b03290ad5da0b456b972825000da2c89a1646c05b513c6c62b980548b9170c1632e1f4cc81caf8222d78872fc500d7292da4a8182aa495e, 0xd80017a94a09e0018b323602685b4591a904f1ae24c494e410f36315cc01970fa6644958d97b072be088b2b66a229af10e5ecbf2e45c3058054222e2220bc16f5c9a7c106c0e64a6a0967cadbb6890878c3a08800180b23, 0x342c8ec8ae2220626a413c6b89312536315cc0092b1b1f4cc8bda1a496d181caf8222cac9d8e36f27c1c821e13ccd4455c8c0d820362bba7eb6ecf0e746d0d036000342c8ec8b015c44f1b18ae600c6d0d35c3314acb360a, 0x5c94dce28680c81a0001a1646c05ae5a4278d8c0e25509ea0057300058579688428ea94e9a2bb5819941600062cc04d0b236d1645a613c6c62b98032e6b87caa45c8c0d821711892201b16f198a578282d05a000c59b4301, 0x44c5987b6a342c8ec8b016d15209e35c498929b18ae6004958d9f072087adf886bd0db6f53745037b5bb17f1aa91e375004306645644f83c1b0368005705dc3600060268591b686d59905730065c3e9992533180929452d, 0x13856e2a8d90001304a094000ae6348b9000c3cd0b6aa8157732af059f605258fa8963646f0b989945923047b30ff56b81bb055b95f0470018ea9c8d9c0a0206c8006d08b115d94142002c8d4843d6dadaa451ed0f04c800, 0x8465054c241f600011301a0107cc00fb000c59b4301044c8cd0d40abb995782cfb039909e36315cc01ae1256363e99924c2f6be088b2b1c6de50aaef3e0e41af10e13cbd99aa1a494861640a108e2b26017e3002b45c894, 0x66a2bd2539043c2297e37b6bc4397b2804356fc435e86db7a9ba281bdadd95daefccb4fd782c0486856a62cfb021a036d285655744ca185903645086c08e3c4560fb15a3da67047000089809a1b494947da46b31338b1980, 0x3833b255a0d1b231c854f185a4ccccc6a21e0030c1b32140017ae182143640002261eda98b323b22da1809a16b8496a45c8c0d8209e36315cc019731b1f4cc92617b072be088b2b1c6de44f1f00896930501c2880b292d40, 0x6d5502a421e8750e5235aeb30b696fd96b3a06c353b82520018b36a6d164587b01342c8c11548b90ff09e35c498929c821e6c62b99a88a6003e9995bf10d7a1b6dea6e8a06f6b761823a4568f626b6bacc0ef5b50eace843, 0x496d181caf8222cac9d8e36f34952509e3e0e42a4335115721fe099431690578c36e08797e37b6bc4397b280b7e21af436dbd4dd140ded6ec43c948981583bed70fb48c1b28017e3013f25e8943ca2e44e15a8aa3ec00591, 0xa81576942f86b84949e24c4943421ca460376bacc2df2c6ee02106a05367487800602c8cd0b0f278d8c57300b982fc684f1268129dbba60aa3400030f6d56458b368602089919a1278d8c573006b84958d8fa664930bda1a, 0x43492d2617b68c3e81caf82880b1fe528565575991116564ec71b79494278f839066a2284ca184a68797e37b6bc4397b2801f6bbed9dab21e304568f6b5d6616f9630842a532bffa001a82181b7fb3b24981b000da1b5525]
private def c_0_2 : List Nat := [0x61e4f1b18ae1b24d04a4f19d8a64948006029088f662808f7d7309c4dd1a08f000603692d7598484478b18fb084994878005731b07d80062cc8db459161e68580b6aa4b501ae5a4278d8ea45c8c0d8230501c24a2b98031b, 0x647645809a1a4b501ae5a4278d8ea45c8c0d8230501c7f94a15955d15cc0092b1b4989287d3322f6be088b2b13c7c1c83351142650c1446f6d78872f65df6cc878f61a047a82215253010ae0427fc2a468000602089919a1, 0x86ffc0c80062cda98082264668587da4278d8c5735c49892adf886bd0db6f53745037b5bb0293002520fcec0d84c22a829000685b5525a8092e27c5111647a23222ac40a409cf80520015c1f623c0002608b1160018b368, 0x6640e57c1116564ec71b7913ccd461b966e1521251f0720878452fc6f6d78872f63477230360808813d2a85aa4b692a060a038510160477f94a04cab24a68600d8d03d006520d04b5cbc07b2467fa128148d91293b05d130, 0x61ec8c9e36315c364148ba260ffe181c105200180b0f044c8cd09341b24f1b18ae1293b0148006036909e3636b899caf042036002c8b166d0c05b50226466858793c6c62b98035c6984958da1a4967c99724c2f6d19400fa, 0x2bc06c2202408e0015cbbd088002c8b23342c0692d40b484f1b18ae222caea4335114d78872806b807159253aba06c1482c2b458ecf043aa79916a0b98022a81480056cadebf043000c04d0da4084ff85482c000c04111a1, 0x9f299c25000b23520455b4b6690877c3a1a0002c8b68646c04d093c6c62b9800fa6640e57c1116575218d89e66a229ae24c72092ae4525b49503053fca7c2650c047288aea9e5665e0128005916d56914035ca9172014dc3, 0x62c68591b68b22c040c93c6c62b98035c6984958da1a4967c99724c2f6d19400fa6640e57c1116564ec71b7913ccd461b96a90928f839043c2297e1a3b9181b0404a5c4168885c35e17251bd3e0836073253504a3416dd29, 0xb484f1b18ae600cb87d3326b893092b1b2f60e57c1116575204f335114d78872fc50172088526aba90ca2133b86aed592efa501b4c6024088f388214a000daad235c2bc06c22024266002c8d48b90b882d110b86b7894800, 0x65c3e99935c4984958d97b072be088b2b13ccd4451f0720d78872fc49570c0e2bb288bbf32a432cc1b44cd2843011c2380060268591b686d42b98032e1f4cc92998c0494b5e71c12cc002c8b16646c04d0b686d408a92d40, 0xb220649e36315cc01ae34c24ac6d0d24b3e4cb92617b68ca007d332072be088b2b27638dbc89e66a30dcb37034752025129b4852823ad9266b82a094408e0018b323602686c8b68295522e4606c1169305525278d8c57300, 0xb9181b045a4c154949e36315cc01970fa664d71261256365ec1caf8222cac4f335114d78872fc500528255c309e0715d9442ccbbf32a435801b6945982c6111e2855094002c8da45b24cd70541288128003166d0c04d0b23, 0x94154999445754f2b32f0094001b4323602686e4606c11693053fca7d496a013c6c62b9800fa6640e57c111656a018db5cb8744ecc04f4aaac8a2253aba58c220420aa2a5d43c51ae23664055000c5991b01343645b4548, 0x65638dbc89e3e0cd5c808a186879b839603211c252e20b44a4885c3b923411badba53829338259f20640059162cda1919a16022b44d93c6c62b98032e1f4cc9ae24c24ac6cbd8395f044595b7913ccd457a80a91496a00f6, 0xaa00180a802e84f1b1b5cc14b44065834ba54d5bc7f094002c8d4843c22ada5b34823be1d0470006858b3236d164580b5c2787c8d1b6315cc012624aa917230360865cd307d24b24acc98da1a2f6d19400395f0bf08893b, 0x647645b51a1602da171110278d712636315cc000c9d266468c7d2f72e8495be2806727c9b937913ecd864377720cd461b976faca886a4aa9172303608b934f823adba538282adc32c8624cc055000b889e3636b89acb104a, 0xa908784559eb3a8d4724340b40018b36a646da1809a1b235209e35c498929b18ae600064e93323463e97b97424adf1403393e4dc9bc89f66c321bbb9043ccd4455c85c44402aadeb86aee9fadbb3d6751a8e486815400316, 0xb23496a05a4a90878455c8a481696ce65a7e3197853c2524cf19ab129553167ac8ab55f15a162000b015ed7629400292d64abd5395eacaa984cc003681f41b4cea3946b90ebcd7a59e4a4000e81c990ebcd7a59e1b400591, 0x24a5d07d36359f604b7164aa8b28ab2b4abd210369294c0676bda350da0001131661eda8d0b23602da09e35c4989290f08a6c62badf886bd0db6f53745037b5bb63356356aaeab45a960ad40ef4829b92041e9f82f4b2000, 0x13ecd99a8c3190e5c57b3a498dddc837d654928b106d576b66e186d000c04d0b236d1646d213c6c62b9801d2664d72a45c85df9969f8c65e09e0b69c90db531602bd2955df1986d000da292d40a784f1ae24c49487845280, 0x8f4950f08a1f54902d2672bcb44065d409560d782394ba54d5bc348fb604742c82dc4cea65a257e58800316602685b436a647646a45c8c0d8202ada4c144f0d1b6315cc000c9d26643e97bb5c3e45d092b7c500ce5b9379, 0x2d60015cbb42d60018093c6c6d713395e5a360d2e9538e059000301b91829fe53e278d712624a43c3e9b1dc356752420a672bcbc2c084a2dcb52d404a000686c8b68603522e45a4c14ff29f13c6b89312536315ccd59b390, 0xa81828368477f94f8b104a09e9540e2b2aba590b5d530863a11c19d032002c8b016d0685b55a4a4b5209e35c498929c821e1f4bdc92b63cc85b96a662b50595372408ec5aa7eabd1c0092a619d2d68e009d98ac4b2b19d54, 0x6eecc9a6b9004649c0eb074342898db0827206400591342c59b436a646c049e36315cc01ae24c495522e4606c1068cf90193a4cc87d2f72e8495be280672dc9bc89f66acd99508a1863208699e6eedf5cbb9043c15692da4, 0xbe2154001a16d0c5991aab700a01a824a6f4c001c84a0aae64289d24389fc25000342c8db404a556de98004e2eac81913a00aa001b41882c213825000342c0591b686d44f1ae3634982b925300032aad96b6465ccadac1d2, 0xccabc1532165814f2a62cf1634a15955d2c2588381c379c5ac00598afcb28b100061ea4ca3961000c3ed7aa89e02c4001a16d0c8c252ab700d412537a6cc1b5ce99f654d785886d000da87c8af628e781a86d0017c98fdf0, 0x6d4da0d0b233a4de9a824ab7e21af436dbd4dd140ded6ecc00bb99bc86672bcacf2ee002bd643338001b506b37ef38cd8003a41c4e1bce2ee000d0b2362cda187d25a80aadc037a600a01ccb9a06ac50e9051b86a30d5abb, 0x4956fc435e86db7a9ba281bdadd8d41d20a25ad6cad141d9969f8c65e14f0bb9aec66ac4a555da981c567bceb026ef32064ace1dc0b5a8290b50d9be72d60015c1d536600292d5ea9cb2aa62c057b5dcd7000044c5980b0f, 0xbbd76200518aeed021253f360ef00057075313e28c5d8a716e2ac598acea800b3366acdae13a800317e302ee0001130161e68591b166d1645b5548b9181b045a4c15496a00193e6aadc037a600a01ccb9a06ac502bb50, 0x3e6c502b8f80463e828b50494a6968a0e70f60eea29340cadd784e4b021c7323ce3761903bda8b44b5152d247cf3a07a1d71345211d8168985dcf4177000130bb977000bb302aefaff8c4bb9d53bd526d05555b386eaf977, 0x61f496a0548b90ff29f5c356557555843b3154d54961cc93896a5832c598ad853053f5315ecdd3ae001b559eb3a1acdfbce3aa000d0b23b22da1b530fa9172303608b49829fe53ea4b5000cb7a600aadc02807327499709e, 0x62d644d0b236d0da9878196f4c0155b80500e64e932e13d521cd03562815cd13504956fc435e86db7a9ba281bdadd8c236235031028dc8c0d82292da4a81828b5bfca7c5dee19d5b94a30d5ab2aba75c381c379c5ac00591, 0xc3d49a069c877800591a57829c39d70000898b30161eda0d0b23b22da971110a90c502b8196f4d41255bf10d7a1b6dea6e8a06f6b76351722e19892eeaee9fadbb3d674359bf79a5dc0036ab9170ee51982ee00011301, 0x706cb87d21c0dac899b32b35043088b9a344cf4cf835308c51b1057272ce0b5ae2220bc0bba105bca72e4d3e3ae60ccc041aef5c6a6d815879929ad523bd60eadd490f0b294a5290c93916d8c735b4ea983d65ce12e7596b, 0x7367d5a69d201a5ac001a16d0c5991819094aadc02806f45ac271262eae6d913837405ac0030161e685ca368646c59b55910440d80cb7a6a092adf886bd0db6f53745037b5bb055094aadc0280601522e4606c10e64289d2, 0x2ef4d50d38c66ccbdad0fa306a20fed77ad835961aa22ea0ac4ac2a31a3f20489c8f903c56983000bd47e0fc000da187d91a6a869c6b7f500e02a4dcb53f4ad441fd2ea5dc002b99a45d40036862c0655596b31013893175, 0x83536c0e642ef60d49a063074af0fbcf534838331bd208650e13bb7a8efa5b07b28497ada57c5b65dc005916d4da191822602685c40846fea01c038d310de98002169874999350494e298a01d55ac5583ae22217269f664, 0xc10b78bb9893314adabe0a2ee0018b36a6d068591d9161e08980ae2220b7ae4d3e6f4c01c406f5e0211bfa80700e34c402169874999350494e298a01d55ac558385765e681cf38c6456fc435e86db7a9ba281bdadd8d45c8, 0xb225ac0cb7a600e2010b4c6fecbcd039e33d521c53140aed41255bf10d7a1b6dea6e8a06f6b76351723036085c4440bbdc331260d5dd3f5b7678371c279a5dc005915c466295b57c1460c005915c44400c96b711522e4606, 0x62807556b1560e869461ab395496a02f0a78cbcd039ea7e9daa45c8b4981b0460a18d6fc435e86db7a9ba281bdadd9c6322218d26ae99c564ac69452d35c204359bf7c4364c0488794574ae800044c5980b0f6d4da0d0b23, 0x434cbcd039e33ce319b0c5b7e21af436dbd4dd140ded6ed520d429d5af37105dd09bd25951ad4b5060c00316b22c3d919a16d0da8113012eeaef32ac0a98b3c0c96b71ae204237f500e00c437a600085a61d2664d412538a, 0x5e0b029e54c394a1d67d81cc8574c1d9e35cb5319ab1add59ead2b4afc74d49a065ca406d415d0016458b30161eda9919a16d008b32177b48064b5b88108dfd4038071a621bd300042d30e93326a0929c531403aab58ab07, 0x307990fe88936750e9b9b75903b00abf52d48c00a800573340c18006d4c8cd0b68b22c3ea45c8c0d820bbda4c15496a00192d6e204237f500e01c69886f4c0010b4c3a4cc9a824a714c500eaad62ac1d0d28c356aef32d3f, 0x32de980388042d31bfb2f71a621ad3504956fc435e86db7a9ba281bdadd9c6322218211403803a4cc9c531403aab58ab07434cf19b09f340e78cf0c56963e8aedc3a92b654d20eaab99549e1b40cbc271d3c59e19943d81, 0x38400187da471aa6907183312001919a16d0c3e92d40b48e204237f500e01c69886f4c0010b4c3a4cc98ab07435722e1ab35348397853c50e7f4c195d0000898b3016d468591d9161eda2a45c8c0d820bbda4c15496a016b, 0x700e34c437a600085a61d2664d412538a62807556b1560e868bbd48b9181b045a4c14055fe53e2bad5d439fd313496a02b2abacbcd039e33ce319b0c5b7e21af436dbd4dd140ded6ec6a14c29db3c10ec0e645a85d64c095, 0x340e78cf38c66c316df886bd0db6f53745037b5bb1a85e0708c1913ba1258ebd5359ead95bd4cb1d60d5f87b396a7eaa17538c1d5f19c20019916a175546a8ad41d7000c5980d916d4c8cd0b6861e0880c96b710211bfa80, 0xcc4f7c3b5cb7d2b9adb1d0100f540a80062cc05b51a1646da2c882261e5de92d4002b522e4606c11693053fca7c064b5b7f6f4c01c4021698d412538a6280755695d6aeacaae884500e01c69883a4cc98ab073faa1d0d32f, 0x62cc05879a1646da1b50192d6e34c437a600e2010b4c3a4cc9978846fea01c03504956fc435e86db7a9ba281bdaddaa45c8c0d820d438c7146819b31473c15c0e99e55ac558389f2ef496d260a02aff29f15d6ae7f5591c2, 0x6c0015ccd406c002c89a1646de980084a91722e19892de1bc0c800646da1b530f602c58111a17280d80cb7a6a0c01255bf10d7a1b6dea6e8a06f6b762d6dfdc402165ed31c69880aa05595b5e33ce79ce8af02a002c8822, 0x5100dae584306c002c8b0fcc95200ad72c675254fab296154d38ab6aa810c0066406cbcd592f0aab6055b836001645b430fcc8e35bfa80700a22a4015ae58cf11dc8c4b891efd535486e96cacf56c10c1b5c3aa8b016ad4c, 0xb22da1879a171adfd40380511521a824a43c621bd015ae58ceba975262a614f8bc0864f4b596f31260cdb9e23c3678bb800b2398aa4015ae58cd71198a9ab0167d522de001590d68165ac002b98ae10c0036871adfd40380, 0x33b0451aa312c13cecea9f5b2f7c6e800b234d6b2e6406c000d0b236d1645c6b7f500e014437a6000dda824a3102117f3b30420540cab206d4d6b2e64032001b4591343521a824a43c3e81b177b960acb51e43cf6a01b000, 0x569610bb800b22c3d5916fa4b502aee6202a0daa40cf1f55cb19acf56cadea954eaa8b007458333aa7d189c42aa002c8b0f02a0daa40cf43c3eab9633c4772312e24cc954d67ab656f53aca5541ba55538ad5a4b502ae8e8, 0x647645b430f6d5496a4350494879bd300042e347d015ae58cee42e4b96a7d689c40305deaa2b43f47087419d46b5e6bd866526fb48083d07a002928fab3d660732ca33b612bca2f384002c8d4802b5cb19ad747b662a72ca, 0x6d0e35bfa80700a22a40cf6a0928f7b6e6f4c001b988766ce50f0211f4056b91f95640d86ee622debc292d40aba556c083d2ef6a2d38ee47a5a81e8006d00847d1671d8198b513d3c805e2f3ba0be5dc002b9804198001a1, 0x68591b68b222117f54819edfd403806f4c001bb50494e34c43b3672878108fa02b5cb19d75c4772312e240320f6e1ad9ba810578581cc94d6a4d6c1dc5a8f3a3db4e59c0b86627a5ae05805118175dd01700068591d91, 0xaa8b5420800b22056a4572c675d711dc8c4b893315355e00656c83db874a1628d6298b92a953759e4eac083d001644d0b23cc4bc1bd30010805711d48b91897121ba5b21f2e1d282df6be92d40102ff41e800b237269f019, 0xa9d5516ad25a995002e9b0aba3a0ce9e21180516cdd4028000d0b23045502aeb7a6002129452db5e204b00147baef06c8140016440ae23a9172312e24032b65605c3118002c8e64a90056b96335e751d7858159eadaa654e, 0x274b3ec0814000da8d0b236d1644e90845fd52067b7f33ce34c437a6000dda3a80700d412539e766ce49c35f30ae7419821716ab47d0af6b4c7490b0866a42d8a21e4a2056b9633aeb88ee4625c4805c1ee6408354d67ab6, 0xacd73a982f0a48af69e61fa803d4b82cfca79486b14c81a05000368646686c8b7a600dfc1b99e73ce7457b35500e01a824a71a620e90845fcecd9cb5a68e056a4572c675d40a5a4a52b88885605e0b6ea38d629810698552, 0x16447d2baaccbc29e532a81990b7525a6ab8a9581ca935b00b8000284f0d1814001644d0b68646da8e90845fc3e80ad48ae58cebab7a6a0dfdc6b006569294019e06e621c039e73ad1dad3b30662bd9cb1466a0515d5cd, 0xb91897120b34e8b7a425c3316aca445281aa0f4005915e092c0ad48ae58ceba8cdabcb7419d8159eadaaa2d5aa4af69d58c5920cc00591a90056b9633496336af2e21148787d16eaa8ad95a57a46a3921a2dba754c173833, 0xccc064bf9721669d24405d0015b2a483d000da1809a1b22bc2a4015ae58cd0f0ae66a2280b9271f572171033abb51c20d35aa4b3ec096eaa85581e847330b6ee1d6ca52b4419800b22c040aae2abb51c20d5259ebc311d48, 0x66a2290f015ae58cebae23b9189712033b48176a62bd08eb016cdc3066001b4591a4b502d22f0a90056b963302e49d258fa59f6073216ea6b5516555e07a1755955d1d08e0ce85d00164580d25a80bc00ae23a9172312e24, 0x602c58d0b236d0da8e954802b5cb198147104f1ae3636b093057311494cad990c81f4d35bbaf749649dc810d6f8db00ea1e5006785133761027d9a88a02e0cf312f32219917155356d5387423833a05000301343646a40ae, 0xc4998979d662219915d553288adaaa23e5d03b61bae6a75492db17f1ab23a370b35b2090b30470d411c002b978011c001a1646da1bd3886000841980072868591b683a4051d0b10184c019db7f7106781b9a073c05000591, 0x5a8b642d06a001644d0b0115ccd40ad48ae58cebae23b91897122bd118341298b34e91ac2e800b22da18b323342c05b55a4a4a2b98012560c8697e8fa66467dcd32ba900e58390e66e2799a88a5ec7c00ad72c6788ee4625, 0x430b200d829142304569351ec25c87c4b00a0002609712e0004b8bf1572e44b800b22c04d0da4a902b99a88a02b5cb19e23b91897120b34e86b96cad70b4b52d41654dd0062982b118002c8d4843c05711dc8c4b892980d0, 0x5004f1b1a5356406ee1829000da191b16b22c3cd0b015e153167d81278d8c5735c4985ed0d300072c1ea4525a814f0a25a413ccd4451f0720a007d33249449525815ae58cf11dc8c4b8901b55d00a1a90a88cb920644ca53, 0x455209e35c49892892b066c62b9802fd1f4cc8cfa1a072c1c873373e0e410f09e5ece699597b02b88ee4625c49496d254008ebc29e1440bb53167d8100b9929a8290322cd3a2d9a505fc6ac6a318090343ce08841002800, 0xb8616a942c05b65fc6ad3aa610e969dcc2df150a7a188f4110001a1b22da180ae22215210f0ae66a05711dc8c4b89014adb1a090d3a501052000d0d916d0c06a421e15ccd69485a46e99e7c829000c58d0b236d164580b6a, 0x72e6983b2b21ccdc4f1f066ae40450c343ce5802ae2220bc014844a574cb3253503970d1bad904b72402800647645b4301342b888854843c2b99a88a3e08698003960ea0092815c4772312e24ae494d268194862cd3a2de, 0x7115200ad72c67725abd7107aba814800646da1af033278d719db633464942dafd60cde5a001400068580b16646da2c8815c47522e4625c48051a624b0664f1ae363346930f912515cbf5253066003e90d17b664d194019f, 0x6a0929c531403aab58ad480aee8591388108d74d4015ae58cf11dc8c4b8915d5665e14f30fd4059f4957152b0521f1ea107378f05e786ea9c194a13c905200191d915755997853ca814957152ba659929a8056bc051a633b, 0x6bcd319db8071a621bd1d2600cc9a824a714c500eaad62ace40ad72c6749571044a9a5bd5b54eaa8b542380061e869c6ab251e80e945af551384220006d468591b68b2208802b5e028d319db7c500e01c69886f474980332, 0x62807556a807000a543b8865e621ad35d3a4e859110c664c559ca1a678cd862b4b1f46a020ab2a6b54a9452d59f6bd542e4b0334e9b8893663b0b54274606e60e4891741680036a342c8db4591a91722e182900a051be280, 0x6bc051a633b374e355237c6a0929bd300714c500eaad500e0014a87310749993156736bd542e49a67f696d375a816c0036a6d16459182261e686a45c802b88f12e245b370c02b5e028d319d9ba71aa91be350494de98038a, 0x6a0929c531403aab540380052a1ce9332742cd9c698862ace44fa1a0ae315ae9a8ae58cd6cdc358011ea005a06d5757154c59f6042dd283fafacd729d30644ee81d792c11c001a16d4da191d9161e05711d48b9189712005, 0x664c559cba166c314d038865ee79ae9a802b88ee4625c48a90dd047b494a5712de5b7582e1d3a93751d590444f666a945af5512e4220006d4da2c89a164608802b5e028d319db886f4c003e015c47522e4625c486e97837c, 0xb22da82254800ad780a34c676de98038a62815dc435d3516d03d9cb7a616800591a90056b9633b494a6b0adb5bb6d023800342da991b68b22c3c028146f8d31af33b6a0929bd300714c500eaada90a01c002950ee34c41d2, 0x6d4056a4572c675d42d2bd0520140a37c500d79a633b700e34c437a3a4c0199350494e298a01d55ac559c8440327f6e4af050e8682bb5d350b6e92d4c2bb50167ab2b020daae9d75a972c4ada7b50f443983600068591b68, 0x6c168cc5c353483a67836001644d0b236d0da81b05a0520140a37c500d79a633b700e34c437a3a4c0199350494e298a01d55ac559cd48088064fea8743415dae9a802b5cb19989267674359bf79a168001a1646da2c8822, 0xaa6b3d5b54caa895ce30755d0f45735b6b5eaa26b49c23c60264005001644d0b6a646da187805028df1a635e676d412537a600e298a01d55b52140380052a1ce9332742cd9c698862ace44f8c502b5cb19dc8088064fe847, 0x79c0a400591342da191b6a61e08980815a915cb19d7500ad75af1a8028d31be1d2676a00d03a16f4d41c438d700cd98024a65e6219938a73cd69910c56284302b81d55ac559ca1a13ecf0c202950e0db276625e6443322e2, 0x43c8e0ce829000da18b0055560a4271267367d5a69d203c0a400591342da191b166d401555b80500de98004aa90056b9633accae979e62cc954d5b54e220b88c43990a202dc19d201a70d7e9aa7344447d2f806ac502b870, 0x94e0dcd03562870c383ce06c001b43163e8aac271267367d5a69d203c07800591342c0591b6800aaaea4015ae58cf312f3acc443322ba5c554d5b54e0524f1ae3634982b9b224a600cad9332e3a4c65a6b7719e3a125b90, 0x706e681ab140ae67edf886bd0db6f53745037b5bb1a802b5cb19d75c4772312e2406d57aa72b6568b2ac0d8ba98af6982d43aab66da079390f4c2200062cda0d0b233e8de98001e0a2d4125188556e01403993a4cb87d21c, 0x52bc00ad72c67496a053c089576a3841a98b3ec08473375e95a55438e1dc3204100157aa72ca08e0001130161ec59b41a1647645b50295e1496a053cb49520029f46f4c000f0516a0928c42ab700a01cc9d265c3e90e04a, 0x6a0928c42ab700a01cc9d265c3e90e04a706e681ab1438e1dc3204400008980b0f62cda0d0b23b22daaa40053e8de98001e0a2d4125188556e01403993a4cb87d21c094e0dcd03562815edf886bd0db6f53745037b5bb1a8, 0x5bab8aa40053e8de98001e0a2d4125188556e01403993a4cb87d21c094e0dcd03562815edf886bd0db6f53745037b5bb1a85e0056b9633aeb5516a844b02b3ea954757b5769d58c592138003166d0685919f46f4c000f051, 0x218d15970fa438e0dcd0356283e49cb06a9015ccf9a8052bc2e42dd09cad02d581a9b5e8359bf79ab6e9d530b68b9d532165bd4f058dc3a50ac827000b220a57854859eadb0f85a00008980b0f62cda0d0b23b22da820829, 0x438129c1b9a06ac502b84407b5780690c68a3e49cb06330ac9532165bd4a0588833a2f582d800b2208980b0f62cda0d0b236d4105710053e8de98001e0a2aadc028073274806b50494128c45bf10d7a1b6dea6e8a06f6b76, 0xa8f5482385ba78744413d608200011316602c3db5368342c8ec8d4802b5cb1984e052bc2a705ab0399020ae2a9b51ea9047ac34d4029f46f4d41255bf10d7a1b6dea6e8a06f6b76350c000f051310aadc0280732749970fa, 0xca0138002b900400800591044c0587b68342c8d8b36a00a7d1bd30003c145a824a310aadc0280732749970fa438129c1dbf10d7a1b6dea6e8a06f6b76052bc2a4015ae58ccd439a06ac502b8415c413aaf54e0b5606a6e64, 0x700a01cc8416bc67da3b7a600145a824a3a4cb87d21c6561b59a8f8168ce09139d6cc3e58a54869c879cf25100c0a578015ae58cebadc857400a9e532c3e13aa06641d6b3f29d25a6b9496f05e36370ded04012a00800547, 0x537216f5c3580009a824a094e65af19f73ade980051656d987cb1402b88f12e24374a98c41d265c3e90e3835e15cb19d750bc6c559528a5a2c441adba80f729d1cf0800018b1a1646da1b55916020880281e3107d0252ab, 0x565532aeacf08f6056ba6caa81f55a1e246aa42bd9fa5273a0010006d16440154800a7d00f2ab700a0020806052056b9633b90b896f5c3081534b7ab6a9d5516a840000c58d0b236d4da2c8d4800a7d00f2ab700a0020806, 0x61f522e462502b5cb11e24c66015558295e07d1bd350094e018024a500078c43990a2749c1b2e1f487020b5e656018cfb660daa98dd39e73ad1da70f966ac7d28a1e1f02d090b3861048801040a4b692a02d916370e942c0, 0xda120068001992d1a1a1f510c4b04e0b45d67b05b0ba000012820b6000d0b0f178168003013422a827000602954208005df62f112bb012100006641f43b91fc430520016013702a000011fc00a002c89a162cc8db5368, 0x7247d07d3936776e6dc3777209291236371cbdcba5ba6a76f5bc89fb8235319db7748df0cf37b500d36a9d4db85991715c3cc568ed201c5e00140a829a66af2c5e225de1000484f082174345832a61aa3985d000c052e86a, 0x3e8d71d237c5005d09e3635e00555f937abf53c418b3112354462cd910054003012fe230003014e822400591a8420c002cfa99549711105e187c37070b3cb756ad330e6001711105b6b4ec00700000095a86e0004f1ae24c, 0x56f602ca2e658f6a40a80059f628882e2c9d5009e35c498e48fa0fa726ceedcdb86eee41a6b8e5eee92d5099567746ca0df45ab1e938e847111c51000c9d503329f46b8e91be2802e84f1b1c8e1aa2305988991026400073, 0x6a76f5bc89fb82932dc377720d35d224a93c1744c8a256774477a41b2837d16c4a0ba001679101f43c9222dfa9c37d16c4a0ba000fa13c71ce487d2f7c6617567873ca0ae837015c9d9888849e579628512dfb3d49e972dc, 0x7267d09e38ecc559888664574b8aa985d132adaa705d000e45b432371e749990fa5eee209e35c67693092b2b712928678e869adddc821e4706744c800cc5992a9acfaccae837392278d8cfa0fa726ceedcb8e5ee5d2dd35c, 0x6cccd43234e1f02d0e2b38b504897252825e334002f059f87c370a20e6af45fd4fb1ab00610001441b9678fa56e2ba97528c36b36c955d1beb887423888e2fc0036845c2b8005c814586d5bd2814400001150144001c90fa, 0x646008110235af9929ada403e1606693c6b87d1b19f26980e40a37d352a1d4e8641a06e46680057325c68000342c5991b686036440105803e08f325356f4d41c404a494aac0f37d310a001ab83734e79ceb476bccac579a9, 0x84e109298aa00164411664a6a65c4accd1ba00191b6871ec59a83884940790e18819a001b436a64608c66b140ae149c404a556df41c39e33ed75af1a806c1480036862cc8c1193c6b87d1b19f2072149be852001645b4316, 0x3e8d8d261f224ed31250144865ecd490e276d197e11128858d9ba80656278f80de1c6cd5c808a1868adb83968962bc7889a158346201d8232374554cdb600ac89c5c120272030aa001644d0b0171ec8d40664a6a2a937264, 0x71ec8d0d5a4b960ac89c273067f468800722da055021698078288aa000da1c8afd1f42a9990aa0016458b002646e45c7b68342bf47d2f0b03496a055d58153023ad7aa8ad2c5d5acc94d6e45a40a4be0ba3064343349e35c, 0x56962ead581a4b502aead7cc94d6e4315716a1d4eb39656cd99121a7666a1c510c3703399e31468a61032be1396668c09ac7b00981f8d107e000113011a26584accd1a200180b0fb483466697e4c74714f20493e344001a1, 0x708d4140037494d681faad03a879b2b14068e29cf32b76633c7433933a50d1a9c0b3a58010800b22088d0b16602c3d91b8f6d0009b5391278d41255bf10d7a1b6dea6e8a06f6b763a4e64c40376b4a0028b84042211992f0, 0x2ca9552ea6e8e20dc0036858153292d40aba11c551d2042265559f403ce01cca80042001c88aa5e160692d40abab02a60475af5503e0210420001081e71c0840036a6d0e4591b8f004084e93321f5496a055d3104f1cc851, 0x58008719d72add59eb155a576ad177987afd678e9ad45cb6a01b9ab40d72c5538871ca3149a9f9b00840036861ec59919ab094aac0f03f70062146293500e0ca38aa000da1559f403ce01cca8007e0018093c6b8d8c27953, 0x722e3d9193c066d30e93321f4d412537f310e1332535178a895681d43c8f58a16a71433d958cf000c3c9e5c8a9d5fb19a9340d5cab728c356406d45a75ca3440038f00433c6733606e002c8b0f5e160732535b91496a055d, 0x342c3c0132371f9915a584a984f019b4c3a4cc81b8fa310e1597b7f6b4a01a824a7094d6e45a4b076a2d0a9340caf6baa8c35633e6c1139ae2e8981c01bad29a4143766ce4678002885099cc614343740059161e685b5368, 0x70acbdbfb5a500d4125021032e11445c95e160732535a4b502aed9eb30b5068ab459556abcd84c6633d4fdcb176ce50d1fd2ea2ec003916d0e3c0134c3a4cc81b8fa62a24cb02ad286878e01c41768bcdb8bb001645c8b68, 0x71ec8cd08226d44f019b4c3a4cc81bb504956fc435e86db7a9ba281bdadd8c4384510e1597b7fcc94d6d221a7667f5cf19e068d798a1a80ae07556a9d30775c89dd03aeebece86b0d6002c8b2371eda1c8b0f2780cda6188, 0x2f6d185d800004da9b4391646e3c108195e160692d40aba6209e385708d4019b7f65e929a62806b4749990fa06e2ec35b3962a24ca1aad03a8798a034714e79ceb2b15e3a18f9c033a468b059d0d6002c8b16602c3dc8b68, 0x2ca9b92016a12c3a45e0e02ea6741d92abace9867bfe89c04c820bd49d65a12245060374e70c72151ee765ad232810e4d099ed29d44813000130c10dd000685878ba260ff867800722da18b32371ed719734c4964958321a]
private def c_0_3 : List Nat := [0x6b8931255bf10d7a1b6dea6e8a06f6b763e4d8dc702103372578581cc94d6e4525a81576d22801767484cb3b66567acc35e656e247d0375a8679bbb6169abddc837b434dc925927440075bcb082dcc50fe20f2e2486d4344, 0xb30b50e0a461ed07c6c8cf058340ad03b1722f13702db4e0b0002b977e2f00036862ce3db53234343e97c13c6b87d1261f224ed31250142f6074873465f8e419b9f0060002c8b16722c8dc7b01342009b50226d0c3c35b8d, 0x284950d2f71f45ed993463a46a41ca5333ec2c1839a21c5158a32b66e278f8335720dec450c343ce58162d72c6108ca0a94c70705ca352cb676d42d4026002c8b916d0088013016d4bdc7d3323a4df00a664a6b69292d9e, 0x2180756a3496fc346d4139552ad1655cb0f0c1aad54c0c98cd46a0232e41ab54e21724f8d69428b404c005916d00098b391646e3c111a16020840cdc95e160732535a4b502aeda40d6e39c6b5c6c6930f924a026df1b024b, 0x5d34d40c80000572009950c36ade94013001645b4316646da9c882200572178525a81576c0e64a6a086e4819026aacfa01e07ee01a804a310144e9280494cb8033831f4688d500d734334cf8354a41482cb5d62967acc044, 0xb7e148003684400b400525a815740981d0320b2c1e1b56f816ac02c0014940caf0a81576d22c0a98b3d65d81b8410010d27afcb28160005af4ced42da5a9674108005e1496975280334d29c2c05af532c0acf03a002c8ae4, 0x646e3e19126000684748e9000b887d0e8470b68ced791968aa23925000ae0658cb000c053711a000e3d91b7621e001b55ed20200187a811e400180b741be0018b5ea1a200180b6d19e000111a1bd0218001a110c1ac00301, 0x1f4bddae353726d8d9ddb92e96eadea4c4956e1bbb90b80c22da16c6f227ee0db31df6dd71525b5a73b32552b46e91be280242d10cf34d21a1483588619e3446f8f220243c81d832ca46892d9e5a9062438e933249893800, 0x748df140174278d8d2c94d8e650800591c4a4cc003926b87d09e38e1f4bddd23936776e2dcb4d498dddc80c2aa7992d1b63a9ab8ad25c2b860700981d05a0b1be2802e95495ea5929ab00939530d51cc938003e84f1c7392, 0x858554001a160229c53800a9ab8ad25c22667d1ae13c71ce487d2f7748df140174498e4d9ddb9b70dddc824a6a6d8edd5bdb80c2090b4490850a211198e61052a144c48026c5e222a0002c8e23288001b4119232000fa35c, 0x6eee41255c0610485a20af186dc1a68150babc061553a9b70b322e2b8768e92da403804c0e82ca800141692708eb5c74238a67550ce96c594558650a457c540c92604b829caacc32ba7ae7c015000c04111942ba00191b8f, 0x60262c97000342c04568ad000c3c9703e00153571525a80a0239a5c04f1ede185d07d4801380061e4d02e8006d409c13800722da0118230007d1c90fa726ceedc13c6c76e5c72f72e96e9ae353b7ade44fdc1748df14024c, 0xb7b70184121688de44fdc16296dccf37b69a08ea9d4dab599171662b47496d21270395000982c03a0b41383e204558a8c7b15a4ba8d9342a609c002e2b494947d1625ae3a11c19d196556aa10480e2e09a00004441082000, 0x726ceedcdb86eee41c72f7748df14034d2e8d8c0ad45ae5816e184f08209c61662ccb59b3200a576ae9ef9652351e005000278d8c0ad72c0b70c20b5c09e7d1c73921f4bddd237c5005d1263936776e6dc377720929a9dba, 0x69a5d1b1acf02abc30f86e1442fea5d51b281cea7d934b253560583b1ab6e9282ca80776aeae65a968cb291a8f00540064ecc5996b3110574b88370a217f692a8d9493d53ec9ae63987755dc8e02a0009e35c498e48fa0fa, 0xb6ee91be19e21b6e12624a1b68a8ee8c25a9545645524b25363b0c2000b8a928fab3d5f47423859111c61000b844f1b1b5c2a61a8a10bf00152ea8ad404e0000513c6b8931c91f41f4e4d9ddb9b70dddc838e5eee91be280, 0xb836e2dbd832ca4686157eb2963881ad71d08e2a655433ab20db0a4197572db5b5b5a555079711e67248215d2051346993f80e3080038f6470bc810005c54973213c6c67d07d3936776e5c72f72e96e9ae353b7ade44fdc1, 0x13f705265b86eee42dbba46f867886a4aaa4964a68bfb063088196523562e3b2d4b3cb5c92d33206001ae13c6c6b8ad2664b46070169f41f4e4d9ddb971cbdcba5ba6a76f5bc805a4b989d237c500931255c0610485a209f, 0x498e4125121689706db5b52e29147992523213e2257200835002000b830323985024a001808500a00000adc2b86d709e363a9ab8ad2553cc968c0e3923e83e9c9b3bb72d373101303a0b4162f0014e397b974b74d4edeb79, 0x5c4d709e363b4968c0e01303a0b1785253e8e39c90fa5eed4dc9b3bb725d2dd5bd49892adc3777217018437913ed36db90d206b22db004594308b158eb175ed6d0c2000d72e1153278d8c35142a9ab8a929f4748df140174, 0xb82485a200a02b54ea6dc2cc8b8ae1e62b47496d22f00395000982c03a0b4138c25805b53c040a98b22db5b50085c5228f32c52216b8e847008481d338661a1208a49f8010003012fc40c0000a02b54ea6827b8570f32662, 0x421009280060298c8c80072238c71800cc8a00b4a731723080038f646c58bd839000e441c815000e458b39a0140009e35c498928fa35371cd8dc90fa726bdd9d9747496dedc5b9b74df086b7769b6f5403906f37004fb08, 0x4367a93ad45949187b5a8b4f1311e8ea2d03c44d0ac1733309f94211f0885600034223c4780009823c478000445f0a1000602088cb13f000da121934000da116127001993312f05c569292da3b86588b18422322e4b2d83, 0x2ae4c7d2f8aa770ae1d4d5c5693325a30399880981d4a651461525a80c180a19f21ccdcf839013d7050d00ab7092d2559ea4e11d6a2461ed6a2d3ae5adc3511244629a00171525a81993312f0b4968ee18af4963e820134, 0x59496a02f0500050cfb0643402adc10e66e27ae08c372c0e49d8e33e0e4125a4a24a1a8938ac29ab5cb1821a6610977daab403c5211192a112e858da47513056000602994a80006b84f1b19f471c931a98043a42eda63a4, 0x1a42e6d559689840d32232a0c08400664cc4bc1258fa5ae08699d8b1e29095fd541b68aa25821000da1128da000d709e3633e8e39263530087485db4c748055c98fa5f154ee15c3a9ab8ad2664b460733101303a94ca28c2, 0x498d4c021d2176a01a601433ee918321a0156e1c9b6302a3e97c10e66e27ae08c372c7c1c803949692aa9d4db85991715c3cc568e92da45e0072a0013058075299451842b2a90da04367a93ad448c3dad45a788c5a172850, 0x5948d0b9902b98a6800342c04548a9000564ac59424a0006955024b5971c5461a4002c8e3624a002c8e391a40005106e59eb8aa65a4cc809f315a357b6016a59eafab5d5bd3803b524610000046a4560003e84f1c735c, 0xcca3b45988990664ca69581c441a0988900008883106000684710e2000e3d91c2e2b000131193b2964caa8db29a000372e2b494940a9d27263e97c10e33ea000cd2856e94ca2d94afb64c211dd2b07046d8a929a554c9819, 0xa514d06a88cc37814041501671a86d8001441b967ae2a996900a9d27263e97c10e33ea00a2941a514d29c0894c586e3f605010542ab0b39072095e88900164404008000b3d7154cb48a00e9393a9f652bed935807046de62, 0x686eb8ed000dee8285b9eb451490b3000c3c98089000054e93931f4be037125158b8ad22cf500064448b314894d280ed8fc0640015d15236c76800646e3e128db000b3ea65a408436ea7d83581994a80b31f62cc002b7, 0x17667dd230643402adc3936c60547d2f821ccdc4f5c150030dcb0af0724ec719f072092d252e2a4b692a6540ca0ae8370a215830869019208224b18d0a4f4b9230f656f53eca5931b48aa230d711a1405994d1da2a662804, 0xdc2883981456eb3694014000da1a804a00012810b88042001b439165e0840001e71a0640002159e0108855d5e15030fd250dc2883981456eb369400400153ebeac05b76340a000042b3c021f43a4d300a13c71cd7126353, 0x73c678718c513f3987d800646e3d950e3000e3d91bb31b400187aa41ae001c8881102001c887c0f8001b437f1a0000dd5af042aac0f03f0e6234c42801662340032362ce0c5980061f248468006d0e00398005c4442aed4d, 0xc0a020dd0fbb4c234198d0710e354008410235c39a9700e41104d157fa06803800722da00d01a000da0ef90400186f02d560106ead7d40042129252f057a234198d0710e35a62801081f0409881ae74839bfd724a5c6d209, 0xd30e9392108a0167b397fafd09809327006956dc0454c528a83450cd7e69941034000011f7282001c7b1526000187aa8208001c885f0be00191b5a1f60000a5a4a4b502ae8c21a4b3ea60a20dc0115bd285c986ed7d34, 0x42129250520d6218678d11be3c88090fa5d4a16fae4b5e2048248ea706e95d8d7ae47300d0da73c6781a5b71c6c50da9c619c39ae00620eaf5d569a452c5346d85a37d29c0d000646e3e1394d000da831062000008670ce, 0xc3d4c95d0007f4fcbf12b200187a9f1b6001c88760ec00332884a816bc4090491c6e86bcd33fa7e5fa07500028a4f665cc401019b4c3a4e48682800e6e34c401459f53003d4f71017c37593afb652d2525a81574610d2, 0x1a5496a055d09492a6895d26458d0d0da2c460dcf20f06895d3db052864fa3dbc61385740000227c4f80003369834010b8d3103ed4007371017c4204a494ce5f8893286808b1163000ae62c162000008a1943000c3c99132, 0xcda61d27243414007371a621c4593b280842524a0a41ac430cf1a237c7910121e369cf19e0696dc71b1436a27c311027f024831000045754b1800343730b1000cca0cda61d272434010b8d3103ed4007371017c425a4, 0x2ea17c00004066d306802171a6207da800e605167d4c00f53dc405f1081bac9d7db2969292d40aba3086904a49598b3281a5101d4eeae6b0d5443b5cb1b6564ae9ba926588b1862672fc44996040450c4901a000ae62b092, 0x2969292d40aba308692cfa982880204a4940cc6838871ad314008431074839b92034bc00e82c580776c1d8db9636d5ed515cc17d9c93055b7018a0620f41fedb9ce392f980d000722da1c5062000e34682800e6a210d1fd, 0x1f433411aab0e6084c428016601ea781459f53146da4a4b502ae8c21a42883701d580166c1d8db9636d5ecdfaa21d5011f95cd448240180ec001b4391030060003683b61d4003910b2164003910a21440006e00f64eca54f, 0xe6084c428016601ea781459f53146da4a4b502ae8c21a41b82524a0a41ac430cf1a237c7910121e1db3100b5cc0340510cb0c0d5a2dcb1b6c526f8a24044e59c076000da87c8a2000c580680d0000680f0510080fce9393, 0x1cc70005800029496a0004042129252cf0dd53003d4fb2964c0d2ab03c0fd468510e6620e92807262cc7d0cd0ec776d782c20938805a0201a688053381844e5b1007000c8db530e1840000d01e0a20101f9d27263e866aab, 0x7237487c800b2964cee8d200154f326625e156ac5abc0ec002db5b5cc5495651dda99611602e5b5b4cd5eabfad4068001880421292539207ee649b0fa710a01c9b391f624cb0130286ab6e0314068189cf39db702bee08ce, 0xd83b45d0a297f2bc812a9206a12b94a0a3859866800044c04c6966000621782bc5de102d9e22012574d78f020442650166204001c79a161ebb4b300061ea30ae800342c3c5d0ba000009291590007485619f3823e47c800, 0x19a00001088110001c88530a600299abfa98348c45b6b6b65ee181db494941084a4941483588619e3446f8f220243dc207326c144e93931f43342c8f9b6e38c069a2014444861cd06c70c6e0352b29a9a2b3d34c5558a184, 0x2801ea9e64b8570f31013059496a055db2eb500d01db460101084a4955f96bd33b51552e58db0ec335558535100cc6838860ed307d893270580e91437243e8982adb80c501a06273ce75afdb7b70614740af2ea702e0888, 0x3100b2d202190c408481f90d85862d83625b538298005e00864310212118e74132204000dd09a92658e5d126136408001a113626c0000222810800280109992d1da40845685c8bc05c0b8003683e63a00030f52634800188, 0x96c2e80d00015a4b88109499470c8100071e685918221282500038f6470c0810001f4be0420047104e583007b8570c55144267892a9e64cc405009d25a815740e8590a6129250520d6218678d11be3c88090f218cf469206, 0xb8754f3266205965c059d27263e8668d240c62009ad40356dada81db48129250520d6218678d11be3c88090f01a444861cd5f0ce5a4b3d108165400f9344028c238831456535362272c187402e0841f48d85315a4b881094, 0xb86052a9e64cc40b2cb813a4b502ae81d008620059d27263e80d5b71602e8872f86723e40d00071ec845d0003a4e4c7d188042129255b7b702c0682ab0a214c398f91600018b38f6d0c8d0e0530000100a525a8157403dc2, 0x14cf4c606c4e06125f80900074b320ac38a1903d0007221e03c000cc9989785c3a4b502d2019310129250331a0e21c234c500210e933972402c9859eb3aab56bdc0a66c516d0620fe102d9db70f4724e73e601600003dc2, 0xcc99880a013a4b502ae81d0080640d00b0a26202524a07e749c98fa0a6165558735e168ed20520d6218678d11be3c88090fb3d6756bd335b4bbec5840b67888048aaafb60d645cb0f15315fabdad41eadb80d2224301b1a2, 0x72614555873344611b113960c2781b0c42223e8298235e008699da854b72c6d87f1551308fc8683440c84cbf0d821e0f07f000ae0438870002787809a9da2a80004a4948ce76a163d16cc3f80071ec7c1b00000f70ae1d53, 0xb20256a0f9b6e38cc500d222430d100a1e8d259e9594d4611b113960c0b8740420fa46c3fad70881b25e0ed1282a8580090000886c8b0000e3e0b8aa000064c404a4941483588619e3446f8f220243c1f9d201a431a491b, 0x112710e004205800005da303372c6d85f0340000c988042aac1f8735002cc0580000f70ae1814aa79933102c027496a055d03b68ed20040326202524a0a41ac430cf1a237c7910121e06805aab07e144399d2500e4c7d053, 0xb6e38d8a10c19c316e0349678d2d5681a058b507659eb3aa74c18ed2267802f99d05c10833004000c3c9882e0000b2d459e5ae0b000033698749c90fa1a0064c40211f6e13325a3b48129251d71cd72c89da8b4e60d511e3, 0x5912a0098000444000980061ea68048007221c403800008064c40210949282906b10c33c688df1e440487814a4b692a055d00f54ee1664b8798ad181303a0250d1fd0160cc68388708d31441d21f6e487d0da73cd20cf034, 0x9e0aa548db6950b200e800b2385c0a0003e8aac0f5400162c42883f3a40342524a0426202906b10c33c688df1e44048790c68ae4c7d0530e60281ab141444e58319f1c63100983e9d0820d6d55b073c16c8405536cadb1c8, 0x13404c8880941d556c1ad9081866d9014390574d581d9af18e2da9429361c23ad7026000fa2ab03d500058b1094928109880a41ac430cf1a237c7910121e0fce900d218d1428b931f414c3980a06ac505119f1c6310a11ad, 0x272c1aa9e64cc4bc2e10c013404d030d29d004c0063400970aa9d4d5b0b8a92da4cc99897803f3a4e4cfa2ab0e602c0519f1c63c06001e0a20342524a0426202906b10c33c688df1e44048790c68a3e8298356282889cb06, 0x5561cc0580a06ac505111167a610ac9a25c56933266254ca969a5a20b2b5ce38770c86a0360839832f0a801d0000782883f3a4034fa04a494084c40520d6218678d11be3c88090f218d15c98fa0a6aac3980b0140d58a0a2, 0xa4b502a9e64cc4bc2d2634008b62e10b19d0a514a82cb29556c1cf0590b66dae193d60528b95d07d4502f8006d088c1f00061e810160003e81292502103c6202906b10c33c688df1e44048783f3a4034863450a2e4c7d053, 0x2846b6aad839e0b642eaa9523866db014590574d5827b271808b9dc0e322c2f8000443f0388003e81292502103c6202906b10c33c688df1e44048783f3a4034863450a2e4c7d0535561cc0580a06ac505111167a08ea6ae2, 0x1821fc001812c6bbc3e80003c1441f9d201a7d02524a0426202906b10c33c688df1e44048790c68ae4c7d0535561cc0580a06ac505113960c67cc511167ad271a004a9ab8ad220ea4b502a9e64cc4bc16c5c203a2c42fa08, 0x88300d40e9106498990b018204c0038f836304003fc5c54945d0c124c26c568f49713a9350ba0002a8598c094e16860800646e3e188c0000ff03f89424c2a859ca71740001110a166000110c715400187a9e128001879a1, 0x949282906b10c33c688df1e44048781e0a26201f9d27263e829d4d5c56931a00401283810aab0e602ea9e64b479896c5c201a4440510c33e0d5a2b3d1c6c50620a2272c184f0130be85a9a3fcb061646907d174a96d11c7, 0xa202c3984a042838c41d2494e4c7d05300e04edbdb815867c2c86d73ad1c515c162817c5a058240c1aeb3ce244304dd9480c81d00b5a7026001b501602c000011d6182000010580b0001c8b681f017c003686cc164001f4, 0x45e11eb16331b2000550d992a1fc820e61b2001c7b238503980002237236400664cc54d03e1d2108b8a92d405e14e041ad739749ce80807cc3340021a032621c22883fa60c63800a9ab8ad263400954d6c6645567d00f03f, 0x4941483588619e3446f8f220243c19b4c3a4e48680193100847db84a9ab8ad2634008025c420ea4b54f325a35b08686d39e6906781a5b71c6c50860ceb80cf1568c7a68b64669a850e60cd99b71b2534760beb5169ce22d7, 0xc680116c04a042065070331a0e2125188698a01c21d21f6e487d0d967224c9c130286ab6e0314068189cf39d6bedeedbdb815e616e08ce1d0198831672b76a2d38921e08f460c1d068000011781e0000760eeb503a00004a, 0x6b98d00225328a06c0d800722c2c6c800044038070000980380700060299c50000b704f1ae35371c24dc91d2726d31d230613c281bc8930004f1b18fab72e4d7b974b756f44fb79126001b408510a002a6ae2b4954f325a3, 0xa883c47b2468983a8002ef29a3a42d0e01cc3e0583fe2554e0418ea57869c730006472687c0003423807000033f992d199720c254e28f41e80009e3636b854c354818a481c7a0000442544a80009e1063a8f0000a009e363, 0x6e0275bcdb710a9282906b10c33c688df1e440487d4d5c56931a0046c6280af38ea4b502a9e64cc4bc2d1ad8b84e48e90ac01ce4da60bb66292dd228002a0e4f80d97204380dd345b24d30c8141e1555659231e839845083, 0x1804207796c5df2105590a00020c55962982420001a16022ac55800cc968c4b04e1dd2fc810005005d17819a211210800005005d09e3636b8bc0b6a789083f0003085f22747c8006d08e47c00006824ee0db8278d71a98c3, 0x8264c8b6083b440dcb70e20014d0168af1f5990710371492fc8423f1a6428810d300110e031182140007d5a42dc676d10e21debbc71000a680b47d2e2b48428b719db44384600e21debbc7080015e5d3326625e00dc52102, 0x24c23c7990aadc35084000a9ab8a92e34b054cd5a2ca13356aaf6331320014037900ad70428fa726749bbb9069ae909e3635c5496a0664cc4bc2d1d5559654c351231f94d0169001c22a88313f12b148478d324c1fc74cac, 0x8e4208506a1f8400600c000160c7e10a14e56085000044c04c810a000d72a9e64b4798b1a004a9ab62e110621160cb68fc82629c84000aa7992d189527e4185535c748e4c9e363a9ab8a92d40cc57096586a1f8402295ae, 0xd049dc12796e1ae353186dc042a4a1d56e47d3933a4dddc85c01f2275bcdb730ad81a6b8e5ef535715a4aa78d002099180558abd8e5b220c1ba1f2dc300000fa7264f1b1d4d5c5496a9e64cc58d0022d8b84b5c7723f, 0x278d8d71525b46b62e12d71dc11c3b1140d43f0805341c20b48316e82632c3b000b064287e10614f04c8a000cc9988b62802e84f1b1b5c5c5496a02f0b48558a8957b2960ec3ac84f01016bc8808e2315e5b6b6b59d72908, 0x2101dad42d425d60ec39144f03f1650e04b829e444102e4b22db076000a01bc8056b8e907d393278d8d71525cc968f312cb0d43f08047d1c2b20555b6b6a4987992e00154f326622d8a031a37900b534020f86b8e907d393, 0x210bbc200abb07210350c00018d2a9d4db840116c034b7024ee093c6b8d4c61b7013a3aadcb8e1f4bddbcdb772661598b603a4d347c28072e215253777217007c8e233c434ba2e2b48d8c5015ea4b503326625e168c6016c, 0x2dc1d80035c10a92ae00f913a4f1b1e64cc4bc1715a4b4634d305832145b53c04020c4fc4ac53130260002806f2015ae3a41f4e4f325a3cc4b887e1001c24189f8958a434c478d3000a00ba13c6c7993312f05c5690b60ef, 0x1f40d00039162c4484c000068d7042a4a278d4dc754d5c569292e3400954d6c5c2b6f6e049dc1186dc04eb791d43eadcb935ee748c2b4d6eecc5b00f8720a02e03971f23883b0c0132b5c77047130558abd8e5b220c1ba1f, 0x42065070331a0e2125188698a00cf0fb108e10e939e73ad1c3b39216436857aad673704a19381323387435f0cc614b395b1256a2d38c147a5a83b000722da085899000da1c58760000d09e35c6c6d4c3b364676261c9b92, 0x11434c0013c6c6d7009834a9ab8a92d53cc998b1a0045b17086036017f555659530d448c7e13704f5c1640d300154f32662c68012a6ad817eb02c18bf000e458d8c0000c8dac0b20016e2dbd4d5c56931a004aa6b633204a, 0x6b8ceda9b647262607d39213000009834a9ab8ad2525aa7992d1e62c680116c5c2b6f6e03b13c6b8d8c49b8e164214af5c1186dc04eb791a6615c9b4c1763e9d203902ae486c8ac21c06e9a2d9581555658f4246afc73083, 0x18f4d16055540c34a71834001535715a4a4b54f32662c680116c01306834c4c0e2094065070331a0e203124a310025a6280628e10e95c0724ab49833918f4d16cac019b5556592357f8ced914a0260009e3631c40001093c, 0x33e0d5a2b3d1c6c50510c4272c184f0c7b068186901d1347fc3e947174a281a800557993312f003b3a00e800016aac0caf0580a990b55540c34a740c7000064c404a495530198d00c4e11a628062874ae039255a4c19ca1a, 0xb017c5a5d679cc18609bb2445203207402d69c0f00006a0844c1f406a002a6ae2027532d2553cc968f31634008b62e10e20940650724a0a46200486b10c33c688df1e4404878345560fc2880b0e674806911014e4c86307, 0xcc4b62e1361b74a00ba01ba68b02aa9530d51f85d00072808010000646d584d00006b6e2dbd4d5c56931a004aa6b63322ab3e80781f8510161643984a042838c41d215867da724a726e79ceb47b803e857b140a770490007, 0x2003869a10627e254168c78a43b91f8d328423e240ed024771d53e1b175e434812000da834869000e45b4012024000578fa5ae5b81b8a497834c0056cb44afc63800a9ab8ad26340080d40f0761c4281ae15e027532a9e64, 0x2763640900006a0783b093b836e09e0b2186dc04eb790417c1ae085495535715a4c68010710a02bd6dc09d4caa7993312f0b46b62e10ba434618028c06c0e49a6b772e8e905fa801f408c7c390699555a25c02a61a87c8fc, 0xdc01009910ababc2a05255acb7ad1ad15c94f95b81eb280a1662ddb5c07800591a580a0000022a40780059105004c00035b6f6e00f076278d70498e271c2c842dc1186dc04d09d6f204adcb923a4039c9b4c176cc41c815, 0x6980e71a0120dc2ec0a8d924aa01d22cf009692a601b2bc2829a47e5b298b32d5558006c0002d024b3c1ad4cc68012d22d9ccab02d908357a52abbe330d200016e34008b896f11006a0000f012c694d2c1ab705a0031a012, 0x6a6215c70e2c68010e934c176e91400151b206c09910abb50292ad65bd68d721652354f92994517204c00012c680100dae2220b7a9a58356e06c0035c3e84f1c70e21316e1a9893b8230c4d5b76e0275bc80e662749c9885, 0x6becdc9c01b0018d00202d06b6916c8120dcb3ea66655801a55fd7757b6200f5555de4f1ae1f41c4215a98984956dedc093b8230db809d6f204dc90fab72e4da6b7730ae41b019e4f02b877a41893430538130007d09e35c, 0x7263e8c404a49414dc95c10ec1b44780071ecd83b00072219c3380003604c19b4c0680000f02d024b3c1ad4cc68012d22d9ccab02aa86e0d2afebbabdb1004c0c8d2012621072063a40fdccb8406938d405b74346159c99e, 0x2600003af0024000022f300e0031a0040080000201259e1b80f02d06b496d254ca80b66aee6558155434abfaeeaf6c401340c1280ca0e4946206901b7263e81a05154c14c0386742c23c6209e9cc010000130320d02881b, 0x3bd5c013ac80dc00187b5b0d20000c8513101292503f3a4e4c7d053b821d8368670000d2d18350000b73203400004802581a64b3c0f013a9806c1680002401167e1f0261b80dd4baa41c00f000008b1562577036000012b0, 0x59f60413ad45916a2d3db6b6ab941380000e04802019b49496a053c0dcac95580ba68a9858d280128380981ba98b3ec0a061a47780e81d000e443086100001009525a814f00981ba98b3ec0da4016aac0cdc3aaa83804acb, 0x35736c0e8270acb22ca593594ad2a201d00004802525a814f00981ba98b3ec0e64b460fce92abb6d6d5652a939b61e75ca438e1dd72db035a694325857da1582b0006d41582b0005701582b00000804a92d40a7804c0dd4c, 0xa7804c0dd4c59f607325a303b525722d15654a00e80000801c09525a814f00981ba996901faab0e6d7ccf8190a26202524a3a4e4c7d0530161483588619e3446f8f220243c370615654d1532161634a33320e0138640a15d, 0xe023ea4801080aeeb9575c66af2d88560016469588f001646a087000004802007037607325a35c809ce92b2a9215abb577050170d7add7b54cce3856000da82e05c000008a585600001e9f5285bc09c00012009496d2540, 0x1be3c88090fb039903c5a3b9636c2b01358696047d495a20055321608029cd40570c865c834771784f82b0006d415c2b80002401e9e314b637116e9c80f27444159e5b73b5f2ae714e001b50790f200009581cc968d71056, 0x7b463cd95759906ac5700000e0480f581016aac0cd3404ea990b5af2082c677ae715c0000f2e2016aac0cdc3aaa8414e1de14e00002007024b898a03f5561cdaf99f03285c28988094928e93931f414d400520d6218678d1, 0x16aac0c8135654d013ade54c858588ae5b767ace8b2ab8b9c57000b5169d690b200001c0900455606559027a6885805aa6162412d7813036144c404a4940fce93931f414c3081eb03990399a26be2ba77da84f871c3baea, 0xa602c903140421483588619e3446f8f220243c3490c68a2880e91167a6109c81e0ac29c57581cc968d7108f002b7a9e61f5561cdaf99fb3d674dfa9b164b9ecbe1bb5e412becea954370768b32aa2c40000402401c0f581, 0xa781c047801576102b90b15b61e573da838e1dd753dab886902b84403a00009007a78c5059add3901e55e55e3a2209f287900004a9e5403a56c6d61a80ae744413d61660000900707e749c989e1696e00c851310129250fa, 0xee0030c60e0ac00003d3da4eb74220000080480381907e749c98b40d2129250513103e82980b13c4818a0210a41ac430cf1a237c7910121f6e0863451444e488b3d308aac39b5f33e0757101eb0215b325a314e184572c5, 0xb9011171605ae4b380454aaa181f04e0bc1815b08611a8f55d8a53c02755aba87739a1f8300560000118a06036429dedac80c0000021d2364181ee0a7000da83f07e00004acadaac2b84b0a6130ee0002b0770ac0030c60f, 0x4802007c0b51eabacfb0215ae40445d552aa83143a220aa00a707b4cd6e860a70b6ecf2b2002b7830000024012e4044c0b51eabacfb0352ab955059cc52a02ea3a220ad45385ce29c1ed59564b1c3cda90c000009004, 0x2401003e05a8f55d67d81a95722a82ce6280fd558736be67c0c851310129251d27263e8298520d6218678d11be3c88090f088159751d1105502998a75baa941ed75ab2b1c302eb02772c6dad1b6a006cf2e742cb6e76856, 0x3a4e4c7d0530161483588619e3446f8f220243c108b413d6e034920218c51a28a203b816a8008a9551eab856a4b5029e013aacb2030077aab5c16581d00001009525a814f159534ccc2343b800008b92a4ad1a50ac830000, 0xaad5706e1541ca57e09069000e440f81f0016440180300004802605a8f55d67d81cc952ab9550026182baa56448036d45a74de8f6840560001603a07a01a0001f9d201a688050c2272d88050000240100c8513101292503f, 0x59f60732056a7800ee22ea03e1a6d45cba92184083f054c6e8fccd50900e8040006d40e81d0005700e81d00000404008000024012a0525c0b51eabacfb03990e93935ce714349b10bcf6834800008b8b02d47aaeb3cba0fa, 0xc2040383f054c6e8fccd50900e80f800005645c8b0125e07c0000400e04805aab094928398190a26201f9d27263e829b060156e02cb4e0436dccfb9e0701b41b1216107bdb7b140bed1c9139d501816a85c801152aa3d57, 0xcc96a2d3aea4de8f42225143c3241d00000801c09540a4a07ac0e64b4602d5584a4941cc0c8513100fce93931f414d8300ab70165a7021b6e67dcf0380da0d890b083dedbd402e4b961e01381f088baa99add051524302c5]
private def c_0_4 : List Nat := [0xd6c4201b10bcf6803000081556b861b08000009070b03992d1810080aeeb95755781000001200e0100f581cc96dc0c8513101292503f3a4e4c7d0535561cd400065bd70c30abb7b55c8d8e33aea01800012a814940f581, 0x801c222e2a7804ed45a7ad6b9559595a682c96f52e03e000090045561cc0c8513101292503f3a4e4c7d05304202d8300ab6e67dcf0386296e02cb4e73aa02a05255c407ac0e6403e0e97380d38a1d15d61f0e023f29e51, 0x16144e93931f414d8300ab6e67da385f2440200353c02606f3255273c0e18a00daa25506e2cfb46160565b80da0d82cb4e2e81483588619e3446f8f220243d7101fb961e0300483a80a0608881ce8d60e41220a0e800012, 0x2606f3255273c0e18a00daa25506e2cfb476e02cb4e0da0d890b083dedbdce8230756903006eb5169d590774e48f69a2ef106a9878a414eb12e7b81105c168203ab01a001b5045080000090040326201083f5561cc2524a, 0x2440200353c02606dcf038628160565b80b2d39cea80cc968c06a5143cac408d77aea190309ab12afc006800722da875811000010038120326201083f5561cc2524a016144e93931f414d8300ab6e67da385f2440200353c, 0xce31003006000010090190a26202524a07e749c98fa0a6aac3980b04217c0eb060156dccfb476be48804006a7804c0d80db02b3c0f54c00c000090040be06428b063100841faab0e61292500b3a4e4c7d0530156dccfb47, 0x310019c22a35c972cba8275100280002d06a0d0030d05000cda61d2724e201084a494064c43847416dccf39e1b4ce46434e6ca50c670c56be6144c8fa1f7690300e80cc59cad5a8b4e7011e8ed2d4248608080000fce9393, 0x6ca50c670fa1f63b0b386601a0001a02d01001868280066d30e93927100842524a032621c23a0b6e679cf0da672321a736528633862b5f30a2647d0fb182878050e8016198b380a0000b42201fb50ba80580005a0d41a019, 0x1384188e5a75c81800c027af0ec95901dae007964008000ae60281e0006849a81d0000b41a80400e04c770e8ad418158828a66b740880005a0d0030d05000cda61d2724e201084a494064c43847416dccf39e1b4ce46434e, 0xe001819b4c3a4e81c90d81ad5d6bbabb0200280003406a0100c98804201819b4c1a0749d05b733ce79ce8af06ca01c9388094929c20da672321a75c0628d947d0fb026338a181baa4b3c042e2014036a886336c0443316a, 0x708e82db99e73c3699c8c56be6146434e6ca3e87d81e1363d40855c2825322f811000ae62c8100000d40203405c064c40067080cc2524a092108e211cb4eb92e5d4904e5d5479f99bc034000120080d40453ca814957108f, 0x9bc07e0694cab87b2228753b55dc068000083606b01faea07c001a111607c0000400c0cda61d27243e80c9880423407db8416e4b20681d0000480200857587d67e53ca34f2a00061a0a0019b4c3a4e49c40210949280c988, 0x240d41a00401001819b4c710210e93a0b6e12925392032621c20c869d7018a5cea7950292ae211eaeb0facfca7944628d033cd7cc282173ce7457836242c20f7b6e5003699cb651323e87d89c05c0340888802026ed801d, 0x2207e04c0d1d2044000042984f40e81f00004a9e540a4ab8aa2d72aec5d80e8000240d01a80d01001819b4c710210e93a0b6e12925392032621c20c869d7018a5cea79500628d033cd7cc28211f6044440430216c008800, 0x672321a75c0628d947d0841f7738068112e1570a64091d0b9168d9701a000090040680d40680a010aeb0facfca79469e54003262010806066d30681d27416dccf39e73a2bc1b280724e202524a7083699c8c869cd947d0fb, 0x59f94f2880a01a4eae68ec2ce0440f81d0cc45844023086020001a124808c000711fb5c8088000240101a02d06a0280453ca814957108f57587d67e53ca201868280066d30e93927100842524a032621c23a0b6e679cf0da, 0x71e154088007281340680071ec880500002401016835068064c40067080cda61d27243147d0211a03ed403880949282906b10c33c688df1e440487ba01916dda719e133701b2b9e73ad7c6d0af30ace41b1216100215d61f, 0x66d32dc1a073c9a57108f0e0a00e9392032621c204a4941898a0520d6218678d11be3c88090f014431a28a2260ce40fdc0720d24068111f4e20420fb0cc2923391b2b93ee3680f05ef04118006d403c078006d07d40f800, 0x1f61483588619e3446f8f220243c045b8014431401d2724e103131468a28898339434cf0ec5c0720d242153ca81496ae2db0e027c0f8c5a04886d98d75bc6e81f4b1abe4a2d79049c00d80003400e048030d0a7950292821, 0x310084680fb014431403840c4c51a28a2260ce50d33c309700d03881080bccd0ab7a86a0d25c4b62ba96ecff9784fd070ed07108c1d03e0020e00038f6470a41d0000457401c00002401c0e84a49401819b4c032620108d0, 0x1493ed1844306c0e02bdc4006ba95503a9fe7108183ca300d80030f5300f0003910780e8000340080481680706a01819abac3eb3f29e51698749c90fa8874f2a05255c423c3804a4941483588619e3446f8f220243edc019, 0x5a0d01a84a494018045b80c4c52e03900326202906b10c33c688df1e44048780a218d24210d0a7950292821066d30d039e5cf5713481d3a4e48762e211eaeb0facfca79447da80708d14511306728699e01f01a0447d087, 0xa81495710d0500064c4384094928045b80c4c50108520d6218678d11be3c88090f014431a28a2260ce40fdc0720d24d039e1f4e204255c5b69a41184206c5a9184fb0482f6481bd7a81ec3e5b403e001b502404800002012, 0x10c33c688df1e440487808b70028862807081898a3451444c19ca1a67827da480d0223147d38810807c9f06604621c52043b6044c0805d9d422404c67b3c0a96ebbeb6215c0f80005a0d009007a78b9c03033698749c90ec, 0x20243c0510c68a288985c0720d24681a073c034088fa5003b17381f23a56a2191703b570122692d42901b46703e0015c21d0480000902d0680d403d3c5ce01819b4c3a4e4876540a4ab8847819310084680fb0949282906b, 0xc4c50108520d6218678d11be3c88090f014431a28a2260340d039e5009a411c672b408c000040240b41a834a7950292ae211eaeb0facfca794403033698749c9019310e102524a0116e0313140421483588619e3446f8f2, 0x1e440487db8014431a280d022290030336983407da803a4e49c206262828898339434cf043d3ca814957108f0e0e204215a2b810e36dcb05e02de085706c00009035a7950292ae211e01819b4c3a4e480c988708129255b8, 0x10c33c688df1e44048780a218d14511301a0681cf19e01a045c4084500290118368ce6553302a8daef81c03caeaf647f823000da81e03c000ae02a03c000bd4a30380000d01a8070240840c9880949282906b10c33c688df, 0x3a4e49c2062628d14511306728699e0fa0461984e10603c1fc4d8ad0200f8364263341f41fc540460001110707e001809a161e25c1f00000e0480ed3ca814957107000c0cda61d2724064c438409492adc0626280842906b, 0x421483588619e3446f8f220243c0510c68a288980d0500e20ae0388ff5d4ca82a1523fc2e3b10700000114007e0000903406a01e9e5400e001819b4c032620108d01f6129250520d6218678d11be3c88090fb7002886280, 0x218d1451130b80e41a48d0340e787d2807115452f0230840fc1c48405e99855c7f2b504dd68160305a80c0000043300c00003005ad38160000480ed3ca814957108fc3eb3c38006066d30e9392032621c204a4956e031314, 0xc4c51a28a2260ce50d33c1f41984e10603c1fc4d8ad0200f83642676072c2bdb10460000900706a0d00fd3ca814957108fc3eb3c38006066d30e9392032621c204a494022dc0626280842906b10c33c688df1e44048780a, 0x309701c8349340034088fa7102100c13e22f10c0b02310e2901b467054465df057b8802d755cb97e060000120680d403d3ca801c003033698064c40211a03ec2524a0a41ac430cf1a237c7910121f6e00510c500749c9384, 0x1080d821c671380a8083beb5e0e8138230000100903405a0d40fd3ca814957108f57587d67e53ca2129250520d6218678d11be3c88090f0116e003033698064c40211a03ec0510c500749c93840c4c51a28a2260ce50d33c, 0x260ce50d33c3086800681110e290ba8232557125faea0460000903406a0840c9880949282906b10c33c688df1e440487db8014431a280d022290030336983407da803a4e49c206262828898339434cf043d3ca8149571388, 0xb90ba89f117c376d80f44523e0600002d0080d00c98800ce1019b4c3a4e485f096434a3d01cde0540000903405b4f02524a0a41ac430cf1a237c7910121f6e003033698064c40211a03ec0510c500749c93840c4c51a28a2, 0x80481a82da7950292ae211eaeb0facfca7944030d05000cda61d2724064c4384094928045b80c4c50108520d6218678d11be3c88090f014431a28a2260ce6e03906923e87d81f0302585f0e909c08c155490176a2b5d55, 0x720d247d09405c36d514e10cd6a04ddaf084b9c51db53d608c0000405a064c40067080cda61d27242dc68280094928045b80c4c50108520d6218678d11be3c88090f014431a28a2260ce4470d613e3144b0ec17d3740f800, 0x16e0746501f04737ad80959c21fc2e904554078225b60846a02bae72d4ec00b0160000d41a02da8001819b4c032620108d01f6129250520d6218678d11be3c88090fb70028862803a4e49c2062628d14511306728699e5c0, 0x315d40c00061e4ac0c0000240101a82d06801868280066d30e9392032621c204a494022dc0626280842906b10c33c688df1e44048780a218d145113067286ae0390692034088fa1f6aeb0fd3c59f94ea0651a4a0606b08e, 0x8018045b80c4c52b9013aea17158819310e1019b4c3a4e485b8d0500129250210a41ac430cf1a237c7910121e028863451444c19c88e0363384fa1ab80e407d5259c21103f84b146fc91d81f0001c47fd7503c0000228e, 0xb6d0f91d82f0000d002019310019c2033698749c90b71a0a002524a0116e0313140421483588619e3446f8f220243c0510c68a2889833911c0580981e0375484f9a073c67862b883a0201653db59164aca02c40d36411800, 0x22086dc00a218d16b90a600ce1019b4c3a4e485b8d05001898a0a2260ce44701619c04c4f9a073c3147d16a03e0be704b54f607c0000400c022dc0626295c80b013aea17158833698749c90ce09492ae03900321fc82023, 0x3a4e485b89518a058098d0042022dc1a073c6780501e9436c06704a4941898a5c07201483588619e3446f8f220243c863491f43eeb901f0840903348c23a0bc00004068064c404a4941483588619e3446f8f220243c0400d, 0x1f6129250520d6218678d11be3c88090fb70028862803a4e49c2062628d14511306728699e5c0720d247d38836603c21066138474083b9a220c41244faec2f55914d01e000d0b0114a0d8000350080d00c98800ce1019b4c, 0x310019c2033698749c90b71a0a002524ab701898a0210a41ac430cf1a237c7910121e028863451444c19c88e02606d0d5c07203ea92ce10fe41051827476acab80100000d41a00412b6c2e581303601819b4c032620108d0, 0x340e78628239c12d53d8230000d002019310019c2033698749c90b71a0a002524a0116e0313140421483588619e3446f8f220243c0510c68a2889833911c0580981e0375484f8c520808c165b693eb20a14d904600002019, 0x4617023d775654d0a6abb350bbc1208319ab6b1e19c18c03c00591c760900000406a256d8019310019c2033698749c90b71a0a002524a0116e0313140421483588619e3446f8f220243c0510c68a2889833911c0580989f, 0x80b41a895b6172c0c98800ce1019b4c3a4e485b808b700280b01303c06ea92cf19c084680fb0949282906b10c33c688df1e44048790c5001898a3451444c19ca1a678681cf19e18a3e9c44a105f8141b00f2d478eb3810, 0xce1019b4c3a4e485b8d050012925008b701898a0210a41ac430cf1a237c7910121e028863451444c19c88e02c04c0d8ce13e86ae0390692681cf0c51f43eee5db001e250172a29c3380335a84f610a5a81f06c03c00034, 0xb80e400c9880a41ac430cf1a237c7910121e02886349066d30e939202c3387d0211a03ed4038468a2889833911c2dd0d01303603e6f02e0cc1086daa2b502504f9a073c31670ce003e9ec1b4b50200000203505a0d00c988, 0x10c33c688df1e44048790c68a28898339435701c81a073c679a48c51f43ec470b701f3784a02e1b6a88335a80845a80801f1372911d8a383e9ecd40bda713d14400f0000886e81f0000b402035068129250060116e031314, 0x396b295a53d0580000301904f4a0e50240000100981b4340180c81f1376bc082b240609e941ca046001c7b238560400000406a0b41a008b70064c400a02c04c0f01b00c0cda61d272433868280708129250626280842906b, 0x13e86862b8810809172104a693843e540102b2c164e059164eca0b03a06d032ab47994f5f09090580001a00402401ea0008b70064c400a02c04c0f01baa401819b4c1a0084d039e33ce10e939218ae20424a4590f9ac9d94, 0x1544189f8950cd378210945445aa524bf4762f645023000e3d91c2a05e0000203406a01c0901602606ea92cf00c0cda61d272434140019310e102524a0116e0313140421483588619e3446f8f220243c0510c68a28898339, 0x80d41683400c34140033698749c9019310e102524a0116e0313140421483588619e3446f8f220243c0510c68a2889833902c04c0f00f04606c670fb434cf0c25c0720681cf19e6923147d02c5107f40d2b2aef5ac17ab1, 0x1be3c88090f218a00e93927081898a3451444c19ca1a679701c81a073c678628fa04680ebb1d88860c6b582f0702a8078000701fc820100700025248d4760e00003406a01c0d02c0620015cae4a9357e9f627a54b7816000, 0x3a4e480c98870812925008b701898a0210a41ac430cf1a237c7910121e028863451444c19c81602606c0c00f1d80aab583101e0000203406a03c045b8032620050160260780d806066d30108d01f6129250520d6218678d1, 0x310e102524a0116e0313140421483588619e3446f8f220243c0510c68a288983391d80aab583103c0001a8345c81800d02703006800591030060002b9a54060000040326200338451ca3ebb816000010168061a0a0019b4c, 0x73c83804bee9669a4048000680d403033698749c90fa032620108d01f702417906062001c886f0480000201a0368681253404f4a101823b48b66bb2b15de20d5e0230015d6bb9ab0460001681b00c34140033698749c9019, 0x22e2011a883faacabbd76abeac4d785c312b781203111c298049d40506fd6ebd9b68b6c0480000ce2012033698749c90d0500064c4384094928045b80c4c50108520d6218678d11be3c88090f014431a28a2260ce44f9a0, 0x218d14511306720680f01baa403d0d577aed554d7acb0633844700d000010038061a0a0019b4c3a4e480c98870812925008b701898a0210a41ac430cf1a237c7910121e028863451444c19c81a03c06c07a1a340e78cf00d, 0x3406ea92cf13e86862b88108026d790401aac901d349c33803e2c859764eca2ca0ca6e15a53d7c272c048000680100c8092096bc030d05000cda61d2724621c204a494022dc0626280842906b10c33c688df1e44048780a, 0xae0036d780d0000100c98800ce1019b4c3a4e485b8d05004c19c88e43550292ce1088aa8068000680100900700c34140033698749c9019310e102524a0116e0313140421483588619e3446f8f220243c0510c68a28898339, 0x11e03400a035775d719dc4555386d845e9bc0b8008000240d41684a494018045b80c4c50108193101483588619e3446f8f220243c0510c68a2880b009a7950292ae211e0740d80f066d30e9392aef527199af0163b173831, 0x68a288983394343e87da030550244e40d8be26c048000240101a03501e01868280066d30e9392032621c204a494022dc0626280842906b10c33c688df1e44048780a218d14511306728687d81b02c0269e07003b50292ae2, 0xb600400689c8bc044068002f4046b901100008808811000130bc811000e3e0780d0000480203406a00409d3ca8001819b4c3a4e486b2c301e34140019310e102524a0116e0313140421483588619e3446f8f220243c0510c, 0x1e3e80c9880423407d8311d83a405c0db902c30d8100120000203506802403033698749c90011acb0c07819310084680fb0949282906b10c33c688df1e440487808b70028862807081898a3451444c19ca1a67807c4ddaf, 0x4941483588619e3446f8f220243c045b80141888631468a28898339434cf007801026b0c6b53ca80034048118be2722f40902c004001a1056058000120080b41a80900204e9e540a4ab8847d49aaa01819b4c3a4e486b2c3, 0x156e00c80001b704078000140040489301a00004009130028000013e8024000011c4020000016b80180002100c0cc6834c0037043b0e333ce79ce8af002000020120680d403033698749c90fa032620108d01f6a01c204a, 0xaa40c40000458606c0d80000c2141580003c082f80200000041002000006804b8e054000055b7048000108016f208c0001f03203c4e8210000780d0016e007c0000f0320746181e0000180081a012d4c0e8000024f00d000, 0xc02003812748d30c2b316f86794010d2e840c8d03f8a31e50cd3c5654d0b6a789100fc000350ba270484b5b606b62d03f000da11383e0000640e83a1715d41d000342c3c5b03a0000780d09a07000018acf0660000d834, 0x5c423c0e03da92baaaadc4ae37230d83f0000901500a034004030090320200202305ae91a61d2724362dcb7769a61598b7c33c0eabad77c0a1041f03f08084cf350707e0001a00906b37a2802e080000120090540d411804, 0x26108200000100181a81cb4823d710420000100903505a018040310020cc03d770274f2a05255c423ea483daaaba8aba60b895c47e040080002c8dc9080000048190080480300806a0b5d234c3a4e486c03f0274f2a0525, 0x10c18c28bb50154967ab2a6809e9451db496270c95e140050780140000901181d056004150090680d583185176a023bd1e05c10c000355c8180138180300000c82a0460900d80900c0107d0d8726bdcc283f6c010027d75, 0x80d40301b080e48e90bb02a36540396698e902814f08404d5903a03010c0a1031aa1142480003a0ac00809010090150235ee3e9c930630a2ec0a8d921c67d4047a8a31e50c0450000d01202303a0ac0082a01201009006, 0x6982ed9883902a3642484a0274f2a05255c423ea4d5506c0f5755c4ae37230d80e0000480201901e01c0083509404e9e540a4ab884794e1a95cb02836b86b78b203600006407d77aec3502500003c074158010540240400f, 0x100a81202300c0b46ab0630a2ec0a8d95eed301c9735cf6d8250000569282480005a0d409004aee04e9e540a4ab8847d4907b555755c4ae37230d8400000b41a8120080240402b0020a80e82303e0901c04072474807393, 0x2350202553c1581300a570aaab209384d0940001584901a06404390aef5daaaa2487f4146f06ab241340000401212c1a02aa4a09d5904cae00ec323d60e4130000020760ec002b993a1300001e034e8c2580003a0ac00809, 0x33e92cd898f59f5debb1a4c6613eaad3324e9094584da2c00828000004a14010005732642780003a0ac0480105408c030340100d406812048c18c2af71f4e485d815060c506c90e33ea01a61f0aa42c02e8d51391dc9f84e, 0x680b4092f71f4e49831851760546c90e500d301c9b131f5482504515a40c4640c8ee0b8831652d1478285a8028b9e9e02e000010040240460ac150010700d00480703a04825b065ee615a60391760546c93b3e0e407d392, 0x5d5116b6226018001b42490740018080c01800015001056074020240100d4030090460497bb061f4615c90bb31e6c54002e07410c8191a08a1746ad1f96b5010c53cae005017000008074158010460901500801a0181a809, 0x3a4e4adcb777203ea928441e69162283a0000b403d405cf496ae2db0640001a00a0340241581200e0041a80800c06416804748d30e9392b72dddc834d1f4df2a92cfa7950292ae211e072a4d552ae9807e00cabe0c81d0f7, 0x5ba110000340480b41580a0340640480400c0200380102403009d76aeee91a61d27256e5a6b7772089814ab1a66af1be19e21b54967d6baaa55d300fc8e56cc195aa074b2165d700860000501a00c0040482b01e06424b4c, 0x261101f2b2052062d4538a6884ee42b12da9e2aa5752ac106424c64c04fc2710a05c0001000a034004030090560101c01905a0d40380c026e91a61d27256e5bbb9069a5d1be2806895debb22656263814d33086182d2028, 0xa701100002304802415001056074020085eec187d1857242ec7f0155f00fc000340480a8048200340280782b03208c1680400c0481080806a01c00d5259e0b8ba3a4698df0e9185500e4998b44b722bda6b77674e401f80c, 0x320100403505a0b838d722e8e900634c6f804ce918521aa00cf575724cc57b3445623eadc80515e639a6b77674e40969180521115903cad64683450708c0001182d0120d425834054cc509cde0b4119db0480780f000018, 0x2101c5801c0000d41680800c1240c82b0020480501a00803c0482e0e35c81fba408cd306a0ca3a55d5c9013b734f1a6b77a80e42928175c487847dc4038ba81e8170000901500901a0800d00a04603c1c00100c0841581d, 0x97e4089f82f00a0001a80800c0cc04d49aab70ca986a2bc2800e1747491fdbe28005c0000d806054074158080120101683100209011835b8657aa4d55c36100070175eec187d185724d305d83902a3648714e1e80bc748e0, 0x100a803005748bdd830fa434be19c81500a0000402a0120800d00a04808c0780100c0341581d09206c168190420d42000e02ed31be1d230aa01c90c0662d107d5b901843402a1315ed35bbaf6078ce9c812d44810c14a4d, 0xae402c029745eec187d185724d305d9c524e7c14002f720e58270160b48901e03d004244bec200040000f00906812dcb605ae53125ba4d07e16c015560040015cd1907e0000d80f0700380b8a83230801e80064728c1e000, 0x1c94ceda2db02ea005d9d230ae48605b9748d35bbb904480a40100001208c1580d092df1b01f002ce4220a2402e001b423702c0000d82a0020741202d0460ac0481e06a1240d03103e0e17104001c05ea4d5505cb3b02dc8, 0x1b2114a78050000d40900406210001525b49502a4d3caaa04d58acbaed5aeb80055905d00e605aac0080003300803c03809054074118240100680500100c0ac248190360b42000e5c4008ea08faf004d58dc3aec0a16f2dd, 0x26ac80c53400ae91a637c3a4614cf10d724cc5a15b915ed35bbb3a07ce4014844b50ac509d75aa8104ab4c61f84fc2726021572001000046090150010560740400903601003002084ac80c01360c050c28d51182ec0aa5a, 0x320b5d234c3a4e48c2b31b72d34ec88e6eee4014da8018805be2802e94d02216d4f00dd0fab19102d573d6f01c0000103803e044028000480a804820034028078060560640d8040460b4108350100c41980700203801042, 0x4064048350080180403103601c00833024e91a61d272461598db969a764473777200a4062016f8b92d400e564102bb555562b2caba60a660e87e2bcb676a8190110000041581b014068120230540080480601001c02012, 0x69a764473777200a4062b1a66af177b7c33c435a10af6745b008d70b51555739574c005ed51001f82ac1d1ce24c1fc0e02e5160440032394a0b80032395c07000006024024ba3a4910df1400170000ac1680a0340901182a, 0x320180480406a01dd234c3a4e48c2b31b72d34ec88e6eee401480c080ac6998110c1690142dd0220001000f0420ac050190120a8118040040b4030080620480380106606c1201a00a075d234c30acc500d76080749c95b9, 0x1e065d234c3a4e48c2b31b72d34ec88e6eee401480c56411013d28b900dd0fab1a4b6933304718c4a40880004808c1500200c0240d804748d30e939230acc44700c022ac80c00e01c0000082b05a06c0501a04808c15002, 0x3a0b409007748d30e939230acc6dcb4d3b2239bbb90052df0cf10d6842bd9d00c402a00070b00ba3544e0110815c00802e5623a496d33810a2d73caca44668050000020ac1681b01406812023054008030090080c41a849, 0x540245d8110000301202330a0380000a054c180600000c08c1202a0120080200800ae91a61d230ae499888e0140305688c02004405000602088c000c000080078210020ac0d80a04808c150020320240301a00a0101a80d, 0x640000201b0141095901403005000029056e4015800040030119f0052000110fa0500001002b0440300083904e0000502a5ee0880000e012d3010000022a000e00002a0240400e1b205c000110100540a80001c07415801, 0x420380a8220322c06a8140800d8080e915a26ca709c0ba04c562b1aec12a0411e49a7166184c1ec00800015628054000150020301902201c0c00a80003c03c0c8af0700000e01e012e580f00002e0901910e06e00014392, 0xa0481381700e0640784903a004140110560d4100090382c02e8d5028102af82e06c04056802a79500b9d25b88b896f0161148794182503e008002b9a3407c0001704e0180283500806c0500d06e07c0101e06409016838, 0xa7950292ae211f5242014e06c058af001016714178e91c101c0080002e09c0901901e0ac2482d06e0c4008240460c80880c05004002835a7950292ae211f526aa84006d7204521e1e90d8178e00020001024b0200000301a, 0x380cc0300f0200a00904029d4f2a05255c423ea4d5524e006afdc3118b3b02dc88f55c801db149a3c52100b89603065c3b002001b41150180018097f1aa02c058005731bc0580000809c0b8120400181902405a0141a802, 0x1405c030010275d8202b11585381b555ad649ce282f1d21382d40c09e0ec3207275202c26c775905a00604428a014002b97840300036a04c02c000110480c8cf8030000101381706a0c40101b03c0880c82005601c0400a, 0x2e010a7806000004088040109680400000a020460090000040a00500001c1a81700c0200881c0140d0008050585948d1454a62e4008000080801902400a0d41b80d01212c0701503c088148030360d00e03105a09c15002, 0x200001031056080508080000140c8220623780300000400eca0050000280283159600c0000a062009640020000240603700c020010038f20080000b00804c060000021080580001206c0501c0040200347a01400000806, 0x401007032088788010000100153d004000028025680080000200764c0100000a02818aca008000030080020cc0802802512c0080000201c1013400200000804a68004000010160600200000202c022b2]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 666115 846624 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1900 117 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 846624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
