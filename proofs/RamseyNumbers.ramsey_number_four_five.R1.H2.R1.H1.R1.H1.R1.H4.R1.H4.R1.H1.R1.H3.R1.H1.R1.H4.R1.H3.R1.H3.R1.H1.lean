import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 850592) = true := by decide
private def ptags_0 : List Nat := [0x63063000470630000f0630007a24b, 0x1802b38b1c02b28b1804e08b00065063, 0x4d6710005d4710004d47101404e48b, 0x5d8710004d871000498710005d6710, 0x49c710005da710004da7100049a710, 0x5a471000564710005e2710005dc710, 0x5a871000568710005a671000526710, 0x496810005d4810005ea710005e8710, 0x4d881000498810005d6810004d6810, 0x59a810004da8100049a810005d8810, 0x4e0810005dc810004dc8100049c810, 0x526810005a481000564810005e2810, 0x5e8810005a881000568810005a6810, 0x4d6910005d4910004d4910005ea810, 0x4dc910004da910004d8910005d6910, 0x564910005e2910004e0910005dc910, 0x568910005a691000526910005a4910, 0x5d6a10004d6a10005ea910005e8910, 0x4a0b10005e8a10005a6a10005a4a10, 0x5a8b10005a6b10005a4b10004e0b10, 0x5a4c10004e0c10004dac100049ac10, 0x5a4d10004ded10005e8c10005a6c10, 0x5a4e10004a0e10005dee10005a6d10, 0x5a5010005a6f10005a4f10005a6e10, 0x5ab410005a9310005ab210005a7010, 0x456618004d461800454618005eb410, 0x59a6180045a61800458618004d6618, 0x45e6180055c618004dc6180045c618, 0x5a461800564618005e261800460618, 0x5a861800568618005a661800526618, 0x4d4818005ea618005aa618005e8618, 0x4d881800458818004d681800456818, 0x45c8180055a818004da8180045a818, 0x5e2818004608180045e8180055c818, 0x5a681800526818005a481800564818, 0x5aa818005e8818005a881800568818, 0x456918004d491800454918005ea818, 0x4d89180045891800556918004d6918, 0x55c918004dc9180045c9180045a918, 0x5e291800460918004de9180045e918, 0x5a691800526918005a491800564918, 0x5aa918005e8918005a891800568918, 0x4dea18004d6a1800456a18005ea918, 0x45ac18005a6b1800460b18005a6a18, 0x5a6d18005aac18005a6c1800460c18, 0x5a6e1800560e1800460e180045ee18, 0x5ab218005a7018005a6f18005aae18, 0x454520005eb418005ab418005a9318, 0x496520004565200051452000494520, 0x45c5200045a5200045852000516520, 0x5e2520004605200051c5200049c520, 0x5a652000526520005a452000564520, 0x5aa520005e8520005a852000568520, 0x496720005d472000494720005ea520, 0x49c7200049a72000498720005d6720, 0x564720005e2720004a07200049e720, 0x568720005a672000526720005a4720, 0x5ea720005aa720005e8720005a8720, 0x558920004589200045692000454920, 0x4609200045e9200045c9200045a920, 0x526920005a492000564920005e2920, 0x5e8920005a892000568920005a6920, 0x496a2000456a20005ea920005aa920, 0x5e2a200051ea200049ea20005d6a20, 0x5e2b20004a0b20005e8a2000564a20, 0x460c200045ac20005e8b2000564b20, 0x5e8c2000568c2000564c20005e2c20, 0x564d20005e2d200055ed200045ed20, 0x564e20005e2e200045ee2000568d20, 0x564f20005e2f20005e8e2000568e20, 0x5a9320005ab22000565020005e3020, 0x49462800454628005eb420005ab420, 0x45a628004586280049662800456628, 0x49e6280051c6280049c6280045c628, 0x5a462800564628005e262800460628, 0x5a862800568628005a662800526628, 0x454828005ea628005aa628005e8628, 0x458828005968280049682800456828, 0x45c8280049a8280045a82800498828, 0x4608280045e8280051c8280049c828, 0x526828005a482800564828005e2828, 0x5e8828005a882800568828005a6828, 0x496a2800456a28005ea828005aa828, 0x5a4b28004a0b2800460b28005a4a28, 0x5a4c2800460c280045ac28005a8b28, 0x5a8d28005a4d280051ed280045ed28, 0x5a5028005a4f28005a8e28005a4e28, 0x5eb428005ab428005a9328005ab228, 0x4d673000496730005d4730004d4730, 0x49a730004d873000498730005d6730, 0x5dc730004dc7300059a730004da730, 0x5e2730005a0730005de7300049e730, 0x5a673000526730005a473000564730, 0x5aa730005e8730005a873000568730, 0x5d6a3000596a30004d6a30005ea730, 0x5e8a30005e2a30004dea300049ea30, 0x5e2b30004e0b30004a0b30005eaa30, 0x45ac30005eab30005e8b3000564b30, 0x564c30005e2c30004e0c3000460c30, 0x564d30005e2d300045ed30005a8c30, 0x460e30005dee300051ee30005a8d30, 0x5a8e3000564e30005e2e30004e0e30, 0x564f30005e2f30005eae30005e8e30, 0x5ab23000565030005e3030005a8f30, 0x4d6a38005eb430005ab430005a9330, 0x4a0b38005a6a38004dea38005d6a38, 0x4dac380049ac38005a6b38005a4b38, 0x4ded380049ed38005a6c38005a4c38, 0x4a0e380049ee38005a6d38005a4d38, 0x5a6f38005a4f38005a6e38005a4e38, 0x5ab438005a9338005ab238005a7038, 0x5e2a400049ea40005d6a40005eb438, 0x4a0b40005eaa40005e8a4000526a40, 0x526b40005e2b40005e0b40004e0b40, 0x49ac400045ac40005eab40005e8b40, 0x526c40005e2c4000460c400055ac40, 0x526d40005e2d40004ded40005aac40, 0x4dee400049ee400045ee40005aad40, 0x5e8e4000526e40005e2e4000460e40, 0x526f40005e2f40005eae40005aae40, 0x5a9340005ab24000527040005e3040, 0x4d6a4800456a48005eb440005ab440, 0x526a48005e2a48004dea48005d6a48, 0x5e2b48004e0b4800460b48005eaa48, 0x55ac480045ac48005eab4800526b48, 0x568c4800526c48005e2c4800460c48, 0x526d48005e2d48004ded480045ed48, 0x460e48005dee48005ead4800568d48, 0x5eae4800568e4800526e48005e2e48, 0x527048005e304800526f48005e2f48, 0x5eb448005ab448005a9348005ab248, 0x526b50005a4b5000564b50005e2b50, 0x5aab50005e8b50005a8b50005a6b50, 0x5a4f5000564f50005e2f50005eab50, 0x5a8f5000568f50005a6f5000526f50, 0x5ab250005eaf50005aaf50005e8f50, 0x565058005e3058005eb450005a9350, 0x569058005a705800527058005a5058, 0x5eb058005ab058005e9058005a9058, 0x5eb458005ab458005a9358005ab258, 0x526d60005a4d6000564d60005e2d60, 0x5e8d60005a8d6000568d60005a6d60, 0x5a506000565060005e3060005aad60, 0x5a906000569060005a706000527060, 0x5ab260005eb060005ab060005e9060, 0x5e2f68005eb460005ab460005a9360, 0x5a6f6800526f68005a4f6800564f68, 0x5aaf68005e8f68005a8f6800568f68, 0x5ab468005a9368005ab268005eaf68, 0x5a4f7000564f70005e2f70005eb468, 0x5a8f7000568f70005a6f7000526f70, 0x5e3070005eaf70005aaf70005e8f70, 0x5a707000527070005a507000565070, 0x5ab070005e9070005a907000569070, 0x5ab470005a9370005ab270005eb070, 0x5ab478005a9378005ab278005eb470, 0x5ab480005a9380005ab280005eb478, 0xa1062010910620108906201005eb480, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109146201, 0xa44620109c46201094462010b946201, 0xbd862010bc862010b4462010ac46201, 0xa9882010a1882010998820109188201, 0xbc882010ac482010b9882010b188201, 0xa44a2010bd882010bcc82010acc8201, 0xacca2010bc8a2010b44a2010ac4a201, 0xa44c2010944c2010bd8a2010bcca201, 0xaccc2010bc8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xacc83010bc883010a48830109c88301, 0x99ca301091ca3010bd883010bcc8301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbcca3010acca3010bc8a3010a48a301, 0x9c8e3010b44e3010944e3010bd8a301, 0xbd8e3010acce3010bc8e3010a48e301, 0xbce43010ace23010a4a230109ca2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd8c4010bccc4010accc4010bc8c401, 0xacd04010bc904010a49040109c90401, 0xbce44010ace24010bd904010bcd0401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e5010a44e5010ba4e5010b24e501, 0xbd8e5010acce5010bc8e5010a48e501, 0xa49250109c925010b4525010a452501, 0xbd925010bcd25010acd25010bc92501, 0xbce45010ace25010a4a250109ca2501, 0xaa506010a25060109a5060109250601, 0x9c906010ac506010ba506010b250601, 0xbcd06010acd06010bc906010a490601, 0xa49260109c926010a4526010bd90601, 0xbd926010bcd26010acd26010bc92601, 0xbce46010ace26010a4a260109ca2601, 0xaa507010a25070109a5070109250701, 0xac507010a4507010ba507010b250701, 0xbc907010a49070109c907010b450701, 0xa4527010bd907010bcd07010acd0701, 0xacd27010bc927010a4927010ac52701, 0xa4a270109ca27010bd927010bcd2701, 0x9c928010ac528010bce47010ace2701, 0xbcd28010acd28010bc928010a492801, 0xace28010a4a280109ca28010bd92801, 0xace29010a4a290109ca29010bce4801, 0x6ac8311062c8311062883110bce4901, 0x6aca311062ca31106a8a3110628a311, 0x73543110a3143110734a3110730a311, 0xa3563110a3163110a4143110a354311, 0xa41a3110a39a3110a3d63110a396311, 0x72cc41106acc411062cc4110628c411, 0xab94411073544110b31441107b0c411, 0xb3564110ab164110ac144110b394411, 0xabd84110ab984110abd64110ab96411, 0xab945110ab545110ab145110ac1e411, 0xab965110b3565110ab565110ab16511, 0xabd85110ab985110b3d65110abd6511, 0xa314611073146110ac1e5110ab9a511, 0xa35461108354611073546110ab14611, 0x73166110ac146110a4146110ab94611, 0xa356611073566110ab166110a316611, 0xa3d66110ab966110a3966110ab56611, 0xbb144190b3144190a41e6110a41a611, 0xb3944190bb544190b35441908354419, 0x73564190bb164190bc144190b414419, 0xb3d64190b3964190bb564190b356419, 0xbb9a4190bbd84190bb984190b398419, 0x6a8e5190628e5190bc1e4190bc1a419, 0x72ce51906ace519062ce5190728e519, 0xbb165190bc145190bb145190734e519, 0xbb9a5190bbd85190bb985190bb56519, 0xa314719073147190bc1e5190bc1a519, 0xa3947190b3547190a35471908354719, 0x73567190b3167190a3167190b414719, 0xb3967190a3967190b3567190a356719, 0xa41a7190a39a7190a3987190a3d6719, 0x729062106a90621062906210a41e719, 0x72d062106ad0621062d062108290621, 0x735062107b106210731062107ad0621, 0x7314621083d062109b5062108350621, 0x73166210b4146210b3946210b354621, 0xb3d66210b3966210b35662107356621, 0xb31482109b14821073148210b398621, 0xb3948210b3548210835482107354821, 0xb356821073568210b31682107316821, 0xb41e8210b3d88210b3d68210b396821, 0xab1472906ad272906a9272906292729, 0xab567290ab167290ab947290ab54729, 0x73549290ab9a7290abd67290ab96729, 0xbb569290b3569290bb169290b316929, 0xbbd89290bb989290b3d69290b396929, 0x62928310bc1e9290bc1a9290bb9a929, 0x62d2831082928310729283106a92831, 0x731283107ad2831072d283106ad2831, 0x83d2831083528310735283107b12831, 0x73548310ab148310a31483107314831, 0xa3948310ab548310a35483108354831, 0x73168310ac148310a4148310ab94831, 0xa356831073568310ab168310a316831, 0xa3d68310ab968310a3968310ab56831, 0xa49a8310ac1a8310ab9a8310abd8831, 0x9314931073149310ac1e8310a41e831, 0x935493108354931073549310b314931, 0x94149310b394931093949310b354931, 0xb31693107b16931073169310b414931, 0xb3d69310b3969310b35693109356931, 0x6ad283906a92839062928390b398931, 0xab148390a3148390731283907ad2839, 0x7b16839073168390ac148390ab94839, 0xa356839073568390ab168390a316839, 0xabd88390ab968390a3968390ab56839, 0xa314939073149390ac1e8390ac1a839, 0xb3949390b3549390a3549390b314939, 0xb3569390b3169390a3169390a414939, 0xa3989390b3d69390b3969390a396939, 0x73169410b3949410a39a9390b398939, 0xb3d69410b3569410b31694107b16941, 0x4a102000421020003a1020b41e941, 0x6a102000621020005a10200052102, 0x639020005b9020005390200043902, 0x3a1820006e1020006c10200054102, 0x621820005a1820005218200042182, 0x4b182000431820003b1820006a182, 0x6b182000631820005b18200053182, 0x639820005b9820005398200043982, 0x5c9820006c182000541820004c182, 0x63a020005ba0200053a020006e182, 0x6e2020005ca020006c20200054202, 0x6c30200063b020005bb0200053b02, 0x5cb82000543820004c3820006e302, 0x5210a0004a10a0004210a0006cc02, 0x4a90a0006a10a0006210a0005a10a, 0x6a90a0006290a0005a90a0005290a, 0x5410a0006390a0005b90a0005390a, 0x6e10a0006c90a0005c90a0006c10a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6e18a0006c98a0005c98a0006c18a, 0x4c20a00063a0a0005ba0a00053a0a, 0x43a8a0006e20a0005ca0a0005420a, 0x63a8a0005ba8a00053a8a0004ba8a, 0x6ca8a0005ca8a0005428a0004c28a, 0x5cb8a0005438a0004c38a0006e28a, 0x6c212000542120004c2120006cc0a, 0x43a920006e2120006ca120005ca12, 0x6c292000542920004c29200063a92, 0x543920006e2920006ca920005ca92, 0x5421a0004c21a0006cc120005cb92, 0x6e21a0006ca1a0005ca1a0006c21a, 0x5cb1a0006c31a0005431a0004c31a, 0x5439a0004c39a0006e31a0006cb1a, 0x543a20004c3a20006cc1a0005cb9a, 0x53b2a0004bb2a0006cc220005cba2, 0x6c32a0005432a00063b2a0005bb2a, 0x4c3aa0006e32a0006cb2a0005cb2a, 0x4c3b20006cc2a0005cbaa000543aa, 0x40006cc320005cbb2000543b2, 0x3c00000034000000240000000c, 0x740000006c0000006400000054, 0x9c000000940000008c00000084, 0xc4000000bc000000b4000000a4, 0xec000000e4000000d4000000cc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x55400000334000001a400000194, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x9a40000099400000774000005e4, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x1084000010740000105c00001054, 0x10bc000010b4000010a40000108c, 0x10e4000010dc000010d4000010c4, 0x111c000011140000110c00001104, 0x11440000113c0000113400001124, 0x11740000116c0000116400001154, 0x1214000011940000118c00001184, 0x124c00001234000012240000121c, 0x127c000012740000126c00001264, 0x129c000012940000128c00001284, 0x12cc000012c4000012b4000012ac, 0x1324000012ec000012dc000012d4, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0x13840000137c000013740000136c]
private def c_0_0 : List Nat := [0x91114d1f58900121a4ca37479242c40004929364e58700085108c9eb0c00245a3c8b313d1ba62933614002759d537539cde4dc9c272d84001546a95520011fe3ca204eb1eac1800ac118ac10008cb17933d810015d240c81, 0xb112612da5794b62000273b0f1990dc6542f62628c754c56210a4538c08dec40004e761e3321b8ca85ec4d8a4c5624002704e31764123c91689e522594d739e29a4942919ac5000b1089d0a5898a69651f483b1200113a14, 0xab5572af5849d3372c2a2c4d32151da43abf16ac30004433aa6ea7049b37a33220b0a85108a25b0d6224c24b4af2b6c28004e49ce4123c91689e522648a76210946549b19a4c2204b71d6c40004e562252ce44b362000587, 0x8fd62234260943629184a2b1000136d89b140026c4724d48863a5890012ce50a6d94536516a6b947284004618a88c6c4000ae91fa3f000a7b514020040014fea0d42004008004618d120510d8144760ac1d51aa5556abd59, 0xb1d1febac620012d6bbd8e0015823f46c940846c6800ac11aec6254b180026a46b4a5630005604456223fa20b160023646a4a69526ad8800120510c618d161a9e802b076213044eb0c002a8c4e89c0029ed3fa8350ea2004, 0x90b261195960011462f234b2a0024a4a04676500058d44163908c9494164ac9800b1f64536a108a31791bd9200163ec826db220024249746f6400045f8a48e6c7800ae95d6c6800ac11fa3145c9349823458bb191b2c6a21, 0x4c08ea272690011863448144361a3159643d60d21a6043c00110c7fb1488239a43000886c0d3daa35491d555aaf566ad5849b93a6c2a694e490e6f45243c9be7321e00161a40a218c364e37c5ab288465ac9f9268b6caa6d, 0x89d616c3543a89516c24e9a7b54aaad57ab3572af4dc4e53aa6ed964db3612ba629c914d0cd818a28deae0009b299229a3cb1f57d0dd818b28decb000a7b4faa05860014f69f53e0011ee3a58a9b29ad324d89d098ac2800, 0x26068d8217360e520a3af9b30000315854f434acb2fc26068d7eaa108d65c000a50889e2cb0005c82942227eb0a0013caae08057c992e441683172b002675780058289d616c3543a89516c24dcab93793826f9cd57000582, 0x589578398a117965ecc2e414a8313f32d05a1095250c0014ae8650205b668a08885020b400517a2cbc985170b3400295d1702c0b58502d00165caf95e5c6bb14c2dfb3082c52842b329e13d0d2b300000c02f613664002fc, 0x5d93c4a0cf2650c2cf259a00082c52a0c55ac68ded980005d43baada180018450c1e446e95d974f4a34450bc55c57c992e45d482d062e55fac94951415e6bcc0027a51a1d2cb8000c566505ae42be57971a980874ac00308, 0x5781ec53b044fc1155093225cb994c0426160013d5985d4ab453877510af1810452f2a2c8e0f85a0b4d54ac628a79051aec6585041fb0b50d3ca76cee9e33c185800612a3016b1a50ca3cde9799db3b9822f26013bc974f0, 0x178a30dd15ea18c2d722efb3766584a7a3c834168598000bcc700174f2a32860731786eacc30bb368297dae36464b8a2ac51ee342ce29161600161a8b061670000411e62893d59b0006e80ba79b30ba946599613669859bd, 0xeeb31472c61a45213c3070c6116cd2fdb376740030b5aec2c002f302e381478cc4f22f1461ba37a5d55e07b17ea39631416516700315e29034977a7ab3366d052e300c00185a7e5de01803000a16a3d478005e63800ba79, 0xca928b53805a0fc9528e00c001798171c0a3c662795181ccdd0066176758159e254ca16314100c0000b8e051e3313ca8c0e62f18159c2556796359e000578a40d25de9eaccd9b414b8ecf00051e3313ca8c0e62f0981a3, 0x57ea2c3911e1e8aa6cf0005c8b957d8424fc2f43c0a75163e07a2a9b3a002cdae45f682acc00000c2241727f3c69e46a2c5264bcd7612e541666cd843a56bf985800294355692f3001661762e900c018002f302e381478cc, 0xbd176976376bd55d8bd4fc0c150040064bc2cc0005d8ba49530b000018f182e1129fd3c8d42be381629325e6bb0972a0606c2ecba7a60966184d9d1e4bfacf2d72ec6ed77b1d3cc5c16931223d670030000849f85e878, 0xa4748acba7a51abb45e59ba2f45c005170ec4b8d0aac5d8ba57ab022e84a984af63c850593517000bd180b04616578a2aea6124a8dd2ae265661568bd57f3b0392b02e145e8c526a3549e94520a374a68e52aa3b47e8f517, 0x4fca800059f5b168800062b376857215f2bca6171843b4200105a0a5c6bf8975a10001880c0065db66d84d9e14367d6c0e05186897a9473c8ba994b265e8504972ecb40000991495e167c0027f4f24c8a48f25e167800006, 0x145c3101800d6803a1a0518382d0b09b44a807927f2be525752e44180b5912e554850418b28540001465a2142a81765a31aa57d550bf1529f816863548a80002ec5d2a6018b2964c506d18002bc4b8a2ae4540c80210a5, 0x293694005a2b4968ed1800b46c216c149b46002d10e04f3696d195e28b4317a8333caa2d683231e968c0015f2934317a8333c8a2d683231e9694000732e29fd84149b48001465a11c1688002f05b0526d08002be57ad1da0, 0x419691465a11c1684002e56016a0998734ff6a00002d6016a14eb0b5d457ad400005ab958029d2556a0003215c851ed38001423c93cda3001682d15a3b496947027917969ad1000a18b5d7a9bd066af13f0bfb4c001842d8, 0x58961400585b2c34ac280054046c7080651e9e5460735db66ed1b09b4b45caf1471a4bb174b27586330a09a358d684002eaa18bd4f29e4652c99681411a0bb28b80000d45c0c062540b16d15a3b4f68505aa0000bb6d3da8, 0x5b0cb571b2c63057c682d31e36a1545a9586a2c190060016a4b987555b6a4002fe59668ed48000e6bfad22c32e6ab45f8755536a00003211a9e2d20005dac857215f1a4ab839ac40642353c5a2001694205a7b0aabaaf149, 0xb52000dd973612b08f25a800168821030032c1ad1000514a449701b5e3696d10005176154529125c06d78da5b42001458425a76140028bb38065832d3000102d1aa0000019500e12376840bd8561366d76da24168287bb08, 0x542c01620454f01dc51ab3b42002d0adc5d967d6e95f28eb6184af11c65e0ba2cab3e000ddb09b4a794deac46345d545d8506606c22a98b3e4cd50d9f000578682ddb436893c5a863d6a4de8a3610aec46da1000c798c1bd, 0x522a4832a91000c4193941b54001682d13c6794a0b27b42002cfac3b43688685a8612bc4bb59f001694a29bd584c78b9da8000b71762e9376c26d29bd2eab10f1b1064e506d1000586c3d6e95f2bc4c1732ec5e24c4179e3, 0x53033099ac651e00184af1b42b5caf95e5b0b70bc1741c6b2ad08003766f16e2d81a04b8992cab4200177b07b44342d43095e25dacf800b3e3488e2dd5d439584da537ac698f2de1f1684f25aa114af053a7e032a4549000, 0x51c472dd4fc06ecf80051e9e5460bc0e69e9495a505f682862dd5ea6f4f29e4066c796828b1c4a60002c56124c8bc2d85240014928f51e002cfda1b4a51cf29e45baba9622d06506f4ba8d0238c796f28b2820640da8f, 0xc565d3d28d17967d84a925e00bad09bc376b616e15f25d6614c00051ea60315974f4a345e59f612a496202eb426f0ddad85b857c9759851e00187add3cc0c8af1305a4a2d760d3b42002d288ab3ec3d7a81b2601e13f59f, 0x5bc2f13d2bc05e2fed027e5d40ced5033000b74af9474fec3c5e02f4f566000309524bc16e2d84fe6f044b0f3ccb49880e85b8001782c52bebcd6eade5d85d8dd92e6376a58197060965c0e28b23cb49659e61e8bbd6e000, 0x63cc6cf19e561c0581f862062a900b000b2ea357a97607e00285d1602c37cb828e02c00016cec4ec0cc00502a174e0168f107e2813d82d0000196ad9b540a3c8da985b9696cc1bc37ab7819a7fb3c5246aaf05984cc03000, 0x5773b06fad23ccb0d778d108428d3f2760005d80e03f5ea188d028c038000bb03f586bbd7a81c23c3443a27e55429c0e0005e0c20bc1490000b40b0d55e0c20bc28d0c40bd52031034c380b0003c6795878d50006f0ddb08, 0x58ab64bc27605c2254ea7f50a519798d19d8c1d6f2e858637cb81a151cc10228744f0aa853a8f000c3cf32d26203a13b000066b616c81658a524dd97663cc6ed48df5a4528f32e80380b844a764f20700002d05c22552285, 0x51ea301730f3ccb49880df02c0016c81658a5256c01c5baa60a330f05c2253c81c0000b56c81658a5258e2dd51eb60a32f31a2c3d83ade5d0b0c170893446855229d50abf8b84ec084c106fa780e829d552980000b56eb1c, 0x5865dd472c603a0d53c2795181dc0e00005a79578976517670192a45b80016eb0f28ca600002e1129e5478005b26f18e2dd1aabc4bc28c0c40b94030f0e8799882f603c5c14d302262070000335b2059629490385e0de31c, 0x58034ec5db66d502d9293408001720e8abe7600002c01acdaa05b2c20dd01c0000196ad9b540b640b11b038c20a49bc5e2a601788a5000580030f3c8b41870e3530000198165b20716c28f530394ddb1e636c386fadc, 0x5fa4aacc00023638557ad917966d3c81705c18957308416b90b02e553411a9c000038058035025db42d57ad91794588dac44f25c43130855c82d721605caa68235020000b576d9758a18952043062c828b000030386cbd0b, 0x55e9e45e59f000c1ed0da1001684b907455f684002e45f8688d0af7606c10a230bb4200162a8d05f6800002d02c01a9c2d9b326eacba7a51aa59842a0b30688d08785eec0d822ad262c2d74144418c1ecf8005f8c09062e8, 0x5aa915200005a0580301ca054e2cfda09d96840c1492eca597e5984160700000602d40a9c5a09d967c0e2af1796840b8e04f3684002d9610ab905ae45f8580d0ae06085ded080002c01a9c59fb37682d0a0b6105240b8e0, 0x55a29ac280028c34583ac3418828d11a15fd6140001c02c0180c0e137542d3d28d5da2f04502e51eab9522f35caa6a8158528c3456187860e9e022d02000ab6ce8bd2e8aeec280055c6ecbb2bb5f82f6c28454fc34681000, 0x1e2000a3160642a687b8a60ca9e28b00005aa794f00005aa594b000a2d6818c00000d409578bc5b20700b2ed3c60b947d38b40a913f8e05e6b8172d8563051868ac33425dd822f3000b910620a14cc613f019630002c2ae4, 0x7e0013f07817abd545abb3ca6ed692d71f14580014a1984a9635020000cc660cc000c09809a16020000e01600d40957ad9178bcc3a3182374e13c8170c4ab94b29ea2cb91050a665aca93f0f108aa694712a5e6000198f1, 0xa4d4729551da3f4798a80005b47a8f0000674a69300006746e8d8000674829000005b49a8c00005b4628b0000673ba770000673b67680005aa15428004f42f16c28d0ca0d594d162880fd7ab073446843c2fe4f03d068aca, 0x540b640c0e137542d3d29651ab605e301a04a69744fe05ca158ad006085d03b2bb00c00039170561400001ba5b038546b01a04bb13d0bca034027f4fa9f00fd42ced9dd3c278b159e53d679cfe00145a8c315a354a29051b, 0xa6f46a93cf5a374829ad1c9fd4768fd1e9ea00016d339fc00019d369ea002794f39eb3cc0001c5d2ba9501601a2b209792d53ac12802f30000b54ea9d0000ce872a00000b68681c0014869101600148c0301603948979d9b, 0xa1d3c679d1a00141d86506a0b43681d04a1c00016d04a0800016d03a060028c516a3549e8dd20a3947e8ed1ea1a00019d05a0a00019d06a0c00016a8650c0016ad2b030abe8580055c9e542ced9dcbce77cf09e33ce8b518, 0x6101028dd1a9daa185e2ae57e2f6772842be58032a9a9ea00016a845080017227e0893b8004ed9dd3b4002e95d4a58af51b00001960d2302d3de7a8bc112c2050d0b500a1a76ceea34a557515f9ea00016a9552a00277cf0, 0x2f05e0000069ef48c0b51ca1628685800a36a1a76cef9e13c679d0d9ed3d28e0009ea01960d2302d3dc5e08a5e605d6a8a2080c2578949a340013ca7f50abce76cef9e13c679d0d9ed3d17980000cb06918169ef3d43102e, 0x9ea00279cf69e93d00052302c01a7bac19ea0b844af35e60027a80658348c0b4f7a354703102f548bcc31d0b5e05e28e8410869f96aae32bc6e957cf50002fc312a45820bc3bac82f010421afc65a3dc7c2aaa3a00184af1, 0x9daa567ad1400051868acea26000468bf59c4748f2aaa24001522794fea1676cf5038baa8daa01a218e7b28ba1e4bd4ed11a25452885100000ce89d100000b68850f0000ce87cf60013be784f19e741e835059e943681d04, 0x2e0a696f15e02ec20204ee9dc00179d2302c01a7bd15a2818817597a374727a8bc0e93b54f50357f4105ed0550941819065a0eb3993aa1a1047095170a12b516d50a1e3450004f75494405e07311347146063a249f942513, 0x9eab5400523a2a01a7b8165e7452772a4a202f039d1c588bc0318a1a16b540c2af5c62947b27800c001725a72bcc25718435c60028a2f3a46058034f70c546e8e4f51781d276a9ea06afe820bda0aa1283065a0ea849530b, 0xa3b3b8000bf178a900301a63cc6c6faaa19c39d46073a3abcc000bc54801831a844f09fa76cf5038a555015d2c03467b2af56aa32878180344ac9787b63cc086fd11592281742fdb36b8c000331be37c0028050c57676a95, 0xeea314e97058d42d780f9b32c2418b265ee5043aab456e0005e089a2542c000bf178018208a19dc062ccabc56ec246faaa19cb516091c0e6b39781e59dc0000315d142b60208bf178bcd5e2b761237cde8d5554bc067073, 0xa0741282d069dcadd8288905f45039877604bf052d075b0bce8eabc19c37d552b70002fd4629d5e141c52b16a20aa86f8cc5614500011d1f2a2d84af12ed440000062baa545faa40c62f00c2bc56e37d550ce5a83408e28b, 0x51846e858e75e0c44508a5062c5a882a90002f05f8df55418c39877604a2cb811d238b1954af35a1450458a55deaa4000635164708ead06100c4459785de3de8a0001127997aaf30000185e2d55c62fd520632baa567aced, 0x56eaa96a8cc23c2255aab04f1405828df1d028677315552001550cc56037c7450e5aa002cb8631782fd422789da1c88f4f058cb32788882593b2792af6360695b800178a90032d50c6b8c5fab755e0600d31e63637d552a9, 0x624b0a3af7600b5c048090002845e27a0c6a113c11e5542a55b8725faadc000bc4f418c44d0b5829e15b91e5553b8005251c02856c2e3000a01578185aa0005e2a400caa67bcf89f53f039cfd518a767f91b19b65d4a863, 0x9fe0027e92c260bf56b9779fa00178b002865dd90ad728f3f400503a093b8003005fa4b15b80053aa30032a902d492908bc5489e83181855e5754aae39dcbc050ab717e295552bc23c3e86f8e8516cb58e843b32c2560b21, 0x65aadc952da2e141e835059dc1c8040a50849e0040001f24748d95d9fe9ed6a008010000680085786e871adf0100027ea8bb38bbc0e834650b5d91325010020000cc1f4ad540ab01be3a1864fd516bbc0e8345aec8992808, 0x63ec7c00006178aa690ad52baa555228c53a0248d91d01022685ace4f0798183290120008e91b2ba2f1780a11f20207d20c1529ed6a0d056ec24a1acf6427901a1475eea2d3c2d70ea5cd560080006e871adf56e0007c91d, 0x63e0027b873178b203b9a23469e17cac90c6331432a19da0d2784f19e73d28c088a4eac07881d5faab5838a12bc109734f4000470692d4198c7c5fab01ccb5c528f76105e18f8004fcab4318e51cca19582da626220548a0, 0x582bb571841142c256c0319fe1dcd11a32eb4313c30059851c7c307012001948735da2845e28b5e6bd591ad028e3d2d34ff001682cc9a208210d7e2fb4164b9734f40001ccae8bc19cb044494363eb227a0773449e14f063, 0x258abd8f8005903448f0f65a8b256baef0e4390712aa576c445e8304fcb8c000cd256b04a15a0602689640d123cb51649330e540158179610c747b0e25aeaa4002a400c2f154d2102d4916a95d52a02439b1f4f418c0c4f4, 0x63e1d03182fa42abe7a81a2ec0714a31b63d3d8b00d11be5c287ab54f0b4a8888f140c1d7fae841423c000060129e53fa855525097829d19b3de76aa45c765d8f863a42a2e7a8d15293fc0002d528a50005970300bd62874, 0x1804a794fea1554a9d2baa90a15a05e13fcd0af711ec1039131560ad58f9770f03455688f000ac15a9770f09e0183074168317431f0004a898a9652818c98800b413fcd08060129e53fa85552a7466cf79da57552597, 0x8210c7cb2d654bc0789e659eaa40011d0c69e00d0e7030c395d88b55200004a7900c9fc66cf750b3b4aeaa411eb06cb86355348582cf5082a516cae22c03440d2e859c9e1870a028822d5a08f00165e760185b21058c2a9, 0x5fa3c5870005b2bc473cec63a38cba2c761c00004a7911e4740327f19b3dd42ced2baa9160ace256a7554a8052c1d2784f19e746293b0e5b2bc4739e463ab3471aa9000475670a21f2bc0f32cf6443c58700023ab3954ad9, 0x3439e909492ecc455dcf5116a5183960418ba00480023a18d458cd08210c7cb2d654bc07892b346b25648000129fc032a92849e44791d19b3dd42ced2baa014b08a9df3d6785219e33ce8c52761c2887caf0256b20d1ac9, 0x2ba50d84af11ce4b0a4aae591658981765aeaa4000090c4a014b08a5e21d1643013421e1822782541954d2a9000024310062862294008f000019520094f29fd4295d19b3b67b88f23aaa4a130e0c60bd45a78592b66ccaf1, 0x4153e13c2c3646bee7a8300ed3b541a830000b541a8300023c0482e0c401984af129210154ac42f0680d12fc08883145afd238b2467296b30aa40030158eb50ba31d2e0b68950d3528b240011b552aa40000905c0188eaa9, 0x5503d59684661005cbab16506000d18652383dd5432b17a2913f32d25e11878ae65964b58c0000cab114591c1eeb41542ef5f82f45212b4fccb4a20465ccc380029e52ca854d12a5920008dac434068a7e2fc9f42987ba0b, 0x9d93d6908176113fc204ff000aa40482e0c4c21570f9416b1039afc346a857e8469fe00175a942bd3b0002865082f18c00057ea105ea84000aa40482e0c40188d8ceb36b1140296a4a2f292016506b2432b0e6309e05e8a6, 0x122f0512ae02e06d8b0a641682956ae62bd3fc002a901218a7fa80508289420005073dd5480905c1880328052cb245e2849db3d6908176103e5872c434740542000610ab82312b5fb404000090c4c6276a839ee0b80315d, 0x2987ba78a02001422835520241706200c1954ccff0e8a594d30125433147299000a01432882ba4b18087251cc10d092e590bac8e91c1ee331682ef5320c14c8005520243129e50819550ac99fea19440725080000315d, 0x23838d442bc51611a7ea84000b39908d214a9f94c8001f282d6232111b6913f0d25080000486200c0b954a839eea114cb189db40d4015d2593b27ad2102ec20200f9416b117e1a2506000515010e8bf0d10785889e08ed03, 0x5520002332206ab108e8f94f0bc4472a9000a105e0090c4c62768062ba33a762ae9ee05e7ad21532000048626313b541806500574674ec9eeb0677cf59e04b290cf102f3cd572d863a1cc202845e2a64a39e44fcb345f8a5, 0x59ea6977b0706a5d8de1bb652bc55d88c59e000f3146652b5d6e0e559e001842f002e6f073978530a60002841780243131850601982aed642cac0b87455ca78ae92b52cb2554af03ca79a812f964540078b1559e05a92d24, 0x1bea6000299508aa680ad90121894b3189daa0c0301737948582cf50813de7c2989f43567e2f10e8b3c00284552288048401781898c4ed5060194b2d99dea6167aae02e6f2908d59eabc67bcf80e93ea7e2a9000b654b502, 0x17ac3d5694753200140296592a683a0cc602a3895298000a0c048626313b5420bc532a5954cef9e140678ad959eab94c0e19ef3ce8c31da4e38d6a0cc1e2ba1420005b33b4312969df48582840530c568129aa000d563310, 0x3605d76b0f0800c97817811c51d56a990013de7c4fa5080000486200ca0d42065530574672c1258a7950a990e4a213da819fe33178aeb1a051566a83000018048625081954c28319cb049615d50c2f27faae57ebc40b81b, 0xa494840ba7a19b494200a2610b6547d0206aba19483f1e22815a2d21180580000601218941d979f8a113d0bc55c05e9088f6313b67aa969d823c0000902e18941a8db2e9e83281b5313fd4c82e11ec24a4840088c5847800, 0xb2ea367e30150823caea965301958c4ed9eb4840b8165820b98404008ccb57e872254ac17420b148bf15a1a10f0688bbaf74fcc1ca20060000243100611e5754c065630a0ecbcfc508a5946b019db3c278cf3a3149e7a816, 0x282b194c8009fd4aa93534a514627928f000018048160c6a19428bc5080004780601205831a982baa5c6612a51ca0c0000601205831cef07ea7a7687450c23c0002d5360fc0002d5460580002d5440240000601218941a7a, 0xcaa100486358cbc8228f1536cae9d4f31bf3dd512804f4574af8f35d8b796b8e1032c2589145544001632845e43c54dd3a1be018048160c62f13c91b19b65d46ade5ecc107008a0ecc4d5d97454400016d395360006612a, 0xca2f13c8090c646ecba8d55222976b29145678182e860e115548005a43c572b25144aa40000602c074328090c6a013d15d2be3516baad4f2a30210450ee29439979264b9592289b4b67003af15460001980700e00003016, 0x5441ca802b0a3007693aa31789e5548cd51365c9587423aad0a108a5e0bc47c8740000180b0651789e4048635d8aa544d970e84755a08a5e23e4512e508a3c56bb075a8510a30f5646aa400016012ca56703056800003016, 0x5093b6784f151ea643a034110ac00eb070841159688a5009e8ae95f1a8b7556a7951829439877658a2579ac300e386cd30800e00173b2d00c0240b0631782893cae81a965d46a892644bad1afe114000030160caa1004863, 0x580484208acb45100002cb395a0341140000300902c18c32a7f1789e94011b19ca317615e0e828479ad81141d000006012058318bc4f4a006815e0e65e28b945112b40450005cab902287400023c0300902c18d41865, 0x12110212e6112000048160c6a41498ce0e8000048160c6a854f92c0e60000388f00c0240b0630caa113fced1793c14027a9e21d144cf70e73cd4651823b49c450895e02845128303ab5d8e15e010bb004000560b6850283, 0x4f80200000602c23c038cc254a65470655093b547cf09e201c0000711e018048160c60214c2975021cc392869dca105e50557eaba830bda0f420b85095b41d00daad1e257a85089114c1c0380002c0241903065022800016, 0xe0715000601205831a96a365754a8650e837c39aeb2bd3da87808a221c878a88178ab80daad5ae2998d1ba11250c4730f0e60000300902c18c03a96a365757595e52a2f15701b5ae108222ad14cbc4bc12e5fc2240002d, 0x5aa703a00000caf80483f50a2fc044eea0b41803a9d51941c322a755446c3980000caf80483f50a2fc040cc1beac0320000c41900b03f000a18038090000195eabe17a01c0000601205831807a36a583983f53c4b003000, 0x11401d57abe0120fd428bf010ad4662aa54818d5391b5181dd458e5112b555e8a51eeb628a1781aa2280000600eabd5f00907ea145f80856a331552a40c6a9c8da8c0eea2c7287457a582812d7a282944500005aa0844800, 0xc6a155f0730ee1d28386417e229538075543395912a58ca6555a8b57a224528f7a29664f3327114000032be0120fd428bf54818c03889010abd6aab5574ad8662a755446d460775161d07297058c2296bb0729022800006, 0x6346ec191435e24b0bb2fc036000aead8088bb59092c064bc588945064000044ed0c8000030080133b95eabe00e0fe82aa450b418318bf0e61dd45874a0e1915511d2382297788d116b400400000c02277505a0c0241faa4, 0x5e549c5000700006cae8079da0c8963010e4a398212e0ecbad564f02e93c5478885e4bd850143536c4e9d0df00e0014f2a10e40c8000062bab0143a884f6a045e8cc0393b14aaeb5405786faad036ab96c0a8080111708f1, 0xe5767687251ca7c312a44fea54318bf9e09e13f4f123c34947a8c110bc97b0a015250d962920861100000650e9ed40862198a540d80000c5740d8074f4a18674ed0644b27e3019f61ca7cb0425cbae784f151f3cc44518, 0x4fc2fd42a791a96816283164cca4440620000195927b036580662ea088000ae807036110310070001881f8620000195227f0c62fc0b27857c9f8695a058a0c5933291101880000600e5742208957c1885fa7f08800096301, 0x4fa0fd5206308818839a7f52a2fd58a782bc4c1760741a64a94704400001803a7d0881881faa40c6aac0c15f264ba93f29d5182fd42ced0e53c1474f1198a3d7608825cbc97c0a01f40c5963090861cc0003f54818c3115f, 0x86ca81900000e9ed408cc52c0fc0daa42c018d4a01b00001803844a3602676cef9e13c547a995640c83100700001803844a3602676cef9e13c547aab0e4a38660885d8bc8970a0608be14d97228b4e9898df0c400003007, 0x6c038070000180380957c0fc5fa8500e002768070893bc394f051d3c46628f5342201faf254828031a9b02d4e86fae00340618f007000a581faa452a18c0b2942c00c8502e808210d96844000a581faa40c605971041, 0x1bea555d15d5aa228000070c4331752945b6338328df55ea01523190342240000623847553862532ba94a0ce522a0031873000019592b519c188000075d4a5032aa452a18caea80036000320079de1d1812ea0ca4ad4a809, 0x564a3d4c8890001900400617e2f80d8099e13c547a990c49dd582a71bf43690ab256a575602d714a28d6c0732e2b203980000cb5c7b8731f02253b88a532ac1592b51be5758e2d82f05c4a1ac10e6000038065d4a516d865, 0x1be6828c31c5e349cb88f15b0b9c7c8f55a002400064010a2c3a0d256aa00b003f52b3c14ccf151e1cc0006401001c5f0bf01206e784f151ea65580731120754580900001c3200601039557abc03a3994a07454f3c0674f1, 0x5645755806503aa316b8e814ab604500000c01c048be17e1cc32aa451818c8e91b500b0d5383428e235780fa1f2c94398000c801c0300817c2fc048730caa9031a802bc57c692eb5876727794711aca14cab00c407553ac8, 0x1ca22d89ad065278c4480000c01d582b203c575570730001900300817e2f8048730373be784f151ea65582b256a188aea7754e37e86d21114a2c8e889518b5c0b8a55b002400006010190038be17e06e77cf09e2a3d4cab5, 0x1a44748e2805502f4450000c80180400701222432aa44fe9e4318d423aa014b2c3b382f6778345801c9790455ae0740cb1211200032008012a51458749e04748e4f14f2aa14783f17aa65400730e4221632f214eb5d778e6, 0x65ab9d83a092885199188a0000188e91b54c224000060122244527f11e57cb02c056a2f4048000c801c04089012a913fa792be3448d844516b0d644ef0c60d0a3072500b197908e1f4be5781a011e000038890120fc32a8b, 0x9e2a3d4c88a5a8a00a32c45a0c20f21442f0bb079b0e142000030e51c2ae44780000e0184491c5509e432a7e1a4058452da5c01187c0e560eae40baae6105184500000e0201f8d25001940f0df1ccaba8c5271e2ba052501, 0x100780baba62e280530005b0c20a30a2000190040070122253c83f0caa2c3a27e1a4471402965513c278a8f5322296a08f5b2b80520f3a0207996aef08c285570a1000190040070122253c8655164701fa7e1a4a583a4f0, 0x19cab58595e14c000030f31420244488f1eebbd95afc14cabc690ce5622f000007010018540a60ca0d15228c06018c3d2d05a2a78f28f15f2cb4390a4580298000060100593f0a214ca30b8ab937aae98b8a014c00003806, 0x5a079578b090f4385402ab19c23c0000611eb64690ce56223c000095169f8478d25b22f0000071e62f1458655482982104565a29800007178b0d458340caa90182d10c602444a8c1e628595afc1e2298d030a5e4a014f01d, 0x5f8cb5699a01e22815caad53cb18b88a2150a00310ce25546c310001aab646a80000c33955ab11c251d848d5000018038e11c6ae58f01d178000038655481142132414c00003806142024448a61781955228c0c623d61d9c, 0x57235400008150291960f165a1054b0cc506b9c732ad288b41921e617800003007012189530d25629f95686506807472aa46260c0a1b2911e0000380800c2840488911e47145ac30ca0d15228c0c7670530bc1aa3cc7ab2b, 0x5b02a43100000e0180486254c354508d211e9f956aef03a39422b1a012000030d50c40255311c5a82856c8e5572ab4dd0d35d03c47c3145de37c512b0152284000060c40255311c5a8a953b8a11123dd7788f178abd6a8e5, 0x23a02472aaf5b223c50aca25e5d5572d815023c0017325aab16b0a414200003ad955e9f83281d5489e5462e00c62a2861a252cc216c29ea0423c0000600e4708e8091a4ac53f2ad19c5743281d5a8a553fa8c1994316d2b0, 0xc4b647bb0755eae48e11d1443554606502e058508000c8018040093464bcb8aeb5cd3be780a49e2b0152a8f1e622195afd58c3c46a80000c1896caaf11eab55c91c23a025651a325eb2d820d32e22296c0a81420003111c, 0x11eae5568a11c26e96a0d31142f1740f11f0c51838df144ac0548620000188e08f57228470ad455a34c450624eeb555291d1ee2f1838bc00001c3111c23aabd6c8a11508253caa808c291968a10000180388f55a0245092d]
private def c_0_1 : List Nat := [0x190040070124748e0621149e55403f0ca2f43aa80594b08691a334422d4a2cb53d3c0664f10e623d478881eebc97cb0708c5d6d286200001cd11a3600bc47c04660f694ba88f0000185f877580b283a88a0000188e062, 0x500b541faab4fe4ac5080000e0246a2ae4fe3a0739750caaf183cec14e3316d0a100001c032795500fc328bd0eaa000b2ca58468cd108b60823cba81e02ec1d5d0a7146bfc4780000e9e43281655c4aeaf5a5610be41a88f, 0x60e2f0662b05645dc9630011400003cec52a1945e0001d039d5e0a10000183100911e46d3baa55a82f43aac2514b1c45ace1422a46a2ae4fe39c0b82e556bc0a18f961223c0028055eb540d31b63c37c5480000c46d3b8a1, 0xa1b49e908f156eb9c7ab09286b384688b5ee23c0006400c01c040d01793be784f151ea65760ce4eeab93f87302e0784431063c50c71b130e60000300911e2fc5f08a58046c3aa775a8b09452c71162a46a0a15b03e87c8a5, 0x9df3c1604f10e4a3d630881420000300917e2f83baa750046c1fa8c11e0003200800c228680bc9df3c278a8f532bb06707317e23d53873000190030081143405e4ef9e13c547a995d83393b8620122fc3bac05601d46fd18, 0x1c66f15d81b000a001faa415218c0b0a10002fc5f2b52c03300d81b0001cc508d217e2f95aa801980fd4a87300001c030a10e62295727f07e1940f28052c0585e8cc02eb815c0e31a4000320060101cc47a7f07ea014b0bd, 0x5d2bb277cf05333c54788e0000180481b11e239602a717a46d4027907e06c000640101103ccef9e0b1a7888851e238000060c80203988a01206c508bd0f0b00220799df3c0664f151e221792f91e229c4729b60f4e86fae0, 0x68bc9630f10120000386508aa919684211e000030070c406d3c065548ae40e81963c2280000700c0240d8890c49e032a8c3469e5532ab11cac47095e25e4b557ad96082a0b8ad80e600045073036340ae88e03600004064, 0x4f429c00073060a904500000e1144480000e1943980007ea903181608210d96b2a1e21880000951a06c000060c8020038090c406c44a7854c1955228c0c668cd129e0e63394b4f09e2a3d4c88a1c2b65700f303a23d95b07, 0x260349700d31c20005381b0f01e00030a0e6224452a460e06431b1e14e06c3c1a12ec68989b03518230690fa23cbc06a0901c0aec6a80000ca986a000152b18460ce1a034800006580340000080e4338000095a42a400009, 0x361e0d09a24f09f879b031a44787c28c60e1180b8a21aa0000384608c000032b91e600071b130340618f0e70000fc0d2a4034000708e3626394bb0e1000025628e50000fc18aa41c60006a8a70361e0d09763449e13f303, 0x1f0bbc4501605c0613ca8c14e1e817000652c48f19bb6263e40007402c3d5852a41ee79018aef14e3e0462c61a03387b8001ca2a58991e0309e5460a70f43dc0028bb381cd520f5000224452ef1c2001850d502c384738a7, 0x5c000032ba1140006aaef3c8c4d850f7374118a48a205cb5c170001f2c2817089114bbc170001f23d4173106140583a0f707e1180b8a71a43e1779e4144c4d3f1bb11a22d5d82e0003e5851e31ca2a5899bb2ecc787a91e, 0x5f0ac0670a2000a59702991440003a1a1344c0c4680005cc499483f034a918986305e058458006143547081605c39c1700003629c6a8f56141d06911e1f0bbcf231305c2298f0ce3765d16b8f3608510458be340acd62146, 0x5c000040a01ce0001708d14cc4839aa4032b5c4581b5f035581b01340384000ce5604a8b02961783540008b03629c1731211a288ba2f819c341580bd2549f94b0bc2be2340002e652c4cf1b2811606c5114311d46c97299, 0xcac87b8000114a07a80001149c738000114647080005c37cb82c619c000170ce5e4b18738df536288530000114e85100003622d80a96a364b0468000c93bc458006140b98908b14e06c468a61c21d8d09741a028873afa, 0xa54a647b81b14e3403b1a023a3c4962e8148cb57f20923a0000d8a711a2986807617a2a46911c5ee474000903c6ca5930f906a9fd3c94a1eeac06691ba264700027e55a0748d80000e0740e80000e0d41a8000102207c800, 0xa54a647b82e17a46c950a425abb973b2d2f268ca22095b0bd5841422540005232d5fc8249680023a234530cea2c3868c0e71eb49a952991ee0b8538d017a46c0dae864a4c0a39435ea4a80008d14c33a8b0e1a3039c7ad26, 0x5cc830ba0000360fd5206302c5185204164052800009b4051800009598514003281c4c19888f437a3918f3125883e4b8975560c0977a992900d14a12d00001c1a03400006c5388d14c3403b11d60833a8b0e1a3039c7ad26, 0x4febbc481a12940007131112078d9483519eb7d3c8d12f0000a501b07ea903181628c2f53c0e51e60616c95f28e5793fb072e83d0bc1a11205d0002d01ecc20d080011824166ad01c05e0000080c8bae77cf09e2a3d4cae7, 0x2f4722780e60755206303206d88b120ec0d17bac32ea0640032817a4b5612d00ec3908f01b29468588ad107e5cc7caa45deac0319484fc390000bd23606c7294507ea9031a782945d0de9772f01d0b831d376b64af947, 0x5e38d948ce0000b85381b11a298680bd0ec33a8b5181c239c7ad26a54a647b91d6084a8788a91a4471948192863cc720a6000bb97b8a42f268d6cb086221180d2a4036a58b907a117661572791c83c872000012021718e4, 0xc93c06900019c514670000360fc312a460018c788a619c000170a6536338510f91beac0a0a940642f0b00a60000229e0ce0000b69d8a60000b85303f54818c0b0ce15237e8c0e71e2c942084365a0b8000a607ea9031816, 0x120180386554818d46a7a52cb64392c00ec2917703060e11505aff5fc68c3d59c4fe9e468888000190040079df3c278a8f1101c9632f21be3c422b140e40001728c5880d496800012aa8950000114008e800010a3c72000, 0xb8d00d00ecc0c5e92d4f0350398cd52a34a788e4282ac08d81d0603ccb90300001900300800e195520882be5794acef9e01ca78ac051ea641830708a1097383000001c0486554818d3d28d0ec0c0a3aee61229018000, 0x5b01c87b0880003404411e11e4a8798bd1100008f0f608ab607008f0001c8442ae5b02953c0d411e3c8440001d01143c8e01e6220000791a04a85e8790000b945ac30681c8001a025a380b92ae5b0b645406500001953845, 0x2e0000d02d65fc388540f35b25c8a40004feab80f14400001c0f01e000ba1738a41ec0006801d37a5dd572d80e81c8b80e663a4a8dd8a8612230480190320008f11b19eb2d61088288344678005dec1cbb8d1000220de977, 0x60000d012d2583403b0bd6060c08f04519a194450f319e06444acb060000170d017abac694f11c8505580f62883893c03403a22583889000680968d017a1d8a40a45b25c8b80f35be3887100000c024de9ba1d0ae5550be, 0x343880008e5d43dcaf16014433c0029552c0fc510000883e4458d21c93c42200001011022000536288328890640c8000bc2ba57d750890000b8458d29e23907c9411eeac06811d1be4a8a28300ecc10328002580c05092a, 0xa303847a88b199499742e7a545787c8f62363407bd212ba06020a7f612bb83a8be25ca2c52b0023d695461791c4000030095809f96b87517ca2d550e617c000208181c6c24208000114347b00007ea90318a61e21898cb1a, 0x88ab8af8bf0006f40e91b4f03989504412257d571480000d5521e617a470728765dcb085212e612bbcbb11c0003d0518424f04b80003f54818c0b02fb32c240d31e63637c1780005c0fd5206314c3c43101665a3886fd16, 0x17e00016d2c14a0001aaa43cc0748e0a72902954a08b1a53c4720f92824a87bab51cc37d61d182ee1d473b045dc3c4960436001d4001483cc0d40e81637a2fc950a11cc57d61a7f5b04c03b8a528ca3190d121e4294000bf, 0x74de82d65278c548e61bea2d8e9772e6be01680037a1d4680f908824452cfe64caed570bf1ce470f19bb28457ca430d5d45c016d3105a00016d3205a00019d302e000019d2f290000045342380000452e1ce0000452d, 0x148294000085061dc000a70361e83a8003446801f86205ea9176af50c60585328b1e24793c87a1424c85e0cc5b437c7331c08206016b0928e1040002e1bf458708a6a303d69352a1f23408d8a35ae2f87302d516bdc3b82d, 0xf41c89691e152000180a72540fc310e205e28552041582bb4ae86325a3c85e0a65b03303b8e814a000d10410ea1c88f2790e6294660d35281040002e0821d4d107223c9e4398a61e20d4538771be079862ae1f24c8682e8, 0x6022a45e0be23c3346a0a90000b8680766084b42087a266bed3cab00e60d40f0166101005f0001a02f45e12d0821e87114452cac0660bc0000b88f0724f01cc1a2a4262ac0440d1178000680a517a5745e0cc56046ca2130, 0xa303d69352a1f2340788a15d01d83101b1420005e04515237c7881b1141880c31a11400003277178000170a908a0c0680a50ecc106692d3461e899a795600fc3983503ca580b3080816617d8a4080000180d014a1d9820bd, 0x1420004481c05c50445000112070720890002242201c9e22240001c0883484480003822c2200005c0c80e0895401114b0a219e0fc2008a548394668631c64b40b2942564bca3160604bd08e8a128a0700002e0ee37e8b0e1, 0x110cb131000110c592f000110c211c0000b8449c71ea0004482e39e3a00002e1127687380019c2f86fb041c20005f8d41be000678761a8000508d019e000510a114a2fc000a21420c05f0001142847b8a2000224170f9, 0xb054f6a8d8626550ca0d44285514a0800b093710cce69b69c138cde9632c11394200160899d81a7b54929d5593f55eacd5ab0937274a4e9bc9ca754dd44e9c6589410011ee3ca744e73a8998001ce3a07a91c25e4c600132, 0x2e60005088a7225c00001c088484908000881a0340000101a0340000881ac358000101ac3580003811092160001512a195f001608a4003aab566ac003001546a99480013a27527228a0023dc7a4e49d27494200038534d5c, 0x102000040811020000e0892746f0001762f0fc1f91a22ec000191f3344000190ee2f0000198ee1dc001da3b220e5d80003320e41c001600d65ce001350fa5c0ba8001121f43e8000101f43e8001120709a9350001a090970, 0x9d33191e1e400116e2d1762ec00238c6f4665d800269ab85063d94226651539ce94e45da6ecdc43650400582a8b5680195f2ec78ea09760014f69f9e3000384978e826239c991752ec6f0409738004d43e9702ec00044881, 0x28316cbb58d3ca982272094371d2c54d94d71cac82104d3639119410015de592690014f505a23ac7592b2d674675a248d6a436002b0561416002b045c412002c11e48f7546c315fa8b6126e4de4de9c2731e500051539a3e, 0x17a9dc000323f67ec000e503687871a700002850d8cf2545290f0001142855821b000284951e10000cc8c9190000c8780f00000cc780f0000224171e13a60002219e33c0004482e3a663c0004431e5d8004818d11850f471, 0x4f25101f8731aa9f86a800142288ae8400800005081d19e2890d8bc08a2a40d8e519c5181f8180c438871acd548b64970632ba344a214705a2f0000f60ca86e90b1c02c0740e8001121100e0651ec3d80001c0ca194000cf, 0x1e4bf022800178074702800001106aa7d00086ca227c0002297427b00086c8d91b0003d8678a44f400050a1b19e3d80d8e51c438c9514a1ec000508a219e86c220bc0602943b0405f62f5821441aa1e8792fe1ec0009687a, 0x643b4950000663b4768001c274ccf17631e3c08cbf33c29c0fda774f41008da7b4f89f49828008ab60798004362842284500034095045118240540450005283b07a5ee2a0000191a04a85e8f315011472b090f45c896888, 0xac8a1000481b1536541a435060023ec744c536135a830000b8f328200086c68a810002850d88840e0007097631e678e98f376a4a887bf33c29c0a52774f41008da7b4f89f49828008ab607980006481ca500006643c87800, 0xcc638c700033c46288000288220cf1420b90d8301522943b04017ac10a20d5150220f30d150e00032b1d50c0005e0f250a000170340680001909f13e0000409f13e000191f53ea000191ee3dc00104c4ea7a82eb2d63, 0x114e39468001780746da8b000070a9953000070a714e0002844538f514000190e91d2000198e91d2000198fb1f6000610c11811fc610000383006000006630060000178288608c1000285bd28900033c568ad000070638c7, 0x7a2a36b38a41aa6b62d4147baa38bdb427d90741014e0000740728e000110351ad0000203506a0002243f8d50000203f87f0003d8678a21421105e06503a0c0528766082f4200d51c0c7452287118c24d71ad98c290000a1, 0x4e48f205c5a22159cbd800178440880001c34f4f728489c7d44f8f0282824879e14ee9c02027d40ea041a27802c46d3e2805b0114980be50abb54327a50ea21848c720e4a8799769022b4d3a891843ec74a8a7a4538a9a8b, 0x9b2538000e128282487a700807853ba7d40ea054127c0f45d8c79103eb02d448008b71f51f4c6467181342649b27d400481486538a70001c25050498f2545d9f990f4e0100f0a774fa81d40a824f81e879a8350853a2dc7d, 0x11f62da899d6a0d1e2848b559d448008fb16e40a3e98c8f23e5675091d2c52649b2a24000443126240001c0884a4bd8000881c4388000101c4388001c2824951411e65d8c7c817e65ee75c7c29d1f544d675091d2c5264, 0x21e786271071e7204a70712f6624b7a4315aa289a0c023e7d5d50d529c00050b743ea0000e04423e47c0001c1124d09a0001c25050490f4e0100f0a774fa81d40a824f4a1d4430950063e3e96f51244145c354e47d67596f, 0x5147d49a11f35aea88f8001261f0333e90cc000220660cc000040660cc0006787c0f8000678f612624c001e189d205218ad5144d06011f3eaea8d69ce000070449402f6000449ce2de0004488710e0000408710e000a0a09, 0xae28d48f80047d319222338c09926bcb94d447c004814871d2c52838fb36675a64180000a0a091e713a4092a21e41ca70872de5ece747d0cd1d2c52839b33ad3206600038538287282824bb18f89d2043328a23e30033000, 0x510c24a72d808a4c13d92a3f65bcb7800142ddcb780003a6e8a7000144284548a90000c84c9340000204c8990000c8750ea0000cc750ea0000cc82104000301424818b71f54491f9d68f26345aad15aab6482adc98ab7c60, 0x3c29c13ba7a15a2e02028739c9f544280612a18db1a77387d40021b142064e700019e2e05c0009af3613597b0003869e9412ec63e408f5238ebc820fb1d4785383ed15a4d0b796f0002fd3d2772361013e0be1a8c1054a87, 0x8a684545000902884a097b4d536535c5e4ab2622fa2042916a4a2443eaa0c5481b07e150312a44f61742a9592a8d6d44800144550aa000144564ac8001445742a80007ea90318160a8156630540000c878a8300038535a21, 0x52c002424894baa4c0044f8ba8cd49000902846c74b5b1a8b62d485488a44004814425054548696a83d16c5a90b261192558dca400048144250628c5e51a95649cb548b6564349e45aa380028a4228864cc5e46ea3400486, 0x6268cbb92d53433503a9b60e51c188001142855aa9b00033cba29a00086cbb977000a640f03f61029c0d8464f44c13d81e00086c0f01e0000b81aa9900086c7b02d5300013e27919aa5c000bc14433466800ad35c2b5d6d, 0x3e24b4cf85b6b6d3c930eb83e64c90a02000229ef1930000c8758eb0000cc758eb000288931260003840b02b0b6169da37232616c000070b41680002e0560ac000070560ac000f63e27c4000f64045dc0001e5483940d8ce, 0x102c45880006425d4e00001025c4b8000102c05800017e9e943a886125394304017c37d821ce4ee69c56b9845000136a4490a8a24625d5062a47281b1c60fc2a062548a5c17a7b0c6154aa29806251c392ef5ea4788b177, 0x4fa1e9402075b0a0422a821d26660511a0000b8ee0e9000386464994429b6c7a204671b91ba934a6a4a9eceb9a0808f0a704ee9e85684050e291141ce4faa205829c162a010391a612dd5431a71d30e0588001784688d000, 0xae2a5a5a8b14c718c8d2831523940d8e307e150312a452e0bd3d8630aa5514c03128e1c977af523c458ee1773e2ed81599524c16dad82b00006c1fbb483e0ac90b4f3263ac158001ec33c971dc000385369e14e09dc2027c, 0x25443df69e14e01993ba7a08046d3da7c4fa4c1400455b02c4000323e01980002b8b647cf285b000384a0a092ec63e274811e61986053d50847d1096f918a254726d4bb3654829193363d1045a52491119c6e4aa8dd29a93, 0xac11f82d8b14431b12aa539aa30000560b111fd100b10015823f46bb189563646a44216c0005b1632314482b51c0ac0026d9b20ad049419029212ecdc4ce98c8f9459b73790d02b000384a0a092ec63e40a43a7a5bc7a91c, 0x384988e728263cbb16f1522fc202774f49f13e91b500b60229304f6654fdbf23e00001920132a0000d8e51c6878670e74c044c98c6831e43cbb3b42de000199132260006011f23e002b046c9a88cd294c69aa8d48f800, 0x4f6654ff3f223400070a5626239ca0c814aa3012798f2ed394f2a022de2a45f8404ee9e93e27d2361e9402075b0a0422a822610293da043f6fc9338009b9378a2a734040010d26e9cc7940002b28316c8f9f03ca7923e91f, 0x4425bcf2cc33c87f8005829c737ac1d45aa3618af9e500160910a1a9ce7950c5458ff546c315f2de0012b48144299e2f25d9ca7950111aac11a88d0001c24c47394131e5d8b78a917e1008d2774f49f13e91b500b6022930, 0x4e09dd3d0402369f13ea805b01149827b234190320000380c8170640c8000320089df3c278a8f32c76900bf00c8000191f62340007092f1d04c473913162ec884800066424588002832041591f442468ff1f00b62c415800, 0x56302352218fb1e23b47c4c47c000560ac447c0053daa358015a0d90f2691882b001582a8c618a88c4158002820ac02c4e4128c402800056192a89093e000c0280000a00ead003000522a8802aa8424000e11d04bc849e1, 0xae75beb9267000385339c73c29c13ba7a17c1008da7b4faa0103ad8260a157e1c7000384978e816271ce3800112110c21c70000b8c210438eeb8c20001c24707a86640299c0012f1d0469f62010000162a1414636091d481, 0x8b07c0000058a80aca0c8146247c010c08d558d10d648d9598f858d38f63933a8923e0000282b8a850518c811811a910c6cb048ea3ec789a88424ba6b4cd369314eb44f22d2525c9bea2400567ad08cd2956a9ab5b11ad6e, 0x8ad311112448ae50400005aa31fa3fc55442888f845748847c0048100a0aca0a2123f1fc0280023e0162a02b902885104568ae91c8f80028247c8480505600c79c7d3e099e6223c4893ae62a3e2820012324598a99c00551, 0x39c89931760a400002b8fca3e29cbb4431fe2b22048f15d478000571f933cc48ac91110c578f0889478005135463f1413e08862b11f44115d2380389c98111c8751c000a09f023f636a8c7e4d323d08a89000016a8a67, 0x8be9a147a8a90d63934a2b32c768000e12383d4739315227853ba7a2369c02027c39c9f43d28040eb61838455044c203a7b0cc234cb0001122344680005c810ed08d7dc2340019a32c2354e83f11a0007091c1ea41148291, 0x23e504f82208af1f910c56212a2908c8b434862724e749133e6929d4649b23345e47e93a6f9da00114a2fa3253a002a891f2827c1104578fc8862b1da46c8ca6745e4e699a75a8fb027680011f2827c11058daa31fa27466, 0x23e8822ba47b1b63a4a211540002a8c7e2827c110c5e8cb1588fa208ae91ec6a6347aa7a41d7844d2714f80051d5463f1413e08862b11f44115d23d8d9d676abbd7953d5ed1ec654695f64d9da0015ea6329e00076947551, 0x44115e3f2218ac424ed23b8cc8d9194658bca7d5028a42299a45a1a43138a70ce4490942691da0015463f1413e08848fa208af158ed23b8cc8da2f232540a26c6c4eaef2711819651e9b135ca6540002a8c7e2827c110c56, 0x4db2e264a31512002ba5763e00013d1e114e188ed00090f268a09480004248f85b28200002d8b23e00001a312120008f9413e076801cbd9788600180023e76aafa89213544a4555ab156401d5baba00c0028eaa247ca09f0, 0x4e0101439ce4faa214030950c6c8d4ba15460000e9a935200070a772369e9418a94f63942aa8839ca695100019e2bd5080019e2d05a00000b2114fa2e9412c528aa00011464221353e00002a2242f1b9470000073512bcc8, 0xe4bbd7a91e54c5c496bd933858db82a8000074b196300086c5e1712e2000031bd572380b8a8c2e2000678f6146a980021b02a0540000702a0540003f54818c0b0552b2d602e2a5000288a8150000385172774f42d150aa2, 0x44aa4e45ce247caa40026b4dcaa1332a999caa00026296d25522a25916aa4000054d89ba71a1f4e314a2fa464a322e694d645d27116aa33c2a6c538bf0aa5401f86205e3953e2a41c613c31a9854a569ac03128f3240a85a, 0x7352724e64dc9b135cd95503cd3023a9ac0ae43cba9b51f911cac4228ba552719868d633a664c53395400000a9b2724e64dcaa154ce343e9c62fc894a28ba6948bb1eaa0000054d69b13346599c889314779b52da4aa10, 0x50840073931226eb156800066400800001120b8e01c0000110bf97f00000e6a0f347535a632a945caae4e2acad55d23f569056a11302ab000a291ac679328455600045d27112c63ae883d4546046aaac0048b9328d554800, 0xa00d374e343eab65648b93363d36a5794f2e0e3aad00001401a6e9c69c50fcd445d27244d6a55a94518c5f98c9b522cbb55a00002a2e9389ba71a1f9a5359519e155aa2ac958f99295d5680000a386ba47ead20acbf9c0, 0x55695d3644f5155d15580000a9ba45c5f9308890fa1742a85232c8c8b314d20a669c6aac004e49cc9b944aaf9168ba4baa8556ab5572a800139a7228e4dd63e2945f48ca81542ab932ab5572af0008b913c9c9d689557000, 0x43e85632c8c47538a71a7355000002ce49cc9b954249556ab62fc9844487d0ba158cb2322ca4148138d208004af13eba21755b17a4ba1055a00001c6689f5d136a5b4ca0ae5c4658d68c50849a95471d568004dd22d17497, 0x9c939937249550ab6332af560aca4ba1045d1fa5882b4beaa000005562ac8004978bc84d588004da9b015c7e51488519c6056000232c5e4caabc002ab42f17a3fa6d056ab400005444aac00005007392732494dca764c222, 0x7b2670b1b7056800070a8156a001174974d727116cda5675fd51a9b14e5401faa554813d5a000b01369598009cd3915428e9a89052bcc88bb25536a6c4b75d2c6d78992a2abd0f348b2250846555e89a334e24a2ab400241, 0x33858db819c0009b94745248922d1749c45b25e2fc658dd5d2c6a0f5155e135a66af536633d7b56898271a714a3359519e153629c548552a00fc3102f1ca9f1520e309e18d4c03128e568392b55ead608f2a62e20542d12d, 0x740c2b6000014e01c00003840297f2fe0013748b45d27116c9751d17d452114d7365302ae9c719d38a519aca8cf0a9b14e2a42a95007e188178e54f8a907184f0c6a60189472b41c95aaf56b04795317102a16896bd9, 0x696d08c612f2cf318328001442843281d4363380d8e51c68783106302c0616c95d032388a202d28ec1c4412d2f2c740700f0320000380e021318070004365e55c8001ec10d5c0001780746c0d8000384b62b700086cb616c, 0x25c0944000025e092600000c758e200000d4e0da0010855b9267b3114b18d80ca220328001780746d08800000c3286500006c1faa457039471a1e5069ec318554f8a60a382f19c73983a0725a68d7aab950c77161019, 0x53629c548552a00fc3102f1ca9f1520e309e18c0b29856c0c4a387256abd48f11654c5dcb892d3181946d0e224c5114e06500006c728e307ea90672b843ca0d3d85539c18d3e29828ec1cee2c2262a726ca9c00033c3729c, 0x36a0005e1182300005e10a2140013728e8a491245a2e92f270ce5748fd1de2e97f3801953baa24e01013e1260f4a00a22d856aae9410e9576ff4328001c26655d8001c21155d0001c281ca20001c29f4930004d68b5221e1, 0x4f82f86fb041529e943a886125396c04503ca90e727d40ec1c1a01650abb41202398cb0c000031aab04000031d03a0000bc1443115f800012f3d5f0000382249e2bd000224422bc00002042084000384029803000000e9b5, 0x2a0a915284f0ca002292445149ba459e14e09dd3d2a117c1014391b4f84994407a50051085118612b615a9b5352ae942a820687040f198300bb40b2a47faaf15e9d7052e315f36557e3a160ac308ecbc8c00017e9dc8d840, 0x23087d20c8c9624251749d51c8b54700093121526a36912a38000054829040053d41a904002ab42f1fd0f80000a87c8c0009c939937241550a3956c5248922d1749c92e8b55a0650571fa39a8a4d73688c0a954406d4d83f, 0x392000e3cb14bf2688485b5500022ec95aeb5e1500004dca3a2fc525509352aa5446ca8244a2e958ab6501c74469ad184d299f364cb262970a380000338e71c0048b9328e5568008be9362923648922645a2e5500013711f, 0x881b4368000101b436800578af5632c70002844539258c0000e0c6588000198c618c00243c5451e9b15a10b2153115f00000e0e41c8004360340680000e0340680053eac55a23693117d0aab100121629215568000171c9, 0x19e1f83f00003a86dc533301e0380780017c1005fa771a8c113ea7a50ea218494e5b0a1576a075027249b4b326c0005113626c0001702204400003822044000171be59200243c541d83ad5a28f4d8b20001270dab1893800, 0x2c4588000bf4f49dc8d8404f82f86fb04152a1d4430929cb60229304f67393ea0760ea0a14a223db0e16580017e9dc8d8404f82f86fb041529e943a886125396c04503ca90e727d40ec1c1a01650c8b4d4cb401e1f965000, 0x8a4c13d9ce4fa81d83a820f501d181f2920fb965978760b30000bc20ab2c0026c0802f86fb0439c2fd3ba7d40ec1d4127c0f4a1c7aac90444d8e4cb39129716548b148b2cb11a57fae790a87e968b280021b34a6940021b, 0x60e0d13c2be588b1c8da7c1529e943a886125396c04524eb209827b50521e2a26c4d6ad26d10b2146d5652cc30c59644c90866970f922d87d22c522be00086cb29650002fd3d2772361013e0be1bec1054a87510c24a72d8, 0x100200000cf1642c8000cf1ec2604c0004d72e81584017c37d821ce17e9dd3ea0760ea1d442be58eb3e2b2673a0b4533800012f2968800594b39d72cf0002240e13859c0000e044246b28000bf4ee1005f0df6089f4e7207, 0x730200004878a8ac4200be1bec10e70bf4ee9f503b073929f054a7a50ea218494e5b0114c323042646c9827b0689e00b01e50abb54107a4d66625d4da9b329a039b545caf414b6f01a0e5ec8c54ce26059080894200000cf, 0xaf08b84c36a9320351b9397af1788a0c53b699d5f000012f35338001784508a000905255199390002889c89800121d184544260ae3f0bf4f4a1d4430929ca18200be1bec10e727c4eead24c0809762911c8b348d180d38ad, 0x60ea093e0a94f4a1d4430929cb602287a4da66474c07332000200be1bec10e70bf4ee9f503b073929f054a7a50ea218494e5b0114c32300689e00b11b03ca1576a820f40ac404bb8fe2912324531b636634ba53d24a01023, 0x8d08a6a1a23a89372a2a0d0008a5154d24520005fa7a4ee46c2027c17c37d820a950ea218494e5b01149827b0cc666454854be23661c724dc83673c81434b480024648a8de4949945cb3c0004017c37d821ce17e9dd3ea07, 0x57caf04e4471d800050b8257c000200be1bec10e70bf4ee9f503b073929f054a7a50ea218494e5b0114c32302364c13da820f4af8ccc5e59f21a29a2e96819969236931278469d4b2a94e272098e50164453e41a5d925d40, 0x34a35969029028b4e1587c048cdd6a800012f216980003a0500a000012d25690001780746b0d60000ae3f4bb1488a23a0bf4ee1005f0df6087393ea0760e0d13c45490ea7c8aa7a50ea218494e5b09f054b981261f21c0ec, 0x3d86789511000052088002004004538c11451cc985aa9b56a8000571fa5d8a44502fd3b84017c37d821ce4fa81d838344f115243a9f22b1fc8da7c1529e943a886125396c04503ca900b2855daa180d24498d2e07600a, 0x809f05f0df6082a543a886125396c0452609ed3ea0739d2104a8f50cc4721f0eb591138988e732afb84a80091a254758950002fd3d2772361013e0be1bec1054a87510c24a72d808a4c13da7d40e73a1f39e3e42225a095, 0x50ea218494e5b01149827b39c9f503b070689e046c5458ea7c8a92776049c0004017c37d821ce17e9dd3ea0760e7253e0a94f4a1d4430929cb60229862364c13dd5189d15846a138a8b20002ce1313104c00017e9e93b91b, 0x6087393ea0760e0d13c287056b5a3f5893b6455e5ad600115243a9f17e9e943a886125394304017c37d821ce4ee0ae3f4d94d92ee3a0a444269c56b985ac00022188310000449cb3960005fa7a4ee46c2027c17c37d820a9, 0x3962210822e75f14435a6d4d8455be2d64ceaf00080017c2fd3b8401bec113ea7a50ea218494e5b0a157689839c81d839c94f82a4229862364c13dac81d649d04907396ebcc42d64da8122241a2d849c000bf4ee1005f0df]
private def c_0_2 : List Nat := [0x548a094300a34a58800c2e57cb0c4e3371261f15e06d7d4028000bf4f49dc8d8404f82f86fb04152a1d4430929cb60229304f67393ea0760e0d13c2855daa0800895460618e4c8585c261eb8c524e19a9e80291d2d23f107, 0x17c37d821ce4fa81d838344f09e943a886125396c27c1528a16aab44da45415a8f8e8029cc0930f90e075abe138af22380a0011445fa770802f86fb0439c9f503b070689e15a1154da46d3e0a94f4a1d4430929cb602281e, 0x1aa00002898130002b058b4271ae35255130000200be1bec10e70bf4ee9f503b073929f054a7a50ea218494e5b0114c32305041e906c5112a66547cbb1aa6b459c0212a002289990571525dc7e1480284a8008a22fd3b840, 0x56aa09640001aa3d4820eb51e0012424f954834000e12ec5b00048491296c938008bb5d1504ac916aa14f24513121244a5b1300022ed7442114536a6c99321c4a8981ea355381041d6260000e131e5d887baf1d60007091c, 0x959280e3a8e0013ae71272231199470004dca392bc5d92b5d10baa01308b907a2d24eb211c2d59ad33d29a258ce26000003474b540012753c9151a4c39a73592fa5131e5b106c871ea355479e14e09dc2027c24c1e8a2405, 0xa2a45a6a4d88b916ca55ac00243c8c4be4622fac8001392730651309256aa8e51c00147109180a38004e49cc9b9472539a2b2113ce32309c62fcaa4be71e4d28e0012b2459c746f2c644a71590002724e64dd34947227, 0x17a6a857a2e7462bc004e69c8b2120a1f8be49d2bc668fc9b8602dc48a8de6120d4beb7547cda4227d64c8c000118233a685ba000602418fcb5a61adb41ab700016c31e3d46aa8f3c29c13b8404f84983d14480aad5412db, 0x5b8001642418fd22d452d69868453625f5bb2966d0bd152a880da9b07e1602a8592a0a91ab04f376000511570b20001faa40c60582c0599ac160001e14e09dd3d0b8080a1c93288500c25431b615e2f4000cf15e2bc001bb, 0x13092628c7542f199542c84828c111c6b5b6b710b8004da9b24cca746671d472de00131a5c2454db2dd470009c9398328984929b9472c84831f90fc5f8cc95c938c03768dd6e2dd446846560c00008dd22cd29849a12fccc, 0xaad10b80000aa7c600009604622fd8f4a32804c0009c9399370651309246022e42f17e4c1184612c4328009c9399370c045d22e560651309252bade42eaad6faa859085c00005426b7c004e49cc95d370c045d22e56065, 0x45f298cb26b1012ed3858f998a3c2dab40009264e58746d2255a0008fd5dd16d8d94d1fd35a218a7182c7ab100001558a9f00019654c889c93993748b48a261118c042ea7d184894e338e7123e130002534984d6ab54f800, 0x2fe701702e1acb5a6b524447714d10c6e4a9348cf1d35c4785382770809f09307a288ffd5aa825c6000e999e3805fc8011975ab8800005200400000e133c67800003ac8b8400003ac6b800024138e85d4fa1f8e717d58ab4, 0x8c735a312255c7655722218cf14d2a2e6152a880da9b07e541522a50c61380b098000785382774f42d05c04050eb9493288500c25431b5364e9d730001c27397280048a8d628c67442b900046344a8b6534528beac535a0b, 0x8fe8856ec5346ab2000475442b7529ab2960b212fae3590000028035c6b8c0002b44520110c9799084e4d2318d91ad292e30013927311843f2c120ab400019654c889c93984c2b4b1d2c25ad8d3e046116c5f94c92528c5d, 0x12c243a5f5c800015a414bf2c1718009c93984c2570cb2a6442c896b25520a498d6b8e52ab21808bd1a49e590000e3a6d4d92ed2293924f33117adb5c6002724e613095c32c88aee8b6c69f08ba9264f4665909b53602b, 0x2be0000195f130002734e44dc1966dcde4049c44c22795922e589e438e194004e49cc9b832cde9b69ce74a724049c55a4b08f49044c0009c9399370659112a44c257568b2245aa848a49d71ae4180b7d6f47f92b636bb865, 0x430b7a2fc5253e9491fa5c99f2fd1dade00160832d4513161a3f2a82671fd102b4b065bd244d28f51e52f26555e30129a3f9a33051eade00163d32aaf1808dd640002df38cb78008f31e93a2b4000014afaa800088511142, 0x4da8252b47e4873663a26b42c00002a1641200032109412424000030c819000065b055144c5868fcaa099c7f42360d102b42de9216f49a4ac90cb7800b04196a2898b0d1f9541338fe8815a5832de9226947a8f2b2245c86, 0x8cb38e6924a4a73595a0000cb2824d2e38bcb9129c8b9293583224a8e539d04ae30011462f2375c80024d4a00ca85a73cb156892a32cd64a6b8c0026d9c5231318649b2ad00010990e5048480021323104a5642d1c884800, 0x9a49a913ca59d68957180045cb912a25351535a65a6a17b29454aa245a06d4d83f0b01542c950548d5827ab400019484c9a5c6ad22f2e741295a3910900139e712279c7349252539acb9c00065212b8e4d2169cf3895a227, 0xafa9ad45237467242bc57c5d4785382774f4a845904050eb9493288500c25431aa35ce797580045a2a55101b5360fc2c0550b25415235609eba8004cc9a49ad13cda9d69897480045c42520c7e0caa7d594725ce9595a4cc, 0xaf0a8cf0a9b14e5401faa409ebc54f2355149ad364da54abc8000e825e2c5772f1000385772ee000224222ee5dc0001719b3be45dd9aee0000cc8b91700000c588b10003840192f25e00268ccb4c6bb00022e4a894e6b4cb, 0x2b656c0022e4831fec6c7e42cba575c655d8bca59c9c5e6785382774f4a845a04050eb9493288500c25431b1354e857a00003a6c4d88001aa3d4ef99b22e411d8af3000384cd99b000110cd99b000224171df3be0010b22d, 0x68a0406e8004360400800000e040080001780746e8dd000074b696d0009cd1eaac912971560001ec82104000212195172e35e939e712e744f38e6924a4dd35a4e2a345aa6c538552a056c1faa409e18dac8160bcb8c000a2, 0x2dad386e8000643bcb68000663bc77800114f9ca780014453c91000144488628001442f0628c49663100048a48e7845892f1d029c1f8a91caa6c718554f8a9031a9828ead5530310c40bd7a9715cad641100d7b45b46ec2d, 0x2c9063f0654c69cd044e34949b82f15b9ad33d5629eaf52d92c4861bb3051c9224491986e80000a8549100038e4bc741e115229c728e35361553e03f54818d4c0310e44783102f28ebd541c8a48e374620c5245004a7822, 0x8ca82245a584b936a4486446d30a652341ba0012223e96ca7abe262b0019267ccbafc820001094831fec6d789c539d718dd8ca94e6b57d49522e71a3347d5f06e8009c539cf08a91caa6c538e30aa9f01faa40c6a60a3ab5, 0x4f8a601887223c51d5aa83b2a914fbcd690c92a692dd0c2991af4cb5e854c323515ec5b57a000114f917b00000654ca980003832d7a00006632c658001ec7dcfb8002129063fd8daf138a73ae31bb2666926b4d89990bcd9, 0xafabd000230482a7c6047259e191352649b4b3c001094831fec6d789c4b8cb78dd53e302392f491738ec82459335e93526496c374004e29ce195372185e8a7a60a475e80014d95b14e0fd5206302c179371e115239471855, 0x7ea915c0e51c687941a7b0aa73831a7c53051d83a9a02cad8f8a2e880e889a2f900033c34869000384b296500038498af80002897baf70009c8ae35e5ee00245ce347ca7abd57c59ebd129c994d69b10bcd9410b3c004d6, 0x9ac5a00001d2d05a00000977cbe8000bc1fc3f80003321a434000a229853000005592b240023014e784548e51c60fd5229b0aa9f031a9828ead4ee2c254c0c43102f5ea5c4b286918abe5ed1af35e0000e9af35e0006701b, 0x2f736a678e75f044cd7bb0592089acb4e2984347f3c55f4eb0de168320588b4bd5298000708053025a4000e100a588b10000360fd522b81ca38d0f2834f618c2aa7c53051c178ce39cc1d0392d346bd55ca863b8b08b4968, 0x30351cc0800a8b518c08009c539d719094831fec6865af03751346559e862c414c4a692a6b0dd000a6cad8a707ea90318160bc9b8f08a91ca38c2aa7c5300c4391064604789694756aa983102f5ea5c64ccd24b099030af7, 0x4831fcb78659cf3886ed48302bf24ccd24c8260e3cc247d22d2c17b9b4a446e8003c600aa08981300003296f2129063fd4830338a73ae359e9292948b9c69cd1f46598494ce3cd53c6262a0afc00135929c6593889967800, 0xaa73831a7c53051d83aa6678cd0ac3030003d81c038000025e030200163e4c1226020014f4999a4bf53126a9d6a7d39a3e5fd22d7f8004b09726fafe000a78bda5697136abda6b5e96557e800a9152aa49e300078571909, 0xa88d522a169ad345764cb0b294919a6b2ef2e180997614c2dab0470701360f97c306d99850001c2014be17c0003155fb026160011818583ec084b03857ec0d9db06614000018b060c0006701b07ea915c0e51c687941a7b, 0x97e8de432fd4d4c300006553cbfd85ab28ca8597623590cbf53625842f26128252a972fd1ea3f9c2c300024e5651950b25c5d92191ab0b0009063fd8daf0bfc2c29e3361541faa62e2b60728e3548771610634f91fa45ae4, 0x2de194f0a9b14e2a42a83f0c40bc72a7c54838c31a9806251c392b55ea478ee12d5a0374cd9df22ebc579802130606a41e3af0a797fb0a616c31181853950206e80005c728e50000caa797fb0b61895129c989ad5f52557b, 0x8fe194b78dd4f49dc8daa24e01013e126500b615d1304f666cefb0a61a260c09e35c71f985b0c46048a44a4590cbf53521753f17d0b26b4a894265c655588fe70afd0003d46a8667dec340003240ac28002e32129063fd8d, 0x9968a1291b1467195359db602a384a914912028760ec0009ec202805b0489659f24ceb249b2d37c43046b1567aa3b0002a24e0254938405caa1d3ba418fc02a4507e1d8e78d280a000014d29a50000140500a000a7884a41, 0xca66cefb0a61a260c0d48af03b07412f234fc4760000064688d0002129063f8652de3753d277236a89380404f8499402d85744c13d99b3bec2986898303520a22b550ea2184ae38fca797ec8b148b911aa4516485a6b2ec, 0xc84e89d0000204e89d000a89380be4ee100932805b0a1576a875106fcebad337e0005e1012020000e9b736e00245ce347c9cebd465af894d7a1560003753d277236a89380404f8499402d85744c13d9094831fec696f, 0x5449c143a886126dd252418fe861372772361013e126500b615d1304f65115aa820f43a0979c7234260c09e3a972d92c24790d2251cb0155e4523310133a6fdf8c3681c274b68de0e275cce800142e18eb8001780746f0de, 0xa7a4ce8005048d2caa5c4d9225181c82ad01cc30001c2618ab00019e2ec5d8001baa89380404ee498a22b550eb8c84a418ff6363f16f0ca3b273ce25f95e0ab26e49535a67a53565195132633c4ab26099d9843b00027a, 0x12d18df80000a07c0f80005c07c0f80000e07c0f800012f10ce8000805115a83402ca01432e550e8c0e4156914665f70c0072674441bf3a042e1ec005a2694eb9ad57e03c078000066b4d6800006b28eb8001ec7bcdf800, 0x37f228912cb3e4720711e9894f747a93639000001ac43d200168ac938a676150d63900015127050e1013b926288ad4e84652369f1402d8574079520344f09e94430950c06a3fc7e46c42e3310133a07c3e1bf67414cdf800, 0x1aa199f700f000a89382870809f03d27724c5115aa805b0aea4cc6530c46c0f2a44f44c13d8344f0a20079c84b89b244a179948d8078004f49dc8daa24e01013e126500b615d1304f65115aa8250ea2120c7f53e3016e9d0, 0x9c499007c8b47d308e3898303522bc57a96d5f1315805e95fa679c80009cd3d2a24e0a1d443094ee1009328050c6e45dc994c939c8da7c5b0ae89827b4831fcb78654dc8612c17b9b419073af832b3091f00fa906044c0f5, 0x1ea354333ed3de00271cc347c7200011f0b63b0001094831fec696f0cab8c6ea774f4a888da700809f0932805b0ae89827b1d8720cd9df614c344c181a915e17f8e825e469f88dd0003b2692e393237484a418ff634b7865, 0x384988e732a7ed622c4000384c79767e4b10002274e68fa45c6590c9292c2534c931d560001ba194762489c539c84a418feab007a2701e0006e9410ca3b1244c29c442520c7f9ceab11f00f91603c004e38ce86156000, 0x56aa0943287510c2572a418fd21a519ae48a2cac958f0152265c1145967c91224e8cd195689e2350e780087e57c99d5e1e2000a1920c7e2ca690d43ed854b24d400003a6a0d40009772651cad10003b0a0a582f72e1622ca, 0x4831fe3f16f4ee9e95111b4e010143a7c5ca49944280612a196c2ba2609ecfd9ef130604f1d4801eab271a4aa97536a7d50594254f128a5426a8d7245164e78f10005449c04aa7a4ee46c2027c24ca016c2ba2609ecf7944, 0xae95d455a693f2000d11f95ec75d5615329e27d6707010cfc43800011221843000010218430000881c0380000101c038000114285cb2ce00000d672ac0000c8fc9f900000cd11a2000374a08651d8922614e29ce5b0c7909, 0x2624e119f900086c0981300001c0981300086c6cafc0009063fb9e1107e434b987da5886bac97567e4000051ae35c0021b1ae35c0047e2ce0656733b08ecddb02e359c000678675c60023fc7e3f21a59bb6908eb38000cf, 0x6d25e97e8003c22a472a9b14e38c2aa7c07ea9031a9828e0c572ace59309dfb16259c000f08a91caa6c538e30aa9f01faa40c6a60a38315cb0061696559c0007610f51e2a4b618f4831f9671f92c60357e1a475ed0dcc2c9, 0xa967e4000a707e784548e553638c2aa7c54818d4c14756aa981886205ebd4b8a863b8b09729f95826b5670195fb004be3f66c007cfc80014e0fd521e1152b380c8e51c6a6c2aa7c0c6a60a3ab53b8b0818a418fcb24113f6, 0x1523947183f548a6c2aa7c0c6a60a3ab53b80c43911e5a03b08796c31e50520c7e3f29151ea8a9871952c26e4aa5ee2fc663ba8924523b970be089bb43f2000a0c513f28b9182268ca9564c4664d89b53926193338e5c24a, 0x38670c0002e38670c000dd282194762489c5308e44e72d863c84a418fe5bcf11e1536a0d4790f130606a41e32b61c0fcd505fec2d861e2000861254604b05ee5c0e75f044dda30c00153aa630b00152ea6d4f5fe000539e1, 0x2d863d241414831f9418a954443c7281b53638c1f95b548a5c3806302ca602f03128e1c95a91e3b84b5682c22d270df4bab06c7a07e8fe69c0880684d1d7090c18136c63f8000051fa3f4000f63d07a0000f606c0d800005, 0x1ba000b78652129063f47f1ba5047624831e5b273ce2984721372183c448a450fe3c29c13ba7a01e1014391b4949f093288500c25432d85744c13d9fb3de260c09e3a96b294547435c914592395892600500f000489370ec, 0x4d69826d117000424f10554f845cf0a704ee4988da80260b615d10900077ccd9d333c4648bbb722e0014da7b4f4788001df33674ccf14a614fd0848008fc98239243b151d135cd91fc002464874129590b4721e6000798ec, 0x1eb5432a414471fa3f898b1a860c0d48af0a78f44e15947a0002ca49519e302644b1368bda605940006ecd63f2a292c17b9929816500047c8d6339f90009063fa181ba9d63291749494e6b1e80008b111c605ba9614fca2, 0x4502a5510e5036a6c7183f29aa914b863094a6185ccc552c3a6b30f000949100a954406d4d83f0b0154a6859548d4c2530e0000fd5206302c15535a6c2b5369aa05c6160005114d29a001229e14e02c8522284500013716f, 0x7fcc446e17a57ec4c60800012efd8980003a2f06e0dc000154ac2546acc440000501602c0021b01602c0000701602c000c1622c4860800012eed890001444818880014450ca1800af0a7929a3598722d793100008451048b, 0xa915e14f0fe3d0c3ce999e5148d66b4cb0b28cd29177970c057525732e304b49c37fc9d531ce118200120c7e514c040d8e51c60fd5214756a77161031286bd43181656c1563fc664589d557c8a484305a980b03e0d823c3c, 0x446260c0d48af0a7a3f0dd62135a65a524d6a2860a45602785380b21480289122c8cc304000a90363947183f548a894da970c6a60a3ab53b80c43911e5a04b4a1af52de03c6e8580c44656a8651e69063f47fb1a88c4c181, 0x99c3040016f0ca03d6a8dd1e690511c7e8fe262c6981a9078ebc29e1fc426739e898691628b0f18319e302754d69b26d2174c490aa84e15fec500780043e9262fb140008f913c8b4ea0003296f01eb54799e84823fa3fd8d, 0x3d2218000a1114e4d26800142e0cf40000382249f93f00085e451271fc000b7ad50ca4266124501f23120c7e442b7e738dd55719860ce147c7e633cd64a43cc004891809056aa4924e9350bc73b1e911304678c12e133262, 0xb1e9b16fc893a69dd510b22369c02028724c9f1442802884516c2b55740d0e09db2609e169a7b1fe528431e889ac504ea0510c000190a11de814000ef40ae0c778000064218a00006642084000012f40f400010c4fcf424d, 0xe4ad57a91e3d0a98ee1772e24b568312584a18cb9d12f4815b4b6c3103fc00003310620002418fc11c1103801b0b60fc422ce5f00a35f40a000029023d00006ed60005189118ff0007696a909918914602ab4831f910c67, 0x1102dd5fb1610c00004b7f62c00004b7962a0007b1ec628000ed245180aad20c7e44319ec7a6c1ba8d66b2445ab64a5c4cb47288d6fcb31fe678f0a9b14e2a48caea0aa0fc178540b03953e2e554838c31816530ad818947, 0x1ba67955a4448519ec9235b1e8e665cb89ac9b0431e153629c7f8a9232ba82a83f05e1502c0e54f8b95520e30c60594c2b606251c392b55ea478f42a63b8c50bb97125ab41892c250c65ce89622f4b8d02c3c83ec55888dc, 0x1e5bc32ad51ba42673c8c9849063f22110ca2a61a584dcb28bdce14c045e64a4a10c0000796f5aa19484c8c4831f910adf98539c6ea451e68b07f24210d19d252359ac218001da5aa4264622c48a30120c7e44288d6fcb3, 0x2d939e712582f63fcf0a704ee101439262369f1401440f4b615aaba504704981804f6fed622559b4ac935917000960bd8ec2d850520a8f21e260c08f39b52e132467495176a59e31fe00073af8226ed0798000b663c5b800, 0x33ad946100b7ac42c0026b4d93656500010c03d5586549494a73c5f2329b1352684bd2ba44a059b13452b23d9be892452474772e102800b2a8850846792e94d0280000a8748c8003b403d20c7e4422195596f0ca3b05ba48, 0xe4ad57a91e3d07718a12d58467e068871e058971b9d62a3786f0003b4c4a0c8f01e0000ed2ca4d888555a7754446d380be080a1c9327c510a00a207a612b615a9b5574a15410343827400f180330bb40b2787fa42d5e829, 0x8fc8856fa831527887281b0aa38ca183f4f8a9031816530178189470e4ad57a91e3d07718a12d58467c7817a2fadc1b904d1e0000ed23f4e4884cd9df42d324859e153629c5485507e0bc72a7c54838c31816530ad818947, 0x24c9f1401440f4b615aaba504704c03fd1e000120c7e51403d6f8865565bc32a059ad33d29ab24d8b292e2179128fc6f4e79c496264c5d1cebe0781e14e09dc2028724c9f1401440f4b615aaba504704c03fd1bc00139241, 0x8d89d13921753f1ce2fceb99ebf91926b4b889e6d44f9be1912b0e75f03c1418a93c43940d8552b638ca183f4f81c15206302ca602f03128e1c95aaf523c7718a12d5846420a97a2fadc20f0381bc001559e14e09dc20287, 0x4d80dd590c046c741fb9897fed9c1602c00000cc49890000141b83700001c1b8370013266d2524d7349590c04c88d26899d0009063f2df4b09aa73a1753e46485c892fa000ed2418fca2807a215be2195596f0ca37a692dd, 0x58459c0cc1c8002581c2ac582ccc0c8005643011b48a30a72a0318900076807aab4831f9451171bd1984316f0ca78538277080a1c9311b4f8a00a207a5b0ad55d2823824c00f1804f6a90be97b33a95873af832b388783ea, 0x3c41545481b07e39471a7c54818d4c14756aa98189435ea5c56c1dc0e44796801656ca89169ca760bf15f8198730fcb1096822e7cd6819000769419e20aa2a40d83f1ca38d3e2a40c6a60a3ab554c0c4a1af52e2b61431dc, 0x3eea4659a4100444d7c0e70621c88f01933e7401137069c63886bbd21a0002218e31c00070a903a00005481b07e395419e21c61553e2a40c6a60a3ab554c0c4a1af52e21c88f2418fcbf15fbd96b205423b4833e000ed283, 0x556a288b8de8cc8856f8862de194322561cebe148ce79c400a59a6e2b6178381894d8970ad10d2ca5f0348c530667e09c1240043400032400800001600d65a1c599f0002a472a833c406c718554f80fd5206353051d5ac89, 0x69a5e1001e93aeab17702c000229f1a00000768b297c0d2316089d735a59dc51890009063f00f556436c547321a000160a90363947183f548a0cf10554f818d4c14756a771610310e44796812d4831f807b143d050d7a816, 0x4123780008601eaac32a415bf1f910a8a22e37a3302c5062a4f10e50361547194307e9f15206302ca60189470e4ad57a91e54c7718a1715a0b094310d33a9613505c2b339e3999b3be46578cae9127dcc4c0804472952abf, 0x11f8a410db151cd3a00010d38a71a751bc0004300f556194161481bc43502a2e51514e3f21c4132264614148eb9e294974da0b0000652f6961354e78e6825028002901912b48c21a00032c8b9292183217b4d496239ce7, 0x48e9ae5d27500021807aab0ca0b245a2e1bc8248cc7e4e9225452e74ac9d50ba9f4d7368859e153629d7983f966a911695009ea94160004128b93626a5652966d23417abcc0120d9a267664a755d53493a8008e65ed352e7, 0x442a2a44ae74ac9d53626a5652966d23f98297a458bd5e6bc40120d9926ed2a4d24c8896759bb001198dd9bb0008263f28a5ce9593a2754d5369362b248e8da6329e8d71991daa04908fd6ecdf49522c5eaea47e0010ba9f, 0x4c332264a6d376001172279a5646c7a3949519a67cc94c26ec0008601eaac161bb9cf38a6123f4dd30523aee8a72190921c9120b00006540a9608686418136935aee00122e71a2747e0001608601eaac32a092331f93a210, 0xa89f15206302ca602f0316b81c8f495323cd41af16d07c53c1f0001ec0f81f0004ca8926731200163d2223951d19930a6599c870004d246a92a6b21200139d370869c40b007aab985304a09bb93363d1ca4a8cd35a67a53, 0x3de2dc001da45aaad10c60b1e9b8f0a704ee2c82028724c2913e2885005108a2cb612b615a9b7574a08e098029e99dfc1c52a6fe4a7800088650a98000bcb1e1a2ac29e000449d60bc001372831527887281b0aa56c7183f, 0x99f325392578cd3051c94f000768434e29ce0b007aab2de194dda4547c848a08ec16e5b2462415be3023f4894431823a58f4956452721c9383f98903e3c29c0a7a770804994928e2369f14054b5b078d5d1812602613d9fb, 0xb87c8f79b5324ab9bb1084f1ca3e5132210001bb194495d91bb000341f28993e6e51f806e3760007b0f41e8000ed273152101439e15caa213b8b417649984a80362a19d41b936e0011f2429826500002c01eaaec7886, 0x9c7309138e825e50658c995be71ec658fb2364259ca329e8cd2946632849d2ba375252dac6d78af8bd0db8e50369c07183f5062c5522973c418d4c03128e1c95a8f42eeb089e0b700000c4213c0000704504406422442084, 0x25aae54301602204a6b01100007408811000769352ab17c2a4202873c29f14427724c1e98491b500511432d856a6e55d2855040d0e081e300661768167fa53c14c2a6ca02ca7800112764a780010d38a7382c01eaac5b8de, 0x7e0bd41aa452e788318615300c4a387256abd48f0f46284b561190076dc4c1b6c802088ab8003b406c1faa40c60595b0110250ee0a9620760007b03b0240006701b07ea915c0e51c687941a7b0aa73831a7c53051d83a07, 0x9969a9314528bf63d4fa7599e908a78e50369c0ab8e307e0bd41aa452e78831816530ad8189470e4ad57a91e1e8c50ca12d5a0b08c84152c45ea1dc01516088e52fa54aafc6f0001ec7f0ca0003b4885082731ca06d380e3, 0x5b0ad55d282382601fb8de0000b04300f55619673ce216e379372054b04348b95742530a60aee48e2dc0023e4c930a6d0642ae000ed0b710d3881600f5565bc6f4e3984991138e825e506284b1420885209c75cf2cc324da, 0x28088e53446aaafcab8003b491910aab152101438a43c29f1442770f4c248d92629c5108a2d856aae94103438276c0f18031a9e169bf7184ab161bd46a402c8b8004131f9558e825ebc4f0a704ee10143a7c24c1e940144, 0x3b40b00786516e8263f210443182c82ab4e846644a4642e91660a5f1bd2e8ef99b4af2fa571171ca06d380e307e0bc2a283548a5cf10630aa5500b29856c0c4a387256abd48f0f46285dc96ad058465e0b9622f50f2040dc, 0xb0078b723219504c7e42122522a461bd31955a7442f3052fcba10c55d35a6a92f64264adc9a5198b7a4901e0012023c9be5bc0002c01e2dc8c8654131f90848948a9186f4c65569d10bcc14be886301579928ccab800, 0x556886c7c602ae001208ec2831fec6d774d3241478954e02dc0000f0ca3b1244b0910914602412829b135a1794c9101623092122558a5c5bc376711c810c0000282c0580023f21544563a3fd75058000328b701e3b12400f, 0x48a30120c7e9ce5b0c794116eaad542df44255c6ec899211823a12751d3891acaf39125916a4a49c98e673124380f8f0a704ee2f82028724c9f1442802884516587a5b0ad55d285504704ed9805da99dfc1c42a6ffcbd000, 0x2d863ca0aab550b7d108dd9123fa304749c48d5199c892d26d27263aee8b5894ceb1a0fa2e9e14e09dc5f04050e4993e2885005108a2cb0f4b615aaba50aa08e09db300bb533bf838854dff83e000218078651d892258488, 0x24c9f1402d85744c13d9fb5887be6d2694c963633c5d4940f80047e4428623f88600003c328ec4912c120c7e2832204317a07d1fec6d774d2a3d1446046a8ce4d83e00003c328ec4912c0bd24442e21a442451809063f4e7, 0x4b12be522304d7294a98003b466cefaf33c29c13b8402364993e2805b0ae89827b614c34a100001e19520a099603fc001da01e194a08ec31e5b1244e79609041f4c34dd2bc1608628514c6ea054b13887f9e14e09dc2011b, 0x2be00122c534d119d2949e45a8911648b9d69291ecdf3ac00001d5638a0001f00f91096227c5d33a9294ec665ba6ec0000f91139e61a6e4b113e2ea4a53ab7633a6c9c29924bc8492c8d0bd00001e196bba6995a50a61a6e, 0xb6002bbc7eaeb1fd1121d2be16d241d695354eaa85b0012202da48463392732514dc97e4f48745a8c245c8948a758005778fd5d63fa222be8864b4889ad27d09c8948b14d35c973ad1992a4674c934670a234bd2d245a2d, 0x3b51fd6f919912aad738654ad1f9541093be66c1f00f9106ee5695f53f17d3599d94c5f4f0a9b14e2a42a83f05e3953e2a41c618d4c03128e1c95aaf523c3d096ad030a72a0417d00071407c884d816e4ba342be0000285b, 0x964262c682c45a0123fae7916b55108642fa6ee739530011f8a9d8d8fe57d109530011fd55adf2f44664497d9166153626a2bf294af8005be46644aab5ce1952b47e5504241f00f91085d4fc5f5626765910b5e6784c2800, 0x10d18099a354473466b1c8494218001c79ce3fe3f00f9107f843223391388430001ff1f8078652a714e432218ff63507d8e4d32b4e394210d30ca980007c03e440652a72c0a427493e85955d952a60023f00f2a671d34cb4, 0x9c490860ce105800007c882a6914600ff38a0f83288628485a5a4b29980b11ad8f0b616c0000f91054d228ff8fc0fa73886556b7d109578c049d1acaf9ac9292946645938a71a3e10c002739531fe0f807c888ff635349c7, 0x23f1fe2cc512fe7012226d59521473af845f280c796c7f00b00006501f2201f0ff0592c0a427493e85955d9501e00007c882a69147fc7e18016d3626b42f29a4b2440588c11ac908bf226bba2db1ab7a3fa212327e633ce7, 0x4c11cd711e14e09dc590b8080a1c522e5510e99849b50580022948a4be194002353e16365014107c9122905b3c88f91e0dd9d60f8004998ce9a9362218ea16c0023548a7c2c6c5989e884fcc6728a9886eceb07c000a42ab, 0x5f03c0878f307c00007d8e3e16352282c93f258762484d696a28aab442465010dd07d19ec7a924d40b00023e9d69891e44f07c000ed14848aa4ec71f0b1b2d51a82c07c8b432a448b313d10a6a3f319e531454c49ae75ad5, 0xa000007cb54d40fa4fa5349922d16ca64d6b9a4ba831527880d95054a1402701607c0013558e3e16365a9482823b0c796c9288b6534984d69552945e5560fa3997f380a12b4d6a52d5c57310021eeac1f0001d85b0c78e7, 0x260078c00154f6a919f99504e149f53f806e621af8500001005fa7a50ea218494e5b09dc8da7c17c351820a908a4c13d8465489f503a8106805942aed04c09e6b0270008b5292831527880d8550b25401f8586ac14027016, 0x45b2624f26c8eaaaec605031e5b1621e20a443c7983e0001553e1e14e09dc8d926260a015d2d80a4000ed2abb1894d2922d9309b24baf81ce140f0a704ee2d0202872364993e2e5510a00a20b9612b615a9b15740d0e0ba7, 0x9c140bdc4f8ba39d7c1130cb1fcbf9c0200eb02700055688432a9d464b76330650002a40d83f54818c0b2833c4520a08ec31e5b087c941e68b4a804e59536028086000a9535050001638f858d96a5201f17b8ba19129494]
private def c_0_3 : List Nat := [0x5067853d27c50424177b094185396c0b8000768270524f7638f858d96a520bdc4f8ba39d7c06432b251168658fe5fce00867d41940000510c218000323d62180058e3e16365a9485062a4f101b07ea903181610d28116950, 0x3b403cf0a700809dc930525b25396c2854f61145f03eb1c7c2c6cb52909ad2d1f591719d12a649d13accf0dd4c052a4fd9555660173c1810c2e00027c5067853d0b8150a2072b0917c37ca4b0408a1140021b19e2a054000, 0xa0c549e21ca06c2a8e32860fd3e2a40c6a60189470e4ad57a91e1e84b5681970cafe05c00005c778328008ff1654223352c138000ec2d863d621e20a443c7983e0012d4a402c07c13832a6a17129a6ca2d0c925016000, 0x3805fc7616c31e43c803ab17e0001f0ec2d863ca08b88c08851424321e5fce01007562e00023593c8e528c8a170000ed58e3e16365a94890d26522a3552527eb88ec31e5b01f04e44255e3a17f3802e02927b3f6219f484e, 0x7d24a89a3ab1f637c3407d75e1a0000a16fc37c0021b1423506a000012019628d41f4a9c793055da5c86a000012b156c14937a6e93b0d400114e30235182000ed0ec31e5b01f0b88a690cbf9c017e1493d9fb10cfa45c000, 0x8922500003212825000008128250000031e63cc00044038224919387d03cc000e100625c4b8000880b84498b39efa04b8001ec7e83f8000061a8350001120c82207f12e1a9f406a00000ce58f20007682927b10c700bfc62, 0x1e4748b98948283ce1d1995161f46f8f300003c750c32e0f4c3e9ac3610b07980003825c6180006630c4b8003b403d382873a5188790812fe7002927b10c1a8d112a0fe25c798941f437d5f894000284453901f40004a07d, 0x5101146a08629c6a4a207a03ca195a83402c69d5d8e91e6fa8b006b07a5cdb79990400800000707a0f4001da01e785380404ee498292d929cb614294456aa193d8865caa1c5f17f93f656314b4b1d6365a9480d0750de081, 0x7cc48c0008a7c03fc001701f42b8570000102b857000142229ca8fa00031c798f30006f0b03ab1e6000220890384a4a00cb75a32c001da3805fca449fb1c7c110d954db18a5aa2d968785380524ee10143a7b5b246c9327c, 0x2002c5d504e0011fec52ab8e60b00058e3e16365a948058139168b893e305108208fe0800000f291638f802c96a139168b893e30510d954ba86a314b42fe70104a02040b89419003c432ca80f315c4d07f9233dc0800008a, 0x4da9a94528d8c08de2f4974202e00006405813832000b1490e6cc738e8aad35c7209c000ed12f1d05fce004e0a49ec4311a7d00b0001da29163ac69f004124c7412f0c80b0bf9c009c1493d886234fa0100003805fc978e8, 0x2e20542d3d96b258c9437028000051128250000ed21007cbe073a6d25325e52a544a7359751e14e01493b84050e9ed6c9264f8114ca94e2882e4c019150cad4579c102afe1f508104e0dc49b38270001368b842121094800, 0x40aad082a84c0502694a044f3ad12a6293b24652ab053a5140010d233394102105565201f4625f039c325929284e07845f5062a52a2523c43940dc9793a6702a9501c650c1fa2d4f8a903184f5300c4a395a56abd5ac2a6, 0x44a89d304eb2e40022f14945c54e692279d6895314a52be00129a5499454c0014807cbe073a6b2922f5418a93c43940d8551c60fd3e2a40c6a60189470e4ad48f0f425ab40b49c37f852800494940b90a48002901381f064, 0x54818d5c2834f61553e29819c7394d01656c58035968736e20a69750005201f4625f039cf0a704eea842028724c9f0a210a0f4ad5411d4814620b006b2ea5c1608c32f4428000a16f65e80049aa7b1fa5021145d19e59ca1, 0x1cf34a5017244e999174eb9a319644a2546927648cb94788c88528315244cf10e5036154a18e307e9f1520635300c4a387256abd48f0f454c5c496ad05b05a4c61c33f0eb1fac111ae3c8499757f035c0001b1ca38d0f03f, 0x1681016cae529c6c5433a13544280025245d188a42831527887281b0aa50c2c8e307e1613e2a40c613d4c03128e568392b55ead748f0f454c5c40a92d5a0f6cb49c32d0fe9b60812e6428001da2901901f26029457e312f8, 0x9312151c972000768a990d2909767291807c081174aa21535a4e20e5467854d8a7152154a803f05e3953e2a41c618c27a9806251cad2b55ead615317102a169ecb592c64a1b810a000769171534a5328851e14e01493baa1, 0x416492925492935a4ec5e45ca8d16a5d3c2a6c53ce5152154a803f05e67072a7c54838c3184f5300c4a395a56abd5ac2a62e20542d3d96b258c943700b4000a426007c1901014a2be9746b90a9285c90749d9236506b800, 0x3c29c02927754210143a7b5b246c9327c08a538d89a92882e40f2865b0ad457aa45040d00ab3d0420e046c312426f1ec0150003844688d0005213003e0c80806b85a9a528113ceb44b27648a9d0b4000ed45f2900f886864, 0x8c00540028a2901381f0648ff64e305925c89b4b920e93b2451985a0005202703e0c85163f815b26054001da2901381f46221a1901047f2676353005a4da97d354518bc525174a5af08b54f48a9576551b4d69a289e692ea, 0x1cebe078100226eb0868002900802d01541246672a105575829e8d70c964a4a10a8be95129497aceb2a2e940404960850000b49b4949389b04280020bacab81708d700088555a8a8c16482d0000405200aa8a0b4aad10d92, 0x45d296bc56a53d5eecaaf4232000ed1c02fe39d7c10d0a49ec431957d4434002f81ce700bf900226eb08680002a080a42ab4208854985a21443536a5f252b764bca58cc9551b48a9408b485000556700bfc5f8a48da4baca, 0x28a0000d83f54818ca41736dcadd4e33671a044a00000360fd52063ac14f4a406b2d05cdb72b7538e349c0003b55829e8d723252086cd9594700bf85217a9eca49fb10c63cb63e9252000a426d4d45ee3a83eb1b59eb4149, 0x290436b053d1ae700bf864232b28bdcd9252a0c54aa22002fcf10e50363cca48552b238c1fa2e4229f15206309e1754c03127050040b0628aeac49836294cb8af85423200004b732be00001907294000e017fac0fa5d592a, 0x700bfd600e221cbabf9682620be8000065d4ba80020e421e31750007680d83f54818c0b2b62ff5829e95f56ea70b18931545161e06b2d0691d0172000020550aa000025bc163000025dd15f000a2a28ae451b180a0000, 0x1963e85707110e27ca5beb66424c4380003852ca580001e2a40d83f1caa0cf10e30aa9f15206353051d5aaa606250d7a97150c19145054ac05fce01001e62fd51172434129012e21965f47d13460c1adf4bab12652997134, 0x1ca06c2a8e32860fd3e2e554818c0b29856c0c4a387256abd55317150c458bb93410221cafab753858c498aa1590f0d21a6748e951708700033c560ac00003c5481b07ea92b017f380400798bfa7a8450d04a9328082c2e2, 0x214464a025d10e785380524ee1013d91b24c1144314403caed5aaa41d2fa81e8ac7f0620b61600d6fd4b9ac36beda02381500063cde0811e409cb9bf5310d89b5847158000ed00f29043536cd92ff5829ea83152a88801e2, 0xd45208682cac14f41026d5763a66cbea7f00f44d9882d8581fa973558b0d9ab68194085d63b01f62b8000cf1ec26c4d8001c22b0560001422298f8ac000218e017fac05b0fdbe910e000ed0202901900ad3dac05fce0209, 0x1d20010d96e1d2000ed2700807853b926288ad54127c0f41493d84502b1f8161c02fe081fec075564a62f0cb32232c004998c0850658003b49c0200524f6115439e14ee46c0f2a45b25396c0ac24c5115a8158fc700bf886, 0xaf01464e80c00000c1d03a0003d81d03a0000c8fb03a53c0e8000f607432c000a227a084001da01e5200ac7e21a1493da70080b64a72d8409364ff9e14ee46c2281e548a19438200420e0060cb3b1095f78e9018000708e9, 0x56e26c57c9429328155d8f018000ed14802b1f8868524f69c0202d929cb61024d91360f4574d83c29dc9314456a0d00b11b08a0795208650ea206a02c3805feb053d3e0080341882c05cc06368586fd5f40211960e99b4c6, 0x3805feba0202d46462f49788caad171a2929041f40a4488b0e1bb610160f4001daac14f42927b10e1a0b01c02fe2183502c2e030c6f97a2940e8001da15c0563f0524f621d380405b25396c2863c25208682c040810064d9, 0x10e1a0b018810c9c0201e150ea213b9265b2350a410d3805fc100ae9b00301d0885432801eab736afaa07821344f85ee14b018000ed0158fd580c41e14e01013b9260a4b64a72d850a46d3d84503c9f03d14410cb945f02c, 0x1026f0b983a310785380404ee498292d929cb6142a7b10c2f8bfd748db2760a09407a000ed1c02fe1493d8860d40b29ebe81c4ea87d97a75c1f41d0003b41493d8158fd5829e8870d00303580c0007680ac7eac14f42927b, 0x53c0e8001da02b1f8161c02ff5829e8203c29c0290404f61144306a01863cde0811e45cc1d03d10ea84b80c32f437ca500c0011f8164940d0634438009411f816494ae894aca4c68b28d555c700d0000ed47eac03c8c7d3d, 0x2cc218003e884459c3500002b1f8060bfa7b580bf9c02003cc409731e4a0c163aa1c47a5f403d7d864c9a8680000c8f383d0000563f00c17e0b24a03ab281a2632450740000ac7e0182fe5002c9287c2ba0208db2751ad78, 0x50f0c431f70a21a99e00b469190c50536c60a00001c666cbc4b886000620eb8f20360fd5206302c3947114a0d4d0c058280a2219a911842922814000012ee4430001c200c3506a000111f406a10c62e6306a000075f4422, 0x32602ca5950664cba488510a60000ac7eac0620d69d7290081172930182a40d83f54813c5fd3d2fe700800f31025cc790e5506788718554f818d4c14756aa98189435ea5c5430721e8b088f12d02c0b0b814b1865424898c, 0x50220550531c41a8c980b29654198c910a2cc81400002b1fa9e828154080441ad3ae52117293ac03c84080c15206c1f8e5506788718554f8a9031a9828ead553031286bd4b8a860e43d1610162fe700800f3058f0cfb86a, 0x3c40b07114a32652c6195068724408851710cc4058110000c829853000020490530006b4eb8158fd580790810182a40d83f1caa0cf10e30aa9f15206353051d5aaa606250d7a97150c1c87a2c202c5fce01001e60b29e820, 0xaa9f15206353051d5aaa606250d7a97150c1c87a2c202c5fce01001e60b29e9d735a6201405307a045e19f72ce64ca595070f24405b3265c144088000182a40d83f548080278158fc2fe9ed602fe700800f32e618c0b283, 0x28aeac1e92a1fe0a0000680182a40d8e51c6a0cf10554f80fd520635300c43911e25a50ca3af502b1f85fd60a7a35eba1480235a64ed6a45a63242c8a4be044001480408b9498158fd580790810182a40d83f1caa0cf10e3, 0x7e395419e21c61553e2a40c6a60a3ab554c0c4a1af52e2a18390f45840563f0bfac14f4100692c8484cf8280d00000ac7eac05fce000c2003cc5fd3d26a1f4141700d614c0003a0220563f5602fe700061001e62fd41d3d, 0xca0007099a10c0001003a45c0305481b1ca38d419e20aa9f01faa40c6a60a3ab50621c87a11e5a04b4a1af502b1fab017f380400798bf0594f6ba14892313d169500501acc81732e12603ea6d32e1960306a0000305481b, 0x2901954e83d3212610a05c8a7181198110000305481b07ea901003a09e8b8728e35067882aa7c0c6a601881602b1fab017f380400798bf2904356517b2b21709c05c000700bfd60a7a515d583d254fb41e8004da21832c06, 0x93b5e0a829e0507dc0600002b1fab017f380030800f317ea0c1653d0400a0c406b2e65c04407d326fb1560280001a81d0110408b8060a903639471a833c41553e03f54818d4c14756a0c4390f423cb40969435ea0563f100, 0x183001e800050a281d0000501901600002b1f81400002a260100000189040a80001871c088002900324602c0c91f8060002900800ac7e3e00b0062831522fcf10e50361547183f4f8a9031a9828ead41d22e52614c34011, 0x3d2d0920000310b8870000453483a0400116a82c2820f535cda99617245a2e5d21a259c8945aa8c351e19c6bc538cab0fa00113a259d61a8000285d61a00002801e0310d24c8cf3302985c0009a93129f5fc99829800, 0x91738c5787d000895324eb15e000078284322b8000284422a80000c5be26c000158fe250000110400116a82c4d20e83ea4710e9b1354da124252458979148b85eaf14e32a83e8009c722d1fa2e9d7295128970000a16b094, 0x23cb402aae548c74616c002ce3a40000f01885d264c36028e46f80005003d08a258cf38d260de0002f0818d70001ca033b020c32c000150042fc000110400116a82c0fb6344a09b1542ba59c539132a9238de10e9aa6d092, 0x4db2cd3021799e35c6f0df933349332620c09ca2eaa053c3a645a1a4de17e554893027e11a1e38cb52d55b14980d280c99c2b611dac8190007680d83f1ca9c1419e21c6a5d5206353051d5aaa60620bd7a97150c1c87a2c2, 0x4c499a31ccf9d333911ad549626261cdf48d54244aff45c78e561811ae000ed01501e030142705067882a81b07e39471a9754818d4c14756aa981882f5ea5c56c07223c05a6b04e0c8a4473af83a044c4c0cb20cbf07e804, 0x56aa981882f5ea5c56c0721e84796812d4428442547f8cb22ca6a2059163d85c6632e80e0f9d51107c41c4046061ac25000018054144d69921726626a53e9ac6bce38ce884f2c7f5aac3e5d0de000030078154d4a7d0bcd6, 0x25f0015e2bd1fa6f0b04041fe000508321143f47e800728f944c8fd00076872a705067880d8e307ea5d5206353051d5aa2e3e307c7d80001885d80a391e400014015018769592705067882a81b07e39471a9754818d4c147, 0x556aa18a1e84c319a0b9d52c4b8e0243c0d65a06e1002c6e645b0ff0000205b0b6000074da100000768064d4565325382833c41540d83f1ca38d4baa40c6a60a3ab554c0c417af52e2b603911e25a65d018fb9395e14f0e8, 0xb83782c2539a81287fa6a1ae37e71c7b5aa0640000c02a0a0ed4d64a7351594c94e0a0cf10550360fc728e352ea9031a9828ead55303105ebd4b8ad80e43d16111e5a04b40b2b6544a2a3a0c11e465d018ff1f76363fc63, 0x9981394890a000884abc53206000250d74d43fc6b80001e03125a9f4d729a41a304692247f8000180541400f5649b135a1794c8c24e577b1b1fe2ec63442865314898ce91c6f8d70012562ed77b1a128000150373580ccc9, 0x1ae428cb90db1b1fe34c63556b7d10a194c322629c60183199235900b094ceac924072720222d0d65a20fc3012c0358181900003007828aef5e5349c753c30510a1ab2b30d36a359984340002802a03081c7fb1a9a4e38df, 0x56aa082927b08a9f03d28721b6363faab5be8850c98038322629c60182918c6d90906fdc8b8e81820000a82801e768064d61ca06d380e307e0bd41aa452e78831855530b94189470e4ad57a91e1e8a98b892d5a0b600c84a, 0x4f0bc0a0003b40a0548525b2539431e14ee10172a2115a69dcd0ad0000a24cc60422304001da0180a00a8a90a49ee6b04a1ae30481c7fb1a9a4e38661bf330270e75f0655f704a0007680a80c01e0a0200a93c29dc93144, 0x5ca9f23f8141261f00d0ab8744a86b09c57911c0a000142e106b000018588d28d67163cc5580019e2ac0d0003b40540647f15a100549e14ee498a22b5068058292d929ca180d2875109ec6a2e573402cd28d65a4ce414814, 0x29ca193d8454f81e943cd65143045a2531e48d4d92b29a89b664814556b7d0c9803832252318d7ee3a08bcba0280000601505076856c74514304792b24da2a4f08404ee4982927b08aa1c8d81e548b64a72d8158454a2288, 0x807842927c4ee9ed6c87a24c538a22d856aa08250140f8378270641cebe0cabee3e4666038c05649a91a2a053c0500000f01894d262b24d83c86fc8b38e8b951cb30f8000ed00c01e0a0200a93c29dc9314456aa08292d9, 0x944993da7c1bc305401440f4138320e75f06556c2b57dca08f919980e30135234540a784e000050054061e115229c728e35361553e03f54818d4c0310e4138e829118824c004d61bd3306b8190007680a80c0513580c8a9, 0x940005088a72835c0025345ca8e4e0c30009dd51270080498a22b50689e08d8c31882700002802a7680601403213873af81269dd5109c4e01495904024c9eccca8032ab61f71f2032000ed0150180a26b2775449c029040, 0xc4393131943f4de0c72c0ebc6f8001d4310568002a25424e07c000030ed02802b3580ca539a8ac80a2775442d138052080a1c251265b2a203e280288a29432b51e46c81a26d15a9e23a11513830d33abc57a3586b8c7, 0x112688451c798c800aa0140007694d85514e0fcf08a91ca38d3e2a40c6a60a3ab554c0c417af52e2b6251cac1142d47508812d2d045000012e00750000664485a8000102d445000114070448ea11200045be52484e9f90ea, 0x55d28e562670321780c800012f380c80001e768064d602806529a4c565350251e153629c49a831521541f82f9923953e2a41c618d4c03128e1c95aaf523c3d15317125ab416c07c9163c91aa6c32e80e0f8ad62637c65085, 0x1d85b0c78eb75e785380522549dc2028724c9ed6c9ef7da46d3e288500510228d41300e43d2d856a078021f25040d06ec0502c9e12aab23320653626b33101e6d36f0520640000c050aca5a28a1823c91c915914940874e3, 0x768cc8401527853b926288ad41a01650446c2927b08a07943a885b23513e07a4d89accc4079b4dbc1482900053943004a7b1f8d50d89668423fd483032ae564a84dc1f0000bc094128004b4964414250003b405406014, 0x1803c9122d8bf19a4cc864da89129a3799b2252ca6f974720428003b4054060281d85b0c7941152100f08524f89dc4e27b5b21e8931fb29c510f7bed5b0ad44c04a0727c94107c80a95559029514304522397af0b95607c, 0x56aa9817af52e2b6147cb31e8479680c41300106eafc2822165a498114a2860a037da8dcd10fe91249ce8a191272ae2444915a1782f0008fd1c965474946844568001ec818498004aa155524b4070304ac3117b004c45000, 0x363947183f52ea9031a980621c8834b3506788a3ab51e84796812d2821794f8c00cb2eec824648a3064cc9245a178001da0180a0078150280643e0e54e0a0cf101b1c60fd4baa40c6a60a38311d863cb607220d0112a855, 0x1d863cb60190f83940da701c60fc17a835f8a914b9e20c61554c2e506251c392b55ea4787a10654c5c496ad0585011432550bc194428140000324c45f2442140026c3ba9a832c03865368b58650000300a0ec0321f13828f, 0x1180000e8cf14205c0b8000128307c5a5554b500b88c1c09fd6809002e0005112b1d40000ed991be00070ab919a0007b04216a000709a3126000669441140000cae50ca0000ca7c0bc0002a8405369c151019000030ed014, 0x800bf0b39d735a3a616cc33f09bcadcaa5ec9344e89d00003c0629f5949ac0a21710a8c91b48980292d2e12f99731a618e75f074074afc1c00000600f10a2314faca4d685e0223691292e658e75f100c480001d863d2ac04, 0x1aeaf03688902e0000602801e05442a178004bceb9ad986b1879a461347d2448894331a84480058c8004d0f30000c84d09a0000204d09a0000541446a8d8884748000500300785256a0510b88546419073af8522742634c0, 0x4f82a43a8e51c62240028256a2289689302e05c0000c3b4a095aa995482d40b2a64f046cee29753eb293581410a9490b8cd0eaa186fab65eac256c8be1d4640718522b569572817584230481cd1063804ecda996170749bc, 0x4d60510b88546536a6585c1d4b3010abc1ae0840024748d30c750001444ec7000001839ccc9953e4fb84e800032224498cd118c204d00056a9f172845574b5cf10a928e394460001144b4498cd0e4c207a20c3427882a852, 0x61eb540b8001d85b03e3af0f8000108ec31e084001da01806432814134bc096a85112b5c4603117cbb47029f5946609827b13aa1d35ccb0422081080019e208410000321940609a5e04b5428895ae230188be5daa7ccc2ca, 0x26066414a7b1000e41082900000c70a010420000606503276807815050a7d6526b02885c42a324a405c44ad71344b5781101180c4cc1304f627559cda0421f265d7e0b83aa44c9043292e3fc65b1a99abbd789a519ebe583, 0xbc064061da0282152929f4d605d184a645c0a54129956aa915308a3e22d48da7825a058498cd0ea1156c0df3c4ae97a85c20c6420f2fa3fa4a87481700057847130258bd42e0000ca064ed00c460a7c4489a5aebc046031, 0x1ca06e398e343c411480820003865a11c1eb18229c741ce4c89882946b2792a2529a9358c7976806208004c69249101480001e0a00a80c02885c42a5246405c818c19331823fa1a44083c754739642de484cc4606580b800, 0x1c60fc75aa420c18c392980622d4000150191fec6c9e96894c86c6a5b62380000f050054062df8ff635180c18c12d2bba1a38f5e661a9e48a8a0414cc1d8a3c41000006208410001c32d08e0f58fc20910c518fe66536a20, 0x1021b20286c000030140150321796f9404db1fd418a961c7887281b8e8164a18e307ea9031a9806251c392b55ea23d5317125ab61018fb0de1107e8b70001100e1250880000e8a111e23c0000c0bcb7ca08ec12a3940da70, 0x460b7c4125211c1b0360000d847ec606c0000a00c80c02a2d56f9404da949180b73c29c13b92612a46ca20e825e71d5a8ad0689e08a86c0db0009f2bc1ae3586386c0001b4220d71ac31c368000bc0653b926288ad54107a, 0x98c71d6acb39c75e12057c9135f92cab31ae00007d909a132d2ca639131951b8df0008cd291411bb31a60235495340e40d70000540600fb209b532aaf8f294d1b8fe9129092ca6f99738c6e8b500047ec60820000300b814, 0x108210005904a42124c08400006c1faa457039471a1e5069ec318554f8a60a382f19c73983a0725a68d7aab95b0771612a64f09b101a6d32f28c420840000540600fb209b519a528ff6345ac664404cc6b8df49894d1ac65, 0x4af380420000180541400f0bc0500b8d75508cd0cc8948b3196a9c72824bc742469148dd292ab8cd6413688249938d394e09d695cdba279b43940da7007e38d418b1548788420630b30014c2bc57a51c7eab52ee21000003, 0x3c4395d7059286b2c9689319a2696c28211880d7a997800af15e8fd0b200119a8e98d30130a4a9d67207000001e0a00a80c028a2919a520d805c6baab442865544668e922523245915318e3ad5966212bed7caf163549261, 0x162a90f10635300c4a387256a770bbac22782100002801803ebea8ab209b51994138f32e59a5945b22651a45af95e2c6a920b23a40000c0327682c9e14e01493b9264f6a0010ad83e4164000192824bc7426d104a0c548b1, 0xd805c91466458164704539868682c80001871e59a6945b636434a35256402c8590000a00600f0bc2080a2520d805d455904da210914664583807412f28271c74cb349894d16a249c728e7585936f3687281b4e00fc71a83, 0x7ee128000097981b00000c0500540786c0b23064cc6044286a3fd8d41e9a6bc9c753c7fa61a45447242719c84793ac2c80001e0a00a80c02e051290840b327a5a08e49871d55aa8987199118e00b20000600f0502100a252, 0x7e38d520630baa60189470e4ad57a88f54c224ee17125a775612865b0642031fd83c1bcb5896864cf40684a0000302f1da0320a123245924488f0a700a49dd4387a24c9ed6ca88288440250451a8ad43618d300a08e09cc, 0x7dc7c84200012626a032820b60000600f02e165362b2180050254c34b520e4b234094000140150327682f0650189b1590c04d491922a8e92520d1812294b5dd16d8d8fe16d542684c88f2334eb446129418a93c43940d943, 0xb1b520f0d781c0a7874800018055590c046d19955a349a09cc5d9bf1c0001418a93c43940d8551c60fd3e2a40c6a60189470e4ad48f0f425ab40b49c37f8238000193b40317c0e74612942d92d500b2d6c1d0760148bc27b, 0x707c59e8380000642f00c506788548e503638c1faa40c6a60a3ab50621c84792d0b632cf89787dc32c0002801e0300a84a02e16536589564301354c34349692f2dd8cf36873af8109228cb2361312ae33004302aae3f88e, 0x558b0561b6a07203446bd758cb1c4e044190ec0220000380cc64000066320198000500540c85e4d4a39365895062a4f10e50365501f8e354818d4c03128e1c95a88f54c224969dd196218378449b4b182eac11b46b5f6088, 0x510a00a20451a92966d2d856a63516d785967d4f9282b1b1b23f86c382600e63f70700001906c0d80003644b1da1b00002802a178ed00c0329b060246b12785380524ee2e43d1261489ec8da802881156c2b503c63541402, 0x54818c2ea9806251c392b55ea23d530893b8650b892d3bab09432d832101a0f06f2d625a1933d01a1100005e0320300a9da05005c2ca6cb12301350140943a52324551ca781c1e14e01482227750e1e89327b5b28c091084, 0x2e24b4eeac250c16e1916b0700002f0193c29c13b87a24d008a228256a128000283b40640626a0c936891466088785380524ee4993da80042b60f9044000064ed05e0ca0313626a46129516ab25062a4f10e503650c1f8e3, 0x7923642500019834d4a0440000a00a80f0bc0640606502e165360c04d40501c0e825e504e386448e2626d0044b4b5671a684c93442204a5062a4589e21ca06dd714307e38d7e2a40c6a60189470e4ad57a88f20ca98449dc, 0x5b0c24681fd32094a1dccc82a36cee8672403204e44f1601b8b59ab72e22c000096ec320001fd320f95f913a138002664674d0264000d02b08ddf2c531327cceeb947e01b82d80019432419cd8066000173b27845acdf432, 0xc668c9587b39e0585307452a340c58cc308b697411da7e39816979a825d18e1475b0c76a10181a24b8f61a158416e660993bb1984e1fd3201b8b5c150ce58445b89030000174c99b4ba0458d29e23907c8f72bac016d179, 0x548109050a325c0583a27e1a6b697411d1ee398aeb1c0306803d05c0b629c0c0000133d02d8004711840d8e528c38d7aacd0300600002e4713264d22248f14815c57219201109029b44780d8e507e18871aa45189e417b26, 0x1ca38d9302b48e8e230a228ae73c1faa40c629878b003461d0c5c5293484c391022183e4680445d04793c87705a51d7792e584b35680f72baa548e97963a3993526c3bb36a6c04a0663b80c0180000b8f31a35de24468035, 0x181780c80f05005c2ca6c180ac81c237b129a9418a93c43940d83f1c6a9031a9806251c392b511e224969dd19621a6d25a98722ca08185680ac000f60300600002b471185114804420626645346e0600002e08206c3102f, 0x46021252cda45a96a458170000a00a85e3b40640600f02e165360c05640e11ba5302894ac4a6a93c0acf0a700a49dd4387a24c9ed6c91b510a00a20451a8b615a81e322a081a40502c099b683911a0866d4c34b405000015, 0x4de1e1398bb372ea41800019e2e816800012d301580001803d169224a894d1bc669168b11225a9c131d25026000288508cf03a2943b03007ea90318165dabeecc8430420000780c0500540b8594d89a8602b2b120e11b814, 0x6a0000e32f6663181a8000ca0640600f3942244d2f0118b5c1892d50a0843c0a750e079522b50688c1590c00449bc168309a28d02bc8367c1f819800032768078651344b540286112bc0462d70624c16c9b850a0845382d, 0x4d83015923094a0980b9ca134bc04488c5ae0c49827b3e4a1c0f2a41583d49b2b506805896a85042b2d16922b12260020229b41917c03e32a982692688cc444158339869154718d906a7a0d07e5403682883506600001835, 0x3e409819a5a3ea3aa45add8cf199322552220ac138351840e26883933cb55ff8a42c50a1ea2ac04e000171c60720000a80c01e7687acac0040882b8126b4f7c1c038000070aa838000025e3835000054328193b40301426a, 0x7ea9031ab85069ec2aa7c530338e729a6600242c009000025be809000054329da01e0a0060194d8ac86026a02e3d44c004044b25181223952944489a5e08b56b92d118a15402cb03c0c410aa4152a1c9813614e2b14427b, 0x4f6b615a84508c0d0c68166d41441980002a030ed05e0323d6564b40040881f85454818c0b2b6612b64718522a8a1d4c35506251c392b511e311a58e2294be80498831c2220db022da024000095f41ac0480003639471a1e, 0x382f5418a93c43940d95426e0fc2a3550380000a80c0323007a8020440245381b0669dd5112626c29029280288d5d5a8c703872415bd794a3600e0000060700e0000385480e0000bc7680c8a70361d53baa224c14940144, 0x121926d2640bb346759940568f2410af067078441f16dccf4378090000544c004004580359231f427c19800144570158000183d65a28e47802675a270120000a80c032300750171eb2d04c004044375302d599336a5c4c3, 0x3926355201667ada81a838478a3a5b0e82346d81503c84c024000f60780f0000159c133d0fa498cc0e00021b03a0381a8000180a0ed05e07ea903181656cc256c8e30a4a60a3ab51144b553287062a0c7acb44d8ac935022, 0x1805c7a8279689b2c4a6a03938c4b8092820f9474da478992758090000a00a85e3b40640626c1809a80b8f504f2d2c481c12e91671a681d52281100914e06c3aa775442e5439260a41f9401444f6b65432d856a11423034]
private def c_0_4 : List Nat := [0x9152ac322604955f4c0cc09c08ee332ab8ff636a457853d5ec0e00001803c1401502e3d413cb44d9625590c04d4260020094349692f2dd8cf36a454ab0c839d7c24646c606332ab11d1fcf0d8da90382bc29e01200014015, 0x185f0208000185941a80005564015000272a4aba575aee84228c5e46e0a80000c56409c0001501805c7a8980089b1350c056409e5a00946e072618975aa0240000c01e0a00aa6c56494d2a4b4b129a84c0044b497a6d4c7, 0x3c29c0292770f44993d94408aad4c02827ee108002ab0fa9181612f5062a40c1e21ca06c968421c610c222b528e0600005e5301100001928810c000050841080007308410800042086d842100000e1582180000e12c21000, 0x5638c1faa40c60582206028e0c55aaf532860819b6606c1242883600076a0a8510000a01b0360001f5230183c29c02127708c1282184b03000032b070960000284a094000171c20940000c92608c0002f1da032aac978e8, 0x240005e0fc0d800032b9c0ce000ed06c0c400032c410ba000ed44b0b80001401a03400032ba30b60000c8450ae000ed2d90ac000ed27b0aa0002f0b90a200014015b12124000110400116a9419a4105418a93c43940d943, 0x6a106692404c934675a3c90513d12d8d4d20601b0520241540d057024000061560340013604904e785380524ee145438460aa1588da8850010c2ba8656a078db1d454816c3f0880341702e8620ce048951780781b005b47, 0x30e505c0000656c05b0000a18a051000785380424ee11825043096124000158e80f00007d058504094cc46e09c08820008b55202ec9c60601b00001e9300c0000fa918438110400116a8bf0585053626a01209c154da, 0xd528d2c86c152784292770f44993d94408aad5411c91af2255598048cfdc22800050178324da2824bc740e50369c07183f5062c5521e20c6a60a383156a1c8ee1775844f0360000b81740b8670000302e85d000384c385d, 0x91552d371e39ca6043700002a03c1400c1eb2d060a8a0549b66d259272a4ac6d7813001022a8e53c8cd22d4b91278d171819581140001505003c2f1da0320307acb4182a2815139130010012c91d04bca08645ab3266d4e3, 0x1823d4010b7392785382b54ee4984506f00003c062334a493137a4a9c12fd30a378ccac955aec8ca1140002801803c7acb4182a289ca92b1b5e01526d9b496422a4c0dca38a0cc95e892abe4bf48a0a80001513001122233, 0xfe222100420000540602801e05c7a898008b54321410120aa5a0c1514949198459c61bc6baab43319839a424af228228000193825fa6148c8de3348a0e61cc000050e61cc002154452162f4654b69025f87300005406019, 0x55c4bc742c9084b7ce4c6556a900454bf25aa2449c8a7ec8e4b4c660840000a80c0bc03ced24c1eb2b129898008b54a0802044b2644a46481194212831527887281b05638c1f85854818d4c147062ad5b62a60d663819b3c, 0x50ca905f1364f6b659d9b25da2ac8d06f01c0380000e0466ba1100e000038120230000750d82e01d0881282398c0380000704a094000053da1bc0008a1124b5410932d2fd83200002a030a08f51300116accf4792d26b253, 0x5003c0a865032178061da02e024150f596830545098008008112c91d04bca0ad508b35a67a4c4a698671ab20848652dc7f8cb229202398cc1915aad75040d0e489a5e00597e92d118a153baa21662d05428003c0c49807e, 0x142284492d50424c668755b0ae9018a905ebd4cb8fb96635e448b51fc49ebc26f4732ad4f3109ad3406e9c80140000a8280ca064060f596850136c7fb1aa295aad75047244d2f0966232bc031260a785229b16402805000, 0x9c60c4a3abf0721c95a88f3d0225a59d52ea0080000c02a0a0070170120a87acb4182a284c0048fe5000524648b22a6325b4ae8cea5ce53c66040500002a1780c9da01803c1447fb1a05c7acb40125000702a182a284c004, 0x82038001da82e0280001501e0a02f00c0320240b8f5130010010225932d1450c1054038052ab5be8642d4b3b212aa4498148c916454c697495d19d4b22e5bcf18e50369c2318e307e15141a6154878a330632a89414c355, 0x2400007a6f048000062300460025a48a4e32aa72a2e4dd2b0090000fa9184381117e0b0a08129988dc138368ca2a81e0495062a4f10e503650c7183f54818c22147062ad57aaa61142242897125a16c3386c32e80c0100a, 0x30f90420000309103900003cf00360000307f02e00008c0d0020540002f07a04a0000892f1d00497899b3be1482a91a614fc4090000fa044978e848c038092f133677c29055234c29f880e00004811cb39548b4124ac, 0x86040908701c0f45f92f1d0785380520929dd4384604a1544a11b50010c2b91aa9016d5a81e5040d13c1150552241712706c0e565842812648c704506a1042a3f702007db08340001961f0540000445f92f778ef4a5045, 0x54818c22147062ad57a88a11277096ac20cf2d00102e13625022d4818a0480000c08a114000e528e0c5522418fc594be06933e11423b116c8fe80f845000204de33408e0002384508a001b22539a260c26b6308a00008820, 0x4d8abd56c6608e00007a4b08a00007a590680000881206808e59caa45a092560120000484380e07a0465a48a05c96d174e59589b81a0000240b0a080e07a21d364cc022080022d517e6041a2831527887281b1c650c1f858, 0x5e266cef8520aa469853f10a8002c6d48af01340009b15d224248000240381e87d022080022d505850411cb39128b45702406932c22c6508e214792ad9a49982380001c08e449410580f41a4cb08a090570119668b41c812, 0x9680382486c128080020bf05850497a830ae7853806f1681188a1010daee0a50031ac2d8018000061cc018001428e918907210e14398001c21e43780002a2b43600001c0f43e8110400116a9414d8998794d20b4000978e8, 0x2829ad044da9d6988080000232b02a00e09211c0903d0fa0b0a092f1d12241a4da9961163285a998ab4792af8cc008208033c414854aa21ca06c368e307e0415206308851c18bf66c007c01800018b38368000fa3c808847, 0x50bc82a00001c1244a01108f2d00907d0400116a82c2832b0c084d0a938c01a42021331568f28cc0a82d2b50c8a084d2f00060000c88c0c80004480e0924bc740643861680001108f2d0070490d80481e87d0400116a82c, 0x2491023cb40922500182497e9ba5598109a0b060cd202000c0000e0fa049220030492fca08184953581600001c1244a58d02211e5a01207a1f4100045aa0b0a080345cba4344b39123c91c86a4b6abc6fce395615001800, 0x5003c2a0540003d8f505400076a210530007681782f0000a1878470000304a82c00000c1201103135a65a4a1252ed19cc697e9140900001d182338920213680880001814c0800005003d0d00e00050408820008b543e80e, 0xe5d8f210404a6b252466a3a6324507a1241a0949132fc1182c93c3940da7008e8b87183f05ea0c5baa43c40d42081a0c61c80b04423cad8a392d56abd4cb9f12ee0282985403a1680e8003b510c2d00003a6cc0e800, 0x15e2bb8540000a08b85300008c138821ca06d380e307e0bc2c2835487883184428e0c55aaf554c228449772e24b42e1d50b6174cbc040a61acb40540b4cf00680d0000300680d0001961805a0001784b05400076a0f853, 0x7e0bd41aa254878831816088ad8a383156abd43908a3b8144bb9e825ab08cb80a2c41682e0dc20058dce8b6014000ed43c0b8000142e30b40000a8285501600000304e0d07902307327244a2d625198068531296342a00d, 0x9968d4068000072ec7901203a8d529cc653c09d22233069326a580d0532292bce5015634f185493826e32aaf59e14e754eb3028f0104e30b40340000c2841680000c45414c0000312918c5505809214d1e03c1ca06d380e3, 0x9161725282345d278068004d609d29a5445b2785eaea0b80000629f0a00000180d02536a5d4cb4d48d5298859169480ec9c45a13e5304f0008b5350854a430d4d8a72a00fc282a409e13c0002345d2980e8000072ec06cba, 0xaef6344a0aa0b119c340af0b80000180d9989ac2826a94a08c4da2e09e2525a05cb1a1a2bccd253c9a13206bb2b340278000186743580001888c3400002b1e42e0000188a42780002403427a6b0a00f413a6a46e95129cc9, 0xa96344a2ab1542b82c4675ba5bd1e2648cc92675c8a0d0678e9a2d958424048410ba4b421ab5504129ff85800000c06ccc4d6140094c391613d1685c45c1ae33add15e89e750682132ae552710b8000142110d600116cb4, 0x9d61a0104ac302170000152661600000301b3300926b0a00f5354b899217122a9e0b1294278231360a44a04d0d934a3386d0d00825618109e0000ad830da000019e4478992758680412b0c086c00000d3583d48aa7923050, 0x5ea0d511095487886f063492110189470e4ad57a91e3e2650969900de1cc9413f81a11c0000c35e1cc001da83c1bc000158d81b00000309f2e922849128036664da4d421d2205099604a48548046076530478ce160fca62, 0x1b3326d26a02411e4581d986142532e90d719d312669d21a084caa9569c42c0000060366604f9b49a8428509972e809245092252c685caee11e3386c0b07e5312669d71943419e3a611644cdf1000747281b4e12b07183f, 0x9d21a267ceb5d28c87fc908ca2a8398743c2a6c538e52860fc71aa40c61842203128e1c95aaf523ca984485125a6404803b0bcdc5a00710760002f0830bc0001414f0e80001410b0e6000060f50d8000060d50b80000184f, 0xaa6541dbee03a000060660760000629103a0000a82809c048000030240366604f9b49a823cc39160742c22d9661681dcd29bc1a00680000613c06ccc9b49a8090479160742c22d966170364d910a14043ccb9749893322b, 0x808c1d84e30278c23d8d0a8a7aa5d7b09ebd1365950b00004388546413c004ac956091374e509c0000e8200092cc1189b076252a41819592a255a6e08e0000902345c0ee5a03b000030cb03b0000497c0e70d81700e852, 0x51c17aca8610cc1780002802a065365894d49a2334d055689d3248b9b40c073af85042395a9e14e0a98451260cc000068129a519d300aa0da184004518bc8d82f0000069793708710b3011954b0b40000189b1280340e820, 0xe20000681d0460ec2709b1292d023812040011300bf9ad345250680da000340614eea88182705041195a88a0d00000614c0d00000180d0240741183b09c9582c4c04b026c4a020008604f185a91411ec685453d2d13601c, 0x4c02fc2d05e0a01b40c0610d099a75c650e2a0c549e203656c1faa40c617c0b0740c0160000195ee1d00000f0be17c0000308e26c4a58d0a8a780e8239680497c0e73c29c02927750e1181285508615d5a8710e200006186, 0xc60582206006251d5aaf554c224ee1942e27456103350c12c1a8413041a57cb6635802c0f85e01600032c270bc0001186f0287c42d04b096000061c90b40000180d0240741183b09c9582c4c01362501000430278e5a047, 0x53c1392b05891738ce42459d73441ea66016785380524ee1182aa8008615c2dab50342742d00b00000c4dc6501a11c4a58d0a8a792283d4da21d1a81203a08c1d84e4ad2d0100044c02fd418a93c43940d82b28638c1faa4, 0x86ad5410520aa15c8d81e0246541284703a080022605f039e45cac4ad38c0d2ab092600250ea31afa9fb837586d840f800006252c685453d65522a669131942281a00000c06847024074100044c0be01189b076252c6854, 0x5562a824867b223a9228879153196e83847806800047024074100044c08b4354b40660000681203a080022609a538d29a5604f2a92e82b00002c06847024074100044c07840fa2d9681aa6925354607c000033c29dd38046, 0x6e0ac004838a12ea5c8454da95815cc331a0ac004d94da0ae6b8b808a00244c514200ac000655ae07c000030160342381203a0800226003ea0c549e21ca06c7183f54818c2203128e1c95a91e1124b4158339172b00d256, 0x9c69492b08595697c0d0000060340901d0400113001a9a33597c48b958958c0ce33909926329e9069111e04f09a9a804a681281041c2ab15d2282e92d50010c2dab503e19142a82094078189300562f82abf732ab0e0b361, 0x1e6e01680001e0b41580001a0480581d0340925525608e0800226045a0ce6901803935842a52038000068120160740d02495495a44847031359290854d89a80e02704c0980000d08e0480e8200089800d4d60568b419cd2, 0x503c00e00004c1840e00d02402c0e81a0492a92b48912411c100044c02fd3600904e0d42e92d50010d65a860b6ad40f86450aa08189300420c143a9b0aa1583c4d15100ac2102d4687501c4830c41f8048000cae941c000, 0x1808811000018b2416800018624158000073194f04f03e0840002854007c000260c20340900b03a068124aa4ad2257c0e701221c280854cc8da3281c5062a4f10e503638c1faa40c6110189470e4ad48f08925a19c04800, 0x120000ecb4020048124aa4ad224070475f039c4385010a919332368ca071418a92267887281b28638c1faa40c617c2203128e1c95aaf53d0a98ee0512e2b094305b3f00841581405a089d63700700500002801e5f81c000, 0x1d802c0000d024074100044c011c0480b0768b419cb49a40e8795904da0240000901b21a4c8f24da0f413a370160000180d03a0800200b03409244caa302098308099680513625e4d009e4523648d198332ab4682514f04d, 0x932a78550291288b6c6d7905a0001081c0080980001c040084000090240f80900003808d16cb303a0000480b01a0503605c0349c02907c0aa4a80e01c000030f781c0000314781a0000240596c0280000480b31e03400009, 0x48c0b66329e97421c1383346607c11c9c0a96354900a0140000900301202e6354b9740d043a9e9760a64501f4ae02a729e34900082e0200086040f80002400d4f4bb8ce3064c8aa05225116d8daf20cc0000346e916338c1, 0x9763c824aaf02b1986ea529c607e4e2489580a40d03c050054000284500a00000c0520a40022d1d85b0a08f51aaa3cf0a704ee2c82028724ca208a2cb4ceebd5e14a57c0a40002345b2700f80002b1e80a80000604a5da45, 0x30028050000140380500001c24007000065ac83a0000240582000837644a0d04938c16800018b6c14800012028118399120900aa5549f19a7182902a0000622c052000068120160240180a07a08e4483497536812039, 0x280565d8f20141244a2554a60a64f0200083741682c45c3940da7009c38c1f82f50643d24181548788014e3055520f18630be0d4208240dc058224bf61851cac26e2b6bfd5aaf50e1540f898218af4c1d01300a131b1802, 0x340080001200602c0480a9763c80a80291249c170244720a4104ab0089206ece30040000900301202e5d8f2014124012af8ca0544a02c0a69c00d4b445c898272489c60900c06e97f341372399140080001201a00c05809, 0x9cb2fcc0d4b3c60140000401202c0e00207a9b042849129635348054a43c92ace39169452401f95601c000120080240581c02319e7186b4912b00280004c0246e8040000480180b0132ec05049129634014671820cc14269, 0xaf61344a09b0e72ccf0a9b14e2a41f82f1caa90718630be110189470e50315a91e54c770289f725a5c56118c50c01c1583802edc01100200076a088070000480e0260420081e8494d89ac4a0859b5635348054a401c12258, 0x968014028000380080206a45d2cc028000040140100003802c048049c69225601d9692ad172719540140001201202c130210060700681400a008070240222480c4da974ace4b26a4b09144385010a54e72a52490606bfcc0, 0x6401803000010018502c013c3bc030000cae780980001800400800032350070005062a4f10e503638c1faa40c6110189470e4ad48f08925a19c050000080080900300b22d2124498d2e11f4eb4c4b4554cd000e0000e01d, 0x5101580703996722d1f4eb4e40041a8060b2710008000186a00300003802c0480300b22d22c899589200527050e7853b846086ad41b0b20a41554005b084a205200700204c0307e010004001da8980200000f00c018000f6, 0x4af3ad492641820180000201201c438390029b1340278cc9540080000a0701082600600a5618191630400cc653c8f11984d8c60040000503802c048040040340a4ac490028f0a774e011821ab55041482aa800b6108fda87, 0x94fddf4ac306ed840080000e0040348a0020000e02104c00c0201200a00a561819160185709409aa7922a3e07a49c174eb0682166d2ad4c40180000503808413003024010014ac30322e44a4548d3194f4ba10e5bd1e04d, 0x8008090039172b0c080710e0041189b9692284a04d53c9151f03d9d696d1e4b897e95c0080000a070058090280340180795892245cb30035de5a58d0720284a1e14e014824a7708c0942a91b08615cfd81e56a600c6a82, 0x4e53412a8274d92ed22a3c98c004000050380240580102400c0200210e13a452484bc9ba5dcc09c08f0068000020300c00c0000040901101800000824010000030120072ec03800002008090920213680300000a0981081c, 0x10008070048f800800010004064d00020000300302401400ad1002000038020029080400000800e6300400001c00a440080000e0080160040200c0120480100310e03411caa912920051e14e09dc2304356aa08184eb]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 746529 850592 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2437 81 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 850592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
