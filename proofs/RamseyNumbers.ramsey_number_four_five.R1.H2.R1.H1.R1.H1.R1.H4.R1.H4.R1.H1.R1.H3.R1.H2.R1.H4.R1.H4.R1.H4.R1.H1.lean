import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 511344) = true := by decide
private def ptags_0 : List Nat := [0x5b24b0006b04b0005b04b0003b04b, 0x494710003d47100007d64b0007b64b, 0x498710004d671000496710004d4710, 0x49e710004dc7100049c710004d8710, 0x5e271000560710004e0710004a0710, 0x526710005e4710005a471000524710, 0x554810005aa710005e671000566710, 0x558810005188100051681000594810, 0x51c8100059a8100039a81000598810, 0x560810005208100051e8100059c810, 0x5a481000524810005e2810005a0810, 0x5e68100056681000526810005e4810, 0x5e29100049a91000498910005aa810, 0x56691000526910005a491000524910, 0x51aa10004daa100049aa10005e6910, 0x526a1000524a100051ea100049ea10, 0x520b100051cb10004dcb100049cb10, 0x520c100051ec1000526b1000524b10, 0x49cd1000526c1000524c10005a0c10, 0x5a0d1000560d1000520d100059cd10, 0x55ee100051ee1000526d1000524d10, 0x524f1000526e10005a4e1000524e10, 0x5270100052501000526f10005a4f10, 0x55661800594618005e9310005e9210, 0x5a2618005626180059c618004d8618, 0x5e4618005a461800524618005e2618, 0x5e8618005e66180056661800526618, 0x5d8818005d481800594818005aa618, 0x562818005dc818005da8180055a818, 0x5a481800524818005e2818005a2818, 0x5e68180056681800526818005e4818, 0x5d691800556918005d491800594918, 0x59a9180039a918005d891800558918, 0x562918005dc9180059c918005da918, 0x5a491800524918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x55ea180055aa18005aa918005e8918, 0x5e6a1800566a18005e4a18005a4a18, 0x566b18005e4b18005a0b18005aaa18, 0x5e4c18005a4c18005a0c18005e6b18, 0x49cd18005aac18005e6c1800566c18, 0x5e6d18005e4d18005a4d180059cd18, 0x5e6e1800566e18005e4e18005a4e18, 0x5a5018005e6f18005e4f18005a4f18, 0x5e9218005ab118005e7018005e5018, 0x45c5200045852000456520005e9318, 0x5a252000562520004605200045e520, 0x526520005e452000524520005e2520, 0x4d8720004987200045872000456720, 0x4e07200049e7200049c7200049a720, 0x524720005e2720005a272000562720, 0x418920005e8720005e6720005e4720, 0x5e2920005a2920005629200039a920, 0x5e2a20005e692000566920005e4920, 0x49cb200045cb20005e6a20005e4a20, 0x5e2b20004e0b20004a0b20004dcb20, 0x4e0c20004a0c20004dec200049ec20, 0x4dcd20005e6c20005e4c20005e2c20, 0x5e6d20005e4d20005e2d20004e0d20, 0x5e2f20005e6e20005e4e20005e2e20, 0x5e5020005e3020005e6f20005e4f20, 0x5e9320005e9220005ab120005e7020, 0x594628005546280051462800354628, 0x5626280051c6280059862800516628, 0x5a462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x51a8280051882800514828005e8628, 0x5e2828005a28280056282800520828, 0x526828005e4828005a482800524828, 0x59aa28005e8828005e682800566828, 0x562b280045cb28005a2a2800562a28, 0x562c28005a0c2800560c2800520c28, 0x5a0d2800520d280059cd28005a2c28, 0x5a2f2800562f28005a2e2800562e28, 0x5e9228005ab128005a302800563028, 0x4d673000496730004d4730005e9328, 0x49e7300049a730004d873000498730, 0x5e2730005a273000562730004a0730, 0x526730005e4730005a473000524730, 0x51aa300049aa30005e673000566730, 0x5a4a3000524a300051ea300055aa30, 0x55cb300051cb3000566a3000526a30, 0x5a4b3000524b3000520b30004e0b30, 0x5a4c3000524c3000566b3000526b30, 0x524d30004dcd3000566c3000526c30, 0x524e3000566d3000526d30005a4d30, 0x524f3000566e3000526e30005a4e30, 0x52503000566f3000526f30005a4f30, 0x5ab1300056703000527030005a5030, 0x59aa38004daa38005e9330005e9230, 0x566a38005a4a38005a2a3800562a38, 0x4a0b3800460b380049cb380045cb38, 0x4a0c38005a2b3800562b38004e0b38, 0x566c38005a4c38005a2c3800562c38, 0x5a4d38005a2d3800562d38004e0d38, 0x5a2e3800562e380049ee3800566d38, 0x5a4f38005a2f3800562f38005a4e38, 0x5a5038005a30380056303800566f38, 0x5e9338005e9238005ab13800567038, 0x562a40005daa400059aa400055aa40, 0x562b40005e8a40005e2a40005a2a40, 0x59ec40005e8b40005e2b40005a2b40, 0x5a2c4000562c40005a0c40005dec40, 0x5e0d40005dcd40005e8c40005e2c40, 0x562e40005e2d40005a2d4000562d40, 0x562f40005e4e40005e2e40005a2e40, 0x5a304000563040005e2f40005a2f40, 0x5e9340005e9240005ab140005e3040, 0x59ea480055ea480059aa480055aa48, 0x5e6a4800566a48005e4a48005a4a48, 0x560b480059cb480055cb48005aaa48, 0x5e6b4800566b48005e4b48005a4b48, 0x5a0c4800560c48004a0c480055ec48, 0x5e6c4800566c48005e4c48005a4c48, 0x4e0d48004a0d480059cd480055cd48, 0x566d48005e4d48005a4d4800560d48, 0x5e4e48005a4e480059ee48005e6d48, 0x566f48005e4f48005a4f4800566e48, 0x5e704800567048005e5048005a5048, 0x562d50005e9348005e9248005ab148, 0x5a4d5000524d50005e2d50005a2d50, 0x5e6d5000566d5000526d50005e4d50, 0x5a2f5000562f50005aad50005e8d50, 0x5e4f50005a4f5000524f50005e2f50, 0x5e8f50005e6f5000566f5000526f50, 0x5e9350005e9250005ab150005aaf50, 0x524e58005e2e58005a2e5800562e58, 0x566e5800526e58005e4e58005a4e58, 0x563058005aae58005e8e58005e6e58, 0x5a505800525058005e3058005a3058, 0x5e70580056705800527058005e5058, 0x5e9358005e9258005ab158005ab058, 0x524f60005e2f60005a2f6000562f60, 0x566f6000526f60005e4f60005a4f60, 0x563060005aaf60005e8f60005e6f60, 0x5a506000525060005e3060005a3060, 0x5e70600056706000527060005e5060, 0x5e9360005e9260005ab160005ab060, 0x524e68005e2e68005a2e6800562e68, 0x566e6800526e68005e4e68005a4e68, 0x5a306800563068005aae68005e6e68, 0x5e5068005a506800525068005e3068, 0x5ab068005e70680056706800527068, 0x562f70005e9368005e9268005ab168, 0x5a4f7000524f70005e2f70005a2f70, 0x5e6f7000566f7000526f70005e4f70, 0x5e9370005e9270005ab170005aaf70, 0x5ab180005e9378005e9278005ab178, 0x910620108906201005e9380005e9280, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0x9c46201094462010b9462010a146201, 0x91882010ac8620109c862010a446201, 0xb9882010b1882010a9882010a188201, 0xbd882010bd482010b4c82010ac88201, 0xbd4a2010a44a20109c4a2010944a201, 0xa44c20109c4c2010944c2010bd8a201, 0xac8830109ca22010bd8c2010bd4c201, 0xbd483010b5083010ad083010b4c8301, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd4a3010b4ca3010ac8a301, 0x9c8e3010a44e30109c4e3010944e301, 0xb50e3010ad0e3010b4ce3010ac8e301, 0x920c40109ca23010bd8e3010bd4e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010ad0c4010b4cc4010ba0c401, 0xb4d04010ac9040109c904010bd8c401, 0x924e5010bd904010bd504010ad10401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd8e5010bd4e5010b50e5010ba4e501, 0xbd925010bd5250109c925010a452501, 0x9a506010925060108a5060109ca2501, 0x94506010ba506010aa506010a250601, 0x9c526010945260109c9060109c50601, 0xbd926010bd526010ac926010a452601, 0x9a507010925070108a5070109ca2601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac9070109c907010a450701, 0xbd907010bd507010b5107010ad10701, 0xad127010ac9270109c9270109c52701, 0x9ca27010bd927010bd527010b512701, 0xac9280109c9280109c5280109452801, 0x9ca28010bd928010bd528010b4d2801, 0x7308311062c831105a8831109ca2901, 0x6aca311062ca3110728a3110628a311, 0x8c1431108b1431108ad43110838a311, 0xb3d64110b35641108c1c31108b58311, 0xbb1651109414511092d45110ab58411, 0xbad461108ad46110bc1e51109356511, 0x8c146110bb946110bb1461108b14611, 0xbb566110bb1661106b166110bc14611, 0x8b986110bb5861108b586110bbd6611, 0xbc1c6110bbda61108bda6110bb98611, 0x92d4419062d44190bc1e61108c1e611, 0xa31441909b14419093144190a2d4419, 0x93164190a41441909c1441909394419, 0xa35641909b564190a31641909b16419, 0xa35841909b58419093584190a3d6419, 0xa41c419093da41909b9841909398419, 0x730e519062ce51909c1e4190941e419, 0x9b145190931451907314519062d4519, 0xa3147190a2d4719062d471909394519, 0xa3d67190a31671906b167190a414719, 0x9c1e7190b5187190a3987190a358719, 0x62d0621072906210629062105a90621, 0xab946210ab146210b2d46210aad4621, 0xab566210b3166210b4146210ac14621, 0xb41c6210abda6210b3986210ab98621, 0xb2d48210aad4821092d4821062d4821, 0xb31482109b148210931482107314821, 0x6b168210b39482109b9482109394821, 0xb3168210ab1682109b1682109316821, 0xabd682109bd6821093d682109b56821, 0x93988210ab5882109b5882109358821, 0x9bda8210b3988210ab9882109b98821, 0x9c1e8210941e82109c1c8210941c821, 0xbbd67290bb167290bb947290b41e821, 0xbc1e7290bc1c7290bb987290bb58729, 0xab949290b314929093149290b2d4929, 0xb4149290ac14929094149290b394929, 0x9b58929093569290b31692909316929, 0xac1c9290abda9290b3989290ab98929, 0x62d2831062928310b41e92909c1e929, 0x7314831062d483107ad283106ad2831, 0x8b1493108ad493106b1683108394831, 0x8c14931083949310b3149310ab14931, 0x8bd69310b3569310ab569310b414931, 0xb3989310ab9893108b589310b3d6931, 0x5a928390b41e93108c1e93108bda931, 0x6b1283907ad2839062d283906292839, 0xb3148390ab1483907314839062d4839, 0xb4148390ac148390b3948390ab94839, 0xb3568390ab568390b3168390ab16839, 0xab988390ab588390b3d68390abd6839, 0xac1e8390ac1c8390abda8390b398839, 0xa3949390a3149390a2d49390b41e839, 0xa3989390a3589390a3d69390a414939, 0xa2d4941092d49410a41c9390a3da939, 0x9b16941093169410941494109314941, 0x9b9894109b589410935894109bd6941, 0x51082000490820004108200039082, 0x43882000690820006108200059082, 0x648820005c0820004c08200053882, 0x6e0820006d882000650820005d082, 0x521020004a102000421020003a102, 0x439020006a102000621020005a102, 0x649020005c1020004c10200053902, 0x6e1020006d902000651020005d102, 0x532020004b202000432020003b202, 0x43a020006b202000632020005b202, 0x64a020005c2020004c20200053a02, 0x6e2020006da02000652020005d202, 0x5c3020004c30200053b0200043b02, 0x6db02000653020005d30200064b02, 0x4990a0004190a0004c3820006e302, 0x6990a0006190a0005990a0005190a, 0x5d10a0006490a0005c10a0004c10a, 0x3a98a0006e10a0006d90a0006510a, 0x5a98a0005298a0004a98a0004298a, 0x4b98a0004398a0006a98a0006298a, 0x6498a0005c18a0004c18a0005398a, 0x6e18a0006d98a0006518a0005d18a, 0x4c28a00053a8a0004ba8a00043a8a, 0x6528a0005d28a00064a8a0005c28a, 0x439920004c38a0006e28a0006da8a, 0x5c1920004c192000539920004b992, 0x6d992000651920005d19200064992, 0x53a120004ba1200043a120006e192, 0x5d21200064a120005c2120004c212, 0x4c3920006e2120006da1200065212, 0x4c29a00053a9a0004ba9a00043a9a, 0x6529a0005d29a00064a9a0005c29a, 0x43b220004c39a0006e29a0006da9a, 0x5c3220004c32200053b220004bb22, 0x6db22000653220005d32200064b22, 0x4bb2a00043b2a0004c3a20006e322, 0x64b2a0005c32a0004c32a00053b2a, 0x6e32a0006db2a0006532a0005d32a, 0xc000000040004c3b20004c3aa, 0x5c000000440000003400000024, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x564000005540000033400000224, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89400000884000008340000082c, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0x9b4000009a4000009940000092c, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xadc00000acc00000ac400000abc, 0xb1400000b0400000af400000aec, 0xbc400000bb400000b3400000b2c, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xff400000efc00000ef400000e64, 0x10140000100c0000100400000ffc, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10ac000010a4000010940000108c, 0x10e4000010d4000010bc000010b4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x1164000011540000114c00001144]
private def c_0_0 : List Nat := [0x9a8ff9e2cf93cd0527ea1e426fae094fc9fc001edbcb9f93f4001fe40314a7e0009a8f32724fb00135a6d4dc81937a714e09b200276bfe7fc0026a4d69b3358004d49ad358002274510f27d00047c8fe23cf9001351e2bc5, 0x3fb14a74a3188f400004ed3ca7a223d0200101209213a020026ccfb9a8ff9f65003f0f35f69fca000026a3cd79a0026a3ec9b33ee6b4da78a00e7f4159fef2dea21e3faff5ed21da0000107a1084f3fc004d69b50326ccfb, 0x3fd061f3237a0a0012624b8a5410004d59b13600050340aff50f20679740c003ca7a8875033fda060026a4d67fd36a804ff79b054fc4fea000026ccfba0139673cd47fd3ba784d69b5031e2d01a053f5ea21e7d6ff50ebda, 0x8bb382714e49f93c282800a090d1ead073fcf9a19220a0e001e321481b17683507000940f34473c7416833c687c880f93e68af16d22d05000942701eb9c516e734e89d288122c57a0c002723c69d0002724e69d1398004fc, 0x3c6f9a828008530cd17d0700140281bd59b136a6e4de40cfadfed0440a9421a3ca7a4ff282ceda10805f3c337e088a27507a1309124d0500108e2ca04a120028243442f41e838009def3a78508000f5682c0f3e341e771ee, 0x90e0013792c25aac64180090120e4148200094e4148200094e40c8100094c5ec7e00117e3046100094e30c6000094e3045f00117e3f2534a6002805037ab3626d505796f5102bfd9f50d200bc8a0e891fc9e688e8b219221, 0x9012064125a8bf18241cca9a5212434cc9a726231c879353363248993b33a32c9e99f19a4fcd094542d36d0c17f19e858004a896c5fd0c00122a68ca3a140d6858008c4af556903a1400129ccf99e00129ccd99a00129c87, 0x4a62ec5d8003166316c4c600094e5ecbd00131e634bd0011fa85c7f4b520286c81a1cb228798a5ac220eea910ed2f25e86526eb016b000590b5c449dd524b583b4bc97a1949b2bfa1e001298cba1c001298d4a1a0023f47f, 0x4b49f96283706ab0d70d0f5a7440eeab45bb444161128fc9c6878004b29a035d11000a356687ba20000c50c9032b393582c2251f938d0f00094c648c900094e38c7100094e384700002ee2fcc58c130e3110e200a5e63800, 0xa224e139d120011b52f88fa1eb141b8355a423c0002e056b2a878008da97c2ea895269693f50f05c0ad6183554c4b04798a032b55380362569c4478004fca98962e051ab2d6a10e11eaad5a50ea2223c0046d4be17544a93, 0x17a2f4000bd196355548bd0011b52f85d4bca4d4488fa24aa44825aa22ad28982b5860d68a18a51ab2c3dd13000b55560361789b28a0004a62f05e0008daa4d44a5f0ba23e8927e58b4401a98a586b3956112a2600287268, 0xa20408478000d61753f27358259482aa9120af15a50d05cad41aad2031440648194d74400046d526a252f85d11f4492d46e8df1c238c7c4fc979548b5120a0289d0d5c20d45eac5056a5081abd8e71d63bc798f632c00253, 0xba9f92d29319697847a894d1446881385522415a07ca24a356787ba20000c50c9558b4135aa21789b018d120009cd608182cb43d5a83706ab4a880008fc9a28890220ab04658008da97c2ea8952696847d121971f934259, 0x58d2d0002539692a4002539522f40027e8da96a3746f4bea4d44c700bb1c4478cb4bd442872a91214357083517b451622b45b44f23babd8eb1cc478004fc1f28998a192ab1682782241ed4fd14000a356787ba2600236a5f, 0xa286286493d5a0a5cd72da000a3567874a2800047c5f8c09fa40ca694f2c16c4809632a2314b217b2a6554b59692ae564ad95d2bd3b85e03344065a63a1a9783a0880ecb796f0004b29a032d1000094e574ae000a343a088, 0x680a800014054b200a00011f17e3027e5b543a8a8765321ac32ab491a9cd608370bd42a5a0c9a2c9ac0cada00062864acc5446ba8b0009772664c5100ba1793bd150009f96d2a95901d889ae05b4000450905b4b115a076, 0x5a03543a9ae504a7c892da00023d3f2da05543941c7e8fea49704c32273116450d55a0004782a4fd439418bf4a91fa3f92c52532956ccc06b33668cce9a133d49000a1d4365a18a5aea4844a920009668a85d0bc9de64814, 0x5321ac32ac191a5953985e05cad41babc96832535aa205eab4002de55a23d3f50e5b52ee4ccc393131286aa95902fc89a94a26414c51365aeafceeada000a356587ba260016f50e55a23d3f2920ecb228988a12062864ae1, 0x4aeb400c93e4e60a80029911f45556a8c51b4503a13e58ca895a2951ac3580008f0554543b2990cb23556a8c05ea368a0743184f966a7305c0bc0048d53262864aa20e86b92bad005e4f93982f00023d6f2ad5b545415076, 0x97d306868d6590aa54911317e4b161ae04a84581aa6e54c060150004a7301490004a72fc6b00005543847a7e5241d9645143143256807535ca08892c353e3541780055aa3047d150541d94c86591a0bc6b18a192a883a1ae, 0x9552d255cac95b2ba57a7703298c3a0880c6ad81780011f17e302ad5180aa40ca694f2c2404b19652a2314a917b2d6554b49572b256cae95e9880ca630e822031ab605400156a8c11e9f81550e05f2ee4ccbc98730a4c4c4, 0xa1c4e14c8764c43d864a7d51a2cc5e8004a63d87b0005389f031a620000bd3f08f3143249b2970e86b93c2d00eca0d3e0bf17a0013f28da281d03b2cb50644c4780090329a53cb0512b62404b196517e544a98c02f65ac62, 0x2709887b0c94faa34598bd00117e3002f0549f85ec628c719232c6692e9d13788f206a3160c6c0d29585f4698d623c0045f8c02f63102f0549f93a26f206b04b31064dc98c478c90324f53308f0014380d2684c6000178bd, 0x4ee9b92ac8b05a302462944ca40c4780011f2ee4cc9805e9f8154c298330e624bc97c3594926f2582f4452a9a1d44032ab70f82d57025605a2f92a2890009f81508f9760be6149993130661cc49792f86b2924de4b141d0e, 0x538954004778f11e86b00016a9d034ac14e65945e8cb8fca6488030572300002834bd43931a9905a0c1650bd0000bc1527e11f2ee4ccbc98730a4c4be9893046b2924df2089648590f2205e865114aa55bd0ea20a254601a, 0x4bc3340ba5405e0013f02a05e23e36a5a8dd1bd2fa934c31c23e4711811cd2ac7519640a3f0d65320b5705131924d94e02a0000bc47a938da0a9308b55074392f25a8dd1be384714bf1f2399388eaa646b02d5c144c64936, 0x4e8198600001682d54988f000b5a86aa9a1d29a40c809912f4eeaaf98f3184488f1120025325f5162d0478005ad43554d0e94c9de40c803baabc9582f4bca202f01a1129856c46e8de336382648e219a3927411200015283, 0x194ab0ee8004a6328650004a6348690005604ad57cc511130d4390f0ecb7c658005ad43554d0e98d29a40c809912f4eeaaf25731e3746f5171c238c7211223c17a5e5103000b88c582af96c2d327a224002d605e9782ea61, 0x9712e4ee8003bb29a40c8017943469ab04aa001298d31a60007b50e19477554a831794363fa5a90534a2fc8490d34e304870ed2256807535cb3d4ba55582af0efd0a9149b4ee800a1a4f54706a120b846a88d4f09540050e, 0x4b51ba37c708e31c94593c5b04e40aa5727800246a724ae000eea5750206d2c2558f82d03c8674f4a507b81b00097d390674aa000eec7e8ff20240d0e19542e868d35ae774001dd90329a584804aab0a58cb39752a65b4b7, 0x5401e86700094c9c93b93a034b6036800a1d29a40c808dd1be384718e47740d86d4b04f12f8b45169ec6781b0011f00b0b45b0a2cc613c00143a534819011ba37c708e31c836a558f82d033a61516b049e0cf5361b40046d, 0x8dd1be384718e528e520c019c0a94998b16aa2c6000094a1a03cab719c0016b2a9a1d29a40c808dd1be384718e51d23b2b0256774878d65bea600d82f4bc1b42e82d4c23380b81b00143a531dd5b0b0cc601a19c22d62a60, 0x5866c09dab70360016b50d55343a534819013225eab0256abc690cb8dd1be384718e52600dc9b93927a504a118097d3927719c9783681a580b609d81b000b5954d0e3ba2d03428b58033c33a7b19c0016b2a9a1d29a40c80, 0x4e822641a8390120537ac14e44180ba6e17a22c001652ccb04448000ba1793b877000b580da8399332a874cb0da0016b50d55343a40ca69013225ecc6112ac06581b8dd1bd45ad558f1c04790f8e20bd64c721161dd702b8, 0xc800240483902a0c9c0cb0001b53e8b317a1914c07597745465c80907205419380c8000810c01960013e287176300002621ec9f54e86417a00246c620ef20241a6f4e92054188911640d36ab102e4185ea7311600246877, 0x132e69c820ec1d0c52ac5a043c45800556b3c8707400019032a990ed2ee61cc41141b4368000daa74b229c57e348368001ec34d4e2c02c81b4004610da964458640c80005e8641ec9f05986352e1d25dd151964085e288, 0x93232e488640ed24a4349390f25244c9519c33e850d256eb209e0bd0001a09d82a278000ef9de5c23480048d4e5258678008c21b63148d4db228670004a7240658004a723c5e8000c81b56b01b99332a6948499622e8706d, 0x5824213fa5c4aa061402550000a8341092584b5522b106a234812b558245c9f2c84aa00246c834c318a2fc603180012b86820a96c678005ac965340651971f4670004d14408125a1960023086d8c5236404819052385ec98, 0x19f234c6109a22b05399650d0414150154c44ec96917568ab81703558a4240009006eb215a91722e0012a8154c44249612d5089fd2e0685824f931ab355c0ac1bac52120001a88d56ab208ba63000975400154c400015068, 0x11a63590500023c4509157a33c002d64d09646748d93033c8488f1682d4364990549d03b0152109fd4212c20aa996089127cb206700091a1b13a0cf1680a80a88f9312643b12d210a9960891276b20840005ac9a12c8ce, 0x4e434c9f108508a385987550aa8d6610722a3d94b86c0012353a02a4e51b0828d3036aed5e8351a600246a744e40548410917ca5815ab306aaf56a8d306c9b06980054c0d55982b212424002aa59c4488480019405936108, 0xd82cd6093e19e0a95203556a0ac3a98a194b2d519ae0ea00147075118b1c3a800a1c988c59085201d5672cc22833c00511a20b045980091b2606725e11e2d05a86c933184150768c518e40464903196330cf5534389dac1, 0x362ce870cf506aa570abb12019d498d30004049baac19e001614728ef1d23b0b30003392f13c91b2624cc618c518e40464903196330751661d4000d38d919e3446a16600230c6256323536c809034386725e9312643b274, 0x6e62c84290212acc1a88c5aa0dc0002b0f0b3884800a1ead41a8375a40dc0046d4b51ba37c708e27756b01b4bc2cc3450e552235708d35662406ba980f09e482800036775708d312035d3c8d30011b52d2d68dd1be38471, 0x20a0012caa90622343cab3210002892ab59e2ec95a6b5589c4650315460c40046d4c296a3746f8e11c63928b4e4b040a86b5b09800c01800123539274576af41a8750012353a06c19c9789e2c14e44f83a86b514a4c82a60, 0x4e80c4000182ca599608180003392f037552060452bd3be779708180003392f0180d00a81baa991a9d03625a4bea4c0a86b120a2d5e2b40361f0188180003381baa90d92352f2c10d61d44501820a060000ce4b4a4c82908, 0x1922ed3ea9d522a9c49137202aa0368004f8a703d93653ea85668cc0da0003206c8e2190000640d91c0320000620dd2d06c0000c41b8648de1900003106f1b8320000631b41b8000c81b646c989321d85e81b53206044877, 0xda1d4368000ea176419028fca643a8004a896d3b8bf2581794ca6f2041d40002a0da96d3b92c2261781826f5c0440368000ba0b641c7e2212d5701020dab0a54cb08e52ca38c6e8df1c03680005a05c8b1b00609b8368f6, 0x90320a4248590f22286015914a00960bd0000a85a86d4b31fa40481a1d20a4250d5900d52a25b17e0d40048090320a4248590f222418b502b2289611354c0d4472db22c6c1372a517aa456687b06a000649360329985e800, 0x56897d3089002aaa5459380da0001a82a5321ac32a5a4be9840a85d5164e154d12120a3d67ab40f61ac0003517a1b4658bf0ea0d40007c17e4417011305a96c5f8004b520c3b51517e0001a8bd0da964368000551fa40483, 0x16aa0d2c81a0601e94cac527023a40ad19003003d863110ad83180006a0a835a5950605cc5a544b69dd4005e17c958358000d61f0368754a896d2f876a2a9592e8be0d60002e82d4c2b803b0750001ac3e0350549a288d10, 0xa1b32a6948411696a3746f4c31c00ac715171ce3a8d68f31ec3580005e0a92a25f19aaa44808a1aab843180006a0a8358b54b2a0c0b98b4a896d2fa770bc06831ac411ca985f2652061a43685e000b115d08e222b1436800, 0x4d0060341382100d0000315260501780005f1b63fca69773241a014a211fa872a9028001298340680006a08a0689641a0000540d42f02f16a18e3e06505e00035d0e3172065828b90019658cb2a1b2a55bcb50ec194002a9, 0x6e0c43206c8e40d03ba6111ea0c9c0351804049b964510aa14e0921922ed5385e0001901b8310681dd3088f8e4b5a8728306a0003206c05f1ca39c7519c9781a1dd03743a3b8cf552a6046ae15b22406b8784f20d0000ce, 0xceaa14e08c1922ed5f2811240bc0006406e0c43605e2040d41a0774c223e390f61783293e29c550a08318920c6000320370621b01a8340ee98447c725063009c05e53a3d85e0ca538a215406312417800136200a9c31800, 0x11223d4c830034198152934be05c34a835724400b8000620dc362720ee9844783505a0c15c11050605c0d2ca03400130a604e69d0348350009a00c0340001901b8310d91c8178340ee984478350bc40831a9d4fa4049b964, 0xd60003403106e984348000cc0c4478680000d01aa830cc0003182d05eaf4328000bc0b4690630000d01aaa90bc0000d2d606a0001801aa1c0d00002d0c82cc1800003406c1680005e05c0d0000d80c41b8340ee9d130835, 0x8c477d36d0a0ea0022fc604d006e64ad64bd32a694cba1c22e424629a72624d49d93d27e5106d9461b400268037326694ca5ac97a2fccb99934c3b460a1d3355b88b99d212434cf90f34244cd191477a8506d0001a41b877, 0x582af03aa5a8dd1be38471167439548901aea4d3ca9a0ce19c0006d0ea1d83a8000544e4b2a68037326692d64bc97d2dcd30ec40d5ba8054c2443b0004d006e64cd2994b592f45f99734c3b06d8c14395b88b11b21170abb, 0x9b937a2387b4593a6294329e93c67308840c2320408e87c86123423122002704e211c001002048a023000404824858f6a198ba220004f688e1ec002531b01e80001a3ba1d80006505e1ac338750000613401b3bb2346725e, 0x7e08b11c8bc850221030bd81b0f4f6c5b3d6935fc45c17e24400205794875103d58690ca6c1fc9b42fa140bf0008b11bc1a17c00121a448b5091028bd00088d1d2048042f0003c83ee7e2844ef7ab3626d43480341cf4d04, 0x194002823d5a0a7b448cfaa013626d4f9a0e8be0245240c8b2140bd40a2fdf545c81a910600003fa816288bf0007b5e53d23f07ddf38bc8b67ad26bf88b88805e800a00f566c4daa0b0d200bc83d341cfc1f71228be293e7, 0x19c000fe9fc45a8b20d0cd0001943a8370d232835cfa85103465bd23f07de77d089e2330a88bd2b43353b857096c145e80049689c2505560a334003d217a7e1033e78088ec5e8009e70f06600040a7f5f50cb00019417889, 0x1ec8d4800004708ee238f60008851221e87836000205440f286b0009cd396738d40010ca1521419c00207a4317a33a720cf41cf3e109eb17a00207a438348b5f525017cfe22b9eb19e000668cb7d4f49280be3eefe22b9eb, 0xa08302078bd86433880ce981a40a769f77a4415070bd000f460c9e720a001f321f1acfecfc4efa10fe6789001991705e24d8b6408004e61a8f990f8d67f67e277d087f33c4800cc8b82f126c5b202001031002000006c404, 0x81a020c0476fe481000a01415eacd89b42467d1ed2113726f08e86440674be620487c6b40d4294262d24d202002769f7a04301e920641c8162e3d149a79e22908001011e59e8180002803d59b136a6e4de11d414f6891, 0x1233ea6a8bd210404882054a0f48fc5082247ad26bf88223591bc2817a0022da068090951dbe722280128c4e224001fbced222001f51028b891126c5b408426080cb474f49fc9f8220002724212128126a10900135de6109, 0xb417ab222000105a0c8144200045b200f9a2ba44202000f6a054a0f48fc1f7a1040526c5b40d01212cf947106888be64448b467c4e7e0800678004a08161341140c8de2dbf83d6404005007ab3626d4dc9bc23a829ed, 0x9cd3c48a0004887f4849090000683b1100601b01a0353da935024251c01e88998a3061d1559963242ec871296906a5d4b582de2e5b611400094c5c8b90000681a86c0684403b0e00f4ab087ad032c649a411300094c700e0, 0x45b1085e800a01415eacd89b42467d0bd88f0a467bea0f73726f08e3db355269147a4fed0722284b08d032178b64261921443f1588480049afaa803d59b136a6e4de11c7b66a9f83ef3be843f920288c841142130ca74cf4, 0x6a0d08806c0ccaac87074054b2c3c91700080105c5022c0021443d4284540045c84c8148a0009f481a024269f2816079028530f90b9090002467d5007ab3626d5053da2f623c2919efa884c5c40d012814f947103df3217, 0x8ba90c8944e43680118402224000180340d80d43287506e1a46506b9f44262e11440a941e91138490462d9f83ee62a842ab25645538a2d46efc088a0122d14123c3e8ba8c10a4198793e4ab15122e0593b84b0a4c0c84800, 0x42e5782d3078521489600006e0bc3a8651941ac34bca22a95d3bcfa7d4fc12812c1ac8de1e41a2a285c25cf92a90f9818522580003a8650d232835cfa22244a1e2148bb15d23a462bc16a272522c41718512c00085d1143e, 0x436eee011b126c002805057ab3626d09117a4267d12c41c81465bea48917610a174930cc96ced3ee7c9e892c000f3cf95087c086e1d40a4024b40003705e1d4328ca0d61a48aa574eef48fc1f7a104b116a448351767c954, 0x9f29122ec3d2705509c0000bc1d41682f5c3010e024943657cec3d98750c1cacfc362eec9c0008b708d021370000683a86505a0bc2f40f9f3010702e152e839028cb846d1df52448bb0f4af9d83e455116ceda10e56189c0, 0x600d0360350d60dc1882f0bc19888500a0af566c4da1222f484cfa0f46283a2ab22e6485d92b21ca5d38ac602c97d2b88d0f24b207cf9808818cb136794f48fc1f7a104dd0dc30270fa9f825040314123a3087c4b000065, 0x2201d80d0660bc0c41b86505a0bd5610f53034c46a5f276b1c84cfa7b4fa902a507a444cfc1f7809421f84f981f0688aa372aa7388891287853ce2b922240001782d0cc0682f0690c6aec468d5054a500a82b58a4ec0001a, 0x620dc0d110258ab087a981a62352f82a02ab14158d5a0af55681920f54009e0e032c44da30cb278002805057ab3626d09117a4b0891094890f516c5d9f50127cc0f83485d070cb8670949693c0004b52392d0000d41a06c, 0x43657c003ea7f29111cc5a27c001e9205196fa9fdbc64884b09e00043e8e62f45840a4b0004ed3e07ce2e9120002f448d007ab3626d5052124b0892448ba4f2769f77a483865bd18427c8848000c61a41a8340d81d83305e, 0x81f09102bf98b48891cc292de0027d24f81f3e60220648a5992242440afe49f45a852888b30002c8fc12388c846598004518a0940b20002250fa2ea4e48b03e7cc0440c4f0fc50827c815283ca849141223f01188c211c02, 0x86286e1d20186688a271365584ac87aab5a0a606496930c64869ba411a354d5a934f0a5c3518b000068180340d84401a86b06e0c41785e0cd03e7cc040f46283a2ab22e648cb0bb25643938ac602c97d2b88d0f24d89b000, 0xf22352b8bb21ca5d63196324f28f996f225421f53f9271425112398526300006c06a0d03b0300cc0682f1100621d6803d59b136848d052133e85e95f3e693cb7c0f225420b343d4593e60220e40a32e11bcf7d4fe524a2d, 0x32c2ec9590e4e2b194b8164be95c46879318940ef50989c4e123bf00f20011b1114448e6149de0000bc2f06b0620dc3303006844036035a01415ea8919f53626d10917a57d27c0f9f3010c59133141d08baab2569c40b25f, 0x89c4240042125a57c004eda113ea0796fa133e524c044030ea2821b446f80848000600d03611006a1ac1b83105e178330bd1233ea803d59b136a8290922457cf9a4fa1103e7cc042cd0f51616f316f288998a0e8aac8b992, 0x8df1c23881b1674396b02a52697c0a016564ab0878140001a4328ca0d64ec2505129ec0cc58009e53c0b78004291750b9f2853114f39660013ea76cefa10f986b21f7d4fe5fd9002127d10a45c8ba85d234f39e257d02200, 0x87dffbc63c88da0d255000852079e644e300ef98a5a863211bd14a87c8db9462e62d09645a40afda2a9eb1680005a21b15a610fab30714200e0bb6168001e8c237a5090faa54001009e49e7318000eea984cf1b52d46e, 0x3e2d1073d28487bd0a8ad86301ce014e670e187098e632e0c4d946776958dc25b4ba2d0003db7967ed2e80041c81105c5e4b49552d8007cb126254d49b13692ccde9bf1562a2464b40026d4dc4b2001e93c87f4fe12aa56, 0xec18c1a0350341982f0680601a4328750d6328701f857634d7094f028a60480d7370700879ae32a9813cbbc5581e0172c35b8a789c8381ee2d13a8b4000851138c00f077cc52d451e2481c88d58b03d1f9560a47998184b, 0x54051869392743e16aa6a06c1e4000750ca1a46506b2a25582904b606384000650ea0dc3301a0621783b06c2200d01a8302ac7e1073d13cf010b7cf182e62d2f88d1a62d14c19221e1d15618a1680001782d0d84401b831, 0x40a875e50910001d41b82d0bc198188680ca06831876a0b401eacd80f536848cfa17a1e6294322127e1e920e40af45fda1f7cd3ba81112808380b340f8467ca1f45d3ce5585a0cc1c29dd3013b3162404c4175c33c04689d, 0x31908cf3a113e506e2e8bd2784240040fa008183cd059db3b8fbbd241c815e898c846fa9fda1c4227c91cc5d8b091124c528991410fa36402ffe780bd00103c48bea27cfe51cc5aa1292526c3d4591390221c4750085a000, 0xa10fe5eb23944f16a84c044928062743a4382f400079a0b400fc3d241cf44c64233ce844f941b8ba2f4b30bd00103e82d008a4f59f322f1ac87df53fb8b5424fc24942afe6273e01785980040f0f3416800b43f0f49073d1, 0x41cf44c61053ce87117a39837041f6a063e47ae2c45d492852264507ac8d900cee7ff3c0b3000122faa76d087f2f59f322743e402023fb4027d22e1094928c2229660010ea2821c21200280079122faa079098a48bc5eced, 0x7a483865c214ca00048a064c7170fa24f49cf49fdc588ba8391c9ed20aff93200040c245f524449a9262ea174bd3b6843de7ae805139094c6000fc1f27a4f450725e0010120921a4b600280079122faa82c522cc7e1e93fb, 0x45a9962e45b488812108cb794f4a0c2123f07de2ecef42f3c5332670013ce7aa660010120950144e8a0b343e7bc7cd320009da7cd099f08ba598005000f2246828bd2cc96d032644cb1162da044388e8c63f917a000fa24e, 0x9e30c62126c44c9b00007b122faa2e4458b68110e26b3f0fed3626d42887e10be69dd3c278a6e000f5a034ee9e13c5368000f69a13343645085d1943e862849360009db3be843d642908678a684d60027a4f34d000048bea, 0x3fcf4a089f8492f7884a284d80005ec47a001e448beaa0a8193640fa1308c9ba3640883a2bbca8487c10aa447ac4dc0050040c2f43dc470f2245f55054cf1493721a3e893d273d287d039071ed40304135c217d842677232, 0x340c01a06c2201d81a86b06e0c41785e0cc806292490f43808998a0e8aac8b99232c2ec9590e302d214ba7158c9b80b1a74be95c46938270000360350684401810f558628d72263385d9d626e00081848bea7acf19168cb, 0x48e4249c0000d80d41a0760601980d05e2200c43ac0f17b0fa805050f311d321374d889d030917d48611145a492425ecd0440313a2922d8624e09b2ac25643d55ad0530324b498632434dd208d1aa6ad49a7852e1a89b000, 0x88e245f526c44e4e22e24d4930f884a5e7fd421fca018a4f5d3193626c002805050f22f623a6426e9b048bea2707e0f9bfb87c87d26be68848b49c000a014143c8bd88e9909ba6c44e81848bfea10fe4f6c3e49e4d9eba01, 0x8b8f250320e84c4dc005023f0978f43d287d11d0724d7a3108f5a2d7d84d8005000f2245f550517a9910313726d3b4fba5e7a50f90721149af460145c8847acb32322704245e8003f7411f69380014143c8bd4c84de80206, 0x889ef21f428f9a1ea2d4de00048bf99f2fa91d9004c711df320e45b069318009f303c48bfe26e604d3c5c41c98d36000122fe50321e47702a1f226430f81318007a47d22e42640c69c0024f49d174c0800422934f69eb, 0x4c69bd0727448832e2ebc642e89deb92d25a002293e67ac89d0f909a088062740a4389d0005000f22f682d02122fa89b3fe26e98d362497f34227cc0f7950691326f4e7149eb22721341100c4e8148113780045a9121ea73, 0x202fe49b0009f303e810918210950345b438f249b1f83d098dfdc474cef99eb21f26c001199e788f3d931800820245fc9364749ae23a6726c001024104668e83d9360002f67cc0fa0b40a80079122fa89b3fea104dd36249, 0x26c002800bd9b5361ff5053f0f49073d182079d1ec230f286927a4e4ca606214407d8848f2c3126c00119cda8053610e3d525a0003cd05a002f6814f981e4b49b265302fb0f68bd0013e607d02122fa89b20441cf48d39f8, 0x122fa85ecda9b1415ff1f87db411e920e25a996282494d6978891818bafb207a2c1964f20bc4247a4f00024a49336a2e2679ac9ac002054690453380040c8791ac044ca0005ed00a0b36a6c3fe3f0f490712d26d0962da06, 0x8b5170fa2740009b2285044de0021a44e870871360001228788125e00108cfa4258b68189e000408872041360014003c8917d54145ecda9b0ff8fc3d27da83a8212d26c97932c504924f10898c8051091e8bd0004da80079, 0x10e22850434e0028027441c1e45e936a0af20fc3fe9b136848bf93ef42200bea4729bd004521687d0d3c5b4922d00042434e9e8005000f22f49b5057907e1ff4d89b4245fcc017d5021133e02784dd0c43e47297937a49, 0xf27e0fb9e97fd422024d843d36a1a1ffa0ef9d120b40014028287917b005e41e91688190f4040f2002805050f22453a20e4f4f29130bd26cf20fc3fe9b1369fc9f7a11005f50b488e69d0045248892480c573e88da848b4, 0x8110e40a34e0028020616840448a1e4ca979f540488f4091c3e645a8ba17a268150e90220e82292522457168001eac2a9b136880800a008185a3d817a87932c049f22d0003d59b136a7cd071110a21922c17a00280206, 0x1409fc1eb87e9d0f423b2229ec0042987c85d3a00040d0111c42888e3588126f00081848a1e4ca979f540488f4091c3e645a8b8d3a6f4e902a1d20e4930452f00044c84616c3f87c85d3a0008ae91208c4441c93a12a6f, 0x9f5362024da9f2978000b4a008183ca5e7ab3ea6c4049b540937be62049f212a0441d15de542642a911e31fc7e47e2841117e08290044e204000f6c3f3029f00025e9f49bd034044f6941021028150a50c22387d16126902, 0x1048c0bea0f3401eb3c61967f20e2814e7421fcc5a41432c003d88687e281a8100101048bea44e8a1eb3c67bc32de541c4fa8b53f000856409131e78589f4003df87889881000a008185a1024bc87932c049f22d0003d5, 0xa01421409f8504f8943be650e00110a207f68da06a1642b171438004590350b2448b8a0800166426f1a842163e717536000a002445a079825012809664fc32d0b45d4327cdebcf39df421fc9ff49023278a0a8429b1238cb, 0x80d0c11820e465061450000f284107d00122fa85a26c8b8a1de33ff9da7dd40be245889a1b4064928122da870001e50820f7d42d2802879db3b94096f5049a22928945ea1c004f6510a24004169e0a200007942083df50b4, 0x42af26109f25140003ccf91968428009150ea2945d085027e1f13fb44cf86181e788e8b11b3e650e00276cee3ee5bdf126844ca25f0c303cea2c004f9196a1c3ca1041f40048bea168f19ffced3eea05f150445889884c52, 0x9dc5bd344f3512384ab277317034f845c42a911e545241c6320ba1c518a28001e7460fa546000122faa841f87f687df328a7950c50722d79f11e0b9e7514001f350844d0c1451e7318fe10228a00111e0722d3e70622e20e, 0x78cffe02ced3eefed1b22251a89a034304088394722d831044f3a447b315d24a8a00114a1b28c465061470007fe245f53ca86283916c06439131194104309262c28d0001d43283750e1e67c8cb42083e800917d42d1454ed, 0x51d161489ff8a48b12240d1960020742045e912292910008291cc0e51c0022da6b4d60010212d51a00143a07514000fe4527cc7fe774f050e0003ccf919683d0828751489d14405196001438799f232d0820fa00245f528a, 0x414a0503a8a8acf61f69f04fc9f0f127e0007ce800910f27e1fda0a8b0fa9491f0488f1a293e643e7fd40a8100117526a12842f29072920013613e4da4d6002800917d42d03c8cb9b5361ff1f87f6fb68228a51b141359f3]
private def c_0_1 : List Nat := [0x4084b50e18c0f7019e4a6850308612a44420fb0b7cee25a001269f287ca04004508b69253f00019740048bea0f29adff1f83e69f9fdbed81ca2a101f049c005f61e748908a2220e45b05c008000f284065d001227e0f9bfb, 0x23248147b6f1244b4000690ca1ac9d85b0b0a594c8002ca580ae30a52c0010221c318f2540a950002462e3ea8b68110e18c84b11d07a1084301a0740048885674be29cc85c4743f524002800917f7171f50797db4114527e, 0x600d01a8650d81a2800911680062e0cb7d41e4fc3fb25b3626d4dc9bca492493787ea56283e9a08a04f93d83d11752da4442883d0844c80b0d9132994be95c468d35c2a60480d737043cd72795581e0c52c35b8aac9c9c7, 0x5c22346a82a0280549d2c55580ac9590f556b406496930c6494fba43560040003106e1900b81b5ac2ce872a91a4af54188f4c21dc3395e29a225080460b4c04338008b69f924d0489ca480003705e0c41686603417888076, 0x3eefe6842108250967ca4d2030fe7d2748142f10dbe01960001783705a1982f03103418c3486c06a0d0181101681e6800917d432c00c5c25b3b5ff3f9a113610820a9b4a490221c84b009e49374750fe1f0674ee9809d890, 0x30c00126a507d5401020017ab3626d0792030fc8acfa4e87a06018c41e86c9bc318ba8b4671860007c9e7bc99dc8610e4f21984dc003d59b13690820a824fe67c9e82030fd3a12d0002d12845ca0081000bd59b13683c9f8, 0x51298d17bf111c001280cb7f62d22e0010f34012692d30d3b6841860001d432837a001e400a50196fec5a45c49a4b5f5249408f566c4da30d3e60920f26f03a2ea912ac9121a3f18653e8f3a1f82ef98c5cee4ee5bc708cc, 0x8b6faa2e27e52492526d047d24b61a0cb489174f94eda104b40043289887c65800a00005eacd89b53726f0b40f2941023ea8b832dfd98684b04107a108429122943242af8a7d21f428f9a76cee9c9408b788e8629a21fa32, 0x87e6ac000b411d16c00c5d35714865a47196002800017ab3626d43d8ba1e45a08e25a8162d9ab48f0cdf82173f10fdf922c3560022d9647d28b8f94127a0840d58008b69353f2497d232d2245d87a7c9173d0824840c3000, 0x11c4b502bca8b6f566c4da49a86c65c34854618fc3e13e4a062ea2f42b14a141ab19600276d083fe829f39860002d04745b49b4003c80125a815e53d59b1368c30cb42b0f2144324446adf91f83ee445e320719600116243, 0x11c4b502c5b7aa1e8659141c084089bd0844628c39f83e41d1559177d2648cb0bb25643923b4852e9c5a3c3335841c0b2187469dd2fa577c212c469392a2b85628904fe4b99a948294c11c2825048fc865800a001e45a001, 0x436a68fc3f07a0840ffc3489d3e90040a11c00126bfa7d14122829a8ba7c923bf05340010ac288646ad4d0008b6451083d08447e0f93fa2900000d0300681b03b0350d64401882d0c61982f0750ca0bc1b869a001e45a001, 0x17a9161908e0001e6800017ab3626d08e4d67b4890b441e841e35083f07ce1f45d17a83902bcf7d4fecf3a8e82f1611b2447cc004003ca8448545e80017a97a1a0b400140000bd59b13685a07911d16c96a0579432ca4292, 0x9b41e50320f420fadfed0440a9421a3ca7a0ff27d08e8b67ca1040e8442f4f3a1b8510ca1822e11c00000d0040cff5283fc0f284102bd0794fad07d037ab3626d4dc9bc239279f2491166292458af0351b50687e23800420, 0xfa5ff1f87f4f45f6a8a4147fde7c5889a7c124c2111c001e2bd541c7d9e98b44d61e4005000f200681bd59b1368473cb7a93e9072058690a9e9bfda0f3e512412836fe50c9e788f039161ff8a40040050000340deacd8, 0xea1a46506b2c45142005c5fa394002531ca32c000010f2239e5bd342683a064d69b42380008e9a9365ff4fb3f0f35f69ff3f9148470000021e5073c9438fa4474d83da9ae6d11287d1767cbcf8370111821e8a49145f88e, 0x42659a28c5d7d8858febc61de0001b82d0cc1781886503418c3b3fe002f2d0f0cb426facc0c5da089150b3ed8a4fb0f7c5a8b082a079e63c70ac72a774c04ec480ac144b84468d50540518e9392743bd6aa6a06c2b000065, 0x4bc7aa212870007f5224214bc000fe9fc8a303d1acf9406001f64047fc301f6d048bb100a4238406a1cfebcd8768391340a290001e620e81508508a0300042628a033fb02a10a11290000f81e58804b4003fe3f0fb68221e, 0x433350fb20e7a67ccb34ef7bcf3e79cf150e001e5c043e6ffa6a26b3c53e5018000021e4471f67fc2b0fc3eda083bc6040425afb0a424e406f310740a44d0ed43a8a422238001f6225175f61fd489108f522d82ea2800410, 0x48af4e291e746306c778007fc0043ca4f4067cd0f213432fae005047da79a1fcda9ac839e99f23cf041438000021e44724f40687909a877fc7cdf5d0449114922a9a41d35a064da11c001e99f284308cfec4f89a8294d000, 0x9ad365ff4da9f703109d0179740a7c9f87d9055f69fc0f20000087911c3be6a4d83ec83a6d3d37929f0f6a1c9f244a025083e67e22ebd17f48594388e000fe1e320750e000470010f2ff943c0e180879098ef83d175f5a0e, 0x1e5ff3d543b02e01a1e4268d0c0c3f536fae823ed3cd0fa23a194910de2922d538001eaa137fc7ccfc1668bafb5f621648a8b1e308e3f83bde429b0010ed144378568bc778003fa7f121a44848238000010f223902cd4, 0x790a85142a254200203c37400a88001f87907cd0d45d848911508004a00054e1f67d33526c4da0f2f2dfe3d343d3ea1a42aa0e8910ca9d3d9089004524590a10b2218aca78004fa8690aa83a1987d17517a168a50a11629d, 0x3f85361caa34ee118293005380003a8ca0d61a41b82d0620683285e0cc18c343c67ac55a0213b08ac00292601202897088d1aa0a80a30e2724e8ac9610fcb55481d33b217dc5aa3000604893e93e67e22ebfa42cf5943a54, 0x878b31f3432ffa77d087bcf5e6a1f69e6920464f179ea78003c57aa2d1358b40000683287506e1a46506b0f20052829c9a9360fb4da53c1e9359ed2242d27cbf843b0120e237196a8623c3da105590b3de7acf1914409, 0x9392240f8b5161052a700103a7ca3e4cb10228a4e4890922d458414994004d44d678a7caa40000050996653d1750b2a47aca7800213302878b300142c915e345111c9121245a40ea8cfb3fe7da7e1520007f0f7d0e2a3, 0x3142836a72030000590f516aaa8000f816a7e04c0da6262d40003105a1980d05e0ec0c01a86c0684411308d1a6b854c0901ae6e0ee10f35c6713caac0f0628bb2c30e85f0d6bab77c6395400081ca9e2ec404248b608aa7, 0x4a440223c3e7f484a089ea5500a949a5f0289880aaaa27634c9d1065aa0601b26a032000320370621b16b01b1674394188f4c21dc0a018274a955612b4e0aac0c818000aa5418904b80e4efa93509184454c999534845c84, 0x33a1f18fbc310a214002531d41b4004d68193681c8005381e4008b453d01101aa47fc7e0603ed25b411f6019798f34fe0190000dc340690cc0c42f0750ca18c0d07681689a050c081d0e90040425a7e0d3a6554f14626a35, 0x5c2a60480d721e6b93cb1e5581e07718a53eaac5d8850001d4328ca0d60dc168310d218c1a86c0ec0d00d1100cc17909c5d4330ac3694527616cb02fd080980480af5c22346a9c60540500a93a5aaab01b10f4d4b40791a3, 0x10a002013c93d422800019796f5509a1e7d69162e839a08fb4c0bfe0f2a35fe1f28af16442c1c47b10621a3610a0001b83105a1982f1100ec0681803406a1b109beb48b174f924843232d174413cf0ac42a5f11a280550d3, 0x7f887a7d29d8690a8f65074488662c019000065e5a9c0f2005eaa1343cfac42c527d89205645d8447bc3c800032f2deaa13072879f5d04302ff94e0790029162ea194902161ec3f45d07116c4f86e8d91308a408ff22b9f2, 0x4931451ba208063c8002003fef3e00cf145f3ce7a07b1d4000fc2163e91762ca1948ef5c57800408871e48ac000f4dfe2041160026d22b3c4fac4280078af567d4d820336a7c8790000054e0197961e66a4d83ed369e9a04, 0x8a30e50ea030007e1ff4d49b1368fbd0844efe110cef7d23a9eb8f242c8662e9df000fa4fb9f89df421ff4d49b1368754527f116e091e987e90c790f2000ffa6a4d89b51761ea468a4f5d25a2c431005e49fc41cf3908426, 0x7f0885ff4d49b13bdf48af8247a6009df10a928fcbc979e89a1c8ea3f8970578009dafb92e0007f47ddfc2217d22be2da273f0ffa6a1df89480c8a24942b0e4ef8007fd3526c4da8251761ea478a4f5d1721879283a13249, 0x8241e50f4d4228004fb0ac7d316d24cd810a22e811ec9f3004efa0e1d4f85ef9f81e480e1ca151d4002814f987e899514394311761f2433d1149eb4efa103a8750007f0f25e7a2640f0e4579fc7ac77c003fa3f07de84227, 0x2283a8fac5b84a810750000330483ca1e228215ff08b1587e0f43e98b6fb524d048a28150ec0346940a23bf846e3a8000198241e50f0019a9360fb0852287b045d02158fa62da491d489d143de2050dcf424787c21400019, 0x86e7f51940353800223a1e3cea1108c2c85c89d420008b69950e28400111cf3c4185910e172144ca001174e97d8351018009ad369ff0793f1409f6bec1e43c80024b9a8ff9e63e53f8879e6beb3f03c8000198241e50f001, 0x406001e6bcc3f83c800085796ff8fc3eda08f540cc129b48d66b1a72289fa28c3b43a3a8000198241e50f0857fc3aa6b4d907336a7dcf91e4fae8220388e8c6292847f89410e45c7b28494e42f85d0e51908500089d1442c, 0x45b02a1da2653c0000c8857aaf2dff1f87db412090eaa04fb07920334e3022380153a7d4f942640a520a40008b715d1c29d00069e090cd3f90ee07a2643a90e0545141c8e2134573eaa70001a77f4fe1289144fd1461da1d, 0x7bea70000ea0027b0fb085796066091e2a05350d3bf87d28e22da492910ee28a1d4060011745248e8c61f148000215e5819824005ff3d51807e1f6d041d53e6814477d83c901a9c78c52121a9e4888561d8ea00109a2220e, 0x215e58198243a8f15020027da6a1a77d2fe10191484c8e08020e40b11e2c42518091df3a03000004751f610b350d3be9796066091e2a047b101c4787a3014e40b41c81612a4987741118c3989ef5df3a2240600113215, 0x7f086d24948470f7e28a2019c0027cc3f792f3d0dcf119885e2e8ce45c9121d8ce00104a12a047f116d1c2a7000f2e091e2a053e4fb4d488e30277d0853c7b21f9155480020911484c8ed072058b0f25e7c254313c46629e, 0x3f13f842800002066090857963aa6a1f63c53e681203202a91538ce2290991c20e40afe1e49488523011d9110320010c2238b052000085796066090ea3c540a6a4f9406404009ec87e9d0605089dea90fb0ce41c81205be9, 0x41ef45e4bc54a0522148cc866a91f7a3083279a77d089e2a9c002063fd1445fa2d822a90000017aa7d80cbc540c83867204822fe11bc5c1d49adfd2364060022e26b3e88da2d0ea000819023fc19c0000ccd49feff9e6c15, 0x1990ccb7a10402f45f59f754e00000bd53ec065e2a06406f25e7aa741f04211aa84a11715224f8a4fbe2c2304470a5018007a2ff09e2a8000005ea9f6032f15033cf41ef4553bfc7f03a902a37822a9c000017aa7d80cbcf, 0x55efac9c1e388893cc0c4242279e082b0000598f2c3155e0000c80178af55031f64073b4f241141c815e4c5c54eabdfe1ed22480c002ae290abc0045c820ab5279f3846fad07a4884314922aae0011622123a55a00276cee, 0x10462120e79f084f92b40002b1fe2b300080c0cab09fef360a9f79fcac4000013c90440ca0641c8162e2b0158ac558000792ff1131663cb0c5588003c9045074ed3ecac0c644249e7ce223eb3c64e15800082283a76a26, 0x3e48461f2bc0008b9e31f67fcad9169ea56e89a1cab85749150a45b87e8455b00057315d5d0003e48462eab90008dd0fc4f5700021842e44eadc0041188d11107245302ad210a11318ad8002504088722e08a3189155a2b5, 0x57e000f34f9032215033eb56280c009fe78caf902a5043b046123fc8128dd0a1f13d489e2bc3e8608455f000032215033eb3fd3e6822b14060062e2455688b627a36578838672048487aa2b981426846182be000229e7c21, 0x458fb1f31f646cfe95a8007dafa0fb2367f0ad4002b140606442a06002fae822b33ecff9f61fe56aad89c2ae55c0015880110a065032035667d9f63fe7d67995f21081c7c4f92bf4a08110e2ae114ab8004598b68d922c57, 0x422ad80008a85ca89142be001046220bf41c90de7ab4842ae4c62b4000065030013ec9adfc45c40a8de08ab60000650300156cff8fb0ac7f0ad47520546f04475000032818009f856a9410221c8b8228c61f3884ad8002b5, 0x4082b0fb1f57fcfb0fc1387db145220cd842ab40001910a81800a03562ab8752b64a08110e45c11500a222ad49e80c00085406ac5570ea03281800ab67fcfb0fc1387db1415a22d8a28150ea37876fe0f52be57490cd5c43, 0x83483d083c6a11060fc1e856e79d58bf87c287d5b0003f079dfd2b10000650300141c815571f87fd420fb26b7d2f3e2dcfc4931455700041cab9fc3fa79ef4503aae000838fb1f57d84e12f45155c0010181910a81800a50, 0x5808dcfc2c1582001ff5083ec9adf4bcf8b73f124c51582001fc3cf7f4f4503ac00007a8fac1057c00042aae57500d132ba00006442a06002ad907205574ae8003c93ec7d5ff3ec8b67e0c61f32710fa28a124bd00d5d000, 0x40c00556aba582ae8002c15847d8f51f57fcfb22dc433f08b5272c48aeb04003e97f08dd611f85888b524bec8b69ad6100046f146823d8570f59e31fe588001ff5084d68410045b802f5df3a4944514627d045840015f3f8, 0x87e83cff274833149f7a305740010181910a81800aba7aa404fb1ec87e9d15b250408f3d07bd18327e11d4efa10f9e7e4f1461144663ef48885e2eab60002155d3d54d680c0ca06002ab960c5b806ad90dab600080c0c885, 0x7fcf55f61388b67f922bc68aeb2200a108407c621c3f3d484a01ab600087e2c98142500d16ab85900000c88540cad9f5d044060055d2b33ec7d55f3ec3fc8b9e342158285513c3158400122215872b04003d52027d8f63cf, 0x3ee92523c525948990ebc97c3145072173fd06965a109e65bd648007ff014f2a10824b2c0042f86e85d650009db3ba2dac242684a01aaf41d0867ecf05920021f9815840010181910a81800ab67d74116120e19c810fb1f5, 0x7daf552321287cb3400085408004f7ced032818faa9549aa9c80c3f8ba85d6500000280d5b1ef032215032c97aa404fb1ec7d30fe2eac242f16e19a4759200000a0356c7bcf24ed9dc06442a065927d526bfc7d30fe2eac2, 0xada7ca0310a06400a17451174f63fe7aa84a189e47d88b116bed876798ff2bc78c8115c4575700010181910a81800ab69db3b8f21ef5928116542141f3c207c018353f1f58bf3ca7de293d120a7d966c2d8628a15b000, 0x40c0055c2bc4090860820f5933b6771e39e0f4678a634ccae00001941e21502203002ab4fb1ec158f462e8cc3e33be844f15920000c88540cf55f62ad3fcfad568008b715cc0a1a46c7b1eaa128627911bbec4588b627abc, 0x5920015b0850324d95c20484308d0793600115e2ca365700015b4f940606442a06002ae1649368b715cc0a363d884d094313c88ddf622c45b13c9b0004084da10a0f26c001eac343d88b22ec5248cb24002b69f280c0c885, 0x59a001229fe824b280001910a8189b2c949d16c00a033dead9f62ad458f190a2c155a00000a0326c7bd5b4f9032215032c94091655aa367ccfe15f9f67d6ff8fc2c90007be11a0f78cf3d0a9f657d00df64314bc8b113c39, 0x44f0e56480000280cf793649a7d55b4f903221503250408f3d66c527ccfbd23a364930fa27a2f55a0015b4f940606442a060024d8f7ac949d16e22a50408ab4fb1ec158f3d66c527acfbd1821487d0d12313600091165451, 0x8a48b12481910a819fe2b57f07e11b3d789e86102a377bf00d102cf000068702ce00080c009363eaad80c88540c7bd56ab57f8fa5fc1f84928da842c945913d02a3780686d103df55a00124a4d8a4f5923a0142b0fa1da2f, 0x2206b96d8000d844087ada0000682f0d75b20002f066120b6000076530b5c0002d5c2b500005e062068330d35a60003305e11ab480003106e97d6880044e4ecc5954316000329542a80015b13640693556c5d0027d5f4a47, 0x5870ccbbb582d4644000302205a8b50003146b8fb1912d4e7cb5000220671ac0000ec9e5980005b4b6d6f1ac5beb8189987746c7c0003030e61c000302d4c4c00030314b8000035068ab16f8002206b0d60002206456f000, 0x36c6d8002da5b6b798fadf89ab8189a22878d61b639f6de000181766d80000d07a0f40015b13640693556c5d0027d5f4a478a48b1679e37daf61fd1e44933e513c3143662d68ad25a6b516bad85b2b698fb305bf1343c222, 0x1984c0980000687c0f80001d9502a00001983e07c0000d1682d00001d49e93d0000d41a2ab7780003611a2340003612b25600034290520000329037460003287520ce2c0006902ae28000684c498800031526a4c0005e, 0x7464e8a22a55beb1d4812b234ef14293d124f390e92a866dcca89c4712dbc000750ca544a88000d84a8950005aeb4d69293054b449d93a5a01f1500f89da26228c4d3fc8891cacb800c344ebce0001984e89d0001a186b0d, 0x79efbe7d1fe8625911693600080c9b24d55b174009f556d3e40c88559c819f4a4948f149162cf3c878dec3ed322dbe1bc31450644000013eaff03d3fa49a44a293e94920650db6f5aeb4d691b6054a4d68a62714b609db8b, 0x884838c62264230c4c0a3e88880c001369b535a6c3d5322ff80ca0651aff1f49f87da4e228a495603a9f622d5683a800205468876019910000640088540c80d5b4f926c7d526aad8ba645020ac79286d0c433a0ea9d23c34, 0x89e7e159ab69dc791581e33deb3d074219f93c15b00080706909210303062219e759e001f61fe48af1a2ba1f56c0009b4da9ad361ea9917fc065030011d47d4f92b08b8fb1523c644e80d1ea2d8a28b922c30572ab400411, 0x8b7361eabfe002ac0f7abc25aff1579124244b4004ee8b6b3d0742182097907cf03cf14a07cfc6de6050d3eb25a84a1892d00116cf9a487d6dbc0023e570af15e0000324da6d4d640ca3556c5b9b0f54c8bfe00314682138, 0x9ac81946aad8b7361ea92d7d8af1573eba087f922bc684315d074115904b4001369b535a6c3ec03281946c5b7aaff8009f87da4e15aab455cb3d570007d8ff9fe3f83f0fe9f6a1f19af195e00056c0649b4da9ac81946aad, 0x302afd5b00025a4da6d4d69b0f54c8bfe0328194680147a791f622d8a34109c1fe45d0e6279f878c89959ab78608d9569f53e517122a138baad00045b8ae9155680026d36a6b4d8002ad8969e445afb09680056c0649b4da, 0x1d40015a1369b535a6c3d5322ff80ca06002fb1570ea3ea7ca2e2a4406f1909a168ba80c001369b535a6c3ec5684b5eabfe0328194680156cfacfc2ae56af8617a2655c0010345b7fc4e0ff2453f108559a0e82300d092cf, 0x3e6448b34404247a2189360008cc564473ce4b4004d610b368428000320049b4da9ad36146a067fcf5496ab4406ac0f78ea8b6a91f593856c78e2942f6de84a2e8ea000abc892125480009b4da9ad361eaa03560004751f5, 0x790f455220443efe15200079afe9e8a0454800075447032215030013f0799f58ce57480c0001910a818750019db3b8f7c0d41f3c27e1367ab360f64da87a4d8004419dafacfc3cd25b16e281122cc4d9092328764d8004ed, 0x42aa868421055caa211aaf22af9c80c3445ea840023a417041578001d50a042a0e409025fc11543f425570001d4004f643d850854fb1360322150320354883d083cf41c8106745b7f4fe150a6b3e687e1a5045230ed50800, 0x158a722dbf84d66062ca5541e84143d084d887cfc1f37b141148c3b4aa000009f610aa84561ec03281a2d9818b24d9fc3e91d50f54e2a841d00e04a5543ef59399fe876a89142550003a8009ec87a7da2393603221503428, 0x8209110245b49c91607beb8a28761da9b5360009b2557d8ff8754470322150320f420f1a06a15488a44f3c1740916d22a16876a44003d57fc06442a065662b0fc45b2709b21da910004d80c88540c3a8009f63d90f550ab3, 0x8068f52b0007d7144f9a44883100f3a9b000914ff40d5220009b01910a818754474aaff9eaa9153679c96ab37d2aa1461f841c4e1523c87be89a01a325430ed142550010de28a1d542001489364aafb1ea81910a81875441, 0x82308908424548f212721a7bf105132328769540001910a818751364ab36946cd88b6ff9eabec322a4628a9b48895a06a0f26c00042a559b5361ea99126cfb1ff28d032818752b35507e1073ed270a912b4517be23913441, 0x7d714948aae0009592729b82083a11424420ab8001e73d51094d800883100f3a56000f55ff136032215030ea5662b1f49f88b64e0f9a553e059a06c4141eaa1074114651461da1d4aa0000c88540c2b22dbe926c3a96020e, 0x88e004fb1360328192ac5b7f87e0f9a6b3dafe91c9818b081611424420954000ea10a4b66c4da88e4d80ca064a08122e410475160f9beb522922292550004d80c88540c3a800bfe7aa9555720425b040968008b6ab8f9b6f, 0x9e24d80020f8b893cfa4587d68ea7e419a107989b000032215030ea26c4b66c4da88e95676d08420ab92820455f17211c5849e4b4000194ab3b6842100024b4fb13610a81a2dbfc5507b507181848ab8000ea10a4b66c4da, 0x8b89540018c25a06442a061d4004fb1e77ab05d5ca0f832799f693845f1485fa4384893c000851d40050228d88e4d8fb3fe7aa6310e1360003a842a8d88e8112812d032818563c985052279aa779e83de893681e79a77d08, 0x293e23cda4cf3622e3d555c7c94dc0e88105e012109f893908beb8a30914524f000f25fe2113f0449602ae0004d89681910a8187500131893dfe1f8580f467720f421034b7a5554e8150c42249e00202cf354e000f79f0, 0x850c9c5bab60001b05b8b700094c5b8b7000068738e70013b679bde56a000180c9192000881965680003482b56000031ac555c0002f1be37c0002f01a1aaa28003fe8b87d135c5a473161f3a474d60009b12d032215030ea, 0x716e8d5713a54aac16fad058ea409591a254ad03e1d9778a15500c927a2494fb730fa6c95a8a161639d5b2208130ed0a23287b064c11a82acea9c712f0f8000328752ac558001103506a000030304608002d12760a9313a3, 0x608ae8000690ca3283593b094154ac14f60a1280006909493c0013625a06442ace40c3a800a4f9daffa77d089b07d9084da792fa5fe3cf7f0b022387a9e33f135a0563f046122d75a6b49451be054a4d68a62714b604e93b, 0x5af02569a1f42889ca8ad281b0f4152d19f8845c513b49e12a1d93a2b2b7d63aba2564a81b1d93a603820a7057815008ac859e2e4088000d82e45c8000d60d57b2cf0001d9782c800018ddd2bc0000d435a704e00001b82f, 0x5140a949ad14c4e296c13b716ab89d2a5560b7d6812b568ef0648412f0a7dd30540220008819b0a80001817208200276d080f84d800bfe3ecfa5003d78a421507019421090754113c311dfc2067f84b5672a44d67d18fa20, 0x86066e7c8a81d83e1350110001a18c26a000068760ec000198540a80001d93519b0000680c0180001ac653052e400276d080f84d800bfe3ecfa5003d710a8380ca10849044f092d40c3a808c2844c844c0c5c63eb5d69ad2, 0x7f81580040e880841274240ac0004287c41d0449b12d032b39030ea0033b5ff5083ec785083e97f8fe223c24401149eb8117bea9135b1f440b5e04ad342889ca8ad281a0a949ad19f89884e93b49f0edc59592e48c80c056, 0x54a4d68a62714b609db8b7464e8a22a55beb4163a902564689526b568ef142b351924f44933b6e6e24e20d0876cf4ff14a81b0910a0d0000194a514a000440c926b0000444287c41c4d89681940c3aa23a678b8158f91f3, 0x89b0ed0e8d00007c8f3c22421090e23eb3f07a1e443044e710002102713f0f340d802850e20000222143e20e8224d80cace40c3a8009f63c2fa5fe4473f07a03d3fa7c287d13951444fe21828c46514a26b1f5aeb4d691b6, 0x518fa6292323fca855d0000ac0444287c41d0449b01940c3a8683ff85883cf3a8c47afa5fe4528508c8fc1fe7911451421d876340000d07aa0444287c41d0449b12d032818751c47d2ff0fc1e87f44e1f0a2244f0c146232, 0x848340000560222143e20e25a065030ea002ae8681f6388158002ba1a0158088850f883a08936032818753e97f87e0f43e144f0c1462328a50cd50aa25228762e0d00003402b01110a1f10741126c065030ea7ff0b21e1e7, 0x518a44680005230890c247866a4400210401091e443342887d0c2228aca4400011032215031360024b43e20e0ac341fe1f81d4899089c4421091e42143030f62e26751800211407430710001f63e4f561122657284204a14, 0x848a31132113886067e45c7d62311a1f88a50f521bed3ec1e98fad75a6b48152935a2989c509813a4edc5b0d2740607c2913360d8088000c6b55488007ab0a0f0a8c000158088850f88389b12d032818008d07d2ff0fc3fa, 0x9b46466c4517fc4e0fc07c000044968013ea214563e9492065032b349a3a9ff85687b174c8a478a3148ff05600083df49ef538f5a049fe8768a1ef2a23f0b002b00025a06442ace40c3a8009360f883a088110ac341ffa0f, 0x10ab3a8243944e8510fc3f7f513e7c9f87fd4203d31f9f88056bc375a63856928a1183401513b13ae289d30c55cb4037ab0568d189b0000cc1bc378000620dd300d00000dd3b88c000044968013ea214563e9492065032b3, 0xf4c7d6bad35a40a949ad14c42605113b574e2d6795d2c2b540c0f80b266c2c8000d6329852d50001a1882cf0001a42daba000198510a20010de039ff5180000d0cb270000968010227d47524d87a7bdfc21588efa524819, 0x6760003611c63000036120618000329396160002f1c860a000329586080001682f576bd8002d15e04ed5d1612ca594000650d2174b28002ca175258552b0c202e8000340c40a2f00004b4008113ea7e1fd1ef7f006442a06, 0x42afe09b45187689c9c2168130e507a10518f3e841f87c2fe82cbec2cab497b2d35a8c116bad85b2c156d2db1a0cc16f8785c0b0d6e3bc6160e186318676dbc49373728dd8dd0560001d4a937300032835a756de0003428f, 0x2ca0000c88540cfac2b0ea7ab3626d4280224b526c3d42a004f7c473eb1461da5063e89dfc2d72030d204ad345e84169452a10594fc3fa0f8001222497de1640012d022934009f5032215030ea158acdf4a490ac1f21e9ef, 0x9f93c03e00010a1590712d002044fa81940cf3d07cfc3fcf46843ec3f136159cda4061f00012d022934009f510a3a80c8567ab3626d4478510f4f78590f94121a11587e594ff3cf4083389b056000f99f7ac943f421f41e6, 0x580f25e79f843683e77d0887702678a2856a1f00024a488fbc2b0009a8045ff019000f167fbcd3f0fadeda1e022000008191d42150312d0227d52685640a1f228a498a0a361e9ef0b2004000111d40640087c9db3b8f7c0d, 0x57c3aa28a058068750abdc022000fd244806f590a8ea000004fca048a0338000010ac1f26a3c59fef35ff29c3f10edf5a1e0f8000008560f82143e00040c006289644a07e5543cf41e214002067d60042cc512c8815281f9, 0x8308cd3a0ea5a4b4d6bada25ab7d371360f80001818026c000881a525a000fc02a526b45782627142604e93b5a6e2c9d0185220d8cd8f81b4c34750000343686d00040a94201c5743a881ee07c0000043e1f67fc045030ce, 0xd20f81f0000d6329839ba0001a428851000928fb2da5b6b7896adf5c0c4c9b3a12ca000328752bc5780020619cfacfc07c79ef450787c000819f59f819cb38088013ec7d55f41084279d07bc88461f228a4a3f490628403, 0x9e2ad50c41010aaa211a4a1588ccfa2172bcfbe1ec2a47c5956bad35a40a949ad14c4e296c09d276145c5ba32a84e8dd2a55bea454803e256468931d3778a14bc092142dc10187d014b88088000d0cbd018000d849893000, 0x7a4ff9e50ce7d6005f51647e09409e24043691e011e04610f89e0000ecd21468002201b08710e0001b05d8850000d08806c06a1d03e8000027e902bea0f80000880140cb39f58ce0f8ffa77d083ec7b03d210792f3e2ebd1, 0x22fac6707c7944f0fc3d241e841e33cf42b086101f20220000c8110f8f29030ce7d6b3800bfea101e9081135c01f5de26b5682148728d68e4f12513625b141372507f2aa10da23820abcf04292780020443a9f4aa00007c, 0x7d693400ab33eaf25e7ade3f13be78ab54311742b43b4510e4fe1ff4b8c1c003cf002b0128451494fbdf89fc5bc001f5801a107e09e21b5667d5e7ac04a1145253ef7e27f1648000f8f2959800792630f940e2780000ca06, 0x44f0e0ffbee7ae8b10cc2a87e19c460d0276b616a2d238c0a9782627144e9d1adf522a409592624274d42b79124d200006c2424840005e38c7180002f0ce19c004f156a8a21c1fc3fe971978002c8fc123a3087cc7c002c9, 0x45f1762685660e0020dbd33d0f380042987c861dd0004668d60db89000f260118c3eaa043e23d46b0718380049a04400ac960e86e053c98047d5a418c5028a519c5059200000bfe9de7818fa4a8a0941fcb2f474f1a1f447]
private def c_0_2 : List Nat := [0x870b24004fa8551761f2158510f1eb22427c4451bbd500004564b07a113bd26801436accfabcf9e2ad50c45d0ad0ed0f4fa4490e5f39ff7a00012680160e86d599f57a67e160250158e25dd0c03d0f3a7d412474f62151f3, 0x7aa00000a2a468fa9e800049a005649f9408339f49f556686e1d21e9f50e1e81f28ba855eb3c63f8b24005083fef5df3a247a000126811592c1dff5087a1029e4c0243d3e8fa9e00f8ace154f9825070c0bd5432f5d239ff, 0x287a7d4017910210dab38127d4fd3cf7a70e6789e956b06d123e745eee919a297d27a40040a43702e1d9fa7d800164a4d022005071f9408339f49f5566f51e921b3f10e90f4fa8030e0f4c12838605e83d5432f5e14a2f, 0x9f489d1421d424f59ef4513e69122eac900004400ac97aafb0f4beb60e86de4c083ea89d1407c7a4f78fc1e900004564bd5002fb0f4beb49aaccfabc979ef44fc4efa113c55aa184511760485640b1458380060f42277a4d, 0x84ab26083eb002f59ee43c3da864c0c5d846911eac512c894114c5987f0a21f23946c44630000842fde2f8007fd3be841ed9e31755aa197ee000fc3d5790fb4001f83e6f6183a158ba7b5093dd7aa001eb3c63f8c1c003eb, 0xad08def3074510e5648003d2044674257d6b25f6c5f42af59e346017e8984408800104212bc98c2f55ff4efa10780f6a7c3ed3e60e0887acf19ef27365e865f823087c220002151113ce10cf111000211c0843518400011, 0x7d6006289644a08a67ca7c592f722ba2065e00228c3b43a855ee2c900102e1d9fa17e000f481119d095f5801110acd649f83e62fe2e9ed4273e9ee888000acc6741049c85a11bd678cb785f9ea8062fc003fe8be7d927216, 0x8748d5134f98550fd3a1151808ed1c1118c2001eb3e6443180000013f4cbd20a444e70f60e23e470b0a2bc25408f540000146a8aa0e32f0007a40880119d096080888090285fa2665e92920c503028ce1fcf911000008c04, 0x7b07991d1118ca0027d42a60f0f1ec2244324461f1e68ca00128a218b2c1d2844f8c800000c0417e8d67cc615847e612c63000220088017acf9a3040417e8d51c21587b188000883d204400a4a482f56300bf8c2f5400404, 0x82108dc4a298c8fa62b9e042af71f680046a8390241c8b2f41289e18aef710ac6500087a7d0018553e6091818ca838fca047d31652925122315df6a157a8f70fb3ed0006050f4fa85504211c648ca8562ec3d8ae86516429, 0x3da7b1ea4650008850b4578c80010f4fa46b3e615462000f54441e90220063146343d3e9f6ab3873191071f940902601be960e7a910c5742c90e0944346b3e5f680084a60611b073f885a10c6400087800bed46b048c0c65, 0x4de300f63fe4de001094048ccff9ee0c03e685614c4781c8e22bc56446422338007daf54441e902287a7d462825196084667fcf75ee1f844285a323d371279e14a2443315a328003da7b1fa46600118a0921e41c812323dc, 0x858845378008a2fc9281f58b67a4000014829350943b43d16e28a5019e000088013d2221eabed8ca976020bf46b3e50942a8cf094fca044de855ee43c8507b11c3ea19ec1e273f24a47e0888880010950240446aa762bc47, 0x88619c460d02761156c0985a8b494502a5e0989c513a746ab96fa915604ad6d0364e0ef142ad03363244e3d51b4a7d7534a0387a40003106eba975000220675ea8000d2114228004510acf427d8068aa1ea414271711e445, 0x5e0b5c83900004e036ada5b6b7d7007d778f54d18856b6ba80011034668c0001a0da1b4000889a8ff808c1278a33e062357d67e1e69e8798005eb0f27b0fa103aa33d2928fea7e4888a884c184388ce2ea6f271008f923e, 0x11e0b00006529623c003ed5a71956b889058b0c1600005e190448000620dc3206c02e06d6b0b3a1caa4692bd112a0c47a610eeac8eea7653005887aac0c8000358ca4ed1940013b5a40a97838a274575489bd3ace41f6800, 0x111351e63c502304867c0c46a0b228a5043a8d22dbda8067d5043f8058000f48889a8ff808c1278a33e062357d67e1e6bcc0029293f22a2129410e23344ef66173d847c3c9f32077f67d620a15806ba96bad35a4b449d82c, 0x8760440008878a046060b343c8d6020110000b0444d47fcf15f59f38ba2ccb2109488859eb0b30000b0444d47fcfacf9c5d83c7e0c0c1f818f31e28014948a628ac943a8d10b3da806c1d043d85468a0fac3782080059800, 0x1e513c44000002928fe9097cc8d51c4471660000ccd47fc3028081100310a070884948a884c474708b5f308800004400c3b43a89a28c588748d5290f621090227be6058220004578b290c16000002221e282c02290509213, 0x7ba7e0678000220044421e427171284508b69004400000222059a1d44d0e9251f98a3029030880000061d8bf494818848b3000f6c08cd4798065ff5011807e0441f384c2ce1da1d44d1720543a46b05223a00471135f3252, 0x6caaa4001103546a80011035a6b40001a1e63cc002531e63cc0001a1e03c0002531e03c00042a852799418000f8f51308000027b4a5bf33ec1f1ea1e9000928fcbf47a67d8a5800002fac679ed8b89422845b480348003fe, 0x89ca0d33aa95c0ef08b92b4e2058462f8802799164405520015eac908cb59752f800032835af85d4000348405ac0003484608c0003287528ab24000750ca5355e8000d60d538a710003c079adf5b4b40d69aa552aa400076, 0x1a481a314608247a5ff3dc19e985b2a403f31920dbd371279d4dc29432d94003c59f4349034628247a467a617baff9f9aa941d06d4da193e4a0e323896ca001e2a064c28863141242d3ea089ea836812321f284515912252, 0xd20ba3480006e0c576aed000198538a70000bd2bc68000af4a884b08cbfe338000d63297faff0001a42584b0002306813b5b0b51691cf054bc18593a2aaa45c91c57da0001782d724e480005e39e73c0008878a04400cfa, 0x9f30a8008bf1e6f6c088f03d2ff9ee0c03f07ce0742988f108a8a387ccfb425c6781e93a2b2527d012968c685a429d69ad48cab5d6c2d95b4cc16f87813eb8161aed0fac2c119ad354ab9b1c691d6d80798000343ac75800, 0x7b6221e281100281a020bf46a3ce1320e40a1f205425480d810c429180ffa77d083eca787980078a81a0540446b3e6154582008ee0742988f108a89ad7d29ecf53dc832fb633b6000094111c5835a001b288878a81a02235, 0x6caf6dff1f8110f71e28f353c0462b422822348670014949021dc51820881282677ccfe0f51e77e4f4a1484a42119c4646a000005b02508a09022d9ed3e6ffa2b0008a2fad20c5c3da7cdff360000004fd2058a2a7800365, 0x180abd672101d4a91692f65a6b50a7ad75b0b6635ada5b6341982df0f0b8161adc778c2c1c1db24e4a59db6f1251b1bf3883822200002f05ae21c40000ea51a360000d84a4948000d849c938000bc6e2358000ca53ca7800, 0x1b08c9190007e1601f63e4f4a1121024e0026a4042293e53e0f30008811bc281a4000088016caf6c798883db171284508b690044000110f1479a9e022d95edc56845044690017fcf70fc46a2c90ea2822a4a06b62c429, 0x55cced832d83807541327f50c249b89b3722d949837e736058003e62225f91c9cc578df8000752604c00002f05ae55b28000d2098130000bc700e000006e0bd83306000194ae15c0001a4292a40001d4839070001b092925, 0x4ce348798168b660612210a11088f9907000005254514a0fe0fb0119a899d4f0ce11049e84210848c7c89bf08050657018748eee8ab22f0faef08bc5d5682149590e2324954ba7158c41c0b08c5a31a1522d2274c2cae2d4, 0x3027ce1242287c840601640003cdff3db11004400c5c8a2604f9a4a8b516084bc553d0921120a20e001ed8880220066a29e82241cb245045494079c5c303091085088447cc798000233514f4117b622000a4a8771452821d, 0x46b3e630ac287e7e54340a854ee88a8c04768e0888f30000050ea268b90e9031f9814a18000198190111a907000f6c440110023cdff1f820e9422824a876875e2bdc19e3394f2675805908a45b3e51761121442109079800, 0x11890f3c540d048c0cfa8c10a883a863ccf21ec22c60f0f50b286000879e2a068c40054322f6fce562d44e4a0a18002524a2445ca8003f28c20db7e000f5df3a2450c00214c3e43241c000880220047990740d18e020bf, 0x415161338915847aa7cc1b546000088881e6a19e6c2453d158003c87b07f1bf00000287a313c540d048c0a864cf1692925172b1610cc3c42d15a089fa41d135c4b7e50c00000a2a47b1360db7e4091580045748e7c9f4b7e, 0x3d518c0045c22904a061e84690b63080002222079a867d67e0009813e71750b3d678cdfa7d2288ac83cfe3e85470320f20a8b09410ea348a10b5252293d0a860da00546000798888ba859e320754683c08a8619ca7a08c22, 0x707555a085618496352ae6769a5c5c6904c2493fb7a1047057180b73631cbf3648da2e8238000d82e85d0004a62e85d00006a0d1b5c6d0001982f082104000342808d40003484708e000348580b00003309b1360020cc1a, 0x4a11412545b7d67e1ec3e87e53e913a28270875eb3c654291e2ec61032b39078ce53c99e2b3d182308a1f4631143a8ab2395a426d7b2d35a85716bad85b27016d2db358341982df5481e17018760cb0d6e07d77816023b0b, 0x4a1141f59f8002b79fc3fa3f281e6a3cc2fc0002380102222079a8654717128450494facfc3cd7903394f4fa44e31c63800174f586380078c7f1e924b7a295231a434583bd1327d31885e200ba000004088881e6a1951c5c, 0x228b0a7cc1b7940058fb48494899dd4504a08e9fc8c7000044440f350cfac009f8547171284508b6928238c72fc7c8791c17b48150ebc508e000f91f6382815e60f2410f987900084d089081c100031c088881e6a1951c5c, 0x60e8a10c9ad8a0fe143a4a8b50e4efa671a431c0008802211dff4d41e6a1a842102286054f41119cfacfb3ca7a0b0863c5f42cf59ef21987c4f9280911a516488a0a18e00023d08420044440f350cffa6a0ce53d044fb3d0, 0x1103cd433eb08effa6a0ce53d04463c243031708a2504cf1422d8f23ecf28488d202c044005089def25e7bf89e2ad51440944c3487900002222079a8608effa6a29e82233a844ef7d60050811430231de4bcf7ef3c50b2b5, 0x8823c8000119da0580cbc511059a091e8a0411cfb8014951452821d46916ded42d4808a0489f2430f84638008bb108f7891000045e281902c11c009094950ee28a1d1100010f404a048d423800032f15e5beb43c05800011, 0x4ce7d463c5019c8a6080f30008191ac0418e001e2a050233b67d3c88027dcf31e37d711e31206469070440000233b5e281902c7dc238882cd04a811e53d031e282504388ce2e3d98583c913be242b102209f202c000f79f5, 0x79a2cc00250022005e2a05110f6cfbbc87a43ce8140440cb3a280ce4a85fa089e43d445608240110001284ed9dc7bcfac218b73c0890ea5a4b4d6bada5b6444d62df5c04f8c3bb02fc0001818327c000881a922200128001, 0x450814c88ce3ea900f92a18c301e01c6387ca6d17ace1d47920bad21e626d7b2d35a8b5d6c2d98d6b696db305be1e161adc6165acea97e3066a4440000605b4d48000c6ed0c18000d0cacbf0000cc25879800022f6c599f7, 0x8468f50741c1660021245a41c94a11c583e460c004ed3dc7c62017e00022008ced9dcf227d22843cfae288ce53c599e945c4fc954fac218213c278a634cc2cc000119da0052808843a2cd0f3eb8a07dcb324a790f362dbda, 0x79022276cee0031446729e494f492a1098751412a9838b9044f99e435b08a068cc9e2220000013ea906081e74669d0c18000222cde2bcd43c7ddf58b300022008ced1667ddf5a1e8c481a7d26180278cf34472fc60cfa8f2, 0x19d1420823321200000bd002c1f208a410229859791219d09444000022221e281979a7dde5beb43c064000880222cde89f77d6f4d03088000004fca047d22cc00011166f6cfbbcd11081863c04a0422000011166f6cfbbcd, 0x3e47d94dc588048106720e43c819120d84a509a7d43c899169ee8cf552604c18003ea86dec90900005800bd07d41f208a4121286c4445d42a9121b0880000583e3d003204676bd93e42210321019d060c608800005844206, 0x233b400c114548f4f0c5140c31d1acfa836f7467a04166b24f9458844361292f889913c461ad3be000318690bc0683302d05e194650772b0aec468d5054a500a82b58a6b4000370ee92c2a83f5f61dc000160233b61d3d9, 0x2c005434114548f628c1040c31d024268c90f1122198b0a18000160233b54f20e40c31e08425712fa63229b8788654300002c33a284104669a40008802c04676909306898efa9e41c8191ab89836fa54d9f24c60000b019, 0x1b08784400002c9a463a0603204676cee002a18f7a873f4839c4c218af3c1038d889f134ff8d8000a1d50a8700005808a0646b04a0e1123c88f5f98f25420000b011002904f645140c31d1acfa83833cf223d7e63c943800, 0x8b9045131483e67906642281b3c4c180003204610a0f4c7094b31e99f4a18000160233b5030d84c73ea3142a8247a5f99f67ba78cf34474d20000b01122433cf49e9000f6e025024c60011321e8743600001611098d348c7, 0x54600276ad18d0b4969ad45aeb616cc6b5b6cc03c2dc38e741c439227e740002ce0f444d7007d7789ad5a08521cd1d5080046c8be25a870013b4891f34831621120a4d2000440160233b6772697d63394f4504aaa1884983, 0x1b413c9fb066ca0cc198005471419cb3c2943a16ab2b5de13c278000ecbbd778000d232835843088c21958001183409dad82b8b516902a5e0e289d155522758e736563e00151951096aa4b92de0001a42baa90001d43295a, 0x22fae8141242083e76cee2dea9c00a4102cb38fbc5019c1f21f45d3182f10aa444370a2081e77e2a1e1fc2a9f4545509d0276a642c15c896b786831f5b0b516902a5e0989c513a716b7d48aa52560d8eb27077866c6493d, 0x85485c198005beb81de3fb46c55225b9239add05e3f1542f767d2de1780008cc6c7102f00013b09f0fd1b1548962256fada5aeb1d6995d3acd94e74183ce8bdf884f0004ed701171124e84480042ea65ec44b48c13c00019, 0x64088887d7408009837d40583e1f77f69a60921041f3b67716f54f17120c5019c0cc9ba868208552242880c88c2788c5a31a1692d35a8b5d6c2d98d6b696db305be1e1702c35b8ef1859c70704a59db6f124dcc5e43f, 0x22fe7d0cf3d304a811e21100000b2b30320450320f53c95601c0d3c813c00016022220c183340c36130a63a053ea091e90660000b1830f8fa8440190233b400beb19d140fbd027f69a60945c41e0cd1329580ca190a833, 0x9e975f5bf340d1890f1f68253e9ee888836811074033c83c85643c507190ef8330008910cc58158002091ea3cf072169fa4488661cc4d81c7fc4400002c0cd5981100213c5f88843c598674508b9094561f509e0000b011, 0x2c818088c74c611c000160220cd2845040c11c63a63066000088334a11400b20609e11e314fa8247a42380002c0cd2845040cfa5028119da0052ea618c4878fb41c9f47911a3dd85511cf304f0000580c8119da00419ab3, 0x3f316d2013c4307062ea1b3deacc4400009e2220904f00011df58112cc7a67d08800000419a4a08f145f5816023408c89e29f433c2780002c004199f90233b5030478c487a7d4128367a514bd32970a8f3bdd3c711c23800, 0x2205819a4a3f211e2884f03298d33a297d90400880008efac0c8119da83d080883e67c21001900011df58190233b67704f41e840b7aa7450220b311219e7b427800032841078119db3b8b7aa70020cd250478a29400b29e, 0x220698560000605d44400057a558232a409e1180006b194c002780082506cf39ea20e1ee1f2193e50b53340044d3c60342142c11c0001a0660cc002531da0cc0001100340a0911248406400011002f2e0222ba0405800001, 0x87a3c90b2458490a2163ff8984e1134f040f16a2724c86a8a02308c1a02256c0a25beb5095ada254b49453bc5a0b1c1531d192220563d53b2e2843a7817831c9337c12411c000766be31c000686662f0000660bc21c43800, 0x8b67910e42f44e8a21b43719c360002004093c2138ce000984459143eb16e12a0411600008801484b085e00003204400c12485030238b37a611c00019022006092428189856118102d3b67703308e7e50220e838790f5447, 0x4a110a2623703200212bd3422934f918c11510874000818f167c8bc8c53b67701100236142447826ff118cf04a082e2e44d48236000462022005170d88b89410ec5b4808461b44c44e8de178d80013b67700148284926bda, 0x59e2a1e0020440ca2b824908c0c0f2253b60dbd347a79d19c441b0875fe9ef3eb0762bc5940e3b40042f85a8a06c00084f3c02380002d3b40880103211e314f917822de2c0c1b0f4e128e8508901269f2422ff51718c, 0x3b2b494293a720248ddb7c2540003b258274000c0c0f2253b5fe9373cf10cfa9f28b507a2c20a26e000c0c0f9db3b89ba3d3c910d440f23e516a2c20a26e000c0ced9dd110489ef433076004f19e6998949370013da15929, 0x59e2a1e0020440ca2b824908c0c0f9da4dd2821d469072220d83cf10cfa9f27b507a2ea4a57a4a968ad25a6b5d6d2db25a6b16fae026c61dd792a00094000a4a4891309d8895be4ad6d126254b5d63ad32ba4101b1d6, 0x40a4dc000010228ae0924230303e21a3d4670722c9fa4151349b800166f4c950003033b6774f02dea9d0cc5d3de85a223ff3c83b40000102206515c124844480b4ed9dcf150f0ed254ff12821c7b29286744d41709e780ce, 0x5b4b49452d00542b1eab8a6b8ab958137000004088194570492111202c339308ed26e99c9d0ce00004400a4230303e2d4444148aa26c584904e80000102206515c124844486712a02c984769813de7d62ec434908f49bc1c, 0x824908890164c2f51e2a1e7fa875ed13a48a7f60e93a00000408819457049211124c2f140b21e7fa875ed24a4a13b67704730307de83d419d1310441d42cffc9b9e308cf8a16a282740009c0010220cc460d0112b616fad4, 0x9db3b933c5a27b3c0b7aa743303a2c23927a0000ca6700204515c12484448951819da4f5241f22944f40045a295070fd20e89b08d0514a0011691ea2a8371350720a8485280045a5371620da0a41d0909e8000020440ca2b, 0x42c9160d8468982306824a4002256c4375beb50512da5a4a298ead00e6f5463873000198398730009210c9f29e6ab61a97500000408a2b824908c0c5a41481e2c24889b12d151fd838528000ce0020440ca2b824908c0816, 0x5ae1c9b80019c004088194570492118102d3b67713d78b07c2387383a85922bff3c84dc230914908661a8730013b67713d08e059e293843c004088194570492118183e338890339e25292821d468ff20e2082eb1754dc42, 0x408ae0230009da99a799299ee79c7913d000058008110328ae092422741ccf7c5d432920671819db3ba6a41f08f0755ecf14cd3cc949e608cfa0460d04144ec44ad85beb516d2d758e510da93737b0711a22a89a1180002f, 0x7def3cfc81900004400ced9dc0580ca2b8249088913a0e67be2ea4843211a1acf32df3c60ec0d254790fac1c8428380b00002c004088194570492113a0e67be2ea19490338c09129db3b925cf808c4a8fa93d2df3c610c0d, 0x27a00008801484858f9c041808ae1f13a00103439c122288e067000022005211f38ba1cc00016002065eb0114ba11a301f21169090b45d08c0000b3d60220052ec601169090b18181b0850220e5702f221a2b47b07023000, 0x7d4acd308010323390aa4181b174399f20e600210a040e70494e873000058008197ccf58089f67fc118671f527504a12a2b3d081223c5b470118000732744e8000167ccf580880119c4ea0913d4567a2238ce0010488a238, 0x303168230000221cd2e24c0021180b3e67ac359f524a56685520c5d49104915cf919d0aa1c22619c000008110e69700b3d608cacd0abe61acfa920c5d49104915cf987e8c52624a44e87d3a1a789c3380004602cf99eb0d6, 0x453175f7a483e4fb8670009f30f6022161ac0000b3e67ac81533a2082302d1ba1687a338000110030488a42627a8ac800733f511e26a310f80010420984c1cc000167ccf580880108c9846b07c0e7421fc8ce4f509905242, 0x85aaf50e04f5a2b4969ad75b4b6dac0ce5beb81b610074a358000302e64000011032a3380013b08a144aa04f09e000230167cc0440087c4843383e00008c059f33d6022004c08ce8b481e1240f41c8da118d64570120da16, 0x22004c08d64570110b45d490fb89d2612547d483c5940f03e11ab841d1060e23d1ac0000081145681119c1b20e000c087c08c059f33d60222f27c8d68088d90b45d490865f713a4c24a8fac59a128115f41b83879e00107, 0x48f0e22721c2e60000b3d67cc118008111ad04915cf927b0fc3e2274290f62ea172945ce0521b56702cfa9fa7df0dd2394a000044009f94082ce271f2498970b98008250954ea0429400103a1f8024f40007c08c059f33d6, 0x1180b3e67ac044008d68248ae7c93d295094fca048b713a30238498f2e23bee3d03580000102235a0922b9f252a150167acf982313d87e1f0b9c3e8ba8c50aa5c5667a0fa92a294000b9bee3e27c94abfa2e600008a4c, 0x2cf99eb07c18118113c5b4a08722e42e4828ea2687c00000408a2b48511e0a2388b694105c5c89a9043e00002cf99eb0110021183e0d648452926a2b9f30949e9f940916e27460470931e5c477dc7a0230004847ee0914a, 0xf8935204267de820f945c8b05cc3e0001ed04904a0c84e5cc00001022119e2d0145690a6a3fe02cf99eb4250f8931188d688f050fc238400f2e2da274390e03e0007b0fa10f8d600004400a4284a119e2d014573e66a3fe, 0x5be1e1702c30fac2c562ae7aad76348460004ec2788f09e0000081108c1f20622b8090480b3d642d1750ca489a8ff89d46078af4dfe3ef00494119a1c494ade269e64170009d00008d351ff016798f15f301100290a80a2b, 0x9f03139c3f3f53e60e07c0001180b0110028ac83a2a9a8f320e1fd09e0000b0010220cdeb3e608d351e2bcc7fc1f20622b8090490b1383031760fa4843281c9d1f28b28ce20c4309e23168c685a4b4d6a2d75b0b656d330, 0x89a8e505c000f80012804602200483cd478b031ff21ca033e51744388e99518a3a7b3135251070009400884649600502425820909228bc8bb3e524404432f5cf9a612547a8f3c1c800a68838004a00442324b00316a27a41, 0x88e3003e000022005212451790f55c1750001f22c84602200515c124849162ba5120eafe21c0f47a81e0e41d8428389d00081b10503a3d83f08e0e20e20e000230110029403e1074568cc27c0482504221a4248b17524219, 0x22119258160021f09d41284a8ae7ca2e2ea81223a509a8f16063fe43830132c627b2f7e2e24a44e84a1c87c00011808cf945c2f223c5b4631891d8c07ce5d400011002908c093a0001180887c8b24e8bac128b68ba31395, 0x9f28b85e4474625d4c1c0c87a45045a443d0fc1f3bd73ea2cde4a1b8728a11140b89e814458002ea00408a2b08c8ba23cf91781f126a408b8451284d478afa5ff28418060c000110028ac2322e88e8c63123b180f9cba800, 0x3dcf30ff3e64130300b4458b68cc23000004044009fb9fe9089d41f02c0000880102c1183e08b809049212458ba9210cbd73e67c9e992a9a8f160600243cff12821c46613e26bdf416ade001e60040003e01108c92c00a2b, 0x4044009fb9a93fde6c1f7fc7c62e9ee7987f9f320902d1720f2013f0f142b3fc89a87105bc90f8000010110027ee7fbcd83f351ff1f18ba7b9e61fe7ccf5a062344108820184f000008088013f73527fbcd83eff8f8c5d, 0x4044009fb9fef366a45c88c8d20a84f3c68dde63e63fc1f0004d47fcf3623c153cc13c00011002008fdcd47fd3fde6c1f3e3174f73cc3fcf990484609e1f045846000058088010047ee6a3fe9fef34fc45c7fa7d445800, 0x43c1180b43188c84859800022004011fb9a8ffa7fbcd82a13cf31e3828f3100a0c3fc8262588b0001180b011002008fdcd47fd3fde6bc50f893520a1288b16ded2504388ce0a9e68288061bc4d41622a044314501f000016, 0x7973fe0a87c000005ff3dc7ea7e10fbf608c0000081102c001f2cd49b13692ccde02200000cdf004000008110047ee7f8164573e60a801000058088010047ede28460f8878458b347b0c222a1102c000088010047ede287c, 0x228f98fca2d8750ed130bc000f3e081eb22800000cdf0233e4599fb0f940a07c018327e50743a42289a1dbca1787a223a3845af985e000002ffa841f6418fbe2f22d413105e32141780027fc1516600128a528bc22c0025d, 0x48260c000019a9055e63fe7ea7e103bf62ea00000cf99be0443e08b1784aa6a3fe7ec7e05e0002544e90740b2540010922684d0090713a001096052112540000088b9f337c0887ca042ccfd8bc41e842841e83f111dfb238, 0x66f8119f21f2810bc2ea4a8fdace30661d08a268b70421da0d7946462f23788e7a1ff5082ca8416bad35a40a949ad17142745408955cb40d82a01f03b1350bc00088d05c073220020143a3f261c000019be04628c5c, 0x4266ee094154708fe159cd00022d14224803134d622c45f37e239bb37a0026dcdd3760022ac543e26b0004554867c62e9a700090509c2634c0027cbeb3074091bc473d0ffa841ec84c84200a2844ef78ca8008210090892a, 0x39a00045bfe7ec69d259f87b684d04c124707f110bf41d06f61324d425025144375450adf9a2f3cf03e20a4337a001ff08b7ec7e0d3a09496f6d09bf41d07f1f2a0841c6f4de8009ac6f4e6c1f4867c62e9bd00135910cdf, 0x4f63fe116fd964ad239c0a949ad15e0989c52d8276225c5a912c2b7ceb1d02564a0d91b96f6df4921240001b0941280000bc16b8c3a00002f1da39c001fabe57fc92c45bf63f069deda2178cf7104a1337a904fec26, 0x7fcfd8e69e85927c627c397e68a2039245a6b51782d75b0b64942da5b6341982df5ac2b43c2e027cb0d6e3bc3100e042b18668dbd4f94e364ba99100b1726e45680006a0d1b41b90000687a1b20001d4a714e00019858928, 0x17200000a0e9be044fc8bc9f2f2856c2e7b289cfb42c3c8fd4caa3815a00000a0e9be044fccf942310c56c5e3231422645711690e270ad0000067cc4341cf2a6f8113f22f0ca88b4423d91c3ff88f10504c2634c7bcf6460, 0x5497c0a85b58a0ad4a1600ba054001602c5178b00001ec6462d9b9000005e545e7ea644f20f27d24900000117937c08cf93f22b51313a85c8a113c2c1731789223b419000568007d71428120b7bd000f41240008e11b983, 0x7b2174003eb3d11421d0c044c845084223e616e2285d0010c61da448b88f02d80049692a283fe7d67e0fe1fd79087dee0cd11c9be1d2268068aa23c3d48284620a3c474d822c02b0001980d05e06e0c4318750d2194468d5, 0x81a90d2241145511cf405d87e8e62a1f384d1710823c2c5114f905d0007e1f0bd83e6355f140743111601a3c8b8588f78192c40022885b5045880021544b1706a8007d67a1224114951402ea1634d1710823c845115089f2, 0x125a1763ab088138862f509c0002f0310341983b06c06a0d0880307ea735ff24b7d67e1fb0151a6a6087aac3146b9f2a4a056f31e31fa43ef742ea2d806898d299c3005d9d602b000ff925beb3f0f75e43e53f492a283f6, 0x709d4321b87ec581f288a7c2470fc9ea28c2662842e7186f0271316843186d8b867edac3014d246c560b377390034293945e2344270004a62e05c0004a636c6d80006018c3403106e1a5f09ea85cf2162a80314fd9ff32c, 0x1aecc970095f8148000371941ac340302201980d03105a0bc360760680d4328750bc1a469814876281ff3eb3f0f754c10f5586283a19d19700ded3c85c22415d8d74f21e1619395004193f9ae5b8a3c491035562ed4fa60, 0xd80d01a868876f684828020c9fd4c10f558981f59b83f072006952766e5191b4225c5a0b68b86fec91b598e246e71988830c0000188680ca1986506b0d21783187505e0de1d8905004193fa607fcfacdc1f861015e1b9c8, 0x68436d9f94d82c7a2090501fa1380006b1940683b06c2200c01a8340cc17a1dbfe7d67e1e428c390fd995a9821eab0c52ab7ba4803a19d19700e28a767cadd8402e70a4180282f50a0000188372201943305e0c61d83a830, 0x624401685e0341983b0750cafd4e6bfe496facfc3f602ab84480d74f234d4c1ae0281e16e10f5586295dac3272a3c492802060ae289881609801c2750c8580ac3e5790f74fe3cc78c88201c3b46e32c5040d42c13946152, 0x82c842129f23eb108158004588de178520007352582b8a2ff9f59f87ecfd5f284e43ef19ee1fc79a2e8fcc5017c14201c3b1de8f11440f8590dd21a468831750884e0008993ec3a450140000371941ac1786c06a0d018068, 0x106001142d2054a4d68a627142a05113b112e2d4881806c66c7c0ec0c019000068638180000018b6fa445a381e513a3002b09c001ff24b7ea735f59f87ec0ae2884e410f31e320e43e881e7bc87b50ec2940d82e858f39ea, 0x6160e0dbb18618cedb78928d8dd8e81bc1a00003a8652c02e8002c941cf297b2d35a8bc16bad85b2c1441ada5b6341982df0f0b8161adc0faef18583836ef558c30c8d4ab99db6f124265b9b766fe1fc853250fe000330a0]
private def c_0_3 : List Nat := [0x9d0b9eca6544e8ba1b04e000839e51243721386822e3c88ddeb44d44e9321c84e000005ff20e7944e27cc478828c4f7c374510061cb07496fbc322f65a6b503faf05aeb616cb057ecb696d8d06602e96f8785c0b0d6e3bc, 0x8b82b4000018bd131058ef000004274d47fc4a85e4df0233e61722844f0b056cee3c9408238d17e88ba1b43540036c0024a45b0d868800002fd5eb0b945c2b4000012542f26f8119f27e5070ad3f64ea131a6794934f63fe, 0x7eaf5983a077ec48091c3989e8a10440715a00000cdf022698fe923000af57c08c2761602295c2384800006b194c048e000003351ff4ee3dc11dfb20a40f17881800003351ff4df0222b6771e408ef692524145a3bd1c237, 0x48269a2c2080dc00000ad25a8b616cb305a6b5e32bda89a1b8580292481b800037062bb0920000d20780f00006e0bd7b9200004ec2c0452b823c8e11c0000067c8db42310d1304e9a8ff859c152542f056c4788304cf4103, 0x44d351ff0b382a4e26f81188f106099e8206471fa88c5a31a103a215a423dfb3eb8b6b4d6a2c93e2b5819a315aeb616c9205b4b6d982df0f0b8161adc0faef1858387aa2b042aae6dea7e3481e6ba88db9b38706379b106e, 0x45e12a09d3506da1144c2b51386e1bcf6a1c9e4056fd63010346f16d2643789a88c270003c8f59f322146f14481800003351ff4df02292920a2d1bd3b8238ef4708de2e0de000005fac6046f1706f0000033e508c43, 0xf9408234291987a11dcefa10f5e78a312284585e00000213a7cc2a9be0467d07ca04119e286e850f585ca2e15a00000cf99be0443e50243e1b9f544f3d91722d0f68b11352306e0000066f8114410ecfdc0b41c8208a06e, 0x33e6154df0233e83e50208cf162f0db17836c0000109d3e6154df0233e83e50208cf1456c5e7cc2f06dc0230e7e5173d988e7d8f42317e02b4000017cd17a6f81144488dfc1eb8200b0fcc4e1b600000cf985537c08cfa, 0x42903504c508b88f06d80000337c08cf909cf16154fa0f9408230ad494904fd4263f6b38c38db17311e141e8a1084207a14883034f5a097d317112bca2cab5d69ad2054a4d68b8a13a2a044aae5a06c1500f81d89a856800, 0x8b87b08180000405918bf07ce7d91da3a8b6fa5200de0000080b1fa4830986d8000033e6154df0233e83e50208cf14568b988f0a0f421fa1036e1da207d513e289ec1ed16a2c44d48c2e4000019be045252413f50990840f, 0x1807e22391445cf585c8000033e61521f22937c08cfa0f9408230d62408dd104478768c525bee228001fd9ec8b91687b45889a918900000033e6154df0233e83e50208c7a0fc4474708de2e3fb3d8450000de88e8dd1c3ea, 0xa047ec6d9032294206f07b88e8b9eb3ee43e9a1264f189e065101f67b4378004ed9de4500000202c974f69fb1b7408601f888e8b9eb21f1ac481103da8167d904019206001e2cf98553e8010164bb408231ed1727ec6d903, 0x8a24e91021078d069041310010ee84451440f190441149a7b212c5b7e080112c3a2740027cc2a78b3e8010164bb408231204703da143e7440faa279ec8b516123131000004459200000080b1fa483044818000040592e9ed, 0x1722b48186e78cf5a1423845d144c3c3b41089608c5b49a1b8004f9854f167d00202c9768104617237881c3b2627e0f4447471145103c67ac82208c1a3d87f1f90b9000f167cc2a9f40080b25da05420230de1727b61d931, 0x4e82b5edd024710ee288de46e8820d3c6410378004f90dd0fe151154709d1614fa7b7146811e8441421e343c4202e50b91c8ba3780008c8ce2e40008c118001172318a49712e9e815a0027cc2a9f4f14010164bb408231ed, 0x29a5340006354c5340002a22e45c0013161645c001170540a8001460540a8002d25a6b5d6d2df1125180013b22e45c002e05beb696bad35a4b449d80026253c9d0002764c49880005e0dd391310013e6154fa78a1ba1f915, 0x8b8f59f721f274060a945d48c85cb44f32cb3c5fc95f22c0600016d2ca594002d75a6b496896d00000625168000004a915200087d0a4552a40000c3ed0300000c0180000a8a7818030000989460300600014d71653c00117, 0xfa0009d87d0fa000cd99c5a0674002da5be224ce00011266c0018e8346380020e3f5064bb21f4406022e23a4fc638000014b4600003c67ac7f4bb0001bd3e6154fa78a1ba1f9154e82b5edd023d14208a046470b091ba2d, 0x38a000e70a815000149ad25a6b5d6d2df112738001c839e734002d35aeb696f889390000d81b9372000dc19c5ba6e4002d8526b4969ad75b4b7c449b80001f4d29b03600008baae34a000460670ce0003ea6b33a000ce87d, 0x5a28140003018230400253182304001e91ba374001e93d2000d81e93d2000ce2a03d2000ed1df3be000d7b463be0003e9a535e6bc001cf3b4000e428a39e00015133266000989332660003a9532a6000d281e03c000e41c5, 0x4a4000822522080012814650a9480012b5be225280004668d0989042080016bada5be2251a0005be2251980043a8cd0e80022e8cd19800336a411980040c8750e800438cc10e8005b0b51692d143800102ad940c0016a2d2, 0x22887c9d1528ba85c33cf37ae6e5279cd1513c4ff9c55fe5a1c901e49454c999df8745c86e8c114694976822098960110003b49612c00035ed352c000336671d4252000874820a3146000822522080008ba524a40009db3b, 0x7b7408f4508470b080c18e4200890717684b0291021b8b8060000181bd3e6154fa78a1ba1f9154e82b5edd02822089eb43c48885e2e8220013e6154fa78a1ba1f9154e82b5edd023d1421612381bc060c72bd4201183d19d, 0x1369f2cd69b0088003c59f30aa7d06e87eb088aa744702b5edd023d011a840de03008a01bca46e8b4fb45c7acfbd3f21f492928c02af030001e29fa2ec87ca91688ba9190bc330440006f4f98553e9e286e87e4553a0ad, 0x45440d251fa456379edbeb7e648110a38878ffd1220931cf51ee9f6346000009ac31c0000c04c494f14fd22b182379edbeb7e6885e33dc4127d9ea153000788678de000131e2cfa4ba788230c10001f4d186e0000041104c, 0x2564ac000892d84ac003bc256b7c44889000985312610006c13126200066cce2cc4c4000a7a614c20010e27f4c20008221d132264000018a8980000017ec96800001358964003fe43e89dfb3db3f06b0001539daf140c04c, 0x700e0002050700e0002058d69a4002634ce99c0013b58c99c0010e4c60013110e21c001de2e05beb696bad35a4b45310002565b02089c6545e000104138270001ce13827000089082104002612d85b0000892f05b000261, 0x5a29d4003c51325e133a694e071dc4272000814e39c70009ad3827000032636270000324648004de324648004c63246480010aa5c64800192214428004c421442800112324648004a09c1378004d69ac002670709ac0008c, 0x5b40e81d0009c53880050a9c5388005b4b5d69ad25a2a1400263508a100013b742a1000037062bad410000549e93d0004f05ad3d0002da4b4968004f04d89b0005beb696bad35a4b453c00011812c258004ea3cc79800, 0x4b296a15c187fe888a8a074c0f490b9ef847105392862f4104ca2522a6000e799432800088194328001451cf39e000d788553ea28000892f45e8000302f45e8003c59f4975250f30964d896a7a504a100ea860009c40e81d, 0x1829761dced3ca788fb9e84b29681142b7fe88a28a0741068d149f94a90410ba404c00880043a8a0894d18004a28d5fb0229a87892e8220000603704c456f15151fa49440e01c112a73b4d1cfa4bb0e8f29e23ee7a051a1b, 0x9e050d5ea7207e115750450001a41f83f0008fe00a721ce19143000390190320003d239c73800118be1390009db3b91a80026250ca18000ca50ca18007d6480263c54527e4a5c107fcf752018e182000a98180988ade2cfa, 0x3e03020589641a1740041747909616c424302580002d062178331100ec0c01a0350d80683402b496885f59f77ecf740a8cb1a6b840a29812035c4b0a021e6b93caac0f0629558bb53e3dc6cb100280022d424410a3c00235, 0x3f30127f85d0000adf2a4b358051ed9f77ecf752885d44c8821d4514940500024b3580ac0a3db3eef20fe3f64a21761dbe24ab03516a2c85e1740002b7caff925852028f6e1d9f7494fd9e43e2874944fe05d8a10367f9ef, 0x56051f285d12cfac45bfe7ec69d09213140ffd049bd34c7f4600007d68e2231e445afd0500007fc7dde43dd3f8599133ff7c3019161e585d048f3cff42083a0c1e445a8ddf509600092ded9f7790f74fe2267ff01a1d1e5, 0x6a2357089020c9fc69a9835c35d3c87821eab0c52ab176a7c3a2c34ecfad123fe116fd8a2be57e91344a96b5d812414af95d6d889907018c2e1cf3662140a4000650ea0dc348ca0d65152595a0ee9dc200575f615c0024b, 0x7d622dfb1a728a301e2c3c0ae6b53ba5f4ae1005888d2b034d70afb5302406b90f35c9e556078314b0d55939176a0162a9f05c0907a0294827ea08a2d4550a0148000d63281801a0ec4403282d0bc0bc188370ea19836034, 0x41d00c148a32f099c17040092e200c00040a6dc248004d610020000192dcc2000040ac141700086d0e014829000004148290001d41b82f0620b46506b0cc178880760600d01a8650d81a03186903405015be57fc92c2e896, 0x527bc2b85d49a0a4000228af0850585d0000062985700109a08a163c9034148000031781100078a0602622b2a60886f3db7d6fd0902214710f1ffa24412305f98993ecff9eebdc31c50d1acf050c5f822a8f49a3ca11a3d, 0x476f15e587944833214c3c8008ac14a0e3f4f4dfa1f67fc1d11acf10ee1e10b4253e4a6e214173c81e4000773ec1d1ff40d0ba790f94420f0000fb0743de7d42e877000f2dea0290e87d8a5bf305200000bf50e80011acf1, 0x1a6001692d1196001028c01800002f1dc180000588eb1760014510e162000f489612c000e709612c0003301a554258002353caa20480000300891d92078a1e506400448975ed88d0f20000088d11a0022550411a0000c022, 0x2724e4002782ee4e4002ce20c4388780021443887000360d548700040c4280007d5684180006908610c001a5048090000690480900007d3403d0000011d63ac0008b9bf15629a431d600098b041ae000d78d31a600065bbe, 0x1a635c75a172a212c7a22e2e405a07824086c1c878bf5fe4e47e945216e113812e7f054d1190f00098ca99530004edcf9530009849712e0001d49712e000534d290b216000358355e85140014d1fa3f4000651fa3f40002a, 0x33b3e614d021a70a93e2247cc5445c84b49635c75c0f2e40593a02417e36ca29f64e0fa9c21532b0000b699a2a6000113f87a282ca28000f20601123b240f1607400448241f3074a10788ce8963f13e6238bb4d2301f442a, 0x4f0400800000e8fe0f5c5b2b00008427421e00000c552100000c02278a4811d87921e830ac4ed7fcf98f14f98530a93e1084f70941616889c7e43c800448421119080000601110f4181e51d92078a258fc269180969f41e2, 0x4947da07c1a42f108b59772f05a4bf98a00066cce3a22fe000449692d2000181692d2000e79782f0000881a42f0000449772ee0001817f2ee0008013e222568b58004c6568ad000276ea4ad0002da444888004f04f89f000, 0x172470568009f30aa7d079030f140115802d4092e9a4000b080101648090a281a000008957c578b71652719a000060114f985488a7d07978b11c8780202c976813e60e88b8f699d2b060d05a2381500a1d3c920c8411e240, 0x85b144d18b90001e40c02215a13115beb3c4379ff2223f096856800030088c50ad47482d11c0215a0000c0790453e61522231466a7d3c53406908405722a85056bdb8a07a2813fe7ccfe1e32433ec5a0fca4a7e08c20ca10, 0x60113c515b0f06f4f98530aa7d1150042f00b23a4ba6928127c0e82b40005787e8508a80015b0f066079030089e284c456facf10de7fc1d27d1f83d08d4f2a5a9e30350521417282cfcc501bc000264174a88f5149fa, 0x9f30aa7d0bc4446292ed027cc1d2841f84f87a1f410f81c92cc195842e88e07c3a30ec1cfe2403f29291e4218771110a8bc0000586f16800415e1fa4331400000c481bc00056bc5800f1cf40bc4bb0cc5e0003d08c5ed8bc, 0x120789ff0743f08d4f2a5a240829e6bc84450ae79a279e30350a0b94167e6280ad00008a000907d6f6d12090000788480741200011dbeb3c47a1ff0790000603c8ad17813115beb3c4ff83a1e8120060000ad0f2060113c5, 0x21e0026fbfc7d2929200bc3f2f25e9c1044c8321bc0046043c004d49ac6ecb9bf58ae7b85e0000e88d5f59204b4ff8113db448830f89ee2fd1745c802426998ddcf19ac1746da4d7e9108f20b90013da200b90008ac11079, 0x1f5ea8b9001350878ad0008ac0c0220f224056beb4182e66a10f120000a5bf33ecf51fa1fa21e000113eb418481edbfe172420012133773586dbf41d083905c268b243cfa8b9000ff11221e7f4fa509cdf02290087c59, 0x9f6039a4000874548a90009d4548a90003dc7c0f80001a1900f80003e07b8f70002c47b8f70000687b8f70007a47c0f80002c46e0dc0004c44788f0009d4941280002c4d91a00002316b173000768a594b0006bdac94b, 0x3586b00013b75c6b0002781f05ec000302f63e0003eb240f6d1422431c84c6dbf41d083a1340942437000138172884a5973592680943ff4124802288f4e4f5983aea03cd406e0f815313d041a44508921c98e42484e1308f, 0x7d6f6c90238442ffd048ad7fc968478dc9ac6ec0118e0f2892158790008adf5920120f6d10a387fe82456a5a7fc1b40c1381721b8a58dc8568fd1dc0181e6390d0db7e83a1071f984d069f99f527c4451e97b35837000263, 0x806a31151dc0007384c0980007a46d0da000428de9bd0006c1ad1bd0006c91343b4547ea019b70010e8c3a29364001e69ac40e6b8004d69f66ec0108f1b86b0000019c63700000211e23c000019c223c000904561b836818, 0x2702e43c9e27fc7e12d1e81208ac3706d37a3684c1dc3ca735031c6104878ee0003b48790f00028cc390f000390718e300036081903000370f0d0300080048215a1f1acf20ffa0781a858d61dc3f51461ba203b800213215, 0x40a6fcdf8004c4c612a8004c68f91f00010ad6d1f000208874490920000040a0140000609c23e3cac1c538830c0794000f70c01800027510620c0027514e29c002283f03685109847e950000f759e8fc001ce14428800018, 0x4a80b8f2bff81a05041a1637e0646c8f347e6fc000b11b23640001a1b23640040d82cffcd61bf41c7ea0bc258a28f4f9220884f88fa9bf00099c4942642b00de523d57c8f92a9bf4ae97cdf80050add92f8004c4c312b800, 0x4d426c002751362400021f1061803c8000fa1c8390000cc1c8390000fa63c370000301b43722b1201e4f13fe3f0968d71b71724e0dface20cd40368000f2789ff1f84b4480f40904561b8368181724e0ee2287b0f21039ac, 0x609c0b959c418393fe0f463c390000fa63cc780005e63cc780002e06d594d4324380cb34531e002810182713e4f44470e42ed2a4004203a83900028c3a8750000304e05cb500dc1c9a28da0f2f19038901361c8000f7, 0x1b46f4000182702e4dfa1e0dc209031dc000768df9bf0006bda51bf0007a00c1381722ed349bd14e1b8df9dc1046f4001af3b8770000cb77a7700010a37e6fc0021c6366fc0019278cf59ef37e4506480021f1acf20c3192, 0x47c000a332947c000a6a2b45600098ba34560010e88610c001283793c40011992624c000a79dc3b8000dc3783b80011a1312a054000233242484001c80020540a8000304e05d8a70f21e4001e878cf59bf22837a260e69dc, 0x2aa7a8fd1a685d0f96143f11057a2e365368e647c800112220440004684c4aa955000670e91d20001d9a61d20006e4491c62702e5131212a0880ee3368a27e9251a624d0f96143f3c457a2e0863a48f9b28f91f200115a3e, 0x84c9cde53ef3ec618002264410e228a4a2aa000369207d74080c1389f2648f444737a1e52a0f91f2000903eb0db408c91e888e6f46b21f791000ffcf927a1c80c1381726e46d09839a054e301940c4ac370f91b074a1ba37, 0x44c61a1c42e7be5a8fca4a84afc0f5a474610f8b50004f05b4b516a0009e1b61860010e4fd1657943e40006d9f2060903eba041c87c9f830c1c80018678cf7903a28802618001207d6ff93e21f802618aac2f8727e9251a6, 0x85f3b6841ff4b87f0e9c517e0148fb40d79e90d0710832a654001fa34d099399d300089e76d0844c880aac51307170ffa4a2108552e45d0ce6e4e3126242248c91e22aa000e41d3324001ff4ed2702e5ef1bf451005838f9, 0x9f33b68415542100513a287bc554003fe0db3e40c0ad33a1e93e16a2aa884aa8000db3e40c3fe15a6743d27c2d489e00ced0e44e05c95585e6547cc393a4928e99f67de5540006d9f2061ff0ad33a1e93e16a44e1ca00955, 0x803408f41f888e969f427c3b8952001ff3cb0bdf14373ec928e9bef4d40012d226440f85fd9f63ca0005d9e53b80000c13817265510beb3f09683d18f32a000cad027d68e104bff32a001e32097d67a0fc44737a6540006d, 0x41c7e5354114ec000111ef21315e10a0b4d4001ea3f43f45540006d0301c8aa9954d46f5f590f4703d92d44731c84c6dbf41d0838fcc267e6848f3c0309c1c8005023d07e2239bd37a000368722aa6540c1389f288513beb, 0x43a2783c00085ef8a1b9f63a60643b8000db3e53b2278021c8113eb2408ed124479e70010610f2aa0a43a25a3c883822bd30ee1e2221ee052000390220da060debeb4768903dc478009990610f0e88d6789553c90b513406, 0x9f29d913c01053408f41f87cc1d223bd86fc1e93e1dc31e2612a23f800828ff87744cf84fb12b7f61e04f0b51900a400261190320001e91903200011716a2d40006865a2d4001e913c278001ce13c278000660342d44f000, 0x871094f5a4787c9d8002004488a08b4384989d8000d87b48b4640009db421ff138172f5c3c3e03fe89a1c1f94945dcbc3cf2fe5a45a8002141e03c000360d2c3c000044fe105bcf7933c511cf30ee000390220304e05c86d, 0xe4f981101816a8ed3bc2e44d0bded22d16a0011d2768a0fc1252770008c11d4504ec00113c019daf9a841140441ed344f116a321132767f0f3d058b50013b6842107ccff8112767e07e9251a687015cd5a76000840ffa76, 0x802fac7ca100f49f0b50290001f4d29931f2000390299daf9a841147fc0880c1381721b67ca278028410510f33a1e83b9f616b11d1d99a4ee7ae17057210899219d21f22d4000297fc1b67cceda1089e00a1021e9f03d19d, 0x164000008bc178002034254225a8002132702e61a8dd16a5e21b0ef4230946e8003b42d45a80035ed705a8003b42c85900035ed445900039c1c8390000cc2c8390000db3e40c0720440a676bfea10f985abde78c8a11237e, 0x26000cd99c7486340016a02604c0008902604c0026f2d400000924248000e798d1ba0008209712e000e709712e0001105d84a7b905c591780026a3fe4b4b24112240e88d423a130044e05c8b21ba6b4b520b89c9022c8bc, 0x544fcc098009f3408ba81e0000603682981884e6a3fe9f22ce0a8b90441d11ad0208efad052bd4768912d4475929c8229cd07e1c97501e16489ce32061e82f12021149afce1743825625c6e9f235a4922129b89804d1e18d, 0x9f30566a07479881c0c40c4262cd1c2218c111d8392346313c39a120530dd1407300092c91c3905200036cf90300a66a40c82a2cdff213026079f59204708852d4477fe115eb307246fd2278e80e682109403872139141e7, 0x664e05cc5c49a84920c5b85e31e2684e4e48ea0a18d000670638c70001f4560ac00084cbac4f8b8904ba80044e8810443934c5d4004f982b3503a3cc40e06206213166f598392345d13e23a084630990902986e8a059000, 0x49a84920c257b431d3925a24082a2d82241a81e01c133c82c8000180db03109cf9167350098747981cc5922731a8810442f84c13926a3c8b61cc000130301b6064f91673503a3cc82a81c398b22ea93113a5a426ff80f0ac, 0x1b67c8b3031031098b927004c198ac82a078398b284c64e178d844e8a118c3586e8b8febff3260000c06d81884e6a3fe03d3e42723c7f916cf39ea48111c6423789864c003fe08a8212d0224146340023508f351ff40c, 0x3b4668cd00035ed84cd0003d23d47a8000343d47a8000261b66a4f982a2cc0f07346a11c0c40c4262e49c0331582ca1318d8268b9ff19344c66913a2085c0890525a178901ecc4c3ce7c91e4423260020343641a9022d99a, 0x762748002613126240008931262400224427170d400039e6a0c9800112608c10000e68d4238180db03109cd47fc07a7c8b382a04c560332702e45942631b04d171932408e12d0224e48ed121cd1ea2d4e32063343d059000, 0x85e31d18a281e82c80010a1e83d0001b06ba3d0000130db04d170b20e68d42381881884e6a3fe03d3e459c151580cc9c0b90448292d2721787345a9c64808452698232689decc4c8b86a2171e7312818e90f4178000cd99c, 0x3603b076000370f10760003d23b06c0003902f05e0000bc7505e000426b08590000db3e66a415166079ff07346a11c590454b4829038220e6000590730301b60621303c04c560332702e67cc131788e1fec5c3c8849208d8, 0x44d0b90680046b3c276bfa41a8340020b474751e71fb41efade89f741a0011da3a4168320d9d40008d6784ed08a8292d1d20000609c0b944e8a1331294630d47a22e178360540ec312208d40003b4624c480028cc68c4800, 0x88098733f62b0198182702e436cf99da8d6814f09e26a2008453a4df90687b4d02d5379f67a67e4778b5000f51f120e200339131864769bc002634768ec0013b74a8ec0016d19c338002359e1005054ed41a79cfb3e2, 0x3f4821f520d0000609c0b99f23bdff1f837a9689e9d20006743d3491de000098733f62b0198182702e4368b50e8f99174474623bcce87a6922d4000741de7d9ea20e3f4f69133f03183bc000227f0f4d071f97b2898c88ef, 0x3f61b67c8187ac0ad17447462699133df85879ce98004de7e8d340334c000d31d35846980043986e8a1378000020ac158007fc2d4098733f61b67c8184b481c9ec0181ef591421a45d11d3ea3120b0dd071d3834868003d4, 0xfe9fc000cb0fe1fc004254f2821ea4263ea9ec003fd4f29e40045c84a7d53c8007a6fbcfc9230001b67c8b53a64f513a210261ccfd8180568b814c475850f518ac134d1711002900089c0a12305313d10029000ff809873, 0x662b05a9d20313e4590733f64e05cbfe43474d10a2727b004149234f6838fcbd484c7d62da7f1b6848ba8c7518a003f82900098d40280000215af28000083a132278020609c0b931c421059f181d175189e7238856170f4, 0xfe0000c06d9f22c8098733f62b0198b53a483414ced46b3c2789a880211503a5a3ecf4df0a0e44d09a019ec3de7921e8290001cc099fb16a1b4198ac3a48367c8180527d9e99233f28b925bd988e899189a605200036813, 0x1deff8f41f888ef60ee0da4a8734e334940c1b85a80005206036cf916404c399fb16b409e787f41d0983f80005206036cf916404c399fb7a6838fcbd484cf65134030fe7bcf240d16a00014873026f180ca2745c92d60c0d, 0x662b014bc616af50fa9f60e88862dc257fc89c6da2632300cf504e886980f884e0007d9ff40185c31cf542f8308486da0a87e980f88db00083a0c4114247d4c72c28b682c6d80031879cfcbef18e0027ca278020609c0b9, 0x2a1135c19261f88f86e8004668d07e0fc0005a83506a0000e03506a000215a086a0000e01c000070410350380007383506a0001d43506a00099c1c038000898440db1de000cd99c74c36c000180db3e4590130e67ee1307f, 0x4b49304ca270663760c0a257a8284e0fc89ace00606216cb91738430c4000360b616c001298b616c0010e8620c40011a0620c40001500c0180008b8fc1f80003432c1f8000f51f60e82645640040c3b15ea0a10e37616a20, 0x24c45d06a0000a5e32270268b8273d80c41880001345c1cc0c06d9f22c8fdc260fe0cc5602978c2d5ea1f584a7e4fb0747fc89e009381729683c9cd08265077c2e3d50bd101212a01a8310c70c4000f51f67fc4acca1c6, 0x82e8c4f3bfe7e07d8310000da04c198ac052f185a87f0313e4590733f64e05cc267a87d8fabfe0e9095109f98b618a23c0d4ca8c4f3a158863412204e4b41a94ca671e80b9382554ae24824a5f0f26f0270000027403c800, 0x3f6838fd4253e41891340680463140c3e884a6d203ea4408f22606200140a768189f22c9ed0e83c90fa17a314510dc310000fe0a40c06d9f22c8098733f62b019bc644e2d42720e3f4189173e68c09e51023785e13800447, 0x84cf50f79f63ea79212c033f28990928086d0fe2e8573727185a9503e28845b37f4b4070352ba1740700006b194bf45d0002d40700e00039e0700e0003906d45b0004684c4a20b500004d1704e9da1fc148180db3e459073, 0x4250f54e2443ec0a4148003380a4148000ecd3c148002140700e000360d380e0000db3e40c0130e67ec590290fe13a76d0203911e069e782e83a133d43de04c0006d09d40a7687f0313e4590130e67ec560332702e517062, 0x261f2814473d1421ff01e0300a4271f60c489a1d8bf2cab39080731b02a04d8290007384e8730010e9e49f90c4001e522687461d252307e01380006d9f204c3e4473d0ff93e07a33a07a810180662b0fda3103902e1325c, 0x4b90de269f8446fe8148000db3e40987c03c062239e87fc6743d02941c7e8270331587ed1881c814f5df3bf00a8221132233ec1fdf4977038000cd99c75a1fc001cf0a8150003fe87689a1d1877928c0fb3f009c00036cf9, 0x3f40a61d81ca04f99eb2384411444e80044c8382710030c8ec3f8002dad60270000db3e40987c03c7e90701ca04060fda2e814f99eb226470f68149f67fc7e12d21f85e7a95f23725517161029000f59f33cf4104f627a4c, 0x6036cf90261f00f1fa0530ed072268144183f89d59c7a0fc0da1a0df907c0f1d503a0021713a0000c06d9f204c3e01e3f40a61da0e44d0288307f59c072813c63be2fcce8741a00011c2208a22fc0006d9f204c3e01e, 0x261f00f502030ff8ce87a1a102d1340a3f30e8198ac45c96068000a10ff8fd89d4207da0d06244d0ed2522d7de3400019b2262740006d9f204c3e01e030838fd02987689a1d3c98144183f9782ee275ff19d3ec5a4bf829, 0x1b67c8130f83404c0da3f06e44902903807a8101881689890c0a3f30e819a2e1baf99eb0871ac540e29e21d03fc4380029a3fc7f8000ca3fc7f8002d43a074000070e4c740003b43746e80028cc446e80005207036cf9, 0x33805c0b80005e05c0b80002e06d591dd1c0659aa0170001b67c8130f8078439fb1a07e01481ca040611343a0c47e5250dd1fe1d0158bf7e4f1a31a0f1a0000fb09d1fe0000981844d0e92501c0db3e43e5027ccf585f8dd, 0x8024f50808721c200370d0038000d78d01a000065bbb1a00002f0661002000010a10e21c0021c62e21c000290db3e40987c03c060439063f63421da4a24d0e82a0881de05cd48b703605c00035068da80d8000fa05c0b800, 0x5c36cf90261f00f01859c418fd81c44c138c343a3f21b843a3b16e6a40d81c00098c43887000215a98870009889286e0001b67c8130f8078fd90659c0700b8a71760a68143b806f28b2a2d7fc1d1eb1e83f09a52ca5a, 0x4624f623ce69d20a4000017ca078000130993e4901803143d80e0000020440b80002337e70ce30220000c06d9f204c3e01e05205c0e40b44c138c340a3f29561d033158a00538b73522ec0980006a0d1b38bb0005b5370a7, 0x7b0828705081ca000460e51c0001028dd1ba0002f1d11ba000588bb1760000d0ee1760013a8aa154000330aa1540000988d0993e68102945d11cf4231a10139eba0a4450043680000312427000026234264f902ef9a293d6, 0x1542ec704477b037513a283503b87b08221c374000182702e436813a08234264f90528b8550bb88e8c46e84e1ca89d140ee1e82087b10e1ca000d790e21c00065bc221c0003e99f1ec000850ee1dc0010e31e1dc00090401, 0x7ae1380b00287a2349043f58407a6a01746b390f74f02384150720b7a8ff0fb10e00004c0ba2e0533a46a0e500004c0b84c1ca3506ea3188e8ba748dd00004c0b8e59c88d6784f19da0609c0b90da234905040991482722e, 0x87eb080f4d403141036bcb27037472c4787a8c4324527ae4387b2275830061311c41cf3e0b9e70da0006e81309839623a318a42f27c818270190540d817252cc48f61043b07b00002613072c474633e436bcb1ba0609c064, 0x2d03747b45221d0ec5f91300089c2504a000f19838cd8a28205f10e00004c265029f20580143f48d0fa2e9e8487421eb1ff4290047b000026132814f902c00a1fc4787a7a121d088a4f58ffa14802374000130993e40b002, 0x410508a1000738508a100004c264f90304e0320640001a42a8550000700984c7d740a7c98a2d03747b45221c058011ab8bb0fd6101e9a80610b84a44ef5cf44000ce44d16c1a85a3383f8ce0000700984c7d740a7c98a, 0x1c4388000856863880011718831000068662310001e91c4184002610640c8001e91880c8000a10c30b8b911c0180c89080c00045c9092100018ddb921000720190320009848e11c000224be91c000738308610001d430861]
private def c_0_4 : List Nat := [0x9a90290720b8170993f0bf0aa0000e0130993e40b00258488d0c45b0640000984c038fae814f9802c1c7b4520aa374e68160050fcd5c5d2bc35cf40d8150f5c3200c0c00c8308c42384ce170e24300300016a1c438800038, 0x64154e3060417095e49f6190fc0a82203243a22e2490180000986d038facb40f68a4374264f9314058012c203c060579f6190fc1102928b81800001302c0083681c7d65a06e84c1ed148d5c5d7ae0ca815089f26296101e, 0x21c33a0080c0ce772841133f08b4f2c2f0180000986d038facb40f68a4374264f93154080c40160e030fc1e585e14916c51018000368132d00302601c7d740a7cc0160e6e4490160043747b4523571746b98a58407a843d7, 0xa040727c8160050fd61401415420f41f888f0f9ec15e48d148190150a41556a85a0002302a8550001a42d055000230290520001a42e05200015cd583200004c2606d038fae814f902c00a1fac2030628b40dd1ed148d5c5d, 0xda071f5d0203d3500605a444181ef1e83f06f60020a0c8409e8c0b41c0300000c0da071f585a44404c265020c0f78f44004140580143e3f13e56101e9a87d8f93d284a838320000260580104c9f287c8a8600001a80984c, 0x4460103bc61ac7e28406703d3500c0af3ecf3c20994400f642a0ef17e000113ca7f2880578000260580100c4c06001104c0da071f5d029f30fc0f40142e87def1f837a19205bd22047d85400078c5d9044510c80000984c, 0x3804c264f902c00a1fac20dafae8100c0446002726048c2a103bc60c0358fc5080cea661e8bf022fe51023785e03000001022044003e5023350fb4e441cf3c088000260580100c4c01327cc3f5842a03681c7d740827246, 0x37a7a21dc000fe3a80c00001804c0f4d40c01b467060000234fd86d00004c0f4d441c0300e04c9f30050820fa10f3c33beb1cb11e0b9e70ce0000980c0993e600a0f0228428401e9a84196701833a1e8fc1df7c41fc33800, 0x7ac7f907c0119c19def22242e9803380003004c264f9018f1907c1a802071eb1fe7d60580143f03c7a0fc44787cf4916a173ecb12001450ce0000981e9a8030832ce0381300c0670c0f19eb1763fc83df58ce0c8089113de, 0x533a5f5c473d00600000c0261327c8670c1005085080300700b00287e2a0f8bd849691921beb09d0f42b9e80b46560c11345a060000130993e4338608020600b00287eb0a2e9c1486b045400001804c264f902c00a1fbc6, 0x3e6865ed81c0010da031f90300011a81308f3c0fdce402e04c004ed42080600bc88a4798f19fb88e5fa6b41f376008098000261300b81c0180611ad029c93c1f5cfc0180000601c0261327c8170ce18200a1041f42273018, 0x7ba2a05f8678b7131fd02249425933a691901003709238e339c91c91ac00142b7119c00131119190001f13fb44a2fc003eb7b6481120670442a0001e446efec338002408da2d822446180001f2430f842d00026255014800, 0x3f5084f7be217efd22cbfa33a5786e8580a26e86b00041c99d348d84e0100801c76fe5686e8dd0005b4cc0dd0000a86c0d80009e0c20d80000311acf02dea9d440479c805d44a680313b60701c3c616830445052791f1226, 0x1c40011acf02dea9df5bdb150891ff8224422a0003da7947e86e80046b3c2720172de11d442894d00606b42a44d0bcf23da7947e86b0000193b51acf02dea9e0701c08f3900ba894d0061441e3052168300d64b50622320e, 0x1ec3942c0513741600015644c99d348401c49c0e38e56fe084728002625707b0002ac898ce89d4ce9a4200e238e39406821732dfc970e80009c4108210005b4108210009840680d0002300680d0000dc17b021ca000462a4, 0x2ca6e48991924c540491c5234e48e511c000941b811a000720db1190008cc8d11300088d1cbfa1ca000062359e13900b96f54e11e768dd44d0a8f31567ba2a0ce8e841c7e9f52251a40891cab17f505e081f23d717484112, 0x240b9a2d0430a60d80400006cb201b00006c0d80012506c0d8001c806c0d80019b338b1c928000d214c29800a047ce229210000a8040080008d6781e47ff3900b96f54f3b51342a3cc559ec3dd1508bcfb0e504434a26a4a, 0x7ff3900b87a01059479c3b06c20d1f8080002c41b036000068730360000305407a3ec8d6781e481a7c1e43d83deffe720172dea9c23ced372260899192d82844923f1f839c0443b3f4928931c1388fa48d0612425884323c, 0x109689006a473170110c33724645a8e60f2020001c83b23980000c2ad3b4f32674d2364798404f4388e38430a60351f88610630c0006b194c0c4300016214c2980005430c2980022e10c218000c6ecc218001508d6781e4, 0x14a0003b33f14a00169ad25a20d40000c130368b60a11f88fc8c8e716e3101a43b06a2948c326068001199182300011992214a0010e8a506a0001a8346d20d0002612ce4640011c46b3c0f240d3deffcb7aa79da798541f0, 0x2388d6781e481a7bdffce402e5bd538479daf60541f006899d348d91e61013d1c708614c06a3f1070ecfd1c1388294908b71f85c84304d01a0013884d09a001358fc1f8000648fc1f80003a9571f80003294716e0001a8a5, 0x20c35a784e402e5bd53ced0106300c20e3f2f64f3ab73cc2a006c2017b088f78530013b42d12101a0011a84759d3c2768583c9034f7808854034fc1ee7d6f6e1f9201648462d04d010000064458b28f02680001802200c2a, 0x84279cfcbe11cafa5130a30c0895ee8bf89a1e8f61652102602895e47e6e83082614a144001da14a294001af6ac294001a504c0980005380604d1a84720c35a784e402e5bd53ced3de8540c0e844c33c2c00001804d1a847, 0x3e0375f521b44c85512c45850ac4300510013b4c61e646b3c2720172dea9c2381c0b4036109e73de375f522642a896143fa0c01600000c0268d4239061ad3b4f33d845e55829cf09c805cb7aa759d00c2c40d8400702d00d, 0x5198a0e50006c05e8bd0006e1e08bd000720528a5000178eb8a5000428308610006c1ab8610001f4d505800003029a359e13b428c463e67c21005100003009a3508e4186b4f09c805cb7aa79da145071fa318162101ef, 0x2e5bd53ace9da79828beb7b6481120224420607444623016a229e7232fea108bf3de144001fb3f2fcc8c8007b68d67816f54efad12047840980f79037e8460002198409802c0f00c2284528e717a394400e8000768728e5, 0x43708622a0e23279e0c0dc0008d6784e402e5bc23ced0310b934229512f64f38d60013526c08f000008478dc0a60011acf09c805c239060273b46b0530a30aa17a263190b8fc9e77b21440000c0a604d1a84720c35a784e4, 0x5100710c1e30c09688c00046b3c2720172de11e768184d0a24c61e641cf612d4038228e543a1581a3a00000c46b3c2720170a214cdd88f2dea9c2390659c04e76c2f1ac89867bdd7d6f6c90224044639109031d0fd2231ef, 0x2e14cdd88f2dea9c23ced230799ec0a87ba968dba262708e543be24a8ffc618c30008d6784e402e144299bb11e5bd538470273b46e0e8230799ec3dd4b46dd131382408e543be27d6ffc61a541b80011acf02dea9e76c0e, 0x9c805c299bb11e5bd538479da2a1ee9b744c4e1f10343c836479bff47e20c1a0007d6f6dfa2243c8089ffa211d00011acf09c805c299bb11e5bd538479da30cd90184d0a24f30a87ba4e12a0d91e620d1f8c30008d6784e4, 0x18630c001af6c630c0000c825011ffc0d42c0d0004ed0260d1083c80a27e1f5bdb41808904a217fe04c0040179078c288000268d676cf02df391538170a214cdd88f1b88a8618d61d07e06783444ca21f11e40680011acf0, 0xa02f161543c2aa865121e4183071f9a0e836a6d269ef8420a000108302174003eb4428581105d0ae3d4392400b03c0618d67e7130140942480a0001041282500016a0500a0001cf0500a0001da1ac35800146642358001da, 0x89809c000f70e41c80006862c1c8001e91be110001a504e09c0006904e09c0000c2873b4fc0138253900b8340a278d392bd07eba8142420ba480350441740a0000690881100000c0260d27201782501276beb15a4801405d, 0x5011428c013cd11c262359e304a023eb484174138e04c08652404404e00279c35088000060138253b4fc02808a146009e688e131f5a420ba1a8560332870101f8ba57409c110573348582242b14439c3909c83702114a23, 0x838880fd44d1380001122a46f1344a000854f74dd88f088000064124b41766a2423da43c1400001804e0940446b3b4fc0289e2116008513cd11cbf04c04e4802ed01484f1466155432892200223dea3c138000193b4fc013, 0x46b3c20216f54e866101f081d3900b8479da481f5a424c08e5118ed7f8f50f3a0e8362c80000c02704a024ed04ef61e41ff8a40a10502240f3901a05346c111098b24c06b10cc351290721789c41c898c60270000301142d, 0x42c288738e504e000062359e13900b96f54e11e76c048240d01405d4327e0f1a42840555271e43df1100c0000188d409c0482409c23cf02df3901a2a702e866101f042c9380c0b20ba0a1211e32aa790f7c4402600006412, 0x30419674f09c814c0b96f54e04e769f87b09684799d0f46ec2c42a458ffc30883000184738360c2002769f84a83cc41a3f0c20009c0b968a1600023508e060832ce0db3c0b7aa79da1740e0581e1080309f014a2f5ed880, 0x1d08388cc183ce20c0000c0268d4238180da09c418b29e05bd53beb4493900bced210639ec0a80b490e22c2141c4660c1e71500011acf02dea9df5a24840289300b20013900bbeb44808910bff1407bd20bf41440011a847, 0x4488652d0220cf118819ec7e8288004ed46a11e784e402e974fc3d80a65bd5381381b0811605a089084fcc3a44d0be1da2d1400000602746a11c0c06d9e13900b96f54e04e768837d6890112217fe280540a249a90622c21, 0x2dea9e070a201a168c1c5b4782880040e9da288f9a352dea25342889e13900baa708e4812d0a83c819dfd822448134f92180c42880000c88d060819ec49a839f53da8b3019128a80000311aa8881d3c0b7aa708efaded920, 0x3f0f60502430084200200001804e76a3508f3c272017106974fc3d80301b4502430a6968479bb04e0222343149a7b1092158b20105f80400004e76a3508f3c2720174ba7e1ec0a0486288041877c279c040009da7e11acf0, 0x4e440e0e42f8546b627a0e8368a61c44e44a2880000c11a20e0905d48420c0008d00804d081fe0da144279ac106000060040273b602210802f20289f83ccf6e239fe0da234d601800004d1aced08f3c2720170301b441a5d, 0x1060a1083c80a27e1f5a0c04482510bff008000060830300111aced8241740150102cf14141f87d6554510349e211466401038890f34400445f8f7a8f0500000608382417401016a02f16768283f0554a1804026144f21e3, 0x1806107ce402e14dffced0084827f9fb7d67e1ec01302823cdda1046a5bd538151b2186069f030602110431144002768d91b420c0007d34a65c1400000848009ced802f20289e63f111df584c3fc7ecd60180013b402018, 0x273b4904ff9c805cfdbeb3f0f6206a4387e14c221f07fea2c041ef88c16c0000c0084800c4ff41f3900b9fb7d7034f83ff42105a769f87b014d1a96f54e04c11015028364478613762893000d0b479e2dbe10b635406800, 0x193b4021200313fd07ce402e7edf59f80a6f600980d458111081b71407c0d580888d0c509008000010900189fe83e720173f6fac41ced3f014d082352dea9e0b3ff01a8e42206136e16c068000180610820f82c01006a39, 0x24004d1aced0313fd0820f050b38b7ce454e05c299fb7d67e1ec0d765620c06a2c088020308582702e42da544d20b8378805c40240e8431ba618040004c2024048001180240480035e1bc37800196efc378000fa1bc2d800, 0x8ba8652401d1c02ec270f4158010001430d44801faba1740740000c0260109000d7d692dec14301104922c040d48d676bc58685282bc5d432330b7cf10681453903f5742e80c000018022094042cc448f68cf01a0000206a, 0x1583d0170003f73fe0f81d000011eb80801a04e2e8180000320241248a859eb01300003002248824806844003e279a00c3f9fe130fd80d001421eba01010000064ed0260109000880904806beb496915ec018a024e05c857, 0x3e29801f800018fae2e80d7ae380f884e03b0101713806d0f017000018fae2e80d7ae7c47004e03b010198570080b85c83f78b0f1418ee15448cf910746c2522189c3ce0b80007d07e0fc000660e00fc003eb7ae38027033, 0xf600200d40303a0f1e63f70048084c03c83d6143f78ca65f32c138283808bcf3184ac28a261101502d86100066cce3a00b6000e78510a2000881900a2001f580405c04c1f8081c01393000d05c001f59fb03b351ff0e0, 0xde1300bc520a27f9229f178d39a1fac13cd11a2e44746f3a82dceb0a20000085b0b6002764530b6001ec00409807a1a0398a50f8ff2453ccf1a00ac138283808bcf3184ac28a261101502d8510007ec0ecd449ca643a06f, 0x47a8aa21c37212270003cf8427c84a000019048c08610991742b83420e81c381f241af4d071f981309084888000004380700011560fa070e00002bc3d87e8d8308007b01442bc5d3e20742643d87e8d828800018f6002061, 0x31ec02e7d601028c0482404cc08578ba0343084c1582211b40140ef1a0e9c6128838ca0411390711ec433e4224918a01782887600d0001f4cc8a200066cce3aa14000130889112000449851120000604c41c7e60e3d4, 0x7b00104685d8241b66a40c358ff83a1fe31cf580c24a89f0e51002e0010e227223030000063d87d60100c00d11a174844123e21b62ecd49ff0320f1ac0e900500aca3ccf581721585b0dd1500d0000322345c4548821b82e, 0x7b0f982b85b3fcf1a732c1113058f343f3e3089073cf82e79c4e0009d53ac4480002e131082019f90062904e9cc8e623a369d416e7586f000fac1f9fb0df351ff03f000074379f18ba1bc0000c80904809a198ba1440000c, 0x266062e88846c4f60e8191287c9074438388f428800019030fdc12026174c086105c001f58047b00341705107e1300b8390df4204e0a287e2a05500d000380f8a601540016143f5327c62e8a80007991b44714400002508, 0x8bb07828c09410ff62e06f3ea159fe43741688e0400d00003222c5b47a1be16a230de0000086f0de00105c084148422ac2549c1bc00215441170288007d603525a4c4b9410020513f60fd013cd07e0000600405cf59f3412, 0x40592114a824f166a4d69feff83a3cc377005e41fe3ccf5a0a20105c8491045c01a000010168128222e24d48316e1bc4d41688e0402e000031f580401a92d265047ccf592e02e07e174844120da809e69ac802638f89e6, 0x5c0883a20c44823e844008786ed0b42a506159ec06f0008b0f340d7907f02b0000180080b41205c0883a20c9a9420fda5d4490001fc4547479dfc03f0000080b1eb480fcc1f800412f1910a5d9a8f3017000018011f580d, 0x180349006f0bb0488400405c0883a3e60ae8326a243a107ed2ebd84487c60008841ef1960c2241c7e9e7bf43ec220004017907984400001a0100101607e909eda130de2b5ee0744421bc0000401a0fc01016484f6d09c60, 0x418886841f80df14a74c1645e221f10113ed01df0bfa4462700000c8548995bbe13ce22000016004420b408d03d3502624387a8b0809e585f0ed1686f0000300200d2401bc2ec12110058469687b718075a09442f1806800, 0x8a4130068040b283e00bc845e7e03d914a109a2788590000322924c1380580101e02e130068049cd3a606c4745f0056143f42014523508876980fc2767c50ba228113ec7102c8590000780b84c01a010902093005a1e34e6, 0x1500000609c02c0080f4d4098034024520b2f60b44343f1421082018028da1ec474729805120e1510220b81144c8c1fcc318a08f02c8000094208a4f156b35107208810fe50c1f6820fbd180a80010250a85184860451000, 0x8d91cc161540002c84c009421084011508da2381147213808800018012842108020340f19d9a8b388307a3be2700b002098805179688688d91cc3d1448380887f82efe618a304791400880002c0082616821090d1643d, 0x87a288fea088a20440005913807a6a10659c0580100d0f4674260043be044fc3d87901bd0806a15511e1f22c3e70fd2315e0aa1396a852022000069f87b092c378160041305543f11090e17c3b87a8b4550001548bc270aa, 0x59c0580100d0f4674260110b10d0808558a48be23c3e46c91884011000131160a888e8e51784e0aa0004e04c008045e33d641e7fa008641508da04c478508991cc2c874139180110002700b00209816408a0f3fd00454236, 0x44034023d82d07e11cd088028401900002c0080885b0ae011f302203d3500b84c01a0c844bd82d10d2731f824083cff114a1100678a390f69a02ca267bf020fb20e22cfc116a448220c8000048130e4bb05900007a6a106, 0x7bc8653043e4721540000c824034f6d0119e0c80000c01a0102601e02c6743d002023012090b42702e42e9815841850b3c67ac6fdbf1f80f08653043e47204400016004130020117cc15c190554870fc088000980ca23811, 0x4547860dbf022c1e00000c8240c82ec0401a0102bc5d46c7cc1a3f70de000064120641760200d008f99eb23642c0d22ebf73e61640000c8240c8c085d8080102a8617ac8582a80001904a0200d008174c086142cf19bf1f8, 0x3c20c80000c836f3cf006f0000302ac018240c82e80d008f19eb37e40e7e0115084141640000c8240c82e920808044068040aa1643781342cf19bf1f87fd421ef4d44329814707883883a0dc0845288e28055000031ff23d, 0xde83a04c2442a1e0003cf82e78037800008f1806bfe3da0ca842108020466a1fb2408da06a161447ea28c3b440164004d49aa1540000c022034024048240c82e855802b082ca160af175039f3358ffa8420a0de83a0e0af, 0xf00005881a0340000d0f10340013a8590b2000330ae0b200019004a10841e400d3e8ff8f6c019a84196707a33a23c2a914022f18ef859044f982b85b0ee8e4fb0dd42b0910707f81108ddd1bb0f014c44ce60aa0020fcd7, 0x8a227000004a1045278ab5064841e400d3e8ff8f6cd459c0882b81a0b23fdfc077446f7c3c0000440c808bfe9a87ec02508420034cea0e3f502111bf88a07d8b49782ee5fc2c8001201640d0780340007b8780f000034319, 0x8a25943996c0822942a80022e80c52800022481ff4d40647ec2a87813801284210790034fa1ed59c068528a2144000061b90d4480020a2848f59668aa1cc0b4510000020b41680005e0b5cb02d0008d09895d154000fd208, 0x416fe6289f62ca2885100000942019073420ffa6a3d921228cb642314a1045100081108d0d8780000c802508420f22008117fd350fd914240034f69f40ab3c55a87846c27204c241450f5fb9b214686e119f98a068d05bf9, 0xa10842008117fd350fdc083f31421c20b7ce91917c4015c00019004a1084204bfe9a8419670113f60343d19d8481e0fcc50144881129a37bf0b21c0583c02b4510007ad0a0870ad0000c8025084201e008bfe9a87ecfcc50, 0x3f627204c0146c45278ab51442b85185520c1a90dc5b446895fc9838a27da2ea4a2ca499f795e3721cd5d0b22265b0c90ba1242948d0261766d1c10bc000984980bb0000045d0ba0000dc17b09174000e41be16400019004, 0x182001358bf17e000648bf17e0003a95b17e001318bd17a00042b4717a000062cd8b82f0001200094208a4f156a0c90840146c045ff4d43f6270514090aa2b85e45c44b1422da404311745700006401284210022481ff4d4, 0x53299c49032009421083c89a8419671fb01a1e8ce86a4947e51486e17b114fb0c8430fc1300bf182148618ce1981082f03e5c4198000660bc1f82f00011810821000262330660000d61954b0cc0001ac65308186001029d5, 0x3f282e2807e000012841149e2ad42a83242100408bfe9a87ec90236139024510ae0a2a65eb0904862f0334088707e433000240154288320094210840146c045ff4d43f689912c288a019833000018045ff08f3760082a920, 0x2302e05c0000049885c0b8000328ca0ea1ac3485c0b8000459608bcc282e05c000814e00bc0005b4570ae000440d10ae000ff802022065421080119a87ec3f408446fe0fb10659c0343d19d0b22b82c800338a3457000, 0x2001640000c0cc480020550454208a4f156a0c9080117fd350fd87e81088cac0571ed16dfc1f61ba86e234014728621f1e08a0929f81064ce2f06406e1822b8bd85c124338458263662edc105c00098c4588b0004edd388b, 0x85288c30158774180000047cc23c089bb0de1702985b9cc2242e00079e7acf04100b80000605506401284210802ffa6a1060227ec8a1209e2ad4330224721fa042232b0fe22d9f64303761f21b3c11182c8ae2f617045c24, 0xd4300600001d99f0600008742c8590009d44f85900048019011008ffa844d44210042a85978c1811b40d0a2376049f641cf3c2a800008165e305506542108401022ffa6a1fb228480110774721f8fb4081ba8982e447, 0x60e84107bcf042f74300dd31822a0b42f46c198002263184f2074213e6144300000640342a9f87913fd6702841e011ec3074041a89001133a1e8fb1df1ba9a5380594403419a8601002dc3332b31eb8c108210002c471866, 0x9fe044900047b0c1d0820f79e085ee8601ba27cf3c1788a8d8fac2f8b88dc4f8000181981900d0aa7e1e44ff022480023d860e84107bcf042f74300dd82d03a002364310be229ea13e0001900d0aa7e1e44ff022480023d8, 0x1a7e1e44ff0227e50720f420011ec3074047ce1042242d0ee1d241322980330000180c8068553f0f2107a109fe011ec30740448008bcf042f74300dd0cc27cf9a6c81d0ee189e73f4afa081c40c00000603201a154fc3c8, 0x1ba2dc664453ea169f0a603222dc0003201a154fc3c841f3fdec202240044021e74788f40cc514e63300000c3069351e44516e00006055240034fc3c8064f61014ff0227e62806641d00d084078b90891e05a88a27c00032, 0x1a0a10de12e0cc0840003571a1980000c2400342a9f87900c9ec2029fe044301f98a083907a1000837603c030cc27c5bc1681c8dc2d45188a8b4f50190b400006055240034fc3c8064f61014ff0227e62806641d00d08407, 0x64034fc3c8420011ec3074040461508844d0021d138172950c312d26c27c440004c627c4f800276eb04f8002400342a9f87900c9ec202008c1c2d2208a33fc088603f31416702841e1a8ce87a04277d33a692ca4b49b092, 0x45618030000196dc83000029a6948685a000814ed8210000c8068553f0f2107a109fe011ec3074044800886041c7e42d2208a2085ee81444c2221d2364d9034288140000c8069f87908427f8110082211541818f0b844000, 0xf4674efa694ce088108d30b4180643cf7c2838c8a250b4000068553f0f60903c806480835004028f986b82241f3fd670280e81e8ce9df0a430c122671249a408a4a2ca4da280dd04234c2d060190f854222525c19833000, 0x41e0a1670140441d1f319d0f435cefb2b0a430c120668a2169fc1f64e03206eb3766ae149c9530c03f5cf0880120500022b5e4220000b10c01800002a18c1800012001a154fc3c8064f61010668a283e7face0080a00a074, 0x8311190716b0cc0002b908486168000320220103a4d43f6088068dd3ecfe02a9f82294210820c0fc1de043de446154000040e9350088dd3ecfe1f30226fcf85e7a0e32215400032022034021200d4154fc3d879080983cff, 0x1720001ab9116e001dd1561c4d95830b704c0b5c10b904c0003a949172001029cc16e0000207401a7b4ac09f0000c8020749a84196700d0f4675f30147b0f21bf2103bf4202d1ed2b019912be1110000064d43d7114f3a3c, 0x3f6034ce822028220fc5084201fa0422644afe2281f6494fc04f85d8b686c5c9782ee5a4bf8880000300a05d88c15c840f6022928020743ec0c908408803350830224ce2f06406e182248671b304c8a45717b1164005d8b7, 0x8b41592185a0000c8088040e9350fd8222294210820c0fc1de043de4462e4000320081d26a1067cc0880a00d110832841f812cf602d1ed13e894333e1110000023e60e8051fc02c13e0002d02c3d60b0000320220103a4d4, 0xb47d9fdbea3f07e925114a103fd0820c0fc2a496936803020538a3446f5d5ac3c9e24e42e0688528bc2d00022e1a0340000d0cc8340000aa220023e60e80880a0320220345c9f87b0f21f0bfb0b4841132230047b022400, 0xaa881e322620c052081eb43691cd985d21111a2e8f61a42dc5717b0b422c2d0000541682d0002624bc2d0000280c8068040441544405a00a27d063d8a107e02a800002014028000aa220190110081d26a1fb7cc0880a00d, 0x1c8220002342625842e0000094201920c0aa045ff4d43f692a28a200c8f790807e81089a0080d3ec3fdf826717832037040182248e38ce0b49dcf01b188ee481484000003008a4a3ed350068321fe321338920dc30467004, 0x40000e78200400003611b19e0003483c0780011991f1980011a2331fc31c0022b18c3180014664e3180021d0be17c002340be17c000652802e40016a14e29c0003814e29c0008567a29c0002a014028002612e227c001e9, 0xb844cbb8b22d8248390a51102ec4f80a14e2e42f8c65c431c6603c8dabf86782070c34d740718203592021b10817623020000874420840005a86b0d60000e1c70d60004103887100073c38871000534d290c1a6000b5020, 0x41cf3d0489c0800001901101a7e1ff4d43f6012842100aa8303f450495144100dd8127d9043cf0400000600401a7e284032418045ff4d43f7141254514201fa0440120cb383d0f90aa051100a378cf783204017aa84dc873, 0x1782f46406e182248e39f60b4338f01b1850e481485a0009842f85f0001d49905f00015402032022ffa6a1fb080880323de7ad4210840117c8bc5124348d1002e00000201803000064045ff4d43f6012842100aa376049f6, 0x4203e42a81400d141101f978cf78324081461702d05f2ee6a4480a500c0003405f4ce304e38710be0008b8710e200031bb80e20008205f0be000e70ab0be000192109a8044fcc0844c9282aa208024196700d0f45b02fa67, 0x400002a814064044020067b0f212d3fa60f3fcfb0dd7f6880030000aa0c8068043f03e5ff5089a81e967106040019049df3404a05e05a1a0178030002141682d000438c482d00001a7e0200207ce0c808bfe9a87ec02508, 0xa8390720004c49a8720000a8ba0710000340a25a33a0c9e44ff59c0101407a41e77d085084d234133bd860e0182a8114400806e9f60be2f4341bc0400008b8680d000031bb50d00013c3130be000150200400013c188, 0x790840068144b46767face0080a03d20f3be99c103fb3ecf86842690be155ec30700c3405e9bc0d01c4219c7800808089658a28861d9e589a8bc220024c0421230440009888f0880001b05c06c0000d4420840001d9a2084, 0x3ec0646b9a00be842842694ce018680bd3781a0390840d8f85838714421800d8883f2a1012044024ba4219c780029e1d9e50b283a150c43c229208c0d42a04800275148290002612f229c002610240480008c02404800032, 0x8f61e425a404c1e7fa1041e0a0ce87a59d420efa674d2340103fb3ec17cb28bd032f86289bc4421a21d87108671e000120ac90d0ac5a0240002a80d028968ce8327913fd670040501e9079df040f61010117f659628928, 0x3ecf3df78cd11c28a20246086000068123f010019004a108420422680208117bfe11e45008ab58533c4dd86f0a68b2734e90480001901101a048fc3fe9a87ec02508420019f3bd74181f911c08040000030550280c80880d, 0x9a84196707a0094207c85541277c5e1a02503402d05e0860001900401a048fc508420101ff0060ab0211282444610dfca093ecf3c12000022034091f808001819004a10842042257fd350fdc514947ea0082045e15511bf9, 0x1f2018fca0b87010d128a38a2fe4b28733be106788a556a5b0218000400c8068123f0ffa6a10659c044fd804a108403d0402283e4030243f282c2185c8a2fe4b29f60e677c20bd99e228d5a8a52d80900003201a048fc3fe, 0x8702112c4f022ff9251149e2ad40c3f92ca498fb113372249f79922341783987a9a8b385196c14a0297103c20c3e45db351727d02203e3740280006528411000024064034091f87fd350832ce0227ec025084201e820114, 0x407ec2a8513071722e95f0300008503e07c0010e30f07c000068123f010003032009421080438108940a45a0f006000043064010068123f1421080400aa0500528f0f00280000c0240c80200d3f14210840104805020006, 0xc048fc0f97fd420204d40f48416710604810e0422589e7e8053c63be594578184180100001201a060fa004014f187c8323f0ffa6a2ce20c1e8ef806a1084021c080220900a04044b13cfd16515e88c518bc1a01781f036, 0x2400015010020000e41d60220003484801a00006004014f1806a278080280000478cf3d13a158427d526a1b7d50752486d874034004e402e018f7c213ea86de480a0013b5fdbea482420f71f18ba0180000401a04419014, 0x1f80515d0aa07a2e80800006e0bd7c8140004c49f8120013b4088f3024a08088001180ec090009da2601d282022000022364449810bc3f0d412c069b92f42a85d0110200b409014020000e41cb0280008b81202400031bb9]
private def c_0_5 : List Nat := [0x200000200a0200891101242a15e10a4d0140020343c44c048000040180283512043ef19ffce880c8d80b8531468990dbc59f50f208421808975111513e07bcfd9f7306fa9301fa42ef4a1fa104546ee0c08f02004443012, 0x33c0c80000c0087ed2dc0482508d142483e4f5c120009a907de6bfe3e20800000c009175e2cfa8790110bc230c286c261b23f60600000c0048480b3c548252a288140000100612044e8550fc040ae0090901678a904fdc51, 0x30899e48200481300f0613ec96d0bbfd0753b5ef018000419672263187e2003d21d41fc1d000008f242ba078ba480123eb8a22712543a0648a09c03659c418438ff7fc630754000480000200c4b707030a2a06c0003e9a5, 0x3000002217878f59ef27d19a7c5f40180000110a0147ac91121c4f028000f79ee7f60500000c01448008014030b35eb4ed46a7be783fd7d4448fbc1241ef35e92ce20c7e8754320fe0400000c0084800a01001415e2ea07, 0x200280121202cf167d2414bafa8f63fe4b47e0050000180400505d211049078140af1740c0200140000221741283c36beb8a20612ccf3048450f8bfb7a27d80c0009e13c41200000885d07c3c44cf240c4ed3ee0e92d1f6, 0x2ee5a4bf83d0000300200202c849e2cfa4ba7e1209f708c7b1f808f3770128421020c52926c10014825100d241068e142a11ff069338bc1904f88886e1820a44915a19c2ecd883b0520001ab8f0760020840243604000004, 0x2b0895e483d4ce360888c1042568d489f0800a40000c0080080b21278b3e92e9f84827dc231ec7e14207cc0420c5292680a04515d06223346f241ea6727c4441f021182568d489f0800f8001175781000008c5bc0f800178, 0x846f492196b7ac3aa7683e0000300200202c849e2cfa4bb011269f73f142108423053085e32140520000200c49a84a7d404004059e2a5d3ee7e284210846904231ec7e07b48a0f920c5280502456a0a4113e607c831219a3, 0x4ba41814a5a3d86741f42141ef45e916b4100f62baa844a0a40000c0080a52d1ec7d00080b21278b3e92ec0449b040052158780f82184446b3c2032258b2ac50bc0e07c00183bd684690c220009db4202180020cb3926a10, 0x3de1467440602405c29a2543685cddbfa8210f8f38550008d676cd459c83e783d2410089063eb0f43a879890090144000f761a120000040af1751021702483d043d17a47d81f000008030050024249340b3c59f4904a5404, 0x18010050100524202ec120aa854f73d648890cb40567fd421ef1f642ef25302254368322d85a000011e33d63fcfd0fc5087bc8a10ba6041868d3ba2987c1580000c0080a42ec12210029f425a9a823c3683e42a90deb4ed, 0x12768578ba87d0bbde0b40000800a09878114bc97d28942a800008028149080aa1682bc5d44085cf8ced7bc0a40000c0081541485d8244200800a42a7b9e33d64887f9219680ac168fc3eb7b68267d0745387d82d000, 0x7e1198d1a1020c6762da3047889623bc93bc0f60d16b0aa001ff055052168300610b40000200c05216a7685ca104800521578cf7965228445010d1be74c084123c230c0001f33d643e170000049da1690abde44485d3005a, 0xd1086031f044b16c3000041081e0d068000030fc00202c52920a4d3d9198ce87a07b16cb5a700b4199e92bd0c00001a85a0b40003b33a0b4000060040524800800a9daffa844d40aa1680121249a7b00b4fa48252a0225d, 0x4ba1bc0022042a15c360000080302a8292400280121249a059e2cfa808974fc060792f4512a0f58116e109f00c000006004004058082129f40a49000a78a528d1a298084196725d49a154f3c2988e8881121f1a48d8303dc, 0xd0000020224c01a10ba368561a00000c00883d03c040448a1054000e200006004014180360550533ea0206f7930f20322241e9810b9f28461bc000040193ea023c50c00a49000a44a86e2d98184683e10a159d0f180b912, 0x80c1c4341f23eaa053045d098781112292530d9332ca488091f5a353f00adf900a0000300200a0c01b037a2680c154c63c90521a8900108466052dc5b4781a111400252999369fe7d67e1e6ace0743a8fb2674d29c010879, 0x87c85c2ac242ec1540021748f0fdf822c3f0fc82a8002ec8ca0882900001006402792630f929b8848f43dc4787c008f58161a2901f543646e1d11a8244cc8a20243a3fc0400000c008028080292401543006c0de899e498c, 0x8800006004021009e4ced7fd421eb3de3ec7811440441e7fa11bdb87485c14bea7e08c223c3e8848dcf6a3c044561060290000100640279204276bfe7acf78fb1e03d68a2021fe7b70e814a0f7e015518010000011eb447, 0x41e145e925a410888110510000302ac364948c8264468841ec0e2660aa000fec1147a8b6238550000a4c64027ac110bb41147a8b623844000031eb029318042013c97d4fd0fc3f2056c1c221e07a511d0422c8ae9f11e446, 0x9f88f4fdc47166f34f18100000100618c8784a53326d3fcb292dc12a0308c2b85d40e1440000c053009e48443d4a6e231f3038fadedc3c24084c2e8440000a4c64020888d4120557d4fd0fc0512529982200001801114404, 0x3f711c59bcd3167e1649730960a422000018010c601044f0110793a804f2611a1742903a2145d4ad3f11e94a166f34c59f85925cc25829088000358ca5f40a40000c0090080802931811028a2880883cff4237ac85e07442, 0x180280822780883c223db3f0f356718c8003a8834027920e83f9ea8220e80000c0086300501044f011079fe08900279cfc0488d5f305c44082547c5c48460422000018010c601044f0110793a804f24221f227910a7e23d, 0x41ef35671f633a0f43d3ea7e4f48481390b2121041000c0f999722c0d026c2c8001621a0340000543143400020824c300000089643a055000130d90510000100501044e111ed98c804f267982446a0ea148463c00e800004, 0x44f0101d4ed7fc452844d43ec780122680f61121d4fc3f60e8002307e0971191fd8221100000c0080280822780883e013c9318111edc3a3f0f341d0510f711d3402446a1542c8160050f8f92178460e80000401892913c04, 0x4441640000401901913c04804f2676bfea107d8f02100110e8222300a27ad23c3e0880000242184685028800008031ff4d47aefc1f3a324451188185d088000023fe9a93b6840084021b5f3a220100000200c804f2405010, 0x1807913c0484f058fdcf60aa9a11a96f0c00000200c08863203227809009e4cd43ec780830590047ac0b4210a27ed2ea144210e8ce9ed4940f6233ea0cc1362d92009a0000600444f0121f1f28421450a15242042011400, 0xc00000082f05e0001b82f5f80bc001e78528f62104d000011ff3c59f40792ea694ce544e3b880880000200c014f260103a80c89e020443181340f060420144f944247a19a1f1fb4810e81d00016704de63cd3c619800004, 0x5e0bc003fe3f07cdfb45b4a20bc0000c008ff81d22678b3e80f25d3f096835046107010fdace014840753d14d29c05e0f3090240220124b2144111f209a14a0cc1705e8e404c420c0790803d20240008b8600c000031bb2, 0x180127d40478af6d2e86d02c8880126005e0000200c07489a7d3c5014ff80f25d3f01192d2350253c0b7aa74440890fbff46c0be104583e08de23012000010063fe3f0969110222407cd0ba1805f11a2e4434780bc00001, 0x44488df43fa5627da083fb3d64202ea1448711a7443246e14cfd44c3760f42590008c1a045aed0461180027104608c0016d04608c0002a0d01a0002782f81a00021d08c1180027514c1180000c0449822c1ed46f11822000, 0x5a81c0380000e039038000215a00720004c51a14c0de000460e10d80000600481c02a1004682effcf3a1479e7c22306b44487c11046000ac62d23c0d600006004840048ce9f801508a0708f074899e2cfa80841851844, 0x7f6895043e60580240000444487c1106f0008ac2304600032db70460000300200a8450380903a44cf167d40459c7e03d04641ef44829e73ec1b0ab4100de25c1c1eb090981110727f62783c0380008744d0780007a474872, 0x704811106f044ffe7423602e14e221fb3768de1fb600120022d45944a0e00000c0085440903a44cf167d40420cb385182f3f06743d0384203a9e8a674d29c0640bc0967d8e3b356fef485d90b0c0025728f31a011837be8, 0x300203a44c0261e21f2413ce7d4040141822e2258b67c9fe3f83f08d5e896f4201c8000049f4f14f9bdb4ba922198600000121e21f0441300b4290048e48a8380000300201211e0e9134fa808f140500942e86211a0f, 0xf0000060040151180907a33a1c81d2260130f10f8222413cde2cfa808419670a341e841471c1841038b7a1446af3cef9583ce9a49c90087f05c680781001e0002750f01e0002d25a6b5d6d2df5a8b616cb3014c3e197078, 0x3db174891815801360812703483d474173bf111610682002b84581a000010832ce81e4b2000ea4d22f00d0d0034000060043f01c81d2260130f0093c59f5010832ce0151183c3d13ec135e94192590a6000ea2002b8bd88b, 0x3f00261e0120144202ea1488d1741f0577f6062068943c8060000040180240903a44d3ea023c50144801c1fb4ba06912c5c8a27b4fd4112c88a80d0000180103903a44c0261e21f044049e2cfa8084196700a3f06743d078, 0x420f44fb3fb2100f90a0180000100601211e0e9134fa808f1404c3c9e606836bdb3f06743d018004058ddc2909a7acf3c100120000200c78b3ea0210659cf445ea0f42077cb7a3509a0000200c07489a7d3c580806836bdb, 0x7d0fed12a20058f980c0000180101d2269f501004ceda10840093d13ecf48043db0f46748a3c520cb39ebab5048144ef9eb0304803521f070088fd0527e4a8c0d0c3030000462a9034000060040240e9134fa80802676d08, 0x7b667676d0878a418113e641888e2802c2d0929f803d4ce2f0259390dc2fce397201e06c85b9a7002ec078004c203c0780011803c078009db4222d3f93e88322e01a0000100603a44d3ea020099db421080127a27d80c06f, 0x2681c80022b5e61a0001170c618c0006376c18c0014d23a1340014f07c0f80021c6500f80000c008048fb01807489a7d404012021edceda108408a00a03488007ab5048144f59080ae85007800018010fb13a44d3ea02008, 0x51f170fa0070000300201207489a7d404012021ed87a33b3b684210228f14832ce1460280786a0de87d5a822048144ef9eb4ce3205e1390a415c682140bc6ce1203e20042c26b9d0c61a03900717401c0002a0e41c800131, 0x78a4196700a7a22f407a09030191114118482750b9e10890a00c000018011e34fa7b7011e2a0951e190fa41113b170f08d2030000113f844603c0000c0080e9134fa808024043db9db4210811401406003bcf0ee8250fa20, 0x44a68c6945b098781150ae2f67ac373f0117174608bb1ec3385b9b3088000060048793ea024eda1084004120444089fc864823090692170986ed3000207c000060040133b403bc607489a1e0129f5010043db0f467684210, 0x19c179710bc7d0015081063e9118ac45b0ae158d98f68320981e0ae2f6218458b9176cd4028000180100503a44c0484780900e060fb03e9daf1a1e4fa808021edd08420f14832090c8a3e088ff7a485cfa2671902f00d092, 0xa10021ed807878060fb03e0880890622300a420f695800a0000200c0133b6840120307d81d2269f50100404404483003c3c4471400508f07cf5816168494fc1ed99d07a544258bf2e4109e30900f4f156706e19099c490c1, 0x35903280cff0cc0280000c00a01d1abca7b40246e84778a92a76822020090fec4c446998949e755f06c952b941f07de69ee0140000b8de9d07f4048000e8f19eb1f6794f68fe8070000300200a07489a7d40402423c04ced, 0x4547920dc4782e83e0c9e647296808000018028fb01e49401403a359da088fd3c508e048080243fb13111a6625279d57c1b254ae507c1f79a7b808000018f15ff9ac3c903218c464260480000c00af29ed0091baf166a00a, 0x4450f0164108324a8f9012472244f202600079cf542d0580000500500f3b40c29b3e47c61182600001403ced3f008a084193e478c091e68565f817908254060000044448e615812000030051f603c01403ced044042089ea, 0x862af91ebca7b4a052f0094950da2622300e00003ced3ce0b216bca7b48f404a411bb03008000018010028079da028fb01e02009817c048368a01600a00001107cff4207ee02c3b4500bc000040147d8028079da0881325a, 0x2240500000c82106c0380549a7d5e53da2ed3b4f945d4c0910050dd02f3a06a20f4113a60c812210050080009fef360f9ee0140000600501401e0dc103eaf29ed0091bb3fde681800e0000200c01401403ced04479c08228, 0x8c60e908c287b87900a0007fc9821f1e64729681d000018060fb3fe00a01e0dc10020052011763f4f14952b90140980000c00a01e0dc10020052013ca1ba5d9e2ced254ae40501800005c0f4e83ec7ad04bca2ec8222e3fd, 0x4122701f00078c1910483d0007ec051ac7ac7f81e000019065ff40282106c02c11389090c0a0c8b88de0b8124b47e0f73eb7ac7f813000008f167d1fb8760600000c02100a0841b00e0140a0183ecff8f902682271115210, 0x80162e9f284283e1182042e3741603a000030021ea0590c5140260013b5ff1763ecf680c00079500cf50140000300380583704201010028f68fb3fe03c7c817c190304a95ca600740981e03d0140f9ffa363c696808000, 0xe000060027b4374bb3c59ac8d6809bb08e842238b379a78c1d000018010080053ce01e022280590b46ea3d81801c0001000e0141d03c00e000211fb0790301e0000281081e842000030050dd3dea6cf502c03911821000, 0x200000601600405e7404c00e015e53da0125d8feced1a93a623c3d020f44f71e687e024000010200400020741f1560924e02000002810028060f38267b45d80384c02f11e740d43fb3a40380000a0400a01804c79c0383a, 0x46b3c0082109f8f44fc0187d615d048180000580104c3dc79a1f818000032093d32240400000c0080242600588e040f243185a8a00480002c0082643e02f3a003bd6020f44fc1f17a6420ff1207d6040000179d0c1c38968, 0x3cd0dc274194648e9f4826000f44fc1e67a7064ff2307e60f0000179d0c1cb42074140881d00001805e7400700a060bb0267a2c1d07bf180906d1826f04c000038179d0061eb04c3f0799e99fe07afacc512004c0000b002, 0x9a800804ceda10f79eb03a45003de8c048633f5048f9010b388307a17a0f61da7345b0921e981486a64b4009000010060179d001c048187ac0991440441e7f9e8bdb3f00240000501209a0180702f3a00c3d680e0e9e883c, 0x10063d601201de48057fcf7a6a22801e376024314ba021671063c26743d03d8762f516a4a37228493113850248c911a0a81780c026030000a32b604c000ce0180300003b3540300000200c00ef240284c02e0780b4e8, 0xf012090109f484c0800000803003bc67ac060134fa07496e0941b7a7404f99f8210981e8ac04741c40c00000801de33d60300991400900a83cff3d13f0fadf982e49408a1ba0c0790001d000019011079fe7a2f6cfc026, 0x9e07f9f59204186381d0000088a27d0100308d40480779201508a130740bde8c233dd0841e4f00487f9333eb252824ea02205e001fe4574120f00002f41f3fc81a2d7fe0bc000100313b4039f87a283d6583a00003002018, 0x8628a202c3585a84100bd13f078df9c194600f0001e47b4375154d49fe1981d0000180627680700a0be188267fe8b4f23da05e000020104500bc1d20f421014178000200611aced00ef441d3ff3c703cf89ee8ba0e8001f8, 0x120000200c00a01de48090313b40803c41ef44fc02f4510c5f225d3c8f1427a3d8204a90c00a8ba01c000189da01c0803c41ef44fc2350493c017c354cc80494bf33cc8c20c82f0000300202f0200627680900e015ff83a, 0x88e62c0c0000180100480744ef44fc3db8080166a06682a13c0f0263cc78df7c004948061b8100000300200744ef44fc3db592f2402c318084e83788d0da0251e87c09e62c259730520240000478a01e0812a43107e2ea14, 0x1c0011a1312b204000004018f440280744f0c6021f87b60240c4193cd00100c3704c975150100120000200c00e89e020179f8f3e720260000300200744ef44fc3db00b0c60223d0209743681624087c013fc0444551d0e0, 0xef351ed82443eb38830f90f4ad45e96c01c058011082a485e2e8090000300200749e89e023cf1646e48321f00b0ec9d24a07c499f784a020648b900e03642c6d8bb030e002002601c000e41c204c000151700300001500e, 0x300000600400e89ded8058770c42601e02c7d80100e7c07e00821f0443788aa2d47311c080000180100280744f0c4843fb42815e1ea370200000206f2108510bc5d01c0000600400e89e023c97a202676bfe229420043cf, 0x3f0f90451ea8204a95cc1f4280240000c00802403a27808040041fb0da1300b21f0040886f1153fc8e42c8100000100600744f0116700900b0c5ed810030375ff0551327a8fc2353c820c244179e024039810001350fb0dd, 0x100600744f01004cff41e016188100040580c1fb1ba154f51e482e0400000c00801d13c0401284021a0f00b0c4074f38005bcf3a3582105cf945d2a41d1f31f645af68080000180100280744f0c40481078b351e6bfe, 0x33a7b6021fb20cb38c1c5a412850efc0d0740240000202cf29129837d448120bfb00e01c0001a3f001c0000c00801403a278090c404a0f9fe8402181079e8d67216f02ea9d3425d3f60e83780e5130ee06c1748285035805, 0x4c0bc0003572e098002053b006c0026b034068000c9034068000752c60680044d8b091808000008014061ec00405913cd44ba7b6021fb41c418c8c3b04459420809479114c11931400240000c00887c0101644f3512e87a, 0x4468ea0002f000030020052411690a4d43f2fa513c043f61892e87a33a838832ce2913cc178244124501120b12c302112670345780d89204c09800005241168fcbe941d034f20193be8b533c4f1240410581a181088af01b, 0x42082de6be93f2040000040180140101644f0126a20e4ba7ecfc9ed0c4fa4039ec0130440480000a0100600202d350fcbe944f010fd8624ba7b4f600944a60c9045a42809a2282f044826069e40328b62781001200002a0b, 0x30022278084e801016012ff8081f8592f6d2ebe3484f166b4ff44c6ec3341509e7f8f318b8285cd008290970ddf22410320240000c88c791f303f46f1700c8000180100280900405913c044b41bd0fcf30441d11a96f, 0x8a47e0543fa41701e00226474adc130000080140b84c0120381105b22a3785423988f00044a0b1a8fe0130000080140480e44ef6df181011a0e41c12043e839133fc0446440c80001801113bdb8089740ecff0408522e810, 0x8005bcfc01a46a969f7cd43f20680000501801004a1f21054a2e95e0ba06505a3a087114fc3e84961293381a04206c1681a000015fd3e93f07e5ff4d4052000020050180640480e0728381321f2a45a0c01088ba919ebc33, 0x48189232ce20c838ef8af2cb0ee27a250420000281b3f07de843d77de8000d80000a03014c044b4fa26a24659c838fd9f97ae189f7a352de091080ea81af48339658631351281b0000100281904c87c1480901d3cd05843, 0xc10880d0000080980c80901d3cd13a1f2a44222e82903406c10a5a7d135125a46094188122251bb0ecb2819000969fdc4d2ca0900000c0080140d01904c87c148092a51748400e9e689e021f83ee3e5ff114010f5e6a07a, 0x79a7e1648100046ee0a84f31679933c140920645e137034001358190320006494e0320000600444f010048190ae8500d4ff83e0240000c008014048190ae8508412044f0101301d044039071f90c41f9f49910868986aa15, 0x4288822b8180000140200c03489e0200202c7ecfca0e4bb0e80d9ed0127d803c503f07de840af4180740000c0080140d2278087ed2ebfe4b2154fc02246a9689006f0fd3ccb781b0000300200501289e024d49ad3fdff01e, 0x4287d82bbca7f68800e80000806113bdb020074080000180100b84c44f01046a1f04416c8a8de4727fa23ce61120740001e03606c0000c00a0100d20e01289e0200202c974fd9f987406cfb0183d67b403c502411640ebfb, 0x1c000328fa01c0000200c00a89e020090348380c00e0367d80801d3f07de8400815ef5d06116012000028040180600ea1f0ae0380d20e01289e023ca7a485508422087000f99f23cf1140e80000a0100c01a41c0248425a, 0x9d01e8fc1f7a10f7914151808b388309d4ce9544801917812c4905a01c0402f018860f7c0d01a000031338920346c44303b70208c0d0004d60680d0001925040d00000899ca88a338ec95c010b03000142b6d020000a680e, 0x9a88380bce8034f500ecfc7d648106180034000028040120680f4d441cf500da289f405e7420f79410e7840046a799eb27d8347f916bf403a0000480402f3a27ebdb9e0234ff2350b806c000050080300481e9a8839e5017, 0x10c0440000980a10de301c3e10800e00001801004bca0350120941c9f48a10991244cf78fc27d7a434583bf203a000048050180102601703c05a744d40048380d3d241e96e093d41684221fa6440e8e41101a0000240281e, 0x42f0fc038000120100281d41e8400d4ff3f6071e51f980a8a21d0a344d3a0298437fef181441183079df48074468941126000c8d90bc3f37623c088412f40852900600073c10821000440d08210000100615145012c7e011, 0x80a8a21d006436862110060000140480c008075e920f42006a7f9fb039014219f988a0191e8077d208cf3a1781c018004508b2480118000120140201d7a483d0801a9fe7ec0e1f980a8a21d3ff79401d11a25044981fda36, 0x41cf166a3fe3f0f352d4ff80904a809668181d0d700600002402005034f280e8063f07ddff508010f19ef4d40f4275141f959c41933a551200645e05a874248070100301780300000a0240201d794069e920f9fe840fd9f9, 0x3e337e2a00e0000240380678cf58bb1fe7e80200000500803001a0e9a8ff9e280603496e8090883f030901ac7d681c228130ae01c0000501883a6a3c500c069e6a5a0073fc90235a02ff423c0c31a6b00180000a0300d006, 0xe000030037a93fe6b01a0206ec010200151740380000a0180d20e9ac00c03cff0108d42380e7fa040dd9ac004820050570060020a84f3c60400000901c83007000002038070009a8ffa6b45e4133fdffbc63c7056079bb, 0x450fadfa2262410d8044ed46a0610602231c82481bff45a01c0000980b3c00c0000080140481a3f200de50064bb3e9134367a87edfa3eb450f793e82e1a304481a440ae0200000900c00dea01a9a801de33d60e87f8173eb, 0x7f4f49021ec7ec0200000901800c024e802effcf222884e09d2ec463ee7bd2d4203d885c840070008267802241801800009008068030037a801de94ff42083d2ec0545000c00005008024030037a8f280d0074ba7ecfccfa, 0x3ed00deca2603a000020090068a0904ed7ff3a0f20170a601c0d1f801c9740d00000a00c060044208a218bcd4b48392e9fb3f2b38479f68230687543a376020f606c44c9d00d000002020040007a283a2ac240100200020e, 0x34120483ff9d07900bc1183500c0e9f94d48d80700043a0680d0004ea2540d00001284100c353fd3a00b9fb9a86b03300e00000c0480546a480033ff9d0068f20178790150801d3c603a0d20e00c0000280379a969071f9, 0x206ec010200151740500000a00c02009420038a8a289da974fdace20c7e4fb8831d50e933a550322f00d1c7090e004810b03a0640022b03a074000cb6ea0740000900a00c032359db0f00c21001cfacfb88379a839670ea, 0x153c213bff9d001d071063c805c29c1882300d2e9fb3f27bc849a30390ea1044530689851a170c26ec478110825e810a5200c00002009006039144ed4200280b81e0373a26a1f7106b387501a120120050004200666b3cd, 0xf0ea7d0324504e00421e10401c001b0010020001b878002000005006024020413f24190700678cf58ff20f00f0f1ee08f3ec03df8be94122b40aa23376020012174c001c000541de01c000090060300200546a01807228, 0x3f08391325787701cb29c70e80ad2d25f08c825f886a0151403c9bc0140013580a0140006480a014001310fb014000024fa0648a09c00801000085008010000d83520100000280401210cfc1f920c019e33d63fc36859098, 0x3f00b9f58070000240280300cf19eb1fe00efac8c82e3ec1d00380000a024019f920cb38033c67ac7f80380887402a1e3dc3ec59407be987682512c5100e0000180900a7e4033c67ac7f96710600e0221d26712410d34a55, 0x42e01c000050060240200703c7d8033df9a88380400f086f19eb1fe014facfc01600413107c2815afa1112364c103d0b80a000024260067acf18902091506280500001301c810080000242180678cf58ff20f00f351e6874, 0x1400006445882938070000180240200500cf1907bd64510c4ff43b45a13cbb0074e70f61208e42e981062220fc5a0050000060140480c008019e33d63fc83c0384c03c05a6a1f6004839ef808450029134318769ce12422, 0x2101851b04c882594bd02108294807000006024f0a2d850038000090080311400678cf58ff4318760282622a01400006009008014033d64510c5e31fe8768b4bb00741f0a0050024220592524184885c070147d282d1e458, 0x150e9ef9f67fc078fc1f979a0280000300a0240222800e019e33d63fc029133c57b87d807a0901d144d19f9400130270ad4445a0050000120100180500c029133dc3ec03de290641cf1907bd601d0460d1034369122ea17, 0x14f79e33d63fc83def9f60e8824323eb3f09680723601f06a28a2d01c0011ba3683403c00005008024018067be7d80f3c641e029ef3d63fc1d104beb3f0f34fcc3c0a10b01600e0000100480300a019e33d63fc83d143db, 0x280013080b0160004600b016000048057ac078159f97e204400009006014033c641e029ef3d63fc481f59f879a01d670ea4aa8385e43c01c899338924ae97d3486a3ec9c00f0793f270e280100004104080f00000c04806, 0x43a0680d0004ea2c00d0000600640c8004a63080c80034a05c0b8000d207c0b8000545b80a80000a0240180678c83c053de7ac7f8903eb3f0f3567106020044cec3c0f41600722641d00cf08071d5144b28160049ccb245c, 0xef19eb1fe41e481f59f879a839671061d499d2aa691782412b8924be03c0801133a1e82f85873002d738148760540b80d152594c781973c5140d01b03802c000010380700003106ebb80e0004e206c0d8002da0940d800, 0x4127e1f5801000024028030150f00722600cf7803bc67ac7f907cd43ecb38830012326743d0ea0b05961d8010000240280b00c029ef0077ac058b418000482c00bfa002000009a70020000480500800c0543c01c898033de, 0x310151a87440e1c207a0e46c6900800000e0111400f0000349000e00002c0305d01a0000300a00e84c0580000e0127d00a0000040640400e0000080c824018000010180112d802000024033c67ac7f8053de0160043a25a, 0x83a01c0000901e00c0b1b90451361b8e62042d85a87902c0000686a02c0000380406401c000070144e00a80000e0180500b01a078fc1660221d2061ae0220000580201b0320f9ac40e8281101400002c0100501a0280480f, 0x4401c0000900202c0100d00ef183a01340f176079f246d1040400002201c0380000a0080580f01201c0c40546a1d00407041c01c0000e0120540380f00c03400805016079f5bfc0662b105a604910d47a24502c0d9071fd, 0x26fac0080000a00c0100b01a0040700c00c03c048079a883a0e1e187e1841126046c7cc1a3eb5949221a806000014070060160780801441c01df587e3e6980038000180040180201a04003c1c3d4020f20341e509103a0a, 0x80201203def001000006768020000140100b0120340180c0140100080e00f3510741c3c21861f8060248e4f2264]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 480904 511344 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3300 97 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 511344 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
