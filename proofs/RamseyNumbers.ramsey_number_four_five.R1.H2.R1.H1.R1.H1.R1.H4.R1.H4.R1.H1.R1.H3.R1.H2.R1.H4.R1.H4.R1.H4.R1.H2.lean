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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,4,1,6],[0,5,3,2,4,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1510176) = true := by decide
private def ptags_0 : List Nat := [0x19063000230630000b06300007063, 0x160630000e0630004906300029063, 0x2a0630001a0630004606300026063, 0x3806300064063000620630004a063, 0x57563000371630006806300058063, 0x456710005947100055471000454710, 0x498710004587100059671000496710, 0x49c7100045c7100045a71000598710, 0x49e7100045e7100059c7100055c710, 0x560710004a0710004607100059e710, 0x5548100049481000454810005a4710, 0x596810004968100045681000594810, 0x45a810005988100049881000458810, 0x45e8100059c8100049c8100045c810, 0x4a0810004608100055e8100049e810, 0x49491000454910005a481000560810, 0x556910004969100045691000594910, 0x45c9100045a9100045891000596910, 0x59e9100055e9100049e9100045e910, 0x5a491000560910004a091000460910, 0x598a1000458a1000596a1000456a10, 0x49cb100045cb100045ab10005a4a10, 0x45ec1000568b100059cb100055cb10, 0x460c100059ec100055ec100049ec10, 0x460d100045ed10005a4c10004a0c10, 0x4dee100049ee100045ee10005a4d10, 0x4a0e1000460e100059ee100055ee10, 0x569310005ed210005a4e10004e0e10, 0x4586180045661800454618005e9310, 0x59a6180055a6180049a6180045a618, 0x5a4618004606180045e6180045c618, 0x4588180045681800454818005ec618, 0x45c8180059a8180049a8180045a818, 0x454918005e4818004608180045e818, 0x55a9180045a9180045891800456918, 0x4609180045e9180045c9180059a918, 0x45cb180045ab1800458a1800456a18, 0x49ed180045ed1800460c180045ec18, 0x4a0d1800460d180059ed180055ed18, 0x460e180045ee18005a4d1800560d18, 0x569318005ed218005ecf18005e6f18, 0x4585200045652000454520005e9318, 0x45c5200059a5200049a5200045a520, 0x5e4520005a4520004605200045e520, 0x4587200045672000454720005ec520, 0x45c7200059a7200049a7200045a720, 0x454920005e4720004607200045e720, 0x55a9200045a9200045892000456920, 0x4609200045e9200045c9200059a920, 0x456a20005ec920005e6920005e4920, 0x45ec200045cb200045ab2000458a20, 0x55ed200049ed200045ed2000460c20, 0x560d20004a0d2000460d200059ed20, 0x5e6f2000460e200045ee20005a4d20, 0x5e9320005ed220005e5020005ecf20, 0x45a628004586280045662800454628, 0x45e6280045c6280055a6280049a628, 0x5e8628005e6628005a462800460628, 0x45a828004588280045682800454828, 0x45c8280059a8280055a8280049a828, 0x5ec828005e4828004608280045e828, 0x5eca28005a4a2800458a2800456a28, 0x45cb280059ab280049ab280045ab28, 0x460c280045ec28005ecb2800568b28, 0x460d280045ed28005e4c28005a4c28, 0x460e280045ee28005a4d28004a0d28, 0x5e9328005ed228005e4e28005a4e28, 0x45a730004587300045673000454730, 0x45e7300045c7300059a7300049a730, 0x456a30005ec730005e473000460730, 0x45ab30005eca30005a4a3000458a30, 0x5ecb300045cb300059ab300049ab30, 0x5e4c30005a4c3000460c300045ec30, 0x566d30005a4d3000460d300045ed30, 0x5ece30005a4e3000460e300045ee30, 0x458a3800456a38005e9330005ed230, 0x59ab380049ab380045ab38005eca38, 0x460c380045ec38005ecb380045cb38, 0x460d380059ed380045ed38005e4c38, 0x56933800460e380045ee38004a0d38, 0x45ab40005eca4000458a4000456a40, 0x45ec400045cb400059ab400049ab40, 0x59ed400049ed400045ed4000460c40, 0x45ee4000560d40004a0d4000460d40, 0x5eca4800458a4800456a4800460e40, 0x59ab480055ab480049ab480045ab48, 0x45ed4800460c480045ec480045cb48, 0x59ed480055ed48004ded480049ed48, 0x45ee4800560d48004a0d4800460d48, 0x526b50005a4b500056934800460e48, 0x5ecc50005a4c50005ecb5000568b50, 0x5a4d58005e935000569350005ed250, 0x5ed258005ece58005e4e5800568d58, 0x5e8f60005e4f60005e935800569358, 0x5e9360005ed260005e5060005ecf60, 0x5ed268005a506800566f68005a4f68, 0x5e5070005e8f70005e6f7000569368, 0x569378005ed278005e9370005ed270, 0xbc462010b94620109906201005e9378, 0xbc4a2010a44a20109c4a2010b988201, 0x9ca22010bc4c2010a44c20109c4c201, 0xb5222010b4e22010aca22010a4a2201, 0xb1ca301091ca3010ac883010bd62201, 0xb54e3010ac8e3010b54a3010ac8a301, 0xb5223010b4e23010a4a230109ca2301, 0xb50c4010b20c4010920c4010b562301, 0xac925010ba4e5010b24e5010924e501, 0x92506010b5225010b4e25010b552501, 0xb5506010ac906010ba506010b250601, 0xb250701092507010b5526010b4d2601, 0xb5627010b5227010b4e27010ba50701, 0xb5629010b5229010b4e29010ac92801, 0x828831107a883110728831106a88311, 0x6b08311082c831107ac8311062c8311, 0x6a8a311083c83110734831107308311, 0x62ca3110828a31107a8a3110728a311, 0x730a31106b0a311082ca31107aca311, 0x83d431107354311083ca3110734a311, 0x7a8c4110728c41106a8c411083d6311, 0x82cc41107acc411062cc4110828c411, 0x83cc4110734c4110730c41106b0c411, 0x83d64110bb5441109b5441107354411, 0x73545110bb9a4110bb5841107358411, 0xbc14511083d45110bb545110a354511, 0xbb58511073585110bc16511083d6511, 0xbb54611073546110bc1e5110bb9a511, 0x7358611083d66110bc14611083d4611, 0x9394419073544190bb9a6110bb58611, 0x93d4419083d44190b39441909b94419, 0x93164190b4144190ac1441909c14419, 0xabd6419093d6419083d64190b316419, 0xb398419073584190b4164190ac16419, 0x828e51907a8e5190728e51906a8e519, 0xbace519082ce51907ace519062ce519, 0x938e5190734e5190730e51906b0e519, 0x9394519073545190b40e519083ce519, 0x93165190b414519093d4519083d4519, 0x73585190b416519093d6519083d6519, 0xb394719093947190735471909398519, 0x93167190b414719093d4719083d4719, 0xb416719093d6719083d67190b316719, 0xb5607190b3987190939871907358719, 0x829062107a906210729062106a90621, 0x92d0621082d062107ad0621062d0621, 0x83d0621073506210731062106b10621, 0xb416621083d6621083d462107354621, 0xb394821093948210735482107358621, 0xbb168210b3168210b414821083d4821, 0xb398821073588210b416821083d6821, 0x829272907a927290729272906a92729, 0x6b12729082d272907ad2729062d2729, 0x93d2729083d27290735272907312729, 0x83d47290bb54729073547290bbd2729, 0xbbd6729093d6729083d6729093d4729, 0xb41e7290bb58729073587290b416729, 0x83d49290b3949290939492907354929, 0x93169290bc149290b414929093d4929, 0xb416929093d6929083d69290b316929, 0x6a928310b398929073589290bc16929, 0x62d28310829283107a9283107292831, 0x731283106b12831082d283107ad2831, 0x7354831083d28310939283107352831, 0xb416831083d6831093d4831083d4831, 0xbc1e8310b41e831073588310bc16831, 0x93d4931083d49310939493107354931, 0xbb169310b316931093169310b414931, 0x73589310b416931093d6931083d6931, 0x7a928390729283906a928390b398931, 0x82d283907ad2839062d283908292839, 0x83d2839073528390731283906b12839, 0xb39483909394839073548390bc12839, 0x93168390b414839093d4839083d4839, 0x93d6839083d68390bb168390b316839, 0x7354939073588390b4168390bbd6839, 0x939893907358939083d6939083d4939, 0x83d6941083d4941073549410b398939, 0xb3989410ab989410939894107358941, 0x4c2020006b9820006a1820004a182, 0x632820004328200064a020005c202, 0x5c282000542820004c2820006b282, 0x543820004c3820006db0200065b02, 0x6b90a0006db8200065b820005c382, 0x4ba8a0006b28a0006328a0004328a, 0x5428a0004c28a0006ba8a00053a8a, 0x64b8a0005438a0004c38a0005c28a, 0x652120006a1920006db8a0006538a, 0x4c39a0006ba1a0006539200064b92, 0x6539a00064b9a0005c39a0005439a, 0x653a200064ba20006db9a00065b9a, 0x5c3aa000543aa0004c3aa00065b2a, 0x6dbaa00065baa000653aa00064baa, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x564000005540000033400000114, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x9b4000009a40000099400000774, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xdd400000cdc00000cd400000bb4, 0xe2400000e0c00000df400000de4, 0xff400000e6400000e5c00000e3c, 0x1104000010240000101400000ffc, 0x112c00001124000011140000110c, 0x13340000132c0000132400001134, 0x135c000013540000134c00001344, 0x13b4000013a40000138c00001374, 0x176400001574000015640000154c, 0x187c000018740000177c0000176c, 0x18a40000189c0000188c00001884, 0x19b4000019ac000019940000198c]
private def c_0_0 : List Nat := [0x1906b7b35b00329c670fc38e53c8ae8f35a0033802c0b00338ceb3bbc580cf759d6400ce2ebcf185d6400baef3bd186cf000bc2efbc400bbef1606ef002ecbb6ee6073b00339ceb3cce800ce339cef39, 0x1f9c4d7400ca70d217191e89f25f2cc3a3b9f8ce358887ff5e0032cc361d97c90d7400cb329c6b19c3f0ec35152e8267742a0fc15d6a3ca80860e0853c5d6d7000ca719c3f0e39504420aed682a3a5dd, 0xca719c347b21890a1f5d00329c670fc3b0dd6f5d390f12b50740f5e8ec2a1f8e9d7dcf198632809b7575b00319c3f0e390ad7735f0032cca71a0983b136a8d7800d732cca70ec365fd74c42404dd782a, 0x298b295ce43c4add7b5dd82a01f9cf394f22ba44d6c00cb329c6b19c3f0ec375b374724376195e130fc7a2175ed75cf710aed6c00ca719c3f0e390f1d7b5dd81cf710aed8400cb3290a83fa83600032c, 0xc3b0d21890d7644124ba770bc2ca58d9400ca719c3f0e394f22ba44d9000ca70f3a70d1fb2cc6b194507a3935b73849d8c00cb31a08c49d6f620032cc6b0e2e4c3d6f610032cca71ac670fc3b0dd6cbc, 0x18de9d9c00cd32cc38c4c68bac3cae97cff33729c36a8219072b719390d7d9cbc2cab9d9c00ca719c37671e5e24663b76c2ad9c00c6b0d7509524a2d70815d9c00ca70fc347e3a5cfd9800d932cca71a, 0xe04919863d78087752a499f702000d9c0801c6302000cd32cc38c41271a08f290e0baaa33e00407020d25346635d51da0bc2cab902000ca5e59282ada000cd30e35f2c127290e31a08c5c33767008d2, 0x70e582f0080030fc64ddc690dc3472d94268536700319c3f0d3747273f6500001ca70f3a70d1f80a0272cc6b0ed9365d98260ec4d852872c80823dc302000c6b190050dc38b2054070280902f2cca423, 0xd8d2949688da000cb30d223191cb29c6b0e771f92c8260ec4da87630000102729c3f0d1f8e902038214f1738080000b0240a01c01d8f29c3ce9c347ed872cc6b19c3808d910dd9c862435d9104923cba, 0xda800d872cc6b19c347222363451294975b57164a476300361cb31ac670fc3b0d298dd8ed144a47a4975b571641269170c88da400d8729c3f0ec3438214f1da1c3738a6da000ca4385414ad8719c3472, 0x542aad8c0002c0902807007620236302000da369d872cc6b19c3b0dd8f6ad936bdb10dd9cba310d7348a026e587fcbcd8c00ca5e49103bdb000cb329c3a898ec3b2f1f99f849dac00c670fc347a391ce, 0x2d5104f36da7d515436902000c6b19c381f2e11378f6d00329c6a9eae14d5293fda76b0032cc6aa1ab5615953a4fab8da400d8b61ca71ac670fc3b0dd6d3a4f914d8f5dd936c9f8ba37472853680014a, 0xc3f0e2b4e4ca4f1d932c0a83f057695454da20dd1ca147dc00c6b19455264ab2cca43b134641adec0a83f056a17b000c670f7ddec375ec0000101c0a0240bcb329c6b19c38080a83f0576857164dac1e, 0x7bc4d00400ca71a0a815d8f5b5454daab5b0032cca71a0a83f05769d6c00cb30dd6e1d23df70030fc38adc64e4ca4f1d910341f2cc347b7b1f7d97668ecbc29a7e571649b5ec0031ac6515c347b4992a, 0x786411181b206a621035755ec00329c670fc38ec380a99040a00329c670fc38ac3c0e3908090033e004080000bcb31ac670fc3b0d0240a01c01d87620207b395157b1f74e93e4535bd9ddc2f0a62ca58, 0x4408090f62d8400ca70fc3434204ec74f620000102f2cca70fc34843c25d8688ad84000071a06df7d6c000040bcb329c3c460c65da98f07dc0002c01c670f37f0e2a3293ac0902b2cc6b0d9781e2d510, 0xd6f61d94000040bca71ac670fc3b0dd84b443f63d96a7210353c1d49e88002b61003630040bca70fc34ecd8a5e20009d9400c6b19c381e2d510787630000102f29c6b19c3f0ec3761976bba98ac38cb5, 0x38f1a44f29c3b65cfb3fd0749d291fd0f4b4a52a158df2a0eb02a5e2d5109054d5114aa2c560031ac673844f65cfb49d2b4bcff41d0f0f38f0e9767a06cb443ce02a4f940d0478463190567c456001ec, 0x4421bd9c001586400738cb048c670d1e70f38f1a44f29c38df2a0eb028f9a0c754421bd9400ce319c3479c3ce3ca434205d53e400ce32cc673ecff41d274a47d59d0f4b4a5644a965a64640030fc6738, 0x38f1a44f2cca45612064007653e4ec38368750742028315800d945619001ce32c12319c3479c3ce3c6913ca4f9d9f6875074202833e400ca71ac670d06c3186a831d36800338c670d1e70f38f1a44c75, 0x54f0e2fb0d22b38ca71ac670f383655080a43d1937e9144c7986b650030fc64e0ca4eccb153c38be11b1a9f10d4669ed8f650032c11b0ec34c223848190f90032cc3b0d228be7246400338c670d1e70f, 0x866be0032c54f0e2f846ce329c6b19c3f0d9f0f038ebe9f481374724351984763af800cb153c348a11b38ca71ac3f0ed966d3a4f6d8a7caf81f2e0841927c00329c6b19c3e5e9b5103a4dd9f27c0032c, 0xda400254978d7690009626e35da000411084026ad940041d033fe6aaf800ce329c670fc38f99f0ac3c0e3af8ec380a990e7c0030fc67383e67c38f2c54f0e2fb0d22b29c6abe5080943d1937e911d510, 0x1e484976a62b14978e87497700032cc3b0d228be7236f0030f02c01cd31a4e13f4f2bed9426c376927ca0dbabe00334c6826c3f0edadd62b76e00334c6826c38bac6515c35e472c7adac00cd368da5d6, 0xdc4000046402f29c670fc3b0d970ec380a9a95e3200e375371002be18f2c124011700b19b34c693f4e30fc3b0d584bf22f6fdc1ca2b0c2977700000baf866ca438cd31a4ff19454014e32cc3f0ec348e, 0x2b0c23808aa9a1b21371002be18c011700b19b34c693c4fd38cb329c3f0ec3770dc6bbdc88a2a65e864f0206a7dc0000040bcb329c3f0ec36bb228bedbde9204aca9e1a213720000bcb30ec34c223b71, 0xca70fc3b0d9aa1b2a0eb205c9a948add400c670fc38e02a5e1dd0000040bc670fc38ac38f72dcc00c670fc38df2a1e2dc8000070fca4ebc38a8c64dfcb30d22cbf11f34c693c02d3f4e066171e9785c8, 0x1706006d3ada464003340070f403293acff18c0bcb31ac3b0d591653088e1225f193734dd3aa97753b064003340040bcb31ac670fc3b0d4e13f4f2be1985c18f7037ca8dc773dd25e3088edd4630032c, 0xa9846dbc640000b00719c3cdfc38a8ca4eb0240acd1003fc63cb31ac346407cb84f913dca421181b212bea7075441d5a943419000cd1645965faf800cd001c3d003fc6302f2cc6b0d7b1645948e1925f, 0x22b62a9c840d4f0751f70032cc348bc38bf11c0102f29c670fdbe5d2b0f038ea6201d33b0e090f6900063cd00102f2cca71ac670fc3b0d37ca83fceb4000a024645716111cbf22e5f4dd3a4fa1b23884, 0x9795b228be56910d8ea8d890f5461aa1479da400c3d0302d07ca4f11935b7dc63cd001cb31ac670ec355c584472fc8bda6a8dbcb443d5152763a121b1e769000640040bcb329c6b0fc35374e9f7da6bb, 0xca71ac670fcd0637df695695b004f241108aa25e54110d8e8543c798680100064d6df718f340072cdc3615716197c010033456d5a97f7000064d6df718f340040bcb329c6b19c3f0ec34f141d03da761, 0x47d55d0f4b4a55c4a961a645600008cb046dbc030031ac673844c08cb30ec34561188a2f8f99f001cff41d274a47f43d2d5a4a52a56e99224bd109c5004000200100c01001eccb30dd848ad8b0e2fb38, 0x15863191ec06c31d6ea637c35029d500400c6b19ce113c3ce3cb00111f0e2ff0d22c031e463190087207478774d9dec00008c6b0fc38a82d25d19000cb30e308487286300001ce008cb319cff41d274a, 0xa10c27dc00ca70d21035755d50033815808c681bc670fc347437c63db4e0442197b000023290c71a06f2c11b0fa9a5d3c0630032cc348e18c56003380232cca71ac670fc3b0d44ce31e40111cbf22c03, 0xc670fc35ca22c811d6837b36d1d0df9761a239ca00329c670fc38ac3c0e390dec00008ca431c681bcb04600738c3f0ec34567b2847dc840d4f02a1ca974b872800023290c72c11801ce30e0240a75642, 0x380a97b1f7a14840d5d47dc0072b38cb30d23848751f700008cb329c684606c317283411c1ea95ca00008ca431c681bcb046c670fc3b0d728bf2a4b5972a537ca8205f772800023290c71a06f2c11b38, 0xc39f72f8f9d24df3ac0902a5e07cb8dc9f700008ce1f73e72cc348ac681e11f290d1ca0070f9f285210353c1d4d2400c670fc34e01d6199f000c681ecb047ca43472801ce008c670fc3b0da94803ae5c, 0xc6b19c3f0ec343411c1e7dcb443f49d2aa7210353c25e028803add4028000231ac650fc38b472801ce01f2e1e2d28000231ac650fc38b472801ce32c3084878b490031a07b2c11dca0073802329c670f, 0x3ac0911c00ce329c6b0f0d01f0d65ea9cec0d000029ca079f3978340d00072801ce008c6b0e07cb8dc8340000a72801ce008ca71ac670fc3b0d3b0e02a76da15fc2110f1d0df8681e001cace008cb329, 0xca74a0d41e7cc1e00319c6834441ca005f7a1762d280072801ce329c3cf011dec7df629f00072801ce329c3c343c0477df62a9e85d2a7c0d0000232cca719c347422880a11f700008ca719c3f0e37ca8, 0xc3dc874ca80d000029ca007380232cc670fc381e308483e749dc834970e02a5e307800ce32c1230e3080a0071ac64b5441e30d00072808c670fc3834078df2a36307800c3b1a0d0b5c65109f00a72b38, 0x22c5600c343b0e07b36d754640d5c87dc010000acb30e078bfc348b00f38159ca00408c676d9f1fc19074721d50033802b2cc381e2ff0d22c5600729c3c347dcf0754340032cc341e22f0e2fc0a72808, 0x8c87f226a27200000406020600145cc38cd331cb15800cb31ac3f0e2b0c22e25d0d0000230f400ff7581e00008ca431c681bcb0460602e10aa202800cd01200c00cb329c670fc3b0dce0017280a078bf, 0x1808c652201521c681bcb04601002c3f0d239595961aa653537a597280000405018081706007b1a06f2c11804c3f0ec35cbdacae759077225d8688e72000023290c71a06f2c118010140400b0d4d53e, 0x780051d50546c07b000023290c72c118010180501002c6a8418d47541514d53f4fab378c0000405018081706007b290c71a06f2c1180400b0fc3b0d2b4b930dd6421ca18d354fe321fc89a89d500001, 0xa8a593a9c80000101404c38d6020cccb30d23f191eb290c71a06c4601802c3d59595ec908df489caa64fc43a591580000406020600145cca431c681bcb04601002c381e0d056720c3755e390959595ec, 0x330d6159ca37d0090947755f38f5f1378560032cc681810aa37cc00cb31ac38b32f6a37540000406020600145cc681b01002cb319c3f0d18de34d5227208910a157ecde72800023290c71a06f2c11b0f, 0x29cde3aa3d158000040202806020600172cca719c3f0ec341e1e88f21456d91ca748a7378ea8f81e0032cca719c34731fc89a05ca00329c340101485cb08fc647a018081805c0c40400b1ac3f0e2b4b9, 0x20600145c0132cc6b19c3f0e438b34d5fb78063450e42b8baaf86300001018050230f400ff7c5fc000010080a0180818005173290c404cb319c3cde3a8567ee824855978de300008c3f0e2a31937f29, 0xcb15a0116400842ca42ec6818c6548542a2a110f78c00cb00100842ca42ec68180170f7ce5a3c463000010180500808cb329c6b19c344606c5c1800a0787b2189078dfc18e5985489078000040202806, 0xc3615251c9750ac9f00002329c3ea2964eb78c00cb00100842ca42ec68180180501008c3c635915a78e7c3ad49966b34e0630032c0040210b290bb1a0600601008c66a243d38a12b35467c0000101408, 0xca719c3b0d1cc7f225ca75521778be334cca0251525ca000010180501002c3f0d7f1d0251d441d087c7490001e004060140400808cb329c6b0fc38180b84218d3778cbe5695b9f1003fe7618c00c3f0e, 0x808cb30fc3b0dd28be2a1d096489d280000406cb063d244dc68260780400808c3f0ec367cdc90032e5b71489d28000780101805010020232cca71ac3f0ed24230e049729d02a372714cbd24000232c, 0xc6b19c3f0ec350e2cf6177d211e8e4779d12f8cd1fc89946805236200008c3b0d330d6715c9253610000101805cb3290e049d7b5b000630040500808c6b19c393708cb94534a438b377f4b0006307801, 0xc3761d24230e0498f9ca1e9c52a0cd7520a283490036102319c3f0ec35df4847a779c62a094753490001e004060140400808ca71ac670ec3463d243bd2f5bd8b4a2d10f788cb715de1cc6300008cb329, 0x82e0172cc68230e0497cf610032cca719c347b21890a0b5b0032c10b1a06008ca719c38b9358c3789f343d2148948a8a9956f4b00008c3f0ec34a8334cc7509427ca082b4a00008cb329c6b19c3f0e, 0x3a8fcd274ad2f61251d43ac5618c0000406cb00210b5b01729c670dd847a2163ed8400d871a00402060060172cca719c3f0e82b6b2b8c4d8a320ed1475a3e3c7610032cca71a0602e10aa4d8800ca401, 0x32cc6b0fc38ad2e4c396b4a00008c670fc39e82b4cc7c5de395217ede800008c670fc38a7379e8331de485227ef4900008c670e77de8484cd779e80001e004060140400808ca719c3f0ec346329cde, 0x337190080647f0d1e71a06d0f725de15c1e00001cb329c6b19c3f0ec3402010050181e18c571986bd25fc740731fc89d6de82cf4adaf4b7c65b390f13128172c8f01800c670fc3b0d394ae7edcb1eb4b, 0x4030230e33719010020191f4a8054a70d1e70f38f1a44f2907a1a37ceb18e3d0b87f7a1fb7785c0780002060cb04dc6826c3f0e740a8401c52ccbd96de800008ca70f3ac5618c00004030130e35c08, 0x1905c199c979000cd1294a91fa67490000101402c3f0e29f1a2cf2c2f74a010cb07803c64064a929c347938d130215a12564790641806b725fc0000100803cb31ac3f0e2b8ba3101e29cb32f65b07800, 0x91ccc359fc780601adc901800004050130ec64020191f0792900d2a79247358083330d1e40a15dc97f0000780100c04c64064a8054a70d1e70f38f1a44c020232cc38a72ccbd32f4a7f3491355b595e4, 0x38d2a47e800b941791cd848157f000cb30fc38a6791c20fde400329c670fc38a63d4ddd6a7f7483b790000230dca480cb08ac64741cc7f2268007800004050100200c08c670ec34061e5294a91f079e4, 0xd8ce9298dd791c28e9150fd51a85e400329c3ce9791e40032cca71ac3f63849cd4fc2a0fea1850f2d8c00c6b0f3f10874a1409b630031ac38152c9c2d84000230d2589207b292032c22b191d31ac3d13, 0xca480cb08ac6474c6a8043b63a8b6700008c6b0dcd137259388cb630001e0230dca480cb08ac64740071ac380504012248c22384856565259fc790510602e70aa23241b789fc00361cb329c6b19c3f0e, 0x2b4cc7463d37b7100008c37292032c22b191d31aa02a443b6f001d876451db4000230d7f3342589507b292032c22b191d31ac3f0e3095959165d276751cea908a82d0cd33259828b3da4000230d2541e, 0x4e36d0000b07808c3401010920449604095cb329c6b19c3f0edb4260ec4dd8b713a9d1390f12b76471a172cc110000b00411c68040230d040952589207b6d09b290ef2c13762203191d30fc3b6f2f5c6, 0x379d50001e0232cc348aca71ac670fc39fccd09525b69044230e049d7b6d7cdd571cae335d2dc4de7f0000230dca480cb08ac6474c3a808f4bddc4000232cca71ac3f0e0b8ea749002b9c72ccbd8ca59, 0x47c1edc42e51ea606dde2cdf3257637cc00c6b0e2cf29c3cea0780102319c34050489250530320964e21285cddd69f300008c37342589507b2c22b29c6b19c3f0e08c381275edb5f3755c72b8cd74b71, 0x3fe21018000205c18053760050000100c08cb329c6b19c3b0d00804014061d08a20096079fc255d57ce8451d50547672f442765c60984d2e4c3aa0040030fc64e30232cc348ac691319079ca4801d30e, 0x230e324cd33203d9c00cb329c670d23879211f7d8c00c6b19c3b0d054b24376176c79d78000040c034020230d25496249d802f292032c22b1a07c35122a6764000231a4dd384c22d760000230f3d900, 0x3d4dd4e35a85c0900329c3c2a3a5cd0180000801040117540500008c37292032c22b191d001c6b0fc380b0300d008952589201406760347675ed8f67025e244d294aa12974a637564595c2a4c3f00800, 0xc6b19c39e42e0d7191c7dc4263790e4636f85d523967f04400c3f2901408cb30d22b191d0027f0807ce843c3630100100c2e15c09024000230d248062581eca480cb08ac6b19c3f0e14418109cda88a6, 0x4004030232cca71ac670fc3b0d1d08a200027f0057ce840243551c1129cb32f4cb78c1b2d1e2008000230d2581ecb30e044c4135c7044000230d24b297f1f37dc840d70f3c006545472581ecb08a, 0x2c9dc078000040d0300bcb30d223291fb191cb1ac3f0e394f24235a024a62c965959134fd3e9f6ad540090032cca719c347b21890024110032cca719c34721f8889fc090032cca719c347a23c859f805, 0x7676e75a589f8c4134c372c090032cc6823126a07640007805cb31ac65d5451d6d736e125d50031ac670f450e4875d60032cc3a7e8ecc3754000172cca71ac670fc38383c76e875d62e5140ec4da8415, 0x748aed69c73201e0030d02491cb088ca47ec6472cd0110340d00005cb329c6b19c3f0e894e43c4ad9fa3b124a62cb6b960c4135cb03400cb30d223291fb191c801c6b0fc380c0340504409079d5298b2, 0xc38f2400aed69d4320570434a82a51215cb0030d02491cb088c64720209200729c6b0fc380d040120441e144180b84285d38454ba0993f855e3774f611cf92ca5603400c3491047291fb191cb0fc39e8, 0x48000472cc3488c647200408ca71ac3f0e2441e144180b84272e174e1152ea1578cf656c26774b2758104fcf9958f900008cb30f3fd5a9d9d60001e02b2c10b290bb1a0630d244111fb191c8010230f, 0x1e67d07800ca719c3f0e394f22ba3f04800c34092472c223291fb191c80824b1ac3f0e03412cd0050441e2bb5a060423234a8280d0000d0272cc3488ca47ec6472020920070f04012420f9238792127d, 0x2f8a80d1db02800004030232cca70fc344202857d895b596809f4eb211d402800004030232cca70e0ed4971e3d108bea00560030f3f3293ab1937b0e29c0100c08cb30d8fc3b5255178056028577508e, 0x3f0050032976e3a0d40a0030fc38a7c64deca4ea00403048f5cb31a02810015d5828b22b4b930e5701400c3cfcc38a7c64deca4ea00403048f50232cc681e4a92245456029c7134601ae5877930054b2, 0xcb0bdc68b3c3ca700808025e3118bedca7c034000231ac670e06cb443de202400004030232cca71ac670fc3b0d248721f88802491034a7378ea3d41104863014ba31258054b27541035c0a44c794c21a, 0x4e130848e93769fd683f96ddd310460030e32c02010050231ac670fc375e0351338c79848f6079d4034000440814f1a06f2c11b0fc38a63d9c20d01e00008ca431c681bcb04607c35122a604400c38cb, 0xc35d037ca83ad00715d232ca0726420d4560032c03448ca435c681f004031ac04c38c82f4b3c3ca70080502319c34e31e52a47f5b119e3869533d900959cf05446000040140100c08cb329c6b19c3f0e, 0x37ca83ae4211800c38cb010c8cb0bdc3ca70080500403ca71ac670d0346b0441f0d448118561cc94d6cf90ab66710ae0d4000100500403cb31ac670f8e8dd43612a7d080fdcf3e4007a008ca719c3f0e, 0x43486242a69fd530d4000440814f1a06de8cb319c3f0ec341e734ac11d0870b61855d22f0c84387b241e0960ba15800c37290d47f51f0e32f2c2f71a2cf0f29c0200403158467204600008ca719c3f0e, 0xc3b0d244731fc89d6f4b7c4e43c4ff77e812cd5a23e5976035003290d42e15c0d03400c38cbc3ca7008040140100c08cb329c6b19c343551c7f505e81191338c794a856740a83acf6401c9849d212130, 0xc3b0d0d4260ec4d181e8244731fc89a9282d6cb3489df7787ad9c3500329c670fc3b0d0d4467c5d1394ae1e885db03500008ca71ac670fc34e43c4ffd91d07481b1ee157ed0e118000232cca71ac670f, 0xf2cc3b0d31090711c800008c3cff00403400043d805cb30d73def240499d8480000100f2cca71a0983b136a4118000232cca71ac3f0e0d45c08c38125ca740a83fdc52ccbd9683500008cb329c6b19, 0x28047018060000201005004030232cca71ac670fc3b0d29cb32f4c803410d28351442e11848721ca4e0ba855c41cf5b0340000804c3f0e29c010341000f1a2cf2c2f74a0d729d8a5b3c9ca0000401401, 0x31a0632c10b290b84601051034020140100c08c670fc3b0d4e0ba019c4299cf049001ccde854060000100f1ac6515021380632c10b290b8460105100805c3f0d21b5b1ccde4621578c4854c109fc57, 0x214060031a0600100c08cb00656c42c670f037290b846010510170d2430e720a673c1237900964b22f05747d0859409958b802400c6818cb042ca42e118041440500403c3f0d01b623c88673e5b3d406, 0x78122456800c4eb509de2d0c97203f056143d4dd78dd5041652512a0d135190f93c0090000d01005004030232cca71ac670fc3b0d144180b842118063109056dc8299cf048f2400de964090434a76251, 0xca4e92b0f038e3a0c4000180200403c3494281d27a02e0030fc6404374f5c38a6024060080100f2cc68352b4b930e5fd701800006034040140100c08cb329c6b19c3f0ec34c42404d56dc71cc7f22412, 0x180d00808c6b19c3b0d06cb443dc57787306c000180d00804014010231ac670fc3b0d3d4f6060100b842078b443dd077873060000230f010f63d4020171a0c42e07a1a7501f10800c3f19010ddc38a6, 0x1582e00006034020230fc39d0714a811c00060090100500403cb329c6b19c34731fc89d6c1e4565b8512f1080000403c372c227191cf291ff5b060090180d01005c6b0ea083b73de00fc152ea5807800, 0xc08c3b0d714cd0d07b21a3f0d0000b86306c08cb30e0340600818c3cfc045c52f83400403334040171a71c261ae14d7834000040140100c08c346014c1173dcd2801100006008040140100c2e10847, 0x403c6b0e71dcf2e8158502e000180100500403cb329c6b19c34731fc8907b5b456140552f73c46078000601b00b1ac3f0d0b8633f0110d0947521a07c1100018c3c2e3f011ca4eac64de0180d00801, 0x780104410060060080400c08c3f0e0d5e811cad14c5c7bc340001e0180200403ca70f0b9e80d0ea0b80007801044100180d008040140302329c3b0d0ec60714cd33367944850d000078180180d01005, 0xca410049e03a9e8018000200100f0f0250006c02c6b193790e85410000090180d008040140100c08cb329c6b19c3f0ec3418044100782e1ec860d0de3aa828fd522e8cd961c50550d1805c7e76a02400, 0xc670fc3b0d3a4a6374090fc15a85d5218090030fc64043770e29b293a4010180c02c0500f0d028794a9297086b199f90240000403ca719c340d024061cc7f048060000100f0fc38092bb193940603402, 0x2c0401403cb31ac3f0ec34ae2e8c435c090280d85258280bc7086b07c66849ef41c10000010180c02c0401403c6b19c38b24375e1ac667bf5f034000132cc683f0565802800004060300400f2cca71a, 0xca71ac670fc3b0d3a4a6374f60c75a044120984d1806b025d43589f80c09000010180c0100500f2cca719c3f0e3a4a6375c47543f04800c3f19010ddc38a6ca4e90400100f0d1ec868f011000010180c, 0xca42a0040603038764180001000403c6b19c347b4541104800004030180b0446b030040171ac3f0ec3614054b2d78ac359cd80c9f0440001005c681273e140541100010004060300b00804014030232c, 0x282582f1c21ac1f19a127bd07044000631a01015cb03fca42a004060300b01403c3f0d06c902800a4fe123c107a7e705900a00010004060332cc6b0fc3b0d0476edac8f2b4b995c1b0031a01015cb03f, 0x1005cb31ac3b0d4e0264fe1a2808e710bc2ca5604400004060300b0100500f2cca71ac670fc340d044264fdcf2821241def08c3812613d747a0340003410004060300b0100500f2cc6b0fc3b0d04490, 0x1ac0d00011004030180bc3d080400c01005cb31ac3b0d060a027c1b8b4bc80cb904400004060300b01005cb31ac348e27e568b53e06c000180b01005c6a127341f06000004030180bc3d080210004002, 0xc3b0d0480a0780d2b0c22e0d6062562809f2f20302800c6b190110dc38b2004060300b034d60400500f2cc3e46775143936a0984d97c49078000400602c040140100f1ac670fc380d394112c90dd79dd, 0x238100000100f29c3c0a3cb19394100180c0132cc6b0ec34121e88f216879104d720b9057600300002410004060300b01005c6b0fc3a032b4b935a13034150480002410004060300b0100500f2cc6b0f, 0xca4f202404cb31a0a83f05405014000180b0100500403cb31ac3490282a18493f01400004030180bc3c0a42009008040232cc6b0e030c92f0b20401107cb84fc537241b030000180b01005cb30d84a56, 0x58c02000010051bc06000010140500194655961c0050000165d9800804000011c071664020030dc3b0fc680800403010020180b0240a40108030a00140d044b84c21a004000300100c0602f0f02908, 0x9976386f6410c42daf008000140163d981bd904310b6b80c000010140a0099165d8e1bd9064ce7028000140163d926606f641933a00a00008bf40900008024a3689a129408001a3691a52900900006, 0xfbbd70bb2ee6040f002f0bb57003c0003976b96e35d00e002e4b89740380000d0803400cd003d0c0e03f3fd0403000090280c0000a0080a0000101710c4712c4f14c5716c5f1800802000010140c, 0x30080601b00001bf72ac0f28caf24c9f26060000480c05702048000481503301048000480cc00150001202009bfc1200008026fe0480003ae6b8ae35d4110000eb98105d6e4b880f04000b96e303c10, 0xb831098006f9bf701660c400010051402e00005ccc2a00001cc82600001cb423000150201e07c0000405012fd02afebff01c0818c6f24c7325c771ec7f20c8722c8c290781e001ba6edbc5001e00012, 0x340c6f0bb57d0d400be6fabed880d000bdaf7be1880c4000a8310a800b4ed45b831002d5b5ed65b42a0034fd4167d48260000807c2308c00bf40abfaffc0301c081808f2ecbf30cc42608c000982a, 0xc54a0fc000c5480ec000c5290e0000c5210d4000c5250d0000c43461c350c400bf035d0c3b0e188b7add5dae4b89740d400d0c38b72de5dae5b8d740ec00cfb3fd0438000340c435bbd7dbb2ee60435, 0x1580008c1002c5114e9c158000c56414c000c55c144000c55a140000540902c380d4100d047120499244d0003133049000313584800031338470001506c0b0e035040340ec3f10a8e118000c55010800]
private def c_0_1 : List Nat := [0x290000c47a28c000c4e41c40000f651c00000d381bc0000d3c1ac0000d3f198000c514190000542302c380d4100d05717060a70630000356c60000035845c00003594570001508c0b0e0350403414056, 0x158000541f0244d15863192a8294ba1340000cba2e8000541f03008190110982a0400baa0661ac6f1c0a5280c82940000f683200000ca028000030150201b1c4a32924d80c7e294000300908ca62f270, 0x982a904b42faa686a83308e822cf20000802492325ff3a00000d2a39c0000d3f4f138adce400003218cc000033c84d0001506c1002c340d4381184d158632968e1180000d4d2940000d5118c0000d49, 0x7c230201502c102945618ce433046044260aa8e38ce744c793c8a92d4bf86e6a97a8325cf94c1538b45714e931c8f2000314dcf90003125c970000c06c1507c0908c0802c63158102968e1e51338c11, 0x988dd4940000c31028ac35cd62e246298b2988d600009020230301f056a5b04b43e4c2239149090744e1b484000c50741c000c6be450000202307c8a18153142193e530ae50c00003499080001b03009, 0x4300006c0c0541f024230200b040a5158633904d044260a8f2420e01d510431212fd2549ab744cb8a1242238e83c80038075442194980006c1f0240c054102940b18c56118110982a2d13094cac2e0d6, 0x18ca5134cc390f243c744311949921adcb548a8890c7e3a4d712214918b23c80000cd735c0003008054e31e61a488000540806c0c07c0944cb8a22431f8e933a142c921000030c4d233a463380000d22, 0x2008a906833a08b3a00003008024230541b3c8110982a02cac35c4830a5d228be18153141224850ca383b50abf4840006c15118110982a912930ed1990521000150201b0301f02446044260a81002c56, 0x540806c110982a02d1319925ae4b2436038e87e4a4000c53e4940008c1b141531803b50abf4840000c9b26c0000cd2348000541f0240b3a1132e2433a0000541b08c08044260a81002d2190c7948874, 0x44260a81002ce82d10f4c1299068e2a4b538d1398aaa3a4e80001f06d303e46f0ed42ab5290000c08c0807c093c8110982a0400b3a0a9348472d4bf9708a181531421926c97486b72e1293a0000241f, 0xa8e91f80b3c08404212199254de1f41103991370003140d0300003411040000826c978b5370001506c0c07c0908c110982a040b443c6f3e5304a6ad904e92a4b52fe55a0d534a8000241f0541b030f2, 0x4dc00054230207422a834fc0006c1507c0903008044260a8e84dd0d2c8e91f8f202c424a8f0210102a50440d3886896256214f0000c4952540000c96258000541f025132e2454e0000201b07c0c04426, 0x466895200007c0908c110982a040d211cb52fe4da78bc5000007c15024b24363b8e4474f00006c0c07c1508c08024f202ce81092a3c084044260a8101f8e94dcb24353c87c9b25c8b4fe1a4e0d211e03, 0x39c47122454a8000300806c1f3c846044260a81002ce8108843c12a4dc8050a1a4f066496ad3a00006c0902ce8108f2118110982a041374f14052241334493264d4dc0000ccd3340005446044260a90c, 0xa26121c940000090201552046044260a80b9363b334d71ca497fc794f00006c0907c0c0540b040110982a118f23a03f4a9483b0482e449ab6491986b1bce39a937000312e4b90001f054092c90da263b, 0x300908c103a0ec0fcf2118110982a02d2a324d211cb52fe4d298bc954c90000806c0c07c230240b040110982a118f23a03f4a948205374f0c9298bc502492b0b830a56324000301f0201538ce744c79, 0x27d480003127c9f0001f08c0c024b22f2111ad2a4dd3c30cad95d40000312b4ad0003130cc300009030152b8e59113c00003394e5000032b8ae0002302214960904dc0000c90240000c53a4a80006c1f, 0x15020092807927e4580cd75280007c0908c082d4bf8665c229490001b0241f0200c040110982a118f23a0810fcec3247e3a54002e112d46b4a9484f214990a0259078a1480000c02408120ad7fe13, 0xa11260001506c0808c091c87e2223c9fcc43a00000cc4310000201b0301f054f2118110982a0400b3a0810fcec3247e3a5405213043549528c90001502009528487fe451e54a000090314a7fe1f2b14a, 0x17051a4c460000c0541f0241b040c9440e0420f2118110982a02ce8498e937689338d60fc42928ce0000c07c090541b08c08040c94407538108118110982a02e114c10d52526358742008a7fc792108e, 0x540820475a0cff000082809f884f20000906c0c054ac3c0e3908e00001b05409030ec380a9904d600003400ce000313fcc90000c07c090201508c46044260a8103250838075440ce298b22f21195472, 0x5240007c1002cf94a925aed480003123c8f0000c08c46338c9044260a8f6180509c14000023170519c1260001506c09030230200b118a83acdf38010358ce324110982a3d88854cf287c8b3fd000001b, 0x2a1485241002ea5aeca52043f44cb819a84a721d211080d09683e443494a0000c07c1b05408024df338eb2a1485241002cb54406b9069c874a52043f39c381e4969120f35d100000c0400b3250740e7a, 0x14d10440000240c07c1b02015521490400b2a0eb338df4414a1be1d330a026c9653550546440d038a71100001b0400b0fc42b0551000090400b348d783d50000031ed4d0000c07c1b05408024df338eb, 0xba57c0a80000f47440000c7464000000f45118000c7440a8000241b0540c08c0b040110982a118f62a0eb324ce37cd638100499109b67015c0b0000c0240808d4004046044260a8f6324ce4980b30c8f, 0x2b65752800522c75240044140b4d480034c5bd400034f5b5100001207c1b4401200304c151000023054080a81b2414d330891cc7fa09000002acf84600359038100440bb6340d082a11900443485eeea, 0x7c1508d5015d5a44c664967d10863ab5500000c06f5995a9f3c15a0001f06c230540c541159fc4d19863a7c53546931c5500002314c579c15100003455150001b03258a844d5400007c23030092e4c3, 0x598000540c06c1fd64230215b5284d3940d9116184d2595a122396500031215610000c07c23024ae2e8c49615b000080301f054a31c46484d5a0000c07c23024150201b2f0b2298721f9505400006f59, 0x2995c2900d95a12238a4000150240807c230301bd655a528662e91523c539580d41e213324457010cf86f0ec50a98f05700003023d645395907035665715c000315715c0015c592b85700007c6b4aa64, 0x90301506c0808c1fd6550298bc2c95b5296554537454a45709095e21586445933e01c5c4e8a4000314e93a0013a4fab84e800d641f06c2318c6615c6f15860a99640000907c0cd6423020662f0b2, 0x2e4c32b67e874a34e8000540906c0c2b4f11c44d4f0bc0001506c2302090534cc5848fa1ca60000c06c1fd6423024a62c8bc52950568a43c5074e8664dc4d4f0a40035908c0895a122393a000313c4f1, 0x7c1b15d3a454663a0635933e01c5c1aca5a9c07003590541f08c0c0241b02057240c42207e1c93a9f4e70e0e89184d2e4c32b67e875614e800d641b07c230300905408240c42207e1c84218ce8934e5, 0x2b507541152e86691a441c8cc84a0327d50000090302305408d641f06cbc41cad3c4712913a222143314d282444fa12041254d6adacd415400002009ce0d226cd77fd3e000a44de5801d3a00015d6423, 0x134cc3ca218488f57010cf96d592703c80006f59030231373e3f152592765b400d640c06c08134cc884f2598978a95c0001f0550d545510000c020153747254213544000300907c1506f59020a41c4f1, 0x3800a2cca88541e0033ebf6fe2240a29effc03011cc1ec08b30607f5700a0015c5b4eb1583b9646f3e6b357000a02a243d6d000601415ca0a99134719d95c000e54565b5700007c0c06f5908c0819950, 0x5d000cdb355d00008f591181b140531083ba116f000150241f06f59030083c95a198ba455502924458603282120341e0409b59a2a0780006c15d64230201f03009291152ea46cf8fc4606f0ec9646647, 0xd6409118150300a2cca732e152a0df9257c0035902446054a435ccd9164946576001672709c00005010651940059d7f5d0005d167cdd6700167b2f4fd4167002cbb674fd496759c000c5745d000cd174, 0x60149434dd3314d290e85d0a0240b94953b07a12b69373f13454a5b60400010050a4290002a0244607c0806f590540c3314d290e83750d2815a299514961238cf92e518259765f2475fc0008c0807c2a, 0x3750d568a654525848ac7fc9c241182e41e0353754a82504f09297fa645354cfc3e6f25d0296059baed06384ed6c02e9e1466c47861dad6788c61c00388ee6cd870000806c150241fd640c08c2aceef1, 0x92987631ff2717f6219b38d19a656f14d533e57449d11aed8e580efa3d8f001aa6708d638006a9b83bd8c002f1ced06384ed6a9b00b9880004608c2a07c0c0241506c08d673bbc580524a4280cc534e8, 0x66d8c0b98f6c03e516af89841091ce61c0001424090000104110400010050f83e0004608c2a07c150201b03009d66f1ced80524cc534a43a0dd434a0568a654525848ac241182e41e0353754a82504f0, 0x64000019f463c000105a16800014320c8000104c1300008c2a07c0c0241506c08d673bbc580524a4280cc534e83750d568a654525848ac7fc9c241182e41e0353754a82504f09297f1fcfc5417461d88, 0x3a0dd4355a29951496122b1ff2717f2e4e3465182401e0353754a995be44335533c053a10eb3f25b2ce825047f3e5505d06525aaf105ce7944cb6a8f03d271e2966c19c0c9c516a375ed8f42d9b89824, 0x290e83750d2815a29951496122b090460b90780d4dd52a09413c24a5fce354d19a6453a10eb3e5740b9900f9466ddb0b69115825c6400008c2a1181f030090541b023590b987ceef160149290a03314d, 0x8d813064330000506419001098b16cb1acd6119400167611840033bbc465601101019264c00019ee648000144010000010330cc0089a22099910004608c2a07c150201b03009d6587ceef1601493314d, 0x3750d568a654525848ac7fc9c241182e41e0353754a82504f09297f38d19a656f910cd54c53a10eb3f25b2cc7f3e5505d065259906a9b80f94620edaa6d7d49db0699912bd0b824337158f5ed7964d94, 0x5f4255820470dc62bc1aa6c7882602151e963c6c5e56c642c661179000067d990001670146c1b00001054150000101a068000102509400118230a81f030090541b0235961f3bbc580524a4280cc534e8, 0x7c0c0241506c08d673bbc580524a4280cc534e83750d568a654525848ac7fc9c0cc2966e2b4250b38cb90780d4dd533c1194609054a9914e843acf961d819717f5be44334fc96cb3a087f5417419496, 0x9297f38d19a656f910cd54c53a10eb1fcfc96d741949642d095e6dab300f5181aa3dd049c78c25902be101506264a965a91b5b298634c55e4000198d63400014041886200012c1b07c21900002a08c46, 0x45d1b98d170000907c2a2ccb9ceef15d025581c69e01a64c00118230a8090301f0541b023592833bbc580524cc534a43a0dd4355a29951494330a6122b1ff2722b66d87241182e41e0353754a82504f0, 0x848ac7fc9c0cc2966c0d60587241182e41e4dd52a09413c24a5fce354d19a6453a10eb5be441fcfc96d7425adab300f5181aa3dd049f0964117635366de960c917000c5369ab9e5364d80059cda36800, 0xa10eb3e5870cd81970ac7fc9c0a59ba09419297f5bc7f3f25b5d22b5e593b6acc45d4642a8fb192746f09635902c1170004608c2a07c0c0241506c08d673bbc580524a4280cc534e83750d568a654525, 0x5e425428b0b6a3682c1a175d00cc000145d17400019e75e40001005154550002a0242307c08d641506c0c11b3bbc580524cc534a43a0dd434a0568a654525848e32e41e0353754cf04651824152a6453, 0x8c1f023590541b03046ceef1601493314d290e83750d2815a299514961238cb90780d4dd533c1194609054a9914e843acfc96cb3a087f2b0f954174194967fc9c61c330a59b45f4f44026156c673992, 0xa656f9103334d90c18cd54cf014e843acfc96cb3a087f2b1505d096b6acc03e0b821170c052a3dce7082419d9b803094697f0000519c670000414852000040c030001d17405d45c0059cd334c000a809, 0x299512e52507a1238cfc0353754a82a665b1fd6f2ce440ccd3c197f5f60482c260cc00048230a846d640907c150300806f3b332f1601493754d290e84355a299512e4a04961238d19460900780d4dd52, 0x540807c1b08c2a030090cf3bbc580524cc534a43a0902e4c32b6164be133a67f8f1522ba765bc000540828ca62980011815d640c08c0806c2a07c0904b3bbc580524cc534a43a0a0240dd435184655a, 0x54993000080241b08c0c057590a81f35cba2b833ceef1601493314d290e82809051d419fe3a548e344e5b8492f61c00030150a81f1c46456a164bd8100012c1b3bbc580524a45d00f09ada8117d5fc00, 0x65800014360d8000240c2b91009ac66119589a0b2c0d35e595000067c195000050106e1b8000301b021cd75cf026eeb616f3bd1866180004b06270d3705940001b0201f054230a890534cc4bd0e56e82, 0x240808c8f858c3cec0fd4996559974764534e00811986dc29091c37442d162b1788546780001458160000102d0b4000f836735e205c54ac598001b0a483e0d9cd78817152b165c000101705c00d3f51, 0x3159749c68579b55f928b85b6110440000111044000060059900400b1468609e6a40dc319a86d52e1a000019ea68c000105f17c000b6a2562bd6a90b405928c1435b16a942b22eda2001b8ad95868400, 0x1a00007c09054230201b9b5269c08f884cc5367fa8a3da10c3858649121fcec9c678babc580bc974195a10b5dc734671ba0b888d3925a2b6a69580af42ebd6485f4054050d6c71630b3ae768d842eea9, 0x54230201b9b5269c08f884cc5367fa8a3da10c3858649121fcec9c67af15d04405ddc734251bada1a036110000240808c2966c178f48f30c65601b7ac02e5760b34e4947a9d5ec6268cb0315926ad31, 0x43410cf92f4c096cf0d7108f051eb3a90b919125224bd549598f9dc8ee87868de47c675085023cc937c4488a04418d3768e16c02e6a829096da03d1eac29d5ec62b9da3610b0316736ad311100007c09, 0x2c865534cc3a194310ba6010d6186c1b93e0433ccf92f51c423c13025aa4acc892f4b9191258f9dca1e1a3786723cc9654cd110440001f0241b08c080540c60065534b2330e8618361b994310ba2b974, 0x242a06c231180cd641fceef15d306601493314d290e85fe0b5f6ccb6833258a0242462b8ba35ccd8020861d93a91525667f4ea93509301421532666496a611052745c51746e0001b07c1508c0803009, 0xb69900cc65258a0241819186e2b8ba35ccd61d101560864dc37096ba905d19d52565c59fd3aa4c45169424c050854c937e668f4e04942447e1ca77094792d3186e000067e0c600004114450001502012, 0x112c4b000e23b9b4388001958049d2d318dc000050e43900031d2486000311ee032147a8ec7b000032187b8f07b000080480906c231180c07c15d642aceef15d306601493314d290e85fe0b5f6cc, 0x70dc20b85d0e467169b76c200440f75ae543b91631d792acc19e86e000b131dab31c00d64150201bceef10ccdc0b980524cc534a43a2f25d0652818d318b131d116ae2aaa93963ce26b19d12c9dbd4ee, 0x20090542ad642307c4606c0cceef1601493314d290e85ff060cd74194962809082d7db6acc1b8f63a67f1ed53548ae2e8d73365b8212f4d50ea09478e8e30e08648a8914cf94a4f145c1a0c0529b1b8, 0x5a9543e0bc9e4ee001675e8bc000050701c0000808c2a0540c07c090cf3bbc580524a42414d1b8bd2ccbc85864918ae2ea5b1b800020230540c07c090cf3bbc580524a42414d1c4bc91a5b2e8bc00012, 0x5409d656f0cf3bbc580524a43314d3a09043a825047b35d471b8d3929745f6da5180fb323a0e28952d873d935259223e50f281ff270cd2e8ae9fc6566e240a41c45e6c6e1e11482e6c12769cdb5e5a3, 0x3a1411ed873d9352594735e3a488f90e2891b8d3928ae9d8ba9fd745f54bb6acc518ee45c41149b874429129b73b8005f574195c37684a6ddb00a5279b1a72bd17000051284a0000c1181f08c2a06c08, 0xb84c9eada9b08d03caf42cf769e2e39a96071c563c5a5ee104b80049a2e0a6af6e0414a000d3c5549800ceef15d146532da45c000242a08c150201b0335907c46ceef1601493314d2410ea096f0cca4, 0x13296b696b06a54741731853a4e800019f24e80001567184610000c07c4608c2a0541b023592833bbc580524a43314d3a17424282504339fc9c3e5478e838a25174a1c243ce314cf654c6525aaf6e188, 0x7fc9c61cf64d49651e3a488f93ba4a0e28945d28769c34a50f2ba7614ccd54cb34b8298bb4f440263dec65e4b036cda69d274ea780693674296184624fac44b12c000067e93e0002a0541f09b4f4382e, 0x1ecae2e8d734d879da3a7fe4a3d8384889ca24f93b9174a1c34b19b8982903db8b684c3b80003046d640907c230a81b02015ceef1601492916f1b8333314d3a09043a825047b34c655d12f9fcba280d7, 0x24ba45646a4cc345c00020230540c07c095bc33ceef16014929090534ee85864918ae2ea5b3b80008c2a0201b0240c057591181f5bc6e0cf3bbc580524cc534a43a174258a02412f4d50ea09475067f, 0x7c0911b590a8230301b02015ceef1601495bc6e534a40cccc3a0903b9529fce96064634d41335422f5932595b4c21537e3d47d762b9179992556693142a6109746e2b61151e7468f131280001507c23, 0x4eebb4b00007c0911b590a8230301b020154a33bbc5805256f1b94d29033330e8240ee54a7f3a581918d3504cd508bd64c9656d30854df8f51f5d8ae45e6649559a4c50a98425d11e1168f744254b000, 0xa59b4b1b147912b6abb095c305d2665a7267b538c35440528000460a82306c08054090301fd65285373bbc580524a40cd6f330e8240ee54a7f3a581918ae5059345e664955b4c293141595d12cb6960, 0xd512c0000510c430001f02446d642a08c0c06c080573bbc5805256f1b94d29033330e8240ee54a7f3a581918d3504cd508bd64c9656d30854df8f51f5d8ae45e6649559a4c50a98f0280d77fc9c5d128, 0x8c0d39251e385b1a4837a757b189a3368b0316736ad3136800010370dc000242a08c150200c06c1f1182e0a59bceef1601494c0333314d241529fce92f4a43a17425ada095c37181710d969ca30d4d01, 0x1923e47f3e14159224a035dc2195cc2720034e49479b10f8371a06800015cf73ace4108f4da47cda0001b030090a59bcf73a35e0034cf03682e92692384da0000c024230a73dce40f19580310ae80220, 0xacc642e5dc5d0251a2da0940008c0907c0806c0c0573dce410cfb3a3c0962e8cc10ab34961a37d4d31064a1ea42f48919594368689b4680001507c0806c0908cc4330baa9158cf73903c1010ab32e4bd, 0x201b0ab590543eceef1601490cccc5349054a7f504cd508bd37e3d47d25564e956d30a999335cae290e85d096280296dc2e4b00f47a30a541770844094375ae9d1a0000201b0241507cba3333dce842, 0x5f44c1a813af5aa4052c000041a86a0000808c0907c1506c0ccf73a3c220ce410cf8df324ba10ab3190c4a90bd2e63e47cde494d7225742bab6b6a690dd7d13106af66d4059e04cda0001f0300911823, 0x95c20940008c080241f0541b030656533dce8f088339040ba33042acc64312a42f4b98f91f53687cf8964961a770d7800d3768895d0253680f4792ca3c374b906385aaa482e09400195809b5a24b800, 0x508bd37e3d47d764a0686a83e49559a98f05d00f47a950b5c3708440dc25af56bac024645064b824000080241b07c1508d4d330c42e87e434b2cf7390433e4bd414c142a9152ce8d710ab31928714159, 0x334d7508a43a065281c3709921a91036844a56021e0250001fd64460242a08c0c06c080556f3b94dceef16014929033330e8241529fce9606462b94164d1799a93140a035c6e34dff2709656d30854cd, 0x4a06849559a98f05d0656a824b697d644af4190b9b4250b526a559e1e231809010dc131118509000019f511000d64090a823054080301b07c46ceef15d2da27180524333314d2427f3a55b4c05050593, 0x4a03e0902e6ddb0446bb58158b68240001fd64460242a08c0c06c080556f3b94dceef16014929033330e8241529fce9606462b94164d1799a93140a035c6e34dff2709656d30854cd508bd37e3d47d76, 0x90713c4c991a3b3a541541934c215090000201b0242307c4603015d642a5bc6e0cf3bbc580524cc534a43a174258903b8bd549599fce9505426064645e932b8cd34d5b64e66141304961537e3d47d76, 0x9b5df3ec4c9b0296a5b73b44c0001bd64231182e14042ceef15d2da582c19b54cad8296a5b73b4680001f0541b43e3d159290dc0007d378486609400020150301b0a84607c33ceef160149290965356f, 0x5dc37099466e33384ed12867a184a000150201b02759048d7ceef1601493314d290e828306270d37fc68000150a80c06f59024231185030c423c559ceef160149548fc3d4ea378a75d02e1a158116c1, 0x70c170e400d644607c090302a08c150201b330a60914d240ea37a82ceef1601493d4a78fd932b8ba0cd529fd423363d0d68ba4cfc280960dcdf869251305030c4244ca43a02535d59196c19b69163029, 0x20c67881105ad79840db19c00d64230200906c2a03015118ea378a73314d8fccdceef1601490cc90a09529fd428f4df35cf519496280af42e106498f5b06700005080200000908cc38cd5d6dc3e0e5b8, 0x3008c8304b0001b02015534cc490bca349c0018d941241b80008c0906c150302a11808d64a0258fc3a8de29ccc5363f3373bbc580524332428254a7f50a3d37e280b4680d68b108d73d4a43a06534e53, 0x5d2cc1283935c296e02d708203c66c3ee2830dc30f85010959bc865575b0b085d7145a19e004416b648dc3f8f41b8b18408394c9cac9163184b6f5b60e877bd59a3504b000010e83a0000908cc355c4b, 0x8f4df3f0f5194962822904d0b4419204c0007c4608f590240c0a8150201b29b3bbc580524a43314d3a0243d4a73a8de8fd93280ae3f090a0952094cd0ce7f50a3d0d68ba4c960dcdf869252e84c1a00f, 0x8f4df869252b835a2cf12e8a43a0f564c25a4c4c1a2cc128390a66c6e02d3ecd77082012c1330e0b714671685d0035908c460540806c090302a29ccc534ea37a3f1a0cdceef1601490cc90a09529fd42, 0x3f8f41b89c2eeb21780006f5908c461404257c670e85eb0c3a000011785e000011a467000230540906c460200c0a81fd64a60900fceef15d0fc28096601493a8a7378cc5363f334370cc90a09529fd42, 0x60149290fc280963a8a7378cc5363f334372428254a7f50a3d37e1a34d383ecf564cae2e835a2e934944c0a5b80b4654445e6496a50c6e270bb9ac5e00008024460540c06c2a3a8de29ccc5363f3363d, 0xb5c2080fb0f80f109135646517a8619d925e4f42ecc56e45e001105a94319ec91a4bcb6d89b82cf5a467002b2940bb1a400b3adfd306719c005a34dd38670001f08c150241b118080302ad6433ceef1, 0x4c5d0eaf5b849d179a00841300001084210001f08c46d64150201b0240c0ab3b29ccc534ea37a3f34cfc28096bc580524cd0dc332428254a7f50a3d37e1a290e835cf564cae2e835a2e934944c0a5b8, 0x3ca6090a73314d3a8de8fc6824282ceef1601493d5932b8ba0cd529fd423363d0d68ba4cfc280960dcdf86925130c3108f1290e8094d7566f25d2cc128390a5b89b02d3edc370a280804b82cd394c83, 0x240c0a8a6090a73314d3a8de8fc6824282ceef1601493d5932b8ba0cd529fd423363d0d68ba4cfc280960dcdf86925130c3108d703c135f63382c2934db894d4c04c00d644607c230540806c090302a, 0x44d253c44230c501306804eda5f42109b525fe22658d33e93894e7a53156ada8c05d2770dc2a486a162c47145f04c000244606f59bc73b5f442334d78ce0b0a4d36e25353021003591181f08c150201b, 0x2359118094001326c96280d7334d283c21000080a81507c0c06c0911823d6433ceef1601493314d290e85d0a6258a02402429cde3a8f53f2828fd93549592b8ba35ccd9fc250dd428f4df0d61aa2e93, 0x11cbf944420ec3f39285a91590e4000202a0540c1181f0250e37900258a82d2150cc0002015d642a1181f0251f400134709b258a032cca5f20f2d0250001b054080a80908c212414d332828fcbd09000, 0x26c96280cb32a0f09400020150241b07f591182a08c214001326c9628090330244710e47c250cc3983c4830a511083b0fce4a16a455424000080540906c1f11b590a8230902547d0e4001347021240cc, 0x2e10004c24511473a89624285145550e4eb8546f3e6ba0e4000202306c2a0541f033591190004c24511473a8903928eaea5b43d2a1c039000080542a0850004d4d0d11c91c3300046023590242a40013, 0x8a0eb37e8e084000201b08c2ad640c56453090ea2400d41e760e800020090301f05759400132d4a926ca038d1386c390000802415d642a0854d120330e43847e470840002009d642a08c0c06c4607cc2, 0x4c83383cac30a1ba9d0440c5155676084000201bd641f0a80c08c09400134c9350914451c9b280a92fe1ba9c3a0cc00023590a8230241b118150310004c245114726c962802183c472a4bf0cc39a143a, 0x946a851c5ca9c24003590304607c092e0ac2a0b4868210001b03009d642a07c46020a02590004c243a8212a0b4855354c8c804c001180806c1fd64090302a08d0004c24511473a89b258a02402508535, 0x43ccb308b8120d72b10e0933bbc580524a44c0371fd475060aa7c02220dd8481800031bf402bfaffc0702060851ea3b008000240c07c13118080a81bd642332cc22e04835d0440cec35932874560ec8f, 0x8690f1bc18090253a87f82a17584a31353c06000027590a84606ccb120d78f4560ee5109400027590a8130540806c0c32c4835c7337a0a85d6128c4d4f0240000907c46d641b0a81308c08030153e46f, 0x94000241308c460201f0a81bd641532cc2120d71bcf98743328c394382591d4739e840e40007c460a81b030f91bc24998253a83900031dc03300009d644607c2a04c150201b0302132cb8120d72b228, 0x301b04c0807c2a054cb120d73a87f82a1728d151ae47ceef160149291189183a000090541f0a81bd6413020231180c3acc9338df0e4cb308b8120d7439320973bbc47f51d8082aa65248f181533da70, 0x1181308c150202a06cd7120cb060742009522a0a224731fe80060000275906c460301307c080a81532cb8120d7084183acc9338df0e6350943a8f4730920a4546b28f3bbc580524a4462460600002759]
private def c_0_2 : List Nat := [0xa80808c250e43a8284a2244a0004608c098f6802f84a000460550c0d6470e8001181b1583b944390001b05408584a38f8250001506c080a8231180904c742009522a80224bd8f4cd1260a08400d6409, 0x87625494fc8685800009020151182306f590a81f128cd0dcc42244b8f50c1328214c5018ea2a993512c0043035a644c0000908c081181b0a81f0541324489128c42e8251583ba923e4bc648b44b00013, 0x5285e0001b11b590a81f0ec5619935acc5d000091181b0301f05413084180944a2b8ba3360f34b3bbc5805243712c588f43b8f8711921d16000024460541b04c1f0ab590304a2e8ae0942137c358f8f1, 0x552f438311a00008c0907c150301b020ad2e4903123f395159921d3a561ab431000030c5ec00c00d640908c1b07c080540c5485e2273e124482923a3a54252a424c12f1d0df8545f0000c07c153750d, 0x1dc7a0000907c2a1dcb31dc0002423d641507c2a1181b4393518057124680dc56a9877000230241b0a80c1181507cad30cb9a8e5a0ecde5b4700002306f5907c0918c4230cb951c03a8cb31a06a0001f, 0xa7d0d4c23aa98e33ae5d26c0008c0904c1b030a4310078fe211349600046054230a9190d50c13293548850001f024231181bd640c0a8c32e4eb1583b1761a488f03f05f1eac0174000a823118601a870, 0xa80c1e8c42b56110896274f5258000242307c15d641b548bd1233e1805717ce744d1f26d412723f2740008c090301bd641f0573e124ad2e46015c4d18c56592664d50ea98372700007c15d640c06ca4, 0xc31b09c4c031400c2b0b30000054460d523a534f5acbc00012c1a082d4002a8b66a4b200167588a60002a024233133bbc580525525d00f098fab697d9c44e10de028000015671384e0000908c08d641b, 0x48d269ee00089853211233000019fe320000102208800015670f03c0000c05446024231263d4303511f3bbc5805251930e93311742b421b697d34648314263ea7131400640b52f35493f530f996d41b7, 0x3580059d4e35000030091181b08c2ad641507c1204d5918c4911f3bbc580524370845d8f50c0d51930d52a4c60a9913270fc29007310df194a62cb06640c503d583ecb56a82966db7c243e0f1b17112d, 0x1242111f3bbc580524371763d0d6815650ca2c6346552a4c60a99139f8e927077311742b4ccb0691350d603c263eada5f4d19c6480b912630260001f02447cecb9358cf2dab43580004b06900e14459b, 0x6c5c42f12d49a7b80022614c80800006c23033590a8133f15918da99c74f15755709c40803cb096b1875871757168453ee7b0800008c461802e29aa53518cad029330000301b1180908c2ad641507cc3, 0x7c1b0a8151180c024230481330cad11c490873bbc580524371763d43035a051954a93a2c9c9f8e92802656463182a644cfc1dca401cc437c652e4cc081062ab06640b53170938691561aa0a5b70f83c, 0x224200800007c1508c091181b0ab5903013160180844983c47ceef1601490dc5d8f5190d50c291742b4c32e68ba044d54a939f8c459007270e93f21f990205f6dab30fb9b02905dc41383c6dc2000359, 0x980007c0808c460325a3e422228608567633826000460301ba8a593ac220002306c1f0540c118090a8202f4b329d5c08000024460542a0202308418160c31260f11f3bbc580524371763d430851e896, 0x9c000142b0ac000440e5c0110000eb9ae4b95750380059d3d1600004c0806c0c8ca175844dacc260001307c4608c080988f140221bcf98c8220001b0335907c4608c08098f141cc9a8d253e61a0888a, 0x124ad30cb929007180d55d065600572a8d3224bd5485e274423c063211471a216acca3255151986f9fa15a2ce950a6d299b0a503e4402b69e52649cd7751e2c0f30d82731abc48102940770000559c27, 0x5e009bd850d8c82800004b06708dc0d910800a00002ad64231181229007181745657d33edab330666d061dce1a70a6561b76a83e05db1708dc0d910800960000908c080575907c0c06f09640cf0473e, 0x16180912875246029118548f601e5687c962804e299c7a704399c77384960000906f591182a08ca401d521817418d592f4b26a5b7418770f8ed38683280c156252280000483ec1865601aa6c52d28126, 0x201508c2a07c1303009080733790e088bd098ba25a0a858ad098000200907f5906c1508c2a1180c04c201ccde438261bc662e915089592f51f0616128c8f256158d4a83acc937c6b83ce090b3bbc463, 0x301f0547f3a8a31c464858220000803015d642a08c091181f060201ccde4391f088bd098b93e4390800004c0907c0c0e4ae2ea170e40004c08d641b024460540c0e60a584959461518ca837e420e400, 0x2e8e75848f9108659096000130244607c15d642a09a17454ba1be470e51f0e40007c130201b024460540c09a17454ba8296125644854562a0df908390000c0241306c08134ae4f20a584260001b0a808, 0xd64151181f04c0806c0c024221fcea39c962806f3e63285d61134ae910960000cd641507c4608c0844ce39661a228a00001b0a8081180c04c221fcea324ce89617258960000907c1b08c08057590a846, 0x54082b826828a309800023590a8230241b118150302051c7f3a818088392f496280b02a0eb37e420e4000301b0a84608c081fcea96615228b0000090541f04c4606cb443c6f90a171583b4f0a00002a, 0xd64230602051ca01fc392cc264d4b443c6f3e6422005683d292f0a94c9442fe28a9d07450a90033bbc549600bc0000906c460540c2a0eb37e422800006c2a02015030131fcea28c71894960000c02413, 0xe80007c1b0a80904c4602023d640c0602051ca00e4b34d47f3aa42334be82a8423c9515e1a9d9073140006c2a02759030460541308c081fcea1d03a868c441c4c8948f0e800054081181f0a81b0240c, 0xd640807c1b08c2a119594d42051c18200568d5322f1414855226cc50001511b590301f04c0808c0906c2a0602051ca00e50e2cd351fcea0e8c5200560ee1a8d5074ca25ceef123d809d949310a45064d, 0x868c93da25848021c8a90002a1180804c1b03015504a42587f3a89524a25850f13763b2a4000541bd64080244608c2a07c201fc392cc264393551c182a43a564c5a988a2f8601423590932214bc0e800, 0x94c803300003359054090a81f1180806c39438b30807f098960e8e791cba38d352a4bc4c8cc8d4802a400d641f0a81b4d5474c944adccc003590241b0a81f1180c04c080547f2cc264d4ea291414bca9, 0x9683a003590242a1181f0540806c0c04c201fcea0e4b3438262583a39e472e8a93e4cc2f0a45053034c728ec023c6250e40004c08030152922d85002374d3003590a8091180806ccd081470614434a0f, 0x51c7f3a8903109a2349eb69b803c3e518306de4aaa9c7740b618608330003044169e4c4ac2f000050bc050001306c08290e8ab62d584a90001b118564a45f000230240c0575907c2a2b4c32e5134d45f, 0x3107b1213551c57a7cb31fcea2403e34db7c330bc29902be0e51a4aaa8b63580002408d64231197418057240c46c02e138a6711d29e84041a8a6a97d06ada34c00024230335906c2a11808298975d095, 0x241f11b594d45751c6015aa62d10f3827a29a841e564240f98b4958a1745843839cc41ec4813614a7cb31fcea638cc8bcf7359b8105dd7083c1b0d392ce62bda734c000301f0a81b08c0805409d6574, 0x208af820d600023027590301b0201f02d411fd354bcad2e49035a62894f65866aab46f02c000275908c1b03015cf86015cc4134e5338d698a7a17149291413763c3580059d0535800030080541b08c2a, 0x92675636cd368cf149d20a0e4b38ee6082800009d6448b38a1362013b800d316e39000b42d22642867c28000010a0280000662cda0000907c0cd64668480dbc73b5d0bab309a81e238b0296dda90c945, 0x36c3251482820e4000067acee00180b9c655b041af69d0a51b6dcc80c94549e96390000241506c0c07f59bc73b602c6198f0a980d38c48bc85510454af69d0a5b76a43251482a5a088d9273992d6110a, 0x9d4cf5aaceb6ca136182804e4000090201f03359611741989f8480d2eaccb297d26ace81e238b1820a6db6dda95c832208af820ee0001f02009d644827dc95d065600662e8e4b309a81e2c344293b9b7, 0xa994a122f1cedc935855104540a2bd39029aaebc0c828000150301f06c2302009d644827dc930d5a5868119a123c2a638d4a44140391843b841152bda742946db76a58d0c9452090aa5a083692739a49, 0x3cc00b181a6e08d6710b64852d3eac8ad853b80008c080540907c0cd66c63800d2e4ad376642422527da96dca401c57311de71c32af1854286c64828390000301fd640806c0908cc356961a0466848f0, 0xd5f58390000242307f59030b930cad9680e4d73e310573de138b6253d86f0365d0380008c0906c0807f59030152e4c32b65a0390e4d4a4584a327ead8a9153ce3c034dd848f700174b697d26a9a89ce6, 0x1b17b710141040e0002302009033590541f034b92b4a4120e38e8dd99115aa8a66dda93b40784482380908949f15e9f30e5a0f85c5d065600c4390eeb680e26a486c6272bd0b821920c84163f4fd597b, 0xa582849d85320280000cd640827e120356625e2a3b80003008d649f036cc26a23424d6ab1c5068d600359020230240c2b490036250f848290075d065600c4b680e26a486c627344af42d09820327a58f, 0x8d4a52088568b92b613584c33c915a1c663b810cf86f15d53aeca6848f0a9942aaa2a2e8a48f119548fc9690ea047f3acb325449bc4656000d38c90105106dda90f945209b18ad1b3cc52715d20c86c, 0x1be123c15a584c3a1c5754ea650a3c465523f25a43a811fcb3126f15d0e3240411222aaeeaa298280a4276a9b871c3e51883065b0c32da8397d34677924afc2c76c1f0ac2010003590540c0241f06c08, 0x2cd0e1fd4750460126aaa7d44351453b40b38c0d8ea253751927c9584664380824546f3aebb391108ac0e3581073dc21b00b0001b057590202307c09030122b4b95294822213198ee0433e454ba290f2, 0x15c903107f51d4102eaaa7c4e299c4aec401be2d586ad352ae0397db300b0000808c905d0556deae1397d71eda1480e0002302408d641507c0c06db70f9a92e4c32b65a120a401d74600572433e4bd35, 0x8a27a298d30a40b6dd34352da9289a3460e0400008c0c0241f0575906c11cf8492b4c32e46015e5a4bd352cd0e02c370c46315aa602c00030230275907c1b020112e4c32b65a2cd354bca401f3e18174, 0x1c57241744bd359746f3e62d586ad1341035106aaa274d0280000c0241506f5908c1f0a80811974590a401d2f2413515d4718056a98f98b49543e841e5413104d850dd1ec482d0e03da9f548b31fcea, 0xdc00019fd0180008c0806c2a07c0c0273b6014929007240c43a87f504280c6032e4ad85828000081181f06c0c584958546f3e53085ead1343100023d642a1181f0201b0333b60149505471fcea180a4, 0xbc57466db741b090f83c385c4781260162b0bdaa0a1345f6da0a0000300806f590540907c2a0f8b347c38ceef119580504a451c7f3a9aa6c5342dc284ac37930280029a4b47c39a751500674d7b2aa08, 0xf83c711260be000bc00048230575907c0c06c2a020091181306039124201fcad3a9301bcb95054743c5f908e72a44d8949583f3b382643da2844ca430e5f01e2a298b2643063109d4529f85cb30cd1f, 0x5ac6c800280001208c15d641f0301b0a8080244604c280a4180e4490807f2b4ea4c06f2e54151d0f17e4239ca9136252560fcece0990f68a113290c397c078a8a62c990c1914a7cc4bc506c25aa3030c, 0x11b59048130e44917d0f380201fcad3a9301bcb9505470624239ca913625256643da2844ca430e5f01e2a3109d83e172cf3bbc574298b2c18280a5332d41c725c50be775f6dab326c0c05a148ab951c4, 0x6c2a04c080244606039124201fcad3aa252560f1be172cd0fceef15d065600c32e5470a5332db0c630b5641a60b81c444c0725c59dd7db6a6c0c05a2ada79512d5ec060bc0008c0c06c2a0201507c09, 0x1180c0a813ceef15d020504a40e4492b4c32e5471fcea0610f1bd3017ce0908e744ca9136178943397d1499161254c401cf62762a8a028b04d40bdb70b84e631c44d126b6aae5f4280035908c1507c0c, 0x2b4c32e433a988a18153178409f65f488ce100000575908c0945c388ea7d308400000908c46057590a84930c575642f13086908330002a0541f08c0c0250e378b930cad9682f0001f0575906c0808c09, 0x4cb9ab458454b35d0651305e711cc138b26a590387091f00008c0907cb930ea05d0550f9b8106cc938d1178004997403aaeb317d154000242a0541f438b34d0b744a481300007c0902023d6446030a4, 0x15c902e65a2e97419580120580383e6e1b14d112b6a9c9257d298b783a6026837015c5748540ca75af10b1b0da2887d321845cadb0380004dc27106c2c8006c5a7304a9002cc938d1274000a8150241f, 0x6141100808d4562e43b1fceb8552fab458314c32b61a03676291228e91915d21bc4dd7fc7ca70a66a590c27066dc3e2a496546a0438b31251a8acb21040e0dc0007c0cd640806c0908cc3586812b676, 0x854c530cad8680d9d857cee35158b90ed2fab458258a448a3a54519376a0438b3486f15d065125ff1f29c299b76a43e274372a9cc1040e0dc000481508c0907c0811b590301b0ab3b080ea51c390e828, 0x291410a14411e4a0a000d64080304606c2a0541f024203a9470e43a504a42e47f06028100803ac560ee154bead454e82e8370a0000541f024460200c06c2a08f590602051c39504ea0e8281007f200eb, 0x6c15d64230a81f11c492b4c32e65390c560ece70e11347e8ba1c2015d32a9c200000c0202a06cea1fe160800006c08118090ab590602051c39124282f14411e0f94c8006000d642a06c090e42051c18, 0x2fa0a3fd7c200390002a02413328d282837000230241b020460540cd642a07c13060752049322c972e44911c203c0289250f1d0df868664d6320800006c15d642a51c63108e70e11fa2c280000c02446, 0x1d0df488400001b0542a0201825c93080371d48190c39100390001b02046d641f0a8150301351c633c04243c7437d0c0d61aa2d3c1993537a17100000a81507c23024131180806c7524c8b25e49334b4, 0x6c460609722c9320475080370e4e70e1130a04011c7c488804fc20000131181b0a81f0275908c372d06f3e6418c8560ed32912a731053aa07c000091180c06ca83ae4111c0007c08118150335944d0f, 0x8b561292f1cedb71544e71075003590541f06c23020460dc2844c7e2209b11c00d641506c230204607c130dc2844c802548a24aa61bcf94c22d0e40008c15d642a14c57564860dc0008c2a07c15d6408, 0x601da78455070291f0411518c6a9b80427a5188329adaa5e0e6c2c29d12d0658d780d92c46c11172612db1100007c4604c6f3e4bc4c22dceef15d2cc8bc9a1f00007c460201b0242304cc41bcf92f130, 0x6e0109e94629ada6c17d49e77a5c197401c152c22c8100000c02415d64230a80806c1f118132f1303e46f8b561ab73b3508f0e11fa8152a047f2923b2b65a2cc4d97cc417cb40dc400a0e738ef15d065, 0x68049d40400004074040000908c130201bd641507c460302a060202f0474c11338e123d4f63a4dd0a0a4928443e46f8b561ab73b3508f0e11fa8152a047f1363b2b65f3125a17c390dc40bc5740a58c, 0x301b2f1303e46f8b561ab44d23cad97ea054a5a2cc7f1d429292f1cecd3010040000808c090301507c465d06543cad242252e4c396849418e1784046dc296726c268040000808c46180900b84e6a9d2, 0x105b0710b21d927b081c71419012775f6da9b03069c1a3881d6357968d16550f85de61010000733bbc465600b131d8f4e41d0033bbc580bc9746b19d06899bd41a0000113c1a0002a0242304c0807c46, 0x1f0040002a02423023590541f1180c06c13080bc11d3044ce3848e93e46f8b561ab44d23c38374a48ecad97cf5a8152968b347e811ff3b0a24a350750a4183d8443105f2d0390def1602f25d0650402e, 0x2b4f91bc3738f3bbc5742a5a79e8d12ae6c040000240c0575907c4604c2306c2a0206f3e4202f13011e2d23d610e11f44ce3848e9a8152a047f374a48ecad3d65a2cead1365f0a33b0624a350750a404, 0xa47f1bcf98b48f2b65a2cd61ab44d97cb46c0dcb09100724b714cf0667734caa0740006c2a020131ff3bbc57451883b6a0e3441a0002ad641547ce7ceef15d01051ada920d104000d641507c460240c, 0x7c460301b060202f0474c11338e123a4f91be2d586ad1348f0e0dd2923b2b65f3d6a054a5a2cd1fa047f1d4291f004310f617c390dc28bc73b0401a6e0412c81d0b8100000c1181308c0907c1b0a808, 0xe11f44ce3848e9a8152a047f374a48ecad3d65a2cead1365f310f617cb40e4370a33bbc574060750a70c1f010b06aa299332d9b02d590070c0716775f6da0c0522a4b2074100002a0242304c08d6415, 0x8b6125848f3d4e93763ba82ad2b5521365f96a81310b31fc040403e3503cb06aa711e0298a90141c0a5346a4f3010001f1b81041c0000903015d641f1181308c1b0a8080106f3e4202f13011e2d23d61, 0x8c202f1130a0370e404488eb324ce3daa61805054e700100007c4608c202f06f3e5300106014153ae40400359118150302307c090202a06c13080bc17d303e46f0dc2847d130e0e738ca4bc73b06047, 0x6c0c0542a1181f228be1805054c10072421086351c03afc892f4e98f4de4381d8546f3e530ae41000046030c933a700740006c46159210700008c46055531406043035466930400007c15d641b03046, 0xe40007c1b03015290371903854270134e5594e80dc0003015d641b290e93763a9f8420e00007c0903015d641b292b9454ba0a0e93763c8e8630dc0095d500a0001181f1bcf94c2b907000d640802423, 0x2b8e5034e880c70225598ca5d1981d0000808c13024150a81b03117a4eba394892f67085e322b4de3a8250940007c150304606f590a8230dd2f4341c0406449438a4c1d396703c5079fa5d50542566a2, 0x25431854e91bcf94c214acc4d0880007c0c026032e4ad8581d0001f118150302a020230401c0dd0d4bc39074f53d838964a31c4898581c0001b02415030080a82304f5907c1c2901d094a31c4229c04d, 0x6c2a04d2f4c0a401cc4964222254107431074001180c0541bd642a07c1c290f53d8e93763a10947a80224bc250002306c1f0540c1182a0202222473570220000908c081181f06c0c29007240c407561, 0x23d64570b8a66a9b8b067a3bc310000806c151180908c133104a1263d4323f58574089b7139c47801710eccad17d088000244606f5904c63125743503c94dc405ecc3449a81c22000091181f02023, 0xf00008c080a8132273bbc5745608d8d039000230202a06f5904c63225740f8d46e2c15608d8d037000080a8151180908c1bd64133104a1263d4323f18c898c8575d0220c5b70f8d46e2c15608d8d022, 0x6e2f163a53cecfc0c4376c089084a401d74195808d0fb0f02d709c42cac2185c516840840d5c1a00441923f8f42c46e11000ceef1195805ad7b9b98f42c400000908c132f0a401cc4ceef15d2cc81cd1, 0x17860ee8164006b19d23050000011644f000d02644711c0004b0666847001630f5bd0f4000043d0f40002046d641508c090301b0a81304818080ea29cc43784a2f07a15c498f50c8fc6301010b0439, 0x185c51005a0f6f53409911e0d818cf13c5019c3d0001b0240c0542abc429638fb03cde29cea8f73b602f2196c6648fe42cf41406e2ec69ad459b81693f45b1c1ed14000bbd71bcaee600700000116c5b, 0x201f1181508c0906c0cd642a04c20ceef12f004040fc3a8a7310de12821174498f50c8fc630a431060571ea5d198376c0898c96129007602f25d253b058e0e5b81109a27adab300f3ec2d709c42cac2, 0x542a082f13ecde29cea8f4bc2933b1958035600441923f8f42c46e13c00ceef119580354db635a34904700013080bc2933bbc57411c4081c4000020bc4189521020c4700013ceef15d2da8d09a11000, 0x5626d11c0008c08118090540c0a81bd6413049b03a8de29c4a1263d4323f18c89084fc080bc010102933bbc46560018709c42cac2185c51145a6a9b86308310047c1a0013d105e5922c4400001b0240c, 0x1ea5d174ad1248919a3d8c90c0d5618fe7e13463088290c4370f44410047878fb9b44f0e5b80b6d10b0016f638230010000105801000010b02c0014f58dbd13c00033590a8fcceef15d09a20e6c6e0fb, 0x580004d260a59c2f0a4ceef15d158149b8b32070f97dc31b09c4c02bd90058000242a08c1f118150200cd641b04c202f004094284bd30434a40700715cc40433bbc580bc9740601d29cde3a8fc0844a, 0x139d2074000201f08c15d642a0241b0304604ceb2a0a051cdf2f63d108bc070c418e511988929007324ce8849528c570433bbc5740a45809d9caedc471ca649816b6a318397d346949c649474af404b5, 0xac6bc404210000908c08d6415048a66dc3e6a41147d18cf89527ca354889124c3120a401d74240c465acc5f49aa522381ce62bcd16c70680249560364775372630d50620480008c080a813226676a443, 0x1da00088000575906c1f0200903023299b70f81154b3e2f49c1a0892e4ad85895586b31be153d94a124eb37ce019857182a66a4a330cc44563f4627e3391f27c48290075d0900ac1205db85608d66227, 0x561b86c51e4b58d318065016a4c502b22189a177b38a1362056286d0180008f5906c0907c08030150473e270682e4ad85895586b31be1537cce311158fd1f27c49120a401d74242da9489a34627924af, 0x84066491004400d640c0201b08c090541f2e4112f49c1a0892b616586b3454a43123f460217746629857cf8601bdb7256153aea63d80727c4937ce073436af0610f952529a93391f1958024012a4822, 0x6722305dc42c84eaf1b71843e714456c51e76a9c1dc06371100440008f5915f3bbc465600bc4190b9b421019924401d0026766c9804800d64230202a04c8915f3bbc574195802f2da89d7d0750642e6d, 0x76a9c1dc0637110018000201f08f590241b1180c0542a04c013aca8010a051cdf080bc094284bc42a8cbd8f4de070c418e51acc66224a401cc933a21254e04c10d15c10ceef15d065060160440f0481d, 0xa8eb3224bd4563d0449a27adab300609dc471c5200400d640908c0c0542a5d2ccb68de310bd9445766c060842da728f478060035902423030150a8135d2da378c42f6512900715c657104e6dc3ea3d1e, 0xd640c01a5d854fc044001180c06f590a80908ceb2806351ea2944bd018001180c06f590202a0242307c1504c202f0a40101c01cc40433bbc574060250a10d4bc012a0eb324ce37ca08844218d4728e7e, 0x201b290e93747b01c0008c09057591181f010202f0a4070c415c07004b9191253e43802801000080a82306c15044731fc0a12c0a0001b020460242a07c132920325561040112cd2f09a14078110002a, 0x4c1b030202f001220a480d6128c070186f4c2141353c0180004c460202306c2ad640c080bc0048801ca480c9558552010100180a15c032821a035073f27601800d642a07d254d406a8cb00180003015, 0x3a83a545190bc105d09ab681102d343329c1e28f0f8306dde01381100023d64570a458332bb04400024460a81b030491a8070bc1090833216a61e83a3a80a0004607c1543c5f9080700023054081181f, 0xed421246a01c80174882923a3750d568b9ab515a1c11670ea0e9510bc65601b76a43e4190ba3db849c41a68b2648988ad10048000301b1182a0241507c23d64572e46a2923a436ad454a0124072c0b3, 0x1a8a40100a50a3a3750d568560ecb9ab515a1ef1124072005d3a80b0ea12034a02c0b3545191fc2f04174b30120b84e039c40380007c15030080241b1182a08c20ceef15d2cc060bc010015480602856, 0x1697b8dc0e0000806c2a030090541f04cb9080bc290048e90dab515374ea0ea121fcadbc73b061c4781261545e0c0529964aab0824262b04800d640907c1b1182a0540c0202304c20cecbc0048854806, 0x241b1182a08c180833bbc4bc0100154806028560ed421246a01c80174882923a3750d568b9ab515a1c11670a02c0b33a83a1fc2f1958003c0e5f412139b76a69a0f90642d2769cd12bcb50c9e97158f, 0x3ada8397d3464a03c1271126156650f8826e22b10509ab00e0004606c2a0207f20020ceef1195800604e6dda95148242caf2d4327a58f1b17b8af58d3f55d5c12002f1631880b9a903c0007c1503008, 0x2090642caf6c62b2d441424320518f5ec050001f0540c0200906c460a82304c180833bbc4bc0100154806028560ed421246a01c80174882923a3750d568b9ab515a1c113a83a848a02c0b31fcad5d19c, 0x2005d3a80b060110ea12034a02c0b31fc2f2b574039341311283a2792805138126a506014000a80808c1b1181507c13bc73b5d2da5f4bc5083b15aad454888487f200a419580061c478126154059943e, 0x179b84190b2c9923691046d548adb221c050000907c2a04cb3ceef15d1342de0e03800d640907c1b1182a0540c0202304c20cecbc00488548061a8a40100a50a3a3750d568560ecb9ab515a1ef112407, 0x2c00d641f0540c0200906c460a82306020ceef12f004005520180a1583b508491a8072005d220a48e8dd4355a2e6ad4568704457280b02ccea0e9191fc101958002c05a72492983c6dda90f8a90399c, 0x81d7da6a771d8af42600014000240c04c296702f2b57414841b6a0e0397dc31b09dcc02bd90038000300806c0908d74b697d0f9b130d61a04ad9d89019545a6a773b4f3399d39d454038000f01a105b8, 0xd642304c202f00154888010102933bbc574060062e4ad1246a0bca001c0a200560ed421763a3a87f2c0dd435195443a2cd5aab6124540da1c57044050a45809d9caeeaa711e0299260640b9240eb322c, 0x885304bd07326a2974894963200c0002023027590304606c130a81f080bc010102900122152014ae2e8c43340301c068e8e950542852a24bc010000c07c1504cdd43614018000201b1182a0241f0540c, 0x23c5300e031c87e8e84218e4d00400d641b040a400c0501a3a8ec4200c000300907c08054ba2b87201806000090301f054132e8ae1c464874050000906c460302a02023d641f04cba2b87e3a54150a14, 0x45401003590240c07c08054012e0ac008dd434728480200009d641506c130202a290cb120d70087b8289100800027590a80804c0132c4835c1825c93828040001bd64080541308c09080bc29004004c3, 0x207902c00d640c03406028000ab59030130080441cfc89406000010235927c0400001023590a89400800d64090301b04c080a81f054012b0d7120b832c042f0a40087e3a54180e12128a34352f09246]
private def c_0_3 : List Nat := [0x540806c0d02ca482a0332c721fa3a038000240b0200c1181b034010ab5907c1301002290482e4ad12410544078e87e3a54284ea64bc668c8070000102023d648e004000040806f592100d00001d6415, 0x3b21901400024040542a00c2347108014c414555a64050000c06c030040d97aa73b001003590a81f04c04009254d63201c0000cbc00c0001c0300c000100102c09d640e35c0300c00008130102ad6409, 0xc1b55451171442943fb00060002ad64090101301402120cb82805000090a80307c13010022e8054c92a8c80500359024230340b07c460540800c1b030ae018ba01cd7280d23340122c059264343c74, 0x40201c010000107f59198020000a01402004010002a00c1f04c04009321ad2a8c8020000308c090340b014bf0180890c0500023054030a9551445c42034472990200008c2a]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 946323 1510176 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1200 103 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1510176 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1562544) = true := by decide
private def ptags_1 : List Nat := [0x5e6710005e471000564710005e2710, 0x524810005e2810005ec710005aa710, 0x5e681000526810005e481000564810, 0x524910005e2910005ec810005aa810, 0x56691000526910005e491000564910, 0x569210005ec910005aa910005e6910, 0x5ab310005e931000569310005e9210, 0x524618005e2618005a2618005ed310, 0x5a661800526618005e461800564618, 0x5a2818005ec618005e8618005e6618, 0x5e48180056481800524818005e2818, 0x5e6818005a68180056681800526818, 0x5e2918005a2918005ec818005aa818, 0x5e8918005e6918005a6918005e4918, 0x5e921800569218005ed118005ec918, 0x5ed318005ab318005e931800569318, 0x56452000524520005e2520005a2520, 0x568520005e652000526520005e4520, 0x564720005e2720005a2720005aa520, 0x5a2920005aa720005e8720005e4720, 0x568920005e6920005e4920005e2920, 0x569220005ed120005ec920005e8920, 0x5ab320005e932000569320005e9220, 0x56662800524628005e2628005a2628, 0x5e4828005e2828005a2828005e6628, 0x5aa828005e8828005e682800566828, 0x569328005e922800569228005ed128, 0x5e4730005e2730005a2730005e9328, 0x569230005ed130005e8730005e6730, 0x5ab330005e933000569330005e9230, 0x5e9338005e9238005ed138005ed330, 0x569240005ed140005ed338005ab338, 0x5ed148005ed340005e9340005e9240, 0x910620108906201005ed348005e9248, 0xb9062010b1062010a10620109906201, 0xa146201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0xb9882010b1882010998820108988201, 0x944a2010bd482010b5082010b488201, 0xb50a2010b48a2010ac4a2010a44a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd4c2010b50c2010b48c2010ac4c201, 0xb5083010b48830109c8830109ca2201, 0xb1ca301099ca301091ca3010bd48301, 0x944e3010bd4a3010b48a3010b9ca301, 0xbd4e3010b50e3010b48e3010a44e301, 0xa20c40109a0c4010920c40109ca2301, 0xb48c40109c8c4010ba0c4010b20c401, 0xb5104010b4904010a4504010b50c401, 0x924e50108a4e50109ca24010bd50401, 0x9c8e5010ba4e5010b24e50109a4e501, 0xb5125010a4525010b50e5010b48e501, 0x925060108a5060109ca25010bd52501, 0xba506010b2506010a25060109a50601, 0x9c52601094526010bd506010b510601, 0x9ca26010b5126010b4926010a452601, 0xb2507010aa5070109a5070108a50701, 0xb4907010a45070109c507010ba50701, 0x9ca27010b4927010bd507010b510701, 0xbd528010b5128010b4928010a452801, 0xc0000000409ca290109ca2801, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x8b4000008a40000089c00000894, 0x90c000008ec000008dc000008c4, 0x9b4000009a40000099400000914, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xdec00000de400000dd400000cdc, 0xe1c00000e0c00000e0400000df4, 0xe4c00000e3c00000e2c00000e24, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_1_0 : List Nat := [0x83d4e1554864369c00902669d4f90a7118f87c8ea46fa8ac5aa353aa5564b2693ca2c4a60e58ec400462704563002b5108e4b8713ea2220700120ab4a4eaa870842c4007bc4d0f61, 0x6d160a8af739049eb427800b45c58540012090a7118d79248ea0bd128f9c0a772254267570b8001204e232c63c5337dc8953b841c350004814ca600481334ea7d891b0482d420d52, 0x90265f4087c3e4100070481329c4613ec63c533912a773c8613e542c3018a0828361c610040017cc404141b4e20815001204ca7118935e8947c4053b912a750c2593f505f82c5cc0, 0x44551b16910e8534da58d1d27a082ec4c3c1f2a038ba0c1c144a972180e2b3040024099044562c8c90a364429a75369634749e8749c3d9f0e4ba5458d4ce40c09544a9599802000, 0x712110cf604000101081a3038954e234bc87824160d07841bd9e935e8604a401ba593ea56c8c05cee132bc824a5a094004c222c84c001e0f97a1c00231381f08001388c90485334e, 0x7fce9cb359ccdc4a005ab3c78101a8652a8a480e868987b0746e894791836000c86d5a190040e274a0784000511a03d180f002313808081ce068746c120a5e8341e106f67896c635, 0x620c0aad760084c001702804f568998fad01b8015aa30e8b800cf7498c4c00043dc4b4a0383c4a00955000e07000040ee903800101912a84d66d6b09400f77c3e5f4fb2f3f58463, 0x5a339a49456858f67c1b3999a2f3305dd8f404814006b368b806d1681f80a000406c4b0346864d2951e0ed789613015486b1704804cc010002e056701400690c899d237321adeaa4, 0x1780206193d9f1e07a5a339a26a520742c94568d9cccd17995d8f4050bc00060eb495a6a01b446e00351b05c0368b40fc26000ec78b10d800040812c0d1a1934a54769602a900c1d, 0xd8ed6e9617904129e4d960b45d4eaa040be61828eec2048000c1d5680c2e0d0b039e809343b0120007029d80e0005dd0ef0703422f4068002e127785c01030c89948061bb385e17, 0x450082cc9158c5d87a3f3c022000c960b489023c0dea83a9dd861600024101906bddf0f90280962b7088994811001253c9b241cd42fa08800783a4c0340005010220687468652a3c, 0xb078ba915a0182e006db04a01600020320901308221d5680e68165429cee11003dcdf1695cd62b2c9b4b6672e97cc265310b001840204044e003532a8e6110030822080c8ed303f, 0x7065eef87c814527f7406c661e8cb0456fb20bf54900134056f021da28862e6880c0a008ac622e2b0001568984586c76495b86c001d5680c1c0e003de2d2b9ac56593696cba5e7f, 0x7c80810190881642fa5448a2aa13fc58f40d01829d80500299405f0680022080c825ee020bd1cf546070141b41a406e87490f5102caba2a0d42f5052a9405f028001002088242e7a, 0x2c5a6b159bbea72179d308e616310a19c9103014000801064f4e802b080e6f0280150753bb900e00011fd06f5052b4081573014010389d280e0f01000100202ca8020100025eef8, 0x6782012dc089e9eef87c808320190be95122509fc1ae8018cd7415003ddf0f9014582f157d04400f7010640e733785a2d358acde733a310a168910302400f77c3e44a080121068b5, 0x472b43a971407982ab55104bea4028004af704008020567825b811a39e81c15a3058fe83a0bd6860aa22395a04730528a040000832a135289aa140a001ee1674078a08b0b0004a05, 0xabd32b003508ae331b90aa2392306c7a4b1f9317e4f299400c00040400aaf587bd2e994da7d46a7557c3e44afa02d5824cf3d1bc06c23f829d803003ddf0f97d0200404abd603201, 0x8341c090800af432951f178deb50700008080100d0e8d824160d0784426160149c4a1b0e88014000101af410020ca547c3d58aa00e236129c3a0c5f970b49e0200010020cbdc094b, 0x1000100101064068746c120a935ea560d07024200a0e6102818f5118b506dd3717448b4008000a0101af410020ca547c3d58a4c14f5060b5069a2e169900c00020040343a360905, 0x200002c80215c528702000021014a1e090528c1a1b0785c240a0000841068201b20085714a1c060000b218c57020000282418c0b25b01ab8580300004b25563bccac03005840257, 0x6580c0001b0840a34b01d32110482c1e0c0300006c21028d5daee5ac12d1a0302800036101908060000ad59e0302bd502042c96caaca78944060000840087f195218c5728ac2921c, 0x3f94420039083085245ac8c380e162057a04201655e030000404c72c94960f21c83801610080806053f944208d658a456b58dc723c08229918e0c002823e0800006c25108464062b, 0x63935e0ec3f014016100808972a8b454848164138b2b976871240a032740a00b0804967f41ba9ea7c40bac080000d842051a58167e0325cd698cb9c4e6773c9ecf80600b08040405, 0x50208ce475fa84c2780c861580c005840202018119e428a4562c2b46d069142a4c6a391d04114c8f563a0c0a0000d84972a8b4d62a42020166c119ba4a72299d0100161010049605, 0xac3f2394f7f47aa3000454e026b22d5604d344216ac04005840401018119e428a014fec10631cc8d6501b4cc47052857e18309e15803005840401029fd82030233c85142c91590d6, 0x8cd36b14fa8d4eaa052c94961561c34c1ae1028000801b080a29158b23496cf28d5eb02b8cbe1f2fc7f40202b51d2be04050000ec201214522a8d8b3e0962b7cba4a34babc66374d, 0x280c0361023041503824160d0739c21b84b372d5d03906002c2057c079f2fa050000205b0840a34b9ad31cb389e4ee7208004500a05000080361024551b16258ad9eb5288ea9757, 0x37146994b070000405b080406046082a070482c1a0e0c0742a181128b700e270ca48180072c34220002812c2018192c1ab52887080955ea506a1a6fa59522107000844b678340002, 0x5a944a41c203d92a940994c340b70aa57e760580004c1030380c0001012c2012cac116c80e2d5244b2681970ec150180005b08041d2aa503c1a0e00014076100be1f2fa2e9cd68dc, 0x3c865c8921102800020280c036102304b2c80302a070482c1a0e0b39c21b84b372d5d039030000b610080c080a81c120b068382e150c08945b80713865240b00014096100c0c960d, 0x30000405018100361608301d03824160d0705370a2d7868196a4b854300c00b0808020305370a206062bd820e638706ab07b37caa8679b8500746f018000202304180e818195e07, 0x102096b5288421a6285c260f06053e074f9073edfb008082d5eb62c94960c57b0e10cd47117c16000080a043c2cac01600824141400015840ac10603a070482c1a0e062ec21686e, 0x9b07c1292040000204b08142051ab82096b505d62b21c055692b06ad8660f5c84d76175e87d7e220c1abdac086568692c0e71174dcce040004421560380093890300004035840a01, 0x20240a0b0506430924b038140004010120556a9814190d2492c0e058000a0804a555020050000b617c3e40a0004015f4050002240090000c03610281010e96e03655358441e0c0a, 0x5b9a05e030002c0a0804835c80c548612aa811830000a02af41a00050141293058001208018100c050582818a90c2540e1c1db796a925b9a05e0a000200401721e0ecc4629641800, 0x301004b2010001014025780800040100d60030000c1a3d01800060d1f8100003028252c030002c12080683006040301430955401c383d3a3796a92]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 1562544 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 157 42 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1562544 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1166112) = true := by decide
private def ptags_2 : List Nat := [0x1402d48b1802d38b1802738b1c02d28b, 0x566710005e4710005a4710005e2710, 0x5e4810005a4810005aa71000568710, 0x5aa810005688100056681000526810, 0x526910005e4910005a4910005e2910, 0x5ed210005aa9100056891000566910, 0x526618005e4618005e261800569310, 0x5e2818005aa6180056861800566618, 0x5688180056681800526818005e4818, 0x56691800526918005e4918005e2918, 0x5e252000569318005ed21800568918, 0x5685200056652000526520005e4520, 0x56672000526720005e4720005e2720, 0x526920005e4920005e292000568720, 0x5e2628005693200056892000566920, 0x5686280056662800526628005e4628, 0x526828005e4828005e2828005aa628, 0x569328005ed2280056882800566828, 0x5687300056673000526730005e2730, 0x5ed23800569330005ed230005ec730, 0x569348005ed2480056934000569338, 0x89462010b9062010910620108906201, 0xb9462010a9462010a14620109946201, 0xbd062010bcc62010b4462010ac46201, 0xb9882010a9882010a18820109988201, 0xa44a20109c4a2010bd082010bcc8201, 0xbd0a2010bcca2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c2010bd4a201, 0xbd4c2010bd0c2010bccc20109c8c201, 0xb4e22010aca22010a4a220109ca2201, 0xac883010a48830109c883010b522201, 0xa9ca301099ca3010bd083010bcc8301, 0xbd0a3010bcca3010ac8a3010b9ca301, 0xac8e3010a48e30109c8e3010b44e301, 0x9ca23010bd4e3010bd0e3010b50e301, 0xb5223010b4e23010aca23010a4a2301, 0xbccc4010ba0c4010b20c4010920c401, 0xa49040109c904010bd4c4010bd0c401, 0x8a4e5010bd504010bd104010bcd0401, 0xbcce5010ba4e5010b24e5010aa4e501, 0xbcd25010b4525010ac525010bd0e501, 0xa4a250109ca25010bd525010bd12501, 0x92506010b5225010b4e25010aca2501, 0xbcd06010ba506010b2506010aa50601, 0x9c926010b4526010ac526010bd10601, 0xbd126010bcd26010ac926010a492601, 0xaca26010a4a260109ca26010bd52601, 0x9a50701092507010b5226010b4e2601, 0xba507010b2507010aa507010a250701, 0xb5107010bcd07010b4d070109c90701, 0xa49270109c927010bd507010bd10701, 0xaca27010a4a270109ca27010ac92701, 0xb5128010bcd28010b4d28010ac92801, 0xa4a280109ca28010bd528010bd12801, 0xaca29010a4a290109ca29010aca2801, 0xc000000040b5229010b4e2901, 0x5c000000440000003400000024, 0xa400000094000000840000006c, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x89c00000894000007740000059c, 0x9cc000009b4000009a400000994, 0xabc00000ab4000009f4000009e4, 0xdd400000cdc00000cd400000bb4, 0xefc00000ef400000dec00000de4]
private def c_2_0 : List Nat := [0x670019ccf68144a2006fbccea186e095185e15434008c46a38568c001d4ee193a801beda29b75bcdb6e001e6143c1d430db00369b6dc2a36800793b061e60008c21be006fbccaa55, 0x322a400556fbcdb8363a84c30780cc359c81542a5260c2135db00d40801503c379c09cbb5d13d5200539a88ea80029d50a92429c00f33a860f019039457e0c49924de70272ed744f, 0x1b8b400551b8d9b437001546431288c80055168b14e2d00155eaf87bb4000dd6f15164b37128946415180102783caa4b8ce12b68a6dd6f0519e004617854ce00154f2780caa1522c, 0x581c82879010d13a40361a05802001e8f83b2b375bc54842320f06431fc0c2f4f30d00a24111c044c50a6006020015476932a2c4c4142c8bd00a22d824682c63a848832000b4649f, 0x5d80c00556d14dbade2a421190481a4c5a312b1f0f4131d8095a74018d18e86290393078058198602001513a8817964287908019860300155bade842320903498c45a7c3d0c8a84f, 0x29b79ba27011e8061e1c31cfeb1310fc1a7219000aa8c12b68a6dd13c220f061000d262d18958f4131c0c96262120515ac23912c06000f2b4e824649296072070c8001a592cc3c4e, 0x498b4f6381b850105a39b1d4044263246e00498b4f461358749e4b3e2c58e35222846e006d099262d2b04ca6de6e8c8f6381b850c26b1f8c8005a399006e002ab684c93169582631, 0x399b09046501ad9204072c004000a03ce46b64ac48a4a6380c00556d14dbcdd8442c4c8c7038618a3103e526d0168c458561904d3a6d1b89c047a0187870c73fac4c44404a840400, 0x2b845e6163b86006293f2287449319c03e4d4480c00554022c925d37b81c2e2381a8820300155025c67b6a130b29899bade46151c10a8638440a30d24c0431569d020c3570293a03, 0x328380600108997e11002211a29020004a03088844cbf01800aa511b24c062502044060043a385211001546c932a0944c2a0dbb51e905a160521c402ec923c64b29424602000aa36, 0x1c860169b6a03ca466638cc0600133684aed151791e90159742ebf0185814766182c06002a9444aed2a0d80604130a822bf65a40bc931486cbab40b05c947679aecc40b248cda4ca, 0x27901749d2482098c76088808002a89854da1b09526904786c06b6668104ecb5a12c06005ab309804001544cda12bb4548f480acba364986cbcbf2885c06b56607168ba0a924c271, 0x1da6c1ec8048cd3ac622844005c460a9208f15974c81b56084ec663602c0cc34285c0865358b808005b0104eb4279b892116026410334eb099246020001c226126d9235088016cb5, 0x6824c580b00154b08c1600cc83c0201800bc5dae89e040015cc81b01800aacf4097004361299118261506d208f560ac425d01810ea1905818ca6b6185c229a1103d8cc24d8d00400, 0x880004fd05a7c0a4932014000282bd078425782c005540809db081b094ae0200155020203381c20b2b8d858da4e340a6f9518080055408080ce07089609076d40e0c5351881f21a, 0x5296c521b000092cb95ba507214000092cb95c254741300008c8f33a860f01908add28db5c29480a62d8a03c833f0b8220001191e6750c1e0324f5c255b6a41fa98b6290ea10fa2e, 0x80a9f09868925c28bcc0e750980004af323ccea18061e022206bb601a1300008c8f33a860f01908ae52c130a06c22000106cfa1c3f210603e2da90501b00008723b521f87c2f, 0x50259009000089014399d87cb739055a29d090293c120000890750c9c87cb80b3453a120527828006bb61b252098000a1306990ae1a0280004f33a860f0a81e2bc840c6bb601a0d, 0x80c080e5c0d0815e05003cc0e7503800aa02028b4580b06a9deaa823bd954ab18921886921a447a131004820094b8b9300f301cc483e459c8140863020004408038be72118f91673, 0x2aaa19ce270384160002810080002821f60a00015f40800015da08030340a00011540aed2c3b9def078bc93e312499022f3671d4300800008aa050427c62517b3f5fd037abfe0900, 0x7e29deae1238f5ece3552ad5e317212086e534b9824e704ba12ee9173a9307b75891d88b3e31468060001004052a828100b06819c0fc70881c4af538f41600043cc3075068001005, 0x4028080701338e0fc270815e0b0001408092a8200c5c0681ce051270c4220700018049f048000a08020080cf3069d55070272bc840c09818000a011540a080202caea9030b458e0, 0x69abc9cbd5f13cde10572482ea6590348cd54d004020004820160a038100a0203030aafc102bc9cbd5f13cde105705d649270385c4f57b0c532d3529b0020f4d034000b068300005, 0x7abd8629b6b0055e4e5eaf89e6f1d8e53466521102ca506800140702820aa0901381c2e27abd862fc1034d32016b26c72010001010090501c160602808aafc10381c2e27abd86299, 0x5eaf89e6f008341c1033ab88a17530040055048280e04028301002033f040af272f57c4f37b81c2e27abd862d6069943215342907c0d000100a082a8241407060080cfc10381c2e2, 0x101024a0010000ca2020000c0202428040002038a8040001954123101800040c0200c060000a300400051540e0402820160203381f8e1103895e4e]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1166112 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 112 48 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1166112 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_2 G hModel
