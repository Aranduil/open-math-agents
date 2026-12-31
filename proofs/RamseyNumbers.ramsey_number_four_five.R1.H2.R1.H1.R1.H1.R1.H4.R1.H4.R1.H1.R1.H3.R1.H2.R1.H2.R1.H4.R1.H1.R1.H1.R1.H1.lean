import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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



private def autsM_s : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,2,1,4,3,6,5,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,7,4,6],[2,0,4,1,6,3,7,5],[2,4,0,6,1,7,3,5],[3,1,5,0,7,2,6,4],[3,5,1,7,0,6,2,4],[4,2,6,0,7,1,5,3],[4,6,2,7,0,5,1,3],[5,3,7,1,6,0,4,2],[5,7,3,6,1,4,0,2],[6,4,7,2,5,0,3,1],[6,7,4,5,2,3,0,1],[7,5,6,3,4,1,2,0],[7,6,5,4,3,2,1,0]]
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 432800) = true := by decide
private def sub_pt_0 : List Nat := [0x630630004b0630002b0630001b063, 0x39063000650630004d0630002d063, 0x780630006c0630003c06300069063, 0x1c01718b1c00f18b1001718b1407208b, 0x1400f28b0c03528b1c03518b1c02b18b, 0x1403948b1403548b1c03928b1403928b, 0x59471000554710005147101407148b, 0x5967100055671000516710004d6710, 0x55871000518710004d8710005d6710, 0x4dc7100051a710004da71000598710, 0x55e710005dc7100059c7100055c710, 0x5e271000560710004e07100059e710, 0x5a671000526710005a471000564710, 0x4d6810005e871000568710005e6710, 0x5d6810005968100055681000516810, 0x5988100055881000518810004d8810, 0x55c8100059a8100055a8100051a810, 0x5608100059e8100055e8100059c810, 0x5a481000564810005e2810005a0810, 0x568810005e6810005a681000526810, 0x4d69100039691000514910005e8810, 0x3d8910005d69100055691000516910, 0x4da9100055891000518910004d8910, 0x4de910004dc9100049c9100051a910, 0x564910005e2910004a09100051e910, 0x5e6910005a691000526910005a4910, 0x55aa100051aa10005e891000568910, 0x564a100059ea100051ea100059aa10, 0x51cb10004dcb1000568a1000526a10, 0x520b10004e0b100059cb100055cb10, 0x5a4b1000564b10005a0b1000560b10, 0x51ec1000568b10005a6b1000526b10, 0x564c10005a0c100059ec100055ec10, 0x568c10005a6c1000526c10005a4c10, 0x564d1000560d100059cd100055cd10, 0x568d10005a6d1000526d10005a4d10, 0x5a4e1000564e100059ee100055ee10, 0x5a4f1000568e10005a6e1000526e10, 0x5a501000565010005a6f1000526f10, 0x454618005e9310005a701000527010, 0x496618004566180051461800494618, 0x4586180059661800556618004d6618, 0x45a618005586180051861800498618, 0x45c6180059a618004da6180049a618, 0x49e6180045e6180051c6180049c618, 0x564618005e2618004a061800460618, 0x5e6618005a661800526618005a4618, 0x55481800454818005e861800568618, 0x558818004588180059681800456818, 0x55c8180051c8180045c8180045a818, 0x4608180059e8180055e8180045e818, 0x5a481800564818005e281800560818, 0x45491800568818005e6818005a6818, 0x496918004569180051491800494918, 0x4589180059691800516918004d6918, 0x55891800518918004d891800498918, 0x51a918004da9180049a9180045a918, 0x4de9180045e9180049c9180045c918, 0x564918005e2918004609180051e918, 0x5e6918005a691800526918005a4918, 0x49aa180045aa18005e891800568918, 0x45ea180059aa180051aa18004daa18, 0x5a4a1800564a180051ea180049ea18, 0x49cb180045cb1800568a18005a6a18, 0x460b180059cb180055cb180051cb18, 0x564b18005a0b1800560b18004a0b18, 0x568b18005a6b1800526b18005a4b18, 0x460c180059ec180049ec180045ec18, 0x560c1800520c18004e0c18004a0c18, 0x526c18005a4c1800564c18005a0c18, 0x4dcd180049cd180045cd1800568c18, 0x564d18004e0d18004a0d1800460d18, 0x49ee180045ee18005a6d18005a4d18, 0x564f1800568e18005a4e1800564e18, 0x5a501800565018005a6f18005a4f18, 0x51452000454520005e9318005a7018, 0x556520004565200059452000554520, 0x558520004d85200045852000596520, 0x4da5200045a520005d852000598520, 0x45c520005da5200059a5200055a520, 0x45e520005dc5200055c5200051c520, 0x4605200059e5200055e520004de520, 0x5e2520005e0520005a0520004e0520, 0x5a652000526520005a452000564520, 0x454720005e852000568520005e6520, 0x596720005567200051672000456720, 0x45c7200049a7200045a72000458720, 0x5e2720004607200045e7200049c720, 0x5a672000526720005a472000564720, 0x454920005e872000568720005e6720, 0x496920004569200055492000494920, 0x4589200059692000516920004d6920, 0x49a9200045a9200059892000558920, 0x45c9200059a9200055a9200051a920, 0x59e9200045e9200055c9200049c920, 0x564920005e2920004e092000460920, 0x5e6920005a692000526920005a4920, 0x49aa200045aa20005e892000568920, 0x49ea200045ea20005daa20004daa20, 0x5a6a2000564a20005e2a200051ea20, 0x49cb200045cb20005e8a2000568a20, 0x4a0b2000460b200059cb200055cb20, 0x564b20005e2b20005a0b2000560b20, 0x5e6b20005a6b2000526b20005a4b20, 0x59ec200055ec200045ec2000568b20, 0x560c20004e0c20004a0c2000460c20, 0x5a6c20005a4c2000564c20005e2c20, 0x45cd20005e8c2000568c20005e6c20, 0x460d20005dcd20004dcd200049cd20, 0x564d20005e2d20005e0d20004a0d20, 0x45ee20005e6d20005a6d20005a4d20, 0x5a4e2000564e20005e2e200049ee20, 0x5e8e2000568e20005e6e20005a6e20, 0x5e8f20005e6f20005a4f20005e2f20, 0x5e7020005a502000565020005e3020, 0x55462800454628005e9320005e9020, 0x498628004586280049662800456628, 0x45c6280049a6280045a628005d8628, 0x4a0628004606280045e628005dc628, 0x526628005a462800564628005e2628, 0x5e862800568628005e6628005a6628, 0x456828005948280055482800454828, 0x458828005d68280059682800556828, 0x45a828005d88280059882800558828, 0x45c828005da8280059a8280055a828, 0x45e828005dc8280059c8280055c828, 0x5a0828004608280059e8280055e828, 0x526828005a482800564828005e2828, 0x5e882800568828005e6828005a6828, 0x55ea280045ea280055aa280045aa28, 0x568a2800526a28005a4a2800564a28, 0x59cb280055cb28004dcb280045cb28, 0x564b28005a0b2800560b2800460b28, 0x568b28005a6b2800526b28005a4b28, 0x460c28005dec280055ec280045ec28, 0x5a4c2800564c28005a0c2800560c28, 0x59cd280045cd2800568c28005a6c28, 0x564d28005a0d2800560d2800460d28, 0x59ee280045ee28005a6d28005a4d28, 0x564f2800568e28005a4e2800564e28, 0x5e9328005a502800565028005a4f28, 0x554730005147300049473000454730, 0x516730004d67300049673000456730, 0x558730004987300045873000596730, 0x59a7300051a7300049a7300045a730, 0x45e7300055c7300049c7300045c730, 0x564730005e2730004a073000460730, 0x5e6730005a673000526730005a4730, 0x5daa300045aa30005e873000568730, 0x564a30005e2a300055ea300045ea30, 0x49cb300045cb30005e8a3000568a30, 0x4a0b3000460b300059cb30004dcb30, 0x526b30005a4b30005e2b30005a0b30, 0x460c300045ec30005e6b30005a6b30, 0x5e6c30005a4c30005e2c30005a0c30, 0x59cd300049cd300045cd30005e8c30, 0x5a0d30004e0d30004a0d3000460d30, 0x5e6d30005a6d30005a4d30005e2d30, 0x55ee300049ee300045ee30005e8d30, 0x568e30005a4e3000564e30005e2e30, 0x5e8f30005e6f30005a4f30005e2f30, 0x5e9030005e7030005a5030005e3030, 0x5daa380049aa380045aa38005e9330, 0x5e2a380059ea380049ea380045ea38, 0x45cb38005e8a38005a4a3800564a38, 0x5a0b3800520b38004a0b3800460b38, 0x5e6b38005a4b3800564b38005e2b38, 0x460c380049ec380045ec3800568b38, 0x5a4c3800564c38005e2c38004a0c38, 0x49cd380045cd3800568c38005a6c38, 0x4e0d38004a0d3800460d38005dcd38, 0x5e6d38005a4d3800564d38005e2d38, 0x564e38005e2e380055ee380045ee38, 0x5e2f38005e8e38005e6e38005a4e38, 0x565038005e3038005a4f3800564f38, 0x45ea40005daa400055aa40005e9338, 0x5a6a40005e2a40005dea400055ea40, 0x55cb400045cb40005e8a4000568a40, 0x5e2b4000560b4000520b4000460b40, 0x45ec4000568b40005e6b40005a6b40, 0x5e6c40005a6c40005e2c4000460c40, 0x59cd400045cd40005e8c4000568c40, 0x5a0d4000560d4000460d40005dcd40, 0x568d40005e6d40005a6d40005e2d40, 0x5a6e40005e2e400045ee40005e8d40, 0x5e2f40005e8e4000568e40005e6e40, 0x5a7040005e3040005e8f40005e6f40, 0x5e9340005e904000569040005e7040, 0x59aa480055aa480049aa480045aa48, 0x59ea480055ea480049ea48005daa48, 0x49cb480045cb48005e8a48005e2a48, 0x5e2b48005a0b4800520b4800460b48, 0x59ec480049ec480045ec48005e6b48, 0x5a6c48005e2c4800560c4800460c48, 0x5a0d48004a0d4800460d480045cd48, 0x5e2e480045ee48005e6d48005e2d48, 0x5e2f48005e8e48005e6e48005a6e48, 0x564d50005e2d50005e9348005e3048, 0x568d50005a6d5000526d50005a4d50, 0x5a4f5000564f50005e2f50005e8d50, 0x5e8f5000568f50005a6f5000526f50, 0x5a4e5800564e58005e2e58005e9350, 0x568e58005e6e58005a6e5800526e58, 0x5a505800565058005e3058005e8e58, 0x569058005e7058005a705800527058, 0x564f60005e2f60005e9358005e9058, 0x5e6f60005a6f6000526f60005a4f60, 0x565060005e3060005e8f6000568f60, 0x5e7060005a706000527060005a5060, 0x5e2e68005e9360005e906000569060, 0x5a6e6800526e68005a4e6800564e68, 0x5e3068005e8e6800568e68005e6e68, 0x5a706800527068005a506800565068, 0x5e9368005e906800569068005e7068, 0x526f70005a4f7000564f70005e2f70, 0x5e8f7000568f70005e6f70005a6f70, 0x9106201005e9380005e9378005e9370, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0xbd462010bc862010b9462010b146201, 0xa18820109988201091882010bd86201, 0xbd482010b9882010b1882010a988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010bc8a2010b44a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010bc8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xa48830109c883010b5622010b522201, 0xbd483010b5083010acc83010bc88301, 0xa1ca301099ca301091ca3010bd88301, 0xbc8a3010b9ca3010b1ca3010a9ca301, 0xa48e30109c8e3010bd8a3010bd4a301, 0xbd4e3010b50e3010acce3010bc8e301, 0x9a0c4010920c4010bdaa3010bd8e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb50c4010accc4010bc8c4010a48c401, 0x9c904010bd8c4010bd4c4010b54c401, 0xb5104010acd04010bc904010a490401, 0xbdaa4010bd904010bd504010b550401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e50109c4e5010ba4e5010b24e501, 0xb50e5010acce5010bc8e5010a48e501, 0xa45250109c525010bd8e5010bd4e501, 0xbc925010a49250109c925010b452501, 0xbd925010bd525010b5125010acd2501, 0xb5225010ace25010a4a250109ca2501, 0x9a50601092506010bdaa5010b562501, 0xba506010b2506010aa506010a250601, 0xbc906010a49060109c9060109c50601, 0xbd506010b5506010b5106010acd0601, 0xb4526010a45260109c526010bd90601, 0xacd26010bc926010a49260109c92601, 0x9ca26010bd926010bd526010b512601, 0xb5626010b5226010ace26010a4a2601, 0xa25070109a50701092507010bdaa601, 0x9c507010ba507010b2507010aa50701, 0xa49070109c907010b4507010ac50701, 0xb5507010b5107010acd07010bc90701, 0xa49270109c927010bd907010bd50701, 0xb5527010b5127010acd27010bc92701, 0xa4a270109ca27010bd927010bd52701, 0xbdaa7010b5627010b5227010ace2701, 0xacd28010bc928010a49280109c92801, 0xbd928010bd528010b5528010b512801, 0xb5228010ace28010a4a280109ca2801, 0xa4a290109ca29010bdaa8010b562801, 0xbdaa9010b5629010b5229010ace2901, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x83c83110838831107b4831107308311, 0x828a3110728a3110628a31105a8a311, 0x6b0a31107aca31106aca311062ca311, 0x83ca3110838a31107b4a3110730a311, 0x8394311073143110bad4311062d4311, 0xbb1631106b163110bc143110bb94311, 0xbb983110bbd63110bb5631107b56311, 0xa41e3110bc1c3110bbda3110a3da311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x83cc4110838c41107b4c4110730c411, 0x83944110931441107314411062d4411, 0xa35841107b5641106b1641109c14411, 0x8b145110731451108ad4511062d4511, 0x7b5651106b1651108c1451108394511, 0x8c1e51108b9851108b5851108b56511, 0xb3946110839461107314611062d4611, 0xabd66110ab5661107b5661106b16611, 0x62d44190b3986110ab986110ab58611, 0x9b14419073144190bad441909ad4419, 0xbb9441909b94419083944190bb14419, 0x6b164190bc144190b41441909c14419, 0x7b564190bb164190a31641909b16419, 0xa3d64190bb564190a35641909b56419, 0xa3984190bb584190a3584190bbd6419, 0xbbda4190a3da41909bda4190bb98419, 0x9c1e4190bc1c4190b51a4190acda419, 0x628e51905a8e5190bc1e4190a41e419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0xbad4519062d4519083ce5190838e519, 0xbb94519083945190bb1451907314519, 0x9b1651906b165190bc1451909c14519, 0xa35651907b565190bb165190a316519, 0x9b585190bbd65190a3d65190bb56519, 0xbbda5190bb985190bb585190a358519, 0x62d47190bc1e51909c1e5190bc1c519, 0xbb14719073147190bad471909ad4719, 0x9c147190bb9471909b9471908394719, 0xbb1671906b167190bc147190b414719, 0xa3d671909bd67190bb5671907b56719, 0xbc1c7190bb987190b3987190bbd6719, 0x72906210629062105a906210bc1e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0x73146210bad4621062d4621083d0621, 0xbb94621083946210bb146210ab14621, 0xbb1662106b166210bc1462109c14621, 0xbbd66210bb566210b35662107b56621, 0xbb986210b3986210ab986210bb58621, 0xbc1c6210bbda6210abda6210a3da621, 0x7314821092d4821062d48210bc1e621, 0x9b94821093948210839482109314821, 0x931682106b1682109c9482109414821, 0x9358821093d68210935682107b56821, 0x941e8210941c821093da82109398821, 0x8292729072927290629272905a92729, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0x839472909b1472907314729062d4729, 0x7b567290a3167290931672906b16729, 0xa35872909b58729093587290a356729, 0xa41e7290941e7290a41c72909bda729, 0x83949290731492909ad4929062d4929, 0x931692906b1692909c149290b394929, 0xab5692907b569290a31692909b16929, 0x5a928310b41c9290a3589290a3d6929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0x83948310a31483109b1483107314831, 0x9c9483109c148310a39483109b94831, 0xa31683109b168310931683106b16831, 0x9bd68310a35683109b5683107b56831, 0xa3da8310a35883109b588310a3d6831, 0x9c1e8310941e83109c1c8310941c831, 0x9ad4931062d49310a49e8310a41e831, 0x83949310b314931073149310b2d4931, 0xab1693106b169310b39493109b94931, 0xb3989310b3589310ab5893107b56931, 0x629283905a928390b41c9310abda931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0x92d4839062d4839083d283908392839, 0x9b14839093148390731483909ad4839, 0x9c1483909414839083948390a314839, 0x9b5683907b568390931683906b16839, 0xa39883909398839093588390a356839, 0x941e8390b51c8390a41c8390b558839, 0x9b94939083949390bb149390bad4939, 0xbc1493909c149390bb949390a394939, 0xbb5693907b569390bb1693906b16939, 0xa3da9390bb989390bb589390bbd6939, 0x92d4941062d49410bc1e9390bc1c939, 0xa394941093949410839494109314941, 0xa3169410931694106b1694109414941, 0x9358941093d69410a35694107b56941, 0x941c9410a3da941093da94109398941, 0x4908200041082000390820941e941, 0x69082000610820005908200051082, 0x5b882000538820004b88200043882, 0x6c082000540820004c08200063882, 0x3a1020006e0820006d8820005c882, 0x5a102000521020004a10200042102, 0x4b902000439020006a10200062102, 0x4c102000639020005b90200053902, 0x659020005c9020006c10200054102, 0x432020003b2020006e1020006d902, 0x632020005b202000532020004b202, 0x53a020004ba0200043a020006b202, 0x542020004c20200063a020005ba02, 0x6e2020006da0200065a020006c202, 0x5bb0200053b020004bb0200043b02, 0x6c302000543020004c30200063b02, 0x6db0200065b02000653020005cb02, 0x5cb82000543820004c3820006e302, 0x4190a0006e58200065b8200065382, 0x6190a0005990a0005190a0004990a, 0x6c10a0005410a0004c10a0006990a, 0x3a98a0006e10a0006d90a0005c90a, 0x5a98a0005298a0004a98a0004298a, 0x4b98a0004398a0006a98a0006298a, 0x5418a0004c18a0005b98a0005398a, 0x6d98a0006518a0005c98a0006c18a, 0x53a8a0004ba8a00043a8a0006e18a, 0x5428a0004c28a00063a8a0005ba8a, 0x6da8a0006528a0005ca8a0006c28a, 0x5cb8a0005438a0004c38a0006e28a, 0x439920006e58a00065b8a0006538a, 0x639920005b992000539920004b992, 0x5c9920006c192000541920004c192, 0x6e1920006d9920006599200065192, 0x63a120005ba1200053a120004ba12, 0x652120006c212000542120004c212, 0x4c3920006e2120006da1200065a12, 0x65b92000653920005cb9200054392, 0x53a9a0004ba9a00043a9a0006e592, 0x5429a0004c29a00063a9a0005ba9a, 0x65a9a0006529a0005ca9a0006c29a, 0x5439a0004c39a0006e29a0006da9a, 0x6e59a00065b9a0006539a0005cb9a, 0x653220006c322000543220004c322, 0x543a20004c3a20006e3220006db22, 0x6e5a200065ba2000653a20005cba2, 0x63b2a0005bb2a00053b2a0004bb2a, 0x5cb2a0006c32a0005432a0004c32a, 0x4c3aa0006e32a0006db2a0006532a, 0x65baa000653aa0005cbaa000543aa, 0x5cbb2000543b20004c3b20006e5aa, 0x40006e5b200065bb2000653b2, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xec000000d4000000c4000000b4, 0x56c0000056400000554000000f4, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x60c000005fc000005ec000005e4, 0x894000007740000062c0000061c, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xab400000a6c00000a5c00000a44, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xe9400000e8400000e7c00000e6c, 0xf3400000f1c00000f0400000ef4, 0xf5400000f4c00000f4400000f3c, 0xfac00000f9c00000f7c00000f64, 0x100400000ffc00000ff400000fbc, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x107c00001074000010640000105c, 0x10a4000010940000108c00001084, 0x10c4000010bc000010b4000010ac, 0x1104000010e4000010dc000010d4, 0x11240000111c000011140000110c, 0x114c0000113c000011340000112c, 0x15d]
private def sub_c_0_0 : List Nat := [0x7fdb600004b0c80c5feea3001a3386c28d8bb47626cdd99b776f6dfd1ba3f7068e001c37466c5da3b1366eccdbbb7b6fe9fdc3a8751ea2d1a00386e8c851a3a14000e1ba3346c2800109e146d8714e2c33427001c374668c, 0x308e19c7ee21e0531cd8f0001c35db39119db6c0070dd190a368ecdd99b17626d2da7b536aed6daf09f6c6d9dd3b6f746dcdcfa5f73696dcba576ee8dd1fa434968d0010a36ee8fdc9b74006e2dc7b74006a371c0c826065, 0x19c2ddd63900010a34670dd1fb3768eccd8bb10b014c830e6d260ce16ef91c7800e1ba3346ed1d9bb3362ec4da5b4f6a6d5dadb5e13ed8d1db6cb014c1e0f09cd8658543c8c33901e0003466d874ee383203185306208a4d, 0x630ade01816edb70b014c830e6d268ce16ef9078000851a3dde39029ae70ee9fd759b700068ce1b0a07868fd1bb4766eccd8bb13696d3da9b576b6d784fb60190657830ac321806eae3dde14e720e70ee9fd758e3c0070d, 0xd1db4766eccd8bb13696d3da9b576b6d784e3c34fee2d43ac3516b2d4bacf536b4d51ad754eb6d6ee1819065782fb0ef8f0000df9c31df70c0021468ce1ba3768ecdd99b17626d2da7b536aed6daf09f6c68f1e0e3dc7064, 0x70ef25fc9df49af28780003bc931e4bc9001c35b4b7716ef30006d1716e2b476e26f4e09c338f0cf0a5f53cb79a77dfc3f73bc781bebcc0d2f2c0068edc5b45ec3d93c0779f5b850d2f340068edc4fb1e69df71e0034670d, 0xdadb5e13bc6db3b6b47a4b16ee85e4800851a3386e8f1e1b3768eccd8bb11c538b13ef30b014c736f18670b780ae1dbfbda3be7fdf4bc6000778ff3e86fe0021468ce1bb1768ec41e0e29c589f797a3de6160298e6dbf8b7, 0xd183c368ecdd99b17626d2da7b536aed6daf09de36d9db4e5b47b7f2c0e41c8bca7b4778a6bb26fe000ef94e766f280070d1e0e5b66ed1d98e84674056fef68ef9ff7d2dfc00428d19c34786d1d9bb3362ec4da5b4f6a6d5, 0x1e4619b30f2001a33868f0d9bb47666c5d89b4b69ed4dabb5b6bc27db3b69d08ce80af35cb3da3fd0261304c71ae39c083613e191d042925c611b292e001c35ffba119cf340070dd19b3768ecc6fe530febac6fe0021470d, 0xda5b4f6a6d5dadb5e13bc6db3b6b6e3bc3010ae14bc07a61958b38d71c0d828bfc25c0021470dd183c368ecdd99b17626d2da7b536aed6daf09de36d9db4e5b47ba179a339c84052984b8ffc260967f9c738c7001944fc2a, 0xca3c00070d851a30786d1d9bb3362ec4da5b4f6a6d5dadb5e13e8f78db676d396792dfc7916075cf31d61fd25c538c0c2a856f518b06471813c1abfb1e40021468ce1bb3768ecc793b17620f22c0eb0fee8f798dfdd70f0, 0x600034669ed5e18c183cc298581e103000018c1804a7fe0c00070dd19b447597f0c6da431800d183c0bf8f2001a3386ec5d9bb47696c4d99b4f6a6d5dadb5e13e8e1e03cb713cbd61b67596dad66e5b5a6b5d6daddc338f, 0x758e2dc684c84ceec2586325c619bfc1382ba7cb09dd72833dce14e3fcf69c0000d19a81bf8004966111a1dd6f86180070d1e0e6de10eb308003868b725c001c28630c6000253846f8df4f18630010a34784a001ae364830, 0x987fa043e4000e11fbb830a22edd4b6529ef2c001e33c0ec9fb24b792000278357f619c343d478c001e624b13e611c7a343baf61e1000404805d63bb3c4541b9b8f000dfe09c15d3e584251dd778f30c216206f059c0800, 0xd4e787556ab062f00323ef7b6fb58b04b3ff0201938d06e145fe3e4001a31cdb69d3da7f5037e7b0f65cf14d78ce31bdbc9796e29f23cb001a30783d929ba79bf69fd41a87516a4497a99d96a73bdaab55832062f0432bdb, 0x17a53db33e9001c374f0ce6d2e45ce39b796539de14d7aee75f409f09edf1c5be4708781fb3a817a53db339b000539de14d7afa79c53e4706785fbbb3512fa00068c1e0539de14d7afa79bee9fd41a87516a4497a99e53b3, 0x7d90b0c00646f0f244fb846c80003298171ade44fbec001a79bebd30c8fac0039bd3cfa9b26db3ff098259fe6fad900014e778eeca69ff7a706cc03ea000eb34f369722e704f94e6f8e35c23bc776a24a684e7ecea1ebb9d, 0x9812e134090003c386bac7d23adb4b91738fe0a6a03774fe0003847ba1a9fc00051278dfb3e9001a31cdbacd3da7f5024b6c8dedc19e1512fddb2000d183c386b9b759a7b4fea0496fa475b6472cf41b53d57adb636dbeb, 0x842e2c25ea96fa7f9b5000d186134f69fd40e6dd624b6c8df9ec3d97d2e11fabf77f0f520489f0cedba1384e09aea5ee9526f01a614bf63bcf41b50656c8001280bc81ce7c1b24d80f0a4003fb7b894213800718e2832c1b, 0x776e45d09ff2c2f8a0c1df064dd9fc000e1ba307869ed3fa8350ea2308d9358eb0d48f3125ea6759a9db538c715aa5cdaf0849088ff84c6fcd900042384212dcd800d183c386e9ed63ac34fea0d43a8b526a6d4e13c4fc23, 0x7e8fe00070d6c9a79c638a6f68d1ec3d66f8e3dcdbf819cda5c885129cfa1de3a129a585e04180d2190193bf834dd8259ff3c3019dc3732c6e3c0068cd3ce29c63646f68d1ec38f736f5b4fea0758789b9b832a0e4125bbc, 0x71ed934f3e18548d0f137c6ee27df0800e1af5deabf819ce44a714d7790a8004238427f9fc000e1ae3db23a87f0f5deac2a29ce44673e16d4f31f0800e1aef1d594d3bee45d73f416f0a80069e468541eb37c75627cefbcc, 0xd19a79c5e9fd40791c23e3496779d0b750640c60c68d001a3386b8f6c9a7b4fea07c2df9ec3d9468811eac2419cda5c889f29ae2e15bb26ea791c224b7420c818c187c2000ef1e36e8f8dee9fe76e609fd8342c701e15800, 0x7b0f59be3dc75027c33150798da5dfb797e83ac339df7fefc52942a001c35c7b64d3cf86152347b0f59be1ff13f085b48ce7c200386be171ed934f3d77ab0a9fc37e7b03390236972227ca6b8b099a35d91de3c6f8e15000, 0xd3cdf9c7c2a7aaf5dfc3846e8e40a93ba4067fb46ea5000d91c7be1854f55ebbf8759a7b4789f6f8791c2374720549c8bbc29da3c000f0e1aeb1e63691d6fff4725217cfa5cc68f000fd5fb9dfd1c0007870d759a791a1e2, 0x1d7a79e66b0d62339ffb777c2e3f473847eafddbf3d909a778273dd7ece14330698530a4003d57ac8d3478001e1c35c7b647c2eb2153d77aba3dec1e4d4a27de63697ea3acef3ff7ec2f1283977c2001f0bac6c9a3dec1e4, 0xd3045cd83179ae3c002042a6ea5bb800e1ba79b238f7c3a3dbb89f09edf1c6bac468790273d7708dd2130b72a480cff68d6c80007870d6c9a3f4f3cc6eeda614eb01d62fb58bff19cddc0025217c791cc0be001c3478369, 0xce195fdbdc8329382640771e0007868c71fa7b4fea06c8580bfbff308df04f851718e29bd951404ea1b2b9b174f35cc03149d046030690c812e0d3e10003c34669ed3fa81b21602feffcc23776f827c28b8c714dedeea02, 0xd18e3f4f69fd40d90b0184d1e5fdffa34408791ebb7b3c6e21f93f97c3091fc42209c7fdbf3e1001c35ff8ce79adbc18864830fbd26be10003c34669ed3fa81b21602feffcc238f7c28d10237b13e13db538d716f3419412, 0xd19c374f37c7b0e3f4fea06c8580c268f2feffd012f06f70a4673cd6dfa342738e6e20c468c1172e1a419bbfd4a00346b8e06504a03867066efb46800063062088320d2dc5dfc1d066e5ddf0efd1a002124223ff0a4000f0, 0xd2efc19a4e6f6dcca8eaf0003c34669e6f8f634fea02c06134797fd5e7ff590310970460306977e0cd2737b6e65475780071ce301941280e19c19bfbd640035438e7180ca090670cb0675780006304434864835aa0000f0, 0x7c2f61be6a5d5efe214c236fa141f08001e1a3386be1d4ba79be38fd3fa81b2160309a3cbfbff19cf35b7eaf71ce31beb70065048338657f7064199fe77ee620e0f1d5e0007868cd5fa79be69fd40580c217f06214208c06, 0x308f85bbea56f80c60c4110641a43237177ef75f705049b019f8b896ec0cf5937b7b878b598001de60db2eb20003c346364d3da7f501603085fdffbe16efa95be3d8d1efe214c236fa14357800d19a7b4fea06c8580c268f, 0x1e1a30b017f308ffdbbb6f0003c34670dd3da7f503642c05fcc23ffd1ee3df0b776f9a97578ce79adbf59b8e718df5b803282419c32bfb8320ccff3bf73107078b64001c347868c71fa7b4fea06c8580bfbffd5e339b7bcd, 0x784003868f01d6e3c003ac7f6ef9c0381784129b20b77b2f61f4a00752549dd0cf3fcd9dbd04b40000100c26776539bd3d60962ddc609f16e0034670dd3cdf74fea0406e3cf1b8870a2dcf236e16e001b7ba96f0549c7800, 0x640c5ff38c0cee000004a6f2f5dea9fe29aee9bc800094801d63807842dde6a89706ea04f9506f2eec261ff6f4de40004ad1cfddbd1e1706ea04f9506f2eec263cd000129b237e7b2f61f4a347eafdc5cb9e71ef5033c09, 0xd62e000041813ee35c59847ff0287906809c131d63dc76d06602a897d8585c23c1778774a768f6f2001d62006f2f31c024b308ffceee8f0d0ee9c638a46812dec4263fe800003c36f692c343ff77400209c15702e2dc684c, 0xd4200386ebad20000338658330280038d068e2c261fe7fd01c33bdc49cfa6013aa7d2001ba15271ae2cef42b7c6132010002cc939ba3e900013c4fb8d717085e104c804f8400380d28dab583bad24f0800428d20ee80070d, 0x80ee150237c775a48fee94d62000c2421d4e7f5d2b646f82e5023a780858757800e1a33b538001e4e3dc5b7470854b52394d4ba9b55402754dd467831809aacb1bb4804000786a7d4c003466a6d4a000786a4d48003466a1, 0x7166101a4186f213df09fd6f9a3d1a2047aefa6054120d1009ee3e10003c9c683483061348364d3edf347eb9d428d1026a27af009449e349cfe5d96af804001c6b8b309abc266b180f08d021fd6f9abc0041671ae2c2604b, 0x7ec129c6b866fcf5747bd67a02dde69e37d6f3400200758f30973e1718e2825c26098fa4c22bd4a092e0b3736ff050b269f062da2008d0db8e72011ff7d2001ecbda094776010003bba3dbf1ff7d20001abe17c20004fb8d, 0x7d2128319847fee3db4be1706decf1063000fa425200758941c1bf67e8f85b4b8f0c6e2dbd1de804f5c5bbea85418c002007d2eb1283837c2da5c7abd79a1301a42680f080258670c709c26863000801f4b837c2da5c7bf4, 0xd8f0a00068c1e1af210000e1a3c363401001c375dbe9001a435ca4b308ffdeabe113e1a0c33be7aa00347b8c714dec25a3484cf60ffbd50001285ba00d20d9365693d73a5f4ae9679a0021469140000386ecb16e001d6200, 0x722f54ee984497ae7623e98030821442ad91afb5fec0d23abdf0abd4a0e31c5416828dcc258322c9099b40d00c600209c15d5e27dc638a063abc0038b71bb08266c384c33cff39dd5e003460f0d83a440070dd7b0a80068c, 0x74facf5a0000c860076367d66001e0c123bc77f57bf3d6200125b847eca2757800095b1200c28d91ae5f4c20855afb5fec0d22f31f0abd718e2a0b414063b08191626ecef126bdb0c8f00a6edcd86f54003ac0c6f35e612e, 0xd019e093c17fc0d427403843ac60ac16063ad9d39de3bedd5f99664a4dd01a80029a539babbc4a259dba6b6001ad1c5b8d7fc131e0c12859ad758bdb74e53b59edcd6200346160d6a001c5b8d7fc132166906c9ae758bdb, 0xd88fa600c208510ab646bed7fb0348bd5827055c0961716e35de031d840c9c6035d86e701a80006a539ecbda0947741a8007c227dc6b8b06afec2784e6f2ff832c1b816f6c791de758edb5794d82add41883500027dc6b8b, 0x71effc5f68e7b2f60ef2347ece5c5e0bc000eb031bb606ad90b089f6d2e3e0db796f4fa9ecbd429a605de161000fb359c2c6f2003486b930892db238b708df357a893c6fd05c39d71f06df5961000128eebcc25c61125eb9, 0x719a435ce8f468789ddbd870700df11df29c92c18b768300c9ea800469a3dec20129ceeddd80075818ddb0352c22f1c0b8f6d227c3437c77c8d05e00075818ddb0356c906dbcb81000eb031bb606a58747b8b13ef31b4b82, 0x178eb031bb606ba435cb8c714dedea98480ba3d1a1e27760c5ec3e283077ca70326eceec0024b4a0e0dea80075818ddb035d21ae5b20bc6f6f54c224b706a25fabf73c22e5bf39e71f025ea0bc000eb031bb606a2f1bdb8a, 0x29da69de3ca29babdce8b82c2003479e4468f5cf194d764584000300c62dc27be1800f085f00006018de636916fa9f650b7000eeb490bc000eb031bb606a2f1ddbe12c2f31b4e8f71effdc0a5017ce09fb68e3bcf6431800, 0x13ee3433b8b25c92dbfc1382b001b569f0640c5293fe6e8130b3035728dd5d3edb170e040041382c0c9b50000602ddf086309efec3409f71a19e1638b094801e6b84d20d91b537cd27acf5cea7d2ba5b4c6992c2611e33d0, 0x17ce405bbe10c613dfd86813ee3433c2c308f19c0bf3776de5d73911723b1d31610000c05bbe10c613dfd86813ee34c23c670219df9bbb2c22f9c842c716de4c039c778539bc8007a0fbcefbbb0000c0b08b77c218c27bfb, 0x7d60001837b6f88d1f5000060129dd6923fbb334a161da0de5c0800d19b3dbc800e1a3c3671610000c05b86313ef8427b8b71afec3386817c584fee8f6f88d1023977afad0194030987fa0e8ee6cc54a15baa17c00018161, 0x7180c818c1806e92dfe3ae0d2fc9e01de7ee00018063703a3c5f38ad21ae74fea1d45a9352ea6d54ded1a3d87182ddf26ab0640c60c3f60000c1c538c0c8196163ec0000c031b8117cded1a3d8d1ef35c1e8e29ca24f0bb3, 0x7d41450138c29cf9355b76d500c4f09ff097045b9bb880c1a40a3fc02800346014028000180be7d818dc0e9fd21ae750ea2d1ee2b526a5d4daa9fb3f7d59ab75740d75c92dfb800060fd8318b717ce05f5051d21ae747b8a, 0x29001bb150750ed1b29e23feeb9fcbe601c7785d3997300d807000e1a03807000060e29c61e13bedcdee3a72a07fc25bb8304ff01b16380d000000307d6fdc31b81d1e2f9c5690d73a7f50ea2d49a97536aa6f68d1ec0b7, 0xd4f75fe03706d0600a14e7edaadbb24d3c2f89b99ff096ee20316301c0001838c06ce2a000142a0dd9d583209900dda9630280001838a718ea1da24e0970180a000060fac31b8117cded1a3d816efa828a02d1ed91c63f7, 0x7d60020a41357ae040003017ce29c603101c610318b709658dfeb8d06e14434bfc49c0001903109613204163000039cab9e29c0500003017ce29c60b70c6e074869f6f7a3df56b94048d028ea17b1a89f5ea4d4ba9b5500e, 0x6eff0350697a70b0a6bd0800d936e396845a8c350000ca60476b688000001841401c611b204a496e805f38a0c6e51d90f117b071783f77cc93dfb80080f010263f70000c07906316e144353fc7ec000073ca7b4534ef3b2, 0x832f418b4010000c00718417ce29c60b70c6fa0a6835780f28323db72c000183fc0d4e35de00e3082f9c538c096131dc3ab80e614f083283cff5ef3836e705032819304ef5e53ed032000183bc01c6105f38a7182dc31851, 0x71ae2a07409402ee1d59e1172dcded982801076048000600385f38a8060ca0806583500604800060e29c60312cd00ddc20180a0001806a71aef0070be714e3031bfc03308a026a70640c603a0172ce7200c00d670400c800, 0x64618a7c0b79f075e537c1dfa69dd69273fa674ae98d2c0640000e3080655ebbc17d01604b9680a000183bc01c2f9c538c8121920dc1a77100500c09000614c041a8360001800e0c708b53b9c17cef00c98457b015ca86a, 0x8360001838a098e30258640cb07a04800060785ee0be706e3407184714e31fec0880c190192bd829030c3316777014000300d4e35de00e3082f9c538c0c60655ec0509613212bb8757a9cb31e172b055fec08706dcc32185, 0x836f89ce1df032000f08b97c506c000300d418c0caf030c038c20be16e0d7483e87adae525b8370878202800060e35de00e17ce29c604b098eacf0b837caf7202831812618b32516e86180003082906cc3186001031ddb16, 0x7eeedcc300001c539ed20329adb1ca0d37ee0005f14e72aecc0c8bb6d6e80000307ece35d00be714e30073fa81812c263167db02dfb94d7b4e74a70f1032f44c30000600385f38a71818c350195e0e6f53b9530d015d99e1, 0x71c2f83384cd6aff9d203219ee85fb8007defb1dd0000610500718417ce29c636409492cc33ef7d8191c6c2c0d4604c3000061051b204a775a4b4a00e30892c5f38a0c6fd9c6986812196022f0806f89d03da7825376e164, 0x29a345d93df83a0618b40e8500034c6998360034a695d2d01400030722039ce0146c8128c20be714e30318b7096939c0a4b7d66195e83773ee360484c77502d8b0ef7dd075efaf0176fddf2a517ee000183fb80d05425b8c, 0x7820d40003017ce31c53f7722039ce36406afaded8640942f0c20b770261a0283771aee832b9630c0001806301c6115ec035e0f8dc0b8f75da6a0db9f850539de39572c344b33b872c000180635e0038c22bd71ef69cf3c1, 0x49c341c0b9ed288045e37b72c0001803517ce29c6063d4ee6d780d2845091b584c1a0805b69860000c031b640942f01aea7d99a50b0ed06f20d4000306c82f9c538c01ce45ce3f706afaded86430c0c5e014d778538c0962, 0x404e5c69000d6aaf60ae920000c35cc2b0000c1be39f0000c1beb79001a30a614c000e01cfb967ee5875ab796ffb42141610000c34fc280000c3583f70000c36639f0000c0c303501c6105f38a71818dc039bd60bc211424, 0x84708467c21000e65c039b7ee000791847fe53101694700001c03f71e40d8973e01a4af419984732531cde94404348000306f7a5000030714e64000f2700fdc973e082bad74a184179a3db20d2847085fc0cf732348000d2, 0x7008097803313eef9cb81209c19e0e812000d907641a71edc4ff81283a0480070d1e004809000060df9c7800060e3f538637fef835a92e6fe12b4fb6d0000db49184298d93478d2748fde1084d8450921484e1a0db469000, 0x856349b6ba41d804867c21d29a60f124c7de3480024c17277dd339a170935f940d1d8930003f97e62e1d33a41da93206a4c001089b9e980000c35a984298545bdc220000cc1b406842000280cf83433c00184299a3c793ff, 0x856d9347e94d308d0f13d8498785dd389774000c200e299a4215b64d1e349fb3ff0a227dfe399700fdf4a422d301a5b6a346ca789cc24c1743b9f1c1c097088000d216e0381b9841a40001b0f2d246120894cd1e1a748364, 0xd31a65dfb980cc1a5df41c8587fa0c81174adc41a6a7001c3478011022001bb9e4d32000c200e298d9347a4c70efbc3242c1da195b8e980006100714c6c9a3ca8a34750f60f11e1498fcdc4b877de19749000308038a6690, 0x1a9cc200e299a3e14bf8d54000c200e1e4ffca668f5e109214800853091c784e848000c200e1e4ffca63797ae8d10139f7b3a9c0018401c53347ea76db08dfc0507b30a5ec8008446100714c6c9a3c693f67feeeb493d7, 0x2ce94928be07defe5e31df78c000b38376e859c004168280cb5a000060f85f0800060e3b58800d54e7361b9c0000c35feb0000e675689fd5c0001838bd5a0000714cd58001fbb6dd54001cb161d55aadfbbf70000c1c66ab, 0xfbc070be776f69cf6b2172d91c8edcd780001804a706e11bd9e07080001bbf6d76000b0b6d17c27f5ab6e6fe532146ba001ab5c0eb706305f5c000d5bad8196b70000c1c6eb6001aa9b76ae309aaf588be7c3ad079415, 0x49a001dfbfc720e24c23ff408e2400030714e335ac16829ad018b8d82a595b9a5049ef81c4851712000183bf7f82dc5f00e0c6145c638a308bc1c6b84737ad1f6390497031e83ef06458e07c19d78eccc1eb2768e79e5390, 0x2c80d5ca8ed2ca00355184702dbb5724d78daaf588be7c3ad0328f282a59dea42c4a4945f9b753be601d3bc60000c36c3c6001aa8c23816ddab9e36b8063aeb5d83782f0575a3890d2f01fe9fe7b677926bf26ec940b2373, 0xc6f18000f2738e700037f7fee700024d6fe000b2eb549a003553f76ff0ae143e9095ab2101846dd0a9c0eaed7dac360691d84e7126bc60c9a8f5c031781aeb5dc1782afb2161656e694127bf26ec778b13a72ca00355165, 0x1e003868f001e03c006a7308038793ff6ee790f1bf2d74001bfea7d6000210691d1fa8c0042ad22000b2c288540035a94c3090a00018449b080003f7182fcc0070d1823040039c794fa4003f7598f280039c78ce7000030, 0xd1ede5b6e9874c9304fbefd5a19076c2c6f200214bd9737ab5bc800308038793ff299a3f55b7929a03db6bf8848bc007800d56610070f27fe531b268f74c931b83ef6e4e9c4fbe109e3b42639f7f68111a15383ae5db300f, 0xd63a9cc200e298d907968f01ee20ef3877de1947642c01e00358eab308038a668fd4e534793ffd5ae7d02377468790a99e301eed5b33f271013078be183aef8339530006100714c01ede5f53807b203c0018401c531b20f2, 0xd1fa9f56b9f6ee7935d1e36f2931babef0c8f840018401c531bcbe173fae9bc800308038a668fd4e534793ff01ede756eb673e1910240d70058df0800834ed4c2b80000610070f201f089ece987010a5b6b79001aaca989f, 0x84827dec38f6efab75e80084827cc200e1e4fff4c0d27b3a65dfa025e10a4333bed5a0002703480f0a4006a7308038793ff6ee790f1b886ee000c200e1e5aaddd422848001bfbea7f0003553e17d4000c200e1e4ffca6364, 0x714e305b84c3fe805c6bbd6f60dc3204a178fda16405303a8b52000723a5f51000060038c21860c62f85bbcb7d0fa000030d21ae750ea4d4da9750800061a7f516a1d420000714cd6ba4215ebf001a45bfebdd7c003553e1, 0x71812cc303574ce57526c06f6541b99e17cef985c1e0512eb9eb3a07400001800e308939c08be714e302598606a1285e24b80ba9b600000602f9c538cd4506f52bbd0c90020f6a6000faf4d6a50000c00718449ce04c30be, 0x72a065d5bcdd8292f61000060038c224e7026181a86317cbc1d00d0d80dee05819756f3760a4b740001c8bae173b040003501c6105f6a42a0dcc5dbdf7cdac8769e017502dcc2bd816001b2b6b2a1a90000300c6bc05f38a, 0x6e6785f383530c059d30b80c62ddc6b7c812e11dea4b7c8eb80b0000602fb6037b01c61127381d84541b99e17bee29c604b740edc1a86316f02f590ed0a3071fdb7c57a7820637402c0580068c1e00580b00006061807184, 0x16ee800b04c1a07fdc6ba672aef41b8647ecf16163d37bd070c19813c62e1dbbad2a40580003001c611273810c62f85bec06f7b0b521506e67840b0370a2f98f00ba7300580003017ce29c604bd80dec0718449ce0761150, 0x49c000183cdd21ae5b200e30c058c23a7496939fc8b83bce752700017277dcf24e0000c0c303501c6105f38a71818c25a4e702059ed39e1a1b01bf40977af2de6a4bd82eb9f39de02c0001824e17ce29c604b30c0d407184, 0x1a0e45f2000d54f861209f3080387924c70ee1c006aad7fad5b70be6fc93b55b99d76f41d006475cf4dd000017ce641a80e858f42003d30000c1e6bae001a4350c2bd53ad5273a00002f9ccb9f709a8754a4e6fc001f424e, 0x8583bc27b710d0000c209f09effc79068758ef91a37c0947742780013ee35c5b6a30813de13fb3fa1a033b646f904a162344080c9cbbfc81a3b8320ec6ccd9cc284f0000c1c6bf671c2dc31b900a260834c2c306e55dc06a, 0x71c2fa050f2d6b0482780006104cfe8f2d6a611d0c0d2a302432b9709f0b0080646e00400070d1e004008000060e29c58be13efd83336e7f8efca6151408f0dffeb53fa0001841371ae39fb3e4d6a6120694c2a2191cbb7b, 0xd5efc8350000602f9c60690d5040c186a0000c1c53ec0cac5a07b670000c1c6b8e0a0fdb543fcd6a1a4c142c76a60c352340000c027831064e382780006105827b8a7162f84fbf60cdad5b73fc77effd0204f0000c018b8c, 0xd4001fd9fd80613e034154680ca0c6b517c039b3bdb0d4c59fb3fc77f03dc220330692ded3c772aecc0c8b972213c0003082b0635a8be718e40c106a0a0d98770d37441a8000303050560c6b5752ed4353661dce885e8f1, 0x62c608353b83060400003082613dfd9fd0980405b8be01c18dc6409308e6e063bd62c60835183756ee35e051496dd1c1a890a200007184858f7dea06a77677dba24b512fd0350000602f9c538c0c82dc318510d30760d04c, 0x7167f43303481e040000510d019c263fe0680c8080100000c07938c715024b1eb481bad4340000602f80738c715024c204b2c7ad02640c77b094083163041a9ea983d78ecc2880006104c3404c0201445f0635e1025fe3bd, 0x298544f268fd28f5dcf9fe096f94288000669460304b0000c00838d71cf91fb0510cc1a5c542c09660dfeb680623be0a36bd6a544c20100000c1c6bf671cff1dfb890a027db7371298811b24261a0144000300a21a033810, 0x2c05fdff8ce6e01a833866858fc4761df7dc1a8003fb8380cddfb981e21a800016299a3cff9ce2a2eb5eb9de3be7f9f38680001440b1846ddad613b812cf058083a84a10575b89fd56e641881000005944ba87b804129184, 0x7ea3ac6742683e3bdc29de0960034f37ad1e131e83b63003bc000ef3c61a8000f0e1b08f4f38c13e1a87784b77ee60330bd7b8dc1448eb19cf8025800710f95448ef0003c34670d7acf6211e9e71827dc7364d3fa83473cc, 0x1d90b008000061a342880075c4b80b0510205334786a3fd009eb8683c4ea00800075c4b828816d210af5ab6f308f61cf868096ea0f1694842efc330698381a80068c1e1c374f38c13edf5c769fd4108c2586a6dede1e6369, 0x3be3c9ffb640a23b20683282419c26419700bc007800d4e6100714cd1e7f8263e70980035398401c3c9ff94cd1f0b1ef0670ca7f9f8419512bc0273e60a2001d712e13e610070f27fe531b237274e040262025e014606865, 0x13edddb86b1308038796a701e131ba8513bc1a007800308038a63d8d1fa9c083db29c534ff1ff7721a00018401c531b20f2d1e931f78510001947642c0980035398401c5334794dd57ac4a989f6ee03dd712e6e0040ef3d8, 0xdfcb1963001aab56963000dfca9960001aaa121530000d4a8951001a45b2151000e70758ef00033a106991d60003542a19c000b284c0d4001b23a03081334784c001aa9f0c2413e610070f2d30e1c0784c001aa9f0c24, 0x1e4603589821d90b0338ed3fa931280007f05804fa342fe0d1260006fe8111a000d54e9502000738ef9fd9e43fa002102023c800355370304001ce1517f05804f8eb1e458cb397f8583b4c0000d54dc4bf8001a41a5df967, 0x4041981a3be6f0001b518401c3c9ffe997d454c4feb13041a1b78002ca80125b6a0005950020000012900200001aa9d0184d1ef8753b6475c80349c05837a68ef2526d1ab500000060e15b4000060e19290002a2fe0b009f, 0x308038a66ba73f0904f8f28230b353e90856ffdb268f06cf65dfa025e019a03bbe6f0dc476c0d06205c0b80080e05df828949ef980b8003bcde9b93ed02e589bb0170000c1c137a0006100714c73e3c9ff8d2844f65dfbba, 0x2c403c006a3d7c53b5814d3be779d8b7d000e7351eb04a0dbcef6be3befe0b00eb7bcde8b3b7c001a45bd37a001ac425be709cde8000ce6dedbc0036a308038793ffd33ab35ee8f7d4f6cffb6f2ce589b7800d5405cb1000, 0x858789c19e20006100714c6c813833c197f63b41a3a5706001efbe70cefc0f128977cf98198d37307880037f6e4e08006a7308038a668f3fc7fdf3b72000dbc0780f0003380780f000da8c26acd7ad9347b7274e03c321ff, 0xd6259cb1386000339bf9622c4001ce3f82c027cb19821d7afb586a301e77cef3857bee09ba9e20cee020c84d70a001ce151d7da8cefeb03bce09fc16013e3acc06b13043b0f1385000339bf9e23c40035518401c3c9f0c24, 0x65ccfee239b001baf76b91000d29a6663720001c5df171c0033866f6c2e2c005e3dd7bb777ef1de60337a00c001bab766ee003bbc00800e08c95928006ff035c48003d47a71bb88000941beb6f70e0012836f6fa3bdfc385, 0xe0af60003d47aaf5c006aa17daadb76ae7a0f4c323d5000039ea000787a95e60006d4610073c30005460dbc20005474bbbb000595fbe96774000b2bf7d2aed8003a8758eb400200178eb0003a1308039d40002cae81d0800, 0xeb5db3ba776f09e63d77cac35f41612c2001f31612c2000b29612c2000793c62c2a65802ccaf8584000f0600c00003e67cefa00016555af9c0018401cf98000f061ac340039c7c8f94003f75baf900070766cf8000704, 0x7b1712ef3e02c39a321bef7e8fb9a0671c2cd49af65dcfcce1f7800ce39cda63f4001809ec325b88f800080cba0e6df6dfcbd59a321b1b7dd889a9327c3efbc005deb88cbb45dfc680fb8005e2bbcfb1f6800bf9805a0bec, 0x81a000b2c0c81800007184532e5a06000060e5831acc6015edcb000738f9df38007ccf9df38007c8f9d86d7e7ce0007830760e001f3409814000b2aa2812001ce3f5804001fbad27ea0000080cddee46e860264ae6efe5e9, 0x1a30cd99b000004066ef723743013257377f2f4e03bd4eb5db3ba776f09e63d77df00a053077cf0330d66881b7331241365ec9f006717e9055af65e7de0020a323d070540035a6b79ce0a000d01a05b14130018370d337, 0x7c9094dbc27bc6001fba0084d09c0018401c3c9ffad24d46a672c26001a30db9b70008013ac25000e721142300033a10c2200066e10c21000f2a0b41f842001003f783f07c002d24d46a67141f001a30d49a900080131416]
private def sub_c_0_1 : List Nat := [0xcc6c6b4a800e08c698d00071d9cf38e8ed2799dc868e00000777bef72388ae86930019c739b8e00203334390ddefbdc8dd0c077b59fc23d1b7a70d4136bd0574168e000e721162281ba34000cebc78880036a308038793ff, 0x631ac800695d64c6333eaf6957bb57800bdb81b54eafd640018cb1bcc7abc00667cccd258d663d520035034ece1aa00031cbcfa81a7670d4200331e65693a800031971cd25a5673d3e00332e96d3c0018d31bccda5800664, 0xce2d8739f04d2cc974fe66d42d45ab687e0a02b1ce46d74d1f7cdc4650f830ce16645af0006f5defae80032eb88cff1ce4668fae40038bd5f812f5eb26c3ad3395eccc8d318e667d5e00359318ccec65a65eed6800331e65, 0x6c3bab5e6b9bf9a840069ed2bc134b325d3f99b50b516ada1dc5eaf693bab38e73722d8778eb9de7af360616caecad955c4c32cdd9067bd7800190b22d078675d328df3b0000321e08c84006afdd4e4778ef3d2ba79c5b49, 0x1c1382b25ba1bab75eedddee2d8d6c0c7599385b47695713393e065bc2761800694d3337ec2001c318d6c0000c9750e07d2bc1332eb2638e3b333496959cf5e000d2ac9782696d3da7f3331cd42d45ab687d519c6f6df3, 0xbab7a1b0eea716d4806391693bc779ec37377f362dc4d8cd6b3dec766fa8400680d039edb16c70019670c6ba64fbe76300064b7f3827057c0cb70be0ae12d81afb21e17b131760e64fb140067b63ece742ec4001b0f22ec3, 0xd420040634dbd2cfd97355c77b0f1d5ccbf4d01a3b27bfb70362e18653b2191e17d9200382706d90002e95c0e0eca762800ca3941a3ec30019c33934ad80003326636b1af000325d2ba8703ebc635b03333f4d859caf75f4, 0x594aa6cf001a30aa15400080060ece0003046a0c1000fdf660d7183b2851d40182003868a3146003868f01ae35c003f7d99b340070d17fb3000200d95b2c0070d141b280070d1e03506a000d2799f5e6c0d1ce3b50358, 0x64781f6b000dd5b387998791861c0068c30e61c0070d1e63cc000f2da65af6a6d5000dfecced4001a307816b2d6000b2955da6003461552aa003868f01b8370006cd1a9b2ea0ed2001a30c718e00033b686d1000801356d0, 0xdb8001fb9e8db6001d412fdb40034612f25e0035549592a0034618b316000782fb5f6000676d8db2001b518401c3c9ffed0352fd76bed8000fdd006d7dae003462e337c9f6736d7001c347c0f8001c133365864395f4131b, 0x6ffb8370800dd45af69d99dc0000c200e1e5b7d46ccab32352cc800d5532a650002caa3546800308038794d9b4a39f6f800e1a3c0738e7001aaa6ccd9001b3f75495dbbb4ebbede001b3f75495db5b7369d15dba001d46db, 0x435bd400165529bb40021442b8df7580045c8b73a6e9000dfeccee8001c34780e51ca003436876c7b9c006f0de5b980039c79508abbee4dca001f36e3dc8000b2a99dc6003460f02f05e0003f758eb1c002002ca8e771000, 0x6aed1b0533566973305e186817747bc95dbbb4ebb8f7000e70a8de967fb9da968966ad2afa68add4bec72ece1f0cddfaea3d61af875ed1dd1ba514eeb465b4b768dcdea4787bcaddeea5c7f3981ee003553a6dee0025bcbb, 0x7237a59fef4dcdb9ef8dcc1eed25a8e74be7a2345328694d1306666682c72ee7041ee002f4b3fdcfba9c8ef4dcd99da968968d995aab581efa23053356697387b800be3b3cc5eea5f77a59fee7d9db347c0d466ed4b45689, 0x7e635c51f06a89b4d815a5e16a354f546b06b03860007eeb01600002caa794f0004005952470b0003c181302000fcc51c1fe0c001000a31460014bedd31d37f7280040095f6e8007eeb0d4b80066fba86a6cd5f7b3f72e1a, 0xda8c200e1e4fff87b3fda06a5fade9dafc40005c4bacc9b87800308038794caddb33ecf0e5e1c003554cf99e003460f02d05a0004801402fc003f740028050000e1a2fc504df140001b518401c3c9ffeea842fd768337, 0xd7ba3f53a0941581f88800d54f86120710e2002f4b18d6599daab19bcb7d1a63720017a773b6a308038793ffd32fa8a989fd59af5b268fd4ec61a8e07be7a23453191f8d25aab44dee5ff0481066477cef60c6e4d0688810, 0x11183a0788930f0630b01ca48c8f5489763710d4b70f000386923246001000b0160003868b0160001fb8c618c003868c618c003554498920035544688c003756ce1e83e3694bb1b886a5bf130008a514667e24000c26ac, 0x634d56fa5cf6a5a21a5689464d1b05334c178c1a031fc958b775f130f0fcc6b8a31ffc1884f1589264d0217f9060ab67ccf0540034619332600100714e2a001fb8dc1862a2a2714001c34540a8001c34618c3001c347f8ff, 0x308038d48f27fefd772f0c843b619bee017fb3cb470ee21036f1eac6c83d24618802199d8ce076e40a808000e08da838de967fb9f7500c308038793ff843c4753eacd7ba3ef1f127eafa8a989f6c86a768337631acb4f667, 0xf03dc080006ff3647b8002caac43c0006ff67815000739ba97db37c35b3b668f81a8fd4c5ecfdbc3c8d4ed131db53116e1dc538963810cc998dac010000e70c76d97ebb47690dc2f03dc0801000033808010000dab756d0, 0x1aa9c1b83000dfe67ccf000613566bdd1e53b5394d3fc7fddcccf001baee62b1000fe0b00590447f5020007386a5faed1da4373750d4d9f088c76d530fa876b010054001ce3371f063b754221e5b3f670d4db2040156ed, 0xd7dac351ca7b06ac4079632ce5fcb10fc3d573c078002a3a8f583b901e77b5f1df562fe0b009f304de87d9e9b9c03c00151d47afb582b17f05804f8f299e534a737d7b6603589821f63b2e742c3d2e0ddcbb9000dfdc1b83, 0x13e3ac796b12feee469167300135cc4112c4e25b78d01a2df5da9ceb3cb3646b47b13b7ae629ab9c3f8c8b92322000a88fcc0e3ecc8b92dbc000a8e37b9ea687e5ccb3c001bfc11822001bfbd9772001ce1517f05804f8eb, 0x99edf5ed8ec1db0b2678002a2fe0b009f2c6608790d009ce0ecf692859b8076034712dbe0cb97536df433637b9eed20d0fd39c34d67d8891cd1f898006ff04b700006ffa4b49000d55a4b49000d2212ecf000738545fc160, 0xe70a8bf82c027c079912c660875ebed603cb51ccf4680d0fe8660ceefe160ec024e25b7d9ed24a6dbe9fec6f73dda41a39c34d67b9391c4c8c8347a4733c0037f024048006aa024048001517f05804f9633043cb89b85, 0x67ec14c8ccfa46001bfda099e000b2a9560a00078305322001ce1517f05804f8ebd603cb5180fda7b8a711912c660a67dcc1f781ee70fc4680d0fe8660ceefe160ec024dbecf37d3fced20d1ce1a6b3dc9c8e320d1ec400f, 0xe36001fbac9592003668d4d9750f8d0002caa815000040059524a49001c6265305e32000c200e1e5c5ed00d4e30003554d2e2e00146ecfe262fd8290d9b3c580070d21a4340018401c3ca6edaa1cfc4c006aa9bb374000f2, 0xda3b48d4ece66e0400633f32348f8b71b16bc600020016a2d40070d16a2d40037f9b3c5800716323b4b8c28dd9fc645fcea21bb8a6ccd9000800b2a35e320038bcca60bc6000716e31c6524aa060bc6f8b000d9bc6ac1ac9, 0xd002644c800d5513e278004608c7427200010810da1b000dff8ff1f000613566bdd1fa9f75ab1e39c7b8ee07632c832d71f001c718c71dcb2c7f8f000d01a0716b62e3a00332663c42d638e000739ba86a6cf84463b6abf5, 0xc2fc1d9f080d9113c7d0f8979c7c400007386a7750d4d9f088c76d5d9cfd768ed21b90c4c3bf82c027c75ecd68e165021fd01e0cdcc71813362426bb930567869f18001a8f586becc9c49fc16013fc7f2c0fa97686f9044f, 0xe20d1f85059409c20fe80fd900cdcc09966e0400633f32348f8b71b16a03c0039cba599b32422653b036ccbcbd3b9da968ad12d459a60bc49739a0372bb9c40000cee212f00039cd47ac35f664e24fe0b009f1d7bab6760a, 0x84463b6aece7ebb47690dc86261dfc16013e3ac796cdcc99981500f243bdd1a17f0687f4330670b2efe165c0025c42c460a04603c0071801f700078007386a7750d4d9f088c76d5d9cfd768ed21b90c4c3bf82c03af66880, 0xa46efdcc05a1ed706e9b291ec000a8bf82c027f5f0f2d460cc691fdd62608330678583b00936fa9c77c4cbf1a4600067289132001ce3f82c027c75b470b2810fe8337303dac484d773678c10d3100001ce151353ba86a6cf, 0x31db54c3f04d42c6808665caec7190e07d06c880800073854768bf51003db826956343d332f106382000039c7ea6a768d89845732e7327be779ec432f0197f19ff10000e72f8b8bb11624000cedaf6200039c1d6fe2e95c0, 0x203d8fe83377e1692644eccb98f89716630c72e62b1b137765bea043e88326b28695830078002a381f880fce2c0004fb5811d13a27000d5513a27000738fe0b00eb0cc165dfd231ec001ce1a97ebb47690dcdd435367c22, 0xa9e3d80039c2a2fe0b009f1d7ac0796a33fa199df8d2a47ac4c13470cf0b0760126df679be9fe769068e70d391c1f40f039b0a2000039c352fd768ed21b9ba86a6cf84463b6a9877f058075ebed61a8f676cdd970c407880, 0xb9962593bf4db32f2f4d68bbacbc08000d10d11b1e77cecc8f826c8bcd74ae0707653774006e7bf95a00039c7f0582116d11d6fd419a4c77fc598e6c81ecd1ee007de0f53c003f82c0198795c10fa1576a6e2a995a01c899, 0x7f058019b9877fa8f586bee2573158d8996ed2aa7b27c3182d0fef5bb83e1a3e581ec3e87b0007e99d36cd4f000e70079a97ebb47690dcdd435367c2231db54c3eced9bb2c0808049953f8b665cced630d40dc4904f2cb1f, 0x9c523967980000e70a8e4d7f05804f8ebd7dbdcc10fc772348b3980b9e134f23bf2c4dbcf52cd0cc34068b7da64ed7821cedbc3400037fe239340039c2a399732666d97b37756ce7ea6a768ed21b8352116d5100930908eb, 0x1e5b537154c7f05804f8ebd7dac3518d01f781c7e2342fe0d0b19fd0cc19ddfc2c1d8049b7d9e3bedf4ff3f17690684c9ce1a6601c9812000738febf82c03cb03dce321539a3859301b50b5c8e862b3c3ed8530000369ee2, 0xdaa61c07810cc999815080499c5809318b12d25a5674ce762007800739ba8c76cbd9bb39faecf353b47690dc1a908b6a80f0200a84024ce2c3adfc160066efcc3e64cca3d809055c1585da3b3eba5869a6b72024001ce151, 0x1a3099933000f98c0187000800b295430000125a902a88d675954000ea0680f60002a3714a71a0001001d1150001d402a100001001d3054001000a8024000b2c05020001ce6cf7ebbab676cdd96350d4ed184463b690dc, 0x1e281d6c0a46a04372697836f31ebb0772c03c0039c7ea6a7688a0140001ce3f5d9bbab6780f8148d5e56e4b0603c0039c2a2fd7756ced9a351d6c0a021a5e0dbcc7aec1f695780242007b187da664253a35000ea099990, 0xd18564ac8007504bec40007ee128e892f39e7966f12f00108a47cbab0a001d41369740034613626c0035548f91e001ea422844003554ba844001f3235520000b2a9046a000500121b9b48618007ee30c50000738547753f5, 0x7873ca7900040097d2f80018603f756ced9bb2c6a5c4521b53699902d708a8a9ec1012eb6d4dfda8001d41ec3d8001fb9ec3d800007dc452030f756ce1a961647edcb11678b84baa2db500068c1e05c0b80002ca566cf000, 0x75a0434bc1b798f5f6a3cadc8c036f577d9fa5c00151738eb408697836f31eb80fd9bb2c6a6ea795b9180577a80a438780c73697e791a532e5f6815435a3b78003f75a2b440068c1e05f4be800d1865ccb800d18694d2800, 0xd2e3c807ecdd96353753ca82c66f6a6de9bdc3f6780c736bf667b05492a82a1d835a3c44000f05fabf4006cd1a9b2ea06de0003392bed40008012ba57000fdd61a574ae000c72c39bcb0c000ce82d05800151739b346a6ea, 0xcd7c6f3334acdd9d1aa6a0e3e001ac665d40d5b36f1b001a30df1be0008012da5b000bf52fad1a87c60000cedcbc580037f9a9350006aa9a93500037f19c9a9350004009a93500025c6100714cd210ad3523e9a89a80039c, 0xd1179f5950366184da1b41bb9c8c0060de3faf2e2325e44c75ac6656a3a234566dd40d3b25dd3bccd05a1613b80ccb91000ccdc85a964bcdda2b44b5168199705b4c66974af2e0a685c880034a6a59bb90800d79a1f436e7, 0xe739160de3fafb51a506de77f581de704df75e5c464afe0b00eb1e5c8f33352d15a25a8b63ccb795a664fbd0c6681a6065f5b309306680d16165dcc14c217f1fd77e0cd7f000c1baf2e232563ad61abe65d13799a8b4e, 0xbe7f60c83354a13569d97b2e003554508a00010016548a914004eca845e39280019dc63920006d46100727d37cc238c0006d4610070f27fe6394bedd9c0c20002004fa9f40016b9d5c60062fb4b73b2a156a37cbf963afe, 0x8991430987465172ecb800d5513226000739afb51a506de77f581de7043c9c4bf82c0d4b456896a2d8f32de56997a18cd97bb8a85a058ac16bbd65c1a7bcde834d9700193f5f6a34a0dbcefeb03bce09fc16013e81228095, 0xaef65d64aa0af4644bed679c297ecb8007397138b6bed46941b79dfd60779c137dc1ac5f5e18e64afe0b009fdd403163f24e3fc8b92a454b62c2bcd672f165f33e666a2c75ac357d11a2b645e669d9d2f3eb2a0fb1502343, 0xb2e00164b054d15ea7097de50001002684d0001ce6eada7b8b6a2c7ddbc93930e5af3c9c0037f9b7c98006aa9b736c002002ca564ac8002b28fa75159000e7007f11c1b7118be9731c30f756ced9bb2c6a26a9a967b8b2fe, 0x1e4e2794a46cd79c395667cccd45a766de56001a966ed17b09a8e65e54001bfda7e5200067285e500010028550a002a1ce12fbc9c0039cd2e03f88dc431c30f66ecb1a9baacbed3dc5b50acf27018b2582f28af46457ed67, 0x6de3c9c4a461632b7958002a3afb51a506de77f581de7043c9c4ebc64b5ab95b8b3b291858cad3b96c796666d80d298cb61bab7a3969d900174af2b43e5a0018eb5869f997546b2bcd79dab72c001080671d93b20012836f, 0xd46941b79dfd60779c137d64afe0b009f1d7b01a5361ce774af2ea045ad52f4319b627739583dd62609bab7a3c45e9c03085cc5e8000ce610c200039cd47af92836f3befe0b00eb77258cb396212e0f569c7f07a000a8a50, 0xbb8c45a0e130a600383b2a66379588800d7da8d2836f3bfac0ef3827f05804f8f289814e3b37a8590458881b3fb0675883309b0a429800739afb51a506de77f581de704df5fc1601d659dbab7a8fce016ab7a000e71c5ebe, 0xb6393c7a28b9544e4f73ab3b8000a8e74c9d9b5a56676a36c47a28b9544e0f6baa3b80035f6a34a0dbcefeb03bce0b06dc462faf192bf82c0e2cbd667cccd258eb4fe599cf38ec8bcd74ed8a2e6ac77345de7e5614c435c0, 0xace764298005f6bf6c09d9001a5c07f11b8863b65959b2fafb51a506de77f581de7043c9c4e0d62faf3890c3dd5b3b668d49d45c0d2ed2acf3857ef2816a764299dccd79c395667cccd39a8e6d0a6000a89dc69399f90b4a, 0xd47ac12836f3bc7731b9343d2ea8ee000d47af92836f3be7a89abab3b80034b80fe23710c70c3d9bb2c6a6eada65642980c58fbb792726160396a1053001bab69e9701fc46e218ed9bb2c6a2c960bc9d344ea0a65c163eed, 0x6421e3181b000545fc16013f9d1a56676a2482f39827480900dc56036001bfba4748003553a4748000a88f24a0e2706ebccab84b2734964f99f081215488d1d50009512dd45d073db84988b7a0019572722064f84188800, 0x6f400119a32d160c80039c2a2772e2716dd5b3a6a37cd7da8d2836f3bfac0ef3826fa3c9c4e0d62faf38918e64afe0b009fd9bb2c062c7327c938ff226f43d283baa037a81a4b55ccfa21a5352242d0327de84685feee01c, 0x9d90a733ec0388b9ddabaa000545ce38b7f05804f92069260b38bb95cb0a4004203ee7dc0039c2a2941b7b17d782b78b18e7f05804feeaa0d6b8c9b7a2f46cf33e66240609d2090049171d5000d79cab33e666a2d6336ea8, 0x45cd37085dce56cc1024ecc33130e135da158581c204000df332e672f4fd2d72c82f4003752c7e4918c00151739c59be6bed46941b79dfd60779c137d62faf38918edd5b3b66ecb1a87b65b8f4b620c9d52c76f4e2cfbf2b, 0xb6259d48c11036001ce612cab7138b6bed46941b79dfd60779c160d62faf231b8b2f4811a4db1ba8c60bd000739ac35f6a30657138b2506de77cef3826fb8358bebc31cc95fc16013ee2cbd351693a2ef3e73ce2d49a0b18, 0xa7b78b581b000fdd61853000e734bb7cb2fafb51a506de77f581de7043c9c480fe23836e231731c3adfc0c3dd5b3b66ecb1a814d354d4b3c564b5d673b806d64aa032e64793f2816aeab0917ac9cb228319332ade9baced, 0x3bce09be8f2713af3895c464bc8f33352d15a25a8a326c7996f2b4cce97a0fab19b59bad3032fad9849831ed8232dd5e11e95a810001652b87700068c2b8570003f75c6654002d14bfc9cbd00073803f88dc4d2fb2f7501b, 0x1c3488110001c3482104000f9b5d8c3001aa9b481b000e73750d4d97b376700f187a5f88dc4c1a6398b81bdc49aa6a59ee2cbf8bd00c4b7c967617818c654c99dcad48116380f0005479160de3edf35f6a34a0dbcefeb0, 0x7508710e0007a8da5b4800d552d9b48000020308211040912c40c4d58639d642e35fc0005a8cc1d552d71800e1a3c0750ea000fdc660cc001c34660cc000fdc64ac8001c34648c900080059ac3001c34598b30005448f204, 0xd56e65db3ba776f09e63d7186c1f5b08d0f8bf9c13aa8fe696411977e7409b49e55fc001d41e53ca001fb9e53ca001d414890400346148290001d546332f1fc006aa90518c006aa916ea80000f2d1b3f6d5166d2871c1000, 0x84303645de396d084004b6d432d800602c097af5a4b6001b40c200e3523c9ffbf5dcacde4596bda7665f98a3a88c0ad2f0b51aa7aa358358122c006d0308038d48f27fefd772b37e0d3664580001f0080080c17c06dd6c0a, 0x688d531d60abd37f34580f65acb2e6637c17861ad35fd02cdd7f0f24a1084d4c8b7124426cee17492015e4cf5fc00079168d9f3b6678ea99e001bff179da000a892b9b20006770c9160006737f8430840018401c3c9ff801, 0xddee457f00000365f6180c65da871db40b33a2da3e93d2e00329e51683a4c005d2b80caecc80080508f723ad814ed9dd3bb784f31ebb0772d65c005ccc48c9e10800d1ce380080cd27a8750667d79809ac6c0d9374af2b47, 0x15b0d8f6c9da5af1a56a8c91a39ad6e5d0bb2400414673862dfb27dca001c5e6b6f5b480063bcc2ce32ee8ed51b2400697d16d49a0e3cd50001a8b40c77a5c0067bd8ec7b47000002031c768e5fd086cbb2ebd37f34bdd0, 0xbcad32f4319a0698197cefc246a0e6b7576a140e68006ffc5f8b800308038794dbb4e3738b8006ff68ad1000739c30c700fdd5c5a760a0327203888000249a93500019db7786000002bf992e02723bbf32e677e803197597, 0x5d6bac0039cdd5b8851c164d4a5f8618e64a3c807a5be226a6cf170c1b352d13171405ad7dd4d58e318caf173b87348872339a002811a590dc8c0060dd78941b7b7dd47ac0ef37c3fcfe38ff22e47999a968ad12d45b1e65, 0x6f87f8e22e776ab9c006bc64a3c9283896f59ad6dd8d5177e9736666959cf376a06a8b6c0066b63bc6efdae6000deb35ebc6f8b99a5667692b6f36adb000e712836f6fbac351b7c3fd9cb39ae6d40ed56f9ce768b98003f7, 0xd0ac7a14800640ce5addd55b6001ce59e14160f5e4e14a0dbdbeeb0d46df0ff0f27133bea6adb7166cd6cd8d51740d73ec0ce599d9434985386738f116b6d77401b300068886c90e22003461a2344001ce2506dedf7586a3, 0x4bee4777ef1de7b8851c164d4a5f8618e1e46a6cf17034b8366a5a29c25ad75ac9367cb9c5e6b6f46cc0039cdd50594b98e4a0dbdbeeb0d46df0ff25cc2140f956f9e3baeb970005b70a58ff25e540019c35aba9c9400684, 0x731049d2811022000331837e3cbc0038bd78c9796666d80d298cb61bd175796f2c000694cbceae5c001ce70cdd4f28cd85339a001ce297e1863807eeadc428e0b26a39a0312f9b3e2c28168c809c265cd9800739ba8e680c, 0x9ab960d5520cc265f83af7010480039c2a2e2d2836f6fba8f5f1df7f05804feb06f87f8758f2d80d29b0e73ba48b795cec07a71173eb170a13a85692aa20444cc12000dfc08811001aa808811000ec397bbe8320ccb23bf, 0x63ad6daeec8bcd7fb3cec56877f80037cd7dac3519edc24c4798000dd4e4777ef1de6033086f9e55aeb8ef2f000e735e3254a0dbdbeea3d60779be1fe7f05835f38be5942419412ccf999a4b1d69f9cf38a2ee573b0e150a, 0xd78030c7297e19387943254a0dbdbeeb0d46df0ff6be6f542735f2fdd7cc257a094157fb5034964ed6333e18b9bb02f935fbcb85d94f31000c65a55f2bd1a81aa5f2001835bd66bd78c973a671cdad2994667ccd84f0cb56, 0x186394bf0c367cba708b5493ca1c8eefde3bcd92a506dedf7586a36f87fb5f00f9d5c58cdbf51418375e4126f5cc684e6be5e40374f30962825055fed40d2593b58ccfb1ae6ec0be4d7ef2e176530480039cdd4e4777e0d, 0x6f5cbf97800739ba80618e52fc3270f28723bbf78ef364a941b7b7dd61a8dbe1fea13a3ae6e4fce59cf3735ae5bb1aff349e5e00331e646977f8006ea723bbf78ef3018d6e14b5ace2e432d619d74ca37cdcd000e70a8eea, 0x649c86422e695caf33d4d692d456ce71bcf51d72af3773066166b10ce3200039ca83af1fc16013edf075eb01e5a8f3967345ad2733b52e577a2a6ad95cf51e432f41910b0c1167190001ce6ea0186394bf0c9c3ca1c8eef, 0x9c2fcccb8535e8001ce6ea018e47779b339aa5f8618e1e403f974e1e51048d4d9e2e1836d10d79a82806438bcd6de97a000739c314bd41dd4e4777ebc01863a708b5493ca12836f6fbac351b7c3fcfe0b06be1e5cbf96509, 0xd47ac0ef6be3befe0b009f6f87f8758f2ce59cdb0a2dba5cac1eeb1304dd5c292509d21a85692386b9c08d511320f4001a5e5d2000972e00033b98f32000da8c200eda06a675731000e737500c3667354bf0c31cbd13426a, 0x9c3ca1340b58245c36972f191cb28483207a8b9a572bccf999a4b4f63b9c6e9d525cb429dc9ced62ed44b2d507d1f81e8004a0dbdbeea3d60779be1fe7f0582831c2a141360d5520cc265f83af7015480039c2a2941b7b7d, 0xd78941b7b7dd61a8dbe1fe1e4e256c9f7b1aaa2558b19deb9f606676939c5729c2a14320002002ca8f81f000739ba806391dde6cce6a97e1863992a506dedf751eb03bcdf0ff3f82c1af807af4da6c176a7327e78375e72e, 0x9a1420c943d621677042e0380a0006b0d46df0ff3f82c0941dcc19d6219ca18002a250f966bc64a941b7b7dd61a8dbe1fe7f0581b09c2d819ca8566609ac760d5d30cc168fea4c24d2ae2082805000210143286000a8b9c, 0xc1a5c35e6d2050deb470c8604c79469c2050001bfda53840006434ace8d25ad65919000333e5a692d6f3a0c8001af2c1b254a0dbdbeeb0d46df0ff3f82c03cb965053a832282028ba579738ea069399da56c06a8712f43b5, 0xe4cfcc72c80e525c0e20007380f8090283667378618e1e403f7526a7e63fc6b853b4464cb8483388001ce3f5353b478b03d000e70d99cd52fc30c70f201fba9c8eef0180f575ac95a214ea66d32d665f6881207c9a2c1da2, 0x50710fb9cd1e4b65638c60a68f8b5d9e2e1688298003880a0d99cd1e5ba9842451608facf7175f65c2d12d9000e70c700fe2d20c5023e0003c8c99dc2f0566757292e07dc0039c0506ccc70f201fba80903e389b4f76ed4, 0x3397a2f4000da8c200ee625651f1781cb41a6d9c9220b657a000d18724e480058fbb769f2260ab2573ae700033973ae7000dab9895947c3956ccdb220b9c006aa9b8b640018401c3cad3d813228f80039cdd463b861b3, 0xe3e283586bed47ba75e3256f87f9fc1604a03af9591ee2232340e8034ed720952377ee6297066227066ca04d2260035e33aba6c773334a6a59333c33b824002e95e534e44a439a7001080a594b000b1f76ed360ab257a2f4, 0x595d0184d1fa9f5ea30463a14a58007386cce6e0d62fba8c770c52e0a369ed45e9c7f5e2506deb1c796ed2b271275170e525e18426f1cbc9973bf371203cdb14b226a58d38c84f668a7a9130018b78eb1e34e001ce151, 0x6ea4acf1176d11995aa8eb000dfcba975001aa8c200e1e4ffdf0c2413fa9deceadd3034978371d32ff0b386685805c769ff7b67785cbf06eca24bbba9ccc5d4ba800d47ac35f317d79c486431e21a6da5da30001a44a59b6, 0x22384375a301d7c4740e802efa22f2b51256b2c66b5ccb3a270918267abbc6959419a001ce0f26c6d5576e89ccba80a192bbcf0b179977000cbd98637256001ce151d47ac12836f3bdaf8efbf82c027dbe1fe1d65d758982, 0x6a399733b4c6337a089800c96d01a0e551d6000a8b9c3886cce6e0d62faf014297e1863992bf82c027d2836f6f9afb580f2d4603f756d3ddbb50accea7e6b1d73970e52bec72978acfc99840a04df5bd7a71f22721a8311e, 0x52f5e0668001e0be4298007380a01e85332bc90140007380a0d99cd52fc30c73254a0dbdbeeb0d46df0ff6eac1ac5f5e1c43ee14f698cdda8b1d73af4a0fc7c89b636aba2732eb21d6d4af3e6669cc76f3053001a22f28eb, 0xc04e4777e67d79b0332ec26b1b25fa00ad878eb2431e68f916e034d65385dafb5cc31a159c9a764e5def2355d2f9f0d9800d519acbb8008040a1d6c0a76cee9ddbc2798f5d838cd226001ce0cd19a001f30cd19a0011a853, 0xd0a9ec007284de9bc0023539338537800738bad1a8007d27de0b19b4607dc0039cda88c0003e9388eb77229076cee9ddbc2798f5d80053aee7dc0039c52e710000015fcc9701391ddfb248980a366c7b0d1b30000057f325, 0xd60fe35f2506f86381470c452581b79fe0158ef1d6483be779beb1e4dfb4916a7bd1daa3280865d67b682938272ec5758007f0581fa29659623c4beb15d600348acb5960001847359600348a8952c00018472512001ad6e5, 0xd81995fa358c24cb30bb5fcb2c7b2aa7b64e69d7f000cb3961afaf9000eb5db3ba776f09e63d746aaed77d7a5e8000783155de001f32bb576000b2abb57600000b25c04e4777e673667df06ebcd81997613587e8710066a3, 0xa46000a8eb3a14000a88b88e6001e1bb2764001d44728e4003563153090a9d60106dcda81ac1bd4af575db6c6cd04a39000d5504a0900001ce51ce952824003556a26dc0035536e62a00192e02002e4777e673667df06ebc, 0x786eced280075aed9dd3bb17cdaf52019b280000dbad76cee9ddbc2798f5c61eb617ce640b36c6cd1c8a93b27791ccf1bdbd36f8cc0d0ad3948d01c1ed3aede0e52e2c9531b3d52000f995ed4c00100de2201a5c001ce2f0, 0x732059d96c98e62f5ede9b7c66068569ca4634e0f69d76f07297164a98d9f6a000d54e5364800b28eb5db3ba776f09e6016b4b915d9819177a6df169ca47a76023c4a99acc0000e308da81ae457662e5d9800d54e5722800, 0x4c7169110007a930f97000d5530e618002a22e79580075aed9dd3bb784f305f39902cf6f4dd0ad38f7b4ef177895339100078b01101f17000ea009813001a3009813000f0dfcee500006dd6bb6774eede13cc7ae30f5b0be, 0x17cff9efa2f6f61285e405d44051e224f2c8dcc0a0003c2541b9a2f00154b6a3ad76cee9dd9b9b282f9cc81b784f31eb8c3d6c23755ec045e888a937417478db9ee5027c8b95a76dee49f9738b1271044261064f8dc3e19d, 0x64f8dc8487c89648400151212424001512421940000e308059e33c557b00de252e5e0052058370000c05f38c714059fd06401c611c098606a2ddd339502860432bcd74ee35258b806efc9fb0140000c0c300e73ce54c2381, 0x174708327c6e1f0cea638b4dec0001b75aed9dd3bb784f31eb8c3d6c2f9cceab109747081bf64f8df0c07c33ad699e881d0319cc59a390723f671810006e446865242212e8e1064f8dc8487c33b0c8908008686aae8e10, 0xd56e65d6bb6774eec0dbc2798f5c61eb6aa5b5090ef7b282e85eb73dca04c15f220260000dbad76cee9ddbc2798f5c61eb73722f9cceb611baaf6072b4edbdc93b7b1086aa2e23f4d793e6d38b0565761a82b000f981582b, 0x544c0981001aa88b11774c604002ebaa400592e02723bbcd99f7c1baf3338be73206dd6bb6774eede13cc7ae30f5b08dd57b0332ec27e86e76a22206e4877b92730204dba1c335d0d41589371604c006aa9320ac000be, 0x388004060a0024370880cda82a80d74a639e7ed0e57aa62bf511000750844fd80075073ce78007ee7ece78007506b8d700040073cd70005d754b59d94002c9701391ddf99f329b33ef8375e6c2026462e95dc69a60727813, 0x3ef8299663701e06dd6bb6774eede13cc7ae30c5f399d569acdf9c3ba31a0421c300006dd6bb6774eede13cc7ae30f5b0be733aac009f705720dc598b126d6a1a9a71021f0cec674d600007bad76cee9ddbc2798f5c29a90, 0x3667df06ebccceeb5db3ba7766e45f399036f09e63d7187ad846eab521b0332b587e871006013c7582807b2cc3088890ef724e70cd5138b3c5c0d2dd1948334dfeda35cb46434e116a04c00325c04005c8eefc74889afe58, 0xd1626c003ad76cee9ddb25c04cb193e1734f72dafb24cb30a4e19c64aa9ac003c3a02954002004aa70c001652be57c0068c2be57c0015124a494006b024e49c003d424249c006aa73a484002ebaa5acf6a00164b809c8eef]
private def sub_c_0_2 : List Nat := [0x13695745de8cfe62cbdb819b30c2a586f590e34fdc3fa2a35dca8007a8e29c6800d5531dc5000750511c0800d18510a2000d183c0bd97b000f984d89b001afd8aa4d742eb00836e6d40d60dea57abaef5b0bed57ab84d89c, 0xdb94576d1aee4ee740000164b809c8eef3667df0680c388bad483ad76cee9ddbc2798f5c29af4da4bf809927d6606c61eb617ce6733ebcd81997613587e95e982a492bf50f8d1ae4d78df0c35f6b5960d3e8e63c70c3e352, 0xdb8640544de7ec001d40a81500018f1c4520eb5db3ba776f09e63d70a6bd36d3a6316f35d0ca61f0fc8003a83b6f34002003b676c0031e49a62dd30007cc935268006d493680ba1586934006aa944e8400001018c1524d77, 0x73a5f4756b317daadcc8935e806dd6bb6774eede13cc7ae30c0b7277ecf352fd407e702d03c991f13364315d37eef41bd8bda8189b3443282188003d48d1264006aa97f1a0003a840e81c0051594db4c7c38d92ae0605800, 0x24bacdac6bcd80be58f0be732059caafd1d45f5cebf20c46bb65ccd94d218aebcd3f6ef6c5a4d4d742985b7a2f728b0c53c552addafa2ab50f458b062000f995bab7000f9954aa9000594af4a2001a30af15e000004062fd, 0x774eede13cc7ae30e8c15f49ae05c68f8967218dfed46d8d98a0ab7000004060cc39eb26bbed3dc4c166f6de35d29935800002c9701391ddf99733bf43667df0680c388bad483ad76cee9ddbc2798f5c29af4da4bf809927, 0xf6f4dd0ad38f034eab2b0986193979000eb5db3ba776f09e60be7326fcaebb277b428bcbc0ad891cae800d66c785f6ab73224c0dbad76cee9ddbc2798f5c61a4d90c6fcdeed4d1cdb1b309b28310ca0800d6606dd6bb6, 0x4d6bf4b58cc39eb25c8eefccb99dfa1b33ef8357a6d25fc04c93925d79accdcb58d80be58f0bed56e644981b187ad84681656e6b903cde71bb887c0e728257e904cd2ba5e639ee57649d9bd88422c6aa1a8130005448b116, 0x2bee9809800db4eb5db3ba776f09e63d70a6a41f95182fa50400001018bac311cf592c97013ad76cee9ddbc2798f5c29a903889acb5afd02697d24cdea306b80980000203192e02388bad483ad76cee9ddbc2798f5c29862, 0x520eb5db3ba776f09e63d70a6bd3696c2c9ede93de8e2ba0035f0620c4001ea0620c40035539e0c400000b25c04e4777e65ccefd0d99f7c1ad635e6c05f2030e22eb520eb5db3ba776f09e63d70a6bd0311cf19804ca0a49, 0x41f23f0c414347a3b64cd9224001f32b037a0035f18b316001ea3da316000afa4963c711483ad76cee9ddbc2798f5c29af4316e992a8ea19870ea1979000c9701001723bbf32e677e86ccfbe0d6b1af3602f963c030e22eb, 0x8be26f475b16b491c73618a7e83c590002a2398730002a30012380048e2c9f18b200054458a47000004061c4520eb5db3ba776f09e63d70a6bd1c8eefccb99dfa1f7c1ad635e6c05f2c7992de56a99ff45dd2da529667112, 0xc1ad635e6c05f25e4afa4960a575a6de56a804c31065316c78e229075aed9dd3bb784f31eb8535e9b497f0bed56e6449816d84e76708d72d6bf4d76cb38728d2a97b944e06a5ac871b354deaa922449764c7237f418638b2, 0x776f09e63d70a6bd18f15d69b795aa67f02618832ed25fc2f9cc81b187ad846ec216433135a4d1ae5adc0b8d18e69d93e37c301f2191b977868e4790d21f920590002a24a46380000203192e025d6e4777e65ccefd0d99f7, 0x723bbf32e677e86ccfbe0d6b1af3602f95d6eb5db3ba776f09e63d70a6a40e200c60a924af97916473cfdb9d9c235cd76cb9462c800001018c97012eb723bbf32e677e86ccfbe0d6b1af3602f92f257d249c4520eb5db3ba, 0x3ee73cfda1daf50887522249b921c090f93243c0031e002030e229075aed9dd3bb784f31eb8535e83986624d74c5ee513814d74817e8e6000711483ad76cee9ddbc2798f5c29af4af43a9d34e135db2e530e600000592e02, 0x798f5c29af4723bbf32e677e86ccfbe0d6b1af3602f963c575a6de56a99ff458130c462f692fed84398e79fb43a43ebd3f314635ea01aea626472427b34ec9c84e371cc0018f001018711483ad76cee9ddbc2798f5c29af4, 0x2cd60e21ae40ee347c2c31ceb20639a7d1cc9c4de37c310c03e35f0df1e939a72aa8f6e91912a14c2eb35bb62cc4df856d5001bc0039c5be448003f31afb3aa04a635c43c000b200203192e02388bad483ad76cee9ddbc2, 0x18399e6a5f16a43dc8eefccb99dfa1b33ef835ac6bcd80be4a0af463c575a6de56a99ff615e802618b690be73206c61eb611a9aebd06f94d02f6f6dc0de00192b4dbcb8098f01b75aed9dd3bb784f31eb8c3d6c14c5f399, 0x36b8de1907c0260005900164b809c8eefccb99dfa1b33ef835ac6bcd80be575bad76cee9ddbc2798f5c29a90388030733cd4be2d4a086f2d6bf6bd5185926ba6f06f00000592e02388bad483ad76cee9ddbc2798f5c298b2, 0x7201bc001b300203192e0272271377e65ccefd0fbe0dd78d63602eb17c06dd6a90732ed9dd3bb784f31eb8c30a7ad846af4da4be58f0130c4194aeb4dbcad533f8b20df208cb97daf5460666da40e9adc68d718e69f47327, 0x28200000dc4dc803c0632e6d24107310f9912e8406cfe324a4948007873b8948007a843c87800d552c8878002a244473000d42d51a95e5cc8e41a5e7216400333e65d4204c0080c367711975fcbbce3b1dbee6a8d06f2e48, 0x65cfa4a09796d24a47359e2ba5a3679a6252002bb9e5d9ada68c0ea34c001d6bb6774eec07eda35c81cbcb8d754434d315d2f2001d6bb6774eec5a8e69e4574d3179001aaa4295d000004065c465c924afaa0253b68d74f2, 0x99ea80949411b84a40037f282504006aa9985040037fb344a400001019711973ad76cee9ddbc2798f5d80129438f34fdc8221fb68d74f221e0000790f220371d55312d043c00001b88eb5db3ba776f09e63d7601b900780c, 0x6b0c9f602f965b85db027b21fa8f582506f866db79fe6fa4a681ac0a1e5ecd15b728235c094800de001ce028dd5c3c0639bb8866e0b3ca01f3885015d5405078cecf9d4504006ea99f3aa407192093b4ae8001e403cb46cf, 0xd65ad2ff664ce57b18e34ccce4a40000cb897599738bd5f80b019297dba574b665d40c7339e666944a400602bd57b7036a0d52c6c94800026004061b3b88cbafe3e9bad779c7391ddf99733bf40de03c593eecab90f05ebc, 0x1dae941a3be7f68080b8007c30904f817d5adc1bb98401c66cdb94cd1fa9c288683bcda1312759c61440042413e610070f27fe531b219b36fa3f58b8f6e3a634c96785805c769ff7b6949312759c605c0012964b80b025eb, 0xb8905828941cbb9a321b527dc574000ce282504000ed826504001657ee8012598401c3c9ffae80d0a06720ed001a30e2868000dfc0b851000fdc0b817000db4c200e2983c9b23ff5bab31f0c2413e05f56b700a23b216067, 0x38780b01dde7da7fe0ae84d04c88e2800bc3801a01ff001b1ef4dfc71670ce2800386c7f423206b77b8e1800bdb819ad320d0870c00680d02c85b1602c097acbcb5c6477b0d3000cc39758c179000004066ef723741cddfc, 0xbbc04df73406839fb22338d3f97437800002030d9813b89779f4b2e0de4a5f785182c66caea52c86ce131661026000670ed4c4000d31c54a4000e2b25c05812f59c363ee2f42682404d74e2800c9793d9ca02001758e2b8b, 0x2032e232e7db7f2eb5de71c04cd9e550dfaf1a4e9fce79c70632b65172935800683a2f3fb51673af32e9b3000006e219b82c031975fc7d377809eef0a2e45292620df955a0e8bcfed459ce5d2ba0000080cb88cb9f6dfc, 0x827955a0b39d17a132d3516b598dfa280000004065c465d7f1f4dd6bbce3809c1633657535a62826a032ab41673a2f4265a6a2d6b31bf42ba00209a76670d7b426716b69ef39280000d39a4e644f6003406826709d8006a1, 0xde001d6bb6774eede13cc7aeaa5582b7afaa0000001b88575d6bb6774eede13cc7aec037200c65d7f1f4dd6bbce3809a6b500aa5582b7afa9ac0039c564adc003f75d0ac8000f0628ac0003e6552aa400165570aa400280, 0xd78d25a8e73ce380345b4a650d873360c638d06e9ddc68e9ac00001b2f74361b91ddfa84d9d99ca6d1cae800026004065c4bbcfa5975fc2baeb7723b6774eede13cc7aec0135eef2c2e45292800df955a0e8bcfed459ce5d, 0x67ecbae661a6a1af1a4e73ce2d2994666c32d61aeeb9c73859a7b476537cee0b1c2ba000378130037a6fe15db9986935eef7237416615d000b33112cc001009d6bb6774eede13cc7af02983be7598002fe5e90dee3809ea1, 0x3741c8eefd4374b1ce46c74d2d74000002031975d0723bbf50b47678d132363abcad2d3ddfec2d9cd9534ac4ab7c00001ba0e4777ebc6939cf38b4acccd631cb4767991b0b34f6537cee0b1c4d600037b8e0260040615d, 0x68f919b0a7bce22c800001ba0e477786fd86b7efe6a8cc77a409b8e2ba9af50e52b32d02e668b6602cb128b200004dc706f2ba9ac00dd0723bbf5080c65d7316fe39ba57017433e5d79c9c8328c4ab7c0034b65385d75800, 0x650cef0c95d000d1f850b20000040638e0de5745933f66f7a609adfddee47016035d1a09ad415bda1bc00321d06c89addee5d000209ea15becf1af5d25be0032be826b5051fa65a5be00037b8e026006e8391ddeb7ef48b2, 0x5773866f6b97900086f64b809c8eef3ee44c0531ec35b4b61e73c8ed7614e31670ca8d3dc0660d1f3ee3a6aeba0000010dec9701391dde7dc8980a63d86b5e0136939cf38b90ccd8f18eb58d918e5a38b2b83c22e5616, 0xc04e47779f702644c0531ec35af0aee6fce1b4af23515d0bad7ce39c2cd1d94e3ab82c74ae8006b0fd3332f9000d3b1d347c73701aaaebcf8d7d758002bb9c33786f64b80889801723bbc09b5c5d0d3b1d61768eca6e02e8, 0x45c5804336f3fc77cef37d12c7b682939270ec44b0007f0583518010dec9701391dde7dcaee0dd7804f58228ce39cd4b2cb12025b588960007117418ee189bd74000388eb5483b65e8ee829bbb784f5de62e800000437b25, 0x2a2498930002a24b09600017ce640dbad76cee9ddbc2798f5c61eb6129aac3d88cb29acea91c0397b50851b83390c88da0486eb2c0015123646c000010dec9701391dde7dcaee0d5f38e723e73389a8f583f8d7c941be18e, 0x210000a89202400005f399036eb5db3ba776f09e63d7187ad84a016d91c1d94acb0c449ad2bb37b7a6d23d0ad38f074eaebb0fc5e91ae554aa9a073166256c172800738b95728007c500d27aeb0004b0931c03970dc93000, 0x1c112c2d80017ce640dbad76cee9ddbc2798f5c61eb6129aac3d88c02cb94c5927d66480841265fcf00765ad0b638225ae5000544760ec000eb5db3ba776f09e60be733aac0b031b0e0515352e808a9469ba35fc000a8908, 0xd91c1d7285b0c449ad2bb37b7a6d23d0ad38f05fee9d5d761e91aa680816c000be73206dd6bb6774eede13cc7ae30f5b094d561ec46016b29acd6592624e4808405b7800c6c381454c0929744b54a461d185b0003b2d685b, 0x838c598959d188001f32b62300005f399036eb5db3ba776f09e63d7187ad84a0160c449ad2bbc766f6f4da47d38f074eaeba46b4e0254c1c03b00041d770c58b340e1c00005f399036eb5db3ba776f09e63d7187ad84a016, 0x732ed9dd3bb784f31eb8c30a7ad84a05b189429edbb338072c936f78e7b953fa868be16c000be73206dd6bb6774eede13cc7ae30f5b094d561ec46016d91c1d948ecd66b2c93127780480840310294b969840a98462258c4, 0x18ba369349ce39cdc86665f20298f05bb958599435dc6216c000010dec97011f7ce39cd95637723bbc0531ec6257709e0d5f38e723ebc38804d8eec8e0eca738646bccd6dabf1b66869f4768bd502585f01b75a0594809b, 0x776f09e63d70a6888ae8013ee711fb09412d08a5d0809be250003f314635ea009600000437b25c047102d8287eceb5db3ba776f09e63d70a6888ae9f70187b0bd4227e635ea009400000437b25c04e47778133ee57706ebc, 0xa6a40079c47e635c821082015de393052f44288c4d0214000b297a2f40008229599a5e800151200400000ec91e498006d332128c760002e12eacf51618800037b25c0416c146da35c2504a0000dec970105b050eb5db3ba, 0x776f09e63d70a62506212621469ee535b655864098000021bd92e023ee575c8eefc1a031746d2027af1a4e7365184d7ce71721865aee5763cd6f471b3bb8d4745b436f59998eec8c2dc1f1b85b050eb5db3ba776f09e63d7, 0x2144280010a6005ac8c4164c4428003ad76cee9ddbc27aef308c0001281be0b10a0001bccda62128003722800de0017468e0b60000080c0261bd92e027227df7795dc1baf1746d26939cf38b900b60a11100f75aa41db3ba, 0x18c64aee67c33ae9a4ef9ce6ca0e0000640c672d15d001b033366769204d8c5e76acd473880196ce4778ef3ce40333d05bbe64999739bd737132334d67d868930000260040667bd8faeb7cb2821571312b374d6498003e9, 0xce5a84098016b6889c827fbd77353f800ce4d6c936bccc7993508017e8e41ad5e5d0ba11aa3532159f6e240d67d9193f800d7996b31619214ca38e2220019c80980196db01c8e67de2c6379926b9a7030392600004d90001, 0xd4204c0080c96cc66f45d56a5cb42db61be816c00001694e435e656c2b9773890a650c9f1ba86000498098010189ef38b61bfd2d98c5e7be6d457468e4fe00000e7224d98f5e27fcad8572e90a6518971bbf464e49800126, 0xbe616c0005b002a1a5b34a7239cd52ef1d40d6b79a7f50c003396734f6a940005b24da8400e63bfcfd2f5a7b6b4e453fef1de6a1800013002033636677e89fc001260029ff32e677e8a182debccad8572e90a64f8902d800, 0xd0ad9659b79ce498000ce84ab2c000ce502ad800200502a04003e556efa15491861aac2c02860000042deef72204d8fb5abda888000010b7bbdc88136b6c82f712600004c009260b6a1b33aa54f6d6f38a226c32d98c5cd, 0x2159773dae55fcc2f34325d817adb0b12001c87343516939b5858005fcc63343196a58057f000c0f8018cb51cd0bf8000010b7bbdc8813692c62f6ae5000144b0a220000042deef723740099c324c88b42ab7215035f2a86, 0xd0ad9659b79ceda4001c5d03a01ae5ecce4c8daee846d000192b17bd6d2c0001300203306e1a81acfe099c37177a592b13629a12f732065a00342682678d76e931400180b0231f626000930010b7bbdc8813018cb9111a6, 0x776f09e63d7146fcc6bf157d0c35f2d7ca8bb4db8b776f6e38b84bab3d471c78007873d1c700007c2025537b000ea0eb377000800eb1d600080056371001c34560ac000db71bb306519b9b680065ec9f36b6d000f955ba86, 0x209b3889b8230ee96521ae704001e1ceb74a001d6bb6774eede13cc7ae0046b8a37e7711c792938814ea01ae520e55ce800b88eb5db3ba776f09e63d7146fcc6bf15389b3829d77189b4dc703e101291ca800c1aeb5db3ba, 0x704e740036a308038793ff5641a140ce770400009801018e759fb82010b330d40d82670dc5de964ac4d8a684bdcc80e180096c0235e40d010000008a37e635dcec0275aed9dd3bb784f31ebb07a882020557bda60319ff15, 0x7af8b5ed3e1000f6b035da640ce342bda000c7f42b2067376ded000c21b0deb80041282b0320a00000406350716e9b35bbed179fda0655c24ce597e2d79400335dc464a3ada0e7ec26c4d9862d77c00325b8b690e98000ce, 0xd46829fc16013e3c9283891de3ef7b9827483f069291c0aefdcc5151ad02c001511f83f0001511f63ec0062d7e4fc8000ce7defc8005e962ec970260263ef8742e7ebc7841f7339681955f7800cd6c7f42ec46b793df7000, 0x64ad2f69e046d0e75e521d6c39c917610c5ac4d6de8501000351ebe45dac105100dd6ca205e31966d6c1967b45c002e2325c09afb586a3415ba5f9100dd702e58cb30659ed89e30cfcc450ea1d0012ce58a1d43a0035f6b0, 0x3860000980101870c04391051bbf78b9bb897a779c8b716b7f0d6bc43bb1caee07d64c618faf9d8c0200021d63199d8cb52c0287400607c00c6733b5143a000e1801146fcc6bf150184100980865ab31a83e55966dee24e3, 0x2020cd80c65c7def4b8b723bbf78ef3b2e28df981345cbe4a09c3cbabf917000027ac8008a37e6c7d3fb18c7eb7d6da62d0abe4002dbd09c958fadf00004f595e971600451bf3019af17ca1d63070f6331f45c000a0e7b, 0x46bbf3026c80e03f25bfc95406858280000080c010cb8fbde9716e4777ef1de765c51bf302666d176075f270d903117e4c64aee67c33ae9a4ef9ce6ca117000d798fdf90005bfc95316856220010e9ffd798fd7c800, 0x5beb6d4068521e00000b91dde020fb80c65c04c87e56d8e87487800002021176e4723bbcfbd97018cb86bbf3026a033d90f43afc887800002021176e4018cb8fbde9716e4777ef1de765c6bbf302781d7cc14d8f9ed402f9, 0x18cb8879c525228df981345c66c28a62c7eb6d88e8563e8b80000101165c0632e21e714948d77e604f721615018fd6de8563fc9517000002022cb80c65c35df98137227df77ef1bd3bcdc5a2edc8be75910f63e9fd8c3f2, 0xcd7955a041400000404597018cb8879c525235df9813bd2e2d17311dc8585402f9c0f7b59035ad0ac4400001018021975e97168bacb90f38a4a451bf302666c28a625f381ef6b206b5a158880063ec6330af900000404597, 0xcd190f25b52681a2d88800002022cb90f252031970a37e604ce2b1164b81189c143361453167e5f3a151763f672e2f35e556808b80010f622c9589e04002022cb80c65c714948d77e604f721615019f97ce8545d8fd9cb8b, 0xa2699110080008b800808b2e43c9480c65c35df98130a3b90b0a80cf79757f325c097ad88b186c39a3600510008b800808b2e43c9480c65c28df9813336144e1a62cbabf992e04bd6c458c361cd1b0028800cbb9ed8c30b, 0x2000dd0723bbc050d7146fcc0980c65c7def4b8b0a3af31c094cbab6f42b1fe4a14400001018cb8045d03ef7a5c5813723bbc056f1de7aeb7cefadf835c51bf343bbff80f03cf61bccd9c30a200000808b2e43c94a2e, 0x4fec7c87800026004065d0723bbc056f1de7aeb7cefadf9bf8e0607d64c7d8c27f12800028813002030045d0723bbc056f1de7aeb7cefadf986b5e6fedfe70380f030deba2e2607d86c7d6de850de0035e0136f48779606f, 0x2030045d0723bbc056f1de7aeb7c90f6519cd52b5ad8c43c00001011741c8eef0141bd8f094cc6146e210f02603378ef3d75be712e377e8c9c87800ba0005c8eef014c780980cde3bcf5d6f9df5bf35e6fe3809af03e65, 0xcced298cb54bd05840000812814409801019741c8eef015bc779ebadf3af2ff6714f6c9f1210f00004c0080cba0e477780ade3bcf5d6f9df5bf337e70dfd7f84a000010006e8391dde02837b1e12843f37e70bfc1bc00013, 0xde006e8391dde04c0610f2c2d84e067369599d8c5f3bceba34735121e0000410f2c2d844a06f0a204c0080cba0e477780ade3bcf5d6f9692c9f33e37694c66f45f4660ba3471c000025000dd0723bbf50813ce379750349, 0xc08da1b480859002a4c9903f7255c69a222123c28800750028050007ee7e00500002600406008ba0e4777ef1015bcf5d6f90a21bc4a10fce59199463764f9c5c8667ccd8975e3586318e6f3b476a37117468e01000004094, 0x696c97023687d0461868510deda40449532e585d08b5380001d41612c2003561846d50a899ed332f1a087d012885840016521e43c0004a49076859ca921e000bdca2b001bc0005b003bbdc8dd0624cb56600c6a1711a5b25, 0x18d42e234b64b811b43697ca021f411861a144379c058639c86ae3a93601b89f853c93669997dc48b8288007cc8b9170004005951722e001ad54ca4b5713e1170004009c4fc0000b600777b91ba0c4996be5598031a85c4, 0x4d60038691d23a001bfcdd4ce0010026745c0003f87dd567000012600216f77b91380888d310acbb985729a60004980085bddee46e800c65ab31a85c464ad2f023686d39ef16e30cfccbce00000b600777b91ba0c4996acc, 0x595552a5000dfed527f0003c185271001c34780e11c200351ebe4a0dbcef85b003bbdc8dd0624cb4dbacb24cb3006350b88d2d92e046d0da716e7b6dad8739328c198c4042c3e168b87bed3dc4c167b4f34ce6908ec90, 0x63b9c99462369b8c5aee16c6e698043f84a0df0b01c06de27dbea6b554b2227846d62e142380800016c00eef7237418932d36eb2c792cc018d42e234b64b811b43697ca0227397b94552470a714fec1552aa09ab35086aaa, 0x18cb9cdb3f81aba094b5008e0000080c0b7bbdc8dd024cc4996acc6a171192b4bc08da1b4e7bc5adb5a6b61ce4ca318b5d0a396f600080100000085bddee46e831265ab32e234b018d4093325c08da1b4e7bc5adb5b0dec, 0xcd77a428b7abfd0365b1f708e0000438b08f7a592e6b12804c00eef72381028b2db2e42b25b1162616f3f33968195428800d09a155b90a81af954306856cb2cdbce70b600000eef7220204a222598da5e50510000204a001, 0xb89835746d2026000040947160040633f2277a494800010e2c0080c65c7def492600014702606d2ac674b65acaec88288000a39932b31fd099659031cc0a14400318ccf9658cb1fc0ba05918510000204a670cdee2c00847, 0xc0404c00604011ac9ac008001813595f601002000666cc8c65aa5f9010000008080020000600812811c09eef722499975974449480400000204f77b9108e0204a00c65ab31a83ca38b04c9300008e0200980101814493129, 0xcc4d25ade7434c002eb325c0980988b137dda173f33968195494800003c3d92e04c05835976e7bec11d99b63c7f7df44b41cab911a0354c3ecc2e189421597589b20d0a49800677cecc8c4a0006319a18cb52bf211c00008, 0xd186f0de00058639d642aa570001f98d7147519550000030359332e21565c94b117e4be5430000a380935800002c99975e94a400000b2600d65f87b25c0581009926252c45f964b34c714001a66959d1a4b5acc269800668, 0x58639d6454665a0000090a65cc987f904570c2989000002512411db71a8ad850007508ad158007a876ced800d55314ed800750510a2000855ab1d0944378e2972948160510006ac308daa151483b7400a4000d5527d72800, 0xdc8460b859e72cf280039c57eafc003f75a0b40006ab7321c1c580003646061b8a000fdd712e2000fcb5e1296f40000099332ed84a23680000045a9106967605872e0572e9b0800750760ec000400760ec000787401a5800, 0x38acb99366b6249488c3007d2cb702602d64e2b5b0be716e66cbf1550cb4325ebc6b0afde5318cccd4b45b40cab93b058857e864ccbb61288fd000001136eb5db3ba7762fb55ce2a170c53422e36a6203aa558c86f1fa000, 0xc66cda45800009bd2428008d1bab77468001bab76468001baadf44f00199f34222848001859a6cf7054000014d6428e2b2e64cfd20a64b2525df5e3f400176302602d86d1eece3aca6c736263b682d0345c140000053590a, 0x98b9143290918f13663800372674e346798a0018cdc9c0c4617ccb6de9aeb7d6fcdfcd2af4330cf68d55daefb032fc00681d00c87015c6c085e5f0323d912d8000f0620c40003e65672c800165566acc0039c32b27c00632, 0x17d2c88c6ab732c403dcc7cd0c63034cccc4c8990680de9aeb7d6fcdfcc9ef3b51cf68d55daefb0331c000016b304f13b206c5a0e66000002eb5db3ba77606c8c0c3d6cc405f39996527d8c88dc0d7265fb59826c7f42098, 0x3933a26d0006339a331318644c83406f4d75beb7e6fe64f79da8e7b46bca0e4ce89b400348c6a8d40001846a8d40006727d4fa001bf8719a0000671dd99e000b2a00496610eeebdd1fa9d14a28cd07740000193f71b19634, 0xbbd27e63ea31e5ac1fc6be4a0df267cd0c9a6f93ea142c0e25b79fe8d4df66d35982733313f20c0d725b1318c51a0f3407fd62e15c1ee055ea6d5d52898e0026d606b92c617ce6896dbd35d6fadf9bf9a55e86619ed1af28, 0x13edf0ff0f271285516a0a1dec6193e188d41ac396b1304dd5c29251f6789c03831a7b81cc2af53606a774a54341e2944ee001496378259dc00381e799da00209dc6626cdb416286c53ac00001c7f8371a632b8dc1192dd6, 0xd625fddc872212b3a3c4f446c2851d4a39ec000a88a114200351eb04a0dbcef3f82c0df077b62772348b38505d2efc333f0132a0eaecf400033941a83000e7174ae9000e71672ce0000052836f6fba8f581ded7c77dfc160, 0x1e83d0002004f49e8002004dc9b8000017c0f63016046319a18cb36c6b8cd945e8e5b3adace74d91a8f583f8d7c94267a0a2c0dbe7707e9edac52e3b99e8b3a7b000d47af92836f3befe0b009f1e4e250abe0d90cd83f073, 0xd56e644987002cca18cc3b1e83ef7b909a00f6f4da471aba734ed05b4bace9abc15f8c2575d7159c8f6bed350003c184b090002f9cc81b23030f5b08d0f8eb5db3ba7766e4cec32a0a000a88d51aa00395a7edcb40000151, 0x776f09e60bed56e6449870036460618167c1b2032909a01415ede9b779acd23d0ad3863cdf98b783a7617a0c5d6db1e2bd2a46b3aa63167c7038512517bcfc0f3265a8d378b653c000005370b03b0eb5db3ba776f09e60be, 0x7c701128d4c78103a9720c62cf492e8000029e971a6e1602f9cc81b23030f5b08d0f8eb5db3ba777aac4987002cc65945e86614f37be451f66e4cec488b420d30a5c8cd58cd12da9ce984003f75b4b6800001160eb5db3ba, 0x890126cc5634921240022e4ad1d841c488ee2d53f0000ca42682a61000005d6bb6774eede13cc17ce640d918187ad84687c02cf81ec3196517a396ec84dc9ea9aa61dcb6953f1b933af6f4dc5a48f42b4e25d7bfa75f1523, 0x2cc65945e86604969e3b27791cd30e9bd39a7424814092000c79bf85f4f0003ad76cee9ddbc279806c8c0c3d6c2fb55b991261c00b31864f8618cb28bd0cc372da54c3bdc928fb4fd1cdede9b48fa71efe9d0934d4002e3, 0x76cee9ddbc27982f9cc81b23030f5b08d0f9aac4987002cc6193e18093bdf64865213cad3098fa78f6f4deb385a48d23e9c7825b226e9d5d62056744bafbc551e96c000eb5db3ba776f09e601b23030f5b0bed56e6449870, 0x1261c00b0fbdefb263972b4c263cdfbdbd37ace2ba47d38f045169d5d6f8e91d3f000eb5db3ba776f09e60bed56e644987002cf836416c1f7bdf64c72e56984c79bf7b7a6f59c5748fa71e08a2d3abaeb35232d800000bad, 0x4bb4d4b62c345d4fea1925a789f9d916c0000045f39903646061eb611a1f1d6bb6774eef55b28ce824c3831864f8637bec90ca424dfd3c89b3f0728c61025c2a444b14150c003c39f93f0003ad76cee9ddbc27982fb55b99, 0x64ccaf755c64ba00000e0d8d1b9a63be07b180b1fe046319a18ce4366d8cf1aec889f3adacef4d74adeeb64bdf4c91946fcc2f9d327de8dfec9d98332e0386276f039ec2f80dbad230aa755b9976c30d58070126eeb5b3bb, 0x37267530bdbd3618a8569cda9a76a90147814baa627e808e8e9196476ea725102c8cea70003ad76cee9ddbc27982f9cc81b23030f5b07cd5605998598590028234d8a5f19c6c2132f746d4e0002a23606c0007cca713f000, 0x774eec5f6ab650f81ec319bab7a396a5dce8e6449870539b269e0b01ca31891d4aa869a14e000002eb5db3ba776f09e60be73206c8c0c3d6c2343e6ab650f81ec319bab7a396a5dce824c38016d90c8d9b125a78ec9de473, 0xdefb2639261b4aecf59d3f7b7a6cec24548f4286ae9c783a7575d2359cf8e020a2527532cd8e0b3ecad7e0d162c37050012acee8ada23d54d5ed1e800750cad95800855ab0bc0e505730c9b32b000f9949a93000005d6bb6, 0x1a459c28065212efdcc42c822ed4332913247f5f801d4cd28e5440b1423595296f5ff460aca1ea425b0000ce4cc99800001650f81ec319bab7a396a5dce97591ab32d90cd85f3ad02c4615db9976cbbddd3bb784f314e0fb, 0x31a37344fc1b8fe63be066cf6364635c6780b02318cd190d8c96c5f39865b323de9aeb0befadf9bf9945e8baacc396e7b4bb75b3a23dd463cb583f8d7c3bd2837c99e828b0215712dbcff4ee13e77cef37d0fdac4bfb76, 0x62766742b3b64178a61800643a0d916067db7897cb39c7f30c004139d6c95ec5d67c189d90b5ed06bfd915e25fe0019cb3bc92bfc00682c4ec4df03d85f800000e0dc6971992dd693e6f93ecdacbac7f42b206737894e000, 0xfc5fc3290996e9740060d7c0f625b2df5f8c4e61e85666c819cde5baad76638005ff30f40e8064380ae36042f2f8191ec89860017fafc986c96e3604626f819b629cc39fb64633c50c7197e0acd6ceacccc300175a61e02, 0x4ba0014e6f4d749777d6fc4ba00306be07b09772eb13d0ab6d90339e01956eaf02655c0ef2b30680ccf45a5d00000706be0d90f619b6a3d7c855fc16013fac267b18dfd9a321e61650c650fb23bd17570bf2d3029773a4ee, 0x6f87f879389a285f4afdbd604c3e97d33568bde08d33000dfed4d2f0003c187b0f00193f373419dc0011acd89da000672859b0001b518401ca14e4ce950a001f03d8650caaf2b336659af45b4053800306a9c66d31f1aa5d, 0x63990d0fa9cce93b727e6e9dcccb35b27c30c4f3ccf6a66b6a89173b74c0a9faa354950e7b0006ff062a18001e54d4b9d3fa7e001bfda6a7e000b295aa6a0034615a2b4003460f02e65cc00001d61afb51e6bdd2941b7b7d]
private def sub_c_0_3 : List Nat := [0xbc2f824f9be4fb3326d65d670c8342a5d0000075f6b0d4682b06c8b2d91a37325d9ed71992dd66b304d7fadf4ba00000a506dedf7586a36f87f879389c1b22cb6468dcd13df03367b1b231aceb6b3bd15b86856d75992617, 0x7b1759f049f37c9f71a2ffbf8fb66632f6b3a2f13b306458a92e80064b7f1f6b2fd16d072ae44998d4b2eccc001835ec3e0671a159cb22c898598dccc0008d7941c99d0bfc00001c1b22cb6468dcc977035c8c08c95ec5d6, 0xf6988cf60000059370f64b80b024da62304e6d000003c3d92e02c979ad8985bd04c819ccdacab70da0330d17368005e964b9af25a02672d7722655b87795a068b6a4d519961f9b400000c68dcd21706c8b2d897701325, 0x76cee9ddb61696b95341259f9b24d54f60005b306cc39b4b7e09cb69b400306c8bc04c95ec3ed7c18d313ccc6c4c8b41cda00000661b26e1f36b25b25c058127b413a67a0b4255464130c005d8bb6ceeaa000670c7eed533, 0xcf79757f6fe64ac2f024b2620c625fe6897e00000cda4bb1a373485c1b22cb644f6b375992dc6c08f819b6c8c6ac930bb1cc86a7327e749dc60735cf636869415c972353d80070d234468006aa92f25c0068c3686d0003ad, 0x48c4b2621606b6800002976346e690b8364596c9b5aea7b1ffc04f62663e0c692fc0060d917be8ffefc3fe00306cbfacdbfb80702e067fd8fe85cfcce5a06553fe003021ff64a7fc002dbd0ac7f92d660000048c48b, 0x31e45c84e9ba0ccae1ee9c58c83b4ec04789531070002a245c8b80003646061eb617ce644287cd561c2eb3ad76cee9dd816a949a27e1a52e06aea43bcc8aecc5018f212f6e834451aab187dd6a7c71c851571000e71632c6, 0x29748c468dcd21706c8b2d913e5fa35576bbeb6dd664b80ae36047c0cd999ec8c6b7959564fae2395071a50573f00920e0000040d918187ad85f39965593c4287cbaceb5db3ba776f09e60169d09a27e4ba356ef322bb3, 0xd755c6eb3593ff809ec4cc7c18d1070000032175d1dc2f12fdd6bb6774eec5f399d5783645b25c0571b021ff7c0cd838359d918d59261763990d4e084c9f9d277181cd624cdfec924a3ee23d710004611aabb5df6065f800, 0xe0318fa3ad76cee9ddc68dcd214b644f252c930bb1cc86a704264fce99ba77181cd7cb849a1c97511ced8fb9ec65218907dee650003f75aeb5c003a83e87d0003f73e87d0000014bb1a373485c1b22cb620e3b85e25fcda, 0xa8f61c003d4989310006aa989310003a83b5604002003b4768003a844a89400001b05c2c3c2e3a972b5e6d7100046275ab7552ac2c14f60000052e81b23030f5b0be73383645a0e93f75992dc666d8d43e3e0d9180b55e04, 0xdcd214b644fc1a838fa0c693eb5eeb325c057199b6353288d55daef6677959564f9ed31d71571604c3cbd8e7b0f47cee58be5c0ae5d194000eb5db3ba7760488bcfcc8a6aec580079a8964121c9d3cbac0a2e141311b88e1, 0x4dd3e48c468dcd21706c8b2d8c425fcdad74d64ffe027b1331f06343fe00000c9f5af3e7970dc14004aa3b092e74750759e9f200000ad793f2e8f608041c5ccd85470563727c800d186c0d80007873e5070000029748c468, 0x6eb325b8d80a27a5d3287605872e0242806e468dcd214882454dd3e48c16cc1a696cf57f2f0c2572d4746aaed779f09ed47263d354f468a664da000f0e7fccc000ea0f81f0000fdcf81f000000627a5d328761228b0, 0x313d2e9943b09145826e9f2462346e690a5b306dd6e5cc94880dc14004b015c69b483a9a9732766c0da547a38b9462ada540bbe5fcf698e4354f30f9896080516c000fdc628c5001c34628c5000ea09d93b001a309d93b, 0x3c4e01c184e5abb83493b48334315783438e5c2cf138a576ce9f88e0a919cca0000025b09370f64b80b06b2625242a09cc35be4a40000189f1a3734854ba650ec2451609b8ff96c4392e84020e3600ac881db95aaecb6000, 0x3d95596d0007a8b696d000d553096d00018adc470d454ba0000083eb3c64ccbb619f8b94581ff00000787b25b80cdb07b62c2f8fdf4ea31e5ac1fc6be1de941be4cf82c66cb03896de7fa7a09f3be779beeb1304dd5c289a, 0xd931cc92e9bd39a76c70a03d9cba638007505016d000d18500a00000036781f1ff5b53f0d820e6e3309bbc97e2a28c544a841c00100165483308000014b69bb8aa5d5b53cd6d00075aed9dd3bb02d8fe9a93b372ded6d3b3, 0xdc8c01074c79b525cd2970974d8572b961ca3fc8d4f6a3b34d5399400059553aa7000ea106cf6000461806e472d464f6396000004158ff23534e4bd3592e003721181b8281cb4da000005d6bb6774eede13cc02cb68dfbb2, 0xc8883800604c0483b2ee7b08e8380031fcc3a173f318c10fb99cb40caa83800001986c9b87b25c05810ca31134cb7f1f99400000787b25c09809933e998704d6fb13c7fa0b423186b6c8334618c879d327d5464ececca118, 0xe1ec970160424c4a71fe4b6310573410a826d28ca20e6279d30c32725200107604c04c7f42682ceec81b15f9cecc4727b5bcd63ad07000672cef045c0630cdb21e0f68ac4400604c057d9076e7666d8c23dc0c3fa25a1b54, 0x1e4e26a457f48c650006b0d46df0ff3f82c18435f2154a04a5d32d52d9068848664987f4b6000002fe0b009fd7dac094b48bacc5d92e02d4682b020a0e61132578881f6608b600000383494eea3efc3c94800003834b6326, 0x5665000001252889f2b48d463cb583f84a0df0db9606de7f83eb7d2d9440ca170b3d6e184f29ddaa9d3558d7e65b0000014a0dbdbeeb0d46df0ff12936e3c9d33e5691440b859eb70c24ca72958fbb553d8d3280012836f, 0x444e3c0903e844f9cc817091f25c0000175aed9dd3bb9747b04020e24ac47649bf898000630b09ccc44000014382025d129444e3da41944dcdc67e2da3266c0edc8c220838000011007b25d129230c35f2b489cb51cd80dc, 0x7d1130ff8a084525e61cf61ca468b859ea3b34f7696c000007974229ed25c001182527fcb859e7ce7fc0000192e4a48c30d7d0889c7be569130c6e5477cedc5bb9ff98ee38ff800dc42a2544c700108a479909860008c129, 0x5beda6260000024a511348bacc5d92ba6c20db4b6369cf6c4f42e306b6c9f3a16c00000494ba6444d230836dbacc5d92e04c05b1d89e84d04c81add54c0b7a327e7463aced93dc0c6f84b0c630664c61b15f6c7d85cb638f, 0xd0980990682aa8e3e2666b673955a06777ca5c25d59e3ff470503772770887b6dc32138e7c8000024a5a45d662ec970144ccd6efb3fe8b6819570933965f8b5df000002d22264da6db8b78eb6989800363e7b6d336800566, 0x641a0aaa38f9f27fcf608041c2c0728c6623520c98dc91e7fc000019f24a511348bacc958b96c77cda609b13d0980990682aa8e3e2666b673955a06773ff30c501ff0000049491861afa111348bacc958b96c77cda609b13, 0x7de002f4b25c04c80c26ac6c98419cddbc9ed6f35cf91cab648e9119b7232cf4f9000610070f2b528f93899107d5be7c800308038792fb5fb6a5070000024a5a45d662ec951116c77cda609b13c0513335e84673955a0677, 0xa4245948ba49f200000a22da7b8b76b057defbc000ce7defbc0036a308038793ff7c8d21a842536e83a71bf358eb25f7e2de3ae09f7800690d42f4b1764b8130136a308038dbc251e4ffdf231f7dee0b426829f378d9e5d8, 0x4445b1df369826c4f42602641a0aaa1ff8999ad9ce556819df09e8b660fbd350f27ca5c2cf4d4b442817df29a90a9d63d8d9fe00000a6a1e4941c4ea3d6087f5f1296917598bb25c04828dbacb6f9811f2cf39c7678f4cd4, 0x2d8ef9b4c13627a1301320d05550ffc4ccd6ce72ab40cef84f45b307de9a879250713a8f5821fd7c8cf9020a36eb2f36be59f296e7fce5141352462a053e4688ecae1f32ce57a0f9f2000a88f91f20000092969175992b17, 0xd16cc0ffbef36eb2d90682aa8f95354f9a203705053f9cb67a7c8001e5b4cb5da2a7e00000ea3d60941b79de1e4e250febe252d22eb31764b809050ef7f18126a2a37490447d96795edd49a51000000494b48bacc958ba22, 0x751eb04a0dbcef0f2712df077bf85416781f29f54744272cae822a9d688f92cf63e59c836eab08fa96ab5cb080039c584b080037f5b344000001252d22eb31764a888b63be6d304d89e028999af42339caad033be13, 0x4a0dbcef6be3be87d19f204146dd658f2cdac8302b1dd05552776047cb3e5f98ff14635c82545e2a97671b094e264d615a2e4c5c153d8d95561e0593426aec67c8004a0dbdbeeb0d46df0ff6be96720d12192c82ed56ad87, 0xd7c8cf9020a36eb2c7966daa8f95f98ff14635c82545e2a976874506129c4c9ac2b45c98b82a786963655089b0e6087da7100000494b48bacc5d92a222d8ef9b4c1362780a2666bd08ce72ab40cef84f45b303fefbf51eb0, 0x53ea8e984e58223496ab806eab08000013fefe0b01296917599296c62f8091144ccd73b9df369826c4f426826bb7499cb20c0ac772ab40d1779709b306658127ce1863187daa64110d9ddf7a506dedf44feb0d46df0ff21f, 0x627a1341320673551aeb62c0b84f2add2bcac75a068bceecc1991ffd463cb586be5966df902337df3e70c318c3ed5320b424e29a9614d41b8282d14e55f73ff94a452d80012836f6fba8f581de6f87f8793891defe15059e, 0x19c9c5610006d4610070f27fef91a442536f09f08339cab93da035bdcf9ad388000024a4b63506917598bb25becd8f44ee744580803dd86d2d0df0e136607fc00001252889a45d662ec97026027ca5b22666b9dcef9b4c13, 0x6c6b09b49b7596f95353ef9a967a72a9e5a13e47b96b58639e465491c2fbc0037fdbf3e4000012526dd658f27cad206e0a09cb51ecf309e5291553d48b1ab1df7800003a258bdf764b8133b094648c8c95e2dd08b0961000, 0xd4fbae7fef9e3bbed8ba5731db76dfefdc1b88563f31dfdbff8c701e06c2e873516819a32a3526739e2aa000cefa219c344ca5438006eb8573fc006f9b990ac001332aba421595500000494b48bac888b6350dcec5d92df6, 0xd03975b1587001b9f61d0e6819519cb41cf1438006e7d8761f4068164362f443516819a3296546a4cef3c587000d1199dc0b1600373ec3a1cd45a0668ca8d499ce78b0e001c8ef0de5bd37b6f86d4610070f27ffab35ee8f, 0xb32001b518401c3c9ffbe484a6de13b827c35500031f6d4610070f27ff837083e4691094dbb82d0b9f9f73396819552b800c04ac5929eb000da8c200e1e4ffdc8ef0de5bd2aa01764c7ad2bf0fbd307ec381700161e87680, 0xb3c4780062108f66400604b338870ad544ae95c00604becda8c200e1e4ffd8c599c5aac834281b35037345d86337e6edb43b32001b518401c3c9ffbe484a6de73d9a0018118c5f663e95eaa61a81b9a2ec3196797e72f354, 0x2a7bb7711557c8d22129b76ab5518ece3705841f9be12978c1a09e9c2793cf53324217030b61f6a59059d617222a620c29d80e135ec84b096000c26ac6c84788d123921288d14ae91844488800309ab1b24ad22247a6dc8c, 0x13a848269111341cb5884b0000c2371110000c23a04d0005577101764b812fb36ad4e613566bdd1e7af7580e1e4ffd2bee76c7a26fbd997c9094db84b7058b42580064b811b56a7309ab35ee8f3d6c7d19eeb01c3c9ffbea, 0x23c01f6c5e9dcf78f10d99bf1819a8b19cd047800554c35035acbd7bd3b9ecc84d23c002fc5da6801340036a309ab35eea7d1e557710173d682b75bea2a6c96fb60409601f8ef2063fa134167764181538e21b32c6343e18, 0x4146dc77df76ab8105014b95e3ec50ef7304ee4391670a0444b13b51a2738c94552b21df9349123412c006912224440037cd61cc0f6e4bcaad04a580019c12c258002abb880bb6a309ab35ee8fd4fbacf584be1e47825800, 0x3d76781f4e5096000009295963c9f2b483d637009729a8ec24f58000024a4db8f2691c987291ae53230b81eb00000494a222d8d41f784bddbb8b69a506dedf5fc16013fac351b7c3fdb9f5f348bacc5d92df66c7a2519e02, 0x2c027f586a36f87fb5f6024157dd8ee89c096781f4e5296b42aca7a3d72c641ee932592ddab410a1954c12d51a7258a58004a0dbdbebf82c027f586a36f87f87d8a13053b02819276a7ac000012526dd65be57dfb4f7684b, 0x4949b75963c8b6348bacc5d92b50becd8f73a227cab09b484b7e63fc518d79c7c576994ba7fc998107838412c00001252f956584b7e66dc51ce332635d2ef151fed22eb2222d8d4373b1764b7d9b1ac24a0dbdbebf8, 0xda69c4001181b8281f3a98000004949ff09646186a2271ef96cf03e29695e47cc34e264cf6311296000009294447fc25b8f6906524ba71000370505474ae000009ff07d6789484b7d0889c7b484dcdc5bbcfc98e64dc714b, 0x494b48bacc5d92e04c04888b6350dcf7d9b1df7d129c425e76128c907592bc21c76b304b00000494b693fe12ca5a987d0889c791a24734f69c8f92a688258000024a4ff84b296a61f422271ed224ba71974dc647cd3, 0x9b4c4f42e306b6c9f3a09400000494b48bacc5c25c68dcd215a8325b8d8084a44c77d9ae09cee627a1341320672d76e4e55bcacc9a068b128000009296917598b84b8d1b9a42b5064ae9b0836d9b4c4f14e8464ed6f3a094, 0x6499fb42c4fc042f80dbad230fa364eab732ed861870126eeb5b3bb0f8260c79bf89a3ac45c6434b3f00937b29081a36870000ea111948000ea0a40eb00000494b48bacc5c25c68dcd215a8325c04251b4eba77dbe5d336d, 0x24ee93518f27f1af9281b64148b50a96013ee265d982522ad113072a4852c178738da1c0006a3d61af9052158d452c0000124e4a5a45d662ec9425dc6128f836460466cc770bb238d1b9a42b50cd722f1ab28ce8c9f0c4da, 0x45a581b78730fc77cef43bd62284693b92ce1423c3bf59c9703355b7e0264398000024a5a45d662ec9425dc6128f836460466cc770bb238d1b9a42b50cd722f1ab28ce8c9f0c66ec9fcb66d324cfd8085811a24640092870, 0x6916781f4fc32800000929230c3425c4f7cad20ec26e329cb8092572d8000803b2d931cc8000075aed9dd3bb17ce6755893a7863cdf8fb14315f7bd0020000000b4866d8d645b28ce8f9751eb07f1af877a506f8b2ca5a0a, 0xb253f0edaa03b85e07551f3fe00000bad76cee9ddbc27984a5f40166917598bb25c0581025dc6128f836433663b85d91c68dcd215a866b9178d59467464f8618c3249b559a27be55b4520ca592a547b0ca00000212e27929, 0x6471a3734856a19ae45e356519d193e186319bb27f2d649a166d320acd13c39bad02ced9dd3bb784f308069bd39a74b61943ffcb88810d28876e41070000004b61297d0059a45d662e12e346e690ad4227be59747b04021c, 0x1b31f28dd1545cc0979d6f0e0000a88a40e6003488710e2000b28710e2001d00730e21c400184d4fa3d04e04e081c438800c0580c38eb517c93b4a3d64161cc000010e04a5a45d662ec97016040977184a3e0d90cd98ee17, 0x64981191e85c6b22e346e690ad4227e02cd73699467464f8603838b17da8c796b07f1af877a506f8b2cdb07142a27c3906e712dbcff6b130477cef37d70a1f87db753c4e0c27380dc1a4a0c8d35360d15d39872e06a51873, 0x1a4ee4b385077eb38333f013299aad8a4000e2c5f6a31e5ac1fc6be1de941be07142a8804f872712dbcff6b130477cef37d70add4f1383701b8069aa4536e629081a0e2000009296917598bb250977184a3e0d90cd98ee17, 0x17b531f1c03a465b0000be73206c8c0c3d6c215d6bb6774eedd99ab33b184c7bb2d931cc2b8007ca06c8c3e82d80f186857af80f00039c0780f0003e60425b000336c6b22df2ea3d60fe077a506f8b2ca59606de1f8ef6b1, 0x16a3a88eb618b112d6d1783a02269a46b438650003ad76cee9dd81b23030c4db23cfd3647d96c17a636181a5331184ca00031a4c21e3cd904934c68006e8d985e8bd000059d6bb6774eede13ccd37a734e81b23030db63c5, 0x62ec970104bb8c251f06c863b81245b36c6b1a3734856a01c19866e65192f0bb246479f9a06550e22900b03c0aef6c5f39903646061eb610aeb5db3ba777aac4de4e65f86227994dee49f64c7222e424c79ca88a3547d144, 0x1482f9d68161360f1ccbb6774eec2bbdba14651d93de31e728cc4d91f70c01e000002059d6bb6774eede13ccd37a734e8be73206c8c0c3d6c2177b9278e445c84f1788b5307d40328948c5abe38b0288cc0000024a5a45d6, 0x69175992b17c0812e345c6dcd215a8094916f819b6c8c6ac770bb246479f81e62965f9ad94327ce80f000001252d22eb31764a12ee30947c1b219b31dc2ec92346e690ad4302323cfd8d645e020e0cc337328c96d032a871, 0xe1ec97021f7c1baf18ee6609615c387216a592f3fe8b6802532addfd00cec5200012829325b5b1280033a2026b4290003386739544a000cb39f9a8870001b1f358c80ae000009c493fc908c29096414d8857909600000929, 0xd139e1a8b63ccb966f2e75128d30d3e4fbd0cbd9db19c25771a00700000041e614e1ec9452070cb1a058eb1cc1b964fbb130e000000b256479658e6640e0c62f26c7c04320e249fe48461484b20a6c42bc8700000041e614, 0x2533236d1aeb3c0fa760940003b094c8f58668a4a9290003b247d853442a052129000f0e7c0a4000004ee245dd5c3c141180963705001219b67a7e0940000041e614e1ec95359f70978375e31dccd961920705d1c7da968a, 0x3887ddca89635c66000001dd5c3c141180a6a400784b3887dd8f5793e831a8beda35c81dfb0969324364bd8597464e419940000077570f05046029a90389bb44a3f31af5dc4a000002250ee6eadda9178782852003cfbb1e, 0x6a38eda29290000077570f096710fbb1e01e0a148094328394bc198253b68d72077ed26486ccb0576784a0000026604a1942f03977570f05046029a9001e7dd8f0c4253294500123b07d2731290000077570f05046029a90, 0x10c54d010006fe54ca98007d454cc26ac3fea243908fd6254c000308d87fc000010e00f37570f63c7dc25e0dd78c7733094c744a574194cf79ada564fce8d6b42e30672c9f081d00000f390ea8c96650006bce3ed4b45689, 0x4042f903eab732e2c8d8f410824e23a0b0006045f01b75a46355b9976c30c423bad6ceec46a077786acdcc3440e001d6bb6774eec5f6ab73224c4238b35463cdfc6240e0033366463376f5963ad47ac1fc6be41288114960, 0x187ad85f6ab73224dc5a261f63d364c4b31e20cdfc578c896ccbc5544c0000081b23030f5b0be717aae2288110688c8d92389a898003ad76cee9dd8bed56e6449b8ba79121d90b55c71dd3e22300199b32319bb6c631d981, 0x73206c8c0c3d6c1f046bad76cee9ddb4ace9aac49b8b630c9f0c66e44c938928fb0934f111a7a76420c55c7644600000bad76cee9dd8bed56e6449b8bdefb248a98f37f15d2d8b08aab94cba4e000005d6bb6774eec0d918, 0x4468207d8a11e91c9ede9ba0a28923e9cb4bacdf1bc1d3b48d75a080000045f39903646061eb60f8eb5db3ba777aac49b8b630c9f0c04931f4f21692324bb4cc80ec24f2a504208000c6193e18765b252b049092000008be, 0xcdd9d18cddb6318ef5963a00d13d046a31e5ac1fc6be1de9438920a45a854b009f10ce24a9a1e44d28c7dc0b7486097dab406d45ddfb981ac82000001ddac1692226000adda567417ceb40b118552e65db2b0774eede13cc, 0x62c9f00040e57af3900c074f8000253847ac9c4003c34b8970006aad82970001650c618c0003002ce9cc30350c6039e5e9a0942f20dc050c600079250748e2548a56000899458f24a0e25270007cca311300000399b3234a, 0x790efd3e0bc0000585f39930c038c26abd709c5bf0bc80ba881abfd781c5f5bc10800f6de9a4b40706a03b164f9005e739e1a22e5b2bf929e78dd4a4b0009f20c417d6a9f00000e3082f9cc81606af1a084007a10057827c, 0x23648e16cd5da618c002b71f63d37ba5617c06c0b118552a4e39505d67aadcc8c3561695d9863d6c88d2e3db14491e853e37822f29180d5d6034003e601a0340018601c6105f6abd709c5bf0bc80ba880b3fd781c5f5ba4b, 0xd7c9415b25645a824b0086452e249295352287a08cb316a3a8662e3446bde9a00d00033911a23000da8c200e1e4ffd5928161f52d11800002adda567417c06dd6918553aadccb8b76c30d58093775ad9118497761f29e18f, 0x1264035b44874e1f041d3c88eec8248ab8ea03400666cc8c66edeb2c75a8f583f845a8251496010d2cca9a1e0c600000ab764b99302602631999a567464f86189e6e63376f1deb2bb18e80344f41093806863d463cb583f8, 0x92124002941fec9824849001aa88229565d370248000020f3336643299ada566ece874227f0f64b8098cddbc08c631ddd800c1c308327c6f86189e7b56e0347f8a32084277b8621f618c5f01b02c46154eab732e2c61ab0, 0x3db4309c13976258800001ccd9918cddb89e4298fe85676c630c67e6959b9a1e74d658e8030ff1ae4115c30ad47ac1fc6be1de6d8248634128a4b009f10c3ee05953305bdd0922177259e630d12c41240037f09212400165, 0x15600000bad76cee9dd8bed56e644981b23030dc59251f64029e447764450b60bd8904c03cc2f85a64d1080018e1961b20800113df4e66cc8c66edb18c77acb1d6a3d60fe35f2506f866d04a292c0219b79fe2a677cef37d, 0x7982f9cc81b23030f5b09811baac49b8b02cc618fe1864facce31b9411bdc928fb2014f1ede9bda942b4e552781a7455824029638200ab00000492bad76cee9dd8bed56e6449b8b1f74f1d922187711e7b1d815728e3b238, 0x63fa173f61864e124b10be036eb40b118dc9aadccb8b76c30c49bbad6ceede108d130f305586218e19626879442ef1d998f37ef6f4dc6448f42b4e1a8783a7631025b1c0fc2041e01a000e31b9410884003ad76cee9ddbc2, 0x56e0fc342b69b00fc002b746a46154abb560bbec103f000004e844fe1ec96ec604c040f3336640e065335b4ace882c06e0d82a428068000020f3336643299ada56743a113f87b25c04c66ede046318eeec07001afa48567b, 0x2c027c433896de54cefb7d434125642c1157bdd1a24c2fe4947da9b3fae14318660ce138823bf7e328d1b899aa6124001090cb2ec558004a0dbdbeeb0d46df0ff0f2713af90ad142f728adeafda374ed4db0cdc012400235, 0x7b7a6f6a69cd3a0529754c37b011d1d232c8edc234678a25ee51063a41479138460005447106300199302602630c9f0c31300d13d97637cccc67595e56997a1a9235c777631d6a31e5ac1fc6be1de941be72839282514a15, 0x3646061eb60f8235d6bb6774eedc5eab6318616400a08c188848654c326626bbc320204c7c958c268c23000014b21d6bb6774eede13cc17ce640d918187ad83e08dd5624dc5816630c9f0c6b34c26e4ceef724a3ec8053c, 0x186bbc49bbad6ceede108d0f8f30230e24c26e4ceef70c44947d900a78f6f4ded4a15a72a93c0d3b6625102c8ce0b0003ad76cee9ddbc27982fb55816b4aecf4de9cd3b66385d634be9a53a47a8f22047100017ce6593e37, 0x7762343e046c8a42432c4b01a000d59b933b198230000021c0e803c00c0341fe66cc913f87b25c04c67026b224cd56f2b4cbd0d4b3a23565d76d8c63bbb18e905e1064f8df0c31367a1245f01b75a0588c2bbd56e65c5bb6, 0x4128a4b00866de7f8a99df3bcdf4f6d112704e5d882c000004e803cccd99227f0f64b8098cddbc08c631deb2bb00183800d65c499aade56997a1a903f058f8725981404f685f01b75a4633ceab732ed861b3b108eeb5b631, 0x2cc631de3ab4aef322bb3d6663c848657b7a6d23d0ad38f074eaeba47012a60e01a2b4c24e7bd5026ce559304aa9a25ba22283ee180e200026063c4d09200000c9fccd9918cddb6318ef5963ad47ac1fc6be4a0df0df202, 0x1862f9c5b2f1373670c33d2290b4c7bb28e62f4b61308730f0fd9140000047dbad76cee9dd81b23030f5b0be7163fd5c44812519e2a1bc349b508cc8331e450003ad76cee9ddbc27982f9cc81b23030f5b07ccc999846b8b, 0x48f42b4e0ff146421e0e9d8ab1c975d237c701051293a99338700d122800000e66cc8d29acc9f6318ef1d44f17c06dd6918964e65db0c3775ad9dd88d0f8389309b933bbdc31114cf6262628e20003edd6bb6774eec0d918, 0x11b9ec4c11437271910c67defb4cc819332e6707d90821eeca1ca558e62f4b60b5260e864312301a001d410f21e00000bad76cee9ddbc27982f9cc81b23030f5b08dd561edc581664b695de645767accc799c0caf6f4d849, 0xc0980b59326828de98c415848d618c80dc0a06c0000107999b321d00e113c0363ae1ec9701604bb1ac98cddb01ac99ace0d7c2d36f2f2d6aad0b3fe8bbd0d28160be036eb48c4b21c5aadccb8b76c30f1bbbad6ccbc3dbbb, 0xbd17573a67be5bb1049b5ad0b9fb0c098058389683ca9c542c1f58eb1a56c71000002cb5d6bb6774eec5f6ab1865ee7250d8668b93d1b13101e67e46434a3880057da8dc2c6180069ad3325e7464e0b0000014d6428e2b2e, 0x3f71cf9738d16046c66204ac2388000014d6428e2a5265c461803e965b813016b264cfd00dd9750cde9ac2bfccc388c99976c251071000002c4acb90a65c461806e464cc658c0be716eb5db3ba776e2b5b399d56059a5721, 0x61e5ee7222e4f443ea24f63f67b168f2e71a3185a8eaa94388005817033908a000002c993590a38acbacb918600fa596b68e2aeb5db3ba776c4b720166f5813012e2014389683ca9c54084026807c620c7ca7918ecb64cf6, 0x7508649300000365d931101d43308cae25a1529e50e52f00ac8c80000233075312dc843ecbb26a96c098797b72d52a74d9e07ca80fa4829f947cee1190000048c3004d6428e2b12dc965d973e964ccb78ab681c445061b02, 0x1aa99332e9b846400001b2e9ac851c565cfa593118dc8c49800e215096d2f90f23254c73923590436beca24ab208d29db056b687100000297d2db0a288394634822fa57cd2d4a71ab449322ba3e7727301207c3d8a9800, 0xd16d032aa2095f2dc7a153001c848d9c39766d8a980000266e0b3e9ddac1476919000338768ed000da8c200e1e4ffe0fb2665c83b8a8ed23239587ad99b63a94f5aa1da00197326308038795a91d46448cda7246a7a6e919, 0xca2b65797f02458c47c7d2c40012836f6fafe0b009fd60df3519fe70d2ee5486515bc2e5117f9ea138ddbb42b6000a88ad15a00000d9716039463153024370505482a60000099b82dafb5190a7d2c987f9232a79af25b52, 0x1662cc003f71922ce720b3000d60ad96236dc873d95b001ac351a097f05835f318cd792da90329dd9ff45b4c68174b2ae0b676ce51032fc56cdb050862c52ee5ba2c22045e59ef71f6588006a3d60941b79de7f05804f8f4, 0x8de1b80034add37a2eacb3962878b1000002cbb586a341254c8ca506de3c9c499b82ce198cd97214fa59315b58639d6410d166cb571ca2344bf4b124954152f934a75a3388ea64b694aa2f458f5b856c0037fe2658800200, 0x38a3888cea364ccbacbb7ad61afb89604c048260b3f82c1ac943358cccc6702b187d254cad8d7208ae38ac0b2c59af25b520653bb3fe8b966d31a022cba57972ae0b676ce51032fc56cdb0561710d0e83906ed6311047877, 0x23c928389d61a8d0499b82daf98cd9765c429f4b261fe35c822b8e2a54da5162ce83edd22b41dbc995015b00000479250713ac351a09d7cc6335e4b6a40cb45b40c9d82d07cb31f6e912b2bca4899c3c1530000053590a, 0xc308481602f9662d4884b13dd430d2970b3c4e6bdf26990dd9d8afb48a7715a2367075ba77c112d468c000014a0dbdbebf82c027c79389d60df3519fe337059293e91f6285d21825681c8280ed76a924af82f32516017800, 0x52001fc16013e3c9283896f8440664d98a0e90c104412e0d95e0290a165814800003a8f582506de77b5f1df6fa56d8c8f2712825be1fe630464cdc167f0581c35974a4c95973e964cd2b90ee9bd17573a1c3e5bb11ad67e, 0x7f0580778f2859b81f89670cdac4fe83406c00000bf82c027f586a3412c6077ebe6b165d2932565cc98d1e6bc96d48194eecffa2da6340ba57972ae4ec16ced9ca0f65f8ad9b60ac2ed084302996654c7d8fa748609cc036, 0x2a756cd180019c9e0a9800d47ac12836f3bcdf0ff3f82c0e187794370748f58c1a2ce199f80fa001a8f582506de779beb7c3fcfe0b03861dec94b3eb16eae0c2738006cb144c886aa225c000ce4b4218006a3d7c941b79df, 0x63256f02829160318d1b4ae437a33a1c36a8d6892e7ec31bddd225630484817ab47723b4d20d15412d664110052001ce1e43480007935864b9af25b529dd9ff45b4c68174b2ae0b676ce597e2b66c25e161431f548c89099, 0x679a0817800e09766ec3470520000d90a4d602592a5203600000b2638acb9293250530500db7ac965dc0d80000271529325c058135926b65cfa59359750c3883737a6b1a8c796b07f0941c316082c66c8cb18ccc825c489f, 0x1b0f015f67b562f3de5d1c438800602c0811c710000360f2cb829d868899725264b80b025d868f94c373dad885e72eb41646c633fe8b676d0305b2fc578b19b06e0018080d83cb2e4281786e0000be0982f001812ec31f, 0x68f761ec325d8776f2a1a37b4ce2fae85681a299860c637825f061ac6ed22f8b276b79d0d18007b056da068a6618318db52cb7825913e0c6268c006e7cf656c006e77c1b0f2a6526822cb44f0966a4640004d7b411f2e8ed]
private def sub_c_0_4 : List Nat := [0x3eec9af49e40016fee61a763b86b341d46387900031e853a0d9c33e64970aea5c1ba6cb0ea000b7fc1364603b97729f0708b982c81e9a78539499c1c3001b9c1e6c3688d8f04e896a8d07315db346c8b159b10000072983c, 0x4340030d60dc0f73b003196419a341e846c0cfb92e6a6accd30521a000d2377a19000004f2202bd3b6627ec364cf85acc13d094cd0580064ac7702668638808001c33c8790000013c971701325bd3731931e4000007751e4, 0xc5bc75aca1e00000761de943cd66b3685cc488d9c348d78d3f4ba2ccd48780063bca4d59a3e3a4580030067e63e88c005e9cb486710a1a43c0010d2fe4340030d60d434c618fe68d09a098cadb678d7ae7e01cd2d5199609, 0x43482c001e4417c110f6040528df34318c4322e119e4000b31ac6b246e000f26ea43c0f4fb84b34f0a761f2a670c7f35e543a8d073fa1e00079105eea43c0f4fb9a7852c7761b1fc3475105800003ba9c89e4bd3b659321e, 0xd0ba112710a43c00330684631c7310a4b49c00067554496000a6e6863188645c2343c001bf94d29a001fb94d29a000c200e299a3f5394d75cde53a9b71e4ffd6ec2629a000009e4ccd7a76cb4889fb0f313266b373310f1d, 0x196b5e61be399888521e0007933365f416c950f6ea62e0f4fb84b34f98b61e21648968e19e40017a79566b49cc618fe68852d499ce8bca8d012d00063cc94ea320673782eae534ecd75a3dd249c0030160443d13c14b23, 0x2c6609beeb03bcec4ff0f2756e0e163801a6139da1ce727b801a04f7138370871c6b0881521174504831ccaa10e09d4b25a001aa82784f0000078783cb7f808fb84b63d834d9ae636600000c8b82dc3ce6b25c058118c1cd, 0xc08c612d00034f0a59c1e4001a8f5f2506de77f581de7627901e667cb4878e6dc464a6cc4a602c08c60d98000020f33366789f8f3879b34b47dc856044b8c60d9800c71855ed25c0000f1be3f82c027f51ebe4a0dbcefb76, 0xc799fda0a71001a5d34e8ac78d0534800d2ed4b45269000c60e1dcc638c972fe026470a5308000038578e621598d4227d0ede8da77368572292d89dcc64a9700003cccf9990f1cdb898370832563ad5ef334f69d938f2602, 0xc74d29a166ec72d513880064bb0d34e86d0fb9f35a71b94cc6e5b1dccd8e9a5347cdd8e5aa2740009a773e874e2c618fec4c779fb29b454e200138e86d0f9aef9666cced59a4de74e200138e97bfed05a963c4e20018cb20, 0xdfe65278001bd35d275000d27426836be9c78eb38bbe9d0003476897f5a89a7cd49c400356669828d3800003ba9c883d09669d746c33a943b7a271dcc0f40062dc34c978e274c209a538de4bf5a1f73dca66372d8ee66, 0x6de77dbb163304df7581de7627f8793ab7070b1c00d309ced0e7393c0e3f37038952573a15eea72248114692068e5da4a744ebb9b3334e4e3702ef87e21687c8b4b789c9e0f5134c73b893e274000e713e27c00033a0fa7c, 0x71288152117948a18006c367fb9da8e88d14d119960e4e8000d9a5a07bb0d9fee76a3a23453446657001e8000026cd2d261c080f53a5f3ba979e4f9be4fad017fee707a000009b34b49870203db98df1fc16013fa8f5f250, 0xca8a18006a3d7c941b79df6ecfe0b03ab09cdf75837c3fced079383dc00d02789f2c6609c4a1f22d2921d2a404794d448006f8fe0b009fd47af92836f3bedd8b19826fbac0ef3b13fc3c9d5b83858e006984e768739c9ee0, 0x768739c9ee07129841ef0464b342e6607c9aa487e27450ccff7392d6a20f40037c7f05804fea3d7c941b79df6ec58cc137dd60779d89fe1e4eadc1c2c70034c273b439ce4f496e0068e5f4468a13c4b519c3c25a00143289, 0xcc561c8512d000004d9a5a4b80f733e68598d422792db990ac8f391dcc9d78ed0e07a0006711e23c0016632562f80803a4b25a000d9a5a6f8fe0b009fd47af92836f3bedd8b19826fbac0ef3b13fc3c9d5b83858e006984e, 0x7f0581d5b83858e0245c24cccb81f499b82c139da1ce7602644f96330434dc9e92dc00d1cbebc6b04b4e6d5ab2e42d9b6c3c798e48bb4735b238d980019c9e4968003669681ec8b65d65f73ec325a8890f26907a002cbb2e, 0x672a908be152828a0904aa04e90e20087105949258c92555653b2c3192001fb8c9192000650cb193a1064800d551492580019c8790f0006d4610070f27fe754f793a9c4878002506dedf751ebe3bfac0ef3b16f87f879376, 0x6f87f9bb3f82c0eac273b439cec04f963304779d88f27070b1c00d3727999701b319273722615c10ce464800ccd22e123e9337059fc16009c941b7b7dd61a8dbe1fe7683c9c1ee006813c4fe9272e58cc1389b2e87b61e3c, 0x41e48bb2fb0df499b82c2652836f6fbac351b7c3fc3ca16380d7c77f0ab39ca994da38ca19738aab9717c0cdaa23d8c40beee92e0655556ba26e2540006726d196001ce2d619400245c2407ba8f5f2506de77dbeeb0, 0x41e597d87058cdbe943cc9b51ebe4a0dbcefb7dd60df0ff3767f0581d584e768739d809913e58cc11de7623c9c1c2c70034dc9e92dc00d1cbe54ca6459a38ca19755c85be096ef62ec1f702f7a5970170003380b817, 0xd7c941b79df6fbac1be1fe6ecfe0b03ab09ced0e73b013227cb19823bcec479383858e0069b93d25b801a3977123be45c16336fa6120c907965d0f6c32548a09001754845e554c2a6b38d704c168e32865d57216cda49017, 0xb2e01c850e264b7a773ec37b0465a068a68376df06886898258de0c347a4c7684d052fa751eb07f1af92837c2c1340cd8173fc87d19b6f29c77cef0c92224a84f088d6205c006913fe4a8001e6a064c4993b11920001eea3, 0x1a2e880c2a67bd464f68aa00059500018030001f98a31af510e68002a23746e800e09c170d6687c0c6f0b1b3000c82f8b276b79d0a7000230f95f430daf84c800639d2c4c400118814c1e0157b1920000086e64c06c1e222, 0x45f399d5624c420ff75aed9dd3bb779914d51bf20f0d6244371543f67b36b6cb10ca48dd00045b64c7224fbddd6bb6774eede13cc17ce648c0161af695d9eb37b7a6d23d0a1bba71e0e9d5d748df1c04155530e68e0, 0xe1e3272a3224eca015c320ca6d1dec0be732e2b5b098146eb5db3ba777aad2e932c346cd933e00d97a6f8e0968ccb9adb1bd13a1f3a60c680273440dd38c72c7ec38a6a5cc9d92ca3531031135b0202a7206c001aaa4e0fd, 0xc40526d2bbc767acc6e9aa37ef6f4d98b86a91e8569c154f074ea185d6072c23c5a46b12a60e00d8001c56b617ce644e1324baa004c3ad76cee9dd9c63963f61c5352e64ec9651a8841889ad81015390a480000235df9b25, 0x7221b02686c0000046bbf364bc3c64e546449d94065368e4c49961a64d7a597346d0ed0344320be22f9cceab6b79d049e89715ad84e3d87c18258de0c6718b8a71a6366ae0427041463fdd6bb6774eede13cc2300583631c, 0xc35763013471558eb5935815400000e02bb186814ec36902aaf48dd63a2a80062dc35369a0e8b680cbf05e30630c8f2e0dd000d41a25f615400000b25e1efcc6b8c9ca6d1f2a3224eca0098932c34c9af4b4665da1f7a6e6, 0x17d2f8b282640034ab25d64c61ac696c7799f1d5cf3021c46e8be75ae2b55b9976dad84687c108ee9dd846c8a19484c4b1ba003518f2d60fe35f2506f8e18b064de2487f75b893fc4a8446b1707b815229b55f4946e800, 0x1547fc00001c5b86814ec3154c946eb48bd2d40adb41d15a25a032f6af82f183516479705500064a0a7618061ba6cf4b69ec72c71a3e3a1ba00000becb9e8d49949f293ca0e49be4fb3a0d980000327d1a918576bbeb6949, 0x6ee4ee661ff0000041e2cc69113f61807444da4ffb25bd3b9c26a18be3730d18aa6738c742b286b59d0268000020f1666c36907fd92de9dce13403b6989e889f0bda3462a90c000078b3003b6989e88b61e02c08f85ed1a3, 0x14860000a8dc428c87a437d242925ca23ff46a6153599890c0057da360292580021f8695baa943d68d144c23e1525218007a88a114000d552f51400018adc470d4943c0025170b2147ff721731c33307ecc25712a10c000, 0x130ecce5c3816c4b2306f75051cf729ff0005445b0b6001b91f490a38a134ffd7d496b2005190150976621f06ee4ee719c5000428e284d7d3c2e512183fe640544e4166974054c43fe0025170b214fa4269ff43090e9dd46, 0x59d6bb6774eede13ccd37a734e8be732f6e85247715ad84e6ab1262108c322dcaec9ef1bf3548621c1cbc8baccc5bc1e2ebaea65231c0345624d7b08a3d0c0001cc4b21aef724a860003ad76cee9ddb8ad6c2f9cc89c, 0x23f5307ec041794d49d8ca98f34ea224002e0000b3ad76cee9ddbc2799a6f4e69d17ce65edd0a48e462d2bbcc8bacde0aeba47011f1d4c2a4060703a21a2060003ad76cee9dd8be732e280b47317a5b1ed9662a5429e0152, 0xdc01c850e264af62f4be0dce3b6f8919681a2b44693682d10d8ddb3478259c6856b79d00b8be75a0588c38adc8e65db300d6c1b04c09c774715ddbc22f639de61ff7b7a6e85303d39a750c0183970e07312c0c4052ca52e, 0x1ae462f4baa6205a36d517a2b3d87300038814ebb8e20000047feed2f42700001700a9ac04e0d64acfc365e90dc00000918814c1e0101b0d8001ce01b036001f301b036001599956215fc0d800002c99f481b07888acbec3, 0x520429d2a521cc0000099332f21885000002413670d77e63fc8c09c1c4398a4abb99a77076968db442a8acf61cc001ea10a214003554b4214003554881da000009187e635f6709c1c44107fde99653347315f1cc00000ece, 0xb2e03ca9463db5b3cbd0c4a2db70544e2100654003d42f45e8006aa9605e8001681a918ca9000003c3f069f72580007300b3304648f800003b386b8a37e63fecb8c9e2b02b69eed30f32c8c800003b38518ff20839b67f19, 0x2760fa4e038a00000997326640d197a3cbb68769b1a0d1fc660ed0008d4cbd06362000008c693e3b4768003ee948d180000203c8c59722700a0530732a643699932d65ea8c8c93cbb6a5d2c7a086540011860f02a01113, 0x4b697f93a35bd327d88542362000009185e97a64fcb26215e4d8800321b4cb58ed1a86c76d6cfa2a3b400001d9bb2cb5993362b1e4fede39696cd88007873c0e580000264ce299736341a704f239e331228b04932b4d8800, 0xd98353655402a4000009a31da548d8c63db5b3cbd1fb3977a64f9871da00000918964c40c3987000004a91ffd97b36a15794b661cc380000254a31edad9e5ea8bcf63fe0008c2bb5df460e580000268c8c6cbd9a6c767987, 0xddbb88aa92f2a4600065171a85a029c63018000b280c018000aa84a3a3ab2140c1308a64aa00c018000d880c208a5508ca60180007fa9441b294d880041bbb57d8e52a4548001657ee803561845330a0f42392aa4bcaa4a5, 0x1ca31abc8c10000042530549257e8ab4b5f676122d170d4001d404a094000b284a094000bc15c28145c2500000246029a90db93d8061fb1c4bed7ed34018001e180c018000356ac854eb00836e06b06f52bd5309b8d06edb, 0x2520000091801601548053a80b1d64ce0a0c914afd8a25e00000853389b892da5f0d550ab62c75fa388608000025e17dee24b75de702c70d4001741180a6a40e204b0181a860d7aa3073c060000021297e8ea2fb45572eed, 0x2f07157d8e5230c40979292808d4e78cc3b65000000161e5e0e28e5230c40a05069c2b89e6a4916b5c4edaef280001fb1972fa57e6f5717e6fa55bac8015264a000000c7dd8f61ad79c7d34e50ca24a71e6676a3a2b44343, 0x6819bb2cb546397f4aa80082644f61b2549cc7f42314672c82ea95400015f54152000ba005d0e62f04f0d12f0000048c06e23e4b0ca80b1da71148053019b68d70c128064cb592f0dc00000cde280b1ebcd4248a50000001, 0xd2b992fd3446c794afdb38d099658a31cbe9738a715c0004b19284b3ee44c97e1ad8704ca9664cc7c70aa155bf59ada9dfb649a0d9cb5bc799b9aa155000db4aa95500054b31e64826c96f7dfebe0c9341b39c79951a6338, 0x17a609ec32b8b7cc0683d086c5b133e38b94b2be3a6bed118d66a3968b0ae000cf97f58f9cb0017c6f9b1f38a0019c33dca26c400413d86ce590654ca77d19c34767cc50c01800018e72c31a300002f4c13d87732f88c8, 0x327cc0000c3504f61de92b9732f88c8cc86019cb5bca77d33a34629d0853dde6b9cc70ae000191a5741e84cb46c5ad652ce8d11c85e5300000ae5e982660341e84362d899f31fca570b2be3ac0ed118d15d397c719795c, 0x2b8600df1d15fe7a0ffb3941ba0d9c33e6c174d91f25b9d8011666ad50cbf8e15c00000506a0d000d67416846c4ce740a0d001b0f2a6534ecd1daf5d23fe0030d41364ba56f4ea84357f0f40000029f4e88000026f8df000, 0x2580153580964a68c370000dc4b0aa95c34708cf461abd304f73a116c59633b363d10d5b1232fe397338f15dc0e4b000657cead11b1e896a999b12b1a66570108800003b64f40000032f0d18002aa4b0376c301668f0d413, 0x487a2b443546838f0aa800d86d0095a2cd1290c000014809000071c63cd6787de966fb9deba6948000000b59430000966c32b894af4ee74d3a56c5e8868195116341d128440000164c5700040db2e55400001e1e4b00006e, 0x522a8d5a52245a000671dd3ba000eee213ba0000be934b5a575e5d8c1ad1d2d000002d4b1e66768375f61b18e1f81192a5a000d4da1e7dd16ce5a067a49c000fb8173ee0003712c2abb0d08e1a4317a41f806481b9d34e63, 0x649ac9a3e53c748098e63bc48605275e56999d33725acd6c9f8e22d17ce2903eab732e2f5b0f423621449c4740e0030682968f8e98e62464f8ef29eb2d87a8c796b07f1af877a502c07751022d414e244729610fac4b3c11, 0xce8c9dad63040e000bbec3ca0740ca5fbbf4d08bb8002efaa1a55facdcd50bb80025202c94800d7980b025d8d64c61ac667c74c65a3e0501a5540006e2aa7de06a070dc000aab250dd86b06b1e431b0c03029c05812ec03f, 0xddaf0aab1e0964a574177d50f5db6ec3c965dc006bc64a55425977329a3b35ae6acda81ebe746b6ca3189770018e73363a68e65335b4ad419d0ca00064a55425ebc6b199b1d17740faa0ca6c32ee00025e8ecd7599a53d7, 0x4da000009dc4c20008c3078048b52725a4b83fea401288b12c7a22d0000047f8ff0000046325c00000472a5a0000045824e000cfd9b99440f116258f445a0019fb3722043585207000ae08230a3280004a113128000fbb25, 0x409bdf2299d3730b63398f378ec972c7317a5b2411308789ec003ad76cee9dd91860f0299f89b66f00930a6d4e89e4de51daff19c4021c4b86d4e69db92a2d561c6036a000009bc378000009934f200000ada4e800000978, 0x1d7522bfc4d024201342824083d8b0ca7889b700511410200000eed504000009234fa001d6bb6774eec5f399715ad84687c6a5a2d3dd0589aef1618e759072971ae54f6001d6bb6774eec5f399715ad84687c71626c7a065, 0x8580d82cb8010d5ad634df2d41640037c1defe07935877259c281128583e84c953abe5840033f66e2047f994102001c56b667ed4b45b2fc6e2f9cc87c11acdf186ab63182dc5a2d1026d48c30781426e0127b49c9692e27d, 0x70ce1cb06d13527fb75a29712dbc4f9df3bc587589826ea13847b830b2789da6e006ce00dda9b55e2196345c9be2b4b54a812c6d4003f82c021c2c859001a8f582506de77b5f1df6f87f9fc16070ee187916309ce0dbac19, 0xbb0f69a38aaca69ec003250dc5df5e09466e7a3016040266d75931867f9ef35e67626d2b1854f64e8b4003252ee25301604d641bb5e318ccec65a95e8699749a381367fa2e016053eecbf1b881d463cb583f8d7c3bd2837c, 0x2cf0f608822534a50e5800d7da8d1011794ea5000343d179f4d3b34cbd85da9a8f000a2d4634165fa2d46000cb79733ce7a6a6a3000318cd0a2735b4a64f9d1458006a4cbf45a890000fda25f650c00361b25c34c5f01604, 0x64994d102863978df120715184a989887c5dac566bb93960018c31ccb8a30006a3d7c883026021e4941c4eb070cdf1c41fe7f058077a8c626ce547de5396cbf35b27ce8ca312e2f698b3f0b41a0fa19a0c9fd09c93358917, 0x6ac0a54360a7b1c214ae2ebe34cd91a8c48600361e89d14d1997b40c178df2931c6a2ca05933cc159d38462e646d6b2e2950000077328f000fe0b0386d7dac351be97e6c9516e8dd869ed8f36943180b025d8052829a3b3c, 0x6eb2b427380246ed069ca139c2d8000ce50ea1c000ce52aa540036a308038793ff5641a140ce952a001ce2ed51800382705e0f8258d31bc46a1800218bd20ff73ef466fb0f1bdce661a2745346486d0147e52c16e445933c, 0x1a8f582506de779beb7c3fcad9fc16070cadc5b1cc76948c2741ad6219834bf0132a1eb28b600000751eb04a0dbcef37d7f05804fb7c3fc3c9c483fd13b9f5f2336b3ba4343861dea545b24a50e3ea166e02cead758982, 0x690136f4b5039800000ac7246000e5bf82c027f5837cd467f9283e97e6cdd0c6c3bd20ff7a6e7486cbf45688d26d05983446c6cfb065cf6a98e704a8f72376014cd050cb3c3ec1a88c19a0c9fd5189307e5f164e2db3a0b6, 0xe3ecbd43e8a6a599f3331c518002fc6066a3a5b32a87001afb51eb0c35af3890f24a0e27618aa68f94f1d0dd440d62ed6653032dc906f7748a8d4d2944940030d6396b1942ec70464ba5806ddbc0c2a86ebdab982a800001, 0xd10cc1a93446ab99f06341bb8c62f9ea0a229b6dc8dc17e5a367ab356600000ab3566001bff0e56600147a98de97a5a82a6000005a4298000fa70d1cc518554099a3518001f4e1a399af3583866f9af9c43f3e08928d19e8, 0x64f7c561000d7999733b58c74d1ee934d6997d33a31964f7c55e000d789a773d68cf7a1d11b34c2ed61ab66556a00361a694d20005b3e9396fcd466e1c35ac1be6a33fce1d28123d1a68e011e8da26a407ebce3f7a597e8a, 0x69c9c562000d78c631d1be3a2d3d7fea8c019ecd3d66cd4b54006bcd86b10df1d15ffaa2fe2c4000b0b1cb47c7594c592bcbd37c5a235764f7eaf9e936399f7645c1677c230b2c4001af1ac666c74d1ee934d6997d33a319, 0x1111a56d000be37a5ec6bc63181ef9e96262c65a38b2c79999abb4ecd5a4f3eb3bc2dc1f842da000c9f3a5f369599f3331c5ac000e5be916d8694639154c48d59ac458800361ebc56aaf16163968f8e9623185ab7a6f9ea0, 0x2fbb3d602c000141b66ac090d608752c0001336c56cd5d0000c200e1e42d4755aae16a36a5d8a580b98000015f6b74006c3e093435e6b06f9a8cff3f82c0e19282d6be39356d63bcca87dac63ac2eb3e0d06683213b5883a, 0xd517f33dd66a265f6de2dd51bba146800002a35468006fea354680060bbb7712fb1cac3d602c9198b997428da8d3756428d001c2d61cdd5d0003553f7400610070f29a5b306a6cab415017eae6000610070f25ccba146daa, 0xe08f626828d3467a007de9e3f11997e8ad10cc1a235556ab003ea8d001c1f0be09634b0000325b9f71304e16678c8b18ab5000b11f48b6c3472d4639154daf3583866f9af9c46a33fce1d281237e7b0d5aac95b46f8e8aff, 0xd79c11ec3215acb1361ada6b1a59aae66c0f7d191b4ccf99a74bae60018e70b0b2e0fc216d000e09342f4bf82c027df4bf334603f8fc4665fa2b44330688d56e7ab550c1f562000396fa45b61a518e45533f82c027df9ac4, 0xd87aa2fe2bc5858e5a3e3a69f74d8e60034eb57439a7000bfd34ee75cc00146be916d868e5a8c722a9b5e5e95ccacd5e2c2c72d1f29e3a5d0b6b642d66397cd38b4e566002f4b44bcad1d9db5cd0b74d91ad64e2ba0005e9, 0x566002f4ebc6e5ac98ff046b0c8f1d67a68cacc001e837c74761ae6d517f33db1f51a001f48b6c3472c91a8c722a9b5e28d5667a0df1d1d86b9b545fccf7598d3bd8642b69ac69669b99b00e696a8a30006bc3d06f8e8ae6, 0x772348328660aa691cc4b7a7237d598008731a47d888304bb4003f82c027dc32cd0faee61c9821f6b54005e9d797c499328ce9a81a4b58d2cd571de3abcacf5a3b46c2f70336329578002f4ab3be24c994674d41a59aadfa, 0x87c0d9c00ad132a216547b5df58a7334c4db5daa430651000000a5b5de000672885100035f6a3d61af3893f82c027dbe1fe70c94077ec3566cc15e64d6e5ac98c7049a0d631de676478e90fe1768eb557683b073ac4bfc1a, 0x7d272c5b61a518a20e62a67222d8003e9b9d8c31be1ad47ac12836f3bdaf8efbf82c027dc337c7107f9c38ef246fcf5e71251b7a5599a3805b44d4f1f661a27453466c6d5da8e66c1599705961d62609ba84e11ee0c1d9e2, 0x352fd76bde9dcea1f59318d2d99efcb520100019bab7430ad8345e99da900032810002d9f4c2b4eb73346a8f722479f0ac939672c0000139672c000ce39672c0036a308038793ff6b2ac834281bd2a14e58000024788f000, 0x64199f336316a2d6345688664d1304a8d001af1fc16013ee19be3186e5c126869e88d73c1d03bd62a3000630b9cc7d428000ddaf2e60087c268c040000020200400019c020040006d4610070f27fe0240340d010c9787ed0, 0x417ac98c31f6b18ef33e85c7487d8cb3968f73eeab4cba5c12682ed0740ef589cb001b0eb36bcc0ec659063cccf99b42a0b6b0d5d9c639ba8d3b35271682f633eada64282c003e950a1bb5e3f33467a007f1fbd2a3303b19, 0x834d1d67e0a56600192ea3d7c941b79df7f05804feb06f87f9c38ef1e5a49da1ce022ed44c88658d539590002a2044088000ca31e5da810002d9fc16013fac1f4b866f9af9c46a37e7733269cb0ddaf140e2d010a1546ec3, 0xd09a0d91af4001b0d9ce54ca776d3b34764576178000c0573192aca00072d928b67f05804feb07d2e19be6be711a8cff2507e61b8bbebc1290099bed1e2580b0262d630c7d1b9b6ccfa1718319c0aa052617f3fa138332b2, 0x440c037ba344985fcf10fb55ea90fe96309ce0c43cafa4a199bae927680d8950a9da7b89dfb9735a21a7501a1bc5aa8b0b6000544548a90001948bcb760000165621c2ab31783da6d2bf8002f0052bd341e84bb46c578000, 0xb0043f6984c2b4001e184c098001001654825691c84cd590a0c229955b3dc260007d2fcf518f2d60fe35f0ef4a0df1c33872c07f9c43896de27cef9de16c72d92ab3d1bb0d3db1e6d38097f604bb00a4eea09630d1f34653, 0x53200361a69ad1b9f3de874468b19c345d0b94d9ca41000cdd0c177bd20ff73a69472001663694f6731533913980036e1187d2fcc3761a56eaa55815a4507c1bb93b397b4cb590fa3739dc0a09001aaa499cb00031470a1e, 0xc06b5b1b932651a5b3a6a055a0035e5e9737b9c09a87d64c634b667bf2d49438007d22d9049ccd788e5d6bb6774eedc56b617ce6755bf32efb0d208ed2aa2a9a3e53c7437442b58bb573b329810f623225920d92670d5431, 0x17ce65c56b611a26233c9537231f22b060002f9ccb8ad6c234328496060008c3070d90299fb378042025d126438bfa4cd7f58639d3eac84dab8e731db3b0c00000013b0760002b34c33997f00000291559800d78a1ef8e02, 0x60c1582b00075aed9dd3bb784f305f399d57b701d0567fa0c40fd260ac00032056a70158003ad76cee9dd91860e1b20533f66f00981e4538cc1b69a792d665c87d194aa2025d0b5618b9583000002c458600075aed9dd3bb, 0x672250003e916c824e66bc472fcd4c9950d8ab5929b5c0581009b1867f99f3de6b0ad5984080067ecdc4a325c04c6702e043ee1b02b081cf79ad89b4ac619d1938560007ddf9923db8c008c307814cdc4a325c5ac4f42e30, 0x16c824e61b566e860bbde907e900030060002d904be9399af1c56b6db8fcf16894594f843628764b81009b13631a1733b066401581ddc36726d4003e9c5a2d9049ccd78fccca977d8773076a69dcfa1d11a2c670d1742e53, 0x4d6158003e97e62d85f3ad715b7355b9976cee9049ccd788e440e2d128019653e18050283628764b81009b13630cff42e30cfd99d830560755999c9b5cd7adc18b40b2a0180015136a6d4003c336a6d4006aad4c6d4003e9, 0x689832efb4167b928048000a2fcc049953d003c030560ddaf1f48c8826a2146327be6204003f3012654f406e00c158d1f1fbd26a768c02d79c42c4ddd190cbe09a880a2000030560dcfa428809b9868d5686c01200192913, 0x1c76e615de3d81c288000ddaf0033e90ac0278edcc2bbc7b038090000182b06ed7814404c132bb81d8c31fcb2024000810a2fcc049953d01b803056347c7ef480fd78fa54428d588a3197e81c0f7cf45688ceec65afb30, 0x2461bb5e00900c02c02bf31da14440894d8795329a7668f8e498b585859614436216c003619b3b9f8f2ea9326946f8e8de45cdaa04a000d7820703eb2630d631de59cb18e99e881001af0aeb19d018f33365a676d631c881, 0xc040bc000067d21bb5e00900bb0c2892f0965480480000c024058050ddaf091be97e63b4288b61298e732e57676cf341a8864269d74051000fa49186ed780240300b00afcc76851102251ac696cb18e96133e510250003e9, 0xd8704c5b652b80ce18a674cdc4c71be2564ea26f20b6000cc1995fa2620030d32505e5502592fd8704da3b3cca7a099ce833a8bd2e9dc16bf9d336894c6f89194351bc82d80033465f7ec4a00064ab318ba7b05e1440002f, 0x1a8dd6401a835000335d095be6cc001c4230a4006053db46b8ae9a71826ccda9a7000f0e7b9b5000004d99b30009b8fc550366000009a734e000d81b4a0c69c00001da664cb5997aeeb1d64d062ba0030d32505e5502592f, 0x4a0df1c3ccf31c7fb901e943ee24d9a812bfbdd1a11624aabd5d4b7a5047541510350001f4e1a4ecd88e204b82648df9b45cecb24d3ea3d60fe35f2506f8e1cb04cf31c7fb901e96de6cc4fa813bc65cbeef72ff6c48b163, 0xba7705949b3000fa4030090a22db0d32505e55361c132477e8d4654ca4ce5a19d45e870f3c1a75926a0003e900c02428e1a64a0bc9784bcd62d8aa1c4d8704c91bf36707918a339ce994da4e683519dd649a7d463cb586be, 0x7726089011696e6cc000067d202428e1a64a0bcaa0b6b9412c97ec382648df99a86177bcd9b39ca8ce1a068bceed4964e68c4a69f51eb07f0df1c316099e7a50facd13eee4c112022d2dcd400064a0bf61c13d067517a33e, 0x7d202428e1a64a0bcaa6c38262dae51a8367953295c2672d1c592f4d91707840b6000fa4030090a26a312637c34c941795416d72825ec382648df9b386299d1a4de46a39dd649a7d47ac1fc6be6f8e18b04cf43ee216689f, 0x59269f518f2d60fe35f0ef4a0df1c396031c7f9b789fa0e77d36a79b5e350d983883548c65692768ac8e70111960e0000660a506616838070003645f0d8a6cc0032505fb0e09e54ca4ce5a38b23a8bd3645c1e106a000006, 0x70001fc16013fa8f5f220d60df0ff3874a03bddfc1a1a548c1ceb1304ed0438d339c7061eb9322e704003e900c024288b6c438699282f2a87102592fd8704c91bf33509d99c33cd08c519ce74cdd94c98e3764f79197e77, 0xc3504d929237e7b0c1792f096710aa0b6c420e2e034767994f41339d067517a5d3b82d7f3a66d1298dd945e4bde4af3c2c934fa8f583f8d7c941be38670e580c71fedd741d36a79b5e350e08668327f691a4c76a344e7481, 0x41200000a6e3d2000e0d19098790001a73822025d2fe3a8002bf51c3e07040000154e69c006aa32664c000e12e724cc98000020f08c307815008c86d33265ae8c8c91012e963ce648a96d3757fadec245b00000cfa404851, 0x4a0df1c33872c1b44d49fe6deaca889dea4613974a6d4f28b20d6b1b72198b38dc858fc246304506879200000026c116000071009f480601214491bf3231b72050b660e64cea57f4dab74f208097482673223000bbcf4d6f, 0xc04c4f41684628cf1905c0ba5815af674447a8f583f8d7cdf1c3160da29039038813eac8272cd2ff8df12b27c4277540838000019f48090a386a09b2507044d89e84629809905d56738174133c80448df9ea31e5ac1fc0ef, 0x66fb0f29340446002f4ee7c3504d11e82cead69b1e74be79db44b5b6477758f92b38670c0061a8277a59e362d079d9adb466c77d33a688640c8a10ddcb81749ab339c1593194a23000024033e97e6c9428e1a8260e201113, 0xdcf86a09ea3d60941b79ded7c77dfc16013edf0ff38770c3bf4167538ac7da2363c0f73b3b68967cd7ef364a6829daefcd04477e007c46075ac4c13750767894338059e88c00223c42d49a8e42446002e232fb9cc7f41630, 0xd625fe0d3b91a434433055348e629ccb81be0e4006b07d2e19be6be7100e0048067e6b30d19e8c357a609ee73877c726a23678d8b41e76640d8f03dcfbe9a218fb5d629927823d89a0d01602d5669845118003d070ef8de9, 0xcf0bd17fdced16cbd20000827b0f586a3678d8b2968367087d9ce53073732f8de437c744ffb406459dee7aff6618041c800d0704dfc16013fac1c337cd7ce23519fe4a03bf26b20c0f73eeab14e08f62682c05dab541d839, 0x73a093b654ca4ce5103474819358fe07b9c9a77ba344985fd492a43fa13a90866d24a0a0d39759e34e5ca6e60a379649d9a740e4000013b276400675cf0d0d3700022e3f257a6900104d9ce83b997c6f21be3a2d81a0df0, 0x3ff7a4a767468d8df12131cd8d3994e1707200209ec3d07a119f362362d6b92e526462cb826c8ba7705b0708bd39d30b3446517970cb4c36200003413447b0dfc16013e3c928389d60fa5c337cd7ce23519fe1de0e091bf3]
private def sub_c_0_5 : List Nat := [0x60e64cea57f4dab74f2080974826731d40000e004806447b0c1ca98bd2d4373d0ed03a00a7341cf1a299db40ca40e400654ca6d019ee7729c00111ec3070019f4e1a8260e56fdcc362d6d9cdd5ca994d3b34767cc8ae05d2, 0x720e0033f368e791783391db9e1a1e93d0c79000039070019f4bf3827c774061a00ecec76e31cf056d981e400000414ec300e015a8348bd2c96ec602c08d1ded2f4ca7a019d8070000e76e11801248df4bf3804b32050b6, 0xa1c53b40806000790ea653ca80e41c0067e704d9f2f06703b73be7668a88c00039070024033e93c8b303661abd304dcdee7672d073c1e40000e41c0067d2fccf265241304f0d0071da56da0b40d1479000339671a1104800, 0xe1780391da02e87298bd20e0006c30a24bc25ebc2a40e4006c382601c048ed0a24bc25ebc2a40e000680d0304cad94e6839e34533b681948048003a801b618060007501c838012019f4bf33c888f0d0075303b6f4ee7, 0x67773aed6856718b484109dee56c003ad76cee9ddb8ad6c2f9cceabd860e0e66bc2ee8e5208ed2aa0a4553d868e2c8a7653c75c2042b58ccab695a88c638ceee75dad0a6059c62d0f912c906c93386aa18838001c1f8494e, 0x3a80003715c3ee05d295e972361d47ef42b60001c1f74448441c00007056cea2f023e3981ca98a1d7a41c0002b60e361c1301201c731d40000e3619ccd785dd1ca411cc554148aa7b0d1c5914eca78eb84358ccab695ab1c, 0x14635d5c2aa4baa02c0ed309875a561d40002a36e1902301370d2b75607506b9933ac4528f4c2a6a6d4268003e0ddc9dce33ac0008c61a560adc546dc3215f52ed46098b0ec0cac3a84ecda9d4000ea0ea1d4000dc4eb4ac, 0x7fbd147b9109a7503795a5868a0f8377277564e5ee22d6a002680000205f0d359bd20fc2686f0de000379e4b02879141f06ee4ee7386f0012a76984c32747ac01f03c8001c0ca9da6130c986fa3c7c037800230ac154ab7, 0xbf9c0d6fefa435c0b7e7002f4000030382b61370d4135e01b88c0eda1d7a4c006f30e6413c96b3c85e8f2eda35c816702285de97476800750815028001a9b2f66edea84bbcf2000002c4037800c341b88c2b7430aa5585e9, 0x1825766f04d00039afd0ed6728273c6526863b4000e6d0f95329b3868b9dc7680030f9519c340cee398000382b7868376c300c13609af0722a3c768e6a1dbdb7c17a30f9519c340cee134003396839e0c38008577a70d413, 0x2b4001bfda409a000030382b78682695ada65ad400380001bb0d1d4230ac154ab73267905415a45072c9d95a0004630d2b0552adceb114a3d30a9a9b53c800026b2507056f0d118d8601a0982f388a40299541da0336d1ae, 0x1e5b0e9da1ba6f2dcf242cdc059f5898209c0d08b692832e5f290de3ca001fc16013fac1be6a33fce19280ef286e0e91eb12ff0686911773194c6f9e4000e1b5f1f23a87500037cd60568f8e683a8001ce15a2b4002101f3, 0xca487c8b4c03e60007904dc35a8f582506de779c4b7c3fce1f5f57d3cbbaf10db73e2abf70543286ae557523aeb3f9c01e5001a8f5f6b0dd7884792507139a31293507aab95d5433e2001fc16013fac1be6a33fce19280ef, 0x2c0e1dc30efd87baf109f355f9a312aae26ae9208b76762139c03b41a6b80e749e936cfb29a2022f304f9800d47afb586ebc427530d0f24a0e25be1fe70ee1b61ee0a868d0a1aae1a348cd2668c48ed56f13439d26a4eb3c, 0x584a05001868342b656efe0b009fd60df3519fe70c940778f2d861366153573a314ea1e51ce7ce5da1ba6f2dcf242cdc059f5898209c0d08b692832e5f290de3ca000ea61ad47ac12836f3bdaf8ef8f2712df0ff3f8, 0x3e6001fc16013e3c928389d60df3519fe773a4a0ceb13040d08b397ca9949520dea329b8003f82c027c79250713ac1be6a33fce1a9184e835ac4bf86922f0b208e543c8a8e8ca280000056ba23000dfd11222001aaa6b222, 0xa86ab95ce249fc4d09d0001e5b0e5ba283aa9bb701d500050d2836fd862a5141e43df520ea8003aa4e8f7ce6274001ce1ef3de002101ef3de0021013a274002100ce3aa754001d4445868796c33e72ed0dcb745050d376e0, 0x5bce4a4d10c9e87c4001b73e67940053536e888db8001e54d4b984d3aa0001c19bc341a15b2b70dc5ad3ced3d47ac12836f3bc3c9c4b7c3fdaf8030a35de794b98e140a88a6139d446750f98e7afa4e8eaeebc436dcf8aaf, 0x4a0dbcef6be3befe0b009f6f87f9c3b861dedd5d8bb92c6348281355bc5fdcc3b5c6e344e73929344327a1f300186b51ebe4a0dbcefeb06f87f9fc16070ee18778f2dc08d0a1b831a348f58b7676a3489a9ce7318df12934, 0x4a0dbcefbf82c027f5837c3fce1dc30f23e64d31b9356ec139c192e06810f493b48330b01b39786c739c00990c034eae393216530000ce6fe4b8970004004b897000308038793ff2984bb4cb9f6f1aadb809f25c00351eb0, 0x400594560ac0005792445e86c2b0560003aa974f292e25c0030d6a3d60941b79ded7c77dfc16013edf0ff38770c3c8f894ccd18949ab76762139c192e069a49da42c06ce5ce738013234d7039393642db155c25c00351ebe, 0x6c739c003413234dcbb93217572c806011e2b01e800c34addcecc2b1fa8f5f6b0dd6941b79de3befe0b009f6f87f9c3b861e58949ab767620f4b184e70660b493b48330b3701ce7000d0168d372e2b1c985c21764016800, 0x1de3c89739d9841351102d07add5d8bb92c6348b385026a5fddfb98858ed71b8d11f47384cb92219646ae85d0c30d816800b1fa8f5f2506de77dfc16013fac1be1fe70ee1879134c6e4d5bb16309ce0cc1692769066166e0, 0x4a0dbcef3757725804f9632fe345c3b7c3fc141da9ce7243c8779678583e84c8d2730efd1110821877694d5d0ba1861b05d00087d1065407a000eab2d4bb8695b8c30d0adb51eb04a0dbcef6be3befe0b009f6f87f9c3b86, 0xba001110f209ba8f582506de77b5f1df7f05804fb8970cdf077b75762ee4b19673485fe164111a2e5c2ee3721277422525b1a7bc220006ebb0d1faa3ca994ab80600445ca2ece69f411022000738b503000070cfe351eb0, 0x9ce0cf1692769b801b38039c0d1520991a6e5f29b4719555ccf90b7262b0000f24a0e25b7ec347f8931bea3d6077b5f1df7f05804f8ef77258cb397f6ed0b208909c42a8f2a652ae1708301726317316505d0ba001ce716, 0x1e413761ea3d61af81ea506de778efbf82c027dc4b7c3fce1c77e37c482b2929dd99e42521d12dee5fd92b1e3c58130120a5e6a3a8a92e0018df51eb04a0dbcef6be3befe0b009f1e4e25be1fe70ee1877ec347e17758982, 0x133949dab470c0686ac1ef001869fc16013e3c928389d60df3519fe70e3bceeccf211448c129f1a459c2842c76a3e8d0899abb49d9f14c0000181c19bda69e4b5e1a56ead83413a1861b92eb2d3aa0b5cecc23d2112c7a22, 0x701ac4c15231a6e0c843b4731b801b2a44dc2672a65368ecf865023c5955ea24403805c67343508b3eeea99f0db894220000dac663aaca3e21b4002004a67c4000f24a0e25b7ec347fac1be6a33fce1e164112863e951d23, 0x6ea1381a38076834ce704f93608c20c4008200003038337b4cb586e2740b4eab2d4bb8695b8c30d0ad93cec3d47ac35f03d4a0dbcefbf82c027c793896f87f9c3b861dee76611e944563c7f84425c53292a9f47f448f7967, 0xd467f9fc16070ee1877ec347e10729aa4dc150d1a1437063e9518d1a47ac44ce5276a348b386039ce60f7d58724430208003a9b0f51eb0d7c0f52836f3bc3c9c4b7c3fcfe0b038770c3bda3b3eca4a8ea1ba4822458b3eb1, 0x3fce1dc30ef08bbdcc13b91a414068d2776a738d0b9208a000ea6a3d61af81ed251e4941c4b7c3fcfe0b03861de42310845066348feeb10cc19c2741adc09b869aaf9839a170045000e629390c08a0012836f1e4e275837c, 0xdc0e00e72af1a79a24dae0082001fc16013ee19be25077258c338883485fc334401a27f4134c00da000a88cf0ce003296a3d61af81ebf82c027dc36f7304ee4441a44503462039798009827800d47ac35f03d7f05804fb7c, 0x3bc77dbe1fe7f0581c3b861ded1d9f65209e45836eb16ea138f13b470073869ae0936114001d4c35b0f51eb0d7c0f52836f3bc77c793896f87f9fc16070ee1877841a4a115a3b3eca413c84116c421b758b7509ce0cf13b4, 0x7f05804fd25a321142798219e114001d4d47ac35f03d4a0dbcef1df6f87f9fc16070ee18778f2d62dd4273833c5b81c026e1a6b82608cf00075351eb0d7c0f5be3f877210914436880160278003a9b0f51eb0d7c0f52836f, 0xd62609ba84e70678a0cee070019820bbfccd8e95784368ea5b2902322d2a822000738b84208002d7b4c1c19bd47ac12836f3bc0183761a56e1a09d0c34bacb4ea82d08879420e2408a1745637505a000ea6c3d47ac35f03d, 0x33936044001af35f6a3d61c4b6183d7f05804f8f24a0e25c337c1de111dc9632ce448d217f8238e7328d168eab821397ca6a588b822954108006bcd7da8f58712d860f52836f3bc77dfc16013e3c9c4b7c3fce1dc30ef, 0x55ee5c71d1add6ac49a62d50a11400042d79afb51eb0e24941b79df7f05804f8f2712df0ff38770c3bddc9631a459c281122fedd9dfb98859045dae39cca194688fa39cd1c3004455c48333099ab0e48721a1a358dc9a845, 0x2c6348bfbbf730194726660ba001fc16013fac1be6a33fce19280f2d6260827383241a4a0cee0cca0d071b9709e0035e6bed47ac3892506de779fc16013e3c9c4b7c3fce1821045d62609ba84e70648349419dc199733834, 0x68f94c6e8cfb9c6092510808a000593d829dc21a3ea3d7dac375ec307afe0b009f1de3c9dc9632ce5fe160fa0c0111144b72c24255a8cf00065cb5a79337b876f0ff209218b46cfdaa2b0003f82c027d2836f1de2b6a284f, 0x70cee4b18903485fd4b0d1528e5c1102d0000e35f6b0d4666f6996b05a7335e17747211451ee82aa020556eb68e92b29dce1ba020000383360b4e66bc4725dd20ebed47ac38916bda6fe0b009f00c1142e8ac2aa020556eb, 0x304e0c8b0fbdc12c55d27d1ee114006bcd7dac351ec368f94f1d358cca0b775ab1c5ac6105a8505a0035f6a3d61c481ebf82c027dbe1fe70c9407782dd62608270872410654b4a80cc09ddf82d001a8f586be07afe0b009f, 0x2fe458fe88f94e1994b02377e2a8003f82c027c792507123bf5f6b0d47bad58e2dc9ac659c607b9fa159cdd5420114b19672ff04463aa35223de9107808a000008780f00019c6857f05804f8f24a0e275837cd467f9c36b1, 0x1100994b0450001bb5e239071afb51eb0e245df6183d1e4941c4b7c3fcfe0b0386dc428c16e52c72d633363a08a2a856065dc12a0a1b8334834758b971100994b02d00019557ca815800351eb0d7c0f5fc16013e3bf7ba4c, 0x6f87f9c3b861de1965b8a922ce90c12a3772348b385011069068bbf7310b1daa9672e37c7d1af04d470a9cf31542b0001512ea2a8006bed47ac38903d1e4941c4b7c3fcfe0b038608a2a856065dc12a0a1b8334834758b97, 0x7a941b79de3befe0b009f1e4e25be1fe70ee18778acdee8d12617f22cabcfe96309ce0cf108f96e199babb406ca585684f77e6ec658239e7470b88ac0018e5ac63accd94b5e6bed47ac3896c307afe0b009f4a0dbc79389, 0xd61af81e8f24a0e2422a82159bad58e2dc9ac659c607b9fa159cdd5698842e97049a033dd225654748822800c9afe0b009fd60df3519fe70c3c88b0fb88d0e8446b1706083700cf0018e5ac63accd94b5e6bed47ac3896c3, 0x1967367117108a0008b6bcd7da8f587121e4941c48ef7f0ee4b39128221755186d95417400358ccdaf1fc16013e3bf5f0f2d47bdcc10652ce10a160fa2a738ea28aa158000376396b18eb3365205baf11c977011b0c1c6a3, 0x7486088baae77258c69167120690300d16ecefdcc42c52ce5c7d0220892aa710e42e54702e80005a1b8046c3071a8f586be07a941b79de3bedf0ff3f82c0e1dc30ef00d94b1cb58c741146b8ac0bbac5bab833c4e001b0ca, 0x6f83bc900420da58cb38671205fe0886652c45d571fd95408836800d47ac12836f3bdaf8efb7c3fcfe0b03861dfac5bab833c40d896ce3a8a5d83680068f8eb29ebed47ac3896c307a941b79df7f05804f8f2712e1877ef7, 0xdc00d94b0d335aa904c92d731568138549551645482d0004835f6a3d61c481ebf82c027c79250712df0779632ce19c4817f8221994b11755c7f655022120001a3e3a6b199729ebcd7da8f58712d860f5fc16013e3c928389, 0xd604f49f6680ba0000091a08a0010c39163ca3ef4ef407e10800008d860e351eb0d7c0f52836f3bc77c793896f87f9fc16070ee18778060ddaf38902d08ad1f29e3a6b19942e9200da108486b16ea139c19e210ee01da419, 0x8b94f82e043c2d96f347087b01d18f0901f09e0138002caa2848000bb58098c0740005448706d000941b7bf836e88a464c204e2a62e027000fe0628451c34369aa2c0bb23a18c9886a1d02e80022e379c9d1c0ba174006be, 0x98397d9f0430003c9fc16013ee1b5884ed25ac1be6a33fce0f7003472e3bdc3a506de77b5f1df3c4dd5c00d3731064333b439d868342b7d860f5c4b47164cf0d6e5354821c2e9b744409e4650d92130b050a922c378ea06d, 0x3130b82e80039cdf0698f24a0e27586a33fce1f5f2a494fbaf109dda1ece4218c50ba48286d2bcd0194dd393086000792507121773412055ce902e8001e4941c486555e8d02e800c343c9283896f83bcdba22a1aabf342e0, 0xd24ed3700361a60d04cb9704f9488b043ca6cf8650cb0ba6dd1148ca1b308b8a233a95225ba05dd75cf10aaf04e00077b9870fac1be6a33fced0e73f82c0dc4628e143d57a86d471cf4d4b8c94b1a08e1887db81c12680f5, 0x2c027cb197f1a23c877967823b0f5f03d4a0e272a65322ca8da388835f29e18c8d0fbc1dec5d8722c7947cff4ea10c0061a0d0ad95bec3d47ac35f03d4a0dbcef1df7f05804f8f2712df0ff38770c3bf58b7509ce0cf1380, 0x1de59e088d2731a8f586be07a941c4ca7dd617414aca0da82992e041fca4652074000b290c11ebd20fc36800d7dac351b9163ca3e7fa750ba0001c387d60df3519fe7f00180402d399869316e2146bbc1385076a739c33b9, 0x4e0001c3f82c0df1280060100b4e661a4c5b8851aef04e19c331fd0e83c877967822e2761aa3ca408b51eb0d7c0f77585d052b2aed20a0e44a82e800070fe0b009f00c020169ccc3498b710a35de09cb197fd8610c8b8f2, 0x65fa23453635d9a4eb2b3e0860001c00800c0b4e661a4c428f61ea3d61af81ebf82c027f712ef04e58cbf84322edf1280670cc7f43a0f21de59e08b895479481105d87a2c8693980537687f4af414b2b013257b090ca707f, 0x6ecefdcc42c72e10d92dd8c09809a387241495b2992a22e08a53cc8dd635b10d161e85c8dbc8c0100001c0f27f03bcb009f05a7330d04204e608b3c2c1f4265be0507720200326256c8615ba506dee1af486d07fb9d21a60, 0x874ab81152c04400361809a1c02400008d86570fba52bd202687017000020fb8172b6845c8aa6010000046c3071a8f586be07a941b79df7f05804fb861de3c80302d399869316e214610814827dee609dc9631a459cd20d1, 0xd07a105933c688c7ce2e07b9cd7d8cdd3cd09c5ec4d029dc230b31a045a49da1ce022ed44c82705359011000738ba81480019ca10138007f05804f8f24a0e275837cd467f9c30efa4613a0d6b12fe198348d222e3f0fec11, 0x132a0eb2822000fe0b009fd60df3519fe70e94077bb9769064c11ce0cc3ec8b3b577f0e962823949b3f8ca6f05a00361dcc5bf934eee21c357a404a35e51a8f586be07a941b79df7f05804fb7c3fce1c778f2ca68259ce52, 0x6de779be1fe7f0581c352309cba60d6b10cc1a5f809950759416800c34bc2f480946bca361ea3d61af81ea506de779be1fe7f0581c35ccc9a089a3b3e68d94b41a76670c8303df4629c126802da4613974c1ad6219834bf0, 0xbab08593b2269d8dee0131cd808c00235e50fe02ed1b5fbc68118d7046001fc1606f9ac25382387b2bd3c07dd9fc66e026f64479b03823001b4f7101e8b61740015116810c000ef7f1284824a997d0fc0f042001a8f58250, 0x45baf0d2f0e417a404a35393ca36183d7f05804fa506de3c9c4b7c3fce1c77b4767cd1b296834ec82416bb9d24ed0a1c19d62608e71c7dc01984d11676a0d15d3bf1a6e5c210431d008f0bd3d1aebf78d4afc9b7c5ade74, 0x678d12f8e4d63f81ee7027834ed4331ce391064fe84e06693358b981a29a4b38d7209046502b95343a68d822001a8f5f2506de77dfc16013fac1be1fe70e3bc79523053a49da1ce02226413d6404e0001c6a3d7c05f58008, 0x5ad8e6e9b470440030d637c60cc15e027000d11aae39046000045e9012089a86bc102322f88220000e3586a3d7c023905e90128d4e4f2802fb0c1e8f24a0e25be1fe7f0581c3b861df868116eb04794d04b39ca5a0f421b1, 0x4f950ffa76670d034268b644cc2e782700173209ec3672900d88270008675e081d517f0118003a26f8c00095fe0240000100abc1a4413c34014000170117a404822827c7740e80c34c85a86bc1037c411dfabcad7013ac2, 0xdd6b7f2683d7f05804fb861dece590654ca781ee7dd5c029d9a3b3e6bacc1606696640a5dc9631a4220d217f77ee62348d12121982acb8a7237c14800d626084f1161f72bc149040520035544a05200209809301b0ee65fc, 0xc05fe162691f428c4c844ab00b4006c30100880b8057220e004823c3504c13a1ac42b7f823d8053a0f422f46c0ce2e7600ca4cbc5966a29ccd014800e080e2683d8d47af80beb0d860201100572202411e1a82609d0d621, 0xdc0e0033034548a4869aee72f4865ca8260a378ecd3a04e0001c0080440240bec300ae4411e1a82609d06b1fc017396fb39d06d810d62165f9a99a607413949a3ea3d7dac375e4d07afe0b009f6f83bc7900677258cb3850, 0xa0001c6a3d7c05f586c301008802b9101208f0d41304e86b10eeb5bf934c003d4a0dbcef1df7f05804f8f2712df0ff38770c3bc149ff412ce506e52d06c7da3b60c0f73b0032fcd4cd016eb1304dd4273833c442349419, 0x638e26b06f9a8cff3874a140cb5809b58350110004f20252725c6100240018e32e4285a8cc012024000ce0120240036a308038793ff31ca5f6ece10120000b808071b0c110057220241186ec34a3e09827dec39b7c17a, 0x4e218e2bbc31842454b68c164f27b149241380064a0bcaa04b25f04f61b6dbf408f295c0670c533a66e64eccb1b823000c941792f0979acaa5fa827b0da3b3cca7a093b339687c94d468bcdcbd2e5328b822531b823, 0x4f28c21206a76bde161431f418172044a9a024000f05e2108000f24441347082d0001bb670d41e7b7813ee212088814800003c30c71c42ba09d63cde05296d2f86a5fb5b013800aef50371029000004e20273b85e2bc827, 0x8800355453084000d3aa50520b4000010520a40037f41c0a4006c302e0140432505e4bc25806070552098ed04408f35e37661a2da05c2ca59b98a039c497bf51ebed61bac3770c389c81c30f2052025186e2146bbc16890, 0x461b8977a5f05a8882291d08411043eb1772121725500120006be6b681a8f582506de778793896f87f9c3b867f011014a61a0e135724417722a63f044000005c337cd7dac24f9f63eb9d02680068057d50ce194e12054c7e, 0x304dd4273833c4e001b0ca13232ea702d00002002b2505e5500b806071b0e098ed04408ef792f0979af51ebed61bac1c86ee18638e203d7f05804fb866f98dd9868bcdcd018a654ca57099cb475e9a0ee9b5f12a0246b96b, 0x822ed4688fa534738d7a8307a09c6a052909158548090001bb861c404e2584822204e00351eb0d7c0f52836f6e231479a1eab32117c2ef1528a0f22ddad40f400347d47ac12836f3bdaf8efbf82c027dbe1fe70ee1877eb1, 0x720140000564a05c040387f05804fa506de3c9c4eb06f9a8cff38770c3bf5f6c300d04c1783925e12ce215431dc30370ed045bac11e6b012cbf45b30683a4ee1e5468ecf93b1b3d060b5dc9631a459c280885d25fddfc2c, 0x339bfc27010001fc16013e941b78f2712b335e6a3d61afb8937c3fc6a768b87226c970160446f9998ce05d6415a013b976850d596b1304738ddee068e16447bb5574abe2e0d315b25a5610d00e0000401700a0270d007, 0x2fe05c509ce3245846880868f210552570120006725402e00351eb04a0dbcef37c3fc6a768bf82c0e1dc30efd7c44d92e02599af302237cccc6702eb280548c27112834ed75886632459c391617e1158a985a01151c55009, 0x26cfc0486c04401811c951925ac11800da7b8a4a8b30460007f9940440000291364b80acbe1a599af302237cccc6702eb20ad00b51eb07f1af92837c70ce1cb06d13528b4ff36f13f8b4db313d0a01e9184e224025daeb1, 0x700e0006ac308daa154f8a8c5ac1c00000a0248c30781565f0d2cc0ad00a5d1a2046b0c73ac821a09c1780075009c13800d590a9d60106dc611b5035837a95eac0c5543427c16b267b4e8c827000016cbe1a59815992913, 0xa02436597c34c9566113026cfc2b2c31ce9f5642e304e6f1c0ca25cb208be95fa4009c00005b2f869660561ceb0d92913026b217190d4facfc0486c04446183c0a8040181c027150c010e0393b609c000013e80e4003a8, 0x5669a07534ba4057c048000020a8150007500a815000854f1b561847eac1e0482a18c396bf82a0010a9e36ac308fd41eb07812bee8e936055388150002cafdd00714850f1b56184544c1d694aba8874c1e8000033d81c000, 0x4f320cb46cfdaa09c0039c04e09c000cee0c09c0000900b65f0d2cc0d8088118230006548c823000ab543aca04400002d97c34b320100664a1588981367e0248c06c0440bc13823378e04bdca2932640540383f60aa7138d, 0x22b2a11a24c2feaacfe84e03827a8fbb48b05f80e0004668cb4502f00009c02d97c34b30048233d0088079a9da3008036d34f25ad3c30cd9fc6641cece2abbc1500000b65f0d2cc01208cf402201e6a4030ff14635c13f15, 0x5de9e367f199be2fe760dc4c29b6a425c09a0bc0e351ccb99dac352d12d18b0e0a304cd26cdce96679804800d47ac35f02f4f0fe0b009f4a0dbc793896f87f9c3b86d11a29a23556a58259960cb9ed04f3d0c967bad30204, 0x8f891c8b2f51f0af7b6f80440000280966f04c376bc190072f8b20c0e8ddb96d603800341e5acf0d8b2be756a80700000580565c0361a599af004823d47ac1fc6be6f8580d19e8da26a78909fe3f7a41100f04e0a93e6e2, 0x1ed13255d34ed896ef9876a93414364cc13900e04391fe08c84449966608488894491c0138002a24141180000ab337380966f04ecb822c0ec6590668c4b9e1a8b30bf10adc8ef851fbd81100000ab337380966f65d8c5dd, 0xbf38fb0bb1401ece5a07049a19070887d8723fc119098932ccbf89211489238022001a8f5f005b2fac0f41a3038b32f480966e70ef8822c43baf26ee705efe0b009f827c8303dcebe6c819785bd079e2fc6886becf9b1330, 0xb2e15828f2000d7db3be76664cc44ee37c4b3d088b5414684913e3d50208c003f82c027f586a300a0259bc13d7dc80f45973477a77382f038b30e1df1c9a08b10eeb04f7758fb2f257a0b42637c49a259e362640d19ab5f4, 0x3bc199f828304e08ecb8560a201982aa054a0aac68c504e00182aa54440a8001cd554c10138007f00141111364b80804b37826c4f42320c0b810b0386d04cf2016d156413b5887213e5fd8a5d56737a2e0362d7dac351a0a, 0x460a99cd9700c2846b5185fb59ed9ee2dd702c150001b8645824841ad4da8c2ec49352c1500000b00b6880966f04c11325226c4f42602640c52eae82679815592e91e4fe0b038609dac75837cd467f9285238341a61636f, 0x9092988802a000015c31a9044c9489ebed61a8f0120a012cde09b13d09a099e320629756f4605805b45591a45d2df0ff250a47069c3bb539c649fc1600cc27c2717f1a23cb588698583bc693986de779f8283c08e2608a91, 0x4b497297d483220bc001514a0dbc7938948c2c68802f00008c1132500a44f016041e4941c4bf82c0e1804b37826c4f4133c805b4742320c0aac8276b1d60df3519fea4706834c1152227cbf8d170eed4c91ced7c828d482a, 0x66f04e016a31e5ac1fc6be4a0df1c31603d1b44ff3896de77cef02264a44f01313d05a118a33c6419d2f460556548c272e9835ac5bb0660d2fc21641150608d9f8270540c8fe14acd6ad0178b55c73a4be0220003c817d10, 0x16d65c2891860f02a010066e231470d7eb654d46b9b51ec09c000050440259b85616d65c2891860f008e6993046dc462d470460000280966e158110b6b2e1448c307804734c9c0a00c72e9a93ba3931e5d4e204600002809, 0x46000028220d8026f4b9b0382d88c307804018518d739a75b8a8c96f61301180000a0888c3078140259bc02b2e0182b05116c08c0908004e0a8518d73ac325bd84c012000c99cb3834d41500000a088118800240259b856, 0x167102980cdb46b86094000c00003005b2f008111188141b183809bd2e6c0e2cc16c08db88c51c35faa3db2a6a048400d736a3d80280000a08836009bd2e6c0e0b659846183c0a80565c030233960aa9a93b1012ea63ce2, 0x4408d77cfc04e0000084a046001c748f0240880011800a4b0fbb250781bb5e0121000fac28cd0360e30101c1e94766428203800000b2b0380000081b0360000292c64a0f03715500ca4004800230014963250781b8bb955, 0x92b796c621807e470e79db08400000a2b07a002c192359361930afe9d06941780000a4b0fb8a8b0a43577ee20552eacf1a2a332556eab7a914349182a00142c91ce6a909b41500000c4600292c3ee12ce205319b506cf1ae, 0x2587dd2d26d92e44086ae592a0fc2200000a0f0376bc75aed9dd3bb258c951300603809f0160463199c32e4537218aca319d646f47a0134d6e280b1f7dc42a177a5fb0a4408682a224afe01eb705ea79504a99a20f5c0b54, 0x45ee682880075aed9dd3bb230014961f764a0f0376bc44c0180e0274d604f0260263199c32e45372109c74bab3c694d101b08811c2554857e48c2650d08400000ae2098002a412307360e8ea82094001599d8a3a11c00005, 0x4e04d35cba34a688250440940000283c0ddaf1d6bb6774eec96325c058118c6670cb914dceb20269ac213c2798e288c0163ee0a9c74bab3c694d101bafc11031af561c11ddebdbad4f3b5ba580a3b94290007660d45f0b9, 0x220bbf71578b3ca79504a97032550c4fc4c29b666d794b8018000050784b1928274d67dc17ab35de12ac338e246130d14e405e00000a7a0940000283c0dc4b1928270267dc25022dc497c1782f0004600d8050781b896325, 0xa4b0fbb250781bb5e0274d604f010f40a4afc17d9e53ca824782221bb88542ef00d2a57a83d014e064aa185613f2d1a615fa15ac11cf00c000008560ac0017dafda3e1580000600a0f09632504e9acfb8a8b0a43437013, 0x21a9864aae507e0f40011805e06c0292c3ef23e7e11021a98536a743795228ec954b88701f9db07a0000292c3ef6794f2a091e0888810ddc42a177a5f21f2a41e80a7032550c4fc4c29b6a425c95b208e7ce905e00021118, 0x12014961f764a0f00301c0242001f29091f6147b26b345b71170a49c8adc03000230014961f764a0f0370065209ac0982f0360f577b8e974694d10470880180011805e06c0292c3ee0f65d1a5344112a425c07325e8e910, 0x3eec941e06e1b85c2110806180acc004b0181be7326b0272fcec04a6044990c19132e8728dd1f9449252a81c0000065900c0004600292c64a0f0371772aa02ce22900a6030aeeda0160000292c3ee024030dc2e123c03000, 0x79805a0cbce1a2804310520002f9cceab715adc18c1008e000313ad76cee9ddbc279805a02014a994b82100097567a8c82f00002c0e16b4f3b4c8c00525803ce229019a3887659e247b6a8200f0005ad3ced33204600292c, 0x776e28c7bb28e62f4b61300ac0028225c3000ae431100a400031594c8bbddd6bb6774eede13cc17ce648c01608414923bdb8351cd8b6e579c8bc21000715adc5f399d564600b0477fc1902941a62c148003ad76cee9ddbc2, 0x3305dc2900075aed9dd3bb784f305f3997140580292c64a0f0376bc00c64369a792d602c0e00f027813011976303d333b190cb8177b82f084b182918f0aceca51c7344ca4dedd0a0c65a45e5a14700faa0806000eb5db3ba, 0xa0537930d9e47132c32000321b4e8d060000059d6bb6774eede13ccd37a734ec03a99011f10be732f6e85247dcaf79758191a6e8c2e80017c93c5dbc16d606752019000014963250781bb5e602c0ac642d80000a4b01e11f, 0xa0f0376bcdee483329bd02818c963253a18087a006026411f98a31aed6006f15c09917339b9d6c234315941fef882e8aea8a7c83045a0c863cb4ed412ce8d1c021aee1740003001c6105f38c16e07c10820c6e08400723, 0x2a0181e73f0a14180000622a1bddd6bb6774eede13cc17ce6755b8a2300598b1830c0f135b831820f1e8555283434e91c060c0000c191862d530b240f0c0001d6bb6774eede13cc17ce668538a02c10a91a4708f00ea60bc, 0x258c94e800d027813017152083d02ebbd7b71cdd918f215c8e814de4c36791b4cb01a00021523deeeb5db3ba7762f9cc81648f42823c03a9817639ee50c0f79278d3746174003b317cdcdd6bb6774eede13cc733b9795862]
private def sub_c_0_6 : List Nat := [0x824db1e78ee0ba2f2072bd0200005f6ab30c59cc2b6c7283c42e8003c62e9b600d000014963250781bb5e0060a581301318cce1942d84201ab180300000a0f0376bcdee48332b5800c35c51bf31feeb5db3ba776f09e6016, 0x21adc18b1606abe9e71500bb53149ba21a3020f30c40460ac0606f69b6702e800178f20c29e36e8174003d48020d4003a8020040006ac854059ed8351704858a984758041b736a7d6f575d8bed57ab9fd0316e6d9406b74, 0x8e7b242ea47a14f7c23c04a9900e970d1782e89288156e80540016502a0540068c02a05400005258b182172bdcb1cf64927766fcc1e06e64a740aa8d7147c547fe02c09ac9d6bb6774eede13cc17ce6755b8a230059dec1a, 0xd641b98ee660270420731661d0742e8d1138e887d8600015f2a2a440ba002a63ad76cee9dd8be732059eda47a1411de13cc23006128c0e780c58f1bd206e0dc00005258b18213ad76cee9ddbc27982f9ccb8a02cecf95ee5, 0x58c109d6bb6774eec5f39902c055eda47a1411e0254c52700df1837dca181ef0d7146fcd929d0c058135931dccc554383c27987dd8b30e83b6dad952e604f06da85d56eb054ee300c00006b8a37e60141e12c64a74301604, 0x35c51bf300a0f0963253a180b026b20dcc773315575aed9dd3bb784f305f39902daf15fac602af6df1a47a1411e0254c526f101bee57bc181f82773c3516aa98b2e82001f1e69c664369d2102a0008c0050781b8962bf, 0x732eb5db3ba776f09e63bda14e2a07060dca945ba3e32cd1cf648600000141e12c64a74301604d641b80b404a9900c8929317ce65d6bb6774eede13cc77b4282131dccc04f5e72b7c60ddd93f031e9dea29745e538cae860, 0x1ae28df98050784b1929d0c058135906e63b998aabad76cee9ddbc27982f9cc91802cef602247a9900de21120c0c598741d7bb6ca97170316f05e91e30c7b94c785da05b4c2e8007cc18c318002caf243180002d012a60be, 0x76463c857239bd40930a36b3d32c3380075aed9dd3bb784f31e78167b6ecf728108e660c93bf13c61800001500a4b1929d0c058108c01608417423bdb835cad7d6e512c9602e80075aed9dd3bb17ce6523d0a08e11c00015, 0x2aa35f8a8150bb48c33bbda14e280b403a982f123e02c0903c356e57e29644b0d52d21908506400005a018be5d693dd9b732c81a800005258c97016040781b80995575aed9dd3bb784f300b0477b60d60c860e57bdc7dc73, 0x7982f9ccb8a230058fb8ff7e628c6b904e2a0542ed230ceef601d0aa986f5e28bc0c8c597d41c12d6ad01970316f4759a2a45edef72b8e471b4ebb815000eb5db3ba776f09e60be732014e80ff7e628c1e06e258c9409904, 0x6d6f3868a477be190000be732eb5db3ba776f09e63bda140580292c3ee0f037403839530def17316f45154c70ba08a5d59ee232a82e800321b4e5405d0000141e12c64a74301604d641b98ee66026554033ad76cee9ddbc2, 0x732eb5db3ba776f09e63bda1491c0b0050781bb5e6e5b4af7cdc85da4610a020641a353100b6581c19d28ec97c71cc2e80075aed9dd3bb17ce65c501648f429e0eb72c9012072512ccdd03380075aed9dd3bb784f305f399, 0x3c262c3202a2e819e47970b3c312bc1e6054000092570ce0000a8050781b8963253a0554380063ee19c545850243701502a000014961f704538e5d711db90883380000a4b192e040781b809990da65acaed153cc190000be, 0x17ce6755b8a02cfee0e54c1780c6027171a649c3680000c0143803c0dc4b1929d02aac7733602c09ac80a91862c1757d0be732eb5db3ba776f09e63bda14058fbebc806f120752322410a0272b526f8d28bb27e0f78c7a77, 0x540486e711a8337cb4821000014961f791f34ecf02a0002f9ccbad76cee9ddbc2798ef68524702a0141e12c64a74301604d641b98ee662aa1c00311802cc582e82aa990129186d7b81a80cba3032001d6bb6774eede13cc, 0xd641b98ee662aa1c00338a23005b5e403a986f5fe0bc81eb18356e5b4afc42ea59372c3810990da65ac0e5a105e0fa6fd412d20840001500a0f0376bc715ad85f399258c773308d64a743011550e0019d6bb6774eee19021, 0x445c25d59eafd291220670ba0005f36b00a0f03712c64a740aab1d0e07de64ca3db82a10b022c2e689920b392a17400005258c97010641d8354150000322f9ccbad76cee9ddbc2798ef68524702a0141e12c64a74301604, 0x18808e47822024bbe76019000014e801575aed9dd3bb784f31de92c02c08691c045275300c8be73291e0ed2e316c97023d2419429ee9e37bd808210d16d618cc782a0781b88c6b23c0fc1876e57824498ee662aa7dc2eee2, 0x64a740099550e07de478220243717783d0420000a805258c94e8602c080f03715575aed9dd3bb784f305f399714058fbbbd48f4280c821a4610a023dd83a346a6293a5cdadb298b7a453cf1863418d99ef18f0541746a8a2, 0x3a05540e16b05e9e4381183ef088401266180ad0c01b932a7873d1b0440000283c0ddaf1d6bb6774eec9631dccc0580c8477b6eccdc81564a740aa87000c460fb8212e12eacf1a2e2206e484974fa0840001500a0f03712c, 0xa0f03712c64a740aa822024084c86d302a070b582fd78eb5db3ba776c773301603211dedbb33722fb55b99062e2b5be02c09ac9e13cc37a90a729127f60d603060834f3d0185178e06400021321b4c0a8050781b896325, 0x5207dc0780903361647edcb103100780000c0540780900a4b1480121b809c0c80000a4b19283c0ddaf3026020b6c63338150000180292c3eec941e06e3a01c0aa8150426436996b038088868199aaaa54f499a3249803000, 0x1407de61c222e1678d11a5db82a01c1fb1673908a495e161290c03f08947530b4b6c29265700f000018049ec1404600292c3eea402985298708862190db96200580001202c0480000c0540785200c0000292c2300180a853, 0x1e3fdf98a31aeae0821140328601faa9501cb9829d84e92b87580f0004500cf2e6147613a0395760acd11a59c93a385bcd95c06400180292e35e6c8249a6f0bdce8a8c1280c80000c0240283c258c9405a6b5a01b8099ec, 0x5012ce218ee184a5379520aef5f25b6d0120000292c3eec941e06e00c024501ec0169ac09ad001e64369a792d665e110ff7e628d5c10450030d8117b05ee841594900c0000480600a0f03712c64a02c09ad14d6b40f60a0, 0x1ac1be6a33fcfe0b0387d7d0c02402ea272981900f000019c3eb06f9a8cff143a46ed4e73867f05804fb832fe3475f2506de77dbb005258c97016042d7b4cfb8fb816e489a934c6e02c0000600a4b0fbb250781bb5e26b, 0x2ce02c00005258c970103c0ddaf302318ccec64036bed61a8d056b202665c0aa797f05804f8f24a0e25be1fe70ee18c01d169abfef28976a90b208e8bbd050dc1a9169548cd26b12feed4390d1324e5c0580f16a3327400f, 0x785dc1400f2d7b4c791f70f0a7b935a21b8084000050784b0bb8061e47dd2d0ff1ee1e14f7299a83700e00000a0f03712c64a018bb8280267dc821101ef3514f01900001496325c05810033f82c027c778f21f602cc142c, 0xaa2088000052580181e17705003d92e020ddaf302318ccfafb586a3415ac80a8132d69e769b861e47dc0c81c0423dce13f3146c08bdf15a7f6781f2a039a99d682d16ab362f284a6987ad7fe4f09a7ba5881c00001496006, 0xd0ad95b80fc05af302318ccec658eebed61a8d056b232e5ad3ca506de3c9c4b7c3fce1dc31f71fefcc51904555c558153fb3c0f9501cda20b4559a953d6428b118a32592f35bb50649ca7752358d299cecfd698b611b099, 0x6f87f9c3b861de3c8c519276b48c282c6d24ed0a1eb1304dd408c2c11e34c4316a937506b58ad0811701380000a0f03712c64a018bb828026a814f16bda6c08c8d7db04b241180000a4b00303c2ee0a00ab240dcc940983f, 0x56e02f5f6b0d46c970120a0dc04ccba794a0dbc7938970cdf26a59e04609e41a4e4b8c32762d102e8d94ad0694697d5fb88ab208c00005258c970103c0ddaf302318ccec640ab1dd6401b51eb04a0dbcef6be3befe0b009f, 0x9f35f4c959e5400fd92123710ed68861795ebf9679edc2402c000052580181e17705002c0a86e64a04d3ced33ee070343240449a8118dc1404429fd9e04ec308501c0000141e12c2efb4c031f70380893502802ac90342b6, 0x440000480b00a0f09617700c7df7101c4c4084000015ce07000009016019f98a328203c0016bda601b5837cd467f9c3b86d7c014961f764a0f03717705004f01015414c740780b038ae1618e74fab2086a6a5c6084854d4, 0x44000110230440000292c64a0181e0092ee0a30100b0ddaf351eb0d7dc4a406f51e808c000050784b1928060125dc146020ddaf302318cced2b3a00b1e4941c4ea3d61afb891f75709f6400fb1e8e925bab4e61c9a6f83e, 0x51808376bcc08c6333b4ac9ec66f472de43ac8098f24a0e275837cd467f9c3b86d7c7df0802cdd784b0c31fcf6adc3400f0429a8110dc14137ecf1a5b454516eac95b9ca6c6aa801e0000283c258024bb8063ee08a6a59e, 0xa86b45c1a91568a55bb52429403c00009016019f98a34c408c000050784b1928060125dc146020ddaf302318cced2b3a64f0263c8fb8121b8280881179bfbdecf1a51f6496d14865ba987948220000149632507801804977, 0x54937f702d328609c0067fc5ace41100000a4b192806078024bb828c041bb5e60463199d8cebed61a8d05013016941b79df1e4e25be1fe7f0581c31f7e43ba5a564fce97a007ec404208811a6a9a96795015954937d2fee0, 0xcd6d4a7768b698d02e9655c24a241102104609d350a022045e6fef72fe6947d84e914ed0d600f00001407e4bcd60f09632500c024bb828c041bb5e60463199da968b681957594ee69974879250712e18fb8210469aa6a59e, 0x3fc0556341a0cc3bdc338776a739da04ed6259df8153d78c63339fd4981955f80bd7c0486e0a00ce734557119ca08400005258c940303c0125dc146020ddaf302318ccec67590137f05804feb06f9a8cff38770c7dc07e4b, 0xa8a070000090172000292c64a0181e17705180b020f24a0e25fc0ef2cf045488150e5afb586a34147de75456dc4bbe6a1eb04898536e4ea2e5081180000c0141e12c64a024bb828c058135906ed47ac12836f3bcfe0b037c, 0x420180283c258c940497705180b026b20dda8f582506de779fc1606f87f80aac683419877b8670eed4e73b409dac4b3bf02a67f5260d1d78c6333865066e615f813017af8fbc809183006b0aa72408d356e2504c140e029, 0x2ee0a301604d6405405ea3d60941b79de6f87f9fc16070ee1877ebe0dc03d5fac676b068e706676813b589677e054c0e3f314635e71d4515403c0000f0420141e12c0125dc030f23ee070b859e9a8a0b937294b40700000f, 0x72e05e16c810fa0770bca3648c8f75e2dd0b9fb083ee672d032a80f000019c36b06f9a8cff3f82c00149603c0125dc1401510c0d9c1eb164b80b026b20dc50c89017017af9f98a31af38ea28aa02e0000283c258c9403009, 0xa466935897f76a1c8689ce85ae5e40c8903a442404d4b3c05c000050781b8960060125dc1401563bafb586a364b80905604016fe0b009f4a0dbc793896f87f9c3b863ee03c430a146c0d8a1b83a466935897f76a1c8689ce, 0x781b89632500c024bb82802603c0ba6f0428d405ee2504c14acf264b49700e01c000dfd1f01c0000141e06e258c94030092ee0a301604d64d54099c902a02dfc16013e941b7eb06f9a8cff38770c7dc430a102e0d8a1b83, 0x58ced4e73b49e2138a9eb103808df98a31af38ea28aa01e000030ef7f05835837cd467f9280052580f0049770500543732502605d37ac6834198fe8337300879403f0167de6a59e53c566404f95de3596eafdad808c00005, 0x784b1928092ee0a301604d641b87d15370dac1be6a33fcfe0b0383d6250c8900bd7cfcc518d79c7514550170000141e12c64a0180497705180b026b202a1b80980bd60df3519fe7f0581c3b86d7c03f941c96aa05d37abf, 0x5180b026b20dcd340a89785805ca19a470cfe0b009fd60df3519fe7065fc68b971dfac4693984a148e0d06670eed4e70728228618eebe415af18c00b3ee5662acd403a07e40e181acc8d8fe17c5a15775d3203800003005, 0x14320616c870fa0743ba7dc2f28c0cb238798c10900f000018790050784b1928092ee0a301604d641b807b4d300054e889785805cdf1f79c00840e6e24d53527659e0380000798000c744df4e00423c80283c258c9404977, 0x260000283c258c94030092ee0a30106ed798118c66702ac775f6b0d4682b59013016fe0b009f4a0dbc793896f87f9c3b863ee03cc01be3a2861a6aff12f796164116a850dc1a91d1748cd26b12feed4390d139ce5c0b81c, 0x64b810ef0506ea50e1616a12c7dd3506e31402f5e4d4b3d232798ad02e0000292c64a0181e0092ee0a3026a3d60941b79de7f0df1c39fe02a03cc93b50a0dd4795232870b0b516013fa4b5f1df1deed00888658c37050541, 0xc08778283752870b0b50963ee9ab706b1833808376bc63199f59097a85535a6b4c4b417c5064f8a1350128190000141e12c0125dc0302802ae1f5837cd467f80799276ab1a918f27f05804fe92d7c941b79df1deed008886, 0x31402dc31f74d404e6a017b3cbbe4601915a6009184c8b807012ad8c9e04c001650380700058fa1a5780e00000a0f0960092ee0181401570fac1be6a33fc03cc93b558d48c793f82c027f496be4a0dbcef8ef76804443325, 0xd78c6333eb111e6298e80b9250c80f01700001496006078024bb82802ae1f5837cd467f80799276ab1a918f27f05804fe92d7c941b79df1deed00888664b810ef0506ea50e1616a12d808376bc63199dc4ee055facb5888f, 0x72613dc4aafd7dc48fb8682f728b18d1e28e0640001300a4b00303c0125dc1401570fac1be6a33fc03cc93b558d48c793f82c027f496be4a0dbcef8ef76804443325c08778283752870b0b5096832199df9821a780b5906e, 0xca2b5c9c5a04184eb48540337027a8873588ba2e00500004c030f270fac1be6a33fc0149603c0125dc1401501e649dad23287b81fc050d63b8992e02c09ac8b006ed78c633388f31402d2836f02e2b62d02013e60869865, 0x89e02400005dd4018000050784b0376bc64a7dc036a31e5ac1fc6be1de941be3872c07f9b789f3be778049770160a30260202bac98c66763203cc519276b48c2869276850e0ceb1304dd408c2cdc023c698862d404f71017, 0xcc39758f821001a575e26b81a070000060120470201564acfc0bde90320000486c3d005c0000607981009b25b880540000600b81b026967b1871f00130000180280401e0440000600a02c01ef451e03c000058d002c00005, 0x83244966ce305200004ed13533cc1400000d99f3331863980c1380000c01404802d2b86f326bc03971b026027c0cdb646356380870f02366e86321bf25399bb3a02404a00198327cd6090000090220159f83f07985011800, 0xc044e415eb2cab51c9c1126eaee415800d47af92836f3bedf3581edcaa7b89cbab05600004ebed61a8cad008079af38902a000014036b06f9a8cff3f82c0e192803cb89af192dc6c0980b593186b199f0eb190fb7262d05c, 0x2f668a8f4f336c518fd01205f8b718549d7842020c8cccc1941700007853606e1a8260bc0000981bafb586a3057b451703c9ebaf38917b28f4781700001201b51eb04a0dbcef6be7f13ccd4970b3c0f2e26bce24c968e604, 0x81a0ab51eb04a0dbcef37c7f13d43417b94468a8f02e9e7a17689463f20f2e2375a92c95dce04c0444b5902e000025c3eb06f9a8cff3f82c0e1b5f2506de77c1737609ced0e709f2c6608ef3b11e4e0e163801a6e4e06cf5, 0x240280670fac1be6a33fcfe0b0386d7c941b79df6ec139da1ce13e58cc11de7623c9c1c2c70034dc9e92dc00d1cbc1981ab0d174f33525c0d103cb895bf5e325b8d813010d9631240188310019973392206200004806, 0xfee0f5882e00001b0202b05600003005b8d8099b6b2c3ad601580000c0141403c0043c9283897f0581c35c4c1a0a75e32505771b02602d64c61ac667c3aabc3eee0469168a18d104c691cb8290000260682e45c0c41582b, 0xc698717fa146b1a5b00e1dccd725f6e076a452f3d87f63e6db58e85707b814dabaa500a80000600a0f35e48b0063c928389d60df3519fe7f0581c370464af62685d67c0600df1d1c698717fb58d2d877335c97daabca5ee0, 0xfdac5dc83a5bd38c1880000c0141e003004c95ec695bacf80c01be3a28630e2ff635a5b00e667dad497ce7b05c000030059160f0018021e4941c4eb06f9a8cff3f82c0e18156bc057c1192bd89a00baeb3e03006f8e8a18, 0x7c18d30e07b63516b3308d062000028060502f9cceabb9181b0207bd3da562d08c052000028060500f014831c0d8134b3d8c38f801400000c014140290540f1fc16070cdf0175c6c04f819b6b2d918d70e88e63916b0f668, 0x577a5f0336d918d70e87c63880a2d02111a0a40000600b22c1438ad6c2f9cc83c00400c14831b8d80815be066db231ae1d0f8c722d61ecd190c46bf20428601fa9cce93b993e6b06400002c8b050e2b5b0be733aadec695, 0x90aeb5db3ba7760cc1c0fd072894e346dd66818c5839000004a40390013107eb810700000580500ca3e4284523ac2819800715ad85f39963023734031000024028060500c83648b715ad85f39900400c1483166ecfee3602, 0x9d6c8f3f62965f9ad94327ce80a40000b00a024032cc0d8a3e42b3fbd2c97026020638d45f38bb8daad9b821cbac7189e0ad0b9f9a388bba4cab3a089072b0c73a7d5903e571c480720000580500c2faf4b25c09809c5a8f, 0x25102000075aed9dd3bb4093661b6c9378630e546407a00002806006009618e74fab207cae38900e800009078b301900001602403005050e2b5b0be73322c1906c052a3e42b3fbd2c96e36047c0cdb646350f91681ce28, 0x4b49708d925a915fe1b6f7024985c09a29183ac83c44082000030050137a592e040398098c61e17daadcc87bc5ac4f3f079715adb4289863372446b8b006009a5076cd60e81eb0a0809392d25c9055222222e7022901e800, 0x733aac8c4028141b183b3f66f7a592e04c048ddc5b18c3b99b0f08d63316ae487bc5ac4f42e7e1301e59a03dce97a03ab2c6a40eb3504140ec282249541041b7b845000025d6bb6774eecd11c6c8a19483c8c08800004a4e, 0x17ce2c25c48096000048be716eb5db3ba7762d4750cc220b8ec144709457c7dc5fd926fc25800012e2b5b0be732215c5bad76cee9dd8fb1e9bdf6491731e6fe1a46434a1200000500c0241402936a0c801802038e2b5b0be, 0xd560cb0201cc04c630f3990f799d8cdc9715ad846eb200600aeade86a5cb43d34dce81d42462d626ce742848000025c56b617ce6442b8b75aed9dd3bb230adc1faa95619ac2404b2364977bec922e63cdfc348c869424000, 0x4e81300000975aed9dd3bb02445dc76453561300000949c9692e04b0243705054809600003005715ad85f39910b71192e0263372446bad76cee9dd84bdef914811ab91e12c000094fa19481c3492068825800012014030be, 0x98863168220759544204d71c8b8521bc31918811000012eb5db3ba776688d29aa92ae876490609a00003009694e2b5b0be732236e2325c09809c5bad76cee9dde6b68195727085096132238fb1e9b261a18f3952ea3272e, 0xcf79fc4c0283441362f2c305000004c5c0248ba1a45e1e863217028000024030050502f9d6b8ad56e65db6b6774eec149b50640700100308b71192e04c04e2f59318c3d99c46b198b57243de10090d303b5e56aad5345879, 0x136e2dd6bb6774eec7dcd9052718c63bc860728148008bcb0ec0ba171b2081480000c01404bad76cee9ddb8ad6c2f9cceab07971306e5503800801b251098130138bd64c630f66711ac66eab4a699795aab54d16d0335a18, 0xd08c51905d50500000480500c1b1d6bb6774eedc56b617ce6606b3706407001b3fbd2c970260246ec633361e11ac66e4dd56959ada9289d179ff16898053bdf648c7442820e55a53781012f0b5696114000be732e2b5b098, 0x9f9777f4150a000002806c6b80b025c662798742b1c64182aeab476557482780001201802c8b0098501e2cc0d8cfef4b25c053ae5b313acd8a73f66b65e13000005012018110280d81140261467eb32f4e1a64b04f01313, 0xc3ca70a4e7b51214c0000564af62f13e0d2d870290000120180285000722c3633767f7a592dc6c0980815be066db230e84f6399770f28b0a20000580900a01a4583c598a3c3633790a9d59fde964b71b013e066dbeb646fc, 0xc86a733a4ee64f9ac2880000a0181448b09814028e550a57199b6350a686327a9c0500000280609814028852c09719f06c866d8758e02bc0414d89e610a6000030050981472a85000722ee3604056cdb2265dc6ac658c5d5, 0xd6c2f9cc885b4b915d9eb303099453917317c89b9d8591e4dd07c410aa001c56b617ce644688575aed9dd3bb8cc6aed2e4514e1948bc4b0a80000480600b22c263374300f2eb00364a0fee3604056f819b6c8c6b8758e61e, 0x60f19bc13626ce7420030000140300917d80b0238bb8c145c56b67320a042bad76cee9dd82203800801b1881acdd0c03fc3d99c46b19b9215024076694cab35dd2e5ba2da064e096154d5c5c0250d2238f400600004b8a, 0xcc4d9ce850ae0000280617ce6755f0464af600200f0aa0f2e2695916f831a61c0f6c6b4b666b92150020000121b19fde90aa00002809c28130382ccc340100000600a0242880364b71036337bd20119f80300002403028, 0xd6c2f9ccc8b056cdb1ae1d0f8c71010210a81500000600a0f301604b8d712eb3e0056cd8a4ec8c3bb118e21d0421740061a0b60c82e00001201403004c0980b5905717ce6755e1a0398b5ac318ccd8798c87bb921502d800, 0x6603c00415dfc0100002205000c020030001702600401e0100000600a02402602c0816d9fec4683a2da00550af71a45be065fb2305854630b332e80400001403004b8c0f02e85b7c01536405b00001403004c05812e338a, 0xc09809f0336d918758e202c3c0841404c000a2735b4a64f9d0140000160240880500d22dd6bb6774eedc56b617ce641e2cc51e1b19f8554eac96e36027c0cdb7d6c8c6a0e77e07c00997589e8513119ce35a5c8a29c63849, 0x2204e4584c7e4170a4dd6c96c94d35c6c045e59b318c6b9a321a3d098000033f20a816f01ddeccc8082e0000020f3013257b1c3ee23ed7c0c6f0e05b0000158c2f9c3d9a33da890a80000481100c0164586c67e15592dc6, 0x5f971b42629cfcced9b32fba58d735b2a64f9d02e0000220140348b75aed9dd3bb715ad85f399d5603c0984c057af192bd80ab75aef3e0293ac98c63443ba5b3387bcf772446b1fd0a26262da5c8a29d8180f00001802809, 0x715ad85f399d56176e2325c0980b59318c3d99c3d82c11ac6544f2db939ef3f89898b697228a760617c0001100c02402832d781b02ab25c098091bb18ccd8781405d0000240880600b22c07e14078b303633f0ab2d992b13, 0x715ad85f399c340cb5e60446f99846898cfd8c1c591860e1b205402005aada566ece824c1d04140ec282220892bbdc83041000e2b5b0be7322344c3ad76cee9ddc6738d697228a760618c0000500d868196bc75aed9dd3bb, 0xc044110030b986819002d78eb5db3ba776e2b5b0be733aac2fdc5c218b43605564b81189a377178c342e7ecccc804c08db9218c3c841cd6d4814e6edefb243b20831e728de4640be000030050120442ab25627a15905c9, 0xd6c2f9cc82200403f0d01c08b84f085c40b8c9702602d64c630f667059795aab545139ff3d86308a00309e100f817000009022018028030441730d032d7817ca4b3fbad84192e04c05ac98c355c3d99ef282c06400004805, 0x6a41e83ae6b065bdc310421f6496ca523890401f111d14a72c1900017ce65c56b6130eb5db3ba776195109cbb4a29c190000120440280600608819045078b302ae1a64a03ee34b67c0cd827ec801e0000480600a0c801b8a, 0x8e203c000090220180282200603c1900266e8601fbf2bacc970260263187b338289178400180001201403011715ad85f6ab02c0f16606c66ecfc2ac1364ac4ee3604c053af42314c52e2d9066ece9724126216300c734063, 0x224ee5da143d62608e703611e3edda89910c03d67d0f060115993525b884ef2d53cd6ca85aee9ce92cc9285c001a2f3eb3408a0000300507986ee2c8bb88c9702318ccf8419cadbcab9ada9340d160c00069101e03c00030, 0xca31c68c6a72e8410923ba441e2560f704cab06dc42a607083085c000024030050237141e61b91771192e0463199d8ce05b9387b59003d7dac351a0ae2400a06e327f05831987d13edf0ff38770c1a1ceab74300fd922bf, 0x13e3c928389d60df3519fe70c3bf5f022c658ce45e1bb8a1f606e10b89c4905325c09ac98c61eccec66e4e050b98b4db0576277572ae8565487ef2b556620c33f1803a225e16411286e0c7d29154748cd26b12ff06869072, 0x1f58761608e2ce03f5887e0c20000898037c7457f85f0000180283cd60df3519fe7f0581c30f20b6c66e4e06c0a15359318054d630f5c4c3a0a1929803a2d36e30970fb0b0a5b830e5ac4150000120140303c00400dfc160, 0x43b218e02a0000180a83c05599f3331863980c15000012014036b0d7da8c1e7124a0dbce90027f05801505fbacc96e3604c05ac98c319c3d7270286181ad61aae1dbca1f59502c29793c3882a000015fc1601de3c933336, 0xc0aee559633d621f4478598cc16400011012018028034a0dbf518220780082e1d202a0a9cea1807e752eb325b8d80b5906181a071ac318ccd8781402a0000159b061c6a1840000900a0180a83c055a57326bc03971b013e0, 0xe6a2e5462455e99b700fa0b20000880501201b02dc967e7a2f4b25c09718d4ed1805ac1be6a33fce1dc348b81b86a09af4626c53415d5678ce55950c59a1700000600b7a592e02c08c62e33f82c0e1b5961eccec656f028, 0x4741ce5448c54a3708800ea20968070000020380700019c038070006d4610070f27fecff681a97eb5236b8b05b20380000502201804b3f3d17a592e02c09718ea1a9da30092836f1e4e2751b180b2b3062e68632170e923a, 0x415206e64042f818e6c80100000300900a04411003d46941b782a3d00219fde93a8c96e3604c04164076b2c36070e9061006000048050b27516622318a03a45e2101c00004811805b44d4afe67e7a12836f1e4e27519d2, 0xc678ca01003d47ac1fc6be4a0df1c3160da26a4c502236c01cff1c0a4613a0d6b10e42a8b0c61a8e16815000d60df3519fe70e448ddbb404400003005bd2c9702602d640235e35863199b0f02801c0000280601380b025c6, 0x62799f42b19b920a85f3ad02c461ccbb660eee9dd9b9b4b915d9eb303031deda47a1411cba3c10d444aa3a2eaea5ec5249514e0a80001100a01804b3f004cdc0b80eb8b86ef4b25c08c6333b19c0b22f16b13d0b87b5940d, 0x64b7199b6350f8f83643ad76cee9dde02c08c4c278f9cc3a144105a57cecc0c3de0b4000ce9c68661680000918a88cf857f56669ea40126f61640001100a01804b3f02f7a592e0480400c0133701d22f0ddc581b8b58c6b2, 0xa00000880900a0196661a916cfc0bde964b7199b635084425f06c880446183c0a0b2969d6bb6774eed11b8ad6c2f9cc816a1411e02293b0d32c2d65d96d0542859310a14000011012014030be732e2b5b61a916cfc0bde9, 0x159b635916eb5db3ba776f09e611802cf6c1ac190c0c0531d6f06a000088060120145f399715ad96661a916cfc0bde964b7199b6350f8eb5db3ba776f09e6402446bf862c0a02d48d670429c442669c310a0ef5eda3a, 0x639a0dcb52c8aecf35907092f6c2f07a002004000013606d0c4464002000030090220140182a458cfc0b9b480446183c0a2e74d6bf0594b4b948813ba392e8400c502cb32f4b25b8d86a4585006a11e01a7eb4334c6c035, 0x826c4f14e84628c8337674b92170120350000240280602200c151b44585ce9aacc67e05ef4b25c05812010be75a0588c38a814e65c5bb660fadabf3ba0b2315dda5a5ca0d59bc139d6c4f14e84628c8337674b9209310b18, 0x833ac4c16e068e1983f0fb537829df94b6388083581a0420a251c7b0e60040001100a01804ea3d60941b79de6f87f9fc16070ccfc0bde964b71a9184e59d06b58a7c0cc1a5333f00a00000880900a0199f817bd2c9701337, 0x63880995021c3d90d14e4fce803d9387ec965fd101812121965b8080000440480500d0099f817bd2c970202ab8d80966001d463cb583f8d7c3bd2837c2c1b44ff20a712dbc4f9de06b86a45be066db231aa150a0ee4a1ab2, 0xd60df3519fe7f0581c3b8607922c15f0464af62685d67c017f1a61cd2cc68dddc97db875da14b09c1ff5882a0010809f81a00001802bf82c027f5f6a302a0f30682e91771b010087c0cdb5905f667b231ae1d11d75af2a15, 0xc05ac9053186b06ec11667c3aed18c87da4613ae4e05835ac4bf8660d2348390aa0ca7f608b982971a833a91c218b5899b60afa172add518ea8d0fb2a4212aa525e5a440986b3555581e221440a2c160c8a7f03400003005, 0x56da8f582506de779be1fe7f0581c3b86d78d60dd822c3b999da319a4613ae4e05835ac566b240cc1a5315607e09901100000a018048117f05804f8f24a0e275837cd467f9c3b861dfaf81e00202a0235e01a05571192dc6]
private def sub_c_0_7 : List Nat := [0x43175992e0207e05706c8b0a2fc98c28bc3c0880001100c0140083c0040540181a4300feeb325b8c08b06c8b7c0cdb64635c3ac710161ec860a1f929ccdd9d01201a0000140300107805401003034862eb325c05acae32b7, 0x17ce648c0160020f0010150068601fab756175992dc6c05ac8116bc056d618c61dccd878dcb19051695de3b3d6606302e107b6c9123d0a08e5d1e086aa46449f1dbba92c59173f04c8e38b81aaae40980001100c0141e002, 0x317c8923d0a08e5d1e0bde0d5c5e91912a9819c700d16ca4f01510991e68a4aac31ceb22a482e00001403009b88c95c56b617ce675583c00584316b130afa172a8c71302122144024c0a80001100a0180481a75aed9dd3bb, 0x64af62eb3e02938d30e07bd2cc6ae4bedccc874dce7bc8ac7c84e856060b80000500c0240083cd780980d3ad76cee9ddbc2798e2b5b0be7324600b00202a00ee2325c05ac98c6673722358cda5779915d9eb303172432bdb, 0xcba15c0080000c14733e66630c730185100001802b8ad6c2f9cc885916eb5db3ba777aacdc88d779914dc06522f8783dc4b2137271ae9e66d7182880002201403026034eb5db3ba7762f9cceab0020541e003d780ba4582b, 0x6ee7e03e313639a170509868f7499566ece80931481a0700e633a7d21a3e4de1a231920c130000120440bb3f4586d1a581a0000240303c7e5a575e01c0a615f2e803000014030030020f00a8020340981760d09814c28e95, 0x945480058000220240580500c05d9facc51f868022f9917bf25b6fa4ea0100000601200c1301cc34b30018000220180280900615592e02c097180bb3f75aed9dd3bb715ad85f39900322df03360ba03b64635cba085b89e9, 0x3800003011012015c56b617ce640bb3f00615592e04c040100748bc5ac4f42898cfcc6333b19b922370f00271646183c0275aed9dd3bbd5602e33a080f3bdc20e6b6a472b373b20ec0f45303a92a02c000112be5f5c097b, 0xc0440185564b8130100400405d9f8eb016d2c5a8405ca9f40580000a018048110aac940bb3f0078130100401d22f16b13d0ac6333b19b9200a053ad76cee9dd801566938ec04a40f2ad0e00b3b62d52a9c608969737270, 0x7c491cba1127835f92200b00001802811012e2b5b0be73205d9f8030aac970260200803a45e2d627a144c67e63199c46e1e00446183c0a805aac0e00b4c29b53a1bcaff47633a084b88703cef73b61066ce6b01600004805, 0x15e9dd3818be44dcc9e02a0243705054802400002806079758073259178b418313d0a070000110120180280375aed9dd3bb17ce648c0160030099f81781415583b25c098098c00401dacb33c8bc3402cdcda5767acd3bbdb, 0x6a99fc4c319bd1a2f02dc911b879c580275aed9dd3bb38c88633ef70f21d87d83a8741342b42e04c00003009b88c970103c02ac6333b19d65835a6de56a97a1c56b617ce64469180de601d6bb6774eecdcda5c8aecf59818, 0x17ce6755e10c5b71192857caa211c56b607805701318cce235d6bb6774eec50026b4aef3228af3550d01300000a018048113d828000803016070090be733aaf0862db88c942be55108e2b5b03c02b8098c667d65835a6de5, 0x160485f399d5784316dc464a15f2a884715ad84c6020780558c667633acb06b4dbcad52f45c911b879c59180de601d6bb6774eec0dd9e07d199c75480f21d93803adcb694e322192bbdc5301b0000180480100602c0e012, 0x633acb0681c69b795aa5e86959ff45dc66b187598e05b92e2b5b0be7322370f38b005aac00e10c5a15c4c655108d033501204c06c6e1708cd23e1a0790ec3d03283a88f0bb7b90120cdb1b345431a0480000500c02400803, 0xc8a2bc84849036000028060160700a83c006eb5db3ba776e2b5b0be733aac00e0db88c9701318d6587b33b4d11ac66f2dc96a99fc0907b5139ec4c4c5b4b914579090920480000500c0240880b07800c0adc464b8098c667, 0xc8a2bc849178960980000600b7241e015c05acae348bc218b7068576ab756f2b2a036000028030160f00a8270020480dc8b0240000300502a0f1d6bb6774eedc56b617ce644685b632c62e4e1e0f8a273db1fd0a26262da5, 0x780540102711a048a4dd664b8098c319c3d7240d87b04d834266430a614442c6608c6a9de0030000440300517ce675583c02a526eb325c04c630f07b04ec66e4eb2b8ce2b5b08d75aed9dd3bb6ab7959502cc9e214235a5, 0x8cc1203b32a695cb735e8b136d032704b025bdc7dcd98900480006522f0d00900075aed9dd3bb17ce648c016b4aecf598184eef6df1247a14449e0bf0488c3ac000b0000440280675aed9dd3bb715ad85f399d560040180b, 0x64ac6359319b8c0af0f5c905184009655baaca9a55e5cd6d51a068b0240000280675aed9dd3bb02a0f001822d7809c0080256eaa48c2b004616f5900b372862eb325056c630f028c20c66e4dc617ce2dc56b6732234429ab, 0xcd0d4b3589304409910c6786c1e8150f9201121ed91008edec0a55607600c001512480a800681d0671813000715ad85f399131915d9eb303031c85a08317c8a2136528a0880000500c00c1183c02a088016bc43009eeb05b, 0x240183c5980d40900000a018088090022f9d6816715aadccbb6d6cee9dd80304604a010170aacdd92e148273aee3604c04b31b8cc23d2ddcfc31371606b42629629a08191cb64026337674baad8ae48246738858c031, 0xd61a8c13214044c66e4909950a694dd4304c000028060278d30f3e0630f63010260000140360264af61f061c637724990170be16c110000120141e2cc0258680a48b0340000481100a0181e33f02f7a414325b9180802014, 0x6dfa8ceb8ad1e4e2521026054cdc1ae145960a80000604c08c1e05b0540a8000060120440a02605580992dc467e05c0702600001802ea3d7dac0136eb1e4941c4b19b9381884b189518794d29ba860a80000500c3c928389, 0x1e40040101381a0bae282b11e54f588fa2cf0b00980000a0180880902600801bf82c027c1517f11e0af01325b88cfc0bb3701c0b800006633acb0302b00001401bf82c027e458220260ab5917f11e04c0000900a00401a50, 0xd7dac233ced0640e31a5c60508508432502f2325bdc40784e42903a000015fc1600fa1fb1a838000015fc160c658cc3e832000024088050078531483c598cfc0b835c340a2458300005449402e00002403005006fe0b00ef, 0x77fac1be1fe7060db7bebe0741a0d148c0760e06cc7007b8ce459c27108f2a303a000fe0b009f2ffbdc1d8382c7a8f582506de778399088f80f400005c698c88403b00004403005006fe0b009f2ffbdc00a506dfa8ceb8ad, 0x72e3bcfe86677fac1be6a33fce0c1b0014a0dbceb8add7d8cb19c8bb8a0ca06b19864b2ee48d901e7aaa357d4780f40000900a00d2836f1e4e2400a42d4675c56cac06039c86ac8498fe0b009f70c5fc2769272e3bcfe866, 0xc00c793f82c027dc317f09da4926234dee0052836fd4675c56b89485af918aba9580b82183059039c1d09aa5a0f41f5c9636c670102e0003c928389d7da8d0aa9ba500f80000900c01401a4c1e4fe0b009f70c5fc27692, 0x13e5fd1a6f7002941b7ea33ae2b479389485af80f2155372a01d9080717200783c598cfc0bde964a0d57ce02060000028031defe0b024c3fa199dfef7002941b7ea33ae2b479389485ac31b635428422194a803c07800005, 0x4a0fe0b024c3fa19a0d0d370ee184f97f09ced0e738306c005b78add7c0b81863391771505319c0d8158fb181f6bd342e1881aad83402366e8615b92db88c924d8451ce9f486b525c658b3582e0000140481100c00dfc160, 0xd60779fc16013fafb7ba342fe58dba82e0600790aa9b9500ec84038b9003c1e2cc05e0d5f00047b18080f00001201401eb06f9a8cff38770dafa45e2d0658981786856e03e87b880600000280601204401b7cdefac3519fe, 0x8657270310b1840bb16e1a63e6d965e85d6431ca9cac1f4aeb7001e00001802809007ac1be6a33fce1f5f0f20020480100fd641a15bc0d42e54e86b971f444b703b42c80b800005012018008034a0dbf519d715a3c9c4a42, 0x81a14013000007a8f582506de779be1fe70e3c8009bb2a6ed1d78faa470b1c002e00001802bf82c027f5f6b0d4787015dc504409b7597f01e0e01300000a018008034a0dbf519d715a3c9c4a4270c0781563291771419319, 0x81ac6415dc905c42e190010000140480603c05011812004cdd0c0150b7ac98c02ec3d03545c8b0280000280904c0f166014c3522c0a00000c0140481e00200d2836fd4675c568f271290b5837c3fce1c010263740b9da008, 0x457119f81766e0380980000c047013250aa16eeb1490260000480500c00f51eb04a0dbcef6be3befe0b009f6f87f9c3b861e40045681a00404c0a37676258c27383305a49da42cdc0739c00341a6e5dc982ac6522ee2832, 0x8548d8cdc90021889aef71f78c8cfb8bd570280b67e804c630f605cdd9d2eab326a46682be6b12649503900a7911deded476e20e85047aa4b3e244657816388305603f0e40a0000320140301101209413802b8b80992813, 0x633816e482b0026e51099f38dbddb9b651f60519534a32d7973589b0533645727386c9353e90d9046961e4830ac0500000500c04404819004cdd9f817bd2c940748bc5ac4f4282575aed9dd3bb04e2f9ccb8ad6c2344c221, 0x378e04d134b88526559a4e3b04f083cabcdc201384e5028001d401502a003561846d50aa80c363b44f22101500001403011012065d6bb6774eec5f39904a09dc56b611a0099bb3f02f7a59280e9178b589e85130e2f3f632, 0x120099bb3f02f7a59280e9178b589e7ed0b00812827056d630eb18c3cc66e480117ceb40b38a814e65db6b6130ee846bbb029695de645767acc0c19934219463bdb317c882024708e4d05a9107821aa91912770345b2815, 0xc0b724158010050099f81766f7a4073259178b589e85028fe1c3160da26d80a80768e138b0eb100e000088090320140333f02f7a6016a3d60fe35f25070c58368832564829b784e3bfac5bb07226b1a80a80003201403011, 0xb29acdc56d4174685ba0140000640300504ac630f027056c6400ea3d60fe35f2502c00c914a0a6de7780716311edd40793401e0000c80500da8f5f2506de77dfc605b93ac5bb07226b1a8070000320440280601209413b19, 0x33edcc0a552732eb5db3ba776e29b31a1764042853c008e91e3947326b6535b08d004461586ab552059f1d23806edea62cf03503db3ba32dcf443290b5008a80fc3e03400002806032094138010041a8ac3f14965b80d000, 0x7f7c5ea600d0000640280675aed9dd3bb784f30011185602f9ccaa97140941382b6b18758c61e63372400eb333edcc0a36c6cd1caa91a17651cc0850a08e0681b9e0788f44deb1661d6a00d00000a0180c82504e0045f6b3, 0xa1411de0bde0d5c5e91912a98ee1668107a56ecf030e7e002c0001900a0188c00256e0941380162cfc2072642af5654010f1b4040003ad76cee9ddbc27982f9ccb8a230059b9b65177b940800d48f42823bf17bec5868c1c, 0x21806800009604bda98db23d8040000060320140382504e0adac61d6318798ce05b92004015d60380a15bb24c6403c5f3ad02c461c52a9732ed9583ba776f09e601a3161880699e33edd1b35a5778ecc0c00b268f6f91247, 0x77868691bb859b91468bc279862c0c50a7bdc5ea611201a4d1c5374e4522f16b1fd0a31c32eb61302348c605004830f03f061c5b4085b503402a5153b86c4f00500000a0180cb8a04a09c009a16cc00adaa4b01455e4cba2, 0x784f308c06f17ce640601604a09c15b4d0048618ce05767acc0c3db31691e850477bdc5ea6293014f498b2fab380280000600a06412827633726d2816766f6c23eb375aed9dd3bb17ce6523bc10d58c80082b6b18758c61e, 0xec6702dc90038ca45e2dc2171192857cab7544200a37267c061966e6d977b8421f645a91ac6a1015a1d0809751721a0ae0140005f399715ad846bad76cee9ddb38d0a2611080c0000180c80500f22ee232575aed9dd3bb, 0x36da140623418e2ac058000323c92838904a09f5f6a3452abd5d03e0180000301900a0958c61e04ec66e480175aed9dd3bb014674ce3bc01400003005032025d6bb6774eedc56b604a09c5f39911ae2f5582b69a0090c180, 0x14edaeb3ba64aeec0d99d338ef00380000a0180c82504e0ac05b5500ed630eb18c3cc6702dc97f003c2fdd664b71af29c06540b0a5e4f0e20300000600a06412b18c3c09d8cdc900402d0c00ad47af807a2942aa273db1f, 0x632c6003dc9c3d0364580a010eb5db3ba776674ce3bc0040000280601204409807004cfc1f8080100000480600a0640101300f03645825631879458544300280001900c0140882504e004013196317270f0070160fc063ad, 0x18024078050217271ab3681b86a09e2a64004c0000b00d8080800000401c04acc01e0000580500d71806000016c940580001002af480b00001c0b80a00001c0880967e0200000207801c0001900c0240280204a09c00813, 0x800801000024088060060041e2cc67e05f345e964b813013180020000481100a01801eb06f9a8cff3877f00941e2cc024cfc0be1abd214192bb976850ee3604c047381b3e066c085daec858ac704302dc1400c00006, 0xa0200600701400808bad76cee9ddb8ad6c2f9c5b99d57868020217c0cdb2eec8c6a13d8fb1c0f86742be85cfd829de645d66261a398f3384246398bba58f71483389a035950391166cb3a1b48c82240680000e02601003, 0x715ad84c6240638cdd6bb6774eedc5c0a02c67d10b73dee188210141f649691b662014f1dbbdb59e11ec71582ace8c088000100280300502002c038190120359bc1363fa1314b146419bb3a5c90480340000f0200640080b, 0xc8aecf59818342f6cc5b6648f42823bc17bdc5c3554ca4638068acdb1c55c103a26064300180000c0200480b00e0140780a018064080030022f9cc80d91786a06c1363ec533a6abc42c633466e6a59ac49e846337559cdc9, 0x2040038039170370d621826c618fe68d04c659e5c9c0a05406800012064078070160400280601800c008be75a0588c38a814e65db6b6774eede13cc01b8ce45c0dc3588609b1863f9a312684628c66eadc9672046d2bbc, 0xa0240100703204007812b8f82991b1cc50cdc020210040000281101e02406019c5386206be066db230531c024000098110220000680a0100473a66d65f9ad9401100003405008048c9f45e6b65e0440000903203c02806, 0x66800280000802407c0d00a0000400202201408019d8f8a58f8040000080681366000800002014023370020000080980c654008000020177480100000401da38020000180580c01203c09313004cda06e1a82600800006, 0x67f40a8000160500886602a000018112c0050000037f00440001102402e0d00b00000d2801200001691811000014058117680140000370e0440000a01603cff00b00000f5800f00000dbe00b00000f5180a0000140080c, 0x180740100000401c018050020380100000a0200a04e00a00001b860100000501001e0100320a00e00001ebe00800002010004c800100000e013428040000080c81063e01c0000401000b3d8020000100380966e01000015, 0x1004c048012de00400005012dd804800012010051df012000090036de024000080130b0040000160300c81052202c0001201200dc480c0000200180982202c000031e40240000b02202034808000017588080000540a002, 0x100b00201c020039460040000301a04c848030000140197f0060000a01113e00c000020020400301900800e0580100004c0500d00885402000]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3427 93 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 432800 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

private lemma scoreFromPerm_eq_foldC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      scoreFromPerm G σ acc xs = xs.foldl (fun a pr =>
        2 * a + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) acc
  | [], _ => rfl
  | _ :: xs, acc => scoreFromPerm_eq_foldC G σ xs _

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 432800 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 432800 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
