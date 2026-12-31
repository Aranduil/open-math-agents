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
private def cube_s : List (Nat × Bool) := [(43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 432800) = true := by decide
private def sub_pt_0 : List Nat := [0x6e14b0005e14b0006e04b0005e04b, 0x4b0630001b0630006e24b0006b24b, 0xc03528b000780630003c06300063063, 0x1803538b1c03928b1c03528b0c03928b, 0x4947101403948b1403548b1803938b, 0x496710004167100039671000514710, 0x4d87100049871000516710004d6710, 0x51a710004da7100049a71000518710, 0x520710004a07100051c7100049c710, 0x5a671000526710005a471000564710, 0x514810005e871000568710005e6710, 0x416810003968100059481000554810, 0x5968100055681000516810004d6810, 0x51a8100059881000518810004d8810, 0x564810005a0810004e08100055c810, 0x5e6810005a681000526810005a4810, 0x4d691000514910005e881000568810, 0x4da91000518910004d891000516910, 0x5a491000564910004e0910004dc910, 0x568910005e6910005a691000526910, 0x59aa100051aa100049aa10005e8910, 0x5a4a1000564a100051ea100049ea10, 0x4dcb100049cb1000568a1000526a10, 0x4e0b10004a0b100059cb100051cb10, 0x5a6b1000526b10005a4b1000564b10, 0x4e0c10004a0c100049ec1000568b10, 0x5a6c1000526c10005a4c1000564c10, 0x526d10005a4d1000564d1000568c10, 0x526e10005a4e1000564e1000568d10, 0x5e9310005a7010005a4f10005a6e10, 0x418618005d6618005d461800494618, 0x5da6180049a618005d861800498618, 0x564618004a0618005dc6180049c618, 0x5e6618005a661800526618005a4618, 0x59481800554818005e861800568618, 0x5d68180059681800556818005d4818, 0x55c818005d88180059881800558818, 0x5a0818005608180059e818005dc818, 0x526818005a481800564818005e0818, 0x5e881800568818005e6818005a6818, 0x396918005d49180059491800554918, 0x558918005d69180059691800556918, 0x5dc9180055c918005d891800598918, 0x564918005e0918005a091800560918, 0x5e6918005a691800526918005a4918, 0x55aa180049aa18005e891800568918, 0x49cb18005a4a1800564a18005daa18, 0x4a0b18005dcb180059cb180055cb18, 0x564b18005e0b18005a0b1800560b18, 0x560c18005dec180055ec18005a4b18, 0x5a4c1800564c18005e0c18005a0c18, 0x5a4e1800564e18005a4d1800564d18, 0x5e9318005a501800565018005a4f18, 0x59452000514520004d452000454520, 0x55652000516520004d652000456520, 0x518520004d85200045852000596520, 0x51a5200045a5200059852000558520, 0x55c520004dc5200045c5200059a520, 0x5e2520004605200045e5200059c520, 0x568520005a6520005a452000564520, 0x594720005547200045472000354720, 0x598720005587200045872000456720, 0x5e2720004607200045c7200045a720, 0x568720005a6720005a472000564720, 0x55492000514920004d492000454920, 0x516920004d69200045692000594920, 0x4d8920004589200059692000556920, 0x45a920005989200055892000518920, 0x55c9200059a9200055a920004da920, 0x5a492000564920005e29200059c920, 0x51aa200045aa2000568920005a6920, 0x4dcb200045cb200059aa200055aa20, 0x55ec20004e0b2000460b200051cb20, 0x4566280049462800454628004e0c20, 0x49a6280045a6280049862800458628, 0x4a06280045e6280049c6280045c628, 0x5a6628005a462800564628005e2628, 0x454828005e862800568628005e6628, 0x596828005568280045682800594828, 0x45a828005988280055882800458828, 0x55c8280045c8280059a8280055a828, 0x5e2828004608280045e8280059c828, 0x5a682800526828005a482800564828, 0x49aa280045aa28005e882800568828, 0x5a6a28005a4a2800564a280059aa28, 0x55cb280049cb280045cb2800568a28, 0x564b28004a0b2800460b280059cb28, 0x45ec2800568b28005a6b28005a4b28, 0x5a0c2800560c28004e0c2800460c28, 0x568c28005a6c28005a4c2800564c28, 0x564e28005a6d28005a4d2800564d28, 0x565028005a4f28005a6e28005a4e28, 0x5e932800569028005a7028005a5028, 0x514730004d47300049473000454730, 0x516730004d67300049673000456730, 0x518730004d87300049873000458730, 0x51a730004da7300049a7300045a730, 0x51c730004dc7300049c7300045c730, 0x5e273000520730004a073000460730, 0x5a673000526730005a473000564730, 0x45aa30005e873000568730005e6730, 0x49ea30005daa300051aa300049aa30, 0x49cb300045cb30005e8a30005e2a30, 0x5e6b30005e2b300051cb30004dcb30, 0x5e8c30005e6c30005e2c300045ec30, 0x5e2e30005e8d30005e6d30005e2d30, 0x5e8f30005e2f30005e8e30005e6e30, 0x49aa380045aa38005e9330005e3030, 0x564a380055aa380051aa38004daa38, 0x45cb3800568a38005a6a38005a4a38, 0x55cb380051cb38004dcb380049cb38, 0x560b3800520b38004a0b3800460b38, 0x568b38005a6b38005a4b3800564b38, 0x4a0c3800460c380049ec380045ec38, 0x5a4c3800564c3800520c38004e0c38, 0x5a4d3800564d3800568c38005a6c38, 0x568e38005a6e38005a4e3800564e38, 0x45aa40005e93380056903800565038, 0x59aa400055aa400051aa40004daa40, 0x5a6a40005e2a400055ea40005daa40, 0x4dcb400045cb40005e8a4000568a40, 0x460b400059cb400055cb400051cb40, 0x5a6b40005e2b40005a0b4000560b40, 0x5a0c40005dec4000568b40005e6b40, 0x5e6c40005a6c40005e2c40005e0c40, 0x5a6d40005e2d40005e8c4000568c40, 0x5a6e40005e2e40005e8d40005e6d40, 0x5e2f40005e8e4000568e40005e6e40, 0x55aa48004daa48005e9340005e3040, 0x5e8a48005e2a48005dea48005daa48, 0x59cb480055cb48004dcb480045cb48, 0x5e6b48005e2b48004e0b4800460b48, 0x5e2c4800460c480045ec48005e8b48, 0x5e2d480051cd48005e8c48005e6c48, 0x5e2f48005e6e48005e2e48005e6d48, 0x564d50005e2d50005e9348005e3048, 0x568d50005a6d5000526d50005a4d50, 0x5a4f5000564f50005e2f50005e8d50, 0x5e8f5000568f50005a6f5000526f50, 0x5a4e5800564e58005e2e58005e9350, 0x568e58005e6e58005a6e5800526e58, 0x5a505800565058005e3058005e8e58, 0x5e905800569058005e7058005a7058, 0x5a4f6000564f60005e2f60005e9358, 0x5e8f6000568f60005e6f60005a6f60, 0x527060005a506000565060005e3060, 0x5e906000569060005e7060005a7060, 0x526e68005a4e68005e2e68005e9360, 0x5a5068005e306800568e68005a6e68, 0x5e6f70005e2f70005e9368005e9068, 0xb90620108906201005e9380005e9370, 0x9c46201094462010b94620108946201, 0x91882010b4462010ac462010a446201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010bc882010b988201, 0x9c4c2010bd8a2010bd4a2010bc8a201, 0xbc8c2010b44c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010b54c201, 0xbc883010b5622010b5222010ace2201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0x9c4e3010bd8a3010bd4a3010bc8a301, 0xbc8e3010b44e3010ac4e3010a44e301, 0xa4a230109ca23010bd8e3010bd4e301, 0x920c4010b5623010b5223010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xa49040109c904010bd8c4010bd4c401, 0xbdaa4010bd904010bd504010bc90401, 0xb24e5010aa4e50109a4e5010924e501, 0xbc8e5010a48e50109c8e5010ba4e501, 0xa49250109c925010bd8e5010bd4e501, 0xb5525010b5125010acd25010bc92501, 0x92506010bdaa5010bd925010bd52501, 0xb2506010aa506010a25060109a50601, 0x9c906010a45060109c506010ba50601, 0xb5106010acd06010bc906010a490601, 0xa49260109c926010bd906010b550601, 0xb5526010b5126010acd26010bc92601, 0xa4a260109ca26010bd926010bd52601, 0xbdaa6010b5626010b5226010ace2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xb5507010b5107010acd07010bc90701, 0xa49270109c927010bd907010bd50701, 0xbd527010b5527010b5127010acd2701, 0xace27010a4a270109ca27010bd92701, 0x9c928010bdaa7010b5627010b522701, 0xb5128010acd28010bc928010a492801, 0xace28010a4a280109ca28010b552801, 0x9ca29010bdaa8010b5628010b522801, 0xb5629010b5229010ace29010a4a2901, 0x72883110628831105a883110bdaa901, 0x628a31105a8a311062c831108288311, 0x6aca311062ca3110828a3110728a311, 0x8ad43110730a31106b0a31107aca311, 0x6b1631108c1431108b9431108b14311, 0x628c41105a8c41108b5831108b56311, 0x62d4411083cc411062cc4110828c411, 0xbb944110bb14411073144110bad4411, 0xbb564110bb1641106b164110bc14411, 0x73145110bad4511062d45110bc1c411, 0xbc145110bb94511083945110bb14511, 0xbbd65110bb565110bb1651106b16511, 0xaad4611062d46110bc1c5110bb98511, 0xb3146110ab14611073146110b2d4611, 0x6b166110b3946110ab9461108394611, 0xb3566110ab566110b3166110ab16611, 0xab986110ab586110b3d66110abd6611, 0x62d44190ac1e6110ac1c6110b398611, 0x83944190a3144190731441909ad4419, 0x7b5641906b164190a41441909b94419, 0x828e5190728e5190628e51905a8e519, 0x730e51906b0e51906ace519062ce519, 0x73145190a2d451909ad4519062d4519, 0x9b94519083945190a31451909b14519, 0xa31651906b165190a4145190a394519, 0x62d47190a3585190a35651909b56519, 0xa41471909c1471909b9471909ad4719, 0xa3587190a3d67190a35671909b16719, 0x72906210629062105a906210a398719, 0x6b1062106ad0621062d062108290621, 0x73146210b2d4621062d462107310621, 0xb414621083946210b3146210ab14621, 0x62d48210b3986210b3166210ab16621, 0x931682106b1682109314821092d4821, 0x5a9272909358821093d682109356821, 0x62d27290b2927290829272906292729, 0x731272906b1272907ad272906ad2729, 0x73147290bad4729062d472908392729, 0xbc147290bb94729083947290bb14729, 0xbb587290bb567290bb1672906b16729, 0xa2d492909ad4929062d49290bb98729, 0x83949290a31492909b1492907314929, 0x7b569290a31692909b1692906b16929, 0xa41c92909c1c9290a3989290a358929, 0x82928310629283105a928310a41e929, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0xb2d48310a2d483109ad4831062d4831, 0xa3948310a31483109b1483107314831, 0xa31683109b1683106b1683109c14831, 0xa3988310a35883109b588310a356831, 0x73149310b2d49310aad4931062d4931, 0x6b169310b4149310b3149310ab14931, 0xb41c9310b3589310b3169310ab16931, 0x82928390629283905a928390b41e931, 0x731283906b1283907ad2839062d2839, 0x73148390a2d483909ad4839062d4839, 0x9b94839083948390a31483909b14839, 0x9b1683906b1683909c148390a394839, 0xa35883909bd68390a3568390a316839, 0xab149390b2d49390aad49390a398839, 0xb3169390ab169390ab949390b314939, 0x92d4941062d49410b3589390b3d6939, 0x93569410931694106b1694109314941, 0x93da9410939894109358941093d6941, 0x51082000490820004108200039082, 0x43882000690820006108200059082, 0x638820005b882000538820004b882, 0x5c8820006c082000540820004c082, 0x6e0820006d8820006588200065082, 0x521020004a102000421020003a102, 0x4b9020006a102000621020005a102, 0x4c102000639020005b90200053902, 0x651020005c9020006c10200054102, 0x3b2020006e1020006d90200065902, 0x5b202000532020004b20200043202, 0x4ba0200043a020006b20200063202, 0x6c2020004c20200063a0200053a02, 0x4bb020006e2020006da020005ca02, 0x653020006c30200063b0200053b02, 0x543820004c3820006e3020006db02, 0x6e58200065b82000653820005cb82, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6590a0006510a0005c90a0006c10a, 0x4a98a0004298a0006e10a0006d90a, 0x6a98a0006298a0005a98a0005298a, 0x5418a0004c18a0005b98a0004398a, 0x6598a0006518a0005c98a0006c18a, 0x53a8a00043a8a0006e18a0006d98a, 0x6c28a0005428a0004c28a0005ba8a, 0x6da8a00065a8a0006528a0005ca8a, 0x5cb8a0005438a0004c38a0006e28a, 0x439920006e58a00065b8a0006538a, 0x639920005b992000539920004b992, 0x651920006c192000541920004c192, 0x53a120004ba120006d99200065992, 0x6c2120005421200063a120005ba12, 0x6e2120006da1200065a1200065212, 0x653920005cb92000543920004c392, 0x6c29a0005429a0006e59200065b92, 0x5439a0004c39a0006da9a0006529a, 0x6e59a00065b9a0006539a0005cb9a, 0x6e3220006db220006c32200043b22, 0x653a20005cba2000543a20004c3a2, 0x53b2a00043b2a0006e5a200065ba2, 0x4c3aa0006db2a0006c32a0005bb2a, 0x65baa000653aa0005cbaa000543aa, 0x5cbb2000543b20004c3b20006e5aa, 0x1140006e5b200065bb2000653b2, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0xffc00000ff400000204000001f4, 0x101c000010140000100c00001004, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x11140000110c0000110400001084, 0x11340000112c000011240000111c, 0x15e]
private def sub_c_0_0 : List Nat := [0x5443f65d00059eb40d725e0009752da5c4bc3b12e0004b69765ccbc9720012da5d9732ee5c8009713765ccba9720025c4dd9732e4004b89ba96d2d8009713752ea5d0012e13c4df0012e13bcde0013765c4b800135916a2d, 0x520bfd800b50969893c0009713753baff6002c13104b0a09e13b8009bb2e058cbb52698d3b8b009cbf93b800971374260b14c72ec004b94bb3754a25e2632f4c62a91a92e948cba0012e45b08a574b405009f97a6316eae1, 0x5583b553a6e055380004b89baaa52e2a44d69e07f2dc558b74150ee6009bd3002807eb957a21e9780004409e168ae5800005deab95226b1dc9b5560254f00025c4dd4eea3d2fa7809898d3d8b3096bf93b8009713753ba5f, 0x5e66b813a1e596b4144ae6024048004c64db316624e20013765c2615240f93027913a1057ace10009765ccb89baa415c2921629853ba944bd2f4c613197d2fd60af735d305604c29793807eaa71db31936cc5989380002dc, 0x57097a5e98c262971492904c22c6704e15489ad3c0411fca88090120012e25ccdd4ba97898a94520ae1490b19c2bd93bcbd97d2fe60cc29c4984c625c1daa9d370fd0820496ece10012e26ead857698580b00404981602db, 0x1dd38c0026b4dc3b6708005f8bf50f4e00012e52ecb89ba97898cbd318aa45a088600b1d7d8b1160988280415e92e8004b94bb3752f13197a63154a5c570a525d2900242c08ba915489e1800fe5ba0480025d9732e26ea94, 0x9baa414909b5ea268a4a91568c00772a39c80025ca5d9713754801252426d30a5e2632f4c62a997d2fd2e4ba5229805809a9c0bea60cc29c5384282c835cb1e7184e5b2af17a02807cb0d6f0135c83f47f2a49740013626f, 0x5de9e07ea780012e52ecb89bb2e94801252426d30a5e2632f4c62a94b938671ce4162ac8772ae56e3f8a4ad85f60a9802e44c0134142e35640025ca5d9713752f13197a63154aa4530a8c76b0056e980272b258e4d159000, 0x9c60025ca5d9709912f13197a63154a5c04c9ed3783c04abed6c3000a012d641ae5343fc77a809c60026ea905242c44d8b0134bd65d00097137548a626000f17dab20009765ca5e97a63098ab24daab13c0fe04c9b156000, 0x2632f4c62a952426d71300522269302d9162ab130ac75c66b813ac8536b7c1f2f30a046935ce40012e52ecdd970ab132290024a484da614bc4c65e98c55297271ad95c4bbc58b0004a9813da6b4dc139639ae53640078281, 0x578bd04d03e586b7809a9a0013765c29052426d3088835ca45302c8134135718283209ed6205007cbce730009729766ece3558a400929213697898cbd318aa56c8b19c88788cac85346ba728009712e52ecdd5200492e25e, 0x52426d7db004c09867302858e878272e45e80a81f2de9c60026ecb94ba0492e25e2632f4c62a9520a484daac4c8aca5d4e39caa694d0009729765c4dd520a484da614bc4c65e98c55339963a9a43c2d08c8ff590b9148a60, 0x5de139639ae536400782815360025ca9a4d8ab13225e97a6327182504cbbe718009729766ecb85349b12e25e2632f4c62a95200494909b5589915909a5f6c01304ba9c6b667204e9c60025ca5d9bb2e12f13197a63154a90, 0x4d49b4768120012e26e89b29498d3683d4c80025ca5d9713740925e2632f4c62a94b8a4948261136ab1322b21352e97db004c0a695226c53138d3729b04d398142c743c139642e45e80f961ade02604c004b94bd2f4c62d9, 0x9ba04934813592a45478b04bc9d00025b4ee9a48b30159b2ec422744bc0025ca5d4bd2f49898c5520480981200096c8b2779c004c004b94bb3752f13197a63154a5c02404c6a0b6114a4547aba1342817daa24c89bd5b83d, 0x9bb2e12fa5f0009752dcdd024971348ec026af5548fc4e83504f292520a24429d759cb5859a6900137548a8f510210ebad45dabacc72740009752dcb99ba970092691d804d54ac91f92f567a741a8a49480b110eb3809000, 0x4e64c56913750264d6d09e290af9398009713754801252421530a69552a6cc62d35a49cd380843269894093656aadd4105031ab5d7203e162af173264050b6d398009733765ea895a464d4d8009baa454d0009709cd3a000, 0x12e65eabe00004899cde4be9a52e2745a4ab04503f4e6a60098ee4d4af40026902497169ad21086b84529a5729cc5a2ac0013765ca5d520049490854d29cd488845a72f49898c5529cc004dd4baa400929210a9a52e088, 0x16046272ce600137580884576b3042a9216c27c452ba9ca0026ecb84c7390004dd52738c004dd5252e80026959b37e6f25f02497042ad35a4210d708a26ea6939a8116864c13992572bbc4e8fe578b8c58aed00097498acd, 0x4d937e6f25f4d20492e26d9c23b55b9335309901faac57c63154aad0543f56aadc5ba45c20b00576a68424e7001399368ee1daade730009bc97d348124b8b3576cba9c73906a08a108b4968935500644142835de4cc7eaa5, 0x269ae6fa5f4d20492e2d35a2a5c429ae0832e95d0b69780015ecdf9bc9a4092be59a63137ab7552ab8990130509aa70ce7548a5c7f041292b556d91807f2f17a05029200134abd57cb34c62a90269a8774e7548af4004e6, 0x5255ecde4be9a40925c0269a95baa44d939c76937108b4d688851104d541a800504dc004df4be9a40925c9c6a6a7428210a350152d25024dc9b8009bb2e1314e800004d3514957a97c094e6978210994e356ebb55b800, 0x11421168cbc52e4d420a8057e6455eada57e0012e94857a0012ea5b1d8524004de4be9a40925c57a5249ba731a82294d2d210821568ce45060a0c72b75004d554ab69d2139352e39ce4615213700096c7e4e9001375442b7, 0x1f80026ea5c5242295d0b652cbdc6a0fc506640c72e55b84007e0004ba4cc9a26d500520c8ada1f80012ea5b9713753ba8f1d845980aa91623f131a885160a07600026e9b4a4a6a4d2b366fa5f0249715226b5db2ea718d4, 0x50bbc7eaa522e3b15d89a1d80025c4dd972971492931a8979300ec1143f1682c197a6305009f5bab85510fd1d80025c4dd9729752e292526978450d44c03b1318849caaec8c4bb09c27d522ca5742d87e2d397a4c4c62a9, 0x26e4d46a14800137547937001375481350013787e11700137c760781f8001348124bf3789ba6d292b35352bf9cc9b0760849c62155629807e3b0001374da525352bf9cc9b134acd9bc97c0925c5a6b444288826b38d40191, 0x4d20492e0849c6a6a740851a82213a2ac4bc9cd2f83e07eac95e26a16214178a6d0012e26e8d4524a41308b3162ae16aaf010a2784eafb58ca60440fe594b884218d4c4b94209d75be9a8004b84e097c004dd9709852f000, 0x9bb2e12e26a522a3d5c0845a8b4c98cbd318aa55da6022cbc10f04e5e29ec2091600096e5ca5d5a8b4c98cbd318aa67011607cbc426aca35cb101fa6c4de3b8a62af22c0025c2714e20026ecb84c09c8004b84e49c0000ec, 0x5cc75d300004b852076269024aee7289a976458988009713752e26a4c0a3d48ab85aa2108b08531c98d4184e266b295793422c0025ca5d9713752e26a522a3d5c084576b5169cbd262631549164c22d84faf122c0025ca5d, 0x2903b130aba09a2d45b2bb134b557802504c0fd742e55be75d308001d8970208a05f60f550af20269840025c2903b1348124dab4d68a7010a220d74ba9c7391392712622d4582ba07c104502fb07ab557802504c13970ade, 0x1fc9a80025c4d2221318004d298166abe552631308004b852076269024981308849c6a68428d41109d1562734be0fc4f013564a85300004c0970a40ec4d204969ad14e0214441ae97538e722724e29865d84b9ca9840025c, 0x12e84e9355702152f2d50269a84218d9d09b544269532144212f14da0009aab89742154c25e5aaa2177ae0318105302f10a2a200001304c3f93a2a159a631802845100026ea8a4da0014c2d45a6b355f18c50827950ae2, 0x262d10f25c5e2b2c3c0424f2a641284135cb852fa9b3189b40025e4e6c05790780849e5788505120009aab89742152f2d513a9b539af20f01093caf75e2af4282b1552ad4159325109aa74a6d00137544a880012e13ca79, 0x532630c8a5f510001422dd57aa3c002f45ea1054580026b2e81e09b5eaa280013597412c2826d07826d7daf4084a2400135974970092694c298c42b00168ae44eabc5f72ec1e26d4c60016aab89744d52f0854dabc059a89, 0x5e6a24002f4574b5c4ea8a5260016b2b931ea28004ba166a2580a88168a20004ba166c054501343ca2c4eaf651009548aba5ae0ad422bd532b34d725f51000021041532b856f1914beaf8c6291000bd96da8f056a216b842, 0x5dc97cc80865a44d4002630f02784f00026b2e9442899769b41e09b5f4bec212bd5161415d2d75140ac4f28413c0017d2fb57a1096c2bb04a0a952ae3502b5d6f85156a4c89b2c758864145800974a2580851516a4c4e841, 0x50c9a8002a956338d3f28316a3b95aae54f84c9442ca322a24004e350e2105aad45944cc9a2af5100017926d138bdd5eaa91a8970202d54f20949ace9562bc55c02631d3913189d0a09a95a9324f40025c27a4c60015f2ec, 0xa29f16b918056a8d422bd4f4001352f10a29a8002f24da3512e2d5570bf17809c080bdd78a7957a09558aa926b3a53d28913ab7d3502b10aa2e61a9397f30a60a6a0012e65f2930009c52f8865160004e0d45889a844932, 0x84af54202b5ae144282b55b0aec12aeb9d246158ae3264b1d649912300025da854f83b48c2a42300004f0d44b81e01e0415ee9aa5d84b4f4a256e0255d0a9c9ace94f8461522a31daaf542a7a0000ac152e85120012e013, 0x9c81304f0d44b81e16a82504ca3a74a6a164bc44e2914d40006a25c4d4bc04e26a0002785991813aae4438865a4af949cbf4f49de5d84b986bcc1e2f69833093d0005f8bc01e09b5f130e60cc24f40004f0d44b89e97d2fb, 0x574b5e610860553052f935512a58004bf526a24000b20a0bcd3d0005eabec280425e89a80027a9c89a81e03d230be88c0004f53904f0d44b80f01eafb2301095e8b2508b5c159180009ea7204c5aa9a8128265dc9a80027a, 0x1a89703c04b0a09fd7889c084a45790132940008c09e1a89703c03c4d40f67209d136be261a7a52c108a504b4fe4d570a919d24d400025054b913f80007b3904d83c602b60098254f8a893f8ed294ad0a50001a89703c2ff, 0x560004f0d44b81e08c135294c040982b04a0a975adc1381096da995ba630c8a5f0540006a25c6021443c2e75b098820af7574b5c4308905697d6628451e6395eacd5840ac004dd970971312d851a10415ad74c40009a89e, 0x982212614c30560012f09c1a897131ad55ecb6d3b84c51ec04149d7026a2d7598c512a6660abd98530c158864cc108592f313f38d3ea8610e3c1662ab2643b54a02b000b99659900840006a265580ae4592e61fe9f94f085, 0x54aa10212e33aeb916f8515886416389e4e21080028457c63144cc098330a61a8810a278000d410c22563a86264144000b316538d5d089084000152634bc2701583c07aaed7c2f35ea2cc5904e09938d45afd112af944ac8, 0x5eeb713b84c51e75d80adb5d404c2888632464d68aca53aa65448b2200af660af45413084ecc3988a1d3f4c51dd318210005ee9c5332c1318a24804c14faa76610849861440002b0549786a2630780f55daf55f4bec262bd, 0x164bc172aca3ae2256fce313a2780009c13ebc2718b30a2000212d8078a9c1525e1a898c15ad55eeb702628f3aec056dae50262c97a2ba13a64e71a99112af56629d50e531550ed266a50158000549786a26304a0ac212d5, 0x532af4260b55742704faf809800025a7d51a468129005c8130001499d2a10210000549786a263084b601e02b04cbbd772e79d21315c0515eebc44f0b24e2bc172afe318a24eba99982b7d5ecc213b30d4402b00021977af1, 0x5902704faf8982af6614c398821262ac35a821d43933268a955782504c1456f03d3ae3b973087000bc059a7e50e278774c61dc0017829f232278000265b22cc274e34f227c12ae00a20001525e1a89c55f0424cc0ad422cd, 0x1dab513e0851dc0014128604aaf56a83c07abe84380005612c1525e1a89c5332be084130c60879c69f48d2c81dca08129005c8130000f05604c876ad44f8214770000549786a27157c1082618c532a241584b4c62d55d2fd, 0x5163b4004e30549782608605612d31851326b916b826138b995c8b30a20001525e1a89f67184c10c0ac25a6353221c8c2c7570a705983d1dabd028aa50a20014cce31dcac09b2d410aa155e94e5eebe41e9180009f671932, 0x58621c0002a4bc1304302b0963512e2639c69f4288b2234bf15cac71382757c8ed53221c202bd1dca2d52a8557ca2412826982b826103c988a8262cc60a20001525e0982195c89c05612c6a25c4c664d6f8265c6bac1498c, 0x10c0ac258d44b898c2888916ab457eabe5126314cad453a21d78ad71380f01e9d74fcb0d7d2f4080af532a8701c3bd5300e00096c0700e0000ac25afd054978260864c6bc41e03d5f4bd2608b3984b1e618851380004e09f, 0x5aaae0132ef51c6353826759a3f56a27c10a0ac004b84f60a80002a4bc98c6a02b0960394203c5aa094132ef01c0001e03d5f4bed5e83c0000a92f04c10c0ac258d401c52409ce9562af968acf1124c94300e0000a92f04c, 0x59aaf8c62a90263b12e4e35342205a300572a844eab2096000072799d00aca40d49749793689b0f026934a615f6c00158000553a12e2840560f41e2fb5c42681328c0560013c8784bd3a0202bd5f0be44f83c000a10a482a, 0x9d00ac2625c5081e0a4a5e078a6566a704e2224158004f20a8202bd078bd81e83c0009e6741481a82c25d25e0f0048261311081300025c2900484284b1089a5302cd57c631548131102d1802b95422744d2c509800134a60, 0x84a642003c5ac2c82704f5fec055b2ce11099c4e08610ebd01eac05e24cc582850560017fa5e4ccae84faf85bd304804c25cd30c130b05c82700008957427d7c4c198530c580845902200025e9d09c1388890a200007279, 0x9c83c263050ade6f8264bc4dd4d30102613d6b04007ea657a89a13eb756e1933189c41580022e0380700001d3a0152790565206a04c4bc9b43c03d1349a530afb6000380002b01c9e4154e84b81e014a5e0a2af94498c, 0x50001401344e41e131a5e26ea68580b50844cd582a531cb641f9745acac4278420009c83c25e5342d49b8b09be98d5c2c81340f444ac35f6100210004e41e26fa634bc4dd4d2a80500994002b1602d571ab309e5d15b03c, 0x5e02c1662f31082244fac1056001390789be98d2f1375340a18082b02613d6c83f07abd96b2f35720a44f83c16ca11472bd10aa65609ae050001732ba31e0f00003c4e41e26fa6326ea68580420520a174ad909e0fc1eaf0, 0x56052c158000264dd4d2d55702116a2d357cb34c62841142d95d0a013ea854bae11fa0ac0027226ea683c25e4c737c142bc07e0f41584f602b38580b5570b2d7888435c27d618280009c83c2639be0a15e03d07e9789ba9a, 0x840009ba9a056269390fc09c0f41e2fb0842d85aa5c5e61001e0005aeae9450404b89a4450420003f02703d5f6be95ea02140b592e2840520f0001374e43f25da9a5aaae01598e10821541ce426613957af0268b285aaf1, 0x56138202f05ac2681e8295f6be954abd0840013083c4e44dd4d03f080bc97d89a080001392630841e13b27459aaf95498c078001391375340ac1e4e44c61083c04c0242101580013426d6284c0009c89bce44c62143c012, 0xac440890000a130a5c10e2d8440000509a5302cd57c6315481326ea692e0129ca2c0420ec114b2d5d08514027e722975f6b841ead55423f4438000a29844300001c13c28800050108278004e43f09bcbb5341e12f263, 0x9e048420850983b4000b5164280428d40002265d0b5000280590b31082d00000e5342cc0000e26e2c800051024280000514d227c001170ae2740008a1361644e0009ac1642c80001c9c84d8001129784500010c03844889, 0x10804d502f143c2d96525e01e1413580f00096c0780f0003b4772d5266000988fd13e630990001faaf8988001fa27d66918000145300fd0000388b8ee1dc00027a690249709ba9a9762c2728ee0002d4070ed1da0014d137, 0x9772e92f0850984d09a8005aa98134abe31898409acd1f8138132f04f00fc1f04b5886b89a0004d298166abe318aa409a5c29012c0908410a13150abc5302c407a025e0a548c84b0009a5302cd57c63154ce0024970a404b, 0x586ed4209eb054a84132782940012e93d27a0012e9292520025c4dd62a524000514b8024004c7993330040099a533a6800800131e64ccc99a01c0380099401c0380010c3ba7014800021809936000a68278121089c87e02b, 0x26ea681425c0249a53007b1093955f2cd3182c1548a72948785b4ba4bc21426050578bc01503f16c0009ba9a050971348129ca2c04227210f2e92f085098b2d6aaf135c5281f14a0009a5302cd57c631548132523b17b13d, 0x5352e92f0b10f0970092691d89813987b1082155f12931829c262d522cbc41f2f05ec1389e82a76a104129eb5c21e0004e00269c83c2694c0b3494abe5272fc9ba1e5e00f97b93d982ed6611eb54245a710509c245800272, 0x2cd13510c5d8c2694fba187701e0003b56ec4202047509c0012d9060800003d8a776a0f40025d0200400025b4ba3781e0004e43f09ba9a8ed1dc5b0789760ac1e04e4c2101782d61340f414afb5f4aa55e8290002d939137, 0x784a49e84e026a855f18c59a1e020179134e20b3456815134588b682654cdab970f0001039993beecc5b00016304e21a2d162000a99b5442e5e2ba2d45111638a2747d2c0588004ba4a04d000026a8663c7382103084388, 0x1fca8566aad4df38094a5c0523101e03e5eebc407aa027a878281ae576b956208e04e04140aaf07a1383c3ff2cd15a0544d1bc3b239c722be5ec58810000af8bc89a1623b0002be318b36638b62f226a0995336ae5c6f000, 0x5e26b81f041586138002721f84dd4d4bb08404934a604c22115f0130566325d25e10a1316a9340549b012aef1fc0417829f232040001375341093082b9740484208509804d390fc9769789a26c5aa98134abe3180a812aef, 0x2f2378000b17ba06c6f0de0000a82c15344315d1447147d2c113c4566e8b4bb3971bc00209c4345a2c40040c4431862e9a53ee861dc078000974088110004dd4d0284b89a4094e5160211390fc04c63a72263054130282cb, 0x1889c87e03c09cab96ca785de991508250549b81faf05ec8789e8875e32e842acb35cb0c0888e5600f5dabff2ca59a2b40a89a37a638b62f226a09bdd0b054c0db971d85d98c02900096c790ec000ed55f18c59a1e04d0de, 0x14a1020bb763685e44d39705200209cc75aaaf9dabff2f2269eeb970363b0bb3180520009ba9a0200a12e0124d2212728b0052b54444ba10a130080000200a130937534971348129ca2c27026057c630148a5026b3494884, 0x8e71c8be3b56ec41c7a80057c378bcb761e40009ba9a160b56702be318b36638b68260a6241b42a4365cb8de2f2dd8148004b63d46f00010e269bb0d900096d2e8d910e00209cc74e43f09ba9a160b541282a57c160a9829, 0x88a6d0a58a520ee20b2c4c4411862e9a53ee861dc14b0002c516c452a4b56703ff7ba594b301b718410940580f0c6240a20409185eb9972960022337e3344a0002604d2af8c62cd20cc9dcb814232000a9153890418000f2, 0xffdc404029c0001426026e2225d0c50242155e08f5342c04204c4e43f16aa6957c630272ef04a0a81faf04c204d66a7853e879732cb1eaab950a6e5ecbc4d72c3022ac0148b14bc09d400ef4d738239c720c65788ca2d, 0x4e43f14d1742f8294c6bdd20806c9418e0b0c60cd4d89b3368c7c1b4624811943570666c9400049b370c7800708c701718e00023852bb5718268c68009251311045744f1c11f4b095c8a12141e8368c8be00076add883974, 0x1601313902a07ebc17b13d1ea09d400ef35cb0d6a9652cd248944077c4934f0c088385d052c4c44115d13c6d8e0908940004e43f1dabdd33c06cba1fe772de48a1740009c81382a914d105f075044da8ba0009248b6228b1, 0x7ba0a0001652cd2481e1290204dc6288f5342c0262721f8b541282a07ebc17b13d1ea2c4d72c304e8b6228ba3684a0324077c4934f0c088385d052c4c44115d13c6d8e0908940000204dc628b145b114a929a1740f09488f, 0x780a0440124d298130cba4bc21272abe252b340988518a2c0c62bc09938047ad509cab93c2ef5420941526b4dc0fd782f653e8789eaf15ccb2c1e9ae586045580291623d4a58d929c5949410672e050da17682ecdc5281b, 0x55b04c832ef024594b301b110365cb81436a5d99c08800104d30a604d23f263c738e418c8c95f81f131104618ba694fba18770220001c31e51c8148005aa98134abe3183f012aef1fc03c1f04158603c000104e43f09ba9a, 0x8382fa262208c317d029f97fc0e4002720ca8d18e48a2422f9a6b1e0e82f8004d888b10e4902a2f93666d06531ec720da3133a8ca1ab4591447c1cb790720012d91f23e000da9766702c0002694c0b3537abe3183f015025, 0x1f92ed4d084098b552f1344c09a55f18c054095778a618a04d3600f35c3f84f03e58823dffaf143c141728297ba06e702a15ee2d916c4388a15c582cd4de53157aad2a42ea490ff76aaed500d97188222310507301d26c08, 0x4d89bc12aef55a3f95080f35c2781f2f75e2b109ea1e0a023ca603d5caabc13a81052f75ff9652cc06c4422d16d10e228572a42c01cc738e45f0afb8c4111183c4814411862ea053eeff8080000840489ba610572e842a72, 0x3888f4af14965e2950c828424851d645107a10a00bde72c718140004ba580210004ba5181e800012038083a9050000082721f84dd4d03c0512ec210124d29813088457c4a566813057380c64ba4bc214628a6098b549a02a, 0x55c8824dc5e932884378ce2d5040140280002c85a917050188629490500005000926427c5a0d422e2c80708a136460288b310c520770ed26731e0293504caf01faf043cb9813a805966b961af15ecab977ce58e71c8f7063, 0x35cb0ca6ab02a4ab8310c52ba1e1a885838311a2f22417c002638420f00025c4dd620108004d64440f40009f1680386a09b1da218770512304c8999171642d66382a04cbbcda26e26aaf01faf043cbc5659ae58653558152, 0x24200263cc999801e674d017c0008b88a1362cc594c71740a8144988bb25c1ec0d17d0423ac760b018c620420500004f8b401c3504d8ed10c3b8289181664c85a8b222e4ce6382a04cbbcda0ba4dc4d55e03f5e087978acb, 0x1dc3b46a00e164218450b413e0a89aabc07ebc10f2cb0a689232b3f34e5180013222e4cc4f8b40a2460070d41363b4430ee1662c8151355780fd7821e5e29b9659ae586535580265ccbbe3ac76388310ae35125000269cd4, 0x29214d9f9a59288fa3f9cb2ca32da917400045c5a0fd1402c91005267e4ac3fb0c2c00012e92b2560008b8b41fa27ca5a200a51959f9a52960007e89f16845ca31498e08f8d5c0b6828b02ac9329600113a2b9265240009b, 0x2e88922c9490acd04d09ab25f2c5868961a32510c1f734b011ea2120500012e92f25e000070d41363b4430ee0a24608b9321142d07e89f2662cc5902a04cbbcda0ba4dc4d55e03f5e087978acb35cb0ca6ab02a516a26227, 0xa24605993222e26c998a01142d05a8b210c3f44f8ee1da5200380898f014150265de6d05d26e26aaf01faf043cbc5659ae586535581525ec9e150aae0502f890cd52501886295d0f0d442c0593825ea2340d2968f508160, 0x26aaf01faf043cb2cd72f604c9e1509a23e4909e114b0004c86a09b1dc3b48b80e1642189993504caf01faf043cb99779c13891cc9780016626c5a8b222f31c5d4768e91a4322278cf2b462a2b0f11182c0960004d8070d4, 0x5780fd7821e5e2b2cd72c329aac0a92e604ea01574e50b01660844681a578f0b5118a29639c677188f5138552332c25719a2decc103392297145201c6924e78b296000045c990512664609b09b1dc3b46a00e1642187e89f, 0x1681448c00e1a826c768861dc2d4591170544d55e03f5e087978a6e5966b96194d560099570cc0d459984174000280048b401c350768ee1362285a8b216645c4f85110c4cc991180540a04b12f98f014132ef3682e937135, 0x8431239c728ce8f513cb095c1d91416f821118af1e12326359822d33452c1400022e27c5a05101c2c86a09b1da21877133264460151355780fd7821e5e29b9659ae586535580265df144ba492396595cf18d0004cc9909f, 0x43cbc5659ae586535581520501da391280c40a00008a13618c324750ec0009908a1680386a09b1da218770b316445c999180a227c1502812c4be63c051749b89aabc07ebc10f2f15966b96194d560548132e604ea0157160, 0x22e4cc131900004c82893326c4613c1600002589414b2500004509b07c52c000ed5ee4a0000ed5ec2580009c98f10e2289d0501d80009f1680386a09b1da218770512302cc5913226645c150265de6d05d26e26aaf01faf0, 0x88c988001170b097c001913ae840152124444692f91a0002d06a2cc4be000070b210c4d51100016899d090001dc3b578a100003b5501d7000644c99a10004d876aa1326000b0190322648c88001a89a0c90002663f8c8800, 0x4e0000289364d89b40013301c13827000264bbd3500026645c12a680004a09d2660009749d13a0003f44d2650000244f87a0f40000488614628c0044388a98d320001662c85d2630004a0d089c3bf10e2289d0544692f9e2, 0x230ab93e8001a8af13e0000a24613727b0006453426a09c64136a704e29cca5a744209d93b94c4f29e8000ee55e9e40008643c9dc000d45889d80009f35c9d0000ee1da2285a05113603d398001dc3b44f27100046028a6f, 0x4f4a153402a4f6640ae27d8ee575428004f49a9421902b89c23b95d50a0009911855aa10001284f40a93d91a444640a5a7c4fa9f93ba7f5049d008a834f40005a2c3506000772b05040006a2cb4fe000770ed5e09f800132, 0x10c851470008a2a314680091d23526a8c00068446a897b4a29458001fa4c4bca8a0006843d08d764a24001283429944393a50aa1c3d08d6e4a200000911a23400286826a1c000b3112a19430009baa41490ba17712143000, 0x2c8598cb52c000590b5198a54001172660614a0001402c83c8790002c85a8bb524000988ec1d8000a41012020012d9012020004314841ea440025b4ba3546a80025068628a8d3e4a3947bb35200004f8fd344a3c00148, 0x4da9c20b29b4e2a70a600453aa79510001360654f00001ca014e8001141954e0001a8f014d80016a298530002506854ba9877a7ca28a9552d2494c8000fa1fa28a9800027c0487e0fc000590a00fa1f40028d52aa5a48a97, 0x5440a9112a3548a9553416544000598a554c0004d86454a000500b31640244fce55480008b9320a24cc8c1361363b8768d401c2c8430fd13e4d55e03f5e0879659ae5ec0993c2a133277ddf2a30006454a2684d4138c80a6, 0x7842dc6ab30005208590b00096c8590b0004c47b2b200096c7b0f6000aac43aac718ac4001311bcab000148080aac0008a08aaa80012898e4e932a225469f0222a74fcaa00009b07ea9c0009b0881100012898ea449d265, 0x172002272ba0541a62ac27538af60444b44aae80009b1141ad5e80022e1a43480025131c9d265546ae552c565740008b86a572000d09283e4a3d5bab80004e95b2b70003f46cab60004a15a13d77aad4000fd252ad0002b2, 0x274994760d5202ac559ab5571146272ba580b00001a12506444e26498e9949d2910f2a1846a994d09a8271904da9c139a714e852d082aa77eb016000050c271320b943e895a7c609343955fb0e5800008b85257e000048b9, 0x549b5382684d413939a714e852d3b210298aa94ebbf53d01d6028d5831395d2c65440014309c4c82e50fa255851815fac60012e26eb16584000d09f4346ef56080013e68cd18002506844e26450caa01508d0f298e63a91, 0x4ba558ab0002626e0dc00085932265ccd99e02e68cd20160016315a426e396380029084d098004ba568ad0002626f56300026645c0dac00001449b323574000941a1322a184687952498c4e26498ea449d265528a65512a8, 0x815079192ce000271324c71d835480ab15931845babf584b288dacc00096c8d91b0001449b324594000590b716e0014309c4c82e50fac257f2624ba565920009413a4caac559ab5570aea28ac071ab1c059b82ace6164000, 0x9a000999c2384000941a1322a184687952498c4e26498e4e9329011aa3b14cac851ab316782a4da9a034a6a84e13939a715831390fa5259e0020ec278f6af63d2254a50712900025131c9d265546ae6482ce57b06d67800, 0x98ea449d265202354762864c6a483c88d544b3d4da683820aa0a4774446413e38f54e5793f29d4eeb417307900026c450275a0000999c1382000c8a6a508138c81c24da9c20b29b4e2570a614b4f284026a9b0002284d84d, 0x2cae990b49089643c8e2d26444700008a0a6b480008642c858001904e09b4272ba8ac388878f871ab440008a0b416800089502b3c004c7522a5208c13088a795427e05452d342105caa6d510001141414d8002506844e264, 0x53a57a3b9c454d04968c618cc1bc673142380005a8b219c338000b944ac52304630deb44001170de1bc00191139046032684d4a10271904da9c138a732969d1081d74ec9dd4d94c5ca9e5681c359f1dcafc120b4b4560c27]
private def sub_c_0_1 : List Nat := [0x2749944e2680d29aa4784e320af536a714e652c1aac14211393ba9b43eb95292d00b4f99290001360d41a8003424a04e26498e9949d2910f42354c8798223b06a901544b215891c054888c827c5489a93eaa74fc9dd732d0, 0x2969d1082764ee5313ca520006844687a1389903caa298ea44808d51d90196411c58094815222320ae53e490532a9d5ebdb7ca11d682e62380004504708e0011127c54e9f93ba7f4e8a0d084919207d54c800250645604c7, 0x4a12902a4f6888c827c4d49f5539c14fd1dd3b95d4209fd41274022a0d29000250271324c75224e93291c4a40a9111905469f13527d54e7053f4774ee5797329d5a0470001914d09a94204e32070936a708ee9c53995c, 0x5a6b4c001cc198599abad3000225b72d10004cce81d00009dd3429b5cab20001914e2a880049892e9594c000520a55292790006854c296924470553b34a4000048861542a8000091264700009c4c931d4887923904d29079, 0x2d45a64dad80009e9351904e0a115a9662cb2456b8004d09a8271904daa88a5a10590b4116a647c6b516b0003229e93426a09c64136a71296841642d04e131d48c4e17287d12c609345a8e82d15a629a2b2d40002d4998b2, 0xf23553107a50a9e5482654d0b59352845aeb60271904daa88a5a10590aa9682cf2bf15434b0e5b21b838c5a8f48fd21c6c95a8991f8004ac1c64c8710002283887100045c3706e000ac559ab8574b640027a4d464138284, 0x3b54fadb000888c814b4fc9dd732d05b4ae56d0004f4b00a5a7e925158b2b8d5ad06e03be54640da464894b2b680008a06c0d80009b08cb580027a0546413ea7b2d45a64da4300113916a6443ea605c87651028d3328b, 0x5be0e24db570e069dbbae08f24762a90c83a56105ba5070000999cb5c00004f9a734e0004d88a0e01c00008a0700e0004989341bd6f80026645c0f01e0009e8b31659252456eade0004a0d0a8f3e4a39d9add0006456dadc, 0x3209c02726d4e252d39a744ec531082775092464816549a859d323f0008b53207651035451a620f4a153ca904cca2c43a6589c2e50fa9847e0a90927b23490d1119055052d6d2a44d49f53f2dc574b656f2775849fc3781e, 0x9c641f0b8d4daa88a5ae242106e03a165c8b9d740005cf1711322c95f2b5202e700087d12c7a5ce00171c1c462b90004d69b10226ca4d80eb8c001a13e8b8800133398730001283428fcf928e51eecd708003229e93426a, 0x54469112a32969f974a774febad73ae35da0e0004d8838bb1768009b48c4c7c1b5d8000d0a74296934fb2ea784bac0009f348ba8002223209f93bae65a09aa48c90532b8126be55d20003d0a35ba8b5322685c29a96b9cc, 0x5e60008c13273cbc80027a5a6b4c001914d09a8271904da9c4a5a10536ba139a744ec23847c775dc0005a88f11e0005988e11c0005a2bb5d00014aa969241e40007a1468b5322620ec99533285510a2d480d50f20e16eae8, 0x398b4d7901e514c39798695e8bd4002f4924a557a0003426453d2c009c64136a712968413808d4c84046a8ec89d2485ca1f2cce3423af444a95a0e3e606b06e0444a462bd00049a5e9260e82f4000225b82f4000dc9d92ab, 0x4e0ae97d2b31c4382482fb0001448c32e5f40018635603cbe4000c418b1dd7c0001642d4628c50002c8598c41880013426a3209c1312840f428d6f04e4daa88a5a10590b4116a640ed1383c8b943ea616c3635dca2c53456, 0x62bf4000cd19d26d7e0001642cc668cd0001d958a684d4138c826d54452d082c85a09cd3a2765f11394c2d85f2bed861c257e1b80f0718ad0924dc9939aaf41a9f87e0bec001914d09a8271904da9c4a5a10590b41679d7, 0x5fec0180afb0006453426a09c64136a71296841642d07c6b4512b010006453426a09c64136a71296841642d0934b464c1d05a20014a2aa718c0000191530bf0271904da9c54a2fd6acbf8e8256934bfc0000e6cabf80009b, 0x5a0b3ceba7011b1385ca1f602aa98aafa5743881e0e000ac58003105f4c540027a4d4641382842cc5964931000029862477600000a408640e81c002684d46413804e4daa88a5a734e89d8a62105f11394c2d84c48b57da94, 0x4cc5017e6820008b86165c000c8a7a4d09a8271904da9c4a5a10590b41679d74e0c19858e02cd241920003424a03f11c154c89918002902187e89f16cc88002dd518c78001a132331d55a684d4138c826d4e252d082c8, 0x9325a5b280022e4cc0a34d000684c889c4c931d452684d4139802ab3209b53894b420b21682734e0a104687a40ec596eb1e5bcc8d9235565caa9a09cc8eef8e4805a49b0520d85c464675a2b16000351a2b4500026c2e05c, 0x39a5fda2b7000112e042256dc0008b85b0b6000c8a684d4138c826d4e252d082c85a0b3ceba705f4ae87103c1c001402800140670ce0003229ea272984d09a8273003209b53894b4209c1422de62acb9554555a2a592b363, 0x69adc16eb1e646b799235565caa9a09cc8eeb8e4805a49b0520d85c464675a2b16000684c8a6498ea2955a684d4138c826d4e252d082c85a0b3d39a8411a1e903c4e17287db2c2483467002b2e55416e3bc556dc8c0b42f2, 0x60131d559904e09b53894b4e69d13b14c420a104687a40f1385ca1f530d9402a94554bf568a56932bf8b4ad10009a18ab65528d94001a13229a13504e600271324c755664136a7129684139a705082343d207510dc945316, 0x530c596c3160009a1351904e0a116f31565d1de2a8c552cd8d8b00062ac2d91b00000684c8a684d4138c826d4e252d0808d0f42713220798ea2155b0062cb456eb1e646c91972aa5fab8e0a05a5a2000d09914f49a13504e, 0xd966cb7000026c450636ca00002af9558c90001a13229a13504e3209b53894b4209cd382845f02343d26440eb798029465d1dd8b2dd646d55a09cc92085926bcd83701c2e23233ad158b0003429a04687a40f1385ca1f, 0x4ecbe2272985b0be5861c257e1b80f0718ad0924dc9939aaf41a9f87e0c58001a13229a1351904e013936a712969cd3a276298be04687a13899103cc7510b458b31e89c2e50fa985b0c914a3563a126912a569b0bf9b82d1, 0x4a132887274dc9c780013e3f4cc99900113916a6443ea605c8380f428d310764d0bd5352d8520138c82f84da9c1512732969d108276298bec6aad162ca517fa8b602aa9c70004d09a8271904daa88a5a10590b4139a74, 0x780000450320640005ca1f530d8d21bac00081d3102a3209f53d9995bc9a9112a40ece3e2721f53090d7e0796c6e497c2f3514bc9602e061d1555faa673cea4000ee1daff1cf0004449f153a7e4ee9fd3a28311c23e3bb92, 0xa8c827d4c49ec3d0a35bc46916a640ed1383cba9758355c92f85b4a2d7d3e37f8000a5a7e780f8df18004446413bae64f931d45291088f5151804068f8c0008a034f500022232052d3f2775ccb413e0447c40d019004, 0x5f0be97cbfe5590120b0004f6848154928ad0055d2fa1c3010001170c50040013222e4cc4509f1681448c00e1643504d8ed10c3b87e82a26aaf01faf043cbc5372cb35cb0ca6ab004cb9813a8055c59c9f96691af0894bfe, 0x486888c814b5209a93f2f88ba9dd4a27f5ccd593a2d039ea0e49c9929ad992b38e000225b336600052d4a365064f8a4980026673ce780089ca6121af850a0a93107645b0598645d8ba0014c09c57eb7e1222557b0962e800, 0x4d4138c826d4e252d0829b5d09cd3a09c066bf603c143467d12685a7872e4002684d4138c826d54452d082c85a13620e3e65d8b8a03c940009e8c8270398599cb3fc0000e03d0a345a9913144e17287d4c38e0549ec8d3fc, 0x45a9897aa684d41e851ae1398138c826d54452d08270508b79c6a169281683b3fc51499191ac85a0a6d39cbc516b055541b80ec00dd231386dc63b8bd148fd8520001662f45e800112dc5b88005dd2e585cbc000644d0a68, 0x42c29171b6e8b8899164af95a900520004d09a8271904daa88a5a105ea28d382625081e96f22d5c2731c6a160ecff1452dd590b414dae84e72502d0a40d323db8c0983ab051a1e6908fc4dc0a40004a0d09f206b23db8800, 0x168f39e70003229a13504e3209b53894b420a6d7409c7b40cd7ebf2822275f9000322b753426a09c64136a734e21a56049191e0d4d1b737b643d7a8005ea9a1351904e09894207a146b782726d54452d0822d4c8b84e638d, 0x7e400076b8570a000d0a6811a1e84e26440f31de728b62abb9e70004f49a8c82705089e5483155bac2cb3165922c54001a13229a13504e3209b53894b420a6d742c811a1e84e26440f31df928a53ceca088334c6f39e7000, 0x4fa9ed6f2f889cbe9d640152b15a5e800580ae5e72e995e000941a13e4a39edbce0001e9310a371cb758f22d4c8c8c1c0764d0291352841aa6417aa705a2b79e74bc556fc964c6116eafdfb30e1480013d1507ec000c8b85, 0x2349eca582a4449f93ba7f4e8a0ca69905ccb413ea6a5f02343d2075bd2f56eb23616eb14a45c6aa899a0ae091f2f926a42644d92561ef064d94e33ef3de000999c638c00044b646c80004321597c000d0a070f423415190, 0x572bea5e8003429910387a11aa413d82a3209f56f11a2968893f2774fe9d14194d4f89e5c930b0680c8024d96c9361f7a4d3ecba9e13ef0006853d02a3209f54388d0f49922745617287d12bfe6c71824d16a7de000941a1, 0x4c931d48cc211a1e958c067f894970c5692429834cc35550496a2d40009e9351904e0a1185b062cc59559c919860008c13272f3080027b4252f55d2fa924386608000548893e2a74fc9dd0827b4fe9d14194d5046413e966, 0x1c23ddcb252000684c8a7a13899263a919841e846a905629a13528409c64136a704e252d081d7590b4167ad44c6a49fe2525c302a14c4e14c1a4b28b943eb25b1ab369e39072c9a1c8000d09914d09a8271904da9c4a5a10, 0x4491e9b3a1f2d31845c000112d9db38001662e05c0003209aa48c90532b8175406988001debe151501800191054888c811a2969f93bae65a0a756da7b424c2d830df1c2ace47ad40012f6492ba4a49480002a3209a93da12, 0x13899263a919841e846a901c80a93d91a7802e15cac072c59648c925ba2e0001a14f499263a919841e846a792349eca582a4449f93ba7f4e8a0ca69904d4a91482b14a4b51533925bb311ff3965c123e04c4c97c9345c3a7, 0x510f8c5c4af580ae62749217287d4c165486bc9b1a8a724dc85c0003426453d09c4c931d5582a3209a9112a423452d0388d0f49e548288982b7574bfe616a99c937270aa2931ac917102630c655c0540e7b9d170000d0a7a, 0x2b045c2cd8824111c91ee9b43915c9505ba63d4cc90784ba85c0004f49ee2745517287d4c1656c690ca80004f40a8c827d4f730585add2cc596488e40002280a8150006853d09c4c931d5591a2969ec1520711a1e93ca90, 0x73ca2da68a40001e851a2d4c89883b03871cc8d8f2dd1480a88d2222969fa57ae94ee7bd3fbef5d6a2d738b87c6b8d662ed8220e0001a1322468a582a4449f93ba7f4e8a0cc82e61389910388d0f49e5484c7510aac5c34d, 0x1469893426a5b0138c826d544390a8290848b441aa52592b3085b67000645662cc0003b5c32cc0003b876bfd59200246c8e57a94800079620d8ca800045a9901c0ec69a9883b2ee5f0291f92ab1c8000d088d13899103cc7, 0x4c51385ca1f530d9c1511a75290d11190296a421226a4fcbe22ea775290053fae66ad1580a9cf70c079ff38e84abc8c01ce780d9c000b4686f000009b0d8e38000a0266609c300089c8b53221f5302e43b0381d8a21a687a, 0x5d4f09688001fa4c4ba97500028d3107a6cec783b22d4c80e07628869a9a0723fd5a2c565c8a47e4aac7200032268494207332b753426a09c64136a734e21a648c8f06a68db9b2221eff40007645a9901c0ec510d343d0a3, 0x62a0004f9a634c00034ac0924d494aa880007314ab521c80004e44388a2745c00069b10df90ec1480013107645a9905187a0703b14436763c3901511a296b44f7bef1702901c0005728893f2774fe9d2579755bb2414cabd, 0x13e4c47e93223067c4d17972ee5c001333690480009f334fbc0027a2a4d9c000794c41d916a681709a98820733287c271905e6a617e2d84da354762a24e63914414b4e8c393b2bf0dd0464dc993f0699bb91e83cb3927c37, 0x5780fd7821e5966b9788264f0a862543707b12cd21f678f0dc0013222e4cc4f8b40a2460070d41da2187708a1362cc590590544d55e03f5e087978a6e5966b96194d560099732ef89f128ba03d92512ce7165196d4a1b800, 0x1660244f80e1643507688a1365204311826c1447ea2d72e1666b4d70544d55e03f5ed39533cdb86e63e6e40b83e1ad07a2e6530641e12927ac7c6c8f2208e325c80022e4c8289332304d84d8ee1da350070b210c27c15135, 0x7b44302310463e1180019f3d6ed66480022e4c8289332304d8070b210c3504d8ed0544d55e03f5ec0993c2a149a7c9464902e9318000b516502e0fa2e46b3125205e1a0c4a628009713758931200128a50a599880005a0a0, 0x38590d41363b8768862904c5cb82a26aaf01faf07c211926a1576a101bb0f6519240ba0460002d0500b301245c991332303b8070b21a83b4a408613e3f44d9360a20a89aabc07ebd9780264f0a7d50ce54cf02d07cc9, 0x681901faf043cb2cd72c304cb9978af64f0a866b22d0b2785cbcb90353142344f2e9328f91f69212e40009b1dc3b46a00e1642184f8a02664d55e03f5e0879659ae78ef84bf4ca0003f44f8a0267319f08463445f946046, 0x26aaf01a03f5e087978a6e5966b96194d560099730275ec9e150aae5de936631f2126a32484210d4598f0b527c4ef8e597e03512c29a2432cd0c350002641448c1362663b87689f168038590861a845c4d88a0541889aabc, 0x4dc0a89aabc07ebc10f2f15966b96194d560548132ef3680a1cb8ba972bd95706a81707d174c48690652c93d9481786816d612d702c0928561a80013226c27c289181da3b8070b210c3504d80922e2809988a1680a832407, 0x5966b96194d5605485d0265de6d0144b980e0d1730275ecaba05c1f45d0b26243446c9661aca43c21786816d7c4c24de8587390ae21093492fa82f0004ba51c498001664c89989f1680386a09b1da218770512302c88b8b5, 0x2300386a0ed10c3b84d8b5164280998b40544d55e03f5e087978a6e5966b96194d560099572ef2cc1b0663523965f9a1947000228998b313e2d0070d41da218770511362d45913122e4c88c02a0c89b89aabc07ebc10f2f1, 0x10c0a83226e26aaf01faf043cbc5659ae58653558152174099779b40512e60385e42a934353970c40d1730274f0a842c4463c2f89df01a8a112c29a2432c51e481a276af19079fa8b88f92146a95c89cde80022e4c84f851, 0x49a1881a0265de6d05d21e5966b961ae604ebc53c2a19ca689daa0f8d51b22e2279631c1140a588cda4f081a77d12ccb1fa78d3140023e4851aa572278d40009b1322662cc5a00e164350768ee0a24604d9171143f44f948, 0xa24604d82a0c89b89aabc07ebc10f2f15966b96194d5605485d0265de6d0144b980ee5c3505e49a6f662a8c9205d02f0001400242891826c2d09913322e2c86a0ee1da26c7e89f2902185980e114192039355780fd78215, 0x2623b87694826aaf01faf004c9e0cf89a8a2e590a8f629c6f400117266228770ed168038590861a826c4f9311fa4d55e03f5e0879659ae586099730275e2784cd3e277c5e43500022e4c8998b313e2d0070b21a83b4430ee, 0x5e087973027500191372f15966b96194d5605485d2ef3680a25cc0755c59c1a05e0d51183127854302210b5e034248663e289288110c9c9367750c1a537b315db45141e6f40011726414499936230038590d413627c7e886, 0x7ebc10f2f15966b96194d5605485d4b90bc1aa2305880e1897b2785426f4ba24d8931451022141e67e4e49b4307dcd2bb637a0009b1321662d0289181a83b87691726626c070891142d4590fd13e5204302a26a0995e03f, 0x4307dcd2bb699c0004f8b40a2460070d41363b4430ee1662c8151355780fd7821e5e29b9659ae58653558165196c226600026c2cc5a0ed1dc1448c00e1643504d93226645c431481fa27c150265de6d01406426aaf01a26e, 0xa2460598b222e2284d8fd13e0a82c0281749b89aabc07ebc10f2f15966b96194d5605492686b92533228cce33f340001172641449991826c038590d41363b4431481fa27c9aabc07ebd81327854312628a2044283e4e49b, 0x1c2c8430d41363b49aabc07ebd8132785427ca62cc50002d0070d41363b4430ee0a2460598b222e27c7e82a0b00a05d26e26aaf01faf043cbc5659ae5865355815233e268c6c6a8d889d144b11340005a00e1a83b4430ee, 0x1683b4770512304c89989b01c2186a1171142cc590890541889aabc068190140265de6d05d26e07ebc10f2f15966b96194d560549734b980e1783544637b3420442103426a62c9299c59465b5e0bc0008b9320a24cc8c136, 0x500a8132ef3682e9371355780fd7821e5e2b2cd72c329aac0a905899c5d2491cb2ca32da90580004c82891826c350770ed22e4cc070b210c26c451311fa4d4132bc07ebc10f2e604ebd93c2a12f2e5d169df7c46f40009f, 0x16426c448a02662285a02a26aaf01a06407ebc10f2f14dcb2cd72c329a099730275de5d0660596a4d78e597e3c2f89df01a89614d1219668614c0042b8508b4354b900027c5a00e1a826c768861dc1448c13222e4cc598b2, 0x26aaf01a064050099779b41749b81faf043cbc5659ae586535581525cc09d402f64f0a85570589721b0b38538a11440d17e7c477cf0c1f8388d65c8001362288c05145a1659497e0004c88b89f0a2460770ed01c2186a0b5, 0x1c4d55e03f5e0854310340c8099779b4174879659ae586b9813af15ec9e150ce5519140d11f28d4069da94e41e3da363e144e786384d614ada45280026c27c5a0ed1dc1448c0b32644cc070b210c3508b89b11417815062, 0x1ec89e58a28850785debe103512ccb1fa78c10000132230350770ed22e4cc590861140384d82a26a0995e03f5e087973027500ab8361670a614c000a00121448c1361684c8999171643504d8fd13e228770ed290218988b3, 0x4470ac0d00026c2d0768ee0a24605993226626c070b21a845c7e89f2902189888a0541889aabc068190140265de6d05d26e07ebc10f2f15966b96194d560549732f64f0a865ca1514a14e481a23e51a9da84041edda3645c, 0x49a7d8d23c70800009b09f1683b4770512302cc9913301c2c8430d422e26c4502a0c44d55e0340c8099779b41749b81faf043cbc5659ae586535581525ccbd93c2a108113e2540786e0f66b22d0b2068f0974995242401f2, 0x10c3b8598b211426c8c0510b28b45d26e0544d55e03f5e087978acb35cb0ca6ab02a409973027500ab82c42b2e913c3596765214c001172641449991826c26c770ed1a80385908613e4d55e03f5e0879659ae5e20993c2a1, 0x76a4306cb8c2081b06644944014a4dc99904d0cb5a19304e44360001684c828936230350770ed22e4cc590861362280702a26a0995e03f5e0879730275009e14fa6e4ced29ae0e81cf28c3600026445c9989f1680386a0ed, 0x2cf31266b29732738c006c124d70b696c94a1b00000926c27c288b32644606a0ee1da26c4500e1fa2d459117168218998a00544d4132bc07ebc10f2e604ea0157167050bbcda0ba4dcbc5659ae586535581524f0a7e72a67, 0x4d85991726627c5a0b21a83b47709b114038a40860121449911816a0a9371355780fd7821e5e2b2cd72c329aac0a90265de6d0141bd08014e0386b0b1322658ba5cc09d402f64f0a85573697c477e05c1f85683d170bf, 0x1c3504d8ed10c3b82891816645c5a0a01642e93702a26aaf01faf043cbc5659ae58653558152610880293432581fd8705200045c990512664d88c00e10c3504d8b51643b8769355780fd780264f0a7c490cc7fee20860a5, 0x26c2d0288b32644606a0ee1da45c998b21362280714810c3f44f82a26a0995e03f5e087973027500ab8b386b5de6d05d26e5e2b2cd72c329aac0a92f64f0a8452b5239c6002945789289d204b0962871001ab76e2940009f, 0xa702a038a51bc1b1f14463c214c0009f168038590d41da3b8289182644cc4d91726252043028054099779b44dc4d55e03f5e087978acb35cb0ca6ab02a41901a0620bc6f40d0400b014e0386c1bca8e05c2b41e2940d000, 0x1363b4430ee0544d55e03f5e087978a6e5966b96194d5600995716d2d9294310009b28f42f0001143b8768b401c2c86a09b22e4c89988629027c7e93105067d0782a04cbbcda1355780fd7821e5966b961ae604ebc420058, 0x5e2784140265de6d13714d560549734e54ce1620541f334f3c8237210e379ff39639c6000ebbd12414a302254492085280022e4c8598b22660a8132ef45c8ce624a30c433ce8b530c80008b93326427c5a051230038590d4, 0x22e4cc070b21362284f8fd10c5210793504caf01faf043cb9813acb5e2bd93c2a15de934fb1a47cb324e721491e330000a01660242891822e4c8998ee1da2d0070b210c26c4f8d42622285a82a26aaf01faf043cb2cd72c3, 0x136068298630bc09a6b4d704c000a40fd22e4c8998b313e2d0070b21a826c768861dc1448c26e0544d55e03f5e087978acb35cb0ca6ab02a42e8132ef3680a0298640bc67d07cd83c2294660260004c82891826c350770ed, 0x8240a01303f03498d7327d6ca11029c0b8a313a2b2b92cca5512b528c0738c00520a6001111904f8a9d3f2775ccb413fa74420580c9a6a49a7d9753e5784739f7c8f72ea39da85300135916cd772f02c203659b20fc0008a, 0x4c0fc0d2635cc01203bd449a1b228c5688c5d12f86c0000a93da224f8a9d3f2774209fd3a28329aa08a91904d50481402607e069732d03c214c023e27a814c0002a4449f153a7e4ee9fd3a2834207853d94d504548c826a, 0x5046413ec518ac5994a86c14a00044b5e0d8000073690a60001402a3209aa0927b4449f153a7e4ee8413fa745065354115204c0fc29cd80d8d966c82600014c1527b4449f153a7e4ee8413fa74506535411523209aa09028, 0x97c39e053f89203a04d0f61340006a3d61ec0007e9312fa3a00002a4449f153a7e4ee8413da7f4e8a0ca69905ccb414ea7d2ce1b04929519839c000ed1dcffc6600016a248490000548893e2a74fc9dd0827b4fe9d14194d, 0x134a4452a350f72f82c41f88c77c3d800054641110e77f12403d8e80f60006a0510f61ec002694c0b355f18c5529705387b7ac1ec0009f1fa67c528004c69ec152224f8a9d3f2774209fd3a28329aa08a92a43211dd530a5, 0xa91127c54e9f93ba7f4e8a0d081e1320b99684070d4f89cbbd477d14225c532e88916919628e29c000260340a0151904d504931a7b4449f153a7e4ee8413fa74506535411525ccb404b1603270220e3657a901c29be2, 0x500a8c826a82498d3da224f8a9d3f2774209fd3a28329aa08a90962c064d3e87b14ed942245089714d5c96652a5d1122d26a4b81a0bc00a469e2bc6144e90052c9696039d0013576e1ec0009f1fa6ac9a80010c5210e0e7, 0x4449f153a7e4ee8413fa74506535411525cc0983dcd645a270f0cd772edc053bd42fb02a2685844611a250260000a9111904f8a9d3f2775ccb414ea7d2e913c2316771c51cbe8000a2461949470011422997414e0001301a, 0x9672d46999f0008b91acc494816c310d0612608000b216a340680000548893e2a74fc9dd0827b4fe9d14194d5051de6115c2fa000152224f8a9d3f2774209ed3fa74506535410c42b8d443d8000340a0151904d504931a7b, 0x16633c6780045ae5c152224f8a9d3f2774fe9d141a109ac7844e04608112a2583d3440004e22d0548893e2a74fc9dd0827b4fe9d14194d5046413e9828648d91e4b396a67c2f971614608001170be17c000b516467ccf800, 0x864b8d1b1e17c48ea594b40be348b830a344000598b21a434800294054888c827c54e9f93bae65a08b8324c40a616c310bf6126080000917e2fc002949ac8b44e4d76e05f4c11a283e8ba6205b0c4c24678d094a5f4000b2, 0x4fc9dd0827f4e8a0ca6a822a498cc826a8240994a07b8ee0a0beae65a06892fc153c2f883243246c8ea594b41a4690d59a2000039b59ab0004ccea9a4000a50152224f8a9d3f2774209ed3fa74506535411905ccb40c141f, 0x4fc9dd0827b4fe9d14194d5046413505c0b706e4f2491812dcb81a46a8754000b21803000011f2410d08f8004b6488910008590f21f11f47418091a4936906c2e1bd0004d828b253680004d8600c00000d27b0548893e2a7, 0x53a5816da7d54884a054157e6784353ef20881c323fe6e421da89bd46c4888f9d536817c3049e85c2f03e16e2d92983e000698d4dae186124dfdde87c0f80005013330c618000b21782f00005c3ab0b8ea8000548893e2a7, 0xbd360f0bef7b441103b7210e47da892237b2791b23a8787540005f180c15851bd1d66f40025b4ba3ac75800971375899bd00016c5e3042440014a07b8ee2954897d0548893e2a74fc9dd0827b4fe9d14194d504641732d0, 0x80e1a829aa3810b8d5ea1446c488823a437b220ba4cc8a81f00005b17855d849bd0006f64f05b17848984b121cc4880025b4ba3987300087b0f12421400060852a915280a91127c54e9f93ba7f4e8a0d081902c0b6d52212, 0x2b6c282f8000548893e2a74fc9dd0827b4fe9d14194d45c8d45fcc40c4688ea800112d84d10000500693d82a4449f153a7e4ee8413fa74506535411524c66413541204ca503dc7714aa44beae65a0a91091a20f897cc11d5, 0x8ee1f1732d02fad9429be23c275452aa442417c601040be002192a388c4892f8c00000a9111904f8a9d3f2775ccb413da104fe9d14194d50454931a6a8240a00d0262faa503e3650a61ee3ba917e6e312f9bd3052782f8c0, 0x54e9f93ba104fe9d14194d504549732d04fa0994a07b2fb1dc3e3657c414cf085f46c8f0604b396a30cb885f000225b10c3000024618c00009ec152224f8a9d3f2774209fd3a28329aa08a9263050068c826a8240994a07b, 0x4f8a9d3f2775ccb401785c02cfa0178000548893e2a73205816da124fa9ed3f2775ccb414e80c4fea920c3ef24456c82122000351bd95b000351e792200096d2e80c01800044b5b0f80000d028054641354124c69ed1127c, 0x4209fd3a28329aa08a905f0642581413a4c6068c81603267ae3b88e0f89aa093513820126ccd73c2b996827d548848981702e32d9631e82fa3acd5bdc0c041182b754befbe0c130000218a421d2fa0005013026000111190, 0x132264000b214020c418001642d4698d30000a80d028320580c9a224f8a9c4b05f3d69ed3f2774209fd3a28329aa08a903227498e3b88e0f89aa09351558a28e08040884892f9306a8c280b9300009ec152224f8a9d3f277, 0x42a0005012e25c0009682a4446413e2a74fc9dd732d053a9fd3a2834fa9ee514a13105b9f3ca5288854000fd25a4b40025d25a4b4000b468c6f4002224f8a9d3f2774fe9d1419904d4798de3e73040000488615e2bc00009, 0x5eab14504424497d732d0548848980d31a420c4c8af96cb19f53dc0c0410c11bd42aca90e0eb104dd50ebef106000289186568740000913e208410006a6c240b21c0000a91127c54e9f93ba104f69fd3a28329aa090a92e, 0xa91127c54e9f93ba7f42aca90e0eb104dd50ebef1040004f8fd35a348004b296696857800054641354120be9ed1127c54e9f93ba104fe9d14194d504549318960504e80d1603267ae3b88e6a20c83e1e13820126ccd7, 0x6a20c83e1e13820126ccd705eab14504424497c53ae65a020c57ac63d0209f5060104000152224f8a9d3f2774fe9d141a103c2640b019312c7ad732d0548848f417d1a4f7082082672fbe05a4d48a7d94648f7cab0266082, 0x16a260300004449f153a7e4ee9fd3a283320b99680967d47a0f4cb4060001111904f8a9d3f2775ccb40180170c0fa80b800054641354120be9ed1127c54e9f93ba104fe9d14194d504549318960504e80d1603267ae3b88e, 0x1066084c016947294b732a4385c0684c493c0580002a4446413e2a74fc9dd732d053a9f65bc9f2e405a6206202c001cd32a02c058001b83c6f9c4c0004446413e2a74fc9dd732d053a9fd3a2834fa7a65b9720c0d5041800, 0x8ee239a887c382ab1451e10081126ccd724497c1788202e059631c096f2d0b930a65420c6999f7de62d9c92d25d2740b0000a2461960830000a91127c54e2589d27e4ee9fd3a28311cd450827b29aa08c82e65a0a753e830, 0x4d523647ae02caa59a902f0000a91127c54e9f93ba7f4e8a0d081e17de05c0d00005488952212764dc8820170000a0151904d504931a7b4449f153a7e4ee8413fa74506535411525ccb414e8962c064d3e81a0be4e8191eb, 0x3224a015222320468a5a7e4eeb996829d4fefbd3a2b15b69f55227b8871140b265274a140d3be5209e4af2de6a51dd602a65b2c1817c192185582fba5104000a42090be000152224f8a9d3f2774209ed3fa7450653541190, 0x572ec95247754c111c787943e3554c2fc1a4b658a48f0df16d202418d92b1131300000a8c826a5c0260690000548893e2a74fc9dd0827b4fe9d14194d5045954b3521300013d82a0709883b22d8871152fb6788c20841000, 0x89d1458a82a4244691114b5489f93ba7f26081e21c454be4122338f7de4c0000380ec99443a6650b13a28b1510466498130000a16288380ec99443a6689cc5415222320468a5a7e4eeb996829d4fa8b53fa744c4ef8af456]
private def sub_c_0_2 : List Nat := [0x4cca145203810466591b8f520b796eaeb1aaba57386c1040009822d4c41d843a6650a2901c0b840e665c7a901aa608d68004d09a8c8270508b84beade398d48c10003421f88e0aa7665f40022d4c41d843a6650a29132838, 0x2a0be1772074d40e03b0a4562a298a8a4000139a8b8c7f829a2b0a40009883b22d35a0a90911a44452d5227e4ee9fc412078871152f90488ce3df78820006b48d27b2960a91127e4ee9fd3a28329a6413e93045a9883b087, 0x260bfd8b324148001342985b0bf13504e3209b55114b420bcd452f9602f69551300009a2270b843ea616c2fc4d46413804e33281d420824c41d96f1505dc2906aaf3514bc9ed1cc14d158520001051385c21f530bf1342d8, 0x9a14c2d85f89a8c827009c9b55114b4e69d13b14c45abe5ab1d09348952b4d85fcdc0d68005dcbe1cf3f25564c00026889c2e10fa985b0bf1351904e013936aa22969cd3a276298665038824c41d9168a4520be17d8d5, 0x5f8b095f9c00006456ea684d4641382845bc13936a712969cd3a276420c2daab413992410b24d83701cce85c7a0d14fe1156e8674000b833281d340824c41d916c4e43ea617e2d8148d34761302a0a40d6aac5280158b0a4, 0x40e664c8270148c8d8f2de304d34761307fb2f179a8a33a290000b83329893428440e9a8c8270148c796f2dd646138410380ec8b4c10d57fb2f179a8a33af697c13014c70230c667ec740f49820004609939f3d20010fa98, 0xa7045a69fc0004693d94b0548893f2774fe9d14194d320b996827d4d4be04e2dd5bc5f585a94802d563bb415c123d26b64064d95f13be02b070cf2340ba608e0000168d10c10001141742e8001049883b22d4d02e135284, 0x4e8a0ca69904faa92644cb33281c4e0d25bc82591caf5bad65a91c005ed065f24d7441b1533e38131310aa248f53342f99b7a066c000fd33666c000b467a8540022254924a2aa956b2a99c93da764a2904800138c2db2365, 0x4eeb996827b4fe9d14194d40e9f56f3a9646271689c05d6bcd451fc5ba9a9523da336aadf1aa670a54a04ae029ecb5ceabf0411863d21f04000045020040000a7a438c2a60a78004ba53ca78002349eca582a4449f93ba7f, 0x4693d94b0548893f2774fe9d14194d3209f43b262332e3d0389c5bcea591ad15d6081c930b6c80c8100003221d93119971eea50389c054468a5ad1380081a6b9e70aaac100003229e83b262332e3c15222320468a5a7e, 0x5f11754a2bd802d5a2b1cf70c079ff2f2300739e019b0002922721f53090d7e1992349eca582a4449f93ba7f4e8a0ca69905ccb40410384c48b4a7a905f11754a4930a7365b34d844a66c000a41040e13107604066c6a94f, 0x8ee315a895d438000598a81500011127c54e9f93ba7f4e8a0c49091922824000b3122244001fc1a47f0004bd9247f00044e1480a91119023452d3f2775cc9fd350820709891699943ea617e243336d340a8ec040a4212425, 0x54e9f93ba104f69fd3a28329aa08c827d2da5b2532780008ba6206290c6e4683534dc000999b9372000152224f8a9c4b1902c064d132913d6f7533800439145130000548893e2a74fc9dd0827b4fe9d14194d5046413e87b, 0x2a4258b01935227ac0d4d80bca8e0cc4637097dcc3262aca7c00118264e654000005482417a223209f153a7e4eeb996829d12c5816d9934faa90b38df9222a133aac574a44f58cc4dd22246278372341a9a790000a91127c, 0x31c880ed91d560474000ed716ac0000ed710ab80027b0548893e2a74fc9dd0827f4e8a0ca6a822a45f8c826a824a000b27d53ebea2895d3831dd4f800050a2956016054641354124f68893e2a74fc9dd0827f4e8a0ca6a82, 0x23646c004b89bac45338001404a8950000548893e2a74fc9dd3f9905cc6013da104e8a0ca6a822a498d3541205eaf526816050258b02db326a910907d4129e54029f44c99dcb29114a7ac860a810e069f0aae3be1ee2344c, 0x50454931a6a8240bd3eb522cea64b02db1be0a04b193548849132913d6f848db8c208c0d2fc2b84677c8d800054a640b0284c68893e2a74fc9dd0827b4fe9d14194d504640b027d10eab8aec4d814884ee25f31d1e158267, 0x4209fd3a28329aa08a92633209aa0902f02c0a1732d053a5816d9934fa9355e98023ad48b38df254a648daac60cae8482ae4dd2213c1b9178d4c4800001224048000054888c827c54e9f93bae65a0a753da104fe9d14194d, 0x452221aa2e044000450220440008b9330420840002a3209aa092634f68893e2a74fc9dd0827f4e8a0ca6a822a40bc4848e236d04480004446413e2a74fc9dd732d053a9f64848e2cea55a911b0009ec152224f8a9d3f277, 0x4be161930222ae55a444c4044000151904d50493da224f8a9d3f2774209fd3a28329aa08a90901d0a3d5a28045a98da907d050b984b160326899cb29114a7ac4381a9b017951c464be160111572ad2226211d000e6194021, 0x506535411521203a131ab46a41f5478164fa474114515f4704aec770440001411d514ab0151904d50493da224f8a9d3f2774209fd3a28329aa08a90901d0a3d5a28045a98da907d02cb984b160326a44f581a9b017951c46, 0x4d50493da224f8a9d3f2774209fd3a28329aa08a90901d0a3d5a28045a98da907d02cb99680962c064d3eabd06d01df29e13bf3622305e9b297e28a263891dcae8c560e0d80002a3209aa0927b4449f153a7e4ee8413fa74, 0x6a41f547a8002c0a13eaa423b13a289c18ef154ae8c5150be983b8d71c97cc042844b1fa403ad2d44740008640a6000028a558a00152223209f153a7e4eeb984b160326a44f581a811070dda357312213c11d00008815190, 0x1d0a3d5a28045a98da907d050b99680962c064c8ea2672ca44529eb10e06a6c4088381791a853547222232784be160c70bc178001a9b090426380002a3209aa0927b4449f153a7e4ee8413fa74506535411521203a131ab4, 0x3ad2cc1b000054641354124c69ed1127c54e9f93ba104fe9d14194d504549732d0120a3d5a0e86a4a003ea2d0440d85e41b80e0181bbe53c30220e231044000151904d50493da224f8a9d3f2774209fd3a28329aa08a9090, 0x320580c9a224f8a9c4b1eb2740593f2774209ed3fa745065354127d1202f21922c8b2891692258c32707416a23a0002891865e3a0002584af2b257227178002364ab44e2400009b0ee1dc002223209f153a7e4eeb99351a4, 0x7d04752d0af31415a362270ab2c4d616f11c000289186606b00002a4449f153a7e4ee9fd2ba2b0ac6b10285600027cd61ac0002282b0560011ae542270aa4d502a570002d1a3a0500045c2a8550002809998a3140001402a, 0x4e8a0ca6a8215e9291c451924474b2a966a46b0001333904740009b0ea1d400028054640b01934449f1538963d64e80b26a82498d3da7e4ee8413fa74506535411525ccb413e88e3dcc1da887c138705634b60ee02cdc1e3, 0x4f69f93ba104fe9d14194d504549732d053a9f44747711ec1da889c4beb1a5b00b0ee5c91c9b83c701df424983c1d4b71ac3902f25589044e6fa5508e0004ccdf1be0001448c3323900012482a4449f153a7e4ee8413da7f, 0x6a2b181b08e968238000284f60a91127c54e9f93ba104fe9d14194d504549319904d50484b13a2c064cf5b926a2b181b4b65ccb414ea7d11c784b907c37e67c6188e0000a0151902c064d1127c54e258f593a02c9aa09263, 0x178fa0d60000540da5a2223209f153a7e4eeb996829d4fb2d8b92104f69fd3a28329a23ccf8c311e0026b4d837f0226ca4880e23c00028054641354124c69ed1127c54e9f93ba104fe9d14194d5045484b1603264e8f5b92, 0x33e6f8c50c33591de0541838891c2b4498b895112c630ac000152224f8a9d3f2774fe9d141a104c69eca6a822a40a163036968641732d053a9f65b17233e30cf0cb337c02cdc08e4d50484b1603268e60386a3590c8481fb, 0x1a20001525f4449f153a7e4ee8413da7f4e8a0ca6a823209f60c22c8d71b82a96f1a2c34688001642d4688d10000a92f89c050b181b4b44446413e2a74fc9dd732d053a9f65b1720ee98d3da104fe9d14194d504549354b3, 0x5065354115202cc1c4e02858c0da5b4b4514238c82e64d4158df87c1a27063b94647312e03a481a20013d82a4449f153a7e4ee8413fa74506535411524c61f12d01660e270141904d5048480d147301c3524949102e4846a, 0x4f68413fa745065354115260e27068a9145c5bccf8c33c205df7c3283e8e92540702e000152224f8a9d3f2774209ed3fa74506534c82e65488492d1bf8641f1f79e1764dc88216f00098d3d82a4449f153a7e4ee8413fa74, 0x29aa08a919f0acc282b00058c02cdc28a5580a9111904f8a9d3f2775cca45170d145a06a6c05e80ea8e1ea1437f020b78002304c9cd8d10000a16302a06d2d1111904f8a9d3f2775ccb414ea7d96c5c805a8a5582380b263, 0x6e4ea0821c80009691127c54e2593f1902c064e0386a4929221940b9206b0df1fb97c7c947bb937e000a40864346f80009f1fa6a0d6000050b1815036968888c827c54e9f93bae65a0a753ecb62e41dd31a7b4209fd3a283, 0x16a295608e02c9aa092a442405cab16f0ac968c59c8614c08418602088b40d06a7deed1070170000a91127c54e9f93ba7f4e8a0d081e1320b996829d4fa5c81426a8249eca6a822a4a910909c4be6fd1cc18244fbd0705f, 0x4c69ed0827f4e8a0ca6a822a4a90e409c4be6fd1cc77244a98df8000548895230a1063080d47754c720000b51843080002a4449f153a7e4ee9fd3a2834209eca6a822a498c142c611e7841b4b4320b996829d4fb2d8b9077, 0x5ccb414e8964faab1452c60160d8dc4b496c1dcb908f3c205cdf99f0acc2948a2e2de2712f81a2870edf416e02e0012e9432860001425a37ea451701a8646fc0025a054888c827c54e9f93bae65a0a753e9720ee0a135412, 0x4bf02924a473e1082440ab51c250000ed1dd00c558001662ac4a000166250478004446413e2a74fc9dd732d053a9f4b907746c8e8cfbe26142702b00011c0a0151904d504931a7b4449f153a7e4ee8413fa7450653541152, 0x2c0b6c3b8568648b40d06a7de81c4391f2468e44a16e63297e052497fd081cb16f0ac000989c72de0007e9313125b80043245a888c827c54e9f93bae65a0a753e9720ee9fd3a2835480da5999f93e6298534c19e23c4a375, 0x4f65354115212c15a5aa361285ba5bc32940691f7c9e6ea9e06809312ed7c2b00016625c4b8002622504a0004b63ec4a0004240a9112a402e6413541211c0a148a7c54e9f93ba7f4e8a0d081e17b441052a634f653541152, 0x2dc8b44e0fb0ee128c4b5361208425000102340561893120006a3d8312000048861582b0000b214020440800136128250000a24d9908fb0008481522254805cc826a824238142914f8a9d3f2774fe9d141a103c2f6882263, 0x351c018a0000a9111904f8a9d3f2775ccb4117064988f883109c31c34067ca50ac0010902a444a900b9904d5048470285229f153a7e4ee9fd3a283420785ed1044c69eca6a822a4b996805645c1926200b7c41891b094, 0x2dd0c80d3ef40e47dbf9c80000da5a1c70009ec152224f8a9d3f2774209fd3a28329aa08a92633209aa0902811c05cf0856424a9148bda2085816da7d5ccb414e80c96a8d84a16e96e6925043293c341f7a7831c6292f9bf, 0x7de81e1711f390f144983b0c08518c9b46992792f8750921d21b41e94c4b4f824711eec24428c15684c248001362283a07400026c248490009e0c30816a6850002120548895210414aa453e2a74fc9dd3f9902c0b6d1b094, 0x4449f153a7e4ee8413da7f4e8a0ca6a823209f51b0af1812d461971094000140a552205c4702a3209aa092634f68893e2a74fc9dd0827f4e8a0ca6a822a4258b02db548848f0bda2081282b1bf38e8d84a16e8648b40d06a, 0x13584702a3209aa092634f68893e2a74fc9dd0827f4e8a0ca6a822a50c951c464be08e4f27831c34067ca60e8000152224f8a9d3f2774209ed3fa74506535411904fa9a8d202396e34cb8b0a0460008b93304608c0002a, 0x4ee8413da7f4e8a0ca6a823209f659cb533e5c46184a00005c1402a3209aa092634f68893e2a74fc9dd0827f4e8a0ca6a822a4b99680a509335a6c42f0bc14c2507445d3112c8bf9461d4478490004cce888f000039b5075, 0x4fc9dd3fa74506a904b8ad312eecc71be0c434c000b315a2b40004a0548893e2a74fc9dd0827b4fe9d14194d320b996829d4d4848802a4186300ad162208c996b2bd74e3000008969c3000009f3541d00002a4449f153a7e, 0x4e8a0ca6a822a4a753ea492e430c614778141ee6809a1340026b42f4b306e1702a4449f153a7e4ee840c81603267fd3f87402c0a1354124c69ed3a28329aa08a92a48812dd2f8c012e2b469bbb9886f8600000548893e2a7, 0x7c25bc6100045a270418c000012531a7b0548893e2a74fc9dd0827f4e8a0ca6a822a535a6c42f4b30ba0d84a1285b8602491353651ccda8ac63c4d000054888c827c54e9f93bae65a13580ba6a82498c2984911c9ed0827f, 0x4449f1539904fc9dd732d04d50480ba7b4209fd3a28329aa08a907753a9f4b90c07c48e424a634930286125f96608c6100002e238151904d504931a7b4449f153a7e4ee8413fa74506535411528ef02a2b07b4bf34263490, 0x1285b8b11f07caf08b7b4191a5880002a4449f153a7e548849ba9047b4ed1071620000a91127c54e9f93ba7f4e8a0d081e1320b996807753a9f4b90c07c4a9109023106c2a59bef0c0250b7319208f69da20e1a60004702a, 0x91a1dc0002a4449f153a7e4ee9fd3a283420268f084902e238141904d504931a7b29aa08a92e65a0a753e8772e4301f12398ee1ec6141b1a697e054187de588058361782401b0000548893e2a73209f93bae65a0f893fa74, 0x51aa55a0ae00a4ef62ba6544e719203518e32c1530e77f21dc002594449f153a7e1786413bae65a0a744b1603269f4af2325f52925f28c3587eddcb411780004321b178001111904f8a9d3f2775ccb413fa747caf08b7b41, 0x184000998b31643086100019672db40c20001449b31d178000151c72dc8893e2a74fc9dd3fa74506840f081711c058141904d504931a7b29aa08a90965488b5f7c2e78a24c1d86061497d673fe3e0f843b96f71c2f23b87b, 0x12c580c996f3e4fb06100005471d1127c54e9f93ba7f4e8a0d081e102e2380b0283209aa092634f6535411525ccb414e8962c0b6cc9a7d5488483bc0b984368af47783097c230bc208f69530c22de7c9f0877001236478c2, 0x208f682307708c000a420d0ee0006a3d308c000152224f8a9d3f2774fe9d141a101347842481711c0a0c826a82498d3d94d504549732d006c71c3bbe245a271cbc0b08c1006148d9205d01b0004446413e2a74fc9dd732d0, 0x8c97c4c16f7c24f4f93960b09941b000438261468980000a8c826a1305d170491130000151904fa8893e3e11312444913f6a42600002a4449f153a7e4ee9fd3a283420784c81605b68493ea7b5ccb414e80c549109f798a, 0x8893e2a712c640b019348a7c94728f016260fd89a0005204f8fd08c260002cd57c631549a8434ee4230004f60a91127c54e9f93ba104fe9d14194d504549319904d50480b849438238140962c064c4d1e106d2d44a16e, 0x506535411524c66413541202e1250e0160509f41b0c251a34a4896652aae5a934123a14857c614a725e4c25606c000152224f8a9d3f2774209ed3fa74506535411904fa8484d4511a524a2a96652aae65e8dc6a4ae9590c2, 0x928704702812c580c9a7d2e85994aab96a4d048e85296715c4a16e44e154e32409632c073a0026af783b8c27788044983b0c10c98d8c345832dd883b00096d2e8ea1960006a3d91840013d82a4449f153a7e4ee8413fa74, 0x469141d800054641354124c69ed1127c54e9f93ba104fe9d14194d5045484b1603270c9914464be08e4f27831c34067ca6046000b791d9661dc0027b0548893e2a74fc9dd0827f4e8a0ca6a822a498cc826a8243481b017, 0x5045484b1603261250e036076a36289f251ca3c3bab27c27842502348a0d8001481da3b8a70770000d80b88e054641354124c69ed1127c54e9f93ba104fe9d14194d5045484b1603263481dc919247c94728f0eef84f084a, 0xb1028248000548893e2a74fc9dd0827b4fe9d14194d5046413ea5a38e8d922a1c89d1452aa531a52624d4920de338b516652aae58703b0002281202400005c47028054641354124c69ed1127c54e9f93ba104fe9d14194d, 0x548893e2a74fc9dd0827b4fe9d14194d504641732d053a9f5520872bc48a3bc5654c5994aab96a4c195904a0009ec152224f8a9d3f2774209fd3a28329aa08a92633209aa09017439144470285ccb414ea7d31a994ba15e, 0x52a91c4e3523945bc3600b96478424a2e7c4a4452c3293cf680d3ef4284110391f246dfc248000500593d82a4449f153a7e4ee8413fa74506535411524c66413541202e872288d29252f532c0b45a238350494be12824800, 0x45c786620629ac14e039d517f020d12484b30b8248000546413549f9109e06788f6a61280002a3209a91127c54e9f93bae606c7593da104fe9d14194d50454931c1205005c1dcb7316239681605b69f5522121a5248ba166, 0x1847ec4c0230000a8c826a988189cc08f30c084de8c20008893e2a712c640b019352224c4a0001fa27e648930009ec152224f8a9d3f2774209fd3a28329aa08a92633209aa0902802e0d81dae63ac2396804909489832056, 0x3e4a39478944382411f0230eead9a88c372c5bc8eca994e89c1180001c024080c300012547a8e0548893e2a712c640b01933e49ed3f2774209fd3a28329aa08a92634d50481401706c0ed731d604862c472b2078f84f0823, 0x6c7581227f31605e092634f68413a28329aa08a927d438a34694912e85994aab90a515d1385548081658cb026a0ec0002a3209a91127c54e9f93bae606c7580b88e05104931a7b4209fd3a28329aa08a90962c064c1d849, 0x506535411524c6641354120460bc1b0175ccb414ea12200258b01934fac0c4825f395119cb1df2cf0ac65800112d2c4800014a0a91127c54e9f93ba7f4e8a0d081e10acef60fbef0920001182a3209a91127c54e9f93bae6, 0x5229ec152224f8a9d3f2774209fd3a28329aa08a92633209aa0902305e0d80b88e5ccb414e9605b69f5522121292f8862d656ce30820499ad3602f3e21962a248a952cf239cb1ca1960013d82a4449f153a7e4ee8413fa74, 0x729a0c8e0aa0013d82a4449f153a7e4ee8413fa74506535411524c6641354120460bd730363ac090c581702c0a16829d4fa0ec528cb412a64b3b8e6a4c20e548e1a48542907b8ae89c2aa4040b2c6581350760001403b, 0x3ac08c1783b0aa46d26a4838e32c3ea0944ca451b3dd0942a11749118459c0b80005e0a88da4d4449f153a7e4ee8413da7f4e8a0ca6a82320b996829d4fad49b4167254a65133e146c784254d645c2fe174c40c46892c8cb, 0x506641732d042106e03be53c30220e2310480011127c54e9f93ba7f4e8258c816032735916cd772f02cf585e78e08c00028054641354124c69ed1127c54e9f93ba104fe9d14194d504549732d053a9f55208e02e0d8c5824, 0x504549732d012c580c982383701c122b206c12a28a263820ee3b93a7248c983a5f8627a91cbea3c277e230230000a91127c54e258c81603267ac2f03b9b0124250001fa3c81d80081707c320360008893e2a74fc9dd3fa74, 0x5065354115212c5816d9935488480302327a2481b86c6a45f8f0ab283701c1b3ef094a44529eb0c8ec98d4882084810a37c00c001132ba5581280048e04405c0b028054641354124c69ed1127c54e9f93ba104fe9d14194d, 0x4f8a9c4b1eb4fc9dd3fa74506b99682105b67842b3e291107d0a3ef40edf08f8550008893e2a74fc9dd3fa74506640b02db5644301e35212824848c920460024702202c0a0151904d504931a7b4449f153a7e4ee8413fa74, 0x6a2e308208e1281260441c120754542159168d024800050058110a563421e4702a3209aa092634f68893e2a74fc9dd0827f4e8a0ca6a822a42589e97e64c97c2a86c850248470004240a9112a4522ab043b8c208640b0193, 0x60e1240002a4449f153a7e4ee9fd3a283420784c8160326258f5aac0aa15916c1f0aa0000714a11c0001402a320580c9a224f8a9c4b1eb14aa44110164d504931a7b4fc9dd0827f4e8a0ca6a822a484973100548c6843aac, 0x71cb5a143ef0ac2388204a000351bf08e000351e905600001a4702202c0a0151904d504931a7b4449f153a7e4ee8413fa745065354115212c580c9a7d522294f5823092e396b4921ec250470910d81540d42b4bf3386295d, 0x4449f153a7e4ee8413fa74506535411522c0b6d3e80609302e2745144c7063b8c52bac1d2f84a5644301e38d5f481cc038e88c8963f48075a5a8030008160a91127c54e640b02db4249f53da7e4eeb996829d0189fd5204a, 0x5a09a93d8820709883b22d33710e22b4d4be059b3c46562fbcfe29000c8997c28a383154251f539caf5f284a0001257d4047fc128001a1054641352125a81f88e0aa634855ed8f70920024702202c0a0151904d504931a7b, 0x500884a0164c65816da7d5ccb414e80c12c64d913ef0ad018f193a724e5983aac51497cad9e786c030002223209f153a7e4eeb993fbc17c8158c4186944158000fd2626142b000148468a582a4449f93ba7f4e8a0cc82e6, 0x4ee9fd3a283320b99352a44f6848410380ec8b425207887115a6a5f02cd9c8202288c7f1f7c5100c8995628a382dea2a8e121c7d4e700c094000152224f8a9d3f2774fe9d141a103c2849521904d50493d94d504549c6904, 0x4eeb996809c4be32cd5bea194182210ce000024650ca000888c827c54e9f93bae65a0a753ea4a185108b90cb0004609939c18400043aac72c2400004a1480e131207332c7810020000080a78ec0400005211a2960a91127e, 0x8b83a8c00ea000351eb8ea000280ca8e700034c5e0871b80010902a444a90c826a8249ed3e2a74fc9dd0827f4e8a0ca6a822a4e34822636a40a01109402e058f080c19c34c5e0871b40002891864e34c002223209f153a7e, 0x3209aa090904449f1538962c064cf928e12898d520dc645119813921d4995daaa68ee3163546c8e089c750004c664135412120c091127c54e258b01933e4a384a0dc71a9f93bae672cc99451c471cc5e3b8c58931a9108e7, 0x488b44e0bc1940010902a444a924700651c0f0c826a8249ed3e2a74fc9dd0827f4e8a0ca6a822a4ac9c69044c6d484b1603267c81101702c0a1732d09b836a6b4d85c70726d0ea4bf119910cb85c6ad2c8ca864328002e3, 0x27c7b0f6000784cd3b31ec00171c1c850e3a0dc074623a80002a128640b003b0ee8706d0000540a11127c54e25a471902c064c031f2044a384a0164d50493da7e4ee8413fa74506535411525488495903c71a410480ca, 0x4f69f93ba104fe9d14194d504548142b702c251354121b4e4983a5f1ecd454509c02e784a30ce8fcf09102bf1ce3dc7b000168cfc7b8000548893e2a74fc9dd3fa745068404b1902c064d52212645118f08f67de411b98f6, 0x4e8a0d080064c69eca6a822a42581402291c640b01933e43295b81651c251354121b4e498389c4bed45452ac6343a8f0aa44245187b47e6908815f9041eeecc738ea000088152224f8a9c4b48e320580c98063e4a3865263, 0x3223a8750001dae24750003424a0fb8da0005204321819400011028054641354124c69ed1127c54e9f93ba104fe9d14194d5045484b160327238031f251c250652b71b4e49a88ea3dc706280060000a91127c54e9f93ba7f, 0x5d27c81e3731ee0005222d04110da68384f7115b3a620548888d14b4fc9dd3f84a4bf119f7aeb00c34811274506534c827d1041d958add2fab7a57c206b2700294be7251854c225194369d68ea1c63d80025b4ba38c71800, 0x4fe9d141a103c29aa0927b29aa08a92636a40a01109402e059732d053a9f49d1001a62712f90c3cef90dc00b48a7a0614427d45c88000083d0c5248c9356430000b5192324001330a245c8c9000009e8941a13209f4b312a, 0x34a46c002984864640028e97d080860004f4644d082a23452c7badb3209f51127e4eeb996829d1dee3d3fa744f6548113516b2ab14511c52adc9bd15b784ba4801000000a91127c54e258c81603267c9472b20780313f277, 0x69a0a91111a2969f93ba7f7de98975806424a90820f74f6d9c690224e8a0ca6a25300eb48c91f1b446d603b86a44708c8003424708e0000ec4646d11b1c647c7512055647c000ed1dd00090000044afd103c023e0004f8fd, 0x34cd05e4b335541c4001a125077c2500032275c1c00045a1d93103810429015212234888c814b5489f53f2774fe1281044388ad352f81688cfbd758061ec410803925f04308cc6157e8807449c23e0800027a2d447c0022d, 0x5e40794530e5e61a57a0820011390f8793321293428440e9a8c82705bd31c2726d54452d082c85a008116a654cce3dd90d50e21a57a2880e2001342985b0bf13504e3209b55114b4e69d13b21061c1b80f071937265ab9f8, 0x6827308c8710003519c1190006453426a09c64136a715801a5f0c2706a4000027a2a63d800079510c20520003321293428440e9a8c82705bd1390fa985b0bf03c8716c6bba6384e4daa88a5a10590b4116a8b14d158e62d3, 0x5ba9a14226a3209c16f4c709c9b55114b4e69d13b14c4209dd16a654cce3d608d583701dd32e142cb9d720820006642526850881d351904e0b7a6382045b1383ca1f530bf16c0716c6bb8410a41aa4c1798f66cea2979100, 0x1046653428440e9a8c82705bc13936aa2296841642d059ea6d742734e88b577300066bf603c14346b89269557864880020709466438add4d0a11351904e0b782726d54452d0822d5c2731c6a165ceb8e4a10000081c25199, 0x3209c16f4c709c9b55122d0e2c8d6e882200355fe9225e6a28cebda5f0298980f6814731f0ae203f186333f63a07a40f8004d09a8271904daa88a5a1059087d4c2fc5b11e56135703e07c0009b03e07c0004a0e24006abfd, 0x2452705b8004f45a49100043e2e54c2d86ae1c45c80098e128cc81f1d8e3d3428440e9a8c82705bc0822721f530bf16c1505dc4c179871514b4dceac068220880000266350500b0104000999b00e2000cc84a4d0a1103a6a, 0x2602dc914617ec1c4f48b70009a85ccc70946647638f50881cc82705bc87d4c2fc5b01c569b9d232d04910002666d45c80098e1290381f1d84c17c1007fac8ccca685089a8c82705bc08116b085c27305cc6116e1c56991f, 0x1522a40009b038070000d466a2dc0004a33281e63a684d4138c826d4e69d15114b4e0a1116ade03e3b1c79005baff45baf35dcc017ec07346b8926bc3920b9c0f80009407c761007fac8e6399971e81d3402045aa28ceaf8, 0x200000998a02ec1b80000e6ba07c002684d4138c826d54452d082c80408b663a073321280fb1e52113942af843ea617e2d835aab1452943840158bb0c8ac2dd290ec1aa1b959b07936a488f42469e0d40e0a97b6014000b5, 0xb11621b674c89a8271904daa88a5a10590b4167a704e69d13b14c4ee082270796202918401f0dc2e434ac057b11a2ab6e20048cafa9c5e44c05b8a6386e8c918005145ee069300002289112300057c32b0724400043208, 0x269b0a84548985746e93c440891c20298c040c443fb4223740013c1b253caec728e68f4be14f00053c9d8d92a00009115c8e653c002be1f8c1da88190311c86f1791e4e04198180009e8b294e0009e8b314a0009a14222d, 0x5de04d360fe13c0f978a1e59a9bc079ae588531579660362c156965540141728275023c15daf727aa867025c0200f0a98bb0305422a40929f359169e01ba374002694c0b353796657c6307e02a04aab4b2a6143c14172aef, 0x35cb10a62af2ccab4b2aa00a0b9413a811e0aed7b93d54338094a5c0200f0580dd8530285d15203053cae93c45a0a46c8888e51cd1e88800013c092602524dd3082b974215390fc976a684204c5aa9789a26957c63015025, 0x4b80401e01b11015c0a42981254c5d8dd6a216622b5a98e5ec0c8de6340500015c2be4ee398d91ba001390fc26f2ed4d04f4c20ae5d012108214262d5036978099344d898134abe3180a812aef1fc2781f2f143cb353780f, 0x2a62ecda8dd7e8060218599b109dad4d931f3680d8004e43f09bcbb09e9854d02b97404842085098978099344d8b553026957c630150255de3f84f03e5e287966a6f01e6b96214c55e599569650a0b9413a81576bdc9e929, 0xae9bca60311ba53e2a0310009c81383e09e98134abe3183f0150255dea689b81210806183b5a36a2c0188190c702a0f3ed4641ae0d83100124827a6143c9c87e0250a0b954d1370242115da604d2af8c62cd55abbe14c09, 0x673666d82931f1281e9b18c0fad101f89020400044c4481166cc4b8a41ac3180057c11431bd57ef1d0bc8450003762a44c2ba4f110224052366303dd98e1082285900013d3026957c63166a721f80a812aad2a4a689b8ba, 0x1f84de5da9a4c20ae5d012108214262d54bc4d01502555a04d362ef1fc2781f2f143c9bc079ae588531579652cd249500505ca09d408f0576bdc9e9294b80401e01403615c5d15206335a6b859030c1cda8b081418c91061, 0x3f46e8310006453426a3209c02726d4e252d39a744ec5310827703ee98550290009a1351904e0138a523f51c040138004f44a80c01b0001f5a0b52030000a514e922a38080140000380801000013d3026957c63166a72]
private def sub_c_0_3 : List Nat := [0x3180a812aef1fc2781f2f143c14172acd4de03cd72c4298c1da8b5a03203c002854d0a111680588b10db3a6403648d3504e3209b55114b420b21682cf536ba0100e4052c211fae252cacd5c03181b1d8be0570009e818831, 0x1fa26c2281300048d3428445a01622c436ce9913504e3209b55114b420080138e40528fd26a8e71ab002b80f64ce88532aa8a60480000e01e03c0004f4c24dd4d02b974048420850989c87e4bb4bc04c9a26c5aa98134abe, 0x20aa1116c45886d9d3201b4e00818c0252945381e49104a0013426a3209b42701200aa88a5a10201118828205088b622c436ce9900db18246b8d642d059e57e3ba85536391840aa52ca5cbe2b28e804d32b3304a000450b4, 0xa9a13504e3209b55114b42004880446246b8d16c45886b21682cf508a14af8250d3131104578c2a61142273003688dcb196009c15935774094001a12508001580010c818138004d09a8c826d09c04802aa229684080446, 0x36b201c2734e00801280f5dcbe015869580dc41f14a922a3808010000991a93961544c1daaaa210c5c1f0004d09a8c8270508c601394a29c0f24882b0009a13504e3209b55114b420a6d84326154a594ba9c026ac813800, 0x8e00940026850848d3504e3209b55114b420048802e3590b416795f8eea151680588b10db3a640403918429652f130be22080f1aa2bc7044e094002684d46413684e0240155114b42040223105246b8d4222d88b10db3a64, 0x54452d08012200b8e6c01b610c981391c154a594bb705391d23b82b04e000070390560013428445a01622c436ce9a93204e3209c0918141c89b55114b420048802e3590b4167a852be0963b8698992451017c8af01e35227, 0x4006c091005c7118080e404a03d772f804e1a560371922e594713076a2995544d44315c15839450130080001a8d082600022e1981c800140660158000408b53428400b11621b674c89a82702501ebe0c82702460507226d, 0x79a17c138004d09a8271904daa8942445886d9d380144c80a57127334652d082c84e89d91fc0a83ca389e15974a831dabdd26009400119610a54090004d0a113504e3209c11680588648c0a4456ce99136aa229684164273, 0x6ca29821025000a153426a09c64136aa25c49ccd194b420b21682cf536ba1420392bf131101db8c2a61e311b098000c89a14d09a8271904da9cd3a27129668cfa24d7900e4002662790401580080b06532a6656c55887ba5, 0x47f029473a214cc1c13aaa5fa70df6842000039ad0270000813426a3208b402a6450911621b6709c9c0918140201b85ca6d4e6a88a5a1088c400149a3024b0034ae25909d13b28504a09d472dd0561313293081b04239bdd, 0x9a14226a09c6413822d00b10c9181488ad9d320250400405ca6d54452d084462001b9398293460496004252ad657c24d5c49d230a9844a3688dbcb09e00014a4d4d09a8271904daa897114b420b21682704e69d13b14c, 0x88648c0a4456ce990128200202e536aa2296842231000dc9cc149a3024b00212956b2be1770695c49d13b14c5909dc533a338616630a980be32890063000684ee85f00088038c7b73afac2b8590004a02b857000974a0057, 0x5801094ab595dc1a5714050c6165450590009a14226a09c6413822d00b10c9181488ad9d320250400405ca6d54452d084462001b9398293460496004252ad65772e277a0e431c7716ea70318004d0a113504e3209c116805, 0x5c404834ac004a1094ab595dc13d10071898165473a214d04031a8a73afad6c0570200013426a3200e45ba9c0c600027a685089a8271904e08b402c4324605222b674c8094100101729b55114b4211188006e4e60a4d1812, 0x5088b402c45886d9d3226a3209c02726d54452d39a744ec5301044e8a2a157c00f60e09c5cb2e6cb11912c594568b2380250009a14222d00b11621b674c89a8271904daa88a5a104e69c010123028040370b988c400149a3, 0x8bc4845f06300131e22c438d319d1386300114546ab85661640022d00b1162181050b12510025518a3d470424d09a8271904daa88a5a10590b4167a84200b8e2315f4431964d9801b446ddc04f000684941f208400008268, 0x9a1351904e013936aa22969cd3a27600a8b621a84420a6d742c85a0b3e22b670200954604251ea166ac4944013c318b90571183731e0e20e22815f1b71943305f44aac9f802b00064557066000a155985906201c04063, 0x93617c6d3c607c0004f9970be000660310cd1cc8404f0006443b8310000940828c51ea38212685088b402c45886d9d3504e3209b55114b420b21682cf536ba1382734e89d8a627750b1251004f056935d31680791301882b, 0x54452d39a744ec530102f860e09d973656dd12e32a240c600015825020a3147a8e0849a14222d00b11621b674c89a8271904daa88a5a105900e13982001ebb97c0c31991245322009eacd5910072cb8e2313020a8841f466, 0x20a3147042509115b3a64040e8814a4d0c714035aaa5dcc1c358004d42e43704e3209b55114b0708422484f8a01c5592aa60e29a080b7514e75f5ad80ae1ac0000545b10d3426a07c2e62302b509115b3a643209c02726d, 0x5181094702b07c1b85cc46200c783583c186c1c13afd09e18d97168898881121db9301dc4208500a000a408510a0012d91010a000c8ab0108000768ee8041dc002684d4138c826d54452d0800545b10c1f0b988c40015825, 0x82331d0399909487caf2654ccb79cf2985f890e3bc56550a995cb14666079a0b5704a000151904fa9eca514e9240400002045a9a13528409c64136a705449cca5a744200e13b29b590531742d059e01621c454c8d9c08025, 0x9487d32a665b4a617e243584ec80f2a86aeccda081e0006844684f000c21a92c007c000158f66cf11e6384a1aae3c158004f40ac1580014049c1580050a1e627005054888c811a2969f93bae65a0a753eaa44f608116c43, 0x4a0000282a3209a91682503c1ba0944598e1287638f03c00002a7b0546413e8250560403c82003c0f85181e0001e40291a4f60a81022d07c9903d04f98e0796d2654ccb65d92a803c0003cc4e00a4693d82a0408b663999, 0x88ad9c1280004a078028100f313815222320468a5a7e4eeb99682dc45b31ccc84a43e3554c2fc486d8dc92f85e6a29f13da5e441df1ac09820ac0001e00a0403cc4e2349ec1502045a0f93204f75931d6d3925f0be945be3, 0xa0403cc4e054641352225480826399909487c762985f890db1b925f0bcd452f2580d057045509ea9a0939e03c0005a33709e00221c458240ac000050201e53d82045a09451a0707d10e22b6704a00002a7b45a09415c43, 0x3de1ac358002506841522223452d3f2774febac7b9905ccb426c2e3838bb029aac5146edb91e50c6b015cbe45d27c835800528c2c3f29604a18c0002a3209a8e0a9442a094000050546413522d04a0ad0381e03c0001281e, 0x2cd9c69174922acd5c307186e35932c00d60000f0052349eca582a4449f93ba7f4e8a0ca69905ccb413ea6a45a664252de5bab4574aeb5ceb8d76c0797ce9c6a86b822d9e0a1ee388f883580009531cccb8f03c01516af8, 0x5c67123bc4c2f888203c6a8af1c11380c0001080282202c0a015222320468a5a7e4eeb996829d4faa901022d50a99443a6676ac0953477898579104078d515e382270f40000f00523452d3f27b0408b435c4388a99086028, 0x822a2a09414468a9a0eb905c00300038f6160c9ea05d5e61ad9b19e0f40003eb416aa1ac0001e00a0a91119023452d3f2775cc9a95227b4240811686b14681e21c45218059b39042e834a488420f4c1d7c0c364cb01cb00c, 0x2f4214002985f924d4a3666ac958e7c990f40013dc4388a9900b36760e07800005054888c811a2969f93bae64fe9f5352a44f60811681e0180ae63a07332128763235bcb7568aeb71f24173ae3838bb603cbe0f4e497c2f3, 0x546413527b8f11ece79696ac1e80000c8a2be142c4e00a4693d94b0548893f2774fe9d14194d320b996826a0408b66399909487d4c2fc4861e97cc16618214e086f5be2224da25441096122bd0de0005a33411000050133, 0xde3b22721f53090d7e04a40e468a582a4449f93ba7f4e8a0d3e3630f42357d40152915979092564b303d00071cb5a492c91222340000c8a2be14280589c87d4c2435f8d8c2502a444a91292095f4b254a0a80f41e80027a, 0x5f007a6399943e1bd4c2fc4863b03d0716ac2154a2ac62e1bc0022d0400140645150abe00f06f1d8128cc82a4446408d14b4fc9dd732d053a9fd3a2835b89ee1207a7fc37e492cc27c1e80000c45b090100058a2a157c01e, 0x80e9edb38160500a8c826a0569911111a2969f93bae65a0a753eaa442408142a6510e998af05976b1dc822a660423400128342214428002902187e89f10a2140022d16d10c428002506859107a0000300282045b13a28a85, 0x4d49f96e2774feb993a2d050603037a8c084a394787a10b114158060509360388d03ce497c0cc06312483aa6564881f2c4c8b4491139de13c0140019113c278000ed7142780022d0de0140628c084a394787a88a2140324d, 0x9e88302000001605cc780a1094728f01a078001283420340680013e3f40680d000af949cbf98001c044c780a034fdc3283e9140680098f0140404686507d2280d00096d2e80d0180011682000a0a90911a444640a5aa4, 0x89811571a2489716526a2b48914a381ec03283dee819000039a48850009a13504e3209b55114b4200160586f086b8c3d00011410c218003229a13504e3209b53894b420b21682cf508a14afc1382e2743780047eae159846, 0x4e008043a6550f02c42b026ca0e60d88d0b82c10eb091742b04abb910a000d089512a0000489512a0004f9a917400002c0b2ac56005c8a48a27a194c41600013d16d13c000451481682187e89b0322340049243cb962a409, 0x4e0a893982002852d3a0181c88413b29b08c4043d03e2382a94b29756ced5590851782995508d831134020391608860dc610b8a610ea4e99a1180026656cac93426a3209b4272a2296841640ff5369cd3a27600aa1609a84, 0x5ccb414eadb4fa9a83b26510e4e942c1320c97c694488300581115e5b28558d4077c4ef82029738837c3644b32cb499e0bb000999428058164714bab6566254004c799132d330874ca01542c1350f02d3426a508138c826d, 0x2969f93bae64d4e5c694c2388f510a92a03036c0009c88704c248490000a8c826a5f102e639c01b25d558b97984a50e08490920007e8be1b20012e92617c000c89284f42720591a2960aa57a7b4449f93ba7f4e8a0ca6990, 0x97ce9c5d8001140b0160003229e88d27b2960a91127e4ee9fd3a28329a641732d053ab6d3ea6a54902c3b09c95e2ec249064bee5c692b198436e240160448558d1c15660bd4bcbe49a37d6a3ab54c1240027a054888c811a, 0xaa1543c134f60a8c827d04034a058bb2952455c2b317600002a858269ec151904fa0814381b12a2ec1f0bb0004693d94b0548893f2774fe9d14194d320b996829d00aa1609a7d04099932a878161252f82c83057a03840, 0x4fc9dd3fa74506534c82e65a0a7402a858269f4102664caa1e058604be0b20c15e0801b2142951320013d1a1054888c811a2969f93bae65a0a753ea7c4f702c4e2858264192fc4883005caf4071966adf50990c110830000, 0x4f66413e8201a42ec808992952455c03c08c00015222320468a5a7e4eeb996800550aa1e09a7b4fa0806901b4d4a91330874cb02c4c83e2e82f08e0aa52e0995b3b582f0755904454c2c029b983782640011a4f652c15222, 0x10e99402a85826a1e05a684d4a10271904da9c151273040050a5a740360f90811c154255da901178dc1550dd0731722503d1bc699e48f0000684fc8de00135a6bcdb31f1281ec4b8b29106e80098e01542c1350f02c2302a, 0x206416230f000001542c1350f02e63a6510e9982309c1e00a93d91a444640a5aa44d49f53f0204ee06c691744feb9a48a74084a395c28376aacc1e2b229a4045e02607f05e0e8b0416e61d71d408c000234d69ae27263a66, 0x5c60e45839817b35db80dd8951701e8de34cf245e80000a035342844d46413804e4daa88a5a104e69d13b29b816ae159087178234582654cced555039590a160982050e21453004836170e9b099142f45e80054452c1c210, 0x4006e058bb1380f88e0aa12a0344a80017a11802a858271145d8281760002300550b04d43c0b4d02e13528409c64136a705449cc100142969d00d8e407c8413b11c154a594ba9b01aae1328874cc255593b51e02f15508d, 0xaa1543c134fa0806901b5b89a95240b12a1184e1022e80fa4891c15403532a661b8ae1da82607eaca0bc1d16082dcc3ae3a80fc0009517a0a9112a442411802a85827114141041321180000550aa1e098bd4f60a8c827d, 0x173060c827009c9b55114b4e69d13b13c50902c0a0208901b9a6a87346b040904c0d21180000550b04d43c0b17a0a93d9904fa0800d8d207e52a4884251c0f006ab807e0005e91a4f652c152224fc9dd3fa74506534c82e6, 0x241a5b8bbd894254ec89500011a252684d4138c826d54452d082c85a0b3c02a858260fc5cc184e09cd3a276278a12058140401b9a6a870241a5b8c5278c57cd30dd8b82540007d51ec224786909800002a858260fd3426a, 0x173061382734e89d89e284816050104480dcd354384605335a6b84c0241a5b8bbd12b364afc4c440890edc61930f188d84c00001605a8550f04c1fb4d4d0a11351904e00802701408c1305cc184daa88a5a734e89d89e06e, 0xaa160983f0dcd354381e10e99605a6808c1313528409c6405ca6d4e0a893982002852d3a2100709d8a60999ad35c4a9036e0c5c2300083701c0face52a264002684d4138c826d54452d082c85a0b3d4dae800aa160983f, 0x31e3de6dbc6388fadc31841f32607b0001fa4c4c08f9000768ee4801ee0026b4d75a0a74af4d989a71111a213b8fac7549717a3d80013117a2f40025b1f22f40002a3209a9602e009e2ec0028f5d52404a800084a6426000, 0x7a912cd3c6120a1fdab87f0002c85007f0fe0013d10520a0005012c20a0007f3863092607f8002626bc7f0004449dd3f895098a9248c9021c101da8441f20026b4d744452d3f2774fe25426274320b993ea6a4f83d9e3840, 0x54a1543c1307ed353d9904fa080ba04c444468a5a7e4ee9fc4aab64e8a0ca6ae64d504a0bc485489f10906e10e994763171f2a39593b50881003fa9683a2c105b9475c7503f80000b04c3740b12aef54386c1eef187fbeb, 0x4da9c4a5a1050c270230430041fc000b51441180001e00b02d4283f4ca21d33287826d34370460548493d91a444640a5a6a4fa9fa090204ef1220b9744fe1304aab677a2ec7b4451d81fd8b83c1f20fc0001e4cc01605846, 0xd2b01b8b8d79c8591fc8f7cc43cd185a077074f322f7c90e2621b816400135190986a543e8a21600006a33e144000c8a684d4138c826d4e252d0829b5d09cd3a27611822e240a00002cc4588b0002d44608c00064427190, 0x4ebf4838003224a13d2684d4138c826d4e252d082c85a0b3d4240b0ec2709d2858262760b95f07309c149651f20000283f98504d4a0d31389a1351c28eebe00f2ac72e138c826d54452d082c85a0a6d742738161fc500b0, 0x5089c1082c85a0b3c0629b5d102c3b09c1d835480b975623e6611072cc4a8b2a3f5667c9e703b210b0019b1a2200005a381210000c89a15629a1351904e013936a712969cd3a2762980a4d19f41c88fd59bce076b017731a, 0x1383b06a901220e5d58b1e518accf928e79ca3d5c376592bb84e827890bf4f631a03909c368e78fd1f52b0708ccb28740e50e000073abf442480738001a8d00900001141b4368003229e8941a14d09a8271904da9c4a59d7, 0x4d4138c826d4e252ceba844e0841642d059e0314dae8816e5d58cc220e5989516547eaccf93ce0764216003363439c000701701d932b8f1f2364728003224a0d08b84d09a8c827009c9b53894b4e69d13b14c420b2205876, 0xd2b0247c916aa68cfa2ac514de9d990f0e00013d0e50e02e13426a3209c14240b0ec270738d920cbd6098f91ce0013426a3209c1422f88162716eade2fac2d4a32e6ab05ce605a92136126b7080e3e4001914f44a0d0a68, 0x420b2013b596ca70c3f0a20fc000c8ae39b09a13504e3209b53894b420b21682704e69d13b14c5dc09e6d18f836790dd2317d2394001913421c05c2684d4138c826d4e69c5382848161d8728e769a5d609add2fab797c0f9, 0x3221da05ae30df309563974d09a8271904da9c4a5a105902703f0e75f0a794e4138282743f0003226853426a09c64136a71296841642d0634288e1c073e8935f349056439c001914d09a8c827009c9b53894b4e69d13b14c, 0x5c61bd382840ec272610e5030598951659220f0f903b030000c892834302d3426a09c64136a71296840380435c61be612c85a0a6d742734e89d9382841383900c07e0d2b02489f27cc9360dc07374e61f21452892280c000, 0x4d09a802c0b0fe281e70b20009e89507e0000141fcc2826a506989c4d09a8e12f803ce5c271904daa88a5a10536ba2058b2036d640c0e41442a816ac0002e342186f0006453d12834302d3426a09c64136a7129684038043, 0x1c806c0f03f984ab1cba6d54452d0829b5d00a51fab35c4a381db8d066b018d06f0000140f39707f3093426a09c64136aa22968414dae84e0a1205c135287086989c0de5283f14e922289472c0164060168017e810c0c000, 0x8160600a2861c806c0f03f984ab1cba6d54452d39a744ec5310809c13b05c378435c6a70739060d2a598d3525641bc002e383b09d1a24d83841800491920a592681f1ce0000281813b05c4e2684d4a10c827009d02c0a286, 0x1e41c46908564060002684d4138c826d54452d0829b5d09cd3a005816a70198dd0731722503d34c379e4907000016612684d4138c826d54452d082c81a6a780f39781603e03aee072ed55500f0009a1352843209c027005, 0x420b21682cf0de0fe058f95ea3e4001281ae4200025d27035c000d71ab110378004d09a8271904daa88a58385089c1082c85a0b3c0629b4e69d13b03f03c01605cc272eab00c28602806c7206f1a60f94a29e2382a94b297, 0x54452d082734e80160589c1704206c8f9086442039a35c4935e18f9000644d0ae39b09a13504e3209b539a744e252e6d18f8368c60e42f4990c8fe8ba78844000018170364840054d09a8c82705080820984e4daa88a5838, 0x59e1bc1f81e8162f091aab55835c930aa52aa59c849156449c0030b6aab009300025035c6b8001fa2f86b80017c35db98be0009a13504e3209b55111c084b8985c8f0d248c0001e00aab14a0bc2440000c2684d4138c826d, 0x8710cc950981f2000941a13f64a8000184d09a8c827000aa10104431b24220984e4daa88a5a10590b4167a734e902c93b2e82e554884075c4935e19290003e402a684d46413828403008209af809c9b55114b070841642d0, 0x51c0f05f0d782f07517c388664a84c0180004a05f0be0003f45f0be0001bcaa8be8882f8002684d4138c826d54452c1c210590b4167a7000aa100c0200df04c7c9225f00fe0586b253358aac1765c48c93926154a5a0ea2f, 0x4d09a8271904daa88a5a10536ba0028701f20b438000168f447c8000303b0baa684d46413684e00b02c3f8a05c2ecdb990f17c0013426a09c64136aa2296841642d059e0e13828400b02c0c0200df04c7c94a0fc53a48842, 0x4d4138c826d54452d0829b5d09c139a744ec5313b80581616816ae3220aa813ba30fe2f8000188865d402c135f09a13504e3209b55114b420a6d742704e69d13b14c07f02c6992317c09dac8aa52c1c0219100020b438000, 0x4e013936aa22969cd3a2762980fc02c0b82710d7c1751d81c14a32e82e2f846ac03983e58c2b247e39c23070000641601cc2323e4002684d4138c826d54452d0829b4e69d13b03f03c01605b552382a94aa9611a23400268, 0x5f0a7093c4c4401c0002684d4138c826d4e69d15114b8c317d2b1a61bcf2c9380000b02d26a684d4138c826d544b88a5a10590b400f3ed072a288c8004d09a8271904daa88a5a10590b417eb6553cfb45f0000309a135190, 0x4daa88a5a10590b414dae803c01605a9c06641c6e9195151722503d362379f7099000be14a32e11a234000184d09a8c827009c9b55114b4e69d13b14c07e0160587050cd34370b91a71204c8121f2b892686917c09d77119, 0x91e1a409a87826c21a68120001f41faf80d6c2d4a0130000613426a09c64136aa22968416429b4e60fc02c0b0e13584e4d72ee6d869b708903e446a8782604834b7113200e260134408589381200135a6bb704d09a827190, 0x8a000941a10320640008a2902d0430fd13e26c0c819001248282bb1f8184228195c731e3a4439b335c0c8000ca184308000c20ce398f27ba83e098b116c184000b46fa1ac000184d09a8271904da9cc02c0b0241f5479a3, 0x4daa88a5a105909cd3a2764e0a101f805816048a507e29c05248c13084a381e2f808b10c5c17736c34c7c8190240013426a09c64136aa22960e142270420b21682cf018a6d742734e89d8ba8ec6e61ac5002d60ec600cac0, 0xa00013426a09c64136a734e8a88a5805816441e1c0749a1840004e3209b55114b420ecd6ea1621f240280004d09a8c82705080802726d54452d082c85a0b3e240022aa114002d059f358db155890064000184d09a827190, 0x4e89da058458864e4ba85065d05caa9100c301d710450000613426a3209c002a840240822197509c9b55114b4e69d13b04527304d7c038420b21682cf0de0fc0f40b24635c2806108c10d811225564985529552ce4248ab2, 0x5a0b3c0c0120401bc0cc4308a5283f14e9221081e0d702400002a684d4a10271904daa88a5a10590060090194e008209a73816115479a302723c348450000153426a3209c14201204104c0c04e4daa88a5a10590b4167a73, 0x1b6b015cae93e4f9526c2883897cddbe43ff0e13c0d10a0000598a108a0011127c54e9f93ba7f4e8a0d080960ad018f19e7949294ff0190000a91127c2340b81600203000002c0b4d09a94204e3209b5382a22968401c2c8, 0x54902e09c435f070431c178eeb015c84c030b45f281908b2f9268501a419626480408eb48f9412d725ddc06f0c60007e9940de000151904d47054a41728c194001283421826102a4446408d14b4fc9dd732d08161d84e2e3, 0x102d268308960c0002d20ecab1cb82a444468a5a7e4ee9fd5221281627012c134bf1200b10402e5199e0cb32c0c1b9030000684fb0650000140f39707f3080911a4f652c152224fc9dd3fa74506534c82e65a0a753ea6a, 0x4ab8c160250000488d27b2960a91127e4ee9fd3a28329a9f002c0b238194260370d80941602f0004a0d081b0a01d8304c2558349cb849054888c811a2969f93bae65a102c4e0db04b04d2fc4802cc681802f3e4ac9f2825, 0x1fa3d41780000a0fe61012054888c811a2969f93bae64d502c31a864be34817825580ae5a9030058b8e141c449b14a0dace04a0000282a4bf1200ba864446408d14b4fc9dd732d0816f94670300000488d03f03c016058db, 0x3209f5352225489f1021b37befe9c994205e0000911a4f652c152224fc9dd3fa74506534c82e65b89a95227c07e01605cc204a34dea29450f04c1f0d202c4705529782f076139bc49a29dd58344160bd593987c051012800, 0x940902a3209a8158ec2ea4693d94b4449f93ba7f4e8a0ca6ae65480fc02c0b69a056098185c60057c2eb5db07203cbe74e115ac91c52aa59b9c915640be261ee77c679e0830864915250af9688dc248003427fc18000, 0x548893f2774fe9d141aa44f80fe058635d6f0a5f3b308a2edaaa9552d14e0ea2f4690e25112a1301bc0008c117120318002349eca582a4449f93ba7f4e8a0ca69905cc9a95211c084195acb555c02ee479b708b2f9d3860, 0x2340c8152222969f93ba7f4e8ef84608c0000a91111a2969f93ba7f3209f53e05d46867a453c10605150e88c0000a91119023452d3f2775cc9aa0e1b783a8be1c4a225426045800580ac98c0700011dc02c135f00488d14b, 0x4ee9fd3a28329ab996e27c81704d7c2948031de0c0600de5d1acc4d154a5a4887072011203a4d8a60c845a34915074dbba705e230ee3eb1fc3fe4cbb809044528bc06f10b92506824a3ec240001361a03400013612024000, 0x2969f93bae65489f10901e52cd65c92f854c1bc464be21d01c1daa56e0d9626cd8442772303eb3641bc003dd76aa2846000054889522126e6ef48728a7ba1bc0000507e124698250240a8c826a0563b0ba91a4f652d1127e, 0x49a2350589975c284a24a27724b4128004f45b05080023452c152224fc9dd3fa745066417326a3a87f9f009900052d3f277118eacf708d00001605812054124242862e8130129904d40acba83f1a60585dc178903b11111a, 0x141f82513834e6b012054888c811a2969f93bae64ff02c2617450ebe14a4c20c05e0240000244693d94b0548893f2774fe9d14194d3209a95203f03c016058250565d4248d3090a180b17482e2ec2606f92309e0ea8e, 0x86de0ba7f2f02edb82d05488480f40b52c12543b597241825f10e7d80ec30000444a900f39254c230300005f0a51aa849000dc00902a444468a5a7e4ee9fd3a1905cc9f01f81e00b02e613977a8a50024db06863de3804, 0x3209a812cd6444468a5a7e4eeb9a6b80507e270698480086dc3041d82e9fcbc0bb6e09ed3a28329aa900f40b49a63c46cdb4168d1d70a1289289dc92d0de00002812054641350259ac8888d14b4fc9dd734d707e27069848, 0x4d40fc028259ac2726b8d3090010bc1b70c013c37ab904a000300050240a8c826a04b3591111a2969f93bae69ae0fc4e0d3090010dbc484fe5e05db705a09f00f40b922a3837c4a07a88e26c80068101f628a0de0000902a, 0x4449f93ba7f4e8a0ca6ae65a0a753527c07f02c8e0650980ddb230b7a8d94194010931de0c2e02a84e621be22eaef82441c02a6dc5d8370000a91111a2969f93ba7f4686782e9820900000902a4446408d14b4fc9dd7327f, 0x2100de0591a2969f9112774fe9d1e14be766bac6ac135f0a0ca6ae64d40fc0f2e052c125aab64616704912b982f1dc0c81505e00976c658c41812b3ad9005442480010c8643000000a048151904fa9ec12820826be08d14b, 0x548888d14b4fc9dd3f8253209f53d820886364842eb1aa0dc6bc135f09d14194d5ccb401f86f52aae5b230b9261bc0011a2960a91127e4ee9fd3a28303d2415901980d1de299ee0de000128120546413e8054f6082218d9, 0x7e078010bc244aadc80020000940902a3209f402a7b04110c6a8371af02d1111a2969f93ba7f1b242175c905641bc24a747852f9d9c135f0b993503f02a0040102f899204e09510a83a1ceb0c1fcbf14c00200001605812, 0x826a0d5221207f24159002529005c8477831136299091167b91a1516e522a0eb9d33c0bc7f3c19320c128c3285c9280100004a048151904fa0153d8208863541b8d78168888d14b4fc9dd3f8d9210bae482b24e8f0a5f413, 0x4a08209af823452d1127e4ee9fd3a28329a0fe05c4321036575bc297c1243780252aae5b230b065005dec77116120010000de124128120546413e8054f6082218d92100de0591a2969f9112774fe9d1e14be766bac6a8d7, 0x8160083eb4112aae409a87826081a917469a00800012054888c811a2969f93bae65a0a756e27d4f60fc0f005816094104135f00084e1541ac48a0c40124ca554b49183c8c21c42d1348e2210020000dc028120546413ea7b, 0x1140740e80004405c1402a3209aa092634f68893e2a74fc9dd0827f4e8a0ca6a822a4b996829d4faa910909c4be090b3c28814fd4f0819208fbc673486d0ab0120001a8e08098000240a91111a2969f93ba7f3209f53d805, 0x8161301da224f8468a5adc4fc9dd732d053a3bc09834634b0069a8e186a1e09a5f8900912681d80e5f00e8000548893e2a712cadd3f2774209ed3fa74506534c82e65a09a983b51138ab1451c46341f00eabd3c2f940e800, 0x3cab1cbc0b0980ed1127c23452d6e27e4eeb996829d1de04c1a31a58034d472a4886061f2ad149a1142814689609644a303cf0e25109804a000dd9e57c8094000020249eca702a3209f4a54910781f80f00507f30956397, 0x3209f4a549100b02d470c30781303f11a296b711127e4eeb996829d1de9a93e03f03d309cbaac07604c1a0d3634b000e9c182e0952f82449b06e03ace026000028120546413503f984074e0c170049eca727d2952441e07e, 0x2ea0f002c0b098dcd1127c23452d6e27e4eeb996829d1de2381707051c9fd52212826a5200bf889a424221dc80e93445c534680ca0ebeb70e6cc7f0ff932ee0888240006413500582f1de09401826074000020249eca702a, 0xfc468a5adc4449f93bae65a0a7477a6a4f80fc0f0130563b0bab7311c0b86987003a0920910684e9347b82505e0edf58130008893e03406514c178003643f838c9804a0000902a03a0083f27b29c6413e94a9229a8158ec, 0x5ccb413e44a4471341a3ec0760b8000124f6008a702a3209a809cd6444468a5a7e4eeb983f4d700b02d3e94a0980fc4e0d30086de0e81d92207a09a2f8710b44d237882090000020249eca702a3209f4a54910780160584c, 0x3209f4a549107801605a8e0981f91111a2969f93bae64feb71352a44f88481f81e0273584e4d71a60100e97836f1205d82405c9341788c076424180f77d6e1cd907117b260020006e6ecc8103000135a6bb704446413f277]
private def sub_c_0_4 : List Nat := [0x38410c0238d038010000b0518acd47b1a00800002c0b0240a93d91a444640a5a7d4fc9dd732d053a008a507e29c13248a8e0780101041302710caa41883c8c21c43304800800098254090000d51ae04c000020249eca702a, 0x549a13504e54452d39a744ec531082c800b02c0128c51e1095903b634bb80e02783709c1486d086b90098000040794287a0b20480000503ce5c1526d4d09a8272a22968416440b004a3147413848a157c24d98434e12aac, 0xb24047802e0000140228603ce5d3682a4d09a8272a229684205802518a384ec1702530809b8d086b8c8302e8388d21cc3a4b20b80002a4da9a13504e54452d082c800b02c0128c51e93436c0714470c1700003cab13826d, 0x4ec531082c800b02c0128c51ea382101205f3082187f528a7971827554bb86602f0000166129403cacdd103b05e0bc001914d09a8271904da9c4a5a10536ba1550335fa00c178000549a13504e4da0080f00505c34c6e285, 0x50e0b80002e05e0140f3974da0a93426a09ca88a58384209ce05802518a3d4704250a99a09c490b2331552e38a00e481c1b80e1716722189a299190850daca1a295617402e192450600013826d0549a13504e54452d39a74, 0x1b8a15330ec1e83307841883c565063a50680013682a4d09a8272734e8a88a58058160094628f084d3609c248349361285a82e8be1cc3a4b22e8183cc066000d09fd060000150058160094628f51c1081702f06130807a94, 0x2eb1dd1841e07e2f8138a008cc782400000b02c0128c51eac80e31807e0013682a4d09a8272a229684002c0b004a314704203ca1532a668263305caaa07306e03ace06e000152684d41393826d00b02c0128c51c1080f0d3, 0x549a13504e54452d39a744ec531082c800b02c0128c51c1092681c8a02f955027198bb82800083701d670490000b81983406e9c13682a4d09a8272a22969cd3a27629884164005816009460428270920d4435f0cb9268ec, 0x5180f15c28e1869c13682a4d09a8272a22969cd3a2762988416429453ca1c138340009c13682a4d09a8272a22969cd3a276298841640058160094628f0840b81983406e121430b91041252681c0a02f97c02705c0013826d, 0xb02c0128c51c1083b884226120000058160094604251e0b81e01e5713081da8e1869c13682a4d09a8272a22969cd3a27629884164413849068e124d0391de29c251648bc2d0278730e9189e4174f301b80003c01605802, 0x5c0f15c28f72f309560341a6c681b837000016058025181094782e0780795c4c2076a3861a704da0a93426a09ca88a5a734e89d8a62105900dd4309d04f120e1c4d442120ee1f81cb1f42181c79c0dc0002a4d09a82726d, 0x3c0b81e0c35700dc198d307ea185c88204e1240e24d17c0b80000503d02c0128c05c0f15c03706634d470c34e09b4152684d41395114b4e69d13b14c420b20214248869347617507eb305f0a004e0fc0001e00b02c0128c, 0x4b2fc40980000a0a8094c203ce5d36a684d41395114b42102c0128c51c0114309d82e04dc68435c60de0e42f4988ee208040008d21cc3a4b20dc002704da0a93426a09ca88a5a734e89d8a621059001605802518a3d47042, 0x141509d890afd109208cc0fc82b0c07e0000489f1000fc000058160094604251e0a8094c203c0f01da8e1860b936a684d41395114b420b21682704e69d13b14c8270920d1c249a734dcc7784a2c91785a04f0e61d1e4, 0x481400002a4da9a13504e54452d082c800b02c0128c51c108f21ba0def80382170ee1bc001283b01c0004979309403780000b05c1526d4d09a8272a2296841642d08160094604290e6e517bf18730e818054000b8d76850, 0x4e89d8a62848160094628f51c1080203c1860ec09a8613a09ce183f0a11f6139688fc95a330483f0010000028920160b82a1709b53426a09ca88a5a1059102d4628f51c109269cd8fc14021bce0a81be174394948be194a1, 0x5703881526850905e1386d650558ac4a587427a6202f0000a93426a09c9b40101e00a34c6e2850b2048098001e040409000054014094c20080bc1a00400001415012984079cb82e4da9a13504e54452d082c85a0b3d38273, 0x80e17017a200691681f95609027874cc40a00bc0005126cc80280002ac562528480000a936a684d41395114b420b21398058160094628f51c109cc21d61261c180ac7720fc002274571ac1a0004e09b41701e00b02c0128c, 0x4400e4afc5a44e8ae364ad47c03c0002a00b02c0128c51ea38210040260be6100f528a1c0200000804c1726d0549a13504e54452d082844e001605802518a382101e50a9995c2878271242c8cc1c43e0092aa5c71408cc1b, 0x51c1080f2854ccae2098cc1f02e4372aa8304660dc070b88c817c3b1740d0000d46760bc000040660b81526d4d09a8272a2296841642d059ea11380058160094601e1a637142a654ccae0760f4024a1e09c491c511a22829, 0xb04c5c86e8300fe0dc070b88c817c3b1740fc0000550e0b80200f0689c13682a4d09a8272a22969cd3a2762988416440b004a314704249a736280be55409c662ee07e00019a6d0549a13504e54452d0827300b02c0128c, 0x902f81e02750c281322cc1d80100000582eb213426a8160094628e084934e68be720aa971c4b4491963125609000019a6d0549a13504e4e600802c2483701c5c86e0b88c817c3b1740cc0000f0080cd3682a4d09a827273, 0x4be3708210188a0b80000550b04c0f2664446413e2a74fc9dd732d053a9a93427d00502e2441800c5782000f000016058025181081526d4e09a13504e5449cca5a744209d96414c05c0100783407ebe1972948ee0cd269cd, 0x5d308698338270680c1c1372b260b9045980f1593987c80d03102e0004a0a18340006413526800b02c0128c51ea382125f8910600324d83701d1943b048966520330000140f397008641352684248895200250b04c2c80f, 0x49a05a03c4854a886334634ac0ccd3bca04c000d09fa066001111904f8a9d3f2775ccb413526854801605802518a382101e50a99943c1319809822417080a9a280537a8098000043209a934212444a9002c0b004a3147042, 0xb02c0128c51c1080f2854ca9995c00f71f04e248cc5648852fc120e23720b844081141ea0377d7070381da9340b8000044449f153a7e4ee9fd3a1905cc9a93411a00b02c0128c51e1080f39705c09a613d452914209c49, 0x54ad96334638a0958d383349af28280004446413e2a74fc9dd7326a00b02c0128c03d04e1241a49a8be129b78610e91b89a87e0fc0000200b02da681584909526834000098021904d40acba8ec4449f153a7e4eeb993411a, 0x518a3926bab8a659c2a00000a6413501d07f04a242224f8a9d3f2775cc9a08d40b004a314704203d12438a210a101d26c507a80c81883c564e75f5a430ae140002224f8a9d3f2774fe9d0c826a4d046802c0b004a3147842, 0xb68bc2a06d102c24378004f44b836800168ce82a0002eab414ea744fc9dc02c0b004a3147a8e084111b83659b00942a3c20da884ee47d0ee180b59e90880013a0058160094628f08519a31a5634e0cde506d00001605802, 0x1d85d4170341a60741fa868251202829480211203a4d0df21c1bae38a712c1296771cc615939d0e01e83b87c8b0180b5c6600800002c0b48290a3887c00050819c660f400002c0b004a314704244290e330da194f7c38000, 0x8160094601e72e04db810782e00e6129482712627a208d516a3622700600002c0b004a314704203ca1533003198aa80180000b02c0128c51ea38210044446413e26a4faa9d3427e4f64693ba7f5cc9d16828353a5341302b, 0x4a302101e1b834c092854ccae18f413892ac838a2002713ce1cd97d657cecc659323680e80000aa16098028928800f2664ca9a14240b51863c1c95f9b516a352278d804c0026d0549a13504e54452d080049ad35c4e005, 0x83416d1802f83c67036881090f358483c024281660260000160580251904e24c4f440936354508d8a7113c5a04a0000128502713c0980000a0101526d4d09a8272a22968416400336d062242732eeb4167a849ad35c4e40b, 0x4e600a05a4d04c0b9102248fc0980027429601605802518a3c214658c40f46f1a67960b80001d4da0a93426a09ca88a5a1000935a6bb7000b02cc7cdb554b20019b68900954a32e5a0b3c09c184e65dc4e002518a3d47042, 0x26095970268951481e82f05c5a1d52aa1bb1663822b0060000102e8fc8801700000b06205802518a3d4704203d0691843b8620911c00b87e91417800054074028044da9a13504e54452d082c80066da244d69aedc012b2e, 0x840786e0d3204a15328874ccae007c13892165592210dd0498f33382e3d9c73c72bd16d1422a8d92b11f00f0000126b4d700b02c0128c51c0a936a704d09a94204e5449cca5a744209d93bac8298b416780336d1200eb70, 0x4fc9dd3fa7450653547b9756604e2c01d45490a4ac5c06669de30130008a66b01d0009dc1ea03934eb4718130aeddc098001fa4ac09800006888c827c54e9f93bae65a0a753fa744d49a08d2dc4fa0104e0058160094628f, 0x138a3ced0f7934e386d05761013e2e49c7268f92100919a44a573502480240000918e024000058160094628e03c108019904d49a08d00f00935a6bb7089e936280320620f20981682e8895221219842624c484429ed3e2a7, 0x640c41e2b20265e038beb012ef532b9d48615c0480001e00d111904f8a9d3f2775cc00802c0b00935a6bb7089e936283d45181094701e4d49a08d032062aca09c490261c5f5a7f2f00f00b4175483315321221312110a87, 0x4ee9fd3a2830040780286302604c0012834288952287816a194641a3e4a396484582e8be1843a46e26a1f8130000126b4d701edc001a223209f153a7e4eeb993fa6a4d046802c0b004a3147a8e08407a09c4989e936283d4, 0x54e9f807b700130060c01d8940f511c9a8cc1806d11b77000c000033209a9340049ac8893e2a74fc9dd3fae600a03c04a9450b308bc09c8031dcdb8130df35db8002816934c7cdb90e8d02ec3a0a81d00e8004449f153a7e, 0x29a4e409af850b0694701e0ad0180c8098ee02c311c145e2352285394682a193ae4b2024001283c60240000300a010c802a4e09a010284008000018054d49f5340204f6010000058160094628f51c108024d69ae00d1127c, 0xa0120982f00600a05a223209f13527d54e9f93bae65a0a74aa42449b094049b707f05c0480000b02c0128c006a3c021904fb04c17a224f8a9d3f2775ccb414e954886354210d75640f06cc2449a9a93411a4f69fd3a283, 0x5e00e05802518a3d470420549b5382684d4139512732969d108276272b240789c17010c6c86101e00002c0b004a30020034db04c17a701b0108152684d41395114b4e69d13b139598ac81e28551c078910bc720aac07800, 0x120000100400a000941a13d60100000214a00c000050040080040b004a302128e0060120982f50a0241526d4e003d3432e1b0a513528482e139512732969d1082765904e5682cc59e0f159155720b8d5500200001402413, 0x4e89d8a622d01e8f42f0138e73614890051207c0e8a46101b85cac006aaf45bbed38607800262170ec8cc81d0000093682a4d09a8272735448b608c4301e04e63a0733212948bb20320004f9a0026000d09ed01e00001291, 0x899208afb6e03c0001526d4d09a8272a2296841642d0536ba1102243b63a9f80f105c0010384a76409800002008295488a351209400002008295488b803a81c0e8000040a9343100f206536a6a09ca88a5a10590b4138273, 0x54452d0827345a03d1e8138e6b8c1c8252000a4170000040641526d4d09a8272a2296841642d059e9c139a744ec5313ba8445a1e58801e8e501d488a500807412b0807c1a56003557a1b85c82688d114803a376421d8b82e, 0x54452d0829b5d09cd3a27612224a4901e0000080ca704da0a93426a09ca88a5a734e89d8a62104eea111681e0280ba394075222940201d04a68d713b5154a381f0e70dc2e48782656d119d19000280000126d0549a13504e, 0x2603c0cac85a0b3d420311980c823887562c983716804ccce492b415299c188000708406606621a0c80002a4da9a13504e54452d0829b5d09c139a744ec5314201e05e4f89fc920620000fb0857a0bc0002a4da9a13504e, 0x88d11510a20937270c00da236ed8188000040513682a4d09a8272a229684139a3d02714239a91062a30172160660b8000ed10c3b84500e22c0cc000024da0a93426a09ca88a5a1045a17a6c10047b1cc1281d52205228273, 0x4a0a80e8045228b6038140329c136a684d41395114b4e69d13b14c420b213b8341980d64710b0cc21d56326038e8dcb10040e2e6230350000080229157a0c99308706a0013682a4d09a8272a203c0d5840340008b480207, 0x91c0f00c8000051c94880480e0dc6602a4da9a13504e54452d082c85a0b3d382734e89d8a6277070a115e83221a5a043c927462a40930307e0001526d4d09a8272a22968414dae84e69d13b28427c7ce4903700000817472, 0x8ea990628780320000126d0549a13504e4e6a891681405d1ca03a9114a0100ca8c346b89473b50280000102e8e49c13682a4d09a8272a22969cd3a2762988413ba9145a0640a44914a01018ba310e0940ec0706a0dc1f866, 0x4e89d8a601e06807c1a0000549a14227014227a53044000008152686201e51685e9b09b53504e4e604d1eaa201e9c0a5a744ec5314881d04ac20178696dd12e4122488a664130260008b919c3406a000cc82605c00263876, 0x54452d082c85a01200e2bd7da140dc8480000a936a684d41395114b420b2139b260901282782194c1406817f39ad4c41048000460993a10a00008b87209e000289186621280027a2ae120002704da0a93426a09ca88a5a73, 0x3a52d0805e9b0401642d059ea6d7427450809a440440901264596891cad09f3c80900006784f612124000444e09b4152684d41395114b4e69d13b14c4209dc1a04874c07c548499182e46818e0900002202a4da9a13504e, 0x16e708280c524c14c0027a2ba140004c781a128000020289b4152684d41395114b4209cd1680f47a17809cd82000654882505c1201c829840a38198480000091681447a0653682a4d09a8272a201e9cc09a9105c0d621825, 0x94882a4da9a13504e54452d082c84e615dc697f0b2000941a112615c0002a4d09a8370b916e1580026d0549a13504e54452c1c21021a2a58e44d0a90282a00023c8844247f5303682a0000549a1352700f2290370b9, 0x815135109dc8fee1df5a9817a1640038d58e02cdc15673017c000020282941501d04a8b40229105d10c2983409101d3826d4d09a8272a22969cd3a2762988415e82f64c21c280540ac1640903162f1fc2f980530ed86d05d, 0x82954882e8860941501d09005136a684d41395114b42014c2ec8e0b20c63f98053046c6d3b60a6000010a50a60d00229180e9c13682a4d09a8272a22969cd3a2762988416427774621c280560b2acd5b17f6a417c54bda, 0x4e09cd3a2762989dc1c28457a380b449239a151d1812638c0d560a97ba150000020549b53426a09ca88a5a10590b4167a842d00e0703100089c02c8870a0ada262b44411e133c7f1b4150650770a80013d15c0b20000122d, 0x280000122d09101c0a2704da0a93426a09ca88a5a734e89d8a62104eea445280403a094174430a6c401b85491cad01e2b67460c63f98053046c6d3b60280000140706f116218045220a936a684d41395114b420b21682cf, 0x289c136a684d41395114b4e69d13b14c45a0981ac88088126530d0090c242e026000039b00480000093826d0549a13504e54452d39a744ec5310827745a1220384a5222940201405c934d1ae276aa3a4842121e4015b3a3, 0x8860513826d4d09a8272a22969cd3a2762988413b8791480bd8406e1721a560446200e8dd908706b20a2636e5380d40002a4da9a13504e54452d082c85a0a6d7422044876c754987e02f41a80000401052a9105c0941501d, 0x4209dc1931007e0de24c8e062ad01e3a356c0c80000204c8b4020a55220ba218250540753826d4d09a8272a22969cd3a2762988413b83406b1246603174621c33032217238190000048b41501d04a0d01300414aa4417445, 0x80e01052a9105d1162182503a9c136a684d41395114b4e69d13b14c4209dc3c8a46102e434c4692513080220448e8ca48508db1bd208350000091682680e01052a9105d10c1282a03a9c136a684d41395114b4e69d13b14c, 0x40d02980414aa453826d0549a13504e54452d39a744ec531082c80700bc868a956d02a2697f172885f0c7f3b8a606511b76c15000002008a441526d4d09a8272a2296841642730aef74bf8530000080a02a064cb916826, 0x54452d39a744ec531082c84eee8c438500a923885ab62fe171a93da15302a26a213b91fdc3beb5302f42a00045b1162182a4d09a85cc460b91fe3f2250b80013682a4d09a8272a22969cd3a2764401c6314647d67e02e000, 0x5a0b3c1c28457a380b42b6924ad054a670a80000122d0082954882e8869b4152684d41395114b4200d42a0318fe6014c11b1b4ed81a8000048b4134070280c94a02a03a0941a05306acb8020a55220ba21a704da9a13504e, 0x549a13504e54452d39a744ec5310827745aa445280403a0941744304d01c1929406ac401b8530a8e8c18c7f300a608d8da76c0740000206e0a934310008152472b4078ad82a0000040dc0202a4da9a13504e54452d082c8, 0x1b4f24130000048b42523d8e71d462cc781d11621c050549b53426a09ca88a5a10590b41382200e31322d22b04d1a22c83144a0ca4e03523e09800118264e801a80026271419000112dbc18800166318130000040513826d, 0x64881121db8fef248d81400131e22c4381a8824c49744895a6c44e0bc0c80012827a0c4000020280a936a684d41395114b420b211681d094a791ec734e11d4284c74c8315a8b2e81c9cc0980f4e8d643c8268fea608da25, 0x4209dd16c0749a68d7105751d2421090f200ad9d181d0000080a02a4da9a13504e54452d082c85a0b3d4dae84e69d14227045a07663c0509510d3244501e8f54f0138e71d60732e0a0315a886e04cc415a03156af20b444c, 0x26000010144da0a93426a09ca88a5a1045aa445280405c0751e83904d08019a8e03a000010250082940a26d0549a13504e54452d0822d072b8c1490004c0000100414aa44170144e09b4152684d41395114b4e69d13b14c, 0x5c0ad344450bd3600d09047b10c110250f2349600528c08951248204c000d09e203a00263c4388a0a00a0000048b41526d4d09a8272a24e652d0801403b31e0284a4c81094728f01e8f409bb50731d60710a200dd81483c, 0x50608c3d83200c7d55ea15046000692c042a0c80000214a010099904d49a116a9105d10e2282223417a6c01d4449f153a7e4ee9fdf7bbd0340ac12a7450609a248060aa7d55e8230a48241180000404cc826a45a01052a91, 0x4c000010133209a93422d0082954882e887114110160560942f4d8034ab048023840ac82a8260641ec1180000404cc826a45a01052a9105c0ad344450bd3600d09055910c1111a03a8893e2a74fc9dd3fbef77a05812a74, 0x54e9f93ba7f3209a93411a45a075f7bfe77aad54c81d000008099904d49a11680414aa441744388a0880b02b04a8893e2a74fc9dd3fa745064693daa404701c354460b097c1300657ac998405942a2a0fa8570460003c83e, 0x27e0683508747aeac0980000404d111904f8a9d3f2775ccb414ea7f4e8a0d352684f68496e27d5488b5488a5008094174430571140b0220460400301d9b11182f25f80e59c6fabd924c689f2b11284105430302c0011127c, 0xd016a4932a49208e5b8230009e8b802300109a1506903a0021fc268551052301a00034067ca502c0000122d026888c827c4d49f553a684fc9ec8d2774fe9d14194d028a445280402c0ba2182b88a4301105708419426421, 0x4f707e1522e466b814b16598818a518cf11ed6013000250686134245192f9479f21280940000202707d174c446728c67c1b85c17a6c00b46c0a936a704d013d3528409c285512732969d13b14c090a1a1343f0f2c3c0e869, 0x71caf4663ab8a6140118000048893e2a74fc9dd3fa745066417326a4d0a902f4d8008a4409a860c6094131b708a0cded0260000a8c827d4f60c805a2e3710e13c0d10660013d23658d0fc611702e32dc190004f40a8c826a, 0x8d0ae212470640000102a4d0a113800414aa4409bb22ea0c9ed02600000809c1f45d3100229147a17919cd883728c678234446413e2a44d49f553a684fc9ec8d0624ee9fd73274506534130646b86dc0a87985451c488a8, 0xa000001210536ba0098010980b417c1c8108d4260000048ba6200414aefdc7a3504f2905f89e6b81300001387f099400e423b2486124606b2dc230004f45c41a8000040a93426a09c04e0fa2e0168d9430a04c909a1f826, 0x168da621470680f8178695802e6494424930b92c830948fc4260520004cce904c000008192704da0a93426a09ca88a5a734e89d8a602302707d1700b46d10e1343f0f2118761750980682d1470a020c7d8eb08c0008b867, 0x45c02d1b448855052208b9500390139c92df0ba482594970bc29800004b3d1b013184568b98270a6150138001663042a000112db0298000041e4230320549b53426a09ca88a5a10590b41382734e89d8a602380e04e0fa2e, 0x8282e54003e086e8c2c95a9aa3089096f014028000020f2118192704da0a93426a09ca88a5a734e89d8a601383e14c4e82f8390211a82f000008230320549b53426a09ca88a5a10590b41382734e89d8a628404701c09c1f, 0x8822e664280996070e6ccd28e0bcb78c204e56821ba30140023e4784420bc000460541485c09d99002a6580a00000809c1f45d33667cd105e1e4230324e09b4152684d41395114b4e69d13b14c4209dd420230168d948c48, 0x9880a936a684d41395114b420b216803208c0284e9470680715ea801730ae2124985c964184a47e213005000004028230320549b53426a09ca88a5a10590b41382734e89d8a627750808e0381383e8b805a365231220a445, 0x4e09a01aa6a8843d019000004028c826a4d04693da224f8a9d3f2774fe9d14194d5ccb4011c0702707d1700b46c0940d07904e18c0c1e128e1b15e82f00000a2180414a04ddf175066f881380000408e0381383e8b805a36, 0xf204e0fa2e988641352680c4a9143016008a462442a82897c488a86123301922f94a0d4001170e60c80000202707d1700b46d09a1f81a05e270bf2c00a0a00600eb1f60c8c826a4d03cc1a82f0004d828a6b06a0001526d, 0x94b0ac548cc0b68c02b01e0000a9342844e02844f4a50140000101305ea1a0fa2e9880581180a80e888c827c4d4a9d3427e0c49ddae2e60f20d60902200ca01a9abd39c6181088f304018000024449f153a7e4ee9fd3a283, 0x2c01052a9105ea180309c03c888c827c5489a953a684fc1893bb5c6126393f8790650483727494b0a9418911503311785b1100180000200c2700982f50d07d174c402c01052a910549a13504e014d718498e0921e40f0b9, 0x460005a8ae0440000102a4da9a13504e54452d082c85a09c139a744ec53009c1f45d310050060210994301614a12119a5906101e52037098d4da68b96130ace6bf107e16d1805603c001880104d00400000202707d174c4, 0x46c2941526d4e00293426a508139512732969d10827659007a6b09c9aec24c70490bc0845cca59470ae210ba4b20c09f8e22c8d7c6482204713c2da300ac078004a55a0b3c272a2296735f896857b21581ab4024de5d4115, 0x168d81130931c0ca0902b9490aa208ec4b2384b182385d06c418680440002893663e08c0001e4446413e2a74fc9dd732d053a9a93427d0260180842650cd352f83685701cb3822000008098060210994341f45d3100b00b, 0x9aec24c705e06504a5242a8828d43a0e127c58e6db5f0562b417bc791aad00300094a270779679b92195eab46060bc811147500bc000d47060bc000b31900ac0000202707d174c403c641352680c49ed0900602109943016, 0x4d4d55340594f6078000c498e0a936a684d4a1027059544d54a59c2421041641b603c0000101383e2940222e0173111b01600c0421328603c888c827c5489a93eaa74d09f96e2124f61893ba7f5cc9d16828353a08a6b09c, 0x5403e6b4d70bd1ca3a0c465c1e0078000040a936a684d41395114b420b216801303ca180307628f07c1a04a01e8f519c7303306d4f2bd038fb4078000040183b01328f31e064268871103cac09aea002f474188078c812f, 0x380700025b1f40700025d2c20640000202707c0300737c4a83b4c703ca1807a223209f15226a54e9a13f27b0280a13bcd69af0aa07a7f0bc4bd3a4720f6a0c620590dc1e1ac86f0f22a0488ab01e0000101303ca1803076, 0x5489a953a684fcb700a0284ee40a6b4d785503d730230bc2a097ad05ad1c8070c400c0000736d01c0020f82a4da9c13426a09ca89398122960893a0234209d823a77298f31d7a590240004d83a044000941a140207800131, 0x4780525a819001242472470280000122e46b21009000004a442128e51e15c078004f6a113400e00000809c1f00d31c0387680a020d612a37c03c082b40620f00cc2601ade50981c1ccea1ca96f2dceec0f083024888c827c, 0x5183908082d2eadcc00800250adc110000049b4152684d41395114b42001052806072b8c1484303c0000102a4d09a8020a552204c5007f04cec80597545cf6a1c1b80883440e0000040180780414a04d268390250c91b0af, 0x8860a8020a500c04d1e8398368ce1c4320888d857a3a43b2d010a461a323cba84251eef40e00000510c1526d4d09a8272a22968414dae84e09cd3a2762989dd488060260700f23d80e934d1ae20aea3a4810f044e8c21801, 0x2070500e7398a547201f6105d4761a3072b883485747a43e0883b0441adac8c489876de33eb3063f9c3497002000014434da0a93426a09c9cd5100414aa440301c80e934d1ae258215cbaa8e92073087be107607000002, 0x98933641c9893496527ca40180000300f5180a80cc8f52c9c136a684d41395114b4e69d13b14c0260040fa860020000126d0549a13504e54452c1c2844e0841642d059e0314dae84e69d13b14c00c03d4600414aa4409c43, 0x401807a8c0260a936a684d4139512732968416401991e1a54b0019ac2726bb080bca1a2503d0190e00e04436c5dd0ec3b042341ac3411f2004000138701110e8d10420700000245c0320c81c01800265cc80380000122e, 0x54e9f93b9904d49a08d27b4fe9d14194d5228f65f3ab10e04c31ae654801019bda08a405f9059812b800f4388749e0478d103c0000126845c8ce620160c521251b583a80780000291f06e03a338648d857a3a48d2d00e000, 0x5ccb413526800c03d460130c609c0f48f8368ce1923615e8e9234b403c0000100647ab8c00a224f8a9d3f2774fe9d1418130c6641352682349eca6ae65232f926bab03c5e07638f03c0000100601ea3126c9052a0051127c, 0x2a0000101e002641352682349ed1127c54e9f93ba7f4e8a0ca6ae65a001807a8c52204e5f24d920a54ba06c0300541381b0c8d482bc3203e8d857a3a23afa80a8003427c40f80000510c00a224f8a9d3f2774fe9d141990, 0x2536e2598f07b1280080000404a1923615e8f00a4b5024000010013209a93411a4f68893e2a74fc9dd3fa74506535732d000c03d462910260725f24d02b241432952e81b1a6a5f05806e2405702e32df51ab3e007c4bcb7, 0x2420068000023540300088711402004000004073670080000980600331e0284251ca3c068010000380300f0020114648f29c0040000100c03d4624d0332401514a3209f4020000040180780414a04c008159ad35c2f040, 0x9ca893994b4e8841642d059e05e1300a0f20680c4d877e0640dc078232920e230098af5ac30f6827342d8a2014000012350360000105e032000070012aa0600000e0020800b8000048d80a8000048b80a00000236409800, 0xa00c0480400c0340982e5e707c0a00b9880580a80a4446413e2a44d49f5538174fc0693b8454feb993a2d077c0640dcd89466dc4787501400001233036000048050060101741f02802c0acc402c04c0682a4da9c13426a, 0x97c9fdd5a74016a0c0300001c02c058002500440580001535916c1f02802c0a8164446413e27d54e05d3f42687e9dd732d053a00615c4248e028000012a80040002a4da9c1340174d406827018544b3ca5ad0420b200b000, 0x4da9c1340174d41395114b420b21682cf03002e47c4a52c1a41e80c8710e8220cf09ec3c0580000c8b40500f00a00d2683902402c0000a01ea30028030120100300d0260b9c781c49a0481c82a234888c814b4f89f53f277, 0x4faa9d340174fcff8014910160080000e29c02c0000204a0080000500c0340181356a0241702a4e09a00bad784ca300500000a00c0500f00d35916cd703202c200129b712cc783d894018000069ad35c0ca2d01403d4602a, 0x535916cd7032028c827d02e02407a8c08052a4800200000916cd600c0a936a700149a00ba6a09ca88a5a10590b416781801203d464220160280000245a01808426012000030050060240200d0260b95a80a4446413e26a, 0x1c120070000294780a00002947009000028210080000180480800c0000400a48a020000020070140500000401c0400800000803807000016190090000160f8060000111680500000c0200400000a6380300000c02806]
private def sub_c_0_5 : List Nat := [0x3505a2c5022000c880f01e000288b509603c000060160300680000b0980600001002c0580000a05c0580001002c040000149f405800320024050001683513a80900001d380080006413526800e0000300801202803806, 0x51c80a00002800a3a0150000500c81400001008cd7028000024d602200007a74022050078000269d80a00002604c001a140404c00011026050088000280540a0001141040a8004201353f0140000493e01300088804812, 0x2c01c0b81a2980140880500006c088110000440c011000b3d6829d0360000281d00a00007019616068000150283100c8000280540700e0000382c80e00005d510170001393526802e0000399200e0000a81465c05800014, 0xc014100040000b00400800003814802010000040020040000e0324980700001e0280500002202805000026028092e601400026a7e0260016829d0220000991a01e0000380202a4bc0480001201c0000801e02c06079, 0x680100c0400080000c004008000160200607900a0240500e00201001001]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 2099 87 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
