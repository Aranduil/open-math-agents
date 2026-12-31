import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 183072) = true := by decide
private def ptags_0 : List Nat := [0x7404b0007104b0005904b0001d04b, 0x6614b0002e14b0001e14b0007114b, 0x3c0630001d0630000f0630007414b, 0x3c163000740630006c0630005c063, 0x7c563000781630006c1630005c163, 0x1c00f18b1002718b1805a08b0007c663, 0x4947101802b38b1c00f28b0c02b28b, 0x4da710005d871000598710005d6710, 0x49e710005dc7100049c710005da710, 0x5e2710005e071000520710004a0710, 0x5e67100056671000526710005a4710, 0x49681000494810005aa71000568710, 0x4dc8100049c810005d881000498810, 0x520810004e0810004a08100049e810, 0x56681000526810005a4810005e2810, 0x494910005aa81000568810005e6810, 0x59691000556910004d6910005d4910, 0x59c9100049c910005d8910005d6910, 0x4a0910005de9100059e9100049e910, 0x526910005a4910005e291000520910, 0x5aa91000568910005e691000566910, 0x5a4b10005e6a1000526a10005a4a10, 0x49cc100051ac10005e6b1000526b10, 0x526c10005a4c10005dcc100051cc10, 0x5a4d100059ed10004ded10005aac10, 0x5a4e10004a0e10005e6d1000526d10, 0x4e0f10004a0f10005e6e1000526e10, 0x5e6f1000526f10005a4f10005a0f10, 0x569010005e701000527010005a5010, 0x496618005946180051461800569310, 0x4586180059661800516618004d6618, 0x45c6180051a6180045a61800518618, 0x49e6180045e6180051c6180049c618, 0x5a4618005e261800460618004de618, 0x568618005e66180056661800526618, 0x4968180045681800494818005aa618, 0x49881800458818005d681800516818, 0x55c8180049c8180045c8180045a818, 0x560818004608180049e8180045e818, 0x56681800526818005a4818005e2818, 0x514918005aa81800568818005e6818, 0x556918005169180049691800456918, 0x45a9180045891800398918005d6918, 0x59e9180045e9180059c9180045c918, 0x526918005a4918005e291800460918, 0x5aa91800568918005e691800566918, 0x5a4a1800596a1800516a1800496a18, 0x5a4b18005aaa1800568a1800566a18, 0x45cc180045ac18005aab18005e6b18, 0x5aac18005e6c18005a4c180055cc18, 0x5aad18005a4d180049ed180045ed18, 0x5aae1800566e18005a4e1800460e18, 0x566f18005a4f18004a0f1800460f18, 0x567018005a5018005aaf18005e6f18, 0x569318005ab01800569018005e7018, 0x496520004565200049452000454520, 0x45a52000458520005d652000516520, 0x55c5200049c5200045c5200049a520, 0x4a0520004605200045e520005dc520, 0x526520005a4520005e252000560520, 0x5aa52000568520005e652000566520, 0x516720004967200045672000454720, 0x49872000458720005d672000596720, 0x49c7200045c7200049a7200045a720, 0x4607200051e7200049e7200045e720, 0x5a4720005e2720005a072000520720, 0x568720005e67200056672000526720, 0x4569200049492000454920005aa720, 0x59692000516920004d692000496920, 0x59a9200045a9200049892000458920, 0x5e2920004609200045e9200045c920, 0x5e69200056692000526920005a4920, 0x496a2000456a20005aa92000568920, 0x526a20005a4a20005e2a20005d6a20, 0x5a4b20005e2b20005aaa2000568a20, 0x45ac20005aab20005e6b2000526b20, 0x568c20005a4c20005e2c200045cc20, 0x5e2d200051ed200045ed20005aac20, 0x460e20005aad2000568d20005a4d20, 0x5aae2000568e20005a4e20005e2e20, 0x5a4f20005e2f20005a0f2000460f20, 0x5e3020005aaf2000568f2000566f20, 0x5ab0200056902000567020005a5020, 0x496628004566280051462800569320, 0x45a6280051862800458628005d6628, 0x4606280045e6280045c628004da628, 0x526628005a4628005e2628005a0628, 0x5aa62800568628005e662800566628, 0x516828004d68280049682800456828, 0x49a8280045a8280049882800458828, 0x55c8280049c8280045c8280055a828, 0x5e282800560828004608280045e828, 0x5e68280056682800526828005a4828, 0x4d6a2800496a28005aa82800568828, 0x5e2b2800526a28005a4a28005e2a28, 0x45ac28005aab2800526b28005a4b28, 0x526c28005a4c28005e2c280045cc28, 0x5e2d280059ed280045ed2800568c28, 0x460e28005aad2800526d28005a4d28, 0x5aae2800526e28005a4e28005e2e28, 0x5a4f28005e2f28005a0f2800460f28, 0x5a5028005e3028005aaf2800526f28, 0x569328005ab0280056902800527028, 0x596730004967300051473000494730, 0x5987300051873000458730005d6730, 0x45c730005da7300051a7300045a730, 0x4607300045e7300051c7300049c730, 0x5a4730005e2730005a073000520730, 0x568730005e67300056673000526730, 0x5a4a30005e2a30005d6a3000496a30, 0x526b30005a4b30005e2b30005e6a30, 0x59ac300051ac300045ac30005e6b30, 0x45ed30005a4c30005e2c300045cc30, 0x5e6d3000526d30005a4d30005e2d30, 0x460f30005a4e30005e2e3000460e30, 0x5a5030005e3030005a4f30005e2f30, 0x5e2b38005a4a38005e2a3800569330, 0x5aab3800568b38005e6b38005a4b38, 0x5a4c38005e2c380045cc380045ac38, 0x5e2d380059ed380045ed38005e6c38, 0x460e38005e6d3800566d38005a4d38, 0x566e38005a4e38005e2e38004a0e38, 0x5a0f38004a0f3800460f3800568e38, 0x5e6f3800566f38005a4f38005e2f38, 0x567038005a5038005e303800568f38, 0x496a4000456a4000569338005ab038, 0x5e2b40005e6a40005a4a40005e2a40, 0x49ac400045ac40005e6b40005a4b40, 0x5e6c40005a4c40005e2c400045cc40, 0x5e2d400049ed400045ed4000568c40, 0x5e2e4000460e4000526d40005a4d40, 0x460f4000568e4000566e40005a4e40, 0x568f40005e6f40005a4f40005e2f40, 0x569340005e7040005a5040005e3040, 0x5a4a48005e2a48005d6a4800496a48, 0x566b48005a4b48005e2b48005aaa48, 0x59cc480045cc480045ac48005e6b48, 0x45ed4800566c48005a4c48005e2c48, 0x5e6d4800566d48005a4d48005e2d48, 0x566e48005a4e48005e2e4800460e48, 0x5a5048005e3048005e2f4800460f48, 0x5a4b50005e2b5000569348005ab048, 0x568b50005e6b5000566b5000526b50, 0x5e2d600056935800569350005aab50, 0x5e6d6000566d6000526d60005a4d60, 0x5a4e60005e2e60005aad6000568d60, 0x568e60005e6e6000566e6000526e60, 0x5a4f68005e2f6800569360005aae60, 0x568f68005e6f6800566f6800526f68, 0x5a5070005e307000569368005aaf68, 0x569070005e70700056707000527070, 0x5a5078005e307800569370005ab070, 0x569078005e70780056707800527078, 0x89062010056938000569378005ab078, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0x9c462010b9462010b1462010a946201, 0xbd062010b4462010ac462010a446201, 0xa988201099882010bd862010bd46201, 0xbd482010bd082010b9882010b188201, 0xac4a2010a44a20109c4a2010bd88201, 0xbd4a2010bd0a2010b4ca2010b44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0xbd8c2010bd4c2010bd0c2010b44c201, 0xb4e22010aca22010a4a220109ca2201, 0xbc883010a48830109c883010b522201, 0x99ca3010bd883010bd483010bd08301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b4ca3010bc8a30109c8a301, 0x9c8e3010b44e3010bd8a3010bd4a301, 0xbd4e3010bd0e3010b50e3010bc8e301, 0xaca23010a4a230109ca23010bd8e301, 0xbd643010bd243010b5223010b4e2301, 0xa20c40109a0c4010920c4010bda8301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd0c4010bc8c4010ac8c4010a48c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd104010b5104010b4d04010ac90401, 0xbd644010bd244010bd904010bd50401, 0xa24e50109a4e5010924e5010bda8401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010bd0e5010b4ce5010bc8e501, 0xbc925010ac925010b4525010bd8e501, 0xbd525010bd125010b5125010b4d2501, 0xaca25010a4a250109ca25010bd92501, 0xbd645010bd245010b5225010b4e2501, 0xa25060109a50601092506010bda8501, 0xac506010ba506010b2506010aa50601, 0xac906010a49060109c906010b450601, 0xbd506010bd106010b5106010b4d0601, 0x9c926010b4526010ac526010a452601, 0xb5126010b4d26010bc926010ac92601, 0x9ca26010bd926010bd526010bd12601, 0xb5226010b4e26010aca26010a4a2601, 0x8a507010bda86010bd646010bd24601, 0xb2507010aa507010a25070109a50701, 0xac9070109c9070109c507010ba50701, 0xbd507010bd107010b5107010b4d0701, 0xb4d27010bc927010ac927010bd90701, 0xbd927010bd527010bd127010b512701, 0xb4e27010aca27010a4a270109ca2701, 0xbda87010bd647010bd247010b522701, 0xb4d28010ac928010b4528010ac52801, 0xbd928010bd528010bd128010b512801, 0xb4e28010aca28010a4a280109ca2801, 0xbda88010bd648010bd248010b522801, 0xb4e29010aca29010a4a290109ca2901, 0xbda89010bd649010bd249010b522901, 0x7a883110728831106a8831106288311, 0x82c8311072c8311062c831108288311, 0x7b88311073483110830831107b08311, 0x7a8a3110728a31106a8a3110628a311, 0x72ca31106aca311062ca3110828a311, 0x830a31107b0a311082ca31107aca311, 0x831431107b8a3110834a3110734a311, 0x8b54311083543110735431108b14311, 0x8bd83110b3963110835631107b94311, 0x628c4110bbdc31108b9a31108c18311, 0x828c41107a8c4110728c41106a8c411, 0x7acc411072cc41106acc411062cc411, 0x7b144110734c41107b0c411082cc411, 0xb35641109b1641109b1441108314411, 0xab945110b3d64110abd64110b396411, 0x7b165110b4145110ac145110abd4511, 0x7b965110b3565110ab565110b316511, 0xb3d65110abd65110b3965110ab96511, 0xabd85110b4165110ac1651109c16511, 0x7b146110ac5a5110ab9a5110ac18511, 0xab1661108b166110831661107b16611, 0x7b966110ab566110835661107356611, 0x7b144190ab9a61108c186110ab96611, 0x9c144190bb9441907b9441908354419, 0x73564190bb164190831641907b16419, 0xbc184190bbd841907b9641908356419, 0x628e5190bbdc4190bc1a4190bb9a419, 0x62ce5190828e5190728e51906a8e519, 0x82ce51907ace519072ce51906ace519, 0x7b8e5190834e5190734e51907b0e519, 0x8354519073545190831451907b14519, 0x8356519073565190831651907b16519, 0xbbd85190bc165190bbd651907b96519, 0xbbdc5190bc1a5190bb9a5190bc18519, 0x9bd471909b947190835471908314719, 0x7b967190735671907b1671909c14719, 0x6a906210bb9a7190a4187190bbd8719, 0x6ad0621062d06210829062107290621, 0x7b10621082d062107ad0621072d0621, 0x7b90621083506210735062108310621, 0x9b54621083546210735462108314621, 0x73566210831662107b1662107b94621, 0xbb9a6210bbd862107b9662108356621, 0xab5482107b148210bbdc6210bc1a621, 0x831682107b1682109c1482107b94821, 0x7b968210b3568210835682107356821, 0xbc188210bbd88210b3968210ab96821, 0x62927290bbdc82109bdc8210bb9a821, 0x62d2729082927290729272906a92729, 0x82d272907ad2729072d272906ad2729, 0x7b92729073527290831272907b12729, 0xa414729073547290831472907b14729, 0x7b9672909b167290831672907b16729, 0x73549290831492907b149290b3d6729, 0x73569290831692907b1692908354929, 0xb3d69290b39692907b9692908356929, 0xbbdc9290bc189290b4169290ac16929, 0x62d28310829283106a9283106292831, 0x82d283107ad2831072d283106ad2831, 0x8352831073528310831283107b12831, 0xb316831083168310835483107b92831, 0xb39683107b968310835683107356831, 0x7b9493107354931083149310b39a831, 0x73569310831693107b1693109b94931, 0xab969310a39693107b9693108356931, 0xac169310a41693109c169310a3d6931, 0x6a928390a3dc9310ac1a93109b9a931, 0x6ad2839062d283907a9283907292839, 0x7b12839082d283907ad2839072d2839, 0x7b92839083528390735283908312839, 0x8354839073548390831483907b14839, 0xab168390831683907b1683907b94839, 0x7b9683908356839073568390b316839, 0x9b549390a39a8390b3d68390b396839, 0xbb9a9390bc1893907b9693907356939, 0x7354941083149410bbdc93909bdc939, 0x7b1694107b949410b35494108354941, 0xb356941083569410735694108316941, 0xb41694109c169410b39694107b96941, 0x529020004a9020003a9020bbdc941, 0x3b1020006a902000629020005a902, 0x631020005b102000531020004b102, 0x5b902000539020004b9020006b102, 0x6e1020006d1020006490200063902, 0x621820005a182000521820004a182, 0x5b182000531820004b1820006a182, 0x539820004b9820006b18200063182, 0x6518200064982000639820005b982, 0x4aa020006e1820006d9820006d182, 0x6aa0200062a020005aa0200052a02, 0x64a020005ba0200053a020004ba02, 0x6e2020006da020006d20200065202, 0x6da820006d2820006528200064a82, 0x6d3020006530200064b020006e282, 0x5c382000543820004c3820006e302, 0x3a90a0006e5020006538200064b82, 0x5a90a0005290a0004a90a0004290a, 0x4310a0003b10a0006a90a0006290a, 0x6310a0005b10a0005310a0004b10a, 0x6390a0005b90a0005390a0006b10a, 0x6d90a0006490a0005c10a0004c10a, 0x4a18a0004218a0003a18a0006e10a, 0x6a18a0006218a0005a18a0005218a, 0x5b18a0005318a0004b18a0004318a, 0x5c18a0004c18a0006b18a0006318a, 0x6d18a0006518a0006498a0006c18a, 0x4aa0a00042a0a0006e18a0006d98a, 0x4c20a0006aa0a00062a0a0005aa0a, 0x64a0a0006c20a0005c20a0005420a, 0x4c28a0006e20a0006da0a0006d20a, 0x6d28a0006528a00064a8a0006c28a, 0x5430a0004c30a0006e28a0006da8a, 0x6db0a0006d30a00064b0a0006c30a, 0x5c38a0005438a0004c38a0006e30a, 0x6dc0a0006d40a0006538a00064b8a, 0x63a920005ba920004ba920006e50a, 0x652920006c2920005c29200054292, 0x4bb120006e2920006da920006d292, 0x5c31200063b120005bb1200053b12, 0x6e3120006db120006d3120006c312, 0x64b920005c392000543920004c392, 0x6e5120006dc120006d41200065392, 0x5421a0004c21a00063a1a0004ba1a, 0x6521a00064a1a0006c21a0005c21a, 0x53b1a0006e21a0006da1a0006d21a, 0x5c31a0004c31a00063b1a0005bb1a, 0x6d31a0006531a00064b1a0006c31a, 0x5439a0004c39a0006e31a0006db1a, 0x6d41a0006539a00064b9a0005c39a, 0x542a20004c2a20006e51a0006dc1a, 0x652a200064aa20006c2a20005c2a2, 0x4c3a20006e2a20006daa20006d2a2, 0x653a200064ba20005c3a2000543a2, 0x4c3aa0006e5220006dc220006d422, 0x653aa00064baa0005c3aa000543aa, 0x4c3b20006e52a0006dc2a0006d42a, 0x6dc320006d4320005c3b2000543b2, 0x240000000c000000040006e532, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x174000001640000014c00000144, 0x1ac000001a4000001940000017c, 0x1f4000001dc000001d4000001c4, 0x2540000024c0000023400000204, 0x56c000005640000055400000334, 0x59c000005940000058400000574, 0x5e4000005d4000005bc000005a4, 0x61c00000604000005fc000005ec, 0x7740000067c000006740000062c, 0x7ac000007a40000079400000784, 0x9940000089c00000894000007bc, 0x9c4000009b4000009ac000009a4, 0x9fc000009f4000009e4000009cc, 0xa4400000a2c00000a1c00000a0c, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xbec00000be400000bd400000bcc, 0xc2c00000c1c00000c1400000c04, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe2400000e0c00000e0400000df4, 0xe6400000e5c00000e4c00000e3c, 0xefc00000ef400000e7c00000e6c, 0x10140000100400000ffc00000ff4, 0x1054000010440000102c0000101c, 0x107c00001074000010640000105c, 0x10a4000010940000108c00001084, 0x110c00001104000010b4000010ac, 0x113c0000112c0000112400001114, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x11c4000011bc000011b4000011a4, 0x1214000011f4000011e4000011cc, 0x123c00001234000012240000121c, 0x127c000012640000124c00001244, 0x1324000012bc000012b40000129c, 0x13740000135c000013440000132c, 0x143c000014340000139c0000138c, 0x1494000014840000146c00001454, 0x155c000015540000154c00001544, 0x1594000015840000157c00001564, 0x15bc000015b4000015ac000015a4, 0x15f4000015e4000015dc000015c4, 0x16540000161c0000160c00001604, 0x16740000166c000016640000165c, 0x16dc000016bc000016a40000168c, 0x17840000176c00001764000016e4, 0x17dc000017cc000017b40000179c, 0x18ac000018940000187c00001874, 0x18e4000018dc000018d4000018c4, 0x19940000198c00001984000018ec, 0x19b4000019ac000019a40000199c, 0x19ec000019e4000019d4000019bc, 0x1a0c00001a04000019fc000019f4, 0x1a4400001a3400001a1c00001a14, 0x1ab400001aac00001aa400001a9c, 0x1af400001ae400001acc00001abc, 0x1b2c00001b2400001b1400001afc, 0x1ff400001fec00001b5400001b44, 0x204c000020340000201c0000200c, 0x20940000207c0000207400002064, 0x242400002314000020bc000020b4, 0x2454000024440000243c0000242c, 0x2484000024740000246c0000245c]
private def c_0_0 : List Nat := [0x8fd1f800676a7f5000053fa815052b53f0018ca91e7200179f0ae3ac7b8ef1e5230014873a5220014869152349d4840064297941f39d080019ca8350700141a83d0847f418004bbce32f0006709752ec004ba9772f11f4ba, 0xceb8fb1fd40c839de5d4ba0012eb38679cf1506eae080192e80000cbfd8030080c0011faa0e799752e800673ced9e40067447136e70a58cec0024a4994b19d00025048320a62a38ce6002ee678bb776aeadd7bb350400615, 0x500e427311050002e35a0b0d59883d855a7804002682396140026820e41c002681dd59800566b0a9a134000bf92eaff4e299a90300000a815063f2574bf3beff000c65212a0800bab82005d400012f283d08a457f31ce72, 0xaec00134575aea0033ce7acf200014574cf40033c6790000a2b9e780000a33ae77000a514a8754ec9dd46a8c11b9d4000284df8040002852b66000028528a543a839001804140280015cacc0284dc9f84382800171adbda0, 0x644a4d580005240a549800050a4549000522a494987552200190b236447d95780055cabd580dc55c0033c67ad000033ee7ecfe00134568cfc00134567cfa00014587cf800134588b1000134577aee002bad76cf600134576, 0x51a13428004d0a51572774df9d47715a4fcaec1e970662cd04f684001a0abc6830016233e569cffa033baa7aed5df4100055cabf4129354ea9c00578560c8b409b1648c8549e82000c2182888d0200183b04110c8800325, 0x2b55e0d7ad316cbac50e8b4eaa544fb3866c0eb46000050a483aa94d14cdd8c03a05cc67458000501d54a03f07cce345000116568d7aeb5a62db448002b46bd506880000a13ba770000a14a687000a05402885123d343000, 0x111a38000284eda2400680aed5debc688d135ceba0000509beb9d74aed5dd570a157622f46ab26455e3461af4ec2819bac96302796531921b5cc002920502846e09f4ecce19b68c0759d746800050a4845a6fae75d2bb577, 0x55a40003396782cf488004d0ba1440ef0a4b308e3396782cf480004d0b4c7a2e8510b607785221aca0fb10c638b2c910b3238ced8e000073a253baaed0eb353ee8e11a9f0a6e8f13c28d7a68f000b196503dd1e00136a7d, 0xd1fa4174ad9d25a4c15108d28b334800064cca0869085b0b2c79e94000c9d931f6d260014e30d2e40f59c33613da48002685a61d58e6900a01494011c674cf459e900009a03aad3639a434891c5983bd6aae7210671942cf, 0xd220001ce91af68db4c329079a4400292662cd01d698000ce99e8b367400014274d2e0034ab3cd2cab93be914ee0014904fd2c0019db396748db4a800acc41ec2ad3d240001ce86b31a1d576804ef5d2bb577af06bd69852, 0xd21a2153b2900159994d696759fd57680cef5dabbaa720fa4969e954efa585b2fb5622215380060cc15821d1674002b308755da02bb577af041f495795a7a553bd7a16d5ef4bab1d22ce859e8946cca851b296520019d691, 0xb7a000145b2b64002dddbcb76001345bcb78001345bbb76001345bdb42000145a1ad000186685ace0033ee7ead2c31860000503b8ad30c0009a2b3d681dd5a95dd6c2e15bae0dc561970ee20ee0018073ce7baefa0f3be85, 0x2c056d855c40005c4bb5c34fa580adaf4b86000bb1711de3d162dc30016bd515af000a4ad75ae0009a2d65ac0000a2d55aa0009a2d2da50000a2dc5b80019feb4db2b8b6ceded85b86bbee089db7a000145c1b82001345c4, 0xb4a0f4165a661b6a0285aa602d02d5dacb5d6bf48e9b4e2b8136ab52442313e5be0009cd38e995c1a685c30d6801434d8000760f59c3362e3a68002a554cb81708b8d320001cdc3b8ba44005c44fac2d7a8f43a29f2e2800, 0x5b0b4cfb02b0a4ca1932715276634d2eb3649f08510d4fa9b56315b1465c57a69e001a1ee2691521a6b48800af1722bbe80aeda7400028b8fa7000567073a1f49585ad0abebc5be5deb4ebbda1aed6ef405bab7b68edc273, 0x666cdc5089d55d9e300a755639eb4fd766815dec2a7e3669d191578cf0000142ae4e8ac5911af4fcaef502740001481eaebd4000168a9e16fa7c000284ea9d4000395d6cb0d997107ea393f31436241d49b2551c0017402c, 0x5d67474f0002be58185e780000e743e91510a3b4d05261ac10002e8d3ca21398390561d568ad80a81459e28e0799e33d6a15dcc8f5115b4fc6ccd7b0451c00191b2720fa8800292d43a8400029074c43508005240eb3d000, 0x59ab2c77e8e00159c1ce87b7da734e9075a6a81822e85ceb573c30a51e9f0290f44efa3b3fea3d496f80056aad9a90002e85cfa78ce2a1d46000ce56e13abbd5d8b216c41f4ab3c59fa5b43d98054ca18b9b02ea0ed85af8, 0xacf6f980b04000c05742e7cf0b047a0f359ac040027ed0eaec1e839d22c134727151da8d86ea50a03c180ea62b8c040027b56e0f7530005d2b7f4d05061ba940029c59fa8c500b50a40f597ea3000c354e0b55c014b51800, 0xd2641ee980007a276dbd6e5a6c4816312000274595b7ba974edb80055da0353d764ef5df49578d5000029050d23a9c0034067c2cf48800acc0f41daef5eece2c2852d38cf34e90762e0a96799c4e2b605c0a3368bb6df000, 0xb576ab558004d16d6da8005400b186852d4fa6d59ab43383714e6aa00159974e87b300e544a72b7d9ff525bd62441d77ad90a4c3575dd30557518b9b04fac2ce8af84f85d754b17000b656c10dd52001853093a3750002af, 0xb4d50585d2ba599e12016c9ab54000af15e74957ad2b5ef4b698b7cca90c67a666ca8003356659eadf000accba743d98072a25395bed50c5d506aa20faad8b800acd5a2d92afb7b68ed9db4b5f696dadaeb4d6dad65a8, 0xd01ab7575bd20fa4969ad9d2aa4f4b6a26780b8290b6511abd8b8005d2b64ce293539a4f578004e6a808382c55ec9149eae00159b54107b64abd585bdb66a4d53585648b4885e964f6cfcd88b8d58ad356800616c24446ac, 0x1dda3c003175769fb43d9807359d3903d5d23b95768fd4fab186b125d6744152c1d283b8002eb61a6cc1627e6240013f2bb07b9ff523121ddaab53aa21dc0001426ecfb9fab48ee576a801e82c61a3b80056662ecaabbd76, 0xd5a0015aa9b1b8cc94d684d28001532a51e9a10000284dfa10b82e46640014969813ecd59903a5c80015d9705c6b9f3c2c11e83cd66ae3000b89741705c6001712e35c86717100005167acf000b318073bb29d1eca400304, 0x6679e95da7e07ac3157697d5b5cd996ac533ac7591d1d4c5354d08d5dda585c2dbd62001852c15da221612ee245ac8006b0d62b094e8f4cf0b0758800d59ac1612ee1e8b054d1b4170c3f58800110581856b0000ac450e94, 0xd63adc002bb4fc5c358e98d6c0f758800d1caed8617055da5f4c5beae7ab50c6b5d58cccade7a584bb877acc29a4893daed3a3ad8002bb4fd7515fea61dfad35a80059ab08a6ac1d67ad00029b534237598005c7a62df218, 0xd78c814982ed45af4006960a8cff5e000cf9622c4ebb5c5a56c62dad2c56d7dada001a556d6965b40001458bd7600134589b120019d2e2d70a335c95b610c1ce8eba000b957319cd720001428c51800014284d70002b3567, 0xd34a400002850bb08005c4d80b0b608001de3d1666c0000ceacf6b7c03aeacfebed80aec4eeb7000ceacf039d7dac571601cf856f3fd9fb10b0ab58efadbafeb7d70d80002b8a98d7e0001cd66cf8b6ac46bdd7c00083d85, 0xd889ec8590959ab2c77ec40006ccd8b0961656f620005c5b075c68e5769f94860107ba604eeb52b6c2d610ef598537532c33a39e828aee61a15015ad1d8600029051d78bb57703f0a200171687b300e7616b8b8970d485c5, 0x53a478782eb4e02848f0005a2a784608d564ad45933d6788db638003666bf62ec60000a1456c5000b442a29e6205c41fb3366ec958e907d3e14d552754d627490ab3572b3046b051de6bd612aa000c88e8b0860a22182800, 0x5dac7400028505b24002c2583b1f64000604c0c916c7000c2d841af64a000172aa64600192b243ecaa8006c4d0eb442a2aa526c8f516c623c3bd5f95b5dc5c41fb1423c00166a9e576b08adb0a612234e8ec7118ad53db40, 0x5e4ccc5089dd2e47800107d2c1534ab3f5f82c85b2744e800343b2320fb195d82ed88afd65acc2b642992ea64d46c844ec853a57364b1d0a8bb41fb1607c8613ae98cfb9fadbd69ad4aceb6571adf5c18e800620c741f921, 0x680cfb4b56a001a0b5baa020e9cd9d2e2d75b0cade8ed8247b64ec56169d0e8b1d582535918005389a8ae075506c7400028506a0c000892b8a913a000d0e4781732320fb195db1d1deb08adb0a3649ec856b34e8c40b883f, 0x14006400019d80b3168eccd9ac580c800596b30866cd000a4b65ecc0000a486b1ad96001340190320015caed1e62d552eca000c1559ab411823584571000ac94d8dc535a12b6000d62aed3f03dd30b8f60a8e61a14970236, 0x6460035be826749cd501076475a73faaecef5ab62e97ad95c444019518b05612ce1e8b8c8f2f1000a31782f107eb3800569cff9dd5733ad02c14440894e8a313aaa4532b3f6503f07cae9776960a8065742ce1e8a4d4d315, 0xd2fb48002f1d6ea43686d1001806cf59f13aceb3e5885c4b68596cf2b6b95732e1339af35c6d0000c4592b073a2a335e2eecf40fd9becf000bc75be8267441d69d85d2ac8eb4e7f55d9dd3be9616cbed58888d9c001482da, 0x4f0000141702e8a0941000050a2d45800674b8b616b72b7adc0002851badc0033ad6ebc76727e577b46b4e7fcefb4ab5698d8ba5d7195bd82c2ce8a8cd90b045b6d361a479788005d0b6017328219b35668efda60001ed73, 0x5040035e34067456f473075dc7441fab95da487610005b4b8b5c95f2b6a0b476c01e6ae95c83f5040033e588c0241ec2b11d782759027850400188a93d45a4d8d82ed2dae177340cf45d999b135045d01ea9c59e1405a278, 0x11a28d76ed1000bc5732e5616c1cae6ce001ae5732e5d74a0b616c551657361000d78d016905305cb4761000cf96235bb3a5b5aeb5ee01b3d67c3aa83516a09716bc681b0972ad25260b993ad1d3e8d935b122420f0ba2c9, 0xda81408fb4067cbb4598a2567b500030d6584285c31fda8000468b85dac09856d1da6ceec28b24fcaed5984e0a40f45129161acd0162a05525c014ae262c56cfb2e55ccb44ce6d300047427ac65220f2e304e51fb4c000b8, 0xb8b61ec4589b169f546af51e9b02c61af2bc9f136585114a70151b263caad8f8b760c0014a2950eab8942285b8b61ec4589b16580adb064f9630d78f44dab187894d58eb36c2ed4568ab0852cf0a0d019f0b31e20003aa7c, 0xb9041c1531964c6c02700011a2e176b02da3b4c275c6676a548e87558ca3d0c03d670138005851649f95d84e0a40f5868f16680b0b82a009c002c3d8850aa514a875508b8ae28f151ac18d7aa01e20014a2950eab8942285, 0x167acfabb13abc59d57109cb0427000110ad154a935a4150276d15a2c548504e0002e046b0209c9a86e2b316c2c99cdc6522a502784e0002345c2ed604c2b6884e4d2a586e0a0566cd05b0b213ac359cdc6b8eaec27a95, 0x582a4586aa80a4a4d3531560428d48800572bb48fb020009f81626a4e05348519c580b44ae11f5d6a44002b35682344630b51a0035668135ea10003120a49a40059eb3eaec4eaf109ca6d4f91d05cc9c270001de4214f91d, 0x5649d44430559ca30b868a66ebb73d0545dcb38002f1d04ceacf2e2c02a435d2e55cdae73fd9fd7d5ad3f2bbada274ba56fae1aff616ce09c9a76295c5803c13528456aa7c6e02e53c13800284522a100027e566ad1468dc, 0xd2c2d97dab1110c8c002f109cba74133a521ae991ae5d73b3b686bdd32c0939aa654aaeeb8888582acd488dc07a9ab6294d2b8b0183000072b616c82e604000272ceacd59d8627e5765c199698d2e0f427000674c3157567, 0xd04ce9502a6ae222356322518b059cac2b0fa582a2edd980fd6b1b1058c5b4b83e1129d6c580064ac1cae587000b499cb39000a4d5730a582221612ee21b9e98a0a307fa259c800ad39ff3baaed04ce883e925a6a834aa77, 0x50a483aa9465815059aedd960f98b6cb00171d758b416ccf9a00b3b8e00045889d5971c0027e577b49572d35b371549ab1d262d986dc6001ab16ca9364cc9cda30a58222086ac2b8a000273066469fab4e7fceeab978ae9, 0x1b8a4f4482eda6a796e99c09c0034b054635b4c002921682d99f34009fb38002f109cc1ab4e7fceec8ec5dc64fcaef692ae5d3a099d305111ab19128c582ce561587d91a582a2695dbb334b83f5ac2dae39b14ebb2ee3000, 0xbc594d8b10fa72c65c8b15a22e3000b8d62ac5000b15aeec500005162ac5000b8d9f2e3000b11626e3000652c1b5bd69b160018367e60c0033eb0600166027290d1ebc4002f109cba583569cff9dec5dc6562ac94fece, 0x21cd7aa0cfa00178b29b1621c1cae2b0dae2db5c31e3720000281e23c4002e2d0f662c369ab6c002c5af165366343839b68b8ac36b8b876d59a83bb6a00198b342e36d40058650b618005b6b6b70443dc2d116d2d95b4, 0xd8a0b0292a8624a4c1e2d25da1501f0003665715428b5261d56926a0a83c176ab807c0f800601cf96233ed9eb3f9feb5d6dadf5c35bed054041f5fb3a5c456d92b073a26cd460ef59aae81fab929ac7444a74548b3f6531d, 0xb5d5ac00292b5b5ac00325b54c9400028b52c94002b8ad169ad1b1d63a0018eda563a001345a463a0015c5885700033e2b80019f2c4601cfaceb5bed04e6a8083b1d5cab995319cd70a974cd871102355983e1b80f80003e, 0x596ced4325b576b2b5dafadb692c2da9000a801ce86b31a1f4d312b0f70f602c659a9f4a6eb34f969000687b301401ce860a4d015002c5c1a6d3691d244b32c3800d0e9cecc6a5073aab4d83d076671972cf0a15b40056b, 0x2780013414128200178b29b1621ec35c8b5a9ead68005e2ca6cc687073802fe087374716d4d675c5ae2e18f1b6c0ed373356704ac9c2083f8f62d68004d04e09c0004d04ac958005e2ca443e8707d9f539aa0b696c957b1d, 0xb8c46f0793c652296c5e005e26e843839bf99fa209c122e889f412b4dda3d71586d716dae18f1b6c0031c8eb2a437e0de8f0009a06f8df0009a0758eb0009a08b9170018e6fe11b14b1061fa22cfc0013411b2360013413c, 0x10f66343839c738a30794127846edb1cc392fa895a6eb9159eda6881d637d5008f55ec74165a864b6aed656bb5f691392e9adbaa82967e4520ee0ec2966da16db0002ce5a29fe85001a1c1cb1207ba1937685b6f9f800639, 0x3757f0e2dc645245eb6be94e44aed26d0000bc6c5b29b697f0e2a40b8d8e71460f398724e78862b1a3e142284450fa14000c1f7f2204294467fe1442800159d78b29b1621c3e15278ba3c00329b8c296c5e005e26eafe1c5, 0x11ef5f680004d04c498800b6cca6e30a5b17801789babf871443e39c5183eb3db4d1023d57b1db50c96d5dacad76be146d08830a516a3140c7fe3cc408e882ce09157bb6d80026822a454006875e2ca6c58874e6a8016600, 0xc00bc4dd5fc38a90194e39c5183c9c12bda0fa0e48807d3b50a0db60018a2fe3a67483276a000b17801789ba6536d31ce0fbf84f098be92b073c436d018624c3e3a57ae23f68000b17801789ba6536d2b388778ae88a9165, 0x4e4ba6b6eaa0a59f914a1e076cdb6a9c92b10a2206d64468b60ec1b3010a0001612c541b6b000b17801789bab8d8e71460fbf91051691b463100e0956da037e0f41c30db54005fc7d2f9c986d00009a0981300016b6db58b, 0xc94003215ada0d42725a3897b924004bb4708e000506b5b6db23dad0012ef24e470012ef255b600191323dad00162efe2f138b71994887b31a1c1ce00c7383cdd5adacf6d344273540abd8e82cb50c96d5dacad76bedb5a4, 0xa0d2e927e49daf2f51c50a38b6601cc404470f85791adb15b752c2356a9b76c9801b90754e17edb40034226cdb200194dc615a46578d8b10f615173abdb0001341192320013411a234003252479073191ded70012a277a3b, 0x97583f145fc49f0a324ed797b41920598adb08d39180d345e986c190a08659f6db0012ed0ca190012ecbd17a000bc594d8b10f59ee35b4d10c76d4325b576b2b5dafd0e9cd5002cbf89031c88639e56347e0f3938a0e6428, 0xa0149a033e166a5d570dc10ead14b8004d09f574a89d526bed0294db80b19210d5a248970852678bfd6e91c2b8b2d80121528000161af642421926dc000bc594d8b10f59ee35b4d10c76d4325b576b2b5dafd0e9cd5002c, 0x592a615991c11a6c1768b75d85717e1117d0fa89b2860009a09b1360009f5395862b4ba544a943383cd4311c52b5cad008735ea808e0004d0a5d69aa00a421d6eacf55c488150b3676b659311c210b2c8e000db80b167a9c, 0x52a00307bea7cc4c54a0009767e8fd000db4bc594d8b10f59ee35b4d10c76d4325b576b2b5dafd0e9cd5002c648abf1c95839f83ce4e283990a2835fc38b6608ca23db76142967e4d36916783b4e4ba4ce33866ca945189e, 0xd1eabf079c9c507325d24f8519276bcbda0d20ce2d98c016142967e4d286ad22cf0769c97499c670cd9529fa14627964a98566470469b05da2dd7615c5f84454a11a26c5054abe88e24c4ffbfc50c002a05418fc84105c73, 0x4e6a80166392b0218e7cbac1f8a2fe24f8519276bcbda0c902cc6da50d5b76da72157a68bd3c561a6002841967c8654300050db6978b29b1621eb3dc6b69a218eda864b6aed656bb5fa1d39aa0058c92fe240c72218e7958, 0x1588a08ba22adba954bc3e846ad536a72db29f0c01651b9b734d5a41190b54e30d40c5f8283c067cbb05309152cf60972860009c936ab51e84357069f244d014b8005e2ca6c5887acf71ada68863b6a192dabb595aed7e87, 0x59ea705ab3b0000e53eaee5ec3d05c27c67e23059ab35ec002c5e39652219789cfc507321450697583efe24fc93b5e5ea38a14715205c610f66343839c0159eda6882b09cd502af63ba3c165a8648c96d5dacad76bd43229, 0xc72726145069758a2fe24fc93b5e5ea38a14bc4e2dc665221ecc687073801432b85c40fac36b8b906bee1a6e4f49e478938b0a0ed88b355ec820ba1fe2c0f621aa7c40282c7a2c71e6ced681138ef1d5112860004301531f, 0xa128fe0c80097674ce980085141a5d60fc517f127e49daf2f51c50ab16bc4e2dc665221ecc6870738015c2e207d61b5c5c835f70d3727a4f23c49c585076c459aaf64105d0ff1607b09f07a2c71e6cec89ad07cc00307d8b, 0x4e5b653e0dcd345e84629c61a670bf0505c0cf9a021946b0d6b2d2087d36a7025c4cf12e38c854c819a8b38244e600c341646a0024b4de4771c400246a4f7b920c3e00126670a3886a0011aa34ac88d4005e8bd508c0050a, 0x5284d9b70660431a11a8005e2ca6c5887b8d83f1ca8645a727141cc463109f3567b69a218eda864b6aed656bb5fa1d39aa0058c90e7c28c93662834babf893f6bcbd4714282cc1948120c1cc23bd97b70056dd4aa5d5aa6d, 0xdaf2f51c50a0b2902419c5b8c21f0028645a8c6213e6acf6d3441584e6a8157b1dd1e0b2d432464a74ed5dacad76bd1ad850a59f934a294356916783b4e4ba4ce33866ca945189e592a615991c11a6c1768b75d85717e111, 0xc72ca4432f139e56347887acea8139db4c5093e41e0046a6db079c99750a324ed797a716e3598d0f6142967e4d28a50d03b876ce19b2233f5096131ff50c002c5e39652219789cfc1e727141ccd0f0a324d98a0d2eafe24f, 0xd015dabbd7820fa4969aa04ee2d93b800accb9d7467fd49aac83aa05aba7a1280082da4b4ae96678cf428416000abd58293054c920b000cf4b8ac317157a0006e29c4e6670786995c0af74d08c61aaf88fa940017f12058b, 0xd11a774e585b30a8085aafaf15debb680b695a2d1da5b4d6a2d55abb596bad7ea5073aa81e83bd34ce17091cda2c100002c2166cd3d90b0016601ca88513a1939dc35c4c8d53a775120018256682cba17399ccf09c185425, 0xcf4af6b3a89b31a1c1cb234eea9d822a05449b01609e538ad46e425001a1c1f2a74e7a234ee9cb0b6615010b55f5e2bbd76d016d2b45a3b4b69ad45aab576b2d75afd4ac901ca97d36c10ce2b459fa9d82000d0e0f953a73, 0xf41e3376319e817319b1c00364a7b2bd5c800468b251cc0032764db3634000525646258004d1639428005c58041ce87b30a16c36b7521ae140887b87a6878a810000a142a85000b89428ef50a00165acc1e709800171, 0x5023bec4a81000b957319cd700f8af2e2cf9622c4ebbb1963542d8f8966bf008874dd1cec8a931e0ca1695a0597a582a174b26b46ca1f65d4c573d589000baacaaea000a4aca594000c673d03f66f6800003eae4adec7591, 0x544278b880010e9b94095ab6842550687db8474000874e6a8344568b64abd585a3b66a4ed2b24555698161b3b509eed5109b56a6566acbb596bad7ec423aba569696b636c2c88dc1709c16899c212001572b410f644002e2, 0xc92bc51a9bdb8cca6c5887b31a1c1cd67b69a2139aa063a0b2d432464b6aed656bb5ea1ab6ea552ead536a72db29f36e69a118c355b850528bb0ad8a25eab14b8a810019e95ed672e2b9d7419c84b09acc301d2047443a9b, 0x4f23c49c585076c459aaf64105d0ff1604f83d1638f3676a196829d64c74c9091314ecfd76bf709a86601959acb4821f4e02965bdfb04d00046c26b4809a0002684cac613400292098130003286404305c31f50c00300428, 0xc72a0516a31878a04004032b30d6b2d2087d380a596f7ed14c7ba8100162f1cb2910cbc4e7e87851926cc50697583f145fc49fb5e5ea38a141660ca40b8c21c1cc23bd97b700281570b881f586d71720d79ac2f570d3727a, 0x676a18a6ad064c74d5e1210a0cfd76acf50243c203e47c4da47f9192783a03282080d03c7bbf77ec62d05cda8ce4fc100001d239c745561d0001340ff1fe001490400800025d8400800025d90f21e0031460fbf908ef65ed, 0x8000026e28bf893d204835e38011a9b6851924dee39b1673f079c939941a5d6d797a8e20c9c5b8cca443d98d0e0e55c2e207d61b5c5c835e6b0a897ab869b93d2791e24e2c283b622cd57b2082e87f8ad9604f83d1638f3, 0xb5e102c2852cfc9a6d22cf0769c97499c2fcce19b2a514627964ab3238235768b75d8c383d3b435c6b6b2820001a1d78b29b1621d39aa00596601cd6dd4aa5d5aa6d4e5b653e6dcd3423186ab70a0a517615b144bd562971, 0x9a002b1d653e63a400272072d59c538b1b61340016712aec5a98210420021450697583f145fc49f9276bcbd47142ae32f165362c43d98d0f8031c9cf10c8d4de820acf6d3441584e6a8157b1d058686d432464b6aed656b, 0xb68c76d4325b576b2b5dafb48ba41605259e67152a72cfcce19b09e56628d6491c11abb45bb0e5d92eb07e28bf893e14649daf2f4fd506471428bf3240401660ca409067170063936c6843d0218645b84d84d768098138e9, 0xb16bc4e2a406538e51abe9248445eb4410ee2c5cea350012ec9212400161641e00c738a0a091b7f71048b21a8de8d40011522d4848b000c517f127a4026c4c1fd98b001a1ecc5c6b0abc594d8b10f59d39aa04d20ef442af, 0xdaf2f4fd020a0c7152063912a818ff98b46a5b90589b5025049e11b7f6fc47191657043e0b916000a894c0de5700025d8de1bc001340e31c6001f49247c6e743ba8100171ac298bbf88a4104bac1f8a127c28c93b5e5ed06, 0x43482d084707fe8b91a80009abc594d8b10fa2157e87ace9cd5002c64971ada31db50c96d5dacad76bec2da40a59f9392e959e67152d984d20ed9c0a3592470d833613cacc46aed16ebb0ae2fc5312eb07e28bf893e14649, 0xb576b2b5dafb489c974acf338a9451ac92386c04f2b311abb45baec2b8bf14c506471428bf63950310516a3185e55a0e41e30ca0400585c018a307dfc434446383e92328b89b3ff502002c2e00c738a30794127846e20c30, 0x8519276bcbdb309a41db366707e82691646b8e540a0141662def98b00171b145fc49f62d789c548120c10329b6821eb3aa0b0ba1d39852cfc8a65d60f8519276bcbdb309a41db366707e82691646ba215782c648c76d4325, 0x46a62c4ca105030ca183df2481dd19936260e71fe09309a002e35fc4536141058b5e27152032910f8e61811b1628cdefed02601f1d428100171b145fc49f62d789c548120c10329b6821eb3aa0b0ba1d39852cfc8a65d60f, 0x2900025da1c22c00178b29b1621eb3dc6b69a218eda864b6aed656bb5fa1d39aa0058abc104bac1f8a2fe24f8519276bcbda0c902419c5b318e6c2852cfc9a514da459e0ed392e9338ce19b2a53f428c4f2c953047026916, 0xd10c76d4325b576b2b5dafada9cb4d30d0a0cf9a01162f4abed2600648100dea6d3a608283238a141660ca4090671611decbdb9cb1c91b1d6522018e920d0d69043e9c099e3886672c0971f51d20c0014902504a00134148, 0x114a70bf2afb484e3001bd0401652048338b8e5efbe92dc26c9292e1f4a58c58a6172241cec29158870004bb1722e4003567680e0138e93160025d60fc517f127c28c93b5e5e84dd0f66178b29b1621eb3a735400b2e35b4, 0x52c084530b9120e744d8b1858084005675e2ca6c5887d11a1d39aa0058c92e35b463b6a192dabb595aed784dadaa5d36edc073b655aa7c080746cc272d34c34282ec144b159f428c9341a5d60fc517f127ed797a8e2856a5, 0x49fb5e5ea38a1416520483b16bc4e2dc665221c1ce00c7359eda6884e6a8157b1d0596a192325b576b2b5daf09b5b752a97080ad536a72db29f0e89bd115b734d5a4538c349c17e0a0cf9760a258a419f4a1c24a4b87d095, 0xd0f66178b29b1621c7883b66b8e6fe04db2e6bee35c84dd61588a080407149c3df1370a324e003fc9e93caf697583f1424fdaf2f5204837ccf6214925158f8dce87720c0001459609a00010687851926cc50697583f145fc, 0x4f83d1638f309b65cd783e6225d19dad0242cfd934bac1f8a2fe24f8519276bcbd50c74ca695bc007f99aa082700812048338b8e5efa0b20c6f4db2bc7c6495fa8ff2323a06f0de00037887c021bc00010d865c40e75c5c3, 0x1e6136cb9af07cc44ba33b53ab4214649c007f99adfc4104e01050697493f6bcbd471428e2bf540225905ed486029d11475208001341041d0002e32f165362c43821b909bac2e87b3161971039d7170c7883b4f49e57b160, 0x5a0c9890aed1bc4f08d9481d0410898ec8530b11120b87ef78e08200006f4a8abc1ef14e0416f1d959076000c737186f11bc1e4f3141410720875c5865e2ca6c5887b909e9715c34dd6153ce87b303c41daf62c09f07a2c7, 0x175aec0de00183f0482100171978b29b1621ecc6870738025d639c5183efe24f38b0a283649daf2f51c50a0400857104d07d61b5c5c8b2f70d3727a4f26bc78938b0a0ed88b355ec820ba1fe2b65813e0f458e3cd9d94d, 0x13d6454c2b31464745ba7d5da235408005e2ca6c5887b31a1d39aa0058b3d86a1cd355b539235000ba17399c4380031ce28bf983c10e0ac17833068debb576f075dc209516a2106a4f4992290f0018212390600177297104, 0x765d19aaf659e82c4da102c174c1527c556ca07a0b73a6b1c76c483987261b8ed0003cc7414b1db041d7a861483b4000e823700d43000d0f660282f165362c43a6eb9159f442a046aabc16312cfcb3c1da1c670cdad2272, 0xc932691da3f25d2f51ad671dab8826d86d71720ded97b869e93caeb35e3a01db115ec5d0ad96059f74c150ec556bb45b8ec00171ac2e87b3014178b29b1621c1ce39c5183eb3ae209b61b5c5c8b2e5eae1a7a4f26bc78b11, 0x9760bc1780097623847000c738a3079ea3c919168000810ebc7b8bc52ca18004bb1782f0005064705be65d643313307696f0014191c50a9c34252323f9c03b400687b30140105c65e2ca6c58870738025d639257614a4506, 0x1d941b24a3547e4bab38e25c4136c36b8b9165ee1a7a4f26bc78b110765d19aaf659e82c4da1042a56cb05d305526955b2824a8ec6e0b797abb4e997a2dea18f51e45a11747bab652c23817ba06a20dc1b8005240bc17800, 0x1f5691430005e2ca6c5887d0e9cac35674e6a817482c3395b5678521f000178b29b1621ecc687073ae2b3e88540abc7d5a4b0fa658967e076b21870f81d8000105c65e2ca6c5887b31a1c1ce009758e71460f0a0a0495d85, 0xbc594d8b10f663438ec5c559d39aa05d0b9d5121c0583ea132cf23ba9d368ec00171978b29b1621ecc6871d83e2e1a86acf72078a6e4f40eec2b2e61da44ba02a5eaa7076000b22acc6e2f5000bc594d8b10f9f5502af, 0x732eb1ce28c1f268749254760e25eb8a2f499da8ba005e5049e3f107000343af165362c43a735400b2e35985d3a96d258565c00343af165362c43a735400b2e30391f1692d4d8556a9b76cadf1b86714e2df001806d1301, 0xd342d4e8edc5d8a596198b1720e12bb3b4be52013a1573a495a2cbd05e5e9d43b1234fc5f793107000307c7d8e888dd88002ca24ddd3be172ea0002574bf2a277a3b73a002a05418fc97d2bca86760030012bc924b810598, 0x15a180aaf172464804061cc001340e61720001ce39c5084307a0bc003b1682afad0c06b3af165362c43dc663b6a192dabb595aed7adf4e3a1d39aa0058c904dd989744aec2b04a0d9251ad6dd32b802027c47e1649726d, 0x7fe399f1800b8d62d78e28c1e735193d68f306d11bd800038ca91657b8f5800020b8cbc594d8b10f8a307dfc2344da3cbaa2328b84abfd762000105c6c518e707dfc1bd76aeda574be410733ff2344da3cbfd4467fe3a3a8]
private def c_0_1 : List Nat := [0xacebc594d8b10f7198eda864b6aed656bb5eb7f43a735400b19209bb300e2d25874e5a658967e076cd9642ec61cce04f298566ea07482620aec5ec3e33948ba151ba0f5925ab059070000105c6c518e707dfc1bd76aed904, 0x1e361748b1163cbd4ba02a538b400060006e3b2e32f165362c43e870738e71460f4168416856855ec7580da8acec9539aa0b560b2d656bb5eb7d38ea365c5b81c0df2fd9241c00006f8e714210c1e82f000ec5a0abeb4301, 0x12f65f00347c00c005b5b8cbc594d8b10fa1c1ce00c720dc760385a159f4416e4e6a8157b1d8100b2d40df64b926d5dacad76bd6fb2e4e3a8cbf03700171978b29b1621ecc687072b882683eb0dae2e4597b869b93d1af, 0x4e5aa81db384e228d6491cda2cd84f29861cb206f82c6498e4b762842026f07a0b0412eb390f7810ea24d0e94764165ebb1470f62113e33e641b1f51d7de003146167cc0031ce337c8003004baa0d926852380072f51d838, 0xc1f174813f12324f226b4508305c001eb3cb176080005240d81b000c71322018009af771fd800c3b305fb8005e2ca6c5887acea83000370704af442afb8d6d58eda864b6aed656bb5ea056fd87b49a673f687b309cc1cb2e, 0xb489cb5503b540a056fd87d339f99b0366708584f2f55300b1926392dd8a10809bc1e82c106003a67e85dc1075eae020c9aaca8ed33bcd0820025d04167610400628c7297f07a5782e401ff91a28240a2734508210400639, 0xbf98a307be4c698d71b6377cd8670d61c1bd76aedcba0b4fbdfbbfb8068581b4226ac309c50410ae2edbf8410012f65f17b1760025e8030ae15c00687b30bc594d8b10f59ee35b5d10c76d4325b576b2b5daf4e60e557b2e, 0xc00fddfdc0300e0181b0c26ac076041eb3cb190030005e2ca6c5887acea83000370704af442afb8d6d58eda864b6aed656bb5ea056fd87b49a673f687b309cc1cb2e4e5aa81db384e228d6491cda2cd8166a31bf8e4b709b, 0xb5ecb86fda45be9cb4ca71d4761f5567e076cd9642ec61cce0ae09e530104030f7810ea07490535aec6233d800e99df1a16a7a41a1ac3ea4001800563ac899c03800bf98e71460f7c98d31ae36c6ef9b0ce1ac3837aed5db, 0x6c0031ce28b6a84307a0bb8c01916a318f20180060006e0e095a8100cb4003000c000dc1c12b50362d789bac738a2daa1065226f07a0b04171843d98d0e0e6fe423bd97b6b3e882dc9cd502af63a0b2d432464b6aed656b, 0xd0e9cd5002c6496601b6490b34181cd851f4c1097235ada1013e26c0a09b4451d167db714e2965d85f85318b082002e32f165362c43d98d0e0e571586d71721685c34dc9e93c9131e36141daf658e5807a27c06e00134110, 0x6d4181c037acfa20b7273540abd8e82cb50c9192dabb595aed7b2e082a06d22df4e49c751d87d33aab3f03b66cbb19c15c14627964a98238444d82fc00c00178b29b1621c1be8855f59ee35b563b6a192dabb595aed7b2e, 0x10e9cd5002cb300e420a35adaa5c282b54dbb653e2ec1181040032ed0ebc594d8b10e9cd5002cb8c0da835850a59f940da459ecd99c2ec4e4278ae29823a4453eafc360104005b5b8cbc594d8b10f66343839c018e44d806, 0xb1621eb3dc6b6ba218eda864b6aed656bb5fa1d39aa0058c915782021f8a31ce0fbf837aed5db19a3442b96a31c2ee6db63044f40efc6279e2548280094f3b91c0bb000d51d90230444102b80052408811000d0ebc594d8b, 0x2fc298828253226307585704e31056a574bee76124bd15e8a0bd3bd8306001b8009348ec9282700e664cc56504e001d03f211c09c00628c7383efe0debb576f393b46ac09413e3ec814e6ee641bbb786ef8250009c978b29, 0xb6a082e32f165362c43d98d0e0e714639c1f7f06f5dabb78025d036a0d9241c05906f59f44273540abd8e82cb50c9192dabb595aed7b2e0820ef5530d56a9b5396d90a0148890dc145b71435a467cd014ba9c52cb150fa19, 0x2260001b8065e2ca6c5887c006e895a6eb9037c829110016d6c5e28c1e4148811183c55cb6c2b20a002dadc6c738a2fe2314511de0e167222002dad8b2d455a151100016d6e358bc7383d11a2d8591d4ac16583641400006, 0x24a00178b29b1621eb3e88438abd9718b0000dc035c65e2ca6c5887d0e0e70019cd7159f44273540870163242264aec28380806f48297e24a00178b29b1621c1ceb8d10abeb3aa0b31a1ed25874e5a658967e076cd99c09e, 0x16d6c5e39c1e6a0f21da85517d009eb0016d6e358b6522004b0ad854794002f165362c43d98d0e0e539aa0058b3d4e6a756a9b76c8dc316002e32f165362c4383924a62d7104d07d61b5c5c8b2f70d371af1e3614ba311, 0xb6b71ac5e39c5183d11a2d08f0b23ac7c398725012012b30ddcc41b4220d4b35132b20014903506a0014904708e002e358bc7383cb622d8a70b0d616c000bb6dad8bc1e7ae28c064025b14bc442d80031ce0f39270619a97, 0x38820e4ab7f730d9dca8620c4002524ec476e60004919b08edbf8005240cc19800c738a3079cc393108f580004043edadc6b178e71460fbf90b0e61c98850a91416b8ef070b31690005a0b31660005a5045452cc0001010f, 0xd0f6601daf62c0bb59f95b35ec470012ba0c0dc035b50418e71460fbf8794b60f73aaad8ac9694627ac311ca350a5cffa018ed0d8561a57a61880060f3cabb41010fb6abc594d8b10fa1f00628bf90aa224424180cd071cd, 0xc1e8050649536c39cf21da8be39c004068d439c809ab7ca39c0026820240400628b8d8e51891bb6a082c5af1c0183ce51c93826a24ac518d46d9009ea7c317c7d9590009a07d8fb000bc594d8b10e9eae1dc64dd6141ca79, 0x8c46947ebdf0c4001340fd1fa0001010fb6b71994e39c5183cb4c533d479228c068d4258b58af5e6f403d16900008087db5b8d2eb1ce28c1e8c473c518f279d08c7adae8e25e969000567145c6c728c41010fb6b62d78e00, 0x6e01adadc65e2ca6c5887b31a1c1ce00c7383efe2e209a0fac35c85a165ee1a6e4f49e4281af1e24aec28e225cb3c1dd06070c46e982a5ec8fc2caab65056c5bb3f166188deabc1ee490b4a2345b1d6299ff4026b0f20e8, 0x31812c2b84b000bc594d8b10fa2343d674e6a8016324c001695782021f6d6e34bac738a30788012c2b6151bd34210228825b0a088f3991b48e11c341e0968e36bcbd096000760fa5022cc0003924a62eb3eb80c418800125, 0x18e71460f322631e08ec00180343af165362c43d674e616b442af5416d4105c6c518e707dfc1bd76aed825096632830573742004b0ad85412c00600d0ebc594d8b10f59d3985ad10abd50020c518e707dfc1bd76aed825, 0x3b3178928005e362d94887223924312f5567a1ecc0380b20dc03020b8d8a31ce0fbf837aed5dbc0159f44273540a895782c166cb99229c2fc414de840b0a9a54083b5d81e8258cd1a22c42b8ec30306c55a2277b074c304b, 0x1e36147112e5520ed88a965ec3dc921602d849516a312b239e3cc5140c3fcf246334a3f5ef0060016d6c5e39c1f7f2299ac3c83a092c753fe806311a51faf7c92800c7383e299e4c507aadadc6bf888d114518ef1a500a06, 0x58812c005c65e2ca6c58870726bf442e2b0dae2e45c34dc3c495d85c92c44ff0370016d6e32f165362c43d98d0e0e700639c5183efe00606e446836490701891fd91566bd425ae209a0fac36b8b90b42cbdc34dc9e85b9af, 0xd0ebc594d8b10e0181bd6860359d3985ab8d6d58eda864b6aed656bb5ecbb146394622c707a2d5400b192020b300e495d856080e11ad6d0809f13605056a228e8a9c5d85f8488253226320f06200037f6b506070380b20e1, 0xb595aed7a815bf61ed2699cfda1ecc273072cb9396aa076ce1389135304753eed15d8cd95982cd4658c2d628c728c458e0f45ac901010fbf94181c1fd114630ab18104a1ea2115738906a202221c40020fc063ce22800600, 0xacebc594d8b10f71adab1db50c96d5dacad76bd97628c728c458e0f45ba1d39aa0058082cc0390b418940da45be9c938ea3d5458c7108f04a644c641e0c400178b29b1621f0000606f5a180d6754018ae35b563b6a192dab, 0xd0e0e4316493744ac47961503691396aa076bb1870e7318558c0c4277c55c55c1a0c4003145c6c728c707a2dd0ebc594d8b10f5a180d674e6a801632404043e030e23ce728d55571ce0022141e2ae3880060000c0deb4301, 0x5e2ca6c5887b8639d376c0b909b6b3da91ce002e32f165362c43d98d0e0e6c28fa5a6c7ab382ab903c53c973140a7073800c000181bd6860359d78b29b1621ee35b563b6a192dabb595aed7b2ec518e5188b1c1e8b539d98, 0x11e5856483b530471760f736057201afc098d58c898c83c188002f165362c43d98d0e0e473eb84e359f442a055e3ead25874e5a65890a3cfc0ed9c0e7000bc594d8b10fa1c73a72b0d59d39aa05d20b0ce56d59e14873800, 0x2cb076170ac39e219e39110018a2e3639462ca458e0f45abc6c5887c000181bd6860359edab1db50c96d5dacad76bf43a735400b1925980737f1f2634c6b8db1bb2e0c43e80ea86166a05390f807039f55271d4644ec39fc, 0x465b60b2000c517f2e32286522bd78d8b10f5a180d67b6ac76d4325b576b2b5dafd0e9cd5002c649800e11be0f8f1220a3237a100ac800c7362cac0ebb6a38ca91657ba49400567b6a082e32f165362c43e39bf906ca9180, 0x5e2ca6c5887c738a307dfc83c388c31913942020ebc61583880060f65371856a23c000181baaf0c4bc6c5887ad0c06b3db563b6a192dabb595aed7e874e6a8016324c738a0889912b04960d0af2343b047e492b30fcde840, 0xd549c751913b0e7f0479615920ed4c11c5d83dcd815c7eebf024a2315a11daa18c30306c24800b8d62f1ce0fbf8124c615630306d1141d88055024800b8cca7145fc1c42bd14049838d54c3049000a482484900159c105c6, 0x4dbb64280dc5d8a70ae0e7000cd9621fe25ab0c71000c000181baaf0c55a180d675e2ca6c5887b8d6d58eda864b6aed656bb5ecbb43a735400b19202021f6601ce39c1f8a1f3619c358707d1a103aa1859a814e43e01c0e7, 0x1c400165acc29a3e8002f165362c43d6860359ee35b563b6a192dabb595aed7a73b31a1c7383dd34ce13909e5eaa5873800ad0c06b3aaf5e2ca6c5887b8d6d58eda864b6aed656bb5ecbb43a735400b2cc039d54c355bab5, 0xb8cc76d4325b576b2b5daf55ecb82596409218b43a735400b19202021f6601ce39c1f7f0716dc4da9f6d4eaa1f00f538b366707f76888a31839e044224446ba0ee852a90c045000c7383cc618183639c000371c439c970fa, 0xb595aed7e874e6a8016324b302281db0d0a4100de83955ecbb5526ddb2ad46e29c0702453905a09218825820c737f08882544421a0ec411ce39c001542ab4fea11891ce0001c649a0d6d40360006f5a180af165362c43d67, 0x10f59ee331db50c96d5dacad76bd57b2e09659024aa04e6082cc6870738a31ce0fbf837aed5dbc920e02d08a077aa95a8911ce644c612583c15c578c477a12400600c92bc403037ad0c06b3b29b1621ee35b563b6a192dab, 0xbf8188249ba11e228888ab445074c015477d104430490016d59480609223f00037ad0c0578d8b10f59ee331db50c96d5dacad76bd57b2e0965931ce28c1e644c612583c2bc763bd188228005b500d8001bd68602bc594d8b, 0x70ad448a721661082582021f8a31ce0fbf837aed5db974218668b10af09cb518e1ced8ce98470451345880097a00cdc8e70012ecfc08a0016d40360006f5a180af165362c43d67b8cc76d4325b576b2b5daf55ecb825e39, 0x4a644c60eb24a15c138c415a95d2fbbd8482bc12800b8c1241b50600da1ecc60006f5a180d6755ebc594d8b10f6d58eda864b6aed656bb5e9cd5002c6481041d83965daa936edcc92c34892c31141402933e432d010f840, 0x1c809c005b500d8001bd68602bc594d8b10f59ee331db50c96d5dacad76bd57b2e097a1d39aa0058c90105980738a31ce0fbf837aed5db0921041b03bc920e35530d0842cd5aa6d4e5b64291121b82476e5a4586a594e0b1, 0x64b6aed656bb5eabd9704bbf8601df8c978255c24bd60ae001340ea092002dae396520944de0f41780003037ad0c04b72f1b1621eb3dc663b6a192dabb595aed7aaf65c12efe0b92ac605df0c3780550139677bc10800268, 0x85e2c400639c516d412a1065226f0000606f5a18096e5e362c43d67b8cc76d4325b576b2b5daf55ecb825dfc0aeef8618931561f1df98678220c57c2d0ae0031ce28b6a09508006c000deb43015e2ca6c5887acf7198eda8, 0x8407b0030005e2ca6c58874e766343839076247552b50ae002e3329c1e1082b8ad162108005b5c72ca41289bc1e82f0000606f5a18096e5e362c43d67b8cc76d4325b576b2b5daf55ecb825dfc188201df1807801f856095, 0x65362c43d98d0e0e700639c5183c03037ad0c7580da8acec9539aa0b560b2d6324ad76bd57b2e096094b720b42010847d06c920e059857082388316dc1cc4920426d4fb6a7550f807a9c59b3381147f768bf18441248d407, 0x5400b1922af04479dbc84b000bc594d8b10fa22dadc6c738a3079912b05b8928424468b60d43f2b210800639b165630798cc50646e35fc83c8c51441c88255021000c012e801cbd4760dc0033b9340940002021f6d6e32f1, 0xc0b81858800bf97f431000d0f66178b29b1621eb3dc6b6ba218eda864b6aed656bb5e9cc1caaf65daa81d83d670cdad496a41a0cdc3057001a1d78d8b65221eb3aa04e7b73442af20012c258005e2ca6c5887d11a1eb3a73, 0xdb89f4d82fcda20181010fc7383f143e6c3386b0e6721621331f620c3e7b8810246f61300029204809000258844e2c2604c001418451fdc920dce9e0fc738a2fe062bff80b01e047cd8670d61c17736cf71dfc3b16f03a09, 0x1622c4000b116795c58800cdf91059800cdf90c58800d0f66178b29b1621eb3dc6b6ba218eda864b6aed656bb5e9cc1caaf65daa81d83d670cda831fdc92a80165a91f09c7518382fd8002d56db0aa057615c0a4c9089a98, 0xc3b9b703e6e1ce78702e061c40025de761ce0025de6c1cc000720e61c80025de6b1cc0025de6a1c8000716651c4000710e2000388710001c4393228e20019bf320e40019bf318e20002c4598b10019bf2b0b30002c458800, 0x65daa81d83d66d418453383faa8016324c920dce9da91f09c7518382fd8002d02021f8a2fe04c8ba81a2d8e22da390260004240d5c40e400141b07e39c502c65d0e2ccd99f346691c839afe062bff80b01e047cd8670d61c, 0xa0d9241c05a2fc1e81b84247012c2b84c20a7950808a2210aa3c9ca15e469193da79055c2100000d6d6e3639c5183c8ca2345afe20d91a2cb1d045000d0f66178b29b1621eb3dc6b6ba218eda864b6aed656bb5e9cc1caaf, 0x162f002f137401adadc6c738a2fe11a4628a2166d5420711ed04c001a1ecc2f165362c43d67b8d6d74431db50c96d5dacad76bd3983955ecbb5503b5400b2b6d85502bb2d48f8226a6159a71d460181010fc018e71460f, 0x35a3a800639c1e88d16c751cc0000302021f6d6c5e39c1e8050583352edbc9e1317e82280058bc00bc4dd006b8d8e70784c23288d16bd93927061f84c00162f002f137401adadc6c738a307c2a3921323ca107b70b08d84c, 0x72abd976aa0760f59b2a000d8031ce28c1e108dd08f0988050588a03a3987511b462f6cf581d001a1ecc2f165362c43d67b8d6d74431db50c96d5dacad76bd3983955ecbb5503b5400b2b6d85502c397632485914ce78e9, 0x3a67e91c04b0af1348ca2345a2b423b6f392704ab43a70a1ddd73cb5705392f4a51d45b5030e48b63880e8008bafc4818ea0018031ce28c1e8edcec9a08400343d985e2ca6c5887acf71adae8863b6a192dabb595aed7a73, 0xb50c96d5dacad76bd976874e6a80163249740801280621f6601ce00c738a307dfcb53aaab68f807a0eec28524e3a8c89b36590ce140ab35eaa6051aec61db70ae08c4fabb4d82fc03a868528a808b41b2483806e108bf07a, 0x3d615c00687b30bc594d8b10f59d39aa005971adae8863b6a192dabb595aed781d4e5a698685055ecb81ca6ddb2ad46e29c649692c28402b8bb04789107012c0058b5e26e8dee4908e002b3af165362c43e8855f71adab1d, 0x41c163246424203b800097802b3af165362c43dc6b6ba218eda864b6aed656bb5fa1d39aa0058c915781d4e5692c284008e01b1ce0fbf829426201416a5c730578ea455113d78806f82600000d71ac5e39c5046d18bdb, 0xb0a1002380604043e5d639c5183efe42a20a7241121052a46918a287b5104e202f0000bc43e8855e200ab4020446a5a787711c0880027354042c83aaf648a4f43d98d4aceac8ab31b8a70ce2e016ed005c26d0eea594a077, 0x6089b76e039db2ad5970dc538100ae2ec144b1700047096168450382fc06c0302021f83c178a60ee23a26c020442e5ec81b0006c0f39a987023800600acebc594d8b10f71adae8863b6a192dabb595aed7e874e6a8016324, 0x47e228bd1163a68e00d91945efe66da306fe088f0a2a3130040d800a895152b0220001328364906e8e178b29b1621f442afd0f59d39aa0058c90e9d98b8d6d58eda864b6aed656bb5e0753969a61a142d2585680cf88b17a, 0x3a0025d02004a01887db5b8cbc594d8b10f66343839c0183eb3e884e6a8157b1d0596a192325b576b2b5daf65c0755aa6d4e5b646e6dcd356914e30db0ac10ce050080cf9a02e02b8bb0512c508e12c26506c920e02d037, 0xaf1e50804c00162f07dc600c12ce0db5bf845511a227af1d8ff84c000f6615119096002dab2911e7fb2482f000bc594d8b10e06c26d9735fa1ecc2d00a00fac32e2073ae2e18f1b8d721375856225d16782a55629453838, 0x8ee45dfabf627822800600036bc594d8b10f61971039d7170c7884db2e6bee35c84dd6158882f03a01adae39c517f08da318f2841034767ec45c3b800c9306402a3b00a000035b5b8d62f1ce28c1e12ce084c3930fd16a31, 0x1df0001b5e2ca6c5887b0cb881ceb8b863c426d9735f71ae426eb0ac441781d00d6d7145fc114818ffc798ea4688abf31140030001b5e2ca6c5887b0cb881ceb8b863c426d9735f71ae426eb0ac441781d00d8e707dfc, 0xd0f6600daf165362c43d865c40e75c5c31e20eee427ab8c9bac2a795ec56c0ee0009b65cd7b1105e1316805007c5d16782a5566e81c07a5e79241b87b832544468b75db6d71ce28bf81dc4521042a5be3ca288ed074b3077, 0x65362c43d865c40e75c5c31e2136cb9afb8d721375856220bc0ee87b30b402803e2e8b3c153285569e53d03b5ec2353e0f4ba72e81002500c43f0784c3741ef2483800a0dcbd1d30ee46456bfa31c79dd70bf17400426000, 0xb909bac2b1105f8e5058e612cb402803e2e8b3c153285569e53d03b5ec2353e0f4ba656c0310f9758a03daf30f4a5c2bc2c3987adf511a0f4000e996b066de4f3c0275c2905f8010f60031ce0f2784c5fa0770018000daf1, 0xc1e06d7104db0dae2e4597b869b8d78f1b0ac440e82f098805058e60ee1e8dd2970af0b0e61eb7d44680d800a0d9241ba380376197117ad0f6601c05904010ae360fb6a1310081dc00bc594d8b10e0e75c5c31e2136cb9af, 0x1324c1f985c00001b1ce0fb6a82d008776522580de28bf84d8a0bf67482542e0008ff309ceed749f26a7123b0ae00242cc973bb5d27c9a9c48ec260005241701780074cfa84181d00001adadc65e2ca6c58870738031ce28, 0xace5a87585c04e074000205e2ca6c5887c7383de3bc64ae17000639bf983f1424e09815c2e01b00d6d410598d0e0e70020c3fd4c55b85b48ad8a7006c4c4529bd05b0018e707db5416ca44b20103601b145fc0ee171d36d4, 0xc814e72085bbc2074005ddbbe16c002920ce0bc0060fb6aca44b2010360181010fb16bc6cc687c018e7145fc74db50418c91a2264983dc3847043e01d7446e823e490708fc2cb4768c0cc17d27a4c1742db36076bac282d0, 0xc1e07498e392796d50581b00d62d94e28bf81f84a8c9186e85d113610cf7c17800c7383edaa0b6522580d80604043ec5af1b31a1f145fc1bd76aede00ce40749b1417481f84abdf39273c433e83759241c059690d1c17e3e, 0xb2e9b8d79013441b1e88670009a0a186c0016d40ed8b5e383c98a01c724f105b2910cf74e1067bf86fb1401b1a20183e3a126cf7c1789604021eb396a2cef1833800c1e4c71c93c4168052b85d418ff0338004d04f42e800, 0xf8f74e787aace09cac3c703a002fe5c600c0bf1ce0f03a4f00d86774a45c8c8205e2ca6c588709b722cba6e35e3f47fd850bb1b03d000c1e07498e392796d505a0103601978b29b1621f140861a2f74e107c74219c26dc8, 0xc724f00d806b6b62d94e28bf84d81382f10c3444dba11261f1ee82f00183c5c931c724f2b381b00d6d6c5b29bf8e88618931881f02e1582dcf741780003601ada8205e2ca6c5887c7383efe2014160749e13105e19dd2ba2, 0xc517f0430d113619deebe72ca24cff9ba08ee85fb649080126c28524d2ef5679630ce002dae3965226f140d1b1621817e0f2624f2e3119ace0740d8065e221efe1c23826f83e1527bee850311a0930c5e21cd0ce00307931, 0x3601810600c7383efe3a50fc255ef1ca392fa423840b0ba81fe86700006c03329c7383efe13c2620bc33ba574430c1780005f83c98e39278bc594d8b10f59ee35b5d10c76d4325b576b2b5dafd0e9cd5002c64806c03600, 0x283b504007a1d6bc443d67b8da218eda864b6aed656bb5fa1d39aa0058c90106007bc710aa3ea78e11d2b948080ff75007b0001f84abde0f400017af165362c43d67b8d6d74431db50c96d5dacad76bf43a735400b19201d, 0x5e2ca6c5887acf71adae8863b6a192dabb595aed7aaf4e60740d806041a1f00639c5183efe0672823af6a0800f41ed031677c0f1ce69c44ae521f42817ff69023adfd41a6423800bf8ca6c5db503a0bf078060378a31c867, 0x8e19efe0272618a09b02face0740d806b6b62d94e39c1ee84418d1132e89f00eb1005582e05c0017f09862826c06c0332919230dd08670000bc0d806b6b62d94e39c5183efe04710c3344ded47485043f0957be11c0002f, 0xbf830c498ab1881f02e3a62784c47f85d7a63f5d2886136f7410000b6b71ac5b291062bc4cc2d0b8000fe1fec9211c0001b00d6d6e358b6538a307dfc05e11c9b05c1262ac6207c0cee984189985a0bc000af234e9833800, 0x1a2265d13f8278080005c65e2ca6c588705f7213758509b65cd781d03601adae39c1f7f08a9302623ec2e6d41003343d3a52363a0a446b0b8001341320b8002c5af16520bc26d9735e21ee426e03601ada820b8d8e71460f, 0x9b61b5c5c8b2f70d371af1e3615888470404689b1412021b02e3f512ae95d20cd00c002c29191fe1763705c001802da82f5e2ca6c5887b0cb881ceb8b863c426d9735f71ae426eb0ac442381d03601b1ce28c1e0802e3a1, 0x537a10b802f56ebac5a05223ecfda004f05e0014903c13ecdd9c03a05e0000d839b0dae2e182000162d78aafd266bc0e8005c4ca578d8bace21d5121c31606c00600c738a307dfc072ca578d8b10f71ada80603607417ae2, 0x64c228002ae562a73409b3362ca0430004d16683e0000516643d8000ce1ec338004d16703d8004d166c338000516742e000ceeab9912b205e0bc002ae644ac417e8dd9cbac17800050a486e29a4ec9b937aaeceac89452e4, 0x61a5d05280011d7219d0912b6a082930761026c520002bcb3c161b1d26ca14989b0000fb64ec52bc2440056761959b5895a6740bcad88a6102380005c0ce1ec3e2ce2bc2244308a0002184529310c001572b1539a04d99b1, 0x64d6498d95b2c0afb4b0ba218d0364a9c59e0602826b0300007915e5782e80027814a2ac000a88962a000292b202a000303b8829c0029314a298002ad6402974b2b467e2e052800622ab594320d23a599f8b846cab0fb2cf, 0xb10b883aeb8d7371052ec058429400107b0ac4569b03d2cc6d9f2930a0ca0152cf61a5d052800b14b89698a614ac6d93e9605dae35d6b9b1963453a85b1e2a00c4730300033e588c02b8b5ed85d702975ca93157a8ae9aa9, 0x4e0b94528a7506060002e214fa3b61ec91e09eeea15c2b6c2c538005219f2c46015c441ec2ebd14cc4569eb8d93711858ab2be27547e9807a29c00290cf962300ae220f6175eb115a7ae0ba6b9d317104e8ab14c0014867c, 0x1c800307e101c40018cac91462e800293650ab48614d5595c8290ab632c60518ab000536b910c526b8b5303d136c34152831e6b445c121d42c41800a32b62357a0ab000c4569b0c09b65c0c09db717074c5b9b84284ba087, 0xc4e96879000c738a307dfc0af8947600048c956890eb0018e707e287cd8670d61cc3b87e5d5fc1cc93c87e20c43893118ea0015063f608c2d8670d61cc3b87e89a47a9588310e24c46398002920dc1b80048793090d234e6, 0x98a994818004ae92e8fa654cf59481000abd575334c2c4a39a90cf89d95063f48c49c92a92c9395695123243a8737a730de47176a4a5db491772a552c4ae92d2cd1e2000025d4be97a8fa4a4ee9e81b8750eb1d989a49c98, 0xc4039d2c565a0499e43c9848c42000541abb579334ec9853e3128e6a424011f4be9168e124a4e9f52aa4925448537a73102a9555d244cc2069629c0bc19c32c828e6000a48829050012ec82905000154320686bc414004cc, 0xc237b3095edc263cb1f5eec289073a0f20012ea5f4bd47c39001e001e4420374fa22244a49a5d49b40a40a621e4001234814c494a389120013867325d94d24d291110018e707e287cd8670d61c9757f0733f7c3e93d2f90f, 0x4904927364901e37aed5dbbb80892224f24b2fa5ea3e1cc390371119f44b40048398c8dc92800c6531e42655cb003eeae5bcb403c00632cb803f0b80f0018631965c01e03c00552aa35412f1240017f307e28c739c871423, 0xb6d7c72594e2a254a40251963292fd86ebf57d6fcdf725a00328e5247994f2a15200136e708e4926974a8800c9b940a700028791ca5000977920a1800c8590f2313d00179e9fc9ea43235209320017a6f592e0003ca90cdb, 0x94f24d269580005463f06e24b56d299550003ca6dce625a5463f06e9784f6add5ca0e52933251b6d43e5064b29c934a94a625a002ac559ab4998a88001e54866da4824939896d3f25c4caa1dec9784f521256bdb41ca55ef, 0x4c65a666809000490b324b4ae592712442d20026e163488590b30009233611d16400155aaaa5e2c6003212372b20025f4bd47c56000521482390ac4d89bc96a534934c49567d0e40014ff248224885552792520123037243, 0x524154720009761542a800c923ca9092d4834fc721580120892215549e494048002b04f4a553f01f9266c4de9c76db2594e2a52fcac8090dc544b79259de92c0480001e93d2f96c2de0027149a2b25b00000994f3ea7f248, 0x9b73b8370631d75146598969c62c000091c85e85e0f2a424b4b990621e6026dcee9e955c370eb4bd4c8048000d0338c734f300001490680d0002f3a402e60029352749c4b4000bc2f43902f8c6306d347900052417c2f800, 0xa7e6628dc994826b800560ac3589339aa000685241a948328e7523b2b32f4d48002494fc1152e01f4ad25a5799b224b623b97a6a4004949dc9043753fa8a54523255903578ac16f342000048371c85e85e0f225a5cc87980, 0x3be000efc8398c5651dcbd3be0012249fa57929259df0006d8df1c20019bcdc8de37a91092a5f99b224ac9be0014fea124137a002eddda3720023f54126576c6f5da36c000d51ae0e235dac1b0000a48388710018c8079aa, 0x4765665ea0e00157aaea663f0000a8d0f0dd56eae2663d80012324da5a77c0018ba42920048f235260c6305f9c26c0ef9eb2aa554001510dd56eae266a1e936534ed47527d221552aa003144c03d6000921c2bb94fd279df, 0xe5fcbc27a88a83e47b6c8a80064bc988e727e514440025ee6f4324950d00041d2b125a190012c27b95941c0000498ba423c8d4a482aa9069f80f3be7b127a0e0dd3fa5aa3b2b32f4aa800249528fc5474ae92e66c89, 0x9293b8371f8abd3092aa3b73b43682a3f4cb380d480097b1fe5e13d9747e28394a0dd6da7f4b52aa62c001599148ef25955000024c5d211e46a4aac949dc9043753f2a375407a4fabc9550d22a476e7686d0547e99670009, 0x141686cdb47f36a7025d4de00007dd51bc6e5151a9491772f75edbd908d3586eabf3f91d9599845613348c94c9353680045403eea9f8abd52a6122f4ae8ee82d0d4ca8fe8226b00157e7f4b54cc8ee58a2f0008a807dd5, 0x4de8e24a49951524e6d23a50c00126a5da0921d1d28a00127a4ea3a9b538286238a0b36d2ea8600093d299bd4f00007918318c17c0498b4549b69f9bd2649065e13d2b33866dd43a0e52a779b049095adb124c9695d37a6d, 0x9c57724623b52868400022a8b399232940003c8c18c60bf4fc992412d93852f9b051e0007918318c17d27a78a7e4ca3fa41455384ac9b050c97d4500099b79e909bd50c911430009c493d29d3f8ff30920d434aca1a5e507, 0x196625a72950014871cdfcc1e1302bcba06f2f4ac4d14daa54fc1a90dc936afca64cc6a400639bf893d2f90f00e39d2353d9269352d4f452a00243c814c49b4000091e49b5451a149049087a8f01e378b7a5f37200e5e958, 0x49f44e932960dcada7755f49a60130ddc56f4b522a9500137e4ba3c56e0031ce28c1f7f12705798b3b926cda9da91922a66a8d57d27ab60007e0374eeabe935334a652c000049a13522f0bd0e4a4243cc04db9dc91831d45]
private def c_0_2 : List Nat := [0x3165b129c9f48277c04800c968e94b000c500314a800c518a8d480001268690dfcc1f8e42b84c352390bd0bc52b49cb990f30136e7706e1d67e28925f4c54f4d0800012684d48bc2f439290e39c1f7f06f1b909815d4aa40, 0x9189052306ea8a93c734f9476ae0000581805f5a91a10018a23f52197817c63183a0e1606017d6a462c002920b0160000093425471447e352a56871ec0dd4865e13dc577567755c1e541ca524849a99adb5569db2994b257, 0x134671ac525a9117980004538d628000c832cc4abe94e1b9fb8581805f5a9ac40001a06718e6b2af8002920c8190000f2c7d7bb0a674482af0005d51bc03c0498b3734842f8c63063c8d0d077f72f12400397a5624a4a7, 0xaca6606bb514da00007dd548093c96d5f0ae13130b040008e17980fbaa08aa2842bf1259230574db3491ea6d0001906598969cbf00025f4af53d7a0005241ac35800c0e0dd62605c0c1ba5386819c639798581805f5aa2c4, 0x48093d6206e608390bd0bc470602642f40d7594cc0d76a2c6c0061da26b10002b8ce4024c5dd58477b2f680f1c58470961357818affe02c07811f3619c35871620e42f42f11c1809913043586e5e8bf2f85f2be97d936b04, 0xd0338c74030b0300beb5463c00136ab8ce4024c5dd58477b2f680f1c584709613578f9b0ce1ac392e92024fa4e4b5620570dd57d3331b2b12525324d6360000498b5719caeac23bd97b4078e2c2384b09abc7cd8670d61c, 0xc257b709abc4da43dfdddc48093d1c010a4e4b4ac06e0ae2eeafa4d4cd298c58005719c80498bbab08ef65ed01e38b08e12c26af1f2634c6b8db1ba6d636c787217a1788e0c04c89834cc35a57a7c6606bb514da0024a674, 0xce6c8400244bf0c80001aa35c1c46bb5a6360002c0c02fad4d5e000a87509212b800132e6218b4da002444824ca62c000093177f29fd2148217c631831e5278d093d28602400009317754078de372ae3390e297508f08dec, 0x19c338b4d00120e414bf47d23925ca492299929244abb51651a506900000222a008002909512497b2f6defbe37d6fbb472d897d2bd4a68e0029232064d240acb47001422914bca0e90590d249ab7cefab20beec98004bb, 0x92d23c8491895e4d2449233611f23a9672e2624cb4c8d480048320d49125d2569d291a7a66abad38004a492294922242a8b5192834f00120c83524496d211f4b34cd3b11d4cb20699532238a3759683a5769b75405b4e, 0xa208e1a723d01741da6c844af26927a44a7e4bafc491bd88faf6cb8bde992f8ca54b93caf9df6be88dc005d5c100366b00ba4897d25d2948926a7123701600243ccb47ad380048369041a9234e98a8e283b4d6a575405b48, 0x4bed480034820c8deea80b0188dc0023720d491a43526ac40d32a389108dc0024b20d32e8d25793491248cd8474d5800106a4341da6c7e90895e4d24f4894fc97542bd8942f6cebbdf7cef8b5200041a9224ba42d22414c5, 0x47e90a6ccdf4b8d20002379894a293d16913241a923d4af33262e3201e6a80751a4c14929f92ebd97b6f7df1be7526fadf7bf090a9a25c9253651e00e000d211bc89920d492be3290946a5e103a0e8e11b800bab8200680c, 0x943512a323e6ac02e54d5e978c868380b0000388352446f3112596448926a87b564aed61ab000a494969080f3552128dd3f25d2f2f6507bdb7bef8b4847120a5fa6047d7ce565494bad60004c54c17cea4df54bb7de7a5f8, 0x54683bf797987246e1a7cd865ac00001320837488bf94fc97132a4349292cbc27a93a8394a4db6d95c0631966255e31b68eaf90700e2b34366aa3f43392d1b80000802c0700046f31007106a434969250f49659122242, 0x372d7b39363c83771b3e40ce86606b863196625ad0630018fb1fb67001754a8cba8460dcac5ec2017b527deebe043ef95f36c6002ea80f6b054646d24a4b9bc9e96f49c528929f8abc9b6db18b90ea5a5224b9513bcacb5e, 0xbe77c9bd0000c832db137a0014ca532556f2000cc0d76a2d4400517a9e91d1b800baa03f143e6c3386b0e0631785e8720091d5875fb8ecc3e8e0fc4c599893c3690fc406606bb510da00004c829101b83695146f754078de, 0x71600262c82a652993126669d45122b8b00153aa7a5570a00248cd86f6e7527c9a9c48edbd8009233636bb7b0012566e1598fd487045e7bd17aaf65eda6755e444bd97d29c388d74768f9304c16f297a7a058180de8085f0, 0x486e8800632c1179dbdde6742000388641c8d7daf8001ae2f065b5f6be0024acdc2b31fa90e08bcf7a2f55ecbdb8ca99d57be1512a2d2ebe495af9b7b8e37d12f259bece16fc25f0af595304ee7168e11eced9a499922d14, 0xc118ca4acdc2b31fb0b619c35872f38debb576e99d576f4e2eee5dd6bf77e662387ee942f12f4bc9595d0a590989268a3a24bcde800238a432566e532744d3a693a44c9299d10009053151eba40018cb045e72b31fa3884c, 0x6a34829f1065f8deaf706d0012566e1598fd486f3e08c6548c6f5dabb6deb2038b6f608aee5ddbbf906f0b7a0014870463292b370acc7ec2d8670d61cbce37aed5dba6755cb1a5ec414c9c2e1f4bf7869cddfbbae2c00521, 0xa49495274c401f7557a565744991d2d5f49ee880049aa4949524d4b6fe9092953c9b4971d2800a9955d32257acae88005d51bc03c318bc2f439004e287c908cdce34bd98d6f6e36c6e1b4374c5470fee019800d68dd7a24f, 0x2f0bd0e40e2d45a88001785e87225f4af529d318049355dd40009df2a2aed5e730999d3000baa3780786d01349292a4e3d86e4318bc2f4390374c5470d3a83bfb9786024623da18e8835cddbc216c358000d6d4435800, 0xa4a938f61b91785e87256475c996af4c490293d1ed39bb8bf0c04db75c002b2563baa3780786d01349292a4e3d86e4318bc2f439262a38a0efee80cbc3012311ecc474a991d7000a49495274c401f7557a55fa9893dd2ba5, 0x1785e9a8055000024318e42f42f035dfca7f49292afc570024000631785e872009baa03c36d24a4a938f606b750eba66565470d3933d079792311ed0c988992aea4f04b4fa38afc0441ac000636a21aeea8de01e1b404d24, 0xa4a93936c8d97941c9e94ab6d21e8d2966ae5666a9690da83a5624b75c0002ad210c749292a4e4db2365e50727a52adb2960172c03586d6ae000340ce31cd6c36800951254b1c9194894c358000be318c1b570c600149055, 0x94e1b70710f48093e93527abe9392685794c999ab8000ab48431c8d97941dab8581805f5aa86300015690863a494952726d91b2f28393d2956da4148875c62e40a966ae5666aa190da974b4d49354981ab8000ab48431d24, 0xaca981d780035401d2bbae0018e7145fcc1e0870560bc198346f5dabb708ef65ed9752fa5ea3ec1d772ef526a4e046f024e4c1788264999117921f3a1a5b2612d0210018e7145fcc1e0870560bc198342acba97d2f51f482, 0x2e64188786da66de6aba504bc089bfbb10012566e159a672f65f4a747cde5bc8006af8a307dfc8477b2f68559752fa5ea3e06f8e41086d928942f7526a4e938264d175e91a698581805f5aabb100124e4c24c4cf55d2bbae, 0xc1f8a31cbe69740ddabbb1c332fa5e8eac348f8730ecc3893f0e90f0db251aacf47683ae49c984b413313e260aa001bd4d320d49a93a4e76800031bb1c7383f143e6c3386b0e3f70b0300beb556aa0002acbac0000dabbb1, 0x49733644d208e2d45d73bd0001b69252549c18c07dd54855192235749eea28b8d376200266c896aa56527c7e6ae0028b517a4147d32b55000546880d30da0005e17a1c97f29fd215f83caa1d42a494952106300015431dfc, 0x98abd11c1807f6f00003bd0db49292a4e0c603eea8bc2f4391d8bc04ae97dd44a89de34dbfaf42c6601d880077ed4666565a74d3933bc000001e9bbbf00018eea8de01e1b4dcd25a482f0bd0e45f9771d8980a5e926aba57, 0xdaef5d8bc0782f2cc03cd6a33311c34ea0f2f24623da19312722557441b40053977e911e680077a18eea8de01e1b4dcbfb471316660d36a204de58000c6d5e905396a2f0400063baa3780786d373496920bc2f4391d40d3, 0x30136d1c3f780634da88140280003180f0db8a2eabe4c698d71b6378477b2f6dee762d460181247034e62bb100018eea8de01e1b7141b91785e8724cc470fee609801a68dd7a24fa40de8833b100018c5e17a1c949292a4e, 0x77a002f98107620003180f0283ca90e28baaf931a635c6d8ddf3619c358706f1b91785e8722fcbb86026da387ef00c69b515e94fab2b040da00031dd51bc03c5e17a1c81b7143e47cc6e71a619c6b86b1b61cc6eec57e5dc, 0xbd98d6f6e36c6e1b6f85f276234ddeb518060445d980028000795210c62f0bd0e477b3ba7098021e77d2052777a00031dd51bc03c79521c506e45e17a1c88e1fd9805e9595823bda7cef4002385e61081154592c91933b4e, 0x22244b3a3840014871453f01f7567d11222339a8e498ac8935292574bf53888800a438a29fdd58477b2f6e0022490293c3e49b24c89000a8aa50894872240002c17d7081b4000e42f42f031dd501e05079521c50f9211e34, 0x918934efca6926f067d23b473435e08004cc94a7dce6472f040000fbaa38b096111c40002c17d700e00004a790403eead21c512e88795848093e9392dabe9342ba6694cf00004a79049203418ea432e81b8032b0bcc36cfa, 0x9125ce9080390529e5acb19789e129d07ab927d33321a1e91926d2d7a60025acfe2b2f440055cabe5bde5800a7e03de0614c2638a53c82008f04accfe2df56eae266a1f29926bc10000129f80f781853098e294f20a5f4bd, 0x4d6000fc54a49751df0800a7e03e413849aef030a05f30784dc00e2782561e5bd12df56dec266a1ee100053f782561e5a669ae4f4a55b694f20807dd549a77eab3d84aef60001582d952676a9693ef4d299599fcf600049a, 0x10a880fbab9bcb7959abc49677a6b4ae92282c944ca9564c3e500060c2f95101f754ac4bccde5be839f8abc495c026b491251072554aef8d0cc7f7c6000ac4bca0e4f4a55b6454a58acce0a0a995f18003f0f863fa6b, 0x19578653e740c86255f0ca0000242a814a7f754078de70834ca8b63373485af05f306f8c023e570141dfdcdd9799d25ec8c48d51527cf92008edc20000094fdb1b5ea42545f2cbe97b231f390052893df28004768e686be7, 0x27a5bd2714aabc86936db63169554b4987c6000ac4bd97c00c995418fd2664a6740d063836be720139927a5fa8d5912b25d9261b4003840121540a507979506a01b6bb8329ac4c14909064a358000e12ee05b0121540a0d3, 0x578af9da3e794e9067a5211d726249a5e4b555e6490625a1b400151911209da3639a1236923e32de496af3e13169552c538768000a880fbaa378dce41bb832cc4abe7c79ca5d0376ce560803b449eed00015190523692525, 0x7c2f9c0035ea494955c3e3000d603693d2956da84522974e100485502819065989482af24435ea494958d92e49cd1d36abe41c038acd0d9aa8fd0ce4b768001ac3840121540a5402646d801cbe97a562ee0ca0da19065989, 0x2956da84522974e1004855028545da499928f8d2405f18c60c925dc360e00dc8de37b50d2b3e74dea3d453b4000490fc54a9851fdf7a574de8a9f8a6f0019391dbf100130a3fe4c7de0009215137237a84522cde6f947925, 0x1a632990c8294f2652405f18c60c921b0700f45f3a9551efbcdf0140000242a81476834c36b58a1148a4105f306e01e8a9551ea29f780094f20a5d16f79756d333e7a1f27d26ca652d3b5f38004a294ea33e7000d603693d, 0xa1b3551fa19c96154000550c64c94ad3fbf92664a3e349017c6318351e492ee1b037ca28368000c64ca5e50752b4fc048146426524cc949049202f8c6306a3c925dc3606f9450550001540a3846b01b68413da4452adb3b4, 0x8fd236f3e3ac7b8ef1e20e00120a53a48bb8f04650009784f65d16fa0e528a8db632920a53bcb7cf56d24266642f628786d0017f29f92e0c64ca5e13da0e52adb0550da1906598948322292525636939a3a6d57c83807159, 0x12050318f2baa03e62ccc328d44a8d5ec7c40f39564a49495d406d0000240a055baa03c6f06d1c85e85e0f298b330ca3512a293d2f9b9a737717e1809b61540000fbaa1b4db158194651f2e41bb8d9d0724848325036800, 0x1d860c6305fa7e028991bd4832f09e925933252a1d072946c124256b6cf85379b000190af380a014000fc0caabc62e6848d6bd49292be39784f492d3f49c19065989a0e529f0a6d90eafadb2964343b0000ea1d832800055, 0x3f13e917a1a001576af1f8454869358e6c973e09edb62943980023b47f435358009c132d2a24648739e504e6472868001513f157aea80f41d2f50d66f24a92135a1900130a3fa2f73a8a91dd05a1a9951fd0441c0002a86d, 0x141e5e4f92008ec730000ab20a5385f18c60d241a124941dfdcbc36c1b400009028154368e632920a53bd1491500db158bb8f042a8000da154a89f8abd574761b0baa03d072191cc9910d2659332dd20a3e7ca3980055e, 0x300d4532d6374a990760000aa0240a06d3285470e8ec3432f25d5076bcf8e9f9870c832d5e06d001506a048dc38f9b0d619342000048140da650a88550be318c19a1a0f3ae5e24826400e5e95892839920a4f9cab151d8ec, 0x2f43902aa380c77546f00fa0f2f23f1b97f660079524a4a939d448c69c8f66250c1d8e88d0afc4ab390d8000acb4fa902674894e8d08000aa1b51c5079783ca9252549d2311ed0c988d385e17a1c818eea8de01f1f8dcbfb, 0xa4a3b12748c69c8f6863a20aa0002a86d47141e5e47e0c603c5e17a1c97546f1b97f6600048143606517a0f2ce508d1be3ebd893da8deda7d7b97e20e00015436a38a0f2f23f06301f7570ee1c360f9b0d619360000368bc, 0xda65260e30471331a8812c62048000bc2f43902ad21c1f7f06f639c506e662a38990feda89805e88de9024f20cde836800c518a4318000120502a86d1c85e85e0631e48e2ea80f1bd41e5e47e372fecc01b0328bd107524, 0x176bd26435177b5957e304a7c0480006d02415690e0fbf837b1ce2837377008bbd6a23b0000121785e872055a438a2fe009028652608ca4707e12790f30136d7e0eba8a1b400055a438e71460fbf818f1662dc5d8bc04814, 0xc1ef931a635c6d8df3a31e2223b0000120ab486fe3c094f2e8ac4bd06f8e71460f7c98d31ae36c6e378dc85b0db9d18f5e12101b4000120ab486fe3c094e1906598957c1b400055a438e71460fbf8390bd0bc0241b476180, 0x329304750cac60d8f18ddcce861c320cb1d6af95e4989273d12d627993898368000ab4865d0122b000c1bdfc94ef00340ce31c1b5798ec1e53e88906d0001606017d6a83c80006d02415690dfc78129e5d1580060df1ce28, 0x2800159ab41b804800009024024000140ab486fe60fc518e4318de3738b316e2ec5e04836c82910650c96306c78c6ee6741ae1c4c3864196d68090000ab4865d0122b00df1ce28c1f7f031e2cc5b8bb178de3720240a06d, 0xb2f62b4726eb90290d7d8c03163542d8f1511cd498ab650ab54d2cc17402477d9356604aca014d2cc4051ab911823580055d4cbfc0d0140009a00d01a0005794e1b13ecc3c5c0b76001540029ab2abab3d6a15742e359afd, 0xba831f00ea00126644241174001434e2156000ac48c1480002a863a181b40005574941e464bc0c6002414c5470154002f1b16ca44381bb8d66343aaf03ba233e9afb0cb40100140a03c6c2acf6225d00e80011d5d73c84d, 0x9b43c800006a436d6c5af11e52f0b7d07a7e8e120d0d9d48fd3c4fa210000765fe1563c8005fe9c55023f24f4107149c4ef3948302ebde1d8000365b5422bc6c59cd00d486414a7148920b7924a7e2ac5d25fa34976ab1ca, 0x21141e864bc1492311e8ea0013f80306da422ed1c248148490841080016d6c5af19df2d4e505d4186dcfc8f27aa4200026824c3c8000ea00d486dad8b5e242265d0c1e48e075000a182ee7f0f22df4fcdea419c350d2ea56, 0x581434cb2467cd00c19dc44c448524bca0e49a7f16fa7e2ac5d25f3546b8f9a348143a80017d3aa87e0212600074c8b17a800448005c60363e084585b31a1d1aadf0a0444002f1b16ca44381b0296908400000c1b4754fe, 0x4bf50e7551a4ac9e12ecfa9b48fcd70003f474d019dc8b46480000f49e97e711870000f534980000bc6c5b2910e06d372812277216fd672260000306da42bc6c5b2910e06ee3598d0f6147531120f5a157b01ace9cd1a911, 0x9263a8004b187a92e42bae4b6986b28e942d17d07000a0f4325e0a49188f4d80000da61c55dfe9786ba839ae0001b4c38ab4be6aa90d3f48280cee0bb86a7cd0b19235c754fec5f35c0028686da42290b7d3f37a2ad208ba, 0xb9159f442a055e0b08990865c445922b45309cac3ea3d327708eeaa300b356503b146c399b2ec5924310195c35d3be6355f9fc6c05d9d54707f5240a496b1809213d36e86d171ca2956d90729644520643a6496f25d2ea54, 0x48d2c65022235c000d712452d2c50752d4837724fa5156f50ea326101e70a429ae00091a4fa434a32155ba6141c002534934cc951234b1940888d7000a494952710c00001a90af1b16ca44381bb8d663438390da3a937281, 0xa42bc6c5b2910e06d57e8835f61ae42a93065f4cc27a18c35c603be4680011fa39a192f91c22f0013b26124b43e00009de1434002cc68797b2f82b2190017fa714cd2e71fa4524493724527a4b9de838001ae9db36933254, 0x4689bd4552b35c00133264ac926123674bb9779435e0514002a3de6bc57914300041d6d6e358b5e2ca537d6709b61acb90835f614763114de002cc6870d2bc6c5b2910e06c1ca73540cb88882c54ba8cc797b6f89bc00006, 0x2fe0024c4e047aa3c001bda8694545000a0f2f2a05419aefed209b91bc6f6a1a514680027f55f98d3bc75006a421545da38490934921aeb6c5289edfe41c864991b697c562ee5de94d24cefde04cc9521aa1aa5887d17cdf, 0xb0a0e443dc84f49e6e1d98d0e3c41daf62c09f1680f458e4858fe00a421419c17459e0a98b1dc3065fcec1f535497cbf8003a65e8ec5643367d6071f500074cbd1983e7038ec0009fc8e283d0c9787606123d2feec2460c8, 0x35d43285a3f43e99a7f006a428d1244a747b29b43d980df41e5e20ebfc3a978d8b65221c0d8394a34be6f2614b55954797f48bae138c8bace15939aa065c0b35197b32adf4fa800b16bc594911ace136cb9afb8c06c7c108, 0x3eb38d28a449929864bd650ac5ff5c271ace9cd5032e059a8cbd9956fa6b80055f9df318d750ca168fd0fa669fc01a90a3449129d1eca6a0f2f2ff501a815067ca41514378dc85bbc5790fad304bd362f31f500157e77cc6, 0x39aca443db5b8c0e426d86d70082cb9082fe3c4d7d850ba1b258b11426831f017f0018e69080fa7f46e9b2413ea00343d5fb313be631aea1942d1fa1f0de99a83cbcbfd389074fe00d48578d8b65221c0d83946892253a3d, 0xa7e906a1a561769366d49352c97cfa9aa03771acc108307a6ac29d861b2c42827867cd027522624c498000061d44300e9ae30e2aeff4bca0e4f4a55b6a426f69fa41a869585da4d9b524d4b58b5e2d492f9aa1cf558e51f5, 0xa4a939ab51a90299513000b31a1c328394ac628ce21371d59c352884260001438f4260025f8042521f00007bcee1f03d80000c3a88601da42bc6c5b2910e5ff44687ace9cd5002c648770d71871577fa5e50727a52adb1bd, 0xbe37ccce598d0e0e5130044f8906a1c944ac194c55354bb525c72650d52d554a260008aa52491007422914ba00894e4d4a304495d31a41a31495ab24e552002925256ac9393e000354858f9d4197941f1cd2147064a924c5, 0x948aa528a26578002aed5f4c08980000fa867d71c80d3559e95e85c0ce1ecb88ee4e4279570875eba1eb3a895400b14e67d648abd74a1344d29154aba42600007d36a8550d30251abeae80000fa7f8e690a9525d7b2f6def, 0xadb6141eac8b2228d6491c11abb490aec61cc9159aaf01f8e4d554101a7d69fd213e72f10b24137a64a838e7a860125f87c0d6958328be39484e9a8b91b6af03539b0fe699e501c33cda80e0005240700e0009760700e000, 0xa872f09e9aa4ad41ca50bb1cf6d926d56927368e52962ff59d39aa065c44493272d33aaac298045c8c81db3866c070dba1b8780700067ad0f6615ed670b819c3d9715d29c84f0ee55c21d51289073aa81de7db656cd5002c, 0xa1e2eedb24849b55a5325752d334b4c854c2ade81a5147e8f243245a5a2fa4fce647a07000615a21485208be001312864ed1769343e00003a01a90af1b16ca44381bb8d663438391d4430d71cd30f4fcde8ab4837f92fb52, 0x4a725a48a632c759524259aae4980047f949894b1e24c4388890800c403aa6e4ef2c729248a532380014add53538ad2bbae99b38a42c964883a800628c2e2f800006a420723f1a952b442add5c9784f715dd54cd41ca507c, 0x17d8670de1cc3d1fa5e507038076c5af1238980931ca4af38a829c54712e4db97f3244202e9381e4f88930005e362d948870376187c699ace648002f152b62ce2dd53951fae322e4525fcbf80036e86e1d97f00137277921, 0x27a52adb126c96a56ea9a9c560700e806b16bc4e52579c4714cf2384545fcc91080ba4e0790f200162d789b71e4f88790009c5334a8d0da0a8fd305044cb3127eced49b36d283cd77f4392999e00001a9095152a6a715dd5, 0xa0e4f4a55b6444af12e2be96f43d32abc0009312e48657c000dbc9449084eab24d57800265c8752c84c001ae52d38265a4636e00243c9848c6b80055634d880739a60013d94b4a6926954d3000aab55d2417f0011fa5e507, 0x4cf59532a60abd3e13c1a600137a64a4424c0000e006a425463f0be352a565e13dc577568394ac336db0de1cc3c49b258f29b93bcbf9a64bcaf11c50d9ee8fd2424d9a943e65a6586a94295a5348943879000a425fe3f4bc, 0x9b68fd20cfda7e61d5f0009892054b2cd00088932c354aab1e49cda52cb1c0026586a9069fdd53eaaf12bd654b899252ac70013727797f30e9e12f53f1569052fc3535498073d4757800283d0ca172f11fdfe99b38a80926, 0x97d9d253a3e4c1232b2a464cf2617b00049696a64af500093690cbe916af91c24e9e93252d2be0017fa715219db2991f23a2b122d1c24ea0b30a64a7800f579302df00192d112c759aafa76ca652cb1c002be49b2b51c50d, 0x4e6a808590b000abb3cb290139ed58d77ae8ca980000674c1cadaff0017fa714cd43e9e2af2f55f93d11c2fd0011faa0d4026437aed5dbbfd38927cef99b362f3244992ebaf22f6bc5772ef5e05f8002ff4e299a5ce90a48, 0x3a01a9081bb6b71ac5af121060cca17db0a3b1889075fec90ee1ee3ab044be80020e6ceb4040602bfc0008e5fec033e887b696c957a735416cd82687b480b2c2b24080100002af216a4d820002b5a0d92577cf79e443909, 0x30f24e77cfcaba8e57e2f52fa000035210383c963db62944f40eaf1b16ca443dc6b31a1d6fabc49aaf97ea39a1a8e099187abc5f6c3192acfa22c2a735400b0c02696480ecee1ee3aace19b2124067f62f17d0008e09901c, 0x4bf4fcd51f5482981328e7a929766dc94470af8000f203801a90ac7b6c5289edfe99b388be8a447143682a659888fc930074c1578c38ab2fa000035210383c963db62944f6ff4cd2fa9961ad05aca905232384c94fe5f158, 0x980d55e14af75580124bb34fcdc85b600002eadd7600000932f59de87d2dafc3f0981d7124aa69217e8003eb0d52ba41bab4fd7e00030e9e0dec7f488bd4004e224c01d33d654ca982af187156b7c0066f34d33492987, 0x5f89958055e60e002715034cf2164b2445fa001072be34cb7e77cfd4cabf282d6547099e5b2df00061d7ad3f37b3a520a56a86b7c0052134cb7d7ecdc43ebf132b00abc61d2fa63a7e6aa8c241514ae073d19a915252e263, 0x496af8001875ea97cdece8a6a9595f0008ff29125a6300061e9f9bd1569052fd43a6a958d30001e40700352134c5f5072be4c6b7d1fd0d470bf583a5f30e6a8fad3f4c099520b1b9295252e97d00092120c94636000d34ef, 0x3f0af97e30057c00277a633f0afa71504ac88fd301263eb0d6b2d054c2904d7238a7e8f2ea8de94a6e52cc91bcd2b2f2248bc577af02be0014351c2be9c540eb22f59df3f1319f84c29825b2be000afa77afc6007e23fca4, 0xd465ecccb7e0ac0000e01d00d4840ddb5b8d62d789083065eac28ec62241d7fb243b874cca0ec0007b8ca40d3280028623d47402004000a7e6f49924151f50d2b2be0014368600847e838001a641caf89e94328600277a63, 0xac000035210383c8be94334d3be83a0ea173e65e1b045f506a05fe43f38a809264c159530abe1bc6e5fdaf6010a3c760569172952625994d36129008001663438560e407578d8b65221c0d839b0c3e2b3a714e6a819702c, 0xa860200022294125126a459009527eca652c5ec004989c0a587600001001a908f22fa6980e01da817fa825640ac8e15f0a44326da5f1589306ba1a8e7928981135dc49b578fc254a8f4b1378560013be86d0547e9810f9f8, 0x9105445f14a4c1866db61b4278708e61e238002444cc4703c80020e36015800006a423c8be9a60113180400000d4847917d34d3bc0e1430101589e94ab6d92cdba1386a3b0bda38a1b36d1fa48a093f4923004af57407a54, 0x3f098cd80004c15912fb009de5f40010c99749243d1a2385a692d212a31f85f295a1f2f09edd5a0e52b0cdb6c3684f0e34fc3c5ed25e202433d53323c94a48400524a4a924bd80021946a90ccd9ab31aff3523608e12f93d, 0x91b38ab22384889627bcd8496470001b04bf38ab22444b12450724b432000a8d5741d905b3e72a485eea9ba649e4baf65edbdf7c6f9df5a8f7dd29df841c000a8d3fbdd75527ded9df2a2aed5ebd899a11b982f6838004ef, 0xa7e4b89080d2d37bef8df3beb526fba5dbf12b12117b2fa84c004929b28f0be800bd97b4b4800218158795244bf3367116948925a488072f692d2c5572420009090c99749243d1a2385a6908f22fa86509a3ab6c5289edfe, 0x1e4980d52134713548e26590331287d242433bd8024b9c5245222190004302b11c1e499640cc4a1f4905213d2956d94b2134c06a890cef98cc0125ce292291109800219312408561484f4a55b652d43c79525a49486af35e, 0x25d4fe90d40bfc8bcb4df1bde8bc0053f9c533690df3beb3aefbb20a49229209bda8727929a5647130a4ed059b68ea6d4e04ba8bc0010c0ac4707926598884d1c50d47f3553021959b6d8a513dbfd3880392643200086056, 0xa4802290cbc27a5668394a0163cadb49552c83835a5835497e448074892580e00000d4840e008a49494860561e447132d0f98920509a389aa866af187a7e4b91793d2956d94b121354034b4defbe37cda416649602000187, 0x6e0bd8005e5bc6bd400525a485ecb1d572fa9612100792d3791d2cd0000200ed8b5e29bcc91080ba1b095acd4de000e51cd374fa966800b16bc4e5008374736e322e46487a2126f00141a682382cc002af00621920662151, 0x5e26e8e681d037a1c8417a3306243612b63e1c02d37063e00178d8b65221c1ca7a4f236c660bf778c7c0058b010bc4dd1cd65221edadc6b0a1b095af64e759c26d9735ec45089fc63cc78001ba256f698f000011a1c3805a, 0x47b332c58085e2598dd1cd03aca44381bb31a1c1c86f640420bd1983121b095b700b49e93c8db1982fdde06c001a1ecc06f00d4969206021807578d8b65221c0d839b0c3e2b3a714e6a819702cd46610cab8c640002c5808, 0xa481800ed2165221c0ddc6072dfdcc5e648494cbeab7a895192e549a657cef8def2d24b86f1b90b6bd52c4f447ec798f86c4dca0489d861f06483805a566ad2b3a3243ce446d32e88a1f4a9b8c78a6443600000c43262481, 0xb68f8dcc9c1bc66000151abc97c8648198949692521ac8f3403d6392c908be97b4b979aa4de5be778ef885bbde6e4b48de25c66000151abc072a0a5f00c4328fc89a81234b326f9892051ecccb16021789ba39b66343d25, 0x2f562d78b29b31a1f3e91146aa39700506488ada01d33c30050ea1d00007578d8b65221ee3598d0f618c9567d1161539aa03009a41603b648ce19b1d33e6785049fa42d1715b80021931240c8d47b332a05412a29617a998, 0x702124702f60e000003525a4843240cc42a35780e5414bf2351eccca8059937acd2c890836244a8d512f32f1b16ca44381b072662a4a5dac94f55b97a312876b3dc8d709e93c9901a02fc663bb320002e301d2116140d989, 0xbc77beefdedbbb7b2ed92ebb575aec15300162c042f100d234b31ba21931240a3d39b66343d25a481800eb2910e06ee3039484910be8252f6e627a23f63c9b9409132117203805a5303e0c9320acee451921e88acb8a9b8c, 0x4a94eca980074c7e005b980e000081ba447a9964406c0005440310ca4b4900401d989206af01ca8350246a5f2cc8f66626f59a592f306c484912a2025a8ce60c80709e854d8f2b72100700050769b2123f5219d77cef2df1, 0xa813aef9d8b010bc4b31ba3ea54692d2403b48594887b31a1c1c9cf4be95cfc55d0e13e13217b73a54e6d4e44b57c64b5ef4845a66cd3125c164e29904dc44c84066568a613939723a2353e9530004e0a412b7d264000255, 0x90f32c0e151a48020be97b2c81c12fd1f48951a9ea553300000e15100c43292d249113307916669d41e5e5409181b0a9d203435952aa644cf36aaea5c4df2951f4964849129895300001886488998d380e0f2a0f2f24606c]
private def c_0_3 : List Nat := [0x65221c0d8394dc44c845c85683e2b3aa065c0b351999308e35158000385440310ca4b4900426599721e8d198484590bd9cd4be87641c714b752aaba5839a00125be1aae9610e80021921e65d24a3eb35259cd0000188651a, 0x4fb398bd18e312c4483aff64874cf39e181e5200058b010bc4dd1cf65221edadc6d0f614a412b4fadc58885a20e9ceb456760252000540a831f8a41cf42a97d2bcef3747f1eda7d0016634387200d4969206021807578d8b, 0x61c74dc09a32eeeb0300009765dcbb80003abc6c5b2910f71acc687b0c64ab3e88b0a9cd501804d20b01db24670cd8e99e73c2824fd20d8b662400006219235a7166a340200e81bb6b71ac5af1b31a1c3922bb0a4aca4192, 0xa08c19f3400e61cc001d322c5ea0107300162c042f100c598dd1cfb31a1e92d240c0075948870377181cd864e43e0c9189acfa2138d8546687a73273540cb85fa8122761d1f85a0e69a4162b359f40223b92076c90c207d, 0x4a94e243ccba4b491211642f762d789cf01007690d4a95155ef99598e37c6a048dbde599a71693744b8a40602101ce991c53201800000803a06edadc6b16bc6cc68721063ac292b4fac4483affad0c91809e7ace4451aae0, 0x4894c48b000a835012bb3bb16bc4e7808374076e347193696a6d254a62714c81083248a519a1e8821f40001c00c43292d2401054d329cd99721ccc5644845903000b4b71c4300002a67340e2653305440310ca355912fd5d, 0x9d77ce83cbca804b8a453c93520a62b4e0c60700417b4b8e626d2522a60012235729000290d3f25d7c4b4def25c0000310c0c015683cbc919502a0c8298ad38b306303854692d2401097d2bd17abe7e0384f82f6e743ea42, 0xc4303048298ad382aceb0c60700449a6ff1c4bd8074ce96ab2d3c9b49612a54c2a6000031510c015675df3a0f2f2a012e22c432414c569c5980e525a48908a453c4c957ca9a6fa6254c0011600d4969224221854430055, 0x22c962790600009952ed4c22c001cc4a40172b91f070000180b1d574b01800000621949125a6f6aa18000006219490041510381824105598b41e75b4e9797cea048c22c4b8a9a4f6af57c382642f7596b1a1d038000a9916, 0x114843025f4af535330700fa909225172a69969d87000054d2ace42a600128241a2e54c00541a8095e3f25fa9acec044710fa9691f4da92e9503e80000c430c590347141e5e48c0d95023f166011596b1a650c01c13354c, 0xa0f2f24606ca811f8b301ca48020382644cf2951f496488610a45206aa4b88b26f4a73c8c4df4bf77dafd5f90e0001cc4a495e8f8c4800a815063f25f4af534c200000c430c590347141e5e48c0d9502a0c7e2cc07292d24, 0x4ca520000060e05ec8618b2068e283cbc9181b0b35244c899d2e4f29b4459aad5f4885208b0004ca9569d1480015023f01c00d496920084de93c8b49c25c90afa5f8bec458001894a51c648caf47c4580000621862c81a38, 0xd81c0bd9164becedcc37f4cc94921244abf369329534b94ec3800000c1c0bd90c31640d1c5079792329200822c610c4a444a7225cc11600052248cb847c6240035548852005ca8308001bfc919b08ea864c49968e282cc5, 0x49753aaad579505664696647a6ea662cd39e1ccc922946687a209530000700310ca4b49004070a1f3124086322c93e8b2442c892ea74a84b51c438000a7eae1281160000700310ca4b4900452131640d1c5079791faa0c8c, 0x4845f4bdb984a54e2ee05b2040000310c99721cb217b2fb4929281c0c645aead1a01056638c8d2048f6aad4d99895130538bc216c810000172a0c48005e362c03524a4a0708607099618c8b1c5a3521c045c6a2c910b217b, 0xc645aea95349f1f85f4bc27a5670cd0729402f0d8f2b6d87130296c3c1af1007000001a92525038430384cb0c645aea8dea3521c041533125648147e37254c0001c00c4326586390e020c495991a8f666260bc349692102, 0x2f6971cc4da4a47340010ca4b49031a3d22d3306f260373784c71040b66600053fa72f35ab98e00043265b4eac818e6626031600005c952fa0008648c90f2065e18b20741d1c1530000700310ca4b490045210e132e43d1a, 0xa62940bdd5f7309983600000c54c360082181c0be95991a599bfc712f699c3e86c0001c00e006218020be9598fd506a048d4be5993798b331310e69488e25ed3386039a0000310c9880700415991a62c38525a4890a9e531, 0x3737843618e04495cb2471a9c96830000bb816c3600000c020860702a65f4acc8d39a07292d240d81f4a44712f699c3006000090811546a789413255f0fa000040062181c0a997d2b3502a09cd039496922570d890811546, 0x31618e6625722c9806f5e13721b081104045538b217baae1cec3192acfa22c2a735406013482c076c919c3363dc74cf3a123f48362e81c0000180410c0e054cbe95991b502a0c7e39a07292d240c131031a3d22d3306f260, 0x6fe1cc3e80000d4840e17f4bc58d244db70a1cc0058b010bc4dd00f39e076e31c5320420c922946687a20870001066678600000200eaf1b16ca443806b8d66343d24a4a4300e0702a65f4e69598fd506a048d2cc18265b4e, 0x47b36c81000a0d9bc300a447018000008a7f75407a570fb1f8f59590e12543e800a7f75407a571bc07004006a4297cdcca82b22924607d4708f6833fb9c9310382485e94cd2a87d0014feea80f4af2a0040060c01c011545, 0x18305210381f5208080e0a54de9024886aaa09f501b46a5e15924b41d378e722c4080006baac8a92ea389b645800006a420703ea410100294a9bd57150d2fa5648945a41925a2b5005248c4cc95dcc17f4bc58e6d248, 0x98757d1e4e04bb0d67819021060cbd5852569f5889075fec90ee1d332873400598d0e16432a5603abc6c5b2910e06c1cd861f159d38a73540cb8166a33145f9c119000007004006a437546f25792b4ccaca488fc410dc948, 0x97856530256a0f25651ca21769bd1c25d57520e7d4da4c68e88100000d4840e07d4825200529537aae12f9cd4ae4929524839a000035210381f520d464ac0200e81bb6b71ac5af12ff25699d322b29212f0a491922dcc251, 0x3801a90d3f014a54dea41486736a0d404af4ce9924d39a0000e00800d4865e13d2b341ca549594728adb2389b6921269249b495d37a96354aea41a6339a0000e00800d4843ea410c040aa31cd01e6aaa09f501b4694a9bd, 0x740ddc65e366343908b0a650f082a5feca0ca0005e362d94887b31a1d92688cfa6bd680206221407897459e7840001b2f401a9081c306074ee1d3328650002483be73c0010203801a909cd01e52120a46a8a73400102, 0xe095e8366fc927ae6733b73a93e5ea383cf36d2424daac79c00598d0e1651fa4e0380200e806a42bc6c5b2910e06ee3039482918e7cda9dc929cc37f4894553306f3296187c192acf61539aa065d61c162cf32a5f9c39e7, 0x14a54dea414888249920d204000035210394fd20d4337a90d4aa4e011506a033b93a97d2bd154a2e61251639b49211ecdb41a000044bc27a56492d0729523da925fb6c889379aa0d639d0480039a4092701c00d486ea80f, 0x27a52adb0082b32a2afa575f803e9f9bd482a2aa1c7f4ac3b12ecda926a5904800038020035218fd506a033b91497d2ba3b9853257a55f4909993096339adfd1f25192e79c0054e902934e680003801a9090249c734f3d3f, 0x76c919c3363b87b8e9a124067ea2c99400007004006a4279e5e66f2b341c5da482488250680f43a6f4f38002480700352101e7d69fa954829bc8b543a6a9590e8004be95d4ac950e083400006a42070f3cbca0e2ed24124, 0x3802003260bc2836541592ab5005213236d6b43806c2915152320d0007b92bb00baaa55068006a40212fc7e3d656506a090006a8faa603dc0000e01d00d48578d8b65221ee3598d0e652c3192acfa22c2a735406013482c, 0xbab5009200a2b2495244a849754cf70000fa5440e006a431fe6139d248409241e70017570452aa7f486922412040000e00800d484811e73287b904a0d1752669f87d48d756a2a570e12a337dad2aa1f4001023ce7b904994, 0xa8f4612d80d0001f4fc55e2a2070035213ce7b92b97f74d5292f248be64b839af40e0520380002914c92a9480000203e9f83ce7b92bca82b201a9081c2fee9924a5e2a341b24cce73a8fe5ecda4701cc3980003802003521, 0x2fe0364d06b4f08fa7648b9708e92625c9961cc004bc27a5668394a0d70d6db0ec22c1c00001c01001a9087d2a2035a920901f506639bd25d2f0acdf3a0e874068000fa544040063f01c007d4101b31c9715924b7ce543e1, 0x3801a90d3f014a54dea41a86958382486374aa6d92e4de8e2f997fa6741cca27897952e4ea5e47b3683800003801a909bda7e906a1a5652a028068082489beab1630e127439b984f14ce9f53d4ba1c000163aac01a9081c, 0xb819c3d9711dc9c84f2aecfba1d448875400b1922af3f474e2d05c0000740ddc65e366343908b0a1f4f082a5feca01500000d4840e01b306074ee1d80fa0000e00800d484079aaa8331e9f9bd97856520d071ce87439800, 0xc372e70e260c3d880338000e17540681c010074035215e362d94887b8d66343c7e49e9be4a97fa669069c822a8adfe38a464b2292b282ab0c64ab3e88b0a9cd501804d20b01db24670cd8ee0e94068582e0670019e95ed67, 0xab699929d0f0fa936ab4a69da7294b49675c0a8c922e45287a2007b0014863f50f97941c5dc35490904ef87d001225154b97a61ad302a949601e4287b0001c2ea87301a07004006a4292033cbc2b25be8395117c2ef0c994, 0xa571c52324ba7d478152670e56187c192acf61539aa065d61c162cf3325f9c50720001c2ea8de0e619c3dc7e49e6e5379040ce00033d8b010bc4dd070baa0340e006b8d2f09e9592d85be8394a38a546db07b470652773cb, 0x1001a908700cf41b37e493d6181278254772f51c07249136d20a46a8a19c00067c93663438060c19bed68080e07ad278252aa93a67059a0c8ee5ea388337546f0733720340e01d5e362d948870377181c904bb94e411545, 0x700e806a42bc6c5b2910f71acc687055618c9567d1161539aa03009a41603b648ce19b1dc3e680d0b05c05400006c9a2d801a9081c49019c04539045512a2b7f48d36e9f0e744cb152a23b91492a76ca647a1c00001c, 0x50244ec385a3009a4162b359e0ecc533861ccd9642ec146b24a585c04c6b5cb3710fe37db13821840980001c00d4850181d5e362d94887d11a1eb3a735400b1921d33b8034b6541b6b7182e3c92dc2fde3c9d0fc2b22005c, 0x2116140352103806cc1d98d0e4451aa8e5c0140f0a2767cd00ee1120a00000400d9340a803c714ad663438654713feb1d64b16bc6831ba2d9500e501c03aca44381bb8c0e6c32721f064ab3a71b0a8b90f273540cb8640db, 0xac74e638a419b75191ea5698936932a644b95302e00001a5b2a049a00d4840e248010076dadc6b16bc59487048336ea3533a7c8e0e55063740a803cff47722813108b0a17495850ace136cb9af622830fe3d904c002e301d, 0x2106491722943d1002e000baa174959387d017000006a420712400d2d80998d8a4929515230260000364d006a42071240670100982e565a7c904115458e299da74ee328956af026000034b60069192680e008a420aab2007, 0x3892033d4f1761728307b000098035210389218dca79294fc380a40e4918398000ce0340e00800d484ac4bd0066ba49a3bc924002e17f4b9596b1a600e400033808cde5642e4a80e0002c58085e26e8e2dd503b718e505c, 0xace9c5398d60cc169ca8802ace39e418613c00033d5dabc1c00681c01001a908600b85fe543a64bd3683ee4a47f22924cca4b299238d1f4881f40000691819eae9f8abc036612499168f2652594c849a8f87d00009803521, 0xa42070bf8670e6651d325e9b524d1ec19375663438699500983ed5e0e0ca44381b0739291fc8a49d3292cc7113c60cbd050acf7235c27a4f2658640bf1acee4348000e11f978d8b38b7543380865221c0de87073619390f8, 0xb85fea7b854bc651d307d0014fc398260ce034ca55eaba1a42e506471066702654c95943480004d4fc399940fa19eae9f8abc1c00e006a425fdd325e9273691e86998493a45a3c99496532502a700a834800b1602178806, 0x69c90c748000cf576af99413c00006d65ac60a83e8000e6098035210389203380d0114fc3807b3281a6af1f8aba1f52a4dba608e2834dd9f01701564a950e9ab2c8a4b299238b4e4861a40007304c01a9081c49019d23060, 0xace134105971e26bc1a3117b27f0760000e6278035210381a5208671d3578ca07b37b50d2b0e90001cc3e806a420712406948336d1c507979418130670109993225457d4c03d85c3292a1d34f81d392a450e900096532471, 0x5e2728dd5b54187f1ec8ee0001cc3e806a420712406948336c74a8f4ce27932238a0f2f033d5e3281ee4ea3d988a2aa5ced495326a19bdb16bc6a054f394022831ba03aca443db5b8d66343859320422c285d256dbc35273, 0x9da92a64d98d0e6f6a1865b16bc6a054f394022831ba04c07594887037718845851dcc4483d6860359c20273390168353950800000407300d4840e2480d29066da38a0c4ac3387d13c3a547a64abc652a7d079795002ed8b, 0x91532476040b0c9c87c192acfa2138d8545c87939aa065c2fd40913b0f10c2d06a058acd67b956486283f9a73a6e09d697804c0003987d00d4840e2480d29066d8e951e99c4f26447141e5e067abc6503dc9d47b3114554b, 0xabc65039800c939bc01cbd4761a4005debc0100000670380200e806a42bc6c5b2910e06ee3598d0e0e5240260e61a520cdb47141e834bc3755003e89e1d2a3d32267abc652a787b3946f6a1a8a93a196a5a3d9893b52f24a, 0x1b452dd00da0000989206701a070035212d808a3f541483770dcd46a7c6d86f2560541f44f53d00ea29324ffabc8e0ca4fa0f6000131240ce07004006a43418051eb98e1806f1b9bb81010d0690fa278154351da73d320bb, 0x1b4000035210394fd20e49b8c64ac2af1b16ca443d86ace9cf43aa03000e40d8f84e29cacc269076ce051ac903acb81658759eb2078113024acc3380d0fa279454c243eae092c8b93a8f8948bf1b4a3eb24e105436800267, 0x10f59d39aa04d20ed7601d226acc0db2e03802003521b6a199ca9c5a7e02920a1ea866283f8e911e585a987f000098921e5220d647480003802003521c921ec2e53f48350d2b0da2652f09e959a0e529154bf0096d8a914e, 0x67028d6481b03acb9640f02260481312401a07004006a421683f96c93408a3f541476906ee1b99152f6a353e1bcae03ea5605423e45d3d00e2fc948db296e803f800bcf26e4ec8a91890c47800b8d61540d98d0ebc6c5b29, 0xa87b586f977314441bc40f1fc19400598d0f4fd20d430ca629c186500002047a2a47623c0006701a0225e88f9499bcac96c24a7e25aa444c12140388f0012e65e95911e002e35855e362d94887ace9cf43aa03016613483b, 0xa86a292b54793a6511f23aa9722e6d39737e935ca0e9000bc6c5b2910f61ab3a73d0e1980ee885400b1921d332571ac2980b309a41db36226a608e81b1f161d67b2e04c4900e00800d486dacbccde1c283a1ea7e8e120865, 0x47726a418660bc194749c50b88a6830608808e020c19a14db9cb97e04e919c185e000bc6c5b2910f61ab3a73d0e0340423b9341984789e0b40e40d8f84e2076e3192b0a44d59a81b30a813483b5d82301301c00d4869fa41, 0xa421952247ea2c8d121a38176e212697ea5b39d2086500036b43af1b16ca443d86ace9cc131243949c8c90390363e138dc645ca801601db0b61d6787f0d423c118080b444d59a81b309a41daec119a219232e0ce0340e006, 0xb0b61d678262488b81ca714e47280e006a423683f86a04623c3e89e0bd29128a6190a1941154648208c000673f065343af1b16ca443d86ace9cd5002c03a06c7c5c6325616c3acf13ccb8cad980de999288080b40980e006, 0xd40700352137a0e538913566233443240107142e229a0d9243044047016820c19a14dbdcc97e172935c30410000700352137a034045c6b16bc5bfc9a38a8a62485e001a1d78d8b65221ec35674e6a801601d0363e2e3192, 0xd484de8de01e19c068080fa2782096c9351fa389b975c9852ca67bb80aa9653da7c9512351643e98d1d841001a1d78d8b65221ec35674e6098921ca3257191701d0363e2c2d875400b167b2e5036613483b5d85701185e, 0x76cd99c0262480340416c9346d8524bd8e2feeee23b75d5154a2463ab4f8f985a0b400101a163fb17c2d000b16bc41312439464ae322e03b61ab3b2910e06c7c585b0fa1d39aa0058b3d97281b309a41daec2b808c2f01c, 0x7f77711c022a73512a2c7105495133a61a7d5792319499745a7d26b4c61040001c01001a9082337a1042d0700b800e5ee4947608c000410460700e806a42bc6c5b2910f61b44687ace9cd5002c648770c95c6b0a602cc269, 0xa7e906a1a560ce0224ecb42b21780001c00d484209bda7e906a1a5613ca283e86701a168155644c92066251643e98d1d05a0010d670d0751f2f13249d9888f42d00013c1f43982624819c0681c01003c6f05c2d926a3f1b9, 0xa13b52e24d17752e7fcf10b2dbc352734f49e6b38bf1b63235c3ba3360e40006713c1f40682aac8992af1940365e80352103860d78d8b65221c1ca3d9f48ea3f850acf7235c27a4f266c5f8db190ee82800003801a909bd, 0x47b3b52e24d9e352d254c90b2dbc35273ace134105971e26bc1a3117b27f00e8000b401a9084113c0729fa4151562c042f10e66e81181b2f41f40e9082560989205d3067283380d65221ecc6870720aab20074c9578ca05e, 0x1001a90d3f37a4c85d1592d84965aa2a48898e429f875c980100000101cc0ed8b5e26e8119082560989205db8d614e501c00d48594887b6b6634387d13c1069f9bd48350d452560b40e61ace1a0f3ad47cbc32899d3249d, 0xa9c978b224404408c0006703b2a0040262c6dfcacd56038018479321481ee7824d9282ed230720400003982624819c0681c00c0741005c2d8290db158bb94e6a254548d2524ca4d44d2992a01d0000743982624819c0681c, 0x38bb4ba81c000bdd9c15f2ecbe00e000510b62d002e01a0000333866d9e80400000d4840401c01a19c1301d2ff2a2a55562c6565cc47e0401f44f1944b898533234a9f590e6a3849a0aa65c35a049072502391401800516, 0x3a000273170389dc0e81c00159a0b01d5a6a82c2e95d2ccf05b1204d407400598acccaabbd76d000735410703baac0e00020eabd58293d88c900e800b3159b5767fd496f483e92adcb4f4a89dd2ccf19e85246ca1c06e78, 0x15a80e0340000180e8185de09843e8205400083aef35f62f6782060d5a41f02304c000d7a8212208c0058b674ab817888366ac95888b1b95b34495ed78b3da00b4040001835b71640759d5695b407400087b18aeec501c, 0x59e7d82c800b7041c1cb35668106df9af4fc0f743e96d79a559fafe0a16eade5a15c5b275c1725cc56f602c208200356e89170140005b85e16e5576ad60a10400028b800e4002f10695d426d8ad879e6cbd8c20f61569834, 0x17016800039b7f686ddabbcff6eb525b8ade276b86b5d7e56c77ac207200157ab0527b1192059000aed86170d01a5f4c5beaec5d2b9a18aefad599d782b79e9613030823bc2cc6808200149ea1650ab74b33f67c2e11b2ac, 0x381381a0410680035b01a5776dc1caa00b2104006c1d1c10569ae00b20e74005aaeda62bbd79af55ec0d15b584c0c77922598068002bb4fd7517f2bfd4cbaf4b01a680068006c1577a5f56d73d6aa94ad85a0b400181ae0, 0x300001f0230cc0000326e0bc19400575cf2136cb907b140602ed85b18178002a067413b5d0910ebaf945a6eb1c1497589b0ba0000330611d5a41a2a00b21682e00000cc1ab481c20f6d18205a00056ada1090b20000330c, 0x5060b4000a5d922995da90c02b8b476c1d7014c596b52b6c2d610ef5985353da6a2b89d04497453a6c416b0d53cb445a82d001b055debc606d00ad853ba8afd705922e9a857905300001aba84dcf365c3281d03041c3327e, 0xd92a4165acc5303c033a7b0ce000a6a6ad92b987995cd71ab15aa9f1b80b94f0670000f43285261ac4815e935a2a4c2a2d20ca0035e3405a4a4c174735a2c491b0650015d426d8acf365ec658d05aa145458f0a60005382d, 0xb122443980000c17abae7909b65ec504e0a76335ca9f0dfae14982e0e0c9c339800e4002c658d55f6485458f50a1c00004eb141aac68a850b63c37800521ae75c27e57619572e01d78b8569174527a62c909d0ce1a8002e6, 0xd101f6da10b5261fc002af35e5696a87d0000195885c54ca7d51b0c5260602f2e60e41ed5d82eb121cd93ec24d25c804072001ae75c07b0000182e0180bc1c95d83e028170000060bc1c81f0145ca1cec495e505a8039000, 0x7a0f19baedcf415177051000c4986ad73622980067755da5d58e8160ac89460860ea571438a500027ac189e0000a04f09e0009a2c209e0000a2c109b0000180e2bb11e000032b10541c97107f038aec39000036b8983569, 0x14e1f4d7a935b21f40002f0a222c5380043806d712a00ff9e73dd77d07a208382f14a6cd49ad414c0004d89ecf39eebbe83d100bd94a9fd02229500513669d16b0a50000bf3baae67421b4bab114ba05828882b8a30288a6, 0xcf41f4000a6cf39eebbe83d10ac591d6c1640000301c57629853000d28ac453000036b883eb0cacc56b4102f59c228af6815162194fb321b8a4f44ad4d161d76307d000b885307d60c21eb487d000b895381bcf39eebbe83, 0xae80bc6d00000c1f439575cf20a82e2b553fae43d8dc05ca782e0000e4b884787d05422c5a82fae81f40000654e0705a80000cb8847872010ad4090dc13e1fc3e8b2d13598ad29b5340bc7a08953ca2c1768bd146cd9bb15, 0xa4e5cc878fe21153c848ca3f038c000061d8390371ce720424001934647b604908000018341cb6d43f80013326b48693e0848e3e00021e4439247880000c3a4760e40be70c99b681dc0025d9b81d80025d9271d20001508b, 0xa8a089234716fe9652f38b70ade52fa38acb3b8889110009812ad12222000ea17c220440002323da64e03910000018748ec1c953c8486e288739b590b000328fc10900001afe5d5c503b8748ec1c8da08a9311c63ec7c135, 0x470014005fcbaa37b1ce283723b8890fe21f770b184049e045bd913224002f32863f178af2113000018748ec1c83f89f0fe00001b00628bf83b8748ec1c842d27d3338044283111272191b49120012566e159a831fa99d57, 0xc2001154b00d69200f0001dc016908050000187729305cc9f146001e20143081ea4e5cc8318244a43c840fe21601400006bf9757006391dc3a4720e33484492b9061f149c96c89a4c615bb005476750be41300a00283005, 0x38617c349598fc290ac4bd221928800e394e1b8a21ce6e43b80052103d3be6e06149038eab0a4436748bc8eea7ea545d1a64ba184001e0452622008ee00092126d561c60000313338617e4a4a74834fcc39510dc510e7372, 0x4d03d87b000050e4c890005240c01800000c1607c8f90006807cb6d1f2000c6a2e3cc03c85a579c442c001e04526220590b0001a4ea17c1f0420001e645c636030f80017549253f6363b8000611e23b83080000d4840f133, 0x1c05436b36d7ae161004ea8f08b01800000c56b41108216028994bca0f4fcc6a2ecf4578472dd6743e07ccea3908b20e0e52d11e01811222c474fb8300011c8873d423a0013410e21c0025d9b522c003411126da3d889000, 0x52a6f4992416377705d03697950e4a5074ac381100436eedb4dd8e59d47081800000cce8d51d00e239472800050e68728009b53812e8e000001a908ee2b4ceb4115e11cb743093338617f3d1082174fcde9324832f283830, 0xa725cc7c80000c1b2f0e742727183225094e1a09f1cb6e6394005fc042f003080004243cb98210018faf7614ce8904218004667c8cbc0806c0000315e11ca4c176d35bac9cad6826754842f9c3266184770301e242e9f80a, 0x2bc2394982eda6b748f87564e6ccad682674014185fcc518e7394bac0108c71037baa6d8ac0f10d25a7099103a85f08483608618472af31f39d0841ae0e8014000060eb59533874335409c48580e80012c26094e4200051d, 0xc3a4760e43a01c4a4b6c21600290e2806d32310055c3e1d07280000c3a4760e40dc510e736b0e800307e3906d8701b0007cd86b0c83600148714639bf97546f1b9c0120a440693a85f088036212185300e51f20c000006, 0x27271832369060000031241d23b0725077f735e5e47ea826e46f5fca494955c13938c191b4830001486fe628c73802ea8de1e26e4180e57f77702a8100e804000030a437f2eae00c503f87290b1e541a609100e88dc72800, 0xa0e15a5e0f13a85f2a01101f0e9aab97b0e80003a1511e48e085cdb354394c71124bf578728004ca9569c112000018748ec1c84e4e30646d2394000061d23b072124060154790742165470e9aa0260daee524a4a6e46f2b8, 0x21854e46a130c12f0ac8f1a0e5f64800e9508a9224b02201ae4fa582a343d909120e8000080301fc1d02ad07a0d2f23f5401cb800368300001b48606d0003c4ea17c2203e2a78e5000040180fe0e85470e836a48430b30e5, 0x5402c82d0050000183e8720103695aa9b1b8b904fa9ad08c304715ad12a7d9d68205ea4c170892bcc9d4f6d3516c20131b35bba29898b461ebe56f42600a040028000200c2414880e98a339036c7d8753001000122241524, 0xd5e5c806b0d0a403400693526ca0fb5a0632c63448a30b20000308f00a04157679cf75df41e88d035c59128c114a81919b30a29d044acf4eaa655268ad940c00000660cc32b4aa00b2168080000b823c028050000145ad66, 0x5cb624af6c2d4002000006010016baae20319e41505e5760f80a0735ccb96c4972d849a42e8050000180288f0600a95700d2b5a059108a00a000030300559e73dd77d0623c5a8dad2eab80280814e6bd6985953887004ae9, 0xd69b18150005c4a4f4b00d5a4c43470141f45347782a5360340029a05428c15000598ae477d7111a6bd6102a000b8ab92c3d6a3bcadac202800350e9601a00002d75cf20204e887b3f6780400000c0141f0185c41780a073, 0xb3a582a315d981640002c5c5ae08f0590000a937180d92b9b5ca9f5a41cf5c2840a857168ea6214c573d03f6560c00026e301b257102a5cca7c39ac15080c0e8a99d4c3c015000534b054208c060001660ef5360a963315, 0xa8b440a000618136c559701a08c2758cb1aa16c78a805a1a8068004dc0355d9afd742443a8520589a541acf0785c99bb38cf4034002e24dca4cc06c92e803415030d1c5353dd720297533d05958c034002e22b7b01776b8, 0xdf6340ea85b1e2a0328670e164d4980db28b49946960296540400001a9b949ae209b6281f59709caeec658d50b63c5402d5ccb975c86a5a5ae032e960ce0c2c9972b2965575014cf4c58068005c5ad585309d72b48da6b8, 0x389fad92af63aac2d9a93b50c91553250596aed656bb5e0d1532e95a5a580a6acb606c6d8ea61f4050002b35683705c2705a26700a000010c1b525a7adcc740680000a01abaae209b6280c679b2e02027053b19ae43debd, 0x4008d70d6a5c60680d00055cbc74b6bc5fccf99fe891102dd59023000bc585b03d91a5b5e1d167ccfc282365d60800002620e6bec5866ad25c18305105e080459b3611a50e8819518b875e0180000200300509c035862a0, 0xd12c14512b20580034ae96678d011b1070586bd9d2fb5f4b68b82e15c058016000678d011b04e607632c51705c2b8171dc405800178823054b8981ec1d79ae015000046b88adeb5054000272e307208c002f109c26c4f170, 0x9a2e502600041c130185e20684e82a0580b40c0000342757886f2e0a981682d000b874cebcd2ccfc5c2b44d9ab0169225840b400088d60c297495f05a0034ae96680cf11b02c5decc1979afcf40fd7d336d755a5832ae, 0x464844f6c52058000028183cc8b90645105400003695d39a5ae4ad204ca4ee65d20540b0168260000b41802d0000a2e78300000a2e702d0000b01682c000a4ae882d000a4ae802c0009a2e682a000098150260009a2e582a, 0xc28feeee0340aa044ef83986a044000e91783906b871292d141c800bab08d20169a4f7b81a00000c390748bc0600c00006819c4f9a18300002ec16d063a80b4000051760b6831fc05a000028181774190f02a05953c16800, 0x6fe1413355d4bf4f52e265aca14c0055ea2497d2653da2297128d3c0a0000320cb4a04e6538e41783a5a104d0007990622e8b00f8001440dc34c1e03c0003905e0e96880f000006c518e6fe5d51bc6e471613c000b41810f, 0xbe4ec6fa05c0017f2eae00c738a02bb98bf17e6fddfa0b400253d5f39a9982c80000a01afe5d5c500d80c01107987484bf749e8c8f6a1121e0f81805302200029b7a0a60024acdc2b35063f533aae444268bb1d74c92f398, 0x97400cac5fcc7238b09e28bab08cb4e729041642185a78016efb0590018e71460fbf8378dc85d0c21702dde1ce8190659390bc16c0006819c4f9a585e0012525384d0b80842e800a421731405c0014feead218477b2f6df0, 0x2de1740005f18c4cc1085b000510370d3692084000050318000886943c7f01081100001802e28bf975611969c000601b8693a80a8161090b2084371441a616e4a250bdcbcc299e0452822280210003383413e69816c00006]
private def c_0_4 : List Nat := [0x3125120d3f0bb514f0229410194f322e4191582e800aae17c631330bc184a8cb094f25120d3f49f3beaf3a62b29552f4bd97d24d1f0650003905e0e96821840005f18c4cc10ca71c82f074b410bc001af1514aa91aaf0a4, 0x354942ee06f0e00024a12436d484dc8dea875092b0673cc831172570d40111527c7a616c378003a486cfcc4d0d40025e50727a52adb5564bb262702960d6748ac9f94373bc330670007b51921189c1980000600b4847705b, 0xa1e1d00000c04355839800c2b484a88c626617d26821a1f56eae2660420030a80cbab8ab15c7e3cc831172570d5268f0208453158060002494fc6f00fa432502f488a494953024e43444af050fbbc6e439000a4216e44260, 0x4540783907435404dd7257bb9214b61c20e40006b871292d283a0000074229107297295c3900001f4ff1951b93290439000a4216e44260bc26a8385e0bbc1bc390740e00009253f1bc03d0d5e0bbc6e439c88a494948924e, 0xbbd7810d07493277c5216f7a21606012c68c19800006a4217c9985b18c3b8a885d490198db0a4bb873c09c990e81740000600a4900c4ba0e01c8aca1b3a47e4330759de198001e64188ba2687500001a8452218c4cc2f924, 0x4892c03582c93e960a8d0f4a04482e8000ba1982e80000c01653c820314842f93318c3b9240660e6906ee0ba36c1d0d51b90de378391bda8686ce91f94ac1d4338660014fc07e14c2638a6b8bbbaa3782f8c6266184399b9, 0x31c4492fd5e0e0000320cb272d083780001e6aa9fab86be19c0047e97941f0ad212a23905e0e94700f2628c626617da086600017c631330c2184000050220602e8669114908615391a84c301593a8878fe17d92003915189, 0xc0142e811a42184b31532181980c1d443c7f0161892b35001507205a18eaf83098858d333980e4000035210c20f009ba60605eeab87200001886525a480f05e0661d2390924eb1e40e4338130e17715c1b91bc04c0006f, 0x206d16af4c40e28bcd513d2425294b5b60ea00152ad11701c8002d25264374fb2dcf428d8a05d0000980882600001808d210ba184860720da15839811000018098302194969203c178198748e41e48e01c8679b61c039800, 0x6d42000f8009766744700000c0151c0e44091840f9a31f8da07611686807c00005030d549287da82230002154667ca2987d000018a98bf2183a472151a1e7b0a20d66881ec000062a62fc860e4432158a8a381e44706d94c, 0x5d29f80c1800249c0ce2b3568a44b905dd2da54b30e90ea878fe1d421854c3d82c312566a002a6143c16007221a429540b85da28d8b521a494944601f17e3906b1476881ba75d5d3f0e98f8cf82f792aabbcc0d04f8473ab, 0x54009946ac15d29f80c1800249c0ce2b3568a44b905dd2da569210c2a65983a9d443c7f03d82c312566a0d400fa0a80fd5e9888f4cc4cc308b340f80000a0200330c5401380681403808d53306d495beb86bfd6809946ac1, 0x9de5fdd354a08e63d2f2480974191c4db8329566d04b00002277ca82b3501862a001a060ea21e8a45b603bc829e37c4109609612c000061d2390371446e81ec000060100140e6b402813806b06d495beb86bf1d2c3011aa6, 0x3a8878155402484952424b2040080066fb5a180643a773892d318bf2aa888010020007e2aed5e2a33e66323836087d25d0d47e20adb14a27b7fa82d044ca2080052158f380dbd044a896ea1d18baa95c4100000b578a880d, 0x5681743910d170bb451b16d2da54850f058157aae9f81ac51cf8b7409412c01547be6922a983e3cc8b90612e8da03d03257105388f02298ac0080000508ee6078c9a8ec8a44100000b5786b1f810411c010020014840c002, 0x422061195210940f80512ebe73aeab2bc08e7510f02c096002ea924a7e92120d2a0940000400600a0700a04e01ac1b5256fae1aff5a52103e17c9987b2a23a47230c046ba55001854c09948a7e3000493817251ab04ce2b3, 0xd495beb86bfd6809946ac15d29f80c1800249c0ce2b3568a44b905dd2da540f85f2661eca88024647b50884a07c12c078de49e208dc84720892299a41a8a918301d443d148010004228c8f6dd549e0fa6e082000014a89ed, 0x1e37825a481c658c3007b03e11cea21e11e1ec000050306e4165dc080208478004354ac8988200001a879ecab6515ba07b0000140c0bba0f2f23f01f05a12c000829de07c0000800c0169081c61813806814046a9950306, 0x318f09e18d10880029084a0f6a5447a4817753c16d071572f2ff07b0014fd20a952c623c48cf313e2ec47800aad3ccd34354ba27c0000552a0280c1d443c0b0238910014fd20d5f9df2a14539811e00003005a421282f818, 0x157e634fe47143285a3447e87c4780000a060062323da8441f05600001403008d2da55862a00314842522e3cc0302f99c0e42ee7702da0f4182b50ca172f0640c225e8fcebd41bfcd19d1ce208887c152782c357e03195, 0x313506a02644cce603e82d05558eb29634b00080000800a018748e4a43a5b4ab0c5400602f9330941ec061e645c830222480ac23c238a2a0c02a6386047037926c1937336aee2460810d50d071292dd4220003a887a288a2, 0xa1e9408900e000018040056181380681c02808d74aa0030a99836a4adf5c35feb404ca453f1800249c0b928d58267159ab40ba1c8868b85da28d8b696d2a0082210c2a659836d100ab31431b4e3a887823d079880b25e55f, 0x4521ec478004107f22807b0000140f02a0313bc0fd3f482c6e4a09f088000028188fca54aca1b3a47e66e1e04528222602a0000140c4829114908615391a84c3015908e7510f17d920039151894892c03589105927d2c35e, 0x4822e835494a872d5154bf008958a18e060e8f17e8020000150601845c79807a579c478114a088ac2a0000050301a4238a21220000280ea420600f02a0881a4239593a88789915897a2901664a1c640253c944a091aa29e0, 0x1c0000700e00003859e4501c00337e5501c0000400600a0718604e01a05011aa6540c1b5256fae1aff5a02651ab0574a7e03060009270338acd5a2912e41774b695a42008070ee11e030f322e41815848cc61514fcde932, 0x1d49c96d26a3a1315b260aca99e660ed11e00283639c517f2ea8b197403b2d65bcbb978478a88465a41b5ee1660380061dc3cc87316201ce2cc004bbcc22a00008f15023c004bbcc02a0004bbcbe23c0000ecb20380000e, 0x7f04c45a0001ec3de830b3000022eab0c8ac254b3c0b172631e38d119aeadd493612a000028184647b508c58162000028183c08a50445615000002e0008f7f2eae39c50060831e645c8302b25712228884d06c920e11c23f, 0x1ac315001403808d7481854cc1b5256fae1aff5a026522a3560a7e3000493819c566ad0b905dd2da5447dfc1500550160008f7571ce280e4429540953bc6945a0992da81a178802acee040000bf9757144588c846859bf3, 0xd2b800238a2c937f0540421223a47208f9758e714072214aa0782c06144240aa253b6808400ac450254f51013567781236b11c005a23ca1a21d8000bf0ec004008000117f2eae281685b604c0c3022540000600a0200104e, 0x85f0c0e48b7000022fe5d5c50c322c0992db0305c98110030c623ab7524d84a800540f11da9db1000000300800a009862a00281380681803808d53306d495beb86bfd6809946ac15d29f8c00124e067159ab45225c82ee96, 0x14040060058e40e30c09c0340a02354ca81836a4adf5c35feb404ca3560ae94fc060c00124e067159ab45225c82ee96d2b8a0588764667c90adfc15023f000470e4429540954502dd031ff168254005fcbab8e62b9a5, 0x2808d74aa0030a99836a4adf5c35feb404ca440160008f2eb1ce28bf804946ac14fc6013819c566ad0b905d0e442954696d2a3c16030a122288720e9c922a0210b12121d8f90952026acef0246d623800b441a2325e5001, 0x118e7145fc618a800c1de3da109db07604e59d14c638ae2cc8dbf6084000045fc78c09cb3ba98c61dc59876000021860ac19302de41860840000280803078114a088af02e3191b04e2cdfb024000014040066181380681c, 0x3808d7481854cc1b5256fae1aff5a026522a3560a7e3000493819c566ad0b905dd2da5447e0008e1c8852a8614090211d91fa6962f8b33a81de833ec33ea5c12000010c31505fcc72090216280ec2b064c0b77061821000, 0xd2da540096a12c82c121ac1d07c83b9e04528203b40b7be09c0080000c0200e04e0841d9f682722f02c3b8000105503f3b60ec000030080381387e9a57da1080000500c02001639bf97542700d00282c4b16a402c3150014, 0x51ab053f1800249c0ce2b35685c82ee96d2a23c981367dc20dd5ba71881d800556aaa7a41200000c01404002bf97571c81c61813806814046a9950306d495beb86bfd6809946ac15d29f80c1800249c0ce2b3568a44b905d, 0x4817571c94409745c3d52725a9342bd4e28a23800517a9e9203d000011754068cd12cfd61787a16655231bb72dc1dc0000500c02001628bf893d2001409d754d40ff618a800681c046ba40c2a660da92b7d70d7fad013291, 0xc72004f230c5401380681c046ba40c2a660da92b7d70d7fad01329151ab053f1800249c0ce2b35685c82ee96d2a23c3910d170bb451b160486a07fe0008f8a0852a83c08a50424f0ec1dc473ee75620c12000c517f127909, 0xd495beb86bfd6809948a8d5829f8c00124e067159ab42e41774b69511f80023e280e4429541012345049b3ec34a550e207e7523344b3b78625b9030768befd85987600024f140992da595da876000018040050057f2ea814, 0x51ab053f1800249c0ce2b35685c82ee96d2a23f00047c501c8852a87dc6acab883388eadf60c412c4c08b88085e5950345e7e62cc1200000a018040240057f2ea814c72004f21da09c6a07fb0c5400340e0235d206153306, 0x566ad0b905d0e442954696d2a0047f9a83b41d8122323da8443ba01126595f0157106ed4008008a91788a8b37e61dc0000500c02012002bf97540a0013b4138d40ff618a800681c046ba40c2a660da92b7d70d7fad013291, 0xa023142113da0634b6954657f2eae007f02cc16464228878d41daa15925f04542fc55cb2c1104800003005010c302700d03805011ae954006153306d495beb86bfd6809948802c0011efe5d5c5004946ac14fc6013819c, 0x566ad1489720bba5b4a80115b8e516a2323223f00047c501c8852a849e97c121360ecea43f0240018a31c941bf84db07bed7d87243b00000c017142113da0634b6954657f2eae3904880505c541f6689ee42e39809000006, 0x51ab0574a7e03060009270338acd5a2912e41774b6950022b48c88f7523243f3c87d85583b8002c7770200820ec0000280800c00afe5d5038c302700d02808d532a060da92b7d70d7fad01328d582ba53f0183000493819c, 0x372c315004e01a0500e0235d206153306d495beb86bfd6809948a8d5829f8c00124e067159ab42e41774b69511e0903b07711c1dc0000500c020016280937f09b024baa0718604e01a05011aa6540c1b5256fae1aff5a026, 0x4fca800c180d6809959ab4024a3548a705825c8ce05d0e5a588569555000afe628c017542388f002465118ad0481ddd58991062bc64bee3826a216a023fe805f5bf82602cdd4c623c00040000500c02001628c737f2ea8de, 0x1081e9f7527a4c7049a3eb024000eb1d4c920340029202c008000060100140e27e09cc19866a45400340a56f03008eb818054dafc00a6ad4c04aea01704cb08008000100180281c02813806b06d495beb86bf61808d74aa6, 0x2299576ac3a2072ea088584b0763a29480bb45184e024eac4b88119cfbaa79c4872731ef42f4a04ec9822dbdc0d2253a725a3142b84ca9c9880a00000c02314639bf97546f1b90ec4240e00114cabb561d1583750270d3, 0x549099740094e8ce74b2a5171b316b2cbbf98a31ce004817546f1e04528212780d3724243b0142322e47fc698162a10f18612f41b248380d2039e423847f49e930d356c050000060118a31cdfcbaa378dca4f0ec42611969, 0x29e37ded9cc3926b22145346208c000060c01a4860170300029085f55c05863017000ab8720bc02c058000286ba0580000600a020008a655c5c00e679cf75df41dd4110b095004eaf35eabd811d589f8e8ac1d8e6034b889, 0x9d3be54159a83500fe0230385a905824350791f745335655ce611b46301ca78df7b6090000060113be54159a815040e04e80c53c6f8247dc726163db2360900000835655ce640c8588c4120000104649e0b91ff1460320b, 0x15c53e32c147666303c8c28427d26f47b3c68b202c62d0a1740055dabc8502380001114d0816e7f10206f8260000180280809d3be54159a83500fe023038092289a83c8fba151ab2ae53e03a318a7020b702400001802808, 0xaefa0c27579af55ee77ca82b3502a09705402995701cba822161011d589f8e8ac1d8e6034b889549099740094e8ce74b2a5171b316b00d0280610f02445a7f011872d9abb451b16140098d61ea3c91902389a2da841d5c2c, 0x54aba004b39170bb451a74d2db316b0729df2a006959a835000c21e3f808c1222d0ba5a905c533587a8f242c29f050c896d8a41ddd5bb21601e03cc66185084fa1260f458e7805d00025c4c5560ee000030050100073ce7b, 0xf20000353fa42ab8bfd57a494955c0cb0c81e4975f34a12085e1050f4000143660f2002aad5641e1e00000600a0200a5212e007000e79cf75df418a655d750442c254013abcd7aaf60475627e3a2b0763980d2e22552426, 0xfc9064a4db1001f800008a7f4873ce7baefa0d570770f00cc3d0790fc9066d8806361e80000602f2f283a381000029fd21a49494bda0e57154d2802d0da1f800006a7f48557248a494955c0cb0c81e4975f34a12085e105, 0x140b0c0a5210e5b374b6cc146c596585d42293c3d07e100430a98792c7556ab0810ba0006813f7fc94e4896417a9b66212a1a8e784080000cab8670680f21e40017f4909e0b1d567fc4fc400000114fe90e79cf75df41d57, 0x4542f1cf88110420c8744c8027dc13bf50f0001340dd10600134123104001340f51020000300800a0713f6a60039e73dd77d06299575d4110b08b82a009d5e6bd57b023ab0e8ac1d8e6034b88954909952ae8012ce45c2ed, 0x54aba004b39170bb4502c30e5b374b6cc146c593a2d65960529085d2a31f85f1a952a7ac154bcc57754f022941141f0ce1bc398783c4b04713dc06a1e3f91400a00097941c3c248c403c92c078000022aad560f01ac6813f, 0x6aa92c4080000a831171e6a432f0355070169064a4db4702040010c2a602c0580000b754f322e4182a02e80000c02002801cf39eebbe8314c0715727ed4d750442c22e0a8027579af55ec08eac3a2b0763980d2e22552426, 0xa4949405ab80d419099082106000030821c8208000284ec209592b11b82080002855c32c5e36010400004679cf75df4185dbf94844084aaa7550bd88100002003679cf75df4185da7f7f02b081a824c92b817a48430a9984, 0x11d50d2ba5611f2f0df06a24b41e1a80744c1c528a2a4c6050000e40e217c630d7178d70388001c159003a5d99321649a3a00e000035fc26405c478003547d4388d711c238000286ca2380000800a01a9fdfccf39eebbe83, 0x14cabb5601c4fda98e8dd4110b0960ec72e0a80c06971129d73ce7baefa0c27579af55ec08aa484ca95740096722e1768a05861cb66e96d9828d8b0020280302edfca7e02a908810f2492ee1e645c8302b08318c17cdea41, 0xd28e11fab64a026400544a8a9144c00000a7f0510970014225e4ba2d948a83891126254a980b0aa4a8ac87512c0025e507a1148a5d0930161550995912a000032ae18c1282fa5711c24c004dc92a5644880001001403001, 0x7662b40000821f7f03b96a066d64c30277524647fc0c158000a884742211c000cc1975145400000b48501527a4c81451000010016a0541cf39eebbe833cc8b9060564af3884bd06c920608310921e0381c51da4f49873898, 0x6c9d16b0999b8036a02500c832884bf708e7c1190ac15a215118fb8a811c00008cf39eebbe83af35eabdaae15a88e2a1a23b4f723215710a2436b3b310a00004679cf75df41d79af55ed570b135076a18c5e2ae214486d6, 0x2802b0001197522b867d577175392ca604bf594428000100180280114c5c00e679cf75df41aaeba8221612a009d5e6bd57b023ab13f1d1583b1cc0697112a92132a5150ba004b39170bb4396cdd2db3051b1614425a3f521, 0xc0580f0210fc0e9d16b0999b803412acb15011c11544a8a17302b7b8e24e92ae060dc34efb05a10a2b0568772d40cde335b30c0cc0000800b9e73dd77d075e6bd57b4647b5088b115a76a8345e3f82b40054e19e979d5d57, 0xa4243f3953e4b19007ce410d97842380000a0180400114cabb561d12e00733ce7baefa0eea088584a8027579af55ec08a7e583b1cc0697112a92132a55d00259c8b85da1cb66e96d9828d8b0a212d502a0c7ea437f0315ff, 0xaf55ec08a7e583b1cc0697112a92132a55d00259c8b85da1cb66e96d9828d8b0a212d1faa0d40a437f06f1b921e9d16b0999b803419d3319c1a023a5f42a7c88486e1a6d30988b96b6644b69577b8f58d14128bfb5819800, 0x112a92132a55d00259c8b85da1cb66e96d9828d8b0a212d1faa0d40bf8378dc89959751823a153e48cc2d140756049129db8aa0480054ea649502d00000a0180400114cabb561d12e00733ce7baefa0eea088584a8027579, 0x79015c3612dbc2894ed8d2754854f92338aa04800006010426fe00155c070273ab7522104d1307dcf70e085c0000180400500229a9090f55c33b561d12e00733ce7baefa0eea088584a8027579af55ec08a7e583b1cc0697, 0x5419e73dd77d0613abcd7aaf6073561d1583750442c20229fb63980d2e2255242654a25a3f5401333701982d19cba004b39170bb4396cdd2db3051b16145506fe0de372426af8121501709e0b9280f1aa705a30c09d33544, 0x597486fe10f1bc6e45103305a338092323da8452f847150171d493004e4ede3532a7a5a8ab181318975f03c7aca55ce60d813852dee84c3444b604a25024000041191723fde340c30c17000006010014008a6a4243d57170, 0x3b680a278840000150f1fc0581880001801c0cc0000600a020008a655dab0e881cba8221612c1d8f9e73dd77d0613abcd7aaf65c1500114fc6034b88954909952896133372a05418fcba004b390e5b374b0b8d98bb451b16, 0x3f91f831024a821f40a88445a08d76c4f08c1201689c7561dc5502602c6b0741ea3c84c82145e8c4818118001a635aaf09c00001857048449234a98e41784a9a184800001aa001736c2903b0e36374cea2a4610a00002a23, 0x3f81881207d02a21042c8da48774118321280580900000a02003001cf39eebbe8309d5e6bd57b2e0a805301c55dab0e8ac1ba8221610114fdb1cc0697112a92132a512d501740094e8ce74b0b8d98b584ccdc01a04819a1e, 0x8a68b411800abb578a3014000020028060039e73dd77d062980e2ae4fda9aea0885845c15004eaf35eabd811d5874560ec7301a5c44aa484ca95740096722e1768a05869d34b6cc5ac0504b47ea835004ccdc01a04819a1e, 0xc4d8a0849cf39eebbe8309d5e6bd57b234404b82e855c0713f02408a09a2f4661f6688a386e7aee1c708240002681ab502ef055c394704c00203c521c2841033f60480000280843c7f203c5229e37d083db398724d6442, 0xaf35eabd8115960513f6c7301a5c44a7554909952ae8012ce45c2ed0e5b374b6cc146c58012745ad3be5400d0545648091a093506a0141047418056490d20601c0334703905e23f37828812090dacece0a8d304800002808, 0x4180f92225638f03041a0717255849bde00e4dd1301400002002e79cf75df41d401327991720c0ba23c4182d0000233ce7baefa0f3780a1321741300000a0180401c002299576ac3a2b073ce7baefa0eea0885845c15004e, 0x4fc746ea088584b07639705406034b8894eb9e73dd77d0613abcd7aaf60455242654aba004b39170bb4396cdd2db3051b16004b2c0a0240184048d04904c0b6844bc97425892d22a0e17440d3f0f2c8492543a850d4f322e, 0x2844728d00d04608c0000800d48424e79cf75df41d79af55ec8d10155c3182fa4111c27ca080d0460d4005d52497f14a8790fc0c80000800b9e73dd77d060302b02dbaa4925d0960f22041200000c0140400114cabb5601c, 0x465471447e17ca54f582aa43860f02294118670de1cc3c1e0259471a61ba8790c19017c140320000a1b20280000233ce7baefa0ebcd7aaf60c927dfca7e0283f079aac0d411cf301a188118000104302491a2023c82aa5d, 0x1aabb7aa6612c889474a13b4650eb0a0979bd835000020028060380073ce7baefa0c532aeba82216117054013abcd7aaf60475627e3a2b0763980d2e225524265d00259c872d9ba59528b8d98bb451b164e8b5965832, 0xaefa0c27579af45c2bdaa00226034ba741129d5524265d0a9404b39d2c2e0396cc5dbb356b0a3140c59618020240501203212d3723f541a800348091a4be18a8300a0d2060198de26c8e0879b98320d467047150171d4802, 0x43c7508800a150ea48c13904e3f562bc680a588ab16b29e37dec80a00011f3a63e0140000400500c004532aed580713f6a63a200b4c5be430ccf5967a0040000400600a004532aed580713f6a63a3750442c2583b1f3ce7b, 0x96155e6e25e6fe0480000500c02048c7ea8297ea05fc1bc6e487e729b8070010014fda601ee975c8a64a6a9a14d6f90c333cf4abb5908d5dc2e34b6ac61e6d14e95f5b6aaf4a8201f5ad33ce7baefa0c2703027c3381b869, 0xa831fa4acdc0380087d6b40022995725f01555e998141c83a45e06f0454e5bdc71072966b280a00001a99d571231f81b540a82de6538124bc08af3250028fdc2981400179e918dec7d76b1fddbc83772f25ddbbf7880a000, 0x1848c959b8ab8720e917805c18524a4a58e9737f0de90aa30140000140300803800800a7ed300f74bae45325354d0fad682995710f0144240a03027c3382c89c288eac0500000c426a78140780500000800d7f048d40, 0x91b2c253959432048000061c83a4330bc07953d27d3f5701bc090000100180e0021f5ad0008a655d3724a891014052abd33024390748bc02e1bcbd8226fe02800533a4224646b79482048110120014844881491a29071814, 0xcf75df4181418c17d240e303c23aab0a42b20867798715697c0a00000b4908615391b222410604db2f09ea13a0e5290f1d42b36d9154bf9201aca92444b053a48c963547f9669f246685e2981400001a9086541d49292812, 0xa9e0f24a15809b7b81a12da4c131263af70a02800628c737f2ea8de3721d81813e19c1644e1447560500000655d484090141c83a4330bc0c20c29252524804c2ad079aefee5e06fa82ae0dc8de0240000400655c04a90e79, 0xd20cc1c23807949e9323f56c0500021e3a91a409000010014030010389fb4c03dd2eb92df21814cab999e7ad65ab00129929aa6846aee170c3cda2abd2da54100fad68028095fcc518e65d42306c902eaa4f2d2b100a557, 0x4ac09c0000b9045650982100001a908e41d21985e061a49494861532cc0629fab80de060005d501e93cf02293cc8b92b9840253352581800002003679cf75df41aaebf98a25d60006c41aeaa4f3c08a5621e645c04a83649, 0xc17c631330e92f283832baa37807a4f3720d120bd10b7578890350000182f93318d2524ca480e97710d0400680000312c0b0301a303200001a90aaea7ea54990ba12a0846304a26617d8da4137a2383a5dc92950ce1007, 0x4200c00006baa062908c626617c07c7e1485625e80336c93c1a24139e17a538e67ca0c80180000d4842f93318d75407a5745c799149e00312f337d070253341950da0a1d1d7035ac958c930ea47e8e4cf07c96499007800, 0xcd4fea25459ae950183a5028000030bc1d2390a990ca4804c1801447ad3a62265a7c1bd2ad450260000303c178198748e499936c1c8700280025e159a0e1b4398120012341080f0000233ce7baefa0d5701403009c01c8d, 0x177f31ce7220c43eeaa57a4004809839ce8524840a8754d8c9c80b0018fa8e81300035c6dd640240000300ba494948600f1c83a45e012a835012bce2027315a70140df518d0a420731c5d700b00001886063989315a7055, 0xc739c8835d54ae04c090e41d22f030839a4f49a9f0980de04800005ce404efe6391c584f145d58465a65d02521e5350c15897a04821e743f749c96d2635d0f84c04c9264e533a5a7e14f1bda0a0240025ecbe25004800006, 0xaf35e8016b41f400cb857b540044008000100140301c0043eb5a00114cabb5627ed316f81ea18d2eccd7267a533ac8a6a9a11a08177696171a55879b45560280180b0254843084a1265b0521b606890523545006000035fc, 0x22026e2811000a4ac001200002c0900b000a4abf812000a4abf00b0015f6be00a000018040050380040127eda5a600d6a05d7a5c5b0030002d55d84e60c277525a7adcc740100000c0200281c09c0055767914d9eebbe83, 0x34ca0c0697b8e9d4e88b6d97a273ce7baefa0c27579af55ec0602605a0900789524a128f322e41825c3522a97e0125a9435fab7d1e0040000140400600200957679cf75df4184eaf35e80e27eda5a62bd80a016048b8581, 0x57e22177696245b33536ac62a6c594698cf39eebbe8309d5e6bd57b0340782202a2b20cc069fc43c4c8310853c08a50445001e0000300800b4840080255c0713f0111f5a9b566d25879e9662bf110bbb4b122d98c54d8e98, 0x5dda58916ccd4dab18a9b1651a633ce7baefa0c27579af55ec0d00401f4908648d91120830091426564069fc43d2a25822a9200b12206b2a343e4fa584a04480200000c02002804a4207008acc1f40053f002da4b0f3d2ae, 0xcf4afc442eed2c48b66315363a600d328301a5ee3a753a22db65e89cf39eebbe8309d5e6bd57b97941d1c0f20aa19c3a95901a7f10f4a80fa0b0a8d0f31640c0780000c0200281c022b307d0014fc00b692c3cf4ab95f888, 0x16db2f3ce7baefa0c27579af55ee9252521859807c7e02807c069fc43c188460c73ba0580c04689e03c0029206206000006a7eae0320820280000400600a0100e01159854c9516621949692001004ab93f0fad4dab3692c3, 0xb8e9d4e88b6d97a258b6b25979e73dd77d0613abcd7aaf6845278230f41f8400160013be541590280000400500c01290801004ab80e27e0223eb536acda4b0f3d2cc57e22177696245b318a9b1d3006994180d2f71d3a9d1, 0xaf55ec078c609417c0b81402c5454a8180507b0370e309603c000082a2004012ae1aa34ead818000018040050080040100f02e05048d2155c0713f0111f5a9b566d25879e9662bf110bbb4b122d98c54d8e98034ca0c0697, 0x97825892d070ba2051c53f0f2490f322e4184b84b88364c24cdec35a8691038a5600e01000005010018025210020080e27eda5a600d0115983e961e7a55cafc442eed2c48b666a6d58c54d8b28301a5f3ce7baefa0c27579, 0xaf55ec0d00ebdc9210f241a667811487b00e0000400500c004012ae0389f8088fad4dab3692c3cf4b315f8885dda58916cc62a6c74c01a6506034bdc74ea7445b6cbd139e73dd77d0613abcd7aaf74840200f01809816824, 0xa4e4b693057098932a726201941b248690708e11fcdb9c09180780000c0200281c0020093f6d2d3006b3ce7baefa0c27579af55ed14a1e0f60300000800c017145fc847754b4e000380053f002da5a633ce7baefa0c27579, 0x6f71c52d4872b03905e12a6860500000501001884dfcbab8e71401c0029f8016d2d319e73dd77d0613abcd7aaf755c2580fa66940115456f6e152f00f000022abe28c737f2ea8de3721d803e0000200b3ce7baefa0d201e0, 0x295392ad5f4cc1682bb98a894c463a490c8d2c7f8168e2789e78a912513c0a00000a018045310020080e27eda5a600d180d2f9e73dd77d060592c8d93e4f480b000a634f12c81600001afe5d5c012eb1ce28280d2c32022, 0xd4dab3692c3cf4b315f8885dda58916cc62a6c74c01a6506034bdc74ea7445b6cbd122a002628c737f2ea8de3739e73dd77d0613abcd7aaf72e816876c000340786819dac98b0071452a21196953b0996893b48d0f9129db, 0xd99a9b56315362ca0c0697b8e9d4e88b6d972e816876c000340786819dac98b0071444254ec265a3a2454014a8b4c836064280936f0de269749ef20fd44a76dd09e879e2a44944f0280000400600a004012ae0389f8088fa, 0x1404006c7207000a7e005b4b4c679cf75df4184eaf35eabd81a4667c90aa253b71540b00001001802804c518e6fe5d51bc6e4008020389fb696980359e73dd77d0613abcd7aaf6045660fa5879e9572bf110bbb4b122, 0x5983e800a7e005b4961e7a55cafc442eed2c48b666a6d58c54d8b28009a600d679cf75df4184eaf35eabd980d2f71d3a9d116db2e5d02dc0003407eb262d8a31cdfcbaa378dc87600e2880a54608e05a93d2649a91699014, 0x9d5e6bd57b022b307d2c3cf4ab95f8885dda58916ccd4dab18a9b16506034bdc74ea7445b6cb9740b43b60001aa76132d1d1201c078ce028900f052725a0306424d0af926a71ef1a8305e73d03b401c0000500c0200e011, 0xd99a9b56315362ca33ce7baefa0f0000d9758e6fe69809d5e6bd57b034900f0208a2e032830331e49828ea153e403c06000c737f114a338ae03c0000500c02002628c737f2ea8de3720040101c4fdb4b4c01acf39eebbe83]
private def c_0_5 : List Nat := [0x6506034bdc74ea7445b6cb9740b43b109c0003744815a2e2700780e3f88783e80e00001837528a4ede84c0ce0d01b1285e1ce83905e36101e0000300800a01c02109038045660fa0029f8016d25879e9572bf110bbb4b122, 0xa07000a7e005b4b4c679cf75df4184eaf35eabd81a3f887a2780f0000180400501801c02628c737f2ea8de3720040101c4fdb4b4c01acf39eebbe8309d5e6bd57b022b307d2c3cf4ab95f8885dda58916ccd4dab18a9b1, 0xda4b0f3d2ae57e22177696245b33536ac62a6c594679cf75df41e0001ba600d04eaf35eabd980d2f71d3a9d116db2e5d02dd124243b007018039129db40405807d060d20cc79055178de823a6019c2a082d3900e00004006, 0x3da93d2f8622094183483314403293013a4e4b473898098d7c795651da99c0200000a0200301c0029f8016d2d319e73dd77d0613abcd7aaf6069129db8a80300000800a01802628c737f2ea8de37207008acc1f40053f002, 0x82216100400002002806002009576ac0389fb69698cf39eebbe8309d5e6bd57b0340455f8fa598b0c446a6cf4bb8e8e96245acb66315362ca18b180d2f71c5b275d96012fe628c739ca5d600baa3781680d37201d08a32, 0x18574d91605baa7f69a93006001492bb614b04a680c0a8cb01d3312e001c79ae95ce56c06000524bb41fb34658b18b804f01856c7a2e80180013929f0524358d00c000a797402e2b6a7c0380000c02001dd40020095701c, 0x4ab80200000400c0180000202002ab2562371996891642d7460a70060000400160c042b4887004000008020020000400200800d5880200001404006002008022b20077500e27eda5a60b801a16cc34448dc616b0344807, 0x1c0000680800201801005018568d7ad300fa5c5aeaf5b2c0944293da414b49b0d00e00006e8301a00006808aee0340000dcf603400002cf20340000800c0080080716a29c178862bc030000080020085a88bae80bc03800, 0xb9d7400e036b896e69601e1fc0e56a6060435829b01e0018604e082ba173e781e8b04080005c4c1ab481b10e072b52ef5c603f4c00f00027450dbe4e05c807800036b89573066195a55121c10e0755081c5de28571e98, 0x1a62df03b2e4a1c088005c403f3ce7baefa0d501070206bc178513675b00c810000b8807e79cf75df41aa020e87173ae80375ab3c2e34e0b05720f3532040002e75d00380dae201e0743f81cad59e00830a536b084400f, 0xcf39eebbe835ceba00701b54e29e13579023606bd012af602c0500a001a62df2186679e957680ae95db4bab1aee0eebc1af02204c1ea7f500a21438f302200164aca63804c00698b7c86199d8e022a734982bd42c3c2a011, 0x1a00006009010c8c0400001402c048080020184500c00002401804d0202c000090060119100a00001c0080d011a20048000020200180400c030ad00701202803800036b88078100140715dae34fda636900a0000417100f, 0xda60380000e0220181700e00004004a8c022000048070075c40800001c0194980f0000200100700a0040200e01c0004d89ecf39eebbe83653a20178a501ab38af33210c0380009b13d9e73dd77d07a2017aa00a26cf4a019, 0x18ba4008000100140380201800406801000024072cf012000070010146cc0700001801d5000e0000100380c0160293a009000020010090180042880400003801aee0060000780300822001800012ce80780001e04407006, 0x180100c0441f8010000240080c00401c08004d940040000200e0214c8020000100500b11200800001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 1581345 183072 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2252 104 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 183072 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
