import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0x2d0630001b0630006e24b0006e14b, 0x5c0630003c063000650630004d063, 0x1c01b28b1c01728b1002718b00078063, 0x51671000496710004947101401b48b, 0x49c7100049a7100051871000498710, 0x56671000526710005a47100051c710, 0x5aa710005e8710005a8710005e6710, 0x598810005d681000596810005d4810, 0x5dc8100059c810005da810005d8810, 0x5a4810005a0810005de8100059e810, 0x5a8810005e68100056681000526810, 0x5d491000494910005aa810005e8810, 0x418910005d69100055691000496910, 0x49a910005d89100055891000498910, 0x49e9100055c9100049c910005da910, 0x56691000526910005a49100055e910, 0x5aa910005e8910005a8910005e6910, 0x49ea10005daa100055aa100049aa10, 0x5e8a10005e6a1000566a10005a4a10, 0x59cb100055cb10004dcb100049cb10, 0x5a4b10005e0b10004a0b10005dcb10, 0x5e8b10005a8b10005e6b1000566b10, 0x5a0c1000560c100059ec10005aab10, 0x5a8c10005e6c1000566c10005a4c10, 0x5a4d10005e0d10005aac10005e8c10, 0x5e8d10005a8d10005e6d1000566d10, 0x5e6e1000566e10005a4e10005aad10, 0x5aaf10005e6f10005a4f10005aae10, 0x5e9010005e701000567010005a5010, 0x5ab410005e931000569310005ab010, 0x456618005546180045461800354618, 0x45a618005586180045861800556618, 0x45e6180055c6180045c6180055a618, 0x526618005a4618005e261800460618, 0x5aa61800568618005e661800566618, 0x458818005968180045681800594818, 0x45c8180059a8180045a81800598818, 0x5a4818005e2818004608180059e818, 0x454918005aa818005e681800566818, 0x458918005569180045691800554918, 0x45c9180055a9180045a91800558918, 0x5e2918004609180045e9180055c918, 0x5689180056691800526918005a4918, 0x59aa180055aa18005aa918005a8918, 0x45cb18005aaa18005a4a180045ea18, 0x5aab18005a4b1800460b180059cb18, 0x5aac1800460c180059ec180045ec18, 0x5aae1800566e18005aad180059cd18, 0x5ab41800569318005ab018005aaf18, 0x498520005165200049652000494520, 0x51a5200049a5200039a52000518520, 0x5a45200049e5200051c5200049c520, 0x5a8520005e65200056652000526520, 0x45672000494720005aa520005e8520, 0x45a720004987200045872000496720, 0x45e7200049c7200045c7200049a720, 0x56672000526720005e27200049e720, 0x494920005aa720005a872000568720, 0x498920004589200049692000456920, 0x49c9200045c9200049a9200045a920, 0x5e2920004609200049e9200045e920, 0x5689200056692000526920005a4920, 0x49aa200045aa20005aa920005a8920, 0x45cb20004dea200045ea20004daa20, 0x460b200051cb20004dcb200049cb20, 0x49ec200045ec2000526b20004a0b20, 0x526c2000520c20004e0c2000460c20, 0x56932000526e2000460d200045cd20, 0x5d462800494628005ab420005e9320, 0x498628005d66280055662800496628, 0x55a6280049a628005d862800558628, 0x5dc6280055c6280049c628005da628, 0x56662800526628005a4628005e0628, 0x5aa628005e8628005a8628005e6628, 0x598828005d682800596828005d4828, 0x59c828005da8280059a828005d8828, 0x526828005a4828005a0828005dc828, 0x5e8828005a8828005e682800566828, 0x49ea280055aa280049aa28005aa828, 0x5e8a28005e6a2800566a28005a4a28, 0x55cb280051cb28004dcb280049cb28, 0x520b28004a0b28005dcb280059cb28, 0x566b28005a4b28005e0b28005a0b28, 0x5aab28005e8b28005a8b28005e6b28, 0x5a4c28005a0c2800560c2800520c28, 0x5e8c28005a8c28005e6c2800566c28, 0x5a4d28005e0d28005dcd28005aac28, 0x5aad28005e8d28005e6d2800566d28, 0x5e6e2800566e28005a4e280059ee28, 0x566f28005a4f28005aae28005a8e28, 0x5a5028005aaf28005e8f28005e6f28, 0x5ab028005e9028005e702800567028, 0x494730005ab428005e932800569328, 0x498730004587300049673000456730, 0x49c7300045c7300049a7300045a730, 0x5a4730005e2730004607300045e730, 0x568730005e67300056673000526730, 0x49aa30005aa730005e8730005a8730, 0x5e2a30005dea300049ea30005daa30, 0x5e8a3000568a30005e6a3000566a30, 0x51cb30004dcb300049cb300045cb30, 0x4a0b3000460b30005dcb300055cb30, 0x568b30005e6b3000566b30005e2b30, 0x4a0c3000460c300055ec300045ec30, 0x566c30005e2c3000560c3000520c30, 0x45cd30005e8c3000568c30005e6c30, 0x5e2d3000460d300055cd300049cd30, 0x5e8d3000568d30005e6d3000566d30, 0x566e30005e2e300049ee300045ee30, 0x5e2f30005e8e3000568e30005e6e30, 0x5e3030005e8f30005e6f3000566f30, 0x5e933000569330005e703000567030, 0x45ea380049aa380045aa38005ab430, 0x49cb380045cb38004dea380049ea38, 0x4e0b3800460b380051cb38004dcb38, 0x51ec380049ec380045ec3800526b38, 0x49cd380045cd3800526c3800460c38, 0x5e93380056933800526e3800460d38, 0x5dea40005daa400059aa40005ab438, 0x460b400045cb40005e8a40005e2a40, 0x5e2c4000460c400045ec40005e2b40, 0x5e2d40005e0d4000460d400045cd40, 0x5e3040005e2f40005e2e400045ee40, 0x55aa480049aa48005ab440005e9340, 0x5dea480055ea480049ea48005daa48, 0x568a48005e6a4800566a48005e2a48, 0x4dcb480049cb480045cb48005e8a48, 0x5e2b4800460b480055cb480051cb48, 0x5e8b4800568b48005e6b4800566b48, 0x560c4800460c48005dec480045ec48, 0x568c48005e6c4800566c48005e2c48, 0x5e2d480055cd480049cd48005e8c48, 0x5e8d4800568d48005e6d4800566d48, 0x566e48005e2e480049ee480045ee48, 0x5e2f48005e8e4800568e48005e6e48, 0x5e3048005e8f48005e6f4800566f48, 0x5e904800569048005e704800567048, 0x5e2d50005ab448005e934800569348, 0x5e6d5000566d5000526d50005a4d50, 0x5aad50005e8d50005a8d5000568d50, 0x5e6f5000566f50005a4f50005e2f50, 0x569350005aaf50005e8f50005a8f50, 0x5a4e58005e2e58005ab450005e9350, 0x568e58005e6e5800566e5800526e58, 0x5e3058005aae58005e8e58005a8e58, 0x5e70580056705800527058005a5058, 0x5ab058005e9058005a905800569058, 0x5e2f60005ab458005e935800569358, 0x5e6f6000566f6000526f60005a4f60, 0x5aaf60005e8f60005a8f6000568f60, 0x56706000527060005a5060005e3060, 0x5e9060005a906000569060005e7060, 0x5ab460005e936000569360005ab060, 0x566e6800526e68005a4e68005e2e68, 0x5e8e68005a8e6800568e68005e6e68, 0x527068005a5068005e3068005aae68, 0x5e9068005a9068005e706800567068, 0x5ab468005e936800569368005ab068, 0x566f7000526f70005a4f70005e2f70, 0x5aaf70005a8f7000568f70005e6f70, 0x569378005ab470005e937000569370, 0x5e938000569380005ab478005e9378, 0xa9062010a10620109906201005ab480, 0xa146201089462010b9062010b106201, 0x99882010bd862010bd462010b946201, 0xb9882010b1882010a9882010a188201, 0xac4a2010a44a20109c4a2010bd48201, 0xac4c2010a44c20109c4c2010b44a201, 0x9c883010b4e22010bd8c2010b44c201, 0xbd483010b4c83010bc883010a488301, 0xa9ca3010a1ca301099ca3010bd88301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0xb4ce3010bc8e3010a48e30109c8e301, 0x920c4010bd643010bd8e3010bd4e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb4cc4010bc8c4010a48c4010ba0c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd904010bd504010b4d04010ac90401, 0xaa4e5010a24e50109a4e5010bd64401, 0xac525010bd8e5010ba4e5010b24e501, 0x9ca25010bd925010bd525010b452501, 0x92506010b4e25010aca25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xac906010a49060109c906010ba50601, 0xa49260109c926010b4526010b4d0601, 0xbd526010b4d26010bc926010ac92601, 0xaca26010a4a260109ca26010bd92601, 0xa25070109a507010bd646010b4e2601, 0x9c907010ba507010b2507010aa50701, 0xb4d07010bc907010ac907010a490701, 0xbc927010a4927010bd907010bd50701, 0xbd647010bd927010bd527010b4d2701, 0xb4d28010ac928010a49280109c92801, 0xb4e28010a4a280109ca28010bd92801, 0xbd649010aca29010a4a29010bd64801, 0x628a31105a8a311062c831105a88311, 0x6aca311062ca3110828a3110728a311, 0xa2d4311062d431107b4a31107aca311, 0xa41431109c143110a3943110a314311, 0x9bd631109b563110a31631106b16311, 0xa3983110a35831109b583110a3d6311, 0x628c41105a8c4110a41c3110a3da311, 0x6acc411062cc4110828c4110728c411, 0x62d44110838c4110730c41106b0c411, 0xab944110ab14411073144110aad4411, 0xab564110ab1641106b164110ac14411, 0x8ad4511062d45110ab584110abd6411, 0x8b945110839451108b1451107314511, 0x8b5651107b5651106b1651108c14511, 0x62d461108b9851108b5851108bd6511, 0x9b14611073146110a2d461109ad4611, 0x9c146110a394611083946110a314611, 0xa31661109b1661106b166110a414611, 0x9bd66110a35661109b5661107b56611, 0xa35861109b586110abd66110a3d6611, 0xa3da61109bda6110a39861109b98611, 0xbc14419062d44190a41e6110a41c611, 0xbb584190bbd64190bb564190bb16419, 0xbc1c4190bb984190a39841909b98419, 0x730e51906ace519062ce51905a8e519, 0xa3145190a2d451909ad4519062d4519, 0x6b165190a41451909c145190a394519, 0x9bd65190a3565190a31651909b16519, 0x9b985190a35851909b585190a3d6519, 0xa41c51909c1c5190a3da5190a398519, 0xbb5671909b567190bb167190bc14719, 0xbb9871909b987190bb587190bbd6719, 0x72906210629062105a906210bc1c719, 0x731062106b1062107ad0621062d0621, 0x73146210b2d4621062d4621083d0621, 0xb4146210b394621083946210b314621, 0xb3d66210b3566210b31662106b16621, 0xb41e6210b41c6210b3986210b358621, 0x73148210aad48210a2d4821062d4821, 0xab948210a394821083948210ab14821, 0x629272905a9272906b168210ac14821, 0x6ad2729062d27290829272907292729, 0x83d272907b527290731272906b12729, 0xab14729073147290aad4729062d4729, 0x6b167290ac147290ab9472908394729, 0x62d49290abd67290ab567290ab16729, 0x9b14929073149290a2d492909ad4929, 0x9c149290a394929083949290a314929, 0xa31692909b1692906b169290a414929, 0xa3d692909bd69290a35692909b56929, 0xa39892909b989290a35892909b58929, 0xa41e9290a41c9290a3da92909bda929, 0x8292831072928310629283105a92831, 0xa2d283107ad283106ad2831062d2831, 0x839283107b528310731283106b12831, 0x73148310a2d483109ad4831083d2831, 0xa39483109b948310a31483109b14831, 0xa31683109b168310a41483109c14831, 0xa3d683109bd68310a35683109b56831, 0xa3da83109bda8310a35883109b58831, 0x73149310b2d4931062d493109c1c831, 0xb4149310b394931083949310b314931, 0xb35693107b569310b31693106b16931, 0xb3da9310b3989310b3589310b3d6931, 0x629283905a928390b41e9310b41c931, 0x6b1283907ad283906ad2839062d2839, 0xa2d4839083d283907b5283907312839, 0xa3948390ab1483909b148390aad4839, 0xab5683906b168390ac148390ab94839, 0x9bda8390ab588390a3588390abd6839, 0x83949390b314939073149390b2d4939, 0xb31693906b169390b4149390b394939, 0xb3989390b3589390b3d69390b356939, 0x9ad4941062d49410b41c9390b3da939, 0xa31494109b14941073149410a2d4941, 0x9b169410a4149410a39494109b94941, 0x9bd69410a35694109b569410a316941, 0x9bda9410a35894109b589410a3d6941, 0x5108200049082000390820a3da941, 0x4b882000690820006108200059082, 0x64882000638820005b88200053882, 0x4a1020003a1020006e0820006d882, 0x6a102000621020005a10200052102, 0x639020005b902000539020004b902, 0x3b2020006e1020006d90200064902, 0x632020005b202000532020004b202, 0x5ba0200053a020004ba020006b202, 0x6e2020006da0200064a0200063a02, 0x63b020005bb0200053b020004bb02, 0x64b820006e3020006db0200064b02, 0x5990a0005190a0004990a0004190a, 0x4c10a0005390a0006990a0006190a, 0x6d90a0006490a0006c10a0005410a, 0x5298a0004a98a0004298a0006e10a, 0x4b98a0006a98a0006298a0005a98a, 0x5418a0004c18a0005b98a0005398a, 0x6d98a0006498a0006c18a0005c18a, 0x5ba8a00053a8a0004ba8a0006e18a, 0x5c28a0005428a0004c28a00063a8a, 0x6e28a0006da8a00064a8a0006c28a, 0x64b8a0005c38a0005438a0004c38a, 0x5b992000539920004b9920006dc0a, 0x6c192000541920004c19200063992, 0x4ba120006e1920006d99200064992, 0x4c21200063a120005ba1200053a12, 0x6e2120006da1200064a120006c212, 0x64b920005c392000543920004c392, 0x5ba9a00053a9a0004ba9a0006dc12, 0x6c29a0005429a0004c29a00063a9a, 0x4c39a0006e29a0006da9a00064a9a, 0x6dc1a00064b9a0005c39a0005439a, 0x5c322000543220004c32200063b22, 0x6e3220006db2200064b220006c322, 0x64ba20005c3a2000543a20004c3a2, 0x5bb2a00053b2a0004bb2a0006dc22, 0x6c32a0005432a0004c32a00063b2a, 0x4c3aa0006e32a0006db2a00064b2a, 0x6dc2a00064baa0005c3aa000543aa, 0x64bb20005c3b2000543b20004c3b2, 0x44000000240000000c0006dc32, 0x94000000840000006c0000005c, 0xcc000000c4000000b40000009c, 0x57400000564000000f4000000e4, 0x5ac000005a40000059c00000594, 0x5dc000005d4000005cc000005bc, 0x60c00000604000005fc000005ec, 0x67c000006740000062c0000061c, 0xcdc00000cd40000089c00000894, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10b4000010a40000108c00001074, 0x110c000010e4000010d4000010bc, 0x113c00001134000011240000111c, 0x1cd00001164000011540000114c, 0x23e000000f5000000ee0000043d]
private def sub_c_0_0 : List Nat := [0x9dd3bd6a80051f4a16aceb5aa00147d289d4b54002d430021c912ad300002962d45aab58b8ad40013de9552c9f33dc00507a513de7c4f70014b2954f79ee00147d07a1141c0052ca5541e83800a554b147a8f0014a951d2d, 0x26eb1275800a554b14e078536b316d82e9d60ad4d172246abd4a0991c8ad275800a554b170af82460654d4eb0014aa962d437e22d579382e4b114d133056b8675000a56ba41f044618b58002d5a554b147d079d942676d0a, 0x2d4256ad0a9e13c44bcf25f53d0144f59ed3b000528a0eb51568e29d65fd6aaed9e060c682b455222a75800a5141d6a4f7a554b147d2b1c4ab56129857a342782c95aa358894fa5381e14aa9b516b58544ea9d61116e028, 0x9dc0027bcec9f5402760009fd3fe760009ef4ad47d2aa586000b2ad9d6ada764fa9da2a17face5e6b581f097538c30b9a27536b2e773081344d95a29a02e6000052b0500b183cee00141d4797f10cada76800a54a3e95ad4, 0x9d93f67a0a85e6c147103e590c306804444eb5d56a9c5f65c40d29b9e80027bcfa9f93d0004f751f3e8430a85bb3bc0052a9eea3e83d28a56b5296097a1542d84509a193ec544fd9d940681504a0b4181f2dc244b5d69936, 0x56c76675800a0f4a16a0e29d6aa4730d05893ac0052c5aeac09b4f40014ad479809e80a0f709760cc1cf6af70014ae9552c050c257b82e3dca717a9393b0b5d7a1353dc00147d07a514ad6a52aa58602774ef5ab3c281501, 0x60834c6183f5153e0004f7a0f4a16a52b244af16e0d007d3c2832d5a0b3ea7dd049fb406764f60014ae9552c5ee600141ee9d6bd27aaf5058a6c9c1375613ac001d83aec027a800a56b50c01ee050bdcf6af59e848a75b00, 0xa594a8c02f79d73d96baad5605c94d81a59610968cf826cc147a04351c6000052ca54b5d58172536ab40d2cb084b703c29c556c101fa26154c15454f81a43d94b2ba3833e00052aa58b5d58172536b2d5587805a10947292, 0xa554b295cf39e53c56acfb9fb3b280d0202d3b5774eb1c4af5612a912e4a05429c5cc1e07aa9b5e44dc143071ea0016a28f9e73ca78ad59daad8542ff5cc3d675800a560f87a8a951a3d40052aa594ad4eacd02cbdc00528, 0x1ea340c3abf6003887a800a573dd47d07a50ae0142f202cb70c04fa10c3d5772bf30e389800f5000ba975aec37eba8004f7a0f4a295ad43013cd6c2b807d3ca78ad59f53ee7ececa034097b8d01eaae0004f75a941e9428f, 0xa554b27bd280f0a70b9928596bb021cfa51c3d278800a554b2942d75605c94dacb084b45828f4086a3a758009eea3e95d2c300baa7d0869de2a17303e1eab5d699361ea00147d2b5a941e941805d4219772b8050b7179016, 0x616b95860f444caa5718d01a86fd5f2be0014aa961809d6bad6a973536b2c212d50014ae9552ca50b501f29c088c2d6630c1e80715eac89da3416acf05aa0029552c9ef4a275adc60b3c54d9265d6a567d0d41e8aa575800, 0x14ae83d2aa586016acf43dabc15f2dc5e405975a9b5561e14e1285dcbb14b17f1acc01571365340ac1fa9259430c722a718600295d2aa5941e940162e64994e2ba038351802a91c4bac0052ba554b2942d407c10913a9b, 0x12e30c0052ba554b27c2a756c059801d9038a70b9a9b596aad5f2dc6084a01f8aa52ca69450d21ea00295ab80506007a8c31c8a9d5b0163b2c0061800a5141d6a2ea1c45fd54abf1a0a9c0052aa58b5d56ab00345c94d8e4, 0x5e6c30710fa592ae00052b51f4aa960f55aeab40b18007c7b85430c08889d4e2fb2e20694dab8000c2985a273dc0029628f60ab44541800014ae9552c0507b98481605cab54e1391ea00147d2b300ae0142ea186c207acef, 0x1c422c0052a51f4ad6a2b812eaf8f6b0705142e860a8a154244309a07cb99864ee24411113816578b69782b41a03e95229651838c45aa511600295b0860c0a15f0005a94ad47d07a513bd750f55704895e2dc1a00f8f70a8, 0x566ad80b0e30014a947d2ca56ae04bd0aa16afa84d0c3da2185430705022d6baad26c05969cee07cb9845800a54a3e7bad4a5741e942b812f42e8650aa133ee7ececa02af8f6b0705021845adc5e44880b2eea0461d5fb00, 0x517408b88e6a02a71664ec0882ae7ead15df3ec4ca9f5ec614142bc1c80006188b1c60029652aa56b529450711638c712a6552a38682d755aac0c38e402c5c8140f55eaa6c1688b0013e27a18730e002758e430e0029588b, 0x59023015adb51426472800a554b0ec01b5f0a6d459711a2a71660e51eaa281582a58e0a8000995b6b1c4482b5283d40052b15c0f81409b606398002d4a0f4a2964f7a554ad6b88b56e3100b2b3564388ec1d9034a9958a9b, 0x15c7b9860f451c398152cf5f45c89b29b556be03c04202e0b54e2da302b854a08c1a4a5872000a514ae9552c07c7b85730c1e8310152ab2e2a716607851634472ab958cbe089183304b0415000188aac688ae268bc07cabc, 0x5b40a0c0af81ea0029552c54cb24618d2220a703c29b5165c8622af1ce0029552ca56a3d802d753a1e14e1711c6bcd672fc26c0f95f2cd12e068722ab188a30738d258cb0c4c0e50014ae9452aa5822d5b8c45ae3916683e, 0x58c0a07a800a554b295a9d5ee0f89a000a554b27bd07a56b5147d289f53ee7ececa02b5d4e8785385c6810e51503d15728e086b2c7a81a1ca0029552c51f4a295ad753a1e14e1715962a07a0e751c1dd4a12557a4d816ac3, 0x53a1e14e1711c63957b93402c3d4212cf5c8b61658285f44d95f2f812e75cc0ab55c22b8e0ae51ca0029652a9ef4a283ad4a573ea7dcfd9d94054e87853838d6baf72680582150659f416818f55e6c309b0ae5183487d2c3, 0xa563947129d0f0a716bd095414289209753cbb43b9c15323495c82926ab69848420506007a800a54a3e9629d0f0a7071ad71cb4255050a248a7976877382231462921a425d5caf30522a16d2d10843940052aa594ad47ad7, 0x1c61e14e1711ca3887a8e451c1dc0daab5962b4620435a6a306928a528494922e9540bb80500a0014aa965289ef41d478e51c4b5d4e8785385c4718f59f45fe778a853025c0dabe556b2c9b0ad5a63d40052ca5141d47d2a, 0x5a2b4c540980014b29500a5362b54e2d72e4a74718e455cabd4882a5eeb340e0e55b82604daf60540028388c10eba97717f1ca0029652a53a38d6ba9c0883996602a0380a80052c2e65c56b8ad0014b283d28a54a3d4ead7, 0x2502315f29c5587b40e3075e40a07d0000542607a8980013de9582a5a94aa7d1ee5d40f8912a11ea0027bad49f4ba9711221300029552ca56a3d4e80a5362b54e02a1300f8221ee6182a015000a554b14782a5ae0294d972, 0x60461c0052aa580b09ba9b26e0029452a054b5283a8f1c4a8cc01225d45fe77a9812e0ac9a1800014aa83a8f546a84bfcef54425c159343000016a02a610c1899934000b514782aa554b2958e3244ba8434ef5ccbb84b83e, 0x51f4ae9552c1f421a77ad65d225d4e0f507caf8569366187b44d29b534aa913af002e3d400507a514ae9552c054b51478f5150b38711801c60f9862270882b8c3a9c5182b46b29b596af00d922530ba8430f5000b5099937, 0x2614788a1502280052ca540a96a28f114a8cc02f359c25e85134a127b415886530a88912ee2507054e2ba0ec3554d88a0014aa9628f1f43d684aeda1425d79add3b0228c1878554a7150124114002952ed53e700ec000, 0x244499752951a8aa47d17f55c5c965018598ab057180590be44d8fa0014b29502a5a81dd4d82b270c116f9333000016a52ca540a8455281303d1470775364994a8d455248856abd5dc3d4462ac1f4000158415deb64c10f5, 0x5320004529352600294098a594a81508a1e8a39518410eea6c56a9c1f4a854b8d4516a54c1abd056bbd6c819030605572cc5584e0562f01580028388a2fe49d571830014a04c52ca54b50155071143d1470775362b54e041, 0x86ad0bfaae5fe4940b294a0439c6980a000b5174922250bb95a000a594a8050785385cc71a8e524ac46201a556ac800507a503887a2ff5620004528e560002945071c4ab40052ca54a6954800a594a94e29d0014b29529b, 0x59006c0008a570b200052ca0f4a8921bf24aa71570782fea7d5c000a54a8150000a54a795b000054ad15a000114028050009ef4aa964fa084ac83b80a5340280052ca553de942d4a0f4ac214fa9f73f6765010f0a7005077, 0x562ac40008a55eb900052b02cb740052b5a94056c000a5141e7ead60002627bcfb5aa0016a02a244b440002a5a834167800584761669d800141cbfacd0000a86a2c8000ab5580780ee06d4eaa915ab2c2100a086ad15b2a0, 0x53a1e1562e40385c958af2552b989b818594b417f9d85a2bad6faec0000a8932eb0014aa9628fa5010575ad72e6a70202d01503d1472d00014a947d2c0825c4b929c522100542d05d60001513726e0016a02a266b9800098, 0x30cba4c30005322b54eaad1c631145ac83b0bdc72afb1ca000452a65f60003c29915a38d67ad15d4b556b4ec5b14096eaf55ec111862e51f423154ae42e4bdc0052b07cbd8002d10f0a6471aec5e42317302e5c0bd4000ad, 0x522a44005281303d0ec0005534b4b901b1543940008a55c2a8002ad56006d4c8e515aab17229d0385c954819594b40551860360017b0446186180029915aa7556af226e61912ad22e4aa85528b5907617a8aa000b69782eb, 0x1ac000452925240004c08a564ac8000ad53a395488aa55a06c0c8ac5a41017782b57ab35752a15a2a880052a542a84002b055a76179a9115a3549c29d57461975927544a440001c0366197f98600006d6e81c6000700008a, 0x3b0ac548a990ecac94ea92526311558173b2bf96288c30aa586b2f5604ae814aef58c3dc1480055a761799111f0b196d1ed6040017309b5eabd40002a5eabd4002d4244231702f5000a5d6e2cf1acb984dac558a000150d6, 0x134af84b800114aa1540000521dd4c8ad53a3e8c32eb52ab2146ad15d42317aaee60ab34158aa30ac1162800a554b16a52b2e4b5c6a173538101682cc618bcc0c138056b687b2c6266b7d7a12252e0581f2ff30a001582ad, 0x52ab686a227584c10911335beaf80052ca554a2838975365c4b9123538b396929f1c45fc202bd5300ac0caef1340029652aa5141d6a28f536a69519712e448d4e2ce5a4a7d4a8e22fe11068abd5d2b4d451225dc22557897, 0x550614882cd57a25c15ab912e0029652a5a8a6c4d2d72e6a704babd5304e015926080ba0dfa955b43507b2c258c48899adf12e0029652a12eaf54c02b5362696b973538b280c2cc57c604932f05d289c93000a594a96a29b, 0x55a06c0c8ac5941004d297542b3d642cd516a555eae81aa0640008a0553a86a8000362b1862d112eba84d0a959a3517408c134000452b71a80004502a54e268000290eea6456a9d5a2bac7d2ea52ab15562e40305c86aaca, 0x55a0655807703200296a8d110a4c3ba99590bad4a89a00038c562930801dd4ea9915a22000076532a88b929115a064c32f352e0ac9c2cf590ae96228b24eb986aae95c2ba1138885e0aa8c0840000a655117215aa7472a91, 0x1a83547b0a961889c998770eca48b98000322a94c9262e44e1652f03ae4cc0029924cb40930000322a94c8ad522a74202eb52a6149300012e0a43ba9915aa75562e40305c9652d030cba54b927590a547b000114ad46a800, 0x618aad7b0a952ea8546acf1aca954b0f9222035522da1127b55c80d00141c0680d00022959a8d000bbd6513630a0017f81aa5a1dc148970014b40c8ac5e62b548a9d0ee0ac201265de25c0c0ae5981000052d0322b17989a, 0x15cbf8ec87601aa757c2e6110b797008901a0004d17318810155d2d0322b14c89715cbf8ec87601aa743bab002e2a9799361a6be15cae6110491700d30000a89c888000b444429d15aa643bab0052a49569d815c31179afe, 0x154aa5799361caa6471af6084c317e0175962b96eaf83ae3541f80005461c0b800a5a2b04d0195e62a8b98c4080a655581712e6145703f5fc34d5500d3da2656d2db3080340052d1345cc20299188aac0b8d355406456097, 0x59e3596498700003471973000444551390000340d911000265580d300025cec099000034c303f08425c000e353a2b54c877564ac1492f615c761860420014b472a990f0a740d8aa5520fc4bab4596494052b607e0029681b, 0x3b0ac021acb0341e14e9875e44dcf6ada5ceb08e0293000221732d1250b80f6800132034ecacf584b457baee53a4a0ec8000544a0940001320349c973222b255fad158461c8929d0f0a65458e52e4310932ca1aa060ec800, 0x518b1c4d8290014b472a990f0a740d8aa552a4d799365b249092aa052cad1740291a43597b2c602e06c002270154b43b829052002968e55321e14e81b154aa4ec2b030e10d49af602eaf1689285c6bb892a930014b472a99, 0x5304d15000015434d49a980004e415936552a4c000d6248a646b0001544e49c12400034c5502d1ac000ec8970522a80000d2220a42101c5f4b98173090520009c80d2225ccec2a91ca06c92a9944ca503c2cb53a068692fa, 0x1a12559000a574a4248490007655219955a000552a03c2ab000097400a9c000975402a9521d9a1a7d4ee98c400784ccbdd54a0004c2004000004c1f53ea000ec9391a6ba950ad15480029552c5da70092a9f5341dd50800, 0xd41a8002d4054588b1000568ace24abe4794855ac604891ce3926157c00159c498c91a530ab58e54852224557aaf8002bd9ceaf4004e59cca1d5e800a534815a8009a334a69a8156800286c4e566000155295a84f49e800, 0xa4148691040000ad159c492c48f290ab58d0b16968ac032bcc4d0401a83547b0a961889c998770eca480c800a5aa0d320c4178300202997021d8aca9d080000151592b20015a16227a124352bf58a0029552c680afc0052b, 0x1a4e4888ad5321e02101b07e8996581a5524d89aafa612b989a80001a1249eab50814844d0a926652d1380005452ca5800a56b502e95467652c0002a5a852c99800a5615054800a461d84d00096b2da5ba620ec00294d0d, 0x524bc56d98458c0009c80d2e712456a990f01095483f3b061d61125528349460bc188a59582a10368996581a2b3351322b45671a2302812c68612238157ef623908302882130c0d8645f949000a0e5f8bf000a560500a000, 0x6bcb24cf8cd81ae8c799200014a04c0f31e60016a0cd19a0029529f59c00175927584b34002f95f426d638002720356329d0f0a647297224cb296300001a2b49aa995de1e02103f44cb2c0d2f85cc4dc441ed02ebd16d2f6, 0x30e75e7a8a01aa311c08bf5143494b08c578220732f1524a480028f1302805000001a444b99399a8a06304534c8ad14e87830c070312993b0a447286c1f40615f8d55983105e2c715ca2d9213859029566ac259cb68900f8, 0x17e0013224e47f34130ce94b49163eabe001125322b45668f00cd2156b1a23a2834731540c8002225cc06c494c8acd5f13d03335024a278a71a2302814891963926158c480569595321e0212a90360fcb1a2643276165bd8, 0x7e06d132cb034760c3ab05524d45faf826e7b56d2c224aa84cc9906922fc0000d2225cd322818aa8e456a990f01095496307e06d132cb034760c3ab02b275c6a8c4178b1dc082d17eb69451811a4ad94b08c584664c8349, 0x6913135e17e00159c4907e1011389a8c89852d2bd9d29101f80001b35056a990f01081f9d8560aa5494494c8ace344608d258d2213d092afd5f0bf15216028c7d9a096930ce907e000069394c8a062aa3915aa643c042, 0x5847856719926a7d4ee98c7ba0640017327203488a920320fd4e878532394b91265940606aa91038b1c15acc15cc104d8c45164e0c31d8590b356d0f85763e973c490c5351322b38d11814086b3689122a8bf57c8e623935, 0x54c3415e122118b941f000a528a45b800a4a0fc2a0009893166327607e0029585405630c15800a522dc5930f056000069112e64e559a920320fd4e87830c0714c9d8400a447297224c3e9650181aa31163a8b056b209a2cd, 0x9f4b8845800a56b5283ab71160f84dadb118bc4143091cc390622a651c3416102c5fe5fd76889304ae1550c300141e9552c1eaa695c2e753c898bfaae2e4a6d5582c308b6816000a574a16a0e456e22d7903e15c7b9860f4, 0x1860f8572e626e26d7aaff562c1d84a00560becf0acf584a84cc8d01c4390d19e47c23d400098412390004589569a4710003ea774c63dd1a00004503e07c0004508b18600283d289ee22d5b83e1cc26d6d88c1863897f8f4, 0xa804b8aa3b2a922bc5f1a11a23a28347319c9a80012e764552a01c878500199244498001a33c8f8491000568ad47ad214783d40000d2e64449cc570924f657cd456a10287510a4226a925122660ac2a0d451a2dd6ecc7, 0x3026b1f11ed0000a4ec2b05264d0f0a0033315cc10b72452d11f9869069f13ec859c93793a9d79be6080052946475c002684d3320c30003b0ac1001995264d0f0982304000914b49569a6639e83026b1f118200026108181, 0x3b2acd001e13324989ac688c0b15224d40520a4000d327225c14aea542b441480033315cec2005600a5499343c2608724b447e7b4148003da9a4c34ab16e7b4001d85600a5499349069f13ec859c9378ebcdf4eb2ae639e8, 0x9907a0c09ac7c4608002a43b22a84baa0566785001991a00651dc494731563125e8de91014a3426b38cc100012e2a9501d95484d0f59b87c64d4000984384d0004cd9be914148005660647ac53052064002a45402a84b80d, 0x9688f26a9e14006662c0d016f2ae63a2c3dc824eba809c93889aa090012f414935412001222728da7b8000aa54025cecaa43d0604d63e23da000552a012e765522b30328ed1e4d5506785001991a09b642a803051d05b83f, 0x822e54f1a150014a0821040014a2838d81b0002839772ee0004c20540a0004c215412002940981e23c4002a43b22a84baa0566785001990328ee2c0d096860a559ed07e8250847430400255cc7458840002a43b22a84baa0, 0x40a7a6098d8396e460b9e33d2002839cb396001501e23d2e45ca1003d2002941002000004c20740e002940981d6854005072fa5f4002a454101c78a0940b014bb99f42a788f4c1182a71d04800a0e71ce3800540e486c104, 0x12ea8006ab33c2800cca3b24d160684740924f624a153af261402868c72ee421e949d1b623a5c42a00006cbd26b37cf4abd2d81c504a150014aa96341412002958710e20016a02a2d85b0002a0548824d897d33b0150aa07, 0x4006651d9268b03423a0493db31cf7277892854c491d35cb6513041552395474777a4988a6c4723a0014c0971a6b6420a1c49c161a4a8e0014b2954f751ea6d4d2a353ca50b89729f43445428b55e31071a1c000a90ec8aa, 0x23a001520aa54025d4c0d33b24e5599e14006651d9268b03425a4499567b663a104ef1d09e91d0727c50901b5b21dc929c035ca650aa4e29ef141c8001a61de3bb574c415a23a15000a90552a001a7654c0d312e4e5599e1, 0x9298a2aa150ee1054c97224e4e0a7ada78a7e41c80027225c550d33b2aa47281b24aa651328e05a6416d215000a90ec8aa12ea81599e1400664684494cc2de6ac745069b51cc858ab1894025e8de91266a6f9be8d09ace3, 0x45d231272150ee1054c97224e4e0a7ada78a7e4020004c49925c291000a815200d1a67645513912eacc0ca3b3327850044924d2d22c0d03040e48ec8291a9b53c4639ab2313aa7a48293a45a719d1375224df4691d22393d, 0x52600149cec52600149ad6526001522d552600252cc33daa48001d746b2624ba5349d2588e800540a90068d33b22a89c8975674855ac5c0924f624a918b52e0cc9e14004d4030044887b632a3946d384ebce34a92d25591d, 0x14ad6a505554000151602c0000450e71ce000068973b24454c0d32722a8b9a910ec1083b8410ca1794c9855b2a5056927270061662ba5b4354570f86086004daa1576d70d6aa6000b508c2a10014aa9633e52800149ad8, 0x45d2312748b54caa47281b24aa65132b90f00b5658e753ab6a815031a4580aaaaa518a594a08c3080a170d061360d578bd64222180052b06a0d40052ca0f4a947d2b53c218bfaae546a689b2b15c20a01400026c4956f2b1, 0xc24ec2b05beb81589bf552b9c2091d0009112eabd9d09144300012ea80552a43b32e224a91566664f0a00a42ad62d45c008475490b791a2180200027225c6980d132a4c551d95305cc2493d5231683b03f9047b4ebcc3, 0x534a8d0e1712e405871923538a7d4acfa1a22a07a28a55eab8448ab2feb6c45aee5820b843912578058001d927225d4c00d0ecacd548e5036494ab299416ae54a0787883dc088e8766cc46c0f70014a4740e80014ac08811, 0x1521d95993d0920ac6a28d5f6b76818c307caa8572e626ebd44d91da0c3dc2107708217d4c8875b222c5681834a361a43ba1500ac005292e82a0002d46763208c32b1160016e8165fa21c0052ba594aa7ba8fa5141d4dad0, 0x8ed11d154a3a274568bcd79b2a1928ce207c0003b45a8e88e632a4457b1c12d0390000349e8492960ac002a012e2a8ecaa45660651d9993c28001ccb8008608434651a00ae2e0040004444ca932e64e46980d12ea60ec933, 0x9aaa0c6880054876455097540accf0a003320651d83e24d1606800489298522c6f9d29104380001aa804b8aa3b2a90998a9892011322b30328eccc9e14001d815839a1d440684658b11b235a4410ca0d5ec554b53a144248, 0x4b91ba23c7c47221c2ec585284986a000a561742e800054b50aa087000035500971547655244900899159819476664f0a001524cc1f1268b0340438d10572c51e4d04891be74288490972374474720f8004748c88e51e455, 0x44c0b5a4ada32048c0000d3b24e4550d312e8e49e91223aa7415878532394b91272701042b3c55b47e4918000545148e8000545988900001a1249e86a2c4cf47b8008ab121208f40000355204927b4855aa448df3a144248, 0x1a34cec8aa27225c2493d07d124022645660651d99940035232cd01e88e491c7d49c8543b8415325c89393829ef156d1f91a80000693912e2a8699d94721249e8870ba3de6a92367a1b42829d08452c56aa90365354c925, 0x82a64b912727053de2ada3f2598001391a625c06a983b2a913223926e2b47292753a1dc208625b2638a2b4d33e5500023931cd44a280001a34c4ba394c8a643c077086a740d9593eef35e4a0726e0013096c9d24d8002a4, 0x2e6a612704927b125322b33c2800210771f41043129930ab645697224e4e0a781878aae96d3001aab31640c41782b87c2bc63260164ae613623580abb1d0691d3b4d1b02a1dd171000a90699d91544e44ba4e3328010a877, 0x8fa9392547c2a8598b8aa91ca06c92a9944cae54707805a16165ada1cea740d502a06564692aa518a58620bc118611ba0285c22c8468a8a0c26c61c19414361e4b311d02c8005291642c8002a012e034ec9111a64e455099, 0x5521083b8411581894cad924e515a699f0320004b9372a8394560c3000761580ac09212e3a0ac000a815213912e34c4ca931547654c17301aacc1f52156b124022640328eccc9e127a1246a2618de912329369d296838876, 0x1a5cc62062178c785900003293e2bc5f4871ae31a4c8e60e63850d1ea8ec1f0004889663d83900034c4b80d5304e4ecaa4892acc0ca3b0089901f52156a2c81cc7424d1611cc481e919130a4a8de9109b4e90e230c8a13f, 0x2b2de8a8000032af49b4638de90c204641349689b000032932324739d090d244568ec9709b0000545406a00012e34c9c8aa01a444b9819084104c28181aa2e02c87749e2ca2b45e48719126472072af637a5a08026861800, 0xf0f414e8d25182e0a845e2a882c1c8008ad1249b15400115223a3e26c0009c9d9530034b981949f1223ba2a4720f861aa91ca4954cab90f0a74690d45182e09b1508ad179218398c91c926039000034b98c45321e14e8bc, 0xa1f44401d120060000cc568bc90e3246c4991c81f45b8de9641f0005494368751024c8ed22008a240f8002a0154a909c9d9530034b989703293c1cc74a1aad4202003c26669089a1a04cc1f0c310eaa47281b24aa65132b9, 0x2284a41f474a1a7d5001e1332f741f0001a60349caa43b245127a3927eaa4210770961654c92769466686c4d07c001521d95402a84b8390320f9322918af17c930e43c868d21d0d0071acd99ea186f981c80013085c61800, 0x400784cc98231cb65130413ee3950e3c60f03514e83900034c4ba392fe0c0fb971036608000aa1a625c06a4f7ba074b88e5036a651307878ca746a17f00034c069393b293c210770b2a65a51272e20009c8975402a9521d9, 0x5480362418224c784aa4478a84d91fc638d13565a25e0d51899a10021ee98df80052316cc10003b2a606989701a93d1c98e5b2898209f71ca871e30781a8a741f0005402a9521d953034c4b80d03293c1c83e54b1d11cc4d, 0x890f18620b8118609b98285c249a8308d1d06fd32060972551998871d636c863b374c36016800a0f4a06d0db0ec36c00098a503ac760761d600006aa403293e2418224c0e4249bf4c515921cb447735233a8137e000552a0, 0x4c83b25c9547781746d1d26610606c10c0014a2838da1b4000151571d80015013912e34c4ca931547654c2a42e60340c83927a8001f1993c2a9424a4f5523940d9255328995c87805a39d4ebe4a0540c690d4320aa946296, 0x1881258c08d5ccc05800ad5982b8c00a83c2665003e41f0b249e83e1d04310ac568c71a13125e47711e2a462968595df1c93ad06086000054594b280012e90e5a23b2af35140a150007d4fcc672ae0005513901b1209c0ad, 0x42a98a2b24347d2d26a23b42a00088b008a84d91f9c99ab2d0ba16242a0016a5292265d1df174000a804ca9801a444b99d91544e469897548a940ca4f8906089302d1f41dd4c93824eae9642bc072108209850303545c059, 0x5a1047d0775324e093aba590af1733010846140c3001aa2b5660ae3002a00ca4f3c2665003e41f0b245c0c40b20e49e83e54a126243183042349310c81f0d06c2154c83b25cbbc42e174bbb2b07c000758db76085c00019, 0x2e62b8570002223546a800222c01000005310d0f08002722a8c29850000342c859000764c819000025c69841332000698772fe0000684227000156aac54e0e49e81907c5fc86000540264889d91544e44b8d32e6a6006aa4, 0x1f43e80018242a498e60000323554529915a165279cc4c82c859000072ac89e8198ad16d21a3e24d35230cb9476921239cc297341df949398000151492920000694b2960015212624c000b98b8514000551391a6600c0000, 0x30a78456818400355660ae3002a2078b23991dc9222e45f16e55926164001562ad54e5fd4c9247c8a54569383326140c2cc1f03547d2c857826d5da158ee8b917cab24d2e02f1a46a8490002985b28540017313626c00097, 0x47c7315482d24a591a4abf0a2784000d30a2144001392c8590001d9272494928005644f4bf9990d8a655f97228cf14e6000272518a30002725c8b90001a61b03600055aab15381949e0e552bdd05a0f89c17f3326402ca99, 0x8ee8b917cab24ca689c17f0b2a6492183248001521d930660c002a9036a3146a955290f410a9a00034c550210420004ba0b52a0004ba2651a0009c956518000551de3bc00156aa7072ac89e81954b15a2da4324d2d11dcd4, 0x48b1f4f080055aa9c0ca4f072a9631c6849891d1dce89aa912681234791f4f08002182c8f09de1640000ca4f072778924b888e4d89346353693123c849d08d91aa449be7780022e9572a53ba9b000ab153ab227a93d52a62, 0x55aa9d5913d477350e62a924a591a4abf0a2a7c002649a09854f4e953c0012d2458faa78002ad54e93d52a435388ee6a9234791f49180001ab154e0008db1bd2e29b0002c88601949e78521a3e9a91851da4848f34274a5a, 0x294000698730e60014fcd0546001264e94b4a7c000193c315921a3b3993511f1cc000064f0c56486a9c1caa5476a7e6a1cc05a730000b2218a9c0ca4f072a95321e188ea6d2212353ca8d1d82d9a8730f080053ea7951800, 0x4891b5244475369765ccb4294aa4169252dcd250485305a001568395644f40caa51647862b45b48649a5c9cc54691236a48294aa4169252dcd2504853164000698530a60009c96e2dc0009c0730b2824a594a2940009c94a, 0x5b4528ab990532700bfa9d552d24b185157e0b40000d0f0700001d938055c001d927249ca500012e55c920001ac06527aa58e80b668053498a7a31cb426c98c9244805a0000cc5b24d2e65a2a30a6001568395644f40caa5, 0xa0c3a19a10071c77932123246000ec8aa0500a00017311823000293a06a4c00293a04ab800099550aa00009901a39c73800530ae4fc80012e7e4f080001a1a8e60001ac2c80caa58e8ac89eaad05a8ee6a46847ca0a33924, 0x52c7794508c6e60a157ab6a0c6fc7402d0005cc46ab6000a6170aaf0005cc621de0004e4a694d00035816819486a963a29c477354e6456164ac956aac3c2b68a5157320a64fc9c02fea75548d21ceaa14b2ae52623155028, 0x8a91885ba6b48e0fe421ed4fe9ee644dd4ea48c0003e90c2dd3683f3db320590003aea02724e226a0f8000d654b1d15913d55a0645924f05a90e2b1238900f9322622e311d548e524a5354c9f938039d4eaae526349552a8, 0x5765d0d217c1be71d970eb1b6f861612c1be0001512c2580014c30151c0004cac94f60000681c0380006b26251c494abaa95b4ae89c17f1f46642f29969a61456ac8348061662bc1aa3e04dabb37e002242644c497a3cc7f]
private def sub_c_0_1 : List Nat := [0x1bc401db0da2eee46032b72460000682056e001521772ee002945071bc3780000d2e63987300012e8710e0001ac588e645624a55d54ada5744e0bf8fa3320702f29930a3dc56ac8030b315e2001aa2b87c2e61366013da8e, 0x8f221c2ea945700000685d0ba0006b4745388ee6a96239918e2b2b227aab5562a724693623a628b46fc6fa153f2a34ccada5e0aa472a1c1ce7015729353aaa869155550a587b88c3080a157d0613639978a0a7923a19a0f0, 0x572ae4000a00fcf995c80051e1f83f0005402404800051e240480000381881b42c80c5dc0e00001a1883100051e2d05a0005402504a00051e2504a00051e260520a400034c2b0560000355200a0140015913d0eca463ba2e, 0xa61822c100035952c7427aac8b329c477354b11cc8ac0b556aac54e641f22ba014a34f0a990366150a8ad5904e07d0181beb315e2001ab16623c5415c158c00a82e8724be40f56cc44520941680718b890572af8002a4, 0x1acac89eaad558a9c9c17f3321594c98515a5280c2cc7c8354571e1582f75732b651cc44520821680d83f19f62ed382d836000a90cf99f000a903f07e00025c1b036001001a58361c80d65c836000a9041082000a3c41082, 0x6e22841a0001caa64e02a924a7e54e8d252c5895913d2a4464353ca7fc0d01a00001a1a8b133f0d4002948d71ae001540e652c2314ec565644f59a0f0200e395b3111042505a05b6e2d8cac9191d70195c800120ae42d800, 0x54e0d9548e524a5354c9f938039d4eaae526349552a852c230142afa0cae46b8e875e0d0e59c71eeef4a90340003580da8d5b4bc072a99380aa4929f953a3494b1845502315789b5e2588e62b227af755b3111482d01a3c7, 0x90c9d8eba589853889a8360000b552c745644f556aac54f1589196606911d3147745c8be3cc8f90c9d8eba589853889a834000a963a02d8ac48c9eab22ccae15f46348e0d236834000a954e23b9aa588e64638ac4f556aac, 0x7c67002c02653ad6869128550abe048e6068000698aa04c098000d30b01600009743c48c001d93161a80002d54b1d15913d55aab15396606d16c9306a8ef2112949a46a0d80022e45f23e552760d40013147745c8be3cc8f, 0x5a2ca31c8616e0fcf6cc84f09d41a24e90837e6f93550b38c1a000488922368df0000b6432a7558ab552c7416518c5b83f3db3213aa78068a711dcd58acaca23836934a6d312534891de6f9bf0d437d0a9f933248d54a1c, 0x7e7b66427890893a23a549505491da7d9a862c004d09689d52d4e92a400152a441bf1b6238365111b81b00005aa963a2ad558a9c5945606875c941359c89623c8b707f300f683400138a704e15084a0002a7558ab552c74, 0x57123d1f0df9a93711da5a9a0878002a58e8ac89ea764d121230a402cd1563125b57000152c7454eab156a1c16eac89e9ed98e7b93bcdc908969201669a119d1da1e0000fe601ed43800156aac54e4d4941d790d38c5ba85, 0x57090126966906b0a3127c4b7184b3000891155202c2000ae63ba4e88f26929abe0009892ac479089395c80005aa963a2ad558a9d0e0b743d2190f00005aa963a2a7558ab50e0b78f20d1432588ad124aa45b24d2e50f4aa, 0x9bf3793a9660000b552c7455aab153a1e3af2185b83f3db3213c2be8ac37c6f80005aa963a21e3af2185baa7558ab41f9ed9909e01a4492a916c934b92cca124d23e1bf35230cdf47691e5a4e94b437c002a58e8ac89ec84, 0x424848000971a610c21800272578af0009692cd30a370000d10f48646e62c001d746f3906f80024d16a2ca6306c001180b79900fcf6834000a963a2ad558a9c1683406c62c6fa1e05a002721d790c2dcb303f9907b50f000, 0x5732cd21a838f1189344548c296d5f0004eeab553cde498a2642c624e3185412819668dc7a2414c511d5c2a92fe6642b066532854c1b5735c60c001d935c6b8000d30cc198002772e4494a695e53285421a127a4ae000097, 0x4946fe6a46e3127a4f8a12036854bf925532f14a79bf0004e4a794f00025cf89f1000764c498900134267a615920025a4b9966a8d2d2818f13a630a7158e0011da699a8b18004558cf1891da5f968b14000368e8a707a23b, 0x3db31cc19ee30600153aac55aa963a02d06837e619ed98e9dd1d03631737cc1abe58ab1a5a2c737eb262a28130600152c7405a8e81b0df9bea9d562ad06930cf6cc74ee62cc1abe58b2f55913d968b1d5cac953d16940a4e, 0x27a5c892969532854fc9c008648d4ebdc1a429d543123dca78001731667b80028f13029c538002725a4b480001a1c43880054eab1569358e84a0ebce34769f6331e900091236cd75106fc002a7558ab552c7405a0d06fcc3, 0x1a61bd638004744f4b91255327e4e029d1a45c1541de1847b9bbabe0005cc610c20000a8b8170000ac92d0712d92e53229e5524e0bf9990bc6140c0d5178ae54f0002e6ae55c8001888e859b19572000b98bc17800142ab2, 0x54b1d11d4629572192724148511d4f4e946e98540c6157d2a8d59ab00093942aa58e84f5549382fe3e8ccac70e4a64c2a1515a528a7818594b31b13c51aa2b8d59f03e9030d580012e7d0fa0005486acd58003b26e965000, 0x27a5c892a993f27014e8d22c6aa0ef29e3dcdd5658002e63014f00049497e241f00012ad52c7425075e71a8597b2191d4d73e0992242373566ac004481e9155214d046e00152c7447518942caa966a0d354d09086acf8000, 0x3a074000973ee4fc0013927e0d8002ad558a9d52c7405a8e81a0363064d4941d790d38e5ea853db2acdf9e93567c11bcd04c92cd65c548c296c168005068e9592cb5524e0bf9990d66140c0d53bca78f731a59600141a3a, 0x12ad081ed37e0006b02d472ab5562a754a8ed5a467484a0a6a1cc2c460d5497f33212d4ca1557e528d59297d660c001391544a4948003b2638d58001a612c258001ac8e4b912506ca650aabf0864fc0ec35306000698aa, 0x55aab153aa50686fcf4a4457b1b92d2889d07a4002b24720f92d2bd9d2a255f2a92705fccc8755326150a94a0305146a8853bc7b98e1e9000a9042885000a3c42885000764a29450000343a8750013401f4df26a8d27183e, 0x12ce5c82d472ab5562a754a7a624ac23ee2ca5a25a4beaf52205346f2195f2569b614c0023290caf8005294a28ca252320002dca903f9907b51b80016490c5900005a8e556aac54ea941f2448df1ba742873ee00016a39, 0x2fe66425a9942a528d5ada694fad0a0553b6b351b8005310f96680012e8510a0001ac0b51623955aab15397224a0d94ca150864fd6d43578c6c0ed94d3ee8dc002987ea7dc000aa3b676c001d93606c00048657c95a6d9e9, 0x9547b5164a446f21027aa91ca06c1b28d27ef18a6c76906948278001aca251c9382fe664258755326150a8ad294060d5acc28a355a53eb15c67c27929300cf5a591e09e0016a11e23c0006b02d4588e556aac54e8dd54938, 0x53ab69780d22e0aa14b3cd3bc2306118436c3cd57b771103983daf18063bc5291e2a40004c91e23c0004536c23c002940981de3bc000538c92e62ba5a57a91274a8999a17443aa505a8e562cb355aab153ac2480a8cf4952, 0x42a2b4a5018356b316d2ba28a354570f8434214bf1de582c701709d57700cbd88346e13c0011146e8dc0008a71a8dc002a42f65ec005072f65ec0000d05c0b8002a42fc5f8000d68c8a251c97224a0d94ca153f27002193f, 0xbaa519e91d7883ac501524344348e800a50434868001328690d000114da10d000132548a9000114daca900001a1b4368001ac14e59cb905a8e552c578c91a562a5a57a91274a8909f124a92a92705fc7d1990961d54c985, 0x4f6b994711d487129ffa5f1d11c1cba442004108f39c10a474000d63324e0c28181aa5fd4c8ad5982b960ae651c77a5986d472a0c25a9e6345296d2ba1f09ed0a9ab1f519e5cc498f027515a6d15ef75ffcc737e4a4f6887, 0x3428050000ab949aaaa0c2325cc4a7fe21c3d8a88b685e129521b02403f39158a0000681a0340006b02d4732cc27a838c4a9633c550a6ab5562a72705fc7d1995326150a8ad294060d5acc5b4ae86a8ae1f0b214f2c1, 0x5523940d92506ca654693f3f2701780e753a06869112550a59e59de53c23077b75050abc732c507290c3dc787ba8ad368af03b31cdf9ed10e1754a33d0a0d203f1776e0b38e984f00141ce99d3000445672ce000229c52ce, 0x1b63148e80022231462800114e30628001aca64a52da5743e13d9de15cad229c67538730b128357f1a0948537d6f75c724113a3622501c4c82f18c81c000b52948c50a60006b4b905a8e556aac54ea965985309ea0e3391d, 0x47260c27aa92705fc7d04b332854d5985030a6456acc1aa070a52da5743e13da0027a4a429beb71c938a790023b156312625228312f24b58af3e67890192a78a911d000a621e2c5000a0d20cd5894730310bc652cc8bd882, 0x473154c184f8c49795497f5325296d1383326140c0ad59883148a624c8a9553aac55a3e825a153563540e1de15cae92714f4971fd62bcf99e90d250901921b54f00407c5498d0de13a3160097707c0006b2a554eab15682d, 0x8fe9ad3301c9180f80000d152070000d654aa9d562ad05a8e4c184f5524e0bf8fa0966650a9ab30a0614c8ad5983540e1de294b6a2aa644c4a450603e69415a3fac50b21404800469e5ec410c56345dc4ebfe0080006b02d, 0x55aab15391d00859541cd507c93920850152178d234d008000e604b2711da3fa2c0c4cf443ca84cd2193d2582513909a8a90009913147f0a0000c1a839aa0b4cca153565fd4c94a09613d1caad558a9e2434a4c89882b1bf, 0x5742b5660f815cb04172bb3bc8547d4864b12153b1ad0cb021918a323a0012224b8dc2a4001d907c0f80018e458d363b1a407c0006b2a92fea64a52da5744e0cc9850302b5660f81aa2b96082e5760b50a9ab09660c27a39, 0x5a8e556aa754aaa49c17f33212d4c98542a2b4a5018356b316d2ba1aa2b87c2c105caec024b40c4991a6c488aa6912747607c2a6682c94c290274a5a9511f13791d48a010000d6270664c28181aa2f1320622fea64a52da, 0x53210d6d2f0380494fca9d1a4a58c22a8118abc442f11cc77816a1527e0d8c184f472ab553aa5968565320bc891155e4a4e15282a682c98ec9852022c9d296a5447c4de9164325890a9d90895d6ff02040965000358c184f, 0x5820006b165008494fc8e755ca4d551725325fce029d1a4a595408c051418ef0435b40b50a93f06c60c27a3955aab153aa5506a78894558cef2dbaa62522698280ef31c4304807b2a4ff875a7a000a61f998e00035802172, 0x507780d47f2b22f130b747928216807b1511a168c2585472d040002c43dd5b2b781e638e3977776b44003dd7fead9680001ac5c94c8435b4bc0e01253f2a7469296308aa0462af110bc50a955414f25670000a097920c62, 0x4584326aa2b4cd320020002ca010b9299380494fca9d1a4a59540e755c0b50a93f06c60c27a3955aab153aa549c2a53d4d599eb047a2ce8fe82130c6e9d0a1d040001ad1687a299086b6978184380a74462af110bc47317f, 0x2ca0006b00424c1d95282d47316931cb80ba21d56aac54e5fc21aa9036b689283627e13d4a01d86a9382c353218000ec9a709e000c182d472ab5562a709e010b912506ca650a84327e5950444878c9913114d37f1da3fa7a, 0x46744d32492a2b15e8bd184794668e10c30669c00529a3660c00529a344300052aa58cf0168001aca9553aac55a0b51c80424c1da2d26397021c2e90c532394b914a33212d6d215528594d59297d6938a7bcf0080004ba0d, 0x62b47294a53a3e8cc84b5b4ae8c2a1505ab200c1ab27aaf1002cc5cc3e16fa7b0a6c9c6c9a78ed20d31a624668d25cc949c84f1e19bf7823b064aa17327380050739c6fc005295a84f09e0009412751622b90b22a3c4c8, 0x93b2809981c89943e88c460062b47294a39ca747d199096b695d18542a0b5640183564f55e20059869d730f88ed20d6fa7b4c698919a342ec14e5cc949c84f1e19bf7823b064aa17324f0000d693b2809981c89943e88c46, 0x2fe10d4eaa9036bc0c392506c4fc0d1f905a39c692b255caa14b1a701c2323b48375eaf131a624668d06c8171cd2e6720486724219b85d0240d6139bf0014ae948480900000681702e00295d2901c0380009930e61c000d6, 0x8992800e24f0324cc9e2993805fc219bf53aaa40daf030e4941b13f0347e4168e71a4ac9572a852c69c0708c8ed20d5e2634c48cd1a0171cd2e6720ea090ce4843370ba0481ac270900006b49d9404cc0e44ca1f444019c0, 0x30eaa14b08c57805c7303366a4259985d0250b01a9a70014a084909000ab86b8e80660cc000970660cc001d85600ccc3baf0660029580f30e002958520a4000698970664f0001330380b4840001ac01152d0fa2200d2749d, 0x39c0006b8a864e6fc002d418c318002d428e51c001d927245c8b8001aca940204889a8e63a23a89d1313145647d18523c6f4913a531cb993c4f55910888c0b49e0560a4aa47281b24aa65469f9380bc073a9d034b3d570d2, 0x3595280409127a26a398e84f55910847513a264464c698a5cc5647d185242479d31bcd391729a51d549382fe3e8cc8565326145694a030b695d2001aab31640ae1f06013d8c637eefce73bc1d8a85cf0c928e002839d1, 0x2108e8a39544c91e51748916f1308b94d256aa49c17f1f46654c98515a5280c2da574355661e1418b20570f87906013d958192319cf2a195069cd63f615c001521d93586b0002a01547a0d3800272560ac0002722a89592b, 0x27aac91d10828e5513247916e2b81693c0acaa47281b24aa65469f9380b69780e753a6400d2ae526348c3aaa550a58461a6050abda65061cc1840942c06b2a2532b8050000698610c20006b004090a9626a398e92789eab2, 0x51b1e6431f9380398eba3553a4a2720d2268aa14b3d411881557bd087a4b0730000545ac9a0001ac8da498ae1ab104730005402a8f58d500025c9a0ae00034c5501f03e0024f49d49c120000d6008a942444d93c8e63a44c, 0x6caa4bf8fa5325295d2c857809ccfb4d7dcadc840001aca64a53517e409c1380001a09c138002727648a1140004f55910828e000020481cc070730001ac07c9e02854a012234a089e9382b4488eeaa47281b45c494a6a99, 0x602b00eaa91ca06c92836532a34fc9c053a34954296118abcb5c3840ef361d932060000151322640006b1142590ede4a072d6001501e32280004b8ac158000698970600c0000d628f1d11c8f48af190f846e88c4208a129, 0x88c0a0240e606128227a4e27aaca2447705a8b88b94d2571e6432a93ae8d4bf8fa250a64a52ba590af01288c6a8fd15b804000a90ce88c0003594c94a7f0d64128250000341282500035a231478e88e47a4578c87c237108, 0x3987c8fa0003596e2af57855d6d2ba1f23e4000d61f4aa47281b24aa65469f9380b694e9c11a4a58730008be0122545742131e3a45d4632ee5ea364ff1563126205096d21c619669a4168004c698a4002800035952804, 0x3567a0001d833278c000e63a2b9cec00033a704e880001abd8e080022e6768319d0006755519d000440b5a9333a000882ae2d60006b1084f6b10b59102200014c2c32d60006b1085be45cab917000a616f1170003e973108, 0x4fe0013d22544a0004d8fa1cc745082f15b60b13d0001a62a84b9d901a0b0160001140b01600041a7790800041a3e84d89b000820e8aa81ec83554a9924a700fca9d1a48340000d5d88340011059e820000d65b47ac001e3, 0x440cea7a01803000528130030060003d655cec19955e00152aaa5540010828b554000bfaa5000a1c0580b000a4c0580b0009e8ce91001602c0052813002c05800036a4c0027f50ea1c000e6410b01438002ae7ad1281b, 0x93a9355e00001a19032000a56190320005a80a8ae15c00117c0244a8ae0b5144741588b11a2393d12a6418f40505c55c02d000ac15c2b800078ccd2b800002c062b000026d5d80c00002c0600b000aa80600c000abc0600c, 0x4daa0e404858c495561a809093752302d001156312554952116180056a8c5601289764cc0e2852d4d0e7186e2d40000686e0dc0029586e0dc0016096a2d40009c96a2d40014817f582001082905200015e5215800024f49f, 0x478ad132cd54869b642a800528d2718ae1aa6e1f3ad1000a90ec9b83700022bca94783d15a0284c499521cb35a20004b9813020015ec7048a5a80002d8be0122545707e998ae0645685aa3a22c4688e65d4831e89e66aa43, 0x516b10002c4516b3c622971c6a2c002a01547756b00012e7d56a800548764c62d300078cd72d200117c0244a05a8a23a0ac4588d11c9e8906b46509715700b40045f4511d00244a2d4b45372d10008b11c9ac34e6062bad1, 0x5093d21ad7966644f50c37beb600009718630c000aa5407a8f5000548644c880059ea95abad700055cec19959e0023b80c49f201620003c6030060002feb10ab9eb59e0309c05e348d70060004f43e16780041a358840e6, 0x51e1f03e0005402384700051e2384700051e2604f09e000ac16f2de00078cd22de000b6c2f2dc0004e16d800582538a7000054538a700055e784f08008be01225457458199694748baad686ad35aab596001c478ad162262, 0x520f097200015aa40bfa90000ac01602c000840e88e61f40b016000132b8d71800114d957180041a2f9710002e62f85f000220321708005a8320640001cc74600ae000045cb597a2f40004f08e7ba1f16f8005481f03e000, 0x7beb9c001d95486ccd98002e62f45e80007e190ae45f00912a2b8f48ef28d1c9e149e53a3a45d94320286ad35acb100e2dc5bcb7cbd3425c0c51708a05c4b8d722e55c8001728d8578b940016b22036572800058b9172000, 0xad22f80489515d5ad0d5a6b556b2c05be4cc0e31417ab9e6aa435061b640028522ba22eae047212cbb87e2f0314bdae9000a9567b4f2f0000b59172f05dc3b177000abd742e80009e9062e8000b6c3686d0006ccf50c3, 0x494ec1991560015808911200055889112000f188911200106889112001498ab1560013d20d1562ac002cf5dabb4000d67e0bb40002a2c2584002db0e0bb00000d0e01c00052aa58d117580005093cb8c8457094a41aea, 0x3a3011778005606e4dc8003c66e4dc800548764de1bc000abd1222400025d12224000ad22ba805d918e6ab433667a8619612f016d7686c25276187aee13ab817680041a9e84e89d00045d50aee000224ec1d80002adc01d8, 0x8e63144a0384ccf40048aec505eaed9bf375121bc3728cd77af28c6bcc788a64f8bd17acca20a6e40011020a414000995eabd40008a6cebd4002081cce717a00051e260530a6000440ce8e85e6000e88e681cbc8000e6, 0x2d4ba12aaeb9092ed20c62586979231b90f82d85a1619bf375121bc466bbe31af34f8bd193cca20a58400462568a01764d56866ccf50c32c25e02d86c3b0bb4a8961000b04a895100022576aed0002adc1aed000a3c5b0b6, 0x8be0122545705ab60b0a285a31d0564a14727a0b88f45d4ae23b02d00117c0244a8ae0fe63a662b8191722e98e82b11c9e85d51d8b09715705840045f8ae0fd3315c0c8b9174c743d08e45645c568012254a190126c9981c, 0x4bc9d267ad800112a2b8f48be0123b2c35d1200b8ab85860010a2e15dcb81122f3586001040e6732890001d8156f550a0003327600045f89515d5aa285800fe63a3c0c8ba4dc80055e850b080058257caf80027257caf800, 0x8e11d0f40ac1e80113102849eba5219715db1362b2b832e27641aef4688cd11cde44600157a234460013d2234460015219732e0010824f2705fc2cb185da00106a8a5d200132a6c8ceb900024f89115d21cb34c52a535c62, 0x526be57c8004f48297c8005ee6e4aaaf8000a74e02f4036bdc0016b02cbd00009702c05800293424b0c001b92bc88c002a93720022f80489515c16a2f4ee57cb08f43731d0561e85860a16c2e44d931e312744e688c16800, 0x41a30060000a5a38c620e55321e14ea83224301c08c0000894c82ff0007ad1281b44a0022f80489515d162235871d22eab55a6b556b2c0478ad173cd5487200142f85f2bf17f0005f4bedeb2fc0008940dafb0003957d000, 0xbed7d3cb60c000ce9101d6c14001b906cc10002b0604c080022534cc08002f7224448001b9602c040015c2bd31d808008be012254571e91dd1caff49f1d22eca1900b556b228478be17cca3568b817387e9aa30180000, 0x4725fc21aa91ca0d9e3036000bd00db08000bdc6a307000a4c9f93f000c017f45f00912a2bab5a1ab4d6aad6450b016f83f98ec049981c4781915a3145ce2f66aa4350644a40028522c0a2eae0472c11828a060c548778bd, 0x674880ea64400005b196320017a338632000e02f4036bd0001101f83f0005291f83f00016b22035d86000112c898580033a0d58500027e0101424f60e0da422014a520d8480052610d008004f4804218006100d81b000, 0x27ec122e00494320168b0207e1918c8a8312cd408b0a670cf8002dd3a309d9c0002d6b756e80001ab756e8002d6044088004fed6d9a8002d645c540a80012a43244a0384cd703056142811230b6183f1713195cac89d7b19, 0x1307fcff8005601ec3d80041a1ec3d8005f6cf99f0001ad0e99f0005f4c0180000420dcd8000056ab4d6aad6580b9d1e2b45fc00016c5f894bf9800bd8e84fd84c7667c93d83a0106c2f40002d5fd12a2fb0017b1d184ca9, 0x4ee0b40226205093d74a435b0c1e2b26c8c4bfa3a45c89ab9233b0427e0da639b33d430d8027367c1ee3801d3fed02011a1342001129a13420017030561428171b285ca3a59fb0c75ed00001100a6cfc005281303a474800, 0x112a2f82d17a9dcd0c5d8ec4fd68a4f60e8041b02d00117c169a18ba4fd824b889515c5ea2f1e81a0d8277009286402d16040fd9ab19022c28543385a2001129b0360001840680d0000698680d0002254578be2f5178f4, 0x6262f46592f27452d68b3e680ee4978002d6039a00006325ddc9b3e000440b58db632000d08d8658b44002a4342684005072ea684000fa1224e800173122244000aa2724bc9780022032c658005a832c65800a52b509d0bd, 0x7e4be2833e900991a0b442eed3d72b5730eb45ad0fc6b6001040e672ed680016b30e61c001172d65d9ab800222d3da7800114e19a780059ea95ae3440008345e3410009342aab85aecf8001380aa1540005d10e4cc0e342, 0x49e53a50c80038d0589b5c8e82b1b12393d052da68f48b44a63219f49409db180054a09c138001f409c1380054ab3da6b4d000af63825a6c400286ad35aab596fb5c0000101685d4581996947456b43569ad55ac8a1602df, 0xa5321a292296d80016daa56d6dac00264682189b5b6b00084191b6b00143627b68000d6c0202d0ba21db1a64900d95b3c741588e4f41715d4ae23b363000ad5142c007f31c998642b8d09b38005b6165b280000817443c77, 0x7456e8e91b1095c60003a23983e09e7fee280019d3de7bc005293de7bc001d870ce1800298888e18002b033c678000fa12624c0017312624c000044500fe638646d6b8a42a587012725d4bb50ae0c0049c6d88c5c0000, 0x42ee4c0011022e5acdfb920008e4024804c87a1a6977683285b403f98e191b5ae21272152c19e9388d25d0ae1aae18f7b8a1aed3d71b5720ee34cf000410399d038d0014a0839070005ac880c61b2e31b70d71b65dd940d7, 0x5a17443ca1900991a0b838e82b11c9e869b168bb99e732bcdd1bbd11c2783e1ed33c001a7b1330eef40011022e399040c622ae5dd18005a84548a8006d0e286bb4f5c6d5cc3b5a724cfdcab99000b85c9b950005acce910, 0x18230400173182304002dd3a3095e10001cc745ffbc1000abd01a030009e901a030000fd2b3809392e942bbe0000123ba4d8a120d1c84b468b081f49c8ac8c919ce40960015803e07c001679e354a0f81f0006c6da1ad804, 0x3a2b757eafd0007a11c80490895a4e3cb46920dea000570155e53cb000b3d52b4a7940002e84b6d001169ad5450d701fbbe9092ed01b80462f05191a19c8f08609c4712f0c00111712e240008a712e24005073887100020d, 0x2e623c478000080b42eb5b6c667825bc38e82b0f43d449a80deac76906bcd2923491e7c64e23297f264ae3a37a212c000ab3b0f45e88003d0da1c52fd00893501c837828d0d0c9c7848c8e34e4712305ea8003b0bf57e800, 0x6c6cfcd0b30780c65e18004fed25b18002d604dad800a5604c09800a574a422845000be97dbd233c0000202d0ba21e50c802660713234162623dae474060c104f07c2967b42383f602d08238001a611c238001f423c47800, 0x5a6b55ae3055c6e306bb407860017d2ab556001082ab5560002582d0ba21c23a4f60f1dde1b678e84fd848368ec8058480056ad9d6001c6ce00183a4f0ba21d162235871d0cf2b5a1ab4d142011d2b001f81c684115ad94b, 0x12ea80680d0000da1c52e371835da00d7000be97dbc9792000dcace59c001a0a640088a01fcc7602dfd714854b1271c04ba976a15ea0005f4dfdbf800420dfdbf80005a012403414c928584b6809617443a2c446b0e3a2fc, 0x718b8c4f07c784f70c39cd39472c1fcc76570a1f1977148e2dc5800112e2dc58005691a5333e3001149b408e3da3423d4878e84889aa340ec4a271a327b800072122244001500aa3b2a909112200025c720e4000a90ec8aa, 0x112c7d8f80033a0c418800a560c418800560670ce00044a670ce000458b0e2824d402530cf3c3000bdcdc94c29800184b68096aac0202d0ba21e50c804c8d063bbc37a91d1b12396084fe2ac5a59cf263b30540e8f46b8a8, 0x50e0102e88756ab4d6aa286b8b001fb0178731d8fbbe9092ed2699c7008c6284837828c874ce46b43047faf563e000323688ee934ce4508ecf051cb041d20c5673c96b4c7d828fc5c4ce98f800016ce99d0005e8ce99d000, 0xa4d0ea1d0009e90ea1d000bdc9a1340004fdb438a50e0112699c906f051a0e9938d69190ff9c8bd4608ff0004fc024844ad2711a4834025301b3be0004fd822390091dd6124d8ed20d672348ad27119a329c8e0000368, 0x69a4a63219f49409d0e8000080b42e84b612e2d8fc74458c109fb804c8ef9268ff91f1da418a84a48d1cac9c4653925f8c1268874ae064704f0d710ee67412c0011033a3b8770005f6be9ed3c3000be9c1382000841c1382, 0x76166bda000b015aae494293e242d84c8d89c5a6e5b000250c7e966a8d21b8b0003e89531f0000a89512a000d94a5bd12527fdf02ef3d8a7d84800154a80f61ec0011d0f43621580102eca19004cc0e2642971222d0f4, 0x63a001040e6736c24002b032a6540002d0968bc4385d4eed9d0ea4f89099226b621591d0f417132ef2db2ae92c257c02309266c7d6c48b98ef8d3c064323290499ff3f5008498001307e8fd0007b476c49b1d27428219893, 0x84f040960ce0014ae9482f05e0015504b4ee8bc1685d10ed9e3a0ac6c47a10ea4f5d2d94b8c4889abb5320935e62762b24332b19234b094bee6c6f0ef8c4cc06731960aed84980058233867000200c748239b00065cc8b9a, 0x45e0101685d10f286402646831222aa6c43b1d0561e869a5dd6f399428bcd82ba377a2384f07c3dad681fcc7206f8ca90b4732000022d35aab59ae0d7632e65de8ce746cfd0e800220674b59d15ba3e81780e5643ac6da17, 0x69400152a8b51600108321516000ec108210001068d62103993d09b0365fd45a152aeb687c2bb9420042a99a6944200004b4ee0b42e88756ab4d6aad6450b0263a1d4f0d049d4a40fc281ef21d00024db404b2c257d55277, 0x61e14c298004f48344fbda0007a00224d40720de8a347472724ca327aa00117c4858515526a6c07d2cd458003d0da17e804714f54844487971da41a52469271194e4182bb145987694e25e11c638c0016db4a6940013d032, 0x5f6f19458005f4718e300041a540e30004c8540a80000969dd1780405a1744395f2c224db439943b1d0561e838cbcd45bd5210f2dd1c837a28d1ed34a1d327029b136608c84e8ba2506097a907126000b98ba1740008830d, 0x27ec11459ff1d2805749c60d06c00212f5b122d80cc77c6d093c1fa03cbbcfb9db71cc307e3956744bc0027f3ee7dc00197323009778001f40780f00001a0780f0005d207097b5607e65d372ef53e4bc0027f6acd58002fa, 0xba21c23b6749eba583c74891134e330427ea2d800e925e2a03db958ac60971a433fc1fa324695b097c6f17b8c4cb80a815000c200a815000b74e8c295b00013d1fe3fc000168870ba12d3bb6745e24c23a4f89ad8983c74, 0x1ae4bc002b01ae35c002f722c35c0009302a8763a13f608da025868360aad3ba2f0080b42e8879432013234159d1222abc966a9b1829771ae2a1c62e311c2783e1ed7840fe639ca7c63145a04700024d5584b4ee8bc0202d, 0x27e0101b3c21ae531ab00130ee640013f5560112699c906d591a0109384bd19031932d9c003c17842a097800610040080000083fe2426425e8063b4834a48d24e2329c872919c648aca007f8004be96a6d9ca0004fc1b3c1, 0x8c11d1222388e71ca2f26108e000168040968bd3b8933601a00ab6843b1d18213f08e3fc5438c72ad9e24399402f6800c76906b8c18a344a4d5a4e0d74642e9bece42d0054002f73725a0b40005f4df5be800420df5be800, 0x12607c0052ca554359e0930000122536824d1611dab408ead42050ea4226a88524a254502a5160129123984b9d2a2530c5e4711412723f8d5185332473d331e3c4774ec11c0025a48a9be3c84b00145c048090000122c23b]
private def sub_c_0_2 : List Nat := [0x1b41c1c889f0002a9501e40e00009c2e605c1107b1de2fea645699930a0616623a8f3218eba35250094421b89c89603845e892c849109f04a0015208410800147884108000068440880017b044606110002b227a4ad5601f, 0x4190184f8001ac5fd4c94a5b4ae8569383326140c2cc1f09ed64200300010df89f73c3ac6d8c942f019de0e854e955938ff92a27c001071fee807f8003713906b8ff0014a4c50d70004e0cc9850305fd4c8ad1d8991de45e, 0x8d1350359b46bc3a8000974083240023a00827c9e0562451782847745d1e6431d74b04a27213513e0006b17f5325296d2ba15a4e0cc985030b307c27b5cc0b82228e474ac89e80404a8b85bc779092311a89f1d448a2f264, 0x1ac4e01717f5325296d2ba15a664c28185983e15dae60883d8ef01f4740104fa4e29e326501228b11791da420a03aa3cc7f80c8b85b85e1400fcf6cc80d22f9918c9000034348690005fd4c94a3328549c0620562682029c, 0x1d51622f1a41fe095170b78ee0fc282644188fe59107a1a00c498c34ca519ebca85420940023ba24a728751020e000bfa9915a664c2ab227a0112714f9411fd1d82b1341023029c8d0910904724c23fc002a43b268c75000, 0x2411c9308c9000358128560088e80f93c2451782813805c5fd4c94a5b4ae85699930a061660f85768544fc7734911e3b22a13e0006b13805c5fd4c94a5b4ae85699930a061660f8576b98221802e48540fa3a5644f4020c9, 0x16e1781f8bc20f350128003b26d45e00001a1082f0bf0bc0009c2e605c1107b01f5644f45e0621921004d0876202703d2d00880015207a0f40014787a0f4001478981382700023b2fea645699930aac89e8048c0a7234244, 0x12e8644f8008f3218eba582513909a8560002a8ec9395621100019942a09556844940094001d9336110000d62700b8bfa99294b695d0ad3326140c2cc1f0aed0a81f4740101293c0ac48a504588bc8ec2889f4841123cc7f, 0x8ee0fcd32643db01a640eb1402f8b021a7a43b45f000a50260768ed00025d010f6000a64e029d51a07d1d004940a9d569268b11791d8500ac8b85bc770a80fe53a423da41e924c89a8100b209f8d09a23b20a2aaf605f800, 0x47e1440901200035a868031caa64e02a924a7e54e8d252c7040da8d5e00696d22e16f1de449a64c898932b5d9500481ac2c024000ec996240001520ff1fe002839752ed2787f8001ac7054c9c053ab691d1228bc159170b7, 0x53a34954296474ab686c4e0fb43e8880329a938021508f28b85bc779092251aa55a272568ad170249412cc652cc99664012000395549253f2a64e029d1a4aa12714d52c8e956d0d89c1f4a84795644f44981b1ec0122c120, 0x8e048090000243e4090001acb980213d5648e80f8255523940d925088a65469f9380b69780171cea75570d2110aa14b1845e22fd2714d1ec2f9568ff09024c198128bc3903843d8221846d333024001549253f23954c9c0, 0x47ca040d05e3db1da5598616e06800012474064ab9f9294a64bfaa9380a74692a85143512781f008a9d569268b11791d9501eaa72344d447c068f6cab45c2de3b9864c51d81280007e2de638e20340028684828e05c000e6, 0x120011c00a51aa640d98515a5c89c065030d09660bd3f0f14050000240111d01902e49812c58476069138f50340006b0fa5b4a340d93805cae80529915a6140c2cc1f0aed0a8048b08ee2f2ad54e07d4e468193350359b4, 0xa1b118050001ac0100901a0728e23a50d56a102872a755a49a9089aa211622f81c2674902e8874761515a512a288f28b46a8c80251fa454893a54fa618f09d66380a5b4528aba993f2700bfa9d552348aea9668463c22b49, 0x55aab1538090ec0e51c47456b43a90d100248ed5a512a288f01f80701145a32135a3091122cdca3347c8651e307474090000251d15ad210091962c24410caf623a5a4911c4090008e8ad6908048bf1747a88647719409000, 0x9d14392425da211423b2384551ac0d135a2e09651a919489b6432be50139009000a27454128002513651901a000ab5562a70ec0115a45356b43a90d10a254501f8070114589ad184894663990c09660e6e51da3f4780c000, 0x5c75e61a2e16f1de6424e4eb3a12ea718ec01400009014a9d562ad00914d1dc65488014f680626b1600923a8b6872720b70ad30c0ca354b093e4bcb810c0b8000090ec01153aac55a04a250184771962c46c488af52d470, 0xcaf913a455253649a8060000240524457a01687510024ab5562a70ec011170b707e7b6890259908ee8bc589b338d2d27597136131a848ef35d2580600002405012474ab5562a700914cc123b8cb1612200600b1bc9a9ed, 0x4e4974591549928a8128339460d4bf9995325c8a514f79eb68b282e000359548e50364954ca8d0b0b69a984f06a002424774ae8d6618330004a09aa1c16e02a4329244e0b8000090149115e80556b484092ad558a9c3b1d7, 0x949351340050000140480aa1d440092ad558a9d220062504d68ba1c16e0ba3c8f594a094030001ac024052a7558ab40900500c0b9222b5a421d95e92826a87025ce84902de72517a1d4411d00444e17443a5891f17a2b449, 0x48402633c880240b80026e4cb1940900000a0112246547690a33809000ad686ac054eab1569330387b41fcc72b8191a100600001004876014a9d562ad0248e802d0ea2001a32a3b5694481f8b794b31d1385d10e1587bc56, 0xa1b28226a4e0660000280605c0cdb124f06b135220060011cd4f8350000e402a7705d1d115c784c91de2aa420660015ad0d5808ed632b44780b8000050ba21c0336205d13553aac55a8ecf6ab48d20fe63a6600c00002a4e, 0x4f47cc4400022e1602c000a526202c000066a9d56aac3da0fd1dab45a4b19330483de12c97ae50a200077212096854d704b0003990439f096000731d1810120002b408899a6a2828ab1892f8470014a514a668c811000005, 0x1e8ad258a6236630e5828202ac109f82d60c054001b92c80b4002824722b0f406c2f00540002d02b12e2c00500c0cd53aac55a8ecf683f08f2195f4c72509dd6305126ac0561ce40904d14025850c1622b3c378222003000, 0x7643680000417e8f5552f33e2c9c64ae520c40d82b4f1a42d069000112da4690003b032464800531108648003421f1a78bf0000a8a98be0003e896088000b6c3106200025c28851000261100510000123f2391341025ca3c, 0x1b4368002106e8368002fa26e348002f72b22f8002394c9156241f06828b0020ac3d0189a682707cd08bbade25276c440be17e3486d0f669e2781380017e369d7b4f1ce23e0f8f60005ac710e70014a4e18e2000b94e5b92, 0x2584b0002987f24b00001c26648095b22258480002e5208ebd9530c25800193ae31f823dd712b00064577b4e2184800019d2184300052b0744300000d0b8170000fa56e3e4001b92dc3e0002fb1ec3d8000d68763d8002fa, 0x4dc144f61bc07f31cae06404ec109f8be59c3486d0f6792d0a3b0f803a76d828f90b88f6581201506243d92c8c65dc9bbb9278518f509418a0540016b3905180027f2784f0002987fa4f0002b026e4dc0022536c4dc0027f, 0x1a46cc628270005acea0d20000c02417a0b80016e9d185a0c00036817ee29e0b4f1d20c413946724b8e1330504e001579fd04e000030048fc268204744728b25c876266070b50158af19234a646827c122a61891154184e9, 0x5cac89c60d269ef05861771ece607b00044a6507b0002204046900000c268204744732e4020159029922ac48682da23f22c5542b0f406269a0f8bbade47a2fe534b004ebccf8b5a746b95911030b8d3df195c4cc2d1da309, 0xa0104d07608049a2c4b94769923044801209c000061341023a4b90088b11cc7e02b205b42646831222a8276084fc5f2ce79329a3b30547b2c07b0a8718b8c4f07c7b8f0a639467c69996c0b41863bca9015000da1c52e3, 0x59ed44808005b61d43a8005b6128250005603d87b0003c66347b00041a3086100000aad686ac0476ad11e4649a87c14146204e000028044851563125f4971cc0a80000c26a5c84002b12e2c45f00a09d3244d8aa90803000, 0x28c529a007b40eec1ff1772400017dafa79a528002fa28c518002106ee518002f72e04f8001b95ee4f89e0005264dc9b8004f47d89b8001843d82507567a40481b3f33e275ff32860a480002a520640c0021063840c002a5, 0x3d29d42380089010090524a2415023c8698e9593b48408e000905102400009050e24000286d0f2400000a80504e4822682700009db147407217443805008a9d56a3b488ad00c4698e6588e625a3e13a46112026e4f09f2bf, 0x58811c0000490293e3d22800c0fc5bcc756ab0223c544d28f65a23c9aa9a242a804f92f5188294e537522a4a996054000068f401002c588be0562426495411e5c8060000140ac4800809c19a3b03011db12448e69692fce9, 0x97a2c4a7ae56aec9d7a8fe162002940fe1fc00286b89388381d7af51d253c00528a0e3807000051e2c45880000920527815050054000048f48a00303f16f31d17a399031dd27c8002a11d11ac35f0be57e14d0011e8332d2, 0x4786466a86d6524007794f7be540a980054077ca800001653ca7800136e9ca78001f4ad8a680005851ca3800520ee8a380028eaf07f0000091e917a399020195913d56ab4d6aa286b8b001f9330382dd8794d02b2111aa36, 0x78cda1680008354f166000b796e3482c80000e13300c3f95913d3421f0a3b0f618534a9ae75691a2331552aeafd948cd2b2000880cd19a0016d86b2ae0008b9922aa000032b20384cc9e8fe0f8c3ca69a128ec325a29c, 0x5a411e5c4478a85a0b730c1b2e54a383f5ca734079a7116370868112e05484815200035a111700014a2838dc1b80008b91011622c0030c1f851c078d9000440b580f01e0029580f1b2cb00780064eca48016e000ac0b4168, 0x3c62f05e00000caca40a4f9012840e1592c91525c1331fd1e89ecb45388f26a9660da548b918134e5a0b730c28eb94e388b022c28628c91203140003f98e2dcb900096920527ca1479354369665fa07099c7a00cac89e866, 0x1dc0fc6280090293e5081c2672023d0065644f4ac9648a8315348bc0d85c8c0a65568a715f8cd2a44c594b0c72a51c102e55dc22d0a30a0400007d2081cc0801000052ee51973a2040080001391544c498800272568a9000, 0x58548a9000137064a90001f408c1180001a08c1180000920527ca10384ce400061623fa3d22f4728e95913d5fa784100a8312e54a3ae56ae22c08b0a5b8ec223c545dc725cec2618b014989fa5680800019d3f64c400181, 0x480014989f13e000dcaf72c658c000065640709993d0f8c3ca69a15ce6465a23c9aa590b73df2ea590002932ea5d40027a4305d40027f2dc5b8002987de5b8000232a05498615a652400b2000016568ad0005e8cc4ad000, 0x972460002a4362600000065644f44f0e972422dcabb1614b8cbdc000fe5fc002b00fe1fc0020d0fe1fc002f85f2f1de21fa2ec0000e13300c3f95913d0f8c3ca6964568a72344662ab2d0b189f57ef7c121640002a869824, 0x30101c570a67124640016b30660c0052938a60c0017522488d61a682332154027c9c6464000065644f5d7bb41ce0fcd61ed11c5418794d7be60203a0578eff88c119000ac08c118000bdc8c11800045c8c118000b508c119, 0x2ec464002f85f2bf0bb0009032840e1339000195913d9688f26a9122ed150ba97f232b94e3b927624640017500c4f6404819424cc891769700723d2b275e464b94a93026b0f68b74da238a848561ea013e14d9c72f9ef983, 0x7660448c8009032840e13300c3fa3d2b227a5908cab45391a23346096858c4fa6957e5c81201430269cd63b1618e49910d2208f884717f61eea8a68d2000a80f017f0005ac0a0140012023d0062329941f9726029a561c54, 0x230995349722300022a4b800caca5a23c9aa598891753006108c18580a044d603f8565e88c0004fed30c28005f6be9ec184000c14501803000010836a3000008039b322af4c010573441400117330600002b227abe17cb3b, 0x94207099c8000c2c47f47a45e8e51d2b227a08143aff1a4bccf895a5cac888cc5423111d5a29c8d1180814b42c641134abf2e4090c01ed11c5fd87baa29a0800015532ee68c00008a8c8972a870380195910020ad8c8323d, 0x57e4606688b000820733a2230000f08049032840e13300c2c47f2394751e95913d1a42a0c49475cad5ce388b73a04462c2680a7e8458000380187f2b22b2ff9a40e93f4045c940084c5ec69000156761e402400001240a4f, 0x2c9014c8955568080001ac2f40fcb20000380187f2b22c8ff87491972500213159232000bd959568564001172d65f0ac8005267f08c80047201240a4f0400a22a4801620191d2b227a785740245c2bb845ab45391a0ab968, 0x30d329ea2e4465349190007608c919000a621c9190012d11e2439aa4080048093695445800009204030b11fc8e51d47a56493e50c802660701002888f15045a87604bfcc2811614465799f12b4b95911027670ad70b98, 0x2f62dcbe0665a46019f4474c515921cb44d261a6a1640011e8032b232230cf51190b65358b8bf022618000665a4b5cc00009533052917c00123a4622f2f6001b2ae900cac89e93361e534811198d11989b23e4d294a41964, 0x586679b88e95c2b8cc50008d11989b23e4d294a4198800001240c7a45f1de42236116c1c032354732d0812432f72cc5ba622f911d11ac3402678be0000092063d22f0411de42236116ba4032351628e8c10fe472785b2964, 0x964994b9047446b0cbb08b00001240c7a00c4f51d23945e2c47f0208ef210c1236116ba4b23075fe5f0c40c3366994f518a07e5c98085b3e29a4cf16e1d253571b715c20800047a00c4f461ae7366994f514d07e5c98085b, 0x31a001483bf31a001069ee3140004497c2f800055b762f8000559d8798590000041160a250c818f4019161729531d932cb44789066ac624da929234859d0a01374df9ba8d0588009031e8034488aa3d127cb49009b1414d4, 0x1682d8a897c2ae1b0b7ccf2a20016096f2de0009c96f2de001529512a20010831a2a2000032b227a01240ca10384cc49820117201740288a911c1201547abba3125e48c5463696414e5f0c50d215051cc69cb14e0001618d, 0x5310dcb780011e2783e1ed2e49dcc01510000195913d0092065081c26624c1008b0512017e8b18a911c0a8a747abce3125e48d1b4a898a29b18cab9682f02a0a3ae539a71ca796f2a029c000d68385bc004625644f449b0f, 0x7948a0a98d2000019590049032849981c27b1e8498a72a2c3ca698a04022e402e85220a01216f5c2bb84817c5c6349728a828e348000065644f449804942b4d6b35c7945bd879a1120628a3ae3618414be0003b05bcb7800, 0x5061b4bc0a70000195913d0384cc499538c497a37c632ae5a0bc0a828eb94e594f2f85fca78000585f0be000137078be000504a065a4d547854c0000656401240ca12660709ec7a12629ca8b0f29a628100d24587a0b92e7, 0x63e5d0000d68305440002c29e53c0029029e53c0016b22e5d0a780042093d768e5532dcce00d453a3480000404022e40c7a00cac89eca19000a09981c12629ca8b0f314534692f313853e594544788b0f4172794994c8cd5, 0x8f4018619b34ca7a82d9724ee9a4c045417e988bbb198acb8d21900230648000065652049eae91a4534c524f5fa22e3d11996840921abc96735631a62522ba0b125e8a911c1216f8c4f2d7089015053d719d63923a4a8baf, 0x29e8b0f41727969963b4b44c490e2b0a70000195948127aba46914d31493d7e88b2e8bcc4e0fe30464a5a24396735631a622c497a2a4478c4f2c5414f3ac7246f151328540a7800016650ca000136eb0ca000902d9574a4f, 0x2c60b43a4cf0e8001840740e8000698740e800044b1b2a20017d14f29e0010837529e0001000490201853ab429ea711e2b558029c000065652d26a0bc5041b2339785a653c0000404022e40c7a00cac89e8a749eba46918a, 0x12622c1448050e2c40ac5488e54e3125e48d1b43a18a29b18cb197560cbccad106200410a79513d4250f609623c054002a012c2580028f12c2580000b2a25440009b75a544000d675653c004625644f449b0f1682d8a7951, 0x2a0000314d314ac89e81c26624d812918a854e3125e8c658cbab065e6270ad46f5ca410a89142fe258a90a81620013f89612c0014c3ed12c0009e88f13c1f0f6a8b07e5c9809f14ee6783a00000cac89e8049032840e133, 0x7e5c9808b74ee8b161a6994a67a2a05b1d298971c56632c1521b4f0e871c480005ba7461807400029c020201172063d0065644f650c800504cc0e29160424c0a87460062858a2c27e0d8b90e934e6b0ad12c618241caae3, 0xb62dd3bac34d3210cf0b12dc949008e90f22a24b2e33ae35dca90629e1e40019d29e53c005293e453c000e63a30308300022e35c6b8005f42c458800420dec5880000920583ae949f1e8032b227a070810931866cd329ea, 0x3282a1c919632e1e40027f32c658002987e26580002c3286500009b83a650000d674c6480000b2e85d0002f46685d000243399354a900000c629602b5304af0a6c8160eba527c7a27a98a2b24396830cd9a653d40fcb9301, 0x9031e80313d02a93d74b07600628480794584fc1b1724029963b4b44c490e2b015000b015aabc00d2058393d49eba58014d314a1c45ab20f25509b45488f18d00a5e48ea2e374625e6a0a5a1522e84006f10f324078a817f, 0x3ae8d64b8790004cc0e02b0400000302014e0543cac056aa7233cb49a8a080a8000f2ad00248100c4f48123c9a854c4f82d8cec196a879000ad00208b9020189eca10508f25a4b213ea0816c6760cb543c80014e0101008b, 0x21e0006b3fa21e000eba58251390570d5370f9c810000ccb48060a70007840247a45e8e40323a02a17443ab227a0815e4a144e93d74b655291de4217b0f20ad320b78ac55121a52982600c32a34e51b66e85129259048000, 0x104291ef992000a94c3186000841921860003e84688d0000344688d00038c9e88d092c40468004c80115913d5bc29cb938330269cd629420443c0649c90c1a642a539c65d0573862f6001501e22e80016d8690d20016790f, 0x91de4225646d270ca0001207840247a45e8e40323a5540542e88727b286402b34c8d063b97b8a911c1223d60a648639155c62384f1ed0ac0fc5b99200045c8a915000b04638c70001744388d27a0acc384e28e61854094, 0x2a174438048f4ac89ea4d4072822399818e454259813588a0f6a9411c66602ade346690000065644f4bb87e69e66cc3b923460001619b336001483bc336001828a05c66640003f2e42dd6904b09012c000ab3b0f14cc000, 0xbc1780050d00600c000048f48bc0a806120648ca24d348698332d23622de412329392691b1b558e6b8480003c6b28da80090caf91a92892d264dc2c735c6c4002cf54ad80d700091f22c5b9a6000648481e14720191d2aa, 0xba21e3d35c706b8c332d25ca319a236e2ee5240011018c318000060ba21d5a0f79a800d1d47a27a08113ca18c11a127b6526c8f9409572d11de42079056178c425271720d390519ba590a485e000ac02f05e000b3cf1aa5, 0x36ab1cd7024000ad07bcd45644f48a941096cf5141578d03340000402a8e63d22f3c22402f0060ba21d5a0f79a88e95913d943200bd82460a5263415757e5046682b66461d861470480016a1412820000a804900d05324a1, 0x4acac89eae91a46293245629b1e8aa1194a4e2e60a728c3375409f08c42400024f890011161e8796baa3b05e000aa80a85d10e0123d00627a8e91ca2f3c22402f1940489350199818e334d30665a46c45bc824652724d236, 0xbc9dcb92657169d13746e0bc000032b20092849eae91a462927c484c8d963d4849189585b85e2a8241291f19c7304332d2300cf866c9629e418dc0841fee242f0005485f47f8002d645c7f8cd00001a50a4f9182de24484, 0x5540195913d77ad3c6389030e71dc93bb1200016094312000106884108000b98841080009e8b36202100002402a010032b227a0815e4a144e93d74c481a4990c545648617a33cd45021780000494293e2426400caf113c7a, 0x1202ccbdade4ee5853634d2e4b4cc49a7536409374864d73412d2619d22400045488e8f45980000cac80a85d10e01240341108acc122648ab1202f47a4587a0b934d30269cd61772042fe4e23412138c4709e26a240000bf, 0x3dab34cd1190000900a85d10e0123d00656416c7f83e1fe0015934110915459ade14ed34b92d34caa6e6aa6e1eeb247f80000caca2b4b310830cd9a653d528c2d85b000178120150ba21c0247a00caca402646831222a884, 0x2920014c4402920015513d5aa8a0cc0c722a12ca18000bc24126ca0406091550150ba21c0247a00cac89ec555843fd3b95f2c29b0b94767a2466599ac45031c8a88e5bca50ccc0528200158119232000ec1192320010a9a7, 0x29012de707c33212c002c12905200005d10eac84213a1401f8b21a72fa59000181358f94be800314b48334a05544f41f8b790caf92b0df2502b86a9b835cb1ca488e2c831c8a84b2c8000449642c800055b722c8000ec149, 0x2ae5a13717f1945e2680a859666cbe1ce096000551dc194001678c518a0006b3fc18a0000313d56417443a9449b11d324a04071e8332d22c91592046249296e37c612ae5a19e97815066cbbb1939ccb99698d2003286290d, 0x5044824d0bc0123d0060968b23b48f9062dd1a2529392fd1904b000054a0a640bc24126ca04060902e8870091e8032b227b11ca1a940965ca47c8330269cd626516e9488ccb397e9011946293897d24a5b36b186368c5, 0x1401f9f28c700095a4e48650a3145bce307e354dc18134e6b1f38c5000abc628c500025d0f8c50002402f2aa02a174438048f40195913d49a80e501414c812d3b95f2c25c9e89193588a06391511ca50ccc050fc68c4204b, 0x45099626a9496631c42310194f2c8c9e80960009b23e8c291d2dc6e8c49b941ce99a09688c80000cac89ec8f160329ed34a1d2de171915632e48cd8ca0011e803172358465e888e18c454cc9a380a328001731602c00013a, 0x9421780ac7a00c934d32770ccb48480c51948ca4e49a36ab1cd709000125a4c9b558e6b8650000091e80305e097285269a64ee091610ff1200002f02402a174438048f40195913d12012e2426418b2113b95f2c25c8d39ac, 0x13500247a00c9dcb92285c918233a6e502b265983c000178120150091e8032b20972844844800242062ab80aa626424974ee585190d72e5270651a7078099f38260006741e03c0014ac1e03c000b3d52b591940000204b, 0x1091581f0004069340247a00c8b13494396719d2005500080d2682600c0542e8875683de6a05e0480123d2b28aab09414b36820f8421438d00f80002600c0542e8875683de6a05e0480123d2b2900990bdc551668f41f04b, 0x4cad07b83c07d122420c50480001300602a17443ab41ef3502f0240091e825a4d07c6996022c4d2ad623c674812cd320a707c0001300602a17443ab41ef3502f0240091e95913d07c9902a97230269cd622852919c63a40, 0x27256c1f00002a1744380627aac802480682c4250820474acc122ff4731e911ac36febf0bb0b030b2195f1774b04a05fc9b90a8c4571b804ca520389e1d26641e0005600981300041a2041300002a174438048f40181205e, 0x161782f0005e8ccc2f0004720191d02402a174438048f4ac89eca1900081a0b10078f50b918134e6b13290290c2c1bf83e0963026825a4c33a42a8009aab247b84b0005c95913d4dc0f94da0961612c1f0001a618c25800, 0xb61792030c5e6205602b552828046b106feb7c5819990caf874a3597e170408000480542e8870080195913d062ebc63063102a50501991202d0408005f424048000420e04480000091e91435c946664408005ee51031800, 0x10e0123d0065644f51caff0aa93d2699c940d8c080812e4698c09a73588a018be252823863b4f2eec65942e3618bcc633af0aa000122ab00cac82a99c5fe8e526b6302111d27ca04740542e8870091e89ea23586bf0bb305, 0x1940014c3fb194001a0b7f8aa204b918134e6b08113d564a50420b307cb397ca530967d05a4e34fc5d06283e000bec628c500035a228c5000bec5a0b400035a218b4000bdcb00a00008b111ac31665d840800048aac0a85d, 0x10e0123d0065641562a83e49e9356105b682204421727011d91426553612d3703e0001562a82402a174438048f40189eca1900081a08da102f50b918134e6b1329029392185837f1412141f2349c6354dc0ca07c0013f8ca, 0x9348d82d8ff786368002932463fc0048657c8d4944969322b82dbc31b4000dc9690b60023d0065644f41885b07e69cd61ed18e1204731069e2c18cb785c63182400016e1702d80056a8a16003f0622dc2e0550000900a85d, 0x27a8e91caff2a8d8c080da2e469a47c8330269cd62280622dd291f75292fc470c7464d3e4e1081fe48ca08005ba746171230005ace790800001959024472bfdb1ca002a174438048f44f511ac30aaa50240da16f2091949c, 0x8df184b197560cbcc2f31960a425da9511ce450a41140000b0a414800026e0d9480001f863b52044510000aa1a6088110005868b0ce24d49eaad592d36c60402a8550000100aa6490093d26ca00486715585d10f1e8032b2, 0x93216c7fbc328800127a4d940671558100901200013d564174438555289351644758688cce264056d8cc49441084522b03f48018e3125b8c25d5832f30bcc6582bb576c74c8a00027aac94a24d88e21046c5648118924a5b, 0x4a47dd4a4b397e31d202321082363149c49296d1a46f8c25fcb197560cbcc2f1512120f80003e2820100aa64900935278240ba21e3d0065644f511ac30aaa508a0482882de412329392694285b1fef0c2400090caf92b496, 0x9119d204b34c82041e0000480f0ce24d49e0123d22c556019592ff1b4d8c080480000900a8048f5201320810791541e0000480542e8870091e8032b227a0f93248049e934ce4a0282120b947691f20cc09a73588a1328b7, 0x30269cd622852831c4246850258cbac6767a8e57f94130805127a4d338699b1848028000032b227a21c2eb3d029286400485f20acc28c622a5ddc93bb0280029584d0900001f00602a17443ab41ef350120048f49a41e055, 0x80acb57c8dc966135611d202800044b8709a0025044e49a0f80005d10e0189eab26211e93b97234e604341b0943200101029392193c0b090ac2d29ce31aa6e06503c0000900a85d10e0123d0065644f41f2b41ef3501e172, 0x1722e4002987d42e400055172e257a8e00aa001478b9172001b72e3632154000245560542e8870091e8032b227a05117a773601a0b918134e8a17229418e2118803c49e934ce03e34d1da47b563ee2c00803111cd3cbbb19, 0x100a8148f49de3ba649012112b02458688d1605d10e0195913d474bfcca2362a808174b074a4af24602b16267a71a2703c80474a940aa3345c9db11a31c9d07e2f4099c88da6321f80002c1b43680009b8463680027f, 0x291e93bc774c920242256048b0d11a2c556174438065644f4102e960eaf2460d2056679138b73145340f2011d2a50aa1994a538e4b0b10aa3345c9891ae418788a65ea154001b815c418bd3b5162740588005ba746188b1, 0x894530a6000764dd8a60011de42256040c1e4602b16e07a6087e4a48063b07e000bec3f07e00035a1f87e0012001e2648ee0f0000140480540247a4ee88d61c779089912b4800ab27142c9a402530cf0550001f802015, 0x3eed584704d00261c008008ec018b92ab69ec64e933a09a370268008ec018b92ab19a1f05fb193a4ce8268dc19a002242284025308ca8b27e36800006040e2c650004e89ba370b10011de422560fd271428a69c63286a87e, 0x2a6b1828241f8ca1980a85cac89d7815000820733a1048000c09ac028054000e63a30280a0000091e8032b227a0544385d0480502a97230269cd622852831c423100781f9178685c912226a648ac2c4650da91e9e0580cd, 0xd00013d20d146154002a509a1340020d572134000019720123d0069025380aa6207811e54ca616e0540022c4d31502380000920400c7e9632d11e03c00001000c7e9020725cc7a00cac89e80294e22c23adc5bc2dcf0972, 0x45915023ad20c49915934109a010eba582044a24dc853b6230570d50fc9a0b7a0733eb25f49ec11600237c6d4e21f8000040022682044e17f1fa3d00627a3b82a80f28ed3c540e711eb7c341db0d0000160680d00004dc20, 0x45911d26c4e0ccb49a217717e2ce2a9e108f2c5b5ca716ebf63f07627a5380e23c6762203408b07a69c461cd01e5c06e00f0000189e94769e39c4789e824230004bd118419aa8ae07b26c1e8005b60f41e8004f40f41e800, 0x1b203c000060032e40aa6494e2dc312b26821357e89a0800123f0768f48b0332d214e11e2a447166d1258a4d8aa5de271e117e03c8e89e1d20c49899969ee4a131c901e00002001972055a08060c49915904d1341023d0a7, 0x592b796134d90a1a929ce315c355f380f0008f2682454c33a40a8005fa0044d0400091fa5cc7a00cac89e8154c8d04314a709a2dc0797230269cd610290c93ca701c1fccec4410f2eeb785f88c8ec325729cd60a5c19835b, 0x500001e0049020044d0408fd2e63d0062e49954e4d42a627c168024c52a6530b70040025c8025f0be4c20020000044d0400091fa5cc7a00cac807a2f4ee584b91a7358b9058cb1078990311028aa0564349c16e9e135ca6]
private def sub_c_0_3 : List Nat := [0x102bf258c5560a0557fa728da7b0de19629a76db888f13c1f1f112b2f4b9426828000a4cdc84d09a000f6cc72bc849da04d000c201e83d0000342b83d00003c00cb90091ea4083c49e0093b8280040000222358611cbb028, 0x2663f99d8f90505c8c09a73582d17c92c2ee2fc2699911e278f68280000100089a0800187f0bf8fd1e972b2269e7b44784d0000080783d00cac89e8019722f80247e266cec7c89a0803f927a6494e2dda0c7a45888d61828, 0x9b40f4c284b33e134cb0220002a8f384d000018eb8019720092c4e42506e1a080f0091f83b2b21f20f44b17733e2fc26b550a40f40027f6a01340000d0b40f40000197203c010be6829904d0400091f83b47a00cac89e83d, 0x8f401a538b70512181117230269cd610204400003001972009324a716e0a2431d74b1390940d515c03c5f3411341003b0048f4ac916223586205bf9768aa11e23c54474bfd1aa4d07c315e1c853b60882d87e4d009a31a71, 0x4c40f00a80100011e54ca616e054004488ee8bc07800002268200048fd2e63d00627a03c012640448bd3b9b08aa5c93618134e2c65890202b21a4e0b74f09ae532c959cb08fa4854a738c6a9b87ce0080000197200932004, 0x49e05c0a81954eab6558340040000300189607c0b81554eab4b91ed02a00000c4b00b1600301705c8ee33815000006258058b090a2aa4e0a000a2f00200001800c4b03e0ce3caad068a9c0100000c0123d00197200807a64, 0x3200000c4b00b160030020332ac5b83f0a92a01150d89a0080000547641e57cd4a48a08204670440000300189607c0c8338f2a9d568b73da0fc0c8000031622580602e0551da821eaa726a01900001800c4b03f16121002, 0x5794855a80400a02624022476ab153aad3da2de63ac6538098000058b1195222608dc088002bca42ad4028040122a6304654760240000200c0062581f00b161272428aa055320338bd2e553aad47621c2e8345683de47ac6, 0x3e0162c2420131553245e9732a8102300672195f2a755a37c941350320000100600312c0f8058b00662426497221c2e815066a9d56a3b3daad0b90f758c0540000200312c028198909925cc5800c0800a8269189b00a800, 0x2d48f12cab48ca6ccf50c37cc0080046c8d26ccf50c37cc0080000600312c0281f0040540cc484c917a5ccaa46008019c8657ca9d568df2504d400800004006258058b00180ba3b44f19d4e2829a80800001500401800c4b, 0x45f1d169ad55ac8a2518701c83a9ef026000915254cb040000d618134e0640f8001d41c0723e5032000008ea1c81c16b01502e00169ad57bc0540000400c0180000124c0cc0b80600c0015e50d014008030000e039075002, 0x8931e13683e8ca12e63ca90249755ece848a12c0022b4d09ca3084b0000041f4748b88b00fcc707c00000ad34500fc1e83e0000f25283d0003907502e078001702f33de8900a3190505e8170003a2b76178280000062aa39, 0x8ae8f15a24104c12d319ea1866ce5c0701c83a9f304b0000062524f09715d1e4d54820f936c85500140132638bb1d91cc624c0919250299ba8d0258000029dd1645d4c61342800014e88d6197609a00000c4a8ae8f26aab4, 0x4588e4380e41d407c1fa6656815c149ea1866cdf30290000066aa435072864dc62500980148290000052823497415c0000189515d20a4f9428f01004b8a31cc2845547117638a5d09600000a634c1176312380a000000c4a, 0x9aa8e11e46e580ad41f0008cb12a2bca18a28f0284d5506140000298ca12e254578911dd3a03e4871ae6aa384791d1602b507c00000c6589515e50c514788e26ac5d50697665c7148a0f80000109712a2b83e01e98e2ecb8, 0x47118c40ce84ba91e3b05a000144f61bc7d0204000018bb1c52e86a0000041f04b8ee9b13bc4805312a2bca18a28f11c2b48ba9966385a8e71c52e86800091539ccb0b40000082989515e3283e4c69822ecb84b214121c6b, 0x89515e244774ee1a12185a5802215ac5c0e03907501f11731c148007c699a6a9b33d430df308b00112d5e52156a0fe3ac8e30269cd60198a7170092bd8e09684400000312a2ba434d89dd1e2b43d4994619b398e16a3986a, 0x2724b434000372a302f8004c60f810837168168000971a60dc1b8001a617c1f00000315e2503e05298e2ecb80e03907501f07e12d5a23c4ccb025083c98ead5218588d00507b2c3052000f50c3366f98258000020f81484b, 0x976081284dd9be9c846000002a0d21a3c2e48b13b83f16e03e2a82047512426c544d12154027c97b375282729be230000010b48a02d0005644f40f98134e6b25c2638b48bc2d2940be1a04410f0b4000ec939234220000aa, 0xe8738548003a239a058b10000052c8ea1c83bc520a923c050848b12302a4001173522c40019d41c2a4000019a0965394e814e0000088f13c1f0910a3000004b922c4ee8f26aa4350623131c545969a224c854aaa013e484, 0x4b33a46101509b335318a99651a140c67168bfc3098502a001840610c2000008a748aaf52cce91843a8720704589dc07a4f89213459c550402a45a2ff12c134000b42de2d0002af2482d0000014b23a8720a916256441237, 0x521681f97216e9dd164a502aaf2508a349e03c26a6393311c9b1d711918d262479bf3a12c815000ac89ea3a314348460008ef2112b84d0000042d03f16f294750e40e05c9162b227a4cc0e09311828d8798a29a29d22abd, 0x5812855aae91191ad218b407e29c5b8150000057488c152b015a97294a96453c6f49829c0000103e9ba5c46f4ba932740b40002a41f8b416e2a4000012e52953925957b3a1228b40000040fa6e970af52ea459d02a400001, 0xa40a8a702a00053ac056a2a41f8b416e29c000012e5295348701c83a825a9c9a82d00000103e996298a900029c1f8a916e29c000012e5295348701c83a825ab49a88f05480000207d32ab495e8f053800052056328a9, 0x68a168002d405459c1e8000020fe5283d1c83a8540580287bc77338048c64148000020a40ac7916e0fc0f85a0152e053c654ca2a68912002a0000081f014ac89ea5d4dd3a15e96c0e28249051204b45c944d63ae9524e0a7, 0x1c890e482b405229d7993f448aa85490b0282d04c0ed2002885380013228851000114d985100051e26051098000834732084793366aa4553ce708f085168001580a9152000f19ad152000e88e68b83907540114e0029552c, 0xc20518339518e3bdca0ca0461840027f6ba328002a435031c0029317e2fc0027a4222fc001171682d0002d4a5244c5a0000031280ac874a04a00bc7446938c371330380f42d0a38ae8e47a2639528f26aa838c45a92c8ea, 0x9e9078c700141ce10a700078c30861000764d286100000625457479355218618cb144282591e8af51c2450d4140000011d43903801589515d1e4d548724141ab405205e3a2391e898e54a6896029c5a0a83d02fc8913f, 0x8cb1452ea3845b1c63b8200a000000a638aea0c14ad318ec14668370da1846ca241b43c4120c70014a07d8f1000ac0d50da000a9567b5e1b200149a9519a00000ad55a698e2ba83052b80bb8880c2ce08918414e31c140c7, 0x411cc35050000004380e41d4f981e00089515c0a8240533551e26691c090002434db24014800002054148505812395ac5c1c83a81e0a80b0050f78ed6700918c8240000062545702a8f26aa43507240284b88b898c7a0c7, 0x480011c2e949e2d07b07b60ec003500004912a2ba3c5687a8619b30792e22e2fe0a01a9218c70a000122a4c99831c000018e697440ce80d400000c4a8ae0911e2b43d430cd983c97098c7a45c5fc056484514708b63ba41, 0x2b21c2808b4a89f65c4b20e03907504ba24a70900c70004a2719d711600000a794a144a299200a00000082402b21c1f8b794a940944bd3ae0b80000102b15e250240a0b0250c8e56a90e3a45c0e03907504b8d01a84582e, 0x1673423124a0fc0007aaff3c25bc7a8007bc258f08f5000006684d94b23680000102b21d2802425075e71a540384cd5913d12628d8798a4793552182992114654a344d11506c80000231c050030e03907504b18e00000824, 0x14600000a631101843f8c01100000082427a0715913312605643a501464a1879d731453671a541b236922abd4b31967487e4992a6482750fc00000c8750a950750e40e005d1a0f50fd2409b24c8c61f8000014ec1fa42259, 0x700e00052b0700e0003de5e67bdc78146323ec140fb000a907d8fb00141cbc8fb00023c4f07c7c223c000015644f4340216763e4000014c69d8518a91b2030518005b61946c8000029d931af817e28d7e0a30006e57b95d, 0xec070998244783d26aa3a486a0cb302992114624ca5110050668371421b4c30140008353d0a11420011d44914605260cbe3ae050000014743e49eab212623d8794d1f62a02c2ff28e050f083e5ca3b41c39566c0500019d, 0x90e1fa5c2541162b86a9b802803232a5d052af67424501800000c874a822cdc0d515c98d18c5a4748e62da9b05334122ce94b89326d4903ae9d660a76146334548d9018030000513d86f1f48290000040ac870fd2e12a263, 0x5644f587b7130e0c5708946da0445430c65028c002dd3a30b04a00051e2ec440001f47683f00000205c750e40e08c15913d4daa726ac633985880a31129a3d62ac624bc0dc000011d439038094104291f301400000412015, 0x11000045388110000440e93f43e458b192b21d03a0003a239a030880000040ac874a0090941d792a3a8720708f22dc1fab227a5343f31216c220518c622a2ec7c8dc1dac660a07e0008207339e1f200248cc8144b885d800, 0x16f3213c04d5c48c01f8701c83a92812811675d2a4958fe93628c4902e8d22a0b306e3693ac638de9a12cca69d25b03887e1eb19c3a07c342644cb888162370ba8ef0762ed9790406e0016d83b0760013d03b07600088888, 0x14648ca39085f22504a0004a88da5f9d730738c918ae14600241c764a81f80027a0e81d00013912e03548aa65523940d95653289905a110f0f594e9600e8000dc0d515c48118d1204b1968b8290760000081590e0323c824, 0x76e33c060001f433c678000544b8678002202d85b0005a833c5b0003a239a048a3000004064790480545bcc846121d3c04d07e0dc054b84a822c1dab227b16c3a07e49b1465f1d74c7168570765c41f0d09151103705db22, 0x2a535635c568c65891a3118a8535338f51e91892f0740000052a4638de4d92ca348ca0dc00001048ac89e81590e0323c8b707f3211827806e02a5c2541162b86a9b807716c3a4be3ae2505189e1d22edc68dc1da3805b416, 0x6848b36d19e0013f89416c0014c3f71280006b29a0e80012e24c9ba0dc00001048054170c70192385bc79942ba4462c056b21c380e41d49409408b3ae952548374983694e074028050000014a8ba44624f09aac89ea43, 0xa88a02395291d02481e000b3c0d81b000359fc01b0012e06924f61ed940f0740be8054a37116c0443f8cf03639cf782802200229a4f03c1649c2a90361d092a8d0867e8f58943206460001b000ac0678cf000bdc678cf, 0x27abe57fb075f00454a01b29a0843f8fb0220017d01b0360010837a036000088760220025c45394a3492781160ec7db2adc0361840f1915701a1709491d27e986be61f80a1d7011000a80f2828000b040f01e0000340f01e, 0x22d941f061036078109955c2284589181de030002a50420840021063c084002cf54ad500d8000020564382e18e031602b5028092470b78f32857488c30516a5c2541162b86a9b88b693c268799828a94d8298ca8d95e2b2, 0x485195220864baaf67444a8f29bc1a03f8d67b6890254813228bc494ea22e6c2530120000081590e090170c7018b0250c8e56a2de3ca4f5d2134460140ed2e2299828b69522d08b0f22b86a9b89828a94d8298ca0de31a43, 0x3d0d340a00000298c030ea1c80324381f2e49dc088665a40f9a200c0000053b83f4c6b0d8085f5f8044000014a89404580c000004060040124995e50d0660087f0090000040600500802a5c2a7558ab531c5a89115490009, 0x581434900ea1c81c28952609607a3623c03c0015a52703c000ae06468406c0000101298c034740291480a8026c496650835028000008068a400a50c7d49e054000014c63a87223902817d8213f7920500000147298c5603e, 0x2663a872070a1a23c2eb136834902a2638ee93e3c01198e570322e26280440000900207c060140802682ea631d4390088665a4d1008800002024060140802692ca5d57b3a12d0240000040601408026a9205400c05e292b5, 0x220000080900c3a8720700180515ad0d08005d6009aa491489981c10e1742a08f626d040d81e98e09239c6506a91624c789d29d915a7102318643a7d4a136a5ea510180000480103e0180601402f1495aac00381004d087, 0x9be9bd264e903c0000080903e05c060061d43903813d5645c9162770232707f08f028990aa18a1192849981c61e044000011d4390380171fc23d5913d01801a3ba4f1672862a9330383d58794d028000049d71bf390aa258, 0x4b23d0174690960cc002641a291530ce905c0000083f0c8570750e40e04cc0e16a5d696447cdf6289bd714e98f0930140000020240f8170231d1164c70191d91c83f49a03c0f259048d880f0001341003b2594c11b812000, 0x1d43903804b4d3350198000020252d2bd4b23a87207009600c0301fa2521c9025025094671a7d9a8a722900253f2841400000207c0b8118e88b26380603d2841401e000024142640660a0000010131d0750e40e0008b5239, 0x20240325a57a96674a610500d0b94c78a49d54fc78050000008090ba21c750e40e012d5a00607e0d2290f716e0ce4883400000404a5a57a96674a611d43903804b5680194fca18f08f13a83390e940944bd4a20d000001, 0xba0a00183406f14a324734789656036256a00c000011d43903804b5680187b8339a921d3ea501160dc0003f98e1101a0000020241405d10e3a87207009600d5a00603f44a439204a1180942594a31ce718f74fb35001800, 0x661281a03719400c0030806e0dc0000d0c00dc002250680d0001d936e0d00023857ef2c9e033000004750e40e012c0329c05135243a7d4a022c1400000207cb90ea1c81c0258335380a0000010123a872070096ad003087, 0x49b120198ac3d0f2c19800002024018171d43903804b0511d11cc67504ad2349cc0180d01b8ca066000008091d43903804b56803003003134102302590511480ac738d200a3a2644be730b14a18f893d21c564701aa31282, 0x25138d28833000004750e40e012c018170511a55a00c00c0cd1e03e7c72440f84798e0cc0003f8951484d07608007e3a49190f3211ca7809b29d31a6494c8ae24c564da902324624be0f80000302e0a23a23901801a50c7c, 0x2d4bad2c88f05cc517147849a03d2b4840660dc561e87960cc0000103e0fe638640183a80d828360cd41980058256014000002030030ea1c81c02580302e0a019c8703e11c1fcc77c600c000010120cc018170511d128234, 0x8ec3a92684301e0dddf1b066a0cc0000101207c1f8170231d1164c70c80323b0061d407819ca149a03d2b4840860dcd833503c00126a391587a1e58430000040481f07e05e3a22c98e190ae00c8ec8e4018ea1c81c09981c, 0x9742cd1601e000005282369760780000101207c1f81700c0463a22c98e5703201e9380ce4da5850c3063c2785c41257604b0220015284b0960010832509600060a86268e08248000020240f01f07e05c08c7445931c3200c, 0xba234258005644f49981c61e0cc0000101205e3a2b227a044060061d43903824d167286482789223f847933038c3cc514d2a83d53245503c0000081703e0440f2772e415e3a01100000408a5003e0325d84d03c95d42c55, 0x1201808c874a005c06474116a140f493096990aa23a3140ce48a3016f3200f000002ac89e8061d43903808f1a40ce508330000040480602321d280178e822d42c930183a8720708908b91d0f5922550a688f6820ce3e887, 0x261644e8bd61e10c000e91b0220098130005ac7101375ec505e813000aa8510541f816593b570a80018a36f6b6164002c1198150002a009612c0028f12412c002af08610c0027a42610c0024d0865309fa0106c0cc00001, 0x2206747906000002c2f85f000bd19c85f000ac02a054000894d7854000024008170191d80f03302201a4827892200e43a5046822e5096a4b20ba248ea1c81c0944e30dc4cc1e81c0b423d28ca60ae2b0219e819212c2a2e5, 0x624bd4599c0a80000644703c0780000101201808c874a04a00b80c1d43903847603c15d1a4e34a21b81eca6067286482789224cc0e05a11ec546084327e1509604b0262882f8ee1963703006676e10c001102d638433000, 0x89a93c33800610130260001a613026000002024030110869da484c80183a8720131443b8658fc0b2c50d08450cec9e488585fe93e02c484020dc340670009fda9868000c2033867000034338670002d094bde0ae0000e187, 0xe8001580670ce0010687d0ce0000081e27e01808c874a04a11a4e30dc05c21a769200cc338741832f04c04b0f20640c8005481e43c80051e2003c800112c803a000002018088434ed2400b8ea1c81c02b867126ac826368, 0x76055bd3100000ec2c50fe0004487d0fa00055b790fa000448670ce00055b7c0ce00174b8a0a80000080901805c030110869da4801e06721d2812846938d28c7c92422d1c8ea0e0c109f85403219c470740320013f98e, 0xcf1205d0540fa064002c11d8150000090020780c9e801805c030110869da4803390e940942349c69463e03d92422d1ccc80063a8720700a819c5d07d0511216124f40735648bfe0fe200aabe32a02181e0280006750b086, 0x2668e4561e802ce8de52f3406f040b00054a0580b0002d69e9041d11cc6748829902c2b50aa9d3560c9cbbff1d00580030c150e8c140000020240301190e9409401e46938c1e8170869da480334720300c8283e8201ed203, 0x1d439021a769912400f2394680cc45ce39249443747c0324cc14115922f8c3201627e0c9ff3c20b035cc3b55032000008091d4030380742a000c720313f40c8343e606e19d614d50640008b9b20ce0013fb580640008a8c6, 0x9a3a8723fe0202a0080000120040301190e06426a5025005c060ea1c89352799c88f2465023946822e71a510dc0fa3e0647c60c9ff010150078000015563a8723fe7841606b8106aa0400000101201808c874a04a00b80c, 0x1af014218380200013fb5f086001d7b401cec3c4403206e001068af0640000480100c04643a5025138d2888b03d24250c916d00f9710a00201f0d0915784dbc738100000240081100d24643a501164a271a5107c19037019, 0x1ce10c002988481d0002dd3a30a8338005407982c0001f44c8218001f40dc1b8002e62541b8000020240301190e940944e307a1b9288171171d00f490942390750700ae03008133038f102d0be11f12515ca606e685ff058, 0x2e22e3a490556064268030183a8720702665a82d2593fe23c173158923041ba2b0bf1da5d4a60c01982182c2ff05cbf0587d22205305509631416000a0e7542c000058160160001370842c000396735dc41708616033874, 0x11ec3d3218a2a8050000090020180881e9212840cc874a04a045ce34a21b81e8106440c4164916d00f9710a013c1245105f1dc0b83006676e040001102d6374170000020240301e94204018b2202321d281289c60f437251, 0x180409fc7488e4f526ca192005248ae246028224a646822f9bf8100000040481900c046438171d43903805703d286480104691d00a4915c48c0504494c8d045f37f0200000080902f1d1590190183a8720701fc4cc0e014, 0x4eaaf674a590860000080902f1d11c81000c0464381909a030724498ac935018165840b82a03700076055bcf05c00004a640c4d34160000020242688b16e8d2644470d2b891824d6d71240f0000020240301190e06426817, 0x1c89350181605c10c000090020300880690e9400c810922078750171591d11c9e80580dc942349c69441f3e307ada0268031c81c22a843920935018165841fc404d52a053c4303c7826441e00000203115c7647b2c02226f, 0x4a20f250c7c49a078000010123a8080171580300880690e9400cc9103d1d11c9e80584a11a4e34a20f8ae06407a1b81b83c0a810e482e2456c58248ba0780004484909200055b7e092000008178e80400301190e0642680c, 0x1d4390384744728d0f44e30589443703d06e1691588f9752981e3430700f86494f09604c2c8a23423f19380c00076055bd907c0005e8cb61e274190131440f0000010120400301190e06426a5025005c0649103d1d11a4e3, 0x16ea166ccc89ae9693c26094e040000090024a00180c8ca9655ea459b275d288021341000800000201808c874a00642681e49f2840613d1160511a00c0000040481e00c0464381909a93e5081c920040a70171589409400c, 0x20240180c8ca9655e80602007c1f8118a40089981c48a1027409a4e421c2ecc70360080000101207c0180c8ca9655e93d5645c9394e84b45b03889a412100088000120040180c8ca9655e80690e940940108a5244459d7, 0x1400c0000601800801c5202323a488b700400000802580ad4034a157800c064654b23a87207011e0400888c90f1ae37a50486930940da3ae00c00009002009602b500d2840180c8ca9663a46c6c4055218248d68e008000, 0x26a1586fc498d604c040000060240128807e5c85ba7290d24402aa7558ab6312c20ac9012b4a49089a809800012008b94654f33906fa588e5291388110014481281000001804887018000030090ba028000020ec01800002, 0x61401d81300000c0100900c0212203f2e404c5bb6c57d244942779469912b4a43949a2672809c82b86a9b80520440000c01402401006006ac89ea94240af52d01a9d145c0803f2e40205bc8657c0453949154eab156a3b, 0x4eb1da672710220000600a00400c008085644f54a2440229ba48c8716f3213c04d49a1f80988b50a0347f85b028034002781402fde18140002a40680d0000344b8d35304e4eca850841dc2086f0caa656c927374d8006800, 0x4d23de6a0070000040100725022ceba544fadb25603f4ca01c00003004a9d562ad4767b49a80700e0000300301a0455f491250a9d562ad26a0440000c01400800c655644f54a0b707f32009a784609b44584d8e49513ea4d, 0x55a8ed610b2a249926a1729489a00680001802801003010ac89ea9424005289012028000030090051941f97216e9dd34c8657d28c6fcdc9c89923925a50129138cce02800006c6502201c08800018028018070a09e4b92b4, 0x140315913d528991a0b1011a2103d09c8d6b9d5a4ad1eea0a6a01400002408c9c3ae37e724564b00440000301202153aac55a9110f18b8e51592c2619be0440000c01400c048025644f54a12001b1940881490e01553aac, 0x1a0200881400f15a3c465460af8940ae1aa6e01480700000c010010100340881495d15803c65488054091729489dd15ca309a98d26c4701a002488b74613200a80000400c0a45695c04403a3b9222dd184c800e00004802, 0x5069ca35cd545699a614a490c9600280001200c0400d00f1462480548899232c488aa90803800014030048060040040380d010ac89ea94108d063c23090caf86f92815c354dc0130525ca32a764d09e651cac4c601c00006, 0x4b4034000094c8016360f44711d15aac0479354b30070100000480c014d05322831806183680700001c028050000240100100c00e2900554eab1568184771963624457ad892d1200353a28b9354baa21240108c51da2383f, 0x5813511e0130007a8619b37d004c00011378048000060120040500c6829915eb624b4ad6744645809747a23c2660711c3138a804403cd5504048168900220000480a504d053206c30c0480017316a044000060131cd30ce9, 0x4d0048000110a27b0098110000180480300200813abd6c49695a9209d11916025d478ad006d174f204243ca29469dc088000120195ea5a2513652880d00002402a64010034088120a204cf600800000809ab48a72b55aa82, 0x7b605c00073028050002b0028050002a559e78d6d814028000359b4502d840a00001b45c098000020180480300409c08a630247a8619b3102af5b100d4b44828ba799d004243ca24e40440000300514e574ac24144a514a4, 0x2e2cf44e99167ebbc0d0190006748801a0340029583a1e0ca40d00054a0640c800420c600c80000200c030094c098c08ab5240b011e4d5486a0e3c4629969b51c25a8a91c5344c702004c288141f0448ba8170300017dafa, 0x271c428a5d5111500a0f82245d40b814000004030090040280600300a02008c6c4c6980090188b2d88112380a318941a419aa8f0e61629421a80cb0726e4f145a943f4d02013b12b20600000a01800c352e9470129b2819, 0x9e91081e0000040c0194c605e3523c1e932d16a418ee05c0009f02e05c000128a830c0b819000a081681702e0011c1372785280c0000060080080800a046360181e88e23a2b5240b011e4d5486a0e3c22d9471dc08020, 0x592b80b8005600b01600041a20c160005e62701282500026412825000229b2025000ac012024000894c7824000be811022000841c20220011866523826e4f11e46228d3501a07b18607c100001cc7460181f000a4c0f01e, 0x448e0250f6202050000018d51511e2639963d120a2d8ee088002820d82f010020000a9567b61040000048060051cd2d4e9184a255e80800a0d63c46504f2849f0171e60781028213e0b6314cb0448e01223c8e80940f9b3, 0x95c0b00027a41a2941600055e094128004f47e01280054a09012000420c98120004701287b46279440d410204822766a01f366080002af0400800009743608000006012020028148ca0d6398279431e12d4e951205c3a820, 0x3c6088110003b26f8110003b24e49082000000c0300902802002a5a57a6f0cb8852fd1941a8179d209e50c780eaa240e0208e80894106c17918a6582404a8f01601f1501e8168170004441682d000229c282d0000086182c, 0x49e2e1bd011000018048050100e6288358ac90e3246c4b40455e9bc02000003009006004010050100500bc738c86f0103629d004d5a9204baa2011010580092514a44780622a0194d1354040005260901200012e88812000, 0x4585c8040000180280100527aac94a23146822c0400000a010020000060240100a0180140413d56489d4a0050000240600a00a0201cc5149eba40826468204410b6501000106811022002968e31883954c87853b146290d4, 0x2200001802014030028040020253200f4069355913d682c414a2b558089d1c94392321c5b8b045c1fa6436b1b20400000c0140080480300a0109eab252889e2447701e8ba4880f000030050020080149eab252802243a28, 0x6d604c000050040280080901800d3200f5644f5a0b10528ad56035c5acb5569a2749a80c082c269b18c30a610229243e9010264540a0179d05fc080001f4398e8ad002e0016d872028001678130260006b3f2026001581a2, 0x1200c0600a004010008050211262b13d564a515aac044e03d6124d4068e4aa14390e9511888b0260000600a0120140113d564a51320100268a0b94a34ee0400000200602806004012ac89eb41620a5113c919202c13c069, 0x40312006395a610480a403200002802018028008060104f55929456ab016b2d55a715a249544c603c09a4d480a1cce36319b2b418ae7788ff831977308cf5d8175218c323085e4ba42a668190a4ca80980022e6800c800, 0x42001580210420017b91f042000014ad9a8a041000001200d308114b93a0cb17f0220000280a004030048030260417ca6401ed040413d564a515aac05acb556999c49ad8c5c831788ff80cc634c20452e4e832c5fc0c800, 0x22c881895a61cc31ca8110000080480a01800c02813020be55913d682c4132008528ad5602d65aab4d13bc422aff80b97702318c600202a00841116e2ea044002a43b22a950022044000c61dd7be0880000c2b220810b70, 0x140189eab2528ad56035c5aa0ac6311561ce49ca82000001406002012028030134c803c0401188e9340834127aac94a2b5580d716ab220625698730c72a064000050180080480a00c04c0834127aac94a2b5580d716a819, 0x6500400000200a020c14748b48e40780000a0240500201800c9eab2528ad513ad35aab59ae2c001004d3234102003d8801130a2ce23c542ef2b40c82030edb88a82102e240a8082148f7c040003725081080000a03001009, 0x62e8de136e6805dd8cb280220000280c01ed7004010680e4c0881c30e0c5e10100000300531361c318088000040140500c528d70083132663181430e7260400000200a030052946b8b4c0e187062f0986028788db982977, 0xc01407ad5020d0624c5601090e3225a53eaf4f605137804408800548765500aa12e044088003ea630eebe00220000280a01803d5aac06b8b4c0401067e045899337460400000501802807ab55800419fb5c5a60200e187, 0x718520bbb1902ecad9f9a132af09f61fe03e08c0cb2e040ec46f0210014aa963470400007d019032000151300320000581702e0004dba902e0000280901403d6a810274d055aac05ac0206302822a520bbb1965604c00009, 0x5aaad5602d301004c10b0c680041e0b9264404c0000900a00c0100a01803d6b2d5020d049d01760ac6624c565a6020d09957667f80fc360460659482076c3780800000a0240180c00402807ad5020d0624c56274b5969808]
private def sub_c_0_4 : List Nat := [0x20000030090080163225a01f1d11c83358497c0849c9348d00780046495a6d8100000155aad35aab00c383125ef08cab0c68007d8481a1dead00780000a02007ab5580b540881330e0c497bc222ac31a00100100000280f, 0x4634207991618ca409800008024030050020323a239066b0931c7645921d1a49a4a3258c3831022f089f8160200b80880000c02402005004028040010191d131c7645921d1a49a4a3259a00285284f00802e02200157965, 0x5aab00c383125ef088ab0c68001d1cc5026cae126a6319a048038005f6be9e80120000140500132ab556996600ea0d6126302404c77822046d2cbc01700e0011284f02e00286991342b4d6b01372004c002d35acb5686950, 0x40240500c56ab4d6ab5c58061c1892f7844558634001ead2570482aad05a5b6e2ee03c0000a00a00c0600956ab008a83130ed716b2d55a6b9c829919aa1200d34b0445dca836e7664e982ba501e0000600100a03c08ab5, 0x4c7288944be394354dc0ae089244c09a7358f9c09000008014048064cb21d1a27925138d2881100000c0300900a0040100401001c07c744720ce2d2634c91d91622b92321e644a44ae8d24d251250728280449aa01c00005, 0x4dc60528a564673725f1ca0a41102e03032265c73bc20324fda71e801e000ce82f0320000400501201801cd54568d00925157d38c6a9b815c0a45192399e65c70275026bc879813000820733a40260000100101201802257, 0x30269cd63e7032000030094a2afa71a6d1aa6e0574640529693ace90320000200900d2724da514aca00e5464026000008020080200480600601403ca106261c07c536c51d11cc5a4c69923c22b9440466a84802721e4e49b, 0x4624a1289839c648d2a2340343fe23c547881394081f0405e00d00058208010000272500100003c664c0f80012e8180d00001000800805012018023628e88e62d2634c91e115ca202695d1a0192507286a9b815d19136c91, 0x1d27fcfd45a01e074672ef4c6e5a3b0fd4588adce8a29481e40380044a03c078001d413e2d00f0000080480500801e5098706203c0cad525ef088a81a90f2724d8134500992c4a49469a8038000120180080c00ad016aad3, 0x9babc921a7099e0680e0180300017b9b92da070002b0034068001e337a0680000900d258e54644868f26a8130000080200800a0040180c01402403007038b0250ab55d2d9527c536c51d14393f608c1ce30364720cc35294, 0x40040300900b1d11cc5a4c898db145349e0ce3b22c45721e5204d46895c088134a206028a9f54737521a7099e07856014034074098003c6b3d5294503a0000080400a0180480845921d1a24f09b38c6a9b815c0a54faa3, 0x9be9d52d4e9040000028010040100400900d14e3a2398b498d320138f08ae51011942d8a6aa3c8c89680c4879369b919ccf9b89d528cc103e000040050020240322b46895ce525198338d3a8d53702ba6782903000004004, 0x4028060061580414a03817a0841100001221c2eb4204200002801004028062631580414a21417a04000005002008020080120180fc7447316931a640271e115ca26c521e4da6e46608128a5650072a3202000001804cc1, 0x45607c102340452f928cc19c69b46a9b815d19014a5a4eb3a4098000040200280900c0280622b4731681130404652c12045684088002b0048090002f72380900000200a004048060148e62d26360803ca5b3508a08c00005, 0x3002c002f466e060000020120180200100a8e62d2640671e128abe93938d3c0181aa6e05704d9ba0a5234cf0382b00a01a03a050000054724fd8201e0385280e0000040100400500c0263a2398b4991b10070272863c133, 0x22a0583400f01e0000100100a0200247447316931c760660411a233936040000060120040100400a028064538e88e62d26394404409c760660666aa648f1285b10070292f80902290e318141810204fd8200b7260400000b, 0x240000280402121d18a340220400000900c4a271a51022000028020180291422c07f31c3215c0200400052aa58d18080000040200200c0120180280a00201e3a2398b498c098104588ae48c879912400da3406726928c96, 0x296cfc5e814660c6582bb502600172b22768050000050120180500301eb596a8070422f4098cb296b45a00ce75ecd87481300045c09813000b508d8130000140600a01ead5602d55a601c0d864266e8c6302867e3f1c9b36, 0x5acce82f01d041ef177030000048080020280293a68203d6b2d300ecc1c781602e02c2644849a02c002db08c0580000500803d5aac06b8b4c99ba318c3c45d8140000240300a01803d5aac000e04a431330261141c35b, 0x2000640580063af74bf9507540640000a00a024030030180219f80f6b801d8993a02111d6b2d55a602d8cb05031040b7b2714e685e00190160017b93b032000ce96b2207456e8fa05e039590eb1b63200c42756e24589818, 0x67ec3078b9366c0440000a01201804005002030078104620452a4476b8b59698076264e80594b680059558960985dc0bbb9035120e680b000a620d01a0000140080301e4828923102295006ab5580b596aad367e02d91104, 0x1f40bc072b275f03e1292a01c0000600a00a0240300301ed7003b13274482892d65a60440b10d02ec7593b8e030541d40110014a0870170000140200a01001807b5c5acb4c038a266c0c80c05302c0000280c01403d6a807, 0x9469614326394872a2a0478e29a138a7299e0040000900c01407a312509440983f45001c0380000a00c0480601e8c49425102732006ab5580b596aad324001e8901401604572b222084000cb3f296038038002d6674e8add, 0x10008b70080000203f008000020050048a0020000060200200102a0100000201200401a270060000380c01402c012940040000093d01600000ab200e000020010040240300501e04003c874500fc0901398e9453bce4, 0x18008050048c400800006004040df0020000200390c00c000062500180000400c00d5f006]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2550 84 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 453408 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 453408 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 453408 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
