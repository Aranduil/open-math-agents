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
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, true), (43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0x3e14b0007904b0005d04b0003d04b, 0x6e24b0007924b0006e14b0005e14b, 0x7806300039063000630630004b063, 0x55671000496710005d471000554710, 0x59871000558710005d671000596710, 0x5da7100059a7100055a710005d8710, 0x55e710005dc7100059c7100055c710, 0x5e071000560710005de7100059e710, 0x5e67100056671000526710005a4710, 0x494810005aa710005e8710005a8710, 0x556810004d681000496810005d4810, 0x558810004d881000498810005d6810, 0x55a810004da8100049a810005d8810, 0x55c810004dc8100049c810005da810, 0x560810004a08100049e810005dc810, 0x56681000526810005a4810005e0810, 0x5aa810005e8810005a8810005e6810, 0x5d4910005549100049491000354910, 0x596910005569100049691000396910, 0x5989100055891000498910005d6910, 0x5da9100059a9100049a910005d8910, 0x5dc9100059c9100055c9100049c910, 0x526910005a491000560910005de910, 0x5e8910005a8910005e691000566910, 0x5daa100055aa100049aa10005aa910, 0x5a4a10005dea100055ea100049ea10, 0x4dcb100049cb10005e6a1000566a10, 0x560b10005dcb100059cb100055cb10, 0x566b10005a4b10005e0b10005a0b10, 0x55ec10004dec10005aab10005e6b10, 0x5a0c1000560c10004a0c10005dec10, 0x5e6c1000566c10005a4c10005e0c10, 0x5dcd100055cd100049cd10005aac10, 0x566d1000526d10005a4d10005e0d10, 0x55ee100049ee10005aad10005e6d10, 0x5e6e1000566e10005a4e10005dee10, 0x5e6f1000566f10005a4f10005aae10, 0x5ab010005e7010005a5010005aaf10, 0x494618005ab410005e931000569310, 0x518618004986180051661800496618, 0x51c6180049c6180049a6180039a618, 0x520618004a06180051e6180049e618, 0x5e66180056661800526618005a4618, 0x494818005aa618005e8618005a8618, 0x498818004d681800496818004d4818, 0x49c818004da8180049a818004d8818, 0x4a0818004de8180049e818004dc818, 0x5e68180056681800526818005a4818, 0x494918005aa818005e8818005a8818, 0x4d69180049691800594918004d4918, 0x4d8918004989180059691800516918, 0x4da9180049a9180059891800518918, 0x59c9180051c918004dc9180049c918, 0x5a4918005a0918004e09180049e918, 0x5a8918005e69180056691800526918, 0x4daa180049aa18005aa918005e8918, 0x5a4a180051ea180049ea180051aa18, 0x49cb18005e8a18005a8a1800526a18, 0x4a0b180059cb180051cb18004dcb18, 0x5a4b18005a0b1800520b18004e0b18, 0x4dec180049ec18005a8b1800526b18, 0x520c18004e0c18004a0c180059ec18, 0x5a8c1800526c18005a4c18005a0c18, 0x5a4d180059cd180051cd18004dcd18, 0x4dee18005e8d18005a8d1800526d18, 0x5a4f18005a8e1800526e18005a4e18, 0x5e93180056931800527018005a5018, 0x4565200055452000454520005ab418, 0x458520003d85200059652000556520, 0x55a5200045a5200059852000558520, 0x59c5200055c5200045c5200059a520, 0x5e2520004605200055e5200045e520, 0x5a85200056852000566520005a4520, 0x5547200045472000354720005aa520, 0x596720005567200045672000594720, 0x39a720005987200055872000458720, 0x59c7200045c7200059a7200045a720, 0x560720004607200059e7200045e720, 0x56872000566720005a4720005e2720, 0x3d4920005aa720005e8720005a8720, 0x59492000554920004d492000454920, 0x59692000556920004d692000456920, 0x558920004d892000458920003d8920, 0x55a920004da9200045a92000598920, 0x55c920004dc9200045c9200059a920, 0x55e920004de9200045e9200059c920, 0x5e2920005a0920004e092000460920, 0x568920005e692000566920005a4920, 0x55aa200045aa20005aa920005a8920, 0x55ea20004dea200045ea200059aa20, 0x45cb20005aaa2000566a200059ea20, 0x460b200059cb200055cb20004dcb20, 0x5a4b20005a0b2000560b20004e0b20, 0x4dec200045ec20005aab2000566b20, 0x4e0c2000460c200059ec200055ec20, 0x5aac20005a8c2000566c20005a0c20, 0x460d200059cd20004dcd200045cd20, 0x566e200045ee20005aad2000566d20, 0x5aaf2000566f20005aae20005a8e20, 0x5ab42000569320005ab02000567020, 0x45662800396628005d462800494628, 0x458628005d66280051662800496628, 0x49a6280045a628005d862800498628, 0x5dc6280049c6280045c628005da628, 0x4a0628004606280049e6280045e628, 0x5e662800566628005a4628005e2628, 0x5aa628005e8628005a862800568628, 0x49682800456828005d482800494828, 0x49882800458828005d6828004d6828, 0x49a8280045a828005d8828004d8828, 0x49c8280045c828005da828004da828, 0x49e8280045e828005dc828004dc828, 0x4a082800460828005de828004de828, 0x56682800526828005e2828005e0828, 0x5aa828005e882800568828005e6828, 0x55aa28004daa280049aa280045aa28, 0x5dea280049ea280045ea28005daa28, 0x5e6a2800566a28005a4a28005e2a28, 0x51cb28004dcb280049cb280045cb28, 0x4a0b2800460b280059cb280055cb28, 0x566b28005a4b28005e2b2800560b28, 0x45ec28005e8b28005a8b28005e6b28, 0x59ec280055ec28004dec280049ec28, 0x520c28004a0c2800460c28005dec28, 0x5a4c28005e2c28005e0c2800560c28, 0x5e8c28005a8c28005e6c2800566c28, 0x5e2d28005dcd280049cd280045cd28, 0x5a8d28005e6d2800566d28005a4d28, 0x5e2e280059ee280045ee28005e8d28, 0x5a8e28005e6e2800566e28005a4e28, 0x566f28005a4f28005e2f28005e8e28, 0x567028005a5028005e3028005e6f28, 0x5ab428005e932800569328005e7028, 0x5d4730005947300051473000454730, 0x5d6730005967300051673000456730, 0x5d8730005987300051873000458730, 0x45c730005da7300059a7300045a730, 0x59e7300045e730005dc7300051c730, 0x5a4730005e273000460730005de730, 0x568730005e67300056673000526730, 0x45aa30005aa730005e8730005a8730, 0x49ea30005daa300051aa300049aa30, 0x5e8a30005a4a30005e2a30005dea30, 0x59cb300051cb300049cb300045cb30, 0x520b30004a0b3000460b30005dcb30, 0x5e8b30005a8b30005a4b30005e2b30, 0x5dec300051ec300049ec300045ec30, 0x5a0c3000520c30004a0c3000460c30, 0x5e8c30005a8c30005a4c30005e2c30, 0x59cd300051cd300049cd300045cd30, 0x5e8d30005a8d30005a4d30005dcd30, 0x5a8e30005a4e30005e2e300051ee30, 0x569330005a5030005a4f30005e8e30, 0x51aa380045aa38005ab430005e9330, 0x55ea38005daa380059aa380055aa38, 0x5e8a3800568a38005e2a380059ea38, 0x460b380059cb380051cb380045cb38, 0x5e8b3800568b38005e2b3800520b38, 0x5dec380059ec380055ec380045ec38, 0x5e0c3800560c3800520c3800460c38, 0x45cd38005e8c3800568c38005e2c38, 0x568d38005e2d3800460d380051cd38, 0x568e38005e2e380045ee38005e8d38, 0x569038005e3038005e2f38005e8e38, 0x5ab438005e933800569338005e9038, 0x55aa40004daa400049aa400045aa40, 0x55ea40004dea400049ea40005daa40, 0x5e6a4000566a40005e2a40005dea40, 0x55cb40004dcb400049cb400045cb40, 0x560b40004a0b4000460b40005dcb40, 0x45ec40005e6b4000566b40005e2b40, 0x4a0c4000460c40004dec400049ec40, 0x566c40005e2c40005e0c4000560c40, 0x4dcd400049cd400045cd40005e6c40, 0x566d40004a0d4000460d400055cd40, 0x566e40005e2e400055ee40005e6d40, 0x567040005e6f4000566f40005e6e40, 0x5ab440005e934000569340005e7040, 0x51aa48004daa480049aa480045aa48, 0x45ea48005daa480059aa480055aa48, 0x59ea480055ea48004dea480049ea48, 0x5e6a4800566a48005e2a48005dea48, 0x49cb480045cb48005e8a4800568a48, 0x460b480059cb480051cb48004dcb48, 0x5e2b48005a0b4800560b48004e0b48, 0x45ec48005e8b4800568b48005e6b48, 0x5dec480059ec48004dec480049ec48, 0x5a0c4800560c48004e0c4800460c48, 0x568c48005e6c48005e2c48005e0c48, 0x5a0d4800460d48004dcd48005e8c48, 0x5e8d4800568d48005e6d48005e2d48, 0x5e8e4800568e48005e6e48005e2e48, 0x5e7048005e3048005e6f48005e2f48, 0x5ab448005e93480056934800569048, 0x566d5000526d50005a4d50005e2d50, 0x5e8d50005a8d5000568d50005e6d50, 0x526f50005a4f50005e2f50005aad50, 0x5a8f5000568f50005e6f5000566f50, 0x5e935000569350005aaf50005e8f50, 0x526e58005a4e58005e2e58005ab450, 0x5a8e5800568e58005e6e5800566e58, 0x5a5058005e3058005aae58005e8e58, 0x569058005e70580056705800527058, 0x569358005ab058005e9058005a9058, 0x5a4f60005e2f60005ab458005e9358, 0x568f60005e6f6000566f6000526f60, 0x5e3060005aaf60005e8f60005a8f60, 0x5e70600056706000527060005a5060, 0x5ab060005e9060005a906000569060, 0x5e2e68005ab460005e936000569360, 0x5e6e6800566e6800526e68005a4e68, 0x5aae68005e8e68005a8e6800568e68, 0x56706800527068005a5068005e3068, 0x5e9068005a906800569068005e7068, 0x5ab468005e936800569368005ab068, 0x5e6f7000566f70005a4f70005e2f70, 0x5aaf70005e8f70005a8f7000568f70, 0x569378005ab470005e937000569370, 0x5e938000569380005ab478005e9378, 0xb9462010b9062010b106201005ab480, 0xb4462010ac462010a44620109c46201, 0xb1882010a9882010a18820109988201, 0xbd4a2010bd882010bd482010b988201, 0xac4c2010a44c20109c4c2010bd8a201, 0xb4e22010bd8c2010bd4c2010b44c201, 0xa1ca301099ca3010bd883010bd48301, 0xbd4a3010b9ca3010b1ca3010a9ca301, 0xac4e3010a44e30109c4e3010bd8a301, 0x9ca23010bd8e3010bd4e3010b44e301, 0x9a0c4010b4e23010aca23010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010b4cc4010bc8c401, 0xb4d04010bc904010ac904010a490401, 0x9a4e5010bd644010bd904010bd50401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010ac8e5010a48e50109c8e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd925010bd525010b4d25010ac92501, 0xaa506010a25060109a506010bd64501, 0xa4906010ac506010ba506010b250601, 0xbd906010bd506010b4d06010ac90601, 0xbd526010b4d26010bc926010ac92601, 0xaca26010a4a260109ca26010bd92601, 0x9a50701092507010bd646010b4e2601, 0xba507010b2507010aa507010a250701, 0xac907010a49070109c907010b450701, 0x9c927010bd907010bd507010b4d0701, 0xbd927010bd527010b4d27010ac92701, 0xb4e27010aca27010a4a270109ca2701, 0xac528010a45280109c528010bd64701, 0xac928010a49280109c928010b452801, 0x9ca28010bd928010bd528010b4d2801, 0xbd648010b4e28010aca28010a4a2801, 0xb4e29010aca29010a4a290109ca2901, 0x72883110628831105a883110bd64901, 0x7ac831106ac8311062c831108288311, 0x5a8a311083883110730831106b08311, 0x62ca3110828a3110728a3110628a311, 0x730a31106b0a31107aca31106aca311, 0x731431108ad4311062d4311083ca311, 0x8c1431108b943110839431108b14311, 0x5a8c41108b5831107b5631106b16311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x73144110a2d4411062d44110838c411, 0x6b164110a4144110a3944110a314411, 0xa3d64110a35641107b564110a316411, 0xa41c4110a3da4110a3984110a358411, 0xa2d451109ad4511062d45110a41e411, 0x83945110a31451109b1451107314511, 0xa41451109c145110a39451109b94511, 0x7b565110a31651109b1651106b16511, 0xa3d651109bd65110a35651109b56511, 0xa39851109b985110a35851109b58511, 0xa41c51109c1c5110a3da51109bda511, 0x9ad461108ad4611062d461109c1e511, 0x839461109b1461108b1461107314611, 0x9c1461108c1461109b9461108b94611, 0x9b5661108b5661109b1661106b16611, 0x9b5861108b5861109bd66110ab56611, 0x9bda6110ab9861109b986110ab58611, 0x73144190bad4419062d441909c1c611, 0xbc144190bb94419083944190bb14419, 0xbb584190bbd64190bb564190bb16419, 0x5a8e5190bc1c4190bb984190ab98419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0xb2d45190aad4519062d45190838e519, 0x83945190b3145190ab1451907314519, 0xb4145190ac145190b3945190ab94519, 0xab565190b3165190ab1651906b16519, 0xb3585190ab585190b3d65190b356519, 0xb3da5190abda5190b3985190ab98519, 0x73147190aad471909ad4719062d4719, 0xab94719083947190bb147190ab14719, 0xab167190b4147190ac147190b394719, 0xb3987190bbd67190b3567190ab56719, 0x629062105a906210b41e7190bc1c719, 0x7ad0621062d06210829062107290621, 0x62d4621083906210731062106b10621, 0x9b14621073146210bad462109ad4621, 0xbc146210bb94621083946210bb14621, 0xbb566210bb1662109b1662106b16621, 0xbb5862109b586210bbd662109bd6621, 0xbc1c62109bda6210bb9862109b98621, 0xbad48210a2d4821062d48210bc1e621, 0x83948210bb148210a31482107314821, 0xbc148210a4148210bb948210a394821, 0xa3568210bb168210a31682106b16821, 0xa3588210bbd68210a3d68210bb56821, 0xa3da8210bb988210a3988210bb58821, 0xa41e8210bc1c8210a41c8210bbda821, 0x8292729072927290629272905a92729, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0x73147290a2d472909ad4729062d4729, 0x9b94729083947290a31472909b14729, 0x6b167290a41472909c147290a394729, 0xa35672909b567290a31672909b16729, 0xa35872909b587290a3d672909bd6729, 0xa3da72909bda7290a39872909b98729, 0xa2d4929062d492909c1e72909c1c729, 0xa314929073149290b2d49290aad4929, 0xa394929083949290b3149290ab14929, 0xb4149290ac149290b3949290ab94929, 0xb3169290ab169290a31692906b16929, 0xabd69290b3569290ab5692907b56929, 0xb3589290ab589290a3589290b3d6929, 0xb3da9290abda9290b3989290ab98929, 0xb41e9290ac1e9290b41c9290ac1c929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0xaad4831062d48310839283107312831, 0xb3148310ab14831073148310b2d4831, 0xb4148310ac148310b3948310ab94831, 0xab568310b3168310ab1683106b16831, 0xab588310b3d68310abd68310b356831, 0xabda8310b3988310ab988310b358831, 0x9ad4931062d49310b41c8310b3da831, 0x9b14931073149310b2d49310aad4931, 0xab9493109b94931083949310ab14931, 0xab1693109b1693106b169310ac14931, 0x9bd69310ab5693109b5693107b56931, 0x9b989310ab5893109b589310abd6931, 0xac1c9310abda93109bda9310ab98931, 0x72928390629283905a928390ac1e931, 0x7ad283906ad2839062d283908292839, 0xa2d4839062d48390731283906b12839, 0xa314839073148390b2d48390aad4839, 0xa39483909b94839083948390b314839, 0xb4148390ac148390b3948390ab94839, 0xa3568390b3168390ab1683909b16839, 0xab588390a3588390b3568390ab56839, 0xb41c8390b3988390a3988390b358839, 0x9b9493909b149390731493909ad4939, 0x9bd693909b5693909b1693906b16939, 0x9bda93909b989390939893909b58939, 0xb2d49410a2d4941062d494109c1e939, 0x83949410b3149410a31494107314941, 0x6b169410a4149410b3949410a394941, 0xb3569410a3569410b3169410a316941, 0xb3589410a3589410b3d69410a3d6941, 0xa41e9410a41c9410a3da9410a398941, 0x5108200049082000390820b41e941, 0x4b882000690820006108200059082, 0x64882000638820005b88200053882, 0x4a1020003a1020006e0820006d882, 0x6a102000621020005a10200052102, 0x639020005b902000539020004b902, 0x3b2020006e1020006d90200064902, 0x632020005b202000532020004b202, 0x5ba0200053a020004ba020006b202, 0x6e2020006da0200064a0200063a02, 0x63b020005bb0200053b020004bb02, 0x64b820006e3020006db0200064b02, 0x5990a0005190a0004990a0004190a, 0x4c10a0005b90a0006990a0006190a, 0x6490a0006c10a0005c10a0005410a, 0x5298a0004a98a0006e10a0006d90a, 0x4b98a0006a98a0006298a0005a98a, 0x4c18a0006398a0005b98a0005398a, 0x6498a0006c18a0005c18a0005418a, 0x53a8a0004ba8a0006e18a0006d98a, 0x5428a0004c28a00063a8a0005ba8a, 0x6da8a00064a8a0006c28a0005c28a, 0x5c38a0005438a0004c38a0006e28a, 0x539920004b9920006dc0a00064b8a, 0x541920004c192000639920005b992, 0x6d992000649920006c1920005c192, 0x5ba1200053a120004ba120006e192, 0x5c212000542120004c21200063a12, 0x6e2120006da1200064a120006c212, 0x64b920005c392000543920004c392, 0x5ba9a00053a9a0004ba9a0006dc12, 0x5c29a0005429a0004c29a00063a9a, 0x6e29a0006da9a00064a9a0006c29a, 0x64b9a0005c39a0005439a0004c39a, 0x63b220005bb2200053b220006dc1a, 0x6c3220005c322000543220004c322, 0x4c3a20006e3220006db2200064b22, 0x6dc2200064ba20005c3a2000543a2, 0x63b2a0005bb2a00053b2a0004bb2a, 0x6c32a0005c32a0005432a0004c32a, 0x4c3aa0006e32a0006db2a00064b2a, 0x6dc2a00064baa0005c3aa000543aa, 0x64bb20005c3b2000543b20004c3b2, 0x14c0000013c000001240006dc32, 0x1940000017c0000017400000164, 0x100400000ffc00000ff4000001a4, 0x10240000101c000010140000100c, 0x10440000103c000010340000102c, 0x10740000105c000010540000104c, 0x10d4000010bc000010a40000108c, 0x11240000111c0000110c000010e4, 0x1cd0000114c0000113c00001134, 0x23d000000f5000000ee0000043d, 0x15e]
private def sub_c_0_0 : List Nat := [0xcfd96b2de5a001a073f65acb400340e7e6e44340068121a42dcb90b001a073f373d0a001e5e82d08e55cb0007282a5ca800d02e51cab96216e500067e703a10003cc796f2c003cb794991e5800cfce1341800d039f9ba682, 0x7eec19fa8002764fdd43a62bfa280065acf99789ca2b739a240010dd0da1f44000d039f9ba38115ba1c0067e6ffa180068172197c0065ccc19740065acbf9700065acbd96c0065ad019f32ee5a00196b4067ccb996800681, 0x2162f9b9b97046305c39c77eda25e6b7f15ae940067c216f6dea294752c1c6e0dd7f0571c2ba627efd80067ed039f33fac658efd1b8b846eadf85f03ed12dc9edbd4136a51c41c7d14dddd2a332b8ef5fa85b74a001fabf6, 0xcfda05632c77e8e95fbe8a72edc45e83f6e442dfb37338e08dc39c7001a073f68058eb185f37207ee104db73156e01e19a5158e2f45000cf9a073f2c7273a25ce2656fe0fdb8b84136dcdc00ab7ee00340e7e58ee941fb72, 0x71ef91490be001a073f1c7722f85632c77e8e41e910b1bcdc9f103f708e400067f0420f9e9be20019fb40e7f6e8f85c8821722001f0be27c6a49f08007299fb40ac758c71ded6897eef35bf3ca07e2a5b939717c71c00394, 0x7b4725fb800d128ac20b797c60016339074aeb1e1800cf8571d2800cf84e5c8000d019f0902c6000fd5fc0be38e001ca0d817c0033f65a58cb1ce3e5e720e945f03f6fe99132bc307e0033f67fd02e40e3be16e2e105f021, 0x21ba31ce3a6d122b9ea3761ba4f5d4e8d00196c6168ad162b915bbb758c1f460006f2179fcbc817cf25dc1acd16003401c6d1400341899d1043485e5fd040fc203d20baea0e3bc37c6e49ed3f7082375bcbbb15cfdc003ac, 0x21797dc4e827eef402eb83721a2515e8bd14fcdf868e706001ca0bdd1c00341bf77a01744ce8821a42dc4e82724f7f4685e1ba305dd8ad15ce0dc18001324348638742596f2e6607e6f65e86610bba356339074aeb346800, 0x1baf25f68ad72ba39e03df000eede8a2dd200034189921a42f2fe88706fdc2e85e7bef7c0068313243485e5fd10e0dfbb92cb9983412c6786eb1fa9c7cc23745f05d7cefa5e92c8d1e001c822b048de5fb800d062674410d, 0x6f8b19bce91707a1057bdf0019f9c0383001a0b4189921a42dc4e5fd10e0dfbb92d1ef7f488ae758dd86ebbb184305edbda74c7289eba927a003401a5d220034189921a42f2fe88706fddc9682738de4610417beeeb480dc, 0xd28e9486bf5137a57493f8d1236dc5bbe0019fc2de95001a3c8590cd0ae2c4db90cb6e474369315ba500067ed02e11b8bcd4c82a9c0372137a4c00681cfcdcdb8b7e7002af49000d039f9b8e8f000e248590dd05a0c9e89a, 0xcfd9ff4037307c111f83bc7a47191838c7526a4d4800730dd420e9900043421e970c0eede8e9845ae2f4b80018036de83ba45a8b40004304cf474c00021aeb013696710f25dc124354e674b80004c17de8e96001a3dce3be, 0x4ce4f4e0007299fb40e7f738999e70a9708dc4858aa6e66a4222c77a28c5e9b8a0b66a8d33b4d360033fbf979016d333c9d3400340e7ed0042db890c70ae11ce379d32ee8af0d9352f09f98ad38ce19c6b8c24a6a400681, 0x4ef75ee800d039f9b8b84136dc8c8376154dd4af139d3ba780067f27e085e93dd08816ddee9d001a073f394d019f1c269a60edc46da66778f3854b91d384809cb8b272001ca67ed02999e70a9708e71bce9b6e410de8825, 0xd284374b89b6e0e0b42e921802af2db75774e40afbac2be00347b79d2e42c8668570ae31c589b320495bb38d154dd4d492207fa79d5bb01b8a4de8e9f001a073f67f70826db910b04ee2492e9e76c16c30bddd3c0033f821, 0x2bfa3c8689bd0ba4b2de5ccc1a5c60026720eb1d28dbcc2f9813000180435bcba0086099d6060776f45168260004342189bd0a09b4c696710181dc214772edcd30da79cee855826000e2dc83a070ce5457bced2e00347e9f, 0x7628acaf800d1eef8af8262164334a68570ae31d03861362b5cab7679c63cd637534fa5dd203f776367503b604c00340e7e216dcc30e9fd400033fe7c0b6370b0bf57f25706eb86d3e001f30c1781a5c0067f07cf98003be, 0x216dcc13b99776367503d3d4411351000cffa01ddb99d42f4dd5bde07c8b9e03f17e8f1cd31c6358ee751000778e68b06a10004306010d762ef80067cd019fc9039c6f210ce33f17e60f9d88007bee248590d137a4b2d826, 0x6f2ec4219c617e725ccbf107da8dde1621b4f4ddebb604a6a9c41aa000e653339b77a17cb13d17a48c35180004da3d6339c77ce81c339579c2bd3368570a26c86b76d2e63dd203f392eef510d9d40e25db1acd4000340e7e, 0x44e21d39ab7a2e64b03840000fc213ed74e00086ba87bc84c12b88426001fc3df71242c8689bd1fa4b2dbc32bfa45ce6a0763a28d50bf392fc9d3bb67c4485d7b840019f33f681d019fcc83846e2481b990b6e5a48d2b9c, 0x4cc0fdddea8000dbdb82c66e00034a8bed05a9c003df71242c8689b754e106d6a4d1e269be2c6d4ae0c57bbd7cc30f53384000fc9fa68ad4c001be379d23a940068172fa90003df71242c8689b754e104d37c58c84dbcb7a, 0x74810754000750f40e43df000f45d49ca708001c4baa7be42c8689b709a9d840de7eba91c8bc3d5026b4915fd22e7021bbed30f45c98252be001c26a77eaea9c48de722f0f520da610f7c8590d136dc352b797062b1e6bba, 0x457ab80067f043ab40013d13643485b89cbee49c838570c495c6b8a6dfa2515e8ad56fcf5600008209b501c9d3daac0067e6fdaa80067ed0242db9a644ca2a9ce3796e2104123d00ba179e46a9001a19bb689456640c7ea0, 0x13643485e5f724e41b7b85713abf540add53ab9debcd785a2515eabd33ac3578002164949138a7603709dbd1724a4f5800027a26c8690bcbee49c8385712f98223d87a5ab430bab24bab9bb3bb2c1abc0039015baa5d03cd, 0xd680003085d7bdad40013d77ba5430bd27ba101ecbc2d21ad00010d219a90610c1d67a18568ae788f1000689d64f9756eb3001a25edeb2000c1c8690b1bba172fb9227ae40223856dfaa0126a9775aa81feacd5fac40013d, 0x27a26f5b000d064f42e68521a42f5c800610fe753eb8000c1defeb10c0dc06eeb4710851093b60bedf5633796f5adb5b8003946ac91b99d6c0009e89b21a4306eea4d1ef11dd8add68f98223eb7b0f4b4aead0bbad5e3e90, 0xd0b97c9e84477af4f56be575dae8d61a679cf3115eb6001ae1f790bd0aee3453f3390101db68f1b3ae800384d6fae0e5214424ee1db3abd73ab5ebbe67dfa29f9ac6d6c107478bf1b3a148689bd6c001bce91d6c6adbd686, 0x27c0035beb627c110e668575642c1290d27c0035beb677af4d18825d5a4f886be5358a4f5d3df60e4f800025d5ba19bb3e17ca8ac9f37973faa09f000d6da0c9eeb9d0af7c8582221badc00384d6dad8006b7d71ad9c410b, 0xd2a0008690bd0a1132feb6d4e185fabdd7f2f0f5a370724e1549ea8d62f7f5485ed55adc0065b13643485b92720dbdc2a2bd12e25e9bd90c2105e96a034a495d86b1001a00e438c392695ce1a5001adc9f05fd70c1f58bdf, 0x7ca0fde20be526f585f000cb7a5741683d1c2648690b712e49c8689456a4db78417e6f434505d0bcfe5e40be792ee0d60be00196df309b21a42dc4b92721a2515a9370adbf58eab7e6f43450260ba179eebc8d2af25dc1ac, 0x7742f8003bb045a43478bf784ee9331a61b4f174a8007b27205fb877ac0004de8504af2149822765a3f4969117eec5e40007b2ec0e43c8000f99643eb788001e9bab3987300013ed6c43485e85089adddebd3463ab5dde86, 0x1a0f4290b21a269b83df7ea731c7387786de5bd37b24a7209137d7306a1da000d02e39c70001b436dfc9cc0004fb5b0be136097429ccd4efd5e23c8428ed1eb293045a55ede8fd240fc21e5b7e6dc1e1e8a6f2eb0560db, 0x79000341e852164344d396cb7a95bcb7a6f6ed348a2b27eec9e20006f4dec92bb400057c5f3d227c0035b13e17da0b4193dd0a42c6190d044269eb3b4d4eef5188af776e0dbbb8207f96f2e660d22fcf30b7d786495bd8be, 0xd05a174a8af72ae0de0e5bcb9983473c3cc2fa5f4800d05a11dee5bcb9983473c3cc2fcb4a800d07a148590d134e5b2de5dd044f9e22c6786e41d63f5cc271d83ea77d0f21f4000d0a30ddebd372a2bd4a3cb79ce1348b7c, 0x6fe00340e5acff9f9b93e1cbce45f237f0422b5c0821001a0f416852164344d3e81bcf10af8be768f1000685d04fa5bcbb46fba474238315eed000682d0afa06f6832164344d396cb6f11633c3720fa5d61c7790c1de2000, 0x1a073f67fcf842db98230800fc13eb5778991332307a2e042d8dc7eafe5f415cd128adbc8412b80033f68172edd1b989b6e4431c9b9204efa0003c760ef834d22b70200340e7e6e442db98236ffa1c13eb5778991333cd, 0x4664e89d000d039f9ca3746f0ef4c80bd7aee889d13a0019fb40b94216dcc2003f2b8dd056b78702a509fbd11b8ef45ebd77444e8ae000d039f885b73046e05de39a0ba589ef3810002b5322307a2371e3b077c0f2515b81, 0xd02e51b910b6e60fc20023042dfcae3997762f413eb5275a7de9bde07c365e03971522a40067f27416cb0bec7360f89d0007bcc1df03c94564e80067ed02e51ccbbbd42dd06e13a7a6f785eb07780f8054a2b7922f400294, 0x7a0e1f47ea4796e55e696121a305debd9d4ee04b08006f042f4285d7f2f742f37d7020008689a132df5be025424e21bc000134265c1b7c34e5840013ad14e70d43ca79ae54ae000d23a29ce13a000fc1f9e8e17a0033f67f, 0x2b8584006a407e2f5e838771da3f30bc32b8585beb81d4edf40038e7eaf0c1fbd070fa3f523817b2ec860a2bd12435bc8437020001fbab744fcf30bc3274ee1bc05e216dc1bee85d6809dbe800182b2347378d4ce880003f, 0xd1fa91c0e8570642c5790dd08f344d26434eeedbe05c0be84d09800d1fa904c90dd0da2056b7d080111e83d977a17753bdd70200347899d0da90868ad79a9974437f7a5abc30eb4792df40038771da901f8bd6fb974b0ac6, 0x158f45ddbba04a8b45fbf47b6f9916800d0a42c8689ad07a3dce6a004cec7451aa17efc9bbbe67801802fbc97a68cdbb8007a2eed183c00008add638b764de06e8ae776e880039cd13a45d638b764de06e8ae776e0400387, 0x13626b41b77001a148590d135a3f41e92cb79733022d58ce41e1bac716fd7308601b7a9df3ba745a0034290b21a26b4968f45a0fc21b9cd13a45d638b1b62b1dd22d001a148590d135a4b2de83d1eddf48a2b758e2c300db, 0x1a91c7161426e072eac6720f0dd666138ec1df396100084dc3e8fd48e05d168a392fc1f9e8e70200347b87426e05c76a4744de44d0417a043485bb1d17a142eba200057d16b7721a42dc610cd1e08de805d0bceddd8800, 0x78c001db90c1b6435dc6b8d30f24003ac71636ddb8002c396dc0bd0750e89d638b764edc863e521ade14a6837a2e2013860425a95d9000716ec8866ad6f1a0ddb800cb68adf1e8304ce8800390786eb1c5bf51b7a9dfc381, 0x274de5ce3f178c72460041761a0de48bf794ea06d3d27640011682779400341ea0d0ae174f3c9000fcc5ebe6d04f180065b2c2e05d93b7457a25d1379792e35e305ed06099d9000771ae353bbb7d7a61e368e21ae54553c2, 0xd0ba2c2ebc9000de5ce3c6086434858c2d0ab201338dd16175e480007e4e9643f3590000afa2d6ee4341fbb158cb21f9e8a739a47436884ca09f553d9046f18000c1591a0b533e65900032de91456edddb8002c2ec963691, 0x7582b86eb76776490610c17ec3080039021adc1bc8ae457a19e500072da0b41bc41324f4548bdcb797730bc327408de805d0bcec5d668b456f2400161cb6ec81fbd076ef2563381764001bcb9c792f1821e82d0643485ac8, 0x2bc995cab9e4c8000d626479b97330661786de89295e73c9900010b21aeac12b88424ed9c38da7ae00163381702000611247920033fe7d0d049000682d06e59e265bcba4f44c8a90464345ebb2cc2f0c9d3c96e0f29bcb7b, 0xd5af89d5be07e48534538bd69a148590d71008b478261b4300563ba7680005f3d2d0a42c86a64135a3f418da7aef790a025710990006852164345f3d2768f5d0a38804af4df23de7cc109830da7e4eef52264734e09e0925, 0x4c431c29aa320dd949800739a2b479aa136434551a907e725f8e9e7ccf4cd5000d0c435e56a9049aa9eb800768a4c5f3d2d0a42dc438f428849d5bb6d5a369ec6a4d1ef99fbbbd7062bd49800d02e3dc780017cf49f2bda, 0x706f8c0065b7c6e3d4938f000f2df0be4459ab7423e3000dc34290b21a57c5f13e7683782fea4722e05bc8ac7740fc603bb7a2f69193e0000fd5fc6a77b6000afa64526ed0003b452626c8690bcbee41e53d70488af47ea0, 0xd49a49f4bea001a148590d1b4f9116bb4d4e3782fbe97a0ee9f56907cc10f59be900017caf8be07fa59e8bda04a301c9be9000f6f4290b7c0e3de1b796e02b1dd03f180f8c5fbe4000fd1f3685216435bd3a627e643596a3, 0x779970000232be2f949bd20c3968000c27ecde4132c67ee00061370d1e4305610dd5426ddbbe47ec001f0370d0a42c86ea4722e05bcb7a158ee81f8c017efd1f33a627e643596a3706300000c2d0a8b48593e7684346f09a, 0x7a8085c865c0019832d09b21a42dea05ecb8f41c90a97a8003303ac7a997b450417e6f500009bcb408486b70219a91c3e5c794eb1ea2c6cbc570e4bf3cc0001f3044d4d9780009b21a433520ddd682a413bd9d6a304223c0, 0xd5fad34b000cc026c200a9082f49fa0617ccfbf4a800185a91c8b812184344de857d4301fbe876f2170e613e158edf53b8379af01198427a7a40000c2d09a17520c01b5a1c000c2cc1971fb379d080006109b21ab1b4a65a, 0xd5adc1bcbe515c8af433060009909e89b0424345f3a87f0f79e1ead7caf61f33bd358e6b54125245aa5d369974c0010a13d136434858be7a4c182eba9d1e431c939070a49750232457a19830001859682eeb57a009c1fe95, 0x1b243085bd3757979c5b8c04c851dbba9d0c8cb4f800d1e57dd3306154ecb5568d0009909e89b042c19d5ead7caf285f3d87cce408690bd0daa344b85d68431dc6a4d1ee1ce4e8d74c0013213d13608486b067f0f79d33c3, 0x18426f4265cd2c4349f10c04fa3f2d0a970ef405ebd92b8f98223b17e8dff4668c00030830e96d1ba8cafa93d2c0006168dcb826c8690bd1e431c2827276f4dba8c1155a8b5180018426c86e8d04fa7def68d001a3c4d90d, 0x7efa148593e71ee05e1ea438eee3578001859834290b21a4f82e38e186e10128227acee000370d0a42c86bbc7800fc213f377036f520af784ef5cda2ed4ee39ecbf527ede9e1b8e000ef1fcbeed4fa29deb7c7706b1dc000, 0x7b3ad8003a87be584913bc24a6b0d3b9e34e003426afd6dabc006b3d48e45c0eb600030b4290b1bc435da6b171f975f4bc3d1f984e38bd0b80fdf3eb3000309da685216435e5b8372af35de8ab45c10909eb1001a116337c, 0x734f44af13f07ee91d20001840949e3d37321089e000184de5fb660d0a4f8d3b7cd4af2dc1b9579a2ad171a870e69c000c227d98342b7a216435dc3e434ea49c4214424ed82fbd17080fc213bcd6c69c000af784e6d1713f, 0x278994e53d3528e210a21276c171d23c8394000610de216435f3042186729e38af72af04e5000184170af3c07a2f0412b95756e78929ca0003088590d278e210a212246ed9cc85c084729d213c00036b520de77af4c57a94, 0xd48e18866bf001ae94a6bd70baf8006b7cb9af40029471baf0006ba528e335d800d7242f5d000d704375c800d6e3084deb8001a31f56b7000a51b868c001a40e529400030b466857d442dfbeaf6f269c86b7a1bced358ea5, 0xd2c4f813ea3d4e371f66c1736f15caec2000f001fbd92768b9baec1000f98223ec7d8000611ca6e0fab4b13ed8009f2e09bcb4f5054bd07b3978223b1d16dfd15b7f0003084de5b042f2f4302372ba4f6000018426c86e5c, 0xd98003616be321b2c006c86ebaab64bb2d940035f13bd92001bfec7d900014a6b7d8db1c000c2cb5971c309b21a42dc2827152e29ec925cbce3363000d6fa5b62800d77af361ec4001afb61125d860035c8c2d6fafb5fb7f, 0xd1ae45f43867ae64115b7604ce7ddf000d1ee73453be70c6a9cfb854cc42dde90d084f99f8b9f001b41e9ed1001b3b67ed000030b5be5ed9e0035dec4d87b176513ed9c003646cad1fb3765000d99ae4556cd001b2f5c376, 0xdb60035b85ddb40009f6c8db20035eb9cdb00036a6d7dae0036aed676bb5c003d7dac00361eca27cf5f6a800d4fb4769ed4001b4b69ed3001afb6113fda60009f3d7da40035bbbe7ae0006165c13643485e8f218e1430e96, 0xd85af8b16e6001b41deee5000f2f71bcedc800367691dc6003706e2dc4003676e1dc4003661abdc20036c6dfdc00036f041dbe003460410820036dededbc0036ebbadbc0036e6cddba0035268f6ffb70006dbdb60036ceda, 0x1b3b77ef0001af75cac8dde0036e6edddc0035c8d9dda00374eecdd8003696d0d9db7775eec001ae35f6eadd60033f3ba152df9baeb2276725d46ea001b4f74800dcbb9f74000d9899b73800dcbb9b72800db3b9b73000, 0x459bdb7b000de9bd77b000cfa75b7a800d944f9ebef4001b5f7122cde88b0006f375dbd0006f2de6003786e5de3bc8006cc463bc4006e44588b0006f0dca8b116000da3b9b78000dc9ba3766ee797bc378ee4001b49e06f1, 0x2163646e3a87d072344b8c392720006bdd98a534e69c001a337d6fb000b1916b777e7a29ce691d0da2132827d54f6411efa001b335eb9fdf200061391d548ac1339f73e0035d3e8df0003666b915bbdc00394cfa39072000, 0xd7dae3666ffe0000340e7e6e42a9e93bcdd48c06cbd1dfe0035b8c204fbf8006fedbdb78006fddfdbf8006ddda0f0b7f000d39bf4006ddda1b3b6e6f7df1b9debb75d55be49f3bcd93a477de9cdf9a70006b9391bf00010c, 0xd6e12f85000d6e30830f09000a535d392e100035d65fe0e0035b8c20edc1800704e0bc14006be311c1400704e080036eb75e080036f703e06003812c0e0600381702001b4b6e701e04003676d0dfdb237dbd707fc0380800, 0x228002e1dc2e29c540034568f8938a0007299f4620c40019ff3e84608c0035f122e260035b8c2d2bc48006cbe21c44003ba78e0fd33399e20000613e2e1e0035b874e1c0035b869e1a0035b8c2cb5c3000294d6fab385800, 0x5e978adeb251d51c8d411a2671d90a000cf84cc99800cf9a008d11a001746e8367350001ca0cb196001842c61bbad086e850c0de9bc960d22e0f497103502adc3bb6044851c40dd001a00d99b3001a00f99f30019f340114, 0x2c01832f90d2163740071560ec21fc3a56de1808690bd0ae49c293d2c0ddb5489e78e2b7523861e2495c53b6d5a8c5093ae332852df5b1664c8ed95bdb94d08775d89107b8b0000d007b8f700019200eee1f5bbd55d868cb, 0x721a29ce1ab752f4b54eaa0baf41f7bcc1ba5810a4ef8684a93b0119a60a8598061ba0033f82a0540033e12a2540034511035e78a69a14001a00f11e2001a00d79af0019f340110220003315b52c00038a9f358c4506eb6f, 0xbc49ad67b089a64a8a2ce6ad66dcdc39261000318e32c66d69c9000d006dcdb800cf8514a28000542cf050060ecc2000715d4e9909e8be60ceaf56bd87ccef5d326613643456ea4219ab1df9b371a7cc8a0461888c410be5, 0x244a5e99d373ead1ed95bf2de902574c1571c40005b0e2a6ccf9914bbd7acfab35b7d852f665f69bad0005cfb958cee65bf68597c0068a136244c543ac646ee6de33001a00dd9bb001a0102632000c3535acfb1f8c400390, 0x218e3410be572099b563bfd14e70d5ba97a5aa75505d7a00fdfc3b67dee69c3190e213678b2f4b40b2b8bf10000e48a72f99b38d4f9afb59b712e1cd868fc5c0067c29c5380067d594b28005b1c285d8a8186b49c580039a, 0x463a29ce1ab752f4b54eaa0baf41db386735c438b5b1a6f850bb1fee2ea5e6cf10000540c351be2e000faaf468f55ed95bf0dc5bd2045595ca878b000cfd1562a800d4ec19d5a6427a2fb56bd87ccef5d323113643456ea4, 0x7a44f5833abd5af944d821720435d36a97b0f99de8add48433566aa0baf41db38d4cceff453867356c69be140eca5cff4d9e2fc58006a74c84f44d82160ceaf56be57204345f3d87ccef5d30add48431c6a66d58efd0a046, 0x1ba861e6231356eb8ccf153667cc8a046188ea5cd1227a0e19e55b02c08521a3085c89d83ae31d69c438b1f55e8d1e5d5b2b7f8543b06e48115499297a6c6ed5c43a80d580698dd001364c3132307606572a1264001320be, 0x3511c8b66b40019f0b616c001826c0b32b6c003315b6b020038a9b33e6452df5b16476f72fb08001a9d3213d136085833abd5af95c810d17cf61f33bd74c2b75210c71a99b563bfd14e71e96a9d54175fc3ef5acc71db1d8, 0x17ceaf56bd87ccef5d30add48431c6b1c7a4f9410b90d53ab35505d7f0999dfe8a7deb5b8a9f376c760232317386add73a9734489e63863323744f0f16107d6ef5b661bad2f10dd0003278a9143eb2eaab8cb5e96f5928ea, 0xd14c94751a8c3bc626d91a90d018477190019fc4708e0006ec1b406e300033f83606c0038a9b33e6452dedcacbed06e5f170018958e10dbcf78986dde1e36c0b03474296ca1a6b4e200033f873d6800353b064c84f44d90d, 0x136085c810d74daa5ec3e677a2b75210cd59aa82ebf871a999dfe8a7deb5b8a9b33e6451db1d808c311ce1ab70ce69e50ddc4a7d788717e325810a71ae377906e800b610d1a3eb4b65c6c0010d1e21d61a71a001a908638d, 0x808c92e65bf688cb438dd78787bb8c800638b5b8a9b31364375210c71a7cc8a021720e19e55b02c0852404340221db5a474b6382b8bb475c81d4d45bfc62c79b3e15c88d39a4df5e200018e6a74c82f9e913d60ceaf56be5, 0x41c002dbd81664c200031cd4e9905f3d227ac19d5ead7ca26c10b9021ae9b54bd87ccef456ea4219ab35505d7f0e35333bfd14fbd6b71576c760230c47386adc339a2287ccd98dde20c238bf194296dec0b321ba0038ac80, 0xc4bc645a405e34001ca0b41680033f87ee320004db471030df8b8001364375210c71ba29c35b2b7f20d99324b6373ededca6823e196dcbbaf220c509141c70c8fc3ac646ee6ff100019f34011f23e003401c33860034020e, 0x1364375210c71a085c8386611c438bf1ac4b6c78e719660b989694a80b0dc7dddeb1cc353b5e2e380033e14a2940033e12d25a0004df1cb65c5f12dbeb63c6591c37cbfc7000332b63c5edfb24b7b72b2fb41b97c7000717, 0x2c16c353bf87cda29f7ad608c311dea31136085c839c356ea4868add48431c36a9e3494f8cc051963ef8f12f42997e1a1a86cabfc36d6086a9848d1bb9b797c0071dbc47893b2e49cbc780030d59f57ac8a23e3a0018e715, 0xbbd8c6abe15481154992973734da8aab6594e4b2f8006396c1a2960e41788f1434e361d6f2720000c3567e0fc275792d7200005809109b0ec5da1a2143c47905a5e797491b8f800b7d6c72fdb2b7ec9b2f800b636fb12b1c, 0xd5af944d821720435d36a97b0f99de8add48433566aa0bafe1c6a6677fa29f7ad6e2aed8ec0461888c5ce1ab752f41e6386734f2b8e5b02c197f8baf468b6cadfc83141c7896f1fe402d10a434e361b808e0a9deb903aa18, 0xd48431c6b90d14e70d5ea9b656ff885b02c0951a371de397bd9d33362d94729b5ee3cc99b3891c1573e1d1d9b63c6f88000d00764ec800d019132128b5fa81274f1e0007893b2e49cbc70000dd639a9d320be7a44f5833ab, 0x666c5b28e5366898b901103c9790cacba97a5eb900000ba26e1a0740ec12ef2557900277900007282744e8001364375210c71a6ad91b32660b9adedca4a8d19a1557b9827848c808747778f800638b5b8a89b042a057910d, 0x7ccef456ea4219ab35505d7f0e35333bfd14fbd6b71576c760230c4462e70d5bae752e68913cc1bb97d79281e21c5edf5b1e3e5839071c1ba0004d82150243456ea4218e34ec31c356175c8386d536c0b025468dc76f7b3a, 0x59e9aec8cf2000951a371dbdece999b16ca394c9171f000ccd8b653ca048b88000502bc8f9b1cb605812a346e39c76f7b3a666c5b28e5324597c0067d6264880031cd4e9905f3d227ac19d5ead7ca26c10b9021ae9b54bd8, 0x1c54d9914e40cc6c71f5b7d6c591dcfb7b7298f63365d8831fb42e420033ea3b476002c0db5b6ccc390000638b5b8a9ab042e4086ea93e6bc940e5f9e4cc78e5b6e3e00388021502c71c810dd52f2b8fcf286e202f7b0d, 0x7b0f99de8add48433566aa0bafe1c6a6677fa29f7ad6639c81722763c48c5ce3b63b1c7de623be2a6add7386734f2b8e1143675ab90db08693bc3a82a2538c6c71f51f7896d8bfb3321db8cf16bc37d3917210019f585722, 0xe460013213d17cc19d5ead7b0f99deba64cc26c868add48433563cc4768c5c68217cae41dfe8a7386add73d2d53aa82ebb63ea3ef12bfb3320538b5a2bc20ab915f4e46001320be7a44f5833abd5af944d821720435d36a9, 0xd14fbd6b715367c8496f205c89d8f1231738ed8ec71f356e19e55b08693bc3a929c63c8c3b6b4b627d5a3ddec2bc8afae356b5c8c0026427a2f9833abd5af61f33bd74c9984d90d15ba90866ac7988ef91ddebd0d1d29f16, 0xe3e6add73cc70ce68d9f23662923921f5b7d6c591dcfb7b7298f63365d8831fb42e46002ef55761a6650fe12c2bc8b920006389905f3d227ac19d5ead7ca26c10b9021ae9b54bd87ccef456ea4219ab35505d7f0e35333bf, 0xcfe0bb9300072827c4f80075626f9207f0296c68c332e4a00086c0586e3ef920006389905f3d227ac19d5ead7ca26c10b9021ae9b54bd87ccef456ea4219ab35505d7f0e35333bfd14fbd6b715e424b7902e4462e71db1d8, 0x76c761333bfd14e70d5b1c868f311dddee4fc5f8d21fe2dc58005debd18575a722beb8d5ad72700026c86be677a2b75210c71aed8ec31c7386adc33ab66292392ddeaaec350fe15e4584b1a89f30d0163872616f36792800, 0x71a999dfe8a7deb598e7205c89d8f1231738ed8ec71fe2a6ade83cc734f2b9092de47c96d84349de1d718f16e48d140a5b1a301db8b00060c9909e89b21a2f9d5ead7b0f99deba615ba908638d7a4f9410b90d53ab35505d, 0x136ea7919b3e40788868cd5e8feedf5b12533bd91dcfb94c7b19b2ec418fda163300043602c3719bc8c0004f09d89790800cfe138270004c82f9e913d60ceaf56be5136085c810d74daa5ec3e677a2b75210cd59aa82ebf8, 0x77fa29f7ad6639c8118b9c08ced8ec0dde3fc54621ab752e69c31902167893b716295c87919b3c676c2dec2564a4a63a0eae4ad95b3e43e3046899c76c66000230c49b71cb8c0cbc3bc60005d0c892738c1339b7c9400715, 0x7d5a287f86fc9400046189a9c2ebf8d14434a57215e9c8e129b33ea4a50a5de1e30123a02b25534f8c000b7d6c591f16001a9d320be7a44f5833abd5af944d821720435d36a97b0f99de8add48433566aa0bafe1c6a66, 0x1e2cc39160a725ad1a4404c4076448c3ae5000023190137c5b8c725bbcc83947173006cf94f18001a290a729e52000230c4136437538f16610130504a057ad269da2254d1c40c7484a4a794800cfe12825000bd587992728, 0x2555680346d13bca0005e261ba9c2ebf8d14fbd6b31ce41c54ec046189c62e7dbdb95ca2df5b1665ca59832cbd5c8af5dd7684e498b3486a38172763f6c9c60003326617e394800b956f6f109b21bc95a3b41bbd7ab09dcb, 0xd14e70d589b21a2b75210c70c64354a3179577af5b35bd9ca2f50762ecc9a1a423c4077494b4f9eb0e80dcf500178b4539cbbd6c2f5b35bd89704d90d15ba907da3b356431c3231e3294f921143670650a1298693bc25876, 0x7386add4bd0798e19cd7151bbc7f90633bc4c3567f18b613d792af468f77af5613e44e4b07a87b224b79460ad690d10a1b3169c9a028dd0007903a434e50001c868a7386ac2e89bc4b6fad8cf53c81d21a4f50016c2f1390, 0xc4314b12719c440033f4528a400310e22c46d1710800bd37a9a3e330005821a4232213d4006a760c9909e89b21a2f9d5ead7b0f99deba615ba908638d7a4f9410b90d53ab35505d76c7618e3f84cceff453ef5ac11862231, 0x4a8d1b115579002778f8003b0c70d589b042e4086ea9d54175e5728e301d78e8006396c16b60ad698cd7aa5468d88ad9347bc0b358655ecbfc751ba8102b14b8c000bdf7e99d35cbd997c0031cb60d192a2d64ccf311de5f, 0x2c026c868add48431c69e2b6076010b904cceff4539c356f4354eaa7980101571fe35cab0a72568f7a002000622c32fc72a000012d826613643456f1bb65202f025313ac329f5de36bc6b8d000638581721e2b60999e62f5, 0xe3fcaf92b47bbd6ff0ab0c0dd7b59c5ec69d73e1d426235c7c0031cb61896f030cbbd7ad9ab16bd9801ae615c60cd395800b6026c868add49c6b12de0622c330adde4a7c6629419e484538f800b6026f92b47e4fc680031c, 0x66ad72f600400177af430c68f853958005ea951a358e5020562971f000c70b02e41360853b266734e40868add48431c319071aeff4539c3567627adb05adaa755004e3ebd5a35deb1cc3140de0e280100009b6393d75a5b0, 0xd8c57aa5468d88aab89d32b20002000bc57a986b47bd78958b315c0b9519a63100026d3339a042e40868add48431c319071aeff4539c356c70ec4f52c16c16b3a97947893b2e49de863188040edc7f95b45c28c32f5df8]
private def sub_c_0_1 : List Nat := [0xc457e426a48aafc60005de61ab9999557bd0279245efbf4c5b91603900656f25ff669888000be4cce69e914327a26c868add48431c69d8638085c83e6d58eff4539c356ea754eaa0bae18c83cc7956c27af1d009c603b04b, 0x15ba908638dd4eed8ec31c7f0b58230c47568c4d5ba9042e4354bcae31708f9af25030dc405de618c371aacae3b7e6f7cf25ccccb112d5b657e9262524b5566f209e32b202ac800024136c771d000bd52a346bbcc3186e35, 0x50d8e2317521744d82172043456ea4218e18c86a9794b99996220249238c72cc29c9795de810260212f2d000b35865f8b1f5691172c000c3567d8fab488f8c00063978af530dbbd7af92b1662b89702e546698880010d, 0x136085c810d15ba9086386321aa5e501209a9238c72ed69cbf12de059ac32f5d8fab4c598aa22c0385718334e5c000a18460bbc96ef5e46197b58aad3bff57125557e42bd0a6425e5e0002ef2cc297b792b15bd180d9df2e, 0xbc2c47980003b0c716b1ab137c97975b2c487cd794f29e4001a3f17b847cf9700032026ef4e33bd4204c0425e5a0004d90d15ba908638dd4e175db1d808ceaf56a31356ebaacf2de5d88b056b4ab20002372d6388c5d485d, 0x16c2d8002d5e67cd2ca65351dccc002d5b284d91428e95958b2829a46f29f9a000cfaa694d000446a1eb152e7248e54b4a7e660033ea9652c0018b315c09cc80030c6237bb1a5fa63448943e04ca4b558b28eb29cc4005b2, 0x17558b1523752d29eb1000d006fcdf8007282e85d0007f0f9b453ef5ac26c10b90738ef56af33bf4d70451868dd3545b392c546df9ab34c1f841a373300194ed320a6660ea255c2675cd40067f0740e80068041482800394, 0x1e2cc19882bc1412b5a72d9e578166b0ce61cc6405b732a44399733bdf813028956d463237cd7175943151bfac54bad225a9e400166821371588192878958d1ae5620019fc1903200050dc839ce698116998cb291be6ba28, 0x5e47ac003941642c8005193d70ca8a84f3d6003995eb618c36fcd6200103e023fa2215640067ed0303e0780028626c86ea77ccef456ea4218e342ebb63b0c71fc68a7deb58230c4757ab518821720e70d5bae7a0e1b54d59, 0xae7638d9af2e43c8d45000cfa8d732800ccf996d7000cc56baca000cfd13e278000bb7ad865ed5a75704d846bc1c971aaca18850eacbd0d4efe1f33bd0427893b5904508a7187224b47acdcd2e165cbeffde4e5c92ae2557, 0x89f7ed455ae16599734669a5cadb3383352f9ba0eaba302612661eb0019f0c21840019f0c09810019af366670017ad86e35594c7353bf85ac118623d0043653325f2c1381a27dfbb5c4b0596654319a2c852e514ad93ca97, 0x74aba9f2d125963ebf22244087f0aad100107a631775a20033e1772ee0033ea385740033ead1514002b10c408da9f5505d7f0f9b453ef5ac760a1d59638f404d821720e70c85eb618c371adedbc0b2969f253d7992f9606, 0x13cea464b1c7a0e19e55623d6c598adedca8b358628abbd56b92ad13c49db8c58f4458c1315421657d2f319c6694670a9e9101c90f5800a84aba9f57e44087f0ad420017798b6547a0f32ca609c0d7f6278b246eaeaa129b, 0xa840018630dc5eb44002d562d57114a39b2106095229001a9d3213d1364345f306757ab5ec3e677ae9856ea47ca8c48638d4cdab1dfe8a7def4810b90d53aa82ebb67f0e70d5bae1881186e8045ac761cd1437993caac8f1, 0x7cae41336ac77fa29ce1ab75cea5e96a9d54175fc3b67def31cd2d63b0374a18049e55646489e1e27ad996094535098aad3bd780eae30d4517bec8276008001996095a3ca6a155a44563c952768317bd1bd42000b3d66e2f, 0x9eabd35a011b1d55f97a209e40004db320ed3d514800c1380d8d228b756413b228000118621eb09412f0504d09600086cf5192feaac945cc47ac00046189a9d3213d60ceaf568be7b0f99deba646226c868add48431c6821, 0x1376f59266c1036ff0f23b6cd062e012c44163b8c00086f0948ae6c000bd0a604f84b9ac0009b08cb64ebdeb61978392ea70bafe3035ffcefcbef2542e5c92b125575e56400067dced5080009b08cb64ebf252868a42edb0, 0xd48431c69abd4e94cccdc7e48c4427615a40676790003ae50d189ab752b64230c40ba26c10b9021a2b75210c70c64354b155a77aeae30c4508a6f07259e56435a66baafc638a3474a8282e3c694764b60c58e2588a000190, 0x8d33cac85c7e30c479094ac69856ca4116919a331cf200198f336630016cee3b11c2a88cced8fa409d88a594e3000356bd87ca43485f1925fc90da114a7d65208a76a852833b8b2b200033f6818230440034608c310868ad, 0x7957b5865dee4b3cad85bdb207d840724450002e05b364b640005de7a44f753babd5af944d82172043754bd87ccef456ea4219ab35505d59b5693339a2868c5c6bbfd14e70d5ba95b2118623ae7f0f31c33461f7702d9e25, 0x7283b076000cf38873b000cfb98b3b677cf199800609e55cb2dd2769e40005f3d2d4e9909eb06757ab5f2bd87ccef5d326673426c868add48431c6eac798085c86a9d54eff4539c7de175db00445075d189ab752b64230c4, 0x1024aaf2611830b2b9102ab4929d4bf180016c2ded90c124375210c71ac94f15cd64ecbaeb656a8599b3be76cf08ef8c080e337a33c000b60cba1b99a3e513a1e072e3000086ea4218e36d9480e32cf4764379107cb3c000, 0x8c8c5d4ad9286ed8eba284533cb048c475cfe1f7bcc7956c2ded90cf16e91df1886f0973619a3ec7ce275e8c43836e112f368b26a16770554cd4ad2eb4961111295001824233d0136085e53e6d4e20028815bbd7a2c7719, 0x188138a560d8239a331e7800177af472b68e94da6625aaf85b8c8cd294fef3600068c9517ad57b080005f3d2d4e9909e89b042c19d5ead7caf61f33bd720435d36a915ba90866acd5417402266734e18c838d77fa29ce1ab, 0x15ba90866acd54175db1d74cce68a1a3171aeff4539c356ea56c80408c311fc3ef70c64114229c133c94ad84b816cd8f1e2cd9c947de258d39e38c719b8f7868c722228e4adde68cc68a00072422983608e68cc7c6000046, 0x5ea0af0552dd696e91dcf28339b2f018022b4627900059b97d88d56a366773600068c057936213e7461a3de059ac332fd91aac88e790000ea79598c3452a00353b064c82f9e913d757ab5f289b042e4086ba6d52f61f33bd, 0x462ea56c9d752af41f7cf21e2cc20260a057ad2dd66cbdac5569b1aca747702a0a9e400166b0c6236931a51b36f9b00009b042f2886be677a2b75210c71a175db1ab7568c5d4ad93aea56d99437a0e41c3190b613d794254, 0x59ac3188da4bdd8d2fd1b763448943e04ca4829473019d4b4c005babdb7e58aad363594f36605414a39c92873f8be6752d3001a00fe1fc0019f6f75ba6159b00009b042f2886be677a2b75210c71a175db390d14e70d5bab, 0x4c82f9e913d757ab5f289b042e4086ba6d52f61f33bd15ba90866acd54175db1d74cce68a1a3171aeff4539c356ea56c80408c311e83f870c641e63ca450a56791e436382969eb49ea3c5fd55922198914000d14fbedd2d3, 0x5036ed8f5cd64ed0eeb67800177b53dc0e56c79ad9ff6997d721e40594d268df180016c04d8217941d4eb85dbbcc32f6de06719ada3f14bd9c75ada81e3571f3c000218e41a30fbb811a58f5bb29445096f1c9e400353b06, 0x76c75c258c47a01d5241974399e0156b413b203957187258d543af93739e0003d09cd5aec79b937200353acae457e2d251b373c60002d92c16c04d8217941d75385d7f050ddb1d70961186210dcef50a79678453c617af1d, 0x37381b056774535080309e8ce4449571fb84bc9409f39ca6e4000c47a1a9dfc3b67cce40156b413a65704f2ae3119c95392c6aa1d7c9b93720004d821794e4086ea77ccef456ea4218e18c805d7f0e34d5bab462ea56c943, 0x7386add5a31752b64a1bb63ae12de82667999e00282b0e982969eb400a00353be677a999e61b9b7491d2307600a014005b3d4eed8eb846188eaf56be677a8c44d90d15ba908638d356eb9d4bf8042e41c31904ccf31e523b, 0x74c8c44d90d15ba908638d042f95c8266d58eff4539c356ea5e96a9d54175fc3b67dee69c3190794b64a19d70968a002cf513d011fd55922198802800136085e539021ba9df33bd15ba9086386320e37453efd53aa82ebf8, 0x300f28000c2e32ea4006bed845adcd000d9d8253b1e29c342b951ab3737b91426d245949053019ceb4c0031a24595114000d9dc8935392c6a7f17cce63720018ab1ac066ac0000408c31353b067569909e8bed5af61f33bd, 0xbbcd6c44c4acf00035c44a894003460891120034609412800302be57de0035b8c27b0f9400076d69829ec000d9c8ecd5f2a7357bafc5e1bf48a09130d3ff94ad9a0a602a3999e2175294a0cbcac1aa1d7ccea7980035f6c2, 0xca57fd99b1232b70ac2548001b32c2584001b3b53262535522a40007299f4580b0001b39a30803ed0df56000d710de1b800d1820040000d71adf11622001b3b86f2a356f3391392c6b8b0fe1227df80db4b16128836d9b37, 0xb31ab2ef30c61b7befd548e340036eecedb9a9858609221c31e8041db1c498b603bd6c354be354b55238c71a4c4cd25ee2132a7cef2724101520006b8e49c90006ddbff940cab33625612e171a001b0b5f18ce300036ed48, 0xe635cb99800d6e03798800d6e0b397800d6e04396000d9db776870663657f8393ee11b0c5f6c57afc276d70a715a9b85f0ce1bc39def0f7b6f41d471179782778bdc07fc48eba12e26efde8bae00ab4f3c5b2a156e8d7e22, 0x602cce919fce758339d800e298379d000d9db736eed0d90f5f7f3d3d4efe7556b2dd7bb77d83f604b0db4b37bbcd6d5eafab55ce400605451ce0006bdd74a50d2f37001b309cf36001af8b5735001afb60f34001b437f3c9, 0xcfa273a0000d00650ca000d71b2e12f3f001a30188310007cf10e243e9cf8006dcdda0fda32b55e766b9e800b676eb951abe71ceefd635e45cf0006ddda1b3b643d7dfcf4f53bf97ebb2b61eebe7380ef59226b6beb2820a, 0x1b72ef6a7ddafaf2dbb7b340c79fbcae8547e7c8d025bd0f108b4e880035d48fe860031aea77f2fd48819494fd0332cbc2a347d79051e8388602cc6169d08006c229bd040068c0a2144006c22a2544006bd9792f000394, 0xe838879fb47e853e7a2a1edf1067a4740e8400061747e900038c8fa80bd1c003941f43e8006cc43c878006cedb9b0f53bb5c6a7f79f5deddafade8bb7e88d1fa151fe8a3437c743e8dd10006b91f9d1800346507cfa7cf45, 0x2100035d493926001ca1002000033e991e920018df42c637aaf130dbd6c558b654c0acd312bcae89cffa1000185adc40f44001b73676a77f2b630483fddafade8ec376afd5dbb1be7b7a2ef73e618c36fd6353fbd1179051, 0xe89cfc7a800db9b436eecec13b2355194d95b0debefe7a7a9ddaef5b65badfcf3c5b1bb79a3c5d64dd764f01df6a7f9bb1be7b77b9f30c61b3e6f7dfac6ac58ea1fdc073f53627cdf0402499081eb7fe4489d1ea001ca108, 0x68af2ba273fe84003401d53aa001a3bcae89cfe49800dbbb3b6e6d0e03bed4ff33dfcf4f53ec87afbaf76f3478bb2b61bb5d55ac9baf35d92edf9b737637cf3a16f5e936cab95351eb8c6f130dbd6c558b605ca8cd312bca, 0xd71b2e13c2700030b5b8981300035f6c231c6380064fbdcc9f2c6486d99bae574acc7d2dc930ae45d32e6367e9a0032164463dd3000642c8190800641c84d9721000cfac29a4dcc61400334669ccfd2c005d6bb0c77a5000, 0xdb9b77686cec1278b656c3d90f5f7f3d3d4eed5baf35d93c07556fbe6ec6d869d1bf17aeef4fb62a9a535e54df1d0b12b343e83eba6f43e9ecf48064ecaae49a8e560019572b6576d79540018ee9dd3c0036d13109fa7000, 0x1a145579051823958005c25e44b6cd73f063d080067d39c738006dd637b21baf359279598b5eb618c370a656001b7764375e6b95b2bb0c5a38518ab3bc07958006096377aeef315e8595312b34e9bd3d9ee4ecaac9f2b800, 0xa0ebc828f41c43cffa2a1edf1067a4740ea0003686ddd9db718dec86ebcd649efedd6f5de9ea77f2b6304bf55c878b7d83fddaf47656c376baab5965bd93c054ff373ab95b9eddee7d3e58630dc6a73ba1745df1d1ba18e0, 0xb2e78b99f3478af47656c376baab59375e6bb25dbf36e6f6ca49e56ea1895d49f4a0fd079ff511982729ac1932287a3c656001ae76609e3220033eb943222720289c00177b95b0dea20036e6ce07fbb5e8ea77ebcf79f4f9, 0x30baa754001bd47212421283c4b407ea800061124caa258848e4829d4c0067ed030520a00072842484800cfe2584b0007258d584f52001b77676dcda18277f3d3d4efd7643d77f23d572701df6a7f75ad8acdbb41fb1b, 0xe03bed4ff33dd7bb79a3c5d95b0ddaeaad64dd79aec9e6ec6d6c566cadcab7af55e45787a8756cac0018dc93c28c36f5e5762dd58006ce357cab049e2636e4b1ae2cea47f1869229f77ad35b16df1d37a9f54e9ec9f2cf55, 0xeab642e7f58001b3b61ea776bbd704bf57f2b90f1722bdd7e2f0a2824524fa8652c4b853aadc0414c05d49f45f590bab5233f50d7ab800d181bfab000b677018f755001b776e6ceda18277f3d3d4efd7643d77f23d5721e2, 0xca558d052279cfcec006ddc13b235565bc6b8b39da87245d377c74fea793993f3b000e4b14722bdd78514493667837ac800db9b3b61ea776bbd704bf57f2b90f16ed07f65eb37577258d4fe2f99cc99fac73dea17a3ab800, 0x1eab90f1701df6a7f9983fdd7bb5f5ecad86ed79df5ac6a7f17cce6e7600368722bf1609659b89cdd68006dddb9b43671abe558277f3d3d4efd7643d77f2b90f16ebddbcd35565b6ebcd58da21e77c8af75f84504896a2cb, 0xc51c89685eebf1785142cb926ea4fa20ac290d6919fb5a00036eeceda1b70d5f2acac3d704f01df6a7f99ec86ebcd58df59e7798f3474b63d73593e6eca591c9174fc91cec006dddb9b436772ac13bf9e9ea77ebb21ebbf9, 0xd55acb2db75e6bb279b83f637ca8d5f5718bcefaadc0eacb43ac5cfb61d6f7c4f2bbdcad65b5b57b68d68000d733ca79000185ae7ad75b001bd492366c879008388e40b01bad000d9dbd4d5f2ac13b0d8de66cc79db34392, 0xc4ad1fab800b8042db375ac87902e39076ce815a38fc3e924720000b21caedef3b001702e3b25b94cb9a15dbe560036eed0db9b3b8371ae59c0797e56c13bf9e9ea77ebb21ebbf91eab937da9fe67baf76f3478bb2b61bb5, 0xd5596ddbbd7e6dd579ddc0c4b90ad8597eacea4fa0c5eb95090ae77a6a2751f45143c2823c75d001ae7660a01400036eedcd9dceed8755c857035565bd8773ee8b66eae8177c4479e5d70000c2d73d5fab800b81d6b205c7, 0xe39d88006bed6fb0bb0761000308c809b122d9cc5426ec0002d9666cedd7aedf4f67b967af800da196eb9215a6b50b3bb27cabd7921f5e00199b3b6b2cb76cab933d42b9629e2c5ebc0036eecedb9b42d94935c878b76bd1, 0x7ebaab2db75e6aedf9b73707ec6f048f5cacb42d9572ebbd7fb1dcd64f762eb32e6856c168000d9db0d8f642b9f746ddb25ec2817b15b0df04147e763001ae47e0fc00042da33471f9cfa488fc000e50829050007cd79281, 0xd9bc01baa9f555cd7b1f64001b2e63f63001a31e375f001b0faeeca27dd740031b7afb6b8670d75075d0971aeba0035c6b7e51c68006ddd9db7368706e35cb380efb53fcbf99efe7a7a9f643d7dd7bb79a3c5d95b0ddabf9, 0x1b42d93d3d4efadfadc2e84cf27fe55bb0cf707b5237160bb4000d85af8616b7e5bcb4006b91e3d9c002d0eccb400075d661d9800764ebbd94afec8d1edd766f5d001af8baf65000c6fae95fd77d7f7f6c8d9fbef47bd7, 0x7aef4f53bb5e7d6cadbbf97ebaab5965b07fda1a1dd6678c0f10e0bed367da8ab258a0f6fd4271145c222cc63fa5f71564d669da0006c22fa5f40067c2e05c0000c2d6e22845000d180f41e800185da7b4800c438938cf69, 0x6800061086ed80033f88610c003686ced95b0f643d7dfcf4f53bb53f87f6fd76b001b3b686dddb9c07646aadf7cdd98be57df7bb29e4d114d7594c45c89728fc86b64111fb5000cfe1ac35800d007e4fc800dbbb43676c3, 0x7afbf9e9ea776bdacfee34edc003685b2cb64b540ef8e8d228881948cd4d7a076d001aea4548a001b776e6ceda1bec1fefe7a7a9f75eed7d60ab80ec8d55cdd98be5c4382fb4dbbed4cd31576b88bdb01a582ed40035b834, 0x1842584b000dbbb73686ced94cc5f2f2dd87b21ebefe7a7a9ddaf3eb6524ef05b7c15bec1feebddafac1573478add764eaa76fcdb80f37ecf732ec761ed5db67ff6ec5583d9a653edfda80033367993fb7800da1b2b61ec8, 0xd91b2b7df01d55cdd4feebddadd764f355a18281fbd3d4efac15733e5b6eb993d77f2b62d9493bc1acb9eb0cae49a7b476ae9ed0b2c89667bdc213e0fb0456d5dd9f5760036115b2b6001a3b5267b84712b0c68d83fb8000, 0xdfcf4f53eebddafac15733e5af5f9a3c5d95b0ddabf97ebaab5965bd92edf9b737ecf6ded95baae524d6c5e0e7ac3134f3e57770ba12f29ff66bb7031c1fda05a2bb001b423c09c3294d7b4000dbbb73676d0636cc5f2efe, 0x76baab9bf3eed524ef0311bdd7e98d122ca4ccfb4f716198d0fe445ee40036e6d0e03bf81a016b05dc4006b702c05800768c49da800730bdac558d653c0accfb4000db9b77686ce662c6d686c86ebcd5f2f01df6a7f0503f, 0xd4fbaf76beb055ccf96bd77f3aab5965beceaefb934656abcf9edc2ee6b606292dee95a8a32bb000a535ec67ee800365f73ee60001fb1b53f32bb9800da1b736eecee70c6f64375e6bc077da9fe67cb7656c37afbf9e9ea7, 0x57798b33676eedcfbb95b2b755ca49a6e42bbe29a8fa3292295d800db9cd54fec3636d195aaf3e7bdcd6c0c5eebdd2f0146221cc28b9f4eec0035f17eeea003676d0dbbb7198b1b5a1b21baf357cbc077da9fc140ff7f3d3, 0x797c25de95f17da9b61b8a477daa49ba94a506497d7e9402d3b5000d7528250000d844bc97800dbbb73676d05a0cc7053e5ecec6f7f6c8d95bef80bd3dd6f5dbaeaad860fd4fea7ddaedf9b735cb7ac9fcbb57d60ab99f2d, 0xeec0035f14c298000da0b480bddc006ddd9db409f3d7e1857f6d0bed4dc2787bdc00aea1096c5d86e29deef175c75f85bcbe23c370531bed56ca85598926ea5291951614f8da0b480bdd8006ceda0c6c9f3d7e1bcb762f0b, 0x428000616b7e2fc5c000c2d6fcbb97000b657abb4624ef00036eeceda04f9ebf0c2bfb685f6a6e13c3dee00575084b62ec3714ef778bae3afc2de5f11e1b82b31666ceddd9cd5b2a15661d4a5222065458777a5b4fa5594c, 0x7b812b8902a7b7c2383f675e47cd40ce2afd2810c0b4a9694edeb20c341aced406a16346bf00072834468800d9894d29800735ce188f6abdd8858d12266794bb5000d9d24da3bcae5dc5dcd5c2b6f428d9a14ef20035ea14, 0xdbbb4367331c1457c9f3d7e19b69d421217da9b84f0fd8bb0dc53bdde2ebb85bcb32a0ab88d7ec43da529777a7d5f8006dcda1b3998e0a2be4f9ebf0cdb4ea1090bed4dc2787ec5d86e29deef175dc2de5995bd2f4020ed8, 0xdb5c3386ba83ae84abf725d597a55d800d71adf92f25001b77676d0db8b4198e0a5764f9ebf0cdb457c5f6a6e13c3dee04a00bb1785f1177eea1091d7054f4386ec37cbd9d8df76ef1de6f05e9ed542add57eb302c6bf000, 0xd9886bbd000d9db77686dc6375fb7f6c8df7c05e9eeb7aedd75529fd4fcd7593f9e7ab6062dbaee9ce18892abdd6518d12266794bb500063657c9f3d7db5c3386ba83ae84b5657e0019fc0780f000cc56831b57657c9f3d7, 0xef80036eedcda1b3b7f3d3d4fb21ebeebddbcd1e2ecae7cfe5fab75d93c07556fbe6fcc39c311bdd7eb1a31a244be4fe65266682980e21b29da49544594e05ba04ff9d5ded3e6f84f800061747ef60037a9243e9d1fa3800, 0xe60ea418e76b3599adbf6dacf3fd34f7f001b3bb7392c1f8a8fe334bdf94d99f7e001b77676aab2982fb492aef822bbec453f866e5e77c001a00cd99b001afb61186efa003676d0ed382f10deebf4cd0fe62a88b9941a541, 0x7eafe5e7f347a3cf8153c5ef49f2dd535e64b63be77eeff1141a08a02c18ea0e349fe8d2dbf42edbdfc006b70c618c006cedbbb73686c87afbf9e9ea77f2fd5796ebddbcd1e2eaad64dd764bb7e6dc077df3707fb2b61de0, 0xd676a0350b1a3e00006d027cf5f866da7a01076c70977bb14afec3715c210c217b7485c006dddb9b3b683e55a182807be1bc17a7b5730618c6f7f6c8d95bef80bd3dd6f5dbaeaad860ff9ba9fd4fbb5dbf36d93cd7593ad, 0x94ebbc0621c17da52978132b42988dfa3f8be68df6a001b3b6e6a6a7dddc58f40a53e04006d0d9c1289f3d7e19b69e8712d8bc2de595f17da98153dbe12ef7843317cabc8f9a81a0f388caa17a5352c582534a56f59061a, 0x94ebbbc779926f2b8be62ccce6895676a14948da195957dfc006dcda1b77672d06638295d80f7c2f97b3b1bbc17a586730ed5dfcaf93ed862fb62bd7e13b69c56a6e17c3386bbd7b6f41d47117b80a9e5ef1e2475d09005, 0x36c6625dabb001af65dcbb001a00cc198001b41029bcaf5e0c00662b6fe080073568bdd55a773f00003676d0dbab430500f7c2f958d95f27db0c5f6c57afc276d38ad4dc2f8670d77aea388bdc054f2f789d7425c95df805, 0xdb9b43672d0637d9d98be5c14aec07be1ed5dff7f6c8d95bef80bd3dd6f5dbaeaa07fcdd4fea7ddaedf9b6c9e6bac9d6bcfe68f44153c5ef5e03bc49368ef2ba23c9e636f7b9d35f04c81397402551985a621c341afc1c47, 0x352b1c1f05b0c2ed41f000cffa01debab07c495f8b8c38c0f800680cfda073fbb938c64085b72086e65f883e7e62fc301627a6f889fbaf0860034d3aa778181183d10c0000616ccd34f84006b7d1af3c006bd274eb4006dd, 0x185ad0b1000d9da476c6ef75afc43002ac144fc0068c05a180006c2d7daf54a0c207c10c0067ed02dc5bcb9c320ee421b737120f84db726ec2a9ba9a9276725d415e2720f80067ed039fdb8b9c320dcdc489b04edc9bb0aa, 0xdf7c05baec979fbf1f3bd1e6fbfb75be1b6058163d17712ea5d55c0eb9d5963800b60581795bb63d73593b43bacea8005c76e2e24002f25e7891b8800e28d1d415c79cabc963800d9db2b10de668ea0ae3f3e5e539518000, 0xd7b1a56380033066710998001b73686ddd9c583556ef27fd8c8865b255a45eb93ed95b0c21baddf7c05baec979fbf1f3bd17c36c1e4f337ca58b3bd42460b1f9f1f4b8e8c0006dcda1b77676aad22f5c9f6cad8610dd6eef, 0x22881563baae93019f15c8a851a73b8e87c4001ca0e81d00032df4942b1d234800b60581939703dcebe1c0f87720f01de597c40033f83b0760035b83c07800365ccf7720035c8f81f00035ea948d8ebc006bd96aea800294, 0xcee3a39b0002c45be57030e4d79b46800d6e0c018000d845bcb78007282e05c00072828c518001852d65a80011c416034b50004fb656c3a2f3954146c001b38b0110cb64ab77bad7e3a479f198b67d56e0642eacc8b0b643, 0xdfdcd1e2ecad8610f9be4340b11f46e8d001b73686cec844fb6564340a5808865b255bbf7df01df8f479bec375afc748db0b80b1c503aae9301a5a8a3171be346f36b9ea3680a82bc145f98050d1a000610500a0002a1469, 0xda1b77675b07afaab7793edf7c05baec979fbf1e8efedd6518b065b254442363ad7cfa45f0af2b6770191755d1ba34006dcda1b77676427afaab48be175bbbc9f6fbe02dd764bcfdf8f9ed83d12c196c951108d8bc8a56a7, 0x7eadc4a6f5c0005b0b6e16e6c002d9dc0eac0e40003806c0e722038001a301c839001adc1c038001b73686ddd9d6c1ebeaadde4fb7df016ebb25e7efc7a3bfb759462c196c951108d9a3712769e83090b616dc2da34006dc, 0xb60581683d76ebaa89f6c9e6b96f77badd23bfb656fbe02f3f7e3f1db0f8775ec353fa9f9a3d17ce10de293fec651895110b2eb6062a307c51b346838072bcb9b75ced5325180005e414710bfb169da8006c2eb9d70006a7, 0xcbebd7c2195a7d52fc2f40028a07bbe21460000610140280036715f17da9a9f54b42f388d99b4c43e14006cea14c471a1fc5f346fc2000d6e30b5af7f001ae010e8d001a303a875001adc613d47c40036eeceda1b718dabb, 0xa2e7d08a5c7c30f27b0a30001ae47df84001b436eece636aeed82d0461c31f137fd8fc343ae8de1657c9f3e5c14f2de6ec317dc276d77fc67de373ef14a7a9b87bdb7a0ea1ee34777e0a81ff123ae8480284abc0f45d730c, 0x460b42d9d62c100015de092c581800606c1181d982bb001b77676d0db8b418dabb2c16c11834568de1312de90ea789ebb75d544fb64f35ddfa449fbb2dfdbef80bcf7c3b0f75a9fdf8b9421d975b0317aadc058ec88a5e43, 0xdba8c3036aacb6f5c9f2d027f95895219c1078b48be109add764bcfd4fbfb7df01df9cd1e2bb2d8610d4feebea2d16f0625619cc2f59f462ac591c517abababa8800d7c8e11c000cfa5a98aca7ca88e11c000d1813426800, 0xbd1779865ed62acef01f51001b436eece46181b041e27afaab48be109a4f9baec9765b0c21efedd6b42f0625f0ac33985debf0ea4fa08aefb45e1694bf0c0035c6cb85b0b40030eb616f5a6e1f64ad3ef1785001b73686ce, 0xbc1895861f4bd777a8bb1529633175601ee722a8e2ad34464697aad001b77676d0db88c303162cef509eb93ee03bedbaf35637e0249de479373196b4467b75b2cb27f0c0036eeceda1b71eb93ee03bedbaa305a1d47c3780, 0xd55c077e73478ba45d96c3087bae8bc8a5d46468e55d345e1c006ddd9db436e7512c4f5c9f701df6a7d686aa27edd764bcfdf9a45f0e0809bbbd8defedd6b62cba30c0c78b53f3478aecb6184375afc79adbd64ac9310786, 0xd9db436e2adea2589eb93ee03bed4fad0d544fdbaec979fbf348be1c1013777b1bdfdbad6c597461818f13b2d8610dd6bf1bc1895865ebbbcc57c2601f0e6d0f4d96a38babc4000db9b3b686dd7ae4f9baec979fa9f7f6fb, 0xc10789ebeaad22f842693e6ebb25d96c3087bede7f01df8a7f7f6eb5a04ff77e5be6ac6d6c597ea258956f8868ed16ef30c61b7db0af223fb6fe8d3491a1d32467611e5cc77c5664ecab4006b91e43c8006ba919230006dd, 0xec5dbc4f8a0006418e96b847e24006d0dbbb3b6e3d7d55a45f093edfdbad6c5b309a315baec9765b0c21f35460b42f06256197aeef3155a5e128e2c729745cfa1e9e61804b17880016c2ded90ea2003686ddd9db7118606, 0xdbbb39ebeaad22f849f6fedd6b62d984d6ebb25d96c30868c16831bf10d1da2dc7bd1778b130c596aef3bdedbed46aa131a3fbd630af8cf100018ab1db617bb1778b618d6ef05ec671e30006b7d7db0bc578b0003084d924, 0xe03bedbaa305a1782f6f8062b7a301b3bf10001182d068d7a2ef34761978304000db9b77686ce7ae4fb7db75d93aa9e7f01df8a7f48be15a04ff77a30c0cc6f0404d3c4ab7a8f88b2fcefac542cee58b951abbdaab4006d0, 0xdfdbaf80efb636d1bc02f3b8545cf9f88001b73686ddd9cab5eb93edfdbadbaec9d54ecb61e917c3b6380efbe6a8c3032d0c11e2186730bd77798ab37f00bcd5ae04ee678bc6d17c1000361116f1a0036eeceda1b71eb93e, 0xcef50bc45de6197b58adffbc010f9f5e475bbbf7dbcfe03bf1f3efedd7b61f8e5b6376c2dedc2648bcbb1786df187adf8f21c8d2b7a922a0f1fb29acb168cce8d5a7f1c6ebc30006358c391311c6be38006dcda1b776713e, 0xddef9de8e91765b0c21a9fdd6f856813fcb7cd518606c10f94b11e2cef50bc45dee7cc32f05f6f0dc51412f29ca864954a7e9399683d5b596ab4006dcda1b7767230c10589683d76ebaab48be127db25d96c355b819f29e2, 0x424f43893dbe16f35e5e8d7c48c1683e5ac59e2dd6780001342560ac100036eece460b41ebb75d544fb64e9179ef855684d09958b9e2ad0003082604c001b73686ddd9cab5eb93e6ebb25e7ea7dfdbef55701df9cd1e2bad, 0x27de19ebf8800030b5bb78f0c0004de5a042f51c810d2be4f83085d7f0e99833d0d52ecb4abcdec4de1bc000764f2dcab8a72c585c690c21a26f42b83d248cdbc15f17cf49d40da6f0003686dd55adff6395fe184fb6d3a8, 0xe24b43042d32c59dea178fe16f3778a1275cf2f86f90bc1799865de68de101cf55b8f746dddc8b9eea5303278ab76c4e3420e27bbc8f90001ae21e79100030838871001b3130260001c51a3f88b8fe4000751b85e23c7800, 0x2c59dea1276083b6385bcdde20fde8bcbe1ac6fc7f90477c7ee0039eab73e2aa61f20003662614c20036668ce3fc7c006d0dbbb3b6e31b46181956b7fd8f9e38615f17da989f709e1fb69ee005d1af8b61ba83afdfdedbd0, 0xc86d1db2e1ff240006106e0dc003686ddc85c31bfec727db69e8041db1c2de6bcb4be98721e206cad1f0ff92001b436eece46181956f0c6ffb1caf8bed4c4fb84f0fdb4f7002e8d7c5b0dd41d7efef6de87125a18233c2d3, 0x1ae365c26f2a00303162cef509bfec72bfc309f6da75084bc931ec40c91b3e1fe4b77b93b0df2400061727e4e0036eececef509e6b474a7799d4c528324bca5114e39e50005cff25e4c006d06ffb1f85f928abd5837620, 0xd9db4156f0cd1af89bfec7e168c3036784ec4fb6d3d0e25c34af8bed4dc2787bdc00bb0dd41d7efef6d686085a658b3bd42083b60f14e1f20861e6ef107ef478fa12636e6bca792b9ec7b1006ef2b0e88d792001ae21d43a]
private def sub_c_0_2 : List Nat := [0x3afdfdedbd0e24b43046785a658b3bd42b89c2d3b70d083b60f14e1f20861e6ef107ef478fa1275db9ddfbcb637c957a5debc9e5283b0c61a4b4cc9b4bed856abd2a480a5899794001b0b5f6bd2644c80068ce3be50006dd, 0xcf0b4fc95bf0ddc2f03276e1a58b3bd42083b60f14e1f20861e6ef107ef478fa12637e52f061f618d9da843ac2b8d0fca6b5f339bca000da1b3b6ef92b7e8c3032ade18dff6395f17da989f709e1fb69ee005d1af8b61ba8, 0xf2400193b6ccb1e5c00162cef50b84ec36cebfee65126841c4dd91bbade45939c323f37fcb000d7b37e6f800d7c46c8d800dbbb43672ade18dff6395f17da989f709e1fb69ee005d1af8b61ba83afdfd183db7a1c4968608, 0xcf1c31bfec72be2fb5313ee13c3f6d3dc00ba35f16c375075fbfa307b6f43892d0c10b4f03162cef50820ed83c49da70f90431c2de6ef107ef478ff93f2484b73bbff28d1ef05e6c3ec32f5b1562d8059a796b94d0bcbe4f, 0xcb283838800da1b77672ade18dff6393edb4f4020ed87c457c5f6a6e13c3dee00546181b3c1e275075d68712c11a353b4e1f2086361f7f7b6b4cb1677a85c2de6ef107ef4786b1be3fe4fc931ee3e0036eed0d9cc6d56f0d, 0xc401076c248e16f3778a1275c0fde8ee777ef2f86de0bcd87d863a94a4bfeef437f026d48a2a1e7f36dcd11aa25e40006bd9b736c006cc490920006ce2c4dff6395fe184fb6d3a8425c9649de473573038b3d65ad13c8e55, 0xb8233c2d32c59dea171fb616f6e132464be2310071c3fe41b2e430e2003686ddd9cc6f8fdbdcf16c192a30c0cab5bfec7e1857c5f6a627dc2787eda7b801746be2d86ea0ebf7f7b6f43892d0c10b4cb1677a8570bc4324, 0x731746e670c7c4dff63f123aad134693e55b8df1f26e5a0f6d0730351f3933c000d7c50d68000d18179568006cad9f21a30001b398dad046181956f0c7c4dff63f0dd1a57c9f6c317dc276d77fd4dc3dedbd0750f73891d7, 0x1ae4648c9001e0b21663f2d9a2f139261ad271a798001b38ea9e22be4fb61bd7e13b6b863db7a1c49722d6a15e58006be21e43c006cc465e50006b7081e480068cd33e40000c211dc7c006ddd9d87d8de20927cd5cd375, 0x6bd721a8e03c7cc5ba7f4dcf00036eece6376c2def514619e192642e3f87c38c93795d139ab9a6ebe41cc7827c4dff63ed8d120ffc915f27de5370bcb79af476190fe12b421bee74c0effcc5c28abde4d9f4019285202799, 0x1a335b824048001cc375080091e93a80ba090005eabc4c358df2d927d9b12deb62ac5b2a605669e68005e261ac6dcd738e5ac5bb35ebf320018ddbd46190ba8db0cf0c93ccdeae616caf0b317346af91609c58e4ba9635, 0x4a5304c1800d8460cc1800d9db776e31bea36f6d8071c859e192b66c87c7d925eaf33e0bcd7356ebe41cc3e26ffb1f6c689f2457c126e14c2f3487ee7c44effb3767bd2f2b8b840f30100006ce79770a2af40808850d9840, 0xf20e61f137fd8fb601ff122be4fbca3d1d8643f84ad060144a60800d9db758df51b7b6c192de261a101a4634725db1a7b66648d26f579ae6add7c83e26ffb1f6c6892be09370a61796f3487e22ecd7a5e5744e4b0b70d183, 0x2bfd7f7f6c8df7c075529fd64ee41e9ae001ae2231cb001b3b70ed83960f4d73b935c003675b086f0c8f3de30017a6f1b2798200367040637d46dedb064b8caf130d690e4b1a7223076fe60c93f357a599183001b779ab75, 0x3546a8006b7d7da30616ab88c003676dd753a4524192796f3627252324003676dcdbbb418ddb030788249dbdc3ec8ef4b31bc0c33a8deb62d95d8af85c4aea79f87162222ae674f67a5f596e4ecab09e60914bc66b8e59d0, 0xdbbb4367183c40c6fa8dbdb601c649e25c3eea591f3fbd378198b0cf0b7ad8ab16ca8cd0d7634c60c24fe5c222978cc96d8d14fcc20c467ae6a9ea93e7c3a9fa092ddd6c1dfaaf9a3d3a0f381687a648006cc185b0b5f6bd, 0x5ceb4d96bd5ced886f266665175b2c9ee606a3d93ce489e861ea800d9db87ca33d4a59572cc4e41ca3d0c4f77aa00367709d87a9b6c5ccc418970fb3d4a46d191affcab7a68924837646e9f4db2fa452ca4c154d37cd7000, 0x6a2c0d47e349c896bb62188b71650a2508082c6962a6a5334ca2c5b001af669cd30019fa2dc5b001c2761affa246ec8dcdba3c0036eece79af2f2ab284c625bc1457429d02024c10019fa2bc57001b75e6bcb0e2c6d98a48, 0xb7a103c93cb79bc45dfea6e1eeb8d7725688f56f130dbbdd9b057677941c73b621c3b83f331b39827ba8f63e8b6c0d47a4632a8fe727798088616f0b1a57448de4c1001b311fa3f001b77676dc36778986e8979af2f6c1ee, 0xd20dc1f509b21a42dc2b86636db04bec60d257c9f1250c2175db38d3ae84908c3c878003676dddb8c6ed8751307880c939ab99cd5babe2f21b61cc712e19a374483ff28f45bfec72bfb0c8793ee13dfd682ad7b7b861b824, 0x7b6b438677f2be43f6183f7a2f35e5824d1ae6ae6183c401018df51b7b6c038c3735cf2b92b447ab78986ddeecdd9f9960a982cf72ae59878d4724b92c16cd0f4c5b48c656474041c409000394cfa38871000185a91c8b81, 0x5a1b0c1ff947a2f2ed8324735e09e50400e39db10e66367de50a2e428a3256f4049a62c7a02a1a5664800183c40091d4f44c4a090006cedbbb70c9735f21b61babe2f29b85cc792d4cdff6393ee13c3dd7689e24ab788bbf, 0xe25a24af93e55af2de690fefeb41eda6032494a28c204304689a1529c61000067c2a4548006c22684d0006ddd9db718d983b7a091b3e1f927cd7c83757c5a25cc7926ffb1c9f709e24ab788bbfdb1b84af90fe2ef35303db, 0x16cadfb240800018df51b7b6c0c18246cec9322040bd5cc2d95e1662e6b911abc12e4ba9635c58c35af5eb62dd37a7e3e65cd46eb024001b74121836376f5b3e44e3f87c20751926f2ba27356ebe41cc70c7c4dff63ed8, 0x81c3755691355a9deb93edfdbef80b75d93bf39a3c575bbbdf3ecad8610f75f517c2b614ff377e3cc72d871662c97a61e25c987fc03cae890f8cc1f48b57910ca3f9c39589a74954460e95992001b08aa983001af661134, 0x48c6fa8992bc419186dbd6cf6c1e4840e1baab489aad4ef5c9f6fedf7c05baec9df9cd1e2ecad8610f9be44c3fc7d02f80e89779904473307d230462c1e958d7000d1819032000db9b43676dd048f258ddb0b7ac93c1367, 0xda1b736eeced55a45eb93ed95b0c21f01df7cddbaf80e88f572161a6907d1c9445edcf88006dcda1b3b6eeaad226ab53bd727dbfb7df016ebb277e73478bb2b61843e6fc7d02c473307d230462c1e959ea800db9b43676dd, 0x87c077df37637896f4ba93e9d9999445bd716d8ae05ca8cd0d70006376c2de82479210386f5164864af130d0c86b9b334f7c5896f4f66bbd7ae2db15c0b9519a192000c59b4b37b67702e3dec64b72adeb2e68576e2d800, 0xb7a091e4840e1baab48bd727db2b61843e03bef9bb75ea2c95b35e2c86c343234f690e4b1a60c3fa6bbc03cae8977a22c2decddf7995edc4c198f444935c003401e83d00035b8660cc003686dcdbbb3b556917ae4fb656c3, 0xd22f5c9f6cad8610cfe392c687f660800d1819c33800dbbb3ba26aad22f5c9f6cad8610d9d866ca78b9f11fd3f8e4a2d800da1b736eeced55a45eb93ed95b0c21f01df7cde22c493e87a310be2001b436e6ddd9c6498ddb0, 0xc43790ca9e888116c006ceb7b6c1993234efe0b1f3273c4b91975d69c2755f1000cff9f431062001b3b686dcdbbd1386b757ae4fb80efbf01aab9becabbdd9998f32bc41922de040cf30622c497c47b329867001b77676aa, 0xca67f71820a886788f1abb0ce003686dcdbbb3ba270d6eaf5c9f701df7e0355691d95b0c2187162acec33603ca716e1e9e23c6aee2d800db9b43676ddd55a44d56a77ae4fb7f6fbe02dd764efce68f17656c3086660fa45a, 0x577824f19920019ff3e8650ca0036e6d0dbbb38d702479264ae631bb616f42070dd54eb777bd727dbef80e91354dd764efc7cef47656c3087bfb75f517c2b639bf310e2d1033b0c61b78b1ab310c4f8af6b1567619a2de03, 0x793c35ebb75d544fb48efed95bef80eeb355b0f9b8430806b833e25c3eea4fa323bd378198b0cf0a18ef5dde62ac5b2a3340ca64a20cc1c61df616978e830aa8bbe2048003613e27c400353bf528a518a46097c4003671e2, 0x53fbb753f35d9396dd6e91d6410de8be77f2ad79eaf3ee6b6062867e54c451442ac698c0794c1df09e143cfb0ce000611ae854000926f58086b8006c364a102ea78d64945fc12e40ce0036e6ddda1b398ddbdb601c7a8824, 0xc6ed8331c136f592824793ca8d5ef5eb316ee6ad8e7bd42f445b000f2597327bad98fa5e6eca591c9174fc9116c006ddd9db436e31bb60cc4125bd0e3781865debd75f99befed91b2b7df01dd6f4debb75d55b0c1ff37, 0xdf7c0775bd37aedd7556c307fcdd4feedd4fcd764badd23ac821f347a2f9dfcbc54eeb922d840984b62e6b2e64f956eb666ceccf5d49f4cb10f9a045b001b736eece7afa9dfceaad23b0c21eed07fcf79f43e0a00c6cd4c2, 0xc12ccaf030cbbd5fb646cad55b0cc969108619c006ce6376c1988676658262d95fe0e4fb846c317db15ebf09db4e2b5370ce1ef6de83a87b9c48eb8055c8b4c33800dbbb73676d06376c198b32c136f5928240e3bfb646ca, 0xda019d8ddb0662090389e23cf98aca2bbc127ce2d95f27db0c5f6c57afc276d6a6e17c3386bbde1ef6de83a8796919ee7123af13c02af2e2e8ee8745b001b77676c8d95aab61992d2210e2d800dbbb398ddb0662090339e2, 0xb60cc4125bd0e257f8393ee115fb618bed8af5f84eda715a9b85f0ce1aef787bdb7a0ea378bdc07e107891d7424f4402ed85ce92169b24985e213b624b8538649927c440033e12724e003673cbcc513f9723bb7f308006ce, 0x1e00036eed0d9db701231bb7b6c038b310cf16f116fed91b2b7df01dd6f4debb75d55b0c1ff3753fe0376ea7d93a4759043e7cf45fcc3e0a20c73c744b353e4205e818a9e2156f81e419c006b70279e0006ceda116c33b1b, 0xda1b736eece049b2355691d95b0c21b75e03befc073e0cec6ed8332c1478edeb2407fbf9e9ea7dd7bb5f5f350e23c22d840b98f2ba2328689dce04655cb22d19e621c440036eeced91aab48ecad8610c7242a8b6001ca0f0, 0xe31da9be37991370800d7241883000da1b77676dc049b2355691d95b0c21b75e03befc073e0cec6ed8332c1478edeb2407fbf9e9ea7dd7bb5f5f35e6e1c649bcae88f27b9c3eb99d9d943448119572c8b467988746800, 0x8619d8ddb0665828f1dbd648f5f7f3d3d4efe5d6efb07fbaf76be77d6f475965b6ebb2780a9fe6e09038f80e7d88b7c68d6e21031261e793bd540b206ccd94834329f391018a72b3561c62836dc301b11000529aeb70ee1, 0x1b436eecedb8c6ed8332c45781866cad91aab48ec308619f051e37afbf9e9ea77f3acb80efb53fbac125bd0e210188e13e7a31615767bd6c559be04dce00033824bbd7ad8ab37c09a34006ddd9db436e6cad91aab48ec3, 0x75bbec1feebddaf9df5b75e6bc04122f2eb9887b98b4ea0003686ddd9db718ddb066588af030cd1bd9f73ecad91aab48ec308619f051e37afbf9e9ea77f3ac9baf35e03bed4feeb048ad79eaf3ee6b6062f8dee945ca36e7, 0x665b2b55691d8610c33e0a3c609373f3ec457818668decf22ba85177c5a9f76f3478afe77d83f7d7acb2df35e02a7c38bfaee9cc431ad8b340c45a43dc4383cce1ce8c13890ef59001b736eeceda1b21ebefe7a7a9dfceaa, 0x7c5d6462d9a0622d33b61ac1f9986ff7311418c0b082c69d0a7fc473f38880067f104208006ddd9db2355691d95b0c21c3d7fe7f48be34ee60033e68022e45c0067d72837c6f800db9b3b686dddfcf4f75ec86eaf5d8ddb0, 0xa20c6cd6e7001b716c0c5b750ab46800dbbb43676dcd90f5f7f3d3d4efe7553addf60ff75eed7cefaf48ecad8610f5965b6ebb279af0153fcdc338246376f6d8071664c93051e3c457818668decec8321ee7e7d22ba8517, 0xe38857959a0630fba1766eb3de1f38000ce092f05ed62acef29e05667d64006dcdbbb3b68676ccd88b643d7dfcf4f53bf9d54eb77d83fdd7bb5f3eb2cb6dd764f35e02a7f9b867048c6d8660fedd11431816e853ffa1000, 0xddbc077da9f07e19c12071637a379eee7e7d021f3f507ce0036eedcd9db437d83fdfcf4f53eebddafaf80a9f637d405a59aea00036e6ddd9db418defbdfdbaf80a9fd91aab593d77a7a9dfc824e7b889d683fddaf9f9b867, 0x49cf71103fddafade8e91d95b0c21867b61887a1759ecc9def20f5361d0800067ef1d67ac800d7bae76669bd360036e2d818b6ebba3c9dea442ace62ee60036e6ddda1b3b116c87afbf9e9ea77f3aab48ecad8610f596eb, 0x1b77676d0db8f9fa1750637bef7f6ebe02a7f646aad64f5de9ea77f20939ee22d23b2b618430ce1c6ef609e797a08830d7fd7eb1af5c7947f68ff431a1de4006dcdbbb3b6831bdf7bfb75f0153fb23556b27aef4f53bf9, 0xef2c33985deecd828ca9b028d29fa009cee818f99f3288bdf3bf14600051888529f04271e4946001b736eeceda0f9fa1750637bef7f6ebe02a7f646aad64f5de9ea77f20939ee220ce1c7bcf66ef1783acbcab28ff888779, 0xd55a47656c3087ac9baf35dd7bb780efb53e0fc338240e2c6df3f73e7bb9ca373e28c003676dddb9b41f3e22dfcf4f53ec87afbaf76f3478afe77d83f7d7c0755691d37b2b61843d6596dbaf3553fcdc33824637cf7a1750, 0xda1b7367067048c6ed8071dfdb23656fbe03bade9bd7d55b0c1ff3753fbb753e91d6410de8beb7f3888a3767e78b62b173ddce9df9f43ebbd7a07af4261a6c2f7b16c077fd9a146001b736eed0d9d88b643d7dfcf4f53bf9, 0xda00918d9462be4f9ebf0cdb4ea1091d7e1b0dcf9d94b8550b3bf0977bb1761b8ade22fb5370f75d884da3d0083b60cd3dc00bc2de5d7e0cf6c0388c7323d9c5944ebbc8ed865bab31d494be65a7af9c0039418e31c006dd, 0x255663bb4e1ecdca9e61b97ce001ff12fae89b893cc8e840035ecc89900036eeceda1c25deec5d86e2b78ea6e1ef5f866da750849d71b47a00fde8bdce2303a020cb2206bccad2d838b9b1153ed360035f115c44003676dc, 0x77bb14afec3715bc45f6a6e1ef5f866da750849d73d0083b61ee005e17c45df9d7e240fde5bdbe1a092bf708e0e19d8ddbdb601c61b9f3335886ca624b846d2a16777cfa6c58f40a551386599547f1469b036c84a87a1145, 0x27cf5f866da7a1c49f3851afdda4f995f75075c5f6a6e13c3dee005e11d0a7121777bb1761b8ade2849d703f7a3c2de5b1bb7b6c1732deef1d6685ba96197799061a37867e95f50001a300af42001b77676dcda05189f709, 0xea141fbb1b135f827a8000d9db40339460484f9ebf0cdb4f43893e70a35fbb49f32beea0eb8bed4dc2787bdc00bc23a14e242eef762ec3715bc5093ae083c2de5d07b314a5cd73832bc415dcc8221dd8006d0d9c19ca3024, 0xe12ef762ec3715bc787a1275cf401fbd1e27c2de5f110cec6ed8609bbd7a08830c7f5d65cd2e6b74c36fd5efa91d64006ddda1b3812146afcf9fb49f327cf5f866da7a1c482895f17da9b84f0f7b801762f0be22efdd41d7, 0xd8bb0dc56f1e1eea1093ae7b80141fbd13afc3433b1bb7b6c038c04eb3d999060aef0ea70d1daa1634c2ac06eb20033f8550aa0035c8d31a60036eed0d9c518af93e7afc336d3a83afc34388bed4dd40584040495f9f3f69, 0x3afc4b85bcbe23c341257ee11c1c33b1bb601c5f3851ed3d08f9ce242fd43ac8c9323d9e83d8ec1377af412a619061cd5ba61b7eaf7d487ce003686ce28c57c5f6a6ea02c01257e7cfda4f993e7afc336d3d0e2414784bbd, 0x7afc336d3d0083b60afba8e26848ebec5e16f2f86dbd0e35202039a477062a4000d9db778bbca3352eaa4000d9891d23800dbbb43676dc28c4fb84bbdd8a57f61b8ade22fb5370f7afc336d3a8424eb9ee0057a00fde8f13, 0xe1857f6d0bed4dc3dee005750848ebbd0e24f6f86ec5e17b0dc5024afdc1c38dde6197826154828bd40884e1eb3892e149324f308006ce3e6bca83f59001b0896750001b418ddb07cecc812146afd779865e027dc25dea47, 0x3b586bbc800da0f5f866da75084b84bbdb61886ca769a9094a1bf40d37a6c006dcd9d6f6d8404163d02a41f35e5d661bade75342f0d1bb33f4afbb000c43da52944ea90003676d028c4fb84bbd6376c1f3a47b7ac91993d7, 0x2be4fabf6c317db15ebf09db4e2b5370be19c35def0f7b6f41d4711de2f2dee03fe2475d093bf7a2015d73e7664c9123e0a985d9d9061ec87dd8d869bef2c017fade1a7910ed05580c2c7a05290ce003671f35e50de85ba9, 0xef2003bb3a174200365ba17420036f03feec002bf69bd36003676a6d36002bf57e000f9e610beafc003644c200057f643e7001c139aade0008b0a3146001bd0fa146001b4b988b1001b3b686dddb81c58ddb0b7a09033946, 0xb779a331f98001e0222f94001e021f792001a6fbe780001b775577c001b8f6c69bef9e034d800d9c727c0000da0fcfbe000d9ceb74d8007420a014000cff9f414028001a6dd0ed77420036bf7cdae0037a779ef800361121, 0xdb832064000d72320640001b232078d971900036f79df3a0036e0b3f3a0036e767ece0037679cf380036e0c8f38003cda1e43c003cd6eef36003766eeddc003766ec001dd9e8f9a001b7630460001df0cd99b001df3be000, 0x7cfe83d0000184a4fd0000dcdb980078088f11c006dc1d23a40022ce83d04006e4e93d0400704e6dcd8006d1e83b4c006d1da7b44006ecf3fe7c006dc18be7c00776ec7e78006d6dab45c78800eec32064000dd832064000, 0xf4be9bd2800985c1fd3000ef996fd2800743e93d2000f47e93d2000e040e3d2000f45e8c0077cf45e88006e9f45e88006d0d65e88007a0f43e8400780a03e84007a0f43e8000704f43e84006d2d93e84006e6f41e80004c2, 0x1b38f17a8001df0ca7a7001c356f621c4851858828ed219f8a5940e2c6fc9766bc0c3031e0bf29e60fc99b8c02810f408f39d9fce8c81e3e7bcfed3e6d1d6347411d311fd0fa4f4d2a79b000f4be9bd3000ef8893d3000, 0x16539b7a8221c37d3ade051da71087196529fd4faac15d9bd5dff0ca92bd67ad001b762f7ac001b912524a001b762d7ab0008b1d09b0f540039931662bd9968ddef5200371cb29640035ecb296400371ee3001df371ee3, 0xf660037a1e3f66001997b0f63ec8006b8d9708fd8800d7db08bb7b0001b7bd6fad001c094ffad001da712067e2965310871e1a2c4a3736f4feb7d7741f5feafb35e061818f05f948c066f9b00014087a3afaf001b93a07ae, 0x13bedfcfd29f70001d08b2f6e0037209d13a001fc145f6c003db3f87f00036dbf87f0003733f87f00036a3f5f6c000a3071865d056f7ad0cec6fd8c22ecfb4dfd48af3e283da52af6a001d08b4f680036ac8a914001167b3, 0xf25d07b360a1e3b4e0c8a0811edc647bb001ee7dd7ba001bb16c7ba001ee7dd7b9001b7b897ba001b53dcfb9001b59fcfb9000b7bd6e21c4851bb4867e2965038b1bf657830530cf6777a19741f6bed878ed3832282043fb, 0xc4851bb4867e2965038b1bf716ebd4fbaf77ec7daf664efe4b018f5f54cd2fffb5001b487a8f5001e6d3ba77001b493ba77000c6d6f071f6358bdaf67f4efea0c7aef6a0016f7adc43890a37690cfc52ca071637ed888432, 0xd8657f647be001b9529fbd001da712067e296531087163651bd6adef6bea3dc432f25d07b3331f763c7de6d3f3f065fd8a0f6a003777bcf78003bb597f78003776ee001e8f6f2abf76003dcfb8f70001fc2e4f700016f621, 0x77fefc0069bf7fa6c007a0f89f10007c3f89f10003e7984017e2000f87f0c006d9f85f0c006d07afc276d70c7a6f7356fc200030b56ead001f03e0fc1000f9cebfc1001effe0000db7effdf800dcdeffdf800f7cedbdf800, 0xbdec3584e0bf9600328653669f2800624b28c6d93fc7f91763e4800bacd09b6867baff2000769c481c733676cc5ea193e5567b963e332b28de4be38006ff0f3e3000f7e6bfe2800f7fefc006e8f7fefc0069bf7fefc0057e, 0x8a4003707a2f4400366254f440036fbda7b4003d13da7b4002bf3da7b4002613da7b40036fedf001b390520a001ee580b01000fe180b01000c35a8e0bf9e0036720ef9c003dcfcdf9a001fc303f9a002dedca687f3000312, 0xc88c7d855fafa8003d293726e0033e13726e003c044d89a003d1ede58bf4c007a307a0f4006eefa5f4800776b3ff480031b0ced0eeb7cedc4f6bd17c18a5f43e8cf79ee00379cf79ee00370218fa2003d2a8ffa00034dc52, 0xf287e623e4d31ccf44588cc7622c006b71182300067f11622c0031bf5ab7beaf4ffb5937ed800facdafec7d9fb4003bb3b9fb2003827d7fb00035f18dfae0036f7d6fac003812c4fac0036aed6a4ff540062ac94cf6e6367, 0x26e5c04588cf62c300e5e0fabd99995064ef95845800da595b2b000e04aa283000da40700e000d6e0700e000f4023046000f0141846000c43890a37cabde82980b5ded219f8a60bbbdd9af060afa8cd31735c1157b1907db, 0x242dd1b9b85088495e985b0c2ed42d800cfe16cae8d86dc16c002bbcee23000067e2822ef4de2eccc36ef08b001887127a9f95f2eddf690cfc52ca071637f31a1dd6f9bf3be7def674c05054f7f5ab7bdd7d207bf4e13c4d, 0x6ec2aa1e3be73edd75513ed4e5a915e8904efe5f6026353ba9642c560ec102deff53f67e67ad818a5c633cc71642ac0067cd01a073f39372edd09036f7e2719fa3a3d1216c85b72136269c037e15616c0067ed02e51c5386, 0x1642c8000c2d2c4f81389b21aee854ea3d4e371f61202420034790c216f6de9ea77f2e95c2ec17783601fea27a22a9496aa750694900006e0f677d292718e106c000184c6db66a4722e074837070cfa84d90d216fa1c2990, 0x6e0fab2e09b21a42dc28abd2c4fb600b27a82a42f22b731a68c7b76164000613707d59704d90d216e1455e9627c09d8db6cd1fa8dba8d976fa9c9d98f2d4e70133f97d8dd9643047b2faf7fac553f67e67ad818a5c633cc7, 0x27c42f60385164574e36a96ddaa1cae9716400086a2bd52e81bb1906dc000613707d45774b13e1364372e3d4717a3f51ac8154371dd9c60003084d90dcb8f2f43395d53a4dea15d000dc1f50ab2422c9e5bcd72a2c8000c2, 0x6e4003df5146e40033e68021c438003f8282dbc0067c282504007b96dcdb8003f85fadb8006cec64718007c9ed389310871637956eb33da85962e608cf8cc90a37b32bbe48ae8005282c8ae8001842adb83ea1379734b10d, 0x11819f8a5940e2c6ee6367648c7f0c64438cdb9b9fb12205c1c0427f5ae101e7d96e60038103c0780036aed6a4ae10004c26fce000031b2be4f9ebedae19c35d41d7424dd1bf000d710d1ba0006deb78873726e600373372, 0x1e6b793970018871233da84233e77cd0ced0fb4f140e2c6ca32def67e4a1974fecd7818660b6a2736f7f9467422b253343a78b98ab02faae4c007b9604c08006ec604c080022c3a674c0067d3a674c0068039a73400542, 0x1ba292d25001bba92d25001ba692d25001b4369734a4a001cb9eb3d6001fc1eb3d600365eb83d67ac006cb185add14a29001e9493cf7001b921a434001b96a4434001b91dd3ba001b95233ba001ee5d1ba3000e5d7aba3, 0xb74c6ed9fcc0ced0caefcef9bda712714b2988438d42118dcdc9ee27b5e89d1fc1f88eebe84e48693dfd72293d75234bfc5f3b010f5800db7a5f4b800dbb55f4b800459496a4548001b7aa4548001b92a45480015fbc0d48, 0x1c31bfec727db682b7c27a0157896440b1e040068c0b0160006b70ac158007c4f8219f8a5940e2ee9c9d3ea5accb74380a1e767790007f0b6f74000a4b4fa9f000afd4fa9f000f8bede023930008b1d0f776e6003e488b, 0xb956f5a10d3001da7125940e219d8dfc91176cedd7cc686577e6fce3d634fd6adede45c3d8c226485f6e608b00109fec83dde4002ddd94c421c433fa2747f07e2452f5cdcf7960a664e00ecd0ff0234e030d3000e5c698d3, 0x52ea5c007bf56cad800525a895100057ea895100030c0cf893def69c43ea586fcac6bf2f32c52f3400372665cca003de95db9b6ceedb6e74634cf5a61de4003702614c20036d9eb3d60036ed603d6002e6ddb6cc34cae800, 0xb2988438fc5f5022eef766c14ada1a53ef5cdcc45800458ad95b000dc86555b000b29ea3dafc5f89f0433e24f7a22fb4f14c42c6d8660df31bcbd4b0df35f2af17cb7471495b7ae6e622c0054456ca5eccd96dd0ad8006de, 0xecf7a7ea3a3fb600219404f93ebbe7d2afa8001d08b0f9e001d0a2c369f24007c052aa54006ce52aa540068cd70a554a800665bcbcd7c6001b9bcd79a001efa8579a000e5f796f2001b65736f2001ed7e0867c49ef7b4f14, 0xd97ae27acf5001b93ee7dc001b951dfdc001bd8a3432f4e4420c7b1f5ded5fd0a0ecfeafed800459ed7da800dc8273da800ed389033f14c421c58dfb5dc5ef7e0fc4116e03e35e06197794afdb11600038b80f89f0433f66, 0xa8423039bbafb90d03f0004581cc39800de81a0398001841a034000cff9f43f0680e6758f19f48641a0006e0490920006e20e2c6fe0cf5f8819f127bded3c52ca621bc0c32ef295ecf7a7053a3fa84415b3fa869ebbee800, 0x11998ad9fcc3adbd8a37ade790cbb37a7f55783b930c4f87580022c4f89f0007a54f89f0006d24f89f0006d2ee5dc8006d2e79cf00039a793da7120710cec6f717a2747f07e27dc9eb0d11fc51a9fe04eb00079389333676, 0xecc920eb72a79983791798ea58d6e6b48116003dcbcc798001fc7a5798f30007c0798f30006e4798f30006e5798f30007c70e219de487ee7075bccb16624ceb28e53244758000710fce69e4fc7ed389033f1463799b3b542, 0xfe0a514a0001c786c4ebbdf13e0ee20cec6ef41d62c0e027afa87356fd20451f03c7ea7e42747d56f130d48e00372a4048000372a473ac00038867637886ca714c49da79b08b735f6f713daf7bf07ee7dd4533d61a452, 0x3b66f4ed19fb094c6f254f193cdba01bd0002d39340ee6c003686cee18ab5e8041db1bdf63f0b797be39550b3b38cb3144f476862ea72a001b43862ad7a01076c6f7d8fc2de5ef85faf311da18ba9ca80054b5b798a27bcc, 0x1b43676f772219c38b1be19b1d5695f27dc2de83a817dc27bfbcb07e105096a6e1fbc76c3ae7b8f4795642c866f67ab9a24f744de80037a15468fc7a96b9973adcc146f4006cedefbe3a023b43101aea207f8e0036ed0b, 0x6cbf750343ae540035b8c2123f740071ff8e764ed2bbf8e0036e3cb87542c833cc80dd03e3800da1b3b7be9cd8fc2de5b91c85c7d2fc13cc5508939e22219de0c31f42fca8006dc79773e2a906e80b9a09800cfda0609ae6, 0xde2ea1093ae7a01076c70b79738b7c391431c7d2fd60798347a04063b27695da18001b3b0d71e752d9feec4e86bf310c632b9a860006d0d9da73866f7d8e4fbbfef12be2fb53709e1eab5d421275dc2e716f8723cabe3f1e, 0xd9da73862addefb1caf8bed4c4fb84f0f7b9c2de5ce272219d298716366f795218c85c7d2fd601a2f333154224e78888677830c7d0ba18000f2e2aae6e80f30006d0d9db779569ce18ab77bec72be2fb5313ee13c3dee77f, 0xac764c9e42c8774609a3b0ab53c2b000d9d42e1a8550adc782b000d9dbdf4e6c727cab77c39179876685c35e3e15b8f3cc001b43676ddd39c337bec72be2fb5313ee13c3dee70b79790b8fa5f826f32b00d1798003686dd, 0x322920a57d40ad6cfcc993001ee42b056000fe02b056001b942b056001b43672f23e619d8def74a6e477c281d39c3363aad2be4fb85bd07502fb84f7f796105096a6e1fbc76c3ae7b8860cb995c14aef3bf66a85791d4bcc, 0x1b776813ed8bc2caf8bee12f5f6d71177fc31d43d03626bf04bcc001781996f24316ebe7a9761adcea25fac6a94d56800dc894d29800dca96929800dcc8610c000da16610c0000e3c36277c4f83b8845b1b7353d60cfb2, 0xe1a22c3886768f8955685686491c005def89f078688b0e219d23b473278955685686464c006ce3e6ab400071e1b139867c4f8222c33b1b68f780c9aad2c0e03d4056b6778986993001783e3332490ab5e62ad001309e63cc, 0xfb9eba87697ac0ab48a0c742903f87800f7e8510a000d9c8510a000f7e6ceb0000dcd43a87000f7d43a87000fb9ebaef30cf89f07868710cee02027c618f7834baf4826001cbaf45e80036caf45e8003e18c718e003e27c1, 0x9752e8006dd9752e800713e26003e0713e26001f3f13e26001f39112220035f1112220030a5b361bca8007c4f83c344586755a15a873a3826000c9fc4f83c34458710cf9daf266648f7a1dd413e1ee8d7a62548e002f43ba, 0x6e7f73e208b0e219e09cba5e8d1e871144299895df0f48e003ee413bbcc32f072a97465e5d000dc065ccb800d9c65ccb800223f73e27c1e1af6845b1b975e64a51149c5a5e877d1de415ad9960f512e8007a525be6400713, 0x112b9c704099740036e0e01c0003e02e75ce003671ff5ce003dca4748e001cbae748e0036c84f09e0035b84f09e002ef30cf89f07868710ce64fd77dc48ee02027c6192646f06975e864c0039719232400193f5df0786a47, 0x664583c5fa8827cab95000327779867c4f83c35ed08b0e2e025d5e0665bc969fc7e552e8007b9f8ff1c003f8eb3f1c007b95a6b4c003f8f4ab4d69800de1b9969ad3001ef969ad300177827f44bd07599969748e326fcc04]
private def sub_c_0_3 : List Nat := [0xfc264c007b9fc3f84007a57f1f87f0800d9dc7bf0800f726f4de8007f06f4de800dca6f4de800f4aa07f0000bc56cd86fdf001ea0cbe62577c3e27f0f001a6e27c4f00177be27c1e1a22f955e875215b12fde000c32f031b, 0x637f0786ee2326a57b360a56df11ed08b0cee8d56fe00ad04fb44e27346f58ff61fc2158006de9752e8007c03632e8007c4f83c35ed6e21161c58ddde3272ebef04fe897a387fdf55bf8209ce27353d7d91d6c146f58ff61, 0xc66bd1a3bbaa5584eb01bda1c6f40031bf83c377119352bd9b057c41161c433cba56c15befdb3bd2bd1a3e1337b43ab0114a5b04d0a0c7f9f98a07856001b9a09c13001b42cdc13000e6bee722623062a5f52f6d13cde800, 0x1c9b1a5fa91bf8bf2000e4ce6b91634fbceeafd48dfc5f8c006ce3f9f88007be91b2340044f831edbef00072fc9b93000e4df7b93000da3da3ef000d72373b4000dcbbdf93000c2743b9170f000e879359b00182ad9de9, 0x746ab7f07c7a550cacde76c1f9986ff0f68f783f1fe477513fef7b62c91b9ff852031644de800f41646c8800db7646c8800d180600c000f8614829000cfe14829000529af63746e001af8b21640016dfdb7e4ed9df5fffe4, 0x9426cc007a5254664006dff7e4548a8007ce4548a800d7daf48a915000454d9ccb22a0011619332600372199326003e27c1e1bb88458710cec6cc9f6652a159c07678086f5860e0bf222573c090ac002027cff5d829ed1bd, 0x1bc3a826a00143a09d6036600038b80f9feb833856f7be8be27c1e1bb8845b1b619f7c7024852a91ef45296657817a507ac064e09e76bc8e6b337b722b06227b0d333856709b337a380006f04d46f4004c23666cc006ba, 0x3ca003671e53ca0020c110cc513e3700056c65f051b9001f3fd70670adef7d17c4f83c377108b0e2c6c705dec27d994ae0ab677a719af47746cdcd311e45063a926afbd384dc8e0001ee4dc9b9000fe0dc9b9001bc0dc9b9, 0xe9602400662cc96bad70000ce15bdefa2637d9aef5e8fbeccbd416094200033856f7be898d8e0943d9aef5e8fbeccbd41601c0000707cff5c19c2b7bdf45f13e0f0d1161c4dcc6e7356c8d9af4e557a6ef1e5942003e01e5, 0xd71e27a8000e4cfeb3239ac4402b950007cf88b11000d7aa5236e64001c9b312bb01258207c4ffb802a418403dd72a440ee9100035c8ee1dc003df488910002d95bf65aca19231fc7520c007be90602800662b5c02804e6e, 0x32377af4488618ccaf02f4a0f580c9e76bc999bdbf58b2cc354be15c252852980a00149650ca10015faa04a100038033856141ef7d17c1e1bc9845871637284dcc88221ea2d9de9ac5cabb3f500155808a214014003616be, 0x1df0d0d40001a00d09a100015bd58781c1eb0f4198ca06880022c330660006e434466000780886380006b70f01e00022c0ac1580077c0ac158006e43301580008b0e219d8df0df83f102b7a2f7a2807000a70101064f67, 0x1e6d3f27e001e6d3aa75001ba64fc9f0000296f7ad0e2c6f95741ded6fed9040fc85be0c3fa323ca800795fc7e93f2000eed337f1800d973366680001422c38c04ece646ef30cbc17b58a9a28641e0707aca806632872a, 0xfcbf9400776b3bf94007b90901200068c090120006e39772ec006f4238470006c2238470006d130660c006bed846293f00065a028458710cfd9cc88f21dd77a4fb0c4ea9faf05ed9f2c54d10ee001e827ccf9001e027ccf9, 0xdbca8d51800f37fa7f4800da4a0bf480065ca970fe3e683fa0007a354aa94007a5267f9c006ce3abf98003c9b7e470c1a7eb9415956914b8f2ee334b0091d307c741fcbf985c1f09087c0003a11702e0006eea21f98006ee, 0x4fd6c98d840b94cb458adef5a22c33f4194f58bf47ccfd576ff4848fcd62ae7fe7ac40036aed6a43fa8007b9fd1fa0003f85e5fa00000a7936fc8e1834fcc6c205caf5a19ee3848fcdf96e7fe7fd17a6b17e9547e86b1000, 0xbb796424341a17783f6b0cbd377998fee001ee7f6fed000fe3f6fed001bb1b8fed0008b1d09c4388003d19c538a003671c538a00374fecfd80036857cfd80036900dfd60035b80d01a0020247401a0340000a7936fc8e183, 0x1b429c53800122a3c7e9fdc00366244488003d2d62ac4003be219ac4003953c90142c6d931b081728772def5a22c339f0ac51fbf70f83e00000572a7936fc8e1831636c98d840b943b996fad0e219ff5a758effb0e29c4, 0x683f9ff7d8aac8bb4f8000ac56fc8e1834fd72bf70a0a71ed33b666b9f763f3feffe158712fedfe000292d61ac20036b561ac2003f4b419d359176ff0000fe176aed001496b2564001b5ab2564001df11efef001bf69c538, 0xfe1fb850538f699db335cfbb1fbe59cb62f69100067c2f65ec007410acab48a4b3b8ffbff35cffe0003953c90142c6d931b0817287732db7feb4458710ce9f8c19f0ac4913f5f41fe015956d38b8ff24247e6c4b73eec7e9, 0x1b785c8b9001b705c8b9001ae7660a8150003d2a71fe4003f5feee822807c4a7a712c3da7992f73e6352a317186bf880014087a45408aea0c3f8000e040c018000dd35d6ba800da15d6ba800b64102e532dac4913f5f41, 0xf9c7105cff3cb38e5b5ff4001b9051ff3001df0cf4b6001a00cf19e001fb3d249be831f87c477f9d27c8f9c48439641e49b001df0d1c9f001a00d19a3001e92dfd389605ee5b0a893f26c828b9c3518acdc9b001b7631462, 0xefb84d3a800e08614c2800d7c614c2800ef88d51a800dc88d11a800cfa8d51a392468003da59b81126c007f0488103f1db2b94cb6e7dd8fe29d7f97ec9372dbfa74194f4e258799295e8674aa3dd1e48788304ea00279c76, 0xa537624afab2e03e151c6ac35fccf8000da2520a4000d84520a4000e54f24050b1b64c6c205ca1dcb7bd688b0e219cf82444ea15956914976cc6ef30cbc17b58a9a2344001227f04eb99b3b49ba715d51afe9f332e6f0185, 0x2dff8ccc948b954e0f8275937fb5c494ac4a123f34b3fd34a6e7cf9f4d2d951fa13e0003dcb89712001fc38971200376389712003cda754ea0036b46c4ea003a0bc9a70666dfdb22de52156914f9371e59e25091f9bf4830, 0x1b55222c0000c6cafebbebfbfb646cfdf7a3debecde00dd54fac0e6b33522000dbde8d609f000179305331344000052def5a22c38867637ca9e48b1b7f6c8205ca65a3b8d116f332913f59f00adfc077000e82f26dfdb2, 0xcf2c3b3991bbde498659bbc1fa6bacf91626660c4b00012564dd389600002b0a0fe1fb858d623330624a800015eb58d9a263f8696046c4fdf97221f03440038246c8d8003761538d8000052def5ac6ff1e1a3e0b03222c0, 0x323fbbfc000b360c3fb625fee003d1831fec00198ff49f3fd4007a54edfd00030c62384ff88000acab48a4a8833f2418625fe0000050eef3febbd6dbfb64100d14b00adf269c4b00000287779fb7f6c8201a2f5cb7bd6871, 0x9612c0006ec9612c0006d17c52c00000a5bdeb4458710ce3bbd779f960f277b0e4df1fc3f8de0fd3fd7bc5f9ff1f7f09cc1e453fdc97f91dc003d2a87ff2003d04ff9fe003c04ff9fe003f8432feffa3e3d2a2902820c562, 0x9fa7a7fd8004587a4f4800f413f67e800f013f67e800da49b3fd000014c6d6f071f632c3d688b0cffc13a94aff1ef0185de9f2c33f4de0060003cefbbfdd7a4504a88320c018000f3fee963baa141fe0006e3754ea800704, 0xd6291752be92789962ebc777a170af04273cf44928222c2584003a073c995cf000d0a2bd2dc5d8ba00004dc801998f36800cd19a80666e0180033566dcd4000057ad0cec6fde4e1f3bedeef5e4619782f6fe962bfea7cdff, 0x6f226dfb0acd0a3002e0da76e7309f38379ba9de01c7084f4cb0800d0ae0c6d2332be2f9e91c70005856339ed0adf35990b27ce3de1b8138fa3ddc1610003096309bcc04374a39e000309bcbf6cc1a15bd10b21a69c6f3b4, 0x218e148002710c78b7d40907e2a7513d11542b5496aa6eae6dd9691d600f8fe83e0003084d90d2164f813e62d48e45c53e8218e053b26e70ae1892b8ccbc788eabd3d4efd5fcae45ad385be000184dc0b0ea4722431c090d, 0x70e9d9370bd7b2f424b15c08830473b8c6fba2d158c10003089f22d1364348590c70a09dcf3d375797860b8c717a8892eae73c0006113e45a26c8690b218e1753bec07ce2f540aa15af35e13a273c0006122d1364346e10b, 0x1859884d86121a42f2e696d48e45f410c4ec9b9c2b86320dd85539fcb4175edbd0d2ab916b5891ce00061662a859df5a13e45a26c86b7c1e1b0060b9058cf534a0c10003089f22d6f9b004d90d21609f3139ed1f969ea0a9, 0xbcf6f8eaf22c2002d85df616570000c2f1d76331542cef98ee6658bdecadb6630c919bba5b926939098f6446ced42e531b62f6bedc5ec680c9ae06b410c584608c1000308608e7d0a8b485bb421a3784d6a4d24fa460800, 0x440034290b21a2682e38e6e036f520c3791a9dfa96174a0fde03d1706094116a57ac088006857eae95bcb7ad6ce0de2a518c318d2b16100026f2d021cc0f50092812c3a55e805d27c09decbe6088fc1fa02d5675f416800, 0x4a0034290b21a1704d5b2ccd9db8cd42cee0886d2d7d48379e43a47cc109e03bb7d6e0dc13c14a812922b958c35391a025001a148590d0b8269b838e044fe753bc8d48e45c08bf6f2de9db8ac706f35cc3c04664ec213d9, 0x1bc48c003e4180f834290b21a30c6d83f74fa9c6f1231b6000b0bf9246001ede85216e3de1b7a6f22ff48a2b48a94752bac7beb9179292aaee213292373236c00213796e0d1739579a2fc0068504a57c9f0dad4837932293, 0xb70c3016e852164344d08704af6df00c071ef0dbcb7a7c836c2fbe6084fcb533f417eaa559a2b48a945d62e45e54b412800d0a42dc7bdb21a48c1f8bfd228ad22a51758b91795574caeedcc85fd42ef45785f001ad9f6bbc, 0x6f417c16800d0a42c8689a0b8089d23c81bc2bc006852164344d04205a171e03bb706e092a2458b318d2b82d001a1461be67e8fc959aa9d4c42c8684271ef6df23c317ede515a454a2eb1722f2a5a0b4005b2ccd9db8cb46, 0x6180941109bcb5981ea0214eca05bc0a904ef41eceb50bcf98223ee7e4aa559d7d0440034290b21a2684382227ced1f00da1bda9011000d0a42c8689a05ba90600da04408800685216e3c8689a68c0b457bdb7c836de1b79, 0x15a4e5e738a7666981680004e26c86825d4efd5fcbec05ae9412800d1e3648610b70bb05de0d807fa88556aa34aedc131e23e70f816800d1e26c8690c216f4dd5e5e088e30133bc358edf4369304a002d9666cedc65a35b8, 0x74ae14900dc722fa1c338aec4495c602500009f4789b21a43085db2ccd9db8cb2bb7150b3b8d9d3fa9c30bf57f2fb012ba5020e1760bbc78a0b06c03f53fa89e8d72154a4b5502134aedf5921505ab169ad3c48604000266, 0x1a3c4d90d02057c9f061526e99830aa765aa808000d1e26c8690c21609c080250c2f4def65e717a501322f70add49d81000009f4789b21a43085825cbc111f638c779a9dd5bde3588b9e3825000f6f4790c216f4f53bf9, 0x462f5e86610baf0c9d0220bcec5d668b45604000396cb7977416837882649e8a917b985e190d216d9db83796f62b9bb1902fe62638822000caea167763f6e1865e068cd9c47022d1e0434965b702fa49f22d7c8de5db810, 0xc685718d810b9404000542cef962f7b2b6cf9118f810bdd80da7368bd804000542ceed9f2231fccd9db31e58bdecadb6655634da9af5b8b657b32362d62acef375ebc3fd2d8660d021a0b41b961f44172de5d7884f44c8a9, 0xc6972b9134eb9808c006586d9d2995ddebd6d018ab6866d7b323022cdc08800662cc7d2dc9634e44d71855ccb717832132663d87c11000cb0db2f7b2bf1d762e6662a8598f3b8c16d4d9323637cdcc7ba5e44724c7da4db8, 0x6cc8add602d7b6b597ed5305a000616af6f3a1f426851bdac748a2b759975fbb7a769a949e265216435b605c2bcc11e43987480fdf33e37e2a7962e61b3eb5816800620d3ae502c000d55b65debd6d01b45b3bd8c2588392, 0x6ebaa8d2cf4276108000c26e1a134290b21afdf57b7905a4f8d3ea4180edc5605c398e0de6ea778071c213d305a00061684d0a42f438de7680b5c782d00030b57b797efa1342b7ad0e379da6b1d4a4f132a3a4bda45b65ca, 0x70aef89f0270843c0806a3d4e371f66c1778f146c39507ee6f513d13205d8556935250ae36b757644648a6b091e170000c27d4ef89f027cb826c8690bd1e431c2b917d0e19c528b4dc64092b76718f185565e3abbeb7fe32, 0xe4b06821042000615b37d426c2e65a7a80853728b0884f82ebdb7a1a556b2fdb18084000c213796810bd45169b8138a97b2f98223f47e4a795fd77088000613ea13643485e5cb7998aa1677d697a6ef886b67a3c860fb, 0x7258d0437226157332102cbd977db533862f816f4dca64d87db302d7d426f2e10d2160842fb85219a9347e960884f81680018426c86e62a859df5a05cd7fa589f027089a8f538dc7d9b05cdbc572a17c001902ec61a1585c, 0x136c844898abc0d1cc042e132000616b4e3243081ea41e03ea0a88e00030b31542cefad333676e32218781001f505443800e9598b31b6a6d0c5f2462eb959b9b0b66e97911c930a0be002de5c9680110000c26aadb2d9b09, 0x4a516416800184e47527197d426f2e10d216239c2be870ca04c83761542672209a77ce7f556a7456fd5fc8265e47cf8f08e000309f565c70c26c8690b70adb04b890d8c57c9f1250c2175db38d42481d08c4c13400061190, 0xcc550b3b8220460b42f8100002ac591ca0be000616586d9d29aa82204799b3b662a859df3182d6801102fdecc8d9bba5b92c6982c43722614d72e65c5058d3b8cdbad6821f5239111ce05b86846f2300563b7796f352d246, 0xb642b1ab924c417b19c61f6cfd4f52391d20e05b83867d426c4890d216e14c816b31509857000bc3cc391392c6ad2056000cab50b33663cef9d99402367ae4ad974b6359bb298ab000cf594352bc208c006586d8041aaf4a, 0x15e2cb31542ccd98c55e77cecda19402367b7b2f0b926afd2f2366e020002ee5d563adb2eb0b20019558db152c16c055dc8bacd0da10ae651d5457e156a4d5efa8af000d6186decbeada9a962e15e000615b0bacd0ae45e1, 0x5ac756718c300199b3b662a859df2a8ab650cf5b45e1bd8d5c55800cc40405ee4f17ec69b55efb9976ef635b6120b31a0c000193d8d5cc6c98df1f31e17e00333676cc550b3be63caa2ac11b6872591ba5e6e17a0032a810, 0xd20dc1f509b21ba91c8b8170c42dc29906ec2a9f428b4dc241df39fd55a9c2ba2b7eafe4132d63ab8ca718da00030b483707d426c86ea4722e05c310b70a641bb0aa7d09bb3116c2350b03a3be73faab53955456fd5fc826, 0xd20dc1f509b21ba91c8b8170c42dc29906ec2a9f4719457a274c9758581d1df39f04c6a49f69ad4f9796413ac65aac9deea0b7ac06dc3576a7d02d80058ce71bc85e60fa0f4c6a07cc435f990b393a15c2bb0d3c36c000c2, 0xd48e45c0b86216e14c8376154fa145a6e77ce7f556a7457a25fabf93520a56b2fd5835a014800185a41b83ea13643752391702e1885b85320dd855666ced98a1310e0b7aab630742be4fa161250c250c88147a1416c000c2, 0x723a4014b816e0e1b5a3ea1362548690b70a5d8c818c8580a4000c26d4c6b316a4723a41c0b7070cfa84d89521a42df4385516640c60c31b416c14ec60e857c9f42c24a1842391028ee36851d5052000616906e0fa84d90d, 0x612c431be3ec696c1a7b5c67d77ade5c568f780149ca6fedc347bea1379734b10d27c42c13ea370ba9c6e3f57f2fb360ad65faef1e28d8554e541fb9bd44640c60aad26dd75917558335acea9c08e0006136acc550b3bea4, 0x30b5a0866d47288037f1e0dc347bea1379734b09521a4f885827d46e17538dc7d9b05de3c51b0e541fb9bd44f44c818c155a4d4942c6eaec8886b0812ed4fe85b00030860662021963278bf634daaf7dccbb77b1adb64, 0x21a42df43854dc640c63768582a88812a0e8185df05dcb5b19e3bde75057d189d74253bc2d800185a41b83ea13643752391702e1885b85320dd8553e85169b89f027d8ce2b5539f24a8af53b8cd34fd4eae325acbf671874, 0x4fa8dc2ea71b8fd5fcbecd82b59de3c51b0aa9ca83f53f65dcdea228a640554c76ea5a823800184c6f480746e0fa84dbbe0bb96b6306975057ceba12e50174000c2636dab31542cefad02dea4723a41c0b7070cfa84d895, 0x7b0218000c2136c74b012463c2b1943d8c15e24bb05d00193eec31a0b600061010cc430055e4f17e11d8d36abdec6d8adccbb77b186db0bd6d9184e37c7ce4b1a35c0b76c9a3de00ba729bfb70d1efa84de5cd2c4349f10b, 0x714495e36c6320dd8553e8d548acd4b75276e7f53bec719bfce43d1dd4fd74d3b563b6c2eb3422c0c685760568ca0db8f3ee382ac000c2d20dc1f509b21ba91c8b8170c42dc29906ec2a98e9602485b0c47896ebb19bc605, 0x63a493a9960b6175b52391d20d09c0b7070cfa84d90d216fa1c296b320dd85505dc7dd8310346c49879b288684c23ddf6aa73e2ad15ea7651e281369a7eb82bb108600030ba9e906e1a91c8b8170cfa84d90d216e149f027, 0x7380ff4a95f46417892bd17b6e357aafd3e78ca7485e0003084d90d320ddb520aad20c6fb03262d5829bab78d8c2fc000aec7cd931862e61a2b80031ebded2186b92c68d48570006a4d5efa8ab000308080470b77232ab1a, 0x320dd88690bcb8c6cb06a4722fa0552810bc1a5df6aa73e8af53826d34fd4f9af2ec58299363e5178c97ece90bc0006109b21a42df4391502641bb6a4155a432e6846376c0b00bfc7cc7945bd8c145da1196a6eba65cc6c6, 0xd38f99360a3c4b928bb38bd8d5c606130bc00185b5bb91759a9e586aedb5a15d7c2b891a18bf62b91599e30bdec698f5bfc7cd9060000c9d91d998bf000ca18f6325fb7bf0534864ce4a90b526718d2f635b0d20006109b, 0xb64ca0558aeb8e17b5fb7fd2c4f813ea3d4e371f66c1736f15ca8100003084d9906ec434080470b7954435dc6376c2eb342b64ca2dfdc42c1721a305e6ffa5856e8f27da4c556a3242dd753bb7276fd5fc826764bc8f9925, 0x590f474eea77d9b05de1a96ea17834e58c9edacc6ac4634da84a98c9c10c54e01faf84a137ccf0bc001b68bd0d20002df536db772eb31b0bc0035bebe02011c000c21364344301008e16eee31bb61759a1655b90c54b05bf, 0x13626c006c2d6e30b5eeccd73afb65b7f15ba4f478aa242edc132c8d2da749f6a3d4efb06e6c17786a5ba96a53f33c4d800cb16bc16b2bbde218006bdd99ae4616c2d71adf5f6cb6ffa589f6a31b82b749e8f154485db826, 0x2d48af44ea704e098d4bec591bfd62a9f99e26c000af0d22c84d800d6faf80805e1362bc348b20bc0035eeccd73b08616b7d7c0402f69615ba749f37fd47a9df60dcd82ef3478aad26485db9a96eb961b634031ab104331b, 0xbc0de19fb3bc4816c005b0b94d19a75bcc68d2857000529adc616626376c2e534ec68c3186def6f8efb63378c1bc5056800d7430b5beb9d7bb335c6bed9617b520aa7d0e440809bcb0db1a00866370f1df375d54e7c9f18d, 0xf1dc89ade2e1360032366ee977b2e605e69cd1f1a5c7c2ac344d8006cf87ef664669cd3f37614e96d6b1a05e001af94a6b718426c2f010cb193c2db6b634dab31663b9976ef6646cddd2c568ae620c3af7b7c1ceef9956c6, 0xdfdec44daa015bcc562d7c15e0035b8c27d82b4006bdd73b30d489b001b0b5c6be0b81700031563658023e586d7d2aa1677136dab278c16aa08af585f0440018d96008f961b5f4acc77282db15b617b32366ee96e484db1a, 0xf60d382e60d6796cc57b7fd8bbdf4793e181b34618d8d4fda1dbbf57f3b601309b5b0c0d506ef58b67c2f80018409813000d6e4846c000d6fa8c61800d99a4c60000637a91c8ef8879b3547bd76ebaab7c93ee6a8af44ea7, 0x55636a2197034236e2f2421b60035ecc51b60035c6cb858368006b71842544a800c9f93593b6cbdf729a8b557258bb9134eb982bc0002262ac6ed81606d4ce327e4d64edb2f7e057cb729a8b557257af1705fe45db3055cc, 0xe3025593ddbe98d7b28e0063e36caf93ed87b15ebf09db5af1db38ae18f6de81e23afab7893dc5c8016850db00058193efed91a3debecd6ebaab64bcf765a9f61bf57f22b75df5f5c9baf593d93c5a4583ad8540726cb860, 0x206480881b12438a86d29a7cb66002800d7a484908003c4440d7cd7242000b01032206c4ca8daa5cf954b598240001ba50a7ca40c001450943687d800d989706f000d73af7666a91b80018d96062a0882fdec15ec6ae6364, 0x52928c92800512be4fe4e62460006d763e5e0ab051200017b2f7b5bbd6c6cb015f27dc205f6c3d8af5f84eda1b9af1db38ae19c35edbd0e22f1f67ea639275d096ad7640ff896f1db0ebb8d3dc796efde88dec140157e0fb, 0x79fa9dfcebbdfc2b775b077a2fd5adb5c5118d2732f92720035eb9d24a0036468fd9baa9baec9765b0fafbd779fa9dfcebbdfc2b775b077a2fd6f7d0801b38500a6c24a37e3cc8c4d2034005ef6b6e4b151231c449492800, 0x1a4e9c92f93f94689c80d001b2347ecdd54dd764bb2d87aef48bcfd4ef5ddaf7924bbf856bd9d64725fcbf56b67389cd1a0a8be624e26343232320a2274001ca0a2144003460540a80036468fd9baa9baec9765b0fafbd7, 0x765a9f61bf57f22b75df5fdd6f67803ad53efc49014501ab62eddb36a2cf1a360b00a0036468fd9baa9baec9765b0fafebb75afc5ebbcfd4efe77f0addd6c1f803d976afd72ddecbded6ef5960b2e2cd5560a3600a86d12a, 0x7518cbd8f123ae849682fda20dd18285fa282b4006803be17c00605244036d934766987312b46bbd869908220019f5af313b980340031bb605818a8220bf7b057b1a12bc606ddef6b60177f6c8d1ef5f66b75d55b279abcf, 0xb600172a604bded6c1178bb98c9bd8706c85911a7dca6b19385695fd77d7f7f6c8d9fbef47bd77a7b37806a76ebbad4fbf9e6ac1fb1fb17a2aa398a90af82b40031bb94daf2c160d87b289f6c57afc276d6bce19c35edbd0, 0xedfc53068db0017aeef335166002e60adbde0172a31bb60581af64fc0ac7f3bdf5a84c2aec351c538d18630db67dbf8a60d15e00002e04bdf9518ddb02c0d6c1178bb982b5af31fc9f9ddac542b95761a7351c682b40031b, 0x15a00056dec00b8118ddb015f93eedb395a36c859fb0ec82b4005cc15b7b002e046376c057b62673f32d95b3f60b47b20b315e00057e42b982b6f6005c097bd8ddb0c0bec193644691d9059b551b796057800618c37145b3, 0xc9ec9f2c6486d8caf3774a16798ef674b6b98d06d80015a0172a31bb6058057f8bb98c9ba635e63f93f3bb27a8576057800ca8c6fa692201b732d974c68ecd1b3e2568df330d5db642b46ef0af0000172a60415a48bc5e05, 0x166ce709b46c2a480afebbebfbfb646cfdf7a3debbd3d9bc0353eaadd6a7dfabf9d64c1d6c2e455765c02800d87b2b8393ee11b15ebf09db43713b287715af3863a878e788fe212de33f09000000a2bef6b0c15ac6ed8160, 0x69ec79b3668b782bb1a345c28d686d800f2f93c57b1ab99765b233e6d76bede63e6442bc0064fca99389136bbb22bc006622c17718e8ad000c6cb05b000b950568afbdac306d92201b733a63676a172b1a797c9d76dab5ec, 0xb6c057dca1b6c9c5965827599995b1eced6bda0345eab87c73b6727c4f2e6620d91b2b7b8e4d86303bdebbd2210c6d800d6edf09e000d6e39c73800c718ddb393a000016d80afb9593f2731a6d5732ee5ec6c998da763e, 0xd7c04034e586d7d2b316630b64eae502d634daae60860bc040006b7d7c04034e4f05a30416800d6faf8080690b6c758bdec61c21b0a02d62176c9d000d6faf808069cb0cfc435c5c9ecec430006da1a6eb31d63777034800, 0x3c4755096f19de16c003672bfaef7f6c8d95b3f47bd77a64189e6a776a8147e05b000016d80afb94c9c59658a84caf3b82db996e1b3b1fe980b40000564e0432a0b2cc79606d922e9b923c5e6ebdbd2daa311c680b4006b7, 0xb60035b8c204a09400005b602bee50db05b93c2db1a24595016800b61732ee5d9bb6d9db1542cc7d32f667763ed3adc5e1654d1ef0354c699a18f61f68d6f02dec3d95c1c9f708d8af5f84eda1b89d93738ad79c31d43c7, 0x4ad932a64e6696cae2b26bdad5187350c6977d84b46c2a0940031dbb999b3b542cefd31af31fca96e2d936a6777b187310bc18519563e63d863c46c8d95a3debec3d9a4f012ebbd543e882bb73e610c2da0504a0035d491, 0x6c8c5f27dec6a2d55885b3680cf30585e00195302326c0b6c99a02d00001416b1db99772ecd42ccd9df3b02564ecac085afb71951a031fe98c9af6b0e6a17b2ef8b36ab8c30ab3404a0000282d63b77333676bb373327ddb, 0xc69db18fb1dbb999b3b30e69cc42d9b400896bee2e0b10c21c43000d182384300000a2b58eddca859dee6025c0ac7f215ef0bd911a45d9c9ed5408317bd8c42d9b4067982c3480000ac76ee666ced766e60ad04b7bc16810, 0x1341d1eb89a001a3010821001772de5c56cc21c4d0747ae3040076cbb999b3b340089715b3087753a91c8ef8135b35ebeaa27c8af44eca04c26ce48af3e711413000d8446457800529a304d09a001ae365c2b11c001c9355, 0x211058490001841a434800cfe248348000bc01456b1dbb950b3bdd9b98096f7e4fc0ad55f2b1fc85911a4392c69db034e04f6021aef85c11dce8135b3182d141089a6ffb1478100d1e4fbc26cacc9b0c57914e8609800366, 0x673953025b2b8a037837b068b90b22092c9cca859b546998a39d09a723be0210745169bb866da7b6f43892fd5ad63049000d18108210000d2dfc78108d1f003c2177cc8268007060d36cd84b926ab8d3b605c04226878100, 0x5fab5a8585e000c9db65efb94d45aab4ec681780000515a096f7b1db99772ecd42cc79dc2f026124269885dbb742198fe6869191013000bd977d9cb46b8a268000260bc01456b1dbb950b3bdd904b7bed9b106137b2efb17, 0xca80b59a00db8b9119f5ca6c4d3ef600d000014135b068d6f2d78ad04b7bee65dcbb226ae2e666b6d1f3b334ca8041b205ebb6c25c90aec178d1b5b0a69cd731f642bc00a5bfec527db2861ec3d4faedfabf93ab8c8f9af2, 0xa2b412def451732ee5d90bd99ad9e76612e4806b646d57b1ade34615db1a702cc859119f5afb79715a3ba9bd20a5bfec5defa3c9f0c0d9bb28618d8d87a9ddbebb76bb604d9fd3e87262280d00177333676bb3732d85ef, 0x1b08b9825001e3b1862f6220340000515a096f782601b93f02829f1781008351725c8b1a35b6ab7b326b6800a001f2db0b99772ecd426d8d573bdca63ed9f21644690d3db3392c68112de76c68b7a41085c052000135b0, 0xbda91c8ef8d9a41b620853aa218490df1c42685009bd8e57f619d0928098006aa8a68afa01251360033f68182e268006bd5291ac49000d0074843000b613d6191f810a001e48e41f43c20705e001a3042829001b08ba026, 0xc9f2a8b265150b3b8290017258edb0734f2402e057cbe2fa860ac08095940106d0ce324e53bd378188e2e698d2fa76596a209813000725e2ef031163b6c1a33c9ea0098b0110734d0fe633c84f886e0e24c31da41496c, 0xd1ef5f7dea7d9bc01daeaae6fbd42f65564f9641300012c83e1d85e0017b18edb02c0e69e4805f160a42f02531dd43276592c4da19c5f5bc0d4b1734c6978f812800b61d3b276596d0ce04b328bc109c55e2e698d2f1f05e, 0xf162180835f6a39671f328690d3f3bdcfa840980064ec080a44300000af258eb9ae9e581abf22b94e49b2b66c7cd44080b2c8f98f3774b10a002e4dec00af258eb9ae9e58013025bddc89c91202bfaefafefed91b2b67bd3, 0x63a581e4b9ae9f7bbc588604c036d86596519df0554215d7b012b38b9d6f2f331e68ccf71f620ec20940035bc5d8d055e3e6bf6f19f345b95781a68ae000d21a7dcf15600006805792c75cd74f2c17241335b10b7bb17634, 0x72404327311b616bede32110b782f63380ba001e4b1d735d3f2c960ccd98d84e76cd17359e82604c0035bebed84174130006a204059647cc79bba581000009806805792c75cd74f2c17bbc5886020095a8b55c6809400005, 0xcb36c188f2272409855decbeace1945e0357d741300001a015e4b1d735d3cb0025e44e48080260bad22e75cf6cc09400005792c75cd74f2c1c89c9010cb2c46d863eec2175a2b46c238819e85d000015e4b1d735d3cb0722, 0xbdb81186327c5d95594677a85759a1358c277b19a847000015e4b1d735d3d88f22bdae4823b5108e0001280d00af258eb9ae9f6c327315f18c441363eb9bd8586debebb7819c34568f7b30f3576cb72813000792c75cd74f, 0x8e3e2e50260008b023847001bd36af5708e0014a49a04c003d2a8e04a00002bc963ae68b05b0e9e0341282608fd77c5e05bdc6af01b27e4591dc966ee9798eeb3426b17a2f633501a0001302501ac76d816000a11ef778c, 0x8e5288a50710a000057ad0e219e0e4bbfefeeebaddefd2c32f0047001d07d7056f5e0c0000ee014b7838867637ec658199061ebba0c04ff7eeae3f55b67fc736de0bdac9cb87e962ac69d7e5301ac05054e704bfeb7c026, 0x14e2baa1e10a000133c9b8e122d95bf0142c4772def5a22c38867637ebba083010a523dc086f3d82af4fb763ffa7f5e42ac5fc823d8a29411c006d15be2180006701409858830e82f26e38481ddeb445b1bf79386b1199]
private def sub_c_0_4 : List Nat := [0x1b0360006b92023600022c18630c006f43fa30c0000afee1c445fad04c2c4772de637e785704779371c33e0abc5f7fdb864983257324098c1ed06060f182003720a2180001e4dc7f32452baff7f25eeef17df0c93061e8ae, 0x98390a04c601b8301c9026001df12a8dc0000296f071bbde498630d0ad8571acb3f56d27f7e421b60007700af5ab798df9e04cf26e38710cffdc60fbbbbde498630df93782f6e15c6b7919c76c187edef64091b0304006dc, 0x670d6ef60ae0002c5e4e1315d5d7f4de00c7df5ae08e15c003fb49bc1e18861c3d15c002581994ea11c000ee014b7bd688b0e219d8d8267922c6dfdb2b8e12023885fee3065816ff782b86df9df77257055e2fbf2cd8f864, 0xaea2c457000014b7bd688b0cec6c77026fd0ab4238aef3c0980000a6363b96f0710ce22c137e855a11fd88b1793eb4577b8f763c7c97e9fef5d4570006363b8052de0e219c45826fd0ab423fb1f5b82bdb8ae619782f6df9, 0x20037f7c72a1822c7e4d7515c00309de2b673067fff94d6061c943de45fdeba8c100009b3131b2c1fc4205cf577cc2dfb1f61984da86446dc71aef767906024052def5a22c38867fd0ab59e7eabb7fa7dd4e9345f9e4dfe4, 0x156fed9040b8e68bdd0db00022c8a00a0ac19c575e0fd2c6c131605bdeb6547aee54f2458d751820018d8262c0aef3100af5a1c433b0ce61fc6ef613b7e10198f67114c7da85cfc882bae3de9bc5eebf4cc169068a04b92, 0xbe57e73430d6917347e0000ce02bf487163777bc94f961836ef6b150f17ec707aca803b80079b1b636c0077c1b636c006cc1b636c0065b432868b00db000c6c13160014b784585655a45060ff7f9236de4f2a833eb860800, 0x15c001160c11820037a1921820001300aef182bd98ae000028388676360995ddae012580575e0bdb7cbf4b15cd030477331ecfde2fcfe2690d447e4ffff3be080dbf08120d8fdcac88ca5b264d04c0036945b202002d730c, 0x507404a18006799549d5d66dad0db65d7baa19c9e800cc550b33677ced9e8119192740033db922320003380a1dc22d56fe85bdeb438b1b648c7c69fccfc376fb0a7ef742c5605679363f00079b5063b80000a04c2b9988c1, 0x30c0033e9ad2fe003719732e80035ecc42e6003d2a842d6003cda8d2d4003cda722c2003cd95e2bc003662252bc000a19482aa001d0a2c290520006e9290520006f4f06520007a028650c0079b28650c0078028650c00346, 0xbbdd9d6f7ad6363f2e613d1a6ca190655cb390fa7fda31c261ac8b1c738d0aa95efce584b516b9da5d27f98893e7e7d21891f8003c044b312001d0a2c310620006e4310620006fd310620006f430c620006d0debd24bfd3a, 0x22c33b47bc0c32ef331bd2ab7f460aece02bd6871915d1b7c0ee1f96e8aaf323193fcc6816acf0f7fb0fc001b480b016001b493498d001b4bbf18c001ee5161552aa003761552aa0037a68d2aa0003380a1dc22d56b0c, 0x61977998de955bfa305767014b7bd68711f9ecd5b7aaf04554c618d221ebba0bfa9c42c47e000dfa634c6800da14d4c6800ef8630c6000dc8630c6000dfa630c6000dabdb4c6000f728b0aa955001bb0aa955001bd3b9955, 0xf543f00000a11619c573471f8554a32adc4a2b80000adecf27d688b0e219ef030cbbccc7b3de9fd05564518c864283d779ffef4a8aa800458630c6000de90a8c6000c14c30052def5becd5b7aa4f9dc8aa80011619da3de0, 0x9370f7079a12aa001161ce342003cffbaee8648005e06197798d8ae2c00296f7ad1161c433ed3fd0142f4955f71ef3dd7f8eab703a0e426450cb218637aa6400000abc17a5867bbbbc554006d10a014000160221ea3cf60a, 0x1df10e95500051956e2515c000052def5a19d8d8ae1f8099a395504c0018d80af5ab78570fc116554a32adc4a554005e06197798d8ae2c00296f7ad0e219cc80471e3ec7cf7b8f382c431955915d1b7c0ee32538ab3ff6, 0xe3e48287f7f5a19cd17b09606979e4f9f7487a83d2ae82688006d2256694006be2564ac00026ecc02838f92753790287f75bdeb445867637ec7cf0b1f6e64ab39901ddebba0ef88fdd18d1000a5559caa990001e94aa955, 0xcec6cb01a2f7069b7c746359394ccfb116359fcf9a98ea6b4d09a2001b576b51f35a0010f799951d0732fc734e6a4d6000dd8b2cd4800a4a69cd3800dad57cd3800f72698d30007f1e94d31a6001b3bb11a600002813766, 0x5bdeb4458710ce2bbc97f775214312de4c226893b9af9f3be10f799359d1a544b0f5d31a337b7344003d022c35e6bc0079b35e6bc0078035e6bc006f4d9dd14d780004dd9aef30c0141c4458aef24ea708e250a1fdd6f7ad, 0x64c6c556f92fef5d442992e82648007e81ddbe0c91acf8ee4b1a9a9fc46b4c9000f70218657ea32471ecc992000e84e39c7001e8ce39c7001b50e39c7001b5b6aee138e003688ca194002e3e1461a6c400026ecd7798600a, 0x495eb0d8800de8448d1000d844488900004dd9aef00a5bdeb4458710cec6cc9347fd37a1997b2f1658058dbfaeac9bfbf9255bf27efde4e98c7cc900004dd9aef30c014b7bd688b0e219d8d9a2bd0ccbd97b0f1658058dbf, 0x1a8350007f7f6911c2d9cc3a4003761cc3980036e0d23980036a85b0b600368857394000610570ae0037a1de39000005026ecc64860adef5a1c433b1b68ffa6f47b3665ec8d178b57779058fa7aebfdfd5830965ea6ff865, 0x36222c13766bbc028c90c1fbeab7f42def5a1c433b1bbd1ecd997b2345e2d5dde41636ffd39c864dfa8c19ca3a55d4428eef5dd077c0d43bfea7ba0926dd9b42fb3c90976c779b10017fc329def5877c006e4574778006d1, 0xdb9e10130000e219c4580a5bc09bb35de324307efaad3623d55dde4390443d3ba914074858830965ea586fcabdeccc05000f6b060e9000577793d3ba9f567200000a04dd98c90c15bdeb58dfb3f558247a9104efe787a800, 0x8385e0d8800e085e0bc000e08648c9000dc88e0c90000ce029a2b466363d55d960f67827b3331bd23d400067014d15a362528cea56f0260e2443d47a7bd3f7ed9de23a5d9b1886498222fd9c0bbe83007a800dbb17045800, 0x390748fc540331944fe000a4a7e0fc000dad574fc000dadb568e1d2001bb1751c80001c43380a04cd15a362528cea47ac085bdeb58dabb2c1edc4ef67c12cc839de9bc1cad865eb62ac5b2a78796074a539921621941841e, 0x1b42a1a2e0007792544e94ef27d818d4560032a65260284d0d52f4ee896b6227001e9512a25001df113a25001bb90d21a001ddad2a1a001b7bd1ac3426001997b0f3c804000f50ce029a2b46c4a51af00f16197ac59b15, 0x23a47400351618c379d5b36788c40034964d8ed1780000b955a939245e2b6ee010ccccbf3b5b267a04000392caac6faedb045ed6dac5deb95759a334f613701178006376c2f65f5166ca1865b267ad1f08a2f001bf51722e, 0xd9721b1b2c1b3d1970c6ffb1f8695f27dc2fd8ec3e13b6bbfbcd5a043de83a8de20fd093d16e8bfcecd124640010731b7aedd75513ed93cd5d969179fec761be1d4e195fa8da606474ab5274640033e1562ac0033e680, 0xce48d0005dc7248d30fe3b6ccd2410e43042002ee666cec0b5b2dd2468001a8b5ce74cf2d9b1005972ae934f6cb87d19800b7ed1c02b42bde041a8b1bebb72918dde1677ada35ec6b8d3f0fa3262a8c8006ceca98a119232, 0xe18084006804044cc004f326690d2312d2ee4523ac0c1c63a1288e3000a535ec6f4a20035c8e31c600122bfe1d091800294d7b1c92280011e065eb93e4860035b8190320035b88f11e00145e329e68e80067dce28e00067d, 0x10fb1107391df0a3f52666cecea7d832fa859dd93be5cc7951a9675ed8d09a3a33bd81739d6286796cd371d504372b1d349ce974b39a344719c337e6a47587d90daf166cd7c23551c6468ec93348c4521943d0ca7fe21cf6, 0xba48cef605c62fceae533c6c2d9b0f810000014068106a2e49a90adbb8c9ea1605ceecbc10dbf63ec9b1d821001ec2ee666cec04056b277cad4402ba90436c2ef8e361cc41e560db66cf010800d97ae2148e3001771a8b92, 0x68ccf305a02000d61ae5cabc0d39a3dbf3fe001b6b59bc0ce1a2345bd96fee2b4e63772810800c0b7bc0680565e0432cb52650aef3bdf5a84d6eee5f4eba04000605f6001597def01a041a8b926a5db117dbf684d1d19021, 0xbb82b5a8b92ed883af6317671782f4f7d68c113e633c11d715b3365c1644043e3b6aae477c34951f750eaa6e424f5dbaeaa27db2744efb9ec72501000e19b1e7b15f4247f917a12001ae22122f000d458da313ff7b19c5e9, 0x7aedd7556f927db2777e91d13a9f7f6fbe00f8560bf5dd6ad77e2f35fb6a443800d1824048000d71b2e17202000d398fe3a04200302def01a01408604c14ca32a821cb2d450135c3ffce98833cb66040006d0d9d9572ca02, 0x1a016f7e050216c2efb1b61cc41ab8adbb96cea167765195410dbfba821ef032fcb2d459e60d020002efb4fccd9d9d4d42ceeca32ab5b79438c43b44cb221c006ceda199b3b3a9d9ad442233c72582c43ef8c2e5b101090, 0xbc0caae4b22b9ac40eae3541c57c9f6c37afc276d70c7b6f43892e45ad42843800da1db333676753bfb646ca7a6f5f61ea7278ed4810fa3fa7d205a0e001ae481102001772a16776ae0a594659042cbedfde068821c006cd, 0x550cbeb97632564ac006d010ed1c56ddcccd9d99eba9caac9f2cb59bc0cbedc32ab92c8ae6f96dfdb23653d37afb0f5393cea4ed4800faed87f4fa40b3e8003675b0bbec6d870adbb878b3367610f6e2d933dcaac9f2cb44, 0x15b77014d42ceeca18fe3cc84c78080002c083af6212e98d41935e0bdace11880063ed26faa12000d5da75ca41c003676d010fb35a13473e8c6cb01e26fdbfb646fb7aedd41ff35e00a7fb865564f964c7359e9eee6f0731, 0xbc0cbc5f7012be4fb61bd7e13b6b8570ce1aea2139d75a14280800046257c5f0be001b3b6872f65ec6f7f6c8df7cb1baa9fe6b5cba7f31462002d95bf7ca58843abbcee8c6a131bbb84ac0000d00a0404392bb656fd18b1b, 0x25600038867014d15a3625f5ab79d482628c3d6047b713a6c7dc1fcbd62cd8aa27456cd2fc22e42795c080874ee2f8006d2e6621c006dc020040006ce01a01766810256fbc439f4684d1d8df702c1954f1327cb2260c7359, 0xf5ac6fdb8bebd36cd00e3117c00038867014099a2b46c4a519d48f5810277db9b15bdeb58dfb83f88045f30cc28c34959d76b689d3bf2b10fbda190be001bb913a27001ddad1a27001e8f6f2bd3ae003dc92b256003762fa, 0xf79e7d19233df08c40022c4668cc006d5de88cd19800185ae720233001ee519232000fe3d2a32464003676dc9e48c80031bf5ab7900fbacadef13ba3100019c05346b678c5158000e219c0502668ad1b129467523d6042de, 0x9534acc1a340006c43380a68ad1b129465bdeb41331beab703215cf54ad991864346616c83ff3df08cbd779f9534acc1a32001ae4839070008b119a33001bd102a33000b7bd6867014d15a362563680515fb8463d57ac5cf, 0x4af2d8b7000953fbc522458f9b4d0f54b4ae0035cecc14829000323474d9cb7255f635a05896e0011b12a6434aa001fc1524a80035f16e2dc003cda3a4740036928c474003812a4470003215cf46187d52b66c868cc2dff3, 0x5bc1c58da312ddf7ef122bbe9307d906287a5b8001b11ea19c0534568d894a33a95bdeb413071637ee1197ba2ddd07dad07163b4e70830ac46660e16e001ee312946468c7b0fa382dc5b80016efcbf8d2a16e0008e8b74a9, 0x464001163a13706e0007a04628c4007809f68c40022c742700e0000f368ad15800da4a2115800da5b74fe9fd001b436776cdfdb23656fb7a6f5f556c3d4fac9da9c93fb104fe80017c232a11b11ea19c0534568d894a33a9, 0x7525187ac0817dd9bce79d1e232369f9ff74b1c5f0003621c43380a04cd15a362528cea47ac0817c5baf4de0f70c30fe0f1bd62cefa5623227218ae00bd87f4e93344578d0cc1c04626e0cda3217c0037ea3246400368549, 0x323e1cfc652a806c4002de0ce02813346f3fee96396e00019c0534568d7a56f7ad04cc6d98fbb1ea3f3de0f1f3fee8a5ac71f80038214b2960037614b296003dc8f51ea003762e51ea0016f7ad0ce029a2b46c4a09838b1b, 0x1620c0170007420b817000dbc0b817000e040b817000cfead01762505c0003380a68b781860fcbd6c5413346bd2306450b317deb58d8f1296720e916e362582f67bc6b88afdbe15c01304cc2313f1588cc0001e2720e948a, 0xf716515d91498d2a3dbfae8cc3f000067014d16f030c68d7a56f7ad04c1c47e0c1bd72298a998961ee15ddaebe17f7db89dcd00b8bc1b1324c59aedc005c0025641e4260eb2a1b1000e841d03a00129c1334698c0bbdac1c, 0x4ae22ccda5a001e0220a570012a2337ae4640003380a04deb56f34568d7a417625f923f02b0be0e2450a5d94331588d9538a54633cf9fc001ebba0feb364002929983300036b558330003d1992324003671b23240002b4b0, 0xc027f4f4e153a53052e1c84af4a81ae654bc968006fd4bc978006d0a8a978007a306a0d40068c06a0d4006ec5a497000067014d15a35e9f7664b1282ef9215af030c5bdeb4130716367f254232f5dd04d940433236c31df0, 0x297be0b7265f789980079b4f0994007020680d00025a05c19c0534568d7a45f2def5ac6d988c82c1ee8b75c7eaa451e4e19c31d85320000ce028137ad5bcd15a35e905d897e48fc0ad781860be0e264bdddeb62a96bdbdf4, 0x1b664588decc2a4e660a64001b489c93900019c05345bc0c305f3460e299a60e153fa229c95f433627445a660009683380a04deb56f34568d7a417625f923f02b0bebc1cc18607163695c1a01611497918e651b77d0cc0f0, 0xe600b82b7c91f8969321fc2dd31a547bc345ebba09b26630106d9990c622ef82573360b80026405c19c0534568d7a48a1fcb29ea0fe0004b419c05026f5ab79a2b46bd20bb12fc91f815af030c17cc6d320c116699a99d38, 0x665ecbd98642c17d3d3e651163f000741f5c0b85f2def5a19c0534568d894130716366ca0218c8fc6953b8b1b7f6cae3856f928c8b0326f744530c61ffe4719b74e31f80005f2def5a19c0534568d894130716377a6f030c, 0x14d15a36250e25b8d10fc17cb7bd6d38950630a5f9fa547f00049bf926880002eecc2f96f067014099a3071636307efdeabd62cd997b2f61ecf326002f01946d16e0000bbb30be5bc19c053460e2c6c7e0c1fbf6cef55e2, 0xbe895fdb835a5c884007a53f87f00077c4427f00000dbd884d8135b4357d3db9a5001ee4b716e000fe17c96e0000b85f2def5a19c0534568d894130716363f0b71a23f81590f47834a2153bfb11f8001e48b110a21400067, 0x19c0534617c0b8d2b32f1771d8d8715bdecbb37dfbc5304322573560007e02eecc2f83380a68ad1838b1bbc3cc304db2bd5c8b0a1abf70e4b167e22dc48b01b3534a9dcc8ce63f888586f55eb19a3319a5000e48b77e2, 0x4c1c58d9a5665ec900f8b2c1ededfdc7118c9bdd542c3e6ad8f1df468217e4885001d043380a68cd14d282e17cccbc5dbf64d87ee3fba1f8c6fd6ade403edc38fb2162583b37b863d387368db64e77d8ab1600b939979df, 0x34a003730fc1f8003df5121f8001cb8be17c0036caff17c001f39dd10a0003380a68ad198d8be05dd98428c1fbf6cef55e2bd62cd997b3f16c5af608cb7e016a132641d87f1a0ab05c0007e02e17cb7bd6867014d15a3625, 0xe1bb88d2a95f8819c0534568d8941307132fea2ca66257658304c4ff5491d997ae911ef5d4d48356000177c4f8219c0534568c1c58dde9fbf6cef1766bd62cf18b1562cccbc58057017b197e4e6b1729a7e1f10a2f9930fc, 0xdbc6d4da800f806d4da80086541cefa21001f0cef9df001b64ef9df001adf909df0000b8389ab700697e23daf82c6f86ee252a91d69b3249019c0534568d897deba989d523d77dc809cefdbfd1577387fa1dd000c6c177c1, 0x1ee41702e000e5c1702e001b801702e001b6c1702e001b76c202e000c6c33871014d19a2e2505db89ed70df83f10d2a95356e01242475a6cc8eea213266d51953ef5df72025c7f6ff455dce1fe80280044ea9677d19000, 0x1f00ff1fe000f9cff1fe0013091a234001aea4ba34001bc094929001b0894929001e80ee9dd001b6ec71dd001e8002004001f0c02004000f9e61004008003e18c4188000053c90d4694d5800b8d71da39a5001a303506a, 0x4d2000171ab0156d86200434bd56e05c65e8d1f8a345bbd7a0eee97665e64502c76de4a6e82344b4992f2269327455320004cce4afb16e69785721b504d2003e1aca4cc0032131f1d1879730904c8001739fec2b8d79125a, 0x49091c1700ab6dea1ed7f44d28c8507bd9c2884c9e21ced8948a66668b77af45e44d8697ac1294e4b1d36000db839539000d7239472800ced99805331b6cc7186e15c25c88205bfb9ec7d8f61d4d8001ed741fb9384d2fd1, 0x39eccbcca7c683729392c72535a51a7b7bc864e8aa83725c8867a84464003df490508003e18cf19e001ca0cf19e001fc2f7506003d2a7d4f8003e01cf39e003dfaa64f0003e01d83b0003671d83b0001d0a2c2fe9d800331, 0xf50f6bfa2644649a7aad90b8c0e72166d68ed1593de8bb4589a088cb955093926c5cdfcd41800d371553600001491d98db6f50f6bfa24805c9a793232f7a281362763b14a4d2f55b2171b36af4e28d153c327bbd7a0eedda, 0x68b6c6df7160dbf1ae7c3a25246bcaa32001adc3686d000f6998db6fe891fd44e14900b934a88bd1e69a3929b7dc5bb0dcfb9434d8f797c7e9a4007062c56c6f22f4a9741cc9a88001e953726e000cc52424705c6ac055b6, 0x4c924d34808a9741cc9a83000e5d34a69001b6534a69001b2f5f6b8d6f9ad34800f80991320007cfc9532000f403746e800f863746e8007cf3086e8dd000f6805331b6dfd3d4247491b88171ab4c88c941b1c3b138537269, 0x8c9ed00a6636dbfa7a848e9206eb1c0d4762dece164bc5be8a6ee2aa0c949a8518a3ae59a8001b89323656cf87b8bbca92758094a8d51c001cba8d51a003dfedf51aa34006d97cf47946800081e69a2324b98a30006e2, 0x1bcd49a93001ddac1a93000f9cf89f1001f00fa9f5000f9cfa9f5001b891083951f0908da92000f9c8d91b001ae22428f001b9129252001b9529252001b977821f43e000a6622f3339546000db2530a6000b8f76da2283, 0x22a00336aedea2c2fee12979202ae33cae8906529676ccc87da23da22b580f8a97526a1c059e853939d4f26d22a0037826d4da0037329e53c003df52853c001fc2e85380036ffa550ea1c0039050e4c66ca870019f098931, 0x1b7d36a6d001af66826d001f71e4f514e585c055c69c24a48aa6da0e77ca540552432ee8676ccc454006223eab1c0419319752d36800f8632c658009c24a7ee3c9c2e02ae33cae890650fa52ced99ae82923eb778ee915, 0xdc4a3d0111b2360014e03651e0d80022c7426f14e000d6e1fc3f800c840d85c2e6524001d083606c003aae6d4f09b4bd97058ea1e0c0b5f680aaf226d000e841502a001b785a8b5001b705a8b5001b7d43a87001af665a87, 0xb32aa554800db2bbd54800db2550aa000d7c550aa000eeca9954000d97369530004e5c98055debc8c2ce7fb7c208d39133254b234679cf001b9952aa5001efa8daa5000f6b711f50fe0d88df810375a152000d1806c0d800, 0xdc827d54800c849b1737f35480032171f11f90d3680001571adb755b2185d465da507f71e4f514e59b7215c022a9da94a784da43894a9239e73c0027654873d54d60b36aace78007b5b881b11bf0206eb42ab000aa0aa59c, 0xc2e9c993dda506f25461cfba150b332871199d88aab36deb1fda2a91974b48a800054e4d598004ed9988767658ea1fda28700002ae35b6eab6430ba8cbb4a0fee3c9ea29c8e7a6d54999b3b36f58eaa465e978321fce7800, 0x628af4007c309c13800655c43a5cfb0806819619ea87650232a15c48a5f715d000dcca1d43800f7d46143800f807d8fb000d9c7d8fb00064ac7b0b9cf00130bc31a80008c9ed00a6636dbfa7a848e920d4755b2171ba8e6d, 0x2e4002a108c89c0ab2a9f66810172c27621c98e99abf94f06d581725805c800525580b000057ea76b00006be2e45c8003a1560ac00052557eafc0057ea68afc006e44c698c006e54c698c00621bbd89185e0ce979bbe5646, 0x5906f4e6acb09c00379d0059600185b0fe52b20004c2586b0c006ba932b0c007b9574ae8003f8f4aae95d000d9dc715d000dc088110000dc0ac158000d9c669580004e59571080a57413865c11cc6af4fb340f6b960b9096, 0xd85b2f5f0c2d71adc48891001652e1dbbb88204c031eba77504898a6cf0b8488004e402998db664f95597115351885197a848e921ed6e22e4ac1102a94a4aeb1204e68101608e5821d509fd88c29920c11b28b62b0dc95e1, 0x9d6f4b97166cf751e4ad1c4924db790e25338427000a842332aee237a7d9a010ecb124d34b2850eb44007c0d586f4004c2f1e5c80000a6636d91911535073ee6b27caacbb1084e792246a1663118af5a065867b20c27000, 0x4648c8007be4648c8006cea1541d1d9f3833da519000de04bc97800de73bcb90007b40286e9d84dd3848a8007b402998a47b6dea3fa1153501386eb1c3b1c5670a6e09c00005331b6c8c88a9a839ef6bfa7a848f74ee6b27, 0xf51c9b711729ee8c86204652a8a4171dd13a4bd1dc19fb88c8007be9008ec007c308c118001a868d891ed7f4f71ea371232642a570b3c963d753cd326464001d1fa268c0b8eebba25fe69193c946400372232464003736e5, 0xb636f9197414ec438cd1b49ca4be0cbc908d52ddd09d43068815232001494da1b40015fa9b9b40008b1d0d25334668006e03346680057e334668006ce3346680019a3694dccd0003516c1a3769c48e8fd1542118f6bfa7b8, 0x5ae0000504ef51ee1ed7f422a8caa108cdc4572ef81561eb49698000ea58afc2d2001bcc0a815001a335c01502a0021f8159f4054006215607dbe499ac492a1e52d1001508461a8c42f6bfa7b8f516c1a37a2747c5312769, 0x545890c2de0009dba09a8c43ee3d404edc402b127694a4b79d195cbbc1d56ffc93352a1e52de001ae21fadf0009dba0d4ba54ee84ea183440a96f0000146a3a0a7621cb45ed7f4f71ea1e4ad368de89d1e24ed339497c19, 0x598b30006e54b696c006cc4b696c005421186a1ed7f4f71ea0276e2015d053b10e5a2b5d6f0465ca05574162e84882d941925eb5c006f39f4ba000346f44e8f127699ca4be0cae50009d9ed7f4f71ea0276e25bcd18fb015, 0x1ea3dc3dafe8457319a8c42138ae2cc3ed892ef60bcd0c7ae6b276579572c33d598000275df2b8b5c057a8f70f6bfa1154649caa108ce4db880aad30ea5896979a47696d6609d5bcb30006db5bcb78006ddab4b7800397, 0x5d1149102e500170f8a2cc0006a1ed7f4f71ea02700aa8598c46115464b31a3714c496c6df2d36177b18a3395ae0bb01bba464003126216438598f5cd64ecaf2ae5867ab5c00624c4377b05e6863d73593b2bcab9619ead3, 0x1b3977aef001d88f9af250398ac0a04b6ec9aea5d15fb8c945aea5de000f9af25033a575000d00c6d8e5d3ba0a2d7ea049d28100004e7b402bd47f435188519715598c7048bc9fb8b97127694a5149190007b5b88fb080, 0x408c9aea5d15fb8c945aea4080017c80a464138b031cb8d607313c93576dee3fb0e88f28719ab0001d7032f9000139ed00a465650b031c4e4bbde4fdc5ee1d703232000aef3144f81e2757b800f72bbd778007f1e9577aef, 0xf71ea11900ae83f71020ddfa33857d000eab71b36b27bb4a0d02000464139ed00acc4582c0b1c4e57197c9ab5eff71025b7b8fec3a23ca1c66ac007b9408810003f8f4a81102000d9c81102000b03653315b734a7cd79281, 0x4800017d3da357fd3dc7a846413b7100a4083758e06a3b0457cd5b052add38af932c5c198f5b14c8d1d7a28cbc97794462036741d86a4052f580c9e152644c8006dff7e4c899000de15f89913200130899132000f68d5ff4, 0xf729012000072ec0120000264f257d3da357fd3dc7a8464138050dd6387608ace1b61c5494a40b7d897b0a8863d881d4fbd832453cc94a574454005cf460a200004edc4760993c9357ea18e37452b6c11926468f77b93b0d, 0x9d7415226d09c00005232357ea3dc115eab9b593dda5197189904edc550b3188ccd0e4b916342b8c2da3e15bc29684496245e13800642b8d703a8b475e8d15a0dca46090130b66ba07af21d42ccc2333b31f326a1d46000, 0xf44e8d9090ed2f01063a8c0019b7215b9b676e8d5b1fb9990d97b66b977699e617e74d19a5e0b464002ea5ba63e6ac005b9ba09b48adbaba2c9899000793f7152115000029191abf51ee17d132792457aae6d64f76946272, 0x5197eaf0dee112ea5293188a37b14aaa45f4cc3792ff05cab547a6d001a6d7faff0019fa2faff001b912b2fa0008b1522a4001b90cfaa4001b911f2950000282731c4e44caa108cc856e6d9be5665ec18fbba2b990e0c346, 0xb669cb21132a8599b3188cced9a1c9232e458d185a6dba76f94633263e572f6643674d32f7a6d0018d3715fabc222573ba968f830e5aad518001c900a09cc7139132a8423119722c68c2fee3c9ccd9db215b9b67b8936a30, 0x516a338a5b97cacc8ae5df61f8d1a45ef6bac0181e50244c180030b61f8b981800dc4c51068945d4c00006b8888ba8007c041a834006ce41a834007b9518a30003f8f4aa3146000d9cba946000f4aa2d458000141398e5b9, 0x60e0000504e6396e6d9bdadc574edf1c66dca2d4671460cc1d982c8c18d22f7dfa6bbc8b1a88a6187f98ab1441a2522530600180f2812262a002ef5eb66ec300015cbbec3f1a5fa690c1c0000ab7cc72e9b6e7b4718275b3, 0x752949b87f9446bfdbb000dc088d11800de7411b80000141398e5b9b67b898a20d128c1d8630b6a77b2253325ce7fafd635e44c1c0000a09cc72dcb0b110226f6635665c8afd353001adc440880000282731cb72cc387300, 0xbf59b9a8b7c001a303c879001bce7f37b000c60916006f4002f65df674de40030b2b97b19d3780000282731cb736cd8630b6eccc8ae5ec674dd80004e6396cd8630b7b5b8b01b15244c6012a0a6678ada9e21e457eaf0ae7, 0x1f0c7d8fb001ee57e2fc000e5d7e2fc001f71e4a6d0141398e5b9b669c9ed6e260edd99870e6f0de587b03c68489bd318ca0d7412a0a6677357537bc421e4ccb7c1c6b7d586223351393b09d808c1c0034659998c3f74b, 0xe44c3efab7d001b8844ae745edf00026d60c0282731cb72c878733060f7bded30b61ebf31a7e2691fe6e6b586a23ed81dee628c9b2366ee9798eebb2a65f8f47d800244de98c65412bc607d8da54b399350fb000fe07d8fb, 0x700003ee3c9cab961318966fcdf800348b9ad45aae55c8b9633726312dd2dbf6636fe0034dc576fc00027307bde9b5837dc7920298e5b9b66cc3873211f77b2efb14630d1bd160564d879be62e6fbc89dd60f89cea47d800, 0xc4383307346f44e8dd4aff3d6965bf800dc09652c8007257aef7b5570150b3308ccece059e655cb008dc0000ccd9daa108cbd77bdaab92c18d19a1f3a696e0491318ca9929b2023c7ae04006037de1f9c08006fccf16660c, 0x616b2187ddebf0d18fb0807cab7c7d80009d7bc0531cb73b89bfb14bd8ccb02922c5795391093419ca444ae7894830007c0418830003e7418830006b712624c005effb8f26d9bdabd6225bfb92e44e02e69c66dca2da628c, 0x6396e6d9bda4da3eedd3e5664c19839c66dca2d46300bded2305b0b6f83ec0004e6396cd831c67b4db945a8cc498858035dca79419a30000174eea32660e003713463ec2016fb060009b40504e6396e6d9ee260cc1c7da0c, 0x3d6c00003dadc4765b728b690a31c91ebbbd8d1a31f610094fb660c5fed3d102593d600379d024b20004495c698d1bd13a33d7da52caff3d600099542cc623334232600001bc30c4da003e01e43c8001f39e43c80000504e, 0x1f67919926dbde9c8f5b4cc844cb21d4263e230f58006001398e5b30156e47d9e46649b6f7a72bbcd1aefb0fc68dfee69eb2659a331b81000d45a0655cb0df994542118dfc0004e6396cc055b91f67919926dbde9c983b00, 0x12bc622512137ec00007bf37e6fc007bfdbe48490800d9c484908006396ead9b0cbd77e302b1461fc889162b4180000504e6396e47d9e4b66cc936def600e0585dec6287aee9dcd418e0336b513d6001c084e6396cc055b9, 0xb2998804932679734e336e516a307d8000141398e5b9dc43ecf21ebb7483185b00bdf7e9bb7226288344a6356a7128ff0fb0001380531cb723ecf21eb418c2edd6e2112b9d803766288344a44a60000371605244c6328e54, 0xde4dd1c1800db3c29c1000d9dcb9c0800e2a4f59e5d6cb175db5b8000175aebb6b6db961bb0003d7c56d9db960174ee6fcc678c8eeb5b0686d4c001c66dca2d46300001741441eb00198b90132000139ed00a6389cad98fb, 0x2dce0400380dc46f5ed7153d6c0156fe8264e0f1fb86c3ce0469db1e2c2fa859d9f8edd1c1383001b8847b6540d0e9c3000f80819030007ce81903000e2bfa156bdafc1388f5932dc5d85b3fdd2530ea871d9703f1ed8b82, 0x70e001cbb0560a0036cb0560a0036c85a0b40035b85a0b40037150b3bebd21bb87001b8998383706003e0383706001f3f1a706000053da09c3eda99d80d43778aee2fd0ab7f01bd9c4e0edf381a1dc42f7b0d4d7c3ec8b92]
private def sub_c_0_5 : List Nat := [0x37600287f811a29521c40660a2603dfcf542dca12388252665c538b0015f9c538a00130ab8b8a001b7e69b88001efd50aa1001adc3d87b001b7e6db05001f0c688d1001b882d305f22168006e238cdb9c39eea1e16982f91, 0x1ae06171b71e00371326f8de69ba38271c003711c66dcd21c9634e443f1b3fdd874e34006e2b976f9325de707829c3e44717c5ef538c7160032262063ee30003872655808a1ee0b4e2dc58007166ec8d305716003df9bb, 0xf9f665c8800c2783f91390000028270fbe2af69a98dd0d4761c0fdf3d6dd9c5932dc4d9feec3a3b2e3edeb8364d7aef55f862c34da8722c0a08b16364044001b3dbddc4e3ad8e0ac669917a34771ef96ef1b3ecff3e0238f, 0xc7e16be84e451c002dedca6828840000a09c3ef8a9eb7b4d4c6e86a3b0dd9c0fdf7164cb71367fbb6f61d1d9376e3fee022b6382b19a645e8d1dc8bba7cae4374221a9664c11000dc49917a347bbd7a9c83e56e9d9e021a2, 0xf9d8f61932f67afbdc179ac98489c88007ce784f0800f80841080007ce841080000b543ece1bb730003dfaaf55e001a3026c4bed5d4b96001b73923950015808a1ee0b543cdd91a60ae44003dadc4885b3a8ec41c5da21ee, 0x1ddaba398000028270fbe2a7aded3531ba1a8ec376703f7dc5a8eb63895c1ddebd6c59c8b26bd58159a364ca8e4400386c40e46e50d36d78f5c880051d897102527536c5c36e217cc8ed839172ae5be79b455ee61081e1, 0x12e8459f79173c003e0211422003672114220034609712e002e50d367d8f5ce800b616f591b9b001f737126468fc5de5493bbd6c2b01ee4284a5c1f67c14e67e7ab38e8e20ccb99000e610fa7ca5539176b99001bcdcc398, 0x206dd1c1103001b9881903001ef881903000e047d80a3d6f68273531ba1a8ec7dfbc5c55bb38b71a08b1039170c4cb71399b63895c1ddebd6c59cd8b373a2f991b9e67ad0b25659245f37e73efa1edd0ecb91001b8b1ee3f, 0x130d13c8db1b7dc59081e170c2f9ba172c7240c36ff2fb914671aa4206003e6fcefa13906e8000143ec9904e7b5b8b8a9eb6a6374351d86ece07efde2716e3411620723730698be1f876481f1779558146822001b8ad8f16, 0x207508463dadc4374b936d130843c89720003ec273dadc4029085b14c87c71228dfbee1dc5a8e420003f47e09c4a34006e2706cbef55e837a840006e2b97965c336765187af51bd2e4000993dadc4ea52933dcaa3772cb6d, 0xfe440c007a0420840006dbb26840004c242e5c8000221f6139ed103b9434db6972cab9646e903001508466e2274ca3125ea37a5c800022ccd9daa108c1f613b7100a2065cb2a93a651892f51bd2060000504e1f608b33676, 0xdc572edf36de9e261324f7f238902f9f151bf7ef570f7ca77e1921700034d185cbb7cd10b900004599b3b00a1f64c8273dadc440d374f7b676e7a7a2937ae0ee5dda2e57a1c339bf98ea5293a36462fa0ccf525ee08eea10, 0xced75b33217001ee42584b000e5c2584b000fe02584b001f0c2584b001b642584b001b2f466b8d6e12c258000455084600a1f64cb31903c859a1c917242ee1b21b4963f784818000143ec8197226408b31e687259b4273da, 0xb676e51484b9266f5c1dbab7df71cdc197460b89789d3bbdd0cc84b00008b33676a84230050fb26413b71103188011b7db3b73d3d1484b37ae0ee5ddab757a1cdb4342ff71293a305d0644e92fee8774cc903001da5d4b3c, 0x3edc31030440289904e7b5b8befdb3bc49b984a8e7258d1b3fdd614d43915bd87590b9d1d971ee04003dadc590f1e9ddc7edb04ba11f22a38001c66dca2e719dd00008b336764a4ea6a108c0143ec9904edc43100236f, 0x737f720c92f70e84145897c7e25c006e268625d08f9112e003c08be4a9e55c3800dc43ecde84b04599b3b25275213805367fbb6f7e643a68f6c5c1885bbce3bee45134173586def62cc498a9a0001b80d01a0001b38d01a0, 0x42000372a6034000025822ccd9d9293a9207508460fb09c029c08977caeea277dcb98d9d935bdb62d1c4b8001f6e1825822ccd9d9293a9206139ed00a340a39374f7b7225dcdba312e003711bd70cf6a49f61b6390f1edcc, 0xb4000258221f613b7100a008dbed9db937ae0d14de800800081822ccd9d87dbdadc4029d4a5209625ee5dbe443c5e499f19ee169b94e4fb884147366c7e37410658f22db025800d1808010000341147c0f1fa1f90b221c6, 0xb677a9c0a6e718c7ceee42008003336767b5b88dee24cf4ab7f411951b43b9126e9ef786dca29206000259030443ef7100a12ee19c0e1e37a25c003dadc572edf05a4c8885b3624ba7883f026e55bfa27109700187b1eb3f, 0xf97d906a0016cde4846b74f9500b32f8beded81a2f44e8e9504b0003ec2700a008f24140460d56cedcdba60eccad83a368c12da3dbe64d7306997217c7187e0040006cf1204b00008aa108c1f6139ed00a0960104b903, 0xde484400110f8a6cd080000961aad9f267b440dc102a3674a6cb111332277e4d9bf69394f8a2025f06481800f7d22cf8800dbf320d9800207e8958252b61bc943ab68dc40c0052ab371384eab634440c003a34d2e6edf097, 0x2063110821175294a49c1936866897fb45868a4e73924c073533ce8008003d2a674ce001fc2c94c0001161ce39c003e19ce39c003df1ce39c00353acae4473a8d9ce000e0863c0e4520033b5e1e444673d6245a2d1943db0, 0x206003a23ca12e3ec0027efba8084b800bb576da204e0016cee320434bd11e566261008825800d85b2f5f0c2d71adc11022001606db9760ed0a4110000141387d93204550b3308ccec013a0a763b043ad9db90961aadd097, 0xb75e0848f9764f99b31e58ceccada0334f94af72a3333b000025b4709c40ee5dd36885d8cd5ba34a668003327cbec1935be68fd11e50e334a00048e6264ec7b3699a000246ec33c122002c0db964ec7b36976000d1db38fb, 0xb9b768c70986da847c122963d86ee8f1f4fcb2565000d71b2e182c900172edf34451c0019a33df959532ae4b666d1108d94b7d6e914b27c2f7358f2690008c1b3b1eba88a40034465f6c50880063802ae65db3356c6df326, 0xc439d965666b74846ed5d76789a4003146380298c3396d4761349d80009a710e76ccca39655ba42376aebb3c4d20033b666c42b2968b3ccaa026eb896452c78c736dc377538fa7e592b2800676c439999e5c85a20033b666, 0xf47b795ab8b001b442985300030829853001bd100200001bba8b387000518576217020019e327b28dc80000a4d2cf72aba951d94edcdba60ef94d2b32f60846ef95c1c776af5e2e794cf190b5cc87835aeb51bdeb280028e, 0x5940000528e0089a59ee55594dcae6dda4237bb01f82662c887afa8452c7aef95c0a790d000006b83ec29ba9c37845a48530003edc0897da6e1d005150a7e521eb8b0c0e3429800ddce35c6800eed685c6800f4618030000, 0x73ce78006f4ef6e780019a722e6400332b637502738f722001995b6b72c9d8f66d71e00198332c06e380031c01480181ddf70e80000387b72cc19960370e00198db6c06cc908db1bb4c9f2aaca67b885c3800caa4e9a25d7, 0xe44e4b0863573e4aff16f8ff2e99988c14cb6da737b874e0000200ab676e599330c0b80dd2ba6001b4b9cba500022bbec2d74800199e21b28e7fdc7a8df0e83fa3a2000c05053339cf88412b9fdf0e80000e473ce7c0022c, 0x63d90b21f1f4fcb25d6000c9b93d95ba8000c7005200c9aea2ef95c6077aee65db756cad00000b72696f75ba61eeac00200c9b94d8e00a71d6c6dcf44794cc6f5e03732c2dd43a8000011d164f6ab8c1d23a77500000200a, 0x3199560a0ec75c0034607d0fa00005347b7d6c5a3321750d09d6372caa02736b3d5aec78d313adf175fa9a11ba97b9a8352c22eb00000470202adf5cdbb46384c211bdcd65d67227258d5a416efc5858d6fe8758003c1229, 0x76800365cd4768001d8bb2f55e49d9800dbcec9d9000e04aa9d9000e05cbdd8800679956eb93a75c0000220068ee04055beb62d1b29a72638eb060e03e0cc9bc93a9ed39daf266675c846ed5d76e4eb00064fb99dbc3ebc9, 0x400d1d9d5b1759816f79a576c84726e4f654d56f59d800002900347b63ec1c7346638012ed3b6c9b731aae2ee44df70787376c0000531cbb4011c0db175d886e1f6967b50b2a88c6a2ecf05e0d61675cc2bb476c003bb3b4, 0x71ccc4bb603c9eeb1dc1d80009c98e004014ccac0db976cedd8f3311e590f7c360fe994d050259faee0006d576eedc006ba8feedc007b3f51829db0006636d9995b168fd11e5097ba7d318f31fba0232a13ac000c50051d8, 0x77825dd4e1bc20d25df000bd802998db6f7001060ed3776f2ad8a779cbe66e1e0c39f98ee6f4b64ecbb376467780037a78d776002e9f4c63cd26e8392cc79a1dc800638010053143b16cee05c6096d1f7b31860777ec8387, 0x2840037614228400292bc578a0036b55178a000025ec0156c5980c16658253bb81639719396f6e44f05c93c3df06bcd35c339f98ee6f4b64ecbb2366e788001cff46c20f0c006d577ef04006ba904efc0000abd8cc6db3b9, 0xb6dee0020c14e4c71dca7efbaef9a3db1b8ce05e23324eed18d7dde9f3be3a33c1e826b3c906031a645e3b92c6a4aff11ad913b4c7fc021fe00061900912f1c0000443cd19a380afeeea428769c22f14d614235800382142, 0x5e6f200000a61ec710235c6169c80234768ce06ef2d734dbe3a31027826b2609a1c6a408006d5e866b00031c0157b07fdb974cccaf766cc6ad42df347e88f29d20ff0017b18e00a6636d9d65ee7723fda80ff0017b005331, 0x638eaef730ff04ee5345b168e3ed34000014c3d8e782408ee7d47b86b8c2c021021f614dc0b304ef779e43cb1867f5188604d0f3534000dd2f35e6800da15c9e6800f369a1340007258d66096ea2af2c007b9790f20006ec, 0x4d0eb1e7e347a0f49935b168e3ec7f800ba7d318f31fba0232a13d2000aeed7581bf8c7f34326c88d75a46307a00000531c758c2d87bcfcc5605935be68fd11e502279e000053ac009ee3d43b9408c9829db168ef3c0000a, 0x1ee5ea3d4001bb1823d4001736e065879ecf2ca3cf001736e9e58c7ac9d90db979e0018e00a1fed9edf347e88f29345b9756696f65eecd8e99d26351fe00005367ba6c94ae5ec69d7bb1a3d27a09a00031c0143fd85bab, 0x8b1edbdb001bd36773e7b60036aed6a12f640031cb9b702e600a616c0f1a3cfc60d4404e48cb19b9a074bbbd98d95dd7b72ca9ec000b9b7000200a61884d813cf6d8f59e78007a9f4deabd6001bb9eabd5001ddad63d5, 0x604d831eb6c7acf7800004b99bd9e4dee4e4c70055c0b9af62f6332b63606dcbb6e88f2bdc327662eddece55c9196079142681be1fdbdbbbc69bfab55c42a03180f31ec095ee3dc001ba6533dc000e507b0f6000e50798f3, 0xb99bd9ee38fbb593ddc15cc5c84d81360c7adafeb7d87aaf7df016775ef70007042ce59c006ec7c0f80006dc1acf80007767bef7c006cb9c0f7c005ee008029ef95c664e3edcb3171e0031a62e7bd8c1a4351cdaf7c00213, 0xbafd2f31bea0017b98e00a2ecccbd815cc698b9f23e8c60d21a8e6d7d20018e5b34e401109b02618ec90d3e6f3859fba3e8001dd9f33e6001b2e6b3e6000f8da431ec617f1aebe40019b734327b5cf8c005ee4e4c700200a, 0xcaab299ee217b8002f700ac68fb59932db02c9f2366ebafd2f31bee0018bb1a00401577df6630426c09867bb1ea869f68006b0d4404e46cdd75fa5e637d80000531cbb57badcb32f60572efe34c5cfa3183586a20272366e, 0x119ecdf8000725835a933ccaafc00031c0157b9ee347b636fae3332f60d1af630bc698baef321c86fbb183487b0cbee6bec7b8000023b2bd8c2d09b027d08687abee0017b98e00a7b8846ed3e9b80fa9f715c6656c6c0b27, 0x66380eef3367e80018e00a7e0ccad8db968fd11e5331bbd7ad9b5ed6b822bbec2d7e40018e00abd8c3ee65d4423768bb7b0e0cfc1a3f4479438df8000014846ed35c009719c0bf07d98d7b60c36a59559e621b86ea6a143d, 0x4ef825065de7ed05a0bc2d06bdb31abf4001dda0bc17001b2e6c417001ee0020c10142bca8a31262fdf0620455bfa28ac16000e4b1a7227ee003d2931262003689512a20037a0af15e0036f3f67ec003812b47ec002dcded, 0x1ee560ac1001bb960ac1001b7bd1f76582b04006ec582b04002c16ccbcd6080056ad1979da95e6003dcafe5fc003762fe5fc001f931c014d1fa23ca7e8c3fc15bab99751a231ebb59b593c16000c700200abd8e91fa330, 0x696d7db062f82c0018e004014fca0b5b1b7d719c0c23793bdb9130f7ef7b19860941977860fb868cf2308426752e7d67432df1454369a686be60fcbf2001b45672ce001b576b50d84c003c15baba8c7b21afe644b06ef423, 0x579be215c2c59c59e136d30a10b9d9ba498c6bc883c3001ee5d0c2e85c001fc76a85c003bb42c85800365cdc8580037742b856003bb5aa8560036f2bc578003812bc57800185dec0156c599330c136f98e3c4ba8c7b21b4c, 0x316002f662b6659b218000638029ee3f26177b1e1b47e88f29d23a7b99751a25da2eccc998609b74c7993e6d85c001f930bbd89c98e0040156c6e3381664cc13be09c0705b365bac0af277b213604cddd2bc1bef8d5e1f7d, 0xfd0d1a190a0bbdfdc7ad2d860002f75ccba8ca108be4cb2f9000272638010055b3b730c185bf2bddca7173e5f61801f47b3ca862d613e6765edeef18c68d731f52113160036f2c2584003812c25840038218b3160035f18b, 0xca29c98e004015800b17b37c8f277b18c0e6277dbe21860fa61ba11b02f618f38fc8793db038f000c2f175ee638fa597bd871f93df6b60c870dc0064fc7ed75f680063802aed3e97db701f48004e4c700200a68f719c0bc1, 0x7b0002f700a6636d9dc31ec6190da63e400062dc7dec014cc6db7b800830728bf2bbd7af94db166d9518120a3a4f600018bca20100530b7e57bb1738f664cc6d8d8176d77bdc336ca8c09051d271e00185bf2c5d8d2f718b, 0xc479e5898006380287fc2e316e3ef662b6636d9ec3c3e44d1ee65d409c811a91cf6799547f8007b062dc7dec014cc6db7b80083053931cbdccc9c8ef676ef64796f87c9702e69a665cc9f10e4a0e6cf6ffe01cb0b092e3d6, 0xba1c150106d11a38046800d1823446800ca2c0509b91667884e7dcd65cc9deb64acb0cf5e1800b81d55b06437220000531c6636db36b27bb4012e6204723745b6c23a859998588ccecc4f15823c94c4c0067d6276c99a344, 0x34c6bce7a65000011eddde0158873b333fd1f1f336543537419dd156976c47027734f3e4aabc30008b0700e0001b90ce0e000048b2880a6636d98f643f7001060b2568fd11e533bca8c05053c33a49de73825df0e7f3b666, 0x13c2780033066427b04dba8ce440926f5808278006d2032f0c006ee626c4c00776b4ec4c0072261f8ad3280063802998db663d90d89922ca2236d8dc65909971588d000488026f65fc02998db663dee060ac1786e7f7c265, 0xe74ea5a3185766f61f208d001b4bb8be4001b2f5c42f7b00000238163802adcb32b75bd9393c1b7c71964330b67fa180426df050ba3313717fde23bc30dbe844f155f562780022c13c278006f413c278006cc52830b5eeb9, 0xccd9532add712bc604b32c31d0b9f4800d97ae218c2e000ea5b989e67ac4f2afe86a3831f4800684cf72509e000c700200a11b6cedcb326609dedd20c244b2328a65bf44acebb4cc86d75a4602ca8cec4af1870227b10e0c, 0x865be0369af404ef1de0002440137b00ab62f659dad4ca87490542f001b456a2d4000c7046dd4244994026f6793736e000aba69cadcb32591ca6fd12b3aed55f4e3dcb0d2d9e351e75831f4800ca2010053e9c439d999b3c, 0x6a82340022c8630c4006f4ea90c400004015886e1b9fcc7be3349afc190c00000a6636dbdc00418248932e51decc713bac8e538ada5bbcc42ccff42adf8f952729a9676554d3d151c0ef000004e0ad9460ef6792519d4b9f, 0xb9975211bf04238d2ed3e363d65004b3c7780018e004014236e9dc0b9b7537b122ca2995f4b3165d6d860e4af70c9f36e6eccf0bd3bac8e52ef315ba0ca8cedc0c3034dfa3e3ef89ca6a5cfc312ab4573b63d1c1998d3dd7, 0x7c6c8595e3d267951f7333c938859e9330019444af181b4f983906d5859261844d8704cc998004590c218000de883e18000d181c839000e09d9611800bd8c3dbd1226169b6fc6542c5ec04af181b4fa4005ec616c700200a, 0x4408800651ca8d7721b226c17ad6100011a029de122267946c0fb8f510bc9980011ac700200a245945f493364590d8f35db280258033cdf176b2632a8638f499800008235f4c2376448b28dec616fdf7b3c963802ae9dcd, 0x1e0281bee001e6d44a89001b4bb5ac20000298e022b736cc46dec617732ea5ba7e0f97d8211c6972eed3ecbdefa186321c86d7728fca0d38846d33ce3191c9980011b7b185b1c0144cee05c668fd11e533b58448902662, 0x61608ad9db9266489bd3f77d308d61654bdecec4af18b7c36990e43691735f63586a2ca83865885c63811000d6e1c038000ca37b185bf761e0298e5b9b66011f420a6678ab10b9f0e7be2fd2c204aa25f72c2001e81f73ee, 0xb72696fd333c43650a33a973f0177c2a904a257eec3546790a5b1d98a30c90b2c28e8e83ce3a59fa254006d2e58b080079b266858006cc42c4cc00594b7d74da3b5df3185f0634f12a001b233bb7c2340031c00802846dec, 0x14c701119ab7d6c593782b7412c46ddb122c9fcbe66cc796323676656d019a2bdca8ccc4880001408846b1c008f277b122ca29972a095745702e335de8840f215d0467c7f33435cec5184a8004140137b3c94e4c70055b3, 0xb74d9c2588d008d095e869668d7905e21c74bbe18096df042084c0d57a0011620b4160037a20b41600328e5413cccf10abd0000880531c12a66adf36709623448abd668cf72564b6da24400621c36d7b28e54666af400095, 0x35eb5c11000638010050ff0442542599ab636f9c0b26b75e0bd409168caf6edb27bb1962a16666562333b3a9f24ecd613a01fe0036f3a0740003be3a0740003723a07400037eee9ebce8000091638254050223356fad8b26, 0x14c72e35b33b02555edec606e4481bd25ae0018e5b33b03fd3b00ab20ee1d62bd000f2ba23473b02558e5ee61f7b1fa3a474e244001d81fe9d93931c0080281109512266825b46b636f9c0bc164dd1add782df1ea177ff4, 0xb72c91d63a7000af4ec0951fec700200abd8de136b0361efdd4db025aebbf28bdc757eec7aa1a740001aeb33f30bbc00594bf8ccd6b800dbca6d4d8003b02558e00ab67719a389157ab5ef615cb037f187bf786ef415e800, 0x6617b9d2f226a18d5d280012a7618e0040145d9d3abd71ccc2f70917bce97915be6a18d55e8003b0c70055cdbb576c4ae4f57ae81d3dee123c8987db1b7cf11c733074cd81866356a0d531e8950007607fa76638029993b8, 0x664a6d815ba6e4cbb2c3d657a0004ab1c0080295edc074accac0db964ee8b242bd000c70052bdba7701d28953b03fc025ee1229979130f7e56c54d3c471ce99816356978f5b63d674a001d0a9a5340000200a2076c5c7332, 0x6b0d472c7d37adf60abbdf2ae003821572ae003761572ae000ec31c014af6f630b5aee8181b0fba6f3ef710364d6c55e8003b0af6f609563802825dcc4dab5dd5b2b64f9616b80012a7607fb1c0080295e84bb9866ad8b8e, 0xb636f9c7332660a6ef75baf04305a837265dee324658cdd761eb6634b9d2fe3e0d3340004a9d8638010055ec61655c25dcc334eaed8dbe6e4c99b3809bddee3d41020a655c0030b57a254ec0ff00802981b0f7eea6f183ec, 0xb63604bb3b665cd1d93fb8b808032c3d9536f592e095000c70ec0ff12a55ccd2bd0149979129a724b5da8def662c9edb19a00001005009c91963377d36d8f5ba5956cc6f7eebfd85ae001fc1562ac0013b00401412ee619a, 0x156e4abdeeb758173626561ea6af6387660e998120cc6aa5dacc2bbb4b38c599af9d0c32a957001b5b6ad1333400368af83160000531cb72088ec1a566462df83dc2ae0004a9d81fe9d98e004014af4ab99abdd8c1993a6, 0xa614c0000a639718112003b0c2cae416e2cef881000008e04ec0ff4ec9c8053c163971bd402212aa39a3102e8d7b37c7f51dc3fc0000a044255471d8638d1c48b4420612c273bcba8eb8e784e0000884a9d81fe9d98e004, 0x9c088ec5eef0424587bc40a60001109563802827211bb4c9f2add767b99b3b04e000088055ee09d6c42984e001ea3dc00a044255471d8638012e33811fe409f92686a014ddf330590d5eef269790cf5e5e3a69214c005ec, 0xc5cc2ef8853cd1735a435dc602440000ab02cc804daeb280898e5ecbf8c2f1a0537a19a2ed3ed65e2440035167985429800b02026ca5c767976aedb2f09c000051d80442554715709d60429b266657b1f838f7b808800157, 0x123c8987b92bd99a18a318ca6255a8e3511417027000b9b769aeb2fc9e254002bb015607830044e5ecd8e02209c630786f8664026d7594122c62f630bc6814f345cd690c030a89100002ac0b320136baca0226382458a653, 0x6617b1bcb18c0a138005ae04413af0db2e44e4b3430fc1202ac0809638cc42e5ecbbec518c64d123736ed3486b38d448800724dc9a8dc0b8d8d5913456b387ae5b501220019532bbb41700000ab02026d7022638ccb8304e, 0x63e3a331e1e5cca4ae83221fef0e7c902f923fc006e9204408006d0b0e40800612c1ed307f80068c69b1209500177ed9fed68cde7123dbc0b7bdf7fb32ddf88c60f0df1f83fcce81220001100ab0213ad95e1c12c3c48dea, 0x59d9568ab27fc576b1ab59122000277a8f71c89c9004decc70055c0eaac8b2164346655ddcef86a1fd31a96efc5fe67318b000f24724b52ae000277a8724f2411272638010051623183c37c7f412b702e375568bfa721668, 0x9dea3dc722724c7005603bd0d199b98bb9a760e7e3555a5bbf1515316002ed64f6b2760003276819572c4313160039139261e0137b04e0449c98e00a6fb7b2efb14123ee3d40ffc0662ff6b466f2257123db751be3e3c31, 0x39ee2ee6b2765cd032ae5886025a038f641980d8a646cddd2f31dd7822d67a16352ddfe6c698b000010053326516c6fb5f4401df55e41741800382775400000277a81220137b27201462d990f276e62c00022009fb448b31, 0x1bd9e4e10551fddb99d80000282731c317d5791392cd198ee83e3b8d70048b31009bd811345bd0cc87fdf63b0d41dc0ff0009fb82e4341800048b3109dee39139261e0137b3c90449c98e00afda62f7c7f412a69b08624, 0x58c42f4790c70ba8855375277aab591c9761d6b20ef52486ba3f8760df7a19164320a8160306f000b1b2f682d11a3b48bf1739a293400022c52bccaba2fc0038211622c0037a11622c003616be22c4580011422c5fb12116, 0x664cc2f7de866e1bc00091e44e4987bc909c0893931c00802bd4331317702e3590eab9a3cc663525741060ff3b0800bf5e8df01bc7906f001b3b6a86f0de0034606f0de000afa2d6ee435e3268df42a7418277a618753bb5, 0xcaaca19788cbaf5087f8000457858e00ab676e599076c4984dbc5ef122cf1aae5875ccbc3b000bb593d9789100008af080a6396e5995b368c57317634628cddf55ef65f93da8b40cb01d8000226380284886fb676e5d338e, 0xb9b7698f32f35c815c8e43c3394f1726927600327e3f666d330aa69000c99e92050000298e02209c1d89dde1664de31761366e6b80033209cc700566d1ffd572c26d0b862c005e1c6024593e6deaa3ff2c3406ab84c9d800, 0x4e4c72e0755c2b908c5b917a4c7d19f1f4fcd9c4615780d50b7c0b8fe76ecbf2c7849fdd544ae14062c00642f51ee37b653c5cc050512b6994672198b2afbe3fa0259ce62c006ce3f662c000760457842731c0144ecc5b27, 0x317fb4d7346716cdf29e2e606ccd80a0a6f06a589e0ea327ed5e19b4d262c005254d29a4006d6ab69a400004015e9cc8bb73f6000115e109d893099a66f1be0791ae0000102706f0edea3dc00adec4edec942b6208af0bc9, 0x9fb43798bc601383b7a8f7002b7b13b7b2509393b7b63785e4e2e6066a4eba6d34cab77c5151e43c0ae227bea9d4238601c158a0c55642debd49000fdb8938a38b6269b4000044e5bd82706f0edea00513b76fee1ec822, 0x4fcb25b386f0005bbf17f99cca480006f3178c002272dec1383b7a80144eddbfb87b36c4117ed524c512e297c43893073362ddf8b2a1d2a2a7a52e000044013f684ef51ee2f09a655bbe0795ec6178d26096ea2aa5c00022, 0x55accf7c63025675e8a9a17b2edca10f21d6a5eefa277f8ce0238600c57b447185316000270224e4c700200adec1bef0876f71ea09dbd976e508c5e304b9703aa976c8576b2798e130db5d78efdf1fd1493f769990de971f, 0x68caa04ba975369b55ca2b45600374ab95720036858557200369678536003812b952e003d19b636c003671b636c0036b6d5a34970000220df6fc0531cb641383b3d2fba9f89ddb1f51ee2e38047129c9c9634c53839859a6, 0x3168af182bd33645d643467168019b89755194f1729b666c2cae4e54dab5d4ba694da003cdf7a5ae0002b1167b66da56b465506e14be355900028abdb3dacde8ce53602af4006ce3da7b40027e2ddf892e51522cf6d569b6, 0x57aaf4006d6a9aaf400004044c7037b89b8f6fc9d84e0edee3d400ab64f4ad8a293168af1827257a9b71261335cccd85bb7ca66858a2136058d615abc4da0000231c0441bee380ab656fc270767a44eed8a294fce27dc7a8, 0x3168af181a966f94d99aefb8973731b27e979b83b0004da0101131c0dee26e3dbf2761383b7b8f5002ad93d2b628a4c5a2bc609cb126137b66b9999a976f94fa0b14604af728d623a7396739d24f46a4006d24f49e800525, 0xbec6a4005c768d6fed95c4c2f5098f08cb9ac7da0327c739619418b0016fed95c766f94d99dc4a842318fe426bb7358393bb72ca193e552760019bb40c9a4ec000220df6fed931cb8e011c484e0141d89dfb8f50f4ad8a29, 0xeec534a6800dd8534a6800da2534a6800d85b2ca694d001a9dfacd2b42dc4a694d000c701106fb8e011c5b460ed6fed904e0156c6dca007a48a44ba7efbad41547033166a6ed5db0f6639b6ac93160019e340cab961a9328, 0x316003cd813026003690130260035f6cbd71adc098130004b809a8285204c000760441bedfdb263971c27004014d19c593b316ccb837b040ac984895c29b7bee5b40764cbcfee58724d4448800f72534a6800ddc534a6800, 0xccc2333b67a2c43c08c83e07c0036883e07c003696dcda1b381f03e001af74603e07c000115bfb64c72e380471213805332e0dec183b26b976f997813bb73959e66d38c62cd4800f7262cc5800f4afe0c598b0009c57ece9, 0x276800ae5ef122d45d93923fa1d800776122244006cb9a4244006d1098130000760441bedfdb263971c27004014247123db3536e5e922934c9fbeeef807c6b993ddabb66384c36d5920f8005d7bb06384c36d5926b800542, 0x118c9aa15cbb88cbeeddd86780f8000220df6fed931cb8e1380503ef716e583b26b96cbeed876cdb9232c35d680caaf7dde6aa0f80031c0de08ad900a09c0fbdc5b9b7ec9ae5b2fbb76f9990040992c03b5c76798938a38b, 0x63971c2727200802993b3cb73892e2332f60c1d9334671750adf08c400c7c48e42f6e719b77742844383b13b001b576b5110ec002ed5db31c261b6b2fb72f4914a7efbab243780009c0898e0040141bee3db2b7e0fbd9bb6, 0x3173e49d800014c7027022b656fc3793bcab71c0238907d6c6dcbb6f70f4914a7efbad90d75eda85999a808ccec58994658680caf126137b7e48d367a30aaf3fba9bdf04655cce51e005ab119983affc6015c00008adfdb2, 0x76ec72dce24c2669985ef8bd83c8d480009cc7336f550444ec1f318244996f080a6643fef6658616d030995c0001381131c008029c4dc7b656fc3793bcda57199706f60c1d930ff38d72edf5d8cb004ea1340654231edfb3, 0x444ec1f318244996f084e63802b36f552b9736ed31eb72cc87fbe9cb0ca8ae00009cc7336f55caa0889d83e63048932de1014572d8db9352d032c3286f580598b36bfe570000044e44ef7b04e0440f98c1224cb785db00a, 0x183bcc1ae0000889d83e63048932de1009bd9e484e4e4c71997066f57b3d9b0b808fdc786f83536cf0afb8fe8a48d48002760f811318244996f0b326f49c9e4f06009bdbd9c04f6f7b185e13f60fa5a338bf38534d4800, 0x28cea5a379207c0000200a6389c81104e07c4ef7b318244996f095c3536e5db3b740ac9ee68220016e7dc5e1244c7b211ae40b90d9122b1e1be3fa1a6c2ad31493f740a00046601bff509afdd0456002dcb1f7a5805b2205, 0xfb7be1613b16a63b8277ae276dceb784e001e949d93b001df10a93b00001005493b7ce6c773467b64c82779ff794a5987a735e138003a980adcd54ca8ad5b4c270000156e6d98040076eaa16667ca8059908ccedea9d95b0, 0x2adc80407cf264984eb7d2c0ae7b1f3cec41f000b736cd91dcaf98cb2ed15c00002adcdb30081aa49dbab7dbd9cdb467b613b10e76fd199a13353f3fbe1e0f4609c002d980ab7324edf39b68c010355badec4c9d4b9f, 0x8cc0ae5e8b7ce2d003463528ac0003e0156e6d980476413ad85bd665c5af438b4006a427000eec6a4d4800d97328d48000156e4023b27636cff693268d7a1edfb279200d83dbfa84c98465bef66c7ff4e429f2718c584e]
private def sub_c_0_6 : List Nat := [0x4db38a83cf73d6e00ecdcda16db93680026538a7b9eb701ba2e6d0b38c9b400004015bd887003456003dc84e09c003d1ede09c138006ece7a1380000ab736cc0203e09c80515db0f3cd1a11de807c000055b909c8041f5b3, 0x432864007a54328640077c432864006e4432864001954333b50c800960e7fa35ba7ca329ff27a0016cfd9a72b75be1cfa72000777741d9b9b38fe623a4e400334616c17835a5a71001ee4288510008ac021420144ca137e9, 0x443d138bb6641311c3b27207c003dc8584e4003672094120001f22b0096cca104e7b602adc932b609b7f6ed30a3fa1a3e21e2b6faa16639ee231d9fbc9609c53927adf03b90ca824e200276ac2f25070640a07fca080022c, 0xf71ea138fbc0c1eefc9769753f1f3b6f6ccc00d388000144cbdc7a80089c6d8bd968fbdadeb25ba7751b3a710009c6e57cc6597693880064ac8ee9a71000010055b3b720f8a104e7b68ad38b32660572dd5e8b976fae9bc9, 0x63f90ba631e6cf737e622b0000289903ef71ea00204e7b69c7f6d07e83bd915803b656fea108c63f90ba618a64caf4c5000dc6628c5000ef8628c5000d85afb5e98a3140018f23dba77525b98a3140000204e7b60289903e, 0xe0dec8ba8000144cbd40049276c6df175736d19edbc1e8dbe0d7ff431e003826deeec5d4ba800e045d4ba800d7c5d4ba80031e5d598aaa98e5d4001320075084622b4e28a6df5d368ec96d822b00034fe65db4e2002d95bf, 0x442465b3722c877858f83e0000f80513200862bcf942456f277b18f2eb72edf5d3442c7992a82b61be38a1a62ea001162825040037a75b5040000200aec25d6d8a7ac3ce2d003463525d4007056cbf913d0002eae6da35e8, 0x1588b13459000371934268003fa7b8f51fd67cfbc764a08002333061d8c78000144c80231e3d64f0722823140036b13c278001d9331f785d40000a2640f8baf55409d46e05c6c859b4f5f1468ec9ea1666bb42333b67a, 0x7b25d5a2a8244372eef5e861ac9b0ae1ee44d2f1aa82000013f4b45e28028997a8dec0fbdd7b87b2f24c56206cfd32e5a3331fc7cabef82787adbb2820ac7b964438fde2903d8705f113bd7282001b5564af8001aea42ac9, 0x4efd32f46209c28ccc7a007ec55d7eef8198c2d22ff31d4b209a4782aaa08006b91d43a800714606c2c0026e60570981800f369c181000dd833066000db833066000ddcbf57e800eed6697e8000080fbdd00a265ee3d46f6, 0xfc4ddaf58b3be8c9d8b231f797b0307b7203be3fa123246003dc923246003cd923246001fc123246003671232460037b27765938518e59c9c9adb26f8c9f0c5188000080fbdd00a265ee3d46f67b25d5415b0b7ae6d99325, 0x6907ad41000009bd81f7ba0144cbd47b87b2a0adf231bc38559330dc418d0c530b46200184b48b9ec2c0000a5056f89972272448f1031e3d79a331a31001c89c900a265ea0026f607deebdc3d97365d5b3b50b958d7a930d, 0x7dee805231bd5f7ef13f7612a09bb62065d72edf38c442c91b8db0c26d1518800e44d3afab710000289900464cd9ed8e0ab7a887d9b457b37797079c334ede4ffae628cb800525628c50006d6aaac50003f85c0b8000309, 0xc9d389b24f7c9e7adbb43012c66a1c2e03b341dc3800009bd9e4fba0144cae5e44467c7c3b15786bbe03da8d4dd0e0f5b760bfba3e3b8700189388004dedeeaa16661199db3d119e4578709fb361bf1ef7fb86f0000026f6, 0x6430ceda110329063a01338ece98006c2288510005d3ba0b59d2800b9e8c2e863ee9ee69d0000185addeeb9c001b094a6b9d7dac1c8800d85adc616bed3ae3c00710009eeb7b00a84cf24993876cff77b0dbdf98887f4e59, 0x3390db2dcd639b2355691dd7bb79a3cedf60fde8eb2cb6bc9e99f3062e9ac3e7825b6c55332168d6bdd3000db9b77676d027dbef646aae03cdf656c3c85c7f21f447539d968e66c7f736e8ba0638c7686ba5b625100c86d, 0xc7ee818edd003390db2dcd639bec1feebddaf47646aad6596f80f376ea7cdd343668cad55312d2f961e7847c74e9c07cef874c0014a6bd8e6e9c001142f70daea97c2f80036e6ddd9db409f642e3f746e433cc7ee818edd0, 0xd9db40f9ba8c841578fe4327ce73646cadf7c0775b75d55b0c1ff37dda54f48eb2086fac1c1da5779dea15c8ba2cf31fdcd740c758e5d0a1b0d9b2b47794ad1532b400141e190497500036eedcd9db409f642e3f746e433c, 0x2a634b9b858568506e45d16798fee6ad886cd195a8a87408c18edd02f80036eeced55a479b83f6eaa98be3a72e629c541a3cb2eb04c2c48762a0006cb9bceb00039414e29c001415aceac497402820035ecb77560036eedc, 0x5a399b1fdcdb917443e3a0638c7686ba5b6251036b218676beda11032817e0c43be8101ddf8f70f80006107c0f80036e6d0dbbb3b21055f844fb646aad23b2b61843739baf76f3479c67cf9f01df60fdf5eb2071c7f21b75, 0x33e1f0540312f961d0e87c0006f0cfd472f8003676dd679aab9b9f386cd195a8a8150003686ddd9db70f9e420abf089f6c8d55a45ce6ebddbcd1e7701df60fdf5eb2071b2b61843e6fa71e9858e3f90ccf9862f9d11d4e76, 0xba1388938a80012056489f63b9d968e66c7ee8054000db9b77676d0c84157e113ed91aab48b9cdd7bb79a3cee03bec1fbebd640e3656c308796f8fe436ea54c6969c7eafe579058b917459e63fb9ae818eb1cba0d940cba6, 0x2a7aab48eede68f383e141cc550b3b86bccd9db80efb07efaf59038d95b0c21e5be6fa71791f3062ea4545473b487683ce25ba49d0ac33952ead501bc001b3b68642e3f6ff2dbd3c867cea3a1db0e90c547401612a5cd144, 0x74e5ce1da4d1ef1384e1b0001b436e6cedba4fb646aad23b2b618436ea54f76efb07fc058e2a0b35cf6cb3475bb4362d735568ad00006753e2825489c568003676dddb9b4321055f84fe5fa858e3f90dce13edd634b64375, 0x1b77686cedb99083e662a859dc359f33790cb3180c0be157e113edf60fdce6ebddafaf646aad23b2b61843360650ed3f97ea1638fe431a4dd4a9f3479c5059e5cdc7f99b3b701d640e39be9c5e42a19eab4cb30d8c7098, 0x43a27d26ce213906c9389c001b73686ddd9d90b8f855f84fe42c07ccc598c0633cc7f99b3b67a23350b3b823cb26383593ed91aab48b9cdd7bb79a3cedf60fdf5ecad8610f21b752a67ccde4323286c05a09c89c5cd269b0, 0xcd01ac8cf22bc38d0f1af68640c45423e4ac27cde39a831ec1f112aa2f3973c03f001b76196c8d5596dbaba5b7d41f3c3e29c5060939bc001b3b6eedcda04fb646ebddbcd35565b032d2ec3e7843b57c4f800ccd9db2dc59, 0x47c9584e3a9b7e0ff9174042b786711e3e850ab7c0ef0180036e6d0dbbb3b2171fb7e157e113ed91aab48b9cdd7bb79a3cee03bec1fbebd640e3656c308796f21b752a634b4e3f57f2bc82c3d33e798aa1666cc79df3b67a, 0xd55b0f48843019bd6e8dd43aa030006dcda1b77676420abf089f6c8d55a45ce6ebddbcd1e76cad8610f2df1fc86dd4a98d27eafe5790583e61f331542ccd98f3be76cf41ac8c882018cf31fdcd047964c709874e6c16b19f, 0xaa0035f1281de0036e6f867a4244f8a31a5868540005292944f800db84fb64d010aa3483e00027db263e50107ed1da10a0b95545b2f35c7dd3c2a8000cf6c2deb65e2d8f9a203f001b7767642e3e157e113e7f3b2365058, 0xba9cd0c37493aa679125dcaf4b618e73df90cf03e28143a9f6950311501571e0a30aa0036eedcda1b3b48bad7e7b62230417ae4fb75eede68f84d56a77eabc8e4f90cb67cd9e0555024b50ea7ddf10644f9091df966a8b44, 0x5b0a839e8a80019131e33dced99aee2d8541cf70d03f6cad0ae509f0019571e33c0f80036eedcd9db40061f3cb7bbdd6e917e6fc76c17ff2072420c467afa70d570027cf8753857071b2b758587ebde77aeed5e4496dfdcc, 0x168db73b5d7ccc2d0006dcda1b77673d727db2b55691d38ef5baeef71ee4421e5541e259e1701e6ecf73b666badf21a136d87786ed85d76d8cb591b9a17f24d8d5e0bdcc445f800c896fee65d413ecf3e66556cacf42261a, 0xcaa2d31fe58f98d0162b6c6cb622eb044c3d86a80820cc4ea4cf1d9a94ea0539a418b01c5a000d9db77686dcd5596f7c2813e7a71e13d727dc079bbbd6ebbbdc7b91d23b61d6bf1dd62fec3ab506387a1b0d26ca912525ca, 0x1485edd38bf0018f19edcdc88b615073dc34d952203fa1ad1c1f800d9db77686dcf03a71e13d771e4fb75eaad23b61f0bbd0ae1605465bdf0a07220196ebbbdc88430aba9dfaaf2018548f9ec9e03bf39a3ce75afc41c737, 0x72210d9e63c41e25b223e1d4efd5791f3785b2780efce68f3b9bed875afc775b3d07f0ec69b65b78d1ad832317e35862c93688e68a251307e002d8de6bc0ca188dee2448a18d333ca4314002b567901fa00b0e7a51254cc9, 0xd38ef5baeef71ee4421855019a9dfa9523e7b61d6bf1e020e1e17370afbaf650a8168cf31fdcdc7883c1fd8756a0c70f4361a4d95222d894972adeb6d1f144dd395b07e003686ddd9db71eb93ed95aab48e9c77add777b8f, 0x17e0036eeceda1b73221f3d55a474e3bd6ebbbdebb8f72210de113ee03cdf6c3ad7e36fec3b1d56a0c70f4366cac7072dcdeeecf159676c37999a1dd77586385a000d9db77686dcf03aab2def8502f5c9f6917c216322019, 0xdb794a25591d82d0006d0dbbb3b6e6aaddfa71e13757ae4fb64bbde03bf1e8f3775afc58e2708775cc5847580e3dc84800db99119ee76c37999a3347c343485fdd4bb8c705f800d9db70f9b1d18b43590944b5ec7072892, 0xd9db776e03ff03aab2def8502f5f48be10b01f09f644033a71deb75ddee3dc88430aba9dfaaf2018548f9ed875afc7808380afbaf653c216825907b3d17f9d9b2e66c34d195a909ba97358eb3c08975c72b4480e3178b50d, 0x67996162b40b100807b0449e36bd383216576e41f800d9db77686dc785a476c63fcb0b15b65cc63b911deea77ea54b77e5b6383947b0d26ca249d6144faf38aeb9271ec0036861ec35405d499e80b5287b1a480e3d8006d0, 0xe6fa476c38f0890dad78316436c7a2678b0e2d0006dcdbbb3b687817afaab48be10b01f09f644033a71deb75ddee3dc88430aba9dfaaf20187cde16c9e03bf39a3ce7a3b61d6bf1071cdc2beebcb7be14083f1697331fb1d, 0xb998fd8e8e4679961a00b46383db0f61ae903d8006cedbbb736863f71e4fb75e917c3961823c2db0b15b65cc77ba9dfa952ddee472d8d26ca249d6144faf44eeb9a424f52a3b19e1ec003676dcdbbb434e3c2d54f5c9f701, 0x6cad030f61ae900fc006d0dbbb383e6447afaab48be1d38ef753bf55e4549baeef71ee442193edd7b287b754b7f7505fb1c6cb7485f800db9b436eece0f9910f9eaad22f5f4e38f27cf09baec977bc077e73479dbbdc8843, 0x77add777bd771ee4421bc227dc079beca7521a2191e2bf4d5622f6e0d00036e6d0d9db77c0eaad23a71deb75ddef5dc7b91086154061f37c21636c3ad7e24fb808380afbaf653c2c880643e03f17e2a3aa0e4c7ecf3e6658, 0x2a47cc9f3c2d93c077e73479c1636c3ad7e20e02beebd9596ee663f679961b6340bad98aa16665b79df3b67a0d6464417220d187af0e131a478d7b432a0f454189413388911ed56b0e87434000db9b436eecee45aab48e9c, 0x6ebbbdc88430aa03353bf52a47cf6c3ad7e3c041c3c2e6fb2b2db6dcb38f907f54032d977c5bd502d1ac3ca40623e21b3a7488b60add1317e003676dddb9b401ff81d55a474e3bd6ebbbdebb8f72210c2abe1d4efd57900c, 0xaf6fc5fdca6cb8fba7b9a2883d85f8001ed98b900f6001b736769179cf876c6ef75afc49f7015b7d64ca1d9593d005854de7b4a597aaabd03d8006dcd9db7768781d38ef42bdbf7aee3c9f6eb1a5aab48be10b01a09edcd, 0xdf9cd1e765b17e34db2e3e689d3edf7357343beee662a859996b2dbcef9da717590d6655d492d43a4420e0bf001b73686cedbbe05ebe9c71e4fb758d20d04f75569177add777b91086154063c2d93c077e734d4efd5f0858, 0xdb0eb5f893ee020e375eca7856fee97c853e19d6c07168509cbdcc9062ea211110225e0838800e6ae6ae90ef001b73686ddd9de05ebeaad22f842c06827b7341fe9c77add777b8f72210c2aea77eabc8061f327cf0b64f01, 0x2256f1a32b5b616f6c3b23926cf4628710004f7a7e5953eb638873d99a8a006e1e64724d9e8c52240036e6ceda1b743413df02dd74e3bd0ae2fc77f4fcb24e84b3d7d55a45f0858b9bbbdc7b9108615753bf55e4030a91f3, 0x5023170f5bc926b62868c5001b41a32b5b616f6c3f16926314006dcdbbb3b680bff02f5f556917c21603413db9a0334e3bdd4efd4a9375ddee3dc8843db0eb5f893ee020e02beebd94f0b2d8efe9f9671f0190e3d537c281, 0xdd7b29e12a0e21cf70f34468fd138be4eb60ea0f333b3cf81477800db9b436eece0e22ffc0bd7d55a45f08580d04f6e6e9c77add777b8f72210c2aea77eabc8f9ed875afc49f70107015f75eca78596fa7e59c7dd500cef8, 0x72210c2abe1d4efd5791f3db0eb5f893edd7b29e10c528943477dc9b79cf59f8b0cb225907d1380e35858000da1b77677817afaab48be1d38ef753bf55e41c5baeef71ee44f98430aa314a250d17e1603413db9a15f6c13e, 0xe6e15f6c6c9dd796c3413db9a2fc388b0b7f74869ad85414379eb4468fd11e5717cb38fad83a827406591b083b879c62910a038290e86b8381a0006cc32c314006d0d9db776e07117e1a09ef81d55a474e3bd6ebbbdebb8f, 0x1b576b0f617e0036e1061600000203ef74028273db84c4cb81b65fcbf3110868c7f9661813a12c668f5b76870b80ecd070e20036e6d0dbbb381ff81d55a474e3bd6ebbbdebb8f72210c2abe1d4efd5791f30b0f089f701, 0x7b6de0f587138cdba858710000101f7ba46213bf6bdbc48e1f0f6f6015099e4871b96884581323d6dd9c063f6da2fc3b1c73b3667e38c55c1f4838800e04ac462800a4a2fc5f8007f1b785f8bf001df05f8bf001bb05f8bf, 0x63b9e9521d1411f020800a4a41883000dad55083000c483bef7b166663db29e502101a6050ef001b38ea0f6000029868d650584dc976c20102477800d9c7446b000c847ad8fd421182fc0000407dee805132dec8c4277ed, 0x9d21040000407dee8273db38dfb5b750be821c6d900a264c79f2e24601be2df8ef1943ac780f2c15ef1933b220de4bd3041082003be0410820036eedcda1b3b48bad7e7b6020bd77c26ab53bf55e51189f6ebddbbbf2d9f3, 0xb7b72a85fe996d38a7ba6e277be2a78f014032bf70eb1b63be53908000e85538ef001bf4758eb001b429e0eb001b31278ca0000101f7ba09cf6ff6871b7f6c80513238cdb98f50b7cbd0420fb322182999326b7c41809fa6, 0xef890895000ef8934940000080298a17424a49c003f824a4940067c2b249400004015f1f742e0a1666a5b49f23e5d0890000141c6d95bf17e1040203ef7413b123dbfda4caa17e61190998ffb3c881f3e3b6764c4ea586e8, 0x10052bda96cbe831281d65640000a17e4c8023674fcc9adedcab63829a0fb827aaf7f793d0000285f932008c7fd9e446ce9f9935bdb956c7f4b41225d049ecb6fdfe995ece9dd054c0000424e4a09554fa97ba09e800, 0x142fc209086ece00a993227b72edf644442102d87e92b28cf7415b20c4f4007eff4c29274c7cdd0282a595b0000280203ef741c6d95bffda13b120bf082421bb3807b654c9edbeb96884205b0fd24cbde1591b7e9e72959, 0x7b7890209086ece00a993df5dd04acdcb4fcc988960af5010400004f7402a135b2b7e2fc99221080d9ed8644fd28cf8fce2a16be37410739941f7c4470be0383dc382b20034600e01c0000203ef741c6d95bffda139ede24, 0x14ed9ecfb8dd18283b38c38c54c0036764c886d893d000013dd00a26572db3b26b7b6c5a2bb67b3ee3efde2211306ef613bafe71a83b7ea44486f908001b5646112001f7d9710800002838db2b7e2fc0203ef744c8277ed, 0x265ee3a67bcf7777986e1569c848a98000821c6dfdb207c0289910827b6f9108402a7f7d86f4cc2a849a71080000289900407dee838db2b7e2fc2090827a54edf2210816c1a2ddec26ec9a77bc425ba32207638c54c00004, 0x423a08410141c6d95bf17e0101f7ba26572edf2210816c1a2953fbef96ef61369c84af66446c6d899c36ec0841bd832f764cabf7959403934d89672a60036625d2b2000055be0e372d10840b60d1420dbfb640101f7ba, 0xc9ec5b29b5dc3a567db8ef3443ae9c1282b200020871b7f6c8a9b26c14c7c050bfb62d9edeb45fbf84ef1350bdace2f61ff6c883b2783e62d94daee1dbbcf940213276c4f4847e66edc57a0fbaf78321701a26294e094159, 0xe82107dd7df7cb82aef61363ed42f6b642b320fb3b29c9ac59afe4fc35f34d1314a704a0208000e36fca9db264c02ad8b67b7ad1420fdfc26d42f6b646718298fbe5bc4010993b627a0f8847e66edc57a08bfbd87fd07659, 0xc4be49d493d000e845e108000e505e0bc000e841d83b0000101f7ba0144c838db2b7e2fc84741fccdd8a9a7e64c4f420fb863cc9d5efef25449c208000141c6d95bf2a6c9ad8b67b7ad140213276d7289e83e211f99bb715, 0xfe71f0ac800f722a054000f47b78540a8001bb0540a8001b4578153000028997b8f501040203ef74d9d3f7ddb7b72869b471d76c41d9c4210c98bac21807fcf214b6fde6351c0601dff94460d439950b7c189e2a6999f0ae, 0xcb372fdc7a80820101f7ba6284949edcc1a6cf4b91536cac78acdb17b2af5a3f44fdebf4c41277ede908d46288e158928000144c820dcc2e4c7b108041a68ebdc7a807dee9cdb2368fef312bc515c8e3e38a8140878c42a4, 0xfbb72bf28ca78bb4c28420f560999f402fe6733217a696c61892800f40618c3000f01414c3000082010055cc2b234cb915e1492da3e97f001bf4ac959001b429d159001b905393d001e9493927001df11512700002899327, 0xf501040203ef744972ae6dbaf50b337e61199d9ec946752cf4bab9ba0f7332c6d36ce9fbeedca67de49d9ac2a533e7f7a1e8404940000ab964cbdc0410080fbdd327cb24964f9272544f55ed292eae6d1c06068e5fdb3a7e, 0x15d41de085004de48307bc646cb2e50ae000028997b8f501040203ef7572c92faee82f64bab9b68e5ff8a9eb15df1e83bc10a009850792bbcc370a34b0db11e314b624a0000200accc4f33b0fa28cf04bf80001572c997b8, 0x19c41e0117f001b44670ce00049405132f71ea02080407deebd77417b22bad85bd736c953bf16e99387a23442777338aa33e3e63fe3af820e2937c2c801d0d4570000080fbdd00a265ee3d47417b25d7d704168f6f8bff15, 0xe2bc7d923ca64a2b8027ba4eecb0c4fe85dbf481e7d6a0d4a5e6fef25441a2a19630603858245df0338ce000dbb194cb000f71ea17ece518a55475d4b2546240071f0088cdb380ae2cf2ba27ba7b263e83c354ef384076f8, 0x20cb20c199c000028995bd082496d8716689731b3f4c794c95988aef71ea00203ef745fff37153d6dd8ce2bd1b7fbcc898920dfa0c19342ab3e63c0cc3120000503e0824cbd47b8b616f492f16689731b3f4c2fff99bb1eb, 0x78bb4c2844ef24038136f8804350cf800f3667ccf800da4a40cf800b63c59965ca338000571250144cbdc0410080fbdd5b0b7ac978b344b98d9cc49460ad8873b2adccc7adbb19cfdeaf694d4b65941976fd23120000200a, 0xf4649492800d9c6f8928000144cbdc7a80820101f7ba24a2b8c4b47b636f8bab81339ef11c060a0c67d18367b98565b6cb6fa454de295b43c2b800004082d1dc083ef74028995ca1a7f95b599fb983ace5183cb1fb06512a, 0xe0c1b5617bc86b3878b19cb9434fcb9254fc48fb0a33bdd3df213392445d5b2189e2adda5b6515dbf561019f93e6a891800a4a6a8d5000dad594d5000ef8924cf800da2bacc4800de880cba800c7e71892e43fcabf892800, 0xc43064941be001b44a21bc001e80d89b1001e027b1b1001bf4d81b0001b42a51b00000f7e99c53540f4007808766a80031d24a5d4003c973524c928000144cbd47b80080fbdd0aedecf65e484168f6f9c0d07da614219060, 0x32d970f3a9864768ca910a024b50ec1c25a001161d43a8003c01d43a80037a05e3a80008d1d13a20015229c2686c0941d1001b48e29c9001adc0f9c5001731e4e58c7a2c3f98b83996f4d831d24e6c581216df0419cf9bc, 0x8294045399ea944b4006dcda1b7767781d55a474e3bd6ebbbdebb8f72210f6c3ad7e24fb80838cc550b33677cec4b7bbaa625a0036e6d0dbbb3835f81d55a45ebe9c71e4f9e1375d92ef780efce68f3b77b91087cdc2be5b, 0x187cf6c3ad7e3c041c6ca78596c96ab5681963aa2cadf161d4092d001b736eeceda1957c0bd727c0674e3bdd4efd4a96aad22e3de1375d93c077e73479db6377bad7e20e39b857c3cd1fa23ca5958f562d8825b75ce2a7f, 0xd55a4413ac6216431c2eea1b2f01e73d30c3a9dda8a73491de4381f03e0032a896275052eb8bc14e63a578bc001b736eeceda1e05ebeaad22f842c0686397359e65527cc6ee9819d38ef42bdd41ca0fdbaeef71ee4421855, 0x72210c2abe1d4efd57900c2a47cc9f3c2d93c077e73479cf442c6d875afc41c057638c6c72dd4b9acf32a92da1a510490a37564cc5e63d58b528539a403f01c0f800d1807c0f8002be8b5bbbc64d1be85490dd1fa0f510aa, 0x588eb2d8f160dacbd955dfc130cd8830f3c57e80f800d9db776869c785aab48ed856a7cddeb75ddef5dc7b910864fb6565b12c83faa6f850242430800c7d6f99f827001b776e6d0d9c1a01ff81d55a474e3bd6ebbbdebb8f, 0xe6fb2b2d85e877954d19738b0679127402671d851800db9b436eece0d1e0755691d38ef5baeef7aee3dc88430aa03353bf52a4f842c6d875afc49f701070f0b9b85703f74ae4844b78c771fdcd68c09c0c861cb2639b6b3f, 0xd55a45ebe9c71e4f9e1375d92ef780efce68f3b9bed8ddf96cc736d74e28d623ac6cb6f813b4486c0c73c5874485cea38a749b95418800db9b43676dd13063b556917afa71c793e784dd764bbde03bf39a3ceddef45c8843, 0x180036e6d0dbbb3bc0bd7d55a45f0858b9ba71de857c7ee3c9f6eb03e34834375ddee4421855019a9dfa9523e6f0b64f01df8f476c3ad7e20e39becacb6c7418e59c7dd500cef80c2a05384f10320036e6ddd9db431f9f3, 0xdd607c6906807faab48bbd6ebbbdc88430aaf8753bf55e4030a91f3785b2780efce68f382c7370afb2b1fdcd0336feee662a859989d2d65b79df3b67acab967ac86b3c6ea48c98e13028cca5b886c209d38ed1ee2720a8a2, 0xaa0036a8380700035d487070003c0c31df04e9e4ef63a872939031c40cf712aca63ae6a49831001e077b3c955a1a0067e063ad000cdd7b5ec099532bb720c4007a0032064007809e2064006d0d9db776e7817afa71c793e, 0x144003c0ef6793b5d39057b7815a361cc0b04d23b2a41380037b3c9dae66976be0071ebbe79907ec15c2c056136003d28580b00036e89b0b0003c04360ae001a3b44decf26498d3378e6ae599a6cabb5f05bc070fdbe7afd, 0x6055cc4e000d723982a800018cf0060007920c42a80c6780c400031f030c77c3c9dec752187a43949cb105c067b8970ef44794d102ab1d60572de189b378271fb0a7f5df3e0cd732aa154006f6792fec1c0a214e0036e0f7, 0x1780018e831cabf3be6a72792032e07813958837b744794d11a3dcb334f0cde09c0af6f0a30568d87330e8a9269eb90b2a48ec2a8006dd8a62a40078163b72de1fa47ec27053dc98d8d955409c000f27d77cf0ab0677c155, 0x80ec8ef4de30e41c8003c9f5df3fe91bcfb32a4bd8a4832915548aa0000c72afce4e4f24065c0f0272b106f6f48c74555bec4af0c5e7cf0abbe3e8302aec6c7e9855001bd9d4bc928c15d8efce782e7b7c7d06051dcd88a2, 0xf4834fa7b654606f1cd5c94a909beb2ed1982a9e08720009cbc09ca7920c72a80cc41bdbe6fce0aa34c393449266f1cd19a0aa003e77cd4e5e04e53c90198837b7a4c4b87ca33a96ca8c02bdc94a8db3e98aa80a098515b0, 0x1cbf5ae49aa64217f04831001dd9d60e5001e04e57054a990c6c800decf25b2a30b92cab04fa73b22a85e2161a4003d00bc178003c04f41780036ec50154003c0ef64e4729e4831caa03310055cb2d1312ba928c15f0fb6d, 0x3ecf18e843b7d6c5a0321b5e154006dcda1b7767655d55a474e3bd6ebbbdebb8f72210de113ee03cdf6505ecb010c00781decf27d21ca4e40c72a80cc401572c8986da639a2625c3e519d4bc30e4c76d886d65f0c8690d9, 0x1b2179cfef8fa01cb2a843b94395ea31d1a56c6eb86da8439a1908c3343dc848004587807b800f72398730007f0b5873000da434869000d7c4e069000f36a4439000dd21782f000da16202f000f0272939031c7fbd9e4868, 0xdec72939031c7e0f7d2055c4170312e1f212519d4b9f786365b2a30df017be8072caa0277410b1792d8ec9b0864430369341e3b4c2a800dc8938860006049baeb10b001e05e4ef63949cb1f83df49882e0625c3e519d4bc3, 0x3949c818e3f21b72eeb86da8599846676cf44679112d266c8611b3003f6f310345401d107181f001e0219933001ea0887b3bf5785aaf44794d1f948e325a0019fb2ab5e434003c9f027293931d7341a249e200e4003c0bc9, 0xbc4e09f5d7a84398465c00d60fc1f80067e34ade0e56ca4f8001338650882b2ad2704d20c8e51492dbd72168ec4e0007042e24e000781f48cffec5bcb5f330e67cf8d4edc7692d001b70768ed000025e4f81dec10c2a872, 0xf5d0615e9bc03e002eb99a1cc2d00001f063e04e5638013ba12a3c9dec10c2a8724e58fc1efa47b26f096dcb7860ff102ad6802d01f800f03bd80f8550e40c4e5638013ba1ec9bc79324de57444e58fc21b6c4a80f7d23c3, 0x102602128810009cbc09cac40f2ba25cbc88cfede0578d87302b134152a93d72f807e0002a872f02f277b1ca4e40c71f83df499571c043012951b63d4dd007c1f9d9f4fea0885b9c143dc5a33ffb16f0729cc6cb9117c06b, 0x1531d90b09c00015539781394f240f80cc40d1de5744b800c71ffcef9a1cb7b03df48db01fbc31b21789f7d026e66b7c0e5378205b289cb782040022c102204006f4102204006c2d97af8616b8d6e204408001c8493a3e25, 0xaa1c80f80cf9d883a23ca68e206e49aa8d87304e5cb392178920577ecaa0af1b02684a00f80028c15b3b134ccde9ae8124001881e524568fd11e4ef6c7e0f7d23c36ca17adeaa8fa04dc93bf6f69be257857c3a3902b2a4, 0xe5e6769c269c42044e000f3620440800da49bc40800c3ed973367648a3ebda13c5517a413321b5e1c800666ced954737e6794d132cfcd679f39228fadf1f41374e40aa002e65dc2740c400781f48729393c9dec0c71f83d, 0x3949c80fdd4ba56fee65dc0631b0e6666fcc39b2ae7628c1544e7e86781f006426cb20a05898e25b389d3bc34f9f837c0d71f33902dc9f5485d006000da235c6b800dd24b496800da15e896800ccd9d8a30e6fcd87db28d3, 0x3e002e04f36056f6d800ec3e07c2a89c160c82364068fb6be75fcf7c0fd900043352bb4de2fd01c002dedb00aa2c190406b5ff3dfb20048a6a4661bc5fa270007808721540061fc880338fe209266f1cd07603e003c0fa4, 0x16c6133217916bc7c800bb950846272f0272aea0e6fcc03310dbf75251ae91ccb29e92df618dd0121e405705035c588d70004b7f94e1acdea86b800a0e767d3faa0b7ed154d2d090002e00481cd770de493c41c7d1989c, 0xf0272aea5dc1cdf9806621b7e51ae91cc8d9733d20d7c3e1c9e1b65da634e1308125a4e06b8004e5e04e55d4bb839bf300cc436fca35d2399733d20d7786d94698f91024e0968d70016fca3028f9e4e3a4138001ba64e938, 0xa84230a3594f49393e813edf03e8a212d2a4567d74812bf384b8973270003762dd2e6003d01712e2003c04ee2e2001161da2be000af7a6c2e54800028f9fd20a2000f4a9d09f000b996ffd23c36ca34c4092d2704e000272, 0x73fbe1e4dcdc7e9b98133de2b965cd74f27000006621f02729395d4b7f732ee33dfcc39b2a8d7689967e6fce3344e27b88116324c6b8004e5e04e500cc43748e65d4bb9f9ae65bf1aed107333dcab967e6fce3344e322714, 0x6d8d0085dc0216003c080cc4235dcfef8decea5e49460afe9139714794fd8c05bbb849518eb0255174ee0365088600007811afbd806621752f24a30577ecf2b8a39fdf1e913926e9ef7024984463b1b2e9aa86ca60000621, 0x347332649522fa178e2800dc6eacd1800f02033108d773fbe37b3a97925182b9ca4e40f7e818033c9ba7bdc0088f22361cc84c2498efcf09c6780062175251b7b3c9f4970d8edc268c09b0fc05787f3c2f7d268467800043, 0xdecf2406621f4872939146752e7c2bef82700f4c010bf9a67be81bc38a9b9815bbb84951a3026c3f017dabc3f9e17a664a9fc65f452245270003c08d7793bd81e80cc42ea4a3057f48729395c0088d19c5c6c39824bd77cf, 0x400aa5fd85e000f2710dc2822c750b2a9b870650019e001bd9e4e21378e6a7b99a822260e4aa90bc5f4a9180001bf4be97d001b42a397d0016504939a9ef70ee9a006caaa049000125ebbe79a3999fbcb84b2124003c08d7, 0xad52cc0000f0272806138c3295312272c40e2da30d7decf26ca7a407a111a01cc086c9fe77cd3541f449303df0390c019ea843989d88c0bcc76d85bd640d972206b1544cfd385e00189310fa4334260e485e78654adf17d]
private def sub_c_0_7 : List Nat := [0xc4835f7b3c967f724519cc270003c08d7decf24065943949c89c624c41867f6b464a9ba02f5cdc7ec0f7c0e48639572c9807353df8adc367f724519cc0bc000c7098decf26ca74f7fac750b41b93e4a8d533f14570de08e6, 0xc40e2ff6e190bdbdbd25be84cf0c2b17d78b2dbd7476178730cf0001aee6bc09bc3940330ca54c489cb1038b68dfb42f6f6793653d25c2b8680154138c7cf0db2902178a6e5b1d92faea02b180001e04e5272c7e0330ca54, 0x354c802f933300001e1b656462f1ec9d938a000c0542119e04e5272c7f734066194a98931038b68d887d2200270aa32ce3e046f0dc975220458da68835370b4d1800d6e20c41800cf858cb18001aee6bc09bc019891391ca, 0x33c0025b1d92fb41c2b19e001736ca621b856c2def4fa8439b2ce3e11808d941c5ea5cc011800f027293963f0196530cee84a98931038b68c1786bef6793e90de39a3015084619e40068d545b038b72f220271301aee4843, 0x18f277b05e3958671262068d6537463f30008d8edcd4a8e2fd23c3204678735c34004e14dcc9cb3f3cea43014e29c00781786032ca1cac33ba12a6244e5881c5b46fda1786bef6f486785e1cc6cb1d9547ae400f1613056, 0xfa06c4538000bde046bef6792033d21ca4e58931061968c9501183d088d00e6043f9c6c7e813724fbe2578e42a52da3b023000032ca781395867746244e5881a305e1afbd9e4e3f30008d8e8a7b7d72c9c02300035d39781, 0x1988411b9fdf029c1eba928c15fd21ca80a288107cecaacf49c1b096c2f23b1cc04000116138270003721a427000203c77040080007811afbd806621046ea5e49460ae179cfef814ed013961f07ec75cd49307e00021fce, 0x268080002544e5e046bef601988411ba97925182b85e73fbe053b40b80f51b603df48083d77cfaedf432a8d2a59f489c31d169f619f8e5b87c589e5dfbc4c405a000793bd81e9bc1cd330595d71a4348007811aef277b05e, 0x4e40f453b6c7a8d02e003f040365185bb1cb8d87311f26f39010000f020fde1a721afbd806621046ea5e49460ae179cfef814ed02e03d46d80f7d22540402d3d77cf68f5dbe86551a4cf6967d22124318eb6578a2f369cb6, 0x67b965a261f1b2639b68d7decf27d25ca1cbf5ae48a33981c8007813949c81063f04603310b3dcb2d130f8d96db734a30d7dede9321a30b76732e50e60e4c7769c2607e003c080cc4235c11b9fdf1bd9d4bc928c15c2f7a4, 0xe9f70d8e85e001e04e52720418fc1180cc42cf72c98e689955d49460bc35f7b3c9b29e930fbc31b20ff740726cb7245e7d696c76657c3293e49c368a3b626f18ef4f07e002839539c828c0003ff0272939020c7e08c06621, 0x7bf3b0fe2068ef2ae0644c439db335d03a2be0726f8604038107e701c001e4e44c3e07c4e00ce3e1db1012504000139781394033108d7793bd81194675215c105cdc7ecf72cb4407ef202f42663ae6ba780c000f24de0e6, 0xb7b6c0205dcccd9d8a3542118c80585b848a58bd98cc864bf41403f001773336765488cc9a5d25522c12282300187da2dbd401911e4820548a7119934c40496e5b3f68972421e3f1600f5229b05524a310820001731e4e3f, 0x7e0030fbf6b81913dd0200cebf6e58cc48b1b03b2a446646883620ba1d11a2666b999d9e4946f6a08c007a3dbca8010000c3ed16dedb0400fdb2201f040103a202307f74ae4f1f648cfc2adb8c7c0a194bd4fa7f480f800, 0x792e7c53ef80bc0032203f081881e4b9ae3e8ccd4c06f9e0fc0061fc88496ee5b8a84230b17b32660fd8fdcc07e0033367628d508467b32c598b0ff44b81911a263e052ca2f1655613f37e7064724e121e83f07e001161fa, 0xfa60fde4925c41c7d19855002002ee5d21cdc7d19fd20aa0a01f80016008d9061f7ed7023603f0bc398390012346f17c1a9f9e004007b90e41c8003f874a1c80061fc8972c3b33f5488cc8d106c41741a26662777671fe76, 0xcb05d40731cb616f40fb20b6d77993b0dbc403800644b818830ff44794d1f1fe58f9d731e483d37c6ab1edcb3926c40739f28dbe02bb0203e038005bd0022c01181f00187da2dbdb60802e064403e006e4b3fc7d72dea36c, 0x1f4403b640b03e0030fe2068f70007344c7d72c12175b93772a1666cc43984667628ccf72afcdf9cc9ef1309002205884e4c19f409f27cdf13b40c944f54fdab780e0016c2de8016416bc00800c3f881a3bcab818fee663d, 0x4807c006fd048090006d0a820900022c04608c0077c04608c006e404608c0019432b6d2c0e0766008c0000ec3f881a3f44b805d6ee5d2b9999b310e6002d133b081c7c5199ebd4cabf3993ce4bc5f4184b55df0e4a60e34, 0x89deb80f800b8187f1034701c07d8e7ba04019ee5b44facdaf1ffd27a80380000ec3f881a3f44b819100fdcb688cfc86e3fb996bede3c96560042bde2c145182b3556219d854e0fbbf99bd7665615d9e303b706a08fd57b3, 0x76e082e9dc0b9bd87e638064ed96a1655c3c23076340cb025a184070460002080407dee805132f51ee0573c9decf6491db0b7ae6d3b98ae2d72fa64e1e8924e7bf153d6ddbe380e2fe8cf8f98f0ac7b964438149fbc38406, 0xf64d30a1615f8e270003a152c19c0000404407c107cf0144cbd47b8decf26d8bb77b250a498232ec8158f5dac84887a7b6607e1682f00069cd881f83f000d25af62b07e000055b179208802132f51ee37b3d928524c0ffcf, 0xdecf258f6423d750b336631199db34392e4419c4e07328cea6194050c0b0bab2a986aa9228a351460904e89c0008b0518a3001df0518a3001b92348a3000028111323d798f34392e44fdea108c009bd9e4de135c2fcb1643, 0x15f3c10405b6774ee6aa97361b7e602686a8c1b2cb68c42b800004decf240502226407fd40200bc272e9dc0b9ae6da37cc700c9dedb676cb99b2ae1ececea5cfb3d865be32c2c235e1702f00004407fe780a265ea3dc004, 0x1a400020b47b7b6c19200a00851b3b6663d607f10aadbce15ba2132169d077b451fdf138c682a16800020b47b7ad9c0500428d9db331eb0acf2ba203ef744c83b183dd1080527ef80deba2752957aec45a000009bd9e4822, 0xc42ab6f1056795d101f7ba0142d1e48641afebba0af80ec290c1c2016800020b47b7b6c19236703e010a362155b78befcc10159db331ebbce159e574407dee8990d2fdf2ecc6cb02200a95ea5776435c0000401441a10183, 0x16800020b47b7ad9c0f80428d88556de2fbf30405676ccc7ac2b3cae880fbdd132169e90e571f0ed913a0b6669ea0842106c350b71a15efdefd8a8d689766a4934b0220666730b4001a3042084000105a3dbd6ce07c02146, 0x2a753c8480000802a5dabd9603940000aced999bb1eb68f6f4027ba38cdb9a7a82c20fdf1a5cc688d4b2cfcd3353afa09276283640000401572da25ccdecfdc072821ae0000500408251b3b6663d6d1edeb671688cce3644, 0x1ae00020b47b7b6c1e501f0080fbdd00a2645182b621cecab7337dfbc47adbb1ee16835dcda3a1b242491fae3f72ee581107b22d000004014397d3a3f254f67742e0aa448c003ca00802ba0ef6b98d1072a3f2544d18a255, 0xc08c359b5de2a4000051321ae013d3a3f3227edece64f5dba154e76cccdd8952e0aa44940000a2640101f7ba082d1dcd8d7b7ad95185b0795d100fcbbf4e8fcc89fb7b3993d76e8a9f4ac667a48c448c000040152c0883d9, 0x3ff7c051320080fbdd04168ee6c6bdb0794f64a976776f993d72a92fe6000004168f6f5b2b670080fbdd00a2658873b6666ecb8094314a58d13eb63d2fe00005152bd6548007b92a4548003f82a454800316b63605725ef, 0x85a4940000a2640101f7ba082d1dcd8d703f82adea3a6ca8c05a5b079448c92980f54764c5529f5c65240e641d448c005bd474d9554e212abe85fb0cc5fa650007df009ee86bee82a542fb3e6455233310fa12aa62800123, 0xe2036cc698a0000284576cbdbd499df15c0accd8b653314001a3b9bc156f5b2a30795d1005132009eccecc4724a60260f941077b59ddeec0bdb18b752ca7c55998830017eafc88a69bdf61698000001186dfabf2228c2b4d, 0xb7ad9c5a3cae880101f7ba01448c270837b2628c0162864f26e6344328ca0cd655cb3f3841800da2b8cca0000080fbdd04e03f8285a04168f6c3a200a61b306ef794ece191dbc32f5cf941518abdd8d19db09c097b78abe4, 0x13e003d1ede13e27c006ec13e27c0004168f6f5b3804107bdae634407dee80fbca737d07f3123cb2cf405376e2a2d0991552fe4a15eb141b7e9ca9ce52fe00005376e2a4c802380f9ac509412a1ca48c0001f082d1dcde0a, 0xe8207f053cae89ee8991282546355e82a9610704f800168105a3dbdb60f2ba201f0080fbdd00a264e6db3b6547582841f41dedf9ae637668848f2cb3d6510c0929801ac364bf90909c27fca60f10511e312a4106003dc89f, 0xfbf7886b0d92aa394c6abdf540abdbee82a50208332019857a5b7a113e000027ba0144c86dfa747e644834783943322a7940c8394000040143951f9061a47286c800082d1ededb001420ee5b44009bdae632407df99bb715, 0xe44c36fd0d9000f24027ba0144cbd3a3f3f6f66191061c9ba024ef8cda7ae1aa6e18a8246ee3f0920037a20818a0000fe0a08202841dcb6882d1a3dbdb60f2ba200407dee899741dedf9ae67153d6c904f8eb18a0f17efe8, 0x1420ee5b44b98c904f81fc142d3a200407dee89918d57bea8157b7810aa73b6663d7ba03b10696c3940060a01572da2347b7b6c3a2004f744c9e4f17092af46cee80ec41a5b049000028990043d799b31e76cd01cdc93f7, 0x1cac90849ca1a48fe0e18d054124000040141d88323396d9088480013e10405083b96d105a347b7b6c3a200407dee8995cc1cbe9d1fbd920c72b74642cda7ad19ae0ccc4aa96676079f59549968182c072800082d1ededb0, 0x83d10c1bca68f6f44189f093eb8694200144c81f7ba1ae2d2d801fc847ad19e665f19d8580ea55311f3204e1a40000200a148be119cb6c843480000a2640101f7ba13e35c0fe0a08220ee5b44168d1ededb0795d1024dcc, 0x314e01f2df9bf48d7be8e51ae00371cbc1ca0004f8830080fbdd00a1a41d919e42c8871869000093eb8051320080fbdd09f1ae20c5a04168f6f6d83cae8807ce50d2dd0f64ecaf81603aa2384e7ed9917e8cc1a4000021ca, 0x13e0002080a10772da2347b7a07c0203ef758284f849f5c34ae60d91ae1d97c36e1618ff1efd66d6f53e904900027c5a04101420ee5b441a5731e4f1707c07f050d9264d1ed8049f5c7ec027ba1af6f7a22093b203b1fc32, 0x70177b3330dced7bd8b312f9448c0004168f6c005083b96125963326896f40203ef744cb216441aedbba0ef6fcc41b8ab7647e636830ebfa44a1702eda964240000401590b221c66dc1d86b800c078158b0d20017eafc30d, 0x6882d1a3dbdb98f278b9236cc827218680d00002080a10772da25cc792d1ed8049664cc05a74403e0101f7ba0ed0d5b700ec7e13834380bbdf2d86b15bdec5834000082d1ed804966002841dcb68807c0203ef7403b1f84e, 0xff287a7c083000088055b3b9ae0034000008b0b7b02201599b3b146752e7f7c0ae07c0fd375be9dae6c777dfbc4fdd8484900007c2083e008029a3db0b7a20ee5b44092cc19909f1a44241fdcc0d1bd81f80008202841dcb, 0x7c0ffdd38184d0c8280830000137b0220141278a8680400fdc088315c124000220080281f03ff75896137e815c000050220927af8a804585bd9e4ba973e2bb7c03e07feeadf4267361b769fe886bf7ef111a96cfde60934, 0x41ee81100a09dfa38afcb1680002480a0444c8025b3ba77343439bf99999a3a306ca8eb3b3813b2e7ca1ef80d0000026f679208805049106082d9dd3b9a571cdb436e8d190b8b4864124006f43ee2d000004decf241100a, 0xda61419ce51169f7ef13f76127acecc352461b45a0000440282f004dedee81003f84c2d2f17df7eec278acc1244f260e42214087884bc11c9be3fcc7b1be67f1512362c48c006e324648c006bd97c48c006c22d242400004, 0x68cf6f0f26d6c41aaf0f2269d8ac928000096cff6822736d19eda6d0d5d86f461e64248c0005e044010050b40e2082d9dd3b9ae6fe63466ced970f0b400017891004decf2405022264124887a70d1ee81003fb7ce061339b, 0x24b952f7b3b6d4d3f8b5ec286001aeb63ca2494000b40bc489e48220080283882024772edf2216cc496d8332bc3c89c9143c86169a4359c6a1c40036269d8aca1800168088053c90bc0103882024772edf2216cd6cff6922, 0x3d68cf8fe66cec519d4c350e2000388b40bc4880502226450ede8d368ece6df6512a4c84b4defbc4ccd862efc1ad2ca1800008bf81134c7ef77985ac1b665a400022b9402b21e3d6badb1b5defbb4c2d86bf72a4001b3643, 0xc3d9d99ea1773f962196f80b8b08d787100017805022264012d883f0416e41197663d76b211eb443509b323011990ddcb1fbdc08c000220080282f071b636e41f8200bc00091004decf241100a1681c4a188dca9949aee42, 0x7920289939b246571a33477b6f07a36f86a750b336631199d839deec0b9b1bcb926b99a31ab481380003882379202ae98682461a000023009bd9e480a0444c80ffa8138082e9dc0b9ae6fe638064ed0da33656cf99b2abdb, 0x9bd9e49c66dcbe03b107285be035300c0b891aeb37ca61680005a0e2178050222647ac5fe63cd99a1c90b40001a01100a1396fae5a216cc0137b3c9c86719b707628524fa785a0b40003402207df3c38db3046178026f6, 0x83bdbdd00a07ee0613050da608edf39b7924c8e336e86be91e186dfca20c887a78382810f7b58f94ac5205e0000137b3c90440283409cb7c2d0e336e0b41da499420b40002d022014272df5cb4421a01f7cf0e36cc1185e, 0x141c42d02008208cf58d9a84230118000440102d020083bdbdd00a07ee0613050da608edf39b0e2f249905e092443d39d986af0c36c228382810f7b59e13df8ab765da4a02fd2c62943e8319cdd1ef0118000440102d020, 0x1240f8230440100503e0076eadc8284ed50b337061199dbd99467530c81f0000460281113200807d8f020b808ac0f80004602811132c847acb9542cc77304666817ee49a4dee11ad7b2965462412d1922b09200011004, 0x84d99b3b5b1b7ce6c2482326434da133d2a6d9591a3afa416beb506c73ef2586e8f3d3dca44e30bc0032a80401466b2cfce0b40001100407c0801ffba014e07f3426a84232d884903e08cd2dcc4223fd94153335967e7050, 0x9207c11d42ccdf984667684cea7698500bd7303407166034846b34ca40b589050000088050040400fed8dbe737ee811fbc961e7a7bbcd1b6b0a0e18d0601c4003b1f54ecfdb8268101a0000220080f81003ff74029c0fe6, 0xc4b847a09a109dfa2ef3c535a2802f1ac05a0037605e0bc0036e0d00bc0001100a0080f81003fb636f9cd84903ecc9980d267208d918d3b98234287156680b728b3362df7ef582d0000880500407c0801fdb1b7ce6dc0fba, 0x8f01780000a09207c1100407c0801fdb134b6f9cd850e2ae0457741f75897f43c5140138168d213f7799cb50bd98446c0c3358178000220141438a80407c0801fdb1b7ce6dc0fba09207c11b32646cc06989fb98d40168ae, 0xbd730698716cb8682f00000802adf2300e3d051d3c514087841871001d063e15b170620418005392d8c40710000101100a07c0801fdb1b7ce6c287157022bba0fbac4bfa1e2a1e1401240f8232646942f3b21906346dfa7, 0xf75098d6f4102cf167fa1e02c003dc8540a8000050220080f81003fb7c08ee60d3474d9428715b62e6dc0fba0924cbf44260e3d04543c538c87bd087100008805050e2a0101f02007f6c6df39b703ee81193215d894277e8, 0x440101f02007f6f811dcc1a6d942f3a905a141bb5b1736e07dd04903e4c838fdfbc5306ef79476508c640640a9ef3742e002db4f320a0977e9ff792a8c554836f41864058000040440f81003f702179d4f940156c6df39b, 0x2cd1bef8260477302f02df75ef25879ecc832059deb13cc58b3b347def986d03a02c0000202207dee81000a07f6c6df39b047731a17d202c0982f33d05a141bb3810924c82d3c165f41bd718df79fbc956e8aa41680000a, 0xb45651c7bcdd0b82a901600056e5b05a0000281100407c0801fdbe04773069a3a6ca1799edb1736d0828376e2bee824ed35dbf482d74102c8e283188cb2c525b7cefa649cc30160001240f8220140101f02007f6c6df39b, 0x9207c0503fb62e06df39b0bcea40b1a50b5ef028376e2a08c99426e82f149418d0e3fbc41800dd0b82a9071000ec8340060b40001680a044141bb7150080f81003fb636f9cdb81f7412411932b9834c0b426e82f150f128, 0xb7ce05cd850e2a0b42f3a902c6953f7dd0b5ef258083da7fa038faee82f04504bb841fbc0b0000080fbdd02005a0882481f0140fed8b81b7ce6c2f3a902c6942d7bc0a0dd81193231bfbc950710e20000203ef7408016822, 0x798aee6f6792aecb17b3b69fddfb0570ac2a7d740413bd9e0e0adf61604020000140101113204605820db2b7e0a13b02017e1bc01f5503f50be63e5b72231b3fb263e5086b803000028111320081240f83ef740801fdb1, 0xec064de21683005800003cc57737b3c9008aecb17b3b68276027cf0142b6c0fb0642ec848dd098cd1cde38c38cdb83b00a00000d5d962cc5771e4fb3dec276027cff5d6d2ca3325aec82c0b1d7356f7f84a8fdc28005000, 0xcc56d056d81f60c85d9091ba0d1c0b02000000ede662bb9bd9e4abb2c5eceda016665d9d90581808c75cd7aef9f063f201f02c0038216d03e00001dbc00998aee6f6792aecb15b415a582c0fb0642ec809b8c956719b7056, 0x1ec1d909102c00001d94cc4aeeda14afd1773d9804dec029a281615b607d83b212201000003cc5771e4abb2c56d199767b030118eb9af9e6a40b00000798aee5b4b78028103326416058e975b9e058050000076f005004, 0x7b3854de7447f7ebbe7841951be18156f2ab6ecb6424993e9016800da231820800b6177d8783f001f98733d907c00001dc02ecc8aed5c967e0b400022620d6d023f79825b92e139046002d9de262008800091f77e7732020, 0x83f9bf58819eff3cd482d00000d003457ed77ed801676c082581990440b58e881bb8107aadc0092c881000000790ae7643a84c7c46049001f98734e108200001b45bbf6c0117bb7ec8001019996008c1683ebb8f277b03f, 0x24003dc84d09a00001ef6792ccb837b0bbe4cc488223240b400003400d15fb020664cc7b3bb67cb6cef166496066416ddc793bd8c6101f5df3f7c2927eed6f060507b26f0d4ca8fe0c08aaced0400018eb9a3521400003e, 0xeee6f67920b5db1337ca1343005e98cfeddbac7333d10b8b02df03caef83f0478542f000007770726f8f5d2a37b3c976c4cdf2860025318b8b02eab70336dbb2ec5c09405a0bc0037185a0b40035ecb80b400346012, 0x76c4cdf284d64af67101bc92608c00003bb9bd9e482d76c4cdf284d7b208cde02300000eee6f67920b5db1337ca1802f7cf7f6edd63f44046667fa091df03c811800007bd9e4bb6266f9426971605be0795df07e08f0a823, 0xe8003821820e2002a108ceaa1358f0f0cc8178006d60e813400003a84230b17b3b61d46defe66484cde4dd26ccd940082d00000eee3c9dec08d8e975b616f59932476d88099b257ca08c00003bb9bd9e4823b616f599324, 0xccd9d8999710506643a0831c604fa257511a00041b1f6499107d897aeaa6c4180000658ae95bfb9803ba232d67bc15b2e3a48c20c0054211858bd9e66ced98c2f6420939a18fb663e0e4adfaa80c5d10a342887a1c461e34, 0x1cc0a04f542119ecf3367604577d993d99601d332083f6f3de63083001bdbf309c13c001025b3138001a2bc8008330103f640008c16e66cecc7446fe6eab6cdc4e6d64ea0eede5967a234000030460b440b1da84230b17b3, 0xfdea572109f00150846162f67e73b383e1c7ec0468000076f2d7db3b80c8841800da652b1207400000c023f668a800663c804008ea108cf665881688d13c4cde489c107ee09e03e1e1ec1ff074e896fdc6326046001e489c, 0x13e002a108cfcc4f2195e2612191c943d1c06e260cad8b2d3038934fdea57210ae001eec7ab31acc38ccc8a800000eee666cec51aa108c2c5ecc4f09c864234d14085523389e5e2612191c943d1c06e260cad8b2d3038934, 0x3184046fef82249b8700194bc15854000007c8b7b3c986415be4a5e1539945400000608c41dbcb5e012ee5c5a85999a3f447942333b7b32c45184ffe61cd0c8140b10322a2f13090c90f660b5bbbf833b3955810338d10ae, 0xfdece329dec3d0cc7b3c0a976630714b0c569a52e0e00f0002f1615645c8b1038cc6ad4057000007bd841dbcb5f50b3308ccedeccb10730fd9e88cf22c27855ad9d7699881c63266ca9fb81b4bbda2a3fba9b550ce2f6767, 0x787fccde2e6993f3c3c000458e845f8bf001b905f8bf001bf45f8bf001b40be0bf001ecf1038c63ed419327ee079092e4ae961ee3f7cbb1680002b7b3e89fddad92b699881c631f64cd953f70369790af6cae550d91af878, 0xe07d87e7b9a378f67f29730f0003dbf9cece89c680009833fc63000f66404780b400000c11dafb7827fa20ae537fdc545c1decf24418040ac1e1fbcc1c265b85a3663e0bf9a430bc859b58eb1f17ebb4f75d02045f687f05, 0xbceaa5993b2f16c865dbb4ba1fbc389341f60006be0af76cc5138d9000cc9d92271ae002f1615663c8b1adf56b834800003537d104fef679208c41dbcb5fecc570780322d37c3024d6319ad92b3aed306862071863193365, 0x68e51af2912000cc998e0a2020000182313e2a041dbcb5e013fbf440f03486cbf7c27c887ddf5664cc705078001c886930f156d73105f6058ccbc5816642d06e58fb000d6c959d71b3e707d8d9000d30ebb5b961ee33260a, 0xbbf84b0eafa6b44a934939284003821392720037614f2720037192a2540035ecc0254001ad92b3ae340680000062a2de5af202448691271b249c00003b5e40491bf715020ede390c27f247d92700177efab47e4584c91800, 0xaffdfa20d21b2fdc91e131f61e00000313fbd9e4823b796bc020780ae15854fae24fecc5a18cdf1e704e8e9838667d801f284fdd495e215cc8839ac8c1f8757d2a48c101841078001d9c4ef9c0ac342f10ae644d1c39ac8, 0x404aa1a233d2a60332cd9c284508007a3564508005d435640f220fb000d75b07ca1b200001e0bf31706a108ccc6c25a42d3ba86ac81e44150000b17b319c3c20409f00000c4fef679208c41dbcb5e010540787ca58998927, 0x5a60100000300808c3a078fdbfa310dc1a84230398a8c17e6028bdb13fbe2de5ef1b23eff30e62849bb2231fb98d119ee3ecaa374a180000608c3a0780a2f6ff45c1fcc15c140e6c43fb6a108c0e6d1ede365207c1781dcc, 0xfdbfa028bdb68f886e0d421181cc4fef800850ca78fbfcc398a126ec88c7ee634467b8fb2a8dd00800310b6669985ef78d929e002a108c278c8aea31f207910a180000608c3a078fda145edfe8b835084609f00998ca193c, 0xf000001f144dd99b3b0e6fcc1e2f100161208b0607800000c3c5d92858f8a1fd6fd81e0006d24fe50c00003bb2a03e9fec284001a233dc7d9546e878000d9481f05e0680896a430e6003f6dea04600001823b5f6f03a078, 0xe96f2d7e66cedf98026f84dc1e3f467abd57888cb47e885182bbc9050190399436b6d32efc2dc8803990071e3e8083c000287e50a1800da5db8a1800007be1375bcccd9dbf3624ed3c50a3057032f24140730f0d9826e17, 0xe999b3b7e6008d1fa214619c15ca7dfa2018d4a9074000e91ae1520001886190081640000003e89f9b3367628c15c3c0ce68e1d2d7d42119988023090c8e48a1b5b1a1832efc2dfd0cc0c2e64bda4419dbc7bdc53c00003, 0xced843335dc2ebc8ac0dee220624a7b3b3a456c006f43d853c0000300808de574468f6bc3a5dcb82f277b175fd015c2b0a9f5c1e0115dfececc2c0bb72004425d874001e9d5b2bb20000001dbcb5f6c2deb200f000001878, 0x601011b47bbe1d1e45e2198f2ba27676619925815b2b9773c17e61ccc2488199c191f9ec8418f0557d70b19ef064ad800960f2ba2347793bd8bafb580b60472110333be1ecc785246f3064192aa57000003960d1c02146, 0x793826581992e2a498126b724fde49f223ae6f0b4bd97625b4006e92d25a4006d0b045a40013f7624fc0077c27e4fc00003b703937c6f6c1378b324b0220664b8a924d6e4b910df2ce59c006e994459c0042d82e0d4ae000, 0x3222a89f96d221318b2df8bdc5c8eb985244ced3b824c585a4600e003102c0c0000064fda3f44794572dc6f6bbe5b663165bf05c8eba772d25c53596d000f29a3df8bdc75d9dc17bda614b9000d84594b28000076e0baef6, 0xac51af3e10e457e2f71722566149118929eced3b824ca4380b3a252d32ee581109ce0600010013b39f324b02d2002929672ce0036b5632ce0036aed6a460900000368fd11e55e22b96e37b3c9c1377fdac05f9e3937c167, 0x67ed34badcb03000001de26b7305e574468e549a75ed66d7afb3b20cc974a581757ef604b71104b859c00003b7b6c012729737bd9a700e2b600199330b70090000030e8f22f10cc7ec01011bcae88d1eef95bb71824ae018, 0x467c7c82c0c2d2001a233dcb259c0000364ecaf2add967a1d000003793bd82b82300000c02023e88062dd5b3793bd9e40577b60600000300808da3874198f22f10186b6c42d85bd69e56cb3df8bdd8d19033b613726f6ddc, 0xb7809591321df1d30072332ae5b4007a320a414006ce38441400003e88060025dcf056e33367628c1d0b3ddbb984f0818cee988cf8f90581833800003e88063f43c8c43652e0dafb78f6d910230e97349e0ce2cf73081f4c, 0xc67175decf24b4bcae88d1c0c004f763d598db007f7b8c4b3b244c610d654ca4414b6d94b5c026f9d81cd108dae8e3122fdade0576427bb2200eb968cf8f870870414000036623d7ddef6f5074a118e3122b09fb4e7, 0x2e4000018c1793bd899daf2eaf2ba2347b96cfee496d01cc79b3756ba185d01666cc79db3d66828c465fbc056981c46f9722da0014a6bd8e05c800003e983077b3c9467c7cabc35df051bfa6762e399ae875563cc080096d, 0x68fd11e516919cf277b17520b6bf048c1266fd8667b80c05b4b90a4f481b5ec9bc7f7f3e634c92d8830520000065d8be202804d945217f591ed452000dbb158bf800007c148d0552f80011820c4045d80031eeac8c106202, 0x6b9df7084175797ad9b1c83a47e125540ca45a400392c6bf88b725c2b60037e90520a0036853f20a003748ce19c0036857f19c00001bc9dec4cf913922a58d7f116e4b8b08b8ce626299cae30f6b62acad8ab00000c0c004, 0x19ca4bfbe120aff24b6800f516caf0f22dec56f9835c6a0f67a62ce2ae89f7c2bcfe8e40677c9fee08cb6800dec55d1995700000c020a4b65787916f6793fb40c5afc1230499bf668a803dc06007e2ad4d8ceac49dc8295b, 0xc02018149fb6d95e1793bd8b4b3107ed178a7e9b7820d916202da024b00ad61f606f6321630c67225cb2ae4377c30203229cf764f354260020000076f1916206623d7dddb2bc3c89c96f6793ea0b6b21e9855f7c7f4, 0x2e56f1fb3454000585680000798ada33115b6055db22642e30b900000798ada33115b604b0009b29bd9e483f61ed17f4decb7820d8c319644c8710644b9655c86ef8604064539eec9e6a84c16900000c568a400000eda018, 0x6618c3000dbb160c30000066a8c1000006434868000136519e2adcc4061988a4b0308cb00f5f76aef7b3c9f66588098b4865be3fb94d68c5a40cb22605734c00000060640c8000076f0b480000798ada33115b604b4de1, 0xcc40240c7bb1eacc4525818462b5a3f44794e3471bf62d208d9132155a7b807644b968cf8f8708701c000662030cc4525812c0026ca6f67922b556b3c3017841fb0f68dfa6f63790460659c64e42c4343d98230d27c56800, 0x28c44aef8a9c3ac43d72163144a8c93b713b558a71397ee448003f829c538006f679308d908e301cb0835a338e901874992001b311b18a00000c548a900000ed7989001bd9e4fbb0c02b4c00000064cc56800decf2402594, 0x7941c3d474468fee00218071acc4559750ac51a96e2132358ab512a6657b99d92229f9532930132539ca7800f4a9e4c9000decf25ecbb7379ebbe7ff0254000babcae88d1c387b8f51bd9e48043125a43c023106cc591056, 0xdedea3dc507378cc5e4ff45745c50b302833700aa9cf328001e4ef60e1ea0027b829f41cde493224fd9e574468e601c6b31156cc93bdeead45c59d9225a885b2a652832828aace7c42095cfef8324000019712e2000893f6, 0x662627d46f6793fd0d317139ec0ee6b272166480000321642c0011267648b2a65274453c00175795d11a3870f50603dc6f6792010893f671acc45594fa0e6f249992329be0723b73223caf733b244b50e91f8ca550089000, 0x3125a7120236b6ab45714f0002b8690ae0001c3d4180f70011a3f4422453dc6bf636c08c8900029e448bab470e1ee3d46f6792cc456992df0e7ccae21927f1cde14f001bd9cf8e43297bb830f276e6540072261f840ca000, 0xc84b9874067001880abb50c88670003c9dec2b59916232b854cb3f7be9304b75a0a2a19c2b5960a14b4de191950edfd706700075c95da032c0039115bbe8d73beabc82e654001120e1ea0c07b8008e341fddffeefdaf0e13]
private def sub_c_0_8 : List Nat := [0xefaf65dba9bc2105cde19119caf082999bd6c3263336ca84892529a45c2ac0014f662625003f60e1ea1e4ef615a448c07b800819ef0f22156a6c67562fe89dc82ef832a56c2b0e4e60d7283bb7c206f154ac71cc6718f756, 0x2b656c000b267970ae0b462b6000a7b31312801fb1120e1ea0c07b8009787913921569deb529b2a58d4cb7e22dcf2e735a00ac4c4fe03583e2ac00112bc3c883814f0ce64b7c0e4662625003f6f50603dc6f62b7cc0a935c, 0xf495bbf93c30e453c00003018470000e4792c77a815b1e58fc3711c7f81b8003c9e9f0c72c8f200000c2b8ab0001c3d46f679253d988ad0ce64b7c0e4156cc8b10f2118edea131d7356f4adb256498ffa7c31cb219c00003, 0x1d2edcbf00022419da29892d2c8b107e9e281c3d4180f70010bf7f45755a893fc963f874370003125a591331f50603dc6f6792f6c4afc74ea11c55ef837958bfb8e4a5a2823f0f01d223240d420dc53d733fc23411c0011c, 0x902ff0fcf050e411c0006768a624b4b22663c5038047f16c87a65cb21acbf2c327c7e55f7c1a60dc11c0006768a624b4b22fd3c5089070f71ea37b00408f880376f82fce68de3d908e0037b3c91c855f2227efbbd85fe31d, 0xdecf24ecaf81d22e1fd10227ffc867070001743346630dc001fb345400aa033800decf2402070f51ee0c01120ced178a7e93125a591047bc25b7913db12bf1dc90ab9cbbe0de2cefef5887251520bf88506358fdcc07494f, 0x22408dfb3454000fca97676617d9dbfaa2001c0829550e0002f0847decf24027f75361c057f9c808edc9fac219c44800722725bda83ce559d588ccd1515ff88cd8e515e002f0f227241bb7b1d90e0be0de1cc0ec1c000110, 0x8719643d995001c888cef67936f41f96d329d9c8e1cccf4ede036663b2b98bf000ddc5b4b6800eed6a4b680068fd11e5023550fd8a780055a3937b3c9c8972cab870e88a3811e3f67ecf08907000000c21912001bdaf0f22, 0xf998fc790af000ab472047decf2402070642d9782f03c1453ef0867157fdd4d97e1a82bddbf9c0e00014dff755a3937b004201ea867105140654ecff29033a4810d41a80014dff7decf272166d2ae57d9e05f2058fde1c31, 0x6cf78721195b7a0fcecb1dececc1db87000000c2a99500000c2217e00000ee495b000ab423ef60e0c75cd175e7178798722c6ae4857e442ae3519003f6f2d17f4b5b0323193395bc7e3c838000443f331f0d4000f25b2f61, 0x42c764b88ad584678000031f23e4007b9338670006ee338670007a3dbddd8ce19c001bb17999c001c0f82b65decf2423867312f6c55b21ed382ac08702c42d0cb0001c9bd9e48702d256cbf34567f8fb2cc31c7e40cabfdd, 0x622d2fcafe4c26fdde194432d5bb3b21ef3399a98a881b92b69814e1b80038129832c001b2ef633d6f457b467346f1ed9961f22bc000e4e07c15b2ef6792c74cb5b1642625e4346338470e64067f86f07c85655af16ca617, 0xc842bc00322c14bfb7b3c93793de859c6c84b98af8e976e678000af5fcb05edef67922ac28b65e07fdcb6f051b9fa40cd6e787e54de4f7a16a20e30dc0002bd7f2c17b7bd9e48ab0a2d9781ff72dbda4c4b21e0b6c6f039a, 0x15e39381f056cbbd990db1b0211c1160a1b98cef55dfe88f29cf94fece80b0d85676e1ac80110838678003e5168370000e4e07c15b2ef67922bd7f2c1312f6c55b21fee144b68dc63b6c7f4819adc859e199e834ff3d37f3, 0x1bd9e4ff76e667c001890cf895cfb1db623937b19fc0c4fcb12c20db7aaf08c1e44c3cb8a16348f04130b500e7606779900e001e4856f92414d1cae83452cde3c5348003f7a95c8468c006f67922b45a0c1bd467c0031d, 0x31219ed8dc6c4ae7c039a5664c99bee20c2ac41a65dfbd82cc038001c82bf81b65e0a678c4867c4a67d8e80711950ae1abb73f6c6f55e11826039137dbe89dda58ce349850aab4c20b883f7957c84694000ce2abe66571a4, 0x1c0f82b6510811c338dc3138299088400001c57f056caf24cf5b1bd3781cd172622d2fb0f9576d85660e20108c8bab257108000038af6cbbd9e4b21665c199378b15b882e30c1bc4c2da63f733c00057f03e0ad958e99e, 0x4d017e7a7a7346f2137e5296bf8e6245108001b28af00f6f44234773f8940380000e2bc72084bd411f1299f2e56c6f073010800023b65b7bc0f82ef6792c84608adc126016106d19c5c7caa1e9eee6882dc3510693f7972, 0x108c76e3302b62c8411ef6792099cb405f9e2bcde0e60306909fac22e2400884a715e0037b3c915a678801a400000c5519e001c0f82c262962bd22c025fcf0eb40af00073295d68fe7e9b210af00008f81f056cbbd9e4dbd, 0x27e625c59a5adfd08d280070201f7c703e0ad977b3c9c4aea41188463b6c6e33216042bcd2faef6a67c6616d84c470e61bc7f82bc005b1703bd9e49a4c0cb083697186a808eced3c85099521bc83469400007df0e0712ba9, 0x3122ad90f697536c73b31d73599be60d3ec2a231fb0007a00057b8100fbe381f056cbbd9e4dbd63b6c47cb21378625c599c238bf8e63fcf5df3cd260634ac0ae683d216cf193e171240f40000307a0f4005bd63b6c4d22c2, 0x1520035f12e15200003ef8e07c15b2ef6793b5c1e8470ced1fa23ca2ea53cc4878404159ed94664208854858bc579f0d892bbf99435882ecf165db90007a00307e106b6248000030b016000007df0d977b3c97022bc1eb46, 0xc48624026f67921588b3dbbc57abd9962014162571a39772c0ccd6af3b010957aef9ee6a54058000158c4bc9daffdfe48587206306805800019c23ef6b7ac76dcb0215eaa3fb8237b7f24040f90004585481915e003690a9, 0x675095000e0bc0c03ef807ad94339896423e7f4858216fdc637f921600003ef800811f81b65e0a19c1e9896423e7f4858dec065e48abfee341a61d72575b535dcdb73f318e90b0016cef126b18c75c95d6d1a000023e0a, 0x1a1e2eef9a4315eb8d3bfc0ac6f2130d0001bb17b0d00000f403ef8e07c15b2ef679201023867313891908f9fd216055819fee34085df9bded2d99b3ac2794588b5c6a048adcb79ca6c09b05caf988871fb29cb24a82c000, 0x63ae6bb0f95fc8f0c9710229e00001a76f9e0a3fbc050ae2d497000cc406095000b637818eb11b7b855a310b00062709b21b63781888f90001601ef03e0ad977b3c96977830a635643fb791189bc2d18ce332e0d6f48e1cc, 0xe0c339c5fc9c4a210005e2bdec30a78006ca0f42c0f9216c8495007df1c0f82ef629e2100c7ed618aeaf7884001be2f15c6278305810182e3fd00c0006ca0f42c10b643bd9e4dbd264d1af1084f51fdc56972e0c210003c9, 0x1a0000950c1fe9ee1490840001601e807df0d977b3c91a03e44210b6424a8a78c1fe82b4b8f06bc3c8b1ab116a05cae3018c409b98f2880300007719207e5c80005807a01f7c365decf247c90b6424a84214f183fd0c00ad, 0x6bf953029222160000c05807a01f7c10b696d32f062064d7aaf0884e44e4842000c4bbd9e4bf7ff2212f4db3bd4c2599706f60c9bc58ad349882e1900f67eb9410d06fb7d0cfab9cca0c84590b000e8419032000557cccbb, 0xb7bd847cb46c417a5910070000602c007df1c0db2ef6792624423463396f57f31db6242d99706bbe69188216b9ad005380700000c538a7000d94c488468d6f5c583dfda4a80c007df17879103f61ee48c916e62675ef5b0c, 0xd5e2cde5cb442d9b10644718dc519e130ecd28eb92b2e635c2c00000e0f423b47bc582ad9dea718d9985b4c7ee1600061fbd2c881e800006004008006ccc8af15b3698c2dfb818000f25b283d0b001d90db1bc0c75cd34b, 0xb67bd9e4e4401c55d19f1fdf0c08055dfececc19060a63f7aba23ca86a8082b01f31f2ecde100832edfd700a00011f7b34568ffa457819bd402893b8c01400003ef603187c008580b00002c33000fbd9e484768ad1ef15ea, 0xed3d114dd6e2da0640fdef698319fb8584ce5aee7858000c75fbe13721c888ce7accd741a45ef674d8199a65ca64882c0006c0ccf2865324407c000070b0c76df047bc56cc0534c7eec25a45d00140002c00763b6f823822, 0xe89fdc2c04700801de48d40f0c805805d69475c95decadace302654846ec8913b4c0a4983505d001bd80ce447ef84c6305dff299ee86f82d6390abaf820471c2e8000061742e80008e01003ef6792d98f82fe582f6c55ff7, 0xdf035072157160210817a438f01842000f36a1442000deca6c053db033da42c0070bac76e5dd3604c437c07066177ef60840ba00023ef6792ce18c604c0acbc86e4f224cf04200008f607050701b81c0006f6536029ed819, 0x63ac42e985d0000282c007decf27b3b306403518edcbb021ed9f91230527c2f98676feb8420005360282c007decf6fb48190ba211bcb306403518edd30e0c0b7c05d000f6d4df44fee01c2c644decf25adbf7c2631bfcb0f, 0x67e35ddb95f5f02e0e616d2160018edd3b97bd9e4faef9e3937c30214e35cc10f939235c000033623e4006f679244ae5e4493e47cc30980798fe5571f378808c78d70016c2efb1d62174c578000141600385d68a212d85df, 0xbf584d8cb026b59477c5f924455c86b2fc538fc890530a60037b00a7b6f2455a9b033da42c007660c806a31dba61c1816f80ba0000505d216f6c118230001740380a0b191023804decd15fb20015fd9d98320c143518edcb, 0xc89bd9e4b79b600fd8edfab9774c0b33f63382afc8dc63ed69ab6f8c5cc08910a7c958fd9405d00011c11def01416003ef6792f6c55f44537da40cb330bade4298d469584f9135cc6a14c00047bdf9137b3c963ac3ee5dd3, 0xed2145cd331641f32e505d03fce11432dc9e1c000644c7dd3f1ff1f467e57f51830ba002dedb064014c0000a00fbd82385804614da2a000bbd9d983201097e46a15263b7eae5d8176ccfddb8d704600023def66e801fb345, 0x1408edf31d73414da33db156147b487001a07d9d333c899449105d10829da1b3cc8c0280063ec7fd3c5380001ade45234e2af7bb7c78b63e69b05084001f302e85d0008a00680d00002803823b7cc7429b46decf25ed8ab, 0x47e4fdf29050e00000518968cc7411dc200f6f5b3644160e6b7b3c9b9a29c7371f46613a037cf0ba0000380a312d198edbd6cd912d839a254f24068a72aec937c1a6e70cdd99b150460037b3c9680cf08900d00001f7b3c9, 0x68044993fcef9a6083ef3f401860381d92352d8568840d6139fe7cf046003dc88410800371bf8108210006e4282210006f679260aa108c00ed9b220b00141c08e06b708690e493b1f21c0006f67930d603056777eba289a4, 0xe531a6496c0d60037b02300e028c4dbe0b19102eaf81c9be3e7faeba6801c5bc8792472364c937813a953020ad59e1aa9b0d6000580b83986702e800014625c5b4625401f7b3c963ae6adedb06cc2c322023b855084605d, 0x1462403823b7c1632205dba6801c5b46791bd9e4af8f5df3c721a4df04fc35fa40e06f02752a60415ab3c355361ac0012a98c6a4881996045c438000015bd8118073136f82c6440babe3d71a427ff3d0038b2541ac3b1bc, 0x476f82c6440d6a90e380a312801c5bc8255bdaccc6c95c1583eee83b341c3e800014625c58070d671c11dbe400163222a47906f2ccc6c95c1f5a312aba01ba7bbf7aced28aae0c0fa0003399c8d81f40053195d1b038000, 0x4ec0a3743b63b2ccbc587664c42c21b76bae3fd0b37a6d7f5b244e37da8e9e1bd424c15781843001bb893126001ddad5926000b802fd0f21600001a76f9e0a099c04f3835c000564edf3c1415553788602aa9108000de007, 0xa16158db105fdf4c7d205580c2e455000fdbe9cecd0b0ac6d88284c00000d3b02809835fd988ca857715dfa776c767740436642abc590b0860000187664372485b2aa1f75c2f90b001bb17090b00000c260d7f66232a15dc, 0x5525571087c00000ff6d4f17f4c451e44b85c0c3e7e0089be31fc310f80037750c24e00001fe968c282b0dbca63c0c930000069d81438bfee15c2b8004edf3c2b3db55b53da303f3231d051a16b8442c00003fda9dbe7828, 0xb24314005eafdb6caf0f2284dcc39c1adc6ac30958bf001ee2f57edbc36cab110b0f9e70c889d00c0180005719dfb6d95e1e449dbe7c748fc4983e21661f53f082a90f8003e7a768fc15ff6927b7a1f06287c0016c86707c, 0x18b5b94e00f00000c21ee84edee2f504c15471a5b006b65787913923f235ff6fcf051e72d7b467160fc8285617e210674e24effcb0556e01fe90e3a9ce063142217f5538f3daa161d81eadec121d41100067f0f41e8006d4, 0xb785fce3a9b68c859cdc26bc1cc0060001b6b098ed8108800001a7605142c061730aa03c000434edee3745ea09835c551c696c0182200f0ac6d8828060017a8554b638c9d8267edf9e15c3e47e20ab0bf92a9c1588407955, 0xf383d607deafdaab59e05701e468e34b6019734aa92819c5d16117b30960668f300898d403000f46a642200000601aca043c123d6f52ad0af6c8147cfcc5e720790508833bccabb56c9da3a7ed23471a5b07c0185ce57420, 0x8d0aa71080d2505d31f98e01a0008e46c992ff3e780c0001f4de0070476f82c6440d68cd5200a312f20956f6792158424e29ef740ec8ada0e4ff7400620ca390b63f700018007cf0512c021db2bc3c89c9006b2998804e09, 0x69858af76152448a069b966c06c0c364907603c0000468afd8b680d001910072330180000518900fbd9e4bc871608edf5cb0b08019fe44224174359c75488cc3805600c0300691a0e57408359927621271006000e2e64fcf, 0xc840f3f983c0016f6e50cac3173d76d32ac80f0c30302760f00031ebc4d31a43f70460002b0060144a8c4807decf24e380c6ccbf8e3642cdaa911980db7d8970c31d2516f6e55cf67d50b336631199eb3415f232fdc56f22, 0x4000100600f7930d54dce29e01cbd37e72680f00000601462403ef67921580783cc3f9100704768bc7ef143515fd12f538c6658280780001e1580300a25462403ef6792d98f82fe01b6fb12fea63aaa6dedca0b6cf889023, 0x702e59d4b9f833be369f9957403c0000601462403ef679387f2200e08ed15fb200e3f788008af0440f021f4428d090ae5e73281c58fdf8098002f538c6658282180000d7037b0070146270fb4500391007157df0c098ef1f, 0x8ed15fb200bc56cc2664401c0301e00115e55cc7876087be0921cc28cc0a3b621f5df3cc8001000d98f82fe01a1300000f00c0289518900ef24263663e0bf81180dc316fb12b1db7b73f33663cf59a08cbf7e44d32f1615, 0x2772c20c00e00000c5e00c0000077b3c9c8802adf61f63ae68bf0a7e3e8ccca80a000004ad96908ed159fe3eb96d018e975b6010c0500000390b2180600e00000ef6793c7d1999500c0037b0070146240300f7346f2df004, 0xe98c94b000f000e698ebc9bd37883534f691ce1aeb63c4e0f00031db7b6c192325e71789aeb6369ed231380f00002adf31d0025a5a35bdb60c95c5bc8735bd9e49c66dc657f57a40ace0556d31159708af23f0d4f9406198, 0x38cdb8cafa401c0340204768afd90033fb96c75cd175e7e2b14d86a7cb5bb0516a169be005000002f277b00a00e718ca95b2d36f98eb9a01c03c265e90781aadeb9dbd40380031e2c04a99884c0016f98ef1f01ecfae503c, 0x6dc5a5cddbdbc17a5a6bc87175b807f99c18d22f7b376ba4972992201e0018edbd014d342819662705ca71397ee03c0039a63a02800bc9dec01ce3195787e91b7169008d15fb200addcfd4d80e00001c0095b2d3bd9e480a, 0x81e3b01c03c00001ef1022bd4d206e5f16fbfbf070d0078002d884cb9578b8b34f6917b1fbb616c6d572a64e24581727b2f01e000038012b65a58e84c01c03da333e0797280700001c01d8e84c014005e4ef638c655e1fa4, 0x141b5e180c736858d233007f77f12dc6604c437c61573e13000001793bd8039c632a028075b10daf0c067ddf4856cb4b4604ccfb12dc601ec090b6f8348391cfb3065508ccfbc1204158be83c63ccaeca6625760272c9ee, 0xe718cafa46dc03806bf668a011a7b487ee75c95b130780000700738c0077b00a792655e180cf48db8b4db10da0f1cda16348cc211bb2bbe131c599c29ad3c7adef66ed7492e532440380003c01d6c400bc9dec01ce3195, 0x4b4a0001a5fae6b8b68cf2003ef6addf818180c2352da98884b33324de05500170ee131d07800328653244038000070025a77b3c938cdb8cafa401c11c0683cbc57bc2600d000cddae925ca6488260000025a5e4ef6, 0x80b1d7a23020bb6c3c88ea3b91f82e800dd32902e800db81602c000d724282c00001a004bf00a6cf8fcb495b67f96618ef812d0c10023a71601f7b3c90aa4712a99596d2b82b856f5d01c51405537d108105500000cbf857, 0xc157e41f328e601ac000012d256f7b3c901a5f805367c7ecff2cc3012c157d200732b2d82bfae80e28a0285d536174000012d256f7b3c901a5f805367c7ecff2cc3012c157d200732b2d82bfae80e2882c431df08eae6b46, 0x1cc1c2e17d56321c5ea855000004adef6793788bf16967f96618096f4801ccacb60afeba03be02101600517c400036e6b460acab4f6c20b29d13741d90d6c758c99a0e1f55ea8710d6003812be0e2003dcad50e0001cddc2, 0x71602803f2261f8d4a977d1141e60bbd852e1743386b0019f0c385d00003400de22fc029b3e3f475734b4b4679001cadef67928019fe598630c04b6f80abe90ca97c96c15fd74070b0421f005d0acab4f686b840c0d4dd8a, 0x1540e08f85f7fb0c83d0aa0003b4765ff1540000095bdecf242b0720ec6f03e038ab23b4765ff0fa003d77cf9501f0000012b7bd8cd3e0071ebbe7d2a0ec001161ef0e4000068012fd734b4b4666e03999b12b84c641e200, 0x2d2f21c5b3701a5fae680e624ccf10b46078800adb3fb84c772c87dbaf65180a0a7922abd77cf1c81f37c10c04a2b01d8b426f3b01d800e082d05a000dd85685a0008372a81d83b00047ce24aa158002eb8012b7bd9e4d59, 0x1a5fae6b3701cc499983c67f7098edd7cb2c6500594c42e2de46f679248932dfa7ca1f41d9bc1542b27129b80b0c95485f0ec0ec003e560485b7c1a41b8de8808ac001bdbd77cf3494a8863145c141ecb3b67642a800001, 0x63b75f2cb19b2988580bc8decf243ea9b0f42a82c10827af80513d58ea2b10b52c3486f076d590f4003d1a9d1580037b3c907047c2fbfd15b010de79ca0e2a8000012b65a77b3c980b0c85105f0701f4000012d256ef1346, 0x3788bf1692b6d1806dcd66e03989333078cff2cdc2632c742ae21602829c5bc8015bd9e487a0ac1c83b038378160843e0ab2f57ea8ed1d81c701e0a33819d93255076000009692b6d180697eb9acdc073126660f19fdc2, 0x2ddf89898353af7ac2ab300f3828ae1319d40940e6f8bda371cf952bc2070007808921540000d00e004b4ef6793789a317e66f734073336240f02a86bbf4f941dfae0b1e90ca85796c0ec000070025a4ce0674a81600003b, 0x2b6cfd0034501401f7b3c9c43652e131d62175f063510b1882f53264fdf75f2bb632a2b65b020268aa43580020659f1f858000d6ceb92b626154000012d2801fb3450080ec0697e66f73407333414c4980e21b84c41bce0c, 0xf40000189b040000009692b6cfc06e5904179f0eb2800d8fc030007ca004b4a0068a03405007decf242c62064c9fbeeb67c14656defb396cc7456934b0208154820000d55fbb510e375c390000062c83880001b70000969, 0x6121ac3965900d7a8819750b18feebe1d8630c37c020038000baf440025a4adb3f7ec011e496efc5fe4104933781d82b1559d00800016e0025a4adb3f400fd9a280400ec41816102b8c4c1007a302110de4c9040001d0ab7, 0x701d80d014004b4bc9790332e0625bd2c241038175215fda86b000034050012b6113ee86d348ca839659c7ecf42b80000e0077b3c932a15e5b044001882f53260400001d80d014004ad969008d15fb33f0397002abf7, 0x9d087bcc87c0f4002e0309792c75cd5d6ec2d471063f67bd3f2c87a0000701d80d0025a42a8762fccdee680e612ccc1e0760000eff116e038034055c0c4b7a584b9b078c42efb32e537a9c0ba973e6b77c152ff3e6674076, 0x716c4c358000380ec0680a0025a5e486b0edfddc58b5b81896f4b09f92083da8570ae0000e03b01a028009690ecd1af487ac417a9930760000340096968d7018480a2b6cfb1287ab8609bf116edece05cfc26783be0de7f9, 0x34050012d20ec0e0577eed6ceb92b0d77a43b0200380000e0012d20ec2bbf76b675c9586bc4af25c0876753eb9cb7b533ec4c660760000340095b07615dfbb55014113eee3f039896f4b3d0db964d232a0ec001e4346, 0xfc13a02b8000397bc0096900cd19e438b0aa5f80680a2b68019fe59c9ccdaf583b0aeca30510102c05800605bc248b9162a0ae0031fe4f6c80ec0001cbde034050012b65a6e05ea0417a4023457eccfc030550e4fdd84806, 0x2d2019e43467165f82adcd7ef304b730902c0f1569ad0edce302de1b6248b9135c7378ad8c006000072f78060025a5e4346716155fbcc101a5fae6b0902c0f02bef80143730506b64d8fc3b0008639659786b000ab4b77f9, 0x180e5ef01a004ad969e7181491654676daad8816680db1aadc07eec25a8872bacca932df802c0000e73800d814916546776c6f780d014004b4dcdc980ed9ee25790d19c5b9b0aac40ca5dfe520580001cbde03405001, 0x790d19c599271a0580000d014004ad969792072f780602c1d83d60ac080ed94659fb0dad0889863ae6a13806000c999963f65f9659eb28bcf795a307a000d01b6355b80fdd84b510e41c6eb33f6216c59932abbf7b059876, 0xdecf240b32b254305938ade0c58ad888c0e35080b00000c11c0680ab9a05993332c7fe2d9786bcb3be09e328b86aecd3620c4acf40b00000c11c0680a0025a5e4db163ae6bb0e3f1e5d3f7c659650aeef37a8f70cf4c0620, 0x2c018056662799d9cfde1e45d49a863f862d672c83b000018050012b7bd9e4b6c6564a860b2715a07036ac20885c49da16bac0700000600256d9592a64e11cb4b40c4a036e0016b6378038f30278e7c0e00000c11c0095b, 0x1bd9e48ad2e2b083880000c0280095b2d3bd9e4809f501c58edd76542b436ac20885c50b009000e6eeb33e0e20000304701a0280095b2d3bd9e4b9b68ccfb12dca6cec8f10160702ea5cb7a88641103686b0000340e5cd, 0x2d3bd9e48078083b41c1ee864f07fb826198e340380000c11c0095b2d3bd9e4fa8f7060038b2a66001e020ed0707ba193c1fee0986638d0e20000095b0e2ca80e00d01401f7b3c90dab08ca97c8e92d87683893e47cba007, 0x8e0280095b2d3bd9e4b1db8601c227a4fbaf0c36e3f348cab2c861c4b8819e801000c740e00608e004ad969dedeb90b0715764a995423cb201c7b8387c02887699a7826f08a46600e000030712543d5980012b6cabdd847, 0x1a00001dd201400000806ccd9d803ba928c0a13b0ab01200001dc500e00001ddc00c001e480a01a01823816038006d8de063ae6988f30ec37bb1f9226348a3a7e52c96e899ee250020001d86b0020040000901a072e6806, 0xf6fd8fb67c856f6e534568ccfad8de902c0a59463c63c070000030520a40000100d99b3b14675203481b67b63782de8d3b94d400b36c67d76cb4fe66962af1a0b10c6067ca21e3371800e0000077640b000015731b28d3, 0xbd2011fb2fd08e00001db808800000806ccd9d8a3642c88719b7366014c92dd7e61cc10a858fa20e0102d84200000c2104200001aa108ccc56c803dbf63fd301c5b0b7a1001d80068ad1af4838000004035421199880e5b2, 0x28d50846662b6010bd47b8e98cc42202d63ef22e60f151c0a4b382d0016f6d80010380ec035421181082380a6cc14cd584405bf98737b32c4138568280840000e0010776c2de84200dc7d922330896e829fe61cc6541404e, 0x4035421184ffcefaa81011c0000100d99b3b146cc5ee3ddb310e8c8ae6fe61cc4f3de14408400000806ccd9d80e03b28d5084666205ad15a302607187fd474c9143a02da33015731b30d305a00000806ccd9d80e03b, 0xd99b3b01c076519d482d3125a43c34707a109b31f05fc9c7f30e6157f941401c0000040e03b05a624b48420f0d1c1edbe00d99b3b3a928d50846644357f98730ab0502c40c8eedf03e8238c891457c2d8b03982e7f2842, 0xf683e8b684dfd1860210002d26241e80100d99b3b00728c072d8881032ea455de00c60273121e1ddbe07d04705b22bce566f8ffcb0c03b000624b4b2201200403666cec01dd4e62200441db18d46b181a61851ca0b400001, 0x11998bd53b62bef37f54e3fe5fa30c03b0005a4c483d00201b3367600e5180e5b1102065d48abbc018d870096cc7c2b403bbbfd9c2148a05a11c1680000201b313b60396c440de00120b5e6955fe58601680000201b33676, 0xcec01dd4946a84230b131f810688d92a92b34abd204784011c007b908e11c006ec08e11c006d1eb811c0000100d99b3b00728c072d8881032627e3fe0f39be2450fa084000b498907a072d888101200403666cec01ca3542, 0xf4d38695f9cf5c28c238007258d06183b000072d88810125a4c480107a0b72203b085860239489c60b40001cb622040480100d99b3b00728c5a4c4e62fe5e9bf3ce1f3811e4547479bed154fae5474d82380001200403666, 0x8043bba36f80c200000806ccd9d803ba928d98b31f940779a0cd9f98c10315484e0016c400806ccd9d8039467522aef0063038204b4e62cc60b781b4bf293041de6833645c23900f504407282d000026b418900201b317f2, 0xc699a0cd9f98c142d5491c399030270006b461616848001ea3dc50707a00000806ccd9d8039467522acb498903950846662b6378040b0e0c60641691c8d8730b984e6966141e861da7e642461805a00000806ccd9d9d4c2d, 0x3813ba95ed6777e584b10bbfd9c30cb02e742ce3d99f68ff9f7b1263389c2700000201b31666cec01ca303dbf2025d4d4211941c807aa76c634a1a352569a43080000201da3bca00801b33676752518b4e62cc654824794, 0xe061cc81a02276470acd0b5492db2102d00000403662ccd9d80394605a0101eb47794ea455969a842333184e0c818afcdef72418ca966851d7e86cdccc88c7c2700000201b31666cec01ca302d0080f5a3bca012ea4b4989, 0x28cea4558092d2625b2f05e0625d015d4238f0d91568b722c43580000201aa108cf6799b3b14668e3bb7c0fa1e12283080000e5a4c4806ccd9db310746457342700001200403666cec01dd49462d20b4023ca68e139b2f05, 0x9d6e440dba2d201aa108c0d61098fe443e0bf82384200000403542119ecd8f847c8411c0002d1060040396931207003666ced508465ccba8a399eb226cc7c17f081cab6ebd9847c2ecf0211670840001680100d99b3b007, 0x2c5ecfa0809ccd9d803ba928c62769bca1e3e72041a25534a82100000201b3367600eea4a3169312072a108ccc598c5582d10613add5b9f66588408190c210b698a9f3341ef01730c6c3a85c3dc199a0fc82d00007016801, 0xa84233317671e1be02130ebc17e5ada8915031bf0061000de6f660462e1080000900201b3367600eea4a3189a8423016f41fcc438275baf6658821047f39e744ed2905a002041a25532a02380000201aa108c05bf98275ba, 0xd99b3b542119988c496900e519d480905a399b784eb75eccb10618106895486b951b4de50f19605ce591a3a6d5878182d000004035421196ebd9e62f5c28fba1990d60000080605a398275b9b7420f3367600e518c481c, 0xc70f439971342735c907300000403666ced508460712b6028bf32963ec92ede3a67a1cc007032e7fa8e387100018400806ccd9d823b6facf4a94daa981011c0000100d99b3b047537d12ba8470000a3e7a7680818400001, 0x2c8a6ef007c000004035421196ebd99620c2072dc88105b6cdc5bc8ccd9d823c8a0e6aa5b7d2a0f80003581cb7220416db3716f2000806a84232dd162f6799b3b662bc03c64530e96035d548429654e2b11a37534dbd2451, 0xa84233315bab676e7d9962790e2c3087c40178078c8a0e6592582a96de43a957ae46a28e025620c70743980000201aa108cb75eccb10610396e44082db66e2de4666ced9883e7aee828d45186b8fd588ccb6f5530725cd67, 0xf5c8d451d628392e5d4f7db656fc2025e10c67285a9738e1f40000100c1cc737e605a0e00e666ced508462002976c6f05e9102c3a71799c18c26f7b12632cdf28fcaca76c905869f6658a0548a1e61f00002d00201b33676, 0x13000000db200df9b33676cc4aa47d4abdf15893747479bf3c4c0000f8004030731cdf981681cccd9db315b1bc17a64508161cf21c5aa908541e5807d27ef9655d628e8f37e787d000f2283cb071600403666ced98830d2a, 0x5534abd721614738ab129b8381f40006100941e5800100d99b3b5421190223f664752a6fd75b2b7f38a9c31f10d3df21599a17318e31c7e065fb1e3281de4307589b000004037e6cc44fdf28988fdebbe798d98d58a7bbcd, 0x221508467aa956aa448db2752110c6d96f5c85a3abcd2aa262cc973dd190b0b95f2c20300600000201b317a413071cec97613000285c0cdd02e3210980001f0008060e639bf302d03999b3b6620fa011fb5079602603089b, 0xccd9daa108ccc41cff30e60f81f480110f54edad93a90196c6f05e9102c38a93c871738afd4ab2aac270600c00000403666ced989db5b2753508467aa2204001681c008fda55aa90180a3e7c0501800000806ccd9d880662]
private def sub_c_0_9 : List Nat := [0xe68014dc1c01800000806cc599b3b00c28d6caa108cb7ec7f217b3f92158b1061a71eb851ff233358ba0c0476e8d40e21605a0e2f05e961c18de404283a66020164efa21835a5e2da3994bce338e1cc0002d07007000806, 0x8386643e971e8243a540980000040313b9ef2a03e80000201b33676752a6e9c57542c1f00000100d98bdc5421184fcb138d088cc43980005a07000806ccd9daa108ccc40302b146f936cbd99620c34e3d72161475d6b1199, 0x8d15fb2000e618423856553021d4a9bb656febab1f10390ba603eeaa8a53f06f0ce5fb8184700000403662f501844c5620fa11fd70a308e0000200100d99b3b06108f4e0a304700001000806cc5ee3d452df761803087c, 0x118c7fa6350f505883086fb63ee016d3846a6c92f562332af01a19811652fddcab0180002380100d988067a8ccd9d82b2a99141bc0004700201b3100cf71ea0168f19143303380000201b3100cf71ea01681cccd9daa108c, 0xb62072f030e1024b85aff7a842300609df6e0d0ccc1c2c56c82218d6628d6efdec972cd59c985efb8b82380000201820d666deea963fae06800000806ccd9d83380cf9203000047bc000403666cec19ca35bfcc4032d9542, 0xbd24b840b0ef51ee07894b08e1229498d1ccdbcb1755b8129d63e6dcd0124b8327724c882d0df33c4a04d06308e00000806a842311a830f6b77c31b310901104596209000016bf600201b3138bbd3ea333676f93ee07894b, 0x201aa108c018277dbe6208867878028df04f3fa755b815bc24b662aa87b0b86700000403666cecaa42b542118277dbdb231aea4147cf4ed0142d00000201aa108c018277db82d03999b3b662cc7fddfb38b16bf26d8de0, 0xdf058b317b8f5015823fb705b99b3b067790d18d30f1574e34421cfb9a509b948367b9543380000201b317a80ad5084600c13bedf336760ce1bed918d7520a13b4320ce00000806a84233310f0279d56e00496441bc00047, 0x40354211998ad95bf1e0c7f7c13ce9971feea7e6cfd090107300000403662f7015823d42118033db82d038168786f827819c40db1138011a29a6574e354db3139ee66ea5d308025c33800002018065421181687813c, 0x51d0a631631ca5703980004578ad9e0c61219c0000100d99b3b2a90ad5084600c13a0b40e067f5dd050b0308ea1cdd4fb5050210023c8b63783c284809000000806cc5ee3d4047a84230067b7a0ee35b7b3198c5c4cc884, 0x87bd083980000d98b31e68612d22dcdcd61cd01a8b58bda0585e88d0000b41c00c038004035f9bdec39ad35c6196c6dcdfa536234420000020180e02d07019c23d421180304efb7cc5832eff67089eccb10f02e22b77c199, 0xece262fc94f30aaf20b8840001566096e87ac4c1a8980000b40e001108d6e6088dc690f5c976c1080001684807000403666cecaa42b00c039508467aee828591ac752aa19c39884620d6e6088db758d1c97b32c43c3b66f8, 0x1222340002d07011c00806a842300609dbbfd9ccf09b0ab3052b8a20c4e482a800ff25ba740a200003016838bbfd9c23df929e6155e41713600016bc8018004035421181cc2d0f0df058bd984807015823955e84213065df, 0xb5eccb10f0df00faf48220ce0102a95507c0000600100d508460730b43c37c162f661202b02d038f204205511b7e6f7b0e6b4c32dcf9c07c0f80002d07011c00806a84230067b7039989adcc111aa271a3929f07f4ccf67, 0x96035c245671ccdbe597aee831d42400005a0f8a5a000ac004035421180300e5e9b6378187042ece113d98f19603c37c16207011c4e955e858304c14f30a394cda3587a678318480001580602d038004035421181201c073, 0xcc5ea3dc52d008f20a58ccb632ac409990820d2e3828f9e9d8a33a980a0700002d00201b3105607c800a5848f51ee07883e0000b41f200b62072f030e10252c00806ccd9d95485608f5084600c13b7a421767089eccb10f1, 0x1409016800582bf8120000060900e00000201aa108c05a033db89d08e0f80e52d961e7255844401eccb15b1bc035e99f4146a2b69e86357822c060000380b4023c8bd20700003e08e004035421180304efb705a07333676, 0x8e0000600100d99b3b5be05a11ed904428cc841f15b0b80f8005be01800403666ced989935bfb985187fa1107cc9eed04700003000806ccd9dadf02d07c51ad95bf64c0b40000100df987342607c00006001b756cd93307, 0x403662f712c00601cbdf78872b7968d6c1871a729c5471a05a00053c458350aa00000806cc5ee25852a1ccdbe5904800000403662f7003333676051f3c6bbe55856c8225ba28de7023a7608e00333676e911d37c26e, 0x1999b3b54211998c2af9c8b3025d4873b656fdc932663f9a1a464406a001d08b60e600000806cc5ee25805c0cf4c09c92b1ca1700000100d98bdc4b057875cd38e527219c0000c7644fc00806cc5ee02a85a1174c02a05c, 0xa6c519d4fa4811144130b1b6177d870557258343179987a864d08480000040326035a69ccd8550000040313f7cb6e9e68e62774a82400000201b317b80181209da350b94f43385a06af95613cd06a0001acc100201b317b8, 0x761689fbe558411043f9c6e72246f83b0010ca1e8640b4001c9001018070035421180ec2d0e06b64aeef9a70d0615da03b001e8c2d05a001b38dd05a00011c00806cc5ee00601cccd9daa108c06b588d189d0906ca9c52a, 0xb96fdd4c1c1c6274133fe0b80000600100d5084632663e21bf5642ac32d82e00000201b317b805a11f33676a84230a37c9b654e01a962ac4274d904800011c00806cc5ee25800cccd9d8247f77162d7e4de2b66c27f3392, 0x403666cec1041a87df920ec007e61cd41c1a80001800403666ced98bdc04705a0ec2405cb64111d4bb206b58843bcd2773de0c82d00000403662f700b41d8479600d65db8b06a0025800101807003666ced50846162, 0x950dbc1a000018004223cd7640e40004800201aa108c13b988d1d6201999b3b7f77162d7e49a20b9c181c83410e4ee28834000183dbc080b800000806a842304ee62ac40300e666ced6ead996268ce2fd81b21c74e1d4848, 0x201aa108c13b98ab100c03999b3b028f9e9d830c74e0c206d95b028cea41340507600000806a842304ee62ac4033336760680a3e7a760c228e3a7069ef6ca0cba906800000806a842304ee62ac40ec1a07d072588d952a, 0xd1e66efb0e0ab8341d80005a0040601c00d99b3b54211998ab109d0680ec240392c4688d9538a54519d4ce5811e64135b0bbec382ae0d0680000600100d508464f71022c4240442c5ec8240000020300e423765e7824000, 0x63fd303000000201b33676a84233317b71e14b77c38bf93fd01adb30aa000067b00900d01680100d50846041077edeb352d6dee2e53db3e821bcb883b000033d800100d5084616203999b3b1a23654b69c52a28cea672c1c, 0x9c60ec0003405a0040601c00d6cda35df61c19d1a86b0d155956e0d2c65b872867000004037410d741db78680000040354b964dbc3380000201b33676a84233317f4df0182df9467523e82e06400003000806a8423331326, 0x201b33676a842302a5b3b8e519d485c0a8000063b200201aa108c2c439820d4b0c88d6f155625615045854000033d800100d508461620900d016e66ced9881d8553454b432067fcc3981a946b7ec998fe42c89fc9b71c6, 0x5a0000600100d99b3b5b2088519d912ea5a1140003405a03000806ccd9db310480776c82203928cea5d92c206b4b4c6dba16bd051afb507b55a2c8450760002403405a0040601c00dec01ddb068c0982a7bcf3cdbc1d800, 0x7c0040601c00d99b3b54211998816900f50443d57b3b756c81a5efc0a0159a33dca9931b55ecc94d60168000020300e006ccd9d9897ca66eda509cbb7cc5e01a00005a00403666ced50846034076114b1061f6f4b7e492e, 0x66eda6f161fbd8d3d880d306800000db201807003666ced7bf02b34ca9931b55ecc94d601d80000203003542119ecc22321014d9cadb2accd9dad9146cc5ea2dd0e6fcccf469e55cb22042ffcd1bb3937c13e2880e41a000, 0xbb6c899e95bcb2ca81a00000201b33676b64ea42200c08fe7024039810b081d800018004223b2b6407003666ced988807a8b740d002b12f94da509e516689291703400000403662f516ead900c03999b3b33d0680ed897ca, 0xf716cc121abba9911930240000d0168560180041200a092c98431c6fd4090007e61cc9ba720450000d01685601800403542118c998fe42c88db8e37ea07c00000806ccd9d816aa90ac0f806662b641101a03b06b6e83a5cd, 0x5fc71bf503400001aa108c3579101680001800403666ced5084666205a15954834f6658bd803eb7f731d4b3d65f0232ae59f6e3c3e77cd64fbe3e80450496cc238240000040601c68ce2ca68470000d00600100d50846662, 0x9000403666cec01ca303efcc0657f034fd590b0c2a42ab5841a00004802406169312c86df04800201b3367600e51aa108c09d6e8169f05fc0d3f5642c30a918f988ac2064aa83e00000403666cec090039460185a4c4b21, 0xcec090039460125a4c4d42119eccb1035f381c4b99a2b320d40000c0485a4c4b2106987c04dbe09000403666cec01ca303efcc06473662cdb8619e27c51b8fb7c32a1f40587cb2f0be0ec1a8190000900480c2d262590dbe, 0xccd9dad9044752f29a3c237656c071891584fd897169072c8440dcb51c4340b02400003000806ccd9db310243125a403809764c84a35be0900fbf30e60699100c83507358bf918d291eba85c763980640000100c0f873666, 0x12238fdb87c0c204c000190020300e006ccd9daa108ccc4093d9962f6004c1a007b7ed15fb20063f6c1930911c790b227b738c62e3c0615521f009800019ec000806a84230b101cccd9d9d4bca68e38c1a0000020300e006, 0x7900133161f0bd90b36849c30c7c742fe5da4a2e605b65ea92b202400004c0200c00201aa108ccc56c803dbffdbec0a58cc64cc7f0f85ec840640000101807003666ced50846019026158a37c922d6c803fb32c5ec1a2db0, 0xfa011441834fd18601a000003750f828b25a0d00000100d99b3b01975251809d4211827f7c00ccc4f2012326b98cf4a9b2fcab96593fcefa16cc2282400000403666cec065d4d4211858809ed3019ec3d99461990204ec1c, 0x403666cec065d4946026032a108c13fbe0121892d2c841a31f0c190b221c61b2135b728bbde20d4634869982c1200004802409804018624b4b21b7c12000806ccd9d80cba928d5084609fdf17319e95365f9572cfce, 0x84604c0ced300d99b3b3a9039989e6d6258463471c1c0600c00001301233000806ccd9d80cba928c0a3e7a7680a0d00000c002090223b284604c0ced300d99b3b3a900807331169012c86df04879b5896141c31a38c18009, 0x828bf100c00000771009000005ed00400000403542ccd9884667601804c02019da609022423764025e40cc0680c02413bb7d7184f18d6423984e95bcc80d59507462866b2c938002003762ee06a0001a00c002090223b2, 0x100147a10243121e01a33063b6e41a8000080047326e0600d0000030600c0007a00600c0006dbb160c000001350203b482400001000806079f83f400c7eed6c09ddf1006243c33063b6c40c80000202444ae76b672c09800, 0x6a25fb3700e08e201bfb3707d6f857b1d735ce02984849011c0000309012000713090120006dd96212000078ed2c741f5be08e000008096ca81847a8f07c00002057fd00ec00004f6c440cca9207200000804cc4d6c09ddf, 0xaa00000e62576be4033ba793f722785400000403666cede0b31844b656ebd404e0e81d598dcdbb6c198f32267a59c4e6682b796426b2ac69781aa04d00000cfa04d0000040ce62cc7f701abf7fc4c241ce68e960eda45cd, 0x4d8454300c40c8180000030c8190006db0c8190006dda98190006e048218000003b9c178003a9e898942e000008150127b8fe8157336630ad9dbaadc07539a024dc7724fdf9134cc2a16c000040829b82b000003ea0f292a, 0x63d8803787fc3ec9ad8b1d735d842d8000020102a0240b816c037b8fe8154c49690eacc4572927ee1ac37800002df1ad86b000004037dc79390830620e3e19d36068001b9033867001b952f8670000042f006fb8f2591090, 0xfb8f242a1a8c4216ffa055a84231dd16289c1fbd12b0440aa5834328f0cc8e7a76f6f7355fb276800a72c0290000042a1a80b61540304ea847d9a308c2c4c18e7dcdba85f98f83ee98138000010a9ee01205b00cf242e068, 0x79307c0018370635c0e800000e62cc7f8984e68076135a4029b9a0b4bf03eed2200270000080042a1a8c4216fdc7f40aa139e4fdc0521bc38b46188b9598a480c80a4000018a50455487100000ee086f0000100084e, 0xfa9b8735b2ccd9d92908168e0e319de074797c4203061221bf02ffc1622040800dc08dc4300000621042000db621042000dbb54042000003e080304d0fb6c2efb10bf37e9ae081000011377b62206642084100130bcb07d, 0x333fc84d9f94b227be4aa313e234006f313e27c00776b0c27c006df13c278006bd9aa278007bf36e26c004c294026000309621830488000038cdd188d001b804588b001b311e08b00034ee501665221c00004003e080304d, 0x88207b3806f04134208e6b6599b3b2522d2c804388b10832dff14c2957804688700002400f8200c1343edb2ccd9d9290e6088204b4b2010e22c4208d197d9f0b891bdf7e98cb122a4d73be88af9453097e0c41a2504c44a, 0xa7cf2840800dbc0ac15800f86128250000021f022081ece01bc104d08239bf35b2ccd9d92954211821c51bfe83832fda2b6476187d752a10200000f8200c1343ee66ced6c9e508dbd38159bb12f9428c006c22f423400001, 0xb64112a16661199d92904dfcc3983e8411027938779a18e8ec309a2f5d4a865bfe81023489e05146c48717caca2da43e800f7d2385180000201bc104d08239bf35b2ccd9d9295421181104084a057e690c1b9051f3db9cab, 0x793f72270a84ed4a86594c2946d229750fcc92198191b66626041f6150000048010faf27ee44e865888899148a55084609d0c3f50da14963bd41c1a48de4624409bd11b7a854000dcc20440800f7d474408000021f003782, 0x229e64070a96d2cdf28de22457bb913920182a000602c0a488548000120040207d793f72270a8f9268a1909d322aec467501535096614a2efe644200e574d1583335b8d78af60d66b6289fb8a8001f26cdadf1520000087d, 0x6f0f306b9df4455c311d50b793301181915b09d8102ac000017257845500cc6ad73be88a11dbc9982870c865d5b5f715400002001441e66f5594f51ee1438aa0000043efdc793138541e432ead8c488ca85148a5177, 0x7f4274550000021f7ee0a832694954de1e44e485514c294526ca6241578d4b77e2160793d45ea68c0f01fd42de4230322b61500000087d7930c856d19de5ee1835ea160000009d3158477290ad000f9c560ac001af88f0ac, 0x145c89c90a20000043ebc9fb82a0622f73c8f33d41891562c038977f3203858deec0bc899bb92bc403055800245c63290b1000006a136f1181215b0b00000046594a80b0453b10efcc6cc55800002313ee3c9a84dbc46418, 0x4a4c26290ab000010a5177229e64070b1574fbef7337e45789c900c1500000087dfb8f24540c45ee2a8389141570c8510a20000100080915a528bbf9901c2c55d0a2c0ada44a3375d4625980a2000012f55b3bc42346b5ee, 0x6d2207aadec0e0920320b6000004910b2e302c72a30141539c5a000de02c859000d844d8590000020243e9892542a05592211bc62f0deaca9c89a330cc58d68441fe3962c000001313f71e4befbdd80d9bf22bd56cef1392, 0x62d85b000db239c5b0000080043e9892542a3ee0b0f51fd05a5eee44e4bcc292c6ad71888b6c5a2f0a6149b86206a11c01182f4150b0001b985e8bd001b42d30bd00001000fa850eae8978bc0000070192af5062506b37, 0x1500000207d145884a5177229e64070b1bfd7b95d722c0ae49b480cc258d59bb5c3137b1980a20000043efdc79228b873823124a8540b03267da290bf1577a8468a20000100092acc7ea3fa0b6169d56f7668e44e485f800, 0x18a000048010f97bb91392c0a528bbf9901803afcde241ada44a35cefa22988b37ca37b2255b1ece7f84dbca72027be28a33e23cc61800002024c4b0c0707f8e58c1001af8bc8bf0016c6f00a8e617b8468ab0016c6f0311, 0xbc37ab025ed667c885435c1158938a1cb66e7fb150c3000024008a20fb7bb02f2272430c543ca17fc53125ed07ed73be88a623d9ce5db93fc26ff109ef8a316f53371860000087cc437bb917dc79203905312c541c4710a3, 0x3723055fc354ec1b0007c03b6304007b91562ac007c3c102ac000010fa28855bca2998885fde1bdac46c08c1f702f0510000022883e8ab7957845fded6236044535cc457ab020c1186304000090022883e8c32442378c0b1, 0xc43cfd99b1818d8ac6605206433836000dcc33867000da169067000012006169cb190330003e7190320006be23032000001044d69690c60005485434718600000fdc79378798152151df4453455e90a0c49691560ac36287, 0x151df4450c368bc517a4283135805582b1981b0006e6198330006d0b4433000001fb8f2491109e318060cc22326ac015621c4b580fab883121d4630000022883efdc7921b061dee2444278c0b1ca98060cc2209494bde82a, 0x2ea2494706e4a5921a4351c898ff8f8678a237000001bdd58156a141022afdc0c7814ffb198f332814c6d800c49e6037975690c26e98d7001e94680d00019f09a8d0001b64630c6001af8ac0c60000045107d0d831af7152, 0x2e0006101702e000020011441f4365e0bdbc60630acbddc89c95f6c6a5bbf17f99d4340075fe66c24db41892d3945af8d71b6370722f40af7abd47b81021b0000090020101f853662c3ef52cbfc039000001725f71e4b47, 0xe1ccc22783f13a099ff05700002402001e44e4bee3c93125a4f270e660c861175007f6f8b2dcbe28bd1a3b4185005c45635fc415c41deaea4c8b1002c1b63707244f02e0037021c1c8001f39201b800379cfc1b600378017, 0xdbcab876000f86a2875800002920c8e641d000000dee02ed19a2e250afc89c93c9e1ccc2117502cb6fae3428642228ade35ea4cf99505e0e4d232c8e56ce0b2e55ec1b8c67028e70018831fb3d1ca00000fdc7939895d92a, 0xc4a39f01b351da96dae0efc6a39c00004002e48b77f96b77d077b8218eff877800002010772defe8277320ef001e80770ee001b6ec78ee00000701decc57bc8740641883ac760813d274e028ed000005e621417a3b076000, 0x280644320f2001f00f50f10000103e0010137bb913921ce54b1aff92dc0fdc7330de405c2bbc94b6c3dad8efea3cfdcddf41dcb787839afe86455b5bec0a28d320f61de0036e0f41e000000dee02e15f917dc792d15a3026, 0x7e54b7938ec6a3b19be05f51fd1490170000040207dbddc89c90a20d839ca9635fc45b81fb8e661bc80b857fb8f2477e101e43a076864090da4a06051d9fd1490ec0001f00087dfb8f245a8f0196aa50a5158323c68c8a3, 0x1644278c0b1833088ab11de1ce08c492a09015c760ed724fdf9135bbc3ef529013c187d556e2502e0000216efc5fe6750ed000006fd5e2e45e8b161521d800002001f503905a0570000040206c1441f6f772272405c2b8e7, 0x102288000010d8444408a2001b643606c001af8a386c00005c3e857bddc89c9039bfc5588e86c0ae000008ed1a17fbdb1101021b00000102e1f4590b12ac47476b92e457cfdb1103322d02b8000021f7ee3c91441b00b922, 0x17a2b5e4913865c38150b0bba2c0000010ae1f40bdeee458d5888a201c836f78acca57f8887b615030c8994c17830c000040022a3916352a430d7a09550f848f48c3001b78590b2001f00e08b2000004ab11d145607db110, 0xca57bc5e8c3160548761e9c43848778b0001ee4778ef000e5c778ef001e94778ef001b38778ef000bd5409f39ca3bc00001865c3815189bea099244050c83107600000205ef707d0afc8b1ab111457f8887b610230c070b2, 0x332443db00efb8f2456a0d9c37bc948d52265245e0bc00000475e352a5067d161232630e838d5001f0d748c3001f0c590b2000e506a8b200001000817bdc1f42bf22c6ac44515fe332443db00e6b9f71e48811582b5068b2, 0x4ed3847900000800710e121de3b00000116005ef707d0afc8b1ab1114431b290ebbfc664887b6725f70a48d5c4445310f98b8664c20884eaa7d86a800002a1e7292f1aa000008b002f7b83e857e458d5888a218d94875dfe, 0x254c443adfa1aa0000200133365331333bc4be47244f1780003e0010ae05c3efdcbddc8b1ab5c622288075fef6c440cc8b018d948758b217828c6a9521d830c79287f7a212a5b353237b058000003f71e4993f9306695129, 0xbddc89c90edc5b8d599b116b9df4455e214491c470a2001e0858dfe0fa000035b2cccea73b0570000043ebc9fb805c2b8b02444278c0b1ca82f06a8b40d9edaf6d81254c44525fa66205c00001fb8f24889b92217b6c0c6e, 0x793f722787d14439058333c0a48b8c6540fa002f53a9e89894580000021f48e8d0f04f27ee2bb094bdc6392ab291e8710a2213c632a333161bc998d81e5ac7451000012004b037b6302c0000010fa4746815657612bc1594, 0x13d1284d8bc0000100087c02e15c3efb816014440742ed2ab4515eec0bc89998797240380636941b8d6fbe51622d70450c70957b22040ade47fad8e0fe883ccf887d001c6058922667950510000080040bd94cc4aefc104a, 0x15183fa259b50e331e60510000040b8570fa15458080ed22885e0d50fa000008b0c0a20199f691aa0000200900215ef7722724f33ee3c901d7fbdb7a816181428880e841e5b4a0d313da4f22ad1566e40646ec6a595ae08a, 0xee3c6d8dbe369101a806df9f8808ab1e0ee0036f8a21440035ecd914400000824ed3e603fb1eb7d881a8079000010048010fa05c2b8b00a2203a1189ed2ab4515eec0a3579107901ce49b4a0d0198d5ae08a6f3129981fe, 0x169fd072012cc513c090000021442a87d02e1dcab11d1021dc000040020242bdeee44465c905501d7fbfa292c6ac45ae77d114090efe12b36ea5439930f39e88a66614426c3b9890eacc5178770000041208a622157ee07f, 0x20242d854eab7004184968a7d4483660f2a3c3e800f801e43c800d9c81c3c8000a9ee028b1e09218331e68724fdf9134cc2a1dc003c9c4187d935b163ae6bb085100001ae385602e0000080402e15de4fdc0fa1442a877, 0xee1f42b06863d8805e05b68a0f4758eb001881b2b2407e2bf0a8eb000024009f568bf72dea8f63a331031bb235d31010672983541ea7607a002928d51aa002bf5391aa003dc8cc198001cbada1980000088fe3fd305e000, 0x120d983ca8f15c000020010b6153dc7f40aa05c3b87d0ac1a18f62015c5a4adb453eacfc75e15e458d588b50b961dc0000452404dfb8eb000004020550a9fd3dc0171d66243ab3115ca4835bf715c00002054f70157fa017, 0xb6155997b0e0c38d6f9141e400002001fb8f27dc7f40aa2b8765c0c3e159b2c52b7a4518e8cc8336c494b211e23b0000031e23c4007a01e23c4006dbb123c400004f71fd02ab1e0c0d982b5bdb8cc74760000020241f61f, 0x18833161b763d69f193aaf63d8fc7ba111ea002bf0f71ee0026157b1ee000008f1acde747a8000020108a14a25eae87a0000020103be254a5f71e485b0a9ee3fa0551d8127aa8568a43cad8b9a832450a512f5743b000009, 0xc7e3e800001fb8f243b85bc4a948760261eb508463ba2c51387c80000802400877c4a94bee3c90b6153dc7f40ab1487a4197344a6e35b1665c187aa766e9384660f500001000db1e0c16c2a0f4f60ffadf326f71fd0da0f5, 0x2363e80000401200409054f70157fa07d0ac1dda3975169f71e495b092cfd8f5cbbae40d93e3fcb2161940fac24405247220c98c0662660e0990569a12001c0006e6200400007bea4840000003119796a15dc07f85481b3d, 0x7a3ac1e80000800409054f71fd02a8b40ee16cbab470faf28fa8560e03e9475cb67edfb26b27c9e0f5b063f07a00002009002153dc055fe8158ba85b68ef28fa8faba1d33ee3c917819e28a1f5d00f59203d000005b288f, 0x734c86d883d00000c81102001c4c81102001b765a102000010009896621d409054f71fd02a8b40f00feefb10c60c643811d41a0387d000012004022ea6f607838000d180780f000008004090770b6153dc7f40aa3e5a39f5, 0xac2307d755b8012ddd642cda1243cb1f64e57482864f5dd04830fc1a20f4007be90c4180039720a414006d95b241400755b816cc24b221f4000020010241dc2a7b8fe8157ee03d3125a441b220ac1bc7a0faf7ad1c8161f, 0xc8afd35107090120006d95a041c00001fb8f26274324ed886e12a963b0215ffb7096000020010241542a7f4f7016c1e9a8c420a42b0060def27ee3460e2b94623314901901e8000081f0008120a9ee3fa0550ee0f403542, 0x55bf8066030252428eb10c02a42c006e5de086c86000008007ee3c90240f5f28803ecc1a193323ac9db0544e44012ff40488102d48512973159c6610b000007ee3c90240f5f2fde8313953510a000004eb332193d9fdbce5, 0x225e7551a34642432df0d5c7e350d00d4000c8597e3e21800002001fc0ab7ee3c907a049dd10cc15e2c353213d6e0094fe1b96c008932f5478fc6a8670d400379912224003bb570224000020090020481ebe52161bc3c7e8, 0x2402001fb8f240903d7cabdff02ad6e89d83510a7344a4f5b80600353f90b8642d955f9185461a8006f323046000776af046000004003f84861161702e0004c222c458006ba9384580057e218430004c2af243000001, 0xe458386a000008005e481207af94350e64ddf985c07e1007da1906a00001156a8d17000002001fb8f240903d7ca42fd1346746210c49690de310662adfc0bdc353323add9d9010a0c2e6894b76b62afd1a2214f04f87b86a, 0xf6e225738df8124780000107a1aaf10127ca3508f3090fcfdcfa86bbd2cc86a0000021bc859f523c0000480107a1aaf10127ca3503790b0fed156fb323ad828258d40000f4095e9b86ccbc590b001885e4fe66130c9c93a9, 0xb2003460590b20000083dbc5f71e48127cae49fbf220d622573b323ad7a4fa989ecf024678df8082b48f8b121255bef51916200000e292005588f8000023508a56007a1aaf13c9024f96a1662083f998488c710e49fbab3, 0x126000008090240f5f29f5c4a64cda2760c2dd3ce822bd977d9adeb0b20000081207af9435b3203c2b08ee0401c8340f0000080040903d7ca1ad99089fc51002c8ed1a0078076041260780000107a3182ce040b2003dc859, 0x24a0031063f688ca32c924000005a43054a9f9c8c56819846000001ba0431a47e760a4800000107b7885881efb8f24093e5665ec3c5b880b2624b4893f3aa8edf5cbba018486b2f690355bf6446a219f1f859000624b4b21, 0x162003e1adc1a8001d0aa2162000008d407a1aaf17dc792049f2d6022847858859bd3828fabba3125a627839711063dbaa37344a4309206ca23c8c642cda9b033b514f049092d73aec9f02c8007b406c92a6c24a00370226, 0x4259106a00007a048498200f42c40000107a1aaf101e613f71e48126904972166d0939a048366b5c45585fcf188c741106e162cc990decbbe2cc370000020101cfdc7920481ebe5c14eea0c2bf2529e058d76ad04f86a292, 0x1740037312724e003685ad24e003df9c324c001d08ba1740032ae48650494001561a0474768ed0000f6f1309024ccbc58d46a247aeb8766546246a0000077548f000024ccbc583dbc42c6df5cb15ecbda2b476838ff0982c, 0x21641e86abc5f71e48127cac24b77e203c1b86a5e9c14eea278398304247680e24ad449231fc3b9131e05865193d06b69129945750ba18c30ef69266a0078006e624c498007bea4049800001a323257040a53c2e893127, 0x80040f01c00cc25c9012a84231dd7e64dc3981ebe55f833c29409193d9cc486407022f065bd170102f4f443eb0f4290000020481ebe50d57882c81e724fdf9106b112b9d9943dbd277c2e07f24c62467f6781207800009, 0xcc25c9012a84231dd666cedf99370e6cc41041ebe50a41aaf4de01701b9d4a520b5070fb08d22782c8f8894a6bfc2900000f8381c35cc181b80000100d99b3b7e6cc41042c8073ea1fc2d06a000007a23ca4a50702c800, 0x409006a84231dd666cec0f5f2de0bda1645f8070701fc7185a0000040f006612e4809542118eeb336761cd9882083d7ca070291b81c0b9f1a76c83a322f04a10b3edc038613447d43fc1381032c290000080040f01c, 0x7a14af7b12ccd9daa108cfcc9b8730127ca070355bff94835b48945d42e8000040020480f006a84231dd666cedf99370e6cc41041ebe5612e482906bc6894fb641defa168355bf75294a2c8520000118fb26c85910ee86a, 0x193d9c6401e001b6c640c8001b76ae0c8001b90630c6001b95310c6001ee5760c300002400ba94a4167e541c66e835b489425e624b4e515d40c3b3b2074632e056171303885fff29302fc006dc2082fc000040020240f006, 0x21e320000011007da193c990605aedb40174000009892d201f12320fb8c77f45bd109e88290000080040903d7ca07803542ccd988208e64ddf984667677414af7de26242e05d0bf00ec18401f666f43b2865319630c63408]
private def sub_c_0_10 : List Nat := [0x40903dc14ee80f5b9b66f94290803ec2eba08c8091886ca0ed79320c0b5db6801200000189d06154fb6810193b38ed0000100081207af940f5b31749dba09f6100eebf47e00910205ac13a5442954e66cec120003e7, 0x18804b053bab66f97a0af78309abdb052c481e077852000010008481881180903d7cbd057be0a77407adc907831ed9350ad20b6cc1c0803edcfedec4e0808805a0eb9cb7e4a4b110a43b480052000f9ce80ed001b6566852, 0x63ac3afc85abda0e435a6ae302b18be340e0040080000080040f03db736cc093e509029183007c48f258ef50b609abdb0ef0900000083dc1407ad98127ca120620460a42ea02189ece120000040020781edb909041c82846, 0xa431fdb75000d99b3b3a934513a9f7aee82e4c290000020240903d7ca07ad9b060916e5a3de00a4dd02130e0a4000020010900481ee0a77407adcdb37cbd04644348303bd350520000040903d7ca07ad9b06b722903c5df, 0x7ca291831892d2043d13a368f780290637920a02300610999b31f41cecea62ce657259a056507f9365951d996dd75016b674e21098701000000463ee83456669f2a115800000848020d1c1e81eb67e8adc8a4025829dd3e5, 0x7b829dd01eb736cdf2b46746d1c17169109783b3faee8218cd17c78b365b32aa37256673436e4a8148568b49ef8123a0bf4d40b80067c2cc2d0006be2d02b4006df0a4148006bd99c148000010900481ee0a77407adcdb3, 0x24471b72544057342908d1902d27b9251ba2fc0000105c121e4806ccd9d9293a908c0a00801207b829dd01eb6752eccf416dc95283dd405a148fb32412f3dc9783015a0000084879201b336764a4ea73166308c0a008012, 0x7cb9a1508ad197020fb1892d2c805f9002080b483a7e190148568000036ccfb16908cf26e682d20e43d0350f20e003dcaf121e003671f220e001a40d9bde410006e6200400006d0b3c40000001008f2403666cecea423028, 0xf9268a1ef6717e7f8a78ad001b805f8bf001b38ce8bf0000040903dc14ee9f284879201b336767529480f5b9bc018e2cd3ef6e2b5c90e0181024568000020f7057b705c121e4806ccd9d9d4e62cc61181401003d6e6d9812, 0x7943ec8045917f0f5569f63125a590090c2e808b602e00000733676cc598c700bf7257bf342ef1b3f28b4b3717e001e4806cc418831b92bf20e480000002121e4806ccd9d9293a90200481ee0a77407adcbe5bc018e2c8ad, 0x240f5f2e0a775988177b60b2040649a2a7c07ad99f62d262551ba983844edcde00c716731828813100600660cae4b02652cd02d02eaef0a417400001090f2403666cec949d4e620200481ee0a77407adcdb37ca0b856859, 0xcecea52902e193ed82cde00c71642ec3d81038065b921599a0170000020481ee0a774f94243c900d99b3b3a94a407adce6205ded82cde00c7167318460516cc2e8e017e3b5c9668159ba08385d000004243c900d99b3b252, 0x5c175569f6868627d7741ecf010080000020b82401207b829dd3e50baea52944e865d042e8000020100903dc14ee80f5b9b678873b7e8fc19980339a214174000010201200903dc14ee80f5b97caf241404600d99b31663, 0xb7c234bbf8b24b73018b3c65f964188000060c418800008cc80378bba7741800480000040801207af940f5b3664c1849969f618871206fa841f84602d7741670c0d92097bf0586b05c0000083d03d6cc093e5c14ee824010, 0x1260b8245421180c5dd0100000100081207a07ad982e55a041f2b3260c24ff47e0fc2122a108c63f99b3b7b00636fde4fdc15506018129062000020010240f40f5b305cab4083e5664c1849fe8fc1f858ffb07529482cc1c, 0x5c00000834ccd9d803a714a4414180849efebbba030000010008103127901efe8fc00d2dce6222199b3b1b9c145a4093e503c01c2d3a94a50704697724acf0ae84261c0b8003c9ea0078000010240f5f281eb6604199306, 0xa7c4bfe4fb40600c5d18340849c5b336505a0b80004261c108005dfb60c3818800002026d8e622d2627b3b201300c1d1e174b3fc81800000800408662220624f21b92d20481ebe5fd1f801a5b905dd9d90030793f71cd46e, 0x743cd8210000020184802322a0c000001020624f21b90240f5f2e66cc59d88802ebc56cef4b090b2e4803bc9fb9c8a0c1091698a41700000204331110ccd9d8c49e43725a460cba0240f5f282ec49da43f2520b3072d8de0, 0xb8f29a3c4e42838d0fd60ecf3c01f234ba1fc8210000025a41701207af94037dc020624f21b979313e5d46e734affe78304ed6c49486fc143071038c63e9fbeee1d80c3a45ca34084c1424622f333c021000de09cc24000, 0x7af94c4969974790dc82e00c1bde4fdc89f1b9cd129b736c55fa760842e0663800f0dd8f5b86f4417d8063e89c1eda0f9105c000008103132e8f21b905c01bee01207af95e4c6e734afd3b7cfb624a6279100de5a460842, 0x3400000f411170d4168900ba000020010200f7057aa3720b8fb080024f97f47e0fc2c7c2431d00d6ff33662cec4412905989d4fbdafb40b400000db919822d5fa7686b42c8e0480000043c95fc881080000100802408012, 0x2be1740000105cd18401f607c0401ee0af546e4093e518214c2d621b284400d5b1090530658e37fdd9c24000008004173461007d81f0100240f5f2b1d00c1763744e1913dd1025286b3c2df81a0340037801a0340006101a, 0x7c108dc8480ba18cde85a0358840d0000020400903d7cbd046446e0c6000048010200f7057aa3720b82e9bde829d95f85d0000040203db72043057aa3720b8fb080024f946608b0c91395f8c7441f3e072a9c43fa02d7e1, 0xfb8e6a3705a0016c6e5b3f0840000081007b82bd51b905cd18fb080024f941f042034f2423006ccd98b3b110091910d5b1fb7e9482cfe61f84729f0d1819ed00d0000020244836651e120000090020401ee0a05cd18401f6, 0x801b2ce3e650a2db75db1cdf99374e30c6000008040241241ee0a0206e41715b0841680531fc88db94580667edaef003164972b1d105650176eda6e0620000185d0ba003d005d0ba0036dd8c0ba000008100240f5f2bc9, 0x1000400903d7cb828dcfaa03456c2497e062199e4fdc0b51ba27581b62afc94a203b2cfd3b65986b3c19401bfbb8fc0d000012018056626cff74eca8f0cc0000081209256c081b907b828170420b401b310313b218c18800, 0xc8ee83d800db2b884c000dcc23446800f7d498468000020b9a30803ec0f8bf0120920699300a020215995b02220f5f28e3bbec42f7b3701c5dd8935dc420f02c14c0621ec006e60620c4007bea440c4000010080b9a31f6, 0x207901ef8b15f6fae594f21ad28ad88d0000040481a05cd18fb0800202143d91c17ca3c3d8000080040901a6640b9a30803ec0f99300af17f70bf0492b6040429e42220f5f287bb9b7698010d3c2cbee188da842a84c08c, 0x2fd7bc26006a842303190d65f6faed905116260260000062604c000db62604c000dbb54c4c0000020103d82e68c0480d332b6177c081e407a2340302da8439bf326e6202303514f014d28468000021ec17346024069995df, 0x240082e1007d9a304c51e4703d812034ccad803d00c06f2202de3e333f30fc0360000200100d5084611c12006cad8492fc18c86b2fb7d76c82a6e0ba06c000010f60b9a3012034ccad85df07a235b32404c2d3cad849, 0x254767210492be1e44661fa84d14030af03600000810024069991e42541ec0d9d9c8457c4654200d743c581a0000240087b05cd180801a2222000903d7cacc8719f6098a3c8e01bf176fae5bca2984341895be3e1232201b, 0x63e491c602e3eb7881c07f026040dc85a7ee1d947351cb018c000040020b81e81abd27d6f10380fe04c0ddb3c85911b728b090d21fb8061cc9b82e84c0000401e81bc1457f2164438c06c0000107a06af102e020049991e4, 0x6ae0140001a07b77ed80220980000081b07a06af102e0258281c5e90fe7d42631f0c61203d84903600009848690029fb87b0000041e81abd2040dce0ab66049f2b8c0c601b336620839d82c8630000040901a07b7a70504c, 0x66406ad9de26982cef6022616fdc0680d000036df80d0000101e81ab660b80901b664131a2dbef16018737e64dd87cee8050920140000105c0480db32098d16df0103c80f40d5b3bc4d31b35eb6c0cd6f6005044c2ee5634, 0x360036dd950360000203d0356cef102e025508737e64dc2306ee55651962e607601a000008040200f4170383c84a80281ab6778b3685f01a2c7e6fd06a2114059561a04767600b00000402a300241241e82e070c98081e4, 0x2ee175c4129b370880d80000a0481e82e070c999901ab677885880d00c06fc58d408a034003516ab75f2c32f08a000020010340141e82e0702c410012665788033f70ecd6dbf5ecf9bf419cb35ca65586801b036003d001b, 0x7eeafec0b096909d8ec87286a493ee8050000101e81ab6602c0681b1cdf99371dd0160000200101603545b6e07a06af13480200b81c1e4255f1488812664d1712805b66f94033c9f16fdc1190b6b656ef633e66a03c070cc, 0x20000008055f8d72f001c016134b13baf60c18f25eb618b78908c701a94406800dbc03406800db82ec06800bbf6c18800b0000040903d0200b80d5e2b660140584c66475b055e9f541fcfa81307c56c2486667ef27ee05a, 0xcc59d82384e01a5a403ba90260fb05fe0fd06a01a02d0f2120068000020240201908e139c9666ced5084666210004f1a76c4a61d3f07e8350034e5ddf342072f077d0209b8734e201a0000088009a589dd45983a948880ba, 0x5cf45422800002cc5242470c80f4005c6ea2c741700001a01b3101015c06baa84d09206c0000400c02d370e6fcc0700cde9034001988122540640000100815523ff49c2048000570b816ee3de9016070080000020100ce66, 0x736c406631d596190da7991d02d42d0000024cad85bd0f0e205a8e8cc8afc64f671d4e6c77064fe43108b04c000004a679901811c000010fe7d40980300000c0100200001000855fb80f598a47255fd1490eb724fdcefa66, 0xd7098efdc66475b0504b57ff14258000020242a845bbe0fc05b5b0fa20efc07f0eab7c3180000c16822db0016c76e305a0000100480100c0f312fdcb677a405b32661bcaf50b03124a92901315cfdc2f7e2ff2d201ce1f, 0x1ec1d0006f04f61d0000040120041cff900df701e84b79487cba80c596089cc37616aabd76e64ad2327b393e1e21980000173014dbb15b4f89e19f8f70a600000806fb8f2710d940de0f0fa87f8a412d295ea09600000be5, 0x59608adeb98e7e2d5cd47b2641ec33245c4010d3f066001ae47f07b0000100080900c16831db3016cc3b384b026fdc23ff9fc5f71e4dea2eb6041ce6416ae2015c328444a429b10198b2c3352a196652f733b6301d302370, 0xe8f94eb40889f1385a8390a0e22111290a633033348c84126e82ab6cc1400000100df701e866bd38970fa520401980000100c04dfbfdc07a12c2386643f7ab1004364825c3300000802400806fb80f4258137ee11ffcbc9, 0xb7a1e0037dc79200b8b1eb2649900187f1acfdcb77f907611c1c845e7e4a4267c5542142f5b360a782b027b70543d84a6648143c0010000024cad86f27363b8867f20a6000008060b418ed980bece12c09bf708ff8bee3c9, 0x613fa2189bc249998f67660f94eb10119eaffd54090a600000806004c742d5b1b7c2004985300000403078004fdc098031001680100000200ae107800df881d85a0fe11c26002000f258eb9ae7e13000009008006e15b0, 0x19813fa23e53add9c4200889eaa41ce6406c000020090020182d063b6602d9860a026fdffcfe2fb8f24b48786400f98831dba0b2da46440860d90f8d552b1395f82b06c00000806004c77ee3927efc8844ae76b604eef853, 0x4a30004a08d000004746640c83243d80000802400853ff3f8801006fb8f241d84fc4314838acb55219a3d874001ae47086600001000fe200df71e483b4411482780000214ff100200df71e49890de0ec238631060d85800b, 0x4008000040120041b07f0a7fe7f1006004c77ee33166182adcb1059613c284ba56cafc0100000214c9503906c00ef5fe22dc008037dc0c76cc058cc09611c3d8b51e085046864a2a75865df832812c00005002327790ab, 0x661ca4c4f2216b7d1c42b30360000080dc4a06de482e016116f4ef2660cc8955ea16094809bf7e53f898496ee4400afa7cf4ed015b9ab31974b68aab601a00003053fc40081e05a0760080000100c0d83f8740c76cc2580b, 0x96c74278000036c6c0bc90fe7d41f15b0ec0442a9d9c150d4927dd09600000c3215604670811001bc008811000308088110017a47604500002400804ff3f88037dc7922e037dc21007d9884525968801b0000029dbe7bc9, 0x6fc155a8e0a248c7c2780000c13c3c31063b77c2584b00001004801ff3f88037dcb020e4259892d21e037b31ecec81883e50a00f9659df0b9e6442008cc8aa4258000020e6b01147108515186123014000001012115e4a64, 0xc12d9904f15e12c0033273777d8804f0000040483600cf242284b0f0990258000080240080606c12c579d608bfe7f17dc792c418ed8109e624b486f663d9d903e50861402e2cb89c87c25800003910033c90fe7d421011, 0xf9ea94b2ab3e450b60bdf40660cc006de0660cc000090022b96585d25e4708d85a000004fabca07c46c2e91c0a600004801fb8f270f8af661bc8c492a0c89903f9f5072645240130877e1e5722329992fa0cb56d41c27800, 0x67e1cb2c812bd440c2c63fc3b841318961051521aaa40a600000de915015523aa509e000020010960dbfcfe22dc01bee3c909e24dcdb1063b77d98323de44a8320f1072923f902016014f1283c4a416ab0114368e210a419, 0x43e2106589210480a1a91a0b400000839ac0141c402b0a0000008330960dbf116e00cf24278533125a43c06f663d9d9008f40cc76f50b086b605e55600a00e5c402b0a60000480100df71e487f3ea9901f31063a56ce5d81, 0x9e1083c2640660000200900202c29e4400c5bbf10360960cc27ff9fb8f258831db02048218b051cf282d1f5084b2dbf21f6a38ff8f8678a210800004012004058120720dbfcfe200df71e49892d21bfb3b20cc8141659cb, 0xe4410801de908a04af98120001f000ae7113c8bee3c93121e198f6763b82ac0836ac04510a04215658952c8d19e1080040481237c210000f8005738133be1704200824caa467a8406c00000809016019e496efc40d825833, 0x800403019b60c742afdc7936517cd8189f0c8721149c238c3604b0000102aff4f71384228000f8004037dc0160cdc93f7e44b9dade0c17004999330de5786f98640b864409d6022885246aa519e0cc003f76b78305c392, 0xba00440000400201bee3c906612c5c621b281bee103c08a200fb31d8a41c510252f9f388a604f02378791152c6a04400001fb8f25991d6022affe2811000f241fdfa7cb0c87191009e000035e20321141f84bc2a17025800, 0xfb8f27a2717027138113f743ffe7f12cb06000006863b6602ef51750224aac0b300220000200900203431dea794f27ee0b0026fdff10024edc5c117f959687e0c929b66333e7c052ea02c1c81bc14acdc40b52d20c01f011, 0x4ec044eb3e566513c180330fe62437878011d9c6659bab21850a12908e048088000020c1e4fdc01a18ed980b022759f2c4f0049dbe781380b0ca273f75538840404716a850198000080240080d0c6045f2db301675801276, 0xc4cc4b02bef3ac1641980000201b33676cc46243c007106331e525201610442331ece32f32030000010036620abee3fa05609a1f409000002037ee063b66045848e6724fdf9100306c0440000101a18ed980bfb8f24017cf, 0x240000681100c04ad983661204400001022034095b3016070030361176f43c0400060cc1b0000020340883000601b33676cc56cc058e6fcc1040e033a1c32ca66640f7d9c1b00000398820e340ff99b3b3ca2a57b59b33b, 0x1a0481096900fd107d8790900480000100d5084601209aee9f2e66cec0442739201a1fc01e34ed894e2ca52b7e05994483bbed5c1082100176c0b34002c0000201100c1380680b4dc39bf301c51b83048b5bb7a1e019840, 0xece49aaca66252a3401000024035c93f7e4404ef0f4406c00000e210de1c43f833000004097dc792087312f9004bdfe78210000102a812022093dc7f41d60840000402201b310120abee3fa05609a0a40900000201aa108c, 0x1a0000080d02204810802cc598c1abf7fc4c273474b076d22e6b512fd9b80700307d74c6bb7f66fce001000002203b480300000402021025f71e481101a00be7a76067f83f400c724fdc1b7226b6b9c098037cb77fa2189, 0x5c1320c80bb7d6c4da129737bc9983324ecc406612a0321901ca141d0a940d9651130b40900000200806d94f31d55848060781bcfa811000005569f6c43653cc06fc48d2331b09b9bd2da8e55cdccf7e564866994729368, 0x235808a00d0247d4b49890f020c458cc016c241803d661d9d903c90996041ca147100ad51861844aa0948502419b4aa278b33671768110000080681200c06b31663eab9a00900000200806e25326046b01142ddf89e4fdc, 0xb7d6c5cdef2660cc86612a0c8850c8aa591a33c098000b804af08ec02600000804004034088080fe0401700b02415598a47254a4bfa0110017a4583320240000087810622c66008010000009df0b82100419301000000802, 0x52627d54130032002f0b8cc4025c09800002045c90023eb894c9813b67703a8dc605c4140301009b50b310fa119ee3aa9627741243234cccb8d22cf6c0200003e0010047d4da81172402c0d7dc7efc89adae7c184500984c, 0x1783198b30ecec808a560bd3828183c97efc898e8895ced30215810269dbf32140337ba46b18244cec6f81ac4f952f6a0a04ad2db85d04d68d08b7f20100036e0fd03400000c2d641d9d983317ca75a04c4e57e1cd0faa3, 0x55a035d1969c43c539d003c16e4be4b4b112d33222ffccabe84200808c02e28808001b781b80b001494040080015faa300800000401011010ab4fb60cc16d6c010000f802402001022e48010102d26243c083010c40458cc, 0x5e801f915e10eef9408b8c086aec35a1402200000807e457843bfdcc405a449a7ec14c158f810c3a044c9a66108044006e6022044006d0b50044006de57004000169c3e24da5de001a0038a73ac3ed2c05800002009a32b0, 0x326409cd5beb6224c0980000800404083312009c90117ef8d30580600fdb129914ac1989370e6fcc107deb4702685022b88efa0afced443701ce04811001c4c09813001b765f813000005c9169010009a600b22958006b47, 0x32211cd129036310667206eca09a8a7cc4008419e44b97c7d10c51640371090b004200000b6570c8853b6590603dc8403300130818030001aea4f030001b952c021001b806f01b001b6c0c819001b76af019000007ee625, 0x6ce20080007f00d81b000de00d81b000d840d81b000258516b5836000006f53e5c4191021b1f5761ad0a0350000042ab310ea1ac1980000800401008106045848060de45009af468ff71e496eff2624b4b90c27644c9902, 0x7dbe2d9ea11cb20d40035bbd8046d980269802c1030967201966603f16084000016607938706b02200002001010008b4989106047fc96e61201837bc9fb8452b001368e085a66200677a9f28351269fb0530577404151c4f, 0x6132a229114040000008040207d4045e90224aad99b50d64410a1140416fb0fe1803c019370e6fcc774100000020400135bbd8cd4fa808bd2047128212b6d541adea040c982480a690e4b077220400019cfcac06c982480a, 0x4098da9b4f9f0422892a428e09738892dc0e5528e82cb2e6008a106c000008080207d71299300409a293097242697f8c0042000008103ea022f4db3113894c980204c6d410012038f27ee44e323056077cf1be6d1c939a, 0xb677a4088207ca2c0225ea793f701091406d7b19ab39c060800007c002040fa808bd2044103e5089f71c112a5ce6d50a036725c8952a6619e1924699106c000008103ea022f4820022f94227dc161894c9bc9832e6adf06d, 0x119ee3fa29202e159c96340b8137b625377458a2c836000010008103ea0200135b5ce0802a833255ee3fa2927240840304416d703aab4c092080000010abf707cf22bc37b952b394cd7b01e82100000444b5b0207d404002, 0x326cc00f2cc36845030b88f3a10000001fb8f26f4c525980485878b07800000804040020081f5c4a64cda85506cf27ee3f706fee3fa29206c0000092a5f2bdd98fcf1486d01b8000080042a820010040fae2532601aa1662, 0xbe9c8809000002008040103eb894c9836b66081fbb09078452f482636a170580517cbec1a4012cd0852d701e000007ee3c9c4a64c200b303c04a2944e2283a009000002027ee3c903d7b0da0224ecdd00f000003f72f4e25, 0x6d7a6d9820c4a64cda802793f71fbb090784500f4197346d3e7812254bdf87012000004010080207d71299306d6cc103f76120f08a16efc4098da83942804809000003f71e4de9c4a64c093e5e1c2c2291147100a9c12a5, 0x4dcc2404002022d32f480b5e9e667101200052bccce202000000802010040da9f504d894c982006d6cef481200c072a166261210446392c69db12981e229ce97ff7d6b815c473e501000000e64711edc0f000002040fa808, 0x14000020010416cd84b92a84233f30e64dc00bb62530441a9dd5bff7a1722c820000004100080042c0225b23c9ef60445913a088000017cbc3822020000010045b34dc39bf301061204b05812000010009892d36cff30e6, 0x16102e028df01400000805fb80e2a108ccc4104733327757b03233518e03805b1204494411000d73b3053022001c4c0580b001b765e80b00001000d421196cff30e64dcc24040020418d0088440d402adfb4c25e02e7114a, 0x820200102603d9900909d18fedc110895cf02c150cf1814b809000dbc0a815000db82dc150000040e0135b3612fdf1a0200440036f02f0240000101204c028050000036cd84b92fcc02001038014f25fbb5b112b9c08822, 0xf6832c5021471021015f9df5df711d8077741720e00a0000040900ab66c25c9666ced508466620820080f664b3627463fb7044fdf1a007040d1ef481e000004040895cf02c150cf1814b81100000202ad9b0972550846662, 0xc624b4db303df70500841980601102077475b0509302387c0c9230360bc005eac66d1c49e1f044003dcacf040001cb81e03c0035c8cd03c00000be5e1d8cc090000f8006d9802a8599b310e6fcc10446676014048c481e, 0x4c07850169312210620cc040060092f70440be2705c0a38800ce0a718c7db2b864fdd870edca4429d9cd129f683e2ebd330609e151fd026e0d80c800dbf37c1b000002144c4893022cc1c601924606c0c8000020081300a, 0xf8be755186160be66b3c782526660c036000005b2806fb8f25c3761b948853b39a19575d5fac04f00c0000012d2d94c4806fb8f24420c4198e1bb0a214ece6894dd7a669e3ce8f74684f81780000800405006fb8f26d9802, 0xfb8eea2780268e624b480871988047a0663f8740859b89d0321a8301d29d98e9a257f2e808000002009a3e204fc5a50308f00cf27ee44f5e81bcc480805e0c06631d06caffe7a7680c3a45cd5960a4a408010000007ee3c9, 0x312028035b301000808093022cc3c5bf7b7d72ee87e22dcd1d7a341690499c66202460b0080000f8004011890245a40c80a00df71e4db30117a70534777513c080230f22432126c63ffcc17810001efa4902f000004033c9, 0xbccf807b486dca2c663927ee17444ae74d64a605c1919fe64a54e804400000802f7a01bee3c9011ce1cd419f32528063927efc89adb4cbdc1799cb5dc4e0600000a00c008b49890217ab1982268e24c0c5be63a04000001, 0x360000096e0057abde8b00200e00c80a00c0200612f1cf9909109d18f8aeab01b04400000802020d1405006bd5ef41e0b0033f71e4db30100601134c0f2241fbc0c8a2d23f9e4203000002001004d16df006fb8f240415b, 0x1cad9ee53106337b0090000020080834503187c58038032028033c9b660219088f40d0321a8d60362240d40b0440000092a004041a280a00d7abde83c1600e00cbf7bf02ccb7039e457d01114a1cf9909109d18f8ad6f01b, 0x6b6d1405006bd5ef41e019011fe4b7039059e64a54e805800000dea161f707387b6737b016000bd8cd41a8230000040800204456d9f34503187ef57bd1618941c01901401bee3c9b66020091e4660caa274080e42772c8a9, 0x3187c1115b67c0480db5b6aa0a811b1d64772809000002040010222b6cf9a2818c3f7a85862507006405006b66021ad8895ce045aac0b2540a811ef2e2d7286602c725c88678ce54bf141500000201001010070044952e7, 0x66a039a2f8bb7c21495326c4bf700433e030d95180be04614407a611982600780000a00404b32f177298cb1824393c0c32f1fe8532c85f294cf44b0310364700c000d711300d800f7eab00c000004041a2e25070028035ea, 0x23cd203b01800000401010070049a2b3201401bc5dbe64cf940c808112b9c3588501ed54adb4c11f8802e40b818068078000040401c012664f94358116b6d1405006f176f9932ccb6603cadb4cc401e807800002009995ec, 0xff83b62537520d00c04d03200000be57751640c0006919a009000004d180306f7ee03c08000077f88078000056cc05006020d141c012665e2edf00f7ee0600cb4850417988321bd82cc0500064d8803d019000019a8e6d, 0x747e8b1a2ff023f8199db1069ce00302a00000402002f440239125300cc25370e6fccbfd46822000005c9089ed98d00d800004d198480f0de06800004002008053462d2e8fd134c02150b33662cc62333b012724fdf05e34, 0x5401ef0f220540000501a036e4801346312d1c157690aefdf9135b0237bad8b39e7189d9982a0000040200268e0280d392747e89a30080457bb1a3396b6b9f1382a447994420e60401be747e005400000804004029a3189, 0x458d173811c14ee8160060def27ee7e010808274126446d1eab5b1fbce68088000080040d01b004e8fd13460109b8737e6068a34427425fe218160000020100d01b724009d1b46e44088037420680880000a034e4801346, 0x4029d1fa268c023ee0846de40807803c484bc06392036fdd7fa665ce88e740030000680c811b9a02807b3c7ef955aa93acb003c000190237340100a68c1bc0833c6aa4780d0000080040100a68c625d1fa2010068153e5, 0x775ef62c80a0000040180268c62419810cc598c161a85a60200000101000805346f44e8cb49890320440d542ccc2333b003cc401c2682dba8ea5f2bba6ca03da5b50c680301c92f83800c006c2d6faf84c80f0000040201a, 0x61540135b5ce0ccc492a68bee3fa021524e4801000008004040030aa00b317b8fe8159495c0107d55c9345014d6d73b4c0660842484401400002001006157317b8fe8a480db920ad50846008004fdf1a04db8e94c2d962, 0x4cd14da7bd3267c40400000802400aad60dfa00a884f4400c0000401200401855010028033c9fb8009fbff9fc4032d712a5f204998c4fb816d4723101b600800004014018013f7006157dc7f45240300000100802803008, 0x18d1f129b43440280007c002a1cf881e0180000087cf7a280f880a0000080480807f8542e2df1c645004000004007ee008e45857deb47c4a6d0d1008000004017dcc258d4d10081276f9a3e1561e22bbe88e0100000087c, 0xfb8bde27fcf1883904e8030101b0055df07e19b0ac8d0b826c8badf2295805100300000800abbcc401bee3c989e2757b8c4f9e152ca05501558007e15e45848c9837a54bd005000003988037dc793ef5a383701e0000080a, 0xc6002800009004005750706f78c0040080000098c319c6003c0000a00c1342b00a00002400db007f7b98c122ca27a17537b010028006f0010020000c203a020000040f8024008020eacc42ad94cc4aec2a0a4b6a01ac0bc9, 0x2000000aad3ed8900880000800598db0007fd3dc055015887cc252752c780788b0ac01a293c9020002e05cd6e4caf2ae5867a03c0000400200998db0fe9ee03a8553504502e0e30143e82080607e03c041e801d94506922, 0x2acd406000e260540a800dbb30c0a800d9892c0a000dcbbc111012001bcc08811001ddac001100001004801007fd3dc075662154082df5d0054ef85b022a1c08000de00500880000800801ff4f70cc42a8100238540b83f, 0x1200800810007fd3dc0756621544ae150ee05f91612c6bcc04577d6b88bc4d80cf922888a622b877182b00c0000080480500205f0af22c6ad704522f4b57b3bef301a5f71e480c50fe744e9df5e8046275beb620480a093, 0x22e06404000dbe0640c800d7b3740c80072e0540a800db2bec0a8000120040108aefad711789b144453cc7550ac0196631102800000f98eaa158033c9fb9148090000080043ab310aac18779690df8859105601e04400004, 0x100000200101800ffa7b80aa04d569f6c43e6037b1e0ac03c0980000800800810018d1fde803fe9ee03ab310aa1730a625f92050040fa0ac019e4fdc1f3148099140260000100100b7b99cb34bd80232881537e8295289b, 0xc0030006630ad9a3aa8080000102a803f71fd00800c022020036630ad9a3aa803000008020010060302afb8fe8043de8110b80487a347c4b85009875662f27ee43289d0653b39a2536fad89b41266887cf9d13a0208937d]
private def sub_c_0_11 : List Nat := [0xe7e9d8d09ce252e627c0f24682d4b58ea930044000040120042e003254157dc7f4010030037dc792626ddbe30c00407a0f107a4a60cfbd4a487f12ae83ea04000001c84019e48c4198454f5a88e3ee6853810001ee2e0755, 0x2b62f033c51022000020014ec00c957b8fe83c7ee0554cc684e74e61e45ac09abf5429e2bb013001e9543013000010010090020402e003254157dc7f4010030037dc7926252921fc43897090f43ea5d57403d188331cadbd, 0x2536c4788cc6ecc9c09f166cad3411810000626e50d367d8fcadb506977e009800008024010010064a80831e0b8157dc7f4010030037dc792624088121e81320c9291e2332d85bd6ec9238b3274c804f090582cfd3013e3f, 0xe20f462010000010010010064abfa7b8312154040060201a30a87763dc8b106356a1cc2df3453ea1fca9287298020000040040040192a0abee3fa00801801bee3c93121700831e022099a2fbd1eb85312e1f0243d20cb9a, 0xc1102b029024000020080064abfa7b80aa044035b20ac0a40880000800401003254020d479863c625a30243edfd3dc05502015ae68292fd7841f722ba78d58881100001000fdc79200c95008351884c4b46049fd02aae5, 0xc1c0219887501ec199116901000000e66cece4b9160e4a4fdfee3c9312d1b0635ac1af2a0c9296de3c4040000080042a8033124abdc7f40106a310f9863c044090100ad735b9340cab9619e80300001004003255fd3dc055, 0xcda1247d3ba63ec9c3c95d20a193d774120c3f0688100000102a80800d98bdc7f40ac0a42680800000401b92793f739100801e6a012621c1d1492900800000c2a5f301e00002001006e4b91055ccd98b3b7b8fe86a012056, 0x240000200200200dc9010e4403ffa7b80118542e3f7fb8f242ae660ad9d841a52023065e561405cd68ff021022000008037240439100f252439b78450220000207c0020202a806a85988467b8fe81580bdc0eaa1344e642, 0xb91487a01268b06494b9a019fd3dc0554900f6270ccb7add93232564e9d8e7706648e2b1fa78688b032ca6302600001001006e480872201fee0046150b8fdc2ae141f2d68ff088042a96168120240036c8120240035f150, 0xfb8f242ac520245a4c4b310eac8806b47014b7c068000080080480102002001b92e458542e7dc79203c08c521e90649480cfe9ee02a81268a7d409db05be3303a8f10240000200201200401b92021c8807808c2a047ee3c9, 0x6edcfd3b1ce64ac9c94b98648abf1fb44026b0001800dca9400980072e04809000d71c8c090000080080480101000dc9010e4585406a52c4287fde80ffe81559880a5d00280000200202408808006e4808722c2a17007bf7, 0x280100300253c401f6038112fcbe53fc2221e80c00000c015e201400001802bde0200000200802400855006e4804010793f739161501e173dc7f402203006fbd4a487f10e251e85d4051893eaba15d03d188330095bd, 0x196043a0e65864060310110000062752a08c0400000a01000801801018cc30576766e200fb3c9fb803b91333bf5885f2bba8111395480f00000c0114f018036fce35665c8afd00c00002800809100d18fb35a3fc220e580d, 0x18cc2fc80d01f8abb3880bf404407122622ccedc8c502600004006b64134093120220000500866e03c03011b641340931201e000077ca00d9db330120000280080301e01b33676018cc3057671007d9f2bba0c268a042a9, 0x7e0300000a0100080180100acdc401f6018cc3b3df9c1403407e2a026f95dd0618102d40a006ccd98b3b2a9196043a09de86411832d0783ded80600000202804337100f27ee00e89cccd54e210280000080201400c04337, 0x115df40780f0000240080500dc89c906fb847d98c9cb4caf604d83a85803c0000a010024018020020319b88068c7dafd01179803b913337258d6ca35c115df4881cb13c26c0680001000405003004cdda300c60cf96fd011, 0x600b10aa94a58394209b22e2780880001400c00808018cdc07333b29f1710fdc792035f28803731b9cd5b957ec4be7871020000008030100280133701cccc0688068dc881fe35664c46dcb1201e03c005c200dc8987e35, 0x56d98888666cecf959b8808dd13a7b90e6de041290dd017734f22efbf21b805800dc09300800001402001802002035f280c66e201a31f6793f7007333b28443e280f0207919914fbbe36008c5289d5095b08c01e0003e001, 0x50119084f71bb734eee17092d98080000100280080401e01aa108c01ac480b328caaccc062b6cc5f14883460160a0234a79ee4386edcd3bb85c24b66016000020050020280400200603c03542118035890166519559980c, 0xca194c6306983c02c0000a01000c0080c01e01aa108c56d98be2910ccd9d8401f662402fd7741021ed5b9aa91974b6558c7ee93ddb7ce2a1c4bc058000100280080300802fa080f00d5084600d6240599465566798806346, 0x7b004400008024da728b34cab9219e81000002c0600801400c01666ced5084662400f9e80f80e233735b4f22679946fd12224a03c0000b3120340000b2d20300000801400c0080566e03006be501e01aa16621184415b00b, 0x3bc0400000c0100280180b00399b3b54211998807ba9024041b4b60129946e6b34678045f2bba869ebba09de6e6acc0980f00002c0280300399b3b252a84231f2bba0fd0787dfb0a7c04c00003004016fd66cc6ad704577d, 0x399b3b542118ad84e8a31e63885940e1021280a000016020050010f8044098841860515b09d1460440000b01a007124340940ae948bd534050006e402604c0039414a04c006e04720440000300202c02e247caeea1a41e, 0xcec01dd4d4211998add04102036843b30020000068010940ad0c0100000100500b0100340080300401733676a842333100f0829b8737e6171da7120124a4da506894ca2cd0085fa0220520f70ebf2d704577d7b003c0007c, 0x24949b4b6041a253288107caee808910f6010575013ba83efb396f34414a9f2a300e0000500b01802002666ced3dc8736f171890093696c1946e6b341bb9232ab3d026000068051b507bb38138000440000300a02c06e66, 0xa000040030120340080700c0384a20d6d2f94063ba3ad829751e40120000200b0140200080700c039b4e511281bff47e055bf71e481189fed8881999ca0300000b01002401801018036a1666cc42333b00f7920a023007, 0xb74038010000160240180c01002802802e44e4b1aaef6236e6e989301c000035940180000380800ac480480000c02c378070000140400a6660180000700c0140280000a00801808002039b48940137eb916356b822bbebd8, 0x2203409013028063328e01810d01404610832e0ac0bf3bf269980200003c008124a40500000201c005dd01300001b1081200001805f69022000010037ca040000060178900780001c2300700000f5080700000402401dfa, 0x402e6e00200000803e960040000701998c01800004026e68020000040600801401577802000005c9001000008008010000500980e018004088120201881944ef5dd0732b735674f4008000060080700601e02c00810, 0x60180380900200a760010000140420a00400001001009f400080000a010040250120000280860201c00002003f3403000004007e7003]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 11 11 2047 63 5854 87 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
