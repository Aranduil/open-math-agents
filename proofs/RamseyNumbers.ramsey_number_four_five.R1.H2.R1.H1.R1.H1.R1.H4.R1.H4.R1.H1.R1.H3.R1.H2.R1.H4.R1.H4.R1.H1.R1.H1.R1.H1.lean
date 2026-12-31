import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0x4e0630002e0630002b06300027063, 0x781630003a163000780630003a063, 0x1403528b0c07228b0c00f28b1001718b, 0x1801738b1800f38b1c05328b1c00f28b, 0x1401748b1400f48b1801b38b1802738b, 0x5d671000496710005d471000494710, 0x5d871000558710004d871000498710, 0x51c7100049c710005da7100049a710, 0x49e710005dc7100059c7100055c710, 0x520710004a0710005de710004de710, 0x526710005a4710005e2710005a0710, 0x5e8710005a8710005e671000566710, 0x5d48100055481000494810005aa710, 0x5d6810005968100055681000496810, 0x59881000558810004d881000498810, 0x5da8100059a810004da8100049a810, 0x4de8100059c8100055c8100049c810, 0x4a0810005de8100059e8100055e810, 0x5e2810005e0810005a081000560810, 0x5e68100056681000526810005a4810, 0x494910005aa810005e8810005a8810, 0x5589100049891000496910005d4910, 0x49c910005da910005d891000598910, 0x5de9100049e910005dc9100059c910, 0x5e2910005e091000560910004a0910, 0x5e69100056691000526910005a4910, 0x496a10005aa910005e8910005a8910, 0x5d8a1000558a1000498a10005d6a10, 0x49ab10005e6a1000566a10005a4a10, 0x5a4b100059cb100049cb10005dab10, 0x49ec10005e8b10005e6b1000566b10, 0x4e0c10004a0c10005dec100059ec10, 0x5e6c1000566c10005a4c10005a0c10, 0x5ded100059ed100049ed10005aac10, 0x5a4d10005e0d10005a0d10004a0d10, 0x5aad10005e8d10005e6d1000566d10, 0x4e0e10004a0e10005dee100059ee10, 0x5a4e10005e0e10005a0e1000560e10, 0x5aae10005e8e10005e6e1000566e10, 0x5aaf10005e6f1000566f10005a4f10, 0x5ab010005e701000567010005a5010, 0x314618005ab410005e931000569310, 0x496618004566180049461800454618, 0x45a618005586180045861800556618, 0x4606180055e6180045e6180045c618, 0x56661800526618005a4618005e2618, 0x5aa618005e8618005a861800568618, 0x596818004568180059481800454818, 0x59a8180045a8180059881800458818, 0x4de8180045e8180059c8180045c818, 0x5a4818005e2818004608180059e818, 0x568818005e68180056681800526818, 0x454918005aa818005e8818005a8818, 0x456918005949180055491800494918, 0x458918005969180055691800496918, 0x59a9180045a91800598918004d8918, 0x45e918005dc9180055c9180045c918, 0x560918004609180059e9180055e918, 0x56691800526918005a4918005e2918, 0x5e8918005a891800568918005e6918, 0x458a18005d6a1800496a18005aa918, 0x566a18005a4a18005e2a18004d8a18, 0x5aaa18005e8a18005a8a18005e6a18, 0x4dcb180045cb18005dab180059ab18, 0x5e6b1800566b18005a4b18005e2b18, 0x460c180045ec18005aab18005a8b18, 0x5aac1800566c18005a4c18005e2c18, 0x4e0d1800460d180059ed180045ed18, 0x566d18005a4d18005e2d18005a0d18, 0x45ee18005aad18005a8d18005e6d18, 0x526e18005a4e18005e2e1800460e18, 0x5e2f18005aae18005e6e1800566e18, 0x5a8f18005e6f1800566f18005a4f18, 0x567018005a5018005e3018005aaf18, 0x5ab418005e931800569318005ab018, 0x496520004565200049452000454520, 0x4d8520004985200045852000516520, 0x51a5200049a5200045a520003da520, 0x49e5200045e5200049c5200045c520, 0x5e252000520520004a052000460520, 0x5e65200056652000526520005a4520, 0x5aa520005e8520005a852000568520, 0x456720004947200045472000314720, 0x4d8720004987200045872000496720, 0x49c7200045c7200049a7200045a720, 0x4607200049e7200045e720004dc720, 0x566720005a4720005e2720004e0720, 0x5e8720005a872000568720005e6720, 0x5d49200049492000454920005aa720, 0x458920005d69200049692000456920, 0x49a9200045a920004d892000498920, 0x4dc9200049c9200045c920005da920, 0x59e920004de9200049e9200045e920, 0x5e2920004a092000460920005de920, 0x5e69200056692000526920005a4920, 0x5aa920005e8920005a892000568920, 0x458a20005d6a2000496a2000456a20, 0x5e2a20005d8a20004d8a2000498a20, 0x5e6a2000566a2000526a20005a4a20, 0x49ab20005aaa20005e8a20005a8a20, 0x4dcb200049cb200045cb20005dab20, 0x526b20005a4b20005e2b200051cb20, 0x5aab20005a8b20005e6b2000566b20, 0x4a0c2000460c200049ec200045ec20, 0x566c2000526c20005a4c20005e2c20, 0x49ed200045ed20005aac20005a8c20, 0x5e2d20004a0d2000460d200059ed20, 0x5a8d20005e6d2000566d20005a4d20, 0x460e200059ee200045ee20005aad20, 0x566e2000526e20005a4e20005e2e20, 0x5a4f20005e2f20005aae20005a8e20, 0x5a8f20005e6f2000566f2000526f20, 0x527020005a5020005e3020005aaf20, 0x569320005ab020005a902000567020, 0x49462800454628005ab420005e9320, 0x5566280049662800456628005d4628, 0x45a628005586280049862800458628, 0x45c628005da6280055a6280049a628, 0x45e628005dc6280055c6280049c628, 0x4a062800460628004de6280049e628, 0x526628005a4628005e262800560628, 0x5a862800568628005e662800566628, 0x454828002d4828005aa628005e8628, 0x596828004568280051482800494828, 0x5988280051882800458828005d6828, 0x51a8280049a8280045a828003da828, 0x59c8280045c828005da8280059a828, 0x5de8280059e8280045e828005dc828, 0x5a4828005e2828005a082800460828, 0x568828005e68280056682800526828, 0x496a28005aa828005e8828005a8828, 0x5a4a2800498a2800458a2800516a28, 0x5dab280049ab28005e6a2800566a28, 0x566b28005a4b28004dcb280049cb28, 0x460c280045ec28005e8b28005e6b28, 0x5aac28005e6c2800566c28005a4c28, 0x5ded28004ded280049ed280045ed28, 0x5e0d2800520d28004a0d2800460d28, 0x5e8d2800568d28005e6d28005a4d28, 0x59ee280055ee280045ee28005aad28, 0x566e28005a4e28005a0e2800460e28, 0x5a4f28005aae28005e8e28005e6e28, 0x5aaf2800568f28005e6f2800566f28, 0x5e9028005e702800567028005a5028, 0x5ab428005e932800569328005ab028, 0x456730005d47300049473000454730, 0x45a730004987300045873000496730, 0x45e7300049c7300045c7300049a730, 0x460730005de7300055e7300049e730, 0x526730005a4730005e2730004a0730, 0x5a873000568730005e673000566730, 0x556a3000496a30005aa730005e8730, 0x5d8a3000498a3000458a30005d6a30, 0x5e6a3000566a30005a4a30005e2a30, 0x55ab300049ab30005e8a3000568a30, 0x55cb300049cb300045cb30005dab30, 0x5e6b3000566b30005a4b30005e2b30, 0x49ec300045ec30005a8b3000568b30, 0x5a4c30005e2c30004a0c3000460c30, 0x49ed300045ed3000568c3000566c30, 0x4a0d3000460d30005ded300055ed30, 0x566d30005a4d30005e2d3000560d30, 0x55ee300049ee300045ee30005e6d30, 0x5a4e30005e2e30004a0e3000460e30, 0x5a4f30005e2f3000568e3000566e30, 0x5e8f3000568f30005e6f3000566f30, 0x56903000567030005a5030005e3030, 0x456a38005ab430005e933000569330, 0x498a3800458a38004d6a3800496a38, 0x566a3800526a38005a4a38005e2a38, 0x49ab38005aaa38005e8a38005e6a38, 0x5e2b38004dcb380049cb380045cb38, 0x5e6b3800566b3800526b38005a4b38, 0x55ec380049ec380045ec38005e8b38, 0x560c38004a0c3800460c380059ec38, 0x5e6c3800566c38005a4c38005e2c38, 0x45ed38005aac38005e8c38005a8c38, 0x4a0d3800460d380055ed380049ed38, 0x5a4d38005e2d3800560d38004e0d38, 0x45ee38005aad38005e6d3800566d38, 0x460e380059ee380055ee380049ee38, 0x5a4e38005e2e38005a0e3800560e38, 0x5a8e38005e6e3800566e3800526e38, 0x566f38005a4f38005e2f38005aae38, 0x5e3038005aaf38005a8f38005e6f38, 0x5e70380056703800527038005a5038, 0x5e933800569338005ab038005a9038, 0x5d6a4000496a4000456a40005ab438, 0x598a4000558a4000498a4000458a40, 0x566a4000526a40005a4a40005e2a40, 0x5aaa40005e8a4000568a40005e6a40, 0x45cb40005dab400059ab400049ab40, 0x5a4b40005e2b40005dcb400049cb40, 0x568b40005e6b4000566b4000526b40, 0x45ec40005aab40005e8b40005a8b40, 0x5a4c40005e2c4000460c400049ec40, 0x5a8c4000568c4000566c4000526c40, 0x55ed40004ded400045ed40005aac40, 0x4e0d40004a0d4000460d40005ded40, 0x568d4000566d40005a4d40005e2d40, 0x45ee40005aad40005e8d40005a8d40, 0x5a4e40005e2e4000460e400059ee40, 0x5a8e4000568e4000566e4000526e40, 0x566f40005a4f40005e2f40005aae40, 0x5e8f40005a8f4000568f40005e6f40, 0x527040005a5040005e3040005aaf40, 0x5ab040005a90400056904000567040, 0x456a48005ab440005e934000569340, 0x458a48005d6a48004d6a4800496a48, 0x5a4a48005e2a4800598a4800498a48, 0x49ab48005e8a48005e6a4800566a48, 0x4dcb480049cb480045cb480059ab48, 0x5a4b48005e2b480059cb480055cb48, 0x45ec48005e8b48005e6b4800566b48, 0x4a0c4800460c480059ec480049ec48, 0x568c4800566c48005a4c48005e2c48, 0x59ed480055ed480049ed480045ed48, 0x560d48004a0d4800460d48005ded48, 0x566d48005a4d48005e2d48005a0d48, 0x49ee480045ee48005e8d48005e6d48, 0x4a0e4800460e480059ee480055ee48, 0x5e6e4800566e48005a4e48005e2e48, 0x566f48005a4f48005e2f4800568e48, 0x5e3048005e8f4800568f48005e6f48, 0x5693480056904800567048005a5048, 0x5a4b50005e2b50005ab448005e9348, 0x568b50005e6b5000566b5000526b50, 0x5e2c50005aab50005e8b50005a8b50, 0x5e6c5000566c5000526c50005a4c50, 0x5aac50005e8c50005a8c5000568c50, 0x5e2d58005ab450005e935000569350, 0x5e6d5800566d5800526d58005a4d58, 0x5e2e58005aad58005e8d58005a8d58, 0x5e6e5800566e5800526e58005a4e58, 0x5aae58005e8e58005a8e5800568e58, 0x5e2f60005ab458005e935800569358, 0x5e6f6000566f6000526f60005a4f60, 0x5aaf60005e8f60005a8f6000568f60, 0x56706000527060005a5060005e3060, 0x5e9060005a906000569060005e7060, 0x5ab460005e936000569360005ab060, 0x566f6800526f68005a4f68005e2f68, 0x5e8f68005a8f6800568f68005e6f68, 0x527068005a5068005e3068005aaf68, 0x5e9068005a9068005e706800567068, 0x5ab468005e936800569368005ab068, 0x566f7000526f70005a4f70005e2f70, 0x5e8f70005a8f7000568f70005e6f70, 0x527070005a5070005e3070005aaf70, 0x5a907000569070005e707000567070, 0x5e937000569370005ab070005e9070, 0x5ab478005e937800569378005ab470, 0x9906201005ab480005e938000569380, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620109946201, 0x99882010bd862010bd462010b946201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd882010bd48201, 0xbd8a2010bd4a2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xa48830109c883010b4e22010aca2201, 0xbd483010b4c83010bc883010ac88301, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd4a3010bc8a3010ac8a301, 0xb4ce3010bc8e3010a48e30109c8e301, 0x920c4010bd643010bd8e3010bd4e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac8c4010a48c40109c8c4010ba0c401, 0xbd8c4010bd4c4010b4cc4010bc8c401, 0xbc904010ac904010a49040109c90401, 0xbd644010bd904010bd504010b4d0401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010bd4e5010b4ce5010bc8e501, 0xa4925010b4525010ac525010a452501, 0xbd925010bd525010b4d25010bc92501, 0xb4e25010aca25010a4a250109ca2501, 0xa25060109a50601092506010bd64501, 0x9c906010ba506010b2506010aa50601, 0xb4d06010bc906010ac906010a490601, 0xb45260109c526010bd906010bd50601, 0xbc926010ac926010a49260109c92601, 0x9ca26010bd926010bd526010b4d2601, 0xbd646010b4e26010aca26010a4a2601, 0xa25070109a507010925070108a50701, 0x9c907010ba507010b2507010aa50701, 0xb4d07010bc907010ac907010a490701, 0xa45270109c527010bd907010bd50701, 0xbc927010ac927010a4927010b452701, 0x9ca27010bd927010bd527010b4d2701, 0xbd647010b4e27010aca27010a4a2701, 0xac928010a49280109c928010a452801, 0x9ca28010bd928010bd528010b4d2801, 0xbd648010b4e28010aca28010a4a2801, 0xb4e29010aca29010a4a290109ca2901, 0x7a883110728831106a883110bd64901, 0x82c831107ac8311062c831108288311, 0x83c8311073483110730831106b08311, 0x828a31107a8a3110728a31106a8a311, 0x6b0a311082ca31107aca311062ca311, 0x7354311083ca3110734a3110730a311, 0xa3d4311083d43110a3943110a354311, 0xa3d63110a3163110ac143110a414311, 0xa3983110a358311073583110a416311, 0x6a8c4110a41e3110a39a3110ab98311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0xa3944110a354411083cc4110734c411, 0xa4144110a3d4411083d44110ab94411, 0xa3d6411083d64110ab164110ac14411, 0x73545110ab9a4110ab584110ac16411, 0x9b945110b35451109b5451108b54511, 0x9bd451108bd4511083d45110b394511, 0x8b165110b4145110a4145110b3d4511, 0x8bd6511083d65110b31651109b16511, 0x9b9851109b585110b4165110b3d6511, 0x9b546110735461109b9a51108b9a511, 0xa39461109b946110b3546110a354611, 0xa3d461109bd4611083d46110b394611, 0xb4146110a41461109c146110b3d4611, 0x83d66110b3166110a31661109b16611, 0xb3d66110abd66110a3d661109bd6611, 0xb4166110ac166110a41661109c16611, 0xb3586110a35861109b5861107358611, 0xa39a61109b9a6110a39861109b98611, 0x73544190a41e61109c1e6110ab9a611, 0xab164190bc14419083d44190bb94419, 0xbc164190bbd6419083d64190bb16419, 0x93984190bb584190935841907358419, 0x941e4190bb9a4190939a4190bb98419, 0x6a8e5190aca04190bd5e4190bc1e419, 0x62ce5190828e51907a8e5190728e519, 0x730e51906b0e519082ce51907ace519, 0x9b945190a354519073545190734e519, 0xa3d451909bd45190bb945190a394519, 0xbb165190a3165190bc145190bbd4519, 0xbc165190bbd651909bd6519083d6519, 0xa3985190bb5851909b5851907358519, 0xa41e5190bb9a51909b9a5190bb98519, 0xbb547190a354719073547190bc1e519, 0x83d47190bb947190ab947190a394719, 0xbc147190ac147190abd47190a3d4719, 0xa3d6719083d67190bb167190a316719, 0x73587190bc167190ac167190a416719, 0xbb987190ab987190a3987190a358719, 0xbc1e7190a41e7190bb9a7190a39a719, 0x829062107a906210729062106a90621, 0x6b10621082d062107ad0621062d0621, 0x7354621083d06210735062107310621, 0xab9462109b946210b3546210ab54621, 0xb3d46210abd4621083d46210b394621, 0xab166210bc146210b4146210ac14621, 0x9bd6621083d66210bb166210b316621, 0xac166210bbd66210b3d66210abd6621, 0x9b58621073586210bc166210b416621, 0xab9862109b986210b3586210ab58621, 0xbb9a6210ab9a62109b9a6210b398621, 0xbc1e6210b41e6210ac1e62109c1e621, 0xa3948210ab548210a35482107354821, 0xabd48210a3d4821083d48210ab94821, 0xab168210a3168210ac148210a414821, 0xabd68210a3d6821083d68210b316821, 0xb4168210ac168210a41682109c16821, 0x9b988210ab588210a35882107358821, 0xb4d88210bb988210ab988210a398821, 0xac1e8210a41e8210bb9a8210a39a821, 0x829272907a927290729272906a92729, 0x6b12729082d272907ad2729062d2729, 0xab5472907354729083d272907352729, 0xbb947290b3947290bb547290b354729, 0xac147290bbd47290b3d47290abd4729, 0x83d67290bb167290bc147290b414729, 0xbb987290b3587290bc167290b416729, 0x73549290bc1e7290ac1e7290bb9a729, 0xb3549290ab549290a35492909b54929, 0xb3949290ab949290a39492909b94929, 0xb3d49290a3d492909bd4929083d4929, 0xb4149290ac149290a41492909c14929, 0x9bd6929083d69290ab169290a316929, 0xb4169290a4169290abd69290a3d6929, 0xa3989290ab589290a35892907358929, 0xa41e92909c1e9290ab9a9290a39a929, 0x829283107a928310729283106a92831, 0x6b12831082d283107ad2831062d2831, 0x83d2831073528310a31283107312831, 0x9b948310bb5483109b5483107354831, 0xbbd483109bd4831083d48310bb94831, 0xa31683109b168310bc1483109c14831, 0x9c168310a3d683109bd68310bb16831, 0x9b58831073588310bc168310a416831, 0xa39883109b988310bb588310a358831, 0xbb9a8310a39a83109b9a8310bb98831, 0x73549310bc1e8310a41e83109c1e831, 0x9b949310b3549310ab5493109b54931, 0x9bd4931083d49310b3949310ab94931, 0xb4149310ac149310b3d49310abd4931, 0xa3d6931083d69310b3169310ab16931, 0xb4169310ac169310b3d69310abd6931, 0x9b989310b3589310ab5893107358931, 0xab9a9310a39a9310b3989310ab98931, 0x729283906a928390ac1e9310b39a931, 0x7ad2839062d28390829283907a92839, 0x73528390731283906b12839082d2839, 0xbb548390ab5483907354839083d2839, 0x83d48390bb948390b3948390ab94839, 0xbc148390bbd48390b3d48390abd4839, 0xac168390bbd6839083d68390bb16839, 0x9358839073588390bc168390b416839, 0x9c988390bb988390bb588390ab58839, 0xa354939073549390bc1e8390bb9a839, 0x83d49390b3949390a3949390b354939, 0xa4149390b3d49390abd49390a3d4939, 0x83d69390b3169390a3169390b414939, 0xb4169390a4169390b3d69390a3d6939, 0xb3589390ab589390a35893907358939, 0xa41e9390b39a9390a39a9390b398939, 0xa354941073549410b41e9390ac1e939, 0x83d49410ab949410a39494109b94941, 0xac149410a4149410abd494109bd4941, 0x83d69410ab169410a31694109b16941, 0xac169410a4169410abd69410a3d6941, 0xab589410a35894109b5894107358941, 0x9b9a9410ab989410a39894109b98941, 0x3a1820ac1e94109c1e9410a39a941, 0x621820005a182000521820004a182, 0x5b982000539820004b9820006a182, 0x6e1820006d9820006498200063982, 0x3b2820006e2020006da0200064a02, 0x632820005b282000532820004b282, 0x5ba8200053a820004ba820006b282, 0x6e2820006da8200064a8200063a82, 0x4c3820006e3020006db0200064b02, 0x4b90a00064b820005c38200054382, 0x4c10a0006390a0005b90a0005390a, 0x6d90a0006490a0006c10a0005410a, 0x4b28a0004328a0003b28a0006e10a, 0x6b28a0006328a0005b28a0005328a, 0x63a8a0005ba8a00053a8a0004ba8a, 0x6c28a0005c28a0005428a0004c28a, 0x4c30a0006e28a0006da8a00064a8a, 0x6e30a0006db0a00064b0a0006c30a, 0x64b8a0005c38a0005438a0004c38a, 0x4a192000421920003a1920006dc0a, 0x6a192000621920005a19200052192, 0x639920005b992000539920004b992, 0x6c1920005c192000541920004c192, 0x4c2120006e1920006d99200064992, 0x6da1200064a120006c21200054212, 0x5c392000543920004c3920006e212, 0x53a1a0004ba1a0006dc1200064b92, 0x5421a0004c21a00063a1a0005ba1a, 0x6da1a00064a1a0006c21a0005c21a, 0x5c39a0005439a0004c39a0006e21a, 0x5c3a2000543a20006dc1a00064b9a, 0x5c32a0005432a0004c32a0006dc22, 0x6e32a0006db2a00064b2a0006c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x40006dc320005c3b20006dc2a, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x94000000840000007c0000006c, 0xbc000000b4000000a40000009c, 0xf4000000e4000000cc000000c4, 0x5740000056c0000056400000554, 0x5a40000059c0000059400000584, 0x5ec000005e4000005d4000005bc, 0x61c0000060c00000604000005fc, 0x6840000067c000006740000062c, 0x89400000774000006ac0000069c, 0x9ac000009a4000009940000089c, 0x9fc000009e4000009cc000009b4, 0xa5c00000a4400000a2c00000a1c, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xbec00000bd400000bc400000bb4, 0xc2c00000c1c00000c1400000c04, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe6c00000e6400000e5c00000e4c, 0xe9400000e8c00000e8400000e7c, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f4c00000f34, 0xfbc00000fac00000fa400000f9c, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x110c000011040000108400001074, 0x11340000112c0000112400001114, 0x115c00001154000011440000113c, 0x1194000011840000116c00001164, 0x13240000122c0000122400001214, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0x13a4000013940000138c00001374, 0x13ec000013d4000013bc000013b4, 0x14440000143c000013fc000013f4, 0x14640000145c000014540000144c, 0x14b40000149c000014840000146c, 0x14f4000014e4000014cc000014c4, 0x156c00001564000015540000154c, 0x15940000158c0000157c00001574, 0x15dc000015c4000015ac000015a4, 0x165c0000165400001604000015f4, 0x167c000016740000166c00001664, 0x169c000016940000168c00001684, 0x16e4000016d4000016bc000016a4, 0x17840000177c0000176c00001764, 0x15d000017ac0000179c00001794]
private def sub_c_0_0 : List Nat := [0xe91780643f80640004767337300007fc4754767324760007fc4757314760007fc73047500047447547629d4740007997fd6d67d97f07dd0067db0007da7d97db7d90007b87da7dc7da0006d67b87e87ed7ef6d60007eb7e87e80007996d67fd, 0x74a45b00047574845a00045945a45b24245900047673573500047574774500002a7467320007fc75d73100002a75c06400075e77102a02a00047574575b06402a04c14015a44a02a0007fc3f84040b504c00006402a04c47f02a0007fc47577e, 0x1e54317ff0007ed7ef7fd43517f7fe0007fc0cb7fd0007fc0b50cb4637ef0007fc0b57ed00004e06645f47b2597eb00075e77133f0d04993f60690ef77e3f71487dc00002a40a77e00002a40977100002a0a50a741675e00002a40875b00002a, 0x1401474087ff0007fe7ff3fd4231ca1c802e0cd44147b0d10eb41b0cd0001c81ca33e0cd49a41b17f0d14430cd0007ff12b0eb0cd3fd42347b02e7ff0004337ff0f038517f3fd42344205002e47b7ff0007ef49a44a4573fd33e02e47b41f17a, 0x41c7fd8000008007767760004751408000003f54010b977800073046147d7eb0cd7780cd0007ff7767780004764797332031e243577600047602a7fc47573377677573473677273847977377447900077777677600002a77777877700047502a, 0x4920007fc7804910004904914922eb4900000f080242380380480580600002a76c80500047515a8040007fc76d80300047517880200004c80080145f47133e0ef49a0f042742841d1488010000eb38549a44a45733e02e43141f143801000442, 0xeb44641500041302b41400002a4134130004134144150a54130003fe3f603042d25b15e43280b0004038091ea46680a0003f74030b68090007fc49e4a00cb8080004757627620007fc0cb2034288070007fc76176100002a77f75f00002a75f, 0x1e529d44641f4600eb80f0004340d14474810ef41480d1e529d43217d47d25948d41f0eb80e00043a4711430eb3f941f02e80d0003fe3f63fb0a605180b4204474810ef06a41448f4734151c81434323f929d0eb47180c0004003f41e525a, 0x42380449041449302e2ec15d3f44474000b725940147d17d80f0004348083fe3f63fb42f49e4a080c75b3fa2030d142380e2ec80f43a1c843e8108110ef49780c0004138118110001790ea0653f78110002ec80f43a47180d17b46047d25b810, 0x49702f03080c42348f20340745114380240043c29e80b00002a40740700041306580c00006906a17d38447343247129e80b0004348083fe3f63fb49e4a080c41d80f0a605180b42044748106906a41447348f41580415d49341500075b3fa203, 0x81081217d38438680d40147b4460b70508133f48140007fc4754134790cb20342342714341c15a15d49049302b81300046049725d80c43c4738028048038058120004a08080d133e41d48080441449381000043449e4a08080a605180b47c460, 0x76376576441500002a7657650007fc76376300047576776700041376876800002a40f40f0000b61ea46680b0008083fe3f63fb49e4a041546180b75b3fa20342381444717d38438680d4014a429e43c47380241500080849e4a02034234342ec, 0x4d02b03105348281500080849e4a02034237301ea80b46641d1e380476949049149276875f76176776276676376576480b00080842f49e4a03fb3f624414880a4151ea80b40f46641d1e345976920342380449049149276875f761767762766, 0x3844a100080849e4a041575e24475b2033fd4237303fa42f14880a80b43481580d46180f43c41d25680e4932ec80b00043481580849e4a075e75b2033fd4233fa06b81444717d80d81640125a02e0b743c3f415d80d00038438648d816000413, 0x75b73020342380b43f43341c1ea80449049149275f76180276276376476576676776876976a14176b80a80c80d41447343a49325a80a0007fc02a41347549002b49378077f4a315d17848f80d00041347506506b4a14a51784a30004a14a24a3, 0x20373275b74520a24340702d44641f06749846180b1467ff3f841c41d0500681c80ea48043d43129d80d4650b680f47348f25641500041380f80f00015b25702b40380f00002a40e80d0003f54010eb25b47c80b00041575e80842f49e4a0244, 0xee4a049b76242f2047637697647687657677667eb00046147d7eb3fa75b7300cd40177829f29d7768018067ef49a44a42f33e8044684904914920d175f7618077624157632047647697657687667670cd00049e4a080842f41575e80a427421, 0x3843867307eb04c0a63fa0ee80017d4018010f042342702e81647b33e43525629e4904714140ba3fc3f71487eb00004c7ef44a45842702e14847b41d33e0d149b8010007300cd3843864a48027ef44a4583fd02e8040a647b4904923fa33e761, 0x4627fd0f13ff80a00005102f48480600075b04e06647b02c4207dc0cd49e49f8010510cd0000cd3863847eb77675b04e49947b05102c77e8014204150ee0cd0000cd3843867eb75b0a604e3fd4998080518017eb00002a45940a2048010000cd, 0x80b75e0a68148084a03fd3fe20345977181840314114843f8180000bc81746681800002a45940a1e381700020b0d33fb81400002a41680b00047b49f4842ed80a14880b40680280448e80a00017b14844180b0003f64054028028041ea47f48e, 0x45133f81581980844942781a81b00080c0f149881a0004137fc02a04d33f0514a049e0cb80742840820a81900041302a04d20940a45100024424245c0cd00073274575b0cd75e0a604e44745177102c80677e80a33f80149e8088183ff04e000, 0xbc33e47447844374b25617847f82100002a4757fc7467474591c91c814244445c1414344431e30bc20a4744782560b542382000041403148081c81e49981f00002d06744881e00047e48481c02d81d0004484210f181c00045c24377e0cd771, 0x74874a82082145c24240940a8240ea8258228230b60bc0314744784942568240000cc0ea46282500047502a41312c74674774874a45145982145c40a20506544182282342a15f82400044947e20482300002b04d47e8220004751464344411e3, 0x75e81d03181f42174874800002a41347574674774874a40845145912c3f582082145c2432054414311ca1e482440e4a174c74d74e75082646e75575475244415a17844a74800075175275200017e45849938582600047502a413459451746747, 0x4934233f881645706a38548d47b4463f53fa17e14241d81f0508218204000ce0b84338210003f53fa1c88204000ce0b84618210003f43f91428200004764134354432560d37334a004d80181f00012c12a42c74a00004e81b45c20577e0cd771, 0x42774a3fd0a63fa82782948d0f141d42214682700002a4764273fd42349345d0680670ec40942c7330f12564494738281e38290004704780bc42f4270ea1ea45882800044845782406847b44620582700047c46025d15e25b43b82400042774a, 0x14682700047502a41374a49315a41682a3f53fa82082b44882c82448433f20904d44949806582c00047515a82433e33d81f4421ca82c0000ec0f148d82b00047502a47615a0a782940973382a00025603043547c05282900047549342315a821, 0x49d49582382c0e906b4a549500041304d06546282c00002a4757fc41341649315a44a0e94a106548d17c0ed3f482700047502a4934233fd42715a74a8218273f50a682a41682100047502a49342315a82142774a3fd82741682c82a41d4223fa, 0x4f8300007fc46a0cb05049f82f0004044124a347e82305380882e0000a60a540b82d00002a82145d4168274958164570f03853f548d0694950007fc47602a4950a74097334790b50cb4354950007fc3f540112b74a0bb42c3fb4350ba0cb0d2, 0x41340e29e40d47783129f04d06b46148404f83200047602a73340e40a4081e883100002a0a60a741682f0004757fc41382149345d49582d3f540112b74a0bb42c3fb0ba82e82f0d183015a4350cb49d47904d80149500045044a20406880847b, 0x81683240845182449d4218230f106b4223f714645100047933e48449c45145100002a4930a682941606906a48d45738483200047549343515a8278304868300007fc47602a0b573340840e29e40d4771e844944e83214280843104f40e00002a, 0x49582149345d45175c40e40e00040e75e40e00047502a7fc40482e15a45044a1e30e977a7790cb46748620475c00047502a7fc49582149345d82f40e8300cb45178e15a78d44a0e94510007fc02a49582145d0cb75d78e47975c78d0e945744a, 0x47540947973340b40e45d7ef0cb0e943576d76c15a45044f4862eb20480833f47c0f006a17f3f545100002a4767fc47545d49382149540e40940b3fb73347974a0b57ef0cb43515a1c982745048682d0682043fa47b8081460ce0d341b40e000, 0xee18044747c47e20975d0003f542005247c43206a0694494731e873300047602a47540e40b45142302e4164097337347364793fb45d73915a73b49575c12c3f582a06906a4494738281e340900041d42214175c00073c41a4950004767fc02a, 0x40049112a0b875f4204028021ca45746317d0ec47c33e44176d20949644980c49600041304d76d0007fc02a47540e40b45142302e4162ec3fb45d40978077f75d15d1783f446312a73340900002a41643573312c12a41d42275c3f444415c448, 0x82440900082442012c41d75c1ca44482400043580b8208211c844440275c0bc0b843c14644980c0f117e47c33e46876d33f4988240004000b843b4781ca41d43c1e34490f14610d30ce44182100040940e40b45142302e80b2ec3fb15d8043f4, 0x15d8243f547e44905147c43206a1e84574713848270001c844440275c0bc12c42049643476d0d381a44947120917a47c82400012c42014644980c0f117e47c45146833e33d44249600076d33f4984510003fb40b40e45d4514232ec02e409496, 0x44415c44817b1804718231e343040900045d3fb7717304097ed40e4232ec25a40b02e80b40015d82412c3f582780c0f106944847c15c45105282a46844233d4510004023f60bc82a00040e7717304097ed4232ec42045d3fb25a40b02e80b400, 0x15d75d75c1c844482700045d82347e42240940e4511e347181e80b40005380842315d75c44415c17b44845100082347e4224304641413f70538084a04233fd75c05015d40045100040e45d77140b7304097ed42302e25a40015d45141d42275c, 0x25a3fd4677fd82f45100049d49c33e82f00040940e45d02d44f02e25a3fd82e82e00045145d82347e42240975e40e80b8270533f48084234272ec12a0b83f542043346120917d47c82700045145d82347e40940e80b0538084233fd4272ec25a, 0x45140940e45d82780b4a380c06b4a14484572eb82e4233fd42741d75c25a44475d1ca8270007fc0e982e00045142240975e40e45d02d82e44842144f1e306b3862ec25a4783f744777814682700042240940e45d82345182702d82e44f1e302e, 0x20582700004e0cd77145c77e20524381b74845103144806b06749974800040975e40e42245182783002d81e44842144f45f06b3862ec04f3f744718014643377845100082745140940e45d80b4004a380c06b4a144845715c82e44475c830000, 0x43383300004e7482090cd77173274582740e48406720a33d45248649a80406882e3f883300020983047e06b80c4a34488324a502d3f80688278300004a14a582e83200020975e41403149444880406b0674628271e802e80d04c83000047b446, 0x83500020975e02d81e42183433d0d04993f581c1463f78340002098344a44624991e833e40149b48514680202e40683400044842181c3f718014643377883400073274504e0cd77174883020975e47e83302d42181c4483f71801463f57780d0, 0x6525e0cb8234678390004757fc41302a47444a4234501780b577a4a14787790bc29f25e0cb3f649448502b41640c0680a504f4a44010ea1c917f41946017933f44183800047502a1407ff40a4084011e883700080280483583600047f44a20a, 0x46e4a53868390007fc47477a4234780b583800047502a7fc82a4740bc29f8394160a54017ff44a4238381780b51ea77a42145d77925e0cb48646720477a00047502a4137fc29f0bc82a4740a74017ff44a4238381780b51ea77a4a142145d779, 0x17a44120a00002a7fc47547482a4160a583783815a49074778076c74677f76e17876f7707ef3fd02e49383943843315b04f47b0674574a583a42f0ea45824420b3fa4410ba1c940176c00012c0d33f54411c983a0000bc29f42f4271ea4580ea, 0x41c12c0bc3f53fa47843304f0d349f76e0f146f17944344120a47b02e02d42344820324440a20a00002a41606820a17a42345725602e20849346047c25c20a00002a41649906806749b20a45845724476e00002a49f2031e920a45940a460141, 0x40142f0cb0ef0b548644743b16040a00002a47520a81782a4160a58310b645d4251401e20bc43b40a00002a7fc47541647476c04c20a0b54350cb05078e77277949f49c78d77377b77477c80177577d77720a00002a47476c04c44482a4160a5, 0x43b44e0bc29f42f0d20d200002a7fc0cb78e78d0e90a502e02d48e3864608350d23fa0d20007fc3fa0ba12c0ef40142f4604470b50d20d143548616042500002a7fc82a4160a583120a0b61e341e25740a1ea2444333fa04f20b0ba12c49f47e, 0x20a04c0b502e0cb4904932570b500047602a7fc0b582a4160a583120a81773473625673843543b0cb0bc41c0cb00002a7fc82a4160a583120a0b60d225749442b25e0b543b0b500002a82a4160a583104c40a20a8170b64494504251e2243435, 0x4528360b51610d24034011e804e0001ca1c80d20d200080b4434064410500d20004441413f74030a50b500002a82a4160a520a40a0b583740c0cb45044a25706849425e02d43347b04f0a500047515a02e4904932570cb00002a82a4160a5831, 0x4e40777175e75b20520a81b40a40a00040a1421ca44140a00075e80b3f54011e440045f46817b0ba44842203140a00020520920a1464011e81e446820a0004344411e81c840120a00073274545904e0cd77175e748209830833834827067448, 0x80c46e7550bb00041375474800041375073800047574d49c00077175e75b81b40a04e40724320573274545a45b3f54011e440d46874b29f0ba83642843b0bb0bb00049f2434344411423f54011e40ba40d42874b82e7ef42500002a40d40d000, 0x1e540f4697ed1e625642342500004e40777175e75b2050bb20940a4011e81e44680bb00014614244140a00040a04e40777175e75b24320580b73274545a45b45981b4250bb1428264001e480d74b83674c44449c74e73875275174841447e, 0x4990ec42500075e80b05175024240045f46814382a3f640242225e02f4474203840d047d0d00007501e54021481434417500004004681431ea40275000004e4070bb24275b75e73274545a45b33d33e42540040d14374b44280280414444a74d, 0x45b04e80b4070bb24275b75e05174d0d01e540f40274b1433f444142575476c44742076e7dc04e0004474200eb76e00005102f8062ec2eb48648e05280204c76c00018047e49902f38444775400075e1e540214344149f4254617fd0521803fe, 0xbb4770d073004e77140f0cd29d75b46006941000002a4100d000073004e4594748171e345c0bb77140f24229f75b4600690bb0007304744591e345c81780c75e06b75b80d8320cd24329f1e442844846140d03105304f81d0bb00073274545a, 0x45847742182e25c42812c0b642a4250000cd77175e80d04e4591e80d04620bb76d14614143e41000046c47729e43c4738020bb00006473173073274573573773973b4590bb0d047780c41075e06b4a375b80d8321e429e49545c43c141064000, 0x4154604070b841f02c25942047d0ee06400073006441075b75e40f77173274504e45c4491e502f41440d4774474810a629f25e06676d43249449980420640547d17d4050004104254534100000cd77175e80d47441045c77e4492431e4414031, 0x42377675b0cd42124345c4854351e940114641d4430d345300077620705040742500002a78d4100007fc78e40500047904e49d76d8010d00004747300640d081706400073006441075b75e40f77104e4594744051e346247776d20b29d1e5, 0x1433f64020ee1e545f4712061ea47d44925e40f00040775e77124242044704e73274512a12b3f63fe14306a4001e50b740f43217d4721e625642340f00006404c42347904e49d4590a675b0cd24377145c20449f42504f48644345344216146c, 0x76d41147b73503048645020773700029d29e4024781481e343473500077140780b73274545a45b4594021e540040d47774b74c80c49c46d75574e74873875244480280414444a7310004494711ea47700040775e77124280b44742006940f3f4, 0x6442347904e49d04c46c80b40776d24349f75b42540f47f48638502f47c46c00075e77140780b04e40f02f7311434001e573747e44948d20b25846143246017d40f00075e77140780b40f02f7311434001e504e45906980c46049729e258, 0x4594324601c906673743643100b17d2073f748e44612c2eb42000b00006475b80b04e46006643273274545a45b74b0a604c80280444a75e7718171ea40247814817d7ed1e63f748e3fe44612c2eb42073700045946240380120b14814143f48d, 0xb4200f102c48e44641f0660ce46046125b48d00006475b75e77173274545a45b74b80b0a604c80280448f48d8171ea4787ed00b3ff25c0ba42000b00006475b80b0a675e8177711ea4787ed3fe40273274545a45b74b04c80280444a47f04e, 0x48d00006447977e0d049f40541048d82e7ed47f44a42504c41281783747875e1ea77148d0000d049f40541047942346c80247f42548d75b8377ff4124011e948d0004230d049f40541046c80247f4253ff20747977e80b04e75e7713fe0cd12c, 0x75b0cd77140724380b45944845245703180282e45142742312c3f514282040082125a4520000640d049f47973274580404c25643505042548d75e40f8297713840694724624581ea7370000640d049f47973274580b48d80425604c435050, 0x73775b7540cd40e77145741406b75146245876c1e373700047547415a25643976c00075b0cd77180b45206b40724373274504e45844a8042ec47c74d7541424011e81e44717540004003f41e425a40117d43b0b825942175400038538445774d, 0xb825a43b75400006440541073782e47973274580404c0d049f25643542548d45945a45b74c49c74e73804e49d75175376c41a74875582c1e30b64287530000640d049f47973274580404c25643505042548d45940541045a45b74c49c74e738, 0x73740541082e80246c46c0000640d049f47973274580425604c43505073775345282906a73700006475b0cd73274545a45b74b04e80b40741424340e75445245200024375482e47c4232ec75400024382e8024274230ee3f514282017d400, 0x77145945a45b74b74c49c74e7384474200ba42e41475149443614315c40744606677000046c73748d47904e49d41475442e80c0f14a576f00041382275400006473746c47f0d049f44a42504c47920745c48d75b7ff0cd4017711e84a3462753, 0x45940541073274545a45b74c49c74e73804e49d75e7713fe0cd76f75148c49482c80c1e31ea00b47e43843202f1611c942012a12c41b40500000b75b75e7714591e329f77002f47e82320b46600b00006429f47829e7327452567ed75b75e402, 0x7fc76049d00006404c48d00046347f40546c0000642564050000cf0647ef0d00000644790d049f48d73746c47f44a20742545c40775375e4057717ed0cf0cd41141f1ea02c4624470690cf00006473746c47f0d049f44a42504c47920745c48d, 0xa51e240146514533f8084664a00bc2034271e200073029f0ba4664783f50d31e27ed1454271e20001e820946576f0004267697660000640cf7667640000cf0647647600000647ed75300080280480380573700048d3fd80477649249d49f000, 0x45e47449e46529f4664787ed29e46473080b3fc04f0ba0d33fa3fe0a647400080c7724490ba25c42073000033f8084a049e7307720510d13fa49e00041342202b04d81948146525c77200080b3fc77e0d12033fa3fd0a673000047976f3fc, 0x20a7730000cc0ba4684621800ef47d47c33d77200015b1ca44473000077643575342340549049175f49276176276376076576476776876676a41d4430cc4404a076b0d30ea42720b49e44941449e0003fc48d80b0a64434038090cc1e247449e, 0x75342340577349325a48d02e40080b2ec44444015c82380c1804a544847d14842877206a47c4472087720001ca4013f577277200043575342340549048d41415b73080b4444400a602e1614013f529e25d7723fc14842744812a0ee41f47c447, 0x6480380574b73245b45a77900002e25a15d40077700046c77349249d77500049175f74573273782e77377400049e41a77300077643575342340549049149275f76176276376076576476776876676a49e77377214176b75c4490ea49e000435, 0x80477b77c48676d0534a077b00041403149477c0000cf0647ef82e4a180c4a40ed7ed7fd43517c3f406877977680380580441140b77b1ea44941425e49477b0000cf0647ef82e4a180c7ed7fd43580380580446282c4a048320b41444977b000, 0x7ef82e7797767ed7fd43580380580448645040424420b3fa4694850f012b02d44742c25b0d14604040000cf06477b80b7ef82e77977680380504c40e40400081e02d44f80402e04c4043f825a82e46b04c0000cf0647ed7fd4357ef82e803805, 0x6477b80b7ed7ef38506847c46041225c7340000640cf40475e77b80b7ef82e80380577946b73673973b7ed7fd4358044a146948502d25e2ed40341216106844647b4a417973c41977817e44747c20547600047673446b0000cf06475e77b80b, 0x82e77977643580380580404c02d4942574781ea29f3fc4010a51c91ca44177d0000cf06477b80b47604f40475e7ef82e77977680380533f73447b45f4a404c20b3fc77c25847c0ef7fe3f57340000cf0647ed7fd4357ef40146017f77c0000cf, 0x7ef82e7797767ed0a682d40c4124111ea4040000cf06477b80b7ef82e7797767ed7fd43575e40447604f73446a77d47b0ed38517c06841f44140c77f4011e825c44717c00040a15f44777f0000640cf7fd7ed73446a77b80b47604f40475e7ef, 0x7fc7837340004757824760007fc7812050000cf0647ef0ed41f2054474200f00ed0000cf06417c77b80b7ef82e77977624282d40b77c0688272050000cf06477b80b7ef82e77977612b0ed42047b44620524277c82d0ed0000cf06417c77b80b, 0x80380580446a4867810ed2ed49444f4852574781ea40c0680a647b77c33d7810000640cf7fd7ed4357ef82e80380580448646a4a175f20547673477d77f78029f25c47825778942a42912b78100041378878000002a78677f00047578477d000, 0xcf0644040ed7817ed7fd4357ef82e80380580420b2444694853fa25b0f04477820000cf0640ed78117c7ef82e7797767ed7fd43580380580440177c33f4852ed15e4504093f624474a3fa0ed0000cf06477b80b7ef82e7797767ed7fd435, 0x82e77977678240b06844647b4097ed7fd43580380580444f2ed3fb45d7814040d312c8084203f500f17f47c00f0000cf0644040ed78177b80b7ef82e7797767ed7fd4358038058047823fc40c06847b4462422063fa4694850f00d125b47c782, 0x47d2080d30ce43444125c17a46040b00040e0ed2440ed00014615f0ed17f00040e44e2420ed0000cf06440417c77b7ef82e7797767ed7fd4358038058040ed7824093fb44f2ed00f3f73fc1614027780b914642000f0000640cf7ef77b80b17c, 0x43342f0bc06500044d4940650310650004130b61e342b44948c0650650007fc4a148c0e948c00047544d45914044d00047502a82a0a50a777a8384781407ff4084011e90a700048241477e4031e22571e20002ed00f41d24214541f44641c0ec, 0x680658270a70000d304d0bc14546140e17d25c46006500041302b0a582a04d05380843341c0bc04d00041302a4750a582a4a306515a49074702b82274647e4491400538084330bc1ea42702b00041382a0a54a30a70b606525782247e053808, 0xed2ed17f00f24420945d4270652040d34034824140650002ec00f3fd0303fa0ed2ed3f516017f41d4274480a74434340bc25c1e241449040543b1c817d44146033e0a70000d20a51e20000ed2ed81c45800f42717f3fd0d31e276d80b403, 0xa742380449175f8024903fd3f50a680b41449315d40025a46373340b00049049276876176776276476376576017f0007761470cd3f577175e0a70002ec00f3fd0303fa3f517f0ed16041d40b45d4270a70654341e30bc1e2478414405490065, 0x3f57470004200a73fd42380b02e80449049175f80240b1c974642745720a4284580f120a0001463f740302b17d47c82720a0ec41f20a00075e0a680b40041448c40946324405245847c06974600006448c48c00025625a49049341448c000420, 0x45849b0110110000cf0110110004751ca17944417e14014714642342815a1600ea48842f1784080f14572081470004751ca4331c917e12a0b83fa43114714633e42342815a1600f148849a17840800002a47540844714016042314000017e0ef, 0x47e47315a1470001e376f15a0002441454584a34023f60b81470004200a74233fd80449049175f80240b1c974674573217f76680b02e20a24424214542845841f0a540374747c2081474084a53f601101100006747b44682705004f47c4a0386, 0x46341280277b7793fd77620a0004634358028037798057768044231780004230650110a70004200a74233fd80449074549173275f17f76640b1c901141414749348c02e4000110001c980449175f80249041449302e8204001474094a3449754, 0x76641480280b4030a67464284580d10ef47c46025d40b0000a72044a020b33f42745743e0ee14014674600049117f75f48800073277974580240547f40b00075349040542348377676d80140800048d20a7533fd49f77647f77980220a00048d, 0x14212c8044050654814140ed02e8208217650000cd76377142842775e12c3f576400077624345c76300040549f41d76177749376200041d3f780441449076100017874676000077340b74600020a75340840b7764230a740577749148849375f, 0x2ec47301180c0ef0d149776f00040343476d33f05381476577642340548c49049143a41475f1c844917f43e81176676a76b76800004e77e76575b76744906980c49776500041402f48176700045c77e73274504e4590cd7637644274233fd428, 0x77b49f43476d77a40548c81a49043a47141417b49347d15c77a00040343476d42f76841576577642342740548c49043a4141c84930512ec1e777a77a00080e42077a0004014320a605180b05100040343476d77b43c80449049141475f493802, 0x3048645020741100047e44982320b4614150ec78d00006980c49778800017d38443247129e78600043c47380278400006474e78300006474c78200073245b45a78100040343476d4a076f48c77a43a46117b47145f80c38633e49777a000403, 0x7674603fa1e976700004e47c78876775e77114878d81248f76700006473274545a45b74b82e8023f804e75e0a606a77140747c46014341140029d78d00080b02f40f75e77140704e4594021434003f478d06980c46049729e25876d411484735, 0x25b77847c00d80600047500d00d0004030a57dc0d27dc00075b77e8178012091e84657dc00006473274545a45b74b80282e41d3f806877142742304c81f47b05078e00043e43d1c878800042377677980201148f2ed78600077b77676504e786, 0x6473274545a45b74b82e8023f874c49c74e73875178d45206875b0cd77104e14141d78e24344602d42144881c12c3f57dc17d41475446047e4971e805300e78e00080629d29e46143343c47300e00e00047500e00e00043a471067448461, 0x77145278e77e40d41404c40e04c00004e45c77e24341475b4490a606a14447c40d00075e7714074111e54001433f673274545a45b40d74b80b02f40f04e45906980c46049729f25b76d46843420647d0f10ec42242c1412ec44480214444a144, 0x41449377744441a41142c0007683f841100040343476d4a077b77a42377673245904e77976574541578112c81a78249c78373878476747d78648d42578804c75148f4143f800006473274545a45b74b74c49c74e73875182e8023f878d75b0cd, 0x46802d00075e06b1e802d4343f514602d0004624680b71e441f25802d47c44838602d00075e40146014640a4417681c917a41d49906b06b00081c80c06b02d4a544638506b0004413f74030a51e81c84017680000cf7fd767000405490403762, 0x2d00077175e75b73274545942342780440577a1e81e34014781460bc41d77a00073274580445943446214176844477a0001ca40a1803f544812c16145176800048d0a606b80b06940a00006482906b00077175e75b04e02d40740a4321e81e4, 0x17d44646102c0ce01141b12c41b00002d24475b75e73274577904e4597674344621411484444023f680480242320740777a46043217e77a0000b942025b02c48e44641f0ec77a00004e76777175e75b02d77a42548d7ff4321e81e94624124a3, 0x74504e45976777a1e31ea40247814840542342520748d3fe40715e43200b41b77047c0113ff0ef15e00002c25c41f42e82b0ce46141b0004077327454591e347840575b75e40278d04e41b47c46015e00b25c48e42e0f115e0001c975e402066, 0x2d24475b75e15e3fe46043241b4077503fe0000a606648d4991c917e44141b00024475b75e73274577904e45973545f4314681e31ea00b4024783fe78d14340548e46f40715c80c0a606680a47c3fe00018017b4413fe00002d24475b75e732, 0x48414402c02c00075e06944949946202f06676e29f3f440214306600077e76d45c04e41b0cd76314242342842744112c82606547c41b00077e76d04e45975b41b47c02f82348414402c41b00006941b44949902f17a76e3f441b00004e459204, 0x40144700d00d00075f77f20575047673476e0000cf4764760000cf77d75000043c41d2ed25e41b47848e73500041d43c0b648e00042f42a12c41b0004233fd80440a06b45806a06600077e76d45c04e45941b43276475b75e77106647c02f823, 0x1453f506b06a00d00049040543548d00d0cc0108110ef48a00d00049040543548d77033e47c43217d06a38514547d45675b44c0100100000cf01001000048d4994413851c806b40177000078949047a4814820ea7800d133e05220876e499441, 0x6503012c40142742f41c1451c848e75b47876c01046b73673973b74144b1e540043105000d00073d73f73b0000cf73b7390000cf73973600006473646b00006446b01000049042340543c41d48d41b48e47876c8280bc29f42741c1ea00d420, 0x76748d0b64780bc29f41c1ca4014320523fe0004591e514120700076702c7651e50007327454597673fe77e45c02c2074233fd06680440505075b0cd76442782014282140041400d0b81ca43b02c00049042340543548d41d43c73500d25c2ec, 0x7644288041e345976617f78e00077077b77a7764234284051e317f76677d0007324597451e340576547f02c77a00077b8034a177980580c77642380440576442f4261e342844912c25706542a77000048e4353fe4281e345d1481ea43b764000, 0x12c42306501177a0004637ff77645902c1e37657ff00077b42f80677a7764261e342845880c0f14a58060004357ff77645902c1e376580600042f4261e34284580bc0f14727ff00077b0b677d46378e77645902c1e37657dc0000b677077b423, 0x17e77880700045977645545406a80700024414115b49044c7ff15f80600040548d14841c43b7781ea06b40a47306a7ff0000cf8077dc0000b642f12c80b8170a50a67763f53fa42314502e06540e41b25777d00077b7dc42f8067ff77a77d776]
private def sub_c_0_1 : List Nat := [0x4233fd02e0cb49343540580700081777680b7674233fd02e77d49340e3f74288071ea1484338070007670107767dc46b42373640573980780480700042348d41d80749545d14180700014820b44443b41c80680747e807000179141244454807, 0x1ea25747844f0000cf0647ef82e7797767ed7fd4358038058048090f047c44720924446a48645d44f25e1e34788090000cf06440417c77b7ef82e7797767ed7fd4358038058044203f524414645d40944f40325e1e347880900080781777680b, 0x7ed7fd43580380580445040417c44d4942ed42a0f012c47c4473f63fb0120d114546946a40129f01200081777680700f44f41680700002a41645040c02e4160000cf06400f7ef82e7797767ed7fd4358038058048092eb49444f48520b46a486, 0x1e973202c75b74578d40547f77d00041d4441ca48300077a0cb44d0008178077762574900cb4233fd40580477d76442841e1e30cb00081777680b75376744f01243548340c0cb0cb0000640cf77b44f3fc7ef82e4a180b77977640c0684a40ea, 0x1411e800b3f780c00b00041d48377d77673245977974575c78115b78275149c73878348300048341d42342814145942676945d1ea47840549117f75f77d00041d44443043948343777d42342825d1481e84204474514270ee161448483000776, 0x4a31ea14840277d00048342380449042800b4303f776175445149380c2441ea2ec46f4473863f700048300b7764233fd42880449175f17f7661413f77614514931ea02e15d47840048c00b00048373245904e77974580280447f02c76545e465, 0x48300b4303f777673277902c74580247f76c00b00000b4304834233fd42880449049175f8023f777d80b0a680942745780a77814614080d0ee3f700001116080d0004384781ca4373f525d1e80ee44780a0001ea148438809000414754451, 0x45780a00014617e14077d0000d044d00b48312c42f48300077600b49e0ea0a70ba0ef46e48300073204e74546c1e502c48315e43e78843d4441c915e0000d020743444d3f748300004e00b02c76546529f1e847846675b29e75e46481415e3f7, 0x6744624204f14040180e00015e7760d046349b0a748380d4274343fd0a677d80a2444013f604f80a00049b46315e77644a25d29e44746838604f49a04f0004340d015e7763fd0a60a712c42877d40177829e46880a40243304f80d000180148, 0x7fc00900900080b4013f512c8128120008120b73f43f981381200077676742346840033e81347c44e2ec81200005002e4844840007740d049f49046377577749341480b0a67457327760a776042c46280a80d3fc42f4270ef0ea4a51803f6, 0xba74200081a49841c18073f0004490ea76b4a177649e76742301046b76a17f40573673973d73f74174274340a8170cc74447a73d0004497470b677649e76742348d48480b8121ca41c43b12c3fa82082100914249644e2ec817000064009009, 0x4633fd44a14115b42849373d77773d00077648876649015b14144944e17942f4a50f173d00077649e76742348d4490ea4a173d45d76917f40540a74745424244e02e2ec4163f947c33e20873f0cc7421ca41c43b0bc0b846844e0004013f5812, 0x1ea40547881900074373245977904c74582e80281217800b4050a582a48649403103100044441c48d17844240574440d81200042347f77645940d14140d00044341d0d374400015e7760d049b73d4434340a74837430007760d046c488766490, 0x46b74173673b7394320004900ea40a74748a2ed48b0f118041c48b0001440ea3fa0ba0ef46e81e0007670520691440000a680b06914447c77603042306900004e06914447c14400005002e06847b81d0000bc1ea42781b00077642376645d488, 0x47e81f82200042341449043240542f4780bc81f00042300d48b4904054353fe4620cc47843212c0d306548248133e48046425943200049042376c40547800d48b4353fe4620cc48d42741c1ca16148233f4814322ec0301e748075b20601044b, 0x40605206982b00012c0f13f50a746f40640600080c80b8291ca1c844340644105040600080c4441790a540382900000b82382647e8230003fd00b43241480b1e20a64018260000ea0f146f82300000b7764237373fd42f42749e24481d81e80b, 0x8230007fe1ca14541d3fa0ef8230004040d07fe0f03f57fe0000640cf7fe7fe0007763fd42381d80b80c48c40546d48838576a46e42f29f82b8220007764237373fd00b81981b82212c0654201e882341a14144381d82b80b47e81f81b0003fd, 0x77e7763fd4230a606502e3fa41b0ed15b83000045942677682d0007764284233fd81d80b81f47e80c14482244443948c43646d1c83857428220007763fd42381d80b80c76b82247829f0bc82342782200042f0ea4a146e80206a0ef41c3f5823, 0x42f8300bc83481f82a47e75e4068220004231784054903fd14115b1ca42844949383112c0f102e25a8324203f540083375e4098340008332084428330001ca15c3f547d06920883300006947c7478320002ec06574a83100082d14142f12c80b, 0x3177683075377b00f44f4354163fc02b73725e03100017877b17c40444f3fc8350cb0ba47877c40125e0d11ca1c848544133d25e0003fa3f51ca1454033fb0bc0cb47883500003177674381b42373749e82282d83000077642882277349e443, 0xa74834343fd01046b44a83049077749341480b0a68368374284271482443f604f43717e14083800043044a0d012c8250ef4274a546e18025d4384471e783700042f12c12a3fc4171c9778438161180148448836000736804739495830000743, 0x25e83700077980282e45944478d75b0cd7721e502d77200041a4441784431ca7724011e977200015e49b0d07767730a74834343fd01046b44a83049046377749341480b0a683683742883877d7784381801484578360000d015e77646349b773, 0xd048876644d00b49a49a00049a4582044a020b0d342749a00049a0d342f0cc0ea45e49a0004a049a0cc0f142f49a00003183677277683783a77380203100080377980577683883042383a00001046b83800075377b00f44f4354163fc02b737, 0x82717d47c17d00040343476d41d4a083d05342f81449e76583e00043441d0d383d00020446620b0d342783c00047442f0d30f14614740000cc0ea45e47400000b04d3fd29f0bc05142f4270cc1451ea4741ea00080176d83b00046c745732776, 0x77649049148875f82e7668270cb2571e376d4284490b642f0d381a82700077648849175f82e7664233fd80249000b1ea04d47483c44941480b81d77349e17d42f8270004233fd83444383e41d7440bc12c4a046106542076d80b0a602e0683f5, 0x1215b80e00017842340840502e15b49380e0007748044054357740004907740d046377549f77749380e03125777400003149a83f84045977904c82e04d00b03100049a77682783717842340584000003149a43083b77682783776c42383f000, 0x2eb25b47b46038584300040548c4904714143854934492ec42047c20984200083f4054907454147324934497762ec45742024484100077b42348f7764142ed04e48183f00076f78443c76180448976100020a80b40380e75300f44f467416, 0x80c01112c3f641581544901100040343476d49880c47d3f84334a077b0140117862ec2ed76f40549301100040343476d77b48d43c84184242377642504e84348101401400077673274504e42047c1e9243385465446471014014000064014014, 0x43380683142044712a74a0ee02e47d3f425947717a7ff17f48945c00077645904e14175c3fc45c15b76d24348175b02f38400076d45e80c42376140548c49046447143a4144932ec15d41d83e33e47c74d38420b0110140003f840343476d498, 0x49080443242f41b12c06543200076d45e80c43077642301414142676945d14848880480645c76178600044914145977647745d48912c83142076100044947e20b41576d48900014124445d47700041c44448d38442342814145976945d24420b, 0x681794a440800075340d80377980577640542340d00080247f40577749049380f40d00043575383e40880f40d40574549149373275f02e77617f49e80b76642f76d75c0d34a040800077680e77b43245e00077642376d45e80c786428449414, 0x2ec47c84400014476777680e75b02d24484100077676304e75b06980e0008037798057764054237860007677764323fd42380b81d4a00000d047f46c49f77474574373249a45e40840d00040840d4638028034a177980577680442377b80b403, 0x29d41f4612421432064473f42ec06847b8450003f941f02e41f0003f54010b70b700076777680e02d14802d0004231794a114147742676945d45545448880217e7ff45400046278680248d84142381d40580b49080c48c41446846d49333e385, 0x8480004597654301418470007677764a03fd4234344628447371444784391794547dc74746e29d46833e47c06525b0b981c42f41c44e48b84584600046214476743402d4231801ca1484280ea4a51e574784546805080b7424148450004010b7, 0x17e44441c17948a2ec06515f74a46400044a0d045547345840514148842676945500044a0d01794544a545576b7dc1800f141c42f80476a48845500076784604e7791e502c80243084746548d84843440329e01446442501400077920780243c, 0x74a44580b82505002e48044500045977642642348d41444581174a0302ec2ed40176925c74a00045d44544b82c48248020676900044545977642642348d45d44c2442424284584560b682538546248106b0d13f574a00077642844e4650001ca, 0x18002d42340a1443f584542744812c16145146400049040576448e46240a46474a3f54014270b976843b40a00049044540548e7ff4280b646240a48b8170cd75b74a00045977642642340548e01046b73673949549e48d45d7ff4284650b680f, 0x14481e1453f54010ba0d200000b3fd47e75482680b0d20ba0a63f50d200042300b8284054908393fd12c0654200a782b45847e1e841480b1e20a64011e80000d015e7763fd43446284518045776800044d46474a00076746243448d41a4441ca, 0x2e06747b02d0004624a547280c29d80b4680504720004620b929d3f64684a305080b0b90004621444013f576743418002d42380449049175f8024574728450b942f02d0000d015e01046b77644a8304903fd44441a74a43076800b1e84270d2, 0x77d1407dc0b90b90007674624341448414230a780402d74549117e1ca16014073275f47c14648880233e42876612c14742f3f680b0b902d00042302e47b0674574a52440ea4580b900046202d1443f54010b94024a380b05080449175f802472, 0x42345581d47200043014716000076702c76d7764034231470a78044887662044280cc12c42f14700044441a0cc42820414845d1470000d015e7763fd44a01046b4624344551440d283002d49077749341480b05080d46842f29e7684013f617e, 0x48c41d76d83d12c81a42045847124420974d47c7680007670140b916047275477643245540301400073204e4a374548f75400074a47340548f83f41449448f00080c4a549738674a00045940380177e4301414a300076702c76d77680b4033fd, 0x44a3fd42c40549048c41449377702e76944440045847115c14817b4484480000d044441a1804984577690003fd1481804280cc0ea4984a533f49706a74749800077644a4054900d03fd45580f4037624937772ec76842f41c41141100042343c, 0x15d0000d07763fd44a41114742c44880b02e05047b43d77d7ff1c945805143e20925d33f4477eb4110000cf7eb7eb00076742380449175f8020a714780b40305043d1c943e33f0d143f4281801484577ff00076944445814817b45777d0000d0, 0x83b20774548f40374a0000d077644a41147342c45540376d80c74a4a544838641100033f40376d43c76f0a74288102092ec4474480004730d03fd15d76943c42c00014776742380449049175f8024737ff41480c4934a52ec15d38647c43d33e, 0x74a73204e1e502c77543e7451c980448f43d4234037884257eb3ff7ff0000cf8187eb00077645904e77e75b14640143e1e902c20446a78800048d77541114704e77d77500076741a44443e7881ca1c842540348e43a42348c77d00041173204e, 0x43842f4270a781e0ba1454018110007430d015e7763fd44a44d00b1e882842f42740549048876676a76b81145847e14124441480b0a50a60503fa4410ba1c84012440007673fd81077644d3f781700048d3fd8027767798100000147670b9411, 0x6474b81e00077b44f3fc81900040d4414410007ff43744100081776744d00b3f781177645842382883981940583c8184902440d21e84140a742780b0ba8090504374411c943700045847e83c81800076700b3f77768393fd1444742441e80d2, 0x77645978104c78281249c75178373884900074549173275f77682e42384600077447f43544075377383b77283f0000d082e82c00044180273781e42374977682b00082b74974900074945b74900002a74974900082b73282b00074545a82b000, 0x73a73a00044181982b41d81004e84b84d02c20784e84f00077d01484e0003f784c84d0004591e51e384c00044174981e80282c49d49217883f84940584b00047f84977984a77617883720a46a45e40884900075378684a00047f84682e802423, 0x4a185014476784120745442874742340a42f12c0654203f548a1ca7300ed4844228200b825a43b40a00041c42212c3fa7634230ed41683149642200042842340a44e80f40a00048d8020d03fd49f77647f4591e514185000073a73973a0000cf, 0x4728510007ff01476744e46248480202d4a141280c85000078680248d43446244e46477680e45977214148400046243478680248d42340549074573277349e45415b42f82d42849317d83125a44283246833d46400040a46444e000434462179, 0x4932ec15c75c73f85447c38547180c38676b01176a83d42f85500078680233f0d10113f88420f141c85400076d49080f4937612ec17983273f33f73f00048d44477d15c33e33f47d45f17b15c00085346b853000010853000850851852000147, 0x76642373782781b82285800044176782b41a81085201484e04e77685385585648e8570008507ff76742381d80b76d01444477d8301ca0524903f54140d14514281488560000147ff76777642373744e3fd81d80b76d40548c490488400414766, 0x49573a85784d77685373617f85d7661e30b642885700044185801485c85d00085b17884a85c00040d20a85980280b40385a85b00043583f84940502e49049315b85a00020a40d77b17878680283f849405745732776464432408859000776488, 0x84f86086181900077649e43575385c00b42882d1e386100076785e7dc00b85f1e386000077642344d0cb77080242676676448840585f00001476782b85741d40a85e00020740a45c40a00077642814145442645d45c14845c00076782b83a41a, 0x77483f0d37784851c925943684700086245e77983b82e80284783e83e0000d046c74573243273d40386200086182c4a486100086077b80b0d006886100082c77977677b44f40c86000040d20a85943446a80b85a75378680284f00081982b, 0x8620d073786300075376743586200084780380573984700077983880380573684700003185985c85b84f7fe8614a283e0ea73e74000044184b85377484673673a73e74044f3fc00f40417c75377647874145d8473f683512b41742414373e, 0x86382b49083f1788494058670008478638668678688648698630004942ed16142a41912c86900000f82c77977677b44f41686800044f77b3fc86700086577b40386600082c7797760d076783786500082c84786473c847000863767849864, 0x76375b8600007767634591e376300077642373783800b85881f40571c47874129f0bc1ea45d47e82373b00000b73640583073947873b0bc42f71c0008603fd71b00071a71b71c3d671a00086576784f8650000310cb77b84076d4597651e3840, 0x12c7dc82100077b76342377077a80248d43582106802e05047b76300077077a80277b7648214262571e341b42882100077077a80243548d77b76442f41a42675c0bc12c43b4207338201c882182100077077a80248d76386044706a763000776, 0x77077a80248d77b49074525773277617f7661e34284490b642f0bc12c0f14204610ce33d8200693f586b00041480b25703176784d82181777686a42386a00085081d43786a00076781743784d77682742340581d80b73b78e76385f42f0651e3, 0x7b86ce6ca0006c86bc6db3886c90007f56c86c80006c86c96ca3996c800070a70b70c3c26ef0007b800300300071a7b86ed6fc6cf39d6ee0006ed6ee6ef3ad6ed00084b77671b86782b85c17842381241c86a0cb48c49383145f02e86b86c000, 0x38b6cd6c23973c03ee6ba86e0006ee3b83cd6fb86d0006c83913910006ee0037b800479a79c6f23e23d970b70c7f500079e72570c0007b86ed6ef3ba6c93b172d3b83f06ca6fb70a3cd6cd6d971d39f3c86cc6d83bb70b0003af3ad6f070a000, 0x86e6ac71d3e13ed86f3ac6ca8706f56cd39e6cc3b33bd6d870b0003c23c470d8700000037b800479a79c6ee70b79e72d6ef3916f06e73ae38b6cd6c23c43c86fb86f0000037b800479a79c6ee70b79e72d70c6ef39171a6ed39d6f086d6e73ae, 0x7b86ca6fb70a3a739f6cd6f43c38720006ef6ee3917b86ac71d3ed86f8706f56cd70a39e6cc3943b46d86c23bc3b86da87100071d6ef6ee3916ac7b86ca6fb3ac39f6f086f0006ef6ee3910037b800479a79c6f270b70c79e3e272d7216f86ad, 0x8703b86fa6cd39e71d6f986e3943b46c286e0003a539d6ac8710006ef6ee3916f200371a7b86ed70b3d97216f86ad87139d6f08728708736fa6cd3b839e6f93943b46c270b0006ef6ee3917b88706fa6cd70a39e6da6f93c13bc3946c5873000, 0x3d871d86f00070b7f56ef6ee39171a7b86ed39d8716ac71d7213ed3d786f6f587086e0007f56ef6ee39171a7b86ed70b6f86ad8716f086e8736ca6fb70a39f6cd6f93c370b0007b86f86ad86e6ca6fb70a39f6cd6f93c386e0006ef6ee3917b8, 0x6c97083bf3a76d96a93de3926aa6f900070b6ef6ee3917b88728706fa6cd3d770a3ae6f96da6e63c13bc3cc6ec6c53d43896ba8720007f56ee7b86ed6ca6fb70a86f39f6cd71d6f93c37083a76a939238a6aa6bb3e73d56d96c93b68720003d6, 0x7b56f26ee0007b86ed6ef0043916cf3880006c83880040007b886e6f000300300070b6ee0037b800479a79c6ed6ef8726f98703b86fa6cd6c93d73ae3ba71d6e779e3d33cc7230030007f56ee7b86ed6ca6fb70a86f39f6cd71d6f986d3c3, 0x3363360000cf32e32e0007b86ed6ef7da0037dd7a77ba7bd7be7bf7c17c27c47c67c779a79c7ca79e7c97bf0007d87e670b7e600070b7aa6c970b0003b13da3c66f77aa0003ba3e33cf6f770b0007f47d67d76fa0007ac7166f90007a87aa6f2, 0x7367394954a176e80c7807c912a45c46200b77012a00042376115b78942941b42f12a06512a0004a180c42380440543c41d77047829f0bc1ea42f4274898267c900080376e80576e0000037da7dd3367b87ba7bd7be32e37a3806557c20000cf, 0x29329960c4770000642992990000642932930007767673fd42381d80b01046b0037b87ba7bd7be7da7dd8047362de2e47394957c24a176e7c912a80c7802ec4a43854474297dc44915b78941b12a00014147745977642900077642380401046b, 0x4777c27f51ca73384542845114812a0004147673fd12c42f4273fe84548949884500080b76744441c43b75c76112c1443f53fa8207f57f50001ca0bc0b84967f50003fd43c41d7634781ea29f0bc47e4278237c20000037b87ba7bd7be7da7dd, 0x38442844949383102e25a83240033d45f34a6334064680bc40600012c40275e4063f519858d25f4060006c825f25f0000d34283843840007760037b87ba7bd7be7da7dd76732e3363fd42381d80b12a49049148841475f76649337a3808022ec, 0x17877349e29329942f82d17d4061b21a746847731a3265be4060000cf3263260000cf31a31a0000037b87ba7bd7be7a73243161b21a75be4680000cf3163160000cf3243240004751a71a70004751b21b20004231784054903fd44274414115b, 0x44f77b3fc0ea7fe00f40417c83512b25e40346a1ca1a61611790d105148541747c43e31525845f46839e3d86f47193a63286a23764680006aa3a66f41ae31f5b64680006ad38b7b870a6e612a7760037ba7bd7be7a77da7dd6ed37a38082e802, 0xcf0c50c50007fc0c50c500041309309300041307f07f0004130560560000037da7dd2837a728d7b87ba7bd7be3163246286a20000642832830000641df1df00006428d28d0007fc1201200007fc1261260004751bb1bb0004751c21c2000178, 0x47d25943130570d80831012c3fa70a6ca10c8700037a76f26f96ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba28d1df27a6a25b069a13134f0564f660964407f0930c53a64c8131000, 0x25025000006427f27f00006428a28a0007a763324625f63b05651402704867460c2d02c43163246676440004130480480004130270270006c82462460007b86cc1787fe44f77b77600f4163fc43502b40340417c3f640277815f47c1c946a0d3, 0x6ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc70a6ca3b86cc5b069a34f0416536282d431a6551950000c53280414be5013a61952635970410006c8263263000413041041000064, 0x6ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba64428a27f25019531632462819500017844f77b3fc43502b46a70d17c3f60d380831040200f47d2594047781c912c0037a76f26f97b8, 0x680037a76f26f96ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc3b813119506350825f26360551405613100017844f77b3fc43502b46a70d17c3f60d38083100037a76f26f97b8, 0x1952d02c425059d28d28327a0414d461f1391f65dd0410000cf1f61f600047513913900055c6622a21950007b86cc1787fe44f77b77600f4163fc43502b40340417c3f640277815f47c1c946a0d347d25943130570d80831070a6ca2c340c80b, 0x77b3fc4a177640c80b0684a40ea35e07300f4168038054358041c21bb1261207fe40417c39a6f802b3f640240346a12c0f17781790d347d1c915f86980825941747c3104364310f93055221871641310604c04b03ef33307f0270a30930485b0, 0x77e4a106802e3043100127764a44502b135e3542be64f1310006ad7b86cc38b70a70d0037a76f26f96ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc6ca3b86e612a40684a17844f, 0x18743544075376d77380118700020a40b4638028034a177980501077680446b42373677b44f7fe73980b4034503fc73c0688694a42b12be35e35418780833f47c43e15f18700030431064f1870000d075376777b00f44f82e41246a46780b, 0x7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc6ca3b86e687071e39a77612a4068034a180584a17843577b00f44f80480b3fc41640c0684a435e46802b04113146a19504100020a408187195, 0x45904d04c78d75b12a04d00012a44083b12a00048d04e4591e502c15a43077d12a00045977973274578178249c7837380037b87ba7bd7be7da7dd44475181232e33620747741d43c04d04d0006ad7b86cc38b70a70d0037a76f26f96ed7da7dd, 0x7d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc6ca3b86e604173245977974537a38082e80278178249c78373804d77204c75181232e3362071e547743c3f71e304100077980282e0037da7dd3807b87ba7bd7be37a, 0x1803f606744624204f1404010ef0000d015e7763fd0037b87ba7bd7be7da7dd32e3360d21bb1c204d02d44d00b82812a0000037b87ba7bd7be7da7dd29329957b04d0006ad7b86cc38b70a70d0037a76f26f96ed7da7dd7ba7bd7be7cc7cf7d1, 0x1c204d04d0000d00037b87ba7bd7be7da7dd15e7763fd0ef74332e3362444344621794544a57dc1800f141c1bb1c202d04d0ef0000d015e7763fd44a01046b83049012a46377349b7770a749341480b0a648343480d42f42780a4280ea0ef4a5, 0x40344a0ef0d047340504d4904144932ec76842748912a0000ee2074550ee0000d03fd0ef0ee76915d04d0ee0000ef1474300d03fd44a47345804d44477d1ca1480522090513f545742725d0ee4470ee0000037da7dd3367b87ba7bd7be32e1bb, 0x4d44d00b3f777644a8398284744054584887662044660d320b42704d0000ef0d004d77673204e83b1e574548f80b4032077887eb0a63ff04d0000ef0d044a0ee40376d12a80c4a538649733f44804d76281a3f815a04d0000cf80015a0000ee, 0x4d0006ad7b86cc38b70a70d0037a76f26f96ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc6ca3b86e60410d00ef04d46347f46c49f74573249a74640873d4324030410000ef0d0, 0x7b86ed1310ef7764233fd43280b40302e12a49048849376615b4302043fc0cc42f41a12c0a70ef00002e80476c40543505047b06847347017912a0007b86ed1314594a304d07876d76521d2170ee0ef00002a4f00ee000413082078000413078, 0x46346c74349077377749341480b80a0a680d42842f4277470ea4a51803f606744624214004f40104f0007b86ed0ef19541173204e83b1e50ee74543e48f4031ca14643f75b20b75e77112a0007b86ed4591e520721d21740304d0780ee0ee000, 0x5380cc00044d0678287760a500000b7327450670a53f746347f4050670007794593d880204c41c82a0a512c11710c75e0900784c70a500073274577943076c02c47f80244441a78d0cc4534864431610670000d012a15e43446277644a3fd0b9, 0x8707b86ed0d004f44d00b0670a577644a8394054887660cc47445820446620b0d342704f00044d0d02440cc8360cc00076642300b8284054908391e842f10210a76a0cc0ea46f76b38643846e29e43646d17b0cc00045847e21d2172b12be, 0x1046b7763fd42340583017881d80b0a51ea47801000042378e03080f76342f8310a50000cb77077a80248d77b0a519741d0b641b42f42b03012c86006503000027c27277b77077a04d0788024d048d1a241d0b641b42f42b03012c8600650a5, 0x80f0a50cc0ed47e48c44302e1444003f54c78240900300001a21974d00cc00001073245977977274582e80204c0670301e38121e506700001045977983b82e7650671e301000077682701075376777b00f44f4354163fc80402b25e010000827, 0x6777601042373703081b1e34267667644884050100000677764237373fd01042803082242676645d49e48881d40580b47881f29f0bc47e8230300000677764233fd0103d80cb27c2720b607804d77042f82d80212c10c11741a065420030, 0x12a0001a21970a506742612a00076d07804d4231a219714142803006742f0d381a44906541b80f0a500007804d10210a4aa06700010512c4aa42f10a03000075376713146a19502b00006777601075376777b00f44f4354163fc02b73725e010, 0x7b86ed02b17812a77604e77983b0ee80248d77d12a0007b86ed02b1783fd42373781d80b76d12a83804e0ee77d12a00043c02b42317812a42840a83044449014841445112a00076d43c02b4233fd17812a83077d4444900d11ca414065733, 0x14481d43980b4541a219707804d42806703042f0653f510c14615a02d00012c4201173d83f54c71ca15a8200900b815a0003f64020b80b80001ca49615a00017917e15b15f48a1460007b86ed02b17812a1407763fd02d44e12a0007720ee140, 0x4932ec15c0a575c85447c38547180c38676b01176a0d342f02d0007b86ed19548d04e83b0ee77d0ef0007b86ed02b78680248d0ef43446284446477680e4597721410300007b86ed70a6ca87004f01002b17812a0ef4344621407763fd42302d, 0x6f97b86ed7da7dd7ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba71e6ad6cc38b70a6ca8700416ec3a56ac04f01002b02d78680248d0304841950ef77642381d40580b49048876d48c414766400, 0x3ee0410007996b80300006f86ad7b87ba7cc7e97da0036cc70d6ed7bd7cf7ec7dd7de7a76f238b7be7d17ee7e06f97d27f17e27d37f27e37d47f37e46fa7e57e671e7bf3ba6bc02d6cd8703b66ca6d93c06ec3a53a36ac02d00070d0037a76f2, 0x3b172d3f06e239a12a3a171871e6af6aa3eb7a76f26f41467b115a0007ac7ad7af1460006f86ad39004f3b003079a79c3b90a539d71e12a14000070c3ba6bc3b13cd72d12a0007196b13a57a76f27ac7160a50000416c13b104f00072a72972b, 0x17e15c57525d0004751961960004751a11a100075378620980220a40877344083b20b0007b835315c15d17e20435d60520900006427b2040000cf30f17e00006427115d0000cf30315c00002d1406f86ad39004f3b00303b979a79c70c3ba6bc, 0x81d43c80b40a76d78c73f27a4a176e27b80c78076178b4143030004a176e82578078c78978a27b00035d15c17e2bd27127a0002b035364f27100020b25d25e41173204e83b20774548f40325d00020a40825e00020b15d2047537751a119640b, 0x2be2d838631032865325d00077b44f3fc80833f0d343e4191ca38600025d30314730f42c41173204e74548f80b4034127880a630f00076730383a14715c17e35380235d48d44477d33e33f43d69569717b30f00076725d74a8487763fd423737, 0x8024a183a17915e0004624343af20a46a75348415e47f46c7437764907730a71a119677749341480b80a80d42842f10a1050ea5244a518015e00025d30f46317843520a25e77b40400f44f82e73780b4037884163fc4a10684a40ea35e376869, 0x17916047225d7547764324554031600001604a077984820925d0007670b984417943983a8021790007670b98444784624342071797764544a13fd42342880214481d27a74780b49046e41429d7421ca4221790003af25d43446215e7670b944e, 0x46a75306974346477680e45914101200046a75346243483606946477606900075373204e77974540547f48680248d44406916145306900020a83e43083b76d31032877680b7600d000f44f82e0120684164a14a42be2d835e376653012000767, 0x73781f1798034a183a80580c7c97611790007673f77764233fd00b20927a47882729f0bc47e82342717900003144d0cb27c29077b77080284044309877277315e0001a21b60980980000780694d409800041309806900015e16020a012434462, 0x15c17e76700b3f77763fd42317980b05081d0a682883920415d25d40561748829e7664011e247483c4581790007673f777642300b17982883925d40581f4887668184742440d21790001961a115d20417e15c57525d0007673f777642300b, 0x70c6dc1403ba38b6ed6bc3b172d3f03b86e215a7193aa3e172101215e17e15c17944d0cb27c29025d07877006935380235d48d60527651a05206a60a01200015c17e76744d0cb77020935335d76325d4237764591e51e325d0002c22b564f25d, 0x303cd6c06da79a3b079c72d07c79f29450d7a13db7a36d93f125d00041307c07c0000303b972f3d56bc3cd6c079a3b079c70c15a0004136c806e06e0000cb44d77020976327a2ec4904932571400006f802d6ad3900303b904f79a79c3b0, 0x1e37dc0b642f12c0bc11706542041b76325720440548c0ed44982786b45f4315092a91440f161738534a06e3f54612f047c82082430a20809081c4bd0f815a07f25d6c96c13d529a3b07275113e46d933265e2c627667025d00034d36663f276]
private def sub_c_0_2 : List Nat := [0x25d0000126f802d6ad3900303b939a3a33d86af7a76f26f925d6dc3b06c17df3cd7de6df7d925d00076784c85f77642314025d6ed7073a525d00039a3d86aa3a376784c7764231406ed39d71a0cb04d27238b44d77080248d81d17e3900303b9, 0x6ad3900303b944d0cb77084c77642385f1e37dc0b642f12c06576325d6b10a57a76ed7d92097de6dc7df3b025d0000cb76784c77642385f1e37dc0b642f12c06576377044d6f802d6ad3900303b925d71e39d6ed2096e96dc3cf3b06bc0413c6, 0x1202d6f825d00b3f77768383fd42305040580471c47882874129f0bc1ea81d42645d80b82682348900b0007673f77763fd00b17e49048876685883981145881883c4142441e880b0d24270500a61a10a78095bc0ba1c94010500007676f802d, 0x5e20d20e964624f67368516b1e80006c82a416b0007fc4750e93750e116e52f0e900047516b0d200022922d71e0ba0000303b97cb20b7ce6dc3b00417d06c171a3c60a70006f86ad3900303b96b10a57a76ed7d920b7de6dc7df3b0050000767, 0x5991850500006c818518500047516e16e00041305c05c0000b124f56e2440000640b10b10007fc0b10b100006424c22d0000641ea1ea00073275b40774524342380425643c1ea0007a777980248d45939a75e0a606a73177140734a0cd2120ba, 0x39039a73245904e7791e502c74535d80278148d44e78277d49c20784804c78340341d20440541c73842383d75275181a74880f7550500a76ed39d71a71e7167a73d81173a51e81ea75b0730680cd1e94717712680904fd22d24464605c16e4cd, 0x4821ca73f0663f50d14812ec48020645634a41f0eb2f944527b6f817e3900303b939a3d81b13236aa5a268c18512e0df5b60e91e86dc27a6ed3a57075e811c13952f0eb0003b03b76bf1e80007fc0df0df0006c812e12e0007ff0147676ad6f8, 0x85543c01444e45c42f27b3fd81d80b73f6f86ad3900303b97a76f26f90eb71e39d11c6ed3b027a6dc0eb0000416c17aa11c0007a76f26f96ad00b7ff01476702d01205077642373744e42742f85543c41c4981483fd81d80b76d45c761414161, 0x3900303b942f27b0eb6b10a57a76ed7d927a7de6dc7df3b00eb00000b7ff76702d01205077642373785543c01444e45c42f27b3fd81d80b73f6f86ad3900303b90eb71a39d6ed27a6dc3b00416c13c60eb00000b7ff76702d012050776423737, 0x2cf6aa6705571b70d20aa52f0e96320b125d0006c80aa0aa0007a73b97d927a7de6dc7df3b025d0006f86ad3900303b96b10a57a76ed7d927a7de6dc7df3b024c00000b0147ff76702d01205077642373744e3fd85543c81d80b45c73f6f86ad, 0x3b939a45c73f0eb12c0d306542081a4297610664143f541b4824811ca82027b33e43b00943145f48038534a2a924c25d71a39d6ed27a6dc3b00416c13c60eb0007ff24c12c7370147676ad6f83900307a76f26f925d6ed39d3a571e7073d8117, 0x6e20eb0006b171a0416c13c605000001202d76700b0147ff0507768383fd42373781d44e80b76d85543c0eb44477d8301ca0524903f54140d142845114800b00000b7ff76702d01205077642373785543c01444e3fd81d80b76d6f86ad390030, 0x3c672d6e13e13dc70711c0003cf6bc7aa3cd72d24c0006f86ad39a3900eb7a76f26f90303b97190a57016ed7d97de7df79a3b079c6dc70c38b3e36bc3da72d6e13e13c87181480000303b971a6b16af39d3a105079a3b079c70c3cf6bc3c63cb, 0x79a2df32f3da79c70779f7a12a46d83f11c53394dc66e0272b50003db7a36ba3f12a40006c81ed1ed0006c82f229f00047500c00c0007fc10924c0006f86ad39a02d3900eb7a76f26f90120303b939d11c79a3b079c6dc70c38b24c3cf7186bc, 0x11c71e3a33d81b13236aa5a229f2f81ed5b615a1e86dc38b2b56bc3e33d53372e57076da3eb2c63e46d83db1be3304db66e0252c60006ba3b52c24dc4ee13d2c600047513d13d00007f0934c94e90c51395b52c20003d86aa0303cd6c06da72d, 0x1b40003db1be3304db66e0252f200000b77447f83f80277977683a77b44f40c80b06800f84a83746a0517fe3fc4180d147c25845f12b12c41917c3fb4171434246ad18c4033864168690736f802d24c4041a139a3900eb7a76f26f90120303b9, 0x5141812b0d112c41747c3fb41918c14300c25842448545f2c61b13235a229f2f81ed5b615a1e86dc38b2b56c16bc3e33d53372e57076da3eb2d92f26d83e46ba23b3b52c24dc1b413d5b55df0c52b656b00c0001b47996d67f01b40004751b4, 0x46a44f77b00f41680b6f470703e3282d866d03e00000b77447f83f80284a83a77977683746a77b40383873673973c38644f00f4163fc86940c80b0686ad0736f802d24c7fe40417c1a139a01214811c71e3d86aa3a33900eb7a76f26f90303b9, 0x4851562d02524ce66d0242fe6e169c35425200041302402400047515615600077447f83f80284a83a77977683746a77b44f3fc17c3f60d36f81a17a731623b66d5ba1532580004751531530000cf30c23b00077447f83f80284a83a779776837, 0x4c066e0441640003eb6f86ad3900303b91e86dc77447f83f80277977683a77b44f40c80b0684a43fc17c3f60f184a83746a0d340240383873673973c38600f4168694a11a17a76d83e46ba3b525866e2d025266d1641832fe6945ac29f164000, 0x12866e4c104815a0006f86ad3901e815a77447f83f80283a44f77b77977600f41684a83746a3fc17c3f60d34852cf40c80b0680b845f12b40383873673973c3868694a44044a13d86aa3a30eb0303b93cd6c16bc3d53813372e51643db1222e0, 0x24615a00c0006f86ad3901e815a77447f83f80284a83a77977683746a77b44f3fc17c3f60d348540c80b0680b845f12b40383873673973c38600f4168694043d86aa3a30303b93291646c06da72d79a3d579c6bc79f2df32f7a12a46d83f12e7, 0x77b44f40c80b0686ad07384a83746a4033fc00f4166f802d24c7fe40417c83801214811c71e3d839a3900eb7a76f26f90303b973673973c86938600c1c91ca15f4173f647c12b0f90b80d31174bd45f4852cf55716b2a85691e86dc38b03e436, 0x641d81640004751361360006f843575378635d2047a70e952f0b10c56455be6091f603e0c103b4b815a0000cf1f20c10000cf03e03e0007fc0c103e00047500a00a00000b77447f83f80280300c80500c00000b77447f83f80277977683a, 0x39a5796091321853730e14f755306e2314bd0f85801cc5c45ef2ca1f20004751321320007761d875e6ad6f839003039a0c14f706e03b4bd6455980f83730e11855805531cc2315c45ef2ca1e80006c81cc1cc0007fc0e10e10000b11645531d8, 0x17d44274415b49302e83175c12c42014138446482a75e3f582025a40000a6ad44983233d45f34a20874d81c0bc0310f12a96f878635d20439a6aa7a73eb1b715a0d21366702cd1e81f20c51fb5531e80000cf1fb1fb0007761d86ad6f8390030, 0x75378640549074573277648849e76642f17d44274415b14149375c83144938425a4162a912c1178320f146442033d20882a0bc45f81c74d09034a1e86f47072cd1b63ed67015a0d215a00084973748d43540549075374573249e42f776488766, 0x1a20784d308c00041308c01200040d6f802d6ad3900303b939a3d86af15a04f79a3b079c12a00c0006ad6f802d39039a01200b0eb14811c71e00c84915a0d046c74349f74549a73245e40800b0008496ad39a3d86aa7a76f26f973748d435, 0x46400c7196b17a76f26f915e6d338b6dc3b00416c13da00c00040d17878680283f84940574573277648876649e42f17d44274414138446403149015b49341602d6f820400b6ad3900303b900c71e2870121ad08c6d338b6dc3b00416c13c600c, 0x3fc86980b40c0684a44a100b6f802d6ad3900303b97196b17a76f26f93762d832811c3b06dc38b6d32be35e3106531480000416c13da11c00040d00b6f802d6ad3900303b917878680283f84940574573277648849e76642f17d442744141384, 0x14815a3b00416c16bf04f3c63f03ef6d371e1e838b6eb6ec3d500c0006be6c038a1e80000306dc38b6d304f2be35e31079a79c12a71e36b2cc31e65215a00000c75340d77b44f77e77683746a40343573784982e80380583873673973c386450, 0x15a00000b6f802d6ad3900303b939a3b00416c16bf04f3c63f03ef6d371e1e838b6eb6ec3d514800000b6f802d6ad3900303b939a40d00c75377b44f82e43580b77e3fc8034a173777683880584945083740c73646a4030687394a473c869386, 0x77643d6950d117b42846141577800b0006f802d00c17e76700b6ad3900303b91486dc38b6f015c15a0147ff8500a730383a14735d80235348d43c44477d1ca04e33e05233f3f577643d6950d117b42846141577814800076717984c140776423, 0x39f3ba6f46b26db6c53d83b66aa6d93e41480007f76ed02d0006c87f600c0006f86ad02d3900303b900b00c76717e1487196b17a76f26f911c3b06dc38b6f015c15a0147ff85020b30383a14735d80235348d43c44477d1ca04e33e05233f3f5, 0x6da3d16f46b23a63d86f514800000c02d6ad6f83900037da7dd7b87ba7bd7be7a77cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e56f26f97e671e6cc6cd8703976ca14839f3a36b21480007b86cd8706ca70d6cc71e7bf, 0x6bf0503f03ef7a71e87df6df7de7d914800000b6cb14800b0006ad6f839070d0037a76f26f900c02d7da7dd7b87ba7bd7be7cc7cf7d17d27d37d47e97ec7ee7f17f27f36fa7de7e07e27e37e47e57e67bf3ba6bc71e6cc1486c570a6ca8703b8, 0x20b30383a14735d80235348d43c44477d1ca04e33e05233f3f577643d6950d117b4284614157781790006ad6f81483906cb39a0300416c16bf0503f07a76f27df6f97de11c7d96ac6f06df3c63a371e11c0003906cb39a0303b938b6dc3b06c1, 0x7454054236ad6f800b6ef3906cb39a0a539d71e6fd3d81f20730a606875b4710cd1e92682887714fd0901f20003d845939a4071ea24321275e06a40f77134a36c0ba5e21f20000303b97cb1797ce6dc3b00507d01790008507ff01417e76715c, 0x34a2fe25d3c41a55ac2a400015b15f48125800042314145445d76180625200000b6d08507ff0147676f86ef6ad3900303b978685580245904e1e502c77d20704c40341d41c0d301181a4331f26f07cb20b0a77ce6dc6b17d03b01f2000403732, 0x2428202cf33e45600966866c38534a4002fe2a925d3c41a55ac00900080b85076d41447a80c00b6ef6f87674232bd7ff80243c01440a71e3d86fe3a36ad3906cb39a0eb17e4264452581ca15f33e33f41c43b66c4822592a92cf400471668385, 0x3234816682ec22d4802f92065a245616312e38568c0df0e95e813916459c0090006c816316300080b85076d41447a80c76706600b6ef6f84232bd7ff80243c01440a71e3d86fe3a36ad3906cb39a0eb17e41c43b12c0d377806542048225841b, 0x66c4711f62a938534a1d85576700aa0d20e90090000aa0f70d56320aa0006c80d50d50006c80f70f70002a480b85076d41447a80c7677ff80243c01440a25206600b6ef6f84232bd71e3d86ad3906cb39a0eb7a717e0091ca1b11613f54820d1, 0x39d7163a501483885619740a73f25200946576142f0d381a0090007677ff80243c80b01440a25206600b6ef6f84232bd85076d71e3d86ad3906cb39a0eb7a717e41481547a80c00942712c0d31170654203f548248141b8201ca2cf33e0b8668, 0x4a177976e83a77678047278c42381d73780b43c45c80c27b76178b4140090007ff01480243c00977604e02c20777d0090007ff80243c85001476742381d80b76d00904e20777d0090008507ff76742381d80b76d80243c6ad6f800b6ef3900a5, 0x40548c2570ed3f586b40045f4492a91c838534a0f143347c27620867081c2cd0e90004130a10a100070c72772d3d179f6d87a37a10aa0007676ad6f800b6ef1487ff0098100090006f800b6ef6ad3901796f06d01f20090090008507ff767009, 0x6f800b6ef11c3b06ad3900303b979a79c70c6dc1486d06cb39a76700915a6f00eb0a539d71e6fd0aa3cd6bc0e984d0090003d53d83a343781776739a77642381d80b73b04d0a185f77027229a1e37dc0b642f12c0bc06551376341b42075e, 0xca0ca0007fc0ca0ca00047517117100070c72d72779f3f37a16ba7a67a37a47a50240003906cb2a902e3b01480304d250912f15a14d07001c4cf5c51cc21c21b5d24ea2e002472d01c0006c818215a00047512f12f0000cb27204d1974d20e9, 0x2e2ec77080274573285f75c12c42075e3f58203906cb48c86b45f34a3850bc2a920435d3b00303b979a79c70c6dc14839a6bc29a0a11c30e96f06e515d35301c0241222e03ee6756ba1713f35310ca0e760763f03601c0007fc0e70e70000cf, 0x3f582001c1790a539d71e6fd3cd0aa18200075e12c0cb3b03900303b979a79c70c1486cb39a6f07e802471a6b16af86f6b03cf0122873c63cb0f86ea72d6ba1250a03d04c05160701790007a77f37ee7f27f10240000cb77b810405490257493, 0x3543812e52b13373046510a500000940d00b6ef11c6ad6f839003079a79c3b01486d07f43b90318400cb77077b80217881083f44320484940548c49074525773249347e77649e85f02e2ec45442f75c40017d12c0f183244282a42083375e81c, 0xcf3001ef0000cf1ef1d80007fc10110100018200940d20a85980b40385a80284a46a73784917884677983873673973c38644f77600f4163fc8690684a44a16f800b6ef11c3b06ad3900303b979a79c70c1486d00a539d71e6fd0aa3cd6bc, 0x24e1532d42d02ad5795b55df53a2761a91fe1ce5761a90000641ce1ce0000cf1fe1fe00006427727600006424e24e0000cf30e25d00040d84679a79c70c1d81ef03566d2d42d02da48533566e0ca1f20484b72010000cf2011f2000413035035, 0x6100040d8462770ca32666d2d42d02ad56367c0e627700040d8462776512ad24866d32469866e17425057627700006424824800040d8461582d466d3246985ae17427700047515815800077640d8466f83b06ad3900303b90ca32625d1f266d, 0x2505762770001786dc10100f40d8462a466d32466e1562505ae57662b13d1ce0b453a2a40000640b40b40007fc0b40b400040d8462d02da6624853352a40003f11582542e657750847c25f33f0d14788352605b3260000064254254000413061, 0x3cf6ea6bc3cb6ba3d06f43c672d86f6b071818200940d20a85980b40385a80284a46a73784917884677983873673973c38631e44f77600f4163fc8692cc6a86dc1961017fe17c0684a44a11a10a60732770611a92602a42ad24866d32466e156, 0x3900307f47e80246a884940d84683873673973c17824c3b03b92a42a12ad66d66f0c532434f66e52c1561b45ae2a40006c82a12a10006c83412b50006ad6f800b6ef3906cb39a0301486d07f411c0a56f07e80246af71a3b03b979a79c70c6b1, 0xa606885a1a18027374a177984a4a484984677683817846a73617c00f44f7fe7394163fc73c8693860a56f07e810119602471a6b16a86af86f36b2cc31e3cf7186b06bc6ea3c63cb72d6ba3d06f42011a92772a40272600090002b56ad6f86ef, 0x3ba6c93e13b172d2010003ce3c53a26dc1a900000439d7ac6ac3a518200072011c11c00071f0a53eb11c0007a77a97ab71a14670f7b10a50006f86ad00b6ef3900306cb3b939a1486d07f411c79a3b079c6dc70c00940d18220a85980b403073, 0x6ca2773e36cf6c52a43bd2a40007b86f08706cd70a3ae6ec6eb3c12a40007b86ed0033a52017212770007b83ac6ca8706cd6ed3a511c0047ba7bd7da6ef3ed6f27dd7be18279a71479c3a11a971671e6b43e23d93d66dc70c6b23ae6cc394703, 0x7d16ca0247e27d27e37d37e47d47e56fa7e671e2a46ac2c20090002c26bc6c23d53b36da2c20003cd6da3bc3d56c52c20006ef6cb00c02d0037da7dd7a77de7df7e07e27e37e47e57b87e97ec0247cc7cf7d17d27d37d46fa7e67bf3c36cd70a, 0x2a401280283f4431ad1894cc2c20006c81891890004136c80712a40006c826626600040d4370b90b90007db3b90033886ee3ce3e20090240006f86ad0093c33946cb00c39002d6ef7b87da0037cc7e96cd7dd7a76f27de7cf7ec70a6f97df7e0, 0x9c4ca2fe0002c22d92f200040d84020a85980b40306885a8027374a177984a4a48498462c636b77683817873600f44f7394163fc73c8693862ca2cc2cf31e64b2d90006c82f62cf0006c82a62ca0006c83482c60000b984f0310cb266287770, 0x3d811730070930a70e0853c410c4c730000086730a7fe82c86886586130c4a22cc2be31031e36b35e65230a00084786486686538630c00082b85c83f8402870cb27c44301208c1ad30a0000cb2fe7210691b62904d530000081975e12c11f3ed, 0x3b50007227a33a60007763323415510b10e164838400033213916459b3410007b57113320001321d14d330f0000641d11d100034734a6cb30e0004418197402870cb0128407708024438672574867741ad8650b682d84b77642f17d82a75e12c, 0xe160240b0000642654080006b56c23dc4060007db39a2a96ba6783ee2e872c3f83bd3ff00079e7223f80008197db7093c46b74c76f50e03843eb3de6b53b539a2a93bd67072c2ce3b36f43f700079a79c3bd00079e7a07237a23a63f23f172f, 0x7402870cb0128407708024438672574867741ad3800038650b682d84b77642f17d82a75e86c38517840549371b47e8318320f10bc46112c7096b730a30e70e08510c30f3f73d43ff6cb6c24064083ee6ab3323416ba2fa55140b3410000c50b1, 0x36d4120001b62904d541100081972140c40c00086740c84085c85b7fe86886130c4a22cc2d831e32836b37665440c00084b77686584f82b03128783f49e44385f42f1ad8340bc3f740c0002901b659b3f70007db44181971a0243002f26bc3cf, 0x7764d51391b416e4126c441f42272c6c21b229318a3995826b01cb4265424120000640a94260007fc0a90a90000641cb1cb0003dc3c951b4220006aa3d43cc6ba41f0007db44138038530e41239a3ff6aa3d44120004416cb6c24083dc62c6a9, 0x6bc3cf30034140c11f3ed09c41111c41216442230e4274293bd3b53ee6c23f83ff3f23410006c100c02d39d6e06e738742900041f39a6c23dc3c96a94270006c441f4226c23dc3c96a942200077618a3996b057d1cb4265424220007db299400, 0x6c23ee6bc3bd28a3b56331c30a11714d650604501565e3ff0004136c80150150008194417db7400cb77038002471a8408650b642f12c80282d84b77686725748677417d82a75e3f586c38571b44385a17848c4004054938310bc1ad2f2012287, 0x17d86c30e00c02d6bc12c82a75e3f547e8314200f10bc46171b44383220881c33d40549385a48c3ea3ed6376f57106aa39539a2fa6c26153ee3dc2e03266103ff4121972723ac6d45904221c63ff0006ba6d938e4220006e06e73874120007db, 0x25748677417d86c30e4083ff3c972c29337a6333ff0004418197db3416b100c02d6ac71d3d73d28408651782997400cb7703800243ff7213a56e73a03876f03ff0008194417db8408651784087400cb7708020b682d84b77642f867257486774, 0x8194417db34171d3d28408651782990247400cb7708024438672574867746ac6b16bc00c02d3ff6c43c972c6d83bd3a03f83e31c30a17060e93ba6d53ff0008197db4413416b171d8408651782997400cb7703808020b682d84b77642f867, 0x2c638100f44f4163fc0ea8693862ca3372cf64e43400040d84020a85980b40385a80273777984a84984677683817873600f44f7394163fc73c2e586943000040d84f0310cb29a2660a12a477080283f4431891c34cf42c0007db72c3f83bd427, 0x8400cb2667702902a406980283f4431891b64cd4400007f96ef43f0006e06f03f043d3ae6de43e0004396d543d0003913b870e4390006af6b039b43800072642743443600040d42c43084020a85980b4030a606885a7378028494a14a483a788, 0x8198407408672574867740cb7708024431892668650b682d84b77642f17d82a75e47e0f10bc12c02d6c90044344273ee3b53bd43e7f843f39170944011c72111f3ea3ed09c0716375850d71b45214440006c841307139b0fc4be07100040d031, 0x44346e572f70c3a03b06d53c139170e4460003d73c83c94386dc6bd3a03873ff4440006ed6f00043ff0008194417db8408651787400cb77002438029934171d3d23d73ff4363ee3c83c943800c02d4440044126c93bd4343b53410004417db, 0x72c4363bd44602d00c6af43839b1143d14486c643439a7286db3b029338d50308844a7093913966d144a0004418197400cb7708028408650b682d84b77642f86725748677417d82a4402fe72144a00079e7223d23d172f4480007db72c3bd6c9, 0x6d53a045100044e72f3c13ea7084500003ba3e370644e00044138530e39a2a967044d0008194417db34100371a84b77671b7400cb77080284044385a8650b642f12c86725748683142082d77417d82a75e3f582017848c2f22662a471d3d7444, 0x2ce4546dc6bd3a044d6cb6c200c3873ee02d6f045542239d2728713f31c66ac72172f3ac29a5904570006ed6f01974550004417db2ce36d3d76bc3c972c6c23bd3b044d6b74504514537213ea3ed6c66aa3994540003e33a579e6d74530006e5, 0x8314200f10bc46171b44383220881c86c1784054931e334144a6bc45771d3cf72f3d54586b745e30a3c170e6f639014840605039401c6d03410006b70037093901486cb39439a6d30eb45e0003d53ea40c4580004416bc00371a0cb7703d736d, 0x44a3e26cb00939a3ce6af71a0506b13d43bd6ba3cc3cb72d6bc79e3cf4570007b56a844a0008194410030bc4613901486cb05039401c6d001c00081944100371a8408657400b642f12c0cb77080282d84b77686725748677417d82a75e3f547e, 0x4640003983c16bb4620004418197db71a74086725784047e8650b642f12c84b7764868314200f10bc46171b0cb77080244383220881c82d77417d82a1e31786ac6b745e3cf30a43f01c70e3c172f72445779e00c3bd02d39d7f86e001c0007db, 0x71a01c6bc6db6c92f202d71d6f700c3d73916af39638d6d101c0007db34100371a01c2f243471d6f739146270e4644664673c93b072c01c0003b93906bd4670007db72f71a2f271d3d74386af3d139b4366c03c93bd70c4660006ef70e3b9, 0x4583bd72479e46b0004418197db01c34171a7400cb7708028408650b682d84b77642f86725748677417d82a75e12c2f244071d7213d711f3ed09c0716bb3ea6db6c93ac02d6e300c4386c03d13bd4367a346846a00079e46646800079f7a1466, 0x44347e0f10bc1781ad0122873cf45839d6bb72f72402438029979e3003bd40c72c6e03ed7f843f30a6d515d3533876c446c37d41f2fe6f563b0e039527864259516846d0004751681680000243d43cc6d93a23a16d546c0007db71a6b10503cf, 0x46d71d46e46f4703c94543b04513d244e42701c0006c46e73873a06f047000072c3c96c441246f0008717213ea3ac6da46e0007db44181934101c46a6bc46b00c02d00371a7400cb7708028408650b682d84b77642f86725748677417d82a86c, 0x4740007677ff81001404e84877d4730000cf3274720003b13b870e46d0003417093b13b870e46a0003da3e172134100044181900371a7408408650cb7708020b682d84b77642f86725748677417d86c17840549383134101c46a6bc46b00c02d, 0xea8693862ca2df2cf32f64d4890004414723754742654840003754834830004722d747f4830002a52f534764c47f0000cf2f52f500044174984b81e76784d02c4728023754734742654770000cf0642652650002652f534760226500006428f, 0x1892a40f712109d1bc4a848f0007ff73773247374540548d00040d4890318400cb26677029409d80283f4431bc48a4890002a41894ce48a00041309d09d00040d20a85984f80b4030a606885a7378028494a14a483a7882c637b00f44f4163fc, 0x3c500949f0006bf6cb39a49b0003c63cd71a71e7b531d2cb36a4723752d765449a0000cf31d31d0004894974980007677ff81085001442373781d80b76d48d83885543c85640a25248f49649700076d42342f12c0d306581a41b449414496000, 0x71b8537670147ff85085542381d73776f80b85625273f49627b49a6ac3da11c4723752d747f0306cb49b6b13e249f6dc3a438b6ed6f04a047f00077671b8537677ff85085542381d73776f80b85625219749609d04d1bc1211024ab4a00003d9, 0x4f00000647914ee0000cf4dc4dc0007fc78f4dc00044147782c8024a385c8400317732944430cb1bc09d4a54c900027204d1974d14a500044147777682c42380271b85381d48380b49085d4144932ec48476343c47f85640a4a30007764983f0, 0x32f4ee4ee0002b13543046504ee0004137964dc0004104dc4ee41000002a7954ee0000cf4dc4dc0007fc7944dc0004108038054dc4100004757934dc0004107794dc4100000647924dc0008038054104100004107794dc4ee4f0410000475790, 0x4327c977040a47f51a0007137b15130001467ae7b05110007db4413e26dc3a46ed6bd71d6b13a04776f07764c971b80384a4108054dc4ee42383a17873781d80b4327c977040a47f4f000044173b85c85043243200086886586186330c2df37b, 0x51a80276781052477642381d52c80b49085d4144932ec7c247f76347f00044185377651a80276781047f85640a47f00044137547252c2d752c00036a31d2cb65452c00076784d02c47352400044176781080381e83a80574977642373781d80b, 0x6f27ac5115133a86f047f5531787fe82c4ee4a24f000044184b7766f06ed75384a85c4238028400317744430cb2942721bc45509d04d4d155300044131d51a36a47f28f32747f0000642863270000640cf28f28f00032728f37560b28f000441, 0x4751ac1ac0007ae7217b03ec7b17135970004751b51b50007fc11a11a0006d53a46de6f03ae56b0007db02d6ed00c7d96b17de5570007db11c3d97df6cb6b16bf6f27de7ac5117d95136de3dd3896dd5530007db11c3e26dc6bd3a46ed4f0, 0x4f03d956b49b59c00c84a02d4c959c00046a46d6f73da11c7034f03d93f049b00c02d3e11784357fe82c11a1b54a259c4ee71d6d53a03a46f059c00011c8478646f27ac5976f37157143b13cd3d66b27013947031ac11252e59c0007fc112112, 0x70a6de3e039f6ab6b33d73a06f53b63b76f76d53ac5bc0006ed39938a6df3f06de6ba3ae6eb3f36c76ec0045ba0007db11c3d96de70a3e27ac5117157145133d63a23dd6b26eb6dd3f359d5ac0006de6ba38959d0003f046a46d6f73da11c703, 0x6c66eb6aa6f539539f6f65d20003aa3af6aa6f56d46eb3893956b96ab3d15d20007db11c3e26c73d96de3aa70a5ac6f271d3d73c96aa6f56dd3ae5bc6d46eb6b93953d16ab5be0006bd6ed5ba6c65bc6df3f06de59d3ae3f36c76ec0045bc000, 0x5d250d48c5d20007db44146d6f73da11c46a7034f03d97df5573f056b3e23e184b77671b59c6c75be7d93a47de71d3d73c95d24ee8400318650cb77029427217842309d48c04d80250d44385a59c00085c85b7fe4ee4a24ee0005d26d93f33e8, 0x7fc75961500044185076781052443c7768534a085645c5dd0004417db59c7678103f046a46d6f73da7034f055311c3d97df55756b3e23e184d77642381d80b43209d04d77085f1e32942724a34285be0b67d93a442f7de12c71d0653d73c9763, 0x81085001430320b83a14780247343c77683885666d00066c73866c00041374f66c00081e78266800066864464400066c66800061566861500077975a66800061566866c61500002a75666c0006446686680007fc7586680007fc757644000475, 0x6792466970007ff35d6946ed17e44a28a2766406050046cb39a0eb27f3020092ff36a6083020003023756093020000b425457069500068c66d8216940000b976785084d81077642381d14080b73b68c0000640b20b20007fc0b20b20007677ff, 0x6dc6bd61574966849c78366c82c45904e17e6940147ff85002c1e56ed8108020d348d77d69504c1417517520b54140277480a181a5707550ca0e73021662b569769c00459113e19f5c45752462f060430200047519f19f0006c821069c000638, 0x83d0b581a64474966849c78366c7514148504b60c064068069514d1564d16a20003f06ed61582c81042504e0a606875b45f0cd1e97714600a035760503850e38e3ae3ff6cb07326850435700005635750e3570000b22766442500303bd3b970c, 0x2c48d4231f17ff8100383bd70c80245901404e77d04c41c1e514183d0b581a64474966849c78366c7518500b41e06955c754915614d0c053163a19f07d4d01f10006dc61585b82c02c48d4231f17ff81003880245901404e77d04c41c1e5141, 0x75e40f1e677123c1f12b53566f03ff2176cb6973940b41e06175490c01f10007286bd03061585b02c82c7ff80245901481004e77d04c41c1e514183d0b581a64474966849c78366c7514146056a21f16400046cb69734a1f10006dc61585b82c, 0x7327457797a73612c436f68130200061582c85b7ff80245901481002c04e77d04c41c0303b91e50b53bd70c0a17281256dc66d6ed64474966849c78366c7527487550617510276bd35d47320417e14183d81a41448d4234258503023571ea407, 0x41e06cb69734a30200061582c85b7ff81075b0a64074591e580201402c04e77d04c0b564474966849c78366c75141475e73106a0303b96dc66d6ed6bd35d44a75274875548d4232b53566f03ff6cb69739a2126950eb5eb2d02b6302302000, 0x8042562ec75d00e00077173274545a45b45974b74c49c74e73875274875500e00e0000303b97283f061585b6dc66d6ed3bd70c6bd4591e57ff80201482c81002c04e77d04c0b564474966849c78366c7514140cd23c75b75e0a67313026805c7, 0x13e0bb0006ed61585b01425f3f04591e57ff80282c81002c04e77d04c0b564474966849c78366c75141441c14183d48d42342547377175e0a01ea00e06845f2743ff6cb39a07350400e00075b7327454590bb00e4071e424343a4233fd40e142, 0x61585b01445964474966849c78366c82c7ff81002c04e80277d75274875504c41c1e514183d0b581a75141448d4234254733b96bd6dc70c66d0270a10616ed7281251f125f2491cf30277100e75e2501ea69506845f2743ff6972b51635c7586, 0x7ff81002c04e80277d0bb6ef0033886cb1f139439a25670d6dc0ee3026e70bb00044a0303f06ba3023020003e23ce6f83b93c07b86cf6cd3b870a6ca3020007e739438b6cc25600044a0306bd1e43ce6ad1f10007993d93e26bd1e40000303bd, 0x2a4eb40e00002a4e53fd00044a0300023021f16dc3e23ce6f83c000044a0306bd3e23ce6ad30200003061585b0bb0013b96bd6dc66d1f10bb0001f16cb6be3ff3ee3ae6de1f100039a38b6bf6dd3ee1f10007e700100100061585b01482c, 0x1701700047514c14c00041308908900044a0307df3c07d97de45a6bd45b4e500045b72c6be3f039a6bf45b0000503ee6bf39b39a6b06ae3c845b0000502a445969c71a04144a0303e26f808b3fd22222940e71d09d3d772c6af3c839b6b045a, 0x75148d42347385015c3533a415d6f84eb6af39a6cb6ae69c2a43fd1d722613722a4070a675b1e946034b5045c44eb00014b2464cc5040006c814b14b0007286dc71a4143d73a271d3c66e239d64068069514c0172501564d15760464eb000413, 0x7516dc70c0270a10610897283f01254eb68138b6a26cb69c2a43fd2297033913b870e4eb00038b3a06ae6a20006ed71a6f03ff39d6b16810000303bd70c6dc71a44a45961585b1e57ff80201482c81002c04e77d04c0b564474966849c78366c, 0x6af3d46ba3f03ee6bc0a179e6d739d6e76e56a24eb00071a45969c2a43fd22971d3d73d26af39a39b6b96b03c86b800071a03061585b1e582c7ff81045980201402c04e77d04c0b50bb4e53bd64474966849c78366c75274875541c14183d81a]
private def sub_c_0_3 : List Nat := [0x22971d3d73d26af39b6b03c86d83a039f6f16d40046d56e34eb0006e76e63b86e30006bd6cb6c46b13f03cd6b03996af6ba3d46b800071a03061585b1e582c7ff81045980201402c04e77d04c0b50bb4e53bd44a4eb3e26f808b6b86cb6b139a, 0x3ae61582c81021422c75b75e0a606a73177140735635f21e5f121400070c3dc7086e93b87016fa0003b372d72779f3bc7a17a36e900061585b1e582c7ff81045980201402c04e77d04c0b50bb4e544a71a4eb6bd1e46ad08b6b869c2a43fd, 0x6dc3a06a93ae45961585b1e57ff80201482c81002c04e77d04c0b570c0a172841c14183d43364474966849c78366c75141448d4234254736fa6b93e47016f73bb3e16f57217080932332144e407508f75b1ea1e906808045f27427d50a080, 0x75e06a40f24377134a3772345e621270f0003e13a57210c60006dc45961585b1e57ff80201482c81002c04e77d04c0b570c0a17283f042247328f41c14183d01185069c2a43ff38b4390807093cd3e16ab7210fc0932334b20e10c60b160b080, 0x72000016835d0dc52d71f00052d75376743552d0000e10c50b160b71c0000c20ae0dc6087130007fc0dc0dc0000640ae0ae0007fc0ae0ae00039a45961585b1e501482c7ff81002c04e80277d14148d4230937ae7b05133dc3eb6d80941ea407, 0x44a28f7200c24b960b0c50c200061585b1e545921d44a03001464474966849c78366c82c7ff81002c04e80277d75274875504c41c14183d0b581a75141485028d0b16974b93450c20ae6080c20006c83453450008020e116e4b971f0c20ae608, 0x72a16e37171f52d1a014f18519d56c5815312d02630ca65560823b37100047519d19d00044a03085b01460b3263247202b534569865172917124914d4d172a00028a27664172900067963224672000061585b8507131e545921d02c7ff802473, 0x4c0b504d8500ee7134b50fd71c0c070841c12503064474966849c78366c75274875514183d43381a75141401148d0c24c608737128a1da28d24e00e69756c2b52b66075700ca00e00044a71c7287093b870e7080303bd70c85b7ff80201482c, 0x74875541c14183d0117514733ce36a31d3276dc70c28f39c0270a10616ed7280806cb38b6f01820c67093b870870e07f70f6ac00e00e0006dc6cb38b6f061585b1e545902c7ff80247344a28f6ed7280c67093b870e21d21701482c81004e77d, 0x5405400085b01469767914b24628362f57e0d20ee0000041826ac71e3cd0c20006f838b3a86cb6a94397b17031463cd71e0870004eb30244a6f203061585b1e582c7ff81045980201402c04e77d04c0b50bb4e53bd64474966849c78366c752, 0x75141448d4234254730bb4e53bd4eb6f230200e6f83e24746dc70c3a40270a10616ed7280876f03ff1820c26cb71e3e13a53cd5977ae7b05130ee34a37145f09a1e640700e00039a61582c81005434a45f1e629e2684075000a63710004136c8, 0x6a26f015c35315d6063710006cb44a03045949f0417df6c123809d7de3f07d96bf6ed6de3896f021704d0bb0ee00002a4f40bb00044a03061585b01445964474966849c78366c82c7ff81002c04e80277d75274875504c41c1e514183d0b581a, 0x71a0030506b12290123b03d93bd29332e37a6f84e56bc0a179e4eb6af39a3994f46b06b611f3ed0961174ba4ca23775e7710ee0001e46b74f40003cc3d37234eb0006b171a6cb3f03cd3c66b03996af6ba3d43d36c737139d3a16e24e50006ec, 0x2283fd08b72f3f33d16b96d872238979e6d93bd3f072c08a0003c90a103061582c81022422a4070a606875b0cd7710a472f3b906345a0a32285ff37a22800071a45908a2293fd08a00071a4592290123fd70f00044a03012c1e56154596cb0ee, 0x270612265ff5d43d11d700004140e72c09d25b00025b47c81617a25917a00043a47117a17a0002eb25b81646025b0003c903045908908b08872f3d172272679e2383bd40e2280002a445969c38803061582c8100a108a71d3d73c96af39b6b0, 0x42308a1d708a00071a45961585b1e57ff80201482c81002c04e77d04c0b52a469c03064474966849c78366c75274875541c14183d43375141448d4234733d73c96af39b6b02283fd1d722413722a5044070a606875b3f50cd17a25b3bd37a448, 0x6ed6d23a473d00017e20435d60973300072a72b72a0007e77cb72b00072a72a00072a72a00022845a7cd72a0007e77ba45a0007e77b92280006ad6f845b3b022400061585b1e54597ff80201482c81002c04e77d04c0b569c2a470f71d48d, 0x2a445969c03004174323809d40e40e0007a77df7417de7d97430006ed6e000474100045961585b1e57ff80201482c81002c04e77d04c0b52a469c38844a03047370f08a2244744723753d900272a7bc7c07c17c37c473370339173d7c508a, 0x6d67ee74308a3f012523809d6de6f04b33ae0be0d442643d3906ad36a31d3276010ee0007fc0d40d40007e77e808a00061585b02c82c7ff80245901481004e77d04c41c1e514183d0b581a12c01147344a00e0ee38808a40e3d93c56f83b000e, 0x3e17210930ee2100006c82100ee0ee0002292334e40ee00038800e45961585b1e57ff80201482c81002c04e77d04c0b541c4738500ee7993bd7444676f83ce36a31d3276bd6dc0803870800003c53b06f874400000c02d0042a469c3880417f0, 0x74a6c90a179e7a07a23a60a33f21ea40740f06a24323f2193565f70a30002a44397093e17210690ee74a0006e743d7460007993bd82c8102f540834721004b0632996042100006f871a00c02d0042a46dc70c3870a10896f06c93a043971d709, 0x4b06329960c2100007993bd00c02d00445961585b1e57ff80201482c81002c04e77d04c0b54732106bd04b0632997460a36f015d15c3536070a300061582c85b7ff8106f808b06371a4591e580201402c04e77d04c0b514148d4233a03ae71d, 0x29b3f145f7230683f03ee1ea4076c96e575e7711e174e6d53913c170e74f0002433852193ae3565f774e0006f871a00460c04a6ec6c974c6f03a071d01274a74d00015d35363b74c00006172f79e7a00627a27713a60cd38275b40f0a674b000, 0x82c7ff81002c04e80277d7527487551e504c0b54738506f80a329332e37a21074b74d74f0a10896ec6c974a71d3a06f015d15c3536060a300000445961585b7ff01482c81002c04e80277d04c41c1e514183d43348d42342572f79e7a07a23a6, 0xa47710cd74f12924172c75474d00012c3f01252385547540003f33ef3c93b46ba71d6f439b3d53dc6ab74f0000043886ec6c966d3f06de6f03ae74d0003887990a33b04670a30007993bd71a00c02d00461585b01445964474966849c78366c, 0x44591293f30a47710cd24175472c7413ee7f86ba43f39b3917096d53ea3876b67560007aa3e172174f00061582c85b7ff80245901481002c04e77d04c41c1e514183d01100e0800a37f06d604138800c02d0b53b93904676ad74d0a172f3f3, 0x600000e00c02d00461582c85b7ff80245901481002c04e77d04c41c1e514183d0110b547385008071a0a30417f06d674d43e7f843f39170974f6c904a0a175672f06329975708000002d0047f843f3916d515d15c35360775700004100c02d, 0x8000008008000072b0807bb0800007e77cc08000038800e00c02d61582c85b7ff80245901481002c04e77d04c41c1e514183d0110b547385008011c7b50a571a0a30410050067f843f70b7aa72c6c93dc04a7113c871d3d572f3b9063299757, 0x4b374f11c3da7b571271a3c674d0004744723750a974f0000cf0a90a90000640d40a90bd6020a90007fc0bd0bd00002d00438872c74172a7f80a343f7d039172b4744723753a47336d574d0000a53ec3dc71071186f72b0000807ce0a3000080, 0x3ec71086f7117560a10890936c93f03e17122294f91db23513a4077580a675b3f50cd17a7710a01257595cc14b2464cd75a00012c39b0fc4c075900015224d4d575800002a4f94f900079e7223e63e572f7560002a469c00c04174d12523809d, 0x81002c04e77d04c0b541c47300674d75a4744723751e426500600045961585b7ff1e502c80247382c01481004e77d04c41c0b500e00674d7993bd2a469c00c02d14183d43381a12c64474966849c78366c75141401148d42311c7b50a572b71a, 0x1e40417f06d63e26c76bd0a172f1293f30a47710cd24175b7540a606a72c40740f3ee23a37c5546000b317652316214b12e15a63667753725f15775a6d600015825458b75a00047516216200047517617600000e45961585b1e57ff80201482c, 0x3400003a83a76ec3b96d56d43b87600007b571a11c02d04100572c7f87aa43f75d00000600e00c02d45961585b7ff01482c81002c04e80277d04c41c1e514183d4330b581a12c64474966849c78366c75141401148d42347347447237574f265, 0x48d4234736d611c7b50a56ee72b71a3ec87171086f71175d7993bd7560270a10610890936bc3e16ac2294f91fd13a7601db6f00e20e200000c02d3400e234f6802a06790d41620544a70e200000c02d85b7ff0142657206c7340299680640249, 0x2492a000085b7ff01440834763867928e2840154fb1fd0007997b549f3ce36a31d3276bd2f54083476011db00000600e00c02d61585b01445964474966849c78366c82c7ff81002c04e80277d75274875504c41c1e514183d0b581a751414011, 0x7551e504c0b575114147374b2a03b570c3f029337a63634000085b7ff0091db71a7994140270a16bc2a03402a000085b7ff11c7213e16b740834763867928d14b63258116e34000008906102700c02d85b0148710931fd6c72996972b5680640, 0x60c1292545603400007993bd82c85b7ff81004b0632992a03b53f06c429332e37a60c76100079961585b02c7ff80247382c8102f540834004b0632996046d60007993bd61585b01445964474966849c78366c82c7ff81002c04e80277d752748, 0x60c7a23f03ee3ea3a66c26b629b34945f2a00007993bd0e200600e61585b01445964474966849c78366c82c7ff81002c04e80277d75274875504c41c1e514183d0b581a01175147348d8506d676174b6c73406bd2a004a42624629332e37a72f, 0x7216d600079979b79d3400000e200600e61585b01445964474966849c78366c82c7ff81002c04e80277d75274875504c41c1e514183d4330b581a01148d4234257514738507993bd3403476b776174b6c76bd2a004a29332e37a79e7a03b572f, 0xa43f372c7713ee0cd24175b0a606a40740f23937c60076200004100900c02d41480282c0d41623472b56b76c76bd0a179e72f3403ea6d61293f37216b672c5233a53ee3c91586e06ba5607e73992a12a33446b267b3d53c16f67610003da3ea, 0x5eb0000410091e56157622f540876571a7696bc3c66ac3da3e17217620000a176872f76900004161582c8104591290a43f37710cd24175b7540a606a72c40740f3ee23937c60076800036a31d32760176500004161582c8106b76c70a172f6d6, 0x76176206174b72f3400e80621767710cd75b0a606a40740f4603825eb3f324175472c3ee23937c6ba5540b363626a2696b76b63ea06200014185b7ff0146bc6c76c53f02382f540839a2127656ba5eb71a29c3623c658671d62f14b22a24d5c1, 0x62a57b0cd2401585d40e500025f24667725115763b58e1660e80002f54083476040b30002a00410060e200900e61585b01445964474966849c78366c82c7ff81002c04e80277d75274875504c41c1e514183d4330b581a12c01175148d423473, 0x4751840e80003ee61585b02c7ff80247329900c02d01445964474966849c78366c82c81004e77d75274875504c41c1e514183d4330b575141448d4234254262461cc0e837c1720e536247b45f5c12591e629e2952c54075e15360a620026775b, 0x74966849c78366c75274875541c14183d43375141448d4234254730e51846362512806770154fb28b28c7210e500000c02d37c17236245f29558414b12e15a0e85c158e24d15215d0ab6d55250810ae4d31840000640ab0ab0007fc0ab0ab000, 0x55b08b0000093ce71a08b7ff01418458415721017218400029906321063b2002491cf5c62100002804fb28b28c72118400000c02d00945961585b1e57ff80201482c81002c04e77d04c0b50a172e3ce71a3c971d39d2290033b908b06304b644, 0x1482c81002c04e77d04c0b50a141c14183d01106376872e3ce71a08b04100e00c02d64474966849c78366c75274875543381a75148d4234736b76c40963c971d22939d6e00e50d41620542b51842461cc4b14e411123223353711c7212d411f, 0x4b6bc3416b76ac2f54083473c676571a00e00061585b7ff82c81006206304b2a00410e200600e80245901402c04e77d04c41c1e514183d0110b54730a176872e2990b36b708b3da3e172104b0002a072c0620060e200945961585b1e57ff802, 0x46a7034f03d97df5573f056b3e25d204b0620004410148527678103f05dd85504e4591e577d14104c41d41c00e12504b40304b00012c45923821709d04d4f323d72f3f31292414cb77175e04b00061585b7ff02c80247300e0060e20092a0041, 0x56b00402d6ed00c7d93a46bf7de6f139b38d71d6c66b06d93c93f139f6d80620007db4893e208b47f45b3d96dc3a46a23ff0e20007db46a46d6f73da11c3e27033f04f055359c0626c708b0620004a351a08b0007db59c76782b46d6f73da11c, 0x56b7de7d96ed6de0043a170a6c71846dd3ae6d46eb3f359d6ba6b92103ec3aa6b52100006f57143953da6ab6b53e52100003c93dd6a96f43b36d43ab6aa6f53921840003c63cd71e0e50007db46d46a3f07036f73da11c3e20620e26bd1e47df, 0xe223949f6dc3a46ed2406f03a038b3a86a90620004ee8400318650cb29482b09d83f4434a51bc24000046a0620e53c671a7b52100e247f46d3f056b49b00c02d4ee4c90310cb7702390007db0620e53c671a3ce7b53cd46d46a3f06bd1e47df, 0x318650cb17877047420437535d28628c00006428628600028636a6412860003416b728b00039049b2390007db0620e23b96dc6bd46714844a6f03a400934139c6ac71a3c62100006ef7b86cf3b10e20007db46a0623c60e571a7b53ce21047f, 0x1bc17d12582a46a72f29a0a11c34d646d00075e12c3f31290a44cb46a0007db11c71a6f27de5977d95ac3410000623c60e571a7b528c85c85984f2a011a11224c1b51ac1a15293400000642a02a00007ed4357fd47982f8012a00004417b5840, 0x4034a22df0ea15b32f73747f41712b83541841915f0d312512956f4852ea47f0004417373f33f01c93f50d112c47c3f62ed1c11c54855bf33c47f00043038133765547900044184b7763f08400318650cb85f1e329482b09d42883f49e44342f, 0x620e23b93f04892103b02396c728b3406ac6b43e13da11c7df3417ac6f271d3c946d85c85b84f7fe86886186330c4a22df37b32f47972f3f347f6d96ba6b96d83893410004413f33f085c85b85984f75317c40444f7fe86886186330c2a03fc, 0x7874760004dc20520500041379720500020502a02a00002a77f02a00002a78502a00075020520500020547680380573420500075f80380520520500044101485276782b81077642504e46d77d80f4804814942eb2eb00084d02c48d46d0007db, 0x44134101485276781002a20541480f80b4030a681d7884232050003417674902054234947762ed04e4812050004410e206235d34117e2bd49a6ac3da11c4723752d765320500041002a83a20547680f78c79878b02a000476780476000413, 0x75d4a300044147237547460949a00044101485276782b8103f047677604e45977d75c04c00e41c1251291e50b523809d4bb46a24177147f00044101485076782b81042346d81d85385580b43c85640a2524964654760003412eb49828b205205, 0x4a386b43145f14428b3857422a482475946a6c62050007db4410e20623b96bd3b034176782b81017e85201420547647f7766c604e4597491e547377d14175c81e23820404c40335d41c09d1254a328b69c2a40fc4b320500049a7b544a72b00c, 0x40986b45f1441453857421450007db3410620e23b93f06bd3b02056ec6946de6f03ae2050007db4410e20623b96bd3b034176782b81017e3f020584d82177642381d80b43209d77085f1e335d4280b642f12c12506542a76341420440548c47e, 0x50342848c0b676342f06512c46a0007db0e206220539044a3413b93f023945b7df7de7d96de70a1f16ec6eb14549847f2eb4090004417678103f084d82177642381d80b43209d85f1e34280b642f12c12546a06582a42a76342041440548c47e, 0x41440548c0ed47e86b43145f2b41440f138535674275946147c1c420881c2e067d1734ce53112e0b40e70ca47f6374b30d71730001dc1fe13b57b47f00047513b13b0000641dc1dc00076781743784d77642381d80b2a473b09d26685f2941e3, 0x41b7304494a30001892a40f71270a11c34a94a30004417db0620e23b94093b06dc2053416946f038b3ae3f04222103bd46876782b81084d82146a7767a34233f181d80b43209d7702a485f1e32942664280b642f41a0bc12c12506542a763420, 0x144984a57762eb42e04e4591e500677d14123869c23d40309d2a44ea0060007678217ff81001481d7374a380b74573277683885543c85645c73f4a50007677ff81081d80b76d73740543c47377683885645c2524a306642f12c0d30653f581a, 0x1ea40706a40f2432193565f51725314da0e70ca16364060425f4c90007db4410e20624093b02103b93bd70c34176781000684d77642381d80b43209d2a40a129426629a5020060004417db0e20624093b02103b93bd70c34176782b810852850, 0x40309d2a404c41c1254b30be7510d381a3b93bd70c00e4ea13e1e035d4732040066dc6946f020539017e3f04c906847127459135714d16615a1302515c64da1720060004417db77645974981e49d49266849c78366c7527487556dc3ae82b810, 0x76784d47317e35d2046082050007e76941730007db0620e23b93414093b06dc6940066ed0060007db4413411730140e20624093b021049877645976782b81085204e77d74981e49d49266849c78366c7527487558502eb46d42e1e523869c141, 0x76781017e46714844a6cb68139421084d77642381d80b43277085f1e327235d4280b642f12c06576320440548c49a86b6170092ff36a32760821000044117e00476782b5dd84a85520435d49a00931d36a32720521000044184b74981e80202c, 0x42e0a606808407a75b45f1e927450a4c90007768103ae3c34071ea24321f21906a40f5f135642e0002d97678217ff81001442373781d80b76d2a401248d83885543c8561ad18940a2524960f71134a64090003b03b46be3410007db4416ed004, 0x42381d80b73b77085f35d1e34280b642f12c06542076341b40548c41486b45f0ed3853562c02b467a2c20003882d94098217764c90147ff77902c80247320b6ed6f00042d90007677ff8100143ae3c377642504e77902c35d80247377d204207, 0x35d80277d84820704c20440341d41c1170d356e81a0b10e16464ee00038842c76785084d81743777642381d14080b73b1400007a70306be7df7437de3cd7d96df3ff70a39f6de6a93db2d90003c33882d90b92c276785068c84d8103ff7763ae, 0x78e76385f42f0651e312c7dc4300006f80093886ad3900303b93d572f4307670147ff8104ee81d73780b4a349074541473277683885548843c76685675c73f4880007677ff8100147a76ad6f80093883900308464232d42c777645904e77902c, 0x77984a4a48498462c638177683817873600f44f7394163fc73c8693862ca3372cf64e1400001403887678214a51607ff30342320b83a1477764738021600006f80093886ad3900303b93d572f43076748881743784d77682742340581d80b73b, 0x8693862ca2cf64e3374880003ae3c33887678210147ff8104a542377642504e77902c35d80247377d20420742e0a606808407a75b45f1e927450a42e0003d80096f83cf71a7166fe3e339114043016040d84020a85980b40306885a8027374a1, 0x76341b42040548c4140ed86b2c02b445f4a342c0003ae38535667a4a30006f80093886ad3900303b93d572f3c33d86fe39171a43042e40d84020a85980b40306885a8027374a177984a4a48498462c677683817838173600f44f7394163fc73c, 0x6f52d93bd70c14042c3ff1400006f80093886ad3903943410303b96dc2c271a71e3c33d86f52d93bd70c7163e342c42c0006f83c30093886ad3900303b93d572f48842c76785084d81743777642381d80b73b77085f35d1e37dc0b642f12c065, 0x81030383a14780247343c77683885614000038876746a0147ff8504c981042373781d80b76d48d83885543c85640a25248f49646600070c6dc72d7274667a37a43f17a54227a642c0006f80093886ad3903943410303b96dc2c271a71e3c33d8, 0x147ff85081066d3ff4c942373781d80b76d06948d83885543c85640a1b625249611b2c24880002a40f71894a72c20006f80093886ad3900303b93943416dc3c32c271a71e3d86f52d93bd1407283cd72d42c48976746a4660147ff8503ff20b, 0x4a14a483a78800f44f4163fc0ea8693862a62f60006c82a62f63483283762d864c2a60003c338876748881743782184d68c7763ff42381d80b73b77085f35d1e34280b642f12c06542076341b40548c41486b0ed45f2c02b44a3488000767388, 0x41486b0ed45f2c02b44a31400003c33ed6f53883900303b93943416dc3e172d1473c742c3bd6bf14700038848976746a4660147ff8503ff20b81030383a14780247343c77683885614700048840d44020a85984f80b4030a606885a737802849, 0x14708b0006f56aa3971470006f80093886ad3900303b93c33943416dc1407192f611c7216f93ed6f26f56ae86f6b039b1477283ea72f4347671603ff42e0b985081084d77642381d80b73b77085f35d1e34280b642f12c06542076341b40548c, 0xe57da0036ee7de49f7df08b0000066ed0040623f03b02396de28b3ae6dd3b43dd6f43c90e56b40e50000621736bd08b08b0007db3f04220060626ed0042106ef7da0036ee2563b17de6cb70d08b3c31400c66cd6b53af6ce3b36b97df1a93e4, 0x1456eb2f60000030e52280807d028b0000807cf0800007990033886ee22849f0096dc3e22280007b87ba7bd0037be7da7dd3ce3c56dc2280000e52280e50007e77e92280000e50e50000e50e500022845a7ea0e50007db0060621736ed00408b, 0x39f3c86d804b0003f13f26c614500044108b6dc0622f67e73b072a0a37d076782b8100063f02390506c700c02d04b84d14577672f42381d80b43209d04d0a129427229a50c04b00008b6dc76782b0060623f06ed00428b3b02396de6c73af04b, 0x2404b48924002d00c00b71a6b13c60620006ed7e772a0a302d00c6cb44a0247d03b008b6dc1483943a439c6d000b00b00044a1e474430208b0000060623f008b6dc2f67e772a3b00a37d071a3c671d04b00402d6f100c3af38f45b6d91456b0, 0x29a1c33e344e7216d545a3ed3ea6d36d86f56aa6da6bb59e3bb38c1c06d934800071d7033a045a00079e3b57243df3ea6f53413480006f87083c43c26d56d33a03410003c63cf4587243030007db3f00623e10417213bd3e33b52f6000062006, 0x30371d3483d746772d2941bc3da6d67217066da6bb7273ed3b12993d26f56aa6d545a59e38c6d36d81c63b26d93030000cb71d3d73c934804129409d1bc3da6d67216bb3ed6aa3996b93d272f29a1c30a14d63480007db71d0033bd3b0293348, 0x1fe1cf5f63420006c56ea38a4880006c76ec3873a06f046b00036a36d71d46600040c30034800001c2f646b3033030004418197db00c02d01c00371a8408657400b642f12c0cb77080282d84b77686725748677417d82a75e3f54430bc17846e, 0x8194417db7400cb77004172d37a84086517829300c02d8020b682d84b77642f86725748677417d86c38547e12c8314200f10bc46171b44383220881c40549371d4663d72ce46b3802993d264a6c56ea44d6b64883992a86ba67033a34260c63b, 0x6f57106aa3802993d264a6c56ea44d39218a3a03896d53b61a53c46d96d470e33a3a707827c60c51932423b1645bb4f81b41b320f5825424261b30006c820f20f00072d0030413b000c02d30301c71a7213a534871d3423d73413df6f5342000, 0x46b3a03d26ea48f0008194417db7400cb7708028408650b682d84b77642f86725748677417d82a34209c3ed11f04172d37a1782930033b030301c71b44385a48c40012c83142075e3f514286c40549347e8320f10bc46171d4663d72ce46b, 0x48c4004054938310bc1b31ad01228730041170630a6d548f4f04f86f03562b43ae51a6c738b6a93a73e56da1b30007db4413802e83f267f51a0007db4413876c738029974c4f80004417db6c56ea35638b6c738029941f63b39918a25f57d4f0, 0x3b552d2d51071080ae5884d03be07f56f4cb0261b30007fc1081080007fc1071070008194417400cb7708028408650b682d84b77642f86725748677417d82a34209c3ed04172d37a1782930033b000c02d30371a12c75e3f586c38571b44385a, 0xb642f12c0cb77080282d84b77686725748677417d82a75e3f586c38547e8314200f10bc46171b44383220881c17840549304172d3bd3b029337a34211f3ed1b339d87119704d2723ac71d46611c7066da63d58d3d72ce3521c01b219d6f5686, 0x3cb6c734205506d67538b0262e168150d15d0550007db0416dc2282d571a3bd3b53cf6ec39d6e26f13af3420007b57443d92d500030301c71a00c02d1b32403c63da71d46b48f0246d57063b11b30008194417db00c02d01c00371a840865740, 0x30301c00371a84b77671b7400cb77080284044385a8650b642f12c86725748683142082d77417d82a75e3f582086c38547e0f10bc46183220881c17840549348c1b36b16cb0503c672d29337a3b03003486b011f3ed09c0f83992a86aa41f4be, 0x5311a74cb0004130190190006ad6f80093883903e311c7216f93ed6f286f6f56af3974c800012c6f86ad71871e3cf7193e311f3ed09c11c6f90826f21b30000823906b06b10710820004136ef6fc08206d6fb08200010c3c44c806d000819441, 0x1173d809071a4cb3974bd0fc0d73693d56374370003d81763694cf12e14b6702cd4fc4e61d43690000641d41d40006ad6f814771a3f535638500938835d3900303b93bd70c3ae1404a36fe2bb0193914c77071071083e41b756567f10017652f, 0x93886ad3900303b972881743782184d68c7763ff7414233bd73781d70c80b2a473b0a126677029a85f1e34280b642f41a12c0bc06542076341b40548c41486b43150647e0ed45f1440f12b43853f546147c82014282420881c1b34c87193cf, 0x1770006ad6f87193d81473d577677980241d1174034140d301112c0092a404e3ae8101403883900301ea3fa3f506807a1e90cd17a45f7712740904bd0fc09e2465d44302543bf5124cb0004fd28828327f6f450c50709e3e46b909e0007676f8, 0x5c73731770004225f73ee2973736136093242970007678504a54237767710cd0144597ff81002c04e77980277d84678178249c78373875274875520741d40304c41c0d381a0a12a41e523d3ae00463a6053913bf0386fd5f739f1774e14dd15a, 0x81002c04e77d04c41c20741d1170d343340381a84678178249c78373875112c0a13886f84732041e523d69c35d42566d3ff3ae6ed17e1406ad3900304cb75e0a640f06a7714073564600cd0ba1e621953f0be0fc17726124926f2973bf430646, 0x6ed0043ff1403900301776fe3914302971ea3fa3f506807a1e90cd17a45f7712740904bd09e0fc2465d409e0007767790a640f40735621963a24926f5c76463732970004c87193cf71a7a77163d53d87677ff0098504a5423776779802459014, 0x16b63a34f64668524f09e0004c87193cf71a7a76ad6f83d81477163d57677ff0098504a542377677980245901481002c04e77d04c41c20741d11740384678178249c7837387514140d343381a01112c0a12a43884732041e523d69c35d42566d, 0x7ff81002c04e77980277d84678178249c78373875274875520740375141404c41d41c0d343381a01112c4732041e523d69c35d42566d6ed0043ff4c87193cf3d83d571a7167277a709e39739b6fe3914302971ea3fa3f50680cd17a45f5d4274, 0x3bd70c4a542377645904e7791e502c80269c77d20704c40341d41c12c09e71871e3cf7193e311f3ed11c6f96f26b039b0fc17775e7710cd23754109e00012c3fa1b30cd7711770000147670098506f83886ad3900303b93bd70c4a5423776459, 0x3f33bd42272c7437c06a86af7c186f3c77c37186f47c43e56e80047c56d33911770006f80093886ad3900303b972809e43472f70c3f33bd4226be7433ee6ae6c03c739b6af09e0006f80093886ad3900303b97287674370147ff85066d810741, 0x17700040d3e172144020a85984f80b4030a606885a7378028494a14a483a78800f44f4163fc0ea8693862a61600006f80093886ad3900303b972809e38b3ff17743416009e0000093886ad09e38b3ff7b97bc39a6f83900303b972814072f70c, 0x3e37213e13ea7273860003cf71e3cd3d572738600009e6f80093886ad3900303b970c7253bd4891b37193da11c6f96f20026942d90006ad6f80093883900303c671a71e7a73d87df1477de2d97d938b3ff1b300000948972d1607193cd71e2f2, 0x17a45f7712740a050e29528a27f6b940d3eb0994e44fb13a2464d575816c5cc7290710e12950000a56a97b11466f26b039b6af6ba3d040d0006f80093886ad3900303b938672f7256d67193c63d571e3860006f80093886ad3900303b9386719, 0x7714073560cd23c2195f537c36f3616b940d2344e401f5c92ac2c82c46805700e729500041301f01f00077645977973274578178249c7837387527487554037514142a43fd7a780241d04c41c12c04e8103f03ae3881ea75b3f506807a1e90cd, 0x6f81776943ff3ae6ad38b6ed0047672d93863900303b98214090147ff77681073245904e7791e502c42574535d80269c22948d78147377d78220704c49c40341d41c7832a40120d31257383fd01181a4337517a76f24146f929575e0a640f06a, 0x3dc1476b93d04160000b92d984f0310cb26628777077b2a401280281017883f44384985a48c4fc2d90000b976785081084d77642373781d80b2a401273b26628785f4fc1e348c42876476342f06512c2d900009e3c672d3cd7183f0041009388, 0x38b7671403903c672d3f03cd4227183e12950b98502d981084d77642381d80b73b77085f28735d1e34280b642f12c0bc06542076341b20440548c41486b45f47e4933853560f12b447c46120881c41670740d3b86b96422e036467d0b90003eb, 0x49777642573245904e77902c74535d80248d78147377d4ee78220420704c49c40341d41c7830d373881a4337512950a606807a75b45f1e90cd27429b7715120a20b90007768104071ea75e29777123e2950000093886f809e1776943ff3ae6ad, 0x31035e65214000084b77671b8400318650cb28727c17882b42301207848c44351685a1400000093886f809e1776943ff3ae6ad38b6ed0047671403900303b90b971a71e7167a73cd72d7271b33da3bd42c6b946a3d13f10147ff8506fd810391, 0x24a1ef1d829529713b1dc1fe2ef66e53a0ca2ef0001df13d58b2ef0007db84b7765df5391f20c766e2970000cf0c70c70007fc0c70c70002a12ad6562950006c82ef24a00006424a1b300014085c85b84f7fe86886186330c4a22cc2be36b31e, 0x8638618687fe00f40417c7533b884b3f06bd4220620413bd3b529725d0c123b2ef66e0272ba26024a1ef1d82955382600000620412b62e34856830d31803f62ef0007db84b6522ba2b91b32ef2481ce2971fe66e0ca1f253a2970007db84b575, 0x6b03946d385c85b85984f7fe86886186330c2a010124c4a280b2cc36b31e7371a119607326035a05a4aa0560350172952e348533f3356992600003f067d6502ed3354852950004417db85b8038056dc85984f85c2a019673744f3fc40310130c]
private def sub_c_0_4 : List Nat := [0x2608400318650cb85f1e317882b42342820440548c83f49e44349042f85a15b17d12c83182a42075e1793f58200eb0007db4410620410033b06dc4676bd14868117384b77671b3f044a3a46b10b96cb39a6af3a26e20eb3bd3b571a3cf6ea3cd, 0x3c36cd0980006ef6cc3a86f47b16b551109809800044184a14820435d6f06450c23e11730007b517339c3a41771400007db4410620413f071a0033b06dc6bd46714844a6cb6b16813a439a3940b91730eb6af6d384b3d73a27766e271b1407f4, 0x28c00044184a36a3277b528c47437525662c6cb4082600004417db03184a1774743750981794671486cb6f039418217371e7013cd0980006cf25618217371e6b23cd1790001820c271e3e13a53d65977141730003b81736ef2566ce27c09870a, 0xc627204d5096ac0703cd4c06420f803b62e2951cc5e30700001f63276082950007db0620417b549f1403f042200b25628c6cf70d0c63c36b56cd1a93af3ae1476ce3e43b36d828c0006ef3f03b827c0786ce70a6cd3c36cc3a01035164c4075, 0x7db44186882b8100620417b549f14000b6f23f084b17885c83f49e77684a84003180784942f82d47e44340548c17d83175c85a44282a86b8320bc12c1250f175e0a045f4203f530e20882009832736a26028c46714820435d6cb6f039a394, 0x15356052171f1080e860852d17e2950000642622620007db3b93e23ce6f828c00044174981e34780282c84d02c2f547376540826000044131d86881084d77642381d80b43277085f1e336a4280b642f8317631db3276cb25620435d17e608098, 0x6bd3c57df7de7da20571c28f46d49d4926081680dc71f34457816e15315156c66f2a32970004751511510004417db74981e7b536a84b31d80202c82c84d47332771c28f26028c49d49266849c78366c81004e01477d75146d24642626255b2d4, 0x3277b53ce2606bd3c57df7de7da20529571c28f49d49266849c78366c81004e01477d75146d2970ae40d56c24e15371f52d4160e857c2970000d21516524160001b324b6ef40d0007db44174981e36a84b31d80202c76784d4733277b53ce260, 0x76784d01445974981e49d49266849c78366c80281004e02c77d7527487554733ce31d2603276bd3c57df7de7da29529725d2f17651630d45711aa5745230b42600004751aa1aa0000cf2f12f10007db44174981e36a84b31d80202c76784d473, 0x29584d77642381d80b43277085f1e33754280b642f8317634744847336cb25607000044147286882b85247677674947747381e6cb47437525673329500044186882b31d09885247677674947326081e3276cb36a2052560980004417db7b584b, 0x18217371e6fd3cd1877012970007db84f2974671486cb6f039418217371e6fd3cd19570119500000984f6ef2561793b81956ce6f03a86a96b539f3e16f629700044186a41480b7672eb81042381d2950004417b5062041868810070098009472, 0x7db0620417b549f1403f04222561956cc6f03c36cd1a93af1476ce3aa3b36b56b93e42970003ae3a06cd6b26a98703cd6ce6f63a719500085c0091952976ef2561793b81316ce6f03a86a96b539f3e16f61310007db84f4671486cb6f0394, 0x4020d312c12577848515f1c92e32a841755d0f941600044141486a40315b29585c84f7fe85b4a244f3fc8610ea73e39a77484680b20a06800f40417c75383f3f08351611c11ca0d112b48540147c41733501318c45f5a72f8416000064013013, 0x15f2ed19c1c14855af3354a40007743f083541841915f0d31251064855642e34a400044105a01903964f4370004130390390007076f43a57b151143000039a86a29585c7fe85b4a241444f3fc8610ea00f40417c40315b77484f83f3f0416419, 0x3d708e4d74cb00041686a29520a41480b07339a85c7fe85b4a244f3fc8610ea00f40440315b77484f83f3f00d312c1254854182ed2e31c94170f955d16b4aa6ab3cd7013d708e4bd4c80003eb2da11d56a4aa0007743f070a4a40d112c47c3f6, 0x7fc11911900044141641486a40315b29585c84f7fe85b4a244f3fc8610ea73e20a80b07339a77484606830c00f40417c75383f3f04c83f68351611c11ca0d112b48540147c41733501318c45f5a729f4cb7013cd6ab3eb1b832a5b929f000, 0x49f4676cb39439a14880b7013cd6ab3dc3eb2da11d6d81474be5683d309422d5085942794c20000642792790007db07339a7fe00f40417c3f04221c918c3f54cb0d112c70147c3f63cd2ed6ab3dc3eb1b86d84d85292e60941195664c20f31b8, 0x6cb41685c84f7fe85b4a244f3fc8610ea73e1486f083f1ac1121a124c18252a1872b120a80b07339439a77484600f40417c7533f042229f3be1b841712b0f98354184190b815f0d31254852e355d24616b4c23d708e4bd29f0007db0620417b5, 0x46714824c1a16cb6f039a3940731823542b130452a1874164304374ad08e0757013cd6ab3dc3eb6d84a43f129f1b841712b0f98354194de11d1835294be1b40944dd0750004417db0700620417b549f6f200b14086a41440315b295131297467, 0x40577680b43c40a14149613100076315f02f25c40102f00086349084a40578342349c7766687490940007db0700620417b549f1403f042200b6f241480b86a40315b29585c83f85b84f20a75317c40444f7fe86130c4a23fc0ea1311121ac297, 0x14838b2976cb0094831b80007ff73785248d85543c76785081077685385645c81d80b25249646541448b81501473f0664714561871ca3f50b712c3f481318700041c43b0b812c7788203fa18700044149001485076782b81042b41e41a46d81d, 0x3ec47237568e29f00070a30b5af29f0001bc1c172d25c0007db0758674900620417b549f14000b6f225c6cb4671792971790004417b56f218225639435d17e2bd20a17371e7013cd25c0004058044352cb31d36a65220a0004410758674907b5, 0x7db44107586707075166c09486382b52477600d81042381d80b43202f85085218738540a49006b3f50d147c2ed4823352ec4800620417b549f81512c3f625c30e14000b6f23f01971793b829f6ce46735d17e2bd6cb20a39a3942f90091736f4, 0x1873858508524900620417b549f14000b6f23f030e1b86f017929f3b815f1ca25844741c33e33f8204804820ec2e32976cb25639a2a935d17e2bd67520a36f0090c24723e16a31790007db4410758674900620417b549f467483297009297000, 0x6bd07007500044107549086381082b86707049573a73685304e84d02c84e07000044107586786382b81007075166c09452477642300d81d80b43202f13140a17927b07000044107586786382b75166c09452477642307000d81081d80b43202f, 0x86b45f38547c20881c1420ed38820417e77035d0620413b046744a49a2668570b96f97192900693e10eb7336311fb0c50d74b212e4a74a81b20eb0004414ff3854000620413f017036f4cd67d12e2e04ec5031dc0eb0000620410eb7b549f6dc, 0x1e335d4280b642f12c06542a76342086a40548c2040ed86b45f2b43560eb31d32736a6080eb0007db44176784d77681042381d80b43285f1e34280b642f1252a43f082112c06542a86a47e14476348c40082b3f58240a07594200bc0f1461405, 0x48133e33f0d14804822b42e34a364f67d3972f00e417136f3614c05640460ac17017664028d2792836411700007db82b5315a60ca1700007fc0e40e40007db44176781038817e0620413b01403ff3ae46744a6f284d77642381d80b43277085f, 0x17000013d1765f81b800027f7291790004417db0753887677764230620413b06dc6bd1403ff38b0eb4762954902bd82b81018738506b81d80b2a413101485785543c40a0f785247a0ea02a35d3561898503f03bd3b54a517e3ae6ed00446744a, 0x6dc6bd1403ff38b0eb01485085285776782b8103ae6ed00446744a3f03bd3b577685542347643c81d1874a529502a40a80b38535649047a13135d0ea25217015f2ec2ed0654804820d13073356990e417136f3615af1794451301b85315a00b4, 0x8106ed44a3f00620413bd3b515817619f13e1b41aa07d4ea23c77175e45206847127435728a27f5931b800044174981e49d49266849c78366c7510a07710cd75b0a640f4073562195c724914d01763a4d007d07d0004417db0750620413883b0, 0x76782b20741d00e40346d4238524731e54ea50223c26177135775e1ea29f0007db82b5310b40ca4d657b0462970007db44101445985774981e49d49266849c78366c75274875575185276782b20741d40304c41c8500d381a00e46d4234731e5, 0x17020741d40345904c41c8500d381a12500e2a474981e35d47320446d4231e569c49d49201481017e6ed00446744a3f03bd3b536f36117929715817619f13e07d29f28d28364107d00044101445985774981e49d49266849c78366c752748755, 0x20474981e35d8572074032a41b841d04c41c12500e49d49285044a07d5312970e70ca25028a27f29f65532431661f07d0007db10f1191082d42ba2c756829f0007fc10f10f0004417db0750620413883b06dc6bd1403ff38b0eb85276782b857, 0x44131d32736a60829700074981e0df0c30b02050df0000640b00b00007fc0b00b00000cf0c30c30007fc0c30c30007db10811910f5291b80004417db0753880620413b04676dc6bd1403ff6ed00417e38b0eb1704591e569c76782b852473, 0x7fc1180df0004417db0620410753883b06dc6bd1403ff38b46744a6f276717e82b8570eb85201417045949d74946d47320704c49281e66820441d41c35d49c12549a78366c75107d1561b219d1a71b85702c70df2976f952f2440c557907d, 0x3b582c80285b35d0e117883f49e84003186a20442f82d4430cb26675c2860bc8341892a457c4cd17740227f2831180a05115020931700003d96dc3a43ff38b3a86a97b11180007db1190df1aa1a70eb75382b5310eb00017843511a1ac1770eb, 0x17080384a4108051784354dc77b44f86586124c7371a13fc0ea84973e24440d2792761d128657a31631a62b1700001d422d53b2860007db57959325d23b27f28362b2440004417db0620410753883b046744a0b107d84b7768676f26bd3f03bd, 0x20f54e3914f208429f0006c820c20c0004417db82c80380577b8652a07372c72c466e30b00023b3165782f90007db25d31a57829f0007db27f28322d65631631a62b28600082b5312440004417db0620410753883b046744a0b10c507d86784b, 0x58226317000065653b1f62f90004413883b024477b8652a073784984b77671b6dc80b07a1a130c2cf82c7fe4a244f3fc8610ea8678682ca24c40417c0046bd29f2f95a61835265ae1044171c93f530b12c6563f63fb1f62fd1435cb52a42420c, 0x753883b046744a07d0eb1190df0c586784b6dc1403ff6ed6bd1701391b41b224475377b44f7fe82c86886586130c2a024c11a3fc4a28032ca0ea2cf7371a11778058493a015373e28629f2792761d140d2f92c72c455c0f35635262ac18352a, 0x1830002446561512440007db57a5b528a28d25d23b62b2440007db82c8038052d42d02ae55c5630f30f30007fc10d10d0007db07d0620410753883b046744a0c50df0b11190eb1700c30b057a1b41b224475311211a6281700004417db062041, 0x2d02c42b656818300022e21b22154d10d0007db82c80380586530c2cf8678682ca77b2a07536f26bd6dc3880c310d10f0b01121771181b55110f324432632430118328662b28a2765930f30007db28d2795932860007db1aa1a75a65ae183, 0x81c7473f575935610d67d2e06b95033f11c45850b41df5551dc07d00038817436f36148a17910d0004417db84b7763883b06dc1406ed46744a77b82c8652a024c8037371a18050f310d1832445df23121c22554d0f30007db2d42ba2c7568244, 0x4417db3f00620410753883b06dc6bd42246744a1403ff3ae38b07d84b86777671b1700f382b85c17842383f49e84003186a84a40542f82d4430cb26647e49375c83135d0bc12c12583418985a2a448c2b442083243382a86b40020875e0a045f, 0x3f00620410753883b06dc6bd42246783f49e43584975340585c42f82d85d82786a17d0cb26644347e49375c83144282a2a448c18985a0bc12c12542083275e0a04002083f575981c6b02e086f6af39a6b95033f11c41dc5850b41df5550f3000, 0x6833f77c73e84600f8677fe47c01345f86a40315f0752ca3881a107d71a2f271d3f00620413b06dc6bd42246718c18f6b086f3c831f1ae6af6b93970fb3f12e65b655f25d0b410d1400002502e362b48533510d0004417db84b77671b86707d, 0x73e33f0d333577c47c3f615f01383545f12b4171405a739a39739b0fb6b086f3c831f1ae5b66b925d3f12e610d55f0b40f30004417db0f38024104dc82b77b44f3fc8610ea73784917c40484a8658682e34850d33f683512b41784b77671b80b, 0x39b6b086f3c831f1ae5b66b925d2e666e1400004417db84b77671b07d71a0752f271d8673f00620413883b06dc6bd4224670f380273782b1a184a41084684977b17c40400f44f7fe86886586130c4dc15680b3fc86a2ca2e30ea2cf068403485, 0x3f54850d112c3353f61c11406af5a786f18f6b01400004417db82b17c77b44f3fc40486886786a40315f3f512c3f68024104dc8610ea73784912b41784b77671b80b06886573e84600f40101345f0d12ed4853881a171a2f271d6bd46739a397, 0x1c941945f41712517039a39739b18e6b086f3c81142cd6b95693f13382ba5aa66e13d1fe5df0f30006af55d86f0fc6b01700007db44182b77b86786886a40307586530c2cf44f3fc40417c7370f307d3f00620413883b06dc6bd42246715f2ed, 0x1dc3f11c45850b41df5550f30004417db0f384b77671b07d71a0752f271d8673f00620413883b06dc6bd42246780273782b84a41084684977b17c40400f44f7fe86886586130c24c4dc80b3fc2ca0ea2cf06814047c33f0d1485469418835259, 0x1476b94ff3e41400004417db07d71a3f00620410753883b06dc6bd42246784b8672f277671d71b0f383f49e43584975340585c42f82d85d82786a17d0cb26644375c82a2a448c18985a0bc12c12575e0a04003f57596b086f3c86af39a5036b9, 0x24e64117400044176781085780b40381d2074237761700007db4410620413883b04676943ff38b6ae6a276781017e3f042244a84d77642381d80b4322a477026685f1e335d4280b642f12c06576320449a48c0b97193e171872186f3c8069290, 0x78178249c78373875274875540375141480241d04c41c12512c2a469c3f08103ae0044071ea24321975e40f06a77135623c5f517136337c36f6b93f117417939b0fc5441740004d91b44dd5310270610b468064024917900014b1635e05c21d6, 0x77642569c14104e49d74947304c01149281e66820443335d49c49a78338671966c3e17527217482330697551740a606875b4711e92430cd27428846062177135761834b08d1792f03fd6915ea1f514100036336f729179000776459779732745, 0x17e0620413b046744a20485549a4591e571969c3e172123311b0694b21740007db4410752a40620413883b06bd07d46786f6af3976dc0f36943ff38b6ae3c83cd1400148526a23ae6ed76782b81085717e3f042244a3bd3b513182d295476449, 0x14017012c1411410007db4410f30750620413883b06dc6bd07d1408500d346786f6af3973cd0148526943ff6a276782b81085781a14127b35d17452443c77642347618706573f2952bd4814a333e2b44801410007db44138885727b35d0f72a4, 0x86f6af3976dc0f31406943ff76782b85714117441c45904c1410004411700148508523ae76782b81085717e77685542347643c18773f29502a81525238535606635d3f61ca3f50d14816962ec3074801740000f30750620413883b06dc6bd07d, 0x7197183e10f300044139b85e17001485085276782b8108573f020777642347625273f2954960660f717441c0d312c1254820652e32ab55d17400018939b2a425c1ca1614db3f54820460d12fc5a71740007db4410620410753883b06bd07d467, 0x2f534740860317900071a84a0f34396dc6bd3873ff45a01274a3a84840a514100045969c2a470f6b071d70339b3d76af1400007db4410620410753883b04676dc6bd44a07d0f376769417e82b3ff6a214085e1416b017443c84a20435d49a0b9, 0x32736a3e171c6ab7210fc2330694b21400004397091f500084a3a44843ff08738b3a83a06a91410004411e545984a0f343906204171a14000c02d00414143d37a29332e17918f3ff45a01274a1e43a80a514000044184a15d35315c60618f000, 0xe463b5f31df27a0007e779965124814c60727958a19f16819d6055ae23b25c0000cf0bf0bf0007fc0bf0bf0007993b03b927a6dc23c0004411702a438876782b8570f306204184a8554591e504c69c41c1407b56f22d56dc6bd1416f81f531d, 0x52554813229f0001d80bf7e723c7997767377676dc3803362e425c16527a10752554813228600077654b52713b27a0004751651650007e779925c0bf1d827a5c721c5481071080dc5635c52b625c00024814c27a1dc13b58f27a00079954b0b2, 0x3362e425c25c00032e37a2de6502860007e723c7997767377670bf1d828637a2de2ab16514c5c621b5481071080dc5635c52ba21b0007e779929f1071080ae2ab13b52615819f56358a2482ab0007e779953954924813d58a52619d2ab000776, 0x7995ae57625d2766052f90007fc0d80d80007e77997672ab1ce2c719f19d2f932e5ae3360ca5282ab0007997676dc3365ae5270c72f900058a5250ae2c70007e729f2ab2de1071565272ab00021b7e723c79977673776716514c2866dc380, 0x58a27927659263b17621b00019d15617113b7997373802e43b95ca58a1df27663b21b0007997377e723c21b25c2ab0d80ab2f917119d58a27927660663b32e3806dc0d80002f958a27657658f32e2f900079919f1682f932e23b58f6052762f9, 0x8201032f96ec6eb3c121b0003803362e46552f90007996dc58f6e73b90b26d51a270e3b86e31a653210343b12c3f93f47783fa1422ab00079925c6dc58f3b927658a25c00079937a3b058a27927658b63b17625c00079973717119d21b6dc3b0, 0x58f5270b221b0002287ff85248d85576781081d80b73777685343c85685001445c73f25249627b0d86ed46541447a0d90ac10221b0d90000d86f079977676773781081d80b25206621b25c2ab32e37a3b02de6d51a270e1a641c43b12c7783fa, 0x81d80b73777685343c85685001445c73f25249627b0d86ed0d921b25f2287996dc3b946541448b0b20c70e41072f929f1cf45d44515f1ca25844c43b33f33e2421d04824804566e62e32e06e70046c46366c234a25c0002287996dc3b92c719d, 0x5271cf13b17115619d45d4455ca2f952515f1ca2581df13d10844c41c43b33e0d12421d04804566e66d410c6d500404d4ac2ab6386740a13b53f03ee6c46c22a921b0001630d505457430e5456c41ee1c00464c02ab0007ff85248d855767810, 0x22879927a5280ca10869052529f1eb19d5ae1eb00015813d5ca27a0000e717652825c0000d92287ff85248d85576781081d80b73777685343c85685001445c73f25249627b0d86ed7993bd46541448b47a0666dc3803362e43b921b25f25c27a, 0x6ed6c92283b07993bd7761dc13b2ab52815813d19f1c367c54c5465252c73b51cf10725f3ef44b55c5736c21ec2a208b6812a20000cf1ec1ec0000ca0b460c2ab0002287991eb1dc13b63625f2c775a19f6555280ca1eb0005ec1eb1eb000, 0x45c77625249627b79925c2283b037a6ed46541447a6c91eb1630d50542b52a22fc15813d19f1c36552c772f0ca33c54c4821cf2ed45d44c2421eb0005280ca0b465559202925f4cf2fc00079925c37a6ed45630e2a227a5280b459258725f2a2, 0x3b03bd47a06615813d19f27a6552c71dc13b0ca25f54c1cf45d44515f1ca25844c43b33e0d12421d04804560d56741ee6c72a52a96cb0d500033f1ca1c304a1c63b54c53f03095b01ee0001630d505430e5736c75461ee04a1c64c10d500043c, 0xd55280b410859229f25f1cf45d44515f1ca44c41c2421d04566c763830e0d500012712972f1d00007670147ff85285048d73785581081d80b77685343c85645c73f25249646541448b27b0d80d921b32e2de79937a2f96ed0041eb04d25c228, 0x2de2f90d56d56ec1eb0d50001eb52819f1c352572f10a3c170e1eb00010812752572f1a23c170e1eb0007677ff73781085248d77685385543c85685045c81d80b25249627b7990d901473f21b37a32e2de2f925c2283b00d86ed46541448b004, 0x1eb0003c47677ff81081d80b73785248d85543c77685085385645c25249646541415f1ca25841c33f33e0d110c4824802c32b35610d90002287997677ff81085248d77685373785543c85685045c81d80b25249627b01473f0d921b32e37a3b0, 0x70a10a1ee13045d44521815f25844b33f0d14822ea2b35651ee00077654854c21c1ee0006ed7677ff81085248d77685373785543c8561976d56ec6f085081d80b45c25249646581501473f06672f6eb3ba70a70e0d93f512c3f61994003f40b7, 0x49646541447a16627b01473f1eb3c11ee6d40ca0e721b6556984812ea2ec4824803061eb0007677ff81081d80b73785248d85543c77685085385645c25249646541433f33e4824802ea2b367c21b0006ed1976d56ec6f045c7763c13f36d470e, 0x85645c25249646581541401473f0660b74802ec48133f0d14823fa3f516182041c1031ee00080b41433e2584813f52ed12c4824213f62061993f94000b70b70006ed7677ff81085248d77685373785543c8561976d56ec6f081d80b85045c252, 0x4810d900079932e37a2de2f92060007ff85248d85576781081d80b73777685343c85685001445c73f25249627b0d86ed0d51976f02287996dc6ec32e37a3b02de6d51eb1ee6d46eb3c11eb0008507677ff81081d80b73785248d85543c776853, 0x6f01eb3b96d52066e70d96d470e70a0b71ee3b148072d2ec3f048133f0d14821612e32b341c5641250660006ed7677ff81085248d77685373785543c8561976f085081d80b45c25249646581541401473f0666e370a0b71ee0d94803f52ec0d1, 0x3870b70007993a03ff2b015c3532866bd3803362e46510d900071a71d4090d50007674234391f56f740971a71e7b552c0b70007998507677ff81081d80b73785248d85543c77685385645c25249646581541427b01473f0660d86ed2280d5197, 0x57725427928d17438035b37370c2843676411740002b015c3536511740003803362e465114000044117001485085276782b8108570f306204138843914052443c77642347606673f02a0b73e16ab39b1742d571a0d540970345a0d93d73ff6af, 0x1741eb1ee5310b20e457b6061df0ab25453a21b0007997760c71fe53155513d1ee00013b1711565c61eb0000667ff76781085248d77685373785543c85685045c81d80b25249627b7e701473f23c3a46f839c71a12f1ce15c7993bd46541447a, 0x85543c85685001445c73f25249627b15c2b02867991406bd38744a21b6511582541746071eb0ab5a02500b21dc53921b0000667ff76781081d80b73785248d77685385543c85685001445c73f25249627b15c2b02867991406bd38744a0e7176, 0x77685385543c85685001445c73f25249627b06615c2b02867991743360ca0e413b1711565556500c70e40007991f21eb0e41581765c71eb0007990ca1f21ee5310b20e45a06062540ab1ce53a0e40000667ff76781081d80b73785248d776853, 0x47602a4230663530e40e40000667997677ff81085248d77685373785543c85685045c81d80b25249627b01473f7e72b015c2861406bd38744a21b1f225d1eb1ce12f0e417619f5752792761b363b2713580e40007ff76781081d80b73785248d, 0x1ad4af1740004410620417e17e00f36b155745a13b1e44831560007db3f00620413bd3b57210c63e36f06c738713b0007db6ed0f33f00620413bd3b56ac3cf0121ad11339d6c76f038b6b53a87093b870e10a0781a24ad12f000441767852014, 0x4410620418572077760e476785017082b25249685201447602a81042373f0660b70f36f67113b81564f47094836a26811560007db4416ed76785720777642371a3f00620413bd3b51563cf6c739d6f06a24837211b606911b174156000012113, 0x24d1fd0007db19f0e819d5a61ee0001b41b21535a614b12e5c21eb0004417db84a3474086381fd2541ce00044171a0b717001485085276782b81085706204120777642347625206673f02a4960e412f3e17111560091e44836cb68138b156000, 0x3cf0122296c738b6cb4772f540834770972123306940b4ba0c41ce3733671eb68b28a28d3263246121eb0004417db84a2f540834740b76782b8572653263241eb1ee52d0ae4d421b4e44cd12e1eb0006f66ab01506f1fd4e316c21b00060164b, 0x63228a28d24e29163867361335b2a321b21b00023b32465321b0004417db01476782b15643c85545985784a49d49274966849c78366c75274875575185217004c41c8500d381a46d4232eb1e500371a0b70f33f00620413bd3b56f67113b845a, 0xb73f00620413bd3b51eb3e16ac3cf0126c738b6cb6b52f54083473dc21b11c05c63228e24f6386731761ce58605c00014b14a4901ce00047514a14a00037405c1ce05c0007db6b521b37336f3776386910b41e01ff0464bb21b0007db6b56cb, 0x36f64071f27960525d23b69821b00000c38702d6f087139d11c6ac4773e113b1eb0004417db01476782b15643c85545985784a49d49274966849c78366c75274875575104c85041c0d343301185217081a12546d4232eb81042500e1e500371a, 0x1cd1630540d64a91cd0004417db00376782b43c84a35b1766b144a85785549d49274966849c78366c75146d4232eb1e517001481023c1cd24626370f6736050342d42d025d23b65c1cd0007db63228d24e58667314b23c0004417db3730e116e, 0x43c85545985784a49d49274966849c78366c75274875575146d4232eb04c41c0031cd6402540b428d27968072014d0171630540d64d04a919f0d60004417db01476782b43c85545985784a49d49274966849c78366c75274875504c41c0e7176, 0x85584a71a0f30623f01eb44a6cb6b06b168139a3a415d35315c6af6f83a26e239d0d63e16f63b83936d30d60007db06204176782b00343c84a44a3f03bd3b571a6b13cf39d21b1707093b870e0d60780d60004417db71a6b139d44a01476782b, 0x37a3e16f67113b83d96d56f80c64e502d00c0d60007db44115685076782b85743c85545904c41c0d301185217081a00e84a71a0b70f33f00620413bd3b505c0d66bd6c737a29332e3cf18f6ac6b46ed6f03e13e30c65be05c00044176782b43c, 0x6cb70e38b3ba07821d6f004d2170ef7134b50c00fd1832446955700e70ca6973436516072490ef0007b539c3a40091560007db0b776782b0f33f00620413bd3b571a15643c05c6dc0d66ac3cf6ec39d6e26f13af05c00044106204132e29384a, 0x6f284a0ef4846cb38b6f00c231d32736a28f0ef0007db44185784a85549d49274966849c78366c75185217076782b45904c41c8500d381a12546d4232eb1e56ac0620417b549f6dc1566ed6bd0140f33f03bd3b56f870931d1db32736a3b871c, 0x4410b705c0620417b549f6dc1566ed6bd17001485085276782b8108570f30ef52443c77642347625273f02a49612f71e31d36a2cb52c1837096cb3b838b70e6f04551a20670ef0003472f52a564b1830004410620417b549f6dc1566ed6bd, 0x7b105c0004417b576782b31d18343c84a32728f36a1830004417b517001485085276782b81085720777642347673f02a52c1830004411566ed17001485085276782b8108576f80c631d6f038b6cb26077685542347643c73f2cb02a18336a12f, 0x7093b870e70807827c5096420de16a35a52d67513916e2d25c255120f0ef0004411566ed7b56f24846cb38b6f018271e31d36a32728f0b70000f30620410b705c7b56f249f6dc6bd1566ed0ef3e16f63b812f18370371e14639d6f038b3a86a9, 0xef0004417b505c82176781084d77642381d80b4320b642f12c06542a29547e4200bc0f146176340586b48c45f38547c20881c4310ed85f77082b0f30620413f049f6dc6bd15630e6ed0b76f831d36a3271db71c6cb38b39a2a96f02720c604d, 0x1e46c60a572b3e53a86d812f0007db3874843ff0a576012f00044176781005c84d77642381d80b4320b642f12c06576340586b48c43185f82b42a29582147e1443f58240a01250f30620413f07b56f20ef3882a47592d56ab6dc6bd3e11411f5, 0x6c71e43cf11c6ac3e31410007db4410ef00371a76781005c84d77642381d80b4320b642f12c06576340586b48c43185f82b42a29582147e1443f58240a01257700f33f00620413bd3b54392a47596ab6b03e100c1f56f702d39d3cf43d12f, 0x80b3b870e07827c51621b0007db71a3f00620413bd3b51411db4843a46cb68138b1eb00071a0a544a1cd72b3a83877ab6e16f01821db0001cd1db1cd0007b57b61db0001cd1cd0001cd1cd0001cd1db7b71cd0007b57a81db0007b57a91cd, 0x6c0003e16ab6f63b80c613b6d36cb39324200002d6e200c38e3a26af23c0007db4413f04226f871a76784d77642381081d80b48c4320620413bd3b56a238b3a04082f56b26a92873cf01260e6c53223e46aa6f53bb21b7093e16ab6f639521b, 0x4327700657631eb6f871a40586b48c43185f82b82147e1443f58240a042082045f38547c0ed0623f021b23c2426ac70939d3b86f07083876cb6b039a2a90f86af4c055d3a203406c2d24c465a32b55944a0ff0ff0007fc0ff0ff0006c841306c, 0x42029540548c47e86b45f0f138546147c20881c0ef71a12f0ff6dc0d66ac3cf6ec39d6e26f13af05c0007db44176781084d77642381d80b4320657637703f00620413bd3b51eb0ff6c76b73e33e17210ff0004410f376781084d77642381d80b, 0x38e6aa12f00002d6ed00c39c6b10ff0000f30620413f06dc2282d57e13420d63e16f67113b87e03d96d51600c65570ef0006ac6f74390d60007db4410f33f00620413bd3b576781005c84d82177642381d80b4320b642f12c1250bc06542a763, 0x1880007fc0f60f60004413d784b77671b8673f075384a40847482b85c42337534783f49e84003186a40542f82d4430cb47e83149317d12c12585a83248c0f14202ce44282a86b20845f75e0a038546662c6701d50155fe4c01fb0a91eb0003ab, 0x8658684048673f00d312c4852ed2e355d5640150fe4bd25800044117877b86786886a40343573784982c7fe4a28610ea80b30c86540417c84b77671b3f08351ca1611c10d112b4854173351af5a74cb03221b0004136c8032032000475188, 0x37534783f49e84003186a40542f82d4430cb47e83117d12c0bc0f185a83248c42044286b6302082fa4666106481fb1d55fe2580004413d712f84b77671b8671eb17843577b7fe82c8688610f673718880b4a22b10ea84908e21b4191252581eb, 0x6620ca2710004417db84b77671b17877b80b0684357378468658687fe00f40417c3f10620413f00d312c1254854698352ed2e325947c56445f0fe3385201915b313d1585df66e1fe26500044139a6ab84b77671b86775384a40847482b85c423, 0x4417db3f04223f13d712f3a40620413d986717843577b17c40400f7fe82c86886586130c0f611a7371881b54a286a2b10ea3048468493544034a42654198351610d112b48547c4173352e61af6995200e60fe5662710b40ca10d265000563, 0x3e16f63b805c0ef0f30620417030ff1eb7b56f23c51566bd2426f038b3a06b20ff0003a51827152420007db05c0ef0f33e16f63b87030ff6ab3f00620413bd3b571a71145a71d6b12423d71413a44226f01eb39a3956f53ec2583e82656c51eb, 0x40542f82d44347e0cb29049317d12c0bc8318321b648c62c59b2b444282a42062d0e136f35020875e38571f67d81c3f52b81b067a6aa3951b00004417b51eb84a40847432737534736a62c1eb0007b51784351120f611a1ac1881b55201eb000]
private def sub_c_0_5 : List Nat := [0x77671b25857c13927105b4a60540326022710007db84b60b1f631631a5c930b2710007db28a28d0b15201b41b25822580004413e11eb72138b3a06a93ae6f66ab84b77671b8670620413f075384a40832782b85c42334736a83f49e84003186a, 0x50b1ee6250b12861ee00016424e5352860007db25d03e23b2f10391ee52a1ee0000642452450007db3c56bd4351881ac1780f61121eb25827127f28327a25d23b2f161227100044143573784666b6251b327a00044182c7fe4a211230c3c584b, 0x6f23c51566bd6ed4222426cf6f038b3a06cb6a91eb7213e36c53e41b017843577b7fe82c86886586130c1120f61ac80b4a22d80ea32807a3762711ee2cc31e36b6541b000044117877b43573784986573e84686786886a30c84b2451cb26225f, 0x84003128742f82d44317d0bc2711ad7213f71b00003a46f038b3a03a86a92710003e17fe82c86886586130c4a24162cc31e36b6cb3876f03a06a93a87212d83283766541ee0007db0ff3e16f63b805c0ef84b77671b8670f33f00620413bd3b5, 0x7ef57760761e1671670007992451cb28f10d1df0b453728f00066e0c71fe53628f00005401503264b1ee00002e46343506880280448702e0007db4410ff3e16ab05c0ef84b7768673f00620413bd3b51b071a3cf6c723c39d1ee82b85c83f49e, 0x1fb29f66a03e0c153c2d42d066e15b0007db2ba2b666e29f0007db84085b80380585c7fe4a284b77671b75385980b02e30c8683f00620413bd3b56542d424e2d060b28426b51406104828f66e5721fe24a5df16713d1670000cf0647ed7fd435, 0x83412c0bc82a59b75e3f51b96aa6f539515b0004417db3a46ed39d6f03f00620413bd3b53cf3d984b77671b8670f384085985c85b40380b7537fe86886130c2a011a0f680315b02e07a4a22cc0ea31e1b518880536b73e1ee4a705e167326324, 0x413e16f63b833215b1603a41e46ed00427170371e2f215b0007db3e13326f63b86ab05c0ef84b7763f00620413bd3b50ff1b000971e1413a43cf4226ed39d6cf6f038b3a86cb6c56a93d015b86584f82b17803128783f49e44347485f42f1ad, 0x4be1c90f94172c70004413ec39a84b77671b86738506834a37880b77b41482b42381241c4938312a92db6722b80006bd3c571a2f21412a20006f871e3cf2f26c71671b06ed6f039d29f0003873a444a1b000038b3a86b516700005c0ef0f3062, 0x84085f42f4438342c70003ec39a75377b17c4047fe82c8688658612a080b0cb8354a280f0ea1b507309a40312b1ca4174d818c2d20003ec39a84b77671b8672b886c77b17c4047fe82c8688658612a011a80b3f64024a280f0ea07309a12c778, 0x8688627997b56f249f1b511a3e26dc3a46ed2f96f03a838b6cb6b56a91880f67b15112d83283760934a705401503264c0480002b13543046512f90003a87401b06ed6f03ff39d71a7b51eb2c76cb2d200084b77671b8672c72d282b85c83f49e, 0x2fc0004417db17877b86786886a40384b77671b80b07343573784982c7fe4a28610ea11230c86544f40417c39a7b53f04193fb8351ca1611c10d112b48541733518c14321b5a74241ed4ef2312255521ed00082c4a106130c048863027861865, 0xea73e84b77671b80b07386786886a1ac11239a3f00d312c1252fc4854182832ed2e31c95084172460f955d30100044184b77671b17877b80b07343573784982c7fe4a28610ea86500f40439a0d312c4854694182591c941759a0f93d708e4bd, 0x4417db1eb6cb39a7b584b77671b8673f00620413bd3b517843577b7fe82c86886586111a0487371b580b4a286a0ea84907373e1ed0d312c12530148541828d2ed2e31c95084172460f955d1ed0004417db17877b43573784986582c7fe4a2861, 0x71a7b54f44221676d83f13bd3b529f3c584b77671b86775384a32747482b85c42336a37583f49e84003186a40542f82d4430cb27247e17d12c1250f183185a48c04d44282a42083286b2080a045f50d30e1dc62c1cc5e32255555ef0e7301000, 0x15f1c92e341755d0f93120004417db17877b43573784986582c7fe4a28610ea73e86786886a40384600f40417c3b37b58351ca1610d112b40148547c4173350131a461a62b31232631a5b53070004417db3f005c0ef00415b0620410f30d639d, 0x7fe4a28610ea40417c77b2fc41983512b41718c1a457c5205935290a80a80004417db17877b43573784986582c7fe4a28610ea73e86786886a40384b77671b80b07340417c39a7b50620413f028a28d26f5082463074194020d312c125778485, 0x3c584b77671b8673b339330117843577b17c4047fe82c86886586130c11211a0487371ac1b580b4a286a0ea30484952e07340373e3120a827f28350824625f3074194020d312c12577848515f1c92e341755d0f904800044143573784917882c, 0x85c0310cb48c40586786a82b49e42f83171b84044385a86b45f30e62c82d83f17d82a0a040004d1970bc27204870e26364116a5954d01aa1a707f4df0480004417db00415b0620410f30d639d71a7b54f405c3f03bd3b50ef29f1eb6cb39a167, 0x75384a82b85c42336a83f49e84003186a40542f82d4430cb47e49317d83185a48c2a982a86b75e45f74730e0486f43d72ce6700310004417db3f00620413bd3b50f305c0ef15b0d629f39d71a0047b54f41ed32747484a37536a84b776753423, 0xef15b0d629f8672a21b02d26ed0a527103104882b85c83f8400cb29a4430a10e91c30310007fe82c86886586130c4a22e53373812f90480007db44100415b0620410f30d639d71a7b54f405c3f03bd3b50ef29f1eb6cb39a84b77671b8671ed, 0x4ef5340150a80003f006207f02b86738b6f038739c6b071a41686882b85c83f8402870cb27c44301208c1ad08c0000a877b02b0cb02b00082b85c83f8400cb27227c44304d0780cc0a80006ed23c39c07f0007db05c7403f00620413bd3b50f3, 0x4417db0f315b0317093b870e8617fe82c4a235e80380577b05c7400cb4038652a073730c3108678682be1f50ef0d63f00620413bd3b529f6b708c6cb0f630a71a11244f17c3c538707f02b6f01953ba84b6522ef1f631631a5c866e21c20e027, 0x8617fe82c4a235e8038051f56b705c0ef0d63f00620413bd3b529f74008c6cb77b8652a018830a71a1ac73730c3108678682be0f61123c57b538707f02b6f019584b7760a822d0cc6082621d125857c1391535dc0a80007db31631a30b0cc000, 0x4417db77671b80b0687b55711cb2625345782252211325e95c35ea0612d04f65dc2161a40007b584b27f1d45341cb20e25860353b3240ae6250cc00082c80380584b22d2c40cc64d5710c71fe1cb5360c70004417db0f315b0317093b870e, 0x70e30a71a3c51f56b708c6cb38707f02b6f01957086b53dc3ba84b77671b86775377b44f7fe82c86886586130c2a01120f680b8034a22be3107371ac18807a8050a805b3644a60540150320c70cc1a405b0001a41f631653464d1cb2506031a4, 0x3b870e07f02b08c6cb3876f019530a71a7b53c505b82b85c17883f49e84086a85f27c84a32742f44347e36a34717d0bc0f11a25956421360eb0de71f13916e5515e020e0310007db4413f00620413bd3b50f305c0ef15b0d629f7400317093b8, 0x3f006207f0f30313cd0d61600c66f038b3a06b208c0008197b56f27400f30313cd0d60620416f87033d94393b86dc15670e6ed02b15e6f07ac5113a851305b0007db4410f33f00620413bd3b505c84b8677760ef15b0d629f7400311f57096b7, 0xbc0cb7700413bd3b53d91e44743756dc42207f12f3a02713a43ff4556d804d27268130e3d11c44c440810662c5902840a80008197400f30313cd0d60620413f07b56f205b3c56dc6bd39c07f08c1eb2710041823a56cb5112c751305b000819, 0x64559863135b1b41b21b95316aa0b40ca2fa60405b0008194410313cd05b71d3c87400cb82a0a01257700f30d63e10623f04660a81607087216b13b800c02d3a56d53a013b0a800086f0a80a57103ec0a80007db44181986f71a12c82a75e3f5, 0x77642382b8100f30313cd0d63e13f00620413bd3b586774085c17883f49e8400cb85f25777042f44347e48c17d12c1250bc8310f185a86c44282a83240075e3f505b71a00386f0a86f87034393b81416b170e30e40827c15e1a211c3d9474375, 0x77642f86725748677417d82a75e44347e0f10bc12c1780554891602661892a444004172d11c72129337a11f3ed09c0715836351b20d74a705500001c71a84086584b30305505b3e10247083483b871d6b100c02d0c66d548f0550008194417db, 0x6f77123d72ce09505b0d60240950004418197db39104112c75e3f50f180272d29337a3b070e3983c410c6bb5836356f51c01b219d0d734652d6820b11190df2bc4cd5800953e74bf56f02609500044181901c7400cb7708028408650b682d84b, 0x4417db3802994576334080c70007db84b05b3b84640a800081944105501c00371a7408408650cb7708020b682d84b77642f86725748677417d86c38547e12c8314200f10bc46171b44383220881c82a1784054934892f22661892a471d466, 0x72d29337a0c70034431ad01228782a3b070e08530f3003bd71b85a48c40012c83142075e3f51428203854054931e32474081cc6cb6b039a0f83936af3cb3d73b53426754f75163cf6a223c2610262e12262795d568150d02774c06c4b40e70cc, 0x44a6cb39a2a93936af3cb3d73426756ba4f76f46a223c2e12136d84f13e406c07606d4fb0b10760004130760760008194417db7400cb7708408651780950556b78020b682d84b77642f86725748677417d86c30e01c45e71a6ac30a0a83c6041, 0xcc63507600c02d7f839d6f00eb6b50ef03313b60e15b1f84b84f70e02bf3844aa01c0008196f54c73eb0e038415b0004413d736d6f53843eb13b00081930f4cc0e84ad0e03844fc3eb3d76f50ef00038b38a6ec6da3c10eb00081971a3c612c, 0x77080284044385a86725748686517848c4000b642f12c83142082d77417d82a75e3f514282086c38547e0f10bc46183220881c33d40549301c0550956ac6b745e3c61ad01228730e30a04143f0a872d29337a3b070670e3003c408510c30f0c7, 0x3b52a20550008197db71a6cb00c02d39d0034676d52d26bd6c43e23e63c66b972d72b0760008193ec6cb00c02d39d74030a3c443f6f57f86f03a80556e73c63b872d0550003dd3cc6c26b93c63e634205500044181900371a84b77671b7400cb, 0x8408650cb7708020b682d84b77642f86725748677417d86c47e0f10bc1786cb00c02d39d0550a56b56a93e247437536d46b3cf72f3d53ea6480550007db81971a6cb00c02d39d0033ec0550763dd6c26b93c63e60413bd3d93b07106d53cb2d2, 0x7402878408650cb7708020b682d84b77642f86725748677417d86c47e0f10bc1780a53e24743750a86bc3c605b04172d3d90a80000a83cf72f0a80003d53ea0a80a80004410956486f436d0a80006ab6f63930950008197db44171a74028701c, 0x246d546c3a26c46d93cb0c70004418197db7402870cb0128407708024438672574867741ad8650b682d84b77642f17d86c0a82b80c73e211c0694110a80003ec6bd6c73dd3cf72f3d53ea3f36ab3323991e46aa6ba72c3cb0c70008197db441, 0x85a12c83142082a75e3f582047e0f10bc46183220881c17840549348c2993e23e644a1cd71000c7ab86f3d702d18233211d0c730a3c408510c0cc43f4aa0977f82bf6f00055163a83a72766e33dd09251e09700081975e12c08506d0cc0003d4, 0x82d84b77642f86725748677417d86c3ec2b80976bd6c73dd0eb7104f404172c3c60550007db3cf3cc4eb3b53c63bd72c0eb0004417db81901c7408408650cb7708020b682d84b77642f86725748677417d86c0552b83ec71a28701200371b443, 0x30a0eb0007db3e26dc6bd3a42716ed39d0a80007db01c71a0550a53e20976dc6bd3a42716ed39d0550007db0a53e271a3d90410503c600c6bc72c02d3cf3c93ef39d72f6f43c13b456b09700044181971a01c0550a87408408650cb7708020b6, 0x4677ab02d70e18230a0762b86bd0c70550007db8193ec00371a7403dd0ef3bd3d93b044a1cd71070e00c7ab3cc30a02d1823b546c6d52a22d213b00004172c3c60ef00081971a7400a50a83d90410503c600c72c02d3c93ef39d6f43b470e56b, 0x87162c4ff1d50155cd1ec20e61040b1fb5f90dc4b906e0a87040c70003c23c370e0a80004413853ec2db3786860760004418197db01c00371a7408408650cb7708020b682d84b77642f86725748677417d86c0550eb3ec13b0a844a1cd71000c, 0xa80007db81944184074086725748684b77671b01c8650cb7708020b682d42f77417d86c38583117840549305546671d3d72ce0760a53756860236f56aa4743e26b100c02d00371a47e0f10bc46144383233d85a48c1e36dc6bd30e27140839a, 0x82d77417d86c01c4663d72ce0760a53d972c0416f56ac3da0a83b109d4431bc2946b100c02d24071b38537568602347400371a85a48c1e36d33a06d535d2046415191d506e12d5cd1ce2464ce0230000eb1cb4ce12d00047512d0eb0000a8704, 0x8311784054930cb77080282d77417d86c01c05546671d3d72ce0760a56b100c02d6ac6f50c73c93d904172c3da2400a83b10233c36d53a43a06f002300081944105571d0c73c984074086725748684b7768650b642f8311784054930cb770802, 0xc02d12c82a75e3f571b44385a48c4000bc19704d2723aa0c76bd30e40844d62c12d6bc6c23e86d93ee1bd72d7272801290a458d4c510613b00084b05b24072d12d0003c93d904172c2400c700044181984074086725748684b7768650b642f, 0x600044135d3c32c06821a40007db3e215e6dc6d53c93d904172c3b11950003a43a06f015e0007db3e26ec6c727115b0007db4418197400cb77084086725748684b7768650b642f83117840549380282d77417d86c3d72ce0760a53754743e2, 0x4938310bc05571d4666ac6b13d72ce00c02d0760a53e202313b15b15e3e86dc3c93e06d90063d972c43f05b7f870a6df0060007db4413e215e6dc37547400c02d2ce3d700371a19535d2043b01a464104146f28226b0061bc3b16d33ad19858d, 0x17d86c17840549383101c0062f271d4663d72ce0760a53e20236dc3a43a03ff0060003c93d972c0414890230008194417db01c71a8408657400b642f12c0cb77080282d84b77686725748677417d82a75e3f586c38571b44385a17848c400405, 0x84b05b48972d05500044181900671a7400cb7708028408650b682d84b77642f86725748677417d82a75e12c6f86ad0092f27194407213ed11f09c14708286f01c0008194417db71a7408408650cb7708020b682d84b77642f867257486774, 0x3bc6c50820008194417db8408650766ed6bd7400cb7708024438672574867746bc08272f70c3c13bd70e41202b0820006bc6ed6bd6dc0cb29a1c30a13e33ba0e970e6f03c13a838b7277046c23b30820007db6ed0040556c96e04343bd70c076, 0x6df6b46ac3c82393aa7027033c402b70513b0007db3e271a8408656dc6bd3a407608213b6bc4293cf3bd70c08200084b3c605b72d13b0007db8408650766ed6bd6dc00600384b6ac6b146770308205b12d72d7276f03da3b13a838b70e7043c1, 0x39b6b36c03c81a700019802d00c45b6c06bf39b1980000036c97c543439172f7033f33906ba45b6c039b1980004410036b16bc5576b46ac7c52393474087033ba72f3ea3f33c16316d96ba6d438c15b00081972c7406ed6de7416e03af39d871, 0x7db81900371a00613b72a7bc7c07c17c37c472c7df7400cb7708028408650b682d84b77642f86725748677417d82a44347e0f10bc17815b2661892a41981a700c02d6c97c543439172f6f73ea3f31290a46ba39b6315800d71b44a915b0006bf, 0x600371a0b642f12c80282d84b77686725748677417d82a75e3f54430bc72c3dd3ef13b72a3a47bc7c07c17c37c415b1ad2f22870506bc00c3cf02d72f7c539d3d53f330a6d96ba6d53903b46b37076d33ea39e59b6f61b93956f515b000441, 0x71a15b0a51cd3ec7ab7101467b47b27b315b0007db00600371a84086584b3e20823d90417df15b3c605b4896b15576b46ac00c3903da7033b143f70e7f83c46df70570a3e06de15b0008194417db0823d97400cb7703758408651784743e2, 0x2b811d4fc0151ac6d50cc1b00423dd64c6b96c20333e63e505b6bb1c00006e73c63b872d1b00001b03a86f01ac0007db71a01c15b71d19800c02d39d3e20823d90410ef3c63ef6c956b3cf3c172f1a700071a01c15b71d2f244a0500823d9198, 0x3990f855914100081944171a01c15b71d19800c02d39d7402870cb0122f200600384b77671b77080284044385a8650b642f12c86725748683142082d77417d82a75e3f582086c17840549347e0f10bc46148c30e3904087021a70a53322db378, 0x40549386f1c06b31416bd0824676c40a53327023c63e672d3b83dc6d56d83a80060001416c93cf3d31f80a56a91e43990ef6ba3ef1410007db3dd0ef3bd3d97563321f80008197db12c3c63cb0413bd3d93b50a53323cf1412db11d3e66c52a8, 0x15b71d71a0066aa7106f50823d90ef3dd6a96f43920060008194417db71a01c15b71d19800c02d39d2f200600384b77671b7400cb77080284044385a8650b642f12c86725748683142082d77417d82a75e3f582047e0f10bc46183220881c178, 0x51308200001c0416e06f00624896df6ac70a3da6de5116f33e05133b17143a83cc6d56b41480820006ed0417ac1826e03c64893da6ac01c00081974071a01c15b71d19800c02d39d0063ec0a56f40823d93e00ef3b41a756b70e30a00600001c, 0x3920820007db7b56f23d97df7de7da7d908201c6ed0413e20042406c972c3dd3ef6de3af3a16df1413a56b515b6f40c73c871e15b0003b43b31847026d43d53ab12f6c66aa39915b00051151314100001c6ed0410820042406ac72c3a53dd511, 0x7407df01c7de7da15b12d6c96c172c4671eb71e70002b7033d83d512f7276de3ee1980000416e06f01ac1671413da15b0007db7b56f23d90417df7de7da7d901c08215b6e06f03404896df70a6de3e03cb7146aa6f53da3b63b76d53a86b5707, 0x1983bd70c1a76f01ac38b1676a97b15113e36bc05b3da72d1980008194417db0067b53e20821983bd70c6dc3a46ed8407400cb77080244386725748677486512d6c929a1c30a10e91a70008197db8408650067b53e20826dc3a40766ed6bd6f2, 0x1eb0007db19800684086584b1773ce6bd6dc05505b39c72d7276f00e238b3a01486b26a93c61c06c56d63d57093b13c16ff0550003e57217083da3bc7096fd3b11c00007db0243ce6f81a70007db0067b56f284086584b3e20826bd6dc3a4076, 0x3f582086c38547e0f10bc46183220881c1784054930556e76db09e39c3ce32736a6ed0766f06e06bd30e38b3ae3562b43a03bd6cb6c26a970c40842c3dc29a1c33ee2e01221eb7216d967d1033f317136f53162c0e726f63f0550003ee2e0564, 0x6ed04d0764220e970c72f3bd1290a472c3ee6df70a1064c51710000cb29a1c30a10e90e90000cb3f31c672f29a0a10e90760008194417db1980067b584b77671b7400cb77080284044385a8650b642f12c86725748683142082d77417d82a75e, 0x3e03df6b71780007db7b50417df2407de6ed7d917100049f2d538812d0004418190061981a77400cb7708028408650b682d84b77642f86725748677417d82a4430556dc17112d1776ed39c0550007db81912c75e3f50cb6bd6dc72809e39c, 0x3ef0760e96de72f3af1716b73904227096d43c10060003a53ea7211710007db0067b56f205512d7df7de7d901c0411981a784086584b05b1710e24890096f06df70a6de3cc1c61eb7093da3df71405b0003b13b66fe1eb0001483b71786f51c6, 0x86700685c0487406ac6b739d71a7b51a77df72f7de3d57da39070902b3c16ff0550004418197db84b7767408678400cb0b625777086542f82d48680212c77444317d82a75e3f50067b51981a705512d7df7de7d96ed05b7436c172c7da6e06c9, 0x45f31725d2f15a60760004418197db3ee00685b80380585c7fe4a28610ea84b77671b85980b75302e06874084f25e2a030c86800f40417c4030d312c4854694188352ed2e02591c919b47c66345f4175b30c830d33b56f6612ba05b0008197db, 0xea84b77671b85980b75302e06874025e2a000f40417c4030090553a527717111c72172f3ed3ac02428c1261c26df70671a3ee39d6de71d3d73c96aa6c438e18805b4198351ca1611ba0d112b10540148556647c41732d2ba0131af1be5bd661, 0x4020d312c12910677848515f2ea5650c80008193f384b77671b00685980b85c75302e86840417c40384f8351ca1611c719c0d14855b233c0c80004418197db6e08676ed00685c6c90488682b17416c130c84f30472c04185b8038057fe4a2861, 0x7db6ed6c96e086700685c0480763e272f3f372c0c86df3ee6ba42239a6dc0823dd71a6a90c713b0c70007db3e26bd08271a39d71d6b40c70e90008193f38676ed00685c8682b130c84f30484b77671b85980b75302e40417c40370a0c83f6, 0x3dd0c86ad3c971d0d54586b713b0008190a53dd44a00c02d7f843f1cd7ab71a1827e77403903876f86d53c930a71d0c80006bd4120c70000767b50050760007db0766e08676ed00685c6c904874172c3e272f3f30c86df3ee0e94220c728b076, 0x3286541980000767e772a0a37d01cd7ab71a44a00c02d18272c4120c80c800011c71a00685b85c7fe4a230c86186884f8672f22a671217d00044a00c02d0767e772a0a37d071a11c0417f843f70b1cd7ab1826c90a572c00684f84b77672f0c7, 0x5013b86f3c76b06bf39b13b0000504386af3c839b6c013b0000767e772a0a37d071a72c11c0a544a1cd00c7ab02d18213b02417d0c86c43dd6f819846f0c800071a00685b85c7fe4a230c86186884f84b77686771d0d52cc31e36b6b73762d8, 0x85980b85c75302e84f2a08684033ea72f0243e21261c26d538719c3261fb32d4851612dd5aa5d00eb19c0007db81900685b80380584b77671b85980b85c75302e86884f65b2d424e2dd6114854260d355f19c0007c570b7c67ca7c77c819b000, 0x21c0007db81900685b80380584b77671b85980b85c75302e86884f6602542d62ea6164854260d355a2160008197db00685c30c84f2cf8688672ca85b80380584b77671b85980b75302e7403261ef66025461e61625f1c70007db84b77671b006, 0x3d70247031c70007db3a43e26e772f3ef3f36ba1c70007db43400685c30c84f2cf00c02d0048688672ca7e785b80380584b77671b85980b75302e2a040319c7213a41b53e211a6d572f3901c72161f233c4851612ea5a521c19c00014a0eb5d6, 0x85b8038057fe4a28610ea84b77671b80b75302e06874025e00f40417c40305b4198351ca1611ba0d112b10540148556647c41732d2ba0131af1be5bd66145f31725d2f15a605b00000c02d6c92f20044343916f719c39b1c77213ed3ea6aa72f, 0x40417c84f2ba2e966147c3130d15aa8352160007db7e700685b80380584b77671b85980b85c75302e32625d6611b362561906410500006426e0640004418197db00685985c84f2a086700c02d04872f1c21263ac3ed3c946730c3048682b13d7, 0x2f90550007db44181900685985c84f2a01c21268687fe84b77671b8672166510634a901516133f0d347c55f2ed16100084b77671b00685980b85c75302e8684034855aa1611610007db81900685b80380584b77671b85980b85c75302e8687fe, 0xc02d7c504119b1c76c900685b80380585c7fe4a284b77671b85980b75302e84f2a030c86186886700972146f3c93d72b13543040550484676c417146e3ed3ac0f618838772f3ee6f56aa6d41261c239505b6d91051610322f14a96610632ba, 0x1d866a24d2ac6225d71d110500081986700685c8686d52be84f30c31084b77671b85980b75302e74066124901761951027810500000c02d00685c8673cf0483ba6b46d539005b0004417db72c0767e772a0a37d071a0c813b7bc7c07c17c37c4, 0x5e5e521c0000cf2ee2160000cf0bd0bd00081986700685c30c85b7fe4a28616b436b8682cc84f31e1ee84b77671b85980b75302e74065824650560f2801610008197e784b77671b00685980b85c75302e30c86884f7408676d53102be1052fd, 0x12300047518118100081944186700685c30c85b7fe4a28613906b436b8682cc84f31e1ee44f85984b1611ec4ed2f10bd2a01a111a1b500c02d80380577671b80b75302e06874026b2805055102452620560172865ce6054375794d42233451fb, 0x1ee3891610bd2f11ec2164ed21c1235052786083450574ae05e62c1645e55e022305b0004130570570008193c900685980b84b77671b09f00c02d7e785b80380585c7fe4a28610ea75302e74024526225f5ce5755782222231811354244a8123, 0x553a43e26dc3c905b39d02b0e97033900550008197db4413a43e26dc3ef00c02d6c97e73c905b72f3f36ba6d93dd00685980b84b77671b09f85c11a84f2a01b585b7fe4a206830c86186844f7408671053903b424c1a16b430a2cc31e36b6d3, 0x50b0e80560174a967d0632e967c12300081900685b85c7fe4a28610ea40417c7538591de42412b0b88351050006a96f43920e90007e73903876d505b0008197db0c80767e772a0a37d07bc7c07c17c37c471a72c04174013b00c02d7c519b1c7, 0x84b77671b7400bd2f11ec4ed12350526225f6085105753590560e863c4a926906346963b32d28d61f1610008197db4416d900685985c84f2a01c212600c02d85b7fe4a284b77671b80b0688687408672511dd27860835934505710562d25f575, 0x1cb25f4ed12325d30d57765c2541230008197db44100c02d86700685c30c85b7fe4a21ee80380585984f2a074050524526225f64b2b534560525d30d5ae6061751810008194417db39900685985c84f2a01c212600c02d6bc85b7fe4a244f753, 0x6d93f26d339900685985c84f2a01c280b84b77671b09f00c02d86730c85b7fe4a21ee7401611812781236012b534560825d30d5ae1bf1755b16993111230008197db74086725100685985c84f2a01c200c02d6bc85b80380530c44f84b245426, 0x81900685974050551025f1610008194417db00685985c84f2a01c212680b84b77671b09f00c02d86730c85b7fe4a21ee80380574012326b2805105051810562454262621cb2f15756050e83594a906363b2541df5371230008197db4413ef, 0x3cf86785c30c85b7fe4a286136b8682cc31e1ee0682a044f00f6d556b6f87091967214583ed72f41f46c6f50e93dc6bb6da3a738c6d31230351ef2161d84f51612781dd10545f17550b01a03a05765201a00081900685c75374025f064611175, 0x7c405571d0d56bc6c13cf00c02d7c539d30a05b6c401a0243b472f6f43dd45e45801a0004417db81972c0767e772a0a37d000684f84b7760550d56c171a71d00c02d39d7400c87bc7c07c17c37c47c530a05b6c43ef85980b71b09f04119b6bc, 0x84b77671b09a3ec4ae6f56aa0843b76d36d93896b93d16ab6f63950760007fb71a05500000685b85c7fe4a204186101a37b8688672df30c84f32f05401503264d03a0008197db00684f84b77674072c0767e772a0a37bc7d07c071a0c87c17c3, 0x1a0413c606200685b85c7fe4a286137b84b77649830c84f32f71b85980b75302e06800f40417c7404fe26b2806062b505663450f29d25977c48533f1050004413d700685985c84f2a030c7fe1ef2fd5b516d1af69f5b83050c800000685980b, 0x1c66ba6ac3ea3c96d93896b93d16ab6f63953ad24c8592a01a16d67aa11c1b511a0763a480b71b08e80380575302e74005a07e06e0390c810526225f12357532614c61e66625405a00000685b80380584b2454262621cb286579123000819441, 0x72a0a37d071d80b71b6b408e74026225f12351850b1ef28005660607e0008194417db01a04124000c7f843f3b105b84b7760064980246c785c8688672df84f86130c85b7fe4a237b32f47972f3f30e246772a0a37d07fa0553c671d6b43d76d3, 0x3c96d93896b93d16ab6f63953ad07680b08e7404fe1052802160c860334505a00081904100c7f843f01a2400e27fa0557aa11c00685c3b105b84b7764980246c73c66ac8688672df84f86130c85b7fe4a237b32f47972f6d611a8592a01b51a1, 0x950760008197db05a07e01a0412400e246700c7f843f3b105b84b7760064980246c77fa0553c66ac85c8688672df84f86130c85b7fe4a237b32f47972f6d671b7aa11c11a8592a01a11b524c4ae0923f372a0a37d071d6b43d76d31c66ba3ea, 0x49872a0a37d03c671d80b71b3b105b6b408e05a08407e4fe28026b7aa11c0246c76ac85c8688672df84f86130c85b7fe4a237b32f47972f6d63a43ea4673c975302e06844f00f6031ec2164e76061d505645d50b27961e33c4854692591d6634, 0xa37d000c7f843f7fa0553c671d85980b84b77671b3b105b4986b408e03a85b7fe4a286137b30c84f32f74005a08407e4fe26b2800762b56060350bf1d850b4b51d105a0004418197db74004100c7f843f01a2400e27fa05500603a85984b776, 0x85b85c7fe4a286137b84b77649830c84f32f7538597404fe61626b28027960650b0350350008197db01a0412400e200685c8688672df30c84f32f85b80380575385974024526225f65c50b25403561e07600081901a0412400e200685c24c72a, 0xa37d000c7f843f7fa0553c671d00685980b84b77671b3b105b4986b408e7aa11c6ac03a85b85c7fe4a286137b8688672df30c84f32f7400246c747972f6d63a405a25d2f10390764fe0352802b56030350008197db01a0413c62400e203a006, 0x4988688672df30c32f80380575371b7404fe26b2806062b50564ac06363325428d27965562532605a00081901a0413c603a84b77600649885c8688672df30c84f32f71b85980b75302e74065f2464fe6142800390008197db01a0412400e272a, 0x6f56aa39938c1261c23d26b93c93b26d90390bd2f11ec2164e705a24526225f5d35752222230e842412b1154188354a615f53313547c0d35c033b0350008194417db00685985c84f2a01c212601a0413c62400e203a85b7fe4a286137b84b776, 0x6200685b85c7fe4a286137b84b7764988688672df30c84f32f8038050ea71b85980b75302e74025e2a044f40417c40372a7f80a343f7fa7d03b105505b3c67aa71d6ac6b411c3d708e0356d519545a10119648f7216d66d34793ed6bb6da72f, 0x6f201a0410e228c84b7760064980826bd6dc15b05a0007db04101a0626df70a6de6f00e284b77600649801c3c66ac3da11c6f271d03903a3d73a06d54671c601c0006b470339003a0003df3da3b13b67050390007db81900c01a0412400e203a, 0x70a6de01c05a00907e3a008201c0000090820763cc39038b1eb6a97093a73da7210820007db71a7b528c4676bd38b6a96b23a73cb7211eb3da7090820000090e271a7b528c6dc0763cc3901eb6d507e0000093cc6b71783da71407600071a7b5, 0x7e728c15612d6dc03500071a6b13c601c0007db00684b77604101a49801c02d6ed00c7d944a0507de7df01a0007db04101a06284b77600649824001c44a0506cb6c07df7de7d96df6f038a01c00001a0412400e206284b7760064980356df6f0, 0x28c4676bd6dc72742c38b6b93f142207e0823cb1eb0847091670920003da3df7140840006ac6b20393a003a0820003c67ac6ac3da07e00006284b77600649801a44a6cb01c12d03505a6ed4572406dc6f038b05a0006c430271a6b13c605a000, 0x6ea7f843f3b17fa05b0556c73c603a3ce3d271d05a0007db0e209271a3c66ac3da11c0626ec0243e26d57063b10620007db09271a3c66ac3da11c71d0623bd3ae3a00096b403a3e23d938b03972742c6b96d93f10620007db0623bd7b512d6f2, 0x1050004703a03b06d510500071d6b212d6e76c438b0c800000c02d6bc6ac3e311c7e77f803543f71d3ba05b03a6c43c93b04510920007db01a3bd79e00685b85c7fe4a230c86186884f84b77686732f2df49837b47905a00c02d2400e20626f0]
private def sub_c_0_6 : List Nat := [0x486e76f038b0920007db05a6bc01a3bd79e00685c86700c02d0480920c86ef6cf3ba0920007db6bc3bd79e6ac3e311c0926f00c81051231354676e76c444e70e38b3e21ac6c27046e90c800011c3d93b07061350003ba3b16bc12300003a105, 0x85c8676bc0923cf71a7b512d0356c46ed0486e76f03ae38b6c27a30c83e31676b51a742c3ee6d93e43d36f51473bf70909200071a7b56f21411ac1a772142c3dc0c80007db05a6bc01a3bd79e00685c8676ac3e311c0926cb6b112d0356c46ed, 0xea71b85980b75302e06874025e2a000f4044034013f50d112b12c47c4174192ed0131af1ba48545f32d31f5bd1750003913966d11610007db0243e23d26f815b0006c902d00c44a12d28c7281050007a37260c80007db05a01a3bd46879e006, 0x17515f1c91ca47c4173f633f0d111511f4852dd2cd56d05a0004417db81909238801a05a3bd79e4344680c86c902d00c44a00684f84b7761050d515b7283b03d96f83d76af6db38d16170985c86885b7fe4a286130c8672a67213ed438803805, 0x4470f00d00007b57100920007db81901a3bd00685b85c7fe4a28610ea84b77671b85980b75302e74084f25e2a030c86800f17c40386779e46805a0923884346db6c90c802d00c44a1050d515b7283d93b06f83d74386af38d1617092a67213ed, 0x84b77671b08e86117c4031ca3f60f17fe86815f47c33f85b4a230c3d23f16c76d967f18e0f633336735c69a0603724a872903206e5735182620f000005a00685b85c7fe4a230c86186884f8672a60040077ac02d6f200c4380070004040d03fa, 0x30c84b77671b74086771a0037e124d2cc2c87e06b15570483a52ac3543046bc3e172d6da1201bb3b03c913502b0f06b96d839a45a6c76d41261c23be6d967f33306369a4b00600f000081944101a00685985c84f2a005a72d1bb1206da6bc80b, 0x1b43e133318e17569a5b01910603726664a832605401503264c0080001880f652017500005a01a00685c8670f012d03520172d6ed3e10481050f00008197db4413ac00685c86117c8594031ca3f60f184f7fe86815f47c33f05a01a85b4a22a0, 0x84f7fe86840315f47c33f48500f0d185b4a28610ea74025e2a01c941711517c1ca3f611f2dd56d2cd6aa6f50f105a01a3bd30c8673ac0070f07a06d73b57a23a52b13543043a60083d22c92cc7ac72572f6f21201bb3ea1286b15306bc6c70f6, 0x47c33f05a01a2a084b77671b3e172d1201bb1353b03ba6d53a06f06d31011963bb6d967f3330566a74ab0601780004703c91353b04513ba1750007db05a01a3bd7a07a23a63d246b72f3ea0f00008194417db84b77671b00685980b85c75302e, 0x37e12cc7e06b15572ac0f02c817846b48f0246d53143c41a570e35e2be6612fd6a05b716d16d0000f005a01a3e33ea1753e117872d6bb3c93996b91780008194413ea3e300685b85c7fe4a286138184f30c33717c8594031ca3f60f186815f, 0x77671b85980b75302e00f3a015e3ff38719c65b6ea3263d22c96601780007db01a16d12d0353ce6dc6f03a016d00081944184b77671b00685980b85c75302e84f7fe86840315f47c33f48500f2cd86117c1ca3f60f101a85b4a22a030c86771a, 0x2e84f7fe86840315f47c33f48500f0d185b4a28610ea74025e2a01c941711517c1ca3f611f2dd56d2cd6aa6f501a30c86700816d38839639b2a67147ac6f24381786d54673b00080007db00685c86885b7fe4a286130c84f8672a62cf2ca84b, 0x48f3e33ea1753e16bb6da38c1810006d53c470e6d43ba3ad46b6ea3d21810007db4673b01780007db6aa6f501a00685b85c7fe4a230c86186884f86738839639b2a67147ac6f24381786d54673b016d0008197db84b77671b00685980b85c753, 0x3c972d3e13ee6bc3b50481bf00005a3ae38e1a13d26d83c972d6c43e11a500000685c8676c73ea04872f1a10007db12d3ce6bd6dc38e1810007db6aa6f501a16d18112d0353ce6f06dc3a016d00001a00685c86886771a0032cc6b10f0178181, 0x2a01c941711517c1ca3f611f2dd56d2cd6aa0d001a80380586700816d00730918171a0037e12cc7e06b15571782b11a51bf1c73d22c96dc1a16663d90f61f232625d5da66b27a20d2a32860070006b96d83891c70007db05a01a3bd00685c867, 0x71a00300872d3e103a0241476bd03a0007db05a01a00872d6f83e21e472572839a4343cf6cb6c203a3c83c470203a0003d93b06f80080008197db84b77671b00685980b85c75302e84f7fe86840315f47c33f48500f0d185b4a28610ea74025e, 0x85b85c7fe4a230c86186884f86712d6f272d0d03e13dc2a66c203a39a16d00072d6c43e103a0007db09205a01a00685b85c7fe4a230c86186884f86700703a12d6f272d3e10d02a60096bc3e23e37250070007147ac0d00000926aa6f505a01a, 0x47c33f80380575302e39a2f73996c76b01261c200c02d39d6d50fe5261915a314a0eb65b5d01fb1910008197db05a00685b85c7fe4a28610ea74084f25e8592a03ea3cf11172f5301c211100072d03a3e13dc39a6c21810000926aa05a01a006, 0x1201bb3d93b000813530a1116bc3e11916cb6c500c3e502d6da39d3a76d56f00fe3871966c71261c25260070004418197db00685c17c8594031ca3f611771a30c84f31e84b77671b80b06885b7fe4a28610ea74025e2a01c94170b845f86815f, 0x4a28618688673762d868611100039a3991e46b60fe0008197db0926aa6f584b77671b00685980b85c75302e84f7fe86840315f47c33f4850d117c1ca3f605a01a85b4a22a086174086711f2dd0070e916d71a0030d571d2cc36b56d686376181, 0x8672a605a72d0091a76dc6bd72508c3e36bc1350008196aa6f50e900709200685c86885940315f01a85b7fe4a284f2a030c86180b84b77671b74086771a0d571d2cc31e36b1ee1117211b511a1e42c709a18e6cb4a70f611100000685b85c7fe, 0xd117c1ca3f685b4a28610ea74025e2a01c941700f8672d83e36bc0311142cd56d16d0007db0926aa6f501a00685b85c7fe4a230c86186884f8670e911112d6f20d02a60356ed3a56f01353e23a86dc11100000685c86885b7fe4a286130c84f, 0x45f75302e86815f47c33f4850d13f680380530c00f6bc6c53f02e30316d91142cd33856d2d424e28f66e57f32509a5724a70321810007db81905a09201a3d972d3e272500685c11a11184b77671b85980b75302e84f7fe86840315f47c33f485, 0x5a7256f500685c86716d7147ac6f21813cf0486f01ac45a0a83ba16d0004418197db00685c09201a1e46aa0070fe6cb0f63d93e26dc38e85984f2a018e05a72d11a1b511184b77671b80b0684031ca17c85b7fe4a28610ea74025e1c94170b8, 0x30c86186884f8670070fe11116d7212a66cb00900c02d3a53410241471786bd0033c50070007db1110070926aa6f505a01a3e23d91e46dc72572d1473a46ed16d39639b0044346ab15e6db3cd70316d0007db09201a3d93e26dc3a46ed1e4147, 0x84f7fe86840315f47c33f4850d117c1ca3f685b4a28610ea74025e2a01c941701a00f8670096ac4f439a1476b57093143c470e70830a2be11d2da71a66b12d1a711232632411130b1110003eb2da56d1110000926aa6f501a00685b85c7fe4a2, 0x920071113e23d91e472d6dc72539a3a46ed16d6ac1676b56f02d204839d71e6bc3cd0070008193964340046f76db0313cd16d0000076aa6f501a1113883967090241473b06bd1110008197db0070926aa6f584b77671b00685980b85c75302e, 0x7fc6ef10910c70e10900005a72d7254347281f50f31670007db81905a01a3ec0a53e23d91e472d6dc7253a46ed1114340046db0310f30d63cd1110008196ed00685c8676ac1676f00486bc0313cd1110007db81905a01a00685c8676f56aa, 0x81938800711184b77671b00685980b85c75302e84f7fe86840315f47c33f4850d117c1ca3f685b4a28610ea74025e2a01c941701a00f1672d53b00d56f87091153c939143f70e1093c42c35692cd43800c02d7f80044463ff1f53a04626ec16d, 0x2c630c2cf8672ca1ca05a01a0ea74025e1201bb3c95304362c81f56bb3e718118d1c75a86d93331810008197db44101a00685985c84f2a01bb1201c212686117c4031ca3f60f17fe86815f47c33f84b77671b6786ba0633334b0692060181000, 0x1a76f87090d539111543f70e1093c42c35692cd43800c02d7f80043ff3a018172d74616d0008197db11102470939170e39800684f84b7761a70d571b85980b85c75302e7fe86840315f47c33f48500f2cd6ab6f83d271a2a01c212686185b4a2, 0x3cf6bc3b84570f618852218d0007db05a01a3bd72d3b86bc3cf6d73b539d3ee1b06c26e538b18100081900711184b77671b00685980b85c75302e84f7fe86840315f47c33f4850d117c1ca3f685b4a28610ea74025e2a01c941705a00f16d024, 0x4170b845f15f47c0d175302e00f00c02d7f839d6f06ec10438b3ae6a95613292a12af65666b2f11910006cb6b06af39918e0008197db6b76ac05a01a00685b85c7fe4a28610ea74084f25e8592a00241261c21a770971a30a70e1811201bb530, 0x17c1ca3f685b4a28610ea74025e2a01c941701a8673c571a00345e2cc30a3b043f70e1093c42c356911511718e1913cf3c172f19100081944100685c30c84f31e8678682cc84b77671b85980b0684031ca17c85b7fe4a28610ea74025e2a01c9, 0xb0486f01486ef6cf3ba16d00005a18d7256dc72d6b76ac00901a70918171a7b503508c6bc3ba6fe70e3c418100081974030a18170e18100081900711116d18d6b76ac00984b77671b00685980b85c75302e84f7fe86840315f47c33f4850d1, 0x4221de6f038715644a6cb6af0fe1de0003a038b6a96c53e41de0003a53aa6e21bf0003e34532f63b56e76c43ee6c26e538b1a500072d0240757256bc3e319100000705a01a00685c86711116d6ac6b718d19172d7251810756bc3cf71a7b5035, 0x1ef00000972101a6d51de6c71983d23a06ea1de00000685b85c7fe4a230c86186884f8672cc31e36b6541a50007db0093ed72105a01a3bd72d1917081a56bc3b83f01bf6d51de1ef6bd48f1a71981910007db6bd44a3026b83e20091ef0006d5, 0x19101a0093c50033b084b77671b00685980b85c75302e8678683ed7212d884f7fe40315f47c32c70833f4856bc3df05a1bf1de2c366b17c1ca3f610c3c40d185b4a28610ea74025e2a01c941700f6b66c71981153d25696c52cd2a818e65b2f1, 0x3b084b77671b00685980b85c75302e8678683ed7212d884f7fe40315f47c32c70833f4856bc3df05a1bf1de2c366b23b25d17c1ca3f610c3c42a01bb0d185b4a28610ea74025e1c941700f1155692cd18e18846b2f11c25a611500081900716d, 0x6bc3e80484226f03ee38b6c21bf0007db00700684f85c7fe86885940315f47c16d32c3ed05a01a3bd85b4a28618677210093762d81913c571a0033b01a571d3c91153e34533b57223df3d24514501150008197db1ef01a00900716d1913c5003, 0x12f05a72d11a84f7fe86885940315f47c16d32c84b77671b80b75302e33f4850d117c1ca3f685b4a28610ea74025e2a01c941780380500f8671253df0ff2e33c82cd1145562a12a356456810403e6f06d86532650de7030de0006ed00685c867, 0x1c94171150073ec0a53e205a01a3d972d16d1e46dc7253a41bf03111484b77671b80b75302e86815f47c33f48500f2cd3cd6b11880f600311a1b98675560de01505e4a705e0007db81900685c11501a0073ec0a51e40f61783d93e26dc3a46ed, 0x2d485985c84f2a01880f684b77671b80b75302e7fe86840315f47c33f48505a72d2e317c1ca3f61254a28610ea74025e1c94170b80d101a55c55d0ca39a28f57f0de0007db81944100685c17c8594031ca3f685b7fe4a28610ea74084f25e2a0, 0x75302e33f4851ca17c85b4a28610ea74025e1c94170b80d13f680380530c00f8672cd11405e24e0de2462a357f5721de2f108e03d66a03d00041303d03d00000685c40485980b84b77671b0f639a0734bd1de0008197db0a500685b80380524e, 0x8197db05a11501a0073ec0a53d972d16d1e43e26dc7253a41bf0313cd03d71d03d0008197db11501a0073ec0a51e400685985c84f2a005a3d972d16d3e26dc7253a41bf0313cd6b118800371a3df0757fe86840315f47c32c1b984b77671b80b, 0xf34392f27030070007db81900700684f85c7fe86885940315f47c16d32c3ed86117c1ca3f60f133f05a01a85b4a230c7531153ec0a53e23d91e46dc72572d3a41bf0753df0314223cd3e803d6f21ed7033b870e35e3106a33767ac59703d000, 0x17d86f3d700803d05e7257284340de0007db0243e26f805e0008197db05a72d1770313e203d0007db05a01a00685b85c7fe4a230c86186884f84b77686700716d3ed03d2a611c7213e23d91e41186dc72572d5113a44346f23ff72871a0d53a0, 0x6dc05a72d0de0356ed6f27400313d63d86b26ac38b6f03a50c61822c714111500081905a01a00685b85c7fe4a230c86186884f8673880de7b56f22d528c72d6bd72543472803107d3d80d62a61605111180de00038805a01a00684f84b7760d5, 0x84b77671b00685980b0684031ca85c17c85b7fe4a28610ea74084f25e2a01c94170b845f75302e86815f47c33f4850d13f630c00f4048676dc6bd7251156bc3372e50486f007a10438b3ae6c22e03ee12266e4c404404400081901a7b512d6bd, 0x3d771d40c3ed11f2dd1223e172d46c30a70e1093c42c356a1220007db00704486f71a3d771d40c0de05a01a3bd6bc3cf4586d73b54eb72439d3ee03a6e76c26e538b1220007db7b50443e21a704400081944105a01a7b512d72d0070de0356ed, 0x7fe86840315f47c33f48500704486f1223320a52da11c71a0de85b4a230c86100918d3d737632871d1a516d0007db81902400704486f71a0de84b77671b00685980b85c75302e84f7fe86840315f47c33f4850d117c1ca3f605a7403e205e18d, 0x6d53c410c2c34aa16d0007db1220a516d3e644a00c02d04471a1cd7ab1820070de05a01a3bd3d41de3cb3cc6e772d6c41db1db0003b56d96ba3cf6c56ea3891de0007db05a01a3bd7a03a67a21b900000685c00f84b77671b85980b75302e84f, 0x7ab3eb1467b416d71d7b27b31220008191220a516d3e61b944a00c02d04471a1cd7ab18200786f33202484b77671b00685980b85c75302e84f7fe86840315f47c33f4850d117c1ca3f685b4a28610ea74025e2a01c941700f1db7023cf6ea3a8, 0x86884b77671b85980b75302e84f7fe40315f47c33f4857032c317c1ca3f610c3c42a06b41880f60096ac0d185b4a28610ea74025e1c941780380500f40486711e09a3ec4aa06d56a3321532d84a770506e11e00000704486f71a1220a51cd332, 0x55d70e2d030a70911f3ed5591db00081972d7250313cf6bc16d00012200704486f0030de05a01a6ac6b171d1783d76b47037023c411e0a500803d72d6dc7256bc3873e33ba1bf70511e00081900704486f01a0030de6b117871d3d770200685c, 0x71a86f12211e16d3b000685c12084b77671b85980b75302e84f7fe86840315f47c33f4850d117c1ca3f685b4a28610ea74025e2a01c94173bd80380500f0a53d90083d73cc6a96f43b53420953cf3a26c76e20f939a38b39d6f03876b02a8393, 0x1ca17c85b4a28610ea74025e1c94170b80d13f680380586729f2d23a207f45e39d30a10970e3c42c31046f01013871965616cb2492a10170f939a55d4ab25009f58c0b800000f38b1046c55613f12b36da1040007db81904400301a05a0070de, 0x4471a00685c8688671042d810900000685b85c7fe4a230c86184f3763281a51040008191220070de04471a11e3cf6c76bc3cb05a34242286f0311db00301a16d3b000685985c84f2a01bb12084b77671b80b75302e7fe86840315f47c33f485, 0x36b1ee00384b77671b80b75302e33f4850d117c1ca3f60ea74025e1c941700f10911c3d900840c3d707f11d2da39d0f90f61883874a86f009f38b1a56b907f0003ae6d93f23f16c76da38b3a76a91a500000f6cb6b00f939a2a85590f900011e, 0x4471a86f12211e16d1db07f3b51f83cc0090070001db11e00704486f71a3cf0b807f3ec3ed40c07f00081912205a11e0070de6bc3cb34204486f0316c71db01a00685985c84f2a071a16d1bb12086730c85b7fe4a286840315f47c3212cc861, 0x45f75302e8682ed48525e4a28610ea12c41912b41705a01a2a030c71a71e3ce3c56dc6bd72d72539c0316ed7284343372e50480446f038b07a3ae19a6c23301be66e4e002502500072d3ee3f06c26e56c46e738b0440007db05a01a3bd0070de, 0x18d72f3391c55a90f90003cb3cc6c472d6e73ee6c26e538b0b80008197db05a00685b85c7fe4a28610ea74084f25e8592a01261c253007f0004417db81984b77671b00685980b06885c40400740174085b80380500f8677fe84f3f50d147c013, 0xf90008194417db2f205a01a3bd3b56d739d0090b80443c518e00685985c84f2a01881b984b77671b80b06840400740174085b80380500f8677fe3f50d147c01345f75302e8682ed48525e4a28610ea12c41912b41739a6aa3eb3e46ab40c2f8, 0xb80443c518e3ef00685985c84f2a01bb1201b984b77671b80b06840400740174085b80380500f8677fe3f50d147c01345f75302e8682ed48517c12c3fb25e4a28610ea41912b4171430f61880f96c23f07243391c55300b447f5431cb1ec574, 0x1a3bd3b56d739d0440f90a512d3d90090b818e40c3ed0f06f56aa0e90f00002f26b76c74581090007db01a00685c05a2f23bd3b56d739d04412085984f2a01bb07f72f1b91f80f93e56b740c0f90008194417db2f205a01a3bd3b56d739d009, 0x7fe4a284f31e8682cc86136b1ee2f20ea74025e4040073f512b41705a01a3bd8592a084b77671b6d73b51b939d0441201bb07f72f0f90a512d3d90030093b00b818e1090f61884a80880f06b545e39a30a4d770e1af3bc6f40f00007db2f205a, 0x8682cc86136b1ee84b77671b80b06840400740174080380500f3f50d147c01345f75302e2ed48517c12c3fb25e0ea41912b4171436cb18e6b039a18c3cb2f83424db5a73a238b09f1fe68110119654a5ab1d80f90007db81986700685c30c85b, 0x3c41a63150f900c0f618802d7f81094a839d6c509f6ec6f03ae19a5ab24a3066da3391c55225a60b41fe5745431cb0f900002d7f839d6f06ec38b10900081944101a05a2f216d3c500685985c84f2a01bb1200f03cf6bc86730c85b7fe4a231e, 0x3cf6bc86700685c30c85b7fe4a284f31e8682cc86136b1ee84b77671b85980b06840400740174080380500f3f50d147c01345f75302e2ed48517c12c3fb25e0ea41912b41714305a01a2a040318d6b716d0311201bb3c500345e3b030a43f70e, 0x8610ea74084f25e4040073f512b41701a8592a07535224260bd6115a11af19811c28d28a58211e0007db01a00685985c84f2a005a72d1bb1200f61881091261c252210900046b6ec3876f038b6c56a93e53a76da1090004418197db2f20090f0, 0x2cc80380500c02d39d1096c71261c211e14a0eb12215f10465b5d011c2f116427a1090007db00685b80380585c8688672d32d855c11c2d415f00081900685b80380585c7537408674260bd61165624e24f11c1220008197db00685b85c7fe4a2, 0x40c3e13ed1ba32d72d3c51096cb6b018b2f83995a40f90008197db05a2f26bc3e172d01a0093c50033b000685985c84f2a01bb12084b77671b80b75302e8687fe4040073f50d147c2ed48532d74025e85b4a28610ea12c4194031ba30c31e867, 0x8688671042d81040007db0f92f205a01a3e23d916d1090008194412f20f03cf6bc84b77671b00685980b06885c40400740174085b80380500f8677fe84f3f50d147c01345f75302e8682ed48525e4a28610ea12c41912b41705a01a4030090f9, 0x6544e90e334f3741cb1ec20c53d5086562260272a15c702700081944186700685c30c85b7fe4a21ee8610ea4040073f512b17c12c3fb74084f25e41941714342480380544f85984b5012454261cb5341d522660b4ef0e30894bc11e00000685c, 0x8610ea4040073f512b17c12c3fb74084f25e41941714342484b77671b85980b06840180380500f8670d147c01345f75302e8682ed48530c44f2f22cc31e36b1ee0f03cf0f910911c7b50a544a3321043eb09a00c32a71002d11611e24f28e1d9, 0x6ac3e311c7ac6f27e17e055704871d6b100305a72d0e33e205e2f61750e300081905a86700685c02502701a6ac3e311c7ac6f27e17e055704804472d6b100317871d6dc6bd0ff3874221bf4707033ba3bf7050e300081944100685b85c7fe4a2, 0x30c8673372e53813e311c7ac6f20037e16b171d1787e05570480e31201bb3d90083c944e7211af3d71756d545a3ed1ba32d3ea6f56aa5bd2f66d36f06d86da6bb2fd3bb10119638c69b6d90562e24ab6890600e30007db86700685c02502701a, 0x85985c84f2a01201bb07f72f3ea6f63323c13bc3d912d70170d0091716b11786d56d33a00f00008194410250276ac84b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48540386174025e85b4a20ea12c41918012b41701a2a0, 0x5300b447f07f6c73ef0250276ac3df6d717c3fb1433a518211c6f23d96b171d0090f61883d76aa39a5431cb1ec5740f00007db0250276ac05a01a3bd0e36d73b51b90f072504445318211c6f215b71d0e30000e31b905a6d70250276ac01a006, 0x1a3bd7a07247a23e53a60f90007db44181984b1b977671b00685980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f05a0e36bc01a3bd3b53f072433925e4a28610ea12c41912b4171c51242a072d1bb, 0x5772791160000a51cd3327ab3ed1467107b27b47b31090007b512d0f90007db8190e36bc02502700685c4040073f505a01a3bd85984f2a03b53f012472d1bb07f0f00f912d10171d0f00003d912d0096b146b1010000a53320f90f90007db05a, 0x85985c84f2a01c201a0f90030083d984b77671b80b06840400740174085b80380500f8677fe3f50d147c01345f75302e8682ed48525e4a28610ea12c41912b41730c40341f6f50fe3c42c11ba32d70e6d45bd31019930631b66b66124e249625, 0x80b06885c40400740174085b80380500f8677fe84f3f50d147c01345f75302e8682ed48525e4a28610ea12c41912b4172a030c3d910100815b1af3d748f6ea6c56d51163ed2dc6ab7210fe18b2f83763284cb05401564c1010008194417db006, 0x3f512c3fb74084f25e85b7fe4a28610ea41912b41714301a8592a084b0f618839a6c51c55a65221fe0b45435741cb11600000685c30c44f85984b0321ec4e703200081944102502701a0f96b100c02d00317871d0f00e36ac84b77671b006859, 0x80b75302e8680d147c2ed48501a8038052a030c00f4031201bb0f90036b171d00c02d1093d90081011af3d708e3c93a50c67213ed1ba32d3ac6aa5bd6da31b1f70321161a112615b6c52a765b24e15f6114260320008197db00685c17c404007, 0x2a61181670e30008197db02502705a6ac0e36bc03272d0ff3e16ab3323e203d1a771d15b3d76c51913996aa0320008197db0f00e36bc0250276ac00685b85c7fe4a28610ea4040073f512b17c12c3fb74084f25e41941714342484b77671b859, 0x84b77671b80b06840180380500f0d147c01345f75302e2ed48512c4194036f56aa34139b3967096d52a61ba32d3a05bd3ff38719c65b6ea2d415b31c6600f000003238802501a00685b85c7fe4a230c86186884f8677b56f22d528c7ac1466bd, 0x3e77f83151a655e6f05b62e22b93a02fd6d96612b20fa00000685b85c7fe4a230c86186884f8672a63ed7210ff0004418197db00685b85c7fe4a28610ea74084f25e4040073f512b4178592a01af00c02d00401a3881780de30c2cf8688672ca, 0x4b006000081900685b85c7fe4a28610ea74084f25e4040073f512b4178592a01af03200c02d00401a3881780de8688672ca02502784b77671b80b75302e0d147c2ed48512c41905a30c00f40339b0fa6ab3ed6f70d639139672d6bb43f70e120, 0x12b4178592a01af03200401a3881780de2c630c2cf8688672ca02502784b77671b80b75302e0d147c2ed48540312c41918005a6f70d639172d43f70e1201bb7f83983153c41a66f06ab6bb5b63a03e76ec6ba1261c207f2e231b676693060063, 0x870c03d4347280230007db0320de43800c02d00417d02502315e3e26dc02300001a0323880de43817817d0250270f00ff6f706039143470e1b93c115b72f0250008197db44100c02d6c90fa00685b85c7fe4a28610ea74084f25e4040073f5, 0x85980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae3d630c4032a60ff7211ba32d5bd02500000684f84b7760320e30d50230230007db03238801a3bd17d02305e, 0x17d38802384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae3d601a4033b03d90256f739170e3153c41a65b602700044181902384b77671b006, 0x84f8673880257b56f22d528c72d70c43410507d4393cd6f72a63e17ac5970d00250007db02305a17d02772d0323c80243e215b0254361f50250007db71a2f217d05a01a3bd72d6dc70c4347280f30d643916045a3a43ff03200044181971a2f2, 0x6f200674084f25e85b85c7fe4a28610ea4040073f512c41902312b4171ae8592a01123a008c6f01b511a3a518252e0320007db01a3bd70c6dc6bd05a72d0250233d67281bf3e30d00270007db0233d605a01a3bd00685b85c7fe4a230c861868, 0xfe39a03a0320007db0273e21a702700001a0250356f205a72d6bd6dc02707d03202700001a0250356ed6f202300685b85c7fe4a230c86186884f8673cd0320097031733b81ac70e7b135e2be3105113763282d865303200081901a0250356ed, 0x45f31f25e4a28610ea12c41912b4171ae3d66aa5bd39a0fb3263246cb6c26b91883f04222e666e28f10d28d28457c03d0006dc6bd02305a72d3c80253d60091916aa39a6cb6c238708c03a0007db02305a72d3c80253d601a3e215b1916b96aa, 0x3fb12b41714301a8038053261fb66e28f5402501ec5730600004418197db00685985c84f2a003203a1b501a3bd70c6dc6bd02771a02305a72d3c802584b77671b80b75302e8687fe4040073f50d147c2ed48506840174085b80380500f867013, 0x12b4171ae17c3fb1436b92e60605a12f11ec5b554006316466757a24d06000047514e0630008197db6bd00685985c84f2a01880f674025e85b7fe4a28610ea4040073f512c41905a72d4031c184b77671b80b75302e8680d147c2ed48533517c, 0x6bd00685985c84f2a002502702305a72d6dc03a3a401a3bd70c03d1bf3cd6b11880f63f04227fe4040073f50d147c8682dc3ec11a1b500371a3c884b77671b80b75302e2ed48506840174085b80380500f86701345f31f25e4a28610ea12c419, 0x40174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae3d601a3bd2a002771a0030326bd6dc70c03a11a3a403d1bf3ed2dc0753cd6b10f618806041639a07355a21b5a24d72a32f101d66a01d00041301d01d0004418197db032, 0x4a28610ea4040073f512c41902312b4171ae3d605a01a8592a080b84b77671b72d3c801d6ac4f43cd6c239a07318c6aa4cb11100901d0007db44181905a72d02502384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed485068, 0x71a3d902502384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae3d64036ac70930a70e3153c41a65b602700081902500674084f25e85b85c7fe, 0x48f6d53151a65b601d00044181902384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae3d64033ed1ba32d5bd03200044181901d01a0f90033b0, 0x84b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae3d601a3bd40301d0f93d971a0037e10093b07e03c94480270327087211043e36b15573a5341, 0x3eb01a6ee44a17800c02d7b571a1cd7ab18234170884b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48506840174085b80380500f86701345f31f25e4a28610ea12c41912b4171ae4033151a65b600f0007db441819025023, 0x1111ac6f56aa0e901d00000f00684f84b77611c7b50a509271a0d571d3ec10445e0130007db02301a3bd3d602501d11c7b50a544a1cd6ee09271a3ec00c1787ab00902d18200f45e6d519148f3c93e344800f0004418190233d601d0920a53ec, 0x1a02712d1a76bd02700081900f02384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48574025e85b4a28610ea12c41940371d1983231b17213ed1ba32d5bd02700000f01a1e43a41ac6f06a938b02500001300f01a7091e4, 0xf02384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48574025e85b4a28610ea12c41940301d0256f802771a71d3231b11047213ed1ba32d5bd01d0007db02705a01a3bd6f212d1a739c72d70c13508c0d01bf0ff027000, 0x3a470c72d6ed0040486bc3cd71d6b27031ed2c701d00081901300f02384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48574025e85b4a28610ea12c4194036f870902771a71d3231b11047213ed1ba32d5bd032000819013, 0x85b4a28610ea12c41940371a71d3231b130a70e3153c41a65b600700000f02301a01301d6d50320f971a71d39d3a36f101300001a22800f05a6e46dc28c71a71d39d0320007db81901300f02305a01a3bd00685c75374086701d0321e43e23d9, 0x1a00702e12d6f802718116702500081901a00702e6f20137403a40256ed02b1826fe70e3c401300012d01d1a76dc02e0007db3e23d96dc01d00081901300f02384b77671b00685980b85c75302e8687fe84f4040073f50d147c2ed48574025e, 0x85c86700702401300b7e76ef0036ed12d72d70c0f37283ba0486cf0070007db00702405a01a3bd00685c8673b017872d6bd6dc70c0f37284341486cb39a6af00b1560486f000b00044a6ee1780130000070137b50070000070131a7025013000, 0xb44181001300000600b84d00f00000676700b0000060140070007db02300786f7b50063e21a70060007db01a3bd02300705a86f7b512d72d3ca3b502e0de1566ed00f3d86b200685c8671156bd72838b0486f00060007db05a01a3bd006, 0x3a71d71a86f3d705e71210903d0007db7b51a73e203a00081e74977602302580b01a77002b03202a02a00000b02a02a00000647603200000685202b00000700f77601a02380b02502700000644101381d02500000b42302300000b01343201a, 0x5a0603c672d3cd3f03323eb7603e13a77106f87091f53d43b86b76d44220750000a511c03a02471d03d7120923da3ed3ec72d7086f83b83a06d506000011c71a3cf3e371205a00003a71a0246c96e73cf71d03d3a005e6f80a50923ec048000, 0x60ea47e8414238503360cb0b677042f3808317632990b30f00000de7db44100633682185147677674947381e2993800b30ea0006d94223ad6d40e300000b82b0de0000068570d10000067db33608c0007db3e207f0007db03a00371a0240a5, 0x6c52d90ea0d58212eb0f00000d10de44100601300b3f003a0247091f53b86b70e33d43f218e6c538b0ea29575166c09452477642300d06681d80b43202f0e300000b0130064410ea85047e84d84142381d0f080b4320ea00001381900b7db441, 0xd13f03ae6d93f203a71a02445949d74984d02c1e547320704c49281e66885001417029941c38049c0120d378374a81a01143366c6c57527487550f64712742676406382b50f600000644101435634964063825f0f60000063a003a71a38b6a2]
private def sub_c_0_7 : List Nat := [0x2871ad4111150007db2991120008191251110008190bc10d00081912c10900000b42f10400000b85f1010008190b60ff0000068210fb00000b4410130060d181977642381d80b06947685529576f1311b611b1740fa00000600b0de7db441819, 0x47f5b40381204c41001221240f812b6af0e30004260bd60e12b0001241251261240000d112e1260000de00b52112500000b54512400039b0fe6c51220000062ff1200000060130380380000d119011e0000d11ab11a0006f56aa3951160000d1, 0x7505e07f03a71a08c0243c63cf04172d3cd3f00e33e16f66ab7213b86d53ae3a06d93d43f20f00f677602302580b01a0690120fa0fb2900ff10128710410910d11106551d76342075e0a040548c1123f586b40051b8201151161b74d511a11e, 0x12412b66c09412e77602313500d02580b01a02f0480000de00b00d00d0000064971350000de00652412e0000d175112b0000062951240006ac44e3e13ed6c56c36aa39a1220000f66ac48844e10000039139870e0f60006d56d46e30f0000048, 0x72d0753f03b506000003a71d0603a005e06000003a0246e774672d6c379e0750020ea12412b66c09412e77602313500d02580b01a02f0e30007db3bd07500003a02404807507f05e0e371d03d3a015b6d50f039f1006ab6b012274672d6c30ea, 0x3851220008190f10f10004417db38010000001300614402f00071d71a12412b66c09412e7760230d500d0250b60bc80b47802f00d0000068500bc0004412f276781081d46d80b77643240985085f1e34280b60bc42f0b600003a71a0603c6041, 0x14a0000de00b41c14800081900e00e0004410d104c1440000061700ce00003a00d71d3f23ae71a00f0fb77647e02302f0250b680b01a7700ff1001041098310f13fa3f57634610ed82048c2e82b40ce45f12214367f0b6000441356143000441, 0x45912e14400e11214814a14e16017006807a75b4711e92745120b600001307a07a0000134410680680000130a617000077674981e10015f3f216040740f23f16716000044174e16700000b1ea1600000d100620715f00081981a14e0008190d3, 0x6d56e70f070a39f6ab3a70a505e3d73c66ac6de17817c0003df3b66f51780000243a005e6f80a53a81750000410440753b51600006f00240e30606e007579e7a072d7a23a60b63a015b6f80a53a80e30003f23ae03a00d0b602b0bc0ce032776, 0x44137a0e300000632e0b60006f00240480e317c0f66d50601756e007579e7a072d7a20b63a60600006f003a71a02416079e0756e00050603c607f6d56ac3b13da70617c00003a71a0e316079e07517c6e071d3c60e30006f003a71a024175, 0x18b0bc18c18d17c0000d18190de00b25218d00081900b49618c00000b7c918b0008190d127b18800044100620618100002302580b4901240324937632ec1800000b608c84a1122931000e360c17d0000b608c74912e81e1122931000e360c17c, 0x642519600017d02313518102540580b49019048c1242944932ec86b45f62912219147c13500000633419100000b85d19000000600b46d18100012e77602313502580b01a78e76310406510917d00017c77602302580b01a17d180181770188, 0x6875b45f0cd2737716400790850da4c30ad00077645914400f0bc14814a43315f1990ce19814e10c10919a19c40775e40f2437713552202186405470ad0ad00044145219c0000061e519a00081901119900081910c10c00000602c198000013, 0x1756d50ad6ac3b13da7060600000246f003a71a17c0416e03c671d1756d500505e3c915b08c43e6df70a6de3913b670e46217d84a11210013577619645949d74900f19815f1444926680bc0ce14849c10914a10c78314e19943366c12b0ad170, 0x2302580b01a18014077018818b0bc18c18d14000015c12e77602302580b01a1802b00ad0da1401400007db4410061401400000ad08c84a11215d1000da60715c0004413530da00000615c0ad00003a71a0246f006017c0416e00053c607f71d, 0x1a21a600005071d6b446f1a500002a18b10008c1a11a518b0004411a51a50002a534764e1a50000062f51a10007db2e418b00000372a7bc7c043f7c57f800c44a15c1757c31880007db7c41750007db7c115c0004410060d80d800015c12e776, 0x1883913b105018b1a51131a61a77631040651090d800000b0de48e1a70000de43c1a600018102580b01a77618d10a10418c1090bc0657631130001a607810a11310a0000121a71134ad1130008191131130000d11ad1a700081910a10a0000d1, 0x6d41ab00012e11200f3c43c11ab51f1ae00e6da1ab00075b0cd77100f0ce6d96ba51f38c00e0a46bb1ae00001309f09f0003bf1ab1ad0003d36f53e83e96b71ab0000064410b30b300002a0240601406d503a71a18102540577680b0d801a041, 0x19a71a1b907f15c6b77c317519b7213ed1b52375501b90001090a53321f83eb2346b75501b51b900081911f1b50008191171170000d17521b100044137d1af00044101306a1ae0001ad3ef77612e11219602419c75b06809f1e945f2961ab1ae, 0x3c66c945919a18821d00f0ce07839112300372a7bc7c02290121440bc14814a43311219614010008c0244b81171b93c43bf6d44e26d960011e3ad27523f1ba61c0bf1ba00000b0de5251ba00002a10008c12e11203a0500b3041459144148109, 0xce0246d518807801200745974966849c78366c1b17487551441480bc15f12e0c41177024e21a811e16c60828226b58e1bb0000d116c16c0000d11a81a80008190c40c40007fc0f40f400002a77604e46077103a71a0ef23a24312e1e63ef041, 0x14a14e1be03a00371a1a815216c5c81bf2a32b71c15346776551261cc0540471c24ce6082821c10000063191c200001300604704700000b5581c10007db2ba1bf0000d11521520000062eb1be00002a06014003a71a0413c66e70d802377600f, 0x19a21d00f0ce0782290120071b17487551441481980bc14a14e0031ba03e0f40ae0dc10c1bb1c14d326b28063e1660564d01ba0000d116616600002a10008c02377612e1120b300f00745974966849c78366c1b174875512b1441480ce1980bc, 0x12b1441481980bc14a14e12e1121be1c14a60540156772512c55825341cc1bb0007db19f19f0000d119e19e0000d118518500002a06014003a71a0413c66e70ef0d802377674966849c78366c12b19c40f1af1ae75e4070246d5188391050459, 0x1af0246d539105045919a21d00f0071b17487551441480ce1980bc14a14e1be03e10c1bb0c41176692c524d2ac1c167e34c19e0008197131c100002a03a0030ae0f403e71a3c602377619a45922900f0ce01200774966849c78366c1b1748755, 0x49c78366c12b14414810019c40775e1ae40f24323a7711af19e4b81171b93c43bf6d46f67026d96ba60046f38c0e92416bb3dc19e00002a03a0601881ba18504119e00319f16806314071a3c66e70ef0d802377674966849c78366c12b19c40f, 0x1960240601406d510003a71a08c0411880ef3c63916c96e70500b31ab1701ae19e47c1b919e0004418431b900002a03a71a0ef0601400413c66e73ef0246d51883910506c90d802377645919a21d00f0ce07812300372a7bc7c0229012749668, 0x2a0d802377612e1120240601406d510003a71a08c19e17c6e70f01b03c670e72d3913f03cd1606f60483ba3e16ea3f26d96ba38c6b00b36b74f43e60a519e00002a0d802377674966849c78366c12b45914400f0bc14814a43312e11204e, 0x2377612e1120240601406d510008c1ab1ba43d3910f600c1886bb6b017c3d10f06ea39f1ab0000064417571ba00002a19e03d03a71d0d802377612e1120240601406d510008c6b16ac00c0b31787f86b443f3d23b16ea04107517c3b50481ab, 0x44184617800002a0240601406d510003a08c0d802377612e11219e71d1786e717c18872c39113b1a50b30d800019e03d0240601406d503a1ab1ba6b16ac00c1787f843f3b13ba0413b50751780006d543d39146270e1ba00002a03a19e71d0d8, 0x6b706d1c97086b63c13b338c6da06d0003ea3dc6bb6da38c1c900010980b14008c0240a56a93893996b63ed1b509c06d51b6d406430861c06d00081906d06d00007f3dd0a51c500002405e6f80a53dd1bb0000de00b8241ab00000b76619e000, 0x49249d77619018049012449325a4002ec80b0320ff10417f19e1090fb47e02f3f51ab86b45f12247c10d0f14611120240601406d510003a71a08c6c96e717c18872c39107827c3ef2e11af04f0b31a51ad0122876d96ba6882e81bb46f5161c5, 0x320ff10417f19e1090fb47e02f3f51ab86b45f12247c10d0f146111200308c3913b107827c04472d1601110a00483ba0366ea2e866524914d0175774d019f0360000d114d14d00075e0bf0363084c40360000411883b11a500002a0d8178025, 0x6d56d239104f17c6e76e43b103600003a71a0240601406d506d1a517c0f003643f70e7f81b03b800c71d03d72d44a01c43815b1ba39f6ea03600002a02406014003a6d506d1a517c0f00d817802549249d77619018049012449325a4002ec80b, 0x601305206d00010414804877604f0230ff02501a80b0600008190064a004f00045914404800003603a71a02404400439d6ac87111c07f7060c63b172d04117c04400002402d6ed00c1406d23913b104f6e417c04400002403602d6ed00c140, 0x8191e20f000003a71a03639d03d0046ac87111c07f7213ed6aa71d15b0240447030c646e6c539a3996c33c91c73ac6da6f517c6df1406d43be6d904108c04e0d819177604f02302580b01a2940ff62910448c1097630650d800000633e0d8000, 0xf000001308e08e00018102577604f80b06501a76347c40548c12286b45f0d800003603a71a39d0046ac87111c07f0c671d15b46e6c503d7213ed6aa39a3996c317c04106010904e06d0d877604f3f51120230650fb10d0f076347806d0000de, 0xd817802377674966849c78366c12b00f0ce09d04d12e11245919a2382170bc1960240447033c91c73ac6da6f56df1406d43be6d910008c19c75b06808e1e90cd45f4607712890f009c6a651c0c90644b661d0bf0bf0008190c90c900044137f, 0xce21723811204d09d0bf75e1701ae40f7714074601440cd2371e622a2985fd62934e0c969b4b60c003d0008190c00c000044146614400002a03603a71a39d0046ac87111c07f0c671d15b46e6c503d7213ed6aa39a3996c317c04106d060109, 0x14044a6f107f7093ac7213da0416e417c03d00002a04403610003a71a08c02400439d6ac87171d03d70311c15b07f0c672146e3ac3ed6c56da6aa6f539a3996c317c3c90416df1c71406d43be6d906010906d0d802377619645900f19a12e0bc, 0x3603a3ac72106d6e44684536bc0c838f3d26b071d3a306d00002d00c44a05e07f6ed1406f103d03603a17c72c0503ef3c938f6bf6ae6b639a06d0006ed1406f102d00c03d03603a72c05013b38f71d6b03a304400003602404403d02d6ed00c, 0x3c972c0240000ea12449012b18b66c0230444940941be06d07f0440000de00b73507f0000060de8193fe06d00000b42b04400002402d6ed00c14044a6d207f04407506d17c7096e439179e12302400004407502d00c44a05e07f6ed1406f103d, 0x45f46029607f51f6a408c0c46244b803e07f0007db27908c00044136e07f0000240a40a172f06d00044137505e00044100674f04400000647203d00081912903a0002603c971d03600003a71a03603d02400439d87171d6b111c05e0446c417c, 0x14e1be0c40c80d80ea6771000000d11630ea0000d114b0d800000b0de5230c800002a0940bf5ca0c40007db1760bf0007db15809400002a3ef6ba3c90e96f577649d49274966849c78366c12b00f0ce0bc12e04e19675e06d19c75b06809f1e9, 0x3d04405e4743b46d56d421d0783a907f7710cd24175b1701ae40f4074601af23a2756001000bf1122510c858e12907f0000d115a1290000d115711200002a02477600f00745949d49274966849c78366c1b174875512b0481480ce1980bc14a, 0x7f6b73ea72133219b15c1757c307f00002a02477626000c02d6bd3ef71a0363cf3b507539d3f37233c66e01883d500f0ce01219a4592290033c96d904814803a49d49274966849c78366c12b0bc14a43300715f12e04e3dd0970a56f46f63a4, 0x71e6d539d1400004410067331000000a53a46de70a3ab3ae6df6f039d3a171e6f56aa3c80e90bf0000246bd0750f91e40a505a3dd3ec75609233286f0970000246bd3ef3f377600c02d26003671a00339d3cf3d53b57230753c66e072a7bc7c0, 0x6bd3ef6ba39b3886ad6b33dd3d50a503d05e4741007033913c170e14b00002402a3f36bd3ef6ba6d977612e00c02d07f6ad6b40973dd3d50a50bf6b371e03d05e47414038c39d7e710056b6d43c107f00002a0246de28b70a1006eb6d43d53c1, 0xce19814e1be19615a29124e06445f63a37716668558906315a00002a77649d49274966849c78366c12b04814800f0ce1980bc14a14e1be00715f64616e34e59963a06324967b15a00044135d1580003ef3dd0a56f456b3b415700002402a3f3, 0xd116f16000002a77600f00745949d49274966849c78366c1b17487550481480bc14a43315f1990ce19814e1962911d926f45f63a3772b534c5e015b00002a77600f00745949d49274966849c78366c1b17487550481480bc14a43315f199, 0x66849c78366c1b174875512b0481480ce1980bc14a14e1be15f12e19a6bd00c02d3ef6ba07f38800469c39b14b2603c903671a3d53cf2296ab3b57233ea0753c67411883911577091582043b470715a11c15b64616034f59963a06324967b07f, 0x3e33c16f716300002402a00c15712e6bd12d26004172c7df6ad15a03d05e4747da10015b7033d53c671e1600003c13b170e15b0007db7de15a0007b50a505a75d0750973f86ad3e53323d544871d15700002402a3f377600f00745949d492749, 0x72c04b6df1a56f76d63ec03d05e47410070316f75e19c75b06808e09a1e945f51c28816f00001309a09a0003ec77615f00f0481480bc14a1991be7710cd75b1701ae40773122a23536c5fd16f00000604b04b0000246bd0750973b03f8721708, 0x4171e3da7ac17600002402a00c07f15777612e6bd02d3d516f12d26072c7df6ad6b415a03d05e4743880047d91001ba3ff3a816f00002402a3d577649d49274966849c78366c12b04814800f0bc14a43312e19600386f71d3d16d839f163041, 0x6f63c16ab00c1573f36bd17618b12d2600ef71e17600071a0033cf0ef3c61f83b00087234eb7093df11618b0000246f63c16ab3f312e6bd6f717600371d17c3d71163ec3df7216d63e372317600002a6ad70303d05e47410017c0006f212d260, 0xf0bc14a4330ce12e6d518b6f045a3ae07a2743cf72f3f83f30a429b5120a400002a0244500410b677612e2930e307517040775e77140f15f00f0481480bc14a19919a72f3b51713f32413ef6d572218b3826f016716700000618f18b000024, 0x3bc16700002402a07f77649d49274966849c78366c12b12e1966bd00c02d16f6f63c117672c0750e32930f90b60970037213b07091713e379e16719c75b0681e945f0a40a400002a02471a75b0cd77149d49274966849c78366c12b19c048148, 0x1e62884604076271ae3600f008e1c26a151c18f0966a64c53680c00ab64161d08c0ab0007db25d18f0003df6d956b3aa1760000243f36bd0973b00087216b67096d63e37233cc3df11616f0000246bd72c0973b00087217091713e34514276f4, 0x6f56ab0a83c23d11956d86b91c721704d5bc6d90ab12206836c4604076a51e929e27e29822a1c25fd62323218f4f36290962855196430570570003f33d76aa3d11c76d96f53c277604814803a00f0bc14a43315f1991090ce12e04e19645f29e, 0x9603d05e47460905700000617e09600002a02400371a3f377600f00745949d49274966849c78366c1b17487550481480bc14a43315f1990ce19814e12e19a04e1966bd16716f0410ef23809d6f771d17c6d63da3d703d05e4741001761166aa, 0x3b04f470e3910a80000246bd6f70ef0973b07090a400077607f16000c15702d0a40570570000240030573c16f63d571d3d16d816339f04172c04b1a56df05700002a00377612e0576f63d56f771d17c3d16d81633a039f04172c6d46d6158204, 0x77108107951216300001300604004000001344100605205200005206a60a05200002a3f377649d49274966849c78366c12b15f00f0481480bc14a19912e19a04e12206835538246019c4071e975e7712412185f716300000649a0ab0000246bd, 0x66849c78366c12b04814800f0bc14a4330ce12e04e19629216727046005212219c75b45f08e0cd28951777108107951216f0007db28d1670003f377604814800f0bc14a4330ce12e04e19616345f29e1e629b28927305262140775b0400cd517, 0x1481980bc14a14e12e04e29e28905262164975b19504016c0cd1ad5d15cc2c50520000d15041ad0000061fa19500077604814800f0bc14a43315f1990ce19814e1091be04e1961b917a47c3f51ae17a0007db32617600002a6f577649d492749, 0x14e1be00712e04e19660917605245f1220681b047c46019c40764969f1e929875e22a24d1c26297715fa6871e121f0204ea51908102000044136d1b000002a77600f0ce6ac2a445919a69c17a00749d49274966849c78366c1b174875512b048, 0x6dd6df15820409670a3a739f0ab6de6ad3cc3b76f51636b938a16f0200523793514601e975b75e1707714072412185f70200007db37305200002a3cc3b76f577600f0ce6ac2a445919a69c49d49274966849c78366c12b0481480bc14a433198, 0x6c4ea1261cc5032515d85c609407f4da0810000d117207f00000f0ce19a4590a123d4f305700002402a77615f00f0481480bc14a1990ce12e19a45904e6bd00c02d3f307f15716071a0030573ea0a43c10a804172c0ef04b23809d1a515b71d, 0x2430cd27377107905713020c4ea0545ea0f007f50e4df2510945de0790000d113013000002a77619a45923d00f0ce0a100749d49274966849c78366c1b174875512b15f0481480bc14a19912e1961e929e75b45f75e170355771407218057017, 0x49c78366c1b174875505705606c5f44ea07f1261cc4da4cc11a08100002a02472c04104b6da77600f0ce09d45919a23872f23d0a117a00749d49274966849c78366c1b174875512b0481480bc14a43304e1963ad38a0814601ae12219c75b45f, 0x12219c75b45f08e2430cd28977108120c1304ea07207200002a00f00745949d49274966849c78366c1b17487550481480ce1980bc14a14e13020c1cf4ea05406c5ea07f3593624d164327813000002a19a45923d00f0ce0a100749d492749668, 0x12e04e4601e900f00745949d49274966849c78366c1b174875512b0481480bc14a4330ce19814e1be4ea2a40540155e267126924d62f1300003993492115e208100002a3cf77619a45923d00f0ce0a149d49274966849c78366c12b12e1961ae, 0x12b15f0481480bc14a19919814e12e04e1966bd02d04175d72c7df23809d0796dd7e77d97f815a43f71a1a53cf71d17c3d70724601e929e75b45f75e17014477140722a0811301cc20c05705601706c5032512782805c664335901700002a776, 0xa40723e36da7212f63ed0796aa3990170006c20040f645107900071a3cf0030a43e37213ac6d518b45a6f00720000246bd0f90033b00974500f66b705700002402a77619a45972f23d00f0ce0a16c600749d49274966849c78366c1b1748755, 0x7b512d2607df6ad15a3dd7d96de70a6eb6da0bf0726b401700044100681974d07200002402a12e6bd71a00305a3cf0366ad17c6b403d05e4740f610005700002402a72f6c677612e6bd02d0170e32930f90b609771a0036ad3cf3b071d3d7057, 0x2a3ef77612e04e1960e32930b618b3ff3ae0201e92434604071ae12209f07a45f50e2740200003ae3ef77600f1be04875b75e1701ae40773123a2191435f502000002402a77604814800f0ce12e19a4596bd00c02d0206c672f0173ef057, 0x7550481480bc14a4330ce19814e12e04e1961e92430cd21a4604077711ae1220a245f5f429b35951f63a27807900002438877600f0070bc12e00c02d3ef02004104b0577f807243f7fa3910553c603670302000044120b0720006de6df70a057, 0x720da15d3a415a43f6ad71a1a53c67aa70971d45a7213ed3d76d86d36aa6f539b3bb6c66d907975b75e1701ae07b77140773123e1e638250d60027835963a07200001307b07b00002a6d96d877600f00745949d49274966849c78366c1b1748, 0xee0007db35b09f0000122a40690ee0810001e43a80a507b0000246bd6ad0083a80a507900002a02402d00477600f00745949d49274966849c78366c1b174875515f0481480bc14a1990ce19814e1be12e19a04175d04b23809d7df0577d97f8, 0x12207a09908545f4f927429113050a13a2625cc4cd1601630000d11ce1600000d175813a0000d113a13000002a3be3e704814800f0bc14a43315f19900719a04e00c02d75b75e1701ae77140773146022023414337729c5fc34409f63b63325f, 0xe377612e2930b618b3ff07b00f0ce0f971a3880793a071d01219a4592293ae6d93b02a469c17a49d49274966849c78366c12b0481480bc14a4331be00704e19611c0a50817090f63916c66b670e3e73be71086f0ee1e92430cd4604077711ae, 0x49d49274966849c78366c12b0481480bc14a4331be00704e1960f63916c66b670e7063e73be0ee6f51e92430cd86f4604077711ae12207a09908545f4e427429113050a13a2625cc4cd1600ee00002a02401700c02d6c70046ec6c96bd020072, 0x1961e92430cd05146077112238309c45f4e42742305ff13f1e059163b16605100001305105100002a02401700c02d6c70046ec6c96bd0200720e377612e2930b618b3ff07b00f0ce0f971a3880793a071d01219a4592293ae6d93b02a469c17a, 0x19814e1091be04e0ee7090817213a76da3e505175b42075e1701ae7714077314602371e614329c4e409151e06102863b6802490ee00002a0246ec6c977600f00745949d49274966849c78366c1b174875515f0481480bc14a1990ce12e19a04e, 0x16750206102868002800002a0240176c777645900f0ce6bd00c02d6c90046ec0200720f971a0e312e2930b618b3ff3880793a071d0123b019a07b74a2293ae6d90753b52a469c00749d49274966849c78366c1b174875512b0481480bc14a433, 0x45949d49274966849c78366c1b174875512b0481480ce1980bc14a14e1091be12e19a04e19675b42075e1701ae7714077312371e61434e469904309103812002813f50c64006102800077600f00719628416762613f0000246ec25f24926d626, 0x8345f27427d50a05100002477600f0ce01219a4592296c70046ec12e18b3ff3ae6d92a469c04814804e0817210281e94601ae0916c614505102800081906109100012c11f3ed75b0710cd09c77106100002a0246ec3a03ae6d96c977600f007, 0xbc14a1991be12e19a0720750e32930f90b63b03b571a18b3ff3ae0793a071d07b1630ee6f40287090a83c405175b75e1701ae77140773122021914335f5f10280003ae77604814800f0bc14a43312e04e1961e92430cd4604077711ae12207a, 0x7312190e90830001433ae07b7093b60a822035f5f10e90006f56aa0e90910000064c908300002402a3886bd3a06ad0083a403d05e4746df10039f71e7026b30ef39817c07200002402a6bd00c02d0176c96c70046ec02038877615f00f048148, 0x6c70046ec02038877612e0a50720833df0913cb3cc17c0080390410830000240a50286bd00c02d0176c96c70046ec02038877615f00f0481480bc14a1991be19a7176f43cb0830913e06ad7092603913b671a70e0510ef75b75e1701ae771407, 0x6ad3cc3df0817107211b511f0d812512c13f1250007db2d413f00000b56012c00000b55b1250000241250c81b411f00002a0e70ee0ee0007db2ab0ee0007db0e70e700002a0be4260d46030e90008190be0be00002400c02d0176c90283f06bd, 0xfc0008190fc0e900002402a0286bd00c02d0176c96c70046ec02038877649d49274966849c78366c12b04814800f0ce0bc12e18119a4590833a86ad2603a03cc71a71d0ef0e32930b63b00e90ee1257090f63b66b66f53eb08300002471a6bd, 0x3ff7f843f7fa05539172a0a36bd6c90046ec0206d877600f0ce2a445919a69c17a49d49274966849c78366c12b0481480bc14a12e18b0b60470c91ff04175d0ef7d04b317c71d0be0e94260d41c26c63d10fc1604ce5a31a80470006575c32c5, 0x12e15d0da0ad0286bd6c902000f00745949d49274966849c78366c1b17487550481480ce1980bc14a14e04e1960470f00e346004175d0ef7d029e35936217c6f771d61a63a3d71c23df32508c6a564005202800002a0240176c738800c02d083, 0x833ff7f80da15d43f7fa39105502829304175d0ef7aa2783a46f772163a1b50470c95890f00170004751920f00004410de71f0c90000d10470470001681696ef04700002402a0176c738800c02d0833ff7f843f7fa05539172a0a30046ec776, 0xd11c31270008191271250000d11bc12100081912108300081976f05500000613102800000685502000002402a6bd00c02d77645949d74900f19812e15f0484926680bc0070ce14849c14a78314e66c1b17487550176c96c73880046ec020, 0x3ea72f0e40000060660660000060e40e200002402a03212402802318102580b01a02018005509d3c604f4980831210e26c707e6ac6b43da11c6f271d12b72f6d615e03d05e2d712c15b6d507e00002a1580962bd65312c0000a11251274b012b, 0x33b00230660e218113111c0a51cd7ab1826f045a3a80fa70913100002a0246bd0fb07e0410f90033b00230660e218102580b01a0201801e40087090e471d45a0d96f06c746e0c61310004410060d90d90000240fb0231814090fa6c77213cf, 0x7e00002a02402318102580b01a0fb0201800326bd07e0410f90e20660033b01310791e40080fa71d0d96c74f44500790001e44090e44f40fa0000246bd0f900311c0a51cd7ab1826f03a80793a000d71d6b70fa0790000246bd0fb07e0410f9, 0x6ad02318102580b01a0201806bd07e0fa14571d6b70d974107e00002402a6ad6bd0fa71d1450d97411450000246ad6c96bd71d1313c93a06c26e51718716c67213993ed6aa14500071d6b43d71310006f212d1826e00fa0000e239c72c71d3c9, 0x7f812c43f6d510a10a0000246bd1636b416300015e3c971d16300000681918315e0003880040d974112c1886d53911450007db7430d90000240796c96bd07e0973a472c6e07410fa39d6b471d3c907e0000790fb07e4090e46b707e00002402a, 0x72f1573dd6ad0e43c971d06600002402d0790fb03212402802318102580b01a0201806bd07e06672c7f010a6ad3c90e471d0fa14508a0660007db7ee1450004090e46b70e400002a06672c18102005502580b02d03d05e2d714516339d6e07e7, 0x2802318102005502580b09d4980831216c76b412b3d572f08300002471a7b56bd12d7df15a7d904107904b49805707607e00002471a7b56bd12d7df15a7d96f20d972c6e06b73ef3a50571417213dc0790000246bd02d0796c90667b50a505a, 0xd915a1417da7d91006e00576de3a53af6ac3a11840bf1400bf00081900674208a00081981c08300081900b41b07e0000246bd02d0fb06671a7b512d0417df15a7d907e15e71e0836c90d972c6e06b43ef3dd0bf3d53a36eb066000024032124, 0x12b0000246bd6b471d3c912100072c3dd0a56c939d10a6e03a410a0000243dd0a503d3ef39d3cf28756b72f3c13f33d56f66d46d97023a93c90916260fa10a0000063220fa00015a0fa7d90e400002a72c3dd0a57df47405e03d3ef6c971a6f2, 0x7db1df0b40007db0b409700002a0246bd0e32930b60976c70046ec07b18b3ff07b00002a0246bd6c909772c3dd0a503d05e4747df0bf0e400310010a71d1213c900414b12b6c60bf00002402a6bd3ef3883dd0a51e403d05e4741000f656b, 0x1a00c0660bc10113d1b40e41261cb1ec5721400007db13d13d00002402a7df47405e03d04104b6bd3ef0577e77d93a410015a1210041ba12b00002401702318102580b01a00c0660bc1010970b40e41261cb1ec5720c81b410a00000b5460e4, 0x13c0005364b30151630007db1191190007db0ca0ca00002402a10a00c0170660bc02318102580b01a29409d0ff10410906507e12447e1011400c84d60d812616211213c5c35360e61450008190e60e60000d113c13c00002401702318102580b, 0x72f64a0e613c13d1591b411a16310f5200d81625c403a00010f11071d10f0007db10f10f00001702318102580b01a00c0660bc1011261cb1ec57216300001702318102580b01a00c0660bc0ff10410906507e1014d611213c1631261cb1ec574, 0x3a807271d7176f23da7ac03a00002402a01702302580b00c0660bc18101a0ff10410906576304403d47410a02d48c40586b45f12247c0bf0413c629409d04b43110107e1241e347e02f08a1ab4208200f149310d06d12b51e1450ca0e703a119, 0x1702318102580b01a0660bc0ff10410906576348c40586b45f12247c0bf0413c603a11c7b57123da03a00002400c02d01702318102580b01a0660bc0ff10410906576348c40586b45f12247c0bf0413c604b6bd03a6c70046ec3a40573ff3ef, 0xca0ee0e613c1b419f10f1b803a0007db1aa10f00002402302580b18101a0ff10410906576340507e12449304104b6df6bd0573ef6dd2b310370a29409d2a42660e75025ba6c610f0491350490002e71283f156510f00000646a0e700000c02d, 0x2a02400c01706602318102580b01a0bc0ff10410906507e12447e42076340586b48c45f12247c10d0f14612080834311011e302f08a1ab8206bd02d0bf07b04103a04b09d29471a7b504403d4747df10a15a7da7d90571910496c706d145, 0x25c07b00002471a0413cf72f3ea3d572133219b15c1757c307600002403a6ad6bd00c02d04407972c6e03c939d18287171d11c6f204400002403a6b70416ad6bd04b3da6d60576df7216c672f3ef0763cc0393ac3cf6dd6cf1c65ba6d5082044, 0x12171d72c04b09d2943da6d63b146e7216c672f6da3ed29a6aa6f551e3992fa38c0e61913b76136d525f0820ad61a04400002402a04b6da10942047c0f14612080836d93bb1c46d34d61032b33a01125640e664a67d07b1650e60007db0de00b, 0x3a732b6230e600000629708200002401702302580b18101a00c0660bc0ff10410906576340586b48c43110107e1241e347e02f45f12208a1ab06d04103a6ad42082010d0f146147c4936bd02d6b70447e772a7f80a37bc43f7d07c071a076131, 0x7df04b15a0577d910300002402a18102580b01a2662a43880416ad76340586b48c45f12247c0ff07e1244936bd02d75d0ef72c0e714404b09d29450208c29a16772f6d66f73b115b43f1580967f80823ff0576df71d5ba3cc3b72ce6b66f51a4, 0x4400002402d00438802580b18101a0bc76340586b48c4310ff10410107e1241e347e02f45f12208a1ab06d0416ad10d0f14616bd0e63ef3c910371d3c63cf2d96e072f72a1883f37bc3916d96ba7c03890766d37093b40760000240417b50d9, 0x9162632b04900000631d07600002402a04103a6ad01702318102580b01a00c0660bc0ff10410906576340586b48c43110107e1241e347e02f45f12208a1ab6bd02d06d0443882a426607671a07910309d2943cc1eb50208408c709158096082, 0x410446c96c70046ec04971a3c671d3c93d73a00e73ff1a51886f76d37aa7213ed6aa6f539204400002404104b6ad02318102580b01a0ff10410906576340586b48c45f12247c6bd7b507632710339c3ef3cc0493ff6df0e71675ba0726b63a7, 0x440b601702302580b00c0660bc18101a0ff1041090657632930e30bd0d460304900002403a6ad00c01706602318102580b01a0bc0ff10410906507e12447e42076340586b48c45f12247c10d0f14612080834311011e302f08a1ab8206bd02d]
private def sub_c_0_8 : List Nat := [0x4bd0bd13d0c80d45b40e071c1200e600000b5420e00008190e00d40007db2310c80007db1f20bd0000d118907900002a0246bd0440b601702302580b00c0660bc18101a0ff1041090657632930e30ee03a11f0c80c50b114007200002402a6bd, 0x39b1174bd09200002402a00c0170660bc02318102580b01a6c72660496bd0440f971a03a6ad02d0046ec0b60e30ff10410906576329318b3ff3a071d2d92870122a40ee1011e307e12447e02f40586b48c45f12208a43107212912607918a0e4, 0x33a1cf6290b42555d90e600081900605c05c00001302602600002a02400c0170660bc02318102580b01a6c72660496bd0440f971a03a6ad02d0046ec0b60e30ff10410906576329318b3ff3a071d0122a407e12447e02f0e60a50923eb6b6332, 0x12447e02f08a0f149343142010d02d6c96c70042a42666ec18b3ff2b43a03ae14371d2d904909286f3cb3b56d967d0262e10e607212618a0e44c00c82270df10a53e09200081910e10a0000246c905c6ec45f1434611240a53323a76da63d3e5, 0x6d6bd0440b62930e30ee2a42660490720d81261620e40bd0b413d50247f0265c30490004260490e600002a0246bd0440f971a0b601702302580b00c0660bc18101a0ff1041090657632930e30ee07503a6ad40586b48c45f12247c1011e307e, 0x6c03350c60325f02600002402a6bd0440e301702318102580b01a00c0660bc0ff10410906507e1010d81261625c310a00002a02401702302580b18101a00c0660bc0ff10410906576340586b48c43110107e1241e347e02f45f12208a1ab092, 0xe401700002402a0e607216201702318102580b01a00c0660bc1011260440494f40ff10410906576340586b48c43107e1241e347e02f45f12208a1ab09206d6bd0b62930e30ee03a10d0f146102d0bd0b413d0c847f10a0e00260df1b54bf6b6, 0x75f37a17904400002a0b60e301729303303a00044100617903300044134702600002400c6bd0440750f909201705a72f3b51573ef01700002a0240e66bd0440b601702302580b00c0660bc18101a0ff1041090657632930e30ee101072126026, 0x1820176ee3900a507503a6dc70c3871ac05a6f06f87283a071d3c672d0313cd04400081903103100002a0170261a10e30b603a12e77602304402564d80b2a501a18003a0000170231810442de19018004400044100604404400032e293405491, 0x5b3910093c96ee3904507121a51a177602302580b01a01204940502048c4084900fb2874fc1240154932e105a65e01a0003c905a1c260e05a00000633105a00077602302580b01a1131a61a776310406510904900002400c02d7b571a1cd7ab, 0x1cd7ab1826ec11c04118870b72f3f36d96ba6ee39005b3c16d438c0a53dd4503911a539a7123d53324060261a165d2512d103367337005a00002401700c04475d7b50053876dc3ef02d71a1cd7ab1826ec11c04118870b72f3f36ba39a0a53dd, 0x3f36d96ba3c16d438c3911a539a3d53324061a105a1600155a807f1a80331ad28005a00002402a01a00f00745949d49274966849c78366c1b17487550481480ce1980bc14a14e18102317a4941be12e00c04475d0177b50053876dc3ef02d71a, 0x16c58460128006d00000620006600002402a01a00f00745949d49274966849c78366c1b174875518102317a4940bc04814814a7b500c02d71a1cd7ab18201704400505b6ee39075d0a53876dc3dd6ec4507120ce01212e3ef11c04118870b72f, 0x177b50440053876dc00c75d0a53dd02d71a1cd7ab18205b18839100905a1c201a00f00745949d49274966849c78366c1b17487550bc04814814a12e40815f3ef6ec11c04170b72f3f36d96ba6ee3903c16d438c4507123d51a50261a15a31a8, 0x7ab39018204404175d00505b3871886dc6ec39170b3ef3dd45000972f7123f33d53c16d96ba6d438c01a45949d74900f18112e0484926680bc00702340814849c17a14a78349466c1b174875505a0661c206d1601261fd0fc36200500002a024, 0x76c96ec3c638771d3ff3a000700071a01738839000c02d00400701a3c61ba71d3873a03ff00700000c02d0040176e005b18839101a00002471a01707503a79e6dc3cf38771d3ff3a000700002402a0170261a100c02d11c7b50a51cd6ee71a, 0x700002a0050170261a147705a03d05e77664c0231802d706600000648405a00000501747701a0440000240173883906f800c02d45900f19a2600ce71a00704107503a6dc70c72d3873ff3a071d0123cf74a6c901a00002471a00c02d004017, 0x1a126007606d77664b0232cb18040807e07200002a0660170261a13883906f801a77602300707218040807e01a00000644176507e00002a0170261a12cb07606d64b07200044136a06d00002401771a00704103a6dc3873ff3a038b71d0d52d9, 0x25364d0330004413650b400002a02445f07271a06601a0090170261a100c02d1fd1b014439d28760e39a0927f805b38743f6dc6ec3ba03a72f0ef3f33ef6ba0a500002400c02d39d0176f038b6dc03a0416e03c609200002a06601a009017026, 0x1154ca1b74af0e011e4ba1fb5720e80e45ad03e0e60000de52d0e40000d11370e00002870ff1040df06e7092fe7212900695154c60ae0df0000240b43c61236e070c0750df00002404116d07512a0b40000b41c203303300002a0170261a1033, 0xff10417f19e1091e344902f3f51ab0050261a140b07200339071a00c02d1b014439d2870d40336dc3871200924fc6a90df70e7060e63c410c0854c703300002a00c02d39d0ff1041093f50050170261a140b0fb77602302580b390709290069, 0x3cf3c172f10a00002a1c87760232ec0253a02b46a93eb1b70c90e40fc13215010a4f70e010a00000b38410a0004414a30fc0000d100a00a00002a0247760234901244932ec02580b18048c02086b45f12247c06601a0090174080a50fa040400, 0x2080834003f51ab00a0050261a140b00339043f70e7067f86f009210a7096d52900691203a02b462c51b4fb16e0e60c913a4d51176700e062e3955c106f0fc20e2bf4f700a0000241093f53fa00a77602302580b3c410c0856f54c711710a6ec, 0x3ed1b77210c929006906f51513a0e01d124b5c806f0003324d564816e06f00002a07271a77618002028700c02d39d0330234901244932ec02580b48c86b45f12247c06601a0090174080a50fa04017f19e1e34490ff10410902f3fa0f110d461, 0x1244932ec02580b18048c02086b45f12247c06601a0090174080a50fa0ff10410917f19e1e344902f3fa0f110d4612080050261a140b07200371a0e01525c168620e16e5fb0c90e600002a0ff1041091241e344902f3f510d0f177602302580b, 0x920033906d56f03a04fc06e6a945f14370903312247c0fa17f19e1e34490ff10410902f3fa0f110d4612080834000050261a140b62e06f1167083a72da0e630f0fc0dc0c910a13906f00000b55110a0005fb5f22130fc00002a033776023490, 0x17f19e1091e344902f3f51ab0050261a140b0033906d505b6f00923a04fc06f0e61170410df03a06f0000243c66c93cf3d572f0e600002a00a01777618040802302580b48c07271a02028706601a0094901244932ec86b0a504000c02d39d05b, 0x86b0a545f07271a06601a0090261a100a06f0923c612379e0750ef4292e11af1c264d00a0000410b403a09200002a00a07271a77618002028700c02d39d0234901244932ec02580b48c86b45f12247c06601a0090174080a50fa0404000ff104, 0xc02d01a07271a87172127204d0fb0050171a142c0c62e03dc6c965e0a129a04532450c61028a0450006dd6de6df3ee09200002a02445f2ec0090171a103a1c24543c904161329406f00002a49077618002001740802302580b48c1244932ec, 0x2d49017f18012419e02040848c4931e30ff4002ec44910486b02f0f110910d45f3fa3f54611221ab47c2080830a50fa03300a6ac71d2ce67044d06f6dc3873a038e6f004d8712727213ac0920456c20c672d29409d50d00a00002407570c066, 0x2802305502580b04d39d6ac0456c90a112706f1250a54ac0b40008191020a50000d119706f00077602302580b0c672d04f06076310906504500002302580b0ff76310406510903300002a02477602302580b07200371a06601a00901702600c, 0x3900090496f003904900002404171a6e03c604b6ac71d0573a00396d503900002401700339071a00c02d05b3871886ec0494506ac04900002471a00901700c02d07503a70c6dc3870b46f03a071d3cf6c906216d72d3cd062000776033032124, 0x173873a038e09206200000604904900044176781042342d77604e45974984d02c81e01480277d04c20743383d04900002407271a06601a00900c02d77602300a40503306204104939d87104f6ac71d7216c972c3ea3c972f0b400a000017003, 0x1fb0c55e82dd02232c6ab5e70fc1e71445e422b1d66470220008190d11740fc00002a0240050170261a100c02d68f0a92dd6ac5e83c60c86c95370e60a90008191d00e60000130de06b06b0000061870df0004418420b40008190de829092000, 0x1301801800000b0de52810e0004417db10210200031a36a2cb64b1020007db2540fc00002a0170261a164e5c40bd0a900002a0050170261a102264c5c21fb02200002a10d02b7760321244820ce0bc18d18c12200501702615324e13f0a9, 0x294b44d206c02900002a1810a90fc0940ce0bc0660170261a100c02d0186046380ac0380ca0bd04a4d24b406c0180006c80f203800002402a0090ce0bc0170261a100c02d0940fc6046380ca04a10210e4ac0030560180380c91bf18f64f018, 0x7db10802200002a06600914843310d0ce0bc02b10909200c02d1290051810250b40df7760eb78412203206518018d06b12442048118c3f58200ec0220520e116e0a90940fc01842625f02913f5350c801800002a02401702600c02d5f00e6, 0x40b39016e0e40ae0f403e02205219a45917a19614843310d0ce0bc09200c02d0940fc13f0b363853504a1762024b465957906c1da1d94d277170626b75e06e19c75b06802924345f47b5ed2916a92c908e6564d319516c5c1038000013073029, 0x5e506c00002a0170261a167964e5c420206b00002a0170261a164c5c21fc05600002a00501702667363224e04a00002a77619a14843310d1be0bc0920050170261a105203867964e5c420203800002a0660097762600030050170261a112e408, 0x340b3900e803804a05615313f0e406b0220f406c53707301800002401700c02d23d45072f79e6d61710756e005b07300002a02400977626012e19a1960170261a100c02d6c904b3c63da6bb71d7213d73ed6aa39a6c53e538268d45f1fc1e6, 0x1a140b3883902a403870939170e70610c0e41531305c203800002a0050170261a140b39005615324e0e46020f41fc0434b203800002a14843310d0bc09200c02d1290660050170261a100901802317877617a1be45919a12e26049447d126408, 0xc02d1290660050170261a114843309210910d0bc0ce0183880042a40793900e81a66f80204080b407e45919a40b02317812619603816e0e40ae0435896d505b26b3ff45a2743a038b01245f4fc06801800039110c70e04300002a005017026, 0x17a49400f0bc04814814a01712e40807200339071a06601a0090261a100c02d39d8716ac71d7213d73ed3ac6aa39a0626dc6eb6d403611672c6b90180c63d10381c21fd5a316c03800018102317a49400f0bc04814814a65d5a811203800002a, 0x380560ef3c66c946f0c76e03cf3ef05b38772f4503c13f304a7086d46ba6d916e39a38c6a901837758145f2910180000240170033900096ac71d46b4506d505b3a06f005600002a02404100a45949d49274966849c78366c1b1748755181023, 0x2d4506c946b3b10c604172d03a04a0000243cf6c93c616d72d3cd03800002402a00a45949d49274966849c78366c1b174875504814800f0ce1980bc14a14e18102317a47d0491be19601712e40815f07200339071a06601a00900500c02d041, 0x75501807503a70c0386ac71d05687170604a06b16c1b036745f06c2896c957e23d0e81265c459613f2bb0ae07300a00000b56c07300002a36700c02d34c2170386ac0170260c646e72d2383625f36381e006c00067162f24d06b00002400900c, 0x1803326605a6f807e00700700002700a0177760200231802a501800002a0240050170261a100c02d06601a00907271a00339000a45949d74900f19819a18112e15f0484926680bc0ce02340814849c19617a1be40b14a78349414e66c1b1748, 0x1b174875502b0ce19a41514e15f00a16071d28957e62f16c04400002439d0386f072579e03907503900002700a01700f0fb0ff0cb77610402303310910d0252a548c06546143340086b0f117b49901a00002702a0050170261a1388390044776, 0x1be02b0ce19a41514e00501747700949d49212e6dc38700a0261a100c02d40b07e0033902a30396ac71d05604487147170614404a62f24d6840dc0c907315304a00002702a01a01812e0170261a100547700907e45949d49274966849c78366c, 0x28a58203900002701739000a7760230161604a70f40e410a13206600002700a1600050171a11391fb1645720530000130160160000bc0ce01805319a04a04a00081981404a00001701a01812e04a40801a00002402702a01a01818102317a494, 0x7760232a549012447e02f0160250ff1041091011e30cb6dc3871600050261a100c02d40805a40b00907e0033900396ac71d0563d78717213ed3ac6aa06239a48c2aa40086b42045f0ed1221442ce08a1ab09c0530661b416e1b26861554ff167, 0x7761040230331090250162a548c40805a06549000986b42012407e45f0ed0032a903945471d0122874fc01600002700f7760330cb02348c0253c629409d71d5033c903900002701a04a00f77603903301a00002402702a01a04a0fb00a01700f, 0x2b0ce04a01819a41514e47106800a18102317a49401512e0170261a140800547700907e01a03a04100c02d39d0120ef3c66e046f05b3ef1af6c918812363672f2823f34fc6ba39a03900002a02402701a03a04100a0050170261a100f0ff0cb, 0x440ef3c629663658407f00a00002702a00a01601818102317a49401512e0170261a140800547700907e02b0ce04a19a41514e01a03a04100c02d4710680396ac71d0560361443d787172c62f72109d2823ed5036aa39a00c00002a027024016, 0xc00044134a00a00000544a00700002700512e77601803300500002a00700a71a0050170261a140805a07e00900500002a02700a16001702601a03a04101602b0ce01804a45949d74919a12e15f49266841540849c14e78366c1b174875500c, 0x72d6c903101800002718239a00f7760230334054901240ff1041090654200ed2a90cb48c02586b45f00a0fb47e10d0f146112247c2080831011e302f08a8203a57211413ed2da7145593d80f862e0170007db7d40160000060980150007db7d2, 0x12208a1ab0f110d27c0cc63902d0000270fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080831011e302f08a8200ed4000f50e401a1a34aa0260000d114f01a00000502470c6cb0177091233ba12a, 0x7d107606d3270750f902e03500c71c38b0156ed7d36f00161822727d50186ac3a57211413ed09c3ac2da7145596723d716e3520262770c970102d01800002700f7760230ff1041090650330cb48c0254001014054901241e30fb47e02f86b45f, 0xae2760e410a19f19d1fb16458257a1260e04b102d00000601303402600000502700702a0096cb39a00f7760230334054901240ff1041090654200ed2a90cb48c02586b45f00a0fb47e10d0f146112247c2080834001011e302f08a1ab6f27d0, 0x42010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab61f57a0962f31527085560210360000270ff10410d0fb00f77603302340549012447e0f14610cb02510906586b48c0956f66202f303400002700700f7760331012041d1, 0x365560391521264cc02d00000702700f1640fb77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab4b253524f0217210390000270fb00f77603302340549012447e0ff104109065, 0x2700700f7760330234054901014af0e01525344ba1261fb16457203a00002700f7760230250ff1041090654201011e30334054901240fb47e02f0cb48c86b45f12208a8200f80ed2a910d0f146147c2080834001ab0264bc02d034042021, 0x1ab10d0f14610440427210956f606951645e08504a0000270fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab60d04464c24f02172104400002a00736f05216728a633044, 0xfa3d771a6b12870120500030ed2a900a02d03a04404a17632427661202d00000502700f7760230ff1041090650330cb48c40502586b45f12247c0096cb39a6af0fa3d786f71a6b12870120504901244200ed2a900a4001011e30fb47e02f08a, 0x4054901240fb47e02f0cb48c86b45f12208a8206cb39a6af86f6b00f871a6b10120ed2a903a04a03a00000502700700f7760230250ff1041090654201011e30334054901240fb47e02f0cb48c86b45f12208a8206cb39a6af86f6b00f847c009, 0x334054901240fb47e02f0cb48c86b45f12208a8206cb39a6af86f6b00f847c0090fa3d771a6b12870120030ed2a94001ab10d0f146102d08c16703a0260344bc04203602d00000502700302d08c00f7760230250ff1041090654201011e3033, 0x9c0215565cf1521264cc04400002739a00f7760230334054901240ff1041090654200ed2a91011e30fb47e02f0250cb48c86b45f12208a4007210950366f45591b703a0000d115403600000502700700f7760230250ff1041090654201011e3, 0x270ff10410d0fb00f77603302340549012447e0f14611090650cb48c02586b45f12247c64c55932b04a0000274bc0fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab, 0x47e02f0cb48c86b45f12208a8206cb39a6af86f6b00f80093d771a6b12870120500030ed2a900a10d0f146147c2080834001ab1421c802d1391b416e1b203a04402604a1550360216f451b4fa39439316728a13870658206e1854c65950ae02d, 0x2870120034901244200ed2a900a4001011e30fb47e02f08a1ab82002d0c50b10e140b62610002611d7084fb72103406901f1d10ae45e6720851b74b857a13802d00000502702a00700f7760230250ff1041090654201011e30334054901240fb, 0x4610cb48c02586b45f12247c2080834001011e302f08a1ab1391b416e1b262c16728a58212912658b4b253526f02172103400002700500702a6cb39a6af86f6b000f7760230ff1041090650330cb48c40502586b45f12247c0090fa3d771a6b1, 0xfb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab62c1640391264cc4a70e01525fe66f02103a00002a0070270fb00f77603302340549012447e0ff10410906542010d0f1, 0x771c00f7760330234054901fd0c903a04405236f08c27663303a00002702a00700f7760330234054901fd71c0260340c903a05236f04408c2766330340000270ff10410d0fb00f77603302340549012447e0f14616426082f3044000027007, 0x96cb39a00f7760230334054901240ff1041090654200ed2a90cb48c02586b45f00a1011e30fb47e02f12208a82047c01871a0030506b16af01228786f0fa6b00f802d0d41fd0340266ed03a1b416e1b20f062c16728a06458b01800002702a, 0x122871b20343d76f44fa39413870626302286f0f86b00220000270070b100f7760330cb02348c02540003906e30f4d34b918602210752202200000502700f7760330cb02348c02571a6af0122873d751b0340007ac14102d00000502702a007, 0x4af0d403400002a00702700500f1011cc0096cb39a7760230334054901240ff1041090654200ed2a90cb48c02586b45f00a0fb47e10d0f146112247c2080834001e302f08a1ab1428201391b416e5c215503672102102d6f271a0030506b16af, 0x5c10d403400000502700702a39a6af86f6b03d771a2870cb0120030fb00f77603302340549012447e0ff10410906542010d0f146148c02586b45f12247c2080834001011e302f08a1ab1426f439409539302170e0342631640b14fa0c9138642, 0x12447e1010e01525345c10d403900000502700f7760230250ff1041090654201011e30334054901240fb47e02f0cb48c86b45f12208a82039a6af86f6b00f871a2870121cc0ed2a900a10d0f146147c2080830342da72101f24f13a4d50e0534, 0x8a82047c71a6b16af01228786f0fa6b00f803403903a1640b153503400002700f7760230ff1041090650330cb48c0254001014054901241e30fb47e02f86b45f12208a1ab1c810d0f14614d557a59b04203a0000270fb00f776033023405490, 0x3302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080830ed24f72102d2da03900002700500702200f1011cc0096cb39a7760230334054901240ff1041090654200ed2a90cb48c02586b45f00a1e30fb47e02f122, 0x2770c908203e0c110a04400002a0071fb0c822e60b05236f5e903a00002700502a00700f7760236cb0334054901240ff1041090654200ed2a90cb48c02586b45f00a0fb47e1011e316416728a0395c25cf05236f35263b0390000270fb00f776, 0x49012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab0ed57a61f1365c101e2ce6262da72170801f03b51504a00001301e01e00002700702a00907600f77603332706d71c0234054901241011e35cf, 0x100000270fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab0ed0212da32b02d6aa3a53d73d87096f40780cc4d464216a05300002a02700f77603332706d0760fb023405, 0xfb02340549012447e48c0250537210103a508270905912a5090950100000270cb04d00f7760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab10d0f146147c7217083a531303b709010509095010000441010, 0xfb47e10d0f146112247c2080831010090181cc0220346f27d07d107606d3270750f902e03500c38b0152616ed7d36f00167d526303903a04404a0106ac3a572102d2da01000000500702702a0240cb04d00907600f77603332706d71c6f26cb, 0x7606d32760b04a0000060b703400002702a00705e00f7760330cb02348c4050250ff10410906586b45f1224901244200ed3ec2db67201800000502a0070276cb39a00f7760230334054901240ff1041090654200ed2a90cb48c02586b45f00a, 0x8204000566411f60c33205c15e06aa12f2cd1393ec6f439416a0dd0595791f30c16cd05600000b54f05900044147437560b05600002702a00705e00f7760330234054901240ff1041090654200ed1395c22db03602d05300000702a47405e03d, 0x6906aa0623ec69802d34d3a56ac05a0000062f00620007db31a05b0007db36605a00002702a00700f77603304a47405e03d39a0234054901240ff1041090654200ed2a90cb48c02586b45f00a0fb47e10d0f146112247c2080831011e302f08a, 0x6586b45f00a4901244200ed2a96f205302e03403547403d0560d205a57a05600002700500702a36105a0356cb02e38b6f06ed00f7760330346f239a0cb02348c4050250ff10410906586b45f00a10d0fb49012447e0f146112247c31605b320, 0x5a05905b5791f30c16cd0560000d113305b00002702a00700f7760230250ff1041090654201011e30334054901240fb47e02f0cb48c86b45f12208a8200dd10b0ab6ce03e05a00000702700502a6cb00f7760330cb02348c4050250ff104109, 0x5791f30c16cd05300002a0240070050276cb00f7760330cb02348c4050250ff10410906586b45f00a4901244200ed2a939a01803502e38b6f06ed6f202d3a50750f90346ac12a7073943d812f3a304a47403d12247c1011cc2630530560b01d4, 0xc38b0346ed7d36f00167d504a02d3a56ac3d809012a12f7073940561176020264bd0f50530591d413605a4cc1860350000de00b52b05a00000702700f77603347403d0230ff1041090650cb48c40502586b45f12247c42010105b20f1d2053, 0x501003571a0506b10753d901d70c3a40386ed01000002700502a0070246cb00f7760330cb02348c4050250ff10410906586b45f00a4901244200ed2a939a01001847405e03d4001011e30fb47e02f12208a1ab8206f27d07d10750f902e035, 0x406600000502400707571a6ad6bd38803571d3d73c96af39b6c66b63ea0a40a83c105b00002400571a3cf72f79e3d54eb4380350000050240070106bd6c70350750f91e471a6b16ad3cf72f79e3d54eb18e0100000050507d0035000007024, 0x86f6b00f670906e7212900694fb06b00010909c3ed1b506c06e00081907106c00002400500771a6ad05b06671d0126ae3886bd3b01094386af1170fe2fe7090433960a84c708506b0000050246bd3d73c94386af39b6c63d16d83a039f6ec6f1, 0x6b604b72c13b3ef3dc71d0913d53e76db6d938d06b0000056b043839b3cc6bf07100002400502771a6ad6bd0cb2a426638800f7760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab3b005b06671d01228706b, 0x702a02771c7760dc0c916813916e1b715510a5c96aa1d20c113857808b0000062fb07f00002a15820409660807e00002409e6f90b96f87190f33da72d07800000501038806b08b7d00720000240056ad6bd06b04107186f6af39b6c06c6, 0x4901240fb47e02f08a4200ed4006f27d07d10f902e00c7d301607807606d32739c71c6ed3ff7d538b1432b407e3a04fc6a960e01e07f06208b08e03e0c110a1391fb1640e457a01a1365c808b00002a02700f77603302340549008264f24b08e, 0x6f808e6dc09109e6810020f338b07572d42c0e708e00044100620909100000700571a3880082246c039b6af6bf86f3ef7180ef06e71908e00002702a0070720cb0102a426638800f7760230ff10410906503348c40502586b45f12247c1011e3, 0x1011e36011fd2871d516b5db0a400000502771a86f3d70fa6b06ae2a800a1fd09800000538809607f6af86f6b006e2f370809200002702a00502400f7760230ff1041090650330cb48c0254001014054901241e30fb47e02f86b45f12208a1ab, 0x4200ed0cb48c0254001011e30a40a80a90ab2871d55db53401a1260ac0c50b16565721550a400000777610a0e41390ac00002a00777671c10a1fb16460d0ab0000270d816b5c81d50e05710a90008190d70a800002700f776033023405490124, 0x48c02586b45f12247c10d0f14614001011e308a1ab38809639170909203e71a2664202080838200ed0984386af39a6ae2ce1140a40402fe70803b3134c709800002700739138809600f0c103e2660fb77603302340549012447e0ff104109065, 0x3e2667760230ff1041090650330cb48c0254001014054901241e30fb47e02f86b45f12208a1ab10d0f146147c3917090920981b06ae00a40b10a0ac1391fb1641855720920000270050cb0ff1040fb00f77603302340549012447e02f109065, 0x6503348c0254001014054901241e30fb47e02f86b45f12208a1ab3910927090986af39a0a472109c1b54ff10a16409200002700f7760330cb02348c0252900694ff0a400000586f3d76b06ae6f406e09509800002700502a00738809600f0c1, 0x2586b45f12247c86f3d70fa6b071d2f328760d0ab0000050ab39a6af86f0986b07090f60980000056ae6103d707f6af0ab0000077761640b110a0a90000077761fb0c510a0a400002700500738809600f0c103e0cb2a42667760230ff104109, 0x12208a1ab42082010d0f146147c0ed03e0c109609270e03b3130a40a90980ab4386af6f539a07f1b76ae5721b02ce1140d81264c70401fd60d0a81d553403b00000502771a0ff10410d0fb00f77603302340549012447e0f14611090650cb48c, 0xfa4386af39b39a07f6ae0926c06bb0753d16b942c3c909200002400502a6ae38845b4443186132932766dc6a212068115d0da60509200000502771a26638800f7760230ff1041090650330cb48c0254001014054901241e30fb47e02f86b45f, 0x39601b0000270fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab5c84b801b01970e0ab00000702a0270a960d69d6521d50e116e0ac5721491261fd5340a8098000005024, 0x12447e0ff10410906542010d0f146148c02586b45f12247c2080834001011e302f08a1ab8200ed39b39a07f6b06ae86f1b02ce1140980400ab1d50e04fb0196823967090692fe72101900002701b24b01a0194d301900070e70601b0694c7709, 0x1b00000502771a0cb2a426600f7760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab0a90196af86f3d76b071d0f60122877094fb06906e72101900000502700f0a903b71a0cb2a42660fb776033023405490, 0x48c0254001014054901241e30fb47e02f86b45f12208a1ab2fe7210692904fb09800000502771a00f7760230ff1041090650330cb48c0254001014054901241e30fb47e02f86b45f12208a1ab47c6b04380f63d70fa7096ae71d06e287095620, 0x405c94ba24f02172101900000702a0e116e0e40ac0000270cb2a426600f7760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab60804009870939139670e4c70850ab00002700f7760230ff1041090650330cb, 0xa80d81265c102100000500702703b71a3880fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f12247c2080834001011e302f08a1ab8200ed0191321d101b86f6af39a6ae1b02ce1140ab1d50ac60969d1640b1, 0x29053d7217062da16b4e81fd1260a84a70190000275795721491261fd5340a80ab00002700702a0cb2a426600f7760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab0982fe1d57210692906090e116e4bc572, 0x2703b71a0cb2a42663880fb00f77603302340549012447e0ff10410906542010d0f146148c02586b45f12247c2080834001011e302f08a1428200ed0190ae04301b70986f6af39a07f6ae1b02ce11402104069d6086520e116e05d1d50ab164, 0x7217065f92da09c20f4e804000002a0070270cb0fb00f77603302340549012447e05d16e0522a42661011672906047060a816b5344a71260400004000401550364ff7210420360004cd5800420400000270d81261fd5340a802100000502a007, 0xf1fb17603b71a0cb2a42663880fb77603302340549012447e0ff10410906542010d0f146148c02586b45f12247c2080834001011e302f08a1ab1421c88200ed0ae04301b70986f6af39b39a07f6ae1b02ce1146086521d553d021036290040, 0x2a42663887760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab1c842082010d0f146147c0ed0400a41321d10e401b1b486f6af39b39a07f6ae1b02ce1146081d553d0210365741670190000070050270190c5, 0x240052663880ff10410d0fb00f77603302340549012447e0f14611090650cb48c02586b45f12247c03b09201901b6dc3b002107139a86f6af0190000056ae3c96be02100002a0056a209168101b0000050270070190c500f1fb17603b71a0cb, 0xca0bd04204000000b55504200044174c04000000545b6c003b00000502771a0cb2a426600f7760230ff10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab39b0f66af7093d706e71d7210122870692904fb036000027]
private def sub_c_0_9 : List Nat := [0x10410906503348c0254001014054901241e30fb47e02f86b45f12208a1ab4208200424386af39a6ae1b011462c0a83cd0d61110a00984bf08904000002471a86f3d705c71d7283cf04200002702a0246dc00f77603315d0da0ad0406071dc0b2, 0x12247c2080830ed07504072742c0436d80400000051222e73f10426ae00a2a939a6780430000053d73d143804200000702a02702400507570c38808e01909f6dc6a268135804029a72871a2841670971580dc1680ac0cb2a426600f7760230ff, 0x1041090650330cb48c40502586b45f12247c07208b08e0191580366b086f6af39a07f6ae03b0402933c90b661301900002702a00502408e6dc6a238801909f0fb00f77603302340549012447e0ff10410906542010d0f14610cb48c02586b45f, 0x436b003b6c06c604b0bf72c6f113b14b71d6db3a303b00000539b0f66bf7033ef0ef04300000700502471a03d0751e43d901d70c3a46813a838b6a261007f6af86f6b00f67033cf7280313c672d03600002702a00501026638800f7760230ff, 0x40502586b45f12247c0360410023a46dc03b02107186f6af39b39a6c004b0bf72c73d6f113b39171d6d53a302100002a00702402700500f7760330cb02348c4050250ff10410906586b45f12247c26647438805e03d1000360023a46dc04171a, 0x70c3a41465113ff70071e3a838b3916104ff6a970307f0931143d60904bd0e90a80366b93d172708710529a63703b0100000d17db36903b0000243c842c03600002a02402700700500f77603338805e03d4741002660230ff1041090650cb48c, 0x7ac7d870b01900000702400502702a00f0fb0ff1010cb7761041e302303310910d02540548c06540049086b42012445f0ed47e12202f0f108a47c4618201421ab2080830103882662a401903d05e4741000216f27d004a0750f902e1e4118, 0x777612e4744596cb19a69c04e1960ce2a43d605e03d0bc45f12206836c46019c1e975e7710ba06e26a6104ff0be0714b16a503f03f00001309b07100000502745f1226cb3910bc5e253f3450be64661026306e00000b42d05d0000064a5043, 0x66847410914a11749c14e19978366c1b174875503f29e1e62884601ae75b0cd77109006e0723454fd64626303f00044134b07200002a00500777604e4601ae75b12212e4744596cb19a69c19605e03d5e568d2360be6274b11f906e00002a005, 0x70c0bc6cb3881183ff3915113a803f07d10506e3e370703f00000642e06e00002400500702a02702e0f96f20783a46cb3ff3a86bd1185113910ce2a43883d605e07570c0bc02b0877031050433e302317877617a04e45974912e15f49405d049, 0x19c4071e975e2125e27710ba05400002a02702045949d49274966849c78366c1b17487550481480ce02b0bc14a14e18102317a04904e39a3d629e2681e62884606324071ae05475b4fd0cd08d77105400000500702402e0f96f20783a46bd075, 0x3a46ed6bd07570c0ce0bc3d603f38b39a3ff6f06aa18204d1733ec1416bc3a50a105412e1a677618d06f12718c0a51254ac03f00002a0076ac39a3d605e0bc02047404e45919a18115f04802314819617a14a49419905445f12206836c00a460, 0x2317a4941966ac3d839a75e09019c75b0680291e945f2686324fd0ea0874cf0870007db28308700002702a12906e58126364659904706f0000d119306e0000ce0a104d0bc12e1a677618d06f12718c0a51254ac05400002400702e0f96f2078, 0x15f04849266802314849c17a14a11778304914e66c1b174875506f0891b410f08b59905a08d06f0000ae0af6ca08d0000d11a008b0000200480874e108900002a02702045949d49274966849c78366c1b17487550481480ce02b0bc14a14e181, 0x17006809a02975b45f1e926850008900002a00718102317a4943ec39a05e19c4071ae40f24321223500a5e608900002402a0270070ce04d6bd39a05e70c6f20bc02b3a56ac0c23a33d812a6bc6aa0a13d53ec6f439405402047445949d749181, 0x783a407503f06f6cb6a93ff3a803f0000240076f20783a46ed6bd70c0ce0bc38b39a3ff6f018206f1413ec6aa3d808912e1a605477618d6bc18c07006706f0000d18190670670001977007031a20670670000073ec39a020474181023196089, 0x9d47445919a18115f14a23821702319908775b75e1701ae40f77140700a38221223e5ee0600001810234592430cd4077710a20874f308b0870000d113e08b0000de0065dd0700000070053a46cb6b93ff3d13a86a906f00000700502e0f96f2, 0x70240f96bd07570c02e6f20783a46ed7d57d67d701971e03f06042c07000000702402e0f96f20783a46ed6bd07570c03f72772d06f38b3ff6f06d81820603a51410890540706bc06000002a0073f10ce04d39a05e0bc6ac3d56bc07004f060, 0x6bd70c6f272742c0877211413e56d86b938b08700002a00502472d72739c06d0760876cb6b93883913d16a908972817d1c032707e0870003d53e36f708900002472d7276ed6bd38b3ff6f01233a56ac7093d52560876bc087000006210087000, 0x26308e0003eb6ed0bc38b39a3ff6f06ac0c66bc05402004e18115f04802314819617a14a0491990891e92430cd4604077711ae12202909945f26829150008b00018102319a39a3eb75b75e1701ae40f77140700a3772372125e6089000007024, 0x74875508e75b75e1701ae40f08f7714074601433772371e64fc26a2612635e663a34508b00001308f08f0000050277764596cb19a69c12e04e1963910040ce2a43d73eb1e92430cd22c4604077711ae12209945f5e12742910722b534563a500, 0x243e33e172809100002400700502a0270750f902e15e08739c6ed06d6bd70c6f20ce0bc02b7211413eb0d03d73d808b6cb3882a43ff0043916f73e110504302317877617a04e45974919a12e15f05d04966869c32714a49c14e19978366c1b1, 0x81911b09a0000d11b60980000ce0692a40bc45919a18115f04869c2330231481be05114a75b19908f0974e409700044121409700002a02438806d0760f907570c07d10504302377612e20532707d0000246bd3eb0917096f71473d8092000, 0x38b3ff6f03a56ac3cd12a6bc70905425632707e02800000700502402e39c15e0f96bd07570c0ce0bc6cb3ff3913a06a909207d7097080693e37283cd6fa3f07016b94223bb3e46f50977760200321a612409802809a09b0280000d18192c209b, 0x6cb38807d72d08b77612e2053270150000243880f907570c0bc02349804310508b00002400702a02e39c0f96bd38b2563ff1580960151241be4900232bd08701500044120a08700002a00702402e39c6ed06d07615e0f96bd07570c08708b028, 0x4949266869c32714a49c14e19978366c1b174875508e75b75e1701ae40f08f7714074601433772371e64fc26a2612635e663a34508e0000050246a96cb3880f96bd07570c72772d42c6b93e51c07211053e307d00002a00506d0760f90bc015, 0x540456bc04500000700502415e01570902802e39c0f96bd07570c6f20bc6cb3883ff3a06a907d05c1053e37213eb0d008e04302307d00000502a02739c6cb3ff3a06a93eb6ed0040ce2a406d0bc02b77617a04e45949d74919a18112e15f05d, 0x3911233ba72d6bc05c00c00002400701502802e39c6ed15e0f96bd07570c6f20bc70907d38b39a3ff6f02423a53ed14104504e18112e15f04802314819617a14a0491990891e92430cd4604077711ae12202909945f268291500029000027020, 0x6b139d01672f79e3b50b818e6af3d539a6c701600000502402a00c71a6b139d0100383cf0e30b66c76ec6a26810e277612e2930160160004410063710160000070240106f27d07d10750f902e00c70c7d301607039c6ed7d57d67d7019028029, 0x2e1e406605b05c0000056ae02e3d16b93c903602e00000502486f6af39b6bb4440286e50f343902e0000050246a239f6eb0280000070050100ce2a400c0bc39a0fe1e405b3ed3eb0667170d577645919a69c70f01900000502407500c71a6cb, 0x3cf3426bc01c01c00002400571a70c16d3cf01c6bc07d0004410a707000000519a45900c0100ce2a469c70f05c00000502400c0030100bc01605c6b04380f63d73b00d56dc6bd77601b12e01b00000500701600407500c86f6af3966f50196ae, 0x6605b0190000270050070240100e277612e00c0030bc05c6cb07039a6c71e44f445007000002700500702401001b6ed0e277612e00c0030bc6ae71d05c07001c6af39a6c71e44f445007d00002a02400507571a86f07d0e30b63cc2933b518b, 0x5f05f00041308608600000b7db69507d00015d0ad18b61a29e46061b37e07000002a0e30b629360605b00079e6d702e0000071e405b01d0000073a401d01b00000500700c7e17e007501b6ed07d3d76af07055716143839638d6f501902e1e4, 0x470c95750f007700002a0070270240100e277612e0ad0da15d05b45949d49274966849c78366c1b174875515f0bc18117a05d14a19904904e19600c00371a0ce07027628128a0b22501dd07d4ea08605f07c6500c451514c4d207705f000413, 0x74966849c78366c1b174875519a69c18117a49404905d12e71d3d76af39b4380ce2a40196f707500302e23d0a13e37213ed1b53ea1476bb0287064443e16e16e53ac38d6f10ad0da15d05f23b07740d08d0731532ad0c964f05f00002a007605, 0x81910607c00000500c6b101d0100e277612e71d3d74380196f700305f00407c05f00002407c6dc6d53b007c00002a0240753a00770ad0da15d05b0360aa4512f607c00000669407700000502402700702a00c6b101d0100e277645949d492, 0x370940fc2bb10e59f07b0f019d1a80ae59301300000b56207b00000b5670370000240270050ee6ec6dc49d49219a45900c71a0100ce0bc07b1f00374b72261e03fd50c01301300001308801300002a0240ee60616557607b10e11268a09407b, 0x2400700c71d3d76af6b101b05f06639a0100e277615f0bc18117a05d14a1990ce02b14e10945919a69c49d49249404912e1be39b4382a407500371a6dc6ec3b00e30b63c92931d70046d20ee6b94486f104239f07c6bb6e104b01324826c064, 0x19a18112e15f05d49269c14a14e19901b05f06601338e3a00ad0da15d05b70c0360aa72800e04b1116e10040370700420462261e050c3fd06400e0004130740640001ff0464ea04200002402a00c00301027625063a07d09f64003700002a005, 0x39a01c6af00e00000c71a0100bc05c4090060060000060130060000cf20301300000502401900c0036b171d00e6ed6810043a06dc6d53b000e00002a02402700500c6b171d3d74386af0100ce2a401907571a0bc02b0e277619617a04e45949d, 0x40341d41c3f10d301106175e0a640f06a7714073563820cd23e2195f70110000070240086dc01b0776f801600002400707500c00300e00870c6dc71a0b90060383a46ed01300002400507500c71a01000e0066cb0166ed02e0e23cf7766c712e, 0x12c2d701900000702a05e03d4741000190000240116f809e0f301100009e1777678217ff8100140b97190093886f86943ff3ae6ad38b3900303b972d7273da49711c7216f97763ed6f245904e77902c14700280286f3bd77d6b042c20704c6b9, 0x3a80197030f63916b070e86f03639f06f3c46af6da6f543972804302377619617a04e45919a12e49469c01b45f29e1e64601ae07275b5e523600e00000712e47404e12206846019c29e26a0714ff01b00002a02700705e03d01912e776023180, 0x4bd1050e90a829a63703b0100000270ce0cb00e00000672a0a300c0000050100ce00c00e0410502a400671d13b72c17d02045919a69c23825b00600000702a00502400c0030100ce0bc07500e0086dc6bd70c0136b171d2a401668138b01105e, 0xf77602340549012447e0ff10410906542010d0f146148c02586b45f12247c2080834001011e302f08a1ab1428200ed2666f22a46bd38800c3ff38b03d04a1183a80194741465116a94ff61070071e09307f3910363d606f1147037270903cd, 0x1763245ae01000000702a07606d32707e71c7760234054900c90130e40161327060a40a901a57a5c813601a00002a00771c77600c6ed0e41320a40a910a60b0c822e21505236f5f301600002a0ae03e08201300000702400e02702a07570c0fb, 0x7606d3a032771c6a93db3a706c55972101f01a00002402700e02a00738800c3ff00f77602348c4050250ff10410906586b45f1434901244200ed4002661016f22a46bd38b01007807606d3a032760e6a94fc06201e01a1b416e1b2194155654, 0x1f16df01a04a3a86a939f7b171e14601000000502402702a00700e00f7760234054900100410d92942a402548c4006bd38800c3ff38b6be1011e31240fb47e02f0ff10410906586b45f12208a1031bd26609d4ce0d81f16c00e939b6df6f2078, 0x1c6dc70c39c36a31d3273cf3ff72838b3a03c64fc72d74a17e35d2646080120007440b96dc01c00000e00500702401002019a40e0756f26bd38800c3ff38b15e1183a80191466a970071e06003601a0000240070056f26bd38800c3ff38b010, 0x1201c0dc09f35835f0c97011530731bf1b32b662067c2f418f23b2a165c01200001c5f12201d364301c0003c427e64301c0007db44145974981e8022f276784d01481004e02c77d04c0b52a401247369c38844a70f6f240e1463bd28c118744, 0x19f19d57b01e00002a00702702317a49400c6ed0470dc0c905815306e4d007340d01c00000e00502a00771c02015f0bc04814814a19902b14e18102317a49404919649d49219a04e38800c3ff3ae6ed75e1701ae40f7714074601430cd1e6219, 0x66849c78366c1b174875515f0bc04814814a19902b14e18102317a4941963ae01219c75b06807a1e90cd45f77127401c01301e02e70964308101200000e3c408550a02e00002700702319645f17a49404940d27608c27d07369e15318f23b0e4, 0x1701ae40f77140714335f21e2195f101000002400700e00501002019a40e6f201a07801507570c38800c6ed6bd3910297097ac01270b70872d09101300002700502a00700e6f27ac32706d07671c38800c3ff3a002019a40e01545949d492749, 0x156c072d08b01500002438800c6ed00443e1f507510570c04301500000e06909809a4a70130008190f701200002400700500e6f238800c3ff3ae6bd0100bc02019a18115f04840e02314814a19901a0780153a001370e0126fd3c205175b75e, 0x38800c3ff38b6ed00415e3a87036a940971e39f01a43e03f01c00038800c6df72d08b01a00002400702700e01012e7760330bc02305518d18c6f26bd38800c3ff38b01515e3a87006a91467b101500000e0050120790bc0232a47060137090f6, 0x6f201012e7760231800121580960192bd07808701000002400702700e00501012e7760330bc02305518d18c0120796f22a46bd38800c3ff38b01539101c0787093a00136a97217ac3a702901a1f101200002402701539101012e7760330bc6bd, 0x3910f670e6b03c486f6f56af01b01300002400702a00538800c3ff6bd6a238b04e45900f19a1810bc0ce69c02301170f19605e3a801945f70329e1e63910f646070e6b01ae3c486f75b6f56af2360725e501300004002101200000702702a388, 0xc6ed3ff01071a0026a20120130750bc12e70c0117760190234090437036c917d43972d01000002400538800c6bd0020120ce0132a401300002400538800c0026bd01202018102317a49445919a69c3ff6a20bc0110193a80ce38b01370f703, 0x7505605312a6024300264bd0f50591d413605a4cc18501200000702700e0050246f26ed18271e7000231816bd0330550bc18d18c0673a301207506003f42c0130006c16df3cd0120000060e508000600000500368100c0110000050246bd388, 0x15e04a03301200002a00702700e00502405e03d0230251816bd0106cb38b0116f21566ed6f018239a70071e01340548c0204744904000fb0ff10112410447e83149310902f86b4202a93f545f8201ab00a01802d3a56ac3a33d811709001212f, 0x8190db01b0007db1a901a00000702a1823a51717211413ac3ed2da67205235263f01800002702318103301501500000502401570c72507504f6c10150000540456bc6ac04f72d0130150000243cd0310130000050240276bd0106cb38b011012, 0x7273ac3e56df6d807542c01c00000702a00502402700e0ff10410942010d0f146147c20808302f27210100906d07604d6f21826bd6cb39a6bc6c107570c29a0187096ac3ba70e7063c408510c6fe3d701a3d86fd4c339301b62e016022018000, 0x1826cb0167090173a51cc0227211417060392da26303a04401600000502a02700e0ff1040f102f10d10910100906d0766cb12370e7063c408510c6fe3d701a3d86fd4c339301b62e0160220160000070240116f26ed6f01826bd3a50c6721141, 0x12410447e83149310910d02f0f186b4202a93f546145f1ab12200a47c20808301801c7096ac01301672d70c07549b3cb1eb00a0000240070056f21826bd01372d01649b3cb0841eb70901600000500e00702a02700907606d71c27210104d6f2, 0x23809d6f004d2170bb0120000de00b83d00b00000502402a6bd0106cb38b0111566f06ed00a15809601900901520408200a00000702700e0240050230251816bd0106cb38b0116f21566ed6f018201200901540548c0203274904000fb0ff101, 0x8190fd0150000076f21827090293a57060140000070240090116f26ed6f01826bd01c7096ac01372d72742c3b16d870e3bc3c46fd6fe3d70130004416ed45984b1e574981e80276784d81004e02c01477d04c0b50413c040e6c06df6cb6c138a, 0x5d846040713477122f1e955000900002a00706d0763271c171c07e01508204709f3580c90ac5781531510736541bf2b617632465501500000e00702718f49405d04d1f403c3ba4b570e70607c0c00153c124466424914d2ae4d0073063015000, 0x15f00b6f06ed19a2170bc49404912e04e1960060116f21826bd6cb39a00907606d32707e71c01207570c0136bc23d0144503ba6ac1c170e7063c43c16fe7273d73d83d36fd6ba0953de01540d27d07343a45f15313f2d001f2ae1220680e40cc, 0x6c104b6c06df05738a3ef6dd00900000702a0050246bd0106cb38b0116f21566ed6f018200600a77600f12e00901915e03401270006007503f42c00600000502a02402700700e77645949d49274966849c78366c1b174875518117a05d10900f, 0xd910304b3ef6df1e800600000700500e00938800c3ff2a40060020083d93a06a271d00d06b03277645919a70f69c00a0000070240050066cb00971a0030506b101107500838b6c73cf72f79e3d54eb18e0090000070240056cb00615612d041, 0x18e00300002400700900600538800c6ed3ff0046ec00a0020750083b001d0356d571d3910f670e6b03c102800200000702400900538800c3ff12d0410d910304b3ef6df1e800a0000060246dc00900000702400500600938800c3ff00a12d041, 0x60093ef00600000400100305700600000100c00100000300500100100000402400604b0040000030050026c100600000304100400000300700912d00300000700602400900200571a0030506b100c0750086ed39d6ec3cf72f79e4eb3d5, 0x60020030016dd00100000700200438a0020000040050036c00040000020056cb0020000040030016df007]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 12 12 4095 63 3788 125 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 946323 453408 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 453408 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 453408 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
