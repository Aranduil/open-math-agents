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
private def cube_s : List (Nat × Bool) := [(43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0x390630002b063000270630000f063, 0x780630003a0630004e0630002e063, 0x5d4710005547101c01728b0002e163, 0x55a71000558710005d671000556710, 0x5607100055e7100055c710005da710, 0x526710005a4710005e0710005a0710, 0x5e8710005a8710005e671000566710, 0x5568100049681000494810005aa710, 0x5d88100055881000498810005d6810, 0x55c8100049c810005da8100049a810, 0x5de8100055e8100049e810005dc810, 0x5a4810005e081000560810004a0810, 0x5a8810005e68100056681000526810, 0x5d6910005d4910005aa810005e8810, 0x49c910005da910005d891000598910, 0x4a09100059e9100055e910005dc910, 0x526910005a4910005a091000560910, 0x5a891000568910005e691000566910, 0x5d6a1000496a10005aa910005e8910, 0x5a4a10005d8a1000558a1000498a10, 0x55ab100049ab10005e6a1000566a10, 0x5dcb100055cb100049cb10005dab10, 0x5aab10005e6b1000566b10005a4b10, 0x566c10005a4c10005dec100049ec10, 0x55ed100049ed10005aac10005e6c10, 0x5a4d10005e0d1000560d10004a0d10, 0x55ee10005aad10005e6d1000566d10, 0x566e10005a4e1000560e10004a0e10, 0x566f10005a4f10005aae10005e6e10, 0x567010005a5010005aaf10005e6f10, 0x5e931000569310005ab010005e7010, 0x4966180051461800494618005ab410, 0x49c6180049a6180051861800498618, 0x4a06180051e6180049e6180051c618, 0x56661800526618005a461800520618, 0x5aa618005e8618005a8618005e6618, 0x49881800496818004d481800494818, 0x4dc8180049c8180049a818004d8818, 0x4e0818004a0818004de8180049e818, 0x5e68180056681800526818005a4818, 0x494918005aa818005e8818005a8818, 0x4d8918004d691800496918004d4918, 0x59c918004dc918004da91800598918, 0x4e09180059e918004de9180049e918, 0x5e69180056691800526918005a4918, 0x496a18005aa918005e8918005a8918, 0x526a18005a4a1800518a1800498a18, 0x5a4b180049cb180059ab18004dab18, 0x59ec180049ec18005a8b1800526b18, 0x526c18005a4c18005a0c18004a0c18, 0x5a4d18004a0d180049ed18005a8c18, 0x59ee180051ee18005a8d1800526d18, 0x5a8e1800526e18005a4e18005a0e18, 0x5a5018005a8f1800526f18005a4f18, 0x5e931800569318005a901800527018, 0x5965200045652000454520005ab418, 0x59c5200045c5200045a52000458520, 0x5e2520004605200055e5200045e520, 0x5a85200056852000566520005a4520, 0x5947200055472000454720005aa520, 0x45c7200059a7200045872000456720, 0x5e2720004607200059e7200045e720, 0x5aa720005a87200056872000566720, 0x45692000594920004d492000454920, 0x4589200059692000556920004d6920, 0x59a9200055a920004da92000598920, 0x59e9200045e920004dc9200045c920, 0x56692000526920005e292000460920, 0x456a20005aa92000568920005e6920, 0x566a2000598a20004d8a2000458a20, 0x45cb200059ab20004dab20005aaa20, 0x45ec20005aab2000566b20004dcb20, 0x59ed20004ded20005aac2000566c20, 0x5aad2000566d20004e0d2000460d20, 0x5aae2000566e2000460e200045ee20, 0x5ab02000567020005aaf2000566f20, 0x49462800454628005ab42000569320, 0x45a628004986280045862800496628, 0x45e6280049c6280045c6280049a628, 0x5e2628004a0628004606280049e628, 0x5a86280056862800566628005a4628, 0x49682800494828005aa628005e8628, 0x49a8280049882800458828005d6828, 0x49e8280045e8280049c8280045c828, 0x526828005e2828004a082800460828, 0x496a2800568828005e682800566828, 0x5e2a2800498a2800458a28005d6a28, 0x49ab28005e6a2800566a28005a4a28, 0x5e2b280049cb280045cb28005dab28, 0x45ec28005e6b2800566b28005a4b28, 0x560c2800460c280059ec280049ec28, 0x5e6c2800566c28005a4c28005e2c28, 0x4a0d2800460d28005ded280045ed28, 0x566d28005a4d28005e2d28005a0d28, 0x5a0e2800460e280045ee28005e6d28, 0x5e6e2800566e28005a4e28005e2e28, 0x5e6f2800566f28005a4f28005e2f28, 0x5a5028005e3028005e8f28005a8f28, 0x5ab428005e93280056932800567028, 0x516730004567300051473000454730, 0x51a7300045a73000458730005d6730, 0x45e7300059c7300045c730005da730, 0x526730005e2730004607300051e730, 0x5a873000568730005e673000566730, 0x458a3000496a30005aa730005e8730, 0x5a4a30005d8a3000518a3000498a30, 0x49cb300045cb300049ab30005e8a30, 0x5a0c3000460c300045ec30005a4b30, 0x460d300045ed30005e8c30005a4c30, 0x45ee30005e8d30005a4d30004a0d30, 0x5a4e30005a0e3000460e300059ee30, 0x5a8f30005a4f30005e8e30005a8e30, 0x569330005a9030005a5030005e8f30, 0x556a3800516a38005ab430005e9330, 0x5e2a3800558a3800518a38005d6a38, 0x45cb380045ab38005e8a3800568a38, 0x460c380045ec3800568b38005e2b38, 0x55ed380045ed3800568c38005e2c38, 0x5e8d38005e2d3800460d38005ded38, 0x568e38005e2e3800460e380045ee38, 0x5e8f3800568f38005e2f38005e8e38, 0x5e93380056933800569038005e3038, 0x558a4000498a4000496a40005ab438, 0x55cb40005e6a4000566a40005d8a40, 0x55ec400045ec40005e6b4000566b40, 0x5e6c4000566c4000560c4000460c40, 0x560e400055ee40005e6d4000566d40, 0x5e6f4000566f40005e6e4000566e40, 0x5e934000569340005e704000567040, 0x498a4800458a48004d6a4800496a48, 0x5e6a48005e2a4800598a48004d8a48, 0x4dcb480049ab48005e8a4800568a48, 0x568b48005e6b48005e2b480059cb48, 0x460c480059ec480045ec48005e8b48, 0x49ed480045ed48005e6c48005e2c48, 0x4e0d4800460d48005ded480059ed48, 0x5e8d48005e6d48005e2d48005a0d48, 0x5dee480059ee48004dee480045ee48, 0x5e2e48005a0e48004e0e4800460e48, 0x5e6f48005e2f48005e8e4800568e48, 0x569048005e3048005e8f4800568f48, 0x5a4b50005e2b50005e934800569348, 0x568b50005e6b5000566b5000526b50, 0x5e2c50005aab50005e8b50005a8b50, 0x5e6c5000566c5000526c50005a4c50, 0x5aac50005e8c50005a8c5000568c50, 0x5e2d58005ab450005e935000569350, 0x5e6d5800566d5800526d58005a4d58, 0x5aad58005e8d58005a8d5800568d58, 0x566e5800526e58005a4e58005e2e58, 0x5e8e58005a8e5800568e58005e6e58, 0x5ab458005e935800569358005aae58, 0x566f6000526f60005a4f60005e2f60, 0x5e8f60005a8f6000568f60005e6f60, 0x527060005a5060005e3060005aaf60, 0x5a906000569060005e706000567060, 0x5e936000569360005ab060005e9060, 0x526f68005a4f68005e2f68005ab460, 0x5e8f68005a8f68005e6f6800566f68, 0x527068005a5068005e3068005aaf68, 0x5a906800569068005e706800567068, 0x5e936800569368005ab068005e9068, 0x526f70005a4f70005e2f70005ab468, 0x5a8f7000568f70005e6f7000566f70, 0x5a5070005e3070005aaf70005e8f70, 0x569070005e70700056707000527070, 0x569370005ab070005e9070005a9070, 0x5e937800569378005ab470005e9370, 0x5ab480005e938000569380005ab478, 0xb946201089462010b90620108906201, 0xb4462010ac462010a44620109c46201, 0xb9882010a9882010a18820109988201, 0xbd8a2010bd4a2010bd882010bd48201, 0xb44c2010ac4c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd8c201, 0x99ca3010bd883010bd483010b4e2201, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbd8e3010bd4e3010b44e3010ac4e301, 0xb4e23010aca23010a4a230109ca2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010b4cc4010bc8c4010ba0c401, 0xbd504010b4d04010a4904010bd8c401, 0xaa4e5010a24e50109a4e5010bd90401, 0xac8e5010a48e5010ba4e5010b24e501, 0xac925010a4925010bd8e5010b4ce501, 0xbd645010bd925010bd525010b4d2501, 0xaa506010a25060109a5060108a50601, 0xac5060109c506010ba506010b250601, 0xbd906010b4d06010ac906010a490601, 0xac9260109c926010b45260109c52601, 0x9ca26010bd926010bd526010b4d2601, 0xbd646010b4e26010aca26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xb4d07010ac907010a4907010ba50701, 0xa49270109c927010bd907010bd50701, 0xa4a27010bd927010b4d27010ac92701, 0xb4528010a4528010bd647010b4e2701, 0xbd928010b4d28010ac928010a492801, 0xb4e28010aca28010a4a280109ca2801, 0xaca29010a4a290109ca29010bd64801, 0x7a88311072883110bd649010b4e2901, 0x6a8a31107ac8311062c831108288311, 0x62ca3110828a31107a8a3110728a311, 0x730a31106b0a311082ca31107aca311, 0x8b5431107354311083ca3110734a311, 0x8bd631108b1631108bd4311083d4311, 0x7a8c4110728c41106a8c41108b9a311, 0x6b0c411082cc41107acc4110828c411, 0xa354411073544110734c4110730c411, 0xa4144110a3d4411083d44110a394411, 0xa4164110a3d6411083d64110a316411, 0xa39a4110a3984110a35841107358411, 0xa35451109b54511073545110a41e411, 0x9bd4511083d45110a39451109b94511, 0x9b165110a41451109c145110a3d4511, 0xa3d651109bd6511083d65110a316511, 0x9b58511073585110a41651109c16511, 0x9b9a5110a39851109b985110a358511, 0x73546110a41e51109c1e5110a39a511, 0x83d461109b9461109b5461108b54611, 0x8b1661109c1461109bd461108bd4611, 0x9bd661108bd6611083d661109b16611, 0x9b9861109b586110735861109c16611, 0xbb944190bb544190735441909b9a611, 0x83d64190bb164190bc144190bbd4419, 0xbc1e4190bb9a4190bb984190bb58419, 0x62ce5190828e5190728e51906a8e519, 0x73545190730e51906b0e51907ace519, 0x83d45190b3945190ab945190ab54519, 0xab165190b4145190ac145190abd4519, 0xac165190b3d65190abd65190b316519, 0xab985190b3585190ab585190b416519, 0xbb167190b3947190ac1e5190ab9a519, 0x6a906210bc1e7190bb9a7190bb98719, 0x7ad06210829062107a9062107290621, 0x9b546210735062106b10621082d0621, 0xbb1662109bd4621083d46210bb94621, 0xbb986210bb586210bc16621083d6621, 0xa354821073548210bc1e6210bb9a621, 0xa4148210a3d4821083d48210a394821, 0xa3d6821083d68210a3168210bc14821, 0xa358821073588210bc168210a416821, 0xbc1e8210a39a8210bb988210a398821, 0x829272907a927290729272906a92729, 0x6b12729082d272907ad2729062d2729, 0x83d27290735272909b1272907312729, 0xa39472909b9472909b5472907354729, 0x9b1672909c1472909bd4729083d4729, 0xa41672909c167290a3d672909bd6729, 0x9b9a72909b987290a35872907358729, 0x9b549290735492909c1e7290a39a729, 0xb3949290ab949290b3549290ab54929, 0xac149290b3d49290abd4929083d4929, 0x83d69290b3169290ab169290b414929, 0xb4169290ac169290b3d69290abd6929, 0xa3989290b3589290ab5892907358929, 0x941e9290b39a9290ab9a9290ab98929, 0x7a928310729283106a928310ac1e929, 0x82d283107ad2831062d283108292831, 0x83d2831073528310731283106b12831, 0xabd48310b3948310ab948310ab54831, 0x83d68310b3168310ac148310b3d4831, 0xb3588310b4168310ac168310b3d6831, 0xab5493109b54931073549310b39a831, 0xabd493109bd4931083d493109b94931, 0x9bd6931083d69310ab169310ac14931, 0x73589310ac1693109c169310abd6931, 0x6a928390ab9a93109b989310ab58931, 0x82d283907ad28390829283907a92839, 0xb3948390b3548390735283906b12839, 0xb3d68390b4148390b3d4839083d4839, 0xb39a8390a39a8390b3588390b416839, 0x9bd4939083d493909b9493909b54939, 0x9c9a93909b9a939083d693909b16939, 0x83d49410a3949410a35494109c1e939, 0xa3169410b4149410a4149410a3d4941, 0xa4169410b3d69410a3d6941083d6941, 0xa3989410a358941073589410b416941, 0x4a1820003a1820a41e9410a39a941, 0x6a182000621820005a18200052182, 0x639820005b982000539820004b982, 0x64a020006e1820006d98200064982, 0x4b2820003b2820006e2020006da02, 0x6b282000632820005b28200053282, 0x63a820005ba8200053a820004ba82, 0x64b020006e2820006da8200064a82, 0x543820004c3820006e3020006db02, 0x5390a0004b90a00064b820005c382, 0x6c10a0004c10a0006390a0005b90a, 0x3b28a0006e10a0006d90a0006490a, 0x5b28a0005328a0004b28a0004328a, 0x53a8a0004ba8a0006b28a0006328a, 0x5428a0004c28a00063a8a0005ba8a, 0x6da8a00064a8a0006c28a0005c28a, 0x64b0a0006c30a0005c30a0006e28a, 0x5438a0004c38a0006e30a0006db0a, 0x3a1920006dc0a00064b8a0005c38a, 0x5a192000521920004a19200042192, 0x539920004b9920006a19200062192, 0x541920004c192000639920005b992, 0x6d992000649920006c1920005c192, 0x6c212000542120004c2120006e192, 0x4c3920006e2120006da1200064a12, 0x6dc1200064b920005c39200054392, 0x63a1a0005ba1a00053a1a0004ba1a, 0x6c21a0005c21a0005421a0004c21a, 0x4c39a0006e21a0006da1a00064a1a, 0x6dc1a00064b9a0005c39a0005439a, 0x64ba20005c3a2000543a20004c3a2, 0x5c32a0005432a0004c32a0006dc22, 0x6e32a0006db2a00064b2a0006c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x5c3b2000543b20004c3b20006dc2a, 0x13c00000124000001140006dc32, 0x17c00000174000001640000014c, 0x19c000001940000018c00000184, 0x101400000ffc00000ff4000001a4, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x1104000010840000107c00001074, 0x112c00001124000011140000110c, 0x1154000011440000113c00001134, 0x11840000116c000011640000115c, 0x13340000132c0000132400001194, 0x135c000013540000134c00001344, 0x13940000138c0000137400001364, 0x13cc000013bc000013b4000013a4, 0x13f4000013ec000013e4000013d4, 0x1454000014440000143c000013fc, 0x14740000146c000014640000145c, 0x14b40000149c000014840000147c, 0x154c000014f4000014e4000014cc, 0x15740000156c0000156400001554, 0x15ac000015940000158c0000157c, 0x1604000015f4000015dc000015c4, 0x168c00001684000016740000165c, 0x16bc000016a40000169c00001694, 0x176c00001764000016e4000016d4, 0x179c00001794000017840000177c, 0x15e000017ac]
private def sub_c_0_0 : List Nat := [0x1f8374002b35686316700054aa9d66cee59a00152aa759b3b5668009d554966cec59a002755529d6b34004eaaa4a9d53800aa4b35672cf1b6af0005521b6375682bb0013aaa92a554a002752ba576af03daba00154a754ea, 0x5b6abc7e111000ac47e2d45ba8118dadb9da4427700060ebc0d14ed000120222e99d8002a92a554f3a9558e8316ac0a02b7344c0c4619d5813ac002ba0600d1852cf00154a752a554e7a555aac57a3743e2c159c3a1592b1, 0xaf2752a75e2b75020a060ca995f847092448452b79d8c10a21405d73b8002ae5a40d67600054ea94740f821cb8a7580057410c243106200015d07c3d23740bacf9d6accc518c9d8c19881570873b818af15d2bac889a2, 0x9d6b74a9cee114c10cdae25882d06e80057e2d2772e23373b8004eaaa4ab1682b05aa3705a2aa0fa06c1aaab60c2cc2410f5fcbfe761c69dc00059ad3636b4c004eaaa436cf4ac8166c9675ac155427d789a25a63f2772d3, 0x2aec8183236638baca9acf00154a752bc54eaad5dac11f8ab15e89d1461f18fb2159c54c8880057405d678fc000aeaa94ea59aa9d5e2ab5767a46e817628b3d60911552c41789a256eabe784f31f8b4d7809f636c816dcf5, 0x1d205d562bd1200c557b065a44482380054b5495dac862c3e16098c5c85056999b608b556b0901403a55f8e9000c0180b02388b4c000475d211c00154314c1823ad331611c002eb092acd6980054eaed608b360eb804f98c, 0x46ac998390e13ea99828b41d2002a94ea57837555abb590b04888471d2ab15e8b116e1f11ab075c0b3a75957560ac4a28eb5a411c00322646c911aa35000ae80bb101d20015d5529d4aad5dac11babc567b1b13f3b423944, 0x154a750dd55611c0daac57a1f00c0e91d6c1c59b2560ab78189111405595404700154a752bc54aab19089d5e2c70d010e5a4ac87d911000af166aa714627d78b1b11424169b049de500cdaa85c42d075800578a94588b7, 0x21c05c758e908e002a94ea574a955e0475521f1680dd22205c0d8fc628c59788f8114ac16999b1f8002a94ea59aaf1558e99df3c2798eb9d73d58c09d146c7c8880054eac158ab2280ad1598ed1d6002752bc5a6ae0450e9, 0x2227157ead7220448002ef5a44488880057828c4e88a120bd87e000574af11acf5086c604e8a363e3ac005529d4b355e2ac57a3a43e4ef1d6446758b146a374004eaaa4af152aba55637423ad05521f07e0b116e8d593311, 0x28066d59ae61da6316080a1622dc892d41142417e00a000af0240b113a0d18c91200154a752bc1ba11d55b0813a28c1a0fc224bc18d00a01400275552014b5c46142552b000c00a000a9498ad25b4714cfafd60e02805000, 0x556376784f31d73ac23b081622dc24326120b541ab065de07157ac42a6c804fb075e067c75800168281862ee338abc002cd54f3bca019b588c385a08d140bb848000aa53a966aa75793bd558dd9e13cc75ceb08eaed582b1, 0x5c254c222b36246300c2c1088000e21c66063ac005529d4b355e2a71ba11d55cef0143ac4e8a30683f08932163c54d5c3135fe66c05000aa53a83e2a9092c197781c5882d1892fd338ae0002cdaa53a95e2a70141f154cef, 0x9d61f01ab0e5aa66ccf2b50300015e4eaaa437423aab57602969ab71143ad8188c552111840b7090bbc18b0c03067560b075c055c05000aa53a95e2a75560295bad3114c0c462a90f83ac6e84757627451834224c858f2ef, 0x5943758404346b3ad682ab03027c18a045bac396aadc22666d782b5118060004ea5755482380a5943758404346b3ad682ab618060222b011abb85a0b364c060002a754aa99540e80880015d5529d411c052ca1bac2021a35, 0x60c2cc598006262d1892ee3382cc002ba1ba0601a0300861218c8a30015495d2a708e029652d01bac202184846b3ac0c2ef60c0c56630e118abd902e22a6060005525a0b31870a0118000d081c5600c4002baaa53a82380a, 0xaa411c052ca1663e051ad0168125892ee5606785b8009d4a96a9047014b287c0a31ba0601a2c3556aec18ac160c5105bab05fe1241880038a66d818b7001548518dd0300d02380a594b4166313168c95774eb11aac024aef, 0xaa4ae952aa71463740c034060c782380a594b0d682ab5762cc7c0315eab48248b70f80716098c1d8afc46ad55fe54ca0aec0920027519b11aad446800088ac15888d262b445b8001ba0601a0b3062bbc248b7088124002a5, 0x54b3bc7c19b5aa0d00001caa53a9558310000615d81c00002aa94ea5540600000a030028004ea0fa1ed5e8180013aaa92ba54aaad5d8471ba029682c35940601803409227d908a0088b300e0f8062b055fad21d8028004ea, 0x13a2d80cb0e5807a5832df2a8234005529d4060222ac11c23d5c87c000a95538e8280ac03d800aa53a95e031030af4192ac1d20cd9089d068c398484608ec35621e90322d96f3065be5502480054aa9c741405aa11c002cd, 0x9d4b341880a030ab074cef57a0c8248440f61f15708d564ac09919b5b8b88510b65de124002cdaa53a9528185583a42487b0893be784f31f13ac46ae29ea2885b31711a002a94ea578060188490883715e832558c8584b0d, 0x21e27568b082846896109f00154a752bc092ab18eb2013a234005529d4b3552aac1d33bc3e0f8336ac03e00059b54a7500a0301f1572ac1d21ed5a0440933be784f35c42d9778a1144c39904f59d6ac8760fb5be1f000552, 0x13e002a94ea59aa941880a038af00c07c092ab074cef57a3e00d03460a11822b265fc2c57f88a38cab84fabe2644c56d89d142bd44f80006354a7500a030af00e1c655cab04507c57a1258284608ac98588dc144b0177af5, 0x38ab15e8e99df3c2798490f82367aceb13e66ca02c45c423c230b655cc15778191422896130d61cb74ab8fb5be124005529d4b35538185583a677cf09e62367aceb0f81255e89f5aa54d622e21441185b3065dcc157799c, 0x30371680b71ba0d169ab611423d7c0e90000c424aba61c05c0eb161ba0015e0310922741b32116e0003e08d13e28d888b30001255d0431460002483109427c0004957405c468000621240e87c00154a752cd54e02818818, 0x54b3aaa90181d8b557910e46b3d4218fb64a3e0232c45523707e00059b3be78cf41f6000054ea5740c4248ec068ad8e28eb5dcad42284664cbc0218366383b000552030c25620b61b823d77ad014237476000aa402a752bc, 0x5d4b41630b2318b7c8900059b3bccd90f0001255d31d6400c07e00054aa9c054ea5795480c0e90883b0740475aab4d5b1c528abb981ab508c22984ad03422c96f8ec000a94748445883b07e0345aabc97690e1d80015d049, 0x552068233052840000e2c557cb195f8ed2880027500a0380c424abc58aaf95b0eb5a6bf8252ff5d622876abf284000054ea03043d5b08f088448890000153a818abc54f5480c0ec5a6ad8e29a15dcc0d5aaf308c11445153, 0x2ae0015e0b15febac4514660855000031092af0250b164c2c4002a70153a96681c54b5495e031092448760fc2a6b4d5b0eb2843e278cf45933d40e90e594bf84504a5fe5080000a5780627555256cb4c891422882298188b, 0xaa4448760fc2a6b14a14ef1f0af8a21542aeb64990ed9d82757b88b5520682330513a0015e2ba0920c44e836286bc0252e102e0758589d000710a1aee5a28d8882df60e67ca1800014af00c08a11cab8989325b627450af5, 0x144b885b2ef11c8d67a8431f62757d4f013a0007dcf29e627400031aa4072752a50304484e8445603707c2a9592b1c0c819000a9c0c4eaaa40c4890ec1f854c4e8dc5a0aa40d30508c114aa2ea13a00153acd54a0700c4ea, 0x13c3701803613ac7990aca59854c7c1441440015d0490620d81801703ac2c4e80054f3aaa901854a3b07e153032b11710dc1442d954aef60c23c4e90e56011977305338064002a70315495d04959a3b07e153032b106e2d0, 0x2ae0000c0b62ae001539402800027500a56c5500001811e50c0001906650800019408448005529d4aa47e0000303707d80003028450800062ae82483606012821b1a09400024aba0603b000019030ae818849aa4a9d52ad0, 0x11e00018849574066755520380617889d5c20c01b321560b64198ed552af86e0b600006553831092ae80c03006cc858f95340843d620b611ebbc4780054ea94740e80003a48914256050caa1402ae55c0014321ebbd71157, 0x5f4bfc87143000a948710e0000604708e0003b18f04a2a8bd4478b616c0015e08a16c00166cef9e13ce7a88f5c4bfccd88f000a944790e11e0015d031092a9c0c81c9d55480c2f10600d990b1f2a623d580b6066b15548dc, 0x71612a6000a947c0f80015480e2c93d20005104a3880007604a16e284a1b1e088670a10b63442384784a0003f0aa19d33c68800018116678004ea56a674002a72a6670000fb1f855c740e92243b02531e16c50c4708f, 0x29571460003ed541125a8abc473045de444a32b116ac1d74ab4222001590fc1f6554ab2b35680000e2c55660000c9562ac0000c9552aa00018819064ac80001816a2d400018164ac4002bc5a8afc452af0000715f2a8, 0x33aadc7d83654cae0aa9e83423e1822d855e3b57288d340c45788a306c0015aab21f8678ceab71f60d8cf9c654cae178ad42aa7a07c0a3550c447688d5caae40001c596ae0000490620d81b00059b3bd5b8005e0c1ccfab5, 0x154a752ba558b406daab03a05c5911060cc44d00435e20d4004eaaa4ab1682c358c370502aa5dc06c1a8b460cbac2401b0006887e0fb21e5016219d0003ed541122224c8a308e5e227c5a83660c444002b956aac87e19e, 0x1f0a984715406866c888171f855c0d800550110a119d1f81f15311157e05c9919e28c05c0001803205c0b8009d554953aba5a02815f83355a811560171b6aad5f01d0fa4c9612ae1da3a80d95363c0c01aae908644d88817, 0xfa0004f87d60cbbc1b036000aa15309f1462d588abf11a3b56187d0000640c09e0900000c88c086000e22f106a000e208d0f80c18b0340660004687c036c58f481d1f03ec0b8300015496801d00027459af10f87a446b16, 0x27c51b2646a4396a8dd21e67447ab25e02780000a9d4ad87588f0001f44f3081d82dc5094363c110ce14216c6884708f0fa0004f8a3162c1d1a88c5644381b0fc1f627800019406230001e903a288218fb090c207c036, 0x1f62cc3e8b216c36c002b10881f18409f1462d51a8b45873aca22a857e4c8769465d06797d9416060d0a115655ab787c8b6001549650b4000ae03e3085982d4590002ae508220a10002804f8a364c280001c4610c70180a0, 0x61066c001c406054c000a038850c180a161043851a35286000e20a01d23742201a08cb78a1800222ae08980021e3ec8880003a3f00dab21b843c001c40fac204f89e1b6bc0893065de67c6e0001407104f0a346a438508fc, 0x336bbc6dac00007116eabe0007116a2bd00043c242bb000aad6aab60002dd552ab000280872aa0008d45199b06ac94198b746c551831a016e0005023646c0002408c2240747e0b71ba0d02288f5e02dc0003108a114001c4, 0x53eb20002c52aa51563800556445632b32885540d8dc2aa000e21433440cc3eab71f81207dab35883e05b2a8288c197788e3ceb51728ed58c0016114658a001602c1264b0800111556aa160800222aad5dabd57cafca988e, 0x8e2a5c8190092d1c00094928e52a5e59e00167241482002a5ace59c00240c808fe925670009813066127359a0028245f5960008884459400246008a5b49a96528010002684d19a4a1d648005741243987300138a70ce3, 0x17400152aa71c2384002a51e43c8004f6526a2a492504aab656d00059f2991c2d90011de3aa795ae0000c0bc17800275552670b58002bc10620c004ea6e2b48002ce3506a0002ba092b38282d1000b3520d1290cb3d1c2d0, 0x258a79e72df29ab80002a729a5340000a6dab7c002ba062124378729b2b6c002bc59c2e45c800578b3848891000af1670a4148000e207c3d22358b0f80360c0749440685516a945166bc4d00f21c2e49f50ba1740000c0ba, 0x61453570b355c40015e0975c2000e207c11ac581803411e689592f454c7a47c0e955006d5f8ed5a12f1208b995ae8d7014a5c00015394a294000e207c11ac581803411e689592f43d23e00d8e92885516a94557eaa26cadb, 0x280e24f60f82358b03006823cd12b25e83a422046036074aa19e5f2b4cf48f8166bc56d9bc5c502c84a2944a7cde71f30013d8fa9f38a07cc002a5212424001c40f82358b03006823cd12b25e806c0e848166bc4aa1a0, 0x3e72b520a46988189722e629441d754075d6535e71f3000a95538e35d6000501c40603a42207c11ac581a1a20341198781b03a550cf2f93d23e01e1095c4f39750005740f01e000014d4973000014da5720000920c431062, 0x9242e8000a04a0b816caea000848e89647aab80002a72c8590002a72da5b4000a03880c0748440f82358b0343440682330f14806c0e848166bc4aa1a061424447ab25e93b4f48f8288b54a2ad3350a99542bf1da4c9682e0, 0x5c4654000310d21a4001c41401f046b160600d0748443441180d81d2a86797c8b354c7a47c2a857e3b574c685e2b4cd42d5288b4168acb9a6b254406a2f31996924b10665633ad6178b5e7b2da1747ccea96d432985352ea, 0x62c7a4748f8550afc8c932258b8976000014d257100050ea26699f3000280e22db1660c0748440f82358b034344119531e91f0aa00dabf1daba5592f15a66a0479545a2b2d64c6649691e33cab0d25e14f1bd5a53660b083, 0x710504f60f82358b0300683a4221a208c06c0e95433cbe4f48f82891a1682cb3aa5b50ca614d51d0ca97d5dabb8001df458f657680054e5f4be8001751a269ccf5b6654f9c6799c92d7619500071168a9e11a1f00d830, 0xa2f4640251aa3b47002000388280180e90881f046b160686880d04661e2900d81d0902cd78954340c28488ba33cbe6342d33507a47c2d55973d9774b995c90549a8a459312494744ea9212ac675b27cd1da59957094df2ee, 0x8c06c0e95433cbe4240b35e2681851e91f0512342d0596245770038df44e8a8045e4754b6a195e7190ca9950007105007c11ac58180341d2110d1046036074aa19e5f27a47c1442fabb5798009732b920a55a3d22179000, 0x5ec002332f23e73397a800140712342d19a7198f9a888cf33d6da9e5d81f58409f1462786da35224c197790e5722857e0fc33a3ed6c2af2323e8962e25e400169ac95a4b5841aee000710500ba0f82358b0300683a4221a2, 0x59c2ec5d800140864eaaed5dc0000c0cd19a0016715d32a000e20a08d0b4168acb9a62343e0b30360c18b1e95e2074748341f0110a22d32a8688d419e08cbe45d1955dc1a633a4b5ea5f57b1d52da865768ba0012e65c248, 0x19a465741951f467956ab05bcb4564cad5f0be89c994729006210d420cb8814cac3d8efd7d0005f0bea199065f4001c13b31a80a5712fa0000606a0d4000a797bae25f0000248310e4bdc002a51e83d0002ba04a094002bc, 0x7b23d17d24880a780092e25f400018812024000501c45962e83eb0813c4486db063cec56342d01468d4870a11f83ec4faef56aad172ab933ab617e2af1daace33cd3497199442f62dabd51617d432f647a1a232cbb9660bb, 0x5f73906aafd000af06a8d50013aaa933a5f60015d0630c6000501c4174c2051a355971a233a4b9a7199442f5458278870a11f83ec3e9121b6c18f389f5dead55a2e55726756c2fc55e3b55997d5a0bd90c96d2323e98aad1, 0x632be180812053110ca43120ce0de5bbf3da418002cb5fcc0149ae264ea7442b5968a092092e19749123a2615231d9808000302144280059cc01800009ed23237d4c5ff53980000a9ab3d7f800a9eb357f0005911d831a78, 0x4aa6ac8e3ba2380015291c238001451b8252ef98080054a4a49480054a4a8950001407103eb0813c4486db063ce27d77ab5568b9451a3521cae45099d5b0bf07e0fb55e3b565a2c432accb697d80a335440fa33cab5582de, 0x5ec27d77ab5568b955c99d5b0bf1578ed5665b4beaee5982ed7ea8a344c6412afa3243c916219232ba0ca94133cab558241490bfa02b005264187a12c256472494744aab651db590531121099420c0016592a5266e980803, 0x97518638a3b51aa02383090012e645a5060a00282505a0ec08005099527c8002ba0921bcd58000327c89500057414c298001407123446749734e332885eab2d64ad1174c204f0a346a438508fc1f6b403e9121b6c18f3b15, 0x88aa0a22bf2a86896a96d1da1842305b28aba58596761200005361616000e20a04be27c518b313c36d1a87d2244a8fc3065de8662a1e756a84d5a2de6140000c9f83f000166cbc9b29854f29b9251d26fcbb4e899923c89, 0x976a7a6ca59974c298408d0f806c183163d2a98748341f01115414457e550d12d52da3b4308460b651574b0b2cec34004739228e18600038828256acd612c1530c924b297e5d273614c204687c0360c18b1e954c3a41a0f8, 0x52bdcd5cac006758079cb613151ef91a3d63d1df803000b38f59eb000029a6b090000c40780f0011d2569f260534d66acf94cc151da5f48000d84b0c61a9d123cba8cc9666ca929be9bd4b48f8e09e0018003882812facd, 0xfa4486db063cec5633cd3497199442f65ea27d77ab5568b955c99d5b0bf1578ed5665b4beaee5982ed0c9195d06547d19e55aac16f3195a2b2412afa1e4bf5451069ed2b549c928e895567ad947014d2fa3b25484d2cb59, 0x1407105d30813c28d1a90e1423f07d87d22436d831e713ebbd5aab45caae4cead85f8abc76ab362b1a1682d159734e33a4b8cca2066af65ea5b4beaee5982ec01ad6006000e20a08d02e98409e1468d4870a11f83ed65ad0, 0x32c091ecbd21e47297330d00044977b0668ecf81498e827174cb08571cbf4001961e8ecda30295f40009b0e1688ec8110235ea0015393626c00079192764d10110233f20001882404731011800574088110000327e483000, 0x14028d1aa2c2fa4384f0a133aac0d12d02da865868f47b23c8c93b26880901200038828051a355a08651609f13c4486daef60cae57e10e1423f07daaf33aac0d12d15fa3fd8682965ac39a308561a0000535461c00209c5a, 0x1f6accbead022436d8cb0613ebbd5a9a233aac0fcafa7b292d5cafc55eb615a2de5a2bf47fbf37a40c8c73eb8442a1c988561cf3c1488b0000280c5529d40c40c832552ab845aad406a70959fd79e0c8002a5208410001c4, 0x8d0b456b0835f43e87dab45caabc76ab35d0654f9c665bc2a81222c2fab418c9f9496f648208b5fa91a56cb9258b69f9c6f5ae8248e3eb8267f8120000327f8ff000224f3173022046bf4001c414028d1aa2c13c438508fc, 0x13c284ceab022436d8309f5dead58c82204608c002db6a2d107212c34ccb66cb7010822c002bc108210000a0388b2c5d30813c1f4890db60c79d8a8a346a438509a233aac04faef56b34c019061f867956ab95b049d7e2c9, 0x23865996bd910a4258713a000280e209f1468d48709e22436d77b06572284cead85f83f07daaf1daba0ca9415606895ab195a2bf5234ad5b622c11c2034cdc08e32d1082166cb0e25822c002a7274470001c414028d1a90e, 0x5b6dc08e19665af644290961cc340009561a4247a3d912a000cb085622e4c190957d62540001912a2540001c72cc44002eb238c3588000766d18138289b2c34000310500a0002ba04e09c002ef5a30462d9a648d2b56db70, 0x22436d778fc33cab44fb065726756c4d324ead48307d3cead172afc1f6abc76ae832a3e9582de344c558cad05a2b2d64ad615420cfcaf504822c8213a046c404acab48cc3656adb65ac39bf084259364120005a2918d34ad, 0x5f88d4870a11f83ed5799d5b06895aab45a0b45234ad5b6cb4424d92580c8392427d6da879192046ec839000aa53a818849032aa54f07279ecb5ac8980e400018810020000501c48d000cf9c664962e98409e1468d4870a1, 0x5c2d6610adb12a0000c0d3116000501c44961f58409e22436d831e713ebbd5aab45ca28d1a90e572284cead85f83f07daaf1daba0ca8fa344c55689960e52ac42b1165aa78144440e4000501c414627c4f1121b6bbd832b9, 0x3cead55a2e546a4385099d5b03f07daaf1daba0a09a262b10a101922740005024b56843850ad112aa789d4ad48c254001c4140449682d1064a7a56ccf8429051182865ab865e4ba4327e22d93a0007107e46d9b2c452508b, 0x33ab617e0fc1f6abc76ae832a5047d2de632b416887212b2ad234ad5b6cb49d0231a60c9acb6a4841c8000a01f91b66ca4a48ed665709744634c0001857834c4b8ab8ba25c000a0388c205189f13c4486daef60cae57e07d, 0x6e61f8c71a67783c870904884f60111eb272e021a4304e63fd938ac086baa45c8a4ba7e8002bc59c1f83f0000327e89d80054ea947193b29cecc718001407112587d610278890db60c79c4faef56aad1728a346a4395c8a1, 0x1c2f3954800140712342f248d2fd4f2db97292e339f35a0b4565cd359227c518b313c36d1a87d2244ed832ef6324395c9e756a2857e3155683f0d119d5bcb947d99e5b088d57aad1f43b496127566ba18703232a041ac91c, 0x1feb58001c41411a26caf249719cf9a465a0b4565cd359292923cb997f2f16da9e3f4c217888d0f806c183163d2a98748341f01115414457eb4caa08f344b547692c350ac83504628aba57a2d22f220d6fad629a2e5d194a, 0x33cab44fb065726756c4d300649d5a9063e61f47d4d906479d5a2de77a88dd98288cd1a1682465524e96b2744852f0fd1fa000280e202314627c4f1121b6bbd832b95f88d4870a11f83ed5799e33ac65c04ba34c7addac0a, 0x21c284890db5de3f0cf2ad13ec195c99d5b134c93ab520c79d5a2e55f83ed578ed5d03e96f1a26331a1658725d647071bbd9b288c191fa956a7a56a419752f10d1f88b61c8000a03882e98409e1468d4870a122436d778fc, 0x1f83ec3e9121b6c18f389f5dead55a2e55726756c2fc55e3b559acb2fa92c832e832aac1689e053d2b622241052bf9acb00494a4e3a47d514a454c2818ef23d3ca3991c7e8001c41402e83e803048040f9c6661027851a35, 0x5dd2e511ada874b5c14b6a4127de02a09000280e24ab53a28c4f89e22436d77b06572bf11a90e1423f07daaf33ab61582b5568905054050c4489e61f76d52e8149ab842aa4000193ee7dc000a0388a758409e1468d4870a1, 0x552b58003596d490954800388281840a346ab2d1609e21c2847e0fb0fa4486db063ce27d77ab5568b955c99d5b0bf1578ed5665f52599e55a49c832e832a5047d2b05bcc55684ab53a7e988bf310aaa65693a1a808c219df, 0x1fefcc192f75521c8000a01f60ec554b970691d78800140711840a346ab2d1609e21c2847e0fb0fa4486db063ce27d77ab5568b955c99d5b0bf1578ed5665f5259065d065574c5d6227e9750005df176098855d2000ff029, 0x65ae004213a000710500ba0fa00c120108d07ce3324b61027851a3521c284890db5de3f0cf2ad13ec195c99d5b134c93ab520c79d5a2e55f83ed578ed5d0655598fa560b79682d15961c8bea2c41291a5693a046b59752f1, 0x1c634e5589532c21588b2d53c0a22207200092d68a4695ab6d968d35c2210963b31a6000501c40fac204f1121b6c18f389f5dead55a2e51468d4872b91426756c2fc1f83ed578ed5d065559ab033cb456597d5d47f814cba, 0x1407105d07d006090084683e719925b0813c28d1a90e1424486daef1f86795689f60cae4cead89a649d5a9063cead172afc1f6abc76ae832a505598fa5bc6898ab195a0b45658722da4d870bbb76488ca58239887dc9d4bc, 0x5d4000501c414627c4f1121b6bbd832b95f88d4870a11f83ed5799d5b12f9de122412000501c413c28d1a90e142688c91367b0e485493a00092d254675ae38c001c4610278890db60c1f4f029e88834c0045d79e4244a800, 0x56aad172c6846a4385099d5b03f07daaf1daba0ca8030480409cb8d3e719925cd320cacd581a262ab4165adb95b33e2224148c6587a0125fd1b5800e339cb309d209432baa2d9f84120016816d4d4986492500aab65b0164, 0x798d1411839000e504b8970003f236cd949425dac897000710019f38cc2e98409e22436d8309f5dead6699068d0b6d04cad0460e52345b07200024839072000e20a0174c205189f13c4486daef60cae57e2c90e420c3e9e7, 0x60cbbc019f38cc28c4fab95f8b24390830fa79d5aab45cb1a11a90e1426756c0fc1f6abc76ae832a0900813971a6392599e55b34c939061f4b78d1315632b4168acb12a34e36cd939cb301c8975d6470bf33f95a45d2313a, 0x5dec195cafc5921c84187d3cead55a2e58d08d4870a133ab607e0fb55e3b5741950060900813971a7ce3324b9a6419580390772ba324cf48e73a55acc1a625e6c97e0720000e2bc9b2e5869097000280e20ba610278890db, 0x5dead55a2e51468d4872b91426756c2fc1f83ed578ed5d06556f3195a2d652546444625e56a9e9567292144297408ca5aa91a6000501125a0905234bc974864fc45b12e000a72e17280ec001c41402e9840a313e278890db, 0x1426756c0fc1f6abc76ae832a0900813971a638cf2ad9a649c830fa5bc6898cad15960e41dcd90640a06991c6e692a3222312f2b54f4ab39490a214ba296251c9028000af04a094000280e24d90fac204f1121b6c18f389f, 0x5b0bf1578ed566b2cbeae832ae34cf2ad24e4187d2b0632b44191fa956918e54ad884bdc960236b2f3d6b24207652e5d039000280e20ba610278890db60cbbc019f38cc28c4fab95f8b24390830fa79d5aab45cb1a11a90e, 0x206795692720c3e96f2d1446b684abdb5911dcf08634f2b317dce41aa254000a0142675580fc1f6688ff0296b2929c1a237b66587a33f076000501c461027851a3521c2847e0fb0fa4486db063ce27d77ab5568b955c99d, 0x12e9e672cdf9f2a04331b56ee090000310cc198001a26b8dd832097000a9c9e06400018c324e50c6000188640c8000e20a061028d1aacb458278870a11f83ec3e9121b6c18f389f5dead55a2e55726756c2fc55e3b55997d, 0x3e7199258ba61027851a3521c284890db5de3f0cf2ad13ec195c99d5b134c9387d3cead55a2e55f83ed578ed5d065559ade62ab4565ac904804039139106e34c70282fa8b01cbf31fe0ec4ab8349438e7b4f7514a4e7c063, 0x5a29e63809750204c1402b0731f6749ce7c41901d8729c0eb8c40ff7f01d9103be8146d44a80054a4343b00054aa9c72872000a9cc083b0009a949a8295c0e4000490621d8158000620ac1400006204c0980038828234003, 0xc43706e000a9cbd90d000a95538e71ce0001882e05c000188140280006999a7c6394002a727c34c000a03893d92589e22436d8309f5dead4830a346a4395c8a133ab617e0fc1f6abc76ae832aacccf1e7568b78d12d0, 0x8cc92c120910fc2ec5e0435af3d84ac725031c08b9ce8f4a293d464006000501c413c4486db061468d48709f5deae45099d5b03e97e0fc1f6abccf1a256aad0f3ad11caddc0a02e7c639c86baf1ff0d914bf30641b9ac917, 0x14108bac922e002825069ab4228650a22e0027ccfa9f8254002cea98090000a038934d64acb8d02e83eb0813e28c4f0db46a449832ef6324395c9e756a2857e3155683f0ceae51f66796c2af55a3b5741950067cc83127, 0x342b54a72b45bc6051c49d936728f08004be4a909c583940023dc794945ed064523020000c9ef2f60000ca0229c001644f69ef3e27dcfd9fd3689f000496bda38a885491865029860b2b12413c0009ea3228a51c45e8713a, 0x6be7e80049d9362744e8004be2343e09d16606cf4b1603a3e07d84402e5116ab1c06861cce8462a80682dade28a59cf789d000029b31ef000a9cc3987000074240fb144a8c4f8a31668d59307d086439198b660cbbcf3ab5, 0x33ab54a72b45bc6051c49d9367284e80003202901a045b8bc06eadd2640d1570eb1440015181d1443ec221e16102343e3163d23e0a22bf55005cc39325aac70a319d28a0683c8465bc2751c47b8f21492515f3f42740000a, 0x5caabc76ab330e0edee0eb0013d98408d0f806d8b1e903a794f10f81f605c221445aac70c383b33a11992a3345ef700b80027d235644f69bb39551cdb542a7c4e81b0941f58409f1462d458a3521c8cc513065de79d5aab2, 0x38ef24f080059c7a8f500047281a2c3fc290784002a51ee3dc0009f146c991a90e1442cc3eac4164559832de3ce5180001713e28d9323521c278508fc1f6aa0d12b71448be7b2331661f45b1e53c4c19779e756a67d5a2fc, 0x60cae57e2af1661f4f399d5aaad55a2e51daba0cf2ad1f4c655849b5a2655fa8ff3c2f10f5202058d71034107f84d4f08008ab10080bb1792641010007ea3f158aef33cab43eb063cf26cf0be26b8638143af3d515620101, 0x56e28917cf64662cc3eaa0936ac5832ef632ae4f39e356abf15a2af5ca3b5742b330e0edee0f73347863ca0240cfd4a393481a784002ce2684d0002ce28e51c003fc26a5220820200027c51b2646a4387e0fb55028958aef, 0x54a3f47e80054a3d47a8000920c43d07a00027c51a3564c438f0ab22aebc02208f2840d06e94200027c51b2646a438510b30fa3f0ce8fb5aa538f094616cc19779e756ab795a1e100027c51b2646a4387e0fb5506756a9a2, 0x46a438508fc33cc64d12b745e3d4cc1577f84d4a442d8b0978ab80014627d7e32646a43850aad1f83ed5419d560404ab82c69c12dadb4a268dd90311885055c002ce57412c258001468d5e39ea8a0f087ea061ff208ab800]
private def sub_c_0_1 : List Nat := [0x3348085390140621e0a02c408ec49a9a36c4dd025942000b38d19a300007ca43624080015d01f03e0000c08710e001019483e2785018000327c4f8800762f249aa5e3c280c0001c73c784000a313e2cc3eb065de67d7e326, 0x5741242c859001235862c813a05c4f8a364c8d48709e1423f07daa81663ad660a2164bbc472d45885583eb063ceb947699f5f867956ab51f53d919a2f30e0ee0431928c675581a256e4f8a74db54126ca14dc0f44bcabbdc, 0x2685080041410ee44e39c700071de49ea8a10f87f3af788638e3800320ec4f545087c3f8e3bc438e0015bcf60f44bdb115705880c7abc73d4f0a280fe4120015bbdc334d0e0a19010ee4501800014d40ab80057830060000, 0x21c278508fc1f63ad660a2164bbc472d40fac18cfafc33cab5621563ceb95540fa9ec8cd179870770218c94633aac0d12b727c53a6daa091ac30a12380b2594604797f840d04cdc3c6f707b99a38e0b1b1b3140c21dfac26, 0x26a200c83913200015e0801000005189f1661f4cfafc56e71dfe202202668ccbdc332000b29351bf2988f10185a404002a554e37c6f8001468d481901201298e380054a4008000003035c6b8005902740b8b313e28d93235, 0x3c21640f83801af2620aa9a249a8e9c8b750318630004c097a532a90000c40680d000ab45c08068412d97328268dd87f118850824002ce5782e05c00055aee49a880346cc6133b60963f9bb204000addee19a028811e4bb1, 0x56f3d89a94878eec47a99a7b8640000fc1f6b30592ef11cb503eb063ceb947699f33c3ea7b2c430e6895b9901ea6610219a412cac258c62b0fd59735c14a318002ce2b0560004f658861dfe0c618c0007aacc0fb3d995b88, 0x30e0ecab3065dec66041e71f4678cf88e5caab57e2d41da509508d79b84bccc8c6058641018f578e7aa283c21fe3f47f48218c0015bbdc33405102080406785c880d4060015bbdc1eed88ab82c40680c003b168607d02000, 0x2751d1354e54f2a7c9e4623212b582a9b940640001c448250a6230c4d2640002a44e531135cf918c5080009d9b6a809f48d5913d80b89f1462cd1ab260fa43919a2f144278a70a11f8688ce8fb56eac1540eb588b3059146, 0x40600140cc752d4388b999000b427b4f79f000e69c709fc254c82402793953d4ae514a388bd0e320000018245fe8e269a7953e4f231199483311392696184f0004ad60aa6e501990013da7bcf89fc254018245fe8e1684d3, 0x5a80017831a11e3b01a0a21423f07d8b660cbbd5aad40008dd282d9566001512815a13da7bcf855d3944acffa0340e38c8f4968fa3149252c0e6871175620013d4ae514a388bd0e55c00245ca24829ca6220400090130c74, 0x33cf484b98d07a0005020b4160005003d07a0015395c2b8000e225f544b51590781b82343e01b060c58f4aa61d23e0c51890885102d9673de0c0000310f01e0001c41403f0d10fb0661f58409f1462791a956568439622d4, 0x55eac4000a0424848000a045e8bc001c413c1ec00003048bfd1c4d3320b427b19907281140ad15628dd59ad995d2e57b4b8060a292cc624e450d634e56183f0d107b2fa5703984856e0cdac87d3360f4090a31b68d577a0b, 0x8cbe41d96445e849eb03d000280230460011d168cf60fa66c6e09f1461ec6d88c5648d55a3065de3f0d12aa45e849632b93ce6787daa80765917e2de5caab55892f1daba0cab597ec470868ff6e6ff03f0b070cb58001c4, 0x8c89416cc9ba9ca857f47148292e56c62524b58004d3320b427b199072a04018245fe8e10203d8e8a2a322884a0b66a72fe4832b644adb4db2b14b29e8c292d6b08d0f806ca983362c7a40e8e92a86887c1e23a2110cf144, 0x2fa5710722c7a4b5c000a04588b0000a041c838004e9320b58001c4320640004f9320640000c627ca8cc80000060917fa385a13da69990502a88cc8394068101ead65672e65c2724d2c301e8000060917fa389a71d09d28a, 0x56e5f4ae3590d80484bbdf31ab74002d70fa66c6e07b1b6231592b460cbbc7e2c63ce678be95c6b21b0090977be6396e0000621b03600011a1f05981b2a60cd8b1e906a074749543443e0e61df3401202219e288c18232f9, 0x2a86887c1a03501202219e564b55830465f2c1cdf22d417094df00051ea7d6e2dd11a1f05981b2a60cd8b1e954c0d4749543443e0e61df34050ca218a2fa571f02dc0001f4cd8dc0f636c462b2568c19778fc344b18f399e, 0xf636c462b23fe8d55a12a60cbbc7e1a233aaa9632b93ce780cf0fb56eb60be95c5bcf7d56b595d47307712d0d9159660ae176ca03600054a3b87700014084d750000327fcff80011a1f05981b2a60cd8b1e906a07474ad3, 0x8c0697ca2e88c82c360001408b9170000fa66c6e09f1461ec6d88c5648d55a3065de3f0ceaaa45882d632b93ce3ed6c17d2b8bf172bf35623b4df00046eb65682405672b92ca5f5a2b7247a809566f83e99b1b8b744f8a3, 0xf806ca983362c7a40e8e92a86887c1cc3c4110cf14408cbe41d95c45e82de9acc000b4001a409a68dd59ad995d2e52ca419889213a86c8c47ce559be11a1f05981b2a60cd8b1e906a07474954344730ef9a0090110cf306, 0x4800f4122ff470b443649294322d572415fd312a70624ea9a56caa95981f4cd8dc13e28c3d8db118ac8f8a35568c19778fc33aaa9632b933c3ed6c03b2b8bf1568fa6b8ac48f0130504896e30901a1b0001c4880b700008d, 0xb4001a409ed3de7c03d5ac0917fa389a6b243650699142284d0aa194394a2dd9448dd59ad995c96436000504a5e572dd000b4001a4007a0917fa389ed34c1c86c8e537d454ae56722d20a489881b0004d35a13d81c803, 0xf806ca98335aec58f4aa61d26887c1430e8510c51832b8bc983800014d75790000621d03a0000ee1f4cd8dc13e28c3d8db118ac91aab460cbbc7e19d554b195c9e71f6b60ae2fc5cad79589881daba1788005741243b877, 0x4f2c1e56b05912a49324ac61a00120a69988c1c004f69ef3e01ead60060917fa385a134d2006c8e13f9570959cac1e45c9d4829a66206c0011c269a7953eb4001a405a20917fa37566b66574b997096534d0e61845d7888d, 0x5ec0004687c03654c19b163d2074749543447947c1d1088678a20465f261cb2312424f5d898001408cd890005a21f4cd8dc13e28c3d8db118ac91aab460cbbc7e19d554b195c9e71f6b60c3afc5cad79589951daba188000, 0x66c58f4aa61d26887c0442861a8301442f2628b7ae462a000188600c000120a48988c340026a072b748bd0e072000364f69ef3e01ead60060917fa385a134e384fe2742563a4e54d49e586b0c93a1dd883135b2942352f6, 0x95b2254f29097d1c539b150fa66c6e09f1461ec6d88c5647dd1a93b568c1977b191f8675552b93ce6787d8d95b0bf16f2ad1f448558a237984662d92640ee1a2709124c000502234460000c0d91b200139a8811a1f00d953, 0x8e13fa6c93a12b1ee72a925ec002835085b40011c50949a95a3186c0013d8018245ff34d6823807a1b17b0398fa80e3a24b274c365cb0551049a30ada53a45e8703d00092e69c64511184018245fe8e1682d99375397f241, 0x8f71d1413188e13fa620954d33958b800320a0935c7c6300027b4f79f0b249d4705051f98aad64d6a5284cbc5b4a298b8005369c940cac62a0016486c4acb697b4748fc4e9454799b2a494da5d920bd8004f69ef3e141293, 0x38810c21800038e998f80011a1f05981b2a60cd8b1e906a074749543443e0f11d13401202219e288c18232f9076591192127acc74000a04648c80048f8e28f18e0004d6a513fcad6360014da6d5032b18d0009ed3de7c317, 0x640c80004f69ef3e164ad66374256d28a9b2a494f4909569b18e31d0fa66c6e09f1461ec6d88c5648d55a3065de3f0d119d5548bd092c657279c7dab75b00ecb22fc5bcb95588ed5d0621fe0b063e35c219e23a2f9590000, 0x9f336d900009a60f631c6b62e00c1232060ac5c004f69ef3e17fca6a9cbf9903188e91f89d26b8e13a54da725032b19000094ca227b4f79f122e44b205051c27f13a12b1ee72a79524992563200011d23f13a8f31c18d47d, 0x59eb3535a62618c88004f659805c6e0a30f68d55a22f62482d6303b30e571fab170007100b8170000f631cf69ef3e0018245ff34e35af662ec81352cd964c617b0009a71ad444f69ef3e001a038e91f966cb09649ad38268, 0x3b0000e243b6480001880b0160015d2ce03c078004f99bac8c002f607b18e7b4f79f000e69ac9320c5d91a6a0731f14a5095b4a4e574bc630c1645ca646ec60002cda252c99126b8e71f151ce55429a647c85552c8c00512, 0x1b62315910646aad1832ef1f8688ceaaa4168b1632b93ce3ed5bad82fa5717e2e55623b4972e82dd0150c2163b019192bdf3ba77a239d8000adc7718d016d019280033628c6e08c1b6c643dab45641f5ae01e016c91e99d8, 0x8e71f1314e55429a647cb850093e429d811a1f05981b2a60cd6bb163d20d40e8e92a868a308f839877cd0048088678a230608cbe4be95c45c82de932600134d3ca6907b18d4902ba1c45d7b4f60061f4cd8dc37c27c5187b, 0x734e4923794c97d9d2409652113acb190a93d9d0009ed3de7c3186472497b00346f2992fcd34a00f631b0595c965934c46711ce3ca944e52ea6fa6467400134cdf9ca9c945c7c9749b59c0009a74388bcae5ec0f401a6b, 0xa9d22e512fe4e49ad6b34e000d1930cf69ef3e269ac960ad256b34d9449ad4a4bca12a296d3490009425728a4b245e8734d0009c8ccca25149425734900134e894b294cd153ac84960939a3000a252c642a4f68a0018c2f6, 0x674d154034e6a000241cb04d8d380048f8e28f99d0005ec0f631cf69ef3e001cd3630ce9a326155d1c1a74c462a8dda6ca663000245ca262a9ad6b31500134d9d3464c2aba383185ec0f631cf69ef3e0018245fed2653237, 0x2f400155cd359b44a594850be9d655c8449d20d5f1122a62843e99b1f836c7db065deaa0cf0fa55ad4890b53000aad3a8e957caa0991226a4af80000a6a6d48002ba09217c2f8000068de69acd964c8935ce58e71f150a69, 0x6cc0015e0811020015291522a0027b17a21afd5b0800388289af80011e689782b26ba001444f613e66c4687c03654c19b163d2a980e8e92a86887c04433c50c35045288be4bc98a2b882d12a295be5e886bf56a80015397a, 0x24ec9df887f2730903f8000301fc3f800574b382684d000aadae83333628daf8db60cbbd5cafc0f63715a07d3ceb955919d5b03f07dab11daba0a099e55a4c56f3199a6b25b503215649d9a3f11282049cb666d2000e2420, 0x1b8ac87e0fb33aade7b38a172205de1963746e1c742631a454002ab16ed741999b1461ec6e2b40fad7c6db063ceb955919d5deae56c0fc1f6bf1588ed5d0679569315bc00e69ac920845470bfa4ea9cd22b6909ad64190ab, 0x45842512a295b73654f25d6a6902574bc510d5255c616bad7d5b8330fa66c6e0a30f636d08ab25684ed832ef1f8675631e75723ecae2de5cabf16c361446ac476ae82ca1fc8a8ab15810ce63df3ba77a238ac000aadb0833, 0x6323f0cec61920aa917a0b58cae4f399e1f6b611f2a222aa6c1d95c5f8b95568fa5624bc76ae87ec594e6bfd20655de48143d44c4818003890fc988000328048a80016eaac01af6416b24122ff6301b16d03d8c695a7b4d3, 0x7e4870e00000e61643e99b1b827c5187b1b623159235568c19778fc33aaa95c9e71f6b617e2e55623b574165304d8d00800048bfd2b059598a295707d336372574d98f31c04f8a30f636c462b2510a792ea9246aad1832ef, 0x543395938008e31854821c0011e631803048bfd2b4d35932ba6ca884a0a79494619ca8fa47a0111a1f05981b2a60cd8b1e954c0d40e8e95a6550d10f834070024044562678a1ad5550511830460343b4bc9a92b883987c27, 0x56eb60ae17d5f8b95e92b13be774ef0ed086f89d58c72d43419396a000071d2327000af0638c70011e564803048bfc362da8c695a69a8154470149b279732e134a759ca9899c4bb53a700000245fea212821c47cb5e47a01, 0x4b8c99a71d811a1f05981b2a60cd8b1e906a074749543443e0e61df3401202219e288c18232f92b85f51720b7a45a8004f6526b5c3e99b1b86f84f8a30f636c462b246aad1832ef1f8688ceaaa4168b1632b93ce7347d8d9, 0xf82cc0d953066b5d8b1e906a074749543451847c1cc3be6802404433c511830465f2570bea2e416f48ec0009ed3de7c03d5ecc62698038c6b24122ff0d8b68819c05ad1e6574b952737d50a924d33125c1f36745aa30a9d, 0xb33da3c9c02d4a21412509be0ad494d93b01f4cd8dc37c27c5187b1b623159235568c19778fc3446755520b458b195c9e733c3ed5bad82b85f57e2de5caac5118ed25cfbd741392c2d8c323256f8f48d19968445a80008d, 0x504701281be9590cccb1b87a4634e680b815184f629d6b20a4904df53e4b59d3255320ae399200006e27b1ba25e9b5df30190648091bcb2400015292024000140a799be700004d30060f631af6630b24122ff0d8b6881a56, 0x2b85f57e2de5caac5118ed7deba09c974240a797bc618ba7f9ac81e8141f8c73d23bcf51c78b0240001441d81b866c3dab40fa2306db063ceb7911ab21f8bbccf2ad58c5f4ae19d1468d5552b013eae56c1a256e8b10593b, 0x3d80001987d3ce66c51a3558c3a15b98e34c7b1de430208416591a6000470cb3df3d80000c9fd2460027b4f79f0a0991a883b01f4cd8dc13e28c3d8db118ac91aab4276c1977b191f8688ceaaa4168b1632b93ce3ed5bad8, 0x5de4b1059e75bcb95118ed8baba0919ec27220df8bef48a472589fd7784dc4122e1d00000e3a245c0000c082104000820e18047f4002f05646881987d11866c6db063cebbc7e0fb33ac116a2c61d0ac55b9a6845090f61cd, 0x1f07302219e2861a822ad52880697c9793146a505adf2ff11a1299703a0007408f06666c6e0db118c1977ab91d000269a8853d18655803592bc0462b21f8688cead41f60cd822c60fa66c7415c08e28c6daa85624ed1ab06, 0x1daba0b28458e6a6cc43ff08a001ae83333628c6e2b21f83ec460db60cbbd5c99d6088d5552b15501ed5a07d3ceb9476ae8525395fe98208a00269a8853d1856d8031d027ccd83511a1f00d953066c58f4aa603a3a4aa1a2, 0x1caf4911b7d32c6aa1988c0005aa6980307b18d7b3185920917f86c5b440d2b4f69ef3e1413233804816dcbc9b2a792e81d6a8d741987d3363705187b1b6844462b246aad1832ef1f86755522545279d5c8fb608aa158ae5, 0x16eaec87af60060f5648245fec60362da8c695a6ca8a9eca4e494f79f0c8da824046e2b1058599a6a21280453b11f2384fe0fa66c6e1be5e21dc4a89f0f636d592b4017395aeb065de6756327956e79d5c99e2b85f56f304, 0xd8b681ec634acbda7b4f79f136545293924c8da82401192e4744c44eb2ed4eb389751ce3ca644e537c460005ec00c1eac9048bfd8c06c5b4a2a7b2939253de7c3236a09011bcd34d71ce3e2622d4116729c04d32e074000, 0x1f000155cae9a6b54198dc5681f4f3ade446ac964bef6b24e40f1a68143a4001c41402404800016eaad540449a6a2231a9e00682c4f99b0f806c19aa657e510d11322583b4ae1430d45e5873f220e3a0002c90060917fb18, 0x53d34d7b0034812b9444615920917fb180d8b685601d4173d9aeab70662403e99b1b8b54518db564ad0833065dec65631e71f46795c95c5bcb9556afc44649d588322583b5872e80203a48e3617788609b992348f6211139, 0xb33da7bcf81f6120222a81d0d747c0331208bc3e99b1b8b54518db564ad0833065dec65631e71f4ae4cf15c5cac1156ab124e4b07683261cba0748632ca5e886b620ce19591844000ae832865000aac5b8fb5501201ec63, 0x56e0cc480f20fa66c6e2d514636d592b420cc1977b1958c79c7d2b933c5716f2e5608ab511ab124e4b07683261cba0083d88724e4f59a6814110000b75560f631a9e9a6bd801a4095ca2230ac9048bfd8c06c5b42b00ea0b, 0x9572ed444ae48144a593530be4b15f8c018e120220009d55499d848000c601ec634ba112894b290a9d42200016eaec87911556b041ec6353c2b001af6416b24122ff6301b16d2569a6902574bc510074224611d041070b5d, 0x8a0013acc44d71cd492629ca3a40046353c00c122ff9a72ae5d9f3510121204b897218d35ce58e6a48740004c4c3135a729d218c00463964c8935ce58e6a482400058244555b1807b18d2ea9e0060917fa560b2bda69844, 0x57644555ac107abda31803048bfd8c2565921b16d28a9eca4e7bcf86463a24923715882c2ccd31d32e54425008a7623e07d3363703b89f1461ec6dab2568c197799d58c79d5c95c2fab7972b04446ac5f78ed2c2ba1b2988, 0x9a72c822a934d531a5ca8808a0025903d00734e3a2034952e630a8808a00164cc69acb6a88d0aa1943a87d100880001ec63118bdc2203d000b24018245fec60362da5ec0f67b4f79f011145293646115202cd090110000b7, 0x48144a594b19069d52748411800269c6353c1102428a09000231a9e9ed3de7c0450906427ccdd09000231a9e9ec00c2447352539545a6264535a5da931d280c240008c6a7a7b0034d6a5166cbb9ac3a549a40640120004f6, 0x2dc74ccc0f53baf21d482c1a040c83a0901a561c80c9000071cc907000029a7903000060648c9001449a2c831f00026993a8d6c8130a8268b23875800388518748003883ac740008fd1f54d8ac00000e699f35111ae57244, 0x1d0b10ab0b306c36d831e75cabbc2188e57a3b5740a133cab5ae940572c107d2b70773d8c38dc1d334c9d22f6253de7c1908d72ad210bc08800c122ff4ea3ae620f80729ae474731928e5282924cf22a3948f3e2478f33dc, 0x3ceaf57292c1daba064cb291c98582a504ba596453fc3ac81908bf58ba378758f8246ed48e1967d6324002a72b43e0002a72663ac002a554e3786f00016e43d55abb222b2960c6307aa782408c8c2925250ac02e27c5187b, 0x8c60f54f04811918524a4a1931ee3d2920900005b911582aed5583d8c6a782408c8c292a35cd34922b1414f66252ad210440060917fa2f27405c7409f1462cc3d8db06c10c74ac46ba3709db065de2391195628061c1dab7, 0x1b82849db065de88c998fa33d139568fe24ef00a00000327b8998005153194ed0e22e480004d38d6a20244639ed3de7c47b8e8641410c95273194ed0e22e3ac00003048bfe69cd94aca5145b46941395353054d32f864800, 0x8d6a207592009118c018245ff3652b3464c32f81ec6d4931849d4f69ef3e23f2995288727ccda936d24ad00051048236cd92753da7bcf898e5023f2949f33696b19928c00088aab21eb055da4951005c740b30f636c1b0e9, 0x45e4e8904d98da95924b468c29865f1462b46400b8e85045014a09f1462cc3d8db06c10c74ac491d1cc6e0a1276c197788e1a888cab03b474c14999e733caf534c4e5caab4768fe14a819743847fa5f88496080c3ac004d3, 0x4c2ab8a048b944518ad4c44e52851d24f8c4480004a29169ad8acf99b4568002ff91d2998ad4e5fc5180023769b298a00005921b12b2da9b2a2890000576b0487aab2222dc2446307b3da7bcf80060917fcd35931ad440eb, 0x21eb055da4a3e67603e99b1b836d5913320cc19778fa33cab493918780568000b757682d252883b01f4cd8dc0f636d5a133276c1a271e7446b78a30008c46f8f99d8280000758488c60f67b4f79f000c122ff9a6c5c90346, 0x476c1534cc791493c228009af36549946000480758488c60f67b4f79f000c122ff9a6b264932346e8ee5306c4acb6a6c94028c56a5624390690022cb92c21140026b0c71ce72a692c20001ecc44872e94e8459769d422800, 0x5672496607d3363703d8db5685ec9db0689c79d11ade1d60027b048526a2a4947446e8ed6c8c9000b256d044a14a768650e0900001ecf69ef3e0018245ff34e318481d64802299028c9594a3468e69001ca8b19328272a93, 0x1b0000e21422740017fa385b3282a731b5fc49800003048bfc22a385a00f669a0395ca2075c74274481a6ad993723aa71265fd1b4ad24195b2254f21c95690875800544a8e3e95a00122d0230d8fa480000b7576a212520b, 0x8e31854c13a000aac88abb582b427b26a61b3de7c1905a24e83bc7260f2740b8e813e28c5987b1b60d821ac460cbbc5d88e18c558c39e757acbd728ed32aba063000388318630001b036a7c8c618c0000c0da1b40015e0d8, 0x60a94120b0d9889d6558c6618c1e391429391ea72a4f4942563113a9fd4014c503a04318002ab222aed60c7262e05c7446d13e28c5987b1b60d821ac4530c19778bb11c5581d9e757ab9476ae832a41c6b93a91e8e4a1000, 0x2810c84500000c122ff9a6b267b03d08a8e0635095b432475a8a8e92491ba3b5b20f4002d028c9a949cae978a2120cad60b2254f461956908648000060917f845470b401ecf69ef3e269ac91923acc826a0732b944126, 0x5a2bdd7607d3363704f8a30f636d592b43f0c196345c3ce5f4b69fe5cb011ac98c32aba07580057643c88aab58292d68a43958a797baec0fa66c6e09f1b6ac9832ef33a3e95c99e608ab558918258b88648008c28714c8c6, 0x6351f5258c63e6a02388c95223ae5612611a1f00db163d2510ea96d5e63ac000b7576b293a2d008a8b16887d3363704f8a30f636d592b43eec196345c3ce5f4b69fe052b9602359318655741260002dd5da4b4e8b4022a2c, 0x5aa550479a22583b4b214556450c352f42f26256fc0029a861fd94a1c2f38a1000048bfea72fe4828e16824046f22c930005923ad6d048a123ac000b7556444122ff470b66a72fe4832256825591724a5124008a9967248e, 0x24d1923a2884f53924728b0e74266cada53d4b630cab4969093a47d2841f4cd8dc13e28c3d8db564ad1832ef33a79d5cae5608ac476ae832a609ae0eb00044560aca16eaae45a12536a79442db0f82cc0d953066a995f944, 0x6225a8002554bf2524aaa129a0023ea9e536111864a2524955284958d493ca50008e8b22322884a09ea514e418ca2d25cd98faa6ca100057644555ac10060917fa385a0b441eac89a6b256cd26a9d4a17f52c4832b6448eb, 0x16eaac88ad008ab2145cd729b2883d16a11a1f00db163d2510ea96d5e65a8002bb16e44555ac151735c39ad05a21f4cd8dc13e28c3d8db564ad1aeb065de675632b73ceae4be96d5cac11772b10863b45d8d55d0ce4ca8d1, 0x2d53918628e0f54388ba2c3181f4cd8dc13e28c3d8db564ad1aeb065de675632b73ceae4be96d5cac11772b10863b4980bb5d0655f9b11332344688005a23fd949990002dd5591108a2343e01b62c7a4a21d52dabccc6000, 0x2dab95822ee56210c8c8ed176ba0ca94a0e6354c132e1a20015591117751925a382851d1682d19c9259862a0a8295638d42532369525458c2e1a74ca150039c3ba3a6bc528002bb16e44555ac147050a3a2d08fa52a3124f, 0x60147966c96a2753a8a96a0080100054ba985a8000eb0060917fa385a00f669ac995ac15201421a2b68245092940015d8b7222aad608d1470509682d15906303e99b1b827c5187b1b6ac95a35d60cbbcceac656e79d5c97d, 0xf4a909913029a4c80012e056508a6800014d54a1000048bfd1c241008b416428b1a250a5e2401a2001640245fe8e120804516bfaa70075a03452030d9885013aa9e976344002384820106892061a940a6c6a49e344002fe, 0x1b827c5187b1b6ac95a13b60cbbcceac63ce3e95c99e2dab7972b0455a88d5891e8b63b4980233f0ba0ab99534c15886b6a0ac0015d0560ac000399826b66980030d60e81239199000b0154a5f9432565113229a00160aa1, 0x48201039afe600b442b07c16606ca983354c0d4a22d55a6550d135d350680df96d38a514a185a08cc19ba1663d8c2d169b0358186190560013a9bd9ec0000c42d05a0002dc87911556aed60a5e0f4a9168045510b443e99b, 0x16eaed680455109052f2589289a02b4ba2a81f4cd8dc0f636d5a13b3f0c1a2d9e7446b782b000222aad6525e0f806ca983354c5116a9543445b4a29430b4184b330b2a80005b911556aed652889569612f07a5a011564238, 0x582aed612d08e91a95030d474632380dc544455591f155a47897bc938a0016290f33c678002c1580b08122ff482bfaa72380085364a2a192a93d682d1925288cca725481e89824095815a3524b2326b0d8000014d30d6000, 0x32a714002c158134c7583d0060917f94a482bfaa72380085364a2a192a93d338d100eb41689b04a133ce2a40477310311220b0b50182b28e03713c1d80b0000cf2c1584b291da59286b195695c2fa479acb090b01600019e, 0x384dd02c00016e679602c15a0115689a25a8ab419ac60fa66cb68f913e28d6f2e54463b6012e82e8654d31ee0002dd5dac0582b4022aa05a28b14898c0fa66c6e09f1461ec6dab2568c19631e72fa5b572c041da6157435c, 0x780528002385a09057f0046009a986b078e4344002ab58a00c122ff470b441eac89a6b247594a482bf80254e0e601c6894d928a8533c9549e16274cdf8e4c352423a38b33d284a20ee7b9590a11b81ed6a83306a705699a8, 0x5bcb95820ed5d0654a54727f09e4ff92d1ff1894f2f7258a34224ab8c2a4d213106b20bc8e3b50fc639c28e515c21a0a0d1000af043086000679602c1576b08caab255ab45259198c2a794c9468e26acbf28c6b232499927, 0xf44c23d24b2326b09e00016eaeccf2c1580b2962aab22243e698585a00f4040394d4c48018245fe8e168ac81a32b65cc8b60b23a50288566b6644a7a6261f4cd8dc13e28c3d8db564d749dab460c67556ab758c79d5c987, 0x5c0006e07d0280b90e02e00071220a1c000aad64073564168508dc38a1ec198355a66fc401ec3dc00275552678714000181ac358002c1580b0868cd30b0b401e8080729a8018245fe8e168cb9916c1559c8e9409e89e2a4, 0x7106e8dd000b50c2ac630e6140019e5826896a2ad066b183e95c1f27e9adae530a6140010f33cb09602c192a97a4a2c8048bfd3d0d68f47b8d12d455a0cd6311e0fa66c6e15c30ec247c89f1467c406ae505c3b4d32e8, 0x66b183e99b30e3e4518db6dcb94c31825ce614002ab22297a4a2b2286168f70dc1ae1f0a22a630e62cb31ef5500005baab22297a4a2c80e6c48122ff416928c28a13dc3746b8b4288730f295c30ef50c28003d22d03e0b4, 0x660d59bad311e6a04941800e0000c8921240000c0cf19e0015e0991320015e0ca194000cf2ab582b296125e344675568335aa4783e8dc05ec240a1f101a8715400033cb06384954bd25164073048bfcc2c7a5506896a2ad, 0x3400b8002c1580b2955ac521e0f564003048bfe69ac95a2b411c0580109a81c8d127890586afe009312a73074ea189391225b201e4aa4f4bca4e3149495ca2255a9805d1c0c28670dcaa1590a13dc3719087b10e3284c8cf, 0x11c3c55400054a3c47880016ec48c280011c794b100033cb155b8b4606238470005940689e00054e588688002aa5e4678005941a8350004d49023f099000a2d494d912400160ac01da1b8002ca08c19c002bb60c160002c5, 0x560ac5252b37e4af50f0990002810f21e00067a13abd000b14d4ab3000554ae2b10002dd05ab000144859835066b4cdf87305c1603e1133444f03395356cb1c1c96230b1c11cc8f7d08c95444d6843d87b0005803d87b000, 0xa4c932a1528a874a93f276924afc00542a823d8004f69182b0000245fe0cd698b306a6b42cc63517448df9a20ce50ca9ab658e1f15306e124b6e6ca5d53d2414d89995c9403528819e9ea45461956b7d22a6f21a3447b0ac, 0x58455d8a8004bc8e64547048aa0631311000a452dc8f62000160ac0260c04002c538670c0007a0ef3a57c80011c77d7b0002aa5f5798005273d856546a243d96bd455e0002820f657f50d49a6a95cb5c0051257eafc00541, 0x536c05884ab7da76588c8f62a8c8802a81be451eb1ef2a05461bb18632264003163d4c64002ab78ac60002a72a2544003162a0540002bb556c798b19d5a8b556319c62c00155ab2142c858b00054a4508a00016e40080000, 0x7ab2003c635174256d34601134d3529360b2f1311500000917fd4e5fc98a31d121660d419ad337e1cc479a2564bd01708d2a6ad963ae30b050c3e1130b26b44caf04aabcd7b18c972a2067a7a3b11f97c8c66f4708e1ce9, 0x1da10e00ae880a354b01724e4c6247b1991d2258d17200043d2f0c13c2c6400018182304002904d12ad8c000916989394c4550001600078c6a6c1eac85173666b93268c00e69a5594d2552824f8d72b12027260a764002c9, 0x95c9c94748aa1cc708b9402800023a492674764002bb16eb01608078c6a6d5234607ab20018245ff34d64a8b26535e6ca2c3b32495424008a6323587d3363714427a13e28c3d8db6baad1832b758c79cbe96d5bcb9577223, 0x634fc907aa80007122cb1a00071229aa8000ae820040000ae81682d00001c3d0789411f0a847e2e45c8004a09448ecb900007a00cb94e492c501504749248dca000007a5ca720078c6a6d5234600734ceca7a8d69019d48b, 0x68c02003c63590b2545d095b45c95426a5265425e4a64c4c4e45972000445652c1580b15558b71423756a9a1564370469430f8a98c52e31da1180d30f0365103db2100e00c122ff5933a43b82d0811f90595c550fe4f5174, 0x88aa0000a0400800002a04605ca2f2000000650017200012421042000aac888b707ad180400700734d590a11b83743e01b3d2510b94739c92583d015550c48c3b1393a9ea35a0b398571ea0150001240a815000ac86e03d]
private def sub_c_0_2 : List Nat := [0x9131758fa63424590f831c11236a0804331e059f381600006044889000aad651a206666ccead50111ce724960f41dc214e94d40bd5447b93a8dc21000556b04cf2bb5a8ab4d10330fa3e56f19b1b66756aa7a4012b94d293, 0x16eb15652c907ab2003c639a600da3015084a2e84ada3440cccd89f146b515687d1f2b9476ae8304b786d8dc58c6756aab7010c493503930e5401794652729a474a0524a7a574bc0f51ca484095104ed11a6244e2ba55c8b, 0xf636d5a3063ceb9476ae83046219b0da0009ad33cbb0840023a4929be8dd50c9602c0000b0150f41de748150000581eac800f18e6980368c0542128b8fd2892023794c53582c944c499d484bb02a0015599e582b0087abb, 0x60917fcd3972c15444a618c84906a0d000aac88ac5594aeccf2495401f41b03306ab4cd135d3406fc2330646483613c2c3468340003d54139003c6300734d203188d6a20f8000576b01608730363546c07d3363704f8a3, 0x54139150a908e41086d1f030d22c0b000222aae69b463e0c165314407aa82722c841a618c30000f866c6d8a358659119186304b9cc30005762d15007c3363702187b1b67455a3063ce791f2a320002dc1eaa09c801e31ac8, 0x29a618000162813a41e803048bfc2126b5fd312a726992b25154842000059648078c650274a94a12b6801cd39172e582a8894d2251ba558e91f66ca7a524a7a47490956c713604200001e319409d2a500ab4607ab2001816, 0x3363716184355027c5187b1b6ac8769d56baba15a30633a620f419f608cd9ed0c310c32911a2e2c04e5b1431096691bb160000af0618c3000b016099b58627c518ed304ba1540009432412aa929b28c80049430c834004a6, 0x1b45102124008a5b635c748faa213d0c64931c106d4e5fc9891931c53236655a6c48b2252796054c1f41b2b81da234199a22861180d1792ccc3e01bfb41e058000b7222aad602c1576b14cf0da2885b4228b40e60917f87c, 0x8fd28945a4046f29906b0552098933cbb02c001a303d0060917f9409d2058024e492c9ac2124046f22c0b00000f34e35c744f4108000b721eaad5d911580b056501659201e319409d2a5284ada02ad181eac80060917fcd3, 0x3aa5e40016d4325e4bc8002ec76d113d82f2001539762ec002753752c0001678335a62cc1a85935a7b0a800059144a93528a54b240427700f34c5d4635174256d0992802640015002c5000034600f18c1eac800734c0b473, 0x3e4a2e56c635a258107b07988c364aa7543218a392a9550c2d391022d90011a0413de10400031082104002c1204408002c2612aa0002c05824890c800a081f0899e83189023220f0002385b9552f27a0000a02f25e400179, 0x92936573aa14b12558c0005cf325812779a6c1000509992b9c001552e05c00007c54c1b80da6218721982b9d2d8b0c001552da5b0002cf066b4c5983505c234a9ab658eb8d641bf0e67b09a9a36045402c07c54c1b9aeacd, 0x2814102085a92aa8506af04fc24a67841000b20398b306a0cd699bf2a0501812cf05c234a9ab658eb8cd11430f8a983701b3d82009a9c508298861ac395b2ddcea8b2e0c1245cb94b2c602080092d2996448b97e9412fa8b, 0x16eb15559114448b06e87b5aa66cd088d036c50a21df2fac99938003b65d9edb260002811122200098933b206420013ba7b968c8000514a2cc6c002c84eeb24562a14fa8366a27e586001640731660d419ad337e540561a2, 0x54cb20399bf132b3ca80414eeb26825175872555485a2cd250f627b346c6d90b299a893d9b16c31883d3430b8c85819b899000b2827b3700122e572914b318655c609549099b000a2ec6d815040f844ca9b273d0c6194800, 0xf806ca983354c5116a9a228a50c2915f3127e8c4800a2521a58a72670001648164fecd8004f69ef3e1525044eca2a5716059b44a4326b4e53e642cdb5529a2423290009d930cae2c0000199a228654d5b2c75a62cc1a87c, 0x4e52e25627c536a5a6c46c5151b8c4a4a33637230c6613e1ec6dab256845547a0b2f6c1956ac6788c0c1d95c2303b5fb28f000b14cf33b344c0d591a01b8c0c0010f5560cc4807d1b8b54f3ab45cacec00111556b156524a, 0x69e000471e269c000aa83b6980027bcf8692001455045b4b241ed090d81219db3c68c00145259a093159e000944a3d3fce96760005b99e576b09602c19444c1522f99253da7ba2f9f0ca41eb3650d3e66d93e67098645a04, 0x6a0b5c562934fc9aa57350001412494744888ed6cabf4ab2b9a80004c2b34598176981f089b4e066688a195356cb1c1a82e5a6a9a4305f362d3e422684eb23e42a700b459a513507cc644c88009d4de1a80004be97947ca1, 0x6967ec05c4f6a6781aa8003890f1a9800014d2da5800140831060008c52b121b500012aa302d06a0b2669cc54eeb2272cf64fa325a9b5452724a3a255476b646480060f2fdaa0004d49123a3530003254946219200168504, 0x94c93564cd4444c9ca98a12f61f4cd8dc3446756a2ad13e28c6dab758c3e5831762fab956f19f1da831743ef2b8d557e13484864cda3db32d02cfe476366ef83b1fc0010a6069fc3f800160ac257666c6db061b81f48c3c3, 0xf0db4004ffa02da40048e9fcd84000c9955181afa926a09f669d04604bc173c928e89551dacf94c959af800580b041592e54318e6c27d6a07f1af8003f8bc0fe00033caed62ac0582aac5ba2c8c724a3a255476929678ac, 0x8c0d7e72b0451718db8cd86be000878b755644672a775921cd162f09251d26fa55476b3c564a60b2db44ab4992b24d302549293506b22264e714a98c01685102197d3bec99b88009251d11db6154476681b694020ccc49a2, 0x314578c1af26ea0015599e582aed6124a2a6284bd8dc55a7fc8c3c36ea001af8c99551818228b8c71b93ba445932ba5fabf4c42b26227e6409a6494df6928ed3689591d3f9ba0004eab2134a8b92b18d54b20928c80000c9, 0x582aed11269494a843e99b1b827c5187b1b6ad0ff97b60cb19819e72ec3b56f2e84185ba28c0242e85c00111556b156524a0f806ca983354c5116a9a228a50c291832bebc9bb000556b29253750f6b54cd99d0f850c292a6, 0x30e571fc93a0002dd5dac058282d8919b1b827c3d8db568c196330330e57076bf86f00005babb580b052527d0564b950b756ec66c6e21713e28c3d8db5687fd64c672f6c196320b2b8c0e288ed43aba1f897742e0005bac0, 0x5822dd5dac24941f4cd8dc0f636d592b4266c19569e7230b79e1b4b4187ec05b556a6e00f03c13f6000851099b0e00002ba0921a1bd80016eaac88ac058292a38a3b9252293f2856248e89d466416de03e0b3036a98a20ed, 0x54e5a0b4000580b056111f4c040daa800222b0160ac5594aae4924a8c73d964b7b49b2991bc673f61f05981b2a60cd53035288b556988f3443b4db14556450c292d25e85783f2f273653c739517a0d4c002a729e53c0019e, 0x666882307c57006987aa61dab4e8222d605312574be2eca794e3807df01e5f9372962910424172e216094305c26da85ae7a1b438428007df00504380000b3904208000aad62abb16e3756a9a160c0d1aea2c45b2f916800, 0x8490a4da03c0002dc88aab58ab2a572229889284687c16606ca98333d2ae0a22d534476cbb1452861180d05289857d7917a2d0215c01370780f00000a6d64dc002c1580b2888aab58ac58cd835340234a9ad5036510a2ae3, 0x7800087abb58ab01608b78dc9125fcc40be27535a4a8e32b9a84635913da72c8e92ea8d510d94d8d4d112bf94c165aaa4d90a0f03e99b1b87ec4f8a30f636d5a35d60cb19819e733e5d876ade5f8ba10616e7e30089a218, 0x78a4a6cb504fb34c4283c0002163a4644fc2140024495cafd3f2cf9249591dca610a001602c121edd27282b25ca85644f613ad7c64caa8c118e374d84fa9112535095d2fe38a699889ad0b93a91d25c1e2a31b2b9da9b02, 0x2dd5dac05828ec9bd1208a8492b49892e981bb19b1b827c3d8db568c19633032da59076bfa3f600167ca64ac4dc003029b3425494cc9caafd3f4928e937d1da9694d23a7f25d12b255a48c90011825535f6e8b2272cf6, 0x1b6ac95a35d60cab5632b760679cb69641dab79b02e87f41500697e6d0f92028e21e4429a8854000a95538e21c4000188540a80005babb580b06890454248ee4c4974a2dd8cd8dc13e1ec6dab460cb198196d2c83b5fd208, 0x2dc88aca54292a38a92056a2d645045b68ec9bd121ec8495fd4495d33aa38454fb5225bd494d27ee502958c2822a505f0a81f0199e9570688e89d508c06a248540002dd5d99e580b049bd1208a8483e99b1b827c5187b, 0x55ab195bb0323061cb20ed786ffcfa26f3cc325eb8f11c40015dac216f151e31041920002a0aca874487b0540001523a4644fc1500003c192a2c4ea949caa8442a4a8e21524949a4fc95a5726a4e344a434844d2aa642854, 0xa2000188510a20025148b4d47ec002c89ed394714928e88ed1bb7591325c850e2000b2401a4d2140005b99e580b055dac24931c542b125469aa330245fe95a45ca062697d0923a0fa66c6e09f0f636d592b4266d7495306, 0x564ad09992a60cab5633033ce460c38ed5bcf0da5ae85d47d0271778a8da10b2071f05a1fa95e0000c42704e000aac88ac0582b15610b7624925bd87c16606c19aa606a511699a21da6d8de987286145b815e6966a1fc8fd, 0x8cc1443e99b1b85784f8a30f636d592b42669bdae92a60cab5633033ce67c8c1871dab797e3c3696ba1751f409c5dca0bff6d04d49b2070a2000e241b40e000cf2c0582b095d8b79ecc492fa496f61f4cd8dc13e28c3d8db, 0x5431c5354ae97ea1534c61958a70710005913da72c748dc9a9aa0540002dccf2c5580b055dac25b615164cd36f69dd644e513b3d95092e056a493ea7f9b2d42314ac99d2bd24a698e2389679374ac8e8fda3b8e8a1589461, 0x582b01612c94ee2753fce54fa0ac972a15913d82a24a8e238a4923b2bc91101c676eb25e4724d1b322534cac6a6b448cb4b1c4001602c121e15272ac89ec92871492476a863882b25cd525fa69958a364bc8e6a6364af000, 0xa7b4fa9fa085a11ba31aa125c0ad3ecd44fd2491dc8394c9102ccbf6aa9a642a1700142691540410820005202bcc3135a944ff2b5040004c4a2d3bcad2bc0002883c59334d3bce54fa389684b195f1b934a4497e3880010f, 0x494ac8a18520e03703e01b54c510c517f2be94570800014d69288000621c0380005ae2b13527e95c8b4002cd5a11b90bce54c530e5fa4442e00160ac0604b36892cf1594128a516a2f4628d51ba3b47e90d35a6f4e69dd3c, 0x59f29a5f4c40b2a7146c6191c94c81ae13446756a2ad1c00cd6a92b4d81f4cd8dc2f63e46d9235bcf050611689ef34558947143800019e582b002f9a25a8ab41987d3363e44f8a35ca3b4702e86c05b870000594aac88a9c, 0x5d0bca532bf9a8decbbb686a6000cf2c15806881999b13e28d6a2ad0fa3e5728ed5d0164b2b605e40027b302a0921e59d4a0d9526535481ed51ea2116000b00cf2c1576b0887b16222aad1da4a5431c41592e95d2fd5fa69, 0x66b55631790fa66cb69761643a47c89f146bc98320c5ca13ccf8ed696bf17440223003df8bd826864e1200f000710590b2000679602c14d291120a620bf18d3ecac51ab864b9a25a8ab419ac60fa66cb68f913e28d728ed, 0x25ca8525302476381222408ec459a9cad9129f407acf57f33a6a28da1257a4b80f0009366a00f01e0005b91155603d590a11b83743e01b3d2510bc80f000679558b7222aed652c5580b0960a2208a911251a233ab5156ab7, 0x5bcf115fa122c83b50611899cba2294774a8608583fd216e306a8433aa6243c000140b80c480054a42c85800544ac83c0dc3121e0004768e2d25510956c2d680029c52d185b0a7b12b1d9a4b53001545648e0000b016082b, 0x57e8ed6c878000679612c0582aec87aab2222dc288e242e115202449ca9281e4ad4ee38259d506009aa494df477225a9b5a4f71854648e5441e0d119d5a8ab55b8335aab189787d3363710097b2da3e44f8a31b645567ae5, 0x2f67f83e99b5a8ab47c8db5bd13d060510000f0288e242e8b64947401e1e0078001c4c0828ce50f12ba5fabf4c4b3c564c43e49fa494df476b66533206dad244a878001394288e242e9103c2625fd2cd802774d518e67c92, 0x5913944e86c51b3d93f87852f2392c2591c12a0078004d5228fda691c0002494744768de530780002dd652ab222a75162f08e89282887b5aa66cce87c03650c2907154c510c018a2be9443880055667960abb494a74a98a1, 0x4a944a6a0ac4fc600002c9a08bc07122d4fb44a6a0ac4fcb800000f0f03893ba4d9346000046900eb41168e200003c1e29d52ebc23850498d34cf9a7798f395468780000f007a9d0e341165ada98cb26698243e69dd7fcc7, 0xa08bc07122d59b448564864fc98a6a4e54fad4c0000f0f03893bb539cad4c002a10f003c1e27d4eeb204ecf64fe3812f25891f2b2672a34d29fa381fb95e991a98001c144a434854d23800000f300b2570504938bc07122d, 0xb05602c28e11f146ad18c492c8cb4b3ca0005baab22203c1e1806a729a892d759334e328784eeb227289d9eca853fb124d4382501fb5469a58e4be524a582a20b6f01f00d9e9570510f29cc30e571ea18000003da9ac9, 0x25c0ad700781c49dd3eac813b3d93f9e5546cea47c644be9f98946549a0917f9800002dd5dac0582b227b31254329a505126268495199b1b8cea38c8f13e1ec6dab40a8c196329260661cb24ac8c43b534a3c7ff22536b12, 0x8f8b45682408ee92c8c9805c000005348300000248310d61ac000aca874487b0e200003cc04e50f0b26822f045ab36895144c42b28b4c34fd45e573494dc256384fe0f0000c04e501e1e13b8e20f000160ac030003c1e2a1, 0x580b05612cf0b337e4a87a5484c08fa602ae55c0019e580aad60abb584b255faa9928b3d810789240f16ca384b07b98c4be34467556a414ce48819ad523d2cc6e12a3eef1989000582b01614ae9a933145ccf5121ac94286, 0x21e03e380789be1cd64c74a2eb815fc955532506b3121694528b2e0000aac888b757eb3d204825a2b657d9ee1766885a1440665e4218b400043c07c70078b255fc95553251460d66041e1894698f89ecabcab63099d89000, 0x5a2b641814358c689568472daadc199790fa66c6e0b21d23e44f8a322ab94e50ed452ba1891956b8d20005042e25ea00b12000a9cb8971000280e51ca000c8a61cbf4da9d242c84552bec0000f8e13f84aae09ecd2570000, 0x6b4000cf2bb580b045bad108aa8a82030286b18d12ad08e5b41987d3363707c89f14636c8aae55bc72876a1f452ba1891956b8d4c002c957eb3d7db4897d2fc31a6d966d200019e222aed602c116eafd112a2a0890022c82, 0x9beb814b4d9516a88ecd030e6b263a49201ed25918956d2d2257353a24bed7d8005564445b873480116413535b2d683e01b3d2ae0a21d52da625a9800576b0160ad10e666c6e09f1461ec6dab2568c19818ed5d0654c135c, 0x3d87b8002c0582c5954acf6a72982c91f38a4bc49b5f000af04989300067960ab255a7c48f12f6a6000cf2c18ea8de4ac935520c0a1ac6344ab42383323c4a86e12f690000cf2c1576b09592ad5444bc8abc925e0001e078, 0x5a24b8398dd2a6d6821a8d17635631328232ca0004bf4c49a6623480013526627d51733d7d80021e1e26fae054476564d048e924807afba8d511a40d63dd4487b2e00001cd67c956be3705983306ab4cd11bf3dd2982c9ad, 0x12a8f92fa536c31854a9e90002dc472c91c4b817d8788e803c1e2402f32086eb282a69f5ad1e951aa2e6c9e9000aac888b7592389702fb57e1e24900f8d32b5683545b290659a7461466c3e01b3d2ae0a21793d200160ac0, 0xa08388f4a2c4b2954bead994cb3e41469416571704d44faa252a4df3b1255432016931f04aaa26d2766819e90002dcaaa222ecfbd700002aab24710788e92481e2e0542bec4933a57ed20f4acda2898a8b4c3a2e9d1a4c84, 0x4ea489941436aefc0d12ad0a61991b033220c258307d336479819e702028e4a8ed7bcba07718234cfd87390b69414c000b72aa2396520b444b50ab0461ba76ce601a88aca0002594aab657d80016e5543c47492403c1e2c9, 0x674834bcb491bac8c4a953142559ad0436af3f85d8d50ca3659c90b000554cf2c2576b016088e16e1e24900f3d29de348076054254583ca08bee67abf5b297d679764452b4af0e25a0b4439c7441657120348988c366f862, 0x584b4525919358d84002ab2aa2dc472bf1c4c08a18a1060376384fe2f225584b4967200167c828ee8e186b186120005b88e556554879e901e9de348076054254583c0f124a822fb99eafd6786c2ec389682d10e71d150b48, 0x9bf248079e94ef1a403b02a12a2c1e5045f733d5fad94be5d9114ad1c4b4168c74344b515683308ed5df81100fa66dad12a04a1991b2ea1f228d728ed5d0608d30e721ab81133f661a92db0845507152271ed04a00160ac0, 0x34c39c6991021ad060087e156e51970ca04a0015396b220000299e901e9de348076054254583c0f124a822fb99eafd6786c5b32b4712d09bece4d102506691933b5a8e2835513499fc2541280033c5558b2c05822dd5d878, 0x5ca3b4caae80cc0005b95533caed602c158a43c2980f3d29de348076054254583c0f124a822fb99eafd6c9764452b4712d05a21cc85cdf04ace4d12d455a0cdab87d3361987c89f14636d050ff5cab79830ed33eba17e182, 0xaacaa8b711cafd6cad08e9248ae066142374bcb489bece4298005565545b88e01e7a53bc6900ec0a84a8b0781e2495045f733d5fad95a014c12866142374bcb489bece41280033cb01609a25a8ab41987d3363e44f8a3, 0xeb456850460438a84a8b95abee67a2257e5d96c8250a642e6f8ca344b51568330fa66dad0f913e28d728ed5d0608b59ed2f210c5d8d565c0940030d613189a4a9612b3f8f680016eb4105a407e2c34b5800286ce5940ca, 0x7b072ceb462216a70674ab19c0000c0ce19c0000e395216000474027f40409abd885464876000584aed651037900ac3982c9ca32800112588ae0ce07c63cc2076053000679602c12aa2dc470788e92480783c0e67a53bc69, 0x1baae0590531d254c5092a2acc184f8a35d4370219a255ad5d8199f1760982a8ed5f83297411e1d89a656a7d19c64c57c563fe7d23835c12f045513123466bd14c2f19c0005bd0444a2bd8932e15e00160ac06063b4f3bde, 0x222aed602c15a2374590532a6c184f8a3086c0c5d8d21dacb57417e0a60015e0d21a400088aab2aab15652c05822395d99e16e1e2492bf5b297d679764440f2822fb5a0b463a0259caa859d02b25cb227b00f6a85b4bc845, 0x33c096728ce5240f03c492a08bed682db9b214cbccbe60e76cbb2d10564b950ac88e803c3e99b1b82c84f8a30f6ac95a30660679ccf8ed5bcf797e2e839c5f9a59191ff1897027d1572dd96a640fc25c558003882d859000, 0x794117dad18e809672aa16740ad6400f19cb6d494d90a676c5587c16654c19aa606ab55699a23406f0d414528616d831671645e8c1c7052a945072e07a24247833f15600005364164000470b72aa4455dac5584b056010f, 0x56450c508460b6370c58dd0f611c5908d0f806cbc81a11e5a15335460ec3d7a0ed306a48a7c709b23654a0b6742299fdc004302ac002bc14c298002ab1ce545e80b600023955ac5594aecaa8b75801e2492bf5b297cbb222, 0x1dc3d2d61d8000aa8b75a12b82296d7f6904f94004e0a5255ccf5083a4000b7a093d90fa29624338002ab2aa239652c058243c5b83c0f124a822fb5a11d012ce5542ce81592e5913d84e80f57eb3d6ca384be2acac866, 0x556b145b88e2aab2887ad09254117dcae08a5b5814746753d9a48dd0f6b54239d53360d4ce9a128ab4c4798911a1f00dab22861180d2e35e8b3d6caa62cec3ca0a384be16c5914f3062da380d952a338748a6664e8476047, 0x15f128c78f12d70ada11ff1a6036383ff5443c4002ab11cb28509a231e3c5a13b00425ac000b74362bc5780011d411ea9cf3a0fa4ac80016e238aa8452da754c490b0002395599d3443dccd3be2120005ba125d4b6474800, 0xaaccf2c0582b45bd9531421f4cdad455a27c518f95ca3b57417732ad5cac80058067960aab16e554472d02da114670a1344190b8d042f4558a987d55a3e56f0e95ca3b4cd89f0cc3716882b25d3d885843176564ea1d3, 0x1b268e158d37fe329c79c815e0000e39a1940005bac033caacaaaca5821e24912a4be559688a101e199ab9530faab47cade1d2b947699b13eb42570452da0967292e5431d0e480e7bc3280811e9a9339fd1595249a65680e, 0x25c0ac558478e8cea822fb95c3c56c92a4beb3e7b0a1344190849712ac54c3eaad1f2b7874ae51da370cdad008a5b4070af086038002c5576678878ce3441905189f1b6c18cfafc0ccb4415aa19ec2ec57c563ff1c04baa2, 0xf0095644f69ca4b81e00f13aa84158ab08e284d1064212b42495045f72b8b684519c558a987d55a3e56f0e933627c51ae51daba23a33a1e2b649500e7af0e0a900e0002dccf155556b01608789240f0078255913944eaa1, 0x9a92cd3ea4196e038002bb58ab00cd8a313e1f46db0633ebf1688bb0fc10da01c91fef50788005782204400062cb056009f146ba0332d105a26ca935e65ea883f3402323fdfc0af000af04d89b0006785b955556b0160b16, 0xf12481e00f04ab227289d5424b8158ab08e558a987d142ab47cade1d266c4f8a35ca3b5740db60c67d7e066344b42822fb95c114b6ad18e8cea7b1710c8339ab90901c590a4acf26a2be1c4101a66bc4440e3f03c597865, 0x25ca844eac80f12480783c5a2b417d8ab95c5b4228472a6284ab07d3363715686613e28c6d8f95cab7876ae81d2039ae28d3ff3666727d99eb6cbf053216b652f92a8ac89602a694c92dc0700016eaed62aab33cb0160955, 0xd75ea3258c4fe146aa28e02ac0015516eb15602c19ed1d24120b2b9410bd1710a71a4cd8350f854c199c654c68876ab2286bd19414f9a82d93fbf90ca0005bd0443e8a5f7853000aacaa99e580b055d8b7a080967282b, 0x97f158bf2255c0088002ab62c2dc50ca626ebca5f8224587fa2d0220012ba6a2590d92983280016e55488abb21eb0160aab8e9208ae20ba093d8bd1710a61944f8b30f636c1b35d142c1848064606424768ab1ce34ddf053, 0x1560015599e582b00aaaca5762dca999b13e28cab07d142ab47cae51daba06d8dc01e03a410245fe09672c694fa1e23a15c4172491bb02a080ad50ac8078d71469ff9589a5324c3480195111766ae099bdcb39960892ca5f, 0x9cb1a53e8788e857105c9246ec084eac807808855cd40ca1b1bd97748013e533684be9d242022000aaccf2c15802dcaa88e62c078a999b13e28cab07d142ab47cae51daba06e4f64445d9f880b7bc75ced3e27c27fca943d, 0x297044c99b37bcc9411000556678aaac158054ccd89f1465583e8a155a3e5728ed5d0b34b74869869342cb559a921455a646b813c000b7556678aaac1580b28a999b13e28cab07d142ab47cae51daba00780e9040917f825, 0x2a42bc002ab33cb05600b72aab298b08e2a666c4f8a32ac1f450aad1f2b9476ae834403c07482048bfc12ce58d29f43c4742b882e492376040ac972a113ab201e02209e9009b0654445d855bf16aed701337b51b2b1324b3, 0x4172491bb020564b95089d5900f0110af6b82ae6a0656f65dd200d307413db40220002801d03a0002810d0d3000aaccf155582b005bb162a666c4f8a32ac1f450aad1f2b9476ae81b93d9469ff9589a5324c342c861fac55, 0x55a36c7cb065bc088f514912607c9533194cd8c1d0ae49aa3628cd48c4734bb3de86a75c110000322681d00016eaaccf155582b016515333627c519560fa285568f95ca3b5742de01e03a410245fe09672c694fa1e23a15c, 0x1e03a410245fe09672c694fa1e23a49246ec0815aa1044b54ce945286ca26a06c94c97c2d967164088000b755667960b1621eaecaa88e01e03a410245fe09672c694fa1e23a15c4172491b82b542b201e1531425583e99b, 0x74ca0594d42ce1b25300e0002810a83a0002dd651115565555d99e580b081c482048bfcae20b46f1a59d0b30f636c1b0a12acc19569e75bc71d7510394c8f92924d8c33514a8ab8f8bc41b0001400e01c000556b1565155, 0x872ace61dc7bc0e80037b06c31d99838000af0660360012c643269044001602c1594aad5dac52aa1e23a49204b39550b3a0564b84eac801e0f18100e9051a4122374fabfc298220700d8cd8352a60ccd02d5344c18a2943, 0x32813c002c1580aecaa88e01d34d64b7b3361ec6e2b456403c3c4748ca5706db0660627c518ed5d05ddab87d3cf2481e237048bfd26ca64b209672a7d044902572a16740ac9709d4fe7954acc497c135494bf2dcda01c26c, 0x568d749530633aab5819e733e3b57e2e82eed5c2590323a4781d26997eb6d494c78c53640584e7bc13cbf36726c384883bc0a6658420b871c0e80001c74014c002c233cb15819415644d4b1b6726c38503b523ee915bfc61, 0x2a60cd6a9a228a50c2d8b22ce1380015521eaeccf2c5580b0960aab11c1e23a00f01d19412ce59a69f6492375920917fa4d0449025325f07896550b3a0564b84ea7f3caa546caa22b8ded644f60fa66c6e09f1461ec6dab2, 0x1e1e24947404ab227289d9eca849702b67403964cd38ca9fd3e82446e570f2aff1b29365303a11a1f05981b2a60cc272a657023cd10ed56450c2301a5e859d8794f16ce845c0a67370016884065e038002ab58ab28aaa5f, 0x5613c07ca251e9fe74865000444aa87c5701381e16408013c000b711c848e8bd608000167ca649a0f0002c867693407aff59f29d5016aa249524bacb51458232c674740940024d94f2613000f000555652c15804448783c, 0x2aa444470b758aaad6099e5800393b8b359005c12b1d07897d501535aa7051787c5707881d865066b4c1a9b654c688a18ea8c11c12c8309d31c93f8788cab323f1a8232eddda1241080013b16095d211340780009dd642a1, 0x4be9ed1787c5707881d8654748ee3903027c9fe3f2d01352a8578ab2c0a4466000556b14aa80e5a0984199a228654d6a9450f8a9a554c5156a29484bf48299e620622dec2c578008c32ad210ab0008ed1d2584b31b44d000, 0x8daa703817f8c32ac452df178918a64bf25865d870f325110e0a89828ecb44c0000322604c00057954a752ba114ab0db0686e02280024961b1865fa901a60008888e16eb28aa80e4ee2cd6401704a0ccd114363a0f0b385b, 0xf8ae0f103b0ca0ccd11434f6c741e25f0b659c4223b1992401813e4ff1f9682611312a8578ab2c0a444200055655562ac2580b055d90f62c2cc1a8335a66a11da7b36cdecd008d2a6b54a2ae334450d5908f0f8a992c8d3, 0x6f6cf89207c54c688a18ea8e0edcad30d97eb6cdc88a114001600b71e03787ebd317800059817066688a18af8e1208182cc9d31f93f8af0008ec4c47e5482bc004908e48e84c0002222385baca2aa0393b8b359005c12a2f, 0x5af14489ea28ee198d0cb1bccb1fa97405a001672051bc0015e0cb19600160ac0556555629115940ccd104611a1f15c01a61e2cc1a9a02a6b54a2ae354c3b56981b27e222003a114c330002c158067859835066b4cd41b6, 0x59455447316556444199a201c9dd6422f0f8ae0f103b16605c1288409e1d432cf65a60d4db37b08c2340d30f34054d6a9455c6c18a1b5d4be59e4c48f49acf057ad0350984b02d25982f045098060a911a13e89a3dc66341, 0xbf214912755cc13c0009916605d67b469ecd24199a2286646572765920f53bb3b69a0b56883b4ff1f96623b8ca0b4002d627c0c01d8002222dc471550f8ae05980e4eeb21179e207605c1282d0785902002d000aed628b7, 0xccd11430f844c57840178000aa96715e0005ba2f11400282160514210000b313205d67b4605a13d664644ecb241ea4d05a00160ac05844298106c47120965a8a4ec5826a4cc8c92b966d124ac91231cc34a8a2435928, 0x1e2001611031d4000aa987178002894928e842d2823795cb2d2a899000b016092e0ca0004c82da2421032ac905a0004c82da242101e88a0f844da734c1782cc0ba770cacec66065000b2526aff9325a92a46747e8ea410cc, 0x561955082d01c2f0c2a6a1fa3812fa5091f2b97829a0883f40003334450c3e2a60dcd7459aa90b4598754002043f40002d4ee2753fce50561955080e066688a187c54c1b8898b31322f18998501e3812f05a2cc3aa00100, 0x9251d0ecb4f0b62bd2804e4765a0c194f8e02d86cba1126200534000ec40881bfb3ea9a6074b821269d01b0b5a4cdc1100058a6c884800556f408180016e8608100016e1d83b00062c24c4980021e3646c80059416c2d800, 0x58e0ccd12776f69fe72aa10ca0ad3e9d9164796671712f4a014a8705be1c0004f605a038199a20ce2343e113278c3c47ab25e850ca9ab658ea98372d31660d40dac907a9ddbd9b69ca275508650569f53f8f159e934110fd, 0x8e01c00002d9251d11d80e4a00ccd114315e16d2fcf6692c8c11302a0854d5b2c7a1342a8650e4b21c267adb528a2e72aa10ca0ad491d916411e671712f51f1438695bea542380001cc0a84d0aa1943a7b349647410a9ab6, 0xca0ad3c9d91651c0a797a1b22d87eccc99e2f54a0bd0000ccd14d40d21f1531432f01b80dccc99e9596dba117a2fd9a8bd000af05f8bf00043c5e8bd0000b4071d8904b411c18c60ac1c7e8009251d11dce59be254184fe]
private def sub_c_0_3 : List Nat := [0x1fa00160ac0585216619224ea189730fd000b3d2b28b90d395348bd0013d9a482d01c0ccd114392494023cd40e09f45e8470000b4074924a011e6a2878e88ec199a22862bc2da5f9ecd2591822a0823d592f42a6ad963aa1, 0xb40707c22608823d12132b5c11000044c0a824f605a039678474fcbc116cae59ab429ab1ba6f4629cd1aa7746e9e51da7b47e9f521a7e8226a4cc50e93e428bd8c685d3e8fd9209b94347c08e001602c1a241ac940fd, 0x1660d43e11305a038112c80e66fc23c92132940209504eeb0e6a49549e088000b306a0cd698225906fc3982d01c11c560412a09dd61ac992a9f927cd408e000112c805b4496bac90103c58994000f18d459465249764e047, 0x34450c3e2a64703c6494744771e54f8743061388180059e11c4334609eb313b4641e20016483d49a2180002259ec30199a25a6b224b4e40b20b54f8749285402088638a11c0010f182104004952aeaa55049405a00019ad3, 0xa08be4199a20ce2343e113278c3c47ab25e8a98a98b31cc53cb40b666424c5312225c4fca2b122440005ba1628a0005ba1b27e0005ba2525c000e2457244001608e61cc000199a22861f15329f0e860c27109000b3c11033, 0x2a6ad963ae354c1b9ae9d91b24882703e7fc378533321ce5449710d6824fc7841a890514a39497ba0c00008e3ae5240008e3ba51c0031628e514002c01e03c0002c05824649f80054e5cc970000620f81f000618d2591b36, 0x8f26a0d106711a1f08993c61ea983701b7fc378532bd73e21c5300058a21c43800066688a18222072763a23b2131c0180b306ab4e3c9a85a0b4567b0c15811da4b2366d410e10af0b6be43388d0f844c9e30f11eac97a02e, 0x34450c8183068c646572765920f59b33b9f20ec1800008e40da782259ec317c8ac06623cd12b25e82cc1a82e0b050ca9ab658ed743e2a693b1d02d8af4764263cc705a00c1188a61cc53c910b61b27bc180001660d419ad3, 0x9ef3e0380000440ccd11430f844c5783b9c8a802004709c16c0015530811c002ca0ea1000008a69cd302003b000088199a2286b3c5630c08ed241807068c3c4c8cae4ecb241eb366773e41d8300002b023b49044b3d86033, 0x8466107695c43cfdc5780016eaad5dac0582b14cf20b494deca98a10fa66cd12d455a27c518db56eb187cb062b8b956f19f1da2997e2e87ec5dc9eb5785012cc71a31cadf4578001408c0530005fcc013ba4d6189fe7c804, 0xa394868ed1f16c000122ff0e0a813bc9150ca917cc6e480ce857c8b0c62d8000b758ab295591133cb0160cac5411c647a7748092905cb89151b13d31c4bca354b0af1ba1ed6a8343360d4ce9a95a61f00d9b628611953144, 0x288bd0c51841da5b46f1511bee7dce8c30ea00162b165563756a9a10f666c4687c54c674a198a5c65206fbca1be0000536f1bc001642c902c9de4b512a274568cc91548cda73a869c91e0122ff0e02d94dcd998f4968d523, 0x580b21648164ef245524e45411c647b369cea189849616c92e33c620484994daff0e09065fa659128e43ac6a2b29e83a80021eb2955911580b055048f4cb2252f8c1a252457c8dd0f6b541a19b33a23c3e01b56450c3aaa6, 0x536e7e560c30c6e7420800580b05682c84ef2464b4e45f2a9098286a4d4a2950b66c319c121265ff1d038075482a3a554c54ca956458b6000b4293528a542da3a1d924c9e2330e316c0015027a8e292e3546724c2d8002c1, 0x95c104000229220c28905b08221147b369d2104000300b608a48af9a2549a9403311e689592f428654d5b2c70f8a983701b591392952a008011d6480866c05a74c9f0eaa195230116c0114747191e3791c8412a2442360df, 0x1ca001648335a62cc1a8ba8f0decdb2d1350b486f8005922181eaff93f29cb527f4a91ce33a3f1860028b884182002894928e826485a37476b2e32a5557f2b84c8000614481107c2261064ec7413242d1ba3b5971952aabf, 0x98b438208000440ccd11430f8a98371131660c289526a274a28a84113216c60ac9187390238df048bfd1c24d0d8394214d35b4ac1588e64f4fde570f05e6bd9e9030000281140f0000238e60e60013929500301090135042, 0xa249042f9b19a72400437b36c9905e16230b2a84ca8d8dc5196d9bc6fc138002b0562399ea099000b252686c9a6b693d2f095c16c0003334450c110300f844c744e408e1015015356cb1d5325e0b45985905a000bc147117, 0x601f0898e809d4107127e5e02f0b11858c88b44cd12004138000300f844c7404e0b40213504e0014480285a0000c01107c2263a2720411be0917fb0c592168199a228611d5004009cb4c598350b72ba4549600922d3d272, 0x480217f8bc2c46144cc7b47125a4eb130440003e1130440c0592c9066b4c598359ecd241e9906f66d93fc73618b44d42ff5a409072800a083893f2f0178588c2cae8c88b44cacda24b4001473904d25221909869ac59000, 0x2062009ab9f7fc2b4180005782b45680033d0b8818005941e43c80050a9c2558f1000b016092c1e0001629bd1ca001500158c734c6f27a5332b8222f009c000112d9470c4c0248b4820c00007c2260881804e1643946f85a, 0xb4020c28bc2c4265352c8592088199a20ce2349e30f1660d41715356cb1d71858286a983735d5a606e7230c0611ec2daa008011c20ca600813a5746e626decdb2db91617cd8b7e3766f0729461e0afa450f191e3790a079, 0x5900c05d0df4ee0c00005a0106143e1132c42f1352c859208819ad31660d4120995fe0c13b87337e01e31cd38d611d45839a9cc4ca348e5fca493d26293922d2e8300000cd698b306ab3e5305935a7b023800048bfc3e113, 0x22605e820e24fcbc05e16230a8b657464a24b42418999049100b8000440cd698b306ab24184f669205c1e9906f66d81e27f626139864735feb44d416a5a405c002c907a0f2894f66926413fa7701d2681c886940138002c9, 0x3441a94400a1bc00005358014000aa95f15a001650520a4000aa9760f2000112d994cb3c2384f8f016c000e2a080cd698b306a0c1645460e66fea2047a243d823800a089d94546495c581665125a120e412440600001107c, 0x49ab2682517a7040d39a4490896c84cae514a4d2e4922120027bcf84fc9d991c922c29725f90900144a9ad375934e28a516a2f20d1d8fd9a89f93b492206000199a228654d5b2c70f8a99439780d2028728002a6ad963833, 0x64e1e49306a5100280100002f1d1678220666880730c4d72fc9bcd9992b849300004520c0bc744880ccd114315a928292cf605298362d9a09352570711cab9c9bc634a8a248492200092a30acda24b428a53590ab3e8b537, 0x692c8c931c222d2a6621374e6180b7c6397f2d139252508c2cfd06a290008002c058239ca8b4383c47ca400062c52035000044b66412cf605298360e2a0805c199a228654d5b2c759b20c01349060c8e3a0524942b522122, 0xd6a18054df25c5c4fd35b0e80fa473f71b2291978020013326487105c0003c8333440896cc820a4928a18ad1bc0083e1133d054e8232759ec0a5306c5a62cc1a9ad0b23880b88f564bd01708d56cb1d71aa601cc323c2f9, 0x2a6ad96387c54c5e034a873b12b907c834e8028b82e40140016506101400167b02045298362d91c54100b83334419c4687c2264f1879432a6ad963aa60dcd7459c820b71d0010524942b66a0e501cc323c2f905c4de31a89, 0x5b34100b80e8d2c323ca54512a18ec4df95c83e41c854c80b800002562ac167b02045298364d45b34103e2a60dc0ccd10b30a4928910e541e0ba5713707cbcdfa02e0002dd1603e000b3d8102294c1b26a002a080ccd1143, 0xb3d8102294c1b16c8179a802a3a4648d71f818254512a1a4982d942a81472799291825525c15602800002045299678170666880502e08e0c1865179260b58daa008083dbb4ae8c0a380500005cb3d8102294c1b26a002, 0x4aa028000170f844e82002a2544d5fd1518324885a5595c0080007c2260080502e0f2100182b0562399e880200054e8200a64eb3d8102294c1b16c8178e91fa3703026f24c16cd94f4a3664830000238ed8400002dd1102e, 0xc73a65c2860b60002380259205d65ada0494257fd4e0901b17f4d304b3159d95e51d39029000004b243e1130609541dacb5b4b20125095ff538242fe98a579474e408e000aa964060002890170f844e494742168de572cb, 0xa240282dcae8c8985202c817437d3b80a00002a89513a2a0096487c22611c2928a07cbcd7b18c5900228cd1aa394742d8ba1be9dc2d80000405c1107c2260917fd1e0b63ae35ab0562399e905b0000096481749b28a45b36, 0x8e81800000a004b240b82259f2996c83c0d8218854639a6b6a499375109e8211d89253654f25d8c32551f29f92816c000025920883e113014b3e532d90781b04310a8d6b682d2b0562399204ae07cbcd7b3d2014000012c9, 0x14009648179ecd241e8600c31d191a7f9c00393ba889cb1993ea4a8cf209258600000081e85ba24b240b8224c21859d8861869dc12c9755c1840005b0f844c1803b0c20000103d0b6b240b87c2260917fa4d6760c11b83b, 0x14009648170443ac0b0ba8c734c122885fe1b12b2da9b2a792ec610c210a3f4e45368c830800066688a180a00534c678ba04405c75ac80b619c3e2a60dcb4ca9ab61660d51bab0562acd254927e49e90f4e457a6fc30800, 0x5564456022c0be3743dad506866c1a99d3426dd6988d0366c42301a60cc50a20673be5f6258691e6d100d00016e410790e17b21a4000a044819c0005b004b240bac80c29dc6f8245fe935863369d21d64947446e1840005b, 0xfa66d6a2ad13e28c6dac61f2c18beae51daba0bb96e6d8049f61dc08631c1b22e0240023f47d4e40d00006059000964a771be0917f87049b391bd8610b7448050172a68dd20492916a382927a0347600d80016eb15652bb, 0x49a1c1862f966d3a5430b654806e3a04751c1493d2a08c12a8c6471492d42458345360480d000958b213bce45411c647a418f02be3728e8d89263527a9549952148a4b52ac094d80240015599e576b0160cac6f6068a98a1, 0x660d56982202e0096480a0b6181640610343ac0b0ba8c734c122885fe164d686c5b4954ec4920851fa7248e5f2318399bf6f4708e1ce9620a6d40cab959189228020001803085ba24008042c8014b240ba771bf390122ff, 0xc20000507b0c0000010dc0b60002c046068ba0230000a41b82c000034c0c290000440d0232fc08e000050a308c0000509f0680000d01b044088002c533e088000020fa06c000170b00680000a1b605c00002336028000b3, 0x1ce62274aa40dd2555487162a1d0002c123c1c4002c02641b8000670d41a80019e55a1a80008407a01800005a092a002800a254528b535a6e0168bd384eca4e3a00500144802806514a4e3a00500016d5906700016c302b4, 0xe63181f2f36c439cc41109d2a903729b6212ac47b113fc0a58a9000e2452453fd4e6291b534a09a290002c0218290002ca0520a4002bb8ba23c0007c0c2b784680003406cf387c0001182906a158be5644939c860839b62, 0xe86090087357e291b12c92d87c0c417c0d93a56d2a40dc2b6478436323545200011c2dd770ad000234010460a405c3006a0b00d0050610cebe4122ff47118c2c9654f44ed4422357f5396483d5fc1b1640089c8b68c1201, 0x94d25906873304a855035c92a8e927c6a00a0023a2884f4014034e415e0595fca641a94148cab4d099e4580500000a3a27a00a01a722c8048bfd1c47e148941008af000118290020b0be4122ff47118c2c9654f4019644e4, 0x6c0a3a0af9051ae31c7e8f0a213d28b18d24e84a39995251480ba000148230610ceb3d642d14701996cc9641a1ccc12a1540d723bc954742bc0005208c18433c74048bfc02c6b5a2b411c0070cc01a820e259151aa20f6, 0x5771706f00016e1146e8008e801669d045153924987441a9f148cab4d099e5bc8b156966300cf000118292cf2ca1651c0748fc1d0002cf59134d812e799aa2d2b49618c0023a00559600d455461c55105d5121ec014002c8, 0xa08a2a8b8cfa24c6c028000c0008350170b00d02d8059a638a3a50451551aa22c85e60f87b0c651ca74ff4e49261d067a5930c83635ca2542d68904951305b06ea680e27c52c2a460237a028df3ec33c002c2576f246f800, 0x516a4284cca1d600167c7400b190678de54125154c9551b36472c9647095a318de00125154c9559eb210689247118c728000051d002c6419eb22724930e883550c954b136636a8b47518dad0de0000f53b0cf0011d002cd3, 0x8a3b4004d457f25a5314d41ab4079caa8c0904558459251d11d8ed0002dccf2c0576b0960abf94c88981291630115341543363704f87b1b6ac95a1f13f0c1956ac6606478bb16d1daf1a0112108a00259cb496a9cc79800, 0x1f2012622bf264902534958e89602b4cd00800160ac0584905682d14e4a903d1309889023524b2326b07c800582b00122ff4701e9521306c31894dd045a02da6a2bf94d2590694d2649ee4aa581da942492043609a25ecab, 0x734c0b0428c71f8124e4516bfe6ca01536975284a100a0000147400b19067ac8604afc6f0c65109e85d4e49261d072a5054328a4aa4f1d718dad004130158002c15800917fa380f4a90983618c4a6e822d01db2b539241, 0x361f03081a004160018245fe1080426a17934d4403900f18d644e491d1c039982124a2ca0250130db8a31650289754f3ee91527230cab4de8e6479e4086354601e10280028931b0b545c210000051d002c6419eb202b007, 0x4d46145e0078d734d440398c6b200a27a8f61ccc10925171e8a34bc53c98a30cab4931f14dc099201591e25d63e054a04899172993183091ed882d04b0f46989a015000679bb87a000b144485a00043c5705600019c23052, 0x4323a25585a0863503d3340b40018b0940f4001612bb798168002c124e0540000502b3d81ed044fcbc23200500001421015a088b57801500001564cd302abc16d048a120540003411a1603385208e118018245fe10802808, 0x59b44a9aadb59ec6e9bd18a7346a9dd1ba794769ed1fa7d4869fa089a93312b17e5292198605f2dc168070e808634863b340b4000290460b61a8012cda24b3d2b4862dc17e7b349320a51861372fc4194381549f2145ea75, 0x4762b8004cca12250004cf0b40f5815049ec01566d125a14d567b1ba6f4629cd1aa7746e9e51da7b47e9f521a7e8226a4cc4ac4de4334f9089d642a4f8d28ee5128f5293a44480008c1480103d6054127b3493209f916ccf, 0xb2ba6788900c5b101c926462514a4e051603a72aa1524766672874f22b842a958c32ad23806000148230610ce5f96dd049ec2e842a3b6d44de4b8f64ad51244d470bf522a554910a00030867904b443335917400247470, 0x1da51cfa2dc04e001612bb79a3b4001c48883940031604e09c002c26a4378002ca022044002ca0aa154002ca04c098004cd5ce2245e800924a509bce04a00384480059ea21284a65b21b231cca26e2140005a07ac0a7b349, 0x12e25c000670c01182907c0c21a82d80200c33c2d2a29be3641eabf59f3d9a4b239241e68200511318e56ad15a08e0332d9482d3d1d92a4a00e9abce004c1557c9884e0cbc5d8430227a1ef4c43921890caa823a378138e5, 0x4945ed060de422395ff8270002dd148e5000aee278de0001482306008e19c0d85b0f8184014f6692168030cf6460ea701885f20f55facf9241e402a3b2551a568a380ccd5d978bb0fc10c4b8110260a1ef2dc39204c0019e, 0x9c06217c8bd00a09d520ae9bea366c8898c6b44332d96bc8ec138000b6008230520c02340b80a0b00d0030cf0b4a8a6f8d907aafd67cf6692c8d8150400a09e6cd093e4a3491cca5100ea701884d72b409ca65b25952ec69, 0x310be631cad5a2b40332d94d68edaf09c65e2ec219e89889ca6fa9f026428000170c02347c89c200270002bb3944000010f032270000191380640010f1603e4000020a4118338619ecd242d00619ec8c1eb0257f2484283a, 0x4f2996c9654bb1a52517b418379088e57fe09c0000200a168030cf92409d9d10a07ac095f8850753827b349646a526ca9b9bea7c5701313809c0005208c19c308020b401867c9200a09d9d4f6692c8c1eb0257e2141d4e0, 0x5a2b40334d95f2621af08952a27256b3a65e9ad460bb02610e6f9e84e5310030005b318c9ba9e9b2214000020b61182906011a05c050580680f4032bf59f3d9a485a19ec8e49302a080144283a17b380c410a52936491a9b, 0x6046ae56a410b53525b24f2d8a1c6ecb44ea9d202bfa3c04d5f5c2a10a2140008e3242140050aa1816800509a1743413800068d740980008c148338610040f67b34900a168030cf57f2499182710a8ed284600751a54e4e0, 0x9044180a9ab53cac1589be6b207805b247a42f4080cf10a0016508e5f433c0008e3262f40031603c0780008d0ce1600d01b08e1183087c0440d009ad100ca741ed045e6bc14549200a8ec333595a1182872505d49556783e, 0x4f32a888850a2bee34d0fa20428004c9a1c2140003da080197828a92495567b0253a216532d90d918c9bcc904f438360000b61a83086700406c3001300ca741ed045e0a2a492f307cc0802a3b8c0942870270b42166a463, 0x4ab3d9a4b235e60f9810058c64dc44a943568ee700ba8c0a2d582b1a1d395ac85a52407a6a1be20c05405b247a42f4080cf0200008503da080197828a9249557da598c64dc860000c01b01ed0400cbc14549207cc0802d09, 0xa4c8de9449da5534c0b27a0832b8080000c219c0283da08c08032f0514bce492550d8428860105a21996ca3b8c0d652850e35616a56cd4482a1e5b4b48c291c030000c219c2d86a00406c300132184281ed0400cbc145492, 0x480d68cca3b020002314ac4902e80050445abc03600000c10964007a08c0871546a883d9678c65b28e2874960b4a2e56a4107a8357822d07a00150a6792b2d127a889a80f400006084b2002c635173923c024480bfd2b496, 0xa01e823021c41b2a35093e409ea224110a3d967ad947125906aa192a9626cccb07cbed2785191724a5bb5a4ca01c0000200c1096400502001c1ed041c551aa20f659eb651c4965172b43620d5432552c0ba49e0e857aa0, 0x3e41b16423b9243192c4b792a98946ce418c0003505b00f18c084d953c01802a4418c429399f71da318002c1242428002c898922a5f2a9928a82722629172fd2e8c6000b04958ba0001801f05107a00030002020018212c8, 0x18c01c02a4a07b18446288604250460000ce6748600008c148239411da00003c63020018210059a71a6820e2a8d5107b03d9b231a49ca651a9764a8c600016c3501000a01e34cd3a080f66c8ba246018210e2a8d5107b302, 0x2292292ec8b02c9880a49d4f42500005808c0d01101308e3b43380a048bfc0280608490158ab04ea9cd22c8b7e21649cc2434868db31130464500019e6f244c000078c601a49ca651a9764a894000b0960832064000084d6, 0x48091d4f4688ccb44f9c675d81f58409f1462786da35224c197790e5722857e0fc33a3ed6c2af2323e8962e213c000468600b61a8080078c6a786300500c108464824812b9444caa12c089d83202b2ae30a23978b204a237, 0x6423e848156042504f25842046a4527548b22df89650b24e6121a4346285b30fa0463ec3d0fc0fecc19211c180df8218110220018b1eb1f80018b14b1f600155bb81f40004718d142000501c49a69412ccae8c933e6cadb, 0xa88044002f09432412aa5951b24c3f80000f18d4f08c536a5a3e0230001802d81711a1a82c05204411c7690c0141181a01300401e31a9e119208122ff00a01821240562ac0084d65ee2e8918c69792b911a8827718655cca, 0xa41183086702e01c0281002335e6c83d9040917f9be00c109202b15607f94e83e5e03196425949f24a5628e9c81ccc135c03c37922cbb95618d444b904600003c630200182129e9ad51808af00461fd2ea5894c0587b0e2, 0x59008c3f88c92729954c9451ca7c4782d9c11f0f702300043c6b08f00004008cd79b2bc00307f926aa5474949bea7c4600000401c0281002335e6c83d9040917faf000c1096452646f4a24952a51c05a722010fe00030002, 0x95618d444b90220003001700408c0280608401c080119af3641ec82480ac0ff29d07cbc06307f9272554727953f24a564943b28fa308de510a000f4b98f8bc4464e90fe00134a728e6230000050200466bcd907abc003806, 0x7a41fc0005208c164b29820e63006ab3107a000088109a6b9d810230001800105208c1843381700e04003042590014630119b335d7803e53a7f81ec82048ac158a4037cbfc1187f4b324a4528e9c81ccc135c03c37922cbb, 0xa401c0307f8f00917f8940863002c96500a1092047346f53a490a45fd2e42f96e18ecc04a00000aac5580100233557983e5ec399e9094000008080119aabcc1f0065900158250e04ec0801816048ac158aff07a10d7b0e6, 0x48bfc0280608490158ab09aa01e31ac813d3665e4ae53c975442508c3286454ab9249294da454f51c1862813042480ebf644e0740000500c1080387f8f090239ce41280b54fc944c097e50c8a924290464b913c00001046, 0x9762900001d02004411d0e04ec080b00500c10801a4000f18e6ccae53c975444614f52491ba3e92b2514f89e0000080e81002208e87027604058018245fe019644e44020740005208c1601a00a02004411d0e04ec080b003, 0x1291cc16a9f9289805223e9252864527a1192e40b00002004411d0e04ec080b0078c62784a00603a1fe3982d53f2512da7900a10801a401491865c28814800008011a1c09d81003048bfc02806084901644615112e431a75, 0x9292994fa5d92a00c0000200f18c0304202004411d0e04ec080401628ca7802803481355784ae5112ae308394951f14db7848a0513d4bc5912292ec8b93a9880e80000a0182101002208e8702760400d2000702c0744f07f, 0x674a7e4aa374aab2c030004831ee39a6b13b3e402aa467539da4ce48f0a7d1bc9500a00001ce99d1279a4a4d084b24360050000140304202001e318119aa08e8702760400c0424002cbc0a34ae53ca200a46103a8dd2823e, 0xa01a4829f00ece9420104711e11bc9447d1852e25b97e01800003084bfd67c9e2d54d13facb8df4d964d3aa72040000038e91ec362385932793f80700000e724c400aa19524ac5372fc034748f6bc11c2cb5fe5a803000, 0x5c4074004fe9bc05800003988014210069c0c323986c5feb3d6496a6f6b2d2acbe97ea78782f702092e339f302205003000584c380a000582b009401100000c7829e5a318403a8927f19c08000584be003800007390214c4, 0x536a7813c9010a48d46c794945ed060de1ca845ff87f0014115fa5595c08c0008d0b00d001ce06191cc0b185178bfd67ad15a03a41c96a060b5e32acb7fe9565f4bf52ca78782f795407455c67512058002c1580b0924919, 0x10a95a5e8a415030021af618c2780015511cc9863000038e705400021e2a052000592c081388510a0016715b13c001582b15c02500005208c00c2d86011a05c05058068b3d1c47b4feb264286c2cac0a8218895d2fa5f889, 0x43e448002c038e3f0002a72703e8002ba0ba174002ab776358000586642a0628a8000af0628c500023834869000148230592ca620600d8664300000520c011846858004b26822f307c5951c02e0f22524120c0a2b804f401, 0x3666b86b0b00000086c9d9032a7c3d80021eaec6e19b0f6ad03e8db60c79d6f0191603140c8001406046280015d3f85400008c4300980a0d42342c0340d3311990a818a5a49b3621ac1747d0bd654f6c7e1127fe174000b7, 0x361610624a5e60f97b3d20181d88a3f81f2cc8650b81f2001978ca016328002c1230450002c23001d8002ca0180300005b0141a82c03411b240629ff7603f1ffc0f0ec1588a05600044555b8c2280016092d18a0000990c, 0xd3d9a4cc400a2567c8161d89fcc42c9a0808d67c854705942c86c8f61fc1f2f313d3514481150c1ae480c0086bd83485d1262005407b16015a3ca3b2f63e48c93402c000cf2b26f8460141190007120c9180001a81a08d, 0xf62b9b2a79476966300060001482305b6186202ec7b1267fc7c89300011c2b0881370707c80062c26c4d8000c03b42d84708d1e45723b2f63e48c934126000300610ce24c953326ca1ec2e8000a400c010601da16c23846, 0x596b252ab7b4ff2fa5fc731e0bdd4f01049719cf9811028014000460a4008018470c219c0b4e513a01a7b34998801526a382ca165860868f63b0c45040463024287f0861b01f2f313cbda6a0695120454306b16024c40332, 0x542194158168c2a723617b4181fc0b0005771383f80000616d1f24a1d51b00b03202c0016011b02c00001003074bfd6796aa2408d65ac94aa9de574be9caa21492a18cc1524c23e00c00001cc400a0584e8065feb3cb5023, 0x7cbcc7c8512362152b00500000db8a7d54219415cac3f846c000035932084a4d44fb241432818f83e4000020061800280649ab2411c850d91d02ca38075312574be05ca209d8169ca98a5fa8b53d3284f0000c02340ba92, 0x6922767c8060002797facf2d49556589e00000c0124d470b26820e24fc0b81f2f38e82524111b6191e17cb4964630021af618c278002c158047c2e0000920c42e0510001800180200a0e80324d470b268202390a1b23a09e, 0xb00d0054c400a9502885c4c12e25625d13d2fd2085f2dd1b80324d5923893f02e0f30087caa820ac3135af94e13a58ab0100a000010604820e9312882773940b105000b00828f900000d7facf00c5a811c738f0b253fcf6, 0x20a29784e405aa394f8859289592925f4b91b1b00ab020000118e28e6016574be4ec9fa7202d9d2a7d4daa48dcce80800000731120a385feb3cb5023596b252ab7b97d2fc082db53c3c125c673e60440a00600011829003, 0x8f13d9a481000000e39805a0838811acf49a04028cae97d2fd3b27e4ad3901688551a0400000359e93639a8a5e139016a8e53e2164a2564a4972364bd156144000460a400c33861046b3c2c96549b4123980598817cb726b, 0x4b2a3a499050013116426297d2fd2ea9292a3e4005044eca2a5709e00000823052006018080059885dd26a775feb3d6416a0600ed658434ab2f82e4bf0be5b81c05c000975494990b800001c73020b2526a7f5ff2367c96a, 0x605311644969289dd312c34f725475cbf4b32f40303a4a093e6a01000000c0127b540a4455c6c6b401800003988014030100b8b2411acf13cb20212620d83e4828854ad1b25e8745412512925c156014004930e88ec3a000, 0x1800d01b08e19c2d8610f80097828a9248ed688666bc95567a38254bcd9d09c542a7cf1b2f1761f8218975ec0a1efadc3923e4004e5920255408a80e80015d06d0da0007127e4a11d23023b0b80000180200a08e5325f, 0x5e0bcd91c7447718236250a1cb45680664832e013b5997aa2408a4f0d6418368744fa9e6488ae3103e46ca6c65e4745d9041e43842191e0da000470b723c478000a05da4780008e1e43c8000b7208410002c2594c597e91d, 0x8f22b8f1ad10cc271978bb0fc10c4b840050f796e1c90200000181013c389a4805047299815040b92ba5c2f00dac8e3a23b8c1439278270e8a513ece004e00030867006118290600b60080809e1c4d240282394cc0a824c4, 0xa0574bb97e6ac1400023b46f19436800159259a4827000180230520060680d8470ce16c3e061004016620e20472989501069227813a5995d2f93f0794a09614e3238e80391dc914fe9ad7c98897e2254dcca920a11469d9, 0x5a32fa5f8ba538a356dc7a03a1b40008d0ce118290030b00d0082c92eedec02cc45d4966574be4a09614e00e9229fc4ecf904e0c036c748f6b443324197eb6d4d8506ad3a26b10d30affc34000092b3828050000ae837868, 0x4960c8000600b600c350050d12980800e9361b51bacb8ca9552517b97d1985d123538a2437c672281b4000600061a82d80e5931d23d9590dabc14e9fe98ca26560ba51b1e92593f2661bc36800584aede086f0001aa62241, 0x6e61a000003020b2402cc40d1298368328e8b76474a04fe276732778f69064486f5e0a74220320001802d8460c214a622418e92ba5f4bf276a214694a8f41bc000600b61a808237596956574be276a201946602a92a33c82, 0x604c350670681602390c0654388b8105925ddbd8059891d1784ae97c94111a8850529a505124fe2753bc7b5a219920c8997eb6d4f0f06ac0505591c02a1a03686f1e4054002ab7783c8002ce34a1bc000b73fa1b40019e, 0xb1441082000b298b2f523e0016508e62c7e48f000576ba48200021e2a8550000ce19968b2c1f22e45c800556445c48f900000c082c96f73112aa3795d2f94446649520920a4b97f19d6da9e1e00440a0680001482308d, 0x7848b2c1ac0018b0911220000185208c19c3001300411e572f307c5ddbdad10cc2e57b0cf08620c5db2c172000338030a41182388d21805c3005b0272b8bb8666f6b45ab0290d24745c8831543588211e23e209c98b9, 0xf410dd60c735481c0a80011c3b8678000061800980208e3b6572f307cdec822f619e10cd511e09a47c3d0c710281c40800006148231776f63e5998e123e0002904600618023b7b2ee359ab32c0521fa0591e000238cb104, 0x91e0540047b8f08dc410009ecd24408000a41180188d0c21f03005b026008238ed064041649776f60166250e22e054342cf94c4a9283454772ba5c03e5e67cc08906173209582b17de2a86b0810d2f7c8e8f91cc33c50882]
private def sub_c_0_4 : List Nat := [0xc21601a4605a219920b2c97e2856da9b1e0a79b601d9d0435fc0a500043c528a1000679c083200000c082c900b3101901501d2aa304c59229fc4ecf904e956574be103390412d14832fd6da9b1e0a780ec72156a7d29a84, 0x649ea574b8082a1a74832000118290039889040a8105920c96d4c5a12a38284bf064000290460c000c0986708e041649594ff311208665a25ddbda5597d2fd6da9b1e0a79ab01d9d31c88e18551a0c85288306400046867, 0x1e41b40e8005804205c800556ed4528000600ec1d8000a4118338030ccb44bbb7b06c2ed9608300000e6224102a041648059229fc194f95acb209f286958a6d4b4bf9b0a2819000006041648059229fd6801504e204044e4, 0x8dc9fd4dad6064000338020c01182901311a1a82380a0064301a05802a041649776f6016622d15a0199208324eeb204534c10610c7403b59f299a334d97d2fcacadb0a03c14f292476d580ecd67ec4707f0a568e1bc5c811, 0xdab20210084ef2464b4e44fe1bc180a516f3a43aa864aaa3a5c4c54f41b400185178589eb8b7000238e88a50002dd0906f0000740a8105920144088a6983a1a703b59f299a334d97c0c91dc65562ac0733d30da00001c7e, 0x19e104c28bc95d2fa373fc5b63c14f1691dc0505c8118048b8548a49122a4002854a723c77000006041648055909de48a7f9c80567487550c955474b898a9e8678000c005c9525f18e31c002bb8ac31c0000302a04164805, 0x2e4ab87cc7e4ff3e56b4db5484100006011a05d1bc654945ed060f21f20015dc511e4000c28bc7f833c00052004180230030681600508d0601be890105921b42183603a054bbb7b00b311640084ef3923c0a65405c91b8c7, 0x8ced8c8a04c2184703292968f2402b8570000c42b857000b009211c000b09a590c000b282604c000b281610800000c40c7e4ff3e56b13e50d2b01929b52ca2a6c0320001800186f0602a67b015114d306788103a04164aa0, 0x5771506400021e2a4548000303205480008c148019772dc0e01c000006b224b2770d0000300610ce1a80181d02a04164b7b00a1bc180a99ec229a60cf2080c91b8ae5972092a86847692a574be9371993e33a1f2a2551108, 0x8e0d01101d00a15e5323b904ac158a5f5d44a8562cf020b243684306c054bbb7b988d35a34606af2f92c0ba09b2141c4bf5b61e89b0e12203eda8bf540e2e4089023550c4268000ce184468176d0ccc548a40f43203d000, 0x44555b840f40003ea5f5461298409f1462d458a3521c8cc513065de79d5aab222a6756a92a5691616f2130940018ba3b9041340001500a041648570d0d304501d064134190000a40083008d0c219c3501308c3b405003, 0x95cbc12cd040913540800008e1184686a0040d02c00300a0416481503a1b42185759e2b2532ea0d02044534d6980c99e1853202f067cbe4fe561863f509b1b87829281212a3e0fe1421e86839811026c3e805000c590107d, 0x5d60c8004eaaa4cf41900008c11c4409b0fa074000020060428902302a10c41c730749dc1c81d9cb1f2502a14fa9357fc982d494a334674920400025095cbc12c8489aa074000300de2dc5281500000c012cf078c301d250, 0xde0c1fe01d0000080188d08c1800b8813209fc740431071cda608a13d3d85e18559e0f0952ea4bed35fe33c2b0fd40e8328f8a8ca704803a0015dc58090000290460061a8468838dcb6c1b1776f63f850b981a00c83d394, 0x781bc182375971994527b5132b8794674a65c884243229261b1a4d0992248626903aff5eb00d064000470f503a000010031033d8c827f0202787401d086c5c41acb9051cd4524a95d1993d8ee0200027b0bc30a229a601d, 0x1d40741f80021eaad5daca06666c6d8905aa0ac3983f9cb1581602c0001241f83f000238cc04a00000c2305206c5ddbda6997eb6d494d92fc3499a8480002340b8600d4184338030b00d00da776982284f005476928bda0c, 0x7ea806b8490984220640f346074000340ce2342302208e1319584c00067960a090980002388d08c0882906a0b00d0388497fa124002c12021240006011a04d2faea254ce8162a207e0fc0001b0d4d304547292002c38bd3, 0x61843381d0860ec1e34d59ec30081776f71f8194826aeac41f8000a41180188d0c219c2c03403604c30047698228081776f60141b0838e71f8194828f80911bab1560bfc1e0d668c4a97534d6ae12c243f6016f4c2501d, 0x69c22884437020b3da34ae4bec301627c69ad3025c7e07e7240f435096000338030c01601a0662b234dfb04b0000080e843076b3d8634e6982280847e07e0c806037904f4d58848000b281b8370002801b83700014823002, 0x134b42552733ee3242481e000679b904c000b440f47e8180dc0f00000400c0e8430760f0082cf68d2b93e34d618d302647e064ac24103200019c018600b0234331591a641c5084c00004c300020062340e8430760f17512a, 0x10e1249793e1960c87383f7dc1240008e1ee0fc00111556e18190005803fc1600011a008018130c01182385806819c2d81703a10c1d83c69a97d7512a59ec31a608a020dec0282c21012c1908781e68c9a9aa03cff42603f, 0x64f4dfb1cd092c365fadb0a0d5a6c84b00e01c002c01c812c002c11de124000030a41183380a11a1800d81a0f81844c23b0ccb452faea2545ddbd82c142cb99604918f23cb92a23cc4f9f70cb1ce0c8190000b61f030aa0, 0x912d35a31009552fd10a2a52d01a6c97e00e000010460a400c0801d0860ed6783c618d18240076a8141494d900e000010670c01601a01a0361180185203c0742183b59ec313b83c69a041a334e69822a7b1776f6b4433159, 0xb68ed2f92a2eedee364bd5a21993990a3ee9904b81d15c1f88d2806584740f01e000c580f01e000af04b01e000b095dbc603a0002d8170c000c0508d0b00d023052020204bb80500e9fe7cad691a4f9432a44e49348aa6d, 0x5a20dc05bd20901242593103c0018b152096000471de0920001999b1468d5550dc5646755bcf67eaf50320721ee669df04800000c290460c219c239776f625d9607e07600033ab10cd20819000006148230610ce11c35060, 0x4ab2b81ba888cc01c0024a4972081b8000a41601a00301416c4681b0261180101000e20591a7f9c09de72aa13b20ad3e8054d20ea3a4f62eeded752504772b92cd0e22e0f97981e52518a030aa43a31cff8ae4400c86b03b, 0xc03ac84ef3927027f5f33a5432a4602ce94f8480468dc414676c2120000035909de700682ae120000030c0b2471a4a2b20780000359e1a1268100000080188102001d91c744ff3801d2779ca9f40f03c0468dd65c67, 0x81e68c8c1451ac054002ca042084002ca05e0bc002bb40012c002999563c539c890920000847409012000003004108360085909dc0a88208620c240000060080384202008c042c84ef3911bc7810607821c7602aa802401e, 0x5489364787551c9712acc50880840005200400c468170c219c300471da118038100deb213bce403c120532a02e431c210230100c0bbb7b00a054c28bc08233c21cae27a0d8418ee8e71e2370245fe9342484b05e539b2821, 0x60e9284d44fa93c3a01500000c028075909de72010046078242a002a08412491618bfcb52cb8ec9551ea4b91f1b63ec675309bcf9cab00e00001a7f9d2a905b48f8e28f412000006b213bce454004239c784fe09274aff, 0xa4008018580c219c238460b63b40880759208d6ca5f92827840b2359f1d00ab0c3101dd6886691e8edaf0d965e2ec218b80fca926f92a470b428225049e7025705312e0f979af626a0a03481e1600bc001c483a07800002, 0x13cc8e3a23b02ac30c4077508d786cb2f17610c17cd40f21712804052af7a309ce05e0002904608e00c3086702601d648235b297e4a09e102c8d67c7402ac30c40775a219a47a3b6bc3659787e0d60bdab84c1f40bc00060, 0x6644d40f40a0580a9d604803c00152925090001611ac054000098ed0b6388d99b403cde81402a9ca078003160540a8002ba0540a80000352aa1230844000118290030ce0083e06103401d648235b297c332d159f25247881, 0x5eb3d1c0e2a080140730c04ebe5919886bc07925c627e2a58918ba5380b26fa66956a104e32f1221f9dfbad0906e9a081e00018003ac9046b3d8623892cb649504403c2700f0000ce11c2300a470199688e265e2443f0b8, 0x59e8e16cb029a89400f23b8e82793e2c892c3cd310eb630414034aa03c0000102f00eb2411acf4700784f2a0591259ad01e000180230520ce1842c0340b61a80500308e04c03cd45921e411ad94a0b44333570aa09a3002e, 0xd60454480700a940834ae23a9641510a5292f42400010b3294e82a0000781780759208d6caa104d1d00701549e2064a82600000801aa151201d648235b2c084f2a0591255ad3211d693c4d4bf00d2a81300005e01d64823, 0x1cc0306547828a4d0d99b805edc01480c0007120b82f0005853acb404c000018610ce01d6482359f41002ad10ccb651c02f03ca243582692cc301389e50cc8e3a4df47699a5a241090d5e300795f72b80f0000061802d86a, 0x9d2098358110180a65fadb1e0a780a00c0012fe6c937052000338610061480101b0b011c230131da18003ac9046b3d862f994c165434e93105940f4df6ca1ed9908017030021a540d604544c741c5410152f61269585fba7, 0x310098b0a885092cd324e48f22b80ca3b2f683121ca67e25942c934665090401b3232050000038e801d6482359ec300f005512a1a74cdf04c0311dc794f31812ca8d95d2fe6c8890180000180500eb2411acf03ca2586286, 0x4ac2241389d9f20a40000200eb24064d405d1d011acf618be40f50407cbcc4a4789042051db2394c30021af618c06400003004180468580a41181a02208e04c7685b00eb24064d40f20ba3a02359ec317c81e00a9ca74cdf, 0x4627a4b4e45412512950400a1452e275956050000140320325f80c00016c3008d02e1182900a0b00d00380c9a91d16482359ec300f0299b2a6c4292353d3a66f98851b1e51da4a2f6832530de2ca97508a2b7fe030002cf, 0x6912fe4ab215532500c80000eb244f2c8046c0945885952415314ae1253658c4954ba0500000303c01d6482359e0158600c13d25a722a005b251322520280652b25b994030002c913cb22574bf4f418e5981900000c03ac9, 0x5934117983e00d1d00601e0460524a2a16e32564146c1289666a4a64a80500000330c9711f2528c20500000301807803ac90460144f2c802806482c6c00d25106a525529724a8ab4d32f403000006c84034bd00c00001ac8, 0x32a2040826646014000030c01601a00c00c03a3a01e00eb2411acfa080f979814102056530590527641527d9a80b83ca882770180b0140011d272cdf12aa885402a00000a3a2a19cb37c4aa01150da55150305200001807, 0xa9f9784ae00a0000180759208d8100c00d1d002814102b200b27b1d6014000039288352da3e4a51840b0000060140347401801d6482359e056531370527641527d52532c0a0000180180701e00eb2411acf00a052574bf, 0x4fcbc166d125a14d42131b8c8b3e9b881a314e68d53ba374f28ed3da3f4fa90d3f4113500300709ac5e5304f00c000018154fa03a530744a801c000020d810840990a24b3d66b0c1643b13584390c3000300000eb26820e2, 0x2c25b991274a66da299345a6341295d30a5f4b80b000006014032c90193d8408144d4642892d04feb3c1e47349a97c07486908d153a80600000801a611d0b368904359e9364305f070050000420109a806000a08c087106c, 0x4fe2767c88102145e89d1503c000018068e80167027701d396872a14fa194159d90322b8f2b7551b1880f00052aa0255c6148e0640000308c148338612eedec0300559b44968527084b3c5603ca5220526a5f64721a4205f, 0x2eedec030058e80592001e0473813b80e9caa853e865056766338378cca00130ae3fedd4194821ac4fc14816000b095dbc3052000878cd04c00001a7f5f22767cce94ee205522866031e233b61046000018166054242d01e, 0x3c9fc0b0064ef3e440842021392932a0a50092950210420000180200a079640420209dc85c7308620c0f0000060080b00600a9844534c59b449682cf0791f926a3b90c0ca4105f5600e021b4e1ccf4c0f0000a41180185b, 0x1660cc1aad335a6fce137a0420002305200744967ad059a0197c81659341002a8a6989da664649a9495431884d721a619650b2951222656c52423c82b03c0000180600a0580f27f9d2a1810ac891a98526b3865205800003, 0x3aa078000460a400c308675900197c81659238a8200559b4496831b59f4628d51ba3b47e90d2403d1d04ece53109ae434c32ca1652227490897d54a3e4a4d9642c614c896e3c8218d8038ec8190320003b85954339439a01, 0x5900140ca6113a622728068e880cb60815f2059648e24705942c8c090410d1d97b4887a00f10b6cabca6a3e466e01d432543921ec2eb32170201979340421588c82300004c0105b0c8129b1021050084001c487c0840008e, 0x60d00d07c0c206c2c2c800a0653089d31139403474406374b62f902cb2411acf2161bc1824c0873506c2864a814dff81819d260f1a9f92e8ec194827c42ec6501800006061018000148010600ce1f03080308e1187685b, 0x12061640050329844e8068e8059648e2a088ed224a69123d935d44a9551ea4d4803000029046004061640050329844e98800d1d101af902cb3c0490b4d610c6c0239048ed2248901200033ad10cc2ed9782300014823002, 0x4c3644e00900004c308670060282c03404411c232860d6b447132f1700987d0bd368d5dec24f44214e1793504c000018470ce0282d8580681f84886b022b447133e0980b09f9067f102889026000148231881b008c11800, 0x8607885acf5b28ec1335e1b22700c800004b40048065f2059648053d0afc21acf0468e27c8270300002305211a19c3080200cbe40b2c900ab200c96c1ba98501c7413a62004818065209688e96bc08c219e803c42e6a2d9, 0xcbe40b2c91c4064739889d33e552286102d866a0048ee0603700400019c290460061996880900cbe40b1a6031351448110d6a180cc7d4964fc3b019000234018020ce18402ad01ba5b0748665a20197c816592a1a74823, 0x2d83760140159e3940c4e492d1e0168c54c89014f8198e925011a5f5e4060002ca0bc08c002c22840640006011a0082d81702cb255facf00a108f40431ba0181ea0d94c618952ea4a04001d1f64d03200c00008c14801809, 0xcec05520165933515facf0f20b8020065f2014408270853923c16c1ba0b462a40804a7c0cc744c925011a5f5e4064000460a400c2c0340d419c0200900cbe40b2c91c5410028e72ea434c44e99f2a91430819a8108172bf, 0x6647a0200b864530d22032904329583d104c000010165933515facf008024032f900aa900ccf912a08d3b4743b22a281b698f28ed224a6906300f404303200001016592afd678065f2014214963d0300218230001a82c034, 0x92a10db73531b53a40c80008c148b28596c408c000165933515f804012018028199d208c40a7612b1d26f8a80f609a5323b904901914860320002305200406c2c0069d205964abf59e1e4170180080257c8051805942c843, 0x400c0ca864fb2412a0069d2be4048da08737d4480402cb24029e84c242d06ca64d026255c82522902320230001482300300419c3085b030024032f902cb2402cd457eb3c0c87330408e5325f4a00e93b04241ab0cf42a0, 0x4c09e93513498956945158c94a860a371032084aa3b4882a24dc893809ac8b02700000c04806032a1a7482604601002ca692c98501c749048ec13800a24c8a4302600000c0301950d3a404a7d92095011d1264521811800, 0x1b04486723710214e4109517c8ed2517b418910544610fe41a5504405076414a9f3c60a9f282b0580240008e39e0b0001117540ac0008e1e80a8002ab222e2c1480021e22c1400000608c0301950d3a40200902cb2682005, 0x4765ed223655e4f903db3739214c108b810015997919268044000020681600186011a05c2d81a0361f0308051ba5b00ca8604e952480069d2045448180080240b2c91c5412935132161bc1824c4ab4a28a8437ff192950c1, 0xd3a4022f902cb240280959e300219e8022986724784f2995204aa8c8414048000a400c010600ce1f0308581da16c2384600a09c032f9032a1a7480959e3002181e0b2594b625492008c0c00402cb24714740ba9023c482, 0x4b7242362a152ace808800006108408045a11cc0347ea2405964c8398697c0ac844ec9d66a4854a80240000300a0100ca8950c08c13a54920026894851fa9d1324849571e52e25b4891b8020000060080ca8604e95248023, 0x6180596482e3d010c1eac84c20394413b0fe060000030120100b2c900d49a89a4ca514566a52a18295040ce04fa0383a011000010030055a11f804a440231f0048000060116847300d1fa890054e8912422a94a521655a6d, 0x1d37e50281012000020165920180280900f1d23f2614714a96781100e002945260220000180902c0440c4d44a801c0380000601167b0c02c0153ec95102984038070002340106002e02402a40022b3d1c4824185ed25004, 0x120000180903001003c915872556407300c836530165920152023b9051d45788f01c2d127cd40320000380994c0124881600c01440a618e80540c00000601003c9102cb2682006a269312a811a2b3523252a1829f440815, 0xc0596480400f24404d125a010a434a68fc2052fa3b02b2123e2764e89a123a759a8cea42a8949f186552950080000180201401003c9102cb258100600a0265301859083561b214f63ae4a8198e91f9502686b4c284d4bd, 0x5532103c2718e2004000040074496784200a0184f2c910ccec0280000800e892cf084aa6422744d091e61c714e1289268864a89da6a00600001001d1259e109684a190aa3d268864ed35144a862123f63e26d00a00001805, 0x95c0240000408420400c9232144802aa9939214034c34dc9113247000e001682cd4d69a639806000108409905a144966c844e89c661c8f4d699e3980500000e890ac084b4002b17596006412f04fc2792224a02935144903, 0xaaa64e4854fa01a4324d10d3513f00500000c022d00031ec07042103248c8512158b3c04ac910c139a2a7791601a7280700000c02042103448562cf003248c8007012b244303c9172741300e9cad14030010014113f2f0, 0x4b001400042002014035044eca2a3200100001001806a24b3c212c910ccec0300000401002d1259e109668e80860196488602922c2f83800c00000d121594113f2f08c80180000400600421081a242b167ad09251ecc8007, 0x22041644a294d25906ac36429ee45a68956a44028433d11926a24050c2be4109800a0000205b00600649084a540464b20d4f6b2190c8b4d12ad810eb587255504a629a1ce512f90203686ace96bea1a384d4474116314bd, 0x1240500002ea080f979af618c024000010092484252a022040034d400ab3d864e405aa7d3d494553229324aa51ca365fccb4ac01c0000100800e49084a540456780547095250c9550c9f639806000010010010072484252a, 0x1185ba454021ba0240000400400649084a54044080069a8b3c02a385900242183d6191e2720074800b532a7a954a3946c6e9969580380000800649084a54044080069a801567ac83d001c04cbf02895a4acd94ba024004bf, 0x9249dd640254c2ced5724d01f25d508cc00c000020019242116452a022b3c08005470018038094c52a65ab2000a000018460a40102c03400201e49084a54044080069a81e4172cf00a8e1864e405aa7d3d49455294a508f3, 0xc01e720050132899b4e90eaa39502a48e2a19642c993e1c0122f90111894dc6c4951a93d4aa4cb22c318120220000200300e01802ac949abfe5396a4a91e233a3f0120000180400c01564b3b18601c0000100800c02ac9, 0xd8018000460a400c0203411a0042c0029240156497700c01e722a00132899b0249d2a195207591f1c5470114931b23029b95931d3924507cbce45c062d8994550ad91204821a4e1a92ac02800038e940900000800c00c92, 0x1331b96db672fd424a32da536a78688f191e12ca70144bc749f380800001403007006011642779c8032454904c80500000700614823177024000038036f60440000500c01003803018b2244070012000032c900e00002801, 0x113d80480000e010018065909dc0480849abfe5396a4a91e233a3f0100000080300819c010110241182900700c2340b86000a06c0d07c0c2b213bc9d9c803020cae4f4a8245c910102f0c28104825b82fc78070da021962, 0x3200007809008050009fb0300000a8070069dc0b00001e052488150000180a00300801d26aff94e5a92a46747f1ce4127747526807c9754003c0001000601d3f8140000400299002000004081020000048050029a806000, 0x1c0540c2690380000700c988038000070040180400300803c028180120300a00102c0552085f07010c7400e09d3941ca7d1c09a550c7c9592e14913a4b13602a11b01c0000600402c0200280703000a4449a0be3a01c043, 0xd41c4f8a5e550074069f64380fcf30df01a000070184320a00000e0309d41380001c06031026000078108230380901a0588120940000900a2f01200002c02045023000024029850420000b0086980780001c02d3940b000, 0xa020740200001800480504a0383081200204c0881902011c0386704c050078ed0b60365014e0729b5b413603a6a8da913052080068000620801000038907c1480033cdfc0e80004a0680d8090040500785b01c09c14026, 0x4a0383081200204c0881008e01c3382602803c768199405381ca6d6d04d80e9aa36a44c1481f01e0018b01f03e0000182702a058040050400193dcab522a423731790519925006000008038830400001000208600800016, 0x2c1800280f04a04c0080701000c1386704c0440d81a0241f030c8f8e28e64147c62e5381ca6d09604230368210a5d2ba9626c3e01dcab8da0740581f7bc004002c532807c002bb8bc0400000200601c1b00300018004805, 0x11c230190680340181c0440781182104803c4680126a56216bf540c004000010280823e00100000402aa3002000018130101280180000608c1081e048f70018000020940d01b3cc00c000200280240708d00c05c10823, 0x80040a802030310008000060040f01c0b0034f08010000140202800603003004000aac88b8700c0000188d01e0180180021e29c030000062343500a1f80140000103808c0683403c161fe803]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2138 99 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
