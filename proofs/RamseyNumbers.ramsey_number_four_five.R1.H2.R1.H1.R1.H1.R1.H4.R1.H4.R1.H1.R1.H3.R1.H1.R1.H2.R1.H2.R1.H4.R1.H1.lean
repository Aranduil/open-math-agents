import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 432800) = true := by decide
private def ptags_0 : List Nat := [0x1b063000470630002706300017063, 0xc01d28b1c03918b1c03518b1c00f18b, 0x1403548b1402b48b1804b38b1400f28b, 0x4d6710004967100051471000494710, 0x49a71000558710004d871000498710, 0x4de7100049e7100051c7100049c710, 0x564710005e2710004a07100059e710, 0x5e6710005a671000526710005a4710, 0x4d881000516810005e871000568710, 0x59c8100051c810004dc8100051a810, 0x564810005e28100059e810004de810, 0x5e6810005a681000526810005a4810, 0x514910002d4910005e881000568810, 0x51a910003da91000558910004d8910, 0x4de9100049e9100051c910004dc910, 0x564910005e2910004a09100051e910, 0x5e6910005a691000526910005a4910, 0x516a1000496a10005e891000568910, 0x5a4b100049eb1000568a1000564a10, 0x5a0c1000560c10004e0c10005a6b10, 0x51cd10005a6c1000526c10005a4c10, 0x526e10005a6d1000526d10005a4d10, 0x5a6f1000526f1000564f1000568e10, 0x494618005e9310005a501000565010, 0x458618004d66180049661800456618, 0x45e6180045c6180045a61800498618, 0x564618005e2618004606180049e618, 0x5e6618005a661800526618005a4618, 0x45881800456818005e861800568618, 0x45c8180055a8180045a81800598818, 0x4608180045e8180059c8180055c818, 0x526818005a481800564818005e2818, 0x5e881800568818005e6818005a6818, 0x45a918004589180045691800514918, 0x59c9180045c9180059a9180055a918, 0x4609180059e918004de9180045e918, 0x526918005a491800564918005e2918, 0x5e891800568918005e6918005a6918, 0x49eb18005a4a1800564a1800558a18, 0x5a0c1800560c1800460c18005a4b18, 0x59cd180045cd18005a4c1800564c18, 0x460e18005a4d1800564d180045ed18, 0x564f18005a4e1800564e18005a0e18, 0x5e9318005a501800565018005a4f18, 0x458520004d65200045652000514520, 0x55a5200045a5200059852000558520, 0x59c5200055c5200045c5200059a520, 0x564520005e2520004605200045e520, 0x5e6520005a652000526520005a4520, 0x45872000456720005e852000568520, 0x4607200045e7200045c7200045a720, 0x526720005a472000564720005e2720, 0x5e872000568720005e6720005a6720, 0x458920005969200045692000554920, 0x45e9200045c9200051a9200045a920, 0x564920005e2920004609200059e920, 0x568920005e6920005a6920005a4920, 0x5e8a2000564a2000558a20005e8920, 0x5e6b20005a4b20005e2b200045eb20, 0x45cd20005a4c20005e2c2000460c20, 0x4ded200049ed200045ed200059cd20, 0x5a4d20005e2d200059ed200051ed20, 0x5e2e2000460e2000568d20005a6d20, 0x5e6f2000564f20005e2f2000568e20, 0x456628005e932000565020005e3020, 0x45e6280045c6280045a62800458628, 0x5a462800564628005e262800460628, 0x568628005e6628005a662800526628, 0x5588280045882800456828005e8628, 0x59c8280045c8280045a82800598828, 0x564828005e2828004608280045e828, 0x5e6828005a682800526828005a4828, 0x516a2800496a28005e882800568828, 0x568a28005a4a2800564a2800558a28, 0x5a4c2800460c28005a4b280045eb28, 0x5a4d280045ed280045cd2800526c28, 0x5a4e2800564e2800460e28005a6d28, 0x568f28005a4f2800564f2800568e28, 0x5e932800569028005a502800565028, 0x458730004967300045673000494730, 0x4607300045e7300045c7300045a730, 0x526730005a473000564730005e2730, 0x5e873000568730005e6730005a6730, 0x45eb30005e8a3000558a3000498a30, 0x5e2c3000460c30005e6b30005e2b30, 0x49ed300045ed300045cd3000526c30, 0x5e2e3000460e30005e6d30005e2d30, 0x5e9330005e3030005e6f30005e2f30, 0x5e8a38005a4a3800564a3800496a38, 0x460c38005a4b38005e2b380045eb38, 0x49cd380045cd38005a6c38005e2c38, 0x5a4d38005e2d380049ed380045ed38, 0x5a6e38005a4e38005e2e3800460e38, 0x5a4f3800564f38005e2f3800568e38, 0x5a503800565038005e3038005e8f38, 0x558a40005d6a4000556a40005e9338, 0x5e2b400045eb40005e8a4000568a40, 0x5a6c40005e2c4000460c40005e6b40, 0x45ed400059cd400051cd400045cd40, 0x5a6d40005e2d400059ed40004ded40, 0x4e0e4000460e4000568d40005e6d40, 0x5e6f40005e2f40005a6e40005e2e40, 0x556a48005e9340005e3040005e8f40, 0x4deb480045eb48005e8a4800558a48, 0x5a6c48005e2c4800460c48005e2b48, 0x59ed480045ed480051cd480045cd48, 0x5e2f48005e2e4800460e48005e2d48, 0x564b50005e2b50005e9348005e3048, 0x5e8b5000568b5000526b50005a4b50, 0x526c50005a4c5000564c50005e2c50, 0x5e9350005e8c5000568c50005a6c50, 0x526f58005a4f5800564f58005e2f58, 0x5e8f5800568f58005e6f58005a6f58, 0x5a506000565060005e3060005e9358, 0x5e9360005e7060005a706000527060, 0x526e68005a4e6800564e68005e2e68, 0x5e8e6800568e68005e6e68005a6e68, 0x526f68005a4f6800564f68005e2f68, 0x5e8f6800568f68005e6f68005a6f68, 0x5a507000565070005e3070005e9368, 0x569070005e7070005a707000527070, 0x910620108906201005e9378005e9370, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xbd862010bd462010bc862010b446201, 0xa9882010a1882010998820109188201, 0xbd482010bc882010b9882010b188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010bc8a2010b44a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010bc8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0x9c883010bdaa2010b5622010b522201, 0xbd883010bd483010acc83010bc88301, 0xa9ca3010a1ca301099ca301091ca301, 0xb50a3010bc8a3010b9ca3010b1ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xbc8e3010a48e30109c8e3010a44e301, 0xbd4e3010b54e3010b50e3010acce301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bdaa3010b5623010b522301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xbd4c4010b54c4010b50c4010accc401, 0xbc904010a49040109c904010bd8c401, 0xbd504010b5504010b5104010acd0401, 0x924e5010bdaa4010b5224010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbc8e5010a48e50109c8e5010ba4e501, 0xbd4e5010b54e5010b50e5010acce501, 0xb45250109c52501094525010bd8e501, 0xacd25010bc925010a49250109c92501, 0xbd925010bd525010b5525010b512501, 0xb5225010ace25010a4a250109ca2501, 0x925060108a506010bdaa5010b562501, 0xb2506010aa506010a25060109a50601, 0xb4506010a45060109c506010ba50601, 0xacd06010bc906010a49060109c90601, 0xbd906010bd506010b5506010b510601, 0xac526010a45260109c5260109452601, 0xbc926010a49260109c926010b452601, 0xbd526010b5526010b5126010acd2601, 0xace26010a4a260109ca26010bd92601, 0x92507010bdaa6010b5626010b522601, 0xb2507010aa507010a25070109a50701, 0xa49070109c9070109c507010ba50701, 0xb5507010b5107010acd07010bc90701, 0xa49270109c927010bd907010bd50701, 0xb5527010b5127010acd27010bc92701, 0xa4a270109ca27010bd927010bd52701, 0xbdaa7010b5627010b5227010ace2701, 0xa49280109c928010b45280109c52801, 0xb5528010b5128010acd28010bc92801, 0xace28010a4a280109ca28010bd52801, 0x9ca29010bdaa8010b5628010b522801, 0xb5629010b5229010ace29010a4a2901, 0x72c831106ac8311082883110bdaa901, 0x728a311083c831107b0831106b08311, 0x6aca311062ca3110828a31107a8a311, 0x6b16311083d431107b9431108b54311, 0x72cc411062cc4110a41631108b56311, 0x6b16411083d441107b0c41106b0c411, 0xbb58411093584110a4164110bb16411, 0xbbdc4110bc1a4110bbd84110b3d8411, 0x8bd451107b9451108b545110bc1e411, 0xbb585110bb9651108b5651106b16511, 0xbc1e5110bbdc5110bc1a5110bbd8511, 0xb3d4611083d46110b3946110b354611, 0x6b16419083d441907b986110ab56611, 0x83564190bb164190a31641907316419, 0xbbdc4190bbd841907b984190bb58419, 0x7a8e5190728e51906a8e5190bc1e419, 0x82ce519072ce519062ce5190828e519, 0x7b8e51907b0e5190730e51906b0e519, 0x9bd4519083d451909b9451907b94519, 0xbc165190bb965190bb1651907316519, 0xbc1a5190bbd851907b985190bb58519, 0xa3d471907b947190bc1e5190bbdc519, 0xbb96719083567190bb1671907316719, 0xbb9871907b987190bb587190bc16719, 0xbc1e7190bbdc7190bc1a7190bbd8719, 0x72d062106ad0621062d062107290621, 0x7b106210731062106b10621082d0621, 0x7b94621083d062107b9062109310621, 0xbb166210731662109bd4621083d4621, 0xbb586210bc166210bb9662108356621, 0xbc1a6210bbd86210bb9862107b98621, 0x731682106b168210bc1e6210bbdc621, 0x7b98821093588210939682108356821, 0x7a927290a498821093d882109398821, 0x6b12729082d2729072d2729062d2729, 0x83d272907b9272907b1272907312729, 0xa4167290bb967290bb1672907b94729, 0xbc1a7290bbd87290bb587290bc16729, 0x7b9492909b549290bc1e7290bbdc729, 0x7b989290a3169290731692909b94929, 0x72928310a3d8929093d892909398929, 0x72d283106ad2831062d283107a92831, 0x7b128310731283106b12831082d2831, 0x83d283107b928310835283109312831, 0x731683106b1683109bd483108354831, 0xa4168310a396831083568310a316831, 0xa3dc8310939883107b988310a358831, 0x731693109bd4931083d493108354931, 0xbbd893107b989310bc1693108356931, 0x72d2839062d2839072928390bc1a931, 0x7b128390731283906b12839082d2839, 0x7b94839083d283907b9283908352839, 0xa31683907316839083d483909b94839, 0xa358839093588390a39683908356839, 0xa41e8390a3dc839093d883907b98839, 0x6b1693909bd493909b9493909c9e839, 0xbb969390ab969390835693907316939, 0xbbd893907b989390bb589390bc16939, 0x731694109bd49410bc1e9390bc1a939, 0x7b98941093589410939694108356941, 0x93dc9410a498941093d894109398941, 0x63182000531820004b1820003b182, 0x5b982000539820004b9820006b182, 0x6e1820006d9820006c18200063982, 0x5aa020004aa0200042a020003aa02, 0x4ba0200043a020006aa0200062a02, 0x6c20200063a020005ba0200053a02, 0x4b2820003b2820006e2020006da02, 0x4ba8200043a820006b28200063282, 0x6e2820006da820006c28200053a82, 0x543820004c3820006db020006c302, 0x3990a00065b82000653820005cb82, 0x5990a0005190a0004990a0004190a, 0x4210a0003a10a0006990a0006190a, 0x6210a0005a10a0005210a0004a10a, 0x5390a0004b90a0004390a0006a10a, 0x6590a0005c90a0006c10a0005b90a, 0x5b18a0005318a0004b18a0006d90a, 0x4b98a0004398a0006b18a0006318a, 0x4ba0a0006518a0005b98a0005398a, 0x6da0a0006c20a0005ba0a00053a0a, 0x6db0a00065b0a0005cb0a0006c30a, 0x6538a0005cb8a0005438a0004c38a, 0x6c1920004c1920006e58a00065b8a, 0x62a1200052a1200042a120006e192, 0x6c212000542120004c2120006aa12, 0x542920004c2920006e2120006da12, 0x6da92000652920005ca920006c292, 0x5cb92000543920004c3920006e292, 0x6c31a0006e59200065b9200065392, 0x6539a0005cb9a0005439a0006db1a, 0x6c2a2000542a20004c2a20006e59a, 0x653a2000543a20006e2a20006daa2, 0x6e32a0006db2a0006c32a0006e5a2, 0x40006e5b20006e5aa000653aa, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xe4000000cc000000c4000000b4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x204000001f4000001dc000001d4, 0x564000005540000033400000224, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x62c0000061c0000060c00000604, 0x6bc0000069c0000068400000674, 0x89c0000089400000774000006c4, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xa8400000a7400000a6c00000a5c, 0xabc00000ab400000aac00000aa4, 0xaf400000aec00000adc00000ac4, 0xb3400000b2400000b0c00000b04, 0xbb400000b6400000b5400000b3c, 0xbec00000be400000bd400000bc4, 0xccc00000c2c00000c1c00000c04, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd7400000d6400000d5c00000d44, 0xddc00000dd400000d8400000d7c, 0xe0c00000df400000dec00000de4, 0xe5c00000e5400000e3c00000e24, 0xee400000e7c00000e6c00000e64, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8400000f7c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x110400001084000010740000105c, 0x112c00001124000011140000110c, 0x116c000011540000114c0000113c, 0x11b40000119c0000119400001184, 0x1224000011dc000011d4000011c4, 0x132c00001324000012440000123c, 0x138c000013740000135c00001344, 0x1544000013cc000013bc000013a4, 0x165c000016540000155c00001554, 0x168c000016740000166c00001664, 0x16d4000016bc000016ac000016a4, 0x1704000016fc000016ec000016e4, 0x176c00001764000017140000170c, 0x179c000017840000177c00001774, 0x17f4000017e4000017cc000017b4, 0x18bc000018ac0000189400001884, 0x199c000019940000198c00001984, 0x19ec000019d4000019bc000019a4, 0x1ba400001a1400001a04000019f4, 0x1bf400001bdc00001bc400001bb4, 0x1cc400001cbc00001c1c00001c0c, 0x1d0400001cec00001cd400001ccc, 0x1dc400001d4400001d3400001d1c, 0x1dec00001ddc00001dd400001dcc, 0x1df4]
private def c_0_0 : List Nat := [0x89126a4cc4a92f13222800a7f50223c48a8512aa191b95b26e264aea8925e4ccae00119a4d54400115a33ca40561f48d9f4a86000855414835080046617f5040046688d5000046688b4fc004448cc79e3300046e8d85853e, 0x9840000e82d539514002b454a0750d21505851d3fcc2000906234bb4f22c04c2c70828690c81c080ad152ac60620b071a765349fcf480b0be854058008cd30a600008cd3024d0008cc336230008cd50e2287d99511a4dcc9, 0x53a0ac0003f9900fc0021642e17ea3800a7d4fea044788a1ad3c891977326654bd97d2fe4d4c198131120c463de8866280b985518202c612c38c221e90160025da1a4301042fac73d4396a30009840710da1408251aa2a7f, 0x88c84d41a724c04314254623aa85418009905194b2970d7518002130d71f9074c800042d4ba8321847130aa128ea0c004bb0573164aac608086aa3041130b1e4a80012c38c221e992a002a382b92a0ac0054794806c1583f, 0x8d2a100053ea7f5025744788a1ad20a791232ee5ecc997d2fe65446935306604c401725541cc5984a1150ac80828690682c23ab0c0580098410150a1b4180b48e2c350800120a791232ee64cca97b2fa5fc9a98330262495, 0x3da7d2a0d4e0009b53713ca9a00233c6850880a235488d752d3c89197b1b139cbf935306604c498b30950d495860b48ea0aa980003ed4a57cafccdd4b00119ea4ac205a4750554a00119c8e02c413524004668d552000466, 0xaa220d515520007d90c19b1008e4fb881062b0ea880095d15aa085f4328400e86e568a5038a242209e88da412989584a2751000bd51a7a00115aa827a1009e8002bf58353ea8000a8e0b50ca1a3f217c161f6580206a7800, 0x8ad19e3f4bba87538358914f35540045c8bb550004668b554c004668b3548004ae8ac9e80e0ce4307e10005f0e28413d00095d15aa0a7a41e1b9082955261bca3a3a44aad087022aa45292091b0649ed3d0008ac9544a29a, 0xab75712087028a9d54e896aba0011355b28a906ae00088d5692cd5b0011986fd5a001560402393ee20418ac2ab20015f2c00581f8fc5580007d90c5553dc8de308b0a9d55aa808057cb001655700117a2fc60aac00015a16, 0x12a1b490a974929a52b10b1865f53325a080076b0d5e000ab147946ac20013aa265015793ed5f05b580208405795780028b5505f4a5aa2ac00000e01d0580b55255f0008983623a45225436a8e220958be94b54557800542, 0xabf5940006e160898d75614748a910083ac81047128b0d8a5c864644a892aafd64000a3887562ac69686090c489590001492faaaeb180003a07155aa22fb588000950dea3ab080016089aaa9fe4ea6baaf02c1069f51d229, 0x16099d4622a0d84314bd5e0002c113555abc1b8ffd64ac75955d25b0581055ba5b0002c1132992faae841a3a43e8a43792152eab12d90b1809112d80003a071562ac0003904ba1faca0014c97daca10547563ac60015baa8, 0x150d2cd5e06017c1021953210eaf00005750cfb55e12625533a8c0daa5c3610b45220ab2275abc002a1a183ec208582393ee1bc195635349d8111484b2a644b564000a5c230455229ac49a6751842eb18003f28e51d041, 0xaa955cfb218aab5662f551aba46eada5b3da808381454ea9644b25b0007ba2bc58aa554eaa5554307daabd598bd546ae91bab755a31463064864fb8b044c5152dd5eace96c002915929b2b3267518432b3800080248fc566, 0x47c0b2b2abaad8002b504635c864fba994ea5f43723eacaae95602c5415ac0029a576088bea1905aa7d5c2ac0815a80055eacf5a4001f6aaa2c2b22394ea2544b567ad00011325912c9d438564405564001ee8af162a9553, 0xad6000d70954ec8e51006e1c47fab400005750eac19b57eb06a7d5d00096cf74578b154aa9d54aae7d90c555ab117aadd5dab251501568ad35aeb61ae12a9d91ca200dc388ff5590015ad4ca752faa68232193ee104372b7, 0x4e8a600e81cadca8cbeaaa12f5950fa29497190605680002051d22a0d847d4ba652195b8001f64822090c555ad957d5397d5475b4371495035b4001fe51434524a200db5b40002d1027e6b6000534088bea19082ae153d5f, 0x404862aa8222fa7deb7040adeaaab823e4fc34d2421f0d95b80006e296a36b80000595b15e56f000808111f72fa7d920882aab5b553a7403b5b94e56e0000882329aad6002aaa414055a4fb0824315a2b58464327dc20d6d, 0x1055a6ab4628c75a2b5a193ef5b4d729a4ecaecbe881ad88e9152205701c48f84052eab12d0c1218912b4000ad155520a02ad27d841218adca68231f7adf5984bd65ada87d14a4b8c8302b6800adeab15056f0007d920882, 0xab2000f74578b154aa9d54aaf56485541a8480aae91baae0012d9f6431554f74578b154aa9d54ab35a1130b01048e440ac1586a9a2f02cab6a852625119f564005594b67ba2bc58aa554eaa5573ec862aac4628a9050155d, 0x50952235d3ea991cab655b8d91ba38d6da980023346fada002a6caead88dd1b0b0ad8001109efa9d5065721d8ac8dd1b27aab35a2b60003dc42aa12022360ac1805faa0af9601f705820cfc5680007ba2bc58aa554e2dd57, 0x2604ba90ae25152cd72000428359eeae20011ca370db5c0002138ce85a3428440511a3fd6e4f2a0c48d6f182431202155124742182f542a66a301f569518004674149c13204327898eb78000fb202b700040402e33c68, 0x8bb5c94d2760e55cc492b858a1faba575aec46d2ca6719a4310126c06010d4cd73000b056002faec002a181e2fa85d2c82d236b06ba8008cc37d01030088a653a948ae8002332775201f95fc5e1be808180445329d4a4573, 0x99529656cc994d2be544b1aeb1a234c6a8d71b637c70aee431052714e15d89099b5811a8002bf5820b48e216aed5d8002068e55dc004669532ca554abaea002335438ae7bab84581602122ca383ec8da2d06c0db16e2e1f9, 0x2e33c6850952235d3ea987a0f7a13a8d1b2b98914f35300046aa867b83e86b52e42d04a714df5cccd91f5835cc002be5811bc16573000476522c158485ea391c0627c83f1e83ea7e860cc8480432378008cd50eb987d, 0x15f00f01f5575f00057c5760b818aa2578084670e05515f0000c023a0bd4f8ce4aea88700315715f0002724d830129a501c24715cd7b000835028c1af4002bc2952189c53810b278a503814a4455e40007222253111d78, 0xb01118f78002189c9308c021651d1faa12396000057a50c4313926418010d29ac41c2a180021250d5fc0029551258021a8650c00233c68508a7623579af55ec6090c4a69454ad7d05e5813ad7e00010c210c04e4832be57d, 0xab6af5108008e286902840592af47082c498af4000415935142024c408382388008cf1a1425488d71ba38d6d8dc00133a6212298800293524582c0800a7c02e33d4c0d71feb74685088590b9e83df322bf091afe432b7a86, 0x12356d4ea4c29557d17286000a214384550e00035d818cf1feb7468508a1ac044650c0023386b8ff5b8862714e15ec6010b1229414a2862421c0b01e93e08f8612860007be9f00b8cf53035c7fadd1a14247244298a37091, 0x50c431050414c87bc0021251210543000a994f835d813de02e33c7fadc8854321252aa583916021683d04d7f122a753594c0808bd5cd5f442002a653e0d7604f780b8cf1feb7468508431052712168454a0702c084143287, 0x8ce86104a110be821081104c800233c6850952235cbd8d89ce374bf8ff5de4d48198320a6048398921262c8550d2188620a4c81051080001719e34284a7d53035c7fadd200f7d81443536bca9d1232f65fc9a983302624c5, 0x175b113c6e00002c159fa3de0029f00b8cf1a1425488d67bc15a211231b835c6d4f35b6a5c708e402c0002b44224633c7fadc9e6c0a644e6af55c82c05ab0e3700008010564abd00119d0920a4324302fa6d41e43939800, 0xbe0c956a0140e1146193c240ae12b2763fc0b0a42a2904002339ee4431a14255b88c0755a2ae0388602f8300871d9042b75323189102d47ca8ca448100150c1805f4ea86421c760011d23b47200002d1847488c87638800, 0x8d0a12bbc738e320a41a1a08207564a91a8a9615710c479118704844a7208000c119e962420000161016481c55a95e2321d1c230129c830009e633d778e67b910c6850802d464788ef1ca3aa1d88d56e40a1a4148640e10c, 0xa911ae36d6d8e15de39c71017208a2a2653b2164181c55aad00ea0a43217c1904540eae14d10f2400b08e9fe54430c6824e9040014ec674348610481d0be0c15720808210c8892256ea64ff82d23831551a4d1a121400467, 0x8e71d63bd5a90c51520d3e43357ea64784e91d400041080ab2a6000ad60ca9f00003919cf7221ab48995a01d19e8290ca534021182f8c021881d2b90e278100ff2564e80b08eaa5064481272a21a1218004678d0a10f7221, 0x47c1c488a1490c00233c685087b910d488d71b6b6c70aef1ce3880b9055690ec754348610481d0be110602084a6802420e122042cffa7405a47161830532934100d044ca8c9148200119cf72218d0a12a446b8db5b638577, 0xaf2000600d3438a8c4082d56e87000579428800b00d351aa69118974280003894b4475e4004674128611f56c4e15e43894b4475b00023e43685100160180a293aa4b2180bc8e282af2000889104295b000467410488631ea, 0x58eab86fd800000b93b23e0843952aa59241600004665643355a0420bea8c8e82faf2add502753f4114f5a0012e51911a7e2c04348827f4189bc8d9fa001199630df5929654e84117f50cf707d3f48d4499fa000af95f82e, 0x4002fca5946b007d14982e8b6a7a2d07d8b315e2c0e3001198668d45628f8a5d800016007182e534a8c2125524047d308e3001602a1a99084aad4d2560864890d25906238d268e30011995a05f04286d0014bb00a6421043, 0x532adc0f11c4ac88d5d00700e0024100b3e87b6339ee44356a3428488ca74fdc8643086ea446b8db5b6385778e71c40eaae0861051aab44135b0818c64e08513b21c3f438c0f0e300119aa185f1c633557ab15651a410c68, 0x5769540329e00043cb0255ac2a780028c42a4310e0008ce81c621e93fc1bc87a154280014d25624438c004673dc88405c823db56a3428488ca74fa5488d71b6b6c70aef1ce38a1b3f68610481d55c8d42084390c38ccd922, 0xa911ac05c6dadb1c2bbc738e3208fa1ed88d5694e8079060715a2ad468075052193f811471a1403c8714f0c44aa888035613362055d807000a8a3482c57158400021062a8a3480053c8889010f47aa780029e47a66c90081, 0xac36100054d00f19cf72218d0a100592040e955110303db11aad230b0607421aaeb0600233a124147f08606f52560c004678d0a12389ed4832082fa0f40e43ec10008ce821081119040022355a53b1c4004673dc88634284, 0x2449c2c1800a9b19d4929441e42c0f26f4104f2c30008ce38ec1a99b096190d219080086b0d8300001e339ee4431a14200b087614f6a640be10104122576ae016d8600002e2355a460ab80ed8500119d0c2070804f104021, 0x1841c4f558600161a33d870448210816021b62137d8600030088248b10001324675349595419b0640715121024243537d8700119cbe82053495907a070644350858600001e339ee44202ea6d821c760ec314852aa4d3b10c, 0xb14528b02100be08818a074aca888f11e00119d4a20f21617c2226f4109d48f58a0000b016ac3b12002339ee4428690920a080432c0a8c48356ac380044c7d2339ee4431a14255bb0ca494a20f2160c02fa6f4528f504210, 0x49361c002648cea4907c76060b26b558aad400132241b0360cb014c528a6885d8a4d760c00241b0319d082954ec0c4862504e2302c180000f19cf72218d0a1005d83ab689cfa22643a99020586b0e906c4d81572a615c01c, 0x296a4ec180023c01e339ee4431a14200bab689cfa22643b60ec356ab18a4ec0d8d4109581122700162086a6fb1a0000380b3e8991134673dc88634284ab69cec5abd2c14f90858c00089d0ed874e442c60248b16000860c1, 0x50802e2355a460af640c8100089c05c673dc88403d821c75348f468508a4ec0d8688d5691828c90761800467016876c6a7041030410a534ae302c300044e02e339ee44201ec10e3a9a47a3428488d569182ad0388250890b, 0x6008164a9908889c000078ce7b91080b23c89ea6d82b067b53258652483e3b56a4e6ab11811e00089c05c673dc88403d821c7535325864e72050ed8e04482108482b1b6180000b4600700eab4b1c00003a648ce7b910c68, 0x8d0a1003a644e763a2300bb1647913d8c2c05290822e08c17c110321288bc4a00044d1184a58b5182500014541e580a527654e2504a0008cf1a142446b0489eb505f40e4f087a70b0f5a8004674108424158dad400107c76, 0x18289c0000b8cf1a1420074c89cec744643a4784a04541084113c822796213789400002ec5960298a511790b12e8a51380001719e3428400e99139d8e88c8748f1ee4435aac5894b12a615e846420580a658a54025000467, 0xe99139d8e88c874f72211280700ea279055a956257b1630085a5352ca50379602948415505f1c47a44a0000168748f0078ce11508482b165814a10b4e28a4608714a67a87248200119d082089044f2c426f90400112a20, 0x52519c2305f592a31038414248288727300001e37094b02a494980b8ce7b910a27b0486504481b1a8751380023c01e339ee4431a14246e01756cfa21d4c825149a92b036353820818211822a534d63011380001719e34284, 0xbf5415f2c03ee0b0419f812800233c685087ba3700b44201c4a1ed88d5688f2274616390920a21801c0046741284485a300016054622700002cf6c4646156a374834376142091e00047803c6e4c8251138454e625000581, 0x3fc864a527952e0c885a9a4d611658800914acc0e8cf28e80647800038338a32009140023348f9060023348a9040022bc58902002334b14e60000591e44d118a2d8b4c8000059ef00f53a575428ad5648d89423c00015830, 0x91d20e4848f43b2c40e1464348600e85f040ac86a1ff2989e54b830218a6536043962000059ef4c921e4b8078b754ea94819312c939caf95b22244c8291723246c8e90724247a1d23c89aa746e562accbe8201a4074a3a18, 0x88d5411581c03aacd158008fc8490c822560ac8a3d500011f90c1f842217c38a10a840023f2124327e42f86f41f5000053fa814fc0000b3de01ea746e23c8993248791125e5945b4e754ea948191326257c8295b22e4648d, 0x41f1daa80000168763710c4555eeb555000002d15a1d3de01e23d3f46c8dea746e0389eaa810c4555eeb527a0007bc03c47a7e8da3f00ba9d1b88606f4d883e3b56a000a554b071216892a80003de01e23d3f01753aa0a26, 0x180a513ba1f0dc20d0856b962000059ef00f53a58c474f54fd1ba36a855015ea7a00002cf7807a9d11e9fa3746d502a127a531542b527a0007bc1600705b6256111bad400115c7e0167bc03d4eb175410929505b624b0278, 0x8dc1b94a20f2161c410044448a9c0e55000002cf7807a9d11e9fa37a848ad0ea36a816393d03f8dc102a60419629a8860c152a9e11006e05a20507a9f0412c40000b3de01ea7447a7e8dea122b43a8daa058e4f40fe3710b, 0x91326257c82ab52b645a1d91923e46c9091d20d158000167bc03d4e4f40fe23d3f46e8daa15404576390ecb1aa08402305fad74f81120faa20c520a50550529510ce456002589ef01601ea7447a7e8daa0237a856393d03f, 0xa9c081321454834f90ea2b8dca615402d0586b94500c0dc7c0f490d4f49786090e492030001491a29253d0003ff5954da7757466d51a81018030002af5605f5320000167bc03d4e4f40fd15a6491125e5945b4e754ea9481, 0x452abd5e02d1029f65880005820d502af00002d1317d45e7bc03d4e040876371f03d2abe47a531809a914cb15780b041aa04d4001159ef05a47d3ecb100030468a5891e0013d25818243924aaf00002c8f2262fa8bcf7807, 0x54f23c0002d102a7d5780001687637220454305350000167bc03d4e23c899321454834f90ca1d8dc5f41022f430030200414d52c460c8f4549c92c1fe1805250fa7855e2052680c0008bc05a1d4567be372204a69246006f, 0x164791326428a7bc03d4e4834f90c80c45c9a957c8f5392c6a02180180002f8440608654c81fa800011722b3de9e037cb1336aecd72a7080af15528d058a813f14b962001159ef53ea64161ae578a00205609620004a841, 0x4d49d11748f4d400005a1d3df1b8200e14d694c6048f00002cf7807a9c8981121d8dc0b14d8455340cabdac323a9a80000b23c899159ef8dc990a2c4643a0314622e0823850d2530803013580c000b25360e018294d17000, 0xa9d23d3a54c0828614e0200880bd4cc8f0009a805a1d44c7bc03d4e8dd57c16a180401114c8305869448e0c14e523c0000b43a899159ef00f53a3721a4320713556ba7c0c5282c3536300202724e84753500001687515c6e, 0xa9c07559ab20380886a1ff29852d4620008233aa2a3c1a80000600b23c899159ef00f53a3721d4d407647a2e4e8a32afd4528a861598200863394ca53060306bda1d00002d0e9ef8dc8b820a2e0007bd3501d01689915807, 0x88ea4d4953f46e8d83700700002cf7807a9c4791300c90e06c058000164791322b3de01ea746e018876234978b754ea94819315686a21a4320702fab3562348ff14a292a310084019e9ad4da3c2380300044645602cf7807, 0x1e3f29288f4fd4986e4721bd09581019539010d4ace89c4980c0011f84b55a588a186a00000e7dd1c85f43158c06226ac96253f80c00008916a9a88c0c92080c00001ea0a0248246eae80b0007bc0380700001d1580b, 0xacc1056421d00001ec091e40511e9fc7e016030fb292424865069f921c8880f14956556d42d66126b20f780088f4fe3f581016030fb29252617d0c9f7a84352c4a7f23c0000385f3ee0c2b4844532080a42261082614d0d4, 0x4249015e82d553154f78008a914c8f00000f1fa3fa93524032341ee5094fe404498971362744f8a11462926d4dc43406000b02a4949c47a7e02c0611e4047bd0ed5b45889ca400c000ac15901d44e000039ef88f4fe3f285, 0x1e3f47f3dd20234284a7f12625c4d89d13e28451442030b01ef21a9b537a30b1a478858c0ab51194823f0800b154c5523c00003c7e8fe7ba404685094fe24c4b89b13a27c508a2884062704dd61c860c146047aad446, 0xf1fa3f9ee9011a14253f89312e26c4e89e8840611e52a1b4f790e4149c09e55b4555b848d7b4ce9b02091e00001d4a86d8fc8423f9ee9011a14253f89312e26c4e89e9b503a6f460430858c044a8fca48314aa9d8211ef, 0x43aaf40faab35c478001ee4429baa69104128a448a624d61011700000e0308f2940d91f907c7f3dd20234284a7f12625c4d89d13d10a1052a17c36a3badc24638a79afd5353121d59210070204456000208e11267b10e800, 0x41e9d40f9ae5568b80000723d11e9f80c8fca594a2880db5c086160ab41b912a024827daa022b00001c0647e8ff1a0f7284a7f20224c4b89b13a2791e52883c3622b45c8c085a71448430609462968492002d05ea613aa9f, 0x5205813100000e47a23d3f8fd599182c9126104fca3000001e3f11e88f4feb300c4561b0fc23046000003c7e23d11e9fd660188e91c06d1268494b2865589e01690bab4abc40a24296a81171600dc809209f70648c00047e, 0xace7d80e949086a9d3500000e8c08f447a7e0323f06c2168e91c1f84481b4a314b424aa14c0450ff624fba780dc2c107c76a9c9b80000746047a23d3f0191f93106c2168e8fc2244d61b4a32125301fec4a7c2369a800294, 0x2968494c2a80581fec49ae4f8ae88d8824528ac000074d48c08f447a7e0323f26e52c8454a06dae0430b01f94741b9128973ec07562aa85315d2c4a6e00001d1811e88f4fc0647e4d49b94b2940db5c0861603f21b91280b, 0x46024ea62864f15683faaf1035611717d4b8a848da2e0011f95022e2c01b9012413ee0c9170004a80740e55f558ad112095220aa95b97d10288d518804600000391e88f4fc0647e4609a93722b0d842d1d2383f089036946, 0x1d15c7e23d11e9fa2eacc9500606dae051d1d07144a25d4a10e58a580371f0ab402d012411a83500011e88f4fc0647e45ca594a288ae0582ad06e016809209f61a88b80000745647a23d3f0191f83623a4707e036a12, 0x16074a355f2c0ad15ca0faf046ea70943e000003a2b23d11e9f80c8fc8bab32541a88494b01d0d8519599f04707e15a224abf1188826608a6b8fbab70dc2c04088041f539518302989046a0004668e91d94652ca5c359f0, 0x5e08551aa028e8ac000074f202eb3a90abc25ea727610883c000070d87c0000070da3500000723d11e9f80c8fc8ac6a1f00db5c0fca3a0e28454a2bd2c099c0587100001c6a22b23d11e9f80c8fc8494b06c3f0af533a54, 0xab08dd1980057aae6c4a3000001e3f11e88f4fc3880c52b5c036a3a0d883cfca1157a99c8622545407517298b1283c005434211fd4ad6eae02c0422383ec8d93b0970841b0368984229dd469f94b21f91594a45c00155299, 0x4dc46d428981089d943000a9c89a9f2850008cd3554e4dc00003d5d4d400003c7e01847a23d3f0e2a5436a3a0d8844fca0f46046d19d5da9c83c0023357eb051b02d5808681623300150c411f646c0bc3f9f946c000cd884, 0x1261c40047e01847a23d3f0e28414a8d4ae07e51d1f0422a5143a0fab4a1920d8955f5382f9f6100a851a81d018002b594a1062014faa2038200000b01307d93b02e1069dd5629856e0740e0435695895780000f59956000, 0x55420422a784cc1c5080000e02593aa0f0002023f00c41c85eaa82b8ff1a0f72065094fe404498971362711ea8d5fabf8913ec00003c4f23c0023f00c41d55415d4e3e881ac156f2188494b2893e010d1dac40e220000007, 0x4200004047e0188394b1f03ed11e9fa38160a5509217aaa0ac85a2428c52d582238e280d011602229c860a404a60bebea7550c0004047e0188394b1f03ed11e9fa381607e14aa17aaa0ad0580baf04454ea2312c83ca581e, 0x5291f9088800188390bd550571fe341ee40ca129fc8089312e26c4e23d51abf160122a1d430008fc031070d43e08ea9fc4740c42c862714200023f00c41ca58f81f688f4fd0823a3ec0023f2120195550828651210c38ac4, 0x82d3293c590001578803ed1f80620e50d11e9fd701603511d2105280ac862252928b111471406808b010f4e55ec6009847e9d841aaf0007da3f00c41ca1a23d3fae03511d210510a1c4bac555e0000389250e000fb210, 0x5749d54c8450e01bd55a1503ea20000215445f40f23442c1f632a86000a2162a873ec0023f00c41c85eaa82b1007d86a210528a1a23d3f4755c0fc8b055e82c0596021e888a494a03ca744c276556958418435909dd43880, 0xfa2122b1e73dc8e11d22d42c46d4420b12c96466a020e05154029228c42d1222d0000c41919b55e7d08d9228ce9590b04208aae9578005601f62b1e73dc8e11d21623682d44096084b252ca6c550335018c11c094d57800, 0x1beabc002b08881f4669f447646c910938ce95954a160841146fac655e001442820d842cf92920004703f1f25100011c23a0de2553aa8600066c19031580a19169f423648a33a5642c10822aba45a000cd831580a1957832, 0xfa8e04123aa867e2a39ee23682cfaa1745aa184a8934eaadc3821352e7a085a7245a0023791d2189e1200c13d0a4818a825861b085a2428c085579e8000abc192af000ac0f420355f158f39ee4708e8668bf12a24d2cac4, 0x2361b1172942c0854005430fa7b8f3c578b11662d11b3eb51d0ba164708e84122d42aa183827512c1092ca9a4ec530f380042680836a911bea262f45b8b9175430004748e1430951269d54cab70e00783fa1554607d0a800, 0xab451d56aa950e7d8000800180ae3f1ee0175388d9601089ed168008fc031072961a8a50405550571fd059f42195b8420b041a89539276534526bb160ae88b12ca1645800003a1542c002235430567b50107d3ce514f720e, 0x41a895159493ec0023f00c42f556bca114588394b0d452820015c7f45a46eb72063f843115a252928b4000070fc8b80002e062ae9160008fc031072961a8a510888042f55415c7f3ec8b07182103cac516c80adc858f6a35, 0x41d1fd4b0d43de8ed1d56e3de0023f00c41ca586a29410155415c7f3ec8e69fc80add11cfa1ed8d08194210c42c8951456f28e4f2ad2a93dea1d311ef0011f80620e52c3514a21142f554159f608a1093ba2c45c8b50590c, 0x450000f7a1052b1f90900c41c7c040217aaa0ae3fd3f9015ba23c493e87ee34206896a1085c4d4e289227146296478718c108a109202114240008e82f540ae818a110011f80620e3de7c04047f4768eab71f60002023f00c, 0x12c2080000c28a83d2ca1000080815a413dea4164a6b0821c4fb1f94892b8f854d47752d0700000e874fb000080a1cf91ef0000308500b1000023f00c056838401ef3e0840fb2123dc8e2a70823ceaf93e2280180000387f, 0x8db5b638577a968ed0fa1243a000602441a842d4ba12000032a19eeab32051c552aa716c40082a9c898158200605154ca1008884000007ad28400000ca867b840481aa554e2dd54ab22c0411f70be8410155b88d1792cab5, 0x8e11ccf980095c02c058001a899d1510c4560000614588c80815a0e50ea41649f03ec91107000019118a2a0203683920a10a7e87622c4847687e2507189913564c4e1c047907000019118a2a414208080d82b8d0886a446b, 0x3e6a5cf82108f080815a214568750e800018516232020360ae34271a911ae36d6d8e15de39c772191c94b9463e089115800018838a2a8c8f11190101b0569046a46a45602e341ee443536a44772191acf9a258da076b6c72, 0x3120c56ab20ac2fa193ee1c8580984709d841ac34a0a9416a4c54233916800018514f9a414048381821d0000802229941c0000644628a9050728c3e6a5cf821043b11405a3b43e99d14a123e60000644628a9050728c, 0x423395027c00010c70aa71c20022b1ee1009651322d4d69ed50a5c45c3011d27245030528a6b0003395a26019e30102a0b03a9ec002c354a33950a5c1804753926b00115901a4c4c4b0c1622e3f07e0004564500b4fca62, 0x4a683d508cf5689840e0c14167e00000c8ac7b840481aa554e2dd5943a8992c82c45c85d05a3851283d07800af43053081f19e385390c04080b817abb084a182291c578a240027c40894c228cf554a8010a8600030106260, 0x42e82e37a0d4e55d88e02e580a540000c8ac7ba40d52aa716eaa45e95b2c139cb34d72d65bcb9ab35e65d217528002334b44d6002334d045a002334cd41e000064563dd206a95538b6202aca1d4829651322d3f09ad02250, 0x1952eb9cc855e002a680b52c0000600b21402c002414f35694a000019158f7481aa554e2dd541007e2adcc98bd33107cce99e8b6694d3528a55314d4586ad8160414347e00000c529158f7481aa554e2dd548bc202ac82b, 0x55807cf5cae53e822a682d8884f223d4b4f08894023b0de1bc0011018a7fe2380000ea22220000e284cfe041590001481f047635038a915200014829750e3511da90000aa5462b052e4306a14744aad8001f028c8d158000, 0x5781fc67800ad07b84a1ed46685d05d7946d1bccda725804704a0008cd116a1abf582476a7a36580471390bfae28091b0000187e22b1ee90354aa9c5baa91794aa6e3de0002fa9da8686418259056aa55e841592ab9439ef, 0x1c2001020e10623840002b40682ebd2020fc384602724187a1198420875f1198004ea8b0b00451c0a2d198004a68fc6786c1c2002bd2593e83053926118007c678e1512a654f89635c4711c2694a08fc8827651621049239, 0x1be8cc0046628a9646fa330e09d95c0722c08e51ba7512625947a381242580009835c8e51ba7556e24c3828f470248380002169c930146540a7ca5a3e1a034d252531828cc0002b40682ebd19b4663846057d4188b15b8e0, 0x150d121f53ce1b0360002169e23086c5248e11d2240582c04a89328c52cfbaba5501151200023a9c88591c52e8fd3ba802c09d91f0e44660023309652e42d198cd40551e3086c470890581463eea80110960011992ca33, 0x12c94ebe8cf12c0012c8c04f89c9062600fc474608ce0429394d2a31c82600fabc472a9c498cf0007b467a890d825800466ae68daa1c458af1622cc5a8b71722ec5e8bf1808dc6a12c8cd3c2814801b14b9604ea8f47106c, 0xaa716c401efab625aaa094aac46cf3c64af47d4000078c679c000078c446c000400e2af070800019158fc1ee90354aa9c5b1007bead8964c48411755943a89a351f050433c005571295a015a173ea82d019ed42b5e8f38e1, 0xbe81506a023f02593121045c868fc8e143a8992c9f044807010a9a546260d722354ea28881495028d8002824ee35022a2453408519800568a6c22a151c434461a5544800145a422c08540000c8ad5650c85f3f07ba40d52, 0x8a6b95d2360000322b1ee90354aa9c5b1007beadd5943217d02a0d4047e04b2624208b90d1f91c2875132594667c11b2240380854d2a308a260d722354e9a14510d292a0519800019158f7481aa554e2d8803df56eaca19, 0xab62593121045d5650ea261048690c9f90be3850120d40a7d5122bc5381150a8d118688870800019158f7481aa554e2d8803df56eaca190be81506a023f02593121045c868fc8e119e8752ca334480b80e02146caa112000]
private def c_0_1 : List Nat := [0x90354aa9c5b1007bead89608207c0eaa7448000060e119f158fc1ee90354aa9c5b1007bead8964c48411755943a9655e545538ab2a001f404a9cd728b576aa0b019b500a88a5a1500003067c563f07ba40d52aa716c401ef, 0x42a10421a8a4c4841172264b2808b028b1307dd19aba336a055190e03c95512000019158f708090354aa9c5bab27beada1d44c9644c1f73f025aaa094aac46cf3845408830722438c8301198000183862b55942a10cfc1ee, 0x19e3850a841086a291205f1607dcb009851633c00543057186b205f1607dd2c884130a693b574160002a18300be0814ca193ee10c220b05229b11110e160000064563dd206a95538b7564401efab68751226119e384fc096, 0x88889000007924854001f390e9910c81d1c20002f82b4b2a76a18304321bc0eab455c0702084356e33c16caea9b52e42a355183507086f00001d490e10000322b1ee90354aa9c5baa87e2ac8803df56c4a55643a8992c896, 0x592962a2a244e88f1438e03d6080001f34c85188620052234ca61ff4480000602b0de7cd3248792ea123445baa754a40c989649ce57cad9112264148b919236474839228542fa1904010421a9905e0c112020000b0d182b9, 0xbe81c9e10f4ac7f8108c354a1b528d494fa47d0080000e1b4368004027b03686d00119a3d86f0000301585f0de7cc70a8490f2224bc5b4c8ac959c6843354c0e4b2aa49ce40c8993120a57c8b95b23246c8e9072450a820, 0x51ea5c900412c092836a751c48e00023c4e88ccfb55a5928d8000c018294d198004b289848a30000030f9c4628b5ad012240000310d20a4331f4f74685091e63d06f8f952235c6dadb1c2bbc7148251435a2653a7b415846, 0x8f31e837c7ca911ae36d6d8e15dc15d4b0648911312043482810a38080116c22b84ec474a41fe186341271480000312ba9b2391f4f74685091e63d06f8f8891182ad123568f682b0be11903ab84ec4f13823646642c8624c, 0x290958228464700140e5495405200000c3dd1f6342848f31e837c7c3e68c14e8e3592a6ea446b8db5b63857703952d54abd0e2828f61fc04081c9e12018688d5d1e900a0140000700a0140000c43217d03a018fa7ba34284, 0x97010651cbaa8a90c0046694490c002904f350c38a3b50eb20158204747d90c00b478898161f35369900e2420000aca4041474000062014348663e9ee8d0a123cc7a0df1f2a446b8db5b63857705617c1954b40e8911313c, 0xa8680aad446ab6a58059ee55ead92129059284d21a13000031438403f686d21aac0d69e5014458d0886a5a84a9b56d218008ad19e3f4879492ee4b4ac97926657cbfa889ce4d49c9673064f26b98127e5acc39432da62a43, 0x485568230e3042ad11a25003aa1e3a4724891de3c2240000323e9ee8d0a123cc7a0df1f2a446b8db5b6382575364711c2174108663981d5311d15e841478246ad10b3da93147d4021835103a2a278940002bd56c90800294, 0x41d5002224246a941092483e04412227e47d1d016d495469340480900119804809000a652a9204a000120a104040ae5754da968ed0fa1248400006213056a52a185f064862aca24460a5805d4b8d0522a446b8db5b638473, 0xb12af1310418f09880000c8fa7ba342848f31e837c7cab4910f6945a808c10393c4c4001265894840012254cabf1e125a2b18a42d2422b00003015c748ea8480000c05750e345488d71b6b6c70aef1cc9e2074de0c01055a, 0x2447c085a294c4000062174331f4f74685091e63d06f8f952235c6dadb1c2bbc735360723a55a484244f6c728ee82016a62578a8d3599b550ae8d726200010438a1946b21c0da6b0000323e9ee8d0a123cc7a0df1f04882d, 0x42f1cd4d81c8e886504277123568f6a424c452cff8d343e7c1221454604889e26b40e6b8182ba4840014d2762969ac0000c42e8663e9ee8d0a123cc7a0df1f2a446b8db5b6385778e6a6c0e474ab490848a084ee9895023c, 0x8db5b6385778e752c04d5b4607cd0ea1840e8492222b8e51de3c04048552525aa01845f4ff10d4ec6b9550d349087cf8009000a6e3428442e8640e2423e6af554a420000323e9ee8d0a123cc7a0df1f2a446b8db5b638577, 0x416000064678fa7ba342848f31e837c7c8e2904f686b456000064bb97b326364be99532d07a2b8d11aea420f00003267cce4560000606b122a52a1c458d0a10f9a1344896404a082448840000ca8686415c68442822a446b, 0x4d400163ac53ec9a80000c94a9aa5326200119a53a2d0011a235d484420000606b4432ee5ecc941f2fa5fcca45b2683ecd19829053ccd398111a6249545682e6a4c69849890780000f31d310000192b815a0ba9c1ac3ea83, 0x39214850000187ce33a218db5b638577426ad91d26b4d600015ac90401010c26b00003107d3f9772f6364be44202e2454e44d12a2321d28a90516a1845a00015d4345b2f5314be3e71353544e23c8b40026a35cb1163040, 0x8e15de39a12488909250c23fe7a886a6c52ea006a083476024001f02168a536000433526afa428e41023bc78484000064672900acf722d8d0a1110c6dadb1c2bba0f3e69ac1021857aaa48501d2140000602b44cad15490a, 0x1a0000064673dc83e3428445a024a2a26ab40ad10c6dadb1c2bba0743043c9e1203fc9d50427035c0c8618e34400851c040b08ae06822849c3080000cab480815a245291a0f72080135204899b2451ad1846d43b5b50c207, 0x21a000fa1ed21e3111e8d0000032339ee41f1a14222d0125151355a05688636d6d8e15dea00300be1111aa084a04449123e18a87c682b74fc8e9438d4216a3c6280001919cf722d8d0a1110c6dadb1c2bbd49450935518d0, 0x4431b6b6c70aee83c15c73215568048c228a314610003da0fca402b18a0b6a4ac318a000f683f2900ad262a142407504a355688ce452584e81c4628008ce7b916a0f8d0a10048c206031486a6f1840006804441c9d51310f, 0x3dd1e63d06f8f80711a2ad5680750c9fc08a38c0f5612408892a80600c0001000b8cf1a1421f3552a7564aae03a86d0c9fc0381147190d03d584cd9ea00001c8690d000aed5c07f21a00068120214000064673dc8b634284, 0x4b24406fab55882491ba2f0fa519532939901ac16a7f0d60023305f56410904a0419a86c5f93c4c69b46f9fa53a488fd0008cc811000cd4c24f0630bf4e298c880df47ca7491209000030f502001719e342843e6aa54ec7d, 0x1240bccdaa300c0015baba8882480025003c38c05a960d625c72223ad84883580008417c22a1b4088003582e05ea8c0f255b00ad15314b47c48072a590d6002330453d625d0005f40886c2129903cac9118cd5687e8fa20c, 0x2960008594751aa5ca514b00001e498e5001246480df00121c0d8cd00119cf720f8d0a11168c24267d11590a40e7b6ad006486b24388413f8248000203da02e33c685087cd54a9d52c7a8031fb4372180e8435689400f06b, 0x908acc0e0ce4a67aead2875923940001d2968650d0310800714d9ea00003005c9b9392824ec9e41727e4bc984609900ea194340715897d5341152ba9b23852d1e27446c7d906ac9ad652c0010b0da51ca58d152e528211fe, 0x2972350ac8e1bf20cfd000018515322b2038ac4a50d13fc7ac0002b05950eaf81c432a6c1103208aa68f500001802e43c8892f16e595534e754a40c8993120a4ccaf46122ea24ad4c923105c8d91d20c6fa151cb250fb1ea, 0x1ca991139ea4787e90480001683ea722619a8650d1fa3f400107d4e05602d1322d0da17c111eb448a51322850647a8fd290570114fd0000188b50780ba9c898159f390f2224ba644332264c81c90551159a9b91726c18c8c, 0xa9c7e8002024820801820e3d800116d5a41e02ea7259ab60ac102643d68607081c5663840009201683ea72260be334112184127ad0d8e54c889cfd1ec4787a8162285867ac0000c28a86c0009241f53805a260448b512294, 0x46c00116a0f01683913a36000032ae22700083ea702b3d68b405a3019a86470c974c839513c9903b51159c9b038860fd20e05e530182c33fe931170d343e8380000ba9c89904a0e000838102090012b9181ecab49e41007d, 0x3f6b2543a430000323389242e7b916a0f1847b6ad46850884ca29f4456868fe24349c00038ac908aa1c71a3404290c001ef45a908002385088ea3455341d54a40a3d0000322da3a0008dea1a380007e11b2370008d86122b, 0x3cad071a4e1a0add3791c574114359fb0d60001799b5469380000c8ce7b907c685088b4612133e88ac852073db568a2a4e4868ed1aa8703eb25280434860000646712485cf722d41e308f6d5a8d0a11099453e88ad21871, 0x4267d11590a4de470492172449c08e9e83fa30060a4f3d0002339ee45a83c611edab424903217aaa7d2342844268ad21ab708438d5c01e2451a53821a2181ad3c0d000003005c67ae20190b8208d0a10f9a9d52c10d2801f, 0x47460a4f4c6002339ee41e308f69f48d0a1116a132223191f11100119cf720f8d0a11168c24267d11590a4de2490310b1a0470f42551a00011fa775005813b23e1c89540000c8ce7b916c6850888636d6d8e15dd078c2, 0x41e8b6a722605651643c8892e99244c9990551245c9b919236474831be85504a180389b0162a4432b0ca58321be002a655f4e89b0004678d07b861092486a1107a2d45684cfa10a40c9bc682743fa470f40c022298d380d0, 0x88c7d072a0f47833d0a80001802d2ca2641f15a409f83de33ea955a57c8f13ed53404396aa0b0aac52c0000c1a002c6fa744789f47296028a9f91320f8ac7e0f7a5b3ea212ada3912c1c54e01d03ea7c6f800018340058cf, 0x57891000452b0e9c86010b4909f8000078a29e4000078a09b8001ed07e8601580b23c96d3201c566ac40ea1950b5ac18a41498b0ca52283fc88068a6d00113226c4e4b600072a64488072ad29b5181012200029602cf6209, 0x24230c0054343096155a9c2fa0b53a29857066eb10c32429988610b52e974002294ba7c14b8d418688061800186438ff0c3000032aa80b19f4fd07a2d890a52255434300b1221f388c8912da6d4329b9362794fc950201f6, 0xa867d872d59430a713c1f388c83c2014950aaf14ca9f432484d70df0008990102ba980740e0c3242002a1a194ba8601627457066d5b8c32fa95890a293e020d4ba321a830c000c31a82554ba313e030c0023b45420c619f1, 0xab34fd07c481a9129368c353ea60fb29c4f0344a49fe036000064463d88080dd5941e860f9a41a7c864158d0016072a601d296a90d70c3186002a655f56e52c002204923506a000018340058df296856aaa444fe9d11e27d, 0x3633e9fa0f45b122a72948940ad04d434300b0f52643e71192da6d4dc9e53f2543ec1015e01b0000306f8d057c06e43c5b1ca992a9a4aaa520516a0b3f48600e2b356251c688d249206c0000c1be340f9c464047b01581b, 0x55830d478411a4000061f842033cfaa3c3e1158f708090354aa9c5bab27beada1d44d1a8fc8965581c5478c30000306f8d003651643c5b4c954ea948141f53815a0943007159ab128e5293c2403fc9d47101b0000306800b, 0x19e840695598d47c15ba7852e1c021ab81ca06c0000c8ac7ba40d52aa716eac8803df56d0e9f812c868678c35300715a2190be814fa99b062a89250d11ca000061f84207c22b1ee101206a95538b7564f7d5b43a89a35096, 0xaee4706f9fd216474862821be000064673dc8b6342844431b6b6c70aee83c612133e88ac8526f2387b6ad145486aa5038c04c68283582f90893c6f800036af9600cf4508b907a3b1a0000060d001637c0da5944c83e2b1f8, 0x3e67e804a0942a002334a9412002334a83f4000064a63e2000a523d3e25280000c9547c40023d4712aca500046e9086819b57e33c6fa3001651c0000c1848accd9114e024a339ee41f1a14222d4267d08526f4431b6b6c70, 0xa509126a803006002943bd9ccf5e72a449c539122000a50f5e9752977b4aa98d2ba5b4b1220004633ca784f14640026a8024620011ea3846e51d0ac464508b90a80001825117000019565140004848e11e94a94a51cf8a1b, 0x4151bc0300042952cf69fcab40182007159201800555a967b4fe1f44288500000c2a89900000c2ba974004661dc3b800244a8683d16d5a1c31a135a84488000fc29445a910004661fc3f80000338c718005280074c001800, 0x5066b22628b32e89c0000c3e7118a2a4130e68cb4b945160000644a506000064484fe00116a0f8ce308491ed4567d1030fe4883b92e90a4c89bc0319730ecd13300000c66c912be5809c237d4900c002339eeaecafd0d006, 0x8ac7b840481aa554e2dd593df56d0ea268d466c1807e05e24c000070fc1f80025952e9e140a405041c8b007e3ee8e544893496ae0d728d1c81150007e000032aa28c0000304b2660014fd07a2d4cc02d0727f46089cf9976, 0x3f08984125912c88836274478ab0fb0c1466a7129a6805e110d727d4055f5559603fe34c3600001833e2b1ee101206a95538b7564f7d5b43a8992c9f84211a8f80d2126a5d5b8700d810d5588403c7dc360000187e1081f0, 0x3e48301711d05eadc702684aeae89e0ce446a804182e000109202a305c9d4872684de25c722234a44885fa5105c000608c00841153425719c845202a321c0b93a9ff0000322b1ee90354aa9c5bab2200f7d5b43a9855a0cf, 0x3de33cfad520d954e2dd5b43a2592ca2656898460a5319ca60691f65380bd3e90e4925814724613034cfb80a014000210c005c9c5392254bc97c9e0ce4d0114701f253025d17a880feb0961aa3014028000c008417c609ff, 0x3ee8912ea646e825c004563de7b805c81aa554d1d55b3f09994622845d5588d9e743a965130841301b03f80019e0b95c23c1a41b00000c19e7e22b5598c87d40501d03ea614f84105e66d5d82e0000322b1eeab3204401f8, 0x1848b6342844268acfa10a4de249032434e87f48e0c04c6438000c28ce7b9079f4456488888e000003015d7399034c000bf36af9467000a706f05f80044f158fc1ef3dd2051400baa554d1d55b43a8b92c99730e6b0d187f, 0x3606c60aa27000f95f19b044a00208c1238a8440022d41e7fc05a0e46086d06000a86308490e03e88193810a21c43060a6f216301239ff00119cf720f1848b6342844268acfa10a4de249031e81be4712a9f200119cf720f, 0x4722104c06c14c0000389d4bc0022b1ef3dc02e40d52aa68eaad9f84ccf95f1a551348a1e121943415824ad54ae0000389a134000038a614c000fc2104aa00119a519d0948000039ce944000039d28cc004ea9d73b117800, 0x4321302885541c874f9a6d1f08805125e5b029c6680000e29c5380000e288510001de3ac7c2e01f0002703e37ca89de29b082b158fc1ef4aa7ba40a2814c02ea9553474a32ada1d4cc8b913259aac46cf3a570981556ca5e, 0x9ca949e2bc2826705e5be680a741f94373b7098531cc19b0bc53000784f8df2a0f19b19c610921c07b5159f4aaa85d032704881582912c2544c0852ed4de1349321a5d41286680045a83e9f80b4ff53918283056334f58e1, 0x2a6000e39df7e63e0001c6804f04e29bb7e4334004e0464f8df29b036cfe60a9bf9da8be714e49ca949e13ec7e704ce0bcb39c298e2bfd38d008e943812e298004e07c6f94d81b67d8fcce7227464fe60a9bf9da8be714e4, 0x33c8b92fa3c1a45355bb8770c614b01524c6e01de194328000019aa4c60022b1ee0168a0f7c81aa554d1d55b43a964d71f84cca306787f3ef5e6ab11b3ce17cfac64014a180fa5f00066cc13b345c0000615344000001953, 0x4406501706c47866cc126829a10dbd28e2c05340020f19e10d3a23c3ec10c0000c41e7e1080cf1a51a8f82b70e010d5c0e50860000646a4d00022b1ee0168a0f7c81aa554d1d55b43a9643f9f70be84c679f838af2dec1ae, 0xaa554d1d55b3f0999460cf4501fcfbd79aac46cf385f4275381706c47866cc126848c580a7b7a3ec0019a3741b0650004661b0360004563de7b805c81aa554d1d55b3f0999460cf4501fcfbd79aac46cf3a1d4b217d09d4e, 0x23679d0ea590be84ea702e0d88f0cd9824d010d4716029ede87b0008ac7bcf700b90354aa9a3aab67e13328c19e8a03f9f7af35588d9e743a9642fb74328361720f61ea94cfb1ae33c8b925c644f83d4004563de7b805c81, 0x7e47261bc563f07bc679ee9028a03f80baa47dea985f0ac14abca3aa9c84ccbd5b43a9752c9ac29a3d47b1ae33c8b92fa3c1a49a15b988502580a7b871ea0022b1ef3dc02e40d52aa68eaad9f84cca3067a280fe7debcd56, 0x4e0a107f244ab5118290424ba4292826f272040fe90b3e40400001e2544b0f6a3c496a60818e8218928a6a8105e868fe04514497956ad32f6041ae010000580a7b3a29a0029fa0e4fe96d418f6000f61e59d03ba335f71c5, 0x39a590000bf2fa6b8a6c023aaf08ed1dd786678b23a729a0005fbe37ca5f4d71bd4226c20992c3854e8cf16474e534001c5a764b00022d0168391855b43a1480054345a83dec1c923c3d861092486382341f43db5550ba06, 0x1a8995519851de3ac8f990310d1d150f91027a4080000567a81682c0809511da87082af01600005a1002000005957d2a0400e2af02000029b382799f636a6bdfa94d00143e701642f7009e09af3ec000019de2f60027e50f, 0x41e040200f94607d0f98c241c0400019ba8602c910924867a10455556e1087c8003586b8cf22e080002a1a2d41e722219c5020831221ed056308f580b41c1487b2194605d90c26e3e69e4d61ae4fc534162a04d95300e94b, 0x476268572ca0c60000d82d0a21302e9c137e106a604074a5f52b0d14fa5253d297492a38f48ef1d61b8aa9105b68a4318ae5b41000000715c2b8000d41a27f8a4a9751c7c0882291a20014e2ab4b05f54fa5a23e1000022d, 0x8d286835a8e2c053dbd02d00066c6854305a24a342165080b40019b1a006ea1a0f0168382954e1c23d905a1b2ec8601911e4dc8653c82d4fc1015b86305a0000dd434320b50c05d0929513a1211a9588711e949a25473902, 0x4b447d3922a4d24405125e1024b5242d33d2020810b35c4020004660100200029601690c702b84e037c8e81b0c6002a1a2d41e705ec1c933660816a2652c02c910e318424921c683d0821381edaaa9d1422242195680f25d, 0xa86020cb99994b2b4682bf3e32bc6f9fa020088040000195d4110000189cc08000a868b5079c17b0724e444338a04016a7653418d181f4298088be979056309221ec4323d90c04c0a24793705d4f29f8162b8083530202bb, 0x1fc91016a5d2149bc031971662cc000510dccdc59800006668370000181002880000657c200000071988082d000705e59d03ba335f71c57e46da179b07d86fde0c3039110c7c4373b709a140f50100200000846c0200022d, 0xfe02ea91f7aa617ebca3a32e1baada1d4269652e851358351bc0b30014fd16a3616602d0727f4605d9418d13e7130710b30006b0cb8e21c4000370d472e3880000335a350000032f434400236a868b5078c21247d0f6a06, 0x9df3967725145f3a1198e20010f5f99e5374fc86a00012e732158d1001381f1be536105609a2779a705e59bf7a6f9a714e44646da76bf945f395293c278a29a191dd3a03340417b83a2cc04000167158fc1ef19e7ba40a28, 0x38a352028e23aa39c003ee7ea74875800011381f1be536105609a2779a705e59bf7cc774e84027827146a3f21c46ec738009c0f8df29b0826fb8e2c181c43880041a9c0f8df2a277cc6c2714e4464739f640080c6e8efbf8, 0x19a7146a3eb3be74e000d4001381f1be536105513bcd37f04ce0808846f2de9be646434473bc23aa3d4711c51a8344000ef7ea5ec7a800804fd4e68ef001381190087c6f94d841544ef34dfc1338308c688b3796f98738eb, 0x202001fcc2b3743e0003e57c66d8738007d6fc8688d4000fcdf61d31a2002703e37ca6c20ac1344ef99e6bd337e705ec3cb01106a118d184a730e5c248570f86a0e73bf0f4e69d27840200041087f000e29db7d639c00402, 0x11987b8f70004091b22da7e02d0727f460a0cf996989868cc3910242000061455286a4881100005bcc7b922200022b1f83de33cf74814501fc05d523ef54c2fd7947461cc7d5b43a84d2ca6420268cd4b7220400006159, 0x298002330cb196002330dc1b800116b4b2444b4793b769c21c3db020f05259994b00003033949001198790f20011986c92d0011987812200040907a2d46d50c908c21247d0f6a064883b87ba642144053780630e63d99102, 0xcf130f987830e9a8459a36e65a000236a868b5079c6184249218e08d07d0f6a064e0a112255a1dc43a2326441842954a6f560018f9187296624c634e1b832ddd14c764534aaba1296000019712aa0000196829a000019a2, 0x45a718c498c2de5c47697a286d19c11993440000617d3320000195b2fa0011b1872d28b507a8b7425e46517a00037046b042f2002330031da3b40033469850c653a12e2002330ca194000061432860006e0cb5165bc0000c, 0xa7f122251f31229b62655538c68d459696ac1ec9590563c5a04f09064ed60aa9cb00000c4809000000c4f09e00000c9592b0011985d0ba0007ccd19692de6bd45ba234f531db9c900050cb699472469cd780046c61cb4a1b, 0x73ee4aa61a76d47a00000c20a7240000c0c86880020f2975391680b4608daa1852aaa7ad0ca181c23d88f20e4369b93ca7e0594fd3fa8389861cb41a23924643db1d174c10bc8cb3965e40000c01756d1821d28aa52a1a18, 0x2da5ada228b742378d39936ec0b00000332664c004660063786f0008cc32464800018504f500073ee4aa61a77747a40020fa9c8b405a3046d50c295553d68650c0e11ec4790721b4dc9e53f02ca7e9fd41c4c2321ed8796d, 0x1680029fa2d46c52c05a0e4fe8c14196989861cbca20344724161890ec458c630d2da5add082c00083ea722d0168c11b5430a5554f5a194303847b11e41c86d372794fc0b29fa7f507130c39f33465a4811c63d07a4f50c9, 0x7422f46434c2f20000198630c0000191a234002330db3d00000639632645dcbb572983785e90875ecdca017d7165e40046617a2f4000ca296cccb8800018508a58008cc32064000728e846e1a72d65c5aa0b41c2002330b4, 0x3d650c6596d328cd0d38c8168d50f580019f1591407f3ef5e4c61ee22c62640d52aa68e8fc1ef01756d3328caac46cf385f1c2534641712f2371a73346980b8f48ba07abccf5800018420f48002f27a131b9723464cc3358, 0x3d869c969a535e2d199157452e2cd78000185591480001855cab8003d8694d39fe2866bdc5919410da0d780001841d040001966bcd7800728d588c9fe000dc9c91ea3d80022b1ee90354aa9a3a19e8a03f9f7af27bc8b18c, 0x17548fbd530be162bca3a30f56d0ea134cc965321a33d66bca68c84547a8ab906452d808d13245ce2c6e1a7668d05db91919430c20af36c20a80ca9c032001319a572a8b8000032644c80000c20c418003326e44b515000, 0x5800001cdd054002703e57c66c113be61f07180441a0320a80c80087c780efc430540020d0089c0f8df29b082b04d13be6465029f99ba8490ace343e3c0f65e01c139ef2ce8bc2204334f282c8ac7e0f78cf3dd2051407f, 0x49a94c0000c2a861c7732e49a002330ea1d400006151492000e3102782918000f538c40a011eb000f8df2cd500535e6ccdb9b80a816041824fd873bf985c160208007caf8cd99b77cc160004d536137dfc9b608200001cde, 0x7ca89df33d04b502468beb7fe6ecf0c1d7b0708f08000093692c1f617ef95f1bd044e795f3409368968004d59ad3612c000a1f44402512008002704119d46c9f1a540014e29c9b2a766c8005383646c80023742a611248ea, 0x3c29b0ddbeb7e4344f08009c0895f63f382b0bc7142883a5ece6a694d475a0c26c0006fceb4408607213500084b3b5348009c08960ac137c6f9513a323aa709ec3cb4b66fc714ed1c4001ecbcd3c496c004e044b04ce2be3, 0x38af99e9c09376795f59d33a10d618bec77c6d8f14404da6fe1841a3be9b0001d787d0e0e79df87a9b400003a349b0004f336a6d4004e09c48c9f1ce49ca9492a22f44a785fe9c6205008f08009c0f8df2a277cc896099c5, 0x3d2d84270001b832cbc979000030ae273000dcd999e84e400005d5b43a8a8f515720c8a5b00be2348b9c58dc5bcba42704e001198018be17c001ec3cb3c49c40000c2809b8003da36a2fdf1d197a09b1089b0815056099b1, 0x486380f6a134e15690610e552ac0f9279326625151ea4f455d14a2e654e2c481a77629f00000c0cc9e8003b969a7a13c8008ac7ba40a280fe02ea91f7aa617c2da3aab68750994d4dc320271893185c5392084e65e59a143, 0x4fa0011c05309e868278004708f43f9f74487b8059893185c5391794109cd9a1433d2d851b0003c472a0f20e0008dcc39d877c7882741e09c000811c609c8daa1a7c50883a3404e0008d90790238c5a4a6a6e190898058c2, 0xbe999073be3a015a0f2364547a8ab906452d805f11a45ce2c6e1a7682e54912e74fb000eb43076e0f81f00046e8f405d5b4547a8ab906452d81390be2344c8caa2e7163719a341232488653615ce13d6f0180760f00baa7, 0x1b8235672360008dc05892aaa0d40925045c0011c2370162490bd553ac76e13a0e77c7402b41e5c60d4092503b60011e8c925aec4270004708dd1e9871909b8a69691a2408e34404e31082727c84e33cf72280fe02cfbd5b, 0x4b6745df27c0008dd1c23d09c964059ee52c24869a435523813810e5607c8612134189c5a59893185c5a69e846d07a0b9d146c0011ba3847a1392c80b3dc30909a0c12485eaaa2e5c615812bbe0c67281c42776216cb6b96, 0x84e16c12b324f455d14acd5f4150128004708f51ba5901638138296260138f70921a690d5490e5607c8612132148310bd553121d8c617169ab34f405404a18c210384a0addd8b6303c5b4b803472c939758dc5ca2f012800, 0x19e37d1800b04a0011ea3846e3213714d2d2408e3440884f68dd98707c530d1a5952c02c610923dc84eaaa171a621d0610a4de4989b04e3b70d51b27c83c8b81285659ab753d0250008e0272590162490bd553dc9c5df1ca, 0x4521519e83e00001c3105400000e330fb09c0003c1186220f8000071580e00024247a8dd1c00b3e43813810e12485eaa8c2426715a78632061092525030a079ce16727e939bea1a2c0115468340008f51b96904a340cdabf, 0x48451cc39c537683d18296016308492431c084cf6d5542e9c13220c2155687710e2189bd54ab024c4d8f90343366087c81b494958818ec03d1a50d1fb0d62681c2c951c580a7a801060f93cb4d10e674271223d0bf9b6199, 0x47a908c61190f6c3cb68627244b8d39a56d020c0024261ad50440620008dd1c23d48451cc383e3dc1fc059f74b2890d1a640a80f80023d4846bcc49163181502a0004848f4709431965b5ba33434e2d1aa0540008f51ba38, 0x37671a011c57d6346210084654728da6c04a0f90dc4643a7cd09a2834602507a093f4988c38543447244196f1c26548b87861c328a5b0468a1a0128000181a0340004842b03111672469cd2bb81c20011e96d2d6e8456000, 0x17f4702a102a369b02a0007c6f94209023d691929a324227844ba2501089c73c15032094dfc427b20f82a00038c7801f4303ac0f8001c680c40a1843539e0f80014a4709091ba3d9c0f8df29b044ef9a098f819b054dfbe0, 0x8d0a1110c6dadb1c2bb8c245666c88a7048637d3a10c41e84cfa10a4de42d5c09242e81d3ba8208a0bd0d0b80009091ea374707b8612134182490bd559c0f0a030563ac6497734b17020c0024247b56c058c2426719ed0ce, 0x3e63e1182b60168306109240692d251031f000133a961f00012123d46e8e20ac130167c8612133dca58490d32149bc7027021c4310bd5548666c7c8e303d1a50d2000d6135470832c038441800170a007080001919cf722d, 0x1ce064dfc427b2151e14063ba158e81d607d078418634960d07c042206615280ec02454971a451f40d00023847a9091b9c5ab602cf91ee4182490bd5565c3b12519b0c692dbe8422c0a35228e41d80011ea4246e83d5b9ae, 0x222000e317b7ea3e800083a403b0003e89aa20c002154708f521237ab602cf729612434ead446486aa47027021cac0f90c242699106217aaa3ba701c646425ded0bf7c6338c3a1144a02113c1382af98e292a376fadf90d4, 0x880700eb42787c7205300080704a088042233f1f2bc2804460eebc38686cdf9bec7fa55ce71bb816749e59d9381102139c82300020b3f37d84fcab80039c4fe0d1bf3ad1089f8007e0fa4e713f00084606918000f69e717b, 0x804408023c223077473bc3865014d9c1580c4fe061954e63f1998340011987e0fc0013f07651f7caf08020fa804775e1c0514c6cc4bbfd2300027e3c280477602c32868f0c02111230894044137d8ff4ab9d1376299e5c42, 0x2e071a7023212ef685fce29c939490a523c2950738080326fc12c428800f8128004708dc610923dc818fa0d32e00011c23752c02c610923dc7b4699020008f52121546e71a7023212ef68670bf30f56c7700b18484d32034, 0xab46acf6b7318452c059c046070000169346e4ce000038a4b29d1bb19afac689af001019ed0bf9c0f0a0ac137870ca029853764fe0140c3a4f2ce01c1849108eb19d0013f1e19b4376facc280047a7cd2c9210010541a102, 0x42a9091c21b4c8700d1a59016740611ed3a0000065713a00011ba3847a908c39953807b91407f0167deada2443a9cd2cb73356700002374848f4ca98741e700f9a30016309359ed4e63b87e3333800011ba3d48483cca987]
private def c_0_2 : List Nat := [0x5d0eec1d2360008dd2123847a33d4c2283dc02eada1d4cc1fcfb85f1965dc0bae85680e80ebbb1ca8b80000715e80c0007f47276c0023742a8f52123830e654e8224426308059213466ace026e7265c91807f3ee7400023d, 0x23679d1407f3ee17c6786c05c66c72a3c69a178690ed5d2adc1e23f0008dd1c23d42a9092a8383dc02eada664501fcfb85f19e010e04fc1d947c4b91119c61db9b834e47a0691f01da3205a22e3fc3717d8e64088fc2d031, 0x78a02112c150326fd3e3cb7b3108f72280fe7dc2fd4e01756d331db4bcf082b4064aa33ce018738c3711f84234c0e97405a07612d0d37556eedd6c82f4d07c03ba8247e0010aa4247a8e11b9ee01756d33481aa554d46556, 0x3ce8a10ea590fe7dc6784234c9146923c48c97ccda4500033d3a23c1860ba321ae014a640fa460009091c23d4507b805d5b43a33d172b776ed84c69e96e89140021547a9091c2370087a27e0eca3e25c888bf7d2f8c67227, 0x42a7b805d5b4cd206a95535195588d9e70093f07651f12e4445fbe97c633913bc50108960a81937e9f1e5c4219e701e11873d08fd2282e478d34690c81688b8ff23f0008552123d4708dcf700bab699a40d52aa6a32ab11b, 0x4708f5212373dc02eada6690354aa9a8caac46cf39db7d33f0020eca3e25c888bf7c633913a2582a064dfbd94068a10ea597cc6ea210cf30e8d8a5a0847eee5228d266a9181725f3368fc000d8190e4d2280046e8e12123d, 0x90354aa9a8caac46cf3a2843a96467a3c48c97ccd98a0008552123d46e8e0f700bab699a40d52aa6a32ab11b3ce8a10ea590fe7dc2fd4e7d276d2f2244aa33c3602e336394c523c086130692683e0a3d6cbb711222400215, 0x134d64b193d7cc679b63653ca210e6c023685fdcf37f2c24f8a9411088001e13c53a2f34479d96282100000c8ad5652ca26356d84aea414040c0580444ea1100020f3f02104c0724ec1c8002154848f51c2373dc02eada66, 0x34000064563dd206a95538b6200f7d5b3f156467ab7060808ae91117e420cdab8420875132743e15c8fb8965311a94082f43407022aaa03c8348fa654c0ad146a8f47220aaa094aac964223616ae7d8bd9952b8f95f1926, 0xae488d302b48d4a3d2c96327af98cf1b46d85fc42135130684a837010800108c1436058609bab2a435d98098000031cf37f2c24f8a9411108000038690d2000064563f07ba40d52aa716c401efab62590817c03510d690ae, 0xab62508b8ba26441cae91117e4210e8960389815a21044c7c2b91f708a964fb17b356f95f1b620924984d01a87c1a5842d110816a06c423606fe0b01a0000305fbe37cb158fc2103dc20240d52aa716eac9efab6875131f0, 0x4ca9814686d1281108b81a83a2121c1b57caf8c249261342600d0000187e0cdc563dc20240d52aa716eac9efab68751308212c1a58a2d10521682dc397464d44c0002664d21e8840000322b1f8ab27ba40d52aa716c401ef, 0x26600001cf620e00001d171ae00001d1416000001d2615c00001d23088000064563dd206a95538b6200f7d5b3f156467ab7060808ae91117e420cdab8420875132743e15c8fb8965311a94082f43407022aaa03c88d0691f, 0x9d08cca95379d54267dd18a4e585360b00005fd361cf4d8001339b7780f34eba6c000fd20e1bf4ce001e04013625fc001e0390fd20e1bf2c200001d362a4548001529f854800003a5f43e70532a3b4d699d342a400001cfa, 0x26a16588af61185d1b288c0000322b1f83dd206a95538b6200f7d5b12c840583e50924984d2d11ae00287d1d9e73f28f521a44112920ae9c1442898b0a2b4586bcf49ea41e7bcf89f24ce80503a0941683d089c338e72a51, 0x320e9f84202fc583e513433d5bc56ab20c0f708005e8348fa6590354aa9c5b3df56d0e8965308680e26024c124cdab844c9d0f85723ee1155501e446ad23528f4722092c8691aec218a05a0b658c9ec397cc678ddc1b, 0x1190f8348d76280a42d05b87ee909d8150004e49d443118000061f84202fc583e513433d5bc56ab20c0f708005e8348fa6590354aa9c5b3df56d0e8965308680e26024c1255a08c8705cc0a88487ab405501500001c550aa, 0x4e91a94091117e0680abe33ec6d60e8150000322b1ee90354aa9c5b284554888bf19e7e15b99b570840405593df56d0ea264e87c2b91f712ca6017a1a0381155501e4460c10691f4ca98041094160f949309a02a5edb111a, 0xa1f15aac81e3f00c0f708005e8348fa1a90354aa9c5b3df56c4b21d421075e70ce17ef41f1cea0924984d1b082a6c5e99962e8d84420988700680000c8ac7ba40d52aa716c401efab67e2ac8cf56e0c10115d21066d0ea26, 0x126d258a1f3a8461b2827020d81e57cf0ee1e0982c649cb99340b6c1c2d80000e26c4c0000093692c50f7a0f94f29b08770f20a97326816c4608c00001c4608c000274951676162300000715616c0000c0093692c3ef, 0x3dc20240d52aa716eac9efab6875132743e15c8fb8965311a94082f43407022aaa03c88c1820d23e995302b44728088415d02b43c024da4b1389f7ce49ca9467423303416df1be417e6c9ef411827020df1e57bf024d9815, 0x43a1fcfba242860280a80044c83e2b2284b21c8fb85f3df5686786c0840551e1f58c80294301f0140011320f8ac964391f74501082f9efab4954678d23e0a600a96051a1150227b1c892c0a800019158679f856e66d5c210, 0x8dd2119b496a600d0dc0e42319a18d034001a5bb71b42300023d1902d1aa8720008f50a80b03450cbbb744c0465b436424a06800215016d5c051196e8068002154848dd1c23d3dc02eada6690354aa9a8caac46cf3a28, 0x3dc02eada6690354aa9a8caac46cf3a550708a10ea590fe7dc2fd4e44876c67cfc0083b28f8972222fde10ce30e108cf18a1a49a0f82b733697c0a81a19452dc58dc6823b45a2fb6d23983f0934086412b84576e2294781a, 0x422064dfc423ad0c0043e319c89de29d1797100dd834008740c3a3019e95640a280fe76d3309aaa47dd01d5344815946264aac8fc8d91711279cc50420343495b9e834c8b8cdbb70146359a3741b81c80021546e8f521238, 0x1180011ea3742a90a9fa7f5063d88f21624268cc39680fc45d042720fc0011ba4247a8544b9870fc228b7b340fc0010aa0f0f64658e88a00002d078683d2c743f0004708f50aa37484484d19c69c08c84bbda17ef08eec02, 0x68010e83e319c61c3921b2d28590ea244508610c8f60921682f11e0fc880e49a211826d7b94e4903fda304e68a52ca4b0e0e4000340931360010aa424102e8461fe1b8235a28931180011e9433d2c3c4980047a50c65b45, 0x1018e34e046425ded0bf78505609834204674eec0235e844960080334e8df8cd8851003903e0e40011ba380e4308491ee40c7d0698720008551ba424708f4909a338d381190977b42fde11dd8048440c9bf88475a18440, 0x4848551ba3d470320769022e02d090a0f46014905a854368610c8490b41796f8e643e0e16786a13cd184d8520000303506a00000c3506a0009091ea151b832cff07e00104ce34e046425ded0bf7841c8738a635e614ee872, 0x8587307aa1144b4e0dc05800135679802106fbe6bcd99b73701502c0d4fde151b21ce1a8001cc1ea8466f8e7a706e0350008570b4510580d49551da0f0b0000038a10d400216cd57f10ae79bf98581629c1b9366f9c2c000, 0x19e7b91407f0167deada24af287524987308965b71a1118000e33e37ca895f9bec35efece60d4368f98351b136e2304ec1f39c77e1806a000fcc689e477e2740040f81c728460003626c1fe06a00020e6acf37de160353f9, 0x3ce8fc8b8890846280d0d24d07c0f41a6074add173b7336028c698b6e8a086e0775d0b642580a0008f51c2374847b805a28ab68752c8cf0fe7debca249f83b28f80437a2312498434307539995356dc04e8004708f51ba42, 0x46e9091c4fc0081607651f12e4445fbe944a71a0106a860614e03e3784338c38cf4aa7ba40a280fe76c4e899017548fb81901089e09c1580d56ea9a240be158dfbe678a3352f26643aa32a74424f8f64dd55607cf2d0191b, 0x3e0965010c31caae0381ae4341154696050247d3b9f91041dd892d004c0980007987a1e83b8002948f521237470824fd00b44884d311170d41fcfb86a0008dd2123d32b56d07a300f05bd870ca296c11a28680d40011ea15, 0x6e83700b00046e8f51c2280fe7dc2fa394069541c3e57c6269330cf6683b57d8e64081242d2d55ae2902f30e5ac394fa82602c92d118b102c000064563dc202aca190be83640d52aa716cf7d5b43a898fc0cf3ea8f235210, 0x3b69984d0383ee80d7da240be158732644080291f85a22e2240b01a2320e97980a0008f51ba38485381f1be544ef15e10043603460a9bf7b3108043e646402ead86a4c886ca3a304b26548ba554501fc1c1f70ac24c0b1a3, 0x784028738a635e614ee80a0008dd1c23d4848567023230e0d0811213465c0128721683203f0ed008742031c612ef685fbc282b04df18ce33a776011af4224b0042270334e9e29bf19a746214407967581f4300a49551407f, 0x7d8ee9d47854e05f9b2222fa8ee1b8836068003c27fafb8739dd84b0c8eb01900002a702117f446073816001381194e29c9394e30977b42fc6700a44a95108c124a5008d9bc23baf0c0500038d381190977b42fe09825, 0x16e0d00023747a8552100b2426accab932e45adaf12e25e459b439234e094004e07b42fdf1be5015074023c202c89404227827056033c53a2f2ce0c428810a40c9c504a098e426a87c064004258307581300039a06a02825, 0x2322f4f4b3602e0012123d470856ad80a9c08c81da1d45083c3a3196362941f00047ad79af96d0760012123d46e8e20e80b2426aeadb552e45ad1835e19e8a03fa6625e0d0fbb5f6d017c2b2e709ebc41d81753005c00466, 0x75c7b05618c04a0011ba3d4848546c0c81daf685fce046538a724e50329492a0083c239d12c15014f8d17a6937f10214c4204d0d60c1cf41cef9f2a274f907a0ec024b4655f31ba826715f5c000162d0128174102e89703e, 0x32a2fd12c157c68bd349bf8847847382686b062148c81b005c610921c07b90317042634d0b2702049cc8510e2184c2ad26f2164d81285216a2d9238170008f5210622daec18788d0a40012123d42a02a702323441d1b99a5, 0xc607818a504340d426aed09a0011ba4247a8e0492061c09c0870c24265c0f70d32149bc859f221885eaaa431703855b9600846914705e0004548a28204a0011c21547a8dd2100a83b381194e29c93940ca524a8f6a0125a, 0x4a1342905e1c6d9db581e3409401280046e3e4210f84a06200f16a5461780024247a8e11b8e04e02490310e218309099703dc34c8526f216094f91ff20485eaaa430bc600268f91f092cc40e8502cb4a784d0008dd1c0e3, 0x9ca9492a2277cc6e912c13804715f580882a02917a6937f101388e78531081343583073d073be3b09f20f41d4b465461092486380f72062e084eaaa171a6859381024e67fc2b10a21c43095130ab43f13790b26c7c9a6874, 0x7d70020ea5a25e0d026a280fe998fb85f0acb902984f434b9c2d0be5e81340024247a0d09710601756d07a304365c9a01a209ac045184d000030a006420ac38268004708f52121546e05e703da17ef940c9e17c68ca714e4, 0x68086d182264501fc411f70be1596e8120a6889069310680012123d46e8e01280bab605ded0bf9c08ca714e49ca0652925401078473a2582a029f1a2f4d26fe2042988409a1ac1839e839df3e544e9f20f3e637504e011c5, 0x436875140520e8dcd042296d08a9a00dc318489a604300083d8cb1b14a1480021546e8e11ea422426aead9954608991407f3b6998fba240be15939af06e609009053086a64728c321a6b82180047a9091ba3801756c83034, 0x908054e0464148438520008dd1ea384848553700a83b381194e29c93940ca524a8f6a0125a04a02c909abab605c5f8083c239d12c157c68bd349bf8810a62102686b060e7a0e77cf9513a7c83c655f31ba826715f5843, 0xacbc17384f0240011c025016f685fce046538a724e50329492a0083c239d12c15014f8d17a6937f10214c4204d0d60c1cf41cef9f2a274f9079f31ba827008e2beb0861491407f3ee17c2b2f002414c1aa1a06c04d55012, 0x4a02ead8177b42fe702329c5392728194a4950041e11ce8960a80a7c68bd349bf8810a62102686b060e7a0e77cf9513a7c83d0760125a32af98dd41338afae0026e0680488c8bd3d2d0d0da73460cd91407f09c488fb85f, 0x80004d181720680f8293930240012123d0168c10da0fab602a7023217a7a5a19a2632c0c528340008dd1c24242a8f405d5b83a6551407f43a7dc1db5e44817c2b11917a7a464a735e0cd82784e5ce04c0023742a8f521238, 0x3ee8902f8564e6bc99984f244b900980046e8552123d02402a0ece046538a724e50329492a3da8049681280b2426ac0b8bf01078473a2582af8d17a6937f10214c4204d0d60c1cf41cef9f2a274f9078cabe637504ce2beb, 0x83b0081341838a96a0043539efaccaa7c83c839df01704a02ead84d0244ace49132e204d1821b06848879333698d0ca4a080f6464a1b100240012123d46086d07d5b6809e98e30113c0d00023742a8e11ea42ab66551407f, 0x77c78c09800015076702329c539272bda17ef8c0ca524a88bd128084d3054dfc40024735e81e23a4ef80900046e9090aa3d015381ed0bf46538a724e50329492a22582af8d17a6937f0a6204427ca78513be637504c040e7, 0x46538a724e583a048bd8044a4950098171d6794e925a878f46049d138af221ac19826894d99b97be6f8133de04a048001b7362fd1f681904a001f53f13a2064004e07a1020d90170005ee70013364ffa041e3026000bdbd0, 0x4e296cbf9bf3a2f09291e145e6e8133f23ca098004ed9dd0820c4ef04d0f4e71df862098001e239ef00130009c08c8090b301538a724e500804d291d517e952013e344a8be050e202e0000250f792f05ed1d5026000054e0, 0x868768043cb3a2020000049f87740d1dc7850cc1a53817e6ca9c9bd7d40d4dc53c83674deac0c3660680053d3700d4004e0785010d9034001381f1be54640485980a9c539272c027828451280844f04e0abe638a709ec3cb, 0x17f4e1f8bea02c2cc4b8267827680d1d284d0d2194058426f80c9b3846f59e202539cf280b000166755e08260006c9f53f182304c5f9117b4f38e31e53a50be1443c37c065ef4257906dc0b000025381190263aa069e1016, 0x4a06400538a726c81a9b9a78f9cd9835000f969c1bc06c754ee9d27890ca101ce06c00001bc178f060e74203bc7961d8360006d0d9bd50320029c5393642fd1941302c0d69e1b37ce6e61789738cf680b00036504609a32, 0x9cd2e8fc1fc65ccab3606c0011ba154848f4ca9972428c0d59ac2e45d9cb035000f9d33bf486c6c4e702579871ce1c2404a001f1be117e094000bf04d4e0d9bc47ce2cde081a8650d0d91d21d67440cc2239c0d81abd4, 0x3af09ce23f532a040f707f0167dc90a243569cc1a8080000892e8350000322b1ee101206a95538b7564f7d5b43a964fc09432e6b1bb8220008dc1a90202091008000a860da52cad1a066d5f8cf1be8b4f8caf3f404011010, 0x46e8e11ea42010960051bd12efd4ca8103dc1fc059f7242890d5a7306a040000049b40280021546e8e11ea429c08c80501216605c0453817e6c80b02678304e0883403476a1a43280a6cdf3be2788065f89b8372094e7c36, 0x8f31e837c7ca911ae36d6d8e15dcf9a9d5928c071805057554212ba4a04800fa6f41442e641fd3f83006087149e9d08e8190001147182103c8d12829e1888884a90d3371a40b8001ee0480b00046e854c790165e04800215, 0x5087cd4ea5955a08471ac952c7b93b81900a0aeaa842458ae951a4e2408293791d2169d26407146a0140000c5371f4f74685091e63d06f8f80840c891ab47b42305f534959038322795700c800018a6c10a778fa7ba34284, 0x3500dd7a83600001c3003500001c56834000030ae1951f8cc019000019008778f72b263caa1871dccc8128002f67180d3f50340000607d0dc610f69fcab40b4752c90e287020151662068002964e8a288e10f4de06400468, 0x3dc19cbea31a434882252515d1f63cc7a0df1f2a446b8db5b638577414430369483db568fe07143911954a014288690c8bf7caf8dee126a4e588f315e882f749b8340943a17601863e260428356a03741b33970a3781a800, 0x6b2c205e09a87a8787e818000030ac98f65e0d80000c402520f6c7d3dd1a1424798f41be3e55a41552235c6dadb1c2bb9fc0e2871e4a32a3e3b0779841d45441941d2ac0d5e08f731ecbc1a80001947c763c92ad1a142142, 0xaf2adc0d08106cf045fbe57c6f7093162031074aa1876f80600000c79347c76231a434882252515d49cb023e8d0a10651ee8fb1e63d06f8f952235c6dadb1c2bba012908510d20a432798af198882f75c213706812976018, 0x1d8f24271220305f4ab33d030000063c9a3e3b0911483da3f23e9ee8d0a123cc7a0df1f2ad20aa911ae36d6d8e15dd0e4465527d0fe2324628050a21a43201556831042a68212500325183690c51a58087a3e5029bc8191d, 0x4148700bac955a01418821534109280195525194696047c43d378c64464314091daf28c9e4a310349341a8186600600000c3dd1f6342848f31e837c7c43286900d488d71b6b6c70aee5210a1ed3f87d22355a4148700bd1f, 0x49a0c81a8183261e0c483406ccec640ed1b0d24648f725aeb80c00001854c32140650df8b59590ccc981b0008cc00c780fb6920d00000c8fa7ba342848f31e837c7c2907b6ad219434806a446b8db5b6385774287f0fa446, 0x1de564c795430edec0c0000187ba3ec685091e63d06f8f952235c6dadb1c2bba0a4025210ca1a4287b4fe1f488d5690e017464f2518805062ab410a9a084064862a928ca34b028123b5e40d23e18c88c87a6f4a0b268f8ec, 0x51a5814091daf2068129842a2060028000187ba3ec685091e63d06f8f952235c6dadb1c2bba0a4025210ca1a4287b4fe1f488d5690e017464f2518805062ab410a9a084064862a928ca34b028123b5e40d51f1d806075402, 0x8d0a123cc7a0df1f0f69fc3e956a230050e2b2422a871c68d010805000032342842907b62347d3dd1e63d06f8f9568fa1fca3e3b11923179352235c6dadb1c2bba01428869052195528700b80555a0c410a9a084064a310c, 0x308485181ab3425c8b33900340011c23d46e9090aa580145ecca9ee0fe02cfb9214489cc0c8190009600c1ab804685249846e0064004da39a0600051d7928c68f8eca434882252515cf6e93817000030a42014348663e9ee, 0x7821b828b310240011c0e04e02490bd5502f475f2be37b8498f34417ba1709b978302bb00735971c2105d99c840fcc738250008f46514b6600840023742a6112c00a032068812441d49241901a0008dd0aa4247a96005195, 0xaaa90c0851d00a1ac8621788cab80fa50084a38b00e11c69e0178638d2801648084b002a8f8ec3d694d24aa91d4068c2086024cc0cc94904a6183a3315fa3b40900047a90922b4804a0010aa37a3b47c7604e2440945f812, 0x17ef95f1bdc24c79a20bdd0b84dcbc1b4304bb007359730210c73b686a6fcc94070240023336f65e3641a80042a8dc3702d6620b400466660dc06d8310008f51c2374848554b00b1c09c08720f2049106110a4de42ead092, 0x1c4e0360008f52121546e8e14b00b1c09c08720f2049106110a4de42ead092aaa90c0851d00a1ac8621788cab80fa50084a38b00e10c638cf92780109600551f1d87ad24aa91d4068c20170240c4cca2905a0d4c7bc1, 0xb8bb00730851c42cf90084b002a8f8ec3d6924ff8ea034610108126b27a13188b34a2119834a3328a41b389066048002374703813809242f5540bd1d17ef95f1bdc24c79a20bdd0b84dcc114f5d8e1407033732b301c833, 0xd2239a80d502464cc48346708a5bc99900a0010aa3847a8dd2100b1c09c00801752d4745fbdc3cd1049bbe341e409220c22149bdf292648711aad2a91255540286b55c5e10b81f4a01087190e2189e0178638d27ec4d3dd, 0x21c83c812441844293790b1255550b810a3a016ad4464861ad5701f4a01087190c4f00bc31c694007ed471ff3e4929112c95520212c00aa3e3b0f58ea30805c5fbe57c6f709309a3cc40220bdd0b84dcbc18229ebb007308, 0x413539181fa4c4038070003e7475189c634661cb480e01c000061455294768fa321d844201166308685c780e0008dd0a8084b00280851da3e3b0f59842049107524902c015e085105a0140023d4848dd1c21552c02c70270, 0x109600551da3e3b0f5984722058a69556e205c0f82d7361d01982d0000328ea3246244cc3391024dc4309046140cc002150f045d8582d0000308201f000030308170000300901600000ca20120005291c24247a8dd0780b, 0x8dd0aa4247a0212c00aa3b47c761eb3080b46f2631200cc1a1890ece401b96b02ec8c1c8000180d81b8000060c4a115b2ace40d51a57120d80023d692e74648340009091e8084b00293194c29a555d48330008dd1ea15, 0x4b00288d186326d4ca626376810c0023747a854042580154768f8ec3d6610a69550660b4c3193736100004661640f80023742a9091e8084b002a8ed1f1d87acc2039076468c319306e05c0fb0c29a555cd83900000c3e03b, 0x2bedc40700046e9090aa3d01096005010a3b47c761eb308016ad9212e08c0d080e4365981c83e08010c1694c4c61108b9896a4e74b58050008dd0aa3d010960051eb034611da390226328a5b514dc321a104400085521008, 0x1096005010a3b47c761eb00a1fcfba244927b805921342610c982d722dc40b02d0008dd1c2154848f40851da3e3b004258014624029ee22e64cf580b242684c20de4c60cc1a39d07c5ada902d0000300700e00000ccd1ad, 0x470020029ee4b00280851da3e3b0f587f3ee8912480b242684c202d06e0f81a0437220d0002374709091ea1505a0212c00a0214768f8ec3d60143f9f7448924f700b242684c201629a555b8b9b30c0d0002374709090aa3d, 0x1bc0b41a010a3b47c761eb00a1fcfba244927b80592134261018bb433261998837001198638340008dd0aa384848f4042580140428ed1f1d87ac0287f3ee891249ee016484d098405a0d131b906e052c1680046e8552123d, 0x76a0d40b0393527a88336006a00006039072000019090720011ba3847a9090a80805a0d12c00a0214768f8ec3d60143f9f7448924f700b242684c20de29898c1b9936626651038806e0011ba3847a9090a8084b00293194c, 0x200011e8084b0028a69557360380023846e8f50aa4201096005010a3b47c761eb308014f72280fe02cfbd5b2428910e9a14920381683406e0d4188213328a5b8b8930c4b4d282567a1380280042a9091e80b24264cc4b71, 0x57c66d262a14240750c2a605e0d40000c8ce88636d6d8e15dcf720f3e69ad2ca9d32a0b48526f00c0b400467056082a520757c4801680042a8f51ba4230c1b80403401c0404917042c40aad0ea75a0400023d0100d01f043, 0x18734bdb91754618a0b9b280cccbe95c71a0f8001f341e734bd9552d6e45d883b110ca81b80001919cd58092a2571b803500003233a218db5b6385773dc83c16d5a0127b4a282b8e60d46299505a000f683f2900aea52bf, 0xadb1c2bb83706c3a8f682b04152903abe240080001a54c67a26a9cd2f60dc1f8407220f8c30c871e0dc0000c9ab0080914d736ea0c31416e2e34a88400000313183734a22cf44d51b021c1f01229ae6d909860c2dc41f800, 0x6e00c815a63068eb40915529adc5cd986024000de9841d49341941d0560000620f2f6736010354d6544ae0206e00800000c41e5ece6c0206a9acae1513d0081980340400000617b39b009078354d6544f9a9d4b319d10c6d, 0x8d0a11168c24265449f4d505a5ed10c6dadb1c2bba0f3e88ac8526f00c7b6ad1454c622dd695529ae6d9087400c000061f68cf1a1421ee45a0b410501a05354612132b85ed10c6dadb1c2bba0f3e88ac8526f00c7b6ad145, 0x5600121005010960051eb452069c4c1d34a68dda0200008e11ba1500a0212c00a016408f70064889360e81200003233c685087b91682d2f683c611edab484ca281227c54430806720555d6b251200180000c8ce7b809061, 0x4b0028109860dc0d4d5b3f04a1381a8000180d41a8002b8654188350008e11ea4242a8dc908082cc8c03f9f74480ac1682d0000301682d0000b67f82d0013f680cfea046f60e95c32a0c4168000180ac158002a868cc3b6e, 0x6e2058ccb910620d0080004840212c00a0200c4091990200010aa4247a6180425801408409020720e6cf40c86900480023d42a8dd210084b0028189860dd56c9082005a0d5fa9a3056ed19f9e81dad201000042a8dd21008, 0x560011c24247a8dd0a808020048103910dc0ac610923dc819098d342c0ec0ba4964a0400023d0100482181f0560011ba154848f4028084b0028aa80e72061e0e80635602cf9a590400000613e0240012123d01096005010, 0x4dc881c7b310680ac0023742a8f521005010960050103266560e987056dc40b220722db81a0d865c0400024247a8e11ba1500a0212c00a0206560e987326049c894d2aae3cd19f3242a58059021247b9220d302e1e124b24, 0x83a718c382b0240cdc7a6e2d20b4059174602301881f0560012100b0660212c00a4c6531b312b6ba0c40023847a8dd21012184248f720642634c0b890492c94168004848551ba3d00a0212c00a32b074c39930205306f36e, 0x10960050101bc5313182b7686180337033252d98b900680180023742a8f5210084b0028082632980adda00530f074031130165ec0901f040e41a8b662e49b8992306ba0644e8060008dd1ea15484040a600501096005195, 0x40248f720605434c46b290560011c0e04e0438f71a205620e6acd77defda6fcd905936c154dc054000038650560011ba1530e014059133d2d7c100004848f509b3f18556c058190000212c00a332881c40100009090aa3d, 0x580c40023d48483d1800b1847b6ad068286cac65155058cb04802c0008f52120f0d050d95955658ec84f0dc6040b00021547a8e11ba4200a61e0e986010960050063087ae7e0eca3e370b28343063e99b8194369cdc426e, 0x42630889a086aa0d4002427109cdc533cab40c40023742a9091ea38010960050063087ae7e0eca3e60cb2b961b80401a0fa00a06415a1b48ae4d373886689cc189ee0167a504361056000042580147ae7e0eca3e3e802949, 0xae586e02b1bc13876b4c30f07418a6e06acd81b8923dc818150d342c2359482b0008dd1ea154dc61c029133d20d83a09b06e0022b22890354aa9a3a3de02eada1d4dc725af8360008dd1ea4242a014c3c1d01096005273, 0x8dd1ea154dc0212c00a296328c21eb9f83b28f98300a61e0e97205402c898206becd85e8310008e11ba421247b90317005434c81329ab4235d802a0008e10aa3d46e908080084b0028031843d73f07651f2ca0d0c18fa, 0x3d73f07651f2ca0d0c18fa00a9b9103941b8d30768194369901541d0166ac908190008dd0aa4247a0212c00a00c610f5cfc1d947cb28343063e802810056328a5b884dc0c5dc0dc66cd30768194369901500b3927a5af82b, 0x8209b62143a39f02e1c02a3ad4381894b742534641796980c40024247a8dd1c40b82d56e7e0eca3ee099f21b46033d2a9db02a999c189a3e029c728550985616aaf90920c40050ba180a80023742a8f5210084b0028f4184, 0x46e855210084b0028c21eb9f83b28f9831f40160e8ee6980b06e37406a0011ba4242a8f4042580147a0c21eb9f83b28f965068014888bf7c63ea013c23bb0ca80d03a0941a83d08a150d1e19837ca02c909ab83a6edf59b3, 0x83a6acf992152c02c491ee1a61d03988b5fa321d832911a0640023846e9090aa3d010960051e83087ae7e0eca3e5941a1831f40140c831184248f72062e084c69a161164081a9c04e6e099d868190ca5d089e2aacb00c800, 0xa3e60c610923dc818b82131a68583a1024e63f19da6e6521a046b770620011ba3842a9080298783a0212c00a3d06ac9080b3dc1d03988b5fa0ac0023846e8551ea42010960050063087ae7e0eca3e5941a0050567a00c987, 0x1ca1401d8004709091ea1546e0212c00a00a61e0e83101644c890350fe7dd122733087ae7e0eca3e60d9d83706ccd85e8370008dd0a987010611078740e6c581a8004708dd0aa3d4840ac0298783a0212c00a3087ae7e0ec, 0x3df56d0e9f812c8680e26056889a353591ae58c9e88f5f00f0001f60093692c4e27df39272a519d08cc2dbe37c8f3c5f9b202704e041e33caffa049d2366f1de33d239c04c0023747a8e11407f3ee17d331ae0781b174ae6, 0x8851009b00787c01c0000707a01c0013a2f82bd8483d0000322b1ee101206a95538b7564f7d5b43a7e04b21a038981081f044d1aab91f708aa3d06a3907aba41e1388850fc9b85d87c0f00000c8ac7b840481aa554e2dd59, 0x3dc20240d52aa716eac9efab6875132743e15c91c83005e8344b21a038ad08fa65026250caa59356808ae0222222fdf1be5134980930492f67dc22aaa03c88e3528f6ee3719b0ca1741381e3a33cad94cf3e62c6d659008f, 0x45033c7651f784adc0399b0ae0755c2d549c6780681e74c01c0000c1867e1080cf3ea8f0f84563dc20240d52aa716eac9efab68751346a43217d0121a56e01ccda8157058022a8d00e000061f84207d867a988acadccdab8]
private def c_0_3 : List Nat := [0xaa429ea9a8caac46cf383709c329cb0dc07601d4c0d2478628170070008dd2123d4708a03f9f70bf56d0ea6619e484038d21875311e2044f601c0023719f3f07651f00eadc0a99b00e0011c2370fe7dc5fcfc7caf8d2a89a, 0x87c04c0c0007eafe8b23e336d0bcdb9c87b2f000c3c23a4765e58130008e11ba1547a90804258014610f58fa804014888bf9f8f08eec32868f0c7651f30661e0e8eb796766204290560c40591322556c9083519f204eda66, 0x2426ad140cf3087ac7d4022222fe7e3c23bb0d2190183af0a6200eb7963b28f98372ce846e26e698cd02701507666d5ba461a4088000084b00280291117e7ae7e3e31f5009e11dd8643b28fd01a0741283507a11429f2d0b, 0x7645541100046e8e11ea154840160e8084b0028c21eb9f83b28f9833dc1fcfba244e6088651556980ac6e022000031cb91a326d605e90866c0ac002154709091ea373dc02eada6690354aa9a8caac46cf380583a0212c00a, 0x1b0530038223467cc90a96016408491ee48834d32171742535d90dc11ad319a32c1f80ac1601900000c5402b0008dd0aa4247a5306c0084b0028c21eb9f83b28f9831f40160e82241e21c39affab51187e34c5fa37045b96, 0xa3e60cc381905ee84a5805204740909704605e8d1912116e21a89c90600011ba1547a908030080e683d2c00a3083e8a696964a8c04810275b5681780042a8e11ba3d48401804258014610f5cfc1d947cc18fa00a0d0b2819, 0x29a321ae971264d6c1800046e8551e80800c4492c00a3087ae7e0eca3e60dd0b512e22d01880042a8dd1e98703201804258014610f5cfc1d947cc182f7420c1220ee4c85c41800046e8f50aa42010960050063087ae7e0ec, 0x380c910d8350008dd0aa384848f4c3806010960051843d73f07651f3067b83f80b2247dc90a243469919a0c8168d441880046e8551c24247a61c0c8084b0028031841f40c0f72280fe02c891f7ab6485121d043a68d32031, 0x47a8540c8084b0028031843d73f07651f1f4014181431960c41aa204c884d22346184378018be224d4c180008cc00c660030008dd2121547a02039a0f30e960051843d73f07651f3063e802b347043b46c0ee33252ca4b46, 0x47a908018084b0028031843d73f07651f19650c02a13488309a19121683206c3510060011ba384848f50a8060101cd07a58014610f5cfc1d947c659431f401537220344c890dc463e6d18048de0062f8893530060011ba42, 0x47a0141841d03201804258014610f5cfc1d947cc19431960dcf707f016448fb9214486ad39b361942e9a90370008dd0aa3d4840212c00a00c610f5cfc1d947c6594300a0c20e81930600d0da73460cd8810fc06e0011ba15, 0xaac46cf387f3ee89139a2843a610f58fa8044445fcfc7847761a4323b629df2be34aa268678377863b28f98366c7a40a836336394c138848c1546c0d25aad314c00d30c081cd14d0400011e8ca174d481d80046e8551c242, 0x47a9081b8050610740c8084b0028031843d73f07651f3dc1fc059123ee485121ab4e60ec100bd0780d99db881b0080004661d20f0002374848e10aa3d010960050193dc01889005061074059213560eeada6690354aa9a8c, 0x3e65c881009356449a91326302401589e6a6c84a68190008dd1ea1500c0201007341e0dc180194b0028c21eb9f83b28f9831f40d8a6955742c883a0370009091810241ec941b09006c0012123dab5119d68360008dd0aa38, 0x7426180180046e8e11ea154840212c00a00c610f5cfc1d947c0c82002460d0dc463e65c8e800935600c8903b72cd486e20866c00c0000c2a0080002374708552123d010960050063083e8028190610741020f0e60dd0dc46, 0xa05c01c1d05e0c10d9f32de024d1835224d44e48030008f52120f4600d881155ab4c91d608b0600011ba4247a8540401902e960050063087ae7e0eca3e080091831f400d18036204058a69550669107e27366c37065b78, 0x2428900bc1d3569cc1db7766c370018004708f51ba1548400c3f9f74487b805921010960050063087ae7e0eca3e0641001230661c189a34c8371ba0170008dd1c23d48485404258014018c21eb9f83b28f819040048c18fa, 0x44817d331a3518992ab11b3ce05c0a86c6e86286e0d20620654c0340246640800f3d00e96e00f000cd19b8ed032000118275de05c0023742a8e11ea4200c0212c00a3087ae7e0eca3e60c02819024080019ee0fe02c891f7, 0x8e11ba1547a90804258014018c21eb9f83ea010052222fde11dd78600ccac1d3770d2193e57d66ce0826d87473df18eca3f40681d04a0d41e8450a8160aa8741f30e64cc18cf3dd2051407f01645c895523ef56c90d53, 0x2040180021547a8dd21005010960050063083e8f5cfc1d947cc18033266560e98701e83c3c073020308492133da8593255a1dc0b00b8030009091eb341b832dba14c6f0ec80b0170008dd0aa58014654c200b22e4498b810, 0x8160aa8734d3d0e58a18cb2ca0d40c80047a9091ba1541e308f6d5a124859098084b0028c21eb9f83b28f9831f4014c99950f1074c3a641dc05c160170011986b00f000908018050109600551da3e3b0f581a34307490854, 0x8e11ba154848f40b89240c3813810e41e309099702149bc859f24187b404258014014888bf3087ae7e3e31f5009e11dd8643b28fd01a0741283507a1142a1a3c300667cc1be583a61cdda641dcfacb89b38209b61d1cf, 0x14610f5cfc1d947c4921641e308f6d5a02e84c0ca730461a01014300603c0298700e1d06432900e0011ba4247a854040034b0028c21eb9f83b28f99f3063e802b7703498c65bb202c534aab787426181180066cddcf401a, 0x46e9091e8084b0028c21eb9f83b28fa0f00603c610924267b50b55a02e065398fc04650c1000704e9b86433b00e0011ba154848f4040034b0028c21eb9f83b28f99f3063e802b94742530aabb204e0012123742a8f404258, 0x200011ba3d4848540180810c83d2c00a3087ae7e0eca3e60ccf8070164491800c28632cb28170341e0080070008f4a5949410c2c0b8004848f50a8050109600500c517074060000187ce23145482654b91ab72c03000215, 0x30f0743a0030102192c00a29652539b21488d0c640170009090a8084b00280b81a3320640819430c0400024247a0212c00a29252c018864dc689908190008dd0aa4200a0212c00a3266540841d44061cca017000cddbc0de, 0x83a5ec0380310c83c07b31046911a30270008f50da4964408c0021546e9091e80530f0743a0070060204320f01e960050170463206c38b3d06acf9b8c644925980170000160e8084b002981b411f808c0024242a8dd1e805, 0x4dc880d139b194085a40ed032719320ee68c064002420060204320f00a9600541d0465ed223460320012123742a8f4038030102190780f00a9600518730c1d00ba6e4400641384e1dacc18182348805c0024201096005005, 0x9c3f181b0513c0b00023d48405c0c80701c00c0408641e03d2c00a38c09dcd8c82d2d21181024883f129b2464a0ac1380047a8552120f00a0212c00a19452cb88d81dce2ce008b60809c0024247a01c0400301e0152c00a, 0x648328a5b410200011ba150109600507832a014b81171140640023d48401c0180810c83c078054b00280b80e03209e0e97b0583206c39b296084b9373356e312482364a2780b8004840212c00a00b074bd80741e00c07b48, 0x1e911268124a7118c39c610c83d2c00a0f00ac073250320011ea4242a0180800800667c02a580145c1181cb0184640b8004848dd0aa3d0060204320f00a9600519f28632cb28100f605cca87883a064814464883b929a64, 0x7640b4138004848dd0a8084b00280b8fc32a01c0180f30e3b9a40190009091ba1547a018080070060204320f33e03c02a58015074e301701640aad44648894d26812032c90aabb205a05c0024246e8f50a80800e05c81003, 0x3561ec8cb574104c85d31e6600944f01f226c58038004848dd1ea150109600501732a01c0188641e03d181024880c80901904e534070230e8064002154848dd1810202e01c0425801400c07a440655680597b00c040cf805, 0x9f8f8c7651f00940681d04a0d41e845094b0f95e140b2f700a069dd026f0e1a0973ae446211bb3acfadf61b30120011ba3847a9090a808006018cf80f00a9600520f10c01c0801732a5ec0ca1b88c7cc06172204740049a1, 0x3d73f07d0052222fc738090120027e3e31d947c02501a0741283507a114268500944a0a9f9beca1c738048009f8f0a011dd786f8c7651f00940681d04a0d41e84509a14961f2c0d0266edf59b37e6fb0e750e01343404800, 0x787074ddbeb36704136c3a39f02e0b04c3b629d2f00f0aeb2c8b87f3eea153405f5deb50140b9480040002154848dd1ea383dc02eada6690354aa9a8caac46cf38cf4786281700c0008e1210084b0028018073dc02c909a1, 0x1a4a60ed8a77c62691455b43a9983f8060ae0756aab401a5dc081296c2c20ba9244460340021546e9091ea3800e7b805a28ab6875330cf0183494c01d4c20212c00a32a00c909a13d63ea010052222fe7e3c23bb0d2193e5, 0x8189b62143a39f0e20f80d1ca8680a85a0b2dd17991901a0011ea3742a9091c0050109600500300e7b8059213423e8ca9eb8044445fcfc784776194347caf0e0e9bb7d66ce0826d8849561d1cf8700e004c1f81845c6780c, 0x4501fcfb85f7e107912c16362f3478a050a6131698100008f51ba42470854048084b0028018073dc02c909a13d63ea010052222fe7e3c23bb0ca1a3c37cb56d332280fe7dc2fa2400c67cca91783a61d321bb346facd9c10, 0x2222fe7e3c23bb0d21918703075df18097f48960b1b179a73ceda5e88044c5380f020c55800a90200011ea384848551b80530e0212c00a00601cf700b242684f58fa8044445fcfc7847761a43203075e148eb226f8eada66, 0x12fe912c16362f34eda5e4ab1081c44083a6ac8998614ef944d228ab68740319f01e138650ba0204a40fb57634cc4b28a902c0e591b132dc48d2e0100008551ba424700212c00a00e7b85d04e00602c909a13d63ea01005, 0x30c3ea011dd86556d332280be33ccfb57026d04798f447892869191052a61ceaf12d80441241e022000651e86ae04c0021546e8e12123d0109600500300e7b8059213427ac7d40200a4445fcfc7847761a43230e060ebbe3, 0x3bb0ca1a0a745156d0e80633e03c083300240800fb5a6ee535370c86bad057e132196044080004708551ea4246e3213714d00c01cf7119010960050052222fc0180b242684f5cfc78461c75bcb0fe7dd1241d4e66ac0c113, 0x2270740c0eb3569ccebbcb852fe912c16362f34e7c1e0201d40d99b048055bb919052bc40800042a8dd1c24247a01ced8030107b80592134261c04bfa4b0028f5cfc00a4445fa2582c9783f9f7449075399ab2263ea013c2, 0x4709091e8100109600500300e7b8059213423e91455b43a03c5a12b392cb80901f01cd740700047a8e12123742a0240425801400c039ee016484d09eb1f50080291117f3f1e11dd8650d1f1a280fe7dc2fa243b6018cf987, 0x5c2398768c81b0bec3f0160008dd1ea4247001d2a805010960050033dc02c909a13d63ea0111117f3f1e11dd8690c8ebc42070f95f189aab69991405309e8682485a5ae04c0042f7fa28912bfa02400132187346dcc08800, 0x44b10214c16820280d8bcd39f078098162322f4f481a0220011ba3847a9080180800e7b8059213420612a8054b0028f58fa8044445fcfc7847761a4323af1081c0097f4f95f189aab69991407f3ee17c0300f5e216825a04, 0x42a01c3f9f74487b80592101000c0319f00a960050114e68220e9a3770da08c8110008f51c23742a908048084b0028018073dc02c909a13d63ea010052222fe7e3c23bb0ca1a3e30fe7dd121db00c67c088181d6fe8091d7, 0x46c0100023847a8dd214fc7c63b28f85800940681d04a0d41e84509a14f95e10cf3dc8a03f9db0167deada24af28752c89d0247184b987804444eebc3376facd9c167e6fb0e713fa1c0aa05a7332a6adb98040008e11ea42, 0x85e044002384848551e8100120212c00a00601cf700b242684f58fa804014888bf9f8f08eec32868f0df2a557c62683f9f7448018cf80f0227a0d5b4883a3206c2643767f8023eb2ca6cdcdc102969b44fc4287473e1c41f, 0x8650d1f1be545156d0e87f3ee890eda5500ce6d3732e04007dad9d04e67480c3fa704044eba25232f3621440852ff6081cf0710798d0a902c04c08800022048d81b144f058c22496f8044003fa422924c237c024000db9b6, 0x4db03605c3a880780020004709091ea1502001cf7008006018cf80f4b0029a41e81942e8089656aee588c8110009091c23d46e8540425801401cf700301e041a40ba19403802009016484d09eb1f50080291117f3f1e11dd, 0x27adb4bf157374601d03814dc038002384848551e8084b0028018073dc02c909a13d63ea010052222fe7e3c23bb0ca1a3c37ca8a2ada1d3b6018cf80f02003802011190360ff1657360840fb5a614740ddbeb36705a0825e, 0x1276d2c00a006684f58fa804014888bf9f8f08eec3286829de1be57c626aada6690354aa9a8caac46cf3a2843a17d1219f1ca869068150d81240e045084678382d54c0aa94da8d3220500f1602b488d4092823e99498306, 0x1e0011c2154848f4040073dc0340211200c60c0180b2426851455b43a1fcfba2433e03c02a580149b9321c983ad68d5965770088080004848551c23747a0180400d00860c038cf0183494c2553e01fcfb9ee01648542a68, 0x3bb0c8083742b0081f1be5ab69992a89a3b70d053a2801c15d6a8493e0f0c3f9f782c55cdd3eb0910309faf90200011c2154848f4080060100340218300e1fcfba243dc02c90d5b00667c07a58014740d5a73770e0811143, 0x4840212c00a00601cf700b242684f5cfc1f50080291117ef08eebc37ca03e0e8103766cdf580f0008dd1ea384848540300801a010c180900e33c0199f018348f700b24201407c1d346ee92c00a3427ac7d4022222fe7e3c2, 0x4840212c00a00a4445f80300c67c03a553dc8a03f9db0167dead921448998d08fa8047ae7e3c27caf8cee89a8690c8538090187c0068043060382bad509203cc3c1d030fe8d5a733ae89423b77884080ac1d65f200c00238, 0x1c008060040980080000601402002004000038012220040000717e01c000010060140304100e0000188300c00002005006004008000073cc028000073540200047a8e11ba15]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 666115 432800 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1518 97 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 432800 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
