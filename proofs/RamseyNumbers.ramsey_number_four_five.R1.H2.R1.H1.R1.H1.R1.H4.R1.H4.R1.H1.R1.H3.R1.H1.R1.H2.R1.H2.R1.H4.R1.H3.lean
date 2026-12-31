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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 1581345) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 746529) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[1,0,2,3,5,4,6],[1,2,0,5,3,4,6],[2,0,1,4,5,3,6],[2,1,0,5,4,3,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 255648) = true := by decide
private def ptags_0 : List Nat := [0x5e2710005a27101c01728b1000f18b, 0x5e671000526710005e471000564710, 0x5a2810005aa710005a871000568710, 0x526810005e481000564810005e2810, 0x5aa810005a881000568810005e6810, 0x5e491000564910005e2910005a2910, 0x5a891000568910005e691000526910, 0x5e2618005a2618005ab410005aa910, 0x5e661800526618005e461800564618, 0x5a2818005aa618005a861800568618, 0x526818005e481800564818005e2818, 0x5a2918005aa818005a8818005e6818, 0x526918005e491800564918005e2918, 0x5aa918005a891800568918005e6918, 0x564520005e2520005a2520005ab418, 0x568520005e652000526520005e4520, 0x5e2720005a2720005aa520005a8520, 0x5e672000526720005e472000564720, 0x5a2920005aa720005a872000568720, 0x526920005e492000564920005e2920, 0x5aa920005a892000568920005e6920, 0x564628005e2628005a2628005ab420, 0x568628005e662800526628005e4628, 0x5e2828005a2828005aa628005a8628, 0x5e682800526828005e482800564828, 0x5ab428005aa828005a882800568828, 0x5e473000564730005e2730005a2730, 0x5a873000568730005e673000526730, 0x5ab440005ab438005ab430005aa730, 0x99062010910620108906201005ab448, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x9c46201094462010b9462010a946201, 0xb4c62010b4862010ac462010a446201, 0x91882010bd862010bd462010bd06201, 0xb1882010a9882010a18820109988201, 0xbd082010b4c82010b4882010b988201, 0x9c4a2010944a2010bd882010bd48201, 0xb4ca2010b48a2010ac4a2010a44a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd4c2010bd0c201, 0xb4c83010b4883010b4e42010ace2201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010b4ca3010b48a3010b9ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xbd0e3010b4ce3010acce3010b48e301, 0xa4a230109ca23010bd8e3010bd4e301, 0x9a0c4010920c4010b4e43010ace2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010bd0c4010b4cc4010b48c401, 0xb4904010a49040109c904010bd8c401, 0xbd504010bd104010b4d04010acd0401, 0x924e50108a4e5010b4e44010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb48e5010a48e50109c8e5010ba4e501, 0xbd4e5010bd0e5010b4ce5010acce501, 0xa4925010ac5250109c525010bd8e501, 0xbd125010b4d25010acd25010b492501, 0xa4a250109ca25010bd925010bd52501, 0x9a506010925060108a506010ace2501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0xacd06010b4906010a49060109c90601, 0x94526010bd906010bd506010b4d0601, 0x9c926010ac526010a45260109c52601, 0xbd126010b4d26010b4926010a492601, 0xa4a260109ca26010bd926010bd52601, 0x925070108a507010b4e46010ace2601, 0xb2507010aa507010a25070109a50701, 0xa45070109c50701094507010ba50701, 0xacd07010b4907010a49070109c90701, 0xbd907010bd507010bd107010b4d0701, 0xacd27010b4927010a49270109c92701, 0xbd927010bd527010bd127010b4d2701, 0xb4e47010ace27010a4a270109ca2701, 0xa49280109c928010a45280109452801, 0x9ca28010bd528010bd128010acd2801, 0x9ca29010b4e48010ace28010a4a2801, 0x40b4e49010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x67400000664000005fc000005ec, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x89c000008940000088c000007bc, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0x9ac000009a4000009940000092c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xcdc00000cd400000cc400000c2c, 0xdd400000d0c00000cfc00000ce4, 0xdfc00000df400000dec00000de4, 0xe3c00000e2c00000e2400000e0c, 0xefc00000ef400000e6400000e5c, 0xf3400000f2c00000f1c00000f0c, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_0_0 : List Nat := [0xe7800af8150aa4b67fe788d441e4e740f6dd1717e07d1001d875d0001801f40a08b39e0054d21ca3b1fa62d8003b0ec7600269468d440bd200076269340148b61d8ec00ae6043fce, 0x3f8b72995e82703c85a4ed295a3a66869d50e8800ed4aa5000ed49a480152af6a9583e9c4287b2a00d4eab0efa80eaf14c8c66571d94c864728003b6974a00e8b40c00fe7d00fe64, 0x4e740bedd3f800ed83c1800ed84c2000af815096cfe2456aa70f94c40390adc82078aa9c3da41ba272f1c967188181492593339cfe003003f29d20073da06007ea74db3a02a74a64, 0x36c97a4003b1309800c0aa5a00f8e05c31157ab54e5186996144e70f02527d1e880238e70b8608ef498143a20007ad5ca2d0c0d677cf0073fa257c0e0943855496fa47fc260d0a1e, 0x5ad2cc898ea0031029e9800fa84e97480181549fda00fe781a38170c3d62bd234171eca269c503c5349a707dd2003401e7fe781a3818c0aa42ea17a747a0f62614e8cd31a2e1642d, 0x6475fb161352d5ca24110606b10ec800ed60ec000ed5feb8015ab5031aa6b363711d1bd60024d383eea800f690e724d556c4b343a81f3ea10ffcfea001a00fc3f4a93881474e9543, 0x7d653118a07211918c6e410498e5c2b72040c8ae72621c1001a07fc0e09438554e1306854207848b856ad40c6e9ace086dd4997c7c9cc1000ec4321800ffd610573b3d600576bc84, 0x201a0b8ae5d3da28271414d9f94006081e7fd4e9b55b3ca50283a5eb60f59b4c268f0ba1d86c706003b6bb0a003b6b7080054a15081e16ae0c69ccaf4306003fb43ad81c3a8704a9, 0xb8608f15699c81a004e35526691f3b5a606394702e188aeb4004c21b932a005c2b56a3a034702e187ac548068573d84e4c6a8e800765d1ec743a0003c52b856ad40d1c0b861eb15, 0x3250c74004b2a9a00fea01a3818481ef9ca90bc54e514699fdea5e7b7546fd1068e80182c1835520f3ff5b295daf21509d70f762c362b2598742da197f2ad549eb4d2b27681a3925, 0xc40a052ddc1800ed6fb7801536c221226f3502db0007b487395293557507444244de6a051d000ec4422003a87b48739529355259a00f034702e188a9c9a63a3ea603fab1f6aba228, 0x3da439d6c4b0e80dabd6a8728b53f96d31ab007383e693e9fcacedd680154933da439d6c4b0195205b7db8feb5ca07c1abe1ceac00aa499ed21ceb60eb0ea1c1e50007b487384884, 0x3475800e1e73a4d0b8130d144fd090b251d4007383e6aaed78fb61ebf63a2005524cf690e75b12dae0feb6bb5e3ed87afd8d700154933da439d6c4b0e943945a9fcb698d70015493, 0x8fac8e7dd004e0e273eb4765a2c0bc99fc0eeb003b6347e8485928ee002612d0bf6c00b8568fbb400e721270aab62a538e1ea1c4e7d642ae15a5d283f65c120bbfba8001c8d172e2, 0x9c120dca10f834fbd90027d207b55337041faed78fa84ecf5c582eec50ec20f351a659d9000493e7b5528631dd0c382385807c11fc1ba2935ba28171f7058200395e8f63706c6f38, 0x5c2e473df001ed21cea487e9587a5e233028cb911ba2956ae473de003b5d6ec39f74009f482abb205032d5caed75860e0cd0947e561be7d150831ec8013e903da4d55d9132c8e0ed, 0x50e0d7026c13f46e507b51c31820027cf690e724d55e0eef7fc26a2261d42244262050296ef7c01359b11fc20002819d9e0001ed21ceecf77bd5daf1f509d7ec77c48a135587b200, 0x32879fd1f48024e3369c1a8dca1c180153d50f288d5359b1b88e8dc18013e7b4873926aaece096ae576bac300923cdcd38750e0c9a51a260801d9efa7cf690e724d5406f09a88987, 0x572e41f1c6c05c79837c0e8007b480eb5dd15524f9d6c4b1fe9782a4d2b0400d70e8f690e7745426eca6ad5493b62a509d4ed09872a25cf7013d6c160c2e1b9760800a93460d9a8e, 0x75f3db72b6e1252600c0a85521e51032961542214460c00526941500261325a060032da9dc03006159000c00aa499ed21ce548ead896d5ebba38750e53047d4c620b7da1409872dd, 0x1333daa14171ab9f2b6e4a893820008c3c94a48999ed5171a9b7cfa5002925634ad29200118793a93a4958d2b4498015ecf6ac68286a1173e560505b0692000f2744ccf6a8505c6a, 0x62d5cbcfd68d5bb13170ddfb4a001f1229d121a91ae51f0d5c2fc238b4592a46800740caed7bafd8b0aa43c854208d1b6c49d287d823e244d4e51ab85f847168b25493005284749, 0xb0a4d1b6c223796ae5279346b4449800741e470311b49a52d79e2468234000635355a0563483dc8b4938dc5cfda5000740c0f2391b49a5018d4d568158d20f7249c6e2e7ed24003a, 0x728c706003e24441ab0024c740cb637a92442365f43b7d06674583dae5335b3cde7b399dcf800ed9fcd000ed9aca000edb6c18016ae5268d49f44a480074a90f032bb5e42217afd8, 0x18abd26003b5f91a001d0312615a65391a78b66ac1b83a86096aaf3535694263c0005220686080093548e8199fd5e0c1a8dc12340197d0edf33a2c1ed729b3cde733b9ecd6800cb5, 0x3b5d6e0003b5c126001d00d521e06600f07dcc5f13099cbdf51b7f4985295940fb54d4205a9e001abbf2be842031b42820fca00304afbf000884d72d2800cf0f9a5692034075ea4d, 0xe80678538e8003a061e2d83b2b9fd2278001e074035487819803ee62f96e4c2672f7d49a36e37fb9dc2ed78ca5b07adeb6002ea1f57e50400e0a3428664ca001aa5b2cc6aea00, 0x3f96d238b000e94ea13c3b53e06e94e0dd99000eba043722d32aa7549e2d8ed4f9a81a37a285c31157abd2285cca000f0573fa46d800220eddaaa005b72db8e86554e005529c0678, 0x9aa10000d1d29cf161ec75f17abc1e0c015daf62c003ae829d527821ad1c8aac58303b6c769a9a091078340d271b8505d1f7f499fa6f0680075d04e6571643539e3298750beb1399, 0x3f80074a7e8037427f1da12369cd169317a5ebe9fb1a8b1d941a008dd99380026135ec84000eba0a73c210ff6c48a84185b4e1fc000d1d7414e78c1a84194b4f857a484122d40c6e, 0xc409050880600075832629c1a7dcc65c864426cd328001d29c1b6e3ee632e93b8aa4f1b9e1dcae9bbe261ee07fc4ddf7d8dbc5b31dc1c7f0b2417c9c3dde58c1800edc0b6000edbd, 0xc40a143944c2a4f0887ab8cb6056845983d339461a6212aab910001d60c98a7069f7319721cd24195549e0bc678b47cdc059c22001941d29c1a7dcc65c878326480f891d5e1d420c, 0xb8a60f088d5dccd406b83422d15bb03c3e722f5e182d37ade4aa64bd501978210ab910001d29c1a7dcc65c8783264832a9850a21fd153396dea88000e94e0d3ee632e43c19324187, 0x1d00018180d0441f3b06800747853aa41a7dcc2632e43c1932400c444bc0a069a0c58cc55a8a05f42959901800060e94ea93c05c30884400075832629c1a7dcc65c8734ca656dc93, 0xa13f0542463a6001473aa18f038440016944a39315ed06e9e194c311442226d95388cc78005128e4c6eb410c7d123f22022640b1b72a7e895468f2b925d92b339e0004c268c062af, 0xa251c98dd681ed5eb43c070be854c34ce82c7f32842a97d9e00144a3931baa1429f4be866836e554124aa51ec73589220d300340442a8fbf9b82522a89a2565480256e333a84013b, 0x950dc0e8554800181a0c51ceb44260589a0602874f6301c1f592986ecac1c749e260000c4473d30003003c23404400289472637510863c0e45ec88fbf9b82710915a27800219107d, 0x23b7998d91e9b4a4f78a16da600060683144a38e874000601952d372c842288a1d02da7d140a58ca9000181f216980018060d062894726858980d6e8e8f0054c4c256a1071d1693c, 0x22b5dbccb5584c7e6b4ca394708340056e010031650369902933114711c80d96c800da2584444000672d0d52050f05266c54cca02e1d7db4c6d3c99199e2598b450e110003958879, 0x536400ab5b0f5a600a1d005198cb90d5ee500cce7afe399ad8932658d07aac7b8fc0200a1d005198cb90d5e7b00b10147369ca002004d50e8028cc65c86af3db95b273990d8f452, 0x999ce22c400801ca73993c47ef75bc44687579c44003d659acb31588801bccc56114468f831ade20072b65eef81fb30b65a8a334ea52789e864d900269ca3d65b5cb08f291026499, 0xa3d10980d26b7552af6ccac0a734331072d9001d05f2a629cdb2000639642886980018061d396428800dec0200062a40c11078368740729805029cc65c867b57c413401339d1a6d9, 0x88000180600d70fad30d0628f44260349add54c40e82f95218e698074c278071ba15300006018035c3eb4c3418a3d10984d06cadb80522a19462735b46200006018035c3eb4c3418, 0x70cc07c75784f0c2f0003495824bd800e64595370e92f002ada22288800180600d70fad30d0628f44260349add54a60f71095b700a45519c4d6d14c002b8740a4a90ca3052154425, 0x518b827ab42818000c032a4035c3ee2fafd869868300da251c9a4c68375b298b095cd2907860e560597a19a23835bf80200ae0bc2886c18028f4426375a11197cadd8746dcaaf647, 0x518b827ab4281801d1364622e2638090dcb2589695200009f1bad04b019306c8d344486e610bdb91f270e22406001f2432bc1eac50317d26000014b00dbad0029cd2a45689b0d72a, 0x97cdd7a076c800894a90c3c661ba2cbc00c95f0908900a4d21bcf0007384e7259a88bc1e4fb6401ce51a184ed300738d21fb09f717d8eba6000014b341ba7c018195298029cce32a, 0xc40a25e000373931876c8571189a5e62dd972224e437126dd3738db86ef1d773fe3ef1bec95b327c1e113dbd485189de0d9001acb0b37800019ce009f4768269815b319780e59085, 0x6ca4006cf031f717831df5fb161b1112956495d980a73a121a54390821690006ca4006cf0361e5f83a40143d2b4291072bea40019e9001e1e5ea3430e590851084c14d19511a9000, 0x8194e43b7e86dcd9c5f5fb161b1d953884a401496950300019375f0e50abd03d2001d01da110800e8057454bd58ed08d900019b2cf4800e9028d9ed09b2180118d8d1030001948, 0x6d9273800cd2a9dad03566c003b2bb433400ae21872c83ea8da66b8d460deb22d1713c3b681f12a2422ac5a26ee84872a3386664015c3ee2fafd8a45840aa3431ac73185e9bf2800, 0xae21872c8cce7088d0ce9a9a79e8f8bc5507cc80070328967800913e08b3a0095cb05f9c00032b8861ca15907dcce69049ecdf40ac6867a41645f09e70894a90ce86619a26640095, 0x3ee533205cd8ec88aa764ae586755003335c3eb40f99c64acc499f36486572c1a850ce96cde561b9b0045e359b2b67c007c68666b87d1ce710a6a3607a2e96121bba0b14f96f3800, 0xc763f2593ceb28483586aa80001032a82b9b686af0387a5cbf11896ec82584c36637278ec963c0c000ae648996b7e86dda2a58ec9a8280083360090cb09a28dc6d3679900018035c, 0x58af0b65a21a752c1e0528d642561800d917121b986c300004f8d0030575781c3d2e9b88cc53f2f51a92aa426c8bc60486e652c6a7542d559f158ac0035781c3e231215a59f0638d, 0xb3da6ce00ae1f717d7ec58642d0cde733e2465324662a7de6c019f8d1a73e0095b708b9c0066d69d02b44736003490da39b00570fb8bebf6187613530c006cae1f187178c090dcc9, 0x3342b0c3ae1f717d7ec1f2c39bcead95643e82d16c00ac0040c7c6830f379d6432849211abf0595c3ee2fafd8b0d8ac96bb3d07359cb4bb0c2b6e819dbab6000040a454ada40166, 0x3eb0e42b62567467178c431f624648aa579c02a8cde25392f5a395e812800d061c86b87d3e32990241ac5e32fc358b2572a6d9292cdd55c4028b43c255424e25003a04a5a1280001, 0x6f1214278002842a20a5a840196c5af3ae24ec45ec2a10065b42846cc6d39a4c5e97afa7ec6a2c765420009a33dc6e78544e0945bdd05a10f751bde5b0ffbf3c0000c01681f2b15c, 0x2c2d8004a3c5b4fb98b70572e4449c86e24db96e69afaddd3cff51df54ad953e093f8478001280c011da08f04690d249a33a214559d0422d0867800004943b41018f12180110d884, 0x251e194b61db6508ab235240c001db28894955f4086b46c801956d3ee62dd972224e437126dcae9b9c3beae1bbc4ddcff8dbc6fb1d6cc7f0725c2c993d5643630d61b461205d4c9a, 0x123f108000aeae96780012b2da1030047682240a747a6d2920003b25135ca0142119bc489b81505960362f2886ebaafb02bb0b2d4621240032da14e68b17d7ec586c765250000206, 0xae244f8062b9830efac56331d90c8e4f3ac716892049c00018039625120f8913c62f28c3ebf62c3874e394c18ac663b2191c9e75942d124089000489f108ca15e7466fb4e0005a35, 0x7dce46a1914d999285c58d843d787f62c564548009006009f12278ae27194c7648af3acb7dda4663272c7d866a178e60e8569aa44e1e9043d2c4c4e0004884729b0d517650000278, 0x3007a62961e1f87ab105ce944db85daf062a0504c82d083e532685b8c03f164e0000c0124270764441529cbb8e1aa5b2c363b206a39a25190c172400053c46180019b8158ce8945, 0x416632f6e49dc40d730fdc22d76bc188b23d65c1c00014e1f10448b69f73197b724ee2150370ee574e2536e14fbbd46f152310f6b753aab2eb557acb28000c245b4fb98cbdb92771, 0x6f32c7e597c9614d15028783ac544a962c36384c80a0000a70f84d245b4fb98cb9110406184d08707c3cbdb10700360c4f71f991b4d80050db0641ebddb000245b4fa3000a70f84d, 0x622991516388da660100120029c411f00d6d3ee632e446541d8c436c22c9a057bbe07e646616cb4a58a028261e623c515331b0140048b69f731974e004f8446541d8c4345935043d, 0x1f805c0b07c5b4fb98cb9109f210799056cc2d9694b140c8167a2a072280a0019138367a028000206245b4fb98cba71047c223289b076322c0a627bbe07e646616cb4a58a0283c1c, 0x991cc0c001ddb4fb98cbdb92771220540a621ec84744de1dcb894da7d46a5535b66486de288fddc05000eeda7dcc65c88017bbe1c03f02b7886e8342682eef2693268050003076f7, 0x99920000102c70776d3ee632f6e49dc4883d659640c584d3e42e3f77b589a649081800018e1100c3a26a9ae41787818000c00c7243150ba994611a050c52286310cd2ab8b0c8eac5, 0x3ee62dd9749dc40d7802936e574bbdc00a001d819ee3f00ac1f0058e5b4fb98cb9124264a050daccc148a0b65a63450867b56121124e191e80a00a1ccce726621d0693d448002e0b, 0x7d0a127d36edc487749c4b2e06ebbc5ef0594500002b070060667c44801a09106920000c028072d6f9acdadc06cd15d10911f8001807cb5bedd4b51054da858c894debe03000776d, 0x589b8db2a4b04d0ab71cadc01d0caaa8015cc39f71590c66394c003118202a500570fa057d181a0598645c307c198918e9c00017345706a45160002804747c489e35631555b6dd87, 0x300a0124224b28acb5be6b36b701d16a28b9b514000622ab87d4581490014e16727178c644b6a5532a9ba5f5b86034e179820db2e951d4e8f27f370787268a2800ddae1f048c9, 0x5890c48dd578a16e00060fd140500a2f034b0aa70b3178c294b721374e162e12189046dd57a155a199f1d020136e4fe509024b4e5c1752800180568245109c000300b9a2ba21228b, 0x489882325a050c1029143195e43528014b6d1fdb927714501402595b989977abcafae573bb5c17c00065b4fb878bc07a67c08c96866e143195e435f002da7d909ab0f17c416cdd38, 0x295eebe2ddb4fa01580fc0a64620ac1e7c320001925a050e0a29146755e0821b19880006295ef6d3e8fc0a0168244c80f92d028608148a18caf21af8000c1f81402a5b69f57cd0, 0x45484c88ba5857029c00a95c0b01f814f8089c398865b6eabe2f1910a182f3fc19d1213e391c545db0c8fc000c00a95603f45016da7d5f19242b73567445870462270436eabc5064, 0x1f96c8996b7c8ac36e14f6317d73200123ab35570fb8bb0f5fb05b000302208928fc000c008154ab03222c7e88301f33b011581400644e22c02a55822a423f1145cb66e730fc000c, 0x2c0d13cf57a05e8aaa4b0743cf65117cbacf0e800020f1f9f00005008ae3833728fcc8063e1133a64000300a018bc600c44489b8493892ac4865a4b2741410931f001359b0180c00, 0xb7dbb5f85c26b0900006990024ddc70d867d5db1d90d91a8e689464305c3a0032014f8e524035081d63eac1a003e16c3a7c001930387e9b1c5ac83e8040cb002a4508248bc6604fc, 0xca881e0000c72700ded85ce73f931d05800190be7e1d000064b3806afd902c1cc9a7c86398d3b60f00014020d412d41e3f068000a01320343ae5226597629d51200c0d0065b43a2, 0x3e000180d028e470855c3d832669f190018797a19a6a31c8bd913f10e785800068b10c390eb203a00068382f3f160001987978066b38218363818078750c17164ff06744849a7c70, 0x1145e302439309460b4500018010c06a5a84000301a0500a08113522011a06a32060352d320000a82068066b3821b755e0fc3cbc3b2d16039b93f32325727c170d27c64002b57040, 0xc84e7c9c000330387068065e3917b210b3f110647118894b8e0390037703876822a5e3464b2048228b8d0012f173267c341a001a07b4522cc23c6e22800815982d16003de0622ab, 0xc0b400b1c704b468393da7144a53c8954719070927eb11b169e83400014032d55ce01aac9f4b8e81339b70f2401f3a4f20006064a0795600018f4400655600bdab0e4248ca94000c, 0xa36d463e1c82a4cb273895141d0060546804c89696860a8e4007b06b7702d04e2883aa53a36e7c50160001addc0b41b93f0b939462c889c83a00426070e0f978741e0006b740338, 0x609f40f2f604809837870b001814f28cb01d000301ad035604c8050082270436ea10680f3d87545180f028262251c9a7cb06016114367a83c003416384f60d6e8067181680754a74, 0xc0a554639390e400054f1a8021d1e45da26e21ce0720006b40d40f1619002b01a08a2e34000140291374d670e6219692c9d738286800066070e0500a8a319d580743c964f90fa138, 0xe5001e40000180d681a81e2cc0e1c0a014b27c87d09c1f40e6e8bc673a7260b025f20848dc211e40000720d681a81e2c32014026e124e162432d2593a1e3c800680d681a81e2c, 0x7800180107cd40c082d83c000d68014d40f160d072798bc673a584027528504b27c820f00034025021955b8140749ca0003903402dd690f9f2786409516b3609bc5d1e280de2650, 0x28078a00002a75280f06a79d81405b71da49334a8a0006da50263900255b8141a0000a0f5ab940396b781ac36eec12bae31c58b0000d009901e44cb5bc0d61b776095d726e2e0020, 0x6da385c6d60e7c4450000040a0f728b294aa1a062380d6ea25a0b530b72563c249cdb63917444780006159da882bb40720006035ba0f028052c341c940809d7581c15381a0000a9e, 0x51c1e0d00caa5c743ab727a4031bc8aa00060141ee51652ab87d550d1080d6eb416aeb03a1478ecee958a04724dedb983280001805078f1d873728b294aa1a2100e0d6eb416a01, 0x973f86c3c0003c1a052e095d88b37bb654662380018500283dca2ca5570faaa1a210341806b74aa071e21478000283dca2ca5570faaa1a2101add682d48e3c761cc92396e5ef063c, 0xb595401c7e41400076e31240076e1d76bdc5afd9ac164b10f0015c3e8b01e05a52a8683c480e4d239000141ee51652ab87d550d0300d6e804a03c6d9d0cc1395bb50a8e059cc8e86, 0x283d6ae5068e475ab100c771b9e1eef887fdf5b383c2198f1b2b61c8003e28858f0002c0283d6ae5ae1f717d7ec58ac8391e59ad049b5140abc91998f9bcbe60e40076e518c0083, 0xb80074390283d6ae50086066b06431c6b0da308c2f180e85c0039c0e1c580507ad5ca151d0c7114bdce26ddbbc6a4cff8eb8efb1f74b664ae1c1c9ddf85780e85ddf0f2c0e8002c, 0x550d03418a3806380d074ac1673484b8e2757f03800010283dca2c0bd2873811d1f554340c471120d95bb0c2230003074390283d6ae5068042f1c70432881a1a8758ec907088430a, 0xa52a9a0dd1a060354711839da5f5364726226431d82241b8ba332e7e9bc02001ce041ca3028b02f4a068e8faaa6e83ce671953ad2013512148e0e000300a0f728b02f4a1ce04747d, 0x703d509ddc0581c0006004de0704ce13c6b0d29262130e3f41e0000830ccfd6690520035401c381998838012c76ca9d66606802b9b818814000c008141a0f72ad45839c08e8fa17, 0x4188c52670264d27bf688190b80002a38523c404541a30441600004180d72ad40aa803ce25609963b53c814d06ba00e98a8e14fe4795870458883c006f071acad1807000026f, 0x5403ce72a0b860e30a7f3382d3634a8146220d9de5c4e0780002ce0b11416920b0019e9009860004325dbdb96e269282e0000831cab502aa256ed960340e099c03c2c6f2f05cd60f, 0x160c65eaf058000283430845800009ad184622b704800009ce14fe6705cd536229b118230000496a839a81466c0586d252e2705c000154058019601a9c88044b010000172ad65605, 0x720b8000c0083c084468370d587501b270084b27f3a42e820d0f2f9015098ef118001781cb00d4e694802c0001061cd5023388926c4421b41b8dd0c240d51e6d82f0ea00c94a7f46, 0x11800020f022a016230f0d4480b00004483485230d824000300204544e01007414d888d02da803a223f0d400010603c16045408edf6e250b924349c4d80e23000908ace1a003a04c, 0x804000041b8581007ce8e4744e0ecb8363c00004fc3a00004ee39000301008000054037004da6e071a800180703800020c021b118a0231a8b737040d000d0801109a2312001be4a, 0x3661c2c449c10dba746d8663c0f98148368f3d0d842c01a80014903d9c25efd6983c37300c8001819078001e040b02e3e241a0d4886a6e0f2712821841b6528f3f4e00a4802c000c, 0xa6c820002090d437c3858880b0401f3a3a1a8743c124b0f1b71e21cbca7200e80002871e00002831a8000824350dc2c44058d4100737676323a0e96024e38f06c360012010d437, 0xe80028e55a8142c0b953ac1a740919486cf761c4d2a30d800160412110d5871b9b0361d9c1cc86dd3a4988e14518b02b4b24a68b014000052e49001ee5e2f1a8897267309048e00, 0x47d048a2a1c838001472ad40a160d81c16370cbb6593833bb0d60951864001472ad40b870585836070e9cc860a0ca408edd3813e94fda203c320000a488e003a042591d21b75b451, 0x178380001460500005cb0580f37049cedf6e1182dcab576cb0625f3a0d50d4115038001472ad40a160d8641c43051a520050002c28e55a8142c1b03875db2c9c19dd80940a681c5f, 0xe813174ff4c03400282fae832000283a6d96b7db8460b068b8486c0a0dc8d612db77b0083a75d4324c5abc500d000172d6fb7058460b03cde6a73048b81c2436051424622abdba7a, 0x1088b3abd8f1346d1507000181106802b981c374c1600058172c230b0381ae55aca86274090406a86a18a80a00068141d36cb5bedc23121b0283723584b7d80475d438b246a832dd, 0x1b838014a556759e3734958b6ed0d8000a0ee9b0f0fc3105286291728341129219a59e110065ade23d0db81c29d1e9b4a0e0065adf6e0b08c6b8b15f5e87d8068b421615e3246e07, 0x88d4565bceb95f6330d8000a0b0705ba6c314e1f87aa100c491ac72ec69584d82470a0d0412685408e984e82b07a6a3c090f2cc782f088000a0e089f46a2ba183436a972910b79d, 0x10000a0b088d45602728cc193b010000a0b089f41c3515d00bf8bebf62c34a55058d4086ac74d20c07ad1d5147a1c8b4d48ac219874c1cf08e0201000ec0201000181a060000a0b, 0xd0002ca36a4543c4e2a11c3a001b858d6095186c007409ca0d6d48a938a8470d0000a0b089f717d7ec0d45761b159004a9b339680442d83404000282c227dc5f5fb161a506c1a02, 0x110000a0b010dc2235159f41c16160843cc916d00be414fbc07e2d0050282100d8000a0b088d40437110acfa0e0b08d52fa7297c88f6ce834103f8e83e28f4a286a3c1b0e97042b3]
private def c_0_1 : List Nat := [0xce834193b010000a0b089f41c161a8ac365f010b5461e4f8881a0807c741c000282c2c0216a8c3d190d0446a37110ac1c9f068207f1d06451e8f62d131d44748118e0d48f114e928, 0x239ac3ca3070000482028356a088e830081607c5174f626354e4266a454f8385c8380005012081b435a8102c088e83c18f4331a278b97a8c816000282c2235158086e1a073949a33, 0xa186c22350ccbd743c34079341100009040506ad4111d060102c0f1b8fcd914a1e1de80b5d3da5e0e11d14881d10971721100009040506ad4111d063d974041b9b02c0e261108d48, 0x5c8446e2a10ca19c1725c519e5d0880004b5020580a82068223a0f063d0d0b9088dccd1e0d0a84328518243400c38586a1597d2c789a0f06800025a8130e1602a081a088e83c18f4, 0xb03c6a3011d161c4421b3ce42638075806c0d00004b5020580a82068223a0f063d0d01a948446a15a5e6134f9cb87887de6d0f8220002809040d5a82035298e830081607bd0d0f5, 0x7898e11e093f99c383e2e4440001084b0b9108000482028356a088e83022f65d0102c0f7a054614b11c3888721343d5bda1c3e55c400e8000a02410356a0894c7418117b2e80837, 0x11868001a02809040d5a82252115d0106e1667b683ad30f1048e210b9108c060d00022025a8102c0541034111d0783044fd8a04a50fe6705c2e00012080a0d5a8223a0c7b2e80816, 0x8e83022f61081888040b28c3c174801800025a8130e115d06a5e23030380c00219304621000096a04c3845741a978d46e16160843c410e8000482028356a088e83022f694868864c, 0x140c2740e000096a040b015040d044741f1e063d975151c2e43c0920cdcc2449e35da84e0700004b5020580a82068223a0f063d06e110ec640d38751b0b514030000482028356a08, 0x63d028018d078b48f749142200012d504089c0141b29030102cba75038d834e885002450f23c1c0000a900200012080a0d5a8223a0c7b2e8081607bd229152d0e210cc3a0f81c86, 0x283652040b4741e0c7a038d0665cbd63cfd2e844d9161c05d341e048f2500b1502c00025a8102c0541034111d07831e8667e974bfd09d48dab4a0b80004b5020580a82068223a0f, 0x2289d5c0b000081cba05815040d5a82252040b4741e0c7a479fa6f2e4a1722f088001605012081ab5044a408168e83c18f434199731e7e894df3774910b5da6603800025aa081138, 0x2c0100005012096a0d040100c0b075bec323b7763af8b0c84530565d00800cf7f88422000581804b5221a8d2436a83800025a8102c82040141b299c02c1cba089d02728358500246, 0x31036860600008763d248380002c0858081e1d81483d0481ec0c0b3017dba06006042c0481840254205800ba26382c80c00010ef02161b965a0603106c0a00c08dd462c0ad2c929a, 0xc478380f08357577535081e72a5799c1a28a106400021d95daa170000b2d6f11d875f6eec61735d7c218317acd50400002c0e1c6e040b0780c7dcc12711972c90cf64714039ba91, 0x6805c0002031109b34908c0c4c60d8a4220001668c0620d8280006080280c00011a486114805c067dbe1242d80be860141e46c79357f0e0647a4d0a458b20a0000920030b924fa16, 0x3410a41ab479e826672c370c40d0dc1b042812b19640837ca006000101806160f600207dbe26afa8dbf84756170f8c19ed572064ce282c9a80f420a4e01b9c0a000057e5786c4062, 0x101ada7d0805b017cbea36fe11c16ac066206d0c50b4bf0f18c4c041aa3a0c07c5a28722eb522ae221268132859848653c0400004060800c2d800f028fb7c4d052fa8dbfe549811, 0xf107a0564800c000200e6814600b6c80200010180610b69f6f816c05f51b7f08820366268164d42000b183e01000080c10b6858fb80be5f51b7f0880f040868164d4016307c1000, 0xd9c84c5d822c8540704acccf296e83408000080c6e0c00010101e050000616040000204020000381018000203b692402000100474101de68ae6048ea6a00d0b53a8540a60a82a86, 0xcb814000503e600a0004014034f04000100500d3410000385410000280cfa0700010020502800060a01124823be8010c05f6e81000020600c1401040100c4920f40f6901d0ef3a0b, 0x2da0240702c0005050100407036647a3ca9838000305a4406000203004590580010030700c00051cd4c100004014135202800100504d441000038071009000040787008000a03, 0x4040b018fc0200048040cc600800160103f4c0200028300959028000a0a045580a0005014115402800120a1e028000d0481c50090003405430680016040118804000182c1a0d, 0x14020c0256802000080ab601]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 666115 255648 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 601 44 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 255648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1298336) = true := by decide
private def ptags_1 : List Nat := [0x564710005e2710005a27101800f38b, 0x56671000526710005e4710005a4710, 0x5ec710005aa71000568710005e6710, 0x5e4810005a481000564810005e2810, 0x568810005e68100056681000526810, 0x5e2910005a2910005ec810005aa810, 0x526910005e4910005a491000564910, 0x5ed210005ab210005e691000566910, 0x564618005e2618005a261800569310, 0x56661800526618005e4618005a4618, 0x5ec618005aa61800568618005e6618, 0x5a481800564818005e2818005a2818, 0x5a2918005e681800526818005e4818, 0x5e4918005a491800564918005e2918, 0x5aa918005e69180056691800526918, 0x569318005ed218005ab218005ed118, 0x5e452000564520005e2520005a2520, 0x56672000564720005e2720005a2720, 0x564920005e2920005a2920005aa720, 0x5ed12000566920005e4920005a4920, 0x564628005e2628005a2628005ab220, 0x56662800526628005e4628005a4628, 0x5a2828005ec62800568628005e6628, 0x526828005e4828005a4828005e2828, 0x5ab228005ed128005ec828005e6828, 0x5e2730005a273000569328005ed228, 0x566730005e4730005a473000564730, 0x5ed130005ec730005aa730005e6730, 0x5ed13800569330005ed230005ab230, 0x5ed14000569338005ed238005ab238, 0x5ed14800569340005ed240005ab240, 0x890620100569348005ed248005ab248, 0xb9062010b1062010a90620109106201, 0xb1462010a9462010914620108946201, 0xa44620109c46201094462010b946201, 0xbd462010b5062010b4c62010ac46201, 0xb9882010b1882010a98820109188201, 0x9c4a2010944a2010bd482010b4c8201, 0xbd4a2010b50a2010b4ca2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd4c2010b50c2010b4cc201, 0xa1ca301091ca3010b4c83010a4a2201, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0xb4ce3010ac4e3010944e3010bd4a301, 0x920c4010a4a230109ca23010bd4e301, 0xb4d04010ba0c4010b20c4010aa0c401, 0xaa4e5010924e50108a4e5010bd50401, 0xac525010bd4e5010ba4e5010b24e501, 0x9ca25010bd525010b5125010b4d2501, 0xaa506010925060108a506010a4a2501, 0xb5106010ac506010ba506010b250601, 0xb4d26010ac52601094526010bd50601, 0xa4a260109ca26010bd526010b512601, 0xb2507010aa507010925070108a50701, 0x9c907010ac50701094507010ba50701, 0xac52701094527010bd507010b4d0701, 0xa4a270109ca27010bd5270109c92701, 0xb4d280109c928010ac5280109452801, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x84000000740000006c0000005c, 0x12400000114000000940000008c, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001c4000001b4, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x6840000067c00000674000005fc, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x9a4000009940000089c00000894, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xac400000ab400000a6c00000a5c, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xcf400000ce400000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xf0400000efc00000ef400000e7c, 0xf3c00000f3400000f1c00000f0c, 0xf7c00000f6400000f5400000f4c, 0xfa400000f9c00000f84]
private def c_1_0 : List Nat := [0x5db59baa800804014ba9d4a72e5730bc1c8d728029680a655aaf4da8d3aa14f9c80148a50e4e0014b9e20298ba99d366b369c4e6753b9a800faec769fddc00772010000774250164, 0x63b58487567b80149e0052d00c76b1d4d4e05b1142800a5a02a7529ca15f8fd7f3fe0601800280200814041400a5d4ea53945a15009e67b38e62838a356ccc0f904289a6b810d80a, 0x4687c08a14d2f1c0580533c0200a5a00ea053538126454f0001e3044050014ba9d4a72b372a0002144f321ae753737d6c4500801cb03a5a02a7529ca15f8fd7f3fd3c0e46a78002f, 0x4d696804f0188c94341ad9ed36a1cd3c009ad2d001c714321d1088b3cd2d36a1cd3c005f364ba1c0040e9680763b6701ca9d4a72857e22dfa397f2cc02ff2e0518ed64f2a84a3e, 0x5420c9a003f200baff61bf8a8645a2209a93113f1fa4d0052d00858d47a3b1c6f801dc7e4f0699e7338a4d50a72a301865d2b3299800a5a006f5555550835242ce5500069b50e673, 0x90a759f2246a2848cc001088cbe5400296976037e3e9d679513c003f4d5dd4b400689a1c7137e3ecf661b88a9326801dc7e4f06a6b03a5a00e8466647c14685ba51a4106f9354e37, 0x9ca15f88c7e8e5fc8b593fc149f67b3854714687d26452810536aa2d0fd78ad42010ba1e5db28ac39004d5dd4b40004fc4d520853d24540724674661a16e943c02426dd3f0029680, 0x679cce28b000e58cd573134f2d86499cfc00a5a02acee1cb19aae6aba15f8fd7f3fc150583934f68d17c2114390003948a5109ec00ea759ec9a007752d01039a9f94a4d763b6a752, 0x74a6d7a74229b93e938f83dbea500a31563845204464e5ba6c008b3cb20e6716b9fa6b4b40115260b07a79992491a7c008b3f178b8c462b00cc9b00108a6b746000fd351cb619267, 0xa5a00fd35229d1167881828ce8c7fa4d56fe0088df8fd00800fd353a2ad16786ca6d6e010f81440d64e28c704e53ad0a801001fa96a5008e09c8100800fc8b3c4d4734b401e590d7, 0x6019188c533004008b3f4d69680228050ac06fa7a722d8fd4906cf39d4ea8052a5554e010052d007e9a91517249180642cf39c88e2934d8911a1505b5c0200452cd641f202353600, 0xb0589169e3226432a4528853e008ba5d3c00a5bb1db639c22c001505806967e468d8fc0005806968a59ac83240469f8000b00d2c32a4528842a0000bb1da7f05800727e458057a5c, 0x77bc2af4d263c9f4f47c3d93e00008e69680ab2f5b09f2e1058cd5abd64a55a49d6d375dafd86c48b1b23432a452885160000d2d01565d21618dfabd621d1fad442b913af452bf16, 0x3a114ce1c64a4c36784d83c0aad4629c9cab4e2d04654518e400944208d5a0005a2c734b40532aca4528853e8a40d5e9a7433871924e3c2dd182355a28000b00d2d014cab0d91a82, 0x3a0702a000c12c6a840580296800a9f9def000bc532a03995188c533004014ba61fa9b1f00b7c020005a2c034b4055914194f8e5ab572299d369300800020b450653e8b1cd2d0135, 0x60000028b46bbde0f1794b9e89f944b6532c954ad74007c3d93e0000cf67d4646cfe8147a0a2a854aa25151600a4d211400984c4fc0085054724e002f5b05c1c80002fb84c9e7a0b, 0xa9d4ec8d58bbde03878bc838807a3ddf20200114ce93400004005480e1012701008009040235def078ab446a8650c45cda40002c9328b9f9807e000065eba85c824f158a43a250f, 0x5f058aca330800fa1943a0898fa014290b1a3f46cc8bd3a2e840901c0fdb2be188b9d46119ab00400b21150093501cce2ba003118a663f002c801439f8c8bd0a8097530978080002, 0x52295def078bc98cf46627cec0767001c6e40381c001c558e19800b217518c60059002023ec290b1a4ba914b1b10a1d0464262f522745d151406764984963856aac2c565bb0000d9, 0x9531a572c96cba5f303b071563567000028d3a2e840901a8b9b2ce002f472643f300000240b3c988201000fa02603399f3d0a8e404005229442cf0059180023ea09164c7d0e42a8d, 0x2a184c200b2436950c4100166b2201000164009f59d3d9f00832874122d1a4c8d1fa7f1b322f4ce745d324400f482d06a54308080164009f49c020ca1d1aef783019d0d9443252f1, 0x4520a8b44a11f5327e2d1917a5a00006c93d9f0086c409fd1a8e8a4119ce87d30a050c4c32248b07f68b08b45a0034182582c002c8019ecf9749b100167ead5399c96c95f03c88b4, 0x2c0b4feac6119874001d0a1a0280059002ef7801c38f11ab19561500054e876522940e070013872c04ca1c007d2d13832cf0c8027a5a0cb3cb40000d927b3e010d8813fa05068d47, 0xb20050e4e77bc1e2c6334a2532a95cb25b2e97cc0ec1c558d4cc0043939744c101980164009d0cead6492cf0d926000fa5a0ca1c9c021b1010286262482b1a4cc6cc8544e99d9228, 0x68304b25a002813a541d0009c664c9fc6c00b221c9c857e23480fd7f3fc32a03989032006340198740c800fa021b100b44e0c8e8cc993f808008727468fd1b5d08098a039950fe00, 0x430d9541526264745a00056351b3a19db2b63c130006432b0c6c002721c32365205634993f46cc8745d0e8ce4c2d3242c816c90c3c922c0640164009d0ce4c64859b24b1c0796eab, 0xd9004193e128b4374185c346677bc098f150275327e2a064004c550d92e5c292d8980046a14cc1c03aa8b8525b19800a04e890cc002d3ed1a402d002c8010c928f8021a20c2e1a, 0x2a198016400cf68d474520a7d3fa05068b44a11f8c8bd33b24e8a4089e8f2d96412cb0ad0f168013d52a91d4eb08844016400cf4f84a1ba0d541a3a19d48a56cad8f4ea758449800, 0x5f204007f55220e8204a210a6385f2040001b212d507f00280e6243e802c8010ccf68d3e014fe8f40455050545a250a18993f438c910894522a4c5eae8cec92d01630148c93568c8, 0x3e12cb4ad0d968008d2019801640ccf404667e2350afd1f3f9fe7d80204fe1117930f48c74adc7068559300087262a9926726002c841292d90e00b2400fe812098d06204a210d038, 0x1a20c2e1f6785c0164008667b3ea3130cd3fa3d0115414151689424c9f8c85a409d174be6c97c22610d06400015eaa868810059002199ecf898669fd028346a3a290545a25093202, 0x678083e884190434bc0205e351b22b62190e88141def053c5d884c92bce4cf53c27d6efa288e172c33c96cb2a109021b812000e036841c000036489456284c00190fc1a00590024a, 0x4001561901389b2753717da4725a34c88594226026086e02001640092c36842d000036477bc21b33864d1e336114dd922d28802c8010cb3c3e024420ca0121b0d4368409002c819, 0x4190424000c85c113d270200001b20642eef780099e121e9468a5a042f5b03616c5e7d3fa05109941a1432210e04002c819679683e0222a00e89378aadc4083a9b94ec469094b2d3, 0xa05001640c821f6cf0fa148293291c4e63800021f619269ec6c00b200410fb428e432cf1b070961b1c16928b2160ec52d00d800e8765738dc83e3babc6c00b206410fb6787d0a88, 0x5900219043ed9e1f0a12926121bc20f8857e3f5fcff801c0fe0a65250201b834101400040502437592cdd4eb1906c01640906410fb6787c041b1b321ae041c2f4dc93649155cda, 0x40297cab1a82800023781902d85d97814004285cb65960a603a080059002020c821f6cf0f84828373e12966b24982836d23934da8270100003640506410fb6787c284a499c4e61b, 0x248b106120000a40a067b1c1ccb5ab21a6106682824146f011c6e43b8280001b207c241c3e0e48a83162acc65960a683a140000ac8010f9bc0c6d1cb84941d27a54240000b3d0a17, 0x13820008517224bec46295c240001006c80a902819ec70732d6ac86987d9a1242c68111b448f46a2941b648a6d58020016400848de392520c5889421082400b200438de3e12c7284, 0xd9004726787d284b283290625052142f26170b5b08935359765f0900003640f941064b212a1123d202b95e04050000564902819f2163b4da80e658281012921764689910c566b2, 0x63b58d4d85e9e0a455753ad88c5300480001b23296e4b0700004019049540cf0f820e412073580c6a0a2142e1c1c9f0100026b2c2e00b205e4cd8169e106b728050000e083341c00, 0x6e8257c5f4ba18a41c5522c7c090049e7a0301800060d6c80c016400850cf0d93c02870c7fd080e1c7f5067d407e3f40e00b2004e00e3e12d2818091e820a409879d01400008e00e, 0x448fc1400b21082600b21401a007dc2a4e03569fc0600041c00e0951b3df70a40948120001590020838051a40e01a919e0909a482212739e0944f5c024016438038f4070a2919e13, 0x7f82801647f02400083803828d20480c14200805c3012030657c83110947885332c8ba04752c4660800006c84a0c80004d60c00004c70b800101401824e0a34a07c1a8311214260a, 0x492347c255b0581c27342ad7c26160782e91680bc52de5311c90311780004e118800027c16002c88c13800321c0daf44a00b2114380049848321b5e84801642086c0164400480164, 0x32fc6e00b24386c00040bc182f00030321b129450333440c840330acdc180049ad82c0e1388d560c34206665c194dc660c005926c3300006683200021f8fd0482a00124d88148cf, 0x1ca4d6cd95f1e0f4620c04502051c002c8461c8000364258e0000817a16350c8d8da204c4f0dd26b6100599e0e49264466821aad2256178010b1a8d86438c940868ca5e4c8619e04, 0x9002c8010582c0008178e072fc7e82415003f8484a944226d6c53340982e7a079e59e915ab793847218082400012ec0400040bc70ad0684d268911a8d9e1f1c8010b1a56c6c700d, 0x6c8d4d6d3149b5600600060045e1a80002350e800242f1cbc640a06787c10930cb264b2616a203478070350837013100c0455af0b2d0508740c00b23c07200b23bc5e00093ec060b, 0x721dc10000404a40a06787d2619648190a1b12a203aaf020615c300300025205033c3e08498190a1b441007c1d0002025205033c3e930cb264a2f930e4f02d78839111a8d8700c1d, 0x68000364a08040006049c44473080000234050000cfb42820fe2504a4c56714685ce6cf38039281004801f69b1f2359e1f048000cfb42bf1fa0905400e60857900480800018d2e3, 0xd2640e000480402000302820c916cf67c519fd028b440083424931c0802ca467a5c220e4c978d0586c8780200b250824000482820c916cf67d3f288f41a8412c306e364bc5e204c, 0x1c25d32162a0382e91119a0f24355ae4880900018e273380501c030387c40940484cfe89998205c329b8cc0e00031c4e61401a1634998d868ce81048000c01389cc280303b3d5452, 0x19cdc2a5c4080801648682400cf049fc1494422b52c533426d38260ba44f27a21b780447010000c093fb3d4816060384e9b469a048be0ba44581e3cb4172de3611c620a000199e85, 0x2aa8b808931f5360500018e7200187d327e2a00c012067a5d323a0180004fb0182c040003004041f1003c70170c1a40aaa2e0209a246d998fead01002c88b040000409998221832, 0x2214090001c061b0400004014401c00030c814000200a0c06000380804000100d9219010016c02018000c02901cc06f102b3c102f1c80800064da3448080000407209287c1e18, 0x15004000403aa408000201d780900028100902010000804b3c12000382410990400010070d01c0003038d4140001815b00300028061c01800140b8d828000804a14160004026340a, 0x300838020001004e001000080c730100008033d00c00020b8100001031c40400028241001010180828470851ea2]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 1298336 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 287 47 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1298336 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1303712) = true := by decide
private def ptags_2 : List Nat := [0x526710005e471000564710005e2710, 0x5ec710005aa710005a8710005e6710, 0x5e681000526810005e481000564810, 0x5e2910005ec810005aa810005a8810, 0x5e691000526910005e491000564910, 0x5a2618005ec910005aa910005a8910, 0x526618005e461800564618005e2618, 0x5ec618005aa618005a8618005e6618, 0x5e481800564818005e2818005a2818, 0x5aa818005a8818005e681800526818, 0x564918005e2918005a2918005ec818, 0x5a8918005e691800526918005e4918, 0x5a2520005ed118005ec918005aa918, 0x526520005e452000564520005e2520, 0x5a2720005aa520005a8520005e6520, 0x526720005e472000564720005e2720, 0x5a2920005aa720005a8720005e6720, 0x526920005e492000564920005e2920, 0x5a2628005ed120005a8920005e6920, 0x5e662800526628005e4628005e2628, 0x5e2828005ec628005aa628005a8628, 0x5e682800526828005e482800564828, 0x5ed128005ec828005aa828005a8828, 0x5e473000564730005e2730005a2730, 0x5ec730005aa730005a8730005e6730, 0x5ed148005ed140005ed138005ed130, 0xb1062010a1062010990620108906201, 0x994620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xb4c62010b4862010ac462010a446201, 0x9188201089882010bd462010bd06201, 0xb9882010b1882010a18820109988201, 0x944a2010bd082010b4c82010b488201, 0xb4ca2010b48a2010a44a20109c4a201, 0x9c4c2010944c2010bd4a2010bd0a201, 0xb4cc2010b48c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd0c201, 0xb4c83010b4883010bd682010ad22201, 0x99ca301091ca3010bd483010bd08301, 0x9c4a3010b9ca3010b1ca3010a1ca301, 0xbd0a3010b4ca3010acca3010b48a301, 0xa44e30109c4e3010944e3010bd4a301, 0xbd0e3010b4ce3010b48e3010ac4e301, 0xace23010a4a230109ca23010bd4e301, 0x920c4010bd683010b4e43010ad22301, 0xb48c4010ba0c4010b20c4010a20c401, 0xb4904010bd4c4010bd0c4010b4cc401, 0xb4e44010bd504010bd104010b4d0401, 0xba4e5010b24e50108a4e5010bd68401, 0xbd4e5010bd0e5010b4ce5010b48e501, 0xb4925010a45250109c5250109452501, 0x9ca25010bd525010bd125010b4d2501, 0xbd685010b4e45010ace25010a4a2501, 0xa25060109a506010925060108a50601, 0x9c50601094506010ba506010b250601, 0xbd106010b4d06010b4906010a490601, 0xa45260109c52601094526010bd50601, 0xbd126010b4d26010b4926010a492601, 0xace26010a4a260109ca26010bd52601, 0x8a507010bd686010b4e46010ad22601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xbd107010b4d07010b4907010a490701, 0xb4927010a49270109c5270109452701, 0x9ca27010bd527010b4d27010acd2701, 0xb4e47010ad227010ace27010a4a2701, 0xac528010a45280109c528010bd68701, 0xb4d28010acd28010b4928010a492801, 0xa4a280109ca28010bd528010bd12801, 0x9ca29010bd688010b4e48010ace2801, 0xb4e49010ad229010ace29010a4a2901, 0x240000000c000000040bd68901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5bc000005a40000059400000574, 0x67c00000674000005e4000005d4, 0x6c4000006bc0000069c00000684, 0x8a40000089c0000089400000774, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0xac400000ab4000009ac000009a4, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xcd400000bcc00000bc400000bb4, 0xdec00000de400000dd400000cdc, 0xe2400000e0c00000dfc00000df4, 0xe6400000e5c00000e3c00000e2c, 0xefc00000ef400000e7c00000e6c]
private def c_2_0 : List Nat := [0x3dd1444673692e8cd01c9617b4a000dcacbca3001aa0ca0d08dd4333c581456425140141a124814d537216865833c59aa00a0a4a84546ad0e27146dd14e825a32be914fa553a96d5, 0x42325ecc6333240171273a8c2506331800c569980a0eab880024c9661a192005b940a74ea78029c3a5f164aedfa70016cb92c8e17d4e00340963d1cbd9804523b269600a0d08dd43, 0x6c9697e361dae054005b884662a36b6688531080186cd33051ed4400504dd42a1d128f4ca4525a200a5504dd3b9e1eda0d1a5adca0eaa7b24da330da859200a5504f66e9dcf296b7, 0x3d9ba773ca5324424b1e8ddecc0228e492ca10801934aa09ba773ca150d6e4e7522e9a5069215a221151a1ec6630c2156030e9b442005b9405436a21b45400198754636002dc9c53, 0x6514b854a18d8a7138a828ac7345a1c462407accecb00e3b558ad02999f6360001cbec5560028342a18322af889814149339a2c08231241d590558070beed2980118dc060d80141, 0x368745aae568023f2056002827b108d46c5c4db19360033540a734998d4c8ac77230c04e8226c0a1b36a6c015029cd2663530942089c30075166d01ab0011e3494c0141a12dd00d5, 0x91e804000a1b4362f573140141462798668191b5c6145680137413d88642ac1a8d8b8ea011400400a0a2dd6ea7b2b5c46861b35cc628498d1c0203bfce288098803c143c8080012, 0x3d884b8351b008a87a2834cac4e6d808002101152827b1a8d8b8ea6e138b0d33d00137413d88642ac1a8d8b8f601139a650762315ac5719a1cecc31c24c48d0201a027143844401f, 0x6d1149a0026996646e9dccca7409e4f4bd359f4da7f379c4e4424e77141a4853d3d88a68150a8000226cc8dc6568214ac4e5a3786e671b44c187a001b500191b00264849d0840141, 0x561d908160ac74de0061b64ba84001a029103d8022d13339e8000227500a66e9dccc433c9ecd67d369fcde7338108009c53010a96e4d1ad2d845000008553199576c4542693800b7, 0x2c1e814923dc29e014378840050010a89c53108d5005c69960f40a4383d2454abd58f66fa9caaa929934a24e7b00140425c69960f4548a808544e298d5000a3788d0e0f49c924722, 0x29940b835402dca85689c51ac0c2c251248838044240f13095d2de5987d3c0803c0ca00001500a62a374ee793d9f4fc9a565a0dc6c7a061610a5000138a60215140425c1a951a680, 0x26958f40c2c2142e002714c042a1aadca957ab05ea6f09555253269449c2e00010a89c531aadc42563d160187013152282559971100f4a14248849185c2d2274ab034af0b800042a, 0x604f27a399f2167e4d2b518f4672dc5016503c8944ea30b800042a2714c2e801ad00dd3b9e4f67d3f2692c43462d958f437600e452265194000210113a80531505cdd3b9e4f67d3f, 0x4e1c1463314a824ab05714c482a4012d6c1f77878ea0b022a1e635098c99a37000d47ac41a80036206f0a8011e989a44200013102e000105c040015138a7401085d0035258dcdd3b, 0x375bc4570270000437390989c89358e474b25b145221b32bac720013270e00b0227472b21245044a092ac0a6345b130a2dd768689c0019a824ab0298d16c4c2887dda3900008e426, 0x1c938a0330f2b8341a00008e426590906e9c38068a2890581228f979b1c44a09294c983428000d8bc0a8fdea8032130001a32931ded22906800ed7594834a20d00042d95b0d08932, 0x4482ce86aafd846c4525b119cb6261047b04280000421392d9bc4b0da00720001068e426338a564248a15d120b069e06e00011c84c701b868ce2959092280b2ca243400010dce426, 0x121404525371d1120b29959b24e0a9c49c0010808e45344930684b38a7900063231cac00011b0e4130ac71ea2d03151f24c2600188f62a150000286b385a5300008435daf5822857, 0x760e000021b9c848390d098a022929d0dc4e2b94cd8985e0e008b54b20ca29e3101df3091f8100039299b098f30201956040008404721a12d3c800d991acc41694c0002390983437, 0x22926300b0008496bd19c94dcf57d8c88254058000472130115cb2198100002108dc3472130907204198824ab03a1b9001f25bbd781e3a82e28387abe8643f2a01000624eaa09e5d, 0x1080834c4229248f180d00042411f8f6081a00008e4043d0906629572bc16d96f8c8601c0eba0160001084e4043d0906725399b95e291007900ef2587d7a7604c54166354bd06a11, 0x10808e4043d09016b20e19e2a294012cd80e45154b4a102000041d6bb705e1932b11dc5e302985200011c8087a1202d641c40075aedf1799588ea32181541c0008496bd4b8683800, 0x320fd54350000838720d8a43aea77194520010808e41c0d92c08980d2e0ca297b104c8ab14800424516b885200010849604393689a0b16c60922f4c070002125ac92e2f23c601600, 0x1b800424b0e3803c627e2a07a35000a450b113879c0290045dc2270fac4520092ad8fe1c8b8344e750e0024a28071d838000108496720e0a564970e869723562114161a000849697, 0x32d04c8063131e1251319c51c0703000054176a34c6c8849480c71030000421021c8961a1987040da190a5ea351bac4701f7086800af588b4470e1c000642019879de1f580bc4b10, 0x65928520010808348032d04e4204f3d4686c14945da8d2905514e40b1a23a3500008348032d05a889290551cce0b1a23629000083480390800c9e32bb5d6520daa8be606401c0002, 0x3069a8075b364683b22305964a0380004896a068085a8bafc1a3b3601c00020d2000872100193c0728b5112292d45d7e0d1d9b00c00010843480390800c357aa79a829360ec88c1, 0xec45be2514800042103010e40719c94dc1c1a01c0021030680807148d56c346913e9c07000080e294506808598baf81c3a360d400060d01040b62d1662e29000ec74c1100000421, 0x1e0a434808baf85042584143a60770c40002149c86604190a96227184445400140c6242a00008e4330306900046c8c852318ec4860af1508c5200011c80cd9190cc3480022c56030, 0xd200e4b253074c0ee1500004060d200e4331530c5231570745ee71480004060d200e41b16b986200010a85272198183480023d8622757ac43628734485829000084204031c8661c, 0x9838c6f2d974bc6400954b25637000080e29189a0e2060d200e41b16bba321d0aa8d124f1a80004060d200e431590745ee71880004294f018348039198541b77074c2a7190000406, 0x71c6a30d70cabce62508af9b09525054d83200084041a401c80e294f0c95836a0c86773c333105635590745ee3038004202038a43480394964c6e93ca25232620c4d035591cc3a2f, 0x5519aa1511554958369081c0002038183480393b9d61d30864bca7038000407030690072189a2c4320d8b5dceb72c603a193a04d064a242606200010c4d162038690004392c83a2f, 0x59506421d9da31d53c02980cd080300042ac038024aae3987406a63317a108c0281800040281400040180c0002109c80806038cc532537070680400008421a40010e4317b01c3660, 0x5028012506098e81a00010180c00018361a92c98dd270e0a4545e9501800ea45984070484198540010ca4520010ca038000306c0e330cd0642ea9d874c33c5599834000301c6619, 0xd0000c1a1588ac3600b8002e066d0686622ae86c1826491e0060a07821f4060005c0cda0d08aba333d02848923b8141e087d86c00040402000040783c01250d1e81424398680004, 0x8c04832000581924730a0b630190002c0c2f0a1d02e000b818662bb7d8ee164b286ad01bb587124148c0b5640b5b8643ae30580008140a000256c0e000081209000436a0d8004367, 0x7940818083301208643023c200010934080005d40020100010020100018160b000093e0b000181725b10400c0010840200008114566d080000c0b0b864d11c16848e60b0005c0c19, 0x924828057f3c82066064216e602f0a808000580409180a24806f17e82820665bc20bc614605c00211e840000b3404024038e401e21404198150402184c89002000020b342482805, 0x78592cca60d5bad36d0ddac340000c6832944904432000202c02057f3c8cc0c84368c05e150640001b1d4d84f0b2556b814ac566b55b0b80043560a0001704841982400058040817, 0x3068cc03b7a50221b0a368147a7d19c1f708a430e8252d07110570e80004a40e0001601b1872a704613c2c955308511958ac850000105998bd084618438000133c3600058040763, 0x39dc044da2f18116100002c0a0c33bec44000081816040d2480a120ca4c271b0e85ccc1059a688c7c3036818fb3383e16272c9c42000013383a000580c3466840740a1a0002c0801, 0xa00042340b8001601330526608171d0f00718485b2180380043340a00016040805c06f1090280ada0a04000010846232924984c2e000202c0217335bc321a4924c0a138d848202c, 0x7a85000040580c24050401db46430a400e000082c0c1033020061202a5014f17b844ce0759850e2183fb6432070008488190002c08640fba430000082c081b3305266175b190a4e9, 0x80c24054a0683300618442e1b430802e001092c340005818061202850147a7d19c1f140c164382e139e02800031c586881815c381800010020b02b68c28c3e9949041482f82a0d, 0x200c24054a085b461461956ce70705a240e0002c0204018480a94038502e1f10b68c28c32ad81d120885a00070002c060a07be84200058180a6c3fa0890414c9f83c1f0002c2004, 0x301c061202a501c1a0cc01eac30886c76202d0717f0f0503ccf1413894f00e0002c02040380c24054a038fe146d028f4f17d044ce1b74c50a41807000160102984ca8c0a0001601, 0x8000c000b018480a0e0419a0a073fa08c86220901740700004200b0200c1c66828200e1202a50341921471821121bd012f70ba41b26133b680e00059083464312e82e00058042004, 0x5b03c1b11008000e0404804060b0501426f206368c02a32a3c101581038000300a4c14000284812000382c0a050000c02920380002040580c24054a01e3a1178829b4610a2401016, 0x70103a11000043410000042019040001c0100800120b0280c021104199027f830fcc63e5d8040004038140c016d031d0227dc541e6c3f8a03cb308800120b0080c1404300a8ca8f, 0x43d406000182186040002c0a0101040cc648310cc6bb01800120403814160808004220601b64148f3036818673d3e22a66618800428119dc040001294040007010140f06c441400, 0x100601008000202088e8a2595a8040003]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 666115 1303712 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 252 36 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1303712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1112736) = true := by decide
private def ptags_3 : List Nat := [0x5a6710005a471000564710005e2710, 0x564810005e2810005ec71000568710, 0x5ec81000568810005a6810005a4810, 0x526910005a491000564910005e2910, 0x5ab210005ec91000568910005a6910, 0x564618005e2618005ab410005a9310, 0x5ec61800568618005a6618005a4618, 0x5a6818005a481800564818005e2818, 0x564918005e2918005ec81800568818, 0x568918005a691800526918005a4918, 0x5a9318005ab218005ec918005a8918, 0x5a6520005a452000564520005e2520, 0x5a4720005e2720005ec52000568520, 0x5a6920005a4920005e2920005ec720, 0x5ab420005a9320005ab220005ec920, 0x526628005a462800564628005e2628, 0x5ec628005aa62800568628005a6628, 0x5a6828005a482800564828005e2828, 0x5a9328005ab228005ec82800568828, 0x526730005a4730005e2730005ab428, 0x5a9330005ec730005aa73000568730, 0x5a9348005a9338005ab238005ab430, 0xb9062010b1062010910620108906201, 0xa9462010a1462010914620108946201, 0xa446201094462010b9462010b146201, 0xbd462010bc862010b4462010ac46201, 0xb9882010b1882010a98820108988201, 0xa44a20109c4a2010bd482010bd08201, 0xbd4a2010bd0a2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd4c2010bd0c2010b44c201, 0xbc883010bd662010ace22010a4a2201, 0xa1ca301091ca3010bd483010bd08301, 0xbc8a3010b9ca3010b1ca3010a9ca301, 0xb44e3010944e3010bd4a3010bd0a301, 0xace23010a4a230109ca23010bc8e301, 0x920c4010bd663010bd243010bce4301, 0x9c904010bc8c4010ba0c4010b20c401, 0xbd244010bce44010bd504010bd10401, 0xb24e5010aa4e5010a24e5010bd66401, 0xbd4e5010bd0e5010bc8e5010ba4e501, 0xbd125010bc9250109c925010ac52501, 0xace25010a4a250109ca25010bd52501, 0xb2506010bd665010bd245010bce4501, 0xbc9260109c926010ac526010ba50601, 0xace26010a4a260109ca26010bd52601, 0xb2507010aa507010bd246010bce4601, 0xbd507010bd107010bc907010ba50701, 0xbd247010bce470109ca27010bc92701, 0xbc928010b4528010ac528010bd66701, 0xbd248010bce48010a4a280109ca2801, 0xbd249010bce49010a4a290109ca2901, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x55400000334000001a400000194, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x68400000674000005fc000005ec, 0x774000006c4000006bc0000069c, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xbcc00000bc400000bb400000abc, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdec00000de400000ddc00000dd4, 0xe3c00000e2400000e0c00000df4, 0xef400000e6400000e5c00000e54, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_3_0 : List Nat := [0x8ac762d1c8cc6e3516004563b1d004b1bee00037dc0df004b0bb2e004b0b32d00379cee87c41a2b2a9581cc45c16cb001067c81c02bd0380046170eac656006f39e2a0d1b08cb92a, 0x5c001229216200b6612a8d074884e92870bc1c000b6611795400cf68040aa1d48a484c100033da0588fc5990bd58c749c773c954a8b82a80006095e47400cf6804020006f39df306, 0x65a6400d10808c6c9149171002c5c084b60309af23a0a65840003a4ea09343b10a64420048a4858802e2e1905b2a8e94c9d97ae0005b308c25e000184c18bc64000b8380184418bc, 0x8cc72351b080011c8f134c0011f8b0411c8f2c974586601a1a60cf6809820000a8506c9a64114e67426cc000150a2593213371b478094a910e67426a6800090532c120001af23a0a, 0x460023f16084c51c8f16230cc03080023f1608411f4d169415f6d36a4ad2292164c19e362e20170212da64273100249222c133406c805c084b6114ccc0011f8b0422ecd6747a60d1, 0x8b04212268500cdccf08c7578c90502800036888cda9149218586e0047e2c8e47964586601a19186d66b384c260005428364d320dc6c368f0e84a22254da00399d09a740033da026, 0x68c281495118d92292402e058212d828000a8fc58210713422130a68b3da1302c05d68b13713cd6b01a088c24a53a84963557a6e5e950033da0585e28094a72591d5ec9241b8011f, 0x1b24524801c0b0aa5b530ea5e9d4d0022c106889a12951b08d2292400b0425b13001a3168bc7a311c8cc6e34950034614231b245248016084b626002391e6616040011f8b0421226, 0x3910414005893c3a6e2780162b467b40b04f35ac06822309294ea1258d55e9b9793c00914923070008b041a2264d4261436118e12292400b0aa5b530ea5e9d130004d16083452a1d, 0x6b35c100090874de0068b49a6173cb50e444259355c4f00245242c2d9844c32400846837252f070004922096a957a28982854098011f8b028fc1408345a4d3130e09e173b1e5a86f, 0x802000087c41a2b2b04001a2d26982016d40bac43a6f8493e410d8582000d587359ae4f001c8e24b26aac160068b49a602072ed3e0827ac43a6f83c25952084124170b869c1ab0e, 0x3fa452488400b0aa8c000742e963f8009e451ea58ec0068b49a70927c2a1b0b278001e141c1f8ff15069bc000a0403c28383f1fc0e080000d40bc0a055324a061d07000050e010de, 0xb464e9059add602073b13eed21ac8040005020df2a0826446914920058552d9851034108dc94bc10800140837ca8212090a30e4992593556990002d4a0e4c80020d16934da876, 0x8c0ce4121309c85a870e8a940565231580462bb31464923000140837ca820d1108da2f1819c824243309c85a885707454a02b2918ac02b9257e43000086eaf571308600259355c37, 0x68a0e54368bc82312119b0d888d2b8757c475e0a8725b05001bc1004000140837ca820d1108da2f208c484664323008968757a903a56242f054392d80800472432c900068ca86d17, 0x50020d07394209e2100245242c05800048325828161048a484c2c1916c140007074200068b49a6bd588cc2ef97d351f60e003460d078413dd20b563a898333830588050727c1600, 0x8513c2ee9563a9d6ec773bde0f17925d363f181ac86002192c2008461fd584724000f2411fad88e0004084e48c21801000b2a840000268828c20b1084254361545d411819b0d8857, 0x83e4020100009060b2e0211a064312c28d16934c147e389d84c135e0241810003e1a8783f1c47c155b9c0840a0000906080504086f8831fc10000120c100a08344864b2441e1308, 0x1ea84e8135e024181000258d80c5e044260f6790c0004618189c6c0800010140120da2d26982802173fc1a124f3f429d2710aba8e0eb763b9def078bc92e9c1f0c4d401000091a5c, 0x1b4ac4c0b4309800010405004837c1a4147e0a9dc7c3345b49a63e003e0f06961b10a0515b0f8e2a4168f800080a008028b4723dbc5d328b0fc15081e0ee1b008002a1408218864e, 0xa8f80202418cd868d020391c8f2e8b05a86509d026bc0483004000a1f8930927c28e23625838dca007838012b0ea54131f5e03c920004050fc3e0080984fa8222c08fb82b449e2d, 0x208fd720d000040e7c3e85404d16934cbc753cb507e720400002027c41a2a089581cce070045404230699c10006f18c040000809cee87cca8662d50804000268964040013020287e, 0x3e854b455058201a2390484900e1685c962f579ac823f5c83800010101cbc5a3e1f42a55058201a238bc61dad174bb1d60e00004bc5a039f0fa152a82c041758874424f258bd586b, 0x6cb601000009e432b65b9500e006f39dd0f87cc19a4d969b61aad601000020200800b45e013440e7c3e854aa0b04034462a8bc823121240cc1c465030d8857010000202689780e7c, 0x3b209388a448c4620000985b402039c816a00707c409465a604c451da8538351f000d65b0c8980001502c0320d5c8707a5343838000115868a893482e82e0d000044acf681601600, 0x70b89c6e4728fc829b4e0ec6200198b542871b0e440c77310400010f88840cb10000026b130f87e0006ae49c3d0e21c7c0000985b402039c856d210b4daad6044120b2b498b07c36, 0x3081ce40215a40b2df70b89c6e41fb94744141080760e1503800011d865602567b40b03b00004623e5a2c04a3b001387aa11880002da010c5a2590100002616d0080e72158c520df, 0xc87034b90d000022b0fa08662d438b80001158e85c6b13228343d5c87c0001308ada42169b55acd86cb6db8dd13064741d410cc5a870e8000221308a8fe1d580cc8c1f5f0740001, 0x8288256930fa085aa11a9ac4c0d29ae43400008ac6c234987d0420000045625058a9261f4109c6ccd0e800c2073906862b10e088761a000045693170700001308ac3a90170a840b0, 0x4382c6aa005800020e10b44c20739008342b1f8e8383316a8942341ca8034003fa08380030869bce7743e1f3068a872561a00069a2590d0000261039c8561a8238dc4e10ea81be21, 0x72bc5e304d86800ae569301c00961981600308081cde743e1f3068a8fc1602000040461159c80e0e1086a090595a4c166b13035723d4394d402513acc1c0000cada22b1d0705a36, 0x70385c4e30d08428160a8942038018441ecf431d0261a004b0fc16000502c250a002587d128003a900f8b02c201080258641000258650f800022b0e8025b2e70385c4e30102c7e37, 0x1b09dcc2e91432470d9243e4b10934464e3018c4c3c0b1f87482900d00028160f8544b298a0903cc60f000021e0f0000224120025928188025912180025909170025920138025b2e, 0x97381c2e2718685a3d0c88428160a894204301840012d970685a3d4b381c2e271808163f2507476901607854b00c8f8320000864320040a08781e004b65ce070b89c6e47286866a1, 0x5a2d269b50042b081ac4c0d5c8f42e3745040012c68b49a6d4278e85e1c16ab95a4c08000201e0587c16009601c3e00080502c190f85434200d878012c3b868012c3c064012d, 0x74bcd58ea7a131ea707b0153c84090b052930b88d62b5112c178520280258016880820e975070aa2f039ac4c0d5c93888174383400ab55130380096345a4d3013502055070b4ec10, 0x14020012c68b49a6d4169d81c0096345a4d3070705ad43b01c000196035b4d10101c0a4b1b8705a7602800032c15b45a4d302b549ed6044120b2b450b4ec0500006582b42981eed1, 0x828050002c0402004b004d106814b60725821d2f3563a9e84797bd5ee9b7b0c86c33508080001960080e4b02835b4d16934da8d527b58110482cac1c8a579325e894d8d952a8, 0x559081400961c424000802c18d308000160c69040000b68830000d0380820125e0241809000340e02080e0080661848000701034221307b3c2000040941a00038082a08000142c07, 0x7f8520302818e0da1107b3c0400964002800964102400963e820009613c080002820180a068080e100904dd44d2721806046180c012c3804c012c748400002080200ad4050643412, 0x4820f40300008140b0b808000104814d0020001412080e808f67a0086d725f2010806010002d58af0700c00010c004000b050300e020685c060e0221cc44e0304024867e415fafe, 0x8020b0700400010404c020000824107301000060200908020000814c0010000812053d8080002]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 666115 1112736 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 227 35 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1112736 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,5,6],[0,1,4,2,3,6,5],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,4,2,5,6],[1,0,3,4,2,6,5],[1,0,4,2,3,5,6],[1,0,4,2,3,6,5],[1,0,4,3,2,5,6],[1,0,4,3,2,6,5],[5,6,2,3,4,0,1],[5,6,2,3,4,1,0],[5,6,2,4,3,0,1],[5,6,2,4,3,1,0],[5,6,3,2,4,0,1],[5,6,3,2,4,1,0],[5,6,3,4,2,0,1],[5,6,3,4,2,1,0],[5,6,4,2,3,0,1],[5,6,4,2,3,1,0],[5,6,4,3,2,0,1],[5,6,4,3,2,1,0],[6,5,2,3,4,0,1],[6,5,2,3,4,1,0],[6,5,2,4,3,0,1],[6,5,2,4,3,1,0],[6,5,3,2,4,0,1],[6,5,3,2,4,1,0],[6,5,3,4,2,0,1],[6,5,3,4,2,1,0],[6,5,4,2,3,0,1],[6,5,4,2,3,1,0],[6,5,4,3,2,0,1],[6,5,4,3,2,1,0]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 102176) = true := by decide
private def ptags_4 : List Nat := [0x56671000526710005e4710005a4710, 0x5e4810005a4810005a281000568710, 0x5e2910005a29100056681000526810, 0x56691000526910005e4910005a4910, 0x5e2618005a26180056931000568910, 0x56661800526618005e4618005a4618, 0x5a4818005e2818005a281800568618, 0x5e2918005a291800526818005e4818, 0x56691800526918005e4918005a4918, 0x5e2520005a25200056931800568918, 0x5685200056652000526520005a4520, 0x526720005a4720005e2720005a2720, 0x5e2920005a29200056872000566720, 0x56932000568920005e4920005a4920, 0x5e4628005a4628005e2628005a2628, 0x5a2828005686280056662800526628, 0x526828005e4828005a4828005e2828, 0x5a2730005693280056882800566828, 0x526730005e4730005a4730005e2730, 0x569338005693300056873000566730, 0x9906201089062010056934800569340, 0x89462010b9062010b1062010a906201, 0x9c462010b9462010b14620109946201, 0xbcc62010b4c62010ac462010a446201, 0xbd082010b9882010b1882010bd46201, 0xa44a20109c4a2010bd482010b548201, 0xb50a2010bcca2010b4ca2010ac4a201, 0x9c4c2010bd4a2010b54a2010bd0a201, 0xbd0c2010bccc2010ac4c2010a44c201, 0xa4a220109ca22010bd4c2010b54c201, 0xbdaa2010bda82010bda62010aca2201, 0xb5483010ac883010a48830109c88301, 0xb9ca3010b1ca301099ca301091ca301, 0xac4e3010a44e30109c4e3010b50a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa4a230109ca23010b54e3010b50e301, 0xbdaa3010bda83010bda63010aca2301, 0xb54c4010b50c4010ba0c4010920c401, 0xbda64010ac904010a49040109c90401, 0x9a4e50108a4e5010bdaa4010bda8401, 0xb50e5010b4ce5010ba4e5010b24e501, 0x9c925010ac525010a45250109c52501, 0xbcd25010b4d25010ac925010a492501, 0xbd525010b5525010bd125010b512501, 0xbda65010aca25010a4a250109ca2501, 0x925060108a506010bdaa5010bda8501, 0xbd106010ba506010b25060109a50601, 0xb4d26010ac526010a45260109c52601, 0xb5526010bd126010b5126010bcd2601, 0xaca26010a4a260109ca26010bd52601, 0x92507010bdaa6010bda86010bda6601, 0x9c907010ba507010b25070109a50701, 0xb4d27010bcd07010ac907010a490701, 0xa4a270109ca27010b5527010b512701, 0xbdaa7010bda87010bda67010aca2701, 0xbcd28010ac928010a49280109c92801, 0xaca28010a4a280109ca28010bd12801, 0x9ca29010bdaa8010bda88010bda6801, 0xbda89010bda69010aca29010a4a2901, 0x240000000c000000040bdaa901, 0x13c000001240000011400000034, 0x18400000174000001640000014c, 0x55400000334000001a40000019c, 0x594000005740000056c00000564, 0x89c00000894000007740000059c, 0x8dc000008c4000008b4000008a4, 0x994000009140000090c000008ec, 0xbc400000bb400000abc00000ab4, 0xce400000cdc00000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe8c00000e6c00000e5c00000e3c, 0xefc00000ef400000ee400000e94]
private def c_4_0 : List Nat := [0x4f001f62814001389d4f0e070007d8cdd200743a5d45274001e477489601a212b168f079003ec4e78001dcf079091dc00fb7b3d800fb7abd400ee7d94df60092a45220047a404d25, 0x8b0d5c3d72800f60767aecf80d662e096d9003add8ed291f000e57339ca27b001e8f67c091e8005b4200908005bbe9b0006bb61b2506b801d2381427868a275001f6341a001f62e, 0x93c8b0f37a3d5ec79743a9ee6b381ac001279161e6f47abd8ee916bbddf0f96c3a470281a28908023d1adb20d0eae1ca4b278f986b0089ac0012791dcb0e91c0a068a20112cd6c5, 0x278fce0c055041540079174b0f37a3d5ecf73881020866005d6c0079174e2702e05d6a005a2d56c475a001f62d73001f6e5728005a016bb9400f23b9601c2242360005b2b8a10800, 0x7abd8eed8740d070e93c285cae62d3dd108609014e05c3505d0e170005d8e155d308382308b75beaf2285c00f22c3cde8f57b3dcb4b438974d8b5022182ec60ab256c3c622a90c00, 0x44001f71543801c4e304a1800eb7603cd60079161e6f47abd8ee9109170d67c6c05dd0341c1e142b472b98b46a6bbdce0186412974cb620707811122a5bcdd221a800f22f161e6f4, 0x44375720e1f3ad4a3358800f4083daa48453552a400b1592cc8eaa001004f0f7714ca6003d020f65a0e2a5e50f0d2a4007b440b54233740399ebb249c96ebd0d1791e1854801dc53, 0x138011027551a54c3b1f9d44e0004108f642003edfeb6003ed62275880024a93d2a9f8fd348a510ff4a8b6003b3aac412b36a280663e80af562005900c04d159801b6dc282c800fc, 0x232cdc2a323a995c412300012466d34004460002532b20180948466926c624600398247a589e01eaa7e3f452b6801092a3b3a89dd2ec6ab081c0327b31b4c92589c00787e4044ebe, 0x370d5420919b759a0e01b81484752ab08209002cdb4d466a8004cc688d534456926c643500398247a2d1b942e97445c1c351091810bb6792404725f2049e3f632b87846003a01c86, 0x37169ae4650aac5e95251d5803e17802190d74ba21c212f23d202623000bd252280035108921a231303c50c48704c584efd1a801f6fe1380024272303d520904801f68616848f4b1, 0x4e8b0007507af94c3f3a8017aa51f1d400fb7811800fb778d4006b092e86a58228710c40508bc02cc07088ae5b140bc0012311d4dc2f07ab5843f17800242f73025427774c885e00, 0x5080490d704000ee5a091e8565879bd0bcf57b4942a2c7b92142215c020387b04000e4c66393c58003b848dc5a1a84c8c7278bf4ea270f824ca2c07aadd62b1a270560056bb05834, 0x7abd8ee913e361d0341c1e142e573169ee08381c8b8180e00010f28787034ba04001e50209870006b090bc1103390b02a451ac108c1a78b39fa693a89c68e61c020002f099607208, 0x278ac3a2b00408e2126531cef031a1ad76e9329608a280a8bcac1d069b83a00093a198345130c040f37ab1823e37002081f0d8bcca0049251262617801e45c15801e46a2f161e6f4, 0x3e0d07078732843a0079161e6f47abd8ee6a0e1e5d0e9750e1aef7140d0e42c5112c046f159c1821d078fd5c1c003c8b01c3cba1d4d7748e06828511a9e6f47abd9ee2c259c8bc18, 0xc801e41c2e9dd225838ad58c2b160e1d2783e2842ee50c9682ac0620402e0079070ba7115b196a772c0a068a24f35c044b368b020b0628fc58005eb04682c00408e45e0c8ac00ea, 0xe174b0f37a3d5ec770eb5dee715a85c564f6406470281a2d1447c0112cf26d62b2c7a101daa02e0079161e6f47abd83af70e1c42e4f6417456b56b9ddd27850b94946c620f420ab, 0x158002e201a15c180e3b870007c11054685706038ee150005cf82217c5e46779203834842b96cf6ba550d886154a85400190b91832000b8d432004885dd0190b801b0793e06400f2, 0x660146610053b5360e191900a00440b456ce5094cd0da038b066677138c88330001d980d5094cb01a0da312694130cc0088170b4f696039259870388354253339a07a2c000cc1ae8, 0x7bb58867070f8c670248140088173b1840e2718ce44919800d28817140d04741028a424761541c32320280088173b5880e2718ce24905000a088168ad9c0768351b42e5094d5429, 0x24880e4b702044362c02001102e293b5880e2698cae490b1c1140411998fa3107801aad167351a05172069188d118280088168ad9ca129aa80e294a8ed98506d0b9a805348286652, 0x320c00600440b8b05275b51800e2618cae49101c54a11349c87c0a00359a4ce68b54a2e20d2351c2502801102d15b3942535501c52951db30b0056ab6c5c0a07bad800e2698caec4, 0x380542040290070635512c52950500142404fa780805003696404002205a2b50b38a6075516198294a8ec08d66e0b80a0a763081c632b9242c8b01b5112240180098c038090067d, 0x122f4e02c1fabcd210120022e705e9d97e10160022e683a13c7a765fa94ce1012001f71d11801f71b0b0020214102ec1e000b9f039173b838f5239246232e601b38140a003a0f40d, 0x170957ca61e8c000c4538f85c000d9ec345f2a1dc40e88c0881d19168e0c6e501810288c4692ce04c638b400e8068146c013f2291230168020412391d4d22c001f039173b838e868, 0x4ac00780f398ac4aa75f8f80c005f2987a2b00098be2f2c81880772e3f436275b4001e701803456e81c0813ccf03001f62b1580036fd13ada000f81c1554773e0820f0884c2a163b, 0x18b45321e03000367b0d1dca85f6c8805ae8030344405728050089458c40a0050815188e200e062aa3f8a40a000d9ecee1a2f81cb20641ad1ca011c35d989e1433d54fd100d81cb6, 0x1786e31197eada000f050e06c77071e80e950aa78080140c682d1c11c7a3eb41e090586738014067e428a87a995e1100600131ecee0701c811638404853c066987934d11900c0050, 0x392fc2c6d1ea94ce100f0017f17390b02267158580017179f0391791c9037188cbf56d0007828e297160580a050019ce02b170dd30800c05800c965b289e060005cf81c8bc8e481a, 0x5cf81c8bc8e481a1786c14381b1dc1c7a03a542b188ca78080140bf56d000780c76061e0143cbd3808cda251fa9cd210018022e725f8404a00093f4d2b680404e475118022e4f, 0x5081084026600800173e05439178c48cef1992038f40a1c0d93c0400a04067b5d06c90842d90d2a3b1e09058673818056160c0f8c2af088040017050e0f81c8bc8e4803141016803, 0x818500c027e89d3c4802008001700ba43e56058e068776c996062f0dc4a28870ec5804000c85cf80174080682f1c009e27809ad00c3a008002e7c00ba040342b830ee38553f44ee6, 0x1bf56d00808ac9e3e38a9cd211060001401058340200013a01600019dc14000385e3207000080718038000a1792014000201c8c0a000145c06000085dd21f1c0bcac34059ddb265, 0x129c49e0d002ddd1023bc0c242c834148a0d35820442f04001d1023b8341e7a5d8381a00811ddd00d5bc0e0c4182ad08a78109581e000380806fd5b402020c0b1a0e23d060000e02, 0x83c22130a85aa8103c5a0ecc4bd380244a68388fd60690802c000d0502c1c0b00004f40d0001c04037eada010106af4e008129a0e23f539a420080001c04037eada010106294ce08, 0x28002e030100426392d00800020cbc406000b8140e010500806aa7eada010181c160f0884c2a16081e2d07662058314a6704894e24f010000a170380414020580dfab6804060705, 0xc02040080002077300400020098802000281c0649018000406]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 1581345 102176 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 186 49 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 102176 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 391600) = true := by decide
private def ptags_5 : List Nat := [0x4e04b0001e04b0006504b0000f04b, 0x4e14b0000f14b0005a04b0005604b, 0x524b50005e2b500005a14b0005614b, 0x5a6b5000566b5000526b50005a4b50, 0x5a9250005aab50005e8b50005a8b50, 0x5a9258005ab350005a9350005e9250, 0x5ab358005a9358005ab258005e9258, 0x5a4d6000564d6000524d60005e2d60, 0x5a8d60005a6d6000526d60005e4d60, 0x5e4e60005a4e6000564e6000524e60, 0x5e9260005a9260005a6e6000526e60, 0x5e2f68005ab360005a9360005ab260, 0x5e4f68005a4f6800564f6800524f68, 0x5e8f68005a8f68005a6f6800526f68, 0x5ab368005ab268005e9268005a9268, 0x5a50700056507000525070005e3070, 0x5a9070005a707000527070005e5070, 0x5e3078005ab270005e9270005a9270, 0x5e5078005a50780056507800525078, 0x5a9278005a9078005a707800527078, 0x5ab378005a9378005ab278005e9278, 0x5a9380005ab280005e9280005a9280, 0x629020005290200042902005ab380, 0x6b102000631020005310200043102, 0x421820006e1020004c10200063902, 0x621820005a182000521820004a182, 0x63182000531820004b18200043182, 0x5d1820006c9820004c1820006b182, 0x52a020004aa0200042a020006e182, 0x6e2020004c2020006aa0200062a02, 0x6e2820005d2820006ca820004c282, 0x5d3820004c3820006e3020004c302, 0x6290a0005290a0004a90a0004290a, 0x5310a0004b10a0004310a0006a90a, 0x4c10a0006390a0006b10a0006310a, 0x5218a0004a18a0004218a0006e10a, 0x4318a0006a18a0006218a0005a18a, 0x6b18a0006318a0005318a0004b18a, 0x42a0a0006e18a0005d18a0004c18a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x6e20a0005d20a0004c20a0006aa0a, 0x5d30a0004c30a0005d28a0004c28a, 0x5d38a0004c38a0006e30a0006db0a, 0x6da920005d29200063a9200053a92, 0x6e3120005d31200053b120006e292, 0x6da1a0005d21a0005d3920004c392, 0x5d2a20005d39a0005d31a0006e21a, 0x5d3aa0004c3aa0005d3a20006e2a2, 0x11240000110c000011040004c3b2, 0x132400001164000011540000113c, 0x13740000135c000013440000132c, 0x13ac000013a40000139c0000138c, 0x1544000013cc000013bc000013b4, 0x18ac000018940000187c00001764, 0x198c00001984000018d4000018c4, 0x19dc000019c4000019b4000019a4, 0x24340000242c00002424000019e4, 0x24540000244c000024440000243c, 0x246c0000245c]
private def c_5_0 : List Nat := [0x306892111683887d424d733400ec3b20bbbd3034bfd4adae533000bd76a133128388534f795f16bd00ecb93bb8bb26b6d4d5d9d6d8d7b900393ab9ec00e2e3eb, 0xbd177d424d7330005c5f4fbd00e2141563bb005d86e2e50cae00456892ae5d860d0d0045926825e8ad181b11a75e429d5b4dae00e5e7ad004645ebe45dda25b9, 0xb6606dc21d60005f7e128a98aa181b8c2fb6c21d690090960d3e34000d300d003069eb30006994e2e50c30004645340daeda2530b90d00203bec21bb305b5e70, 0x207e00606d115f272d75af52700089972d20b6c7c2c3c4c8d4c5c66d002b2cb4600060695f7e2e12b58a98c21d1d0014161162892e6900691416116289aa2f12, 0xaf6dce11945fb62d7e00d330d2cf94aaafb63a262d1fb8b128af00aad2cf94b6261fb7af002b2cb1aa00c2c8c9cad4d5cbcdcc9400749e1d60706d18118e5f6c, 0x4d6a4d00ade6111b5b66a5354d95ca007e5630afb4bfc95daee37e005f6c20c90014115db9bf00896d2bb900667431b400909e31af007e495051303166901d60, 0x4e58885e111b18a59d4b433068337e00553e567e6a6a006a6d6a005a81e2e3e50c6d0060e86d4d5f6c2d20b6c7c2c3c4c8d4c5c66a00caebe4161179839035, 0x2582008272eb7200729ce2e50c82007e879522909629554f9da7541aa68100584e597e8196a81a1ca54b86301e7e007e4e1b18a59d82504b4329743011336881, 0x3c00223c88834f2200227e1b1895a7554b5e72a5114036683c007e811b188795a722554b576bba72113c40682200811c824f5096a86d1e573081009ea652726d, 0x6d252500e2ab13170904010b09005053a54d00225f3c4d726d2c25bb9e53791610e4a5e53c003c5052821a1c1307087b14167f050b4d00888350726de84d0d3e, 0x1a1c1308050b0500e2e403e5061c10ac0a04010b0300e2e403e507080906800b0600e21b18ab098003dcdde1dfe00300225f3c1b18114d74095b7b2552220072, 0xec960a005c1472645131af08964909005d5c84b111162c88777d420800839e0677296207640700a69e8325329a1e0700a69e83250d3e4aa806000314167fdb11, 0x2b2c90630e12a58d18350029b61e2b905c84113200262d1f67915c8413290093a13810000a306e103590963e0a00797a5110000aaf90793a356f0a000d45463e, 0x5f634e12c18a483e009e5a262d1fbcb754393a79b8160e2871a512188d3c00ebe45a3253791635b6262d1f6791bdb70f883aa5b81819288d0f00ebe479165a1e, 0x8a3dc1b2583d00ae301e2b2c66ea90bbe9e6355f63128d1ba5a74e3c0016117d79894e350030d3ebe45ad2cf94320f9e3cb62b2c3554b0c03e16117d894e0f00, 0x400104651380198410400d3300faed2cf94012932b6661e01000faed330d2cf943ce8b6ad262d1f6791beb73ab828bb3d17133504018b8d0b01005f6163db0b, 0x37920600042b6d05090605003450514988aa0705a84a3f9f09008424a097400700041a1c2e8c0500225c031114167fdb0507090a0b341046a30485285d413fa9, 0x20b6689427ce0a005c633321710b002b2c630a005d06e209005daee3060034050d9e0605003001310600346a880507064b9789240500346a8805076d25b99e40, 0x84081b5ea2a742080030061013c917445c683310002b2d20b6689427ce170014167d130006305842c91416771000093096881e0f000930e215140a0b000a0b2d, 0x4b1a0005648ee2e3e51300051096881e2b2c64bb10000f057255564960831000057230af090b0f10e408ad1ee9ea0f00e2e45b5051080800aece94e8ade6b62d, 0x7d0ea71819175c8d33219b0200150ca7de0e02dbdcdd020005720f1013d1d094b51a965549832e04890500100513d1d094b57239311a832e1a000f0572049784, 0x5404b75a011100004890f7225016a5740ba923b0f000484894b3309922c8d0ab46b440f000504843392894b0902124e430a73160a000214167d0200063002, 0x5b9c9111900130f97b93b33d1a00eb594d04745b70e00052f2a23b68f65940ed06b6a0e0004891300050f2b2e096dd1b594d06a6b10691d6c4c41337ca1120f, 0x6300258bfc90600b40d0808000f0e55574b5ebab3101fd1d094b52f04840e00050f130e1b181ad18c2fb694d06a5e1d1c0e00054c41a176121c00c919031a00, 0x84924b40720f00976c0d0e000503110d000f06726d016a5e0d195706000672016a6d0fbab31f0d00010d01000f0e090819060600050e090f020659bab31f0600, 0x393a119b0e03091e177184125e5b4f170006390e0309040d17110006390f112b2e6dd1b54b94d04010076803030006390f5557b35e2d2f6dd1b510d094110004, 0xe26b5e64244007680d030005010210648e0c06000255572b2db30300013002000601010005393a0e03091e11929b17010b08020a164327770100720101000506, 0x30404000501030e0607086db9271b180d99a575360300020506031c1d70b927500d7508000105648e0c07000102030ee2646a6b5e240600010255036d4b06, 0x702030f0300090b030a7863280900090b0a031514bb78280c000a03040b09a48d280400086d0b00090207400a00087209000602074b08000313070003048406, 0x4020174010002060337020001026b0200040825040001025e0400070255020005040c120916010100030608016e79360100]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 1581345 391600 autsM_0 autsA_1 autsB_5 specs_5 [] 8 8 255 63 177 31 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 391600 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1177760) = true := by decide
private def ptags_6 : List Nat := [0x1e14b0005604b0004e04b0001e04b, 0x5e4b5000564b50005e2b500004e14b, 0x5ecb50005aab50005a8b5000526b50, 0x5ab258005a9350005ed250005ab250, 0x564d60005e2d60005a9358005ed258, 0x5a8d60005a6d6000526d60005e4d60, 0x526e60005e4e6000564e60005ecd60, 0x5ece60005aae60005a8e60005a6e60, 0x564f68005a9360005ed260005ab260, 0x5a8f68005a6f6800526f68005e4f68, 0x5ed268005ab268005ecf68005aaf68, 0x5e507000565070005e3070005a9368, 0x5ed070005ab070005a707000527070, 0x5e3078005a9370005ed270005ab270, 0x527078005e5078005a507800565078, 0x5ab278005ed078005ab078005a7078, 0x5ed280005ab280005a9378005ed278, 0x629020004a90200042902005a9380, 0x5b1020004b102000431020006a902, 0x5c9020004c1020006b10200063102, 0x621820004a182000421820006c902, 0x5b1820004b182000431820006a182, 0x5c9820004c1820006b18200063182, 0x5aa020004aa0200042a020006c982, 0x5ca020004c2020006aa0200062a02, 0x6ca820005ca820004c2820006ca02, 0x4c3820006cb020005cb020004c302, 0x4310a0005290a0004a90a0006dc82, 0x6310a0005b10a0005310a0004b10a, 0x6d10a0005d10a0005410a0006b10a, 0x5a18a0005218a0004a18a0004218a, 0x4b18a0004318a0006a18a0006218a, 0x6b18a0006318a0005b18a0005318a, 0x42a0a0006d18a0005d18a0005418a, 0x6aa0a0005aa0a00052a0a0004aa0a, 0x6d20a0005d20a0005420a0004c20a, 0x5d28a0006ca8a0005428a0004c28a, 0x6cb0a0005430a0004c30a0006d28a, 0x6dd0a0006dc8a0006d30a0005d30a, 0x6dc92000543920004c39200054292, 0x6d21a0005d21a0005421a0006dd12, 0x6d31a0006cb1a0005cb1a0005431a, 0x6dd1a0006dc9a0005439a0004c39a, 0x543a20004c3a20006d2a2000542a2, 0x543aa0004c3aa0006dd220006dca2, 0x543b20004c3b20006dd2a0006dcaa, 0xffc00000ff40006dd320006dcb2, 0x10440000102c0000102400001014, 0x11240000110c0000110400001054, 0x118c00001174000011540000113c, 0x11c4000011bc000011a400001194, 0x2424000019840000176400001544, 0x243c0000242c]
private def c_6_0 : List Nat := [0x8d500a0a123a100c2cdcebcd8bd79bfc1c0d900202e754e08d8002b2cabab002122a1d700d5ad282800d6adad004140b6d600d4a2d5002b2cacd4003536b2d3, 0x611d1d003f41b9333eb28b6036075e41004140b56e00476eda47005f89da5f00d1d0d209da00d0d1d100284861d5d500d518d79f2dab7952b0d9b21fa1197e55, 0xad425f476e325e88414040001d5459374032b0da916808400089b7b58c3e2eb991004443b989005f37321d3a41b593403eb934b26235085e400091963a3a0048, 0x5933734c07224a4489ba3c2c0022d7a02322003536b135004b32535700537ada53008057da4b005f471d1d00321d0941004b09d109004b71d0d2090900d3d559, 0xb0262c8dda6336b120d971a123219f1d0020d9a19e217100361f70223600334489ba3c360035a22c20a1211fa32b5934754e084a4389ba3c2c0035a2b1a41f2c, 0x4048411d20214a70221d0020d3b02245b8d8b1331f734c072200d3b00989b723d8d79fb1aecd3338b922002221210044202000894345ba2000d55459411d4857, 0x1e00d4ab2d1d001d375f35134d483d42d65e881eb93f348c62081300333e8b60071e003735af211e9fc2cdcebcbdbfc0c15279d9b11fa1137e55081300d3d559, 0x135461273d4b220013541d52561e204d1f00135461211eaba9bb1f42d6b49dc923c89ec7c3c6c4c51e00bb21476eb323c99fc8c3c7c4c6c51f00135461271747, 0xbb312b332b00913f2a8433008933b53f2a2b5aa7da2d69d4087f2b008980273a2d3f2a985aac082b562b00893e295882a62dd4567f0733001354615f53272c00, 0x2d00a9bb21476eb323cc9fcbc3cac4c8c5c7c62300135461222b2d333eb52a3f845a082b00201354614bab45a9b8babb3f2e8c6208330022202c135461d4aaa5, 0x612a3f5a84080800135461282b4d182717471800135461282b4d212c4bab31a9bbbcbd2342d6b49dbe182d082ea875191800382e8c2e002d382e622d00a84e19, 0x1000f04050b0c6d040011109b0f000e0d6d0e0007080800d00f080013070700541d1f077f79201e4d0700135461181e4d2208b5293e5882070700181e4d1354, 0x524f0f3b0901128a03510b1b94653931ba130008070112950c62491b0f0005cf0a0008026c0500020856205b837421174f040007080e02000e040a01020b0c9b, 0x807011272665f1778311b9018000e6917129c0b676a39170093983b1700020a0507080112855b56528a926f16094f0f3b13069c9a0b3150641a130002070856, 0x7e2513000708011211109c110008070401131211109c04000208075b5201128513265f47167276180c0d03310b198f130076771a1900686b6d0d66693b0d0002, 0x1e1c67608a8e2f3c30ba13005b5c241e00020807044f460112187b818731255f953c190001127b0e699c100b1c646a632f1800871010009c781085761510008c, 0x7b81241c948b5f63652f3c30b9130002070408130c030b011211764f464a4b535d1c258a8e8f68623c302fba190004070208011211764f464a9c130b19164b53, 0x6351651b16000402080713110112167b811c5f63183c920f2587ac0c2403940b0f000207086369180c656b301800070402081101124a464f76130c030b191686, 0x1120f094716263c8109000402080716091101128a9231971895b60c243903820b16000407253b845a0c1800020a0507081301126316069c0b50641a16000208, 0x69c0b671e0500020804665d682518000208070112118e97160c030b998f2f16009a903016000a050708041301120f069c0b505c140f000804515d150f000708, 0xb7714867c1a638e314b0d260300040207080112056f721321111078157e1b638e314b062606000e696689177406000a050708020112094b530f1c168a3c6618, 0x2030135010003080263020005010432030001037d0100050208690500042005000103830400041d03000807010301000708020412111305726f060c03]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 1581345 1177760 autsM_0 autsA_1 autsB_6 specs_6 [] 8 8 255 63 129 31 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1177760 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1022624) = true := by decide
private def ptags_7 : List Nat := [0x5a6710005e4710005a4710005e2710, 0x5e6810005e4810005e2810005e6710, 0x5e6910005e4910005a4910005e2910, 0x5e4618005e2618005e9310005eb210, 0x5e2918005e4818005e2818005e6618, 0x5e9318005eb218005e6918005e4918, 0x5e6520005e4520005e2520005eb418, 0x5e2920005e6720005e4720005e2720, 0x5a4628005e2628005e6920005e4920, 0x5e2828005e6628005a6628005e4628, 0x5e6828005a6828005e4828005a4828, 0x5e2730005eb428005e9328005eb228, 0x5e6730005a6730005e4730005a4730, 0x5eb238005eb430005e9330005eb230, 0x8906201005e9348005eb248005e9338, 0xa4462010b946201089462010b906201, 0xa44a2010b988201089882010ac46201, 0xbd8c2010ac4c2010a44c2010ac4a201, 0xb5222010ace22010a4a220109ca2201, 0x9c8e30109c4e3010b9ca30109c88301, 0xba0c4010ace23010a4a230109ca2301, 0x9ca25010ba4e50109c9040109c8c401, 0x94506010b5625010ace25010a4a2501, 0xa4a260109c926010ac526010bd90601, 0x9c907010ba50701092507010ace2601, 0xace27010a4a270109ca27010bd92701, 0xa4a290109ca290109ca28010b522701, 0x240000000c000000040ace2901, 0x13c000001240000011400000034, 0x33400000174000001640000014c, 0x7740000056c0000056400000554, 0xbb4000009940000089c00000894, 0xdd4]
private def c_7_0 : List Nat := [0xb0e06084c640a05046505004630421d3d35613634116037325032003d431037003537603500467f0146004a0d034b0e0566304746374600494a0e4a006e3c3c, 0x4f34006f0f707132003c0a7b7a05463d326f0f7071050005463d3c0a7b7a7374757677356134114f32003c321d050a0043544a070d034b05050005086a050062, 0x3011d4301007c7f3003000a0534361f3969671e033148020449020033315531000a3639674a03030066683836003c0a7b7a051a463f32737475767735613411, 0x800506540600017879811a205705000157048109040001574e4a0d0b4b030e1440411904006b6c3b030001793e4a0d4b450e442f4e570b140c6b020002787f, 0x4636e320f12797d7e07000414061017155311165f04005152180600033a156d16510f355e0400020406237c354a470d02000402063c4a1a0d544b0708286a06, 0x40243020002040400043d3f05073c1a06252d5a271c5504000105073c572120030700053c1b1a06070058592e0600010463570772063e101328235c040001, 0x6035b03000801021c020006035a080005012d060003010605000102031a0300033c030002050300070201010001053c4e5720033a156d22164d0100020707, 0x10204065d01000205032902000201052a010008070256020006030801040908002c2b5d0900020308050706060026245506]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 746529 1022624 autsM_0 autsA_2 autsB_7 specs_7 [] 8 8 255 63 59 19 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1022624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_2 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3],[1,2,0,3,4,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[1,2,0,4,3,6,5],[1,2,0,5,6,3,4],[1,2,0,5,6,4,3],[1,2,0,6,5,3,4],[1,2,0,6,5,4,3],[2,0,1,3,4,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[2,0,1,4,3,6,5],[2,0,1,5,6,3,4],[2,0,1,5,6,4,3],[2,0,1,6,5,3,4],[2,0,1,6,5,4,3],[2,1,0,3,4,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[2,1,0,4,3,6,5],[2,1,0,5,6,3,4],[2,1,0,5,6,4,3],[2,1,0,6,5,3,4],[2,1,0,6,5,4,3]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1048056) = true := by decide
private def ptags_8 : List Nat := [0x5e935000566b5000564b500005e34b, 0x52705800525058005eb350005ab350, 0x5eb168005ab168005e9168005a9168, 0x5eb268005ab268005e9268005a9268, 0x5eb368005ab368005e9368005a9368, 0x5e9180005a91800052707000525070, 0x5e9280005a9280005eb180005ab180, 0x5e9380005a9380005eb280005ab280, 0x5218200042182005eb380005ab380, 0x6e1820005d1820006b18200053182, 0x4218a0004c3820006e3020005d302, 0x6e31a0004c31a0005d18a0004a18a, 0x1a94000019840004c3b20004c39a, 0x2974]
private def c_8_0 : List Nat := [0x813500ac44d49c51aa4c0452c140135304c012b95149d8a9146a2102b126c0666974065d872640ac4cc4034aeb02bd6b, 0xa4d3851a8480511440ac4853657a65146452a1101b5f25c011c6a5a5149e840ac51a878069ec9a02061c01c63260085f, 0x78500534e4dd5c500495714501218600452515f180ac43d09c51aa140ac4c263c69cf00e35375f50034ec13004ae08a5, 0x18271a96924a78201114612f365917563b0704c9ee082011146c012c100624a7705cd01117118018514010569896934e, 0x546d1401c214500496458500118c0402871410402427ca0071252401892871c00857707c700210672296924a785004, 0x81ac50c10011079c10011c2b82005089202]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 746529 1048056 autsM_0 autsA_2 autsB_8 specs_8 [] 6 6 63 63 48 18 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1048056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_2 hmB_8 chk_8

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_2 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_3 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_4 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_5 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_6 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_7 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_8 G hModel
