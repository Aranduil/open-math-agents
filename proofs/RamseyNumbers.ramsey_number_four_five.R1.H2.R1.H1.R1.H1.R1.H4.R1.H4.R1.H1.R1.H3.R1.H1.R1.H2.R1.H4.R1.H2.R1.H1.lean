import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 183072) = true := by decide
private def ptags_0 : List Nat := [0x1b063000470630002706300017063, 0x6c1630005c1630003c16300072163, 0x1801b18b1002718b0006e56300078163, 0xc01728b0c00f28b1c05a18b1c02718b, 0xc03928b0c02b28b0c01b28b0c02728b, 0x1002738b1c02d28b1c04b28b0c05a28b, 0x496710005d47101402748b1802738b, 0x4da7100049a710005d671000596710, 0x49c710005da7100055a7100051a710, 0x51e7100049e710005dc710004dc710, 0x4e0710004a0710005de7100055e710, 0x5e2710005e07100056071000520710, 0x5e67100056671000526710005a4710, 0x5d481000494810005aa71000568710, 0x5d681000516810004d681000496810, 0x4da8100049a810004d881000498810, 0x5da8100059a8100055a8100051a810, 0x520810004a08100059c8100049c810, 0x526810005a4810005e2810005e0810, 0x5aa81000568810005e681000566810, 0x51691000496910005d491000494910, 0x49a91000498910005d691000596910, 0x5da9100059a9100055a9100051a910, 0x49e9100055c9100051c9100049c910, 0x4e0910004a0910005de9100051e910, 0x526910005a4910005e291000560910, 0x5aa91000568910005e691000566910, 0x5a4a10005d8a10005d6a1000496a10, 0x49eb10005aaa10005e6a1000526a10, 0x568b10005e6b1000526b10005a4b10, 0x5a4c10005e0c10005a0c1000520c10, 0x49cd10005aac10005e6c1000526c10, 0x49ed10005dcd100051cd10004dcd10, 0x566d1000526d10005a4d10005ded10, 0x4a0e10005aad1000568d10005e6d10, 0x5e0e10005a0e1000520e10004e0e10, 0x5e6e1000566e1000526e10005a4e10, 0x568f10005e6f10005a4f10005aae10, 0x56701000527010005a5010005aaf10, 0x569310005ab01000569010005e7010, 0x456618005946180051461800494618, 0x5d6618005966180051661800496618, 0x45a618005986180051861800458618, 0x45e6180045c6180059a6180049a618, 0x4a0618004606180051e6180049e618, 0x526618005a4618005e261800560618, 0x5aa61800568618005e661800566618, 0x456818005d481800494818002d4818, 0x458818005d68180051681800496818, 0x51a818004da8180049a8180045a818, 0x59c8180045c818005da8180059a818, 0x4a0818004608180049e8180045e818, 0x5a4818005e2818005a081800520818, 0x568818005e68180056681800526818, 0x4569180051491800494918005aa818, 0x59691800516918004d691800496918, 0x5989180051891800458918005d6918, 0x51a918004da9180049a9180045a918, 0x45e9180045c918005da9180059a918, 0x5e291800520918004a091800460918, 0x5e69180056691800526918005a4918, 0x4d6a1800496a18005aa91800568918, 0x566a1800526a18005a4a1800518a18, 0x59eb180049eb18005aaa18005e6a18, 0x5aab1800568b18005a4b18005e2b18, 0x5e2c18005a0c1800520c1800460c18, 0x45cd18005aac1800568c18005a4c18, 0x49ed180045ed18005dcd18004dcd18, 0x5a4d18005e2d180059ed180051ed18, 0x460e18005aad1800568d1800526d18, 0x568e18005e6e18005a4e18004a0e18, 0x568f1800566f18005a4f18005aae18, 0x56901800527018005a5018005aaf18, 0x5d45200049452000569318005ab018, 0x498520004585200049652000456520, 0x55a5200051a5200049a5200045a520, 0x55c5200051c5200049c5200045c520, 0x4605200049e5200045e520005dc520, 0x5a4520005e252000520520004a0520, 0x568520005e65200056652000526520, 0x456720005d472000494720005aa520, 0x45a72000458720005d672000496720, 0x45c720005da7200051a7200049a720, 0x51e7200045e7200051c7200049c720, 0x5e272000520720004a072000460720, 0x5e67200056672000526720005a4720, 0x51492000494920005aa72000568720, 0x458920005169200049692000456920, 0x55a9200049a9200045a92000498920, 0x49e9200045e9200045c9200059a920, 0x5a4920005e2920004609200055e920, 0x568920005e69200056692000526920, 0x5a4a2000498a2000496a20005aa920, 0x5aaa2000568a20005e6a2000526a20, 0x5a4b20005e2b200049eb200045eb20, 0x460c20005aab2000568b2000526b20, 0x5aac2000568c20005a4c20005e2c20, 0x45ed200059cd200055cd200045cd20, 0x526d20005a4d20005e2d200049ed20, 0x460e20005aad2000568d20005e6d20, 0x526e20005a4e20005e2e20005a0e20, 0x526f20005a4f20005e2f2000568e20, 0x5e3020005aaf2000568f20005e6f20, 0x5ab0200056902000527020005a5020, 0x5d4628005146280049462800569320, 0x5d6628005166280049662800456628, 0x49a6280045a6280051862800458628, 0x51c6280045c6280059a6280051a628, 0x4a0628004606280059e6280045e628, 0x56662800526628005a4628005e2628, 0x494828005aa62800568628005e6628, 0x49682800456828005d482800514828, 0x49882800458828005d682800516828, 0x55a8280051a8280049a8280045a828, 0x59c8280051c8280045c8280059a828, 0x520828004608280055e8280045e828, 0x526828005a4828005e2828005a0828, 0x5aa82800568828005e682800566828, 0x526a28005a4a2800498a2800496a28, 0x568b2800526b28005a4b28005e2b28, 0x526c28005a4c28005e2c2800460c28, 0x55cd280049cd280045cd2800568c28, 0x55ed280049ed280045ed280059cd28, 0x526d28005a4d28005e2d280059ed28, 0x5a0e2800460e28005aad2800568d28, 0x5aae2800526e28005a4e28005e2e28, 0x568f2800526f28005a4f28005e2f28, 0x527028005a5028005e3028005aaf28, 0x51473000569328005ab02800569028, 0x458730005d67300059673000496730, 0x45c7300059a7300051a7300045a730, 0x520730004607300059c7300051c730, 0x526730005a4730005e2730005a0730, 0x5aa73000568730005e673000566730, 0x498a30005d6a3000516a3000496a30, 0x526a30005a4a30005d8a3000518a30, 0x5a4b30005e2b30005aaa30005e6a30, 0x460c3000568b30005e6b3000526b30, 0x5aac30005a4c30005e2c3000520c30, 0x59ed300045ed300059cd300045cd30, 0x5e6d3000526d30005a4d30005e2d30, 0x5e2e3000460e30005aad3000568d30, 0x5a4f30005e2f30005e6e30005a4e30, 0x5e3030005aaf3000568f30005e6f30, 0x569030005e703000527030005a5030, 0x498a38005d6a3800496a3800569330, 0x526a38005a4a38005d8a3800598a38, 0x5e2b380045eb38005e6a3800566a38, 0x568b38005e6b3800526b38005a4b38, 0x566c38005a4c38005e2c3800460c38, 0x45ed380045cd3800568c38005e6c38, 0x5e6d3800526d38005a4d38005e2d38, 0x4a0e3800460e38005aad3800568d38, 0x526e38005a4e38005e2e3800520e38, 0x5e6f38005a4f38005e2f38005aae38, 0x5a5038005e3038005aaf3800568f38, 0x569338005ab0380056903800527038, 0x5a4a40005d6a40004d6a4000496a40, 0x5e2b400045eb40005e6a4000526a40, 0x5e6b4000566b4000526b40005a4b40, 0x5a4c40005e2c40004a0c4000460c40, 0x4dcd400045cd4000568c40005e6c40, 0x5a4d40005e2d40005ded400045ed40, 0x460e4000568d40005e6d4000526d40, 0x5e6e4000526e40005a4e40005e2e40, 0x5e6f4000526f40005a4f40005e2f40, 0x5e704000527040005a5040005e3040, 0x498a48005d6a4800496a4800569340, 0x45eb48005e6a4800526a48005a4a48, 0x526b48005a4b48005e2b480049eb48, 0x460c4800568b48005e6b4800566b48, 0x45cd4800566c48005a4c48005e2c48, 0x55ed480045ed480055cd480049cd48, 0x566d4800526d48005a4d48005e2d48, 0x460e48005aad4800568d48005e6d48, 0x5aae4800568e48005a4e48005e2e48, 0x5e304800568f48005a4f48005e2f48, 0x5693480056904800527048005a5048, 0x5e6b5000566b5000526b50005a4b50, 0x526c50005a4c50005aab5000568b50, 0x569350005aac5000568c50005e6c50, 0x566f5800526f58005a4f58005e2f58, 0x569358005aaf5800568f58005e6f58, 0x56706000527060005a5060005e3060, 0x569360005ab06000569060005e7060, 0x566e6800526e68005a4e68005e2e68, 0x5e2f68005aae6800568e68005e6e68, 0x5e6f6800566f6800526f68005a4f68, 0x5e307000569368005aaf6800568f68, 0x5e70700056707000527070005a5070, 0x56937800569370005ab07000569070, 0xa106201099062010890620100569380, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0xbd862010bd462010bd062010b446201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010bd082010b988201, 0xb44a2010ac4a2010a44a20109c4a201, 0x9c4c2010bd8a2010bd4a2010bd0a201, 0xbd0c2010b44c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbd642010b5222010b4e22010aca2201, 0xbd083010b4c83010bc8830109c88301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010bd0a3010bc8a30109c8a301, 0xb44e3010ac4e30109c4e3010bd8a301, 0xb4ce3010bc8e3010ac8e30109c8e301, 0xbd8e3010bd4e3010bd0e3010b50e301, 0xb4e23010aca23010a4a230109ca2301, 0xbda83010bd643010bd243010b522301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xb50c4010b4cc4010bc8c4010ac8c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xb5104010b4d04010bc904010ac90401, 0xbd244010bd904010bd504010bd10401, 0x924e50108a4e5010bda84010bd64401, 0xb24e5010aa4e5010a24e50109a4e501, 0x9c8e5010b44e5010a44e5010ba4e501, 0xb4ce5010bc8e5010ac8e5010a48e501, 0xbd8e5010bd4e5010bd0e5010b50e501, 0xa49250109c925010b4525010ac52501, 0xbd125010b5125010b4d25010ac92501, 0xa4a250109ca25010bd925010bd52501, 0xbd245010b5225010b4e25010aca2501, 0x9a50601092506010bda85010bd64501, 0xba506010b2506010aa506010a250601, 0xac906010a49060109c906010ac50601, 0xbd106010b5106010b4d06010bc90601, 0xb45260109c526010bd906010bd50601, 0xbc926010ac926010a49260109c92601, 0xbd526010bd126010b5126010b4d2601, 0xaca26010a4a260109ca26010bd92601, 0xbd646010bd246010b5226010b4e2601, 0xa25070109a50701092507010bda8601, 0xac507010ba507010b2507010aa50701, 0xbc907010ac9070109c907010b450701, 0xbd507010bd107010b5107010b4d0701, 0x9c927010b45270109c527010bd90701, 0xb4d27010bc927010ac927010a492701, 0xbd927010bd527010bd127010b512701, 0xb4e27010aca27010a4a270109ca2701, 0xbda87010bd647010bd247010b522701, 0xa49280109c928010b4528010ac52801, 0xb5128010b4d28010bc928010ac92801, 0x9ca28010bd928010bd528010bd12801, 0xb5228010b4e28010aca28010a4a2801, 0x9ca29010bda88010bd648010bd24801, 0xb5229010b4e29010aca29010a4a2901, 0x6a883110bda89010bd649010bd24901, 0x62c83110828831107a8831107288311, 0x6b08311082c8311072c831106ac8311, 0x7b883110834831107b0831107308311, 0x7a8a3110728a31106a8a311083c8311, 0x72ca31106aca311062ca3110828a311, 0x83ca3110834a31106b0a311082ca311, 0x7b9431109b5431108b5431108354311, 0x8b1631108bd4311083d431108b94311, 0x9c1631108b9631108b5631108356311, 0xbc1a3110b41a31109bd831109b58311, 0x62cc4110828c4110728c41106a8c411, 0x6b0c411082cc411072cc41106acc411, 0x83cc4110834c41107b0c4110730c411, 0x7b944110b35441109b5441108354411, 0xb3d4411083d44110b39441109b94411, 0x731641106b164110b41441109c14411, 0x9c1641109b56411083564110a316411, 0x9bd841109b584110b4164110a416411, 0x83545110b41e4110ac1e4110b41a411, 0x7b945110ab5451109b5451108b54511, 0x83d45110b3945110ab9451108b94511, 0xac145110b3d45110abd451108bd4511, 0x835651108b1651106b165110b414511, 0x8b965110ab5651109b5651108b56511, 0xab585110ac1651109c165110ab96511, 0x9c1a5110abd85110ab985110b358511, 0x83546110b41e51109c1e5110bc1a511, 0x7b946110ab5461109b5461108b54611, 0x83d46110ab9461109b9461108b94611, 0xac1461109c146110abd461109bd4611, 0x8b966110ab5661108b1661106b16611, 0xb4166110ac1661109c166110ab96611, 0xab9861107b986110b3586110ab58611, 0x9b54419083544190ac1e6110ac1a611, 0x6b164190bc1441909c14419083d4419, 0xbb5641909b564190835641907316419, 0xbc1641909c164190bb9641909b96419, 0x7b984190bb5841909b5841909358419, 0xbc1a41909c1a4190bbd841909b98419, 0x6a8e5190bc1e41909c1e4190bbdc419, 0x6ace519062ce5190828e51907a8e519, 0x83ce5190834e51907b0e519082ce519, 0xb3945190b35451909b5451908354519, 0x6b1651909c14519083d45190bb94519, 0xbb965190a39651909b965190bb56519, 0x7b985190bb585190bc1651909c16519, 0x83547190bc1e5190bc1a5190b41a519, 0xa39471907b947190ab5471909b54719, 0x835671909c14719083d47190ab94719, 0x9b587190bc1671909c167190ab56719, 0xbc1a7190ac1a71909c1a71907b98719, 0x7a906210729062106a9062109c1e719, 0x72d062106ad0621062d062108290621, 0x7b106210731062106b10621082d0621, 0x8354621083d062107b9062108350621, 0xa4146210b39462107b946210b354621, 0x93166210731662106b166210b414621, 0x9c1662109b566210835662109b16621, 0xbb586210a35862109b586210b416621, 0xbbdc6210bc1a6210bb9862107b98621, 0xab5482109b54821083548210bc1e621, 0xb3d4821083d48210ab948210b354821, 0x83568210731682106b168210ac14821, 0xbb968210ab968210bb568210ab56821, 0xbc168210ac168210a41682109c16821, 0xbbdc8210bc1a8210bb9882109b58821, 0x6a927290bc1e8210ac1e8210a41e821, 0x62d27290829272907a9272907292729, 0x6b12729082d2729072d272906ad2729, 0x83d272907b927290835272907b12729, 0xab947290b3547290ab5472908354729, 0x731672906b167290abd4729083d4729, 0xab5672909b56729083567290a316729, 0xb41672909c167290ab967290b356729, 0xac1a72909c1a7290bb987290bb58729, 0xab5492909b54929083549290bc1a729, 0xb39492909b9492907b949290b354929, 0x731692906b169290b3d4929083d4929, 0xbb969290a39692909b9692908356929, 0xbc169290b4169290ac1692909c16929, 0xb41a92907b989290b35892909b58929, 0xb41e92909c1e9290bbdc9290b3dc929, 0x829283107a928310729283106a92831, 0x82d2831072d283106ad2831062d2831, 0x835283107b128310731283106b12831, 0x7b9483108354831083d283107b92831, 0x83568310731683106b168310abd4831, 0x7b988310b3588310ab588310ab96831, 0xb41a8310ac1a8310941a8310abd8831, 0x7b949310b3549310ab5493108354931, 0x6b169310ac149310b3d49310b394931, 0x835693109b169310931693107316931, 0xb41693109c169310b3969310b356931, 0x9bd893107b989310ab5893109b58931, 0xb51e93109c1e93109bdc93109c1a931, 0x7a928390729283906a9283909ca0931, 0x72d283906ad2839062d283908292839, 0x7b128390731283906b12839082d2839, 0x9bd2839083d283907b9283908352839, 0x7b948390b3548390ab5483908354839, 0xb4148390abd4839083d48390ab94839, 0xa356839083568390731683906b16839, 0xac168390b3968390b3568390ab56839, 0xb354939083549390b3588390b416839, 0x9bd4939083d49390b39493907b94939, 0xb316939093169390731693906b16939, 0xbb969390b3969390b35693908356939, 0x835494107b989390bb589390b416939, 0xb3d4941083d49410b3949410b354941, 0x83569410731694106b169410b414941, 0xab589410bc169410bb969410a356941, 0x3b1820b41e9410a41a94107b98941, 0x631820005b182000531820004b182, 0x5b982000539820004b9820006b182, 0x3aa020006e1820006d98200063982, 0x62a020005aa0200052a020004aa02, 0x5ba0200053a020004ba020006aa02, 0x6e2020006da020006d20200063a02, 0x5b282000532820004b2820003b282, 0x53a820004ba820006b28200063282, 0x6e2820006d28200063a820005ba82, 0x4c3820006e3020006db0200043b02, 0x6538200064b820005c38200054382, 0x5190a0004990a0004190a0003990a, 0x3a10a0006990a0006190a0005990a, 0x5a10a0005210a0004a10a0004210a, 0x5390a0004b90a0006a10a0006210a, 0x5410a0004c10a0006390a0005b90a, 0x6510a0006490a0006c10a0005c10a, 0x4b18a0004318a0006e10a0006d90a, 0x6b18a0006318a0005b18a0005318a, 0x6398a0005b98a0005398a0004b98a, 0x6518a0006498a0005c18a0004c18a, 0x4ba0a0006e18a0006d98a0006d18a, 0x4c20a00063a0a0005ba0a00053a0a, 0x6d20a0006520a00064a0a0006c20a, 0x5c30a0004c30a0006e20a0006da0a, 0x6d30a0006530a00064b0a0006c30a, 0x5438a0004c38a0006e30a0006db0a, 0x6d40a0006538a00064b8a0005c38a, 0x541920004c1920006e50a0006dc0a, 0x6d192000649920006c1920005c192, 0x4aa1200042a120006e1920006d992, 0x6aa1200062a120005aa1200052a12, 0x6521200064a120006c2120005c212, 0x4c2920006e2120006da120006d212, 0x64a920006c2920005c29200054292, 0x4c3920006e2920006da9200065292, 0x6539200064b920005c39200054392, 0x4c31a0006e5120006dc120006d412, 0x6db1a0006d31a00064b1a0006c31a, 0x5c39a0005439a0004c39a0006e31a, 0x6dc1a0006d41a0006539a00064b9a, 0x6c2a20005c2a20004c2a20006e51a, 0x6daa20006d2a2000652a200064aa2, 0x5c3a2000543a20004c3a20006e2a2, 0x6e5220006dc220006d422000653a2, 0x64b2a0006c32a0005432a0004c32a, 0x4c3aa0006e32a0006db2a0006d32a, 0x653aa00064baa0005c3aa000543aa, 0x6d4320006e52a0006dc2a0006d42a, 0xc000000040006e5320006dc32, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x134000001240000011c00000114, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0x24c0000023400000204000001f4, 0x3540000033c0000033400000254, 0x3b40000039c000003840000036c, 0x554000003f4000003e4000003cc, 0x5740000056c000005640000055c, 0x59c000005940000058c00000584, 0x5e4000005d4000005bc000005a4, 0x61c00000604000005fc000005ec, 0x6840000067c000006740000062c, 0x774000006c4000006bc0000069c, 0x7ac00000794000007840000077c, 0x7dc000007d4000007cc000007bc, 0x88c0000081c0000080c000007f4, 0x8b4000008a40000089c00000894, 0x904000008ec000008d4000008bc, 0x9940000092c0000091c00000914, 0x9b4000009ac000009a40000099c, 0x9e4000009dc000009cc000009c4, 0xa1c00000a1400000a0c000009fc, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xb3400000b2c00000b0c00000af4, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xcf400000ce400000cdc00000cd4, 0xddc00000dd400000d0c00000cfc, 0xe2400000e0c00000df400000de4, 0xe5c00000e5400000e4c00000e3c, 0xef400000e7c00000e6c00000e64, 0xf1c00000f1400000f0400000efc, 0xf7c00000f6400000f4c00000f34, 0xfac00000fa400000f9c00000f8c, 0x100400000ffc00000ff400000fbc, 0x102c000010240000101c00001014, 0x106c0000105c0000105400001044, 0x10a40000108c0000108400001074, 0x10d4000010c4000010bc000010b4, 0x111400001104000010e4000010dc, 0x114c0000113c000011340000112c, 0x11840000117c0000116c00001154, 0x11c4000011b40000119c00001194, 0x1224000011dc000011d4000011cc, 0x1324000012440000123c0000122c, 0x1664000015440000133c00001334, 0x169c0000168c000016740000166c, 0x16e4000016d4000016bc000016ac, 0x170c00001704000016fc000016ec, 0x177c000017740000176400001714, 0x19a40000199c0000199400001984, 0x19f4000019e4000019d4000019bc, 0x1a1c00001a1400001a04000019fc, 0x1a4c00001a3c00001a3400001a2c, 0x1aac00001aa400001a5c00001a54, 0x1cec00001cd400001cbc00001ba4, 0x1d4400001d3400001d1c00001d04, 0x1de400001ddc00001dcc00001dc4, 0x1e1400001e0c00001dfc00001df4, 0x1e4400001e3c00001e2c00001e24, 0x1e54]
private def c_0_0 : List Nat := [0x2ed2d65fb65000078364e64f00066c66d66e2fc64e00078164164200065e65f6602fb64100077f61d64000064e64f6502f361d00077d61b61c0006406416422e461b00077b5d95da00061b61c61d2dc5d90007795d85d80005d85d95da2d45d8, 0x73374874b75a75d77177a7725da77c77361c77477e77564078077664278277764f78400a5d500a0007855d57785d50007795d55d500073374b75a75d77b77f78178300a65e00a0002f52de5e962f2d665e0006505cd2c92cf00a5e92e600a000, 0x32364f0006a86d870364264f65e65f16b3716420002fe16b16b0002fe15465f0002fe13b65e00067769e2fe2fe0006c06893033150b664f0007036d80306400663b76420006f504a6400005d55da2d461c00000a5dc5da00000a5db5d50005d8, 0x6f86fe6f96ee6fa6ec6fb6fc6f00002fe6787330006423893890003873881b638900038a38b31b20338800038738838920338700066e67769e0003ad3ae24567700064232266e0003aa3ab3ac24566d00064266066c00032a32b0a0660000642, 0x32705004b3e66fb00034b3e46f96fa00032804b6f90006423273280003273283290a03270003e034a34b0003e23e129d34a00034934a34b12634900065e7336f66f71d267a3561b56f80002fe6796f70006426f06f60002fe6f06ef6fd6f66f7, 0x3cd3ce3cf2743cd0006427737740006603273c17720313d37730000366607720003676fc77100064239575d00032774b6f029d75a3493950b767739500034c34d0d575a0003e03e304b74b00066c6fa1d26fc3e77480006426fb6fc000660, 0x6a39077900035604e3117763ef3ec3dc38377729d1d43313b53823050f37780000d70f030a77700035677638230516d0f20d73307760003561d638e13d20335d36f33606b0bb3007760003313320bc7750003ac3b02123cf0003ab3af2123ce, 0x1b63b13ae21277e00038738d1d277d00039366032735677835274b39077d2c816d36f35d1ba38b38e1d27780003563ef3ec38377977c30a3050d313d33135d3300bb77d0000f43310bc12677b77c00077a0f035077b00034c34d12677a00004e, 0x2fe6ab6ab0003b67723276600313d33cd65f31535639336a1a17757787801bb3e33d636f0d704e7813057776f013d3ef31a06b78200004e0d730a78100065f77f21235f1bb3360bc77a3320d37800006771bb77d77e1b62453aa77f0003ce, 0x503e63e23b51d278536135413c77d38c1ba1bb3b13a63ae2c86913a57862167873380b668b68d3c30002fe68f7870002fe69078600027414177d37b13c0343511b678436816b1583a93112167850001a11703113a621478400003104b3b6783, 0x2031b938c78a00032766003177205004b3bb7890006603273b637005004b3e63e235436113c38769a77d1d21bb38c6771ba3b12123380b634968b69968d6987877866926936946956967880006603273cd6ab7830316aa3d03b63703d13c3274, 0x3740f230014016d36936313c38a3861d278c0003c37887893937723276600313d365f36913c3873763336c51bb35e3542126c23ac0b778a3200a004d03474b3903746c406a2036c33ef30634c0f278b0002fe6c36c30002fe6c46c4000216374, 0x7910002c80690f33dc30504f1b732179100039378f2031d73823343dc0ba0f278e79000038e3831b93823340ba0f278e78f00034e3500b778e0003d36603273200a004d03474b39006906a36f78c3df38631a1d278d0003ef3df3b33e3203334, 0x34c3db0f47930003d32453ce39365f2123210a07923b506b3ef3ec7933313420f00ba0b734c7920000bc0b977a3050f01b933d79300079004f36f3dc06b7920003933d365f35e3542123ac78d21678f79036f3367913db36d29d1b73dc32106b, 0x7967970000d730333104e0b931179600038b38e1d26f03e43e334975a0b77950006603270a004e74b3db2c806a36f78c38638b1d27940003563ef38379304e06a3db79300024535d3567930b92ff30513d7930003ec3ef3933313420f07770b7, 0x2ff30513d7920000b90d733179600074b3db2c816d36f2ff1b80b938a3311d20f43867940003d37912453ce39365f66032779235635d79379479579674b3db2c816d36f2ff1b80b938a3311d20f438679200079713d7962ff79600038233416d, 0x3b536f78d13e21238a3561d238638e7791d73053dc0f40f233078d0001bb13c3767920003c36603277887720313d365f78978b79179277821278d3203663b504e0693907910007913933d365f6603272453ce79203421635635d793795794796, 0x4d3e73dc3050d70f23307990000692c83053ef3dc0f40d53307990007981407980003b677238e3831703b529d04d3e73e47977980001d61d231979700036f79306930579400036f3360f37930003db32766074b3b67720313d365f35216e1a1, 0x65f3ce3cf2453113aa04e2123157820003b67723276600313d33cd65f31535639378279179278d79904e38277679a7760003dc3831d479a0003b677279979a36f79306916e2ff7990001d52033b53832c879a0003b67727947987993b529d, 0x31515979b3d13c92121706773927a000078966005032779c79d15979e79f0002740353c83122c821739279e0003ef3ec16b79d00079b3d165f79c0003d23d403179b0006603273b67720313cd3d365f3ce3cf2453aa21235635a776782352792, 0x77a0bc0b73ac7a300014133637677a1b60bc3ac7a200066032705004b7893e63e237014177d13c3511b67a03b57a13ef3ec79d3033683150d31a13043601d277737b0693a53c82167a000036f33606b0f53001707a100078966005032779f368, 0x7a30006603277a03b67720313cd3d365f3033152126cd7983160a03202160ba33430a2ff6ce13e0d37a13df3ec0f07a00003276603b60313cd7723d32123931a17a37a114179814035238e2160ba1b93347980003ef3ec0f03497a2383140336, 0x33637613c7a47a52c80f53db38230630b1d46ce3e70d37a40003933ef3ec3dc0f077a30b0bc0d83547a50000a006b3203ef3ec0ba0f030a7a40007a066032705004b7893543613e63e237078813c38777d1d21bb3096770d369168b78668d787, 0x1ba3ac0b734c0f20d73db7a70003b60313cd3d365f3152123937a674b3db1d22c831d3b51d77a700034929d75a3540b72453aa7a600032030a0ba7a50007336ce6f70d367a3df3870f013c37e37e0003276603b60313cd3d32126cd65f36936f, 0x7a07727a00007a06603273b63930313cd3d365f3033693152126cd7a437e3497a50a032130b7a77a63db7a834c0b73aa3ac2457a00000f20f43ef7a80003e73dc7a77a70003043493273b60313cd3d365f31521230339332130b7a73e41d231d, 0x7a70003d33cd65f7a73ce3cf2453113aa0342123157a70003d33cd65f0b73493333421b67957a60d330378e0341262ff7a70003e46f01d438a7a600033232f0d77a400079278937066032704b3510503e23e67a013c78b77d1417a30007a33b6, 0x3d33cd65f36a7a71a13673557a916d7aa1b63333760b71bb3323540d71d504d30533300079538213d7aa0003d33cd65f3553ef3ec3dc29d7a93540b70bc3427a900033275a0f07a90003d33cd65f3673553637a47a77820b73423410d712678e, 0x6603273b63933337720311b67a037678b1417a90003b67723276600313d33cd65f36a7a71a136735533374b3db16d3ef3ec3dc7a979513d7941d73b535406977c3053330003d33cd1b67803873763541d21d738c7a90003b6772327660031, 0x2173c831215916d3112ff0d70b93317af0003de3b705003032a7b000004d04e3de7af0003ee3cb3b50306607ac0503b67ae0003d06d82746607ac3b53b60507ad0003276600677ac0007a078b14113c1b636839379d79f7a17ab0007a03c37aa, 0x7ad0006403b73de0300506606400003ee6406607ac0503cc3b53927b12176400003ee03032766032104b0672123e03703b13af1b61bb3873851d27b10003ee7af3b67ac0306403b77af0002fe7af3ee7b06406607ac0503cc3ef3b5392154274, 0x6790110002fe32766079b0313cd1540360340a004d0503e33b306906a36f3c60673df3933ef78c33531a3757ae0f21d235233438e16d36836a0110110003cd33531a3750f21d233438e1b81b63a83ac2127ae0003ee7ad7ae2740357af3bd640, 0x32766079b03437506906a3c404d04e3de3c40003bd3ba04b3c40003c83c40673750002fe32766079b0340a00310363cd1540113b53bb06c06904b3933b336d04e3563663673e72121d433536e31a0d50f567a34133614138e1b93aa0b734c678, 0x3522453212123b13af1b61bb3873851d201100036836a30013c0f23873341d238d38c20378c0002fe3c432766079b0113d11540340a004d04e3563663e621204b7833213be36706706c3ee39206a24536d3a13ad1d43791411b63813c4000011, 0x7ad0003ee7ad3d13d40303276600117ac3703b67b005004b3923e23c41bb3851d27973873191b63962451b93af78c0003a92123ad3ae2453c40002fe6603270a079b0340113d11543c43b33bd06906a05004b3923ee3de3e00673703c978c16d, 0x3ec3c916b3681a136004e7842ff3c879378400066032715979b3c97ad1707ae0002fe36f15466032778c3703b605004b3923e63e277d77e2172450113c93203112127ad1b635139613c79736a16d3eb77733c3320bc7ad0003a535f16d13c368, 0x36a7b200066032738777d1d238c14036a79c79d65f06b3d03123001582140f535231133f04e0d330933f00079d16b2c83eb7b10007a37af7b00007a978966032704b0507a07aa13c7ab78b1417ae7847af0003703e63e277d3511b63b57a13ef, 0x32704b3e26fb3871d238c77d78935439214114036a79f7b133f3cc7b500037033f1b67b365f77e36a35f1a117035b3ef2163c80697b42ff1400f40b833b1d21b931933f00036f79306916e2ff7b40003d03d17b235b2162143b17b3000158156, 0xd30f47ba34933434c04d0b739b39a2147b90006600507b97ba3053310d61263bd78e21639a7b90000d30f430a7ba0000a004d06a3bd3162161563527b900074b3e429d7b800066032706706c3ea3ee16b7b70007a37b07b57b60006607a9050, 0x30b6786797bc0003d03d12747bb0003276607b606c3920507b80673a33ee3ea7b736935e13c36c3810317b97733e729d04f1d73bd38c3802161b535239032001706a3163160002fe01701700032766036c0310501d238c2031d737f3be7b9338, 0x7b606c3920507b80673a33ee3ea7b731614136f38177213c1b67bb3681591a179b3be77e29d04f3bd39a0337bd2ff0b830b7330f06f77be67b68167d68031600068232e7be0002fe7bc1b733531a0b867a30a6786797bd0002fe3053190b867a, 0x7c206c3c67c30003280677c20006427727c10003280317c00006423167b60003276607b606706c7b73ea3ee3920503163873046ba13c7bf0f06bb36936836f3031591a177201179b3be31931177e04f1b731a31600013c1413697bf000327660, 0x32c3296d86f570303004a0663b703000066e7c61bb38d7c700066d69e1b67c600066d69e3896f87c46897c500068934c34d30c1266890006f834965e1b566d0b76773ad69e64f1b974875d1d26fc7717743937b62163787c07c17c37c4000, 0x6a96cc6dc6cf7046906a26ac6de6d17066926a36ae6e06d27076936a46b16e16d37086956a56b26e36d47096966a66b36e56d56d670b6976a76b46e66d770d6e70660660000660670f116c30206600078304a13c1553700660003143020b704a, 0x3138867a67b67d3cd67f68a33d1b513b1d23560300002fe0300313cd0b60d33563941543d23d33bc27432c04b39d3133e715a29d3b336316f68a0003d33292183b132c0003d23d32173290002fe68a68c69f6a06a86c06d86d96f570368f6a1, 0x7336a300034b6f66a03876a11d36a200064231c6a100069069f3e43e304c6a000064232a69f00064232b69000034968c0b768f00064230d68c00066d66e7c57c738903067a0bc0667336f713b00064230c0660002fe030689308337678679066, 0x3ed2c86d300004e06a0343b36d200030330965e6d10006a535636b65f6cc0006a66ae36b36b0006426916a77866a96ae00068b30468d7876a90006ab6da6aa6dc6a70002fe6dd6a600035639416b6a500066d67a64f3896a40006a36f76a3000, 0x6d66d76bb65f7bf3143891bb3b06d800064231b6d70006426ba6d600066c6a36a46cc6a20d369f6906f86d104e0346d23b30686d33ef3843a76d46d53023501713133010bb6d50003a83851ba6d50000f134e34f1260f63343852036d40003ee, 0x24504e16b39039a3a96d36d86d80007c21d31d86d83141b61bb3986d800016c1413616d80006d86ad6ad0006ad6dc6ad0006426af6dc0006426ad6ad0006d86d96d80006426aa6d90006ab6ac6d80002fe6ac6ac0006d56a16d86d500066c387, 0x70b70900064270c70b00064270a7090002fe7097070006427047040006a67056a77067087037040002fe70770300066c3876ad6d76b06d83b06e33893146d80006dc6dd6e30006423886dd0006a831331b1416dc0006a569f1bb3143b13267bf, 0x7c80003150d735e7c83016d70b93900f30f43851d27c96f630d30d0003496f532a66030d3177ca04e30d0003e03e30d47ca00032874b7c900066c7c57c206c3ee36f0f43903b32157c80006427917c500038c38d20370d00032870d70c000709, 0x3c33b67720313d365f79178d7cd7ce0003567cc7cd0692c816e3ef2ff0f40f333614035d3300b87cd00036f14020335d2457cd3a830506a7cd00035d7cd0b87cd00035d3302450f43a87cd00038b38e1d27cc0003af3b10b77cb0003af3b0245, 0x7bb21716c3453d43c40bc7d20000d720366c7c977d0d33497d03523907b416e0f415a78c7d00007c81b73b17cb1b67d03377d17d00006427897d100020366c7cf7c206c3ee36f0f415a3903371b77cb7d00006427ce7cf0003db32766074b7a0, 0x7d000034934e0d37d60002031267d21b70b935d7d31711703ec3ef7d577b3497cb7d30003286426a53af3b10d37d474b6f01b631c7d500064238777d6f07d400036f39215a1590d93457d300012620335239013d16e7930f436835d15a3a83ee, 0x36f3a80b921830778c7d900036336a13d7d80000d72037d00ba35239013d0f43686d316c3ef2c83857d37a87d73000687d00006423207d70000b61b57d27d30006423047d20000d720331530d7d03071267d27d37c81b73e33b10d37d60b7689, 0x7dc0006427957db0003707893337a07913276600313cd7723d365f3933db38279a7a120338b7953e73567db21273367a6f779500034929d75a3e60b70d43937db00077d7d47c934904a7da0003153b13a77d91702c835e3b30b92153367d9000, 0x6a35b2ff7e07e10002450b93013310f40ba3a73153b12c878c2187e000078966005079f36a1a11590113d13c92ff3117ae1701403923352150f23c87df0003af3b11260b97dd6d70307cb3497d66f67de00066c06c7db7dc1b67dd0006427b5, 0x79b3c97ad2c87ad0006600507df3547897bb32704b3e23e62742150333c979c31136a7e116d3907750d37817e30003701bb3277e179c65f2742173cc3c83b116f06a35b2ff1b80ba3193381d27e200067736a35f21279b3cc2742173c83a616d, 0x7d000066c0507e00007de33630766c06c7df7de0006427ad7df0007897bb37066005032704b3e23e67df3547e277d7e33c87ad03521777e3123cc06a7e03a63ec79d77577c0d330a7ad0002c816d3112ff0f47e033816b65e37d7e0000660327, 0x6890301d831b6f07da3560d377d33213c7de0007336f767a0b61b533238d13c7da0000f40ba16e15a3ee7bb16c3cc7a83ef2123000687d77d90002030d77d036a7d813d3521b70ba3b13af3157d90f43b37da1b67de36f2153927e03070300d9, 0x3560ba7d91d43e53e73656fc3071260d63663dd0f47e23eb3e839f0b63496890f139f0000f077b3490d47e20003dd3de1703dd0007d03560ba20335239013d7930f46d336a36816c7d93df7a83ef3663007de06869f7d90006423690503010d9, 0x3653300d512633c3363071b915a6fc3523bd1577e300036635639f30320313d7e333c3363071b91597e43117e30006420117e400012635034e3dd1d43527d90b90f33927e30003b33907d07d90002161b93387d00003e63e70d43dd0002037d0, 0x7e900030336a36833012633c3313363071d615a66c7e513c3707e606c3d93926f93bd1572157e77e800035231104e7e70006427ac7e60006423e17e500038738d65e32777d6f074b04e78130a3300d53e43e104b3e100039f2033563667e336a, 0x4b39d3b07ed1b633035f36013c7ee0003693601a136000032803465f1583cd7ec7e70317cb3d12147ed0006423283cd32a3110312163d07ec0000d60d93db7eb0000b90bc3a57ea00033c34f3363071d61b966c7c17c87cb3b17c933777d1b6, 0xd635033b3927cb1b70f60f33eb36d3827857f303115a3bb7850001711703c97f30001262ff04e0343523b333406a3850f53a73841b77f200014114038e7f100004e7977f000035635f7a40b77ef00064232834e35030933803432a3903db216, 0x3432a3051263507ea7eb3547ee7f36a53e62167833203cd2127ee00064233c12634e35030933803432a7ed7f37f300032838d33c3093383301a17e72160b93b01b67ef39378504b7f30006423281a104e2ff0d732a7e734a7f07f133c7f20b9, 0x7eb39235433b34e7ee3eb3091d43dd04e32a7f338616b33013d1707e73911b77f30003287ee33c12633b1d43507ea7eb35438d3093387f47f33c80313cd65f77e3301b713d7e77f30003283e63e704b7f40003286423eb38d33c30933836d382, 0x35034e3300d913d7d87e71b77cb7d07d93bd7937c115a7e87d80003313130b97e800039f3032037e37e813d7e71b77e91260b935034e3927cb0f30f61b97ee7e30007ee33c33812635034e33b7f33903b31b72167cb7ee00064233c1263507ea, 0x20339f7e37d83567e91260d63503307d90d913d7933673527d03bd7c115a7e839f00033c3363071b96fc7c17743e77bb21229d7d73bd0337e90007e339f3032037d833c3313363071d67c17e03bd1577e71b77e97d80007e339f3032031260d6, 0x303700f67f40003b33902167f30007d80d67e07b73b63db7c17937e900039f2030d67e335239016f13f0f33857e300012634e35039f2031b77cb7d91b90f330933838565f16f06a7ec7e30003363077c17b73b67e07d80006427b77b7000, 0x2037d80d67e37e96d765e7f57f670d3903b31b70ba0b97c83b131366e01815a1570303630d90180007bb65f3713d40f42743b37f600020339f7e96d765e31e70d7d80d636f79337b3903b365f7f31b70b97c80343cd3b166e01869f7c07f47f5, 0x2fe6bd6bd0002fe0160160006427887f500064230b7e900064279f7e300032879c7d80007930f33920b97d87d26d66d737d6bb7b77c116b65f3cc37d00065e3850f416f6d131106a7d800039f2037d87e37e96d765e0180f40f338501800039f, 0x7b07f50006427927957a97e300079337d30766c7b77c17d879d3b67bb0350f22c86f97e37e93d97f57f87df37d0006427f77f800066032704b0503613547897bb3e23e60d330330979c65f65e03521779e3cc6ba3210166bc6bf6be6bd7f7000, 0x2741587f57fa3c41b67fb0003ef3cc7b365f3c436a3543921703c40006427aa7fa00079278937066005032704b3983e23e67f86ab3d06aa1d27aa7f92452163af7aa00035b3523111bb04e3363090bc0d33407f90003ce7822453967f8000642, 0x65f3cd3b87fd7c069f0343b33c204e1d416b3e63e70190303860f60190002036d765e37b65f36f31e70d7f43d01580347ec3111b77c83b11b67fd00033630766c7b77c17d83c82747fc00066c7b77e33eb6fc6f97d116b3e27d83703c83cc77d, 0x3b865f3c23386d03eb0d73e63e73bf1d30303dd0f63493923d56cf2177fd39c0b639c0006426cd7fd00016b65e65f3713c20003b37fb6d765e31e7fc3cd3c27c016b69f38504e3e63e71d30303860f63b80002037fb6d765e31e70d7fc36f37b, 0x65e70d3713383b816b6d03dd6893083026f60d36cf15a3e67fd3131d30b621839e3dd00020339f01837d7fb6d765e37116b3e83eb7fc1260f60f13923d57d60b93bf3901d43dd00032879b3b800039f01820337d0197fb6d765e70d7fc3b31d4, 0x6ed7b73496890f139c0003713380f437d0006426ec01900020339f01837d7fb6d765e70d01939c7bb65f37c3387f61d40d73e73e61d301800020339f01837d7fb6d765e31e39c3dd65f0343cd69f7c039c00039f01820337d01939c2747fb6d7, 0x16b6d33cc00d0d70d33bd3e01d300d00034800d34f34e12600d0006426ac6af0006aa6af6ac6ac0003d43c13b77fb3c065e27433836d0f47fe0006427fb7fb0003873dd7fb0006fb38831b1d31d83e63dd0006ab0196d965e37137d16b3eb3e8, 0x65e00d0007fe3d400d2743b580265e3c237137d7b13e87c269f69003200d0003d400d2743877d27ff6af7c60326b069016b3cc7c28003478018020003ee3ed0f60f53508010000d70d37c98000006423197ff00036d37d65e3877d26af7c66b0, 0x3b124531339d15a1d737b01a0003496890f17fe0003d400d65e3c237d36d3eb3e87c269f69003200d00000d7fe38a6d78021d83c100d0007e07b73b67fe0003d400d7b779d3cc16b7b13eb3b537d0f20f403565e30e7ff06a00d00000d37c6dd, 0x4e3633d71d38040007c28046900328040007c234612634730134f15a0f13028040000d70d33e03e31d380300016b65f3b780200001839c00d65e3c233837d6d036d3eb3e87b77c269f6900323d27fe6f66cf0d37fd3bf0b604c3907c801a314, 0x30069016d7c03d38067c13013137c60b932c6b03520b680204e30e30e0003d33d215980600039c6af7ff38a7d238700d7b76d77c66b016b8028038046d37c28050f135030212614130180400034f34e12680500036d80480134730130f15a157, 0x36a30e0007336f767a6f61d21b56a501a00001839c00d01a3877d238a7ff6af80479d30e36d3eb8028038058073477fc7c127430130f3b815a15704e7e704a3632151d31d839800d0001263503467eb7ea03239235430017080700039c0f2068, 0x7dd3877fc0003673c13e71b639c13c39333034636917115914136f7dd00013c36914115a3363c00d839c0003eb01836d00d80330333801a7ff04e3903db1d330e1268070b93503467eb2143983923a67dd38930e0003313470332156d76dc140, 0x14136837c15515a3d380a00031e7f180a0006fc1d36890663e67eb80900066d7c67fc6fc8080006427a97fc0003eb00d30e3b77730f07fb33801a30e0006427737730003676a57336f73b77730f03387fc1b538731b13c14136977300066d67a, 0x8093677e380a13c80c36980800014138d13c36880c36f15a1597bb3d421280c00014138d13c36880b1a117117080c37b15a1593c980c0003286422123cd7ec06a0346d23c83b33620311d332b3dc04c80c0003851711703ef80b00031731e80a, 0x8088091d37eb66c7e07f53b83e236a2741d237b3381400d73543901bb0ba35f30e0008088091d37d26890667eb7ea3983e21b61d23a53380d70ba35f13c3683607eb0007d23db7e33930d77c66890661b63387ea3b01b58090007d23568081b5, 0x8038088090006423338080006427928030007c67e83563671b57fb7e80007c636a7e81d21b56f635f6890661b60bc3b07e80000187d27ff6d78031403037e806a7e73ef16d7e80007bf13c79336936815a1593d47eb00000d01836d30e7d2, 0x7bf7eb36f36d2747eb00066c7e606c3b87e880e7bf7eb36f36d2747e80003ee3ea36a3551b63a31bb36f27415936d77c80e0001d37e03d97e800000d01830e37d7eb7e880d8096fc30e00037d7f58091d37e07d13e23cc1d20f47ff30306a80d, 0x15981300069f36a3673181a104e3638120007bf14036a81100069f80f36a36731830204e0f63633011a181000001800d30e7e83b87c27eb80f36a3673551b68101401a13073637a40f67eb0003013130f30b93a181000013c17136980f00080e, 0x3021b60d939881300036a3b87c215938f37b1b61b535f8130001d37e836930131331713c0b936a8143b87c27de3e63d97e70f315636d81000001800d30e7e87eb81081336930131313c8147eb0003143020bc81400081136f81213c15a3683d4, 0x3ca04c7e236081000030712615979336d3eb01a3496897e90d403234b3623607eb8100006427977eb00017138136f16c15a3683d41597e800000d01830e7e87c67eb1d334b8108113076d781313c3683623601d20d733830e0001d3813814314, 0x38d3873071268103683307e215a3cc0f43d436d2747e20001263d37931553eb3cc77b7e20d934b3e677d7e20003071268068101553d43cc1597933eb01a77b3490d90d43e634b1d28100003071268103d43b834615a69f69079336f3eb1703b4, 0x8178188190003e23e63273871d233838c0d31ba34968b35c3a668d1402c87873613eb78669a6926996936986956968180006ab6aa1d28163386770d369168b78668d7878170001bb3360bc77a3480d38160006427a38150006427a08100007e8, 0x7e20006427b581a0006607a905032704b3e26fb77d7b58197a014178b7b50006fb66005032704b3e277d1bb3871d238c1ba3b167720378935b8197bb7ad2152123093c83343cc0f48190003e277d1bb3871d238c1ba3a63b16773b52c83c8216, 0x36f33636d3eb17012601a77b81c3497ea0d90b70d439877b00035b3a621481c0007d17c030781431466e2131b53b081b0003b68127c07e800038714138d7e87e23b639315a3d315521366d35a1b57e20001417e87e281081566c6fc81a7e51a1, 0x81d7e227436d81e7c23810f306c3077e200066c3143023073130bc81e0003d43b87c13143132187e200030e38700d0187e236a14080638d77b81d1593d43b881b81277b00079336f33637f0f67c230281d00036a1a18067e881b3d43cc159793, 0x36938782138d8223073130bc7756897da8003567da0007718091d26f934b8220001bb3133548091d882100066c31481e3131bb81e0007e282066c3143131bb7e20007c237f6d30f48053323310f681f3550d96f93d98200000b70bc3a381f000, 0x7de1d23e68240003b877b30e00d01833837d37738d36d7c08232743b634b7de3e63540d78161ba3903b10ba8240003287838230003d33742743740003d43d21558220003877e281e7da39335f7de6f93e634b1d233837d0ba0d73907e200081e, 0x37415582416c37f6d337d0f48053483310f638181f8257b61ba6773b11b530e00031369e1ba1b53b182500000d77b36901830e7e282282469f69066c82531782400037403215536d3cc06a82500077b30e38700d0183b88243747c08233b634b, 0x37400038a3d437837033737c27417136f3b51401d73651d26f634b3e43490d43e400030e00d01836a1403743d437033715936f3360f637400036a80638a7c066c3023148123070bc81b0d937d3923820f637400000d01830e38777b3697e2822, 0x77b1d23e40003287b877b00000d3743698220181553d32747c136d30d37d3e400030e0303013130bc6770b912600d31736901838a8251b535635f3b17e730d82221733079315636d30d00030e00d0183743e415a3d315536814079336f382171, 0x183743e400d30e3b87c03d32747c136d30d37d00d00066c3023143013130bc30e0003e437401830e38a00d3d437837037c27430d66c77106c1d23b577b05000d00000d37436901830e38a8223e437837037c27430d66c06c36f3b51d70503e7, 0x13c6823746846856861b66873b139e3291d368837400038d3e41bb3b168300038d38c1ba3e400037169f66c3133253b006a3eb30d14116c37b38d68237415a6843c16861d36873bc6883bc00068268337400031404a1b670d38c33900d30d000, 0x6f767a1b50b633830903436d6840686853ed0f16860006840683ef68500016b06a30368400070470770b70c0f13eb3ec0683bc0006d56a266c6a36a46d86f867b33837167d0d30f036b70468070768170970c3bc6833743148141bb307374000, 0x7e20006ec6a76ed6de7b80002fe6de6de0003871b538d38c20370b0003076dd1d20d333831e6d23860f18016d80007336f767a38e6871b56a56880006427cc38b6f06870000a06dd6866a51d20d33383090346d236d3860680f13ed686000733, 0x34c7d41b67950303a70006423283af3b178e2037cb34f0d90bc3920f53a779d30335d13d2ff6d23432133d43700321b632b77d74b3a70000f10f66eb80136f16b36936215a0d43673620003286e86e80002fe6e66e60006426e46e40006427b8, 0x37b3497bf1d81b836a3543923981700b73a67d50006423283db3b33903eb2031b73a77d534930a34c0d47cb2161b937b2742150333d479b31330715a0d904a3983a70000f07d52161b93717d50006423901b72033db3b33eb7d06a53af3b13a7, 0x14116b0f032e7cc7ca36e00082565e65f37237200035e31513e0342ff8250003b038e38c1d81b63543923a914117016b36a8240006426a534930430a7ca7cb0b71d22143a937a16b6d231581b0002161b97d037a37138e38c21427416b0f01d3, 0x81b00016b3a91b638e38b65e3720007d51b83b081b36e2143b137279d82465e38738b1b636e0006423283b13b06a535e35d82513e8062ff2130323cc32b31a0f074b3381d23720003286423b06a536e8243723d43d279b7892133143133a9155, 0x3720003eb3903b33db3a736e36e00036e34c3e02161b97d03710f036e0006426a57c83e038738c6f01d23e00006a56871d33e00d337233213c3683603e00007d536e81b36e00081b3af3b024581b0006a581b7d43726871b61d335f13c368360, 0x31316b3e00318063d336a15a3e000064232b04c3e778131e3187bf3e00003286421b92167d03a737137a0f03b627430a3d303203132b3a70002161b97d07d537134c0f03a70006a57c81d638e38c3721b63153b135f04e24513c2ff35e3681a1, 0x64232832a30a0313cd81b3383710f082400064221277e32224581b0006423283931b666d7923e032a30a0310b63cd3382127d50003286421b666d3e00b633830921204e3cd3e703104c32b3e00006423281b666d33e34c30c2120bc338371, 0x4e3e53e629d33e0006421d334a6f47891b982681b33e6ee0b66f333e0007336f76ab6ee6aa6f267a6ee0006ab6ec6aa6ee6f16ef6ee0002fe6ef6ef0006423287891d337116b0f034934c30c0d93e678131731e1b87bf39836a04a806031826, 0xd404e3e630c00032833e2031b938d1b736e1d435313d2ff3913eb7d030933c3c804e3e504b1d33083860d90d416b34132e34e1550f53143920bc3a70006a51d604e31e3240a037200064236e3eb3721b938e38c3a73c87d51d378982433e309, 0x36e3eb33e2031b71d435313d2ff3721b930c3e704e31e7927957a930c00064233e1b736e1d435313d2ff2033eb1b938d3a730c1d334a3e539704e0d31b631e3046a93ae7897866913c821203337b30c0006423863700f078934934c30c31e0d9, 0x3283b61b666d37204e32a30a0310b63cd3382123720003e73df29d16b36736680c37200020338e1bb31313e1417e73df36716b34a0006423b630931e20338e38c31d1b67d51bb66d3130b613e3046df30a6de03204c6ae37a3e778233e000642, 0x3df29d1d416b36736615a3b534a14131b1b566d1b621337633e00015a16b38338b0301701b536866d1550b734a34a0003493420f00f578e34a0006423283b633e34a38d30737238e3860301d40bc3e732204e32a7770313383cd21233e000642, 0x3eb3b67e333e6a51d670d37238e38679a03020316b31e30704e7e70bc77713d3b031378e36a0f515a36f33e00064234a1b63af3b01bb31e31b30704e0bc0bb32a30a3506f068a37200064266d3221b62131bb21837634a0006423b633e1d63e7, 0x66c32c3723b12451ba39037b04c2173bf3720000bc2133073af1ba3720000a07336f76dd6f667a3bc6866882033076d86a51b50b670b33831e0342123cd7e23d06e06e16e46e56e66e86ea3626857ee3b333e04c0d43e536200064230c3a536e]
private def c_0_1 : List Nat := [0x69b0002fe69d69b00064269b68600064f3743a700066c66d13b68f3723740006a269f69066c6d53743086a13626f837c33837131f38e0d306a00d3723b039d3a730737b0d939e2133413d227437200069f6902031d736d3bf0323a700069f690, 0x6600313cd7723d365f3b536f6ef7991d53826ef00037077236f3b57893337a07913276600313d33cd7ce78d7902166ef00066c7e606c3ee6d800006c7c26f97e03d96d50007fd6ce6fa68669b69c69d00066d75d69c00069b69c69b00064269b, 0x66d1b638738174869c1bb1d27b67717c300066c7c07c17c37900007c27e67fe6a47336f778200066c66d6f11b67fc6f23876fc75d74869c1d26f200066d6771b61bb38d75d00066d66e3927fc0506f20006426ef6f10003707893337a0791327, 0x3e732738a38831c38b1d42037d016b3677ee06c36f7723bd3c10332163207ee0003b67723276600313d37a07913c33db7b414178d7ce7d521238a67a7ee0001b938638e06a20336f33616e0f32ff7d50003df06706c3ee7d00006f27b778266c, 0x77136a77b7b91407820006427b97b900066d38e37c3370b73497330f06f778e30934f80581b6d20bc3052ff7d739213d1b70d835381b0006f27907823ea7b77c33377c47d238a7330f01b96f73037d781b7798240006427ee81b00067a3873dd, 0x33f17079b82781c3c88280000692ff0f40f33478270006427ba8260002162143b882400066c66d1b67fc3877dc6fc6f975d1d234b81b0003a76d56d806c7823556777b67b900066c66d6f27827b73ea79082481b1b675d38738138c3927b6050, 0x373573700300072371e71f7215b05c972672472572600071e71f72175b72375c7230003a769d66d7b97fc81b6fc7d17e03ae3ad6773a03548247b63923c83c406916e16b82682930382a7b90007df80982a0006428288290007b136a660327, 0x5eb75c0005d961e73875b0005d82c97380001fe26f2c450673600073473500273600200000a00200200000a73573500000a7347340001ee25d71e5c92e57235ea2501dd2a65017260002561e22ad50472300000a7235c900000a5c9738726734, 0x82946109182b00000a4614610005c960b8290005d821f21f0005d80707fc00000a5c25c20005d932763075c72361b5ee5d55da2cc2d12ca64362207c22b22407546a75c00061b71e2cf5d95ee7385ee0005d82cf2cf00075b5d56305c12d1723, 0x7523a09146c23a0002cc4615c582d46100082c2dc6217386122e55c960b82d00062262073882c00000a5c55c50006413272390914614610005d93272212cc4617fc06d5da46c2ca2246224610005d806d06d0006413275d55c27fc21f73823a, 0x3b67723276600313d365f39374b3db78d7cd2122167d533423a79314078f3ac3ab24523a0002126c221625d65f32700338a3346c50ba6c43306c30b80f23493ce3ef3ec0b733d1ee7265d90022ec7365ce75c2e564182b46175b61e6085c5224, 0xf22ff23a0007913c36603273b63937720313d365f23a14137613c77e1b636835a1a12123573ac24523a0003b67723276600313d365f39323a79938279a7a11d52033b538b38e06b1d63063563e70f52121b93423aa67a0b775a7336f723a000, 0x30468b68d7877867a03c37723276600313d365f23a79121269235669378174b6943572b51413ef7a13570001d26943862b53570006603273c379123a05004b7893e63e237014177d13c7847ae36865f79b3cc27403516b3c83003ec06a16f, 0x2ff3ef13e7a13570007a03c33b67723276600313d365f7912127986cd36837e37e0007a03c33b67723276600313d365f39323a7913577a23767997813eb3df2b53570007a03c33b67723276600313d365f79174b3db78d7cd7d50ba216334376, 0x2c837e0007a03c33b67723276600313d365f23a79137e2b53ec3eb7a179914137e0007a03c33b67723276600313d365f7913ef7a11417993863821d637e0007a03c33b67723276600313d365f23a79135737e3560d33e33d66f004e0d72b5319, 0x7913c36603273b63937720313d365f35737e74b3db7b414178d7ce7d521621238a3346c26c56c46c33493827cc1d214033d3300b70b83ab23a0003b67723df3e72b53ec2c80f23b530b04f3820003b67727a023a37e3df3e72b529d3ec3eb3b5, 0x751de10209111a1f64043ab0002312b528b37e38227c37e0002a622353e38200023128b2b571e5c92e55ea2ad28322a54137e0002402992c45443570006603277a03c379123a05004b7893e63e237014177d13c78479f7ae36823a0007a023a, 0x1e346c5eb61f2ca46c0000751de10240246c00028322a2ad5414610005d93493276413ab3ac7fc7383c382909111a40d3ac00000a40d40d0005d80fa3c30006415d93493275d55da5c52cc2ca09111a6220751024133ac0006415d975b61e5c5, 0x79e3cc32101669269469375c00023a7ad66005032704b3e23e628b7893700033ef3ec3c979d2b50352173033153213a60d30f42311bb34c35777d37e0022ec5ce46c6cd0003492312b528b3275d93ac2e563046161b5ee5d55da2d164307c109, 0x32704b3e23e628b37000377e79b3cc0353216922316936942b546c3575ce7980007897bb37066005032704b3e23e677e79b3cc03532137e69269469378f00021724579b35b2121b63aa78400066032704b0503613547897bb3e279c65f035217, 0x30468d1d278730978675c31536a16d78477e78f3cc7980f434c75c00023a7ad78966032779a79c0352173247987980006cd23a7ad7897bb37066032731536a16d79821724579b35b2121b63aa79a0000022ec30468b68d7877867897bb660050, 0x503273546cd27421503379b79c32031521232000066005035423a7ad7897bb37032704b3e23e63c86cd2c83d97f730475c1d277d30938c1bb2031ba6773b13342120f43cc6cd00066032704b0503546cd2c83d923a7ad7897bb3703e23e668b, 0x1de6cd5ea2e56415c50911f64506cd0005d97385d51de3270754612d161b64307c1e344b6cd00078937066005032704b3e23e623a7bb7ad32079f30331536a0d31a115979b3c92121707a53920a06773211bb78477d32000023a7ad7897bb660, 0x5d55ee7fc78f3c34616302e564182909111a1f63ff7980005d81db78f0000032b528b23135737e6cd61f61e61a2dc61975c2e56117846cd00061261a2fa78400061e61f2dc82960a2fa75c0000032b528b23135737e0022ec5ce5d9327738075, 0xf53a66bc0006bf3707808163cc32777d33637b1d23046ba0d36bc3486bd6be16b35f6cd79834e0bb0f53a679a0000032b528b23135737e0022ec5ce5d97987385d52cc3ab2e56304612d15eb7980000032b528b23135737e0022ec5ce61e2cc, 0x46c0003b53703e23e67803cc8167b167735f79a46c81846c0002313708163cc28b0036bc1d23380d368b68d7877866926936942b537e3570022ec5ce46c34c0f40ba3a546c0006bf3708163cc3273046ba0d36bc3473486bd6be6cd79834e0bb, 0x36f0d704e7813057776f013d3ef31a06b23a00023a66032705004b7893e63e23703203b546c35439833f79b3cc7b136a1a11708273c881c1b638777d1d214038c3200003703e23e646c6ab3d03d16aa1d28177b27f92452163af3b11b61bb77d, 0x6bc00046c2c426f1fe1f926a2c15086aa00000a0040040006423765b000046c00346c00000a5b046c0006427993aa00064223a32000066032723a3203b63557720313cd3d365f36a3677a71a13333ce3cf2457753aa2123157787801bb3e33d6, 0x6bf00064278d6be00046c66c66d78206c3207b181b3707db7c07d17c12c80693cd8093d33ec7d726f8107c52c42163aa7d53345b038a8050b733d1fe6bc6bd1dd2a62505036bc00046c71e5c92dd2f45ea6bd00046c0020045dd6aa2f42dd630, 0x74c00061d5d96cd79c79e5b917c2247a57a700032879f7a500023218b08641d79f00000a5b95b90005da5d561f61e2ca79e0005d961d73879a60079c00032879879a00021f7787fc23208618b4197980005d81747780003280396cd000642321, 0x74c74d5dd0047557ae2561e22ad5007cd0006305ea2d57ae0002bd7547550001f52665027540007517547510005d87557540005d875475100075075175000000a75175100000a7507500005c900400400071e5dd5dd00000274d74d00000a74c, 0xa5b883600061966a2db83500061c2ce73862183400046c8328330002fe15183200046c8308310002fe13883000046c82e82f0002fe16a82e00074c74d5dd13614f7f982d0002567f97f90002ad1e25057f90002fe14f14f0002fe136136000, 0x50782d00074c74d5dd7e32c83ef3ec65f82d2a91f926a7f95af0008038088107c51403687e32c83ec4fb82f8318332a91a019d6752a900061d2037e30696765af61a83483583609e2fd5174582a96526212ed7562a900008a2f31f1458458000, 0x16716700074c74d65f1f51365af1f94fb1f500082f83357b5af0005dd0047f95ea1f52662bd5071f50002fe14414400074c74d5dd00474e74f7507527537517e32c83ef3ec65f7cd2a62a45af5ea1f52662bd82d2a913614f5072a90001f926a, 0x7e38107c53aa7cf2126f12c83ef3936bc06916e2ff6be5b078e0b86bf2163837b420338a7c91d21403683ec27b1bf2a925024f1441f52c11672a44fb82f8311f952f67666b83483520601d83609e2fd7a545865201d0001a019d6751f90002fe, 0x7c91403683ec7a71bf01d1f524f27b2a90d00c162003b0c240501d0000c16cd4050c10006156740c16cd0d14052a90002502a67cd27b00004704867424f00032804704700046c1cf1f500032074c74d61d66c3707c03cd7c13d37d180380865f, 0x32808645d00041b3f30a14580005d80a10a10006422a92a900000a45d2a90003287fc03b00066c3707c03cd7c13d37d180380865f7e38107c53aa7cf2126f12c83ef3936bc32006916e2ff6be5b078e0b86bf8053dc3837b41d73bb20338a, 0x82d79a6526511152342a94be12e0234974a92114580005d55da0fb82d0005d80be0be00061d78e03b7a75d55da61c5b90fb83618f23247b4be2217f90003280377a70005d803703700061d6746762410d045803b61c5b983618f45d2324235af, 0x61d4a961c5b94bb83618f45d2321f92414234a900061c5cc5b35b45cd2f24bb00061d7c03cd3d321278e0b86bf77803b21f79a6526511152342f32a90410234584bb8334a90007c03cd21278e0b86bf24f61d80565f5af0d17f93f34580a10be, 0x8348367cd79a7a54bb2062fd5172060006526512f37cd00015d1447cd5af0002fe15d15d00061d7c03cd3d321278e0b86bf80538a1f524f4524a92fd6761f92415af77861c5b983618f45d2324234a90008050d07c03cd3d321278e0b86bf24f, 0x1e020600001d32061d66c3707c03cd7c13d37d180380865f7e38107c53aa7cf2126f12c83ef3936bc06916e2ff6be5b078e0b86bf3837b420338a7c40f321678a7c91d23dc1d73bb1403683ec27b6216200782dc4a95af4f48318331f967661a, 0x64282d8370006603277a524141b82d00009f09a6757a500061d61c5b982d83618f45d2327a54c37f90c61c63fe1c600032806d7f90005d81d91d90002fe12912a5d94a90003707d18036f17e32c83837c18088107c57b420338a2061dd621620, 0x1a21c62060005d81a21a20005d821921900000461d66c61c5b983618f45d2ed5cd5c08391f92eb2e643266315d1442bd7547540003287a583900066c77803b21f73861a1f983783700066c1dd4a91d91a61c677803b21f73861a1f9837838000, 0x74c74d5dd00474e74f75075275375101d61d66c3707c03cd7c13d37d180380865f7e38107c53aa7cf2126f12c83ef3936bc06916e2ff5b080578e6be7b478a3dc3831d73bb20338a1403683ec20675683827b5af8375b975445d2327f92a9219, 0x6be5b078e0b86bf20338a7c480578a7c91d23dc1d73bb1403683ec27b5af61575477803b21f73879a61a6526511f92344f44582a90411f900074c74d5dd00474e74f7507527537517565af61d66c5b975445d2327f92a92191a21c6754000320, 0x3dc3831d73bb20338a1403682066751f91dd4a96151d91a61c673879a82c4587cd1e05e101d0005fb5e22e345800066c3707c03cd7c13d37d180380865f7e38107c53aa7cf2126f12c83ef3936bc2066757b438367420101d32061d06916e2ff, 0x1e079c7cd79e18f45d23217c2241f941d01d0003280751f900083661c5ff1c62dc75b1e00005d85d961f2c91c600001d32061d66c3707c03cd7c13d37d180380865f7e38107c53aa7cf2126f12c83ef3936bc06916e2ff5b080578e6be7b478a, 0x2402992c45407440002fe1621620005d961d1e079c7cd79e18f45d23217c2241f941d6bc0002064f44f40000027454f400020620600000a74420600066c3707c07c13d33cd65f7d17e38038088107c57b46f12c838314036839332061d01d5d9, 0x14450275400028129054b79c0005c900354020f23757553f1442874d34ec19079a0002fe1901900002fe1601600005c971e74555d53d1af2811c352854012982e4c57540002fe12912900023722855d74500071e2dd5e32232a627c744744000, 0x17217200079a0e80e800065565311479a00005805a65405a00016200371e5c97442b05fc2232a627c75420822822a1a979a53f28729054c1ab20951975400023851a79a0001af20c51a51a0005c971e0037541602ac79a28179c4c21af20c129, 0x54b2551a951954b0003380f03044a906b30b34966032700316275405a0e85d915e1451721381515d579e16a1ab1c58375b52214cd1f21ef6548380002402994c98370000751de10240316a0007fc3c33f01510002fe16a1381515031380005d8, 0x5fc2235c971e00354b82e2bc2ac74583a2081a983b53f23851a51a0005c91ca2905284c512983b00055d55c22d83a0005c971e00354b20f23722879c5a857528714453f4c416654b0002fe1661660000035605401ab20922d1cf28129051d, 0x5d873f73f0005d873e73e0001ab20950183c0005d961b5ee5d55da79e0751de10283b2ca5ec2d064307c1091e340283b0005d961e1de07575b5da5d561b5eb2d064407c1091e340283b00000371e74415d5fc22327c51a28322a2ad53d54b, 0x3c346173773973a73c73e73f40067564c66a83e7a51221ff40140000066b5fb2f283e0005fc5b52cc5d53c378f6603277fc83d83e66b6762fd5ca2d76711fa09611e4004000006603272027a512240183e0006746497436677416456462e283d, 0x2fd54452d20f2a529e57959325c2a50005d829e29e0001021de0757385b45cd2d66722f26540861141ef40384100067564c66a83f5b45cd2f28400006603277a51221ff40583f0005fc5b57347350025d966032700361f61e2cc5d55ee7fc78f, 0x79205004b3983a51b82453a63af78937038f7380751de1025d583f2212cc6756746492022c72fd52d29e5570861ef44c4000005fc5b50025d966005032704b3e23e60034007380751de1025d55da2cc24c8408412027a583f4056746670d20ef, 0x1c67383c34612262d92525ca2fd64c1f208b3fe79a1142f362651f2cf29e2a055c5982085980005d82a02a00005fc5b55d97927893706603277a540061e2cc2d95d55ca7fc78f3c35571221ff4018400006756742fd5570006603277a55fc5b5, 0x6306642d12ea2fb2f962c5e65f96692d78440005b55fc2cc8425f85df2fd2d12d06746766476452de8430002f32e85e62d12d062884200000a5d15d10005fc5d966079205032704b3981b82453af7893c83eb37038f3e23e65d55ee7fc78f75b, 0x5d57fc78f3c33fe0c900023a5fc5b55d966079205032704b3983a51b82453a63af7893c83eb67737038f2a584067664d5982cc75b61e5cd0751de1028456540861141ef4032a50008442f28450005d55da2d45cc5d15bf2eb5c58432ec2e55ce, 0x23a5fc5b55d96607920503b53eb0f034932704b3983a52453a638f06b30b00e3043af0ba1b83053977893c83703e22a51c50c965564d0c840061f61e2522dc2cc2265d55617fc78f3c30e13fe49a0880204b500e0005d90430c916a61e2cc, 0x3cc3380f030434966032704b0503983b53e63e23708178163a52453a606b31217078867737b8183af79b3bb38f35123a0034a983854b5d900283b15e14583c00e2402992c42dd5604005e32266303ab2f44b500023b2a54000002952c15462a5, 0x3af38f35178964d7a584641f21b22675b5d55da07224c41b59015b8460005d815b15b00001c05307559a8460004a915e1455018400001b320f51d83800082e83083250659800000371e7445fc2232a627c51a28322a2ad53d54b0003eb792789, 0x5b55fc00e1ab2095988388408460c98494d17a541f01c05303c5734d10004d97385d55da22124c4d18484d100066032721b22675b5d55da07224c84841b4d17a584900015b8474fc8480005d81278470005fc5b55d966079205032704b398245, 0x7b0005d93493275e36302f46413ab0772264c541f0c309041311a5c560b7380900005d93eb7927893cc3380f030434966005032704b3983e63e23708163a52453af0ba37b1b83053b58173a606b3121707886778183c879b3bb38f35123a003, 0x2a556078f15e29e09051e83007b0005d55da2d45c50c35bb5ba2eb2a500000a5c40c30000032c42992400025d90f03043493271ab20922f5988402a50902dd61b5e45ee2f45d55da79e5c124c0751de1022210722d184841b64307b1091e3402, 0x28322a2ad53d07b0003eb7927893cc3380f030434966005032704b3983e63e23708163a52453af0ba37b1b83053b58173a606b3121707886778183c879b3bb38f35123a0035d90024d12402992c407b3571c583b2dd5e34006302f43ab3ac226, 0x4d10005d814214200005808b62662a2cf4d10005d80f70f70005d907506d61f61e79e2dc07778f3c36066073fe1f20900003eb7927893cc3380f030466005032704b3983e63e23708163a52453af67781723a00307b71e7445fc2232a627c51a, 0x1380c24031ab1c58375b51515d522107241907b0005d90f71023f079e7fc0c20005d91620f03043496603270033f50f710261f61e79e2dc0c27fc78f3fe1ab1c541d4ed0a84d15fc0a80005ee7fc2402992c42dd4c98308324d13f015b1424ff, 0x6413ac2a57fc3c373882909111a40d0900006607920503b578932704b3e63e23703988163a52453a606b3eb3cc3380f030b3043493af0ba37b1b83058173121707886778183973bb38f35123a00307b1627545d905a0e80900a84a915e145172, 0x5fc5b528322a2ad4d151a5761472555795c41674dd1854ec27757d4e21424d10002fe1851850002ac2bc5672081a95045c40002fe14714700028928755051a0000031cf29051d5502552895764d10002402992c42dd2f44006303ac000349327, 0x2ac60b1da2a051e1da0005d81da1da0006456461e560b0000038385985fc5b514725551d1cf60b2895795c41674dd1854ec27757d4e21425c40005454cb16760b0003ac8386302c12955c44001cf2812905065502551a95195500000035983ac, 0x503b578932704b3e63e23703988163a52453a606b07b31d3eb3cc3380f030434981731217078867737b8183af79b3bb38f35123a00300283b0903ac00e1ab20922d22f4d15502bd2911da00e0001da2081a95191da0000035c45191e11c3542, 0x37b3388180ba0f032f34930430b4b500e16275405a0e85d90020900a82b32b007506d79e78f3c31513fe15b1ea1e652200e0003eb7927893cc3380f030466005032704b3983e63e23708163a52453af67781723a54b5d900e00e0004b5660792, 0x1721515c50911f64501da0003033f54800770c20006415d93873271020c279e8298477fc0911f607b0a800000a44107b00079278966005032704b3e63e23703987aa8178163b53cc8273a52453a606b3121707883973af3eb6773bb38f35123a, 0x5624b54d14901e90a80006552ba64c5e14584d10004fd52314c02541e4b50002fe14c14c0000751023f54410001515d52210724193f022d22f0da5581da0005d80da0da0005d93873273ab0a80c21721da15107579e0a80006415d938732712a, 0x82e1801905404eb2810c20002fe1801800000032872904c34ec20982e8325404bc0b30c20003043eb0e51620d33033193873a53270035d900283b2b30a82b03ac5b55fc1da14215b84717244161f61e79e2dc2cc2260770c23c341d0dd20922d, 0x3e63040d33483983a52453a63af3c83eb6773cc37038f35123a0031620e505a0a871e5c97442b05fc2232a627c0c21441da53f2904b554082e0ed48c4d100020f7455752ac4b500000323720c22d57428729054c1da0000030c253f23722d4d6, 0x66455000000325b2635735990c50ed4bc54c00000371e74415d1445fc22327c5192875231da2bc56020f23722857579c5190001da53f1da00000320922d53f2bc59920f26325554058628152300038257320951900079278966005032704b3e2, 0x4b3e63e20023ac5fc5b50d354c5502bc5c42872905a854c0003270032bc1662bd0eb52322621b75b5d507256223722d5550da3f105d05f6635c40006603274cf41a09109566356200000352356020f23722857579c5230005745022911cc1cb, 0x2d66457402bf00000328729054753900056f5392872bf0006603271662bd0eb05d05f5c44041f66642bf1cb4e63f13c35d55da2d41cb0005d90f71023f179e7fc5c40006626632bf05f00005d05f66305d0007fc0725d5550000003660050327, 0x35d55da79e2212cc24c1322912384bf1851900430ac22f48c5480ed0cf2892bf0430004e25a015b2bf0004194be4cd0430430002bf14c5021321336621320005d55da2d46600035620af23720c22d2bf0da3f15395810930955e65c02d02d1, 0x26350159a5991ef0ed6544bc11703c00075b2cc5d973837059b5021321482095611e92bf0c96546534e32f31320005d80fa2bf2bf0000861143f02bf0002fe14814800037050159a1e913200032766005004b3e23e60d33035b55505fc0025d9, 0x3cc82700e1d23a52453af1b93040d33a63470f534e4d131930304e34806b31a3873121707883973c83eb67779b38f35123a0035197345d900283b73512a14517215e3ac7375b55fc73973a73c73e73f54c03c2775501cb04375b73822613225b, 0x2bc7454c52812905a707b00066079205032704b3e23e600e1d238778937035103c6415c95d912a04379e5c50751f609145003c0005c95d96413873277fc78f7388291f609107b0430006607920503b532704b3bb7aa7893e63e2370398816817, 0x5814e31be41a4fd15b53900000318519047e4e300000325b2634bc4bf0006415c51f611a09140445000000371e5c97445fc2232a627c07b1322901cb56022d4c453f1661e900023722879c1cb0000035a854028723753f4c416613200082e2ac, 0x4ef2db5cd7a51f44051be00078966005032704b3e23e61d23040d33481b93190035390950460916632f42bd0945b55fc2cc4a252a11810c29e4bf56f4fd1be04600004b3e23e60d334700340411811a11d0cc0af10c0eb6632f45b55502214bf, 0x9c64d5cd53904600064c5cc2f25390000ed0cf0b35444bf0005b51856603274e33f54802cc47f08865464c08612564d0880003f60956632f40945b55fc4812cc1f40005d55da2d434766032700311811d10c6635bf4e32f45b55fc4bf581277, 0x2cc5c05da2d40032bd23855915b4cf1851904cd3f748353909c08800032766005004b3e23e61d23877893040d33480751de1024505d55da2d43033471b93193b58270030461cc1f61be1f41901336622f45b50885fc2cc0ac0c54bf3f74837a5, 0x24c2d403c3bb8173af1b94d13030b931906b31a3121707883eb67738f35123a00379a0ac0c510c10f3574bf5b55fc5502212cc0886641333f648105d0250932e75925bf5f80da09908d40e05d0001901333f74834044a208d1330005fc5d55b5, 0x66783f0460001021de66032707508d7a564d8456540861ef16a0930003f740513913a67408d0007443ac83b0880005c032766079278937005004b3e23e600e1d23877aa3040d33483b53988163cc8273a52453a63470f534e45079b3c85d55da, 0x6607aa79b7927890503b53cc8273c85d55da24c03c04b3bb3e63e237039881681700e1d23a52453af1b93040d33a63470f534e4d10b934806b31a3873121703eb67738f35123a0030751de1024500465c02d664e05d0880930ed0cf0b3400841, 0xe1d23a52453af1b93040d33a63470f534e4d13eb67723a00304679e71e5c97445fc2232a627c01c82e2ac2bc7454c52812905a704600000305d23a66032713229052301c1cb5605640ac2097a54bc41f83201c0000ed0cf0b354005d000327, 0x6603274d941f7a513300000366079205032704b3e22902810cf3e60d339867738f01c0dd1321851904e34d60ac1320004c44eb20c1475861320006603277a51d140109300003c6607920503b532704b3bb7aa7893e63e23703988168173cc827, 0x5a05792771484ec1320001c90c90c900023a5fc66079205032704b3e23e61d230439867778937038f0030cf0936761d013220f1cb59d1c20dd49509300000366079205032704b3e23e61d23040cf23a5fc38f1321c21338325640dd495132000, 0x3c378f7fc0861141ef3fe1be00012512267513200023a5fc5b55d966079205032704b3e23e61d231930438739867778937038f00367664d0c913283213a57909c2094bf09c00040149f09c02c58c59d1c20dd49509c0000034d920f59d29e, 0xd33a63470f534e4d103c1e95d904675b0033873480020430885fc2265b52cc3193030771c62dc3c879b2527383c378f7fc83b0b906b31a31217078839738f35109309c7a51324011ff67464955713a47a41f1be14215b20f65558f25f5b1093, 0x1707883eb6773bb38f23a0033034d103c1e95d900283b04675b7380430885fc07722609382e0ed2ac2bc1337450dd3f706306567500e00023a66079205032704b3e63e27897aa3cc3983708166773b58273eb3a52453af3bb81700e1d21b9304, 0x66032704b38f3510503e279d0167f769468b30469368d6927877860160007927896600503b57aa3cc00e7b100e00066079205032704b3e23e600e1d23040d33b57893703987aa8163cc8273a52453a63470f534e3483af1b931938781706b312, 0x1dc2a32cc2d409c6495575f81f02f35200580e616a1330006603270751de10283f09c0007fc78f3c30651221ff4010930005576496755fc5b55d91be65504673845806500075b1c62cc2dc5b15e12f304600075454b03c0007927897bb7887ad, 0x1c66542aa2cc2dc1df2f35b10646767a509300e0002032002fd52e0640ee4010640005d966032779e1cb65464984509c5cd1cc0000861141ef16a1cb0005d965379a1be0861ef79e16a1c90005fc5b55d920366032765564d7a50935d55da79e, 0x79278937066005032704b39838f3e23e623a00300e7bb7f879b3cc2740352173c83123af3211597887ad0163030d30f434968b3042ff32f33468d1d206970b78731d78669269369403c5d90020900885b55fc1331c91cc7fc78f3c31be06575b, 0x3cc2773c83d016d65f36a1f40000337b27803d12770000a01f43eb3c816b36a13d15631d0111f400016f06a36a31d13d1f400078937066005032704b3e23e63ef3cc0163c81587b23d178077f7ad2123151d100016d2c836a3b565f7bb016000, 0x2450bb3963194500001d613d33b3190001d178937066005032704b3e23e63041d21f430a31216f0f436a3383031a17ad7757807b31f40001d178937066005032704b3e23e63eb3c816b36a13d15637a3d178077f7ad2123153120003701f43ef, 0x16d3c93a61562172453d03343b53967800f406979733849f0003eb3c83a516b36a35f15621679b45000079278937066005032704b3983e23e61d11f40d34503eb3c831216b1d236a3036ba1567ad6bb79b78031200016f36a1a116d7753313a6, 0x1d100066032779205004b7893e63e239837000e7a31d131249f1bb4a23eb3c816b36a1a115677579b3d12773ce77724539000e00078916f79436a7ad16d3033c90f41563344a20007a331279266005032704b3981d17893703e23e645016f36a, 0x3ab0432a55e32cc5d53120005d96603275b55fc3125d579e1cc2cc07510264d7a509c1325574143120005fc5b56603277fc3c375b2cc27764d1c91be65408b2f311740b3120006603277a50932770003ef3cc0160160003c83a54503cc3a9216, 0x1562170d33d03b53367933327800690bb33834e1d23125c97445fc2232a627c05d0c21445191620e52b048c1da82e8322905753ab0000037445fc27c2a62235c971e0d31e91620e52b00c20c200066005032704b3e23e600300283b3123ac2dd, 0xf330a0c205d1445191da1620e529048c4b582e54045000066033305032704b3e23e67893c81d11bb3543921a115736a33f7b13cc1d100066000e33305032704b3e23e678923a00377d1b61d101616f4a236a35f1a116d3543ec3c93a66771f4, 0x6773d02177803b50698187ba3323313380f30bb1d234e3120160005c93ab66000e33305032704b3e23e678923a01616f36a1a116d3543ec3c91bb15635f3a66773d02177803b50697ba4502b01e95191e90000037445fc27c2a62235c971e331, 0x34832f0ba3120008177b31e900000e6603270167a078b1a11417ab38738d6c565e3e13563651b56c23956c46c36fb3b63937720317a201600000e23a66032733305004b7893e63e23ab1d10161e916f36a1a116d3543ec3c91bb15635f3a6, 0x6531da0005d907507761e1440005d93276410435c511a09179e1f60751de1024040c20000d30035c97440c25fc15d14451922327c1620e52b005d1da48c29082e83257505d00066032733f7b47a179b3c83a621433f0003490d333134e0f5395, 0x314515e12a1721da3ab0e50ac0c54613c911464d2775d54cd2213e100065464962611764d62a2de3c90000d33ab82e0ed48c3ab0005fc0025d90d313a48c0cf0b313240084161e5642263ab00083250313a13967413a00014816250112f12e, 0x64d7a527708d79e10208d0005d96603277381de1021cc64d7a513208d45000066000e7a90503b57890167b51b67af35b2c83c82163cc7b132704b3bb3e26fb23a0a805a0a800023a5b532766000e0167b583b5d91b67af35b7a905004b3e26fb, 0x23a00332766000e7a96fb05004b3e27890167b51b67af35b2163cc05d0021d20c20885fc83b5d90d361f61e25222608d1c207b01c01c00032766000e0167b583b5d91b67af35b7a905004b3e26fb23a0031da3ab0e50ac0c54614bf3c9114, 0x78923a00333633f3543616772450b93b13a635c2ff32f2c806b0f504e0113eb3c830b3063d72160d33cc37b81734e7b11d21b905d5d90020c20885b55fc1443e10a845079e61e01c78f3c32772cc0dd64d1c91be6542f311708b49a3f512f011, 0x66032779e61e78f2772cc64d1c91be6542ba2f31f251f0dd0005d91b806b5fc5b56603270f50b93062ff04e3d715e45079e61e78f3c32772cc64d1c91be6542f31171f149a08d00066032700e7a904b0500167b57af7ad3bb3b51b635b3e26fb, 0x5fc2a65d95b529f05601101600e7b51b67af35b6607a90507ad3b57b136a32779b7898273c881c1703541b804b36106b3e26fb08d3470d30e130b7813d715e0dd7385d55da1cc2cc24c65564d09c5575f825f5901620e805a3f505a0005fc5b5, 0x5b127159d82e0ef0633f308d00000e0167b57af1b66607a90507ad3b57b135f21278935b3126fb32704b3e279b8273c881c36a17039505a0113541b836106b23a5fc3bb3313380f50b91d230b3062ff05d04e1443d73e10a845001c01c00023a, 0x78900321279b8273c881c17006b3543611b831239505a01c0d30ba30430b7812ff1d23d755003c5d908d7381de5d51cc2cc64d09c6756745572022c752d0110003c85fc5b566032779e61f61e0dd3c30652772522cc15b67664d1c91be6542f3, 0x1600e7a97897b57af1b635b6600507ad3b57b135f6fb32704b3e28283541e924577e3123a639567723a0030117445d900283b3ac0900c20d31d233801100023a5fc5b500e0167b57af1b66607a90507ad3b57b135f36a01135b32704b3e26fb]
private def c_0_2 : List Nat := [0x5fc5b55d97381de5d51cc2cc64d09c6756745572022c752d01c00001600e7b51b67af35b7a97896600507ad3b50113ef3cc3a92c82163c801100066000e7a90500167b57af7ad3b51b635b32704b3e26fb7898283542453a62c80113eb011000, 0x167b51b67af3c47b135f35b0113030ba2ff0a00693c821679b2143213eb32f0d33493041d20338283541e903c0025d90900885fc5b536131d37b20381c30b01c79e61f61e7fc27725222608d64d3d70c91c91be2806542ba57353e20901c000, 0x37b82821481c2033543210f51e903c5d90020900885b55fc01c29f0e10dd7380751de5d55da1cc2212cc2d424c65564d7a509c6756745572022c75f840525f2f30d25900e84ae0bf53c57120f01c00023a00332766000e7a96fb05004b3e2789, 0x5d96495570655d55da79e1dc2a22cc2d45f805a65579a0861ef16a06b0002032b71f02f352005a00066000e7a90507890167b51b67af3c401135b32704b3e26fb23a0037b135f3030d30ba3493042ff32f1d20a006931d30b3eb3c821603379b, 0x357f730b34968b3040f268d1d22ff33478731d78669269369403c5d90020900885fc13306b05a1cc7fc78f3c375b1c62772aa2dc1df6760640110001c95fc5b505a1be75b6542cc2f35b105a0005d55da1dc2a22cc2d45f805a05a0005fc5b5, 0x8641d01c0005fc5b56603277fc77875b21f2cc01665423218b08641901c00018f08b4264192f323265301600000e23a6603270030167a905004b7896fb3e27b51b67af35b0113c401c3d93b53927bb6772452153b13a635c77e3c879b312159, 0x17c43401c0005d57fc77842d0900005d919d24106479e7fc77821f41b08d00007517c22441f0640005d93276600113700313cd7723d365f00e7893337a07917957b46ef2c838314036806916e39323a64d01c79e5cd07517c22484565423218b, 0x2aa5d961e2240a80c200066032717c73879f5d56546532cc18f08b2f34330a800064201c08d00023a5fc5b53276600113700313cd7723d365f00e7893337a07917957b46ef2c838314036806916e3935d901c7a508d6755571a00902cc61e075, 0x5e45d55da2f42d45c85c75ba2eb0d20002c426f2126603270c25e32dd61b71e5ee5d95d579e2d107522464322b07c46a0c20006603270c250325020701e5d90a879e61e7fc7782cc0c921f0c200066032701665423208618b4190c90002a6056, 0x6600313cd7723d365f1403687787fc5e321232121618f08b0e141923220b6536262f31f12cf51b51264724325001e5d975b1c67382dc2ca5e94d02eb0795e844a1e50e80007fc7784250e10005d55da2a52d42f45ba5c85c72eb0dd00071e5ee, 0x3763936ef16e0692ff0f33420b733d7ce78d7d538a1fe2c83ef3ec2c426f7b438314036878e0b80c20d22dd5e30dd7fc77821f0c979865465362618f08b0e81f12cf41920b51225001e5d975b44c7382aa52f5e908f22e19141a0c200021f327, 0x6600313d33cd26f65f7b414036878a2160d20dd2dd7fc77821f7985e36546536261dd1a818f08b2f31f12cf5d975b1c64197381c02aa2dc20b2365e951b2eb22e24360a54d5402900d20003707893333276600313cd7723d365f7a0791795799, 0x6546532dd2d10ef18f08b2f361b64312f07c4370a80005d817312f0002ff5d55da0fb6603275d979e1c01a60750a879f65465318f08b4ee3f00c80ef00071e1dd2dd5e30e80006603275ee7fc77821f2dd0c95e32cc1dd75b0c90001fe772327, 0x3707893333276600313cd7723d365f7a07917957993763936ef16e0692ff0f33420b733d7ce78d7d538a1fe2c83ef3ec2c426f74b1d27b43831403682163ba3dc1d778e78a0c24a90d20c95d52a30e85d979e1a61d90750a84ff79f5e301b, 0x2cf2e45d95ef5c92cc2f46307ae2d90ef13300000a5cf0ef0006456472cf0d200061c2cf2d36460c900046c0c20c20006420c20c20005d53272dd71e5d979e0752240c20c20003272dd2d161b64322b07c46a0c200046c0a80a80006420a80a8, 0xc963013316a1a80c32ca2ea1c208d00000a5c31c200064282b1a800046c2dd1910005d55bb0c25e36301442cc16a1736082f80c20005f85b12cc17300046c2f416a0006551332f314400062a0c95e38365b35ba6290032e34585b464d0d2738, 0x2502a65030e800046c0e80e800046c1fe1a800046c2c40c200046c26f0a800001d66c3707c03cd7c13d37d180380865f7e38107c53aa7cf2126f12c83837b420338a6be1403683ef3ec3935d94f46bc08d0a86aa6550c25ee75b1c67381915e2, 0xd04010390006603275d50907fc77821f7a567664d09e01664c0900007723276600313d33cd2122ff0b83212163ba78a67567455709e2010902212cc45261351703907506d61621141b7788471725da4f10fb0d14010750000a80c21a86bd0e8, 0x6e41b7788475da0fb4010d00d15025961e62ac51e43c1621194f70d100004103f6531190000032bc2bd2b006d5292f51191e649c0d100060c6626632fb06d0002ff0394344521721cf41b4c103703900003906d41b7788471725da4f10fb1cf, 0x2f32b86556535552320370000031380b71cf1f31e120164b2f31156541a853c0371bc0be41b7781e52b05552321ac49b0370005025242661da06d1e50006746762f51da0005d81bc1bc0002ac2bc5281a800038a0031385fc5b5517452263255, 0x3276600313cd7723d365f7a07917957997ce78d2216ef2c83ef2a35fc17339316e0697b43dc3837d537678e14036801c2502ff0f33420b733d38a1dd3ec0032a61380755c971e74b1d22120b83212163ba78a7a52410390d11f31e10371a864c, 0xb83211622b865464c23208609e4231b40002ac2bc5961a80001d20035025102bc1662bd2b01e21c30d15294f612b1c52904f712d0002fe12d12b0002fe12b0d10001f31e11b42011a864c2f32b865355523203900023a5b500e011370789333, 0x22103767664d03951726325512d1e61a85291620e71b448c0b403700023a64d67601100e3707893337a07917723276600313cd3d365f7957997ce78d7d538a6ef2c83ec0033ef5fc01c2a637639316e0692ff0f33420b733d1dd25013821278e, 0x3831403680902cc03703700023a5b55fc17301137078939300e3333276600313cd7723d365f7a07917957996ef16e0697b47ce78d2c83dc3837d537678e14036801c2502ff0f33420b733d38a1dd3ec0033ef2a61380755c971e78a21674b2a3, 0x6e42543c8470c80000c60c865309000012b14816250103900001100e3707893337a07917723276600313cd3d365f7957997ce78d7d538a6ef2c83ec0033ef23a5fc01c2a637639316e0692ff0f33420b733d1dd2501385b521278e0b83217b4, 0x697b47ce78d2c83dc3837d537678e14036823a5b55fc01c2502ff0f33420b733d38a1dd3ec0033ef2a613807574b1d22120b83212163ba78a2fd12364c18f08b48c0904f71cf0480c80e16530e72322414230900005cd8450e70002f31f144e, 0x78e14036823a5b55fc01c2502ff0f33420b733d38a1dd3ec0033ef2a613807521609064b6767a52410c865423208618b42309000018f08b2f31f142351320b0c800003701137078939300e3333276600313cd7723d365f7a07917957996ef16e, 0x5da0fb1230fb0000e14231ac0ad0c849b1cf1231230005d81271bd4c112300044c06e42543c8470c80006556542f360360106406400001137078939300e3333276600313cd7723d365f7a07917957996ef16e0697b47ce78d2c83dc3837d5376, 0x7997ce78d7d538a23a5fc01c2503ef2a637639316e0692ff0f33420b733d1dd0390377b43dc38378e1403685b500313807574b1d22120b83212163ba78a2212cc09065564d7a52410640fb11908a4f764c0d048c1155df2d12e06290640000e1, 0x3936ef16e0692ff0f33420b733d7b42c83831403687ce78d7d538a78e3dc3ec3ef23a0035b55fc01c2502a61dd1380750370645d57fc77821f82d67664d2fd01664c0030003276600113700313cd00e6ef7952c83ec7893337a07917723d365f, 0x68d01d00001c01c00064268b01c0002fe68e01600066c3707c07d17c13cd8038087e33d36f18102c87c53ec3ef3837b420338a01d08d0e80035fc1dd27b00e00064200300300001100e3707893333276600313cd7723d365f7a0791795799376, 0x6d22ff7d713d1b735d09000030320336f39f3ea2126b135601d1d66d26b32ff03713d36835d3306b66b70756b938f3a36f90bb3bd33115708d0003286b80750000370640370003286b50640003286b40370002fe6b201d00001c01d01c000642, 0x64277711500001678708d00066c00e06c7e63ea7906d87b73870166ad37338a38b01c2030f036f30308d3b82740503d96f93bd3c104e0fb7eb0500006427a60fb00066c05077b3bd3c104e7eb05000030366c08d0901b97823ad08d00039f356, 0x7c206c3ee3ea1ac3cf35e1b62123780332167d71ac00077577c0d736d3902151ac00030e7c01a87d17c18097c206c3c61a800030e7c03cd65f30131312d0bc77568903080034a3562121a800012769e12d00065f21235f12700064230a123000, 0xd70d63311ac00030e6f97e06fc34b3543b506c3707803d03d17b37b21b47fa1b61b40006428191b400000d1a830e7bb65f1ac7de6f935434b1b47c206c3d91ac0007bb65f7713707df77f3152121b400000d1a87bb65f77130e0183b6355820, 0x1ac3013131bd6f97c238f1e982081d65f1bb7b31e90007c61b61277b31e90000307f40d93b51e50000b93b63557c20bc0301bb81d7931b63a11bd0007b312d1b400000d1a830e0181ac1b43b67b78207c206c77136f3b51d73be80e3787b2363, 0x1b51bd0005d800a1741ac1740005db5dc1751ac00000d01830e1a81ac3013131261b40bc3451bd0302177bb65f77e8207da1a80001ac31330100d1a81b40bc68930e1263508000b90181bd6f91e51e98217933900d63e61bd00030e01800d1a8, 0x32815115100024566c5b97cd1fe03b3c382c8368345e25fb2d38391325e13f30782dc19d67567455724446e1fe0005b97cd82c8362278346195e15e25fb2e31fe0001dd27b1f100000a7491e900000a74a1e500065e37f3811401ba77c3ae3b1, 0x45d62261a2ca8391320fa83119d4076756745576155f87562ed7571eb5c02eb2e65bf7596312ef2e22e345a63d0980fc00066c8391323fb0fa0003280860860005d800a61d5b80861140fa3f00705db5dc2d40860005d800a0fc0fa5db0fa000, 0x46c1b31fe00046c1381380002b57260fc0001e51e95c901a1237c43497cb66c74c61d74d74e74f7507527537511f16bd1fe45d11418b1510860fc0784a95af07800066c2016216200781043f507800032844120100061c5da5d518b11466c, 0x29d66c1fe20f50322e0b564d6558391322435d561c24e27a0410c81e61c750257f25b08a00004108a4e404100003b3c33f324300066c0b511708b23a1510b500066c11708b0e70fa23a00065464c1140b548c0b500046c2bc22e00046c20f20f, 0x5fc2507e63ea6d82a61380395b504e1156f97907b75d524e27a0b505b0e923a0fa64c6761d009e0c80b500025f5841d01d000046c5c971e25526325f25f00046c1f31e151025f00064d65557f13223548c6540c60b50001380395fc5b5369331, 0x7cb74829d3922457e76d81150d53301a11a83691743311d61bd3b52173b87e934b6f969c01c08d7866917905c90780fc0e85fc1dd2a625003913808a4df1ab20983c0b50c864d83913224307800005b0e91510c800066c06c29d3b53922173b8, 0x961d00001741a129d0e90fa6642fb1942934ef1380003c303b08a11a1933f10fa0006636622fb0e90001916aa16a6300e800034964182908a11a0b50b500064240d0b500032809108a00066c06c7e63ea01a7b77c43563151d27c904e123349, 0x3b5ee4f461223a62c5bd2712ca2cc27b5c12ec1e02a22a200061d29f18b2f36512a200000a5b729f00046c27b27b0002dd2d15b527b00075b1c62dc5d97380d22e46366465e12cf5e26372eb2710002d92d765d6711971d011e3f223a000328, 0x2a52b82b51ee25d2ba2bc00046c5982ba0005d973803b61d6002b72b80003282bf2b70005d97381872a22e52a500061d60018b2a200075b1c617d2dc27e5d97383c366c03b1741382a20fa66311d0953f11851876001870005d97383c31c675b, 0x2cc3153567e71a13693374df82f83183313a5182aa13219d3a14015571a24672c900046c13a13a00066c6f983924f67658d09e8334f324f0005d82502535d961e2c92bf0004f45ee66c01a03b3493c35d97380b50e81747485fc61a839132243, 0x3b3311bd3b82b70c83061ee25d2ba42504408b4ed3060003377cb2452c96546532353060007383373c303b5ee3153567e71a11a83691742c93041fe20f51813224349582f18013a0de4d23a10a52c900046c18018000046c2283040005b55fc, 0x45c4be64903f30a00032803f03f00000e7900507487b73377c43561d234b66c69c06c7e63ea01a01c08d7866917c929d31504e1230d57e93497cb3922457e76d81153301a11d63783b52173790785d97381c675b27e2dc17d24f1a83691742b8, 0x782b875b1c617d2dc27e5d97383c303b5ee3311bd3b87e969c01c08d78669134b24f3065e25fb2cf13224382f83183313a19d4954016756740de1bc2444583a16465e81a22561e22fa2f930a50f30b1ab2c90de0006616642e530b00020925d, 0x34b24f0de1877552a216212b1482e57232ba5155fc24318b2aa0566493c93a10b449441f0a50a500066c00e79033706c7e63ea05001a3497c47cb7487b73561d27c929d3b539221737931504e1232457e76d81150d53301a11a83691741d6378, 0x2ec7236300de00000e6d866c06c7e63ea0507487b77903377c43561d269c01a01c08d7866913497cb7c929d3b53922173b81d63783790784f45ee03b3c35d97380b50e831504e1151230d53302457e775b1c617d2dc27e1a11a83691743317e9, 0x3b3493c35d97380b50e81c675b2dc27e1230d57e929d6f97c47cb2b80de5b52cc1194c318720911900003b58a4ed4c32b72356531870003c303b13a0c71511c779a1190003280c70c700011943e3fe0c70c700032811913a0002b51ee25d2e5, 0x1a83691743311bd3b87e969c01c08d78669134b5ee03b75b1c63c373827e2dc17d0b50e82bc2bf0a524f1a71d91192a22a516212b1485b52ba2cc2430c71325731872aa0563a141f0b40a500064d64918b2b718700001a01c08d7866914f45ee, 0x13a00066c6f913a57f18b08b65411900046c7360c70003496415c508a11a0b40b40006424130b400000e7903370507b77c435666c1d27c91d637806c7e63ea01a3497cb74829d3b53922173790784f45d931504e1232457e76d81150d53301a1, 0x3497cb74829d3b53922173b869c01c08d78669112b1626d81480c75b524e37931504e1232457e71150d53301a11a836933150b4fc18b2a30526546533c93a10e708b2354900a18391870a100046c43c45c1b31870000c75b55fc2cc2d17235eb, 0x1480c71d63783790785d90a579e1f91025d55da27931504e1232457e71150d53301a11a83693311bd7e934b6f95b524e11913a0a11a71d94030a10003c91140c657f1a70000a55d500e7907b73370507c435666c1d27c91d637806c7e63ea01a, 0x4f43b869c01c08d7866916d816212b1480c70a12e52ec0de5ce63061b2d164310911913a0a100064241013a00032807c11900066c00e7903370507c406c7e63ea01a3497cb7487b73561d27c929d3b53922173b869c01c08d78669112b1626d8, 0x3ea01a3497cb7487b73561d27c929d3b539221737931504e1232457e76d81150d53301a11a83690a161d5b918b0a100000e7903370507b77c435666c1d27c91d637806c7e63ea01a3497cb74829d3b53922173790785d90a579e1021f90b45d5, 0x4be41d1a32193a12a31bd4324e283904904900046c1bd1bd00082e8308324ff1bd00001a34966c1a72b51ee25d8391322ba3f71bc00046c25d1ee2b57361a700045d1143f50de00061d5b945d1143f50c70000a500e7903370507c466c06c7e6, 0x7485b41bc6555bb0411bd83964943219d0410004f401a3496aa16a0e863061b2d164310911913a1bd00066c01a3490c77485d51d27c95da27961c04e1230d57e97c47cb24529d69c01c08d78669134b0de5b41bc6555bb04124e3f50c64e4235, 0x3923780d52172453307e93b83797e71a13313691a81740785d90a55d55da61c79e27910217c1f90a10c70490411bd6545b34e41a72b51ee25d1bc0442ba67643209e00e00066c11708b3f51bd00066c01a3495d979e10217c1f90c70b461c5d5, 0x7c17d10697b18097d78107c57d53aa0505b080533d0b70780003053340340500007d179039304900000e37c7c07c13d304100066c00e06c7e67b76d87903ea33705001a7487c401c34935631508d7cb1d27867c969c69104e29d1151d61233b5, 0xa57cb3b03071ba0c70000b70bc3b00a50000780a507800013b69e0a50003a77b90410786d879006c0a17823d03ad21607800000e0a137c0a100000e38e3706d866c06c2127823ad3ae2161b73780a10007b900e3a704166d3707db6f1386049, 0x81b2b80006a53a76fc23539e24f2a50003eb6f23ec2c824f0007c206c3ea2350000783a769d66d7fd1bc1a769e35638965e6d07c738e6cf0300c73491c700069e37413b69d6a51a71bc00066d69e38967a1d26a37c734968938e0c71a70000b7, 0x781c72a53a769d66d04100e7cc2b824f3152ba0907900507db6f10f30f48052bc2c924f0000b70a57cb3b033c1ba2c900033233d33c3311412bc00031566c66d04100e38e3370900b70503498058002ba0001c716b7b724f24f0006d83a9386, 0x66c6a36a43720b669f6903216f86d133803406a36d7f370d04c3e73e51d33330003876ad3216b032f3210006d66d76bb8027bf36732f0006423dd3210007c066c31481221366d3060663720b630a00066d3028140d93b03980b60d4349306000, 0x31531d1b93420000f60bc0f335b81c3341b830d0000f60f37ea0f300033836a80630a37c37166c81233330d06630630600066c6a36a43720b669f33333f3876ad6d76b016b7bf31481e8123891bb1d31d83983330006f86d13386d233f000, 0x1135506c7e039237600064201101100066d1e91e55d95ee79e1f907c22407c00064207c07c00032761b22b07c46a07c0005ee5da5d56436442d00b50005c95d90b403b3c37380b50b40005c95d90b479e1f90b40005c95d934979e0b41020b4, 0x3f43950006427336f00d36f77be67b68167d6803830000b55dd07c69e3ad3ae67737604937900e38e37037c1b77b706c6d83783563153922146d27e03be38304f07c0006427bd3830007b601135f7b737900069e3ad3ae6778240493d00a17b6, 0x3b536f1d53ba0003693681a13ae0003aa0d30f07113ab3aa0006427103ab00012339e0f43903aa00064278139e0007e077b3707b700e37c33738e07c61b0b51191e91e55d95ee79e1f91b721438a0503d13be0b804f7d67e910210938317c182, 0x6b33680646b67c06b73700750f16b93dc0003dc3051231b76873dc00004e7e47ca2147cc3341b73dc0000493706d800e37c6d27e035506c7b733761b0b51191e91e55d95ee79e1f93957e73aa39a3ae15717c1823ba0508051021093f4395000, 0x33636f7920f64130006a96c24056ec6a76ed6de4100006c06c140d0007087037067056b16ac39416b0f03562121b53384050003943b72123940006a96c37b86c46c56c66c76cb6c86ca6c93e10007cb3153563876dd6af3dc6b06b17e701d1a1, 0x40d3276a96c24107b870839401d70370670516b0f06b33566b42123381b54133dd3c13e736739c38831c7720313d339c00033834e3303503464130d46fb3e638831b1d84130003563e736741338a38b13d1b91d435241300013c36914115931b, 0x67c3873dd67e68068132338831c7ee7d035616b31c0007336f767a3873dd66d3271b632335567713c3227d00f016b7be3230006a97b87087037067053273e140539439c01d0f016b6b33566b42123381b53dd3c17dd38831c7720313d339c000, 0xf516e3ec36e33e3a504b04b00064232878938803070a2130b73cd3496973416e27336f06966f770769567a6936e16926e078631c1d66870d320333830933c0347e70bc0d932a31304b1573bb04b0006a97336f73277b870870370670539c67a, 0x5660ac16500045d61b1191e91e55d95ee79e1f918b17c18242f36e00061b0b51191e91e55d95ee79e1f91021093f432300065f6ad3dc6b06b104b01d3706b37c20376b96b60756b731c0001263157c03410343052ff13d20315735d36f1b70f6, 0x5b34954f26552f31162002614ba05b00028b2b50c23bb39c3bb00046c26f25d5793bb00046c29939c0008338314951650000b561b1821e91e55d95ee79e17c06c07c1191f95dd36e16505b08b65456625d1ab0ac49405b00042f16512b18f403, 0x2db36e6726542ec0aa0001071a009f3f709f0001e91e50b55d95ee79e1f917c61b1821193f410b5ed0e47b739f32334106c3ba1d43927e077b7c23a33ea6d861c5da5d55dd2d00aa5eb41c2ca27f1a620505b5b41071653f783909f0a839c3bb, 0x9f0226751650a805b0001e91e55ee5da5d55ec2ca5eb0b55dd61b0e45b42de1074b65573bb1651650004b64b42e111662816500014802242f02200018f1bd0e40001e91e55d95ee79e1f917c0b561b1821193f44f461c5dd5b309f5cd5b42d6, 0xb51191e91e55d95ee79e1f98330a820f02e41f0a643143509f2e22de4bb02e0006756742e209f00083902e4bb02e0000b561b1821e91e55d95ee79e17c06c3ba7b739f3927e077b7c23ea6d81191f95dd3f410b5ed05b5ec2540aa0e45b42de, 0xc239c3bb5bb27a0425995790aa1c550b0220005d82460aa0006552f35ee5bb5dd1e91e55d979e1f961b0b51193d07e03bd37006c3783ba0227b700e38e39f7c23ea37c5d51620e542f4870422d157f4b824a04200018f08b42f0a600007c61b, 0x5ed02e0225b32e35cd5b42d610036e6542ec3bb67167267626d2fc1242fd4bd02200033700e38e37820333c0b510b3707b739f3233417e03bd06c3ba5ee5d55da1dc3d077b7c23ea6d837c61b1191e91e55d979e1f95dd0220a65b42de2e3675, 0x6ff6fe0420002fe70102e00004937006c3927e077b3557c23a33ea6d87b700e37c33738e07c0b55ee1e91e579e4f45d961c5dd61b3b135631535e6d23953d03783bd70d20339f1d43ba11533c1232ff3be0353ae1a117c18233031c05b0e0104, 0xbb1d439b0aa0003bd39a21635e3b12450a60000493707c206c3ea7b700e37c38e07c3927e00220a17bb3d037305b36f2163032031d739a0503e739b0d63953310220007026ae69102e6de7866df0420b60d36a505b0006f56fd6a9042042000, 0xe38e37033737c7b77c206c6d83ea0226d53550aa0e00a17bb36f3b51ba1d77f13530220003b13563152451ba7e76d23aa33c1a10d63300e00000bc0bb3b10d60003690b55ee1e91e579e5d961b3550a617c1823233490f030333180534e050, 0x18213c3873810aa3b139b1b570b38c0a600d1d73b83343b52740220000a621229d7bb3b50a60003871ba38c38001a0aa3493230aa0006f874834d34c75a0f20b83900aa00014138136f13c7bb3683ae1593b877e2122453563157e70a1000049, 0x3011650006426a90f200061b0b51191e91e55d95ee79e1f93871de1e30aa0e400064244b0aa00061b0b51191e91e55d95ee79e1f934968910210913a0a600007c0b55ee1e91e579e5d95dd61b0490220117b77c206c6d53ea3557b60a136917c, 0x3d315a80635c3581b620f0003b87c26d38011bd34727420500036d3b31d61bd0003712123cd6ab69136b7c06d97863d03d16ae05b0f26de3096f66e00346e17ec6e41561587b26e53686e66e816538613c33a6e90f20007c23ee80106c171, 0x31713c38736c70b1b57c037f38c06a30500d1260b921220f2460006ab3d03d16d96ae6a605b6d103431115815633020f0000f27d31b53877d26d66bb2123946af2056b06b13cc01d7c06b33d30647c16b66dd6d720f3132183936f91d8361064, 0x3e93e82c82460003b17c235535c6f93b27c01b43b82e13010f66893480b62e10001b41a115935b3120f63470660b62e10003b10647c23ea16b24a3556f93b23d97c01d87de1b43813076d78132540003ea16b2461410a136f15a24a000369301, 0x3708250f636f25400013c15533736c0002542e16e96ea6eb7c237013c3327b27cb7e721435300036936832e35a1a16e97e72147cb3b13371b62e10000341587e72ff7c82143b178e12634f6e97ed1b63372540007c23b10642542e117124616b, 0x1ba24a0006f67c270c7097077046f813c2e10f224a16b80f24a0002546a53c23832e10006a53cd7026ae69105b7c002e6de7866d13d13d07bb6df6e004201a6e13386e40346e56e66e82542e135333a34f34e1263052ff1567b235d13c36c0bb, 0x37b15a1593d439500007c0220a60e424a3936f96f66f83e413c3533070bb37335038068a0d33a93453567b121736f3730006893500b63800006f91e91e536c0d97d63e637300032883b36c0001411d836135300024624a24a0006f824a38d38c, 0xb638517179d0f52c833b3003b203132a03436d3b31d404e3e73e51d330000065f3d03d10321582163113b20006421b580c14138d30733837137b0b616b15a3496896a97bb7866926936947ca7813c10d91d33e239f0001b580b16b6a66ae212, 0x12d3b83380b60d33b13e62171d837b1b40001b412d7c03cd12d0000e40220a66f807c24a3933733b13a60640b63093383002123cd36b7c016b7bb3d07de3b52162c83a524a0003286421413071b538d80c39539f65f3cd6916ae7866a66a916b, 0xa61b46dd6f807c6f624a37330912d38e0303b12451ba3070bb34e6cc7e73232e13ae36b65f3950000b55ee1e91e579e5d961b17c1823233230000b60d36a535636b65f3730006dd6f66f837c33868a24a0000220a607c0e46f86f624a3556f9, 0x46c7273d900071e7203ba0003cd7c07bb39f36f3a500071e00139500000a0010010000220a607c1b46dd0306f86f638e24a12d3733093950f22123cd36b7c016b7bb3d02160343113ae32380534f05039f20336f1b40003703370f639f000022, 0x2ea3dd00039c0c20a826a2c129557b3f70000b51e91e55ee5da5d561b5b55fc2cc3e15eb2f32d02d16283e200061c5b51735572de6765b45cd2fd5393e10000b55ee61c5b36542e336e5b43dd0003dc3dd3dc00046c7293dd00046c7283dc000, 0x2fd2fc66536e0001e91e54f45ee61c5da5d53953e216a3f75c16304052d15eb2ca2cc6056102f12ea5bf40d0005ee1e91e579e5d96716732d640500007c2126cc1e91e54f45ee5da5d53955ed3dd3e216a3f76305c12d15eb2ca2cc605611610, 0x2fa3dd00032334f34e0d807c2126cc0b561b1821e91e55d95ee79e17c1191f94f45dd3953ba7227247253d93dc72b72c61c5da5d53dd1043f410b40d5b36545ba62972d72e36e2d17305b45eb2de1071a02ca27f2cc73248439c3f74f2405672, 0x21204b6cc37039f7c216536f3923ea1570d90d83bd3be36e2ec2e53bb4106304052d15eb2ca2cc61861026d6754bb2de26d0002721242fd2f95bf26d1202fc4bd26d00061c5ce5d62ec3dd40d2e541000000a5bc40d0005d55da2d45d75c85c7, 0x36832e7be7f138d30736c3a568168026d00030302212d07c32380526d2ff0343417c03d02126cc6d21653a926d00030302212d32380505034f34e1b43130a607c0b51e91e54f45ee61c5da5d53955dd61b1a113e6d76f86f633a13c38e3a53cf, 0x220a61b412d6e36f66f831307c30326d33d3001413b06cc27277d38313c26d0006423283561413cd70269102e7860421d277d13c1b63683b11a180b6d232a3110313d03d121427200007c0221b412d6e30a66a367b67d6f66f83131e91e526d, 0x68a0d33c135639d6f91d83e530737b29d0d92747f63440220001b40220a607c12d6e36f637326d31665f3cd36b7c016b37016526d0006423163223136dc1412723003b065e65f38d6ae1b66a616b3a83a917131600064232231e3251b5272000, 0x3b03af0190bb0190000bc6893500307331bb6f76d76f667a0d30b63566a565f6ed0190190000f221236b3d03d116b2160343117b23ae13c26d0000b668a0d33733c16f93e63991d81b638d1b400007c0220a61b426d3b824a0e46f86f63380b6, 0x3220000e402207c0a66f86f61b43386d10197c03cd21265f6cc38331e30738d1b613c3b03320bc0190001bb31631331e0000191bb3131413160f221226d36b38c16b14036a0190001411bb3b01b638c14036a65f36b25431600030738d1b626d, 0x3a33321b60b733a03600033c38d36f1b626d7bb3b00bc0360360002fe15421235677a67867934435f3b12170bb3353451ba15a32236913c0303080360360002fe77a6786791542123562183371bb32277e2170bb34534400038777d67b67f67d, 0x39e1540005dd0190117c206c3ea7900e461b0b51191e91e55d95ee79e1f915433834801a34910210913a13a0000e46d15dd0190117c206c3ea6d57b779002207c1e91e50361b501a7486cc3491d27c977b75a39236c1bb3811540000361bb7b6, 0x6cc3156d215436c1237c80f41b670d37f0190006d23aa36c0000195dd0116d87c206c3ea13a0f03496d57b77900e402207c1e91e53c11543221150d704d34c39236c1bb38d3440003c13b83bd7c92748167b636a3631563220001b51d23157c9, 0x1902207c68634913a69b0a634400e6ae65f2126cc31539e7c936e6d83863990006d236c8267c87db0b779033736e0006a66de3440007d26df13a00001907c0410a624a0e400002207c5dd0e40190117b77c206c6d83ea13a0f005b344212, 0x1a136a17c18241c43300041336b4262544310007d26db4260006426da4130000e439901900e33d30938e07c0f22123cd36b7c016b3703d03d17bb06c21603436f3112033ae7b205032380539d00001907c3990b63736cc34b7c96876f90fb399, 0x307c03cd65f2120c734e34f0d63133b004b4330000e439901902207c00e38e33d39d43165f2c932e43339d0000e407c39d43165f6cc39901900e33d30938e02261b0b51191e91e55d95ee79e1f934e80534f0500bc2033b035e7f222422b, 0x16b3d03d12160343113ae7b232380534f0503a52030190000196dd6f607c0220e43996f838e4333707c270c7097077046d103061b0b51191e91e55d95ee79e1f96cc0c72542e134e80534f65f0d60503b020322422b7f213d36a17c18241c22b, 0x2cc5fc6182e51066104848310a619f44843008e08e00046c1900a600061b5ee2845d55da6446432d007c00038e3866d480102200039d0190190000a60190190000e439901902207c6dd0306f86f66d138e4333707c270c70970770422b0f2212, 0x4f43955dd28751a5860e419000020e20d6640e40001e91e54f45ee5d55dd08e2ec3e25fc5b56292cc2d15eb08e0001e91e55ed5ee5da5d55ce40508e2ca2da5eb63e2d108e0003f45ee5d55da01969f69007166c1e91e561c3955dd5ec2d05eb, 0x6302d15eb2ca2cc61020d14e1855864ea28708e0004eb4820cb20d00001969f66c6a36a43720b66a13087c43386d10342123d06903628053411553140b561b2575ee1e91e579e5d92516a24f45dd2ec23b1905854ea14914a6531900001e91e5, 0x58614d14e66216a2e519020d0003e15fc19000001969f66c6a36a43720b66a13087c43386d10342123d069036280534132e15536a3140b561b2575ee1e91e579e5d925138e0502035d55da1dc34f34e6a23955dd4c20a73f410b08e16a1905c1, 0x36a3140b561b2575ee1e91e579e5d92516a24f45dd3953ba7227247253d93dc72b72c08e0ab3f420d1851884304eb0cb04548872d72f1007315cd2de7320090450003280450450002fe18818800001969f0b53955dd61b5ee42f4ea0402874eb, 0x6a13085d55da69f69007166c4f461c3955dd16212b08e52114914a20b6532ec2e50235c163044a43f2d11175eb4032ca0a75ec4691aa1aa0005735011c508e00001969f66c6a36a43720b66a13087c43386d10342123d069036280534132e155]
private def c_0_3 : List Nat := [0x6a25dd2b523120d08e42002308e0005ee1e91e579e5d901969f66c6a36a43720b66a13087c43386d10342123d069036280534125136b6a25d55da0714f43955dd2ec2e52b52315c163008e21e02341920d0000191553145ee1e91e579e5d9251, 0x62c6162f70020005d876839d00000a76439900000a75e32300046c0c35c72f422b00046c5c55c82f420e0005b55bb20d20d00046c0dd20d0005ee1e91e579e5d901969f66c6a36a43720b66a13087c43386d10342123d069036280534125136b, 0xdd2eb8365b32fa5cd00240d5c90012ec7345d979e2dd7352d663b73774073973f73a73e73c00100046c20e61c22b2eb5b32fa5cd8360dd5da2f45c12ec64e3230022ed71e2dd76076176239976639d7696255de6452d62d02e26236172f02ca, 0x5014940e53f400002120a4203e10001e91e55d95ee79e27d07c32e1550b561b2572515d55da01969f69007100220e65542702103f58500200028c25e58520e00034f80534e5ee5d56546533e22f31164864872d10015bb00200046c20e61c22b, 0x6d10343d069036280534116b32e15531421305030c3a11e91e55d95ee79e27d07c36a1a17f30b561b25725138e2035d55da1dc33a34f6a25dd04517212a15e5722a01aa08e20d00210b0ab5ed10417e5ec2d05eb2cc6053e15853f41c5045000, 0x4c3e527d34f5d53955ed1040404ee2cc5eb1aa2d116a6293e20400005da5d52d02d16296286366352ea1aa0005ee20d01966c6a36a43720b66a269f5d55dd0c54803f52cc04047f04000001966c6a36a43720b669f6a13087c433821236b684, 0x34f6a25da5d55dd20d04018310b5ec2ca5eb2d15e362820a5850c51c54a70400005ee5d55da01969f69007102120a41d41921b20a0005ee20d1e91e55d979e01969f66c6a36a43720b66a13087c43386d10342123d069036280534132e155367, 0x5c16302d15eb2ca5ec1835ed10420a58554102321e4190400000c51c53f550402320a00061b01966c6a36a43720b66a13087c469f69036233a32e12c12f1e91e55d95ee79e3386d10342123d080534115536704c3e527d07c36a1a10b5257251, 0x5eb4063fe2ca0f95ec04500061b01966c6a36a43720b66a13087c469f69036233a33821236b16b32e12c12f1e91e55d95ee79e6d10343d08053411553676847f304c3e527d07c36a0b525725134f6a25d55da0714f43955dd0402ec2e52b5231, 0x3d069036280534116b32e15531421305030c3a11e91e55d95ee79e3677f304c3e527d07c36a0b561b25725138e2035d55da1dc33a34f34e0714f461c3955dd04512c16157215e29e04016212b50452114914a6532ec2e50235c163043f2d1117, 0x15e34e6a25d55da07161c2ec2e52315c140563007e5eb2cc4f00cb28748d0f95410cd0b012057821e6724660270f90003280270270000f016b2c10ec16748d0f900032805705700001966c6a36a43720b669f6a13087c433821236b6846d1034, 0x52120e0f965465318e0f90001e91e54f45dd18839518501966c6a36a43720b66a13087c433821236b16269f6846d10343d069036280534116b32e15531421305034f3670d93920f630c3a15d95ee79e7f304c3e527d25107c0b561b257057572, 0x3e26540400001e91e55d901966c6a36a43720b669f6a13087c433821236b6846d10343d069036280534116b32e15531421305034f3670d93920f630c3a15ee79e7f304c3e527d25107c0b561b25705757229e36a3135d538e5da1dc5dd16212b, 0x36280534116b32e15531421305034f3670d93920f630c3a17f304c34e0f53913b41e91e55d95ee79e3e527d07c36a3130b561b2572516a24f45dd3953ba7227247253d93dc72b72c04505757215e0f90404ea2874eb58614d14e72d66216a2e5, 0x69036280534132e1550b561b25725134f6a25d55da07161c5dd5b365420e5b46551332e32d15ed5eb10407705317242702103f5850530004ea4800c505300032805304500001966c6a36a43720b669f6a13087c433821236b6846d10343d0690, 0x6d10342123d069036280534132e15536a1a131433a34f34e0b51e91e579e5d95dd17212a00210b0ab5ed1aa10417e5eb0776052f31164da4a11ab0020005ee20d1e91e55d979e27d07c01969f66c6a36a43720b66a13087c43386d10342123d0, 0x5d95ee79e27d07c01969f66c6a36a43720b66a13087c43386d10342123d069036280534132e15536a0b561b2572516a23955dd0533e216a0024ea2874eb58614e14d6620020003950533e216a5ee20d01969f66c6a36a43720b66a13087c4338, 0x21236b6846d10343d069036280534116b32e1553142133a11e91e55d95ee79e27d25107c0b525704557205716136a33a6a24f45d53955dd0022ec2e55c16302d15eb07707661005317212a08e0020003955dd4ea2874eb58614e0530001e91e5, 0x7c27d3920f50f63b430c3a10400455721612a000216212b18518852120e05314a5858402874eb00200001969f6901e91e54f45ee5d53955dd6532ec2e55c16302d15eb0765a92892874f805300061b01966c6a36a43720b669f6a13087c4338, 0x3d00226d216b00232e81415500200001966c31369f6a36a43720b66a13087c43386d10342123d00b561b6903628053412575ee1e91e579e5d925136b5d538e5da0501dc33a34f34e6a24f43955dd16b68432e7f315504c31436a3673e52130d9, 0x32b32a7ac6ba31b3886dc6bb1b82123343ca03207c00030281e8123630f113f80533405300066c6d73871d304031413c3530400006d71d83871d33891bb39804000001966c6a36a43720b669f6903086a13627c46d180534f33803421234136b, 0x323d43d23ca2512570683db07c80130134714115736308e0000b55ee1e91e579e5d961b2ae2a750007c00004066c6a36a43720b66d66bb2123386ad6b06d733369f6901bd0686d36850536e31411bb30139a0b907c0530003286423ed3ef067, 0x1004b94960af0cb1fd1b25bf67213429512a4ca12c0002fe19612a00001966c6d73870b539561b5ee5cd5c02de2e31f81f667566316a0f900001900204037266c6a36a46d66bb2120b561b3871e35ee1e91e579e5d91de6d73330b669f690053, 0x5b41ef1ed6544962ec26e6721490001e91e501966c6a36a43720b669f08e04e30f3105ee79e6d66bb2123d40b561b3d22575d90023871de2511e34931045ed6d70403333463ca0f53ee07c3931bb3133036a24f461c3955dd25c25b5100f92d6, 0xb561b2573871e301966c6d75ee61c3955bf14d5cd5c02de2e326767566316a14e0001fd26e49614d0000b561b3871e301966c6d75ee1e91e579e61c0f91001491e85bf1ec26e4960f90001e91e55d95ee79e2d60b561b1e34f461c5dd5b32e3, 0x8e04e30f3463ca0f53cb3d40b561b3d22575ee1e91e579e5d92513103871e31de3954931045ed12c50f0f95101491005cd5c02de2e326726967566316a0f90000b561b2573871e301966c6d75ee61c14e2695c014914d1f25cc5b42e3149000, 0xb55ee1e91e579e5d961b10210949314d0000b561b2575ee1e91e579e5d92511e31de4f461c5dd2d62db6725cc2ec12c5b414950f1f21ef65412c00026225e65414900010720227349512c00001900233337266c6a36a46d66bb2120b669f, 0x39b0320bb3460b900033804e1d630333480419600066c6a36a43720b66d66bb21233869f69039a1961b90b939b3340d80323460b90006dd31439a6dc2451960001f826951014800018a14850f13012e6541300002fe18a18a00034e32d12614e, 0x5d55da0714f439520d65465327a1f23e21c82f31165b41b239c4e55a12de5521422b02b305964822d22f57d3f855802c1070a240902c00046c2401b200004037266c6a36a46d66bb2126d73870b669f6906e313c1411bb3013613930b904c196, 0x2c0005ee1e91e579e5d901966c6a36a46ad6b06d66bb6b101d6b30370020b93143893516b637221269f6900323d42510b561b2573871e31de50f38f0572a01610b604081e3641a136304e30f3975dd6d781213007c3333ca3461bb3983026a2, 0xb931438938f6a36a46ad6b06d66bb6b101d6b30373516b637221269f6900323d42572515000570aa16104081e3641a13636d78120b63380155dd1303333ca3466a24f45d539502c2ec28b2e55c16302d15eb03a0765735115880e50590e33f8, 0xb500261b3871e35ee1e91e579e5d91de0aa50001937266c6a36a46d66bb2123333ca0b63466ad6b069f6904f45d53955dd2ec2e55c16302d15eb0762cc51161059c0e31660eb05e3f903a0000b500261b3871e35ee1e91e579e5d91de01966c, 0x1a136304e30f3333ca1703cb6d78123380153975dd1303466a24f45da5d539502c20925c25b03a14920d6546535b427a3e21162de1b239c05e5522892875801424cc4e70a21674775a30ed02c00046c0ed0ed00046c05905e0002fe19c059000, 0x25b01f5104201e71f60ab5c049340610010c4b903a00032801f01f00061b01966c0020b931438938f6a36a46ad6b06d66bb6b101d6b30373516b60b537221269f6900323d42575ee1e91e579e5d93871de1e32515000572a01610b604081e364, 0x10020c26702442142a0ab1424933f90a711810c0eb0cb53f4ac5a20bd02c00046c11811800032802402400046c26310000061b1e91e55d94f45dd3953ba7227247253d93dc72b72c72d6d66bb0b50023871e35ee79e1de01966c6a36a420925c, 0x1e91e579e5d90021de0b561b1e36d66bb0b981e0408123143893516a36a46ad6b06b101d6b30376b637221269f6900323d425125713038f07c3026a25d55da0714f43953ba7227247253d93dc72b72c5001612a005702c72d03a50f1e751014c, 0x6a25da5d54930a70df41e4d35110252d021d4895eb0eb0cb4c453a2760250005ee1e91e579e5d92510b561b2570021e31de50f4f45dd3953ba7227247253d93dc72b72c72d1ef0245b441e0a74933f610710c4b403a0005dd38701966c6d75ee, 0x20406ad6b06a20b55ee1e91e579e5d510b5ed1044b40ed0bd1075a55b427a0015d714900046c0cf0bd0003956d66bb01966c6a36a420c14c00204036337221233369f6900323ca0b63463023146ad6b00b561b3871e35ee1e91e579e5d91de, 0x29e15e0b634604081e3641a136304e30f1263333ca1706d781233801539707c1bb3026a25d53955dd14c10020c03a02510b0ab1490e50ac0c55661f21165a165327a41005902500046c23118a05983705900001966c6a36a43720b669f04e30f, 0x2801341356111000005ee5da5d52ca0b51e91e510b0ab5ed56627f11658803a0005ee1e91e579e5d901966c6a36a46ad6b06d66bb6b101d6b30370020b93143893516b637221269f6900323d42510b561b2573871e31de50f38f02c0450aa057, 0x6bb6b101d6b30370020b93143893516b63722123d42510b561b2573871e31de51038f0570b669f04081e3641a136304e30f3333ca1705dd6d78121303461bb3983023386a24f43950e50ac10f0c510c57603e5eb03a4934b90a710414f4c3488, 0x1260b500261b1e35ee1e91e579e5d91de01937266c6a36a45da5d55dd4930a71040df5ed5112d05eb4861342311ae20d6552cc2f360613400069f69066c4d241d0875f90792e222946f1340005ee1e91e579e5d901966c6a36a46ad6b06d6, 0x3893516b637221269f6900323d42510b561b2573871e31de50f38f02c0450aa29e15e0b604081e3641a136304e30f6d78123380153975dd13007c3333ca3461bb3026a25d502510013410b1495ed83310447e0ed0bd1075a55b427a0015d7025, 0xb669f04e30f0020406ad6b06d66bb6a20b55ee1e91e579e5d510b1495ed83310447e0ed0bd1075a55b427a0015d71340005ee1e91e579e1040df5ed5111831000005ee1e91e579e5d901966c6a36a46ad6b06d66bb6b101d6b30370020b9314, 0x5729e35115e6a36a43720b669f04081e3641a136304e30f6d66bb2123336900323ca1706d78123380155dd6ad6b06b101d6b30376b63d425125713007c3461bb3983026a20251004931340e50ac0c557603a03e5eb02500001966c6a36a4372, 0xab66c6a36a43720b669f04e30f10b0026d71bb81e0408126ad6b06a25ee5d55dd0e50c55661171165a165527a41005903e0001e91e54f43955dd2b02b359f03a00061b01966c0020b931438938f0b53871e35ee1e91e579e5d91de02c0450aa, 0x2ca5112d05665311351c803a00001966c6a36a43720b669f04e30f3025ee1e91e579e5ed1045dd6d66bb2090023332123cb6d73141bb81e0408126ad6b06a20b55d561b56613426247e5a105e27a19041013500046c4bf1340000193140b5302, 0x21269f6900323d425738f3871e35ee1e91e579e5d91de02c0450aa0574f45dd02525c39525b03a20929e15e0b634604081e3641a136304e30f1263381d63333ca1706d781201525113007c0681bb3983025da5d510b0ab5ed10403e3f502047f, 0x2512571303333ca0b634638f3023384f45da5d53953640151a136304e30f12602c15e04502520925c25b03a4930a70df10041d5110202d048610f10c4b901500001966c6a36a46ad6b06d66bb6b101d6b30370020b93143893516b60b561b372, 0xb561b3871e35ee1e91e579e5d91de33369f6900323d43ca25125706807c0153db29d0150005dd38701966c6d75ee1e91e579e5d90021de0b561b1e36d66bb0b981e0408123143893516a36a46ad6b06b101d6b30376b637221269f6900323d4, 0x32803d02000001900204066c6a36a43720b66d66bb2123386ad6b069f6900b931430281e81238938f0151bd6850f119680536333413f01500001966c6a36a46ad6b06d66bb6b101d6b30370020b93143893516b66d71bb39838f040372212, 0x3871de1e36d66bb2123d43d22572513333463ca0f53ee07c3930ab3cb6d71bb31315714d14e04c6e33643030156a24f45da29523b12a4e815c12f5a44c80200aa42206102566602c6751b239c05e4cb01500012420227349502c000328074025, 0x3641403926a261c5da5cd5c02de1071485bf0154052da5112d00e35eb50027f2cc15e02c6754b727301500039c05e47e4ec0c502c0000b561b5ee5cd2de01966c6a36a43720b669f08e04e30f3101e91e579e6900320f910b5ed1040020405d9, 0x1514820d22b4100150005ee5d508e27a01966c6a36a43720b669f04e30f3101e91e579e0b56900320f910b5ed1045dd3876d75d90021de61b1e36d66bb0402123d43d22572513333463ca0f53ee07c3931bb3133033cb15714d14e13004c6e3, 0x6a36a43720b669f6906d66ad6bb6b021233808e0151bd19668501500001966c6a36a43720b669f08e04e30f3106d66bb2120b500261b3871e35ee1e91e579e5d91de6d733369061c5dd0323463d43d23ca2512570f53cb0f910b5ed10412c5c0, 0x35030112605070d1de1e307c03a00001900233366c6a36a43720b669f6900b55ee1e91e579e5d961b0156f86d133803404e2123b33cd36b3d00686d36852512573846d402c35030112605070d1de1e307c01500066c03030230002c00001966c, 0xb701500001969f69066c6a36a43720b60023330153b73216f86d103403a7f336d04c70d3e73e51d300200001966c6a36a40023330153943cd0b561b69f3b73720b63216d10343d02575ee1e91e579e5d92516f836b6900686d36853846d402c, 0x3170bc1b50742723687f10740003b639315515a0bc0b73cd3d33cf07400003e7ca3623bc16b0f06843037733b30340610000a00d43e60d930706603e36203e0000d41d83e603e0003e53e70d403d00001900268c34934b6a00d403a00066d69e, 0x7c3bc0616a53b73ed0683b339021603e0000740f103d04c03e0a07d26df0660f63ee3ea6a516b6de36781f69e1b56ae21280a3c106a3b30323d215536936815a7f136f07c00003d04c03e0a03db3df39306a0680610b779d7d206666d315367, 0x1966c00234968c01568669b13a3446ae69f69003e06621265f0a531539e6d20343a93b37fe6d307400001966c00234968c01568669b13a3446ae69f69003e0666d104e7ca1d23382126d20340a53b33a96d37fe06100003d03e04c3e30740f1, 0xd73341d631f70d08e3c269434b6a01d306100001969f69000234968c03e07c0610d73341d639e07466c31880a08e00007401966c00234968c01568669b13a3446ae01c08d78669269369f69003e7ca3b31d26943713c206a31880a07c000061, 0x81404a0d40d939800200000268669b01966c34968c01513a3446ae01c08d78669269303a6943c269f69003e1d20740610323d482236936815a7f137b06100006101966c00234968c01568669b13a3446ae01c08d78669269369f69003e07c39e, 0x8e00028b2b523154107c00020d41007400041336b42625405b1b533806100073861d5b903a04a0003281cb03a00000228322a2ad2bd29123854201900001966c00201c68634913a69b68c06608d3440157866ae69269303a6943c206130e812, 0x27c622a3380d368934973804a0a70aa0000025d57c63711912ad2830a707407c2cc5fc0a70000027c622a3712ad1915d53380d30ba1235da07122061c68968669b3490610742d15df07c03c08e2330872f345f0a700032808e08e0006551c9, 0x1913380ba0d36890663491a18065d90aa79e61e0b503b78f3c307c08e5fc5b50b92cc5fb0ab6541f211718e2f33fe4780211424ad0aa00006509309a0b900032809a09a00032809309300032806506500079e61d6000ab0b50003281be0ab000, 0xb50b500061d0d30ba12334903b3c30ab6006526517cd2330878360f92d354e0ca5fc27c0b50b50006420f90f900000a40a0f900061d8360ab7cd0e300000228322a2ad27c0b50df0002a622353d0b500000228315937b14038c7c622a3712ad, 0x3490b437b14038c7c637119122a2830190aa0b561c0a774c61d5b983674d1005c02ed2f25cc5bf67212c29523b5510aa0005d56645c82fb2f92d16336762e312c0002eb2e66631000000020d33491912ad22a2830df5fc37e61d0e30ab8345e2, 0xb40618063711351304f461e08e5e31485b50b92cc5fb0210210003c303b1a10ab3c96541f218e2f33fe4780211424ad02100046c3ac1480003380d368669b37113003c1350002e537e6304f42ec1300000021593b51703380d30666890f63ec, 0x14038c02119c0210003380d33490b40613717385d91357700e31498347ae16119c0005c92a622327c14d1610002bd29123853f14d00000a76f1490003380d334915937b14038c02161d0e30ab0c95e202100000215937b14038c78f3380d3349, 0x53a1e70005d979e04a1cb0000023380d33490b40613711351305d94f479e1be08e1ae1481c803a1441905df6466452e41c90006266541902f31c800079e04a5da5d56471302d008e1ae62a5df03a2f36541be0005d520d5e32cc1ae00015937b, 0x20d33490b474c74d14861c1e75ce5d61e83dd2bd1e70002c129523b5451e80000d361d5b945d5d50ba1235da0713491140f974c74d2200b42a31e70bf2bd6302c129523b53b1e700061d3495d55da5b922007145d1141e70f91e70002a30bf, 0x74c61d5b98361cb74d1480aa22a2830191005c02ed2f25cc5bf67212c29523b5510aa00074c74d0d33490b47ae2912381e70aa0003380ba1593b51700d30666890f63ec3490b437b14038c7c63710aa0211c974c74d1cb7ae2912381e7021000, 0x4a83674d45d1145d91487ae0f92bd2912380da55953a2eb0bf5bf5ce2f22c123b55a0bf0000021912ad22a2830b507c75b1c65fc2252aa2800aa0aa00028322a2ad53d0aa0000023380d36897c63710aa1c922a0a70a700000261c0d33490b4, 0x61f61e4f45e30762dc2252aa14828014d5b50b96302cc6762d95ca2fd24209b46f0aa0000023380d30ba1233490b406137119c5d55da2200710bf1351305d94f41be08e1ae1481c803a1441905df6452d003a00000261c0d33490b474c61d5b9, 0x38c37c7c63061a13716f91d834b3e63b50d31703490666890f63ec30d3981b635f35b81c3a60ba3c812333406a34202136004c3d80a70aa61d0e30ab7cd1e00b503a0c95e20210000020a73380d30ba1233496890b47c60613710aa03a135130, 0x8237e03b51708273c881c1b61bb3980210007c206c6d53ea3b536311504d0a700030636a33880630a3d415937b14038c37c1a17c60213c103a3553637e81b67a47c23b03a30b60f60660210001bb7bf35503a00036a33880630a3d415937b140, 0x34961d3710e30ab7cd0b51e05fa5e10df4588340bf0000613380d368669b01c08d78669269369419c0c95e20b50003286990aa0000a70aa0a70003286980aa0003286970a700036a3713388061a130a37c3d415937b14038c3060217710a7809, 0x274c74d00414861c5b91cb1358362f27ae5cd2bd29123816114d1e863f19c0005f56192e314d00061c8361cb5b95d500461d0190df1005c05c86646122f22d104a5bf6216202fb2dc5e61350000613380d368669b01c08d786692693694, 0x78f3c31ff1224991d800074c74d00461d61c5b91cb1358367ae1be2bd2912381e819c0000613380d368669b01c08d78669269369434974c74d00461d3710bf61c5b91cb13519c8367ae1be2bd2912381e80bf00061c5bf6722eb2ed5c01be, 0xca6751d80ca00008a11a1f63ff1ec0000023380d300d34c0bf3b83b527433406168669b01c08d78669269369474c74d37100414834961d19c0e30ab75b2ce6526517cd0b55e25fb1f02ad2830190df2d36125fc62e2b92fa5ac6750ca1d81e7, 0x1ed2bd2912381e80ca0002f22da6731ed0000023380d300d34c0bf3b83b527433406168669b01c08d78669269369474c74d37100414834961d03b78f3c30e30ab75b2ce6526517cd0b55e25fb1f02ad2830190df2d36125fc1ec2b96635ac2fa, 0x61d7d13b83713b57df03527431531d3c800d34c0ca04a1e70e30ab1c60b50df1fd00074c74d1cb1351617ae1e700062262004a04a0003380d300d34c0bf06168669b01c08d78669269369434974c74d0043712dc1e70ca61c5b91cb1358367ae, 0x61d04137103b78f3c30e30ab7cd0b51e02ad2830190df82c8345e26122d31ec5e16630e905f2ab2dc0951f83ff52a0cc1bf5a705f00002136933830e8096f934b0d33490417e035475d06168669b01c08d7866926936946956960a70aa69a011, 0x7866926936946956960a70aa69a01174c74d00461d7d13b837137b81682735f35b3c81483121b881c05f61c5b91cb1358367ae2bd2912381611e804a1be2f21ed5cd63f14d05f0000026f934b0613380d368669b01c08d786692693694349004, 0x75d01c68634969b06108d7866926936946956960a70aa69a1fd05f1560953c833480d05f0006421f409500002130e8096f934b7d13b837133805f2743c882606905f00000202136933830e8096f934b0d33490417e035475d06168669b01c08d, 0x5a2c62002fd52e05a00032805a05a00032806b06b00000213028b2b52312ad22a2835410cc00003c37e03c0003713380f034961d0ca04a1e70e30ab1c60b50df0ca0006a531504e09500002130e0413b836936a3388096f97d17e034b3540d3, 0x32811a0911f640409100046c08808800032808808800032837506b00000238d3713380f03490b468669b13a3446ae0410ca03c5d94f41480cc06b05a79e13009c5b405a00064209c09c0006421cc1300005d975b1c67382dc1df2a80b95fb676, 0xab6542362612f308b1732000ca12b1c54c317214515f0c857303c00045951d02b0ca00032802b02b0000023713380f03490b40cc68669b13a3446ae03c4f40885b55fc08e5d95d51c979e2cc27b0191021de1f95e65df0e92e709166409c000, 0x1e70e30ab2ce0b56000df0650007c237133806c3ea0f03490d734c0b711504d78239e0a031d0411bb3b83b52743342173a21d46fa05a3a179006b38d0b468669b13a3446ae03c0cc5d94f408e0885fc5b509c75b1c60b97380652802265fb676, 0x61c5b913519c8361ed0881cb7ae03c0002bd2912381e80880000021d46fa3713380f03490d734c0b474c74d1480655fc0bf61d03b78f3c30e30ab2ce6526510b55fb1f028e2340194616120ea1ec1d86636752fa06b0000bf61d3713380f0349, 0x4a00006a7793b33d78242150327c23a63b57e90f504a00002130e3b836936a37133804105f7907c206c6d53ea3550f03223490d739e11509534c0a004d7820b40b731d3543b51bb27421738d3343a21d46fa05a3a103c74c0bf74d06504a06b, 0x13c04a00002103c15a37c3d414115938d36813c03c0000213d337b1417f137c36815503c00002130e03c3673667de02100002130e3b837133803c04a03c00004a0d30f07113ab04a00031730131330e68939e0bc35f3556f97de04a3aa1230ba, 0x1590650003e63c015a37c14138d3c11d305f00002137136936682205a66c69069f30131703206a3b336d29d70d3e713c0d930805a0000213698223663717de3c17743e77c031331729d3d337727421813c3b369e37d06a24a12305a00038e38c, 0x1ba3b56d51d739b06500000d20333405f00002105a05f06506b3d337b7c014137c05a00002105a05f0653b815a15937c36814113c38d06b00005a0210653d437a3bf15a1d737b06500002166c80a37169f06a69005a0323b336d29d1d536537b, 0x3c36904a00d20382205f2743d315537c13c33969a0aa0a738730503269005a3387c90d301c08d78606537f3907c22143eb6bf69606169269569306500003c36902182204a05f2743d315537c00d20330503269005a37106a80a7b6069810816, 0x37b00d00d00002103c36982227405a37133838d13c38e37c00d7c115531331732c0350b639e1233b306a00d00021766d6776bf1b60350303070bc03500002103c36904a00d82205a05f20327430503269006504e80a04d8103b506c04d000021, 0x7cb7d721409c0006426ee0a70006426f409c00031566c69f06506b6d21d200d08e00037234968c0660a53a97fe0f63ee06b0003876a10406d703a7bf3138120650003a769d66d2ba77f1b635e7b677d03536a14004d00038738c1d203500004d, 0x3ee3ed80130117036a65f3712050ab0001bc66d6a51d200e3871b66777b635f16b7b73a90aa0000781c72a53a769d24f81b7b76d879006c2357c300d04d0aa04d00031508e0a70aa00043109c0a700069d09c3cd6f37c00a73d03d1349340034, 0xea0003870ca6d88153860e30e30006427af0e30001d23870ca00e6d87f50d70003876dd6d70c87bf35f0ca0003896dd3b01bb0c80004316a56d80ab0b50ba0bf0000d33730f03b70ba00006b3496890660a53a97c20f63ee0b50007c21656d8, 0xea0003a90e365f35e7750e30003cc7c03d332c7c13130e30004310e30d765f3cc7c03d332c15a7c13130d700043137138665f0e336935e0ea0e300013c6830ea0000d70e300d0ea3a938631613077d0e300013c7bf36880b1300007c21713ee, 0xe30000b56f66d70c80d70004316a50bf3a93ef0d70ea1d23c237138631536a1300e335e0ba7800b582a0bf0003713161703851300006a50bf0d73a943101601c0ba0e30ea65f3cc7c03d332c7c13b03890ea0003ef31536a0ca17080978c7d1, 0x3703786d506c2143923be04f04f0000ea6d813034b6fa7c96f929d1351300003a93ef3b60d77c17e33b52c81350000ea0bf2b80aa1300001bc4316a50bf0b534b6fa7c90d76f66f93b13550ca6d76e365f1ba3710e31d604c7ff0ea00064231a, 0x14515f1450002fe71415f0002fe71314500034b6fa7c96f929d3d63d57c20780780003e93e82c80780003a70781c72a504d1452353a004d0003a769d0aa13016b00d3156d27d71a73b135f6777b67cc09004f1451450006427bc145000049, 0x70470770970c7c21b61b48036fc1b400070d3391cc00004d6cc2121cb0003281c91c900070f71d7831c90001c71c91c700032871c1c900032871b1c700019c1c719c00064271a1c700064271919c0002fe71716500070c15f15f00032870e15f, 0x786b06ad36b69469369278608d01c70470770970c7c23eb3ec6f81cb37d39400d16f2ff0683380b606a32415f3ab71214571571616571819c1c71c932d13c1b435535b6fc24532516f00004d6b06ad36b07869469369278608d01c6f81cb338, 0xd333f33865f3831b413c1cc00031512736a33200b1a135e7751b40007e72ff7c880500b00b00004d0786b06ad36b69469369278608d01c70470770915f70c7c23ab71214571571616571819c1c71c93eb6f81cb37d1cc16f04124a16f00004d, 0x4d36b6b06ad07869469369278608d01c6f816f0d333821265f70470770915f70c7c23ab71214571571616571819c1c71c934f33a7d63ec3eb2c80d635e3923b03a80d91cc3b638e04b1cc00004d4316b06ad0786941d269369278608d01c, 0x78616516f69434b6a00d416500004d69316f00004d69216500004d36b15f00004d6b014500004d3ab6b036b0786ad69469369278608d01c7046f871270714570971570c15f7167c216571819c1c71c916f0d333a33865f3831cc33d33213c078, 0x6d701c6bb2120ab3b83cc7c03d332927431305f1bd0e36857ff1d61b913e35205f00004d3216dd1cc00004d0780f21301c90000781651c700014515f6ad16537216f6f819c33816500004d21219c00004d0b616f0001456ad15f01c34968c08d, 0x1553691f800004d1ec1f400068613a69b3441d86ae1ec00004d1b51e800004d1d81e70001b521200d1d800004d1301c91b53870166d613e01c6bb6d800e2127f53cc8097d11d500004d01601c1cc6ad6b013005f13e0000f20641b57d30166d6, 0x66c34f30120a21e22000004d02c21e00069069f03e04e7f368520a0f120a0006840683ed20a00004d2052090006ab6d91b505b3716d17f304e20500004d1f81fd0003720b66f83382126d169f0343d03cd69066c1551f832e0303621f8000300, 0x30820a02234f22f00004d05b2290001f400d1e81cc7fb7742260001f416f30366c69f0656f833f1fd1e700d33230e2092202252268140d939222500032822622600006a2c83ed3ef0670f630216c17136922600030336a04e1a13632250006d1, 0x1c724066c6a506b08e16b24200034b6a26a034968c0d42400001d566c06506b1e71e81f42252262291fd22030333231436781422f20a2350d933a3981d32360003743720b669f66c3896f86d13382120343cd3d021323500037169f03466c06b, 0x77e1303156d20f01b413c7bf3ae35a2e16d72ff31125c2620002450b87b678e35f25c00004d3cd4317c00b626d30925b00004d03000e0fb0fb00066c04138e33d3373737d17c90fb0fb0005c964124f5d92e67385c52540006418292e624f000, 0x66c30868c13c6a33723876a46f80b638070b33830905002c1263012720000d408e26e00034b3726a034968c0d40d400004d0780f00b61302690000fb0781c916b0f000d3092bc26235012670d05026300026225b1cb26200004d07825b212, 0x781306d236835d28929e2762760007e72ff0b829e00013c1417e528900004d65f3323502123151cb26e0781306d23312761262ff27f00004d65f21235e3313ae31527235077a0781260bb05035d13d27304a01a27600038713c38a38b13d273, 0x780fb2636f83876d66bb26927616b65f8020ab13e3cc7f57d18090fb0002762636f83870fb33234813c7c036936880627600004d2636f86d66bb3870fb0782121cb77e1303156d20f035027f27629e1a127600004d65f3323502123151cb26e, 0x3c21d86a51303152632bc00d36c7c80b827677e68327f7b60fb00004d07868669b13a3446ae3c21d835635f33215400d68338d31635e27f00033700e79033d7a87db27600004d0780fb68669b13a3446ae3c21d86a56897481d275a7c9263000, 0x2662a52912e55fc4f42a625027c5742a500026a2c12a52952a500074c74d26a2c10042952a52a80002bd29126657a2a50000022832ad2562bd26629157727f00045d09a03b1141223c340926300004d0780fb68613a69b77a68934c34d3446ae, 0x3876a113c3060003490b68056f86d13380342123413d015515500012211e3c347930a00003b09a1d042b3060001d003b09a3492ab34c68669b36a3321a11541a83e438e2c62c80005d81fa1db1ff4442c600011e1223c340e2ab0002a82bd16a]
private def c_0_4 : List Nat := [0x30d3872c633d00e30a0000b66f86d133d0f216b36980c30d0000b61d009a03b0302c63876f86d10f230016b36930a00066d68613a69b3446ae3c21d835a6a53153b07c83af7e72c81973062c800077819d30666c69f27230a3496a33726a4155, 0x38a04138b68101865f6823ae32d0640001d009a03b0644312e16a53872c66dd38a04138b00e01865f2033693ae3683152ff80b6d20640001d009a03b0b630a2ab80534e34f32e32d16b0f20641b513f0bb38a6e37b60640000b61d009a03b30a, 0x6468634913a69b2ab34468934c77a34d13f6ae3c23691d835a6a52762c67b614168333603303300074866c1d27c91d60d530533403303300066d2767b675d6777c381b06c13f0001d009a03b6a30647fd67a67c6ce3876d667e2c66bb6806dd, 0x6d10502033a53c221236a77113d7f231200066c03b01a00e3872c630d00003336a2c81d009a03b66d6a53153b07c87e71a17750f00ba0643a46f66f97c230a8030640003876dd2c630a00034b3960d339e06400003319730603300003b09a1d0, 0x7c00343d003c00030d06906900066c03b0692c638733a6f60ba06900066c04138e3126d66ad38a6bb6b101821265f01d31536a6b313d0372ff32d6b67e40340957c00690690003d00a03b33bd06906a64006900038e66c0416f60ba80534e34f, 0x69f6906853b61bd0323d227026b0a050d24b0005d824b0a000066d03b09a1d02c803c16b06438730a2c630d7b738603c00016b6f83c20f24310640000332c81d009a03b66d36a0640b63323032ab80534f0bc06930a3136f81d803c1a13cd2ff, 0x3e629627829a58231a0005d82782780001ff1fa78f50d3170003166e83160003286e73160003126e43120006426e23120003720b669f69066c3876d66dd3210406bb1ff1fa78f21224b31203219605324b0003d43d227026b0a050d312000338, 0x2120343cd7e23d027026b0a06e06e13126e56e631631a31733a6e924b0003720b624b6d169f6f833803469066c03036234f31a02215516b32e31a0003720b634f30e30269f33a3093382120344133cd3d042627026b0a031702216b33f8120d9, 0x30a30d30d00003c66d31424b34901519730631700069f69066c68613a69b68c34401503e6ae3c23693681d80953157ca1d200d7f16d280b01500066d03c66c24b68634913a69b68c0663440a56ae3c21d803c00069f3726a20b624b6f86d1338, 0x1d00690333556f934b35f6a516b3a97b712d30a3711d22ab00024123c21f46406900003c3170333556f938f7c206935f3a916b03c0003170332c81d009a03b03c66d0b630d3322ab06912d30a3386f80690003172c81d009a03b66d16b0640f2, 0x2c812d6d51d103300036a0697710493702c677d03581a7dc1ba1d13a616d1d10006421d11d10001d009a03b69e12d30a1b502112d0002ab03c03b09a1d006903335516b2c87b70497e03c42c80001d009a03b69e30a0f21b52c800003c03b09a, 0x4d21d10002fe1811810002fe17b17b0002e52ec63012d00075b1c62dc06900066a67582c6192da67367183561a01503c00003c03366c01538968f6a324b67a01500003364f31424b34901519730601500003c03b09a1d00330693556f934b2ab, 0x34913a69b68c0663440a56ae1d83c22c800000237469f3726a20b622323122a2351d12ab3032c63b73940344134266f81f830230e81220a34f33a0bc0d90223981d32c800000227c28328b54a2c60000022b52a62ad55c2ab00000217b18a181, 0x25059530a00000227c28328b1d200d25625d25058530600000269f2c864f3143063726a532668634913a69b68c04e3447ca6ae27c28328b1d23c200d25625d2505852c800000266c22323122a1d11ec6a21f82c66a132130600066c3742c8686, 0x18a18147c1010003a93206d70c80c80002c84311dd6a50646f63060640006a52c868669b3c231530634b7c96fa6f939e75a1dd1e27c26d88010661dd0003493933200a50661e20000023c22b52a62ad30a00d1dd1ee1e25271dd00000225625d, 0x4e1d67ff0640000022c86a543106438710116b2b52a62ad30a00d3b80ca00379006c0416d51083220951d67ff0640003b135f3797bf21736f1080000020643872c84311dd6a50c87c26d80ab3a46dd6d71010ba11310838934b6f93557bf17b, 0x2ad5a613b00000267501503c66a5fb83e2ed64c5fa61d0695c912d2c80641016a569d27c28328b1a71132a62ad5a62b513b0000036d811300037613b00306c6d87821010000022c806422323122a1d12ab1ec0f20b601a3036d66bb3942c67c9, 0x66d21f24146423f35e2ba1b67b677d03536a1401dd0000022b55c92a612d1d12ad1d100000227c28328b5a61d100064c2f22f16551a700000203c66a67501513b7382db5d95fa5c92f27cd64d12d2c806410169d6a527c28328b1a71132b52a6, 0x216b13b03c66a67566c00379010169d6a51d15d90697385fa83e2f28395e22cf63b2ad2831dd35f6772ab7b63d00411ee2561010000026a566c69d2832ad3b16773ad3792140413d12561ee2ab00025d28b2b55761ee00066c69d03b099, 0x2f65e85b222c21a21f24146421a0007c83af3a14652aa21a53d21a00066c16b1d15d90697385fa2f25e22cf63b2ab00d0412ba3221d10006427f02ba0000022832ad2561ee2ab00012d63b5c92cf5d90697385fa5e22f21dd0001bc113101101, 0x77b2561ee21a00016b31566c1014310036d506c79066a13b1dd03c1d17c977b21a3921d100000266a23f16b09566c0037c203b0996712fc03c5ce6750642ad5d906975b1c67385fa2cc28083e2f22f15bd5ca8395e22cf62b6382f528530b2fb, 0x6d503c10166a13b1dd0645d97380695fa83e83906c6712fc2f25e22cf6386754311d13b122c7c939a28324521a1d100016b35f3b131566c03b09909528511521a2457e73ae77819d42b19b3310bb34e35012224322c00000266c2ad379392041, 0x3e72124137bb3d042636f3b51b529d1d721a04a1d10002163521583693681a121a00066c0036d579016b03c10166a13b1dd0645d97386750695fa83e2f25e22cf62b2f58291d10cc1ec7c93b90b66f621230300d04e1d67ff1d100000266c003, 0x1201200016b3561ec0b622c69f3336846dd7f31b505a22c00016b3561ec03b22c2121d824a32122c00000216b1ec0b622a2ad2cc3cd0617c07f33d02aa68421625325955c59521b01f26045e22c00016b10166c00379006c6d51d1771356774, 0x5a24a1b532105a0003561ec0b63032124133cd4267c01b53d03d121603420f3113ae7b215604a3651d40d505015600016b3561ec0b63032fb69069f33307604c0926dd03068836503d1f81b533a80532e30e0210500121df1f74510210002fe, 0x9a4311e225625d2ab57634b6f60443496891223c30c64090440000ca31500d3b82ba6f834b6fa3496890666f929d7cb1e20f63b53922171e200016b0cc1ec6a26f60b67c96d630304e6bb7ff2121d600d22c0002b516b3562311ec22c021156, 0x1011dd0640695fa2f15d97382f25e22cf2fc6385ce75b2cc5bd67583e62b2f530b2fb5e82e46248291c616b1d105a22c3150ca0441e269f3726d234968c00d7ca1d204400016b7c94311d22ab00d1e200000216b0ca3152ad2b509528569f03b, 0x218a1814c60ab00030b06b4310b505a34b6f66fa7c96f90ca0c827e2930ab65f7c23716d33c71bd7c026825258b05a0003b865f7d83cd7c00ab0000b506b43109a03b0ba0ab3a90c81d237138631e77d1ff78f44805a00013b67166a03c, 0x580580000c802e02e0002fe7000c800005a05f05a00005f68613a69b1ec3443c26ae05f00000205f69f69022a2310b66a228b2830ab3030c80651b51d81f83712053020346d30686d438405f00069f30304e6906852057d93db1d838a0400c8, 0x2700a00231f830231436703e23533a34f0220d98141d33980220000026a53b718a1814200231d103f0ab23f57d2525872071464d20230005d827525200046c28123f0006a53b73e63e53da29d0587f36852c50c858f1d10005d82a10c8000328, 0x2f27cd02300000266a13b6712fc03c5ce6751011dd0645d906975b1c67385fa2cc83e2f22f15bd5e22cf62b6382f530b2fb5e82d32e462404411305a3b73946a54133cd69123122a4267861b505b70208d0f230902e01c69069f07e0420343d0, 0x2db2da74e74f75075275375175675802e03f2e65e960f2cf0c96380442d15f95bd5ca2f602200004460e5bd2cc0440005e960f2cf2e76380422d104400000a5b60420005e575903f0006526515e25fb2cf0c95e56382f52d160f5bd2e702e000, 0x2fb2f95bd6692d710100026a2c12955780ab00027c05a05a0002502a657205a0005c96410045d91ee65464c02e0697385e18294582e604400064161c5c50c32fa2e65b402e00000203c66a5ce67513b6712fc1a702274c61d0040235b35fa1e0, 0x74c61d83674d1d17cd10065d2ed2f26721dd00026a2c12951d11d10001e57ae1e92562ad2835781d10005fc5b565464c05a5d94f406975b1c67380ab5e12cc13b2e65e966465d2e32d31012ed6765bf6712fd2fc5ca14600066366210113b000, 0x6302e22912662bd5e12ce61a27c2a62505741460000441dd5fb1460000021912832ad25604427f1461ee74c61d1e074d05a1dd1d16226121e52e66636587842ed66a6732da0440006196117841e50000022562ad2831915c905a27f5fc8341ee, 0x7518366301e90c92912662bd63f0157561f827c2a62505741e90006216202cd5da2cf2ce5f61f800061d63b1e91e90008366456462d22e45da2d363f2ed5e262a6512ce7382e95fa5e56332e21da1e90001e083674c74d00467666b0221460d2, 0x6a52832ad0441dd25627f45805a6125e182c78466365c08a2da6731d023967735f35e19b1a017842b23c00021f23c2394602390000021461e00041e92832ad1dd25627f05a61203c7842f56631e90000021461e074c74d00474e74f750752753, 0x67735f7b67cc33709026305034980580026800065d1002590007cd61d0232ed6722530001bc69d0aa2b816b31500d09c00461d6a58361e01461e967566723c0d20c909f63f5e12ed2ce5e223c0000021bc83969d0aa2b816b31500d09c66d03b, 0x65f38e33b13c23236a3311a123200013c77e36a0bb1a135e23200023221f24145c21f00027c2a625057423c00000461d03b6a566d1bc69d0aa2b816b31500d09c23c7cd45d25366b25927f0d263f2cf64609f26823221f2a909c00031569d049, 0x9c43100461d03b7cd45d2592912662bd27f0d263f2cf6462e309f03c23c21f3b104935f2413ae2ff3110b82457d67b62633372410005d97382a219d0e12410003280e10e100031521f3b07c83af35a3e47e736c2321ba33c0bc0bb35021f000, 0x5e62d12751272393b07c83af2442224672750002751977781934282750003693ae1a017842d27500000209c4310046a56732418361e01e96752682832ad0441dd25627f45805a5e182c7842da65c24100063f0c926800066b8396a516b3156d2, 0x5e223c83428100009c43174c74d00461d6a52410222538361e01461e98396745576672ed6526512756300c92912662bd5e223c8342410000021d06a516b3156d24315ce03b2832ad1dd25627f45805a5e182c7846122dc66365c08a2da65b2e7, 0x61c0fe17803b3f222200035f36919b19b0001b03693ae1784291db0001977784281b00001d03156d203b2393b07c83af35a2223e47e736c4622321b01ba0703070300bc0960003280700700005d81db0700961fa4400700006300c92912662bd, 0x2410ca6a53156d209c4315ce74c74d00461d03b0222538361e01461e96745576672ed1d06526512812832ad1dd25627f27545805a5e182c7846122dc66365c08f2da65b2e75e62d15bd09635f1db1933693ae19b2e12ff68906611f22208f000, 0x9a7cd45d14621f2e135f18b19d77842508f0007cd3496890663c31170f914600066b00461d67509627f65d2fa11f7cd10011f0000026730048361e02682832ad0441dd25627f45805a65c5e182c2da11f0000d263f09f2cf64609600000216b, 0x66b6737cd6526518361e02ee1f15fc82c03c8344585e12da62e7842fa2e965919b00016b09c43161d66b6a508f11f1d21e909a0ca7cd14645d11f00066c03b1d200e3871ff78f1ef43c14600016b09c43161d03b6a52410ca08f66b11f1e9, 0x3a0f06d738524106c2390006427762410006426fd2390007c96fa61d03b45d1db6f63877ff1d438e78f1ef2221db00064222222200000a43d22200061d34975a3c31140f91db0006d211561d03b1d67ff05001a80575a3c319b45d1140f919b, 0x2fe0130130003870ca7ff1d438e23977e7c824125c2ff23900070d7c81b724538e35e1b61a135f36813c2410001b713d35d1b700065f3153567e73ae04e69f23223939e23900038e65f3153567e713c23236a0d31a134b2396f635e6f96fe, 0x3280840840002e710d4b014c2663f165d0e908a10d00077809a19d24324300037836d7c016d3c516d0003112457cb7ec3ce2120b76772a200062c5bd2d12a100038d3e414035e28100024168338d35e14024100035f01380f3693920e0241, 0x7cb09c43174c74d00461d66b03b6a536935e3317967782a20f313218c3b521716d2436756745576672445ca2d424d27a10d3f047708482f8318332a94924ac3f201f0ce0b156d3c50170170001a20b14c00b100046c83282e13616714f5082a9, 0x8061598233b51710840008057cb35e3310f32173b501f00016b31509c4316a56d211f34b6fa7c96f929d11519b1db7cd6526518362396f634912375a7cb0d533033b0182c935f3932412810170e01713920170005ce6732ee2682a17c23303c3, 0x16b01700d3b80847c91d23870160ca01c00e0ba0b17b67f513c7c279006c3690a101700035f1b63b07c83af1bb2177753907b40b10003b816b00d3156a50952ba1151d634b6fa7ff30529d01a8050d575a33001f1a10843117ef7c80840003b8, 0x5966552a62ee75b5ca2cc09c00003b18b2b70b500065d0fa2fa6630a10001735f85fc82c2d727e2e517d2dc2a113809c0006a509c4310170bf34b6fa7c96f929d1356d80b50d76f63b13550ca6d76e365f1ba3710e31d604c7ff01700009c6a5, 0x5ca0bf0000020ea16b0ca3151bc4317c201766b5ce6a567334b6fa7c96f66f929d08409534939e75a0661230b47cb1321260a50f63303553923b52a22173ae3191743352431ba6755570963812ad25613c16d09c0a12662bd2e55fc6492bf0b5, 0x2e366a64c2f165545d21f35f11f2e134968926309c00077819d18b42511f0005c96415d92f573882910d00000266b5ce67363065d2832ad2562ab2f55fc0e905a2a175b1c62d70d70000025ce6735570962832ad2562ab5fc05a75b1c62d72cc, 0x7b73156d206c79066b83903b6730bf0d710d27f2e563f2cf6466262e366a64c2f165545d14621f3b135f11f3693ae3687f129e36f7d615926334513500001766b03b6a56731bc4310ea16b0ca09c1d200d0bf09a0d710d27f2e563f2cf646626, 0x6d20a71356fa7c977b1153b539219b6f634912375a0d57cb2a23303192173ae1a13353311a80b41ba13217438124313c6755570963780a12ad2562662bd2e55fc6492bf0b55966552a60465d94587381350007ff2391d619b0006a501709c113, 0x35f6f911f3693682e136034978501700034b6f66f93496890663930a51a20000ea16b0ca6a500d0841d27c91350000176a509c1136d57b779006c13500d3b80840417c93221081d238709c00000209c7b731506c7906d50171137c266b5ce6a5, 0x62c5cc2fc09c0000026730171910d263063f26816a2cf5c90c364675b1c62e42d762c2f82fb5ca1c22ca01700003b6a567366b01709c0031bc0ea43116b3150ca1351a21d20bf09a0d710d27f2e563f2cf6466262e366a64c2f165545d21f393, 0x61c5d55da0bf0d72fa66a5b32f12eb5b965512d1a800000a5d211f0006410c32f52fa6750d700000219163016a5c90c32fa5b35cc2f10bf2d05e02ca6082f82e85f80bf00016a0c32fa5cc2fc5b35c909c62c6092f82e82ca5f80bf0002fb2fa, 0x21f1043320f700018b19d17c43221f00079e23c14d6221ed05600016b3150a76a56d261d45d09a34b6fa7c911519b6f634975a1221140f90f74111f96cd03814d6221ed03800001e05657403800001b03805256f01b0002912940d47c91db000, 0xf70006a516b3156d20f70290f80290000f811411734f0f800031535033221f35a3693ae32e0ad18f17f29e41d3b12240f80006d25bf0f039e82610e3491233b31141100fd24e68977a40e4b14af0290290004094110f70f83492ff0d33ae34f, 0x77a34d4b12760b82150f477e7c27dc0290000f436c0b877e70d37f0f40001f945d2de64509a0f80f735033210621f36936810732e18f17f19a3f548a0ff0f70003693681831070001f945d09a1221073497d680532e34f41521f0d607f1b466e, 0x6a51bc0ea1350ca4316d20f70ba2e121f12736a33200b1a135e7750f700034968979a1221024110f70001f916b3150a76a56d245d5bf2fc62c09a6305fc14d2e91ed5df6180290f70f039e36c82668634969b1237c83b31221d20fd11b24e689, 0x9a2fc6a51b421f3693ae3681072e119a2ff7ff4380180980e30980001f916b3150a76a56d209a0f039e36c82668634969b1237c83b30f81d20fd11b24e77a34d4b10b82762150f477e7c27dc0fd00079a1221024110f80003151f965545d09a, 0x6a561c5bf2fc5d55da2de6452d062c1db2f109a6d20a726601b0380561f90292cc23c5fd2e90f707f0fd0ff0f834980532e0980502ff0aa09070d23201b0001f945d09a6a535033221f3ae2ff12613f2bc0981d268669b0ff0003150a71f945d, 0x900006a53156d26a30d309866d0aa67a3877ff0906871b637975d0900001130ea05600071e71f7210380006a516b01b00d3b808413500e7c91d238701601c0d302901b0000b113c7f57bf36936817136f15902900016b3156302bd61d5b945d, 0x72445d03879e1f905616b09069d6fa7c943108409511519b6f634975a0f80900000f70031136d579007f7c20903b80840413bd32239a2143b10900000f73151f965545d09a6a56d20a709068634969b1231d20f877a34d3370f433233c331141, 0x46c7390b10000aa0b10aa00046c73c0b100046c73b0aa00009873e0980005d873d09800083662912d09000061c1a85bf1305d55da0bf0d72f52de62b6315e52e35b32f101b09001b0002de72a3dc3d95d55da6452d009a6a512d725626655, 0x5bf01b6755572e35e86462da0902f10f46156132cc01b0000026670f474c61d5b95fe2e674e75974f7577507517527530f400000267512d83d64965573f2e609872d0aa72c73a72b0b13dc7373d90ea7250387240f40000ea7350ea0007340ea, 0x26627f2bd0f70fd23c2538348360fd0000f82e52912bd2665fc23c0fd0000a80c26bd0f839c2a62505750f80006bd27c0f80000025d90ea4f42d673763b74073f0980aa73a0b11e02530f700001761c5cd5c06735d55da0bf0d75d411f63f1a8, 0x73f83d11062664663b2ed4580fd0000782cf74010e0332e26761100005d975b1c67382dc5e25e95e85e12eb10e00000279e0694f40ea7375d91e05e12e50b145865473a2ed0aa63b09874073f10600016a5fc5f62e50c92538360ff0002a5291, 0xff3bb1106551441332ea1c22ca5c25b12f80ff0002e62eb6541100005c979e0d206982940d6411da0222e275c63e5e183e0ff00004d00207821213016a2bd27f2662912a501b0fd0ff23c5d90ea4f479e7370d20221062532e50b173a0aa098, 0xff3f72ec11b11064d13313f0ff0005b55fc2f51275572f317313f0006496552e61270000022ad2832560ab11b00004d0020fd5c979e06960a82900440d6410782121300170ff1912ab02211075c64d0ff0005c979e06960a61f61e829004641, 0x74073f0980aa73a21561d8362a81006366642f922400000211b3f764574073f0980aa73a2158362a82f26355bf2f92240000021bc0b10ea7372150002ec2d55fc1bc00073864e11f2d614d00004d0fd00440d6415c907821213082979e06960a, 0x214d3f773811b22402321573a0aa09873f2ec61c7407412d65c00d72a52322f52de66362a2eb23900064974323200061c61d7cd2a81005c06646370235cc5bf2e32f96466742de02300000214d11b3f773861c4bb5cd5b46762d62242e2646, 0xd3b80841350411d20033876d579006c10832210800073861c14d11b2243f72398365b32ec65462902e2e32a564763709f2f52fa66322400014d3f722411b73861c5da5d50232ec0741ae2396266452d05df1448428450c35c02a5100239000, 0x5a5fc6120ff6632e661d25d28b2b55760ff0006122eb7845b30ff00004d0020782121300fd5c95d90ff22423c19101b0f70fd0005c95d973861c0c35c50046410780d75b466b1100f723923c00013016b3156a51080a72ab23900013016b6a5, 0x26a57b26f00004d0024310f85c92ad28325605a5fc23974c74d11b08e08f61c2760006a516b08e27663001b2e525383608e0006a516b08e31500d0a72ab27f83608f24d27600061d5b910065d1be2f224d0000022562ad28319161c79e5c927f, 0x8f00004d2764310f85c92aa5ea2e52a508e08f61c08e00004d5c94312942502a627c28b2b525d5732aa00000204d43174c74d26f2502a627c2d508f29461c24d8362940002912bd26657429400046c26f26f0002992c426f2dd2f46302952c1, 0x782121305c964140d00408f82979e06960a23c2aa2ec11b11064d13313f08f00004d0782121300fd40d23c5c908f79e06960a8290046416300172ab02211075c64d2aa0000021913f763023c00004d0025c95d90fd07821213022463023c191, 0x2ed64d1441735df5571900330330000025da5d527b2d014462a6451901900007696262c60002c439d2c40005d87672c40002bc2c42bc00046c7662c400046c7652bc0002b83992b800000a7632b80002cc2d90ef2b700046c7622aa00004d0fd, 0x786a54310fd13079e0ff7ae08e5ea03329430a00004d0020fd6305ea08f07821213032364e4f47600f87615b52aa2b72b82bc2c42c60332f411f5d10d20c962a6371003066290e92e45e60330002e62ed62f30600067066f2fc2f40005b5078, 0xb77ef17139329400004d0781306a54310fb2630fd30a30d5d927608e5ea7ae03329426300004d1ec3150781306a54310fb3492630b468669b15439e00d7c90fd30a30d5d927608e5ea7ae0332941540001f909a45d10211412241130d00004d, 0x9a45d6d21233171d234b6fa7c96f90d529d3302942a23ae1a13310a535f18b19d3fb15400004d1ec3150781306a56d21231540fb3491221140b409a45d26334b6fa7c96f90d529d33033b2942c90e035f36918b19d3fb31700035e3b03921a1, 0x44c31a0002592ed2f267225900046c0b30b300000d00e3553223170000fb09a45d1141224071ec0003873b800d0780ca08400e02902900004d07868669b1ec6a513015400d0841d27c915400004d1541ec3150781306a50fb34912211468669b, 0x1ef1ec32e34313c7c03176d501114677101100000204d74c74d0042696f838700e1ff1ef1ec34f0fb09a45d07814661c8361171484070ed0b30bd12540066a2592530195c063f2f52de5e531a79e1616226191ed1460001f909a45d1de1ff1ef, 0x32803103100021767735c6b115901d3616b36b56b60316b76b814606738f6b90310003c416b3037e114600004d6ad6b016b01601c6d66bb21200d3877bf36a0f03038111a10e37e71b97ff06a0321bd0e30007c915426900d6f802938700e1ff, 0x33c3ae13d3300d635e3b031c1b900015426930300d6f80111461cc7fb77401100004e1d67ff14600004d15426900d6f80296ad3870613b80fb0787c90116d724a1cc7bf0e31ff1ef3313131ec03a0bc7d66f97de0bb0312463a63b50f5011000, 0x5c50c31ee2eb8435b46752f50ab0005ce61c5da5d524d1ee5fc2cc5df8422f35bf6536552f21005c021700004d65f2123151cb6d269f08f6fa7c911519b6f634975a0b41ec00004d26930315604e0fb3876d61467ff2626bb6872120182032ff, 0x75a21700003033700379021700016b34932e0f01ee0003bb0ab0ab00004d00265f2121cb26e0781301ec19126f0330ab00000261c1ec74c83674d0ab25926f0230230000021dd5d97385d51912832ad2564f40ab5ce2d161c5da21727f641004, 0x4312631ec0e100004d1540780111b901a6f626930315604e09a45d70d2626880182032ff33c3ae13d3a536a1d81ec0fd18b19d0e130a0230ab2175d927608e7ae03302300007813016b6a51f909a45d21f3691ee30d21714131a77d7d46fa7c9, 0x3cd6847c07ec3d03d13ae7b218b19d04a21733a80534f2620503a520321f0000fb09a45d1141223fb21700004d0111542693030fb09a45d07815604e1b96f601a0230508051141220e12127ec3cd3ae7c03d03d17b218b19d3fb02300004d078, 0xfb07801a21f4316a52e10e16d233a80534f34e1b42620501b72ff0d604a20335e3b004b16e39236f0d91573bd02300065f3153563903b37c803469f2ff7c91b77cc0351b677e35f24513c35e3681a11b700004d0230111542693030782127f3, 0x6d66bb2121cb0ca6d27ff01d7e72ff00b7c80183b125c68700b00004d0781540236d66bb6ad6b101d6b30370112121cb2693036d21b43873ae18b19d27313c6b621733035d7c06b734f0bb3700753b07c26b901d00004d0237c9011154269303, 0x6a11ef1ff11412249702300078f0a050901d00066c06b01601c6d66bb19c16f6a169f6903cc3d403205319601100007800b16b1d500b00004d07815400b1301c96f83876d613e6bb6d800e2127f53cc8097d100b00004d1542693030fb011023, 0x1ef1ff01601c0b382f0630e10b30000e113e84705843c0e100014284813e0000f542541b0580754973f31170ae0db5560e10003280630630000f55060580374190ae4973f00751250db55b0b300004d0b307500015c8471424ff03700038700b, 0x6a11ef1ff01601c0e10ed1255060375b31630581173f00370004971178360e550613e82f0633f30e10000f500b6a166c6d73141bb3023871ef1ff01601c0b316350613e82f0ed0634973f31170ae0db5560b300000b6a166c6d73141bb302387, 0x21911a40005d507400115c00000215415400046c2ac1540005d500b69f6905da07161c66c01601c16f6a10406a038732f2ba30f1ef1ff6d70ed0bd1255065b35cc0582f22f45c02f510064116a5d627a1a42222b35a35251ce0e100038700b, 0x1ce5ef4d515e15e00021721f54122a00000228321f00000204d22a2170005d522161c83619c1a416a0595ea1ae62959e21b1471b71c92581ce5ef4d515e20800004d83a1ce0005d82481c900004d0022081b700000214714700004d059059000, 0x69079d6851bd3db0322ba04c3d234630f36427025e0f51a13ee3cb39201d5d55da61c07102314e0b30370db0e14971170ae8365b30c50e502e50622e15415c27a56e20822a15e12d64e11f2ed01d00022119c5fc2cc21b62959e1471b71c9258, 0x3ee16b02300000b30266c06b01601c6d66bb19c16f01d0233c73430f101d00000b66c06b01601c16f3876a11ef1ff27025e02334f8012b62c550602300000b6a166c6d73141bb30e30206b01601c6d66bb19c37116f38704032f6a01ef1ff69f, 0x12605070d1ff1ef50606700004d38002300000b66c06b69f6903870166d66a10406d701c6bb1ff1ef32f16f19c01101d0231411bb3013938012b62c50370323d227025e50601d00001601c6a169f0531960370006a83276dc6607b006706c3ea, 0x39801d00000b66c06b69f69001d1e83c23712296d103422f0673b336d20904c3e53e71d370d01d00000b66c06b69001d1e83713b23c23cd25e27022969f68506706700000b66c06b1e837169f6d10346906d30682b62c53846d430821e023301, 0x2f40e150844702702802a6711450001cd0db5460e100004d1b10db00064e11f2ed0b30000a027857d06700000b66c06b01d14515f6ad19c1e837101d00000b66c06b01d0651f41e81fd16f00d33230e31431822020a8122350bc22f33a0d91d3, 0x1960005d569f6905da07150844702702802a67102800004d23815f0005d569f6905da07161c3086a266c43f1174970751255cc2f22b42f40e150844702702802a67115e0000a220449214e0005d569f6905da07161c3086a20751255cc2f22b4, 0x30820a34e2201fd81433f3670d93920f53913b468836d3cd3d031423539827025e29a28c0675da5d51dc57914514e2030180f630c3a105815e61c70d6a25c02f51002eb6412bd15f5bf2b40281eb0db0e162b5581962a056702800004d002304, 0x81433f3670d93920f53913b468836d3cd3d031423539827025e29a28c0675da5d51dc57914514e07161c6a20282f21be2c10db46602a50857b1cd02800004d23b0db00000b69f69001d16516b66c0651e800d1e72293030346843b304c1f4333, 0x2ed1be5cc5bf2c112502e2fa2b20e13fb1c95335244432a008c62b08c00032808c08c00046c1f31c900004d1fe15e00000214514500046c1e114500000b69f69001d16516b66c0651e800d1e72293030346843b304c1f433330820a34e2201fd, 0x272a062b02800000b66c01d16516b0651e73cd1f41fd22969f33f3671e800d3030343d02208143142353333080d939827025e29a28c0670b302815e14583111768436d6880183920f630c3a157905820a32e1635d56905da0711dc61c6a22f2, 0x1e73cd1e800d69f2293030343d02701f41fd33f3672208143142353333080d939829a28c25e5790670b35d56905da07168868436d1dc61c0183920f630c3a12036a202814515e08c5c02f51002eb6412bd5bf1c92b44420e1026526447533507, 0x2353333080d939827025e29a28c0670b35d56905da07168868436d1dc61c0183920f630c3a13b304c20a34e0f539132e2035791630580285b343f83602e0e52b02b31ea08c1e652245f15b0a23f002800004d1ab08c00001d00b16516b66c065, 0x23711200010f11211f10f0008361e11eb12b08c4f74c908912d1965652d11e100049750a13e15e20441b1eb0008363fb43f12b1e10001630580e53fb1ab00001d00b16516b66c0651e73cd1f41fd22969f33f3671e800d3030343d0220814314, 0xa24ac1880000b361c5da5d51e73cd1e800d2293030343d025e36d70d1f45b383602e15c1ab1e10ae10f1884f71eb2ec13648f10f0004f74c92ec15e4ab1eb0008361e73cd12b18518850a13e48f20441b0db1124ce18800004d11211200046c, 0x2a3fb50e12e1cd1364971f308500004d1f31f300046c1b31f30001b31cf4cb1b30005d55da61c5cc5bf8431eb0005c08451e10001881e800d1002eb0d715f46302650c1c949712e3fb4f708314e0001002eb15f08346344214e1c9083000204, 0x5da61c1dc0710b302882f0c21540ed06310f11718808514241b19615e49744812e02e3fb4f722e11214e0835c02532c10db56702800061c1e11000d72e514e0005da1880b361c1e800d14e5c01e12f22530850db0850000b361c1be1eb466085, 0x1d16516b0286a526e00b00000b66c01d16516b06569f6901e71e81f43cd22900d6a233f3331fd30322068436730868836a30e3148140343b336d0d920a2030182353d004c70d39239832e34e27025e0f50f629a28c3913b430c1593a10675d5, 0x28e2ca5f804800020117c1650005d945d11418b15179e20117c14e00064e5d12f42ed10f00066b0832530e70850000172f22ed67208300026e01a02868669b02900026e1d500d0841d27c90280002691d500d02901a01a00004d43101d00000b, 0x3fb17500026e01d1d50fb3b00b735f0497b637004106c6d52a839277b04900026e1d50c267682f01d45d0fb3150ca1356d22a86fa7c96f61a227911529d3490661230f61140a50d539235f3307e92a21753ae14e18b2d53fb61a0481654e2620, 0x2eb2f966404804901a2a87c96f61b904800026e1d50fb3153497cb04924509e7793aa04900026e0fb3497cb3152457e73ae09e0bb3311a136a28904100e38e2c90e009e0003ae3490fb3307e91a109e3311750a518b35f09e00061d83645d117]
private def c_0_5 : List Nat := [0x1751f300010f26e01d1d501a0490fd1006642591a21b900011b5ea7ae0d275b0691751885d61a20002f92e25e81880002cc2d909e1750005ca5bd2f609e0007c96f61b904900026e1d50c267682f01d5d55da4bb5cd0b30e72fd2f22535bf1eb, 0x20857a04727e22a0ce58d4b224723700000222a22a00046c25522a0001d50841087c91080001d52c101d2df0d21fe5ad2957c908426620120821b0002c126a59f2080000022562010000022832850d47c91fe0002591006642ec1bc5b55fc75b, 0xb26e1d50c267615401d45d0fb04803b1b93490b41143c322e0f94091f32e55b55fc0832c11bc5d975b1c67382d92cc5ca5bd2fd1db53921b63c2cf63810826a0fd26634b20857a6f922a0ce2374b22490480001d52c126a0fd26634b6fa7c9, 0x28a5820ee00061d1e014e7cd1db0003490be7a70f91b90000480ed34910f00b26e1d50c267682f01d0fb3150e71f31082ec1bc6d20fd5b55fc75b0691c612334b6fa7c92d92cc0d56f90d027e39e29d5ca3302fd2942a21a117d4f30ce00010f, 0x5cd5bf2f20d00000ed34926e0fb0b422e0ee1147cb1541d50c282f01d45d31500b6d226a0fd26612334b6fa7c92080d56f91b90d039e29d22a3302942a23ae3191a133101f0a50f333535f1ba18b1743814e21db15113c2d55d55d716d5fc24e, 0x73a04800031526e1d50480ed68669b0286d23490fb0b410f00b0c267682f01d0ce0ee1006640d01d21a21d130a5d922402800012326e0fb34911445d31500b34b6fa7c96f91b90d039e29d0d53302942a23ae1a13310a535f18b1744e91512f9, 0x1001f362f4f40c92ab20121f5fc05a0ce00026e0fb31534b6fa7c90496f939e29d3491230d53302942a23ae1a13310a535f1740b50d00001ec64e1f32ec1bc2152665b55fc5d975b0482082d92cc0aa2015ca0980d273f2df7406380ce000002, 0xfd0445ea03327c2a625028b2b525d57303300000275f0ce00000b26e1d50c26763150296d201d08502861c0ce74c74d0ee0d00c90fd10063702800026e01d1d53156d211b0d00ee00061c15426e1d50c201d3151086d21ec22e0ce2ed0d00fd, 0x1a11ac33114e0a535f15100000a1ac1ac00067626e1d501d0291ec15161c4bb5cd8360902ed1bc2152e25d90486450aa74009873f15100031526e1d50296d201d0d00d20fd1d10695e15fa2e215100031526e1d50296d201d3234f40b30ce0d0, 0x3156300fd34b6fa7c90490d06f939e29d3491235d55da61c4bb0d52798360902fd33012d2e22945fc6282a217328d18c1a11ac4e41b900031526e1d50296d201d0fb1510ee11b61c34b6fa7c90498366f939e29d3491231bc0d53302942a23ae, 0x1dd5d90ea73f1670980b10aa04814f00000273716700026e1d501d0291ec3156d20fb34b6fa7c90496f939e29d19b3491237cb0d533029424423e4e114f16713659f5051d11a956714f00004d0021a91a900004d20c1d10005ce67626e01d0fb, 0xff0005d90ea73f1670980b10aa04804800031526e1d50296d201d0d004421500026e1d501d0291ec3156d200b82f0c215402822e03315166b2ed1b914f0d004402800026e01d0292016726712fc5ce6761d55d561c4bb2d183663874014f0ff, 0x2bd1666584e62e612c0ff00026e01d61c8366726712fc1a45ce5d52d16387400480292501d52a60fb0ff0493497cb7c96fa29d34b6f931539e6d21230d533029423e19b2011671ec14f5960a68312a91d12664e014f0000022ad1670000ff1dd, 0x2cc0ff00031526e0291d501d1a408521561c83666b2ed6726712fc5ce5d52d16387400480ff0497c939e6fa6d21230d53300fb34929d34b6f92942a21a11ac5da2793ae3310a535f18b4e41146764bb2fd2a11ec45d2db1655e162117328814f, 0x26f14f00031526e1d50296d201d3234f40b310f0ce0d00ab0fd10008516720123921f5fc05a0ff0000c963708500026e0850b303308308300026e1d501d0291ec3156d20ff63016a0851b908500026e1a46765ce0852155d54bb2fd0ff61a616, 0x7cb1140d53302942452a22443ae3191a11ac33101f0a50f333535f3931ba18b14e7c23812d513c61a16d16524e6216205911042dc2272a356305515d0de0550000ff08326e1d501d0291ec3156d20d00ee0fd14f1006760856641a20ee000002, 0xde1a40550003495da5d50fb7ae5ea5d979e2cc1f91025e60de2d02ec6280de0006424120de0000ee61c5cd2f25bf2eb4bb5d502908326e01d0ff26a1d52c11ec3156d245d0fb6765d72fd2f96642bd0fd26634b6fa7c90496f939e29d349123, 0x550331511a416a14f7ae34b6fa7c90490d05d979e6f939e29d19b3491230de1140d533b3302c929435f2a23ae16518b0280000020e80de00008326e1d501d0291ec45d0fb0ff0ee5d561c5cd2f25bf2eb05516a14f0016640492fb2ea349114, 0x4874062b2e60ee66408801963b14800004d01901900004d0880880002f95bf2db1886456392d12fc6380ee00004d1610df7ae0e800000204d1480de00004d22c0830007c90496f600d14605500000b26e3150fb45d1d501d0296d21ec028083, 0x7c00014867614f61a0e81e075b0691c65e15fa2e22fd0d216721721f07c5b52cc5ca2d92d766b6712ed07c00004d07c07c0007385d95c90e85fc8340cc83614f00004d0cc0cc0005d561c4bb5cd83602e2ed08315c0de6765fc2fd0e82cc616, 0x281f422507c16f1d510030308505510f0de1510001f416f3032250551d507c32340d4f40b30ce08314867664c5fc0df0d26292e207c00004d0df0df00004d14814800046c7441480001f416f3031d505507c07c00014807c0de5c924f5d9738, 0x5e62150005d96a51f422619c4134266f83cd16f3030fb45d1567c07f33d03d168421a7ec7b204a18b1b911414e16577879e1d10004134266f833a80534f25b0503a52031b900004d1561560006646622e61b200004d1b21a200025416a1a400b, 0x16f3035ea63069069f3332201fd06a03430881436a30e3143677f33d02350d904c3983921703b41592151ae2d921b21500066c75b0691c627102162c21b00004d02102100028c25e5d975b61e5d55da5cd27d2512ed5897402db6455bf2d02fb, 0x6301d17ae2152a632364e0b310f0ce2ed0d208566f2e62d90e95e62e46292232b55601d100004d23122300004d2232150001b26a52261f416f3035ea6302544f41d11e069f12d04806a2157f361c75b21b2d91d10006a522619c4134263cd1f4, 0x4a02f1527780b533a80534f25b0503a520302f0005d95d55da5cd79e2f21f917c5bf2fb62c2d064511918242f1520003cd7c03d05d91a45ea6302d926c75b61e5d55c82271f917c2a359315202f43202f0005da5d53d13d024c2270006a55ea, 0x7ae0c21a256b09d21b5d55da4bb5cd1dc0712fd2ed2f24495bf8311f51c92fb2ea42e5ae65615b2b15241520001a425416a6370856646302c17ae0c21516a51f422619c4134266f83cd16f30300b0fb45d1567f37c06843d03d17ec21a7b218b, 0x6a0346881402350d932e80534e7f336d39839204c28c1700f639130c3a11522d909775b5d55da5cd1dc0712f24464661cd1360e10a21b30bd04740102f00004d1b31b300046c8301b31b300069f69004c06a1a425416a0856646302c16a50db, 0x3981d302f00004d0f20f20001516a51f422619c4134266f61a225416a1a400b0c21d110008502f10f02f0001a425416a0856302c11516a50db7ae0c222619c4134261f416f3031a25ea00b02f2201fd66c69069f33381436a33230e31436703e, 0x2f623b00066c5d975b0691c67381e50212d96592380005ea7ae75b21b2d92370005cc5bf2f922c00066b2ed2f267222700004d6e515100004d6e10f20001516a51f416f30322619c4134266f802f0f222f2201fd81433231436720a2350d933a, 0x2d861a6217382470005cd69f69009b20045b1361b143b1cd15306723700046c2901cd00004d1b11b10001b11cd5451b100010f2276761b210022c2f25cd62f1f32cf2372382d561a82c7386212dc5ef23b2ef0425f82d12fd5d61f3000668659, 0x4570570570006f61501cd5451b10cd4081500000a027822c6f60672104241364080cd5835495461501545be62d56721d15000004702d06724800010f00b22728c25e6762545cd2372475bf22c2eb65a1fb5351c953845b0632470002ef5f82d9, 0x8143670d93920f630c3a136a30e04c1703b415939139828c3cd3d025e1a134e1e833a32e68814066c6f66760972472f25cc2fd12419f0575d55da1eb0711dc2f046648b2040a212e4900570005cc24815014515e1c94241365331670d22e2646, 0x510510005d805105100030811769f6905d55da4bb5cd0711dc2fd1242f25bf2eb2e84434ba1c902d4490a20002546a500b02f2362261f416f30369f06a7f31f315f2bd22710f2c10db19c4134262203333081171fd31423503436d690362805, 0x2375d602a0521500ed0750bd5380e10520001501641500004480a38471640001532103f341b0a30a30006f60671cd5451b10cd49815000006a0720525940520001a15cc5bf2fd12419f2e84ba48b21016412e56e13e0513f341b0a313e000328, 0x16f2202363333081171fd31423530369f06a03436d6903628058143670d93920f630c3a17f304c30e36a1703b439139828c3cd3d025e34e1e833a32e68814066c6f667625410f0db2c11f32bd15f05756a0940a22780a024813e2f26682fd200, 0xb02664e2ed66f6705381fb02600019c4134266f63cd00b0db0e15465380cd2ed2f247602a4914af8472652644e21b26571860263f10260002c106264e2ed16843b06200000205705700046c10505700000b02f2276a522619c4134261f4, 0x8050f630c3a139134e1e833a32e68866c6f62540ed0750570bd12411806715306202605156e1634f74e24c92b517784729f4901ad02600019c4134266f62540261451c902a0db0e15464a80cd02600064e2ed2f466f6700971fb4764a80b202a, 0xa02480264ac15302a56e05115b3f30260001630583fb02a00000b02f6766a522619c3cd6904134261f41fd36716f30369f0343d025e2208143142352363333080d939828c06a7f304c30e36a3921703b405261c2480a02780fe22711736d362, 0x5256e16305802a4230ae02a00005115b3f30520006a51f422619c4134261fd31423516f30323669f06a03436d3333086903628052208143670d93920f630c3a17f304c30e36a1703b439828c3cd3d025e32e00b02f67611705261c0fe278, 0x6912e61a4c62152a61965604750580420000021800520004921f416f30323606a36d0523f347b56e0721631ab4b30424be2fd1a351c29f1f004200000223f0a20000fe67615321002a0bd1245535fa64c2232ce06974c61a74d2d566b022062, 0x30323669f06a03436d3333086903628052208143670d93920f630c3a136a30e7f304c1703b415939139828c3cd3d025e34e1e833a32e68814066c6f600b02f6762780a024857e0fe0620670a20bd1f54ac4920ae84704205282f19f5fa51c2ce, 0x33a80534e2350d904c25e39839228c1700f63b430c3a10260425d55da61c4bb1dc83612419f05806304702d5791632b54f70260005d569f6905da0716f642e4491ab1428481f515e12e08c4c90580000266a51f422619c4134261fd31423516f, 0x3cd7e24266e01e86f60f23121516e63160261567c07f33d03d168421a7ec7b204a1b96e925b6ea3706eb7c20260006a522619c4134261e83cd1f416f30323600b02f67669069f3331fd22006a03430868836236a30e3143678147f336d3d032e, 0x5ea22c2f25cd0d275b0691751885d60ae00016721721f5430620005c90e85fc0cc0580880db2c12957ae16721721f54305800066b25305800032340d4f410f0ce0831485fc0420df10008504200004d1610420002366a51f422616f19c303413, 0x2ed0d20c908566f3061002d90e95e62e462918a28b2234c304200002815f2914c402f0002fe19202800000b02f2360260281f422507c16f0423030550260000420585d92270ae00424f0e77380420000420586760880db2c1295100664062085, 0x1a239c1be29512a0db4cb0ae00022767625461c5cd0b32f229512a0db22c1b202815f2914ca0ae0001b26300d275b0691751885fa5d610008507c0001a405e16a1a239c63029512a0db4cb05800025421517b27c02f6307ae32364e0b310f0ce, 0xbd0002540424f405807c02815f2910ae66b0b22270f712d10664c07c0001e05d961d66b6506716722f22f16520b200029512a0db4ca0ae0002540424f40586761b207c5d561c4bb5cd0ae79e5d78362ed0ee04874007c0000b35cd0ae2f205e, 0x66c06b07c0e11b21a46764f41050b225904805f64c0ee66b0b20005ce2ed6726711062fc75b61e74009e61c0ee0ee0005ce6726712cc2fc09e10600004d05f05f00021f0bd21729512a0db4c810500021f0bd21702815f2914c70e1000002181, 0x230ee00004d70b0b200016b1d566c06b25407c0b25ea5e316a02815f2912e561a74c83474d8360ae22707c00007c16b1d566c06b1a45fc61a05f83410f8361052270b200016b1d566c06b07c2170bd21f0b221517b27c4c207c00025416b1d5, 0x3ed3df7c230216c21a3bd03068935239a34a0b63943103503cd6ab2136d91b53003843593011260bb33435813d0300001ef25e2b612e12e0000a00c878f4fc12e0001d33e63e50d90d80231060001d566c06b3870b21e837133a22005020a126, 0x2dc22c5f85e61b22e90810002d11a46762fd20325421517b2d52cc1732275e643f0811501b22f91f74420810000bd21702815f4d315000061a6162cc14200012e5d979e13e1400001de13e13e0002512a713e13e00025e1ef2b650113e0003b7, 0x6304702b0c65790c600004d1871610003513611b60d839b15300004d02c02c0003ed3ef7e67fe0b67c269f6f86d13383840346d435002c3013130bb02c00014012e5da5d51dc0b35cd4bb61c1ef1a46765d72fd2d114213e0815fc6216202db, 0x2200ee1063e704c7f30683843b23df8013cd12e5da5d50346d40231260501dc30227221e02c1530300710b35cd4bb61c2b61ef25e2545ea5e316a02815f2e567661a5d78362532fd13e22112a0db6216204ce2dc1435f84fc0892340da1613fe, 0x3df80114069f3e704c7f306838412e5da5d50346d40231260501dc2035cd2ed0710b34bb61c1ef2540c62d57ae67216a2f26765d783609043f2fd12d2e21736280870c600002616b1d566c06b00b24007c8024134261e869069f3b722930922f, 0x6765d70da1762fd22183643f41a14212d08009413e1ae60c00b0003280800800002276762545d561c5cd0b35d72f212a0db17622122c1b202815f4ce0da00002600b16b1d524007c8023cd66c06b6903b73b24134262291e830922f0ee220106, 0x76008000000276102600025400b02616b1d566c69069f06b24007c8023b74133cd3b24261e822930922f2200ee0341ef1063df3e780112e04c5d55da61c4bb0b37f30710683846d43022720230301260502031dc1400817ae0c616a02815f32d, 0x17b18a1d569f06b24016f2152230941cc6d108907741d0c600027c28b4c30940001c75c900b61d16a2e55b55fc6536546262c62f32c41732bc2b82aa0260803231bc0812cf63f2f20226722fd01567608100065465361d1c884563f081000002, 0x28b2b557314300028027c7c90d40d40001c73492360f034f8053035c92150832261cc19c0501e870d0da1b925b38e0da0001c770d2360f030369069f3331fd0920773086888140fe2031f746d4510af1d949d0da00004d0af0af0001c716b, 0xef14d64e5ea3495c92f22e85d10c90852d25f32b72cb5c60da66c1130731d008a16b1ee0a70837711931b00730001c716b2693032a66a50290d40a705525d1432500a70001c73490c62360f02a63030da6a53720290d40a705525d1432500da, 0x3492b71612f22e85d12d22cb5c60da66c1d50c22a62b50a72152231a25600a70001615b322b2e22fb6175c62ca1610002d22cb5c65fa2e71885b21610007ae6302f00ef2e414d6762e20735b35fa0c92cb5f30730001c72e46302f062c7ae66f, 0x2152231a20da23617b18a05e4d60990001c737213501d1d525d0a82500c22a62b55990990001c734966c32009907f0fb1d52697b730380534f10b1214160da6a50296d207f0001c72b52a60c22152231a25600da0001c72e42f062c66f0ef14d, 0x7695de64564614d2e46232f066f07361c15c5d12b72f25f35b32e32e267609907f0730001c70817ae00b5c961d3230800262aa2b82bc2c42c66307696456462e46232f066f5de14d63264e5ea3490150730a75f30c95d107f0990730001c7099, 0x1610001c71bc66b02213f0000a71352eb62e2f266b2f42d50a700013f6636622eb2ea6551350006642ea62e2f265d2f42d50a700004d0640640001c70f016f26911306b07f0001c73495c900b61d0816307ae5ea3230800262aa2b82bc2c42c6, 0x8b0001c766c2691a411316b30309703b1672a65c921521717017655d4731660eb23d3f177977877117000004d22d1760001c755c1622b03f04201681720524d617000000204d16816800046c7451680002f22f416400066a83e16300000227b, 0x2d31800002d32e35395bf65d2f42d51700001c71a461d0646536540a766c0fb11726911316b30308b5b52f31735c90e767603b2fd13f3230800262aa2b82bc2c47695de62314d1610ef1631645d12d30fe5e940b2eb07e66308a1706a51086d2, 0x16730308b2bd1706a510801d0550fd08b0005c915f21521755d1700001c734966c26934f8050731a400b61d1131ee0646546530a708b1356641e12ea17062f2f201565c18008b00064e5fc5b52d55d91eb75b7382cc2d95e95bd2cf2fb63a5bf, 0x1c71672a65c92bd17017000004d1551550001c734916f16b3038050df2261cc19c0501e81b970d38e25b1810001c716f16b3030df0550df0001c71a46a537210805616b0ca0496f82760560001c70731a43495c900b61d66c11326916b2a6, 0x3413d18e0d93d03920f630c1701861882d52b71645df1925bf1610a01a30fe20b4ad1810001c71a461d0646536542f35b52d52b71645d15df6014d70fe1611724781a300011f84519200018618765c1880002f22f16731870002ea2eb664186, 0x2c45d52bc2cf2b82aa0260803231bc1a313566462f6332fb2f265c1ab0001c766b6760222e21a30001c734961d05616f34f1a406465365434e1168052152f35b516b1ee30318169f06533322506a1551e730868822636a30e3143678143cd050, 0x4d30a61661851934367f902512819947f0c00dc53f1ad2874ec1280000021ad1ad00046c79c1ad00031464e0bd69f43b42b23042207e3096d11283876a11ad1fa1280006421ad1ad00000a4451ad0006536542f35b55c961d2e46235df7692cc, 0x574d34c24e30c01b10000020c40c40001a41927385c91501866631880bd34916f34f34e1168052172f31284d21663021ad1b01280000f60f579d1b000030e81418e3920d90d83641ad00069f1553876a113c1660001c75df64e0bd2405c9176, 0x32d7382361d534e34f0fe1b03ee1be1d90bc0a647002504543a56082f02500034961d18f1784d24851760574d34770a60a60001c71d53136e31e86d122f1d91d900004d3001d900030e8141a13920d90d83641be0003495c961d4d24851760c4, 0x69f24017b0bd1500a71861881ab6632d52b732364e1641925df6010805bf1612e07380262d30ef5e92aa5f41351da2b809b2bc2c476912832d1991b11621854d311217602530231018f07e09741c43a82f5600450543ed0250001c734916f805, 0x1925d10a078f0c883461a1ff2702c54ff0a60001c700b61d5c90731a40255fc2e51861886631bc1645bf83461a6122f508b00004d0ba0540001c70731a43495c900b61d0645b56536542f317308b05616f21521780534f34e1161811d5236690, 0x5b0002c28010a60001c707334937221700b61d1a40255fc2235c92e508b4db0a61bc0ba0e767666b61a1a32f283462e22c2eb30b08b0000ba2f265d2eb2f56630ba0001c700b61d67284465c0ba2eb65d0ba00004d24b0ba0001c700b61d164, 0x33a1ee5c92e55d122c5bf1bc30b6622c066b6721f60b61fa5360b600069f69066c3496a33726a40b634e34f32e16b0a679d6850f505b20565f3c23cc3cb6a10406e32183930b60003eb3943b73df7f37fb04c1b505b3e53866d11d303470d36d, 0x5437266c1a45fc61d1ee05f1cc1e833a6d122f5c92e567661a8345b30b60ba2db6026115e173812812c0b60008345b32fd2c02f96626101f61286022dc2da2db5f865b6682f01280002a71de52c12800066b2f41bc0ba0001c7676349240054, 0x2e51ee32e32d05f18a0bd8023b71cc3cd3b21581e86d133422f33a1063df3e780104c0d87f33de06816e38402c30e13d08b0b61ff2c51295300dc15d4a605711847d4a412c08b0002fe13112c0001291284d212900004d1a51280001c7349240, 0x4a64848311620001c705713447c0c515800004d1341340001c733819c69f3090343d031430266c12623605f22f1b01063e01be3631310001c737266c0651cc16b05f0b60001c707334937221700b61d1a40255fc22324005469f69066c1265c9, 0x20d10d10000021601600001c73493722171a45fc22324005433833a19c41342612913116b2b516716255c0a41764a60ed1345291c51620008311451f515e4c95271c517600004d0a40a40001c737224005433819c4134265fc2230dc15d158, 0xa40000520d113455c5271280d10001c75c90dc15d4844821181340001c71a45fc3493722400540b61e833a1312b52172231620520bd1600d11760dc15d4840750571344d60c51c51284a00750001c705455c0a41281765274a61c5134176000, 0x4266880610cc00004d1d87c43cd0617c026d0610001c700b61d5c90731a40255fc2e534924037205422321708b1660b61e833a1312b507512b16b1671850d10a40dc15d1344821391180af4a64d312808b0001c755c0a41285271454a65290ed, 0x1c76a51086d208400069069f3333083620730001c700b61d3490731a407f34f34e0250250001c70731a40255fc3495c900b61d12608b1d526916b3030cc7c90490550842260250001c73492691d516b3030fb1a42390cc22619c0504131b90b2, 0x8b19c4133cd7ec4267c03ae1a116e1e87bb36a33c3b504a1d71310001c70ed1a45c90830df5fc1180001c71a407f16b3031676a510801d05521f2ab2015fc05a0ed0001c71a407f16b3035c908406a08b0830df5fc0d10002261567f308b000, 0x21c30dc00004d1af0c50001c71131d506b22323618a2400dc15d0c505715847c0e50570001c71131d506b1e823618a24007f4a68311f515e13947e0c50c500004d13913900023118a4c91390001c71a407f16b0733310fb0d10ed11822603d, 0x2360bd24007f5c92c82e505f0b618a2231e81290570c40c552c0e522e0c05305ab1f50570001c752c4a40eb0e50001c71131d506b1e807f5c91c91e65300a41540c50001c71d52405c90e52b052c1ca0c512c1e64c75aa0dc0c40c04a00c4000, 0x6b69f6903e739120906812c0001d33533613850d80f53911290001c71a407f1311d523611306b05769069f24030730f3015fc0c417b21514130203e27c0c50e50002170bd21f4c20c50001d566c06b6a122f1e80c40001c71a41131d506b217, 0xc527c00c0001c71a41131d506b2172360bd24069f69007f1e86d13c233822f0ee07e20a41c30221e2721d90bb12915312c00c6cd04c0c57f31313df3de2af0452be2bb1ce00c0006d33ee7f33d73b31d33db80130134717115736313100066c, 0x7f16b3030456a52390550450001c716b3ae0fb0b208322603d19c0d84133a53664260100450002fe0100100001c71a45c961d1d523611306b2400575b55fc65365417b2152f31500a71861886632d52b71641925df6015d114d2d35e900c1cc, 0x5d0001c70fb16b5c90b20616d66bb19c22608305503d04500004d05d03d0001c716b1260730d12ff3ae3050fb1a45c90455fc0a70b20df22603d19c0d84133a53664260100100001c71a407f16b3036a510805605527600e0a70001c70731a4, 0xe500c35001016b0730ed11822619c3cd7c03d004521600c00004d20f0450001c71a41d523611306b05769069f2405fc03e17b21527c0c50100001c761d1a407f12600c16b3030730fb0d13050100456a510801d0560d605d7b600c00004d1b4, 0xc95d12f25b32e22e367600c0001c75c916b0f00732a63030106a501d01a05527c25025d1430450001c70730fb0f016b30308322608b19c0496844133cd7e27ec4267c06e03ae0f23121516e63166e96ea0616eb3707c20100001c761d1a407f, 0xd528e2f033033b57366f2812942c90d41c02522a235f0e05f30393ae1740c95d14e42f203900004d6ae0450001c70255c900b61d00c0816307ae5ea3230800262aa2b82bc2c42c67695de64564614d2e46232f066f0451d523666c0c60995f3, 0x3fd0a700024312208100004d1e20560001c702500c68669b13a3440453c21f46a526e0fb7cb3152360296d21235c900b61d0816307ae5ea3232502a60800262aa2b82bc2c42c67692b525d0fc5de64564608e14d2e434b6fa7c96236f939e29d, 0x19d1220812de5d52d127a0d16330e517c1024840d100060d6152f50e500029d0e92f56642fb1942934e60d10001a40fb61a1e56220812de2dc5d55f32d10c60000fb5de72a3dc3d914d61a09a19d1220810a70a700061c64e11f5d11971d0121, 0xe033c3ae0a77692c42bc2b82aa0260803231bc5c10c68340d167666b83511866422c2f92db6110560000fb11862160d2db08a11a1936721d011e1973fc1180000fb17c1f91022d60e565811800011a08a1933f60e50003ae0c68341741a40fb, 0xd53302942a23ae1a108135f7750d10001c76a51d22760c60001eb1921871bc0a70001c71a468669b13a3440453c21f46a526e0fb7cb3152360296d212361d5c90387247250642e52ab0fc05634b6fa39e29d0d56f933033b2942c91ba2a235f, 0xd56761183302fd29b29413f1632a264e1642b73ae1a119e5df3311610a50ef35f2984fa19819767000c00017361d6760e72fd73813f6011642b766a1180001c768669b13a3440453c21f46a53152360296d212326e0fb34b6fa7c96f939e29d, 0x5fa2fa2f96760390006761a129d5b56536542f31730252fd29b4f30250005b567617319e0250001c700b61d02500c68613a69b3440453c22361f46a502931526e6d20fb1230391a40565b55fc6536542f31730a70c634b6fa7c90d16f939e29d, 0x6fa7c96f927e39e29d0d53302942a23ae1a117d3310a535f05612d5e302516a6301382712d962c0250001c71d516b3ae17417d27e0fb3c303b61d1a461a0252e513803905605600000219161223a5bd62c2cc27b5ce2ec0560000fa6636622eb, 0x3b5d973806975b4f461d0480b41f46a501d0290250fd0ab0561e56765b565365418618866311b2d91752716266642cf74008a11a63c1d011e40c02500012d2390560001c71d516b1f46a53150296d21230fb0b45d97381c606975b4f461d34b, 0x8b7c03d03d121612968431108b0001c71d516b3ae7b219777811812900003b1d03f21180001c71d56a501d2a50ef0000fb08a11a40c0b40001c71d516b0fb6418291ec3cd01d7c03d03d12160343113ae7b27780fa0a70001c70fb3c31d516b, 0x1290001c75d97381d516b0252693030a74f461d08b12d08b0001c70d21d516b0250492695d973806975b4f461d0485e36546262cf74010e5e92e42eb60a08b6301a316a08b0001c70fb3c31d516b03b2d962c63c1d011e0b40e90ef19c0883cd, 0x490a708b1a416767661a1296536545b52f31732fd1632c117512c2170db0396642bd15f5670390001c71d52c11671a416b0fb21719c0db3cd7c03d03d12160343113ae7b27780392bd15f5670390001c71d56a501d11b12c0001c71d5056010, 0x430001c71d516b02526930303901a2260550fb3c303b5d973875b4f461d0480100de6536545b567661a2f31732fd1632c12d91750db2950880622711866636646262cf74063c1d011e0b408b0001c71d516b0252693035d973806975b4f461d, 0x61d04800d01a2260411e80550433870de08367661a6536545b52f31732fd1632c12d91750db29508806227118666366462608a1f62cf74007063c00d0001c71d516b02503900d01a1e808b0430410250000a704104100004d24a0a7000642043, 0x34926930380505004934e34f1ee0fb01a6a501d0d60396d205d35e3877d40352890140140002fe01401400004d3490782121303156d20f01b432e13c0390001c71d516b0fb19c0b241306142601a0001c71d516b0253492693035d973875b4f4, 0x1a19c4131b942668800d0001c70141d516b34926930380505004934e34f0fb0694f461d6a501d0d66d20fd68708f0ab35e3b02ff20305604b65365439f1161862f318839236f5e812c0d90d81570d22713be10a25a2614b801a0001c71d516b, 0x7380694f42f25e860a5bf2d35e909b2e561d2e62ed65709b00065c1002ec61d09b0005b55ce2ec08b0002032fd20009b4530390004f461d0d212d6266536542cf11618e10e18310a4870250002fe00f00f0001c71d516b02534926930300d014, 0x1c675b1df00d19c2292201e83093cd69f69007666c5d97380694f461d0251a467661a03908b2cc1735ca2d92d766b09b0226542e522308965b13b44f46b1011e620751645102402400066b6765d973861d2f36531632e509b2f965b09b0005d9, 0x7d930e81436a36704c00f0d93920f60f530c3b415902464160a82911011d2eb2b52ec2235e15fa0891a40c21a20d26301832e410a09b5c24892ca1951c20240002f82e956909b0001df07667661a08b1a30392f92cc62d5ca2d70890001c7203, 0x4fe1010004f405864160a82911028b05905900016b0c41d569f04e66c06b6906853db2090403c20a700004d6910890001c700d6a130869f69066c5d97381c606975b4f461d19c1e822930922f38e22020a03416b06a6d21ee15533a80534e334, 0x1df07667661a08b0392cc5ca2d92d766b6711fa26b0a64fe0390001c719c4134262291e83090ee78f3cd0343d00a02361c675b0765d97380694f42090a76d30680c83846d40231260501df05967661a08b0392cc5ca2d92d766b6711fa26b0a6, 0x30922001c0343333d00ee0a078f1011063df3e780104c0c87f30683846d40231260d80503de0391a410a16a12d5ea6302716536546262d91862cf74063c6635e926b0a62672be59102400078f0a05d973806964160a8292c01f62674fd10a000, 0x61d66417563083e0b665406b00016b1d566c06b16f0c469f04e3cd19c3c23d33d205327405300066c06b6903b20113711e801100004d7d30390001c700d24224069f69066c5d97381c606975b4f461d04819c0244133cd0894267861e822908d, 0x6b08d6536541862eb0e15e96262cf06b0001c724266c12d05f08d0000c80a06a138778f61d08b2422405e806b0896630280e115f2910d20ae1a306b0001f62672be4fd08900024224061d5e92cf2d35bf06b2e50e162606b00001601c61a676, 0x10180106b0f13430390001c779d6851bd3db8071d649a1010001c75d97380694f464160a8291102eb2ec05f5e11a30d20b60001c72421e801601c6a138778f23601103966c1460a70531310a00c806b6418290890a60001c723601124224061d, 0x2ec0240001c700d24202403916b22522600d0001c702400d24224069f69066c5d973806975b4f461d2363713b71e80390593876a10406d767661a08b78f2cc0a630f3100b608d6536542f31f21171732fd1632d91050d26262df2cf63c5390fe, 0x5b506b0001c700c79e00b61d15c5d500d4f40485d92d67400062f55c50246546268451a40390002ec12d6726712d12fc6380240004f461d0485d900d5d515c5cd79e2d67400246542ec0f76726712d12fc63800d0005cd61d0e72f21a4672626, 0x5fa2ec12d2e52e31a45c11e50b613b2cc0b600062f66b2f50b60001c700b00c00d61d61c0395c02f56410a66545b32e52fa66303900064161d15c5da5d52eb66316a2e55fc6532cc2f35df1612d006b1c80a600046c06b06b0006446472dd2d1]
private def c_0_6 : List Nat := [0x1081d501d2661672bd20120811d0001c721715f0db1012360bd02812a4dd1010001c70db15f2171672bd2c15671010001c70b600b00c00d03910d4f461d2ec2e565d2f52eb6630e70001c700c5d90397381c606975b00b00d10d4f461d6545e1, 0x2f31c606975b00d4f461d16a5fc08b2cc17312910e5e82cf2ea2eb62665a11d2f12d766a5bd2f71290006532f316a5fc61d08b1731296731872d766a13b1290002e32e063c13b00016a5fc61d2d911d0d26262e42cf63c1290001c716a101242, 0x1c70fb16b1f40f030303900b00c00d19c4133cd4267c01e83d03d12160343113ae7b208104a1b913f0001c70e700b03900c5d973800d0b665310d12913b2f55e92cf6261a41884f461d24210812c1d501a0d116b04901a00018666313b000653, 0xd0b60e765303910d12913b2f518875b0691866112d96596641c616b1f40f013f66c69f2256842260217f313f0001c716b01a1f40f030300c4f40b600b0e765303900d10d1291882c10db5d973813b2f55e92cf62613f22605529506213f000, 0x226722e32f26250b60001c700c5d903973800b00d10d4f461d0b60e765312918813b2f55e92cf6261a401a13f1d52361136902401058023b74133cd3b24262700a01e822922030922f0ee10678f1ff3df8010c82c54ff01a0001c701a00b00c, 0x7ae7cd00c16a8361a32ce5e101a00083661c5ee75f3232ce7385ff1f82d500c00062a5e22ec12d0f75c900b0001c700b61d00c5d94f404800d03910d73801a0157400062f55e90b662612d00600061d1a40b62ec11d6546642f21800b60001c7, 0xc6456462e400610d01512d63b6381445e35df2d901a0001c76456462e40065b97cd65101513363b6382f000c0001c700601a2de62a5e264700b5b97cd65100c0158366306726712ce2e92fc5e162c2e400b0005fb5b47380d22cf5d900b5c9, 0x3842e76d463330203007e2722344d44721b601a0001c716b1d524221524017b27c0c500c00000600b64564600c5fb5b47385d95f25c97ae2d516a1a300b00000b6456462e400600c01a0392ec12d5c90f779e00c0001441ae5df0390001c700b, 0x2362250df0b60001c75b45fb7385d91a464d06465216b17b0bd1d569024221500c3b701a3b201a0001c71d524219c4134262291e830922f5b40ee78f69f0342203cd0a021769008766c5fb7385e51a464d1063df3e780104c0c87f3089068634, 0x760a20dc5405321682b100f00000204d07607600046c07b0760006f60c01bf48344f0760610001c71f419c4134266f67e26e00f23121516e63161e82360f03033d03d121603431169f3ae7b20fb04a1b96e90616ea3706eb7c204a0001c71f4, 0x4d0b00760002fe1790610001c72361f40f03035d92152a65e55de2fd5c919c4133cd4266f61e80e804a7c066c69069f3330731fd2200876840343086881ee33a80534e30e31481436a36712436d01219f23500f0d91f055e3920f606153d, 0x1e90440ca67455766765265183927504400061d2597cd0610001c72361675fb5b47385d91a464d0647cd8362ce6526762fd64a2171f40f00b62261cb04a00f4133cd7c00614262400731fd22034e30e36a12419f48f0cd0ec0764fb5430a200f, 0x20125034b6fa7c90496f929d28e39e19b3491231f10d533033b2941d42c92a235f3930e02413ae7780fa7c201f63459716d2e77c026063358e1fe00f00000204d0782121302ad25628319108f0fd65f0611e08362761dd05a61c1d261a03c017, 0x7b0001c71d516b0831f42260f00100498050cc0760001c71a46a52420561081fe1d501d7c92b516725d20128e57601a0001c75b45fb7381a41a35f05e56762fd64a5d964d0647cd6528362d301a2362a616700f6a52423150296d20fb01d044, 0x7cd8360b00001c71a46765b40222fd64a5ce5fb7385d95c964d1a35f000f8346212db2dc22c5ef62d2d15ca2ee65201a07669069f07b08d05734968c03e00f0001c766c16b0831f40652260f00103331fd22034e30830e36a12410419f17e484, 0x3b1d00ed3493c311e0b403e0001c71a46765b40222fd64a5fb7385d95c964d00f5f12db2ce22c0b02e506403e61001a2dc5ef00f0007385d95c903e07603e0001c77385d95c91a42c882c03e07b03e00069f6905c908d05734968c03e03e000, 0x28e11519b3491231f13c37cb0d533033b2942c90182a224524435f3930e02413ae18c7787c201f16d2605952b905c3a10f90ad55441928207654f0440005d821c0760001c71a40227385d95c92e506460d8346212db03e67222c24230b0fb1d5, 0x5b45fb7385d90c01bf44f07701e4b651402d14a43901e0001c71d516b0b62261cb04a3cd7c005c0001c70065fb0b083465261d5b42cf1a46762fd64a7385d964d6a524200c0fb1d503b01d3150292a61670442012506d234b6fa7c90496f929d, 0x7385d905c69069f08724066c2152172cf16b2a616714f1f40652260f03330731e81fd2203036843086881ee80534e33a30e36a3678147f305012401219f0d939204c1f03e60f53b401e53d0dc02045501e00030e15969f03464a69008724066c, 0x1e2360bd17b00c8023b74133cd3b24260a01e822922030922f0ee03410678f3df3e78010c804c7f306838402c6d430202321e0302721261242341530504d21f018d14b4fc32d0e641749006304702b0be57100f0001c71a46762fd64a5b45fb, 0x2a61676a524202901d26620125059603e00000275202b00000274f01e00000b1a40065fb5b464d7385d900f2ec2d50b083400f0001c70065b45fb7385d900b1a464d6760222fd64a00f03e61d7cd6520b08342ce04421721505c66c69069f087, 0x1c700f00b1a400674c0045b97cd6526510b00151e074e01e75002b75375175675803f2f50445fc83482c6216122dc2e960e03f0001a42d503e5ce6726716642fc2e72a10440001c75c903e16b17b1d524221515003e0001c75c92362bd170, 0xd41fe1d501d2a616720125057205c0001c72fb21721505c66c69069f09207d0472361f40b60650f03330731fd2261e83036846881ee33a30e36a03436d1e40121f745605c0001c70bd17b00c41c8020774134262296d10470005fc6122e5044, 0x5e22de03f00b1a45c90387247253d93dc72a5e52f504406403e65566405c60e6032e705c0001c700f0065e22de03f5c90387247253d93dc72a5e52f500b1a404403e6641bc08b2cc5d50150226726714582fc5f12a16382dc5f005c6a5242108, 0x246555fc2cc5df5e62e72ee66467111d0240001c700b1a403f08b00f0065e22de05c79e75b0691c610d01562b2f50442cc0632a16385ca07b5fa0222ec11d6642fb1805e81a72e463905c0004582f75e807b0002d72d96710630001c700f006, 0x6712db2fc6215e85ca09e0642e32e064b6272e70220005c91a407d5fc2e530b2fb61165c2db0b40001c72d11a406403e2cc6556645df2e707d0005c91a42e503e5fc06300005c00b1a403f08b00f0065d90482d673874062b5d52f52d15c5638, 0x8342db5d100f0001c700600b1a400f03f08b05c0241bc0222a109e0152d65d50b42d16206215e62dc00b0001c75d51a40641902cc5e60b40006726712fc09e0001c700b03f0240631a41bc05c08b00f0060e92f50b46645d52fb01573802265c, 0x3919003f0003230ce40d5ea5e32e50240001c700b3230ce4f464e00606300f0155d561c0740225d10e92f566407d6122fb2db61100f0004f43230ce0635d561c0740b42d15d12a15e62d86211e514d0220001c73230ce4f45fb64d14d064621, 0x4133cd3b242627026b2292206d10c40ee1061fa1ff3df8012c22c55080b20001c72fb3230ce40d16b0831f42261cb0f001004a4133cd3031ee8054267c016605066c69069f33330e36a0b20920716880121f71dc4420b20006456472de05c000, 0x59922e1ce1280c15021c90b600004d0b60b600014c20c4de0b60001c71d52b51435737c928e0b40001c700b3230ce40d00600f03f2e55b45d50740242cc5da05c2d05e60e92f566461c4f464e2232150b21d523611369024018a17b0948023b7, 0x2f56376642de2e75ef14d6040b26a52421080fb1d509a01d16b2b52a625d2503150b408427c34b6fa7c904911519b3491237261220d50b633b1541c15990c125f0840001c70244f46a527c34b2421d52a616b01d3230ce40d59514722a1b70b6, 0x4d3820b60001c74f42a616b3230ce40d08324210831501d25d2500b205527c1430b400064e1d003b0fb3493c311e0b20b20006420b20b200000a40f0b20001c700b00f0243230ce4f440d0065d55da5b40742cc03f2e505c2d05e65df0e9, 0x3023143678146887f30d93921d43e60f60f52782963913b40b61bf0be15422e55c1a95275281e60100001c756019621015e55c5825341600a21c512b4c60be0001c716b1f46f64f42152a63230ce40d0b62871c55800e453f22e56053415e0b6, 0x2232150948023b74133cd3b24260a026b2292206d10c40ee1061fa78f3df8010c82c24fe00f0001c73230ce40d64d2e56764f464e16b2b52a60b46a52261cb2232151f404a4133cd0f00100a026b4267c030380534f34e1fd6f669f33306a050, 0x606a5d55b42d005c0840000d22cf2e464606a00024066c0101a26bd2150651cc17b05e27c39c4c506500000a5d00450001c768613a69b1f43443c20450100001c700b3230ce4f464e00600f02408401564d0101d523611369024024218a17b, 0x1c701000f1a400b40d16a6304f46bd3230ce64e00666c09965514413362a0c95d12f10450650840395df0152b72d95fb64a22b62c2db2f70540150001c724001005469f66c1a26bd2151e86d133809d07722046f8141fd17b05e41f054000, 0xce00f1a46bd0156a52421d501d16b2a60c20290f82500a80490b25d55da5b405c2d00392b525d59900b0001c700b4f400f6bd3230ce01001516f1d516b0da3030546d66bb19c22603d0550150001c71d516b01016f1e81e73383cd04a7c0054, 0xf2e52ec12d6626636735c12d109c00f00000b5c00065b42f564165500f1a416a1336626632ea00f00020d00665500b5c05b42f564111f5b961c5d55fc03f1902cc5df5e62f30e95b311d2fa6732ee63c2de2e363100f0001c700600b3234f4, 0x2e45755df0d40840001c71a42421d501d6a516b0291ec0654f412d7cd1e00650001c71a42421d501d6a516b0291ec16a5ea0a80c22507ae2a63230ce2b525d59906500000f0065c910d5d95fb73801500000b0065d561c5b45b911f5c02f5641, 0x6510ab34b6fa7c90496f929d11519b3491237cb0d53302942a23ae1a131933101f0a50f333535f3931ba16c38101316d08405c0d15d55da0392d008400000204d0a865f2121cb26e0781300c21915fb5b462a64a0d22bf7382cf29c5d96462a6, 0x65501d0a510b12635f7e933033b08101835a1073693ae0e018e31148704f0ad0a84dc46821d0a800004d0020a80a800046c0a80a800065f2122284dc0a80002457b604f04f0001c76a52421d516b3150296d201d1ec0fb0061a416a5ea065144, 0x2421d516b0293150fb0a806633133c00379006c7c20ab35f0362c97cc03600004d0360360001c71d516b0fb0817f13680ab0001c76a500608403f64d3490d168669b1d22420fb7cb1d516b3150296d212362a2de6462e362603b0c905c13309a, 0x64605c1336553156d20fb3491237cb0d129503682636c39e7c80b824557c0b77e935e21435f3350811840183ae36836004f18e6f906639306c0f63be39228f2864f50360001717c27c015a3c606c0001c76a500608403f64d3490d168669b1d2, 0x16b01d0293156d205d00b01b0845fc5b500614462a03f06a5df2b72d564d0fb7cb08104f3ae3870ca7ff2ff29e0b900e01833b01800004d2e104f0001c76a52421d516b02900b01b01d0845fc5b500614462a03f06a5df2b726a2c12d964d2de, 0x4b34f04b0001c72426a51d516b3150296d28052ff05001468713d2037e534e1ee01d05d0550fb10b1160d635e3b018404b48739f04f18912b39205c0d84f904b00046c05c05c0001d20d30cf1cf2994aa05c00004d31c04f0001c76a52421d5, 0x2e32b75cc2f101804b65a5be1350360ef0550180001bc17575b04b0001c700665513362a0c908464d2de6462e35cc2f103f06a5fc24200b01b1445df2d96385b52b76266a51d516b3150296d201d5cb03607f05505d2950181ee19d04b018000, 0x2a22f328d18c1ac1a14e404b0001c701800608464d6a52421d516b02931501d00b0ed0554f40fd11b65d6730172f561c19066266309c0360001c70845fc5b500664d6552421d501d6a516b0291ec31500b01b14413362a03f0c92de06a6465df, 0x180001c703668669b01800608464d6a52421d516b02901d00b0c60fd4f411b65d0172f561c19066266309c05c0001c76a52421d516b3150296d21233490845fc5b500664d6550fb34b6fa7c90d16f929d1150d55d561c1903302cc27a2945df, 0x1c76a52421d516b02900b00674c5b97cd0b074d0171e02d58345e25fb0c912c04903604b0000d13490360001c708424200b0065fc01874c5b97cd74d0171e02d50180001c76a52421d516b02901d00b01803668669b04b0c605c4f467311b, 0x4f40362395ea2502a627c04903600025d1430490001c700b24201701804b2ec66f2f06702f44f40846a51d516b3150296d201d0fb00634b6fa7c90496f929729d11519b3491230360fc0d567664a33033b2fd29b2942c92a20e019819e4fa036, 0x6032f003c0006630e91a42ec08b65d67366b2a12fa2fc66a0360001c700b0066a52421d501d16b0291ec08401804b2e50365d561c5b407411f5c02f512d2ec6626632d167309c0180001c70182421d501d6a516b0291ec04b2e508400b0172ec, 0x278010c82c504b05c0270000a027059305c00032806004b0001c701016f1e833822069f6d10342dc16b0733336841fd80534e68836d30e36a10311c13d17e1954810490001c76631a400f00b0060364f42f467066f0645d183482c7842d703c, 0xf01801016f0db2d52f083482c65662c5fb1e50271d505416b2c16d63036bb19c2260552950620270001c70182400272251050270001c769f66c0180db21700f01016f1cc1e86d133803407e19c2203d03cd0492360c40ee0bd12a1064223df, 0x2ec4f42f40645d183461204b00000f00b0065fb7385d904974c0b074d8342d50490001c71a42ec0ba0645d183404900000b65d66b2f503c00000b0060e903c6526510276735c12ee2a10270001c703c0067cd1e074c74d0b06516636620e91a4, 0x1a402703c74c00465265174d1012e96735ce2ee2a10270000271a400f00b2e540d10d2ec66b03c0001c71a400f00b00602703c0492f566404b2fb05c2ec4f42f40645d16126112ce0270006526512e705c0001c71a402703c00b0066592f0651, 0x7ae0c92f45d104900001500f01801000b0060270d203c12d2e54f40492f466f0245d12f02d90856035df5f87382df06d1da0990da3206d802700067066f63f2fc0c95d104900000b00674c7cd0b074d1e02680c92d55e283403c00001800b006, 0x2910ae06600000602765501500f00b7385d906016a06364d13362a0c92cf6462e35cc2f42f11bc67306000000f7385d900b0491a404b62f65d1bc2f45d12ce0600600002cf2d35f106000000602764d1352f564c6632fa04b00002700b00662a, 0x6462e35cc2f16732f401516a01801016f1d511369069f06608468505b06600004d05b05b0001c71d569023600f01801016f1cc3b706c6d12203b23cd0c40ee8010a027078f1ff2c50c84ff08400004d39406c0001c70152360281d524001815f, 0x1330d20c906a6462e35cc2f42f167306616b08822619c04a09c3cd1cc7c01fd07322030230e36a80534e10b1a118318e11648606600000379009c0001c701801016f16b3030152250550880880001c700b0060276551330605e20c95fb00f2cf, 0x66075e265500f75b0692cc2d92a15ca07b2fb64c5e82f12d35cc07b00000602706060765501500f00b16a5b50660634f475b0691c611d2cc6732d72a15ca07b64c66a2f10660001c701516a00f0060605e22cf5fb02765501801016f00b144, 0x24010508468505b07b0001c716b06222602104a0037900880001c716b01016f1cc22605469f0216847f30210001c701016f16b3032c10db22505529506206200006600b04b65d6640275b500606060765507b1bc66f2b72ee60307b0000275b5, 0x6a104010b03219c3db39334680704c0bc1160f53131d91be1ad3644861830840001c71d569f69001801016f08405b68505b0001c706600b04b65d6640275b50060606075fb00f01801016f07b6701bc75b0691c62d92a10881d523611369069f, 0x1c72361d505b01124069f69000f01801016f3c219c3876a133803778f1ff0323d20a027008880113130f2ba03200000f2c50c84ff0880001c71d569f69023600f2cf64606a0d200602713314465501801016f79d0a76856d130930f3101bd209, 0x34e0143b80e33130bb03a1bb6f97de03703156c3b50f503100004d2460370001c706600b04b65d01807b0494f40db0060605fb5e200f01016f1d523611369f24012a05b2950110840324133cd2094260a02706d36d11b30880c40ee78f032000, 0x1441330490c906a6032ea4f45bf2d90db2f162c03216b2c130303166c0036d509c0fb05404a3873380412260371461ee31713c0030006422770370001c716b00f1c606902701801016f00b0212250fb05409a3876d66ad6dd6d70936bb7bf34f, 0x6a0276070666301446032d962c5fb2cf6322f56640491c606901816b03166c22502100f0001c701801016f16b3030660031a40494f40150546d66bb19c2260550de0310001c70660060270606075fb5e265500f01801016f00b04b66465d07b, 0x66308900b0000036755576742cb2dc5ca82c2ee2d92d865b65c2f900600000600b02700374c7cd03c74d1e01a45fc03e2d504b65d0030001c70150180060605fb0660031a40494f400f1d523666c24005805b0030001c70060605e200f0031a4, 0x770475e144f09f1bf1df4c25f002000f0000037cd1e05b90c878f0a06516755e24582cf5e100b03e5fc82c2e92dc60e2fa08963100f0005b90c878f0a000b66266408900b0000035b96526510b07cd6754585e10060c878f0a067405c2f960e, 0x6132cc0150001c70032360bd1d524221755766c01016f1cc1e83b72206d10ee0c41063df80169f0346903e704c7f30683846d43021d90300231260501b821e02c27215306c3cd3b22405b97cd6526510b01e00871f000f7388342ce61321517b, 0x1d566c2420101cc16f3b72206d10ee0c41063df80106c3cd6902363b200f12e1405d55da61c74e83601e75002b75375101813e7562ed7575c02e61002eb75903e1016316225d42e32ca2d15f300f0000035d567561501503e3dd018000557615, 0xb02cf5e15e22ce00f00000302064674c74d00461d12e1405d561c74e83601e75002b7537510272d55ce25363e6730155c01871a80f45e81ed02c0000206466157562ed7575c07592e602700067509f2e36470200001c700367574c74d00461d, 0x6c3cd6902363b255700f02c12e5d55d701514213e00f00000374c74d5b97cd0b05fb0a078f0c81e08342d566766b26b1fa2c24fe02c0001c70031d566c2420101cc16f3b72206d10ee0c41063df80106c3cd6902363b200f02064602c5b97cd, 0x1aa6032e014d2db61402c0000a078f0c84fe02c0001c71d566c2420101cc16f3b72206d10ee0c41063df80106c3cd6902363b274c61d00474d00f1a416a7ae1e01407cd00f0001c700361d1d566c2420101cc16f3b72206d10ee0c41063df801, 0x2fb0921f745103a0000c810a0370004f45d91a45d55da61c5b479e1de2a72510312d00392ec12d0f76735c50bf0320006456472571e32ae5000310000031a424201066c5c96bd16a0997ae14462a64e0c95d12f426b1fa2c202c03920d1ae173, 0x6266536542cf13b5e90890320000c812e78f0a01a44f403716a12d6266536542cf13b5e908903200002c5d903203773803a5e22cf02c0001a46456462e44f469f69066c16a12d5ea6301446320395df0a078f0c80691c60772d90891df62c664, 0x2510312d004912d1ae6536545df2f30310006415c52be2671f65020490001a45c97ae16a03c0000030b314d5f703a0001a424201066c03261c79e5c96bd16a0997ae0b311f5d16542f20320001a424201066c0a078f12e0c80325c96bd16a099, 0x572e50206362fa2f96640320000030315d515c03a01513e1de2a72516490492ec12d2e56672d65c00362be2671f650203100000312e7385f703100002c03102c00003203103100000303112e7385f70310001a45d55da03a03c5d91401de2a7, 0x7432e674172d73f72c09872b0aa3dc73a3d90b17257377240ea0380490001c70035c91d52426902363b73b206c3cd01016f66c1cc6d10c40ee2201063df8011e869f3e704c7f30683840346d40231260500d83de3021d90301b800f02c675674, 0x2426902363b73b206c3cd01016f66c1cc6d10c40ee2201063df80100f1e869f3e704c7f30683840346d40231260500d83de3021d90301b802c0315575d515c79e0151425c90387247250326495fc0b32d53d96673dc2ed72a5c004904b000002, 0x7f30683840346d40231260500d83de3021d90301b800f02c03104b12e05c5c90370310000036490c878f0a02e505b76e0895e92cf00876d76b2c42bc2b82aa0260803232ec65d26b1fa2c24fe05c0000036756746626632f905b0001c70031d5, 0x4f479e1de2a72512ec6672d605c5c00600002be2671f650205c00000355769f69066c6555fc1732f30871f043f04b0005c903761c5b45c50d70370001c71d52426902363b73b206c3cd01016f66c1cc6d10c40ee2201063df8011e869f3e704c, 0x63609f0600001c71d52426902363b73b206c3cd01016f66c1cc6d10c40ee2201063df8013e71e869f03404c7f30683846d40230d83de1260503021d90301b800f02c0310375d55da61c5b40741dc07204b2e505b0600320320000035d5074015, 0x1b800f02c67555767405b0896642f90602170bd0660576555fc64d21517b06e5b51732e700607e04761360e7380060000036642e76756742f96335e62e30065e80060005fc2422175c704b06e06f41c06e0005d90697385e84580660000030d2, 0x370320062e56555b55fc1731442f30630470060005d90697385e14580470001c70031d566c2420101cc16f3b72206d10ee0c41063df8010320c878f06c3cd6902363b20a00311e869f3e704c7f30683840346d40231260500d83de3021d9030, 0x1c71d524201016f3870ee6d10230001c71d524201016f6a10c46d100f0001c70031d524201016f69f69066c2363b706c1cc3b22203cd1e86d10c40ee0341063df3e780104c7f30683846d43020230301d91260d80503de1b800f02c557675031, 0x940310000030d209f6462cf6155f67380300001c70035570061d52422402366495b55fc17302c0d214409f04264610e2cf02c0001c70035575b55fc1736496750061d524224023600c4f475b1c61052cc6675ca2d76732ed6550472f302c000, 0x49e00b0001c70061d566c02c24203105f61d2402360040e105b74c74d1050611e000c8368346122e601101016f69f0c40ee0530a704e00b13100b0001c700302c0061d52422402360d209f6462cf10e5c903021517b27c02f7ae3230ce18a223, 0x74d1055ea02815f2910ae02c0001c70061d524266c05f2ec02402c0001c70036750061d524201016f24066c23602c03105f74c00474d0e11056670611e083600c83482c1e578461a65c2da67300b6d130f3103876a16d71250fe12178f1fa202, 0x8d5bf61d5b98362591870e10206465f50371ed02c00000274c61d5b95fe74e2e674f7597507577527517530370000031c75fc61500b61c0061d524266c6672d679e5c903108d05f0240320008362530310001c70061d524224023602c74c004, 0x61d52422402360e102f6675ce0311732e51446492ed02f0001c70061d524224023602815f2910ae4f421517b27c02f02f00000361c6755c90d702e00d5b40320001c700300b61c6750061d52422402366155fc02c6670325c05cd11f0d72fa, 0x6652d61422fa02063605f00000364903f2e605f0001c70061d524224023610500c00a05700000a05700a00020674605700000200a00a00000a74700a0001c700300b5d56753dd01502c0062366676302d600c79e0500001c700302c00b61c557, 0x61d524224023661d5b98362591870e10200425e85fe1ed03a0000031c702c00b5d56755576740061d524023605f5c502f3dd0506640572f96360205b414207c00d03a2d502f00000302c00b5d567555703202f05b3dd01517305005705f2f0, 0x1fc53704e0001c70061d524201016f66c2366d71e86d13850a70f60490001c71de2361d500601124201016f69f66c0530a704e25113105c2a70420000036495cd61c5c00d711f03f02004964603f0001c700300b61c5cd6755c02fa5bf0d702c, 0x20204e3ee0402a70f12be8054a520352b0682097d919c1d63380400001c70061d524201016f69f69023679d0a76856d13092091bd04019c80733e4a50400000031c70492fc6755576741d524201016f69f6902360f61b079d6854a32c72c3203, 0x30f3100111250eb0af10c0cb5424c74180401850793f800c0000020e20400001c700b5c02361d500601124201016f0403100530a72672518012a72be5020110000031c700b61c5cd6755c02fa5bf2da5570061d524201016f69f690125049104, 0x2063602815f2910ae00b0000031c700b61c5cd6755c02fa5bf0d711f02c5d55576740061d524201016f24069f69066c2366675ce6730151732cc2fc03a08d03f2170bd21f2d10e12a100c63c05b13579e2e31271f61de5e10872e72da5e7042, 0x230006735c05cd1a80110001c71d524000600b39c23605e2421a20db12a2954cb00f0001c71d524000600b39c23605e2421a26bd21517b27c4c500c00000f02302f00b00b0001c700300b61c6750061d52422402365c05cd11f0d72fa00c105, 0x61e61f06905960a5fb75c5fa0281446552ea1c22ca5b15c22f80060001c700b0061d524223624000c4f405800439c05e1a213928b0280001c700b1a40061d52422402364f405800f67363026863f0c301175b1c606a2d762c2f82fb5ca1c22ca, 0x19c0410040435c503222328b2b500f02300004d00f00f00046c35700f00038761d1ef45d00c79e78f03b22200c0005d93871de1f900c00c00064244d00c0000061c716b00b0001c71d523624024200600b1a400c4f402305800f0046300f779e, 0x61c0c300c00000b0030061c72250540106d66bb19c04100c0234f40485d90de5576492325b55fc0287422ed02c03f5c00192e605b02c00075b1c62cc5ca2d92d767302c0007417400280000061c702308302300000b0061c70102250546d66bb, 0x30061c700c5c902c08361d74c74d03c0e861574e01e75002b7537517562ed61c5c05cd83602710001902700000b1c70060102250546d66bb19c14803d5fc74c0e874d02c00000b1c70102250546d66bb19c04100c02302c6410435c5110, 0x30102250546d66bb19c0413875c90277705b97cd14903c0e867514f82c0304580620195e166705b78461265c1f608a2da07067302700004d37e02700000b0061c70102250546d66bb19c04138700c5c902c08361d1ef45d02778f03b22200c, 0x6bb19c0413870fb16f1961a255767508b6492325fc64d1730282f314474204721f16706279e19002e1de1f92d61120195c067305b2ee1f608a63c2e35e103a4040eb0cb54203b00010410234f03a0007cd1e002f00002702c02c00000b0061c7, 0x2d60196735c005b2ee1f608a2fa63c2e35e803a4040eb0af5420cb03d00000b1c70064f40102250546d66bb19c0411a40c20de62a0400430c979e0c30f701104000004d40004000000b0030061c700c02c02f0236554f40485d90102250546d6, 0x22328b2b50435c503200f00f0000061c703d74c0047cd74d0de1e00e85fc03d00000b0030061c76550102250546d66bb19c0413870fb16f03d5d94f40480405576756492325b55fc64d0281737421442f321721f16706204779e19002e1de1f9, 0x5d94f402f04802365503b00f39c0a255767508b6492325fc64d1730282f314474204721716706279e19002e1de1f92d60191cd5c067305b2ee1f608a63c2e35e103a4040eb0af54200c00000b0061c70102250546d66bb19c04103d02702f083, 0x3150147cb01638777d0351d22811ba36a36828935e0140000fb1021f91de0910160001c700600b00c3150296d224201d0fb1d23870160ca01c00e26905d01413c7b63ae2a200f00000b0030061c701022516f0fb0543876d66bb19c04100c02c, 0x17c0e501900000b1c70067cc00c2420fb0293150c736e00e2c900e00000600b1c700c02924201d0fd05b0147cc3156d238777d1d220330501634980507f01600000b2421f90fb7cb1021ba28135e36a36817f0e50160001c700b00c2420fb029, 0xb00c02924201d0fd05b0142f36752e35e108a2fa1f955767408f3156d20fb7cb00e35f01901c3693ae1961122441a017f43483907a47400e00000300b2420fb10211a7cb08a1f96750193693ae1a017f3113f62331854df01c0000fb1021f9, 0x5b1730282f314474204712c21f1675d579e1902cc1f92d65c067308a2ee63c2e35e10147cc01600e3491ee7d607f05d17c19303a80534f3f60d61250eb0af0cb35e3b041441e54204f07a1a601c1a940200e00004d0020a901c0000060031c7, 0xb0061c700f00c02924201d08f00e06508e4f402f05600e00000b0030061c700c24201d02900e0f85575b55fc17314421f16720105a00e0000030061c700b65500c02924201d08f0fd3156d20fb5d94f402f23c04855767508b2325fc64d, 0x5b2e601666765d2ed01600000b0030061c700c02924201d0fd4f423c67567400e0146491b22f95d900f08f12c22406030a01600000b0030061c700e00f00c02924201d08f0fd08e5d94f423c67467505661d1e01b20612f912c22406030a014, 0x2c400f01400076900f00f00000376b00776d76e00f00000b00c24001016f05530300e0000031c700600b00c24202901d0fd00f00e0140160f82766497ae01c00c00000b1c70ff03301c00000b1c700600301400e00c02924201d0fd4f423c649, 0x2ec01c0230000816753c30a166711e19711801c0001c700b00e00c2400fb3150553497c939e6fa0951230d533002934b6f977b2942a21a13310a535f3ae79e2d60195c001600000b1c700600e02900c24001d1ec32301c0ce0800262aa2b82bc, 0xb1c70060035f761d01400e02900c24001d1ec00772a0083dc3d972572403800d0160231a412d6260070000061c700b00361d00c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17401d1ec6492e5, 0x16720101a2a35763a11c450412b08c4be4e421907684584455c6732ef23e2a45680080000080480167400270001c700b00c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f1740fa7382cf5e9008000, 0x1c70075f761d01400c2406fa7c900e0953150551230d539e3300fb34902934b6f977b2942a23191a101f3310a53937c233568669b3ae35f0f37cb1ba38101316d17424501d1ec0085d561c15c27a24e02703c1bc55764964828e2b512d25d56e, 0x33002934b6f977b2942a21a13310a535f3ae01d1ec61d5f700700800973273172f72c72b3dc3d972572403800d01375b0691c602327e17d1a416a1385ea27163062c2d90070000030095f761d79e2d65c00a66542e512d03601300000b003006, 0x20863c5ce2d100900000b0031c701400c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17400714e03c1bc06366701b2ed0080000061c700b00301400e00c2400fb3150553497c939e6fa0951230d5, 0x600c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17400714e01401d1ec03c05b00874c74e01e75002b7537512662bd6750d061c5d57567572ed7595c05cd2fa6315bf09f0202e363d1672012fc]
private def c_0_7 : List Nat := [0x6672d56155fc1652f06225f82ca0070001c700b00301400c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17400714e03c18b0d005b0080860096150182d500d00800007801b25300d00000b0031c7, 0x8346127840fa6630090000030075b91bc2ec0480160272327420080001c700b00300c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17401400745d0d011418b14e5d55da03c5570082e65c02ed665, 0x4404665500800004d74c74d1db61d0782121301ec0810b57cd8360020d27ae0c916a5e209f2ce5e100200004d0020813c374c74d0782121301ec1912562ad0092bd26620801766711e19711800200008167561d0b57cd83674c74d1db01c2d5, 0x3ae1a13310a535f1743c301719711e1180090000030085d96152d50080000061c700b00367555700700c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17401d1ec0080fa7385fb4580021bc08b2ec, 0xe3150553497c939e6fa0951230d533002934b6f977b2942a21a13310076670095b41325ce5d50150a535f3ae19711e2d61d048f5e20521191093fa00d00000b1c700c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a2, 0x1c700b00300700e00c2400fb3150553497c939e6fa0951230d533002934b6f977b2942a21a13310a535f3ae01d1ec0086675ce0095d55b90150160387247253d93dc72a00d5c008a11a0191935e21191091823f90080000031c700b00c2400fb, 0x1300064e11f11e00d0000061c700b00700e00c2400fb3150553497c939e6fa0951230d533002934b6f977b2942a21a13310a535f3ae01d1ec0081a406516a03c5e31446305d902f0276456462e40395df0691c627e2d917d13862c008000006, 0x4f401814d0070223230ce0636753dd5d500e02900c24001d1ec07d04401600000b1c700600376e00e02900c24001d1ec0083230ce0800262aa2b82bc2c401300731505502464564609f2e406516a0391446300b25df66f2d901400000f76a76c, 0x3302942a23ae1a13310a535f1740b20fa2f466462e2f90140001c700b00864e00e00c2400fb3150553497c939e6fa0951230d533002934b6f977b2942a21a13310a535f3ae11f00d1971d001608a11a1933fc00d00000b1c70060030080141a4, 0xfb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17400800d0b20fa0142f462f5d12d30080001c700b0030141a46756740083230ce4f406300c2400fb00e3150553497c909502934b6f977b39e6fa1230d5, 0x1a405b06311d00a00200000b1c700600300800700e02900c24001d1ec5e57384586751a416a63201400000b00300800c24000e31505573800500900d0b22f466f5d18342d961360c06d5572f80050000035d903c6152d500d0001c700b00c240, 0x2a23ae1a13310a535f17401d1ec55705b0742e56555fc1732f318c28d4e40020000061c700b00800700c2400fb00e3150553497c909502934b6f977b39e6fa1230d53302942a23ae1a13310a535f17401d1ec0055e25fb2cf00262b014009646, 0x200500b2260070000021c76a500500000b0061c700c24000e02901d1ec0070080021a406516a1336556636622ea0020000061c700b00300c2406fa0025da7c95d52790075b961c0080fb00e31505534909502934b6f977b39e1230d5330294, 0x1000516f01a0000180100081c768801900000842600800000841300800000e00601033301800000501001000001401607101700000e69001600000e69f01400000900c7c000e00000700500b04a00c0000083cd00900000700519c008000, 0x6626636305b90272ec02900a02b00002801009902900000e66c0280006551332ea0270000051a20240000061c70c202300001901f1dc02200001c01e33401f00001d01a80501e00000e00601007301d00001401b00703401c00001a00b30301b, 0x16a6630e95ea02b0012cc5e62d064702c6281aa1866545b302e2e302b0000060021c700b1d102e0001a464116a5ea5d502b0012cc0e963061c00a74c61d83674d1002d55c05fd2ed2f065602c0001a45ea6302ec02900a00a0001a464116a5ea, 0x360380d903b00003400e30203800000800501a1c700700e22003600003400200b36703500000800b00e0101fd03400000c0092670330001ae20d5da5d58421865df6282d002e0006545b302e6292e62e363702c0000230241a461c5da5d5641, 0x5e31ae02b02302461c5da5d502c02e5bf2f21645c02d500d2e603304079e6266530410422f35df2d006b04304458602c00000900c25704400003503d28404300003503d27d04200000900c25104100003503d29204000003b0023e603d000035, 0x4705004805200801901201200001d0061c71ee05200004f01d01a33a0500000080051e804f00003803610b04e00001401b09d04a00004704818e04900003400b36a04800003400e30e04700002e03611604600001d01a34e02e0001a4630, 0x20d5da5d502201761c02c65562a1441330390460491732d01aa04a2e064563504e0530270540550c30564250570580590270000120284420590000160820580000081c905700005212f05600000883105500000b01a487054000028012448053, 0x560000141c701a00668405500004a0380360f605300003903b39204a00003600e03481403900003d03528c02c0000271a461c5c940d0040c379e2ec0f701101100002b1a461c20d1ae5e302716a5c95c50c36081102f81441730270001a45e3, 0x3500c20e05d00005605301f00705201901803400e05705a00605c01b0081c70021520530000080106f605c00005605a0553a105a00005801000e23505a00003400e31405800004a02e0360f50570000550050077f300700005301e01f05530c, 0x4804719f04300002e03612403200000367402b0000015c503202700000367501100061c5d51a402b02701116a6305ea00a74c61d5b983674d02c0012e62d500d2cc5c063779e5fd0410422f22f05cc0532e364604304405d00100000903d, 0x5e05f14206206506606806b0650000600564d806b00005800c21106800005217a06600001c01e4bd06500001e06048e0620000470481a106000003803612105f00000900c26b05e00000521505d000003015015000003665053000003557044, 0x6b0000052170680000061c71670660000010113dd0446305ea1732f00654f40662ec0040650000010446300113dd5ea1732f00535d501505b4f479e12d2d661d5b95c02e60660000010440535d52cc01502b01103204361c2d505d11f5d114d, 0x812b07200000e01d03602e03407501d0001c706406400000102b01103204304461c4f479e2ec06e2d65cd6732fa5bf2fc06f07006207100004804719a07000003602e12006f00000366706e0001c70062b506d00000522306c00061d5b92e6, 0x61105900000101102b2f95da5d502201761c06b07105905900001f0191f707100001601409206b0000650660685d50010113dd01505b02702b04306b06c06d07106401d18507207307406400001000804f01a0a407400000b01a010134073000, 0x5700004c05739104c00004c0573b407700000701601404c04c00001202844607600001e01c4ba07500001401b0970710000050db06b00000c00925e06500003603811706400000101102b61c5d53dd0652d106466422c2f90595e662c2cc2d8, 0x5f80752d82d90205f50790000030200200000051010750000270592e55b961c83606461d06574c74d00102b0110320430445da5d50220170312ed2f206b0532f007107507605702d07842403100000813607800007701602d02d00007704c210, 0x7a07b02b01103204307c06b07500d07d0202e96465e85f807f2dc04903703700001e06048b07f00005505656a07d0000061c72c107c00000515f07b0001c70062bd07a00061c0270592e55b98360315c02eb5bf5cd74c74d0010442fc2ef673, 0x6200002b01103204304406f07006205900001201f01900e04b04b00000364903700002700102b01103204304461c0592e55b98360315c02eb5bf07903767306f0700620310000010440790530270592e55b961c8360315c02eb5cd06474c74d, 0x61c20d04b0b30155fc2cc04417302702b0110320430532ed5c05cd2e62fa05b5bf0596730752d502003f79e09006203a2f306f5fe07002000004704817e07000006001e48306f00003801a03a03a00046c0620620005da5d55e85e18438420dd, 0x2201761c04b0b35fc2d579e04204102007102c0652cc04417302b0110320432ef03f2db03a01806f07806203401800000e03442c03400005217206200000e01844701800002703b58903f0000770470481590270000010310375da5d5022017, 0x4b02001806e2ed5c05cd6732fa2fc5bf0010000200010310375da5d502201761c20d04b0650b306b0710181eb07603483603a03f04101800001202750a04100007704c20403f0000081ea03a0000280394660340005d500103120d0150375da, 0x2b66b03122c2fa06366403400000309603100000175b1c62d702700001801705e02002202200002703b58302200003503d29602000000101801800003503d27801800000101701700000c0090a00170005d55da61c01702200101103103720d, 0x1e01c4b300c00003d00c03500906700900001f0191fb03f0000360380fe03400000109e5d15bf0226730340270b083603c0612eb04403103a03b5fc82c7382d760e5f82e902200000361503b00000500617003a0000015bf5cc5d167302703c, 0x96516522ee00900000101801761d01102b03204303406502c00905702d00c00900005205805a03802a00c00000101761d02c06501102b03204403400900c4ac01c2d403529f03d00900002e11103d00001a04f4ab03500005c0081f501c000, 0x3f00001801701102b05b65c2f966403304058003d0000010090221a40d20c963063e2d216a5c91c275b0691c60270f70215d35f65c22cc02a0000060020280050210210000222686731a402701166b00906365c65d2fa00900067303f2681a4, 0x5702d00c00c00000109e00902005e02203402b04401104303203d04106302704262e2f95be2d404b01e01e00001e06047a01e00004804717704b0000015d973806901102b03f45862d2ed2f903760a2e50420000010d263e03f04100000309f, 0x2a00005a05102700005205013702200004a04716901e00000b01a48f00c00000109e02203400905e02002a02b01103d04101e61d00c2ed1e065165203a2ee82c83445862e5e12f92cd5be00900001801761d01102b0320437cd06406502c4ac, 0x94f475b2d95e35ea2ec16a00401c00001701809e0092fc67305e02005f00c1a463016a5c96410f782903304058000900001801700102b01104303200c01e02257003502702a01c58202d02c00c00004807704c0380580a302c00005a05215b, 0x3f2d964601c5f82cf7382f05e96166292fa2ef62e02200000361301c0000010091a40d201c5c903c6bd16a3232d90ce0800290262aa2b82bc2c400f01e64e2ed2f45d10c90853061000e96295e62e400f00000162a14406a5df01e0000011a4, 0x1001f01000004d0ac01f00001202845401200003902847101900001901f1f001600001401608701400064e01102b1b22ed2f92f462e02c0005e230602a00001401b07e01b00005605555f0290001c70062a602700000100f0110440090d2030, 0x5fc82c7382f05b15f82ca2d72dc0451e507500800000102206606800f02b0110320440092d902705d03e2d501c5f802905b32364e7382f001b0ce61603702a2e302c6552f301401601901201000801f00800001a04f4aa01f000008145008000, 0x2d12e95f817300f82c2ca2dc0211c22e565129f2ed63c2e35e106404907f00f00000364800f00000800104405303104105e02005f00c00900000100900f0110220085d94f475b0697382d91e561a07575c00800000102200f0440095c900803b, 0x4f440d00f02b01104306806601001d1850720730740100001c700e2c801000000376e00300000f01000f00001032340d0ce2e50100000012ec0040750d203003f2d564610e2cf01000000100802b0110320430445ca0535ce0157381420092a1, 0x102b01103204302f7cd2d55e182c07001201301200001a00b48401300003602e10301200000805b04405302a01102b4582e31b22ed2e623b01000000100f05b00332340d0ce0800262aa2b82bc2c40130100d264603f0030003230ce06d06c, 0xc0030000010080035ce0445ca0157381420092d100f01167363c65d0592e32fa62e00d00000800100300f04405300d2ec73861d0100122ed0130030000010032ec61d00d73800f05b1b22e60136122d501300000e0070060021c7238013000, 0x4905400d00004704818300d0000090010d200c0000031a40090000010080440535ca0030375fc5b52cc75b00c00901e2d52ed66f0030000080010035fc5b50445ca2cc75b05d02706806616102900c00000804405300f00300d05e02003d05f, 0x16a1b200b00004702e00b03601a04802500b0000030090180175c903c16a64e0e963705e0200330405800070000030010090082cf0c962600d25410f16a03c0021b200200000600200e0071c721b00200000100c0092cf64600d04e655133046, 0x600000200303c6bd0053230ce0050000060050da00500000200700200000900300100c62a0072e462910e5c916a6376362eb00700000800162c63c00775b00d00700000900162a5d90691c67380215e900b64160a11000d00000100900300b, 0x500100906a00100000100500c00600810e2e45e262c00400500000700300d00200500e00b00400a06c06d00f00400005505609b00f0000010691c602100b00b00000500175b00e00000302300d0000030240070000060017380060000055d9, 0x500600700300d00100200400f00100000400206d00400000400300200a00600000400206c0050000040050b00040000050090c900500000100400400000100862c001000]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 666115 183072 autsM_0 autsA_0 autsB_0 specs_0 [] 12 12 4095 63 3666 97 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 183072 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
