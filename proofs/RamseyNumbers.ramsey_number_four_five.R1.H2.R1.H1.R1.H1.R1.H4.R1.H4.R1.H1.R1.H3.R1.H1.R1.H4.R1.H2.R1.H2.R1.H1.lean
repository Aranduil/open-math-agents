import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1755936) = true := by decide
private def ptags_0 : List Nat := [0x7664b0006e64b0007634b0005d14b, 0x4706300027063000170630000f063, 0x1002718b00078163000530630001b063, 0xc01728b1c03918b1801718b1001b18b, 0x1006a38b1001738b1000f38b1c02d28b, 0x4947101402d48b1802d38b1801738b, 0x498710005d671000496710005d4710, 0x41c710005da7100049a710005d8710, 0x49e710005dc7100051c7100049c710, 0x5e071000520710004a0710005de710, 0x56671000526710005a4710005e2710, 0x5ec710005aa71000568710005e6710, 0x5d6810004d68100049681000494810, 0x5d8810005188100049881000418810, 0x49c810005da8100051a8100049a810, 0x5de8100051e8100049e8100051c810, 0x5e081000520810004e0810004a0810, 0x56681000526810005a4810005e2810, 0x5ec810005aa81000568810005e6810, 0x598910005189100051691000514910, 0x51c9100059a9100051a910003da910, 0x5209100059e9100051e9100059c910, 0x526910005a4910005e2910005a0910, 0x5aa91000568910005e691000566910, 0x5d6a1000516a1000496a10005ec910, 0x526a10005a4a10005d8a1000518a10, 0x51eb100049eb10005eca10005e6a10, 0x526b10005a4b10005deb100059eb10, 0x5a0c1000520c10005ecb10005e6b10, 0x5e6c1000526c10005a4c10005e0c10, 0x51ed100049ed10004dcd10005ecc10, 0x5e6d1000526d10005a4d10005ded10, 0x5a4e10005a0e10004a0e10005ecd10, 0x5a4f10005ece10005e6e1000526e10, 0x5a5010005ecf10005e6f1000526f10, 0x569310005ed010005e701000527010, 0x4d461800494618005ed510005eb310, 0x4d6618004966180045661800554618, 0x4d8618004986180045861800516618, 0x45c6180055a618004da6180045a618, 0x45e6180059c6180055c618004dc618, 0x4606180055e618004de6180049e618, 0x56661800526618005a4618005e2618, 0x5ea618005aa61800568618005e6618, 0x4568180051481800494818005ec618, 0x498818004588180051681800496818, 0x51a8180049a8180045a81800518818, 0x45e8180051c8180049c8180045c818, 0x4a0818004608180051e8180049e818, 0x526818005a4818005e281800520818, 0x5aa81800568818005e681800566818, 0x4569180059491800514918005ec818, 0x45a918004589180059691800516918, 0x59c9180045c9180059a9180051a918, 0x59e9180055e9180051e9180045e918, 0x526918005a4918005e291800460918, 0x5aa91800568918005e691800566918, 0x556a1800516a1800496a18005ec918, 0x598a1800518a18004d8a1800596a18, 0x5aaa1800568a1800526a18005a4a18, 0x51eb18004deb180049eb180045eb18, 0x526b18005a4b180059eb180055eb18, 0x4e0c1800460c18005aab1800568b18, 0x568c1800526c18005a4c18005a0c18, 0x51cd18004dcd180045cd18005aac18, 0x49ed180045ed180059cd180055cd18, 0x59ed180055ed180051ed18004ded18, 0x5aad1800568d1800526d18005a4d18, 0x5a0e1800560e18004e0e1800460e18, 0x5aae1800568e1800526e18005a4e18, 0x5aaf1800568f1800526f18005a4f18, 0x5ab0180056901800527018005a5018, 0x494520005ed518005eb31800569318, 0x4d65200049652000456520004d4520, 0x598520005585200045852000516520, 0x55a520004da5200049a5200045a520, 0x55c520004dc5200045c5200059a520, 0x4de5200049e5200045e5200059c520, 0x4605200059e5200055e5200051e520, 0x5a05200056052000520520004e0520, 0x56652000526520005a4520005e2520, 0x5ec520005aa52000568520005e6520, 0x496720004567200051472000494720, 0x518720004987200045872000516720, 0x45c7200051a7200049a7200045a720, 0x49e7200045e7200051c7200049c720, 0x4a0720004607200059e7200051e720, 0x5a4720005e2720005a072000520720, 0x5aa72000568720005e672000526720, 0x59492000514920005ec720005ea720, 0x458920005969200051692000456920, 0x51a9200045a9200059892000518920, 0x45e9200059c9200045c9200059a920, 0x5e2920004609200059e9200051e920, 0x5e69200056692000526920005a4920, 0x496a20005ec920005aa92000568920, 0x598a2000518a2000596a2000516a20, 0x5aaa2000568a2000526a20005a4a20, 0x51eb20004deb200049eb200045eb20, 0x568b2000526b20005a4b200055eb20, 0x5a0c20004a0c2000460c20005aab20, 0x5aac2000568c2000526c20005a4c20, 0x59cd200051cd20004dcd200045cd20, 0x59ed200051ed200049ed200045ed20, 0x5aad2000568d2000526d20005a4d20, 0x5a0e2000560e20004e0e2000460e20, 0x5aae2000568e2000526e20005a4e20, 0x5aaf2000568f2000526f20005a4f20, 0x5ab0200056902000527020005a5020, 0x494628005ed520005eb32000569320, 0x498628004586280049662800456628, 0x55a6280049a6280045a62800558628, 0x49e6280045e6280049c6280045c628, 0x4a0628004606280055e6280051e628, 0x526628005a4628005e262800560628, 0x5aa62800568628005e662800566628, 0x4968280045682800494828005ec628, 0x4d8828004988280045882800556828, 0x4da8280049a8280045a828003da828, 0x45e8280055c828004dc8280045c828, 0x4608280055e828004de8280049e828, 0x5e282800560828004e0828004a0828, 0x5e68280056682800526828005a4828, 0x496a28005ec828005aa82800568828, 0x5a4a28004d8a2800498a28004d6a28, 0x49eb280045eb28005aaa2800526a28, 0x526b28005a4b280055eb280051eb28, 0x560c28004a0c2800460c28005aab28, 0x45cd2800526c28005a4c28005a0c28, 0x55ed280049ed280045ed28004dcd28, 0x566d2800526d28005a4d280059ed28, 0x4e0e28004a0e2800460e28005aad28, 0x566e2800526e28005a4e28005a0e28, 0x566f2800526f28005a4f28005aae28, 0x56702800527028005a5028005aaf28, 0x5ed528005eb32800569328005ab028, 0x456730005d47300055473000494730, 0x458730005d67300055673000496730, 0x49a7300045a7300055873000498730, 0x49c7300045c730005da7300055a730, 0x49e7300045e7300055c730004dc730, 0x4a0730004607300055e730004de730, 0x5a4730005e273000560730004e0730, 0x568730005e67300056673000526730, 0x496a30005ec730005ea730005aa730, 0x568a30005a4a3000498a30005d6a30, 0x5a4b30005e2b300049eb300045eb30, 0x4a0c3000460c30005eab3000568b30, 0x5a4c30005e2c30005a0c3000560c30, 0x45cd30005eac30005aac3000568c30, 0x4ded300049ed300045ed300049cd30, 0x5a4d30005e2d300059ed300055ed30, 0x5a0e3000460e3000568d3000566d30, 0x568e3000566e30005a4e30005e2e30, 0x566f30005a4f30005e2f30005aae30, 0x5a5030005e3030005aaf3000568f30, 0x5eb330005693300056903000567030, 0x556a3800516a3800496a38005ed530, 0x558a38004d8a3800498a38005d6a38, 0x5e6a3800526a38005a4a38005d8a38, 0x49eb380045eb38005eca3800568a38, 0x5e2b38005deb380051eb38004deb38, 0x568b38005e6b3800526b38005a4b38, 0x4a0c3800460c38005ecb38005eab38, 0x526c38005a4c38005e2c3800520c38, 0x5ecc38005eac3800568c38005e6c38, 0x49ed38004dcd380049cd380045cd38, 0x5a4d38005e2d38005ded380051ed38, 0x5ead3800568d38005e6d3800526d38, 0x520e38004a0e3800460e38005ecd38, 0x5e6e3800526e38005a4e38005e2e38, 0x5e2f38005ece38005eae3800568e38, 0x568f38005e6f3800526f38005a4f38, 0x5a5038005e3038005ecf38005eaf38, 0x5eb03800569038005e703800527038, 0x5ed538005eb33800569338005ed038, 0x498a40005d6a4000516a4000496a40, 0x5e6a4000526a40005d8a4000518a40, 0x51eb400049eb400045eb4000568a40, 0x5e6b4000526b40005e2b40005deb40, 0x520c40004a0c4000460c40005eab40, 0x568c40005e6c4000526c40005e2c40, 0x49ed400045ed400045cd40005eac40, 0x5e2d40005ded400055ed400051ed40, 0x5ead4000568d40005e6d4000526d40, 0x526e40005e2e40004a0e4000460e40, 0x5e2f40005eae4000568e40005e6e40, 0x5eaf4000568f40005e6f4000526f40, 0x569040005e704000527040005e3040, 0x516a48005ed540005eb34000569340, 0x45eb48005aaa4800598a4800518a48, 0x5aab4800568b480059eb480051eb48, 0x5aac4800568c4800520c4800460c48, 0x51ed480045ed480059cd480045cd48, 0x460e48005aad4800568d480059ed48, 0x5aae4800568e48005a0e4800520e48, 0x5ab04800569048005aaf4800568f48, 0x5e2b50005ed548005eb34800569348, 0x5e6b5000566b5000526b50005a4b50, 0x5e2c50005ecb50005aab5000568b50, 0x5e6c5000566c5000526c50005a4c50, 0x569350005ecc50005aac5000568c50, 0x5a4f58005e2f58005ed550005eb350, 0x568f58005e6f5800566f5800526f58, 0x569358005ecf58005eaf58005aaf58, 0x5a5060005e3060005ed558005eb358, 0x569060005e70600056706000527060, 0x569360005ed060005eb060005ab060, 0x5a4e68005e2e68005ed560005eb360, 0x568e68005e6e6800566e6800526e68, 0x5a4f68005e2f68005ece68005aae68, 0x568f68005e6f6800566f6800526f68, 0x569368005ecf68005eaf68005aaf68, 0x5a5070005e3070005ed568005eb368, 0x5ab070005690700056707000527070, 0x5ed570005eb37000569370005ed070, 0x569380005ed578005eb37800569378, 0x990620108906201005ed580005eb380, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010994620108946201, 0xac462010a44620109c462010b946201, 0xa988201099882010bd062010b446201, 0x9c4a2010bd082010b9882010b188201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd0c201, 0xbc883010ac883010b5222010b4e2201, 0x99ca3010bd083010b5083010b4c8301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xac4e3010a44e3010bd0a3010bc8a301, 0xb50e3010b4ce30109c8e3010b44e301, 0xaca23010a4a230109ca23010bd0e301, 0x9a0c4010bd243010b5223010b4e2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb50c4010bc8c4010ac8c40109c8c401, 0xb5104010b4d04010bc904010bd0c401, 0xaa4e50109a4e5010bd244010bd10401, 0x9c525010b50e5010ba4e5010b24e501, 0xbc925010ac925010b4525010ac52501, 0xaca250109ca25010bd125010b4d2501, 0x9a506010bd245010b5225010b4e2501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac9060109c906010ac50601, 0xb4526010ac5260109c526010b510601, 0xb5126010b4d26010bc9260109c92601, 0xb4e26010aca260109ca26010bd12601, 0xa25070109a507010bd246010b522601, 0x9c507010ba507010b2507010aa50701, 0xbc907010ac907010b4507010ac50701, 0x9c527010bd107010b5107010b4d0701, 0xb4d27010ac9270109c927010b452701, 0xaca27010a4a270109ca27010b512701, 0x9c928010bd247010b5227010b4e2701, 0xb5128010b4d28010bc928010ac92801, 0xb4e28010aca280109ca28010bd12801, 0xa4a290109ca29010bd248010b522801, 0xbd249010b5229010b4e29010aca2901, 0x828831107a883110728831106a88311, 0x7308311082c8311072c8311062c8311, 0x6a8a311083c831107b8831108348311, 0x62ca3110828a31107a8a3110728a311, 0x7b8a311082ca311072ca31106aca311, 0xab5431109b5431108354311083ca311, 0x83d43110ab9431109b9431107b94311, 0xac1431109c143110abd431109bd4311, 0xab56311083563110ab1631109b16311, 0xb4163110ac1631109c163110ab96311, 0x9bd83110ab9831109b9831107b98311, 0x9bdc31109c1a3110b3d83110abd8311, 0x6a8c4110b41e31109c1e3110abdc311, 0x62cc4110828c41107a8c4110728c411, 0x6b0c411082cc411072cc41106acc411, 0x8354411083cc41107b8c4110730c411, 0x9b9441107b944110ab5441109b54411, 0xabd441109bd4411083d44110ab94411, 0x9b16411073164110ac1441109c14411, 0x9b964110ab56411083564110ab16411, 0xab984110ac1641109c164110ab96411, 0xac1a41109c1a4110abd841109bd8411, 0x83545110ac1e41109c1e4110abdc411, 0x7b945110ab545110a35451108b54511, 0xabd451108bd4511083d45110ab94511, 0x731651106b165110ac145110a414511, 0xab56511083565110ab1651108b16511, 0xac165110a41651109c165110ab96511, 0x9c1a5110abd85110ab985110ab58511, 0xac1e51109c1e5110abdc5110ac1a511, 0xb3546110ab5461109b5461108354611, 0xb3946110ab9461109b9461107b94611, 0xa41461109c146110b3d4611083d4611, 0x731661106b166110b4146110ac14611, 0xb3966110ab96611083566110b316611, 0xb4166110ac166110a41661109c16611, 0xb3d86110b3986110b35861109b58611, 0x83544190b41e6110a41e61109c1e611, 0xbc14419083d44190bb9441907b94419, 0x83564190bb164190731641906b16419, 0xbb584190bc164190bb964190bb56419, 0xbc1a4190bbd84190bb9841907b98419, 0x728e51906a8e5190bc1e4190bbdc419, 0x6ace519062ce5190828e51907a8e519, 0x834e51907b0e519082ce519072ce519, 0x7b9451908354519083ce51907b8e519, 0x6b165190bc14519083d45190bb94519, 0xbb56519083565190bb1651907316519, 0x7b985190bb585190bc165190bb96519, 0xbbdc5190bc1a5190bbd85190bb98519, 0x7b947190ab5471909b547190bc1e519, 0xac147190abd4719083d47190ab94719, 0xab1671909b167190731671906b16719, 0x9b967190ab5671909b5671908356719, 0x9b587190ac1671909c167190ab96719, 0x9bd87190ab9871907b987190ab58719, 0xabdc7190ac1a71909c1a7190abd8719, 0x6a906210ac1e71909c1e7190b4dc719, 0x62d06210829062107a9062107290621, 0x6b10621082d0621072d062106ad0621, 0x7b906210835062107b1062107310621, 0xbb9462107b9462108354621083d0621, 0x731662106b166210bc14621083d4621, 0x9b96621083566210bb1662109b16621, 0x9b586210bc1662109c166210bb96621, 0xbb9862109b9862107b986210bb58621, 0xbc1a62109c1a6210bbd862109bd8621, 0x9b548210bc1e62109c1e6210bbdc621, 0x83d48210ab9482107b948210ab54821, 0xac1482109c148210abd482109bd4821, 0xab1682109b168210731682106b16821, 0xb3568210ab5682109b5682108356821, 0xac1682109c168210ab9682109b96821, 0xab5882109b588210b4d68210bc16821, 0x9bd88210bb988210ab9882107b98821, 0xac1a82109c1a8210b4d88210abd8821, 0xbbdc8210abdc82109bdc8210bc1a821, 0x6a927290bc1e8210ac1e82109c1e821, 0x6ad2729062d27290829272907a92729, 0x835272907b12729082d2729072d2729, 0xab5472908354729083d272907b92729, 0xabd4729083d47290ab9472907b94729, 0xab167290b4147290ac147290b3d4729, 0xab967290ab56729083567290b316729, 0xa3987290b4167290ac167290a416729, 0xabdc7290b3d87290abd87290b398729, 0xbb54929083549290b41e7290ac1e729, 0x9c14929083d49290bb9492907b94929, 0xbb16929073169290bc149290ac14929, 0xbb569290ab5692909b5692908356929, 0xbb589290bc1692909c169290bb96929, 0xbc1a92909bd89290bb9892907b98929, 0x6a928310bc1e92909c1e9290bbdc929, 0x72d283106ad2831062d283108292831, 0x835283107b1283106b12831082d2831, 0x83d48310b394831083d283107b92831, 0x73168310b4148310a4148310b3d4831, 0xb3968310b356831083568310b316831, 0xb41e8310b3d88310b3588310b416831, 0x83d49310bb9493109b5493108354931, 0xbc1493109c149310abd493109bd4931, 0xbb1693109b169310731693106b16931, 0x9c169310bb9693109b5693108356931, 0xbb5893109b589310bc169310ac16931, 0x9bd89310bb9893109b9893107b98931, 0xbbdc9310bc1a93109c1a9310bbd8931, 0x7a92839072928390bc1e93109c1e931, 0x82d2839072d283906ad283908292839, 0x835283907b128390731283906b12839, 0xb3948390b354839083d283907b92839, 0x6b168390b4148390b3d4839083d4839, 0xb356839083568390b31683907316839, 0x7b988390b3588390b4168390b396839, 0xb3dc8390b41a8390b3d88390b398839, 0xab5493909b54939083549390b41e839, 0x9bd4939083d49390ab9493909b94939, 0x6b169390ac1493909c149390abd4939, 0x83569390ab1693909b1693907316939, 0xab9693909b969390ab5693909b56939, 0xab5893909b589390ac1693909c16939, 0x9bd89390ab9893909b9893907b98939, 0x9c1e9390ac1a93909c1a9390abd8939, 0xab5494109b54941083549410ac1e939, 0x83d49410bb949410ab9494107b94941, 0x6b169410bc149410ac149410abd4941, 0x9b569410835694109b1694107316941, 0xbb969410ab9694109b969410ab56941, 0x9b589410bc169410ac1694109c16941, 0xab9894107b989410bb589410ab58941, 0x9c1a9410abd894109bd89410bb98941, 0xbbdc94109bdc9410bc1a9410ac1a941, 0x4b1820003b1820bc1e94109c1e941, 0x6b182000631820005b18200053182, 0x639820005b982000539820004b982, 0x52a020004aa020003aa020006d182, 0x4ba020006aa0200062a020005aa02, 0x6d20200063a020005ba0200053a02, 0x5b282000532820004b2820003b282, 0x4ba8200043a820006b28200063282, 0x64b0200063a820005ba8200053a82, 0x543820004c3820006d30200065302, 0x6d4020006538200064b820005c382, 0x5190a0004990a0004190a0003990a, 0x3a10a0006990a0006190a0005990a, 0x5a10a0005210a0004a10a0004210a, 0x5390a0004b90a0006a10a0006210a, 0x5410a0004c10a0006390a0005b90a, 0x6510a0006490a0006c10a0005c10a, 0x5318a0004b18a0004318a0006d10a, 0x4b98a0006b18a0006318a0005b18a, 0x5c18a0004c18a0005b98a0005398a, 0x5ba0a00053a0a0006518a0006498a, 0x5c20a0005420a0004c20a00063a0a, 0x6d20a0006520a00064a0a0006c20a, 0x6c30a0005c30a0005430a0004c30a, 0x4c38a0006d30a0006530a00064b0a, 0x6538a00064b8a0005c38a0005438a, 0x5c192000541920004c1920006d40a, 0x6d19200065192000649920006c192, 0x5aa1200052a120004aa1200042a12, 0x5c2120004c2120006aa1200062a12, 0x6d2120006521200064a120006c212, 0x64a920006c2920005c2920004c292, 0x5c3920004c3920006d29200065292, 0x4c31a0006d4120006539200064b92, 0x64b1a0006c31a0005c31a0005431a, 0x5439a0004c39a0006d31a0006531a, 0x6d41a0006539a00064b9a0005c39a, 0x652a200064aa20006c2a20004c2a2, 0x6d4220005c3a20004c3a20006d2a2, 0x6c32a0005c32a0005432a0004c32a, 0x4c3aa0006d32a0006532a00064b2a, 0x653aa00064baa0005c3aa000543aa, 0xc000000040006d4320006d42a, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5ec000005e4000005d4000005bc, 0x7940000078400000774000005fc, 0x89c00000894000007bc000007ac, 0x9b4000009ac000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa4400000a2c00000a1c00000a0c, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcd400000c2c00000c1c00000c14, 0xde400000ddc00000dd400000cdc, 0xe2400000e0c00000df400000dec, 0xef400000eec00000e4c00000e3c, 0x100400000ffc00000ff400000efc, 0x10440000102c0000101c00001014, 0x1084000010740000106c0000105c, 0x10c4000010b4000010a40000108c, 0x111400001104000010e4000010dc, 0x114c0000113c000011340000112c, 0x11840000117c0000116c00001154, 0x11cc000011c4000011b40000119c, 0x122c0000122400001214000011dc, 0x154400001324000012440000123c, 0x16740000166c0000166400001654, 0x16d4000016bc000016ac0000168c, 0x171400001704000016fc000016ec, 0x18740000177c0000177400001764, 0x18bc000018ac0000189400001884, 0x19a40000199c0000199400001984, 0x19fc000019f4000019d4000019bc, 0x1a2c00001a1c00001a1400001a04, 0x1a9400001a5c00001a4c00001a34, 0x1bb400001ba400001aac00001aa4, 0x1c0c00001bf400001bdc00001bc4, 0x1cd400001ccc00001cc400001c1c, 0x1cfc00001cec00001cdc]
private def c_0_0 : List Nat := [0x63184c000086aed5c00008e3fccf9a32b69796f21b37014003ad80801000309e29ec5c9005766eb9d9004720e43c8c04000eb78a709f62015d9bb1f65eb8003adf5cec602805000eb78a7b0f5cc27d9fb070eebbd7faf75c, 0xcb3d7800329c59859a8e17d38c7daae5beba0031c75bc59859a8f5c000ca595634eb6003176186a78e000637c718dc00638c72ca31c000e93c9399800c5202b17724001ccf09b20c520038ff34e83d2405686686d5f21e18, 0xebbd6f16616ebfd7b2be9c638d5b2df5c0018531534eebc003ae6b1c5d861b134fc5995f0a69c636d5b2cf5d001d732d617d39d771575f6558bb0c75eeb80031661669dd7c0075dc31d7b1775d000d8da9e2cc2fa718f355, 0xdb400366b89d9c00363f02e07c2c1485ad9a0035df05e1bc2783707e101680070ad8fb37676dadc21681484528257ddb029000db1bd0a908a0037bee1052115ef829001b376385a1bc5e1b605a000ca994e3aeba003ae6b1, 0x70c001cf39f740485cf0003d1b85bf6e10007a10fa20783b840037e6fe882008004ea745c1b7f39500000402806171ff8007ff00200b1571000366b8670e001c3387710241c3000d9ad9f5d800d76d9db3800d9ae25c5090, 0x6cee81d46e1803bdb7c400debbe75e6f4d7bbcb5fec3d830000039e800dd5d46e1092fe9fe0c780000370849098ff2008004ea729c1ba0000df90fa20782e7c00090711c09fff0c70c16e004016ce505d46e1e1ae79ba8df, 0xe02e19b3800d77b377b6f5df1af37cef4d7bbcb5fec3d82e18006cd70edb9c4b747442bc5537878cf68da8e41c2ddc2d3de7668f4183f36ce000150467bc1680009070c0a5b3ec7e07c2c2d029000d9dcf941800db1b3800, 0x39c50767ed02be5150fbdf3d9001d794836ef08e63d50beed01782e7caf991f04a74d0000038739c1197b9ef784731ea85f7bafd41785b76b000006bbd9ae25cf941740db1d46e1099c01fe3fd5ec7b1fdb6e190e3dd1b67, 0x2f0ee769b1679c87c001ce398e1763800d77b3448c0173e505d03a87400035decd052e29b38926d8dd8a0b7c28adddb41ce156e15b380070faef66829712d9c4936c282df10f9456ef000bc38877216d8b40205200366ebb, 0x43e505e0bbfd9ee7ce5a203a3b41ed6d12bfb49dc1787bef48f785b7bc0a817bf3768e482e8ae766fddeb817091b51d36d536db59d4ed8db205c003b8772175dc000d9baed0fb6c28251767b7dda1b44afed2d8ee90f63df, 0x15ee71208007cab01da3b839eec9bc146770001da3dd39e7b5bc3f828c5e5d83b8000385b536f28c5edc7ba4156e80003870601302dbde6ec0001804c7cad9c006cd4ea90dc1bf14760a400387d77b3414b8a6cee81b6376, 0xd7605db8b9405aecc2f4046ec125df390122904afbee7e28f0b32c06d6ee1d79b66f0da857a3c000bddee8e16d4dbcdb1cf748f2c558c7746ee0000176e2125ca02d76617a023be720245d03b85eef19ee9cf482901b7921, 0x5a0a5e4049482d9dc505c77cf550f1cc6dee90a1bb8580ed0bdb7815e2b9b5b8f2cc8f0006bb7cafc57b95f71e2b9bc3c62f6ee0003717280b424bdb48200366817728dc44882d052ecc2f3c8092d9dc505c7aa8f11e000, 0x3a00c1ce3a72c2509d91d0000da1b7144de8001c3bfc7f4119fb800d9a319e423f152e05f4000d9adc9ba12279c00366ebb02ee51b889105a0a51e05e482ee1d43e82f08f00015f7509d51db8377000366a3c02ee51b8891, 0xd76e1caf9657e0fc415165000e1f5decd79ce24919227360c0153ee2bede8228b07062c0006cdd76e1de738957efa37c7007efbe7808a970cf2367b9f6fcdf17b0cada0879fdbdd6d1bd0afbbe786f082336a6f0de8918e3, 0xe02379c33b673e740006cd79c2a5c0b834e859400387d9baede7389160379c470ce0816f86f0518c57ddc3a87a02a458000d9af39c49d0160dbdb56f42cbbd77b3c815a2a5c08b0000d9c656f6000de82282915af637a800, 0x28c7b5ff3b008dbdc003ce2fe395b5ef600100a01f02712e282e3ce001aef6694173e740006cd152e0d3aa747b0594006cd70ee25e70b02ca740636f5750379c405b804388be36816000366bb67bfb877a800d9a2c1e7700, 0x7e65e1c89231cbc09e70e22f8c581536876af782f3ff19ada5b9be7e06e49ee9ee6d2001b470343c519c836a059c0c006bbd79af5b436f7720b35f3901527a9c2ba4399c0c006bb1ca5e201702000e1dbc3c636ee3491b6f, 0x73e31b6d02a7eee70f62f6194335be3907bc0b0303dd2fe0035db87d9a5fcafbf2da1bc9f7b9705459b67ef36f2e19218c6790da4006cdd765e38217f2bfc15cb97f001aedc39787e6da5ce02a6d6f38bf97f001aedc3ecd, 0x701af9b497f001aef66ecf6fdb44e7ed2707b4db480070e741c40b00b700a01bff0bcc547117c70ae037b9cf768dbd200ae2fe5fc006cd70faecbfb9d2befc9f782a2cce25bca3c2fe00366b87d765fdb4bf376cf7ca0b6d, 0x6e848c913a11600035decd70e2c0b297f18dbe3806f9e02379c36cf73fb4368bb62bfb49bd6d4093b55fe3f77f5b59bfed73d22c000165790ea0bf97f001aedc3ecd1bdc1382b88d79af4581d0dec16cbfc027fe2a42f382, 0x1b35beb7d001b37696d2001aef68ed1001aef686d7001b3448892712244006cd6f8f38006cdd9ee5c006bb282e44001656d2dac006cedb4de4581d06e2e501697f2ccfc5b4800d7657cbf800d9db691e0b02ca003668b0, 0x72fb4df8398de5bcdf8b867d048800387055bc8002bf05efc769800d9bbcb63800d9ce44e839779c2476bed128bb49bbec7801bdb81388da605f7bbd08000037b0e271100b7bf02000e1c2def7001aecbc6f6000df763ec7, 0x2c2e3c0b3c4794c58e5bb47baf0cf6816000e1f66b8908cbd4643fb796db80b1cb78605800369160741b8b940605fdf882d2c4dddb423f7d06ddd384c791bd830be96d2001bc36a158fa000400d9c2c09170276c5ff6bec7, 0x761010bf3b47ba5117b36e788380148006ee5e1e22f5190f75b71443d4dbddf0e32f0000bdbb47ba510f6b6e77c380bc00070fb375d8176e2e511e38906024830bde76a118263fe770fc5f96d07d2afb679787509d51fb77, 0x5ec72deeb937962a9d19220005f4bf3a575e321e58002c4da1bbbaf36eda9bc0ac794000b289116005c0b02976cf21e93767700036681602edc5ca23c7120c049275052de1c1abf47e8edbbbf22c2589c7978762131bb3de, 0x19af19ff1ea7487313a38528a001c384608c003671226d0db8a2bcb76dbd8be388805bdc91000244da36717f2c4fc5f76f279600367400244dc5ca0910605fdb4bf17e405814bb82c4afde4377098dd9f423d7bcf2a023bc, 0x47e8f5c2bcb001b376f17c001bd9c4122def009ffb160bc5f1c0371161c08a2b90058f742584878ef79d202a47ae15c10b1152e8415000d9ae09c100070faec153f37e08fc1815f6f40a8000b043ced01782c7bce6c2304b, 0x12224369bf0de4fc5f9162796e90243e17bafa4303de7fef2058b991530036782a001b376decf001aef6e400000328630cd742ffc006bbdbafa40017f6d6489b4891121b4df86f27e2fc8b13cb748121ee8600baf4db4800, 0x153b51fdb90782efdc2bcb058521101cbdacf75c93ff0c048c2d38d7e7b64db161754e385705a000e1c2d05a000e1f6c3ff001aef6abcb001b3780399001b377c36d001b35b6b69000dac9102a76c5ff6bb972f8da51e0b0, 0x62c881dc82a000488151d0120245c8b696d6169c2ba7290f050f9ec18cfdc2d0002440a8e8090122e45b4b6b08c12cf7bfb7823190fb850000a9c8b97dafb476917f244740480916d2dac0b8c66dae65fbef9e02120f60ca, 0x7cee15eeba62fae34003c43d6121d9b772c2e14006bbd96dac006bbd9487c006cdd92740003a1744484a4000d9bb2091000054058580916f49d4b28451bcf3c303168041680036b054e45cbed72fe169efef6711bde013ba, 0xf11eda3f0b40001516502c2c048b7a1629d42d369244e84a43a23a038856a1f788dac650c8762e377b8607a2f1824381d988edf3b85768eec179cb726058006cd702e040002a2caff8233b1122de93abde7f00bd21b92, 0x6e4f90486f26f6fb0bebed7a88f5c68000542c048b7adb405817bd87a62a51d8e5291b4dcc02f0000a8580916f416b6d01615a8fdc6bc60c0f1df604605fbc9f182f0002c36d016096121e3b72dee379c438d001b35b9372, 0x122deb6d01671a12c173c7789bdc728ad710e846f3850000a8580916f5b680b04b090bd5e3bb17cfbdc300e5710379b4ba115af61bbb85394585da3b305c50dc002e0000a8580916f5b680b3c674c182013d378e37856846, 0x6e42401637b700e40a1945058000586da02c0bd8b0e278ce4425bc705e000150b0122de80b02f70ae3456b91804f1c6f0cd7420bc000b0db5bdc72b88742379c88000542c048b7a02cf61e23d315232872ba171a000150b0, 0x73e2a4006cd7080bc006cd7140b80002a02c2c048eda6f40bd3a3d8152da4911d043edaf6623b05818072b91744389e238d1900b9ff3e77ba119203cd05800015016160245bd02f4e8f6054b69395b69e9bc762c38825bdd, 0x7e2581c2800d9adfdbf000054db0489474407b9bc3947ba908f7800054db0488e5768729ca23b05ab01f8945001b35bf0e50000ab6736c122125208de1c4000548cd732ff1fd1ef6e031dcf386e02378006cddc2334006cd, 0xdeaf6c16a3f6f4df80002a058db030ece0bcc5de33dd6fcf11eda3e47c0001502ed9c0b1b601609211dd43cd484901f3b7e0000a8176ce750514f7b7e70a729ff39408e168f7800055b39b637e6e072863b947188ec16bee, 0x72837854ba8394df8003fc05a8f1edbe574ef302f0302ccdf9c505b6f016c00387d9af1dd397e36eff20205b2f3b69c23b2deadfdda16457ef942d800d9bb68a314777cdff709ca790dfc002744e6f55c5000d9ae2b6d05c, 0x78af7072a3d394ecde19cc62e0001502c6d805830b17d9c0b9bc82f0bc389d41ef28a8f9bf37f3d611dc802d056f9d1f0000540b1b6061d9c1780b02f05c2451f37e09211c64b6f3d6ecc1682b7cedfc0002ad9cdb04885b, 0x47ef4d8b3b47ba7b91f0000540591f3c7058db18b84c750244549ca6fe0001502c6d82440b6ce05c0bc2f0e2750c5c2385a7282a4e53170000a81636c1228f80b6ce0bcf4c713a84e8de1bc82f78e7bdff3b170a5f4f4947, 0x47c7a0e73df7208fd8b800054059b637a15aed9c023f398e411f00002cda4911d043edaf6623b394ed8160000540581636c1228f98b3d97b09cc0b000d9ae0d8b0000540591f3c7058db18b84c750dfdca23b060ed5f8abf, 0x702241bdb7f194f107005d808f1b7b84b7bc90ddb3df3d017400016160328240c874cf19fc97d1940036d3f7792121bf800054de81636c161b69ecbd862e9cc56bf7792dc8243170000a80b36c160de9b4bd97b02b5b9090, 0x7280b76703057e245ef046098ff9d402947ef61bba3b7e4585c79786f0da8658ae7baf518ab830000a8669ca750dfc0005d122328a431615ef65ec27362e00366b74194000150166d2de9b60b0db40b18b8b14eae85d10ad, 0x158da1b7143742001bbbc42f4e7c002bf1c6f75da391722000659217cdbd1b43782c2588573ad7220011f829798e340002a57ec55eebb46d80b7670910528fdbb97a71e381b76f43d6da9e60cb08c131ff3840000a80b36c, 0xab7a3a11c0e88000b009216dc200002c0a9ca36c1220b55fece060e0f7bc0462aed1eeb847901317b38d6d5bd1d08e0706001c7b9628ce84003ca57e2c1c6b91742e3dcb3782fa519da38d000f285838d722e3dcb39f, 0x744000a116076ae8800016054f21c1b946d8244263766cee12022f662af19d136a1c0e3cbd3776d02b07000002c0a9b63c8728dda02315706d9d7b3c6122131c23a26de381c79b56eeda0563a20000a8700ae6d0eb4bd0e0, 0x2fcda9bc0e1714e41d21431c2001eebc6580909eabab48073dce36f01ae80006cd6eadd4003d42f6f75e32c0480fb4bd8007b62c1d0390398879d236f2f650dbc38f15c5ec000b0728e55c6179284e89ea3b5734e81603dd, 0x70fbb8bf800d77b94bd800d9bb88b30001221242f05e000c59ec2741c200015016728db048bc81c1b382485e1c00005823c7080b4262f77b60b86f3790bc1707097f2ccfc42f00077d01017b797b6e88bd8df2f2dd5d93a0, 0xa9ca36c122e0c700291c28edf8830d9c0bc2e00002c0a9b605e0522441737905e1711ded72cdb1df8bee72e581c63f975c11c2dbe018ee15ba9e9dc9bcf7797b2ffb99c56e8dd6e8017800d9bba9d0000d77bb1c5000, 0x19400366c017080005836c09832890b8f290e78183767bd011e90e4154e10700cd7eebd8f63dd78cafc563b36ee5e9c1800160db1c212171ee58702f67baf195f8ac6ee5e8a1bb31c0000908b07caf315f8ac768de1d08e0, 0x598b82c790174488b02901242f3f71bced824800054059b49223a087db5ecc6d82477ab7f476171e42411c4329b9148000328908b071edb0a404c706e75ca6f502ee11fbbc75ec7b37b8e47baf1a022be158ecdbb97a, 0x58058228910ba32b86ef50ba0001502c02c32b82b8808a8ede40de194001bb05ed9c378006cde08328006cde181740004905817424800d77af42e80005812424800d77af0248000540582e89162e0b1e4049d9cdc86502c, 0x1275f38179c7398b000093af8583161ca7b0e6bd87028f120800054328580a90b8db1e73b305a7b0000160920b0153b67be328bd6bedc02a4630916d8328006cddbe5e80002a02c0b1db0450ba2477a8a970c3280002a, 0x7ac2c521890726df4e5a1e780180006c4d8a12000049054245bd6dad7cc584837d6f6e08e894339c051d23d80c01213abc6028000248cad7c878e73c07b0f580a24376a05000049054329b637ad7cf04e8bd815a8fdc81d1, 0x9018056a3f4e8f5c58bc377cf09c005f396241e3368096129e3ba7763bdca101136afab636f2716e6c91811001aec08811000124150ca6f49d1ebb6cd7c878e63c07b272c58a437262c40004905432848b6c6f5af9ec381, 0x942a425800028244250000220a81604502800015241123b6808b7a711bde01bd08049d58abcf02200024ebe12205008bce77ef044838247cf61eb1cb0220002482c194058150142f5b8048b6c18cdeb6d6bed81b09cbed7, 0x1280a0ca15a0440b02a7508ef6bb973941702d02978ef4d1fa747e2de0186ce05cde4f78477f2ec4be8c6000240588b10002b42e0b1000128580ad00012c2f8601200000884a6fe1800005d058e182f8000221742e800, 0x76838d5f000022050650ad054ea02d23b7660b51fece6dcddc183f22c2e3dd88c84ea001f73f07deaf9218001940451da410000a9d423e0002c4f79ef000318bd1ce3a2f78f7800194050181d1000050261ce0002b47117a, 0x6eae2b726eb2f6e83736e81be00056b95020000088160283285682a0940b02eba8477b5dcb85c0b40a53a8c6061bddf93f1808ef1fb02d57e8fc2337774e585c7bb2762af8a10105eae4db53dd01e03c006bb0200400036f, 0x1d17a1743097c3ba474709600004746096000f78100200000831662e12dbd85f020000250cd6f60000b3bc62e0000a0ca1bcc580023e483b5d21b970be1800781062a0400005d02237d8a80002db5dcb966779bbc6f97f, 0xd9b185ce80070e1f83f0000281a83500002cf21c80000947b1c5800094395c4000e27c51c2000011c55c1800011c5dc1000648e0191339d67855a8381001a4b403507000031675f6c4d871feb2648ce74937b001d0425b17, 0x41c000041fe3fc000041e43c8000089c738e000041c738e0035d8082784f0000ca028179d500002292d25800744e91d3000023b05d20000221275fba200004058e3772ee21c5ed743c83120bc27207d0bd06a0fce75cf000, 0x66ed5f253c00000219bb37000ed5dcbbab04eec0002c186ee80000818630c0002c0222a1dc8000102a0540000581746ebb50000206e8dd001aecc4989000174ba174001aecba1740000441609675600008a494920000420e, 0x794f2800317e1c17d24bc178a5d09b3c9602c32b8bca0001758630c0000218630c00017580b0100002180b0100005ad73c9001aec9b1360000aa89bc5000ead24bc17820018bf0e656bb27c974312eede03c10000a856ca7, 0x148290000167a6f4c003c8afb689673d30002b414bd0000174b4bcf001aecb49690002c408356cb6c631ba4b720ea8bd06a0fcf29c43cb41a7d1cebcc000129e5bcb000395e73c243cf2c0039062fc382f93c38e790ff20e, 0x54ec5f000002832816bdf0002b5cb3dc000059df3d70003282d3d6000240f7a3e01eeb9eb3d06f25e4bc80002cfd9eb000054eb9d7000162cacbd1ce59d3cec6bcf312f41e9bc576a291ea3d50000a856cae7a800016011, 0xd20005889002017dab65b63ef309e1c73c8f551f27501e5e520bd6437b38173d77b8f7c23bf17c0b01f18157980002e82c0223285684a477b5dcb9ca0b8169c301543cf75cb17d1c6da80a800094af9f1800194b0160000, 0xbcfb471b967dc0000b02a15a1290f36fd9dbde020e371e50cbeb776d0fa1f680002d011f60001620404823e4ea03cbca417adb38173df0d211c46bf17c8f81600157c6f95ee1f57ce0002546a7ca0000b3f97c80000a069, 0x2fc5f4643fb7fe0000a3fa7f6000153b1760131fd00015a0a9d0bf9000129b7bf80002c4480102f4739d5388716f2df73f07e6e9ca3bf6000129b53f3000051f7bf0000ee0e5bef0000586501415a17071030098f786f404, 0x3dec59f63aa7e8bd9fabff7dc38db74017e80006504a7390040002a160171b66ce060e3dcb401766afdee97d6d4fa072377738585ce00043c50db7b77158fa1e317d802000588903dec59fa2f67eafb0bd3aa7e6fe1fcef4, 0x7d85e9d500e7e6fe37a17e2fafe5fdbee1902ade200e0002b5f73ee0000a9d6bac052fb8000b11207bdfb05f7e85e8e8b167d8739d53ee1c6ecdb73ff80403a0080e0000b00700e0001286538d80400056ba37fe00058890, 0x2c2124001ef1202c5d536e2f4039b43fb62cfb15f3dd39abd9e23ed00012856abe768e59f6abe0003280a3fb7f60004937878c5117b3b46ceafdfd8001625e8e880e482f59f8af67dcf75fb000194afdf70003de24058b16, 0x24639015b6c02ef75b909172833064b8d02e0035d8172827a1d41ca7b0f651e817001b35b9b73000dc1c99d16e00002e82c0920440a0ad0940a8656bfd82e19f785c0bc3881804c74e508a3b8c765b19b50481c0fc5f9368, 0x194a2015800162040481ef2f47458b3ec01c739d505f7e2fc9f727f572fb5eebb45ec1260137002e478774d402e0000b02adaee5cbe3e902f003678451222c37ab7f71e0b4b0b776d0fa1d097d76805c0002adaee5dcc373, 0x7e457f7a37747e2add43ad098519f33b719051dd79b60001280b0ca2fa5f40036f6d4f20da9b6288eb5b73b3156afde21785ecec1ee97e2fa000253e828200065280246001f81426f2e9c079ce198000150ad719b1822800, 0x71800058b162f4dc9e89d1482dcdf8b730003291fb73000059e9372000051dc288000240f78b17ec5e8e8b167d8038e73aa7dc48df6bdd768bd9e2402282fe48f0ee2fb350f42b95000006501436c7a0006cdd760b5c4830, 0x120a21b9a3e4ea03d20bd6d9c0b9bca437be11df8be47fcf816016002ae31f18c77b8f34a19cc7523840005d15a31c638000540a5bced772e599b60911c231dc2b753d2e1b726ef2f65ff7338add1badd00c70002b41538c, 0x280a85684a19417071030098f786f4040bce3dcb39c286da1ba800020240b280f01cfc1b83c65102bdfc373000040708903de2c5f8370154ffcb280f01c7391e3d07baf19f70af7665f4e6b7751000056a3c47800058810, 0xbee99e63e77545e8e700e59c745fb017056120228cc500ecdedaf6590dcdeebc66eae9dcc1853d4321793b76d17192015b753470dab180000a9d6ba9001aec0415b2b60005897a39c0397b1d17ccf35eebc6480e6000016, 0x30af468e0b37b0000c29a180af44006a1d41a7daa3cc001acb4f350760003186b86c2dec00010162243166166a38b5ab65b63fd718e677e1dc3d8bb18e238ddbdeb7656e0729e3f642c9daa64fcfba7b8c382706e130d39e, 0x89d47059ac38c3a6f520266a8a8ee34ce4f3184000ca4f29e40038704c0980007e7a31840004a89d138000907b2ff89693179700c006bb25a4b4000ad996ff8000ad0552b1ec8000d585b9a3ccc32e7b1b87e0bee9824045, 0x71811476c6a710f2d069f48212b029bd800005aba4ac00017dd30488d4000f78b1120041d53b37b6bd9bab73730321b43f601cf18bd1ce2fa2b9d49b5c2c745cd9103d4e9deeb167d58b1a8e2d0d4c61ab65b63e330c2bb7, 0x31f2b8000ca51aa34000103de241ab0cc3e8e30228ed8d4e2106cbb820ed429cac806000588101207bf0b3567545e8e73db5ecdcdd39d1766dd5cc0c8736fd9b417d2218b1a8e2d630fc4073c615cea4dabd8806ed435461, 0x7b100de5bb70bf1a82298589d470e92c395d7191b82604fa6c3f1a17b332dda9bf4bb2b2315906a8d430ceb860e781765107b00000b577a200002eb0760e0001551099600008a3746e0000423746e000da82b51b9df3c528, 0x52fbde43bc6ec7b80002a74ede4261ee750f193a1ee0007bc588101c2243166166a38b4bd06a3a2fd8073f439cea98b3186ad96d8fe29c6fd71d9bdb7d4fc57b3737baf19baba77307a8642f26d0e6cbe8ae220ea4da9b2, 0x5cab94000085a4b4800677cf0dd87c4df8060019b335ceedd8000b1020039f73dd5ecf11da3ed2827b8bd3f73a2fd167220cee75145d576d80006528b5160033b675ce8cd11000015a7b8f7000054059b622028ee50f7165, 0xe1cc5d692e5ae8cc8fd4cd1b23028830161981cfd000058300600000581746c8d90002b666ccd000240589ef01cf757b3c4768fb4a09ee6e0fe58b3ec9bf44ef13016197e6ba0000bb44e89800058348680d1cf144c00008, 0x2293ed700001093d278001c2c59f63f6799a6f5267daeed4190ccbd22940b6a500000a80b509b485b4b68000580444ed77000174bb977001aec041772ee0005889001cf757b3c4768fb4a09ee7f25e9fb9d139d55ee3403, 0x804505fc9ee23c2acbeb70752ebcf41a4572db0fd28b4f3350768cf71975cc29774a0c9f24e53692d059ce48d23951981fa0002c4f78e162cfb1fb17a754d59a8bd91ac9403f4456a827b404cb870ce4b6dae48da4d28000, 0x5a0321b417d27a2ba573a97b00005897a3a2fd8e728b4a19df6bbe272e4f0e39e4794f5528000056a2f3ba50000240589efc59859a8e2d2f41a8e8b167d8fd8071ce7558a58c37b6ad96d8fe37eb8f61f73ed7baed17b3c4, 0x1983b5c6395000128548e53d837d0f3c23e882a080df00005856814054328160110baef1e1b951bc879d40c677e8ef7bb8648637c6f8001207bc5897a3a2fd8071ce755d71283b37b6fc50daf63cc0adee3737baf1b3bb98, 0x6ad96dec17a3a2c59f63f601c739d575c72afb9f6bdd768bd9fbbc4804505fc9ee23cf2e0193c38e791e53d572a000f78b1120040bd07e3a2fd8e73aa766f6d0daf63ccf71b9dc6730b40646776d0e6d6717d0be441e58df, 0x3cc8dcadbdc6e6f19d3b98190da1cd97d15c441d49b577ef2ddbc6a08a614d0c6189d472658273a46fe31027000240080cc3e8829c64101daefc000b12f4744071ce7dcae5f6bdd768f997b1ed788edca09ee3da00058890, 0xb8d184000b136a5e8e737374efd98fe29c6e71e3504530b47161d8d7959df3c37631f4a1ea8001207bc588101c38b30b3516acec0fd62d2f41a8e8bf601cfd0e73aac52c61bde5b63f8dfae6a40fce54f6bb37b6fc50daf6, 0x41a330fa38c1db06c2987e075a6ce44612d181d61ad0bdd97dda9d416af665a15104e0035d9512a200008373b1b18995a49d73640609e107d04b0380070e0f81f00036b9df3c37631f4a2310001625e8e89ce89d470132c3, 0x7f2b388f40304e000588901c27bc08318c5385813b54c338b1a8356cb6d4716b1f6f6ec0fd3d82f41a8e8bf601cfd0e73aa62d8dfae3b37b6fa9f8a1b5ec799ee37378ce9dcc0c86d0e6cbe93d15c441d49b57aae21e5b7d, 0xf61ec0002c1e23c400677cf0dd8fe1fa72a000254743f40000a0640c8000588101218b30b3516acec314b186f78b72db1fc6fd718b3aa2f4739fa00e7d8744351fa7b009df71ed7daf75da3955eda6dfbbc4804794a0dc6, 0x63ec61bdbb004e8f93a80f2f2f4120bd6d9c0bb6ba437be11c46b977e2f91f02c04fc055fc3e3768f707221b6e07d1f2d4e0c8e5525bd592809c000e10202432db2b6e0ee51c42cd37ac078a0a99b0dcfb87b8def5400387, 0xcfcd0630b39d3b1d1a8027001acd9bb57d0d1d00067f6a1aa748b4866392230800c9590da1c37000ec1eabd8000d55ab6a27aa0039a61b760003a084b4418df0be5a632c60000b11207bc08629c6fd73166166a2d5b16e5b, 0x2807c0f8000281e03c00002294d2980002297d2f800e3fc8390f2200fa7c0031963d9bf3b000642c9b28e7500185b2cb1ec0e0030be2dc717b80075cc538dfaee2cc2c09d8c65ac2ec7d8ce5b440d49ec355e1d0dda1b27, 0xce19c000b12f4744071ce7aae21da05f7dca91702d57e371d496a100032949292000329522a4000240080b13df9f91f27501e5e5e82417ac97d29ece05c90def8470f0fc5f23e092cb013f01f0a4056e7bb45f7a80000ca, 0x28371dfca9f03e2acbebf275254cc3c45d400006529f53e0006529552a000481ef163a84bd1d17ec038e73aa6ab9f9f72a4766f6df8a1e5ecb5d493dc6e6f1ae3b9839a0ec5e0c86ef06dcd97d1e1afc000140760ec00387, 0x7a0905eb25fd9c0b9bca437be11df8be47c0b00b00157c6e31da3dc18e5f97db0a79bafce6248b25b000004a6f1afc000903de2c5943557ab9fb503167545e8e700e7eda85f61d10cfafdf6bdd5ecb91fbbdb788b554ac02, 0x5ecb91fbbdb788b3a011417f24685597d752ebcd1987a45114b587dbf90d582916d857f9720000582f7610000bac15828000950d61a8000281f43e80070e21042000d2f94592ec1000040481ef162ca1aabd547c9d407979, 0x766f6d0f2f65dcf71b9bc673073464377737bd0be8f021e2ba0dcce7520ec3ea7c35d71e2ead334b4e93e000d76020d29a500012a2ec5d000240f78b12f47458b3ec7ec038e73aa690ca1eab4be938c197e9f6aad49f6bdd, 0x8bb27a7e0000580445049e0000aa7e45d0002b41549e5c80006502a094380700001207bc58bd5697d271bb196a58b18f69fe1d9d7503436ab9f9a068c6919a325333d0a5e8420673a2fd8073f439ceab60b28c60b91f72a4, 0x736b908c5fc0002c4483d5697d271bb196a58b18f69fe1d9d7503436ab9f9a068c6919a325333d0aca18b17a39c039fb3ec3a29f1fc388768fb9523b37b6fc57b46a6e6f19ba84574e380878ef30a6a6674fc4449f0002e4, 0x1207bc5897a0ce745fb00e39cea98b355cfcfb9523b37b6fa90f2f67b8dcde339839a3216b3777365f47810f8373381da7ab8e9e8000b11205e8e8b167d8038e73f8710ed1f73b37b6fc57b46a6e6dd422ba71c03bcc29a9, 0xd709f0000903de2c5a962cd805e8e8b167d8fd8071ce754c79eab4be938dd8ce9fe1d9d7506c168792999e856ab9f9946304f9a11a468cd597f13d3ed7babd9edbc4567008a0bf92343fcbece53d0a513e000194acd59800, 0x62cfb0071ce754fb5eeaf67b6f10f6ab3804505fc91e2353af62800c0ed59aab52c58c79eab4be938dd8ce75cfd9d98c6c44f8ce73fec400181dab318d3a9f3620006a4f571634b686c7ba4e9fc6fc398ce75d4192999a7c, 0x6ea115cc0e015c330f52f26d0ea5db9633646ba9d222000240f78b17aad2fa4e372f419ce8bf601c739d56306a58b1aaec57dca91d9bdb43cbd9ee37378ce60e68c86eee6cbe8f021f33a0f22293d20911000162240bd1d1, 0xd0a8891f27501e5e520bd6d9c0b9ef847114235f8be47c0b000abe37b885d0dc7c4440002547c8f80000a08a11400058890020f55a5f49c60d498b3aa2f4738073f67d8744422227f0e21da3ee766f6df8af65dd1a9b9bc6, 0x202411f27501e5e520bd6d9c0b9ef847114235f8be47c0b000abe37b885d0dc7c9040005881012009ef7618c5dd7303b566a4f55aab18c58d2da1b1ee938dd8ce75cfdb131b631c50ce5ace7f691a13343236838c325333, 0x7545e8e700e7edb1362bee766f6d0f2f65dcf71b9bc6730734642f26efbd0be8ae7526c8d753a904000588909045e8e8b167d8fd8071ce754fe1da3ee766f6d7b2ee6e6f19bab981c02b9793687526c8d71b5a75b10000b1, 0x65688b2d638b9b4e91b989b2141d24ec80000aa83d07001c7f63bd576197b6333463d9e363800e3f8dd10677cb8c65aaec6761b1c0063bc74ca363000194ac1580000282076280001212f62000e1c014028001627bc48482, 0xc797b8bd06744596b0c6c53a2fd8071ce7558b9a5bccc6cd5b0b75c766f6df8a1e5ecf71b9bc674ee60e68c85e4dddcdef42fa3c0573a9365b216faeca6817cd08df71843764800162dcc13e2e5605e8e8bf639d861a5ec7, 0x39cfd9d51d162cfb20117d75e62055ba9d6efdd76067d8afd1a5bcccb3734ac82553d12e73b1b1ac4348710ac7f7adc64076465dd809a119e2528c5e48707493d9bfa789ec000ca53ca7800014194094128001207bc58827, 0x156ea5f5867d8afd1e662e9403b5c61a188810757deb9ce8b151438c3225273800194a89510001c2438856199d6250ac8254690eaf580070e1042080015a0aa504a0000240589ef020385ab6167dcfb4073dd5ecf10a097a]
private def c_0_1 : List Nat := [0xc797bb64bee3dafb5eeaf67eef12012ec282fe4f711e1565f5b83a93d09ed692e59ce5dcc91a5a5a5d0acded9ce0035d808324648001ef1202c470e186ad859f73ed01cf757b3c42825e8e73f67547458b3ec8045f5d7988, 0xd6ec59d517a39c039fb3ec3a339dfc38876817df72ec766f6df8af68d4dcde337508ae60700ae1987a979368752edcb19b2d9139c000903de2c4bd1d162cfb1fb00e39cea813e2ec3088b2d638eb98da416b769786802ec4, 0xc6d20b5bb4b7998f1ab616bdd86a73a3e4ea03cbca417adb38172437be11c46bf17c8f816027e54a055f1bf8768f70722fb436dc0fa20a8f34f0294e700012a3cc7900032952aa50002c44801004e88b2d638eb98bb1b482, 0x162240f78106ad8591f27501e5e520bd6d9c0b921bdf08e235f8be47c0b013f2a502af8dfc3b47b83917da1b6e07d105479a7814a3c80004f8d91165ac718bbae482d6f39c054e70002c4481ef02009f1761844596b1c75c, 0x4c068440c38102000589efa6c5d0c4e0fa4a362f5ca6d90000150ad94d2980002c1697ac000b11205e8e8b167d8fd8071ce75409f1775c7f0e21da05f7dcbb1d9bdb7e2bd9b9bc66eae60700ae5e4da1d49b236bb2070000, 0x1c1b25f71ed7daf757b3f7789009761417f27b88f17d156dc1e5bb8567736759e41e357a631f71c000056cc698c00058bc4282ebcc4682c3fa9d91b1b695a10d66c8d84ba9723cd1da251c60817700000a081102001dc165, 0xd22c87441abd91b09752e479a3b44a38c102ba80070ee6dceb9c7399ce001b1b62d6eee0001ef16224013e3cc6d8611165a6ad9670b638bdd8bbae4e7d718800534b6b2f33626c7c34cae3cb167545e8e700e7ecfb0e8867, 0x6ad96599362c2cfcdfc17dde8ddc8f0ab3dcea5b83cb28c17ddbaec2c6f757b3db3daba99827b35f9e572f3ee7f57b1466b6949ec00359d0587f53d36646d10d5f40d11578003af3118f310359d0587f53b39646c6da5344, 0x21a37c005cd46ea9947d9049341de794b722c05865d9abc0000b5a27220035d94b2960000428f51e000042a654c0006504a722ba8000903de2c71e65a770d2de600ac351e4bd0673a3b1c02ec49cfcef9e73d7ec038e73aa, 0x2c413e3cbddd730c222cb58db170e0770d2de600ac351e4bd067d8a7458b3ec7ec038e73aad8e01762356cb2ccb0b6384f6ba890bb37b6fc5b439b5ecac1fd8f06e62b9d3b98752bc8da9b2abcb7d765340be6846fb8c, 0x1622411165a04f7bb0c62eeb98db1e0e0770029a5bccc351e58b3aa01cfb06fbdc57d0057b3db788fb8a0bb47f237c000b13de241d536e2f4039b43fb62cfb10f1437f0af93da4215cea55f0001949092100015a0a9c7a7b, 0xd598de41cb2c999e685d22d29a232dcd39518cadf001d2717f52444000047511c00000474e1be003ae027c5d8611165ac70d5b0b6591beca18ee78ce4381dc6b8d6f20813800014d2d95e1969f87da3b59cd8380001ef, 0x650d4f1469c6b7a1191b3cd059fda2b8f00009db275bc30d3f2be14d38cbf1c3565bf9823c80004ed93a4bb8c65d6f0c6c6c3da7f8774ae97d33a68dfe9e38111637ea79c72d6386adac5a7b2fc28c6d6fe41ea99e991b8f, 0xb20cdf435a2000d75abd900011e7a084b00db130f360c4d993aeb76abcd2da562e630d75ae800c3190d9bd5e001d0425a20c6f89f32b198f20034ff0ee93d2ba5e37c3c09db23b8c65d6f63618686e3d8cb1eceb1e7156b1, 0xd96b00fa0156e0fe1da0e4da0000080b112003f6723e7ac0b823be4482f7df8ac02f29d5f00157c6f71aa20b0ff18f6580009518e31800c2d9059e6ca00190724346d920034362364fb2000686c46c9332800b458bb17800, 0x1b3633c670002c44817a3a2c59f600e39cea9aae9fe1dd27a574b7dca89f6bdd768bd96cbf778900970141b8efe5490f821cfca6da8ada2001c3888110000480b10207bd1f27501e5e520bd6d9c0b9ef8470d2fc5f23e0, 0xe1dd27a574bc3cecdedbf15ecb894fa926e6f76e3b985aab4ceb9ea0bf72de5abb54c84aac5580002c408749c3da7f8774ae97d33a68dfe9e381116377545e8e71d10d422368bdb7e2b894fa92b8eb542fbcb3e885a33ed1, 0xd38c7f64355d939e738669d959fda2e83da0c59d517a39cfd0073f6da2fb0e8888c9f561f72a27d6fb5eebb45ecb65fbbc4804b80a0dc77f2a405597db96ea4209b335f17aac000162040bd1d101cfd0e73aad16d934e69f, 0xda55600074904ed934ff0e71f8bfade32d62cc70f74ae97d33a68dfe9e381115586adb4aac000658d33306d2000240f78b104ed931538fd3fc3ba4f4ae97879a1e65d05a1ba674d1bfd3c70222d62cb317f5bc64cc71be17, 0x2f2f4120bd64be94f6702e7be11c403f17c8f824b2c00cc05765bf87687d072370ab00000a0660cc0000a08010000198b51da5b4c0074904ed934ff0e71f8bfade32c3dd2ba5f4ce9a37fa78e0445ac598d58cb6c7f0bb51, 0x7c6f70fe20b8e1b500004a8e11c0006b1d70d87688001202c4081efe9209db269fe1ce3f17f5bc6587ba574be99d346ff4f1c088b1bd586c3ae198b2cda785f4e31f69d96e1be79c83b2993b41cffa0da2e46da28f93a80f, 0x1f043a6dc28034068003870340680004a8510a0000903de2c76a3f601c5e8e73aa766f6d7b2e26e6f19bab98190b3db417d15cea4da9a231f48f6a8001620404823e4ea03cbca417adb38173df08e1c0403f17c8f8160015, 0x1c739d53ee516fb5eebb45ecfdde240259c5076c3f97e43e0872a19b7b6400327dadb60006d6e1d93b6b0001625e8e89ce524b56e16d60002c4486d462cea8bd1ce01cfb0e8ec5daafb9513eb7daf75da2f6789008a0bf9, 0x5cf7c238717e2f91f048d5801980aecb7f0ed0fa0e46e1b68000140e21c4000b1021d270f69fe1dd2ba5f4ce9a37fa78e04458ddd517a3a21a8446d9766f6df8ad0057b602fb88796860fa467db2000588902f47458b3ec, 0x6699f21bb3c685951c7800e938c9a881ad95b6400641e938cb0f69fe1dd2ba5f4ce9a37fa78e04458dfa9b4cea99834be7b684d072a67a03596d8e62ac75b676d01a000240588103dfc391f27501e5e5e82417ac94d25ece, 0x30d45f688001620404823e4ea03cbca417adb38173df08e1a442bf17c8f81600157c6f70faa138cb5600004a8cb194000276c9d274ff4ac3d8df8774be99d346ff4f1c088ba9b8fc5fd6f19558ce396b68b51699b67aa335, 0xc52c9d9263bd05563688001627bc4855862cea8bd1ce01cfd9f61d1da2fb891bed7baed17b3c4804505fc9161dc5f6689e8557560000903de2c6ac3f601c5e8e73aa766f6d7b2c86e6f19bab98190ba1b417d15cea4da9aa, 0x7baed17b3c4804505fc9ee22c5f5b81e875eaacd84d11da33c4a38cba46142a97361b11e1ccad0afb6452594db400008a63db2000042634c60005682a95b2b4000276c99c59a335cb595323e556b6d0b4232ec55ac58de38, 0x39c039fb1d10d5b69d9bdb7e2bd96437378cdd5d3b98190ba1b439b2fa470573a936a6aa8b9852d0495c6045be43b6350d80aaf2e0ec1111084b5341d000240589efc535631d97a0d47458b3ec7ec038e73aac6efb891bed, 0x66b9e7ade297618dda5b8486ed0dc1e6c704d6f8c68465d8ab58b24d055631db21c930751f27501e5e520bd6d9c0b9ef8470d2215f8be47c0b000abf8768f8c723dc6e084cfa46583a000480b13de04314d58c778ddd517a, 0x1044488800b440242580066f90f25357e8387825b4b0120240035d687b6800336cb78baf734b63cec36880071e09db2671cb4cd72ded167907717638697ac5d834f6378520e8001627bc480106c99c59a678e1dc3f88b17, 0x324f036dedcdaee5c956dd985308000ad98530800011373b74006bb2544a8003ab62e8915494e9adb70006bb29c538000ca552aa400011448890000ad05528e518000583ec7d8000103ec7d80002d5beb78000584476d800, 0x94c4a9a1cc1e69cd8e0a0e3bbcdeb7a49dbcbf2883bb5d8b2a94edf0000aa94d290001757e2fc00017ce19e026d3e36f00002270ce1800022704e0800984ead8ba24525358aa2a994db70006bb2a855000090756c5f254a3, 0xdb728b70800058174686e00002407dedcdaee5c2fbbadbaed5d584bcb6c5f6f93298b305a19fee69cdab7f37492bf1dd9e059544294aecdbe00056cc598a0035d932264000480fbdb9b5dcb85f775b75dabab09796d8bca2, 0x773b6e6093241d29ab7b43e69cdb9ba49594bf2c16ec0000b05beea000174160d31a600016011135b9400090757b749e4c6dc40005682a94fb7c00090096ed47dedcdaee5f6eedf279b86b7edc000f3f7031734bc38c90fb, 0x34b299a1f34e6dcdd24ee272fb5d20b9032528b728d3984b9e8f2caa5b5fcba4c2000241d584b62fbaa612d547c9076bb97dbbbb0c91a527928a636db984000486ea984b551f241daee5f6e9d65a4eac25e5b62f4a5e03b5, 0x20384dd241daee5c2ff0e62e92c25e5b98483b71343e68f55d8637d8cc6776000121c3825b1798bb6c6bee2adaf01e7ee200005ab6d6d0000b02e8d71ae0004870e096c5e633b5db75be613cf9840018b84bcb6eaf6e6df, 0x2f29d5f00157c6f738fe3bc747d4346c6d3fb1f77ef26bad0f790000202c44800fd9c8f9eb02e08ef9120bdf7e2b00bca757c0055f1bdcc9588f36324c8c215af2138cbbc80000ac778eb77328dde001a5e1bc38d5b77000, 0x4d400192337c31bcc000b10207bc4871fc758ed1f3d001ede520ece7befc5601794eaf58170477c0f900abb42fdafd2196071831de6b7649bbcb21e5b66f92f26322de4000080b112003f6723e7ac0b823be4482f7df8ac0, 0x608ce101616d36c2b035703b7be400016ae15c000016c0d8180001016224007ece47cf58170477c8905efbf15805e53abe002af8dee6f66a01f19d470cae82f7c000cb38b1a86f6000d71a4616dea0000a06e0dc00008a6a, 0x4ea03f673d605c11df03e4482f7df8ac002afe1da0e46e1b5dcb85f486f4199a6ac5b88a4306edeb92310ef8d22a4d016f9967baa430001627bc4801047c5e53a80fd9cf58170477c0f9120bdf7e2b000abf8768391b833d, 0xff18f80000162040f78906ba8f932a4101fb39efbf15805e53abd605c11df03e402aed36bb970bf8b7116f8628abf10d546224c9071dda21b7b6f000194abd57800c5b889ae6f800004532a65000240589ef021a5d1f179, 0x90c0000b572ae4000652bd57a0034bb1990da1b496f6dbccb395f2ae53c01a43b0e05c0f934860000239470300002392f0200004058890dec03f6723e7ac0b823be4482f7df8ac02f29d5f00157c6f7324621674d432ba0b, 0xdbc000080b13de2400080fd9c8f9eb02e08ef9120bdf7e2b00bca757c0055f1bdce3f8dd8ce3bc747d4346c6e41c874fbb4daee5d9164cc8f90391ef390d642d1333c5b889b32bddebbdaab664c91a44ff20e609196b9054, 0x7befc5601794eaf800abe37b8f4121b792c0e3063bcd398ed0bf6bf4dac46d47050002405881047c5e53a80fd9cf58170477c0f9120bdf7e2b000aed772e9944346526483a1cbe53061ce20f040000504308600191f20345, 0xe10000080b112003f6723e7ac0b823be4482f7df8ac02f29d5f00157c6f71e82436f2581c60c779a730a1ed772eccd35690b50d08ba307a1b5c095707001a19a1690659ae7830003de040480b101fb391f3d605c11df2241, 0x7e2b00bca757c0055f1bdce3f8dd8ce3bc747d4346c6d3efe1da0e46e0f41bc97ed7e90cb038c18ef376bb9790d92f2363fdbdb2f2ee58d49b29a3664c918859e3034aad3b82705e0dc1f842044151964007a002000089be, 0x8ef9120bdf7e2b00bca757c0055f1bdce3f8dd8ce3bc747d4346c6d3e00763eef90d8fd9164cb45c19926866bad0c00800c5d86377f06000d5765e16c839632033c90c000f78b11200400080fd9c8f9eb02e08ef9120bdf, 0x5c11df03e4482f7df8ac002afe1da0e46e0f41bca432c0e336bb970bf9972568c6678b7116f5c91c019d691c2cc1149a026152ceb80b83b581b80000683bcf26f09001bbf6d686c46c92430000202c44800fd9c8f9eb02e, 0x6c0d2345a934055437c8001202c4f7810c87a034ba3e2f29d407ece7ac0b823be07c8905efbf1580055fc3b41c8dc1e8379486581c633adeda4999e2dd22a4d016f99662e37c8001627bc08090d01a5d1f1794ea03f673d6, 0x1c7f1d63b645c0384e80e120038fe3ad3fb1e437000007bc5889002003f6723e7ac0b823be4482f7df8ac02f29d5f00157c6f738fe3bc747d4346c6d3efe1da0e46e090f2e63fcaec8a43709d2fa038035d6afbe720e48, 0xd97a0364a5560790f52709d3ed1b3262169dc143d707d0d1d38233c0f4000480b13de0411f1794ea03f673d605c11df03e4482f7df8ac002afe1da0e46e1b5dcbbd0e10811054659001e83d000c2db2b4f5a26ccccf16f0a, 0x1c8dc1e8379486581c66d772e17f52680c86c0f8507ac38c2d052a0ae12d0eb0bbc0d2d0000b10207bc4823e7a003dbca41d9cf7df8ac02f29d5eb02e08ef81f20157685fb5fa432c0e3063bcde3fb1b1de3a0d0f8dee1f5, 0xaeb5d4003870640c80004a8a714c0004a88d118000907541a44023e01e97e40707001a7e5a6c7ddfb6b434b40002c4f7810121b278fec601e0bb6763bc741a11f3d608ef9120bdf7e2b00bca757c0055f1bdc3ebb2dfc3b4, 0x41554ea98000202c4481ef01fb391f3d605c11df22417befc5601794eaf800abe37b9c7f1de3a3ea1a36369f7a0de5da17edaee5f63eefdb4d54407078c6a9496a063b8816231818a60c8275b260f5d582b068f2c1800016, 0xc38d4716e90670ca400008e41c8725e74e47cab92f29e4dca31e000652ca31e63b632ca400363c5dae747b246c3a37838001202c4f7810d488f8bca7501fb39eb02e08ef81f22417befc5600157f0ed072370487c2b3faa0, 0xd9cf7df896071825d129ba7ac0b823be45805e53abe002af8dee71fd3f8dd22319c778eb630683ebbc800ef9d97c2725e46d932d1a1337e0cc1b2dd5368d885a7690659c1d99eb0653cac00800e3f9d194e39c438f18ce1b, 0x53007e6a9050003294c298000d77566aa6bcca4000903de8f920ed772ef4007b7960c4c9074c676bb6eb7ca62d6c18000903de8f920ed772ef4007b7998bb6c6bcc6ada4f0b5bc060c000588101203851f3d001ede520a43, 0xadac14828003de04058890c9596c0782ed9d8ef1d068d8c8f9eb0477c8905efbf15805e53abe002af8dee3d0486de4b038c18ef34e63f8768391b817ed7e94d83479c4cca5af2686b6c4109616b4d315aab561a64173f480, 0x4d0c3e85d6d2649a0000b10207bc4871fc778e98d69f47c5e53a80fd9cf58170477c0f9120bdf7e2b000abf8768391b86d772fc198e673cb7b1f8025fdb592b3610500da5749e4c684a610164d6014fd812f9ade71d07591, 0x136000588103de2411f1794ea03f673d605c11df03e4482f7df8ac002afe1da0e46e1c7f1d63bc98c8b4ae9340490d49806b21b19f1bdc7a0de4b038c18ef34e617ed7e50f6bb97c959b1a133fc9b8b580331a7f884b735e, 0x1216438fe3bc74c6b4f80fd9c8f9eb02e08ef9120bdf7e2b00bca757c0055f1bdc7a090dbc96071831de69cc7f0ed072370daee5c2f805c98c8b4ae9352680a5989b1709a19b31cc9b88da1304dde9a997da860f5c3031da, 0x2c4081ef1208f92080fd9cf7df8ac02f29d5eb02e08ef81f20157689a1af310d195ca402f99680000b562900000480b10208f8bca7501fb39eb02e08ef81f22417befc56001548755232aaa10bab134000020384f78b1, 0x7befc5600157f0ed0723707c6f71e8379486581c66d772e6e912897dd9c7c00e37488c676363bc74c68341f520b6404db37b4412d97b3366cc7316e226ccaf70b5563fc8465a682645c2723b48ded92232e91608152b9001, 0x687cd1e67367ab8df9bbb0c8396524f5dd8d8b96fe1968ed3f0f8010018b99365b650c8f1b1056272d1a7e3fcfcd4d6fadf0002c6895ad2e92d0003656c98d882800162040709ef1208f8bca7501fb39eb02e08ef81f2241, 0x7c631cbf313600f71e6ebf3989cad024d0002c4080903de8f93a80f2f2f4120bd6d9c0b9bced7486f7c23b977e2f91f005f5805800ab8c7c6ed063bdc2fcf34a1ebf3980051070e62eeaf6ea4b09730b2de7960c4f0e3a4d, 0xc9eda1cdb8879675cbe8fa198848fecc1718454fe8003de2c44817a3a2c59f61ce754f715f4015ecf6de2402282fe1fcadf000040f7890162d911f27501e5e400bd0482f5b6702e6f290def8477e2f91f02c02c0055c63b4, 0x78141ddc8b400012a0e09d0000442e82c15a0a84b0960002746a0a894e2d04b0d0af6258000dd15030ec00a80007bc588900205e8e8bf67e8739d5336cf2cd11070edb59a5edbf15ecb894fa926e771dcc2d55ac2e46405f, 0x3d0ebdfb8ab3dc6456aba979771ca829552347ee59d5bd6791dd4c61a0000588902f47458b3ec7ec038e73aa62fc39d8336cb6fb9f6bdd768bd9fbbc4804b80a0bf93dc2adb83cb7526ccc809613a3a45a3cadbb30861800, 0x697b2342e29c6ec673cb3449ab7f2b8d0cffa45a68dd0007bc5889071f0776882766d8a71bb19cf2cd12697a0d47458b3ec7ec038e73aa6c995d1070ecb7d6dd86da697b23431fd7dca8861aea7daf75da03b7e65f57b377, 0x3a3b14350c3766f6df8af65c4a49b9bc66eae9dcc0c85dada1cd97d1f44605711f7526b8da9fd30452e2351a9bc5bd632a6c0b35869b06000174b796f001aecb796f001b7e531a53fa0020eb36cb609db238fda3d6dd86da, 0x12a24c1c0002c4f78900208f93a80f2f2905eb6ce05c90def8477e2f91f02c04fcaa80abf8768f8c723dc6e084cfa54a802000481ef162d8710b6466d8a71bb19cf2cd32ba2062fc3b2dbb0697b6b433aa2f4738073f6, 0x7daf75da2f6789008a0bf93dc45855b7083eea4749b33202d36e6df7f20002541f83e000481ef162cd98ce698025e8421d17ec038e73aa766f6d7b37378cdd5d3b98190da1cd97d1f42b9d49b5355070c118594ce308ac49, 0x186d6dfcbb37b79197b2e25aedcde337574ee60643687365f47d0ae752658dad2c2de66702c1ca5c34cc10bf944dd4006bb332664000b11218a71bb19440c5f87336cd39e5adc0162cea8bd1ce01cfd9f61d10d421224bee, 0x6d0e6cbe8fa23047cfe96b29776a6b8d31ba0019b65b761b69a5ec8d0b8a71bb19cf2cd126b7560da45ba8001207bc58b36cb6ec36d629c6ec6734e79668934bd0840d4745fb00e39cea9b2657440c5f8734bd0cc1b62ea9, 0x6d0e6cbe8fa23047cfe96b29776a6b8d360c000481ef16209e0eb3671fb4714e376339e59a24d5be5e8351d17ec739d522062fc3b2db64eb6ec36d34bd91a1b428ddd8add461b3c682f6df8e915eca49b0b73c42e9dcc0c8, 0xc538dd8ce7966995f2df5b760d2f6d0dd663885adea969a9356fec860c3433f8d0000240f78b166d96dd834bdb4d6f54e29c6ec673cb3449ab7cbd06a3a2fd8e73aa440c5f8768660db15a08c37b6fc57b2926e6e9dcc0c8, 0x2a0000481ef16209e0eb3671fb4714e376339e59a24d5be5e8e8bf639cea9b2657441c3b2df5b761b69a5ec8d0cf6df8af65c4a7d49373b8ee616a2d6172322e5b6873656cbe8fa23f35f6f94b60c00013b6483acd9c7ed1, 0x83acd9c7ed1c538dd8ce796689356f97a0d47458b3ec7ec038e73aa6c995d1070ecb7d6dd86da697b23433067dca8861aea7daf75da03b7e65f57b3773d0ebdfb8ab3dc6456aba979771ca829552347ee59d5bd6791dd4c6, 0x1bacc710b5bd5234345950d8a30dedbea7e2bd9b9bc674ee60643687365f47d0ae23eea4d71b56ea608a5bf99bc1b41342a1860002544c7f20018b9fddbf278d29d560c925ba80005541583000055444ea8003de2c448027, 0x7e2bd94937374e3436fb752ee56cba0ddbd8540006bb2ae374001efe1c5aca58d01a000058dda9ae34c680001207bc5882783acd9c7ed1c538dd8ce796689356f97a0d4745fb00e39cea98b67044196db275b761b69a5ec8, 0xcae935d517a39c039fb1d15be30f153242a0fcdfc17dde8ddc559ee752dc1e59463666402fbb75c058c4b3dd5ecf6c91aa299e3a45a3cadbb30861800162cd126adf2f47458b3ec7ec739d570ed0ccd9b22ea24247c7cbdb, 0xde8ddc770ab3dcea5b83cb28c6cc2fbb75c058deeaf67b648d514cf1ac432bb8a87a855cacc01000ca07727f9a655c000110ba0b0540a8000240f78b171f0759b65b04ed9368f5b760d2f6d686c538dd8ca20cf3c398bb34, 0xd539b19a65749ac59d517a39c039fb2df7d874600aea242ecdedb685ecb21713fb6e62b9cc3a936a61a8a99da34bb4a8220c78cb346f2b1860035d99d33a000480b13de5e8e8adf7ec038e73aa761b6b10b5bd52fcdfc17d, 0x6c9d6ca8671cb4c731d62ac29d7997b54c43a91adb49c939ad93b2165ba3f5434c83a00013b641865432db3666b9c4618006aad5b4e1500002c5c78276c90759b65bda3d6f14bb0c6ed2f6d0c3c7785f16e3490ccc710b5b, 0x766f6e152417ecfc407979581b38170477c8f800abe385400090b907540397b2c86d0dcde339815cb85d49b530c68a8ac2a00009db2150cb7863ade2983ac7f1de17c5b8d1a8b1cc4395da3354c8cc919168083a00314e37, 0x6f2fc4bf2c07bb0a800090d9dbd0078c873129c000903de2c6153f87e6f7c91ecede9124079ce7ec5f626000194050154498920015f891160dbdb53a136c3b8872a199f124000902430a9efbeed9cfb407c2a0002c448010, 0xcaf0ab52680648d0b2369589989b10d58e0fa2f95b44c799a38df0fe35c478cb84704e0e6b0006b7a2dafb44d59130000901630a9ee2df4ea03cfaeced961a6150003de24058c2a7e6fe2263b37b67adb9ca77548f807a41, 0x9b6b84000903de2c7676f77d803dfb00e39c74490aea6d0db9cdbdb7f6bd9680af15ce61d4ae131e688dad235c200352640d00cb593eb9d22d3282800c318a71bc1d04ed93adbb0cb630f20b3c71ec7f1de17c5b8d36931c, 0x7b8b7d3a80f3f887905ece05c1c43fc705c2000080b1120b85d53df47c9d4079797b6904173f108eb01f23e002af8d708001207bc58ece3a203ce700e7ecb85f9bf82fbbd1bb90e1f02acf73a928cedcb1bdd5ecf6d45aa1, 0x18707720b3c71ed9282ae1a178b9a5b2bd8f42c0075bc52c71d863a697b698fec8ca942c00614d38c731c62ed62cbe8280004e30e0ee41678d932de18c5335b38e5a6398eb1561465f415a6e9264f95170cd600024058ae1, 0x51554c0050b9ac09c61c1dc82cf1c7b64c5d7b80534bc6eec193511a58cb5a7e91d398e29600004e30e0ee4167942ef738fc5c02b1bcd6696ec1935116c98ab58b1a6478e34169c68ed171452c0019e72a319a220026b027, 0x4093127441588006bb24c498000b1a665bf0260c6034cc00090162041d53df47c9d4079797b6904173f108eb01f23e002af8eaa0001627bc486d4daac59d517a39cfd96fbee544fb0e8bed7c6ba8870f87e65f66d9e8, 0xa465befede3a26c076fdea2b7818000ca52ea5c001ef16224070d54d9dbddf600f7ec038e71d16c8fddedbc4804b816abee7e6fe0bebed7ba7b87c0ab6e0f2dd49b3a66791dd2f498db7de6d62018e32d30000220b00600c, 0x163905a0b42d2b8a71bb64aa9b38e880fdee1ab629ce01cfdad32f66e6f75e33987dca5c642cf7e2fa9b439b53e5f48f8ae75263cdae065c02f02fc339ccf2c133bfd310cc000903de2c6aa6ce3a203c073dd7dcfc77bbec, 0x1207bc588c383b905c7cd604ed929675b760d2f6d686682d0b4ad0bd390cdffa7b7b8b7d1f27501e5e5e82417ac97d29a1e3d450f67379486515f20c72fcc4de6ebf3989cad516fa1143cc91cc0000445694528a000481ef, 0x9db21cccaf075c7e3be0d8d36342a8660026b02718707720b3c71ed9285d2ceb78a5d8637697b6b433426827333ce47ca9445ade3bc5b8d310d58659a0b5cb61398002966299ad074618276c954f0a1cc6358ece6000, 0xc36ca30d8006c78c9a9da6696d575161b0018c9d834bb4c0034364a6574b0000276c873338e5718707720b3c71fb7b23341c279571bc3363ec6717220657444000276c995e6b0c383b9076d34776191badb23c5d8a9a7d0b, 0x1627bc4817dd960031c9d139cb7dfb00e754c59b275b760c7f20b426eeda05592121cea5fc1b328c7b9b83cb76e17cb1ae05aafadeeaf6ce8a8891dc799ea4074dcb9b6ee8a6bc0d5400058bdbce80005897ac7200317628, 0x62ceab1cbf47ecb7ce73ec3a3aab5fbf37d02b89091f5d4ea5f6b9bce8fc4d129715ebd9642e253f455cc3a7b8e60969d23b962d8adbc0398000253776d0fa1f4000c727396fbf601ceab556cb36a485d4b6e15cfef55000, 0xcc142c0038fe487326b41d04ed931734b761a8f0d638651ac70a34f866002199cc398000e650ba2209db2671caf35861c1dc82cf1c7e376328833066de1cc5e9634268391b27b45d07a2f5634d6898ab58e1beb6c7dd86d0, 0x43c7a8fe6ce05cfe1c41457c8200386d46251c1b82094091c76a854dd800048575daa000254718e2000f7b12624000f78e4da800058bd67ac0004800fda200058a75d54000483dca2200320b3c6c8cb5b0e71c8d8858cc4c, 0x710f8c9091f5d417db436e57ce6f3a3f17d4fec8e46a15c2bc22bcd74fbe4d698559eeddea407dacaecbbf0b4ed75aeb00016375aeb0003de33f85800020240666f90002c5f53ea0007bf7bef2001b6a88adf47daab68bd6, 0xce8ebd5128a36136f8610caee2a1ea0bf0007bc6b70c001553676f27d9b44e73f601c7476d34b242ba9b439bde99d1fd91c5ecb88570af752f34c7acfa46674cccada4c2fc5f800aa9b3b793ecda2739fb00e110745b23f8, 0x7dca89750f85c0dc1dbbdd7e7b2d452f66ef36dd78abe18432bb9b07522a0d9bd417e00008090092124000b1767c340034b6b7bb2aa6ceda2739fb00e3a22fdf9ecbde8ddc7c0ab3dc735d4b70796edde31b30be58d7b2e0, 0xb41680002a242ecca371577a73de205a156eb42d000054518643fa74aec4bf1cf5ecf18e780002c0a95f82d1222c1b536f742518a3bfa2f08fc55bade2a001a5b5bdd9553676f27d9b44e73f601c7445fb8be1adb82f849, 0x35463c57af6730b3d7452674a000138c383b9059e38fe487326b364867d6dd86da697b233fe866839031be2aa17ae741e916b7b49a6621c4d9c7306ecaa9b3b6886abac2fd5f21e242169f99cf0002c44805a0b400065014, 0xe11c5d2800aa9b38e8ed101cfd9d2bb16eeda0559211f0459d4bf828c7b9db9637babdb3a28a557375d2800aa9b3b689ce7ec03b659b5242ea5b70ae7f6ec400554d9dbc9f66d139cfd8e8ebf7e6fa0571215d4ea5cde74, 0x7d82fdfc3887c64848faea0beda1b72be7379d1f8bea762fec8e29f8d42bc22b9874fbe4d698559eeddea44680fb595d9772dfc2d3b5ce17e002aa6ceda22fd5f21e242169f98bf000e9688adfd55b450f1fc427b3817085, 0x108745fc388242ba9b436e736fc5d8bfb8d42bc22ba730a6a60e3bd000e3f920276c90cfade26c4230e0ee416787326b3b0db4d2f6467fd0cd072063774ba0a85eb9d23b4da66eccc1553671d1da3bc8356c5110039fb1ce, 0x36617cb1af65c19d15128a9b7c3086577150f51fd000aa9b3b793ecda2739fb00e0d4745d81215d4da1cdef4ce8fed7b2c85c42b857ba9730e9cc7acfa465bccd5f08385a1fd0003de5a0b4000aa9b3b793ecda2739fb00e, 0x77afe9c5f0d6dc17c24bee544ba87c2e06e0f75f9ecb5ecddcf43af156a28d83a99b66cf8610caee2a1ea3fa001553676d139cfd8071d1c82ec36d686682cb74162143cfe9f9ecbde8ddc7c0ab3dc735d4b70796edde31af, 0x867d6dd86da697b233fe866839031b8bfd07a2f5632dd63a09fd5115be8fb556d1482878fe6ce05c90dfc1457be200386d47e31c1b82c04fcaa902dcea942fc000103e973800621761553671d1da3bc83508401cfd8e73ec, 0x59eede536d65763d1434eadd80013dd115be8fb556d17a0f590f1ea3f9b38173797f0515f20800e0feb6a3108e0dc098a058a75b4b55d6000242b6d6d0007bd883100007bcbf3fa00073c138c383b9059e38fe487326b364, 0x5d4da1cdef4ce8fec8c2f65c42b857ba979a63d679fda47c54b7dfde2e000f7d13e2a002aa6cede4fb3689ce7ec038e8b2d6b7ab1b23f8710f8c9091f5d417db436e57ce6f3a3f17f6462350ae15e115d4bcd74fbe4d498f, 0xe195dc81dde1507f4b50bf001b6aeb554d9dbc9f66d139cfd8071d143dc5df9ecbde8ddc7c0ab3dc735d4b70796edde305f2c6bd970674544a2a6df0caee40eef0a83fa5ab8b800aa9b3b793ecda2739fb00e3a3b689091f, 0x18707720b3c71fc90e64d66c90cfadbb0db4d2f6467fd0cd0720637638c685fb5bd07a2f12eac65ad134166063375aaa6ce3a3b477900e7ec739f66ece2ee2f86b6e0be125f72a25d43e1703707e7b2dbb9e8156a29d4cdb, 0xda2739fb00e3a2ec1f9ecbde8ddc8b0ab3dc735d4b7076ef18b1af6ce8a8891aab9a3c2ee95d060bc5c00554d9dbc9f66d139cfd8071d1760e2f86b6e092fb9511235d4459b83f3d967a155cd1e1774ae8305bac000e7827, 0xbee99b436e7379d1f8848762fed7b2c808a2b857ba9730e9cd52e830b45eeb000aa9b3b793ecda2739fb00e3a2ec2eb717242ba9b439bde99d1fdaf6590b88570af752e61d39aa5d145cb45f2be0c16eb000bac87aaa6ce, 0xe487326b364867d6dd86da697b233fe866838dce78bfce39198cb1f44198334b17898d1345dd617e002eb5115be8fb556d143c84f6702e7f051434885da9195b85cebac002aa6ce3a3b477900e7ec739f65d67f0e2090aea]
private def c_0_2 : List Nat := [0x5be8fb556d12f2f4120bd64be878f5143d9cde521bf8710515f20c77f5b5189b1279bafdb80124e473d0b44c2de4fa8793e0002428844c0002c6d52160000410b1cf0000407081202400008812024000138c383b9059e38f, 0x796f18d985f5ecb65705333ceee820daa8cc7c6eb00012131ad5000aa9b3b793ecda2739fb00e3a2d932be41682fe1c43e324247d7505f52eda1b739bce8fc5703b17f6bd94f8ae15eea5e698f59f81a878006c8ffd3dd11, 0x23eba9b439bce8fa9fd91c15c2bf8bbcd393c8967d8d44a911255c690a098e48001c2929250001c2911220001c289512800020797910001213378b800aa9b3b689ce7ec039fa364c2995da0bf3d97bd1bb8f81567b8e6ba9, 0x7e7b2d7b377156ea4d9d333ce1062dc7825a4f8000271870766b641678e3f921ccc80d9219f5b761b69a5e86683b234a8bfcaf4171be7fa17ae74893ea1f553676f27d9b44e73f601cfd04406a3a2d334c660da6862eb121, 0x4fcaaae71c9a9484800010424724000276c82ff2bd0518707720b3c71fc90e64d6867d6dd86da697b233fe86683a5720637a17ae748b4cd304faaa6ce3a3b47796c57e8039fb1ce7d943ce4b8be1adb82fbee5d4b816abdd, 0x753c0cd9f29a67ca820f2b8bc22285800aa9b3b793ecda2739fb00e3a2d932bb8be1adb82fbee5d43e1702d57bafcf65af66ee2add49b3a6679ddd5aa78049a85800a22b7d1f6aada29050f6ce486fe0a2bdfda8fc5b82c0, 0xd97bd1bb8f81567b8e6ba9796f18d985f5ecb65705333ceee820daa8b67c496c603e2002aa6cede4fb3689ce7ec039fa1d1db4d2f43724c6ed91c5f0d6dd42c2fbee5d5c8390ae05aaf75f9ecbe46bd9bbf0275e2af931b0, 0xd9c74768ef20d5b14073f639cfb2859f124247d7511b6d0fb5cdef4ce8fc5fda975eca7c570af752e60c7acfc0cb802fbcbdf2864e4b8c9984549f0001213326600015b33266000aa9b3b689ce7ec039fa364c2995da0bf3, 0x7e2fed4b9185eca7c570af752e60c7acfc0cb802fbcbdf3739c64111da7c4000276c82ff2bd0518707720b3c71fc90e64d6867d6dd86da697b233fe86683a5720637c438989f6b1d04e9741e8bd58d1109660d319eaaa50f, 0xde41ab62bf401cfd8e73ec3e2e2f86b6e0befb9752e05aaf75f9ecb5ecddc55ba93674ccf38418b71e0969f1001553676f27d9b44e73f601db69adeac10874720b416c995d9e68365ba090a1f124247d753687dae6f7a674, 0xd55b44bcbd0482f592fa1e3d5b39bca437f0e20a2be47be31dfd6d4626c41f8bcdd7edc16027e54a049395ce39285aa4309413b545f8003dec2584800c82cf1ade8bdb5ab1a2660632d934c683caed074ad54dd9b38e8ed1, 0x486fe1c41457c81a4400c77f5b5189c6379bafdb81310249ca2313e30213a1e9f10002c6d013e00135a0e8276c90cfadbb0db4e3da5e861879059e7243999031bec8cfe2ff2bd0527cd6f41e8bd58cb7589f17ff4456fa3e, 0x7e8745d83f87104857505f6d0db9cde747e2b81d8bfb5ecb22350ae15e115d4ba730d454b792f3437c3302f8bfb5ad3945b000040ea272000d918d657760ffd3dd115be8fb556d12f2005e82417ac97cfaa1e3d5b3817379, 0xaa9b3b793ecda2739fb00e7e874720bb0db4d2f43341635919b265724247d75368737bd33a3f17f6bd9642e253e2b857ba979a61a8a96f33a66af82f8bfab328d516236b99ea1772b76e173000aa9b3b793ecda2739fb00e, 0x99efcf65c015edc30865776eeebc540ab360f51d49b317e001b231acaf16eaa6ceda2739fb00e3a2ec1a5a1e5ccfcf65c01de8ddc770ab3dc735d4b70796edde31b335e17cb1af65c19d15112399fc3086577150f5173000, 0xd59aa69e3980018e31ace630c000276c8e3c61c1dc82cf26b72439990219f5b760d2f6d0bfc7785f16e3463595f38ed2d73ac3531f1aa9b38e8ed1de4039fb1ce7d916d7338be1adb82f8497dca8891aea1dcb81b83dd, 0x8f00020eb63c650cc0063ac76ca377401cb70740032b666e3e00800e3f8ef1d677cf0c69c780017f7bb1ae29c7430f0b827ce59cf2c3363e395f1fb3a5cd92173000c53d75916476910ab20e57674b9800629eba732151f1, 0x61bd0493f22bee84db1b5288df35f23b750eb4260ab7bcf98309780c20037a394125359cb3a3742518b138e6ee8f51fbda7582a849000d9ae49b8b9405ae244936a36ee866b3686dc51049000564d84ab91a9ac00048449, 0x54e51000554d9db45fb1cede4fb0e8aead96ddc55ba97e6fbb109572b32b5ea1a71240004802d05a000568160283282505c7669d416abf1bc3882636e0c3010183de242e71c6af605a0035decd728dd35e6bd6deda816b89, 0xd9db44e73f6de4fb0e8f0d5d5b2c073ee7d62ff1adeec538e9b70ee246e2c2ff5dc5b85f5d0276aad4dec2e054533e3c6b3db5c3086577cb00b732e861517418d6825f040c49330c82511a16532be002ef6d250da9a684d2, 0x335b6e56a3f0000a9d91b7000041f81b6000128da9b50000b0583997fbc0464386152395e739643c6d400554d9dbc9f66d139cfd8071d1717c3424aea6e0fcf6595f3d0588005eec538ebae8bfc6a57f4f35485457c00554, 0xc43553676f27d9b44e73f601c74490aea236da37a674736fed7b2c815e2b9d3ba930d454d019a95b45f612a70018a7aebd8db4d4dab554d9db44e73f60befdde5af6590b88da9b6df2865b46f474e6df659862374578b9a0, 0xc438999864168594d0e23f5c0a9df9ecb6ee7b8e6b7076ef195faf6ce8dbc00629ebaf62aa6ceda2b836d3536adbc9f61ce7ec038e8bee246ba9513ed7d63ba67f0c2195dc815d0150be0a22bf0000b0811020018a7aee26, 0xde8ddc770ab3dc735d4b70796edde31630bebd9f5ae0ce848d514cfe18432bb903ba02a17c092288cc1b880017f7bb1ae29c7430f16e17cb6d4faebd8db59971f96243d91b436b36ad9ceaa6ceda2739fb00e3a3ae813b5a, 0x5ecfc490bed6a7b6b4335601d8dd98361da646f20dfdd69a3795c9d52e2db1e1136ea3408980017f7bb1ae29c7430db7e71c5b85f2db53ebaf636d665c7e5890f646d66d5b39d54d9dbc9f66d139cfd8071d1d7409df9ecb, 0xc8d55090b68d9db472def27d8739fb1d15d59d1713565ed454cd39b15ee9cd03d82dee61f8a9f7dbb69a980e2278ca8d0c2599276fedb2144898ead7b4b4288000114b496800554d9db471fe5bde4fb0e73f63a2bab3a2e2, 0x7ec039fa1d117f7bb1ae29c7430faee2dc2e09f2de736acd4dec6b3db59971fe462c4879b7e716e248575368de99d1fdaf6590b88573a930d454b799abe0be0670a2ab0a9e8beac0be0f1bec1c09a288003870780f00063f, 0x590bdb7a0a2ebb8b70b8277610ab4f6585c5454b79a03357c17c0ce2279c5c7b5a438c5f10a3f226001d8554d9db47793ec39cfd8e8aeace8bda8a96f01cfd19b6d2bfba996651aa2c46c5f49d226002aa6cede4fb3689ce, 0x5ecb20578ae74ee61d49865c54548996f340a9ef835a5f19c59b6d2bfab316751ad3f8f383f2b2260005fdeec6b8a71d0c3ccb91aaa05f797be5c61216d1b3b68bf62c4039fd8ae75261b793ec39c745756747362bdcc3a7, 0x78c58c2faf67d6b833a12354533f8610caee40ee80a85f024998641288d0b299130002fef7635c538e861e2dc2fd74e642ad3cd4dd86daccb91b59e582c428aaa6cede4fb3689ce7ec038e8e3704e48575368de99d1cdbfb, 0x4ecdb39144d67995986216b4d833514400100599632288002aa6cede4fb3689ce7ec038e88bfbdd8d714e3a187d7716e17d7409cb121e398ec21569ecb0d4f6d6b3ccba1b231137e7b2f7a3771dc2acf71cd752dc1e5bb7, 0x54e0002542647e00069eeadcb5fd130003de3706e00070e1d83b0000281c839000c7785d94632c43074b1162000d31e662ed0c589afb60cb7a918e66a66ccb36965f6a858800343695d07139620017bb14e3a639d77168bf, 0x12a113740007bc2b8570007bd7f2fe00017db79e06e24fcff3d46e83f1b7800120dd1ba00015b329ba000120dc5b880099b441dab71000dbe9b1726de0002e9722e40035d9722e400058e0f6de0006e0f61483011323f, 0xed1e59d6486b5b45fb1cede4fb0e8aead96ddc55ba97e67a0073ee7babd9f58496e03b82fbf454e55caca866debf82bb746f80c46989c1f83fb755bcbb6f51c623029e6967aa3000038518230000e1c1883100012a18b7c, 0x7d8039c58496e0739fb1d1e1aba9f9ecb3d057ef7629c7448c2fb6ec6fd745fe35c5b85c13e5bd3cc732be3f674c8992144c83921a8b5a692d23191628f39ab45e47d07a320087205ab9f52a30e1d934af800645a5eaa6ce, 0x55c000652ae54e0019d286d7287b14f5dc65921ad63a649553676d139cfd8071d1c6e485f9ecb6ee2acf71cd752f2ddbbc62c6bd975e74246185186a5460000480610c20005681409418430800e1d93543000aa9b3b68ef2, 0xc538e9f6beece8b20e8b9bde4fa9f8e4854e1d83975dc82d47194016931e5f61ce01d8dc2f8498d4b9ddb845b78a8ccaaae4f2badb7cda2d43d9c4b71612e24000b1bbae240005f3864da771e06de000254515d600070a21, 0x22795f1fb3a644c90a2697c83921ab3516b4d274f15fc6458b3534843c87200872c8fa3345a306d0fb77a6cb7f6fb8878ae736ea45798674ee25e5ef941a809c638e1fc2880009071ae38000ad98ee3400010404808006d1, 0x6dfb664f5879b8ee87b7172c40002f9e428857c0013c38f3bca20001442fef7635c538e861e2dc2e09d98351c8244f2be3f67444c00629ebb16e1569e226002aa6ceda2739fb00e3a22fef7635c538e861f5dc5b85c138a2, 0x2de682f851a5f0b32d90a20017bb14f5dc438cb1d554144fe090b6817f8d7676d17ecdb8073fb15cea4c31d157ce202fef27d8739753f174c12022ef976ee6c57e74590fa9f18c3c6f8b5aeaa75ced7db05bc55c9dec195f, 0xcd5995b00a20002ff59deec538eaaa0a27f0485b4635d9db45fb36e01cfec573a930c7455f3880bfbc9f61ce5d4fc5d304808bbe5dbe747362bdcc3a7590bd9d8be3187d7716e172c59971f9cc7610ab4f2e053f16e8aa8c, 0x6ada7809000cd4b01fc6d46e0e2320b566905893165bd168c1462934045a97f2f8aa1410fc972265584fc800194a3946000163679180003dec2cb1000cb70ddec1130002ff59deec6b8a71d0c3eba09c89e211459c5ad646, 0x3e2ec34f4860240005fdeec6b8a71d0c3c5bd7619e656bed83353246ba44d9b2e6144b7c00a3e4cac8b4beaaa22879c43d07ac7a920979da2ffd218c779a049bcece28afeb5fbdf7e2f90faa7b287acf0b827caeceb209f9, 0x1454456feaa43cfe368ece47c5176a3707a0de5fd63a0d20b85fe353ea9ef598c3c2e09f10812c7f918e61f16b4ec34f6714be20000c63262826231f93021b21e81200012a341f90017bb14f5dc438cb1d0bfc6b85c091cc, 0x3999959d6dacafa78f88120018a7aebb0d66cc320b617f1b476723e28bb51b83d06f2feb5f8691878fcf8e9edb497c406868c6d092b931d2b94f82c460025b0c0cff3980002e96c2d80035d96c2d80017362dbdd8a7aec33, 0xce39ddad52ccd4d812b80017f8600965b63f9cb4f027144cc1a81ccc82ce98e6713e200198361c838a99d1cc0002ff596b36c6288000bf04f85f16deec6b8a7aee3a186b9a19eb31449ee88adfd54878fa812660d4720bb0, 0xd9d446aa28e000ddb14e3763efe13123eda2a33675ce28adc36a28c001c391f6aada2f4125a53d9c0baaa0890f144646a170c87e54600071017dfc37663ec59d563901cfd96f9ce59cfb0e8bb45d4a35f8ed84c40019231c, 0x6ecb3b1c9d162cfb0e72df7ecea890aea7dafc546ed654e0031c9d139cb7dfb3aacd4d8364686e1d87c2fbf77faf88dabcb5ae0ad493687dbbe6e16cb7dce30db8b67363b4d711883d37042154d4d2b48ca93001aab68a1e, 0x598fcf65b8be1adb9f71e852aac88d5c29ca940698fcbd3c5d7eb0840c7dd732cc0002c6b52e6000a3b1c9ce5befd8073aa6699a9b06866ecb3953bf3d97bd1bb91a156735d4bc6320bda951aca4ab6b6152295a68166000, 0xe1c09d9d3f3d97bd1bb91a1567b9d4bcb28c17ddbace5aa58deeaf6ce8a55595c29cb729280fc3c1c5d2800051d8e4e8b167d87396fbf601cea813b5ac3e2fdbb32bd66d34096726699a9b06c8d0dc399d65a526b396aaa7, 0x668ddb3570e656d8359e86d90a31473167558e4073f65be739f61d10d4b31280f9242ba953b686dcfb73a3f1736ff5fda8d5aea488c2ed9b9729191541ba8cceaacc00004519a33000a3b1c9d139cb7dfb00e7542fd95eb3, 0xce58dcf8e32c4295d6635469385324b3a6b4c9d90e1fcd59f74732d699ac8f880004f96f0c01263f8a4f8e32c4295c5fe72d3cb3338e1466ab856600076009f2de18024c7f149f1c658852be3717f9cb4f33a6b59071261f, 0xd902ff59e7266809dad66a6ecc5f872501f2485752a76d0db9f6e747e2e6dfebfb51ab5d491185db372e52322a8375199d54a0002d332beb0b9800027144731660007b0d2fa4bb8c6495c0001217e09f2de18d3cc7f14e5a, 0xc3f9a97362fd67b23436295198df1928e7558e4073f65be738e886a4a0a4d672a77e7b2f7a3772342acf73a9320519db9637babdb3a3af52aac8d64e5a4a34f615e995a5d12800051d8e4e8b167d87396fbf601ceab43012, 0x6ee468559ee752f2ca305f76eb54b1bdd5ed9d14aab29cb7287e1e0e2f56cff0fc0007c5ec6da4af9971701263e9412800017f9c928671c54cb597eb34a00005fe723e3969ab2ccc42f636d01204eceb20b346edc398bb5a, 0x88d4c4b796cc0aa4c0034151cc59d563901cfd96f9ce7d87447e1215d4da1b76f4ce8fc5cdbfb5ecb5d490ae15eea5cc1ae5db4c6e516c3248cf05a8c1b23f0003c57a8ee54600051d8e4e89ce5befd8073aa682fcf65ef4, 0x5d5504487828b4464c6d442e291734323fc3ef8bb0b00012a3bae6000e202fbf86ad8a71bbd8db495f433167558e4073f65be7396aae07d8744356c5242ba9b436ece8fc5cdbb17f6bda350ae15e115d4ba7730614d72ed, 0x18a71bbd8db495f433417f0e2149a3ed55b45e8241d9c0b9bca437bf5504487828afc688bfada8b013f2176e0b9ae712aa98e24ad39200012a2d38900095f17629c64f636d686683b207e3f8710a4d1f6aada2f4129ece, 0x52aaca728d31f77a4ba2fd612dd6fc5eb598001476393a2c59f61ce5befd8073aa62fc3b6d686682d5b208f9242ba9b436ede8e6f3a3f17f6bd96ba9253e2b857ba979a6b976d312d864b058d95fac25465d849252c5a394, 0x6eadd074b990002fd286733e2f636d257d0cd0717629ccbacc09027cb4d5966641c438c99a671ceed6b8761f616e49473167558e4073f65be739f61d1728fcf65ef46ee468559ee752f2cc81460beedd6aae02c6f757b674, 0xce8fc74ebfb5aea494fb4d15f71dcc2e00762f02fc1b7963b77cb8c7280031728ec721a8e89ce5befd8073aac538cb1bb19441c3b433417e7b2f7a3772342acf73a96e0640a33b72c6f757b67452aaca728d31f77a4ba057, 0xd7e8c13a3920007bd80300000c59d56397ecb7ce72d55c0fb0e8aea7e2a494fdc7732000f8a57c5d8a719637024b318ca20e1c2fd286737b1b6b436c8ccbacd473167558e4073f65be739f61d10d4e6490aea728da1b739b, 0x7ac94d2fece05cde43c14508f259fd3007c814b5fa304e83f0000bf3e295f59a50ce6cb717629c6e04966319441c39ec6dad0db21ca3f8710e482fe9d69ae651f6d1002f41eb2534bfb38173790f051423c967f4c01f2052, 0x7a0905eb2534bfb3817243aa82243c3ffa2325863a17073639731d83b0001c38390720005f9f14afacd286737b1b6b32e2104ed6b0fb2dc5d8a719637024b318ca20e1da1b643921f8c2dfc388d3a17da6b9947db4400bd0, 0x7e7b2ee391a3d0a75164e51a6272f4d7e60e270000e14588b0000b1788e500028ec72744e72df01cea9aab565ecb5db9bdd73129df72a4190fcdf8b9b73243d4905fb8ef2c1def9836e3076b0b000d59a0ea147daab68979, 0x3d0aca728d3bd3791838fc0007c52be2ec538cb10e37024b318ca20e1c2fd286737b1b6b43341d91997598276b587d968fcc82d59aae9dcbe761473167558e4073f65be739f61d10d4c2f3a3947eefb9752955aab81f6beb, 0xaa82243c14510144645ed442e18db81f9b9c270006dad0cd05473aac72fd96f9ce3a23f33a3f15ecb5d4937373129d76dca1ba8ce98d8f3256b9e28fc000a3b1c9d162cfb0e72df7ec039d53417dcba94aaa27dafcf6591a, 0xd59aae7e1f80005f8273e2f636d257d6799528673138731ab350d3a270001f14af8bb14e37024b318ca20e1c2fd286737b1b6b43341d9199759e3213854315614c82d35c969dc2a3f1fc29347daab688014a697f6702e, 0x7e8eab3f361d21a576d68673246c9085f7eef89b7388796b894929f4388677cdc76e2e301c0b80af0c10e0000280e01c0007b1b692bec8cfcd8741345d2ba191f6d17a0f5929a5fd9c0bb82d540fe11d094967c9a2c279f1, 0xc9f9a510682d2ba1b5d027c558c1ad1f162ceab1c80e7ecb7ce71d1438fcdfc6cbde8ddc5590e3dcea5b83cb28c6bc2fbb75aab80b1beb7babdb3a2a2b8e941484cfb963a5dd4db6ea534f88001949f528000c72744e72df, 0x7f1b2f7a377156438f73a96e0f2ca31af0beedd6aae02c6fadeeaf6ce848d514cfb8e3b47481d71936ca794d8b3140368e90003280a01d03a0012be2ec538dc0965a632271ec6dad919f87e0bf63f9cf4eeb36c3a4198d53, 0x2364857505f7eef89b42be7d4f2dbeaf6590b894929f7626db7cdc774ee30dbad30702e0d15cb861454ad8260da1f0c14520da001ec6da4afb233f629c6fb431c9d139cb7dfb00e754c598c8fc6c3a4198d53c9fa57433f3, 0x1ae83c001ef1207c4f8800e82d7711f5dc4d1e48c0d87f15d50a1f1000041078e9000270093d8db495f640bfd66d87480fcc5d8a71be95d0daeb2d67ed3ac658fb31ce754f279f1da0c59d56397e8fd96f9ce7d874474b99, 0xc148700006dc73b1409257c5c1a8e8b167d87396fbf601cea9ec6da1382ff59b61d04d17566c8d203f314e37d7446c90aea6d0db9cdbf1762fec578ae74eea4d144630ae30228ed8d4e21e5dce4330482bb711d33336a9f1, 0x2e0c261c27d4bcbbde6a0f0002fd2beb37526bc36ec50258b83509c7b1b6b64361d203f314e37d2a09c2b888d689f4f1aef79aa4d698c06e2a309f9e3000969372cc5a60002547f59800070a475260010e5302d89f4000b1, 0x41e0003689c024f636d257d902ff59b61d203f317629c6fa57433167558e4073f65be739f61d10d5b1507bf37f1b2f7a377156438f73a913adc1e594635e3b78585f76ee316a9637babdb3a3af544614f1c4b12848e1d5d0, 0x8e90df8f05da8f916027e54a5b1b8303b9d520989dc4151027a67b06c7700038706c0d8000104148280006d138049ec6da4afb207e62ec538dd07a3ed55b4547241d9cfe121bdfaa8515f8d11da8b013f2a5416dc2a45ce, 0xb9c865c60ed82415c44371d4c3a6666d53e235d5a0005beea9b43b17e2fb55f3610bf1a96a845df2615dbc465685be725b51a6978003617b1b692bec81f9a57436ce05c5971cb797be2011f6aa2f2a3b3a2414a697dfc145, 0x7e6fe37a44b1dc2760390c5a60000909c17e95f59e2ec538dc36a0f7b1b6b640fccb0cc3209dcde4fb3689ce5befd8073aad8a1a8e8b61d05a434ae86d7446c90aea6d0db9f6b9bce8fc5fda975c4a7c57ba74bce21e5ef9, 0x24f636d257d902ff59b61d203f317629c6fa574320fc2b961986413b87476886ad8aea8073f65be7395a3f37f1b2f7a3771567b9d4b70796518d785f76eb54b1bdd5ed9d1d79e3544b4cb4185295741c670c1da274ee000, 0x515905baf0b1290e9c94db53a54e1c52b458968b612bcf5ad15a14f388c26a192b000384081c438800386577ba10e0a9b920002760390c6ea001b0a0f1daf344eaefe194c15a16c61600058e04568000708aa41e0003689c, 0x1b44e72df7ec039d506dd8a0492be2e0d5bc8e889c3b98fdec6dad902ff59b61d203f314e37d2ba19f9bf8d97bd1bb8ab3dcea5b83cb28c6bc2fbb75aab80b1beb7babdb3a3af3c6c2dc6185896b4c91b1cc2b9cd980f8, 0x24f636d6c8d218bb14e37d7474768ef20d5b15d500e7ecb7ce73ec25646c90aea6d0db9cdbfb15ee9ca7b88797be6e72197183b609057110dc7530e9999b54f88d7256001ec3f153fb692bec8d2ba19490fc0be9797014f, 0x242ff3967363e4ac0009c024f636d257d91a57430bfd66d874806d3b84af6702e2cb8e5bcbdfaa88fb5517951d9d1ffa7ba2290529a5f28a11ca1a43e0afe86396cd7ef353a26da11434d006d0001b44e0bf4afacdb0e82, 0xac2244020b88d8572c1816341b21ee530021b00062ec538fe840c32d989444b05409b544480016368c448007b08f92fe95db495f43253aa9445476aa11285d969f9c7e19831863000d3440615cb018d96c8bca600431800, 0xc55b4031800c72a39c4257c5d8a436e327b0270096dad903f3673df47c905f8ac04878dd3f3f828bb51b85ce54b521031656f24c5fd6bf4e80bb3a0477c95513deaaa2250d2fe95d0c94f108bfd6609f4135a6bd8a8349f9, 0x90ec5fdaf6590a494fec508a2bdd398588c5bcd012db6b469fcc636027802b86c89857c44800020384dc06c00095f1712b0db88714e37024f636d6c817facc4e027d9c0bb1ca3e51cfe0a2ed46e173831e820d8d6b3f69d, 0x754747191215d4da1b76f47e2fec92a9253e2be2315f6dee9cb79a0b6afe580857898494000103a453c006f27d9b44e72df7ec039d5257c5c1a8e8e29c658ddec6dad0db21fc388242ba82fba66d0db9cde747e2e656aae0, 0xd815c4468d3a4770e69e33c04d93e9f200078d809f238fc88afd792d078c000b1aec7c8000b1ae678c002ccaee9684ed96e16770000103e4748006c57b1b442fae0db495f432d57e98bb14e3729e1b3793ec39cb7dfb00e, 0x3c67f9b8c7b14820a40882000e1c4108200017cf01364fa9f4005ce6e01b0ba0d960edd076f0b7195e0fca5a874978000102487e4006d139cea9fb2dfd96039bbbf3de82add49d1b9c519db9637babd9d7bcb0bedc1fa14f, 0x1047344100017fae80909c7b1b692bec8d2b8bb14e371f81b7190630d5a4310827d04d6b15089da3a19d55ce79617d6aec56e0494f91ce7ecb7f6580e6eefcf7a0ab752744a33b72c6f757b3af7e853c3635ed5877133a7d, 0x4b478c4100002078cf18006e4494e11e300005ad6125000f6031ed17540492be2ec538dee73cb0beb804e6dad91a57432d56e0fd0a786c1f81b74862104fa09ad62a1127396fbf601c1ab190bfd75b1492ecb6ee7c92f1dc, 0xc4209f4135ac54225af6acde4fb3689ce5befd8073f475474717629c658df430bfd677383614f6e0f2c2fae0104c633f69d732fcf65ef46ee2ac873a928cedcb1bdd5ed9d091aa299e3b785b8cba07e4b830860b3b1b7ed5, 0x1ae7c4d00006e1a182fad55befd8073aa7e7b2f7a377156ea4a33b72c6f757b27d3e471c74ed54bd3306b8d88f2360001ef1b0360000a4180f250e3014bc001b8c4c180c050e1f20000484e3d8db495f646951f81b431e90, 0xd2a3f036e90c4209f4135ac54227793ec01c125b805f5c0209af6ac39cb7dfb3aac5c1a8e8e29c658df430bfd67ae86c1215d4e65b436ede99d1f8ec57f68517b2c88d42bc22ba77306162316f3417c28d70b1847825e6d5, 0x3a38a71963717e17c24ae06e0680ba0d90aec1cf8e74728fb9751237dafcf65b74156ebcf40ede163b84a3a97197430a98503e54e1d4384b4680002df01cea97b2c86e77c1d3ca72d0fe4f88000c7b440909c7b1b692bec8, 0xc64f60ba0d90aec1dfcc123e26181dae2c2ba705e209820978000e101a0340002c022034068000947c8f90001caf390f1f20000484e3d8db495f646951f81b431e90c4209f4135ac54227793ecda27396fbf601ceab1706a, 0x72897b7cb8cc538df793ec5befd8e8bf35d4485cd8ed590bd806bcd01c1ab5983b5c5a731f8c3c2ab745e5f58205a098c461780037cb8cc538df793ecda2ea8e72df7ec744db3a728efcd751217363b75f80d79afa0db86a, 0x3e25a0c35f5be18546103f1aa14a0941039e82746dc70702e21800d000b217b629c65454b799d3e34681f9f10002fc09257c5c271ec6dad903f036863d2188413e826b58ab4a889105b45d51a0796e2ce71b674e51f5f9cd, 0xde4fb3689ce5befd8073f47540492be2e0d474436e21138f636d6c81f98a71be95d0c2ff59827d21a09ad62a112208d03977167c9e5b7ddae6db7ca9253ee9dc61b728fafdf9be839a03490aea728f35cdaf65903b52f0bc, 0x30a605c60451db1a9e58b8beb7c1838890018bb14e37b9da194922062eb7dfb2c6585701120b8820efc98e60a3a3e4c90b4170002bb8822053c65699a170001d8c46a346689794f1670404110295a2240002c20e20800063, 0xe17755574384b841c929710000452c1070000b02e8d41a8000f7971178000b414aba1755838b80008818badf7ec039fa3aa4af8bb14e32c6ef636d2f65c4dcdeebc674ee61f70c85dbc35f8b68736a7f658ae7526b844968, 0x3227c66a89627e03400090ade7c4003f33dcdc314e32c6f741572504ee772dadc0026c0469deb3a72ccff1d23e2770000b1ac87c4000e102004c0980002204c0980013b34ebb90355d0e0ce99995a680000bc60e3518289d, 0xda3bc8353aa01cfd96f9ce7d803596e3fc8d94da6b5a632c7f4ee1544193f62b171139d1ca3f77dcba830aa25aab81f6beb7c6fcf6591a1567b9d79e8752dc1e5ab21705c4d070b1cf740ee2504eebf6dadc0bbcc04699d3, 0x17e09f59e2b1458871935a6578a8368890019df3c31a0da00006e1825604b2db1f17fa784e0270c7acd97e46ce2289ad6210c600196b4dc7e18c0009c0242fc13bd8db495f176b3d91a1b14e95c6e3f036e21c644ac319d1, 0x27e0031c9d162cfb0e72df7ec039d53ee5d4a2c73bed7ba3e17b4dd7efb09675c527e000652ac1ce00314e37ca79dd93b21e1dc3f3ee8dc9fc45a6718709addc1383170003156716382880009c0c7a0806e18c5204b2db1f, 0x79a4c90226d3b91c0c607c8846800004a8aa7700004a91e680003446999a38de81e33c68b8800c538dd8fb27643b233ef18cd0d109f93f0004fd1f6d17a099525ece0e221a4813f0018e4e71d127f9d1f8ad05d2aa415dc5, 0x28eddcf44dd7eedc0559061afb09e6cdbbc0bbd4eafdb727c80001410e21c006216a0ec19823ed55b44bca8e7a0905eb265497b38173797f0e20a2a4308ef7eaa07110cfeb6a3e07e2ffe889a06e0b013f2af18e7f2e754a, 0x4b00031c9ce74e7458b3ec5befd8073aa660d433a3f15ecb4174b98552f7464368d96ec4573a931f498ce172a477fd6eafdb036e51b2580018e4e73a73a2c59f62df7ec039d53306a0fb97528b1cefb5f1bdd7e7b2c7c2f6, 0x6602ff4f3507602e18e630657c3b87f11708e0dc113fc938dcd063910e1a8e72df7eceab4825836cdcd49b705ec97107b9415e9b9c62714e6fcf65c81752ebc2b9af30af267e9774bc000254834b8000071f2ce89617b3c6, 0x1cfd96f9ce4bdb664f1074cf9d17b2d05d2dcde33a7730321b46cb7622b9d498fa4c670d34cb3400031c9d162cfb0e72df7ecea9f72ea51639df6cdd1f099c0000dc3004b2db1f2579684e063d0409c5135ac5389844e21, 0x7dc46df8ccc0568676c3cb0be9c4000e14cc9b8000e1020708e1000c95a1995bb84bc00006e1802596d8f92bcb427031e8204e289ad629c4c22710b3017fa79a83b0170c731832be1dc3f88b84706e089fe49c6e681d5639, 0x7e7708f7290453718f3a71aae6e8f3800020384dd1ba000b4972d884e200070a29452002aa6cede4fb3689ce7ec745983a5d59278e126e4e39d1ca3ee5d4a2d18bed9ba3e137000aa9b3b6880e3a29798faf65a129deebf3, 0x7044ff24e902e39eb301a04bdab109554d9c7476886a01cef5371e75ecb41b9bdd94ee61f73f3190fc48db9b057b602fbcbdf2864e4b8c9984549f800aa9b3b793ecda2739fb00e3a3c3b3a3947eefb97528b5aab39f5bdd, 0x155367088da2738070843a2bd9b9bdd74f29dcc3ee7e63208db9b8423b5c61ad30a6a62397100018c06e18c5396c0909c63f96b41027144d6b1308917fa7b10b507602e18e630256cc1d2ae1c6faeb8770f657c45c2383, 0x156ebcf4370bc136dd4a0f2d454dc64a430a6961c8a10018a718621c6ed110967aaa8c8767695d2074768ef20d42139180e7ec739f63bde05c9b81f29e55cac44171ce8e51753f3d967b9d7b7036112cc2b8c1da4560f971, 0xc6f96dd563901cfd96f9ce0d42857b2d05d2dcde33a74b0e636c907190da365bb115cea4c7d2633869a658a10018e4439d162cfb0e72df7ec039d53306a19d1ca3ee5d4a2c739f24cefb5f1bf3d966d9498a122435c810f8, 0x54173905548142003416216618632db1fc53899a83b0170e958e2e12e3ab050a3ed55b44bca8e7a0905eb265d9c0b9bcb8828a90c23d540e2219fd3e07ff4475f8c73f8f3638a6d264810ee4703181f22107c000cc30c629, 0x3663e29d2633254c006390fc7458b3ec39cb7dfb00e754fe1c41215d417dd33686dce6f3a3f17d4b9c243b17f6b415484515f715d381b298686299120000506501b0360011f6d151c907673f828a90defed47e2dc16027e, 0xb8a4087c034850448000140680d0006390fc744e72df7ec039d52a92a6fcf65ef46ee2acf73a979651a353b708a58deeaf675e684c2c452a60031c9d162cfb0e72df7ec039d51215d4da1b76f4ce8fed7b2d05d22bae2ba9]
private def c_0_3 : List Nat := [0x1ceab4bed77e2f89f93977dcba9760497bafcf65b705ecdddd7a3d330ea4d7d305b0f354995341eb31c62563425c4a9800055424b88001c2980a9800c721f8e8b167d87396fbf6754448a9bf17c4fb97528b1ce99d73bed, 0x39cb7dfb3aad2e54d581a02364857510057cfb5cdce452cedf7cbbf718434a9800c721f8e89ce5befd8073aa7e7b2f7a3773dc2ade5ba98d451822bb72c6f757b3af342616229a0000c873e8a1c721f8e8b167d87396fbf6, 0x6a0cc1d8641170b858e63027e883907210f992593b21d2f9f450b167558e4073f65be739f61d10d444b641537f0e21da11b242ba88005f74c6995f3f19c81214b04576fbe406800194ad4d30006439f450e390fc7458b3ec, 0x5c411457dc774e07ca918580a22c000141162240000d17e04995636651863170276c4d8da93b8697b1d95e7363a73320e9064c1f00031d63d9c8318000242fc1389c01b96f0c69e63f8a495e5ac6e18f41089144d6b10e26, 0x1cea9940ef242ba9b436e737085fd8dc1e8428578ae138e9dd48d32d8340d14a11a000058de81380031c86764cc974b1d162cfb0e72df7ec039d53287f0e21da0ef242ba82fba652eda1b739b8439d1f8bea5aa121fd90a, 0x72192895ae7553b96e0ca3bd679c00317482e421bb37524b572da9f5c0d0ee05eb168695834a693c730001922d8c5e838b4b5db82f5d7a2a6001209125245389593f0000aa8112b000045141120018e4e8b167d87396fbf6, 0x2ee648d29f2450245e9ee0140000088911220000b02a134da4911d043edaf66148160245bd23b394ed8488001342de510a017b3c84d0009e14784d0bd944268000114508a00024f4c7401140005a4b968f1f20004fd8ba41, 0x60d2785800027e7339a736e6ec5d20b903cecdc584f0bd6b285a17734a8a28039193c2dd7e4a694489973a33b902f40001145e2dc0013f62e906d76e5a0e5dcd28a07237ad652fc94435e4f6c260d60554a33b902c00070e, 0x2d82c000016b38488006ea720b558b99214128ef58bd0004fc25e5b62e904a98bd1613c2f58b42ee6951450072327a534a268634f9a736e6ea0d652fcb6e2c00024109654f2db17b5db9458507e93d28d28a0e977ada1ca2, 0x39cb7dfb00e754ca1582921a0fcf65ef46ee7b855bcb75217cc3c4b3182c05ebabdbb3085e8000be790e393c003c398bbabdba83b17bc1e93d2b5bf4b66612f2dee2db42f40004b62e905c80b05aa2f6838b4b5db8095922, 0x674c9b48638cfcd1f1765a66792992eded3b8e444e963a2c59f61ce5befd8073aae48d2f1bbccd8e19c458bd7e2f89f72ea5d8b55f6bdd7e7b2c872f66eeebc5598875312cba18c33e8706996ca3f286f588b000ccf1c889, 0xc318b81388bc82d3c5ee14c7ece8458000240359562e17ecbd96e7317a0003e00d17e0499563665186013e2ac3ed6b42325674c9b48638cb59fb4eb1edbd54c45f49c6022c0001201acab0c0bfc6cca30f827c541f1ad684, 0x1cfd96f9ce116d59aabd52a196b4eb4bdb5d274fe37c61c3833b1917b9d71fea067592b60e48666d69a40d0ccda30425fc4f4fb5ee9215ecfcf65baf3586222408b001a1735321632cdb288d00002fc0900d6558d831b28, 0xc5587d9d35a68fb79a2e90aa7ab345e8c2a0aa8e4a53ab87149cd0d2a65b17e99f38a00058d9b33e00058d952a6000652b62a00030a67e67452000356d81a749f8003debec9580017e04806b2ac6c18d94618c5c09dd5639, 0x7f44adffebf18ef352413fc82c95931c5c70729a78bdc298fd9d07c0018ab4833a3940034b64147cf4368ece05cf5823a412f290eaa3ff18ef35bca8e28afeb5fa747c1aaa889437befc5603f8da8dc1f265ad3a004a434f, 0x240359562ec318d83187cd658e18c65ad3accc45e4150cf55a5c37e93ad71bb2cd419d406800650c9593683290d15a7e1f1160005f81201acab1b063651863170270f822d1f6d12f2a39e82417adb381737928a90c23d54, 0x51a2bd7b2e9590a4a6bb98a2e34c5c972c1009c0031a64991b1fec96edc3b10b32ab0cc354e83d7eea9efd540d22191f6aada2a3b3a5114a69d12582e710514f51f57c91957f93233e5b02781204e00025458024000138bf, 0x3a22b8909005d4ea5f6b9bce8fc4c3297238bd9644e446c375461a532545e54ae993c75431800634c9323558c438fdf9ebfd92cc998376d07aa787027d9cfa0e8ed1de4039fb2df39cfb0571211f2ba9d4bed7379d1f8986, 0xa2290529a74710514f51f5486c49f2303e0a67c3e6b9d52be0e188be094f55707c0003851a08b0002c6d407c00018f556d1d9d5513dd1128618c00733d8d8eb83324685a4219e95c4d885f9ebfc76c59d56397ecb7ce73ec, 0xc778eaac62147c90521a5ed0dab11038f6ed075448b9c44725340bd000040fd8b9001aff99e3bc74c6b836c6c6ec931fe466a8d55a365bc4389aac34e04ed0b4ae53d210cda8e7f67818df43aa7bf55034a3ed54a3800e74, 0x7b1b689f8007d08f1d56aa7bf9d2aa5113d48f920979da2ffd218c779af9147145d7ecf1a03034aa2fc5f8007d0eab553dfce9552889ea7c8a39c46bf47c9d13d886e091952293233f070b5183a022fc00733d8d89889f06, 0xc8cd00cfe576a8d574013f00155288baad54d910dbe733e0003e733c778e98d13f6bcd19afe3fd18d009f8007e6fa1d523e51c5176a3707be905f8f33c75aab1dd54a227d7830690f8c6b63621c4d560898bd17fa0da8680, 0x39cb7dfb1d1de4fb175674d7e485cd8af730bdb1de3a15cea4c33f17da03974aa9a2e668d2972a397c862ad45f2f66db11013e8ab0e1cc1a873000016b48730003aaaa9aa93dd112867140007ce678ef1d31ae0db19f413f, 0xc8cdb8999a97183dcdec253ce6f4001ef0a079c001723ce7c8dd9bd7106f4000113766ec00090ae47c8001c5d9db45fb19a34a5c8e86d920f32cf380002d69ce800070e1bc37800e67b19a36266a8d574033c7e6717676d1, 0x68d89aac100399a1a966ac83acc8d322071f92f116900de211a261cc786f4ef68de566f4006227e7afc57ba75ecfd20e5173b8060ef18eb7ce30200c13c24560c1de000040f09e100005020040000e1c0c0180007176706f, 0xde4fd96f9ce7d82b890aea752e6f3a18615ebd96439837b95db21b25e54709f80038bb3b689ce7e7afd6fbf63a3bc9f62ea242e6c57ba7e0dccf1d6745918ec573a930cfa9f6b6ed8d8ddaa355d4996f4033c6818b3afe46, 0x51ba1b872e9a2e5caf92f85f27ed47cde438ed50f8001637850e000163768fd8007e6717676d139cb7dfb1d1de4fb175674d7e485cd8af730bd8573a96c86c97951c3bc0003e3f3d7fccf1de3a635c1b6313f38bb38e8ed1, 0x645919a36c917b899bb24e5fe21b87465265070c09834514189f1770f8001f9ebfe678ef1d31ad8c717671d1da3bc8073f65be739f60ae242ba9d4bedce8fc4c32f659077b2bb546ab96f40322c8cd1b64e21c4ccc9bb0f9, 0xa3f4c161adeb768a8005d29a235d148006c8a011300047db45473d0d9cde4a2bfa27e00399e3bc74c6b836c6d7efcc3e13f43efa1d53dfaa81a4cfa3ed54a3b3a27ba2395d20a74710514f51f56a8d55f8ed47c996f40370, 0x6a98e8076393a2485fc1463dcedcb1bdd5ed9d0918ee635b199264668d8871355869c8a473a9b455b2599330d528a80013f5beec71c9ce01cfd9d53776d02add49d1242fe0a31ee76e58deeaf675ed096ce906a26c33f983, 0x454914c08006ab96daa706e678e891e3bd8c03740322307919a3621c4cd39148e7d0d4b20eb32440e3f486480decf62822f8ac5dcaedd748a0003a076c5accd9668f45e0031d93f7ecea96fbb16eeda055ba9302c59f6167, 0x3308a92298e7183dc8aa4f4b00002542949e002284560e8914001772bb75d1500070e084108006ab96f99ec6c778eb8307c27e039fb3aa5beec5bbb68156ea71c9d1242fe0a31ee76e58deeaf6ce8898773167d8c68b3981, 0x83e98c00355cb6d5399ec6c778eb8313f01cfd9d52df762dddb40ab7538e4e89217f0518f73b72c6f757b67444c48ce73af62cfadb80ee01ba019164668d8871355869c8a473e86a59ab20eb32440e3c10e22d2192037b3d, 0xd8d8dd2c324c8cd1b10e26ab0d39148e7537ab010a63d92cc9986a94c60031093f5beec71c9ce01cfd9d53776d02add49d1242fe0a31ee76e58deeaf675ef2c2fbf4684b67483513619fd9e1974554c16f0c0b7727c18edb, 0xc4356198376320b4741f0e5f29a1695274da5dd37000163805368001637e934000644c9340267000605aae5b6a9c1b99e3a0f84fc073f6754b7dd8b776d02add4e393a2485fc1463dcedcb1bdd5ed9d091b167d78ec7731a, 0x87e9f4d42565070f133076d129580002aa18a0c0004a9269f40001411e23c00014194d9d3d000d00d0b4867f6a29dc0013f62cfb17c00e7ecea96fbb16eeda055ba9c7274490bf828c7b9db9637babd9e585f635919a36c9, 0xe2401802e4de27c51c1b82e30a4190876330951c7c3c49801400695d2cd0148000020384481ef162cf5263f06e02a9ffb8c2ca03c071ce478f413e8af7e6fe0beb7739aecdf73dd5ecebccc18e4ac998000e167af40b2b42, 0x4ac6a22b0500003295d256000595a131c517c1ac868680388b1685011e95828000020384f7bf06e02a9ff965deefb11e3cb77271ed72640510f2805130a05cecd05000105e5b0060500000a0ca050018000e1e3f8df4ff10, 0x75e140000e1020240f78b12ca03c1a23c7e0f2c2faced3ed0ac86868038b59e88f7e8880ea37671f889331c73f4991293b9499c7f6363ac76dc0553ffdeefb0e71d17a09ea013ee7e65f77a3af3d03b8cc0054ff35280050, 0x3d003b7bbee7d6e31dccd44a48e62b288000570aeeba4a4000708101207bc58a3c7e0f2c2f96501eb39c7b427e8880ea376d3e0d1b80aa7fee337bbec39c745e8590d0d0071162d11ecf5331c73f4a217b27a804140be98e, 0x1627bc480101c2f41f8370154ffdfc23c7e7bd055ba92ca03ce717d3d003b7bbee7d6e31e585f3a2a213ec3f39a94a6a3bab7e6c49e472d74479440001627bc480101c2f41f8370154ffdfc23c7e7bd055ba92ca03ce717d, 0xa0000080903de2c470a3c7e0f2c2f96501eb3b8fe3ad3e1438331c440e3d266c6c76d09fa637582751bb0346e02a9ffb8cdeefb0e71d17a09e9e2402246fcdfc17dde8ebc7719831ca219ee2d666cb3478764a90f144000, 0x2238833235e510000161a52232a488800010bc5178000202c4f78901c259407b735ec9e91e1d139dbddf64027e6f41f8370154ffcbebaf330d09e585f59c8834ff1f068e331d38f4981438331c51063917c3c8a0951a0697, 0x207bc480e1162f41d496501e0393d3ee7bbbddf5e77517a5da0678478fc1e585f7d8ddb4fd9045fa197632fd05a34a202876aee47dd79b093bc521c3468a212b15dc5584436974b0d4c16c29b000ed74fd42a8cbe0ba2fd, 0x53b55e5b33d76aee47de2ca848867796a3630275d07423ca95562cbb08290e1a344d8a234126c001ab757b626c3ae556000095225528005835e6d8a21442000588e178894a77a38473aea8db3c6398b30b62ec30d494e800, 0xebcc73176186a49b0000b13de240080e1684880ea032e3f8dd60b1964291cb280fceeb41e823c08cfc1b80aa7fe7477bbec4f5008be80e7dced1f99e8789bd055e781f0e31d7985330a6dd4beb517a5da03260cef2dbb69f, 0x2c4f78901c2041a12203a80cb8fe37582c6590a472ca03f3bad07a08f0233f06e02a9ff9d1deefb13d4022fa039f73b47e67a1e26f41579e07c38c75e614cc29b7d6a2f4bb2679617d363ba82f2d8136ba572cf316616, 0x2d4648d44a20a000048010478fc1e585f2ca03d6771fc6efd1a105064211b4be93680118000101c2240f78b1441c7f1bac17e0dc0553ff7188f1e585f2cbbddf604601e745e831948f9dd6827a8045f5d79854d8790a2046, 0xaa2b2cc51a46ac758ddcf62e3a6d2da6c000040f79653a2fc2abd420b29b0001ef1c224058810478fc1e595f7a059407b735ecf11b80aa7fe9e8e89cedeefb2013f87e7bd055ba92faebc2fd5796c451dabb97743eea14ef, 0x4dae99e291cb3544d23563765c74da60510000080b13de2407096501edcd7b27a478744e76f77d9009f9bd0788fc1b80aa7fefe37a0ab75265f212907e8750be9e875e039f73eb718f2c2f96a4d809b5d2b9678a4556659, 0x7f1bd055ba932ef2cafe49520fd0ea17d75e17d36288aaf2d9dcbba1f645277ca23509b0000101627bc480e12ca03db9af64f48f0e89cedeefb2013f37a0f11f8370154ffdfc6f4156ea4cbe425205f4f43af01cfb9f5bcb, 0x30b9e324e77516fe1f9ef41f0140afb76068f1055ba93d0039f73eb82e0a01326c511ae98e2b9c54cbd96e92536000154fe2b85775d288000040708b13de240b280f6e6bd93d23c3a273b7bbec804fcde83c47e0dc0553ff, 0x1edcd7b1ce7a08f1f8370154ffd3d1d1deefb20117d75ee3197e2a639861a5881798204000b13de384480102ca03dfa23c7e0f2c2face4407538fe375821194831948edcd7b1ce7a0dc0553ff4f47477bbec8045f5d7b8c, 0x7e0f2c2face4407538fe375821194831948edcd7b1ce7a0dc0553ff4f47477bbec8045f5d7b8c30b9e324e77516fe1f9ef41f0140afe420ceddb4f83478905c1429b4d88e440e2ed24c7196e2a53a000080e11627bc48165, 0x30a57d8ce7751619cea69f788fe1f9ef4156ea4f400e7dcfaddabb97753bebca522ba57067d9056a95b432ec65f613156adc222903698a80f8ae4405619e000081653a2fc00308faaead4000b13de384480102ca03dfa23c, 0x1627bc4816501edcd7b1ce7a08f1f8370154ffd3d1d1deefb20117d75ef2c2fbba1f645277ca2350ad4000e1120040f78b1478fc1e585f2ca03d672207e9c7f1bac148edcd7b1ce7a0dc0553ff4f47477bbec8045f5d7b8c, 0x3a9c7f1bac108ca418ca476e6bd8e73d06e02a9ffa7a3a3bddf64022faebdc6185cf19273ba8b7f0fcf7a0f80a057dbb0347882add49e801cfb9f5ab582e0a04626c511ae98e2b9c54cbd96e92510001c388c118000080e1, 0x39cf41b80aa7fe9e8e8ef77d9008bebaf7186173c649ceea2dfc3f3de83e02815fc8419dbb0347882add49e801cfb9f5a887729920b82810694a1c9ac33893e52106510000589ef1c22400816501efd11e3f079617d67220, 0x40000080e11627bc4816501edcd7b1ce7a08f1f8370154ffd3d1d1deefb20117d75efcdc63cb3526b0ce6ab9484c8834b582c080830001627bc7089002059407bf4478fc1e585f59c880ea71fc6eb042329063291db9af6, 0x7a0dcd7b3c46e02a9ffa7a3a273b7bbec804fe1f9ef4156ea4be9e801cfb9f5b8c0beee6d723847305c146ba0089b12910604028d41ced6bab9c100003de240b280f6e6bd93d3ee478744e76f77d900a0502010f3774635b, 0x7fe9e8e8ef77d9008bebaf7186173c649ceea2dfc3f3de83e028376d3e0d1e20ab7527a0073ee7d6a201029b7753bd2915cb2095b432ec65f61356eb14d6080001ef162240080e12ca03dfa1d45219242823c7e0f2cafe42, 0x63291db9af639cf41b80aa7fe9e8e8ef77d9008bebaf7186173c649ceea2dfc3f3de83e02829d772ee867cef040648100001627bc480101c259407bf4478fc1e585f59c880ea71fc6eb042329063291db9af639cf41b80aa, 0xc54cb467e916799671675e040000080b13de2407096501edcd7b1ce7a08f1f8370154ffd3d1d1deefb20117d75ee31359ad9dc33c003b97753bc518001627bc7089002059407bf4478fc1e585f59c880ea71fc6eb0423290, 0xbe59407ace440fd38fe37582751bb69f068f41b9af6788dc0553ff4f4744e76f77d9009fc3f3de82add497d3d0ebc073ee7d6e3033b1948e6173be78c93909458f82be140103374a428e0b826d74ae440e2ed61d758e2cb, 0x5ec9e91e1d139dbddf64027f0fcde817d3d0f2c2facee3e0831d63b4ffb18232207e98dd60b76d3fbd1766ef80388b16dbe567a41a0b40d23a037b3666b8ceb83621638d432bc490a0000f78b1120040708465208f1f83cb, 0x1edcd7b1ce7a08f1f8370154ffd3d1d1deefb20117d75ee30461b14e10fc830000207bc480e12ca03c076f76e6bd93d3ee7d6fc1b80aa718fd0e71d1658b2edf2342b13b8408001627bc080e1120fc1b80aa7fe59407b73, 0x1202c470bd02ca03db9af6788fc1b80aa7fe9e91e1d139dbddf64027f0fcf7a0ab7525f4f400e7dcfae1fc174703da6949f2b2a20001ef1205940780edeedcd7b27a7dcfadfa1ce3a209820dbf4d8000080b13de24070965, 0x3de384588101208f1f83cb6de57de816501edcd7b3c46e02a9ffa7a3a273b7bbec804fe1f9ef4156ea4be9e801cfb9f5b8c0bfae758106c5a9b1441774a5442df8d9775335360000208f1f83cb2be17c51a88510000f7810, 0xb20cdf432ecddf00716dbe6cc41959eafcb3a41a0691d00d40408001627bc480101c2fc1b80aa7fe59407b735ec9e91e1d139dbddf64027f0fcde817d3d1bd1f73cb0be9b176401c5b6f8832b3d75ab48f2b96c935136000, 0x59dc7f1bb70154e30921b8102204000b13de240080e17e0dc05538c2ca03db9af639cf411e3ff4f47477bbec8045f5d7bcb0beb391002071e639263f87e67a38fe3ac769ff7a0eed8c119483f4c6eb04ea376d3e0d040a6c, 0x3a26e0e39e487e886df8594d80025953e76a6e0001ef020384480b17a059407b735ecf11f8370154ffd3d23c3a273b7bbec804fe1f9ef4156ea4be9e801cfb9f5b8c7965dc9e252a7c490000901c20411e3f079617cb280f, 0x48090000b13de240080e17e0dc05538c2ca03db9af639cf411e3ff4f47477bbec8045f5d798e498039f73eb7e90fc136b0658b2edf2342b0f1413000020240709ef2ca03dfa2c101dbddb9af64f4fb9f5a3c7e0f2c2f9ce, 0x31c931fa2c101cfb9f59244d80991c6b0658b2f1162db7c0911a158518365442643aa494b9924000040708b11207bcb280f6e6bd8e73d0478fc1b80aa7fe9e8e8ef77d9008bebaf79617daeae7db221e21173be2a2000387, 0x7e98dd60e9f789bd055ba901cfb9f5bcb0be94813238473ac22b32c59788b16dbe106990122342b110946173358366c0e6424ab9c13000162240080e13defc1b80aa71859407b735ec739e823c7fe9e8e8ef77d9008bebaf, 0x7a08f1ffa7a3a3bddf64022faebcc724c01cfb9f5bcb0befd2a7cb220ceeb5832c5976fa8c15846800058890020384f7bf06e02a9c616501edcd7b1ce7a08f1ffa7a3a3bddf64022faebd1038f31cfe1f99e8e3f8eb1da7f, 0x50928aa1513040000589ef12004070bf06e02a9c616501edcd7b1ce7a08f1ffa7a3a3bddf64022faebcc724c01cfb9f5bcb0befd11a1e4b7e41b5832c5976fa8c158468000589ef12004070bf06e02a9c616501edcd7b1ce, 0x4f48f0e89cedeefb2013f87e7bd055ba92fa7a1d780e7dcfadc63cb0befd167034e3fa7d10376c6e751608465200831de3a71e3b93fa4c31c142d17066382049216704c8d0bb93c32553e591061f7ac1962cbc456f8d4114, 0x1483646058108c0009fadf7638e4e700e7ecea9bbb68156ea4e89217f0518f73b72c6f757b3af79617f99ec6684b6729e904d10ccd802059d4c1e6a205decb35c826000240588101c27bde816501edcd7b3c47e0dc0553ff, 0x6e03dc8aa4f102002688d7db7350aea91bb206ca6a450a000399ec6c4d8878363a27e039fb3aa5beec5bbb68156ea71c9d1242fe0a31ee76e58deeaf6ce848ce73af79617f1d8ee8666c3432e71cf3446bedb93d350aec9f, 0x7963b9f631a01ad51aae5b30298d7c267c8c9b9a3621c4d561a727767865d7c82608d88b480501ce8c74352cd58cc91038f0421bc40b8c35263a1f24544a6e8bb93c2bb5081080027f8e43780e754b7dd8b776d0485fc1ee, 0xc74c6b836c60f84fdd563901cfd96f9d1762dddb4121156fe1d49ee28cedcb1bdd5ed9d113021cae08400733d8d8ef1d7060f84fc073f6754b7dd8b776d02add4e393a2485fc1463dcedcb1bdd5ed9d11312339cebd8b3eb, 0xc758ef2c0c320cd531f906001ccf1d63b6340848363f6a8d574f021001aeb83733c758ef6300d644c934bb380f8419a862cc42d71a468b20c0035d00de678ef1d322e0cc934bb38d67a460e906001a7b3fb560f800399e3b, 0x8983651a0000207e0fc0000207c0f800001aed5dc8fd47e3484c391462000f78d21a40000a0790f2002ac648d04cb8c0800043c1b99e3ac77b19aa63f63996dec2571f9b6b4366c684d2324621ab0cbb4112400008783733, 0xdeec5bbb682423b855bf87527b8a3370796edc2f9635c0b55eeaf6ce8ebc91a26463350aea915514ccf224fe2a94b6fa310007bcb5a520019d31f80d468c091fab4bb6c1d42de549e000f7b0e47e00399e373e27c0fc4be, 0x15ee21d3c6a08a654c72eb282001a123eda2a3920a42d9c51521bdfda8fc5b82895302e50155049e00399ec6e0d8eb1fb1ccb695f1dbd8db5a19a11816bda09b0eb9659889972866b64fd8b3aac72039fb2df39cfb0e8879, 0xc7ed7b4132e282e51f9b4250ceab1cadf39cbd9f6b6e3a21e4379176e6fb95239b74efc5492637181147f46a9c0e21e590b430856660fe000654c72eb4c6001f9ebf6849d0a0b907daeab1c9ce7dcb01b70790defc5cd9cd, 0xa22b7dca23ed55b4547001192f4120a534847ab6702e6f2e20a2be1486f91efed4620fc5b8289530aa85c9c9283542b696c09e759295208780cc56000163798a08007e7aff1fb5ed04cbb430fc49eb7c7f1211fc0007e686, 0x1d6b21491de192350b7ce693856c1980016378c64800684a191f6d151c005e82417ac94d216ce05cde5c4145486f7c2385fda8c41f8be46e0a254c2aa172724a0d50ada5b0279d64a53c21e033066001f9ebf684a18908ac, 0xc42d6c19800e0dccf1d63f63996c7e6c64aef636d686684087361246ad98b3ce4020d8ec069816bda09b0b2ed72a1996622463afdf98fed0e2b019baac72fd96fbed7d07443c88415c45df72a4736ea6176747e2618698fd, 0x28c65cd7bcb76e360b18d95f815dee8268b2bd869866ce9081131118bc098000637d018c00342d2aea9efd5447daa947674a2294ca29eae0af91818c900198b35b4415800083021e0dccf1d6c6c7ec732dbd8db59b019e2c, 0x762dddb4121156fe1d49ee28c65cd7b70796edc2f9635aaf757b67475f4c1132ef79a08107d1f7186391066d04c08000733d8d0cf43342d2bc1b1d31cc760349fbaac72039fb2df39c744463b16eeda0908ee156fe1d49ee, 0xc8cd1810924d49b1b1dd58d582b19b64820d8ddf99bd7d0ea9ef86947ca383d24128a1b1f8ed417adc03d000cdf9a1ac026000cdb24706e678e98e646d8d8eeac6acc4d88619e86d52d0b4a8c9d9c7476880e7ecb7ce7063, 0xc90cf0133420f44fd2c3167558e4073f65be739f61d10e4211d88ce102dddb438c2422af7cbf8752dc0a319776e58deeaf6ce8ebc91a2631c6a52295d9a83f48a0bd0f40005682a9542f400706e678e819b55cb6c729664b, 0xd582b0106226881eb0e02000041810924c800cf83733c74d572db1cc8cd1b526c6c77563560ac66d9219e62169c035ac0260f5a4219b2cd601e80000d20c08492640067c1b99e3a6ab96d8e64668da936363bab1ab056336, 0x404fd2c3167558e4073f65be739f61d10e4211d88ce102dddb438c2422af7cbf8752dc0a319776e58deeaf6ce8ebc91a261ce63a68a452285766a07a0000cf99ec6e0d8e9aae5b639919a362169d8eeac124d4808720106, 0xe678e9aae5b639919a3021249a936363bab02b19b648040419a107a7e66f5f43aaaa81a44323ed54a3a889453ebb5232b703921e800033e0dccf1d355cb6c7323346042493526c6c7756056336c90d0806b5820d9019e66f, 0xc76d1aac021ccf89b10e3701b0cda8e1ccc4cb358681671caf8d695c79c6787b82e22e0dc20810000cf99ec6e0d8e9aae5b639919a362169d8eeac124d480872010601a2b1ac336c90cf33787ad210cd966b00f400019f06, 0x67808399ec6067c1b1d355cb6c7323346c4d8ef5f9bd7d08f1d53dfaa81a44323ed55b44bca8ece8ffd3dd11482994173883d47d521c6518e4c9073cd838f952a9830e7104758002480cdaaea4e37c1b99e3acb6c73236c6, 0xc8041806b36c90cf1a10eb27e9618b3aac72039fb2df39cfb0e8872762be4673776d048455bf87527b8a31976e0f2ddb85f2c6b9deeaf6ce8ebc91a261cf3446b9149a8a44aedb648ab60c73cd71883c7f00020c08492640, 0x4b0c59d563901cfd96f9ce7d8745d88ce6eeda0908ab7f0ea4f71466e0edcb1bdd5ed9d1d79231ce69268903228f666a15d37a00387f1128200019f33d8dc1b1d355cb6c7323346c42d383d081d218eeac021cce08313124, 0x69d8eeac626249a9010e3701a1eb33f1b103a407f38fe1ccaca09bdd10ce38d740d61c679fb82e7ae0f9e384e7739c3d0000424907f662067ccf63706c74d572db1cc8cd1b10b4e0f420748020c8041b1d80d678d087593f, 0x5aab9deeaf6ce848c73dc99a2a476dcd41020008302124990019f06e678e9aae5b639919a36c6c775603d66b66d9219e6221d64fd2c04662cea9fb2df7d8ec4b3b776d0ea4558460000cf99ec6e0d8e9aae5b639919a3621, 0xf588b35c3366d9219e046685a5440863478ea9efd541922191f6aada2a3b3a511d7290529a6505c514f52437e325d893e45620742789c0400009fbaac72039fb2df39c745d8b776d0484770ab7f0ea4f7146796edc2f963, 0x1ccf1d63bd8d8dc06f0604208191324c8191f2ae976a8d218e6216a1a4a0eeee657a4510720c999719c721d37cb791f02e4dc0f94f2ae57cb01000020c08783733c758ef63124c800cdaae5b639919a3621c4d561a7020, 0xd9e6e44d0630000834ff0ee67d2ba5ec6c6497b6d63bc74ee317821c3c44d8e63f6a9a7b2336433fb3b68adf5019d17b2c86e6e606436876287ce604f000cd996648c9ecf19c66f08c003aa67d06600191324ccae036d021, 0xc3c44d8e646c7fb252f6da6a9a79a3380e99d346ff4f1c088b19bf343efa1d55540d22191f6aa51c9ee88b8828a7d42fed4625195b813241c814e7c1c6e3130c18f5216ed6618630f4000160630c6000e9926e1c5f1f4c00, 0x13f99e3bc75b1810632d3fc3ba574b7718bc10e1e226c731fe4668c9783d13f4dceab1c80e7ecb7ce8bb16eeda0908ee156fe1d49ee28cedcb1bdd5ed9d0918e74521e800733c778eb63020c65a7f8774ae96ee317821, 0x4bdb6b1de3a7718bc10e1e226c731fb54d3d919a3380102eaaaa06938baaa888bf3ea268003f3041a7f87733e95d2f636324bdb6b1de3a7718bc10e1e226c731fb54d3d91b673e83a3b47791cc7ecb7ce73ec590bab3a081, 0x226c731fb54d3d919a3380e99d346ff4f1c088b19b5101a11b3104f0f4cf04d13f62ceab1c80e7ecb7df61d1762dddb41211dc2adfc3a93dc518cbbb72c6f757b67424639d14af85f214023000041a7f87733e95d2f63632, 0x5ed9d1d7923361178ae8500a0000589a5e1c648bbbf3367351dd0fb23db6f00ee079f28828000e9387b4ff59eb5c3ba574ce9a37fa78e0444c7329b1f6598cc27800041a7f87733e95d2f636324bdb6b1de3a7718bc10e1e, 0xd55b454751148290932b883ea90df8c848caae03d20ea9c118000ca4461e80013f0a0ea96fa807639d1b42f6190dcdcc050000c709fbaac72039fb2df39c7444408c762dddb41211dc2adfc3a93dc519e5bb70be58d673dd, 0x5701e90754e0f400399e3bc75b1810632d3fc3ba574b7718bc10e1ee99d346ff4f1c088b1bf53c6603489a5e639b6b1fe467000cdaa34e68da782304fca793d9b755c919a3ab33ceae098286bf1028f1d53dfaa81a44323e, 0xd7efcc3d6ce7d074768ef2110231fb2df39cfb09090015cba9f6b9b7539d1f8a972386196402b86077a6b86686c34a273b52b687028000d058beac33c754f7eaa0691928fb5528ea23aa520a53484e20fa886486fc782465, 0xc778eb63020c65a7f8774ae96ee3178216a98fd8e31acb7b6b3634830219800046e678ef1d6c60418cb4ff0ee95d2ddc62f04387ba674d1bfd3c70222c66d4406b421f99fb2165b6a8d399b32c639a7b3fe82678d1b37850, 0x8c00399e3bc75b1810632d3fc3ba574b7718bc10e1ee99d346ff4f1c088b19b5104f8fd8e31acf39899602700014023733c778eb63020c65a7f8774ae96ee317821c66d470f35569d96f41346d9209d9b66204e00028733, 0xc658cf8774be98ee1a8e2fe9a37fa78e04440842806604e4fdd563901cfd96f9d1762dddb41211dc2adfc3a93dc519db9637babdb3a12308d8ff2335568db272de9eab0cd9136624dccc114ea91ce0800031c6359e73132c, 0x39cfb0e88890ce23010bee5d4f8deebf3d96bd9bbbaf3dc6d0c43708946b5c60ed23b28010800c72230339d139cb7dfb3aace8bd9b9ba7730321b439bd963c090420232e30c29ad36312810800e67b1b1de3a041a7fa561e, 0x65ecb739850001d2718614c6ecab1700d6b8d935d021d71a173ab19cc2cbd96e7308c0019562e01a0851f6d151c907673f828a90defed47e2dc0a827e57073ee7027a960840001043409c0032ac5c0358b3aac72039fb2df, 0x6670dcec28e7558e44481d73217de583839e07400749c6fb18fb0678ce0e00028ec72744e72df7ec039d53f3d97bd1bb91a1fe7b855b7c796ea40e8380be519703b7b8e58d4f4e503a003566666bc1e8003566ab98433000, 0xd97bd1bb8ff156ea4c394676e58df5bdd5ed9d159a95b8f3940f91988ae30a909a000f2c1c1cf102001956186acd57173d5696d4b5b328d0811ba4e30c29a7f87637c3db6806c82d741403363f6329f33ae5fcfe1e9ac685]
private def c_0_4 : List Nat := [0xcd8ff3b3194f8ccf3ae5fcff0dc4d23eda2a3920ece7f051521bdfda8fc5b81504fcae0e7dce04f52c330007aad2fa4b28c61a7f876376a5ad9aab5662ceab1c80e7ecb7ce76a17d87444486710217c24ae05aae65b83f3, 0x138001eab4be93879946300cccbe1bb52d6d8df4ff0ee95d33a68dfe9e383a9b561f9a832167fcecc6728f541348fb68a8e483b39fc145486f7f6a3f16e05413f2b839f73813d4b134001eab4be938dda96b6c3cd55ab32a, 0x31f700582241920031c9d162cfb0e72df7ec039d53286aafe1c43b41de4857510f0bee99522be7e33382428108aedf7c8c90000351f6d151c9076702e7f0e20a2a437be22b6a3f16e0b00a829839f568ff47caba2355c6ba, 0x754ca1aa8ef242ba9b436e57cfb77a3f17f6edd522928d42bd4084574f338d68d47136d4b60eb0018e4e8b167d87396fbf601ceab873d56acfe1c43b41924857505f549989b436e7379d1f8ae05aafed490af15ce61d4acf, 0x7e7b2f7a377156ea4c394676e58deeaf6ce8ebc833cd593450b79a3249988be2f8514ad2eda9503a000f7afa2f800058def248001498fe41f0e9c61ad20c00070a6b1fc0018b3ec01c125b805f5aaf55706393a27396fbf6, 0xdb4d55ab352d080758eb1ecc5985a432fcd80740032ac318b9a96847aad2fa4b28c60d570a69fe1d8df5b61e6ac0342301dd7019997c371359d58c89c62ceab1c80e7ecb7ce73ec3a2224338791922042f8495c0b55b80eb, 0xd55b454751105c7f1018701343240004a8dc2680032f65b9e4330007aad2fa4b556acd49930fc647853181489041180032ac5d861eab4be938df0f3556acca00eb2564d9fca4642cec9f00e8006558bb0c3d5697d2594630, 0x112fd96fea110217dccbf31d673b6585b0cc0033a3d67f816dd7bee52ae41ccb687f4ed16f8f83d03fe6c28a0b60000a04a15a3282d85b0003ad1f6d151cf436737928afe8758006acea96fea15ed29db98eb000eaaaa078, 0x1cfd96f9ce6eeda0e89211f02adfc3a93dc519b83b72c6f757b67475ea55451889b03f4754a09be5747500063cc673a8c9000119eab4bd3fc3ba4e376a5adb0f3556ac3f32167f63cc659ce570cdadd99c37cf2327676d1, 0x2480019a3aaaa81c7556d151d444171fc4061dc4d124000cb74133427eeab1c80e7ecb7ce8bb16eeda0908ab7f0ea4f714676e58deeaf6ce83a87c28ad2ea507fcd81d40009fadf762cb70fe821d43a800334654035d5639, 0xfcf5fb34654c59d56397ecb7ce73ec3a22b890aea752e6f3a18f1e02bd7b2d7730e9d67d203246125052818a520003f3d7ecd325697249b39f41d1da3bc9fb2df39cfb0571215d4ea5cde7432c63c57af65a1481cc2d6, 0xc6d8c714046d08d21adb5e0ccc8464e61cc4cb59a61fd043a8921437d0ea9efd540f08fb556d151d9d28882e710514f51fc0e04adf209a3fc7cca41fa0b00740009029052000016acc52000148d55b47675544f7444a1943, 0x9a28a46b9682f8be1375f920cb61e68700000800e846cb6c718ff33c6e19b30e3f644c934bb21c92d2710b516a1a4433000cb699d8e63f0cc001ec257db5997640fc08c0019562ec30d49ab3557aad2f6d749d3f8df8701d, 0x736ea73a11c30cbd9642e986145c3a1a589c2680031c63f94d90e4668d885a768d64f9dd2f31727ec59d563901cfd96f9ce7d874435088762dddb41211dc2adfc3a93dc519b83cb76e17cb1ace5cef757b67475e48d130e7, 0xd22191f6aada25e5473ffa2284920a4b4cae20fac9048617e3283218e776c60ea000c718fe5364f9df10a5e62f9184d3aaaa81a4e2eaaa222fcfa89a000cf5f9ebfc43b39f41d1da3bc8350887ecb7ce73ec2422b8802ea, 0x63f94d9081dc8cd1b10b4ed1ac9f3ba5ec9ec5c06870d7efcc4d6c9d103ab673e83a3b47793f401cfd96f9ce7d8484572ea7dadb9d4e747e2a34c32f6590ba554d172665caf92f8b6750539070000c718fe7762e8f1d5554, 0xc72039fb2df39cb3973bec3a21a83f1247e2fb891aea1cefb5eebf3d963b97b4d1452ebc81968349014a180062e0ad54dc52480018e6aada24ff675540d2716888bf3ea2fc006c9d10cc1a26a813400010733c6ed572db1c, 0x1dcea5fc41f28c12481bb72c6f757b67475e48c739a4453014b40700018e43f06a3a2c59f61ce5befd8073aad7efcdf412115cba9cdba9ce8fc45791030cbd96446a74f45c229727a37cb8597c000d198e31fceec5d8b3aa, 0x1ce69114c052d02fc000206aa99f2db1c63f94d93e7703b919a36214bcd3aac733c6ec8727f18d01c38a0b17d49a78386b7704e0dc26a373c17c4d0bf62ceab1c80e7ecb7ce72e7286fb0e886a0fc21cbe3b16eeda055921, 0xd9cde5fc145486f7eaa06910db50b13f1a22dc0a1aa03ea82a9e4652d04ca0e0700003294114300017da33167558e4073f65be73973bec3a21a83f0872f8ec5bbb68156484773a97f107ca3049206edcb1bdd5ed9d1d7923, 0xda8589213f1a22dc0a1aaf4077390554a0e0839808bf2f8000484ac17e000485700e0000333540e01980002003bccf1bb55cb699f5231f63994f3be4664ec5da3621ab0d392f070cc59ac5c39e17e8fb556d151c4fde8241, 0x2046e4006390fc1a8e8b167d87396fbf601cea9a06bf7e6fa0908ae5d4e6dd4e747e22bc881965ecb21cc3a777eb59e585f8d4b9c22d2e7a25cb85df233e001a482003bccf1ba3ed55b454713f483b39fc38828bafdefd54, 0x692d1310f1bd10d392f351d6ee0dc117c7558e4073f65be738e886a0fc21ccfbb16eeda055921752fe0a31ee6e0edcb1bdd5ed9d1d79233486e4dea291cf99b8d7192f8000768947186161c26120e970de8002d1c2e0fc05, 0x648c7f3ba5e62f553671d1da2039fb1ce33eec5bbb681564847f916752fe0a31ee796edc2f96359cb9c923f152839e71946001a204d0ac1340001001d08cd519268068196d8e31fceec5f87141e6619b0d384d498df21649, 0xd9c0b83b88633e6e40067768d9a9b035c4bd8b0a3000638c7c683466939a86800008cd5192680681a918e31fcef8874425e6a2d106809a28d4456feaada2a3901a13d9c0b83b88633e3400004a8ec67c006216a2d018e0d0, 0x15eea5e69aa32cb5a971960006e42d554d9db44e73f601c745a03172423fc8b3f3d96ddc559ee752f2ddb85f2c6b39739247e2a5073ce337a002aa6ceda2af890bf37f01682d0000b48782d0006814456feaada2a3901a13, 0x649a019cb402f8c846866228d887246884bccc318e20706e0b8c66d6b19a8dcd54d9c74768ef27ec739f61967f0e217505f7e2b39739241a0000dcd54d9db44e73f601c745a01bd7dada1b76f47ddb2dfde747362b97b2e9, 0x62efe1c43b4242ba82fba66d0db9f8b9b59cb9c243b17f60ad548af248115d3bbd10fbe4c2e8876f070802962e535ed9f15090000483d7372001c1b822f80001001d08d96d8e31fceec5f87141e66199aa61a7098571b80d, 0x241ff1d60007bc2c859000c733bb17aa9b3b6885f5ceb38e73f63a2168dc924486fc5f71235d439df6ecbb8addd12a84157525d4932382536791cc0018dde5dce43319cde800aa9b3b689ce7ec038e885a37394d90e77, 0x9f12049ba4436f3c8c62050005c8d2bc5519b646e5813e6002aa6ceda2739fb1d10b46e49d1377e61157546a7e27300001026e4dc00554d9c2232db1cceec5c069cc10f191072048cc1643a0bf8983506e1d61fa452168fd, 0x1fa0000a0ca04608c00317da2fd8e23f43c27cc2f888e678dc06a0542b109226d993d216070591b8f25028003888562121a26e6dd0a8008853c8c621a0007118bf33c6fb664f4111dae309bc4778a60050215000710991c1, 0x8abaa353f1360002aa6ce3a216b689b901dccf2db1c63f9dd8bf0e282e131bb21e305f03508837a125dbb7064e9782fae759c739fb3f47703f4e21e13987cd02cf810e08f6cc9e382492e2bc54869e512cb01403b4a638c, 0x29e1b02f9ce3600a5d3b8c6e67e4cf18a19f4916f030000044250141942b418029476e9dbced7098e5c07b7f05200025016194051e40de0bc335e96ce7780c0263a7154fbdc9830001553676d139cfd8e885a3726c0d6bf3, 0xb1732ced8ba77271ceb0300000b05d0ba000040ed9db00053cc50fe3e6929d3d8b5b9458fc9847194b48ceea19a814000e14b67cc0006c8747e5c6029232610668cfdca6280002aa1c33c000ad0552ac66800aa9b3b68bf4, 0x19b9982003a11b2db1c63f9dd8bf0e282d530d384c6e34329b21c9fc60be631c8cd1b10b4ed6eee05c662d1ac9d2f680d495502d6ce373b44353f401cfd8e70481106f42f84959cb9db80fd060629028fe3e6928d2999, 0x702198000660400742365b638c7f3bf0e282c5f99e376a9869c20d0ca791993b2168da0327e21e30d385c6622f98c598648060ffe88adf47daab6897951c4fde82417ac7ab67145d7e90c7e8c7e0af352a8300007bd820fd, 0x1a119ab2577b1b6b6464263fccf1bb19ce19a5ac07cd16d2033000c5d8612b8460000800e846061860180000400742365b01ac7d8e6770618ff2b866656e07166216b8d6b350300000800e846cb6c7018657c7fccf193b8, 0xdf3739c611d1db04c6800051cb7c2d6393a2ea9a0bcb76e1f02fb73732bd9f9e74de8fb94a2b21fe46a7287c000a396f85ac72745d5341796edc2fb997e7bd2538ff2359d1f72945653943e000060d570a02003b8b1b2621, 0x40d580ea577b1b6b646426328818bf0e08cc7f3ce701f9a1818355c298b310b646b51d30fb2dcbe7614763939c1a83307c36c629d3866000035476391187458b3ec39cb7dfb3aa28efcc90aea7368746818a001ccf1b80d, 0xbeb55ccae07e7b2c7585bce997df72947d6f76e381f5348b2e49dfab26ecec1d22551827a1300b6000081ff3b00007e3d56ac16c7585b000035476391187396ff33c6e6dae721904ee9e331470aefcdb891b0f800399e37, 0x486f7ca2a427e3b50a1ab86e173813d4e0b600399e37040d580ea577b1b6b6464263288387317060d570a0fcd0cd04334616731d00684663f9c334b58d0acc728e48cf2a398b3aac72039fb2df39c7443508c0b41f1e5bb7, 0xd01901a0b30c901f0001d1da3bc9f8baa7ecb7ce73ec5d41980002003a11818733c6e035ec2576acd576d614d91a187e642682c7d8ca20ce19a7873176b1a1433461662ce7244746c387dad05b7f1a851f6d127e907676bf, 0x5c17dc6029e678dee705bcb6c7c06e42c92d45a487cd223af29e9066ad8b246b36781c446a1ba9ce54fd15e24c3f0e900009515c7e000672d0359e486643ac0002003a1182de5b63f90b24b496a20c3af3506c3a7b48339, 0x67a95432eba04eae2a7065000b02aa51111a86df2d4e0c8579cab17496979329df66b919ac886c4123032865000e20fd0fc24c77c000103d276000030ebc0800e846711be422c6a7f019b673df7e250d60554a238e49feaa, 0x286b0121f33c6f7382de5b01baeb59827570cc9b154ec9187dad1e90000800e8463a4c9f99e37643a5c1875e36cfe1c46f908b1a83302ed9cf7f3a047c725e4ec3cd7e250d6013fd7faa91f2430bee3014dce0b796d8f80d, 0x8b1a9fc066d9cf7df894358155288e3927faa91f02e0bee3014dce36c16f2db1f01a194f4b6411a86ea73e52bc191cab17496978efa6566b8ff2314610da22482120ca0001875e04007423388df2116353f80cdb39efbf1, 0x60037af1d264ec874be7d0cad41b0e9e672d9046a1ba9cf94af06472ac5cefb35661988b120a5402e29e61a09a1900002003a118e9327e678dd90e97061d7832b396807a432800041ccf1b9d264207423327061d79c46f9, 0x65a2340002003b8871605b690d6f4f086000e237c8458d4fe0336ce7befc56024356273ea6065000fe1c46f908b1a83363905db39efe7408ef901001d08cfc4a1ac047c516aa51127faa92185f7180a799e37b9c16f2db1f, 0xc42219ae66bc92c859ee8e0cb9ab0fb2dd50220d6bf911a001ad346c28194003887f00800e8460b796d8f830e678dc06ef9b9c11635066d9cf7df89430c98b310b5cc92c859ee8e0ca21b35ea811ad69a36140c8003356a7, 0x8d411799e37c72739b9ba730aea890b68762e602feb3d90d90ef1b25e4b9d61c6224851800020710fe032370da8ed1f72c07e31a822f33c6e905c863939d9d17b37374e6156fbaa242da1d881d08c1a82de5b63e0c006e2c, 0xd583ac8029610eb9d54ce4838364b95b92bc0004682003a1182de5b63e0c0a3363664d89dc32bd5187f3be786bce94a30000400742305bcb6c7f24c79060237af3f80c8dc36a3b47dcb01f8a41720b7f3a2f678c2b9d4b88, 0xd59881ac084353aea031de1665780003011ad8b0fb880befe032370da8ed1f72c07e2905c82ec34c16f2db760400742331fcf19dca375e8d411799e37c7273b3a2f66e6e9cc2adf754485b43b10b4edc35626c90e95dee83, 0x6e6e61d51216d00800e8460b796d8fe775a057b59b64364bca3115e0005181808debc081c43f80c8dc36a3b47dcb01f8c6a08bccf1ba417218e4e76745ecdcdd39855beea890b68762e600e8460d4035b161f2bcd81af118, 0x580fc635045e678dd20b90c7273b3a2f66e6e9cc2adf754485b43b103a118353f40be16f2db1f2bcc5d6732b057acf6c1ded0c53c43b608cb070991460000c046f5e7f0191b86d4768fb9603f1482e416fe745ecf18573a9, 0x2641900003011bd78103887f0191b86d4768fb9603f18d411799e37482e431c9cece8bd9b9ba730ab7dd51216d0ec5cc01d08c1a8a33b86f78c75aeb3238220d69de80e2cca300028c0c046f5e040e21fc0646e1b51da3ee, 0xb796d8f830e678dc06bf871017c32370da8ed1f72c0ce8fc520c6a720115d56397e8b7ce72f60d4485b9bc66d0e61d38ae762615d488debc519a83610f9a7b0fb276c8778d92f229eb0e2746262e97973b5f24820e0e465, 0x3a2bab3a1217362bdcc2f26dc7adf68660400742307c64fa019cb646c387f5206a7e996d8ff33c6e034ef44e29eb0e5746262e97954ae96bf71441c1c2e56cde7d2866acc31fe624182e08807ec350405988d0000800e846, 0x752bc8d908d30a5a1c60451db1aa10bcb6fa0902b07bb9c2e15715338c7ce3f20c68ce76086261a84085dd78978b0d084626e2cac468001637505c000061d782db50d3c191473f65bf8e4e73aad96ec75f8ae7526c98b3ec, 0x59c092da5ba5f82ec0004a8482e000361041ccf1b87c6420c3af05b6a1a780e84664fa019ce8d6c98c30fea40c8a396f85ac721a8e8b167d8739fb3f475596d8fecb76219890aea237afdb739bce8fa8579cd15c7adcc3a7, 0x754235f46393a2b7c2d3773dceddfb368156ea4b1bdd5ed9d0f69ce75ec59f5bcb0be6bdb811e24208399e370f8c840e84664fa019ce936c3a35b26300d596d8f80d30a611c620f1daf366a0b85de9e42c874a6100e2cad2, 0x673a35fa06a8960fa8cb167d6090441ce75f9d1e585fd2787dacb64c61a932db1f01ac5ca0a5e6beb9c73dcc2a7c60be384c3586751ac51354c0cc15e00193c133352a600090e77806a2ca3000061d782db50d3c1914700e, 0x28cc5ca0a5e2bcd7d738e779b73149953e305f1c26a33486d8120001c25943f2608706d8003610c8a38073aa11afa31c9d15be169bb9ee76efd9b40ab75258deeaf61766bc18020e678dc3e321ebc16da869e03a11993e80, 0xf80001875e0c8a396f85a040074236390d4744e73f601cfd1d53160b796d8ff33c6e035a83610f9a7b5261fc60c9d90b64d00ce746e9311afa1bbb681567b88f3a9796edcb19af0befadeeaf6ce8ebcf68bb8962201203e, 0x3bee34950ec0002b4154a83be000f78902ca03c076f76e6bd93d3ee7d6fd17b9d107207ae21d2000e1c0f01e00186751b5436c000d21b62bc000461b11770ec5d8001c29c05d800c6e83dc61856f7ad44410611a001dc32b, 0x62ec7d93b21cfa578db3842f9c6327b3551737c760f8347988760001627bc080e112184f1d637c84c873ee432ca03db9af64f48f0e8af7deefb2013f87e7bd1e83f06e02a9ff97d788f2c2ff0e59c74a1c44513c6fe028ec, 0x7edbd055ba92c6f757b3af6e00901875e0400742306a0b796d8ff33c6e03549a0f71861446b2b177a6caf64264fa48766b31760016fbb1c72738073dd5ecebf3a3f6754ddc55ba90d4478f68ec6723b00063752648787141, 0x1c7442d3aa6ee7b9dbbf6de82add49637babd9d7e746e048412030ebcc59f602003a1182de5b63fccddc37bc61ad759b5135ad388f1edcc2cd545cdfe2a3cef13d42ee3b00006451cb7dd8e3939c038e885a754ddcf73b7, 0x5beec5bb9ee79617d73e393a2169dbbf6de82add49637babdb3a05bcb6b398b3ebe1c5041001d08c1a8e731f061ccf1b80dc846d990b842f9c6327e4566aa2c11e6fb8ad60118001ce08caac480460003228e5beec71c9ce, 0xc8a3b1c87e5beec4e700e3a2169d53773dceddfb6f4156ea4b1bdd5ecebcd23167d6f2db81210400742306a0b7ccf1bc441705dc9e70bbae359570f3870358000e10206fc798001207bdff4ac1ac358003170c8a39d500e, 0x348d473a1ed23cc5de585f5ce2ede6ace62cfadb870e0400742306a63fccf1b80d6439f43f4456a8d3b0fb596be26b541985b054c6b0590e8555ec89ee1857a205ae0460000b5ab2bc0018b9a5279478a63cf24d508aa800, 0x7babdb3a05bcb6b3890f0e0480c3af02003a1198fb2bd67a488f1ed67208f24e536c0cd545e48ae8b60118000c8a396fbb1c72738071d10b4ea9bb9ee76efdb7a0ab75258deeaf675e9781875e04816f2db2bd25acd9c823, 0xebc0800e84663fccc7632b047acd93ad523c7b7216496a2691a4e911d794f48335516d3b24574c322696d023000b61a0197a56268003170c8a39d500e5beec5bb9ee79617d2f2e7de82af1c9ce176f34e885a76efd9d4963, 0x36c2785d9302de2fce395f2bc53ebbc101340021c405aee2ec0001e0737104f0003484343f4051340003228e755bd16fbb16ee2af1c9ce176f34071d10b47b9dbbf675258deeaf675f9d02de5b79617d6712162fc3812030, 0x3dcf2c2face0481f359830ebc08c4d38c0460003228e01cea96fbb16ee7b9b8020e678dc76e3939c7442d3b77edbd055ba92c6f757b3afce8c59f5bcb2420742306a7e816f2db1f0600348f1ed1713502c88c55c9e74d89a, 0x752dc1e5bb72c617deeace5ecebc8f02330ae304d0ed046000073dd5ed9d0f6e390d4c59f62df63e2e26a0594f226b49339295881ace4666b37ef17151340031c9d139cc9d6aa50b842680006451c16f2dbaa01cb7dd8b77, 0x2b46501102c0502502a0ba394f621e7842a5e1bef72fb5d1dbc80b8388263a7284ec9e3bbe2d25a8b5e781340001205bcb61f359f0e061d783228e5be16b1c9d139cfd8073aa04007423733c6e035d8ef46ee484559ee, 0x7b25c44f8730002b42501102c3280a397dae8ede405e3d83950f3c2152f0df785c1c4131d39476f0735bb999334673510bb000fcd860d72e57da08ac54214ba099000e70303980076a452fb41158a4cee0d1e51e26ada09a, 0x5befd8e8aea242e6c57ba730a116353cbb9c169beb8c1da5a33a0240b796c3e6b3061d79cc2f26dc7adf40ae7526c815b17e1c0742306a01cc7c06b59d0788354983552d7d74dc510e26839df2b66b15e7dc1a3ca48890bb, 0x16373c6b0001636485d8000c8a39d56390cc116353cb62cfb0e72df7ec7457512173608399e377183b5f501d08c1a9fa05bcb6c7c1800d38027ceb41b04fa6c3f09e13400010733c6e191473aac7208df986639dafd8b3ec, 0xc320803228ec7273811ebf7e6c59f63aa5befd8e8aea242e6c57ba72d18dcc2e7404816f2d87cd67d79cc2f26dc7ace6be815cea4d93ea0cc0ac0e84663e2685dbd9216441ea661316cd6940ec0005bca88bb1acab85d800, 0xe678df5f8af74e615c60ed2d0db8e6830ebcfa01205bcb61f3598ae7526c9f50660560742306a7e8c7c06873c3ed38763b923ba6c9809f8362783f0730000c399e190c8a398b3ea7ec16f1b8bb9964c000030e661cf0fb4e, 0x76a16580c131d843c886a3c859846a3274028303807300016c06820e678dee701d08c191476390d504c13e9bcb6c7c183d98341fb211b6cc2c9d0096f4181c0760000c8a398b3ec7558e4e72df7ec74411bf35d4485cd820, 0xe8000e889e0fc3b00006451cc59f63aac727396fbf63a208df9aeace80902de5b0f9acc1875ed7e485cd8af730bc9d3b6e3d6fa0573a936419b8702003a1183500e63fccf1b80d30a5a1c60451db1a9e5dce0e6b0d685f6, 0x6b2d18cd6a9838ba4439242160002d86451d8e40688cd36165d52df242db8e6b167d8739fb1d15d4fa9cd8ae75209359830ebcfd01001d08d96d8ff3321643c8809f7a9a8f2109e1a8c9c3a15ed256b99c96d92a675a7630, 0x7d4fa01207cd660c3af1de5860344669b1d9afc90b6e39a2b9d49b2737ae58bf0e0d5ccf1b8747b242f0c96f3325460d8ede16e305d8d633c97483aae9f61d0003167d8eab1c9ce5befd8e8bf35d59d0333e80f9d79a761f, 0x3a11b1c86a5be359a720cc3f041ac8b3c403580006451cea9b71cdc72745cd8240400742306a5befd818733837c2c59930c62975e2bc92e83580002003a1182de5b63e191476397e8739f9866056c59f63aa5befd8e8aea, 0xc721a8e8b167d87396fbf67e8ea82de5b63fccc0687cd6608f5fbf37d02b8331215d4ea415b9bce8fa8d90af7301ccef44e5861644669b1d81d1dc8d622027cdb15e1a808c0006451cfd399e3729eea9b7024d660c3af020, 0x5c6a4de683400012a1589f000fb9f6adf3da478a30740000a8568ca02205825014152394f621e786f09f7b97dae8ede405c1c4131d39476d4e59bc0ae79aef82f142764735cfe78ceeb3c398000480c3af02003a1183228e, 0x472e32659b11aa0002de5b6ec0800e84663f9e33b86451cb7c2d6393a2c59f61ce7ec039d5030e678dc06ac35a00d039e74728ff024bee5d41d1b83b77daf75f9ecbd75a791e8f875e231aa3a913e68c8eb8c30a6c68a0a3, 0x78d29dcc3f37d043c5769e752bc8d94621ac0001001d08c191476390d47458b3ec39cb7dfb00e75416f2db1f061ccf1b80d7dcba9f6bdd7e7b2d7b3777f8ebc559ee752dc03a6bad3c231aa1a31ab866bb8ba1502e0a30ed, 0x6a8ff0f70abc32dc1d49a31ac2e1ec8ed362e306b0000c8a39fb05b01aee48ebba7186c665a5a7773e4ba0d60000800e8460b796d8fe770c8a386ae741acb406a8000c8a396fbf601cea81001d08c16f2db1fe1b9d0f5b73, 0x6e6e606439b75529df41ce74efc41001d08c1a8d893d08a342353cb2160001875e0463574f8240400742306451d8e4351d162cfb0e72df7ec039d505bcb6c7f99e3701afb9750747daf75f9ecbd75acf4f2f66eeebc462f0, 0x39ce9c1a0d56ec1a9fa733c6e0375d69e118d5085c6289c3f0c2968036e304d0c413400018733c32191472dfce8eab869eb6e729df980e78c7371c9d17e2c59f505bc6ef645d89a1340003228ec72034461d15bf9d3869eb, 0x67a72811800061d783228e5befd8073aa0400742305bcb6c7c118341adc373a1eb6e6f1a53b987e6fa0573a9134bc8d94620460003228e754b7f3a70d3d6dce53be80400742305bcb6c7f3c6777ec039e33f315cea4c7e39, 0x3a08f166210cb87c430460b796d8f80d6b99af3532d65facc3228e5bf9d1d570d3d6dce53bf323ed930a20cd5192593f33c6ec873eeb9df2874e7b8c3adc5c8402400016f2d83001bd78120236c9acdb1b326c587dad648, 0x202684d0008210149709a0003b48cb740680003228ec720c01001d0478b310865c3e2182305bcb6c7c06b5ccd79a996b2fd73aa04406a3a27396fbaae678df86e747e27adb9ca774e091e5c6a08a614d6bf904800018020, 0xcd4cbd93b2165bacf5ce7dc41aa0440247dcba945bed7d6f75f9ecb5ecdddd79ee6e00d0da38c134074002df7558e4e73f6d96ddc55af675f8b1b2614110d30351d17e8c7cc290679abd28d94f5862cc4f3741344244d000, 0xa598c8328000618dc320000611e71335c0b600397758e6609018000e1d6419bd2c0480001028e046001d5020001ccf1b80d040074180460b796d8f86451cc59d563901cfd96f9ce7d874435023c59884430656b987f24e6b, 0xc11006508c21b1d31cccd8ec4d01dc2c0358bf0ec439a2ac332ccecc23a6836c8c884f65313c00327e6d6702780003010c8803284663ecdb1d6686399983d35f1340011006503aec32de69db42180070eb20cdf09a5e, 0x4793116b000358e8969001ccf1b90b260e21e5953314e9caa8001c2040e59530004786b1ce26000368ece23c0006b067216003670d600019327e536423540066dd74d905d8000602191006508d8e98e66613c1e9af89e, 0x5bfb47671b900035833066000479671b60004797399e0018dc85b8837a668000d611022000361661adf35b4c68b988c580001a0770b35c08cc7f24ec867ad7f20e6a66a6280005a3725b40005a5bfb476705a0004780700e, 0x368dc0f488d320f3693af411a0006b08d11a000dc9e83d00008f2d140a000dcbe33fe000df9b95d47b4001de3d27a4001bf7527a4001d24f6778005543a40008f2f63960008f049092000dc9bfd96700003f6da3b38df800, 0x36dc11ebaf3d26d0dee6b11a53591527420bd0c1bcd20c234000d648a84000733c62cd40ee166c995f1084663ed16ac66211a6f4006b86c8cd799e372160340716d2d24c1f71ed3fef75f99c037a72d029e86eeebc24a3d, 0x8ac418000d61182300047903aec30b00d08cc7f24b3de678dd90e94c82dd8a0b8466b9ab3e327d2f8848580e2da5a4986ba6c995f36f182f862f5c631698220cd05f33c6d8923f17e4199f70e77f0fcce03ddb8a125bb9cb, 0x20cd84c5eb7cc2d308300001a6282331fc93b2193f33c6ec874788d1180770b33dc82cd735376cf9a5310c7901c5a498474d70d91a608833417ccf1b6248fc5f90667dc39cdebf3380f76e2e6b6ee72c0da3d75e7a4da14d, 0x3685362b08d000169dba100011e4b493033c6d892124001ccf1b90b01ae2de5a1843b73a331bd000dda3c96d2d24c1fc3883fe1982fa8d552678db5c53060002331f03b85806e4967b9059ae6a64fccf1bb21d1f9f0c5621, 0x3b859d8733c6e0340716d2d24c18f98ac938859eb27643b2320e97d29a3dbb3352839a9c208d118418be718c9e60ccb66b6603af54620110c8b151bd0be124cf1b6248841f88667dc39df99c07bb715bb9cb0368f5d79e9, 0xa0e8540005fe1d96da1c37524a7c5812679e52ee05eb32c838ded6d1ae8480009098a6f4005aa3e2ed4cb0000bfb75d592498460c001bf7944900011e5aa44c0011e5c04180047908dccf1b913ce0c9d8ce491d60023c846, 0x4786c0d80003582b857001c390a8b4b5d7af704f0af45b11100023cfb50f800e1c075d8437cb78580680e2d24c02f90622660d093f10ccfb9f99c07ba72dd79b43228545a5aebd7b827857a2d8868001bf1682d0001bf, 0x11b0dd93e49632883876161d65542f913cb6419a1e69d0a0344610b01c5b4b493043460f20a12682fc4333ee7f0fcce03dd43e124e5baf368888c4bcf30512844057d723608d3d476aee511a1a0006fdc8a230006e48d11a, 0xea42236967e452fe1f99c0093bd1bbb704202acf49637ba72f3a3af5446d0d85c7894940c298271825876ccf11a000dc9b0360000dc8ab1560008f399452001148e01c000004750452003ac74a44c00399e3708d1e40ebb0, 0xf3c930960be838e39e4ada6098621a0006fde998200017f6ebabdc5309070960001180ee16761ccf1b90b01a038b69692611e446e5b86e3ad9388cd0b9258ca20e1c5542f90622686913632e98cc7a6e411bed07a78e0, 0x44729868a280006e4688d10006fd8324500035b62a3100196c0ebb00be419a1c37c2c03407169261c3889896424fc4333ee7e6701ee9cb434ebd111b44240004b12679e868f8b0cada8b0e0a1a0006fd1622c00005acfa2c, 0x4c20012e36e4c0000106aa4b8001c66f93a45a50825b000749ff9d20006e47c0f80003844ba580006e44c899000f036dca637a4c92a8001adbc9280002da5dcd293c4506e8f88d194d6ab6da28000648d29772da9151449e, 0x4c2700c7a283d2988001b915c8a00016d4502650a8b4db234522a2c2e42640005f01c5a4982503749544ca581f07a5c625b4c0da37c9614c2701b86747d4fc457a254c498d67899000479cc26300047b6b2620004786b3fb, 0x1c5b49805f20c84910319c859df3c64e462265312651f0fe0e00496eedc0559e92d49a1361277183b44e8d4aef5ecdd099000040939270009ad3926c000fd0bca6b000659071bdada35d340003724853280001c4c130368, 0x7d05b74fe77cf19391a33431e344273c03b8694688001ac20c418001ac1642c80037247d3e0004ee9ed3d8000b4df53d8004e40b93b800da2ea939000719be4e93cb4e0000166e34dc0002301d7610dd93e5b687ccf1b90b, 0x7169c13dbcb2aa598a9ef943b73b5d6b0ce0e9cdbb6463251f5fbf37d08a1329ed4f8f350fb9b1db04c2c883086347871dcb547f5361ba250f3ca5d7d9bc8e8418007816a8fe9a5375279229fd001b80791f1e2e7e0ee000, 0x7e65a4073f8260701bb9ee421bd0559e92c787f152ab22cd9271c741fecc32a1dc0006e47f8ff0006e48b116000c7cdb02b1a23440011edb03440073301a0770b08d6b9898233b0c6e42cb696926196e1bb4364e265c426e, 0x18e300600001817c2308363e0340ee1611ad7310930d0db2089e53ca96259234152a3fcdddaec826351a23a6c28d4536b996e71006000e660371862a148d91ea6ba23a8e8001bf78a8d0000e101803000527a4ab94fe800]
private def c_0_5 : List Nat := [0x21734671f0b1da3fee938cd225c82a9853602222398d0003582a8550007bc2a855001ab34305f2265a4986c808c20d8fe5352b7080eb41c838580680e6ee2acf49637ba72dd79b44a0faf9998ac4caacab66644a7f4c814c, 0x396ebcda2507d6dc0c5621e6789846bb0c6fab3531dc6c31d1b200c31bb6c6b902d8445ae95e7377998b470b2d9b81e7a25938244cc80c0002c6ff1bb0004c0e000e7e65a5fc3773dc8437a0ab3d258dee9cb75ef2db8621, 0x1863468bf37e2fcb7a3ee1cea507f9169c66340006503b858aa80c0be6340600023ca9cc680010611b4370e01cfcdfc130380ddcf73cb0be44cb4ec863e6d868bf1ca6a56e127903ad0720e65c2c035086f41567a4b1bdd, 0x3fa0006b07e0fc0000716d2d24c1283407f0fcce0049de8ddd080ff22c2acee1e92c6f75f59cb0399d2718e71ce001c381c0380002542f3b80006b08710e001ec6dad0c97ad31bb000d003281dc2c5542f969c42cc82316b, 0x68509a13001446aa1a1000190186456428803284663f90b24e6866a3573362103b858aa98d376978438e7343a932fb451ce0003207e216038b6969260994f68664c0da1cdc6a3fa984228af74e614d0c46342000dcbb1, 0x9e4a29450009e5eb2820009e520a810009e5e82800008f9d527900188333b30474000322200ca0770b08601a26b2289e643925ae66866a2ec6ae66ccf9507399f46a001a025c4ee08d0987710a80ccf99f00068501a03, 0x1ab9b722b214401940ee16761c392b9bbdb59a4063df500a054125c046514f52850f094d21bf1510a29472b85fe06d0e00c0009ca46a8e0005b54528a000081f228a0007bd8a2880009e529a530009e525a85000684f51ea, 0x4a0d659a06503b858068496e084147bf3381bd1bb8ff22c2acee1e9522640b19b38acfac0d81cb847700026b06ca440006651c0ad478002da5a4983644ca7b4900f943f3795da8e0006e47c8f9000080508a100019018334, 0x3b80001024d3b800032668669999ace5768b9b710b30c8ac851006503b858068d50199272165bd48cc850eb92605a4b688c2aad334898d4bc21cee3f83fe994f686651ae6e3528e08a8437c98d000d002f9b601c5b4b4930, 0x6b99a19a8d5ccc39f10846ab0c8b33e8366039c000300c99171db214401940ee1608d8873423a3b99e59ab1fccc3572a19f1cf9b75d3641ce00018668c428eb1da200ca0770b04662ecc19a62bcccd673698d63e7704c955, 0x2d25b40708c2aa17cdb19f092dc10828f7e67037a3771567a4c8163367159ee81b3979d293a945a5708cf8000c842cb6969260d919abf83fe994f6a7c51ae6e11a8e1da96ccf8000c82784d0864401940681dc2d91590e49, 0x46acc050c74018d90060000c839c4f09a10c8803280d03b85b22b21c92d73343351ab8859964262fc39984746c86372be6dd06cf0cfa5c4ee08c50877407a90ee07f4162840004a8ea82c001a14167700036466a03787130, 0x8d49847804515e8a20dba73d2408c29aa5c82840025c4ee08d0988513c2285088500012a3d0a10006850b89e000d3da6e1d1340019d657ce2d3db361810c00032645440c5f8706501a0770b08613427990e496b988734332, 0x2da5a4982653dada1cdef4ce8984e598d15e8a1319e95d06a8d753733e0008f2ee31a000320852165a5f98e7de8fc5f9116234fb955ab39d039c0011e34039c000300c9b188580e2da5a49875d7f0e21329ed0cc981b439b, 0xcd0c7b24e4210b57b34b4a10a00018064c8a03363321cd0c7b21220e1dd7717b176561f19aa26d6da13330d5e97d31a0323e9b953180df63bd3f188e0ea7d504309acaf20b1b590c502143f0a11ce994cfa6010a0004280e, 0x19d776362f642214436690f5ab195b3565ed7b186b7d04c8d99e41c93909a480c0000c032085c8a03363321441c3baee2f62f641afb6003b86333649d0ad0d8f333c719e751ea2aa6218000300c9914066c6643d751070e, 0xd0a284000300c821b63642ceacd73535ec519ad8e8a10000c032220e1d8bc3e32bd6cc5d1374be99d346ff4f1c1d4c42ec6018d11a66b7d0acbc64e75cd4d7b1466b63a21800754c7c2140006508c1e80006406088387645, 0x796840f4bc60be58cc39a33966a9f5c45ce80e40f256b9668c0026b0720e40011e45e6a80000e2da5a49870d716981f71ed5661247f91a9ca8414a1a000047afe19f00194727ec168239c000300c9b191070ec5e28464b33, 0x64a035946c64a04c0b496d21667cd01a34ca7b43310f1df9d1f52138368bc1c81eb960780011e5e68bc000ca42684c0000856e84c001b91de3bc001b921e43c000300c9b188580e2d24c12800d650fcce06f46ee7b8559cd, 0xee80c4f08a5cc68c000640608838762f656ccf5bb2fd71b198f0a110c1f35b31744dd2fa674d1bfd3c7075310a031af6281cfd57ab7576b00359be8c64b90764e57c7e0792e2770461dd0189e114b980f0000601919ce9d, 0xea62140662865039faaf56eaed6006b37d18c94d193001c42ccf8843403bdf99c0de8ddc559cd3d2f18c39cb890ebcd60e70005b4b49304ca7b477b9b1de00018064d8c42d942651de4620f0ef000358420840009713b823, 0x6503bdefa8104651521bf1256c413f2aa2303bc000b1ba2460000300c8ca36313021667c420ef7e67037a3771567a4c39ab8903bc000300c88838762f656ccf5bb2f03d91b5c6c663c2843e6b662e89ba5f4ce9a37fa78e0, 0x16e000dfa8320a000dc9171ce0006b089192000180641422191070ec5ecaf6300c192ccf5beb865e07b230e71de2688c6576804173fe076900780032f6bd9198cb36ca390590b496919ff0ae1d672d3f2b9180000c0326c6, 0x20c6d8890667e2fcce02a2de8ddee20ab0367a4c81ab8a82dc0002b53f710890001ac204408002da5a49835e66afe1c41ff4ca7b4330f91ce17d469b616f3705b80062ed0f87281532a98aa0b720d70d695c0524448a7105, 0x441c3995a26e960334be50de62ddefa81504970119453d4a143c25310044921bf1620a2a45aaa5fe06c8b8780002c6ef9170009e52f9120001901835ed8d90b3ab35cc28838732b44dd2c3e6b60184c0b48c91082dc4085f, 0x6e4870e70001904210b2d24c33a3f13971a9b984574e6a4c29ad88e2dc0016d2d24c1af3357f07fd329ed1f239d46b9b8693708caad4b61fc003544b89dc118774067703fa0b0ee000320306bdb1b2167566b9846ab21, 0xcda3543be2863b9433733903c0003203010c07b63642ceacd7308d51420332d358cdac991070ec5e1f195eb66bc3bf1889ac61adc3c339cdd855aa0772605a4b680e1922103f8810928405bbee3daa854a21f1fe39e70877, 0x1a7f9b878001cd79b07700019018220e1d8bc066c603d57804e79ce19280681d6b01df3ae41cb3a15a0e38cfda29a7b5e6b586f1501e0000c36331e63acd31466a6bc1dc000300c9b180608614207b2165a6439d5ac335, 0xb2003406220e1d8bd8be186861dc3c32bce0d600f07ad8d9d724685c71a89a3b4fd1587d91881000190182200f5b1b8762f62e07ac835f6c00770c3430ee1e195e790ff9d720e8a6478670fb4f03c000186c663ccd33507f, 0x6c4d8c40809cf2d2f53b1d6698a31b61a6b2d172b881001c3b0c623770025958810000c00f2200f5b1b8762f018c5ec800dc30d0c3b8786579e738358102c798eb340ff9271b0d568ec9b2be84672d65986830fe00018064, 0xc859c05db2b666cbf5b826000d61a2656102000180640fe0791007ad8dc3b17881ceb92324e85666d8eaf009ce1929a981d6839673f68a043ad9a5ea368b8a345b250420001807f03c8803d6c6e1d8bd8f64964da11993b8, 0x3723207380037329c6a80001c5b4b49306cafb8f6ab34acf750f9cb2342de759aadb77361a83e07c0013583e07c0006b3f716e0004d34d64b9fc50800cdf9b5b2886000190182200f5b1b3a82103dc3b1780c01a205ac026, 0x1438fda067fcaed9703b2310cd61281302d242c4203ece8fa9f88ef31a8bd09bf8b9a99487a9c73772c780398360f8000300c9b18859692609433a3ea7e272cc6a2f426dcee68d54c6a71f98e7b9643dcd8398363c077800, 0x1f31f1602aa11683aae0260009ca4d8f90000504708e0009e4778ef000044778ef000021378ef0000c0320210181fd1070e04ccdd2f024d6cc5d1374be99d346ff4f1c1d4c42b440f5b1b3a81ec918bc25e42667add97eb8, 0x4889b5b74cea7d34700dfe9e078000300c80843f81e4401eb6370ec5e0318be75c900999b84b048979136b6e97d33a68dfe9e383a988568990999eb7d70cbc4335814395db283e7bea0140a5c0463bc4f08a11c90df8b88, 0xca0770b0213158e98e0bb01ad7324e6a670d7f27e6504c0001822003dd7432a57cb6cac3e63204200006220e1d8bc1082603ccc804e7001ad600f0000c80c11007ad8c0998f02103c0318bf0ed08c9b21081688035e6085, 0x7f1b5231b704141fc001a13ea1e80003044007bae86503a0999b64104262b1d31cc778581f33a4cf95e1503e0000c11001eeba1940681dc2c0999b64167a084c563a6398edae70ed158fdaf42ad17c281f0000608800f75d, 0x78c17c7c9cbce8400001b957e3e40000e2da5a49870e4ca7b4330866d0e6c15a924c335ce68a1757244fda3760287043000373c5450800372400430001ac1c83900037316c408000608800f75d0ca0752e02328a1a44007a, 0xeba8803281d6398fe15336d9596330616176c5c3f9692da03840900e1ae2c2f8496e08407c87f0000c11001eeba1940eb1cc7f0a99b6cacb19803f881c2c2ec0688c0e4038b49303779058b8867e6701bb9ee39adc1e5a10, 0xbe124404cf20c840810d4aee20854081102000dc892102000dc8ee1000001801eeba8803281d376ec3871d2500a052e0230d294c401120f490dc40818c631c2fa913b5638348004e49ad3c8c718e001394961020001801e, 0x381bd1bb9ee156735e58d83d2f18ba85732e72c4945ea646d02b80023cb6449000060038b696926007baea200ca075d8317c420f9a1821c2c035ae02666d9059e98ac658ea4368a6bdaa58e63fc77c35c5a607dc7b491aa2, 0x6b8cdb20b3dd14d698bb436bdaa74587f377c382bbf87108a42f8570000c11001eeba1940ee16043884c563a6382ec0688c04c1c80716d2d24c19b64167ad73193b007d21b4535ed16c5da1ea96b46ef7c00ce1c204433f3, 0x6b5aa74587f0d24c0b480e0e42302b82d102219f99c0de8ddcf70ab39a840f4bc62c672c30e7405a0001801eeba8803281d376ec3873f87108a42f8810000c11001eeba19410e213158ef1d01dc2dbe01303ec64ec24300d, 0xc761fc001b919c1fc0011e0d21a4002df754bd9b9b98190da1d8ac830d4683480023cb882b80023cb201f00006007baea200ca0770b00dc42d7319021760c5cc563bc75be18e0bb04ccdb20b3d07c6ee43343d1593f1fb5e, 0x6879e70b00dc42d73190212605a4b680e11a84b1de3a710e2d3dbcb635218a9ef9c8d8fdd39b76bc51f54ebf7e6fa0e6a284ca7b4c339479ae6ce583e0af454b799dbe01a43f84d1020fe038570006e4610810005b78587f, 0xbedc013886dc0bf2261c33c07dddddaa05a0001822003dd743282dce00342b8237f05176a37004ee202f81dc2ca23190213e274cfb886898ee86cf1710c0001008610c0000b60310c0001801eeba8803281d760c5c16e5b, 0xeba8803281dc2c03411945510085d83171a82085fbd4686694490a8000080490920000aa9c0920000804308600005b09086000a002b8570009c9bc8570000c01081eeba8803281dc2c0371902dce015c119457f0e236a288, 0x3fcc5d0712679f5f6fdbab60a5bc6a5679ee34f844c01b000135adc19c0001802371017c0f75d4401940ee1601a51544021760c5e261c33c08189b3bb10cb94541d668624861172150000100c21840000b6101840001801e, 0x1f23ef6d9e0990400000201f23e40002aa763e400030046fe0a2ed46e0e202f81eeba8803281dc2c03544057042ec05414038e79013886ce195b580ce594a146c4f3150000933cf62fc39071fe1b0c3180d671b0000e3f0e, 0x28aa21c42063ef5a48b8000604000f75d4401940ebb0150c1d7e0237f0514168db71017f0b00d510084f02db595c5efdbba21c000180a82e808dfc14505a36f6a37071017c2b82144007bae86501ac5f8720e3fc500f23d4, 0x4f9c05db1c66b8eb20b1f67b90854000d6fae1b090e000c45896b82000001802371017dfc14505a0851001eeba1958bf0e15036cba10021c45f8b8fb7743e4c91111500001810003dd751006503aec0543075f985806823, 0xc2c034a9ef974ee302291743a51df9a653dae6c90119e2e460003f871019a351170001901802d04207baea200ca0770b3b001ac5f872824b808ca29ea7f1b514428a6e02a11374ce9a37fa78e0ea5d4c4290021c73da644c, 0x3dd743281d76089ba674d1bfd3c70752ea6215a60a80438580680c04d9099ee4166a2ef30b586702373564fc778eaac18b645a0c1300006019110317e1c07bae86503aec11374ce9a37fa78e0ea40b4870a82da5a498021, 0x29e53c000301508800f75d0ca0340ee1662ef2d0931fc74c705d88c043c5cc59900000c11001eeba1958b8a8796849b80721ed05e059263160001802d04207baea200ca0770b00d2404738b9870001901802d21c8818bf0e, 0x30e701bbbf344007bae86503b8598bbcb4240998fe3a6382ef1d85f2d2843873b044dd33a68dfe9e383a900e4a0084068ab3d258deebeb3979d1d79b03689fc4019076aee48ec4c468e306e08b96253c361f91466400026b, 0x6ee994559e92c6f74e5baf3608d0f9c8e850eace40004d676cd180062fc3a1fbab8163ef6dcc1340000936dd87e67c000101c2720cb8004d7c88c8000230dc01690e15061df99907f1bd0c38000601905413005a4388c370, 0x1ec2bc903a77a86c0390000c80c05411879617c0f75d4401940ebb062e848db1872798581331fc74c705d9900e4034461970183a7871fe33e6806c0ba44dd33a68dfe9e383a975310a0e59b1694200b48700e260084feb68, 0x372730748004d6784428000c80c110317e1c07bae86503aec11374ce9a37fa78e0ea5d4c4282d21c2a098021c2c034061186e0f2c2fa1236c0998f872c74c705d88c30e6409e1971d27f8cf9a01b068c1c8ba3910575fbf3, 0x62e0b48770e76089ba674d1bfd3c707520e473de5a1204cc7f1d31c176230e2021468461dc997316098001bf518460000300c82a01690e440c5f8701eeba1940ebb044dd33a68dfe9e383a907239ef2c9b8e908a45c74800, 0xa5a098000300c8883870263243a45402d21cc5c0f75d0ca075d8226e99d346ff4f1c1d48391cf79617c429c404233e7b11319e000df8cf19e000dfbc930e0018bf0edb36ba85137000190180e91508800f75d0ca0340ee16, 0x2ee17de79263135be96b2b3c0302669111d2000df95e19e000df9d50e4000180641500b41081eeba8803281d760c5f8722621dd33a68dfe9e383a9072388214e7b7079617c748262ee648d293730e37067ee519b2a489ec2, 0xc11031734a0985413003dd743281dc2cec006f0e36c44f6152d1d2b6dd39b47e619815a922bd700748000228acaf0000202418b9a5478fc1e593ce1c17cb280f5aacdc74d1e59d7ace9cc6945b6c74800120c5cd293c, 0xc0668261500840f75d4401940ebb062e5dcd2937a1461e4f10760e366568cfdb43340003004c2a0b493004207baea200ca075d8317e1d6bb72a342ee694c3afc60e36466ca993c1cb6d65b19e3a5f102b2b657aee0cd, 0xb4a5c8396dacb6f64af3e2226302bf8cd0000c1dc81eeba8803281d7608dc159519b2578001bf24a49400016b524940003004c2a01081eeba8803281d760c5c66a34231b649b8821b25c8cc8e9db4ee5ec8cd0006fc928e9, 0x79e62df12922a88ce7115e0000c1dcbb51508800f75d0caee8c118b0000c05401eeba8803281d76033c9296f2bc000dfccb24a000180261505a49802103dd751006503aec18bf0e19a648b6234230ee76cdae10436478925, 0x148578c58a801c5a49802d03dd743281dc2c0342f8b77c4e21e59cb46656d0ebc6974718d0000e1c6498b8fb22262c0003003dd751006503aec0130cd4b4291248a82d24c010b17e1cf51dabb91f7b6caf1bb6872b4ccd03, 0x60098149367100b4543cb43207baea200ca0770b00d018d60aae22018000180261500840f75d4401940ee1601a3345215e3160a78b93c710f2d0e829000680668261500b4e1b884e0f2ce302928fafc14800060880130cd, 0x9e60300003015007baea200ca0770b00ddf2874229170420001800c04c0a4ba01eeba8803281d760674c48216e3130410f176a5de5200c0000c01482605a07baea200ca0770b136710e2d0c00cce1ae85db646398a806000, 0x3b8bbaebb0046035ecca46863c76ab7141c875e58260000301181e0b2941866d51d2084e0ea64e0f2c790b943b05c1080037e78c108001ac1bc0f0000608818b81eeba194540260526240602179617d0913c38e790921b6, 0x1a16d860230b25df430211d3b651a19d04cf66068294620840038fc84c9c148000600771775d76008d8bb0c04c625ea082148f651a343db23a4130000600771775d76008c06826aee209b8a1d79671c9250304c00018317, 0x4620852021db596dec99d469b641370e150ddb1de3ac9a2ed9e821001a5b4ab221760003269f0520b437f127085f38c31964393854000e1dc4037800e1d8f416800e1d910148006036bad28260000c05201dc5dd75d8082, 0x19e5bc108000600771775d76008c06821898875e585f27871cf2187148969ea19d24b3dc830210000c006e2eeba16c0ebb00465dd860216e2f510e99d79671d076d5db4f6492d770420000603001b8bbae85b6185dc0ebb0, 0x4ca7b4901339d24d40002301a57b8ba1d278f2cc580001b8b86685b34a075d86db3172b76d65b6ed9059ea901f66488895e0000c3ae8cd0000c006e2eeba16c0ebb0046085dabb9db7130c3a1d148969e593c41d3336d125, 0xc6e8833bb19c778eb80267cb70a9bb657c82ce89a80023c100200000425d06c98b7a84d5da8210000846c81dc5c335d83072e80342d8232da5a4983d4230ee76da5a19fb6a664ad2649b9c5bcb2cc54caa3a728e4d5f9be8, 0x3b600056cbf3b60001839d3aa0003210b3a60000606b0d6001c386b0d60000673e3980003273d394000184e7390003a26c43400000e80dcb786195b7619b9059ee856b9885b16903944d58e1350000c09a9350000770b046, 0x784f19e1001aef7e1e3000784f19e10000477e9e3000784f19e10000477f1e3001b377f9e100008ce98cd01a165daa6e7965990ecba46e770fb1dc0009c1e61d53b63cc49c7d3b80003209312600070893126000481db, 0x3a71cf24f93ee68016bb0618839809fe19b863639245f8caeb3a1524c490001c72ee08c0e80d696c1d2d65bc3049595b7619a4b720b3d400a4342b016b81c310b416c5a40fb8000220b37d1f5000174f19e3001aef7d9e3, 0x459668cf5aeb03238f99f3001b81e7c0b3f6000118c926ad2c201243f64900000d0b25dc0ebcc3400b5d830c6023370c07dd8ebf1959c8307cef9e1ca3981acfbed9b5d668fd80033f23a378f33ee000f09e33eadb4bb823, 0x3a68016bb0618c0466e18d8e62595bc0757b810aed9b5d668c480001a08c2c97776a086078c904a1009aa57dded2c3eec779868016b2b390c3180f3be78728e606b3b8784c19243c67d5b69fb3e67076cd713ee7f892000, 0x19a7706499d0b62a221b0cdb2098f98000182a05400001a08c2c97776a084921896966770c1357b2334ee3631935dc75c1924a65c9200008c0770b73301b8871935c1d6c7cc5649656cf5bb6411d6000184333b8000bbbb5, 0x4d10c3e86b84e421c6270df2602b13703f7020cb06c0fe83ab09240000c03f87f0001903606c0006fcfd9fb0000aa7f1fb00003032180300001866d904c09800030d8c7dc000a41b20342c97776ad2c4165bc304d5ecb2b, 0x1d64d5b18eb000190769f3000192e71dc00008cb6969260dc0a9ba728efcd329ed736658001f73b9bbc9a9800000841181d01aed4bb859248364521f379868016bb0312c30669f7c3074f638f1656721e073b79fcf0e51cc, 0xa5882c0005f0c144195bc098c64831a0b00008d0e93c79680c001804000740685b4ae2649ab2b6ecd8f20e2167ad732489900003032319400000c0196046038b693001a54f7ca1d092e9dc61477e6480ee1553e676c66a57, 0x46035e7a29dc0bf115bc034a80d05a6e2ccac0adcba416003703cfdb7b876e0b44560000ebb019b86363bcf042cac169a024808c068f1453b6f70edc1688a4000f11b2cade01a540682d3716656056ea322900082dabb37, 0x24c281e00210006fc500a00000313624d0007c4f81db2903983fb8c6e1be5248000c8030730e6000190061f03e000011a1d38ef2d1d00004603511a293067c5e5a1d46a000061ba4520001081d7603370c6c76560b4d0124, 0x504000b6969260e9db99cbce897dd79c04de000484024be000327524b40001874f4a60039772f46a0034ff30416003a261e2480001180d04249075bcb3c278cfab6d1323370c34bd8e68016a0b6568d4c1bb9474924f8a4d, 0xc853ca780051c1fd48ca0db6a4800090522a44000ad97aa4400090900a38001f7310a0df98450cd1a9460000c8615418003c278cfab6de1c08c06c3743425889a224062814124d5040004831734a5deb7ee079f29a636db, 0xd8784f19f56daa48e09ddaf93c9e7a92000030322444880014c9fbdb2a68001bf8baa6400023c30784f19f56da419a19962e46649929229e1b27629720ea5c001960467ed4b3b90ff2814b80037ea594b00002d64d4b000, 0x62e97a960bdc6527baeec648e6162e97d000784f19f56da82d1af0e0f01dc9251ea3bb08b792d9443ec69ee59875fabba9200008f0c1e13c67d5b69066866594ba9a0d8911490d7618b903f94838e7906c4f31b00014d244, 0xa845f4000780ee3370c1e13c67d5b6906248d0cfba0b46bc38981a532428122229756a4889eea2fa2f5d38d793ca654b1682fa000080b13de24070e13c6e59407b735ecbdde823c7e0dc0553ff4f47477bbec8045f5d7b8c, 0x1a9c1e591943a51f8bbf324091c00030c64614000234de658068cd3ee5f5383cb2aa7cd0e9f628fae8edbf34f85f4000780ee49066e1868608d37a0b46a034f09e33eadb5411b6518360bba032fa6d1e79267e61981595b, 0x9e6f3c93182618c06b3a7c0000312524a00008d3782124882d1af0e0f01dd1374ce9a37d298e04b45f4c290e48e6c1dc19601a4808e18b7a862c000212fa614873b80469bc9220b46bc383c07744dd33a68df4a63812d196, 0x536000dc8f41e800032031062001358310620001863b4e2000060640c4188003870c41880044a8cc7e4fc8000c87e4fc800db36b91ca71a976f4a7a390000c3182920008d013282000784f19f56dbc38e39e441c7f91a24a, 0x2c6f74e5e744a0fac4404632cf506e1197191302ca824943f8458a679aa4a2f1236c91d040a393f21887a19f1e8000310f482e3d0001d34e218818b77156220b69301fc22c533cd8bcd923a0811e96c14d84d1e80002d473, 0x4246c0f19f56da6d8c5bf33683d1dabb97748d1251829e6f3c108000460849220b46bc383c07744dd33a68df4a63812d17d30aee123a6f21c6c1091e13c67d5b69b601a62df99b44f8038b496d092840981c06efbd0559e9, 0x3c278cfab6d7f04c0b496d01c994f6a606d0e6d309207a83d11a6d938e3f8c290e23848c000d9181131860e9b026787f00014829cc28f4000034118212488990587846a1df8774ce9a37d298e04b49bcbe985770439239e1, 0x7743e4cfc4c3f3b68802db60e62cfc8002006148000095b330991f9000077170cd76003507027999ac36d69b19c62ccf16f33e0001019e33c0001553533c0001018b3160000b60e3160001013f27e00006e2e19a16c10b88, 0xc5c3342d821710fe0919d227e5175fed4510dc0fc8f447248c003f8da8dc3170cd710784f19f56da0346dc4c38e79013d82d603051c8004d6304608001b6364c28db000f7f3a27708ea280ee2e19aec0f09e33eadb5ea6db, 0x6dafe0076d4510dc0fca396e2790c588631600006b7104fac1071e13c67d5b69e403b8b866bb031667da18d7daa62c0069b19c62ccf16f316000073dfce89dc23a8a2e84011c80001c4ff5f9d2c5c335fc0f44727e40000d, 0x33e000b6a6f7f08a0f4975711130e3a0e33c67800066c5c334c38f433caa4cfa3697235ccf000121516baaa946c0011b0dd30a67c004ccdaa35ccf0002e85d8baeb82ea000f79762ec0009180dc5c3342d821710784f19f5, 0x28a4393797624600006e2e19a16c10b883c278cfab6d7f048cc5945768940981692da9bc8ba650ccfb9f50454c0da1cdef94c24810822815e7a5e697533cc30cfa3641c704eef171e96047f08130bae08e0fe000564ac6b9, 0x7e2b007f0464ae4009a9806c6540a19dca98400000217118b8668fe2ee4f2261232ec514fcf172bc3f8000fe2ee085c413c898fe0069302d25b5329ed7364838b8da1b85d80016d1b236b5c0da0006e46d0da0005d11c985, 0x3164903c20e0eed0d472911ae4000013fd7e578e28d92ed2d20908a3160013ca6a2ec0013ca742bc000320b2164001358b2164000101432860000b5f7286000669f7256770a4123000085fc145da8dc1efe744ee11d45281, 0x3178609e15b3b61b0cfab01b32e8800002481e0d287733cd0ccf80037f3f0cf00019a3c25018b000264c2bb81320007f021710784f19f56dafe0069d228bb5144370200334fb92b247860ee13c38e79013943d740c459364, 0x5c000650ad05e0bc003883c278cfab6d7f0035281302d25b5379174ca199461833da115cd8b07d4481e792629862cbb93c2b7508fc800018530a60001fc085c43f801a400981692da9bd328663dae6c9009919a7dc7828c, 0x27e514bb6bfda8a2095b7005c770e39e441d586ca5821ae254604bc05e0003202e05c0013902e05c003673aa18c8f9efa417e2b036bb970be180b2b79486581c631575c0bd3a82e7b611df21b702afe1da0e46e07d17dd63, 0x3a45176a288256dc0171dc3c883ab09431ae2c94882e0003f810b887f0600178994aef7d4094526a90df8ed46c6541600606e1530ee02f0001913f0600003f8c0100042e20f09e33eadb5fc00d19b861a59a005bb1d959f9, 0x561b1ea32fc6567c4170000d853cfb98b1460b80000d042fe1c40fe05eee0c28cd3ef860171302d25b537a655187b5cd9201e062c9e19f3b61b01080005e1e03b9241fcee0c28cdc30d0cfb900042e20f09e33eadb5fc00d, 0x3ee62ddabbac1b4d0b78a300019937a8c3c278cfab6d19b863171f76960b763b2b3062c1e792605e62ddabb9446254001772787c41780003a0870b1f71e019937a8c3c278cfab6d19b863171f029e1b0af82e2ee56ccfb4b, 0x46a490d2eda2eeee5dd6dbdc2b90c107f4882545800037e2544a80002d6604a80003a0870b26f518038b6969260784f19f56da3370c1f74ca7b478368ce87f4e582e12a4903c0776864185193c34a76d726db05c0000ee16, 0x1402800001025c280001e13c67d5b6e18c5c4f0581a005a1df6387865660c5002fdc08aed502f000784f19f56da934930a0140000bbe18c5cd2f6d12434a2c06007f33e76c360b000052036095533b6460000c318b9a5a0b, 0x14071d071fe42af3d11b0c60359c500000ee1e00e821c2c33717618d8ecac169a0140ed5159f1140001e60770f007410e1619b863639a005a7239df3c3947331732b3ee74c06ca0b547cf700f17189242cc190fa1ae2246f, 0xe1c36122205bd68685a02e00007410e1619a9bd4602f3c278cfab6dc318b8d002d0efb1c3c32b30628093215168889dc9c7b5db81249136022c05000037e488580000ee1e00e821c2c3370c6c7c5ccacc182d3409bd4602f, 0x16a300001e13c67d5b6a55780935dd0a0160000105291400001737032dbe48b84505c0000e821c2c9bd4600e2da5a4981e13c67d5b68cdc318bb2c82e7f0fcce0049de8ddd080ab3d258dee82f140d2f6d124416a5d1aa9a, 0x4d02c0600e818c48e5f3b5140000f09e33eadb4e39e441d5f6b6b0c18c000060f21600000ee1619b8631734b4168d787124db47dc11bf828bb51b81dc3a4784f19f56db964580c01d0281dd1e43b62800000c1803000026b, 0xc5cd2c92112db4748f09e33eadb4498b2160a38741dd160000100e81d00000b5f31d00030c62e69649182b0cb22520e38b000007410e1619b8631734b771ad905a35249b68fb82e046fe0a2ed46e0770e965912c281e7926, 0x34286c800003ee08dfc145da8dc0ee0cd24676dda8fe000d2ddc6b6249b687953d9625d4528c11fca39488d71e4000f09e33eadb4991c13bb3e07f0001c2294528006964936d15053dadda7a301a8c1657a8e4083c800618, 0xac2448000b0c54d3c790000618645800003a0870b1f705c08dfc145da8dc0ee13fd7e579efe744ee11d45281486fc43012be1a15ce29de3a43370c62ecb2035a59124168d45028566a2c0793cf1fc71c13d06d7440050000, 0x3a0870b0cdc318b8501a005a1df63878656448918fe76a39ad53c024c2800002e03a0870b0cdc5c2803b8782ec680fb8237f05176a3703b84ff5f95e256f7f869c5c31964069c704e83b5d1001e4c6f2bb4fa252d0ba30c, 0x2486976dae418a0000e821c2c7dc17270710658f9823796770669db772ed70c62e0efb1c3c32bdc288cf8a2918a000dc8c51400000e821c2c7dc6682e046515fc6d4256dc0ee0a02ee4f0a402e0000b811bf828bb51b81d2]
private def c_0_6 : List Nat := [0x5bb1d95a2b4463140038871608d37bcb28fafce6b9432c9c1079307e68a1e6af57d1be4dbbb8070324206b7d714e8d71120003581c03800007410e163ee0b9c40234de335e59dc4e0658f99db76a520b4618c5c315a5eda, 0x19b8bb0c6c76560b4d002e71008d3780d796314a01f776aee515a23488254fd9682440001738832c9c1078232609bde59477e7afd143cd03a0870b1f73b87cc66e18c5c034edbb5772474a46ba2d0280629fb488449a59a0, 0x26a0003b87803a0870b0cdc5d86363b2b05a680173880469bc06bcb18a503703cf1684b80001d043858fb82e71008d37bcb28efcccb00d18a5009118b2d01dc3c0cdc5d86363b2b12a91111a1579e254000770f007410e16, 0x398cadc40237964c0cb27041e1f4359d53463cd0548bc8450ca42010f257c3580012057caf80002d5a0af8001ac1e43c8001ac79ca400049a8a6c59430001dc3c6c771008de593032c9c1078f11810483e9d53463cd0558b, 0x79603462827d341dc3c61619b863639a0391cef9e1ca3998b95832bd749bca01964e083c981477e7afd143cd3ee770f99d34f79658f12e26a2d0a586b82436460908b753642181f8341ac000770f1b1cd002d391cef9e1ca, 0x2d27b5f53e83b87cce9a7bcb2c784aa37b5c1add592e2110483e9d53463cd05642d4461097cf48814d09a83506a0002545c26a0006c8c12116ea6c84303f068840000188949700005a256d702e4dc5991b92203a085c4023, 0x4def2ca3be8c2c7dcee1d37167549aa0a25fa883580005ce2011a6f79651df999601a314a001d043858fb92231609f4d0770f03370c6c73400b4e473be78728e662e4dc599586ba717afce6b944e083c9822879abd52816d, 0x45073532bcd72831413940d740d5a5838224324501e6087ade11b4f63795c1080003a08417388046f2c068c504fa6937940c2c7dcee27032c7cce98cdc318b8d002d0ee1e01a8593121ac3ec121b22901344306a001c4023, 0x4ca198f6835518da361e7405e7f4831cb31628c900590000bdb8196df245c2282f0000d5d2035000e881a8006e065b7c91708a0b80001d01a0870b65919a7df1761805ce21c5a704f608ccb20f2609bce9bcb3e651f5fbf3, 0xcaec6c6800002081c6280001a340138a300195f0a31b12a001b806b046515fc6d40d6001a5a0b46bc389225719bb6937859796785461e305e7d46c2976daa68db5eb4888685a06b0000b93780e2da5a4981f719a035fc388, 0x24895cfb8cd01a9bce98591188c4519e151878c179f51b0db4db0a30009bc98021771ad8429f703a035c438b4e0f2ccb17d41e51cee1f3cb3afdf9be84507353293879ae517a8a3d35ae8628d08c14e8a00a300120850423, 0x2483376d02169e254286b8c7073f2166164ccd61b89c4de165e59e15188684b1e305e2d0fa8d86db7ac280000402704e0004ae0772cb4f12a7dd0034b77033410c82c6dae82831dcc39cc51bdf13dc342800069ed2d05a35, 0x19b8580682328aa21fc05b125b0972cad10c36c35800502749218c77bf9d13b8477fa08dc470d10a788f06b40b200010a57696ee35b06bdf273c22eb7d70140be9177be27b868500000772cb4b4168d7873b8d6c95cfba00, 0x4615ca2bf8da8dc02c86b27621835800046e20ef13610dae0430003424e443000502749218c77bf9d13b8477fa08dfc14501a077170cdc2c16c3597234a3e5dd2e57a83086d86b000a04e924318ef7f3a27708eff40ee2e, 0xd90557486ba648d93150a30005a49809c07d6fac289e07c000322ae13c0001863a1380003581dc5c3370b00dd61a98aab58c44258000924ca981b41384de4ede593630bad0d80950009bdfc3f328e4e9e598526c24800021, 0xab1a0b236876c230cc0b38d22cf05a000c5c33446e2214600035e2e19a084492654c0da09c095d6e28c9b08512c2580006b05c038b69692609400ee2e19b85b430214ca198f6a606d19d1f52612702bf5b8dd26c258e203e, 0x7f0fcca39b47968d08c2067728e8410f19860480000d03b8b866e1667b8841726f0b6994900d06d0f50fe9a53280480900037246c6800019b886ac682c8cd84c0b3d679a44618000187e06100019a0770b00d6b9885ac6ac, 0x3daa8824b2e7e6843299b41fea508c4e11042d000690c54c90618000c82d05a000372ef45a0000a18b86681dc2c0376d06b146d73108964dfa1810a711392185a6b0d74710610c3d53ab1b0884d20cf43ce416619b1bb012, 0x6c9b299e32e2d795f29a18e1a981f71ed544a547fbf39c26d0411181b0000286da025b21006420d674f170cd03b858068a36b98844b26f01c5b4b4930d0c085ac0b4689ac35d1c46c9a6061b61431a4786b8b4c1b299e3ee, 0x2480041ec8169a98428d8d2030da0b64c83ae9bb155e1c784f19f56da6d868913486fc54adc2b9436c09000018a106d800043b68280b4d4c710096c80d78b8668834000770b00d146d73108964de5b4b4930d0cd8759e91, 0x19a6140ee16d0c0354966563813f4163f67ac9f20a7185556354eac6602b3aa67c09e0000604f09e0000632c168000327531060036d0500d6077170cdc2c03451b5cc4204887012001b682806b2d24c00ee2e19b85b43021, 0xc83919af6a9cd6cc00d0004168d43580d03b8b866e160b6084e7bcb4242d0c2e8609ed87598c36c83472134cea99f1a0b3cca60699a81a000d875481dc5c3370b68601acf593e41138cbb32d58c8c34400030c6230c0062e, 0xe4fce4f11c95a360000960d60340ee2e19b8582da34231b646c8e90e45c868800710f2d0c84f00004b6d0500d60340ee2e19b8582d82144c82cc2a35e1dd33a68df4a63812d08339e2d1e5a12034d70c5649138cf732b1c, 0x36fafdf99a52b68a0e69ed95af35ca3ea93c4085f2c70d32e2c1a093b227add8120009ac5f0be0002583580d03b8b866e160b6344bb9a50e527b6ccad30e3643900012c1ac1726f01a077170cdc2c16c1084f386344d29b4, 0x320006501403206400185d68d8428000132e21e58eb7706140d00004207406eda0a18b866e160b61ad281302d25b53782e12c0480d0d8c42d7046a711381c8521c3388e213738b4e0f2f586a62cc83c8eef928e8754fbd4, 0x427101726f01c5b4b493003a04b0c0cdc2c0375ceb00a0290e1b884dce2d3827b796554b320f23bbe4a3a711388cdea1b7d7efcdf41772b6619141c639a994f6bcd728bd5638693c40fe753f96c806426e9eba6b7583df0, 0x1a81400001d02586066e160340641f80dd75acf4f050468461dc8727b2758968500006e4850720000b93781d02586066e16042034bb9b40a0fcf4d92018a2fceb0d40d6001379b4362fcc228668d41400013c38e8d01f800, 0x7723708e2827e61c8968c57b2430013f8de8424010000242fceb0d40e40000e812c303370b02130a438278506c80342da0b46bc391374ce9a37d298e04b42200d01907e0b898234230ee46e11c5047022f08cd363145f9d6, 0x40ce213738b4e0f2cb320fdf251d1b95136fafdf9be8450735329ed25ef35ca4e66c9aeb599551a02053889c0d20fc0001d02586066e160340641700d0b60851320b30a8d48770e09fd301ff4d1be94c7025a0d68d08c050, 0xc2c16cd2e5bdb2141bb64167aa4128992a141400070e26e6482800027880dc404f0000080e812c303370b01a0320351a1187722081f9d638e8e9c403f0000480ee1819b8580d019468ee401118104f641726f2da5a498021, 0x9e140c3b070d22fc0100001a0740961819b8582d83f2ee0680ca6f369afc2800230ec1c6790709e940b69302d2fccf6bea0cc56d141e905c481f41a5042819380f3d365553889c30d3ec3609313d2c83480001a0770c0cd, 0x450f34f496d2d27b73a1cb3fa941f512003216d1b82607e1c9b26ba2aa9c44e03e58e618ecd1503200058dec07e0000ee1819b85b2d80de1c2a1bb2711399045db3d0320000e812c303370b01a4de0340c80207e5dcda6bf, 0x420340702e034008490954ca48051a606d0d7130938c43adc9b17433ae20e301930e5ddec925aee0080000204204b0c0cd12a24932a606d04e35b9367100340ee167968740d0a36b98840726138c1986e99d2e80b857930, 0x18ef7f3a27708eff40ee1601a51544059777608391e407c00010802046e200961819a0650301dc2c034a2a8877271c3901a00008dfc145da8dc1eff0d30a064871cf032000d08190320035a6b542e0640001d02586066e16, 0x3884f0f24f902400010812c30334010237100640d1c307c0080002100408dc4012c303340ca0626ca04e924318ef7f3a27708eff40ee1601a5154405907cc1c5f93c3c93e41f00004200811b880258606681940ca04e9243, 0xb547c6f5b0c6037e409000042009e60770f0075d80cdc31b1cd002d391cef9e1ca39830b1732b3a408ca2bf8da8dc0918fe76a39ad5019000784f19f56da0083b8780424d9e601d7603370c6c73400b4e473be78728e6085, 0xd8e680169c8e77cf0e51cc1858b995812773b66d71c7b54eaf701f1618c06cd012000784f19f56da0083b8780424d9e601d7603370c6c73400b4e473be78728e60c210a7131732b024065379835180be7ca15774b4972bcf, 0xe77cf0e51cc18a7dce99f63aa5b53da31d4614b7c9b77d1a88d162e69e9950f9693da0640f8ebcb29b8b32b03e6035dca373b6502505342d079a9e0f29d49e18d8f19bc0680011e07606400021004f303b87803aec066e18, 0xe77cf0e51cc18a7dce99f63aa8c751ef936efa3511a2c5cd3c0c87d1d69ece200d28009e9a6ba3cc10e4c819000049c438b0469bde5947d7e735ca1964e083c983f3450f357a8027980843b87803aec066e18d8e680169c8, 0x3400b43bbb00f0334fbe2ec31b1ce432be77cf0e51cc184049c4270046658f9bcb3ec064edbb54567c401000034049c438b0469bde5947d7e735ca1964e083c983f3450f357a80203aec066e187980843b878d8e680169c8, 0x847e81f0003427f01d8004e40bc178000222b5bf02f00185f16b51042001359d803e001b801a046fe0a2ed4034000011302d2f2cd50357c5b0c0d000005c35c5bdf06a4c0b49aa7c5b0c0c8000056400900003a084013cc, 0x9bb0a801202400002e1cc5c1233744dadf5a74be98d4c2874d06637c41a531c016c0000c0a01400034c659968280000041970b62c04280054677cf196825b51d620f8278000040f8d522f16e0f8003340460bc1d871, 0x39e1a5efa810461adf8abd2a1574358004f29083580000413ce98c98cc1a4000d611e13c0001200413c669f7c468032d05b46a2a004e77cf082c25e5907dac71535165002b1468474ac8f4103e00002b14348c35875a580a, 0x580af43015e11c106ab512d5a36c9b54b0ee00135841082000d0b950d6000091f73b833711eb7d681ace7ebf0d24fc3480002400b0b65919a7df119dc0120935beb40d673f5f86927e1c8000120047dcee0cdc47adf5a3b8, 0x1519e00484b0ee5a4b684f05c74cd51173e62ddf13fd36a51e09a2f426ac10fa6276a283153ee1f80fd9406e2eb8af0a8786a01a40004a8be1e0000020482a0258094019e33bbdf50208c9f9c52ec1c41da437e2e235f86b, 0x1180000101f07c1a4328771516883e8000041a432a354178b0396f908a6ddc601f3b81dc2782e3a66a88b9f316eff4da9478268bdb444e1418a8c362bc2ad403b800024008396f908a6ddc601f19a7df11a003b81a412677, 0x9b6fa9f0400d92667d25d17200032018030000060f71460000601e03c0004b2770460bc3407a084f944c8000c80c011bf828bb51b825cb9c1eb1d87a000008d522f16e2580000c17223c0059071fc399be134bd4b363632, 0x77555a894b626c3d4734be0ee0000628917c0000107711823c4e2710d38b1b186546a82c396f908a6ddc601f4a05a4b680e09e0b8d511703c28c5bbe27fa6d42494782e8bd09ab058e87db427bd7eed5f718639afaa27018, 0xb44d8c4e2710cba4191709d23bd85c800024008348650ef68b430a867e9c44e0bb0ee000010690ca8d505e2cdf2e300f8774e22704608f172f7d40a770464fce297605e7a83407a486fc5fc3887cbafdfeac057a2f84715e, 0x2bc36000030c3834400002b4495d9b865262690ce0bc692fcc5fe4818a808380cf2d834f2e8d071c40867800b20cdc5e8d00000099b8701fa34dc711021e658a28cf00004b3ee8968831400030c4c2fc0000211812d9b62c, 0x1ac1d83b00000407c1f0690fa9c44e09911823c32a354178b03b872df2115c65a2096d8d9b62217233c6896f33a360b484f05c6a88b81e1462ddf11b582e84ca8a1f76b511f720c1ba33c000b1bd43740013f38a5db5fd12, 0x11fbe422b8c09e0b88b81e14651d06417d7f1bc8e9cdd5b2443da4a9321ec0000202407c1f0690fa9c44e09911823c32a354161df7c84519e0b7260bb33ac899fe93d0c8086c16d01c45c0f0760923ac3b800d9b1b475800, 0xb441dc000020f4f7d40bf158090c11a776501a032e2cebef9436e5700c23c5f32eaac1c80000203e0f8390690fa9c44e08c11e2643bb1acaed543dbdf50208d21bf1580af45f55666d90c25b3f1761a400002caed55aa6a4, 0x4002a33b84b65e268000b1b2e264000120041dc66e2369e26b0e8c36a80932c8090fa000010120e49c50007719b88c3ee77cae0904d0c30e40000900219b88d8d87d65e12c3e800e1d93591b26d2a1f4000020cb8b054362, 0xc59a4f4ae4b118cb84c8420000304c899000081278990004fc11b621151f03c13b10c218000020244ff5f95e0465143909cc281dc6692bc461f524099135c398bb375a4c0572b0c1861c80002018630c00016c1230c00002, 0xe1c09025b2fcae1f594487489244370380f04e01c00002400ad1623d0dc38668a8c2d8b13889c0422ed9f8860004782207200005022044000048010692a607c1193f05e7a9fc6bf7faf343904210d68b11e86e1c3359d8a8, 0x28aa28ba9362b4b003053da984ac4c8000047737cb8c05c1c8e98c93e704e3306939fab43c0004d631034800005c382d84b65e10800002df21140f8690845b4071aa0e445c4b0b736a124a3b68d7e73443362c587dce989a, 0x503a8750007bcb70c400027138ef971854d3b8680f4312098930f40013948a18800047ef908a5b40711703c1e4248eb186000010386cad9b7c9b703e800ee671cb41091a89a417ac43c3df50208c179ea1b090df8b88, 0x114000010386cad983ab626c7ac43a8000040e1b2b6603e264fba71138233168654ae61447c0116990c25b3e176a1b47202186f7d4082327e0bcf52437e2e20a2bfd5805405f298600eeaad53f0f44d8620751b0e2445075, 0x7000009002df2e300f8386cc1d6d1623d0dc38148cd67c2a1436944e22704662d66c2ef3288f66280b25e21186c69efa810460bcf566c486fc4a2a8a7fac3c5f3005ca2284c8c00700001009b1320001008a1140000b600, 0xc5a1e92b88f17cd8d99806c5990c25d4267cc014309b0000480101a03e0bd3b8477faee8119457bea05f8a432a6e9c1c177b45a184370e67c2a14308c0f4c00478be00d5083a80000407f7c845071c35c5bdf8d45a4d53e2, 0x1359dc1f0716cbac4a80f11e401820d4bd5a73c1f0004e50b079000005be5c61531b039875cb200c3c4002729283ac0000c4b03600070e15033c000020ea0680f82f4ee11dfebba046515efa817e290ca9ba70705dcfb88c, 0xb00ee060a9d4f89583e0000080901a03e0bd3b8477fa54dd383813633d9b9925a40f98b9a55ca10417800040104208000554bc2080000426c6784b7bea05f8a430c0068ee2000ea07c17a7708eff5dd0237f05176a019, 0x821d6df04019d2652ea169d85c0208000c80313b07500000b2c35411823df76f908a45c20aa3aa437506b071a21040005aaaa1040000203407ca9ba70705ddefa8104690df89455800bdb32bd07c230478bea855598002f, 0x5e940d50b703407cdaa1f7dcfab7c84522e064a9ba728fafce6b682d2f8909bfd12c1c81716d0705dcdbb8c3ee9c44e08cc2d8b0c32c711e07851b62770d8cd34170f78881f869140c688a1a82ea36756e5893ad5049e98, 0x65e3083c62a8cdadc1282407e1b42b62b070000010cf0f680109977dc28d44d678e638a95806d07f8ad7e8ce0000086784b0f68010987505636e9f235135cc41f968c545d46cc070da15b1589b0000c39907b000009b3086, 0xa3407c0000212c069000cfce368825b2f0f1ac4208000040bd281aa16e0680f9b543efb9f516d01dbe4229170929ecb4be2426ff44b07205c54dd38382ee6ddc636610c105001dc3a67cc67c130961a4502ac1363390e542, 0x42761edf89e08200017ebf3fada1bb8ab070000982284e6701bb82f0000080c81a03e54f7cba77186dc2282f05c6a83909622e2ddfe9b528e7adb40380827dd3889c1198b4c32c711e078518b482e1a4506add5cbb5b09ae, 0x450734c33cd728bd5638416cc13c43616c594720ba576c4d8cbbe22bec450d407f09b01972084d580f68bb5e691a09338690000093889cdf21148b96d01c125c5a6f28fafce6b942a64c1f9a2879ab1d281693dafa937166, 0x6e46d8db0002406d8db0001280b1781b6000520d9b043380011e5d826c000023eed98432571389c72184b67e2ec3c0000040484601e1389c4fb82e4de038b693003e54f7c88f7186dc228a322e124a3b8b4f7afdf9be8, 0x3eadb432a35416d984309bc5813c0f26f1e29f52258414822e4eaac35e05f570f50004780b8170000499b19194c3c4000027e60b88a1e13c67d5b686546a82db30861369bcb69a8359462778bf1245d4361327772f0520dd, 0x11828c0f9f70ca8d505869796784f19f56dad984309b76a33b16363c44451b104f2d28404e2714de5b4981178d490c333f17e6fb93fef41b76f8400251ba3d4e6c9d1245d4d7c7b77605c45eae124000010667e690cf09e3, 0x93b7d83f8920009b88510a0000b37210a000174bd9090000b3731080003fc840ff00004774108000047738ff0003f9d00fe001b37748fe000047758f9000175c50f70003d4bf8f5000e1f768f5000043780db0000081711d, 0x21c000dc8cb196001dcbbaaf24300000203e7dc32a354161a5e59e13c67d5b6b6610c26dda8cec58d8f1102e2285a50809c4e29bc0716d4a024822ef11b63d47b8f91fc3fc8410921459909ab0b756f4baa7fa319d0d41cb, 0xc44451da869796784f19f56da1951aa0b136d8b0b04f2d28400f09c4e29bc0716d26007c4916730c52afa5f6218da1bbbe8b7d6c4ba9cb1961b1220ab2c60973a3f84ad4e4d422a1e29f4e6c7b8e48218d46fabf96249052, 0x190a48f7000030c70f500000834bcb3c278cfab6d3ee1951aa0b6cc2184d9694202713880e4a007c871b73d3bc46d8f51ee3e47f0ff21042485166426ac2dea7fce872de33dd48036c000021180b851b6610c7df16363, 0x5c451b104f4de5b46ec9d2ea6bcac0f902fab8d8cef87e9100b8001638447c8000047dc32a35416ed46736610d8b1b1e2205c4502789c4e29bc07169260942df27fce8fa9f89cb13c0607ba13bed0eedd07f3505d24e8f7, 0xbe8432d897448895a1f9a84546c6072ac0aa21045eac04526a492fd660c6ad083d39a0f4000b1adc0f40003d0456bc11000004d984362c34c87c073dd396e50559e90ca8d505ab00ccfcc402507d6784f19f56da26dda8ce, 0x3d20952b15d9251ed7e9c39340880000202407cfb86546a82c34bcb3c278cfab6d6cc2184dbb519d8b1b1e2205c450279694202300f09c4e29bc0716d4a036dc60f51ee699580257bafad0f9ff7e272d3fb941567a40b967, 0x87e6a25340a66c9f41102f3d259c4938c1ee05c0b800024009b30863ef8b1b1e22109ab02a88c03c13d37a5287e1a5e59e13c67d5b686546a82c4db622d28404e27101c5b49801fbe97dab29cbce8e513fa3d39b6fad8822, 0x46a82c4d84f2d28400f09c4e20389801f78c72f3a27fb7c0953ea44b08290e1c19044000010126cc218fbe2c6c78881711476a1a5e59e13c67d5b686546a82c4d84f2d28404601e1389c53796d03e0f4f824d4535f5290a1, 0x4de038b693003efb8f6a7f2c2f750f9ff13f6f8e588039a348518259a8e312b47b26c70d04539b085dcae9b1488ab2be8c205f1beb4e585361481e8003722d8178000042303c3366cc218fbe2c6c61a5e59e13c67d5b6865, 0xd2f2cf09e33eadb4fb86546a82db308613613c0f1694a007c1ef0d7d4fc409a135607eade9f0030f940980000405c1108c0f0cd9b30863ef8b1b1869796784f19f56da1951aa0b136d8b0b04f2d28400f09c4e20e0f482e, 0x7bc298220006e459817000009b30863ef8b1b1869796784f19f56da1951aa0b1365a50809c4e20e0f480e2609400f817026e51bb9cb3807f4b09867ba19a8e3ea34c84cbbdbe19c27a5d36f026000010170442303c336, 0x7b53429825026000a78318cc14c0000203e7dc32a354161a5e59e13c67d5b6b6610c26c0983109e53d38817826ed46762c6c7888171147cb8581c1e94de5b49b1c3410eee7cc60351274b3d5f60e0886883d00035811022, 0x396e313ee744be3d5f9c3f00a6a19b8b932422f2426920b0f849084d12014000e14a82480000c4cc22c0000c00a014000d600a0140000c07a0f4000e14980f4000026cc218fbe2c6c613cb48694202713881329eb1f3a27f, 0x2b804c001b92ae22c0003002604c000101c27bc4816501edcd7b27a4787457bef77d9009fc3f3de8fc1b80aa7ff8ef1d0ee02600001012118078fb8650700b93796d2d24c1b304f10d8b1b1363c441e19b01379adcd0783d, 0x4be0f7168b403c27138813b45a1843665d722edb2e930c21e7569931250f0098000045ddb99cbce8fb90f80e4a0fac4e2714fe5b4981694be0b907b8c026233168b43ee1951aa0b136d8c648cec58dd045b65062acf56dbf, 0xce8fa96389eb0e22c001304c6f373a39447a22c000021180784e27105c9bcb49306e683c1e9cb7199d07aa7f0270fe798060c36fc098000c8030308610009ad60861000048013733979d1f708c4de0b907b8c1ea5b498169, 0x520b40f02e4de9121f9a748a2da4f10787929a470c41a408acc8b60001905b0b6000385230b6000008328aa4aed8d99e2cc8612d9f64d16600009002b45a184364d67c2a80016926153edf94f1240004589c4e24c12827f, 0x203844822012ee30663707fecd33c24c1f4fcdfc015de8ea9efa3e01ee6920b792c0fc40780016224008098788321cc23e4ea03cbcbe47c0de4620151b6054001647cc58c6d8000222b5c28c40000080904bc94cfb4a079, 0x2d24c00f9f74e22704606503c1a5e5a103c278cfab6d00b85f16813116249098060ccfc5fc3f34ac3577a080166cd9989910978b3108291762dac394f0c20c609bb5db6054789a72690fcdea2900a0006957d4da03c0a800, 0x3c67d5b689b01c0e0f496942058dee9cbce88033be781f0268259d32da07c03256c541b40ad392ee5747ce2b0b41597e8533875f642a4402a0002d4690b4000016744ac018ba9361f214dda9770dd02c0a8000040481726f, 0x46a0146787be63688f09e33eadb44dbb519cd9b1661609e184a79d305c9bc2d4f39f2910e1aa587614d2e9688fb58ec88510a20007d9922231e4d4114952168000020c253c028cfb448d43df314de7f5b42657f051de59e1, 0x5f01a40011e0e81a40000200a80032e7719e12c070383d25a5379fd6d0995fc14742058dee9cbce8a2ed12350f7cc5e59e13c67d5b689bcf03e00496d26007c30815b8cd9827cdf76a144ba936b7414c128510000080f865, 0x8160c8374f38329105248512e00006032064001358320640000167701cf74e5e745179e07c2652d24c034bb596c1d126b66b8c22c001b98061d0000020707a53796d2eb9dc073dd3979d145e78b743e6fa1596ca1a6f162b, 0xcb9dd2b8383d20b92b62aa721b58e1772bb8746762bdecd9b58b63192dd03f894af22d80000200a33ed12350f7cc4f09e33eadb44d80e7ba72f3a200cef9e07c09a01212ce98383d29bcb681f2ea4d8458064ac3e5da977, 0x3eadb73c0f8c541b58e628c3a36e4ed1622db0b58ea717fbd45f8000707a4b4a6f3fada132bf828e840b19ab2ac66c5fcdd34bb6c6dca41b6000dc9041b6000e982e4de1fcb4407190002bcdb113c31000002ce8da132b77, 0x7f051d0800e0707a4b1bdd396f2cf09e33eadb44d8b6cef9d145a507d79e07c25705c4c0670c40fe5a0640c904a2fe8c5cd6ca16a6f8bf00000809065cee0381c1e92d29bcfeb684cafe0a3a102c6f74e5e74516f2cf09e3, 0xca8d4028cf0f7cc500677b442680484b3a60e0f4a6f01c5a40f9fd6d0995fc147796840f09633c6f74fa9cb6db9d04da8b0a225c5b0bf76a5dc3a5396ca1440000240074c67da20961940489a46a1ef989fd2d29bdb4265, 0x13474c1726f02e4b83ad8db7a168a7cb2a7c1fc6d8000045dc25865cef9d05f9cbcf00e0f482e4de038b696926171ada36609e16850afd9d52d8d91f0c5704d7c017bec05c00002a513cdb312eb8c3100011e5a02fc00002, 0x1ac3b01d0000040e0983cd00a74d0001f25c1d6c6d4709e8b63058a0720e40003a073a901c8000045dc32a3500a33c3df3103f6e86d9741b60000101f2ef6e832a3500a33c3df3119c12d00677ce82fc1c13079a941f55a2, 0x1b626c206c306ae213827b7967701c8d92e83200bd3e0ea05c0000205c014f997719e12d00065cef9d05fa507d56884d0094ae74c1c1e92d24c00f83fa8cd94d9085c2d8b104039b8c13e09c6023a0eb57699dec0e40026b, 0x80923519e1ef98a00cf1688dc4b22d0be00566434bb6d7205100032943839000008028cf0976883d9d34000e01716d2d24c12801f0ca8d40489acefcc428ebf7e6fa1328663da2bd0fa135619d1f53cd3962fc62177, 0x2ef6d050cb6dc28d798ab06de26ea30ce2e816862000004940b69302d2fccf6bea0cc84d32a1f00a05c170f0d7e2bc668cf0976883da004de07c970750560e546cf3b1a8d7989776cd5f72c85129e772debcb1360d761885, 0x9f04db321319f6883d82e4de5b40fee146a02798e595601444f0d613610361c858cc0d4e23884e07188eeaf0a2001da8ceb74168ba0d6000008b48054004c10981fb8c33ed107b05c9bcb69f029e1b0ee3cb06aa3361cef, 0x38510885000008b69302d2fccf6e74396941f50664260140b82e1e0fa35f8cd19e12ed11d34000e0f4a6f03e216e336609e31209bb5b68146944629e6cc812244d6d0ed2528c2d12153dd9419215b5c051000008029d3, 0x479b60db0000080901719a0146784b4000b93796d2d24c12801f7e6fa1328663da3c130213ce8fa828a4d17f9dd8b82b36db0c1ab884e0f2cfb0c096ced76d8855225a172154267370288000c8030428850009ac42885, 0x3f3cd2222925d0eeab84f1e20000100e0707a4289694de7f5b42657f051d081637ba72f3a3cb3c278cfab6d00a05cc40cf0976883da0005c07c308db1ba6d84bb6646bcc68c0ec2ee168670ee0006e4a30ec000479668dd, 0x1c0e0f49694de7f5b42657f051d081637ba72f3a0cf096d987604fb44f2cf09e33eadb51a87be6226c4d00905c07c6b05a04a4d8458530a6000010ee01c9401c1e90a25a5379fd6d0995fc14742058df580502e620e9a00, 0x3c278cfab6d05c5b6da0a1dc218e5b05a0000087700e0707a4289694de7f5b42657f051d081637ba72f3a3cb3c278cfab6d00a05cc40cf0976883d9d34004c00fa35cefcc54589b19d718278539e70ed2205300000802a00, 0x3eadb40b98819a74c488634889294cc8593c1b8684171f6168000f10a65dc2980000a33c789921dc145379fd6d0995fc147796784f19f56da039280383d25a5081637d60b8b681f0a6c5cd285a25d5f4488a10a60018b9a5, 0x19f6883d9d34005b40f85a46a26b3c73102b8a84d8ce12e1b47ce2b5fb5f5225799103202b015000014679922ee07d8b9a50b4eaf7057d0b40000900200a33c25da20f80935b3170a601828a6f3fada132bf828ef2cf09e3, 0xc2374db09746a26b3be78e634647ca8b1f033836828c578547dafd610446b49a00580540005d058045c31beb00768160000040e0f48532d2145379fd6d0995fc147420574bb80e2c6f74e5e744ac019e59e13c67d5b6805, 0x5a9e7e7802e000010053a69bc0f8170a26202980602b0ed224f387e0c80a8000040381c1e90a25a5379fd6d0995fc14742058dee9cbce814d2b3cb3c278cfab6d00a05cc40cf0976883da002da07cbb95d3240541924d, 0x7f051de5a103c258cf1bdd3ea72d02b6dce86d86de77cf0d994596a1d9789da85300000867da2096375268324000e0f4a6f01c5b4b4930426199f8be27f0fcce03ee4ac6db7a3dd1359df3c1cba72a2c7c1750503e5da851, 0x4c4158000020cc054029d34000b8b493003e195e794b1e16d2e30c476a13e098560000086784b4005b4b4930064934288537e6198f6e7417f9dde79b629750b61bb506a0a1380c00a2000010383d29bc0716d2d27f5b4265, 0x2d29bca3a102c61698bb0c76a194c40cd796499e79e13c67d5b69d305c4c2e34b609eeae1dc080d81fd471c13bb5f02e800004039ee9cbce80e0f496d2d24c33be785165aae35b46cced47605a00005402a004ca15b3be78, 0xb4f3c9305dafb508970560000080281f02a1442b3f34de8006784b7f1bd01c1e92d251d081630b4194c400e4a0face982e260ed42e92e298e31079f3b1b0202785d0000080901f00a8006784b02a1442b3f37f1bd01c1e9, 0xf68d40489acef9e398e2a516c684db1cc514e4c662b550c36f000a6b7964318000049bebea6d488cbe1da8c0ca8d79889b1f34e4ba05d0000080f80502a1446784b4000e0f4a6f01c5a5280567f0fcca3ef4796840b1beb]
private def c_0_7 : List Nat := [0x2a05c6784bb441ece9a6f01c5a49801f0a2159098062cc199f8be24dcfe1f99c07dc95b7a3777ba72c2ebb50c6194c443b89b0204a0510000080900e2d284df8bee7ba72d2b1300cc701f13f22da0e0f4a0002e33c25da2, 0x4000540b8cf09607d8b82434a89ba58564dc5990994b0bb5082e8000181742e8004d86eada57d46e1740000202419466b1705c9bcf0a8c3c67d5b69b6afa9114c99e20e7043fd91af2c14a7a8e0ac0000116d0707a402a00, 0x420784b19e37ba7d4e5b6dce826c2995d4ad8a87c86dc5622f0ab08ad20b1e665e346d50488050002c70609100093514d7d1160001c1e9cef9e0c7be82d2039312657f0ddcf72102c614c2d053000008289772da0e0f4805, 0x50007d05bb846a6154292bafb4f8192bd00c3ac2880003e22c028237115a40a82c0000b1e61a31e76000a80000407cb496d01c0e0f480540033c3dda20960540b8512ee1751a8091359df3c7314c463d32b777d0fe0f73cb, 0xb440149febf2bcf7f3a27708ea281194503e22c160510485d80489acee1c42ee2a12e1b5838c4cbcc2816000061868620001636b44b80000408db288e3f41740000211833c25da200a08dfc145da8dc0ee3df502fc521860, 0x960b01db170caa15860cd256a38e09dd1d15f03083b00000802bdfce89dc23a8a3bc05c1617711833c25da20f64ff5f95e046517869c546a0244d677cf1cc43883b2ec1768962a3181b715b130b01ac1d8000042306784b, 0x66c12c14a000f015d291d218f9d13b8477fae21da87a61801ab6cb63ba30045051000009001f75802cf16b6657b5581000004000400800004048028237f05176a370502749218c77bf9d13b8477faa29c41de11805c679dc, 0x3a407ebe93e1802642880000401411bf828bb51b813fd7e579efa817e290c2b9d203e0ed0000117c23d291f70ca0819b04b0f18b598e2c0a2d96be93e1802641d8000040481d805046f7d40bf14862f9fc145da8dc047820, 0x28bb51b813fd7e579efa817e290ce29d203e7dc460650022f84782066c12c3c62d6638b1b28512ef3ce830c0132080000023ee230028237bea05f8a4317cfe0a2ed46e023c103360f18b598e2c6ca12d800010ca4ff5f95e, 0x4864b9001d218e08ca2bdf7e2a000f83eb1a3ac308510b00000102350290defbf128a0f86784bb44fe36a3703b8181002c000c23a9f671256cbf58b632a1532de8590a2000013f8da8dc1b32bd07c0f80000207601411bf8, 0x19e12d0003b00a7480fbb52ee16679a851b19dc140710d6000010321800a02c8000040806784bb4401411bf828bb51b81dc7bea05f8a430c00ec0f92e0360e42c1779e70fc30806a976f42c858000008100cf09606c02a81, 0xba00001012040800160cf0976883d80527fafcaf3dfce89dc23a8a38a3ec3d23501226b3be78e621c4bb05dc552d04b86d6386486c9745fb8a088e2bcc8d6c056590580000102019e12c1d80503ea1770cf30f400001020, 0x8582d6f5a200ba0000824b49c880fd1d40ba0000106b00a08dfc145da8dc0101dc7bea05f8a430c0800e90c750007c1605d1b039ac6cb257a0b00000204033c25a0000aa04e924318ef7df8a8003e0a25b07157b9dec6a85, 0x3b8f7d40bf1486181002c071015d4001f0d60b01906107c1442e8eb6ca91142d7946a26b9892b2d1ac5b7b632a1530160004d69c93c85d0ba000f7bd06f2907673df7e2b01da17ed7efe0722432c0e336bb970be1764a3b9, 0x11823c5981a7973cc1019108afce350660580000612704000114a4d7189c37cd620353cc0f80003e014e93df500a0411a437e25146383b0408002c02c49a8a679d8d2ee0f8028000040806784bb441ec028237f05176a370, 0x7971a946066170160000020707a4b497776a7c13888cc5a23c27a10a9b020a50510000081717776a188e99f71198b4328a311ed98278786ed02c4fbcb04019822c6a07c000015a210c33db302cc5a0ec000024de8a5269f7, 0x9f0221fa8308a45c35bcb8d4a30330b80f40013780e2da8a424947717afdf41cd251244358000042306784bb440b8f99d33e19c597eb1d5a32461119824174000024de4c0bbbb5452934029909e76341036609e09c22c08, 0x6119c5a8004de5983326e170a304c80005c83c28a000f41603d0000040b9da9f71198b44b8510ca28db304f0f0ac1bb09f0cc14400030c6625c0000205c83c1285140033c258580dc1e8450000049bcbbbb54528002eb66, 0x1647dc4662c11ed980d587114000010383d20b8bb83e0f47cc49a711398b44004f6d10ecc307a0000081720f4de5ddda9f01150483d01e1181602eb6609eab2040a55061148b8998d4e2de58b528e0935f89a39b2643d000, 0x9e6080229176ca0e09802e41ef34f4a6f76a800e98cf3e76342584f810266353cb28efcdf40cb8c4194121120400000102e41e5dcf807a6c6228162003a61602e8a56cdabc3d00005c3248cc1214a0000102e41e4c0f9893, 0x96cdd00177452935566af12c97a79e77cf018d3105a1cefbb3a03e0000084602c11f8b44b81a79613c9b1c38873e42002c0000081c1e92ee0813889c1180b00f03ec5a144278931010edb4186040000012292ee9343d096, 0x4000114a4d00a5dc0f8203bcf7d40a770479d1218477f0e20a28c77fbb50f23709e623c16126cf007c001a12520b00017703e0ec100200000081c13005c83de6977040308162003a67cc2c03e6ccd942e820000008090cf, 0x3a27396832fb8dac59983e0000081026f2d24c114a4d00a22c164f32789b9e596628023d09dc60760001c1e94de5b52901705800114a4d00a748ef3df5029dc11e7448611dfc38828a31d453fd279b50f24f36e022c47817, 0xdae905c817a3a2ea8e7388716879ee3d7784fc1d39477e6ba890b9b198e338759066f68832844c274b12f32fd8d8df5b6b11da19c44919840110000b15a05e8e89ce07d71ad162e63e1458e63a0b000309b200a20005897a, 0xd7e2b9e69213a2ea9ebaea7e8df4f280323e10e6f051c5d86197eb1666d4f2d067000040480b172fb5d20b902f4745d51ce710e2d0f3dc7aef09f83a728efcd75121736331c60516398df1d06a1db08c2880002024058b97, 0xcb400c00090162041c5b97dae905c83aa710879e117a39cfc1d39477d04f4a06bf39af11ee3f3242745ebaea7e856c15f0edc1b866f0583ca110020670ce000480b1020e21c5a1e784fc1cbed7482e40bd1ce74e51df9bdc, 0x56c5cd2f0e3245dca013d0cf78401858b20cdc220fbdb62f4018001202c408388716879e1397dae905c817a39cfc1d3947d7e735e23f37b82b9e69d1754f5d753f46fb785685b43ca00c0211f0861471761865fac599b53, 0x3e1adc122b0cee0fc940d987f048370040000084788c19e12ed102edf2e30f99d34de7c0a0003135ac7568c918446609003000240080b1710e2d0f3c272fb5d20b902f4739f83a728fafce6bc43a2ea9ee3d77e6ba9f415b, 0x8000012293e0014101302d20381703b3200640d1aa0e425b7c88f16ef88daec3718114461cb43eda01a9173a633cf9bc67dd688259cd006175b32ac1842940209a65e092488b50dc00c0000211833c25da204074d09a29, 0x3e6772d104b65fac7569cf14a0100000549a8a40f8202609bc17003278e21c5a7079651d0788f280fa2c693d3201740180000407c018204520100d07212dbe44784511845c6784b0361ae1f80300007c1022949a22e7982c, 0x7109b9c5a7079651cb320f281afdf9be8426734f693d728fa80219008280067e71b4412c0c8bf25d6340f80023c0f80c800004048022003ee9c44e62d0ca2d059aac66c12f250bb67c30f4a2020080000102e1199c4e98cf, 0x3890481f00000433ed11dc05dbe5c61f33a673c5283b000008460cf0976892816d2605a537ef908a45ca3bf33dafa807049717afce6b944dc59909b8c2a6014026713202fc0cd8d25c0800000205c9bcb69692609400293c, 0x7180b8e987e21a10c218000c8efc218000040484600504009db32ac07613c6784bb44770176f97187cce9a6f08a45ca3bf34ca5b407049717afce681fc55adc12009cef9e036e5963898b1400a1f9921d286ed05265918f4, 0x7ccbc13820000008090276ccab33b82462e23067a26e97d33a68df4a63804186519a12ed107ccae13d9b9dc05dbe5c61f33a69bc2291728efcd3296d01c125c587d69eca019c23087b6f2129164c8474266a42809c006f9, 0x9207cf488c19e12c1036512c0cc1f0248c41cc1000000433ed13b8d6dadc1d83e00000867da22da03b7c84522e125c5a6f28fafce6b940704c0a9bcd7e632df4077134d88c6824a744489c033000008460cf09768802820, 0xc2c0850065a6a3ac5ab065cef9e19a0a8096cded12354161b58e00ac51875d2ef6d05ac99ce91d2e104108000c8c8420800004081006f9718015b3365008104c80040000081c1302a6f3537ef908a45ca3bf3196fa0b680e, 0x30c5b407049717afce6b9426054de6ac703c940b4bf33dafa93716642632d32a7b71807c02886c5985a8e021560d8cc807212c1e356c4e66c0607e5be05810060c999d49292ebb5141246cec8e63414b2c0210000080962c, 0x62e8381002444dd2c259e13c67d5b69b603407c01d7d0ac911d597233359e7d0d3aefc226002100000809337602c30f9020000081001f700821b160216c401000002040800fb86546a82d37ef908a45ca3be80707a44e271, 0x60ac3022015088000480440880000b56c0880000120019f9c6d104b65e10c00002008f2cf09e33eadb40d01f4de5a4980866c58b0fba8c40074c6789a0966d81082c9e69121d80609f718972244861000000200a011e59fe, 0x80904b0520b8b68a15fc6f46bc9e1d3b54e1851000008090047960142582941c0b41716d0061105082c37a4082885625a110000ad0552942b0001201442880015b31028800004048023cb00a12c14a0e05a06801d6d, 0x8000001012008f2cf09e33eadb4b4a100340e017130006014203666ca10cfba7113823009e2d0caf345a0b346acd998a0b0978841682941c111a5c8620dae725b1acd8d6f2c34d0a35b5828d7618244de8e71f4da0e0013, 0x1081adc60a322b058358001ea654d4c4f0d60000671a0d4000067190ce000067180ba0000101308012c2270e05a01da58440000c003807000008095a2c4621b870cf19ad985527113823316b3666399710e4bd04c69af66c, 0x4de00cd00d141c1f81046b3463cc0acf71781c800030e421a80072ee4019c0000208804c2000479600c02f0e05a0a437f1200e33dc220e8029c44e08c2f98b7110bb0ba19d9c06a0d7c6f8e00be3bc78058000ec0781726f, 0x12020c4180015b32441800004800099f701611020333c5ad985c87667025c328670d5c8f96872e05c983d07d019caf960720001900672a0180003200ce521f40007ae061e800008e4e1e80001e400014023cb0167f80d01f, 0xcb295c32e221389c59b80479600c028760e5a9044b54d59a3035b2241d8ff31b1a0d600001012026101001f74ae19422333c458b59b01e00a011e580b3fccdc01bccd49bd73220e8d8154f916c1a620c8138e3be4b444800, 0xd041c3320726bc1ac00664cc6d198d63f0e40000101240002d9b8130807dd2b844667888358c51a3a244262d6cc2e40f005008f2cff01a0068381046c2907c9828150e01c000002024800099f701611020333c5ad985cb36, 0x6872dc653935a0d0000640680d00035e74a1c0000020d6230e980b08804c20004796784f19f56da0680fa6f0ca6d9460210593cd2243b09e16f2d02100000805b3708804c2020066ccccfba711398b432b66cb21af4bb22, 0x80011e59e13c67d5b689b0d79dc4600966e110b4a1003407c98250cb39072f3666cac8da0702d63a5f9307a0fa03395834ce8fa9f89cb17e84db9d8d0324b80c800080325b19d30707a41726f01c5b4b49307dc7b4b0bdd, 0x4049b3365c5428836e280680000106b11804c20009cef9e03861fd040640c80000404835e77088c7036a350161ef9881308023004b3703202b2432368095f10e80d2ed8da8041d22064000020168d43df310ce1ab91813, 0x108224308bfa319d0ce96188a1f80000403407e79d7d058224000020d60873b88c3a6110023cb03407cb49304a001522144876184035c625ca2df508400000b3be7817f9d1f721f1f0a2cb69302d297c1907413e01839000, 0x7dc959dade2108000322931080000101202610010a350161ef9881919b8a19406b1180270fb37d18c97648b0697907240047969bd461e13c67d5b689bcee74c029fe0885a50801a03e0e0f4e5a6931e724a0e0820833e87e, 0x6ca1f827c3b488212798894c463ca6bb50c6995f40742c61f8000120040e09806b11807c023cb4dea30e987e09f0ec423cd48804c1081919b8a19462a6cb9e33b840012110b4a103d2038b683217e0be1fe744be27c1614d, 0x26100460090320d0393b50707a4b48044219dc5fe742c21843f3cb3c278cfab6d46a02c3df3113674c0d26f2da9585b0f92ea210000120040840c86bcf19dc461d308804cb4804420f2c0d01f0707a5378cd5198a19462a, 0x4c463c31be80b458c2d0000707a4073dd8c458df4084000008098440d60840c834080011e59e13c67d5b6a350161ef9889bcee230049694200680fa6f01c940308bfce8fb9f587276a210428692d14603480000411035821, 0x3eadb51a87be6226f3c67711874c029fe2d28400d01f0707a53780e2da4c001bee3daa2d0fbf30e97187c0fb09f2ce1da942d1a42eb841295a371024a35f3e4058000041ac10e78cee230221690088400d01f0707a679889, 0x42004c2206b0439dc0c8340d2210e5e7401695b1506d6398a00200003e0100d169420110358210260641a06910872f3a3ee43e02dda8ec016000090020d2169220130801f82206b0420641a62c6c602d9be8c008f2cf09e3, 0x1d63f0b13560323600b8f276a3ec0acb38295000e2a0cfa07000279032064000ca44e06400002024014020237107f99bbf828bb51b83010171e7323106527c8e4813000014020237107f907020016000010122d207c0201a, 0x6a005c00004046e2002a813a490c63bdfce89dc23bfd3c815d22019b68184429442d00640000211833ed1009cb20133b87100a08dc41fe66ea04e924318ef7f3a27708eff4f23f828bb509e28a7e24fd401de006af40365a, 0x46a0244d7312ec04e5a0176ca0240000203823067da2013964026770e28d43df312ec26811b8800aa04e924318ef7f3a27708eff4f213fd7e5789e28a28bc342b9c53bd2d08008e1f805c0cd7d10a4acb444ec5813715e15, 0x18ef7f3a27708eff4f23f1118180679dc012c5c3282441c02c6692b44ca3ba5b051ae0569e29102e06449d910120013c8190320006522e0320004801702e0000b56002e0000108c19f6883d80427fafcaf005046e209e1c5, 0x66c800fb8651542cf16b66c58d88020972ecf7d40bf157a9c53b89c0d090c5f001046e20029d218f9d023bfd3c84ff5f95e278a282b9c53bd2d04744e2ce216da4f34a402c0000202401011bf828bb51b838800aa04e9243, 0x1de00c00002024014018043a408dc414501212c148cf41c7dc460780038b459b00ada3186b8c037a0040000202401011bf828bb51b80050128019b1f74e227059865c5b8890880b0268ff268bb67e8047e9f201200001009, 0xdfc4816b842f81746789c4e22ec4664a18680810800002ee4100000060b80f8000065b40e00000605d0801900000cb481700000de581500002ca381300000d3780b00000c029c00120000193000a00001a6500800000802, 0x5235c16b05042f2ce38cf1180e0f81bdad2348200000020080f81c05c0800184b05235c16b052e4085e59c719e1e316a713efc3803d5f0fe59e5d88297d2744a83800008cf482e00000c1c02300004801003097c3803829, 0x16627138f0e00e0a416b0508081896f083b4110238fa1ecfe1f9cbede8200200000040480182179612c169e13c67d5b68403b40a46bb052e4068deca649a0b2fd8470000701714f0d95e276167088000018010040480f84b, 0xa421340000200207c0e012006080160a1042f2ce384b19e1e31688c3efc380382905a6f4289024af30c2b12d08e0000100102400c25829db35b5162290880000100103e08001821796784f19f56da71c258cf3ee2303c62d, 0x4012c148217964c816a0438fb645082c94c91481229986110000020020700f812006085e59e13c67d5b684b053b641684008828416047452135229061746642b040000008008030240840d04b053b6416a4d452914d2999, 0x8812c14821796784f19f56da7749902d40871f250cf1389c45d879e1c01c37f127085f02e878c2e2300f6d9ad2350114c38d628c288107193d4ca8510009ac08010000040eb810000040709bc0a20000080203807c01812, 0x2080010030808a410bcb38e8400d04b19e2300f0781389c60b82800c4b8493ea4fe0a0000034a01000000200200c10bcb3c278cfab6d0960a76c82d080810ee8440a27c126a290715f01c0000240040100304007c05840, 0x8e66426ca417403c000020460140184b19e7dc46078c5a2cc4e271e1c0f5e682801e1472582f6459300780000407c0280b00612c6788c07a0e0bb8210347dc3c62d166cc716365e1c3e807bf87e6700c88d5a4e14400017, 0x756361bb25b1f87f4b1b686eefac4c12ecef6d10033347f888178000040040181266f6b8b6028050000df9d00500000180e0420000100103807c0181204012c16829db2085e59e13c67d5b68382eec3007a2c1420b022245, 0x7dc9944027f9a80bc000020020700916cb5ccdc1402faf40e23c9721af0fa7903cd59a242a0104f6784f19f56dbba8ee8830200013583c0780000180b0aa0e21f0380007bcb98380000800102e0060842000f09f02db3086, 0x6cc0400d81eb680e23cb1747edd814659cc8ca5a49c2c847c89612a79604000001db2c30140380000080082300a03c1000309ed98086d98f2c5d3237679a3f0feb684ca39dfc6747dc3b0f42003ee27017a7102000001820, 0x9e04050c0b0c41b80d81e1180f01207cd6c0f4e3bcb07c0cc080000412d8f80c28cc0f40000f0060080e00104007c0581e11806c310a146bcc73c04e4f671e5b1f0827198f99367191294183c0000080781201600cb6337, 0x2cc83ca382b79bafdf9be839a32dca4624007dd3889c58e61a8e03c0000080781201600cb6337b680e23cb1747edd814664652708f912a7109b9e596628e53b5fbf3bb29951921f0700000e01f040008078010061edb3086, 0x32813c7e02c0000080780b0060800f84f6cc040160380360f01e8650567dd462433a7020a61f37180400000200203c0581f04000ce384f6ccdd8298f571811451c6a13e1981e80003e02c1180500603c173884dce2d383cb, 0x79a32df41f74e227163986a380400000b03e00c0100f021c38168290dfc48038cf6ece113889c119934be0bb03c6602e8760580f5f9a707964045188f2590500380001e02c01802e1c33dbb1f713823059e4d1778b4cc33d, 0x51ca583602c0000080180b04007ce984f6ccfcc3346a08aa0e0444e1e00b00001f01608c0280f05c00c013884e0f2d0794779afcdf40cb02080019c6207c0901480003e014118030160b9c438b79651f5f9cd728fcd3820f, 0x520b0fba711382303281e66c0f6058fc1467f52db682c60bdeee7439601c0001c02e0b81080f0040040582003e00c0904f6cc800e98cf66f6b8161fd6d0995fc04942058dee9cbce83b18b865db2335461058105c89907f, 0x14f9901f826058000058210800081700301e07c1000100a05ce5bdd7dcfab7c84522e51db438c6cc218279f74e22704662c58e6180f33311e28db11a689d05e7501832f6f9560c10520000100f04007c1702100613db3007, 0x3e708e0441330c65d5603b05833416b2f04e01c0000201e0800181200233c4303e048ac1bb4eacb23685200a07e09b3202d0000140100f0400480180119e1ed00368380fb843065c2c1df162356ed9df989a66393a8050da, 0x13cdbc160000160080181f04013f7c9407180a44601e11e28e0b82900000c0f820df2e30e99dc3e704c1480000405c0282103e0801700101e00db308609e01c0d1aa12dbe45bbe27fae30e59b578cf75b43ee052800e99dc, 0x4c0da1cd2b0ce8984c35ba15e365e6cba58edbede89e05a0000080f00407c1181c00a05c0184005c081b30863c278cfab6d3ef8b1dc09b118cd80f09c4e271c27a0f146f344fa650cc7b5b42b0ce8fa8c35ba58e366decba, 0x2c63547667407e000df97107800070a5907000000812007b64d290505a0000102e04200db30863ee9c44e62c7700b016bf87e7bd0b182f7bb9d0e582c0000040e01704200c1701f046014101e13c67d5b689b38e994331ed, 0x6380281e0001c28e01c00002e0080580f02400401b6610c01cbb829034f2d081c705880067b37b5c64816c7962e490d01a86ecd2c82e59cc8ca5a4e420829933e8380785bc9683fa88198a88070000b80180f040fe1f9ef4, 0x37212022000010e0804000011c580400000400409003db233ed73373a6ddc8299205035d7229989a2501400000403c0908c19e1ec432356ec26b3bf31cb38a836b1c0140fc0000201e0484608662e491bb09acef9671506d, 0x1583a9981302d25b40710b11bae0220871106682f84936cdc10828f7e67037a3771002ae0f9e9db6454b19b37180e881808000190072507d6fcf7a080260ca03686503a115ec83a2a49da6783a000ca1f989dde820022800, 0x5180a0d29ac35713724e2801002000064642ca0042200ca11993e52d2ec719164f01000032030650c858cf180da0218b9410ca0340e84676185993b8467b0dcdde7dd2ee0f20b1c6458cb1fe464bcee21535fd1fa7b44558, 0x89a6481680800003c0108c0503358e065cee0c00000104007c018123a6ddf6c8282e46960407f128a581400062e0380e80001f991bb00e00002c0182003e74d418997187cc0680000402c17003024230679d30780fc328cd, 0x7baab0e58084000799b3333ee9c44e09fcb225f160804fe3485189b6c42e1c6031b7c094ac45e2ee575368f96343672c41918482237a9bad21480380000a008008030ccfe1f9ef43805993708c3a633d9bdae0100340e830, 0x60000652bc03c000108400060040b80501e01c06bdd7d672c1c674b8ca2c0e80001e8019b1f7c5a2cc068000040041080f03e0140b82e04000c0e36609e21803a132cc90c333f17e4f89370387f0fcce03ee4ac6a8e3ef4, 0xc59885b28341458a9af35b0dba0b0a80ac8397970b40e05a5f930410f41f40672b0761400d3cb421a60f09e33eadb44d81d7dc078b1e747d4fc4186bf7e6ac09707515f626de8310180003203106200135ac40620008f058, 0x3d8879df396784f0df7b97dae8ede405c1c4131d39476d438c6f05e284ec9bc1cd73ebd9fa8ae79adf41b836d2e044000010240081704002e00c0781f00a01c0688c19e1951a87be6219c35723cf19ded109a6ed6b99bb63, 0x3e070170230041000281701e00c0380d11833ed1065134033588966ca8d43df31cf19ddbb5ae66fafdf9be815e198f698f79a84d583ea19771ae6d280364b84d992d873c21e0350220440002a1940440a0ad094058548e5, 0x7ba72f3a01a6ee01c0688c19f68b2d5c6072a2f3be7162e0903e05b6cb3ac5311ad70372f68260220000581705c0840100301e0800380d11833ed106513403358b650227f5b42657f051d081637ba72f3a2561d803000001, 0x1e0306680701a23067da2cb47f4c43684cafe0a3a102c6f75f59cbce80450980607095804043ce3ac71505bd5acd5a98500519e01a6a4d30039a42e10100000582e02e0140780204000c0f8210027f5b42657f051d08163, 0x24028060cd00e034460cfb4596821e71c5416d9a86dcf00ff1464874ac8f4100e000008078120183340380d11833ed107bcb4d9421e71c5416d9a86d46b9e3988340e1a0991e48c820280500001605c1702108000c00802, 0x1d2680800007c1180208005c0280f0400b81080303801c0688c19e1eed100c011afdf9be815e994331ed1e0f350fa137d432c0500e12d7181ca8d0eb2b815cd22ee6c91ae78e62366dd602ba62057c62b00e0000100f, 0xcf00180f1c743f05c7c00600000407803cee1cc5f9c7ce836c0900000403c0380502e00f2d08c19f6880631736c1082dbe2d860d5e580ece20cc4b01100000800dae66e6481680e00000c07807040dd83900c00001c1900a, 0x22000069f701c0000320001a0000300d0180000100502e03c1000800e00c460cf00cd98063170486d8070b77c5b0c5f82b06a9c1e585907c0cc1389600c000038020020281000800623067da2cb4045b2843ce216c09073, 0x82e3012d9fade858d328807bafac5c1cb0319d26a2560460000181c01a031e58100520400000e0240185981e00001c3081d000030013660380000689c03600006a7102c0000600200613c0a00000c03d9b01200003801065, 0x2008db1024000070430230000380e62c0200000082001001c0300b0280700900a0060080600d12c040e3c17180e312d8f5046fcc7e0662ee84c1600b0000480080801401c17016036084200140060800e00e004258081c7, 0x420740281703c08c130240160801381001405004028006034bb829034f2d081c705905cfd2131a4fc5f727f7bb6f8e58251f23660ca08ad31bd838221a20180001e01a25c1400001c0730b02700008c0780300e37413000, 0x2c07017801000030088010140f401000002048050200280580d80203801c1080d03a0140b81e00602c1200604c84d218667e2fc9f103838027df727f354ab0603ddb7ce30e5958a72004000010180700900203e0180b01b, 0x4000020050080000f02602e0140e80db7c0140000200801000010046698020000020080100000687c01000008fe1f98090260680a8190040040467400e0040000300e03c5f8070000500300b00602a2b0080000380d801, 0x20020020600080000a00401801000070070060291380180000200c008000067f4018000020140280002c0b80d98600a0000080500200001b6800a00001005004000203ea00a000013ee]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 666115 1755936 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3229 91 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1755936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
