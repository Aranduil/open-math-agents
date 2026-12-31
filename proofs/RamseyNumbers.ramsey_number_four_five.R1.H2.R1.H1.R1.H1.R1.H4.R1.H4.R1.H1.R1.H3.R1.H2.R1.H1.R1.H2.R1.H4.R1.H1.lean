import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (148, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0xb0630006e04b0005e04b0003e04b, 0x1a063000290630001906300023063, 0x7006300038063000620630002a063, 0x1005318b0004f3630005716300037163, 0x1c01728b1005918b1006518b1002d18b, 0x1802d38b1805338b1802738b1c06928b, 0x494710003147101805938b1806538b, 0x516710004967100039671000514710, 0x49a7100051871000498710003d8710, 0x49c7100041c710003dc7100051a710, 0x4a07100051e7100049e7100051c710, 0x56871000526710005e4710005a4710, 0x55481000514810004d481000494810, 0x49681000396810005d481000594810, 0x498810005d68100059681000516810, 0x3da810005988100055881000518810, 0x59a8100055a8100051a8100049a810, 0x51c810004dc8100049c810005da810, 0x4de8100049e8100059c8100055c810, 0x4a0810005de8100059e8100051e810, 0x5a48100056081000520810004e0810, 0x568810005e681000526810005e4810, 0x514910004d491000494910005aa810, 0x496910005d49100059491000554910, 0x4989100055691000516910004d6910, 0x49a910005d891000518910004d8910, 0x59a9100055a9100051a910004da910, 0x55c9100051c910004dc9100049c910, 0x51e910004de9100049e9100059c910, 0x4a0910005de9100059e9100055e910, 0x5e4910005a491000520910004e0910, 0x5aa91000568910005e691000526910, 0x5d6a1000556a1000516a1000496a10, 0x598a1000558a1000518a1000498a10, 0x5e6a10005e4a10005a4a10005d8a10, 0x51ab100049ab10005aaa1000568a10, 0x55cb100051cb10004dcb100049cb10, 0x526b10005e4b10005a4b100059cb10, 0x49ec10005aab1000568b10005e6b10, 0x4a0c10005dec100059ec100051ec10, 0x5a4c1000560c1000520c10004e0c10, 0x568c10005e6c1000526c10005e4c10, 0x59ed100051ed100049ed10005aac10, 0x5a0d1000520d10004a0d10005ded10, 0x5e6d1000526d10005e4d10005a4d10, 0x4dee100049ee10005aad1000568d10, 0x4a0e100059ee100055ee100051ee10, 0x5a4e10005a0e1000560e10004e0e10, 0x568e10005e6e1000526e10005e4e10, 0x526f10005e4f10005a4f10005aae10, 0x5a5010005aaf1000568f10005e6f10, 0x569010005e701000527010005e5010, 0x45461800569310005ed210005ab010, 0x4d6618004566180059461800554618, 0x5d6618005966180055661800516618, 0x4da6180045a618003da61800458618, 0x45c618005da6180059a6180055a618, 0x45e618005dc6180055c618004dc618, 0x460618005de6180059e6180055e618, 0x56661800526618005e4618005a4618, 0x5ec618005aa61800568618005e6618, 0x45a818004588180045681800454818, 0x59a8180055a8180051a818004da818, 0x5a4818004608180045e8180045c818, 0x5e68180056681800526818005e4818, 0x454918005ec818005aa81800568818, 0x456918005d49180059491800554918, 0x45a91800458918005d6918004d6918, 0x59a9180055a918004da9180049a918, 0x59c9180055c9180045c918005da918, 0x5a4918004609180045e918005dc918, 0x5e69180056691800526918005e4918, 0x456a18005ec918005aa91800568918, 0x5e6a1800566a1800558a1800458a18, 0x45ab18005eca18005aaa1800568a18, 0x5dab180055ab180051ab180049ab18, 0x51cb18004dcb180049cb180045cb18, 0x526b18005dcb180059cb180055cb18, 0x55ec180045ec18005aab18005e6b18, 0x5e6c1800526c1800460c180059ec18, 0x59ed180051ed18004ded180045ed18, 0x520d18004e0d1800460d18005ded18, 0x5e4d18005e0d18005a0d1800560d18, 0x5aad1800568d18005e6d1800526d18, 0x460e180055ee180045ee18005ecd18, 0x566e1800526e1800560e18004e0e18, 0x568f18005e4f18005aae18005e6e18, 0x5e701800567018005ecf18005aaf18, 0x5945200045452000569318005ed218, 0x556520004d65200049652000456520, 0x55a5200049a5200045a52000458520, 0x5dc520004dc5200045c520005da520, 0x59e5200055e520004de5200045e520, 0x5e4520005a452000460520005de520, 0x568520005e65200056652000526520, 0x55472000514720004d472000494720, 0x51672000496720005d472000594720, 0x4d8720004987200059672000556720, 0x49a720005987200055872000518720, 0x5da7200059a7200051a720004da720, 0x55c7200051c720004dc7200049c720, 0x55e7200051e7200049e7200059c720, 0x520720004e0720004a07200059e720, 0x5e4720005a4720005a072000560720, 0x5aa72000568720005e672000526720, 0x554920005149200049492000454920, 0x458920005169200049692000456920, 0x55a9200051a9200049a9200045a920, 0x45e9200051c9200049c9200045c920, 0x4609200051e920004de9200049e920, 0x456a20005ec92000566920005e4920, 0x596a2000556a2000516a2000496a20, 0x5a4a2000518a2000498a2000458a20, 0x568a20005e6a2000566a20005e4a20, 0x49ab200045ab20005eca20005aaa20, 0x5dab200055ab200051ab20004dab20, 0x51cb20004dcb200049cb200045cb20, 0x566b2000526b20005e4b20005a4b20, 0x49ec200045ec2000568b20005e6b20, 0x5e4c2000460c20005dec200051ec20, 0x45ed2000568c20005e6c2000526c20, 0x59ed200051ed20004ded200049ed20, 0x4e0d20004a0d2000460d20005ded20, 0x5e4d20005a4d2000560d2000520d20, 0x568d20005e6d2000566d2000526d20, 0x4dee200049ee200045ee20005ecd20, 0x4e0e20004a0e2000460e200059ee20, 0x566e2000526e20005e4e20005a4e20, 0x5e4f20005a4f2000568e20005e6e20, 0x568f20005e6f2000566f2000526f20, 0x527020005a5020005ecf20005aaf20, 0x454628005693200056902000567020, 0x556628005166280045662800554628, 0x45c6280049a6280045a62800458628, 0x4de6280045e628004dc6280049c628, 0x5e4628005a4628004606280059e628, 0x568628005e66280056662800526628, 0x55482800454828005ec628005aa628, 0x4d682800456828005d482800594828, 0x45a82800458828005d682800596828, 0x59a8280055a828004da8280049a828, 0x45e828004dc8280045c828005da828, 0x5de8280059e8280055e828004de828, 0x526828005e4828005a482800460828, 0x5aa82800568828005e682800566828, 0x516a2800496a2800456a28005ec828, 0x5a4a2800558a2800458a28005d6a28, 0x5aaa2800568a28005e6a2800566a28, 0x59ab280051ab280049ab280045ab28, 0x4dcb280049cb280045cb28005dab28, 0x566b28005e4b28005a4b280055cb28, 0x45ed2800460c280045ec28005e6b28, 0x5ded280059ed280051ed280049ed28, 0x560d28004e0d28004a0d2800460d28, 0x5e6d2800526d28005e4d28005a4d28, 0x45ee28005ecd28005aad2800568d28, 0x460e280059ee280055ee280049ee28, 0x5e4e28005a4e28004e0e28004a0e28, 0x5a4f28005e6e2800566e2800526e28, 0x568f28005e6f2800526f28005e4f28, 0x5e702800567028005a5028005aaf28, 0x2d473000569328005ed228005ab028, 0x55473000514730004d473000494730, 0x59673000516730005d473000594730, 0x598730005587300051873000498730, 0x51a730004da7300049a730005d8730, 0x49c730003dc730005da7300059a730, 0x59c7300055c7300051c730004dc730, 0x59e7300055e7300051e730005dc730, 0x520730004e0730004a0730005de730, 0x5e4730005a4730005a073000560730, 0x5aa73000568730005e673000526730, 0x556a3000516a3000496a3000456a30, 0x598a3000518a3000498a3000458a30, 0x5e6a3000566a30005e4a30005a4a30, 0x45ab30005eca30005aaa3000568a30, 0x5dab300059ab300051ab300049ab30, 0x55cb30004dcb300049cb300045cb30, 0x566b3000526b30005e4b30005a4b30, 0x5ecb30005aab3000568b30005e6b30, 0x460c30005dec300059ec300045ec30, 0x568c30005e6c3000526c30005e4c30, 0x49ed300045ed30005ecc30005aac30, 0x460d30005ded300059ed300051ed30, 0x5e0d3000560d3000520d30004e0d30, 0x5e6d3000526d30005e4d30005a4d30, 0x45ee30005ecd30005aad3000568d30, 0x5dee300059ee300055ee30004dee30, 0x5a4e30005a0e3000560e3000460e30, 0x5e6e3000566e3000526e30005e4e30, 0x526f30005e4f30005a4f30005aae30, 0x5aaf3000568f30005e6f3000566f30, 0x527030005e5030005a5030005ecf30, 0x496a38005ab030005e703000567030, 0x498a38005d6a3800556a3800516a38, 0x5d8a3800598a3800558a3800518a38, 0x568a38005e6a38005e4a38005a4a38, 0x49cb380051ab380049ab38005aaa38, 0x5a4b380059cb380055cb380051cb38, 0x568b38005e6b3800526b38005e4b38, 0x51ec38004dec380049ec38005aab38, 0x4e0c38004a0c380059ec380055ec38, 0x5e4c38005a4c3800560c3800520c38, 0x5aac3800568c38005e6c3800526c38, 0x5ded380059ed380051ed380049ed38, 0x5a0d3800560d38004e0d38004a0d38, 0x526d38005e4d38005a4d38005e0d38, 0x49ee38005aad3800568d38005e6d38, 0x59ee380055ee380051ee38004dee38, 0x5a4e3800560e38004e0e38004a0e38, 0x568e38005e6e3800526e38005e4e38, 0x526f38005e4f38005a4f38005aae38, 0x5a5038005aaf3800568f38005e6f38, 0x569038005e703800527038005e5038, 0x456a4000569338005ed238005ab038, 0x596a4000556a4000516a4000496a40, 0x5a4a4000518a4000498a4000458a40, 0x568a40005e6a4000566a40005e4a40, 0x4dab400045ab40005eca40005aaa40, 0x5dab400059ab400055ab400051ab40, 0x5a4b40004dcb400049cb400045cb40, 0x5e6b4000566b4000526b40005e4b40, 0x45ec40005ecb40005aab4000568b40, 0x460c400059ec400055ec400051ec40, 0x5e6c4000566c4000526c40005e4c40, 0x45ed40005ecc40005aac4000568c40, 0x460d40005ded400059ed400051ed40, 0x5a4d4000560d4000520d40004e0d40, 0x568d40005e6d4000526d40005e4d40, 0x4dee400045ee40005ecd40005aad40, 0x4e0e4000460e400059ee400055ee40, 0x5e6e4000566e4000526e40005e4e40, 0x526f40005a4f40005aae4000568e40, 0x5aaf4000568f40005e6f4000566f40, 0x56704000527040005a5040005ecf40, 0x456a4800569340005ab040005e7040, 0x5d6a4800556a4800516a4800496a48, 0x558a4800518a4800498a4800458a48, 0x5e6a4800566a48005e4a48005a4a48, 0x49ab480045ab48005eca4800568a48, 0x49cb480045cb48005dab480051ab48, 0x5e4b48005a4b480051cb48004dcb48, 0x5ecb4800568b4800566b4800526b48, 0x5e4c4800460c480049ec480045ec48, 0x45ed48005ecc4800566c4800526c48, 0x460d48005ded480051ed480049ed48, 0x5a4d4800520d48004e0d48004a0d48, 0x568d48005e6d4800526d48005e4d48, 0x460e480049ee480045ee48005ecd48, 0x566e48005e4e48005a4e48004e0e48, 0x568f4800526f48005e4f48005a4f48, 0x5a4b5000567048005e5048005a5048, 0x568b50005e6b5000566b50005e4b50, 0x5e4c50005a4c50005ecb50005aab50, 0x5aac5000568c50005e6c5000566c50, 0x5a4d5800569350005ed250005ecc50, 0x568d58005e6d5800526d58005e4d58, 0x526e58005e4e58005a4e58005aad58, 0x5aae5800568e58005e6e5800566e58, 0x5a4f6000569358005ed258005ece58, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x5ed260005ed060005ab06000569060, 0x526f68005e4f68005a4f6800569360, 0x5aaf6800568f68005e6f6800566f68, 0x527068005e5068005a5068005ecf68, 0x5ab06800569068005e706800567068, 0x5a4f7000569368005ed268005ed068, 0x5e6f7000566f7000526f70005e4f70, 0x5a5070005ecf70005aaf7000568f70, 0x5e70700056707000527070005e5070, 0x569370005ed270005ab07000569070, 0x569380005ed28000569378005ed278, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010a94620109946201, 0xb9882010b1882010a98820109988201, 0xb4e22010aca22010a4a220109ca2201, 0x9c883010bd622010bd222010b522201, 0xbd083010b5083010ac883010a488301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xa20c40109a0c4010920c4010a48a301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xac9040109c904010b50c4010ac8c401, 0xbd504010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e50109a4e501, 0xb5125010ac925010a49250109c92501, 0xa25060109a50601092506010bd12501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xa49260109c926010bd506010bd10601, 0xbd126010b5126010b4d26010ac92601, 0xb2507010aa5070109a507010bd52601, 0xbd227010b5227010b4e27010ba50701, 0x6a883110b5128010a4928010bd62701, 0x62c83110828831107a8831107288311, 0x730831106b08311082c831107ac8311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0x83ca3110734a3110730a31106b0a311, 0xb3543110ab5431109b5431107354311, 0xabd431109bd4311083d431109b94311, 0xb3163110ab163110b41431109c14311, 0x9c163110abd631109bd6311083d6311, 0xab58311073583110bc163110b416311, 0x6a8c4110bc1e3110b39831109b98311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0x9b5441107354411083cc4110734c411, 0x9b944110bb544110b3544110ab54411, 0x83d44110bb944110b3944110ab94411, 0xbbd44110b3d44110abd441109bd4411, 0xbc144110b4144110ac1441109c14411, 0xbb164110b3164110ab1641109b16411, 0xbbd64110abd641109bd6411083d6411, 0xbc164110b4164110ac1641109c16411, 0xb3584110ab5841109b5841107358411, 0xb3984110ab9841109b984110bb58411, 0xbb9a4110b39a4110ab9a4110bb98411, 0x9b54511073545110bc1e4110ac1e411, 0xab9451109b945110bb545110b354511, 0x9bd4511083d45110bb945110b394511, 0xac1451109c145110bbd45110b3d4511, 0xab1651109b165110bc145110b414511, 0xabd6511083d65110bb165110b316511, 0xbc165110b41651109c165110bbd6511, 0xb3585110ab5851109b5851107358511, 0xbb985110ab9851109b985110bb58511, 0xac1e5110bb9a5110b39a5110ab9a511, 0x9b54611073546110bc1e5110b41e511, 0x9b946110bb546110b3546110ab54611, 0x83d46110bb946110b3946110ab94611, 0xac1461109c146110abd461109bd4611, 0xab1661109b166110bc146110b414611, 0x9bd6611083d66110bb166110b316611, 0xac1661109c166110bbd66110abd6611, 0x9b58611073586110bc166110b416611, 0x9b986110bb586110b3586110ab58611, 0xb39a6110ab9a6110bb986110ab98611, 0xbc1e6110b41e6110ac1e6110bb9a611, 0x93944190b3544190935441907354419, 0xa414419093d4419083d44190b394419, 0xb31641909b16419093164190bc14419, 0xabd6419093d6419083d64190bb16419, 0x9358419073584190bc164190b416419, 0xbb98419093984190a35841909b58419, 0x7a8e5190728e51906a8e5190939a419, 0x82ce51907ace519062ce5190828e519, 0x83ce5190734e5190730e51906b0e519, 0xa394519093945190935451907354519, 0x93165190a414519093d4519083d4519, 0x939851907358519093d6519083d6519, 0x9b54719073547190a41e5190a398519, 0x9b947190bb547190b3547190ab54719, 0x83d47190bb947190b3947190ab94719, 0x9c147190bbd47190b3d471909bd4719, 0x9b167190bc147190b4147190ac14719, 0x9bd6719083d67190b3167190ab16719, 0x73587190bc167190b4167190ac16719, 0x9b987190b3587190ab5871909b58719, 0xbb9a7190b39a7190ab9a7190bb98719, 0x6a906210bc1e7190b41e7190ac1e719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0xa39462107354621083d062107350621, 0xa3166210a414621093d4621083d4621, 0x73586210a416621083d66210bb16621, 0xbb986210a3986210939862109b58621, 0x9b54821073548210b41e6210ac9a621, 0x9b94821093948210b3548210ab54821, 0x93d4821083d48210bb948210a394821, 0xa41482109c148210b3d482109bd4821, 0x9b16821093168210bc148210b414821, 0x93d6821083d68210bb168210b316821, 0x73588210b4168210abd682109bd6821, 0x9b988210ab5882109b5882109358821, 0x939a8210ac988210bb988210a398821, 0x6a927290bc1e8210bb9a8210ab9a821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0xab5472909b5472907354729083d2729, 0xab9472909b947290bb547290b354729, 0xabd472909bd4729083d47290b394729, 0xb4147290ac1472909c147290b3d4729, 0x83d67290b31672909b167290bc14729, 0xbc167290b41672909c1672909bd6729, 0x9b987290bb587290b35872907358729, 0xbb9a7290b39a7290ab9a7290b398729, 0x9b54929073549290bc1e7290ac1e729, 0x83d49290bb949290a39492909b94929, 0xbc149290ac149290a41492909bd4929, 0xabd6929083d69290b3169290ab16929, 0x9b5892909358929073589290bc16929, 0xab9a9290b3589290ab589290a358929, 0x729283106a928310bc1e9290bd1c929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0xa3948310939483107354831083d2831, 0xa4948310a414831093d4831083d4831, 0xb516831093d6831083d683109316831, 0xa3988310a3588310935883107358831, 0x73549310a41e8310941e8310b51c831, 0x9b949310bb549310b35493109b54931, 0x93d4931083d49310bb949310a394931, 0x93169310a41493109c1493109bd4931, 0xbb169310b3169310ab1693109b16931, 0x9c1693109bd6931093d6931083d6931, 0x9358931073589310bc169310a416931, 0xa3989310b3589310ab5893109b58931, 0x7a928390729283906a928390bb98931, 0x82d283907ad2839062d283908292839, 0x83d2839073528390731283906b12839, 0xb3548390ab5483909b5483907354839, 0xbb948390ab9483909b948390bb54839, 0xb3d48390abd483909bd4839083d4839, 0xbc148390b4148390ac1483909c14839, 0xbb168390b3168390ab1683909b16839, 0x9c168390abd683909bd6839083d6839, 0x9b58839073588390bc168390b416839, 0x9b988390bb588390b3588390ab58839, 0xab9a8390bb988390b3988390ab98839, 0xbc1e8390ac1e8390bb9a8390b39a839, 0xb3549390ab5493909b5493907354939, 0xb3949390ab9493909b949390bb54939, 0xabd493909bd4939083d49390bb94939, 0xac1493909c149390bbd49390b3d4939, 0xab1693909b169390bc149390b414939, 0x9bd6939083d69390bb169390b316939, 0x73589390bc169390b4169390ac16939, 0x9b989390b3589390ab5893909b58939, 0xb39a9390ab9a9390bb989390b398939, 0xb354941073549410bc1e9390bb9a939, 0x93d4941083d49410a39494109394941, 0x935894107358941083d69410a414941, 0x941e9410bd1c9410a3989410a358941, 0x521820004a182000421820a41e941, 0x4b9820006a182000621820005a182, 0x5c182000541820004c1820006b982, 0x6d9820006d1820006518200064982, 0x64a020005c202000542020004c202, 0x432820006da020006d20200065202, 0x632820005b282000532820004b282, 0x5c282000542820004c2820006b282, 0x4c3020006da820006d28200064a82, 0x6530200064b020005c30200054302, 0x543820004c3820006db020006d302, 0x4c10a0006db820006538200064b82, 0x6510a0006490a0005c10a0005410a, 0x5328a0004b28a0004328a0006d90a, 0x4ba8a0006b28a0006328a0005b28a, 0x4c28a0006ba8a00063a8a0005ba8a, 0x6528a00064a8a0005c28a0005428a, 0x5430a0004c30a0006da8a0006d28a, 0x6d30a0006530a00064b0a0005c30a, 0x5c38a0005438a0004c38a0006db0a, 0x6db8a0006d38a0006538a00064b8a, 0x5a192000521920004a19200042192, 0x541920004c1920006a19200062192, 0x6d19200065192000649920005c192, 0x5c212000542120004c2120006d992, 0x6da120006d2120006521200064a12, 0x6ba1a00063a1a0005ba1a0004ba1a, 0x64a1a0005c21a0005421a0004c21a, 0x4c39a0006da1a0006d21a0006521a, 0x6539a00064b9a0005c39a0005439a, 0x5c3a2000543a20006db9a0006d39a, 0x6bb2a0006dba20006d3a2000653a2, 0x6d32a0006532a0005c32a0005432a, 0x5c3aa000543aa0004c3aa0006db2a, 0x6dbaa0006d3aa000653aa00064baa, 0x34000000240000000c00000004, 0x9b4000009a40000067c00000674, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7c00000a6c, 0xaec00000adc00000ac400000abc, 0x10240000101400000ffc00000ff4, 0x104c00001044000010340000102c, 0x1084000010740000105c00001054, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x132c000012140000119400001184, 0x13640000135c0000135400001344, 0x13940000138c000013740000136c, 0x13bc000013b4000013a40000139c, 0x13e4000013dc000013d4000013c4, 0x15640000154c000013fc000013ec, 0x15940000158c0000157c00001574, 0x15d4000015c4000015bc000015ac, 0x160c00001604000015f4000015dc, 0x176c000017640000161c00001614, 0x17940000178c0000177c00001774, 0x1874000017ac000017a40000179c, 0x18940000188c000018840000187c, 0x18b4000018ac000018a40000189c, 0x18d4000018cc000018c4000018bc, 0x1904000018f4000018e4000018dc, 0x19a4000019940000198c00001984, 0x19c4000019bc000019b4000019ac, 0x19ec000019e4000019dc000019d4, 0xee0000015d00001a1400001a0c, 0x4a50000031e]
private def sub_c_0_0 : List Nat := [0x7d776d4570007d97d876c4560007d84554564570d34550007d94987de0007d94977dd0007d949849935b7dc00077e7807db0006f96f73f06fa0006f86f73ff6f70006fa6f93ff6f90007af3ff3ff00077d0060070007da00500778c78e78d005, 0x75975b76175b00075d7d775b76075b0007d97d875f75b00075d75a75c75a0007d775975a75b75a0007d775975a75a00045675d77045600045675975d76f45600075e7d875d75d0007d97d775e75e0007d77597590004577d745676e456000456, 0x45502e76200075f76076100045902f7600007d845545945a0d24590007dd7de75e75f00075c35a75e00045575b76775c00075b75945776675b00075b75a45676575b00075b7d87d976475b00045675a75b76375b00075b7d775d76275b000457, 0x584974964682ad4511a244c4544732ac48d76f48724110444d7700000f422546376f00075f1a176e00075f35b76d0007d845876c00076275e7637647654547662ae4517670004590d37660007d94967650007d845b76400075c1a076300075c, 0x7e70007d94997e60007e37e44537e500075c19f7e400075c45502d7e30007dc76175e76776c7e07e14947e20004550547e10007dc76d76176e76276c7df7640807e00004934767707df0007d94557d875c02e45b45a0d345835a05949408007b, 0x4597d975c4557d87eb4987dc49503049645b02d1a407c4587ec45344b07e48b2b047548a0f42234647ed00045575c02d2ab4537ec00045575c7d87d902e35a45b4970307eb00075c4557e97ea00002e0554957e900075f7e77e8000459030, 0x7d94597d845575c49635a49949803045b02d4581a47f07ec07e47e7e97f100045575c7d94597d849635a49949803045b02d4584920571a31a47ed7ef7f00007d87d975c45545949602d44b4584927ee05644e4721067ef0004754922417ee, 0x7d97d845935a49949803045b02d45807e07d4907f70004856f96f73fe6fb7dc76d76276776476e7e07f47df4867f52be48f7f600045907f7f50004590587f40006f96f73fe6fb7e276575e7e57e62be7e87644527ea7f17f27f300045507c7f2, 0x7fc0007d94597d845575c35a02d49849945803045b07c4784957e90574842ab7ec48719f1a424547044a44f1067fb00072071d7f97fa0002cd2cb7f87f900045575c7d97d845949635a49949803045b02d4587f74920570564897f800045575c, 0x7e735b8017657f17e445280080200075f7e735b7647657f27e47ea8007ec48680100075e7e37e64532b080000075f1a37ff00075f75e7dc7e67e74522af7f87647fb7f27fd4784612237fe00045244a0f07fd00075d75a2122120007657fa7fb, 0xa00080679f77100c7a179179000c0007da79f7a079f0007da78c78d8060004590b38050007416d44028040007416f86d44337450007467424016f80006d43ff7b86f86d400074274043374400074174574443274100036936847280300075f, 0x7790002b86ff41b2d770177800000a42442600c75770770377242b7737760007747767787730007727737720006e57797030006e57037af3f26e50003f27b07b23f200075375675700075675744575600042e42c42442675000c00077100c00a, 0x38080800077d7a07a180700000a7a77a100000a80679f77d7a278e7a47a57a000075a2c02c00006f96f73fe6fb2be7b87b97bb3f46fa7417446d46d57458044338057762e86e570f42e6e97197787796ff3fc41770179100076441b7015450a7, 0x980004550a50a50007f90976ff4aa8108110004590a681000045509709700075d75a7da21580f0007d775a7da0dd80e00000a39b80d00045639b39b00075a2c580c00000a38c80b00045638c38c0007d775a0d780a00000a8088090004567da, 0x7728170004590568160007a879a79881500000a79681400000a79281300080976575e7e67e87647e376c80a2126f77b87b97bb7bc6f93fe6fb3f46fa77d2c080b80780c80d7a86413f77be80e80f3fb8117010a52d74aa6ff098812000459098, 0x75f31481e0007af7b081d0006cf7227af7b43f27b07b381c00043380554581b00075c31131100045903903900075f02081a00045902002000077d51180f8184e71d11cb5bc8190007591cb1cb0007591d11d100075975d7da16981800000a, 0x8227d28238256cf42d72434c3a167677800075f34c34c00043f8245498250004590c28240007d373a8230007657e376c81675e7e67e881b81c82082182200041b43f72482100081d7b181e33e81f82000081d7b139436867281f00075f33e33e, 0x68877382677800075c3548260006fa6f96f73f76ff76575e7e67e87643fe6fb7b87b97bb3f47bc7be3fb7010a57ca7cc7cf41c6e971941177879c7780007657e376c81675e7e67e86f96f73fe6fb2be3117b87b97bb3f46fa3ff6ff7787b47b3, 0x22679177d2c080781280c7a83f77be7780977f98196ff8102b30007657e376c75e7e67e879180777d00580678f8137938148156f77b86f93fe6fb7b97bb7bc7a87be3fb3f744b0f44642267648163f46fa8177010a581981a098039778703716, 0x7197916ff3fc41770177800076676441b0a77017910006f77b87b97bb7bc6fa6f93f77be6ff8107780006f77b87b97bb7bc6f93fe6fb3f46fa2b22b37f347e4857f67fc7657f821275e7e37e57e47fe7fb7e676c44b7ff7e88020f4803764464, 0x7f60988042cb77d2c08077f880c7a82268193f78270004550d27f60007667647616f77b87b97bb7bc6f93fe6fb3f47787f98048077a87be0a53fb7017f30006f96f73fe6fb7b87b97bb3f46fa7787a88077417446d46d57457766e570f42e6e9, 0x80f3fb8117010a52d74aa6ff09881100000a82c82d0007591fa82c00000a1ea82b0007591ea1ea00000a82982a0007597da1df82900045907d8280006fa6f77b87b97bb6f93fe6fb3f47617667658004527f17fc7fb7f32127647627f007e478, 0x7d775a0ec83000045506006000077d82e39738864182f0004563883880004563973970004567da37c82e00045908208200082a76575e7e67e87647e376c80a2126f77b87b97bb7bc6f93fe6fb3f46fa77d2c080782b80c82d7a85bc3f77be80e, 0x8220007594571b41b400000a8338330007da4573cf3da3e465f8330006f77b87b97bb7bc8077a87be77d0055cb1bd1c255e5d713b03936b3714a064103d83200045903d03d00045637137100045636b36b0007d77da13b13b00000a830831000, 0x8077a83f76ff7617657667e48004527f17fb3fe6fb7b87b97bb3f47bc7be3fb7012d782f7b47b377d80678f8137938148157ca7cc7cf7647627e68027ff8037f07e53ff41c6e971941441182270f79c7d23018236398258316cf8328331b46c6, 0x900900006f76f97653117b83ff00581770371667d77382683200075b76976800075c45575b76875b0007617667657e48004527f10607640976f77b87b97bb81a7627f007e4950576fa0058170398227037166887738268220000056fa6f96f7, 0x83982c5cb83a0007591f68390006cf7878380004590930930007667647627617657e48004527f007e4787f17fb7e67ff7f644b09081b54533e8368370007657e54615f383426d4608351787688360004604651788350007d775a011834000459, 0x2d782f8224804720ef10646044e1781e076846524f83241c6e971941179c8377d28238250936cf83883c5434d07841a60691b26481b200083d78478678400078278578383d00077183a4c92ec83b63983c00075a2f183b00075a2ec2ec000771, 0x6fb3f47617667657e48004527f17fc80777d00580678f8137938148157bc7a87be3fb7e58273f76ff7ca7cc7cf80c2c07db7fb7f37647627f007e49505780a2124787e68027ff8038287f644b3112b33ff0f4226223812811819461082097701, 0x64b09081b52754581c0c306e64e1a83b64c865f1b00b40007c17d282364b0006f77b80827667647614527f007e4917624950577e66f97653113fe6fb3ff00509354354944434c6cf6760690b480d64b83c1a80b40006fa6f77b87b97bb6f93fe, 0x28f1a80007617657e57e48276fa6f77b87b97bb6f93fe6fb3f47668004527f17fc7fb7f37647627f007e4950572124787e68027ff8037f62b37ca7cc7bc00577d2c080780c7a83f77be7bf7cf6ff3fb1b27f84912d61ba82f4712458190820b4, 0x6fb3f47617664527f17fc7657fb7f380a2127bc1a82c21b080e80f1b228f7be2924aa64e00008252709309172f29200045509109100075f29228f00080e80f56e1b20004338057666f96f73fe6fb7b87b97bb3f46fa81b7793fc6ff1b000075f, 0x45508a08a0002b36f96f73fe6fb7b87b97bb3f46fa7667617657e57e48004527f17fc7fb21280a7f38270b47417446d46d500674577680c6e542e71964e7f82e81b080e80f4aa81a1b22946ff41b2d77010060008056fa6f77b87b97bb6f93fe, 0x2e2ac4541a245b45a0d344945145835a49735b0540593af4933af0007d875c4557d975b02d49649735b4990d22ac4541a21a046f2ad45b45a07f08048048f4774943af10221f47076946545d17c4620f048a1042454503af00075c2ac0b4000, 0x7bb4026f976c08a3fe6fb3f46fa3ff7446d574543277670153170f3fc0bb72582500075a7da2d182200076176c7dc75e76264e4947867e17634844542ae8190007d945549649464e05446678600075c7dc3af35a49464e0007d97d875c4557dc, 0x6ff7b58270006e542e81d7b170170771941b3fc8254236ff70c3f08270004264236ea82500045575c02202200000582276c7e37657dc2ae6f96f708a7b87b97bb3ff81a0901b252729509309174778a8257db7848387887897470006f77b87b9, 0x8a3fe6fb3f46fa3ff7446d54327766e553170f42e09e7196ff72541b8210bb83772483c0002be2f952c83700075c31d31d0004337b76fa6f77b87b97bb40271d7e37657dc7f67646f93fe6fb3f42950227a88077446d57457767018270a97b3, 0x21280a80c7474aa8271b21a846848f39283c7470006fa6f77b87b97bb40271d00582276c7e37657dc2ae7bc6f93fe6fb8271b231d83c8077a83f77be6ff3fb03d83e83c0007d943349649733c35b32d68d83e0004336f77b87b97bb4026f976c, 0x7d542d8217d48387847d600000a8277d57d67d500075774d77277482700045909d09d0004550c60c600075f31e31e00080f80e00676c7e37657e27dc7f67634540b47647677e049405948676d76e7df7f58192b36f77b87b97bb6fa00740271d, 0x7c17d264b7d64aa81a0931b252c83c4086ff7d600075f32d83c0006f77b86f93fe6fb7b97bb7bc7be3fb3f700582276c7e37657dc08a3f46fa3ff8170221b231e31d6ff7017d64146e941941c7737037d600076c6e553170f41a41c0c609d719, 0x7d60006f96f73fe6fb7b87b97bb3f46fa0077477417db7d672071d83f4036d374700040a40778778483f0000077417db80f80e00676c7e37657dc7f67634542ae6f96f708a2b37b87ca7b97bb7cc7bc6fa3ff21280a80c8077a83f77be7bf7cf, 0x4551b91b900007c1b911d44c1b90007d775a0130130000f310748e4740140f300075945701401400080171d40f40a72084000071f71e80100071e71b40e71e0008017e649376275e7637647654547662ae76c45108047749422624548e4741ba, 0x7bc6f93fe6fb3f46fa4087233fb8418077a87bf7cf64b84100040872331e80e7e27dc0b447e7d64867677e081976d76e7df2ae7637208400dc6d34018237d27cf72783c1b25950f321346837638268284100021301347d45f1b9177465213000, 0x7cc7bc6fa6f93fe6fb84171d21280a8077a83f77be7bf7cf6ff3fb64b83c4448421b281a1a84aa46803d39e69184100075f34a8420006f77b83ff6cf6d400676c7f67647e37657dc7677e049405976d76e7df7f547776345444c7ca7b97bb7cc, 0x1b28431a823046868d03d84400075d4562302300005715ef1108430007d74571101100004550640640004590b50b500075f0250250004590250250006f77b83ff6cf6d480f80e00676c7f67647e37657dc7677e049405981976e76d7ca7b97bb, 0x75a7da2d48470007647667e876c7e64627e376376776544c45476e7e076f0b47704944867e184600075c18718700075f0230230004590230230007657dc7677e049476d76e7df7635955960f384500080f80e21280a8074aa7a80220647be, 0x772484472071d84031d0dc6d34017293f77be84528f29502318783c46848f4aa4a08461d316716644d76810410211f1584652538495e223657f1106496243b616600075d4562362360000058228486f77b880982e36363984900000a847848, 0x4597eb74b00074a74b44474a00045908d62400040f7b25e20002b36f77b83ff00676c7e37657dc7f67634542ae6f908a7475288410257640b57b97bb0906cf6d480f80e7e20b47677e049405948676d76e7df7f547e81944c7bc3fe6fb3f46fa, 0x84a46c45d76884b22046484a0007d775a01084b00076445244a8008441057e484984a00075c4554707e90551bb4748490007d975c4557d845902d45835a7dc4994982af2b046848f05607d49284400076275e74b7647df76676c786080841000, 0x46f37500075f2ad84f0007657dc7627647dd76035b4937df7f41a14512ad2ae48984e00045507b84d0008417e67dc84a76584c84100075e7e67de7e77647e376c7dc1a47f07ec07e4667ea84c00075f35b7657e774b45244a2af8004687f87e4, 0x10424110345045e85028623f46347e0ed0ed0007680ed16146645023f8510007657dd4947dc35b7607622ae76c76445484d0807631a24934767df4497f448822548d49121f1bb47124110385021f00075b76947945e11e17c465850000375378, 0x85024200074174474343285500076245476375e84e0ed4718531bb4504911610f045e85400047146f8520174912220f085085300075d4560170170007594570158520004557d97d845945b0580d34580594964971a14512ad48848044949407b, 0x5645dd0f85dd0007d74560f80f800040856e13813358113300081d7b13fc6d96f94807216d67b83fb6cf40885523621916e6442d92b54915a93e13d32286c866a2303c93b26142d900075a7da2b52b500075975d16e16e000853017242103, 0x13300075f18e18e0007594571b11b10007d74571165dd0007d77da1251250007d74577da10f10f00076c7e376584176e44945181d6cf4086d67b87b13fb72313381824b5dd16a1ce5008560900d84a013300080f8185ac85600075975d16a16a, 0x84d49346276576e4512ae4490597f484f48021f4638541c817c7f648884e8514543757b97bc3fb7be72732e6246cf40872385524285346624138385068325b3fc0a96f92d913310f12566a3c13c93b26c80f823061424b6225ef5dd1b118e551, 0x2228503b56178186833fc6d91511f556413300075d4567da22f6170007f67b83fb56e2472575060c024b7325723fc5dd6f95f06172d93b50004577da3b52d900045575c02824b0004550c00c000084181d7b16d67b87e87e676676c7e3786080, 0x1ba48f7d647422447d3783843c866a1330007e87e681d6d67b87b97bc7b13fb7be72776676c7e376532e7f64626247216cf4083f174a84178676e08084d45144949384e84f2ae7f405937548848045421f463851133450139140104123471491, 0x3ff80e7476d46cf1663fc3fb7be7a880772071d84031d0dc5e24086d37334012951335960f315100081d6d67b87b97bc7b13fb7be7277667e876c7e64627e37f676532e13376376784645476e7e04820b42ae7df7707e148e4847f53d247e486, 0x3fc7b87b97bb3f46fa7207a07446d46d58047766ff6e542e41b7193d20007c07287c13b50000f410748e47401416600000676c7e37657e27dc7f67634540b47647677e049405948647e76d76e7df2ae44c6f77b87b97bb7bc6f93fe6fb3f46fa, 0x48447745176e7df85846e48e2241ba4624740f210745f8590002250f446245f1620f244d4682408580004590420420007d74567da0f78570006f77b87b97bb6fa3ff6f93fe74580771d5e24026cf40a4086d37334011337470006f96f73fe6fb, 0x7657dc6f93fe6d340172732e7f676431d7476fb3fc73272f0c07e27634540b447e7677e04940597d676d76e7df7f544c08a85710f1266426ad0423c83c447d6ca85985a1c41fd49d1260007d74560fd85a00076c7e34947e17e60b44867652ae, 0x44c4547e02ae76d76e7df4947e20b447e7640591666f908a2b36fa3fe6fb3ff3fc3d274580771d4026cf40a4086d373340172731d52832e1260dc5961260006fa7a80077a16f77b87b97bb7bc3b53d274580771d3ff4026cf40a40873376c7e3, 0x7446d46d58044327764336e570f72442e6e971941743f72552c0c51260007a876c7f67646f96f708a7b87b97bb6fa3ff3fe74580771d4025286cf0b540a7296d34015960006f77b87b97bb7bc3b50077a87a115100676c7e37657dc7637677f6, 0x7b97bb3f46fa0073ff72070180c7a07417446d46d58044327764336e570f72442e6e971941743f72552c0c55960000077a87a100676c7e37657dc7f67634542ae7646f96f708a2b37b87b97bb7bc3fe6fb3f46fa3ff3b512659672070180c7a0, 0x6fb7b87b97bb3f46fa0077a87a11263fb59674531d0dc7db80771d7477214076d340372783c85b68285761738259556e48021312600037837647385b0004017826d340774700000676c7e37657dc7f67634542ae7646f96f708a2b33fe6fb7b8, 0x1ad1ad0004567da45777137c3cd3803cf6c637c00040383f72659600075c32c32c00075c30c30c00076576d84568285721300000676c7e37657dc7637677f644c4547e02ae76d76e7df4947e20b447e7640591667d64867f58194776f96f73fe, 0x1ad16a6323b66665e885d16700022985c6f985d00075d45622785c00076c7f67647e37657dc7677e04940597e27634540b447e81976d76e7df2ae44c6f77b80058576174aa4a01aa1bd16737c44d1044744731ba3636615a81ad167000759457, 0x3716410dc0000077457db76c7e37657dc31d6f77b86f93fe6fb7b97bb7bc7be3fb7ca7cc7cf7bf3f77e27f67634540b47647677e049405948647e8194772ae76e44c3f46fa85b21302330c18732c83c59654472272a40804464b0900251675af, 0x75c7d94597d839383e35a02d49849945803005745b1670006f77b86f93fe6fb7b97bb7bc1267be3fb3f715100676c7e37657e27dc7f67634540b47647677e049405948647e2ae44c2b33f46fa00774531d0dc16771d6ff80c83c84521385736b, 0xd345808049464e0544661a04542ae4514841a139247385e0004597d97d875c4553b67eb4987dc03049645b02d1a40557ec4534862b085e0004557d94597d875c16749949302e35a45b49683e0d339145808064e4844662ae1a04543b6000455, 0x76d7f676464186264b31783e68d5280b586300075f31731700039e04852c86200045904804800037136b6418610006f77b86f93fe6fb3fb7417446d46d585f86000085e3b647485f00075c4557d84597d985e7ed49949302e35a45b49649783e, 0x32c00772080c80a7ca7cc7cf7bf3f71517e27f67634540b47647677e049405948647e8192ae76e44c76d08a2b36fa3ff8608612131a846886386464b3198626914440c452c0c40004590c40c400075f31931900004239252886400076c7e3765, 0x72070180a80c32c0c46ff31e8048452138578610c40006f96f73fe6fb7b87b97bb3f47bc1267be3fb0dc70100676c7e37657dc7677e081976e7630c43823844730c400000676c7e37657dc1266f96f73fe6fb7b87b97bb3f47bc7be3fb0dc701, 0x7f67e37657dc7634546f96f73fe6fb7b87b97bb3f46fa0073ff8047db2c07202c46d384083f6cf0dc00000676c7e37657e27dc7f67634540b47647677e049405948647e2ae44c6f77b87b97bb7bc6f93fe6fb3f46fa0071511263f77be3fb0dc, 0x73ff2b300676c7e37f608a7657647dc76d76376745476e7e02ae7df7f50c40dc71d80c2c07417446d46d57452c243277643348f6e570f42e6e971930112670172441753143f7250bb52c0060006f96f73fe6fb3fc6ff41b1260000c400676c, 0x2b32087576910007587544452b300076476676c43b0c552f2130007646f96f73fe6e900780c2c02e17417446d55364320be72552f43b1510006f76f93fe6fb2b92be48d0dc00076676c08a08e6ea7af0c40006f96f73fe6fb7b87b97bb3f46fa, 0x8084d76d4934767df05976e4514492ae7f484f48075e21f4638544330b51f44d48600006f77b86f93fe6fb1c876476645176c6e94450c46e500780c3ff0057248216cf15121372542974652b0ac4dd6911e45b31510007591e41e40007591f6, 0x7647657660c476e76c45144978684f2ae08084d4544934760597f44884800dc21f4638541c81518627412c086372543b6d352f0bb4dd6911e95b315100076476676c0b642952b8630007dc76276481d7b16241c88608620007dc76176c762764, 0x47e58423e11044f69a1231503b76636630003ff5ab1a769a62e86586600000a3d88650004573d83d80006f96f73fe6fb36936447086400075b76947b45c12117946586300075f2af6910006f96f73fe6e944500780c8416fb7b83ff76275e74b, 0x86800045948b48c07d8670006f77b87b97bb7bc42d6d48077a87be2c07dc7e67e80068417ff4526917f87657e376c2b07fe44a7646f93fe6fb81e41c3ff7fd2d730581281146122322246447807e4920578164804888638646803378662b20d5, 0x48710607e44f47849524533700042d6d47dc7657e376c7e67e88417ff4522b06918007646f77b86f93fe6fb81e86982886449248e0578493ac6803372a986633700075e7e37de7e67dc76c7e78284927f08164524882b086900082a82d82b5bc, 0xa60b335a4994980304331e11f14f386600075c2ab2ab00075f7647627dc7e67f148c4522af6630007dc7e67e80068417ff4526917f87657e376c2b08007fe44a76441c00780c6f742d6d42c08077a86638672b22d586833748048f81684947f, 0x4573e43e40006f77b83ff6cf7657e376c7e88417ff4522b06918007fe7646f93fe6fb81e48048f81684986a36864b3a134c67686b00076575e7e67e87644927e376c07e7ea8284217f166384a2ab8667e546f86a0007d975c4557d845902d458, 0x5ab3471a769e62e86c86b0007e67e87647dc7657e376c8284920574954758417ff4526918698647f88007fe44a6f77b86f93fe6fb81e0073ff8491bb1037ee3ac10686368044f3472a923e4662d58685d21a769e62e86c86d00000a3e486c000, 0x4597d845549949302e35a1a045b4700d345808005449486d0007dc7e67e80068417ff4526917f87657e376c2b07646f77b86f93fe6fb81e41c00780c7ca7b97bb7cc7bc3ff2c08077a87be7bf7cf86b86982886449205786d48e305812811680, 0x44a2af2b086f8700007d87d975c45545975b45675d7dc49602d45319f4584707e905507e47486e4751bb05648248e4892230f046445c76916101644f86f0004597d945575c7d847486d7eb4987dc49503049649245b02d07e45886e0007d975c, 0x8716634802c181687254686a29280e80f4aa86a0002d50a55468720007247e67dc76534d7e376c8057e87640a78417ff4526916f77b86f93fe6fb81e8698288644920576783a28704741f11e24f38710007d94597d87eb49803045b7dc496452, 0x5cb3471be58855e1561510006f96f73fe7416d58051f12e84cf87300045505586b0006f77b83ff3378216cf7247e67e87647dc7657e376c0a70068417ff4526917f82b07fe6f93fe41c6e900780c80a2127b97bb86b7417446d580542972543b, 0x80c80a0068413ff0056e570f41c6e97191517e67dc7e881e7ff76576444a7fe4527e380069176c7f80a73377248216cf86a2b20d547e48c86786b8698287fd2d786447522322246486323e44f16110615e45c4741e220a8732c081281182f680, 0x6f73fe6fb7b87b97bb3f47017206fa1513f77a88077417446d46d57766e570f42e4176e91510006f96f73fe6fb7b87b97bb3f47016fa0058176ff1514146e941c7037167734471510006f96f73fe6fb7b87b97bb3f46fa6ff7b47b3701007720, 0x8128120007d77da13e81200080f8184e61cb1d15bc8110007647627dc7e64526917f87652b07f676c48881649248707e7fd4784612233370007667e876c7e67e378632c7657e008031e4514931b284f0597f448021f6036176838611560006f9, 0x3fb7be3b57a83d27a11510000076f96f73fe6fb7b87b97bb3f472080c80a2120068416fa0057011518042c08077a83f71567647627f60a57e676c7ff0983378114aa51051180e81213b2448688701d74e655e1db1510007597da1db1db00000a, 0x7b171b7406d67a07b880184071d3fb40873371b0004327437a071a80171d40140f72071b00071a71c71b40f71a0000f01034914718523d20007627f67e67dc76c7e87ff7fa7fc4526917f88672ca1560006f77b87b97bb7bc0076f93fe6fb151, 0x4081567647667e862476c7e67e378631d7657e008084d45144949347684f2ae0d82c70597f44544804883d221f0dc46352f8540c01c813372986072873d83c0b65954d481213b1d01e482b55e1330007e87e631d4035e271b13313300081d6cf, 0x76c75e35b08010a4937df4637f40591a14512ad21f48010a00075f30d30d00080e8575b086a0007d775a0df0df00075d75a2162160006f96f73fe1510077457db7470068416fb7b87b97bb3f46fa3ff0057a87217a180740771d6d34036cf727, 0x75f18918900075c3553550004014036d687500075e84c7e644a7e88740007660ba4374dd87300076c7e37657e06f77b86f93fe6fb3fb0073ff0051db8391e45a95b34d42282160df06c02586a59e30d5e856a10a10a00075f7dc762764760, 0x87476576176c7dc76276478608084e76d0f838b59e68532787800075c32732700075975d17617600000a77d80838c0534e18291ea82c5dc87700000a77d76576176c7dc76276405976e3554476f33f768980838c0536834e11891ea82c5dc876, 0x7097727738766e98773624e18798786893620004550cc87800000a6e58747657dc35170377277377d76d76176c76276478608049346284176e81d7b11768291ea82c4d40258785c35dc22836282e46f68524187950b36200045575c02c879000, 0x3f40073ff6cf40a4082c76d352f64b8627240c504972510a87370543f0be4e182a82d82b86a5b33622c010a00000a84187476576e76176c7dc76276478608084e71a72040e71d37581d8753f14017297248014026cf76d4930596e5703437705, 0x7e87e631d6f77b87ca7b97bb7cc7bc1337be7cf7bf6f93f70077457db0063fe10a83f4036d310a0005e26f77b88416f93fe6fb7647e87e676676c7e378608084d4934767657e04512ae44905984f7f448021f4638541c84880dc4543d26243fb, 0x7fe4526917f82ca48c8678287f34758112225100060006f77b87b97bb7bc1337be6f93f71517450066fa0077647667e876c7e67e378631d7657e008045149384f0597f448021f10a71d6ff21280a80c2c083c6031b261768386110a000151764, 0x3c31510004590660660001610ee44f47e23e1330007627e67e87dc76584c3378747f67ea47849547024510644f10a0006f77b87b97bb7bc6f93fe6fb3f46fa0070068411517451337be3fb10a7627f60971567e67dc76c21280c2c07e87ff765, 0x7b97bb7cc8077a87cf7bc7bf6f93f77f676c07e0977627e67e87dc3fe6fb3fb0077db0063f46fa3ff5107780220660a581059672a6cf40a4086d364b3623176b51103bf3e159d65780e3620004573bf3bf0005ec3c110e1511b265f362000457, 0x6f96f78077a83f70066fa00700582f8776221b186c3e21515b16c680b8770004573e23e20003bf3e165787700072a6b58433bf3e180e65787600045508508500075d45622b7f300075d25625600075d25125100075975d1653c30006f77b87ca, 0x6f93f77627e67e87dc76584c4526917f676c07e4928164802b08410077db0066fa3ff3fe7780220660a508581059672a6cf40a4086d364b87602531718e4ff04787784887a3c115162287600000a66a8085ae6311b887a0007594571b81b8000, 0x7e67e87dc76584c4527fd4612228747fe8416917f676c7f822347807e4928164808634642b00977b83fe6fb3fb0067b97bb3f46fa0070053623c32512567f32478765394e684882282a1db5ba3620006f77b87ca7b97bb7cc8077a87cf7bc7bf, 0x4074036d38110007627e67e87dc76584c4526917f676c7f87fd46122347807e4928164800976f77b86f93fe6fb3fb0067b97bb3f400736280f61781186106687736200081861780f5ac62f8768770007594571a98760006f96f78077a83f7762, 0x3fe6d372a7b83ff6cf7627e67e87dc76584c4526917f676c07e4928164800573378642b08008410067b97bb6fa0078776578498523e139f65f6b51b118e5ca5bc1c31c300000582f0076f77b83b23c265f86c3e26c380980b632877000721727, 0x7ca7cc7bc3ff0050230668108113f77bf7cf0a55966cf40a40873464b1c380e80f8488221f62d102531718e4d15ca04710e5b11b280b38822c63e1c30005ec87a22c5ca0006b559d1102d10007da75a7597712d11f62d41fa5ba1f60006f96f7, 0x7bb3f46fa00536271d1d71c34e682a1db1e18113f75398488225ba1c30006fa36271d8416f77b87b97bb7627dc76584c7e67e87fd7f67fe3374526917f846122346422287476c47807e49281648086313345c1d76f93fe0077db7476fb3fb006, 0x3f780f5393620004e682a1db5ba2e000075a2db2db00000a2d12d100075a2e02d10007627dc76584c7e67e87fd7f67fe3374526917f846122346422287484176c47807e49281648086313345c2b00976f96f73fe0077db7477b86fb3fb0067b9, 0x6f96f73fe40a6d30067b87b97bb00780e80f5713175ca3b210e3c21b224725861357f5dd8520006fa71d7787780004590860860007627e67dc7657e884c4522b08417f60066f96f73fe6fb7b87b97bb3f46fa0052e01d771d8073c37a8510, 0x62223625863356e85710e0003c13e16578770006f96f73fe6d37b83ff6cf7627e67e87dc76584c4526917f676c07e4928164800573378648748416fb81e0067b97bb0070055dd1b186c3e26593b23c264f6b50d502518e4b156904724b678569, 0x67ca7b97bb7cc7bc6fa3ff0057fd46122322246447807e49281648086313345c1c32d12160df2db3620230668100867781d78113f77bf7cf0a55966cf72a40a4086d364b8525698776b531710e1c300010e61785663337310e0005ca10e3c2, 0x7627e67dc7657e84522b07f62e05398222e00006d67273f78770007627dc76584c8417e67e87f676c8101e14e685200040a83f6cf2580007627dc7e67e876584c4526917f82b03377fe8748410976f96f73fe0077db7477f676c7b86fb3fb, 0x76c07e4927e67e884c4528002b048e8491037fe6918677f87ee47581648086322046484b45c1d733786400600580f8222b65ca3b264962c0df5692b60006f77b87b97bb3ff4036cf4087ca7cc7bc6f93fe81187772a7bf7cf3e164b6b531787a, 0x7f87ee47584181648086322046484b45c1d78528117cf7bc7bf0066fa3ff0054036cf40a40887772a87a3e164b6b533e72439f2e00862b66612160df2db10e56910e0006f77b83ff6cf40a6f93fe0077db7478118417b97bb7627dc7658747f6, 0x8491037fe6918677f881648047584124186322046484b45c1d78528770066fa0052e002306610e10e0006f77b87ca7b97bb7cc6f93fe0077db7476fb3f43fb0977627dc7658747f676c07e4927e67e884c4528001c32b048e8491037fe691867, 0x6f73fe0077db7477b86fb3fb0067b97bb3f46fa3ff2586d34031d785287772a3e110e8482d153966106610e0006f96f73fe0077db7477b83ff2586d34036fb7b97bb3f43fb0977627dc7658747f676c10a07e4927e67e884c4528001c32b048e, 0x7b97bb3f46fa1c386748e84910324186322046484b45c10e71d7788077a83f76ff53985280f3c351010e0007627dc7658747f676c10a07e4927e67e884c4528001c32b048e8491037fe6918677f881648047584124186322046484b45c0976f9]
private def sub_c_0_1 : List Nat := [0x10610344f86345c2861334642e00007627dc7f676c10a07e4757e67657e884c4522b08002227ee48e8492b600000a83b1c30007627e67e87dc76584c4526917f676c10a07e4928164804757f82b08007fe8748410976f77b86f93fe6fb3fb006, 0x7e681e7e87f676c3fb3ff00584c4523378002b086410a07e49205710e2ec1c32b62e03628107788112580a55967346cf2f729f48e67884939f10e0002b67627e67e87dc76584c4526917f676c10a07e4928164804757f82b03377fe87484186f, 0x7f081e3f43ff6720d602531780f5692552486261104a624800080f1b261d10d5690007647f67627dc7657e444b7e57e62b068c02533f2995691101ad5af1c24c849c0d60d60005456320645690000976f96f73fe0077db7477627dc7657b86fb, 0x7f10643f75e20860234954787fb7ff7f07e48026fb3fb6fa00544e10612a47147201410582003d4910f42234604611781d976846524880b3883705d582a1db5d71d90006f96f73f772a7dc7657e47e68023fe6fb7b87e87e52b04527ff8037f1, 0x8291ea3975dc5ca00066a5ec22e56900080b3883703962481aa18366a24800075c1831830005d582a1db5d72480007d775a0120120006f77b87ca7b97bb7cc6f93fe0077db7478117cf7bc7bf3ff6cf40864b2586d37dc7e67e87657e52b0452, 0x3fe0077db7478113f772a7b83ff6cf2586d37dc7657e47e68026fb7e87e52b04527ff8037f17f081e0067b97bb6fa0052486720d631780f8488225691aa10d3c51b222e5ca1db62680d39763e10d0005dc6c71ad62600000a84777d8225ba5ad, 0x7dc7e67e87657e52b04527f10640860234954787e48027ff8037fb7f081e3f46fa00520017a01446149101210d85780982e03d4723966722486ba5a15dd01200024867d67943f3437052480007653383477067053334373a867a2480006f96f7, 0x7f82b762b86520064f0120004573d42000006f77b86f93fe6fb7e681e7dc7b97bb3f46fa0073ff00585780982e2486ba5a15dd1d90000077db5961d96f77b87ca7b97bb7cc6f93fe7478117cf7bc7bf3ff6cf40864b3f772a6fb3fb2587346d3, 0x574787e48026f96f73fe6fb7b87ff8037f17fb44b0077db74781e3fb0067ca7b97bb7cc7bc3ff0050238100867788112583f77bf7cf0a50646d35967346cf72a40864b0124711073966723172991d90d680f8488225693b11aa1f610d461223, 0x76c4527f007e4788287ff7f17e444b80229428f0d67f84681d60f42264605111053c344e4bb71d10d1d90007657fb7e54687f82430f422347c46111c13883510d0004e782a1db5ba0d60007f676c7627dc7e67e876510e7e52b04527f007e495, 0x3d480e2d64bb10d5690002262444914711ba3d40001aa1835693cf0000058228480066fa6f76f93333386593b11aa64f0d62b83cd0004577da3cd33800000a2483330004577da3cf2480007627e67dc7657e52b00977e853882284880f80e7f6, 0x7f644b80240e74443377d7a17a080171d4046615e25696d61067b847282072a0007af3f26610007dc76515a34858b15a00075c34834800076444e44a7627f60977e67dc76c8027ff7657ee7f18107e47e52b007e8287fb44b4784957f9057538, 0x7f17fb7ff7e444b8020077db74781e6fa3ff3cf0d63f77a872172980740771d6d38114035692d66cf12a7f84684082da0f410573446017815a72a76846573d24333f51084325515a0004217667647627617657e48004527f007e4950577e67ff, 0x7e57e42b04527f07f17ff07e80347849501253880f8488221d93cd15a80982e63963e2b82b722e7f85112260120000056f96f73fe6fb7b87b97bb3f47627e67dc76510e7e52b00970067e83fb01253882284880f80e7f676c4527f007e495478, 0x1c380980d80b6411d90002d10071c30051db8391e45bc15a0007654527f17fb7f076c0d60986ff2d62d77f810e00082284880f4520d63c35105113d40d60007627dc7657e67e87f676c6f77b86f93fe6fb3fb0067b97bb3f46fa00509710e802, 0x7b97bb3f47208077a83f76ff7010060070058311c32d115a86882f1d95cb2b81a66563333386c32b80006f96f73fe6fb7b87b97bb3f47206fa0058325cb41c1a61bd7195d73ef2b76c355e11a2b80007d745711a11a0007d74560f62b70002d1, 0x84300000700582e39738877865986c3cf7a000033877877800082e77d3882003973e26c77780000052da65662f80972a00000700563e63182e39738886c3cf65600000a3cd3cf0002483d86c73cd0003333386592da0006fa6f96f73fe6fb7b8, 0x45711b87c00000a1b887b0006f96f73f76ff7b83ff3fe00581732932782777341232470370f67a41c3a96e987a00075f32432400000a82782700075f3293290006f96f73b98770000060076f71bd1cb1d184365680d80b5c385200037136b5c3, 0x61e87787a8816695ee88261e00000a88288200075d45623d88200087b87d87f5ba5701b488088100080a2b763088000000a87f87f00024825f77d3d82653e487e62287f00075d27487e00075d26526500075d7da25f25f00000a87c87d0007d7, 0x86c3e261f87700075d7da25e25e00000a25f8520000067627dc7e67e87657e52b04527f16f96f73fe6fb7b87b97bb3f43fb0127017208077a80a50056fa7f63f78027e476c7f007e47849505710e5380607a02da7ff80385224509881a81e5ec, 0x61e0394722b80007627dc7e67e87657e52b04527f16f96f73fe6fb7b87b97bb3f43fb0127017208077a80a50060056fa7f63f78027e476c7f007e47849505710e5380600072da72a7f337136b61e61785225e8773cf6c765920061e000007005, 0x88133333861f88100000587765f86520061f88100075d75a21b61e0006f77b86f93fe6fb3fb7627dc0127e67657e52b07e84527f07f17e48027ff8037f676c07e4950570056fa7b97bb3f40067207018077a83f70a547810e5380980602b872a, 0x6fa6f96f73fe6fb7b87b97bb3f40127208077a83f77f676c3fb7010a57627e67dc7657e52b00067e88027e44527f007e47849505710e5380986ff7f106081a7ff80381e0070397f32b786147288185761780987f56e83287a41c6b3832000005, 0xa50060056fa7f63f78027e476c7f007e47849505710e5380607ff80300786882f8328848855bc87a1c21db62f5cb80910e0001e41cb5d78838098850000070058391d15d788380988400062f5ac87a8830007594577da1ac87a0000052b861e, 0x16a1cb8850930372b786164b86a55e6170901c24ad03700000a1461c20007d71461460004590620620007d775a0e80e80000070052b82ec2db10e10e0007627dc7e67e87657e52b04527f16f96f73fe6fb7b87b97bb3f43fb0127017208077a8, 0x7cf7bc7bf3f70066fa00700561e8220e853986882f0980626ff1e103716e1b18391d18847f337136b2b786188163455e8576172b811088657f88700000a8328860007d715483200000a2652b800000582f0078680066f77b87b97bb5bc4d01e4, 0x88400075d2602600007d715215200000a88988a0005ba55e83088900000a88888800075d75a21e8880007627e67e87dc76510e84c4526917f676c10a07e4928164802b02e08416f96f73fe6fb7b87b97bb3f43fb0127017208077a80a57ca7cc, 0x7a80a57ca7cc7cf7bc7bf3f70066fa00700553986882f0980626ff1e18845bc4d003716a88509313b14186164b6170904ad0370007d714114100000582f00786816e1b18391d18845ba7f337136b2b786188863488a85761788111015226057f, 0x7fe2e02b66f96f73fe6fb7b87b97bb3f43fb0127017208077a80a53f76fa8870378482d536248b0982d76ff0370008877627e67e87dc76510e84c4526917f676c10a07e4928164802b02e08416f96f73fe6fb7b87b97bb3f43fb012701720807, 0x47849022046c0007d975c4557d845902d4580a60b335a4994980304334528441e11f14f388d0005af6321ad88c0004550380380002d52d748b88b0007d775a0e488700075d75a2188850007627dc7e67e876510e84c4526917f87f676c10a07e, 0x8395b20370006f77b87b97bb0628416f93fe6fb3fb3f43ff8576174ae61d0930913bd64b7825e446c18e1af69a5e40004557d97d875c45975b49635a49949803045b02d4582af2b045319f1a444a88d84986646846c05610549245d07e07d769, 0x84c4526917f676c10a07e4928164807f87fe2e02b68416f96f73fe6fb7b87b97bb3f43fb0127017208077a80a57ca7cc7cf7bc7bf3f781e0077db0066fa0050372ec1c38858873620980626ff2da7a01e188b72a0387f337136b88c8095e482d, 0x7f88164800372d12db3620980626ff88b72a37136b5e488e88f5ba87b82b6598432003e21a76bf0120005e436b0073716f77b80051b41e465984386586c1a76bf88f0001be1cb5c388e00000700582d8391d15ba5e40007627e67e87dc76510e, 0x32c82b82a3f73fb7b97bb3f46fa00737136b2b78435dc35d85746f59538431e6ff0370006f77b86f93fe6fb3fb0067b97bb3f46fa0070057627f67e67dc76c7e87650127207018077a83f70a510e84184c10a2b62e07fe45233707e691864492, 0x7e37657b87b97bb6fa0077f337136b2b70375dc76376785761776e7e056e81931e6ff3843824730370006f77b88416f93fe6fb0127647e87e676676c7e378608084d49347676576e4512ae44905984f7f448021f4638541c84543d284e8077a8, 0x76676c7e37657e87e63fe6fb3fb0077db3f46fa3ff7f337136b2b70375dc70185761731d56e02383c4aa6ff5966cf40864b0904f210e1a27e085b81903700076e76102383c1894f210e0008077a80127647e87e632c82b82a6f96f73f776676c, 0x1e45dc36200035d0051a70072da7a06302003e26c764b0005ae6568763620000065e400582a82b0371a735d5dc80b38863e03700000700580d39763e35d00080982e63e1a700082b82a6f77b87ca7b97bb7cc8077a87cf7bc7bf6f93f7012764, 0x89289200083087c63589200017189089100075a45675d21b2385b289000075975d17117100036236b0073715e400588b5ba8762da88e3cf6c765920088f00000700586c3e265988e0001db1e45dc88b0005e40051a735d36280b64b8765ba1db, 0x565663e1ab3b27785ae64f87b89400076676c7e37e87e685b76737578684e08089300076676c7e37657e87e676e1a27e085b81985b0000060070055e40373627f32b788f85780982e8915b21db1b41e489263587f57d15214156303700000a, 0x764b8951aa5ba83988b89600000635d0051a776676c7e37657e87e60076f96f73fe6fb7b876745144984178684f2ae08084d4934760597f44884800dc21f4638541c889480b8955b583988b89400082a82d82b5dc8950000066f77b87b97bb, 0x7657e87e67637e21aa45447e0b48980002d10070053382003e289689700000a84783b65f89600001276476676c7e37650066f96f73fe6fb7b87b97bb3f46fa00503772071d89389476e7e084164e7e247e89680b38863e03700000635d0051a7, 0x89789989a7f337136b2b786189b8848815b18576172602701ad1cb63488a5dd14157f03700075d2702700003bf15163489b00072071d89389a00076476676c7e37657e85d763089884178676e1ab08045149384f7f448089900076476676c7e3, 0x2b786189b8576178812b888488a6341101ad57f5b18868391d155e8990000070052db8222ec8680e85dd1b157f5b11c21e41cb55e88a00000a87e8840000127640066f96f73fe6fb7b87b97bb3f46fa0070050378488881c32d115a1d986882f, 0x86889e89f5bc8391d15d789e0001e41cb5d789f00082f87a1db65f5d78652003bf3c389d61f89e0008828886315ae87689d00080980d80b64189c0000070050372db8222ec8680e861e0127646f96f73fe6fb7b87b97bb3f46fa89a7f337136b, 0x2586d34036cf82f86801276476676c7e37656341ad8652005b16c68393c25d78981d38414511ab8a08a200082f76476676c7e376587a1db65f5d78652006c63c289884176e1ab4518a08a100075c7d97dc35a4972ad2ae4908a000000582f007, 0x76c7e37657e87e66fb6243f40070058395d71d376745184178684f2ae1be08084d4544931d00597f44d44880430dc72452f87370543f0be4e18730006f77b83ff6fa00600503761e8220072ec2db89989c89e71d6f93fe6fb7b97bb3f47207db, 0x7b87b97bb0120378220072ec2db86889989c6f93fe6fb3f400661e89e7203ff7db6fa71d2586d38a182f76476676c7e37657e87e63fb8a28735b05bc1e41ad5d765f1d037c4548982ae84145176e8a20006f77b83ff6f93fe6d34036cf764766, 0x13914059514000076676c7e37657f67e87e649308078649464e7637678467e14542ae48e4841ba47438437868237800071a72040e8a400082f76476676c7e37657e87e61e41ad5d765f1d03333384546c62ae89845184176e8a30000056f7, 0x5949408084d76576e4512ae4497f484f48021f4638541c87f645448862472385587a3b73d34918a50b62ea4d41ad16a1901d06145ac22821180f62b5710f82110007f681d7b16d973d2be0c02f452f8a50000d80db71d0d80003d13c96ac3c9, 0x4492ae7f645414045085338468324124246621f4638541c84886247293f18555950d82116ac1ab8563b74d41ad16a1905ef21100076676c7e305949484d08081d7b16d67b862473a0b60438a56c84913c23b70007e87e677081d7b176676c7e3, 0x2ae49408085581d16a2332163c94d43c20b64918a53d30005af63287a3c900080181d7b16d67b83f48a471d6cf40872371a7ca7cc73a7d37d27cf7277e876676c7e376583c7203780594940807f47e646277076e45184f4803c976784e37584d, 0x76e49476745144908084d84f2ae84e48048845437521f4638541c814045024285346624138421180e10f6ac1ab3b73d34d45001ad82b19066d5ef80b24a5d700538821100075d7da24a24a00076676c0597f47e37657e87e677076e45184f488, 0x7b16d67b83f48a471d40872071a7ca7cc73a7237d37d27cf72721176444a56976284c7dc76521100071a80181d6d67b87ca7cc6cf7b13f48a471d40872373a7d37d27cf7277297203f18557667e862476c7e64627e37f676583c3787f4770059, 0x8200a746847253810780e80f4bb3d35694ad57104529467251122825d83604500084181d7b10f812e6724602281788367684652875690007657fb84181d7b123326d67247c36911c6f98353b70ef12e5843d30007d74560f53b700081d6cf801, 0x7fb82880244b4784957f90573d40454200a553880e80f4bb51110d25d4618341394601d61e04e70450007647627e644a7ff84180244e7dc7657e47e52b07f07f17f24787f676c4950573d47fb7f944b82881d7b16d67b881e3f485572972733e, 0x13913817c45046525b10d0007e87e632c42076676c7e37657f646276376784645476e7e04820b47df7707e17f547e48648f7d622447d3d03c86ad10d00081d7b16d67b83f476444e44a7627f60977e67dc76c7ff7657f17f08417e47e52b07f2, 0x76e7e00b42ae7df7704827f57e148f4862e91381d600076681d7b16242bd52813800076676c7e37657f67e84627e68a471d72080171a42032c10d84178676e08084d45144949384e84f2ae7f405937548848068321f857617463603595851854, 0x4904500080181d7b16d67b83f48a471d72071a2110457667e876c7e64627e37f676510d7297271d632e3788417867f405976e08084d86245144984e0ed84f2ae14046f4804544502420450007667e80b576c7e64627e37f6763767765846454, 0x61e01276476676c7e37657e87e66f96f73fe6fb7b86243fb7db0067b97bb3f46fa3ff89e72071d74731d5e22586d34036cf8a18a28a35bc8398735d75af1d376745144984178684f2ae1be08084d4545cb4933630594804883d20dc04552f734, 0x2ec2db5bc04500084815a0370000066f77b87b97bb0070050120378222ec2db86882f89989c04586c3e26c610d5ae5d715a01200076476676c7e37657e889884178676e1ab08045149384f7f448010d0000070050378222ec2db89c89982f868, 0x3f47bc0127be7a88077206fa71d2586d300600510d8a163186c2110006316c68971e00006f77b87b97bb6f93fe6fb10d1407621d71be7e62e05cb7e88027ff36933715a00084110d1aa7627e67dc84a7f11400000070051db8391e403763e822, 0x3fe0077db6fb3f47202586d374772100687a2117627f67e67dc76c7e825b63125d3c43c57f149245284a8166911ab4801ab0007627e67e87dc65f3c13c266410a6911aa4527f125d00086586c65f25b0006f96f73fe7b83ff0077db6fb7b97bb, 0x8221ab0000060455d76f77b87b97bb7bc0127be6f93fe0077db6fb3f47a88077207477216fa71d3b50055b22ec2db1ab21163110d1401d71ce2e05bc1d21ab00033325b2110006fa6f77b87b97bb7bc0127be7a880771d3ff3b54026cf4086f9, 0x6f77b87b97bb7bc0127be7a880771d65610d1407621d77e67dc2e08947ff7654527e48001ab0000070058481c32d182f15a0006fa6f77b87b97bb7bc0127be7a880771d0060070455d715a1e033386586c1ab2d18960450000060450055b21ab, 0x7210060051f61d31d210d2e01ab00000600700504582a82d82b1ab8488221e004500082b00782d82a1ab1e01c32d18681ab00000563e1a735d3885dc1e00000070052ec2db8681ab0000070050451ab8222ec2db82f04500000604515a5ae6fa, 0x582204580b84864b00780980d8956fa6f77b87b97bb7bc0127be7a880771d6f93fe6fb88b5ba10d1407621d71be7e62e08945c38027ff3693371e00006f77b83ff7b97bb7bc0127be3b56fa7a880771d4026cf6f93fe0077db6fb3f4720747, 0x5ac1db1e00000061ab0070451d972a6fa6f77b87b97bb7bc0127be7a880771d10d1407621d77e67dc2e08947ff7654527e48001e000000704580980d80b8956f77b87b97bb7bc0127be3b500600584882264b1ab88b1e05ba1ce1401ab000006, 0x7647f676c7627dc7e64081ab37036d4957f207e7f14924523736916441ab0007627dc7657f676c72164137337249264207e2ab10a7e51ab00000700504580980d80b1ab1e02ec2db6410450000070451ab1d980980d80b8950060051e05ba, 0x141ab0006f77b87b97bb0127bc7be3b56f93fe6fb3f47a88077206fa71d0077db7473ff2586d34026cf04589a0058222ec2db1ab6174087337648117f676c0a77627dc7657e60970067f207e7f147549245222c8002b07e45392b63fc5101e0, 0x3ff0077db6f93fe6fb7b97bb3f47bc7be7a88077206fa71d2583b54026cf40873304589a7647478117f676c0a77627dc7657e60976d30060058222ec2db1ab6171e07ea47849510a22e0577e57e44922ab2b047e4525383fc511226245491471, 0x7f676c0a77627dc7657e681e0976d300600549207e7ea47849510a22e3708027e57e42ab2b047e4525387ff3fc8036720251e05116178186424cc2d12991404f47a02da88e1e41ad82b6c75b280d1ab0002262454914710141e00000126f77b8, 0x8117f676c0a77627dc7657e60970061ab0574957f207e7f147545284a22c8002b07e45392b62e03fc1d75104e68181ab0001ab0126f77b83ff0077db6f93fe6fb7b97bb3f47bc7be7a88077206fa71d2583b54026cf40873304589a764747811, 0x7647627dc7656f77b86f93fe6fb7e681e7f676c0573734957f207e7f147545233722c8007e42b68645106783fc3487321f60000126f77b83ff0077db6f93fe6fb7b97bb3f47bc7be7a88077206fa71d2583b54026cf40873304589a764747, 0x7bc6f93fe6fb3f46fa0073ff7db0127be3b57a880772071d7472588114027216d36cf40873304589a7647627f60977e67dc76c81e7650a71ab80f1f649207e7ea47849510a22e3708027e57e42ab2b047e4527ff1e08035116723fc33e729012, 0x6d47457766e542e6e96fa7b87b97bb80470f6fb3f47191267014177254337247dc76534d6ff7f676c0a781e7e843f0040060073ff00549207e7ea10a8027e57e42ab2b04844527ff80367639737167a2a435d8482e11b00040006f77b87b97bb, 0x33b0060006f96f73fe0126d56d47417447457766e542e6e96fa7b87b97bb80470f4326fb3f471912670141772543b6ff4337627f67e67dc76c7e87650040578164957f27f14528006917e44808710040007627e60127417446f96f73fe6d5432, 0x7e87e662443f3ff7637677e245476e7e00b42ae7df4941ba05948e4868371f60007647e87e676676c7e376532e43304576376776e7e01ab49405947468d3841b00003933924731ab00076476676c7e37e884178608049347684e0ed04500075c, 0x6e542e7191267016e970f4176ff76676c7e376532e0064321b01f678608049384e05938439368e1b000000476476676c7e37650127417446f96f73fe6d54326d47457766e542e6e96fa7b87b97bb80470f6fb3f47191267014177254337240c5, 0x7766e570f42e6e971912670172441772543b0047647667e862476c7e67e30c57651b08197e008084d46749384f2ae0597f44544884710dc1bb52f4912f90040000047647e87e66f96f73fe6fb7b87b97bb3f40127456fa8046d47417446d5776, 0x74674442400c7767036f80dc70d1260007567717727747757770dc0000046f96f73fe7446d50126e571342642b6e90120006f96f73fe6d574400442e00c6e970c4230120006f96f73fe6fb7b87b96fa7bb3f40127417446d46d5745804433432, 0x88f29400000471a00538825b25d00080b36b5d725b00000700515288600471a1311e482b1cb55e22e0007d713113100000471a00737100539780d82b89f1f60006f96f73fe7416d46d50124021266e542c42e1b00120004034027181b0000433, 0x71a0070050e814113b2f95b25d78888481c32d17f386189b88161727057f2f900000513b1410e825d00471a00788280929429984880f5ba57f21280c27063489b8772f900080929425d00471a0076411d980c5ba29900000471a0052c02d12db, 0x2382380007d74560fe0fe00025d00471a0070052f936d2db2ec61e82263489b89c2116413e26c68576172b77f388a8818842f900000471a33b36329955e84880a5ba36d00000a35d3630007d74560ff35d0005b25d78312b755e33b00025d004, 0x80a80c5b182f89b8391b116e1d180f80e55e3cf1c288661f57f2b815a00000471a00700582b1cb1e41ad16a1f622e25d2f90fe82e23815a2943725ba21280a80c55e63482f89b8121c287780f57f8841f60000070052ec82282f37200075d456, 0x471a01215a25b1f600700584880f80e5b25ba88280936380d2122c080c22e36d5b189b11a1521b116e57f3cf26061f22e00000471a00514112c55e22e0007d712c12c0000121f600471a0070053883970fe82e23877815a89529437288f212, 0x2115b16c636b29900000471a22e87615a01200780d3715b28481c32d18972116c625d00015a00471a00722e80d3715d722e00022e00471a01215a25b1f600700536d29914115213b5b25d78881c32d17f38615b189b61716e88157f26022e000, 0x2998762da6596562003e280980d80b6c72990005ad82e3885ac5ca29900001200780980b89529400000a17625d0000121f600471a00722e1d125d29980980b2945b11c380c88f22e00025d00471a00722e1d187615a0121f65b28481c32d1897, 0x2d121663e2f96352b77f38861525dd20033857d62227036d00061785722e87b25d15a0121f600471a0070051c380c8858872996352f92b77f32003e211a3381c262257d26036d00000a1fa2f90007da7591df1fa5631fa00087b82a5e4007005, 0x29400471a01236d36b3722300f800782d82a87b25d15a1f600529963521280a80c2003e211a33886a8682f980f88662257d27037300015a01200471a2c02d163e37200022e29400782d87b25d15a0121f600471a00589585761736d5b12c00df, 0x7d745710c29900015a0121f600471a00700522e25d87b36d80d37123685a37237329963521280a80c2003e211a33886880f80e6222f92601c257d22e0000120078481c386837300022e01200471a00729436d36b3723738481c386836d00022e, 0x1b417103736d37289263587f29457d13b3620370000051e40078391db15214156336200029401222e03700471a2127f336229400001222e0370051b415a00787b63580d2942940000051db0078390121f680980b80d5dc37200029988036d000, 0x2946c62003e265f2940000050070372ec0122db1f600471a36b3715b12940000070050372ec0122db82286815a1f600471a3bf15187665f87a5bc83922e25b89b22e00000471a00737100539780d82d8391d15d722e00015a01200471a00522e, 0x7f38810040000078840122b88520050372ec2db8228680e81f600471a36236b3712b78615b185783955e1c288657f1f600022e0070120050372db2ec82221189c86815a5d76c61b436200022e0070120050372db2ec82221189c15a1f65bc87a, 0x77d77f74478183d36200078b1f622e78229400022e78b78122e00078b77f22e0007417441f600000403715a00075d75a2100370000040070120007d775a0d400700000500700471a01215a0372db2ec61e82286889c22e2948391d15d71f6, 0x72673e3f33f14394086dd73f4344287256e03fd3750007577527544463730000042b537200036278b73536200036278b7414333620001f678b74636200036278b1f64321f600029436237236200077d73774344378774a37200078b741362362, 0x2d4704984997dc4954580302af2b005645b44a48848945307e1bb47548e0f022345c46476916101644f3c20007da43374678e37878c78d38400070b70871e4023780007572b344675244574177d77e78e78080670b70871e40340f71c83f6d3, 0x1670007d94557d845975c75b45675d4744697eb4987dc4950302af49645b44a48902d2b00b24584534880a607e19f1bb4f347547048e1f30f022345c46476916101644f1f300045575c7d94597d875b45675d1674744694335df83e1f31f035a, 0x4557d975c16786e1f349986d02e35a45449683e2ac2ae3914841670004597d97d845575c4697eb4987dc03049645b02d2b00554535e319f1f300045575c7d87d94594331674743c23921f349949302e35a45b4964970d307f1a24514802ad, 0x4987dc3203520301a349645b02d1a40b24587ec4530a62b07ef07d07e4957e905748420f4803793a76863c20004332d62e754520f0007d945575c4597d844649902e35a45b0d30ca09a45805949408047677020f2081da4ea1f300016785e167, 0x45b45244a02d0b22af2b04584530a619f4f33c54684804881f107d10647549244f05710349548945c07c76928601646447e0103c80007d975c4557d84597eb7dc49602d4584983523204460563793a76863c50007d97d845945575c4461f37eb, 0x4597d845575c4577591673c23c849902e35a45b4964970d305845805949407b0804767701a14514492ad2ae4804894541a00ed46f4710154912220f045e85010123f4500150007d97d875c45945575b45675d75a7d73c24337eb4987dc030496, 0x75c7d94597d844649902e35a45b4964970d30ca09a32d4581651674511a285f0597704944760801650004557d875c7d945949935a49749602e45b2ad2ae46845405885e86d1670007da75d4577591ac1691a11dd4ea1651a91845ec1650007d9, 0x3c548048807d1064754927ee44f05710351b49548945c26c07c76946401601047e0100007d97d845975c4557eb7dc49602d45849803045b16785e4692af2b046845305619f86e4700551a90007d94597eb4980303c23c54524682af167000455, 0x78e7427074034104164016fc6fe0103800053613c23c83c51674521c11df1dd2af2b05cb48837f0150007da7597d97d875c45945575b45675d75a7d74330151691657eb4987dc03049645b02d0b24580a61a91a31e145244a2af2b045319f86f, 0x597704804890ed46f4711bb4910f022245e85010123f4501010004597d97d875c4557eb4987dc03049645b02d0158701a47ed7ec4530552b04861650004564597d97da7597eb7dc4964980307572b34467524456e537538442e74c378433806, 0xcb09a7df0804940540594864843824682ff2ce53c02f0007d97d875c4554597572b34467524456e537538442e70743337880678e7424014164106fe4036fc16549902e35a45b4964970d34584514492ad2ae4541a078607b0804934763c2058, 0x1652b045319f1a44707e90551bb47401000048146916516500045575c7d94597d835a49949803045b02d4587dc88d1a31658444811670007ed1ba0574921650007d97d875c4594557572b34464964977dc1a21a135b02f02e45445845b2ac2ae, 0x24344e51b15d25526a5a776957c11b10c0d765d02f00075c35434e35a4453e93ed6be0150007d94597d875c4557572b34467524456e537538442e70743337880678e7424014164106fe4036fc01010102f35a02d4984997dc45803001545b167, 0x37880678e7424014034324347254106fc02d4580a60b300b74c79079279479679979b79d79e42c6e96d23f601071735434e41646c4521651a31a47ec45344b7ef07e07d1ba4784957e949148d2260574840f420f2e84685450dd2152d401547c, 0x49635a49949803045b02d4580a60b34784957e905749246f46707d19f7ec45344b4712b024545220f48647c1a346810624344e0550007d97d845945575c75d7da75b45775a7d749635a49949803045b7572b34467524456e537538442e707433, 0x35a49949803045b02d4587572b344675234e4456e537538442e70743337880678e7424014034106fc41674c05507e4754920570567f045244a8702af2b010348945348248e19f1063a822345c44f69876923d27c6121010007d97d845545975c, 0x5747e46f7ec19f02f0004557d97d845975c75b45675d49635a49949803045b02d4587572b344675234e44574c4927f005705645244a8702af2b010345348819f1063a845c44f69876923d27c28661210c0004557d97d845975c75b45675d496, 0x43307f3d13de6b61010007d94597d845575c7572b34466e537542c75244538442e7076e943337880678e7424324346d23f672501071700b74c79079279479640141079979b79d79e49635a02d35449849945803045b02f10110c07e4957e9015, 0x16710724545f47d0f22244621670007d845945575c7dc02e45b0d34587eb4804900582ac2ae3b648c38216548416700002d05407b4941650007d975c4597d84557dc02e45b0d34580cc35a4977eb4451a21a17df08078620b2034fe10c000459, 0x45835a4977eb45147f1a21a110c44c4547df2ac07f08048b49448e1650590f448685f45f76f3824624800f21690007d94597d875c4557dc02e45b0d345835a49732d7eb33d1018a04511a21a110c44c4547df2ac0801ba477494054059486474, 0x6fc35a49732d0ca7eb33d1671692ad2ae8a045448307f1a01a249347649178644905805922207b0f04884792253004635502d40ec2f121e30246623f45052614e12b27226159e60f13d0284b654a0880280007d97d845945575c7dc02e45b0d3, 0x47e2fa30255007b0007d97d84597da7d775a75d75c4557572b34466e537542c75244538442e7076e943337880678e7424324346d23f67253fd41672443973301071700b74c79079279479640141079979b79d79e02f7dc02e45b0d34580cc403, 0x48685f4740190f722f38203f10748045f0f246259e2811431305264be2740945200190007d97d875c4554597dc02e45b0d34580cc35a4977eb4452ad2ae4541a01a278644907b0801bb4934767df05805948048948847110324110485045023f, 0x42e74c79079279479670740143243472541079979b79d79e4167244396fe4036fc6e96d23f63fd42c73301071702f7dc33d02e35a7eb45b4970d30ca32d4580cc02807b4511691a21a110c10144c4547df1202ac0801ba44d477494054059484, 0x7d94597d875c4557dc02e45b0d345835a4973497eb33d4457074014034324347254106fc4511691a21a11673df4547df2ac0804946bc0543e747e0280007d94597d875c4557d77da45675d3754337572b344675244537880678e74200b6e5384]
private def sub_c_0_2 : List Nat := [0x4970193497eb44675244537538433d43337880678e74200b6e542e74c79079279479670740143243472541079979b79d79e6e96d23f641642c0107170cc0282ad2ae07b4544904831a007f49349105805948830055030246639d391695028000, 0x45675d44614c14e44d4be01815c46545f1770cc0007d94557d875c4597dc02e45b0d345835a4973497eb4322ad2ae4541a01a27860804934767df1f30580594890ed46f39d3916950580007d97d845575c4597dc02e45b0d34587572b30ca35a, 0x33d0286fd0584511a17df0804940591a24542ac05448648447e78647707f44c09a0ca34900b74c79079279479679979b79d79e7246d26e946848f3922bf76f0f430046253c0d72c52c40cc5a30fd1161531546366bc4bd0350680bc52707f000, 0xca4580286fd09a0584511a21a14547df2ac08049405405948607f2ff2ce53c0280007d975c4597d875a4564577d74557dc02e45b0d345835a7eb4977572b344675244537538443337880678e7426e542e7074034344014327254164106fe019, 0x49949803045b0c102d4587fb7f14522af2b086702e7f74920570564890540004322e62f554c02e0007d97d845975c4550197572b34467524456e537538442e70743337880678e7424014324347254164106fe4037dc33d02e35a7eb45b4970d3, 0x45319f1a444a0f04612227f822302e2e846447846654c07c07e2c52f10e421848c49205648805847b01644f52212b15d26726159861213002c3544b154108402c00075c7d949635a4994983204463ec3cb6b005800075c7d97d845545949635a, 0x7d97d87d775a45945675d45575c7572b344675244537538443337880678e74243401902849602d4580b305435a49949803045b0c16e542e7074014327254164106fe02f6fd32034e00b74c79079279479679979b79d79e6e96d23f64032af2b0, 0x35a02d34e6fd4984994583200300b345b0c105402c4521a31a47f07f17ec44b07e07d4784957e90574664863c54804722451071063a86860f622b03b0564600ef46159822126c13d14347c5224c40152740a15170190004321f01fe4fb056000, 0x74174302c02f00075702842402c0000197550280007d97d845945575c7d745675d7572b344675244537537880678e00b6e538442e74c7907927947967074337424014324036e94347256d24104163f66fc79979b6fe79d79e01902849602f, 0x34510100075f0f70fd00045901d0f700078e07f0cc80671a70a4000d300037342207f0cc00037302f78e80671a07f40142370b07f00037302f78e8060566d37260584346d27253fd07f00071a70a4064006d27253fd05800071a43540770b056, 0x7031207021a07bb1a91df22b80722f74772071d40f23d0003f04006d222f0001fe21e22b00045508b21e0007647661fe0001ac3481df0007657611ac0007a87a97aa1a900013d3461a00007657e376c13d0007c97b91200007746e411600075c, 0x34600000432d3450004567da36132d00080980b5dc2f100038882e5dc2c500000427c2ac0001db7718291c15563b70075a92ec83b5b527c0007597da1c11c100000423f03785c5a927400075975d16323f0000d381778b7db1017731167747ab, 0x8861522ac2c52f18872743453465b056d84882225d3c83cb0003b65b23c23c80001db78b83914115213b5633c20008915b23b61b43b600063589287f3b63b60000043613806395793b73b600023f85c5ab3800000040070375793610000043b7, 0x16e5a93ec00078b85a8861522ac2c52f18872745dd3cb3ec56d0123f362c3cb0000041083f300078b88715288688825d87f3c86692db8223d43e73ec0008391db5bc3e70000043d31085563d40007d74571081080007594571a53d300078b85a, 0x1931930001ad16a61347f00000446947900083977182c1b123f03785c62c2ec83b5b546900078b85a8875dd1528862743cb82b1e41ad16a3d461388427056d36134645e3cb00000445e45e0008848852363ec3d323f62c5eb86c45e000236885, 0x7bc25b71a5950007bb7bd7be6fd5690006413cf84882264f4f40000fd0865e97231911938414c400045575c0240240000041c14bb00045903303300075c34034000000456d5eb1084970007c17c249600019319184148100075c19119100075f, 0x6442985af82f5956ea34159e5e364b4c400075f2982980000868413ff64f2db8224f482f6445956ea34159e5e364b4f40005e445264b0007665e40005ca6915e30007e675e7657615ca0001ac84c59e00013d3413410000861200855697c01be, 0x2604f45954c40008652006185950005b16341b14f400078b5dd0d30fd7db83d3ff83823d3cb16e82d8861528393d485a47947f4817c449619184188724b6138652001104976a288885288234066934534603355656a4bb0245190864c44f4372, 0x6ad00078b16e1b16138656ac5eb8826ad00086511066965d3465756ac00065665d47966467800000a39b39783a66400000485c65d00000423f65600078b7db83d3ff83823d0fd0d38861525dd88785a3cb82d83916e3d447947f4c42b8230216, 0x2d96fb00019129c6d51926f74516fa00013d29d6f700013d19219200059e6c86d46d50001ac7fe6d40005e46636c800075c29c29c00045905c05c0007711411465561460000043d36b600078b6786ad2b82302162605eb59587d56d01234662b, 0x478b6362b521189c82f1b183a6343d32006c374500005c3ff03372a4806ea34159e5e364b7350007c972a05c72a00003105a49a72a00045505a05a00045503103100071c8963723c965f80982e2ec5b271e0008965b58222ec65f71c000004, 0x1466fa57515a65d7706ad0007717565560fe0e85aa77000083035d5ab75600005c6fa6fb6b619178b1b183982d2b823021616a26071e8652005f13407356647456fa00000478b6362b586882f89c2117455b11e41ad5cb6343d33e26c3745000, 0x57518c8842705fa34073573500016a6b63f314605c78b7db83d3ff8380fd77037215a56a57518c02488488584156d18e3638125cb4c382f0862967236d56fa77f00013d8426fa00075c29629600075c18c18c0000fd78b82d83916e6ad6b63f3, 0xf81411c278b82f3c989c2113e732d3d46c33e27a97aa00020033865f7a90003457813c98488223b67a000000436388285c3b756d78100078b83938839782e88b77f0003f36b60d378b7db83d3ff83823d4c46ad24b0fd14655116a77f65d56a, 0x7a00000d378b7db83d3ff83823d4c46ad0fd6b63f373525d82b5511c20f80df56d15a65d5a87350003f36b60d378b7db83d3ff83823d4c46ad0fd7351711e43c277f5511c20f81100df7a05c35a880d3723617aa8882ec3b67350000040df110, 0x7f71c32d15b37f700000478b23f03785c3807ef80b80d5b55c38397f700077177d2db2ec5a85b338838c83a7ef00000424a7eb00078b5eb87d86586c56d01245e61323021662b7e900088287f6697b900078b25d87b82a82b5eb65d66980d2f1, 0x6ac6138110df5e83e20245190868293c918c84118e7236436fa5e359e64b23d00037282264f8290000f82305758110005eb56d87d8040007a078b7b97e965615a7eb7f73ec1e41ad16a7707f957f0f80df62b7a00000041257f900078b65615a, 0x6ac00078b88888288487f6ac8861525dd88785a5e94692746ad00000482d83916e3d45e94694690004c462e01215a56b6ac00065d34656b4c400078b7db83d3ff8380fd0d324b23d4c46ad7357a034565d3467810338048888522b888487f575, 0x73561811a3387785796333638313728226486462966ac0008177743333cf63380b38884837282264864629673500075c33533500078b65665d67866780d3976ac87b7f75cb1e46ac00078b65d66785a39780d15a6563ec6ac6c38481c32d17a9, 0x65d15a3f36b682b1e477083000078b6ad6ac3e286c5dd1b173515a65d7a03972741c32ec64f6ac00078b62d6c32db2ec82289c7a000061861e2382704c456b62d0127350006ad81778b6ac5e9270885236595667699345346804335116774031, 0x3356704978128928222a25b06cd8184ad08672362543e2795fe85e86445162500013d84f86400013d76e85e0008445fe5fe00076184400075f2a22a200078b1b15dd3f36b68305518370f883700065d15a78b1b15dd3f36b65515a80df837000, 0x49476184f7e045186e00076c6cd0003f30fd56a02405c6fb34503372a6c91160863354978124ad80f8185b06c900078b23688588405c6fb3f36b67db83d3ff8380fd81780b3880f823056a55102418c82b1e41ad8415cb18e34503372a480116, 0x5566250000fd6ac3f36b678b3e286c5dd1b183756b8848852366252965515b10df29600005c3f36b60fd81782b1e41ad16a14656a18c84118e6c97452964666d586e86f48c2960006cd16586f00075c4551651650006cd86e86e0007e37e1765, 0x87100078b6b63f36256fb62682b1e41ad83756b2366c780934582e5cb6260003f36b688615255683700078b6c988615285a8322ac34562662600000a15285a8325c382c83955683200078b56b5518852360df5b16c900082d83916e56b886152, 0x7d18817d388a00078b7db83d7bb1a980787771d83840888100071a7af66171d8a44064003f56d28770007c97ca7ca0000041c155188615285a27c27c00062638880b6fb3f36b678b82b1e45cb83734556b8852366333728718730008488225b5, 0x77f89577088a0000d323d2960fd6ac3f36b681778b6256260f823056a02487355127c88785a3cb86a3354a31167747ab7020860851207ca7bb7cc7bc88a7d03b54067d18817d32960000d38171167747ab1207ca0857025697cc7bc7d022f3b5, 0x83988d7f780d6398481c32d18687cb0007c97cb6ac0007b87ba2960000d378b0fd23d6ac6b629615a65d88a8307ef5aa83988d7f780d6398481c32d186823d00065d15a78b2741c32ec6395aa80980b88b88d00065d15a3f36b678b38839782e, 0x80187740083871d4088940007826ce88f00083d8773318386ea6eb3324366d088e00075f3323320007b86eb6eb00075c3313310003f36b678b7cb6256c95dd3cb6263350f823056a88a0003f36b65516c90f86c90006b678b15a65d88a7ef5aa, 0x7266d33fd8990007af78781c7223f98980007c96eb8144368970007417c96d778b7db88f0d36d083d89480678f8137937958074326db6eb79c8158144367878387224123fa72c72c0006ea70c7af3f281400079581479500000a79579500071a, 0x72b6da8818810007c96eb8148974468388986ec3f58810006da7c97416d778b7db88f0d381711683d6d02967ae6eb7ac8818148974467878388986ec72273c3f941244356972b89940b42b73489b3fa6e972b0007c981489741442672289b000, 0x4061a973c8074368776ea72b00078773c73c0003f36b60d38177c911629678b7db88a82b1e416a83014683756a56b33518c8842705fa84188e33118e8078817c189e7c10007bb7a87bc7bf89e0007bf7be7bf00074178b7db7c96d783d6d072c, 0x18e72b73c88a89e8a17af0028a200010a05f8a10001fe05f05f0001fe10a10a0001ac5ca31589e00088105e88a0006cd05e05e0006cd7ac7868810007e376c7ac0006da42a4226e873c0006d00d38177c911678b7db83d7ae6eb72c72b8817ac, 0x8ac4938ad0007e87647f676c8ac0008aa6cd0808ab0007647f676c8aa0006cd84d8a90006b67c959e10a8a164b8a38a58a689e8a70035a90328a80005ca28c8a70007c97af0028a60008444928a50001fe07e8a30000d381723d7c911618c841, 0x3ec8b900013d28a28a0008aa0340340008b08548b80008b48518510007ac4638b70007ac21f8b60008b44548b50007f676c8b40008aa7f48b30008aa6cd0598b200013d8b02ae8b10007e67e87647f676c8b00007ac84e8af0008ac4768ae000, 0x8b03103100008c04444436e18c10007b86de6dd4448c000058359c01b8bf0008387c973c1f48bb8bc4448bd8be6e873c0006e16de4348be0006d66d942a8bd00083878844478978a8bc0008ac5a28bb0008b013d3138ba0007c98a600303428a, 0x16e8858177c91167db83d8418a888185e88a8a98ab4514498ad8ae8af8b18648b28b38b54804883d28b68b78518b88b98ba8380010343ec37273c6eb72b5576ea1f413b4368bb59c8bf6e18c13108c254a73c0008b454a54a0006cd0c08c2000, 0x7678b585e7e08bf8c17af8a60018c30355a98c40006cd0350350008b028e8c30007ac4948c10008ac8bf8bf0007e67df76205d7648bf00013d7e07e00008b07677670008b07638b900023d7c18a278b82b0d36b63f31e414616a830837575236, 0xce0006f36f443e8d000043c42a6d28cf0001ac28d28d0001fe0578ce0008cb4958cd0008cb4788cc00075e7657618cb0005ca7ff8ca0008447f18c90008447f08c80001ac8008c70001ac7e57e50001ac7e48c60005ca8028c50006b67c98b9, 0x1e08d38d48a600389e73c0001fe0368d400023616e8847c93ec28d8cf6e86f46f38d04480ce6d06e18d18be5c942c4436eb6d90c84464325248d22433e647c8d30008cb6bd8d20005e45245240004590c80c80007b86ea8be6ed8d10004590ce, 0x82d8397708d60006b678b8d588785a5a98d500078b6b63ec3f35518110df5a88d500023d7c13f36b60d38177c911678b7db83d82b1e41ad16a83014683757527088516e2368a273c8c48c58c67e58c764b8c88c98ca8a382805b8cc8cd8388ce, 0x7c978b82d83916e1468375758112168d78a58c88ce64b8cd05f8a60038a70327708a700078b83982d6f46e86b67c98a305b8cd8380036f38d08d40ce8d18be6647456eb1c32ec0c84d28d70007cb3f36b678b89e8a68a105f7e58cd28d8d48d5, 0x424a38dc00025d37278b1c21410df36186861e1c354e8dc0005e454e54e0001fe0890890001ac33a8db00075c33a33a0001ac7ec8da0001fe7ea8d90008d705f8c98a628c8d80005ca28c28c00075f7e728c45228c0001fe7f28d70003f36b6, 0xf81100df5af8de8d28d385706d4ae5c900045506d06d00061780f3c98de0008dd1db6d07cb8d53723f36b678b88785a8327aa5c986a0424a35c90003f36b678b1468375518dd0006d064b8ca7cb8d53f36b678b82a8dc55188785a8325c986a, 0xd378b7db83d23d7c173c7cb8d68177c91168cf8a76f46e83f36b68d53728d88cc8d98cd10a8ce8c58c67e58a58c78da82805b64b47e8380036f38d08ca1e00ce4486d06e18d18be42c4436eb6d90c84464328db7260898dc8dd1db1715c9551, 0x61e26027025e8486226352008e00000042387785796181088df0007cb6fb3f36b678b8dd17177f3c28d28d35518865dd88785a5796338888223b68dc00000478b80d80b2f11c127c5c33b78d30001c20f81100df5793c98888828223b68d2000, 0x6228df0000d373c7cb23d7c16fb3f36b68177c911678b7db83d8d68cf8a75c93458dc25d87b8e05511c21410f81100df8df5798953c98de61e26027080d8486226353e25c90008dc82a87b25d7cb6fb3f378b8861525dd88785a8df5796332f1, 0x1410f81100df7aa8224f480d3973b68e100078b0f86b68df3455c32367cb8d537282e8090df1108de6fb17161e2608dd62287b8683e21c36358de0000f80df1108de1411c27cb6fb3f378b8dc8953c925d87b80d3972368488225796352603e2, 0x4514498ad6e86f48b186428a8b28b38b58386f38d04804483568d18be3d26eb8df4465a58c40008ac5a55a500013d3508df00075f35035000013d35635600075f3563560007cb3f378b1c21418df80982e8de57988825d8e13b62ec8de00078b, 0x2b88e425161f2510000043b08e40004573b03b000000412513b8121c11db5568e30003728718e200080934582e83a8e10005c90d373c7cb23d7c13f36b68177c911678b7db83d8de55188615288785a8e08c434584188188a8d585e8ab8cf, 0x6b60d381723d7c911678b7db83d7c173c7cb5c98c482d8391b116e14683781157521626071e8652008e18e25af8188e357201b4ae8c22518778388e588a8e68e78b98a67708b58c35c900005e0358c18e70006cd8aa08e8e60008cf6e18d08e5, 0xb10008b034934900075c3493490008aa05d7cb0007c97af0010010000d381723d7c91165c91013f36b688a8e61918b98a68b57c17cb8de8d55518c33cb7c10008b98b53f36b682b1e416a83018c14677056a8c37c10008307cb73c0006fb3f3, 0x8e43188e86547514192b400020a15e5578e800075c3183180007ac60760700071a71d8c48c40006d66d94008c40008b45235230008b44508a600046646d84c7657dc76176276c76478616508048d46d0008b454d54d0006cd0b18300004550b1, 0x8b68b78518b18b58c18a94498ae0010d38177c91168cf6f46e834910124b6fb3f36b678b7db83d8386f38d08e56f74486d08d18be42c6eb6d944643283070572654d2162e546d47e2ea24273f8a652340940c2591048843ec8c46074713722b4, 0x3492968c46d36e26e96fa8e87878987226eb79c3f981570c89b41273456940b8150004234356d38e800042b43d6d38c400088825d8825ab67f00015a28a60065488228a0007ac67f6540007ac6006000008ad8b38b285e4518644888af767480, 0x8433722b48d355127c88785a5bc2c52db2d163e7c10000042b12b400075a2b12b10000d373c81723d7c91165c91016b678b7db83d7c18cf0017cb8bf8ad85e2b48b28b345187786480680748078f8b681328a79367f7956008158ba28a000661, 0x7c18d681582d8391b116e1918e166414683759e10a8a18e26335756d464b8a38c429c2b848b5e38436018982236010008447f88980008cb6016010008444758430003f36b68de3cb5518150000d373c3f36b678b7db83d6d26e14818948d58de, 0x7c911678b7db83d28a1df60182b1e416a14683777057588427088516e2367c18d88a88cd7e58ce28d8a58cf6e105b8388d028a00016a0d38177c911610156a5fa18c34084172b18e7c10005c928a1df0d373c81723d7c91161016fb3f36b678b, 0x3ff6f01167728017094043f473f6f243f8d800000a1167727576cf7223ff6617ba8a80af74178e80671a8017087bc4127be3b58d00004590af0af0007b86f18a800077d00b89b0004550ae0ae00057156a01b6010000d373c5c93f36b681723d, 0x79d0568d00287878d88d000000a0ae1166e479e77279d8d08d87554224454347436d272578e80671a70b4016d37263fd8d000000a0ae1167727a37576e444643675842372673e4110af8a88d879f8067a279079279479679779979b8d800000a, 0x10124b6fb3f36b629678b82b1e41ad16a1468378e257588427088516e2367c16335b08a23e286c8188e35f15ef6013404c36eb72b8d00ab3245690904e91cb1ce71a8411cc7c10004590ab0ab00000a0ae11677289b6e47db78e83d78280679e, 0x7c128a3450d373c81723d7c91165c91016fb3f36b678b7db83d8dc8391b116e4811468376d05758112b821626071e8652005f12513408776eb8386ea3414248d68a78bd8a70003f36b68de5518e08a200028a3450d373c81723d7c91165c9, 0x5c988615255671e0005758112b82162603c95955c90000d381723d7c911678b7db83d6b63f36fb5c910173c28a3457c18a282d8391b116e4811918a71468375758112b821626056d71e5fa87d2003402518778386ea3418a18c46e26e943828a, 0x87b5c36c380d8a700015a65d5aa7f700057936165d5a87c100078b71e1c21411468391b417177f7f75798d288287f3456c371e00078b71e8d355127c7f788615288785a5562c51b417157988887f8293b65bc2db71e00078b83916e6788e18e2, 0x2d15b571e0005aa62d1b48a700078b71e25d87b82a82d8a78d35518861525dd88785a2742c557961e2602706132006c36353458485b071e00071e87b25d78b1c21410f81100df7c117161e2382602707f76133e28a73453c98488298a700082d, 0x1e482b78b3883972387788bd6bf86c8d801215a1466185758848d80000fe38871e1ad1e482b8d662b2db2d18d88d80000048d88d800075a7d75565b50d48d800000a7568d600085a5dd6bf8bd00078b71e0123467ef8a738839782e77f5a8895, 0x34582e6c388d00078b71e82b1e48e288d34565d3461468d888427088516e2365b087a6333e286c61871e00016a78b47f5755dd8d800071e16a1ad1e482b78b8d85cb88280b80d8bd6bf3e286c1b17a088d01261814627057588d00071e16a1ad, 0x4347068ed0007c97416d778b7db88f0d38171168eb4194118e98ec0007c96d774178b7db88f0d38171168e08e98eb4238eb0007c97416d778b7db88f0d38171166db7263f68ea8eb00043d4357078ea0007076e93f68e900042b43d7268e0000, 0x4326db7063f68ea7268ef40077770383d6d070741c6fc66183844440843e73f00f7044056fe71241500f0001167757770007757777750004194117078ef0007c97416d778b7db88f0d38171166da8ec8ed8ee7258ec0004184107068ee00043c, 0xf00072b00f6d02967c978b7db83d7bb7a86db80771d8778948a44066da3f57258eb0023fd0020006614088386db0007c97416d778b7db88f0d38171168ec42a00f4224117066e88eb00f0007c97416d778b7db88f0d381711672c42a4226e8, 0x6d04a50bc4ae01b60934072b6eb6ea3414466d46ec72c6090005ca18072c0007c93406eb6ea3414468c96ec28c72b0004550bc0bc00002b02a6eb6d000045575c02a02a00075f02b02b00045902b02b00025d8882da00f00f0001e45ba1401ce, 0x61888288863577f0fe88485225d5dd81723d7c91166eb6ea4364467c46ec4967bf7c08944d209d0c84ae8c28e66e18eb00010f78b5dd0bc8794ae72b0663c46c88940006c848c47e86e6c80006af87d87f57472b00083d8778386567c988e5e8, 0x23d7c91166ac2967db71a8018777cc7bc00200f2c66095ea2888eb8ec4a587989472b7ce7d03c47d16c87d33c600f00078b5dd0b704b4ae47e01b3c457272b1018ec00045504b04b0004550b70b700078b7db83d83810f0d328a71e6563e286c, 0x8888298842b88821b15dd4bb5b02ec64f6350123882c55751ad0df63200f8eb2b48ec00f00082b1e45ba8ec0000048948eb0007591bc89400010f78b5dd0d328a71e6563e286c6182b88848882ec64f0125751c21ad88263577f0fe85225d817, 0x6d04a58d00bc54301b5723406eb6ea3424468df6ec89e1df6e100f00075f3423420007c91018795724a501b4d00b76eb6ea0b94460c86ec8c28e66e18f10004590b90b900033588e6708f000078b86189f89f0000d328a78b3e286c71e656618, 0x82b5795638868f40005b23c81e48f300078b80980b80d6c78f20000d328a71e6564bb81723d7c911678b7db3e286c5dd1b161888825d8528822b888482988d00f3976c36353462db2ec0e85758118d288c1c21101e410f89f8778f05e88f1670, 0x3610000048222b580982e32d6398f50002003388f211a71e6564bb78b8f48573456bf0f823061388488516e62c37236165f8318862db5638f382b8f40002003388f211a71e6564bb78b6c70f823061388488516e63386a84837282262c8f3346, 0x45506806800045906a06a00071e65678b20011a3388f28f423685a47f6132b823021689636163280e37282262b8f33462f95791c236100078b20033871e6568f42366132168962302b847f85a8f211a8573458f562b65f3612ec1c28f32f9, 0x3338658f48f32d18968d200078b2db2ec8222118f400023d71a00200f0d328a71e6564bb8177c911678b7db6188f088d6c388825d8522b888434682963547f6132db2ec0e85af8d281185a63310f6014ad06a06804104249a8d2000455041041, 0x5636351103e26bf3e400000478b8391b41db17188b5c385780982e23f3d356363589226514157d3d800000a26526500077d3d82653e487e61326500045635c35c00000f0d328a71e65678b8d288280980b80d6183cf8d200000f0d378b8d287b, 0x2db2c02d18ec87e5ba8391b417188b3d85c380982e88615223f3d363557d2652650000047452d10df2db78b87b82a82d89586a5c380982e5633d36358bd20087e00000480678e78b1c32ec80c8878ec3d85ba87b82a82d8955c385780982e3d3, 0x71e6564bb78b3c823061388488516e2366185b087b8f48488f33c800036171e65678b3c83336182b88846133c800036171e65678b6c723647f6132b821661889687b8f43c83c80008653bf6c63bf00000478b80636b3712b77f335c78e3e4745, 0x7db2c12c287e4ad60133588e31672b3c13c048c48c00075c31631600006a06848c87e0008868eb13155e3e400000f0d328a71e65678b3618d23c888280980b80d6183cf3d800071e8eb26536178b3bf3c888d87b3338f48f32d18963c8000361, 0x2da5ba3c114010d1d21d410a2e06168a317984300f0001fe2e02e00008b410d10d00023d78b0d328a71e3d80fe77f38882e39789565677800f3cf6182b88846131108884bb47f8295af2db64f0125753e471a00280188763310f8528177c9116, 0x2c26c887e3c04ad60133588e3166af1400002da5ba14010d1d21d410a2e06168a31798431400000d328a71e6564bb23d78b00f3d838839782e0fe77877f8953cf6188882b888482947f6135af2c51102db64f0125758876333e471a80100248c, 0x8951b15751528873e463371a80110f0021403c106a4ad60133588e3166af14000023d78b0d328a71e00f26027065620086561e2d164f01257515217123863580b80980d8953e471a0028291ad8d31b188763310f80125e8177c91167db1402c1, 0x2967db7bb0023c106a4cf6c68613168f03d800060157510f85a6333160000046c35cb3d32c500071e4bb82963580980b5af2c20001ad0d320086500f25e78b27026023861e17128a71e65681723d7c91167db2d182963564f80980b80d8d3012, 0x8652001ad1402c28481c31d95bc88d1b15af8682c534657515285a3e471a6338f00023d810f3164ad06804104249a1400000d300f17178b28a61e2388652001ad1402c28481c38681d92c534671e4bb5bc1b188d25e27026065681723d7c9116, 0x76c7e37e10b169548c0004550c10c100045504604600045906f06f0001ce1cc8413d800001234662b3160000d300f25e78b27026028a71e6561406135dd57557f7f91400000d300f25e78b27026023861e17128a71e6564bb81723d7c91167db, 0x6137c94ae0bc06d4d26c847e0b706f48c6eb6ea7c457827e4240c849661451a7bf7c03d13d100004102424b04648c60176c7667647620b286b69648c0004550b20b200004624b0410247e37e10b10c06956010004430410240c124b046764766, 0xf2602706133e223886c6c380962b37263210f1d980d8954bb1b15b02f13165dd1411c225e61e17181723d7c91166ac2967db71a8018776097cc7bc0026683d855e5ba12e2c62883d101b5721016af3c46c80663c67ce7d07d37d128800010f, 0x1b00071e4bb2c25af8482c200034578b86c8eb15136d4d255e6c689580d60100000435c4d200078b0d328a71e65600f26027014011061386c3e20f81411c223861e1716c380980d8952888eb36d55e2880001401100df0f828a0d378b71e656, 0x3186af6af0000d328a00f61e2381400f80df78b71e6562602701106133e286c2883452c282b1711c21416018771b15dd25e4bb81723d7c91167db8481c31d96328f010f5e88f16706d04a50bc4d001b5723406eb6ea3424468df6ec1df89e6e1, 0x23826027025e1401c21410f81100df6133e286c5dd31628834560171a8018777cc7bc0028382c282b3d855e12e01b82963564f5ba63289c2c610f3d16096af7ce7d07d17d36db44471d4068a48e53f54046d100f00010f0660236c85723c4101, 0x75c17d17d00080988d28800088427061823d00078b33386586c8f48f21408f338839782e3cf14000078b86c8653332d189614000071e65678b2003e277836126027061301b0000d381778b7db83d23d7c92966ac11628a71e65600f17161e, 0x1e471e65600f81747f8d85dd4a724b06d56b28a1160bc4b60b76ea0b83618ae3cf17f0026eb3d80ab0b942455e50012e2875783d10008ac8b07df3cf0008ab2c22c66c836100013d64e2c60008aa7f52c20007c917d17f84128a00075f17f17f, 0x8c96012c10005ca84a60100013d7e25780000aa0026eb0ab0020004550aa0aa00045508f08f00000488615288785a4b60071083b762c4b60000d371e6564bb5af1e41ad3168d81c21413d18eb12c55e3d100078b7db83d87783880171a16a0d3, 0x8411d255e4ce5d735e46849a0d906a5660d900078b0d371e65623d2c18482d13d12c100078b0d371e65623d4bb00f8293d12db0df21664f0128d84a65750241525dd85a56a6135dc28a0688398d03e44b671a08f00217f8411d24ce2c147e578, 0x2f10d900078b8481c32d18682c10000d301b1400d90d90000d371e6564bb00f78b23d2882c180b3880f82306c33468118d84a68861525dd88785a02404161356a06828a8d04b64a98888528298916335b03c810f83971a80157108f00217f30d, 0x3c800073c3f36b681778b25d82b82d2c18de8a28d355149c34582e88615285a0248d55c32f15792300418d00ae61e56a28977464604100075c28928900000a49f4a91762f10000d378b71e4bb65601b0d925d87b82b82d61861e2382c163580d, 0x3ff8078380bd8c222f71d40f7203f17475660000d300f0d904173c3f36b681778b7db83d8312f13c81523d10bc7731167747ab7027037c91201a97bb3ff8078380bd8c222f71d40f7203f17473d400049d4a716e3d10008318883f35793d4171, 0x4885578516090007ac5a35a300013d3af3af0008b00b46af00075f28b28b00082278b2ec2db3e78dd6090000d300f0d904173c3f36b678b8823632f15663d11528375791715660000d381778b7db83d0bc7731167747ab7027037c91201a97bb, 0x63372b0000d30d973c00f0418913f38f30e84a882278b2ec2db1406fb6b67db83d6091e41ad16a8371465cb65f4a649d3453e20240aa24b06d48c89f56a6cc47e71a8770bc0028384cb28b2896ea0b88c23618306af3af8ad8af5a38b58b38b9, 0x3f36b678b7db83d8918f32db2ec0e88224a86098391b116e72b8371467a965f5754a71ad25124b0b704649c71a87762502406800283847e6cc0bc4cb28928b6ea0b88c23618306af3af8ad8af5a38b58b38b94885578510020008222ec1b18e1, 0x3973886fb8c269521616a63249c06802448c83047e6093af02400000f0d30d973c78b3f36b60413d456600277f8373d18c224b8e214682e3973886fb4a657502448c8308856096333af06d47e6950007ac6956090000d300f0d904114073c6fb, 0x5752566950000240d30d973c3d45660020fe00f3f30418914a878b6b677f8373d10b77db83d8776958386ea0b802400071a80148c72040f71d40622f6950003f174748c00000f0d30d973c78b3f36b60413d456600277f8373d124b8e214682e, 0x78e80671a80170a70900f72172743540602c42673e40b43673f7314058996d20410007c97416d700f02400078b7db00278200f00078b0d300f0d96b63f373c0411403d456600289177877f8371460242516955758840020003f378b8e425161f, 0x3af8ad7477470002412224714911bb7470008ab7e08ad4518b38644806cc00015a01288788556b56600023685a56b3d400087b1401400007570280d34464267580d900075737378e0288064460567587260410d3000373445755414411757446, 0x8610003e27a97a900015a0123d45663720f81c21106416343455dd74556b37302888427114257914200013d2972970008b013d33d7e200015a01237277f56a0e00f86716413457ab00023021667164134577f0004517678b12228818b546d8ab, 0x15a0123d45663724514497678b18418818b58a98ab6cc8ad8ae8b23d27478507ab7e22972111420d37a98618865dd15287e4692ac2885bc8730d300015a0123d45663726336fb5e923d87e00015a01256b88427023d69571a8012573b261f, 0x3b66b625d82d5517458865790d300025e27062274500087e80982e6356c900014015a0125dd1b13e256b6c923d46900056637286889c21115a0123d482f1427a90f823056a18d3e72c534587e1b15b027c21100013d18d18d000641745345142]
private def sub_c_0_3 : List Nat := [0x14600001b6b63382008f277811a0123727ab7a98962ec8873b682d8de5517ab00001b6b63382008f277811a15a0122160df2d12db7453b625d82d5795518867ab0000d914015a0120d32112160df2d12db56a18d4696c920011a33877801b8f2, 0xfe3b60001ad82b8f28618733b638882e3976c73b60002d18968730002db2ec65f86100014023d47f74500015a01237220011a1b433877801b8f26b67ab16a82b7451468373c85cb56c5753b634529b23663329b00078b3f36b61468391e48de, 0x6333360000d30d981715a0126b68738158a255110134577383270323033656a33600013d33633600024b15a01282d16e1918398374a788105c6cc8730001408f286187363538882e3976c786100015a37282b1ad1e47456fb8f28618733b65b2, 0x2884f45953360005c98111100df3c95950007410d90240d329b1403366fb28887a3b634915a01237288785a5b082d4817aa73e7e256a2164f44f400078b2b82302604f45954f40000d90d329b3b614015a01237286111033623d2885c988785a, 0x56a05c18d6cc7678815c90007411ad16a14002415a01237271e23d5e84bb8d84a781118d0df45176763286488110f8ab4a48ad0868b36435c90003e21b15dd14015a0123728a223d5954f40007410240d30d914015a01237229b3b63366fb23d, 0x7840d914081700f02415a0120d324b3365dd3e25c980934528882e6b63d181586e11688b10134067988d0006ea6d66d86ec42588b0008aa62486e00005c05a3618ad8b348049a86e8150003e21b15dd02474115a0124f416a82b5c96b61463d1, 0x59506d7458ec0008b444c8de0008b97675788b57e06af8c14868b28d30001408d201b2888d200082e8091400123726b68e188e8d027c5518875dd5bc7ab2d12db6358d200082e34580982b1e45cb8d00001468de82b88e0007416cf7873627db, 0x1d255e8f18f34431376e08ea2be88b1370008b45068f30003627416cf7877db7840d902488d0fd71e17f3cf3618ec5dd8ab28b2c248f8418d381728a11600f8c20bc6e04b62be0b788b8f100088785a5b08f000015a14001b23d8d20123724a7, 0x28b6438f400073a72324b5f056b30d8f100088785a5dd6338ec0003627416cf7877db7840d98d202488d28b0fd14081700f15a37201b71e23d4bb28a17f1168413cf4688b98d38ab2c23618b38de8b548f7d68c38ec8861528f082d8393e471a, 0x63366e88530d81172889514657521688c6431878b38818ad8ab8f40003728ec7417db15a0122368f42160df5758f400074115a01281100f02437288c8188f18f40488f40008f424b02978273a8f400075f0290290004590290290005f056b30d, 0x247db7840d914088d0fd28b8d21376b66fb8ec3d124b8f41b106d3e24f488e36116a8ad8ae3cf5758b28b385e8842708c14804514497677476958b171a8018b53b23d261f85025713700015a6b60120240fd3727418d26fb8ec3d128b00f8f4, 0x8f60007b88f782542b7078f80007b86f08a842c8f700000a82570b70777242b1168f600074174274043388d0006cf7873627db78400f43371a80140271d8a44066e03f03f56d869500013d33c33c00075f33c33c0006cf78736215a012372741, 0x1ab8fc8fd8c38fe0008ac6738fd0008256e942e42b6f08fc00013d8198190006fb3623728d26952b48e48fa62f8a22651cb8fb0006fb78b8e41d126562f2b48fa0006cf6958f68f900043374688d71a8016f84027208f68f871d3f422f6d140c, 0x4337439022e948f9030002eb2ea7469020008ac6949010008aa0700700001378fe85e76788188a6cc90005c8fe0006e06cf7c98f78ff6dd43c42c6f49000006e57034246eb0dc8ff0006cf13733c4338413cf8bf8b98ab3618b58c181905a8b2, 0x46656a2899060007c943374688d33c0123728413cf8b97678d38ab2c23618de8b58c18191ae8b18b21ab1666c766d6320706d17249012bd3fb02948f72f2be30c9059060008818b98b58d374190290333c9047460e39050007ac586904000741, 0x8b01a29090006cf7675c88818ab8ad8af8b23936099080006d17243fc9070006cf13743374688d6fb6b633c36215a0123726dd7c98153d190685e4514497675c88b18818b58a98ab6cc8ad8ae8af1af8b21032411043938508a663224226a0e0, 0x1c39060006cf1374337466b60129065515c31ab4495c80f990600085e7e09091ab8191ab00015a6b601236288d6cf1374337468fe3d19069089060004326cf33c43324b8c26e072590790885e7e09098413cf8193610701ab1ae66f90800013d, 0x36164607890c0004550780780004517678648418811e78ab6cc8ad07a8b364790c00045907a07a00087d87b6b63f349f90b0006cf1ab4515c88b186439239348990a0008e42b41378fb6fb6b636237262f4d237190682d1b183972b1d16335ba, 0x3cf8c15cb8d30708b21db6d17249012bd3fb0295bf5bf0006b68171c32ec90c5b287b65911a49e90d4517678648418811ed8ab6cc8ad0748b364790e00045907407400085e1ec8417031eb77390d0001b463590b90c85e7e08413cf2c65781e5, 0x6348508a60e024226a46656a2896450001376b68fb88d6cf43374690a5c39086dd7c933c5bf4514497675c88b18648418818b58a98ab6cc0718ad8ae8af06f6e08b28b31046452b94858a62425bf0006cd0710710005c381737285e7e090d841, 0x1e53611b41e61ae6e566f63442e90f70c7bb9102df90c8928882f102756d57030966f00075f3093090006e97073f191000042c42e1b090f00013790a5c36cf33c15a0124514497675c88b18418818b58a98ab6cc8ad8ae8af1af8b2103241104, 0x8e42b46b681736201290a5c39086dd90e5bf64585e90990d8413cf8b55cb1e53611b41e61ae6e563442e90f70c9102df88063066f7f35bf0001376b68fb88d6cf43374690a5c39086dd1207c98fe81733c15a01264585e90990d8413cf8b55cb, 0x9093cf8c18de8b566f6e072590707016b5510e390e5cb87b82a6315bc1c316b0001b43e76302ec90e00072585e3cf3618417e090d1ae5cb8806221e61e524b16b6ea7685803f716b0007ac6bc8800006cd04a66f0001378fb88d6cf4337468fe, 0x84882265991100043374685e1ce4511268b16e58b542c42e1d07181d00000123725510e090e5cb87b82a6315bc1c390e00036290680934582e6b68e115a0121378fb88d6cf4337468fe3d15bf3712366178578e42b44326fb81733c37285e7e0, 0x6cf1374338fb74688d6fb6b636215a0122b48e490680934582e8e18fe3d15bf37116b45144976784190e1d091487b5cb5ae1b491363016b00015a0129126311b49135ad9140008318880e861e57991300091191262f91200080982e6c6912000, 0x6cf13743336215a0123726b66fb8fb88d7468f616b88785a5dd1528ec80934582e8e18fe90a5bf8324d890d85e9098373c88413cf8b51711e61e590c3614a86e56ea1ae42e90f6349062df16b0006cd9069060006e99103fe70c6ed0c6906000, 0x1525dd85a88788688d15a0123721b41db1718395b05793452888843333c885e4514497678b18818b58a98ab6cc8ad8ae1af8b23d27476136bf65f8502172314663c800043374688d8413cf7673611ab1ae8bd3c800086c3e22881e6000817, 0x3d28b63c88b71c88b85850008ac5853c80001525dd85a88788688d81715a0123723c85bf25d87b82a82d90d5795b04514497672703452888b18418813388b58a98ab6cc8ad8ae1af8b23d27476136bf65f8502172314662310008863e45565bf, 0x82d5b05bc3455858413cf8b97678ab2c23618de8b51ab8c18b10e38328bd8b228a3dd1667d647d9046451c48fb0008ac8596450007c93625dd85a8876cf13743374688d33c01285e4514497676458b18640e088128a8b58a98ab6cc8ad8ae8b2, 0x3626cf13716b23115285a88788d43374643233c0123728fb5bf1db8393e75b03455858413cf8b97678ab2c23618de8b51ab8c18b10e38328bd8b228a3dd1667d647d9046451c458500036285a88788d6cf13743374643216b33c01237282a, 0x21739137063f8fb0003621525dd85a88788688d16b1376cf15a0123721b41db1718395b05796173452888843338fb85e4514497678b18818b58a98ab6cc8ad8ae8b23d27478506152663de62262200043374688d8413cf7673611ab3d98bd8fb, 0x85a5dd1522315851168fc82542b7076225bf25d87b82a82d5795b05bc61e2382708093458fb8418b919a8b56698c323100075c19a19a00088d6cf43374640185e4514497678b18818b58a98ab6cc8ad8ae8af8b23d27478506153de6136bf261, 0x8b02a52a50003458575c36224bb6220005b15630e36220002881b43cf3618418ab8c18b27d62c68b98b557882e34580915a1c32ec5b264625d19a42b66961c8c361c0007ac4775850006cf13743374688d2b416b81736215a012372886887, 0x3617d66cf13743374688d16b7671ab3453621e66bf3dd47d6451777681ae8b116682e80923143233c15a01228811a1b43d561c62282d8e11d15d733b7f32b761e55e57a57e7c912028a1c46f87bb56c8fd9047764022a586e14e14b9064b714b, 0x2c66cf1374337467671ab8de36157836216b1e682e34580923188d2b48176bf1ae14b87b3d91167747737027033c000c42e90f3da9108fb48e30164665b1c311a1b462233b1d114b00070f6ed3f08fb0008413cf8ab5858b98b58de8c18b22c2, 0x6319148883c362162100074688d3dd82e8092b48177737027036f83c042e6319148883c36218fe0003cf8ab8c18b28193618418d336216b1e63458176cf13733c43315a3d98f77737033da6152404682bd28b8fd6220008418b98b58b13cf8ab, 0x14b3712363cf3618418ab8c18b27d62c66cf1374337467671ab8b98b58de2c257882e80985723188d2b416b15a0123721ae3dd47d6222881b43383d561c8fe42b62163f9136318765d782a82d2f95bc0e361c00074688d3dd82e8092b46f83c0, 0x6bb3910008aa04904900039339146f38200036216b1e634523188d6cf13743374643233c15a0128413cf8b97678ab8b51ab8c181914b61c6668c38fc7c928a01c28b3d146866f0486e07258803f724b72f72e38214b00045575c01c01c000362, 0x15a0126bf66623661561311e26a8a614e1044715817c98f78ff9008fc82542b42c00c1ca7505cd8e15511e711e00023685e7678818ab8ae8a98ad4494518b26cc8b18648b68b78b817c15a0120fd17f3d10496d17243913fb0295815810008ac, 0x88d7468f623114b85e4514497678818ab6cc8ae8af74738211e1af3de61588516e2365c35b14bb0e056311e0003628d26cf1378f614b85e7678818a94498ab8ae7476cc4518b18b58ad8b23d28508af23143374688d16b1e682e34561785733c, 0x64182a87a1db1c32ec62f5ba87662200015a01237257588516e5b027c6210002b415a01237280d3972363715750e35af82a87a1db62f5d787661c0007677478818ae8ab58100071e4bb8eb5ac26514b00016b6cf13743336215a8573458d21e6, 0x2c23618b27d661c26b47d3dd3c90e362280d3973717475ac82a1db5d761c0008eb1d15517470002b40123726225dc1b11d16bf5ac4d262200087a27c6c71b16220002b437261c6210e35af64162282a4bb1db1c32ec4d25ba5c31d161c0005af, 0x39723637161586c3e21516c68fe0002b436215a3728fe4d290a61588516e5b063387a8fe00086c1b13e21515dc91287a90a00036215a3728fe6151b15dc5c34bb8fe00088516e5b05c34bb8fe0002b401237258185e7e09098413cf8c18de8b5, 0x8a08814518b99138de61c00085e7e09098413cf8c18193610148b210447491300013d8a08a00001db4bb87a82a2b401237274727c1b190e72b6335ba1c372b0001db82a80d3973715d790e00014e1128de3c99090e045190c00036215a8fe80d, 0x33333876790d89d61861e23863090c0004d23716bf86c1b13e21515b01c32ec6598fe0006228b95781ae8b547e6af6220008418811af6cc62200011e16b1378f92b46cf43336201237288d74623161c44d8fe90c74772b5ac3716223de3df6cc, 0x6c715162f4d26661b14bb23143374615a0128b97671878b51888c372e8fc90801c3d19080009141d08417671871cd1886fc1d000013d18818800043374688d6f83d87766e542c42e7189140003722b414b88d62281715a8fe5ac8761d062f841, 0x11e14b2316cf43374688d33c36215a01261c62290c87a4bb63266d1d090e6c786c1b13e215123d62f4d290884188185e8ab4514495c88af8b10e01048b55758a616d16d00016b6cf13733c3728f92b411e14b88d61c62236290c87a66d1d090e, 0x3540157f84682e82263a754547c0dd2152d42d224351b44e25526a15d76957c5a70f60d70ff63e0a60002b37573a73a847216d00075c34e16b0001378f92b46cf43337216b11e14b88d74616d1ab7678813828ab8af11e0001378f93722b416b, 0x75c75d7da75b75a4567d735a4994980302b04521a302d4587dc45b07c49505749207d4787fb3750b37572b344675234e0194456e538442e70743337880678e74240143240374c6e942c7256d24104163fe3f66fc00e72443972f0100a671720f, 0x6f14787fb7f82234612264453842e849207d0b337880678e74200b42e74c6e935401547c24344e15d1061055a74714600ec0ff11b13e1471541f06700721b51fa5b22ef54b0c26dd12708c1c649e0dd0003ff31436867a0d70004557d87d9459, 0x6de0dd6f43f63156ff3f96dd67a0c222a0f554b2a00e421856b0dd0007d87d975c75a4564577da7d74554590197572b344675234e35a4984997dc03045b02d45807c49505737543319f45344b0a643a6d12b04521a34683a70d77b86de6e542c, 0x54b0c20007d87d975c4554594567d775a75d2b337543302d19f45344b0a643a7244166d135a4994980302b04521a345b45807c4950574787fb0b37dc75744675234e0194453846e542e70740337880678e00b6e942c0057f84682e83a70d77b8, 0x1a34587dc45b07c49505749207d4780b375744675234e01944538437880678e7424326e542e7074036e942c0d77b86f16de0c26dd08c3f96ff3f66f40150e44711ba1c64914d62231f04614600110ec00024510647c44e2430e40004590c22f6, 0x1d0004534d64c82bf12700075d7591631805fb11b00008c1c72bc4c80ff0007d845545945b05708b03608c6dd67a0c201d6de0f60007d84597d975c45575a7d73757fb0dd2e72b343302d19f45344b0a643a7244166d135a4994980302b0452, 0x114601f001d08b3f96ff3f637b4d61631a51bc1805ea5d91b501d00045575c7d945975a75d35a49949803002d4532b04527dc11b4d64c83152105fb08b0007d84554596d103045245b4580574921ba4910ff11b12708b0366dd67a0c201d6de, 0x45b07c3153146f48a801508b00045545675d0d222703636a50103600075a7d726c26a4614650110110004594557d875c7d975a7d775d45775944635a4987dc02d4584990307fb45b07c49519f4532b00f67246d14521a305744b432221280461, 0x302b04521a34587dc45b07c49505749207d4780b375744675234e01944538437880678e7424326e542e7074036e942c0050ec47224510644e01d47c11c3e90110368350ef46122349108b67a6683bb01100075c7d94597d845535a499498030, 0x75d4560160160007d94597d845575c35a49949803045b02d4587dc47e46607c19f49545344b0572b04924524861a316d0110f41074914711ba0110007d84597d975c4553757fb0dd2e72b343302d19f45344b0a643a7244166d135a499498, 0x64a0110006a358d10b03000075e7e67de7e77dc7647ea7f27f14522b02af7e376c07e49281648886b3153146f48a83aa82669802d0000197572b34467524456e537538442e70743337880678e74240143240343943a7254104166fc72f46c01d, 0x78e7424326e542e6e942c00575e7e316b7de7e67dc76c7e78057640117ea86b7f207e7f147549248b45244a2228162af2b00f04894884684804532232e83a37e446486301644f10015d10612345c4741f10ff01d6d102d58d03000710812a3d6, 0x34a0b348547310444d24547d2240ca0ca00043326b27960e0ca00043339239e6940b30002b37572ff30048f0a60003fe3dd3ba69c08b00075c31207d0004590ca07c0007627f67dc4537652ab01102d0007572b3446752445375384433378806, 0x7664511a24540b476c75e74b7dd1a17df0804947e14840594864777f544c4336d10ca6de6245310072bd46848f0f42262be47d58601814e44d0ca00075d4560180180007dc7624540b476476676c75e74b7df0804940597e14864777f544c7dd, 0x76276474b75e7dd7664511a17df7f576c0801a24540b44940597e14860a67572b307c0194467524456e537538442e70743337880678e7424014324036e942c0050ca43943a7256d24104163f66fc72f00e0107171691670100006dd7dc762764, 0x14c14e0ca0100007572b34460117657dc7627647dd76076c0cb4b735b4491a17df0804947e10594861a24542ae48478647744d75244537538433d43337880678e7424326e542e42c58614345f1774652404852ff5312bd8a86f410c0ca0007dc, 0x44a7647ea05747048710624544f0100007572b344675244537538443337880678e7424326e542e6e90057dc76275e74b7647dd76607c76c4511a21a144c4547df0b47f50804947e10594860a60107b83fe6d243a6d16245310072bd48f0f4586, 0x47764e4943132ae7e105945147e4844861b57d60a60d269c3dd47d85846e48e2241ba4624740f210745f0d20007af3b03bb65b48e2d00d20000063734227b807d3ff08b01001000001076575e7e30117fb7de7e647849576c2ab7ec7f17e77e4, 0x196e538442e7076e943305d0ca5313f62b12b52be48f6572bd4166de7244390dd00000a89b7a379f7a27427552b37576dd7af3ff0d26de4397244163f96ff0d20003f63737552034220057667e876c7e67df7e37f60067630807f576544c454, 0x2ae48405935b7572b344675244537538433d43337880678e7424326e542e6e93930dd6d167343a36a6d20dd0000117657dd76076c7dc76276408049478676344c1077e14542ae4841047572b34467524453753780053b02d97f50594860a60cb, 0x48e0f40ec05d5312be5860ca14e0dd0007657dc2ae7627642b37dd76076c0cb35b75744675244537538433d01943337880678e7424326e542e6e96d167343943a6de6d20332bf5310ec0000117657dd76076c7dc7627640804947e1786763454, 0x4326e542e6e90dd0f00f600049469c66636a0f00000117657dd76076c7dc7627640804947e147e78676344c11d4542ae4511a14847f50594860a62b30cb75744675244537538433d43337880678e7424326e542e6e910b3ba0dd4744731ba392, 0x1847d7572b34467524453753843934860a60cb33d0196e542e6e94330f607d28e6dd5310f76de43934a39e6941000007572b344675244537538443337880678e7420117657dd76076c7dc7627640804947e147e3dd7867634542ae48439333d, 0x37880678e74274c6e942c00501847d3dd1007af3ff3673137b86de8a86664392d93b03bc05d72448e4163f96ff3f62d06f46558782b58475301000000117657dd76076c7dc76276435b4930804774942457f57e17867634542ae48445010444d, 0x6ff3f66f487810c45f0f246224d28122528752648e47d2673df3bc5e811b0000117657dd7607dc76276c76435b4930804774942454507e17867634542ae48410444d7572b34467524453753843937f54860a647e0cb33d0196e542e707403433, 0x6e90f010b05d3ba6dd3b86b70ca3f636a6ff32832e67939b69434a34b7330ca0007dd7657607dc76276c7867634542ae4511a14777642b30cb35b75744675244537538433d0196e542e7074036e942c4337af3ff3137b86de8a84397244163f9, 0x34a10c69445f85a39e4850f24625a276f0e364a05d0007572b344675244537538443337880678e7420117657dd76076c7dc76276435b4491a17df0804947e147e3dd1a244c1074542ae48439372441641505933d0194326e542e70740300b74c, 0x205970200007572b344675244537538443337880678e7420117657dd76076c7dc76276435b4491a17df0804947e147e3dd1a244c1074542ae4843937f50594860a60cb33d01943200b6e542e6e942c0ca07d28e6dd53108e62405d6de8a86f4, 0x7df0804947e147e3dd1a244c1074542ae4843937244164157f50594860a64770cb33d6e542e70740143240374c6e942c05d3ff3673133f97b87ba8a86666ff6fc10b3b83bc3f67be6b748e5866f47bd3272252d013010c67946253c45f35d15c, 0x7424326e542e74c6e942c1b90f607d28e6dd5310f76de8a843934a6d169408e6d26f439a87810c02045f05d0f24fe46217628152602000075c19605d0007572b344675244537538443337880678e7420117657dd76076c7dc76276435b4491a1, 0x4547f50a62ae4515311ba2be48e0f00008424390b30ca0000117657dc7627647dd35b4937f576076c0804774942457e14864501077867634542ae48410444d10048511b7572b34467524453753843934511a10a647e0cb33d01943337880678e, 0x84e7f50804947867e105976347e4864744543dd0f00a62ae69c4514843fe1a11ba47348e3920ec0ec0000117657dc7627642b37dd76076c0cb35b75744675244537538433d43337880678e74243284d1653dd49478669c05976308e493486474, 0x2ae45176e7df0807f54947e105947e4844867d60100d285947d0204730ca6de3ff0dd0fd28e0ec0100004465312ff30048f0ec0000dd0ec0dd0000117657dc7627647dd76076c7572b344675244537538433d43337880678e7424326e542e6e9, 0x8c0d23f952a6ff3f60dd0002bb7af0d200076c8240c373372f2d50a55460ca00021e2ba3fe52a02000000a7577552b342789b7a337344537879f7a27426e542c38442e1b06e970702820302d7647667e807c76c7e67e300676376544c4540b4, 0x45c01d6d17244154167251f94fa0ca6dd3ff3f98a86ff3f66f48262826120f600075f1970f00007e67e87647dc7657e30112b37578412084522b06917f802076c02d44a48f82847548e7fd22346484b45c01d6d17244154167251f94fa0ca6dd, 0x7e84526917f87657e376c2b076402d44a12284944f0f682807e11f4804784954618162232454870f70007e67e876402d1743734456e97dc7657e30112b37578412084522b06917f802076c7fe44a0f07074754927ee81610348086322046484b, 0x7e30117fe0b202d69176c7f82e60dd8490f70f648081649207e47849522047a47b01a0dd00075d45601a01a0007e67e876402d2b37578412083734457076e90dd8497dc7657e376c45269144a8288690f610644f0f60007dc7e62b3757841208, 0xa7577552b34273734456e589b7a302837842c38479f42e7a21b07420108411e72080dd76275e74b76476576676e76c45144978684f2ae08084d4934767f405948021f8544630100002b37578412083734224456e97077e67dc7e8765764452, 0x4542ae4511a144c6243ff0f75312bd48f76f0f446245f0d516215c4b70f700075f7e676276407c75e76576676c7867634542ae4511a144c6243ff2ff48f76f0f446245f0e91291624b70f700089b3734227827437db0f60004104167290dd000, 0x64e4947e148444c4864777f56243ff5312ff48f76f0f43004627556ed1291090e977161e45f46501844d50813911f2291642db7ef1ad1e41ea6497561cd55e10b00074142740274274674343210000075f7e676276407c75e76576676c786763, 0x35743116059a11c00076844644d4b724015c46511b0007e675e7657627647f449376676c08064e4947e14867f510b0072bd6f948f2be10b00075f76880171a3f472040e71d1007e676276407c75e76576676c7f44930807867634542ae4511a1, 0x4947e14867f52bd48f2be6ed10b78676345444c11c6d96d66ea42211c00071a8013f47203f13ff6cf40e71d40a6d37e631d76276407c6e50b475e7652ae76676c7f44930804947e14844867f56242bd48f76f0f42be4626ed6d911b429139910, 0x76407c75e7657f449376676c08064e4947e17867634542ae48444c4864777f56243ff2bd48f76f2be4626f96ed11b03710246501850811c40240383f3756d373e2703f14085036dd6e00c011c0003ff7e675e7657627647f449376676c08064e, 0x7e676276407c75e76576676c7f44930807867634542ae4511a164e4947e148444c4864777f56243ff10b11c5312ff48f76f0f43004627556ed11b0e961e1024a845f22916449e7ef1e410b00010b76880171a3f472040e71d10077d7db7e6762, 0x76c75e7f449308049403a2b76e576564e7e17867634542ae48445177177288919b1761b85eb28e17d6ea11644520b6e97173ab6c311c77d36b2003713e26bf03a00074111c42742b74611c00074174042c11c00075f80171a3f472040e71d100, 0x6f903707c76564e7e17867634542ae48417776848644c7f548f76f46211b10246501850823b1044742093002b12b58064511a149e1c13d38945ad4cd35c0395b841503a37378e74142774272442243a6d203a0005ad7e676276407c4cd039766, 0xf42be4626f96ed0d503711b10246501850803a11c77d78e26027025e13b14115257f0370006f903775e7414272627427464320066d96d242e14e43a27357558673615228e3736e944511c00075f7e675e7627647f449376676c0804774946ed, 0x2291647ef1e41cb0d51ad62b36b38838c5d703a0001ea1ec7407431ef0d500061e4a822916449e7ef1e403a0007e675e76276476676c7f44930807864777f576564e4947e14860f717710b80676807c6e57634542ae48444c6243ff2bd48f76f, 0xd542382510070f70c3f00370007414277427464327431004037181000006e542e6e97074033f670f0d50003ff7e675e76576276476676c7f44930807867634542ae62453161e7714771777686e564e4947e14844512db03a129109465018508, 0x84178645144920808084d84f86d47648005921f85446303a0006e57e675e76576276476676c7f44930807867634542ae44c64e4947e14864777f56243ff07c0f717710b0375312ff48f76f3004627556ed0e903a74142774274643274342c42e, 0x4727e10594860cc0007406d678e6618067081090007e376576176d7dc7f67647552b33737570f67406ce78e7b88063ff8017085e27b103703a0b42ae45176e8417df2037f50804720f77e10594861000007e376576176d7dc7f67644547631a2, 0x7e67617657572084522b089b7325394151dd8107245bc5bd43f82c1d34ee1000007256d24103fc7290f70007552b33737577e37f67657647dc76d7611000cc74010978e7b88063ff8017085e27b103703a0b42ae45176e8417df2037f50800f7, 0x1074078e8067081097b83ff6cf37375544570b40a71a3f16d39107572b34278015e27b10f74310dd0cc76c7667646e50cf40e40809840f7627e676176589b7fb7f184a4521e76912b07f88672ca5418472e483b10010000000a76c766764762, 0x45344b16d1b57f27fb0f44956a62cd3060571a605a3b110867a58f85c0ea2f165987c10800000a7647f243f54084730683b5384910640a53e866511b00076c7667647627e67617656912b07f810b10b00076c7667640cf2cd30654110b00000a, 0x7085e27b181e6cf44570b40a71a3f16d36e59100cf40e40809840f76189b0f743173241572972410010b4527ff7f17f07f282811b1084902cb0dd00000a76c7667646e53737554459100cf3f17b83ff7627e676176516b00584184a2038027f1, 0x69145284c7f17f01a42048027f246b4910571ba47139536a6720f600074074342a0dd0003737550100dd4220f607f0100007577552b34273730dd43443a73b0dd0003737552b37574270dd0100cc76c7667647627e61097b83ff74078e806801, 0x2058006914617e422345c46476884b16146666344f86923e10000076c7667647627e676176534833a43542384c7ff7f17f01a42048027f282845344b4780f422622346046116283444e46824347c3dc3e66bd1000007667647627e67617657f8, 0x6fc66174607f42479979b79d79e0dd7064057b27b16e876c76676176476576233a7e63150f61007fb7f184a45244a2058006918704677e486710345c0ee76846422010000076c7667647627e676176507f75744675837310084a45244a7fe7fd, 0x2ae45476384178608086049347684e1ca23f3d31827f40594804711b71040ed5ea4501090c00001751737581090007dc1a276e1f88414fc1e510800000a01075744675837342343572641441189b7a32b36d305879f7a2806790792794796797, 0x1e71000004590a80a800000a01075744675837342343572641441189b7a32b36d305879f7a28067907927947967976fc66174607f42479979b79d79e0dd7064057b27b16e87220051007e37f60b10c07657647dc76d76135008e10845144984f, 0x84a45244a2058006918704677e486710345c76884b22046410000075f32f0b40007e37f60b17657647dc76d76108e0a81004540b42ae45176e7df7f50804947e105948610848f2e92d85440b10002bf2ea5281080007617dc7631a21de8414f2, 0x1a48027f245344b4784950f422305746110b20446083446805800039438568c10b00076c1007667647627e67617658006917e41a48417fe7fd20546145c2237684644780ee16107e66347e44f4928690160ee0007667647627e67617657fb7f1, 0xa3737570104467584232b342489b7a343507f6d372605841441179f8067227a27904367467927947967977996fc79b66179d79e0dd7066e84053fd7b26fe7b10c07320b176c76676176476576233a7e63150b40f61000ee45284c7ff7f1, 0xc07903ff7926cf7940f643679672f7974126fc1003fb7b16e77b24304057060580006fe7304091000003737577414334277432b37584327554384117260f60004337b87ba6de4367220b14124047bb7bd6fd7be0c00006dd72281c7af3f90b1, 0x1271390007ac6741270008b40450450008aa11f11f0007661c86244dd11f0008b007d07d0001ab4517678b186438248911d0008ac0370370006cd0c611c00074174405811b00000a7570104467582b342489b3734230587827db009746743806, 0x72563d3f68ee1370006ed8250d511e0006cf13743333c8f980611e75737302c78e4246dd88d74611b6e57557c943242342e2b311c6e93fe6e043a6d103711d1397678d385e2bd4680370003fe07d7c984188185e11f8ab0458ad8af46f8b2365, 0x8b185e3cf1662c281958507d08b90447d14e01844d1390007ac08b08b00000f7466e542e2b44327677e08c18b28b98b56af5780373726d143f6f66e78c38fd3454d21373fe6d26ed43a1370006e76e542e6f64328256ea11e6f270743a4016d2, 0x4b724014345f46517715c00043300f74690f42e7677e08c18b281933c1201396e913e6f87bb7bc3f471943f7243fb7be7c04961546fa0b31390008ac0b30b30007c472f15400042342670c13e0004325788b98b56af47e7677e08c18b27d68de, 0x76785e3cf2c27e08d333c0370126e542c42e1372bd15c46848f7502be8251391390006e543300f7464328b97678de8b57e08b185e3cf8c15786af47e8b21662c28195858d333c03701286e2bd46848f2be6ed1398fc6ea8c311c90414e14c44d, 0x6e98c31486d14376ec6e73fe6d26f344213900043300f7464328b97678de8b57e08b185e3cf8c15786af47e8b21662c28195858d333c01286e2bd46848f2be9046f314e14c15c44d4b924014845f4651771480006cd87815c00000f8f6433746, 0x7c96de1650001f678b7381640001613a06711630008b013d34b1610006ff6fc41016000003715a0128d11486fa7363d490114c0008c06f48d143c4446e014800043300f7464328b98b503713942412642677600c4024017037130dc42b750, 0x48f48e16001491382147444d4b775136a2ff16353c1641674448c043a02c72513b1523fc3fd1697330941733d14a703f4bb16f4a41370006cd03f03f0008ac85f1730008aa0940940003fc4106fe16900015a0129077254341656fa3d4901167]
private def sub_c_0_4 : List Nat := [0x2b414b8fa88e8a256a16a14c0006d76eb6d66ea4241390007677e08c18b285e3cf2c25788b98b56af47e8198b18de8d333c43303715a01200f7468f64322b41397c98f78ff8f88fc82542b42c00c90f4018c36e61376ea11e11c14c2bf3f68e6, 0x2c6e64241671758c314c71a80140271d40e8a48ea3f573f1481670006f56d31741750007b84406e57036f043d6de4366eb0dc1740008ff42c6e642402c33c42e90f6f58c314c71a71d8a44063f540e6d26ed70742916700078b8d215a012372, 0x7074291a300080140271d8a471a40e4336e57038ff4267767733ff3f47076d84473f06f319f0003ff6d68014334026d871d3f48a419700015a0122160df56a19600043374278b7db73b7848bc18000043374233c0377c98f78ff1396ce6d842c, 0x3722b414b6fb8e48fa8a262f1cb2651a300013718002c8b98b516743374233c8c31a314c71a1973f114c00033c4331377428b98b58c319616778b6af57803737202c0d38178d214c16171a8011974023fe71d4066d26423f872619f00c42e8fb, 0x6e16f46d24244444476ed73f70742916700080140271d14c3f43f57c900314c0004336d16dc19f42e43f6f614c0004330378b98b513774216718002c81714c1a38011a57203f46d16dc19f42e43f6f613700071a80140e40271d1a500078b8d2, 0x1c71c70003c13c66bb1c70006d143f6f66e73fe43a6d21bc00033c43303701237278b00f18002c8171a371a80172040271d40614c1671973f407d1960d33c86f71108681a61461b00008ac69b1a60001804337c98f78ff1396d842c8ea3f56e6, 0x8648816cc8ab8ad8b28b68b74498b18b53d28af8ae8a946d4663052428a61a110414e15e65e4718bb87b20a5bf15e0008aa1a11a100076676c7e37e17657dd4947dc35b0801234937df4637f41a14512ad21f4801a10002b92be46d1cd0008ac, 0x8508b38644888b633c43303715a0123721b088d7468f67764328f82b46e542c42e90f70771813e8251208fb7bc1bc3f471943f7367243fb7be7c04961546fa1c71cd15e2891273d45661a134564121715e0007ac5f51a100042e70784185e451, 0x1821820008b41d31de00076476676c8783025501d30006cd03a03a0004456e93fe07d11c7c94321bc1a186e2615081d00006ed0d51cd00037370c1a36f81a30008061a378e1b00001378818a984185e4495816cc8ab8ae4518ad8b18b28b53d2, 0x8b26cc8648b68b78b85818b53d285048815a0122be8e646d4dd5082fa1de8eb1f623825e2617174cd5ad56a1f381a7f32b71471691fa20920f20900013d32820f0008ac5992090007ac6031fa0008ac1f31f300028a8fc8c31828b51f60008b0, 0x41578a21043a4167322100006d87af6ed11e74621077d7db78983d78821000074677d77e7806cf7876dc3fe6dd6d87857832100007af7b120f0008177748818ab8ad8b384185e4518b142e1b088d42375075103a1cd8e916011c2b48a98ae449, 0x2157257b38ee1f37176fd15c07b2174913001de21846688883121e2422224a92278a625e2610fd14e57b57113f13f0008ac5912270008b452622200013d2a721e0008b455021800013d83c21700013d07b07b0007b47b62150004244336d1439, 0x7b49130021888883121e4a92270fd1de00042e1b088d42303743300c1cd8e916082175111c15a33c84185e5814518648816cc8ab8ad8b28b68a94498ae8b18b53d28501d042c7504328b78b817c8b34888af7b701281777420920f6d121043a, 0x75103a13f00b02c1de11f8e608e6de4dd5084716fa1f62613d456656a0f908e0000e00f96416713450f90008aa08e08e00076676c1ca08e4dd08e00075111c42c7508ad8b38648b24888b14337b715a01220f6d16f22108c02157b31f371715c, 0x44976d7485a27db14e74613f0008b40f90f900076476676c8a86f48783025500f900000c1b088d4231cd11c15a03743333c84185e5814518648816cc8ab8ad8b28b68a94498ae8b18b53d285042e1d042c7506e98b78b88b30123728e9160821, 0x15713f03a00043478211c8418818ab8ae8a98ad85e4494518b26cc8b18648b68b78b817c8b53d28b34888af33c43303715a01205875843a6d111f8f76de6f46fa15c07b4913000f921846688883124257b8a615713f1de00087476576184176e, 0x85a6ed7826de0c684244413f5a24501472424c74660ea1d30f900043411c7508418818ab8ae8a98ad85e4494518b26cc8b18648b68b78b817c8b53d28b34888af03715a01203a43a11f6de6f46fa15c07b4913000f921846688883124257b8a6, 0x1761554a50c60004328747657dc0067b88fc8258f742b8ff70742c7504243f66f46d20f943c6dd0f90007b86ea70787476576184176e45184f7dc76276476d76c7860804937f448005921f46348884e2ae45484d4494626d240d6f474a43c878, 0x7500126de6f40f96fa15c07b4913052180e861e0c64a88391e70f00345c356c1f603a00000a87476576176c0c644584176e45184f7dc76276476d7860804937f448005921f46348884e2ae45484d4494620ea3002fa75846661e24245052613f, 0x4326d21de11c8b78b803a11f86e17150803a00043315e1a540300c1a31b06f888d4231cd03742e33c13742c15a84185e5814518648816cc8ab8ad8b28b68a94498ae8b18b53d28501d008e4326d24347821de81777403a75182116043f22e11c, 0x40e08e00015e1a51b088d4324034336f813703742e00c1a34231cd08e6d203a6d143f43a75103a00013715e1a51b088d42c42e00c4334031a34231cd15a03733c84185e5814518648816cc8ab8ad8b28b68a94498ae8b18b53d28501d06f808e, 0x13f0006e585e6d14376e770e0f920e09a1da4ed0f90008aa09a09a00045909a09a0008aa0d00f90004590d00d00006e57034241260dc08e79c08e0007da77d75377170d08e78c79f78d7a278f7a47927a57937a77967a879879a08e00071d71f, 0x1a51b003a74603a00043315e1a51b06f888d1378818ab8a98ad8ae84185e4494518b26cc8b18648b68b78b858103715a40303a13e6e57038ff08e71342442b7500dc6e90f91c886e3f470e43772441313f6f315c50b4e125d03a0003f63fc6ff, 0x87e7355dd15700015a0122160df4a61550006d14446dc74600f6d63f872972742173213743f41c6e77071554376ed13700041741672d1550006e56f343741441e0f913700075875177177244777474e0f900071a40e3f18406d308e00043315e, 0x7574278017094041d000089b7a31a30007406d61b008e80172040417c00003a03774600f1b06d671a8017c908e72040f3f471d6d16dc40c3f007d13772616115770b70843815e00078b56615a0123d47c93721408d214219602515581501b6ad, 0x7574277583734051de10043579e72679d41179779979b1000007574274331a31d079f1d37434044051f66e700b8067908137947957402b37550c03ff6cf0f67976fd4123fb6fc10010000043042f7171f600042a4227061de00000a7a21d3000, 0x10b00079e00e22a00079700e00e0000c02272290006fe7b220920f3fb2270006fd72f4082090007af6613f96fc1d300075737378e4457417447554244236d37464354380c06cf3ff1a30001a31d079f1d300b806790813794795433740855743, 0x1fe2b628e0001ac87428100020f89e4338c58c68c764b8c88ca8a310b4728cd2318ce27300084423123100085574674381d7b139536967223100084410b10b00010b42110b00076575e7e67e87647e376c84a7f17f24950578418020b410b, 0x5842d50005e47fd2d40000cd4475e38982ad4002b170e2cd2d00000c72fb3032bb2cd0002b654f2bb0007e37657612b60001fe0c70c70004550c70c700040540042842270e2b10001ac5ca2b02ad0001fe0cd0cd0004550cd0cd0005e43372a7, 0x4221007054306e83fe00b79081379479570640079979b79d22a7556fe1d36cf4387264146fc7b220f3f642f7186fd27384159e28110a28e6d464b2a78a32d08434666d548b2d48632d923e2e422a0002b644f2e400089e12a1502d52d9000844, 0x5ca1ac1a43280007b220f6fe3fb3136fd84159e2e00981d73143150005e44eb3140002ef3ff4338c58c68c764b8c88ca8a38038cd8ce3123943954723130008446723120005ca81e2ef0007407438db7418557467574277580098061a3373, 0x33d86c3150007b220f89e7437408db85574674137284864f33d59e10a64b8a35e38a53488163d648033d00084469a3480007b220f6fe74170542f3728488c63132738c76fd64b0988c88c933782832f2cb65333d0005e453d3370001ac7fb32f, 0x7064007587556fe1d36cf4387264146fc0c88db3157b220f89e2298994360098061a300b0983148c859e8c93288ca8a38288c57e527332f8c78cd7328ce1df2314714720143944913122bf2fe34565d3468d44cd3d44ca80c2c32cb6b664164d, 0x7264146fc7b220f6e80098061a311b0c88db89e22a3158eb34a8c859e8c93288ca8a38c57e532f8c78cd8ce2314714720143944913122bf2fe8d44ca22a00060164b1d78c72e08c634a00074174385574611b1007574277403734227054306e8, 0x42143345190985e7e08b58413cf2c68c15782c28b248610848f2d80b50b50008aa0b50b50007660b52e95440b50008aa0b534b0008aa0a83150006cd8aa0b60b60007418557461007407433734227574277054307064007587556fe1d36cf438, 0x2c22d848f2e92bd5283150008b18e67432be9025282d80008985e32fc64b32f8c90ed0008e60b50b500031534b4214330b58b18b58b99098418818ab1088ad8ae8af4bb1ca8b24f24711f40ed0b50007ac8b40ed0ed00013d86010800031534b, 0x7407412d30ed8b50b63158e60b58b99090c07328814518c28ab1082ed8ad1ca5278b246a2dc2ea46d2dc0003ff8e63158b58b99098418814514498a98ab6cc1088648ad8ae1c88b28b88b68b73150008e634b3ff4338b145185e7e08413cf8d3, 0x35a0ed00084467d35a0006b60b605e8e68814ca8b91eb0b72d33540008b44fc2d30002d30ed05e8b58818b90ed0006b605e10805e0000021166e479e81779d7900f681379479579779979b34e0001fe08c08c0003728554387263fd436746743, 0xc022723100074102c85574610037375742775843572641102f7404227054307064007554146fc7b220f00980600b1a36e83fe72234e6fe1d311b3728486b60ed5b53548db0c889e4ca05f8a18cd8c58c619a8ce8d48c723131264b47138f20d, 0x37241141404174100b11b0092314248064ca8557437906b67468131007947057954307976e86fe6fc1d333d2310003734457554144117570c887b44674100b00942482d8068557437227901a374681308c1007947057954307976e86fc33d0ed, 0x7320ed31e8c264f15b0740726c86cc2c60ed00045507207200082d82a87b25d37280e8484ca5306568eb0a38794f14a45eb1eb88613118255a5978de15b15b0008aa0a30a300013d31e31e0007b88a86f044833d0007573734457550c887b446, 0x80f8990b63158e60b50c06fd73231e8c256e52715b2c38b55c21ca0ed0008b029515b00000b82d87b3728487418557461007b220f7407433734227574277054307064006fe1d37580098061a36e83fd75511b2310b63158df8e60b50c033d6fd, 0x1ce8b98d38b515b8b152854401215a0a349d2f18862310002ea2e946e15b00000900b7407433734228557467417574271007054307064006fe1d36cf7587558061a36e84387264146fc7b220f2dc8484360ed11b3725b58eb5ba80c80a21280e, 0x8e68df7438557460b66cf4387414277408b97675788d38de8b585e7e08b16af2d83cf8c181948e47e2c28b201448f1664742e93a61045282950122b74b22dc45f1ef1fd2d32d80000f21435602dc0008ac6872950000b68eb1d11084d38811ef, 0x6cf4384367268994146fc7b220f22922a0b68df8e60b50ed6fd73231e8c22312d884188185e8a98ab6cc05e1084514498ad8ae8af4bb6568b18648b28b53d28b61ca1828b74718b82411041f45008508a64f226827d0a35ea5070740ed0008c2, 0x8a0000f68ab7e08ad4517678b28b386422948822a00074143374388d2ea2e546d2290008818c18b98d38b28b58ad9032c20f600088d0ed0f60ed00085574674374074175737300b11b0091004274228067057587551a34306e87064006fe1d3, 0x28e6d464b2a71068a35e38c73952e48438a58982d88168ce10346648024186322065d2692e52e90008cb5f62e50008c559e64b4708c72d82dc0008c610a8a38a58ce3282a72318db3fe3903642412d80008cb6752410001ac3112310006cd08a, 0x8cc8cd8ce1e047139510631231165d33a47c28726d33d2dc0008445f333d0003fe3dc3b907e33a00084407e07e00076575e7e333a7e676c69a69d7e807e76407e0005e444e3110002b644b2ea00088d7414338557432dc3fe8db84159e28110a, 0x42775138400000a7436ea4227067550dd7727743780003648e936b0008557467434004052b16e80dd4307153640004354386ea35d0006fc6fe41b35b0004224286ec35400088d7414337438db8552dc2e98c67e58c72ea64b8c88c98a3828014, 0x35d0000027414336cf74335d70740736b38c3924046e471542243070635d00043d42a0027414331de70638c42840470e38f4073920007197074304387066ea44538f0008557467437446cf37838443838c0001f6384751428384000706710430, 0x39a42f6e785588d6d33b035d6e56df4373b80006d36f64403b00007af6cf0ed81720f74385588d74111635470674f4004054277b270e70577770343f35b6df35d38c72636b41939a0006d37264116fc35b3fa41441c7196ed3f638c00035d43d, 0x2fd3638310e14c85306395a80400400008445903e600075f19c19c0005e444a3df0007af43365d36a8cd8d78a38c98a564b8165e38c74808c63e028e3486b68a13bc3c625d3d30005e450c3c60005e44e23bc0007414337af6cf0ed8171160dd, 0xed8172dc1167430dd88d35470640539a42f3b83f67190cd8db3d30408cd10a8ce8c531239504000042f6e77af4338d78a38c98a560164b3df8165e38c72ad4808c63e028e2e03486b63f38a13be3bc48e25d20c1ed19c2d43c66e53e62d515a, 0x1ed3b82dc33a15047c3112431ed0008cb5872dc00034665d7414337af6cf0ed81774388d3fe2bf8d41163540dd70639a4053f642f7190cd1ed8888314a91ed0005e45341ed0000402a78c859e8c93288ca0144724718160400007414337af6cf, 0x7438db7af8558c58c63958c78da2ea64b48d1068c832f8d73118288cc8cd4912448ce22331265d36a33d3b826d33a47c24400004088d7414337438db7af8552a78c859e8c93288ca8a38288c57e58c72ea4728cc8cd4918163942260f4312346, 0x3e80000cd6e759e64b5e310a8a38a58164808ce8988c728e7af46630333a3c605f3483db61b25d88289d8912b43d32a35b51b464f33a0005ca2a32a30005ea56c11a3d30003c63bc25d3c60004bb1ca8eb5d35d641933a0001ed04088d741433, 0x2d512b17b0008cb4643600007414337437af6cf0ed8172442e91160dd88d35470640539a42f3b83f67198a440059e64b2ad6d404028e47b10a8a32811ed8db34565d34636033a23e2e41061503e82d548e2d433a0003e864b8c73e80001fe849, 0x2460003f36b65575cc0fe45700071a37370e6ea3a56c411a1b45cc8eb55f5d82b745000077544f70344f00020f7b23b03f67194407268ef41c6fc44f00010a8a38a58ce84359e64b2ad2e028188d7414337438db1061503e847448e17b2d4360, 0x59e28110a28e2e96d464b8a347b1163543b85e38438a50dd70689839a4004058a43f642f7190cd33a17b2e401628646647036084b44f4506b68a18e44573bc3c61b417145845c04000000a45c45c0001761b861f45c00000424645800075d246, 0x17f33a35586c3b80008ac6a83550008ac69f33a0008b03552440007414337af6cf0ed81720f74385588d1163543b80dd70639a4004053f642f7b27196e744f6ea4376df8e04196fe6fc4131ed0007414337af6cf0ed81774385588d0401ed244, 0x44f4380122b96e546643f2424648a61592b90008ac5894640008b452b44f00074143374343042f42842774f3c60007414337af6cf8551ed3fe6d316108a7c90ed81788d6e73b06f66e57034377738c42447483b83b00003ff8418818ab05e108, 0x3b026e46246a45f14f1624b20400008b908a3fe1ef1c446746a0008b44d74670008ac4624620008b45023b00000407414337af6cf8551ed3fe6d316108a34b84188185e8a98ab6cc4514498ad8ae8af8b18648b28b38b54883d23b03c62296ef, 0x8b27684628de8b564546b4652b900034b43314f1624b246b00008a3fe3b01088812c68c157847e8b27d62b90007af74143374385588d04034b1ed3fe08a2b98b97675788d38de8b585e7e08b16af3cf5858c147e2c28b29037d616652801215a, 0x1de46e0007c934b15a01228a28907d0fd10846a5858818c126e8b97675788b24628ae8de8b546785e47e46b8b11ef45f16646a0003b01088812c68c157847e8b27d646a0007c900f34b15a01231508a04028a1082b95858818c126926e8b946a, 0x8d33cf2bd11322546211300085e7e03cf5852c222548f2250003728093456544983af8b248647e4668ad2bd8a98b92c24808b590303d8b15444990006cd7e149800029474929400016429444329400070d7bb49000080108e404720475000774, 0x41a2944994c76224d70f66323336fb4e20f60007ac6a94e20004d41084bb8eb8fe5ac4d70003ff6b61086cc05c4d400086e03703a15e17c00f1130f68ab7e01083cf7674bb1c85de0454c700086e34b03a0123725af3c94bb1084d449c88185e, 0x41b72f70543e42774f4c70006fe70e00d7c92276fc70c4132270000b16cf7c93ff0b100074346e70e7024280dd70649900015e03703a17c00f74346a0ed8172b936446e4752b41207c934b3727bb4901f65697024270dd6e76f371786e43e356, 0x84459d50c0008446b550200082a4bb1db4dc4fc0000c781777477570384159e2e064b1ff5e32ad3058982bb2ec8222fb5be4eb0001fe0cf0cf0005ca0b44d700000a7b86d66cf17472674a43242b7431167db77278207f07f0004330b1421, 0xdd7432b13646fe8556617b26cf20f2093fb4217c96de43e40874f4277051753f671807f0b58db4d70c78240cf27359e28110a6d464b8a35e32ad8a58988164802cd48b4eb2d430582a87a4bb1db8e34fc2bb8e250250c0892ec06a0e15434eb, 0x2414c700043378222e7db7430b18172277742091de20900043378222e7db7432b13646fe1d38550b18177747750dd7034c76fc7b24eb20952620f3fb2090008e94330b11747c96de6d34083f671171242752600081777477570378222e7db433, 0x8446885340005ca18a52b00000452652600084452652600067268c32d5260001fe0c30c30003ff4338557433158db2314c78c78da64b46d8c88ca8c58a38038cd8ce3123943954724eb0002318db3fe8c632810a2a78a38a58ce2d8470395369, 0x3250008c68c764b8c88a38cd8ce8cc8c932f8ca7e58c50c33ff43347247139401452631249132752b65d4d27810332f822353452d5fe29037288824852b00000424824800000a32d35c5ac87663162f2482480001ac2902900005e452d52d000, 0x8438a58982d88164704664801031068632e422024c2692e524c00070c4384374134276eb3ff70271a4338c58c67e58c78da2ea64b8c88a38d98cd8ce52b3951075263123253273464d278152d5340e80fe29063f52b0008cb58f52d0005ca325, 0x1228b46848f10253d4b214f1020008b484653d00052b65d52d53d80d52b0008ac67e53d0008ac67752d0003b026e2d852b88452b0008ac5ff52b0008ac5f82d80003fe6d370c4388e94408db23152b84159e28110a28e6d464b2a78a35e38c7, 0x24c0008a348e3be3483db3c165265c2b415b00070c4374337020dd7432b142774f42f6eb3ff3648553fe6d34388e94eb24c34b24408a1613b88b97675788d38de8b585e7e08b16af3cf5858c181947e2c28b27d616652b28a4671ef45f15b528, 0x7f93253270224ad24a3b800000424a24a00085224a25e5fa24a0008cb68f4b200059e64b5e310a8a38a581648028184143301215a2d54ff0e116e2364d15c71af6b65e83b800010a8a359e64b3486fb4575028391db24c0224d02930005ca293, 0x3953a58632e42412690162863f646636071930384b4197260c344015b2fd2f82933db06a3b805f6c45023e21b419c6c15b280d15b0008446a750200043322e7db8557260c310a8a38a58ce59e64b5e38982812fd2f83b85276390e18092d54b2, 0x15b3e847048e2d486323e2e412a1502d510200078222e7db43381749936470e4276eb0b170c4372091026df3157438db31359e64b5e310a8a38a58164808ce8988432ad2a76d428e2818412ef4137020dd2b174f42f3ff70d71a855103369106, 0xf0ed8177437077124404284277030dc7730dd43d6e870631540020f2095e241910270115b00070e4276eb3ff78222e7db4338174993642097430b170c4371026df3158db2ef31384159e28110a28e6d464b2a78a35e32ad8438a5816480, 0x8d37677e085e3cf2c29037414338b134b52815a0123728de8c15786af47e8b21667d68195856cf0ed74385588d6d33b016126e23446246b45f1ef4674bb6b65af3451173a03d447329439e11700015a01266752d11744456b29486c23d3e2117, 0x2b90128812c68c18198b97675788d31178b28de8b547e8ad7d68b12c21669032931590e744d3a528747d3ba1193b81170007ac6a03b800076785e03a03715e17c00f74315a0124622d846b16f23745f5b11ef3a50007ac58a2930007af8b98b5, 0x27811700003716115e03a17c00f74346a2b934b15a0123721178a98ab7e06cc1088ad8ae3cf4514497675814bb8b28b38b18645008b64888b58b73a52293d28b846416c1590e55bc8a61700e50007ac5f93a500003716115e03a17c00f74346a, 0xe58151178b97675788de8b585e7e08b16af3cf8c13b847e2c28b27d61662931595dd11944d29447d2871700e50004442792d817000016115a01284188185e8a98ab6cc4514495818ad8ae33a8b18648b28b58b63d23a58504641595dd8a6748, 0x6cc1084514495818ad8ae1c88b15008b28b826e8b70e500086e0371610128b97675788d38de8b585e7e02bd8b16af3cf5858c181946822547e8b246216646b29345f15917744d76846524015900003716115e03a17c00f74346a2b97c915a012, 0x7e08c18b27d685e3cf2c28de1ef15b6453ba47d17000018c62266615b00015a0123723d456664134567118c5b11b18e16676b615900015e03703a17c00f74346a2b97c934b15a15b4386e544071943043f6e843b0e586e15984188185e8a98ab, 0x2d34cf1c32ec88788524b03f63e5632b737155c6bf1771115801110008b97678de8b57e08b185e3cf8c15786af47e8b21665851645c32d383223666f24b5551777685802790006178185af2780008575af82a8e32250005788b98b56af47e767, 0x2c29031591921113454d21706221cc6325ac87a1110005af3c987a3c062f1700001641596d37263f82b40123721702252782794bb1115af1110001646b61e68eb4bb82e8096178578b97678de8b57e08b185e3cf8c15786af47e8b21665855bc, 0x6ff2d83b83d46673b80006ed3b83413b80007ac67c3b80004284177122d80008aa03e03e00084188185e1708a98ab6cc4514498ad8ae8b18648b28b88b68b727900013d8621700001644752b400f34b3728b97675788d38b585e7e06af3cf47e, 0x1140003454d25af3c987a3c162f3ba0000e572616415e03703a17c00f74346a2b93647c90ed34b15a01237284188127985e8a98ab6cc4d41085e27b34514495818ad8ae4bb8b18645008b28b326e4888b72298b81f45af4cf34582e1e603e7b4, 0x6d37263f81118418813b885e8a98ab6cc4d486e4514498ad8ae8b18648b28b38b64888b72298b81f43ba11480982e1e63db4cf03e08633a7c04444961540e50008b173033a24b6f754d33a00082a4bb1db5cb3db0003725af3c987a1148ec72b, 0x15a0123727c92b936446a0f64040e54993f148c6d322e1613d45661596418813454d46671e60e500003703a15e17c00f7432b93641200ed8174990e57bb0e500015e03a03717c00f0ed8177432b936449946a4752b41207c934b3727bc0e5164, 0x2664718a65af4cf01734503e4501142610a009c50722900045509c09c0004550a00a00003f54006fe1140008ab8a98ad8ae3cf7e04494518b26cc8b18648b68b78b886e1c810811100000f3546e81ed0f600015e03703a17c00f22a0ed817743, 0x7364336f43648e543e66171633a0008ab3cf15e8a98ad8ae7e04494518b26cc8b18648b68b78b81f47675818b53d28508af8b348885103703a17c00f7430e50ed8171160dd0f622a34b15a3726e87062be8e605e4003f54911085001bb1234bb, 0x8a877242f46770546700075778e74142c4277407437464324670006f071642a46400016443d00244373742a7413622944447364333644002b14058e974f43542770e3ba0007c91166e57034367756eb3b800000216444373742a741362294444, 0x73616444373700b81722e83d7417c911642a43d33a3b843e3ba7176e61de7064046db42789738f6ec40781d7077b34646ff4173fc7010020007af3f97b44640008408067b838f40a46446742a70642842270e6ea6eb4070c038f00000a7b8116, 0xf0ed8171167430dd0f61112294226eb2b13780c035d6d30028df8ab3cf8a98ad8ae7e04494518b26cc8b18648b68b78b81f47675818b53d285022a34b15a0123728e605e1085004bb1822665af8043d31e61012705e933a000002362294444, 0xdd31000015e03703a17c00f7430e50ed8171160dd0f622a34b3728a98ab7e06cc8ad8ae3cf4514498b28b18648b68b78b81f42252781112292b14223786eb0c000235d6d372633a8e58c254d6f788788556657231022900015e03703a17c0e5, 0x37236431037833a8c33ba1641591921a034146a87d3638864e26b66fb52b8bf63249d62224b11352d1130000c06de6e643e52d00034582e67952b0007ac59246a00081711600f22a03716135d15978222e3ba0006d34404386e933a0006f36f0, 0x8171160dd0f61132be48e0144748e631522a34b0123723ba1646d315936a6fa19216524b2d362215b6b66fb49d8875dd65f3ba0002298818b97678de8b58c18b28ad2c657847e8b116685e15e03703a17c00f7430e50ed8171160dd0f622a012, 0x78b01237234b1d01558d271e6fb6321101ad49c11300003a03715e17c00f7430ed8170e51160dd0f62298818b98b51133153ba8c36d317535d6de3b843e0e50002298c18b28818b92c657847e8ad7678b58b18d315e03703a17c00f7430e50ed, 0x8d271e6fb8ec3d115e2160df15557502588423627088516e6215b06331ad8183e266d30c72106d6c86233b225761f15e00037278b8d271e6fb8ec00f01288c63282a8188e31101ad8dc49c16e06a6cc6c888186f76764219218757215e0001b0, 0x6d96e843f4313ba4e42f182d8861c255182b15e0004e14e09094e40008b44e44e00006cd8aa0d13ba00075744607c2292290003737550104dd44590917c2290008b44e017c0008aa07c07c00001c28928a7c91b080171a00f78b15a012372140, 0x6e76d96e840c43f4314e185e7e09098413cf8c18de8b54f03618b28b11d51665552931922930008b44f04f00001c278b88681282b2f954f00003a0e585500f6d67c91b080171a78b03715a01228a07d01c11315e2292b370970a3f43f06d16e7, 0x85511315e00f6d61b078b03715a0122f187d3638318863d154f2931578913c202656c11a0e80fe63529300015a0122f136354f8318914dc4a81e43c23c200075729344607c0104dc29300085500f6d67c980171a2b370970a3f409a40e3f06d1, 0x8017093f46d16e70be5840001137c91b080100f15a01214015724b02773b0be5500ba55f49e4a817156000015a01211a55c55f0000e80fe55a56d36389255c00088888263555a0008aa0ba0ba0006e77053f45500008aa0be0be00003a0e5, 0xe585500f6d61b078b15a0123722931133d15608d271e8ec6fb1130007c980171a2292b355070a3ba3f06e856000075780171a2294463f170872040f22900029303a0e585511315e00f6d67c91b080171a5607575844462297083f140f720113, 0x8b03393390007578014084367085840002936b64bb1b080171a00f78b15a0123721408d215701b23d5af16a82b1ad1e47458d85e85dd1c214119018e4a78de8413cf24b1bd07055e73b1304047201570008b019019000019615502529300003a, 0x8198b97671bd8b258785e58903d3a647303d0008ac67b5890008b44e85870006cd0960960004550960960007e97b958600075733202537385500f88c5af33319018e8b58413cf8b16af5783616420647be3ce5446a24123397559104453ce000, 0x5e811058f00003703a0e58551b000f6d615e1131575841d03737572936b64bb80112071a7bc7c915a3720253323ce34558633991004144575570a44643840e0963f08a45507336e83f43ba6d103d43f7e058150050b2b858a0003454bb8818c1, 0x37358a58f2b816a8045af3456665992b34454469106e535711300013d8b03573570005847576b67c980171a75570a4468df40e0963f08a47583f40414385927333d603d6cc5990005905918ab5920008ac6a45910007ac6a559000015a01256a, 0x4468df4455505926e84313ba2545858ab6cc1a63d615700026f2545182540008b451851800058f16a1961b078b3724bb5af3458d266637370b59944515700045508108100015e03a0e58551b071a00f6d603715a0123721134bb6b6293157757, 0x71a91042971d8a440e80100f15a37216a2162544cf54458533482a8b18ab7e02644ed53a8ae3cf7675181da2b22145c12140008b453a53a0007ac5fd3340008b033426f0001b080120f5e271d8a440471a40e7c958f2b815771e75737370870b, 0xf6d67c986e1b080120f5e271d8a44046d144408a6d971a08181515a01237280433991026f4298fb6e843743855059243f3ba01b7570417330864122142548818b98b58b129a5442140008b029a29a0007e06cc5813d63eb6142540008551b0, 0x8ab43f35503a00085578b8842b885202544400f6d67c986e20f5e208a6d981526f4298fb6e843743855059201b7573730412547335858812c68c10864122855788b251951a8ae29a47e7d607027e2c23ea62926f0008ac5fc29a000025037855, 0x7237d27cf7297274211130007411b080120f5e271d8a471a00f78b0240376d66ce6d80d34064056fa73d0e500003715a03a0e585500f1b06d671a8017c915e11308a81508186e6d920f5e271d40e8a44046d115721487f26f7073394314e26f3, 0x6ad01b73587e5dd0e500074100f78b02473a73e0d316115e0007411b080102486e20f5e271d8a471a00f78b03715a0123727ca08a8157cc1137e258f16a15773a6fa3d456677f15700074178b0d93368d24f415700074100f6d94056d1444823, 0x42873d27e00074100f78b02415773a0d90d33368d224b5c91570001b078b15a0123726fa5843d45661408d214219629745118d46987e7ab1570007411b080171a78b02403715a86e20f5e271d8a40e57ca08a8151577cc11315e6fa5841408d2, 0x24b78b1408d228529b3b61328738a213200078b8d21401b080171a00f15a01237271e23d5954bb88685a1528ec5af5dc89510f0df8391918415641be13255e13200015a0125dd3e23d14a76b623d28500072374100f73a7573734127552b3434, 0x66f68b18d0710006d66d93f015700003a7411b080171a00f0240370e51576d67ca7cc13240871d8a43f03f411313200074100f78b02415a01237273a8237237d27cf72742172927e1408d21323d45661421550b673d8c228587e62601b132000, 0x241320fd7411b080171a00f78b0374446fa40858471d81714040e8a43f46d14051570716ce88b1168ea6e38c38b58b918288171e6cc8f406f28507100074178b8d21400240fd1b071a00f28a3f071e6d28f44064f42850717218818c130c767]
private def sub_c_0_5 : List Nat := [0x8ec3d124b8c28f473d4f406d0b61ad66015503a0007411b080129784071d73e40340f72029700074178b00f73a0d98d202472330d0fd1b080171a15a0123728a44063f473d4056d828a07d71e6dc6fb7e28ec66d3d11ad24b4f48f429700003a, 0x8ac6821320008aa0430430008aa89a11300071a80174100f6d67ca7cc0248a43f03f411307100078b00800800003715a01237203a74102478b00f1b071a8011320fd07173a7237c47c32976d612028a2897bc7bf72742172927e8d271e6fb, 0x48d8814888b12be8b52426d98a61044711f51552297092170003728d271e4f46fb8617ab15500000880171a03a03715a01274102400f0f82306d67ca7cc07171d5e240f40831e20f11382372386e3fb7d24a67cf72772921704327e1328d2132, 0x4385506e872643f3ba43122956a0254a621426f2140007c915a0120fd28a07d2f14e454f2290007c913200880103a03715a0125e240f20f72086e08e8550f82304a602504256a28b28a2894804684852c206a85e86f5784988ad8ae8af451449, 0x8d21402300f880b7c903715a01237256a0254a681571e01b23d4bb6c38118d803388785a5dd8ec8f087e10f1924a345108686464422900003a13280121771d8a440471a3f06d94007422300f87c93f46d140e03715a01237370870b437445041, 0x8b58b91828812791086f48e621400013200880171a03a03715a0123727c921771d8a43f04043f46d96d14004447420f82302141408d22290fd28b28a4a671e0426fb4808ec2c23b23d18118ad8ae04988427088525963361f3e204200003a388, 0x47e8b22342178b13cf4a627e8df0f314975046a24404200013d8b035127e0008aa1d61d60008d384188146d85e1708ab6af3af0458b54914711bb26f0004286f46eb8e68df2178c18ab7e08ad8ae5812335002290008b238a29521700020f8c3, 0x86e1d62bd50046b48524045f47d1771b94650f300003a03715a01271a8011320426d600f85574300974640083081740484071d37846e1161136d35e231e0dd20f70642870542f21422927926f86e3151118b97675781d65852c68c18de8b585e, 0x8b28ad5782c647e8b11667d658503a23420f83015a01221722927e8df86e3151d67508274a63b02441498c346a1130008818b97678de8b58c18b28ad5782c647e8b11662c27d685e5850421b074303a2348d381920f88d83085574674115a012, 0x231d685710f8128ec2142174a78841130004a956d8792170008c224b8812c621457806d47e2140007ac6b92140007ac8451d60008aa1381380008aa85b1320000421b085574674174370642870542f88d0370ed81746e8818b97678de8b58c1, 0x421b085574674140474388d40070642870542f8c18b28ad2c28818b98b58b18de5782c647e8d37678190374082945e220f31e22a83015a0123721132b71323767124804381386d37262968a86f41658c32d84147bc8e67c45444967bf7c00b5, 0xf37c916534e35d6d372611349936436f8993f61328ef6fe0b57328c252316e2772d31388e61ef4a645f12e1130007688996d32946fe63d0b585761773257c8c225652313800070e6eb4271320005e20f37c90421b074388d400113378113000, 0x85574640488d74383003a15a1138ab7e01118ad8ae5812335008e66f46e842f4287051130000374082945e220f0421b07418557464040ed81788d7438302b480603a15a0123725858812c68c18b976757847e8b22348de8b585e7d68ad8b1166, 0x4550a40a40008aa6cd0a90a90007b441b1d60008557460ed81774388d0dd43011677477370274e7034004288fb33a3f171944072641f41c6ff1380000421b00378557460ed8177415e220f1130dd1167c91110f31130005e220f0421b0741, 0x1b90000fa24045f47d1771b94650fa0008818b98b58b10370421b07418557464041131380ed81722a88d7438303721167747737027c92b97034000f36e87b342870543f1d65446ff0a90a42147303f14076d32290002d87012140006cd0a40a4, 0x8994071b90001130370421b074185574640413871674370642870543f42f0ed81788d4998818b97678de8b58c18b28ad2c657847e8b11662c27d685e58503a2348d381983015a0120a90a47302144076d38993f16f40f686e2bd4a65004680fa, 0x4997064287051b96ff1d67b30f37c92966ac6eb3787bc7cc4360c04127d37be7d07d10f30000421b085574674140474303711313870642870542f0ed81788d49946e7168818b98b58b122a8303721b954441b1d62147b30f37c96eb6f43780c0, 0x1746fc5448ef09c06407f7267077192444383ef4b711a0fe6689128e407f0008b024424400075c34f2440008171327777031b917435d71920941b8ef70117400072638c41c8e91b90000370421b07418557464041131380ed81774388d71646e, 0x370421b07418557464041131380ed81722a88d7438302b403a15a0123725858812c68c18198b97675788d38b22348de8b585e47e8ad8b17d62c21662290f34003642b136f2b90f63158e62be1324a65003b048e7770fa8c33f691370347336a, 0x5812338b15000f33646f36e849942870542f43f6f42791110fd4d40827b33541d66ff2293f16d36ef11743b07f0002142d80a953a2290000421b088d74383015a03a07f8ab8ad8557468ae2337e05815000377414041131382b98e60f60f3000, 0x6403d25232f485001746600300001245185e7e09098413cf8c18de8b53618b238a8c316611346a3631170008ac6971130001167021207bb0f30000421b00378557460ed81788d7438307412b403a15a37240411313807f8ab7e08ad8ae451767, 0x5004687d62c20fc0fa0030000421b074174307f8557461f67064287050376f371743e29435688d0ed81746e22a8302b403a7c98d16e10036eb1654438c28df1178b18648b554d8b99098858418814495818a98ab6cc8ad8ae8af8b28b336e233, 0x8b97675788d38b223438a8b585e47e2be8ad4a65008b18c37d648e2c20fc0fa3ca47365736a6fb3386680170000421b074174307f8557461f688d83003a15a0127064286e700311186e5858812c68c18197675788d38b223485e47e2bd8ad4a6, 0x46e1f60f30dd7060034286e78e60178ab7e08ad8ae5812335000030000421b088d7418557467430370ed81707f46e0f30dd0032b93781f67064286e73156eb2965694120c03928996ff6d38df8e67058302b403a15a0123725858812c68c1819, 0x421b074188d8557437468300ed81707f0034003644052b91161ed3158e62961325690175858812c68c15788b223447e7d63b03f60b51147018ef0030008ab7e08ad8ae58123350001700007f0421b00378557460ed81788d74383074103a15a, 0x40e40511733c18056a0d940681716714c19707d1170001b003700307f8a480100f0243f46d16d86dc44407d15e11700074188d4334327460fc00080171d07f40340f7200fa00080184071d40240873e07f00000f0d958473a04200003a03715a, 0x7e256a14c0240fd4a60448c18ab7e006c8af3cf45139317f8b14718b51f51550d958473a0440006cd06c06c0006cd04404400080171a00f1801a54020d972071d81740614c16707d19714c0000030fc1b071a03a2300f800f03715a01207f8a4, 0x7256d290715500003a0f801215a2300240fd4a628b0370031b004238878b8d214080171a80b00f7db88f73a28a4446fa71e73b8f40434f43e22858ad82b1e406f3612c54803b135e6c611700000303a03715a0120fc78b00f1b00f8230117, 0x3f08ad88188b1162c28b98ea48f8b56e32bf07f0007e04518b18b58ab8ad8b38648b24888af00303a03700f1b015e1f52be4911bb47139307f8a43f507f00080171a20f6d85e23f071d1f500003a2300f800315a0124330430244a60fd0e515e, 0x6fa0e556a73b4a60438ad8ab88176721118d2d12db4f47ab6350430000240370031b00fa71a78b04440673d6fa07f0d304400011703a0f801215a2300240fd4a628b0370031b004281780171a00f04444440871d8a440e4063f41556d204307f, 0xd238248a03700022e00278200200003a00303774188d0434337677468813828ab8af0030007414331ab74604300000303a03715a0121b00f823004333c14c56a03700003a2300f880b1b000f78b00303715a0120421408d238804473a117444, 0x4495818ad8ae8af8b18640d28b28b54918b63d21bb8b78504711233668a612726a8e63be56a5e814706a21703a3628844ff5f202924b16503a0000033ff15a1631648844ff5f26fa24b16503a0000033ff02443374688d04311d4517678b38b1, 0x15b3d16b61170003cf2c28198c15850033ff8a87af3728e68bf07f3dd3d947d0184806c50d380980d6410e500075f29e0d30007ac69c07f00015a0123d46710440000033ff0248ff42c42e6f58ba8a833c7af15a01284188185e8a98ab6cc451, 0x6da6f442c1630000037af15a0120ae0686666b68bf3d12f188615e0008b98de8b501215a56a0e37677e08c18b25786af47e7d685e0033ff8a80290e51170ae0686666b63d12f18860e50000033ff02415a0124ff88423688516e2175b1886, 0x7c97af15a0120440e526726b47d3dd6666b63bb8bf48e2172bf8861633d18cf0296de0e50000033ff02433c8ff42c42e6f58ba03a7677e08193670448b98de10444d5788b56af47e85e8a87af15a01256a0e30e516524b15e1178e61638cf0e5, 0x8b27d61660e54734741c61ba48e2bf9051639048cf15c14e6de44d24047d3dd07f6fb8bf6322f13458860443d102903700003a8b98de7677e081910444d0033ff0248ff42c42e6f53678c18b25788b56af47e7d685e3cf2c28d30d28ba8a833c, 0x5697cd49071781441a0c07226fc8977cf7d37d10440008557463ff0247af0ed10072281c3f903a0000033ff88d0020247c97af15a0123728ff43333c0fc42c7468a842e6f58ba03703a8b97675788d38de8b585e7e00d26af3cf8c181947e2c2, 0x1160dd0447b346472222a8300247af3727067164990e56ff42844070542f43f6f46f53fc3fd2144077300a45441178b115e0008b454711700081d6617b34643ff0247066ff4288997056f442f0e50003ff0246ac2967c966140540446e7167bb, 0xa35441178b10a30000037af03788d15e3648e681d66174385574603a8173ff7c91160dd0447b34644006fc02413200215a0120a309c21156b8842705070a30005dd4b62110004404197261f500003700381d66188d74385574603a8173ff7c9, 0x3785574374603a8171160dd0447b346472215e4002b11326fc7777031f536b38c4351616de0a343e03700000388d03774385574603a8173ff7c91160dd0440246e642770581d6617b346415e4006fc13236422a83037236b6f54118ba3f6701, 0x2db15e5dd8ec6c933815e0000033ff0246610371b071d7c978b7db88f71a4067af0a33f56e15848173b843e6e61166f44476f58ba1963322930df21615a6fa0123d48d256b62127018e3d38bf15e00071d8a40a30000033ff0247c981d66188d, 0x5dd5834a60251420008aa08708700015a78b0123d45668d21403728687a914287e0f82305dd1b15835b00258188e34ad2290000033ff6610371b071d7c978b7db88f71a4067af0a33f56e15848173b843e1166f44476f58ba8d21406fa3722d1, 0x6f44476f58ba19622934210155f56c58c17136383154f8900030000033ff0240371b08016610a340471d7c978b7db88f71a4067af3f56e140b72415a0123726fa5848171408d21163b843e6f44476f58ba5663d415e7a914222987e0f8230087, 0x78e0d98066cf72271a8017af3ff6613f92960247087bc1d04127297be14200000f78b7db73978478703700001215a0037af3ff6617c902403778b7db1b088f71a80171d0a34063f54046e140b7243f91427227318ff33c0d942c0a91408a86e6, 0x1ad29300014084801b82928900015e78b0032d12db1966b63f322926f82b1e45b527e00015e8a28d534526f0006b624b00382d8391918377708813d18e78ab6cc05c0018ad0342290002db2d114001b64f19600065673c71e15e00003700f757, 0x29500078b00349780436383188654f6b65ab3d10347cb8ad29a00029756a2b82605fa2970001c214158c29700025d2b856a1101465e829500003700f1167747c97027ae3ff7ad8f91a98071a90001403f334671e01b2894bb7a02883883165af, 0x28915e78b23d0032931ad5954cf8f006a1916cc88129e0000378171a910115e2973f33465862970000378171a910115e14024b78b29502533c6cf7af29a8522b888451929700014024b00f78b29529729a4978043407af8866b688b3d17c9815, 0x3728488228f52896b68a282b1e45b52bd0006fb6b682d1b183971c2b900000329315e14024b78b71e01b23d2894bb28829e2b247f8d85dd1b10f84a488c10f29e00014001b28828915e78b23d3c95952305dd6132b200014001b28871e4bb, 0x7af29500000329315e03724b78b29729e6b62be1101ad2c582d16e8398378113348e22970002782254ae3340005515b38872c50006b600329315e78b2b92bd2be3458d08d52be0006fb6b678b0038ec6323d18110fd3ec8e70010347cb8ad2be, 0x1e48d888c14112c8016957af6610340870a38ad4043617290640870001c212c8eb55e12c00014001b28871e4bb2897a038862b5af1ad29a0000032930378171a910115e14024b78b6b622988e2c516a82b1ad1e48372be57529588433c29a6cf, 0x48086412c0000378171a910114024b78b00329729571e01b28929a4bb2880878875dd1528f089c8686488391913e488171a8016958ab6cc3183c17af6618ad66c0a335f08700014001b28871e4bb00329a28915e78b23d29300f4a759581182b, 0x2b25af17f7e211023056a08700014001b28871e4bb00329a28915e78b23d0242938f04a75958110fd03316a1ad88c5e810f18d4a445108686464329500000327e29315e24b78b6b622988e2c516a82b1ad1e42be77083756a3d118d05c033451, 0x12c3f315e14078b82d16e8392b914683720057526025114b00014078b71e01b2891968eb28829326514b80c89c86882f89f3bf2b212c00003724b34978b00314015e27e2930870243ff6cf12c71e01b2894bb2882951b119148174584173e, 0x23d6ad5f261826014b00015e78b6b63f362588e26f56a16a1cb0003ff7af7223f981c4043f57246e140b14b00014078b12c6fb8e414b2d12db2c06593e22007788f263963e4d212c00012c6fb6b614b2bd26f82b1ad1e48d01cb63238825b14b, 0x3e75e928a0fd17f4a68413cf1d28ab06b5d78196d836c3f40a306b0008aa06b06b00023016a5af1a900000314212c14b69514b0001428171a900312c80171a08715e14003778b7af3ff66171d40614b0a33f533c8ff42c6f44476f58ba1cb01b, 0x25100014b0243ff6cf14208715e14003778b00371e01b23d19629306b47f5dd1b156b29517f06d3cf36106b00014228900319671e4bb14001b2881a929315e78b23d14b0243ff6cf12c80171a08703700f5952b25af8875dd8f011080b388868, 0x6fb3f36b614b0243ff6cf00314212c80171a08715e14003778b16a82b1e48d01468718375758842368852706333e225185e90918d3cf8b51cb3618b10fd06d52c1cb0004514497675818b18418818b58a98ab6cc8ad8ae3b28b23d261f850257, 0x9130d3ff80172372840830c1870a31168413f40bc3271d488b4e95f102a08700000f78b00303714281715e08714b02406b6b63f36fb1cb26f82d1b116e8396251468718378110fd5754a72162785f030d72830c1160bc49f4cb83106b00006b, 0x3f36b649f4cb83114c0008e70017cb0348ad14b0006fb78b00326f8396b682d87183715e3f316e8111465752162781b12295f06252b92008e11a92602b812c14081706b00f3ff0fd4a749c08719714c06a30c6cc72788118876708700071a, 0xbf1cb0b00ac7066e83f00870006cd0ac0ac0006cd0b00b00006d27253f71cb0000bf0bb7066e83f00bf0006cd0bb0bb0006cd0bf0bf0003f36b64ca4a80e818800078b00326f83982d8376b63f377016e15e8170877c911614b4a714c0bc087, 0x16a8375752368856333e227088412c80171a14000f7c98153d14a614c1880bf0ac1cb72125106d85e3613cf0ac0000b00ac7066e83f00ac0003f36b600312c71a15e00f78b7db26f82d16e83914683757526008788f7217c98154a749c14c188, 0x4061670ac00000312c80171a15e14081700f78b7db6b63f36fb08716a82b1e48d01468717708375758842368852706333e20ac88f1160b03d114c0bc0870003f314b3ff0fd2516d656a18d0b000078b6fb0871e40036b682b8718d03f314615e, 0x5f21823fd17f7348413cf0a97678ab5878c11d28b236a8f04745951f20b000081711678b7db88f00308719629315e01b14023d12c71a06b00f0ac7af66171d0a34063f56e16fa3b843e6f44476f58ba5e956b5dd0b000002471a6d61a50fa720, 0x8878f03f11921884518b118d0008b452f1880005e956b5dd16700008728900319614001b28871e4bb1a929a29315e78b23d12c80171a81706b00f7db88f1160b03ff1976d60fa8a440e0964063f488b6d88ea4056d272573d8994446fa7e26e3, 0x1911bd2ec8b55bc2a51e41f21d40008b44ec1f20008aa6cd0cb0cb00028a1015eb6a225d3416e543f3558ab8814e28b91bd44715c4f01d400006b78b15e08701b14023d00319629371e0b028a1671617c92884bb28912c80171a86e3f44a7720, 0xb028a16712c80171a24b18d20f1d45e240671d18d00078b15e08701b14023d00319629371e0b028a1677c93ff4bb28912c80171a81706b20f5e271d0a340e0963f06d24056d11d477370343f1a06e73555eb6a24378ab8888fb88164f0cb8b9, 0x1d40004a71f24a41f200078288f7210851f200000312c80171a0b01207bc00f18d7217be78b15e08701b14023d19629371e28a1672892884bb1a906b1b11927456137675958818ec6cc06c0664cf1d400078b15e08701b14023d00319629371e, 0x73a1802892884bb1a91ad5e80251905288b58b11900000b07c93ff18d00f06b78b15e08701b14023d00319629371e28a1676fa73a1802892884bb1a912c80171a7db20f5e271d0a31574046d11d48f05958111ad74588c5e810f1f207018e3cf, 0x4063f56e10b000006b00f78b00314015e08771e01b23d2891964bb2882931a90b07c928a1676fa18d73a1d486e1902b211056a4a602508700006b00312c0b08017c91d43f472008e86e3ff18d00f78b15e08701b14023d19629371e28a1676fa, 0x6b08778e80658437300f16756a1924517678648818ab6cc8ad8b36440664a302506c02404273a73d3ff07143470a02500078e8065840b000f0d90421800d900000f78b7db88f6d60d91900000b07c91650ac18d00071a7af3ff66116571d0a3, 0x58478b7db88f16528a01c0b62f118000008778e80600f3ff0fd19756028a0b600006b08778e80658480171a37375700f02404273a7233ff0fd0717c46d64a670a7c31202b34347bc41573d7bf0b672906c00078b1105758ec87a8f010f85a887, 0xb600006b08778e80658437300f7c91650ac0568ba6e21f200078b1806133c95dd81118000006b08778e80658437300f78b11057588688786802506c1800561d47c90ac6e28ba18000008778e80600f0fd1970b628a49f1d400006b08778e806, 0x87a4bb1108ec2c55a81b12001678041611921a04517676e58b16f78818df4468b58ab7582b38ad04170a8b27266654263d71bb3e159147115736618000087a06b08778e80658400f1f20fd4a70b68f12000001f20fd4bb82a0030b61d44cb831, 0x80171a00f1675e81611a071d0fa5e240f6d620f7207c912008e86e7bc4a73ce24b73a1a000008778e80606b5840b080171a00f8a440e40f70b7080417264260716d61203ce7bc1a000008778e80671a75706b00f78b0031802302b81a92783c9, 0x8f006c1f282d1d402500008778e80606b5840b080171a75700f78b18082b8d847f1c25dd1a01f20fd1d44a704273a7230716d67c48c270a1207c373d2b37bc7bf4284157290420001801ad8d80f863287a78b47f5dd16a08778e80606b5840b0, 0x6b08778e80658400f78b0030256b66fb8ec81104263288c1101ad8182c51b120056b1924517678648818ab6cc8ad8af8b28b38b64888b78515527c98154a74c88f106a0250002160df57504200078b0422160df8d85758865dd8ec61387a025, 0x80171a75778b00371d7083f00714462b35506e83ba06c88688785a5dd62c6b68152f106c00034508778e80606b5840b019000f18d00381104206c67f5a882b1ad8d662b4a981506c00034508778e80606b5840b01900036b628a62b59906c000, 0x6b0870d902506c02500034508778e80606b5840b019000f18d80171a37375706c5e240f20f7208a470986e3f170a07c4464456e50cc9103570df6b628a58606c0004dd17c9090df0006cd0cc0cc00034508778e80606b5840b019000f18d, 0x17c00008778e80606b5840b019071a3736e57553574459100f80008096177f93463f378b0d42d11c30f50f823057f85a5dd62c0f50003463f33165a81ad0f50000040d40d400000a0d40d40003b706c62e1b80d400075a4567d70d40f55ab06c, 0xf88df4467582b370904170a09a3f473340e3f007103d59259925423021631603d00008778e80680171a06b5840b01901207bc00f7217be73a3463f30d918d75728a5860f88df4467582b370904170a59909a3f440e3f003d592254230216316, 0x72640e3f00711576e85921d03ba4316d143f0f58812542161a917c0004bb08778e80606b5840b019000f18d71a0038b91bd8b54f05878b12c10865330f50003463f306b0870d978e8065840b019000f18d80171a3737570030f528a17c586056, 0x6e83ba05604173341272740600302534617c67f8ab7e06cc8ad4515818b28b186450b8b601c0853a524b6f754a18000002503d3463f306b0870d978e8065840b019000f18d80171a7574bb28a5860f88df4467582b370955004170a09a3f4733, 0x1a00008ad2c208778e80680100f06b58418d37344570a8a43f47577554460b019071a3f02440563463f35925893e33ea3a43a63986cb19200008778e80680100f06b58418d75737344575544655070a8a43f40b00d90711d06d143f19071a3f0, 0x5617c18070b7583f107c4460cc0f80df58601c05600000302534608737378e80605617c67f06b0d95840b019000f18d80171a75704144572670a7553f01574466e85503ba4311808812c68c18195788b247e7d61920fd07d1a01800008b450e, 0x78e80606b5840b019000f18d0030fd07d4e42c11925338b11bb0008b45361920000253463f306b0870d978e8065840b019071a75770b75840e3f107c4468400cc0f817c0df58601c1800000253463f306b0870d978e8065840b019071a373757, 0x8065840b019000f18d80171a3737570253f334603d05673a1d073b18004124444570a7558a43f01574464383f46e855017c7263ba43143f1bb5921d46cc2543d623016a2163c90250004468818c18198b97678b285e5893a43a64731d4000087, 0x16e88406b0870d978e8065840b019000f18d80171a37375791044570a7558a440e0963f007144640f3f41d05506d143f40c03d8812c68c18b97675788b28de8b54f047e8ad8b11d516655503d0008ab7e08ae58125951603d00006b0870d978e, 0x71a3737550cc0f844511c5eb70b8153f10df17c00078b88406b0870d978e8065840b019000f18d37303d0567550cc0f811c5eb4dc81503d0000d978e8065840b019071a75700f4467582b304143870a7263f01576e843105600078b0033ec346, 0x62e7582b37092d170a3f45bc3f00711d416a59225403d00078b02516e88523688408778e80606b5840b019000f18d80171a7570033ec3455b082a87a8ec63386c03d17c4462b355070a3ba3f06e803d00006b0870d978e8065840b019000f18d, 0xf18d78b00302523688516e03d28a0fd3ec4c93453465b00b673a8237237d20718c27cf70a73d7272b342842172902500078b02516e88523606b0870d978e8065840b019000f18d80171a75700303d4bb6b65b080934545e62c0f886c8df446, 0x7080cc0f803d3f10b65e258678120f34686e80425d87f66c10d5d717c5858812c68c123b5788b218047e7d60f80008b450a1800008ab7e08ad8ae58123a50817c0008aa8930b60008b031d03d00006b0870d978e80671a8015840b01907ca7cc, 0x71a7574bb6b628a0f870a7558a440e0963f00718df44605640f3f470b6e85921d05500414383ba6d173343f4120f584188185e1be2545814e52b850b0860f500008778e80606b5840b019028a6b60d900f18d80171a3737572b344511c44670b, 0x48502500009640e8ab7e08ad4517678b28b38b18644880df2cf2c946d0df0008b45420df00006b0870d978e8065840b019000f18d80171a3737572b344511c44670b7080cc3f15e20df20f86e0cc00006b0870d978e8065840b019000f18d801, 0x7e00df3cf7678482c11d94ed5cf1da04502500006b0870d978e8065840b019000f18d80171a7570030258480f50cc70a7558a440e0963f00718df44605640f3f470b6e81d05503ba6d143f1bb0df8812c61d48b95788d38b58b153353f0332ce, 0xfd20f0f60405e27b36f31d633a6ff3f12d87127264380870000257c96f41ed8e606b00078b00f06b08775778e80671a8015840b018d1900d902565665d0cc70a7558a440e0963f00718df44605640f3f470b6e81d05503ba6d143f1bb1d48ab, 0x8743070544675781746e6eb3ff6cf52813886e5e220f08700002588d74340085574674170642242870542f0873ff66181d0e56eb8a87b30c046443d40772270743808700002585574674174388d40070642870542f22a8300036cf52806b86e, 0x77a77b0f80000250cc85574622a88d7438300037157054464287577066e88170df5283ff66181d7c96eb7b37774647037226fc33a1f53f67190f500002508a8e61ed0df0008557467430dd4307150cc00002585574622a88d743830003400, 0xc04070a92140f500066181d7b34647223ff7c903a81711685574674388d7417066e84003f61326fc8ef7777267038ea52d0cc00002585574622a88d7438307410030870cc0f53c642f70e4226e874f0df77c5283ff03a7c98177777030f8087, 0x1c808d4c808d0000258557467437417af3ff0f506b8e642f6e87054280f500066181d7b34643ff0257418557468b18b58b98418818ab8a98ad8ae9094498b26cc8648b68b78b81f422a88d74383000344f4c84bb4f20cc4222b11326eb0e56ff, 0x10d0000258557460870f56cf0ed8177418b18b58b98418818ab8a98ad8ae9094498b26cc8648b68b78b81f422a88d7438300033646e86f349942833a70542f6f427908d5e27b30f61d63f16ff2d871272643808d0008b408d08d0007d845b45a, 0x8ae9094498b26cc8648b68b78b81f408d0df0f588d7438300034c865601710d44f3fe1ed1116ac2965815006cf0ed8171163d285049946e2527bc7cc6eb0c04363927d37c48997d14967bf7d041210e6ff1fa31e17c00013d10e10e00080f278, 0x8d0df44f4c83fe1ca1ed1164711111048a624246617c4002b13f613277770352d35d7268998ef6fe0b51744087321808c254d08d00072f7322f418000081711674688d7411746fc17400002585574622a7410878b18b58b98418818ab8a98ad, 0xf377408d0000258557467437410878b18b58b908d0dd4307054467578177746eb3ff2796cf5e21380870000257418557460878b18b58b98418818ab8a98ad8ae9094498b26cc8648b68b78b81f48b34888af22a88d7438300030f56cf0ed817, 0x2961327bb0f500008702585574674388d7416cf0ed81708d42a0b50f340070d70e4460b50007061f64287050f300002574388d0878557466cf0ed81708d42a74142246e7756e840070333a3fe3f61ed31529652d56935d0b57266fe8ef0b5000, 0x8e689910e1081806566175001fa25203d0007ac68318000080188d74172040474685577617c0000b56f30b50007076e94033f67160b500002588d7418557437460870b53ff66181d03a7c90f57b381711677742246442a7030cc72233a087000, 0x17c1a574388d71a40140e71d6616cf08e00981746e6e442a8014088405e220f0b66f840434b03d8a98ab7e06cc8ad8ae3cf4514497675818b28b18648b68b58b73d28b88501f41706eb2966ac1654467bc7cc7d37c47057d149642f7bf6f47d0, 0x56e1d50007f33c32125ac1d40007ac59f1bb0007ac6b71700008b032c0b600002588d74100371a80100981717c40e4016f81a571d34b22a4047436615e246e6cf20f08e6e442a70603d4288817058b942f8b58b152886e8e66f403d000025741, 0x1bb7f94a949c65609500002574143374633c0fc0032255271bb09513014e4c00950006cd09509500085e3cf3618417e08c18b27d69098de0b681702574143374633c0fc88d00362290d17014c33310f87a3383d007f1bb28862a3091301d425e, 0xb602574143374688d40140271342b8ff3ff0b54188cf78222e0fc6d215c33c00345153385e7e09090438888488311c38413cf8c18de8b53618b21661d509506817033310f87a6fb3381bb2880e35af09500002574143374633c0fc0950e3, 0x66f2e21045274b90683f33161d500002574143374688d40140271342b8ff3ff0b541833c0fc0b60958b18648b58b99098418814495818a98ab6cc8ad8ae8af8b23d23828b68501706173811d546f26a1048a60950007ac60a1d50007ac68e170, 0x8b58b99098418814495818a98ab6cc8ad8ae8af1c78b23828b68b78b81c84e125d87b19c50b1d965d3091271c70008ac6b11d90006fa0257418ff4336d186e3ff33c88d00345153385e7e09090438311c33cf8c18198de3618b20b3901468473, 0x7507030dc70e75703d4372276d172441886e3fb4136ff40d0957336fa1d58b18641c78b58b99098418814498a98ab6cc8ad8ae8b28b68b78b81c80d00950008aa0d00d000020e0d04e10d00000257418ff4336d186e3ff74633c0fc88d8b1864, 0x1c700007d02574143374633c0fc88d8b18648b58b99098418814495818a98ab6cc8ad8ae8af8b23d23828b612785065d3651a146f26a1048a60d000002588d74108743374677640112640200c71342642b8ff3ff0b58cf78222e0fc6d215c424, 0x9098b57e08de8c18b23cf3617d62c20fc07d33c08b47d64520b16681958504315c4247030dc70e75700314e1049139044744733f334620601807f8fd1c73d986e07565288850b62a65661e1d50750001712385aa1d50008aa0750750008b44fe, 0x3d907500075f2a82000008ac5f41fa0004517e08c18b285e3cf3618413ff02588d74100365665d8fd86e53314c2e21d91f200062b5a81ae1d900008702574143374642600c88d77640112640271342b8ff3ff0b56e98cf0956dd0d045185e841, 0x2574108743374688d77640112640200c71342642b8ff3ff0b515c4247506e933c0fc0038cf0956dd07d0d045185e7e09090438413cf8c18198de8b52c23618b208b7d647d64520b07544d24028726b4681f21fa86e53314c88883120007f497, 0x870f61f200002585574622a88d74383074100386e1115288818b18b98b508700002588d7410870fc42443312674640277642600c4017037138ff0dc42b3ff70e6e90b50758e93fe0954187256ff43c4136dd7244370750006fe6fc413095000, 0x45185e3cf3618417e08c18b27d62c281902588d00353388883150b2173f33466663d93dd5eb47d2002404682000008ac68d2290008b000620600007502588d7411f24047466f88557761f200002588d7411267bb8557430dd2961207463ff, 0x74685542600c88d42b8ff3ff0b515c3f46d14247577506e920643272540c43c4426ff6e741343743a6dd3fe07d0d045185e7e09090438413cf8c18de8b53618b21668fd34565d34622920023081559023b11a2290007ac58e23b00013d323230, 0x88d7410036661d915b3dd0680e347d49c6457f91241774ac76881a57c56e5703271770000041241240007d71241240008b286e0358fd23000002588d7462068557418cf00d72f07d0d04517e09090438c18b28fd17334500d000025741075404]
private def sub_c_0_6 : List Nat := [0x50b1770000257417468558ff88d2069090438b51778b117700045185e8419098de7e08c18b23cf3618b51662c258515c3ff0257460032305332008888316567eb65d4588fd2504621773f314c4b920b16245f1770008c18b27d68b58de585025, 0x14e4c000d0000fd3ff76758184117f4e125d51650b45820000002574107540474685542600c88d42b8ff3ff0b515c3f442475009a03d1774514497675818b18648418818a98ab6cc8ad8ae8b28b68b78b81da4ed25d87b19c20e51635545805c, 0x2574107540474685542600c88d42b8ff3ff0b52294186fc3f46d140b29415c4247030dc7576e977620643209a03d00343741300d3fe6dd43c1770fd20085e7e09098413cf8c18de8b53618b28b11665338311c352c06d24b0ba4b65a3130, 0xa20a200007502588d74100d1268557430dd7461004058177177061f67160444286cf6e70877c929652d56939241a7266ff6fc42000d00007502588d74140474685543242600c42b4247038ff6e90dc3ff3f40b56d100d0f96ec4423fe6d200d, 0x8814495818a98ab6cc1088ad8ae6561828b23d25008b68502666000a200002585574622a88d7438300dd7410036f30df5288b18b58b99098418814495818a98ab6cc1088ad8ae4bb6561ca8b23d250047185026604550b1f40a24f2045000459, 0x70d8df7064281f63ab3a41130f90008c202574622a00384188185e8a98ab6cc4518ad8b18648b28b354d4882ec80c2f40ba07465a6508e40ba0008b453e0ba0008aa08308300002585574622a88d7438300dd7410035288b18648b58b9909841, 0x7675788de8b585e7e06af8c181947e8b27d60f94733871043ad44d11323804e1772123c37f325c63d20084825d5ae0ba0008ac6112000008b45151770006cd04e04e0008c18b28190257410751f200d40f1260dd74385574640571735688d1de, 0x3a904e1772123c37f325c63d20084825d5ae1130000257410751f200d40f1260dd7438557464057173566611f67064286e70872965696ac7cd88d6cf1de70d4360c07d37d17cf7c93927266d32948df0ed83003d8994176e13840a20830ba8b9, 0x8344d6e18c21138823633ad17720057425c11a5185f107808300002588d8302632705231770008b20751f200d40f0257411266617438557464051f60dd7064286e70872965696ac7cd88d6cf1de70d4360c07d37d17cf8df0ed03d11382e238, 0x8b16fa1616f716554d24b1130000257410751f200d40f1260dd7438557464057173566616cf88d1f67064286e70877c91de70d0c03924362948df22a0ed8300035858812c68c18190f98b976757847e8b24858de85e7d68644735281040df, 0x4bb8eb1825d380952b20b00002574622a4511138648b18b38b27674492940038a610446f2008c204620b20e34563804600013d20e20e0007dc75e88529d60d69261720e0007ac69220b00002574622a54d88788552323310d57280e225200, 0x7064286e70872965696ac7cd88d6cf1de70d4360c07d37d17cf7c93926d38df71722a0ed83003d3560ba0838a98ab7e06cc8ad8ae8af3cf4514497678b28b38b18648b64888b58b78b81f410e04685324237746620b1080df6e18c22f454d03d, 0x4514497678b18641138b58b68b78b81f410e1808532000468c28998e50460008b28c18ab8af40f4057173567060257413770ba8093ad1803844171800007ac6890ba00013d8b031f0830000751f200d40f0257411266617438557464051f60dd, 0x46287d25c5a55ed11a00d0007ac6b21130008ad8ab8818b98b53617d68a62c22941b116e6781fd61664510e0000258556617437464056cf88d74140f1f60dd7064286e70877c939272629656929422a0ed8308b28c18a98ab7e06cc8ae8af3cf, 0x8300ed22a4057177061de1f642870d6e78df4360872947c92960c05693924126d304535603d0830468ad8ab2c23615858818c18190f94807d68b97678d38648a68b585e5281664730df8bf1046e144d8c217710e2d36221ef64945f3ca0f2113, 0x42e90f88d43270271413e7743f41cd6e98176d101900b7902b381343a7947256d27954103fe00e00e00002588d74107500d03d74685577600c40140371300d00040410008d81703d00007502588d7410031f200d66140f1268557430dd6cf746, 0x8f304e65665d5aa0838390830008b44db0830008aa6cd0c507c0000468ad8ae3cf8b21f385e8c14514498a96cc8b18648b88b68b707500007c0038ab2c28818b98d38b50ec8b10460008aa0c404500002574174685500d6e542c8a83ff8f6806, 0x6cc8ab6f63620031920be0530c507402b0f24d882d16e0f95030c50000043800f90006b628a5910f200058136200d4ea1718395084d86560c50008aa0530530008b42130c400036200d0038812c68c18b95788b28b547e8b17d652c2ec885531, 0x4911231774ea1e93e70750007074170257410030ab09e52753a0be80a1771770008b44c21770006cd09e09e00007536209a00343b07c0838a98ab7e06cc8ad8ae3cf4514498b28b18640c48b61c38b70c58b81da10e0008b28c17e04518b1581, 0x8818c17d68b917361780934582e03f3db0c55873c303f0008b45120c500002574100d6e585590f42e42c71888d7074230450758253fe6f636237309a8f68b28c18a98ab7e06cc8ae3cf4514498b18648b58b68b78b81da0c58488312e11c3305, 0xbe88000662206847d6451c44c84e00e320d49c5c53460060007ac0060060007657dd76076c84d7dc0063dd6bc00600034924b0830c500000d6e502585542e74142c71840b88d70742337309a8258f64327251cb41772f72e4210758ad8ab361, 0x2c68c186f8b98b58b10c500652c1c32ec88788553104e64680980d17703f0000257467418558ad8ab8817671ab88d20668b30d8fd4c41770000257467418558ad8ab8817671ab8b98b53617d68a62c200d6e542e3fe6f66d188d20643200306d, 0x4328251bc36242337390f20600310e52c07d8878858fd65d3464a707500000d6e502574685542e88d43274142c8a800e6f87183f43ff70782590f8fb1bc3626d140b7ca7cc4233738270030453fe10e7251cb03f0757d38ad7d18ab3617d0881, 0x2588d7464326d23f43ff8558252067418ad8ab2c23618818c17d68b97678d38a68b51ab8b116607501c8158fd07f65d3460333dd90448047d14e22444d1fa26b0750008ad8ab8818b98b58b10257467418557671ab6d107c00d6e542e88d, 0x73203f00000d6e502574174685542c8a83ff82742e90f88d20643200e6f87077188254233f48fb3736d11bc03f6d20758b28b38c111d8a98ab7e06cc8ae3cf4514497675818b18640d08b58b610e3d201c85012765d3461a13c826a14e8a600e, 0x83d22e0038b28c17e04518b10d007528a0fd4d80c482d8391c32ec5b510e0008b28c18a97e07678ab3cf4495816cc8ae4518b18b53d28508648b602574685574188d8b311d20643212765d3461a13c826a14e8a60750007552b343a416439415, 0x65d3460333dd90448047d14e22444d1fa26b10e0008ad8ab8818b98b58b10257467418557671ab00d6e542e88d4321bc6d18bc83d22e20600308352c07d8878858fd65d3464a71770006d102588d7464326d207c00d6e585542e1bc3ff7418bc, 0x8b97678a68b58b11661770061808875a314e4b54c57f900600000418018000052c5482b518000043b07c0831770006d13ff02588d7462064328557416d243b07c10e8ad8ab2c23618818c17d68b97678d38a68b51ab8b116617701c8158fd07f, 0xc50000040c50c50008b40c50c500076476676c7e37657e87e684f2ae4547631a284178644908084d4934767f405948021f4638542024d84f61c10c50003fe00d6e502574685542e88d4321bc7416d18bc83d22e2068ad8ab3618818c10c57d6, 0x8bc21583d03f7b522e81708d7741167027ca9108fb7cc1bc10e0453f06ff3f70a972e0068b28b38c111d8a98ab7e06cc8ae3cf4514498b18648b68b78b80c504924b6098c200600058145172e02588d7410c57d37d17d01e34f616e50351e7eb, 0x6f88fb3f07190c57256ff43b82141b7241771647018ab7e01808ad8af4517673828b28b11700c480934582e1c32ec6390c400013d8b032e1800004173fc7010c500000e00d6e502574174685542c8a83ff82742e90f7b788d20643220f6d17b3, 0x8b285e8c145144911f8a96cc8b18648b88b68b71a200000d6e502574174685542c8a800686e00e3ff42e90f88d0c48251166e411e7078e98170194016dd7151608211800000257417468558f680600d6e542e90f88d2064320033fe6e913e1a3, 0x4518b116486e3ff00d00311f0740bb1881c32ec80c5b587b65964f8e41de00000d6ed6e502585542e88d3732b34230466e93cf0d085e4511c400000d6e502574174685542c8a83ff1806ed00686e82788d1166e481711c0582b30468ad8ae3cf, 0x1e30003ff00d6ed02588d4326d243b16486e1c47418558f68ad8ae8af3cf8b28b385e8c111d4514497675818a96cc8b18640d08b58b63d28b78508b81c81de1db1718391e920a4715c610434565d8a65dc50826a2360ab0bb4ff1de0001c885e, 0x6b68eb28a5da1fd4d211a6681f20008ab8818b98b58b17678c143b16400d6e50031ba20d48e3015310bb04e1e31f26b68eb65111a1fd20000033b36355e80a2b75ad1fd0005aa7f73463d11525bf1f200000d0031b48396516b63f34c949d887, 0x3716361f20005bc5b34bb20e0008c18b288102588d7410036221cc64a5da6b63f34d277020b00002588d82a90d82d5bc2020008170257418f600d6e588d00353102b0ab0bb1f225d87b90d19b82d4d36566b628a5eb1f200013d19b19b0001f2, 0x6e585542e91043b1648177410030e88222ec2df3015bc20262264a6b63f314c4c94b70bf0bf0008c100d6ed6e502585542e9108b28818b94743a98b58b17417671ab88d4326d243b1641c48178f60031f28222ec2df30120220b20e1d15da4d2, 0x86e1806d26ed1a21c48177747026f891071943b1641de8ab0468818c18198b98b28de8b58b12004741041f21b41db1718390bf53102b0bb1e33ef20b6566b628a5ea0060004c91c388764f49d3f320b0008818b98b576700d6ed02588d4326d2, 0x7436cf0ed81777470240000d6e57b38fb4287051d66ff85522a34b0035288b18648b544f8b99093f18418814492148a98ab6cc1080a98ad8ae4bb8b24f28b61f48b78b800e00000d6e502588d74100374685543242e42c8a88273ff8f600e006, 0x4e509e4ea1b40f00f209e00000e02574100603d4337c93ff08720f7b288d7436cf0ed81777470240000d6e57b38fb4287051d66ff43f1208550860a92143f10bf6d31800005697bc4077be7300bf00002574100603d4337c93ff08720f7b288d, 0x87b19b4e219b0008228488ab8818b98b58b100d6e50036518293ef0f20000257414337434287c93ff6cf0ed85547508722a34b00d4bb6568eb09e8ab8818c18b98b58b154480e8224a080a2b712453c02b04e3d35ad17109e0004bb00d3cf85e, 0x4008fb42870542f1d68276ff00e04501c81508118009e19b8ad8ae3cf8b285e8c14514497675818a96cc8b18648b58b63d28b78508b81f44f281851a50f25200e0000257414336cf0ed22a34b00d6e50038ab8818b97678b58b15440f21b4871, 0x4514495818a96cc8b18641178b680f8b751a8b816c4c84f24bb09e00000d02588d37375542200e00000d02588d74100643374300e1166e481742275500600002574100643374303d34b00d6e588d7c93ff0876cf20f0ed7b27b3817138774702, 0x8c18b97678d38b28de8b585e7d68b116654484880f11723426e46216c4c81eb1ef5b745f01306b0008b27678b98ba02588d7414bb6b61c616c47415b36a16c0008b44f516c0008b451d11700002574143385522a34b0038ad8ae3cf8b285e8c1, 0x5ea5fa0a435605e0006cc07607474f0a40006cd07607600002574143374300e81788d0060dd0f685522a34b00d6e50034222b14286ea8143ff66181d0440e57b370546442f7226ff06b6f444043f3fc6f52143fd4077300a409e8ab361585881, 0x6de8ab36143e5858818c16f58b98b28b57d68b154480f11723416c4c81eb1e58e209e0000df0060257414330dd85522a34b00d6e588d0035288b18b544f8b99098418814495818a98ab6cc05e1088ad8ae6561828b23d25008502612665086d0, 0x7e06cc8ad8ae8af3cf4514497675818b28b38b18648b51ca3d24718503661043ac8a663b27d88850711700000d02588d7414337430060dd06b7064008140f66e83150df40500e85522a34b6e500366181d7b34647226fc1f536b38c41143509e, 0x5e836716c62b6790fe38a18018000031662b3456328225306d05ea56c11a1c400013d17e17e0008173ff7c91164a93463162343b08ba5e816c3355fa61e23863a62d42211a1801a20007ac5a61800003323316eb16c00065600d6e50038a98ab, 0x4646fc3d840071d5611241800008b97678de8b57e05786af47e85e3cf8c18b18b21667d61408d32c29037414337408173ff7c91163d90788195850dd7af74385534b87d33387b1a28888824cb89117e1c64741c42345e81803351800003ff3b0, 0x8b57e05786af47e85e3cf8c18b18b21667d61408d32c29037414337408173ff7c91163d90785850dd29681d6617af74334b87d33387b1806567eb65d49f4c81d97f918c1ef2345ef45f64547d3ee4e012844d24d46214f4ad0220235694047b3, 0x8b51c647436a3a06676373e22f01c364f1170008173ff7c911614074143374374087d33387b8b97675788d38b585e7e06af3cf5858c147e2c20783d990390b18037201215a4a92f188888217e8913d316c5e823463266634517e0008b97678de, 0x602588d1eb1e54dc1610000257414337430060dd06b70640588d0f66e831500d6e540081405e66181d7b34647228556fc1f536b38c4356de43e6e64277056f58ba16109e09c0a00020df00e0036b61178812c68c18198b976757817e8b2, 0x5304ca2e11e75a806b00000600d6e502588d74100334b22a4338557430dd0f600e06b7066e84004050df31581400205e66181d09e7b34647226fc1f50a009c36b38c4356de43e6e66f53f67181174c816184185e1ce1e74ca4ea2ec09352705e, 0x65d3462f18314cb53025d0ea50749e61e11b06b0008818ab8ad8b384185e4518648b24888b18b502585588d8af3828ae4496cc8a911c00d6e574142c00642b42375000367f06b2fa46646d24230022275861e06b00085e45100d6e5025741003, 0x2080f01d54c87515f12e105387b5ab11700084185e4518648816cc8ab8ad8b28b68b78b348844902574100334609e4ca1e74c849c0e00df00034665d0ea4a849e61e11b09e00084185e4518648816cc8ab8ad8b28b68b78b348811c02500306b, 0xd02585588d4230d511c6e574142c00642b7506e906b0ae0df1170ea2fa4662428a614e12b49c49e1e70df00000367f02588d0060ae8798818ab8a98ad8ae84185e4494518b26cc8b18648b68b78b800d6e574185542c42b7504ca1b711b1e7, 0x3d28b34888af8ae8a900d02574685588d4230d511c00642b6e96e574142c2060032fa46646d2423008a675875114e12b61e3053c82220fd05063b05000045505005000084185e4518648816cc8ab8ad8b28b68b78b34888b18b58af8ae4498a9, 0x31a26663c86220e05a81a200000615c87900367f0257411a50fd1808c060702c4587f31d50fe5790ba3631a20008b030b18000002588d7410035a862b62217e0005aa62d1b70ea0008e684185e4518648816cc8ab8ad8b28b68b74498b18b5, 0x8af38200d4230d511c00642b8e96e574142c75000367f0500ea17e2e11a22181a200000d6e502505e74685517e2e120f8b274142c00688d42b7506e970790f7b700315c7171a20d40537512101f32157b31a20006d17af02588d746206855741, 0x8b100d4230d500642b8e96e97074326e58888482e121e1c38046410fd18080d0498c00ba4343027254663fd08839d54a1b70006cd08808800002505e7460df88a8e68818ab8a98ad8ae84185e4494518b26cc8b18648b68b78b88b53d285588d, 0x42b4238e900d6e574185542c15c7178798e67af8b20d570740190f1607506e94320fd1808c00ba4340537257514101c41f36fe0ba0003fc41641b6e71c400002588d8e67af8557418bc83d22e88a8818ab8ad8b384185e4518648b24888af382, 0x74685574188d8b311d8b220643224b8c21556090491ce00002574174685500688d42b4237071a54d234665d8e66d17af8b58ae8ad00d0d511c6e542c7502060032188790ba3c87811a680414e3d63de25d8a66195b589110910900000602588d, 0x8af8b18648b28b38b58b64883d28b78508b80df8e688a7af6d18bc83d22e1a234565d3464d21b71092fa46646d2423008a675875114e61e8213c86dd0ba4341ce2227258522668843fd0881de1e33490ba0007ac60f1e30008b45201de000025, 0x34636a0354741ba48e1095314ca3ff8ba11b1e520305d17100245f56c83915214355110900021d0a64a80e810900000d02505e74685588d4230d511c00642b7074017416e590f8e91601a56e920643284188185e8a98ab6cc4514495818ad8ae, 0x1d92dd48f30075141b8217243620be2ec52c4c98ba6785eb0a60005788b98b56af47e7677e08c18b27d60060251b511b05d1712228790785f111b0008b97678de85e3cf7e08c18b28b58b15786af47e1662c25858d311c00d02588d74100365d, 0x4a10630007ac83e1a20000060e861e22287907815c1132998760634a10630008aa06306300000367f5788b98b56af47e7677e08c18b27d685e3cf2c28b10257467418551ab8d300d6e542c00688d42b7506e94ca0a60e861e49e2223f3879078, 0x90f00688d42b2064320034237076e97508e90d54011a516011c0ba8b97675788b585e7e01ab6af3cf8c147e8b27d610967f11b0a68e67af6d18fd0fd1802968c002c4347254101c46fe0635aa1d50fe82e2221a287907815c56911309a299876, 0x42b6e542c3ff6f58ba00237320600363a3976710ba82d8391915b56371c30ba00076785e3cf8b98b58b17e08de8d302588d3ff0027af00d6e574142c0035c35a91ec15b1c38d63f33bb5b755848e01353d0ba00000d6e502574105e74685542c, 0xf087958c11300000d0636ea00602588d05e74642b6e574185542c3ff6f58ba8146f87070023738170450038b97678de8b51ab0ba0eb2df2a58222ec17e2023f314c8d687958c1090008b98b56af02505e7467418557671ab57800d6ea00688d, 0x62c86c1800000038d61098818ab8af8ad8b384185e4518648b24886cc8b68b785102505e74685588d38267f00d0636ea00642b6e574142c3ff6f58ba6eb0020453732060e861e1133f317e2e14cb0d487980d57467163834211300084155749f, 0x5542e13f317e11300002505e74685588d10984185e8818ab8af3824494516cc00d0636ea00642b6e574142c3ff6f58ba6eb0020453730031131803f314c7700ae1e75a849c0e011300002588d20685500d6e574100317e8a76662e13973d664f, 0x8873732ec8b24886cc8b68b78518b18b58146f87075c36221e96665b63f329c5541800001098818ab8af8ad8b384185e4518648b24886cc8b68b785102505e74685588d38200d0636ea3ff0020456e574142c00311382d5a94c980d85a1ce63b, 0x8861524a858c6d018000088883121711300002588d00d0636ea3ff0023730031091131c32ec18082d8395b510900002505e74685588d84185e8818ab8af38220600d6ea00642b6e574142c3ff6f58ba0028ad8b34518640031c363b80d671, 0x1a51e30b01651ce24b0918ad56b8ab3612568817d65180450000290b956b5072701e30003d18790bc6de1a502927056b1a500034665d02588d0020060034cb8797818911803d11a50bc1651b70003d10290b956b4a888411a0e80fe56d8921a5, 0x2064320030021636e615c8cf2f14cb6de88625d82d3d11e30290b937305875556b58353049e06b8850de1eb5b306300000d6e502574105e74685542c00688d42b0633736ea8140453ff6f80026eb6f58ba10965d3461131b725d2173638863d1, 0x65d00d6e502574105e74685542c00688d42b0030633ff11e6ea82511c7501091a51714a85080e85815319098b18b50630004ca49e0e81a500000d02588d7410582b34dd04685e3cf10900000634665d11304500d6e502574105e74685542c88d, 0x6de8818c107f7d68b97673d93d53dd8a68b58a047d16664590414e10c44d75559026b23d3425f213d00000611c10c10c00013d10c10c00002588d05e74642300642b85500d6e57af6d11ce11e1e30004346dd1b71ce00043a43f7511b7000346, 0x6313d6ea7af3ff0346f514b8ad8ab2c23615858818c181907f7d68b97673673dd8a68b585e4738a047d01816644d90414e01800034665d02588d05e7464326d200d6e574185542c00642b2064237501e386e03400216314b8ad8cf8ab2c2361, 0x8d38de8b585e7e01ab10c8b16af3cf8c181947e2c28b27d61660b390164545f48085a66f47d0133d13dd53d8bb14b64a0e314b00000d6e502574185542c00688d42b3ff8ba6f506300034604500d6e502574105e74685542c00688d42b206432, 0x11e6ea82511c4341ce1e37506dd14b86e1091a51714a85080e85815319098b18b501800002588d74643285500600d6e51638d115c14b88106b8ab0348ad14b0006fa02588d74643200d6e585516373634665d6d200642b2067410038b9767578, 0x42c75011c10943470740100301867f90f85e7e09091ab8413cf2c68c18de8b557811b3618b24ca0a61a57d661e2ec6fc3f37f92226370a017e0ae85a66f4c30e30a600002588d05e7464320456d200d6e574185542c00642b00365d346018063, 0x21d06b00000d6e502574105e74685542c00688d42b4237504320456d21e300301867f3ff86e11e11c1090a67674dd84106b1b41710f08791175f10e887d5740a600005e02500d6e500688d74642b4320456d24233ff85511e1ce7361e386e741, 0x6d00b95903f314c90b23b82d20b0e81090007e08c18b285e8413cf3617d600311b2224ca61e10900000d6e502574185542c00688d42b42375000367f11c06b8b976757811b1618b585e7e01ab4ca6af3cf5858c15a847e2c28b22dd7d648f222, 0x8b23821271090000a600602588d04505e74643200d6e58551638cf6de15c74142c42b4237506e900301867f20606b11e8ba1097678818ab8ad8af8b238212706b00000d75502588d00200385e7e09098413cf8c18de8b53618b28b1166109072, 0x8b11c71660e382d1ec5535c37f985a2f911b00006b00602588d05e74642b4236e94320456d21e300301867f20685500d75511e8ba10985e7e08413cf8bf8c136107f8b27d63d93d53dd62a61e1d511700002588d2064328557678818ab8ad8af, 0xe02e114b8bb2186228320c60580c60008ac14b14b0005a26bb5dd14b00002588d74620685500317e0e08bb88785a5dd62c12700011c00615c02588d42300367f42b43285500d6e574185e7e09091ab10c8413cf8bf8c18de8b511b36117e8b2, 0x16315c8cf6de06b11711c11b4514497671098b186407b8418810638b58a04838ab1489003828ad4916fa8b28b33d28b64888b78511273f30c65a86223911b111855406b0001273f38818ab8b111c02588d78274642300642b20685500d6e5741, 0x602588d05e74642b43285500d6e574100304501806b3736ea8148177af3ff0636f800216310970715c85e9091ab8418b50ba2df2ec82217e2028bf14c01800001802588d05e7464320456d200d6e574185542c00642b2060031e30a6002, 0x362b3dd47d64506b11e6ea10c06b0007e08c18b285e8413cf3617d62c202505e74688d0037418551ab0186b662b3dd47d0063d90029098de81900d6e542c2060631c647410444d2404806c580d6716360d306b00088d22e164737782443045, 0x8551638cf6de00285e8419098de3cf7e08c18b28b58b13611662c28d38197411ab42c42b20611e6ea14890010c6fa45f0b390148085a0138bb07b0007e08c18b285e8413cf3617d62c29098b58de02505e7467418551ab0186b600688d42b00d, 0x3cf7e08c18b28b58b13611667d62c25788192c602505e7467418551ab0186b600d6e542c00688d42b2064320030021636f50018cf6de06b0e307b06307f9043d93dd12847d44d2404806c580d6716370d306b00000602588d05e74643200d6e5, 0x11c4341e37077507367246dd86e4013fb0ec5317587510e82ec61e8216374a81606fc66f7f940d4100a662b52706806b00085e8419098de3cf7e08c18b28b58b136116681902588d2064327410e32dd1bb4680b639e7330a600085e8419098de, 0x2ec0b62886410a600080d6c33970b60003ff2c26b64bb0038e63f40ec7057580f22885af0a60009098b58b185e3cf3612c28418d35787e08c12c602505e7467418551ab0186b665600d6e542c90f00688d42b4320036d206b3ff11e6ea8251ce, 0x88d7462060fd2300ba00000602588d05e74642b06b8553ff8258e900d6e574142c7506ea11e11c7e08c18b285e8413cf3617d69098b58b12c28d38de1ab0186b620643200362b6223d93dd3d547d64510c7170a68fd1e30fd7370ec531758822, 0x2c40ba0ec5317587510c68213626dd2ec8bd43452c5a324b0a60000186b685e3cf36102588d00d6ea3d50063d928874162205e7468558f68eb9098b58b17e08c18b21ab4bb6e50030f282141b5ac3625df3711ba5dc6511b12ec64c0c6000025, 0x4743d93dd10447d44d2404806c580980d5dc6711b162c6c20d30ba00006b85e8419098de3cf7e08c18b28b58b13611662c28d302505e7467418551ab0186b600d6e542c90f00688d42b2064320033ff11e6ea82511c7077508e94011600a60e3, 0x11c7418f69098b58b18de85e3cf0186b66566e590f0035310e861e2ec4a852c12407009464c4be9130d300002588d0a60027e08c18b285e8413cf3617d62c29098de81905e7467418551ab0186b64bb00d6e542c2060060037af0631c666615b, 0x64c62c8803ef0b63d511800002505e74685500d88d11e6ea6e50a67418f840190f00642b06b8258e91608216dd43441b7240029098b58b185e3cf3617e00186b620643200307024b64c62c8803ef0b63d511700000d6ea02505e74685588d11e, 0x3fd85e3cf3619097e00186b64bb2061171184d011b0f23493d53e28801170008b44f911b00002505e74685500d88d11e6ea6e50a67418f840190f00642b06b8258e91608216dd4340029098b58b185e3cf3618417e00186b62064320031b1191, 0x82141b6dd7244347254103fd35b0d30881172ec88788580c0c653c62b09a0940e35695a31733496171de09400006b02588d05e74643285500d11e6ea6e50a67418f840190f00642b8258e91608216dd43472500241b72441035b0d308842c6f5, 0x90f00642b8852ee2c853c09a71756910c1736451e66160c600000602588d05e74642b00d6e574185542c0a66f500229606b85e8419098de3cf7e08c18b28b58b13611667d61ab0186b690f2064320038f611e6ea8258f811c2b38e9751401160, 0x2157b30c64321e37250884390023612c28418d37e08c10186b620600385761737f1e662c64d85a2362ff4ae62d24b3d58800d300000d6e502574105e74685542c6e643911c88d0022969098b58b17e08c18b285e3cf2c28418d38de0186b6656, 0x1601ab0d31a273334902c20f7b72157b30c60023612c28418d30186b620600362c64d8803972ff3d562d0d30000a602505e74685500d88d0ba11e6ea09400642b06b8258e97416e590f8f840116042c6e685e3cf0468e66d12108c002c20f7b7, 0x8e94010461608e620f6d11e32108c072521502c0887b30c60d31b10705dd4d04a480e06b0000ba0a605e06b00d6e502574174685542c6e685e3cf88d11e0940468e66d18c000642b6f54326ea1e37253fd4397e08c18b22108258e990f8f8401, 0x5814490186b665600d6e574142c00642b2060033ff17f11e6ea8258fc1096667501ca3d63de47161910423a8a662d2422fa4660700000184bb00d6e502574105e74685542c90f7b700688d42b43285e3cf06b0a60026e60ba11e6ea8258f8094, 0x4711048a62424666b638220666606a6e63d66228b38644884320031b186c08837302f7556de2fa06f64f4d12e102f00086c1b16b64bb1e60b65dc08800006b7678818ab8ad8b34518648b248802505e74685588d8af3828ae6cc8a98b18b5841, 0x6f51821096661ca6223d606a4711048a626a24202f62c80d23663b8888482e14cf5af03e7240493994ff6c462d05005000006b7678818ab8a98ad8ae8418af4518b18b58b26cc44901800602588d05e74642b00d6e574185542c6f51821091ca, 0x1821096661ca6224711048a626a2424660020501c388563b5f280980d29c5dc6c11b105000006b7678818a98414495816cc8ab8ae4518ad8b28b18b53d285002505e74685588d8af3828b38640186b66564bb00d6e574142c00642b2060036e6, 0x42b2060036f563b18280980d1096666711ca6224715dc1041938a616524229c46607000006b7678818a98414495816cc8ab8ae4518ad8b28b18b53d285002505e74685588d8af3828b38640186b66564bb00d6e574142c00642b2060030706f5, 0x3825810186b665600d6e574142c00642b2068850703ff17f1c811e8256666d16e72b37506223d63de43f0886150700001c302505e74685588d06b7678818ab8af3828ad8b38b28ae6cc8a94518b18b58418644490186b64bb00d6e574142c006, 0x85002505e74685588d8af3820186b665600d6e574142c00642b2063ff17f1c811e6ea8256666d16e72b37506223d63de43f0886196dd61527105000005006b7678818ab8a98ad8ae8414494518b26cc8b18648b68b78b802505e74685588d8af, 0x6564bb00d6e574142c00642b2060030700506f502f18262c10966680d2361ca62206a3de63b4718482e11044cf5af8a603e26a72404939f4ff6158e67af02f00005006b7678818ab8a98ad8ae8414494518b26cc8b18648b68b78b85818b53d2, 0x5e74642b00d6e574185542c3ff6f57af43204502f0188818c18b97678b21c647436a04900002505e74685500d88d11e6ea43403e00006b7678818a98414495816cc8ab8ae4518ad8b28b18b53d285002505e74685588d8af3828b38640186b6, 0x8b78b80508f611e6ea8258fc4d28eb4107071ca4014715d31042428a606b0007af3661c947105000002588d05e74643204502f01800d6e574185542c00642b43c03e7af3ff6f51630498ab7e08ad4518b23668b14718b51ca03e00000602588d, 0x74643204502f34601865685500d74100302c03e6d206b7e09098c10498b503511e6ea8b111c53161e0e84a803e00002588d05e7464326d272504502f3450184bb00642b85500d7414514497678b18648418818b58a98ab6cc8ad8ae8af8b28b6, 0x85e3cf2c28418d37e08c143204502f90f00303513f0ec41b75103500003e02588d05e74643204502f00d6e574185542c00642b0036d215506b85e7e09098413cf8c10498b58d32c203511e6ea8256dd8b111c75043f0ec75104900002588d05e, 0x6e502574105e74685542c00688d42b8257506ea11e11c9098b58b185e3cf2c28418d37e043204502f3460186560030ec5312b361e0e84a806b00005e00d6e500602588d74642b0496ea85582511e1ce72474142c7507071e311c8fc9098b58b1, 0x1300085e8419098de3cf7e08c18b23618b58b11667d62c28d381904903e02588d05e74643204502f0186b600642b20685500d6e574100311e6ea8251ce6dd03506b13d0fd1636de07b10c6fa0e364545f0b347d4803dd01364a53d01300000d, 0x4502f3463450186b66564bb20600600d6e57af3ff0633660500341636de1a18532668a621780414e81288658319356741832717003500002588d05e74643204502f01800d6e574185542c00642b7e09098c18198b20137af3ff1c66f5474367, 0x8ae8af8b23d23828b68508b78b803511e6ea8fc6dd11c1e31820341c85086de2616fa5e85f23d462216e5dc0130000137678818ab8af8ad8b34518648b24886cc8b68b78518a98ae8414498b18b85818b53d285002505e74685588d38203e432]
private def sub_c_0_7 : List Nat := [0x17101800034665d0033d118888702f0000257410137c93ff08700d6e588111174690f1200c40df3f470c7bb01800000d02588d74105e7468554322060184bb6566b604502f34534603e0490134514497675818b18648418818b58a98ab6cc8ad, 0x8310340005810137c93ff5034d816e0340000133fe0d002f00065d7678818ab8a98ad8ae8414494518b26cc8b18648b68b78b85810137c93ff00600d02588d7410870341c81110fc8f674604580642b0186d20d06ed6e91a343b02f0bb11f508, 0x6cc8b18b53d25810137c93ff00600d6e502588d7410030fc33c4330457466d142b02f6f603443f6b628a1a61133c806a1920e00be52750388503400000602588d74143374642b0186d10fc04534665d4518b100d6e50036f643f0340be1922f1, 0x4518b26cc8b18648b68b78b85818b53d28500137c93ff00600d6e502588d7410030348557430dd74683000e22a1084d40171f450044f4bb28a5af2663fe0a211382221787935687d5308290a401700001834665d7678418818ab4514498ad8b2, 0x7534b4331f47436cf36400e4288176e71f643f4045e20827b34991d66ff0344f281851a50f25201700002501308a88d74143336474300e8174998557c93ff00d6ed1200a90862140bf3f16d303400034665d3457678818ab8a98ad8ae841449, 0x81586e6ed07520f34b22a4331f47436cf3644286e71f643f4045e27b31d66ff0344f28184bb51a17e2330180007678818ab8a98ad8ae8414494518b26cc8b18648b68b78b85818b53d28500137c93ff00d6e502588d74101820f01708a01c6ed, 0x600d6e502588d74100382a4bb10874685542b11d90f8f602f8066e913e1a38fb7bb1db4dd7700cb3f355017e2e10d41920530350000177678818ab8a98ad8ae8414494518b26cc8b18648b68b78b85810137c93ff00d6e502588d74108a01c, 0x1bc3de03e0763e250861527003e0000257417678816cc6b601788d8ab8ad8b343374611d33c01328a6663de62265645102f7c93ff8f680600642b6e91a30fc04558100d08861961527003e0000180177678818ab8ad8b34518b10137c93ff120, 0x42b45102f0180178b100d6e500317e2e119205362e5ab87b04900045102f0257410137c93ff8f680600688d43374642b6e91a37678818ab8ad8b311d0fc04533c0180178a98ae8414498b26cc8b18648b68b78b858100d6e56566b628a1c8666, 0x257410137c93ff8f680600688d43374642b6e91a30500496fb3f30187678818ab8ad8b18b544900d6e50e02e11920ae05349c5ab1e987b4dd07605e45c0530002127f391205e0001d561e05000002574188d7678818ab8ad8b343374611d006, 0x43302f74642b6e913e6f87bb03e0176f67193f401700045102f0257410137c93ff8f680600688d43374642b6e91a37678818ab8ad8b311d0180176cc8b18b500d0030493f36fb3b20500535a81e94dd77007687b05e45c01700000301745102f, 0x1f602f0000350187678818ab8a98ad8ae8414494518b26cc8b18648b68b78b80137c93ff00d6e502588d7410030178557430877468304222b142820f6e722a1f444f70c1f63f14047b31d66ff4f22140a90170004510131207c900602588d741, 0x137c93ff00d02588d0034518b10180176ed3fe03585574374683022a44f0170000137c93ff00d6e502588d74143374690f1cd8fb13e03500000d6e502574101702f43390f7460170000137c93ff02588d7418557430877462b142820f6e75e2, 0x9098b58b17e08c185e3cf0137c93ff12000600d6e502588d7410038557430dd0876cf74683000e20f47522a52808a01c8156ed36402f42242870c6e77bb08143f4047b31d66ff03454419b80e0f28224bb8eb4a01b480a2b74cd5ad04e00e000, 0x137c93ff0036d11bc07c43a52c2b32ec10e53190602f00002574100e43374601704333c0fc85e8419098de3cf7e08c18b23618b58b11667d62c28d30137c988d08a01c81586e07f8fd3dd65d34603347d90448014e22444d1fa26b018000017, 0x3533c0177e08c18b285e8413cf3617d69098b58b12c20137c93ff88d00352c0838878852ec07d08b4b503447d3f38a726b07f6560684ff03e00065d3464a703400002500e0fc6d201874100d6e543374690f00688d42b0450350179098b58b1, 0x43f7243fb7ce7c04961546fa0490b390107d08b48023747d22426b04a03e0008ac60e04a0000040490490008ac04904900000a7e676276476676c75e76584274a43f69423639b04a50623f85d83a4db04900044d01802574100e4337460fc045, 0x1243163fb4be0687ce29204900000e0352b302f0250fc6d201874100d6e543374690f00688d42b0170430137c93ff8f633c7e08c18b285e8413cf3617d62c28d39098de8195857ca12011c04e9060bb70c43b7bb7cc7bc55020047410444d03e, 0x3fb64540d3f82037336fa0b390148066f2dd5272020ae1c704900000e0352b300d0179098b58b10030137c93ff0185310e80250fc0452ec7416e543374690f0438f685e3cf3618de7e07ca12088d13e2df3017bb7cc48e55091343f4b77243f3, 0x40d73303e00000e0352b30250fc04500d0179098b58b10030137c93ff01803e5312ec82281702f6d27416e543374690f00688d42b04342c33c7e08c18b285e8413cf3617d62c28de8190497076e97509107511b707d08b70c82172447d1606fc, 0x4b76ff1240964be02f00002f02500e0fc6d201874100d6e543374690f00688d42b04501704303533c9098b58b17e08c18b20137c93ff7ca1200032b303e5312ec04952c66f07c8c29017240293fb56972f5507ce41b7cc13e70c7076e91603f8, 0x4b74743f33463163a917e6366228eb80d3713e75d703e00001802574100e00d6e543374690f00688d42b0350137c93ff8f642c0fc0179098b58b18de85e3cf7e00036d202f03e0460cb43a7047505317243f413e0eb3014166f848e71991341b, 0x8f68061a30fc0452ec00d6e590f13e0038eb1d19145b304600001302f3fe0257417c93ff00e8f680600688d43374642b6e91a38170180fc0450170430359098b58b17e08c18b285e3cf3618de84100d0035318222ec0e82df30120248e913014, 0x43374642b01302f3fe6e90179098b52df00d6e57c93ff8f68061a38220fc0452ec7e08b103530148e8338172028c103e04e00380d3715d71b43e76c66228e415164804600000602588d74100e43374642b01302f3fe6e90179098b52df7c93ff, 0x1312002588d74100e00d6e543374690f00642b02f3fe6e913e7bb0187c93ff0c43f404900001302f3fe0257417c93ff00e8f680600688d43374642b6e91a30fc0450170439098b50038222ec2df04664163634504600004600e00602588d741, 0x2f3fe0257417c93ff00e8f680600688d43374642b6e91a38170180fc0450170430359098b58b17e08c18b285e3cf3618418d38de00d0030cb5318223002ec0e82df48e2029130144b74743f33463163a917e6366228eb80d3713e75d704a000, 0xe43388d00d6e574690f00642b01302f3fe6e913e6f80187c93ff8f60177e08c18b285e8413cf3617d605325d1a051845805300002574100e43388d00d6e574690f00642b01302f3fe6e913e6f80187c93ff8f60179094e04f08eb053000013, 0x8855a303414e8fd4b528a3f38a70030008b02a105300000602588d74100e43374642b01302f3fe6e90350fc7c93ff8f68061a30177e00180496d100d6e51bc1777254171cb12090f13e7bb04a5506f80be05309a09170172e41b04a000025741, 0x8c78c610a8a38a52ad3df2d410348e3e800600000302574188d00d6e50060137c93ff01785e7e09098413cf8c18de8b53618b28b116600e0fc33c4338f603504304574680642b01802f3fe6e91a303e04e0460496d11bc17704a08352c053887, 0x8c70460000035e30430000030357688c976b6013df10a28e2e08a347b84317947a46512103e00076803503500075b76a03500000302502f0008444610250000032a70180000033df01700000364b01300000360100e0000036d400d00000364b, 0x7dc76276476176c75e76d40f76e1dd4514494e584f2ae1da45476386d7867f405908084d48021f4764638540760000038160750000038a50700000038a306b0000032e006300000310a0530000038c604e00000389804a0000032ad049000003, 0x80671a2b370a40e80170940f7dc76d76135076275e76c76409b0a80768417df2041dc08044c4544e847764e4942ae1837e105945147e4844861b57d61aa07b4734743a401466b48e22d2cf51253780f07c0001043a644d66b17222d5ed07b000, 0x76575e7e67e87643597e376c40f84184a7e48027f17f249505707f47237a3ae68808300076575e7e67e87647e376c84a7f17f24950578418020b440f38537968107f00075c31c07d00001075744675842472243843637305872741173374078e, 0x73b7b83f03f46e86e743f0837dc76d76135076275e76c76409b0d10a80768417df2041dc08044c4544e847764e4942ae1837e105945147e4844861b51aa07b47401448e3072cf53f01400076575e7e307d7e67e80837ff4526910ee7f8083000, 0x7f11a41f72048021dc07f7f27fb44b46847347247805710737a4606810ef85732d38646159456872522312e88785a39659d5c02982b563600500001075744675842472243843637305872741173374078e80671a2b370a40e80170940f4046ce, 0x76575e7e67e36910ee7f801400001075707c76575e7e37e67e80054526910ee7f800500007c76575e7e67e87640107574467584247224384363730587274117330b47e376c74078e80671a2b370a07d01440672680170940f89b00584c7ff, 0x32b07b00023a23c75807600000a76575e7e67e87647e376c4527f17f24950574781a444b4537f08287fb84c8027ff07d40e40f7f84911ba47137a10624510744e4600ef46122127f47c3c75ed1685d485780855b0db12e5b95658471ea5ae059, 0x2048021dc1b57f27fb82845344b4784950570592fe0f422622346046183416246844e37924347c3c766b07638b37d5ed68116807b0235d47251f82eb4f806e07c5ac5af0d81ad55d63210f00500000a80e84755d5680db85a6593cd07c00075c, 0x4120050100593280050005e44de0590002b64df0100008440050050007570104462b342405874078e80670a70980140400572440c75872243843637372741173372671a40e40f89b76575e7e307d7e676c7e876401445284c7ff7f17f01a405d, 0x73a8237237d24344157cf73d7294280590000030091425840b019000f18d0d937375780171a0cf91044575570a4460718a45501d03f443f6d10410000030091425840b019000f18d0d975780171a4460c87092b37583f470a0414380713f0733, 0x43108060164b34a0832ad0870882c108a0002b65410880005e44ee0870001fe15608300000337375507c8c859e3288ca8a38c58cd16d8ce07f08000084467a07f0001ac16b07c0007277297a841c71b05d05d00005d7a105d00000a7a605d000, 0x75f0d709400000380140f8a409871a60164b34a0832ad0870882c108b00000371a8010091425840b01907ca7cc1207bc00f18d0d937375765665d0056e57557080414452b30590985e240f91070b1d020f8a408e05d2ef7be41572443a43f0f7, 0x91070b1d020f8a408e05d2ef7be41572443a43f0f743108b8c859e8c93288ca0960808a38c509a8c78034728cc8cd09b2458880a20800002b650d0a20005e454009b0008447fc09a0008c88a38cd8ce59e8c53a70940960005ca844094094000, 0x8ce8c553437937a49a49b0a60050008cb0a60a60007dc76540e07d3c76b30a60001ac5ca3590a40005ca08b08b00075f32008b00000308a71a8010091425840b01907ca7cc1207bc00f18d0d93737576e575570804107c4452b30590985e240f, 0x8cb6aa08a00000305c05a8c96c864b8da5e38c648010a8168a38a50800000030091425840b019000f18d0d975780171a08a0804460560055507092b36b628a08b40f3f470a0713f01d06e86d10a443f58678134680487f5028a38288d98cd10a, 0x5507092b37583f470a4386e33f043f6e80a40a865d0a90560000030a98a38cd08a8ce33386586c35a8f20a90000038a55028ce33386586c0a98f20a90008cb6800a900008001c0a85860a800000322b01c34603372a80487f50208a8a30a8000, 0x7557080414452b30595e240f91070b1d08a408e05d7be08541572443f0a88c932809a8c709b0a98480050005e45380a900000340f09834a0870a882a0a80005e44e60a800000300900f14258418d0b019000508022b01c75700880171a446056, 0x5ca1940a80007c980171a1bd1be84105d0008ec05905900004281188c0590002161a90560000122931960410000050088483722bd28982282d8396b65b500900000380171a75737300900f1420d95840b01901207ca7bc7cc0050810566e5, 0x84159e28110a64b2a78a35e38c78a50ba81655e4806440da0665ac4cc03837a4700380001be1c06e10ba00000300800583982d1528868a480171a7c93f028a05d3f416755e0b36d14056d20b41362ea0b30001ac1950b40000030a81353df0b3, 0x815e23d0410598a400f80171a88688785a5dd1528f047f82d7aa6130b36d66ce4060385e90bb8c764b8c872c0696d84a64040fd0240380000036ce8c60ba8416e017f0ac0bb0001ac1810ba00000371a40600800583982d4bb8a4801191481, 0x4128800903859547f1b181104271e4bb05910f00f71a6d66ce4060698c63280bb84110a2e064b1678a31f15e324b8a50244a74a481608664306900000310f8c78da64b8c88c98a306d8d94a464206406900000300900571e4bb14001b288056, 0x5951c211014182b1e40697c93f005d0b33f455e0bb0be2ea0c40db5ac0380000038c78da46d8c564b8ca37a3794720c40002b64530be0000038c60bb2816d212f40c6d10bb0001ac18f0bb0006566b628a5e80b300000300800515e14001b23d, 0xf8018c78da0c464b46d8c88c98a33b18d966a07d23688516e6335b006d1877210b30008ec00f05904281118764207d0001ac07d0690006b60050088d28e18d026f0560000038a400900515e14000880171a71e01b0414bb23d288056038575, 0x3b20be05904281182a8181db6321461ad49c8dd06a1b10c68f10290b30007c95f056b30c30d3b50c60000038a581648023688516e6335b006f6441891e10bb0be0008446ab0bb0000030080560096fb8ec00515e3f36b67c90803d171a0698a4, 0x57264b07d8c88d98a304200000359e10a5526d464b2a78a37685e38438980be36022022348b0c60002b61330be0000030080560096fb8ec3f36b68018a440f71a06900515e00f7c91200807bc3d10b38c632884110a2e064b8a35e38a5816480, 0x4288423688516e27063388e8a23e216a07d25761f3c48c960164b5e38c78c610a2e08a31f18a50248163b248003800076857607d00000300f6ce0080560096fb8ec3f36b600515e05904281182a8181db8e36321461ad8dd0c68c61918c78da, 0x8446a30d00005ca1ac3530cb00000322b6d342e7c908608573372741c0c60008014084440a36e33f40b300044080171a6d66ce0fa42e0ac8a44063f46d84056d27258990ac00000300900515e14000f00880171a0383f36fb0560b36d66ce, 0xd30001ac0da0da00000a0da0da00019e1761b85eb0da0000030a37b220f8a400515e80159e8c93288ca8c57e509a8c780309b5860d80d80001ac2aa0d80000030cb0d05ea8a323810a0d16688c58c64298c76d964b8038ca0d30008cb6a60d1, 0xc64cc0d16e33f48a472008309a00000308309a6018c90830007c980143f5500d14370d100000300501b7c900f80171a5500d340f71d8fb1570cb4290d00d18a30d100000380155000501b15e0a38a47b220f0d36ed7060d864b34a0878c70da, 0x4066d240573f72944443f73e55080542c4378fb0cb4167324158270c66b63f32f11c24a649c16a0c600000515e14000871e01b28a23d6a25ea1012381676683460c60000034400cf00f00580171a7c901c08122b0806d371e28942e4bb05d0b3, 0x711574046d143f40c5504378fb0cb0d14310d871e01b28a5ea61e23866855a3464a93638920710000036b63f32f154f3bc0d33280d80002b64e30d30007261370d100000371a00f0ac71d3f00a309a7c94400cf00515e80142e6d37263f8721, 0x54f0c63d114c89134a3c28c88c98a306e3b18cd63137062602629b56c6590e807100000515e71e05d0c60d14a90122931960d800088825d4ce0d100083154f4ce0c600000300f0ac09a7c94400cf00515e14080171a20f5e20a371d40e3f00c6, 0x42e74672d7db41983d7290db0006e07318990da0001977280c600071a09a71d3f04066e00ac00080171a40f7203f12586d309a0000030cf00515e14000f00880171a0ac7c909a0713f42ef0a38a472009808308e0d86b63f32f1363831886, 0x18a4e70e30001ac2ab0e00000030db0a92ad0df0002b65390db0001fe0a50a50000c67293fb0ac00043a42573f0710000087db00f00581780171a0716956cf83803702442e0ac11643d72641c4190c60da4068ed6ea88b3fb0db42d425550037, 0x3f36fb3d40eb3458d48038ec0ec3d10bc0ec0000030986b63f32f183154f0d34ce32834a0ec0008446760eb00000380171d40f72071a08309800900515e00882d1b116e8391d25e94cc0e38378188e35720e30005ca2b61ac0e30e30001a4330, 0x15e14043c1df8ed7066ea07155042d0ac4200a50db0df2ad0e064b46d8c83288ca8c58a38cd0e30ec71e01b6ad4bb2887358f00710000038ce80171d5e220f00f0087db09a6d64020242ef0fa6ce00581711671a40f7202586d308300915e6b6, 0x6ea8cd4118ce0ac3f30e31013400ec07f7780710008cb6be0ec0000030eb3d40e300000300515e14000801b5860b61010eb0ac0001fe0a70a700000380171d5e220f00f0087db09a6d64020242ef6ce00581711671a40f720258726083098009, 0x54f4cb3c20ac49c4a616a0ac0001fe0ad0ac00000371d0087db71a80140f7202580835e220f09803700900515e14000f81709a7266d61166ce0fa4020242ef0716e00da8990a70db0df2ad0e03fb41b64b46d0c65508c83288ca8c54138a3803, 0xd80bd0ce0a14a77271520647be0a50a08c93fb7347747730ad3df43f1580f85500c60df0370005ca3430df00084458d0c600077c74d0ad0000037c90860857337270a70850000037c900900515e0086b63f36fb0800568ec3d10bd2f18311c2, 0x23688516e27063388e8a23e216a07d25761f3c43b23b46c810a8da8c606400000303700900515e1400087db00f81780171a71d0985e240f20f7200832580718754037c91209103f16cf2ef7bc0b30ac71e01b4bb05d23d2884cc041167059085, 0x3f36fb0568ec0647c909a0802ef4033d16cf0b80718a282d8396254dc49e1a502755f02700014082b1e44dc49e1a587955f0710000030566fb3f300581703803770377377571d0087db71a80140f72025800915e14000f6ce8750421396d3884, 0x4a40a702700000300502771e4bb03871d0087db71a80140f72025881703770377308309800914000f09a3f128a05d4034cc6cf4080850d88790cd50208a8a305d00000300581703803770377380171d40f7205e220f6e500915e1400087db6b6, 0x84459405d0005ca30e0380001671016a23403426eb03700000300900515e1400087db00f81780171a03871d0375e240f70320f72077325877502771e01b0414bb23d28805910f05d6d66ce8751390fa4025962ef73e1670291014811df3cb0da, 0x380090000030277af6610a38010b040b3ff0244047243f908b00f7c96ce00581711671d00915e14000871e01b0414bb23d28805910f03772c0386d464b3df2a728c03e8c72ad19629a8c610a8a38a53663e847048e23e2d42e405d13a01b000, 0x42742f70c7057bb40400f0008557460ed1000b100f00000300500880171a00f14015e0090277af3ff6610b07c90240a340b6ce40472401b3f36fb05604288423688516e2705b063388e8a282a8188e33e216a07d25761f3c48c960118e56a571, 0x8053f36b688d71a6d016c3424a813b15249d59c82414514302714703712d5548c68c704164b1eb8ca5580420002b64d60410008cb59b0370008445a00270001ac82601b00088d3648557467433ff0242967c966100f81711646e0dd6eb6f40c0, 0x6b600511a1b449e0560b98cc4ff26a26476857a0590001fe0770560000030058177c91160097418ff16301b42c6e63f36b600888416e2700425f111a5794a88860b949d04200000300800527016e8177c91160097418ff16344770701b42c6e6, 0x11616344770704205988d42301b3f300871a0640298240b94a813b0e80fe15255a0275f116c59c14514736003712d57726a2860710770002b65010710000058171163f36b600988d0083d14ff88615257926676857a06400000300988d4233f3, 0x8177c91160097418ff16344770701b42c6e68056fb3f36b600880104205907717161e25e23855a07d3d14ff8865dd1522625f057b3421345970420006fb3f36b60050080290b95f049e5dd13b57207d0000037c90097418058ff42c6e6005817, 0x11608b40440040e8ff42c1637467246e644701b3f90386f508c04215a7eb65d3ec67f05005907702982407d0851b424e5f18cc0f08d76018c904200084460c0850003f36b64c949d88707700065d15a3f36b600500882d839770059000003005, 0x428f68f985574374640046e40447571d6e47b207d0dd20f42f2ef89e6f404200088d74180171a0a38a47207056614026f84018f974308e4281167060dd07d0000036b600988d74100581700880171a7af3ff6618770b089e7c90a371d00f40b, 0x1401400000380171a2967bc00988d7418f98f674340071d4088557464756de7c44967bf7c000581746e6ea6eb0c840407d42f6e40dd6f43c68407266d30987200837b28db8a10898c62738c70a933782209a00000300988d74100581780171a, 0xc809a0a015a1130ac33753b01487949e55f0a00000e861e4a80ac00000309a0097418f68558f974647588d00581771a74340046e6ea6eb0c880140407d3c671d4080987200833f36b60081a501483964b3378c98ca2ec32f5b42fc0a0000844, 0x15a3f36b61130ac53b87955f4a849e1710d80000038a105f8c58c68cd8c78ce8d464b3120b18ca3954720b300084481f0b10000030097418f685574600581780140407d3c688d71a74340071d0987200838f947546e6e46ea0423f36b66eb, 0xc90c900000315a0a00097418f685574600581780140407d3c642f8f947588d71a74340046e6e40dd8406d371d0987200837b28db0423f30d88a105c05f8c58c67e58cd8c78ce3370b161e0da4800b10001ac0da0da0000e856c2a42a274f0da, 0x9116570ee0003f300500807782d16e8390594a78370da0000030097410428f674385574688d8db71a40071d8014047b28f98406d30a00b300581707d42f47546e6e46ea6b60080b10c90b80c80d87500cd0b100015a0123d12f18860d80001fe, 0x1710ee3100bd14c25d5135072498cc8a33b48438a591222c0a00000030053f36b60b10097410428f674385574688d8db71a40071d8014047b28f98406d30a00b347581746e6ea0da0b81a51b420f7267200836fb3fd31359e10a64b3b43be2ad, 0x80d0517813aa2f15c70590420008cb68a0ee00000364b8c78c62a737a3744700b20001fe0b20b10000030426fb3f36b600988d74100581780171a8f68f98557437468db40046e40447571d8406ea7b27200830986d30a00b30b10da0b81a51b4, 0x8ca0a622346047c0250ef1624803112430420008cb6b30590000030a000581700974188d71a66171d4007438010a340474619f42c3ff42e6f508c7c91167af3f516301b40e08b8770423f36b60088d78a38c98a564b2a78ce8c78c60b20ee363, 0x8a58c88ce0510b20ee0a00000036b600988d74100581780171a0a07af3ff6617c90a371d11608b40440040e3f57467430b119f42e42c1636f501b08c0428cc8d98cd10a0598ce8c58c67e53b38a58c78da2ea04149182864b47e4841f00f4226, 0x72008e1160428406d364b8c78c68a190b0ae10a8a38a574346e5e220f87d87b3f30080bd0510da15a28c11321789188406406400000304200988d74180171a40040e8a406974317c4048f66e57467af3ff42c42e3f58a86f46f501b08c90b079, 0x2ef0b30420000030058170098017410a071d4028556618f940f72008e1168406d374371a6f807d4305e220f04287d3f364b8c72ad8c610a8a18a390b8790646f389e3be3e648e2d406400000300988d0058178017410a071d4028556618f940f, 0x359e8c58ca32839539447209a00000300988d74100581780171a3ff66108c0a371d40440074674319f42e42c6f506400000300988d74100581780171a0420a071d6615e240f4028f920f7208557438406f808e8db6d31160648c907890b09a, 0x8f68f985574374640046e40447571d6e47b207d0dd20f42f0a00da0000038c88a38cd8ce00988d74100581780171a0648f68f98557437468db40040447584007d6d342f8d409a3120a64300b30008557460a039a0a600000389e2ef6f40a0000, 0x988d74100581700880171a0da7af3ff6618770b072c89e7c90a371d00f40b11608b4040c44008058ff72404142c1633f90381eb1ae18c6e601b0f280934582e1e65cb6851b43422886b433300f0008446810f200000988d74100581780171a, 0x8c959e7e58cd8ce1e004200865d34607180426426a8841807685770fa0000030058173ff7c911600988d71a66171d4007430a37af3f574180140474619f16301b42e40e08b8c88a38c93d93c00590f70000030b38c88a38cd8ce3288c959e042, 0x59e7e58cd8ce1e004200866623538b07110065615a6783428a76992ec86c3e22740b61030008446861000000030058173ff7c911600988d71a66171d4007430a37af3f574180140474619f16301b40e42e7070b187700f0b38c88a38cc3288c7, 0x71d40b08b4040c440040e3f572474617c3f90b10f70fa10318c16c0411004bb1c61bf82e5d40b00000033ff00988d71a66171d4007437410058178010a340474619f42c6e640e42e7070b117c7af3f53280c408b0b000f0b38c88a38cc8c78c9, 0x47571a40046e6e442a71d7b20b38cc3288c78c959e7e51e02ea8c58ca0426f41034721063112688040a28791040008445ca8201030000033370ac0fa0008447fa0f70000030b38c88a38cd8ce32859e00988d74100580171a7af3ff6610b00a3, 0x10933d28400f0000031084a987d3638318864a73d123616e27023d4bb5b05078220730c88a58c881604c64b6475e31090008878854a71080000038c88a38cd8ce0b000988d7418f67438db00f85574609a31234665d00581780140407d42f8f9, 0xb20008cb6080b000000304200988d74100581700880171a8c859e8c93288a332f8c78cc8cd8ce0b300f0b08f68f98557437468db40046e40447509a71d0f76ea6e47b207d31209820f42f3c634565d3460fa0c90b80c86e67503130cd310104, 0x5ae4ff22c0b80f71040005e45140f70005ca33e0b300000300f64b8c78c610a8a38a58ce5e38986d403e2a73df00974100581780171a7466f885519f42e7208f640242c08b7af3ff71d8a83f50b26f401b0ee8823aa4704661062202e40b025a, 0x1095ea10c0001ac19910900000300974143388d8014040a36618a48557208f908e37800581711600f64b5e38c78c610a8a38a58164800da0b304234806a07d3c674343034a09871a08384328e2ad6d403e00811308887980425d882884266891, 0x11600f64b5e38c78c610a8a38a58164800da0b304234806a07d3c674343042f34a09871a0832ad00810401210c3140c90b80c87500cd0881c32e35271040000030097418014048a443374300581707d4307060a36610da00f64b8c70421b4171, 0x581771a74340046e6ea6eb0c880171d4086de8406d30984047206e48db24b0bc5132498cc1118d725203e1170008cb61011100087d36383162e11000011a0e80fe62d10e00000300974143388d8014040a36618a48557208f908e378005817, 0x8431793df04200988d7410058170088014044330b30a38a47b272007d85566109834a20f42f3c68f90da34808e1af06a37810465615a65d6784c83ec05067f10e1104d30e11170b849c1293145820141040000030097418f68558f974647588d, 0x581707d4307062a70081db1b483910910c4f165665d0475c366838a10c0000030097410b243388d1040648014048a48557208f908e37800581707d3c600f0a334a09864b0c801431411700000300f64b5e38c78c610a8a38a58164802e0601, 0x9834a42f4303c68f90da34884008e06a6d372611637808911710c3140c90b87500cd0888481c32e35430050000030097410b24338558014048a41040648f98406d372608900f64b5e38c78c610a8a38a58164800da0b304234806a6011af743, 0x47008300000988d07d00000300f0b306400000f43304200000974100f0000051b000800900080612c78e00800000371a80100800581700974188d04200f64b5e38c72ad8c610a8a38a58164800b24044330b31040a38a472007d083855743064, 0xc90c80dc71270e09711b0001fe0970970000051b012c11800078e8550ed7460ed0000058061170007b27b310c00000f0da1040004044057170da0000090ed0b20000098550a300000974308e00000f00900307d64b8c78c62a7433743395390, 0x28e12111d16f1210005e450412100044460164b11d1ff8c72e08c611f0005e44d911d0001ac5ca33011c00045575c01f01f00011700370511b42d0ed11885588d81709709949970e35b3643f67740c71f56e911b0001fe0990990000036e5703, 0x1170030ed11885574674142f43088d81764b5e38c78c610a8a38a58164800a60a07c928a01c2317af20f3646f36e87b27b371749943f1d63090620976ff2d821472611c0c30bb11f11d1216fb29467812700000364b8c78c610a8a38432e0, 0x7430b36ff2d821411c12d12e85761737c1331340002b77f356e1330008cb6ae12e00084468c12d00011700364b5e38c78c610a8a38a58164800ed1187433c674111b1277122e90c90c70566ea8143ff66101f6d00f51280621290008446b0128, 0x35c1350001fe04f04f00011700342d0ed11874343044888d7410da3c611b7120c770e40071709870601f0c90b31298c859e8c909a8a306013441b1d62147b313520f6ea3137c91290007af3f27b06ff7b37b41350000030058cd8ce118741433, 0x3ff6e80b38c859e8c93288ca09a8a38c57e532f0608c72ea8cc8cd8ce04f1e013441b1d67017b341c20f1032ef46847213631210610702b65d3118271372232834910a23ef87905913900084483613700000413613600084413513600068667a, 0x30bd2170ae2764ff13d0002b64ba13b00000364b5e38c78c610a8a38a58164808ce2e00062a73df6017414337430b31501062d54743f37f91e23484a31af13a0000050030c90c737311874143374343044888d36471709870c40481a6f4082, 0x30c300888d64b8c78c610a8a35e38986d444314114311635d1430000050030088c78c62ad2e922b1421430002b652e1420002f82f548b1410000050030254487414337434306f43ff0b388d2d514913b13d87965615a65d45867f0b0140000, 0xa612401c49d1450000050030500087410b343367f64b5e38c78c610a8a38a58164802e06018431793df11010e57d29912455645c0746e65823ff14f1622d514b00088785a5dd62c1460000050503f38e477082d45c07707405c6e6145000005, 0x10a8a38a56d403e0060252e401647039588d2698ce8550b38170123f33462413f87301430911641451464ff14e27714e0002b64c614e00000300515a65d65605000874143367f45864b5e38c78c610a8a38a581648014567811014610e14b57d, 0x10f6fb28805d14e2b70620008cb68414e0001ac3261400000036d403e11874143374343044888d3647174041270063df3c611b09081a6f40823ff6e843f79141b70121441c13a2e42862691407f914e1270000031187414337432a764b8c78c6]
private def sub_c_0_8 : List Nat := [0x11742d4480ed1187413c67434300da11b7121290620620000030050c73731187414337434304483c688d0c93646f46e87173ff09881a4046ea70c11b13964b0065e38c78c610a8a30568a58168ce48006212802b1098271276ff2d81400bb333, 0x8988c615610a3033068a348b1570002b65351560006ea70c1207bb14f0000030c90c871170d09714e0000d97051294286e81390001170030ed8171187410dd08d4670983ff1381290000fc0d90d90000050d91b012c0d90005ca1ac33f127000, 0x3454d232946878128f68515815c2c788315e0005ca18515c0001170033fb2ef0d90ed11888d42a8557411274406d322b1578c859e3288ca09a8a38c58c78cd8ce31252665d34636810846815828f15b0005e45491580000036d464b5e38c72ad, 0x8c610a8a30560d03f316808015b0006b616116616800088688749f4c982d1660006b63f314c49d82d1610001170050033fb0924092ef0d90ed11888d81774103d42a0440da1278c859e8c93288ca09a8a30618c532f8c78cd8ce04f312526094, 0x1086d322b0d900000364b3df0068c72d50c68c60e111a10a5438a31080d008016a0001170030621390d90ed11874188d03d42a0da40481736446e04414e6ea12056941a49009d02b14f0924096e84286e743e8d12ef2940ce15b38415e64b8c7, 0xa211378125d28489113915b0008445fb1390001170030621270d90ed81711874188d85536446e13940403d42a0da6e804443e4282946e714e6ea8d114f1202ef09940909249056902b0ab3fb09d41a15b37201215a16a32815e8c7707158440, 0x6f30ce4054041f67064286e746e0b38c859e8c93288ca09a8a38c57e532f8c72ea8cc8cd8ce1e015b0c86eb2ef31265d3688d40a246847228410610713731115b00007d00900374342a6f30ce6ea8d112022b2ef49056931252602b65d346329, 0x123467f91464c316a00007d00f00900364b8c78c65e38982ad6d403e2a73df43374303d42a40512f1502e415e23e8314660882ca12f0002b64c115e00000500364b2ad15701215a2b411308815700007d00900f00343374303d42a0da817044, 0x16a6ea8d122b2ef15715700007d00911700f0034330ed74303d42a0da8170446f343e4054043848554406d372641c15b64b5e38c78c610a8a38a58164800062940ce0d91f67064286e746e0b30b80c870d6eb7112ef1578a108934806a12f2d5, 0x16d0002b64ef16a0000030c90ce60164b0068c78c610a2e08a305620c0d06b63f308090b49f0c63638310e80fe63515b00011707d00900f00343374303d42a0da0ed8170446f343e0ce0d94054041f67064286e746e8553844406d372641c15b, 0x4286e70ed8170440da46e0b36f30d90ce43e1570c96ea8d114f1202ef49056902b41a15b8c859e8c93288ca09a8a38c57e532f8c72ea8cc8cd8ce04f1e031252609465d4d232946847278168510610715c31116a13725c25d16d1570002b6517, 0x34330ed8177430b340540403d46e1f642a7060444286e715789e15b6ea0c90c814e38470d6eb71131359e2810060cd12f2d92d50123f334612411015e14e00000f00907d7c94eb15b00011707d00900500f0034337434054041f603d42a706, 0x476e56d30bd17377082d2741c380c08840036470e3f60c77121450003f31241104ac25d67f4a28eb1730006cf72281c7af3f917200089e12739536924112700078b88d22e78216411635d1700000030090401ed23115700000911707d00f005, 0x8164802e08986016d465615a65d45800874188d43342f1720ed14522e1642940027820c31411ff4c917605c14b14500017f0fd4c917600011700500370515a00874143374343085542f88d45865d65664b8c78c610a8a38a52ad0ed1450b80c3, 0x2ec05f5ba87b65264f4400560747501760001170033df2a764b8c78c610a8a32ad48e3e81062e46d403e5e389848b2200ed81778b22e16404588d8557820c31412694432e51702e922b2ba14214200000511700370564b5e38c78c610a8a38a5, 0x4d116e1ff16751916508908617c72f07b0b47320860001ac07b07b0008cb60b17c00000500888d5272170ae0f91771790008861311664a98eb25d4a217700088825d8828840f94a70f90000050030c35e38c78c610a8a38a58164801c380c108, 0x6d403e64b5e38988c78c610a8a348b2203df2a72ad48e3e81062e488d7432692e57411420062d50fb0e10ed8170c314317608611682722b0ab5270860000050030088552e574164b5e38c78c610a8a38a58164802e060117905f3481af06a10d, 0x8a38a58164806011791c380c1082ec05f0895ba34882a82d1af06a4f117900000500300874164b5e38c78c610a8a38a581648060117617905f0893481af06a10d4d151916e17900000500300874111682722b0ab527176000117005003008855, 0x2a764b8c78c610a8a32ad48e3e81062e40062d50fb6d403e5e389848b2200e11490ed8a58ce00874188d85574342f2692e50867261790b80476e517e0bd0260c611a0d06b68a12f10260008cb69617e00000500300874181764b5e38c78c610a, 0x1170050030ed81714570564b8c78c610a8a35e38982ad6d403e2a73df48b48e2203e81062e40262b41b074188d85574342f4302692e52ba1160860c90c875074f0cd3032b108802600000388d6ea3780c73643f67120860001170050031423df, 0x7054305e38982ad0c90c871275082774f0cd3034222b170e0882ca17900000500370564b8c78c610a8a38a58435e38982ad6d403e2a73df2b41b074188d85574342f4301502e40162694662e52ba1160860c90c875074f0cd3032b1088142000, 0x5dc3900860005ca2a90260001170050030ed81714570500664b8c78c610a8a38a58435e38986d403e2a73df2d51490e102622314200874188d85574342f4301502e40162694662e51796e50862e922b13b0bd13d8271760ab21a4ff016000003, 0xb388d14500664b5e38c78c610a8a38a58164806d403e2a73df6010160123f334612411034810e1af55e25d87b5eb02662e0866e56f31790404662d923e2e401600000311780982a0ed11874388d64b8c78c610a8a38a52e02a73ac1fc39c470, 0x6d403e2a73df39023e2e412a15056a26621708c0322410860001170030ed11874142f7434303ff6f488d0027af85564b8c78c610a8a38a58ce8165e32a73663953ac12763b08c1c32e35276360470400001170050037050ed11874343074142f, 0x1273be5ea6682380160001170030057050ed11874142f7434303ff6f48a87af0b385588d64b8c78c610a8a38a58162ad5e36d403e2a73df0403e847048e23e0863052e436312a63b4d25da2380fe56c0400000037af64b8c78c610a8a38a58ce, 0x1450160a60a028a01c2317af20f3646f36e87b27b349943f1d66ff1210c36d37263f12d80160001170037050ed11874343074142f85514564b5e38c78c610a8a38a58164808ce2ad2a70167af3ff6e66f46d00c80ab0746e50400d248e3e8366, 0x866b61611660860001461100f94a965649d49f82d08600011700f00900307d00559e4706ea10a8a38a504c6d40c94337430ed81711642a14e6c44501b44005cc7068eb42801611b7120400001170030ed11885574674170542f43088d817, 0x4330ed8178557430b315b3131166ea17059e28110a42a0c90b80c86d464b2a70068a303e5e38c72d98a58982e48ce28623e3604700be1273690406b64578a11188390cd0af4d336b1e87060400000af0ae8270af0000036b63f38a10d8086118, 0x40036b4401f50cd6d37262093f641c0b77126fc3c642774f71109811b8c67e58c764b8c809a8a38cd8ce31265d3468d411310809b2b42c352704000000309884159e2e01d720c08711b00000315715b0406ea6eb0c804000011700300f07d009, 0x5e44f71800006f538f08c17600000f0094338557436d30e53f612a00011700307d0090ed8178557436eb0dc0c746e70340036b1f56fc0aa00011707d00900f0030054337430ed81715715b11642a89e14e8550b31700407770c746e0aa422703, 0x8cd8ce12d80952b12a00000900300507d00f43374342a0b38c68c764b8c809a8a38cd8ce12d80952b19a16a8eb3d818718700000432d82e80983a4d318700000300584159e28e2e01ff1808181811822561850005e451f1820005e4510181000, 0x80952b04000011700907d00f0034330ed81715715b1160403ff66114e81d7b34640aa0c86e542770506244843f0ab6d000229674342a89e0b371212a0c344036b3846e94996ff17613f4070bf16573009d07b1858c61878c787964b8c809a8a3, 0x7d00f00314e4330ed8178557430b315789e15b11642a0403ff66181d2960026d07b34640aa0c84270ab6e570543f44806212a0c70f51324007060e56ff0c34403fc0c51760bf40709d16573018507b8c61878c787964b8c809a8a38cd8ce12d, 0x304014e4337436e842870542f6f43ff0ed81736446e6ea0b359e28110a0060628a30560d03f30802d515014913b0aa00011700f00900314e4337430406e842870542f6f43ff6f343f0d90ed0a028a01c11f11d121294145839062000009117, 0x8c88a38cc8c97e58cd8ce1e032f82843374309a8ca2ea8c53ff0ed81736446e6ea42a8550b331265d34612105a22b03307e4684723dc10610747c3112211371210000030c30a211311d25d88289127b1391210002b650511d00011707d00900f, 0x6701831b45d782a1eb20d5de18500011707d00f00900304043374342a6e814e42870542f6f43ff6f34400ed81736449946e0c86ea91043b02b0c343f0aa8c612128a01c0d312a1fb82d7481760002b64da12a00011700907d00300f8c68c764b, 0x6f43ff81736446e6ea6f34990b38c68c764b8c809a8a30798cd8ce04f1850a028a01c18720f12a7b21004d27f32b718888236357018500067083a1b47485cb1fb18800075c30818700000300507d8c68c764b8c88a38cd8ce3123454d2781685, 0x900307d43374342a04014e6e842870542f6f43ff0ed81736446e6ea6f343f0b387918559e28110a6d40068a305603e0258a50510620d03f30800c62d50fe1501496792e465d26913d13d00007d00900f00300587943374342a6e842870542f, 0x17687913d0a141b1d610c20f2ef24a18559e28e6d418218103e25625774817600000900f00300520f2ef3ff4337430b38c58c68c764b8c88ca09a8a30798cd8ce04f10346831265d3464d278167068511a1b41831a856c5ad61e18500011700f, 0x64b3df2a711f8168ce2375e38c71500e14894808c62e43bd28e2e047b1ff23e49d4d34700e71191af0fb6340e700011707d00f00900300504043374342a14e6e842870542f6f43ff6f34400c343f0d93640f30ed81749946e0c802b6ea91043b, 0x7d00500f0031760af87959e00602514e43374304042a6e842870542f6f43ff6f344075010a0568a328e0ed81736446e0c96ea43b0c343f0d90b30d013d24a3f30800a141b1812d51822560e72940e70003f36b627b3608cc8d78a38c98a5601, 0xd93640f30ed8174998790af0510e71091450168eb8763c334a3d80fb11f6ff1400bb3336fb66966c4d20e70000030a141b18185280f81825e1194cf45c06c2e311f00000406c06c00000a1191190005ee56d87c11900075f1840fb000117009, 0x5ec02118400000f00307d0b35ee88825d88226606c56a55c14955606c0000050036ff1400bb33310f5ee05d88880a08811f00011700907d00f00300510a8a38a559e64b8c714e43374304042a6e842870542f6f43ff6f344017675005628e841, 0x28e6d464b0068a305603e5e38c72ad8a58164800e70aa1091450168eb8763c334a0fb06c0260882b415608034814b3e003162047061e2383ac64702600007d00f00900543374342870542a11f41b06c33387d1848521194ac12406c000003181, 0x8c98ca09a8a382832f8cc8cd8ce1e031210365d46847210610731113728727b47c11d3dc05a22b07e03100011707d00900500300f43374342a04014e6e842870542f6f43ff0ed81736446e6f34401767500c96ea0c30d90f30b384159e28110a, 0x42a6e842870542f6f43ff6f310c1d66ff44017675043b0c90c30b352614013d12106c00011700900f07d00343374342a04014e6e842870542f6f43ff0ed81736446e6f34401767500c96ea43b0c38550b320f2ef0268c58c67e58c72ea64b8c8, 0x6e842870542f6f43ff0ed81736446e6f34401767500c96ea49906c18701c28a8c68c764b8c88a38cd04f8ce09a03110c1d67b243b0c313d1000d34d21eb20d5c407e00007d00900f0038c68c764b8c88a38cd8ce43374309a14e0317b2040364, 0x74342a6e842870542f6f43ff6f310c1d66ff0ed81746e4401767500c96ea43b0c343f4990b38c58c68c764b8c809a8a38cd8ce06c28a01c12a07e14012d8093458e122e74848c1fb2145d138603100011700f00900300507d43374342a04014e, 0x7e0001fe09f06c00000f00914e4337430406e842870542f0a606203100011707d00f00900304043374342a14e6e842870542f6f43ff6f30ed81736446e0c34401767500c96ea03159e02606202600011700900f00307d14e0317b2433040364, 0x1502b42122d534617303100011700f00900307d59e64b8c743385502672616414e74304042a6e842870542f6f43ff6f343f0d93640f30ed7122d80c906c07e0161db8391e81094f10aa0ae07e00000500328e59e3c334a1d16ff41b181180818, 0x1064824881238164784872230f146107e00011700f00907d00300559e64b2ad6d403e10a8a30062a72814338550266d304074342a14e6e842870542f6f43ff6f30d90ed8173644990b303107e3f13780c90c817975046648b0cd23e3052e4088, 0x6c07e00a2472123c30a20d10310002b600a00a00000a51751125f00a00000300522b59e64b5e38982ad6d403e2a728623e36046607e2ba1568488310db15e80a07e0001ac07e07e00075e7de7e67e77e376c7dc45244a2af8002b07f87e4470, 0x6f43ff6f30d90ed81736449946e0b80bd6ea22b3f17122d806c00a4582123c30a20d107e00011707d00f0090050034338550267266d304074342a14e6e842870542f6f43ff6f30d90ed81736449946e59e6d403e0310b80bd6ea22b3f17122d8, 0x7f309f0aa82a87a4bb1db8e38e25d74ae8098ec0ae0002b64e70aa00061785609f00000500300a4582123c30a20d100a00011707d00f0090050030318c68c764b8c88a38cc8c97e58cd8ce1e04338550267266d304074342a14e6e842870542f, 0x3f139a0a63783120c865d8d43687504684720cd1061070a23112841370260000030058c68c764b8c88a38cc8c97e58cd8ce1e06f36e80c941706c04f6ea22b00a8790790ae0db8528180aa8761835ee0e70002b65110db0000050032562123c3, 0x64b8c88c98ca8a332f8cd8ce1034683042cb09b03100011707d00900300f14e4330ed81704036449974346e8550b342a6e842870542f6f43ff6f30d90261646d37260318c58c67e58c72ea64b8c88c98ca09a8a332f8cc8cd8ce1e007e0e7712, 0x6ed42870542f8270ab43008d3644998551646d372622b41706c00a0bd0ae0db8180aa8eb3d81d14d300a00007d11700900f0034330ed8171167c93ff77370308d3644998557439100cf4406d33f17123c64284276e882713811b7b28c58c68c7, 0x10c20f1032ef4681362f61a81580ae0ae0005e42b60d60ae0000030050ae0db8180aa07e1d107e0002b64f807e00011700900307d00f0058c68c764b8c88a38cc8c97e58cd8ce1e014e0400264337430ed8177737030d903104f1167c93ff0c9, 0x10c1034682d61a80a90a900007d11700900f00500314e0400264337430ed8177737030d90311167c93ff0c96ed00a43b0c38c68c764b8c88a38cc8c97e58cd8ce1e004f32f8ca8c542870542f82702b43f08d36441706c07e2944086ff41b1d6, 0x8c88a38cc8c97e58cd8ce1e004f09a8c542870542f82702b43f43012008d3644990b37010bf40740a09d74873007e07b0a90a028a01c20f12a10c8e11d612d07e00000900500f00364b8c88a38cd8ce8c932f43374309a8ca3ff0b31365261d6, 0x8c809a8a38cd8ce04f00a43b07e41b0a97b240820f2ef3fb52673211c00a0000030057c93ff6ff11c52612d1878576171001330a900007d11700f0090030ae14e0400264337430ed8177737030d90311167c93ff0c96ed00a43b0c38c68c764b, 0x70542f8270ab02b43008d0b37b24081d720f2940162ef8391e720a0d04746b63f30801062d54d31490bd13b07e00007d11700900f00302614e4337430ed8171167c93ff0407737030d90310c96ed42870542f82702b08d3644990b38c68c764b, 0xc96ed42870542f8270ab02b08d0b30d06b63f38e40802d51280e11500fb2e40162861e74c815a14201600011700900f00300a10a8a38a58ce59e64b8c714e0400264337430ed8177737030d90310560062a72e02818411167c93ff0c96ed428, 0x81714e0403640261167737c97033ff0d90310c96ed42870542f43000a59e07e0160a006220f0c310c7261d64176ff00a00011700900500300f07e00a59e6d403e14e0400264337430ed8177737030d903110a0568a300664b2818411167c93ff, 0x70572541606200000900307d0267468556e542e7b74323ff2ef82511e20f6d110c43f1b721570572541604000007d0090037468556e542e4327c92313ff2ef6ed1bc02600000900f85540290f1266e501600011700907d00f0034330ed743855, 0x5e454b0d60005e40ae0ae0007647f676c7b88d11486dd0c20ae0000032e72e88980ab0001fe02d02d00000907d00f0038247460b185560164b8c78c62e01f11ff07e0a90005e44fa07e00007d00974685542e7b743220f6d110c43f1b7215, 0x6ea06289e0a06d28d114801b8cf8247240380a98c859e8c93288ca72c8a37e532f0728c702d0ab0ec0ae0d687b33387d3e50784682f38852ec0d95b75f03720d808485261781804d36d4ac1d40e700045904d04d0001fe0840840001ac2a00d9, 0x42c42e4320b10408a86f50e77af08c89e0a06d28cf1654448240a959e8c93288ca72c7e532f8c70410ab1eb0c20d68982f32bc5b70e70005e40c20c200000907d00f00300500a7468556e542c0406e642e6f56d08a80264320450b182511e8f8, 0x42e3ff6f508c6e66d08a80450b16f401b8cf1658240a98c859e8c93288ca7e532f8c70ab0c20d68984682f38858870d92bc04d0346798823631036566b64975e93e510300000307d8a84320b10415b71eb10300000900f07d00300a7468556e5, 0x6f56d07c97af4320450b115510390713f6ff7071190c713e0694061658240a98c859e8c93288a37e532f8c78da8d98cd0ab8ce04f0c20d61008982ec4d22bf63a10300037378e88d74642e42370711900000907d00f00300a74643215585542c, 0x907d7468556e542e43243f7196f813e70c1cd0621b76d272516906200000f00907d0e700a7468556e542c42e7b77af3ff81d7c98a86f510c46421510344443f6de71913f6f48cf11f00000911707d00f00300500a7468556e542c42e3ff, 0x13b0008c63282a712a12d0003a83a347012a0000038c859e3288ca0968a38c58034728cd3a88ce07f12300000907d00f00300a7464321550450b18558240a98c859e8c93288ca8a37e532f8c78cd0ab8ce0c20d64688858870d904d4c407f121, 0x7d00500300a11f0629077464321557246d10e78556e542c42e6f813e70c1cd7506e98e902a43413f82142170570012116572f09c12364b3df0065e38c78c612d10a8a38a58164800740d03f38e40c61280e913c15d81a36d13b0e90002b64bc, 0x7be7c04961548240a98c859e8c93288ca8a38c57e532f8c78cd0ab04f0c20d64681c30d92ec36856663980d13b6b60800775aa83913b00062d6673e213b00000907d00a11f0627468556e542e9070e971970782182513e6ff3f00e900000f009, 0x8a507f8a382865d8cc8d98cd10a49a4808d48c67e532f6d45e31e007126a26c7680251390ef26246513c0000038160940940000030948a58c58a310a09400000907d00f00300a7464321557246d10450b18550c782513e37314f7c91207bc3fb, 0x7d00500300f02b0b185509413c8ce8cd8d78a38c960164b0065e38c72ad8984808c60742e00d01f16b63f38e48a149c0c61452c40ab0de65b09400007d0034320b113d1423721450002b65461420002b652a13d00000907d00300f4320b1855, 0x8ca0728284721063110e014b5ea15a6781102ac5e102d0000053f36fb56c6ca14b86c14b0008e46b615a65d45867f61f14b0000040e00e00002283b756c0e000007d00302b59e10a4666d464b8a30e049a5e30748980d02e68a11450de000009, 0x4c456666764f86c0e700075778e4247410de00007d00f00900300a7464320458556e542e42c0e711f0626d17241550e96ed13b7507076e902b6f812170c8d14343fb72f09c41009404d04b0de8c58c68c78da2ea02d64b47e2380fe82e3978c8, 0x4321550b80450b18a30738d98cd10a8ce8c67e58c78da4840ab0d62ed8858870d94c456662d0e700011707d00900f00300a74685500c8ff6d12ef4321550de0b80450b104c3978a58a30738d910a8c67e58c78da4840ab0d62ed8858871c30d9, 0x11700900f00300500a74685500c8ff6d17243fb2ef0de8177037733ff0c942b0b501b0b84320450e78c85020060a987d7333e60a50123467f912414645e10e4ae85261780f81825e57d1d40e700007d00900f0030e700a74685500c8ff6d12ef, 0x35a7eb62780980d2356c702d00007d11700900f0033f36b600a74685500c8ff4376d12ef0de8177037733ff0c942b0b501b6e90b84320458a58c88ce04c64b0068cd8c73e605f8c63638862e00e93d149d2a37f71f804c0008cb6980e900007d, 0xb185502d00c0c90b80c80de7767038ff8176f80dc7733ff70e42b4370950b56d172415501b4182ef4136ff40d0e73f36fb8e404c8a30738cc8d98cd10a8ce8c67e58c78da64b47e4841e00ab0d62ed88580c8871c30d96594c456b3d93ed86c, 0x2d0458858870d94c456656b45804c7517588210501035ed1cd09616004c0005ca1ac32109600000f00907d00310a8c68c764b8ca8c58cd8ce8556e542c7044155692961203ff09611e07f4723a804c00011700900f00507d00300a746432045, 0x8057e41a476445244a7ea0572af47049246f7f882801d2204806d17683a71050d745d7b86de1f16dd8244fa1ff01900000f00907d00500300a7464321557246d10168556e542e42c7186f870c8d910a8c68da47e0727e58e43f36b613e70402b, 0xab8c78286fb0166e542e42c7186f870c13e70402b02d4320450b16d172404c0d682406e0b71653ff3fb1cd6fd41001970009613604d82e3976ca04c0008440190190000193754337572b344675276575e7e316b0117de7e647849576c7ec7e7, 0x3bb7c96de49102c0b72bc4c80771ae2b904c00007d00f0090038d910a8c68da47e8cd8ce3f38556e542e6e942c4321cd1b70196d28e971701b0ec87d07890b58c8d40fe07f05700007d00f00900300500a7468558a38cd8ce8d910a8c68da484, 0x8482d65b70d70005e481b0b80005e452907700000307d7af3ff0a089e6de8cf05700000900300f07d00a7468558a38cd8ce8d910a8c68da4840ab0166e542e42c7186f870c47e0728c76b613e6e971470402b4320450b104c4440577af3ff08c, 0x46810524331104c00007d00900300f00a0267468558cd8ce8d910a8c68da4840ab0166e542e42c7186f870c47e0728c764b8ca7e571413e70402b4320b144443f7510571cd1b76d272589e8e928d4104161607170776fd01b0fd09d0ec0b887b, 0x30a11f0005e44d50e700007d00900f0033f36b600a7468556e542c42e7186f871401670c13e70402b4320b18a38288cc8d98cd10a8ce8c58c67e58c78da64b47e4848ca0721e00ab04c0d76d11552ef0a001b43c0ec16587b87d3ed0c255847c, 0xf00300a7468556e542e01642c7186f813e6e971470c70402b02d4320450b16b63f38e404c8a58c88168ce60164b2a78cd5e38c705f4808c60742e01281f10960e770f71711f16001b82175112a0e936338d39c0517815c349f82d04c0005ca, 0x15687a4bb1e14c86fc3722b40d214248e6558ee3cc15600007d00f00900374613b8c860185564b8c78c62e01f12ad0164320b114e4cf42137213f13d1560005e44f314e00000900300f07d8c864b5e38986d48550ab2e648b13b00007d009005, 0x2e070c29656916b8e916042117616b00084446c17600000f00907d7460168556e542e42c7186f813e1cd71470c1488be0a916b00007d00f00900500374613b8c860185564b8c78c62e01f12ad8a58ce8cd6f80164320b17af3ff08c29656909d, 0x28d6d216b00007d00900f00304c00a7468556e542e01642c7186f813e6e971470c70402b0b18a58c881660164b5e38c74808c60742e01f11560d002616b2ef0fd17f0e715600000907d00300f7460168556e542e42c7186f813e1cd64b8c78c6, 0x1488be12112100000f00907d0037468558a31cd0198cd8ce8d910a8c68da4840ab47e8c764b7e56e542c42e4320450b102616b0a089e2ef72c01b0418be0ec1eb1ae1e58243333e507871c0d816b00007d00900374685542e4320b16d10771b7, 0x8cd8ce8d910a8c68da4840ab70c47e0728c782804c71470402b43204529656909d1218e971716001b4210ec24a7240b83e54448c080e3722d664d0b78858874ae12100000f00907d7c900a7460168556e542e42c7186f813e1cd71470c70402b, 0x71716001b0158210ec47c7513333d91791234710772101ba3726621230008c88a38cd8ce3282ea59e8c53a810607f31165d2872801391790001ac01501500044701501500007d00900300f00a7468551568a30166e542e42c7186f813e1cd019, 0x1355ea26c7eb1790940002b651c1790000041351350008441351350001352386055fb24613500000907d00300f7460168556e542e42c7186f813e70c71416b1cd8a38cd8ce8d910a8c68da4840ab8cc8c77e564b47e1e08286e97040b18e93fe, 0x2f643f5e16d17243fb12100000f07d00900500300a7468551568a30166e542e42c7186f813e1cd0198cc8cd8ce10a8c68c77e564b8d98da47e1e070c07204c6e971470402b02d4320b116b1211236d21b76d17243fb6fd09c410700094096238, 0x2351230005e40e40e400000f07d0090031568a38cd00a7468556e542e01642c7186f813e6e90948d41cd01970c8d910a8c68da47e0728c764b8ca8ce4848c504c70402b43204512166804d2380fe82e3974684725ea3a815a6782747511102ac, 0x82962d3e504d3976c204c00000f00907d0037468558a38cd8ce8d910a8c68da4840ab8cc8c77e564b47e1e08ca2ea8c582801613e42c42e4320450b14214151607518e943f6f48be01b0158240c20ec47c0d64683e53d93ef8850e42436286c0, 0x7241ae18c0d63333e54d76b40d909400007d00900300f00a7468551568a38cd8ce8d910a8c68da4840ab0166e542e42c7186f870c47e0728c782804c13e6e971470402b4320451cd01909422b8d41210fd29656909d1237240b8444848372822, 0x7186f813e7043f941510375143f09400000f00907d00304c3ff2965697c900a7468556e542e01642c7186f813e6e908c7af1568a38cd8ce8d910a8c68da4840ab70c47e0728c764b7e571470402b4320b10a089e72c05701b6d20d70418240ec, 0x7187046f813e70c6e91568a38d98cd10a8ce8c68c78da4840ab04c3ff08c7c929656909d0947240b844480f80e3726de0b70d78858874ae04c00000388d7418550b10ab5270d700000f00907d09404c3ff2965697af00a7460168556e542e42c, 0x900500301643204527a2722561231530008446051230005ca3c51210000050030b78a58c88166d464b3df00603e5e34800741288e42990940fe15366865d0345ea2710d700084459809400007d00300f00900a7468556e542c42e016432045, 0x75102c0b70d78a38288cc8d98cd10a8ce8c58c67e51218c72ea49a64b0728ca4721063111531561840761004d237a66870f6b63bb8be0504912bf0760000762380760000030055ed1238e424e5ea18400000307d0050b14582554ff15600007d, 0x70c0767241553f913f1036f405703801b8240a98c859e8c932872c8a37e532f0728c70410ec0ab0d61ae18c3333e50d96b407600000900f00300500a7460168556e542e7076f870c42c3ff6f508c6e66d08a87c97af02d04c08b44443f0576de, 0xab0d76de7c44967bf7c009d1031530b828f1b209d0007af3f93fc6ff15300007d8a86f48cf10300007d00f00900300a7468550ab01602d0b140b0c20d700000900f07d00300a7468556e542c42e3ff6f508c6d08a87c97af0164320b17076f8, 0xb86683664743e80ff48e0760001fe0ff0ff00007d00364b2ad4320b189e28c13d0b800000900507d00300f04c3ff29600a74601685507613e7bc6e542c6e66d07c902d08b8d98cd10a8ce04f8c58c68a51008c78da8287f32b73790c4484480, 0x8c964b5e348009d0560747501280000030051280d08e409d00007d00900500f00300a74601602d04c08b8556e542c42e0b17af3ff6d06f508c0760c737309d8d78a30568c98a513b12860164b0068ce8e42995e38c72ad0948988c60fe2e01f1, 0x42c8a81488d10a91480000090038c864b8c760174613b1560b817f0ba00115600007d00900f00360174685564b8c78c62e01f10b10e74c828c1560000030720748c96c864b8da5e38c648010a8168a38a50720000050031368168ce8cd8d78a3, 0x48b0b717f2f70010002b654c17f00000907d00300f8c78c62e05e38982ad00a7468556e542e0768257076f842c75011e6ea8fc0164320b16d100144443f8c01b78e97510b702e7251602103fd1767330010002b602e02e00000f0097468556e5, 0xd70fd8216de8d175143489e28d2107256361841c32ec1b26391858823630a14ac1280005e45451850001ac30f1840001fe03b03b00007d00900300a74685507602611e6ea8256e542e4320b18c813b6d464b2ad1560fd14889e6d10018c01b7, 0x4724343a815575143f00100007d00900500f00307600a74601602d04c08b8556e542c42e4320450b11280268256ea11e7077506f80720018a38d98cd10a0198ce8c58c67e58171008c78da7744d27f32b703b3790c437037148448516b1600ab, 0x4b09d8a382810a48049a8c58c65e332f6d40d78ca6de4724343a815575143f00100000f00907d00312807604c00a7468556e542c42e4320260018256ea11e8a382875004b10a01907204d8c58c681748049a8c777432f6d416b0d78ca0fd6de, 0x2d4321280013f46d143f5506f60193fe1bc6ed00100000f00907d0038556e542c42e8256ea11e75004b12d04d8c78da64b4868ca3a847201900000f00907d00300112807600a74601602d04c08b8556e542c42e4327c96e68256ea11e07204d, 0x300a74685543201602d00100c0c90c81260de7038ff8170dc7733ff3f442b0b56d16e94375506ec4423fe6d200100007d00900a74601602d4328556e542e04c0760016d002a3f470c6ea8fb1bc00100007d00907604c00a7468556e542e016, 0x451260160b100122b3fe6d28cf00a6d17243f42ef3fb70e2274134183f86ff40d7338240a98c859e8c93288ca8a38c57e532f8c78cd0ab0c28ce0d64682ed1c30d936856635a53001900a00045905201900043744255000a00007d00f117009, 0x15543c2ef00a01b75004500136835a80980d38e01902d2ed80c1c304b53b0820190000038c932f59e7e50012ed1c30d953056604b00063764137202d00000911707d00f0037468550de81700c70377342642b0b501b4247506e90dc7766f8432, 0x1c30d953b63f5660782380fe4975746567eb32502d5b51795721eb23580e22504b0005ca19802d00011707d00900300f0058c88a38cd8ce7468558c932f0ab8d93288da59e8c542600c0de81770377342b0b54324240dc7766f81263f470e437, 0x8cd32847237b8cc59e7e58ce1e08d98da43c2ef00a01b6e90450828d435a88236380d04b63701215a56d04b00011700900f00500307d8558c932f0ab8c88a38cd8d98cc3288da59e7e50de81700c7037734240dc4320450b10012ed88580c887]
private def sub_c_0_9 : List Nat := [0x360001fe03603600088280936380d7816ca63733315a49704c00011707d00f0090037468557766f81263f401642400c7030dc70e0954377243fb4321554134260de81777342b0b54186ff40d0b164b8c932f0ab8ca0194680c27330a58c88a3, 0xb185564b8c932f0ab8ca4680c28c88a38cd32847237b8cc59e7e58ce1e08d98da8284321558177037736f80450160010d606e04c35a53434565d34603629004d3d40ac11326a25563e6ca2da7682380fe29957e04c0001ac31b04d000004036, 0xb50954186ff43215543c3fb2ef00a01b04500164b8c859e8c93288ca8a38c57e532f8da8cc8d98cd8ce1e001947237b04b04c2ed88580c8870d963f4c42380fe3a835a05288236365657401002d0190002b650905200000f00900307d005746, 0x8c72ad8988c632810a6d40a98a37338a513b0a581602d1451424808a137282250265087b87d07a11a1b44a50190002b61fe87202d00000f11707d0090050037468554260de81700c70377342b6e90164240dc7766f81263f470e43772441313f, 0x7436e40f642a01900000900f74685500c4247030dc00a0196d16ec43700a00007d00f00911700300a7468550de81700c70377342642b0b501b4247506e90dc7766f81260164320b10013f42ef70e4370957241554183fb4136ff13f40d0195e3, 0x8550ed74f42f7057190951f54197037018e00dc10204b00011700907d00f4330ed81785574320f15736446e01904b6e86f342833a6e742f1f60da5e270e10c3f11d67126ff43841772601900000f0094330dd03d1387b204b00000f00907d433, 0x55c0520005e44bf0520004387264174146ff04c00011700907d00300f00a0194330ed8178557430b34003642b115b31311659e28110a6d42a70068a303e2d98a52e48ce23e4701273f604b42770e71277543838c70304b00011700900f07d433, 0xf0090034337430b34665b623e0122e42d515007600075d75a21b75744621c75875448b2fb06e00000900f0050032ef4337430b38c859e3288ca09a8a38c58c72ea8cd8ce31265d3463688d40ac1134720fa1062b480a53005287907911a, 0x3052e40881502b42122d53461730c80000030cd0972ca3030880820000050038171706d460164b3df2a700603e5e38c70140258988c631410a28e8eb3c31d18a30f78a506e2398164800762203600be0820123f33460ea076000557554152082, 0xb38c809a8a35268cd8ce0d700000500f0032ef0b343364b5e38c70148c631410a28e8763c38a30f78a525e81618148006761d3bd3e03480670001fe06706700000f0090030058c78c610a8a35e38982ad03e0974337430b30cd08246648b23e, 0x2a700635d0c872606741b6ff06e06700000900f00343374342855042f2ef41775006e06711c06e0000030050d76d460164b0065e38c70140258988c631410a28e8763c30fb8a30bb0f78a510f33806e23925e56e36d06e00000900f003433743, 0x7d00900f00300a0192ef4330ed81785574300104b70671649942833a70542f04c7123f10970677501160526d464b3df2a70060c804b00000900f00307d8174334990973f174370642870542f0f371646e2ef85577c0f87730520766d464b3df, 0x1f603d0b309706e0760068c832809a8a38c78cd8ce31265d8d40ac11354e07600000900f0030974337430da0ce0b30252d512f8c859e8c932809a8a37e58c78cc8cd2848ce3121e065d8d40a20760000050123f334612410e1104bd06e000117, 0x7161f60ce42804c33a3844401f572641c6fc6ff8990767110c860164b8c70148c60ea2e020c04b0005e44fd0ea00000900f0034337430b38c832809a8a38c78cd8ce31265d3468d40ac11354e0c800000900f0034337434057064280da0ce404, 0x364b8c74337431e81098c62e01f80ed1b41db10a8a38a58ce2a72ef8554382077264744173957005e63fb04785a39718008903404c11804c00066865d0345ea27004c00011700900f00300a0192ef4338557430ed00104b40540403d0da706, 0x258c628e2e020c0ea17101452470d27604c3847110990760fb07600000f11707d00900500359e0062a74330ed81774340546e03d42a0444041f67064286e715b6ea89e0da8550b30ce33a12f17b2d50123f334612411015e0fb00011700f009, 0x3df2a700634a03e8c72ad2d53148c614915017101428e15e2e40f782780a23e4580880d146609956d09900075c2a609900011707d00900f00300a4337437064280ed81746e85533a04b0192ef00140403d0da4091f643e0c829460164b0068c7, 0xd13c642711b74f0d100000f00364b70531442f01474f0d100011700907d00300f00a43385533a04b0192ef0ed81774300146e7064280760f370509842f0990527730ad0f807600000900f0050034337430f309806e70642870542f0b36d464b, 0xf00307d00a43385533a04b0192ef0ed8177430b30010764003642b140515b3133f611659e6d464b2a703e5e32ad17b8982e423e4660d10fb70571242f2d071807600000900f0033c642771970d7112cd0fb00000300900f2e059e8410981d7, 0x8c68c764b0527730ad0f805200000f00507d00309884159e28e2e01d76d464b31403e8c71b41710141090f70af2564582524ff5ea8a10af00000907d00f0034337430da0b33642b13133f674f84159e2e07184272050981d7314102000117009, 0x85512764b8c72e08410ed81715b17070377304b2ef0014990f30990981d70af8793140471db8391091e85dc80952b07600011700f07d00900304b00a0192ef4330ed81785574300133a0760bd0ce0cf0da10246e7067174994280984082940af, 0x71108201400000300510a8a38a559e47037764b5e38164802ad81770377377587907a5026fb8e43be45748e1b42cc91207a00011707d00900f00300a4337437064280190b30526f331359e2a76d403e2810062d92e423e47039510a8a38a58ce, 0x36910a8a38a58ce85512764b5e38982863600be46628e8410ed81715b17070377377504b2ef0017064280764040da4091f607a0140ea45787b19c50201400011700900300f4337431f670642864b5e38982ad0ed00117101452470d88404c384, 0x31359e28110a6d464b2a70068a303e5e32ad2d98a58982e48ce28623e3604664700be1273690144002b14053f645070e3be3c648e7192fd0cd3032bb01400011700900f0030526f300a0194337430b331359e2a76d403e2810062d92e423e470, 0x2943f122b0ce11b4387192114fc06e8c67268c72ea41f4143f864b0d704b8c809a7c48a34968cd7c08ce0233120aa65d8eb3d87472f114a01400073072f3fb04b00011700f07d00900300a0194330ed8178557430b30010527036f377377515b, 0x8cd8ce3121e065d3468d41130ac0fa2b42125300db87924a04c00000900f85500c8ff03100011700900307d00f00500100a4330b30ed7438558170192ef0144300dd77411677303d08d71574e1204eb7030f81381294084004377bc33a0ad031, 0x30142967c90014330ed74385581746e1164990f56eb42a7bc4270c043670535d7c442f6d37264960a66f43fd7bf7c04126ff09804c84159e2e01d720531404c00000900f0050034274337430b38c67e58c764b8c88c909a0d78a33240238cc, 0x64b8c809a0c88a38798cd8ce3123454d236a7814711d85db5d582a05200007d00f00900343374303d42a6f389e0da42784159e10a2e06d464b2a78a320503e5e317b8982e428623e3604700be36907a4570ea87b19c50205200011700f07d009, 0x74309a0b387b1eb19a82d5c380d85a37166c07a8e42990611440b64a11b60610008cb5a407a00000900364b8c88a38cd65d3468d409e2f154e83107600007d00900f0030056d374642743374303d42a4041f681746e0b36f389e8990528c68c7, 0x7260ed1d806116a09207a0d308906100000300f64b8c932f8ca0ce4270b343307a54e8481c330415846810b07a00000300f64b8c932f8ca0b34332ec8222fc15846810b07a00000900f07d0050038c62ea7e58c764b8c88a31ba4910f4746433, 0x7bf6fc0520ce4097266d37064271f60028c67e58c72ea64b8c809a0c88a311f89e72c8cd6e18ce1df0760615c41cf1eb0d316a08909207a06100011707d00900f0030017464337434041f642703d42a7066d30da0ce7e58c68c72ea07664b409, 0x104c40403d46e1f65697bb49042a8974127bd4270c00da35d7c44967bf6fc0520ce06184159e2e020c2050ea04c00011700900f07d00301403174604c43374303d42a0da0017c90190ed81746e2964044900c035d5694127bb7bd8977c4496, 0x8d41130ac09b5302b401400007d00f00900342f7050ce7b243374342a0b34d72730d710a11b6d464b2a78a303e5e32ad17b8a58982e48160fb23e48506100000f42777c70542f05200000911700f07d0030140317464330ed8177430192967c9, 0x4c0000038ce01900011707d00900f0030050010147c90317464330b30190ed74381704c1164003642b140542a13289e77570333a52d0f83f635d7268ef1141740526e642f0ce7054130616fd0d10988c606e8c764b8c809a8a38cd8ce31265d, 0x7d4c70990000140420b28170a308e06401304604e05306b07001900d03e0180170066ea11604c05207607a1f50828e923e4114707010893f60920000031270890000032e40820000032d907a00007d11407600007d00936405200000907d378, 0x7c805207674f7c77be7bf1e10c00c30cf7c61ff0760007c47c50cf0000031800c300007d4960c000007d4220be00000328e0af0000190a60476d37260ad3f824b7300ad00000317e0ad0000030470470000030c30a600000907d49909e000003, 0xcf1500e108223e2860d147e0d70250da4ff0d700000322b0da00000364b8c78c62e00060256d403e60116f18082a4bb1db1e18e27be5437302190250000032e50d700007d2690d10000032d50cf00001408e01304604e06300e6ea11604c0be, 0xd03e01801700609905209e0d70db3f10da7010f53f808273023e2860d147e2ba1431640250e10cf3f37f91464c302500002552710229c02500000311110200000913a0f50000032410db0000420b20a308e06400d03e01801701300665d346, 0x5206a71709e0d10d73f36fb0cf66d1500e108263223e80f47e0db0f510225773002500075c2911020000031810f50000031820db00000f0900d70000033480d100000f06a06a0000420b28170a308e08306401304604e05306b07001904304a, 0x250000037910a70000030a707600000381006a0000420b202580906a02500001304604e0630af00602f61734582e0db3db16f0c306a0000a004208e1040b28170a308306401304304604e05306b0700754800af00d03e018017006076099025, 0x8660d700000f00c00c00000307d0b10b100007d4320d10000097460c300004208e1724301040bf0001d641b44801304604e05306b07043f82104206408308e0a30b243081710410c81d20f09212009905271709e7bc0ad02506a0760a77260bf, 0x30ff0ff00000310b10b0005ca29f10b00007d00305405400084405405400000317f1020000030c10c10001fe0c10c10003fa41c6f50f500000f1f10e100004604e06301d7550db00000301d01d00084401d01d00000300f0d70d70001ac, 0x7d11e11e0007c91203f456911800000e41b01304604e0634480250bf0c30a30d70e105306b13b42e0b10d172436207001907504304a0490177af3ff0f50a07c92966f556940b6de7330c144310205488510b2f20e65660ff4c463b4743ac111, 0x490170066dd6ea11e12912d07c4347508e910271788510b2f20e65663f408b4c413a63b09d3f338d14362b14900000f3d614300000312f13a00084458812f00000308b08b00000307c07c0006e86d243412d00007d82512900007d8fc128000, 0x40b73314a00011100e41b01304604e0634480250bf0c30a30d700c42e0d17241186dd6ea11e12812914912d4348e90c17257173fd40b7331490004480a01110250bf0c30a300c01304604e05306b13b42e0b10d101641b724362043070075480, 0x1db1e28e30e78e24740da0fd05c1423ac5d215e16b65d3e286c5dd57223d05c00000316b16b0001ac18b16b00000315e15e00084469e15e0000031421420000030e70e700000314e14e0000a30d16dd6ea11e1281290c112d4348e97257173fd, 0xe770f07c6e901d0da3fe15613d09d01211a0c605c0000030c60c600000313d13d00007d13e0e70007c900e41b01304604e0634480250bf0c30a30d700c0e105306b13b42e0b10d13620430700754800190490280c124b73307614e4bb82a818, 0xb10a30d10160630490067be1cb7bc40c70c0e770f07c6e901d0da3fe15613d09d01211a0c614900014911100e41b01304604e0634480250bf0c30a30d700c05306b13b42e0b10d101672404900614a12056908b40b05c72f7be1cb7bc40c70c, 0x30840840000031801800008cb61218000007d26117f00000317e17e0002b652217e00000336017b00007d00302e02e0000c30a30d101612056940b14972f1540c07c07bc70c0e712d6e93fe14a00012056908b01304604e05306b0c313b, 0x13b42e0b10d172436204304a04900d03e00602f01801711105c14a6dd6ea11e12812902812d07c4347078e98177251027171163fd88510b2f22c80e640b73302e05447e22323e17b08217e12b26717f13a18015687908408805c000003088088, 0xe105306b13b0b10d10160490e70887010a741714e1424bb82a1db37287114a00000312812d0001ac5ca34d1280000a30d16dd6ea11e12912d43470772508816911100007d40108800000e41b01304604e0634480250bf0c30a30d700c05306b, 0xbf0c30a342e00c05c1d610c81d20f1110a001304604e05306b13b0b10d101641b7243620630490066ed6d201d12d14a9106e970c6fe0da41013d1450120a109c13a21101d0000030a10a10004480250bf0c30a341b72401304604e06301d00e, 0x30a405c00001341b4480250bf7240c30a300c0db01d05c01d0000254480bf0c30a342e00c05c1d610c81d20f11100e01304604e0630e105306b13b0b10d101641b0493fe6e90e70888fb0a70c514e1424bb82a1db37287105c000025448, 0x7330c102e47e3aa3a30e91690000030e90e90001d64480250bf0c30a300c41b72401d4421110d17256d242e10c14a81d20f6e97073fe0886ea16914a0000d16d20a30160d570f09c0e70a46ea7af81d3f57b311100007d22f0a400007d42309c, 0x10b0e63aa4c463b01d00000389e1690000c30a301616909c0e712914f12014940b7bc1547c018114900000f07d7c21810000d17256d20130a30db8170b104604e05306b07001904304a04901800d6e97073fe3fd0886ea1166dd07c4106fd40b, 0x308c04500000904502500044801304604e05306b07007506304304a04901801700e00d41b1d60253620bf0c37240d10a30b142e13b00c0d701d05c4426d211114a1497af3ff0f51181692968a856940b6de7330c102e05410247e3050d2885, 0x54d21110000057f30f50000030ee0ee0000a304201304604e05306b44842e3ff6f504515600e0630e10d102513b0b107007504301788510b2f20e65664c44c863b4bb8093ac38d5df0d200001304604e05306b0700183ac3aa47008c000, 0x6b42e6f50451562967af0d102513b0b101601d07001907504304a04900d03e43f4427316d23fc41872e6fc0887bb08b40b0d210224b0ee0f511114963801215a2bc14a48e2203be0b01672750b00000030b00b000000386714a000005371149, 0x72415541e43c6ff6de0963f50a913d14572e01215a2bc02214a48e22018217b10637a0821880ee28213021705d81208c00000305d05d0000031881880002b64b41880000033e81820000030960960004483ff8a808c05c0a304201304604e053, 0xb001304604e05306b04304a04900d03e01801701215a2bc48e1823be1061670822771300000031df0b00000a304201304604e05306b44842e3ff6f50451568a87c97af13b0b10d101601d07001904304a04900d03e01801700605c08c0b0, 0x4304604e05306b0700754800230661880bb15118a0000051511510000030bb0bb0000031881880008446b81880003ff7c96de0a304201304604e05306b0451567af00e0630e10d102513b0b10700190750430181304c81ca4743663a2638182, 0x6b13b0b10d104924b10b12d1020d200000e01304604e0630a30e10420d102505306b13b42e0b101601d4480497af3ff7c96f508c6f43f57176ff15308b9073fd0d243f40b6de1821020c124b73318a14e87a1891880bb15108c0000d1025016, 0x10f05d02718d18b00000513118d0000030270270000d10250161880bb15118b00000e01304604e0630a30e10420d102505306b13b0b101604914e4bb82a87a1db8e214216b1880bb15118900001614f7184340887316fc41010b00004604e053, 0x6d11554346ea14f7c93f418d0000a300c02808c42e01601d44801343f0d210b08b18d18b18e7316ff40c18d00000311c18e00008b18d18d0000a301601318918a18b0226fc7c00887bc70712012918d0000d102501601304604e05306b00618b, 0x6d115504b3fb3f418f14f71807c4106ff09640d09d73319002d14201180e19211a05d0c619419500000512419400000324c1920000030110110001ac01101100000302d02d0000030a51900000032ef18f00008c0a300c0420d10167c40c018d, 0x42e0d101644843f40b14f71810b0886dd72e1601cb40c19500008c0a300c01304604e05306b13b42e0b10d101601d44818d19543f6dd72e1cb44212d40c7176ff08b07b18b18d00000307b07b00016504201304604e05306b04304a049006724, 0x4604e05306b0064430b043470c0884067076ff4170c541e18e1030a03ff3fb7330a91950275dd15e1886fb0c500085710f7f980e13a8ec1950000a300c0420d101d08c18d1957246d11550a91186ea6dd43418d0007c91183fb1180000a300c, 0xb814619803203200000f90019800000328c1970000708865dd85a1886fb15e6673ff65d3460328a82175e988415e00000303203200004604e05306b13b0b10d104919207b0221421960000d10a30421556d172418d00c02542e01601d448013, 0x130a304272472e1966d10d10250060325dd0b80271657f93ff18f13a18800000e01304604e0630a30e10420b104305306b0700754801b306f07e0b800000307e07e0000d102501304604e05306b13b0700061886fb10f02715e19716918f, 0xbb09d00000529919b00000304d04d0000030b40b40000031991990001ac3441990000d10a30421556d172401672e1881931653ff3fb6dd7be1205697bc70c0e71606e970740d3f873319700000e01304604e0630a30e10420b119302907e193, 0x16e8e257215219c0470000053e419c00000e01304604e0630a30e10420b105306b07007e5e50470470000031791790000420a915500e01304604e0630e105306b04304a0490061990b407e0a673319042002d1426ff01180e04d05d09d19b338, 0x1d4487246d11550c51970a91653ff0403fb04b19609d04773343b70708840d70c1600400000130a30427241960d102504604e05306b13b0b107004304a04900d03e00602f01801719042002d14247e01180f80e23e08217910623204782d839, 0x6ff4060a50000d102501304604e05306b13b0b10a301604900670c0e71604106e98e90da13d14501202313a15e19e0000d11cb1200a30167be5697bc70c0e71606e97073f840d7330c500018d0a300c04201304604e05306b13b42e0b10d1016, 0x18f0a57be5697bc70c0e71604106e98e90da13d14501202213a15e0a500018f0d10163fb19e0889107010a54201896ff0690a500072e0d10161653ff18f6dd0c53fb19e0889107010a54201896ff06919f0000030690690000030a541772e725, 0x72e0130a30db00e04604e0630e10427b70d102505306b13b0b101604307007548000619f0a53ff81d6f57b304521515619603215e1b106f0274d34d17f965610806f00072e0130a30db0d102504604e05306b13b0b10160490066dd8c0120, 0x7b32153fc13f1537317074060e715e0000d172e06f12d0b11cb1656dd3ff06f0000030a50b10005ca34c0a500072e0a30427b70d102501601304604e05306b06f7af20f8c07b32151960271560fd06f00001304604e05306b00619515e027027, 0x4043f06f0d215e10b19e19f0881a07076ff41770118e18b0273090270000a30884067070a41291a00000a300c01670c35b43441073119f0000a30167c96f51031956ea0883f616019e00007d00f8f81950000a30427b70167af3ff81d6f5103, 0xa903202700007d8cf0880000160a300c02770f04242e0d101d4480690403ff08c06f43f0a915516540606f0000a30427b701681d7b32153ff01315e16572e19618b0b119306f0000a301611e8fb0400000a300c0d102542e01601d44801318d, 0x8557430b385761750c1502e428626917c0b10000034b208c00007d40006f0000093c603200001d44801304604e05306b0490160d10a342e13b04200c02775581706f70c0e76fc7746e90d51cd0456e86d27af3ff4180884421451650b8193022, 0x17115e0f710b0000030f70f70000051d415e00000331411e00000310b10b0001ac18610b00080952b0d100075c3220b80000030b10b10005ca32a0b10000c308306401304604e05306b07001908c0b108c00000f00907d0036d403e0063df433, 0xd110b15e0ee17c1110946790fe0940000030940940000052b717c0000a600104604e05306b07004304a04905115e4fc48e4d02f815e00000315e15e0008ce3ac8c515e3e815e0005ca7ed15e00000305105100001304604e0af10b81a11e1db, 0xf556f0ee00007d0032d015e0004480270c304208e43074f77c0bf0b28176e815701304609911610403270606f70e7750f816900101d04e05306b07001906300e0063ff6616fc1f58e96f538c4110453f64357017181651ff08c0b11920220b8, 0xd03e01700606409407a08223e4700893f644847e1040bf0b281709911603271215e7183693ac09206f70e16974f00101d06300e0b11920ee0b80f06fc10b1d711e09200000309810b00001304604e05306b0700190d167910b0fe2380ee17c, 0x47017b0893f671215e2fb71809208c8ef6fc10b1d711e1b40f01710300b80f70fe0d00ee0f56300300000052120ee0000058e40d00000030d00b80000030300300008440300300000270c304208e4307066e801304604e05306b070019018157, 0xfe09200000545808900000310907a00007d2b10640004480270c304208e4301040bf0b281700103206401d01304604e05306b0700190630af04304a00d03e01801700e0066e870674f15709916906f77c11670e7750f809407a08223e28647e, 0x3f10146ea06700041704208e1042d80640be6e97509103fd0946f43ff0676ea06700007d3540940007b209220f0a009200000101304604e05306b0630af00e00666110b1d70146ea11e7c91b417107a0b80f73f30d00800ee0890f50c60ac630, 0x7d00f77607b0000096f80670006e51720270147166610300000090dd02700044801d0270c30420320bf08e0b243f4301040300be06470e7170926ff06772608c07b18e73070140701d0000c304208e0640be1040010b26ff2d80674406d30e5, 0xf0038050dd00008e0a30270c31040940bf00000f42f0940007037737756e503008c70e0940990b203000000f4020b200000f0091260990006e503008c0920427160954186ff7254134427240940000090fc0920000420c306707b08c000, 0x170420dd0920f00f70990b20c33ff3f471613b4260f80146d16e97504414426d27253fe41841e3fd6dd6fc11e7330d20c105402e10222347e0e617b23e08212b13a1560fd11e00000f00317611e00007d42b0f800000f4240f700000f8ff0f0, 0x1261260008cb69312600045503c03c0000030200200002b61fe0200200006e50bf0420920f00990c33ff3f44260f86d10b58e94426d211e00001d7037736e50300bf08c11e03000001d6e501304604e05306b06304304a04900d03e00602f018, 0x3011e7756e501304604e05306b07001904304a04900d0420dd0920f00f70990b208c0c30253ff70e13b42607b0f80140956e97500b58e94186d208844240d6dd7246d13f80da02041d19618f73313d14547e19301215a03c3d41260f7000003, 0xf07d05805800011711915e00007d2e612600000f42c03000001d6e50308170f701d0000f711e0f700011e1266cf11e00000903a1260001170ed11e0001170de0f700001d70377377503011e0f708e0a306f0c370e03203000001d703773, 0xb01d05306b0700190af04900602f0a90ca16572f07e19602d82d16e0b473317640d20123226717f1607004745e71803833f480d71568b18600b00007d3351860000031761760005e45211760000030ca0ca0002b61fe0ca0ca00000900b00b, 0x11e6e50287550420dd0920300db0114450c37246d112642e6e902000b1976dd3f900b0000f77552b311e0420130db7244167574156e50c342e04604e37301812a00d03e04304a0112201260921556d115e40306707c44500e0630e10dd028058, 0xe10dd01d07001904304a04900d03e01801709c7517070670284391651030d53f602d1601530d73fa7330c105402e0ff47e47423e1060820280008ed3f640c71902d0003ff7af0c30167243f913f10316518819302800001304304a0493730f7, 0x2870c0677bb7197bc02d7241553f90581651881930280003ff10340615305800008b3ff7af0420c301600b01304604e06300e40b1650d27c41030c03f57bf7c01530d718a18902d0003ff6f58a86e601304604e05306b0420c313b01600e063, 0x4441651030130d200104604e05306b6f504515609202500b0700750430171301828850e62ec1c34c453063b0510af0007af3f915313f3f57190580003ff0420c30160927241550a91651030581530e78e902d0003ff2967af0420c301609201d, 0x5306b0700754800230660bb0d01515e95f07eb0660000300420c342e00c0280013ff6f504501304604e05306b13b09202500e0630e10dd00b07000602f27616f2372708854d12740bd5070db0000030bd0bd0000303ff0420c342e00c02802d, 0x10c3f50af0db7253fd0667330a61411020280000420c301670f01304604e06300e0d70660bb08b7bb06600070c1600bb00009202500e01304604e0630e10dd04200b06614e82a81887a8e316b5725f05dd0660000420c301609202504304604e, 0x7193f46d16f643a3fe6d20660000420c301675109c12914f7c95500400000420c30166ed0d50400e702d0000420c300c01304604e05306b13b42e0167b70300920dd01d04304a04900d7af3ff81d2966f504515602802d4441650d2103058215, 0xb00601215a0c656b1521260000051d10ff00001d0c30160cb01304604e05306b13b04304a04900d03e0180170060da3fe02015613d47e01223e0c608215d0db00007c0af14f6ea5507c90cb0000030cb0af0000c301670c14f6ea0677c9, 0x4604e01812a0160cb05306b13b02500e0630e10700196d243a4347246d16dd4154161480a918f04b04773340d0a670007e3f482d16e0ff1f92015e712605108408704700000308708700000b01304604e05306b1264c86566b65e90b83e2126, 0x2d04006609c6e970703075001304604e01812a00b8177740160cb02504305306b07007548001900605f0840b80743e211a1430c669906e1860510e905100000305f05f0000420dd0920c300c02802d01d42e04006609c6e90db707030750013, 0x18407500000f2100740000030ba05f0000420dd0920c300c02802d01d42e04006609c6e90db00b8177740160cb01304604e05306b13b02500e0630e105112688427016e2368854d12745fa8795070010b76dd0510000420c342e01d09200c028, 0x75001304604e05306b13b01602500e0630e107004304a04900d03e00602f0180170478e916005116915605f6d10740fd43a4390d78c07253fd0757330c105402e10222347e8850e617b23e08217e12b15d23226717f10d7c1572812047000003, 0x4604e05306b0c313b01600e0630e10dd04304a04900d7246d11550a941541618f0b404b07e19609d0ca0a614a7332d707614205f0008c01650a905f0000c30d20b01550510000420dd0920c300c02802d01d42e04006609c6e90db707067030, 0x8cd8ce31265d8d41130ac09b5302b404700001d01304604e06300e0420dd0920300c301642e00c02802d04006609c7507076e90670db0470516dd05f43a6d27258e94160741600d702800009c41075075172f43907400004201309205105f02d, 0x2e48ce23e4664701273f67190fb4401f511b6fc1b904700011707d00900f0030050146e50ce43e4337437054286ed15715b3784000ed8171166ea89e8550b30016de35d6d37263f68ef71911417441c0616fd09811b06e8c68c764b8c809a8a3, 0x6e00007d46e06100000f40405f00000f03d03d00070504705104700000f42705100011700907d00f0034330ed8178557430b30146e57054286ed15715b3786ea11640042a74f0ce04731359e28110a6d464b2a70068a303e5e32ad2d98a5898, 0x43e4092940760760000280a30c308308e06e00b01d01304604e05306b07006300e6cf00101404703d40505f02704c1047067c912007420c4285690766e73fb1b407a18f0ad0b86b608014c0d80760000030ea0760000030ce07400000307d8db, 0x4417270543e0516e60280000280a30c308e00b81701d3ff66181d7c911602704417270510c4280514647066eb06f6fc1f507a38c43507a00000907d36b07a00007d0440440000280a30c308e00b81701d6cf01404703d40505f02706171714f, 0x7117b88623213a3c95af0b411527c0200000030710710000033e607a00000301b01b0000286e50766cf0140760000a30c300b81702870377302708e7756e501d3ff0446eb70544607600000b81701d02808e0a30c30763ff07a7c9165116027, 0x1560fd00600000b8170287037730760f03ff0420c30f86e50990b208c0e70b501b6e901304604e05306b13b00a09202500e0630e10dd07004304a04900d03e00602f01841872543c6dd0da3fe02015613d14547e14a37201215a23e03c22307a, 0x1301701802f03e04304604904a04e05306306b01d00b8170286e57037730760420dd0920f009908c0c33ff00a0b25500e713b0f86e90b50200956fc3f44136d10d740b72f0d243c0887253fd7330c105402e10222347e0e617b23e08212b13a, 0x1304601d00000e01901900000a0180180000037e50180000130170170000032ea01700000601301300000332801300000d00e00e0000038cd00e00000b06b00d00000600b00b0000038c800b00000600a00a00000359e00a00000600d00e, 0x2e0281e004e0000130490490000038da04900000f0ab0460000060430430000038ca04300002e03c03c00000332f03c00000602e02e0000038c902e00000d0280280000038cc02800000e01701801301900d01d00600b1070f44714911ba020, 0xe0190420c300c01608c7134260f80b501b01407b0f704609202501215a06b0e337078107007600000353407000007d15906b00000307706300000a0540540000038c505400000b05305300000382805300001900600e01301800a01d00b00d, 0x28d07e00003c01d04e0430190540420990c30313f46d108b00c01608c7134260f80b501b6e907b0460920dd0da3fe0636d215a12d07107607728b88246807037907a0000280420c301626c25507707700000307707700084460607700003c00a, 0x25609d0000030df09b00003c01d00e01909908b0420c30313f400c01608c7134260f80b501b6e90140460920250dd07606308208308780d0760000030eb08700000335a0830000038d408200003c01801d0420c30460dd07e0fd063080000003, 0xf78170420c300c70301608c7137750140310993f407a6dd6ec0760760000190420990c30313f46d108b00c01608c7134260f80b501b07b0f743c08808007609b24b09d88208307011107600004e0920250dd07717e27009d60409d000005]
private def sub_c_0_10 : List Nat := [0x1908307011107000003c01d04e00e02800a0420c342600c01608c7130f86e93fe0da0f781770377570e09503107b0990460920257b70dd20f6d106310c12d15a21507141323526c25506b30930c07707a85207a00000307a07a00084460207a, 0x7246ff41307700001904e0180420c303100c01608c7134260f80b501b0760920f781770377570e09541872501443c6dd07a18f6e93fe0da07b0250dd07088236380d78107708707108865615a08927457082d8391947700700000030d9088000, 0x420c30160920250dd0f708c00c0314260148177137037750f86e90b501b07670e09541872543c6dd0da3fe07a18f07007707b65d07126c08309988400c0000035fe0990000030830830008445f708300001908308780d07b0000c301612d04d, 0x1f06970771808b71907041770118e41b07607600000307607600084469007600003c04901d0130420c300c6e542e71902d0110460160dd6ff0a70700763728488224bb82a1db5b50700000030aa0760000030700700005e477907000004e028, 0x7bc41b0e75507506e93a813c04b0000030d607b00004900e04e02834665d34500c02d0110420c36e542e0160920250dd3d407670c0e707c4346e96dd0823fe07126c08307727007a00000313907700000a0190420c300c6e542e03002d067183, 0x70c0e707c4106e96fc36a1c44716fe1ba07a49122308307727008c00000307a07a0005ca31a07a00003c01801d0430130540190420c300c6e542e03002d0460160dd07a08812d0b019907b7246d16dd0297c912004b3688033fb4725697be0c5, 0x7673308c0000030c207600034665d3450420c300c6e542e03002d09202504b6d272508c06770771812941708b1cb7011c472e3183d407604b00004900e01301900600b00d01d02803c09204204b1557256d265d00c02d0110c36e542e016025, 0x80309b07153b23501e06b01e0000052b409b00000382409900003c01d0420c30460920250dd07b10809500000a05404301d03c0420c300c6e542e03002d0460160920dd06718301f06919570771812908b1bc0620703687241554174683fb43b, 0x2620a900000301501500000c0420c301670c6e542e02d4104166fc04082109d00003c04904301305404e02800e00a00c02d01165d34604b0010420c36e542e01608c0e76e90820ac81770c7741130460920250dd1b74346d10950990bd165530, 0x4e05305402800e00c02d0118170420c36e542e0300160920dd65d04b08c70c0e777407c7506e901e6d27251558e936a41009d0620bb47247108b1ba7176fd49101b01506a22324a47c07701a0a90aa01e0000030aa0aa0005e451b0aa00000f, 0x65615a7eb24f17947c2353e90ae14b0b200007d1d90ae00003c04e05302e07c56c0773f32215ea47c3e90770000033110ad0000030ae0aa00000329008c0000540430133a83a747207f00000307f04b00004904301301900600b01d00d02e03c, 0x4901901304301705401d03c04e02800e00a02e05309204200c6e50c342e02d03075001670706770c07c04b07f04043f15582116040d4346e96d172413f09d6fc01123882e0fe0253978177740460dd4724681060aa0760ad3fb733190077, 0x1e00c02d0110420c36e542e03004601609202570775006770c07c04b39782e07f04043f82115516004d09608c0b20b306b6716360b42ec5a80b56b603b6670b808c00000590a0b800000303b03b0000033370b500007d18c0b400000f3890b3, 0x7d00f7d108c00000a03c01801d0420c300c6e542e02d0460160920250dd00108c09c0e712914f06718301f0697c91bc08b0700624177241554163fb43b73307609904a07b3010b20b506200000580c0b200003c04901901800a01d00e001, 0x6e542e01670c06714f08b7196ea91002d06981a18307041770141b4167ca7cc1207bc7c906201e0110300460920250dd6d11553fb43b7be73372e7d031908c0877d43977d504b0b802b0b50b21a807b46804802b0000030b80b80001ac2a40b8, 0x18e41b41e02b08c1cb72e31808780d1492360ba0c21063860ad5d417a0830857eb02b0000030850850000190130064715db20d0c200000590e0ba00005401901300612d08780d1493a24715db20d08c00003c04900a01901801d0430420c300c, 0x9202501e06202b09c07c70775004b06739707f08704004d72515541007a35b01e0006e50c301612d04d7240bb41b04d00004900a01705401900606201e00c02d0110420c36e542e01609202514f70c6ea08b81a067183069910719070417701, 0x635bb0840ee08c4aa07000000580a08c00000318508300000f00305505500084405505500000311f07a00000315c07000000d0620620000038d906200001e0420c300c6e542e06718770712902b00004901900c02d0110420c36e542e030016, 0x3630f40ad08c15d07a00000308c08c0008cb5a708c00004902e00d00601803c01d0430420c30166fc00c6e542e0e76e970702d01181770c77401e0300460920dd35b41b08b09607007a7247176fd01544206a0556d208320d07e84880f80e2d6, 0x3c04906200d01d05402800e0180170420c300c6e542e0160e76e903075002d70c07c01181777401e0460920dd4106fc07004041607f7246fe43a08b09607a6d27176fd0803fe07e01b01506a06347c0550830821ba8482d22d663c63949101a, 0x42e0300e775070701181777401e0460250dd43a7246d141518f1690a00382961650aa19801556909946800147c0ba81a31907b01a8852ec0b21c30ad17615d2352550a968b4ab1a717c0c200000f3170ba00000303803800002e04e05300600b, 0x460920250dd6d118f0c51690a01650aa19801509904a46847c07b2230c601a1c302f4710ad20d16215f5b75580120ca0000030e40c600000372c0c500004903c00d02e04304e05301d05401700e02800c0420c301670c02d09207a7254346e5, 0x4007004d0ca4421ce8c00a01200ce0da17d30c30920f0410637175690b415a28b40c07146810c23521568b38504d0000030410410000032310ce00004900d02e04e01d03c05301705402800e01301900604300c02d0118177746e50300420c3, 0x2500c02d01102b04d0c20420c301670c07a72543401e0460dd6d107b18f1691651980990d200014939780d2ec0b21c363e0c200003c01301d00a04e04302800e05401e0420c300c6e542e03002d0460167b70920dd70c0e76e907a7254340c2, 0x2b04d04d00000304d04d0005e44b304d00000f14d02b00004904301305400c02d0118170420c36e542e03001609201e02b70c0e707a04d7747507257c84347c70d243a1ce8c03a20401203094720707bd3a17bf7c618101e00003c04901d092, 0x1070f14714911ba08000000f8f707a00003c01d04e02801701804301300a0420c300c6e542e02d0460920dd18f0fd0800636d215a28b07104a26c0f402f04d46007004117d6ea1291ce04d00007d1f007000001d03c0420c30460dd063012162, 0x700d73ec67f0505a823537017e0d906d24b0c10b70bc0fe0db4b06fb1100df0000030db0db0008cb6ba0db0000031000d900000a0136b60d211010e08c19a87901b0d60d700000316a0d60000058eb0d200000e01703c01301900d01d00600b, 0x7c01e0110420c36e542e0460160920250dd02f0800d70df3ec0500ef0e14680f52550d917e39782e0b324b5a868b0b40800000031230e100003c04904300a02800e04e01902e00d00c02d43407c01e0110420c36e542e0460160920250dd460, 0x42e0300460920250dd04d7c907a1958c06e61036f56ea1291698e907e07c4340637250820843fd07508022326c04a4912211ba4711070d73ec67f05017e06d24b0c10b70bc0db5133336fb08961a04d00004903c04302801904e00a00c02d434, 0x75006770c07c07507a2233970fe23807f04a04007743f65615a65d08908767f60408008400000307e0800005ca34707e00000500313607a00000500313507500004901802801d03c00600b01301900e01704e02e00d05300c02d0110420c36e5, 0x5eb10e62d0b70c11b404b0000051fd0c10000030b30b70005ca19d0b30000190505cd8a71b46fb0d005e61f08900000505e05e0000420c300c6e542e02d09204006606600004902803c01904d01e00c02d0110420c36e542e030016092025707, 0xd72380874b008007949708900000307907900000304f0d70006b610e0d262d0c11b40c100000687b0b749708900002800d01d03c04e05301301700e01901800b0066e522304a4912211ba47c4711223a90ad04b0b80cb3ef2830896566b60d2, 0x253973a938b0874715a80ae1991ec0703f36d28d65593fe0db00003c01804901900e00b00c02d0420c301604d01101e08404b0750cb0b86e50460920256b608988825d8820c162e38b3da62b08900000e01900b6b610e11065643f0890c1397, 0x2d0116e50460160920250dd04b02f0750b80cb43f0890db8a73f305a4c80700b44601620ef02b0ad46801a47c3b96d212d08758385a08900003c04900e01301902e00a08900c6e502d0420c301604d01101e08404b0750cb43f12942e046092, 0xdf0000030e40e40008cb6a10e40000030df0df0008cb58b0df00001d01305400a04e04302803c65d0420c30460920dd0634c880336807007146846026c0ef02f0db00004901800a03c04305402800e04e05302e0190420c308412904d01e00c, 0x80308a6f63a908007a0e60e90db0000031400e900003c02e00a02800e0420c30460920253d41676258855b30e40b45e868b2350e600007d1ae0e400000d08a0e487d08a0000030e40e40008cb5930e400000308a08a00000d12d43b0df0e45dd, 0x6d27250a43a980341707a6f60e90b705c0800e60d63d416741b0a116e70108340b2d65e10a10000030f20e600004902e04301305400e01908934665d3450420c30841297c904d01e00c02d0116e542e0160920250db05a0820334720df6d2725, 0x8965d3460db6b60a10638033686d20714680df26c1c502f4600ef06300000e05400601901301d03c0430db0d26b64bb08911134665d3450420c30841297c90160e706700c09c14f04d01e6e542e02d0460920250dd0820330810df08a472468, 0x5400b34506315a0123720420c30841297c904d00c02d0116e542e0460920253fe8030df08a6f67250803d416756688427016e5b08333d387a6180e966e3e208900001d01305404e02800a04303c0420c30841297c904d00c02d0460920250dd, 0x6e542e02d09202543a12d0400e343f08900006309b37234511106b6fb0d062f06b00004900e06301208404d00c02d0110920250896d206b0df08206b00003c04e02800e00a15a0420c30460920250dd6d207112d23506b06b00003c049043013, 0x4901900c6e50420c308409c06643f0160e706712904d01e02d01142e09202506301215a06b0896d27253fe0a108a0800e304d00000d02803c0190d06fb09b3724170a16580e92230750a100000312e0a100001906b06315a01204d0420c300c, 0x8704b85a7f908404b0000030840840008cb5a108400004902001904204d7240c301600c09c14f0e71291207bc6d17c93fb7be09215572e06318e0b018f02d0110250e308715a7eb23604b08504b0000193451110e606b0006fc6ff406063000, 0xdd04b7076e906713f70c19807c43418f07507a6dd2233970fe2380da04a4910771ba65615a65d5c84c84792b90e404b00001902009204204d1556d172400c02d01e0c301602509c0e712943b14f7c912018f3fb7bc7be72e0630b041718e06b, 0x921556d101e0460160dd7076e906713f70c09d0bb6fc77407c43440d0ca07507a22326c0fe23804a0770760aa7eb3fb17973319006b00002004902803c00d01d00600b01900a02e00c02d0110420c36e542e09204d1556d172401e046016025, 0x9c0e712914f0677c91200261183fb7bc7be7c00c015407609904a46807b2233010b21c30885660750af0b50810600395301a70790e60590b102600000305905900004902001902801d03c04e04204d72400c6e541b04b02d0118170c342e030, 0x260400cb06677409c43475007f07a0d918f1690a00f51650aa19801509904a46847c07b22301a8850e11760a900c00002004904302803c01801d02e00b01900d00c02d0110420c36e542e09204d1556d172401e0460160250dd41b04b00106b, 0x3ff0f042e0306f50458a87c90460920250dd5278858871c303463a0d738b5300798790590d001e62b02600007d3c001e00002004901900d02e04304e05301d03c05402800e0420c30460160920250dd00c01e04d6e502d6d115503042e011817, 0xb00d02e04206700c0c33ff0f042e0306f50458a853007987905964f19b04006011a1b44a104000000587604000000e0490620190420c309c00c3ff0317c90166d00d763a0d911102d00003c04906200e00b00d02e0420c30160e706709c00c, 0x42e0677192967bb0306f58a87af01619a01b6f40583f572440b16509104d0d606604d0000053c306600000316d04d00002000d03705919b04b00000303703700000b00d04206700c0c33ff0f042e0306f50458a85300400798790d0059040000, 0xf042e0306f50458a80460dd6b60d04c805904087914c04d00007d1eb04000003c00b00c3ff2960420c30160e77bb0f042e06771908b09c3730308a804609202502602d0408888488311c383304b87904d02d00000a04e0130420c300c3ff0f0, 0x3c01800b00d02e00c3ff2960420c30160e77bb0f042e06771908b09c3730306f50317af0460920252bc02d2ec82230183370f04d06605915101e64804d0000030660660001ac0660660003f43f58a86e882606600003c00d00a00c0420c33ff, 0xd217c8825ae04b00003c00b00c3ff0f00420c304609202500586c3da83364837200500003c00d02e02800e0420670c300c3ff0f042e04609202505904b15101e36383164837215a09b65f87a33800523d0b66bf613235005000005248005000, 0x3ff2960420c30160e77bb0f042e06771908b09c3730306f57c90920250058852ec0b28871c30c202d01215a04b05915101e6130662357686bf57736a10300500007d26a06600000b02000c0420c33ff0f042e0306f504587b87d07949f0374a9, 0x5708b0420c30310160920dd6c266737904b24b0d90590b80660e463a6bf15a2355e804b00000f07d16c0660000030590590002b64fb0590000030a804b0000540b03a266701e00001d00b00601901300d02e02800e04d4911ba47100c7af3bb, 0x86c3e206d28566802d0b800500001901804906200c3ff1650f00308a87c905708b0420c342e6f504503101609202501e04b80d1490d90b863a01215a09b11363e01e00005305400601901301800a02e04906202800e00c3ff1650f00308a87c9, 0x67102d00000301e01e0005ca01e01e00075f35201e00000d01d00600b01301900e02e01800c0420c33ff0f042e0306f50458a80312967af01609202509c0e73730677bb71904d4913bb1ba47100501b0a06f40583f536a72470f40b3a916501e, 0x310d507f7af16901b01e0160d917c0f511167988236357004b00001900e00c3ff0f00306e60420c342e00575101e7076f58a803181d7af0160920257b718601b0a06f48e90580d571772421507f4397b316508b1010d937002d01b000111149, 0x603c04300a0420c300c3ff0310160f042e00570706770c0306f50458a881d7af0467b70920dd1038e90580d50bb8ed2157257b341004b08b7176fd01506a0550831c63728482d64c85b704004b0000190420c300c3ff0f042e0057510306e6, 0x4e0280420c301600c7af3ff0f042e0057510306e604b1654397243f97070671d38a80926f50581634186ff29641556901b01e0310dd09604d0c44720d910637e07f0ad0e675523a03802224a17926c2550e104d00000312104d00002e00d01d, 0x7d1e505500004301302001700e0190540420c301600c7af3ff0f042e0057510306e604b1654397243f97070671d38a80926f50581634186ff01b01e37e3a70fe23847208c10637b87d3630ad0e666c0380d00e0669038000043013017019054, 0x150d947c37b47247101a1c60ad04110507046003800000e01900601300a0420c301600c7af3ff0f042e0057510306e604b1654397243f97070671d38a80926f50581634186ff03170c01e0450dd7550380d911137b4711c60415ce055038000, 0x250dd11114937037b6714720c501a0410ad07010546005700000d02e04e05301902800e00601305400a0430200420c301600c7af3ff0f042e0057510306e604b1654397243f97070671d38a80926f50581634186ff03170c01e0450dd03807f, 0x420c33ff0f042e0306f50457af0920dd47247101a1c60ad04110507046005900000602800e01300a05404302000c3ff04b1652960420c30f042e0057510306e64397244155690383190ba0167af3f97070671d38a80926f50581634186ff045, 0x7516e604b16543972405816301b03170706770c01e0458a87af0dd01101547c0570591060c60ad46828702f0ef4600700410d20c50660d10150000034bb8d78cd8ce6d47af66181d1c67b35d446406600001902800e00601305400a04302000c, 0x43972405801b70706770c01e0458a80460920250dd0410e40550400100720b905733307986c71c0d80100000030ec05700000301001000004900d04e02805400e05301703c04302000a01300602e04d09200c3ff0f00420c301642e0306f5005, 0x420c342e0312967af09202500570775101e01b04b16543972441556904d0380ba3190157550100c505702d37000500000602e7af0d20c50660d105700003c02e00a01300d00b0420c300c3ff0310157550160f042e0306f50057516e604b165, 0x2ec7075308258fb01b4cb65628a8eb5ba1b417162d5ea04f1098cd8c78d764b8c901e00000336287b82a82d62e64f80980d0568cd10a8ce76b5e06d420d01b00036229444401500002011117c03787d36366901000000600e00c3ff0f00306e6, 0x42d36280c8851c380641b01e02c12c2ec74653042e70701b02d01b0000034cb8eb6565305ba0c90c73736ea12c1b428a0fc64f1cb86c1285e902d00075778e03f74188d74677602c0000036cf42d36280c1c37a872e80774188d74602c77642e, 0x42e70713e01b2157017b301e20f01b00000380653001e37378e0c774670742e01e00000353016103412c74188d0fc74677642e8f87072ef06c8258fb41772512801e8a74cb04f87b8cd64f05601e0004bb6564a75e97f91b14a401e00043f6cf, 0x874180601e4336e511902c00001501b88788501215a4a701b00000372080601b6e501e6cf4374447120c90ed2942ec1c353001b0008060de12c74188d43377674601e00072080643f3626cf1c388788542d0347b716111912c2ec88d746, 0x6b688d7416cf4337467766e514742e70782528a80412f07e03f00000309872000874188d0905270376cf4337460ab32f8c964b5e38988672e603800072002d81700888d43f6e570301e43777374313877571670e40003700080602c6cf0ed02d, 0x4a94bb8eb88825d8528825ae7f304b6cf4337467766e51191522118915bf56f83986a4d013302102100000372080601543f6e54377120c92110de0ed04b0000037208060154a73d14b18844a903f43f6e54377120c95072700de0ed03f000003, 0x372080601588685a5dd13104b2f14a96cf4bb6b68eb88825d88288401e62c6e53454d242d1195ae12c1522118912120fc5bf56f83902a5b06ea70c1b28fb28a14016772512801e00081a7208060153722b41b074188d09003f88685a1312f1, 0x4a98045b087d36302a3456c561a2430210005ca02a02a00075f35802a00000301588685a5dd4a988825d8828842485ae1670390a56c202100000309801b03801215a01e01e00000381a09872080602101e02a12c78e01e00074103f09002a000, 0x2a0000031085270246d43282ea59e7e58c882832f1614a73d14b188472c0e24a980474387d83102a2e765302a0000033ff7af0158d78cd8ce6d43282ea59e8c58c882837201215a2b41080d84bb6b68eb1c672c4711063110214a788423616e, 0x3800056f6d050703a00002256e03800000388d7684ae0230226fc5807bc7c04961544447220fc4337b721511c72506302200000803a02c02c00001502a65665d16649d82d49f8d602a00000372000802401532f10852702a04b7224330ab746, 0x81a01e7af3ff81d0247b309046402100802a3f33467f912414602c10e02227088423688516e25603a27401e00000302429601503e8d78cd8ce6d48c88280384582123c37f34ff25309f0220f25721e60a56160220000242960388527eb03a25e, 0x8602200072001501215a2b40d88eb0214a988825d4ce0210000037200150d88eb6b61b07412b415a0128d78cc6d43288c78c859e7e58cd8ce1e08318864ce25d0b380472c28d7af20f0a203f5e24428056e013802100000372001503e035098, 0x5eb28a72c7af20f02d5e281703701b1166cf1eb4338054d17460ab02a0001774a70240000037200156d48c800874102234565d3464d21081681770f90343d14a923616e4bb8eb87d8315b006602d03f23d8228056cf43f5306e5073022000173, 0x223c30152564580243f33461101244a282a02a82d4c91c30d48091d487b0087416d48c803502d01b10e8294024bd0736cf6e543f00800000372001501e03e0210222564580241243463c300888d7416d459e32f0356b61104a225d87b82d0b3, 0x56f50450460920250dd4a256209317800807b0952ec01202600800000301503e8d78cc6d43288c78c859e7e58cd8ce1e072001e0210222564583c302434612402a3f31104a267f87b0b35eb0087af89e11d0a244200800000372003e01e021, 0x42e03181d0160920257b775570f37b37a70710c0e74642150690100b705c8791860b16f43fc72540616500881288611001b05d0123421475830080003638311108910123d301b00003c02000a02801d0420c300c3ff0f042e0307187070d2656, 0x65e3ef01e00004900605300c3ff0f00308a88790050b70080111117af0c50d26b66560420c303129601687d36383111001b6c509b07c4ce70c0397bb01000001901300e05400611117c00c7af1c64710c56b66560053ff0f00308a86e60420c3, 0x180080111110f517c00c7af1c64710d26b60053ff0f00308a80420c342e0160b78790104a203b7077180e73a981a06001e0c110e61e0b856f00800000603c01d00d00b00c7af0c56560050420c33ff0f042e0306f50458a801209b2bc113491, 0x6f50460920250103ef86c3da4912bc45e62b61323501100000600b00d01d02800e03c00c7af0c56b66560050420c33ff0f042e0306f50920251111490080103ef86c3da4916bf2352bc61345e0080005eb66988201000001901304900600e02e, 0x18601e0e44bb04609202502116e23688562c5bc37202100000600c7af0c56b66560420c33ff0f042e0306f50450dd4ff5e924b02916502100002800e6665e823501e00000600b00d01d03c02800e00c7af0c56b66560050420c33ff0f042e030, 0x6d02916502100000601901305401702e00a05300b0920251b15dd0e400c3ff0f00308a80227af1c64711060ad6b66564bb88423688561a86a28756302f11202400007d3d902200003c00602e00a0420c36566b600c7af0c53ff0f00308a8011, 0x3c0240420c304609202556388785a5b102400003c00c0420c33ff0f042e0306f50450460dd85702402400000402402400080e1255af49c1c102400000602e0420c36566b600c7af0c53ff0f00308a801118601e42e6f50450dd0210244ff5f2, 0x4bb0d21c647100801134536a5d46d21633f944272400800003c00600a02e00e02800b01801d00c7af0c56b66564bb0053ff0f00308a80420c30460920250dd01118601e0e402123526c02f11202416e1b15e908010115516508802907b011000, 0xb05334665d34500800500c0420c33ff0f042e0306f50450460920250dd1ba20d4912232bc02f4c80700e44601620ef02b0ad4685b74a601a8888481c32356328336fb61a01100000601300e0190050420c300c3ff0f042e0306f57af016092, 0x4302e05300800c0420c33ff0f042e0306f50458a80460920dd34565d01147110636a0160ad16304123526c0700e404002f4600ef04a4682bc01a0c65b73ed88884861a6326fb01100000303601600000600d01d00a02e02003c04305402800e, 0x2bc1064914711ba00400000a02e00d01d03c00b05300800500c0420c33ff0f042e0306f50458a87af0460dd0220e40044c811215a2bc02f04a4912212833bb61a0040000040070040004c849c00700700001904e01300a02003c02805400e017, 0x1600001303c00d01d00b01100800500c0420c33ff0f042e0306f50458a87af0460920dd0414c816915a2bc4913bb3ef01e01018600700000a02e03c01705400d01d01301900600b00800c0420c33ff0f042e0306f50450460dd0e40044c80ad, 0x6f504a4910ef3ef02f24e22161a00500000a02004302803c0420c300400707046000c3ff0f042e0306f52bc01604a26c0ef02f01a00000a03c04e00d01d00b0070b401100c0420c33ff0f042e0306f50457af0920dd15a2bc0714911693bb01e, 0x250080110163ec67f0420c30070704600b400c3ff0dd14600522302f02b5734af24b02916500500000a02004300d01d00b00801101a67f0420c300400707046000c7af4910053bb01e00000d01d00b02803c0530050420c300c3ff0f042e030, 0x5a900400003c00a04304906200c0420c33ff0f042e0306f504501a8a800400704000514c0110087c90460920250dd5d05ab1c35270bc16563704801600003c00a02e02800e01a0040110080420c30460ae00523500500000a02004302803c092, 0x700400c0111726cf04401600000408e01100000881700c00000411e0080000050c30070000040a300500000a02002803c0430420920c302504600c3ff0f00308a800801100400707004046001a01e22302f0ef0056fb0165b789680d1c31b1, 0x46406f3f67036fc7191f501e0000070947050516eb0dc6ee02470316543e02400007d8e802400000c0040070113ff7c91160270446f46e809442870502100000701100403d40502770601e00000400701117201603d01a01a00007d42a01a000, 0xcf56a1060ef0ad46002b17883576802b00000f26d02b00000302a02a0005e453202a00001a00102900001106e02600000701100602502500000f09a02500000700c01101a00542805103201e0473ff66181d0217c96e66eb10c116024061775, 0x400701304e02e0087c902734665d15b18f02c07887955c02d0000030d30a225d02c00000c00801d01101300402601705403c00700a02802004334665d11677403d7027c917206f3ff0010471a50ac03243017102a7064a818f368144472468, 0x2f0316f46e802c09442807470503504402c00000931003500001100a0260070043ff0306cf05201404c03100000300f31303000007d0f602f00000400801d00701102b34665d7c93ff6cf0010141a50ac1b41714a802d15702a6ed42802d000, 0x2c00000500700401100c0270166d33ff0440246f544043d3b816502400001100c00400702b02702c0011726cf04402b00000400701102e00834602b65d02702d02f02c1691131a50ac5301b41710788794a855c02c00001304e00700400c011, 0x2601100708234665d02702402c0fd03302d4681500ad03522147c03603772a02f0310310000030370370008cb69d03700007d3dc03600000f0031370350000032dc02d0000040050070270160240146e56d37c917502c43e16502c00007d35d, 0x2e0088480408e24cb1b407861f05e03800000e00c00500d02e01104e05300a02600700401702003c02804365d34602b0820311167c901c05a3ff03302d0374681500360ad47c03528702b00000e00a00401702002804303c04e05302e00500d, 0x5a6cf1160140406ea77005503a00000b02e00400c00800a0d06fb03803a05a6cf1160140406ea8e205503800000305b03a00000800c02502600401900701d82205067f03811603d7c91723ff00104703903218f02a03800000331203900000a, 0xae5a83f36fb0e403863280903a03b11603d7c91723ff0010390470ce18f0324301ee5d102a1060e803e03200000303e03e0005e44b803e00000a02e00803a0d06fb3f305067f04077014c1b407861f05e03b00000b02e00400c00800a3f303a, 0x380000090cc00900007d00200200002502600401900701801101d02b0326cf03901400102f7c901c0ce18f6ed4282de02a02f00000c0040110076cf01411604c02705202f16902f00000805401701d01300600701101900402602500c02e00a, 0x2b05067f0097060386e506f3f603a0bd70c70738c43503b2ec4c963766400900002e04e01100700c00400802f3ff7c91160270160440240096e500102b05067f0380bd0780450024ca1b483920b03b0000030cd03a0000030380380002b6525, 0x1d02f02181d3ff7c911602704410c46401600100266102b0320be0642de0380e56ff15363a21439703a4076370b50b200100000309703a00000f13203800000700c00404e01100504906200802f0213ff7c9116027016001024045044002661, 0xc0093ff0457c902c11600900002501900d02e00504e05301100a02600700401702003c0280436b66566cf0146ea7c901c0da03903734603303602d46847c1502210ad03500900001100700942800100100000c004018005007011008049062, 0x260040190010c582d16e83901b03903402b01b00000819c15202b00000a00601301905400816e0010c56b66561b15e919183982d0d23ff0211c66eb16547134236901b14610e4a755e19401b00000600a6b665625d87b5eb0b719a74e01c000, 0x700400c01100802e01b0010c50d26b602b02d3ff0211c67c947111636902711010e63a04455e82e06617c02f00002502600401900b0080016b66564bb6cf0390143453460346e51080f92362705075b04a807984882911a02d000006008025, 0x113ff7c91160270160440e50a601600000601301905404906202600800a02e0250010c56b64bb01b02f17102d3ff0211c67c947136963a66639782e0e45dc01b00002502600401900800165603902d3461524a802d000006013019054049062, 0x2a01b0c52941643620150020994433ff03003901c36827b4724680351060ad01500000311d01c00001574801500000701101d0060250260040190640be00165602a0c501c01b0166cf0390143466e50bd5308888314a901b00000400c007005, 0x701801102502e0080010be0090646b66560152de0ac34631601b01c3ff0160025272ec00200002502600401900a6cf0140396ea17d01c00007d06801b00001d00601102501904e01300a02600700402003c0280430170540010be009656, 0x2b00100000601302600c01100a02e02805400e0170070530040190256b64bb7af3ff81d0090211c67c94711163690276660440360e402270510c0c60944646c55de80901500000c0040070113ff7c91160270447af0a01690946e8705428009, 0x15a01600000101201200000109b00200001e00100100000c02502600401105400700801301902900600b01a00a02e0016b66560020150146e56ed15715b1691161706ea04c0394053460313690470ac11347153020d0790bd87964f5eb1b50f9, 0xe6e501000000901a01400e00000400c00103c01e00d01d00700600b01301902602501102e02805400e0170530120167af3ff0090210157c91160270240440452bc7054910943bb1ba4713696660360220c60106c58793632f1009000001, 0x1501f03a06010b62f88313410f87a01b01c5af4a30e200b00007d1cc01c00000306501b00007d08f01500000f0f301300001100a00702500902600405401800101301900d01d00600b15716903003902c3692bf4714911ba001000001372014, 0x2901d01601e02e01000700800d02500105204c0276e80470946f409e01300b0390a00fd18720f0fa5e210c03a0601d613400b00000c00401202901d01601e02e00200700800d00b00a02501401701101802700105201309e6e83451110310fa]
private def sub_c_0_11 : List Nat := [0x700602900901902602500400501a01601201d01402700105206104c12000b7c90bf05f1046e714f56943e07418f11840941a2940c80390136d30310230a610800300100000315800300000352601300000e01a00c011009026004019002012, 0x5a3d300f00000100c11601a00000101000700300f00f00011700f46700f00000b00e70601300000500701143000e00000101e00574e00500000601106f00b00000100570200600000100c77400500000100703d00300000c01100e01001e008, 0xf00200200002e00100700800d01300b00200300501000a00602501401701101811134501501f03a06010b13462f8830a710f87a01c4a35af0e200200000100c08d00100000202901d00301e01301800f01a02e0160080120b50fa61e0b80fd, 0x7b30010000040050101d600400000402500900b00301300d00100600800713400400000f00601f00600000f00110b00100000f00603a00900000f00602e06000400000200e0040a0002000005007094004000002019004026009025039002000, 0x200120f001000004001003]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 12 12 4095 63 4526 111 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 946323 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
