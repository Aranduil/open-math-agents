import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 842400) = true := by decide
private def ptags_0 : List Nat := [0x330630004b0630001b0630007324b, 0x39063000650630004d06300063063, 0x1c03528b1c06618b1c02b18b00078063, 0x4947101404e48b1405548b1802b38b, 0x496710005d471000514710004d4710, 0x498710005d671000516710004d6710, 0x49a710005d871000518710004d8710, 0x51c7100049c710005da7100051a710, 0x5de7100051e710004de7100049e710, 0x564710005e2710005e0710004a0710, 0x568710005a671000526710005a4710, 0x3d4810005ea710005aa710005e8710, 0x396810005d48100051481000494810, 0x5d681000516810004d681000496810, 0x5d881000518810004d881000498810, 0x49c810005da810004da8100049a810, 0x49e810005dc8100051c810004dc810, 0x4e0810004a0810005de8100051e810, 0x564810005e2810005e081000520810, 0x568810005a681000526810005a4810, 0x4d4910005ea810005aa810005e8810, 0x4d6910005d49100059491000554910, 0x4da91000558910004d891000556910, 0x55e910004de910004dc9100059a910, 0x5a491000564910005e2910004e0910, 0x5e891000568910005a691000526910, 0x4daa100049aa10005ea910005aa910, 0x564a10005dea10004dea100051aa10, 0x568a10005a6a1000526a10005a4a10, 0x51cb10004dcb100049cb10005e8a10, 0x5e0b10004e0b10004a0b10005dcb10, 0x5a6b1000526b10005a4b1000564b10, 0x5dec100049ec10005e8b1000568b10, 0x5a4c1000564c10004e0c10004a0c10, 0x5e8c1000568c10005a6c1000526c10, 0x5a4d10004a0d100051cd100049cd10, 0x5e8d1000568d10005a6d1000526d10, 0x5a4e1000564e100051ee100049ee10, 0x5e8e1000568e10005a6e1000526e10, 0x5a6f1000526f10005a4f1000564f10, 0x527010005a501000565010005e8f10, 0x5eb410005ab210005e9010005a7010, 0x45661800554618004d461800454618, 0x4586180059661800556618004d6618, 0x4da6180045a61800558618004d8618, 0x45e618004dc6180045c6180055a618, 0x5e2618004e061800460618004de618, 0x5a661800526618005a461800564618, 0x5ea618005aa618005e861800568618, 0x556818004d6818004d481800454818, 0x45a81800558818004d881800458818, 0x4de8180045e818004dc818004da818, 0x564818005e2818004e081800460818, 0x568818005a681800526818005a4818, 0x454918005ea818005aa818005e8818, 0x4d69180045691800554918004d4918, 0x4d8918004589180059691800556918, 0x55a918004da9180045a91800558918, 0x45e9180055c918004dc9180045c918, 0x5a491800564918005e291800460918, 0x5e891800568918005a691800526918, 0x4daa180045aa18005ea918005aa918, 0x55ea18004dea180045ea180055aa18, 0x55cb180045cb18005aaa18005a6a18, 0x5a4b18004e0b1800460b180059cb18, 0x45ec18005aab1800568b18005a6b18, 0x460c180059ec180055ec18004dec18, 0x5aac1800568c18005a6c18004e0c18, 0x59cd180055cd18004dcd180045cd18, 0x568d18005a6d18005a4d1800460d18, 0x5a6e18004dee180045ee18005aad18, 0x5aaf18005a6f18005a4f18005aae18, 0x5eb418005ab218005ab018005a7018, 0x59452000514520004d452000494520, 0x516520004d65200049652000456520, 0x49852000458520005d652000596520, 0x5d85200059852000518520004d8520, 0x59a5200051a5200049a5200045a520, 0x59c5200051c5200049c520005da520, 0x51e520004de5200049e5200045e520, 0x4a052000460520005de5200059e520, 0x5e0520005a052000520520004e0520, 0x526520005a452000564520005e2520, 0x5aa520005e852000568520005a6520, 0x596720004567200049472000454720, 0x49a7200045a7200049872000458720, 0x49e7200045e7200049c7200045c720, 0x5a472000564720005e272000460720, 0x5aa720005e8720005a672000526720, 0x45692000594920004d492000454920, 0x4589200059692000556920004d6920, 0x45a9200059892000518920004d8920, 0x59c9200045c9200059a9200051a920, 0x5a0920004609200059e920004de920, 0x526920005a492000564920005e2920, 0x5aa920005e892000568920005a6920, 0x55aa200051aa200049aa20005ea920, 0x59ea200051ea200045ea200059aa20, 0x5e8a20005a4a2000564a20005e2a20, 0x460b200051cb200049cb200045cb20, 0x564b20005e2b2000520b20004e0b20, 0x59ec200045ec2000526b20005a4b20, 0x5a0c20004a0c2000460c20005dec20, 0x526c20005a4c2000564c20005e2c20, 0x51cd200049cd200045cd20005e8c20, 0x5a4d2000564d20005e2d200059cd20, 0x5e2e200049ee200045ee20005e8d20, 0x5e2f20005e8e20005a4e2000564e20, 0x5e3020005e8f20005a4f2000564f20, 0x5eb420005ab220005e9020005a5020, 0x556628004566280055462800494628, 0x5586280049862800458628005d6628, 0x45e6280045c6280059a628005d8628, 0x4a0628004606280055e6280049e628, 0x526628005a462800564628005e2628, 0x5aa628005e862800568628005a6628, 0x5148280049482800454828005ea628, 0x4968280045682800396828005d4828, 0x4d88280049882800458828005d6828, 0x49a8280045a828005d882800518828, 0x45c828005da8280051a828004da828, 0x45e828005dc8280051c8280049c828, 0x5de8280051e828004de8280049e828, 0x5e0828004e0828004a082800460828, 0x526828005a482800564828005e2828, 0x5aa828005e882800568828005a6828, 0x59aa28004daa280049aa28005ea828, 0x59ea28004dea280049ea28005daa28, 0x5a6a28005a4a2800564a28005dea28, 0x4dcb280049cb28005aaa2800568a28, 0x520b28004a0b2800460b28005dcb28, 0x5a6b28005a4b2800564b28005e0b28, 0x5dec280059ec280049ec2800568b28, 0x5a0c28004e0c28004a0c2800460c28, 0x568c28005a6c28005a4c2800564c28, 0x51cd28004dcd280049cd280045cd28, 0x5a4d2800564d28004a0d2800460d28, 0x564e280049ee2800568d28005a6d28, 0x5e8e2800568e28005a6e28005a4e28, 0x565028005a6f28005a4f2800564f28, 0x5ab22800569028005a7028005a5028, 0x554730004d473000454730005eb428, 0x4d673000456730005d473000594730, 0x4d8730004587300059673000556730, 0x45a730005d87300059873000518730, 0x45c7300059a7300055a730004da730, 0x5de730004de7300045e7300059c730, 0x5e2730005a0730004a073000460730, 0x5a673000526730005a473000564730, 0x5ea730005aa730005e873000568730, 0x5e2a300051ea30004daa300045aa30, 0x5eaa30005e8a3000568a3000564a30, 0x59cb300055cb300051cb300045cb30, 0x564b30005e2b3000520b3000460b30, 0x59ec300045ec30005eab3000568b30, 0x560c30004e0c3000460c30005dec30, 0x5e8c3000568c3000564c30005e2c30, 0x564d30005e2d3000460d300045cd30, 0x45ee30005ead30005e8d3000568d30, 0x5e8e3000564e30005e2e30004dee30, 0x5e9030005e3030005e8f30005e2f30, 0x49aa380045aa38005eb430005ab230, 0x45ea38005daa380059aa380051aa38, 0x59ea380051ea38004dea380049ea38, 0x5a6a38005a4a3800564a38005e2a38, 0x51cb380049cb380045cb38005eaa38, 0x4a0b3800460b38005dcb380059cb38, 0x564b38005e2b38005a0b3800520b38, 0x45ec38005eab38005a6b38005a4b38, 0x59ec380055ec38004dec380049ec38, 0x560c38004a0c3800460c38005dec38, 0x564c38005e2c38005e0c38005a0c38, 0x45cd38005eac38005a6c38005a4c38, 0x460d38005dcd380051cd380049cd38, 0x5a4d3800564d38005e2d38004e0d38, 0x45ee38005ead38005a6d3800526d38, 0x564e38005e2e38005dee380049ee38, 0x5e2f38005eae38005a6e38005a4e38, 0x5a6f3800526f38005a4f3800564f38, 0x5a503800565038005e3038005eaf38, 0x45aa40005eb438005ab238005a7038, 0x564a40005e2a400045ea400051aa40, 0x45cb40005e8a4000568a4000526a40, 0x460b40005dcb400051cb400049cb40, 0x568b4000526b4000564b40005e2b40, 0x5dec400049ec400045ec40005e8b40, 0x564c4000520c40004a0c4000460c40, 0x51cd40005e8c4000568c4000526c40, 0x5e0d4000520d40004a0d4000460d40, 0x568d4000526d4000564d40005e2d40, 0x5e2e400049ee400045ee40005e8d40, 0x5e8e4000568e4000526e4000564e40, 0x5e8f4000526f4000564f40005e2f40, 0x5e90400052704000565040005e3040, 0x4daa480045aa48005eb440005ab240, 0x5e2a48004dea480045ea480051aa48, 0x45cb48005aaa48005e8a48005a6a48, 0x460b480059cb480055cb480051cb48, 0x5e8b48005a6b48005e2b48004e0b48, 0x4dec480045ec48005eab48005aab48, 0x5e2c48004e0c4800460c480059ec48, 0x45cd48005aac48005e8c48005a6c48, 0x5e2d4800460d480051cd48004dcd48, 0x45ee48005aad48005e8d48005a6d48, 0x5e8e48005a6e48005e2e48004dee48, 0x5e8f48005a6f48005e2f48005aae48, 0x5ab048005e9048005a7048005e3048, 0x564d50005e2d50005eb448005ab248, 0x568d50005a6d5000526d50005a4d50, 0x5e2f50005ead50005aad50005e8d50, 0x5a6f5000526f50005a4f5000564f50, 0x5eaf50005aaf50005e8f5000568f50, 0x564e58005e2e58005eb450005ab250, 0x568e58005a6e5800526e58005a4e58, 0x5e3058005eae58005aae58005e8e58, 0x5a705800527058005a505800565058, 0x5eb058005ab058005e905800569058, 0x564f60005e2f60005eb458005ab258, 0x568f60005a6f6000526f60005a4f60, 0x5e3060005eaf60005aaf60005e8f60, 0x5a706000527060005a506000565060, 0x5eb060005ab060005e906000569060, 0x564e68005e2e68005eb460005ab260, 0x568e68005a6e6800526e68005a4e68, 0x5e3068005eae68005aae68005e8e68, 0x5a706800527068005a506800565068, 0x5eb068005ab068005e906800569068, 0x564f70005e2f70005eb468005ab268, 0x568f70005a6f7000526f70005a4f70, 0x5ab270005eaf70005aaf70005e8f70, 0x5ab280005eb478005ab278005eb470, 0xa1062010910620108906201005eb480, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109146201, 0xa44620109c46201094462010b946201, 0xbcc62010bc862010b4462010ac46201, 0x9988201091882010bd862010b506201, 0xb9882010b1882010a9882010a188201, 0xbd882010bcc82010bc882010a488201, 0xac4a2010a44a20109c4a2010944a201, 0xbcca2010bc8a2010a48a2010b44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0xaccc2010bc8c2010a48c2010b44c201, 0xa4a220109ca22010bd8c2010bccc201, 0x9c883010bce42010b5222010ace2201, 0xbd883010bcc83010bc883010a488301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbcca3010bc8a3010a48a3010b9ca301, 0xa44e30109c4e3010bd8a3010b50a301, 0xbc8e3010a48e30109c8e3010b44e301, 0xbd8e3010b50e3010bcce3010acce301, 0xb5223010ace23010a4a230109ca2301, 0xa20c40109a0c4010920c4010bce4301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbccc4010accc4010bc8c4010a48c401, 0xa49040109c904010bd8c4010b50c401, 0xb5104010bcd04010acd04010bc90401, 0x924e50108a4e5010bce44010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xa48e50109c8e5010ac4e5010ba4e501, 0xb50e5010bcce5010acce5010bc8e501, 0x9c925010ac525010a4525010bd8e501, 0xbcd25010acd25010bc925010a492501, 0xa4a250109ca25010bd925010b512501, 0x92506010bce45010b5225010ace2501, 0xb2506010aa506010a25060109a50601, 0xa49060109c906010ac506010ba50601, 0xb5106010bcd06010acd06010bc90601, 0xa49260109c926010ac526010bd90601, 0xb5126010bcd26010acd26010bc92601, 0xace26010a4a260109ca26010bd92601, 0x925070108a507010bce46010b522601, 0xb2507010aa507010a25070109a50701, 0x9c907010ac507010a4507010ba50701, 0xbcd07010acd07010bc907010a490701, 0xac527010a4527010bd907010b510701, 0xbc927010a49270109c927010b452701, 0xbd927010b5127010bcd27010acd2701, 0xb5227010ace27010a4a270109ca2701, 0xac528010a452801094528010bce4701, 0xbc928010a49280109c928010b452801, 0xbd928010b5128010bcd28010acd2801, 0xb5228010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bce4801, 0x628831105a883110bce49010b522901, 0x7ac831106ac8311062c831108288311, 0x838831107b483110730831106b08311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x62d431107b4a3110730a31106b0a311, 0x73143110bad43110b2d43110a2d4311, 0xbb943110a3943110bb143110a314311, 0xa31631106b163110bc143110a414311, 0xa35631107b563110bb163110b316311, 0xabd63110a3d63110bb563110b356311, 0xbb583110ab583110a3583110bbd6311, 0xb3da3110a3da3110bb983110a398311, 0x5a8c4110bc1e3110a41e3110a41c311, 0x62cc4110828c4110728c4110628c411, 0x838c4110730c41107acc41106acc411, 0xb2d44110aad4411062d4411083cc411, 0xb3944110ab944110b3144110ab14411, 0xab564110b3164110ab164110ac14411, 0xab584110b3d64110abd64110b356411, 0xabda4110b3984110ab984110b358411, 0xb41e4110ac1e4110b41c4110ac1c411, 0x83945110ab1451108b1451107314511, 0xab1651106b1651108c1451108b94511, 0xab585110abd651108b5651107b56511, 0xb2d4611062d46110ac1e5110ab98511, 0xa3946110b3146110a31461107314611, 0x7b566110b31661106b166110a414611, 0xa3d66110b3566110a35661109b56611, 0x92d4419062d44190b3986110b358611, 0x9314419073144190bad44190a2d4419, 0xbb944190a394419083944190a314419, 0x6b164190bc144190a41441909414419, 0x935641907b564190bb164190a316419, 0xa4964190bbd64190a3d64190a356419, 0xbb984190a3984190bb584190a358419, 0x941e4190bc1c4190a41c4190a3da419, 0x628e51905a8e5190bc1e4190a41e419, 0x6ace519062ce5190828e5190728e519, 0x838e5190730e51906b0e51907ace519, 0x73145190bad4519062d4519083ce519, 0xa394519083945190bb145190a314519, 0xbc145190a414519094145190bb94519, 0x7b565190bb165190a31651906b16519, 0xbbd65190a3d65190bb565190a356519, 0xbb985190a3985190bb585190a358519, 0xbc1e5190a41e5190a41c5190a3da519, 0x73147190bad47190a2d4719062d4719, 0xa394719083947190bb147190a314719, 0x6b167190bc147190a4147190bb94719, 0xa35671907b567190bb167190a316719, 0xa3587190bbd67190a3d67190bb56719, 0xa3da7190bb987190a3987190bb58719, 0xbc1e7190a41e7190bc1c7190a41c719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83d0621093906210839062107310621, 0xa31462107314621092d4621062d4621, 0xbb1662106b166210a41462108394621, 0xbc1c6210bb986210bb5862107b56621, 0x73148210b2d4821062d48210bc1e621, 0xb394821083948210b3148210ab14821, 0xb3168210ab1682106b168210ac14821, 0xabd68210b35682109b5682107b56821, 0xb3988210ab988210b3588210ab58821, 0xb41c8210ac1c8210b3da8210abda821, 0x72927290629272905a927290ac1e821, 0x7ad272906ad2729062d272908292729, 0x83d27290839272907b5272907312729, 0xb3147290ab147290b2d47290aad4729, 0xb4147290ac147290b3947290ab94729, 0xab567290b3167290ab1672906b16729, 0xab587290b3d67290abd67290b356729, 0xabda7290b3987290ab987290b358729, 0xb41e7290ac1e7290b41c7290ac1c729, 0xbb149290a31492907314929062d4929, 0x6b169290a4149290a39492908394929, 0xa35692909b5692907b569290bb16929, 0xa3da9290bb989290bbd69290a3d6929, 0x5a928310bc1e9290bc1c9290a41c929, 0x6ad2831062d28310829283106292831, 0x83d2831083928310731283107ad2831, 0xb3148310ab148310b2d48310aad4831, 0xab1683106b168310b3948310ab94831, 0xabd68310b3568310ab568310b316831, 0xab988310b3588310ab588310b3d6831, 0xac1c8310b3da8310abda8310b398831, 0xa2d4931092d4931062d49310ac1e831, 0x83949310a3149310931493107314931, 0x6b169310a414931094149310a394931, 0xa356931093569310a31693109316931, 0xa3589310a4969310a3d6931093d6931, 0x941e9310a3da931093da9310a398931, 0x72928390629283905a928390a41e931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xab14839073148390b2d4839083d2839, 0x6b168390b3948390ab948390b314839, 0xabd68390b35683907b568390b316839, 0xb3988390ab988390b3588390ab58839, 0x62d49390ac1e8390ac1c8390abda839, 0x83949390a314939073149390a2d4939, 0xa31693906b169390a4149390a394939, 0xa3d69390a35693907b569390bb16939, 0xa3da9390bb989390a3989390a358939, 0x62d49410bc1e9390a41e9390a41c939, 0xab149410bad49410b2d49410aad4941, 0xbb949410b3949410ab949410bb14941, 0xbb169410ab169410bc149410ac14941, 0xabd69410bb569410b3569410ab56941, 0xbb989410ab989410ab589410bbd6941, 0xac1e9410bc1c9410ac1c9410abda941, 0x4908200041082000390820bc1e941, 0x69082000610820005908200051082, 0x5b882000538820004b88200043882, 0x6c082000540820004c08200063882, 0x6e082000650820006c8820005c882, 0x521020004a102000421020003a102, 0x439020006a102000621020005a102, 0x541020004c102000639020005b902, 0x651020006c9020005c9020006c102, 0x4b202000432020003b2020006e102, 0x6b202000632020005b20200053202, 0x5ba0200053a020004ba0200043a02, 0x6c202000542020004c20200063a02, 0x6e202000652020006ca020005ca02, 0x63b020005bb0200053b0200043b02, 0x5cb020006c302000543020004c302, 0x4c3820006e302000653020006cb02, 0x6cc02000653820005cb8200054382, 0x5990a0005190a0004990a0004190a, 0x4c10a0005b90a0006990a0006190a, 0x6c90a0005c90a0006c10a0005410a, 0x4298a0003a98a0006e10a0006510a, 0x6298a0005a98a0005298a0004a98a, 0x6398a0005b98a0004398a0006a98a, 0x5c98a0006c18a0005418a0004c18a, 0x5ba8a0006e18a0006518a0006c98a, 0x6c28a0005428a0004c28a00063a8a, 0x6e28a0006528a0006ca8a0005ca8a, 0x6538a0005cb8a0005438a0004c38a, 0x639920005b992000439920006cc0a, 0x5c9920006c192000541920004c192, 0x5ba120006e192000651920006c992, 0x6c212000542120004c21200063a12, 0x6e212000652120006ca120005ca12, 0x653920005cb92000543920004c392, 0x53a9a0004ba9a00043a9a0006cc12, 0x5429a0004c29a00063a9a0005ba9a, 0x6529a0006ca9a0005ca9a0006c29a, 0x5cb9a0005439a0004c39a0006e29a, 0x5bb220004bb220006cc1a0006539a, 0x6c322000543220004c32200063b22, 0x6e322000653220006cb220005cb22, 0x653a20005cba2000543a20004c3a2, 0x53b2a0004bb2a00043b2a0006cc22, 0x5432a0004c32a00063b2a0005bb2a, 0x6532a0006cb2a0005cb2a0006c32a, 0x5cbaa000543aa0004c3aa0006e32a, 0x543b20004c3b20006cc2a000653aa, 0x40006cc32000653b20005cbb2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000b40000009c00000094, 0x114000000f4000000e4000000cc, 0x14c000001440000013c00000124, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1f4000001dc000001d4000001c4, 0x564000005540000033400000204, 0x59400000584000005740000056c, 0x5d4000005bc000005a40000059c, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x9a400000994000008b4000008a4, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xa6c00000a6400000a5c00000a54, 0xadc00000acc00000abc00000ab4, 0xb2c00000b1400000b0400000af4, 0xbc400000bbc00000bb400000b34, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x10540000104c000010440000103c, 0x107c00001074000010640000105c, 0x10a4000010940000108c00001084, 0x10d4000010bc000010b4000010ac, 0x10e4]
private def c_0_0 : List Nat := [0x6dd929a8e5ace1e15b7b97d71e180034a699bbbc28006a7b6fc1784001dfbb47816a7dabc1766cc1e0c00399effe080067ed1adbfc08006f7e03b5766ed0003b3768ecc001bde60efee67c0000db5b71cc77f001d971e77e, 0xdd3bcdaf78d001bc5b7b9bddbda779b5edb196dcbb51cb5e300035cf17d9fb4f690018e325b5c71fd97b5002ed2003b2f67ed3d9c0078a6b9e2c00765f11df9b3789f14003526a26cbe24007876a5e2000677cead47c3800, 0x7efe3fc83c88782a1d1f91185e48773ee7e048df78c01af0a1e4c4e1e40ac170698abe4c004320cf1c637b3df240021dc3d84c194338f48e03b9f73f017de44002868770f542f90001e39e3bc850de3c003d27a029fc7000, 0x78be656945d810588a5c06f320022ac0b2c48d2034082c1e640002b05d157cc000f2c2f3cbbad7dcfc091f960003087a426f2e001d1bdd0d07261379539f08bcb0007808d11ac20f2a001e93d009f138158298bbe5000445, 0xf27115fb8a87462f1d21c9f2efb9f81237de35e02f990cf10a3382c67a1a4c03db8c6f15faa34098f0fcc800059e38160007ef114543a3f2efc1f71237de35fccc6785019460436f32001f73f02463c1f78d71e513a02f98, 0x4ade6c00445f2713236c03f32c27cd3d27a0137c980005510832b3e8cbe680044e80a58bcc80088afdfc9f94f2de64542867470985e0c4f2e19433ba47defc0e48d789d0c3cc25778af6ce8793001e4e22bf7f33e5bcc800, 0xde80037a71673ce78003f7f27e6e36f9e882195e93d0f1e1992879f8b3e780002909b113cf8008071b7c9bf7f380aa210658cde77cd44d613e7800162056f49de02a0d110bce8007a4f401584d89a958b0bb5f3800213442, 0x878953d180073c940af3f7f440002782b89be840079e7efe4fcdbd27a1e3bc784f4a10177a718393c5a2e4445a6958330648b6ed6184722c2cfa0340b36eed9d09d0186311f17a00000ae2cf1600116e2cad28b2001cf719, 0x2bc5278cf2be31e9c0079bf489437a45ae30b48e4fa5778e89db8a84a5e99430c37e90b1d0b092fd10fd30004a894a1b43367ccf60e41e3ebe98001622c101bd2800f20f261e254f48001fbc0589a58a031608b5e8bc83c9, 0xf57e8b91fac000e7b927ab000e7b92faa0011722cfa900116e2afa20cfe41e47a3000fdfc9f9bf40197cf02af43e8fd345cf45e41e40a80cfe9dde427613007d43c5819050bd9cf8e5e47c88003ea7e20dfa8000e79d1ba9, 0xf26001fbf93f37e7bd0065f23e8d69a58f53eb3d104f79113433f98f22003cdfa9f45eb3c87ac001ea7d13c9e47025e443c0ce7362abc1751c98607ac8d9137d52d2f56f99f7923f580022ac2761236a24c6a7deb4bd545c, 0x2f4731d0bda1e70f4003b8f3cf23d03fe87af24e604f7b5134609647430f4001cd4aea160a43b399e800078e151e7800727885e3fc80657910f220c0915019fd3c271b7e4de49cd782ea1e28c03e2fbf9479800013fcc44d, 0x7f50f8bd1cc742f6879f98001e4791f27f30ee3cf3c887af1fd00c1758e9bd19cef58f037bc3d000e7b7b7ac000e7b7afa3000e9dd69cee51eaddffaae4de80003b8f3cf22210650d110604c378e50f62ab3d872a15fd43b, 0x74ce80e717c781019fe74ff5a730699f17fd0a2119b709e52e013e21b5eb4000c3182e99f59cc39c95e097ad000e7ba174be89bd77b745e99beba6f4ee9e0037c74fdf3beb7d0008851060484f89a0a62906485095d42c55, 0xdec34f7bfb2f66003d80bcf45ec7a9751f64001cf3f78525e7d8800e45cafa17a21a7ec00044209e13620c4985819928fae817ebc0033e872a15fd4352f4e84618ef1e6fadf3829f5c001e83d2771e7a21791f30304333ac, 0xf6a001dabd07a48d4a77b486013c26c418585f05e9ca804f7c6dfb4000f41e9285186742163e209a492363ac1a7ed0007a987a943d6bd07a4ee3cf791781ebe26c3050a30d2bc3e824736367b33e2f8bd780073c491f86f5, 0x8d8139e7bcd14e735e77b9001d13a5f45e982f3d8fb8000ef790fb7000f6879c554af053db0007fd0c21c84f3ea5edd43d61e1ebc007a987a942217917a5eb5dafaff68f6879924f6b1062a84f89b0c12bfad0005f078bd7, 0x5613d1ac6c7c47d07740983c19bdc800e85e3bdcba814ef3c2704f8d9ee40039ee85e385474b749d33a2745e31c678d71ce3dc7f907b7469087dcfba764f3c53fb90007d42746cf74003a178e151d13a2fb817836e359f5, 0x9f1b0273d0053184fa3e11b1eec330648a4f840042883a3ce21c274afeec0039e09f1b3a174be89025ec8661ad185f874ddebbdba2f4edf51840039ee85d2fa2718749c678d745e99c738f71fe41edfdcbd17808d1d4422, 0xf5e304e63daf5a00239437813107c8bf4f5e491ed14c80ded9ff4392f7ebc00124186735f83eb1a6f87db0008e50de04c41771e7a21791f5e30ce6fb67b8f89f0a353e2f03d7800e84ea1f0bd179e29df0800751ee7a102b, 0x7b4effdaf4f1a7ef0003b8f3ce85d3c42f30fd0bf14e8abebdff1d04af053cc000812ee3cf3a174f10bdb4370d0f49e8798f30000e73da17efa7d7bfe39a95e0a7b6000540b2414f5e003d4c3d4a0ee2217ad0ca1a204c37, 0x2fc53a13c368abebdff1cd828b4a24c103e5ef400442f22195e93d0f78e8078be9f5a13626c042c9ed80044980057fd6800f530f5283b8f3d10bc8fad74eeb5d0f980cbef1fa3a039c3c5ecbe9f6debe1f3fe50be600014e, 0x87a941dc79ef30ed9d3badf6def5fa3e67cc003d4c3d4a0ee3cf79876ce9dd6fb6813106217be0d10dce63da17efa7d6faf7fd010e684f828ea1690d57ccf9800441884f49d004f89b010b23e98aa2fd9f437f7c00204c42, 0x7b0f5ca6fbe000f9bd4c3d4a0ee3cf79876d10bc8c41813ef5fa7af84f0da2a9ccf5bef9ed0d47da2ffde800f3ceda217adf7d13602164f7c000279f5612f49e0ba884e1a3a79f11eb07bdf00067c3ce1bbda399ebc007a9, 0xf5af686a0bf7e3eb4004420cbef5d00f32483c613c0b7e3eb46a7bd0005f8be42780cff06d9b77aeff9ec0c0f7a001f37a987a941dc79ef30eda21791f7a197dfbac741ef3de0001e649078c277b2fc4fc923f7cf8bdf800, 0x80d000a697c837f040012474648dec3dc7eff07e11f8817f0017bb6f80003e1427f840005e8c1877e8a2e2d38863bc79c34f84001fb9237b86dca8401816353e0427f820012c0c47d9f0000409884fd3d7c2786d1546d9cc, 0xe93f10e8746804f5cfa84f1e2f4a0c0682f70e7a380073c534be42383f1c2329f1e91d1c27f4475dd1ba3000f88534be41bf88002013d73ea3c60dfc4000491d19237b110879b093f014e24c0bf8257ddb0bd1830b3e1800, 0x8df098f98c14acfd7d8bb92bc5e78cf2b88f06b8c1f1772000f9ad37b0e8cdb95005b018a6c21847048f8961e84ee5e904d772001cf124246f722e4422bc3cdec3a304fd2be07c384f10c5e8c14b00bdfd3f4876f44db94b, 0x9f9582700035091f472c6f61d19502f7005f905317aed8298005a6492134631829599ec0be8e58dec3a37ee54029bb6e90002004042f7d1c001237b9d1d69bb96127e2058ef1e718ddc80073cb4c921238863bc79c63, 0x2c7c6795be576bc637aef605bbdce4ba9772000921237b8ee626c445a614e218f384c305fa9807b1010b1853000e7969924246353a40f38168d029c2417bf00af719e571438c179293068298007b0e8ca802d76de3813fc0, 0x7b0e8fe01b705a09e033d2f1c535e8c1209e586173b54a7d200039e2bc5e78cf2b86b0e78c1cb29306ba400073c601d13d80d2578bcf2b8e4f44333e5000f7169a56772f61d19b72a00b6033b529a586093b9000e792b15e, 0xa2f45fd43b76af48a59b7e93f17a34440cc5ee0c46529a359eb82f00013fa3402e8c0022bc342f7f14000ef1e715cc03f517a3061a7c400014c6c124246b4e218ef1e71bfa40bd1830d3e18005a710dee3f5772f9622748, 0x2460bdf5ad305a09dd8bcaf1cf47a344409e13636c24858c2877c43794000330648e50919f0d4887d1800163f4e09c16f8e5a7f01db40b2fc14c0039e246f70920531b1f0e2e15e7b0e8c13f4af8910e13fc205e9605e8c1, 0x7b014de546f8302f5db748772351fbc6361414c004248681352b4447f50f83314b3990620c000246f707786488702e221f8794003d38272460bdf582df1cf45e83b174ce8169bdc0a62f5e574639d1120584d1df09029800, 0x878f25df1cd794001cf0db1a711e1515e178ee20c00079ef4c13bca001ec169bb11b634e21f441de3dba2c35178ec40039ef61bd77b7b2def0ef8c256e32fdcaf3b100048c17beb5a6f73d382d04ee81d33b17a1e38b1bd1, 0x2460bdf5ad37b911c77c438167e22206686d1552982a84ce98fb44700014c9182f7d6b4df846f1dd1c83344409f11c6a04d8d712c6982af62f405e72288e002324691a711c0039ef61bd77b2d3794f47c70a705b063d96f7, 0xdffbf829800246f7017beb7e0b4c29fb07622f623bca831ec9e478e05419433c5505e001698db83110dfa82d2fce820c00073c48c17bf00a7ec37aef67d6b4dee0bd79511de902a05b16e0c7a2def0f1e49cb39b07e23800, 0xdf304611efb3ea7377e44cdfa57e0114d2c2ff5e5000246491f84278643505e42d762001cf12305efb0923f088a3bba8751ea5ee07b44edebbd9ee0bd84f0c86a1f81791b6254177ee7d781ef8293be611efbe05bf380efd, 0xe9b16206f4edf5c63caf19e35e381671c15110f8f0ef0d3c7e1abcee4072fdb82f000e789182f7d8491f86f5decfadee44e88a3d877750ea3ee3a9053762311fbc3e85a350f9c434ab0ef8ebcae31c738d053000e7b7c149, 0x9e7d5e0c157507c46bf4f7daec4007a9885e461ea50771e7bcc3b67cdef3defad2fd09e1b4551b614deb3f136eff9ec0c04aa0009182f7b05902980073c48dee02f7d8491f5bf0debbd8298db1a7d0ba274be8bd305e0ee, 0x1a7d2e3574c6123ba35c5609e195e93e6001137c8a55762e8df679e1aee9dd0c41f6cf980045d884ec432bd27a1e3833029f3f03017c6a7943c5d60d37ba7c7cabb1000fa9f68d37940022ec428ad10604b3e8aab4a2682f, 0x7ccfa9f78d3e971b23574c6123ba35c5609e195e9255001e452abb18bb109f33adf1c2a03386574715a20c551e8b49f5c4d1aef98007914aaec62ec427ccb49edbfd0cbedbc73a17cc0022b45567cff40044d4ab10bc8be6, 0x8d613c6bbae8640020c0d3e8917fa7f451dc2f206bb87cde7a11000746f77cf3e6e9e7c60c000781e551ac227cc0022e8657a4f43c7066053e7e0646a7623c5d60d37ba7c7cabb1000fa9e50d305eeb5d8800f231092abb1, 0x18509861000748f75f51f18650ec0079176308a1dbef7dafa8921237e0ec400791763089d24264ab0c8f8c357ba30a1d800248309d6bb8f1c2a061000758fb9f81231e4eb6338a805835dedc4b0a47e1e2c350011b235309, 0x5af4a11000f22ec62b43b8310887733e8e0ec4003b18ac957c8c3b184fb9f843d246ff5d682c876002133a4882957c8bac7dcfc091bad7de2a0164321aeee1edc553e319d4333d0d318de2bbc468541e1bf50990f4000f4, 0x742fe8a570100119d69c4376dd20c00f57fd011f48c029d0fa0c8be294f5b808008cf099dfbc039ced8a7180809be8006f778ef21dfbc039d11c00250f1f0f4003e63e30ec00255762b4e2df448d91aba2b094a11addc04f, 0x82508d1a7440010261b9cde320020f0660c91cb818000cc19239701000955d8ad3887e46110d3f4e0b5e83d2f3d19c330648dd14814efae02f6c178f57acf63811f1df4001efbe2297c0800426f4e0b7809ce74d064609ca, 0x181d24003d6dfbd200071877fc678e71de3dc6b907b73e5c7ddb14a29d003a300039c72a1671f000e7b8ff1a000e7b8d719000955d8ad3887e46110d3f4fe7a1d82d7a0f4b7d33ee030e781f19e88735fe17c29b0137d000, 0x81e1991a4288245912bbb68c2000fa7be74c359f180004fc13d3fb004e001cf02f247d0ba57b97c3d3df83ae249d341584f8c31b06b3eaf7cf8caf3e1000f45e78a7e9a00234c6b1a9d280014a36ef7dff3d82462f9f4c3e, 0x81304e090664688d633bc20caf080004f05e0ae2cbe124613a30c5d5a40a5e8704e87bd77defcdfbbf8b06ff7ec94b803c23e908e092358c2001cf6f5dedd177c6f9dea001cf04e09e0ae2c95e04ef43c7029f66f61f1c09, 0x7f82f52843a78400204bd981e198a5c6780c3c43297c740f640039e04e0ae2c95e052581e840605a536214090cbbd40002b8bab4814bc2deaf76069241ecfc22a8ee0cdd4238bd00caf080039e3e25260296029b01b7a800, 0x2bcfdfd10277b30046a3fb0cd14877c4384e961ec8008cf1a3dd86839ef1dfd80036ef6633c680d1e39e3bb650cf64000662f7149ec80073c13c1782b8b2f8491c6178457bd9fa77b1bd5ec94d80c52cdbc082f70a0e6bfb, 0xf59e7a23c3be8dbe37cefbdf9d23a4bb6742745efbf13e472b8fc2c87ce985fbc2000e79e104f05e0ae2cbe124657813fb3e4cf8bd3bd8e4a7c7d13f7e47c91f878f09c0b4543d9884f21690f33a302ce880073c0bc15c59, 0x4aab4e2df9184434fd382d87be7a1dbd07a413de13db817049ec8f37f719ddb0660c83d6373e5784000608f384cfec003a074c531ecbfc7b2000e6426860cf8e6f037b2001d8a55f2308869fa705af4827ad38b70f77d7a3, 0x81ee9860c267e9ed5e100039d09bda40f000ec52af9184434fd382d7a4f0a208665a712fd1facf3d11e2dc3d876f41edbc081704b7c6f9df7bf3a44017b2c246d4487b00a78102f7b200079bfb8ceed98497a8c7004003b1, 0x8c200079fbf8ab154001247f63062ac267e9ed61d0004aaec569f8e150ee3cd8650cf1561100073dc260780073dc21ec8004aaec569c5bf23e8fd64221a7e9c16f9e8770f623bc288312decf46df1be77defce91d25db3a1, 0xcd19e00b097ad18c779f9001e9ddc250188f222a800784eb4fcbee7e048cfc800784eb5d2705e0cf6607a55762b4e2df91249e9c16bd27a10e9e470be1b15630c41896198fcc673f0369f11f900013ce8c6ce25c3f88711, 0x877d3e110007a1c4b82ba4758fb7834327b303dd8bc2e15c2f86c01000f1de40c178400387f10e22ec40046c8d41352a8004aaec569c5b785c15d27067b303e113ad3f302e2a82d7a4f41d61248743cde470be1b18620c4b, 0x8aae81d343a8c2ff8600c37f90f9db16139652a21703816cfa2a80036e52ddb40c1eb10e059f2e3f1840002f248fc5eb3fb76c6dca53fe7b102c600f587d030e5c55000fec60c438167c8e542c7f6001eb3d8e050e8003e6, 0x7fc9412b45cdfc0005f42b4a6730e6c14dfa001eb3df295be8003d27a0954fc82bf220be00fa3f5911e110d37acf7e1d4554a1e6e2e2567e85877abb6187bda1845500013c6d402dec000a517e817bd40002b05ef59f8bdf, 0xe7b9a4140000aca7161885050051500140037d1b7294f6211efe29c02a05426f3658529bfc7f8001ec02b29c5f9d3443f6b1c00544d888fd8b086417cf5e198c00140002684f3f118a0600a01400015bf480813427efd, 0x84e7e1fe000f22f49e82558767e415c5575ae85edfa31a7eb223efa7f901ba400a7e9003ce04d7f5136224044a61983218086d1c0e51cee71021dff36df10537cf33867cb39972ee63bef9800a000e7b97efb001bf37dc33, 0x7f8001d682f248fb8be0003f3e45e93d00569561d80a5a7e862e43d2f834dd6c0105e0280044d09b126213fc2beed9d0a5105f0921643a0c83077b0daf5ce80be4652f800026c067acfea0017c05e946313a174e190bf40c, 0x1e107a2300076d0d8bf6fc000028fc82a884197c8bfc803157d20bc4a0eb5f2124dec001dc06886f1c92a3fe872588bdc068aa0022106589a5f2110d3e971aba7f4c612f047746bf7507200800057e862697c1a71aa35b09, 0x8731840700e0010ee11432df8002393ad742e9e116fa8390b0a83a883c3c21600076ef622a8d51e10b2066fd3eb0b0003a276e2fa2a800885e9c344728abe91284468b50efd2ad276ef612a425f4d0137e0c3742f6f7d1d0, 0x88c0022346129a736034392f71180041e7c45ec783d68c2001ec3fe180735f8c1e1e111800250791e42160000147e4154420cbbdbd38688e5e462345c89b0b017bd67e3bf1efc3a1b435e32c251e65e87a8c07b4ed9e4bb7, 0x802ee3cb7a401400015068885118003d27a00ad2a97c1a69540043b845bf1d6bed7c2fb40000af22f760c43bdf8eb5f8be101c000fcf910140aa21065dede9c3400e057e862e44d84b0b22343b8d51ad8480a0011ca0e446, 0x77803a268d51af1263179a3f0f6fe08284aaf0c070002f652e0625500002bc70a8779e44fc82a88419433c707463b9d23b8f2efc1f71237df0c8f8bc57c9e77d27a580c9420894b01c000fcf91014039f6c0d4aa0aa233fc, 0x1a7e93d2ba48b47c52840d86400221c274b1e42068bc392e9200800057e4e26c650a4ff00000af1c7e4154420ce1940702bf27137cd05201c003c880af1c7e4154420ca19e380a87463b9d23b8f2efc1f71237df0c8f8bc5, 0xe45d0ba81f909618a2280e000e8ddc0bc3f2003c89f9015e385402a746ee2210650ce039fe3bc8030c984c61893bdbd2c5c01c00212c651b6c26350d3748eb9f79f1181035e4a50dec00184fa88d4f15e09f18c20023644d, 0x84b194e6bb7296535ff84c612ebe140f07f80000743288b035f6f8e0a5158154427f819c2900001d0ca22c0d7dbe38330658b119c1582e09e14a2585200009f8bf502925e606c32000e78bc979000e78a494900003813f04, 0x8d91a8f9bfc00003a1944581afb7c70a8292f05d92347f81962102a058fa9edc0b1e448e33baf3e618e31bfc00003a06949864f051a42188afb7c70a87651ca2b02a88419e05bfc3eb135693e81e10a12a25786cff0003b2, 0x1cd79b456001ec869bfc001c178315e000e78af14f00003a1944581a525f6f18f1c2a37a719e38149fe7b784107ca7bf439e731e743e50b0f2268520011378ec4d001c7b9071a89a0000740d2930c8293c1749115fe0d3, 0xe75cb3976fbe61cc799733828525eff388acf4016fa98b80ae21065e6fe7a1bc3650cfd0dc3a12462f5d13b32c10d80000e864f482914fde9c60a4c1af4ef7fcf02de70eda2145ae6c1961b33d1de5ea0f3a77665422ac36, 0x2bdd3dfe7a7f3dce79d72ce5dbef98731e65cce0a149834f7f9c4567a1cdc16fa98b80ad694364a8edcb03b38c3bd8a83b67422f61b00074f02c77ef6000ea20f0f08c20000705229f0cb7a718e1503dec95ee9eff3d3f39, 0xe31c2a07bd92bdd3dfe7a7293159e946105b1722d2d28ac0021b00e864148a7ef4e31c2a07bd92bdd3dfe7a7f3c525e902d884196396f68c28d230800f3dc5a2e02f05ae9de8234e071580000e864148a7ef4e31c2a07bd9, 0x7b5001db4617e8531ffa5439630dfc3a22c0530003b7860580fa9f37feffc00286f5f184001b82f4f56000007510799ec0b8867c9fdba137052a003fb000cf605c433e436ba39b876cfef8fbda7f60021b05201d0c8a7ef4, 0xa453f7a718293c2a07bd92bdd3dfe7a786d159f894c8b80b4b1bd27a0e81fa701e062fd2b43e87272ca60008ad0d8074320a453f7a718e1503dec95ee9eff3d3f9e2931678b3d205b10a2d0655a51ca0e3fb468e9e058f3, 0x560a62ebc200003a190522f3d4603f528b3c58a4bd205511a213e47523d0a600001d0c82914f298f0a217a98b9c5bd23d27921952a4370a400007432299c9f9185229eb4cb1c5b7e80a929f8e7410f1e17a078400007432, 0x7660016933d816ecde2ba8f3c3c0793a573efa4b014a76eed861ba5000b499ec0b468f0dd2f9e1e0e88b0150766ed9d08bd76600169124f2efa4790bf75cea21f0d33f094a188bf0005251ac167f000032bfd7e8001e93d0, 0x7930c45e0bf000b499ec4381636def0f07f6351f83f24a4f26188bc7bc0003217b1e0e89fd8007dcf78e61ce8782f218c3e4a4f780045d5a4cf621c0b8e0ea1e08f01e5ca9f73ca7d3ca46d7271790c52943e85a730f93de, 0x74a0023846e67ccf63894c00003829179864530a7bc217e0aa2133e0cb1c05f80001d0c8a614f784148bcc5d5a4fd2134428bf1c637b3d8e102e218667f0f76098bf74aecd1a1f87bcfa47943574434cb0150742131f9252, 0x17e531e517f0caf49e878e7401987a4448a213c2694f8daf75f680e000148071792982fe194428bf1c637b3d0ccf48153a579453d69c50794001eebb31a6eb8780f2794f280041382b132271f576600237c7167a525fc417, 0x7405fc00432292f99f9000f1c19c32c707da001ef3f7178fa400727795ca1fb8d37bc003c83c87940000704e0540b2258bf001e382806200009f82722e850c8291f988a12c29000e09c8ba84320c47e42900001d0c829179, 0x8ccfb40043229fbd38c17f2f2038af3d981fc286084e0cb1063302a0a2f93d38d978e003c73c7758eb5e40c1182002197512fe53f9cc0787fd4b9df417dbcf79f73fe805fc0039ee78fb4004327dafca06bdd2fe5307a065, 0x2ffcb3976fbe605279317901deabd5f237f9cc5d4f32e67051fa0657a4f438b066e6b1722279f5a658c27c6d8b6ed5852564a70ba1f43950afe00014f864fb5e93d0e2dc062e4445a658c27c5b76b09529bf400003827051, 0x83c735fc00001c13a2082a4a915dfe8008e403b80b3d7a1194273fb0010a7d894c8e2199fc0002f2531e380001d0c8bf97978f11606b0a3ee525f93bf0ce13832c652fe0021914fde9c61e3bf8e9ef1c003c786453f7a718, 0x7a413a20c258cc0a98540a8ca7dd9ec1c7fa7321c3c7000f1cbfc327f0fedfff8ef1efca0694f7e9e9f8b17c178fe00000e09d1041502b8aeffc0000ee02fede830a09d199fd80001c5fdfc30a8650ddfdc397fbe39f941c, 0x83503dec95e178ea5eff9e1abbd877ba22a0e85fe8000a2ea46c8d37c8f90004327e4f440717f78e19a38c448ae5e427c0d7f0b4cb1c4b054f41da84d4ac94e15c3985ca14b18006151a236b097f0000bf80e864f1e393f8, 0x7fe0022e45a5a510f7a718f52039e904e81b0a6333fdf481959ef0a89f03dec95e178ea7cf3ff744f94b14027fa0019e8f21eafc5d098076f1552a43485ca19ff8008b4b4bd4ef4e31079e946b886f9214c688dbe90f9f0a, 0xf3cf44074078261461c3f750d01c000650d0fb60980085009de93d009b01e014138971212c2d24a2ffa1225580e00013bd2057030a5bfe87aa1a2e3b52c304c001b77fc961433b5871bd603800186302174000002f07b3ad, 0x1b4fde02c6d36e7c9db0c34b10a2058f501e0020000f1ea3ca3280f00009fcf3d101d01ddb3c801e6de0985105aedfd1457e2c03c003d07a50a026f8e84eeda1717a36f102123fe05257e1ec5b8b803ddac38dea03c00027, 0xf21e9213bf579112cc08a82c8ef1fe8007baea4a7fa2f3cfdde47903e4000073d209d1b7d4c5c8b4b4a21bfd67d13cbcfb1f4be9202bbc745e786abff01ef59efba77425286d0007befc5ee827753e79e880e7ad0e807b0a, 0x3e710e13c23822734e625176ff14bebf98046e1fc80001cf48273fd7efec61797f29f1be38c4c67a95221bb72c4592014140011b635bfdf442f2263a42bceb9ecc0f80eec787979807e646abaae24ff40070be1b01c003d2, 0x82f00e0d0ee2f82a1e2bbc29b08cf9c4489c5f7d1465f20601fabf900053032c578decf4bec27745e40620f2178fbe0d0002fef1cbcc578decf613f901882f1f7bae1e505c0046d7efec61797f78e53e37c718150562733d, 0x55029f39f65a502c7b0007e4f44071637a4ece2704e0551b4063091b4000073d209d1b46d1f27f303614c6629fe8a16401807e41e48a87eb0bbc93c5778030e6c688467cc0600073c030060001b47c8073d209d1b60a3f9, 0x7a20387b3b37bcfa4fc8db1a708828f4f8d6f49e83c07f3c0d1a0db0000382771777f07cfa3f9001e8fd63f281a53f7a718e9fbddfe3b3000f44071241ec3bba8f5b299d4bae0d37d25fca7c711b4f083341409d1b6260d4, 0xa2fe6008007a5d340778e7a0e90af3ac182eb5ec9241b103deef0a80e3da35bb1e240bc9182b052f6220c4b890198b204d850ed92bbf9000490070d63a2fc47b00024836df73f024636c000dbe45d0a190bc1a6fdc6d800, 0x149d6baa82e0006df04748579e8bd901d03e0e3f17dcea86b0d8e251add8c17e15c3b863aa001c11e88db7c248c17baee2d05e0e00082efc8a7bdd82e003823a38027c9fbc1482e001f31c9f20f220a000e08f440743b, 0x5a60b222c3b860001e900e09d0361682a5a712e178007a40382746b018145f23a94a036469f90792fb9f842e246301f7c2d000f778b4298b902d69c2b001c5a0f02f09f0ea220f58520001780f83c0002906261505df4c1c, 0x2f872415fa486c00206bdd67c3d232bf07dc14091bad1e8001d24310ca1a2188002fe0382743588a530770687461a00030a8311ac69c35000e93d1face31bd38cf1cf1cf0a23be67811360aa34f6f0c40000e09d1ac1544b, 0x3efe9ded0d91e60000705088b028fb8680005fc074310a0f49e83c20d1d3c78f9483034c2800086b1b62704d1e2003c73ac75a5f06c0f305efc46b0f18ca1a0004312fe038270658821a07a41386c19c284650a0001d1bb8, 0x7a4038270f38065f0547a7778f69fe962f523cc0045cf45e4213bf567c6022bbda0010b1f37a98b8727d217c000f480704e85f0c0340f3807198328f4779e7a163e6f53170e4fa41e8000bec572c512d2c1647ea3d000051, 0x80508ca6bfd0010462994b1e101a2b9627fa00220c4b8ba3c9694577b4001dd3c32965f0003d201c13a0a0a81e60a81644b1e600079bd201c1382840a3ef132018f4746ef0b141a8ae3b8beba48ca724c07907ea3cc000f4, 0xf480704e0a3e79f900c0540b6260f4000f480704e1e63d02880c0540b6260f30003cc7a3a97faf285e3ff75b09c620f40003cde2bbc2f8ea5e900e09c2fc0642d86a364283ae7dc48df7bda7fbe9414457886f6cc0234, 0x7fa000293a7828f761642b1883cc798000a4039e906809d1b4078d41e60002900e614f4834051770310003d21e65fc623f2292e945ff182f21a37a14f0d0000798f478e5fe17ba92f31be38b3d84fe40620bc75cfbc790c4, 0x6147d9fbbca8290b22dc5c054585fcba68062f06b3d77c2003c73f27cd0ac60bad392fde1dbe17e2eb06c46b1ac3040078e7ccfcbd1c22f58fde239c9856000293a3f3dd34070517ef051ee9f205bc5a2e41a00104c16c0a, 0x9f113808662981918544367cf9a16c198467d2168000a4ee3cf0f57b6e877d14a300fe9fb0be85a001eec3a7ca0bdd0be600014ba680e834305eef168b8b4e2dba3f3c3cd2b3b52c2f860344336f0a5d0be100009de880e, 0x6141462197e7a01999e84d8c45f80016381911027c6b7f9079edba1469be8a84237fcf60e68be87c5f8000277a2029d0bdb8591722dbb905a9586abb58da538b0b0a80d10ca517a2fd064bd0000a4ee3cf3d17ee145e83d2, 0x7720b52b3b52c3019eb9b7180fd805000df4fdd8544367a6019f3e57ec2f8603fa868f80a51cc8325f80002775a58cbd3de1787e4bf17a00009dd6fa3f58f44b180a742f6dd4efa2f4fdcbf05188e5e8000277a258c053f7, 0xe2d17169be185b0780517a00058dedba1014f7606c154685421197a3f110e3597e1dc34fa83de7eeffc05000e08eb4bf000888fd8e81cd7990943317a000e85ed96304ef44053ad2f5110333fb299106128ee7525fa1645c, 0xf3cf44070517a0f4817ba774257dd6c0c2a0f61ff0be39b0f8a800009a13c330648c4eb400052771e79ef82f742fdde880e0a2f41e930a88819b80864299020afbfa4a309df318017cfd8af8000a5d340741a182f75d1f9e, 0xc9148e60000a4ea7cf3d101ce9dd094a1dfd2415c2d014540000527bab4ddc3f7f3cf44070517a0f49854237be5416902b821020fa0648901361415f4ae3bddb42e74e538e63b51de00221c274ae57c000527bf08ddc3f7, 0x7a0f496902b398ee61404f09b121dc8000a4ee1fbf9e7a203828a57772ed86d8d974ee99d014e772000293b87efe79e880e0a2f0969ad261495ddb1647b014df8be718035a173b9000149dc79e0a62f9d3bfa29414c00066, 0x4ad0b40541e4ac0002974d01c305eeba3f3d05fd1fac88e7c92830a7fca15f892317c541fd3cc00014ba680e182e8fcf0c087c2f942bdf7aceda13c2e3965437d0f51ad031d302b7727d209285000149dc3f7f3cf4407051, 0xa4e8fcf74d01c9582884e7ef01636c141e61346a9f2df4f79d08d500036df8f2b7a2039d5739e74f41d7b9f0a3ec60a3dd01e0b5e39798b916b8b1600d0e89fc0f27bc000293a3f3dd34070c17baf338b45c5a716cb0bb5, 0x8060022140a3ef01800052e9a039e38667fe138bfc712f2fe38b45c2c62fe018000a5e38b1f1678453dff8000a4958343e17f6000623f77c20002900e0c4c2a0e3f77463ce0a1f63e4f75febd22f4f606ac0580613d2b000, 0x8630d4003bc776f15e214d862000291c985eee3a7f9e82f0c0001f1393ec61780029e5260697984a001cf7078380002978e82efa46d8d974ee85d33a029d04000052e9a038bfbc77fe198274712f2fe20194f81b11618406, 0x8671062430ae9019826c4b36f0a1db25787e0002946be9ec260bc6c0c50e400052838f6607f0a84b0c203c36e9e7e5d8bfcf3cf74f93d101c310271d17a1c4a1b8007f83ba06bfc00014a0bbf9f3d0d40704e86c0002974d, 0x7dc1389197e17e0ba2b8660d3194bf0000a5071ecc0fe150961bc3988105fcf3a3248fb9f812324800029437838f6607f0a84b0c3d19f97f9eb3cf3dd3e403f7c3d1df20386243f0a2f422000001c0bc91f160560a5ec7a2]
private def c_0_1 : List Nat := [0x89603400052838f6607f0a80fc3e17c0d7ba034bc8ee75cfc20b8a7185e79e197c1b27ce0280d00014a06bdd2f23ba0bbef7f3e79dc43501c1403106817ef6853c0a056f0c06c4e4685f9ed80d0001480730a1a6365f83ac, 0x9dd21e814ae27c578a00d0001489241c7b303f8542586101e1cbb101af460bba774203bd19f97f9bebd61f2df01477cbd0867c4fa4714295c54068000a50721c9247b303f85425861e79dc4354a00380686282af141702b, 0xe1fd3e1cc17eba30baff601ddd8bb192401d1b3a6bab1aeeb8068000a5e383104e8c0f3c31f64248001cf7611dc001cf75e1840002941c7b303f8540784b0c09200d86de8fa79f97f9eb1d8f9edf0f45d3ba1df203b7d433, 0x9c3b800052838f6607f0a80ef460bba101c13ba7bd0784ec7897134a1c51fd7152943b80005201b071ecc0fe1501e0b8c2f1d09787c6a8bc1882746079e18c610000a505fcf436770724610000a5071ecc0fe1501c06f5b, 0x7b303f85407185e8fa7face1f0be206f884aff37c9f97bb0cfcf250e90e9dd09b71ddbe9ec3fe17c30800052838f6607f0a84b0c21b74f7f8f75283fa3f3e79e880e7423ba1694a1de3b8000528383bbc779e7707261a80e, 0xf3d0d5d4bb801c3106ca500c429df73f00a0f0c9197e88712ded8690568d20600d00014a0e3d981fc2a0380d1851a787c2585eec636fa388034cfcfacf3dbe1e8ba7743be4076fa866147a43d0295c4f8af141dc0002941c, 0x3e5ec60a17c000149e8bfb4ac3087712400014a0bbe91dc0002974d01d00e0804e8d6144698d9770e90af4177dcfc0f880d14e48fc83c3774fd61394a0cef6cbf0c200014a0e3d981fc2a0380d1851a636f0f85f09477417, 0x7620002974d01d06860ba3f3d0b60f00a0140012b02b3f312dd60001deee4fc8000a403a083dd82fe8fd64477a0efdd374fdf1be46aa50867d20a80f687e03cbf0007ba958077162f5171ec0d55a6f5e218d68520286a800, 0xa6fe9ff1ca30109c2980075802877bba758000293b8f3cf45fb80e0a2f41e93b9763113808662981918546b8cb0061d8d383cf99d3ba1df460029bf67740002979e7a203828bd07a4c2827bad8d703200c3b46834e0f3a7, 0x5a65f00017929efca06bbf00014a0bbd17f64920d17c857169eead32f8000293d17f64920d00e82e5f20c4222fcb4e161f91deeb0299f405ef81f38d62f8000293b8f3cf44073f70a2305dcbb1888c29d3ba1469be8a53dc, 0x785d55e1f577b2fec9241a7a10afac7597bbd6969c2c7e2f9dd60d62f8000293d101d05e0197f7e453de93dd8ba36c6982a74f029eb9f67b20002917f0d0033d8ba57ae001cf756786001cf754784000be1797e4efe06c5a, 0xf210abd57ab75ceac600ee000149df3c129a30800052e9a03a01c1009c3087702e0ca19e3286900014ba68698ae0ac1744b05c0002974d0cc1a6328690000b03100e79e13014449784000293d182e038be751eb7d4ba9f5c, 0x7af1ac69bd900014a01bc377cf10e68bc79a000293c6792734e680079af38e6bc4000149df3c4292ef8003c178a525e18000a5e7bc73a37701a5fdbbc862eec770c2393e43c906900014a18bb8778eec61726861c8de33c9, 0x987e23544a782f14f88a80002a1e98a70c510c338638df021ed3bb778fa6293f02fa8d20ebc546a2a00044b825176291f429eeedde17d29b075f8000776ef0b13e900053cbcc547b400201bd72ff019eb800806f340704e, 0x59169e106929f177cf403787e38a4f18749c678e3d9764fa1ebbcf77c7378e9797b418c784278b095c53bb7850590fac0214e001e98a77d30c8b13b715057c3104c89229c001627a629df4c32f1c53c1616115110e05c04, 0x7c2f39e5c2578672dde8280001485400ef1c13814062f3d09e32a510caf2c170680ca000293d179e0a0540000a45f3c779e7840b22d06980653de18a77bb03608bd92f2579d700d793e48e58c3f210f9f78c014e0002917c, 0x77e491fdc1a0580002902882e29c542d2eb71bfae02e0ccfedf914f7ba3686982e0011c63833d05c0002917f0a104ddc42c058000290a7f1c0b0328280cf1c637b3d050000290a801cb4a2e78ef3c1881404e0ca19c17068, 0x2bc034af8000a4195f91491b5e79d23cd1e0000293f201cf5c310da000140920690ca00029256e9a140280000a4f45e7f9e0c4131dc3bc862eee350c2e4c727d572378cf27d5bae7563002800014eb4a2e0281500b22b82e, 0xa5e38310bf0160300005205819405bd182e36dd980e2fee9dd0c0a3ec6062180b00014878065807e78af80e09c5fde38628d6031f214f017034058000a434c6cba475cfba129238e31bdf780b01600029403786ef9e69cd, 0x1dc18c770000183b8b08ee00014ba6961000030328f02be140920678de3b8770000a4f48920000a5e78780000a4f3c6c8000a4f443280001c02c060000a40320b924806ecde917909c02fa8f5b055d4bae14f1a713005800, 0x491d98008467c5d59f10007e12b4177560002978e4ac0002942b3f0000b21f13e2000c09f13e200211c1f2927c40017c302000773a37f63c03297c000590b20001dc57cb2000807068af8000181946c8f005057c28443, 0x78cf18003bf1dceb1e3000766f15e280077ef09e28000a50520bbca178f76163d10a0fef8b0d58b910d69bc200014a01c1af1c0386097e7ba3ce160d5852e81d094e1aa00201bbf0003b9debbd00014860bbd000eccb0bbb, 0x776039dea5678af19e59f479af39ebbdae88f85f08001dcf89f08001dcf65ed0000a4f75e94030a1d37c73d0e2c0ac14c2c398eb14284f850f64003b3056f5c000a75a4f38000ee7c0f34003b3796f2c003bf2fcf2c003b3, 0x469080af8000a4f0de18001dc57cbe0f00cafc8070f47ba7d9fe9f60001487a0f40003b9efc010003b9d4bfc000959f0bc57dceadf7bf0000ecdf7bef000efc770ef7de001f4a5678afb8003b37d2fa4003bf1dc029f4800, 0x604a4c04000ff2008f03ec1960100001c3c0fb3c57c2fb9debef05e8d4fb0007668d51a80077e3b829a35000038af84e0a23d0be46d1a87d8003a77b60a0be0002c83d07a0003023d07a0001dc57cbe1f6752f0d1a949, 0x3a034078100002906280e000290bf80c00077069292000291490a106834bfb7a21a40005205900df9149f3dc61e0fa7de9c678e0da77c7378ec4d2f3ede22a3480d02c3394900059202c05000605f940500059202404, 0x81b03e084118290560ebc139b134f88002c8734e68002c8f05e08000a4f05e080083b07a0e8000a5c720f0000a5c6e0e8000a5cb20a800de9c660a0000a5ede08800749cb6080000a4e91d20000a5c620780080a5260440d, 0x5e3bc298be00014bc7417857d35ffbd001c0ac149f939912c27c2817cf89f1f4417c001d9bd87b0001df8ee7b0f60000ee7d8fb0003f080500800164805008000ee765008003b37e0fc0003bf1dce8df80003e2fc201404, 0x1008783ec4a0f6016c5c4a0000b23d87b0000c08ee7b0f60003f229ef75ec0007b90087841778af60fc3e93f2fbca5a50000eccfc9f90003b85f1f900014bc7417f47eb223c2be9affc0717a7baf58f9250614fe85f00a, 0x3b82584b000ec9d1f9e0d409fa104b88a12c004322f3e79d97a71eb161d90001dcf75f90007c60b5f60001dde9df18001dc1a4f90003e41a4348000a4ea7cf3d101c13a098513e513e2e7b1e2cfec343c72f23c9fc1f2, 0x3b9dfa8584a001d9c1e83e000074658363d8fa3a683c001d9c1582a001df85082a000293c0822001283ff820000af86a2f8ec891bff0003b9f8bb200057cf93ec7e5016068281b302ded86309619e3786a0005902584b, 0x8407ce188002c8f11e20002c8ef9df000302ef9df0002c8f0de1800302f0de180083f02d283ce860000be12376502c5382879c2a20bc117fe7e20abc57e4f1a0fc258550be1441f000ecc3342f000ecc27c2a000ece12c25, 0x86e53e2630a8720002906886e0022cf2be2c0a9e943600057e184318663c028c177b1ec7a94358660002975186a002193c377cf12198007f8fc206c3200057cbe00e0ca364780670c6ff2013c377d09a31c041eaf10e7c67, 0x3e510800250750f86208002c8ea1d40003e30421dabc542f38afb6544883ec844000057cbe43b0ca3c1f1c027d048e1d8001dcfa1f40002bf0c21897c8210ce191f61e90e46c3e7876000b24398720009200e86cfec2702a, 0x7cc000292d37a0e8fcf0648a60a62e3e687a3d4778537cc001dd80e77a959e2bc67967d211c2a88d12224c44468f39ebc127ae001d9f03892001d9f01890000293d088c002204418851000015f782f0cbe404246fc9d902d, 0x78af5df0bee77afbc14b3e46b1c4170c1052001d98c1182001df8ee852304003b30520a4000ee0520a40005280706bc700e1825f9e833e7cc355d600a3e813c158297c0733a24287c4a14148007bb00e0d0a75a6f9969457, 0x46b0f4e82577fc6a0cacbc890001d9bfe7fc001dfbfe7fc001d9a574ae001df8eedf495c000c33a095dee1d0000ece1ec3d0003b9dfbd687a001d9880852001d98907cc0012b3c5398001dd82e1820001480e05c0012b415, 0x6a7983b57668a20032565b6ef14000365d17bc7c3449895139b7b70f1b1240037ad75af1bcc4e0018e33f34589400378b65d29a2fc678d709b3b64c48892000f8b65880eedf84464ad055f08c17dceace63e68527da13c30, 0xed5d9a298006b9bcb68b9dcb59afb376b8a5dc37139a6ddbadb6394d6f14c0076eedb14800365d1712628351efd145bc39d894d73796f0739124003656a3dfb79b5edb1147c6f85ced9c7b333fed5a35a9c51000dbdcbc4a, 0x7e51605fc6d05bce984c5cf5234e342945a2ce988e0a2f2000b20d31a6000c09791a60002900e09cc2828c6bf4ef90698bf82e2fc00052e73160001648ad1580018178f158001648ab154001812ff15400453db0d4fc1660, 0x8be001d98a514a000af9797f8f8e013c3809016108284088ca05bdb1ea19c919228e2ec9f43e41a612c7e86388aa4e852d18bb12cfac673ee35a8dc5e000131854638ba000773af7c80007806582f015ec00e8ab158270f4, 0x7662604c0008bceee2325678a2962f80e82f181dec6178cf2cfa42379a359f0c2d5a68d5f59221fb245f58007670b6168001dcefe16c2d000ece30c610003b9dfc618c2000294188c2001d9c608c0001dfbf78c0001d9871, 0x58b626328002c853ca780030253ca78007771192b3c57c20384c4178c0fa5dec615a6fbe2e23505f17a1ebcc36e6ba31462000ece3146200062c38cb78c4001d9bcc798000773bf798f30003b38bd178000ee77f0ea2f000, 0x8cd0120294981ef06108f00510237a414408f8e0140b7b6364e6c1d247c7626be8097c8632a298d2000afbf27f80b4a78f08b51622e06582ee9f9d00e8ac1387a0bf1a71b46a3f8765004793a845280e32c66000e6169293, 0x7c700a05bdb1b2ec0e6c1d20e3f491f1d89afa025f215a08c6c5a93ceb901a5b45025a2a3f0818d8000773b076000374b70cd7bc9cec6a0019d9b3eed6dae6f7634bceb8d7243566b0e5724e5adbade1b0ed67d7b623115f, 0x7e4ff01694f1e116bd482c8b117032c1774ea515140be74b400745609c3d1fe8bf1a71b46a3f87650047931163aea118d8b4079d72034b68a753455e65c91b00015f6c7a973b40480a52607bc18423c014408de905102210, 0x1e60007702b188000293c774705fd1fac01cf01d3f4fdefbe37c8f3f62c2862051845061e841e05603e1f82b000f1c0704f3a23da1d3a61ea7d2224090560ac003b3762ec4003bf762ec4003b30e61cc00363d4b9d8afc6c, 0x8d4d8db066b6e1b9f79c6c776fc22325678af5df080e8521ce0bc607d2ef630ad37def19e5c5c7628d4fa44405ef3617c5e87a4146b14c1faf30dbba01883ccc5e75c80d2da2927d151f9088f6000ecc798f30006d451cb9, 0x19d87b365d41a31b3c69687bb744b6d6979d71ae486b0e49cae49cb5b75bc361dacfaf6c4628cc57e0240529303de0c211e00a2046f4828811f1c02816f6c6c9cd83a48f8ec4d7d012f90c654523d800676d4b1a746ea0, 0x41f9f54e8002c8eddd30001810a21c0d74a712d298006f59da353676dfbb7716ec696dc33ae48724e576eed873118a3315f809014a4c0f78308478028811bd20a2047c700a05bdb1b27360e923e3b135f404be43195149d1, 0xc6d0120294981ef06108f00510237a4144088c9f1c02816f6c6cbb07887360e8fd24619c318f5243c7626be81a612f90c45527176852535a2ed22594d3eae9a339cb18693cfbb041ad0d28da826bec1d4edcdd4b615bbb8b, 0x622031d406939280dead7d366830a358598ea85c5e8c28c000b21b3366000c09b3366000773e5392000777020d2000060d5744034e49232bc2f1f8ba97ba1a41680c000148af15e00014bd20d5000584060d5018000afe8b, 0x1de960002d381403a13a581deee5dd4573e81983241b39473a1a0ef001a2cafa9d7e4ff01694f1e0284bcc5a0591622e7a90cb05dd3c116be29205f3a526b440745609c3d1fe8bfd4a34e368d81a8fe3d8bb28023c99d33d, 0xc601c5bbb8b7819f4a30007661f9e00001dc57c92161806959e14173f0eb00717e3e8f81dc8d70a0a15fb0be1ace80a74460e2d44c5cb30e200211be2468ee40029d670d2b75bb7000cd99c6ed53a001d9a584b0000773bf, 0x6f59d9b3b6fddbbb345b4bceb8d72439272bb58a33bb7e11192b41578a295ebbe18be03a0bc607d2ef5824615a6fbde33cb8b8ec51a9f48880bde6c2f8bd0f4908d62983f5e60f57412446218b4b0d7d83c7576fa94c9178, 0x232a3945d40a88421e38007c295a0bbc58c1185f4ad38b8eec073bd7de8d417c5e7990f4dbc46325a95b06f37383cddb8007c295a0bbc58c1185f4ad38b8eec073bd7de8d417c5e7990f4dbc46780656599920003db1b1d1, 0x79b0be2f43d1ac53204bcc7403119214b76e59cc5e7524ef1db06a5d3cd79a5e57cded55a2ec8686f8b4a37471ae2f5beaacb48ad0cac4b2e3100067ac68d0df1000d41a3779ee76bcd2f4e640c67bb5a2a196d1b22bde8b, 0x2c81a1d4800e56f44073aae73ce86dbd20d1ec6110517521a00016476eedc0018133aedc0039e33a67400146d41a347b6363a2deb3b3bb7e0959e2bd77c203839c178c0fa5dec6114eb4df7ab378cf2e2e3b146a7d22202f, 0xe78d31a6001b2f66b8d83c0022b00ecea57f1e35e54283f37ef3cd3615f2ad1674752f4ae95c179ab1168830001cf1682d0000b23e57ca000c0be57ca000c498cceaf940039e3126240005278ef1c00271f20f21e3800, 0x7fbcebd8c6d1b03522d02c8b9ea469bc776500605a947f07c80633d622ea0349c97aaed943418d4ba73206336c0d15bcaec6d1bcf5768b7388c56841e4f6cbf35d8b34d542f01d45e2c8af4a7b000590d31a6000604d31a6, 0xcf7b2345b82707adf6b35674a000b21b8370000c09b8370000b227b4f6000c0ba54f60013d8f0810ff06d0da0005906d0da0006046d0da000038274568ab9d5db95fd1b8d9bd67682f015ec3a7822fc9fe45817eea7a782d, 0x1867d5fac67370359eaba5d4ba79af34bcaf9bf79b5568bb21a1be2d28dd1c6b8bd6faab2d09b8106b60c09b00059261c1800057dfe40280a0a043bdb7c848e04000d41a371b360de7b9daf39c697a7320633cb4d15bcb68, 0x804f0ddf40b7b7010919cd40819e07c0e7d09ee0a04b83aa4d50c4db0bc85078da000311db95f28da83468f6c6c745bd676cea368328d91e00a1fe3e3804f0dd83be816f6ca49230ce18c7aa7b1a71162ea53768535d3400, 0x1e03d02882c8b913e2d3a78daa4d680d31a8fe1d94011e4ea101a31b16e940015f1b403a2ac5609d035f93fc05a53c780f40a20b22e44f8b4e9e36a9354234c6a3f8765004793a840683ec28da00057c328d91e00a1fe3e3, 0x96dc1bc66b0960007b6363a39d8a36a018857c4d8dad4ad8379b9c74a1946c8f0050ff1f1c02786efa05bdb80848c7a9cd40819e07c0e7d11c60a04b83aa4d6844db17c851884b000e70af80e8ab1582740d7e4ff01694f, 0x6a3e2320674f0edc33489b73ae737909b000dc04db65d40d9f76ee169a26c00370de23133e346d18d7b7909b6ec26c00370de2de84db5ed40d9db7ee1188001b86e2de4d9f46b8acf6d7f4f34bd90d19a1e941360007b636, 0x6ac3d80039ace8d333ab5e1eda2f63342711a5b66b7bcbad51c8edbdb8d58a300071d079a33836f7a5b6de5d6ace476e0f6001bab7736713600025b51f0fe233a6401379bc62367d41ba5af04b001bb5a5b4ddd83100004b, 0x3ba97be4000a85653ce7c257e05ba7db8d95cd2940251660914f7b0841f90f00cf64a3f4047c88b83b0638330e91622c00014a66c3a000e61abedb74e001cd6746999d47b68bd8cd09a1e96d9ad7dbde5d6a8e476ded7, 0x7de83c35000458f6dd910405e47a1f9040010fcaf97c87e001b2b9a88c959e009e9390fc003b313c278000fd20a1a9ddc464acf15e000e0e6fa63f3bd7de83ded800f10f39f095f7b63f891bb23e4415f63e85428b1f222c, 0xcf6deb3a86a884eee2325682af15ebbe101d05e303e9818ef577c61600fbe17a352983d592258c56cd035000208811032008425f091bb20d4f84f94047d8fc8350002f848dd93657341a9ddc464acf15e009e01cfa669bbd, 0x7b01387a0512f902c6c04c8da5806a3d537018a6106a00059031062000604d7862001cae2d4367a2f3c3178e09818c33c63098000b23a220800025e7469826dcd6ec6cfa37c46406cba2dc741e6f6e0f6de9ecbae9f6e356, 0x7e42fe2c84c09d1b568aca1a900518a2eb364780037673ae2b3def16be3d800788c8012f3a34c136e6b76367d3da372e6e728c3d9b2e8b71d079c1b7bdb7975d3edc6ad9edbd06a8043c03280e4a0f39f095f76e4104609c, 0x246f32178f587b06ca51b236b31c3500076628c5180023ce71cd3ce7c257e2117c246ec8f93ec7e4fa20240d594b4207c2181c364e6c14465076cdc4d45dc84a3000738e6a012501e0f39f08652beea202bd81e8038be40b, 0x758fdc072d95b79e103000c93969bbe7d686e2f631af001e203566fcd2dc0350000979d1a609b735bb1b3e9ed1a1a9b80f6de4e737891e28cffdddbf088c959e28a313c03a0bc607d2ef630bef5a6f19e5bb146b170fa444, 0x17a198000a7722e69142c417b8cdaa636d16de9be6aa17a001b4d973b68670e0bd000ecc33066000efc15866000195fd86682e03805c1a3f0ed9d08bd7ac5ee3702b7be72815800766191160001dc490b0c034acf0a0b9f8, 0x49e72800424b637481cb69830728003ff7dc5ec000a7050f38544177ff110fc3c51aef185e8002beeedf84464ad055e2bd77c2818074178c0fa5dec617deb4dd8a354691722212355ef3217a2c1ea95ca62580ccc9189424, 0x88b1ca2ea53768535d31cb80030e1a1f57ea97e339b85b6359ea9ad39459aa55575df9edafae34c5dfd3f0b6491409d095d394001cf15d2ba00077546742001ac262b72988003e174c34df940d1b395dc89ca644c7eeb617, 0xb5ee88760d10003ba963a200098bd6262001e8d3100069826dcd6ec6cedc373b6035f9bf2b8662f848dd90fd24307c7a8bd2f6f85dbc423e4fb1f93e880901606aca749086070f00ce365e21cd4088c93d86312e9c68d0d3, 0xdeea51689621a7ec4b00d45fafcdea3f878ef5600b3d622ce8c03e545ced9434344fe346f49d4afa51d0a9c7aa56dc75973db84ec3d8aa9e34508607b0003c032ca99562303de7b6b063e5987b000e78b9973001d3c689ed, 0x722dc337b450f7b605fb7bcc1b71cc98f00107b66ecc6862fc0034c136e6b763676e1b9f37e57722d80d79ca804940783ce7c21960bc057b057ddb9047501d4074558ac3d1313f217f03a2cc362f902c2744f1b0131fec6d, 0x6bfbc9b86d8723919b4eae686e0b631af001bb1b3ee7dccdc1ceef228c001cd39cdcc478a33ff2f6eee2325678a28c4f00e82f181dec6178cfbd69c2a46b172221237983d61ec1f2946c8dacc723c0033a34c1379d72be69, 0x8b8c4b236dd854f31b4c444aae9217c6e648198003a46f59ef5735f6acd0f6bec6704e9000636c38bbf3deae6bed61a1ed7d8ce09d2000766e89d100077efe9d10000a5088f68000caeec1415f8167280034c136e68a367b, 0x5ac246a0d3f63ea62d45c8d0030c0160150f55f29ed0003c04637a96a2a0001ca01c198330000cd0c0afa5678b1803300069826dcd146614b6e21c2714e0a1e725115105cf6a507fefca0fc4678af5d69a580cce89e33ef, 0xde8afbb72f87b5fe3e3804f0e024052930347ac0f8420a033c071b2ec238ef4828f10e68634a634e0ea717691162694d5b6bbf90ba639630e1a5bb4be7b40015f2f83c0288750cb05e02bd88221387a7527e51b46c435, 0x31e47b3a8bff0019b24e5a6f0dc76c6467221980034c136e6b76367d3c6bdbd6360cd903323540cc000d786639e198001ed01c195dd8d91e019caf8637f9009e1bbe84d18cbe4041eaf10e7c678407cce78003daeec149ed, 0x6c196da8f7e8a712a2736f097a37b30660d5dab2e37b31e001c5370de41a8006ccd16cfdb7e8d0cc00025866694d444de7669812c0004bceb9d1a609b735bb1b3e8d0cce39a16c60cc00025e7469826dcd6ec6cfa374f06a, 0x6cba2daf255ddee11ae78b749dfb51b706a394f2545079ede7c66abd93121ea0006dcdaf733cf001d97193a4000e1db06f0d46d712a800895139b7e8d68adef2165c35edc0356f16c07b40064bcb8de0d78006cba2f4a449, 0xce0f7c006dc6c1a871a3536e9ae35bb7a7b60032db518a7a8bbf3667a80033ce886d07b400365d1663da137edb87b5ea3db6bdbcdb06a3c82d4da965c31e0032ded78a2e1ded8007a996f6bb517acf500039d70f9c1eb000, 0x721b52058003e2e95ddbf088c95a0abe1182f15f73ab8be7da13c3046b0f52b9d07fc62c79bfa0007c5ce15f820e94be3ce0ca3c1f1c0278648d18a037d0b4149d8b74a00338ef36a4e73383e9000d09bf3dbce3bcda939c, 0x86a001cdb4bdcf0980041f845a6dcdb92dcf08800368693a072d37a732e435a422000d99ab69483e001b067ad13a51ba34b6ccd8f2569b6a3969fd35b721b520d8007d2d81ede7ad13a51c93746ccd8f4de4a693969fd35b, 0x79d0ccafbca1aa3c209432786736220002c83546a8000a4f29e50006ccd49ddc4682af5df08c17dceace63c601cfc971ad94b10d58e43fc3310c003106259de1f8007c63c0329f676505e1a94cea453df0bee75717a178bd, 0x7b07d807bd53700aa598680005901502a000604c602a00036df8f2b7a20386c0d60d1c5807c5c7a0ebc1502d0a313007800e56f44073aa1b7c5a2e16374603c7882d85603c0016432664c0018132664c0039e32664c00410, 0x87301202b0a5b6b946c8670c694dda0c274c30d295b986897ca58002c8308610002bf0c1f94451a6cf93d8f100057e184312f8f8ca78f08b0ea432c17e7413869bf81b6000f895f2f8d4bbf193804ea0820f00ea208a5865, 0x738feb78e4a6c0de5ba6802c6000c79edeeaf7e05c1bde6e71c3786de308b6e426ddbdcfb8c52ed7d9da9e5c6a4d172d3fad93929b7b79d68e434db66d2910cafc338210ee220682f90c1e72672463d618bb21b67c9f90f1, 0xd44d71f8b796d1a6dcdb6cdddaddc914b001a8b40b7ad7aea9a0bafd71abda9b81db8fc4003776e9bc5d7800c95141ba6f1754001ea1ed6c458da934d6a2d273464adc9badacb6e70db71bdb8fd9258c003626cddf9ae6f0, 0xd9cfe9a0ef3d92d81b3e7ad70dd2248006cde2615b536b7b47683638560032e6d86a4d8f35ee1ecddc1f8c2b000d9bc4b646b9b87b83f1ecd9af2b3526a302f34422000d99a9f89816003b576b8a4fc40018f3daf50a5963, 0x22041d142d354635a2bc5c236b229f45d0003ba944570019fb55b5c70dbce29000d9db61fd341699bcf64b608999eb5c3748a20022736789800345c226cde276e76a6fdd9b63661c8ae49a8e9bcc0d29adeedcb9b61a2b63, 0x2bf0c21886580af621904e3ecfc9d902d3e5173d49044a8589f9a540003c03280e09c14636c63000590d81b0000604d81b0000e78d81b00007c5bcb7ad68d99ddbf04acf8460bee756731e5bc601c7d9284307e48d50e3b2, 0x18468836ba68dd000c102a1acf54368002c92e23700073c688d10001dd282360001dd28a348002bf0c218c10866de5bd6b48650347a4558ad0e4784630a2fc97eaee7b09506dc4f74cc9d8e8d33018b1db33150d77a33800, 0x6c7969efb45d9cd9bc4f75ee7dc5f8f66cecd2e28e4a6f3a05bd6bdd68dd1e7c52d93174afc338206c0c9c442f90c1e700d50299e1895e8ce1946c8f00cf01c4b88b7f9009d8149808440918f520f1a52991b222ed27bc6c, 0x80f0180015f76fd94c9c5d7f901210bc38a2f10e6a674e2972aac67001144aff651e01960b80e4c4f6028c118b1bdf9d7b178e99d2e5558ba000b24518a2000c09898a2001bce816f5af5ba3cf6d5bb4c1000817971a96d8, 0x89302f2e6d86a4d8defec60da60b256b86f513b5bc677259db76b4c0da003c5406776fc1ebbe17dceacfb2507e4ec969aa317b17217aaf298c699245d8ce00148b10c09174003b7eca64e03406001175fe40529319c07406, 0x3e2e71cd449776fc22325682af8460bc57dceac518a03ed09e1823587a95ce83fe36a6ca63c6c000ecc500a000112620c42892000f8c10876b29683ce2bee69ce23145d66e24800cb86bdb86e1296000c794bd16d9a1142b, 0xcb6d82366f3938001bd4506c6de23834e72ad2f6beb7ce2d7dbce818e200376eeb6951c00044a8ded8dbc6d88de0022544e8df13346b45cb8dc0356f16c11bc0044a89db877614b6e0d176c68d6c0d3b79eeddd71b237800, 0x6afadcc780031e1b62544e8e3dabb3f660979843680089513b52c716dfa35a2b7bcb86bdb806ade2d8238800895139bd6a5d171bdbde8d71fbb238ee16e1271a74a08e2001cab4bd6f9c5bcb60d03b5dafca0001bb775c70, 0x6add97b346fd8dbb775f6a944eedf84467c2fb9d59cc78c27a1480e3ec9411abb220f2cc6b49b8de0009191f7652cc0044e86711228bb73589713f4a0aaf2880027189d280001643586b0001813586b00039e3586b00037e, 0xee3b27b9b86eef95fbef79ef9dee618006deda363e9b7253340037e83f139a2c67d16dbdb46c7d36e4a6180089d8cf2e6786e1dc0a5b68d3626da5cb80007c436e336f392b2044ad4ad15bd44e31fa375b84b0ccdbe2634e, 0xab74b00004bc80cff46b6769d46a94000ddbbae8d39aa34003766eddd68bd65598a3400220c42882000f8b797c2305f743014eac1622344328a2cbcf1000dfa0fc4ec672e1a9345987b3b3a4cdd8ce49a669bdda74626770, 0xdadb61b05af000d8db0386de3bcdb852f0007c5f09b84e2edcafbcef138d6941934cf4b27ad2fa8d58a8d69b2113e8d895c27d66294000686d2f63d620019e33a406a8c001f095f79cd9e8d39b69dbb33c34ba5e000d3277, 0x184e9a000c31acfd4dc3d5a51b308bb43cf19d31f4514b9d950850c47c54eaaa3e000e78a9953001929a0eb7d78f84afabc79cd95c6d286cda9697db7a50001b2b66096d5b2033fd1ad9e8d39b72b6bdb86e1de4d86db800, 0x2bf0c21897c8647d87a3d51b14a0001f1882890afc302f90ee080f547c36c69b3e7e49ed9f000c94d05f0ebc76e57e184312f8af1e736571a48c7a9077647c9f63f288b03602c0461414433c1c84303929bc42bc735da271, 0xb92c7d3edde2fa000f8e74c66de5bd6b76fd13b2535268bb3a66e8bd8ce49a66ed3a3131b1ec9cb4e1b2bcf12bf0ce0843b8890c25044167d008820f08c658032a543e74a07a4558506e1762fd67aedae4a864ff0d2db800, 0x7c5bcb7ad6f07f5135389d928afc3382064e1dc4476f1061800d94099e1895ea59b3a66e8bd8c52dc934c899b259f4022083c2319600caf612a4113e74a0270f48ab15a1cc4fe9f0a0dc2ec2fac75db54d7e6a196e5da, 0xc2e088000ee2be492019614acf0a0b9f8758038bf1f47c0ee46b85050afd8bd3dddd5bb964617000ecdfcbf9000efdfcbf9000149fcbf9000ecfcfdd6000ff0780653ececa31c157c2305f745e84e29c5ea518491191627d, 0x4fb75a17c097e07d9d90d67e4b4d7f2351830c1283f989cdeb45ec629641dc9539d364229f022582a3a4ddf385232b3d28e0003b8af9242c300d2b3c282e7e1d600e2fc7d1f03b90a0a146bc281e5025ec80a14f11811021, 0xd9d33763392699bb6266c9dd2e18be8008de1b719b796f5addbf41fd4513b25353986fc7b3674b6f9932e1af6e19acbebe17dcead030a7560fc969c5c53ea39b434dd365f4001f1776ead2b3cb01c731e31f488cf85f70a7, 0x7e4ff13e94f1b63c028c58752cf47ab1d627ce813aec5b472469bb6c3aa198fdde2fe00013bd101c5fd853f785916f8b4367a516a09fa577809c0046f0db8cdbce4a6f513b5bb7e83fa88bef6aecd9d32b5b76e197337b81, 0x862578bf94980901606bec1e019e038741b23c6013b081018d800f51fca39298b0218ed1de0c204a125d33d1c049491c820869365400490003ba9bbd10003ba493bc0003ba4728e0011100695e2bf0c218c1079c5f219b52, 0x5fcec87f10740ab4d51e001acf4561108a7c124000eea2cf44001f16cceedf83e17dceace63f978c038fb25014eac1f923576441d69aa31ad4e62e1085914f8bf8006e2d49ae35b6cc57e19c10877110be43079c03533a81, 0x1d971c97f0007c436e336f25f75c46fc95a2db340b6b7a8b6e76ad62df9c0f66d5bb1b676afce995b30392698d71a96edcdee1b74ee8092eedf82567c2305f73ab398f2dfcbc62fe038fb25086029d583f246a872152ed]
private def c_0_2 : List Nat := [0x125b286ddb9da9bf767ecda532b6616b8b0b6c35e6c1bcd610006cba5345f827039836735269f12364b6fca3abdbcac2001a51a1678c82d48be8000db8cdbcc6f2fbae024b682fed4f6e76af04dfa0ff66d37981a6849, 0x685a5209f67749e29f8805858def674488dedbf63ec96dcd332541300194757b798de001e964b6e10b00076500bdc0028006cb9d1a1694d16d4de935ccd2d7a29ef26a4e2b25ece6df12364e5b69f04c006d86bcd8379bd2, 0x91da34248000da125b297dd16b0a2544e6dfa35a2c8eecdda9bdbd235f0b0356f16c0b080004bcc39a1bdc8e0001b424b652fba2d614136a7d9a473f1584001e935cee1239af360ddf2380065b8a7b89a7c8e000d9745e74, 0x6f130c0036070fb5e66800cb7141b0671de2b0a61800898dbf60c92001b31a1765d1fe271d003cecd99a906d89596d613607d30b00037089da9d610006a39e1a10bf0da000368496cba2d61765ecee93bf76a6a504e2536f, 0x6d591def800710fa5ed800093b31a137edb90b261b53a2cd49eded87d2f7e66b65c821240035c7adbcb7839c6bd9c1edbdb001b333c668cb86bf25b51584f5b796f07f5458006cc68512a4968d68b90b3c4c36a333738e70, 0xc6511a0abc57c2279f702e77a24a2f43d7df0961814a7fc6a0d94c4c72001d9892124002191f67643c1cd15f81af61f940105a0b22d1f28b8b295e3a84488bacc632001b374553772b6dc006dcefedff6dd37001a2b3db92, 0xdea00004f70012003b2802de800365ecdd99b445fe5b710e1b79ed1001b2f66ecc7b7b61a9edc6b2f7edbeeedd38eb688003e38e5cd0657763c01415f820f8e013c32f848d1222e7d0af165598c74001cd00e8643c0fb3b2, 0xdeed73b2802d1f02f7d800d97b345fb41cf1be8006cbd9bb31a978ada2d737b353dee2ff7cef273ad8b3867b6f4dcf5c6bd6f3b440038870dbe37c800686d0736ef800196e28388de3bdc006f4cac027b36f5dec003b676f, 0x3e257db2efc0cb015ec4323ecfc9d902d3e40b22d45c750af150a2441f642c80003e2d94af97c1e00a1f1c02864f0ddf17b2468937dbe8578a86c86fc00083d086a5df600365ecdd99b477d65bdf6e21c36f3da200366668, 0x6f272a1800e2beef62325682af15f0bee110249f94277de94053ad34a28d491c5c74495de61a898067f7e000766220440003e3641b2bbb7e11192b4157c2305e2bee756f99e01f684f0c11ac3d4ae741ff1a832b2f2c8000, 0xd98e21c36f3ddfbe161682dfd929beb7fda5bfc001f1df8304afc102f8f3b7f0f07c7009e1923448fa15e6fddfc000f8efc183041e74332be195ec4323ec3d21cc5b7641315f1f27508937eefe0007c5bcab14356537e800, 0x22fc1400704820f38afc302f8fc9fe02d29e36c783a98b6c743282754515b07b2dc1e000f8bbb7e0f85f73ab124731e342901c7d92823576445c838d6931c10006e9d398eb81000e00d2380800d82e6f76eeb735c000038d, 0x3686d00039e3686d0001f1cb62ff66ecb6839d37d6f6de4d7c7b6b8e0857e19c10877112289ac8825f21825c4fcaf112431c1e5260240581afb2108f080fc1478efb804ec0fbadb20f52e90afc1ad1ad7e0000ca3c2013b0, 0x7e1119f0bee756248e63c6e10d7c071f64a08d5d911720e35a4c498000ecf847080001f8406a5d42d73840002bf0ce0870679cf286a8f08250c9e19cde0e000d61b48669f941f06e0c0012e451ab3c18001643686d000181, 0x12766ecbda36437fe5b6838cf7d0bfce9c074e368d17b0766702d1ade4bff666a5a957e2c2931ae32d39d6e3b5f2bf7d6addf38277be0fde77af77ee3dcf848003e396c5fecdd96d073a6fad98b0b5c782733c1f6bbbb, 0xc9596dbcb866c1a0a2770de1400379eef6e1c34006a5c818cda9379e16deb3f6b867fe0386000cf7addab70b001a9749679d26d59bcedcd6ededbd6b8e1400024eccd9bb2f68d90dff96c5fb41df58cda9709ce1be1b8f09, 0x2fed4f6e76af04d67b368ace9c473034d697b1b89000cc2d0f3a6766a3c44006923dad9b45f1000012784f0acf38cda0e4acb6e1b876bd754dd379b5cd44d98b1e8be1e001bd44ecf7c35b33886c1a5387000d4bc2b86341, 0xd17c3da8bd42c7dfb897136f4dbf57377cb4feb6a6e5721c3c00351d70de5bbebd7f4dd379f13000d65a9edce24000bfe336f3ab9bd6b86b2d4f6e70f001c2424f0ae1ede725710683c4b5c37acf7adf85c1fc7cd0f85000, 0x2f8d49f93fc4fa53c6d8f00a3162073a9627ce9762da1a7875916221a3874006b1d70d4f8a800d159edb637ad458cf5eb51eeb08b8a42bdd9dcfb8bf1ecdc4da9b5bcc108800713db1c4c0068acf6dab8a000e15c2424b66, 0x409009d80fe242a3b8b90851f5238c0002428c96850ae2e000f8c4401a578af97c8830ee083516a59bdbd2ca45d874a4c0581afb078074116366010fe51c430843bca900978b0001dd522a4000888034af15f8610c6083ce, 0x1fc81569aa386af462e31a65838d5d60b844001ae37a2bf0ce081938886993bbce4cfc5b74f187e5874a7c0e3884f6aee1d000e789e93d0010ee083516a59bd6844401a578af97c8839e1bd14980901606bec8423c03a08b, 0x79fb2387b66d16d34b1e7084dc600067be28db37370f0007c785709093c3f5168acf6de9b668b844de75c6afe2ad4f6e76a724e57b36ecddd95bc035c6a5b9f0ebbb4acf5df08c17dceace63cb7f2942180a7560fc91aa1c, 0x196f6bb516c2d7ca3670697c680037ad5cdb9b7ec8d38d35c865a6f0ddf74f19000de9bceb3e300038504984592b2dc506f3c635ee80d72de9b067bde2d99b868b7d2dba136c88440021164a6f38ce2865be15c2424b74, 0x1c261170acfd8e34135267ede7c06b884400024f09845c3352f0a6f513b5767b6adc638ce8be35b238df0a001c6f2dc706951334e71b00113b52b636c1bc786ee66e12723644cd39c6c0071a6c6d8378ee66e0d2df4f1a, 0xe1308b8f365d16125bcb6ed7bc7da934dc979476468a693c4b626a3891c7c00365efd14daf3af6e8d7379f1f0019fb1c35267fe035c379e19af75a71ce3c001aaed86bcdd379f1c000e1335b7773bbcb86000d159edb670a, 0x4b0f5d72b1cbd5c90003bb01cef52b3c57e07da1e950764f852811021da0f91800766540a800077e3b8a815000012611365d17c2b8972089dc25a6b6c8a6d7b8770dd5cd81bbe41cb4d2dca09be30e4391000e3fae390000, 0x6a5c8000678c84d45b3641e4c001bd44e6cba2f853796ddaab64448881a51ddbf07aef85f73ab125c8ce63c601c7d9283f28c0ec88bab35a70d46b49e8b8c901e29fe49c94004157760b9f0bee88c039dea5682ef1630461, 0xe15c2790767749dfb51bf169bc7dab0056f4dbf5bb706ddba76435ee1c1240071fd7192b84c22e3cd97458496a4d35a7b51d91a2b28f126d1a8f62448e3e00024c226cba2f85712e41c89bd725c95abb5bf0b83ed0f20f26, 0x8a1c31af65ada9b95c8049000dbf46c4e6f523bb376a7e2def2e1af70996bb8720729addb7718dc4e41af6dee4400376eeb735c800035269b23bb376a7e2def3465c69ee1376f70e3e003b2f7e91cd4b87000093089b2e8b, 0xdbb969c872200012766727986d15a1381ccdc9c006aad9b64393800895a0b8f6cdd9764392800845e05bdf6af05d9b6df87093c24007846a6127b5787ecd08800709844d9745849e3d139b7e8de1dc7f9133f097e032565b, 0xd981278ccc3d9bbeb7fe5be4e00261b81986003336686842ff8c800d4a7b5b7e8d093c9fb333fed4dee38eddcd1c65a0c7100113825f80c956bf86727000dbf46c4e6f4da024f27e3fc8b910006dfa362772267e12fc0450, 0x1ba76b388e4a00238e8b734da3b2f67efda8fb534d6925fe09eaad9112391000d17b3368e8f685e13336dd6a4e4332f0e001a2db472589cdbe38e8dd1fc3a388006d0dbf46f223db8cda4c71e4ed1766eff68396e38800, 0x2fad0a246cee5400024f296f6e076e729000d162768bdbb99b2e1af720d08356d5d28d83948006f5c8a38e8b734da024f0ad55c4b6eb90e51b235734d8a7969bbf28001a2db7c48d29c95ae3786c5c9f94000de5bc5c4727, 0xdbb92f5c3906a5e2a29e5a6eef500068b6dedea38b9a6d012791784dbae4394633d0258dea349dad9972d41b6efc95a16ae2c6003458498e2deb91784dbae41b7b9ae51ca764f2accb969a1378d296bf94000d16d49a4e66, 0x2ff04e246aed92db9ea00009306fbf784cfd8e19ff80836000b1e8b092d49a6e38dd7e13b3ea3ed4fc5bdb8f00bdc762f737a85fe37c48836003bab5189192b64b6e7a8003458496d11c7871637a9e13c577eca2d24b1800, 0x35edea2704b69ed45ae656de39a638b5e827ba385362826003459edc67a6dbcb62dd0d81c317dd5d1c400765ecee93c43f1c9797002b7083600345f83e13d97b3ea3f0fda9f8963836d35bd8056f4dbf75f81d8bdc7b9bd4, 0xde3b8b3c6506c0de5b4694dbcd0daf6aed93a9638f0986664e223b734c9de50267ab756c001f1776fc2233e17dceace63c60e628c071f64a08d5d90fe1ac48648f09000e1dceef18e2001ea41bd17e1fc416369b92f3465c, 0x566b4d2c4358b8c719229f8bb56c0044e6f4f520dc13eccfc745f70e40d371ad5b67fe06033bb88d055ebbe1182fb9d5bf2566b4d2c4358b8c719229f8bb56c0068b7a906e09f667e3dc39034d6df139bd668cb86bda7b51, 0x1b6229ef273be0735b3fab6001ea68b83704fb33f1ab792f5c35067ede5b7781d7bb278777075fb8a09800d7bae325f8bdb0dd22970e00104dea41bd16dea2755b6e1971a933fc6be06033bb88d055ebbe1182fb9d5bf2, 0xe45ca3b333f7e3dc39039b6d9ca5b7377d93bc5c4360d2956c006b8d79019ebbe17dceadf92b35a70d62e324634c414fa91c09ca400676cd7141bbb9cd71bbf7837a6c1a51a1b87d5dca00078167f9ae28377d7113825f22, 0xe063c8a63f687e59f9500089ccffc0c067aef85f73ab7e4acd69c358b8c918d31053ea470272800192f2e44e6e1c8800413efcf5345d5bc966bdbd44ecb59afb33f1ee1c81ca64809258f3309b69756c00413efcf5345d5b, 0x325ca8f6f2b0019df3ab41e54001ebbab7e50d60a8c1776f85f74464b10c1f867687ec482bf2acea64bc29edd92d042b8001dc57c9225682e7e1eec030a0585e13ac01c5f8fa3e0772f640544650a35e144230a63d477a34, 0x6ddcac00676d16dbe2777e776fc20abd77c2305f73ab398f18073f28c0acd69c358b8c918d29f0af81009f2b2c6b644dee5c32d2daf2e5d3615c001f1398f85f72351830c20ac273a0ff9f83bb3ed0f73b677cebe14c5ec9, 0x806f09d600e2fc7d211a34e06f81dc85050a35e140f2298f64053dd56713b05b24e5800227433327111dbca04cf4b395800cedb6345b6f6f415f95e77cebe146d6c93dbca82b800db1a2c24963b5fb9762e9470cd0b64eae, 0xcec15c25e772c7cbb72b5e0ae0004de9c696d9f75f2e001a2e09f7e7a956f9172889cdc1bd057e57cb71af0a68a15c003bb88d055ebbe1182fb9d5c307e4b4d2c4358b8c719629f575cb3968001dc57e231244ad05cfc161, 0x6b9bc5ba373de4f500068b7a904fbf55be4415f5c3796ddaf75a72fdb1c73983743dacff79b86d92d21cdf200ae0035c379d69af76c71c6e98cf6b7130939df980006b8e13c0f2f000f52adf22827dfb45c4e6dedc36c728, 0xd04d9bc53d4d0304c00057826d96adb66845a8b988000aed4e1135bcc108800638cfde23c055b001d97b376a82702dbde7e826003b2b65c97ae19fb79cfdaf5b36817a9b61b1b7475ef3e296c9691bb4c139bdd904c00364, 0x2bf0ce0843b88910626430941b2618b3e804410784632c01952a1f3a503d22ac28370bb17fb3d76d7254327f869cc80041389c15db284bd4b9df34049f116bf98731001139bc370cd7cc0000576cb04f98e4bd71cc1bcebd, 0x1e118cb00657b0952089f3a503d22ac39e9f0a0dc2ec89ec75db54d50cb72ed5c963e9f2ef33e000591d73ae000149d73ae001139b7c4c297ccc001f1dbade9bceb7c95e21a2e76685b3b986d8b5ed8f44e5a696d3278eed, 0x6d0cf9ddbf088c95a0abe1182fb9d59cc7f2f18071f67cd09d2843014eac1f92357650f4e81074aeb4d518d67fd4e4d4108a7c088ae4c467c000f8b656f4d9b40b7989c57e19c103270ee223b7882cfa184a04cf009d7104, 0x6cbcc5b333ed44cf8004136f415db2b66d038d73d849e65c8b33656e66cfb95bbb88d055ebbe1182fb9d5c307e4b4d2c2a386b1719731a575cb19f0003e304dbd0576cd8d73db426cba05bce4a89db3b63b4b699bb74dec9, 0xc67961b834b938eb80041389cde82bb6567ceba1104bd4b9df2565b8a198424b796c0def19e81de3b5746f816e0e66266ec939c699f00089cd97b3f892ffa87b53f16ccdec0284bd1be05b8677899bb24e71a72aeb800057, 0x7c2305f73ab69829d583f2ccab4d2c29586b1719a324620b0f033ae00104d9f765ecdda9bde8d899e07760576cba962704975d089a7395c81c69d7000ddb1c1a6662c67902513529e399611000dd913b2565b8a0de5b06e1, 0xeebca32071b001dd3b9422000cfbb2f66ed504dbd0576cadef46f81899bb1d7681c6ade424e4ad6f089cabae00104d9f765ecdda9bde8d899e07760576cba962737a75d921ccb5672bbb78de50c80de65164a77711a0abd7, 0xda3c65a1467e52d4b2c641d16dbb32b6099ae1dca6e867c0002bb65826dea2733eecbd9bb53f175cd9a05c67c6bc8a5c770845dd42b80067d04dbd0576cba95d771bb5e127246356aceb800765eccfc6273786e1dc2116e1, 0x3270ee223b78825e5e74a04ceff201432760efa020fd40903b8ba362a35559f00073c544a8800e13969fd4f1ca104c0076589d019ddc4682af5df08c17dceadf92b35a69621ac5c638c914fc5d75c003b2c4e6f415f66049, 0x924deb66787cef04f3ae48c6bcc05fb666b3b61bf68bdbbb59c3bebcb4fe9c86e5970003c3e76826001bd76567de1389049c6acf80076589cde82becc67d9231abaecd1970d7f22df51c778b7ea2dbcb786dd82657e19c10, 0x6e8d736b0496fd99f6880068396dd538870cd7379e8f0010b3664b8f08d4f896d1d15c4366ef6db96df1fb926b8d0773e5b711458007846a6dfb6e4b8001a3fc4b668580002becc67d2e024ed1858d0bc2666cede219f000, 0x7dceace61f6124f0213c3046b0f4e82577fc654d44bc67c0025c6b86f3af75a71c6b91c5d7ef2d1e0002bc2c67db328b6b86f3af73ce33d1fb3768f136b91c5d7ef2a2c0002becc858cfa8b6b86f3af73ce33d1fb372dbaa, 0x468845142d3907171112ceb35a3c006f8cb6df5bfed2a2c000f8ea0d0cd3f7f6bd6d7bbb1c8657763c01415f820f8e013c32f848d1222e7d0af165598880000f8857d98cfa165166cba3f66ecb880eedf84464ad055f08c1, 0x7e4f2dd911720e8d108ad39071711121e586b3acd68f000d61ad77fcb398f5c35fa2da3cafc33820f3b833ca1aa3c2094327867346a8003e2d69ddbf088c959f08c178afb9d5be6e107d92843014e8d5623f2796ec88b907, 0xdb79633135f6fb9bb5c707776fc2232567c2305e2bee756f9b841f64a10c11abf2796ec88b90746884569c838b88890f2c359d6686a8003e34df2ce636bedf68b6b8e0eeedf84464acf8460bc57dceadf37083ec94218235, 0x6838cf7d0bfce9c074e368d17b338168d6f3a975c0d5b35a3f1f8495f99964c2fc000d7f6bb996ad99747800cb7459a0b43c679c1b8d9a000d49a0c406cba971f8d5de4e75afef11aa000f8e74d05a971fefed0c35747b56, 0x71f668002fc67c15dbd492d1b26024daf986e0724049000bf02becc092dfb24049001139bc3700d5bc5b0498000cf82beccd9bb2ec86a5dff96f7d0bf6839d380e8de04bf2273786e1c9c7b2fc000cf82becdd976437fe5b, 0xa15521467060011100695e820f3b1c4334b857cbe4418a3b44328f010222dfe3e3804efa0210740903a4b58b21842146548df00007749692c0022200d2bd041e715f8643d0784635faf6208d4b8b7d3ce9294b17b4400700, 0x8609713f3ce5a003518c312bdbe38343281a3d22ac391e118c28bf25d8b917ebd882236ea5c5b89fd3d8eb133a4a5069e24afac8a78800888034af41079c57cbe4410ca3c04088b7f8f8e013be80841c7f20481d25886108, 0xe0c001a8bfae320019f6a5093a09bc857c95b317e67ed70e0666e58687aa225648cb2dd76aef1715bcf4e6e76d0d3360e8bdd33c5a8bfadf0000f8e48cb2dd76e6826f3ae325638c7f9d731cf12bf0ce0843b889146209ac, 0x560fc91aa1c20e84569a9586b47e2e33262038d61e069e20007751fa3e000f895f8670421dc448830c1e72d001a8c61895ee0d0ca068f48ab0e4784630a2fc9762e47b10446dc5b89fd3d8eb13528a8869e24bccc88e957d, 0x182fb9d59cc796fe52843014eac1f923543841d08ad352b0d68fc5c664c4071ac3c0dcb0006f3ce0dc7830003e3a09bce4ac91965baf19ceb8ff6e6b8c71a95a1ea89e396b833bb4acf5df08c17dceace63cb7f2942180a7, 0x8670ca068f48ab0e4784630a2fc9762e47b09506dc4f74ccf58e9801a7891db16c50d55e1a272e62001cf16c2d80013025c790f261e0f08050c9d80c0790000b23c9792000293c9792000293c8790000f8e38776959ebbe1, 0x1c02e0bbfb785068fc3ac05613c058000ca03805bfb8350a1fb02b17c6dc15800c71cb0afc338210ee22451358f20be27e5a0034af7310ca36478081116f8e0110792c4308449da90087990001dd2764e8002bf0c218c10, 0x90717015ac309f4d08d82b0003ba9204f000eec1743082b09d2b00e77af2ce73b53c44dc1582b0003b8af924806959e116182e7e1d600e2fc7d1dc8507c0a1405c461af0a0324247ec2f86b3a029d08cf493eaea0ac00065, 0x7c7009d83be293010789231ea41c7f6fb44b03929c837680746150c74c54d4b0c38013a2ccbf53ea79ccf602ae8bacdb8003e3a2dddbf04acf8460bee756731e5bc6852038fb0924a10c1f923576441c7f117422b4d4a8d6, 0x8609f96800d4630c4af1b78650347a4558ad0e4784630a2fc9763095c8f612a4111b713dd374f67ac75899801a6ed943434baa9c998dc9c52be8db8003e257e18431820f38be1ac8825fdbab79c94197828f00ce20603bfc, 0x20e3fb7da2581c94e41bb403a30a863a683054c61ce87ea678db8002bf0c219b798650347a4551e118df92ec612bf52a0dbb92e999e98076ca19394343ce000f8b79c959232cb75e339d71fedc2bf0ce0843b88914620bc8, 0xd719f97e381db966b4e368d17b077c44acb2e2b664cddcf921baef1de792b1c7192ff8ff3ae639e3c1b996a805657e19c10889146209ac36e5f21827e79d0c4f38651b3c147806710301c458977f9009d83be293010918f5, 0x7f60022200d2bc57e18431821a721daca79c5f1bce4a6945fc328d91e019c40c07116ff1f1c02760526021231ea41c7f4b381c94e4e9e7768254a9a9b1853a2a44183362eaac99b0003ba9f9e70007c59f6a5093a082bb79, 0x7f90c07f4ef1d43387fd4ba407577de86a7f5d7426882568203eda28e615504000a7eda75ed75001ba773b6ba7e0021817c1d63a874edb1d4003c4676684d0f3bd24001bcb78b5d6c38fe78800714fef3f41a001e2db26f1, 0x598cb59bdef5f4b5aa5dc90011100695e2bf0c218b7fdb14de19a7e2f86b32d8f00cf01dfe3e38050c9e1bb077c9eca4c041e23d46cf0544a34cfba530c71c9da0c274c30e003f51ac6e1042080007c773a2f2f83c2014b3, 0x863041e717cd1abe57baf38da3c5f194f1b63c22c40e75316c32c17e75d3d712be599159fe8d33becb59bd823d18c714b183be000f89e23c077f659df000f862200d2bc57e1843179c3c0288657b104478c568b7d3c6dabe, 0x8a26b1e427e337cc7547023d066c001f1d1ad15bf65970f06b79b7fcb6d4678b4fdb1b9e9bd24ecaf39f095f867112289ac8609713f431410195ec4323ed1561cc5bb92ec8f940a57cb30ef9e27516634e22e3d0000afc30, 0xdb99232cccd71566b4e6e7df0da3459b7dd2d29a6674c7fc18cdf2c057aa0158000afb319f6a55f81273f6826f3ae1c0ccd895965c56dcb35b9f251b7dd2d338369c69598f1fe746d1a2f60ef8c90dd778ef3c710ce08444, 0x1e071c44a6a0125bf381d71b775b3796ddc71c519b6a2d272dc506bc6df726d572812400374d0dae1aab60d4a6dc00650cdcdb1af6e833600333e5969ee29c3f8d0920017e33e0afb3352849c719fb4144a6f392b5c381, 0x56d9745f815f815f6665bdb130dc0edcc91966cd37570fba773e7069858c0033e056d9745f815f815f6604989d24904163dcad7b2dee969e12400057d98cf97e02b6cba2c24b7a6d058da4e502c6001b838a0d5bc1af208, 0xccb1406d4c3000e41ca6e45e600024b3e056d9745f815f815f661636bdbcdc3b60c82d0b376591b4df9c0e778a19a36ef01cb5b95c81630007c46d3bb7e1055f08c17dc730399f684f0c11a99287a740c5bfe1b400024b3e, 0xdbb50348737bb42b800d199f5b704900015f6633e5f80adb2e8bf02124b1b8a986d7b2def2daeb09bf381895ae1bcb6e337ba06d394cca0ac002fc67c0adb2e8bf0258dc50490afb33782c28959bb2cb7e703b7579e5a, 0xe5f9afb33f1dc1dc19f000056125c57276b8e119f33e0000ad9f44e924dc3507276dd9f59f000c71ae17e36ea49a319f000cfccfccde8bcf9a182bafc000e3a0f19b000e28159af738de3796b86b8e11b7057d99a3292163, 0xc6adeb5c6b66f2f534163b001d971db3e000e2b2cb810561259f4c3d98dfb7c6dd2c7969ac3946a8e434d963001d9678c13687be000765c7b3c400659709bcb3539c67f96b25b586f58d661800702e2bbf163cb4e519f6cc, 0x6f4fe824b94d6f9e1c337975fcbcb1800d53aa9a172f000d1661b42cf19dbb2f2ccd1c89fd6f2e580025c381c89b5dfd72c0006bdce381daf30c0038acb2e04b1e8b987b31bf63bcb4d91b8b786bba08b1800dbad61aa33e, 0x192f34722e67bc9fd678685b3b63b86699b2799000987bcb78f2c710e1b67731001a5f3e849f16de5d7e8bcd7af75cc67e58003c5e7e89cdc261800056e28b1b4598796b966cc709bcb35f65eccfc7b4770c979a370f20, 0xd2e125ade8be580032235cecb8f71e800cb5e0b35f656a78e346f81899b879900005658f98f2cc979a3917336f5bcb46e357f4d9b2868b6d012762b86e58000b182be65cb37978b895139b872c001cb1c36ce684e233872c, 0x5658f9639dcb5cd638e6bd99b3bb2f667e3dc370f8109314dc316300130f91735c71139b8735000d6dae77ee6a000b1f2c738de37967ee69cb00035c6c9d971e73400058c15e5ae63cb1cce59dafccb1ebfacf0d0b67386, 0xcb458c15f2ce63cdb45ee16cddc34b3f1e4fb3398800eca0af85049e25c9f6633fc97caf96f3600058f2d6f1e59bc815f31e6592f347336f4feb3de646cda2c24b9070db17988006c59ef8537a6e7a2f5eb5b6f3ae396000, 0xcd7bc7b2f66e63cdbb83f1d99b3765f37deee21a1efa691a375063adddce74337a1ed9ef5be416b1cc4006fe6d7ce32db4368393f9c8006fedf759738001b3366f27e6e00370f20736db1ca6a0d6edbb9b000cd7d97b36f1, 0x114228006a0c74daf777310000acb1f31e6f96b9ab84d98b0b66ecb70d96f7d0bf683e2f3b6865f8de79de822c6001b2b54d0d91b7f73b001141b8b78e699fb1c682708d745fafccedcdc00731738e777973100058c15e5a, 0x79caf11243114c197828f080eff1f1c02760ef8789104367de8752556435a25f3700104219c3281b1562b43914cfca588db04817d96e1414c000f8bbb7e0f85f73ab398f18071f6124229282357644408b8d693dcdc003b3, 0xe6ee3f5a15f8670421dc44369104d817c860a0d40bce5780351243114c578328d9e0a3c20388b12eff1f1c02760ef8789104367dd8450e8d35515911a3d912e948d614c000f8f372bf0ce0843b8886d2209b02f90c141a81, 0x702dfb5a63b5e7a2c53000cb5cd5c22c2057a19bce82d7b8e366163d9bb2f98f00e039db9571117ed39c7e5bd68e21aa68b721b8f720a677711a0abd77c2305f73ab398f18073f28c0b652c308624cef108a60007c5bcebd, 0x24858601a5678505cfc3ac7ee03982303dddcf0006cc6879db32f01e6bcc79b800d97b29bf7350001242bb43ced8ec00399d68d5179e8bc420032d735708299ae42c14c0032d735708b0b66163057a1b1c37914ce29a2e59, 0x7c7009d83be1e24407ea1b3eec12845545647c2258d61a546c530008210ce1940d8ab15a1c8a17e52c46d8260c2c470573f0007c73be75407cf8003bb88d055ebbe1182fb9d59cc78dcf0073f25ee96197338c5bcf4000ee, 0xddda739cb54d0d9047b62100058c158a68a0de1cef34cfda1b1c3846f2ddf666bdd05b5f10e3bd83cdf66e8c68adf9b5e6eccad2bc2ee3dc9c079e95f8670421dc44369104d817c860a0d40bce527cfa18f3f0ca3c203bfc, 0xc43a339563b000d2da669fc42001afb61d2858c0016314dbc1cee5acd7d97b3621d98fc7b86e1e41b79b63946d0e43598a6000298b1ef073b9afb2f66cb5bbc15c71e59cdbb83f1d9bb2dc46f7683be85fe57e03a375063a, 0x6f3cf400765ecddab6a3996a7da33f37ae31adf9b800056dd4b1ea4e6c58c00450d9829815e35d0ade5bbed8ed1b3b9b6c6f0314f9b000ed18877d766ed4d4f4bb41cf193f9636be6c0034fee969dcb00063bcedbe80034c, 0x6a7d000002bdb1b51c868bd8cd51b3182d71a15bd740001968536f3d980afb2f66ed5cddc868bd8cd539fb536cd9736c182e53cdc00729d70deb94800ecb96b52b5fe7b9736c33f3059fb42b7ae7e001ccf68cfcdeb5be81, 0xd49dfbb535f6cda874ab546f7b539b80014dbcc15f37cec60a78ea4d32d7da66893040039be5a14dbcc15f40e7bb636a390d17b19aa6a56be60b436856f4608006cc733da2adf81d2adeb45b5fd6fcf78c354e7a003a0782, 0xd03d0b45b54da9acdccf43000db9cde9fe84000536f3d980af2d182e6fcf7a06d8da8e4345b54e83ae342b7a304001bcb74d03af5bd741001e0bb438f6a7a37a0000d98d7f4a67a6ccd61b9e95d6fda1ba6d8e7a00379f67, 0xe6c001c8354d17d14006cc056de8c1737e7add36336ee8514f50744000da9b5e9fe7a003436b86a7dabc1660ecdcdc006bdd5ade7b46b8304000536f3d980acb1e5a305cdf9eee5e86de9b9ebdd5ade7b46b82c600342b79, 0xdc9bb7a315f8210ee20bce594af117224b31d1c001f1776fc2233e17dceace63c613c038fb0a54a08d5d94b324235a53746000e6769eb7731d10006d8daee67a18002c629b7982be89cdb42e5a6f3d0f40ee5e8bb5369b99, 0x1e32cc90a3280e7de88d2b5a235a25f460007c6083ce8830cc784630caf612a1f38ab15a1cc5b850b459bb3ac2dd20001f114c58fa1f36de7b3015f12ed0e67a0697d9de073f68dcb3b4f45ec66f4d53a2379c66d072234e, 0xcb2cffa3676697d1c000a6e8f9739b163e91b91cdb4ed17965ac74800029ba3ed4cb858fa1f36de7b31c868bd8cd99ac65969dd1b76c4c3046dfa40003e3d18afc10877104be43079cb2917431e90ff1f1c02864ec1df405, 0x5c6963a4b1ce940007715f24895a0b9f87bb00c28161784eb00717e3e8f81dcbd9015119428d785108c298f51de8d381a06624d4b0cf49001caf96f48001cd8b18a6de7b3015f43e8f9736a748dcae4345ec66ccd6346ea0, 0xd99cdf3e8a66cdc4b4a65ce91b39a0f4a2bf0ce0843b8881a0be43079c99c918f5862ec86d9f27e43c61cc0480ac2972adb1b219c31a53768309d30c34a56e61a25fe96001b33bb88d055ebbe1182fb9d59cc78c03a183f2, 0xcb99bfb46ced2ed07a8800cb5bcfa834edb19bb2cbeb725997a800072ad3b2cf50001a37507686999733b33fe9c0039be7e6efda36c74d001d1f2d450e6c58c536f3d98d9b8968bcb9b61bbeb8e51d2f3b66e7d7d300002b, 0xdb1a3f96800d2acfccdeccea60022834a8e1ba226377e6fd48006cce9da836339ae9c003a3e5a8a1cd8b18a6de7b3015f51092db1cd39bdd3a81bbf12d71ade0fe657d758b95f2de5a003373eb7d60036668bd8cd9ba7750, 0xcb5cb4006cc14c0af79963ecae9278ea4efcd9825e86ab6de76c6d4d7a6dcb18002c7b305302be6dd1f2d450e99d3796ee5dc8e6fa896300029815ecc2c7d1f2d72d8a1d33a7752cdfcdb79c4e6df13025ec6ddbd4fa334c, 0xcb9d1c0002b14db30b1f2d305cdf3f638e9ade7b433fcb5a0b6c6b4e6cd53a2b7470da2f4a6d679fa81cdf42d88d5a25667ceafeb9b800e39b63463776e8f3f9b000ecae9278ea4efcd9825e86ab6de76c6b4e278cdce354, 0xced9dda2e7bd54e1b46049d17b19ac46cd67cb9aa737001b3b4bb86e9c0039bc4e6f40ac536cc2c7cb425f47e99da367697683d35bcb71d6f969ccf4700191b19b5d6a996ba6800cb9b619feced2ee1ba6000d99a2fc1866, 0xea431f025b08128dfaa0001dc57c924034acf08b0c173f0eb00717e3e8ee4283e050a02e1f7a3f5911c560adea3d4800789d47d440005288f11c006b86e4daf5ef4700058f6602be6edea27747c9596e286446f396ba733f, 0x300cdd732e959834ddb631b36a198c1c4bbdd58006bdd729c7aa8003e3139bd366776fc22325682af5df08c17dceace63cb78c038fb4274a10c053aa07e49f51a9f45b2ec928910566b4d2c435bac35a1f539624c918d42f, 0x804ec1df27b293010788f52208bc69adb4a766e393b459830a25ba61ac30d293f58686e12fcf5aaa38463966b61d500044401a578afc30863041e74338650347a4558ad0e4784630a2fc9713d84a90446dd4d8b713dd374f]
private def c_0_3 : List Nat := [0x6e9aa9bd6b4eadd1745ec484dd500035b6a9ad3ab0003e3973253798a196c15e8c093a2f633668d9d1da5b6b6f513b4deebcf5133aa15f867040c9c3b889105db97c861d55e72d04ce8c618f560ca3647806780e18dfe3e3, 0xecdda9a9e5cdb1ca59fb9c6f3b39fd386e9a12745f57001cdc158a6d9858f96e5bea9d9bb5353cb8cff67386d1812745ec6e8f13a33f540011432d64a6f396f9b82b14db30b1f2dced9df30e6b6a7973aa386d9d9e754b45, 0x738feb3ac26d17b19b362184c003abf542c6e71fd675cb59db9b82b14db339684970db38f6b45e15d23a59826f2dd323426e8bb1213000eafd539b82b14db30b1f2ddb114f89768d8dbeb67453001d539b82b14db30b1f2d, 0xdadb77a0b54e5a003894b86a7e134b68adb8e21cab92dcfc44006d8e252e1a9f84d2da2b6e71172ae4bb36e9ddddab1d6cb8a60035277e6cd098000a6057b30b1f2de6f14dce426cb5973c13532c6003abe76ea9cdcb182b, 0x711bcf6b39c70d96b38343c94de79bb7e68599f968003dbaa9bd36cd69b13a2f37001cb5c46f37399c1a1e43685c2b456e6697cb40068ccfa1274b377d1796b96b7ee6fb9b3834c68590f968006f2dd3a0ebd6a9c639b800, 0xe9afeba5800c88d1721e676b1d140072d2c629815b88de6e71c365ace0d0e78e4ac88de73cf37d16d53a2b42c8799dac737001b2f5537acfdad3b4745000de42bb6ea49a839bb97e6e000b18a605709a29f11e5ad9b45849, 0x78c038fb25014eb11f923576444159ad31ad50a2e111575503ab800e97bcdba6bdd7212f5c800057cdf3eb77cb412745b79d19cb74b96314dd17a5ef36e8e1f5eeb9097d52496e56959bf37345e8a003b2b3fed1973aa000, 0x1e24851940e3ef66d68ab88976606b21ea574a88d759001041e743b86657e1940d8ab15a1c8f07e4f63ac0db8b713ecc33a5a2ad70b615661d640041079c57dec4118b688568d9beb0000f8f186f4eedf83e17dceace63f9, 0xbc1d60001f1e30de9bbf46dd9d65ddbf088cf85f73ab398fe5e309e01c7d852a5014eb11f923576444159ad324235aa14a6235d64001f1e8dbb0afc1087711220c3079cb2806a2e86257bac8651e101dfe3e3804ec1df404, 0x102ff1f1c02760efa020f12428ca071f7b36b455c44bb307846b21ec034a8228ff23527422800888dd1bcc33eab041e715f8610ef553778650362ac568723c1f93d84a9d606dc5b89ee9acc327300ce968ab576d85543328, 0xd733c733845d69a09aa045001a2dac44ee30d53977578671113b845893bcc228003e313b45b58e30d539744145d0421dacad4ade5bd6aa6eed7facb4bdd9d61a704508a000f8c4401a578afc30863041e7441d1619478407, 0xcb7cb4b182bcfda1b1c379d7a78624f01a7fae766ecbe631240038170fb5f5c800cfd9d9a18bfd18e06256dcceb66bc2c49001d53c01e1001cb4b18a6057cdf4be8ccfa125bcb77d1796ba2e96d9ad63aa6dcced9afc065c, 0x6f3bcf38f4d69d1c3a2800893139bd0a608bb639696305724b5068de6fb35c0eb9c90d09a2e71e6e00346ed8cb6d0f9bb81d7392338b45e6e0032db43db1b2f3df02c75b944df39d6ee672d6656bad5b20f3700029822ed8, 0x786ef8e6a714b89faabf5a00030618c558ad034273f27f80b4a78f405913e2dc5c1a6b315f3f866ecb70a759000d079ab3fd9da35c4367db0e5775eed695d6000647c68d5bab800db1d15ccb7eccbd140065bdafadf24387, 0x6cad85bc35dde7d6337753711d6b6c7580007c60315f8605f1bf75ad1ba834f6e567ee49cd19be6bd64328f0050f8e013c32f648d172247d0b295e598eb400228f65ecd0ccafc3076ed9db7b4edd9b0376f59ed4194d60f0, 0x6c396b38354e7e114001f1892de85316308bcb72dc4e097cdfaa68df03a2e2602bd2ed0fa2e7bdd9b61ccb95eaf99775eed6ad8e9b5f58d4baa9f08c17dd0c053aa05608d107219b1fd6000726ced90603358d4b99724e5a, 0xde6e4b75eed8d9cdc00388de7b55ce72d001131b7c4e6f0dc370c49001adf243796a5aab223416879e0b18006dfa81b734fc6e2980002b14c58f96845cb7125bd44e097cdfaa781d1ba5f45c4c687bb3a2e7beb1b5f5bf18, 0x4e29faabf58000f29e3a7eaafd600044e08a0ae4936f899a2f76358893cdf2ded86a212dcaeebddb8eba2b43cf1d1400765ecdda9bd35267f94251693e7fd14001f16f2f8460bee86029d502b04688390cd8fe7e001c472d, 0x4e23c1e4f9087900a193b0180300006b76ad961c435fde4dc36c399db66b0afc30862edfad557ab09f8dc790794fd603d58000edf5bb56cb0d7dc46f26e1b61cca80db755cd675a0010cddbc51358f23ac0f0864f0ddf1cd, 0xd9db29c276bee1db9e4800c95adc60635cf6dfb2c38870fbc9b86d8733995a8b52cf03000064ad6f0cdab6586bee2379370db0e65ace65096d473c451180300006b76ad961c435fde4dc36c399ccad49e40c0180002ac3c7, 0x3e2303256b72bf0c0be635cf7a161e35268b9db6740671ba35b3b4edd7bb5cd632d16194780280ceff1f1c027865ed3d92344834df423e47c0033c3416a3b2b67676703d97b365cccdda9c238a793b83793926c1b7e1e000, 0xcc000f8a3ed6ed5b2c35f181928af97c0ccd45a343cf1151b6633fd9da35c3367de4dc36c395dd7bb7190651e00a1f1c02786ef8bd923448fa15e51a0cc001a966eca8d461e000ced99603358c6c199c6ecad9ccfc33000, 0x760ef8bda7b24647d17a241a6fa222abc3ef66294acc1ad12eac0003e2eedf84464acf85e2bee7cc280071f64a08f9d91171ac47e51bba000ecd1f23e000efddd23e000e49b5648180003256b747cd5833678cccd45cce65, 0xd881980037acf60ac229636b1d1746ea089d96da884b6879e1a933fca1b2dbcf02c75cfc4df580cd5636d866000d49f10c0775563ac537ab0000f8b7e68c57e184312f9a834f34f725d6432f051e00a033c077f8f8e013c3, 0xa52a1181dcd4940032e6d8f10cff196ca000e2379b86e6bb2f6b381c64001bd67b056114b1b5889c199bc370de3c9f7bed06bed4425b43c85a95a94a2ca1cfc330006f59ec158452c6d63a2ea00cce2396ef3dcee49c346c, 0x36c89263d982829280016436c6d80018136c6d8001f12bf0c218c1079c5f219b9d1e019e03bfc7c700a193c3760ef93d94980848c7a9171b28908f9cd45e34d29c0e7d018e22bb45787dd840c2b30e99250c380072c6b434, 0x6f59ec158452c7d1746ea089cde1b86e1de3c9f7bb5f6a212da1e9ec85a95a933fca1b2f9fa4adbe000f8b9d2bf0ce0817c860f392506580af612a4323ec3d21cf59148fca2d84c01ee99d909f1b6af9661802c07c9eaba8, 0x1dc57c92161806959e14173f0eb00717e3e8f81dc85050a35e140f281202e1f3f62f5e8fd64474768f351963000deb3d84505658fa2ea00cda2db734fc6e1980037acf60ac22963e8ba375044e0cdb29b86dfdeed3c33000, 0x1ad61a9896315631add23d000959e2be17dc29ddd82e82b09d28c3e82e98a2380e77afc0fb43d2a0ec8558a9156000550abcec2ac000ee2be9589216180705cfc17e784eb0071f47c0359d014e76cee5ec80a47a58cb1800, 0x29ef61f90f17d43c2039de3ef00a25d4a242358ea8c6a3684c000ee7d4fa8001f179caf112598dbe000f8b796f5941ddbf04ad055f08c17dceace63cb78c038fb4274a10c053bf246b0a971bb23a04411a202422a4959ad3, 0x612b916c3d84a90446ddba89ec9c5e6111ccab4000bc4ce6ec56522178002083ce2be5f220c3b550ab76fa2f843011f93fc05a53c6d8f0036ea432ca904f15809854675829540002bf0c218c1079d1061da13431b7d66459, 0x1b23c0408707f8f0ddf40439b0391d9539514880015f8610c6083ce2f81946c8f00ce206038707f9009d83be2930107aa5376830895cb4256000b24b49680022200d2bc57e184318210ce78e7b8650347a4558723c231bf2, 0x760860a4a141e24876f9f73bcb2ea544b3aa3186b51b430000f8b7acf6115a96676ad96f2544e6f3aa9c370d6e991daff8867f94015cf1d170ce0843b889105e43b78a3d555e224426aa15692ba4563509800820f38af865, 0x5042344b2614eb3804680073c634c68003e20ac22e8b6f59ef25352cced5b2dc4e6f3aa9c370d6e991d1e95f8610c626213ddb10512410876af1e7444867d57c445176ef21afb3fca13c55686525748878407b1aff1f1c02, 0xeaa03776c312bc86046c3281a3d03f8f08c6fc984ae45b09520881ba956eba78cb3762b0ed48212c000afc30863041e717c8890ee19cf10ca3647806780e204318707f9009d81498083d529bb4184e9a5a25231b0d237557, 0x69884e26733ddae55540006a2d4b3c34c42631226218001a832234c4260003302b08a29b636cc6f59ef45c4e9e392b2de446f2d4bc4753d5594333f6667ee19ab76ad1bc3626374c8fac91e95f867111e43b78a284cbe430, 0x8b8cd1923105878184b0000561145344e6f59ec336ccd8c259a884becbd9bb5218ca19215475367ed5b46c4955b289ddc4682af5df08c17dceac53ab07e4b4d2c29586b1719a324620b0f03066001d336b66e6beab400678, 0xeafa3556b81d94b2c00370550ab40068d715bcb7839cde3c9dba67d6cad8352aa800113825f65ecc115a882b14cdeb666c6ed486328648c6aaa3a9b3f6ada3624aad944eee234157aef8460bee75629d583f25a69614ac35, 0xcc0022200d2bc57e184312f90ce78c3281a3d078463612b916c25482352add74f196ba45e0ac4cb5307b9909ce2f00039e320640003676a1b86c6800710dfb6ad220001981584514da2e2737a6a2259a1e786a59231af45, 0x2d20032a6726e82f0003876c3b54468003e20ac228a6d17139bd0665973c72565b8a1911bcb52f1190f28667eccd62916ccd8dd4fb533f6adb3b46ed5899635afb74c8fac91ec33889105e43b78a3d55120bc11bbaf76f46, 0xada5a40039e3546a8001643526a4001813526a40015f8610c6083ce2f91073eb79ca190c328d91e019e038810c61c1fe3e3804ec1df27b293010788f522034d7ca538e4ed0613a6969000b49963eab8c6b6269dac306361a, 0x47a001a9667f10cff66b7e8a190dac6d56f42345e647db79f5bce509e31391e95f867042223c876f1461875501b0c4af1698647da068f48723c231bb2612b916c2548227caa55ba74dd3c34ae64c34a2df557352bc0c69aa, 0x8ab15a1c8f08c6145d93f2612b916c3d84a9044f90dba956ea27ba6e9e1a59bae64c234e94629b7d55cd49685e06aab6b0c0007c5f08c17dd0c053aa041c8f5658007760ba183f03ec039dec01468f85f70a76a2a4901586, 0x2d3a7b402cb2bf0ce0844476f144be430eaaf3a18b0c0ca3647806780e204383fc804ec0a4c042463d529bb4184e9a5a0c3800fd46b1b8328f54b4800888034af15f8610c7227888a30cde44106a599f21cf18647da068f4, 0xaa1d7f36dcfae44b00008a0adbd44e14c19b4be7d6f25a5a884b12d943b2f666a486036eeced4fc5bdf70e441980002b0cd9f5bce8cd2e1145368b89cdea286446a5e219fe43ca199f66492d83b35ac37edb62376a8bc, 0x438bddd92512208392c43587d47d970c748a918000ad1be86122800bd76d0b4a180003b8afa5624858601c173f05f9e13ac01c7d1f00d6740539db3b90a0a146bc281e502405c3e7ec5e9ec80af47eb223a4648891766169, 0x64ec4cc00d3c48ed98ca86baec640061adb1b2b7736b727adb7b800722da75a6ca000c335eb746d7b9f0d0006d2dcb72b0c0007c5bce82cfceedf84464ad055ebbe1182fb9d59cc796fe5e300e3ed09d2843014ea81f9235, 0xcf01c4587d7f9009d81498083d47f1104a7259da1021fe30a34cee74c238c6c0097a358d4cf211c000b24bd97a000afc308638e3c4433791041bcb526a39434143281a3d22ac568723c2318517e4bb9713d84a836e27ba6, 0x5f8de75eea06d7a79a9351ca19f99fecd48c23b83e1adcfae447000d0d8e3c47655f8de75eea06d7a79a9351ca19f99fecd48d1100695e2bf0c218c1079c5f228c33d05919aa6f77159673737e6bbb54da2836321946c8f0, 0x8723c1f92ee814f606dc5b64ecb5592bebdb660f108e001041e715f2f910432f051e022dfe40277c5248821b44b6624281d12c00343379d058e3c42fc6a3919aa6bdd40daf3f33fd9a258476dcdb6df847000d0d8e3c4765, 0x8a0ac3367ed0d8e1bcf880aecff5ef01d40dac4765b8a0dd3730660007c422866c71e233f33fe020af43379d7ba81b5e9edddb317e7650aed49a8e5011dcc765a462bf0ce0843b8830c1e72ca45d0c44b43281a3d22ac56, 0x73c554aa8002bf0c2084336cd0c8fb40d87224478082764fc92a1f21b6e9834980a512f0d4cbc000de75ee5b8a0ea9ba35c79fc474664be1c919a966763200374e3248c002166cc11d92f894b86a76dc4b000f11c0447000, 0xd97a9b73f3d6cdae6234157aef8460bab398fb8e53f28c00392c2e55f2c7197625d7200022f880cd0b36615f86704222441326f222897c79c99e5e065e0a3c045bfc804ef8a4c0422086d12c0e90a0768723f2ab5575c800, 0xca1ae746049d9ba2e5c3d4deec640037908a0ac336cc858c65a8e516a59435eeb9710dce29ef2f17ae40037908a0ac336cc858c65a8e51d7314fc5ef1de4e775c8006f211415866d990b18cb51ca2d4b286bd75fbe5ae452, 0x6f4c65bcc53d73c4a5c67b12c00334352f1190dd76b9000d47283520db14c0067dc6fa15a1b51e259d33c7296320003342cd98114158966339f71beb8970d4f65ef6df2d7229896000de75e866859b302282b632d4728b52, 0xd3fc440037a12c1982282be22d4794c1b632de7a2e50092d4b45e786ccd0b3db190001982282be52d99ace8bd6e125bcf45e52001a8b43cf1941a9745001a933dcb8e52001bd4f1d73c4a5c67be2200033045057b3216096, 0xcc11415b66e24d6745f679e3e2b6e0496ded3df8b516f601767370cdfba5c3319000c644b06608a0ae0deb9e22d9ba468bd9c12794f8875dae400722cb8d8b786f270dca4000456a2c65bd02bd0b8d5a9678c43b19b734d, 0xf0ed45bde9969b945c7b68d8bc45b16d7dc8e1b4c800cdfba5c3711000c644b06608a0af52353ed5d9bc3f88cc2d4728e746f38873ee85687b19a7b6cd3fae4000960cc0af5cb19d49c45a9e61ed5d998c800d72c6627096, 0x560004b045d3306d8ce4bf11d99f8eb86f3ad35eb3fd56d483302b6a38cf286b9d16d99ea73ddb1cdb636f9d7200325b52d70de5a8e50092d3db670eddbdc35c80063225833045057ae5b37126b3a2fb2cf1f15b7024b4f, 0x370629ea866000b2e2200d2bd041e715f8605f220bf27f89f4a78db1e01162c3a967a3d52a73a04eb61711c9b74ed92ea5e868198001f13e61140002b08a1984b319d3392e0deb8f10cfdbcebdd7396e283aa6e9c39e7e8c, 0x3e2eedf84464ad055f08c17dceace60a33ec26213c3046b0f4e82577fc6d4d74c512c001b36439e2b2cafc33821110c997c860f3933c310cc5260240581a3c033c070e8366013b00fa48c7aa53768309d34b4187001fa8d6, 0xd53ca740866d16db9a6e9fe1c0031bb799e20ac24e8b6cd90f4b352c97c88d7b7adc3a07b8066cf0d0b663f1ecd9b34ceb900191b34b98755a64000962bf0421dc4179cb41629f3633665d50003e28c58c8003e28a4f9800, 0xe44d4b21b66d16d41b76e9e980035ce376f33c415b77e1dd9ba635ce44d4b21baed7bad1ba398de6eab870006eede415bafde2e23666a97e2df5c3770c8db876f349e980031bb77d72de415f87f1192f9137a75fbc74cb88, 0xe1c00015eb9e1dd337975ade2e74d7b75dacd4b2437fc8707f5c800e1dd33796b9c6e0afad6436a592f2e7336f513b3db870d5b3b63b7de31b75c9393d3fd680002b6ccd89afe8bcb9a51a836ee4adffad000e1d8de78b5c, 0xcb592739b7873b8e379734e680031be6ce1d90f796b96f33c415f5a73b969cc6b4dbadea27718cf719dbf68bd99ca3ad800057cb1b768be99bde27467eb4001a434edd9badc9b91dbbd30006f26ccd8b45e5c6ddba771348, 0xeb9af77bb6b69db1b45342eb400345e76056dea2767bd02d0b63393697b75cc391cb5d6daef5c001badb3ee5dc8dc1cee6beb60035ce376f20af366f2e1dd6f25e5ce67cd1bd44e7319ef59edd0d51c763b93725a7f87000, 0xcf6dfbad6c6726e4b4feb9000db9ca69feb400015b6683fa2dbf84983e0035ce376f33c415f0e6b9c8bad366d16125b76e96dee6f5a6eddd0e61beb48cb5aaf3bb7568baab87000e1dc8a78b5cd738ddbce43e59d69b7676, 0x6a5d7400391137885b5e47eb80022702be57a31c9b91137cac0002b731a2dbd67bc6ba91bfb7dd99b1b6762168bcaf3c462597cac0037acf60af6ef186fdb19c9b92d3fc380002bc6ede75cf0e6ef969cc6b4dbbc61bd41f, 0x730cff32f88cbc003b565eecfd9b2f0006f2125b770a6fba7f55b6c68b8d7a1000056deb1af0e6ddd0b4fb4de57969cc394e31c38003776f1ba7958006f2deb40e3589dae415f0e731cafae68cebb885a1ec6e1c00332e66, 0xd8dbb1a4788cecd0f4b342ceb188afc10877105e729358bcf8f9d89e1c00015f0ec96de75a742d16e635eeb9d19a7dbeeabeb8d49a765a6eed9374f5c001a3345ea4c6af539eec6686dfe09e5ee4bc07ae000cbcdef6ee66, 0x768309d3273186fd4dc19e7ab0006b2720005925da73001cfe2200d2bd041e715f8605f220bf27f89f4a78db1e01162c3a967a3d52a73a04ebb1711c9b82ed9392738689c8006b9056de78764bd7bad1cc742eb8e45b5eee, 0xc61f47f0d3951426390551d55f3af000ecbd9b55ea667fdab25b7beb80025db6a699bae09b48e84003636ec686d2209cbb001cfcafc33821110c997c860f3933c314e45260240581a3c033c07116366013b00fa48c7aa53, 0x5c40303488973f7043b1be992e7c0044401a578afc30863041e717c882debaf3f27f89f4a78db1e01162c40e752c4c32a54e74351772e2af9159d95c11d46f858457ebc0022200d2bc57e1817c80b034780671b3009d827b, 0xebe001e728a521663af000057104f9c10876b15e715f730e4da66657239f5bee88d16deb25f5e514a41cfc0484289517d9873e000afc30863041e717c88311219bf27f89f4a78db0263c022c0e75316c7aca80ca9506a2ee, 0x8b3048a7bd87e43c5f50f080e22ca4c0d3aa7de0144b03a36782d499663583e9d9a4133c81217a567f00015f8610c6083ce2f91061dacc8b3048a7bd8548fc8788f080f034eac02896366a48f53eabb431c28be69496ec24, 0x7c50775e0007c51a4cf0007c51ab9f0007c51f217001c3b4282b727ae5a66586e79f5c46f2731995c8b6add7c51bee88d16deb25ea42bf0ce0843b889104c9bc88a25f2183ce58a03533c312bce7d001fcebdd7ecc2be, 0xadc8f0ecfadf744398d17a15bd64bd49ae75eeabe85bb9c9b4ccb104f32e5e6e7d7366388de47f1f83e1182eace63ee7f23c1281ca860fc90bb9f14ea80918fe01cf2e67f5e5a6a55d921c8b835ac7d2e55440a9b1fc, 0xc13824001f1776fc2232567c2f15f745f134038fb25047cec88e0fd1ad23e478007662684d0006e2dd769f42001c3b3e82b3f9b75bfb93d8c7f00068be1da15bd64bcfba9015b7d723a21396bdd567f1a2f14d15bb9a71fc, 0xc43c4331e0991e194e515f8671122099334c3c21897c4ee99f9f3fc7c7009d83be80e474788fd4547dd7cd18a9c35970c6b5c20024795f8610c6083ce2f90ce194558ad034fb0f48723c1f90d87cef606da938b6ccd88ac6, 0x976dcdc4725de5e2cfe000e1d9f415ae16fae60fe69fd17a15bd64bd48dab5eeb64e4dfdc9710d99b39a2b3fcb3e21bae5a4e4000fe69fd17c3b42b7ac979f7526b9057ad36ea726ffb336336a725ab7a133ff119db7d65a, 0xc97c8b2e1afe52d8b93eced99d23bf41b4e40035c82be1d9f742b7ac967f38536cd3fc81cd34f72d969baee46e3ad1bea72726d33329fc001b0f775246909c80070ed0adeb25e7dd720acfe2e17309cb633436ffadbaee58, 0x4088c9299e35eb45dda46b2283fc8d0d6a533dc9ff5f001ba37939b6b9ba7ae00069ee4da6665e1c001b368b686dff6eb986fb9965db4fdf4001b368bccb961a82e1711c97c5b62de52ec006ccd9d979708003f8d9b45849, 0x687b399ff88cb5c3bc535feb8e71f5b4bddbd7e3174aebe001a5b7d687b39a2b9867fe232d78a6cc57e19c10889104c986834c5f21827779c035339f32463d4914312bcec86d9f21fafc878c39809015851f75cb08433d4e, 0x3f8d9b45849d720adcc37de1d2edbfc1fd99b3b4a33ff119db3065aebfd81b1375de7921b8b45d552ec0078aeb8e7379ef0f17d8000366d16e638737ddb72eda1eccd9da519ff88cb5d7f6b78b6c5bcb7839c976001cc37d, 0x864f0dd83be4f6526020f52388c490a2a1a694e22bb43ee30a953a61ad003b1000ebf041e74330cb015ec4558ad0e5f945b1b6b1968b33675857b08003e2eedf82567c2f15f709a01c7d852a5047cec88e0d6243297af800, 0x1eb0c5d90db3e4fc878c39809015852e55b6364338634a6ed0613a618694adcc344bfdbc006ced88d17b68006e3d8379b62ed8001a8b52cc7d900035feb9b4fb17630007c7af95f8205f2183ce863d847806780eff1f1c02, 0x6fee4e0feccd29d8fb64bb001db35a6b36f5db000368ec9b75c9b7ff15db3386f16b9b53b7e63c90d0647bfa6d9b3a19c44327ba7769a64eea05339b0abbdb00078a6ccd2fb6b41e9457e19c108771103417c860f3933923, 0x93ae415eced8edf5a0b50dbb07f31f4a2bf0ce0843b8881a0be43079c99c918f5862ec86d9f27e43c61cc0480ac2972adb1b219c31a53768309d30c34a56e61a25f83e001b7f48d8fd8c001fc6cda2c24eb9057e2a5dedd, 0x1fe468611f55db3deb6197228001cf19732e001cc7888c59d7a574a000e6f9076c88d055ebbe1182eadf71ca7e4b4d2c2cd86b1718e32c66ca7d5d60e59a00219c44326698d82814ee99eaef6c0007f1b36944e52efc568b, 0x11100695e2bf0c218c413e7e2a19a67820f393b97c34c64e1db3ff10e633065a092df73b36668a1a3551231eadb1babb21b7c83b06e83e43f5f90f16ee48a1cc0480ac2972c210cf539022324a6bd632d177691af26114, 0xd5eb3539000f15d83ae36083e001a834ff11b259fa72000d89afed63f800015eb93f8d9b458494e5beb66114228001394bbf147f1b368bd720af4a76383ecffc42cdddcda1cd6b4d7bd28afc10877104f9914cebcfa32914, 0x86704222441326698346e42f90c13b80d4ce48c7a9207390c4af3b21b79b0829f27e43c5ae439809014289f75ca3661086782d5385121045e78e900e622b6b2538600c0000774a794e003c5272ccb96a0fb6e734d33b1eee, 0x75ccff57860000db9b378accb968306af6f59522195f8670421dc440d05f2183ce4ce48c7ac3176436cf93f21e30e602405614b956d8d90ce18d29bb4184e9861a52b730d12f860000e69b378a67eb373beee68b10da595f, 0x7f8f8e013b077c3c4912323eeb96a49d55af1ac6b0c6a3710c003526a19bb72b4983e001cc78acb4ea9a9350de19b9ae349dca9c800366d17e288a02bd99a51abedd730d54f6b7d3f89c83075c83ed836a860000db830788, 0x6b907f32c43685b235736c94e001b368bf15d71bbf60738faf3be5475cdb357ec888711a0abd77c2305d59cc7dc729f946001c96172af9638cbb12c43000e71f5e77f1457e19c4488264e2897c86097133cbc86219478407, 0x7b202a232851af0a2118531ea3bd1a7031e45321fe55b58001b16d670fab9bd373d6d2ec006dd056d9b459146aa7b5be860f1529db16d670fb376436c737abb64ee96f2dd3a46bd94e00015b986cda2fc575c4e4e71bbef0, 0xa52480006fa182138668657603c3a50003950c0afa5678aef5e33cb3e8335e6efa000d9a234157aef8460bab398fb8e54307e5180075ac4b0b956db1cc33ae4000ee2be4912b4173f0f76018502c2f09d600e2fc7d1f03b9, 0xc67e16313482bf0421dc418cbc38001f3cebcfa32c65000e69b7366f15b375737a6d9abd9facdf11bbb87677d7257e19c4488264cd30682f90c13ba672463d49043176436df90f1808c28fbae5843539179e35eb1ac6b74a, 0xd5f96b5a345e85922538000c0d9b45914057b75cc3553dadf653b6e7352ec90272ec7995a1654699bbb7539be1db91390006a4d3f2a763000e69b71ed6fade9b66afe41b91a2f0e69f9c93939c4e4001cc665cb4e71b8e72, 0x3aab5e358d618d463b1800f14d233bc8fc1257e19c4488264cd80653945f140a67e7c3c218bfc7c7009d83be80e3c48e8fd4547dd72d18a9e35980c6be7c003646ae6d9c380037f6aedb9cd3967264837769a6fcdbda8355, 0xcc7967243626f4db1baed4d5fc832d73edd2feb3bf6388d055ebbe1182eace63ee394fca3000e4b0b957cb1c65d8979f0006fde28afc33889104c9c512f90c12e2679790c432c071e0ff1f1c02760ef87891d4547dd72d49, 0x7c2305d5bee860fc853ccfedea55692d20007c5692d2000b49bca19561621690003e280bb7800730eabb18004e4181b368b056dfc8a4a7e1cdf9abe41685cfb2ce48730dd72d73e000d988a02b4e4d5f20e8b0c129dbfb7e, 0xf15c39bf73e6a4d43c4659c91b25d736270edd779ee9ec7d9331eb45a457e19c10877110c9bc88a25f2183ce4cf2f2188651b301c780670c61c1fe3e3804ec2541498083c47a8375f294dda0c274c30d295c28689eae1000, 0x2bf0ca068f03ecfca00bd87640b41645a3e5173d4ba85a0b1918a29b33e180033ff11c332d6e96efdd00037ed9bb21cdb92d93bb99fb49e1996b74b77ee4001bceb46dfc6364b7ee91b379f000056451b368b0c09ca53b7f, 0xf1e000f8c19776fc22325682af8460bee756730519f613509e1823587a7412bbfe36a6ba62f8600057e184312f9e18328d91e00a0338637f8f8e013c377c5ed3d92345434df478c88a8c4fbc19832001cc2d058b667c6000, 0x8c457e0843b88319632800ddbbb1b5443001e29a865a6eedd7ae272001e288a02b6cda2c302726aedfe53dc26f3cf9cc355c67dcbc7b9b6a1b2320e5a68510f243750c0001cc37fd93dd366b45cb3921b13876ebba779f86, 0x70f06b79ed8738e95ddbf088c95a0abe1182f15f73ab8be7da13c3046b0f52b9d07fc62c79f86000d8dad786ee4001bbb75dd3bcbc5dc2001bbb4db6a94e001bcb7ad7ae6139443691e232d3776ebba232b4e4e4001cc677, 0xd038cdbd6bd4e4dbb6536bd3729f7634e69119539000f11196328006f21808a02b6aba05bd6bdcf2df719b98f149cb64ca7ee9b3366b45b85969a4e8b7a9ba7a0f724e400379ed66fd967b9667f1fdc8007866a3e3c001f1, 0xf2000015dc2723e431ae7b69cd1776c4c691abdbed24d9d7080002b6f5e3fc46768cad3b45345685abf6737df20001a4701ddacfdcdeaf887adb56b7ff1e00015e88d36df5a76358cadeb80eaf67f70800114056d5430379, 0x6aadf5bff253dbe4345f940000af886cd6fbc4000352cb4d178568b6c6d9374f9300045015b550c1b25be9edd9da4b45f906ffc97c90002280adaa860c6b9eda2ec96fa7b76768bf20dff92f91001493b2bfb6b8e1dc46f2, 0x33c001cf143286000afc30863041e717c882d8f2d35129301202c0d8423c03388b80e365194027601c2cc9231ea41d68a53896ed0fa8d61850a25b0c3340fd67e19e33c000b24b696c003c5c716c9bcb78763f2a0008a02b, 0x5a213aa4dbcb32fcd7026f287530a1800730d8f2d3516abe296915f8670421dc4488264de44512f90c1e72c501a99cf9c312bc679f93fc4fa53c7804581cea62d8654a9d3d762d80185896884ea936f2ccbf35c09bca1d4c, 0x81afb210c0e1e019c45c071b23c5194027609ec385991eb2a14f2d155494c2cc4b768bb4614b62d84c6bf5ea3b250c0044401a578afc30863041e717c8830cf2d3517e4ff13e94f1e0116073a98b61952a74f5b0bb806162, 0xa0a146bc281e5025fb17a7b2029eeab354ea935eeec54ca98003b309a134000ee24858601a5678505cfc3ac7ee03977aedd7aa78003986c7969a8f8a2bf0ce0843b889104c9bc88a25f2183ce58a99cf9c3128652602405, 0x242359532aa47f4dae38fa2d22d69d8b50003b8afa5624858601c173f05f9e13ac01c7d1f00d6740539db423772f64050530a0a1405c3ef47eb2238b51682cf660b50003b8af9242c300d2b3c282e7e1d600e2fc7d1f03b9, 0x199720b5728600232b3fd51b09bd398f2bba5b1f72cb5d8dc3b51de1965bf6b633c50df844682af8460bab398fb9fca9e1e109d281ca860fc93ec6042ee7d311d024641c073cb99fdbd69aa352a1357cc47764872c445c, 0x5926daa60016270519e61c347188d10007c4ff19e000dd5b436c7e1119f08c1756731f73f953c3c1281ca7e49f63021773e29d64923244039e5ad309b7597cbb23e9172178d6523024cf2b95597f826800a8f4d87d19e, 0x4048d4fa2020022200d2bc57e18431820f38be43b866d272d375739bc1bd368d7adb1f93fc4fa0b4a78db1e01462c40e75316d9e8f56781952a73a04e351812d1392138448d37bced9430d1020a35536164e0c3aeb8d1, 0xcb3d73b037e738faf6def04aa134afc338210ee224413265f21825c79cb14069f38625786894980901606bec81c3c033c07804ec0918f524494dda0c274c30e003f51ac6e1ea9b1202e855515d4e14148504d0003baa1a70, 0xd93e4c68800730e474db4eddce4da5f5d16a00139114056d55cc060b84135c8e9bddce4c5ae35697d74268006f529f5b0b50001808a02b6aa9cae1398f15e45bd792f271959fecce21e53616a816ba2db669b693968a1b75]
private def c_0_4 : List Nat := [0xd8db26e9da8d39b8eedd691308500005795f233716d1a2db2b5ac7f969a91010001808a02b730d553904dc7f8cda965a6e22d468b68d16d8db26e9de6d3b456eddd0d1626387d5fb39be84d0000adaab98d11a6dbeb4e, 0x1ba792b886ffbcf5c37254e0036669167ee1b64a72001e2f70f707e3b31bfecd8e2dfb2ca55001a2f6eed4f16fef70f70de0fc7663876ffb34d88006e2d936a1220004501584ddbad5c30352cb442b45943d29c29a110a, 0x3713a463549a960d15600073c564ac8003e31100695e2bf0c218c3b820b41e74338647da068f48ab15a1c8f08c6145d93f25b0f612a4113e436ea4c5b89ee9ba7ba8666b81630d35b88c717d992ee4f2b3977000e78bb977, 0x1ac4fccf1a0a313e87d19e0007c7c435a6c6d99b2e3ff1457e19c103270ee224517905f2183ce5a099e189770ca3647806780e1c1fe402786ec1df4a82930107a9074628aa07253b32ed0aca4858c30a5544b74c35861bf5, 0x5a11100695e2bf0c218f8a86699de717cf11145e41936d0de76eb5754edfb64edacb2cfdc3ec2dcdbc556177c681946cb6a1e019c45c070e0ff1f1c02760ef8a4c041e23d48391c455038fba53b32ed1632c018512ecdcb6, 0xe14da1bf6b4d66de88080009a1808a02b202d6b45b68d03ad1bd1010004503004d2020af6eb57f1442b1ab7ad68de5b468b24596bc4766f1e6c52aee94e4a9ccf6c9d9acfc80800c6adeb5a122cb4d4569441dd2c660843b, 0x558e1f78901000404268602280accf3656b5a6c8536cc6a6800070a057b75abe946fedf8cf6b46f3abda2e35cc7965b6387715a6fc6f8f6a19db3b8da33c0038537a6df8d764b4533c0008a02b09bb75ab860202d9745e94, 0xd69b28916afcb4d4bc476667ed212aecd214488006eedcee45c3eddcb2df8850002280ac26edd6ae183c5101341a2db2b5ad37a68850c07258d731e59d018d33d6da6f5d09bcb7fcb5abfc4351ecde3d9fad236295774ecd, 0x4501586009bb75ab901727a25bf922e14db9cd3966fdbb9b7b50d69abf2d345e858d4268002280ac26edd6ae405c9e890c1a2c9137a89d19f1ae7bf119d9a11220004501584ddbad5c80b93d16d974d35add9a25bff8a, 0xe45bc725b7acb81833db87685bc379666ec4df830000de2d8b786f2e4ed7bb1b60d43b7430762d5cdf83000009a6bf916f1c96deb2e1140578d5b3362de1bcb3535eec6d83b29edcc9b774a729e3395030101001cf9b7060, 0x56133fb7901525620910003e28648080009a6bf916f1cb8450159010c0489b3362d29bc9b00600000ac8a04d20218325b7a35fccf2e67b245a51abc98dbb99b63b55697a074db68244001b2b5ad03969b434dd36488001af, 0x79d282189a07f900a193b0810526024052463d43387480e94dda0c274d2d861c007ea358dc18a7aa488001222bf0c220b516f23c2318654a81147a45574d0a1762d8300cf6de3b64ba97a1a1a0000d45bcbe1182fba180a7, 0x6ccd6bc4f70d038d73de5a2459e332342d99b19f8f663419a748f633621340065cc961ab36351cf1991a637dd926c4001afe45bc725f33cb8d5db0498dbb99b366ce6fad33649a0000de62735124457e19c10888edcbe430, 0x6aed6b4a6416841800067b056df8d03576b5a50d0000cf60af42914eb46800037ed8ce4dc969f228001bd67bc6b139a9722cb9ccf4686a715bc3b1e646a248b226814101800002b22813725f22e666bdbd44e0c1a2ca5b65, 0xc709573763f6aad757e25e0011973aa5500013625659cfdb775a37e6e3b336a6f07086c400635cf7128d000009a0adbd635cf6180d7b45f03a362634edd7bb376b91727b74300006f59ef1a84d0561832d398dba6838c685, 0xcfda831be96deedf5c26cb678001bbb63d0cc380004d0c0681ba82b8946c5cc25e4e4d45692fc001188afc10877105e729358aae4f9d895a4000f8a035720031c02b4ab9f99ff01340dd721e726aad8f4169cd16da139000, 0xc719f815a72678979a7462d41a1b4b6f76fae1365a5e001a29a73526aba945abebdd22fdc2462000d69abe657d6001cc3515a4cf00004d0c0681baafce15a2d876f2d158e33f02b4e4d399e35516ba4b74b7d709b3539000, 0x731969a91a06aba971fb57679adb6a9b76e79c9390004bc13430638057b775a379d0cd5f52b65d16da0cf39672796b4f35033c0003004d056bf38568b4bdb775a379d0cd95abea54bc00026860340dd57e70ad16c3b7968a, 0x1e0940e54307e485dcf92320e3f8073cb42240569a9576547e2e0d621ab3a9b272001b776b6e936e978006a0d0ce45bceeed7adaccf00009a0ac3067ec706812f19e73196bc433fe029cb50686722de7776bde7a18000638, 0xd40d574169c6d119400638cfcd1e31000888034af15f8610c6083ce2f90cc5e3e305a53c6d8f08b1039d4c5b67a3d589865e7409c0616239213a2b3f376ca1aeb8616472aee981348181d7e000c70d49f83e1182eace63ee, 0x89b116390c2e427ddd3400186359fa9b87ab3c8769029b6d54ca07dd0d1cc8721b0ab44ad1a0b7fe000afc300cef3b376a5d058fc40cdb421a190db7956365a6d8008fc156d1a16a24392ced9e62936c00462cf9a2da7b50, 0x29895a0bbc58c118569c5c672b3af4c42000eccbd17a000efc7717a2f4001a9351cdd195cc7652bf109ff9f2369144be43079cfb0918fe8623d5f93e880903602ac583903e10c0e1b27343386380e57a0a27b4a707469bb4, 0x7dc038fb09882f09e1846084a29c5ebbd87a9452bc617fd0bd163cb802f18a81ae848b4d4a97a2987386b0fe59cc419cbb5afb4d8a22303ddb5662c4210c43419cc991a4c90e4c210c001ebbbb7c2941f73f03ecec85ec2f, 0x1a578afc308630cd41c1079c5f0da638f11145e443b6f3d95a96bc5f8fc878c0480b03428c0e102366013b081041c434963aa422a649d3e0086cc9e7536ffc003526a39bb6eb98db7ad9ffbbb7e11192b4157aef8460bc5, 0x4a81147a4558ad0e5d34285d8b922798063ac4c69bb6c48a1991dd721e000afc30863041e717cc71e2228b527f900a193b0810526024051ea41c7f06710301d29c9676843c868c29e4e98dc0c37ea43c0065ad6db5539444, 0x5a971f13a754eccad945d44e40034e6e97229780002b7319683004dcfd8e1a978867fc04cf355d4ba0b4e3576d0e475b6d5d17b052f1b76bfbcb392722bf0ce0843b889105e41b4860b15419f3862ffc878f08c614432bd8, 0x1e248c7a8fe95219e039f74a6155da0c274c30e003f51ac6e1eaced1ca434655b19e4754a251b4ea000f89442880022200d2bc57e1843188304219b791e118c288657b0952088451e91561cf4f850bb17244f63ac4ea50d3, 0x1cf2c80ad352b0d623c3e76473a2e32462035abdd313742c8868cab634d81982549b375268001622c8586bb164003c433f6a4d473737aca1138afc33821111dbbc88a25f2183ce9410c5393fc7c700a193b081052602405, 0x24641c7f00e7970a439a115a6a5623c3e76473a3f0d63754c45910c9b5244428b2001d5f23eb76ae9d4003526a39b9bd650f111393abf088d055ebbe1182eace63ee7f23c213a503950c1f946042ee7c53ab04c4944918fe, 0x7c700a193b077d020a4c0480a3c47a8fe4092a433c073ee94c2abb4184e9861c007ea358dc4ed1ca432cfd1b42c2c8001f142c858003526a39bb283f088d055f08c1756731f73f91e109d281ca860fc90bb9f14eac131251, 0x184e9939c0032c6446b4ed9e4430c880021f139bd02b7319683004d6aba95abba7daad81afef2e44dc1a9788ce4d472866e6f2979b788ed16cff49b7d49a9d45915f8670422244176ef222897c860f3806ca04e50c4af3fc, 0x1b2821895e3223c2318510caf612a41108a3c4270f40ff16dd374f5d8b90b154ab82fcc629d23762b11e47ea0e04cc8800888034af15f8610c6083ce2f8d47283796beff201432761020a4c0480a3d47f06710301d29bb4, 0x1a8372b9149a00030191de3bc9af9910000adcc65a21e134590a6d17139bd060e44dc1a9788c90d5b6ab5fce4d4728379cfadf4c8f3f4bda4c4733f322001a937a6a3941bcf88ecb138afc3382111220bb7791146183ce, 0x4e630e003f51ac6e0ca3d54d20039f95f8610c620b791e118c32a5408a3d22aba6850bb17218067b705db2694d10d13480016443e2737a056e632d06009a645d570d6bfbc391370f110f1bcb7449a2399fe976fae2354991, 0x6f5c89b8352f11923a9e506789c9bf276dab9c9d538849ba5c4733f5a8001bf08d4ec0035537dd2fb359fa72001139bcf3f2bf0ce0844476e5f2183ce9410c534bfc8050c9d8408293012029231ea19c40c074a6ed0613a6, 0xd91c61c910f0001802682b73196887b7a16429b45991d4a9a56a6f1dc3dc22669e646fff6645370f913c427216400350393d1b06f2f3f1427d9bc43ff000e63796f0754c8c0006021e2c815b98cb41345368b323a9534c4e, 0xc01376675367ed5b3f6486f4644006dd0c01341590f6a5e20c8ad46ffb33a9b3f6ad9fb2437a21e0034becd67eb500002b6afa97a9b656ffa2f66f8167e644006dd09a0af25f33cc8de9a8e446afa974f365727a51bfeae, 0x6ffb2387394e30644006dd09a0ac87991c9797399e6489da35a8e446ae8235290f00043f6e84d056d4bc41916fedfb2465970effdbd357cfda959fb8ae03b9fc6b933220036e84d057a5f4667d67ee4f8c6cae03bb9ff800, 0xdd2d78c88006f4ffc5910fcb5b743004d89ba81b7c4cd17bb5ac34ec911340002b72ce4f45ec66b0dff8c67d89a0005910fcb5b742682bc9797399e6489c647226a0694e4c4dbff001a362702b6aed6b52e9ed17a5104393, 0xd4a6c778365709a5366b7f21e0002682b165b7487e5a7fe6473f6b46f3a19abb5ad4ba2f4a64172cdff873456fd9232ce636d8e1dc544ddda2c8000daf1b9dda444d0002c887e5adba13415c4d6aed6b52e8b72cdbcc8ed4, 0x929372437d6e2d175544d001a2c8784d057a974a3556fe125ff800722e4c4d9b1000d55abea53220005906009a0af6e90f6f4de36a371739acdab6a56bba2db7e9edd2e4c87800dba2c82682bcfdad1bcb71d0db51abb9d, 0x1646bc26c65d41a322637f993bb376e7a69c302268001646bdbd0606ad921a902b6aede22710f09adf5bfeced98d17aa6aa096de71bcc9000de1b784949adf5ae9ed8ca000593786f443cd786009a0af45f816deffdabb56, 0x21e64626e866f3a08cf0b235fa3024b91d16d85aee59dc8d3a328000561348799189ba19bce82164ddccf1af0c0ffdb0b5d8cadff46049722e4f726ec69cd212abff001a27a9b93f119d92aee86971940002b21f138d8c4d, 0x699b3365ed6e5b9c9c3cc9001d7626c65001135a734bddd134006c4edad0a2680021e2c8d786009a0acc8c4dcfc67b433797fed5a32b7d6ffb319fa55894d3b556c4993b29ff8006eedd72cee869d324000607fed581584d, 0xd21a86ecdd7a2db5b6a6c2d761e4db0002c8d790f056e61ffb7d7231952af650c013664b48e02cff3f6ce6f136f944c9001a2f76361699967397379b6000591af21e0adcc3ff6fae4632a55d10d5426e8d33dbb99fb78, 0x5c391f32b889b6d2380b5088797b45cfccfda4d34b555c2003506e96aade1cee82ce4dc5a8e6e9b60008782b6faffdcc0b235e18026b91d10d5632a5599396170e47ccae226d99e6f4de27e6e56e332400745d559c9c3cfc, 0x6faffc591af09a95570d43d1ba819fb55d99b2f529ed687c964c68b73ac3b392e1000b84591af21e0ad2acc96faffdcc06009ad2380eed67ee6f3f6ced16de1a1b61e5b9caa18001646bc8782b4ab325bebff73018026e58, 0x8999fb5b44ad971977439c36fbc36b3845c20017084d61d324591af69dbb62644a05643dcc3ff6fb194303756c3aab45b688ca00170cc921e0adbe8b235e18026e8dd40d15aaecb3dba2db0b63de5ba5c230e0013248782b, 0xd0da2c2b85700043c5906009a0afc0e7ed16de9b0e72679943373718ca0002690f056b8746355d4affc591af6eee71b0363dadbbf45b78987c3b4138468ada361255d38d21870007fe43c591af09a0adbecc95c2c39a76ed, 0xd39bb9aab4b33c1262775bd16d75870005c22c8d784d61c15e61ecdd90d3b46ee9708e7779057001129a2e8d69d13376cc3000c38878b235e13415a558cacff80cdbdd2de1ce857ce59b99e057000e632d6496e3a09aab5d, 0xaee4570bff730137ae860cfda5e27355e5c1800010f05615dc8ae11646bc30345d9acfd8734edd713264ee46ead875768b6dc180002e121e2c82682b6e3a09aab5d093a2e648007fe0ac87b98eba2c8d7b520aee457084d, 0xc1b35c0e48cb2dd42b800c7156d9f860000dea27378c6b923283617039cb6684b6a3d502b800056134591af21eb842bb910c09558733fe03a71aa849d16679aeb78dca134000605c22c826f81d2f19745b6361c0008782b, 0xdb5a2ecd78ddcee59c9ed521e001ccb81cb5b37c3b7becbd9bb50b200013424e7dd16de42b8b26f59232839970396b66b51f0f9119f8570001373e849d1615dbce8cd7a181e7eccd9ae1dc0e59164001bcb770ae15c00057, 0xf0fd988780009a15c47381d9adec3076a6f1d9fb31e1f0e15c00648cb2dd4470000ae134158b2c91965bd6380c1b3366b8a21ee1c477826b566b45b6872da73c685700196b6a88e6afb9f52b93f1a23800682d7ad55b2b73, 0x7e5180072585cabe58e32ec4a15c0015f867112209933605f2182814ce7ce5e4310ca3c203bfc7c7009d83be1e23f88e2043eeb968c54f1acc0635bff001b9f74b9361c001bde5fed5d97b32e1000d65c0b3ed9ad4fb476a, 0xc91bb352b956afbb775b9121f951bcb6bd64b840034a6999888780009a0ac2b90fc919644737a5c3b32166cd6a7e11c3b8aeff97f6d6f3cb5d8d87701e019cf38b3cca2de73eb55c7ed99ffc4682af5df08c1756731f71ca, 0x3ececa12bfe87b118519b57ff1940025678af8528415776fc0fb3b284aff8073bd1830c12bc3d88db736d77f35c26262bff000fffb2b3ef0ed9bbf33e000d4fc176aecde1f303ff00015c2682bf039fb46e97d16dea26365, 0x817a2fbf34dd90dbb2aeae6f4b840004d5c2cf82becd0ae0002685767c15c0005709a0af6642c6a7e13c16f66fcd7324659cbfb69bd387de72f187701ce71bd9e057001b736d6db73906632cbc000959e2be14a1055ddbf0, 0xcc1959a935cce736f466c869ba2db33656c79edbd6556f3d075ef0f5c20002b84d5c2d4fc16cded5d9b30352cacd7339e45f080adc9cc9d16d9b3de966f4d95b1e55dcdd066d800734db84de559920036685709bd9fc576a, 0x1b23462e1d9a15c2682b6ccd6e05b65f139efb56db6f5d99abe60cacd49a8b5c8df8cf2ee3ecde311b8f63dd3db2234157aef8460bab7dc729f92d34b0a8e1ac5c670c69962ba59183a6d800d9a15c26ae16a7e0bb5766, 0xcacd7339e55cc2dff66b42ce394dba54300102dadedb6fdb736d393723bba6d80009a0af66ae19b750f45b666b702fc4e96ed5b6db2f666aee4f3069a6a2e472eae1001c29a7b66f0750c006cd0ae137644dbd17e0da6cdb, 0xddd7080004d057a2db335b817e276db93dd9b19a137e9b7b6a26589cc1969a46786799579a377b82001a1352a879e329f6a6a3d9b2ae566b99cf38b74b120037a6380db956a1f66dea025ae6736859c729b74a860031c6f4, 0x6df9cf72b60739b56e10000561342bae1b82126e136e735751a9f677490b3c577ed44fc5bdb4f00babdb836fce7b95af5d40000ac26dc1b84e59cd6db726d5f77751d28dbda158928775000396734d9a05b65db7a6dc9b9b, 0x67850da95896dfb27a46f66b970b72cbcb8400339e3d6b8e9f51dc2000b842b84d05770424b9a72d751acdc2db7b69c9b576aba6ae08000561342bae1b82126e13966dce69a9f677490b3c577ed46fc5bdb4f6ae01757b70, 0x693b333076aecd708005c1d180ac26f82db6d5d70857b843476d3816fdb274a39b6cba6c68800056137c16db6aed5468e9bd34d35a5e5a2879e1b23636799cc68800b83a301584df05b6dabae10aed99acea3d285f76d342, 0x2fa002e085709a345a9c0b859df9bdb4dd93bb5c78d1001707462e10ae13415f82db6d5c68dc26cda50beb4269250c688006d00ac26f82db6d5fa8dc26ab8cf40f75692db3306edecddab7aef6ee3dcee1000db7b6b2337e, 0x8830c1e72d06330c64343281a3d22ac568723c1f92ee814f606dc5b64eccd592c6bdd664f3486001041e715f2f9104328f0116ff2013b077c5248811c4368aa4359904121800352d93ba5c0cbccdfbcda8f41caade891681, 0x4b0a8e1ac5c65cc694eaba59183a43000898d4b6db656cd1bf57b516f39cf40f417d3bce5e4867e0f8460bab398fb8782503950c1f921773e48c8391001cf2fb7ad3546ec90e3d18b83587dac8a7d218003772bf0ce0843b, 0xd16d6e05edb6aed9bc4b655c215fb5766cacd70bec86b12dea2668118848b3a486000d4ac4e89cf4d2db5674d02d45bce55b1200376b66f13dabb36566b9a336db5789962744e7a90ddb2234157aef8460bab7dc729f92d3, 0xd405f40005709ab86e0e8c1a3a2db335b816d97c497dcc196bb33646c7dab7aee9d99b077b771690d0bb9e78eea3440004d1a3a2dadc0bdb6d9bc4dc1d18d95708576a521b666c1ded50dae44c2fa5f4005c1d180ac268d1, 0x9319972c68b6c0e5b74c8600190b2235793196339b605c20006885709a0afc16db2fbdabb3f66ab7917306566e012da9644ce6645abe5dd4ad95af68b6ded277297d000137c16db1a215c15eccd9adfa256da89d248c89b1, 0x88d055ebbe1182eace63ee394fca3000e4b10d5802db87ecd30f5c1000d69b2ea56af26320673b13624003518e0fada5d89000d81b1ed5930000be8d10ae13415e8d6f7b3366c4a702d09a2e42cf0b859e351e319f5abbeb, 0x4a7436a8bb4532ba0615f674ca252951ac030930b6250007c4f06160007c77ddd400057e184312f904219b528647da068f48721caea0f0764fc86c2543e436dd3069300f565b82a96e0004e099dbb750001f145d70800352, 0x6f7a5fc0e8bdd99fa24d8969dbb775b916cba95a93eb698d5f49b5a89cdeb59eb26d7abae095f8670421dc44882edcd617c8609f9e72ca94170a18cb70ca3647806780e18dfe3e3804ec1df1498083c47a907967751802db, 0xd4a57e19c10877106183ce59570b1ec3281b1562b4391e0fc9ec0db8b6c759baa2c218f40015f8610c6083ce2f9105b2ea50ca3c203bfc7c7009d83be1e241e59dd43ef48e868d654512f1e80009a5f64338f0ae0ac68d9a, 0x9412de188651b23c033c0710eff1f1c02760efa579498083c47a820084b6d29df6aa2ed1448105d030a8d60174d2db0b2522a554c210006cba971ec467c2304e63ee13c940e521773e48c83cb301d0a5d949b1ad8f400365, 0x892d6ac4b5269d96b76eeb723895b8e3dcaed84216d30840006884d2fb21acd37bcfcdeb12b79d5ce3c2b82bd2fe0745eec893625a76eddd6e45b2ea56a4fada66936b513ae095f8670421dc44882edcd617c8609f9e72ca, 0xc6ede5b5eb21a200026b9ad160adc8b93db302f46b4ecfcde887b52084d69b2e3dcb5a4db0857b8257e0843b882f395e2cab8421ecc0d10007c512087001acf69b710ae0002682b0ae344bec8671f669bdf81cfda5f45eec, 0x8b90fd9a2c35237a243000ddad39a96ea6979dbb297dd99af9bff84d39a82c82e8001d97b333fed5a35a997d000d482682b1a3bab75b9369cd2f32e76f04e5bb2ec16a7da3468d100013415b91735b077639321fb65bd8d1, 0x1a3bb5a72e82fbe033b68d697e2bc26c76fe3440002b09a10868ae8ddad39a96ccd0fb05bfb686d9e135d4c3d41b2ec837ddffa0b19ed9d671a9a0c865d00025144682af5df08c1756731f71ca7e5180072d34b10d5802db, 0xc72195dd8d93943c0140672bf0c431bfc7c7009e1bbe2f69ee022251a71162a1f7594af21059845d1500038870db4aad800f15e12a98005d12bfc055bd1b1325b0006905f657800f14d4fa076acc1d99740006a41082682b, 0xd96df73b6cc6ff13b98454710e1b86e25001b2f66343dd3c0a2a590ddd8dda5e258a8001b5eb26f3bf06095f8625f3ac8651e00a033bfc7c7009e1bbe2f69ee0212344a34df4445562af0fbd9484086b12800735b31a16cd, 0x889104d61b42f90c13f3ce578a0c43cb78621946cf051e019e038637f8f8e013b077c526020f11ea41eea3005b694e86552768a657a0c2bece9946a52dbf806121e9532000f89e93d20002102bd0cde798f38da40002102b, 0x6b4faf2d39d6e3bc94ca99001a9742590e63a1a2a000084135a90d196db333b343056dfe926cb6fb56f366d971fa3712c54da56434169c6d1a2dad65a532dc57a0006a5a2dad65a73adfdbeed968795f69dc12bf0ce0843b, 0x9a0ada90d196db31bfd535e8d2346b45d96df76ca9989d28a234157aef8460bab7dc729f92b35a69621ac5c624c91992c352381868800084135a90d196db3015b7faa6bd1a468d68bb2dbed5b8a9b4ac8682d39c09b468b, 0x2f90c1e72bc10f0c70794980901606bec8423c203f051e3752013b03ee41e8652154435a25d21000d69f5e5a686e77392f4000dea274a2c9111a0abd77c2305d5bee394fc959ad34b10d62e334648c4161a91c0ca6400042, 0x6cad6b2565b711bcdc3372cf31500004d056109bfd531a2df7956d9532bd33f59a6f6bd00004d1a210b9502b6fedf76ca99ab754f46c54da56434169ce04da345b5a5e9487393431aabd00039d715b55aff042bf0421dc41, 0xcfc18365d24703c072c88e714e1f73ed5731153436a06f2daf592f400010815b7fcb0d0e2a3963dbe362a0008a966b45b8d70592b2db797119e779b5e8a80022a636cf8e0b2565b711bcdaf372a4366800633cf2d0290800, 0x6b702f3062500013745f83c1e003c3f2af01b397a00008413468af4d997dbc3f80e55b386880067dd97b333fed59f94cdf60003442104d056dfea9af46f513b24454732a676daf40019dc25c54000bd02682b084dfea98d1, 0x6e03442104d6a702fb3ea3d16fc5b7b4de41dc7b9f028913c5a0b4fe23c100017feebc08006566a7d9c02bf1e0200068e38d1bb4a24ed2001b306884dc1f8971c6d2e61bf00044ed9c34421781d2a12f45e44ce74bf69000, 0x71fdc7b9f028913c75234169f95f88b866c5ba08a000ed5977b3b416b99cf2ab866e9bcf8780009bb3369701df810815ece6fabd1bd704f05b6f2eeda682489ace7bd02451b2b57d284500002bc6e451b734dd3e4500044e, 0x840ac26ecc228def696da6fb959c27801a39e338b51ce619b48f4174f8dc330006a2d54330660001376637bf05b6dacb81e15a2b63392da400026842d98bd06882bd9cdf77e6d2e0245356f0f6a702fb3ea3d16fc5a6f20, 0xe91a2d66af4dddb95c9cbcdd2198003496d19457a0000840ac26ecc228def696da6fb917c16dbf00bd0688663dad35aae9f726d3e648660001081584dd98451bded2db4df7c16db5e9a2f633930ccd2f4fb656afa4433000, 0xf03a2c68e386f410815ece6fb911a0e40c8cde534e85992001abb93c89bb5a0b95cf1921a5914001b306884d056451bdf82db791433638097911abea5d28d9433000229b3026b7bcace13b5767f05b6fc00d1057b4833366, 0x561083337f09ad0f21678cb0d05a8b887d799745e0f72ee5bc09edd97ba5041140003442104d057b3033765ecdda9bdb53d9d8e346f81d2adea26449d17b188a4c96b51224c640ce6d043300009bb3033765ecdda9bdb53, 0xccdfc8a2086fb56ec8673d4ade1b8449e4fa347b11400045068e3889c0ac210666fe1350468b6b4d976dea5d26dee4c6cbce61a9040002283471c37a0561083337f09be04f6b55db2def65b815c3921a12080003471c44e, 0x6f5c1362b496d19d355342410000158420ccdfc6884dc70de88a6446879e1a8b3cccae678c6b3d0a82134e8b6dee5b501140000ac210666fe3448a6446879e19e6d96838e026e93d10deda5492d40820000d1c7113815842, 0x6d0108006afd92db821000056134210d10ccdfc8a784ecbd9e16701ed4fc5bdb3e817a2f07ea369bc81c7f71ee7c09042f4d8b12278b436a39e01580009a0ac210666fe453c2767859daa05e8b67d83da6f2071edefb2f01, 0x68f9d43338d1a3bb9a5ec8698dbb251140cc000903962280002482b337e01c739a6d1c3b236bdc67c338e0d10000accdb3fcead1dc704d89ae69b4646d54e41b665ad90e31c5ee90cc0033c67467e1340002b084e3755ec5, 0x7a2a7c71e0b2280007715f88c4912b4173f058601bc2758038bf1f48468d381be0772141428d78503c8a638e65907868800056108cdb8ee1419b25e51706dedacb796d1b6f6e537e1dbb9c98660000ac2138ee1466c26b3f, 0x67cdef5776aecfd9bb4701c8ad708a120189b21a5eeedcf87504000699bb3777162400032582b336defb5767ecd917b433e6f3955f83d77c2305d59cc7dcfe4782503950c1f939f14eafc7f3cb1a240569c355608162e31a, 0x723b775a6576aedc74ee5a6b4db000208f1419815ec9d1866dc734709acff64768cead2d70ee9dcebd35c3796e9af5b4000dd3b9db069d6b4d8f2d2f400066d9fb47f16e3335ae100019815e4bca39e1bce556871bccdb8e, 0xcc00378ef26e72480078a2fb2e366c6f001e2b2d377891bdd744b8d9aba00078b73bbca240006d0823c506605666da3ae109acffb46f7cebae33eb6c858d2dc9edd976e61aab91dc996b19b716d8001a2b4bd150b0006ee, 0xd56b85b600071ae09b437fcb4d0f6eb8b723123446f76ab8ddb60006fee0b32b680000adc6b4768daaf62b79c94dfdc8d53dbaba0002080cc0adb436cd5ede7236bdd56dadbe6ecddce4574352f1194237ef7f16ebe49448, 0xed5d9fb335ccad324006c9a6fb6dccf25db3b15c868dde8db365e8b6b8d9367f2770f3240019b83db25c6ecea6ee01bf6db6d8003c502b5d0db2a9b536ffe0a37e6083c5f574000db9b6dbf46f000ba015b8d6d9ae1bcef7, 0xce22e0b54e0c625d298d35eb1a5da4728d63a8670c23eb87eb19665ea00015f8a71aba2adb7954fae1c165a717122c80006a7325b6768ab600364d37993cd5bff6aecfd9b30b43ce99d9a8cc9001b269be8ddb6e6792cc9, 0xc67aab73ef3cb5e361674d5eb11a0abd77c2305d59cc7dc72a183f28c00392c2e5639d26ad800c95e28afc338211122099334c1a0be4304eef3806a6722048e188f52bcec86d9f27e43c61cc0480a145851f75cab6c6cc21, 0xad0478a0cce357455b68ed49a36ab992de5a9e0fd70a9dbff8bdbad571fb62ce5c9dc58660018df3eb46c1e0001586671a822c86ab33756ead800056823c506671aba2adb8e5c2cfc26f25dd2a9f3ab436fee21c5e46, 0xd19c736780005756ccdb3fcead1f4a379def91bba37cd2800015d5b336135c767dd70bd30eedd6aba5319e940000adc8b7cdcb969b8e94000d5dc9e89c3a0033ef0ed90bd1a5af4001b3b56b8d411abead800d93b1db5a08, 0x80b08445a1b4091fec5812304002234157aef8460bab398fb8e54307e5180072585cac73a4ed20000adc165a717ba5c8eb4caedc76780005756ccdb3fcead1c26b8ed2913767e7dd70bd30eb91dbba5000379def91b5ee33, 0xe15a289034bdd3a2773b6024000015866ab666c26b8ef14d1d70b3fed19d74a38d89bb3f5c182db0de77bb8b6e991b19eaaee9b9f79ed6e38d52166d22bf0421dc410d0bd4be43079cb418c9102463d5d90db3e43f5f9404, 0x1341599b71ce0dbdf6aecfd9bb47016a2d732ae736f3af5ba6e7de7c525e3590cc00015866ab666dc704d30592f28b7b67ce0dbc914ed5b6f2af67ecdda380e45c1ed73379206b3c4a5e61ddd213400379056d1b5760f, 0x24000015866ab64820f182eca00a05f7e689e1c3300083de11a9cb86fcdb36d393723bb8c1000241d97b3353ed44800002b0cd56c26920cababda8b43cec4800004209a0adbcebdd56e35a06c9c4adafbf6ec6a7d0330120, 0x240001c76abcfd969be380d69b69adb53ecb8f17a000dd392fc402b240bd1c138bcb44800064bf119d815ec971cbd1bcf74d68e617a000c979dd2aeb4da8dc78c9200000ac3378a6a7e089033e2fad4b3006600066cc155b, 0x73ae73782f500019b25f88056483c5ae1cd7b262438b2400003364bf119d82682bdd24835c7138a0de73baf4cb5af75a3746f9b9f6b6abcf3aaa1678deacbd6234157aef8460bab398fb8e53f28c00392c2e55b6c7189619, 0xd28ba3c5eafee0de7766bd6d7b3c0002bab619b25ae8defabf4a0000cd92c2682bf119d890785ceebd77beb8c6f8671e65a6e2e175a44d722480003986b5b7712b57c78001c9b96d3b894006d4dcae470c800f11e2f35e6c, 0x75e1080002b08466eadc1e0cd92c26ec971baaec82a76a4d47c5c71ce5c9dc584d00019b25f8a09a0ac9076667efc42155bd9fb25c6eab6f364153eb86a4d47c5b7fca9dc35b44308400015866c964819fd5b085e2bb33f1, 0x10815f8b5c2135bceaf71bb383338b711bc426800f17123793628e3c2b456e169cd23c3e6b0cc00015ae1f1610b5eeab71babdb73af6d712376348f119ac2680005619b2584233707aad84dd28ba3c5eaf8e2de7796bd, 0xd30d379006600010826e4b0ccd73b4f65d0e0119f40befda61a6f2009a0032582b0cc66dc1b7b719b4033000c960ac336f273bcc890379cababda306600194755b402400003337975faf433000c960af2aeaf68ce2f99066, 0x970ebc0002b240de72aeaf68cba00064b09a1099f066f05dabb3f66cc0451bce51d7ad4739b776e8f3c8a000c961099f066f05dabb3f66cc0ba015e5568cd4757e74ca2d308a6eced84500034f6dd955740006a702dc7f7e]
private def c_0_5 : List Nat := [0x83cba1d7b796dd9475eeab5e8dadc4b856efbb339b8f695e0b7a660dc9b6fb3395b21b699e1140018e325b53db9da9ccf35c9396a28341d9adf9c0eccd5ee15c4b77410e57746e46956400064bcababdc6ece6879d9b4765, 0x6f2453c50426ddaf5b5eec691a535a04d056df32d3856efbcf6c6ca4aad3b723757139edb335fd3bbf000379d68dbb5eb6bdd8d201599b83daad7a38970addf6c3914abb91a76cf000d4fc1660d280002684205792c8a19b, 0xcb5c112ab91e14d39c6b85dc8dd5c4eaee180012ab9189bc28006b4da8dc7820007058f33eefc000453c504d0840adbcb6ed7adaf76348d29b3f7e6abed8f5df08c1756fba183f257e34569c358b8c699b29f59183b67800, 0xd7bb3c006af68d929c1393723b6f6eb53d9e0008a78a09a10815ecfe19d99a470faa6d4fc176a33707b57b8dd9d1bdbf84d0000af5c6fccb5c11c8eebdd4d39c9eb6ccada9a6654e1e00367914f141342102bceda535c6fc, 0x4aae632a33cca04532d6656e39b9c4c1ed5ccfdc6b43d9db3c0034768dabc8a0000840ac8a78a09ad1fc4350691bb367eebe19c3f07eafd70e35c9e88dbad54268006f2daf5ef0f001e2aa9b5372ae4f6e70c001b3db4b6b, 0x72423b8865a68fabf56b7fd9e001c1398effabf61710cc6cff3be0991e194e515f8210ee208f00510c4be293572ff1f1c02760efa038f123a3f5151f7a314246b2c6897c40006af6f792d9ff88cedc400064b057adb6ec43, 0x1b63c0413a98b6c9c32ca804eac808c560a981c088002bf0c218f8a86711133a5c2f9144c9c41c6a5260240581afb2108f080e3c50dc027607dd72910a927556bc6b1ac31a8aad7000d1da06abe20003766edc960af678c0, 0xd7bad2218c04aae631ae506cccf38865accaddf3938983daa99fb8d02311a0abd77c2305d59cc7dc729f946001c9621ab045cab5d8e6280220014eec95ae0031af8a2bf0ce08444327144be4304b8f3933ad77e4ff01694f, 0x686ec86de377e43c5aac046147dd72c21a9e894f63018d635a949fc3da3434e9ed000d9b5ced2679ae4006c8d5ee3b03800c97e2015b79d68955cc34ecb4ddf743896ebaab6438da2a0032584d0840af76b4e737bb367b79, 0x860fc95f8d15a69621aec88b8ce18d29f59183b5c800d5ee35a1ece6020002104dc96045a4515f119dbc502b69d81dc6b82cb4e2f74448713c120f68a6cdae4afc33889104d876c3261a0be43050299f671231ea46618b7f, 0xed911a0abd77c2305d5bee3950c1f92bf1a2b4d2c4358b8c694ea9f59183b5c800d57aa9c71ed00192fc504d0840ac08b48f119da8a9edcee95580ae1e09969c16b90220035cb8ed720020f76c88d055ebbe1182eadf71ca, 0xd84e55c6d37d9db480078af11a517080009a10815e4b023ae1bcebdd68b8755b7cd9f969a97886a0d01a4443ca004400377891b6367800023ae1bceb4d7b92fc504d0840ada3ae1db0ddf2d37c3dbae776c43736b840019b, 0x9a10815eed736e578b721009a6205f210000ac26811085bb5cdb95e2db49a9e94db997f6d0c4cf194d9e340887954f6b79e42003b2f66f08d4fb56dc337b0b88b7fd9dc58006c1d84e3788800f14d4d70f66691dab7699b, 0x9a001a9f82022de815b6c67ddabb36606899efa4359d92e369bece0840001584209a0476972171fe0b6df285d196b30765ecddaa0f6f675ee27b4b796ef9475eeabce7ba2c838572ab4b6981100066f5cf6aecfca000011, 0x244003b3f65005da801000023139bd02bf08d4fc104209b8d73db4471d96b30378ecdda8c16ced8ee15c9ee5db9141a634aa8d9e10344682af5df08c1756731f71ca7e518007258600cd18961e084001a9f846b3c4b6d1b1, 0x7e3c05bdb59ee2dc3b9f022459bcc1346d92ba1d7ae80000afb2f87688deb3a66f304d31a36eed5ce478c3af0000afb2f876899ef5bb79d54d033a66f304d33776e723cd7f6bae80013c739b5e30400015b446f4489a06aa, 0x62587804000dd8011a9f84e2db71c9d900019231ab5975e001740046a60462737a0560234a33e68848b3de7409a31004000eca01343c0b67ddfb4c34de400100001189cde815c4c085d97b3f8a00502fbf6a3f0ed120f67b, 0x859ee0df7e6ccba0000116f40accdb8ee919ec21000023139bd02b5d0013c2353085e09b7c49dd8023b376a83cebda265ab20e579aeeddd6e15c9c50694d3337d4688d055ebbe1182eace63ee40c729f946001c96180334, 0x23ccf2e722ecb139bd02b297c81ca65a69b8d5b16f0de587b30763cd0d1b64ec2e91878006ddcc8e49a4eeecc0001a7b6eca98780076502313a033d77c2eadf73f2566b4e1ac5c648c694fc5da8c000040116f40accdb8e, 0x89da1c4db9c011c8b35f872459d33234cec79a34a000010045bd02becbd9aa3722cb9cccd7e1eee0fc4cdc1e701969a26356c5bc379660d93a1f776c56819433c3796999530f0008d847b4380071bc9f67660000022a31af, 0x4a56e61a25f0d0001b737a70b078e543001c57ddec464ad055e28a07c228df73f2796fe613bc67de94053abb566b4d289f446a48c8845c744f352bbcc36a35a63d403544448ad03a06001d9d03a06000773bfa0740c00011, 0x18780401189cde815b9cd0e26f4a78af1196b3b730cd6e01a667bceed99a5c4ddd6e35be6aedbae4f30d031830c4afc338210ee220682f8f39339231eaec86d9f27e43c61cc0480ac2972adb1b219c31a53768309d30c3, 0xdbbc0b2334acefc5b3db8e685b1c340006ccd5b4ef160000adbcb71df996b81000010045bd02be45973797306c5e1f3db44d2800004011b73c8b2e66ce60d45a6674b7200004011057e233b730db0e4f6eb98e15969c2db9, 0xe521ec0038e685b1f94800cf61edb369d0f60000401189da53c4730db1b530cb914aad3badf2800026f3b75b698d2f3bf2100002008f87f1048b91669b720030f008023139bd02b0d16e44db9add91334a788cedcc36c391, 0xe680022737a0579df98b98cb5cca3572b717b275738ee560022634eddbcc80061e0100462737a0d16e7987210f7b51c8f310d000015c50c95969bcb806f9aab9880002313adcf217359db9437a056d337644cf0b9a73a87b, 0x6f40af86db9e619736a78ae5674421734d93a322636fe64d83766ed4ab8d5c9738976e0367eae6f210800358d16df1c06aad9e00008b6f899bb00465ccb5d4367cbb9760039a6cecf4df1ba65aea1ab9c4f38000e35c46ce, 0xd299a2dcf63084003346dd6ff6e40002b71b87b3b868010045bd676e60d0b92eaa6fede7254bb0001a30f02b3a3b25c6b46d9d9d9a19d10001083461e01004627733e65e233a9d16de74400719738dbc00068c3c02008c4e, 0x296e5a350005d00200882b0d151b999afcd1b272d3823a200008b7a5d010b2400889c0af9865ce65b263538de69b3b556d66f2dff5b8680001a30f0080227473b842e67cc8210003a21083461e0100af64b8dd9d2efc41af, 0xcb5aa9be1d100002008c6ae619733b1d15d0de815cbbcb56e75738de15b3b6eb7f3a200008b7a056de5bbeaae50e16dc8005d010804011056e637e718976000e88116f59edb377e0570780444eecd519f8f2235f9a3b865a, 0x5d010b24732d92744002e808402008c4e6f59ece8c6acb46bdd76760d16e5a607bd6e26f81391695918340005d010808b7a0571ab5beae7051a8002e8084045bd02b6f3c635537c8d400174042022de8159d1d6f141bcf18, 0x976e0b649d1e6615c00057cb41a008b7a5d010b24008057adf8c37cd9cd0b3b670a8ce1f91668cf1b5f7836f0d0000340116f4ba021648011138159af7135182be76685b39c6b853a21edd74500ae00390b9175c00008b7a, 0x4acf08b0c173f0eb00717e3e8f81dcbd901429e11a34432ac1bcd95084000f8a23022000158116f5138042e80859202bb44244d4b3df22cb9cccd7e78cc8d8991ed7cc1bc3346c9d0ed304d808000ba00401105615f2d068, 0x187001fa8d637069dea87b0005926086800010a2200d2bd041e715f8605f220b79056fc9fe27d29e36c780458b0ea59e8f54a9ce813af65d8726e3bb64f09e61a0570000adf08c17dd0c053abb022108210001dc57c92403, 0xecdab9f8b79ee1940a5f1f4320000402b8c4dea90b790f6e35a3693ca8d1c916403a2001bcc4e6f402015eae71da4c2115f867042223b72f90c1e74a086215ca4c0480b0347806712701e013b081048c7aa53768309d3068, 0xe1ad03a36ced54e1d580006a2d333c2e800002015c6243288fc0e8d899bb224a792459bf3c35e18996da62b000190349b404f20022700805666e4737becbd9bb522300002015c6289cdeb91733cd1a3425b466a266dc7765, 0x89cd19a8e97ca0de757380446a676c2b0d4ba55af70d878e1d118006ad6bd58000db71bdab6954460000402b8c486511ab0d2f911a321900002015c6243288fc0e8d899bb13cc4e6f4ac324395ddbbad74654cb6de5af650, 0x2bf0421dc4179cb2950dc241f649760003e283d078006cafc2234157c2305d59cc7dc2007809e84e9421839f14e944e81234aee89ff1b232b2f9760002485862307e101a00400000100ae3121968fa3624b7a6a58d724788, 0x2212ccfa8d60e10a2548c30b6fd4dc4ed1b83dc635b190e778fdd9f3d60022200d2bc57e18431820f38be441b248be10c12809d3d68bf27f89f4a78db1e0ea432ad88acff6a53376747ad74df13d600375f468d4001b2aec, 0xca0d03c0d21d9d92355380892dfb96e976e8bb35f6ec70f1ab1af576cbe222715f8670421dc44882edde44512f90c3aabce54203507c312bc7ad6645982453dec22f7e43c5f50f00ce24e0394981a7de0127b89608c6c8f5, 0x3b8afa5624858601c173f05f9e13ac01c7d1f00d6740539db423772f640505315cfa8570001dc57c924034acf08b0c173f0eb00717e3e8ee4283e050a02e1f7a3f5911c560add46fa800008057189a3e8d898de9a9379, 0xd2ed95b0781899bb2271eb7e111a0abd77c2305d59cc7ddc8c400f084e940e54307e51810bb9f14e944e812301c2812bf6f566b4d2c29586ae89ff3b287ec90ca8d6af72fa989c03302ac633eab620f0f58009591d8573ea, 0x4a27409180e7962952bf6f566b4d2c29586ae89ff3b239c89a1fb2432a359dad7ba62700558f71f631ad883c7d5368ce06f0d931e439400d80000402b8c4de9a9648c6b951ba7576f3485a3e50681b3b55380d1b125bf72d, 0x1bb9d840000056865a38088c4de9a9223ca8de728340d9d92355380d1b1272db7ee5b1322758ddaa7af616edc6add3abd21d2ed95b0781dd9e21f844682af5df08c1756731f73f9e46200784274a072a183f28c085dcf8a7, 0x1a57a083ce2bf0c0be00805718a273b7866de9bce507e4ff13e94f1b63c22c40e752cf47ab270cbceba78271a8b60e4c56765529db0cb3b4a1ae98800a91d00dd7ea16374658008605f06f8e11c1a8c6e8008605f06e0de, 0x8670421dc44882edde44512f90c3aabce54203507c312bc32ca4c0480b035f64211e019c49c071b23c6013b04f61c0fb8f52212a52985b768309d30c3800fd46b1b89da3707b8fb18d6c4ef59f4027ee43d9204608c00444, 0xda1a35bd86c00002015c626f5acf233406a248b5538e701b39bf6d5d64e1c5e05b00002015c6289cde90cf886a4d1f24635d1be0626449b1bbb111e54cb6de690e50681b3b5537e701cb76ae976e8d97ab9ebddbb083615f, 0x5718a2737a6aa16dbc86c096d1b5738e689a37c0e48c6b131c06ec19637b6eb7e6ada54360005337db6dec272637800351cc8ba1caeed19600011b550b6de40402b8c5139bd654688489a941ed5d95f323826bd9cdb8449, 0xcaed5436000ca0d11a96aacdee142d8003a202015c6289c08c3660f6f216c5364468da317439113608c000230567443660f6f216dcc0088c4299bd7886a4d1d39648ca1a374bb40899127676ec6fdcdf6acfc14c00011808, 0xce4e260f6aabeccfdc6b85da9a5f86b556bfa942d8000100ae3137a046de0360a60b6d00916aaca8e25bbe720460001186c8a07440402b8c4de9bcb71c1f951aa922cae2980000805718811b783a2de9a8a230b6de5b8e0f, 0x57078530cb730d54c8a5eccbccb9739114c00011808da87865b68df03bb39936b727ac86580005707811808d2fa316a1e175db50530000100adc74c3d1be062634edd9badb5b93723ac8360006f19cf5d4500100ae2a635, 0x74c30d295bd86897c658000100acf6c4a71bab8530008a008c0402b0b79fb1c6823da680cdb8c67e785c6b85cefb5379b5549a1274634ee1fb2b723616bfa742d8006efaea2802b6f19cc2d86cd54e35c28a60b600011808, 0x47c34659afce7627a2360287a55a10cb00002015b8ef03a36266ec04730da7393dc8e4759ed4db3219c05c1cec57e19c10877110d617c8609f9e74b78621946c8f00cf01c31bfc7c7009d81498083c47ab005b694dda0c2, 0xd0c679a7515d95c2b723850b60001585b14dabb5538d0b60002de5414cde31bc5004602015b8ed1be06266ec196e71c2e73d27b3a61b55684e4f59edddb39da430a600002015b8ef0216f2a0a6d1b133763896f18df5d450, 0xbc63780037a0560233f19b0c0e635c3f07c2305d59cc7dc3c1281ca860fc90bb9f57e48c8c91001cf2c532d37648722e0d68aeb208dd44196000f8a2814c000118080571402db7a6eb9fb1c682336e319f9e1ced9df5a355, 0x804ec04b8f522094e34bb4236309d30c3800fd46b11937140470000888034af15f8610c6083ce056021bd67e3370cd3b97c0c0e635c3f27f89f4a78db1e01462c3a967a3d593b2f0cbce813aee5fa7262b0d3c58ed998a86, 0xcfc7b4cd8606f9ad09100004616f2d008056deb3f6385e9a0b5e99b67e1833b66bcefad1c23986f9ae38f6d8e6d134dbb9079fb5b736a0886da86595f867042221b034c5f21828179d0c46f149809016068f00ce22e038d9, 0x18257cbe43183c699dbb7a6e0d9e2ac5681a139f93fc05a53c780511e80b20745b8b913e0bc6de9e34fd8af67f0f1de52770195419b98064eba5733b6c62a1995de033800011b70e61d99f8940286002117702800000402b, 0x71bb6330b5e093a334ee87697bae818c1862670afc10877112209a60ca5f1e72d001ac647806780e579fe3e3804ec1df1498083d659a2f81c94ecd95b768b31600c2896e986b0c37ea6e28091322ae842480073c56cad800, 0xda8127c0e97d3ad79c965bd9189424800011b741185bcb438091718056e033db56d4baa9c6b5883daeb2e6d4ea915024e25d19cc9af6e90920002d82305796870122e30e020f754cd60235d454da99edac6dd6ad90752eaa, 0xcf3b39aa342ce1905edb60d2e124000230b7968701220100ac24b986f996f98e68d5592261b8e6dda376744c69cd0b766708d4e1c2480004616f2d0e0245ae80402be3191b6eb8083d9ef553586ace37bd77ed4bde3bb143, 0x86ad0a2e312648ccb3b291c0c16c0015f8210ee20bce594a86e120fb243800067e6bdc37a236070fa542d8000460ac2de5a1c012725398705acf573800920001185bcb438091008056125c1b99d1b9238c449730df32deaa, 0xe1cd5da5e9d0b600024b79c9402015b8e701a373f6da6f59502defce6730c2d800092de40402b71d9f9bd654c94e083dc4ed1b12626781c6ed681185bce730da76eb1c111a0abd77c2305d5bee084729f96ce566b4d2c2c7, 0x1c1119f08c1398fb84f25039485dcf9232332cc0709276528c6b19c000d49a717df019db46b4bf15e1363b7f2860000402bcfc181c670422600024b79c6f92811808056e09ad05b83dab9bd67ec701819fefcdbb9db3bec8, 0x6e2671c7389d1be073f6d3899125bd44ee1bbb36a65472bbaf76f467279cf32dc1685b39c687b6ca3802d80009208c2de5a6e2de71be4a0100ae0f1136f4de32a6aeda8e35c59e1d27b3b39e8df02d95b414396dcca26eec, 0x706180f0e5a6f016c000230100ac24b79c958dc2db986aa6472d6a5db6dc43d99b71ce33aa37bde79dcd7b604bcd3b4535fdc9ba1c8849000125bce37c9416daa8080579fb4987b71a1ec000496f38df250230100ac2de5a, 0x16a001bc808d4a0ae0f023ea9970ce6b8d0ce61abeb64ab96b6b1b76e22d45a800de79705aee969da2b7435f16a00379e5c7238645ab4e6bfb905a8000920222704b33800011808056e31c266b67fc6f2587b00008c0402b, 0xcb81ec248084aad574319ea2ad39b734cd95c2b45385de7b91b0b5fd3a2d40002b83c16c118080f62d7aa6823381ec00379011a9415c1e0462d76e87bea86735c6866ae2d4003790570781180816ae31c265acd6e638deb8, 0xe27cdb8e374cebbcde7ed689ba81c834e887b986595f8670421dc448825f140bce5a0c646f14980901606c211e022d0da04804ec2c59101fa04a3f88b00008c15c1eea86702d8b5d71b61bb8b500008c15c1eea86733b05b, 0xe40e5045b79e31aa9be05b001abb5bb821160003d82b83c16c24823011d532e67633822dbceb8d0cd95aa8dada844f3af026bd96b74b8269db203d8000460ae0f7543399d82de5c0f6124046b4d7a2d72d3986f848b5c6d8, 0xf03bb0248b511dacda734b35f9bf9368f5a423800395725b536c08b6799405a800696d3b3308b0000233f68d899e0776049056df38c6467331c36eb920f600015c1e04616c3db8c70996b35f65ecccfdf8e4bee0dea2714b, 0xb7a373f37a8939ec47379d5ce3749ece687c19b4734db1a3f20b654d216c000080b79f9bd68d899e0776049057aa9c6e97d5c23a386c8dd78cdb5aec11c0000405bd1b9fa24b7ad540ac11b8dd5c1ef2d385de6ddf3dc4c, 0x7b2028538d70a0a15fb0be8468d0c59252a56206d00005616dc7008d27b38476976ca12411b806fd96b32b71712369a166e196001bc80805616dc768dcfd125bd049046d0f83368e68e1f5bf436fd9944700009208c0402b, 0x1b457e0843b882f3950a9357283ec288e00016c15b8ed9c0233f37a197921a169311da5dbceb76aad9411e416af98824c467c2305d5bee8bf0c1f9192202acc6d0da0003b8af924806959e116182e7e1d600e2fc7d1f03b9, 0x6f2239c68422bf0ce0844476e5f2183ce9410c42b949809016068f00ce24e03c02761020918f54a6ed0613a60d030e003f51ac6e0d3bd5084001bc80805616dc767e6f412411e93d9c23b4bb651979235bb426ab905abe62, 0x11100402b0b6e3b3f19cecbe042bdc447632c0043b8200ac2db8e010e374b842d1b9fa24b7a899e0411b6554215f286466f9969c2e6f986d38706eb11c002083ce8830ecaf849046a4d5cd850ae0000402b0b6e3b3f44e, 0x29301202c0d7d9086070f00cf01c6c8f1ba9009d80631ea94dda0c274c30d2940086823b52e33d02b8e3830450432c6d35a678d5f2d498d66e145a8b50001240402b0b6e3b3f68d89810b19c706f5a0752c49d6eac1ca8da, 0x97c6c85a80005616dc700871ba5e208b519683c4708e0001080402b0b6e3b3f37ad1b13024823d4b8cc6d4708ccd5f59edd72a32c0015f8610c6083ce2f91061dc3305616dc700871ba5c2168dcfd125bd44cf03bb024823, 0x11c2d752e331b51c19e357d67b75ca88e000731f0bee73e3061841584e741ff0a74a2e892812375695ce53f01e11181585b71c021c6e97085a373f4496f5133c0eec09208db29957801c7286466f9969c2e6f986d38506eb, 0x84e741ff0a74a2e8a2302b0b6e38476ce0859e40467e6f412411b6578065438e50c8cd09aae41d6e63dc06650e20001585b71c23b67008cfcde824823686da35bb806fd9945a8000840201585b71d9f9bd68d898125c6e97, 0x840201585b71d9fb46c4cf03bb024c70ddbbaf19b6b5d81c4000420100ac2db8ed1b9fa2499c6f408c47679d9c2d74bb650e30421dc4154283c2be50c8cd09aae41cf1adde918f70128b6d857000731f0bee73e30618415, 0xb6e3b3f37ad1b133c0eec0939235986c696cf33c0570001c42b8420100ac2db8ed1b9fa24b7a899e077602311d921a5b4ec859c5b04cddafb39c487bcb41ec000570100ac2db8ed1b9fa24823700e572d6d86ee23800057, 0xd1b9f9bd449085a5dc6ece686da02be487b7b5dc4b87ce00200002b0b6e3804042d2e125c6ece68608dc037ecca15c000420100ac2db8ecfcdeb46c4cf03bb0248710f615dc9395117b772833c0840003d8710ae1080402b, 0xfc2234157c2305d59cc7dc3c1e009e84e9421839f14e944e8123744ff92b9953652f83600001c1242dbab0920002bbfc0b6000780650ae000214310920021815f0840000467c05600004636046000158080461242db8e, 0xc6d9f1a2101000378808de0001ec80901000381cf901000730700001b45f06f0002be368003b211c32c4700016a7d8658008642d4000577602380043b11622c0007b14e22c0007b0f600038bee0f6001f08710001b07006c, 0x6e66bc0019cdade2dceef133c00325e5c6ec67000008d6bb775b14b6859232cb7670fb58c9000011ab1c737cd9c52c00008f09d94017878178d89280005644f2cb8971c08f52e9368198f1fb7c6bfb549100001040489800, 0x70b9b8e8800056489c0023227e1fb2d216d24976eb91c94d471f9b77127036a9c00007f1c3e3ed12d30e0000cdda1f6c6f26b86dc00008d6a64800113c919649119224a67b239af2440032465924a648cf1af32400324659, 0x7e52cd11a2694d4d8132280002d4130260001ed4aa260001ed69a230003802ba1c438001d9a1c438001dfbb843800038a017b8864004cf860305008002bc7ac06a018887ac000577e0804001de82e7ac000f086477800389, 0x1bc12534a72566b496a3f55d830e1c269000b99432ec0010cd730000843d56a00053210833ad2000a6603ab30001954c8000af009390001121fd2f269000778044ba4bc000b224d49a000c09a149a0006f4467568650e09e, 0x4a6eb8003796f2001b8bce6f200024b787eaacdbc0003bced9bc0005cca0dbb8006e2b29ba800820dc400327b84db80044164e0017325c5dc0006f1eb04644fc3f650564607c9152228a0da4519e53b8dc24d31a9a48c000, 0xf0fd95bc2ecab49353498d32cee06584e1121fde7bdc7d44a604095845088001de1b534e110003bcf7a0400073c4a4948003bc022613ea000779ec3dc0007786d41179e000248de11c16d392b35a4ed0a4ad475cee000379, 0x6c19c887c443691457736e6eadde111b889816d390938a0526599058cd21a8681602c00193dd490c0002bc668cc0007749a8cc0002bbbe8a00014c89312600045c38a50e9a24c4c000dc4b04490007792a4380001246f023, 0x576aec0049a022044004301832680007b90f21c000e042f21c002010e3032060001c11808c0001163784702b7341b091380325b6c119c08c5a95c7279227e1f46b48dd9a4da063f3a3b876ab5fa42da5b86bc71baa1b6918, 0x9772ec004b74b12ec000c196e000703fe96c0024d4a694c0007715f24900d2b3c22c305cfc3ac01c5f8fa3e0772f64050a71ae14142bf617c359d0423468558cf932b2b2980049a4af2880007105e0bc000e084b2800007b, 0x73408c89f87056e38361c04f3a35a469368074770e3f71ba96315216d2dc35e01688d055ebbab2310310ca1c90e0455dca005f289f92ef5c729a5b4bb98330cb5816000022b5cc30012de60cc1000c99bd2efc473040007b, 0xeb0272266bc37067444bea090000b219d33a000c099d33a000d099dd78674000b51382700008e09232dcd4157564610cc879410f651429140c025b1b297c634c857799e120240003bd31e678003bd2fa5f0001162386f049, 0xeb0db9bacda966416430c2601af286ba65dea6061ceea074561a24102c000045c8a2a001bcd03a06000045ffa06001b8a529dc0017327e9b4000212990c734c000577c6f4c000577a66840076505608dcd06ca42da4241ac, 0xd7670000023d3ae4f253516998f89100011c1246f08b04644fc382b71ce68365216d2489c0192db6702316a5d1ba4d3cb48681bb31f9d1dabb85afb60ce443dc8816560120d085b7a6871392b35a5141dc4d329301078c44, 0x9dd0021a589b1200024c44047e1fb282b6acd5ea32e3c9199eb5b46477abd3a2efb0b62400008b81614002e64e89d000379ad75ac000dab255ac003274215180037986f0dc000da81d0dc002e6530a600016486ea6000008, 0xd0fb61c4ee65d1b73c3c446dcdd7ac1c0b12c29598f1f442262b07f89836ec959f3706758db37b7297ac012cb7a001b8aa2b72001bcc5bb3e0005abfdb24000458de11ca60d085b7a69c96945077134e020f11850ddd30c3, 0x68d8ff57b56c919676e3766bfbcf43ed86a7a4edec4682af5dd59188188650e487022aee5002f944fc977ae394d2da5dcc19865ac0b00011612415b8e046e68365216d205891357c94d1b579136a38fdab659c90dd9afef3, 0x47485b4c62b83b775c391b82003c25532ff955a8dc100012643ae382a872233ab7e52ec8c3d70460adabf0bc95305a8c62d705ff895c0000779e5dbd00022c470de0920ac11b9a0d9485b491371de1fb2816244d5f25351, 0x82b2825b1b290e359d03d7756fca1aa1c88d2ed3e89eb7b28a0611802c0ac11b9a0d9485b4c2920ab8e5f12c2d7702e0cc1d79ab992346b859281e5c7705208c90ca078000f89dbb8e0005a83c0780025b808c477080002b, 0x76741a830001dcefe835060003ba8e51c001970ce35cde5bc343dc000126902a05000125ebbab7e50d60aa1c88d2ec8c01605608dcd06ca42da41e6a5d4248972b1af097076ecc1723abb253460780006f04911c0be1ea19, 0x87b28ade89e7e435a5b2232f46c81e67bd15a4b513405778fda9205cf1901a5a9fdd9a761490597d4f07cdc0f08d4dabf6adb9ac72576672a1cf2b35c3204568e66fa0c8c0844cf9102141e0009348c1180003e28c118000, 0x8a0ee2020f1247518614376015add329b1870007cb78460358a29ef371722bc3d52b451400379c05720003273ea8c0003791f23e4000dab363e4000491162386f1eb05605a0f0237341b290b6988d055d5a1943921e5002f, 0xcf7a2b496a26818fda9678c80d2ee069df08d4dabf82ed5b732576672b95b2eb5ccdfb9f43b8528ac296d2b31e3e8a2b3cf1b767fa795a6376e6e456bbcc75ef88006e2a52e4000084c4cad0001bc2382488b53016de9a72, 0xdb805b8583c6eadba2241e6a6dee3168dc81809a9788eb1bb2c49c0614acc78fa28ad1306dd92b3e6e126b1b66f6e534d802584b0000086ced22fb602001937c45f600022c249eb078dd5b744405605a0f0237341b290b69, 0xad70b91dae3b0a4b000352c3d70096000be2058158237341b290b69244d5dab70bc94d44bf92cd716272cb52c3d700910006a59a320351c3c001afb76de7b6343d8900022c24b9a0d808c15d216d2489abe4a6a25fef8b56, 0x1163784704905605a0f023836e6836122dbae4496787ecddaa90b69c94d46e0df1078dd5b7444b5f624dbe6ec81a1da3c515ddbcb49b70368dddbe1c08446e2ad44c5d89d02dbd34e4acd6945029301078ad4a8d0dd77bae, 0xa42da7253512ffe1352e406a4d1fc417dd27d9a57b6d845dab76658c8f988d7b5f6c0df3376e070a514242b3078001b69b7ddbc837634c844001c7f82db66dc0012205608dcd06ca42da76eb91c94d449669dc7cd3096000, 0x2580f1c8ed96f6010bf848f09a941e000b8208c1597fcc595fc2687c81a4f46b5270b08b31e72732d7f6a848000dec1182b681dd749b53ecbd9c027017e3dc7b980400022c2492c7341b0915c1be20f1bab6e05605a0f023, 0x2440000415f8210ee20bce562b14241f3b2c1b0001f143412000023057a21a0462c81a71a9602c91badca83c00008c15b9a0d9485b481683c4881e6ae71ad1b25391db3b75bd804d265fda981600048af882b02d079cd06c, 0xcf7abb2e3626b84b0a2800de5bc1b912c00008c15e886805fdc6d21078d4dd7f822279ef577126b21b36d03c000020363f088d055f08c1756731f71221e026213a50860e7c53a513a048d2bba27fc67cd74c20d800223088, 0x53f810a2800845972f8b48c46c3312ed8c797c400008c4b89400683d6ad5b128006d6da77762300005b75eea6d756ae0ab0be200004683b820000442eab4001c9eb5c8ee61a5e63dbae66170006c4d709642200008c89b52, 0x2f4ce157df1b2a5af145c79878c4001f12618a0002010e3656ca80096f8a2f880011c0581e023057a21a017f71b484a2f87c918d6f8ebcd5d951c76af136ba20344682af5dd5a19439281f94b697689a1a97a638c41922af, 0x77134e020f12463f86130474c30e774006f10d1180d65c66e1413d59db710d38ca4c95ca8aaf04c80017328250400173271c82000470de11612415b8d88d055ebbab8188650e4879400be1eca2022aef9e3f24fab8e5b4bb, 0xc82991852b31e3e886584e8ab1583fc388982846dc083706ceb915a6f12f97619086974e67a780b423e7283c00059272ce50001099ed720002d4508a100022c6f08e09395015b8dd5d9231ae25046a60d085b7a69c969450, 0xdc573439b88001b8aa154200193a0f41e0033c7576a5920a28000923780b0230574874434071a5fc1e1458c5a972069c6a5e21a8602c918d775eea6adb75be6256d7af3576543a36376ab706bf6bf37631889145773b7, 0x614acc78fa28ab15ae243889836ecfc4f74c6e0ad6316f15ad76200ba79682d4a90275e8b5e658ed5543c2619cc1e0001649cd398000da1bb994000b502604c000421cb968000e41c63975d8e5000c9d00200000dc566631, 0xb6f4d39450771010789231fc8006156b74ca4061c006f08c06b1b89daf546554a3ab41c57d85aaab78c75740f0001b8a9052000193a2f400000458491bc7ac47023ca8ba2227875dd1441e2a141f8d5a8b4c28ad3fb2e48]
private def c_0_6 : List Nat := [0xc018c40049a15c2b8000b50675d0000e087d398001de31c638003b331c638003bf0166380007116a2bc578003e2ec45780011637847049078d571a823ca8d440b6bc136d30a2ae869f923c3c4441ea8628aee76f9043c298, 0x69ed31746ae28ad1dc068dc05badcab92dbbb6daa87888d055ebbab2310310ca1c90f28017c3d944281e03f215e3f86b4b631c88d134352f465673310648abe5f5313102c4655e7ae91cc570e2b671756f297c621e000071, 0xd4ee036d6dc730a5c000235d0daee0e256ace64a2945001b773435528a0001182b8c4059a3e8dc05baf75395724daf6e9c0c8f705aab4c7a596db835edbc388000de11c12445e35c9008fc382b8c40f00b6bcca826da8b46, 0xd97a0dbfece792e31c26f1ecd9b327374c6200341b9b6dba7747b92d060035d6bcc91a3dcdb4bd3ba3c006c8d88da747800d91b11c9b9ad3ba0c0038e689b39bf659c90ddb18800010f01e0000ed4a5f53c1e780003b56b0, 0xd07a3ec7078000de6c758e0003680458eb1c00193848d1e001b8ab1d060006f08e0931190ca1c90e2207f10e0e635a46e7f000e3c1182bc639a1a0355cc98d8006386cf13b22365c6d9f33febb71f97334355dbad5f21631, 0x1bc238118786a40ae3103c02cd45a7ae8cf1a744d9c0d7438a23219438222148fe21c41439c88cfe00045a0f543a0f47d8e1c4000458230571881e016f0f9231af65ecc1e071145dddba84d9c0781aeb1b351cf19fd07aa1, 0x1e089e7b05707811b528c40f00b67f0fdaab5d3401379e323145696d5775e68db8d9dbde8d1c40006f08e1c511a0abab4322225002f87b28a5b19f0fc1f8000080fc1f8003b30fc1f800052f1cf40cab650fd2e83f000, 0x6f619b628e20000f00b0230571883c1136a507b3d8e2d79ab84db8d68db132534b6aae4d3ae58cbdb779a68d36f9cdcabd00f0001e86eadd6dadcdebc6e1b877939d7a0001c8b9ad66da75e370dc3bc9cebd00018d13aa75, 0x1c4000470780460af5e0e2f14d4bc4635ca84520344682af5dd5a19439281f94b69770d4bd31c648abd4fc5d0f00035e0160460ac713465d1ab84db8ed5e388006bc0f00f00b02bc959532ab5522626e0f6ae726e376eed9, 0xfc9d4a2e513dad001e00002c1e01e07e4ebae81189b5d0daee0bd02279eca2eb36ab96db035ee1a514000160f00f03f275c918d4a2bd0001ae81182b6a4d1f24650e20d004deaad9cdac71275000020710e2000e01bf6b5, 0x6a7e08a2913c7ed67896630d81e000353f0408c15c1eed5d9b2e86cdb9c4b30e8a5d0e577714500192c1182b8c405b28920d7ad45c1878336dedb5b3e005dab6db4decda7730b570f0001c7340d881e0000160460ac1e078, 0x4ea9d4006b0c8adf3b36a6ed49d4000160781e0a2823136ba1b5e5bb82d81af70d3da0001182ba43a21a017fc807b489945cb8671ae12c28a0032017ff0f8ffb3422cb8135a9bc03da0000b02305718b258780fda21a017f, 0x4eae3f3434fd3af4107aa1d289ca06c567b8fcacf8dbd45720ad31b64b8113a8006e2acb510001bc239e81f21fc43882dc48a12eb3fd12d2800193a04cfe00193a1b9740006f08e432872148fe21c41445073910f4000008, 0xf05143f2751367b5b5b55727ac83c0000460ad3ab406a20581e07828a1f9d21c0d4cdaf776ea6dbb1089f87ecddab18b8fd289d40065c338d73786f26bda500008b02c0f03c1450fc08c15e78c8cd54f69c06d7bbb753a4, 0xf10515b5dc1ecad4815b48dd6db6ad462d4d08b89667cb3b61a635f6e59b6ad0006b2d5b5b6a6001a231fb40c620003f0236d77075e9ed4eb96da8b4cc9e7b4003606bdc353a8006aae4f591ed001bbb7534828a0001e016, 0x57a21a017f3807b7252e8228d4a0363188d055ebbab230871f92e59773058e55a000e4fc2192df87b40003c02c08c158786a4d1fc476528adace01eda43a2318b40ab5a361130cd76e4ea9992c781e000712db1aec00023, 0xdbc000248de1165fc1182b5d0451a663ec79110c9ecf4d3130d085b7a69c959ad277134e020f1184bbd72ba61873bac2c344e9b40001b849a9a5348005cc99f6780009311a0abd77564610e3f25cb2ee60b1cc7800024823, 0xd3792b2704dcb86733235cde0c8dc2ede001a701182bd10d00bfd5a6d529f75ed0c94e4fc26dddbd970ce35cde0c8dc2ede00008c15e886805ff4e784dbb92a53f6671ad49a3eafc7901b543f1ee0d7372ed670adcfb1e72, 0x460af44340dbd56a31640c04db775d5a00008c15e886805ff6f702ecce36ad36ad37baf68348c95955c9b67f09aa32e3f16b9dc2ad000ce9e23c3b4b69995775e4e6cfc0800023057a21a017fd39b7b3a788f0ed2da6655, 0x780581182bd10d01c697fab5bbb4d6eada19036f766f0e44f8165cc96671ae09bde1bcb273856c0d3f7355a000d4fc2357e25b7345395e040036f367d5f92ccdb53ed5b78006a8780fc5c7f70cb8d736f000f10d2368000, 0x899c383fbf289eb6acfba649a9a6680db1a7720b598db8e56b0dd7a5bc4a2b270f000c9c941280007786d0089a1340000b5119c38000b50a3c2c000b58c7c280038ff05ac383000749a51a9f82d61c1000008d61ac000078, 0x5c72da531959860dc0008b1bc2382483c6da44f4502369f56907aa1e1e16de9a720e8acc788fe20b22df20375217f2b59ec06e001bcdfcbf80002bc8b9160007748b9160014c8740e80002482381b1554c5c47b90e38570b, 0x82e7e0b0c03784eb00717e3e908d1a7037c0ee4282851af0a07914c1b85967520b000e78b29650007c503a070007c5059ec0002386f08b0920f1b6913d1405b62023056d1aad03782aeac8c21990f28017c3d9440455daef, 0xe9ee9934dc8af4636f31285bcb82b3a0b000378470490f1569aae4a07808e234157aeeac8c21943921e5002f87b6f614bf21fc41439ae396c8165dc358fd304cab393d881d8aa0bb427b00049a41682c000ee2bf11892256, 0x11637847078ab4d5758e4a079c10e03a46db9e011913d140df261ec88883d509b46ee82e0240d5210dcd0a720e99fc7f10591741c3d2362a32ac1b8001b5085480003d612411bf20b653c6dc56530f3e1c44cb3e5698dada, 0x899c383fd9f2b4c6e27f4f74c93534cd0b915e86998d3ba4a0e961bac8b790580016a0b4f60001bc238249ebf0e5260240d7d8a421ba72566ee33f8fe20a30a83ba650e54461c000f4de06b1153713c83d0001dd4f43d000, 0x1bc2382482369f5680b03c6dbb91af6f2417055d591843287243ca005f0f6514291fc41439ae396c6563998897d5c0231880002d42304600022cf5849047e1dc255a07883d509b40f4fc82d9ec29e36ec94558acf3e1c70b, 0xcf005b7555a0f00f01182b136db5d21c0e09c1b2e19ccc9b91aab5ec95ac7796d768cd3f5469d7080dcc419541ea84da07a7e416cf614f1b71562b59f2b4c6ee460506e0006f08e0928650e4878523f8828731ad224ca800, 0xab41e01e0160460dd7464acaad55c9b6ddbbb6775b8f06e002ad0780780581182bdd40dda8b40caa26db6ba4e0993b62636ecc1e81b800010a5c3d00002dba83c0230579e01bc62c97955c7b4f60200b4eb8ee040dc0008b, 0xddd5681e023056ba325355727b776c988d1bb1782125f08d0089f65caf07b809826e06080019b6f6620006ee0460ac3d3475d19543d000d8babdc687a0001e01e0160460ac1bf88da1d94a2eeb6dadaa311143db9281b800, 0xf11a3762f65680e34caee56bc7b4bed536a7aa1c9f82db901a234157aeeac8c21c7e4bbd804bb668c99058160000225be2b416000f6ed86aa7b400657dbad79c9ed86ecd73791ed000dd9ae66ede4d78ca80002c1e01b87a, 0x781e1a9e94db0d4368355887b76e0b570780036e6da6aa1e000016dd208c1e694db0d4368355ddbbb36eb920780000b6e90460af69395e099cc1bb4607800376e076ce0dc000490460ac0b03c0f15681beee0f4609a9347, 0xd7156f5b37f078001af6efde0d81b9dc132a0032b6f6ecdda83d00002c08c1583c6bdbcdb05c16e61ebc23530f0d64c166f681cd59f113d15c51a6e9d078003697882fadb0c1000d29b51a9355cdd929a887a00005811ee9, 0x46c0005a9792f200193b194d20001182b6dbbb7646de227d9bc3a36001bc37939c68f98364b50da110d078000460adb119c6ece75a3eafde2e37496ce70e7b4000160460ac1e35c0f4d4f4a34732bb8b79448da0dda496c9, 0xf00b023056d703d3533dbbcb7839cde2d82e0a0f46ce3793e913da000248de11d92ee0b9c0460ad1b6c971db21b56eed3ad35a4e78c7f9931e7634d3928bc85b7a69c959c50771010788fe2439fc611f7a36e986b400, 0xcb8d4fc20160460adabe4ae25b71a8b46cdf8fc89f02d91a4b74b9269ae15b06e66320000b023056d1d50ed0da4b7b76dc16dbae35b35762a001a86d0886b78000160460af64ee971ad1b6764a46cdff96aa1000022cd236, 0xc7e31166800d72b3621acd00008c15e55d5ed1a448000787b58ab19b83971a9f82d61e100b023057ba550b6c71ccf9f27126b32f379e6f6e6d47afe5588864ddbecfc82fb1b60005cd4b1f6000b8208f4571469ba75f2000, 0x5a8fc404bf0e44e0f3f1836014c43704f39cd3a80500008c1583cecbd9dd2002f15e1c89c1e7e306c02866310a8644b700780000b03c3dac572e353f05ac18cdc16d8b35b6b67dda0f00002305795644b51d7266d66e78, 0x47d181dd80e5debb7423190001ed493150001246f08b888edf2089c34216de9a72566b49dc4d38083c4612ef600e9861ceea2b0d1402cd000b99402800011338709c370189f509c000db5b3eed3da0001182b8c5d97b3ba4, 0xd1adb7836ed322001c1988d612380008e1161241e0050460ae310163dba34cdb83311dab6df66097e1e4735732390b6d65d59b055d591843287243ca062ac65f90af5b32d9b617a55e64400071beadb0001f17c2fb92b3c5, 0x560f231016323970ce4c13dadc346ef271865778ea56c064400005056701e04c1336e31c26f1924d80caea59820001182b8c405b46a796dbbb77435ec6cd45a366ed9044e60800781917b33c000008c1583c8c4058c8c8e, 0x1bc22c2483c047951a8e50056d1b1a816d78d9f76b9b88d055ebbab2310310ca1c90f28017c3d9440455dbf24fac1171cb69770d4bd2d755f7c6ca96bc5171e619910000581182b079188c8b47f11a35a436ddda0f000023, 0xddae6f76352c90e4b2a346d5ce00c935172b8d7c4005d4ba4ce8d8ddaadc1afab0878646224515dcedf20a64614acc78fa219613a2ac568711303f8a11b7020dc1b3ae4569bc4be5d86421a5d399e9e02d08f9ca6440008e, 0xcb9ab9b8471de5bc1af2640000f35e02305718b46b6702dbb5cdeec6a59232a395724d1b6eeae322d553269597db5b6c3876bd0f0c88006e11c6c6ef2de0e725f0004eaf4b713704c8000248de02c0f35e02305718b46b67, 0x460ae3103cd7805b46b67dda6453ca644ebb89b865cce6e55a8ce5cf0644004d06cf921b6eede40d33764e5000d9e1e6ede40d33764d0000d2dcdeec8780001182b3229e40b03cd7918b46b67ddba57210c4c91951cab46, 0x6f15c997aecbc10d02d25d54ca980004265ecbc002e64ee9dc00357db66232e6dd6e13a9c6323a58001afb9ddab3a80003c0460acc8b8ed5cd1b2a19b68f18b5e0166cfbb46239bc85bb13226400192b2a35769797932000, 0xe2806c455a00126bb7d3d0003782488e0460adc76ae68d950cdebc8886993bbb7c82a982da72567141dc404246464613a6187001bc2301acb64dc4fd7aa328c556654c0001182bd5cd1b2a40d8ab15a1c44c0e4fc8dc0db, 0xd780581182b8c4014c8b8e68f9ef57346c94e093252cb83a972135554d95f3235e311ba43d3703220004708b09208c15b8ed5cd1b2a38dd55af1534157564610ca1c90f2818ad3d7e49f457ad996c5e957b6cab571d53000, 0xdc5b877839c4c800351aa63220f015e4aca844df26ae71bb393265c6b8d8b7972771699000191079af01182b71cd1f3deae71ad1b256557054b351a64cb8d71b138cde5bc393b5ed22a98007846a6d65bf878d229900003c, 0xe02dc0fe0000460ae0de5c3f8d73797277167f000489d7808c15b5168d9e3648379a1395b3b9bc6aebdab698cb87f1ae6f2de1b85ce38c000a9a44991079af00b023057a8d3235168d9e3648379a0d9dcde3575f971ae362, 0x6397c48a0000920581182b079af0c8aa63f8d4bc4635ca8d188a6c906f019a844682af5dd5918438fc972b049770d56bb1cbe20f0002a63220f35e0160572253238cc95951ab91383d9ef5738d705b3b6d9fcf0819bb2aa1, 0x6fc7f36ee5b6aa9900038b6e9b54fe000046d49d7e35c91e2bc4016057b25a86d0dd9bb5c9114323aeb28406e20450006dd07908b6b06cd776bdba5c1322000363980d800024ec988d055ebbab230871f92e56092ee1aad7, 0xc7f089afebbde6dc932000f148db64b50da1bb376b9246c001c6b46d9cdf9bfe92cb7089b9734de68d80078a046d481e02bc918d5d791471ad1b672648446451b37fc4b96dba372de645000023056d19c683ca43aa9c00e2, 0xe38f4ae09fc0008d8c8d533220011b03c0fc453c50236a405815edd3221b31fb5168199f2deced24e00712de3f9b24c88000781f88a0236a405815a364c97056f6c971ad1b676676fe8d8000236a59641e07ef14d5f33b51, 0xac11d2146de2ae0ebd6aef49bb35c41e83c0011405608cc8d2146de281e0165bdb25c6b46d9cdff2d9956e8d73c6995001e2aa9edd3f8d71079956ece76496b646c0000b023057bcb7820f73970778b6041e001aa83c, 0xd9dcaeed32a0000b023057d95d2002d47e1c33275227ba60f370e02644000160460ace05c14ea60bb2802f0e19889ee983cdc380982001e11a9b570f5b71ae6e96cee57769820000581182bf14450c899541ed4cc1114, 0xd1d06c020040000083d35c3040008a02305748490182cb883fb2ba4836dc0018030000ac11d213059734a35cd7464779362c6b9ec89a0f0000f1af275ddf705ba1910000f00b182322d4c3d782d601e1ae195dd3e35ba182, 0x7800c3f236cb805815a6454c44df2692e04e3764914000d4c3d7840460afc3b3ec638fd50f66dead01a4f35b21dcfb8aa6001dd71faa1000d4f893590d9b6932000304011a9b5c8444b0ce635cf644d1b0000460acbfb40, 0x41e1e328b596a2f9330b5700600015803228620c119b67c01011b4771c0f00b07e4c8f9349702681ba737b7246c0000180405608da383ccb992d0787e46c4500002b33608c0141b3100100003c0061f88a00200800c00114, 0xa08c15c6202d9ef4536dd1ae0cc448edb61e83c370725ba74f27546c0001182b0071880b11371da348a38fddadb5cae4841e000018050460ae310167801e0ca91400008c1580371cd1ccd8042286219f784ed5d991b521, 0x41f0783c35268fe2257e8dddadb5cae480f000015823a4200c02c620780591b114d1a622470780f5705b86e9f1add03c0007066236d8786ac1e00002b04748401c6202c451c7eed6dae6dcaeaadd9921a034bcf045000003, 0xb1d449d323b2a6756005495c683c0066ece4dc8c400068e66f2e3842583d88a0000060141e0160460ac3c07ed4a451a399b706623206dbed4d45abf66cc21e000462d1a9e768352ddadb5cae482280001182b0071880b521, 0x7661582b0001163784704905600c1e07e0471883c6a5229a4d3cb526818ff46816da1bb5b6e486adb75be06c5613ab37385daa4b0c4625f10016226838a2bbb479b46eebf1f90f18090358529086e9c9dc5461fc438828c2, 0x922383c02305600e3103c02c1fb52914d1a9e749ed06a4d0376e3f6db921ab6dd0d8df1584eac4a6209666e70bb5507c4682aeac8c40c432872438889410a5f90fe21c4146b48896c88d13056ae85ea212ce1a54d81e000, 0x61e01e07ecb80175d4c133800c000780fd97015823079484018058c4059b8191dc4d9fb868d336fc7b304bcd80140002b0460f2908780071880b35268fa35a86d0dd9bb5b6ebaca1921a0392d9daab6ecbe3f81f8000de, 0x8e00f3b9f66ee2fc48a00074800db2e826ed8cfbae79a420581e37c6b5d9b34078d1adb63807eee7dc5f8c1e701b5f69b6f20a003796f06de1f80019b708fc4a00780000232683c0000232481600000f793636c1bc402800, 0x63a195722b2545159fed9664a776f5275000dc562a36000c9cf99f300037847049006d6a234157568650e4879400be1eca2b7b0a44c10721c2286b4b63f8e80d74827d44c907800934844fe000cd0e45abedd322001d2351, 0x6f2a995300001036acb2a600022c6f08e006d68f9a364ea5260240d5209c93ccbaa8c41c87110904068880006f2440880001b4440880002f943ecb1102200014c8814f20000415f8610c6083ce2f8fc9fe14f1b63c1d4c5b, 0x6cba974137600b8cc8291041e41400008d4e83c0008b3d6239d23c0380dd801b65d4bdd5c268d6da4533435a6af2636eee8323baf4df73ee2fc7b364e41e7cd1b1104ea3fca4c0481aa4139279975518872a690406888000, 0x79a359d014e854d560ac257ec7e62345f3172d4fc8001dcee5aa800691e2324b54db3b75c7afc0007c5a1649730d6b6eeb4cfadfa4795f8205f1e76090ca3c1f1c0278648d01a1a7d0a4d58d874ea001c7b99cbe44000003, 0x3b46f9434c08686913fd51456000f8e49776fc22325682af8460bc57dceac4500e3ed09d2843047c29d1aac47e4f2dd91d039c7e515aed5eeb4d2c0bd7fced4b7932c5517195155b024c80015f776958073bd796f15e31f4, 0x1e0f8e013c377c48d01a1b7d0a4ec3ab1d05e2f6b6d86e8440001f126457e18431820f38be433c930ca2ac0d3ec3d21c8891223c1f93b21b0bfdf3c177b0951e54111b67c949c5b74dd3d9eba80d2ac8c02037ab61ddb133, 0xc70e373e6ccd0c4c9beb7f6b5b676ee4971ed4360932000e376664ad70d0da0e74691b05cbb50c924c8001f1e00d23c4649ceda9db3e7cd99b35a16772219d53aeb8f0d9673537e6b0bf36eeb6c6a4c8afc102f8f3915865, 0x6fd4dea1e59f0ee1fb36f5013dc5ae773de79c550b656bba3321b4f699b9888000d4fc01b3e7cd98d23c4676220d0f3bb4269db2f451326cc4400038de019f366638265bfb413485f9e233b37fc92d0f30b5471fad099000, 0x18d499203000dfbbfe59db5b71bb387de7b9dc9ee97390663293200192f1c3666b7e2724b53db6dfaa1e59db5b73c3b87ecdbd404b5cde7b9dc9ee973906632809001a9f3e6cce00d9c8864bc70e3db335bde9b6f24db7, 0x8205f2183ce8628ac328f00cf01dfe3e3804f0dd83be4f6526020f52388a490a321a694e22bb43ee30a953a61ad00101800ebe57e18431820f38be4338651562b40d3ec3d21c8f07e4361f3bd81b6b162db33674b470aa2b, 0xd4ad8338b42dab99daba75000d4436e78c81965a1b6570fa3373b4c4060036667c2200277b2c2cb9e0b24edb406df9b322bc881b499648264001b3365d4ad59abedc456000f8e49db6dfb6d6dc4061b5a1673ce2e1faf95f, 0x8c0fc97caef4b0c999762a5fe000afc1076e5f2182fc1e02504606580af612a1f61e8fc82600f74c36cc0160980f54d4aff0007c6083ce2be5f1f1c0278648d14a317d1e317e000cb902f46a757029d400203c899cdb2b63, 0x4eadc17fb7e8e3967796f00dad09ce6f1ec592b343748178d3223604ea001b8649cf9ad554366816d93c4e66dbbbc5a1387c6bbcb787277a99f5b2e3f6a39a253b915ffb257f8005feeee2325682af5df08c178afb9d580e, 0x47cec87e8d6243244c58003e2d0b3c32aca4dd3253a5776fc22325682af8460bc57dceae2f9f684f0c11ac3d4ae741ff18b1e662c0006dc959a1ba2ffc68d81950009e2e6733edc6a4d4f222ff0004cb6667c22002753e49, 0xce3b9d09b656b599d01bfac8062c00342ce3909c4360cfb911ba06dca4ca8003708e3bc778727316e61ad67d258dd35937eec462c001f1317965ccb7e6b199b6ee686a98fda8ba5776fc2232567c2f15f745f146038fb250, 0x980f54d484c000eee2325682af5df08c178afb9d5a9e01d181f92f94b0c999762a6bc0033c640686d5366e63684ca800275265b333e110013a9cc5b9ce1ae1f782c2cb8e6605e5965462c00009317971ccc0b655965c3ef3, 0xd66d78afc33820edcbe43079d0c4260f00cf01dfe3e38050c9e1bb077c9eca4c041ea364e68d34a618d38c45768be5778c274c30ce5dc68689e9c60002bf0c0be4100cb015ec2548647d87a091112fc82600f74c36cc0160, 0x74a000b24df7a4000b249574a000f895f8610c6083ce2f8ede19e7c1e019e03bfc7c700a193c3760ef93d94980848c7a8d939a34d298630fa9c622bb45f2309d30c3397001fac34848358dc27a7ab718ca0394e69cc001f1, 0x1ace80a72f7ae38a8b8b55000e65cc38ccf8d68afc33820ede183ce8629cc32c1780af612a3ca78e1321945509c7da1cbf28b713dd327ed0aec86d9623001fcf93357e6ed9d2a86bc2f1c004562bf0c0be0e50b4e95e90ad, 0xc85949b5b8c78eeedf844682af5df08c17dceacfb4274a10c053aa07e4eca1ea51468839698bd8b90bd162af299092c7b2426076daa93200057ddd80e77afca0aa5678af19e59f479ad55ed42d88d0aa12c288468d47aa58, 0xcf04c80065cc96dc1b2376e4e4c800110d4f9f3660094ea62c992036b7971b8471012001c3e8d71597339ee9ce2e6595785406000f898b4ea4cb6667c22002753ef258597339ee973302d01b2a695b5f46f85ddda71cc35a, 0x336e3746ea871edb4c5a03001bb79036bdd862c000080124c800110d4f9f366009d9bb2c9968d3162fda0e780120031c6446cba977fe736e03db7918b001b35b3789d159ec9940b6b7bda9be49db6d71c96e77119cda88bf, 0x544c759bd806540022200d2bc57e18431820f38be441866d49a8e44ba908609404e9e6ec949d7018fc9fe14f1b63c028c58752cf58e9800cbce813ada76c1fc69a86c370d0b2a5d0649d4005499500c819000748f00e0132, 0xa269d4000491bc7ac458036cb48752e79c66db9baa756546842da720e89e559bb89a701083cb391630a420f774d19a77424088e307b8006f2e31c60000380f700b8c0007799532a001041e715f86019602bd88acfca2d8db, 0xbec4140008e116378f5ba478070001b65d4ba09bb005cf38cc82a03709a35c7b6dddbbaf9018b8e1bb32564e7278f5ad0169319c87bc157aeead0ca1c9416f58ad3d7e441e5b1fc4eb0d4bd0dc664ce561acec103dc000ee, 0xd4ba09bb005c67dd5d21c07803dc82f66718f1f46bda0f03dc0044e7a5a9ded00067f937c43d2001809b6eeddd7c80c5c70dd9929c9b91dbaf1c0008ee0f055ebbab433281f94b686a5e988332672b0d48acec10e3000008, 0xd70e65f380073b9c1b9b5fcf6fe80063ed3cd97506866d6fa0006f273bbc64967b6b0d7f1f69e6cad53506626d6e4f5bbe7000d91b37896b9bc4c140bd7bad1ea373647ae1f2000006d9752e826ec0147bb701ee00001b65, 0xd82929ddbf088c95a0abd77c2305e2bee756f985000e3ed8e613a508611811f2357e4eca1ea573a045d840d64b02f48fbfe946cecd473c9898c0bb0d5001b3765b4117e4433e6ccc93949f3ac27d0feb9de82dfda19ad6d7, 0xd398fdab639a6e195dd8f0866ede289ac786ef9e41cd4e29faabbe8001b9f74e58727927296704954ff6beb76c2dab453e7000d61efa4a0007c48868dd9bb2da08bf013a9f3e6cc7ce355b86f273a3db78e3ed3cd975034f, 0x7643f9d8aef1acb4d4ac5ca5cabc63df97f4000f8b526ad4df24758776fc2232567c2f15f73ab7cc280071f64a11811f0a7540fc9d9117762bbc6b2e35a647e51c5c6d4abdfd5f9dfd0480035169f93f7334c7f4001a96a5, 0x20e47dfd3cd000039dea56796f15e31f479af85286cdd982488bc977f40032c6f9a2cd073a4407d1561fd35d7d0000f8b52cb0d073a412d159edef8c0a6efebac6fe776fc12b3e178afb9d580e3ec9423023e14e8d5503f2, 0x89e39d722a257c34ef5bf863639c00705735be86095f2f9d2a2ac5681afc9fe02d29e1447a02c8b517227c6d594af0698d47f0eca008f23c0ea2cc22e1e4000e543001c57ddea5678a281f0bee852f2de33ef4a07d11abcd, 0x6a4fa1b2ea5d398fde6e391ce3043295f1e05f2013c3760ef883a2445c47f7dd201e4003828e701c39c00705735a2c790e776445a012507c257c270511e85f2368d41ce00382917804940783ce7c2f622ac5609c3d21b45b, 0x2fc7d1f03b97b235c870cabf2780003586adad48b0003e3b2f66910cf9b31b2ea5d398fde6e391ce3043295f1e05f2013c3760ef883a2445c47f7dd201ce000f8eccd9bb2f7c9101abba5a08bf013a9f3e6e7cb0e4f6c3e7, 0x774000f8c406a5be774b41ce99f1afe596acd608b6dbcc4df76c758776fc12b3e1182f15f73ab774038fb6394a10c11f0a746afc9b53b2d383f86b2e35a6a555045c55f4c4f03cd0003b8af9242c300d2b3c282e7e1d600e, 0x88aed0fb8c2a52e986b400448001a96746d4303246626b0df76ded8eb0f9c001f16d6d4b7cb41776fc12b3e178afb9d5bba01c7d92846047c8d5f936a180ec87f3b11acb4d4ae48cc5171ac37d55fb6f6c531586c0065600, 0x7c2f15f73ab01c7d92846047c29d1aaa07e4ec87f3b15de35969a958b94b9578c7bf239c001f1881be774b41cf8f35f13ba2bf040be43079d0c5f3f590cbc147806780eff1f1c02786ec1df27b2930107aa2423e8bc69a53, 0xc74354000f2d99b3765ef922035774b4117f9f073e49ca4929b5a24dafaddb98e7000e61bfe62448000f88f2d99b3765ef9220357748bf6839d004ea7cf8d4873c40449a2b3de3f7bedaa9bbe2c9f0bb7f6d8eb0eedf8256, 0xc93b55a939dce439c006cbd9a4433e6cc17ed073a765df2355b367b1cfba5ae364dedbca4940b6ed91f27b7fdfdae06a800cf8d9b3de8ac75bb9eff14a6f93e1740bdfdb5f5c6d86ec39c006ccd9bb2f7c9101abba473eee, 0x1e4dac7900070dbbdb86bddfc3c8000d5d97b3404910cf9b3073b8870dbcdfdea0dfed9473800cf996f74b7f6fbb676ec0bd1ba81b2b5a1cfa9724eb51e4d4b2a6726e639c00365dfda09ed52f6e1bc87b0f200196f3e35a, 0x2fc7d1f03b97b202a232851af0a2118531ea3bc6b3a029d5c4b762a0140008867cd99b37658d51cf8eb770f2cb6dfdbeed9dbb02f4e365c6fbf9b5eb21aa000886cdd97b3073e3addc02753e7c710e1b86ef37f7bfdb2e86, 0x5f2bbd2c3fe65c6a0050e70007c5a2f2ac8f949bf393a6f9672438adb1d61ddbf088c95a0abd77c2305e2bee756038fb4278611811abf287a7417caef4b0ff9971a801414c000ee2be4912b4173f0f76018502c2f09d600e, 0x6fedf76cedd81639c0063adddce73e68dd38d971be86686d0429aad1cedfdbee620a600073ed870239c001f168bcab3e537cc7967243547159276c758776fc22325682af5df08c178afb9d580e3ed09e1846046afca1e9d0, 0xe1b9e5b90f200035404910d4f9f36663addc14dc4386df3c3779bfb835bfe25365c879671b8e76d614c0037e6b1ad473800c75bbb3e7390a639f253431dedfa9bed7816e1f6c3fb0a60032c387de5e2f6c40b6b7b6c77800, 0x820f38da43386515a0684e1e83c028bf28dac25712d882ef612a3ca82236edd45b507d3d96b254c2af95954cb7cba5785ed45e0016595f8610c61992b8641387a0f00a31b584ae25b0951e5411b746ec95800dbbad75b354, 0x6d3b9b376826c6d5321e49db6b2cafc33821144be430790f3a1892b876b29178651b3c147806710301c383fc804f0dd83be2930107a90e45c73512a1b4a70728ed987685785601d1852a26898d12b1b87900059657e18431, 0xf5dddbe14a0fb9f81f67642f61794c1830558ce2a649a134336b23c00346b457119f1c56596fce072c6dd6863cb1be4a6cae474e0f20007c746b45710e2b2cb7ecb0d0f3bf65703b773e0f26d6aa156eeed3ce688f391, 0x8600385683648b4ecb4de24d69f021a654316fcb42ef2560d8003b32564ac003bfab84ac0025678b181dd80e7e04ae58043aa354975843000ecc9592b000efeb012b00125c568c79a24f4958dfbd76d0b48ad00014a6912b, 0x26e0d8003e17dc29c60c1584e946232507e0eecfb3b217a8b21243075695d2b571980a781c8430007c75f1977c2fb9d5bf25a7170ad9aa7aeeed283f03ecec85ec2f2991191625678a29c60c1584e9461f4174c511d1f460, 0x36a4781b4c78fa2e8810ad09e7181b0007662b45680077f584568003e2f5c6a910d1b05460bbb7c2fba233ab7e4961974304acf2e139ce76af151a9d07fc941f81f67642f4074605f3a233e20e14ea835f6a72ec65c1b043, 0x6d7af4568003e3b306a809221a35a2e7c0a6e23538f2de7b9e366886cbbe1ce6f1c659232cd37776fc22325682af5df08c178afb9d5892146280071f682f09d284308c08d5f93b287a95d311d022e8397ca5823f11dff32e, 0x15b111db80d4e25788f3e329e36c780941191620745b67a3d432f3a018724b04c0a506a41b0002bf0c218c1079c5f21dc337e43c4a4c0d80b011850515de36433c0276018c7aa53768309d30c34a571a1a27a23c00343372, 0xc6590f1ad3768702f2c413727d1e033bb88d055ebbe1182fb9d59cc01cfc9e34604b0bdd77b2e64d8a81b000d98e20298d501244353e7cd1ad1479632de7b9f2ce48739bc636688d7cd977c0362bf0ce0843b2f90c1e71df, 0x6b6bb5b4eb8d0ad68568003e23061835582b09ce73b5398f85f70a74a30f97bc464599f31a8433babb4b9137b48838de688c7f76ee734a4b596f23b7f15a000298d501244353e7cd98e201b3667f7bcf73c6cd11b15b2b45]
private def c_0_7 : List Nat := [0xa5c41c9e8006fcdfe9be59816e1e0d6d823e001d9bad1e4001f18f00ca7d9d94174c403b3e5248cfe29b30d3634c420abe1182fb9d589239917a23c305a6a8c5ebcb78d0962e3fe8ba8fcaab5515ad49a1345c9394b55ec5, 0xa4919db30335b78d42191f27b96077e4770e69576e722b65c9b2a0eaf474f312247235cf772dd6d77e479000c6b29f1fb4a2e40011f95b2b60032c64770e0673915b30a56c0025682fe8fd64478e92a45495b000d0c63643, 0xdb7b5a0593d000d9b1ae581df91dc39a55db9cb2c9852e5591802dddba4f4001f17c2fb8538c182b09d28c461e0194fb3ab8bcec85ea2c848f2c071cc78c7d217c0984aff97b8d61e51721843d2951811ac174c511c4967c, 0x1c65b213c3014eb4d518bd796f1a12917294944e745c458ff9daa918483caf313d6a4d175595b3064deb29763b62b4000eea4c5d8003b32b656c000ee77f3f8ad8005ee7323067c6cd8d48f84327ad0f2de43ce4d69c3c1a, 0x3ecec807009f143573e6cc5c4320ebe88734b29176c1b307889bcf81692b40bd0d1d833ef78cf000590790f2000605fa0f20007c5f18f00ca7d9d900e82f9f292467f150d469b1a6202b6234157c2305f73ab1247322f43d, 0xc7ed972194a26f53ae80b41bb1dc568000a83bd89a24c9252800141dddaf99bacc5ad7bca0800734b2b60dfa5ac504001f179c4f5cd2ca45d6609e800dddaf99bacc5ad608a09c4a9e4f4001f17c63c20bc11e9ef38be065, 0xa6441f18f00cb05c071f67642b5eb8f22bf0ce081938771122882d29e36c28c054a9154270f4122ff4be430822971e72673e516def33d65b191d344fe9eea034abe2c4726943f376ca1867d4927a788a08179500c81891f, 0x29219dd80f54a6ed0613a6186fd4dc4005ee3586c86387694a1a41c2bd1462278a3270cf1fb65c86d0f23e581df98976b8758a891c8e59c93b6f62b811fc9ea74dc61fe9045827019e0033e6a7013b306ad248cfe29b3036, 0xcf919c568cf6a4d1724eabd8ad6db4eb86fee636e8ad0019f29246723e33c6eb4a6a3a2324b5b6a9b74678006cd96f21e726b4e1e0d6dbdad02c6e800cf94923391f6cd8d5f93ab80a57e1843180e5f07840281b012083ce, 0x1ba000f8b9a7565260215f8210ee02c0d783084be43079cb28780d9e0a8b90da25863662013b00c701d5e81d56c3d48744b90a7d57681a85165affa523cb0900d0006a8e634e679d70da46780006c14f660091ab490886a7, 0x53cf1a4fc5c84f0d6182588c06e86b2f71fcf3167251620ce59753687d8a8050bb1a45b0c2db28e80cc5d800f11d95ddbf04acf5df08c178afb8071f682f0c2300a717aa81dec3d8c30be0095052a531070fe62141ebd0df, 0x7c257c1694f1b6950270917fa1322a8892f90c2089f27bccf5d30dd32f13c349c99a94a09ba209893544a81a000e78978dd000ff0780653ecec8073f2714d169267c4a05ee0811721c29d69a9588d055eb8c11247306e88a, 0x1acb8c61bf5370f567799418d58c5d80015a14c8867cd6c06b776886d6d974301a0019f08805315bb7467e49d6c35404e8d68a0db53ecc734e4760e5bd71b61a1b4a6d2e2954658d059432c81a7e4ff07806501c7d9d90bb, 0x5a64746b45c5234d2f90c617600346b45703965c3ef36bbbc5a1b65c6f90f73d37a49d95e73e12bf0ce1d9df889144d617c8609713f431b92ff201432786ec1df1498090149191d1ea89433c074a7bf5da2bd18512dd31f5, 0x50a4967bbb182eade5c304668d10158c19e000f8836d983540491015ba35a281a703965c3e5868796f3e41ade614e92688d7cd95aee43c6fb569fe84d7a2ed2817b82029d503bb7e0eace63c601c7d9f9235854b8dd92c7, 0xdced0f2d8bb734e4760e63aeba19ad649d6bb5467be12bf0ce22451358f20be27e1de197828f0804f0ddf4b320e8bb7da25a40068003e12bf0c218c338642462a8898723c2e4c0a099044f10dd9a83bc001f14a05ee080a7, 0x86b75a598fe22e35a1f45c620cca17ac38134d05b8ce1ff7a24b8330294b908d073753703b077d4a0500001402ba940a000ca59c1aeb612e42ec001f11aa024880add1ad141b6cca49a9f3e01a7034df2ce4870f06b2c6f3, 0x7c46a8092202b746b4506c14f66524ecb9f00d37e6ff4df2ce5b70f069a1ef3dcfb605db5169f98f609e84a05ee080a7050eedf844682af5c60bab124731e5bf978c280071f684f0c1f927d8c08d4fa3b24a273969a95, 0xc9196f6c343177d61ddc4682af5df08c17dceace63c601cfca302f75de96197326c540cc00345a48e069be4802b0ce2245176e6b12e27e4e355c0d00077711a0abd77c2305f73ab398f18073f28c0bdd77a5865cc9b15015, 0x3b60500067c6cad45a295f8670421dc4476ef22182711779413986580a95048c558acfc9d30db2c060189d2876c6a5434c0ba61685d8002bf0c21884c1e0f8c8f0f15f22ec0001a067b5819800e1ad169267c6fcdfe9be59, 0x34000f8ecc01235692110d4f9f02983615ba35a28140341ab6c0336fee1f6ee72730e4724eb5ddda21a8b6b6ca2edddc4682af5df08c17dceace63c602a03a180a7540fc93eaf7ca08d1072d34b10d62e32e648abf1558f, 0xd1ad140a6a0d4f9f36601a48d9200a95f867111dbc304e30c41991e1e2be40d000888034af41079c57e1817c866f8c1694f1b63c04a4631185262c40e75316d9e8f50cbce86a00c3921a6605283520cc0038a6e01ab93b63, 0x3ec9411abb220e45c87493118000f895f2f99f083c1079d112924334b9145b2d37cb2e1e0d6f3dcfba41b39c6e4d0f2c6706fed447f6b8c7e6b13f0819df55e4191b4820769059442414c00667b34dff9683600035404910, 0x3ba9d0ad000230afc338202b6183ce1e10c432bd80a31562b04e1e90e62dc6d89ea89592be61234e3432d636c970588c0007c4af97c8050c9e1bb077c41f82a1a21dbed12d1d15a000f8bbb7e0959f0bc57dd0a445092, 0x768309d32528689e861bf53710006b67c029a8083bc1843bef66225e0b0397cc4401a57804d248a2d940d682d39a95a2f65d4e14dbf381d6db74462edd71719ad3a758a8a5208b0c93659380ad42454e904e72343f360853, 0x44bbec319231ea41c69a538e4ed0613a6187001fa8d6370f54299302aa5b28ed94160076418810b38351d953b9d3a4400530007c46ac33221a34afc307e501433c0d1b218e1dc10808f38a4c311e2145d84026145f07aa53, 0x1a57ba795f8610c61d8dd2d9697059d70317ae6a1e2176000f8c4401a578afc30863041e7009d98356924334b85f228e7c02844350365035a0b46b45ecba9df90f129301202c0d0a2c28fbbc1843038338d9e0b009d8416, 0x1b63c04a463293162073a98b6cf47ab1d0cbce86a00c57c589511c97501a4274567faec9ef3f3a50cb4d48bb9800ec0c60b1ca3bebf9e2bd63229c51f1686faa803b000034af74f37675c96d6aaaa788df5941de00069c44, 0x80e205fe3e38050c9e1bb077c526020f120e45d1488644bbee071d59075300eb05a191ad1d9535c752429800888034af15f8610c6083ce013b306ad24866970be4518779f00a110d40d940d682d4ba37b2ea70a6f8c1694f, 0x8890ee19e7c0cb015ec2548230c8fb04e1e82462ac56872fc93ec5b74cec9ef2e481436d5f2a22c0600f931d65b4a1d45eb35278a6057f0320e4778690007c6224335066d36e95f8610c6083cea48970be4516cba97b28f0, 0x1aa02746b45d99493b2ea72bf0ce084448a25f21825c79d0c41de48c6adf9233816b039dc52a8c922332a6b80a619602bd88221a6191f609c2462ac56872fca2dbde89f0286dabe544c75968bb076000afc30863041e717c, 0x7e07d9d93e14a045df71cc46b9f08380e78cbdc49365cb3921c3c1a087ba41b1376c6d0e41e70422d471f8430010d73e15533e5b31503992632829eb87034dd61b32c0c1a40035a6afad429800cf8050886a06ca06b416a5, 0x3a0738839174aeb4d2c4357fced62e32e620a44348436fce076eeb6119ae1ad3a71306bb24cc207220eb8b5592e4dc71c831028448d63fd82d240d000766204408001dcefe800810007c460c30776ead2b3cb82b09ce73b5, 0xa49d95fdb5c714e2379043001ba5c46f370daad53cc98160ec001f1029b30048d5a4844353e7cd1ba81a2b65d4ba700d682076eedf84464ad055ebbe1182fb9d5892398f2dfcbc6852038fb4274a10c1f927d46abddd943d, 0x7032f32cef370e068000152bf0ce223b78609c419c3123c3c57c81500035404910d4f9f366524028069b3467f21ba5c46e7076919a2836a6f8d74fc0b6d4a9f5e814000d95b3345c7e10f74a4606ce21b1b436a39c01b000, 0x85f026304017620ef5e83a114066ff03a000f85f70a77760ba0ac274a3119283f03ecec85ea2c848959e2c6001cef600bb12440e40c5fe076000f88962bf0421dafc79c3c04a065099044448dd9a88791178c06c00205b5b, 0x1a78beb39740d2001cf19a086000f8bbb7e11192b4157aef8460bee756731e329e01c7d84c42786029df92355ef0f4e82574b10d5ff32e35d8a80516c2b13081d03a000eed2b3c501cef5e33cb3e8f85283ee7e07d9d90bd, 0x77c526020f11ea8a51940e5f294eccbb4554b4461596896e98ee13118694affd558690917da6b4f572834800888034af15f8610c6084338650347a4558ad0e4784630a2fc96c3d84a8132088dba9313dd3043e9ece96e2e0, 0x6d29c1b000d7b9f1b2e796c6d99a2e35c7fad3b93876e99675c37e6b59241b6f0075b6c34f8806c000f8e496939f1b3345c6be28afc3382064e1dc448a2f20be43079cb1533c310d21946c8f00cf01c31bfc7c7009e1bb0, 0x6b58d324b51558eedf84464ad055ebbe1182fb9d59cc78c28c071f613509d2843014ea49f927d46aeca1e9d020e95d015ac5a6a8e1add61acffa2e31aa5c6d6bd0c698b798ba159bd15f0eb03a0019f1a281a6cd8d5b2ebd, 0x7aef8460bee756731e30a301c7d84d4274a10c053a927e49f51abb287a74083a574056b169aa386b7586b3fe8b8c6a971b5af431a62de62e8566f457c3ac218001f16c6d99b2e3ff15ad9bf65970fbcf78f726e5b6b5c357, 0x182fb9d59cc7f2f185180e3ec26a13a5086029d493f246aeca1e9d020e95d69aa31acffa971b51f53169f1aa04531c460003e2d8db36356cb8ffc54a7dcbad9b937ed71965abb5a70f8d324cbcde2d45563bb7e11192b415, 0x889145e417c860f396800d4cf0c4af1770ca3c033c077f8f8e013c3760ef8a4c041e23d48391c4628aa071f75f294eccbb4580b186159b8967f8f513f3ea35a8c5761f46a67d08c0007c5b1b666cb8fdddbf088c95a0abe1, 0x63f5cf16afb0d2000f88962bf0ce0843b5f8f38780940ca132089f68ab0e4448dd76502a6a1f2440ea3c6231098000f8ec968ad9b46365c7ed27c46e9034d8f1af8ade7b9f78ed6ee4dc9b537edb5ae04615f867040c9c3b, 0x6e8dcb7981a0007c73e68cd92d177481a06c0e8433636cd8d5b2e3fc93e21a488c70edd32ceb86fdb776d84cde01a5ddbf088d055ebbe1182fb9d59cc78c038fb427860fc93ea355eebb61e9d04ae9621abfe65c6bb1516c, 0x70fe29ae6f0de4d91b3345c6b965bf6ddd6cf533eeb86b41301b000013e2b3e366028354886a7d99a3364ec268b8d40a81a6b8d91c56f6de5bc32cc0b6fdb775b3d4d70d682601a0019f364b45dd206b460360741a5ad6b8, 0x1244353e7cd980681b467f119d9a1677cebe1404800d999f0880d503536db30140120db7be7dd5fae1b2b45c6a429c9eddd6ce4653836000027c50141aba9f3e6cc7f6d71c3ef6de5bc205836d5edd1b96bd06c0033e3fb, 0xa43d8804bf1ecde23c381a6cf29ee06c906d11a0abd77570310ca1c90f28017c3d944a785189a7e4bfa5b1b50752ecbd1742b2c9957dee074000ef4c50740022219376fb3f20bec06c00370f2069a06800008012024000d5, 0xd4ba09b80056c2d7f7883a00000db2e33eeb9e47bb66f12d70a03e46ec0eb796f00fc701c33d4d51939f8f66074000470de09200c7bb646cde25ae6f16cb8cfba94030502f3cb7600bbcb7807ed00e19ea64a6b4c8c0b6dd, 0xde6d63246dcd66fa5be72ed0ee438d6c8316259a1367d98821bd8b400112b3464a68ba370108c12c0021e18b11800379b51e9605b386d8a7ee667288600192b5bb516b005834800006d69abed509800001b65075aeb40b66, 0x39da1648176000046ac1680000411610c00001b65c67a05b36a56c2d7c26069075bcf41086cb62d00b6d5a428adab6487d2d4b0f72e265a1dbd8c4d1ad9c34800006d9740b66d4ba0b3cb616be1331983a0d221b2dd2f, 0x17a00001b65d02d9b5286910dacf243616be1301d6f3d059e719d2f7d3cbb438bd02cdf1c80b4e342ef640bb0000e801b65d02d9b52b5fde7a0834886c90fa797687cf34bdb084cc67485a48b4e342ef640bd0000205d8bb, 0xd059e697b63c958cc0b6706b192359f2e6f9a1dc871ad91bb5a1367d982d1040963c22580003a006d9719b5102cd6ba1b606dfbcc5d800006d9740b66d05a941d6336c2d7c2606910c2ef2db5117b39774f850d200004652, 0x7400db2e816cda94348bb12cd69ab8169319cb39b520d200001b65d02d9b52869177a081d65b6c6d804b5211cad61ab6d512c00379e48db8fa797352c3da1c9937b189a35b38e50000e801b65d02d9b5286917796db06f3, 0x5f23c80000823c3c8000080660cc000086bc3bc003673dadb775e871ca0003483a006d97198536b4d5c0b6db9319cda9788ce4dcc4b6f3099b5b410cfeb033c0007119e33c00366f13e136b35c6c9bc44b00001014c29800, 0xecde2330e5c6f63e800679cb7bcdc30e5dce3cb4de8ad0e0cf648f700196dc96677d2d2c79000a439e72def370da0872e8dd39b9f438331abb21c96dcccedef0f0ef0000206a8d50003be223b7c820cc79033000124790f1, 0xa423be4c5af12ce67c1682cce395a968d264dec77800006d9690e79cb60eb79b866c7bc725069c67dd477b66013e247bebd1f43f0c5b9b6d5b9877800ee7b43b8e5c7e2d4fb36611f80032de4adcf868796c9ddbdcfb8bf1, 0xdce3c801b65cf396f79b860d23ddb368dd380cf43ec806600001b651f8d9b4de8ad0ee3b648fc001a374e38ed0fb207e0001de05867e5b6c01a41d0036cb6bc4b782d05a35c18336f63547d00007433f2db60de61a401b65, 0x21c2286b4b64472ee1a8f72f4c49640faa7c5b08d476102634850000112df0e0fa0001ed518f7000e6db56e61e400077816006d973c8cfcb60e9b06f370d92b738fa1e43f019e82c34025adec9d91d532e67768a0cc0003a, 0x25e0006d0083bd32c8f80064e4cc8f00001077a5a916000c9c22845000378470493d633c1983a1de05801b650d396db06f31cba09ade5cc95af5b18f2316d2330e776cde26234157aeeac8c21943921e5029e852fc96d907, 0x21c309d30c39dd001bc4341acbb4dc13f9f45048d23f4e142d4b033000022dd941000b992f93f00005b253d31b71554c438e1513044872ae4bf5d30453700a9bc1165d847a1a11f4fe4bc99dbe27a000f89b9266000f89d3, 0xd7ba09b9b5bde7b61ce74b19e000458de11c124f586907400db2e3319f92b2db636c1bcc77816ce00cc72ebdd04d99adf89cb9ad07918b6919df3090a88864cd813d7e43c60240d614b6d484373429c9693b897551a69907, 0x88d055ebbab2308650e48753d17df91211fa2946b4bb922c99892db1f42ec0006907400db2e330662ec678ef214d81b7ef306600001b65c66d440b35a075b6374b5b695a70850006cedb6380ef00000db2e336a2059ad03a, 0x2381b44682af5dd5a19439281f94b69763de1a97a64cc69962af57582c9e800d37a69b50cf000238248036ca0cf52b66d43a003483acf38cda8b4102cd69ade5cdb0dbf6a6f36f8dd1b9809d703be33ca7cecd2b64836, 0x6b405a90b490124ff0cb91da6b36234157aeeac8c21c53cfc9804bb64ccd10593f0001240b443ee7dc5f8f66f1197205f8427f11a0abd77564610e29eebefc9804bb64ccd10593f0000d966ec9db4df49f80027a024cd93d, 0x1760cf400696e8dcf256556b4ea80b6b46a42cb2c94a0001a401b65067a0352b6694fa873c93d27ee1b43ec927e00001b65067a003483ade64fdb993f000124348036ca0cf406a56cd29c5dea10758cfbae79de7bc1ba64a, 0x6e792b2aef06b405a90b49f1002621f66ee6fc7b89580004fc5d8036ca0cf52b66d43a003483ac67dd73cb86d9252b739506d5c507e6ed013dcfb8bf1ecd9dda2e5c6b702dc0cbc2b000378ef3738540000036cb9e5c3363, 0xd5e52800158d0e56000003de6dd1b9e4acaad680b41fda1bb23536a2b00005d8036ca0cf52b66d001a41d4a727e56343e1ac95955ad61902cb869097d0124fc0013f0d200db2833d01a95b34a7177a841d633eea56379b74, 0x700024d1ce2f60025bc272ee000476b9013db2234157aeead0ca1c940fca5b4bb1ef0d4bd32e634cd9642bac1c5d800655d5e0dd6f1760120dc00754ceed15a768a2ec00345714737b98b9000006d973cb86067a01ba14a, 0x7aeeac8c40c43287243ca005f28ade9777e50bc8390e11435a5b18e3e85ed11cbb1ef0d5d017a9ccb5d8d2c8a7c2e4680fbbd80e2440100dc1ae96ce4926554c28e633569c9b810000020ef4c03340024d1bc30a0005a838, 0x5d97787630f0bf2b80be04510a3705d3e1cc5c06447badc0f4dc80073c5c0b800016a05c0b8006e2588d2800084c749b8003bc03c078005cca04370001bc1244708b3d60cf448036cba9404ea1dda5d9b3680cf38ce23415, 0x9c2074080006f26f8df0001b4022ca1be000a64210590b2000f89fa3780002488b3d637801b65067a8752c44d9e64f44869d00d9867e79c66f4cf614f1b632c274558aca621c70a89967c07c0826ec9627ba637069751378, 0xee7dc752b662e42ef50e79012fc7b36777d2d0b4481088864cd806ed9e6e5f90f129301206b0a3eea421ba725a4ee20b4ba5a841c870c275ce9861c006f0358dc4fa1d83407dd4f3b3448931bc3ff39e8eda92aa2cc2c9be, 0x4fc01b650d20cf406a56cc33c5d83a2b004379b74c95955ad2de02c0400003a0d200db2833d002ef52b6619e4fcac363cf2e18a50f22e40dc082f4a42040000de092238f583a2a01a401b6327ed9419e801e5bb719f75, 0x2cd4b3937333d4fdabade19ee44198000100040080007400db2869067a974036617633c0865bce6d680b5216a5e2004e7267d19db999ed68c39c8ade02000001b65067a003483a27e04072b673dadb779f20dd8dce35010, 0x6e7b59870330000cc083a4781ae8e003a006d9719b6d06f1c3906ecdd796f39b5a78e059a96ed72702f390696e60cc0035ac7bb55b0869001c1b0165c06e000083a4781ae8e003a006d9719801d04d9a05e5cdb1ad1ad33c, 0x214000a0771ee63ec0001020a0cf5d1c007400db2e79de7b9dc336a1f883d9fe8dd92d9b43e9b1a0000083a4781ae81d0036cb9e72e40bd05a3501b7b176000086ba3800e801b6506642b2de736b44140b5216a483f3917d, 0xd0fbcdb9f4606e000018336c6040e003a6cb9e7198bb20a3409fb746a2d07a5ea8dcacfda56c917600019810748f035d1c007400db2e33eea417b30d06c0dd352e4a6ccd6a5381669348507bf11f702e2190a27e00343e19, 0xe8c2ec00033381bcc79720887baf438bb000dd1b96f3074003830336919701980001004019800bed9172e38f02000001b65074041d21c0d74f0019b631760dc00e826e902c7965c316415a4001000701b6837ddbc83766eb, 0x9d140cab15800118b3f20f27e528000087a44fc000036b4e4dc881621ed4b390f2001b63a63937239c8878d0000e6db56ec19e00019ba4780700008036cad8c1d6bc06e2edb0373d4ad9a05f1519f971ad0166a0b7b7636a, 0x41627000003748f02058162944175e4512b0f4e2609c49a270000491bc22dd23c0358dd5b70036cb02f52b56c94d3331016d78005f90f1809035852ef600a421b9a14e49e5dc54624641c7f4b31852128688312a54d4b418, 0x6cad9b528056c2d7f789580019cf38b4c1a00005d833748f0001b6513997339c0b8e19004e0000920cf906ecdd62ef746bc748f0001b6520a34205ea5c7a3ca4e6d7e86058a509c88d055ebbab230871f92ef6012ed93334, 0x4f2ee2a34d320f2cc61484a1ae994dcee1f3090e204438c6f000379c06718001f13dc710000de09222dbab6e006d85e994f1b76486584e8aca638532ab3f0209bb375c8832dcdec1f2110129b93780006d1de9ac6e400003, 0xec8d4882ba4780702234157aeeac8c40c43287243ca0b7a739f92ef85e3f86b18e3e888e5da2686b4d27340964cc41990b719d6db0324016e0003dac439c000248de11600db09586dcdd4de3f21e301206b0a5210dcd0a72, 0xd21a4000de09223b76f20dd8701b98d0de7badd23c0006d963834ccb18f9c9ed88178f5b0b56ce0d48a51bc88d055ebbab2308650e4879402ddf92ef1fc35a5b22397689a1a97a64ccc961a0ba683385b8001163782488e, 0xce702f200b71a00005bb5116e000040b782af84609cc7dc48a13c3073e29cfca513a0e89ff19f16e0000415f8210ee20bce526ac55c848b0e2dc006eddd6da44e0001760cce0003d7833f906ebdda2737637316f96dc9896, 0xc9d1514a000a64380700007ae220167a653d4c3cf871c2acfad8e9ee985dd4954cb70681c3a964f0003272783400037158c2ec00001748701e00331761a44e39b19fbb06834ec90301caed8dba1b03480000200db2e5c, 0x2b37a2be1d6068000458de09223801b656afa95b335a02de23b2b5200311341993d1f145776cf278fc878c0481ac29484373429c9dc07029441c614a854ce98de159187002553781ac6e2748c6a9352c1a034000dc5249bc, 0x725bb09e0001163782488e00200db2b5a0d805b6ef886a1b41a9357ecbbb04e6a5724301b36dacc78d01a44682af5dd5c0c432872438889400be1eca2134c569ebf220e35a5b2231ef0d69717a33ec69880c67d55eaf3174, 0x2780033f060336440e98000104408800000200e05b5bf14b840b766690d43b509cdd8027866d22e800034801006d941a6d8074dcb79b60d4b8d33d366278d39a168a27800001b66068005b2e3f16f99f3bb488ce2735b39b, 0x820f38afc300cb015ec4567e516c6daa263ac96bf1df0007c5ddbf07c2fb8e608a8521ccfb25046aec88390e1fd220ee800db9b68361d600000401b65d4b9005be736e4d83799740001a40093c2e874db389c69ce55b6e48, 0x3dc00100871b387a0001f1424774001dd2bf0421dc412f8ac4241e880901606c211e0841024027603f88390ea24120001dd888034af15f8610c6083ce2f8fc9fe14f1b63c2073a98b6c4d8e9dfe9eb694a2a23af798f4000, 0x16f8fc246897a67b0a78db8ab15a2659f26e569929b8b91831bc29a5d981aef3313ea0006f08e09222c01b666ca0045be3f6d311a0abab432872438889416f5f91071fc438398d696c815118f7a731fcbd2ab5487750b1e8, 0x22ddb37893ace574535b02cd971fb44013dabb365d138d9f4db692edb6dbf6ad3dd11341e8f0dc7d5f940481aa40d0a720e99fc838fe21d44904c3a54c07cf700011600db3789889b3c00e83816759adedbd14df80b365, 0x3f4faae457b3fc798219285d359cfa8006e27f8ff000564c96f39fe0007786d0089aa7e8000de11c22c00e8fd0600e058b7cbad99b2e3f6b605a0240d52068539074cfe41c7f10ea248261d2a603e7d4000de11c22c01c0b, 0x90e222503f220e3f8870731ad2d9118f79105e83cac89194f88d8480002d43c87900022cf5849006d99b280116f8fe059d66b605b6df890f5a0f479f57e416ca78dbb251594c3cf87113044899b3e56992adae9ee98dc062, 0x22a56c0034b69bb18ba0000100500a000879bb7906ec6984f0000de09223834801006d949e65c2e8d9a05b5bf13b6c0b1d672a2734de8a6ceda4bb37ed5a0eb398b7cf19bf1f848689a2404f6aecc7b8fac4682aead0ca1c, 0xdb33656b6059a8e3f279e24bb714e05a24fa8006cde24bb38e3dc5d80034c69fb18f70001bc124471eb756fc911a1cb7a8150cc159412da438d61fc0be1eb51cdf9e357b01028d0f671743514f8843d1c50858add1c, 0xc9c439ff000dc55e1fe00000dad8166a39e1b3365c7e4f3c4f6c3ea1b4fa80011c37801e5c6b6059a8e786ccd971f93c0d3343c4c0b0f412000c157aeead0cca07e441e5b0f786a5e98d33659056cfa86d658aeb0715b, 0xc083742d3ea01e0006f1eb006f4cf614f1b632e2a80f26f13f0853e1d803c000de11c124459eb6a39bdf90f1809035851a14e4ee03a0fe184e9861c006f0358dc4fa2108080c085a7080c8aa0400015dde20300015d47202, 0x11c124459eb6a39bdf90f1809035851a14e4ee03a0fe184e9861c006f0358dc4fa2108080c0851ba80c8aa040003baa08dd00022c01b65d36059a8e3fcf197000a047a653c6d80f8acf3e26099b3e4dcad2a537018ae41be, 0x74d000120007a605c124ae0480005a82404800193b711b5b7c708000843842f800006d99b2e5c6b6059a8e3fcf05d3c4c44d9e64e0587af0800407a047a653c6d8178ab15a2659f26f2b8dc5b96f1a257605fbbc03c000de, 0x2b7110c99b00ddb3cfaeaf602051a1974ed5b3b4df663fc7ff2eb7ddb803c8385f4e50354c3dce14fc96d0c8b3e36ea7dc82b4c08f4de61c2090078001161246f08e54ab04df0247e43c60240d614c014827277140c611dc, 0xe72d902c809770d4bd15b2ecce1962c8575608078003e2878bb0003e289cad8006a39e09e67a7c41b757f6c0da001a88bfcf03840013c685ab4bb0240001246f08b007971ad8166a39e1b3365c7e4f034cd0817e2424001, 0x6cf92801b66f13973c265467d9ddb69ed013b039061db20df81200011c37801e5c6b6059b3789f0902c240696cad473c63f9a04f0078241c3a2b8169272ad2df106ddb9b6b4d6af88d055ebbab432872505bd134471f90fe, 0x6f2825048001b56650480064e8c9020007a653c6dc56871130ee0a414367d9d33374c6e0d9ccf3eb60ca3947000c9ca3947000dc5689f500077bb09dc000d35a4e9b37c0006206dc3a1b40043c685a28368000d212007e55, 0x8188650e487941d7df930414b2d983cbb7fece0bc20c01e0025be30418000458de11c124f9a3628efc878c0481ac28fbb04520685392d27708126992123830904ba641830e774008683594152ab9ac1ca38006e293d06000, 0xdbab7867b91d3651c00366c6b19c77e770da000078480d200da90166b4d6f256b88cf3433b024000238248036cde24240696cb97205b5bf0805807e73c95955b1b670481b73c3e937dbb1c9eed32bb68a3c4682af5dd5918, 0x6a23bc0b1d36b5ae0120000901a401b656cc03c1263f0da5e1a88166b4d6f5c00f00000db3635f1392b3bb5a690059a86ec2f1e119f393013b48bc00069000dad0166a1bb1b29476aee4e21f8fcf4d1dbfeaf2f00000b192, 0x3da3bdafb61e41baf31e70dd9d62234157aeead0ca1c9416f4504297e441e59cb63f92ee1ac842f4c999915b3baabd61d814200002400f0da00db2ea50d2ac36c6b71cad8379a0e00074f5c06d00003c24069006d971ae3f, 0x664c4157ac3c0c8400008e04800db280fd4a1203486d8a8839083586ac05b6df5888d055ebbab432872503f296d2ed134352f4cd19231055eb0f0320e0002386f02441c03c348480db151b38036cba9400eb7db996672b6d, 0x4340024d1ba374000f588e7aeeadf94356208710cc1594063a734b62f521fb2e061d2c529845d162328b1db34340024d1632c6000ef447430000f5a62424003c41d34208440008eeb1055ebbab433281f94b644d0d4bd324, 0x86d915d7b5c720e40003e2720e4000b9d74530a1b0008486f04911c00dad016f11d95abedb0a7055ebbab8188650e487431282de9777e441c7f2e396c638fe22686a5ea73324620abd0d29649141f0252d374c5c58dd1, 0x735291100011c7ae220ea2e6c52abceb4c232871db343c000248de11c7ae22351cddd94ac0037a67b0a78db81b1562b29879f132b91372b513d7274f37034dbc2ec86872075173aae986e75b0cb4316759c8000368750ea, 0x5dd904e43f21e301206b0a3eea40d0a724f2b49dc41690d34c838fe18434dd34721873ba00378848359719b843c8882a96acb53b5b69eddd63c81200088886ee896a4c3554b50000845a8b5000084a642a8550011fa549d5, 0xd209325654ceed69abb4802db6e4c211ce5b58a3b5f0480000780341cd680b7880499fa3133f2200900008b0927ac6f08e006d9407ea5048839ab8696b405b6da11dacd7f6eed06a1bb3c476593014c00a1a888edcf9c51, 0x976c49930fa2d4000211cf2d4000120036ca03f528480d39731c6401e4d9e683511df1c1f5eb772a51c000036ca03f528480d20932e638c80d9c790ef8e1921ca82400000f39e4a6c6d81ad357daa3c8000036ca03f52848, 0xd38078248959fb451587084420f02400000da90166b4d38078016c9e2dade6bd70d204e02400000c3484801e090a3b4e6a4059ad64a0dad9f906ebddb1c37663d6b1adcb500f000124b544682af5dd5918438819f92ef, 0x139c8375eed8e1bb325654ceee4dad3916edb6f6eee07181a40000f00200da735202cd6812602139c8375eedc95bb09e0488e00900000302cd69b2e74c7c1235e37600be2f1eb58daed8db067009000001b708ce5631e848, 0x9001b65c918d72a395724d981a6a5cb72601a000dd800db2b92cb399dceb57dc3a97c59c8000004018b76a2059ad6b80dad6ca380004803c01b65c041a5cdb6ddd99231ab926ccd63528169d5261a8e720d200000803]
private def c_0_8 : List Nat := [0xc9c969c8000dc1616a868c5e0000036b4e4dc8edbdbae30a380004800434947ceed20e409ce41baf76e4a2f1bb1c8b933a7b74348007360900780339073dad66772ad635b63519e7200000f048e6ce46ec068648679cf, 0x90c30a1bc84a1ae994dcee8003e6121ef0887183780011609034e75691bb775b756dd1440089c01e00db2e3f2b0d9b906ec28e1b5b86bcd4a5fe06bcf8711303ff0e654fc9d324d39082a590f90de098dc86f0002d43786f, 0x20e3fa598d696c7f114484364348f4c78af26403780009222c6f08e0481a73ab48e41bb37680113803c01b65c7e56375947c94d31b36a50da5fdb83c0719af2c4e596ad961b73750de6842da724f2ace283b89a701083cb3, 0xd9c0f4001f14acf15f0bee46a941ddc2920f25cdc8001bc124470240d39d5a4720dd9bb40089c01e00db2e3f2b1baca3e4a698d9b5286d2fedc1e038cd796272cb56cb012037c157568650e4879400be1eca2b7b0a45027d, 0x699a972cb56cb0006233ab43287243dbd852280838fe966358fe2289084348a9dd3732080e03d7cc0ec0e0009340f41e8001dc57c924034acf08b0c173f0eb00717e3e8ee4283e050a02e230d7850192123f77460f81e83f, 0x6cad9b5297f0030342729879ef721c70a8981ff8732a7e4c1ba7d9f74c934e41bba9869624d559643141dbf3aac0f45883e027420dc8003e26fc1f0005cc90c1e8005b474bc383b0003782488e3d622c01b666ca561c2693, 0x21e5e1c26930de072221b48a2db9bab773726842da724f2ace283b8145010919071fd2ce430c286f21286ba612a54c61c0037f3a1bc0d63466acdc4f7a0a4540e0002c9318df800532288510001167ac2488e888bba28803, 0x8a0ee2020f120e3f8874861850de8950b74c7551d9538015257186d000cfccd910090000458de11c124f58036ca09034e3f6cda973ab482b05fc07801139c8375eeddd851f2506d698dc0241c0781af1c6589cb39b9ab687, 0xc90d601a01601e561b86bc381a94bf801889a0f47c515dc1b606c5679f0e22607f1421bdf93a6366720dd8db95c4dcad32528f738368005cc9b4a38003bc77c3780011637847049003a3f41c44006d95b36a50b6f4d392b3, 0x6cc561a46a5038e6f76048cfcdc1b69c0c91af0603589d40581a06d88cf5dd59188188650e487110f41f90fe21c35a46e5844689a1ad310ad5d19caaebd34d86901c00022c0e0240d39d5a439bdd800db2e3f6cc1233f36d, 0x591bb01224bb6a996dc034962573445e4094bcafc5cb0ac0d00049a2d2158001de010120250007661202400071a240d44c00900005a84a068001b836d381af1b5824001268110220003782488e01e00401b650481a71fe75, 0x4243784704911603cac01c006d9b1c370380d9752b9b00311a0abd77564620621943921c442189400be1eca2b7b0a5f927d15ec1217a2c20e43971cb631c7d0fe4bb86b208bd19f9cd0259c339b8f1d8b59533217b0112a9, 0xe2223dc20909bc3313c04804c000040877e111a0abe1182eace63ee2443c213a50860e7c53a513a048d2bba27fc67c2404800057e0843b882f395e087dfa21c00164948330000e619989c480003e2714368005cc93034800, 0xc70dc0e0365d4ae6c65c0d09d1562b298b88f3dee438e15c2e2607f1421bdf944f5c87cba7d9f810e98dc1b3390828dd8db1a6696dcc496f12bab913764afcd761470d21baf5434dd80e4120b98f040a3e826a221b744504, 0x361bb012175b6ac62dc1f0b08573445e4e22bcab51a70de21c130006f221c438000117f44380073c55c378002c81b436800302664368002c81a434800302508348000923784588e3d603cac03436800747e8388807001b66, 0x11c12445b9b03803c008036cad98ac6a5c70dc0e0034889a0f47b7704c6842dbd34e49e559ad28a0ee269c041e248c8390e4f72186143760920869d0b74d1c91d95353630e774006f10d2120d65c66e1410397ab53c3486d, 0x11637847049003a3c0180f0380d01339b34216de9a72566b4a283b89a70107890721c308fbb0474d3ba004341aca0a8f4860d21b4ecb646b953f709b00d2001731bd0da000b20690d2000c092e0d2001b6bd4c700d0000de, 0x21c35a5dc94671c209639d610ced0602600022c0180f0380d01339b002d9622683d1e1a606c558ad711ee438898285f959f74c6cc6d93764b83036db9d4ad91ae6cf02fb865706e0d2001b8b270da1b40012d2a95f836800, 0xde5a95b1c0bdc392db6b67d782400039ddc2e3f2599c6cfaf0348007360700780104c7001a07a258e7770b6771f92c130006b8dc31c0340003784704904ce6c0e00f00200c1a06988d055ebbab2308650e487110fc982107, 0xb3ee98dc0db1a76e5bc57226ecdd7661bb010d0b29c8376974190320001241903200012572102000127858cc00022dba8a1000b0b5419b71ba4c4800003803c130906b80d31c6bc6da09800026736070078036ca1e834805, 0x4e49e5694507701c269c0420e4b6a30c29170de4250d74c2a441a3b25d35e1a27406400045cee25c000f58a91520006f4b325a0006f10720e002220036cb90352f6581b1562b298b88f3dee438e143322607f7e513c812d8, 0xdd80c80076501e0701a3c0006d95ae64004d8f4194157aeead0ca1c1536f4a153d7e441e5b1fc4eb0d4bd0dc672cc9672c3c100c8001eb1b83700008b62a5080008e9402a4000036cb9031c6a5eca0062236e1420c8d085b, 0x104508a00052ee3b53f6b709dbbb81140005634501c01e00db2ea5c7001434890e41af1b38dc000e29bb67e120003b2826ecc070078036cad701a6a5c719035e7756ec2408a3f1c943edad357dd7bb40b4983239c819720, 0x64273b301c01e00cac07a259dc34538f73b1c5c519c7e392f78ecec6a441b3b44380059ba35a6f996f320b7228003b2826ecc070078030645603d68a1b8d9205e4b229b8790032001dc1b3bf1d7845004ea86ed9808a000, 0x3803c01b65228d701a147c800f32735128e0001901c01e00401b656b80d35283ce0de1f0f3570d9b74a3800749e25b3b66c704500001c01e00401b65eca0981909c228d701a6a5c81c185be686ae1b36e832000007b2826, 0x23884909000124470d62d20006f0fe1fc0004712124200024aef2ca001092182b80006f02f05e0037009ce401a4ab80006407007801006d94a395404c55c4e147000d701a640c9d1c0ab800749e25b8366c7055000032, 0x1b8d93789c092511a0abd77564620621943921c1795c1530f6de8a340a818399777e4594839211fc5a65b1b52f720511cbb86a3de3a97a42cc998d1675916770c53e30a0e08496b911390420840002d4420840007ac5c16b, 0x2ea5e2cf9b81b634ee437826ece8ad2ecbbd7a5903305d5863102dc322000f5f4f2f000024ada2ea00045909212001b8ad02120001900101e070a3e56006563c48262aee3f25b67079e1f4564e6a39e1a16bc6ec01744e69, 0x1bc30cde8000927dcdc8001bc48cd1800092acccc80000203c0e14706595801958f12098ab8848881b86e6cf6c8e3f25b67381af24903cc9cd4734909f0fa2b3c3426ec01744ef181b1562b298b88f3dee70a199131f944f, 0x7a69c8ccad28a0ee03a4041e268c908fe4f79fc611b92cb205d308511e6f4df9c56f05a4e0a142626e2a6caca561a1ea9d90b23b0b8136b4c018001f126c4d8001eb1d83b0002e6382704000529947140008e1bd000df800, 0x1083fb3f9c5a242150685211e000294ce0a40004710e10800045e830d00001900101e070a3e56006563c48262aee3f25b67079e1c031c0d14d946e64ed78d91a8b76925bc73c66900ad0b48b8610911134993d9e644d085b, 0x898fc8bad9f74c6e0db0db34b721bc13764a569f9de75d8ba973ddaaa89bc478000921386e00000201b4783228e03c0e656006563c48262aee3f25b673804b1ceef16e99b05be69cf0d972003cf0e6842da728a01d202107, 0x40a1cdf91071083f8b4cb64463de3f97aa72858eeac855c7a00300006451c0080601e0732b0032b1e241315771f92db39c0258e7778b74cd82df34e786cb900ce03cf0fa6e22068361b3c3708f81a3722ac56530f721c70a, 0x75ba40e000006d98030016b8f509667b8e2e29a200f0380036704841003c00001006d940781c06451cac656f1209b4d95771f92db39c0079e1c0312c6d2e74ce6f16e99b05be40cf19a447c4682aead0ca1c90e22054dbd, 0x6d945b826c7ed9b52bd00d10362b3dc7e567c6ddb9b904dd9295ac080c8000036ca0045b97f6a59033c366038098191826b902c9619ccf6d11a10b404c00003001cdfba5b903200001800b695d1bb81300000c0071181c, 0xd4a01b46b3f336355c565910c56107b702fe16de9a72333141dc4041e241c420fea8c30a1b8ada24e991d9533aa6fea488f1d800024ae311e00001b650022dc1363f6cda95e868f0649ca281071083faa367fa240c800001, 0x1a4348000036ca0045b826c7ed9b52e40cea01b46b3f336355c565910c5fe22068d1f145770ec81b159e7bdc8701fdf959f74c36edc93764a56abf6040da6ec09ca81d8000008b7006d941363f6cd902226755dd14747868, 0xd4ba71b4832dd2dc9b06f304c000008b7006d941363f6cd9033a806d1acfccd8d5d4a561c56596ac218196581d911a0abd77564610ca1c90e22054c297e441c420fe2d32d911c3544c5e967536910c40695748840c80008e, 0x16e00db28ecc7e0980368dc80d146ab8467f9ac9639d21c000cd8d51aa000130160022dc030036cad98ac358d1b90019384336355a2b8acb23b000001006d940369c6d3a9774b726c1bcc190000022dc030036ca09b1fb66, 0x17ed15c3ece262fc404d5b71b19d041c017e00367006d8e0045b8036ca3b31f82602c503b8777139de5a5f7a17adf00793100000db280116e5fc8735c04cd93358ecc7e01b3de8a7a82f45fb4b67fbbab1369d922fc00001, 0x6e3bf48900011c448870006f23f47e8001b4022c38fd0002387e8bf0003b013016006d94008b72fe0188735b6c8d70966f117f990ce67b714e1f6714b6f803c07800006d94008b72fe439ae0266c99afb36f12583b31f806, 0x17b9e9a16cd34c5fcc9e8f0d07032e67b2d5adb6a6926f9b95c842bd14d8c2da72333141dc14980841c5f9214099fc614371fae99479bd37ede0b49b89f243a8b95b43e3e4892b826200045912224001bc912224001938da, 0xcf4d09f16cd856c336497f8881a347993d9e6993b93181b1562b5c479ef71f940a2f167c6ddc83eac459d0fd26d7a578ae0a9c4c4000493a84d80000600203c0182602cd681935bdb0c301d372de6d81f16c916ed947663f, 0x2f467e73409624c69962ba22d4f09390e323426f5a3707173e3f18501e000249913220025befa322000249f4296000459ce28e0024d0a614c000078320022dc01b651d98fc130166b4d6f6c372da801b72b900742f779b60, 0x6d945b97f04c059ad0ecc7e03c1935bcb9b601d3726187005eef3da8d833d3e2685b3764e7b2d5ad898c4682af5dd59188188650e48705e22054c3d9456f4398a628e5ddf942f45841c5f96996c638a5a239770d47bba0, 0x92c1cbf800092bf8a90000e37dc988007af0550e446756fca5db128190be43dbd2970250c8a931d398b4ba000641d1617705f28a1eb650268dc8b0f824f73e3f1851f0000459521f0000470f81d800024adb04c00003001, 0xd92cfd7aed43819ef5093dd6cd8f35c4682af5dd59184328724382f1102a61eca2b7a294531477e49f45782620e484b4cb64470d47bba02f467d8d32c5754f0870ec3237ac1c0f82634269995208049caeca5ad25fc7c000, 0x6cad8350ea5889b3cc9b88d9ad6db340d8ab1594c5c479ef73850cc898fca27afd2f06e06d8d36f04dd9d2ecbb8ca717af15c15389880002c00db280f6b596db06a56b6005b96686e82f73d342711b3403366d14d2f77369, 0x6ccd6dc4342cd1b373de8ad24d2f77369d92cfc9ee6b5ebadb6a37c1f1110c99a64ee4c42dbd34e4666283b880841c90a041850ddd31bd37ede0b49b89f2438761c1224ae0e73a11f000045ab539c000fe976a2e70400003, 0xce6705b31cff12d100e0b4038000008036cc60bc4e7b816d70ce12c39e0000080fcb61b339806006d9752e8dc70d5c98edd2a8e101a2c291c7040012c1ec4c40000f00c00401b6502cd6b2db636e4dd1b01c017ba9750e7a, 0xd9fa29a5eee6d3b24d32779f23b0730cd8e745ea70593f6766d40cd000238668cd0007ac730e60002388e11c00003f399c139e74c000036cb96f34360711a9750ecd817987b57663a00007c01c6e8d833d01c000d4807803, 0x6d95a10cdce673f52e8dc704c46ab8419a0000080f1f0d49a11d00d800dad2723466642dc04770309d31bf2d26f5bc1b87aaf4c789b95a49ec838748a1110033656e4dd1b0121408e232b992d4ba876698a294471b3193, 0x88803c7c352038740360036b4019b2b726e8d81c41f567464b52ea1d9a2ed998e639e64d5330cda875364c0bbe06993b87a5e2b82a70e6000124ea1d40007c4ea1d4000790f29e6db4750002e64d4398000f86a403c03001, 0x284268bbbf220e470b4cb62f688e1a8f77405e8cfb1a658ae9f553c2762cc7619190141ef586b30a0e27106b0007ac598b30003e1a901c68474c66c0d8ab15ae23cf7b9c2a263f281567cdc0db6f0398668002f000747868, 0xd6337399c13a6d99c3f89258d700e0006e8d831a0cd0000707c35201e018008036cad08e835a0d874db93746c0e232b992d4ba8766b6639fa49866d4d9302ceb0cd88d055ebbab2308650e48705e220ae0a987b28adea05, 0xcefd97b300670fb359f3f133850233b3ff1786b648cd00003c0e677ecbd98030036cb9cb2db5a0d78d550b7338014cc96a5cf4dfdc3ecd3a6cf9f8b3f8ce50364f8bdee1ac000036cad99afea50d6000078010063e1a901c, 0x16c000030037f7a35c23451aa2c800006006551ae68dc70e116119b0d60000780600200db281ccefd9435b636e8d8352e7a710334966596b8c33648b2cb8cfc0499b0380000e0036ca1adb06a56cca871ab74cf4e20e000f, 0x3bd310aa0000927889d8003bc0206d4d42340006f4081f000206d927e43b0000b5128250000010d11100185b7a69c8ccbb880841c420c286e2b5d315352c6f4dfa706f05a45b0cd3715667d1aa1cc000f591a19a000f58b6, 0x6c7b99b50016ca019b96f3de3d95ae69c6d3a35c2014d84b089920f1aba9622068d1f145771b46ee39865c0d1b8f3dee438e151304a0891d8fc8bc59f1f0e98dc1a92346686ddb92765bccb937afc1b4aa1d70895b436800, 0x7081e1b48d5265b300a2c26fce07616b6dbb2607daf36b1bd71a86d88d055ebbab432870178a987a51df91071092da5dc352f467e1fb3959ca447360831a3a44086d0007ac748e9000ecc730e60003b9dfcf61cc0000e003, 0xda00f2db5a02cd4b3901c6cae75fd84cd4a03c0000f0db96c0e0060060c9870960640000e00600200db1b72de3bcc35bfb165a3436b8a70835436800038005b96f3006d8f7880f00cd973b988cb3d97b37756b9a9746e9c, 0x6f05a4dc4f57aa0c836d4d9f47643c523164000f893e0f0000f59080da000470ca064000ac003f121ea05ef23399ef1a8066b40580d344ee0025f8f66cd8d4574664d92df40e0000060703683201e70435b64de203c0000f, 0x4400007ebc007e262219376f907678b281a3722ac56b88f721c44c7e513ecfba637036cd2b7826efcd765da0b4c7e565de02e92f0801700000fc4c44d9e64db2e9b01faf02dbd34e4665dc4041e268c838c2372e98de9bf, 0x164e000481c00005b35f667e3dc370f207282c800158cf78d5a20221680880000fd785631a803f121ea05e4b034d473c34b02f055ebbab2308650e487152fc88396996c88e1a8f72f4c69922afa720c836deaa7c0e01149b, 0x238588b10001256c908000d09c3e66de0dfbb10ca0001a8ac67bc6ad473c342d12088110002b19ec01f8901e059ad6b7164e000486a00000c35958f121ea05e4b6c803c036f2339af33dc710d5b1f6701cc95adc11016, 0x9770d47b97a634c9157e04a72c34191976d8704e0800092b54e08000112df151970019ef1ab4401faf00197402f055d5918432872438a92eefc8579072d24225b18e4463dcbd4e655f4e4588326d96f09f16f0001ed1c13e, 0x7aa96cc55552de001732843a600024b033a000024b0839e00001b6537d0362ac4c14827df91b836d33c6db7830f5c89baecaab77d2e9870019ef1ab4401faf001f8988d055ebbab2308650e487152509f90af20e5a65b223, 0x45928ac789c6a1a80d770cf6d1004bf1ecdaf03d40bc96019b2e7ad225bf3a66637d874e0c443260d9dbe4102fb3f64b9270cdf76998734216de9a72332b49dc4d38083c4d18c239ee98de92e37ede21a1693a06e0e9dcd, 0x1bc378b60006563c487a81792c078066cb929ad32302db7732393ec5dd5c9140d14dfb48b86681b240493d7e393bb316f0001ac01b64de2071b0158f121ea0580fc6b9ec1164a195a24b782200003c358036c9bc40e360, 0x3a00000449a0140280044434c9dce844c112250dc19d334740001a10b6f4d391995a5141dc4d3293010788fecfe308b2987314e99449bd25c21ce0c3448274000008b8c7040008e116628c500064edc78b98a0001257c987, 0x1bc378b60006563c487a81792c078066ca5bc3f678c7ed2da668addad0bb867ad22e187e6c90124f5f8f660787407e0003a111a0abd77564610ca1c90e0bc54c3d0e6295f916530e3f89096996c6d65dc75740cb8c180a, 0xb69ca280742930107f121cfe62a40a8f10a3e4e29dd0b80000780381b1562b44c112fc8dc19d1b6de0cd1375d8172ee05c00000e234157aeeac8c21943921c54bf22ca41cb4cb64472ee1a8f72f4c99962ba32f4f0c896f, 0x7b9c286644c7e513cbaaf62f06e06d8d3a9cde09b95a5b8bb3105dc6505bc001094d2d34d085b4e51403a1498083f890e7f315205478851f2714ee96f000d35a138801e00fc493dd507000096f8886993ba69213b3c2e1a1, 0x7aeeae0621943921cae0a9b7a344089912eefca179072d2638a5a239770d47bce6812c998d53cc175fc59a4030b7602e000116aecc880093434468800006d94ac692de3e243d40b003110c99a64efb3cb7c0d8aaa62e23cf, 0x280070006f16c03f344b8801e00cac7890f502f25806ddd7036493dd51bc1b287ecf19931f85c02c0f1c8766dd8fc7b805c00000db2958685a4b78b88f121ea05dc0d9003f25806d924f7541c0189dc1f8f660b85be23415, 0xc161700001ccb803c030036cba9746e401e4d440b1e17064c81100000c00db286b039a9746e3800a3d80e0000d600cac7890f403c033656c902f78e4b038d80113761f9bbb44dc0711b249eea80b992b27323ecd991f8f75, 0x8464c0edd71016000f58b016000166c4682af5dd5918438fc8b28b3976c999a20b1e400024b001660036e6da363b25bfb7dd9c1ac00366f124f73db8e0120da234157aeead0ca1c152fca5b4bb86a3dcbd32e634c9157aba, 0x4fa5dc8c67b6b7b6c07801c1615837dd830b5fae380bbd41409dadfb4e82dabb34d6e02c000495ee1400049a01002c058001dc57c924034acf08b0c173f0eb00717e3e8ee4283e050a02e230d7850192123f617c359d014e, 0x2eefc93ea2c20e5a65b18e4472ee1a8f72f4c69922afa722c005b0dc084f8a15cf40c616d8d7eb8e02c0021c2b800c11366f120732e40b780eadf922390e5a47ba1920f4e4583d786ac6a0a8a996c5ea234bbb7a52e0642f, 0x870e99e7978199c28110036cde26226cf3260732e40b0f4d6c0b3c001e0041cae99598883c95a3f4fab250d0072000470de3d796832000006089b367b0399719f35b02de2605bc0002d96234157aeeae0621943921cae0a9, 0xdeb83110799ce49cc1d1c9e82001c8003d6454400001a6f3cbc01ccb800c1135b02ca60bac4c199159b3789889b3cc9c0b0f40e6a686f5c075f11079a2539c93839000238f58790f20006d0800f20006f0c80de002261b8, 0xdb603c036b7db46c764b7f6fbb385f000092c283780004400db3789889b3cc9e7b0399719f40b0f4d6c0b3c0002f4cf614f1b764865c0d1b91562b29879fc286644c1f04de279752f06e069b785d97683232207371d0ad4d, 0xcf60599f00b68802c0001ccb800c1135b817b6db37897819ec05c44326edf208397e43c60240d0de685392d277134c838c274c6f4971bf6f10d0b49b89ea2f9bf1525002d28a832016000018226cde240e65c816f002e35b, 0x6089b3365039971ad81601e02f2ab51c7f9bf3c40b00cd09a21eedd32f1c0eafd9ce181c800039970018226b605a05edb6cde25e00060b81ac7967b0178d404b44016000018226cc0732e35bf1302de0006db6170358f2, 0x5c15385f000006089b3789326d940e65c6b60580780bcaad471fe78073a29a5b4ddd838737c0b0f4f00030017e43c60240d0de685393b80e841c7f0c274c6f4dfb782d26e27c88040609442d484041b45f00011609412800, 0x364aea9e080a385110b5067a21b45f00000c00c113666ca0732e35b02c03c05e556a38ff3c039d14d2f770e1817e243d4443266993b8a1d9e2f9e99ec29e36e2aa9879e332261372b513cba97837034dbc2ecbb8caf112f1, 0x3e24e87b80096f8b86b800766320640001dcefe798c800000c113666ca0732e35b02c03c05e556a38ff3c039d14d2da6eec00dbb870e6f817e243d3c00022fa0abab4328724382f1530f6dea057e441c7f16996c88c7b97a, 0xda320003d329e36e2b29879f67cad33a2ea5e2e45e95e2b82a70d7000059a8e6fcf1972234157aeeac8c40c432870178a987b28adea05146fc93e8b31fc48439cb69770d6409b56687110b0c8aee35cb38f764567864000, 0x17dba65e0c817c0000e65c006089ad81601e02f2ab51816d9bc48391c3dabb365d6cb8ff3c68a696d3776006dcf9bc3d3c0002d8c644443266993ba69213b3c6bbf229301206a903429c83a67f1fc4868520351e216a4202, 0x6fe25b96b87ce40700000f006d99b280b6a58fda8e4a00cd01be80967db536eb866ffba70e81c00003c030036ca0732e0226ccd6c0b00bcaad473c63f073a285f6afac402c0001ccb800c1135b02c03c05e556a39be05806, 0x106a6c5f54819035c001eb2183200005792c2f80005793a2580000b07205bc434767e0501c80001e00dad6b86b6e0c3001407200007806007a375781c6b4d6f5c02200000c0368d6cc02c07b6502cd4b1fb51c9407367692, 0x8ab1594c5c479ef721c3f289e408bc59f74c36c69db926ecded55ec3906ed6b5491ae00001b6500c02c11347f10cfc04e9c143b306aea501fae1c0ccddced4b25351c7e56107f650026842dbd34e49e60210725b0dc4b1e7, 0x1af055d5a194380bc54c3db7a41c96cb63f86c8278e13ba6428fd0619035c003b31c2384000ee77f3ec7080004402fc433f68e03f2534fd8201b660d5006d9404ea5d70e0666ee76a4d471fe9cecb11228aee6dc2846bc0d, 0x13a710780182aead0ca1c90e0bc54c3db7afc8838fe2d32d8fe22344c5e8daac3a683f0279dd0f147e830c82180004711b1f80000300b044d1fc433fd9835401b65013a9407eb870333773b52c94d471f958d3883fb2801, 0x22a0004582104200005c44f10bba28b52006d95a8e3fd4a01a06c558aca62e23cf7b8332263f289e408bc59f37036c69db96f04dcad2ecbaacc42f629954b5809de60bc00005b52006d95a8e3f2b008bc433f1aae0403347, 0xc02c1101668fe219f809d39a97660d541ed481c80f00392b5c46f6a2e071fe5999a56046ef3dce35f74ec2219112289ac9b44242f1a10b6f4d391997709e6021071fc309d31bd37ede0b49b89de3f04b0211075205f0c8, 0x2d32d8bd9fc8fc88d131b53754d05b0cd9b813c4a87899e1e00002207202c03001006d940b352f10d1d9f8091abb3352e9c22ad5c29c98dd246dc0e48cb26bc46ee7c7ada88a800dbb88f3eb65d4ba72d7b9123600001b65, 0x7b9c29f944f5fa5e2cf8dba97720ad0c507742abe8ed248000f58ed1da0002483b076000f58c518a00001b636ca01b4e00b01ed6b25764720d471fea588d055d5a1943921c1795c1530f6515bd28e28e148732eefc8838fe, 0xc7fe23c1078889145771ac9b49a48492434216de9a72332b4a283b84f225e020f120e3fb3f8c29546e5d305537a6fdbc1693713bc758cdb44258ad8211f21e0000de1d63ac000421d63ac0029912e25c0040d8aaa62e23cf, 0x68a83f4e782c940e400f881aed4774ec2c7e5403c658219112289ac9b44242f1a10b6f4d391997709e6021071fc309d31bd37ede0b49b89de3f04b0211075205f0c804200001b636ca019ade9c73202c07b5ac95d91c8351, 0x34216de9a72332b4a283b89a701078e7f1850dcc385e74ca30de92e37e3e61a4243d41e2e51c64d6ba8e085e000b993d078000de42f05e00036ac585e0000188a82201e00dad6b8706d6c306cc732d97528d599bb9f7980b, 0x90e0bc54c3d94451c51c290e6fc8838bf2d32d86ba232f46d4a88f3a6933c66883a0d2206405e000e78c30f3000778798d700000db28066b7a71cc80b68a03dad64a6df98dc86756c6e0fc1001889145771ac9b49a484ed1, 0x440e48ab5ac95ae1adb99707a974e0601abb31a2ccdcb3b9c1085edd2d29a663fce0d841080000ce0f66399006d69b2b5bd4a35666ee7de602da2a0fd39e0807e4a002d8ca836fd0f9c33ae63d84e402f44682aead0ca1c, 0x1069c04b0cd12c000458180300004710d1ae00045a360c00000582202de21a902100c00cbe85ed1a3543005e000e29c0e590c0000c140b0bc0001080b01e01801b5ad70d6dcce8d0c0355a2b8acb20880000b01e01801b65, 0x192000f58c917c0000785ed7002c11016f10cfda3ecc1aad4810b8acb2dfb6e860006d9404ea500a6d228c98ce4cf31f83900da71c8ec2db614c009a10b6f4d391997709e6021071fc309d31bd37ede0b49b89e435c5f018, 0x2cd4801b6501e17b5c021f10cfc6ab8a68e02752ecccb2dfa4c672dbacf31f805073aa2222ee6ee7cc4b40d8ab1594c5c479ef706644c7e513c8117837036c69b7826e569765d7645890ed0beb5715c64896000238f58ea, 0x6a400db280f0bdae010f8867e355c5347013a97666596fd263396dd6798fc1c806d38e47616db00a14c0089682aead0ca1c90e0bc54c3db7afc8838fe2d32d8fe22344c5e8d72cea6c35e8fe283ba204278cd09e00005822, 0xcb003c2f6b8006d9404ea5099263396dd6799bb1f805073aa000c4682aead0ca1c90e572def080e614cbbbf220e3f8b497b3f91f911a263754d864096911374428530007ac5d09600022c298530001ed6785300002c11016, 0x77028a020f120e3f93dc86cfe30a559b974c154de9bf6f05a4dc4f21903b6895a342c0140040d8aaa62e23cf7b9c29f944f60c5e2cf8dba99720ad0c5077426be0e90760000582202de219fb47d98355a9021715965bf04f, 0xecc01746eaf6cde2d509407e2026adc1ef200140000f0bdae00582202de21a902100200db283968ecfc6ab8ad5002766659d4adf802edb931b773933ccdc13c266580a711228aee368ddcf98600766842dbd34e466569450, 0xda35b36356cb8fc05f8a00a03fc43518cf928e03c06b529e05821039b2485391ce5b75b9b0e0380000368d00a00c05c67f15d99b33655438d407f8b6c8dd8a03f1013aa33002100002c07806006d941082202cd4bc4765, 0xd8fd19b503900002c0e35200601b46b6600ad97c5bfb6c99ac354676ec703796f094fa1f64b86711b381080000601b46b6601603db2e3f038059ad35bc9408bc5b640439ac0e000db0dbf79ee5695b25c4341d9c08800003, 0x6a4059ad006d1ad6c10ed86c603f2503bde79c1c3343d9c0ec0000f00da340280301719f5e3656cc70253f8aecc071a90166b5929ad821045b61b0388e698fb67039029589c33f1ddb95fbe8fbef9ddfbdf79076001b9ca7, 0x86a5e98932455e3e81ddc702e00038a01b2e0ec0000601e00c0581c6a4059ad64ad1ad6c10822db1e29b30056cbd9a339c0d7929c1dec9d50e6b43bf1de795fbeb600738f9a134cd25bb3be0fbef7ddfbc83900000c0581c, 0x3817007f8809605b2535a042001ed13f3360700000501603c03001007a35b301c6a4059ad35bc940876c0220724173b16acf7adda1380169b1f6734c697b2776b8602f95e234157aeead0ca1c152298a3a067e49f65b4bb, 0x6b188db58164ed14f77672179a1f868050000207380300000c00801000d940080601e02c028170381735282167e66c6a822d98d140ae35c9063cac0866b0e05b8498237ba4008000100540a80002866c1100000605c0280b, 0x59790e224515dc018d085b4e4665dc0704f3010d18c2968e98cb1bd37ede0b49947aa01800001596d4606c555310e38544c7e4b608104537036edd378ae49a17643400c00000822cfba30cdecc41e440158d502b8d724003, 0x15b5300e8304773800b80011c40c0b800092bb40a80000266c04910045a333eb6bd3c355c535fa7e03c00350d40dadcd6ee016000008161aad1402822cfba30cd809d9844015e1a715965bf192c46daf4169eddda1f37351, 0x2e32c6e3dc871130760941123e1d31b83526688f198234551100953f405c004440566842dbd34e4665693b84f334ca4c041e268c420fe1850dcc3ba637a4b8dfb788685a40a9b80f0f54e0cf23288fd360171a51cc43dca, 0x3d60c0180009349141800016a0780f0000e37ec108001160700e0000f6a800e00000266f660d568a01802ebd01f965bf009d040ac0b6726a39b9aeed5703ad01168ccfa4437bc53de4daf7769e017a4107c448a2bb8da377]
private def c_0_9 : List Nat := [0x8a7b6c0bc4682af5dd59184328724382f03857054c3d944a784f3f215e61c420fe2d223c10cb631d2ed134357401580f17a365399975c32a80c0cba613494b4b603947e02c000e00720e4003b30720e4003bfabe0e40008e, 0x2d223c1098e2f688e5da2686a0795bce665d4d1883320602d887017a0f25ef41ba0ed5d26e04c0002386701700126baf00f000004030161aad1402822cfba334819b013b3107910057a0b5eb6b017a7b7700fcb39c9c0b7e, 0xb88f3dee0cc898fca279022f06e06d8d36f15c8ad3375d90d2eaa686296c314ad609e00000f64045a333e99b220355a2805cb202724090defa436602b88d055ebbab2308650e48701e070ae0a9b7a280bbbf215e61c7f12d, 0x5dc6b26d04f0b6f4d391995a5141dc2798083c4d18fe25a9ed000c237261dd31bd37ede0b4a3011e6e1eacef32814c7490e02f1ceb7d4b0aa158ead20b4481c018002c81582b0003024e42b0003d63fc2980081b1562b298, 0xba001800001c86d471f85b4e4665dc4043463f8613a637a6fdbc169370f56779940a73a4030000020180b0d568a0141167dd19a40cd809d984401580bc46da401992d09bbb4e1d6c91965c9890cb7bdda7f64d8213222451, 0xd08df8eb659715bdc0344682af5dd59184328724381c152fc8c38fe2d263911cbb44d0d67332ea5c02c180060002386380b00000721b51c7f11228aee3593680340d8ab711ee44c7e513cdc0db6f15c8ad2ec86975534314, 0x4d04ec225d0ada5a018000002355a2e436a38fc116903360ae234157aeeac8c21943921c0e0a97e461c7f16931c88e5da2686b3999752e0160c00b800002355a280302d90da8e3f00a08b3ee8cd2066c04ecc2200af11992, 0x8485a40a9b80f0f54e099447e9b274887b9413c0e8449c000c001eb15813c002990fa13000001c86d471fb4f05632e068dc8aaa62e23dc871c2a260ec128225f944f1f0e99711b835236dbc19aae45697611e3310d08d154, 0x6a801b31b7e00c0036ee63702018000011aad1402822cfba334819b01283c8802b02c00f219a069ed471f806d7adaf4f6ee02f11228aee0606842dbd34e4665693b809934ca4c041e268c7f0c286e61dd31bd25c6fdbc434, 0x6f15c8182ec869755340540ac074001649b01580004266a0c0000016b016d391998a0ee2021a302e309d31bd37ede0b4a3011e6e1eacef328076b181d0002386301d0003788e8170000072180616ed2b5eeee6d60180063f, 0xcd632cb8a70fbdf0d575a7fa735ee846a998c5be5b61d91c0ebab2308724380f038fc93e8af30e23c10a8b0a8178978030001c6f905e0001c500d860a800000b58eff11228aee3593680ec0d8ab15a1c44c0fefc8dc0db, 0x46d9b1af8aceb9dc0b676d7bad3ab255cf3ae1a0e3b7a9a336c34a6dedd3718060000073ae778a9a185be82d68d500280000266c6a822220d1746003f119db3be75f0a00c000011aad1402822cfba30cd809d9844015803, 0x6cff3be75f11e009f82302c0142e00616f9f795366cece380ed24044d31a56c303a000008b4c6ba7dcdb6ad8c0880000171c00d9fe75cefe200b023cede175068c6cd4931ae9f168dab63394cb26bdc56e703a00000f88, 0x7099af34b9d739bc82a000003a5bc40160479d9a0f85d25a81aa01df16d933581d001ba76a36f03a0000080367fe23c00160479d89fe77cea015b305cc6a0185be7dd70075a1b82d142d1b56c6736e50d7bfbdce01400001, 0xd52d51b96d40d40000080367fe233b005858d174534eddd9ef4b78002c08c9fb4303a5a82a6e70d41c1c6b82d25ae1aa646caedc80e800169b19b9b74728e435c6d3dbbd8838000003cb36c6f772dbf36306a00000d9ff88, 0x3ad9b5067670815335f8573b9b37839c0e00000080568a00d9ff88f0005811e76859a29a76ee03b8dc352f5709a8335e6cd0ee777801d0000074534ed2db9c3572cdb0e59cc382dbbb19bf86a0000074b3747102d1c6e92, 0x1b034fd88d47f0030c0160150f54150280010c4af97c0ca364780280cf01c31bfc7c7009e1bb077c9ee021491eaf10e68d34a69c622bb45b6bbcfb94d840e98e58c38696ed2f828000007506f7d0c1d800001006cffc4023, 0xa8042c160003d6444168001bc4001600005111a0abd77564610e29e7e409a5db1264c3e8148000840a0140006f40a014000050eec07029050000afbb72f90c41445581a1c8273f27f80b4a78511e80b3d4c5a8b913e0746d, 0xcec017c06f7053acdaa69cd0fa9779b5fde13c7bfb4588d055d5a1943921c178a987a51c4f3f2242294b4cb64465e8d92af5740b23e90ba855001682c0000050cc151532d8bd3ab7e488e43969d41dfcc815da8a0b0168e1, 0x6f21f43e8001b56603e800002fc86d8452f111110a1dc2d6bac2550b861e1909da4786eebf0780001098b0780002d40d81b000238f90670001246f0d80c6001737550a20000080367fe201181d6cda800b3580e18dd8613f, 0x6e8145a2eaa6f82d1c46a56bfbc1cd4f1eff0346e4558aca62e23cf7b90e38544c0fe1c9f944f0c640833d9f74c6e0150db1a6694fa916674fcc0d8780fa078e7086c2a13c64890a8a2000f0002c9264480002c938c43000, 0x370f54d682d0fa78cbb063a54bec75e1fad05980f0006f380431800570ad1d0d4805a42e7e82d0003796a05100000401b3ff1008c0eb66d40059ac070c6ec309fe7600be037b829d66d534e02c142db9dbc444ee69b43ef3, 0x46075b36a002cd63bf80568be033b13fc6fbdd86029d67aa9cc3546f9a974e39ad0fbcdafef0058699dbb6e142078d085b7a69c8ccad28a0ee269c041e268c289214f68106143737209869ba68e46f4971bf6f1090b4a30, 0xd380b0236b0d9b014d0139c83766eb053acdcc354cb7a9743f0d6bf1a8168000038df4304b0580000080367fe200b02303ad61b3005f019d89fea00e01d825e3703db61cc6dd727bb9b4829d66078000010e000d9ff88, 0x1a34787681b1562b5c47b8fcacf8db176c9599e120ec0002dbd34e4666283b88083c44211c294308dcd2774c5a4df87600000d9ff8804605bc001d6cc18c0281e69cdcb72361cd6e137983a6bfa1038000d05ad1aa063, 0x6cc18c4e358eff11a0abd77568650e02f1102a61e89a038219f90842392da1a97a33ecd9962ba8f5838c68901cc250001eb1be2400049ac2e218003666c3b99afe846e61d83c0000ed1190ca1c90e2204d0842385a650876, 0x2d213cdc3d5aba6504a00002ce636e8cb81a3722ac56b88f3dee438e1513076072112fca279781f0e98dc02a23e36c6991626cc9599843b56258ea0d008f59c238003bd2e44b000006cffc478002ce636e80503cd381181d, 0x52c4b85685f09f836eeb1f12c0006f05f0be00001b3ff1008c0b78003ad9831b98dbad603b384da80140f34e139dff3b13f6ba25222068d1e6c0d32770dc11c2dbd34e4665dc4043462108e0c286e9c1d329637a6fc56b78, 0x2ce636eb4e04618c4e4440d1a3c3709681b1562b298b88f3dee438e151307607211211df944f2f0e98dc02a23ec186d8d322c4d992b330876acea0d0ace0a80044434216de9a725a4ee269c041084713d8c286e9c069ba6, 0x171bb017000006cffc4780708059cc6d4dba0140f34e046075b3063138d63bfe7627e1d84a02a88d055ebbab8188650e02f11057054c3d134fc9160842392d8c743533ecda3d18d1cc2b848096bba9ac150001c04ac4b000, 0x630c53040800000050e11815eead3e839043858108004021c6c88390008660a8a996c5e9d5bf244721cb4a1c2b91181726b4f95101c8802b35165282505c0012b3c57c2fb853bbb05d05613a5187d05d314477e07d9d90b9, 0x731b743c384da99d802c4d03cd384e77f68a4fe234157aeeac8c40c4328724382f1102a61eca2b7a268433f215e09a17a2c23823e5b18e2967f25dc352f467e73409624cd95d04a05c084b1a9bb748dd4b08003977410800, 0x17634cb43f20b6252d28dc8701fc390647e615a8f89613c14e9802e0002385509e000b991d0960002d5f689400037840080000dc573042018200001ebe740b800001006cffc402303ad9a78870cd996c1568402cd63c0063, 0xb5a6e1ea944a0a190001eb1c62500006483a1900041481e190000019e2d9aae82e29ef70a9bf23429c8ccad2771012699a34f6308cb0d32d0e9b069bd25c6fd8fb78bba5a4ca3d505c00000cf18b10decf82e8084a4401a5, 0x4c213c323d33d853c6d8dc8ab159e7c380fe1c833d9f66713cddba60de696858797e62c04a5d113c190001649141bc004447e43c456c0481a1bcdc8c80da191482725a4ee38e94a3463086989474d834de9bf630c51bc169, 0x10d3dcb6490540000080327ecffc467600a0740f02d04605bc03660c6da43834e138d63bfcf1cd996dc239872db776a3930f00ab420218881a3479b034c9dc3702e0c88ee1bd9f808200d2a3c0b6fcc6e021000006224f1, 0x12800206c55898fc8dc0db6f15c9764340de0002da72333141dc4043462fc8e67f29430a8a3a61901b4de9bfa2ede0b49b87ab414a2064000272233ab432872438881341cc433f217e470b4c8c44632036d4794a09417000, 0x3cd3801b3ff100581181d6b0d9bc067627e0b431b691381c0108b76981536c398055b776a078de40ba22068d1e6c03706481b1562b5c47b913037bf289f67cdc0db177721bc333622bb30332263f7970a89404200045a4e, 0x6000045ac10600006f11905c0034786816f9d9a181681b1562b5c479ef72260ec7e513cbc59f37036ee43786223f57613605bb61b903ade79a45a1f5674cbef4de35d2c7ef382d000e61c1030dba2d05db25c0c0b400005, 0x58087466ed02d808318b70a91113b86e05a9c8d185b808ee0613a637ade0dc19937e5a5eabd31e26e61bc5034c6c034676686d63bf8706e40eb79ed4cd3a105a121408e40d6b5f7160ba808cd0da9c29550206056cae8f9, 0x1682684248c0600000080367fe2011816f00075b301e00ad389f82c043bb70106316e1533b68c686d162268f4ee1b816a728a02ff3f830db0e61c1017dba2d0a5084a280b400001006cfc9ff88f00015a281e69c08c0eb66, 0xefed173b34316e15016c4682aead0ca1c90e0bc440a987b28839bf217e5a65b2232f467d642ba095db4186d86e40eb79ed4cd3a105a12114ae40a3b5f7160baa20cd0db296a288112a574d5ccf05a0010e219730e080bedd, 0x4465a50e15c2300b678e8c6b1dfda2b8b05d9aea238419a1b4b5ef310248452b5f31b2947307715c1182300031a6aaa7cae08c118006f3ddee101800000200d9ff8804605bc001d6cc07802b4e27e0b010eedc0418f46358, 0x7e0000080367fe2011816f00075b301e00ad389f82c043bb701063d18dc8183747101185a0460000040ec8703c015a700367e4ffc40236cc0b010eedc05a1047f80d6c05831b72756fc90cc151532d8bd2ba5900be1e99f, 0x3c621c1f8000020b401b3ff1008c0b78003ad980f00569c4fc16021ddb80831e8c6b1dfe234157aeeac8c21943921c178881530f6513f296d0d4cfb2c08d96dcc38202fb75bf8b40ec2100a8813446680503f0140005a83f, 0xbc6cc18fe2fc58ba42300000200d9ff8804605bc001d6cc07802b4e27e0b010eedc0418c0568f0d00b746358eff9db366e8cb6e11b0b98705b776a37f1681d82385b7a69c8ccbb88083c40b8841850dd383a65686fc89015, 0xd18d63bf9a30a219c9082e1b7711f91a1332ee13c897808309d31bd37ede0b49b87ab404d68cda04128c80830a81280016497e150000578d21280040d8ab1594c5c479ef73850cc898fca27afd2f06e06d8d36f0cbd9d2ec, 0x2cfc9ff8804605bc000568a075b3358efe079a702c043a3376e020c60b67880a8886c0d32770dc0fc38372060dd1c4684168d7c966d37081182da72332ee20202e09430836ba637a6fdbc16937140402800002d9831eed, 0x4e50362ac568711303906f7e46e06db7865ebb12eddc0ac160050000039873b8160a219c6ddc47e4684ccc507701d2024d3294309533a60404b8dfc3a8488c084126ac72d01a80a00000f2e64b7084c40280000601401800, 0x68cd581a766c899df3de92cde028794157564610ca1c90e2a4a16537e49f45790896c5e94fa3d0bc074028003e27600e800002e39c6805706649bd9d66ada480176aecc059a3677007910e04440d1a3d3b836327b3f2980a, 0x703aa8796386b3cf4b96e700a00000803381af40502b168171c4644e1ad0db7e780140035e9c0006e35c738bd55aa5c46f1709971c1b7b1e54dc0500000200db90306e8e20e067a168e35c7005706dec0b1920047583d76a, 0xc97945bdb51f04058108000038dc01b7bf0400bb500a02dd9b1c60f6a3e1c15e786ccd0cf769f2e807800001c6e00c013c00f5da81a766cb878425e0f0b80ac0500000200c0280a6e80c1c339cde2e132e37b005e09e04bc, 0x401805c6e0840537bcb8e1307c1b6a20af3c3433dc0b75d64c339d9b783f1739dc37881a05c0b4007092f29a42dbd34e4666283b88083c47f121cfe308dcd1b74c5a4df82e00000401e780b9a82681edca00b400003, 0x56158006f0dc1b85ca01605c0682a00000200f25e5cc6e6707b685d79a25b1726426d9c3495773612800030de2e70230000020171b803042029bde5c7080b41181607fd2f35ef0eca670596b7d66e601680073ae737803f, 0x1b634dbc15a4d186eae9680c600134c440a219c7f1211b7711f91a15a5141dc07409901269e7f18522e4098a74c13c4285e25d35e1a2740c6001b8a390bc00000803c6ee103f67808c02b5e6b70a8f27b3f6616412f0785c, 0x158dde4f67ecd9af3ae0f0567b8ba69f6cd9035006388d055ebbab43287054dbd01e071f90fe96c8165dc352f49d59629d574b204860e0c6001b30038886993b9b00dc18d3940d8aaa62e23dc19913037bf289e5d4811b8, 0xde46707b685d78d8b9302c687d97b36897e2d33b86e20140000180503d9700538407e0140000105a0171b803cb992dc200a08ce202507ede19e332386ec615831ee0dc2151b6e59034d2c0b6ee720028000010079e1c2046, 0x940000082c5310e38544c0de40981045371715bc26805a0000080f0380b01684a05800100871b261280008b05a0b40007b5920b40049a0580b0001f145a0b000008748d45a0e4d793d980f00000201401e3703d97325b84, 0xcd6144338dbb88fc8d0c507701d20267f184714418850a81482b02d001bc9cee6bdc40b22268f3601b8169a10b69ca283b80e812a020841fd9fc6147f10a15029056058000b20560ac000c09480ac000b24c80a80014c89d, 0x91b101602d88d055ebbab43287054dbd01e071f90fe96c8165dc352f49d59629d574b204860e01400000ee2de4e7778c44d1e6c03702d4e432c6e2987b90e38544c0de290810f808a6e0db37899e9a0225c505a0037939d, 0x14defc1002781da80b07aecde1dc267368cd4415e786867b8ba0c4dd3a7db3b66c700140000101401401e5cc96e137919c7143d9cee7b6c5913216a57c4d0f44a136d7b8bb83677e2e935d3c003dd9b34e6bcead19a582b, 0x9e14c4292e37f574168528488c0c68400ad5e0220000ae0b4168001dd240168000020173e8036f7e08013c0ed40583d766f0ee1339b510140b3289d64c8e074b00a0000074605c09a44f4b02c0018e02580a00000401805, 0x81b1554c5c47b83322606f7e513cba90237036c69b782b49a30dd5d2d011000001de467325e44097aeb47c44cb8e7735b51cc81b3349c0f0f958288671083f86ddc47e43c4d09998a0ee03a04c80873e69e7f18522e3fba6, 0xd7401f4eb69089055ebbab43287054dbd01e070433f21fd2d902c352f49d5963365742430700700000402e8c00602b25e5c709bc87b19c7159edb1642c88d31cee6b69fa7425807f0f06f4f6a5cfb110d32773601b822272, 0xe40d3dcd39b17a26d0980a00000402e8c00602b2e64b709bc8ce38a1ece773db62c89909a669e00fd97b33f1ee1b879039b00e0000080301592f2e384de43d8ce38acf6d8802e8cc85911a669ed4ae773ee6b09706fc3b4f, 0x6e8dc818044000e900205c0080000080a00e0173e803c96085bdb7216e60b3782100000403805cfa00f1c644015d9fb304b3800f1ba351061931b900a00000401e44c7001c02e7dd19da9f8b7bcb8e102303fee0dd3709c0, 0x420000080a00e0173ee8c0060840202cecdda9f8b7bcb8e102303fee0dd3709c069e17011804000028160230781701600000202803805d1800fc3b515d0d3c2202c0b826f2e69dd0ee107b6f00580000080700b9f4e064c, 0x7568650e0a91a3a59f94b69770d42217a638c9157a9fc160100007b57e1100000100801c02e7dd1800fb53f16f797325e687081181ff706e9b84e039a72c26cc9393058000008049e201c02e7d006701e03746f611b2e384, 0x73ee8c004f00eb6dadb9af4d880400000c0213233600c000010060173e80704201325b7bf04028eb4bcd7a0c1ba0040000040182100992c05005702d674b00a000004024f1059d9b3b80a00a1701b02b22711a0abd7, 0x717cd005016dab489a33446ff99c10800f05b6c0381483c02a37b7f00e001c738dd9c02800001007e080b002781a5f4667dd9a024c1344f0eebc02b746d60eb79ee7d0e394a292000e00001f82db6009e00046fc3cb56805, 0x338e25fdef36e5d2c23000226d11a13e9ce0d90220006e8e1c180e2cb20d8000080600c0003446859481800000200c03830d21a5da980700000c0081483c02b9a38b042e65c102c5ff99f38342060001a3343ce00b000003, 0xcf593da6667c86d582200006c11025046f0e149bf380dadb55ae03f06c00324659338679c4b93dcc515cd0520001102304a6b80ff7884a001e1f2e6d6de6df9b9687cce515a8b6b69993c2500000208c0b36670190f1ae59, 0x401e97d199f41b6ce088d100b3806f8119c4b9cda611000001007a5f4667d06db382234402cdf1c06f1ce0d732e6f36e4bd3598293800dd0404600000c00836d9c11bc3b403a3bc5ae65cdadbcdb9687c8c517b1b6b, 0x634abd4fc5d0a8000e0372d0edbc4de4f698128003606bf90c230000060db569c0d9c44da201617ae01be6dd08c129b9687e97acc1489bcd0e4c14800dbbb4f6a6576b8ddb35eb38ce2ddb4e68136e4c25000712e7369846, 0x88dd0e06adcf40a42a38002c64bc3b406ad90f1a84acdc6720344682af5dd5a194382a5f94b69770d4bd326634abd4fc5d00e001ba1c0c919642319c6ec12b6a37c02de1e0344682af5dd5a194382a5f94b69770d4bd326, 0xcb79c9bfb82712e1f6a8140000b0053466860585eb687006bf6be707120d80000a688d080b36870196f6bb8970e0b01600000601c0a41e015cd1c5821058e09c0667688d0b3800700000c00807d21a5f4667dd9a0241b6ce, 0xd19a5dd7e35ca1971b36256d2daca285700000c00814d2e02766e7dd1801f2de72c86e25b33620479cc223876bf9eb44b6b0ac00000803029a5f48044f09b58220000020534600761ce4da86e60880000381483c02816036, 0x401814d9ba5c04b80381ab4318f2cb81a4000010060534be9080d11a0abd77568650e0a97e52da5dc352f4c998d2af53f1743180000200c0a697013b373ee8cd20df8717846d7b772e39128a1700000300205bc3e7d, 0x200c2b014d9ba5c04e59700059a8e6ef0fa4003ef26b99f746069410daf5fb480679733c36724ae549006d0da00036c46432870398881fc2108e09a9181b400068d1e6c03240d8acf71f959f1b77205db252b4ccf0306d, 0x2200001801029a5c04e9082aead0cc8705e2a61eca2322045f927d02b2da5317a53e0e43801d986044001f12541c00000101e070c88110721b4000010060532ce97d2001f7935cd9a025c005602cd442bf870b81b42e000, 0x4f63081c8701a6e98a8969460056391bd25d40dbc424868ad8dc2801bb3a68a8770f002d37626b98bc80e80011c7af328780003783b87700010874077000de625870000dc62c8390003ba9901d00000401814d2e02436811, 0x3a00024af807200001801029a434b993cfa0272cecd70001f7935c0ac059a88570b9b61a9bc01e5e1e5c069411a31a7b6bdd9b40900688899e344eced779b8288671fc2106ddc403afc8789a1332b4a283b8b9101059cd3, 0x2cd442b85cdb0d4de00f2f0f2e034e7d411a31a7b6bdd9b40906ce24b11347ecf03a9c88240d8ab1594c5c479ef721c70a8983b037899112fca278392f0114dc0623f436c69b787d47519295a4f010ed05c325074970567, 0x3a0e40060f68da31b5b4fd3a074000010061580a697013b373ee8cd2001f796596b8e000b7876a215da785cdb1aee5c353c7fb3834a08780dac796ecda0480089d103a044000030020534b809cb3b35c069000fbc9ae056, 0x6fc15f730696d60e4000010061580a697013b3746387d9c014118166cce01be63535f98ce06ad17a3bfc280500000401814d9ae1c2b697d21e1c1ce356e670356b760c7971a980500a00001801029b35c3e97012d99afe7a, 0xbbc5ae68c00e10c118166b7b602900500000401839c900534be90013b3408b8900bbc5ae056cfba3003b4fdccdad741c008818f6c6ad97010c000010060534be90013b3408b8900bbc5ae056cfba31c0016dabe1da8b4f, 0x80868c614bd74c6f4dfb782d26e0d3bd507200000803029a5c04ecd00ad100b37c700e25c2ed302200000803029a5c04ecdcfba302b0117120e724005f0f9d60983c16fe157a0ef00a000008030720534be90013b3408b89, 0xd9cdf36e811cd60e5ae6b3db0da5c9876137ab4088000060040a6cd00a44f4b809688059ade76685b39be6dd078d9b3ee8cd2001f35b5cdb19736a39372dca77634ec05ad356ecad361b74799308e6842da72332ee026093, 0x299f7466cdd2e02402b4402ce0359b69226d6f6e81100edac3b145cb79905b84300000401811029b3402913d2e025a20166b79f74664bd5a515b583900000401814d9a01489e97012d100b35b7019f74669000e0f33b342, 0x37a4b8a0c344e810c0000100605366805227a5c04b4402cd6dc0007072d0818043731b5f6c3d60720000180102205366805227a5c04b4402cd6dc0366cfba336737cdbbacdb48390867005e89b8cf885c9e6807200001801, 0x7a9b63460116d7970a2eca8a210d3944c089c38dc24d22c10c000b50ea1100000100605366805227a5c04b4402cd6f4867d072f532e444022bb803ed8d18daca2eca0a219c6ddc47e43c4d09995a4ee2020262cb34c613a6, 0x61ab431e5c338d73790050000040183902205366805227a5c04b4402cd6f3ee8cd2001db5bd4db1970a2b69d9410e234157aeeac8c21c53cfc8134bb624c987d04300000401807029b3402913d2e025a20166b7a433e839, 0xf970ce370de40ff78ef01cb9afb2f667e3dc3706e1697b1c4db88735a3003800002058118076b7910258070000140180102dd97b376a6a7d0346e4427801c0000100601c0a690d2fb3404805226d100b35b0220e4219c0, 0x2d6dcce8dc893940880038008c0b0bd00e024088070000a2234157aeeac8c21c7e4098b2cbb624c987d01100000c00e7ed5ad99adb42d6da5b4537f686d2f5c65b0d4e21fd80900005811807c7192dad80700001401801, 0x55e28c909b50298df3437273005f4cedd2847704d1528f97ccac81400087008e5c6e06703987e028050003ab7e48660a8a996c5e957c46cb867332370730d5053147de40ff78ef0cd18cc519216e43fa4083b42c05000003, 0x3860e4000b50f80e40005b7a69c8ccc507710107892102e528614372cb441d31bc2b26fea8952050000028016a40460de5c6e06737903f035dc1f8f660f5bc378c4682aeac8c21943921c178a987b6f5f91652112d90297a, 0x6cc052223b7c820a310ec7685c9f4b01100001400c1b889b3cc9b52339bc3791094d39701f81aee0fc7b307ade38df34372731a676ef620511307606f0724cc93d55050002223cf8981c837f0e1326e256378072976664d9, 0x28dc01c83bdaf9cdcc3826a3a332334c6d226c0a000006007079c01cba35a9cf168c12b4603b000005cce6fda6d45cc2ff07200001805de5bc1ce0e5035a37b83537e3d9c0a000006005a9011cb8671b86f207fbc072e8d, 0x88870320bb700e04415e0f6a5970ce370de40ff78660d2fa301404a0500000180138001c08dc12260ada9399f04051bb039077bcf9a35fd2c05000001ce7395a36e9d2cd31a7b5f28c0e400001f04e64039c00220af07b52, 0x6a4670e065c6e1bc3790e5d1ae720de0fcc1a32e004addd9a1c98140000140180100ed48e001105644c0a65c33906c1437088d055ebbab2308650e0a9de5bc1f916596ce7072cbb2f598346b2655ea7f4b72402200001801, 0x9e3c05a8b70cde0ec00003002d1b9a4f1c89c35a9cbc0a20000082b16810da1d379e3911a984b00000c00e9700902c218000060040899200ed48e065c338dc3796f0738397468140562d1b3342e4fa581400000a00c00807, 0xed48e00113240a07904b6880ec1cb4671b96f6737f0220000180100a12f079c0d2fa334b04309b707b2cf1e02d45a63701360e5b4ed7c8ce441c800006004028076a4044c90283803c825b440a3a5f466960081341df65, 0xed5a5bb337fcc20a000001687a333ee966d2d31aceeaddc759c781400000403b5238004723e786a39101465c338053343700562d3793666c8dff78e961940440000100a00e78b53ed5e0bb30f2cc3b68359b13da0a000003, 0xe41dab760111ded305ee7842004400005006004e033ecfda35b3f20dd9153b2f66ed5baf1be441388400b399ccee4dc8eb2022000018076a40471c64bd5baf729b4202801c000010293c41478402800002801c6f3c5a9a64, 0xd18da5b9145e1b9b82a376724c3375b670a20000080302270346e7ed2e7b5b6b67e41bb1c983b1ca12f868b4e6813400001007a5f3f68d1cae238684b001b61b8376de40ec0000300a01ce033ed1b9fa2a1ed6dad9fb2f66, 0xada584db88d0fc342a0006acf7dbf0560007000883b0a391c26e3417a01e09e59cce6723385468c0ac2a0000027033e852095c342a000002e1dafe960a400001801c8e13403c13ecb8d05e811381b385a60f680e3727e78, 0xeccfc71a0bd022701bfe8ccfae4c4ddc0734da77664fda1dc1a8b70214c3b390520a800000e4709b8d05e807826044e003b0a2153461ed711c35ce6f16e197373c670ac0af33b460a2000009c00220ec28e47c68151ab37e, 0xd8ad202bf477119b42b000db1e2e246e10ae00000e4b827a333eb6928ae4c2b659cce149a8e6de8fb63c5c48de21500000300391c5e8078261442a6ce16983da038dc9f9e3463697265142880000a00428e4709a01e09f65, 0x16e5173a85600000f25e7ef14dfda1eb8cb615c2a00000a00c088078262f71a647ecbd99f884d0a392f56ebd0a8dff5c0560afb63c5f70dc414400372711bbf79b5c0ae000018546ffae325c136d25142b66769ed45a36fe, 0xa87034be8c6cc08ee0b936ac26f2cdc0734dd9afeecdcfb4031000006dff670b471a17000192dbae602b0000060042881100f92f56ebdd6c1534667d6d215b3b85c28ae4c2a0000060073f643cced9b535c10b8001b4b4c, 0xd9c2d1c6852000004019c00221503103b0a201f4667d6981284df0d734d2b76675cdcd9cce6c78ce14ae08520000042a0113801582e68ccfa18831b9336226f2334a0c400036369dba26dc986300000c00807c873c408856, 0xc4134c96dd07614b469ed6dad9da6720dd801c000010060ee78e77c879a333b58056df36704b80d11a0abd77564610ca1c152fc8b2cb69765e9932af53fc901d8000021880384d0a590f33b666ad7042680000614429343, 0xa2000019c0137b17756b636e144000030020ef23811d2fb775904d02813400008f09d9401426817e1c8084d00000401e47023a31a667d324703670b4d5adf04deb26d20ec00003687b385a38d022000019c000e04428854, 0xc6e145aa6b2090144000030022d01583bc8e01ce0342cf6d9b46e7ed2f9139736769d8eb768510019231ab5809a00001801c8e64803811d2e0ec268516f80adb3635cf6d081d80000391c08e8c6999f4038516d2d2b97e50, 0x9e391c039c0e5e0c33d852f08d982b668046d482a0000060071be8dcfd911b3b4e138148000030020ef1be4732401ce002b168135a167b6cda373f6440a3cbdb3b4e138144000010060ac03e4716864826b42cf6d9b4b83b, 0x200cc903b9e21442338d6f9a5f6ef84076000018010a20ef1b99200e70367054c919dc26b9970008ee0eddd6c15b346aacb6dcb86b8808da5cc44060c4118000a628e50a9e8620c400038a01b1418800001007b382883b, 0x33c71bb6684408f2e3520ac0001d8077019edb3356b821500003b00f9231a84d6ad704288000033c5c6804d1801c0b34008cd4b246356cd8942300007670325e68cc86c42300007601dd7b53f040100b3596899ec02000, 0x67883b00e010158b46cd9edbf0296a610e9b804000005b364300f9eda10bd6a594c1db7e381973343706c91c778b23de5b4fb102900000401cf1c6e01ce038dd180102337c0a215359856cf60c014eadcb618c02000, 0xc9605000007c6b9ec1805400000401811d2e0100382b168d9b1ae7b6842f5a8b52cf01180000400e045a0b8d17b93f3c0b46a41231a846022001a1f57c8faddbf84600000c0083b3800133f6970b8e372d8b470ce2386804, 0x7601ce00546cc08ee0b516ad920183525d19e00a1200b9973378390940c0000010067001d846023a5c2a36604601ee0b56c90d4818004d18ba1a8e78028483231b1cfadc1b16d7de01282e0000060073ee8cd2eda40a09b]
private def c_0_10 : List Nat := [0x9a00240000100670002011d2e0c356e7a072119a902317ad9b10cd0d8e010000010060c356811d19a5c021c008c08c5eb66c433436384600000da8ae8cf1b1e680460000ec03e48c6ad581c80000200c23011cfba334b804, 0x202403e48c6a1441ce25022d9818000d2ba5f22642686044000030020136703b00e70004e48c6a1441cb7e02d89755366d1b9fb4bb676a0f8b766377242700480000601367007380d481181617a025a172fcf6d9b46852, 0xcf644da137e17b9e1a882981610e9b80400000c0083001201367007380d981582322783f5502816ed1b3c68c028d300a000006010038306cc44f556ce0760a02b02800000c0083001270346e7ec893405ee786a20e400003, 0x410e804800002b2d4c438e15130379755c4114dc5ba6f0974148006978874fe376d60a0000010098df39be96e80500000100b8dc1a007cd9bcbb339d7e206bb8009000011ba03fde201c0000300e0ec026ce0120c01c814, 0x12f01a9e5c6b801f366f2ecce75f881aee0024000050080071bea40139733983a029e11a9b74051dabc16e7de7d98464bc739985b3972dcd944899be59711134909327b3c149a10b7141dc0740985260214a1852d104926, 0x10028016a405b1bea4cd7bc7b33747e396f9677072db84100000020140202302cd6f1bf8b7a8d90038b2cb6e636eeb30ec0680000100a0131bea401208c0b35bcb99a1ae3d46c8e60596dd0edacc048000020171bea4, 0x7aeeac8c21c53cfc8134bb624c987d012000d4a221938a2bb80944c089c38dc24d22c048000016a408f1b9a10b6f4d39199770130a4c041e230a5a0262cae98091bd05250418012000dc521030000de414829000022fa029, 0x685b3b63ec6c04d39c6b805e9b283b69b0da64f4784734216d3919977013049c0434630a5eba637a6fdbc16937069dea82000000402005c6edada901672dbb011b5b034e636a76628afc7653691f719fa6ebaeea04a23415, 0x6a40680b023c6e0832db740759c379828dced384669fc05a1fab69b04000000803d48025a901a046059adb98dbbb501068ce58dfdc36ce04000001804002025a902302cd6f5201a731b536e820c6edadcb06add80481e676, 0x3400000b5202ce636eb93da8dfc0967d024001a90160461a9a167628ada5a574d02400000804007a931b8096a408c0b35b0340801365be58e61b5b96025b5035676685b3b6338501200002374739bcc1300000800752009, 0xfb1f42b6a024000008036a4059cc6ddda804b4672c6fee1b6701200000c0235202ce636a6dd046e4dcb6ec025b3b63ec6034d3b01033691bf1c6ee6d14bd365676cd6e003b69b6e61b7479b008e19009000007b3b63385, 0x4c0a400005008d4811f8b7f6d93358b2eccfc7b86e1e40d380d39a28adadb56b704000000803009a3371007711adf63b6a03400002803002011a902302cd6c04ea4731b740978b6c99afb33f1ee1b8415720d19b89a737f, 0x6b6048106d8053a1419b6a073a7c09000002010018126a408c0b35bd480836c36b0519f75c6857d39d9edc676d4dcf67037e8ce1b728390000076c67dd700c1a7602dd9c8019800007b9f63b88060000020236e80eb79f4b, 0x200c02e8ad3fa9310b42d8f3409e7707e3d981e3443dc0cc0000102402752353f05b700b351cf008019e8a6892e0f702000000c00e21db9e09caec7ac51bf4b03300000401e8cd3ee56b102000001000809d48d4811816, 0x1884f76c6d3ed341d00000ad7011b64de39ac597667e3dc09e6e1dd4069cd01a00000402e5cd48d443f02302c671cee851642df40eb36a80e40000100ba900965c6b992c04e8a226d9019e786a31c335f70eccfc419800, 0xd744b1a21748e20680000300800409009d49971ae039cc99e019d62075a581d000010d0880b6607592414729d8e0eda283a000e6334621dddb19c803b00002080b66d48d09a9344cb8d71b203acd18dd91b8ad9c821be83a, 0x684d136300900000c00b51cf0d341986cca3340d8d62d180cc00001cfb83dbfec60660000081a0240275265cc960cc1d35c6da0e742e78cc9340366ba04000000812013a901065cc96d7019839cf18840d03a6db34342e7b, 0xd2f9f8101436db9e342eba16e0cc00001d3fc82386ebdd8e45c9e6204000001e7ed1b3409e706034000018010099fb46e37c88d3b0118b02400002801d480240901a041e11a9bc0ed5e0bb30166a39e32ee21067a7f4502a, 0x2ce641de70cdae71ae82cd2610e234157568650e02f1530f6513e61412d8d41b22a80cc000433fedb85087d086000459fe08600002373dafd181d80000600404e7ed1ad39b6e78d0bae85b83a00000c02801013a378301a, 0xce0110000030020274be7ed1a0681984469ce55b6e78d0b9eda8b4116e44c0b679d66d501980000601000809d1b9f9b3c703179e342b522d41100000400200c0481ad2fa3783033075a7f457208e1bacc5913dd99e342b52, 0x6fc111aa04700000401e8dcfcd9f2e6976860280f1eecc99000b35408e00000803009a5f3f68d317809b3e5c780119a180a03c7bb3264002cd5023000cb99e3333516822dc0f37f02d9e5bf3d66a811023000da7b5daeb88, 0x3645501600000200f4bb54d26df021c4682aead0ca1c05e2a61eca27cc2825b1a836455028800006007520090240cf4fe8a22611b42e8d33811c9e470cf0128000010079734be7ed1ad9de0047cf1999a8b4103cdfc0b693, 0x8da1425352c04f1c0b13ce41bac106ec0a395c166876edb601000000800401809d1b9f825602e41bb00913c041bac19ea4d3fa2889846d0af1f4beddcafa1f6b82c6fdb3821c4682aead0ca1c05e2a61eca27cc2825b1a8, 0x55f508f000e00000c04b5269c08f46b660400000200100602746e7e0240cc1034ecb80b0146780740e5b800900000401809cfda341036dcf6e6c09697dd8d9c1d343015b1816000006004020090240cf3f68dd49a7f45113, 0x888034af15f8610c6083ce2f90cf42bf27f89f4a78db1e1162073a98b6cf47ab350ca9539d0271a8030b11c909c1fdd93f376ce95435e1018001f08c1756731f72503950c1f921773e29d5012301cb4d63ae323aeca2e0d6, 0xc6f3c7220146b8d8803ef201a00001804003c9b3c351046059b3358cfda5fbfb41d9da4daa6b316faf35bb7fccc03a223b7c83368d600c80903548272332ee0d1817184e98de9bf6f05a51808f370f567f9940655b006000, 0x3a0832e35902e008336e7ddd88dafb74c8db5dc882700000401b596cc0ac11e0ff08991a99207801adb38170000040200d0400271bcf1c88d9811b4d01d9cdba026dcc0500035c6c401f7900e00001000820012d2db500c, 0xeca673a0014000004018090400340a027d1b9fb4bb9b6da031a1eced8ce340680000201402014040025b302b046d45a360fd1809cc100eecae920df010ccdc311e5104e0000080401a025b302369bbb01581468da3307b51, 0x3e0007753504e0004581f03e0006f106040000008030280ac09697cfda3406809cf0031a8c706823bc0b6ced27c19ac354ccc671bf8440180000080300a04b4b80d012e35a36ced2608c0b3436d0d61aa6780199d822470, 0x3e0000080388805015e97025a340613c68606b2e67e9a0451e001ec81991aa016022024d085b7a69c8ccad27701d13ccd380868c7f27b18522c69ba60be13c100538e46f4df82d6f04204781f37009dea85e329526d8166, 0xefc774f004e0007751904000001801024050066976860af4693c0359733f4d0228f000f640cc8d500b1ee0131103701f81b1554c5c479ef721c70a19913037bf289e5d48117808a6e06d8d36f05693461bb8ac517d620, 0x6c20300000300204b4be7ed1a024088140560309e01a9a0d0c8a65c78007b206646a80580fc157aeeae0621943921c178a987b6f5031fc0385ddf90fe11f2d902c354ea2b8480530403dc13967af56c09f00c000ecc13827, 0xd0ed7f6b8020000040200d012031b302b04783cc5b5202e1980100200000402809018d9815823c1ed4a0de5c01c0480000300803404e8dcfc04806352c0408c0b13c317c82386ebddad637605121f95dc9e87d6e0ef6be70, 0x80080567cd9b2e02b04783e0d80e012000020010120340636605608da960f3160480b8029e20080000500201001812018025b30236a403415e0f31605fb2f01748009ac81d6a2d1b4636bddd88c906466e0e4737ee7, 0x600804811c89a5f3f68df0ed19a8f650579e1a1ece3dc0332465009ad58246bc32ad9f2e6ed9d40d1cdef2dc20fc0600000400c00e7ed1adb406376cddba3a700c000de9b6eed6cee9008766691971c7f6a52f07b6600c, 0x1530f6513e61412d8d41b22a80340000300401000809046059b304d6b19f9b6e5935f809b098bddbc8338637699bb00600000800800803013a373f64401808c0b04d6b1dfdb6e5935e671bb38f72f9c776eec69802400001, 0x28001bc814028001938da6e34680a00064e8940900000200f4b80dd9d9fa234157aeeac8c21943921c178a987b288490a07e45940812d2d32da5dca37406c9930502a865cb88110002388b81000010e234157568650e02f, 0x74c6e0ce8db02ecdd9687dc280684899a02200193938034001b8abe02e0000080300bbadb7444d2f9f8d085b7a69c8ccad28a0ee382cd38083c4968121850dcdc965028e99221bd25c6fe1a1694e94a4e085002800045814, 0x99ede0c8268aaa0500000500201001802dd8d31b5e9768c0ada8e7ef0fd97b376add603767011c901375e2106e1cdf6c3916ff9880680000800401eecd2fbac06ece6d79f808b6e14205206c558ad711ee438899c39f959f, 0x670c9157a0c8bac600f000004024066d06a0d8770eecf0fd96223b7c831457701434216de9a72332b49dc4d38083c4d18c2034e98de92e37ede21a1692fe6e1415cd7aa998ca55502800024b040340022606f13e290dc1b3, 0x55f4c464032a6d79c12d7492207c0000100800801809019b41a86ec698daf4bb46056d473f787ecad877080d6da3001264809baf33165872ad7f4ae3ee5bb61c881488d055ebbab432872438a9e78071f917f96d2ee1a97a, 0x653caa51443ab46c0f80000800a227875dd145a8e6e81b1562b5c47b913037bf289e6e06db782b4bb2e9b220b575e5489402782810000008009a8e6ef0f11a0abd77564610ca1c90e2a5f90fe2d32d911a2686a5e992310, 0xda0d437636b6980781000ddc00340000400400c00b51cdda5f3f6d06a1bb1b68c0d799600fef2e9ce2010000008009a8e6ef0e07e223b7c83145770200b6f4d39199771010789a31fc308dcba637a6fdbc169370f56768c8, 0x5dc1a3479b46ee08206c558ad1304fbf23706cc6db7899e56976061bae09000002008017c3f65ecdda82da728a1c16020fe10804a8743750ead2982a60a681e8e8200000080480cda0d4370ee26c2e733701e0000100480c, 0xcfd9b80febc090dc8366ced27b601244682af5dd59184328724382f1530f651122124fc80d0840205a65b49e976e80cf8506706681297103e0025be2d04a00001804005b41a86ec180d18246ce687961a8e6e056d77c3c44, 0x648abd0645d63003400002008301a302b09bb55c464872bb75a8e500d9b6012068d1e6d01044c13e290dc1b399e08000004432872439221242100816993c0900000100400c0264872bb41a86ec181b774bb46056135a8e50, 0xc6fa5f3f6ce71adf42465bd75d39ba70d0280000080400400f4be7e01203368350dd9e1fb2b466a20ac06adedda1346001e03ed876ab5fd2ba9446820d78052234157aeeac8c21943921c5481c7e4068bfcb69770d4bd338, 0x1b8dcc5b6d09ad43760c0d2f11a0abd77564610ca1c90e0bc54c3d114249f901a108040b4cb69770d64f33811a1405e67203c0865f025d745c0cfc79020001cdeec19e079a743cce207800648180e576b01e00000c00804, 0x4018020080140867e0120336800dc6e62db684d6a1bb06069781b1562b5c479ef722609f7e567cdc1b31b7a880bb2565b844468911799c80f02197c5535d01f22407c0039e26a07c0000100600802005cfc024066d0, 0xe068000010060080267e0120336800dc6e62db684d6a1bb06069702007cd085b7a69c8ccad28a0ee382cd38083c4424ba024308dc81a74c6f4971bf8685a54152511a1405e67203c0865f5cad7408089010000dc523820, 0x24034000020020131b98b6db921caedd03c069b86ba0d996dc5ed57000480b8000080903468f0250362ac56b88f71f959f1b605d92b2dc22048000040b6f4d391998a0ee382c041e2210090c2373495d316937e048006e2, 0x14008040060080480cf0ed4368765dd80359f36605783cc5b6b01cda86068c03db75c6b46e69b3b2dcfc0d80300000100800c01009019b41a86eccfda5c06e37316dadb68c0c90e576e8140200adc6817179cd1c3cfc, 0x21a31b5e2328bb9f2839a024d474ee726be040007346e99f40900000a00401802c9003346809f14d981182bc1e0399f38dd9c037553806fc0876b4fc0200000080300803346b66056e3767009f1408f0780ec4615f7480d, 0x1b1480844682af5dd5918438a79f9017976c71935c203400024ae502e0000280200800c0080cd1a027c53660460af0780ef0ecf9b5945dcee68d7812e2daef6eb91028000020030020080668d013e29b302305783c07787, 0x8083c4610172cae98de92eb0b0d13a0090000100080301203346f8a03464db302305783c07014dd204b4615001b1480844c03dc38dc24d4bc078000b51040780000400200c0480cd1be29b302305783c07014dd204b46150, 0x1acf8ce65ccb2d91ae0b207324b78ef005d9e00800001200b1a80e00002401001c8603400009003a900600000800401809019a35b378a05608f0780e020053466e901a048a84520351136781e34216de9a72332b49dc4d3, 0xc8c05c0000401a024010014e416e023b8184e98deb78370664df96934334c9742405608c0ed8568cd447f00bd2d8fe7489306a6125e8140000080280e0180059f19ccb8041ae02b047bc803e0f0240000280c01203802002, 0x6d5a7da612d40104e91c515dc17eaa81a2db73985da4bb00780d00064e7080f0002c80680d0003024d00d0000040140080c01c01006b3ed199f5b5bd4cb805f6c0296e8099a7ee602e0000200d6d60ab76602ddd88da5391, 0x37e5a53d8d38e46e62833e0340780fed8041b1f776e96fee476e81a00003b0136de41bb01000001c013c5b6492407c0000e00605c0f78b7f6ddb7838870db380f00001c0c30136de41bb00f00001c0040680201201002c44, 0x2daf0082db38a2bb83c314a933a47f0bf0f205ae8a4803e1665403102000004802c7f749aa01ecc598ef715203e0004595603c0000100501c03001993889b3de98f12cab48d0cd30b7011dc0c274c4ba1a27402805ccca72, 0x5dd5540d0002c80680d0003020680d0003186260981a00022e248140000380200c01200806c44d9e64cd085b7a69c8ccad277134e020f13469ec614372ca34dd347237a4b8dfb788490d0b49b84e8f540a010034766a6bb7, 0x16241628aee026d45a081f0404587e83107d5273cae202600193ab90400004581f03e001b8a9303e000010092f032f1fae2a92314e94ec8e80f809d080260000180d0051100d343d9cd07953e55dd5540d0000051120981a, 0x40240844c370de17640d7e436d26f0e8ad156226cf32604c1582303a978ad0140b1740080005cc9800a0000180380200d0203721c3a67b967cd2bf3029131269b81963e206bf2e1c1bf853cf5311136799302e06b2083d, 0x43903217c877576f4a5c094330545498e9cd2d8bd3d77e50d5119692efe1da88fe44cc422ee3fa5c900078aeaf5738dd00f0000100080d004025d5bf244721cb4a1982a0ac1181db843f91300ba5c02c0000c01c0100080d, 0x300700400a048081182caf5e0aa1c88ceadf94bb64d0d58d2191532d8bd29f01605e0642f90f6f4a5c0931d398ae01b55e90082db34b20e2ec4de028068003b30ba0500000201a00e09f2a687b380980001a00804804, 0x4fa0be1ed2eaf42ac97dd2ba33640f17303f5440f0000821036e81f00126ba901d000038060040240410e40c85f21dd5dbd2970250cc1515263a733f296c5e94fbd786ac6a234bb64c460b280b02e04e2ea4062006ae701a, 0x67c042234157aeeac8c2194382a4bbbf22cb2da5dc352f4c998d29f01605c07816027d998845ded43e80dd740340753198503ca440800000800804a1c8190be43babb7a52e04a1982a2a4c74e6480f5df94354465a62322c, 0xd7005c0901adb006c0000101c0240200de7add014826061b99a801a00000802801008030037667e20400933ed199f5b5945735bb1a4770deed700b80000a0080080d0200499f67502601b3e8b700c0000100e01801404812, 0x224d1f903e0000100500605c0833ed57ad1be81d0000080280e0080240081767ce35beedd6fe06db5393d3e06c0000301200806ec7d8c0881501b0000080280e0080400933ed7006fc5807925120038000040159f010, 0x1560780000201c010060050248708c48702aeadf921982a2a65b17a53e02c078faae85dcc28164c703217dbd2970240cb3eecca47b501e03c0000200201a8720642f90eeaede94b8120650cc151532d8bd67507807caa81f, 0xb9d6cd2c838bb1378b80140419f4cfdd9eac02c000e0040080003b3040080003bfabc0800000e00803001009756fc80921982a2a65b17a53f21c0a80b01e07d48bd786ac410e18e9cd03217dbd297025202232d207a975ce, 0x808200d2a400b6fcc6e0140000080480e29ef71f92d2293741208140000380600400a00c0081002511a0abd77564620621943921c1795c1530f6debf285e8b00acb631c52e1a97a9cd0254fa4003202c0781603ec400f0ae, 0x1a05c03010024cf805c44327b3e28aee03206b5c01bd9cdff6eb3c7318fc0b3462b40ac6dbf281a6842605595002c0000200a00c0600e00805c0801267c1a355eb471adf415bd4035b600d000b9c0500c8000080521bd9f, 0xcdce600b346056d740e80b00dd9bb5010025110c9ecf8a2bb8f986054c85904819035812e701e07d82c3785b7a6b493d8d365184c058006e2a280f00001a5686dbf281a684260559500680008b5380640000501800c01009, 0x2db556738140a69c00780011c3900c8000040262ac4cba06e17637801e0000280300402406817024cf80dece6ffb759e398c7e059a302b0160700780b000038020030120080600d00acf80b81bd9cdff6eb3cc7ed0f2c373, 0xa5c021f50535ba060408140100024d1e002800004573010000048030040140680401801c0581767c06f6737fdbae600b346056cf31f806ecdda80801288864f67c515dc1800d00f34216de9a725a4ee2698fe4f634e39019, 0x18021ebc0c438c6a1794c0160000180501a038010090180100081700ecf80dece6ffb75cc01668c0ad9e63f03a01bb376a0200480580f88d055d5a1943921c178a987b2884c01c7e49f47f16902b2d911cbb44ce80d716e, 0x4000070040060140680901800803b3e02e06f6737fdbacf31fb9802c01805c44024bb8c9ecf68c0ae2881a01003cf9b43cb0e21b9ef26b9d9bb540d8ab711e7bdc89913cdc318628de2d72ec38f75c02000084c7807800, 0x13a7c0480000e027450080000100300e6da01c000020079f80300000400f468040000140180c01a0240133e0240180b807037b39bfedd730059a302b01002cc9c510be0102da72332ee2020fe184e98de9bf6f05a4dc4e9, 0xcb980b900110140d8258370080000180400ae3c0280001e017b500500003c0676601e0000081301e000018060098080580000e0080700d01002400f20dd71c3760116980281b6877119b40180000400401e9700200003801, 0x401023002000020030160140400901a008060470040000580501c6700200000803400b46002000058050080100000601803404007004024070046ec0ac23f200220100000e0080180100101003404807]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9 ++ c_0_10
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 480904 842400 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 4792 100 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 842400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
