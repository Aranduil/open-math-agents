import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1755936) = true := by decide
private def sub_pt_0 : List Nat := [0x6e14b0003e14b0005e04b0003e04b, 0x7624b0003e24b0007924b0007614b, 0x630630004b0630001b0630007d64b, 0x69063000650630004d0630002d063, 0x780630006c0630005c0630003c063, 0x4d1630004b1630001b16300047163, 0x66163000561630003616300069163, 0x1001718b0005c1630003c1630005a163, 0xc02728b0c01728b1c02d18b1001b18b, 0x1001738b1c02d28b1c01728b1400f28b, 0x1400f48b1802d38b1801b38b1002b38b, 0x49671000416710005d471000494710, 0x5d87100049871000418710005d6710, 0x51c7100049c710005da7100049a710, 0x520710004a07100049e710005dc710, 0x5e671000526710005a4710005e0710, 0x51481000494810005ec710005aa710, 0x5d68100051681000496810005d4810, 0x5d8810005188100049881000418810, 0x49c810005da8100051a8100049a810, 0x51e8100049e810005dc8100051c810, 0x5a4810005e081000520810004a0810, 0x5aa81000568810005e681000526810, 0x5949100051491000354910005ec810, 0x596910005169100041691000396910, 0x51a910005989100051891000418910, 0x5209100059c9100051c9100059a910, 0x56691000526910005a4910005a0910, 0x5ec910005aa91000568910005e6910, 0x5daa100059aa100051aa100049aa10, 0x5eca10005a4a100051ea100049ea10, 0x4a0b10005dcb100059cb100049cb10, 0x5a4b10005e0b10005a0b1000520b10, 0x520c10004a0c100059ec10005ecb10, 0x5ecc10005a4c10005e0c10005a0c10, 0x4a0d10005dcd100051cd100049cd10, 0x51ee100049ee10005ecd10005a4d10, 0x5a5010005ecf10005ece10005a4e10, 0x5ed510005eb31000569310005ed010, 0x4d4618004946180045461800354618, 0x396618005946180055461800514618, 0x418618004d66180049661800456618, 0x558618004d86180049861800458618, 0x45c6180049a6180045a61800598618, 0x4606180045e618004dc6180049c618, 0x5a061800560618004e0618004a0618, 0x56661800526618005a4618005e2618, 0x5ec618005aa61800568618005e6618, 0x456818005148180049481800454818, 0x458818004188180051681800496818, 0x49a8180045a8180051881800498818, 0x51c8180049c8180045c8180051a818, 0x4a0818004608180049e8180045e818, 0x5e681800526818005e281800520818, 0x594918005149180045491800568818, 0x458918005969180051691800456918, 0x51a9180045a9180059891800518918, 0x59c9180051c9180045c9180059a918, 0x4609180059e9180051e9180045e918, 0x5a4918005e2918005a091800520918, 0x568918005e69180056691800526918, 0x49aa180045aa18005ec918005aa918, 0x49ea180045ea180059aa180051aa18, 0x568a1800526a18005a4a180059ea18, 0x51cb180049cb180045cb18005aaa18, 0x4a0b1800460b180059cb180055cb18, 0x526b18005a4b18005a0b1800520b18, 0x49ec180045ec18005aab1800568b18, 0x4a0c1800460c180059ec180055ec18, 0x5a0c1800560c1800520c18004e0c18, 0x5aac1800568c1800526c18005a4c18, 0x51cd18004dcd180049cd180045cd18, 0x5a4d1800460d180059cd180055cd18, 0x5a4e18005aad1800568d1800526d18, 0x5aaf18005aae1800568e1800526e18, 0x5ab0180056901800527018005a5018, 0x49452000454520005ed51800569318, 0x4565200039652000594520004d4520, 0x41852000596520004d652000496520, 0x558520004d85200049852000458520, 0x4da5200049a5200045a52000598520, 0x4dc5200049c5200045c5200059a520, 0x4a0520004605200045e5200059c520, 0x5a4520005e2520005a0520004e0520, 0x568520005e65200056652000526520, 0x45472000354720005ec520005aa520, 0x496720004567200051472000494720, 0x518720004987200045872000418720, 0x49c7200045c7200049a7200045a720, 0x5e2720004a0720004607200045e720, 0x514920004549200056872000526720, 0x596920005169200045692000594920, 0x45a920005989200051892000458920, 0x51c9200045c9200059a9200051a920, 0x59e9200051e9200045e9200059c920, 0x5e2920005a09200052092000460920, 0x5e69200056692000526920005a4920, 0x45aa20005ec920005aa92000568920, 0x45ea200059aa200051aa20004daa20, 0x5a4a200059ea200051ea20004dea20, 0x49cb200045cb2000566a2000526a20, 0x460b200059cb200051cb20004dcb20, 0x526b20005a4b20005a0b20004e0b20, 0x460c200059ec200051ec20004dec20, 0x5a4c20005a0c2000520c20004e0c20, 0x51cd20004dcd200045cd2000526c20, 0x520d20004a0d2000460d200059cd20, 0x4dee2000526d20005a4d20005a0d20, 0x526e20005a4e200059ee200051ee20, 0x5a502000526f20005aae2000568e20, 0x569320005ab0200056902000527020, 0x4946280045462800354628005eb320, 0x456628004166280039662800554628, 0x458628004186280055662800496628, 0x49a6280039a6280055862800498628, 0x55c6280049c6280045c6280055a628, 0x560628004a0628004606280045e628, 0x56662800526628005a4628005e2628, 0x5ec628005aa62800568628005e6628, 0x4d4828004948280045482800354828, 0x496828004568280041682800396828, 0x4588280041882800556828004d6828, 0x39a82800558828004d882800498828, 0x4da8280049a8280045a8280041a828, 0x4dc8280049c8280045c8280055a828, 0x4608280049e8280045e8280055c828, 0x5a4828005e2828004e0828004a0828, 0x568828005e68280056682800526828, 0x4daa280049aa28005ec828005aa828, 0x49ea280045ea280059aa280055aa28, 0x5aaa2800566a2800526a28005a4a28, 0x55cb28004dcb280049cb280045cb28, 0x4e0b28004a0b2800460b280059cb28, 0x566b28005a4b28005a0b2800560b28, 0x55ec28004dec280045ec28005aab28, 0x4e0c28004a0c2800460c280059ec28, 0x566c28005a4c28005a0c2800560c28, 0x49cd280045cd28005aac2800568c28, 0x4a0d2800460d280059cd280055cd28, 0x45ee28005aad2800566d28005a4d28, 0x5a5028005aae2800566e28005a4e28, 0x5eb32800569328005ab02800567028, 0x4567300049473000454730005ed528, 0x498730004587300055673000496730, 0x49c7300045c7300049a7300045a730, 0x4a0730004607300049e7300045e730, 0x56673000526730005e273000560730, 0x5ec730005ea73000568730005e6730, 0x55aa30004daa300049aa300045aa30, 0x5a4a300049ea300045ea300059aa30, 0x55cb30004dcb300049cb300045cb30, 0x566b30005a4b30004a0b3000460b30, 0x4a0c3000460c300049ec300045ec30, 0x45cd3000566c30005a4c3000560c30, 0x4a0d3000460d300055cd300049cd30, 0x5a4e300049ee300045ee30005a4d30, 0x5ed530005eb33000569330005a5030, 0x55aa380051aa380049aa380045aa38, 0x5dea380049ea380045ea38005daa38, 0x5eaa3800568a38005e6a38005e2a38, 0x51cb38004dcb380049cb380045cb38, 0x520b38004a0b3800460b380055cb38, 0x568b38005e6b3800526b38005e2b38, 0x5dec380055ec380049ec38005eab38, 0x560c3800520c38004a0c3800460c38, 0x5e6c3800526c38005e2c38005e0c38, 0x49cd380045cd38005eac3800568c38, 0x5e2d38004a0d3800460d38005dcd38, 0x49ee380045ee38005e6d3800526d38, 0x568e38005e6e3800526e38005e2e38, 0x5e3038005e6f38005e2f38005eae38, 0x56933800569038005e703800527038, 0x51aa400049aa40005ed538005eb338, 0x5dea400051ea400049ea40005daa40, 0x568a40005e6a4000526a40005e2a40, 0x51cb40004dcb400049cb400045cb40, 0x4e0b40004a0b4000460b40005dcb40, 0x526b40005e2b40005e0b4000520b40, 0x51ec400049ec4000568b40005e6b40, 0x4e0c40004a0c4000460c40005dec40, 0x526c40005e2c40005e0c4000520c40, 0x45cd40005eac4000568c40005e6c40, 0x5dcd400051cd40004dcd400049cd40, 0x526d40005e2d40004a0d4000460d40, 0x5e2e400049ee400045ee40005e6d40, 0x526f4000568e40005e6e4000526e40, 0x5e704000527040005e3040005e6f40, 0x45aa48005ed540005eb34000569340, 0x526a480045ea480059aa480051aa48, 0x460b480059cb480051cb480045cb48, 0x59ec480045ec48005a0b4800520b48, 0x45cd48005a0c4800520c4800460c48, 0x520d4800460d480059cd480051cd48, 0x5ed548005693480045ee48005a0d48, 0x566d5000526d50005a4d50005e2d50, 0x5ead50005aad5000568d50005e6d50, 0x526f50005a4f50005e2f50005ecd50, 0x5aaf5000568f50005e6f5000566f50, 0x5eb35000569350005ecf50005eaf50, 0x526e58005a4e58005e2e58005ed550, 0x5aae5800568e58005e6e5800566e58, 0x5a5058005e3058005ece58005eae58, 0x569058005e70580056705800527058, 0x569358005ed058005eb058005ab058, 0x5a4f60005e2f60005ed558005eb358, 0x568f60005e6f6000566f6000526f60, 0x5e3060005ecf60005eaf60005aaf60, 0x5e70600056706000527060005a5060, 0x5ed060005eb060005ab06000569060, 0x5e2e68005ed560005eb36000569360, 0x5e6e6800566e6800526e68005a4e68, 0x5ece68005eae68005aae6800568e68, 0x56706800527068005a5068005e3068, 0x5ed068005ab06800569068005e7068, 0x5e2f70005ed568005eb36800569368, 0x5e6f7000566f7000526f70005a4f70, 0x569370005ecf70005aaf7000568f70, 0x5eb37800569378005ed570005eb370, 0x5ed580005eb38000569380005ed578, 0xb9062010b1062010a90620109906201, 0xbd062010b9462010a94620109946201, 0xb9882010b1882010a98820109988201, 0xb44a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c20109c4c2010bd0a201, 0xa4a220109ca22010bd0c2010b44c201, 0x9c883010b5222010b4e22010aca2201, 0xb5083010b4c83010bc883010ac88301, 0xa9ca301099ca301091ca3010bd08301, 0xbc8a30109c8a3010b9ca3010b1ca301, 0xac8e30109c8e3010bd0a3010b4ca301, 0xbd243010b50e3010b4ce3010bc8e301, 0x9c8c4010ba0c4010b20c40109a0c401, 0xbd0c4010b4cc4010bc8c4010ac8c401, 0xb5104010b4d04010bc9040109c90401, 0x9a4e5010924e5010bd244010bd10401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0xbd125010bc925010b4525010b50e501, 0xb4e25010aca25010a4a250109ca2501, 0xaa5060109a50601092506010b522501, 0xac9060109c906010ba506010b250601, 0xa4526010b5106010b4d06010bc90601, 0x9ca26010bd126010bc926010b452601, 0xb5226010b4e26010aca26010a4a2601, 0xaa5070109a50701092507010bd24601, 0xbc907010ac907010ba507010b250701, 0xac9270109c927010b5107010b4d0701, 0x9c928010bd247010b5127010bc92701, 0xa4a280109ca28010b5128010ac92801, 0xbd248010b5228010b4e28010aca2801, 0xb4e29010aca29010a4a290109ca2901, 0x628831105a883110bd249010b522901, 0x6ac8311062c83110828831107288311, 0x5a8a311083883110730831106b08311, 0x62ca3110828a3110728a3110628a311, 0x838a3110730a31106b0a31106aca311, 0x9b143110731431109ad4311062d4311, 0x9c143110ab9431109b9431108394311, 0x9b5831109b5631109b1631106b16311, 0x628c41105a8c41109c1c31109b98311, 0x6acc411062cc4110828c4110728c411, 0x62d44110838c4110730c41106b0c411, 0x9b14411073144110aad441109ad4411, 0xab9441109b94411083944110ab14411, 0xab564110ab1641106b164110ac14411, 0xabda4110ab984110ab584110abd6411, 0x8ad4511062d45110ac1e4110ac1c411, 0xa31451108b14511073145110aad4511, 0xa39451108b94511083945110ab14511, 0x6b165110a41451108c145110ab94511, 0xab9851108b9851108b5851107b56511, 0x73146110aad461109ad4611062d4611, 0x9b94611083946110ab1461109b14611, 0x9b1661106b166110ac1461109c14611, 0x9b5861109bd661109b5661107b56611, 0x62d441909c1c61109b986110a358611, 0x83944190bb14419073144190bad4419, 0xbb1641906b164190bc144190bb94419, 0xbb584190bbd64190bb5641907b56419, 0xbc1e4190bc1c4190bbda4190bb98419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0xbad4519062d45190838e5190730e519, 0xbb94519083945190bb1451907314519, 0xbb565190bb1651906b165190bc14519, 0xbbda5190bb985190bb585190bbd6519, 0x9ad4719062d47190bc1e5190bc1c519, 0x839471909b14719073147190aad4719, 0x6b1671909c147190ab9471909b94719, 0x9bd671909b5671907b5671909b16719, 0x9c1c71909b987190ab5871909b58719, 0x8290621072906210629062105a90621, 0x731062106b1062106ad0621062d0621, 0x62d4621083d06210839062107b50621, 0x83946210bb14621073146210bad4621, 0xbb1662106b166210bc146210bb94621, 0xbb986210bb586210bbd66210bb56621, 0xaad4821062d48210bc1e6210bc1c621, 0x83948210ab1482109b1482107314821, 0xac1482109c148210ab9482109b94821, 0x7b568210ab1682109b1682106b16821, 0xab988210ab588210abd68210ab56821, 0x5a927290ac1c82109c1c8210abda821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0xa2d4729062d4729083d272908392729, 0x83947290b314729073147290b2d4729, 0x6b167290b4147290b3947290a394729, 0xb3587290b35672907b567290b316729, 0x62d49290b41c7290b3987290a398729, 0x73149290bad49290aad492909ad4929, 0x9c149290bb94929083949290bb14929, 0x9b1692906b169290bc149290ac14929, 0xbbd69290bb5692907b569290bb16929, 0xbc1c9290bb9892909b989290bb58929, 0x72928310629283105a928310bc1e929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0x73148310b2d4831062d4831083d2831, 0xa4148310b394831083948310b314831, 0xb3568310b31683106b168310b414831, 0xb41c8310b3988310b3588310b3d6831, 0x73149310bad493109ad4931062d4931, 0x9b94931083949310bb1493109b14931, 0xbc149310ac1493109c149310bb94931, 0x7b569310bb1693109b1693106b16931, 0x9b589310bbd69310bb5693109b56931, 0x9c1c9310bb9893109b989310bb58931, 0x629283905a928390bc1e9310bc1c931, 0x6ad2839062d28390829283907292839, 0x83928390731283906b1283907ad2839, 0x73148390b2d4839062d4839083d2839, 0xb4148390b394839083948390b314839, 0xb35683907b568390b31683906b16839, 0xb3da8390b3988390b3588390b3d6839, 0x9ad4939062d49390b41e8390b41c839, 0x9b949390839493909b1493907314939, 0x9b5693909b1693906b1693909c14939, 0x9c1c93909b9893909b5893909bd6939, 0x73149410aad4941062d49410ac1c939, 0xab9494109b94941083949410ab14941, 0xab1694106b169410ac1494109c14941, 0xab989410ab589410ab5694107b56941, 0x41082000390820ac1c94109c1c941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x5c082000540820004c08200063882, 0x6d08200065082000648820006c082, 0x521020004a102000421020003a102, 0x4b9020006a102000621020005a102, 0x4c102000639020005b90200053902, 0x649020006c1020005c10200054102, 0x432020003b2020006d10200065102, 0x632020005b202000532020004b202, 0x5ba0200053a020004ba020006b202, 0x6c2020005c202000542020004c202, 0x4bb020006d2020006520200064a02, 0x4c30200063b020005bb0200053b02, 0x64b020006c3020005c30200054302, 0x5c3820004c3820006d30200065302, 0x4190a0006d4020006538200064b82, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0004c10a0006990a, 0x6d10a0006510a0006490a0006c10a, 0x5298a0004a98a0004298a0003a98a, 0x4b98a0006a98a0006298a0005a98a, 0x4c18a0006398a0005b98a0005398a, 0x6498a0006c18a0005c18a0005418a, 0x5c28a0005428a0004c28a0006518a, 0x4c38a0006528a00064a8a0006c28a, 0x6d40a0006538a00064b8a0005c38a, 0x639920005b992000539920004b992, 0x649920006c1920005c1920004c192, 0x53a120004ba120006d19200065192, 0x542120004c21200063a120005ba12, 0x6521200064a120006c2120005c212, 0x5c392000543920004c3920006d212, 0x5ba9a0006d4120006539200064b92, 0x6c29a0005c29a0004c29a00063a9a, 0x5439a0004c39a0006d29a0006529a, 0x6d41a0006539a00064b9a0005c39a, 0x6c3220005c322000543220004c322, 0x4c3a20006d3220006532200064b22, 0x653a200064ba20005c3a2000543a2, 0x4c32a00063b2a0005bb2a0006d422, 0x6532a00064b2a0006c32a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b20006d42a000653aa, 0x6d432000653b200064bb20005c3b2, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x564000000c4000000b40000009c, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x604000005fc000005ec000005e4, 0x7840000062c0000061c0000060c, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xe0c00000df400000de400000cdc, 0xe6c00000e5c00000e3c00000e24, 0xef400000e9400000e8400000e7c, 0xf4c00000f3400000f1c00000f04, 0xfac00000f9c00000f7c00000f64, 0x100400000ffc00000ff400000fbc, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x107c00001074000010640000105c, 0x31d000000ee0000015d00001084]
private def sub_c_0_0 : List Nat := [0xf95f33e760ee100066f706e11c289a706003370d6ce6003370d61df9c5e96720017b338168494e7f38800ce186709800bdb85709000bdb85308800cdd7b2f6e13bda003375ecc257b40066ec237b0005edbd77b1acdeb, 0xc7b8971f626c7f8a320629c360f8373ae78a75b0d800bdb9bf0a3816f875b0d800bdb9c2f6614c2b85f0cbe77cce49cf94fc34003370d63f6e49f3800cdc2e4eab927cc002f6670cdc5a338b8a1acf9400670c3386b0db85, 0x29ee481486e3023d9b78290019baf666f29f86f24e487d0fa5838f3308db43886f6fae09c383e75cf4414b9305675dce8290000a4a83a37169c8993bc0b8801b90290017b737e6ebd99c1c2649c918531ce20c778871e622, 0xbd853dc9649c90f9de9384cba0a47b06e7d03ccc23880520033766fc93921f3bd274cf91c33870b2e94c23e830e0adb78f60017b1f3bd21ece48ea94f73e0ac0066ec379c4148b93aae4814800bd986f38bd27c8e11cfbc1, 0xcb80a41586e7d03ccc238807e003375eccdef6f24e487cef99cf94f724f49c338707ee5c79be830e0adb782b0019bb37e49c90f9de93840523d837187056dbc14800cde3d9f43e970ce1c378f60000f82c3d11ec0033766f, 0x7a4e7f2a94fcad95f2c659cb596f2e02971c0aded86e7d0fa5838f3308e5db6ab00de1c5cc3ad6fa4c91bb8b72a54014800bdb7b33866ecdee0f0a615c2ee170ce1c7caf9b0d3e7ce4f49cfe547099572b657cb19672d65b, 0xca18501f8291e63c3290f6ca63d80006e1e0605b78f00019bb385eccdee0f24e4a70988f2464b0579330d64d05393b28e4fca03cc00670bd99bf11620c420ac005edbd99c33766f7060ff0a615c2f8645ce721ad951c2671, 0x19bdbdb810017b737b8670e26b0a36f6f6df40066f6dee05b7800bdb9bdc3387135851c037c3b6dbc0066fc7275400184c3461c00611c2585f09e72ce63db389840019c2f666ecdf7b5c1b84c939232564bc999372764f, 0x746001cabbd7c4f8ceb3b87727f5d3000bd8601d7956470ee1d1800bd99bdc9b78300ebde9156770ee4ffa382a6e75bd9d7082e09e3bad0e4e60003b576cedd1bb950017b338168084de1c9800772ee11bb8e0019bdc0388, 0x73ee4dd1615c2ef9f0cba20019bef66707079b9bc39f0ba271c983e056e55bde23c4989b13e2ac578b5d162ec5ee8c3739e74c7586b3b87248e1d1000cdee0f3739372ae604e37b746e7dd162f0dcef5d31d61acee1c9238, 0x7258730ee1ec3edfdd1a026fe000eb15073ce8c005edcdd9bef6393c738e86b392c28e89dc3b93fe8e0a9b9d6f675c20b7f75a1c9e23c7300dfc005edcdf9b9c9b7873e271d1614c72def1d0d67248e51c3b8744002f6e70, 0x5789313627c558ade91ff47054dbdba5138161cc3a7730002f6e6fbd99bb38383744e4f0a630c72e5718e3ac658cdbfbd2300e131a06ec6aec9e2e363ad8df1c37f000e0f37dedcdd8530b61870b8e71d3957260f86b399, 0x7079bc1f3a2726dfc7998075e53dca82bc4989b13e2ac56f64373d27b68091cbbd6f67584e04179ae41d6b996f2268383747582f925ba17406f4380002ac808ff95374ee6400670bd99bdc183e744e4dbf8f3300ebca7b95, 0x70e268a79bd6f8dd0005eccde53d1cb7b37a002f66707079bc1f3937b6e89bf8f3300ebde93d929e1b815b95c4989b13e2ac56e61dc2022ac8e4383bd6f79c8eb0417c4f35c80d8264e3dc59bd2d2e85c60be0e0003385ec, 0xc2b85f0cbe73f635959374080eb4378f20e2ed1e3b8f3aee74a898371add85f37f0019bdc33870de1bc005ecce05a1256716f01002d3cf6e8002f6670cdd9bdc33871345a1ba39275e3bc7b02b6f788db7b6f0017b337b86, 0x6fe1c1beb6f73ee19bc05a70e26b0a83fc2f865f39fb1acac9ba0400dee2c38bb478e8dced38f6ec551c68bb73a60de82ef400f79d418130200337b860de1c5f538b0019bef6e70cdc1c1beb6f73ee19bc05a70e269bdb72, 0x7161c5da3c746e769c7b762a8555d538d6ee4c45d9d673aefc131fc750098005ec6dcdc8131db400ef013000cdf9b9c93af1ac3bf2464971800337b9570ce1dbe09a6f6ac9f13e30b2ac8001fc402f8559000cdf7b73866e, 0x778e3dbb1832a8e75c68bb0e000337b6f73ee19bc05a70e268133956f88e5c63740801bc38bd5768f1cfe2013b4f01bb1d62aaddc38000cdd9bc3838670e269b7b7873e169beb7f3020adcab7c56588d1c8d6718dd02006f, 0x7161c5eabb478ebbc780f2302e3dbb1d717ce75c69510de0007918371ee74eb981000e0dd6bbc49c2f9ed39c1e03c00066fbdb9c33736f73ee19bc05a70e26813070c2b85f0cbe73f6359ba0400de1c5eabb478ebbd1b9da, 0xcdc0acec2724e6ee1bc8260de8e4edbccc461c5c93af1de3c0006710e01002d3d50e2002f66702d092b38b780ba1c00037d0de1bc0066fbdb9c33702670ce1db789a6f0e7c2d0706f6dcb0a83fc2f865f39fb1acdd02006f, 0x7198690123875cdec370737babbc005edce08e1dc614c2b85cfde19470001efbe07c2bb5bb8003b4e11d9201564001c186e40200337b7c3b40033763a306001e4bc87949c8c0800c22df44e381710e38ed8f07963c80066f, 0xe6f55cebad56075deb3820b61cc00670bd99bcb438c29e09977bd10de8e1dc37b3fe54c39bd573af41de24c498000eb15673cdfc005edce0ecdcae14c2b85cfde196f8002f6670cdd9bdc186f04c175778586f0ddcb40d6, 0x19cdc5bd2720003370ef716003370b970e001b8392498e08ecbd273a7fdc100049854dd7b820001cdbc3be498ac0005ec30093000383ce17b33786f04cbbde886e708de0b4180718f19be14f6fe8e1dcbb8498decff953, 0x6fae11e2a0173200079611770ac958382726dc1ccbcb4a0301c88c0001845dc3b9302e64ebbcc73200308b951e4759dc2b2560765c13734a0301c8b990019c2f6168726001c1387720e4dcc3820019bf20b980019bb21393, 0x3b293739b8b17ae4dda36d0e4ef02e05b746ea70e1bc72ee25d293273416c0038307ce94005edc2d861d1000cdede9d0800c22e54792734e41cdbc3cc77c759262b2740001b8373726931bfbd2404dfc00181c22e54601d6, 0x17a3000038e4722f40067049426c0009c1362684d000cdee184d0000b788c39000c227547918172a60c601d6796e655837f0b6e405eb8f49a16c00181c22e54601d6796e81c43cc3aee844d3a270a754c18f26faac1bfb82, 0x5788d26bb97719c9f13e33faac80038e7029344d671560934005eccdd9c0b43786e09286b3a2c32ac00061a702ee15909a704dc039a4c7a49340036f0de604eb8000b6604c080070e301b81810002687909b70ef99c9381, 0x16c600c00000af11b7d180934ed6723b8ddc60000706160ee0006fae54eb1dc3f8301e0aef180001caab23ac770600260def450087478cdf40002bc46df4ee0736f0ef9261dc000dbdc62b06fa00338bd2724e2db7800, 0x472809bdbd2138601b805c00010708e12c2f84f3961a13609837bae4021040038e770769c0a01138eb8130413b8ef52838208200020ba504c271bbbd30b8ef5283d47199cd771d96e0e74a984100016c798f300016c381fc, 0x746541e339e1369d1c41bd0019c2f666f2d0e30a79bd6f68e0a78007078b8ec8000b626cc00000b79c4a98003ae7f0ee0f330ef38600410b80002d841402ef4381dc6ef9c9c961a404171ea3a508200337dec75cf4438392, 0xb0003375ecce0e0dca82bc4989b13e2a1de2e7393be7d4ddc2c39e7c4f8d768d80b2db5b89fd3feee5d79502d0eab16b783780f84e36e264e69589697a0e6c7a03e0019bef667077c1682cb786f45a0febaf7705582c800, 0x5dc169bcb7546e09dcb202262f41cd2b1080002f6670cdee0c15e2372ac21d79686e8de1c309c0dcdedf53c646f8bddce2e3ace781f05972c3d101000cdd9bc101d871ede420040000db9b91550b200337956472dc1bd89c, 0x472e042000077cbbdcf37c0de270a7bea04ce45c20f237a0fc1f058080ea820000bdb9bc2109c7221030a3806f676de63cb4e410000383ce19bef6042722175e886e0e8df04e24a78ce8ceb03f714e79bd8592aadd8203c2, 0x19c2f666f7a2161c93732d02703a3aa6f6165f51551eadd9ec24f562ef9eabd70b409dbcb753b009c0005b07c3c80005b5641740038404c1bc2024c0e8e7de8aef080000133910de27317bbe5dedf0ec9d6080e8dd783f, 0x728929ce03f1e8db9b918630ae91d424f6dadc4118f40002ec6bbbb49e002f6e706e98570be1ac339c91c000cdf7b7382386f78530ae173f7864ed800300099e886f402e4dbc07478d8bcec8407083002e8f273ce8c13827, 0xe0002f6e1460e10837000bdb9bb3866f7078541fe17c32f9c6b24a6e8dcdc30701381087a3d10e81b9e33b3746e445d0f573cdb8c30420019c2f6b83bd985014e1a0e05a1b80427a21b9c22380e8fa84e615c2f867389fb, 0xcdf91d25000cdd90d1c000cdc08010000056e07118bd6dee304dab004c1bd778717a2615baa010e83c1f53bc30c8080038c136c1c3720230c00337b7930a001c9b9f5de09958bd5760bb8383bc2d4939d20f4000ec5eb1fd, 0x1389cc003a307ee04c28d846ee58778003ac161cf0d80019cc6c183730e68eaa382649292836e6e49d05c8b90019bb3782bc462e477e7277cbbdf105a1b0de5b6952172002f66454e8002f66444a00033824ac8c92800670, 0x1727f42d36e6e49cc78bac3fe618a93bc6ea7602d0006dae3ca92730001cc133d50b41bde8a010e8f19be09c29ee35ce0ef72276dd80ba72c9ccfe95130cf0dbabbc4e47f4002737109cc005edcdee1b0a37e3b09cdbd873, 0xce226db81fb04c1bd778717a2db500874262fa82d06e562f40148001399c5e961a1ece2c4e000c2585f0994f7cf9ccfd89b6e009837aef0e2f45b6b754021d1f53c60dcef1e80205621684e00004c1cc3789c7a2805c23d5, 0x300f441302700075c138f330e301de8417b29303a1816f009c003932a6601bc0260de269e8a010e8f19f502707ee8ced86e7b03d158b76760f55ebaee0e01692718274809c0005b05216800202c242730b82973984f0d393, 0x561c820b777743d8a7b926fe2f44d3811ec0002da4d29e0002de721ec0002e1d772a270c38b972654cc01fcc26de1e89fb0e8805d98f300016f0b8b900016f0909c00009cebba50b80002e02704e000eb82772aeacc3a01, 0x1c82e3d130e000ab09a3020007b14f6f05580005830053c000587263d8000583ae7f03900030e0ac390581ece302c0000b6dbc7b0003ae61c600f63b8e782e8bd0b0559c094f6f02682c0000b6e1ca78003ae3ccc38c0, 0x60e809260f30e46047b3080b8dbc2c03f37a76c371846eae35cb1822a2eedd82ee562f41ba0000b054db7800404931f53080005582e1d70b0ac1838000b61c55800040453d263c64e6000c39d7402930001563ae61c3a202, 0x40080000f30b875ca99fc7a2804c03936f01d1f509a07e6f4ed86e1e8551d6b7d000809260f30e4c21b78f660e6042c14f07e6f4ed86e308e91c6a726f4dd9d68f46f6000798bb6f2de8005ec07edb5b89d8046dd9bc800, 0x70c0002de2770c003385ecc4ce1400380704e080005bc48e080024c708e00000723023cd399d760e3bdbf05d6fe001ba0206fc0010124c1e61c9b78583029cd83b7b07e6f4ed984738e59beb6e6ec081b6b712a20800005b, 0x6fee3c20b9471e001c80c07280001fb90000e01c41d707c1040005b082611ca83e3b20f80038c6fce3c0002b704e15c3387716e300038904f8b1c58007103ccecb890009cd2662f71000079b8770e001c1e2a70e001c0386, 0x726de03a3ea13476c373bc7a02f87a36e73a00020b947360007b38a728001cd8417281040038c308e6c00390734e6800181702e680038f1c2e640039730ee01840e21c0386f10e10019b8700e0000930a79564e6101cb800, 0x404930c08f30e453c7b0586dedf81f9bd748dedceba05dce8800202498dbc2e0720b0e5cc0b081e6c1dba03f37a76c373757aaf09ddab173e3c5d68236e2e80005ec04608c0036e6ec2fdcf8000b875ca99fc0baf4500980, 0x6eaec8001810b4ebc001816dceb80023975c8e4003ab758eb8001816de76dd6000752eac002020b0930c08f30e46f5d48007348e51c80074c8e51c80074c0fdd30000e4175d300074ae99d28001ecea9d3000718e89d2800, 0x6da9280024c6def75ee2ee4700002c1833aa000c1b9876e7551c3b84959c44da500e69d04d38e70260c0066ec92ee00066fc90edc000727c4ed800390768ed4001560e46046005d7023c1cf1556eced00036f5dcecc00307, 0xbd99c0ac15800009d39a3b4749d11d000b389d13a0004e8e618ea74001676cf31b730002cfd9b6369d00005b4748e8006704748e8002020b03cc39181610931b7b7e07e6f4ed86e7ba8e17724a740ded28000610c1c78982, 0x73c2e9cfb9c1e23c40007313476c378265def45008747d4dc9c706e6dce4dcf0f117ebb9e81680019c2f6026722bbcb42b17aaec1770707789385fba46dc5a85f80074e548de371748ea078a4f1e2000139592b09d1db800, 0x3ccb51cf3fc938005f83fc7f8005f9bf4d90ff0000b6738b50000b62c0b4000cdc2c058000c2384b0be1307f869c9e71136dc0fd8260debbc4d0717a2805d1b9e0e81005d3ea7381b8b40bf262eb5e83711e27f878800, 0x770000670e62d13c9d4000cdc39873000cdc33867000cdc44c89800cdc32064000b8ae39c8800019722e233071c00198b32b8c0300000acbd9833100b019993346660160032f660cc598c0500a00016d21a4f0019c121a43, 0x2e05bee396f0017b0b73bf00176ad4a5a77c0002e1d73f8f4500b842a69a16fb009e2ef40005b4d09a00005c1e675ca9980726de04d1fc7a28043a03f37a76cc221e2271d6332ac774003382ac5580032f564772001cc31d, 0x3b661078bea0169d2b9bb8772032d2bba9ceef5df38e4b4716fece12debdae38845ee5c1e059dae561186b3dbdd7d1ac38e00075c3e190828f00000273ae1701988b9a45c00038311622c003830660cc00383108210003bf, 0x1340fcde9db30802f2f55b43c86a33476558ef40066e21e43c0005c3ae7f1e8a01708601c9b780e8d213449fa325d1dd000bd85d0ba0000b83cceb80a49e7f1e8a01300e4dbc07478c939c209a07e6f4c1e5eab6321d4153, 0x38a101f538e7756b487b5c77af04065619c2ee0b7bc41bf71de290f00171ab233078a000c24718ae529e2000bd8528a5000cbcee6db39861eef9e0800bdd7bdacbbe0003cc2e1d701493cfe3d1402601c9b780e8f1927153, 0x1597aad8c821ef22504905c843c0006f04cbbde8a01708e39e3bc80017b0bbbc70001cc378265def443a51b9e4b91c70001e6170ebe5eab602c899fc7a2805c2180726de04d07407e6f4c18c8014ea0a99db308f1878b91, 0x46dd453bcc0000fdb6b7104608c001802a6f22483cb00075c79a016f01d1e3040cbc9d1e480c772ee1cc19092f13ce00dc9b2f280065eac338637bb81bf71de2bc9000170799d73f8601c9b78134f450087407e6f4c1953, 0x7501013a2e4796eeaf5dad782d710d00cb4af3185350acb610cdc541be42a723bd1d28680066e1d23a40005c3ae3cde080cac3694c21fc7a2804c03936f01d1e30f107e1015809a72397af75b761a66eb145421cdb9b91bc, 0x7e6f4ed86e308f1878840560e46ced9eaca66e2a0a621ce71b73721e86d411bd01febba3f3d54fcee8005ecce058cb18001e6170eb9fc7a2805c2180726de04d07407e6f4c180acbd56de339138a610789533b643de51e8, 0x1347f1e8a010e80fcde9db306611e30f1722715c200acbd56c87bca3d0ea10d459ae6f21dc25a7737f4065a5774c45e626834cb7e4790f0017b0d31a600075c7985ccbcee1dc80c01458ca99fc7a2804c03936f01d1f509a, 0x14e2900005c1e675ed2953300e4dbc09a3f8f450087407e6f4ed98478ce44e2b8401602b2f55b690d450d14678f3a10f1d28df1ce8e8a41480002d9d23a4002f614628c000c0393941164b421a000170799d72a6601c9b78, 0x43c7e261a9152f4babf2bc14800338291522003382a514e0002e1d71e797aad9fc7a2805c210f1c002d7e984300e4dbc07478c3c41f840560269c8a74b4b585dc3b91497ade630ab3b5958699bb691508736e6e46f011b75, 0xe8f19c89c547a101c23ea560268a980b01597aada7407e610789bd30676c3710f5fa3805200c772ee1cc573320b9053c9789e7011da581b827c80b9c6dcdc87a1bc6fa08de8375762281770bbac4f55e1b22adf60595cde, 0x54ae62b9a0c202b7e27c5d10a1fcb6a3bb8d429913ba6375f8333ff8785a1de800805100b43ba0019be142df0009d1cc18654a001c187b30c0002d821042003370210420002d98621e000eb8271e6170fe3d1402601c9b78, 0x5d74770825e7960002e1d73f8f4500b84cbd58986db4541512418e3794003370e31c6003382a05400032f5c778af14000f33ae09dbc09a702555bb0f030a8ddd08594021d1e362f3b2301c20f2080fa80565e4e8031dcbb8, 0x79a001dc80bcbd56d7e866a90fc59519909f2b2922c479a000eb85c3f8f44c03936f01d28da684b9462b8a247980001385c3aeee4c03936f0269bb1fc7a28043a3c67228f5c200bcbd56c71b03900a46a432a33360e5625c, 0x30a43dc09556ec085e18d97a0ac6d2c542def29985633223c1e12bb61b6b1e28848de8ddd080b0149d1a42a06a2868b1bc734c655e5bcc0ccf34574110f0b7e061c07940002d8ae15c003370ae15c00005e5eab7201e6a91, 0x714299ded61770f14425a5080c35e55ebbdc245169247f2f2800383122244000273ae17079e5e726600fe3d16f0ac10087478ce451e9c51481746039ec5e765c20f21343bc2c931746e28533bdac2ee1dcbea6da6086c153, 0xe8f185205d7478bcec8c07083c9c50a656026877b9e0b24c4e2a3dcbc9d1ded61770f14423cab3a824c32df77a0001385c3ae3cdc8e5e726600fe3d16f0ac10087478c8f4e28a40ba301cf62f3b2e107909a1de16498ba3, 0x78a211e5d9db3caecc8bcd79d228e009f8baf3c0038305af38000f3cbc9d16f9c0915031e63cd00012c2604abc6f3000383094128000f33af9793a20930cb7de580019232af1bca00009c2e0f33aee44fe3d1402601c9b78, 0x7227151ee2f3b2101c23ea560268a9e5eab69d0520c00bae04c28f273ce8c6c0591de55487a377144c5bb3a114c085b68f0786f086cbdd77a381e53cfac2031dcb984184062ea3b92f428b682100075c138f37239793a3b8, 0x78cfa9c2040042e91d51bd0ba76cc206e71ae75770a41e8eb5bd02377608810800cdc088110000b66130d3936e026c136715def4437a010e8f182009a6dcdd9cf8d917cf0c520000b875c798273f8f4500980726de03a3c6, 0x560031dcbb8731428b6ba3000170eb9fc7a2805c2180726de03a3ea93944cb7ab00008082c24c1ece01c41810e43cd399d760e7581f0ef73c16498b6d37aeaaced9e3227640005c3ae3cdc99533007f1bc3d1134ac03a201, 0x7ce287f18673c1647a83f702555bb0f0784bb9ee8ef17cf0cc2a377424c5b6baa042e440508408d71ae3bc5338ee246c9cae6f303fc3c7fe5a1de800706118230004e6930c08f30e43d82c20229e61cdebaa3ace7810e5e, 0x3aedbcab072cbc9d0ec9863ace782c8f537a0fdc09556ec3c1e12ee7ba0f8778be7866151bba1042e46adba31c0ef5e5c393c885c33bcc9fee8c0030730e9cdc0388404161261811e61c9cb9d729e3d9b7956cbc9d0de9d6, 0x60f9793a1bd3ac0f9c50fe30c825cf0591ea0fdc09556ec3c1e12ee7ba3bc5f3c330a8ddd09316da085c880a3c885ee33c5274ee246c9cae6f31e532281efd43f9ea7ff128b43bd000e2183a020b09313998172ee0079987, 0x338ee227c8d794f3c00307404161261810e43ccc3a7304e75d841bd07ee04c2a37742759cf391cbc9d0eca092dae8d1dbbd7960c0424b8b8e18dd18007060c01800030e9cdc03883ae8082c24c3021c9cb8f329e3d9b7956, 0xcd10e028ae15f7ac7800060f6d203c4615cf4800380710c1cab2020b0dbd260f34e61c8c09873aee5c7b3a33ace782c8f537a0fdc09556ec3c1e12ee7ba0f8778be7864c5b6b8a754085c8e5e4e8210235c6acb71de28fe, 0x1ece20ebb074049307987230261dcbb6f0b0559c03084e6f3dd19d673c1647a9bd07ee04aab761e0f09773dd07c3bc5f3c330a8ddd0931714ea810e5eab6f2dcc59db3d595dcaba21c031e6da5ac2ac03c30d1c0f49985ac, 0xac2c89c880bab637050581656ca66ce105fa84e6f3cf00016c163cd0019c01602c000ec5eb20077a001840726de160a798172f5842e9db0dc610c1aee592f42468f43d0321b746a202e8c000f37239787821777b59478000, 0x4e9cc39187700e5d8424c1e797ab2a741e01741f9841e2641e2bb892e960e05c7b8c76c37183042e46ad939746f55e12b17a0eb5deb7979af0d00396044f70f248d3d0321e7c6a7a40013998772ee0079a02cbc9d0e0573, 0x516bb9d185a778671393a47a4001b78580b83ccc0b0704e9cca78f60e4c20c3b97700174ed86e308f5558a8b7a0eb5deb7979ae91e1969400e581110c8ba37050581656ca6cd2bca9f2a5e3a8b000dbc7b14f0b0170c0b07, 0x380961e93c26eabb9d199c7a0f4dd239d7a40002d9fd7a6001778ef3fa93558e1a3fa0018405804e3cc392736de604a78f67a597ab2a741e01741f9841e2641e2bb892e9611d9c001460eb9ae4b8d585915c73b61b810d5b, 0x770e8d2c3c23b61b9eaab175ade5e83bd79af0d00396044f72b9b22476028c1ae454a2114590c3c8fae46bcf3d0a2c000723aedbcc0b076109cc7994f1ec1607805d3b61b8c20f107e0872f55b4e971ab2dc778a641dc497, 0x51758d8dabc952519e3bcf1b513e2f8e0190ea06d800cdc3686d8dcb3c3680016328d2e9e78003ae09dcb85c610dbd8398170061d260f629e1c9398581e797aad8211e09d02e9841e20fdc8bd2337270063b97306424a1c0, 0x2c1219ce8be2c0001816de3cc2c05c04e9cca787261061dcb8f6701978108f00ba6107883f722f48cdc9c018ee5cc2743212512c23b380028c1bb8ae6b90539db0dd56d913a37aaf0958bd075aef5e6ba47865a500396, 0x772e60c84944b036eb1169202db9b90f4046f40502ee784084000721e616013a731ece01b794fcbc9d0108f00ba6107883f722f48cdc9c018ee5cc1909288ece000a306ee2b9ae4ab713c580e0191241e416900016c580b0, 0x3098684d826ce2bbde886f402e4db80746f80fc9f15e2d2578005e0bbd77da29690017b09e95e0017b0b88f00017b33815e1b6001840f64e6e5cc085829e3cd83b6f0e4e472f2740423c02e9db07e6107886e7a466e4e00c, 0x78a368ed98372356d773dd7a0e745f8f4786db8872435171bce29e4912af00005b516a2c000e01902a675a8b0019b8548a9000dbf2f3b8772aec61d62ac6cc1218001e609d39b0830ee01cb9c047627e5cb9c1b47380005b, 0x48e91c0027349c93e603d20017b0d01a0000e00b194678f301d18000b0930c08f30e4c20c3b8072e808a79bdcbd56c108f01b6e453a1ce1b5429dc2bc78a66d5e00030ec212636f0b053c3918172ee01398f3cbcee1dc80c, 0x1e6558c39d70e41700565eab60846d8f02bce8c1f9bd30602cd02747a546dc749814eb91672493a42d245d287a677e06bf712c1b69cbd4000e0c21bd300016c5a0b40019b85a0b400016d24a4900091d24a48c1a92400670, 0x578e8dea1c0477178643d7750f5000202498604390587009cc7980acbd56c108db1e0579d183f37a60c059a04e8f50734507ae2d069c98918938efc697a8003370d31a6000899a08a0f5c0024c302e010114f0b0dbd39827, 0x13f2e62f113794f5c73168a373c8292e61a1468d2de3ae04642fddc6cd071dc31bac314ab1581656f6000072404160c0b086de93079a7304ee032f55b0423c06d80b0149d01f9841e2578de9833b61b9ba3a05dcf75de3d0, 0x75d8427430c17ecf3d900061c2c24c71275d838721e609d39b8040453cab36f72ec20c08f67a83002e8f21dee79c09556ec1645f3c36ea6f5d518217a61487bc25dcf751bba171597aad80b042680780db0149d0e023b, 0x10842c064e18de5bde53eb9d617ded0001ec8082c24c3021c879a733aec1dcb8ef37ae281080bcbd56ded3d78d4ee1dcbc50188648746f7b4001c020229edbcab65eab60847800a1cc5a28dd087b3034294f2794f31fabda, 0x17a61487bc25dcf751bba137ae2b2f55b0423c1c8a747b0f686d0fe1853aeb2bca79885c4210b7f0f600027360e161261810e43d8799d772e808c3b806106f5d50591dee2b2f55b0423c1c8a747b4824efb98b3d595dca17, 0x4e8f6ab2bc5412ee2353da000e01c48f6404161261810e43cdcb9d70ba6f4600f2714e450b884216fe1e588bae4f68000f6404161263893029cd8387261061dc036f2ac3ccebb977a83002e8f21dee79c09556ec1645f3c3, 0x3023cd3987272ec1cebde3180174790ef73ce04aab760b22f9e193130a8ddd09bd714e472f2747b4f288cd27bb95c86805130d009edbb978a864423cb7b4001dc31bafcf6c0007270075d263893023cdc08bd1803c82ee5e, 0x6ea6f5d51827bae2b2f55b0423c06d80a4e8f60b1bc7980524a454734b78ded1ce7bcf600030830ee00390f33aee5f2f55b0423c1c8a741b43f8614ebacaf79e521710842dfc3de00012845cf97bc0007b2020b0e0126389, 0x1979ef3db772032d2d61b58c35985a17bc0032f562adef69dc3b9018cc2d63de001586b9b227b4001010f6498e2479a733aec1d8436f0e461cc0858700f51c08bd30a43c603c25dcf415885d1e43bdcf1556ec1645f3c3, 0xb0e02b98a7263742d0b0f7b568ea391b1cd21df0000498c1d84187302dbceb8f30e4171398270ba0846039e282e045e98521ebb9eee5eab636dc8a74770aeddcbc5018864425a5796c36b95d063ed42ed1e99f34b51dbdf, 0x5dcf41588f21de555bb05917cf0cdebaa30597aad8f01b6e44053dfac35cc063b9782e618db48ac6f81865a3b62c61f0b386b97a976dc642e211e58bd000dbd6499c5dabb4001bc5dac30d7ae0962bb400608c12d9df0800, 0x3cd3983f3083c4c83d4000605838723aedd410b91cbcf506005d702615e13d827e2f6ced62adef69dc3b978a864423cb5da001010f6700931c4a73610dbcc39810b01c9838f33ae084c293f7bc1746039e282e045e90f, 0xab63c13a3b8730649ea39f0ba3c86c39e784824b68bd9b22f400307712931c01d74e61c87998740597aad8f04e9676b13d4180174c28f21b0f61cf2097705b5ed4d9ade4fc600003ae1c8c0b9178a211dc85d702865e5bd8, 0x516648003926e60b87900004e3cd841592685b25c8c0000c1c3914f1ec161b7821cbcdd5768c017a3cacf1d9322175d2374740e75770bd0019793a3d47b03c80030772e605c4a4c70075d398721e661d010216eabb46065e, 0x186e59c48006de931c0187404e5eb0b91cbd56d772bb7badcd45bc96e8001398f338a79244b7300016cdf9c04e8bb4001d70b009c2e0724e63cdb7987404e5dc03b9019585c8bc510997aada741e49f91dc0b7aa7155dbc9, 0x3ae161260f3302809c039730edbcab2730e40fcde9db30661078bc572266ddc80cac22132f55b793385458df08afae05b894bef0dc90000b66130d671c2585f099fb13609977bd10de805c9b700e8fa8372ee7aaac5d6a00, 0x190ea2280da72cdf50536e6ecdc45e0bc00075d0124c302c202c0720b809d398f36de55b2f274b3c0fdbd8c037a76c371833083c5e2b91337675dc80cac2210c94b95dadd1eaab17a0eb5debcd724714f340b912114c9000, 0x1806485e0201b4799e4c5e38a3c91dc0b178001c00f0190f5dd41e60009303936f4e63cd0130830ee01cb858302c1c1f9bd3b61bb2f59db3cbd11c274ab60846d8f02bc2f5bd8c0306029d1984016681c8aed3bedcde4913, 0x3083c4c83c572266c423b937a76c37020042579b70a421cf41f5ab1578f54600003ae1c9260586de6058438030e809cb8f34e609f2f59e772032b0b9178a2105ed5b0423c06d80b0149d01f9841e2578de99b74660cedb7b, 0x72e3cdc00585dcf54c20f178ae441f99b772032b088437a76cc195ecbd56c780db4e87386d40b38af25c928bac677d98192ac49f9050001b63c25c992000809263086de9cc799d7302e5c2c05c0e59793a0bd7682f0c303f, 0x30e9cc79a0229e2f5da03f37a76c3718301597aad8211b63c0af3a3040decc20f172202d3a3b978a030420bc336640c30c01e86f1e83ad6dabb9bd0227b8828f33eb79237ce2d13044001261813aedbc3905c6109ccc3a02, 0x730f51dc573ac2a94de9db306029d182001679a352ed1808283fabc00009d398f372e61d84391816fad1e9c597837c6f5c7414001f6c0d2d0300000271e6c20c3b802b84e4b7cbc178000391d70b0dbcc0b07700c2126397, 0x445a45e800ce08fc11000bd852c1080061061dc039740453f2f274ab60846d8f017aed0c215e040089dc2bc39c36a850200008082c24c0e4605b79d77003cd3995672397aad8211b63c05ebb407e6107895e6f62f13a022, 0x6e876e328e2191302add76424bd5a3b927b80025e4e1512e4800670512a24001e83d25a5ba0001e69cc1395630e75c2c03f76e8e9d11841e22f4a5c0c06819c102bc63cac17a0000b69655e00004e36caf9692960002da40, 0x3b661078bdf7c7194713e4a4f56d7aa12724f7c0005b152f90002731e6f88e49697c60002d9c87c4000c39d7040af18f3de2e619e063df000808a7b8004149e89af57bc001b7a4c3023cc3939730ee002c20207e6f4c1a50]
private def sub_c_0_1 : List Nat := [0x3892f1ee000ce08f11e0004e675cab18161061dc03972d09381fbb7474df97a3dc7bed1c46576ae357d0f465854389f2113a4f0fa2825c1b50e6828611c4001260f30e4605b7a7372e61dc0058404bd0b424e07eedd1d1bd, 0x5c8389f38e2000809260f30b09cdb785c0e475cab181610e01cb98749c93c1fbb74746f4c1b7e5c94de938966ccf1c60431ae360c6d2217ccf15dcaf742b351f3800700f7df2af57cc001e95087ca001ee5057be0002da3c, 0x7d000079a7361061dc02bc49c93c1fbb7474e88c20f12debd64a15e980f9c00202498604390584e609ca78f31ecdbcb424e49e0fddba3a37a60d28184cbc02ead8204e87e0109d243ccf169bce919195d1c9a3be44ddc45b, 0x18164ae406ba6ed1eafb2cc1e460d1c508fc0033827d850001010584983cc391816de53c7b03f37a76cc23e98163ca038000b6fa5f4800cdd256268a57d2001398f33083c41f9697d0691f400060ee89bf5e1bc46948d36d, 0x8cadf95e23a7cf4146d03f76e6f4c1be819079a772c73c744e5e47e2b71f8005ecce056cad8004e6dbd0124c3023cca78f62ac160c39d70b81c9cb83f37a60d5eac77d03215e16849eedd1d2503083c64ac0705d0a1dc046, 0x3f8f4500b842a6af0c02b077eb1e771fc000600a9b9391b2716398000016f09617c264e0f1c8da9e001f3abc07eedd1d47e92856c9c4bc8fc002f6138270001261811e61c82c39770061d842736de808a7a4e49f301d1968, 0x37a60dd12506fc610788e2578f9e828da8fc579ba494a9f3ba451fc326b1c622bda4f66c6040c0d62329b8e20008082c24c1e61c8c0b6f2ac0fcde9db306940c23d308a9d2341deb36003370c4188002f61933260002e1d7, 0x92f6d18f2c7b0b4c9a032765f83ad6800bd941e4a96eb68000b4d771176b40066e182304002731e661dc0308744610789732e2f9c005ec2e25caf11710009cd0124c302c21c03971e6161b79873ae5582e07249e0fddba3a, 0xb676ed5c31a4f89d959b0aa709f0002020b0930799816de1c82e39757953c1f9bd3b660cc2560b494c988b0a1f4312f5c704d07b8a148f3dc002f6142284000eb94f4043d9c036f0e4172adde2b5b7855e3459295d8adb1d, 0x183705b6a570001cba4c302e00c3a731e6c210114f6de1602e0724740fddbabc92856cc20f17445be451bd3063053a37e1b4942839ee3369f2ceabb4fcf54f70006de1603905c4f8ad53cb11a6c9f00036f0b009c3905c, 0x1829d1e71df81819ed6a1e016af24a54f3dc64edb1ee0009cd0124c1e6161b78f60e4170ab1d730202cad83f37a60d283743083c58f2c78b34c8cdb3210b6dac2bb8abf64a14a21b6c00079b2fc1d83da032b5716990fdb6, 0x2d09392783f76e8e9bf0e27ce386329ee89d6b6db1931c40002dc94898296db000cdc29452800cbc02eada1eb5a00139a0249860439058610e01cb8271e661ceba3a1c4f9c1fbb737a60d2824e49e5a1bf0e18cadd2450da, 0x8a2fa58f5c5000e000700f4d0c018326ea294500005b4dc9b80005b389712e200027078e44dc4000808a78f60b08ea5e392513256143b8aecd1da35e13dc001398f361061dc03a23083c41f96f178e44ad9389782f000273, 0x4e61605ee5e04156d4b5c50019c14b2960009ccb424e49e389f1c657c97172f55b1c40010124c1e61c8c0b6f4e6e002c14f1ec389f1b7e49c93cb44651c22f2603a37c80fddba3a37a76cc1984578bd4f75c4425452140c1, 0x809260f30e4605b7a732ac160138bd4740fca5bb7b8aaf24a16849c6f4ed9841e2f3a060340665a6ef47363cbd2d2da969066ef5d60b48c297a0004e6809261811e61c82c03f37a60dd137e3083c4708c83f977800027, 0x1e37aee5bbe6b66b848df9b6704566a903994d61a046520002d2db36777e4003804d0bc288df8000930c08f30e41618418772ee007b36f29e80a1403f76e8e8de9836fc36860ddebbe000b75b458f778005ec9d5224b716e, 0xb03d8eb987b8a2f51d03f296edd5e49427056cc99841e2e88b796837a60dbf2f44e90a24b83481977e274511c2c7a82d690c066eb05f85213ba450c4b36a40000272ac75db78584e63cc3905c68e0d14b03f2962f528184, 0xc1ecb7058000b610821000404930c087270061c79b0804e9cca78f62ac1605ea3a07e52ddbc8ab8b2509c1933083c5d116f37a60dbf428bbf25e274510683858f40c9dd66c622f4000809261810e4e0079b0804e9cca7956, 0x270a41ba48a5e89d1e71df8180d019c973f85a6f1bb81c219d0f44e8b36486d31ec17696b05a4622388002020b0930391816dee00c3a731e6c20c20f17445bc1f9bd3b6df92504233772305d5f658cb707e0b000885a0cd6, 0x3be38433c5463d768d9d72c2369199085abf0a510e16000c45855cfc220002d8a5c1a0002d9c4c160010124c3021c9398f32ac09ca78583ae3d984187700e5c1fbb74746f4c1ba24a0df8c20f12d03885e94bb8aaf24a193, 0x404930c08f30e4161b794f07e6f4c1b7e1c2321e46180008092607270009d398586de53c799871ec558eb9814740fca58bd76ef3a0603492f0a1dc0332d37147149632725305e0d78e6f4c1a506fc61078b7443d229c7592, 0x2d30a1dc616c316da2a0da63d422ed1b323e19ca1000ae5846d211f23e0002c24c0e4dbcab1d7404605838f307e6f4edba26fc6118f33210b39eafc161c386cde473bb7741b691f8dd14ca1143bd647c0034668b78f0d800, 0x9165dc004eca1ab930e8004e63cd0114f3ae61cc20f107f632c2d0d3678583061c001612b9344c2c00079a732ac09ca78581ecc21c039730e75ee28bd4740fca5bb71c5258c9c94c17834a33c76fc61078bce8180d019c97, 0x4e63cca61d39318740024c3023cc3927304e5582c30830ee5dc00f66de53d010e207eedd1d1bd306df8c20bd2977164b3c73265093a42892e0d20661c63cfa46d0c12ee5080005bbbc9670ebc72ef265721770017b0bba59, 0xe4161c003f37a60c05d5b3f07497ecf4c3e0002c24c1e61c8c082761061dcbb801ecdbca7a0207eedd1d1bd3b660dbf18479c3c93a65e326fa46d0c12ef878003e72bce8f0e80007f8755c0213a526306000c18ae15c000, 0x10000101058498604798720b875c1f9bd4a172311cd24f81fab062400061da3affabf83d96623000809261811e61c82c38007e6f4c19f83a4bf67a62200053d010f67016d305e20c420002d8a547918710000404930c08f3, 0x37a60d2837e78e518b1e1e818f8dd18e18cafb0670da9d83053a1df85587cc9e21828ee31257668ed1af0e24000809261810e4161b7a731e6ee13a03f76e8e8de9834a0b4f115925707e4a61d39e903b12080c48001c1880, 0x1b53b2868c163d87f1300070009de3a3a79d8713a31ecbd870002020b093079872302dbdc00272848e81fbb71c58330ee2478e6f4ed9847c76b60631e79c3cb0e625000809261810e416184187700e5c799421c40fddba3a, 0xc49895d18e18ca33b1302e850ee30fa89205185092b8b247e4a61d39e903836e0ec1edab12000cdc40881000498604798720b0c20c3b8072e808a783f37a60ca123a76e38b061462c7895bf3a31c31946761dc48f1f0e3ec, 0xb08e81fbb71c5831e394237a60cfc0213a50384549a850ee31286574687b13576c4a001a3b46bc38980020229edbe7a51d5c989400202498604393802ac161398f330e75ca123a07eedc7160cc3a58ca33c737a60d2837e, 0x791894002020b093079872302dbd1d03f76e38b061bd3b6613126251e587b0e6240009cc799d72ac53c7b05807eedd1d625570530e9c0ec4e22b0760f934daa143b8b258940038313189c0020249860479872700558a78f6, 0xcbd87f15000404930c08f30e4e002c37e1c45091d03f76f833126251c258ca33c737a60eb0c28c516b70fc6519d8a4000f6c3a58ca318432715306902929195f1e28000809261810e416079b6f29e0fcde9834a0e8df1b74, 0xe4170ab1d70cedf87083f37a60d63a8963c64cb19463b6940c20f18e7348811b38c376b0584a8174c842e2b00159006564000809261811e61c82c38029e3d9b7e242848e81fbb71c58330ebc737a60e4bd737c6b918f3a3, 0x7e6f4c1e2a850ee2b22c7512c791d3b71c5830c9a7405d890a161d78ee892837e3083c470867c56f8dba48a9296da991dfc1636999085abf05a14a21b07648db1b53a4c9eee5f7a16bf8da8004e6dbd0124c3023cc2c187, 0x36a0ba143b8819591f1a898ca33881461424ae2c91f929874e7a40e0db83b07b6a1c4001c005840453f1223a07eedc7160c78e50b154287715918f1b5a36e8df19b50009cdb7a024981603905c1e661dc03972ac75cc0b08, 0x17b099933000809261810e41607983f37a60d281f83f2ae0db0001e60fc1094c5706d4000f34e6748e9ab82840010124c3021c9c01560b09cc799873ae0fcde9834a0df91d3b71c450b063c728c58f0ee24c4a38714e2a, 0xb678ce216ec5c0032f61fc3e0013982717af8e6362d0018aad6dc598d8b000202498604390581e69ccdb1b52840fcde9835db89314c8c4e877b150001e69401f9dfc538a4002731e67009a48cc520007983f2684cd3a624, 0x28cf1c7103f37a60e32cc619cbb71261fc518bf0f800404930c08724e616184187700e5c79e245da0fcde9834a0df9449028ef1846d5c470877d3a62f00016cc261a13609b38aef7a21bd00b84c2585f099333bd8b9c2000, 0xc620002da3cc600010124c3021c82c30830ee01cb8f66de3cdbf0e17cef1c7103f37a60d28184c3ef8dba5ad32660317e0d1b5151e7ac7c4928c609df4e987c0005b14a8f23be2f000809261810e4161c00f34e6df870963, 0x2c6519e3ba26fc61078cba1b517c8144c2da5acb659ec64002f616b2d60010124c3023cc3905861061dc039707e6f4c1b7e3018371860bc632ea2e8dac620010124c3021c82c2731e60fcde9834a0bb71248ab6c304efa74, 0xa920019eb42be78cc002020b0930391816de09d39b0830ee01cb8f61e658ca33c71c40fcde9db306941bf1847ce3870f8bdb8a64f18b74c64bb7125b692836b06c5463d1cc6752118277d3a61f0009cc79b9730ee0184193, 0x30ee01cb8f34e6df8c20f1a5f4843e16d1b50322eaedc6800139a024983cc3936f72e6042c14f04ee00b4dc507e6f4edb7e744928211841e26cdb3350b997baf7bbe698c36e5d6fb0247319b3f6a6dbaf9e0f1e8a497c549, 0x578600c9e34000161260723029cc7994f1ec80813b6f70058de38e207e6f4ed9834a06130fe2517a52ee2d1b79064d7231e6e9586d2c9c6918371860b8a9384641690675271a2b901c7e0e92f89e987c000720b875cab308, 0xc6987c00202498604390f30b18d70e83f37a60d283e36e98d31a0002c6519bf3a38ca3871b0004981c8c0b6f7009cc138581e653c7b2022d0519e383f37a76cc1a506fc6105e94bb8b8d15e1936e92718f4739ce3871a800, 0x6de0fcde9834a0579f1b74c69282482e4c6800139a024986043905861061dc03976de3cc1f9bd306941ba3e32bce89bf1841e293cb42bc3f8602a78e12de56d0d47a5c8c786d52cac32e15c9df4e98d00061f2d18d71b5ad, 0x61dc0397610390728e400039471def1ca0002d89ec740033709e13c003382815020002c14f1ed8d2500a763d8e26320d9878c0adc9cc7200079a735db8924b6380003cd39aedc498331b800404930c08720b03cca78f6, 0xe4dbcde983196175d15efbdc33492bd6786db412b9d7aabb892800bd99c0128250019b8658cb0009cc7982760f7add137e3083c41f96235d192f75ef24a6bdb6962000e0c2684d0003cc13b7e07f3be470e428658a320e5, 0x1e6c1dd137e3083c41fa74321676cf1911fedb71d8004e63cc13debb4b5852860cc749d1290e53de135599628200c2d492594a128928003ae5583905c4e6df81fbf27f425a97b114b049492800404930c08f360e09c2c05c, 0xc7a001398f330ee01843a23083c4b696b2d967b1e000cdc3746e800498604798720b080984187700e5db7a89b4ad201f9bd30638b0fe34503318f95612b78c0edb7e30938470c5e8de368810c424b8ed5ce3a9d449400273, 0x5eb166708e1c7c0010124c3021c82c3801ec3cdb783f37a60c7161fc68a06631f2513696b095bc72941bf1846904957a8dd8a8385f253dc798f55c00e3f2532542b924a0010124c3023cc390587000fcde9833f07497c4f4, 0x302dbc2c2024e63cd40a891c587f1a03f37a76cc1a506fd318f9125c7d8fc70b92c7aae0fc94c3a724892800404161260f30e4605b78f607e6f4ed9848b31bc8163f000161260f30e4605b7b801ec8081f9bd3b6df8c20e6, 0x404e030fe371c58d01f9bd3b660d2837e3098e492a0d3c684a632b814ea04fc94c3a7248674591c2f9273af5c7a04d832a35c549492800ce0a8d51800700a6d80542c7a0033829b5360030fe371c58d26192524a00126072, 0x30ee5db794f4e63cdc00e2c3f8d01f9bd306941bf63724af9e5c8dac7917b1cbe83cc3215c38e3f2530e9af5924f715ecee24a001398f360ee89bf1841e20fdf2169349786f11a5234db71c8004981c8c0b6f0b09cc798f6, 0x49c5a232925000809261811e61c82c36f1ec0fcde983308b906745971c00126072302dbd39b800b080879e1f1c40fcde9db306941bf63424a93d271688cb31870aedc48f497ab92b8877cef27424a0010124c3021c82c308, 0xc40e48b70dd58f1bdc20004e6e5dc0187610df8580da49c93cad9383a56b400380974bd65c1d2000809261811e61c82c30830ee5dc0273c3e3881f9bd306df892e5e016082d6d5b4e87e0109d27c98a62f0da324e3a4924f, 0xc6e0010124c3023cc390586dee001f9bd306a2f17159c40b1cb762900093079872302dbc2c2027000fcde9db308e4a378dd2b2000138f32b24d25c93400093079872302161013806de0fcde9db306612142b9972a2c99b84, 0x3083c71be0ba0b8fcff640c82254d9b6681a93a39ce71d18dc0038312a254005fbbf8d9320800b119018ee40000e62c4640000161260f30e4605b7b8029e8081f9bd3b60831f31ec7e0017ad1b9ce5ab1f000701352308dd, 0xe4604ab14f0b0dbceb8f630ee5d39a02a14083148457080fcde9db30661078a8958f8dc64523c7e7fb2057fc826819391312a6cdb345b81a3a1274e7c6e001260f30e4605b794f0b075d39a0230ee5c10289a140fcde9db, 0x37a76c371841e27fb20272c822ec98895366dba068f44e0f41e1aee712f56c3a7e6c961b21000404931840f360ee5cc08580b81c9b7e406f60fcde9db0dcdb5bc9bc75add9cfab14e4f0dea8c357761ec33644e4001260f3, 0x6f81c44d029778f40fe9a51e8e91b70be052001cb9870b093039181610dbc79b8040453c1f9bd3b61b9bda4a4700806d50a7089d3149df3258df213e55eaf7289e42000809260f3610558eb98129e9cdb785c0e41602283f, 0xb8808a79873ae36a8502007ee113a134c52114de9db0dc60cc20f1c84e81772bb7bae76ce9df74864b1ba4ab4b4255aa796220a6f19a4b494d86415927182e89c0b0c80a40005b13609b38aef7a21bd00b936e01d1f53c6, 0x7beefe8503f37a76cc20f17089d09a62908a0a6061fd3fd902bfe4112a6cdb340d49d39c74459226bde4a630c1696a6688bb52c9e2dc750420a400380746f964b2f5579414fe8004e6604ab397610930798f6700dbc2c072, 0x37a76cc1984c164d31056d850ae65c8129d69640005bcbd97f30e630240457c31240e7f6914ed48e048000c75d47e23b4e91d27f40005b4b2bd684134000161260f30e4604a7b08700dbcab20272e61d3985c3ae3d8100da, 0x39c9d0148004e63cd8418772e808a7b800b06107883f04036a853df77e0a4b4a597cd5b5c24287792e4d21339280a4005e2bc2d1731dd6746ef0005d5b96d39df3a300197b2fe61708001260f30e46042c3806de809ef83f, 0x5eaf3d584545c8af0644907ba00139a4c1e61c8c082729e1607b3806de808100dd77e0fcde9db30661078969ada57f1fe3e5eaf3ed2ab08a8b91a44d857803407230920d717c2593fb3d12e8000b69752c8006fc61014e3a, 0x7e6f4edb7e1b4bb66c829306610788204ba36dee9fec815ff20af85226cdb34bb9407e1385224e42ec503c37be30dbd800c8161ac3b647be00139a4c1e61c8c094f404e002c0f66de0806ebbf07e6f4ed9833083c71fe3e, 0x306bb66a1e3c1744d44d1f9dc76e6c82930836c6427241ac7a73a1a78e9c8002731e653c7b63a6fc6107883f3fd901396411406cdb358694116459272000e5cc3b080b0930799816de80813b8029e3d9398726f78e93a23b, 0x6f7350f1e0ba273b944d1f08a9c8b4d76ada57c19a0d63d0aa7386b78e86a5024f99496050d7519446de1b726f457c00072186285e18a1000dbca7a4c3023cc3939730ec2013a73404161c063a4e88edbf0da6f60801f9bd, 0x7601c05fb7e73af0dd263a4e88ec6d2ed9b2ee0149830415d92ea999a95d4f1e0b18744e8fa894ba001cbb084983cdb795604e808c39d7700160a78f60b89cc3918160f8e93a23b07e6f4edb7e1b4bb66cbb805260cc2020, 0x3023cc3905870036c1f9bd306081393ddafebe148cbba447e1390004986047987240453c2c03f37a60c104d43c782e8fd135129c80039770061c13a731ecc21b785c4986047987240453c2c03f37a57dd01db0dcbb9e82b1, 0x9a982d1d8004981c9cb9876103cd398270b0605b7a0229ee007b0296fc3681f9bd3b61b8c1984040bb71d4d94e88ecafba05dcf41ce8bf7489746da72576285efbdd9a878f05a0da273ba6c31e190f1c734592be0010124c, 0x4e93d270e2c54df8580da974f1c1f92517a52ee2a5d4e40010124c3021c8a78f61e61601f9bd306941bf1845796b64e18063cdd10d25d1c2974002731e616184187700e5dd137e3083c55e0b0560368afe3f47697400505, 0xb5aaf1e396836c0fcde9839294171d8e1182fca7506b57adee972b8524dec00273404930c08f30b01c82e1877000841f9bd3067e0c20f1a5f2a29716d3218925d274cbc849432f5970dec0067050ca180039730ec21c0273, 0xe4605b7b9770061d8427340416127a4e1c58a9bf0b01b52e97aabc4e40fcde9db52d899bde3aaed451dc2129ae74944b7b000809261811e61c9cbb806109ccab05830e75c13a7252c5a41a24f49c38b1537e16036a5d2f5, 0xb48c29a75ce594001010584983cc391873ae170c0a73abf2501f9bd744941bf40f82f0642306b3797226505a4b0b2925aca000161b785c0e4175d124a7acf0dceaee7aaeed25a4b00189abb3dd000af540d2c740001260f3, 0x3069415e5ad5eadee63374a9f234e92c757ae826b845182ee13a63b928f750f2b8b2487d653474434ddd686b17f06850e27b23839b5272000809261811e6160eb9560b81c81f9bd3069426337491b57eb8aca1194dd92560, 0xa54ae5dc5926d8daf072ca0009cd84187700e5f150e26fc0fd27a4e16036b1662d4e4f9ca595e9729c80024c72ec2139b804045587985c0e461db785829e604eba7249e9387162a6fc2c06d4ba78e6d41f9bd3b6e8925042, 0x37a60d69be4a9ee740005829e3d853a4f2c7285bd800404161260f30e460584187700e5ca78f66de9cb151b636a5087103f37a76cc1b7e308f9ca595ec3a4965cc921b58f1721f219d17a2846c94317df41135a602d5ea81, 0x6dee5c2e1d72ac6058383f37a60df2ab9c4d8a9bf0e19738f1d15d6c1c46263de2bc21f08d4196da6f31480060e5a55c1b636ae89bf3406d77859ee0f25cdb4de0a4959758003b87baf9400202498604798720b0dbf0583f, 0xa3edd5d88d7142281ead8fadea99b5800404161260f30e4604ab36f0b8c1d092b82718a8da83f37a76cc1b7e30917a360e19738f22839d2d2f955cca30998a58e31d98ecf70760f6804baaeb71428e74002024983cc39058, 0xc1d641a236c98f64880b6e6e46f011b751418a40036f49861d84397404605c00581e6c1c2e072c74df86d03f37a60d3914236c6d4b1c9257a7c940b7b14f8a8711db744d01b5d92730ee0808a39b6db9b924b5ea6f1be823, 0x1833aa952f51ba1326dbef7e41901bd2bbfaf518ed68b16d9191d89ace6447fb6d73a001c183706e0010124c0e41602e3973023cd838e259429cb19b5284dec1f9bd3069c8db4923e43395e9255038aa61b9d424e8b1d36b, 0x1ff0b27e2fe76000158bd5760aa0382a8000930c08581e6c21cbb802acdbd011873ae09c3905c60e0fcde9834e4508db1b52c72495e8ce3e4a05bd8a75958a8711db744df892cc327182d092b8426e746d4b91c38a70663b, 0x14ee745e9634e4b2a500348240defea96c4c0fcde9832846d8dac9257a7c940e2a1c476dd124a08461078e3b1838ea76d1f2debd46ecd89b6385f7864a56f503e31db170b5b22a8b12f41770a477ab9deabbb6fa08de6838, 0x59429cb1a7217b2814b03f37a60ca11b636b248f9281c54388edba26fc369d8498c74f95eecdb7304057ab6e6e52e0de023424dd5b58a0b20ec00024c1ec53dcbb8040461ceb956302dbc2e0720b03cd838274e6c21bf0da, 0x6f7f5543237a0eb6e42ee148ef57382310af55ddbcd7874ad2c016c5383b0792e02c001cb9186a5693148000e4171cb9d7a5785a9810a0fd1749c60b81f3f00036f4981c813a731ec53c2c30830e809cbb803023cd83b9d, 0x8330b6afd7137808c2d375176bb973bd5786a612c5e1b00cf40b45d20f75b070160019b8839070003cca11b636b2489c60b42484c0b016000809261810b0dbc79b072ac75c138720b89cd5c03f37a76dbf3a249410a07c12, 0xc54388edb7e308e745eca052cec234c6c1c2f955c8162d73628faf502c000138f629e809261d72ac3ccc0b076de170390584e60fcde98317b2814b3e55720d209037bfb898b4a952846d8dac92c54e89bf4988a13f03e31d, 0x9dd13870b9d0009cc79b0830ee01d11841e25bc6ec8d8bb82dce800404930c08f30e41601f9bd306941ba3e3c1753c2d000404930c08f30e49cc1394f1ec161b7b8007e6f4c1a722846d8da963924af4671f2502dec53aca, 0x52c5a40b0001ec53db7a02498604798720b0e5dc0187610df87162a59458d4083f37a60d3914236c6d6490ce57a059f1a506e8169ce8da3e476c53cb85eb36e5037bc74f95dc21eb24dadb660e6d6001bf39d8bb2e306e3c, 0x9247c95e9d2c6056e46bb0000e03150e278ef3db5800404930c087229e3d98418772ee00798585949cb151b636a5087103f37a60d2837e14e58d40c9219caf40b3e36e92802d39d1b52e17ab6bc1942f1daf8182ae29521f, 0x61061dcbb8002cb293962a1c40fcde9834a0df9f1b74760369dec9078f8ca790e17600010124c3023cc39058c543881f9bd3067c86745f77a0010124c3023cc390585941681f9bd306941ba3e302c9cb151b636a5087136b, 0xb875cc3b979954e4300ee7dc3b8001d704e170c33d379d4aeeb0006def955ccfc000c20c3b971da3bb078ed000809261811e61c82c0f66de09d4b16907e6f4c1984513135f2ab9a5ca49432b879a0010124c3021c82c0f3, 0x1e6e002c0271ec558eb87276005965272c546d8da9421c40fcde9834a0df8c20f177b249e3946c3e64db5cf48bf8b66363c204a581a16979b177059e342503d5c292a5c3b67e44d8a420d8f0857dd7587758c3663b800072, 0xc74f966ba1201c03d6c3005c4c1aaa8160008092614f1ec9cdcb9811e6c1c2e0720b0a581f9bd306e89bf0c19f89d31dbdd93296080a4b6dcdc8de0236ea35c503d5ae8a61ba80029e3d9b7ca0924b91de8004e680926181, 0x2d97805dc5ab64959e37bc58518f949202c001260f30e4605843976de558c39d70b8161013805949cb151b636a5087103f37a76cc1b7e02cec0770da6d7249721f257b8b6634ba77aa581a2f58241ae65375a3f8c144cea, 0x4e609d2424800016d23a470003cdba2720000ff121259514b8b316757077c000272ce59c005ecce0598b300007eea4eaa501dc7793a1250003ccef8ee0009cc798f11c40010124c3023cc3905807e6f4c18e22846d4db272, 0x72ee00c3b081b5554003802fa5f4005ec2fa5f40003f752755283cd1dc9d1e68000b6f35e68002666fcef48b79a001b7ad377a000ef83f7527552852ca5c9c9654c66d7248b3167570ec00027349cdac00247490ae165000, 0x4e69792f0001ed14628800700bd7160006deae55c800924059d137e3083881fe0c57059cdc60ec1e6e4bf61f9773d0975551cd1f3148007003987300060edb70f8006105f8bf0006fc680be9669212edf1be4aab17b06000, 0xaab2e5238000b698d3180007eea4eabbda58f37148167586113a0c15729799e0b48da9780052c07eea4eaa745723072f3cdc52059d637e308ae1244c88c083476cbba518f07362c8a31e98f0e17c95a63425e1893b92f000, 0x4e69c53880040535e6b800c7f4dd7fe4200061d7faff0001c82e537a6e0002e072a738fc00058512990002734c82a40005b044088000a5478088549c8389184110002bc64b1b800700648c90006fc98d238b4921181f395e, 0x140eb724643000c1cc08f36f39200005856391c000720b8f57230006deaef228006de1082100007eea4ea8c1c76dfaaaab8016eb26be21c86be6b60a11469c6c9e44000e5c518a3000c217caf9000ae307d914e228721800, 0x4a0f4dbf5551832ef1de37920f8df202215330e5ca642b790b223b8b2590e05c0dc921fae45a0c4731ed230ac460002e4c798e000eb87e0fc00013830c920001fba93aa305dc592758df9d124a08590db5590c8b919dde47, 0x6deb1d2f00004e0ec1d8007060ec1d80007eea4eabbda580592837e79b8a52f3d348e02d5c24899083711c601db2ee9463c1cd1e9f6e42c7f4df25248000e5c8c64a00075cc386bc840001fba93aaef6963cd48eae12400b, 0x4e6717258001e64e7148004a14b01fba93aa2c060a747a78edb5b7eaab2ea6315ec5a05a643ac016ae15e5ad0b58b01dc9491a74a1725e50f90a6bdc879b4dddc0a368f64850d5fb22cb3118000b9329e680004ea1d43800, 0x86307196650ac62847f8a3b3b0c4003071e608f280003030720e0003030c6188002ac75c4664f00009d39a3d47a0001395c2b800326cb8722a1f2700050c74b268002bc9401f85a7238a725e4c91b8a4000f33c9930000f3, 0xc9ae452852c07eea4ea8c14e8f4f1dcba2bce8b274b8c205711ee4992905327d37c850c5cc0a3ca2285d75636faa232915c000171d8e52000161beb7d000e5c80e51000e452803f75275460a747a78edbf3c5772c918fdf3, 0xc9ae44ae288ca7595e2e5463b26acd0a3142570000f629f26a4d000acaf16e3b1d5f337b2a00040537a6f000cbd596b2800862bde0a537c9f94c001875eebdc001d71090c40038030ec20b7a8800005a6437eaab8b663629, 0x999500037e7ce579f44b98bd5572980007eea4eaa506d788e63272c460001fba93aa941ded2c490570771de4e89200036b07eea4eabbda58059d63a24a0df8c20e216132316cc6aaa304af4ba4e98ede9acac46cf0b3629, 0x57002d246532d2059650a999124106e44c880016500b07eea4eabb09f877d2837e4e595261a64cab5565dcb9c883872200007eea4eaa504e4ae0b48a959477dbf4608bc3b5f452882590b1fa71c9492ef10cacaa001b7956, 0x1954de5a366cb2000c0b9773f9600063f99790b2b3edcae000c39d70c19580005c99732c001df02ce89bf1841c40fd5c623c89248b39b8cab83b07d553731830f92ec880015c3a23083881f9673712ef0797ecaa000efe23, 0xc5356f26a480000581fba9758755bf2ca169322305551832eeadaf841b2e26ba64cb4001c02f85f0003221df49194c1fba93aaec27e62602ce89bf1842cc5f65dd28aab8f0734608f51472be4abc37888d61f3799605224b, 0x17b0bd17a00080a724e40009cd292520003cd399cc3980007b459cb6001b7ab5cb20007b4548a8001c02fd5fa001b5e2d98c0812e95ec88001d81df02c0fdd49d54a0df9244fcc899672d4926d62c26462d98d55460a72, 0xab6081319620009401fba93aab280b0b48c03053a3d3c76dfaaacbb990eb0c225941b8d17c4b9986f9c70afd4c856e2a169cb5694810c4cb396da45eb01a3951835c39894a721628165ea56e4996170565962000e00bd17a, 0x29f2724e000c1d83db565f000559b7845cba000efa48c88ec00b03f752e89bf162924598becbba515571e0e68c11eb2b913c9594ef0de223587cde65849632a485377c790a63bedcad9700001607eea4eaaca16918060962, 0x940f78000274e62f5d80003be0fdd49d5308389d8248c8997005ab8c6931906cc3c60990add61cbaae5dc592cbe6e2496607bcf9054c5eb538ef21e498169200003f7527564e3e72b2f78643de0005a7298a9939980000f6, 0x52d910002b807e920a5dc576077d2ebde9218d1651679258d00031eb4ad22b083f7527552827202ceb1d11841c53229720d572038080c8460d7237e0d1baac2722fbc68001c02fb5f60002c2b0560001c00dd1ba0007b14f, 0x5718d322169525321b5c906eacf6f0a98cc1919ba8006deb57300000b0a614c0007600d01f94b3beae322169525321b5c12a5cea5bf63f99797321375a5118076b75000558eb896cb80002c1560680d000027524a4800058, 0x5f4762f89251812cd559392e0ade5a000e00760ec0019b8760ec0014b9baa48b8a77c0b03f752755bf184c893f32d4922fa6625dd28aab8f0734608a241d8f44dc680007b44d89a002f61983300001fa48296ec0ef816, 0xa3f84060cfcc76f764d39814628728d7575ca4dbee523be0002c295cb4001bae3459459a496340000fdd49d54a0920a5bb09209c9badc53be059d637e9908371a3de63d96a5dd28aab8f07362c89d38470e3400080a70ce1]
private def sub_c_0_2 : List Nat := [0x371839bf60f7446e70f92ecab182aae620018d312125917984002731e6bb71a000595248b3167570dd40005814e9200001607eea4eaba26fc77d243b0b8a52dbae346d62c12ecc8aab9132d2ca2cca1a5d64d2d38b0f1a92, 0x572ee2c965f6d9989d637e74492821184aaa30e5dd911dadaa2dd90c8b919dde477a0eb4526481764a65b15200053d838f61762ec00152378dc5d238d1762ec000f68b716c0002706e0dc000f629f2664c8005706107103f, 0x7659486b8b6bfb91a5b2a6c90000ebe27c4e0001fb75cc398a54492570ea4eaba26fd2672eab981aee01bd92bfb97d38a4b2a5180983ae71a6f1bee507659486b8b6c8d2d953152000605b938d000e5c981300000fdd49d5, 0x758e89250424a06113a3d3c91649dc5858a23988145d271135f58838340defed59378eb85212aab59cc0037e744929d7e1f764ecc5b129ab35640015610620c002b807eea5d137ecbe4c313a7175ce360d24b378df728037, 0xc1c0df13b4465f06ab065616e0001fba9758df9d124a084ebb3a0a416ef42ad12b55185afee5606efae0d08316e0002c0720b8aa15400072e4ac95800302ddb3a0006fc0fcefa4f6ea05b30c601db98a54492016a05243a9, 0xae6e89bf1bc6faebf0fbb2ca4ecc50646b3b6412c3401435bec7aa6ab200139a584b00000b03f3be93dbae61cc52a24900b502ae1243a93aae89bf1848c03b65de735735cec2c511cc40a2e93889a2dcde61f7655645b5fd, 0x5f12e28f9e32a4000efa4fcc20fdba816752755bf00b5022df1e4bb1db1831d8c1c753b3164b8a3e78c5b8003be93c0b03f6eb98731492490ea4eaca82a42df218c1b0b565d767414564b2fb6c16e0001fba93aa3053a585, 0x75f949d9e4654d2db3b5a56793f3398006a2d573adebbdd32d85676000d45aab58bdd9d40003f752eb1bf3a249410b3a0a47a0aa2b8d83686995ef5137cf9cc0014f40544e8980002c0fdd49d5c792ec76460c7797860a81, 0x2dc0b03f3be93dbae616fd5565daf84a0548beca875275460a747a72487624830926606bb806f7f739df48b639b3b5da15325a843e7ce60033083f7527567e64477a91f3b0009249673083f6eaea4eaba264f9ccde37d, 0x4a59ea471ae2eb7bf3d8006105d4ba80004e9ce77d244859e8002815f12e1068ec2fa93d241848b639b3bbb07c698e9d969153842fa2fe06f78a15678cf2000eb9870cf9e0003085fcbf8003dea36f9f3b80029e80a8dd1b, 0xcc22dca90166fd5565d97d9503053a492490e8b39e7bced6159e3dd7319452c3ae71a92c509bc6fb942c7bb2ca435c50646ae8a99a04b6ce60001fba93aaa057c4b83c64e12ca507a6921d11841c55cf3cb27b4b965a8deb, 0x3df9f8000f32879f40001607eea4eaaa360d30a929f6546001c030660c0001f94bca79f0001a022796f3d8003be0fd27b75cc22dca9016752755bf5559765f6494a81839cee2d5b48e98dde820ce60001fba93aa77d27b75, 0x54616b1edebcfb9ff40542d03a0988dcbbc931d9cbe1d060002c682d040015035b6b57bb41000405397408005e4c0a63d84c95a0000187604c08001875e4bc8003beb99796e5de46739fc0025007f9f4e667e91d9f4000f3, 0xd0c000eb95610ba14000f629f2774200004ea714e0004e609d2124200075c48e83000548c22481cd1440b46049f9ef3e3decb6ec341e7b001a0f2f55bd06001bf0e1cf805a300ec9760fdd4bac3aaa0483998c59177059e3, 0xca98f65e3dcbd772cf1bbe6b66bb41e8083d5092129cd0926efeb27d0b7d34335263ba1d8558b85b065b234eca17d68211515b76c8a80072e2b4568000e5412820003030660c8003030b6168002ac75c3e6870001703952b, 0xcfe00139a6d4da000ef83f49edd7308b7ce605a300b49243b27a67b7527548abbdc18454001df07e93dbae6116f9cc0b460169248764f4cf6548c22481cd1465dba93aa941bf0e29f8f971367ccbd13a52a813318b070a72, 0x3aa610efa4849edd7308b72a59ce300b41d924a7a0e68a39ec8abb0b8a52f22034824a0483998c59259f2837c85177059e35479fd289aa9362dc005ec3546a80005b4a2944001841c40fef5e7f35da0e08a524db60282352, 0x2dcb194622a0fdd49d54a0dfb39968c6c9ca961259742c2aae730002df0e81628c58cefaca22a0fdd49d54a0dfa7a3c798c9ca938e1c6597805d5b5fb9cc0063424b3e9e3800a5d320929df000e01e39150000581fba9, 0x35d26d2926db006cde6d0463ad5ecb68a00058ca311534da2744800cff26f44e89000df8c2494c689465d3e5aab14b44800975176aae880003da294520002d0764f4d080033fb7e5792531a4ba16155740000c498f25d67f, 0xc17a205b80002c2dca31633beb288a83f761714a5e443265a549680571a2b4500016e457425c502c518b19df50d910b4a92cb5898c983f296ec33fba93aadf8c20e29e85f5e3cbaaab17e291029f9a227d60bd137aee5bbe, 0x4e30388f80030e5fcbf8000e540e8180004e0cc198000b10a2140002ac1601702e0003d8a7c9778e002944f459477c00016744df8c20e207e2dc8a9462c677d65673761714a5e8ac6af1e5d632aaa3862fd1b204c7958630, 0x1c26130c02e7d88e8c9e28c576d9f1e280003da27e180000fddba3a02cea4eaa506fc610713b0b8a52cc9bc79280ba1460dc170313a3b80665a6f1e188a91318f555a3776a766783664948fcda4e41957eafea06ae30797f, 0xcb03339afd2d35daba345bc55d5330c3497a20002734cc99800592cbf9cc001d730e1b4368004fd917236350001613f27e00009de762b000dfb128e1c3a0fc5bbb730986214628016082adafd4c73d31400007eedf0eb7e, 0x6d492ec88c3d1a0031a83f75275460bb84e98addba3a6fc5a6bb57468b78abae7818703125a66d180001fc2e81c5f7452b82cfa2c002b87446107103f3718ff07e422fd4a345000c6a0fdd49d5182ee13a62b76e8e9bf06d, 0xc4b8a2aacecd16497128006fc3841f8b776e8e80b1849d936b4761805cfb032bf7d162d076e8b0002dc0b03f75275460e8dae75858f00bab6bf74700007eea4ea8c14e98addba3a6fcee31ae88d17a317eab8b259cec8271, 0x9b7a2c05b1ed1cec01a40cd1e001bf0e17ce0fddba3a752755286217c69ca0664f0cb4de1765cd1c0001fbb7474ea5d62fdab664d8f2f892b35f05e8b0003d8a7c9592a001014db9b60026c5087c78a0000b7474df88fe1d, 0xd26001bf0e17ce0fddba3a327a46db3b07c78db49000c4a0fc5bbb7474059bf4ec24b36b143e71c3a3f48193d236da34be3d1e000c9902899a440065e01756d7ee900002dc1fba93aa3053a62b02c4966d3b7474eb1f3e8d, 0xcc3a3f4a3e71c3a424b3e38ca40b49d55d1b26710b1ec4a00226467271a4c003b7474ec0a5c96d1e000ef83f16eedd1d3a9758df8c2625d1f55749e9476052c1a40c1e587b0e6250000fdd49d54a149e60272d2800349690, 0x4053a274000326af24a6970000fdd49d54a02df12b7e1c3a59393e72d0edd1d01675913aaaca524b36b4868d57936eda31ed1a001c00f640453eda5b40005a148465d2c001d83e38cba540003f16eedd1d0166fc77f12c8b, 0x30838b12968d1ba51d85c5296a415e2725e87f13a034c570317a0000b07f0fe000c4a5a01f8b776e8e80b3a97587552837e7ce3874ae964e5a3645125d2f97805dc504156f4827467936b15ce8aaafb1fb64fcb94df46800, 0xa29894002bc07eedd1d3a93aa9424a15b2707f1392909787f00003f76eaf11d494270dfa82d55752eb0eaba24a0610714a53f93b892a5e1891a2cdbf48513f31ac0c08c9d32259dc9e9f0fe00007e2dddba3a752755d1250, 0xd2af934d0001cc4541fbb7474ea5d61d5c58af0fe3b07c7a545e3e43dd71312c287718d6bb57468ba36f1698d32001cb91cd30001d13ae71a6f3283b2157a34001255798b07303f76e8e9d4bac3aa6124ab1e8d961460b27, 0xc9f2969b925c84fb6aaa5b1d9379dc63578aee6b119b661252b1a5f18692d2d8004e697d2f80001797aade9a040cf1c883f76e8e9d4bac6fce89251841c519a3aaca2ccd9a4d3b8c6af16b8d62336d1a4a56fa1296d2d800, 0x752755bf25b29657a328bcc72fa23f65e016e4410274226680f333cc5719a542ca934ee31abc577358a18b3081758d2f8c3497a64000e622a0fddba3a02cea5d61d56fc61071699cbc02dc8dc5ab69d315e9a041031deb3c, 0xb934a69000d360ff47bb7474ea5d61d54a0df8c24962bd1945e3e67b8fa064113aab3b92f1e31891a203c287718d423274ce76753e64a80e0001fe8f76e8eb2f00bab644f4d46592c57b4d8005e83988a83f16eedd1d016, 0x773589c8c3166066e05d634be30d25cd3000f1e6f08a9a4000ab08a1140017a0e622a0fc5bbb7474059d4bac309a6645b75cc3a3e3369bc5901df1e95178f726964281a3ca4cc9563d01c004d29a792a690000b934e69800, 0x44b0c11280061019b4d800a1d370ec6990009cd382700006061dc3b00060614c2900017039532a64001281841c40fd3e19bb48c4585302bd74593451600053d01516a2c0031a83f75275460bb84e98addba3a6fc610713c5, 0x1829d315c2e11456d5e6784a09c91d1841c4c792f532d0acc8cdc29abf0eda356faba89443da0d38ace98a2500009d3b69c000e0c43887000496170656fd555d124a07eea55c5f4c202d13824b187a65b5329b07579b269b, 0xb3b34f162bc44b2523351607ac7a3aa250005582c03d07a0007303f76e455bf0e17cf139d49d5182eb00b23aaaa4953a62b81990a170659a58d6cebb8cf09413962992c613162bc9294598f225cb68940001624a0fdd49d5, 0x80ef9c70c4ed2b25b4b27294a3053a62b8199e112dc50680cd5e3c7cb72531ab1eb3b6a70899bb48bd00023a07eeddf38e66fc3874a91589cea4eaa5092da59394a51829d315c0ccf0496aa8167586129be4285c19669635, 0x7edd5d4b7e5710a6c9673b209c5b524bb2230e14800570e88c20e207f248dc63fc1f908bf4f48520017a36b28c0fc5bbb7474f9e4b3e36fc38730c4e1cc77f4869320501c0003f16eedd1d3a93aa941bf1841c4bd08a8e6, 0x376002c1cdd4653480003f752eb1bf3a249410993b3c6d8266d2c429bb9d74cc4200060621442000558eb8991320033c4284e80b9bf0e17ce0fddba3a752755281841c439b21537094ef708e5bb48c7ad499b86302e1d800, 0xb81c9eb1bb000dfaaa83f76eea5d63a2494108eaa501866ecdcb6a75f0626e82a67d0b2b84d20540018406a9a40007982a05400183c188300001fbb7474ea5d637e744928211841c56066e4d23779d20ce9968335aaf32c, 0xaaba326982241b0a57ea63a5124b2162c8766631fc2737110b0802a37692f2c0bf3786e9e83adc3eeca0c50f263a65339d867d57e6ab31661722d655eb4411b24bbd3589dc7ccad999218f882a000604a78586de2fc5f800, 0xcbc9d1dc3c0773674065a5690c36f5dee35c2460f0910019b8919230019b88e91d0000fddba3ac42c785f80016f0a11d2f428c0fddbb6b9178d6ce82e81aee1f3c967c6df870e8fcc2dd40b3a9758e89250423aa940c20e2, 0x2d489e494e534113c7d1016dcdc8118910cf69197b26a7208c001d72ac3cf2f55b040f92b23b8ae6a95c88917e571ae387f219051fc139122000ebb913362104889100075f2f274123585993b954ae620a190122000eb80a, 0xa0008c0036f2acc1cf53cc90f001ed30cb422440038004e16139b6f4043d9cb9811e6c1cc39d70e41719380acbd56d9e5647715cc538204c6f905e80c78247471b517309d15605d30676c1f9841e2df9ea3e25d4b9232946, 0x4e8cf1dc2a5730d44570e323a48c1057317af90538233ac6f504b9e07c0fdd50597143bdc09851b0ed1250f5262404aaa377848e23547c6ece85771c917c729e85e3b9ef0ed1ab14ec33185091a4c199ff87f7967150b9e4, 0x28cdaf47e61474ede45816752eb0eab7e308f9c70c967c701eaa8c10552645f80bab7a426f33cac203011bc144ed223902a000931013887003d9839d730ee5cc0b6f0b009d841564e63cc392ac64f97805391ab6032b23c1, 0x4752674790c7c898c5f80b218000b4d5b1528355c4d45f04300003f752eb0718f17c6404002029b23c40014f4054287180007eedd1d3a93aa6132f0c163c198488001ec53df48660000fddba3a2bcf8e4b0590000fc5baf4, 0xd1b944aa80016ebd0a336b0b20a81fb7576e8e93a10cc5724a06e8a2fa4e40023a28cdaf3090107eede4ca74c570372e68f7527545e10ca10f99c8d5b77b4df2793947b92e5e4270c2430005058161849c80007eedca336b, 0x5583f87f000c78331550000fd7a1466d6dd45bbb747526645e8f0541645e0914e98ae06e5cc7f9840b3a9758754c2101273378aab44a6eef6adb1e0cc4e40037eaaa8e81fba93aa941a2616a6e9c9ded5bbc2f75f30bf, 0x19265e62c3bebe0310ed7ee6b0003f4817834b5000722829e2c312720001f8b75e8519b5e8f0541645e23a76f22dd49d56fc6124c8914e98ae06939aaa555c8a0a0ff9264ad61c965a830cbc1220032f5c5ab749dde96a, 0x8508e97a14607eeddb5c8bc6b6753a02e81aee34782a0b22f330b7502cea5d61d54a0df89ca0d2d46b0e2bdc3b72f0f726477b49d3e0e6c8593f1fbf5c94f92284963cda28d6000404161c91db0018b0efaf80c43b5fb9c5, 0xc32359699c88e6358004d48c2374d60007c95daba345d1b78b4c1390002f2143b805c0fddba3a6fd34c9c8910000fc5bbb7474df97a1466d722f3082a0b2244174287718d6069acaab34e14a0d9a98b17c1df0540005b891, 0x9e548c30a0a000fd6348e63c995327d23a647c5050003ae61c321f100080a739e40002f12796381a9224cbb807eea5d61d5308a05f3139358837059e3c5102c730618e748df28d638a001b78d61ac002f6e70cdd8530ae17, 0x850ee02ce8f752eb0ea89150282a5e62c1bb1849cc9646f3c9f43bd4140010114f7018f91b8006fc2dd1d03f76e0a8b1a4fcc3a3c2ca489320ba1448bc6a244e2d555022f206bb8752eb0eaa0dc1678e05a0a273259f40c8, 0x49e8e9244998509d1dc02e0b3a3e45816752eb0eaa50309184810c489d96f463bd4eecf083c755dd7ad4da2799889c0069c5674c5770003083881fab8b259ccdc36c9259222da770002dd1d02a2c60fddba4f9169224ce35, 0x7eedcb1a4f4749224cc284e9a3dd49d54a0bbaf5a9ba63200658cb00089d06b7e414385f38b707eedc1516349e8e924499850ee01748b02cea5d618420513b2da77d18cf083c754ee000152816fc82870be716e0fddb963, 0x89d3d07302a0000a92796307e2dddba3a414f9e4b37e1c29224c82e81a0de143b8cc322c0b3a9758754c20e250289d069383c69de26555d1832c6b3bd1cc29e6d2fd5719cc5497f92432c0005814e29c001febb429c53800, 0x92d139318e641489c0014f405475050004759793a62b81a0fdd49d501634c5b8164a09201bc99be934c2abf7196001c18550aa001b7aea16e001bf03f16e8e9db82a49093cb1c999170a1053e71c32586580bab7a4269a63, 0x7527540582acbd56d670d316e9d2e2816758df8c223ac5616645c0d19689f2e5371231b6aacded205f693c981ccb28864661220032f274c57715bf4d3122f9c70e787d82440005947597aaddc5016dfa4ccd3122f9c70e90, 0x862ee52865e4e8ea4ea80bab6b3ae2d2c7a79845bb7eaab8de484147c72e73c4c7a6e28f2e36614306ac1d630aacb3081ce0019872f274ab77141fba9758df8c246daab8de6f490d20f8ce710c0003d8a7ca11960033083f, 0x5d51308600007eea4ea80b05597aadace1a62dd3a5c57220592837e30838b30891c1891e4c37b1974b1e990c770f161899b39c9ddf58e65d549e9bbe71c39e1f6091000e5c832ea0011423e1664ee000c20e27220fde299b, 0x1c3a42744c15945988623ac5742e4d555770fb1e2bb9cf10c4cdd377d7971b32ea21c7384880030300ce700072e4388700001771693e90982599bf0e1cbc9d1281841c54b092bd39b58b6aa8208a51adf664f7714dde2997, 0xaaa8ea4d4d394b3adf39ce00002c48a4f0540fdd49d51a6059b59688cc5996565eab7a69670b7b8a4570e90c47526a454d324b1ac8600007eea4ea80b05597aadace1a62dd3a5c5722059d637e3083884891528c58f0ed27, 0x7717226baf95e80032aa472cc91c006629765f52380007e52f29e3739c0001f925cc24312795c0014b25294b2180001501607eea4eae5e017716ad8b71a6b3848a4f6d65a23369a5945981010c8a073a9615c24a2440037e, 0x7609401fba93aa3053a3d324b555b93b87cabf55c2f4ce632c54a71c8692e058c3c93646e45a05f2b1559a6c1cadc8002734d89b00026407eea5d65859aebd17c3720000fdd4bac4a0ae02ac1acb94df3c2ff84f9cf07e49, 0x57015543c13b919729b80e01ed20082306b89857dbc0784bfd7ce0f01e000a7a02a2ef08002029d2f000005b4c2984005c8571696d9df968ecceffe0867acded45a666003c0000e01ed21ae5b301c000ada64c60df870be3, 0xc47911ea0009758b31683f7527556164dc1753e773e77a8001bf55507e430929ce75275460891054059d61841cc5a0814ba920835d83e3a4f30c70a648dedca5daca01e32db9000c60ec1b5b1e0540581fba975894165286, 0x4e8f4dbf55524a7384882a02ceb0c245b63cf59b5a0d920ec1f1cb99863871815b01f2ed7a2c25fabe26bbe52c56964c348cb37ad290e55e80000b4667a8f580037eaaa0a81fba93aa49460cbac5b8b1ea1ce9209755e514, 0xdf87083f75275460bb84e8f8dd865d4a0ae321e7315302d7fd328627c6d02b34d8395360006fd5544882a02c0fdd49d5218494609ce6e4bd0698ed976b29ea36b41b24065bb07c72e66180f01e0012803f218ea4ea8c1, 0x7a80012803f75275460a747a6df96540e14692c50d911af918502adb20dc800592ce6db17a0002acdbc2b857000dfaaa89102c0fdd49d501e92127b7b50361730aca39d2ee52c90cbaec1f1cb99864e3059e34d99db3c80f, 0x48e304078b70aebd1cc3b8ca2e35d7650378df5d96526e4f59f124f6d7320078001232424cb1e01d6d0113e2000059bf5559760fdd49d5182739d60a3143645ea4c86d6836483b07c72e661afe4c957a6baf97ac00124559, 0x8062ec0030782b00c0005c0e54d1f48000b0a89510007ac0fdd4bac30996eed21a2040df16c6f41af880018463c992ed21a06eec316cc341af580005843486800561ae6c79b90006fd5544882a02c0fdd49d5744570e74a5, 0x5440001fba93aa9415c2cf2d2ef5b90c80aa9c9bf55502ceb1d124a084610928c139c91d3a3d3834ee2c96737ad6a6d2ac3651965f1348bd6d4ad25ee77cd0986b4cb47642b7ad0655919dde47544f41d6be91482ecade49, 0x4a0ae16796977a3213937eaab6a6d2ad07acf9ca5e371785671a3735a00001fba97586132d9028df1509c3d60000a95c250586dfaaa81607eea5d62486914871651fc60a1e75634c753200820d460d71512d00018b1834e4, 0x41b9873bcc3760b400000f6fd5544882a02c0fdd49d54a0ae02aacf2d2ef5b90bb5a0c793225ebb547f1652149e0df30cec48f8ea0d4134e8ee165403ce72ed7d0bb00061d7d2fa0001caeb4030000a84880f1760fdd49d5, 0xc7522cb72bc5a0001c016e2dc0001500f4a00fdd49d5176b38b4acf16e2458f5f4b0a12869a726fd5540b1845a04972e9ce48f05e2d8371cc5a33b8cb760589680004c8c781503f7527545bac202ceb28fe2c5f14867424f, 0xb401fba93aa03c150bb59c34c5b8915849413937eaab61603c15cc2739eb3de1c2ec25cbd60000581fba9758611b59688eb054003e59f98ea4596e57901c0003f7527540782a176b385b891584dfaaab1eb0ab41f2cfc, 0x39c0fdd4bac3aae88c20e25118b06eaf88a92e8fea303fa0001fba93aa941393ac3098371860b3a51be5c2305f07f621000404dbdc01fd3fa000ab08f11e00290c8bc58c192bd1f9e18c1830004e695d2b8001838ea45c29, 0xfdd49d58529d00b37eaab985239ce7ac9216800f4a00a85dace2d2129678b7122b09393ac6e5695a45eb01ad73012cb60d9772cc1711f108fec4f9c32e07095b9399f5d83fa2c43964c09d11e00106938c5b27227800, 0x18273ad6e2d4bb251eeb9814692c50ad1aea274003d6490b401503f7527545d8b701e9416716959f84048ac24e4dfaaa816758e8b30c2911ef95eecde7319457c3ae9aedf506938c1794a644c692aa19498a3a3f5d45088f, 0x2c0fdd49d54a093db59681605713908f18e9de3345057059c4780089d194a588f0002441501607eea4eaa506fd554078bb5842dc69ace2d2b3f083d649023db59688cca184ed21a3f8b007800578dadbf55507eea4ea925, 0x50d1b7080cb8bac7b2e138c1713de6c0f9f989b43b1d85b065fbd71abe6f1beb6575eecb293b313aa4c1e6469530b156a98be33983ea18b42c3529b0bb77124468bb000e0c4688d000e0c3e87d000c1cc0b7a13a0000782a, 0x89d1e8a58bb0009de3045057059cae00007eea4eaa504e519e2e8c7191180b4a8659eae07280007eea4eaa504e423f3080f1220a80b3ac6fce89251848bf32316cc61cc4096514bd27258708c71905a56784a5710485b966, 0x5a118063e938bc52c5d80007eea4eaa504e4eb1bf2ca2c432c5b9fd0aeae0f241359ef9c70be25a0001b7ad23fa000ae0c78c1140b116700059cb32b82c40022745e2965700008fcc203c4882a02c0fc5da0d1ca408ae0c7, 0x2d304e52a485020de2ea0d3c67927e44db18f4df5e85a659293360f496355eb000700ea1d400007e571831026f40001fe938bc52d830002bcf8e482d000023f3080f1220a80b03f75275528272176921409671cc40a2ea0d, 0x570157314a5920ec1f20a82d304df1527c854df25266c1e92c6ac420000fdd49d5308921bdc51572ee17a3e20000a92803f75275447e6101e05a300d3570157310bb5a0245d637e308398813061c2ea1d83e41518e45e527, 0x11e2ed6866101e2441501607eea4eaa506fc612300d35719882abd62b83862114bc722f27962c7b93b92f1e31891362ea8174166d5cc1a77190b39d37c945700037e07e03c47e61176b41eb15c1c20a9283a93aa05a300d3, 0x7c415693e2d8278b106e4298676e9ba6450f3f3255c889b83c84bd6000df87083f2b85896508f176b433080f1220a9d49d54a0610a5e7cc722f1d44f23cd141f162c570f702acee8269786264289b4dd5ce4a7719cdd4000, 0x308385d4490760f905e1697ac39881527490a05bdc5d16e15d069e38267901bcfcb19135e9bf77d7a169964a4cd83d258d52b8001bf0e111e2ed683a8920ec05e3e407e570b12cacc203c4882a752eb0eaa5030914069ab8, 0x916dad2789107eea4eaa506fc38447ca54b69c9e9290176001bf0e107e52caf6398fc23c0009107eea4ea80f11f9845dad06f45725290c296a06954c33c603c0003f2b85896508f176b433080f1220a80b3a97587552837e, 0x72e2e05c0008518d5dc1392720024c9556f4000ae12501e8e84882a02ce89bf1841c493db59685791ad680e111e31d2dd27761250fe2885a0000b436b49fa5a2715e5a000007a3a91693db5968177a5a2715e2b800007a3a, 0x1c434d5c590b259cc981b875ce364c1bcca0ec85b0b600113b4990275000007ad00b20ff4795c24a8e84882a02cea4eaa506fc610710e1178de8174287704e4604967d0320f34f25719cf21055370fde4c64a17140c5c000, 0x170ea1f38bc092de82480001e8e8170c0054058ae1255a10a31abb816cfdc2ba500aaf595c059170fd42483fd1e246938e63dd138248001780fdd4bac1cd8b234c507b8834d01ee3dc00124037be8f580003f752755d1184, 0x75861073102a4fa50ae20d35899237bbd80e7b80003f7527552825e584ae167ac32d36a5de95c0008e85fc9917e00127b6bd2c2e00000f474245d11841c4579f18593f8af14449416c00007a3a1226101f95c24ab4347859, 0x1e0fc5c68f3586b0001accc26b00037e09355407a3a1220a81fba97587552818485322d3a3d317f8d4e29ee8ca8366a1acc58375325278de571dec0735800007a3a6fc126aaa509160fdd49d58529d1e989117f8d4e282a, 0x5719ccdc1ac0000fdd4b7e4c6ae2c8592ce6da938d9149630c5d8006fc126aa80f4742441503f7527545b1ac176304e2e8f178f99f2139932c7a4a80e4b2f705baf83dc2d80014f405440f700049edad4808fd2896ce2800, 0xcb10641424b68335861b2cabc07c000f34e60a0140000b60a0140006fd5551d03f752eb1d124a0849426ed0fd326e5d94184ce7619f55f9aacc198dc8abc1f7248c35dc92c0fa6603e0024c50b2fa5ff399b80006107103f, 0x5ba6aa5682800003d1d0916fc126aa8b61c20fc5c68f17e0b9f3c96917a30113a93ab0a71abb8177260d6198816bf4152ce16eb0a069841c46e32162cb3a9d330816758e89250427ad84112c3ba6e8340fb6a37543a6e674, 0xb2af0b436b49edfaaa82a02c2dc69c158ccc79655b481c0cb442259b40c8001ac3300a00037e16c385f3849aaa03d1d0910540fdd49d54a02e347c299162fe4b635771a305dc98358b096719803e0a2f5ade3572b40f800, 0x44b36c078004a02d9f383f7527540fa7294a12460a747a6f8c07a3a1221655e4942d0dad2782a02cdf8140325719cc2ac0e5949c63324b186356c883200007df18b67ce03d1d25007eea4eaa7294a12460a747a703092891, 0xd28384192722b988244832000df80791528c58f4a0e103e2464552c7c7a485c5559d80c80003f2978740f8001220fdd4bac3aa941bf00f474126aa8b67ce07df1a720b329527b6b57849460a747a7030193b86e56d01a31e, 0x818ae024e5616f8405b0bb3677d18f1556cd7cdb55f13716cda43506997b8dd000624d8db06083700002e072a5e2ec0014622a0fdd4bac30847c7961ec382d8001d754a1240003f75275448dc401e64cb194622a0a92837e, 0x1e07cb194622a2474a3b0d2f3c88f8b6ca90305b00001e07c489932c65188a82a02cdfb16cbac65a5e4a5551c383705cf21ca7140000f03e244c996322a0a81fba93aa941bf1841c40c9d86979153b2aadb61905a419acf, 0x752754dd12538a2db490c1092ee00711f000244079932c65188a82a02c0fdd49d56fc610075552ab6145b8577ee3b660aca2c503807000122dc8079932c65188a81607eea5d63cf9b536d8f4955798a345e8e01d91007000, 0x1220fdd49d54a0df85b692aaa6e860a747a64940700e00003ca30166fc2445b692aaa4566d11f03e0fdd49d518203b1ae8cd10bf55c592ce66b2c840e6d49c6c8a4b1860380000f03e454488329d8ec34b9ba00003c4883f, 0x4a49b6c024b366329e6dca63ad5acb03200003c0f89132658c8a82a07eea5d61d54a0df8c20e223e038e2925b880c8dd3b0aab22adb272190384b483359f0315c65616e2ecd9df463c555b3571c4d386d2b48a920380000f, 0x4a0df84880f22a518b199303e0391d634c5b2eb19680aaa3862fcf220431c640e52d382d67ab816e0ca27d1b63c0380063407eea5d60166fc454a323a2c72eaaa9848db840ea8c899058b1681f1c589b44dcbbd6ef8d749b, 0x7587552818416e34e36c60594b39bd969cff4842520d05e0bc0003f75275528272c79891dbab9cbb8edfbc278c0394178dd9700bc0063cc480fddbb7e760f8e5cc5e1c207c0063cc480fddb91579e03c0002a02c0fdd49d5, 0xa5f328f902f00003b1203f76e2c007e3c39c0a80b3a9758755d12506fc6107149005eae02aacf2d2ef5b9677490c7b3fd21b4a8355ce5d690395dc3f70218357a0ed6b88c1583c05f60400001607e039dbe24c7891c153a9, 0x54059bf0101cd8b0178e118f35235a0d0200000701f0218b07303f752755283b7c498f0e700f1612413902a02ceb234a0d1cb2e306a642b6a066bc9cca8ef67e4127eb90b4382f05e0010124c3023cc2c0720b80fcde983, 0x970e8140ac257003ce7016920dad2ecc8c88a48b480f0013aa8fe3012200290cec49e0c80063bc740bc0000e01e0fddbe24c78739d49d516007e4801004197aadbbd0200001fba93aa940073b7c498f0e701f01e2c248272, 0x1f2664c4fc59498e5da6c0200001fba93aa07f1d8c1020001b7ae401e0001fba93aa0a8073b7c498f00863b05f97860832c58244f195c970e8007bb001c0001500e0218ef2f03f76f8f017ba93aa3041962c122573121e3, 0xfdd49d5182038671f201e059d637e308bf476c755e8ee1cc3d4ca2eb87280007eea4ea8c1594dec152f4770e61ea65175c2d8000585580a80000e07eea4ea8ce7c6ec31b37eaaa73a5c8e171c05923d2a0207cb16a4f, 0xa544e3058108d91a470be4a473f3161e4020001d852a07eea4ea80e19cf8f1b1f2c5a03c0b3a26fd554609ce48f2e470b8e0202da5d8e59f8f76c2b98147945258a175ce36c79bc6fb941d96521ae2832357454cd02c0810, 0x7586123645f2c6a047294b23f4a95c8e50000fdd49d501c03cf93ac19c612363b88bea040b46b57adf9f394b2bd9f291c5e2278b076af49d047c0039dc1753c7280001c0fdd49d557a338f900f758df8c23b07c78b540cc3, 0x9b79dd7c0ed8ea51860e3a9474ab14644068387134127de140f8dfdd0da1cc831db1757cae2a87a0ecc526467766f14c26095c5700018187c570003830a0140003b85e85180060ba9e47c0001001c0fdd49d557a338f900f, 0x57a0431a62424a396956302b72240800076052e450e50000381fba93aaaf5bf0101cb554e715cc6056e46810000041bf0e5aaa7388f80e07eea4eaabd19c7c807816758e89250424a0610714b83a4a23160dd49e58e46cda]
private def sub_c_0_3 : List Nat := [0x17852e270c87618e1279841c4e89445f818e04d711c54dd3c009800700bcce2800c480fdd49d54a09c8d60bc297138929984ee2d0dd0c718e00079a735da4ce461ba000df9f38e189c6b0006302b7224ae00001c0fdd49d5, 0x744928211841c45ba44d5551064e289ac178ec0a5e3889c320b484a81995b43013770f96bbd7605079289e988a1451993ae20f1e46381300053c2c0f418e0000803f752755bf62424a0395ee342dd55467489326941391ac, 0x738e585d200786098000135784971263407eea4eaa500209c8072bd19ce89bf1841c4a20c9891aaa6b05e3b02978e06380007eea4eaa504e452f100c87d00a00000e07eea4eaabdc698909295c4a0041390ce3e403dd637e, 0x5ce92c160000b933420000d0d8599202c0000fdd49d5190df9d124abc378b300cac8ceecdd82604c0001382604c0002d984c359c709617c267ec4d8265def4437a01726dc03a3ea0dcac5d6bd078c101be071134de41611a, 0x9d03b57c02c0000fdd49d501c33a2702615a323132502d2129391fd058d118e86e0e2b28160000e53f4388000b81ca9806e0000fdd49d501c338d63b097913807ba24a0dfab8d5f059a1df6beb832140f89bcbfa101d78ad, 0x8984571b0e13c8ec32a0268199583a4759d0268160001da3b04d0006de1603905c688b494ad300e800008624c680fdd49d524b7100982818f8355e00e57a5712827219c7c807816758df8c2499359259d84bcc5879016475, 0xbe15c03f752754071f219ceb00798402cdf84d475c58af12827274426cf23b00458db1016904c2a5a2498c1e5f8638007004d04d8000218931a03f75275492dc40260a063e0d4a09c8070ce3e403c0b3ac6fc612aa82c, 0x200381fba93aaaf4f90164a18d312125b8804d5e028058247160c7a16b292ccc1a44ae0b1acf92c5a4110130018931a03f75275492dc4050af12827201c338f900f02ceb1bf1841351d4638e1c411cdd865ac71198b18c7, 0x758df9278b098d322aae3a296975debe5cb53789a0000260fdd49d54a00413900e57b710ae4c376052e4b2bcb5b2247a00007eea4ea80e19c7c9bf1152c6f3e2fd5518e0001fba93aa9413937e2979f0e70c8aab17816000, 0x6de1c82e058b4b7e5a22cdc114e9559ab00183b0792e25c0001fe6233041e2ee0b9366a8d5deb35400128a53b927f0002ca2c5968659fb0000fdd49d501c03c0b247976b2b2d0cb3b00000983f752755280104e4038f9016, 0x308762aac6c8bf1acb3c697caa041364a3f732f43b1d8330b6b89bcca0ebdd93b35cf91925a984b1062c01fc3544b8d5b0961b724fd80016832d93db33566ac0036f0b01c82e5a5bf26ada22cd4014e8d5800ce0aa900000, 0x3e403c0b3ac7446123646b2cf1a5f28b404c32f2502a997a1d8ec19378ebdd9e46356c2588dcb77c6ac00686b081f83f0009b547f161fc0000fdd49d501c03d28134020f7b2a4120a17f5dee260269c8671f202ceb1d137e, 0x2ceb1bf3a2494108c23deca8ef7134120a17f4fdcc650330c9c60b81e7f2aac6c8d71a5f2826c941fb43b1d85b5c60caa8ca0f40972e735692cb1258b006a928a55b96ef8130000200fdd49d577b89b2a0134a09c8070ce, 0x4963286416909403dd61848d98b540bb0058e8b43b1d7ec142fe8510fd5c7136983c8ebb46e2cc7a6f1bec18b957261630b2680001fba9758df9d124a084aa173bd00fc0007a1340260fdd49d54a00413900e57a338f900f, 0x4a00413946902d1ac541ac2ce03dd61848d98b527ba26fc2b72524b269610371621960a81ee0ecbe4ba099aac3e143216463797f4f23b35cb9825656f6384b80005855c6a8000106fc04c1fba93aa038f90ce4a09ca348ad, 0x581f962cc4ea4ea80e3e403dd61e4cf6468000100260b01fba93aa9413900e57a338f900f02ceb1d137e308099d862d5027f2aac6c8d2320b484a25d31ef0de2d0ec748d345c3f064de02600004c1fba93aa038f90ce, 0x93c5b4961500001301307eea4ea80e3e4059bf62d49e036aaa47976b285b49801a0001fba93aa038f9013c5aa0527bb004c9400827257a338078167586123646b8d26b15c8a8190f94f211ac598f465be201a0a95180d, 0xc780fdd49d5c760bc6089104c000080130580fdd49d54a09c8070ce3e403dd618404c034540b08d91a5ef2b9190f940680001a098080130580fdd49d54a09c8071f202cdfaaa8c148f2ed3a3d3151318fdc968189772a0a8, 0x50238639e5477b899fdbef0a0188f8dfdd0da1cc831db170b5b22a80fd625e81bb1480e1bee501ff0b219afe070000098c70200b01fba93aa9413900e57a338f900f02cdf806e3c9b58b0130b003f1a5ef0e13b12e406800, 0x2c0fdd49d501c7c86701301a26a35d5518e9400827201eeb0c24db9b038639bbd9f8f947a63a084001bf01607eea4ea80e3e43380980d1351aeaa810058941392bd01eeb1d124a0846107163b04c3054462c1bb9fe6dcd8, 0x1e6123a8c70200b12827257b951de86249ea068f8c19f89d24cbd30fd05c1c0007ba9d01fba93aa03807ba24a0df828642bfb8592c651496eb9c69bc6fb941d96521ae2832357454cd02c087e00131a6465a0c40001c37e, 0x7bc5c127813000df87083f76e8e9d4bac3aaec09c9dbb880400003f752754070ce3e403c0b2506fc0413901305831c0689a8d75541c38e1c32e5d83de4ba03400042c580e1bf01607eea4ea80e3e43380980d1351aeaabac, 0x3aaaf4671f201e059d637ec7223df43e6932322aac288d6f5c4d1469d18b1ee4ee0260001f80d76e8e8073a93aaaf4671f201eeb12837e308dca3982e1c27908ae2c0208eeaa8c00a190aed013296fa1ee0c89dc0400040c, 0x3e403dd6250761a571b0bf5030a13a3e51ac088b72eebd6a6d6c5310700000803f01aedd1d00e7527555e8ce3e403dd637e7ce52f0e8138d22e232d55932a05f34d88518b1f2d231ac04c0003f297875f380d76e8e8073a9, 0x474ea5d61840c4a401a4968183cb0f61c0fc0001f80d76e8e9d49d501c33b1b47e92c188000130200fc06bb7474ea4ea80e19c7c807bac6fd1a45c5550712588ae369b7912143e5084000068b807eedd1d00e7527555e8ce, 0x7901080003f752755282727c6579d11841c5252772880260001f80d76e8e9d49d501c338f900f758df8c20100261087087e760f931b0bc11f1b24cd557a429312810000808a7b6f1ece00bb8a40010a1f288f0000fc06bb7, 0xaaa307144db771a30210420000fdd4bac6fc6126d2fdb259cc76b6c8ea108000102bc0fc06bb7474f8dd49d54a09ca4500e57a338f900f02ceb1bf1841c204d5e05922a10b145558d91ae144fc13444e74146026000a7b6f, 0x7c69ca450130000fc06bb7474039d49d557a339280102bcf8d3948a0261095e697928e3a2715b1829d1e9c0c068bbaf5a685b13f808000026040af03f01aedd1d3e375275528272914038671f201e059d637e0b2454c9db6, 0x3e251b39d328eb9282100001a8e81fbb702049409ba93aa038f900f758df8210e10fc188f229022af782100007e035dba3a02049645013752754070ce3e403dd61848e62e32a3bd92d03047e1ec381080003f7527552815e, 0x1eeb1bf1848e71381c555070001d801307eea4eadc47cf8e45e6209121640000d4740fddb81024a04c073a93aaaf4ae5c419c7c807816758df8c20427ce52f0ebe61791fa5e5559132646ea370518801742811eee1f59e6, 0x75803cc20168ea34dbf09a47489e768100000fdd49d501c338f900f758df95e80d474edc08125b88570098427618d81c0e17c82f25e489c58af0f249911e0340000e07eea4eaabd01a8e9db81024a1082c8ce026ec31b1f2, 0x3aa0386700db8b8db2f55b0167c807bac30898df269a8e693d9e0cb2c4041dbe242a40e00000d01797aad83f7527540700f196680b11f219ceb0c20168ea34dbf09a89d55408247a444940800001a02c1fba93aa038f90ce, 0x7eea4ea80e3e4339d600f30805b2f55b070f8c1033c8ea2d089dc576f8931e63b8f491dbd8420000372f55bb8a02c1fba93aa038671f201e059d6184c6c0e01033c8ea44c5a4656f693cb11a00218e1db9520700001fba9, 0x7239791e8624bf2e2fe8a114958c54000610bd8520009290383103bbe81f8002734b41880037e01a02f2f55b070f8c1033c07eea4ea80e3e405807bac19c6123a89a9d0454af11308513aaa8d31698d092ced0b20000680b, 0x72e37c5400002cdf80680bcbd56c1c3e3040cf01fba93aa038f900f758338c24751353a08a95e22610a2755548f2ec5a01049e389c8d85770f14cda504e58a53a3d30fc2a246abebfb7d3270a45ef58de68a14b01f800555, 0x8ea26a7411516844c2101049e57a27555723615dc3c5862388cda504e58a53a5c59761f809ca357d7f6fa64e50e290542f77def3727a584962c2f5db54a4c296d8b60200003950216c000918b09002c00067053c2c000187, 0xcd003c0038c01a0380003f752eb0eab7e3080580700f3e433806e5e01756c1c15e7c60819e475b0a268898b41a73a08a84289d5542c81047534e7680d00003405e5eab60e1f18206780fdd49d501c7c80b00f758df867184, 0xbf8108002731e6938f9c8b0700010114f6de3d9c05de02c0011d00d07eea4eaced02ce121400f3dc2dc0780007eedd1d0137527540680ab895b6bf814584b38b70e5c40058003805160500000fafee1008000cc79940a667, 0x744610710c1572165938665104e26b87e0000fdd4bac9bc7b8a105900003ca103f76e8e809ba93aa034055c43fceb12837e3083892c8b42dc0592f0c48515b720014c831bcd9b666780e23ace808403c0018772ec20740e7, 0x9a82e00003f76e8e8068103fcea5d137e3083880787e4e95b7158b0c6b902c33dfc826cc4ac0d4e092c61bed256eb9c69bcca0ec85907e00075c4a8950000340800a0b2c9d9e5611600000681001e0fddba3a014ea5d61d5, 0xfc5f4052f807eedd1d56d5fa2e05f9016792692ca63a0a2e00037e07eea406e40c827f91d1841c46cd3a62b76e25606a70496e8b1ad867be30df692b75ce34de6507642c85f80001a0400507e5f00fddba3a752756e2013, 0x3411306380007eedd1d00d0206122949a1682fc0000d020df8c209a2fb1485c00007eedd1d00d020029bf1840fc268be8b88502fd93c9a8a4966ef87e0002e21400d0200283f2f807eedd1d3a97596d26be0b17e00006810, 0x1be0000681001431d93d616798986b0c70003586f8d60015b5d1b84cc637c005d5c823580037e0fd5541fbb701a040053a9758754c20b817e084b11988da41c698c7adae133181119c716615293ec31c006704f433800113, 0xc827f91d1841c46cc173b712b0353824b7444add738d379941d90d71659186fa7e1640001fbb7474034ff3a9744df8c20e20fd55463c2805d903209b312b035f6a7025692dd738d379941d90d71659186fa7e0fc00183c1b, 0x2c83f12507eedd1d00d020029d49d501e058bea599352305b80f0000fddba3a0fc49409e2a01a040ff3a97587552837e30838a1402ec815b7209b36cc2541c0b27db554078141351ce3ab3c164001bf03f75203614640, 0x71803c3f00001a0400503f752755bf184474edc3f12516403eaa8c717e6603325e912338111a0946f1dde80f0000fdbf00faaa2c8068c717e589db8b80fd8aab6b84cc60446720738b3086700002002993d616798986b0c7, 0xe31090d70001c9d38ce0002c81f0ce164001d30ce19c00079a733ac33800388700c1ceba731e6604c38726dec207b03e73c9402e9851b02fc7790f7549291c03e00016dca95049a769596723b8ddc5f80071894059000, 0x1a0400503f752754cc1a01e8312263e41912287a00001a040d000a3304971a63c6fd5541fba93ab22651e0d1911307a0007183bc7900036c6d4a100d3fc9401f8df6d63b6490ef0003ccf98ed0003cca38df000e33150d8, 0x71142c084269879097000c837eefe6406137bef734a24600188b580dc46800125c698f1bf55501a0400503f752754c20ff3306803325e91328f068c88984040000d18f8f1bf5550206122949a1683fc00125c698f1bf555, 0x7c251c8919f2a0448000f68b854000397224448003686d3820a38006b6ef89c800c540fdd4bac62481ce2bc026800006810c683d092e3c9182d165101026dfaaa80f3fc0fdd4bac4a06107133cb4ad448d123bdc6cd86b55, 0x7d7690f89700001703952d2ee000068100140fdd49d54bd8d092e3c5852312cbe7a26be2d294b1687f9281841c4692d491257d900a94a8c8259cb800030e5e4b380004e9cca915200149e792442a4000c20e26124d09cde4, 0xb676ed99b1a69382304dfbbf8d78bc80004eaf94152c30a0031e63424a04c1fba93aa034055c46fd554078402ee7c72b3eb2f20001fe3c01a0400563424aea4eaac29189664a14b7ce3112f37eaaa03e89da52e05df2b311, 0x3aab0a460b44bc4071537eaaa7f9d625030838ad9df966782304b3762d5bdb035ebf86cc1c4509d0108d500007f8f0068100158d07a1257527556148c4b298e4a14b18897880b7eaaa03cff2502ee5e72b1857d67c6d2311, 0x2253a3203663ac00013a734886ac000f34066a8001011e80340863424b8f00503f7527556148c4c65c12cc941698a9bf5553fceb1281841c4be0bc9aa225903209b36cc0e2284e80845e40000d0218d07a125c780281fba9, 0x59404dbf55501e7f9d4a50308388d98956920e2284a8085300d5c0dd0e1b8eb1d8bde768ee610b049c46824b3ac001842f13b8001843043b4001c03033b0001bf00dc79554ff03f308388d9c5008494092e340718a9d4bac, 0x81a108d5cc03ac001f380d0218d092e3c9182d16501307eea4ea80ab8803dd637e308388d2347b41570d54df1c91c0eb641bf77f3205716124498e86e3b57bef734a224000c3b053b40001f94b7ce0340863424b8f2460b4, 0x24aea4eaac291896531c94296f9c5a0c44bc40409dc401e7f9d637e744929281842e05e65e185b90448bbe5663a75b20dfbbf95c5903469c1576d0a0461b37e380e42240031e0136fd554069fe4a06107103f3662541c450, 0x2a0007997940737e370e43ac00184187700e5e6a4671b45e40003f296f9c06810c684971e48c16804dbf55501e7f9281841c46cceb0388a12a3438422ef300d25a0ab8b654e1aa8c9498721700000ff1e00d02002b1a0f4, 0x640e100ae63b676ed99947bc8ef8d71d63b4731210e497e054000f68ac7680014f0b0758eb0000b6758eb0007268f144c9d3ac00006e41c80f9c07b7e3083881f923622c2437572bd6d48d264f68e055fc5713ac7c58e56a, 0xa540540063cc684940983f7527540680ab88eb0c225e188055de8c88de0540003f7527540680a4bc0416163cc683d092c8c4b298e4a3e725c52d650c420204ee237eaaa03cff250308388894772b2616e4170c837eefe640, 0xb82cd08300072e1f03e00032e41a2707c000f9c0983f7527540680ab8803c20686cf01bc2000029e3d83786f000de037c978181f03780001e0fc72d2a2240007a125c698f00780d0200281fba93aa054ae4894b3231670e5, 0xf9906fddfc20d90342b3270998ef592eae59e0b86838870d0e60400017bef734a2e0002f5b1d0df5c6b404acf186d855d0bded2897000b4a0340515b24a03cc20e207f90491e40622d6c8d3092695cb435e4336f84a3da9, 0xbf77f0b81ae2978d0ff06f622c281992eab8798ca6383f600139a693cc0007b14f93e4b80000d0218d07a125c780fdd49d5014054ad91259d23131a59594321de9841c4e8944101027711bf55501e9423bcbc7cebf42019b, 0xc784040a83f7527571a12501a028ad91277a0407a2ce91898c201fbc83901c2663bd77eefe170d0652d65013b88bf50090620c0000783fae5a1b3c68586850ce62010003ce08c3428650c0000dc83901c2663bd66107103f, 0x224b3a46263168965653bd20204ee237eaaa03dd11841c5906fddfcc80e1331deb2e1a0cfd86eae5a19a919b20cac342943066226ae01c7dc6a83ca0186a1e4000f3410804003830f21e4001d711222400434286730a1800, 0x3aae89281841c4449de8c859d231652594c6100a58793662541c44e92c108d5a7098292d7eab03c8c99b3686cacc7437c1cae20ccde04c75e100001566de1316b5e30980001f840296034086341e84971e3a93aa0280a95b, 0x4bd4a820000c780340800a07eea4eaba230838b1a125b8804c7a01551056c2025e188b0a46263098396454bc7ce0540003f752eb0ea98477a3223784c000034050152b63d080e3cc6849409e2a6fd554078103fc0fdd4bac, 0x3c1603f296034ff25020d9fa631645387ec0005c0e54d8b20001e68a083000622bcaddd119be7308080007eea5d61848ba992340f400009cb208900003c1603f296034ff25098d4b07687900003c0680a07eea4eaa64, 0xd0ecc22186ec4e20b0856a658c72c1e416cc208001d7104208003830ea1d40000d01403c1f94b9878c1bf5558bd8e5f381075331c809fbbd76ed15a08406404000585408200003f296034ff3a93f6a71019fb00017268203, 0x6105ecbd80004ea908080001a7f80a87906e03c0837eaaa0fca5c5e226029d49d53c730d43460284680449ab8269431e2c29503b64602c080616e46301883d31cbe7758610711db67832c809a4c9ed1ed055c8556a03aa52, 0x9503b4412f8203959f5c2a3e25ead23115e56ed4e2d9a4c2080064f1176a4bd0003ae22c4580001a7f83c83707e224d5c1329603dd4ba24a0610714c70dc69313d5c038b8c80a57a5324cbd17b2f98248080030e5f0be000, 0x8c03757c14236c8487a101cacfae151f12f47eed22556233faddad90f2000394ff3f600013a822f8000069fe02a1e41b83f112041bf55501e52e2f1137ce2f0160403418f0053a93aa940f18c458530c7a28630b180a148c, 0x30a100080893560de52c122f531c415ebb768ad88a084062080000d3fc9414e2d9a4c591790820000571e37eaaa03c068100147f92803f7ce52c161a08bc1005e6392261e4449ab06f140210829e54a876e302b8a18be4ee, 0x203177068dd1893b90180001a029d11841c58c1322b02020003c8156fd5540780d020028ff03f7527552845e7c844c6411f986a1a3008298d4b0768820000340537eaaa03c8f83f7527571e45e1c22f2518c41e87f9284c3, 0x340515b07eea4eae3c01edfaaab0618837706bb03fc94106ad99fd9e9291cc1c957019bf57f41790680001a028ad83f75275407b06188940c20e2bd768331833708fd53a6408079043e20d0000340511f01e0fdd49d5, 0xaaa03c068100140fc72a031c2c18839948c14b8db20d0000fdd49d501a02b1e00f6fd555d82031c2c186260d3098608f9fe4a0388768508be10b1895b41a650cda25cad05c19e783f76912ab119fd73d6c99400017262a25, 0xaaa03c1fba944a8df2b6787d88dc0000f07eea512da45e48dc000f68b08c0005eb7446107103f35c5d6f7a2b0000fdd49d501a02862184c3003d28274c8190575225806fb019e78c23691140004c856e4e227000ec31e37e, 0xbdcecd50e4637600006ba26fc0fefddfc46e4a468646c3e6ec1282500009c12825000dbd73237000940069fe1da0fdd49d50143106ee0dc78611bf555c3003d14384cc77ad6ce7a1c88ad182375d4f3491af24560031e37e, 0x692fa50680001a04041291c88ec03c815c78dfaaa80f0147f81fba9758755d1250308389068c859cc1b0c52ec1a310838ed0a11823e21208489d159e404a6cdb32eac80895c265663b98e0e5eb378df56cb4975f949f4def, 0x8c0848a622804ae1175663b497ada48790009cc79a5007f8895c1f929874e4914c000034ff03f1126adef015c78dfaaa80f020029d49d54a061080a03190b398361889c31083c602846d6490256ccbab20384cc77ad4e2d9, 0x2bc8782d0828c041e2e95b2271303c8000f25780680a0b40fdd49d54a09c80ab7eaaa03c082865234aa2e8c41040000ae3c6fd5540780d020028ff03f0f2209d86445226ec449ab06ef7a0920d1c26b33c30608583483a27, 0x573903209b36cd140211bba36791b58f400003720b663fc0fcc20e23660410f1b528403d9e644196dacd5cc63760000ae3c6fd5540780d02002883913104530003062bc16a2645d2b620800015c78dfaaa80f01a04005079, 0x340560d01e0fdd49d56fc611f38e18bd861d82b944e8a11400036a5303c815c78dfaaa80d0200fdd49d5308cf0ddc52c80ae50680001a0400521243c6d4a607902b8f1bf55501e7f81fba9758754c20e21043d070be4, 0x8a032c2136b357318af27243c16a7445d5f0bf46252302a000a607902b8f1bf55501e0340800a3fc0fe301b543c8487a0ef41a8a23e4501123bc0000d0143740803f752eb0eab7e308109144e13c8c9e292b9c81905b3228, 0x406588003801c05300007e01c040778d80f2648050d78cf1786ee0d7619125c2271e8001c621e1de001c60150f20000780d020028ff03f752eb0eaa506fc61071555c780543c94c1deb28b102a50ca46292b9c81904d9b66, 0x6f294d63de8240973c366c80e1331deb538b65a4964b480cd14025000c7d935a9450001c016b43c001c63e3424001d5e5241a001c667c406001d93b51b00380807e75eecddb0791de6487a14c7c83225c962c886d40038c, 0x45600020bb276a3603f1b54060386b6262c45a6b6b8477822c7901001435dd7bb376d1746ecb843d861f62b9cac094d62258beba91580075689512800756f34d6000718094128006fc3871e184aab860069fe4a00fc449ab, 0x75c6f0da969764ed40756d708ef0458d6c4c1f86c2031e4040050d771a55106baf76791915c678bd1a6353f5c1aec343a2744aba8d65fbbf8a98d600074aeb8de1b5764ed4070d6c4c1f86c203014ebdc69eb4248af18227, 0xe30fc1f8000e30108210000380507e973351d80dd2031751c00074ae3c7093175c6f1d93b501d5b5c26631ad8983f203014ebdd9e464c8406d2d61156896e9dc9506c36aea2b000e3316a25000e3080901000e951c841, 0x36aec9da80eadae13318110200286b8d80fc80c6b6264707150f02175eecddb1f8285174620ddc1b38593c52572c4a462449e092cfb16597c7d8005ecce0594b28007187d8fb0001ec53e5124b00016d2b244000e30a1142, 0x15181434b88ba374da80071ee9498bae378ec9da80e0200283f0d71b03c8da9ac4567ae2e907358001d2b8f262eb8de3b276a038da8d61e43600800a1ae1f9d7bb376ce3470a2b8ba7d8620ddc1a7ad094ee3d60011c841, 0x3aa6d71a62424a050fb22b898f9ca5d208ee1313222b0000541fba93aa0500780d014e88c20e251056c48c774bc3942622b0004971263401a0281fba93ab8346216e3ec0000680a2bc168dae3424a04f121eb00003c06810, 0x2a03c0681007eea4eab7e45626869a4da452ec928150000340811301441c07a865231dd2680045693492a504560000680a07eea4eae34c497112800002a7ac0780d020dfa3029197317870a4d000054f580f01a0281fba9, 0x764ed407015ada5a43f3af766eda6345f990109494dab2f9595ce864a6001d2b8f262eb8de3b276a038ff07e12a0defddfc8be4a4948007184e09c00071878d2680071982d158007181682d0007182744e8007180540a800, 0x1d82d07088b3fd91894c2a4a6ec055a2597374cd5889cac9552b02a2cc32c4480075732d2b0000b0a9d2a800764ed40a96901d5b5c23bc1170a9d7bb319c6906b626020028ff40f938c9f42a53356226092530002c9c7c03, 0x76c34c5a1fe0fc2246f9291dba124937508473d2b21ecac895f6837112001d5e5744a001c624739e00079a7339e4a40038f74a4c5d71bc764ed4d60152d2ebdd98ce01d5b5c23bc3480283f01020f1742d22b76c9349c64a, 0x48e0007b3c448e003370d11a20002da4548a0033824548a0002c200400001c61ba374001c620740e001c625044a001c61de3bc001c61bf37e0002d9bf37e001d28b271e4c5d71bc764ed4d601501d5b5c23bcc94041d7bb3, 0x48f3d468a000003d8a7c9e4ac001c6013026001c66244a6001c7ba54724c5d71bc764ed4d601501d5b5c2663022040053af766ed85a0ec20e34c449bf3bc89503ced374714b319898480122bc09eac9c68a47112001c6247, 0x1662cc0066e1662cc00239164ec9da81301c040053af766ed9610b7224f0167af8c052f25f24548a00013a8e48a001c6112224001c60ff1fe0011cbb276a0380800a75eecddb17d3313090016548af01938b79c29586ea59, 0x48ac487f800472715d93b54a66fdd7bb376c77809a0744a0380800a4003fd892453749652d3279c296c6eaf848f308599654ac3fc0038077e96c00041472ec9da80e020029d7bb376cf023b2f816634670cf04bc9680005b, 0x6251d8dd0e9170001c00e91d20011cbb276aebdd9bb63bc895299bf01c04122bc03745f4dd0003dc2e05c0007182e05c000082ec9da80e02b5b5c266302281dd7bb376c77912a5337e35b131690207147faca054598dd452, 0xfcebdd9bb637e77929a250263fc5c2ca4b25b92f2c29c34897c0b80008e47fbb276a94c07015ada6fdd7bb376c77809a251ad8980800a170c9c5bce19dabe05c0004721047fbb276a0380ad6d70998c08a074a66fcb48b8, 0x764ed4d601501d5b5c26630220400507e75eecddb0891711816502a2cd1b58914a8ec3a4598d178092d7c165a4b2f9268890003fca524b294001c614a2940002d9d1294001c614a1fe0011cbb276a054070d6c4d5b40800a, 0x74ae3c98bae378ec9da9ac02a5a5d7bb319c03ab6b84778693318d6c4c029c695441b919db09d1c222532101b4b584568ab03eae45c5c961b5765328a1956b0448000e4f0c5c00071807c0f80074ae3c20a391c24c5d71bc, 0x340503f752754f180f020df9284608d6a182151f9b4be0068007186d499800764ed40701075eecddb0b41d834d25ced488404005ec3182b400239082054070d6c4d5b40861818e2ad0f4de8da3b0558007184cc55800, 0x222b480c6001ab292224b01a00020a39764ed407015adaebdd9bb60201fa3002a8daae4b32ca2d2e11de08b19c6906b6260147f89980d2708ac078df25207c65c0f9390483f80d000e300780f000e031700f000e300680d, 0xcc6044b4baf766339de1a4156c49db2b90200283f00d03e310838ddc1b18165286054598a551f8ec714598d19e00340038c10407c003b276a0380ad6d0201f90f00d0551825d8ec01a001d93b50fc0380ad6d43c73dc2663, 0x780be2724f04bc2940038c10a214001560e4dbc2e1d71042140005b14a8f0e246f7f0b1c42d2b104001c601f03e001398f303e07c0005b03edd2451c93905a40f800bd80fc9e93e2817800f800472105d93b501c056b6b84, 0x156ae58900d37e94d12a0703efb34388514ac9e378dd1a3390e280d000e30fb0d10008e420bb276a81dd7bb376cae5129bf624038080a58ec2d0760d31a33b4528007184d068800472ec9da80e020029d7bb376c3a4598d1, 0xc4c35880800764ed4070c70200a9d7bb376c2dc6fa530fc46af730d6ab2ac808007184946f8007198d04480071ee94590414724c5d71bc764ed4070100141f9d7bb319ced9c69ac02a5a6b68d670989b31bbc02269045889, 0x1ce133190175eecddb38d4a637c4481f01b55468a251b00400507e5f05f448ac29189640b0a50221317e8e5a402940038c0981300038f74a4c5d71bc764ed46f80daaa0380800a0fcebdd9bb664e2dc155222fa406d2b3c, 0x200283f0a5234b08ae1121224956746fac20480900071804809000404dbdc0012024001b792524a0016bad3bab72f20b4e77c4940038f74a4c5d71bc764ed46f88901b5543f4eda44b288d000164e3dd293175c6f1d93b5, 0x1be94c6c08901b554070100141f9d7bb376ce13319010249912f1122dc2452caf89da7b869ace02229503b128ec0480066e1f6294000b271ee9420a39262eb8de3b276a039c266375eecddb38d4a637c4481f01b55468a25, 0x718388710007446107103f2dc24718288a5528ca58e20002c9c7ba5262eb8de3b276a2246f80daaaebdd9bb601c04ab681471a94c0f8d144a0400507e4c897a30912122a45672f8a443ec0038f74a8e42093175c6f1d93b5, 0x75eecc67095367068890003ae618808007180bc1780071ee95250fb000e30e704c000e95c78b201b55498bae378ec9da80e0200283f3af766ed9c68894a637d128d103e04ab68141f6130728e28c3481612865fb48809000, 0x75c6f1d93b501c041c695441a1f9d7bb3c8ceda912ca05459a76e3a05e2813a56db0d676a8a91202ab70803b2257f320aa6c815866f3bd1de4688d0007184688d0001e64688d00098d4b0f91f33eb7e88d000764ed4071fe, 0x98e34078e203eb3a61969ada359d804a70989837c0ccc769743133bd67c4a19250005583c133000e3dd293175c6f1d93b501c040053af766ed96107e01b5540904cc740beb6ca359c494003a571e3ed1c8b2024036aa931, 0xfcebdd9bb62347e1610b71a673e6f4bb50c4949a384cc64f408a9159d4a88d000082295890ad2a04f40038cc764d00023971ee945911a262eb8de3b276a0380501075eecddb2c201b5543f0123f12ed4351f4b64945bcde, 0x1b5540904c75eecddb02649a3125c15b24abf4708d68a98989280071ee9498bae378ec9da80e0141f806d55024ebdd9bb604c9365c63005f4166a21224a001c602604c001d2b8f47204806d55262eb8de3b276a0380800a, 0x76d2e26a6304244f558520c884f80038c3d04f4003a5164e3d1c84123449498bae378ec9da80e0200297c00daaa1f9d7bb376ce36b68d6c758984880f03f384620e18de07c003a571e10498bae378ec9da80e0200297c07e]
private def sub_c_0_4 : List Nat := [0x7181000f80071ee9498bae378ec9da87e01b5540904c01c040053af766ed88d2f824a07d7e93e49a16807d4a972ef5d814001e001c615f280001c7ba52344c5d71bc764ed40701003ebf4052f80fc036aa812098ebdd98ce, 0x75eecddb25ea3ebe0090401ae7e077d22986a442000071ee951c8fb262eb8de3b276a0380800a01e99006d550fcebdd9bb64bd47d7c327024e34aa20dc8d37a5daca52207d674edc7428320586aa3905b336455b7dc20000, 0x7098eb318590222958911a3f034ce79508ec3fc0780071ee940693175c6f1d93b501c102b6e3a02002807a64aaa1f9d7bb376c97a8faf8a453b56511a000e302c859000e3dd293175c6f1d93b501c0400500f4c8036aa87e, 0x1a4c5d71bc75eecddb00f18204aaabb276a038081fe0fc338fc0b71a673e6f4bbc80b2b20b6636632e2d9ab25210a5d040000e95c7a3908204806d55262eb8de3b276a0380800a0fcebdd9bb601e9912f327a3ebe02056d, 0x376100003a51648e5c784001e03498bae378ebdd9bb61829d1e9bb276a4d00955501c040ff38d2a88343f0cec8c274e7cbb5940aa6f640c82d984a9b322432c1da702538405c2ad07830e182e76c92d81e00074a8e420b8f, 0x12a6cc10b27b4ad46f5b49bdcc36cebdf16e2e12c27081a0840038c7122dc003a571e8e42093175c6f1d93b501c7f9d7bb319d904d9b6601aed8078c1ada048200101de3c810942aaa1f8659ab97410a2dc732260840038c, 0x1835b409555020e34aa20d0fd9181e0f21de084200c7141616c359d4aa28e630a1c895f9ed297aba0840038c1601000038f74a2c80780d262eb8de3af766ed860a747a6ec9da93401d5b4090100147f86738d13b90320840, 0x788482d4b82b78c1324949ae282cebdf1462840680071ee9498bae378ec9da80e01aebdd9bb601e306b6810042bf4052f82681faaa8120993525c938456ec3224942800f0003a571e4c5d71bc764ed40700d75eecddb00f, 0xe41d08a10001033a0a0000101d709d000085d29bc08000010ba501e5441e00001b87c1080001e82c0900001a03c0780060edc40780074a8e5c793175c6f1d7bb2766ed5db00e0fc0280800daaa0482600f1824d010af8, 0x1fef408780001e8e47f8ff000c21b787230e43c7f800160275c78d91a6000518ce19c0003939e19c00184187700e5d398da13e30a758b8000f905516916e001398aa154000518b01702c00009d71e2805f0b00001032c0a3, 0x2a1e43f1340141689c13d4252e0ade304c8a189f4d79779117ed2018230f22bdf2840002c18027c001d59d5270001c6637268000ab36f08a1140038308a10ecf845000dbd5dabaafc49400112c8c4680010fc8e448000d3, 0x1601e43f13401c040051fe41a4e07793d02a73ca12f8976b294302a523378a1d2a03eb0a76e3a05e28b204acc82d99579b3bef294a502f000af9605c82940005838f2340389c0c1187915ef9430008e45838f234038080ef, 0x5fa3bc6b9f81e530e6326450c5f2915c818230d425871de0011c89d19c104178790fd2e4a600e020bf49a00a3fc4e25daca50c0aa61cde49a50e952ce77b3b71d640c824adb31b3cb63bc0003c472274500401a643c670b2, 0x284500778007188eca10001df9109e80e020a441780a0f21f89c0d73f14897c2fd9a84f40003c160e3c4e90f41a4e0608c328767abf561ae79454c8f227a002b8d5f64a3c80003c160e3c1780e020028ff07941a1f89c4b9, 0x2be00051d37a06500aa00035693cff140000105ca0951de4d1fb13d000e989a1340003cd18934000e5c940ef0000383f0790140409a02f1de0546b8f42988e25ce4405e0001780e0200283c87e1deec148e4427b2ed7c2fd, 0x158e68b118c00046807a3913ae3c580b21c391492aba3c03c48d8ca08a600c00003006106b3723000032f55b308001d2821080468580d319d5cc17be4040dc8ff13dbf77f11b9b42a857cb2980000e98a0965000d9172cb4, 0x1e68d0da80074a3387db8f0424480691a01e34c200e1a7d4ed444b927e7a8c61ab7346d4101ba1bb1e10c1e595e6300045d970374dd000358f90b49b50009cc799c9358000b1212356001c782123403c4e8a03d44fc70a24, 0x36b613078951de4d089c013920ece7c7c3c8500b3bde3a2001ed1ce39e001915a5612d41a65ee39c00183c02392002ca59836a7200000f1b0e6910224b286d4ddd98af46f0e200074c830de0001e687cdd80074c6d4da800, 0x2e97bcba0007005d0ba00030e5d8bb000140e68de1c1ac15c97bd3da10500e880072e4648c80074a0853a65e2d378ebdd6eaf46972eb1d390cf8e8ab8c2006193da56139d5aadeeb08d240c00071e10406a3919cf91ca0e1, 0xe989b136000dbd648aa0001045800d1644487db8f74a084079801c34f8c60ee3894ed3a65e1bb1e06c394794e680c0aa232746afb31661586d2daccb2c24d2975bd6908e64cc430060004f191e5d0ba80074a338bb175, 0xd302b0e89c4ac2008bb044030001d28ce164468580d30803b93a288cba5dad2daccb2c2564330bd74c49ca429633c4ba1c4000e948d0ce01e9d32f0dd1b0e69440aa6634cab41f17d64d8e457246ac7d93583bfb625b2176, 0x7b42a998dfba655a18f9d500027407015ada359c2698778710000b071e104590e1031481e5394270360bb4b9030001c62722ec0007d841078e3c5911201a274500b01c34ecc053e318360773941429d1e565e1bb1e00c345, 0x8f1a608d8ac3a27571653d2809228d9d5000e94670b22342c0698401dc9d1c22883fd98ef59d5cba77ad2daccb24e564330a632c5211749e2754003a52343393a65e1baa2055331a655a0f8b1f7d75c89b1de000468ff561, 0xa7c63077274cbc3763c1d516e77aafda33827447191962178ed29a51552bc0c00074a0847f8d3080cc598561b4b6b32cb09272696abcb32e8778000411642c00691271e274500e1030711ca3caa406029d98c1dc9d32f0dd, 0x3d00010114f6df42a75d0957678c0011a0803fc69da3621694554afaa896cea8001b6630b4806232018003a504236cd2969bc2464c600019c1045838f1f62c88900d140e941091a1a610070d3b510060e239a728f2a90180, 0x9cc588b10003ec8900da791e06e9f20002c88d3a519c7a2afd71662cc190d6156172322e0dc975be2e9de1dc9d0f40001a63fc2011a3d15845533195f5512d9e800003c7d91a140ee15c938734ed4eaa183bc6e8f19c1, 0x71e062e2bb01c27a0f964524aae8f037218e116cd1620203588b1f85227a000041078100078213fc285ca39a3eb1f01bc017ec2209a1f6bf67e0001813ec7d80023229108cfb000164e94109fe1de33c58dfbbf9240da1f5, 0x71e2c0890fb23434c7f89d19cec289b9476af2a771e518c1229e512639916a6e9868b86ed583327703d1580074c4ec9d8002acdbc240480013522e8dd43e003182274180022f4b929881c000f34e670100000160468078b2, 0x22403dd820c20e37706a2bc8b1fe9e21445600007b8f2243ec5811a1a63fd15bb076b47cf28c63c54f2895226385f51c3455a953515800042e94200d3638e6af1d5e066645f64acd0e8d837238000e991b2360001045900f, 0x728465e55abac1a1d23dddbb8c7b2e1fe8544d12380074a2c0cb2c048b4b8a024700053db78f648a914004120e691400073941240290730002c08d0d31fed156a54d478000078fb2240369e214a831fc7623b000468068fb, 0x7fa92b43a350dd2b2c186d3235c0cb2c0254fce9765b072928001560b00e41c8002341006982174a2c04eb8fbc60cf22b1c7348e1fee870dd5819e86d46d2b2c1991ae06596012a6c8fce975f106e92800041160e3c595e3, 0x8378c19e45638285cd2387ea11f43bef0dc1b51b4acb06646b81965804a9f9d2ecb60e51c0002348e47d8ce01e1006982174a2c04eb8f0823c722cb97608310fd1f3c5488f2b1c76ae6958048a248f2f183381e4ed23a38, 0x4ab579f599148e00342c31b9095400021160e9423beb3235c16052ea98500bc4924a0001841782f0001d321642c002b05a4622c2ae95b8b74d652780016403c8d0ce3cb9309d80548e91c0003c2341006982174a2c04eb8f, 0xa3f930f29e2a443b0bea4a38671aafa47236d16d35a1066c35285a50909280030780c9400004107803c8d239160e3c5909d042e965cbb041887f260f16395a2afe453c5488f28a172978c19a38795a6123a4f42c1bb43a50, 0x61a13c570334be7b40030789097c0036f2ac13c2780071e390ba4534ba000799f93f2000068fb22403e3c5414289680000f2240348d1e53c51e2916454b00011c8b223403c5038f13a0365c8f17608310fa2b7348ed8e645, 0x3da0005911a472104580a00423ec78b1cc8a8f0fcbb076ae6a2645464f84168c8d9d792ce35684ba7b4c4d184a57aed0188066765fae873da001d31d93b2002f6188310000208b2472975d839476b2b6299ed199a06f5da0, 0x1e28310fa2b49496d7c2584b5916911fa3db78c19a60795131f79914cd578f680061018d33000042e940791a1f7236519c33235c2af0a49b1530e11f4a38980000412348e4580b271e274698ff1e39158e3943daf288dd4d, 0x2351aa2f3b04189611de45a3f488f12580001051c82174a46a3545e7608312d8dd8989612d191c8a92b4dbf57dfa1cf8e864b0002f1d5e066999f7a4a0001041e23901e4685838f164085d299205e285ca3b5972ec148e44, 0x2989625c214a78c7322d5295947c4d2fe32378eaf29218c8e11c00001e4480691a042e94698ff7608312d8dd89919d0a478639914c8d52494bf92c000078648178a13dabf4a645e760a472220c4b11765c0dd3da00020a39, 0x1346452c2924c0f2aa691bae1579918c648e91c00033524fd4376874c0002f1da6478960000f34e674ce98001e684d098000782c8078fb2244687f8401a6085d2b8f160649d820c3da041b902f5706d70760f37397cfc8a1, 0x1407b40837205eae0dae0ec1e6e72f9f9324e69d820c47087d09a1448e377164789b0c7322d52b06be4e85c8a36c78f68000823ec8911a080085d28b21a63fc4eb8f160ec10621f42674cda9f97294f18e645aa52b2c1d1f, 0xb48c458518b4617c2568cd470001d322644c000501c63c547e46a5b48e0010fa384700011c2b8470000698ff36a6eef1e0fcbebfaa9238000a457ed2243e00103e443da7b4001edb8a7b4000b2042e940791201a468698ff, 0x3ce7882b247a3e96c6ec8d7df2bce19f10fe899125aa806ffded0b14b087c003078969600003c2342c810ba519c105c78b029836ee2bb0418285cd31cc8a8e0fc9e73c491e8fd5f4b637513221899658c8a4ad36fbcf8e86, 0x4ceffc778b1bf77f2091b4298000591fecb81401cdfca5134933800160e3cf38d53eaffe3e0394c000020ba50420f08d0b01a6100078b21428e06d94cc30646bf69bb8adc863d9ab3e040ff573ac2ec10639476ae690f9fa, 0xb4c8e00000f5706d4dda13c1c8810a5a643e000078dbb8aec10614c43eae0dae0e440852ae94c00171548afd4769686ea1f0000f0208b274a084a60dbb8aec050b94470dc863d73c307f808191522bf6bf59ad3687c22a60, 0x234e94108d3081576d0bb544696ad51e34d2dcab0d7364d7eefe64146e6d25ba69000c358e5a54cf65993a52c217c1a9a69000980971744ce000a7a02a32980000f33d2968003a644688c000f344688c0000f428880dda13, 0x4a49b40004101e3ec5838f16446810a1f728ed5cd23529a7e910214b435751c269b4c85f25e4cb554491325b1babe13648da44f2b22c4c1c75ecc4a529369a4005cfb9cd69addbc4d8001d321742e00079a1742e000590fb, 0x4460ced5219277a15932714e57eefe60d698d29f7dd22369b40018183e9c8003078889c4003a6432864000b21f792f2651291a96d38000160e3c590410423eeaeda1728ed5cd25a79569b0c217c96626d551244c96d3649b, 0x4da0008d0b2abb6850fdc576083136b0d639915381e74b548ad32f8c9947d368001f6468698ff4cf685dab9a3c69c2a6a264436aacb2194a56eaf83594e00006704071e276d0dc5760ed5cd37218e38eb0d73b2e9b5385a6, 0x1bb83688a82000281dab9a66471ade27e61412343282000c1e2327e0002c88d1f936a6eed4d5cb416a1992524ce5d559a700dd6f18527a000dbd70a700004480691a1a63fee2bb04188ae3c31cc8b535158004da6ed09da6, 0xac35cc79394761715b91f53fc38d060a1734a0af5db8cc6e1024a834a96e923d221d81b23e40106e3b0003080d81b00011a4ce5d5382830001045911a224036e2bb0418e51292672ea33026a705056a2d1833d0504641974, 0x6e431eb9bb01c69eacbe101d8a2876000164a29292b32eaa28000b214028c7f8d3080339d28f2bd76e2d7663506ad92bb844a8e62dd31366471992a475055625a1672f17f1450006deb05410000e5405238000781045022b, 0x1628ec000411f644810ba52342c9ca3b51babe226541a44647228456e55cded1fe0fe9b5ff8b14f400183c4a4da000ab36f7988ac0000f2342cae2bb04da7a87664bc992367725b1d80008d00f43ee6936a243d48aeb0dc5, 0x280a2800041078e3c580b2142e51cd25a7948aed4d5cb416a1f7a26d0b582d230a4f40002083c042339d2b8f01e2c08d0b23ca4e934a1f418285ca3b5561234f3bca4567aa07a7aa3e8ef22aba6e55cded0453fc1fd36bff, 0x71e2748900d16046a57e85ac1691471132371fed59254cd47d4800019c2c84ec4c3172b6298cc24f6e94700072e49c938001f6a0e8c28b000e3c4e91201a2c08d02174a3ec8991b8fe4968fca35f0646b855e6402929fd1c, 0x638c6db90c7afd67ecd0d64004587646d2980001e0211a6100078fb234104f682f142e51dab9a7617146da0c3745310fa914d23b10c13a3ca8ece1e4bc1a9ea57a2644878d4525d517151483ef067572d02521d8000200d3, 0x3c89e8000f34d29a4001f43e762534800662cc2d61e80002c9c78b01a63fc673a5140f280c5c5760384031e89d7534a61f2477585581d5661723259ba112705cd14c000468200ff1a62a998cafaa896d1d80071e8e420dc5, 0x448bdd08cd84f4001d32114220008789d52845e3029500043c7d9126ccd95485fba818b1480000b0aa5480001f644aeeb201495028d940514000670a001e2c88d239112801cd1363835f2b0572ad08917bb1fa9962d34b66, 0x1e060a66982377886dbcab8aec0709ba2c43b1cd295b06c76be560ae48917ba119b0a5c000b213ae3c10ba516046807ac83385308d9e8031a62f10db795715d80e19d728e8fa7a3745887639a514a414ad8363b5f2b0572, 0x280040faa912271f13d00071e339d28212342c05910f13a5308d9e8031a62f10db795715d80e1b4aac2d660d338b213d6592eb2b4ba553514a414b8ee4e8c26f5939484a62d8a8f223208888004e62bd4c0001642c1c789d, 0x760384888aa5433b93d24552ec794f6416cc444000b2160e3c4e91a19ce94556982377886dde3066f2ae2bb01c2a2246a7a48aa5d4829e5420019131eb035befdb3f64d60eb031d53c001d2ddda365e14b8001b7715d82bc, 0xc8ba608dde21b77154f58352a4d550dacb56c898f326bf6a8c003a50424685819c59128d5080071e2774c11bbc43b14aa95000d99b2dfbae4c7ad2b0d690c46f729e0002c85838f13a4680c14cd3046ef10dbbc60cde55c5, 0xb48d25a85eb4ce946c43dbb0c444000b2160e3c4eba523403c10818299a608dde21b6f2ae2bb01c244722aa3bbaa849a991375578f293aa3f2345227aa364440011a19ce9550dac15547e51a88542001c789d23403c10b1c, 0xb48a8c000b271e4685802174a104518ce24b7886dde3066f2ae2bb01c3586b9b7218f5f8081f5322a4489c528f8660a04a348aa0aa65032cea840038f13a060a66982377886ddc576038488d61ae6f69b90e33fd7ed93366, 0x81e1215080048aa5d228002342c85838f21e2774c11b542c71d80e179449675de21b77154f58352845d4aa004e962dc22a4b4ac3584deebd6c45a4d7252a0005191ab8aec18f1f5cc71f2f59405477ee81a3754800193349, 0x71e274673a5031715d80e17945334c11bbc7788198db2227c94addd48a5013d2b0542a915316854f1f08991457044400291524ae15380008236ee2bb00207d489b2733116d53000042e94671b432665afddab32ea900048d, 0xad0a40fdd72b16c7ca600060eff89c00061009c180300000c031dc8060001c78b2030444709383883625c84c2ec6ac26000082ec2e2a0c1b652cb4b94232632f11110001040c5c5222e50071c402035c6c1ba030000580b2, 0x19c878b69d9300000c396d2da0002084c7282dca6020098001c78fb224e941080f1640f00691a160338518184c95871815b222385e50b7a4083289980cba3769f1a527f78ed64b923237c770a13a20c09c3eb3d0a2964136, 0x5608ec794781ba4167704818a916b32004f4d91195fd8befd81b9d100044806ba58fa724a00370e746efe9784f4000a7b6f1ec1cc3980060f0e922800140448068b2c1a71a3c45d6423bab7a743bc74400561ae63c8d5800, 0x408311da8a8f15aad1e0dd0ac4122a674a8a280023b6655a9450001408e42082101e4480684c300e681037218ef1c080d638244e36c522cc5363fa7a00034c2011a19ce948900d13a2c80782041957e53d713579172e9d1, 0x207d73191354caa2359341db7eefe6419686d15300023403d114c33ca85ab52a8000e99112220000f2f58a1b31611a493dbdd7bd4ab53b32a98003080bea54000401fe34f2ea8ab4ac432ccb3aae5d1450002240345031d, 0x3a20810627a770c75453842ef4aa45119382a995452c55576aeca376cd6353d00016444806d2c55433e3eaaa00003c8d0b2140276961f419eaa5550001447062faa9000501241637bcaa0000b21a6101d28212325a45b9fe, 0x2271487080001ee3d1c84119c2c8580b70408302618076ae69e50e13a29e905b1c637586b9b7218f5facd01022d1b62916629c7e32b0450dd612952c564d5ace880074c538a70001642c1c78a0234385e50b7734ed426180, 0x19c2c9c78b00149923be2f3fce50faaa18f44ec1bbff51500eb58c654c000eba8a5140018e986b3ea28003a50825c89e53b8a46013d0006105c8b900013a2c1c78b2082e507091b1942dc5c020098745b9180020358639a0, 0xaa4c718661831307a5984d55c0008d0b208208469840c8aaceb9e181e4625864b355c0005952acf4acd5680071e390ba3f1d061a2deaac000c2034068001272d49ac556001c8a6444f6a4d62270001063bc544c8aa800041, 0x322864bbd6855e4055700030305957800140275c78fb224469c8e2f556c9d550dd44f4ed7ea6335872af1d5cb416a34db3266285486d3c558ab5571e24a47ba76e4555c000890fb1fe104108d30802ca9e51555a788242ae, 0x1f1eea0a2057a0008900d01f1ee3fa205640007d91223571a9dd2aa79a6f22aac6e431ecbaad55a0001e00f71e3ec890b0234085d284043e285dab9a7238bd550dd44f4ed55aae91a794240c6a7903f3c69babd6ac92b1b, 0x27aab80003c1642806984001e275c791a43e285dab9a55c85d09e4bc99234d61cabc72bd0c215b8c9b1551071ba43556a6450d586d2ab2639916cb52057aab40011a1f77197ee9b558af722b0d123455292bd0000347d912, 0x8e4078410782806731c6375f850d61014992cf8e18ee375cd20b8bc31c081078da9eb0c180a77a6cdd1fe54c7286b2ad276ab94513dbf77f0afaa6000085d28d31604682015f36857c0038f1602cab056b44431ac2403, 0x18e9923b8dd20f1b53d6183006ea9de9b54cb512d2ae7b42ead322642f6a85d0000421045931cae6f6ad0da6618625a65ce4602bc5d00072e9cc390a6216490578ba198316800af000034ff5fb12a3bd56aae000c1e04aad, 0xb3e386b9a488f4dcab080c782475a41681cc610058204c6e68e53b5c308c0c01a62c34f642e903d54fc1559a67d4711bb659689e8005ecce0584b080007803d1c8411604685939a416c718dd7eb3e3862f0a172958405010, 0x74a0851c8ce140e68b91a51e238cb29ca358020b900072e3f93d00001e281d282119c275c78fb224c718dd7eb3e385cd20bac31785d372cbc0800639839568d8627a2e4694b2be01740005004101a448078fb23434c2057e, 0xaaa9e8510c2731979c2372cc631ef5d9a1f05c92d9691acef111b45b9374da62308e45105d0004722c1b90c7021585322a6d36bf8f74de59496531d225a34a9509e24b72e12d8006e431c085614c94ec71af84c67b953000, 0x5fc7b92daca4b3489534f6542789444b83c4001d28ce510a20000b05a2a98002399bc96c000b2184308000a013a2885100071f5547080007828450800078e3c4e8a01648e42080f042e69058a1728c718dd9fafd5cc708ba, 0x59a00020e18592002e2b7218f58532018564af4762c24b62687600071e2684d0000828e636ac20005a46b22368b7855e8000828e6352b2000c6d8e0bab8adc863d9a021585323b073404850b9bb3f5f8708a21845c871e9b, 0x2031ecd1e21d860166ad05a2631690d6584b594899829c7e32b0450dd61251b2658b5ac5d000160b15628001641142280019c538a70000831496b00071e45969000160e3c652d1000275c791b5a0002e2b72564b255e8db, 0x8ee37468907971178f10d73c4001c61eb3c4000070791725a46b2d068ab26f08ec348000671a41d8001c663c1720001e20d13800015b8c1720ac0009c056e09c2b8670ee2c15800638c6ebf573ac2e69cd812174ec2e2b72, 0x160e3c630c6000c718dd7eac22e81580ec26028080c74bc9900c0e1348289cc0c1a3ebe02c9ee3f0964b70ba000084079353f00004ee51348002b080e0149904e1a4030788a59eb1563587a01800043d4c9eb0000380800a, 0x638c6ecfe2b4755fab9d611c269061172731979c21586e499331bc73fc04063deb7602df4e0f890037706cea09031a05d6b330c9a4d5fb41a98ca0129162af632a910002c08d0a341a8340007241a834004fbb1cb9506800, 0x5fab756f2f85ae0007d912a86b780011a160b516e80008034e5a2d8000280e51ca000b36b9d611c7a6d7f1ee4b30e43fbff8782c56b800042e94da1b40004691ba37000e645b8e359a001e3ac916eaf4000ba0fce680939b, 0x1b21570800ac276011a309005d06f5423b0001c78de1bc001840de1bc00020a30460002cd1ee5f2762a11d800043d3c278000e6d66ab2afc5c850b9aae67f80501018e4f6cd5fbbf9905ed2373695b56bbb04c6728f72d8, 0x5228e9cdacd564c6ebf17257a562cfe2bae75856bb7272202ee2984040032b1a63358729e0da3690c313c5cf3b1a40f70235c3200f50de14c316752e2046000592ee5c4000590c518a001398a614c0008d00f3d47a800112, 0x56408d320de062e44101d839485d46dc62749c96ba2b046000590b04568ac000401a72bd6b8000809c93900004203c9d13a0002cb2628d000e99c83cb3b00002c1560620c40010f1bc3780005851a3780031c1741f9cd012, 0xafc2e91d07e734e6c092910466015e8312e4081b901018f66971ad69342d01180074a68971800736e685bab22ca6b0e50082e4000671652ca00010ba534a0c4002911741f9cd012142e6d1d31c6375fab097257a561cc2cd, 0x47408c5d29178e560c0274092e62c32cd4f4ac89e9ea4497f0afa9100003d1222400031c0807e7368e8118ba0625caf1d7e200ac966919301788d01135aca440009d71e4008000001e0849f972001576b7bda1740018e31b, 0x7febb40007e76a8eab568527091706ae70000349c13800009cc39d7610160300600001802fbce2e618000670b3d67d3e9730005c4b9971000338b997300061cb9973000e94b8971000c21c01712e2000103723fc1f9cdb9a, 0x73408c5d561300181649725646f1cc65e6e4b9cff3dabf6254779c95dc000069c93920003f0a1736e691d0231755ceb08206e47f9489bc730e10ac66378f7ac18de3afc400b88e30c0b9ded5fb12a3bd76aa35220008c88b, 0x175584e51723d4b24ac3985e62a998bda5af6189d3723b0bd80011a1542a80007e76a8e89c245ac583579800ac208ec6ae77b4bc4003985cf97973800736e6ab9d610462547793d64c724de56a7b4bbc0007e736a445b8a1, 0xae758577af1378ac8e51723d4bd96487f2b0b9c58b037b457eb15fc6e4b9c00307880c0c0007e736a445b8a173408c5d573ac2ffce4a2b7b48ddb2ae7378ac9fb1ca2e45216c2e700003c109482900003f39b5222ddcd023, 0x3dc5f5488005228e9772e7c56126bde5e2b0dc8080c7b2e2a64d1ee2fab9c0007e736a445bbb57348eab9d61046b9cff372cbd589cc3da378bc55907f5ecb9c0000d5e2bc400307774bc40007e736a445bbb57348e8118ba, 0xbf8c10000c71755ceb0d7eb340c56eb3eb02b9cafdfc5ec000118baae7584d21007315fb2f03168ab75b90c7b34cfac0ae72bf7f17700064cc8ab52e700008c5d23a522b9c709a4200e62bf65e2b0d15b90d602031d31c9a, 0x3e5a0c3cb9b4468b48caf67f406000397248bd8003a645a8b4000f345a8b4005ebae758593349ad4ef8f45a35de00011b725ec7fab0a645dca445d573062b740c0a16097ed932efad411055686030000580440880017395f, 0x300005d345afcdc863810ac2992b9bda5ce7c977d72b085b083b045acb2582b06000338d1b050002774c304000e94b616c000c20b616c000034894785de002f5b723fd585322ee52208c6b018bc6bbefddfcae4f68b808b, 0x29a000069128feda0000ba68b5faf5b7218e040ff5614c95cec0dfb64ca8da4b0477d6c99cdb13d07c97796c20eb256b1a160c000109a1342002f5b723fcbb9488231755ceb081868ac1afdb26546d26b53beb647a2d8b39, 0xcc6060b60d638968d989f260c1e4de0180007c977a1e20eb596116629ada18300061eef8e2000030dc863810ac2991772910462e9a2d7e60cf68f92ef2d841d6b1666d0684a6ac9584710de16c0006f1cd1bc00003c1094d, 0x15714c2020ac4e60072487c8f68de47a564398b916d5925b00c0002243eea016d000bb948d61046dc93201018e061cc56db0cf68f92ef2d81e4839bc5acb08b314d6d0060000ce2da5b00037218e042b0a645dca4411b84, 0x2acdbc2937700008c0c31db1aa01771c92809232151b6ea0005938f160f29b8000adec18b90db8bcdac00291204bba2716360c000069128fabb80044c27456e2ea9100043d402800001614028000008eb98ba522bb80c65e, 0x3aac25a8659cbac12f58b65e2949b580001e468f29e500003d0c379000039cdb707c8e641181863b636b7bb5771979400311b778c8c977cba4f6c4b751cc5a27951b6eec7978da5612d432cdeb16c949bc0001462d85b000, 0x39cdb70030a018ebb849073d1bb658bf5cac21486099296c45060adf0000e62d13ca8da376f40000739b76ae680c3b8cbca018e823b1adadccbe46e0de1062a85dc398b41021df3ca8dc5db12ddd8f13a6f2796d2ca3, 0x63a08ebe5726fa0c4b90dbbbb5f5901b452b6b1f6a64c8530cf220f6fa00007a0f41e0011c9e43c80000c31dac15c8073b8cbca01062a88be52508bde8baaf06eab09dc2a9be80074a339582b0000338a4949000e98a4949, 0x3448311d9d5560de706c5d344001f23991b6460a911534400020118230000c087272ee7dcf3d722d83cd19188a0460003973023d8a7b6e6ec4c9bf8be7486888b45022c0000c3b843cdadccbe401ce6db837a6f82872f280, 0x344002271482c717dbe8001b7178d19726f8000069128f668c00018770879b580e736a01ccbe46e0de9be37d23268af1dda1db17cb1aa8230688000b21da3b40036b732f900739b6e0de9be39a030ee32f280608466f1dda, 0x625c8958ef6a178ae53f5c677b9a9a95b32e080009d2564ac001681cc0614031d770ec019b7aa36968e7a377ea2ef2eb820002c92d25a001178d19726d600148b066fa40983000030ee10f65e50008db59a26f8a45be902, 0x6de605838727003cdcb8f66dc4c9bf9316e23d5cfb7617cf0c6cbd0562f54ffb9e0ba2fd18b8a251166399410ba000d1169046061403b8cbc8798336b066ec0b880e142e6d8e8e62d146d8f248b4ae0988309b035bec6dcb, 0x2cb5f11980070408c0c2807719790f3066d6ec0b89a22d203850b9a63b606b7d8d5dcdd4d08312e4920b1a95bc51a62855e0ba8c594d9967a4c2f985d00027498130000e9919a310001002e85d000e402e85d00061c2c05c, 0x3445a40c3b843c03b2f28063a08d831716d60cdc105d4671a507c671bae153231e70e17400023030a01b58a163b1a5faa0f52ae18b03876417f6c713470e0001e4c470e001d29602c0002eed5e640e18002399c2e1400172, 0x8be83dc38002740614005d098ee32f023554689d831e5508688a96d97483dc10000828690d000083150d100001ce6dcd0187719794031d046688b485d732dc05b919bc55f2b02d00627550637921d1742e80013a43887000, 0x2840c3b8cbc993185a5a26c2499830bd6e26219cc716001c838971200337c367120000c2800ba131dc65e7046e93228141856cd13b02051e9c1000030a002e84c77197811b82204e1d24163710e0800041cb6e20002ee, 0x76a061dc65e500c741197146664a5c969760e0818de2ae1579905816536659eab8c20c9f3ada571a0007dd09704000070187719794031d046174263822e2df1b5a332d2ec019bf5cbae2cdd1e5d0d47f164d841e846c685d, 0x974c78a421a726000070a122a398353f271c0000705d1c22888038d550e6c0c3b8cbca018e8230d7420b6abca0aac14431e542dc25d1484341ac0000e1438b08a86aa0b0495e06b000c20c39d70d41a80006a0d763835000]
private def sub_c_0_5 : List Nat := [0x1c22888038d030c7435b93bc75f44586b00028515bb5030ee32f023d36e0a75b453aa779c980001c174708a2200e3554018500c741186b732e38b6cba72683e5c06b0000382e8e1144401c6aa8030ee32f280510377161a2, 0x1ce6c358b7760174708a2200e3450bb5030ee32f28063a08cd64b99864e8f2b9471ce5907cba490e70811a27dfa174356bcbac82155fd06ee74000414731cdce0002dae54a03960003ee8639500022f4dd7d7280000705d, 0x63a08dc73967452e8fa23241e52290cc318472abc2d85bae880000f4648c80011a01e7d0fa0000460614000e76a3845131d200e39cb39b280920b18a77103bc1bd8e41ad90613a0af186dd1000080e81d000030308dd0000, 0xd3642e5cd6b394434eab9d000e3c4e90d21a001cb90b2160000705d1c22888038d142e6dcd0187719794006b7602ddcede37448af4dd3b972a206e9ca3448ec3580073b78c0739b0d62ddd805d1c22888038d76ae680c280, 0x7719794031d046174708a2200e3435a64502830adda57602dcd13092057adceb8e72d4f65d14871073da6572b097b97fb52a7eae14305d000ec050818500c75ce9ac7292e5ce8001428add839b734061dc65e500c76f1da9, 0x71b0c72e89b48ae8c000b271e2e05c000030c7411d6a7719794006b71a831d13b0746000073b5030ee32f2800469914095bc606886e90273b1eb1d3a20003ee8339d0004487dd3c71a001440dd3e2fbc3580001ce6dda818, 0xbc7789d81197509931838ba26fd4180a248aea40031dad4039dabb8cbca00f938d1444031609b3e35c1cb50848ae9ca065da42ea0000b0234b95d3800030c7411d6a01ce6ddabb8cbca01d1b99298dc05b8b8144832b34eb, 0xc5959ab739663e57ec73ad000e3c580c31860000c31d0475a8073b57719794020c3e4e345109b3e33ad22e5d7580000c28063a08cb8a330632e6f18337540001185daba03850b9b76a061dc65e500c75d19714660c4c94b9, 0x6fa58d7737d000bbe2615b7520001185daba038508187719794031d752ea9d6b99d379e2f1d7d066401d11f2744000070230bb575d4baa1428ac0c31dad4e6ddab9a771979403ac7602ddd14b9a407c9c69ac39430c610a2, 0xa2676d8f2113c8fdb213aa0008e4ed9db000061dc3a243c3858e8230bb5a80739b76b9794037d732dc05ba0c550bbc6ee0d20442e89aee8bf5998f6853e8521ef4a5bf1976f5a45566948baba90002c959ab3000ea48144e, 0x771978b8b7c760e2d77e0d1bb9750f3095e0982fc251916ea8003805e0bc0000230bb575d4831bc60618e80e4665c5d10e1ad4285cdbb8cbca01b80b723378ab957d1b6de14ab7a754bbc9c264c600c289b780000386ee0d, 0xe3c8490900008c2e80e7360618ed6a500e8870ba92e2de1be233aba0c6f1b6b066ec1fab8b5de42eb30a152b5c1d55eb2e01d516b897540001185dabaea418ba201c28470b78030c7519de3500dac19bf552b5c0da3a7, 0x6e02dc8cb7874400051b786f0000394f96f0000501c1382000070a1030ee32f28063a08c2ed5dad4e8870a1e7525c519831bc6de1be36b7600cdfaa95717579779028d2eaac0d8d3425262810721242b0785d000e5c8510a, 0x5a6b7d81062686f155e214bbd94bad75d66644b3d578ae24c25975e0005811a590eb80002174a671d6800c1a408633aa8a041c8490ac1e428000a3754ea8000729eeea80000d752ea400307700dc5b69352d7675d4800, 0x500e2dd9b969d78b16eb8d1222a9d75ac766000b4818cba08d8ed8dadf6040739a0ba70450b9b771979400e1752a55d91932c6454a4db65dc790189021de4ad8f5e2abcbbed2b293d0c42ccda3c66ecc003af92d138b43b2, 0x77458dd7baf0011ea271637740001181863b6342e80e736ee32f2804c8a06d2aee6124cc77deb713624d53b7000039cd05d382ed40c3b8cbca0011b96c594ec489dbc60795cebb60000632e823ade039cd05d382ed5dc65e, 0x744ebcb8bb372c385d4a95764eddd8477774409d7800030c740739b734174e0969744ee32f280046831542ee765a45d900022a39b213f27660000c65d01ce682e9c1142ee32f28063a08dd9bb076c385d4a9576f1dc812ee, 0x160e3c680d00015bec0aee50258e2703134236eaf477214eec0058d01ced5ccbb2766e5870ba976ebba27163764000b4102d231324b15b7611dddb8007003c1d900003197411b1db1a039cd05d382285cdbb577197940169, 0x30ee32f28063b975d7bb277edc05bba29d778dd4831914ebc00023030c75403b8cbc1740739a382ebdd965db1aed5ddb9676cecc6dbbf001636b780e142385d4a95776398b410276e0c46dd708ee34140c8b980525dd800, 0x7f6c0cb8934579626828c2760ed9d90000460618ed8d01ce682e9c1736ed5dc65e500e645bb751c2e5b16642a0b0f15e375000039cd8b773208c0c31db1ae682e9c176abc5bae5cc845a28db7500008eb780e734174e0b9b, 0x8c0c31db1a039cd05d382285daa8075edd5d90e1752bc5f665c12b908b89e4bfb624a48511dd22ca01685dcdd4000b21dc3b8000b00a2144003af6ea08c0c31db1a039cd05d382e6ddabb8cbca01cb62c1cd909d99c9, 0x480eec000274e68fd200000b68fd1f800ce148275a4047f7811f8000badd4070a1456ebdcd1c176a061dc65e500c74118e15e3975d9169bc6eef4dbb60000cc459777640001181863b6354065c12b626ed0ee06622cbbbaf, 0x914dd40000e76abc5818e1578e5a82e2c77e0002eb7501c28515baf0460618ed8dadee68e0bb5771979403b672d8b0733bbcba3b981d89280af09a4657600ce82de3d36ed80000e1428adcd05d3820614031d76578f0de9b, 0x77600011d6f6ea7a80739a4485c80c31db1a174e0bb5771979403af72ceed203b3732ed80000e736385d4c8a7602dddd3b775e00011d6f01ce682e9c1142e6c0c3b8cbca018eb75456ebddb39916eeff2eba277778dd4831, 0xb4ac25a834cbdced80000e734174e0b9b76a061dc65e500c7411d6fb1add4b92243d4edb2e8eeb123bc4a9c91c2e588abbb710c7ad2b10613965a83c0bdd7bcd7b75000e94109af35e000200d3966f000000e736e645bbbf, 0x2170c5fc3cb000dd6fe9b4adc039cd05d382061dc65e500c7411b88434409d81ac788c81e42648c31dc80567ad685de5000344f189d3c80001051cc6f78c001cdbb5ad559885c3142e915fc620066f1000375030ee32f31e, 0x466f2eb55662170c50ba457f188019bcb00008c0c31d01c8ccb8d6e6eaee32f1cebfac81e58e62d0408f251b41eec1e34614c8f2c00023030c74072332e2dd5cdbb8cbce7107bcb06676c6ebc68c2991e58007fe402b3d6b, 0x4c8cc5e6bcf7600cc6da927a546c1894070d68af110061ccf63e5a3b302686a33f7a8f6c000d31ff569ea0001643506a00060f0f5e90003b71846ebcf0005a08151b8c2ec1e6800adc039cd05d382e6dda8187719798e823, 0xd36754ef3db0010f15e2a1556f6c0056aaccc7de580076cdd40739a0ba7040c3b8cbcc7411d6eb017f5d3b647945c519bcb789909901e441ef6de33851baf28003752e208c0c31d01c8ccf220f734174e0b9b76aee32f280, 0x39cd8ef268061dc375046c742e8ee796739ce0a1735979c4193369775edb1fac088d135783d47574dbff2015add73305ae77800018771978ea9de3aa0002e8ee01ce68e08a1030ee32f31d047571119ac4b55f1123db, 0x268f2dce2ab4c82ab4331fab888cd625a6f0f28000187719780739b1deed811b1d268e7119b88326e682e9c134583555b1f18aea9558000ba3b9e50953bc7780005d1dcdd40739b030c75dc0231de4d1e59ce738779199de, 0x154f800022b764f70003b601ce682e9c1736061dc65e500c74118ef268aadce2647b6f71efd6ad0c2a95580063eccad43df000e6b0da26af8f7000223358969bc3db000779db00e734174e0b9b030ee32f28063a08de50ef, 0x804e20b89de0008e740c020017acb82f67fc001c78e41c80000c3b87f4f98493092e0fa8001563ae248490000828e6393e60001740739b734061dc65e500c74119aa40b7ad84da54c8f8342b32b7485c85bf87c4002b5686, 0x382e6ddc65e50008de5406c3701c771d5ab95aa1890b271018003af48101c0000e76b5e0d18ee760ebdc14060000c46d9a3794001ba80e734174e08a17360614031d770ed8ef3ca55776afebdb368f71f13ea1c8ff98491d, 0xcbc6d1ff30923b6960131e2e2e220b000030c74ef5726ea039cd05d382ed5400231179e2f1c061c2402c73a7368d9203c15704ec2030002243ee9f4150000c5a2add5b101c0001863a77ab908bbc65a73c00e1428adcd05d, 0x35f06da65dd062d156ebc082c002d2c0263c5c6eeb455baf020d8001647bcf78001e67bcf78003de134663fa3de00072375030ee32f30923b6960131e2e2e71c414883000006c0080000183c008000007237501ce6c0c3b8, 0x69969502800062d156ebc08300001080f288510001de6ea0618ebb8047059fd3e67d424827b1061363af75ef200d30d7c00bba0c5a2add781058001de6ea039cd8187719798e8231c905ac7100801062f59ef5ecefaf75ef, 0x1261f52ca6b88a05c0005b4d69ac0038312624c002734c4988003ec46062214800030ee184b1d04763aee9008000c5f623031107c0000e7341760b2053bcdd5cd8187719798e823bd67bd16970bdd638a2100801062eeb1e, 0x63d07db21b474e9920b31db095c80739b50008e00407bc774a1497160a05d768e6204f34f22ef41e0640001877197984da563cc76c257267aae193df46ea6d1d385d01c285404d211c0dcf20bb20c4a47701902f46c65a62, 0x4c90598e9deb095c9ba82383ee9cda364032401313e2460e210d161204ec240019000c15e6b3dbc75e018be2001656ca26b6d4bade680008034e5baeb000468582eb4d60000739b184f89310006ea7790281877197984da5, 0x40a0000739a3823848058e71ce9cda36406501c775780320000c31d3bd612b937501ce69dc65e04705902b09b4ac780c8f723b001ffb9c3e88c8a440771178eeedd22e2c140b8170019b87b8f7000061dc65e40ac26d2b1e, 0x1ce680c3b8cbca018e8233bd5ca0301746688d135e3033001f61ea752e8d551932c6f88553315ae05c00018771979401a2c1a40a4e47a760f88003754c48ddb2ad85540000c3b8cbca01c421a204ec102a62000aaa3b95b, 0xc8549e8d9403a20000c31d0ba05d4004c752039cd8b76e0e65bab9a382ee32f2a8818ebc770192320ceb91d176cb42eeba736949c606420320000c3b8cbc2dd06370732a018e823bc75e2ae2d03ab5a97790b032001ba85d, 0x2e002f1d7d2327440037501ce6c0bb707322ddbd05d030a018e823098ea40ca333a246582169bc60188c16322a522600190000640c31d0ba05d4004c752039cd8b76e0e65bab9a38208ebe572062edaeede274e6d06d8c0, 0x4908dddb0bb3aa0000c017cbadd40739a0ba705cdbb8cbca018e823732dc05bba26f53adbc169bc6385d4baf23036d1996322a52260019000039cd05d382e6dda81863a08c0bb996e02dc0c8e1200e0a759d15a00c4eabac, 0x2e03850a95030c742eba90468ccb8819cbadd5cd1c1736ee32f1f429083e45aaa5784a644dfd5117e2f5bfe2e0fa916ba3000eb85556bb90f1885aaa0000600be5d6eaa018ebb849073d1b8bb3bc0000c017cbadd54031d, 0x7520c8f962c64147ed60aa758001d197103205dba80e734174e08a176a06140023aba68cef3b070ce094a9de00008c0c31d01c8ccb881902f975cd05d382285daa807940c4b4d5d346f71d83823bce8cf239c1cce8c001de, 0x21468582d98214001d1bac6ea756eeba7030c754000e14205f2ede37b808d19971032e682e9c177197a90e2c1cc2463d3b01b6e2dd43201556b1d40006ea756ee9b474e0600be5d01ce682e9c17719794031d04650140c8b, 0xbbb7f5323e0556ccb42d72b1c2ed4a9de3e4e723d2267609c9c990a0002c8679de0007540c81802f975ba80e734174e08a17719794031d0465c519ba3bc6f70ef5dd74e6d1d63a8752a5645d7dabce18b447a76036dc5aef, 0xbb4245edb9c554e35cee3002e00107aaa5540005db8b280e4c000a3716e2c000729f6e2c0010a2007540c81802f9758edfdb1caad310003aa0640c017cbadd40739a0ba70450b9b7719794031d046429311932c6520da3e2, 0xb31576be10ab476c59cdb27c2c7f34e6b3ab9b59ed944c4002ae66d3aa0019805dad64280031f6657202e80016046970019000061dc65e500c741180e734ed5cd85d382dd40be5d032754850e1200989d3b93064aaf160e6, 0x614031d02f7f1d38bb280ee15563a70998cb81b4ae5906f582380e68dd83de296595e539b1428b4b4bfe7b8fa955800bf8e4dd3aaa000061dc38402f98f32e67bd6040ff31d046d24b83bebdd7beeed8235e065a9c18, 0x5c03b0df9ae710fc417920b94aac0038f240480000ce35c6b800017030a018ebb804698afe572554e9cda63a176aaef1d5e70cb804e0ec508e21779046ea001c790420800045818770e100be632e17adcda2345aff9f52e0, 0x73889ad1bc066212ed2c007464cc25800080e8dd1800303089d180016012c258003d6e6c9a2231dee70f58001162544e1b31d87adc43a02567ac000ce3666cc00018770e100be63bd6a018edfcae4aa9559b42e178f4188b, 0xbdd695a62ab000061dc38402f98ef59fe500c7411b75200aada497077d7baf7ddd35e0660c57c3467acb484b02a3d0f5800030a0011bb870805f31deb3fcd26f75ef35e065df418346c76be1eb2d236eaeb9a7362849a0ef, 0x8c0baabbf8dd40c3b870998ef5970d066d18ed726ca8df2f2804c8c8977d5d1bb01dd45e31c85d045ae07e23b1d60002243eea23a80006d1b2a37694d32d2dd264501eaeb75000061dc38402f98ef59fe63a08da4ae7, 0x2f98ef59fe500c74119eb46ed9555dfcae4aa85d9b4c745001ca9c6eaeb04e407347725d80db921049158a137e0bc4e000030ee1c2017cc77acb86833fca732f31d04778ed608b5c0c804e0ec35d5a94206b7e2ea07209c, 0xcc77ac081fe500c75d39b42e0d26b92aa176c131d1401ac131f221e7bd46deb8423d60004e39902e0400c28063aee11baabbf95c9550bb368c131d1401ac131f221e0f2e6db84a59e4f5c211ae000e3c21042000061dc384, 0x736dc1ccb8402f98ef59fe5017f2eeb494c4b41df5eebde4000c84c508770d7000030ee1c2017cc77acff280138e64d71ebbf9775a4a625a2b41df5eebde4000c84c5087704e0001a63feaba840006b84e399030ee1c2017, 0x1ac57cf5de31b60c4214151c28788c1ae000061dc09c57384c15b9b6e0e6450b8402f98ef59fe63a6b9d39b46c85c1a4d72b08c132515f3d6c14214d27e6aa84c9ae0001062daaa00034c7fd583d60000c3b8138ae70982b, 0x2f4308d1bca761241580622f400006bb676c00183c0876c0002021e758000c0b970e4dbcab30773edb9bb1326fe2f9e193107c329e640843c0000c3b8138ae70982b73605d4031d046e65b81ae46ed9555dfcae46d182119, 0xcc77acff28063a08dd39b46c85c1a4d725c05a6f1c07af0308d1bca800ec1c422b3eaaac001ae030ee04e2b9c260ac50b9b70805f31deb3fca018e82346ed9555dfcae46d0b83757fcb8341969bc701dd655d76d5e191678, 0x61dc38402f98ef59fe0977eda4deebde6bddf023ade0660c5e3b02d4c0865e63b666beb3dc20c9f3ada51380000b8187702715ce130566b8bd2abbf97753104b20012c0017a35c061dc09c57384c158a1737975c2017, 0x977ec95818770e1331deb3fcd26f75ef35eef811d6f033062c0b5312a0432f5a5b58d5708104344240cc262120000202624c4000c0c254c4001c1890120000458957364d1118ef7f66b800095cbaae5ffe131de0adcd97a, 0x392e732e8762e47a9123b27465e8000151e83d000018770e100be63bd67f825dfb6937baf79af77c08eb78198317744e100bc6256c0e5e500c744597a35c6cc76388256481d03f167e241181334c8f8342aea7fa5e800017, 0x7797515cb3f1163b1f91207e2241323267c024000095adee69cd8a12683bce4e5d0ecf71fd972448e8d558001384000c3b870805f31deb3fc12efdb49bdd7bcd7bbe0475bc0cc18bc62554031d2f4ef07a39a7362849a0ef, 0x1603d07a0007183d07a000404930c08f30e4161cbe636fc0fcde983190329de5d4b94472e5dd569a3d00009c200061dc38402f98ef59fe0977eda4deebde6bddf023ade0660c5e312b6072f28063a5e95582b3663d3098d6, 0xbd6a8d820230008e85bb7002f7eefe64174f5c6c43047090a0ac3bc2a8af46d81800008c0c3b8500e100b9fecc77ac25dfb12ad25df5eebde0644e100120130ee11c73628477a9539205c003991e81e5423bc6084700009d, 0x7360601191c4e98ac0c0003fce6c5bb707322547793d0469d0259d97da2404e11c000338b389c0009d0480ee120000ff13402e9d2c404b400d99bc48a3c85944800074c12c258001e6824258003fc05dc2428cc7586b99ab, 0x556000ff3495a0c12eeaa36cd586d2e40612d32f72ab000e6c5bb70bd798dc2274096800773a26f17398217a000040ff0b7bf77f320ba73695c6c182360845c1b91c4ee2c4b380014740c8e00013a45c8b80008107011800, 0x77d7bcbd090000130ee017736dc0c00a152a59cff0951defb44e13d2682ddcc97a692aace4abd6177bb31b844e962025a006ccde2451e42ca5e80011a160ae95e800368aad558003fce640bb4955768d42571032c85925bc, 0xe6c0b911608466bd111000d25cd8b76e0e680bda416cc7d2129839959eb416421a86488c62222002f5dee692aac000a14e9679ec84b27a5e8001fe7362ddb80a173205c2618052a59c4a8ef27afb44e09070998ef5b49, 0x27b17f2b1403a2b406b571780f5db309ca36444001fe0302402617a70998ef5aab6937bc0c9117363bc9a18016edc025a001dcb80e8b78914e884e1692304440039b16edc1cc817096800771d16f122968165ae2791b32e0, 0xae2240b49112304a80038f13a4a88880008034e53890000e6db8017030130481802237eefe6412cee9cda0455c0060000d30812a970000030130c00900207f9cd8b76e0e640b9341de5e9c2663bd6aada4bbebde6bc0c911, 0x235915bf000030e6c5bb7076ae640b967b055c16809022c0c4731686f4dd4b38001f7469ba8000804588b0007362ddb80a1732445f6cd20a33ca52940a58018b380000c6306db04bc40180037002f95822d723a363982119, 0x528001cd8b7040061b9370142e640b9676fce8ac1570794b49683e2110fb9f51b92ce00010ba53726e40000d7d4fa800307808fa800040832f88000b76e0e66c157022c0c5bd56f79400088b647dabba690512813c9d1000, 0x330dfac8294000061cd8b7040dc81723a1810a1b80a173334828cf2280af29380694aac24a37e5113b8550485e659c000187362ddb80a173205c2612a2cf5c6c18235a0c108bd709a4146791542805a14a47c25400087a94, 0x3a35c1888d0bdcbb986adc0004e6f5a74b3cc2b43defbdc6bd86c183935c068294000dbd6e12a000e6c5b820030dc9b83992548e81742818059ec15705281cc8b3ca1cc458004f2a36ddde50005a4af0b41168a122a4a1b9, 0x62b720300001e468f01e000005d68571abe2ddccda593801818adc643576d0b0d808000890fba8eb70000a03a07400001822a58dcd8b7040dc9b83b57333ca8dbca63c8ded2b756904a89ca94850b71684185085d14a000, 0x16e0815e1152c664db9370734e640bad0abf5c4e845f808cc998c0663cd92c75fd81012ca957a00c0cd50c06000b4050b9bb1d60afee87096b482857a802464445aa7c40c604000164140280005a0dc1cc8175dc78048006, 0x734e640bc06bc6746b855e233a1cda5db5dc496040062e549e602c01da740fdcee82d62d0c90e3e212dfa40600010069ca482c000519fb3f6001582a19460cd60527810000582c05800008d0b024a4940001822ca50b439b, 0x5e6122030002343ecf19e3000e6c5b820030dc9b80a173205c8b1932c64554a2bc80c8e817697817022af2d08080c6afb3109157644b7e22c00023a669dd020000b008e11c0001822ca50b439b16e0815e1152c664db9370, 0x833420733726e13adbf02e14378eb81199a4470e4ba7838001cd8b7040061b93996e05311d4eb6fced4f1c2805c284a02bca0aa2316406bc75c2af2665e70e5900335e349c28c190010a0170b76e005d6840406357d98c8d, 0x322001d282132307c0041cade7241887383800190b65abaf7818c1c0000b94a84c528001cd8b7040061b937076ae648b1802988e8171e39d6dfa0ca94a1039a0e0310e6f7a481c946e458000187362dc101163005311d399, 0x5a0a7a0e29e00005eb88209e546d8f237b4add49534f830a10ba41c00005d68571abe459cd8b7040061b93701424547341c83eae9f6cd28444714f050bfaa78001192305a611000160085d28d3234100c8aba000ae8c8ca7, 0x664a780004055eabc000dd7d7020f8dab84a000105aca270206ebeb53c00050b9b16e0800c37222ca51b839953d78c8cd72bb8470683a70a27260fbed52ec7ad2b48622c36f7297000285cd8b7040061b9116528dc1dab99, 0x48b5a862a3aacd17c25c2d0003ee8942c0000614b9687362dc102bc280285b9116528dc1ccde323378aee29e2a801819aa7560a85444ee0910e51d47c22844d5c29e0000800b85174e7260fbed326a7a12cee090b0157dab, 0x91ac1003165ae330118a97000e6c5b820030dc9b80a1734e640b916528a5ca02bc2d0a796855fae274216a881bb8b20231e662cc8f24300907ee4696522c001f593883f0c000017abee6ddad139dccc5990488580c55d138, 0x4e8ed5b81e322ce680bc3083f67425c067e978cf41e52320ceaf9fb4488466029e000e6c5b8200318b1443726e0285dab994cca5ed62d08385015e40452e000f8b9b16e0800c62c510459b839a73205d8f048a365015e1fb, 0x16e0800c3726e0e648a8e6c84fb4c014c4750a275d054e8dfb068ee392bcdfa3f641ea78000187362dc10399510377162977d6600a623aa10a7a0ca97000e6c5b8201baa214bbeb3005311d39903026e1ce2ca10501b9428, 0x63d46ca04195a10b6b8a3180c002f1dab2330640029722c061cd8b7040dc1cd39902f010c02af7d78348110e21b44e7740babd5ad8f0c5474b428dd67ae250025a318bf0180039b16e081cc94c8328ea84404000a5c8b39b, 0x40a7a0319322cdc1dab9902f3ca8dbca63cd991bda5ae360c11b75690d419f980bdf7bac0c04616f2800297030e6c5b820733018c014c47542282abc80c0020329722c061cd8b7040dc1cd39902eabdf5e0d20443886d13, 0xcf794f000a273b824167000a5c8b39b16e0800c3726e0285cc81753d018c9bca280af0b451363d010c03ed12b76afe9190a259e93806067295f137e5a0e8af158354e45e3e1170002dc103992994151d404000061cd8b7, 0x53d695539151cd909f69802988ea142799d69d0ecb7ecb23b9889c97ec8c4fa571920c100316422e0002c2794f20001037202f3ca8db6646ed21a8571b06dd6f733f61b6055380016e081ccb702ceaf31831e09146e91915, 0x22c0013989e13c0002d89e13c0004f09fb382780039b16e081b80a1734e640b8186e44588b82ed0f9754a04c3a26016855fae2241b3231256c92b04222ca454f2018000459cd8b7040061b937076ae69cc81752e45cb3abc, 0x74a5e08b80073605c0c09e1c2b35b839916e2e13a4289d6dfb2e82022d8b08ad05c60af29d8060e7241ef3bb46e4580039b02e0604f0e159adc1cc8b71709d2144eb6fd974103b5a105015e53da0a019442b091a2a824245, 0x28079a9e8064ce5d72c806000e6db839916e0605c27470845b31deb3fc05c4f0e159b0a2758c376a78c1014c2ce01818d5eae029282d3bc605e00037ecba1ccf32672eb964b38000e7241ef30346e1cc0009c22f7f0a6000, 0x1be588a18009d72285c84c000018070ac0fce64a59162f00a43c84c052001c6029052001c63e82f0001c615e22c001f20181ac2b0000a013a2b00c00073205dcdb7016e0607089e170b3675a747090a08b1fecc77acbc508, 0x1bafbc2114c0c2fc8640001641282500001c02815e1300c9352f0c478c130000b22ec0a40000605603b098ac0521307a0c87095b40300000c039cc84c1120bcb156dc74130000067321306f9432c43847184c000019cc943, 0x148302602bc261f8030e1c74304130859d5a18358260008e42088510a0007080e01483015e130fc1bd2985904d2e1268260000380800a3fc1f8032881babe0d13270b3a1c640e30a03b615059001486761401c60014400a, 0x78c58b42943000100b1162000e304116200061c2c397302c1ceb85c2ac1c9b7b6e264dfc98b711eae7dbb0be786365e82b17aa7fee20829eeb1c6246f1040000700a05784c3f006374fd55924dd0f9774351f0d650c0000e, 0xccf9a7358262862e564beccbba1f431621125e0874162ed9b6b4162000e33499780000380502bc260180b962b6c5db36d68664439e3162000338cd976000e32e21620000380520c05784c3f00628637c44a5344a34437bf8, 0x8c289417969ada12b1d06b0b3a182c80005784c3f00e1be0be2f56d1825e00002bc260a42600e0200283f20c2c41e417ace1be2252996ea3e9657c4ed2c40000700a4180af098290980403f00602e5a6b684a70998f32811, 0x1721e62f62f40ab24b4d6d112129c24892b8fb331e65d0e04733e86cd2438bb66bcdb5a0250002c4ec015e130521300700a0fc0182ca642b66886e8d11220be2f63aada164001627600af098290980380507e00c78a8f8dd, 0x3f480148e144b178148007185641480001c02815e130fc0181484c09452c2c82c2f02f044a5344b22414028000e3014028000e305e0bc000e301602c000e31f38590000af098290980380800a0fc0180b9627605e02c8e1, 0xa0a97835e8610a0000700a4180af0987e00c05ca18b9592fb32ee8710aac12f686d0acca07976ad19b42c80071847c2500009803817d6d0520a00507e00c07e2f52a1c38e8ad891344374160000500380507e00c52c2c916, 0x7eaac812e0d173a1e46cf6d0c2143e0bb04a0006707c0f8001c619410a0000700a05784c030591c38e8608850de94ca10bc5103742114c7defc830859000e305e0bc0009ce844d849c2f00000e01483015e130fc01842ab0, 0x2199733e69cd65a5de08b0500af0987e00c05c708b938b176453ec592377068c4489a1d8948d785a1999176cdb5a00880005e03ab6b84cc604408665ccf9a73596977822c148280141f80304c058ec10604a04c1662e943, 0x141f8088894a63940984ca54570088000520a0070100147f815e130fc01817969adae11de08b04a8482d20c0232e0dd2885f03231d13e1c696476ced9b4098088007186d81300001c028148254248302d02fadae1331811, 0x842c65d3de538ec0e546405000008b9a00c05eb0d73356dc9591fecc6899125eb5462eaeddfcae507cb859f61409800045088094000060560383f613014040088df05f5b5018c157358455ac94c835c5c9ba0220001400e, 0xb4a68b2cb092723741482c2e8110000d31ff5581600002e6e808b9a6fc7c9bcd5f2747972eb9b00c7fb3193dbd77eefe1b47fc5c107a2d050c8ad29a2cb24e46ee0dcf40a4ba02800010069cb1052000ff011736e6803388, 0x274688813870949201400000cc78250e6204815d821a5512e8b6948098000088173fd6209ee4108800008980374e680338404cdf8f93793ca4e81404463c1287310240aec10d2a89745b4a4028000019c3b882c612800006, 0x18721744602ac005ebcb24e73d0592e82140037e022e6ad2e59612c449cdefbdc6bc264b871a1642d0006f27949d0290b2000032881ba6882600000c3dcc430946012800011300018dd0284e8764808446e4df8f904c, 0x21680333115557eb40855103746bbbebdf7b8d7819052214000c418314c6b80072e3e8620000226025c217c9621442800022e6dcd006bd621455e7a1722f1183e618289ad2085000338c58c10002c8660bc0002cb3f0b9, 0x3fc899c22a3b1190472800cbadf9be36b2d20cdfac002e421400011300e6dda80602e0a0610c313c9d2cfb7e00212842d5d71aa206e8d777d7bef71af033062af5701485c1cb0280000a008b9b1849d061d9f0946000bb7e, 0x2e2045cdbb502e3086189eb3edf87d0312e464ae5116bdc4f8d7942000ed5cd3bebdf7b80c91f970e342c93e00157ab80a42e0e588f8000220186222d622f988b000705055d80fa000045cd00602e216b0d73356dc959026, 0x2e204450b9b76a0180b8c21862793a045b3ee1184b7ecc76947d31e0625caeede397250c19bb02964a68443c9a45640001173405ec5d8946452c001e4738398a1800050044c039b02f7ac728c218650acf8016fc394005eb, 0x1ca5701400060cdf4ae000022284033ec456e6dcd1fe27b7eefe1b42bf138fabb039517872800022e6803017356dc863ab259204113172bc26806dad68ee41c14000022018c00281ca56442b7204ce113a1d908840413000, 0x1cce20b1000022ed5cd01771b59b16396284ec0ac9ca3595e8ac80071b574088a176a05e5ccc3c969153355ed36d15f11590000195421a974520a100002e0a06181173630acfb7e002384ac9421ca00013006051975bf085, 0x68b574bb0007600ce061590015eb0dd782840000b828186045cd8c2b3edf8008454e82787082676a1698f15966357cb13962ec509d805a00004450bb573405dcb14270c72a5ccc3d3683e5d42a06f62efeb642ec00003115]
private def sub_c_0_6 : List Nat := [0x1165e0d613ed3659ca6508a7a50013000bd67fab813e6937ecaa3a727c002f7dee27c6bc9f000bd6045cd81713c38450cb922da6ef7dee27c6bcbc000bd6045cd81713c385cd0067c41bce54c322c7bddf5efbdc6bc9f059, 0xe4605cb9870b0e01b70f5264dfdcfb7617cf0c6cbd05624c5b6ba4304dc47813fa7c3940008b44709c2d000ad1722b3330050000088a1736ed40b826050384610c313c9d022d9f708df8008e50b47fb31deb284564bb22b, 0x8f40980009d20a4140010f50a59c000264c9586d2e596fd9771815b022e6ddab9a00c05c708c21862793a142002c2588939bdf7b8d7828c929142c85ab99690859a278c3949f0001ca36c72800080394728001ec53d84307, 0x3389b13600001902bfd0665e00001173405d0ba19ad05d8006858620a09f00002205c1365e722f153a43142e4f8bb026000e416f9760002c9e993e000045cd00602e0993215bac24f842a0c344ec22f1caabf5c4b3905, 0x8c26500001704c780771420220191198b2e5784728db1c268cc580002e098f00ee2846b13a65e022285cdb9a4185e0708c313c0049b40c2b262d9955f449056b7d5dd36c89c318b00004450806344131c6badb59a6e9d98b, 0x19c1209c5000385d80337d85c418d5eb4466cee511cf4946f59b60002c15a19b0015a2b30286620a0000263c03b808b9b02e4f8c590b21d5a0c580004c3b8bb274cbc05cf01420222841298b32862c0000678cfe132033, 0x13c5c47d1f50008ac1988ba647880010d022e6c0b8261dc780140c54e997b068dd3165085082576a01932331abb5a9c6a4526c384db1d1062b75f65321166d80055eb4466cee1c53a20033d5249df7ac2d9c500016ce285b, 0xac3696d66596137ac9c9f52b680d063b042468da2d712ce4163d1b600078077011142095cd81718627800c0b26c8480010db598346e8117345c418d13abaec0d63793b680c00011142e6dda80602e714ba4183c5001560e1, 0x482002d25b277cce6d8a030003b93a384cbc045cd8063ba7bef5e636e5966f83e619a774000b071e33466800cbc990add61b4b965849390580a4ba1f5000045cd81704c3b8f002818a9d32f60d1ba62ca10a104a018869b6, 0x7360a062a74cbc374db1f53c557f06b84734d15121dd38a39120e63488dc984da5ba42ad26b1e0d05c5d851b8869a1268001c805eaf81100cf9855971a76bc2f5a0345a9340038060091000017abe044035eb407a0d16bfa, 0xd586b9b720041fcff0c3206ffc0100035888d2d1fb3ea00008b9b02e098771e00503153a65ec1a374c5942142095da80636c7d4f124d8002e87089e1f4f48b89ac3ba714720ab482c24db0000222840b8263c03b8a118b, 0xc05d563f121a24aafa0349c000088a102e098f00ee28462dcd82818a6db249e24e997b068dd04aed4030ba801964708c313c714008fa1c85d1889717e2fa41b24d0005582c03606c0000b8ee3c00a13a65e02228412b9b, 0x3d0000131b60222840b9e01dc508c5b9b050317249e20049d32f60d1bb964e28e449a0080017449a0445081704c78077142316e6c140c536d924f1274cbd8346ee596124e60c24e2e4904869e83a2e3526800bd65d0088a1, 0x7360a0629b6c9278812bb500c2acb89d18003844f0fa004000010ab2e3694088a102e098f00ee28462dcd82818a6db249e24e997b068dd0625c8f41d15e0435209d10009d1c265e71b4ecf43b048398d2231e3c946ca5929, 0x1420940315bc92849fe9e8000045cdbb500c05cd6223ac04d8db09e818f48b91d1001001f617236c0000b8261dc7801418b4e9978a1011142e6c6ee0d18a6db249e23ea774e28e4004008000020222840b8263c03b8a118b, 0x52eec23bd3b1c2a5c00174022019f8bfa2e344d4a5eb45a73126a970009d1c265e00d98d2231e28746ca592952800034069bde935f485b50a00051a4d49a0003950049a000eb9870d21a40000202e098771e00509d32f011, 0x55090598b7978caa000384cbc01b31aa76e45c584c29550001c265ecc6dcb16309b4a9818f268a36a9c001744e8e10088a100ca15f8bfa2e2a5d4448e3986faf5e635e09113405ba11201d829e000018ba011142a15f8971, 0x7d85c54f0003d0098ee8023163b93a1e00222841280602ea78e2aa818767c00916bd6c25f320649afa42d916000e9903206000019581167f4934e6116001a0c1abe95600001383506a001c183506a00008b9a00d1dd77bb0, 0xc14ad0000b00a8150001563ae25c4b80008034e5aa9e000100f41e8000606121e8000338cf99f000098ee8023163b93a011142095cd9e822ca7af5af65309348b0001c871544384cbc01b318f715cdca3bc8e612ec0c4260, 0x18010261dc9d32f116c6005cf0028c97185e31dd31650808b9b76b7ad582b48dc90516b31bdf7b9df55d5de6be0c0e11862788fb8d23e002f5bb0142e6d7b298bdf7bad25b277c6bd9a4111b667ee5b393d0a784b854, 0x78c774c594202228412b9a8dcae56694545e8191856a0025c5988c35280b154001000e9917a2f000338a2945000e98a2945001692d9334bd0c49b4e0759a0013a65e70998db93090220195822d398fa4b0bf12e29814a2b9, 0x2840445082500c74400a8d08cfe0008001641182300000405c130ee3c00a13a384cbc0445082500c45b25bf878c47f31b1e0023dc8ebff7381f4a580100047c130ee4e9979c26636e4c240300222d8c00b9e005192e30bb0, 0x40041988bb49581031163c51dd4684623e311fc9ac8c41a741892bd616cb0a604605c40080051a118ca11f0000441318b02e7807714200222eb01360040a13a65e142094ade30c92849f59160000080b8261dc7801418b, 0x11823dc83ba000240aa5e674400017ac2dcab218b000045cd80100428412b9a00c05f2f428ac26ad592640902a9123fd04c0cc8b00001a44a4082600030861a74b3f0a0010000222840301704c3b8f0274285978c5828, 0xc05c8b0c618ae46e40ddc1a1205524524a781bf1ab564d14d6271859a6c8b00002e458771e03a29d01465e23e45800001022e680b8ee3c09d2141ab174890e8800022e6c008021420948b044316df8e89dd7e8bccf2916, 0x3a284862b91b53834240aa48a4580001722c744a10ee022e6c00802142094235a90902a89c212000a34233f408c0008b5e3022e6c008021420940b9e06fd584d5848154d16d30c551afd0e8800022e6c0080247428412bb5, 0xa6ca50002641ba45808b9b0020085082500c2eab7c00850c891583308948c81171d36e22ee9b44240000b82872245808b9b0020085082500d78ed4da04c8cc6afb458008af4dae29dcec0e88000028e8088a104ae6dda916, 0x4f8001c88ddc1a7440b8281dc45808b9b0020085082573401932331abe849a2a247eaac9158331170a171523089676f5dba2e24098f294711776f81a824c8c10900071e27493126000e94d41a8000dbc2c0720b8ad550311, 0x540001c8e0d1ba45808b9b0020091d0a104ae6803017540494f037e356ac8e5439457a6e77125000e47068dd022e6c0080247428412bb500c05c142451dc745095618516753e3f58726b1500004560cc45a7c4f80005927c, 0xb418474e2b37d2ad400391c1a49550001022e6c010170503b954428b3a3745082500d576001d14249f0e8800022e6803017356ac85d2245500008b0117360040139a00c05d5e9e06fd584d5ab2b3fa15135a4ac07d5855a0, 0xc369f1326853c4494000117360040101772383492aa00503b8030a104aad5faaa88516748b55f21c436e426442478936611d38acdf4a12000745c8e0d24aa80008117360080b8281dcaa21459d22ce6912172abe89c871f5, 0xc375beaec00457a6d134ee8d2ec1079db42400000c284e83b9bf59d02e045cd925216f1453116004284128063eafd4459e2b4899188da53a20008b011736004010a104a0180bb91c1a495500281dcaa21459d3a2ad5faa12, 0x216df800c28b3a9d0e8e11b4978de28dd14c4591d0a104aed5cd22bd373b9d85234c856f24da548b965bcd5370a5d0b2cad54000008b9b24a42dbf0018516753a1d1c23692f181778a008508251dc110810dd14c459cd006, 0xcdfa14274b3a3b8221d12d378f08da4b64c4d8d60a42557eb8aa07eb000db16543a7a99a980c0ae7598b79643695542a2cb2bedcaa4daa69a07224e3a20011caa25440011cce4550001d321d43a0000ba12abe045cd925, 0x1ba746b0a644248acf15e3d373ba91bb024a0009281173605c85bc53a2dc8ff1033575ceb08a60020091d0a104aed5cd0067fe1ff2e439bf6729ed3f548a7810900002e045cd925216f146e8a622c0040123a142095dab9a, 0x6e4990ff0c742578ebde1b1dc2e89eabdc8366ac1b413a200115833116789935fb2a88dd0900002228515817357584929167360040139a00cec0e52b21dc9d2bde5e116992994612ec74400116022285cd81724a29885bc5, 0xabecc492bfdd0b674e8a643d4459d81ac5c49b109000720f60e880024a045cd8010048e85082500c05eb0d733a2ff43fe857fef15b91fe1623bf20dfbbf9620da15881a1fc000173575ceb0916022e6c00802142094e8820, 0x89674e8916474ed479264d0acc4b121243464e46abc49ca81caa232bf7f4280952388480043c578a864e2a00001fdbf0018516753a116c229b34e2b37d293800017022e69cd801004284128060fedfa004284e83b9faa24, 0x1dc4948b39b00428412b9a00d001fa9ea2e4892afa12b4a688266594f2c44add247d34c472174432ec2313c091e73509000140734e6800022018508250fedf9cd8010050a13a0ee7ea6d8c00177350011255f2e47a892bfd, 0x4f2c453e2a07d3692d915bc9222d89b1a10c689fa138bc7828cfb7954357d9c27c00010150aa100060610aa100075c4308600085e18bf45400010907f6fc0061459d4e804450da94f89f0000170221fdbf001851674e8a74, 0xbb5a6d2746728683ad069c566fa5270001e6839070000fedf800c28b3a9d0088a142405ce8a7c4c8458f1611b4978f4da2b7345951323b49c9380021202e0443fb7e0030a2ce9d14e83b8929167360085082573401ad2e59, 0xd0a495cd8010041fe142741dcfd09dbeb30005d9955f540dface9d14c884915916474ed6f1da0c37a6d711e376078c000ce2764ec000010ff0a008b9b00428412a741dc1100bb7eb3a7453e31e4c88489291600c78af1e11, 0x28e80111624a1fdbf4284e9674771d108884915a7c4c89399968554157dfa138276facc01e306622d715ebb74a52f812690055c2da307e05c43404ea469824762c394af26c39541e004000b009c138000111420953e24e, 0x456242518c61556aed53452700000307f205138b191659204450b9b00205c8590ead105892aafc57a1ddd572760526db45f4004e0000483ba494001023271388b000022e6c0bb9178a42c3f800022285cdbb57340180b825, 0x205cab90b21d57eb441624a31957dc8c57a1c555721dec989a39c39489207da67b855c000065920445080102f582d2687622fb2d2a2b12128c630aab576a9a29570000196487f0222840081722c4e2b05a4d0ec45f65a5, 0x5924e0ff15749c9f320b840f89d2b06870964f49c0003fd98f20deb6921f2d227c0000180b9feb1078dc2663bd6849a487cb48938005fbbf86d109000022e6c0080602f139701de3c60009c1fe00cb243fe0d022285cdb9a, 0x2b0ba99355e970d1508da6738f6d3e0001a63fea5a4e0001ff06811736e680080602e4e07089e2dc31862dc815455c8755fad09eab92ea64ce20a4997739250e5138000338cb9970000040bdabb54d156e8902ae00008806, 0x1ba004089383004392739b21631ae40aa4c828492d5fc1ae68031d9ae45617532671ae220f94932f579ce34539569a07bdc5280000b87f1ba0040898021c939cd90b18d72055264ad157f06bb500c2793d39d3b35c8fc41f, 0x449c1800ff8346e8a1736ed40080602e42c8755fad0938928c6b909905527c5284d880ab57eaae5a2e1babc0ce0fc5e73a8e93e000b4d57419c1f5bd57b4dab9000285dab9a44872aaea7185907f4dd5e56a0000b87f, 0x38c7180000102eae5a2add1822413e0000020440b87f1ba4e0c027cac169060a9456b6a95cdab18c43527138000045cd80602ed156e9ab6228c17b127be0f0066ab9000274939270000040bb311549395a800ac369588a94, 0x83ebd98522db3ef9988b0400000403017ae777588ac06468c2e92fb24045dc430000034c7fd505f60000bd711e4c8eeeadf0000449b264736e680080602e93a8fa3a2b13a93a1c64f440633844448c7ab8ddd646b38000a0, 0x78a045cdb9a00201aafa4e44847eb424f4f412d5924f0016aab05a452805de2938022e6dcd00626c3055cde3b56b398255f44847eb424f4f4ac95c800182ae54a264022e6dcd00602eb7d1230063cc96c43842b198dc6deb, 0x270045cd001bc693d6fa2459cc1183573bbac4560323ba4b80d41570000040ba8263cc95702fb298c180029400205d8028263cc95702fb298c100001778a04450b9a00201a8f9e24741bcb73b038d88167000bc76aab0017, 0x45678819a4f26c3046bc538eebd8939584e840423044b74c79801570009f2f1a94022e6dcd00100c05e260904f43111245323e516b43e660cc46b9a4f0016a80081757255da2add12055c002b92af6a80bbc5ac16914a264, 0x201ad527cbc655c70980cacb25f644c6228acf1033ba42423ba2485093c8fb0a0976e2f584435e64d1844e23a55c0005849e93c0067063a9f6ce24f001582d25aa4f96aef181778aa5132138022285cd8062aea21333ef, 0xbe0c46b9ab27b4d41125db2ae0000bd60b48a50abb31abe2a9e2a6427004450b9b76a004034165104e9d6ab5b563872b2f268ab25f6311457a6cf1532aa773dd80bc172a2e312424fa0000bbc5ac16914a26427004450b9a, 0x449b0173a260050b9b00ca5060e856642a95aa880d635e29a2b24ea393eaa00ee1dc001d70ee1dc000404fa9f4001818409f400138022e6dcd00602f582d22942aecc45555f4fa6009b0c156aa206bc535ec49c148cd, 0x34e69c00021312624000115104edd6ab54ab585fa68760000008b9b0023915cace51056d5ad1fa49586d2a7959c00008b9b57255c9c0a100c68b42bef4572b4d7def2c22b8b20b6760b38000bc19a9c2f82b900046938270, 0x4e0ab877ba005c089d1300e6c0080659cc104f27a4e856048a888a66bcc45ef59c0009c1570ef7400893602e744c00a100cc00d14534c9a14d79897df7bee88baade8acc4161d37a1d911a7900111c43b06f4c1000021, 0x44c01572702840080659c766b957ccbc560fc41fafac10d168556ac99f7af7456f734dd4c2ef76876bb097546ca02ce000a20ad93b970c100001130055c9c39b00c05ce893659c2a8f2d61098688adb009709e927ace, 0x6089e927877000b38089802ae4e050b9b73400403017345a15990aa56afbddcd5f456991a2e1b4480ccca52a2ec8e8ac62b3b24d83ba7a0897471631ebba6a17dcec222741ce077000018682db7112b4d41a80002c16dadb, 0x8500b93a3000969e9fa3700010a11d0010235cacebdb63ec34ff5da690d42f730000055c9c0117340180be5e3a2081dcd64ae4c91e4571394b3800157270045cd817300b383ba8875aad6b0dac68b57eb8b24ae47449b300, 0x17b012024000c1c3918172edb89937f73edd85f3c31b24c5b8b98b3b2a89ab7d00056c089572764e0030178badeab919763f138ff12b76f62d0037a001696b081102e12d4a6874e85e184942bdcc35bd0002ae4e008b9b, 0x7cf4cc336e264dfc98b6d6ca3d5bb0be786365e82b17aab99bee5e79d4bdb8b9e26b2a9c320b512c99c0dd607e0916398370e0003939760e604798586dedb89937f262dc5b6b9f73cc7105d61702a581f824a5860d69b86, 0x610619e739f07cf4db70f5264dfdbb0be786365e82b17aab9a978966ca4c5b6ba4304dc4a8d60ad473d4b08ca58d1d69c235aa60c781bda7c0fc6d3a18f617c6556bae0c80e780004e61c2e3073aee5cc08721e6dbc2c39f, 0x60ee5cc385c6de1c879a4c0b0808c0dd72d2db87a9326fee7dbb0be786365e82b17aa4c5b8b6dbb57f54b3645cb4b2ecad368e60ebe1bd26a0fe55381416b94000f629ec1c2e0273ae559b78721e66052605840461dc0397, 0x7aab9a97ae7262db5b2b7d5cb575d131fb916a1982e5000c1cc0b9730e161b78720b87f8b4b6e1ea4c9bfb9f6ec2f9e18d97a0ac5ea9316e2db6ebae55ccd95bed2fbb39798f3a226ae1a552e50015f2aeb477b4739d1000, 0xc1cc39d704e605cb8720b8161b796973e0f9e9bce30cdb87a9326fedd85f3c31b2f4158bd5262db5733656fb4bdc39cf5cb86eeca2852cb56961cf000c1db798172e61c2c05c0e4db87a9326fee7dbb0be786365e82b1, 0xa5b4b10588c3e6e061c4232bcb94003070b0dbc3905c3ae558799814e609d8438030ee5cb4a966dc3d49937f73edd85f3c31b2f4158bd5262dc5b683eb1b5bc4b366c36b56ecd2da58230f9c231e04fd1fcc01b43a23e93f, 0xe4170eb9561e66054b36e264dfc98b716dae7c1f39eae282dc083f04860d69d2da58230f9c23870578af00060ee5cc38586de1c82e1d72ac3ccc096952cdb87a9326fee7dbb0be786365e82b17aa4c5b883ec36b56ecd71, 0x3380007b14f30ee5d839d72ac171b78721e69302c202302db89937f262dc5b69352d2a587ab9f6ec2f9e18d97a0ac5eaba412cd9972dd72bcd1eb052d64cc7d69dc8b4c60cce3305906f65203f416e04af00072ec1c2c36f, 0x73edd85f3c31b2f41589316dae90c103ebae33e438e07c91292e2c8b905bd5f0ca9ec3280007272e6047b14f61061dc036e6ec4c9bf8be748e7c1f39eb915795f05f9133a8b796f000c1d8433088944831ac8000d19a3ddb, 0x1ea4c9bfb7617cf0c6cbd0562f5498b6d748dc4a8a9627e4d4af572a5f7ecce08c0a4b90c19bd07ee29c0bb474282c79571abe3296aca71e0696a685fb1d5799185f0003d8a7b080e4605cb9870b0e01839696dc3d49937f, 0x11800183b970b8dbc390f3498161011816dc4c9bfb9f6ec2f9e18d9262dc5b6d2fbf76357213530729cdea0b07ee044600029ec1cc382772e9cc2e1d72ac1c879a4c0b08087b1816dee01841cf2d2701cf83e7a6f38c336e, 0x2ac604799d76109cc1398772e3d9c005fbc673cb49c073e0f9e9bce30cdb87a9326fedd85f3c31b2f4158bd57484c5b6b9ec36b50d288c12cd9aecd718472d1141f354b58033a3f1b45ae450bd7c9138678e87153005fbe3, 0x1b4001cbb073ae604798720b15bdb71326fe4c5b8b6d73e0f9cf2a563882f2f561702c781f824bf660c650ca00075db3571194a958e56faba738650003ae54eb0d7bae6c99b357154b97944ac7bac3280030729e1603905c, 0x61b4befddcdb42b91a4183bdc6f41fb8a702e846792443087a538db1b521c103e40f00007b14f61061c3905c6dee5cc0b070b0809c036e264dfc98b711eae7dbb0be786365e82b17aa7fdb6ba4304e786d8f028351dc92f5, 0x3066f41fb8a74233e43c0917a36de648a0a4000a79873ae09d839560b8dbc390f3498161010f6302e5db71326fe4c5b8b6dade4d6ebde32d2e7c1f3d379c6187ab7617cf0c6cbd0562e90a88081943cab8d5fac3695b3078, 0x302161c018772edb87a9326fee7dbb0be786365e82b1262db5d21821b63c243d471d03280014f72e61c2e0721e6605260584043d983a7304edbcab36e1ea4c9bfb9f6ec2f9e18d97a0ac498b6d748dc4a883ea5f7ec292e4, 0x4860dd8b7453220a438671d151c1200072e61d398271ec3ccc0a4c404e002c0726df75cb4b6e1ea4c9bfb9f6ec2f9e18d97a0ac49883e73d22a528bd90e33dc51bd17e60d7200a0453dd5f2c1b522f4000f629ec2183872, 0x17ce91b8951786e78e785fbc6232ebd6f26a1e08d85212c8a0650bd0482fdd0b8a7984a1f90240003d8a7b0860e1c8c08580b83cceb98772f596b036e264dfc8d8f573edd85f3c31b2f41589316dae90c13712a20f9cf03f, 0x6e0de87089e60809025a944e8c26f730d284968d648a0480000081102f5c9ed99763f5baed0a7cb8d9812023048000200240480003914f60e09cc08f34e675dc00f66de559cb969380e7c1f3d379c619b71326fe4c5b6b76, 0x1de7f81f8005100915a8e127001902bb002255c9d95b8ba1dd6481766557c553ad4aa28425e87ad05e1f65e3add86d15e9b63f3baed86207cc89ef03f000084ca83e00055dd6a550224ec3b93873600403017ac3696e43c8, 0xc565dc1f8002ae4e00080602e1dd67024344cc85541604800008957276a203b938142e680080602e56c1233256b57c70ac907e8e8173ec457229d81ca8c209000288048ad470957270045cd80640aec01fd7264c65dc421a, 0xa44d93d1018bd0c11d158ae15782231e2c417d601a851d74433800022e680080602ebee761113a0e702f800002044ec9772b014800011142018abe85270fbd15817664ee53255f736e6800c4c55e27a453b0395184bb101, 0x270fbd15817664ee53255f048e6dcd00147456275b784e9a6c9b27a20378c224305400cd8f570abc098b12240beb00d428eba217c0001107e600508062afa149c3ef45605d993b94c957c1239b734ec0e50268c2d150b976, 0x13d3ac3c69b44978c1303307e0002f8670220fcc00a100c55f429387de8ac0bb32772e6c00ceb6f1a6ef19940665d902a7a0f00000898002ecc9dca64abe01a3b9f20667e30d9bab4c85c3b8000ce0441f980142018abe85, 0x66557ddca640220fc9d87814209342867456a2000c8a6f06009b4b810400008b9a00cec0e54610f000008b9a00cfe02fa240ce00006a500be0000b957664ee53255fd0a0909c011142e6dcd00100cfbd1583f30019c2f877, 0x7e4ec33a2b0f01dd1d48a6f05609b274c569e9fa03f0004e00b95766557ddca640220fc9d87814209342867456a21cd80610427a3baef0ef17419ac9bc786f4dda161a231418abb9f2f52107700003d0208c0004e00b957, 0x2de09b294d0ec121424f4f4111fa19324a86a7b3485797b839b0d0e60001f806270044ab9a2276f1ab0b9b73405dd81ca35814ad4d7a26da1d5027a0ee002aeda161a19c000242ae4e0088a17360040be85664ee6afa64, 0x22e681f80627055cd113b78c092b0da50ce892afd716495c800873474240c00770404d9820730000fc0313802255cd113b78ce68008170e7228481ca0e60003b8200e61cc0001130055c9c00607e6889dda5ac2285cdbb5, 0x39459404082000384100111420191d060872ff706877000045cd0242e4020e5020bc236cb8b9b00d586d2da9a2642c1f82e60093dfea7a0e60029de2f1c20fc0001100c4e0ab82407f586d29a2276f18338733d409000017, 0xa54b7408b9b7340180bc807fa2597b0bc1c227abd578ab8fa4b74393947e10bcc317a00000a3a872ec0412881bb2244b1584e829c0001173601a403fd1f02580043976178c08b9a00201a91cea5ba384c02de7d902c9d1db, 0x800b845f16501072a89b3182ceb45fa52887a0c3404db496c085b3819433c6cc914ae208005a9b4ccc6e00d90002c1660cf000e94cf0ca0002c82684d000045cd8014e95717810bd0c80d790bf00117a3208c17c002f1801, 0x45a732f7c430d0208000e400c29dfd5efd062f400011142018720687f429c00011736004030172d229c413b01b70e60789e510fb28f98010400053de3022285cdb9a0020180bd2a5ba2f46ed1fa842096f0e1300390ba3ec, 0x104f672b2950eb5ca21aea64c90a3d5daa84501a4af0a377bc5ed82682a99718be040000698409582f8003086022f4000208722092903588620800082022285cd80100c05e1c89e7fa3768fcee4b47bdfad244009d1780bd, 0x55e12d4ad7d17e002f15e168a1cc000242e20440ba88276081c2b3277357ced8dbbc5785a2820000a20088a1456090b8b9b734004030172e496af0808bc636ce50202b6b79d6a550e6cc8552b51c26003be2f8ee42eb45a0, 0xc595326c0ed3e88440eddb0f62a739df55f0cfe85d833a0260003a60f61ec003971e675c3d87b000e0c4c2091fc1ec6c87b0008d096bf71b2000008117373ac5c1807d63280002402f57c398db2e204450806a76384c045e, 0x4e328650004ec332930ca0000cc088a1456e4715a3a736e68030173c548d440dd3e2328d646143357c4c69ca632005e098000e44088a14560ce918dd51078845e2b474005cdb9a00c05ce5461433058c01583b212d3d044, 0x7223186ee0db916e6a10481545d122db85bc065acb0b8315786d00013022c198111428adc8a3a002e6dcd00602fa706548018c376e40cc1551916f3db448c2aafda421c364000b945a590660001c83286500016432865000, 0x6622c4c0d9bd6380782082c3696f80aab70065acdba665582d25aa0969ea0c044b56c794dddd580c8e93d37ae23985ea248d30087a898000e99150f50019c13a8f0000045da8061b52007252619b6e6f83ae4e16e070000, 0x969e9faa5a35888d124eb4c174179128000045cd8066b23fadd04b4f4cc9faa5a4474c892000722045cd8060902aadc0fe0969e9fabfd3598361c91b00167aceb0b1fc00013a7b1b2001c8e2b47404450b9b7340180ba2b, 0xb75058931809009386e9280016e1c8801022e6803017154cc6afdba24d201708dd448939e798027505894000bd6261c8e2b4740040880602e3c10405bb4b7c08d924b70cc6af9283b2f6e0b3cf27449000001022e6dcd006, 0x492d70d9130e4715a3a022ed5cd006250065acdba2643806d25a900f3c721e538d5094413509046e05958250000088a176b586d29dd61a9149a800a634cc989320002c965931000e440081100c05edc128b90eb9983ad, 0x474004088a17360180b9242516e6f80dab70cc1d73ad82c600ac1d949c9e86ea667fa368005aebd604450b9b76ae68032706b44cadd0e01b411e403fd26a3913d0f738d508eca88816368000b226a4d4000f33d2325fc135, 0x164348690001644e09c0001e67dc9c000be16e400817b75059ad3adb704c8003902504a00066f8564a00039a446892f0924000e12146636e43dc0062b47400408b9b00c600ac1d99d612d3d25a7ea380005ae1b2261c8e2b, 0xb90eb823db8b74d6423800022285cdb9a00c31823bfd8722e0e313508e000088a1736e68035b9be04c5d70c608f6e1fec396b42e2dd13538c4c4005f0b736b800811736e689933021b6e13853327034898c639ec71898800, 0x9767ad7201adae4400b9a00c4c42393863c50c7f5b86636ea0b2883264e9274ce3b88a69213f3d811c00021080df49f800ada62c08b9b00d696e41386616e07f30d0969e8db12827000000817b75059acbadb704e00011b, 0x2e6dda80602ef3cf2ade8c86a8e63f51c29e91e5a21fc1a13f0da000261c8e2b47400408817bd76b86c8da760380ac8db1ef5b6bb18b2484a025d9e08e9e42dda5be09808db1e3b8910b751b57811c0001102f5d892128, 0x772019320242e357c398db79e5d808a17d0ae6f0d8bf1ba25a3ba7aae4c997ba113c82fc00047c57a704b09600005eafe1b0480c4398db7725c40081117e11f15e9c55e600ac24e1b42fc000111424944b0dda84393068c6, 0x22ed4008061c26003be2f82c9c45511b0000900bb32abe1cc6dbb94c9a14b8801022019e797617e46c542de154ad60b18017e00008b9b0020180b85f155058c00dac56561fe9d94f446c000db2e264a0a9f81b40000bb32, 0x5d993b94c8092af8731b64c55a8ddd0a045cd8062715caedbdad0eff44f13f8724e0002b502ecc9dc971022e6c0309b3fc0415731f0c468193a596448486593f000c998fdda27000008b9b00d6981310b2620000bbb9, 0x45cd8063c93032e2487f67f87791b00178af0add17e000100111428ac121717340040be85664ee6afa640e636c5f9724b47288d931154ad60b0dd2715a09fd723b2c997b958a7b46ca0020000045cd8062029e9fe93f, 0x6917b8a8800b4b5840ba9427f740a130d282000105610482fc6d8111428acb8b9b00ce46d4a5a1515cb4391b2ec9e825bf5270000031db78c3748d8000220188da113b62a1e30a80000188d8e8c84fec8d80072e61c740e8, 0x2e25c86ddaa010728a0d134c8cc5276565e50e6a12514857aca880080b10f06941000045cd8066e4f695713800004450a2b048e6c03020ac36949c10b42f0c5e31352e419ca0d72466c7eeb951040000ff5da7b569586b50, 0x182504005a4ac197803405c1a004088173ea545f88c128386cf5090282002d201100c545f8945ac0304ba65e80b834fa8dd7356a8041ca4185060786f2749465edeb48450400011cbc01a02e0d3ea5a6d25601bae6800817, 0xad65040001173600403017a3e244b3a0c13cec23d15100005cd5c28abe436bd65ec1a37400811b5289d98da63d4240c018871aae8c4d6bbdd844a280000d01408b9b7340040bd60b48504630c5b902aad51723d4891f8890, 0x2ca5caf08db4b47d6996302a600000806863a16b0da5b530a186a5a1b868ca280072e1c82e0dc1b8001e8d2da403706e000cbc01a028dd022285cdb9a02e50511a262cb57eb89ab7e243482c2828a314a88e1300fb14ae56, 0xcbc018721747e2044b2972bc236ddb171142e6dcd00102e494a2d60b496a9852f22a778c0455caf75b8e56490fb0a343b116934eed2a881bacc64047782ca704f136a7b0f31612902190593d83442d066442ec200eca2800, 0x4c8018120bf1b65c4043cf02228515b9b0036a855331275058c00da26c93dfaa7a28a0000b82078b582d22944c80905f8db02228515971736e68031724b56a8041ca27184588a74b9ebdb4194128a9812154290037404000]
private def sub_c_0_7 : List Nat := [0x4e8e1331deb5eda0dfd008000019590f11c2558002391e23c400008041692b002417e36c088a14565c40368762251418dd22a693cab2063251787094500100853956000045cd8064f412dfa953000082b068702ef16d2294, 0x900b9ab0e636cb8956ae758404011736018e884b6e49913a1fe79ee10bb663b494caf5a06504a8d7b5378c8f98a29450001614e94500178af083104000012171022285cd80602e8ac103c5ac1690041456e455825a06, 0x828e4af15e000e5d0118779257800157ac0514040242e204450b9a00205cbb8522360b89da1982cabc92852001580a28080485c40081100c05f42b3277357d320731b65dc293cf05c4ed57957001586b9945ac15c993145, 0x1316806569c1991908d80028a14b43817022744120201b6020b8b9b00d6954a11b2ec85d3d04b2a76a62f0988509e4221645029c2e85ee062d22e8ddd286b6d08d37236000120201b65c408806ac055c293912bc85c29000, 0x636ac631451b91dc2900001046c120201b605c088523a36914a264a642aad5031b5631af18062e2f3d468a124a5152789628a0004b09812c000a2852d0e05c089d10480806d8082e2e6c0311b4c8f3cbb2174f412ca9c5e, 0x4036c04171002044030171b85dcd19d1236992b0da5528c36e811b00005c088010480806d8082ee744b88dc0a45c9cd806a551dc628dd18cb7ae40aa236000120201b6020b88010220180b8523a246ed22944c94c8555aa, 0x28a55caf55f3953acc016bd0a5bc302af510020005235bc2a8b7800b554c85516b000cc998daa2bc001320de77255c0011b4740902917204036c04001023586d2a7928aa52b03db6016a4a2800ba05913814500009029172, 0x4604b94c145000045cd00844c88c0bd5f664cc5365a6b43574d5867af459412157736018130dd18a1496f0af4619e0c4be22360005940315e000590af0a40032f564048000088a17340040b8242e2020100db0a45c88da3a, 0x24a17f069054e2e21ce3b04628cb209782c66080000d22521cbc00002e55c04011142e6800a2344c596af9abaf4cc998867abb686d326c236ec0a29891205e11591b00004450b9b00c05df10af24a3142f978000045cd806, 0xb7abd916be630c000088a10020181305f760494c19868181bc176860de00008b9b0020180ba3a13da19f668730c00008b9b00c05d64bc713c60c0011b02e090ab811142ed5cd00100d57eb89ab1e424198a2b7c5a1c17686, 0x5c120117360040360d21a622b9ac91c2278b730632a0000b824c1b686ae91b2ae045cd80100c19cc33ec1c2278b70c5310c2eb3d6b2a66200001173601adcdbd5ec8b5f3188000045cd80100da1c1756bd0cc2c62db9, 0x22284035a10068ac45e780deec0c1a830ce2aee7c0239800c000265bc3743780002e090ab8117360040306fc1a654c42c91c2278b70c518c00c0180002e090ab86f1bb836d091b022e6c030673102ac631c53de066f8188, 0x2e55c0080630400c5533182ca215a8e1592655f668705da180180000ccc40b801155059442b51c2b241215701004450a2bcf148dd848a9dc8eb06a91d0c8013a188622c25019950002ad33c0237c6200011b02e090ab808, 0x1237ac6e94504cec0d4000022e6c03017ae66adb957e18eabacd36568360cd280002200cc011b02e090ab806154cc55a938abea206e982d0e54ccaa741ae1290199e0000440368726cfd4ca800002044ece862b06080011b, 0x4855c088a100c67aaec1f34a618cad6b3043189285f30c0000199eabb07ed091b02e55c088a1736018339a824a17c628c6ad759cc315330c000cf067022e6c0b89e007576d098930046c12157002018c16872a69d12784a, 0x760c790d1a68a6190001d730ec203186300019031dbd0c6000890fba8c6f4000ce31e63c00011b9f009168b97d280e5696117200004186cf022c0181704855c035a10de19cc4bb0b9e514d40001fe34ea699e00000c8d817, 0x2855bc5533156a2bd91182510376ed136c229763393d17283c919430c8000088a130c8ac0198000205c0467833c22c8d8242ae018fc1a8154cc55a98251037743a5d172c4586db2406218c7b39410c2550be937a110318cd, 0xf1480bb1584f47643200023605c1215701004450b9b0020180198030c8af3c06413d3add83cf0df480f29583049d13d00300000c8d8060c82e9591f80c8000088a130c8ac0198000205c0467833c22c8d8242ae0183255d, 0x56b576d09f883e624436780be69485867ad08c13d0f83b37ac2504a000ad401b3223605c12157022e68034d40de3c50bbb00ce4b8a28ab8056e8e6886000045cd81713c6019955f04855c040a10020186e86b4579e275bb0, 0xb40219d8205195a7240086000045da8019d6a2d2908600012801e8523605c1215701001aaeda13f0625590670c822c98dcf7605143200000cac808bb50befd70682e4e3179d8064000044c0003665a140b824010e6c03064, 0x6cc80081102e85c9dda682c2a83200002e00d9955f236090ab80802228400806300128322b51ba1ad1588bcf02183c4679d67e10014209400004017048018018113001915a86bcf022c50a2b5103752e84a2aee6cbb217, 0x6122eaf5dee124bd916bf91720018688c15737c5d00009460c01e8523604450b9b0020180bbf84573ac4f44c8cea20c42b50ce2e40004a006cc80b824022e6c00806216376d30aa56b0587087c22c7fb20a123c62180004a, 0x10045da80617222c358bac1a9c607ab51c21f08b1fec82848f18b9000044033f87de4ec5d000007a148d80800c190433f81739e05c8000c8128c1803d0a46c088a1736004030177f02e5158e191513233a883108013a142, 0x22e6c0310b10d5a078aaf2023298f102710e70b19482f012800017664045cd90bad157c120060f89e86531e20464dc40f10000200880602e7f8d7584c82d0ac18ca0000183e1163fd905091e30f800025003d0a46c0b824, 0x23605c12157022285cdb9a002018b48db79e1bc9d379155058c02b51b45613a1d9c564d93d1530888ad8f62c28776aa60ed0880008d8172ae02001e8566557c5c84a1741e0458640060005cbb009405c01b32abfa148d824, 0x17200008b9b00c7bc435241c8f99fd30dd06ac2f734848946d5e439a27a1443000002045cd00602ea206e88682d2258f1c678c218000015118b244d1b578218001012a61900000808822c088a100c4945505f09400001971, 0xc800cb881704855c088a176a004032882764e83785f76049616686c9611e1408600011f4e0987238ad1d011142e6c03017760380ac8dbadb5d8c59242506a825d9d10c4961ce0d7fafe07c1e57cc2e58684700003489483, 0x1534a87892410c000592cf24800051d041e200006aad1c00008d80602e0918f0032e250db955f0940202208b2ae045cd0010c821a0b18230076508a4e2b161316098684ec2c1d1b3a0218004b982a7e04c0002360202208b, 0x406bd89880002f57c0404411646c08b9b00c218ff2ae1946b8325fc4e85d9c2663482ff8430000940202208b0065c48d81704855c088a17340040337263c50c43274ad10a10758bb017f5b22313a04459e8e09a41468dbb0, 0x2360202208b02e09043194d0a4c6af9570f012801971022e68008064e8e107be63d0cdc98f1432f29128d9d025362cc180000cc24a9c6e022a9d3017939881966979000e3cbc979000390572602a60000bd5f022e6ef5a41, 0x1b6ec2d0d5d6641280404411646c08a74ada2bdb91280ce230a9be63060002500808822c0197123605c1215702228400806abe2183c1948c3a14989830c82bc65182d0cc7a0b23a1ee64dd50475790368d87d9a57f443000, 0x2a6000030172ae0900197110ccc437bb0b435759904a0101104591b022e6c009837083df31e866e4c78a1e8761254df308c30c511fa8e113d47c4da88c5923a8d9cb1ee0008d00f3e06180000300c05cab8242e22199886f, 0x1c8a15db08600005c1204a1bb834019712ae045da8060df0b1d80540000202208b0065c48d81704855c088a1736e680304a10ccc998da10de36c7bdeb3deac1c49532888b6e5db233ecd19ca9e3d025c2a60a09400007a2e, 0xad01dc089809bf0d05385e264208430000220189884f10d37c722f07cd5d18684f000284c31c55e15d1ec88c25021800011142e6c030863de25e888ae76c13827df009e000088a100c391db06809f7c04b800022284031c5, 0x1420040ba2b1179e2f1e1b4780c4481800880000b8242ae020088a1736e680080623600cb884411612b068dd0a82a99893856a6020b13a79eec06d84fd0a42c3bd6810c25e21d110bc1a041132006000e61cdb7425c00017, 0x2e25db158978ef445d805e0003847204f18cff60285e0a8002af5a23b813c0000800605d9955fc3622f428242ae04450b9b7340040324e1c26020b13b32842c3e5682e2f3dd807710c25e21d110bc1a04113209400004011, 0x6e4e361405e0001285500800605d9955fc3622da2e85022285cdbb5734018708540bc42c6356812f57ad107752ac2dfaa45400150000fba2a1dc00006d0a00c0bb32abed140461b1161282a0e104855c08b9a174651fe91f, 0x194821b90b9612c36ce85e0001502500800605d9955fc3622f428242ae045cd05e1746508f9712ec25e88bb012d4ec2a0000a81285500800605d9955fc3622da28242ae045cdbb573442c6356812f57ad10640ee3f86530b, 0xbd6886305e0001285500800605d9955fc3622da2e8504855c088a1736e68030541c85d02f10b18c25ed10687e310e081717604ede78540003900400302eccaafe1b116d17428242ae04450806329014bb0680d2192e95ef, 0xc3622da2e8504855c08b9b00c42c63568abd688320ca63c40aeeb9c06c846c2342b06d91a6d8db62c2d9b5af06c0000408b022285cd8068692f43b08e06cbb5f307c06c001c78f90f80005500800605d9955fc3622da28a7, 0xbc002b356a0c8150005b87501dd2104a00000c0b8242ae02008bb500da159955fc36d144584a1541502f0361746508f9712ed008320ca6e4c78a1ddd423611a15836c963586db87501dd210360001785500800605d9955f, 0xabf5c4d58f212084186989738f9895911104ae720c1b0ec0004e9211040000b824010044035e30bd7483b30b63d5c0ff34a35d7ec3b000bba019fc4027cd748b89207dee21ce1370ec0000401100cc36b9b726987fafd9ae, 0x7f0a34250540ec618a994483178c2f5d261757ab834a104b7d91886b066b9a132cb176643209700000c040175bec8ec1b4267f7d4430000100440bd5fb636e99ca2db64208000067f000c0b824022e6dcd0010ecb7418b45, 0x738840e80f92e20c5e7da2bbaec05ed1b1f2000088a100c2ad5630db703e4000aa06c00c220172ae045cdbb512e3186284a0a83dd85da25ba0c5a2aba12e002b3d6b0c83dc000aa0222849283600605c12157010ed5cd006, 0xc36390550111424942201704801a0291f0d01a42a5d2b781788d8001c82a8088a124a00c2200602f57cd58f97f1015468680d2152de5bd61ab7c558311f20000b8f23575c6af8aa00611012157022e6dcd00618c31482854, 0x736018f79c545a29c90000022e680322f6b649df30f900000c220172ae00408add062d14481ab3046003251f49e3dc00036006110088a1736ed4928aa12e3e5a291b18c3147bda20a829c3430b4fd6e0e609700000c7cb45, 0x2e090ab8111420040355f49d6c47098009ea559b41638afd6e10cd09c4e9fd03340cea8198001c201890bb0066fb0b8831b444caaf1dc06600288cdf37c4c800011142018ed9717d88ac45d322420004b80308805cab811, 0xb643e41990dabe93ad898066d05ae13ad2880001b5b21f225c7b8172af68ae1920066cc6e11326ce4e0a25e73060cc0027304e918c180014691ca20000b81ca9a9380002c08d2e82640001b0971ef57ad15b21f378c01844, 0x6c25c7bd5eb4578c0184402e090ab811142e68008061f2d64935bc662ad47098009ea560b1c57d84e827171242fe9d81cda22484000080020440b90dabe9399c980b630587cbadb78d65ad5d23060004b83600600408817, 0x14e7309000012e0d80184402e55c088a1736018f79c550a391fd22d398934c580006c25c7bde30061100b957010045cd806288cd0c1da2242622f39ef240715268a7398510005e3010cd00bb396d35c47960a6c3774c4000, 0x350000590530a6001c18530a60000bd5f5be6940018b06c25c7bde3010cd0c4120bce3e490dbc6b2d6ae912000000408817662ad5d698082c4840003612e3dcc45e3010cd00184402e55c08b9b00d68890de73de480e2a4d, 0x664841b5b22883def180308805c121570026a2e905e4e15a8e28645e43914bcea4746a00000306c4804b8332437087b9a566d6c87c98b08805cab8111420180c9af38aa14723f1350674d4000042674ce800bcea78f4053, 0x6b36f44b800b789fb4189700147e7523a06c000018172ae045da83612e3dca218bbd6482d90331f2486e11a566d79cd41be41016cb08770d22acce9e80a60e89c03300009c1d03a000e0c1d03a000ea05c8e437c0004b920, 0x8805cabb9b00c62586945460ec15caf61f1061acdbd18cff63be2b156000088a100205cabb9a0060cd121723d4240c003624b57d98808446cc93657abc66adcdbb500c8e84f25271a25cc4b0d28a8c1d82b95ed1de0c0c6, 0xb7025f41bfa12e002de5b845a25c0000308805cab808022285cdbb5734004199723d489111890abe6aef1d7a300cc998a6c06c4944bb9d1576f13e2f6d06480a08330001008d0d374a0845859eb3a6449000002228492803, 0x3a160c2980051a00c18de3022020b29711542849284402e091cd80100d6bedc19d3de25d99176abe1919b0cab6370150b1e2863e59a053074844f08ab727a701d0000b81ca9c0ab0016e008b9bb7825d7b097000044035bc, 0x24a00c2200602e0906e808510fbcb2bf851a0c6f1971154e681d0532361502f076ba454d85882abd5c0d2b2369560c433426586baccd8b0c80e80000308805c12008022e68008066645daaf864194c78a1a113c3611c5b42, 0xc495f79712ca0c5fc5e30748e84f47776036c29b322ed57c320ca63d8b0a1d1b422784a00bb0740000301173605c4f1574751ddd80aa5de28492803088fe146de304846c4b85e0ed7493030b3995d6f5a510a6000088a1, 0x1000408806d0acc835d5f82c5c4b2831c36601fc1760c8328ecb1e286562eea11b08d097d32f67ac16c1853be9840888861daaa85d963156001c78b01aa218000ff1a75482980002e0906ea88006110ab808022285cd801, 0x26c52c0001705052d0714b0000449b1952ac514000015101913a1380222840bc893004d8ab4b9d0eec21ca66abd07c141412964a43ec3c2880026c42a0c25040023a2b12249c000d0cea91d0d50000e80b8241baa2001844, 0xb5f81d8a18bc1462c0018b3235cd89316635674c5800666cdd9dde1322001ae3606c77ecc5800b8570d9ab14abc5580001173605c018440660e800957156354b88082ca0c4a209e5101913a138048374032ef296cc633c16, 0x7285660839000e40c89910019be1b99100052c08b9b02e00c22033074004ab8ab1aa5c4041650625104f064bc60906ea88142e680341666262d333f87fa84343d8b6e46b876a125c052c005e3006022d155e2acc2d9a188, 0x76051400011736004030178992244f1440000040b9570660e8558d504837544003088020088a1736e68031712ca0c6f18644e84e0a209e8ee36ca2c16296cc57798b4ccfe1fee87ae6dc863d9764a042ea19152560d7c0a4, 0xc0cd440dd0742ac6a8397de51112223abf78d98a7cb7818dac81935f060198000220040b9570660e8558d55100906e8392884d850806006111f7a660c89d09c1455bb68aaf14b8a61f0caab2288001d298a29600246d2a, 0xc05c12033c1a00c223efd0a974ab808022285cd0015bad1651d5f356600c133138c8f13e5bcb640e4558631ef47d11a1d49e9b27169c30cfa4a20006b2064d7c18156000c3afc0720000184402e090ab808022285cd001, 0x30c00004011bc688f428170480cf0680308855c50b9b00d74ad12662425144918637c822f5a2d5ecfe89080012402008a2302e09019e0d006110ab8060bc9c02a524c9682230deb5688b6371860017bede2084e0fa4a2800, 0x8cf5a89b0b9000628c8deb0b65849712e000045cd80645abd9f3191000045cd806124822f5a2d5ecfe8c5000010044a25e34463e4030170480cf06a5d006111f79212aee6dcd01935f14c14af638d7ae308ae7604ba08892, 0x1fa0003e14b8aa1f00000602e09019e0d4ba00c223ef28848404011bc688f429570026185cb3182c6089b0d732aac85c800010046f1a2300c05c12033c1a00c223efd0a974ab8a112f92e30bb025cea05ca664941f0c5c4c, 0x28978d119211736c8c43340f8cc4e35bc8c2d640c9af76179df4a4206b0443e00028978c0400602e09019e0d006111f7e851736c99a1884ba48408a232ae28400c16b80600c1136c96938c7c678c29283e0fd0f8001cb8fd, 0x8220d4000170480cf0680308855c08b9a002019fc1c6c9693ab40e115eff4c30000061100b957022284008061c2601f6060cada18a200002e09019e0d006113428ba1720000b824067834018442ae02008b9a00c975f7e85, 0x480cf0680308855c08b9a00ccc8e34617600d6d912e37c064d7d241c81a5f88350000180b9570480cf0681173471a30bb066578c3e2880061100439b310cd01a8f925d79cf7a2da4829c1a800b78d640c9afbcefa521035, 0xbb4cc9988693006089b1014f44f53651f4f99051d69c2c4fa6760a706a000592d914e0005025c0d20003e2881725107bab506a0d4000170021f1440b9288938c300308855c03035ba4484a28e42e81a5f88350001f144017, 0x23671b2585412e1d8a98820740001a83a1540445092502e09019e0d006110ab808734004f522444757cd5890af4718c013f3b35aa141f89700e80003300605cab808022e6dcd0010f8a201a9ea44888eafd711e4242f1d7a, 0x480cf0684400201b42b327f157cbb064194c795e14342361197b3d60aae2fa2591dadedc58bb4740e8000170480cf0680308804450b9a06a4941d33217557d120350000d4550111424940b824067834018447340181d3f8, 0x7400c1a831bc6044041650480cf068442aee68008067f192eb4064194dc823e867c02a88d8970ec54c410470000cc0880806a5940184400c05c1260d7f192c18de32e255c4b42808e11c0000306a0c6f1811010594b8817, 0x6a0c6f183302e090ab811142006af84724a15065182d0cdc98f2bc82c8e8175dd32722e0685108e0000880806a594018440744c40bd5f06378cb8824067834ab8644e95a1c264bcc61e1b931e57946cbca440a80000bd5f, 0xc05cab81101059412033c1ae68239c68c236c01831bc60042a1feadb750d7158c837ed092e074e1500023a00c05cab8110100d4b2824067835cd04738d185d80030625c4220a16e4c795e02ebbb46e1e4d20a80001d003, 0x32918492bb00a9a183b37263caf343ddda378b0734d2a3ebb470803000044040352ca00c220a106378c0b824067835cd04738c6509283a2ae0042a6860c89d1c20068c236dcd9feba998cd75ebbf65c1ff22d8dc1d800035, 0x38c689e413b00a0e80001102ee45e2a1706a00004011bc688c01dac0020180b87fc1a3746310d49c384c04162b6458b8b8527660c6adb25280cc00008022285cdb9a0020180b95704800c19e0d06a5c4b2831bc60e8239c6, 0x20440be8649c4ecc04160ec000018117360040b8e113c938f29e100ae2d08854000045cd1c6c60ed40080602f46dd862f07e11c70a889d92e5d39e172d058fc047000045cd80602e8e84f62f08e0000180678d92c08b9a, 0xcecd83e0821d21e00000d225210410002243eea287c00043d478780000200bd5fb62ce42a0000100451183a2e222c0b80300cf19cd1c6c975a03255f5798c2d2d6128611f160540ec79433aef0bd6bcdf336d056c423800, 0xf18b03e02982c5d0c01d915b4f4413b01d22cc6909b9e69481d000082208410001ed15c4100000601804011bc688de35acb4b584009e558019e90b361c36bd7785e0f80000b81173471aafe30007696b080607e1d83c1e5, 0xbdd7bcd787c00000ed2d6108ec249c854b62f85890ad4ac20859878000020458114469d0ec86408e00001806010046f1a2378c22ed2b9b7340040be3038d92eafd680c80e8b8847490d22f59312727bc9d854b62f85ae5c1, 0x581a1c99bb000b014540e40f82ed04281a841e0000111420040bc1655e4944b00000601804011bc688de308bb59696b08a176a0040ba884cc1e20b2af3cba1c99c050f8c245759d4fc1784100000769408b9bbd64e57b27d, 0x44600ed2d616128213a1be0c817ab50760000e801806010046f1a2378c22ed65a5ac22083c15b276eb498805612a353a0760c80140003a10400c0300802378d11bc61176b2d2d611420040b9a20f05c60b096a26494f291f, 0xb5e25ec599d62cc5053a56c1495c02800164dcc5380001022c08a23007696b0a940c96f13a05e613604b808200000ed295b0ec1e14a5ee2e017ac087c0000204581144600ed28011ab5a88f85e12e1e00015b51002045811, 0x38c25dd528d00a00001806010046f1a2378c0e81a88bb5825898bad0ec1d8000117348649d89607400001806010046f1a2378c22ed65a5ac2e68008170740150cb7964619eb8d83684cfd9607c34420ab5584b32178d741f, 0x7344c5bc9c60741e2b505e12f6f3248925ed0141d00001022c08a23007694032940c96f2f785e699626c09ae6aad4f085f667a0e800008bc622c08a23007696b0b9a002019e303500a8ea1402e4e811c3259d0bc0e83b379, 0x204e15ce171290e2019800007694040117340180bde344622c19bc600a0d6eeb48bd60e90c976abe1903b5ee0bcd32b7d81b1acfdb358300a00001da5022e6c0309245abd9fd0760017ac0180601004511bc606a22ed2b9b, 0xa00ed2d61022e680080602e1ff068dd204e701d171062e14339e56f24ea0b03a0000140180602ee20a4163327271d81785bad155d03a00001401da5ac2045cdb9a00d7ac9cdeebde7bd868ab35e19eb7859698f183f8dd, 0x6b46f5708e406a00001da900cf194681142e0d400817088b7418b45344242bd15b3041901a80000a00ed2d610100180b88b066c25a427408e192cf59d074f182f0675ba0c5a2aba08e00008b9a00205cf2b792750582f000, 0xb4b58404011142e6c00847b520d43f8dd18a0cd15e78089529c28673001781980000a11c1a803b4b58408833612d213a064b3d674ec83a06600001da92d3696b08117340180bbc642f6c81a867790de4b88dbabe80c2a208, 0xbd61d8458442d219c6d3c806600001833528016d2d6101004423e780ed7ad84b48b3d674ec83a0740003f8ddc1a00eb080102205dc2d137600d4c01d94790a04c04700000ed2d6100205c2f0675ba0c5a289006a00002803, 0xb4b5872f42861256ef75ef61a2aeb7b8d6421100001101059403003344a20c0223b52e69135a5ac2285cd801528d6c491d9b9d97a1422d5ec56e8f92551afe41d00000a00ed2d61010044030335280e9e303530076614309, 0x2a28e81d0000226000403344605dcd226af557c01da92cb585cd80100c6894403a088764e89014f412cad8465400dad91c643ac6823aa80a80e80039730e3ac2a0000828e638847000a200b81173402019a26ae357c02803, 0x7696b0808022285cdbb57340040301700a0cd11a262cb57eb8d7a07424115add7c419c171336435beebb0db9aeb07c29823cee92fbb000a0000b81173402019a26ae357c01a23b52595cd8013000e83fe0d1ba40862cea, 0x7340180bd7144c0cef1da906a0e9e310307400001d61b4a05c02d886137ac08b9a0115c5131fe7360181ab4570b9e03b2aebdc48da61347380e800003ac36940b805b10c26f5811734022b8a263fc018459ae0ec48c19800, 0x2683bdb339c08e0000280a3fc00c04011736e68030170980eb208442683bdb355f7388982200000a7f801da5ac2020088a1736e680080602f904d713412a3bdb35e37388984822b5ba38033b21088000029fe00602008b9b, 0x2f5c6c403344d0a2d4e1b0cef230690320e3141b4ea2f8a184f47c0660000883530001401d6101005cb2847ae362019c282d386c6d03a00001405003010044030442ca11c1983abc63741abc606a000029fe022e6c03641, 0xb4ac8536349b789c1ad1a78301100003602e045cd00806611d1355f00a00ed2d6173601833aae6420d8000117340201984744c0d4c00a100205d15e7833c0d80000300a0281d04c0220d4c00103fd696b0808736e6800806, 0xac2875b135d07381d5431a624764008000880d802833c827f801808022018d75a963f78dcd04744d696b0a6c6936f1868abb0d7bd848440000d802833c827f801808022018d75a963e05dcd04744d57dcd8ef074d99c45e3, 0x6258219bb16abb5bd90805000005cdb47b9c6b88c80300001808b9a01000ed28053fc0cf2084735c89ad4b1f0036c9adb49b9c00400017022e680403308e89aaf8446f20d4c00053fc01b209aebc60041b23c0060281d04c, 0x22a0806dcc0022002d1db366255dc266301c285cdbb5cbc021c69f213c26cfda4524a02000384cc6038709805e0fb4e4a84010044668170100002081702e0007b45a02e000109b0022000671a9010000590c900c00000b1a, 0x67a1d8e80e142df8ab10d6460d47099e2e22415d0d7ae064f4dbf206a00000bff8ee0d01a80023598019800b46c26d995eac1a1d8eb84cc6039cdc287322dc03110010df8cf0113005c848008000038cf0e1300fb448163, 0x12b68ee7005b677a0abb312bcd76e100806a0d8709807fefb41a1638f402000001067580070a1736ed5c69f25103744f0c406c91492d323f6ec01b000002039cd2bc38c0d81a4619005c8b0c5306c0021e3fb3580d800001, 0x3943844f0c4b9b0f1e903a0326bca008c0b27481c8000828e63a03a000006d51576625aed8e546be3801c800002ce802db106c0008783506a0002c29a06a00000b49bd6e133180e69c00eb068763ae6c779346137c21465e, 0xcc6039cd8ef268c26f842812ad3801d6063ba1c0403568d6a81b5b3bd055d9896b154d741cad100d6aee6bad0326bc14808000005a35b32ae0d4b5e54b54cc6d8d60bd6e133180e736ed5cd5f0cbc0e7043fb438ffc52a5a, 0x62d6aec0b41370d7afb839000005a1b4768d6a81a80e736e68abb1e6625ac55654072fec7025a4437341d34a0897dc1c80071e274978440001051cc7507400000b4768d6a8032d0b9b6ac0c9af75a0a41c800002d26f5b84, 0x37adc266301ce6d84df006ad1da356063b60da18396b2d59abdcd08f6ccab96bca8968033fb0720018d312c098218b56f370d7afb847000005a1b47ac0c75a35aabd6c26f8384cc79781cdb3674c69895b1c138219832a, 0x46832064000dbd74864000006b5d60c9f5a80726463cf802a329b0366190344ae01641d09a5a4179fdbb32ca164002399d017800001b3028412e4f444722150ee0b200000b9bb32d13081b50980e82a00072e4b426000, 0xae24ada7003b9c0acd987905e3b3098df112fc80a039000d26f5895cbce1214309cc77c00739b2683bc04039ae2c718ed60ad400d8756b214eb9d6859b677e58cb12c13820320760f0020000d30812c83c000042e94db876, 0x20212d3d3f60fe000008950109d1f2bb80735834387c7364d0258ef4f4fd8040000039113a095056038d987905e19309d881be2260692b07004c0a1408ca1f0000b20700e00038c0700e0000ce3201900000169225727b47, 0xcbf7feff362136001cd89936a131fe097000006f85b312578af0873156d019bd71abf606d7b2112c00000b3367851eff36ccbe248003586a397f34583bfd7fdb108b0000058f3486cd6ceb8b636b8d1b0456f6c02080039b, 0x14b614538a8b2c25c4db3c0e62b83980017e0815d0ae0019a04d89b000005a1b6ccbecf05f8205742a000001ae360da18a7000c79a45b36c6d704b0a50018270431412c002f5882b0a22c4b3275719a04be5f13760c45800, 0xac01cc0766318ee12c2d6d6cc0bec40d83480543980000358004349bd6255cd9341de1fd3a59f70998c39e5e200c6cde08b63cd22d9b636b98219bb60ade1cc000414731b0458000037aeb007f4e8e1331e64ccd67de288b, 0x660eb5d70c98558ac57a81c60329d50451920004e8a05523280000168e88cb2dcd5ae0cc64800730e1331d653823b80956a75ceab1860d5782bf4343c1e0ec05bc80174000076631ace1017b981b06900a8b9000021a4deb, 0x2d2439b470100e6b88d669c0380180300000439b47c9e021a4deb12a2e5cd39b26800c77b0f6b649dcc565be0e1187359cc767eb58ba193686d7b37b66c7ac2b44680c9f07008000006b5deb730e1331d6568e2e5cd64f, 0x2d2401b1f0116e9addbbbe0d66dc0aa69d60eafb46ad16804ab9b1424d0778390ff5f039c1f57b0594419749c08d4a873000d59abd990e6001cd9ae2320e400001006c7da4b32648176ddd7114ecc1a8346b0a19c04000, 0x142e6dcd1c1024f6ebe033062de11d8b7d36fec64800002039cd03568cb42be2e16380493c073a3f8b05d00047336c3980000200d8fb91692022afdbac4cd6ef85bb6b36e0550730f20bc1587e1be22529e131c4ef404000, 0xaf8f722f83174058c64800afa2a9cc384cc6039996854c8c985d0c919a35cac0ba0015f5cc384cc6039cd8cd474a00780d22dc22c6ce0d1f92086b8000b05cc6900014347d823dc5ee9c83997104036c18b1c82a33400001]
private def sub_c_0_8 : List Nat := [0x19a4f461002b3ec118e57c066d1818ad717400000d7d1dc04ab3d7c75a0cda30315ae3340000e734384c03f67da704c9beb817834648000035f5cc384cc6039cd32617438464b46af8c700908b174000070a119222d8e280, 0x6ba02000349bd600d8f8081756e99905db76cc1a85b819361584bb8006001ac3516ab83864800002021a480363f6bad0391bd625587b4e6b649dcc5f0b76e1187359d0accb31db801c2a9cd39b1424d01c8efafa2e8128c9, 0xff5f1868e96cd615a8b555718384b8eb00029ec2b48cc7621c20e9000005de8db000005a30d7000005a38cd000007130c90000041a835000cc1920ba17400000d7114ed1833d8569198ec438417400000803b496c99ddc1, 0x708e62b69a41ee0bc0a8d81d600024b9812a4d07b9bc1ee001c80f71ee00337c2f1ee0004a8c76a2d54072b8c1ce6c9a0971de3d8003097703c00035a4e0022e42080062545d568b460d4648cd1ae5906de13056e6c9a0ef, 0x1f983888000664cc6de0eb00000ee40081d63e0880baabe2e8000031f03e44a8f0173615cd9346a23bd5c097c1d83c7e329b42440000016803f0003486cd98eb8b841723dc7c800002d1da35d01f0000758f01ed615a4663, 0x6a2e12c291f24236e988ba00000722121000005f291f0002e88b11012ae6c9a0ef23761584b0d4e96743f91b000d45aaab8c1c25c8d800006c987cda419a458000ba72200c7c0f91d768eafda86202e41cd85b4974193b2f, 0xc59243444324600000e4f2360009082b0fc1e417e13112894d50db236388918e20002c8c2923000eac8d91b0001726791b00047d3a095d0e1f09a07f22c00000b3b220001043911749908827022c46c1580ec2604331a5e, 0x7b21e8968af24a4b8939aa1e66e81d09e0982d43887100028c388710009cc5a8b50002c96192e00059f24a8724e6a879cc825a00079a2c1e60008dc3486a87493800142e6c6691b7c45c4b2bfb8542dcd52008793325f9e6, 0x174c7ed25b2220d77050cd1f2821848f04e847de2d7125645acf59d57b07d8a30db5f798710716a2bd038800006c7ed935db48443010cdabecc2ded7125645aced9e83eaf48f92178a9d305095734e6c509346f248c17075, 0x6782e80000e57025c51e66cc8e113a5930fe28c0000312a2e98fda4b643348835d1f382838d8518ed447b07a01d6f30760f7364d195b291df5b051e66cc8e113a5930fe1c40065fcd026eff57162e28c000016881e800003, 0x660eb96b8f30000059b8f0000039cd8ef2681c4018951c4324668f817424ad22b8b66c7d99097b8183b07b386a77447100001ce6c77934006254518ba2d26101cb27b49786f10bf040c7d9adc8b7ceb5983ae5ae38800001, 0xc0e3cc0000167449c000f96cc1c44ad71172c5dcd934c0e3bc7bb5cb66c799365eaca9d03f92300198c7bb841ee003056061ecd70648d61f200000b331ec000018c701c38b050922d23241cda4bc22fc1031f1e16fedf3ad, 0xcccae334e6b146002d932766428ed1d5fbd2c385180019235c96d8525e2e8495b365f83b07a6b372caeaeb1b57b07c5f131000005a192f00035c64b26b663d84b608aded80968000e200c79d8524632466da464d6cc7b127, 0x75acc1d7078262001890f623e3cc000710063cdaedb226228ec2b6664d5c6d98b96363ddae6081e0d82b78a30001c479b5d0076c898b1f7222546380e7364d0778a3b675a44966d0fe5a41cde1aee3f078384c0782332097, 0xc0f82b02b6712c0003893fb6628c01db212d827043327bf68eafb0e63a2e41cd7cba2cd44b00014600c79947c0ed744b608b644c4783327bf57d8e8b9af80e49f8000076c98fdc8c104c478131000258a3e09c1157499076, 0xcc60389a0390fe508a280063eccae01440002583893fb6628c0189563ecc9efb91b4757d873b863a2e58e3847362847b839cc83bebe5d1ccc0cc18e68cd39af36bcb1548ed6bb99d3665df9143000004198330004fc4b35d, 0x2c40009fe0a0e36cc5180312ac51b39320ec512d21536635a98ed71256459c266301c4d01c87f284584005a3abec398edbdad42a9d68782a6002b892b12a459c266301c4d01c87faf454400003b48256b531dae24ac8b384, 0xb66cc4a2b1c2a23ad85dbd2475c591df76584ae0fb7e2c36f86f11bc04258509340725a4975922ec5e44303a1d6000591f92f20005f16234014df12952ec001c2428cc79934366625d9a05f16234014df129525c001d297e, 0xe36cc5180312a5100655f770c75400b96384032f39a1423dd323e004a3ac9e9533822b4918c0018000671b2246000582b71d600001da40e24fed98a3018cc46f145638df8a88eb0561fb09e864bc030000a30076903893f, 0x12d8299c36762f746df359616064d78aaaf80a743a8832e08c1609d1c805c4b00074a6384e80013a2584b00072e4b04b0000e200c9fdb32876c9ae80cc143880501064e0300013f6bb8280636262f5c40600027ed7705096, 0x1c55be0faaf32e08c959162f0fb4a063a81a3880034b14f60da0b54c217dcda35e04780c3207b1c40003db9b0f60018eb1caf8300005b32623cc568006ba25ad99271e781c4b0006ba00c66da463e3e06b8952bc51093b62, 0x5c03300000d2584b0003078144b0000ef1a0e6d701b3246000018cd1f0d66e8ad01ae0d44a92b696380bc0eb53807cbb8cc2c8e69cda3a178de2321ca19800000e541d6000018cdb48c7eb40f86b3745685e91ae0d44ae87, 0x326beaed7c155a1c14a88058771270c31dc0bc9e80c0003346b8c012c2b4af003b484b6f85e9ba23319c5b1198000018cd1f0d66e8de9b49a146b95e12a38abe37e83ec50660a7b06d05aa610bef80f139302464b0da3a7, 0xb6249c165d16717a8160001af5745500319b6918fb914c857860028af95bc7c00c0326bda5029ae16094413a6820b2c192b22ce12142f0cc72e00704b05800038803146030648cd1ae3e2d231f12c2b4af0c0ad0331acb0b, 0xace29ec1b32658cb6d984708e0018fb24ad0258000d719a30001da463e3e006095adf5f014687058d65a5dd1b06d06c11b4046191cd9341de1fc160001af574018cdb48c7c3882cb6772093b30b620b0000d719a1c40195e, 0x7f696ad31d52156c493b38c14d75f0e68cd39ac160001f035c66b59ba2b41fd8e069629ec1b41443842cc930c4eff03e0001ae334600c9d0e11c0707ccc6e10238001ae33460003b48c7c0607112ae6c9a0ef22c1fc4b568, 0x2576146380e2681fc5680019a326cf57d70998f3266608ed9ac292f1759a03e5fe146001b13e10f800053d83b34d0423800006336d231f1ae0d4060951800b1bf047b3ce1214663cc85dc076661d6e69cd9341de1f2bead0, 0x1460301659f006336d20f80e35f6e89a4202d640c9af1996146380e0964f471000192c9ad99271ecd8f046092641d94f0cc0000301659f006336d20f80e228c568a7b0611ec2d9aabd7459332c6b36ced89271460004ab66, 0x6c7821b056f6196c48733004c4b83839b1ee3bd241780580000791a0e01c0003ab0e01c00005c0e41c03800021ea3097000006336d20f81ae3244a8c7174248075b37364d0af32f1df83b0787f6a75f2f530c6716c491800, 0xb675b1b1b5cb658218f8f06c028c1cda8b4ccc0710007355bc0939bb3f742bede1618486d197821c865cc8b75a21c05c0a30001051cc680e0000060710060d4648cd1ae3e2d231f05967c518e25a048ec2b26b67720938f6, 0xa0e4b800668cd59b0918001c56146380c12a0389a59f7363bc3fd9e7099933302c0e20e43d16917424b2fe68c1c26ed9dffbfccaeb8bdf6bb5ab02b151360000659f0581c4018956cd5c45cb9b2683dc77a480ff67b2f31e, 0xb1e31c0739b2683bc3fd9ecbce13326661376918fe6d2462e993969bc22fc100fc2bf60498d71abec904d800b0a31c0759f0ff67b2f0a1736e680908b1c2288610736f0f6f161157602dc973f28cb8c1ca63d262000a7a02, 0x66557d8ebdf1720e6be8760f0d7704e0866a1d800144c15815b38780000b038b32abe26d8c8f0289821ae87600026c38803b663cca3e076bb6cb04e0863ec58781320ed722aeb3075ceb43c0710000b00600312b67c71585, 0x28acc6afbb863aa005ce5e7364d07b8ef0b2164000711360b001876b4851598d5fb502e41c8760001c44d82c018f7d9955f770c745cb841ee0e73257daf9998198310ed9a334e6bcdaf2eb3bae75ab5c3b00001826c16071, 0x664cc6d25b2236545aeb62b3d5af03b84850c8c86e63cc9a1ab800eccce6c1ce68cd25a6bd66b2439b43b07804ce645bad12de54b1600c000039cd8330634b0a0163920fc85b8780002c95f0760001c44d82c0182543b31f, 0x298f5c2c800abd5c19182c00000d8fda419b5c49580c77d68d98dcb24255edbdef5562540739b2680e6bd07fb3d5ae1432321ba1ab8076156099cc8b75a25bca962c048000018950180b04d8710b2c71bf571abe090ab92b, 0x3e3d01301f00000c063be63f69066dcb2436c88835dc1446d55def35e066f58595614a9d18cf33ea782c80002000c063be63f69066da366372c9091bb6eaaef79af0321212f0c50ec17f09b9916eb4415d202a4f0070980, 0x56f03098db0e2002b45b1cda1f335e690b20000180cbdeaac7f1160480000180cbdeaaddf31fb496c866df9b475c4ab92b6c40901601f1fc4580f800018aac01def156ef98fda419b68d98dcb242e12140597361e4178d1, 0xb20006680c55600ef7819bd65914e2422f02d80c01800003155803bde066f5895156166b8d8306a33568341b045c0701781d6a70b207800000c063be0b2c90388080b2000062ab0077bcd781977ccc4af5a619a0e4765cb, 0x8500acd987905e6fed26135f63612983819836c6805ea415c2c12fe07000008003018ef812384ccb99c3c55eae01646bda3ae2c8c2c80000603008665cce1e2b817012a166e9d71242336be8181d63807a39b2680183fd5c, 0x17c6001480019c6683e0007363bc9a00c006256b8d8306a3346b859ae15f4b807f031570758061c01e0000d706a030018955a0d06c11700303807585900007c062ab0077bcd781977c164958ef1d15c453d887360d4648cd, 0x77cc7186b7e03e0e00739b1de0921407805368d9202c0102ac388080001e1cd8ef26803155803bde6bc0cbbe12a0d4668d7b48c904b5b10fe49db1177afb6cc75ad10b2fec7025a2e0d7ed3582154d4d53029c06a203e24e, 0xbc0a8d802a000120030197bd55b0b01167c4ad7108e336d257d63e4043c1b30c808c12000006032f7aab616022cfbbe12ad98958adb1e5c00fda306a3346b818afa3ad688e004800192323ad607c000030197bd55b0b, 0x2c053100130000200180cbdeaad858351923340ad7d5a00a40c0ef7360ac3f02fc2637c6d9770300006b83512a3800c0eb03000066da4bde6bc0cbbe2e163c6634c052000120030197bd55b0b01167cd210102a6f09e815, 0x2b67809b9b1de4d32f5a32144844a8eb066fec7025a2e169ac7b1f699692d956bbf24353202602c00012008006031df018b977bd55b0b02b67809b9a024285cdd9f04a3089e8140019789082b0f20bcdfe131be94d12813, 0x2c0a40b00001000c063be03172ef7aab616056cf01324367cd7819bd6f00149652ee5934e0290000200180c77c062e5def556c2c0ad9e026e6c77934242066f58957f71948da9c2c80a400008006031df018b977bd55b0b, 0x2ce65f20141d60cd68806b4d57ab80242e0189368080003ed6402400000c063be03172c0b3e4732050045ef556c2c0ad9e026e6c778247340489a121b3e6bc0cbc01704f445e2b8bf4812418002031cd01135ac05000014, 0x2683bc03169af04843f8feaf8336d1b30642cc42ed71b644008835dbf2d300a585bef80a1435382b6614ae4ac4efa80a800174d543d60e02800064dcb0260000180cbdeaaddf0956160200c5cbb460548559e026ed5cd8a1, 0x47406000003018022b7970abaefab82d0b46429983216635c6b631d0520009087e0f30540c0009e34992101600002006003066b46b797002a0ac07613ba836c0a8005a200c060080675bcb8570abae66f7aab77c255cd8a1, 0x1de4d050818018aac01def032ef80a9af1aef00b93e4242e644aa3a9d60946193d1dc9d0ac3ed1394226014008e0009087e05f4806f8380005905b242052000065eb55600ef781973205490be402c0200c3b50527720ab82, 0x12ae6850847325480770251861641cc3caf470423800142485cc815a400940c00c55600ef781977c6bc6bbc02e4648775eb7c80583439b1df68c0409528079a9e8b613846c1cbedab84d98f862ad493621b313ba1640039b, 0x810054000030197ad55def03205490be4052061df1af1aef00b95a3156e640b00812a0e01cb9a7364d023d791df5c0160b82e02f6b89c99b070422ceb08e0000180cbd6aaef781902a485f2029236061df1af1aef00b9399, 0x2d690b205d538cc232d5d2e40600011b2cafec0b00002ae640400c55600ef79af032efaf5895242f900b0e403035c55da305211c708793b813dcd8a10735c0bd02c21a3bc345792e02f72f1eb392b0022e2ba5456f183f0, 0x303ac198dbadf57709b30642cc41585dae2e6c9a5a4b643bcd75f902d5e1a60147461fec2933214ffc8001400000c063beb4604d55def35e065e01710301e41c01800003001bbe026054908085577bc0cdeb12ae6c9a0ef, 0xe3011022000032f5aab0077bc0c81419aef8099210305914e02902ae69cd9343943be328150000506b80819b5f00600377c04c0a8951d636f0982b7364d077bfb0fe96abc01800003001bbe026054042abbde6bc4ada3, 0xe0cb982d0440000a69b9800600000106805000571b06d040600012b972fe80800000c065eb77caaef781901004c9081419a35ed256fabac7dc88182c80a54e0150fc6cc3c82f04437c44a532dc4301c8030004695f839, 0x635742c80019a35ebe0470008ea1415892a1140009c0067f8b180e142526b8018bfad9ac100c0110a824a8a0539781a0340015c0019fe01c524b180813931816cba028580709807f7a441a000079324168000b009c11029, 0xf81f0000274e69243e0006ca8dcf5878000038358911c2601db8710018c26062f2e238435d1f0d0000ff00e142e687720009767b2f31e08a04823dd97b8fec810599126002e8e346e190001803f05b42e80024afe1f79e5, 0x1c52450bb573458c0409c030fecb40341dc80025812b3d978c99020c81643443c606ec11bcc09d85c4709807d80d00059ecbd8c02380e142061da82915e1a1d80712e2b8c18b82ade6011b87854d2329707c0d0000878a0, 0x6d98060593fc03850b9b13811d19dd94b488cd657c67d6043c69b0c8f6c128c27ff0f0b406400000cff00e292e68b189c474288654bad22600320003fc039cd0ee40012c093db08f7642c8000077f5b3582ae0032c51fe, 0x12a000b180ecbc1a0c9b1e0fc224000036cc0302c9fe01c525cd96313967b2f19363c1918e0680fc3846163ab68f6d5e5d99d835d1bdd70c80000739a0e21988123a1941f8000410cc1980004189a1c4001802b12e834000, 0x680028443cd362b4000033fc039cdb9aad81f838b91016610632ea2122985d1f55ad764d01ca7d92347587e00000cff3ad32e64ee309b000d98019fe01cc998f5c6723716b1b2275c2552d2233eb4c91e896001766eb8d7, 0x142ed5fb1686eacfac0df16386ed613f707a1b03f03d0004487dd480fc0018e0c0b02cf8320000077f5b3582ae0032c51fe01c52450b9b73458c0409c0681643231d4f4a283f96811225ab609b0fc6025d23a15a728d65d9, 0x7fe5a0810ad7deec324c7716c0003c0fa0662bc003995a21e01e8000067f8071497377f5b300813960ab858a0180d1ccad016eb4569078bb22e08c86407a3b90004b6f00d0001fe01c284b18890920f40c42a07a000ff00e, 0xf1a6c6780006a35d681a317a0008031b0067f8070a176ae68b189c378705cc047cbc64c5b4281725b578a9516c000019fecbcc78dc5b36a0d3184dee1720032f31e01c285da866300560b6a371c60947756907a2bcb8e9b, 0x16c0008031b01c285cdbb5300a546c23a5e28dc678351aeb42000ebd3749c6780017a33ec0d6f1f8cf818e101b10a9f60d12290ba3003b1b00007e33ec2021c0c42e1a23600000f4403440003d19e061fa8cf0000f52d1b6, 0xd201957eb1e204faa172b80e08e0678003fc039cd4daa166ec6fdf31c4000501d41be0001e4d10780021543c3583600010f4fe33c001000067f807149142e6cb189c16c33e5d23a5002253a3980921fcb40ad16e6b00c3f5, 0xcff00e736ba8628a63ea3b0003f62d0039da963474a01788d81128dc0a0eb1d149cb88e8000039cde917235899103e0e3254530e80007f8803f62d0c6c073b5bfb2e91d28019ebc51b8d802846c7583cbc549c7109a, 0x200c6cff00e292e6ddab662c6271fb16819e6007439916e0188ccf2bc48dc90d81adebc6600d14750ba6403bbe57cdb50cf00000cff00e292fd84e0e81d8052151b61d0000019fe01d179b5a232b8e447644c54026ed58ec, 0x200e632f0661d0c6c239a3c5f1dc1992ec92a1d7c3fd860da08dd6065183d94da261c66ca5bc01de0029facaa163b00065e500560330e80000d0800033fc038a48a12c77f44e0cf092a5444cba85033c000080077f41a0b6, 0x382e632f19363c3a0578b92dabc54a8af000400ff00e734704de398cbcc787431b08e285da8663001751b8af1c6e64b88251dd602b48ef7ff1e80a0af00003850825200e632f0663003a0b41021d83bdd80148783bc0009a, 0xbdec2c52800ade2d96e41f2e313067800736ed5cc8b76ea2d8000340067f8070a1bfad98b189c63640057969bb15baec89524235d6804746e406000ebd3749c578000684018d8033fc03850bb573458efe8081382d8679bc, 0xbfad981a0afae233441047ac0271a80f861ac2c74def010001935b325ad8c4e0006cd5c46b8cd06a00ec59fe01c525cd9631389e8e887f326408b40cf14a20af5b0a1f0efaf7da469869c0c8cc104000019fe14b7ad850f8, 0x104ed0790015c909115056c6c800c03790004484907000075e9ba4e0d0000013380bc0002b01d84efe5fb05e3583c8db07057cb882b00003afddfc74e84815e1306a3246682f1b74dc1a14005e001c666106800001808, 0x2066ddc5a00bca45721ae0d50916322a0ac50b6546e0d29b83814e74406610bec1ec412bd83ebec70a957d85c66025aab8ca2d2352bd7735a430bbe00e00031e32658c1457865096ad24656a440af5b4834c4743c882, 0xf6ae06600019a0d69b82b1437701a41f57b5c8e8ad07357defb12f14a2f8578533be3854a9685791ea32a3a49e728240cc00019a1cc89090120000ce2fe2bc000013fa2940041f57ab41a0aa617c589718531c2a55f6082, 0x57b07c661de0a11943f9ca19ed06cb0db1d361743a4f8f43844f53d15ba5cb88ef0002e84be0e1d2001359b917c36c0002bbfae6cef0cdae41403fdf7bec4bc4bd9619e00066ddcae43241a82b1420d29b882bef7d8660ba, 0x8003dc002743b29e87a0001af576fe8cdbb8b42b902f056285cd9de0a033c1c87f0189d1908f426c1a01c800af00a20b025186abe0013ec927887a00001084866d72056744c9838bfb7716802f2903241a96322a285cdb9a, 0x717f41cb1b200300de08b0e67794a8348000e000038010336ee2d005e522b90d706a848b1915056285cd9d13263bc1c834a6e3dc7c5784b5302329712d1a44708c313d3b01c8004f4406000f8000e6cc01360d01cc7a687, 0xd0f0565d1711f0bf89b40c1d86b0b44651ee000158a1237a6eee0f8000b406b835142e6c5e8390964047c03446e3befe8f700000c15b9b3bc141fb0ef00167d2783900002066ddc5a00bca45721ae0d50916322a0ac50b9b, 0x6fd1e8b41dea6f4855318017c77cb110c000336ee2d0ae40d415b9b734384d209e4f562acf839d0edfa5d53da424d8b88f81fd030e510a000778283fb1fc002c10cdbb8b42b902f1ae0d415b9b1ee384d209e4f567ebc039, 0x14c4cc0039b7237195010b2640018f2bc25d5b21ca66262002c15dc056285f62e324f63db2a37a6ea99ea09a0d8fb896800638df88b0be0ac49c000b00ac1580004022c4580018183a45800582bb95c815b9bb1567c1cb1c, 0x3a20309fb65bfa3be9bcec54caf029afe5f1414968004e8ae33987b27e002b902b0972e91d101b0577050b9bb1ed951bd3754cf504d2fe0d8fde841680fe4c5c8d632644cc3eaf96457cc9a21327a0011ccd72680021cbfd, 0x5b8cfafadf10f63dc000ef1da3bc0000842458c8a82b1420d46682fae5770a42d0071609a08f72144302590125a0d11b8efbfa0e0000cdae40d6ee2d0b04d047b90a2184041584b05ee69fa9ca25a600344ba4744f58e37e, 0xb8a5a1f645f3008e89893d00040415b9b4f412c8533ebb775d119197ea4f40058e2020adcda7a0975c2c10efbfa8dc8533ebb775d119197ea4300002bbeb7c43d90a0016388082b7369e825d70b042840a69b0683befea37, 0xb9b739acb5abe0514005a6b50cc5985c8288001091630562852d1aca6e472e292157864c1040f91a494a18000108488a9631ee432c7101056e6d3d04bae16081c0a1bfa4f4a436507a032ecbf563a969119ac3d74dc8e171, 0x87942ce39510005a49094820202015b9b4f40e0a2145d38149fe87dc921fe4011e0a4000a439b2061483fae111a69df8852000fd5f616529800080808056e6d3d04b070848b19432d24869b833288515855a454042ca3800, 0x28e88ca61652d260090cba47414819b3ea4ebfa6d222c1c2e8a8960723680c9b0a11a5860f3f124a2f256852000698d3dee2c2001cdbb50faff4998c514c71ca99ee638df8e8cea1ba580000fba1c54c0004b9b44043f968, 0x7322dd68cf2a4f714c619357903e469251780000421222a58c7b90cb1c0adcda7a0975c01c1480a4e645bad107b3ca93d8f2d048447c5f0a40000088f11e000a413d0108488a9631ee432c7101056e6d3d04bae160850bf5, 0x7365da7638b9f0384c06567602de93d372e246df6176000848b1915056e6d1d09f4014b2908bb7604840a6569e4470b4b99446fd4bb0004e627c4f8002debf819aa62f077cb417300149d6e0332de0010916322a0ac50b9b, 0x2985a4c01212debf8b997f67d7d43f222595368c11290a40007dd1c30400015a232d24850916322b5bcbc1683be5d8bf26b10cdf9615f54445fc000ba0f5838bd63f1e21f0bf0002345e8bd0006debb0bd00042458c8a82b, 0x2e20c6602dc446c84af067b6660c001360d05fc00008b1c14acfe8763a0e53a570070848b19150562841a52ca4edf8b8be23004d83416d2904f400008b1d5c2c12122c645415b9b76a12d3d1011ee4309e852178fd4a3a23, 0x578fec125670fb0e44f3fd18a3767718600005090b9b3bc3b42817f7c46301001630a0002959f070022c731dae29d2af805af5a1c1cd8aae16090916322a0ac50b9b27a778768502fe60df169b1114f470c7a802b489e800, 0x2c645415bb5252520ef9735fcec1ba973000022c7052b3fa1d8e839b149d2b803842458c8a82b27aec09081430a2f0c31292913c8b8be23005b690b7e27a002cfb1daf557f43a74cbc285cdbb52fef88b88310413c911968, 0x60d6af9212d34b96515d5242fb08602088da99a18a7dd7d52586c65a62ee197b17c001d297b2f60010114fa3c62c002734de628000a530f4b8c4000003968c38003bedd44d06c642fbaae8e16fd484c300054cb4419a12, 0x6ee146fe97b000039cd9212d201b2f16322a0cc7580317c5c5f6691d0e3805d8502f60000180e736484b480606b57eb8833bc2ec32f0a176a3adba96857838012050a422ecc465600afb05f124c201584347c7dc5745f000, 0xaf5a1f2f039b14848b1915056285cdbb52e65fdf11715c660dd812117e618b42bc02c092b387d8729c44f3218005edbf173000039cd9212d201819de17609d050bb52c64547597bb00a499e9240dd4bb43bec2e2dd4b40e0, 0x3782260007352a5cc000331d60adcdd7a4b43fafed8046f626edabd67b7dafab6a1b64f4000380100adcdd70b1c14ac559f63b5e89e8eb5a2968b98ed1fc14800570b044f5532d10663ac2959f070022c731dae29d2af805, 0xbe35bd8d986316001b52bd83e36cc30007377f4ef0fe4441781d09a2f600000e162e6000290380105ccbdc1f6364f49e8000663ac15b9bb1b5e11ba5abfa3f8bd8004e80cc758520700210916322a0ac5097f27ac6c8031d, 0x636ae8c8000056e6eeddd7236464c718e0000addaddbadf75c7031b57488cb41714db301d818e0001480421222a0adcd8eb066b449e98b0969e8808ef7eb7f52d237bae4f40002b7365ceb95842f68ddbb8e03bd75d9edf2, 0x3186680007f5e49d2f7af03380008d2da33400015b9b32976eb791b320380b8965319300ca800056e6c18990b02cf87e5f6c206d71384c7f8650005fd46eddcc7031322642c698e0000ac18990b036259f5f6be41ecc8800, 0x37822cd1000ae357d9099f00014015b9b3bc46cce5780fe62cceb9933a0008d82b7365cec218bc944641d1694444866019d00046dcd9194463f8ce000056e6d5eb1b3215c6af97164267ad0b0b334d2d4219cae45940b4c0, 0x424454b198e3340c4c802b736778281951421fd3a65e2fe64cced7a050240ce07604a30df11850306b246e30c1b4c9f593e0300018e9a233a00015b9b3bc140caa37335574ced7233ec74d119a0000ad1b9f4b0b63cb9900, 0x46e4651193d27d612c6b3d6377caf898630a001cd84b4f4405fa93e001602c4b3d6377dafa98627a00029038010848b1915056e6c9e98e3bc140caa370305ceb9584236670bde4a2d2e641d1219808880c0000701489e808, 0x33846511dfd7f6ddcc70000301481c00842445415dd80a01fd3a57a200c74de0891166540002b7365cec217b46eddec69902e25940b4c0232484b498e00046efe97b338e6725169074485114c02f6002ee11b056e6efedd8, 0xbae46c8c8e031c00015b9aae56348db1bae2740bd8e016c62c00033062640bd8000a40210916322a0adcd818bb846cc29de338638b4995066484b9d843165edcca375b8060000080317708d852070848b1915056e6cc7195, 0x56e6eeddd7ade46c8ca2327ac6c9f58467b7caf898630a000290380108488a82b0303b4a45fd30addcc596832376eebd6f16c46d1193d6364fac233dbe57c4c30180000ccbd991b1a6440018b31c0ccc898b0000adcdddb, 0x29058c158a17355cac2398446cf57fe5eb017caf999363cda91b4c159462dfacda52a62c00398cbce68e08ee3163a1d798b000ed5cd1c102454cc5800056e6cc2991bb97608d9194464f49f584b1acf58ddf2be26189e800, 0x27ad96b8dd9636400c58eb06601a0055d0920954a83e6454851d0e831600029038bfa0209eb65ae2402ec9480308488a82b0f0e647c18b63a6f044a7427c51d1198b000022fe8380a44f5091150f03e0b8b996cb5c4805d9, 0xabf5c55e8a1736ed5cd527a98ec2e29219e45a4571683a01a511bfb048656e4157662ccad0a71858c2c92863b72355791ef3cd3c4cd0000faff4628dd9dc654000142363ae9b99100006029038010848b1915056285cddfd, 0x34ed2d1d013310946c284e0ce1380000e142e6dcd10223aff6373fa24a71a471ef09d7c027000663685859a5c1a719fc46e0fa3926fa660c76e57b063000cc6d0b0b66409138db00fac52e15be6686940040083efb0b8b1b, 0xd21985f0002425a6e2bb01d61211d188b2ea489252e0cc0011d4280cc18c00008056848b181832214a0041f22a0e0c599a2422fca61694b4c6ebb5c5326ec1f6171abf5c55e8a1736ed5cd31e663684460635da5a136c3c, 0x80107d8dbec2e26682716f2913012d165af55c8a384e00002015a1222a58c1c05203062cc899a80107df617163757eb8abd76b714909932d35d92d04e0c62ec9f0be33ed947204e0002ecc45850ce016d98e4000ec1ba8be, 0x4e3195d80e400002109163030644c5852070454158a176a13812a95a428eb1582e9d89d0b4129cbc560c9abc92a2fa44873b0a2a8929734e26f1d855faf5194af22309c0002095517c000042122c6060c898b0a40e08a82b, 0x2f1194cfd5d83ef88b2d7228651ebd04e00002015a122c60e00c19109c38429100186e6c4f115a42e6a765713a157c349681c8285dabb0b8af4a1c99383e4964495500157c50bb5c560b93a57acbc562da16e66257892a23, 0x732b70a44c02ca0e0a294416e62c293b5734f8a0631b2008e8e0d5daf03281f25220705324c5dc9726cba1a71c80f8000fba303900000842458c0c1910a40e08a82b736e68270e120030c4f521ae357e761d00d25a072155, 0x3221481c115056285cdbb509ce645b8bcbb84641f02552b4851d62b7055e98d83e0001380402b736848b18183222f2ee1192d24845bb990a4ed41f18083f055e923a07c0000402b42458c0c19109c2f2ee39b2325a490915, 0x2433c8c9abc872496044f691a0c6d119b9fc391340131c80005026a1c80001f033010848b18183221481c115056285cd82552b486a623ac560b9cc9719d89d0c865e2b064d5e16eb68494553efacc31427000010848b1818, 0x76a6020fb9534a000a7a02a1a53c0004b732284b41290fe22cba31e5784b86ebfd0fa99ae4174000e4405e900fa1885d1ee87298cba0002e2e65f63e22005540004e07c0cc042122c6060c8852070454158a13d749dd85c5, 0x2aa5613a399b3a4f8a3a232d212dcd8f407c0ccc59151425d0bb14f34a5f8a41a73bf42ca8a5b35071cb05907226a52c9760010e4d49a9000494b49217236818f2e225c0c0d480023403cfd1a80002697eac2b20344d3800]
private def sub_c_0_9 : List Nat := [0x4465a425b9b1e85c41f033316455da97663a69eb8d5f27e7457e9933525a0948690ff369110d12c17d4a9da04c67998549b2c251c000a176a6968599f4b298d22c8d24a6a4000ba28c69c000080560e0292122c6060c884e, 0x9c390aa9802e2e641f03322a284a3d212da30ca44ba1dc4d93a572b099797f9931d85a15e47a76103e469251d80002700842458c0c1910a40e01595528e600a38000100ac1c05242458c0c19109c554ac2747336749f147, 0x629828b080081f234929470003911d04e07c0cc042122c6060c885207045415b9a2e2554c8180a425b4a44ba3823b89b55faf467eb958467b5aacb32d1d80001f0330a40e0721711d8640720000100ac1c05242458c0c191, 0x7362848a9630701480c18b3220f81984e1c88e87652776171490cf23265a4b412957832aaf89e8be800a38310404640b195050af6909617fa37486ceeb9168827a64154c2c250080000ce04255b9168998b0b2ad6bc88334, 0x6d4bacc58001d82e95c60e0f65d8001691c9786f14071d8001cd91b4464649f0e40017f6c2b4a6237c029000644d22d9b5c6c182027000736a808584a000e9d1bdfd07c001b2365bfa0e00000836806000008056849cd3b5, 0xafb01cd580001cd94c5976b3c5cf2f31e0a56cdae3636c1820d50006a0d21a65ee0a40001c5d91ae336b703e3fc039cd9010969e8255a4b54c2af5dcd03cc4c275fd0a46d0d481e0003b0bb0ba316ae30787b352000dca6b, 0xd91cddb31245a4d591b4461e88cdf9c063c1af5a16957c2f4e8345abd9fd1b20002e84960eb661e997d60360000073642ed679c21ae174ae30707a6b1580b8328cc99b73312335c000649ab0f5839a8939b966b8005e1, 0x3729ae492ca3a62d6301aa00031c0759f2ed609b21aa1d82e95c60f0f65d800176b04d92cf8c7b321eabed6035701d97892ad96cd901aeb42d54d5000b3e31c071aab1ed90c5976b3d978d71b03561eb07327ad86c990176, 0x2041cc3816ccac85f25a8d0e27d4ad9e27ea5545b8069e46b80017618e039cdb9a0969e8d4b646ca8cafe88b0065a0730732d92651d1aa1745a4c20c91c840993de2bc21c43817b2b64e9779ab000e6d3d04b5701eefb60e, 0x122eda2bc366000d5a74cbcc9eb48c92d231c0739a464d94bb39b35c4d8de1b033e5a0731029321c51d28833056cd92bd15d2a08c8a58eeae9d81719e46c80038d5de384d9000083144d80001925a4070a173622cb40e6, 0x1cd8b0dc1b715c6cc3d32ebed8386d9bd00031c0739a464d94d5a74cbc5d9cdbb564e6c8709001878e8d995826d07c719b81cc6c8000731178b08a89e36f2655e4ea25ce74551b800167d3a41f2b00a048a8d2692e0ab9b7, 0x2052651d0ae5de55cad87137e000648ae0f57db0718615c00064dfd0069d32f0c701c384800c3c7557cde9369166cd5e32e2dc6fa540532c42befb1bd000dbd631be0003248055f4e98e8618e1bfa00f2f0c701ce6dda873, 0x2d0398810732d995a4ca3a15cc6ce02ef8bac849d5a30e2fad87b2bd0b6930707a15c0013215b0e2700000c74e99780739a464d9445902192d92fe80333e2bab32ef35c55c57000192d95b25fd00631c071363786c0cf968, 0x15e14cdf8004e9978d91b037a408de8004e9978e01bd37a002fe80301ce6cd81681cd2651d4777322dca903300cb46bc5dc636336bd1bd000038c01361161cc731b200031c0739a464d95b21ab4e9978bb0c93646f4df88b, 0x600ac46037c61cc3800346e660a9be0017db0718b37a000d5a74cbc5d86380e736ed5cd3646ca8cafe80315c4845d1bd1c240061e3a37c5609b41f0646e0730ae00031e459b35785b8df4a837f7db0765f1b66f80036c, 0x3edb409a1f6000890fba823ec0065e4743a2da288c964d07400016a350260f1c7e500e00003163f2fb5e10f46fc000c701c29cde65e142e6d5c1bd0f4264261b5bb8fde0398704b95af092137c8ea459b32d0c78d8187, 0xbc5786038fb0005d8570a7200c6cd5a74cbc31c2b803bfa1498f5b36b8d8db06080ae00053a74cbc31c0739b30e2e815327ad26feca1c06d015cac057000da11d0c701c6f07de567d42642be3f2809224c8570003a07d8fb, 0x4e997ab4987b18712d989235c838380dd2044d0d816c30e000539c5174d4464dcb388710002b837f8383d3286b1690e28003163f1aae0f0f4d62e81bf00029c7ddb36905c0e23580262eb0760f31661c0035c124d8304110, 0x389692dd3520ae0018730fb7a7100065e64eae1320c763c039cd9ae36039cb41029328ea2eaef41ccac39e0ecac264263ea35c001c78e71ce001840e71ce0032f00e300560d91ba41c6b80005718e038570a73785d8801ab, 0x701487ddb31f6000c3973006c6dcc2e7cbd7f593b64b3183cc59ab0001e997d6030e0013a65e0076302931eb66d71b1b60c102b80017618e038d5a74cbc2b853b1b2006f02b98763cc9ec62b835d599903316578383d32f, 0x12f6584b80018e03850b9b2ec15cb980315c0e053b1b200e60d5b841f77f4d70ba1256cce29bfcdb83891b582e1993330570006b83d57cbc501cd70002e600c23dd9b3062c7e17ac1f7841511b23300012e2b0dc6b800003, 0xb1f7f4019de0a05ccd107f3a29d04bdf61f638461e3a15048e4c8db57983ada3270ae000071d1736ed49b41f37048c000c701ce6cef0500065cc3f8973a2ed497e5faf42e8ce0a817e080dc09026c2a0001b03643ec0036c, 0xb663d8270000a56cdae3636c182029000071764669fe03d5cab00a80a4c9ad9b5c6c6d830401e000336b00471ae0f81c5fd36825ec2df4180df9942e083f666be80c1500006b8cd0ae29c6009700031c0739b0aee9d1b9f4, 0xf8ff00e0705a6b75d919a35c0f39103769ad001a09d7f4da32012f722d3d852bc2a8605830182a2b9047ac0df9701805f69397b81b00035c6687b614c4ee8604670d7ad8e036a82a00031e0a55c985313ba0139a65e5, 0x6fd5c5701803b307cac2fbafaf70bbad071c9686d04e001582b95fd3680781f1fe01c285cdb9a0700cc6bc072bf5c6f157d2e25c9cc280242400f5e5e2ee3997bcd204afb4c053b324a07181c18f54145b84e00015ec281e, 0x142ed5cd3823942a4540c77ee26883c6741f0ba6d4d21ec00007a3518e00183c41150002b8ad006a03850b9b5c06017d8e69a4ffc75887d370069009a1a82d51d4ed12e002fe9b403c06c1f1fe01c2841c04ebc35f060121, 0x5543ec000213323d8000b256c25c00038bfa6d00f31db0762cff00e14f7d03de5fae235c1ab9b4f412ce8e870360f850ad012edfa000bd1d621f4da3a1ec5b011cd2068502790a981c828be83400006c6bc0010f574ff00e, 0x3a3a1dcd37eabac82d5da2abc1292ab4a337722e83322ae2a985311b5d6e84bb136ac49917e046bd80f040f31f6600a589d37c05e580d91d4a2292897000e3c750ea000c20750ea00029c070a1046abc4713a1ecfe481107, 0x9c0001f1fe01ce6c1c5fd3680782731dd0f62ce8d710969e86b83412eb80c02fbc58276d08676957c2e8b0a068001905ab095721990aa49c2740004e0680e2fe9b403cc76c1d8b3fc03853df40f797eb88d706ae6d3d04b, 0x800180ac0e81d0000c88d91d94dc908f3000644de2740923669b9211d84a0a18ea000e6d2d00627c3640000e63cc8b2f13209227400038ae20d6c59fe0689200d83e01ce6ce8b1e0a54dcc8a5a00c4f84b800ae558029326, 0x44646c0c0e463a690de274b016302bbf513b97b2b56909c84c381341ba25c0025b584268270000360f8ff00e142e6c1c0180689202709763a690de09d0a43a879d9fad2c6c7412106a0805fad8068000c8d370669680345e, 0x23288c8d83e142e680c58067b610572806382e6cc5fd317664800e83823aa000335b05c4f58e69a4ffc5700001c285da82552a38dd99711f4900198ea000fd62f0255241b86a1798c03a000038068336b881b3fc039cd919, 0x1e6b60b89eb480399d4c8b2811e8908fb35d7d0918002425a54947ca5c3507d8003fc039cd91906668c3a5f467a4914906e1e6000008740e8000073b51c240071b8e2e23e9200331d40001c03419b5c44bb980367f80739b, 0x7319798f58446e920c882b736498a58e12006cecf8c224c000943058a1268260b457052c0044e8182dc9400005628412b933661809300015c800771fe01ce681c03419b5c40909773006dcd9192360f850818500e4c5c8ea, 0x15c0e01a0cdae225dcc65e0360f8ff00e736e680c01e0aec782958467b7cc982365843844f8c2366e4cac0520002b81c03419b5c44bb98cbc0f8ff0181dc8009181e490c782938b1765a0ac1262460002bd856cb5c866d71, 0xa4a018e09f1d58ea2f12135c3a2fa2481722ec0d80023246d9e8e81d00001c03419b5c42931c50048c5709773006cff00e7364651191b07c2840c3931d42e479c5e7604867c1ae2805a2fa0fb1d4000128c27ea27c00123, 0x5942d12cc60554398814f28ce0cd0b0d524a7942f89700104e490560a58402a8001641542900003600d1ba481760f80001b0060acfa19c0700004f0a20680000c1fe070039cd8a107c06c1a11b19a88c8cd7112ee6057123, 0x19a5956c0a20000e00d803056e6c8ca2319a46c0c3f58bc4846b0971c9a1f2b01e0af65c2724867aa48bce3f12e0000d8030562851191b736465fa82519b178908d607c3a15c5842e7715d80181765001ba818245c582855, 0xae06c0182b7365a0730ea5843cd111232960031f8f10f848c000ae3ce3cc0009a3be350436101d4001b2a3747406c0182b7360d04b9692423348d8188bd1e857165066e80a21450fa40c4691e80a2e40002b1454dc57000, 0x8292c59841000104a8041000404c882ba6eb449f25a2885142530ab4868800191056285cd571b0633510d3727ce6568cd8bb9348cc80073615ec2b6546e3853d1a413d67ce88c35c0bec9b62c36e5d80001803c921b2a37, 0x84c69500003e7006016ce3e40002b0af615b2a370f65e4e9df65d67b8b10b30000ac2bd8546ed94761212024d8c004e142e68638df46d838f75f61345f4363ea83f5c203b41344390a2145094c2ad9110626c60c7e07, 0x72392ca08009a9414e364bb5060400057b0a8ddb28030566009b04e0822cf0818b5703b0808a162624f0198d3dcb285a63f0acfaa0fb152a15c0c0aa6340b60a80001345f4363ea62a540c098d000100c098100060613181, 0x6ca00d2402b3004d8bb04e1d8484cc8a19a410459ab8c205069bddc54cbacb314ec7e50400057b0a00d2402b2ec8ddb298026c1387612133228669041167840c58f9202645cdb9a19a390a822227ce645b9812838b21cc27, 0x3004d8bb04e1d8484cc901322284208b3c2062c4994e5d6158433ea83f5c096c0707a6889f2220820002bd850061041598026c13859a376cb840c58f9126c4d5c0ec24240450950c06334c6d37bb8f515309300015ec2a37, 0x6bc251373221f21040030788e3e400057b0a8ddb284e0563b0908b37354dc199e74b58fd651ee012884d100700e0017597d29a588048090000adcd23629cbacf3a22a6e2cc0013e9b0e644980028215ec2a376ca00d2402b, 0x5c00d4668d704a7829b942800018498000060acbb057b0a8dd24191142ed5b298026c13a2fa3a2b09d08087f1d8484cc94108224c5980719a390b295f06679ca2145c7e1283eb0a5956c8b80f1220c4d8c3480c582b03db3, 0x6ca3e476141226ae03d9502a000015b9b76a15ec2b6546e2d4e049a0765985460f3165400013e36c5040002b736ed42bd856ca8decfd971282d4261c09340ecb30a8c1e62c7c800636af570094000644158a17366f025d71, 0x2f383acbe102023b02b0867dc5f4d01998186ac001ee4b698ce9ab83320002bd856ca8df1faca3dd2680497dcbe0240002b14215ec2b6546e13a35e56134fd8a8094b34218222eb7a934ab82d25c7138c680005615ec2a37, 0x37b8fcb31ae000e6ca694e27983a349a02d20808c93c0000adcd057b0ad951b9ab46c6d4a76108a0bac431ab0000ac2bd856ca8dcd59bc0975c57059706a35cf017937c0251d1ab00015ec2a373220ac50b658be8e8049a8, 0xb2f5a42633d8f85a6bc2ca50e484199ee144bfe6053bc581040010018567cd7000474328a80000af6151b80349064415b9b6ca5d8208938be8e8c69abcacfd89413c8a0540d7094b341040002b142268430445d6f50a74d2, 0x2d24846691b76a2b8b28335a2e80a21450fa234a584136c418381d81bb8349a42c81f10cadbad48413e5e90600083907da636c0002bd8549000c15b9b734d951b841b095c866d717319798f15024c600ac39335d17cfc0ee, 0x28969ad38cd641770df8000364a40182b7362ddccb6546e5a46691b142061f694b0666e16c4f2690d31ebcd2bd77b95c1bd6a46f4005b3bf2d70786083700000d94436c1f61394b00006c0182b7362ddcc81803c921b2a37, 0x3600c15b9b06825cb481803c2e489b996ca15c908cd23681e6316ccac9dd6b0e73401e1d00332962740001863a0791d01b0060adcd83412e5a4908cd4902745cb9920c81e6316ccac6f47307807a0ccdf9b62061c01e800, 0x594b59b431c13a0011d01b0060adcd83412e5a4908cd2360618e81e0aed941e810bf82741bba02ca648d045e2d844d6b03d0000600f36546e15d1d01b0060adcd83412e5a4908b9226b084e8f344448c589298be2740023a, 0x56e6c1a0972d24846691b03117903cc673244cc02771cf49c1994436d09e61e491ce0000c01b0077f1d3e4107a5cec239870998ef59706a5840c58104740adcd83412e5a4908cd236284a0037740594c91a08bc6002a913, 0x10c111ea09d00006c01e410303348d82b0217f04e8a174e0f51d0bb04a39cb2ba07360d04b9692422b8199440fb61111173730e1331deb2e0d4b08683585181fbb1c5945982b578347249290ac0c510c5700074e8e80d803, 0x2d11810507c1720004e83d7319780d8032e68e815b9b06825cb492113441c5a1138eea063d0b92d0399050ae0000f5cc38403600ec217319a46d1d02b142060085fcc8398dd3deb2e0d4b0809d176094739657413485709a, 0x2fb4f4c02777dc778128bb1720005709d03600c1ed842e68e815b9b06825cb49211420605cb99a7a6013b9683bc77c5d85204afb9fb94e17200029056c201480009d03600c1ed842e68e815b9b06825cb49218bd1e85ca22, 0x205181b445d5de4185700001e850830007360d11d14e2cd1807380015c2741eb98cbc8e80d803056e6c1a0972d24840c0b91cd8b23d47c4eee6543180a762e4000ae03600c1ed844740adcd83412e5a4908a10302e436afd, 0x474285cd01807a5cec209d15cae31384c36b181fbaca04a0f85caaa074c14fa0211760dc1080004203c201f6042000b40e6196828578b90002741eb98cbc06c01d842e60adcd834474060570b9490a040f31c1ceded552ca, 0x688e9cd2ef8ef175bf39916e7190ccf21aa0cd469440800000d803056e6866821ae28c9b2641474e6c1a097af45a49091b1420622f94006e1fdfb58e52a81cb2c1207a2dc1f00006e58df903d0003348d81b0060adcd834, 0x80404570372cf0aa3b96516f0481080019a46e5d09d2d8f88570002e25966009d00033410d71abe0f88281b0079047302b736778b40186ca079cd23233e8e81a0972d2484b9d84172b282016798d321110400005a490b9b, 0x3600c15b9b3bc2c4108347322de7903300cb44dfddc0956aad5b2015c0000d8030562840c025d0f9580f521490100003b02424705f83e00006c0182b7360d11d39a03046c668972d248410d71af557f20a3207c5a073105, 0x15c3563b8e72f9924c8bfd1ce0000d803056e6c1a0211627781f23a1cd5c8200ae1ab1de2f018722a0532537b900cc5fa5a34769aae5a06406a9850ba50d690754603ce48e972166fc1c0738000060adcd902206e446a800, 0xb4f01ce400003600c15b9b1627781f5724c856ce210338a714000032f9924c8bef7fa5c72b53d38a0000d803056e680c5c864052c8e1ca3585116c17238800019a5ab4c52c0001b00608415b9b1627781f5720688e873040, 0x7322b0574f204a4072b03300cb46bcd785f6c6c050001ce1080d803c837f005021056e6c589de07d5c81a23a031178e2c77206410e21c82a80cca59a364472c0f00a000c75bf2e05f6600e580003600c15b9a030728d6144, 0x3a7610d231d378b08e28000060adcd2321da5216c1c400006c0182b14206012e87cac07a903652e2b607380003600c10d72056e6c1a01846e3bc0f68715c000a01298be2b00001b006086b902b142e6c589de1cf9042100a, 0x680285603eae4e680c11ca6e2dc1bc5e3946b0b48e77ecfb5191c43015c4b90562886d80597c37439c001a01745c4158a17341545a2637e64708d96538b8402b06c5d637ce41c19d70f0128560006492da8039000015e27, 0x435c8050ac15c0f8738eb066714d1c7a06effc12901d0f67c0f41f636d957000a00006c01821ae40adcd8344740cc032d137e6d8252172170c7439d88ba1c1321c500006c01ddcb556ad901b600006c0182115c8e815b9b, 0x2e2968570e607afca3287d41d09c6400003600c158a10317f0214d27e42b8000bf24206c01d720663ac0502b142ed40c025203a1f2b48b4e967e76158cbd07c7d1be7325c48017636e3201080003600c158a17360611d034, 0x562840c0ae1cc0f5f94d2bb9609534faa5c1f03e000186dfacf9c80000cc7580a03600c15b9b76a0607d578050320b8a5a1cefc86c10341cfe261e4938a0001b87d97509d070e70000cc7580a03600c15bb50303eabc028, 0x879422ee4d207e0000d803ae40adcda7a348384108bf2420280c1c539122c1f83f00006c01d72056690e8b9b4f4384108bf2423ac050a17353b06441f0f85c4c925aab95e8e543c9a41f6fe439c598c01f83f0003ac0d803, 0x9d8df95ed9f61401ca28373950f0df80003600c159bf36c128db000190ffc211c50003982104200000c158a106f34a3d5fc1cc3200003303600c15b9b00cb44df9b60941f0000211d60280d803056285cd8e107ee645bad1, 0x3cf4b891b7e42c1c01f8000660841f8bf2421f22f25a36c68c0d803ae43ac0502b736e680c04ab486fcb648b81adf95e83739b67cd11ca37e0009987d39a0000d8eb17e4841083f0f87162f25a06668c01d720140adcd018, 0x3600eb900a030df95e81e0ae01ecd3652d8a99a0aeb7d8b8ca58000422fc9081b0075c8198eb0140adcdb9a0300fc3e45e346968e29bf72252eae144b418bce530a8730f2d225506fa159047abf86a86a8ba8ee3a943460, 0x94736d51ca33e6898eb1bb3e14c0001b06e0cc108eb0f8fd52d1b68000fc5f803ae4028158a1031570a214b916600ac41f9d801cd38429a4c76c100c27ea99a0b659f414c5a17d55414c000331d61f1faa5a289570db400, 0x1406c0182b7360601f82100414e45821000e6c7a1580a60001f82103600eb90331d602815b9a0301f1faa5a0a70f2069ca2b0510a2a74094c2ad20210000cc108eb0f8fd52d1b68002fc9081b0075c80502b736e681b853, 0x197ad5559538068c3c80004ea7cd180003600eb902b348745cda7a1c20849494017e484198eb014285cd01807f3192d578ab95e8e4062394b80b764124a5da1ce872d80000d803056e6d3d1a403000927ae02ed9041f800, 0x2d80000d82125200c15b9b1625005f921ae40cc7580a142e680c0e13489e8e8a747085b0ac17f98c96abc55caf47220f86239567ebce875a10e49287dc930c6753f2b496a94462c1ba31060b110f204320e63900c9d911a0, 0xc205b00001b0060adcd8211621e4561292802fc90d720663ac053b5734060c01584e83648087f36c1f0d14007ea72a0f80739ae46d01e611a97cc4c112e25b320b645784b682e2c00e0018e81b0060ac5081839603269582, 0x3562532b4000f801c0000703600c15b9b0422c43c8ac2525005f921ae40cc7580a7340606c9010fe6d83e128344fd4e51cd29668c0f18d6ca79d1093c5d652c0001b0060adcd81863b0a0d393f3411425416c3460006a086, 0x56285cdb9a0315c85f80774e8dcfa1de0a17f2ee19d03c1fd689d1d0e93dfdbff7e4968708e5ab95e8e407639433c48c3c1058b0a012d00e0000d803ae40cc7580a056e6c0c0212802c49487915801ca5a4f072078c6b65, 0x4363ac21732d24840c23703c141cd9de0663ac7090033f5760f87905c1f1f9399c952e41d2220f2000b29920f80000d8503e801c75803056062154172ca1e40001b0a000c15b9b3bc7d1d399d0ff5e8108001d60280d803, 0x5155e18d8cf0000ac50825348401c9829104000158a104ba1c173930f8000038cd0663ac0d803056285cd81874e8dcfa1de0a06700f169242086c70791dea54170ac37c1f20941f89c2dc3c80074e06c0180719a0acfa19c, 0x1406c0182b1420601287c03cd96b884910433c7295828122c6780000e3340c01b0060283c87c03cd96b88490ae0ac508cfc56180ac59709c5e4049b51ca000038cd03006c0180a0f21f00f365ae20ac50825066e4c4b901, 0xae15789084a64171ad0b0cb4609086e30c96b79fa26633a0014037e33f574c680019e1e4038cd0663ac0501b0060adcd8182800de1e40d16e601ffc007ea108b2cec740df9b281e296001cdbb57a50005b8e50001e4038cd, 0x1d60cc678e52961e4038cd736060c681e0aed96b8abdb3e675fa94c446594c01583b25a4a214574013985121094acc3e8f3166ff4918a618a799268f300006c0182b0143ac198cf1ca01c668a1736ed5cc8b7232b44b4944, 0x746a983d88d246fd8588b30015c6af82c31a0000d80305633c038eb29863c883f54465a49083319a510050e583e600b294b0f2e6c0c31d6300782b84eb3581db2e0216662dd01d3c1c580e697d4c292c5980003600c1580a, 0x33a2cc0001b0060ac50bb503067eaf98db4307d85c8bb441881211000006c0182b0143ac198cf1ca52c3c80719ae6dcd3f529888cb29583b307cb494428a9d18504ab64441898b333f5c49f98db42d91190ba696626c1602, 0xf206c0182b7362cc010539165001f8f31c233c038cd0663ac50bb57322dc8cad1705030b49442ca484884c0854400351480007d0a41299163cc000cf0f201c668331d60280d803056e6c728f3166e645b9195a25108831b, 0x60adcd81816600829c8b1e60fca00b129033ab8be2c8259420c6511e4845980003600ec2173056e6c010531e63340c100500e62c71267080406b6632437adff1708cba0cb2bf181833931c9a19c000671ad19c00005018, 0x464079bf3931c69e8e8842af58b1118918544941b85a8ca719d843924c000708b319e1e4038cd0663ac0501b0060ac50b9b76a060d2100727638613643915747d5786405c511d6774039c350e700033c3c80719a3ac0501b, 0xf2e6dcc8b75a24418d99d0f2000c691057a4400007900e334198eb01406c0182b7360607399fae249aaeb657322dc8cad103c511bf1101ce000708b319e1e4038cd0663ac0501b0060ac50b9b734060cfd71abf57720b65, 0x1660000380a03600c158181de395fa94c2ca289b281e63867ed0b4b312e8de004d0f20000d803056e6c7583300e334678b31ce52c4b9692884843cc7a2071ddfee4900e0001980719a2cc7389728806c0182b0143ac678e5, 0xc561801285709c9d2cb9d32b05e4dacfa0125000480003600c158a12d25149087916633d4ab1b37d5e31587900006c0182b1420940539b514834148b115833c0016924201c0d80305667eb8d7aabad9080e2bb1d178c8165, 0x6026f09210ae3bdfa954a6e6b01bbff0f2510048000063be9b82b736128be5322061183c80003600eb90070140ac5081804ba1c80e5603c15c2759746e74cbcd379f45002b80001406c0182b1420603ca2307025dfa87c, 0x3c4851bb65040b603c80003600eb900900e02815b9b0303bdfa972388b61b281e63a1e69b92107c23c588ac0f200001d72056746afbec301904778a12800dc1ea8107c360211050f35ea764777fb681711250f20000381b, 0x60ac5082500e0280c07c03cd96b88a25b01262f1712b07ac798428d22cc0001b0060ac5082500e029cd818760484b48d60701f27c0b12521045980003600c15b9b0307d0ef0507e40584b80000e06c01818ae41e743857, 0x76ae6b1607792098c65cfa372218a9c6b320888b017931b6800e30a6276cb01a19664c5855b355458244300001e86c558000060ace8d5f142e6ddaabc73b3a8c812531aff4628c621d6815630a3cc1dede8ab0ee0005981b, 0x34e9d0e23f62986000480a33cbf44354e9b53b0d41602f21ded001c0d6c2989db20120000d8030560603c89700e2cdfa8a26ca079119692425972083d8f4a021412027e530c019e5fa57cd3df73a357ccfa74388fd80480a, 0x6ca07911969243904b29c4298600050a176afd81ec7a850a013a19fabe025bf2f324a1f6d02e22ae0c00e39d012000878a047c0700001b0060ac3c897166fd4b2807030289b281e4465a490e4107b1e940428240744cf93f, 0x162028214ec6fd9046abfd2cb24111969242710cfd5faf44c80204a0fb926b51518ef0a0d393f4c65f46581c00028492969242ed6d001c73a1ad330041bcb8a3b8040018bf182e20380000c07912e06c0182b00e2cdfa8a2, 0x380000381b0060adcd00906a3342b8ef7ea550e500900001c0d8030560603c897166fd4a62232ca288b49c4c82d949081e0121086a81c770a032f0688eea04048000301e44b81b0060ac038b37ea289b281e298601cd809, 0x7aeae339e2736a1ac3b8007201ac35800cdf0c835800012e640d803056e6c5b8071de54821154038028508182ca288e2128921904209801593ae142806fc480cfd5f3a2bcc34e2c24b3b81800000e06c0183519a15caa0ef, 0x41d09c430000300782101b0060adcd91916e071cc80a734c7820e2c37a604c00860010aa1e1290f20001800903600c15b9b00e2dc779542325a5cc9520840700539a03067eb8932c82d951962c03d0a8c0837301319f1428, 0x1624a45604111e0700001b1de00c15b9b0122dc0e39900e0280c1542a4464211690601dc3c83710cc754058440f17f251803891418283000006c018097320adcd8b700e3bca90a10140c03ccd2bf8108aa018082219c887d, 0x3225001bc0d30001e901547362de2f1ac2d2e68e53642bf5c4f58850840782b2480200700000701406c0182b142e6c04b9916e07012cebcac1814ab93b1ce9c0480003600c15b9b0122dc0e0070303bc181212d23588c91c, 0x1246c0a0571de5505bb9a8bc7280e1711f057c0e00003600c15b9a00e0248d8140ae3bcaa39b16f178e500a030644a003781a602b95200397f12401e63adf8cfd71abe744f91670380000d8030560280481423615c0c0ef, 0x2a95c815b9b1d86a42aaca4c6ae09f9c03a6c75610550000600500902846c2b81b0063bcc894006f0340e1584e80aeb91a9300285dac3f0aa0c0290f10f653836e1009c62dbf1530aa0021fcfa0a40c00001b0060adcd807, 0xae56388d8cd186400cf3932aa14c0e00000e0280d8030562840c00902846eb90571de644aa14006f0340e1580aad91b2ddc03c23d8e9a727f7dd3188887e0240000a0120508d85703006c018ef3225001bc0d0385613a007, 0x7362ddd80fe9723e02b0007603840182b736e683e01c3489e9278550ad4dc1b857af472a154b91f0154003b03583625c8f80ae001d811b19b5e8d60d898c0dc2b0000060adcd8b776050058d378ca33511d7a0aa0007082b, 0x9727acac0020841a8798160ee0000d803056e6c5b809030e9d1b9f403c15ab911b12e1580001b0060adcd8b701201c0539a030d91b2a3203c1542b57223625c2b8001c200c15b9b7346913d24f0ac728d657a0ac0000182b, 0x121dcd257119b4dc1b940b062185382b3a2e6d3d0e10142840c030d0e5d8f71b7020be0080001409944300003600c15b9b4f49d01f95810a0002b05703600c15b9b16eec0048e100e02850818ae4334512d8ae25c480398, 0x41e5f2618100000247081b0060adcd0570ee692b89ca76015842cb900e3369b8371aee6d3d0a104a30ce442aaba3e34db20abc2ac000070ac06c01bb00ae0243b9a4ae23369b940014062458100200000d8070ac00dd8057, 0x3811c8db645b0288b88793d73480e00001230c0d803056284128101c201c0539a0307d1191292392408d8cd2e30f2b8d083481a82b00001201c0d803056e6dcd3b00ae1583b9a44f55c4668d73954dc428103902aeae828, 0xae5508e12106a500310d633f2e9cee2c0380000481b0060adcd8c2390070d20282849d32f0c314209408007014ed40c11b19a88de957131a1e7208310fb2421cabc0ae0000481b0060adcd8c23902841281000e0280c572, 0x186071d3d8e3480a0a1570b057f0280564e9978010a104a0407080a0315759f031b2815e090141f02225cc2e37615800003056ed4a0062974e77160570001580481b0060adcd8c24e9978e40020203840380a76a070d2028, 0xcbc15a7c0e32802c49499115c1055e07c9ed0e4928070005c5cc81b0060adcd81874e778280f87e4158000100123840501b0060ac50b9b76a094610c3390071d3d8e348158cf8d77a4e087c01c0000240d803056e6c611c8, 0x722f1431431872070002bc2dd0e49281000006c0182b736061cc9710ac02479c0c92c1f05881e083139b28ae104bec0500000e06c0182b26c764ac3930120000d803056285cd81801401c048e102007275b992e3228298f4, 0x76ae680c00a9d60cdc10123f03cc0e3a746e778285fc03c04343d722e76104be4a5540e8a700a00000c158a1878041c8bc50c50c61c81000006c0380a0060addaceb066e08fc0f373404850b9b030b8245e411621043e010]
private def sub_c_0_10 : List Nat := [0x34abd1000420000381b0060acde04baf40700001b0060adcd8b7760e68fa0101fc25ce51acae4084080000308dc0f05600e06c0182b2363aeb952009693c0800003600c050142363acaa4eb0ac0280000703600c15b9b, 0x9171945881000006c0182b734728d601c0200000d803056e6c5bbb0012600798e103046c4bc8b2802c632c4e2ca0280001b0060adcdb9a030029d80b7020026458f32802c4c8c653946b00e57272659627021c56f8867009, 0x1040003ba950f8000108a10ee000109800ae0000702b3fc00c1080003600c15809300e6c0c0b13bd22c0800003600c15809300385cd8180155cb2b0107db0345880a00006c0180aae404015b9b16eec0049801e606028037, 0x10a6440505715703070818ae45cec2305951140598cb0002b8b60b3000085cd8ae001958513931560003b8601440002b8e103600c0c3a746e1400f3edd0e1f2c70850000242b8e102006c018189168dc2801e7dba1c3e20d, 0xe0600480a0203842b882280214c88ab818fb4b88cb19c33c69093c82af21c8d60fb3da44d68066a21908e701200072c2c1ce00010bb51ca0003b9251ac000109d11a40001084b19e000109bc19c0000d80310450004810, 0xc82d9065841d0efb41b8ec1e71ea960065a2072ee0cd0820005700600c000570fb1e600003a000680291d01b0060615c5964ee4c0225f61d80000823219600010936104000081c106800010b9a020000570340140000d803, 0x120280d80300e06020a370a007887d72105a1df684100001d0003419a0e2bd10f00001c04a000688e80d8030835c85d91b19a0deb8d7a1963b07f3fb082000571191fc00010a231d8000038090680291d01b006060412e0, 0x2b6644968cc1980000d8030822c48783e00e0241a018104b81b25dc6ca07b208d519610900274cbc0291d01cabe0149047750256c9344c24c0001098324c001cc91000d3c89000015c2dc8800015c7788780015c2c458800, 0x25aac073df05106be47019000040e312d0002b80c8190007bc0cdf00320004ec775022740002113a274000212ca4980001b08200c03809068060878825c19046a8cb6cad90588424009d32f00a4757701f12617ab423ba81, 0x1cf3c8198090000406f81c00006c2090f162108038094009d32f0340148e801818104b8320b651963542001e19846c66be203867eaf97124c3f802bfd1ac275d81219e40ceaeda10ce231a5819b6604c6f3324a2476373fa, 0x9a4104000070123b8f0019b2807313bea0800005704c0380003b8250320000d80300e06004a3a0140d100274cbc104210b121e066b9173b082ec66d7133f57ebd6416ca32c829671fccf45cc775716580e3b04b21797c2ff, 0x8e5cc77019030e64880fec945a6bd55caf04841a0330990e46b07d9dd0f1440b10cf00582e275558411bb653161300007728e19c0011b00e02477274cbc0640d8030318c3258628781427949008249afe4bcc5813000077, 0xbeeb5c3c1710f00019f329b442e4002d83d65c45880003600eb911b12e01c049e008f610b98ee4e99780c8181d8cf7085946d462d9f5966c95c01a08c642ca6d1da261c230000217882300001b0076102057223601c049e0, 0x2d35eaae12106871717878ad42e618878000395228b900006c0181800e024f00470662c5b258e0f0c86d1b0e0f0000198070127802381b0065cc0c0b90f168818c072bed96fb87800001c049e008e06c01973640cc1d73ad, 0xaf15e60384c00006c0180909830ec736474e5cc038ee3c00630859479a6e43c00003600eb911bb085cc038091dc9d00c8180981e11d158850fb07cad660a1300001b0076102057223601c049e008e3b93a65e03225e0008c, 0x460d4668d706e1f6ae9911274dc7080a07e30c0325a82a1e0b888682856c9d3ad8c35784600c8cb656c11292481067a4982462bc1f80015c40c460001caf483c00000e024771e003600c0c572b0813061d8e74ed903c33d, 0x1dc1300c36503c93cf00ce2842080c81b007576f099f2422f5a08e101445a0aae315e6e47c40c10c2a4498001ca54c4300000e130670091dc782ca5966d41e0000070127807704c19c0a0a10824e99780c81b006062b8d83, 0x3c93c410ce3c00640d8036d46e535b3e22d5741d99fc7e2f4a00370150344980007ed92b858200e024771e0098338a108203206c01e271260cc6b83167cf88200140145504b8a9080000728a812e00313b64ae160803809, 0x2800dc54c0d1e2029f5097080000570d412e0003b888110001b25820f15c0038091dc1300c36503c93cf00ce2842080c81b007576f099f2422f47080a82a5c47c2fe818218548860000fdb25820f15c0038091dc1300c365, 0x790414274cbc7169389d06e2300b0860000840b0160000fdb2007098208670093c0066b8040236335f119f0635742000007ed92c1078ae001c048ee3c0130671421040640d8030301004988606635c18be202864444154, 0x8000601fb6503c93c65b6403600f20882bec1e14908c6d0da8dca6b1f845a2863f6f624c211d30bc218000770d824c000ae3802300000908030c0c8073c046c7704c19c5087f400066334413e22aa0601fb6503c93c6581b, 0x4e9978f001903600c0c03fc82d91b281e49e10061878bb82f4cfd5d0660c5f10143225501ba81220fb63b8d507e0001fb656c801c048ee3c01306714210c1e99edf70f01e0000860121006181900e7808d8ee098338a10fe, 0xe0240c0003fd7ec018090000600d8070060240c9e01dc9d32f04c19c208a103f74e8dc878500ac2141c5fc03cfb6ee24f014102068d70625015e19f2b34f43c62c00e00072b9d0f0000728fa0800000384c104338048ee, 0x5a001ab841f0464041f8400001dc1f83f0000971597707e00003dfd1af5c5b313dae5772c5582214cf81c00000e0200190f1da14017d72bb77700d833062652cfd8263acfac0b7e12015ccf3991f0fc80f0000421fc0d800, 0x491784909787324402b2dcbb75801fb265ee1e1fb0856a0c084308c0f00011c88c118001014e311800010a1110c000108f510a000108a30f0000570b80ac000080120980000c007bfa92004038bb7786ebb662435c6c5978, 0xb056298e04c490022edde1bae484bc399220b40032d25b81583c101036fb600857110230541e110c708fd8b90000604eaf7c5971c518811500003b881102000109d81460000c1349a8c784b65e13a00072a6d1180000c007, 0x4743d6d20f93dc215a83026143045d4bfbd66102d9983ac16c000213ea3e4000773c43d4000ae4f439c0056007e21a17465376378000036cd7646a0001ca9606600015c2d4658000efa6c5e80003001c0f5fd6ee1018dd70, 0x1c2028614ed1bc000570c21840000c00703d7f5bb84063760ab80b967c35c040316cce804412c134922f881cc1c111311660fc32c662d217a0506a033b14c70260de1ce16e270850000602b814490ddc7381b8f4784431c2, 0xe07afeb77080c6ec5582ae02e59f085ae44282000000e0600f5fd6ee1018dd82ae02e59f5f106235ec531c098920043667400505e8882582680e2d208832c4be0e4c45983f0851bd13a3d057474274f762c17461042800, 0x10c459fa5c810241400021094458000211f4414001721aee6eecdf3232450102d63246007d00000e0611d62b1722e4000e55e22e40001800e07afea486ee102b7d89070214801c95dd8ac2000000f606b7d82ae0cf842800, 0x74021df73f729a48c001107320ccb91a198d068430878bb09f181232460003bc082460005711423a000038182d0920215891725b42bc0d0695bc6b8d46cd6047e33e6d46e6f15f383448443c176d65c882c2a63b581932ea, 0x63a3d88ead65845347b00000e060908b9b024c1be45e10e570ddc1acbce46b13f72683da260f60002b884134000084a093000001c0c121490108b6857ade35c6a366b03582ceb265d445b2f5c8246df0ae12300035c8e923, 0xb1608c80d60138d41a45d0bdec2c1180000e060b4042bfa9200456fb036246b83827a401b30d41725b42b87c81a0d082df21ec610103a02b821c8ec1a7ee5347b00000e060b42480842e4b685781a0d2b78d71a96047e123, 0x3001db30952d0109245e10704856e17117abf9d008c6826b2f989c1535805b3265d46e6b6413102ca42f8f6000394c10b60000849f09c0000845b03800001efe83801976db300c00001c0c5fd0103d98dc1f07176db3571, 0x80100003254215b03810d080000109320460003b85103c0000c00803d7f5bba4808010811d8ab055c04280c098c707b10c1ee0300001800e5a1b30951ec0cc6b83167ce82f88bd110331650a93a632c2b4607ef8ac7b000, 0x16eb72938d70625ca60129292742b8dd920b6340793e2460008d0b201e9a407800636c72cf93eafa5cec259a67b7c6f9b6a20a000dcb6a1f8fb42b84e1a27b51d2623a624cf70f70003398e9a408168da6b0fba23d800010, 0x252524e8173b096699edf1be6da8a10008738e9fabfd382436af947000af58d99eae357ca08e152ac8dfeda21bad36fc01328400000bdd282000041173685b5770e12680011d43904a18275930000e6dcd17101045cda3b0, 0x6a5a410119446508188e04e2144f59d028f0e46555f13c09198bfdb9037462cee13c000041173d64d050b9a04b53070a95cad1a45d81203f57ca38002d288dcd9192d0285cd00836850aaf57528e6354531c02567c5c469, 0x1ba0005c274c753d861b7eb3e328001932d058c50b9b7345c4041173684c09a09e5b949e9e8d70625c8709809811e8949493a15c6ecb1b638466af59fae4b0080cee84a278001632d05c450930268e6ddab9a01045cda121, 0x4aa7ecb296301045cda0fb4753d95e9e0abcfd41898c5b83ec000a113c494b8c084aa7ecb28cd2d058dcdb9a01045c6e9212d246576bf50a2780094f6abe8007dd8032b59ccd0312c23ec000cd736e6a6047a2527408cdd9, 0xade4d018a3aabd68a7b19b04a30e7f2f14d0144475eba4e73090b8911c0005089e24a5c6042553f6594669682c6e6c041171943ec12cf6474374909692325098da9533c3280056b27da1ecf9420005c5cd8a113c49465408, 0x5ac724ec41f4cd578470002d058c50b9b7345c40411736823b2f00bb8a6113a0ba5b949c5c0d70625c828cc0252524e8571770125cc1c90964298d932abd6699488e0005a0b18a176a5c40411736827892c084aa7ecb28ca, 0x2021fe1e0ef2928e8850fc34366ac2b6a6524c98f0fa05968da7b0cb676bc7809e00058c50b9b7345c4041173685a09188e579979c880bb8a6113a23d14d92c5d1a05b949c5c0d70625c828cc08c32f0e8113ae2ee024b98, 0x636c700959f17027acf57dcbc329fd9492e76158f1b87fed23159398f404c90812000e6cb880822e464b4921980524b9d8460b9296b2c2300560f68ca000c6d8e59f0106d1da97122edd418d5e734048b90d71421446813e, 0x27d67abe973cbd6158f1b86904e6d1b23bb24140900057ac6ccf0e152affc2780011ced4b880822e6d2793751ae0c409571abe63591abdb446796db4d09ea10090000106d1da97111c45dba972062286790511a058dcdb9a, 0xc56724278001425c40411736858c47012ade5c827cf21a01449a23a87942030012000e6c04117368ec05bd2798052407d8d27c13c00163142e6cb880822e6d0093b016eb72938d70625c8680519805247684fabc6358e59f, 0x1342d4f709e000020da00901c526b939a11cc6eb8d5f3a2841919932d56ad2a88e000020da009abc6343031cb0ab5a4d0be16802c4700074a658300000106d00480e024050b19172e2b70b94c014349c288d07364d0078b8, 0x2935ca938ed4742793a03949f978ac2bdb1864e758be1c22780023a09e020da00901c0488d8142c645cb8adc2e5300a4d72a4e3b4508511a00c46bb9b7342e02590a1f86844718083e5628418d770742cd5d96d57cc43c01, 0x142144680311ae081cd89ea7a384c047a16a4287e1a117044d5c00b0f664f07e5f24f6158f071212422e409e000b5a3e40163a0ecc6986c202e000580adc21c8a40116a0002780836802407012236050b19172e2b70b94c0, 0x2949d6e1729803b6c491b2935c86bd3d072af58d99e13c000041b40120380911b02858c8b9715b85ca60149ae435c5084f13c09480e87cad67ccf31b09e0002780836802407012236050b19172e2b70b94c02935ca938ed, 0x20212d3d10a8f47247e1a1474238c041f2b0635dc59a33226836401024000041b4012039cd84f16e0488d8142c645cb8adc2e5300a4d72a4e3b468274cbc64c4f0e13011e831a4f63d630318000106d0049632e245c07012, 0x22e6644d06c5843449f0631a05a0c8d27cb8bf61fab83a618c00008368024070a12c71a6009490a2644318000200850c84f000020da00901c285cd96322e5c409014236b72938201ae0c4b90d00a3300a48edae413c5b863, 0x1614041b4012039cd8b77609e825901142ed4b19170c766b0841f0f6bc707851cb949cc8d3727c88c689694b6bf4318000106d00480e7362dd9f0632d37891191b27c18c005850106d00480e7362ddd827a09640450963, 0x1ae020da00901ce6c5bbb020258ec28630d84f8470032939706a5f18ca2a44396887e18c000083680240739b4f412c809633224287788e001615d80083680240739b4f412c809633585a4cc89a584352fa90a4443be9b86c, 0x1045ca7bb03680240739a2c6728d606c2d2350bf5370d8000041b40120386b8631f8228d6169174ae30707b0c6000041b4012039cd8b776012dda96322e4f847001006526f8c650e65a32e0d44b02a44500000222800800, 0x206119feae2c9211800008368025d816301ce6c5b9782d03408891b32378401e5cbae2295c5f3174daacd08e0002a443c3f11400004117368025d816301ce6c5b9782d053c681010d84f847003cb975ef88a910f0fc36000, 0x6767dfb10a1f9669b533ebc557890ac065208d8f0f612b7cc7baa4024b5c868700e213c968571f27ed0384609e0011d0083680240739b4f412c80b9a2c645dd80b70c75bcbc41f1a05a27614f0d82389f1ca35975ca2145, 0x730c98cb864ad967d600b5066cf818d810981a044ca31842dc000210d01a000007bc2484bc2dc7322d4001a463a3394508e13c0001087111c000a4bf6117970388000425243600003001c060d003c0beb95db348c746728a, 0x2580ec2d80001a44a4400d00001c0c581098192cf8b76cc920060d003c35c18ba00282f44412c1340716904419625f07262198378b344e8f41f82ba3a2b07b9cc0ba0b66104ee2c0b600003818490030681150d827ab057d, 0x600384f16ed984aa480183400f064b3e16db51b967c2e13156f16a38026399220b40032d20ac2303c45003615c541e110c708fd85b00001c4adf34c421c5c00003001c27b6612a920060d003d7c42dde12425e16900d, 0x19424c0000709ed984a80c1a00785b85bbc55f6af121348c746728ab3efb42b8a8be232b070ba09c6ece9a074747b84d09325816c000210f63280001800efb42bbf66cc921b51b96537cc5c2621ee3805adaa732218540a8, 0x2583f2b7de1098484bc2d000c1e03c00000e062cd59f6cc255241a4514279f685716e2e815184192082f0b1e7403f2b60140037c40689a23a32c3f47a1982911d2bc25c374002b8c1e3285b800bc55f58ed9fb342e95c60f, 0xd83bc4aba00283741f8c239211c000100428c4778000426d42d80003001c060d003c92027b6612a16c4987863ac7060280b1211c189345dce80610dd09e0003bbdc1ba0000c007126d984aa48b3f6686ed99132db2f981c, 0x64e3f2b65f1214278779b074015c0a0018022688e8cb1985015e07e8f42911d12e002002cc9871320707e5e11256cdac355ba016c00007be24b00e01c00001c49b1d63830140572b33606c48470660c47e6100b607313bfc, 0x1b211c0001800ec76c2d8c19c69045a8a00235c7e5f12143284f0efc1c6c05d02a0ae610105e264ee82b60141110044d2d2196330a02bc0fd1e85223a25c0a80001800e11ec65850b66914501b16e2e815169308324105e1, 0x1c0e648800623a1584603f28023a3e1b02b020c00007030004d231d19c22ec658505576ef0dd713c3bc5d1b057002c2b8cac1d97cdc8b84c43802383b7324408e88c280af23e0b51248eb1608325c0a80007726024800021, 0xf7c6c2d8c0384b30709a19625c83b271bc1c04588603800003864b0b631cc572adf786eb84c174ae04189e17007307083000da8dca6b4c4fcc7789a19622c6f0b80000608a96316a27800007b0b7845d2b82435c84403b, 0x120cc4410c12acfd87e98f18805c0b800ae407c278000183400f04f0020700001800e00415572ac15f5cc064cbd614418fc063606f884c0382231383bc1cc9eb6081170034a0163824fc888001000b4883bf27de65c5c000, 0x7e4ffc8a80a1ce192c056eace1fc4088087909cd608000004108081000040e807f000e6415bf27f658c32173ae5611112ff0bc190001360ff2e92786400001c6b98d06357eb88331dec900dda44e9626cfb1100adfb43db3, 0xae20cc0d8e72141fe009c967c3f04d37e16e2405a0574146788bb9917afc85b80000f632c290a1f8220000071ae6341883302e202c65852143f04000000fa1c4037eb12724738800000634398dabf5c448057104679cc8bd, 0xb496a988b4e06d6ccab8aa1ea5ac7000606c00003ddb2bcc9002db3b48c443200000e060198d7ae357cc6b2306213c0b880111a1c5bd80add625bf0900ae679cc8bd7e4ffc8a80a0c81fe1fc3c15205c00007111a1c188d7, 0xbb75bc060d003c3bc0da74b3e0e743b7e0c95a01b0808622dc600c4732380bc0bd50357a952c006c002f092113d4806e0577da310000eb170300000ae26a2e00002142e2dc000ae21620000007bb63bc0da740c957ef0921, 0x49d529983992f0a04868260c80006b5a4a64c2988957c936ec6000016efd05b80000f83483c0155421cd01981c103c880b700001c0c5e124376c060d03c221a995aa5021905aa4ec58190000106f21900000703034af0921, 0x16e000108e916e00003de12435bdbf4282ee374030e00c80000380c03c3400e017bae0dac18a7b177d06565f0c80d8000641d611c3200000e060060d013c4040f0e77da15eb7d856fc33c0d8d2bc2484320b71ac300f8a55, 0xe05d2401c018342edde1bae2d5b3121ae25e1cc91000cb42bed5e1a4b00525239dd8c01b00000e070060d003c05eedde1bae27890836afb6783258514e16c5d0ef03f57d680e02f05005bab802e0005b9b910efce098cb, 0x1a00780e0174900d86bd71abe3c8c6b2309e0c6b66870c8e645ebe27fefc85b85300a4d2d9b48622c36f701700008429853000084570f416e00003e8706235c19864392df84823c0ae190000071c239ccf58939019000018, 0x5e06d8ed7ad0e9d32f01c0282f41b090774df80504f77e500d646506c00072b0309e00003818036c76bd6874e99782b88233cfda5cb7e0146b1df83600001c0c01b4e800c17be27e40f48a81c0380001097f0380000c00c, 0x505015e3990ed1967b1ac0380000380305e0c4bd9c91c230cd223c7322f40e01c00001c060d003c05c018ed05f5caed81b0669d2cf839cbcc774398d0620d9cc8646fc2411e05702e00003818392eec0506400001c0c003, 0x83ec6d5e99033c04870bed06c000038eb066382eb8060380000381802e0306801e0063b417ddb0660715eb1b3205c4b901102200003818018078680171da00eb95db0397889081b4e99781982f392384050c334813ccf57a, 0xb0b65c2724829a5e4e9aee1b3230ac0dd000040a80d900001c0b80c1a00780881c1815bec49c91ae402b8d5f19839c08800ae5581920cc00001d5ec1f06c0d46b89e7da3840540d2805e1cc9109d63000019006c5c41b000, 0xb1203c140331f81d8cf5852e2920480822b117d4800a12203c000070300440b80c1a00798d900ade0cc6ed720076271583f5dcec09081428058c104121ba0000c00702ec6eb7d811f8044249000f8064060d0203a1c6700f, 0xb18d98060000325dc1f82e02f6300b800ac15c993366ad362d8f81700001c0b8110f8064060d003d5c6af8cc2035e8078281d60cc030e001e000cf1902e20a000007030046b8d5f1984053a6871a405c3e019018342b7d81, 0xad6cc9945c81980000c87c0501400000c19b5c40791baf5600760fe67afeec20ef07e00080e87b18078000070183348d90f1a04ac9e90cb140440005003cddefe80f00001c0601e1a00446e80f06a0bc0181c02e40743d8b, 0xbd6066c6d840a0634188de830241a9189bdc3a4002b81bc2e86f00000f7c70833e1bc0000381801e0700c80c19b57eb891bbfa0781fe2b19807c3e05033ce64b8bb37e45b4b18dd00001c0f571abf7f591d8d2e7612fa050, 0xad6439992551d34a940e301e04980b4c62208027b0f400056df78f02203c0006302b7234780001602c8a50e9000084ce0dd00006003819018336b880f0383747936631c6e09534869e3a480e87cad626cf82805000003813, 0x18336af80f2360a0018ed1bb5e880d8d1e80cc7014428ae64882d10ea230c68623cc0907cda2616090000e54be3e4000e50ee0901200000e06014003018334768ddaf4406c6e2b2d24840cd5fae203c8d850b1d67991e5e, 0x7c415eaf80f7fefc87385316e454b1d6bcbc174872551e8fbc7a000042c107a0000421742e80000e03066d71022092af80f2375eac483fb140e4760fe0507e191bfb01559c3f88187909dd86499860fc000ae5da0a000007, 0x2daecc7a00000e03c060cdae20440e02407e0d8e4d89b1a39c1f80000e03c060cdae2044c701c04957c8d98d062f882b83f218c8c7a3992206782b0ee392fd9bf0401100fc00088b0a5cc4400003001c0611b19b5c408824, 0x1e05c58299e1e815c780000ee49c7a000018336b881104957c0791b0380fc77b66bfa3d01b01f0375e8760fe7f60fc0000703003066d7107ed98078110380908dd6fb02726c48fc1c2028610e7b0a13ccf59d850501cc971, 0x57b07c19be21c0510931100ed0a8462000c50e5d54310480000383f00603c060cdae2044768ddaf406ec2173b1a5a490824abe46cc690cb3cc8f2f56b21ccc92ab2d1d3722b6328851840780335a2380780006fc3348dd2a, 0x490c786cc5f1d23865d091c581b4000ed21e00c1200f01846c1b04c638fda150e13485cec203f85c96c368360000851103f00001c8780304803ce4d8d3480d80000701e0306691bae20441203f0063b46ed7a03763478036, 0xa86e5bdc50196150000210a8150000070300900600321e3b46e96906c0642486dadf606c68fc203a1c6765634965ec284e490344a69793a67b46cc8c2b00d8000180480d824e5e0323b4878036361318e28a0525cec7585, 0x19a46d771634917d02a0ef740685bdaaa196150000070318ad77140203636b7d811f80646691b0a80e90006d480e64b8bb30a800072b950da000038185dca052456fb023f0f91ba3ca418fe03a1340e80001849058c2b87c, 0x183348d8e1014901cc9717e4e38b1cba0d85cec22ffa7e7b9650dd00001c0c00f06c0700c80c19a46ec4901c576342a0e10141d9203992e2ecc2a0001cae583b00000e0601b58920363715d6fb023f00781c0481272f00c, 0xa8c6c2631c5140a46e8131d23b07f3fb1d038077df1be63f1b559a0260003b8ae1d03a000036018336ec8d41de22c7480003001c1b00f018334c758e1109218f56c370d209cda3026c8c908958f43f80980003003c1b01c, 0x63640027bf50680440001800e0d81200f0183348d81308434008808bfae81240540635c03e31b201624b68b90260000c00701846c0880f19a340043a02e20dafea482d01096e08c760150000070481272f01906c03c0611b, 0xcbc4e206abc1e8000571ae1e00000381801e0d80881c026090060cd3936247080a34830aa504f480e614465e270af07680000e09007b1b2007242a00003001c0983604803c060cd2365a0680110a80204aba01d83f818d70, 0x63d045e09a605000050254140000098110a803c1b01c0480306691b2e204893031ae1579600ed0990a87a0287fefb4b4dd922015cc907f8788e87680003009076b1c01e0d80881c026030668e10146907854a480e6144053, 0xcbc02876813022150078360380308d84f8781318e1101e0fc86e9930a7052518d6080000038181da04c0885401e0d80e0240183348d9c9050ffc2631cadd76474b99220fd83f90c1110f209040b46d345034fbe05d4dc04d, 0x2363b4140137e4e64880fe0ad5b80980000e06012028348e632f040578500089930276049a0fc500116c2b1e0260000c024050691cc65e080af0768130221500611b098c70780dd27014c6b414026000038180480a0d2398, 0x9161a4f344304800003818014386b78e0732440461400220180e16900648417adc28818a82a88c592532f0b7026000883990143842b4eb390044001c818403c0000701846c0783602204c705d71fc0300000f06c0440e00c, 0x15c314350001ca9c434800030030050e183e14cfc03609a0c82a000082102c50e709a0003b86a080000141c806c0003b8ae13e0a0000070195bdcc91000cb44b4dd724200c1badc05e104a2145ae01f446b1b57b07eb8d5f, 0x83e14cfc036727484739a4c5967eaf891d0e3582d43925a0d8000210b416800018015258442bc1100000381801404c1256fbae9682a4962805e2e28885781500000a81806470c945113a86b06975a2a8f2dc81701a844000, 0x6d07c298b73f00cb2f642c581002682fbb6244739a406e35acfd5faf5a1c7f05a2f04b5d8439026000060070275bc0780a94b22c12036280ec0bc03600001c0601801404c120e1ade1500183705f76cbc5c52425a52d088, 0x3585e234c5e280920779589d89d01b642c56150455f40b4000109a90a8000109d906c000038180195bc7080a01e04c0a11b1d776c08ca50065e029dd72809201917792007b210e71156000980001806003d6f01e02870813, 0x822304400001801ca04901180deeb8064b51784400000e032b79f80ae04c0a11b1d776ef0803bae1691d207a586b0a04900b4000060071d60502b8130b53ae483992805e02d00000e0600611bbb600eeb814ade7e02b910, 0x26221d81102f11781e9acbae220000070300302d56f3f107c2b813110484b4de11fc3b0703f51403a020521280f5a480741100004fe87b3e280000211c827c0000c00e16ab79f883e15c09888a425e2960065a375eb80ac, 0x1100000381801815c2d0884745613a03618a11c4fddbbc24846e9787665027605a000e64884eb1ba000038882b09d3158364741682bdd7170e64884eb0490f00d92918a000038182d2486eb97807a2e00001800e16ab79f8, 0x15c2985300000e03009d6f0b513a529101d601968dd70060bca20c54743904603806e1045dd706375e9f11010b400003a3a0060bca01291583650057a1c80000600394a3ae27110732222458ab0c54164a28818a00057128, 0x5f76ca291b5662e1cc9101184a4f30e47ec5d41208c000030039109202301c2d10835c04600003003003d6f0b4df95ed9f3c006409c4e7da6c088248cb80beed9911fcf88445d72885146ca520fa235074437e829846800, 0x11829af0921bb62342bb7e57b67c5c17816ae6488006c85241fb07f5b0b42af570afa2902a505b0a7084e8c50000600194049053efed851179087780114e2e00011b1fc3b1fa8a600001eb785a6fcaf6cf9e003204eeb803, 0xd49c901400b400006007ade04c2d01957adf8f059f11a15c460a6bb77840192118a8e9039ac4b5240a01788be3bd6c2d0afa1ec2a18b09d7c4dd8130000843d87b001668978babe783c3d87b00001c060130b4066b79e0, 0x490482fee427dafd8620c00ae26077b7e0022305385b00001c060181fd78490ddb00601809971ade2d62fd2cc843bd5eb7e7db67c2b8981182e82a0a70175f6b005bc5820c4309d0b600006007b34138c59bbbe22300000c, 0x1c0605b47401ab780d638df86eae00ae0340000703016d1d0febb6034a02481712642b80d00003003d9f1fd76c018b5c84fb4ac0360a9668c5df123b0040683b01a000038180183faf0921bb600c030132e35bc2d940, 0xb809c2c022044001c1822a5aaec21d9f0440023585b0b60001093c0b6000060190067e0260175c0079b301700001c7f5db0265c6f09210b590ab7bed01a7e00680000f5bc030febb604cb8de124216b210c07ec3bc0680d, 0x325c6a6520242050100e014010013800c560a41c81700004cb891000c3faf092101a0640b8579d74811d00d00001c0656f00c3faedde12420340b819026f5d5c11d8a016c778945c0089450170002c88d022044001b7872, 0xc841042c0a008fa1cc28371e6622cb84300003003841c841005d98506e1600000c00f4841494008600072b750520000380c030066b785783e7e00b8271d69687045e1b4080500e80801d290bd604e00006007adf07c0b857, 0x9513d02182e0005885797dc1e10c00007018034758e003204cb8bb02420801707ccac288200740525005d8f3007972fa02e00001c06018026484105c501a3ac700270325c421a3a05c6ccd831e05c0000380c7603ac0c843, 0xe060060190265c6b7978a409201b87ccac6c2fe822638334662e0abe07c1100001801c0c8132e28e85148b9d6501d81780b00000c00701804c068270325c475a5a1c00b8bc1404900de45dfd4741062f029401600920a9, 0x452a2280b312e5e95c5f117400c105f50f40880000705c04c068270325c4110e0028eca906560440000c00c00e06409d6f044484ae82060a16cd8248cb94ba3e5f51665e81100024208182835639a1c2818db32b8c2d800]
private def sub_c_0_11 : List Nat := [0xe10cb8ddbbc3908909a0a4eae0059405020a437d2a15216c5b05c0004696205b000032284a805c1600000716625cbd2b8be22e801820bea1e81700000e089f6d6f6fc780d80a6cb976c1380001801c0681303209c17058, 0xb010c113ed01a5c6b782e0b846c6687260a1317055f1069dca048b40016d24037b017d6fe97a082828148a90b60000c00728000f2132478aa0414bb0b001be950a90b62d82d800c1f83b2f8db1060001094c0e400006018, 0x229c0080000e088068132e35bdf68270b010c2d85c5701b88d87260a1304185b00001c065dbc842d4a00299e82a43700003001c060432e2680b3020a5cc14a024806e1bafe89f08360014cf41521700000c03001c09827, 0xe0601100d0275bc008eb4b4381fa9f80987802c05b60a20c2e0a52480b9eb27700200021971bc26815c1240dc16c0001800e088068132e35bc2d85783e7e0535dbbc200c908da2f1480d6140490df81488bbfb617210ef, 0x1c0c013ade0341100147409c2bc1f3f056053036bb7784909784902e18e1a70b66815537b1680040002127e16c0000c00e06000a3a04403409d6f04f22c2c1402f0ec2e2921028af01008f0901c98299809820c13800, 0x30038182815bc0780a1c20c8068fe2f0ec2e2abcc594140680000e0300c56f01e0287085316e7e01965ec582446b00d2363f8760989a8ec0f2d050bf83411000018060038e1ade03c05032bb778401e422420706e00d, 0x8861d40e00000e00eed91b1c05e01b80d000030038132e35bc0080a01e08a4594001b76ef08b5006487211780380440080000e0300c0132e20040556f01e08a4580d2803848d8fe2f0ec2e292157823cb71b31ac2a83480d, 0x57a03df691806f5c0b784103800003801bae00eed9690264400e00a0b0f5d82e0fc1c6e40e00000e03000dd700776c8d82f28a510b49210265c6459400c4798b781ca0a38455c397da1f40e000030a2316489cbc3593a40b, 0x220e640083392003433a88a0a028720130000615e06272203400007ade04cb88012d375c9080305f76ca211b24c0348801c0af07cfc09802e8e83c8240fa24a13e4b0020000600700375cb492101a00eed8132e35bc0e019, 0x3003818066e64881520820dc019541fc46c2b8d72e40c6b841fb1a20a5ca3a0a6070110242020f31606172309d07022000040c0824000e94ad0220008e8731154e9978ac428c586c18f0beb695a4ade4b9780700000c, 0xae46c7f5d9add7600e0ee4013ac11000220e642b992474563158360381066c5080fe0700001b8781fc0e0000180609091073215c00833006548aa11b1fc04cb90220486491d0532b00703c83620204c000073f020ac6824, 0x78000060272424401115473215e7583c0381680e000bb35baec0ee03807000007220e642bceb03390a1e0561dc7261541f6fd5c0c6d5eafa0a85209da0a7081e000474800c903200001c2ba74b12560fc19204e00088399, 0x441cc8ee4013ac1100001801c09921220e642b8011ae0ccb9031044550138560653ac0e0191dc648ac036079908e4bf683edf877d7031b5784a8540541e05204e13a2a2829c3be270a1f887038000060d70662c66c0ef, 0x235c19921026072482d82801fc13a74b12560fc0118be0440000c00ee64b79100ae35c1985604517c13a3a2b18ae758367ed9082090a27a3f06888509cdf81380000e15c6bcb92b18ac1b3f6c841048513dae16099f027, 0x380000c00c0ae0046b833732440089693083f8104905b05015e07f0381581145f4745631588fa0a0d9fb1b251197033991022000038574e8560099f80496240a81c0000840a8150000622fcba0158b28281300003003910, 0xaceb1413800018028008339213e01000f1860584284102c0000600700235c199409205c4b90209e51a40b041c840dc2693d044000060183080442b8010668e82995811f1a53a0363645c80da48cb8c7a4819157819c97288, 0x6614e964ba01e30c6158910a00c209917e40580001802215c008333080701145f9740595e0132e209df911b17b78809800030030b88579758b0056420826443395b3a44e9c6c1f01f5c2c102d71d4b27b2fe52639d46d22, 0x500df86918d5793d86b0bd872058002b8c1c328138009b51ac4d022000030039721ae0cf210413225507601c2144f6ec33eb040700062b4740340e067872e46d015b1ad3d97101c0002b8e681c00001c06001023194b9057, 0x38470c43c3f038000060d70672416c07f02c000060110ae00419813242058a04902e25ca5cc690a604c0000c00e0600992102215c008d7067194b949002d17d1d1584e80db1581b03949c110d1b0307c138ba5fa1f9651ee, 0xae35c199402521fd5e0b1ae38b282a3a014bb9fac1f63806479df11f862ecd02d0000300381302215c008d70672e51d0532b13ad3a0360320a08d9540063bc1e09580e152b8e4263a7242741fae1578498a43174166a5f1, 0x2a0000c0070180046bd710af350088337ea06424d4a2b0a34f28321d00f18e04dc21614c5a48be22ec0a81500001c7e173be20542680000e061771f25020f00010114159a0f8320000600380c00204c0b171038052e2811, 0x1de206af83c51a794203f503212419158b1a2ecb9b1c4916140a8000ae35c1980a0a61592056601e100000d31ff5501e0000180600081302c5c40e5c50660b67962c242080b48140ae35eb881501414cd21004801000cc3c, 0x1aca3579c1fae15784984158a0567d01c4c76a15c0270583dc0a8000193e84526357007000018252af01512e63c054000010260580a9720260000380c030004098162e20442b8d7066072e29210285a41002d9e58b26a015, 0x26ec0b8cb92b09d01b09c23614c18833a980540e41f0542e40a800c84106ee02a000032a6570abc291d754a0380000c00c0ae04dd80012e45c65c8d70666794054c0225613a03613846c1062b0a71a51d0310478b26a54a, 0x4e80d84e11bc5614d1d0311ae0cc151c983edfab818dabc2926a01c0460b54682cb469e187b0c2c96e15981c0000300c02c25a1509758563c0b0000d70660f29192d4c84b8168001ae0cd983ae0780700000c022004b9057, 0x300cdd85274905002bd4c83e03dbf59f11653ec28ef4743f0b9cb904e6b05d1690380000601800e04dd80110ae0046b8332e25ca5ca3a0a71a40a81c16349c3fa4829e1b5bf01500001c0a8110025c82b8137605c65c958, 0x47414c369400ff194110d105800003818b023f06b96d0ec920055858bc344110efb1ac746955f502204dd02c0000300381876015c6b833a4e5012401cb021b47e23a0156165c8d10443bec6b1d1a557d408813740700000c, 0xfe3bc8d8bd1f13b0c68f66fc53c168000300311d3b00666b0b482d0441fc77cec6fc53c272482fd4dc1680001801cd6169474ec06b8331a271c138ba5fa6645b2806fc500c6d4e2f237801d37bea0fc1680000e15ec082c, 0x1403c7181c000061d847a8bc920d616903567c45d851de3f0b98ba04e068000188f435c19b1c6fd5eaaf98d2ce2f63bd2a07a4388686aad77200d0aa6265580d000018ec01641f03815c6ba3a0a65600ba7406c0b634bf5, 0x76015c1982d8f51780d248359480b4b7eb3e22ec28ef1f82e8b98270340000c00c83eec02b80a16e03f2f52cc58a0448a48970a34168e734967eb4567102c8c2adfd05a0000c38e2ee46c16800018ec02b81c05907c1681a, 0x2b00d93a41f02e14d1d01c76015c168326cc6469bbf27ea29820969ae16099f027bea2e81f84e04e0000600106635d6c08bb1e3bc209917e40c80001800e5012408bb0b63c778fc08209efa8998030fc5a02d0000620f81c, 0x3595e81380000e0600600102204c0a8331aeb600e3b00af07c0d23a0a65600b83604ea0047b7e34e678c685b5fa2f531ced7e4fd5d982d166fdc68979beaf581fd370340003b85205a000060070020440981506635d6c01a, 0x640000380cb023f1d80571ae0cc191c9c841049e8c806e8e8ac537322299fa9691a21394019e0b698d7eced05a2cdfb83200006003901d0e9d2c2958490bb81900000eec0008d706621420bf239246c0c8172ef17945101, 0xae09c1901939390820d8d27a3201ba3a2b14dcc8a7414cfd4b48d109ca02af85b1a498c021077ef1ac1687f1e3248651b9c20010000197fa1f40200400001198331b9001000021008010000070ae0caced8dcbc5607783a, 0x7660508d9770080000601802215c008d706604dd80155b00700d00401414c5be5ec5809e96091502e365c1e50080000380c014064618c210b624208037e413cc894004e0000380c00206ac08fc02204c0a8331aeb600e3b0, 0xff140b7cd81340b8908eea505a447a92b2e05400007186308c6d9fb12c7401d8d0260000600700800419c4e94a3840500204e1d80880015c0080100000e060008d706615c088043f02081259d006562c48ee4009003b171, 0x32006c08113425c8b88fc00805470bed8a006ac482706ebb80a8004e90a2cbc9a19609c0000c030012280197da0046b8331623b8144690281fe93c987ac32c0d00000e030008d70662c6c09a12e45c47e0040ec1b401140, 0xc84692c681100001c0c001b02044d08311f80106b819026fb628015474bb9bdbd619604c00007008006c081134235c188138a0065f69721f80540d02a04e46c7702802a0000380400235df6aeec841041b93dae006800007, 0x2809201bcf2bfa1040d00000e0647080a00430c6107610b67c208150c8054000b071e4692181500001c06011b020100083394a6842c0e10143740980001801c00d811f80106b8330225c4d08130b12a07082e05b530cf3f3, 0x2600006007008004198117324400981902afb40d2ee47409cb79210285a6060fe04004400007018044098150020cdcc910008065f681a5dc8eac0e42323030189a10551407f64a05c5a71fbd7594ae20703b04e0000c00c, 0x2201000833026ec08852702a5c407ca5026000060011ae0cc5881100804c0a8e101403e75c8a2e204c0000c00e0440200189c5c4b916f028fd4f005834210cae87e02a0000380c7325be791210281fcb48fe041031f10d9, 0x5d242791710260000c00c00e04d2414000235c198b1022011d811002a5c4b90277da6c01bb1c6fd57c2c48b2ce68421a3a8ef4aaf88b68bc1a854a00ab80b80000c1c203ea6027000030088040020ce274a501e0540000c, 0x48005c0001801801c008331ae04418827636a280bb1c0320102c1a1360922960bb1e600ef882e000140c68270000300880400235c198b10260665297106209ea60580f9958c6d7d638c14d85846cc04c0000c0020cc09940, 0x474004000070260440200106205c13bedc841041557057a160d0b05bea05c0000c030004189710220106b8331c20280799e6386908059eafb978d9b1eb0a3f03d327c1c09c000010625c4088d706606413b1b02e0b87080a, 0xc931de4069c0260005711e0260000c007018004b404206635e480b176044095911ae160ac7b3e4917d4c8d370f4fd40203f584044000ae1d40100000c0020cc0201102605e5281503203cf0399220fb40d016c846462f888, 0x2043d72f56318c05800007030108b403803204c01dd714d78490c5e4740a075c6704c4e8f2c4ca64b882b91629e0772e08a02c0000c00c0025a0d625a92005400007030108b403805f76c8d8a62d375ca214524235409bfd, 0x332be4088000424ec0e80000e060211680716aad256027406a26453182068003972440680001801801c0092b00767d75102ac1979c8d630a81ef2490931628d615f142605c00007030108b4038b3e0a00c81300775c0b2ea, 0x2f8a05c881a000084d28170000300c0fc0674deee24867d7dc0b00003001c060190025a02137e57a782cf81107004c0192bbae29af092102a0a22f0eb4752405881602f19c0d11603ae46266304c815cac56c25c0d82a07b, 0x60062480021094081acbc02cc25fd174446c2bb85c0bec2b81d000060060012d010a45cec0ae0580000c03001c0096808406408d6fb020cc6bc905b0ec08812b2222149e8d502c46df605702e8e8b6c7703404400018, 0x3c0000c00c00e044009680857f4888952400541305794ab82458eb0660d11d3ecadf1780f31c2436145f87402a0000c00c00e006fe91112a054b4042240046762fb4740d22f3b0242052480bf7ea0cc0f56f0e8c72c2826, 0x1764080192b898054ade5c8ee0a81a811000031d02d804e0a80007745609c000777b2098000180180440b23a0025a12401d02a3540f4907604423b81e00006003a4802a0dc008d50220740b23a2d0108758338240e1d8477, 0x166105d1a04c6dec0a80003001c089710025a0210eb0675bc1c029760b71240158ee0680edd7032780d63f50340000c0d52057f5c890410171c0a80000e0300c0012d01080881647407a9085794a3ac198387d809b2b65e, 0x4023cf58a69324ac1201a0000611d0012d02e80ec9985069c0e8000308e8b40420ae560a794603a00003818491615bf08f850ee2b7d81b3a16cd0a636f60680000c00e060089710025a02101a9e4ec08816f4900563ba81, 0x22384054ec0da03c00800030030038012d01080897102a5bdd80160220000380c9e40a41981600006003815474058009680849200d033adedf8a7c990ae054000180189200aa3a02c064089710025a0214f2034074b48c9, 0x145a4530bf23978b2e01d03c0003b8ad03a0000381100203036b7e57b67ca79e0032059cc80a242050b4c3c05029b2e1430340000601100e384054ec0da03c05000002060b18150000040c1150220000c00c00e00421168, 0xd99706c01d1d75788209b8981a014c670542e97ed9a09c77e85ac53872340e80057021e1f82a3a60a8000210d60a8000010221b0a7e5c1b0d980180a12c3883809a0cabf414bf705200010a1f0520000080804000006011, 0x1a86469b8282fc1386883fbea02400169242020da00901ce6cb1978bae3400182f3225121e1330fa024000070220540080c0dadf95ed9f3c00640b3990142980e9912860a00e8000400040a80c02253c0f0162e2e640508e, 0x440c8162e2e64050090ae03b2f2740343b804800018054008207225c5ccbec32246c8b56078b71d8e89b11d1308201a00006000993b6c0380001100205406007032059cc80a0dadf95e9e029f67c0d01e03a024198d7, 0xd967c179910500781192107c5a4530090000300081802a64cc8c7ac5e04c338330460000a8110180041017101597805984d2008eb18ba3be96c3033075c79d6b81e000054008180325c5ccbec0291eb48e5e0349d07701d, 0x8be3cd005800520000880c0120782b8162e2e64054f801c3af2f40c04c038000110180240f05702c5c51d0a29f1030138230000440a80c9d94851d01e0000440080702a0300b1717320280c8094740742b85d2db2e9bf2bd, 0x7605bcb89100148e814d2c7d809c0b00000e044060150020602b8097605bcb89100140985165e8f5a44070000220300a80a02ce64b880903c15c1180e052fb00a0eba58024000180020540605704d95b2f0bbd2200c3647a, 0x40e50230000382b8160460580000702205406018002025d816f2e2440053ec2363acc88bdbc408cc9c4c9478346b40b0460000381501804404bb02de02f480ba4c608d0565c0460003b830046000038110180542b809, 0x2a03004bb02de0282b80e02c09b2f01a4e83b8070000220300081802a01c1000a012ec0b785702c0751d171220039f61910d800c5e8eb23664f48c4c8cb834d60238162546b026646b5c130003ae09813000b5769c42026, 0xb3e53c0c809220ec00515806c1187583305011cbc0130463500e80000e0580701e3f009077003b120680001501801c088180020380f019012ec0b79712200280ebec4746445e86d6fcaf4f014fabc0685f09b02c00003811, 0x7d8601cd3fd24a1c1331c641c4dc975a04baacd294ef02e000038110300040a80c02c0380f019012441d800a0da05dbf14f63d5b00ec7a9758bc8106c25c644133fd02c0003ba6604c0000880100e0540b01701c07836b7e, 0x17498cef80416c0b4d43f7008000088200300540600700264c0701e032025d816f2e2440050164751e8b6cba8bc4448137e57a1b0d60238ef67cc881312a991fe833ad83580bad70260000b90d02e0000182b2e2e6450825, 0x1c200a5d0020000040601500e0240886c032fd84745fcb8df847c2877069eb7d81b3a4842d96f732bf63485e1a20380001501200407802268028000040305a00480001805408807014025d816f01c0780c81a02602cc2690, 0x2de63490889aea04c0001500801c0080c022008c882f0140643f92912a29aed9430660a0f5b9901e0000a80900801c0080c022008c882f0140645645f5dc1fdbf2bd12b67c535db2860cc141eb732038000010220543600e, 0x10e74e009ee134068001fe2d0500b4dd7bb24847e1d08ca3452dac213405c0000c02a02400804030029bf2bdb3e03c4580e474008c8819761714c981617c15c0b0000ee4c40b0000120300a8070300440088b3220bdcc8bc, 0x5a03880836850050becd2e645c880b3084c8e88510942e8e4dc7636ca6cd00b000020da1fe2d0501cda7a096e681790a02e068bc5db02888c9f0170007f8b41407369e8258a17344047e04e1a231c9f46932274028df3, 0x1c0480c02a044008180080391d0023220280cb7e57b67c0781302c5bcbc171066fb29b8570d00d85306301002cb480b000084ba00b000084040080007f8b439b4f412c808083681c48501730002c090eb066532ed808, 0x1801c008090220280c80232203805d6fb0363419812026fd5f60161a215d2782201e0080000c02a01c0080bade0cc095811f8008c880a032fd5f60d10ae1380b0000180540880700806000812732440b7dc557864c33813, 0x482406704cb1a05800007022054fc0820bb674ac00f000e64059210285a40980601c0000381102a030b780b0000440a80c0054840500000e0240a801030028011e01dd5bec09344e83f11d65e2b10a0c9d8517c00800015, 0x7600d6b784cabf7155e1932435d80bd211c35c4700bb0079700fd8c0f88002401900000822938662358348170000040100702a0240b06c0060cc090d71200d02648ab03625d80fc8cb6142cb6602c0000080200e0cc090d7, 0x13ce640b00600001c0881501805dcc8132de0189096900c00003809008060088150180080080f02d5bcbc04c76171490835abeaf0c9d7602f48470819cac33df606602405c00001030010048070220540602000403c0b178, 0x3064c0e8000300115e01a0000180780b02c5c4198d702605d40013000018078141d604c0b01250035c0b8190000084801700000409012000054048072f00580000202a032960130000300a81100e0040480f00c0508d96f, 0x8628140000180080a8bb04e00001b66be80980000a1c2095f602604a0000102904c00002001031a5c128000180540118804800009067024000103230460000207f044000060020120547981f0000540480126807800001, 0x9807eb8d5f04408c090bf0498401282604e33c02d80b2d8082236a050cd01481005457596a4bb860800280000208015820000e94d882b00001efa82a000054048100200000802a020001650df8cc0a8000150131f014800, 0x140700601e040098227617140a01fb0009c0c81a03a11c0900600001c4a81900000436013000010048ac020000048158f403c0000902b17c0300001c0140280000c03c0c81376171490835034074b488f23e0280f0e1, 0x3e5613a04901001006c391ac010000029ec0340000401a01000001008020040000052280f80063aec2e2921034074b481206611c0f59f63604800007ade078000064740400000c02a6440780000e0bc0500001438403006, 0x1160340001863c0200000e00c0418e9a402405800a74b3f978ac31b03a010045851f800400007b020200001817c0100000e00c0100901606602cb89a463b8adf60570020040000108c0040000601c0400901606602cb8b1d, 0x7c4060338010000240881c0300000800600a03ab8d5f0460880e81a01a3c80256c08b07ca081e03048402000012044160180000180500f0035c4110d203a0693a24f08a02006812000014068121c2034000110e604800009, 0xe0000300e00204c01b1d11f0a1279210b669c0200b02d970b8afd06635efa00502e5e42b80c00a00001011019538060000221780280001206c0200000c0140700a01e004695710340740962b1ce01047921016058b8833, 0xb0a0680e80800600c0000100c0424a84506c00c000010200380181301ad9b2e0190040100281400400004bfb00a000048158ca01000002008008000217b60100000600200c0980501ad9b2e00407201ec5b1b00200003d89, 0xe006ce80100000c1980300001c00d9e0100000100685001c000031ae0140000301c058018000085c40200000602c0200000648401800004018478030000040300201403c01e5eb8a9d2cf0360178acaa80200000401173, 0x200501000c008025740040000200ca0001000]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 11 11 2047 63 5507 92 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 1755936 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1755936 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1755936 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
