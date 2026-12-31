import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 1581345) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 628384) = true := by decide
private def ptags_0 : List Nat := [0x3604b0007104b0003904b0003304b, 0x3914b0007404b0007204b0005604b, 0x1f0630007414b0003614b0004e14b, 0x516710005d4710005147100007c063, 0x5a27100059c7100051c7100059a710, 0x5a671000526710005e471000564710, 0x51681000514810005ea71000568710, 0x5208100059c8100051c8100059a810, 0x5e481000564810005e2810005a2810, 0x5ea81000568810005a681000526810, 0x564910005a29100059a910004d6910, 0x568910005a691000526910005e4910, 0x526b1000568a1000526a10005ea910, 0x568c1000526c1000564c1000568b10, 0x568f1000526f1000568e1000564e10, 0x514618005eb2100056901000527010, 0x45c618005da618005d661800516618, 0x564618005e2618005a261800460618, 0x568618005a661800526618005e4618, 0x45c8180045681800454818005ea618, 0x5a2818004608180045e8180051c818, 0x526818005e481800564818005e2818, 0x454918005ea81800568818005a6818, 0x45e9180045c9180055a91800456918, 0x564918005e2918005a291800460918, 0x568918005a691800526918005e4918, 0x526a18005e2a1800456a18005ea918, 0x526b18005e2b18005eaa1800568a18, 0x526c1800564c18005dac1800568b18, 0x5e2d18005ded18005eac1800568c18, 0x5e2e1800460e18005ead1800526d18, 0x526f18005e2f18005eae1800568e18, 0x56901800527018005e3018005eaf18, 0x3da52000494520005eb218005eb018, 0x5a2520004de520004da5200049a520, 0x526520005e452000564520005e2520, 0x454720005ea52000568520005a6520, 0x45c7200051a7200049a72000456720, 0x5e4720005e2720005a27200045e720, 0x5ea72000568720005a672000526720, 0x45c9200055a9200045692000454920, 0x5a2920004609200055e9200045e920, 0x526920005e492000564920005e2920, 0x456a20005ea92000568920005a6920, 0x568a20005a6a2000526a20005a2a20, 0x564c2000568b2000526b20005a2b20, 0x564d20005a2d2000568c2000526c20, 0x5a2e2000568d20005a6d2000526d20, 0x5a2f2000460f2000568e2000564e20, 0x527020005a302000568f2000526f20, 0x5d6628005eb22000569020005a7020, 0x5a2628005de628005dc628004da628, 0x526628005e462800564628005e2628, 0x494828005ea62800568628005a6628, 0x5a2828004de8280049c82800496828, 0x526828005e482800564828005e2828, 0x564a28005ea82800568828005a6828, 0x5e4d28005ded28005e4b28005e4a28, 0x5eb228005e4f28005e0f2800564e28, 0x51c730005da7300051673000454730, 0x564730005e2730005a27300051e730, 0x568730005a673000526730005e4730, 0x526a30005a2a3000516a30005ea730, 0x5a2d3000526c3000526b30005a2b30, 0x526e30005a2e30005a6d3000526d30, 0x527030005a303000526f30005a2f30, 0x5e2a38005a2a3800456a38005eb230, 0x5a2b38005eaa3800568a38005e4a38, 0x59ed38005eac3800568b38005e2b38, 0x5ead38005e4d38005e2d38005a2d38, 0x5e4e38005e2e38005a2e3800460e38, 0x5e2f38005a2f3800460f3800568e38, 0x5e5038005e3038005a3038005e4f38, 0x456a40005eb238005eb03800569038, 0x5a6a4000526a40005e2a40005a2a40, 0x5a6b4000526b40005e2b40005a2b40, 0x5a2d400059ed4000526c40005e4c40, 0x5a6d4000526d40005e4d40005e2d40, 0x526e40005e2e40005a2e4000460e40, 0x5e2f40005a2f4000460f40005a6e40, 0x527040005e3040005a304000526f40, 0x5e2a48005a2a4800456a48005eb240, 0x5a2d48005dac48005e2b48005a2b48, 0x5a2e4800460e48005e4d48005e2d48, 0x5e2f48005a2f4800460f48005e2e48, 0x5a2b50005eb248005e3048005a3048, 0x526b50005e4b5000564b50005e2b50, 0x5eb250005eab5000568b50005a6b50, 0x564d60005e2d60005a2d60005eb258, 0x568d60005a6d6000526d60005e4d60, 0x564e60005e2e60005a2e60005ead60, 0x568e60005a6e6000526e60005e4e60, 0x5e2f68005a2f68005eb260005eae60, 0x5a6f6800526f68005e4f6800564f68, 0x5a3070005eb268005eaf6800568f68, 0x527070005e507000565070005e3070, 0x5eb270005eb07000569070005a7070, 0x5e507800565078005e3078005a3078, 0x5eb07800569078005a707800527078, 0x910620108906201005eb280005eb278, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xb5462010b5062010bcc62010b486201, 0xa9882010a1882010998820109188201, 0xbcc82010b4882010b9882010b188201, 0xbd882010b5482010bd082010b508201, 0xac4a2010a44a20109c4a2010944a201, 0xbd0a2010b50a2010bcca2010b48a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xbccc2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010b54c2010bd0c201, 0x9c883010bda82010b5242010ace2201, 0xbd083010b5083010bcc83010b488301, 0x99ca301091ca3010bd883010b548301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b50a3010bcca3010b48a301, 0x9c4e3010944e3010bd8a3010b54a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xbd0e3010bcce3010acce3010b48e301, 0xa4a230109ca23010bd8e3010b54e301, 0x920c4010bda83010b5243010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbccc4010accc4010b48c4010ba0c401, 0xbd8c4010b54c4010bd0c4010b50c401, 0xacd04010b4904010a49040109c90401, 0xbd904010b5504010bd104010bcd0401, 0x924e50108a4e5010bda84010b524401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb48e5010a48e50109c8e5010ba4e501, 0xb54e5010bd0e5010bcce5010acce501, 0xac525010a45250109c525010bd8e501, 0xb5125010bcd25010acd25010b492501, 0x9ca25010bd925010b5525010bd12501, 0xbda85010b5245010ace25010a4a2501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c906010ac506010a45060109c50601, 0xbd106010bcd06010acd06010a490601, 0x9c52601094526010bd906010b550601, 0xa49260109c926010ac526010a452601, 0xbd126010b5126010bcd26010b492601, 0xa4a260109ca26010bd926010b552601, 0x8a507010bda86010b5246010ace2601, 0xaa507010a25070109a5070109250701, 0xa45070109c507010ba507010b250701, 0xb4907010a49070109c907010ac50701, 0xbd107010b5107010bcd07010acd0701, 0xac527010a4527010bd907010b550701, 0xbcd27010acd27010b4927010a492701, 0xbd927010b5527010bd127010b512701, 0xb5247010ace27010a4a270109ca2701, 0xac528010a45280109c528010bda8701, 0xbcd28010acd28010a49280109c92801, 0xbd928010b5528010bd128010b512801, 0xb5248010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bda8801, 0x6a88311062883110bda89010b524901, 0x62c83110828831107a8831107288311, 0x8308311082c831107ac831106ac8311, 0xb3d431109b943110735431106aca311, 0xbb54411072cc41106acc41109c14311, 0xbb964110bb564110bb164110bb94411, 0xb3d44190bb944190b3944190b314419, 0xb3d64190bb964190b3964190b414419, 0x6a8e5190b3dc4190b41a4190b416419, 0xbb9451907ace519072ce51907a8e519, 0x73547190b3147190b4165190b396519, 0x9b9471907b947190b35471909b54719, 0x73567190b41471909c1471909bd4719, 0x9bd671909b9671907b9671909b56719, 0x6a90621062906210b41671909c16719, 0x6ad06210829062107a9062107290621, 0x7350621082d062107ad0621072d0621, 0xb3966210bb9462107b9062108350621, 0xbbd48210bb54821073548210bc16621, 0xbbd68210bb568210ab568210bc14821, 0xabd47290ab5472907ad272906ad2729, 0x82928310ab9a7290abd67290ab56729, 0xab5483107b9283107ad2831072d2831, 0x729283906a92839093dc9310ab56831, 0x72d283906ad28390829283907a92839, 0x835283907352839082d283907ad2839, 0xab54839083548390735483907b92839, 0x7b968390ab568390835683907356839, 0xb354939073549390ab9a8390ac16839, 0x7b9693908356939073569390b414939, 0xbb549410ab149410b39a9390b416939, 0xbbd69410bb96941073569410bb94941, 0x429020003a9020ab9a9410bc16941, 0x3b1020006a902000629020005a902, 0x631020005b1020004b10200043102, 0x539020004b902000439020006b102, 0x421820003a1820006c9020005b902, 0x621820005a182000521820004a182, 0x4b182000431820003b1820006a182, 0x439820006b182000631820005b182, 0x641820005b982000539820004b982, 0x42a020006e182000659820006c982, 0x642020006aa0200062a020005aa02, 0x642820006e20200065a020006ca02, 0x6e28200065a820006ca820005ca82, 0x6e30200065b020006cb0200064302, 0x654020005cb82000543820004c382, 0x5a90a0004290a0003a90a0006e502, 0x4310a0003b10a0006a90a0006290a, 0x6b10a0006310a0005b10a0004b10a, 0x6590a0006c90a0005b90a0005390a, 0x4a18a0004218a0003a18a0006e10a, 0x6a18a0006218a0005a18a0005218a, 0x6318a0005b18a0004b18a0004318a, 0x6598a0006c98a0005b98a0006b18a, 0x6aa0a00062a0a0005aa0a00042a0a, 0x6e20a00065a0a0006ca0a0006420a, 0x6e28a00065a8a0006ca8a0005ca8a, 0x6e30a00065b0a0006cb0a0005cb0a, 0x6540a0005cb8a0005438a0004c38a, 0x5ba9200053a9200043a920006e50a, 0x53b1200043b120006ca9200064292, 0x4c3920006d3120006cb120005bb12, 0x43a1a0006e5120005cb9200054392, 0x6ca1a0006421a0005ba1a0004ba1a, 0x4bb1a0006e21a00065a1a0006521a, 0x65b1a0006cb1a0005bb1a00053b1a, 0x5cb9a0005439a0004c39a0006e31a, 0x4c2a20005baa20006e51a0006541a, 0x65aa20006caa2000642a2000542a2, 0x65422000543a20004c3a20006e2a2, 0x5cbaa000543aa0004c3aa0006e522, 0x543b20004c3b20006e52a0006542a, 0x40006e532000654320005cbb2, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x68400000674000005fc000005ec, 0x774000006c4000006bc0000069c, 0x7ac000007a40000079400000784, 0x8a40000089c00000894000007bc, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x9a400000994000009140000090c, 0xac400000abc00000ab4000009ac, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xbec00000bdc00000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe6c00000e6400000e5c00000e4c, 0xef400000e9400000e8c00000e7c, 0xf1400000f0c00000f0400000efc, 0xf4c00000f3c00000f3400000f1c, 0xf8400000f7c00000f6400000f54, 0xfbc00000fac00000fa400000f9c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x112c000011140000110400001054, 0x1154000011440000113c00001134, 0x117c0000116c000011640000115c, 0x123c000012240000119400001184, 0x1554000015440000132400001244, 0x159400001584000015640000155c, 0x188c0000188400001764000015a4, 0x19a4000019940000198c00001984, 0x19c4000019bc000019b4000019ac, 0x2424000019e4000019dc000019d4, 0x243c0000242c]
private def c_0_0 : List Nat := [0x63dd845200063df545100063dd7c5000112dd6bae89e0022599689c00225bf189a001d63d07e0fea25c4c3361182a06244d12c003bd7a112dde0d03531300018f118ef0003a077863cc78007c6fc1fd0140420ad24c4b, 0x2808415a490280022599689f14a284560007a4f38868aa0013b2782af150003ef412885f70d135514c0024a412375f780031e235f700031e26df6800488fa5f6000896fedf7be6406ff227be98a1146293ec762fb5f73e9, 0x37c6a0e28473d0eb5d719675e345d83b11e682434a250b61693aa543fc27c0ba0741c948490e1440718003ac7a011c15800758658f49a004e050cf83f046160dc2717dc374f88d137a1291fa41212084001c438cf8df83fa, 0x7fb001ff3ff804000c7bac77afe9f50a98ae001d03a1744e8dd204774c89c2abf07f0ea1f5bf97ccfa9f43ea00063c4304d0566f823bad75c674cb3af776235d83b176426dda209152ed9dd3b87c6000c79953542182682b, 0x7848f83145a000e81d0ba2746e904604608ee98f823e0a8189223a88b2001d03a174418dfd3fb810ff1fec09804ff82a3ff801004aba14746230681f08b000201c01802000e19c48029d93b82e802001d0409815031fdc02, 0x368efde03c18b4f59eb8540aa9293809b0c4801fdc08428269fec02420ff893bff4c90000cc013880b0e20007411622cbbd77c6d10f3bf780f062d3d67ae1502aa754949c04d862400850489fd1c06cd098308b000023047, 0xaaffe004012ae1950a3a308e7c4559c9118268e988c000e81d0ba238818dfd3fb810ff1fec09804ff82a0557ff00200957428e8c23047464710003a0742e88e23a374811823ba644e8f82a862488ea0e20008b0e81debbe, 0x8b6eb5d71968b8ebdd8bb07f4000c7bfa3d0eb5d705a75e99dd83b6764ed22e0000b6824464098b2168710253a29480bc5b0009513a81741c94a2c459000150130e1337160001c4740e85d10637f4fee043fc7fb026013fe, 0x4121a454a787840b9202131acf180018f77cefde03c132c218cb9cf7908746b3c37ac901eb8f40aa89d180691c4921e300031ef09e1bc678af0c0018f350fe84689377a6d1fd00031e21904869152895fd40846c9e0e282e, 0x63dfd3e310c715e308d4121a454bfb8109e1ed02e8b916d218d04223c9d8bfc760eb5d73af78c0010486910c130f51e838916c6b24841e3e22d8007ac8851abd80987a22e00031e715fd3e377c6d1dfbc0782f18690ec, 0x44e8f07182e490970340173c82340018f786f1de23c575e000c7be38aef184dbbf7ccef9ed2447ceed9d6bae75eec1d8bb376a9100018f8ae26ddfbbe10c2a5f522775aeb8ce9db0b6ebddd92749aec1dcbb176eecddabda, 0x63dd13a100063dd09c6000eb0cb0210b4664e89e804e1584308d38a760128177dc9c5270dd4a47c47a8161a26ec1080031e7192219c11aef5df1b438aefde00931d826de09a843a6c46b8d6790f0d2004839e3d1d78a9, 0x7ceef0683e83e11446e3eb488000c7bbf056000109c6742168cc82711a088ec2440b67c41584709a6f811000744eb06e822760714128220009c539945760000113f0044001d1bee1a27c5d600077ae89d1000368874763a2, 0x811009fe3fd812fb5e29d47fef1a008653200b4dc02578ef1c001f144e2a457bfb4f0ff0173ed40c9480bbc700063e003c600063dff3c500063c548a9000880e33a14886f9d190943a378471ec788000239d41e60adf33be, 0x1228060000005a55cc82787560b9d5213752e8dd23a6800000113bc1b8fe9ff0003e0514719fb440fe8c988e43a341e83fe340fe8003d07ac38ce33d7742155d199c43a0a0471937fc00014027370fe8001f144e32c54bfb, 0x4921522f1e505c49d0324e02f16c0026948c55c0ba644be49e2f00031e26a2e80031e2a22e000042154113fa39c1522d8004408641723a42e354489f88ae001101c6742fee044027f8ff5e2bff78d0060021905c9e10b8ae, 0x78809c0a1b807e6e0000223266691002138ce84e2bc478f000d9ba3778341ff3fa352ec0133c40000841119338a669e23c728a88012bb00aa671ff3be43a0ac471f980116e00000042095d80553a8514113ed8af16e2e45d, 0x11e351e41bd786f10001ae32a2402a9fd370000c7bc0044000109c6742088dc3c478eef5f83ac1ba084001b8042719d08270286cc1fba37dc344d53c7000668c9bc4126f10000ec1c6874f8ba31a2f10002208986e0dc000, 0x38e6e1e209034e351ff19202a168e93fe00112d11bbe056fb4113c14e20fd2282c42893854a4a0aafc0de1c0786fe9e43fe00063cca99c13634c47a4a3d837dfd000030f1d303f0000e80310a805e651e3800896050fc9ed, 0x758e906eba67f0fadd43f98a2f99f43ac00009c0a03f046ff9f7400354346261c6742ff80044b37a67c2d1e90b012916241213130003a37dc344d540000112dff1967fc00225bbe056089e082702808c108e243c3813883f, 0x1e4060d4c5e00112c431c537c1212023f3767b1110d48007590b86705c9ea2d800896084713fe334714da05a7dceb0cf9e804a159388dd3e2344df1093767b1114000c8929038f97fc000168ab0ca65600000896719d0ba3, 0x303e13244c000671d8bb2768ed9dbbb977619504bed1e66aa30000896eb5d74508a4ff8108e23347142d19f3d00942b0864e27acea45b762ec9f68f3768eda2f12740e1913482e4f3170179f83723422f80049c05d3245d, 0x44e155d80a83a67647909a10c7e0ea9c913623d0489b000e8070c5f47c7c0540a80003c86aa49474f1ce19c007f17c0044b7fc084713ad75d1422945f04e050cf83f046168e39e93a41600aa7148a93a301bd898128e0241, 0xb219d133a600112ce33a1746118e2a7149c150f8250778060dcba600112cf822646517079be77cc8c80044b38ce85d1ba474cfe1f5ba87f3145f33e87480001383f0287100008c7d4ef5d03be77ef01e0a1e36871023bc2, 0x5609ce20e00286701188c4e2824dc3ed0b400225bfe04238a261c6742e8c4d99c3a8710cd1c50b47ac233a40a87c113232779170a2bfb74cff00a45d04b179081270b4000e33a174626cea19c02c1192282d74c380eb217, 0x3866b01fa7100112ccb1b443d160e19ac07e7100026c3fa2b0dc0008966582abbe056089e088c0c6fee04402784ff5e2bff78d004aba361ac901181091c400010a754e85142d00004216810800896389ff05a77c658da21e, 0x77c0accb0554ea3892526e44efb4799fe370e99d409043c871de8ec1c40010ba6e158ef40044b32c71138ba88b085dd4000896658760d7362870df03f8b06b1d40008962b0e227105c0980a1bd38e3581f9be74c002259c5, 0x368248c99a81a4120d89cf02cf00001ed394129df800896ef815822782084a2ba67507f4f6bed4949492a0a91ec05de11bd750002259960b40862c3a8438ea0001451bc9d50f05404c384cdba800112ce29c3046e980044b, 0x780001f581503273cf202744a130242407fc0000c81504609d27827000921038e37d6002259eb77c0adf69d43cc23e2ea1c3283500c22448c78c333e800112dd40211c46582d0543d6ef81599539c7f5dfc5d0508b4f71e6, 0x1a6764e086804e81de2000896085123be056fb4113c1786ebcde8a904e0c1253eb78800225ba8042388cb05a0a87addf02b044f04fc9ed780fb465be83a8798d91c538664447c5d788351e41cd448f0dd78680ccff854a6c, 0x39c2490e2128ba3787645c42efa0d401a06297ce20008960847119532c7f8f71450509d0fd1c53691606b21c350239ff0001ac34916be800112de03a8042388cb05a0a87acd91c5386699388e11a80fced22d448f11e40ec, 0x3e66a01401a3e27f879bbd0628d92fc5c7500004908e3f47cc0044b042388cb05a0a87addf02b750f01e20268b06510f21c8ba3b1f41e63acfb4e23fe0cc249121f30947100044b77c0adf6a717fc0847119532c150e2458, 0x3a879a2e9947806c8e29c374c2401f9ee3f46882508f378f21e18e200112ddf02b7da7502d02104c061232523c60bc331451c69a93d157152851e0000896710cb05a0a8084713be056654e745d3cc74c48a1e438378763e8, 0x7fc0022585a042ef8cb02b1c4fc5fc2727e4fe4a29c43e27f8798474a8751d43c40b2729f40901c40010f21c1d8fa0001fd4a4275e20003cc73a2eba8000fb454a4a38800225bbe056089e09960b4084710543d6711d43ed, 0x112cdf10909a900cd0d68c20022585a042751f73ac32aff81344c341145391450ac7c4f40d137c8a82645f00112df70dc1ba6e4f88d71a26fa2880032aff82d02107e0a00a25403205d319e375016626000896714e183f, 0x4a87c63227274808c0a19d032218249d23766fc6f0d036b188000dc3361502c9e93ce21a320000b4084a28284e43706e9ba8c6002258e20b4086311f128a16d391a034815231000897184239a010c134f39c20b2340cdc62, 0x3aa7f8481b61a234cde2400947cc0044b1c416810ba64e4371ff271386714cf0593a6764ea8ec3e66d8e68908ba6b8ef0273e6002258477a4f463300031ef49e90000921951146500063dea3d400112c7145f0b408631463, 0x3dc8c0e08301201553c1913d0199da0008969c9db3d57a8716333ad75c678f44508a4ec8de04a45a890de9090608d9da000762ec9da3b200112c7145f7aa16810c6204c9c5d33fe4e46a86e3d47df196331e83ce7cc2c85b, 0x15318832886810168109c5386e99ff1b6807195228e18047000aa1133c350e91de8ba164f709239b19c0044b1c416810bb404d191393a44ce7a0f399d0cc16411a783481a631000896388109c574cff8db2727687006a224, 0x33a6822803f8c714a3046236ced0de0a90946b0f70908c40000c24605e1990d2241ac12920c62000929f7bb08be002258e20b517cf9bee4122a6310860ca9d93bc6704c0ba3201438ee901f9a03e6002258e28be7cdf7209, 0x1c47ce2f85a042194abc624a519df70a9156ed13c1908d00b4f41e78d21986e2678c4001088183751a4003a40aa1506e2523a666c0c468000950ff3c48ce002258e23e717cab8650b40842dbb01ba1546e21175aeb8f41e7, 0x11b534c6a28a92a370008960bd3c82e0cc67e3680004318d2a25202e050e383f8d8002259a07481542a0dc4a474cd20188d6002310e23e717c54a777dd1a82d3b48d07a0f386676800010a694ec51454a543fcf1235000, 0x3e717c2d0218c51a9da1450b6ec06e85548a9aa340dc3d2680e1bfe36c844330153d0748ef4658ba7006a1ee486248259cd768002310e23e717c10c677dced04346874cff8db4653808c06a3b400016a3446b3d31b237468, 0x15a6b4d6800896671ff02e02867c16866436728eb0ad12080a31000896ed1ff1e83ce6740b02d49e938eda1b02e19d1184a0966f5218f38be001ff2454d49a40b02e028ed0000e20427cdda1d47dd19dd80dd3e6002258e2, 0x350ec47989248685825890394730000d43ac858250d63986a0491cc00112cd019c768191ff1da8c491d121ad02805e2da4e762ec893bb640e358d40924051762e2088d4000ce3fe3b405816a4e43605c7b02f0ce7b4eb090, 0x343e4df20d00027523a641582780c2233523de350008960587a9bb8be002259f31c4168109457603706e99c3b40a02a1a075aeba284528be731f6bb137d16ccf9bd0987300044b338ed0d01da0c91a9119cc45a7b8241be, 0x768370ed05475aeba2845235a0b40a46b3e31b8dd8f549e9380b9ad000ec479c6e000fb454bb1766ed9dac6b000671da3fe4dc9b01701402c6b5279ad00112ce61f31c4085f71953e27f8febfe1a22422fc6a49c8286f20d, 0x3b4f49d6bae07e680df0560987a1d6800896674dd8561ea6810201a06237903bae00112de88e27aaf51e91f32ae0b4ce9bb0ac424d03ad48206825a0747a24a2e1f775a001db236764eb40044b338ff8e61f31c416810a72, 0x3eefb5258dc7a91aced3d24d886c339e93ce158d6800452931258f6496002259ad338730f98e20427c4ff1fd120ef4eb3ad7488851484a3d07ac2b04b340068189d21ac2491e9f78b87dc0044b7a2670f98e27aa1686e3d4, 0x3dc890ce3fe3e63882d1f73fafb525a6202e6f5d8c528a113dd2054488769d68004c698493a4b0002b2352463ee0007105a35b14a2844f748150ed0dc35a000e61f335aec6373ed3e26b40044b35a730f98e27aa16810bd1, 0x3ce129d70008dc11e2944f8a0eb40044b3e289df68a97cc961f38693bc960002301ea902370478a513e2820d000719d09cc0007cc71021398834ce1ad460eb47ac5f4851b8684523b51402344f35a002259cc042834d6a30, 0x2128b00044b35a7cc7105a04249d069450b6ec02a9a03bc3706e8288c6fb4d50f575a8b51f8d475c6da32a1b42e0bd068008967cc939ad1c4f5410a0d4b03d5d6a3f8c26ec11a723d8f504e4663fceba32a6e370834001e8, 0x32734e08671ec88ce0800896050e181776000010945046960f8a27028065f6c6b498960000e2746731069ad3e71851622c00112c10a2c0466ecce84945800225a4e49e8b07b1ee45a6f44e84902e76d38bed45800116241, 0x45800225ba47d418c2abfb3e2ff1f6a0d00112cd68e2042e8ce622c3826804305b3d079d17a300947040022c1c4e8ce644f8a1149069ad3e616810a584e4939278dc7600fcd53ee7db1add99db436ed4433b63d277a2e0a0, 0x42ec5d93ed3e2515390dc76c374ed059394758482028b91750420d00112cf98e241b13e28452762fb4d51f10b60a0d01c10007cc711ad382eb506c4f459142293b17da6a8f882835a002258213402182d9e83ce8bd1804a, 0x8966f8dcc5b1ac6f52c0001c4705d19cc35a169d302641a164cd9947788b0001e93ce159068008967cc7105a382eb468c6e8a514227ba40a8910ed1c10003882d1c141b14a2844f758e902a0dc3b4704001c135a7cc7105a, 0x76a9c5db3ee8d71710dbb300112ce09ad1c41686e25b7dc655ff0268a20fcdd9b51a696c0044b1c4705d19cc35a7cc2d021338769ff45f0b2098f49e73ac15927a450c89600d03f376ec0849dc4b6905f6c621a88912d800, 0x1a83dd21a5b00112c7105a0428b1390dc382e8ce61ad3e696e320267fc678de0593a6ecdda1b67dc374ff22d10c764e689245a000eabae1a68b5168001a87b9168900923d5389db7daed0003a339913e284528ba92dd989e, 0x7bc2acabbe17568511b1901a4f88e08001c41686e2207dc374f89ad000168108e23e66b4e0ba339913e284524589c86e22d4b6098cd8593d279dd9c631ba960710003e289e35bb300112dff19e3806a82cbee7da74cdb24b, 0x48a05c16a4e433160172053e6002259eb77c0ac711b3042fb4ea1e61c6e8a2e828328f00e19c034409c251d27d6890340e300112ddf02b044f04cb1cc3e289ce23fb810f09fec027ace95e2bd874effdee3a978cf75d5401, 0x563890e9c10aa38ce745d3a66a9ff3a83d6514d982105c8b102a12761171279273ca97c341f30006a9ff05439c7ae2c09177e88d218d5458002258e235a874e085a32c1502a8e33540a1d13fe77c0add41453660840b24f, 0x4f29e8aba5f0343e4df1f300018c2aa6e35a0007105a1b8eb1101a800112c7105a0426b5df19643a0ac2a1c128a154719aa39c0a22eba23687cd032194269a91245c2ae97c7c1a811c27cfd0e300112cf985a35a6582a3be, 0x89638c712204886a1df02b0506cd0e8217da751048551522322cc081bc714e1c0206100d1b0ab2127b0fd0008961682a0e31c4085df21d4260acd69f37da710549d47f4e8814028000738f9c5d3e6002259ce32aea22e0f3, 0x39c655d445d7fd17c1726402e91902c583f4002258e3350388d9828440911169fa43a168108553fc18d1b1b81c28b40019643c6c87621705cf1d3d23600112deb3d87b8f75ef3e1458424df2360608b40044b376f8916000, 0x43e38d100d31a29011fbae3763b06ebfe07e0b8d01b90ac098f62224d9000d400089638c7105a0a86a1df21d3660a0159fa7443b06983040e09cdd9a51e611c47ba8050002259a877c0ac140e23661682a0e3440910fd22d, 0x1a63452023f75c6edf70211ba7f81399936e128cf20d04c7b1111b880009c0044b1c4168141961b887c71a201a63452023f75c6ec763ee3506542d88604e74813800896eb0d005b3e2344269be0b6002258e20b40a0cb0dc, 0x1ba34469a4047e6edd70274309b82d9993511441183f8ca6541380005e099231a800112c1082832c3882d0dc44037413a6e43e38c698d14808fdd73ee74cffa3299533200123a241ec16c0044b1c4168141961b887c71a20, 0x37238c170304f018a2e20d35216425a231c60022582104e9c8118e240c99c0c8623a46742b0e300112c108274e4515fc3f11c4e91f93f977c874158de3886d04d9f11e71323382800112c7105a04238c141961b88810fbee, 0x4c87122e9b040e0022582104e9c81420d32cef0d49941a012d149fa00066cca3bc332002258277f038dfc8628b86507180089638c108274e4168cb20d7786a4ca0590ce12d118e300008413a7274c3882d22043e6dccd8ec, 0x41a659d30e20b438ccc8593f4378dba184cc0b86f0001c4378fd22043e6e4760de00112c108274e40a10699674c514710238d86742b2073a47786f1c443e7c5de0f33526511484b1bc000108274e408c0a14503206893a4c, 0xb43781302832d13e2845228a6802b0e21c66de374673a8f8c7100004209d393a60b43781302828a8c117bae36e0022582832c08413a7228afb8689f11c6000108274e4e982d0de04c0a11522975c3880044b04209d39028, 0xb43781319689f1422920d28a7c4ff1fd8cf1b9152293761282490936e3d4f59f78d412d371a80628f4a280032a6a8249b700008413a721c408c0a3a60b43781314503293123a547da49cff1fd3ee38c0044b04209d393a6, 0x1bc8686e0e2000085378de000995321270b40022599d0ac00010a6805000010a4804e00010a25046002258210b409d393a60506586f0261c408cce8561c6778a2bee7da75104c680ca0840044b05008413a721c408cceba6, 0xcc7dcf403036e0a119bd476c34503a0d0003cdd91d48ad19903800896f54fd00089667cfb80002838c1714500112ce18e3001139f719c8aafb1f6c538a9158559570ca08c138283d015a3006646a3e02d20f8ba358e4867, 0x38a64c3404d3c8654f5a2d47a7762f85408c8c8dc0004969884ea3d0003ce2fa648ba0607b9a945a002258300626543486332d13cf499f8a012a291bd4851b9d88f24ca8a40026b4d855d0c0004ec9ddf644e3f46a8cac55, 0x13a96c000213707f4f8a73452654f5a4f4b6002258213e21510023237d17c7ca3d4ab1752780008c8c919000896084e61c508ee8cdf4611f26cd0325102e8a4000218967f4f8a733702b135a184469193b0ae13a7bc84a29, 0x4be8a4caa4f39c999de09177c6d1f402b4887ccdf235426358f980039c74c4f45d4c698493a6600112ccb44f3411422946e37c424262404be0022582138a7f4f8a5b32d13cd019f8a02362946e37d17c848f947a8fd28a2d, 0x44a55c34a593a405527800212135201f23a4eba000154b293c00021360650d48310a83dd12c4f2131411fc521e4ec51480004312cdc1fd4e6714f9bc44ca9490309e030800d78923686e46e1f3000086259b83fa7c539a5b, 0x3de9980002144a9207ca5b0000844ea5113e3e4f7a4f000084f99b83fa7c539a4a7889952920613c2410022945200225a2932c6c82a0183288a40044b04281914818386ff8db1951a2eb0de0f749e35c491ef45200010a4f, 0x40c9cd2c9271ea9451c26745c7bc4921e3a4371083a6352061ff19832a19c250863d48b80025145c3ddd300024e358e904d098654f5c5f0a83cceea670008192da662ae9653300004249c7aa482ae0c51c1950d2748490d6, 0x75b1991fa404528b80024b3bc3d8431dd3ce12914800042861362761527cc001f13fa6e0f9a2949e9991727a4d82b4dc00004312d001f145296cf99b83fa9cd030904cc9e93622e05870c179940a819cce9e90c88b800021, 0x56f9925bbe7aafb9ea22e47a988fe1ed4cc3d84f8ae4329e8491d24cf199f399c78eff9da00089698815bbe49713cedc5010d148ce46e7fc6f40ba670000844e9fc13e2bd2426600112df682b77cfb89389c1ea6940b19c, 0x34a1300a9a076800010c4b3707cdda24a4a42a5333fb4caed512a4821295cfe1ed1963dcd29f2485175313fc02a774d004c4ae000548ac13c95d3b8ab3e43dc7923f4ae000108a92ae2bd3b9fc158ed40044b0429cdf6a5b, 0x76a921333ed14049cfe23d37000010c4b3707cd2ba2776a921128a97f68bd292664ca3dd21bb4158279031a9120060d93fe7dc6d93300004312c7b9fc196ed22e9a9030ff8c884a3a2350db1b27dced00044b4c4ff07a1dd, 0x4069492b8f64cc69d240172ae7153b83045e002258f634e0640b9c54cc00132a571eefb921be83823510ea57000995078f78ba90cd48d40306d92b80036cff8db000896fedf6bb3406ff22944f8a080c000213707cd2ba27, 0x7aaf52334567648fd2023375c1951780004312cea225212920cb21408e8fd202661ac83d07800042895f70d7428ecc000218962a5f4bb6810fecab8af3de42519bb28ad009fec0178af19ffa5700008625a73152fa4dc22f, 0x56fa5df3d57dcf51172624527bc65a018b8ef10d9f300112d25bb02128a4ce3fe07e05cc91a74be3d9e3a3f436911148008963e48482b77ceb5f523f4808a51480004312cdc273152ed9f4a2f7da9492ba25212eccea20f, 0x112d2d9574529250425a778244939967d0151221e58be1a4caa6c00112cf99fd370808f8a4a4d82b53d229410ef048996364fa10f24405c6f40a1ae3660fc6b1be45e0022e89e4968a40044b0426e1399f345e92913bed, 0x76415cf9a33092860001b87fc700db0d41c08c0f980004312d399b83e67c5011fd45e9b12909e4caec10c208778244cb1b27d09100b9d435c6ce3083f370000109f33fa6e1010ad8b88613b21800096caba6c15b1713b26c, 0x7baf81efa30000fb52d9aa430000711958aa9dd3b20d0cc8bcfb82e41a001f644e7dafba2999c8a9154712770cc514fba1805c8bc71000896715178008ad1393ba7641afb8ce4550cc7dcf403005c09c14015032ed9229d1, 0x28b1513c45375aed416030028514003b3768135da8008966f9da000896681d98008ab138331453ee7a0173b345e5140003f0581950c3ef4a40a1d98007de82522a52000fb8d52301a291400021896e91eb22b7b2425eda2c, 0x44a7bcdf08e058eacc81b7000159df84928a002270e23546550694577b14dd69b776a3880020d1c4654d53ec89c861d682c0acefcdb9b700112cddbbf001158ab8650460a084bb67648d51fbae77a001068e232a6a9f644e, 0x3271506800440838703bd00112dde09132c6c9f424404a7500a1ae3671841fa0d000086259b87f7021f645d49282070bbc43c871df196044731fec09804f05e29c1784ffdeb3a578cf61d3c017b8ea5eebaa7bcf8516109, 0x122ef9f402b41d1744ea657880010445d13cf011020e120f100044b0420addf263370345d61dc77a9504f9ef2123e1203c000112c2c1dd33e0940c9c577a002259f13707f906a088ba27815a6377cef5d61dc0b0648ee825, 0x37095932a081c2ef1f421c32c83a0489d38283d2ba0f00112df6a29056821df3bc41a002259b83e283514a49410385de1b27d0878cb2447e4fc5362174f40b85601435c6ccd383f1ac6f8d70003e2835e220d00112de23bc, 0x1c2fa1223d67ae731d2ba7752ea82a21c43c6b938a0d2129006b1b304b1651b0f92ae18cf2a793d61a10680004312cdc1ef37c239d59ea320720160584f27f85720d0006b906a4a15283e2ebec35c002259ae41a92854c08, 0x3406e46b26734000225a0d056ef9de3d536e6b8dc3a4398eb1ea3a3437198549d43947682ca3246400054bee43683c0044b36e6e0e245d3e2925040e1778fa0cb20d4b6928ea06341a00225c5d410ef0cb1b73887c4dc249, 0x89683415bbe7788c8d72714ae99e2b3b14106e12515742a34d1fa391ee98de01d03fcef5360000428950d0d74ce002258218acec50421b440680ea20e8d31841f83137689484a5700112d1045676296d2581837517c189be, 0x77cef107a57465159d89ae4e2820dc21b440680701d44ea952308263326e82c83f3b8ec0d0000896835194567620addf3bc4106b8dc2714ae99d3624b030665e21574e0164e51e93ce2192b80041085469a3f4723dde2000, 0x382ebcd8bc836e000109ff4de2bcd70008966dd0682b77cef1079a03e26800044b35c6dd0682b77cef107a714106e119456762681339ba030f10cc9574e0164f49e70c8680001b849698de01dc3fcef4dd0008966dd0682b, 0x7da6b8dbbee3a8705040dc4d1024578698aa7342c8af0007c5138a97d8fb4dbbee3a86e0e09ba1c26d8e08003e289c54bec7da6e1f72203a87ccdd1c1000fb0131a98c83c9109ba00112cf8a27152fb2043be32c08a04bc1, 0x3fa098d60008960853ca154669d83319f0608950d0d241a00010c4b7d90213440944255e2b0f31e4ec91c9d4770125dd19d776674000dc1c2884688d036c6a4131fe0006810027035c7cc0044b042680dc1f144e2a6043ec, 0x3600fcd8000370680579fe7d8880ce9d43b4fb42ca023947584819d00112dea8af370680ff208436675ea3ec76c81de8bd2441154dd4617fc6d9069ac3fa674000212ae2ac32a6f392164fe8004006c1011ac1206b0001ac, 0x1e6f59163d97c0f6defbdd3fc000109f333a2bce20a941e9286e24d1f2280f79ba00112c579a03707f90419d1a2eb133a213fb154dd1c53868341619d000eb1f71ce32a165ff1e93ce098321b08a29e40a0303fa001f7451, 0x3a878c68a6778855cff00004218e2a9fe0b235d1295715c9e46b80009a7646b89244035c000213de18e2a84d0b2734ff000042680dd2023e6674579b84949e92d8ae3de4247c9fe1b886c6b9fd3a4134fe80004312d26ba4, 0x4949e8dd25b15c150f79cd09a7f40018f7a66e80044b39c6542a3fe7e2099f91a908c674001f315e680dc19d3747f46b8d700035c6e0e1460344681b63520986b80040435ce71950b2ff8131fe4b655c18a7935e2b86b800, 0x8966f0d000004c164ca0d700112c109b83402bcf98d777c658158227827f5fdc08784ff604c027acf142a3d87fe651ee3c604cf76009c5386f78163e144a8b0848af00112c108d777c0accb1f315e680dc1c440467431c66, 0x15e7de2e0303aefb4549de77a9b8ff000371139000d71b875ceb800400808f89b87fc680f99950b27f4eb9fe3aa218e69d912475c000d31d8900ecbae10c7f8001d743e12869a403ae001ff22036c6b0fe800896678f9800, 0x89c7e92da3076af50a282c3fc7a103a0d2123d520bae37a0c13ca594491700c858404855278174e27e8000214a28540044b37a6f40023f480eb9068007da8b8eda0700096dda9450591391845510c1251123f48015c251b8, 0x47215e2e1b845c8c86ba111c26d824800400711190004007c4dc0f21a26a4133fe36c384d622045c000790d042281c004563f4ec6373ed3547e8000e23f46a9ed3ed766778938a04c47f80c8f837a7e8000213de7f800455, 0x4a83712a80040e1684fa540000852aa070002a62ac5689cec5d90d140e1242b3bb45c93d28a117787c06b8e136c1240045d4043c8f81a93f009868a7136c24070a204a200010a7349e001dbbb945c00068a0715219424c65, 0x8aa7e9290a9354125182558ca15c579d78b81240004928aed627230153154f420d21208cff2412ae1a5d71bd0609e51245c0b075d010dd4aa95ce92591248c5100dc4aa00010a3146200010ba64b20004f8154b295c00211, 0x8f92aa7a15e6d8fd44e056154e71eb7da198f325c4743dd2b80015e1652785489c3706ea1b4aa002259b24a400225bbe3f40006f1b6050914eb80015e3706ea1b36c000db21b1c23880044e092654ce3ee0920007144e, 0x3c6fc0cc0000427f0fe0008966ccd98001bc9e857a4f4d86d81744e7fc6882aa6e00008535a6c000378133fe3e6688c89987d424070a1d44086876198000964e59cd0d072c001ea3d672c430ae39a72c000ae40280865a59, 0x4cfa22c0e189a99ccdbf247c1190d000896f050a0001bcff8711d73f51392902b1c28210d2678ba3b11f1c043a3c86a0e04547b82a2573303880027a3963781399415e66127a6c4dc6d8561b389c7f0c88920aa850e70a0, 0x4ae75df72281a2ec51f2511a08207100077e8a01222800086ceb0e14ae000f49e7090868000e21bc09c11a7a15e7e81582242886904a1b7da96c938e13548790e2171a40b80a1b3048358f6240794f0de49ec0011386f0e2, 0x4f43893624f1bc6da2705415e154f5866328660e720138032ce699800008c260de04e9e8f71a73ea75d3702645e38dff1a20320544304d4c877ce00f7380000330584d875c000de0462bc710263d86d8ccba40b315a2aa1a, 0x3ae7b20a4154d0678f49e70c89d93bc1605c050f700031f048f600081d040eb80031f034e000077872848be83ac6600027a15e08c138de1c493d361b63f5138158540aa7ac331988ba9812d9277da990e50f81587d871000, 0x84ff9ff0003893d1cb46c0acfd19977886d043ac3e67700c2360009e8711cb15f17524a084c0ef1f6c4e330154dd24f3dd198709aa4a4870131f502868c1f8683488d80044b46c7d40002189702204bec32c886059c0, 0x89c0882a21489a93df919d8b4914003bc3307ea270550451350a3f28b48f80002b3f48f9de1dc4107700002b3f4fb1de21b41eeb22a9dc394278ee0000567e9f60e24f42bd2c9fe3fe6d927ba48ad1550d3b14ae8a122a3e]
private def c_0_1 : List Nat := [0x3fe6d8fd44e0441510a44d49efc82345a352099ff1a236c000ee23e8ba3893d2593fe6d927ba43e67a41306835e7dc181b60007711b0e24f42bd24a084c0fb51f2593fc914db24f7487ce2aa1a04c654d4a281a08f8001fa, 0x11391b24f7f2385293e84380990b9f50cc68cd1800896fe11b0003b86d85782b3f4ef10dbac1bb159279f3762ef515a2a4983e10d8000428ad15800042934f980036c3893d1cb4b2954ff9dc0003893d2363b88fa2ea59, 0x92e2b3b10920fc0b3b3768988ed84847e9007b1a400092e2b3b1092ffa2fa6276005c1f9f74be68c000af4f4388db1dc43717524a084c0955de3ed89c68c2a9eb32a1a0333fe3ca49c0d26434864c130ae446919330e2, 0x212121d981a04e748188304788646b1de00093cf40560b0091391dc00115a272307623cc689d43b600024bfe8ad139f71d47dafb1d8a4b15238a2e1a3348159dfbb04c47749389c04e778d58480d00bd20a3c43285c6a1b6, 0x77e82c7a0234160004809242c858003fe10c15dd9a7407e0940a21b0000fc0a0300629b51d0673ea000ea0497fc0502b3bf3bc08dda2410620c00d2193ea8f1121a304a85516bb03bc000710d442e7583384a3d67d400049, 0x287d4259f044d17033bec4f11741803140e16d2e01a3ea0013aa740487d4138de03419d36278475170310a989c1590da0b3a8374fa8003e2ff92783f028095392023f07fc259f43ea09c6f09f03419d29a4c3a89446fa16, 0x112dfba2a000125ff44e778340f81a904c8a00045689cec528a1600093cdb0497fd13915a213b67c51421a3b8121d983f02877812a7245437d0b3bc39c35d05a0b000ff81f81404a87cda8d604c764faa160009d53a024, 0x418002270dd8ac9144320a762831060007da1262b3b21e68b8fc24c1e4219062083a67580b067760815060000aceed2600043e125ff1da3bc0fc1201639e83105258030828000490ac73c0b24500063dfa23e00063dfaa2b, 0x41800024bfe8ad1386ea0c41a6d8ed1d43ac829d88f33f03c82585a41081c338d7446828000498ad1384305677673d2283f45cfbdd906941aed0138f441a002270dd092ff9063ef3a8845070a90d2ec00c20204e0fcd789f, 0x77e6d469a0400087e2720a1c093c6ea0d3b4750db245404240f69ca1a812d21a424b63d4322041ea00024bfe8ad1390544d49efcc12bb10287dd170583a1154db1ca4a227532a6402c8280020c34e7f82622e000805010cb, 0x7628a9fb22b092ff82c8263d27b8e51db47d170f8a021ea8281f81404a9c86fa203ac2407a80035e6e4760924408280004936a3d4122721ea0010f8497fd1387a9b804a380fb8588aa6d8eb1f1400344132044603d4001b0, 0x8ba81d298f841a0001f81902882c0002836d159d921676c9262e0f50006d824c5649e82dd9216450820e98f540e168edc5c0507b9dc0677749d9260647660fc0c814050001011ff4a876c001b649e82d0b2283a682227456, 0x49274c2d20b7683e0dea4004a4250d1f54500010684b4e89d433a3a8a9170310a94047fe2b1aa7fc090fa8140acecd1402304e1204fbbf4a63c9d89f500055c5723748e1200b89f76898d038f2450000f824344c8c62e3ec, 0x4c0a2270dc36c808491de1ba810f89af0011386e04907e6c0d79b9440248490000506d824bfe89c3d5001db1ba858ef03f048ecdda27404a7dcde84c1ea0001444e7783d51445d7d9170578dd3a8778d20f5000125ff207, 0x3946bd041e34042480a1ab36a0950520404e840188301d8239122193fc358490000b406502000092ffa2e0ad33e9e0f18008961913b2770d00b8cf99f0006d87ac4e092ff8131990b27290b1af452278f19af000125ff0f5, 0xb293c2a1f705c0c1179af00055d3c9ff35c2b9011ae0006d9011ce051138491b81ba75024bfe8ac76c6e2204103d433a2348c12cfc46e3468b40b8f637a68c001ca3ac2407a8000506d824bfe89c3d46e026332164f39e9, 0x3480001444e1246e06e9b640468ceb0f5440370f80d01aa8fd20a1a346000d19b64047381444e1246e06e9d4092ffa2b1af0967b5118671583893c82d3bcec4791a30007c0d49f803096cd42461c46bcd78002ae9e4331ae, 0x7651b9db1f149e7702ca1b1240013c0288aa8d0258d446a6f52183076a248000497fd15a270281246e06e9d4346ef0d245d411171db3b23bc0fc12016766ed12726402e7dcde84c0500001444e1246e06e9d48acec4d21de, 0x8aa68d25a634c2838d20d447e9047a1a300090cfb04b1207d0d20008ad175d89457d9139de45c41e0a22a89e3e812d2184a1ec774d1800050125da94507e5140044e77888014455093158e9a0842317033bec8a885df6892, 0x346000490288aa126273ec8b82bc6ea4f3b87cdde8574e43d00044e778125ff45644024a2ebec763170711a333606125a634c2838d78d44803d011bb40622480023f4823d0d78008ac24a2ebb128afb2273bc8b883d10028, 0x7fc35d0d9e80ac160122741ba000490288aa125ff44e7dc68c6ba001ba86cee0d10000a22a84989cef0493ee1e9174e99a30b26bd141e81a286cf8892001139de0f48ba820e98920511542c8584507d4689af00093cdc0dd, 0x5115424bfe3a66500c1a848c38a3682d0ca158d18001ae24824bfe3fe375062541e86500c02f48c3d0000921ba7c06b8288aa12c33a231e8000710de35c3740009205115424bfe1ae3753a8250b07dc6b80005115449049, 0xac9a4aba171a890dd69450500006b9b8050124120570ac158001a31ae93e270f41b824814455092ff8712083509e4d722348c12c0c1a935000014455092ff8170663ee6b8000280920b4328563500006ba4f89c3d06e092, 0x3fe81c4f1a800112e009a300112e0114500112e040f400112dfd8d7000248143a4746150231f01a2000141cc124000143f20ac000143a4092002270497fc0a22a8921a235d278f41b8880d19a80ce88d362460966a40c211, 0x35e150d09b603037ce9a6442e2704889040412c000283206840c1b53a6270cc1ce36c001281e10a86d4001ff13c169039af000979ff0e20948f084a2d484fb13104b8b8270e704b0000c03419335c000141eb3c87802a127, 0x3f22a8258000506e01215749e244551f9138278daa6502c244001fb3921504e0000500fdff24f370154ff1fc3266a03404c4bc8f00b22d4c4244000287fc9b0aba4f37015523223028640cbbb01547f8fe1a835c8192f04b, 0x13c2780002e0609ac4f0008966c44680005093cdc0554d888c25995338234c819711e12c000287587e815822428fa0163a21223507609379064de188d37a2340044b368244002464d888cdc3fe096090488171ec69c4e9fc, 0x4866a0000288b8188e71a70000a1d80e31c493cdc05532e751f682b7d8988fd06224e664f281832e000140e3028eb0fd08d0563b1f68914bc278cb80005038c0a24f370154ca99c7587e84682b1d8fb448a5e13c3d800021, 0x7d8919119d442e8b4d70171a87d8d20f502e0001424f3701540ba2035005c0044b02e05c0022038ce84e89d802e918172190c702109c09746ef06e0d03e005c002173d67686a9a8486350d7000354ffa2ba174747286a84a, 0x13d016098163d8fbc7b1973486a1e709e00063de69a800112de79a40007e8cb82b79865c0044b79665c003a381f0447b0008970544f0000509180a0e37603d8cb817758234760913a42780d25e02e0001424f370154711a7, 0x8b0e8cf80d01ec000159fa7d8ec468456096118ed0d0000fa83184b0000a1279b84d8154ab8e20961900b82c3266685509e126670ea02402cfb4fca3d7d88062e017000248140e20aa654d38241e8fb20c40a28b05ce0404, 0x13e218242653d67c8260f24806d0000281c405c7b03f05809d3c45c0c46bcca1cd4187e85009f0568252e265126fa00c1d91c27c07b8f23406c4003ac096670d78000502487122f32666849a0942efb45002b7d87ccfd45c, 0x567fcfd02635eff8500000503893c0628b865013823412971d63e83f40ac112143687fc130e13a6745e18f279023ce49f20906d00002836c681eb8f738c7ac26243480424e88000c6155251c600112deb1b600032d061c9, 0x4b68001602645e6d0000281411501686332a6c4000a08a82a45000005005c711b11400b03222f3683d1f64097dafbd049fa12208876214790ebc5000005117031194392098551ff368000140e204e9e22e0623286d1f68a0, 0x112c10bec810fecdc3fd804151e29947fe099e31c53870041640444a9200ac05392784e79c14b69285599d118134471cd118000141a78b8188259943f40acda1aa3e27e1ff05504d134edbf21e46d0000288cc6e8e3055, 0x480358d8000896084d8014376425128640609dcd80003600fcce1b000112ddb08c8acec8cb0dc370650e9826382714e199e3781943280004219484a253de0b13b27715c0c0331920ca00119a40058eb82525b3d692832865, 0x3941307c3ed3c823000021896fb2041b80ca9a110c0932d02ce01d73d90520a9ee0b2650131c53860b20b06500112cdc3b611865a2b0dc7641942c99e8aa7a4f38263607c4e0a037dc84432800896370d81be8a26e484a20, 0x8130082a3c53a6ffdde0e178c6dcd93e843c87200826488f59d2bd874ef71d4bdd754f79f0a2c1a4894f79be0582a8d0bab0ca002258217d81962e8af37065a2b3bc3a6164cf4553d279cf73b676467d12a484f012056a40, 0x8126d44e40c134268002097defa1d10e033e00117a7544e929000251e717e2e9bd768991038f833c000140f481215013458332848cb0000503d204bea0aa84832a751c0094d988c000086259b87f7021f60658ba230e63fd, 0x280947a3ec1190244e3ac746fbc79a3a41a6b82308c000fb0fd08d1220890a3c277eed06909c00005c501b11c46d13c02c45e230cb195134268000281c46d07a145809026053ec33c2781227433e05a0309a80e268003a0, 0x7da2780045c8bafb04700040e810460000503884d0170ae3d8460cb3ff1707a3ec139025f6bef0ae000c81a50c81201188c0000a07109a1c605c0a0254e89d4461a78b8188258573fe234489c911c15c0009205026871817, 0x4a0004d0e302e05012a751c415c4608e3e07fc4f0aa04a000140aa056fb0fd1a70962a800092050238791b6746e95ebba70aaea4d39ce7549e0503ab3202a8000cb154808572774f2188500001c4238718cb3560612e24b, 0x15205c0002802e2687182532c0982b8e20c62384f0540b2e90cc1fa4100ae2e89e0002687181704a098cb0571c455c139993367e87082b40b175d805a13c000ce86311c0001445c0c46502b8000500962a15715218c6f1a7, 0x120fa04d000896f7447800124e9dd28250000a07a14581235dfebc57fef18d18173280bd178e37fd01016027430056029cf392094e708f0aa054001b84009283288e11e000478ab4120940001713438c1282632c15c7109e, 0x3fe119061b6746095ec1fa752f70113aa11e851ef3af7c28b04d0cb756720c809e158f21098d21208780a8000422784f0003de8942a1f008cf40df0a0320804160ae4ee9e43109e0000a0ffa0c1e9025000553942b1098f5, 0x502384d08e0000a1279b80a8154e709a0000a06b8f47fb024a2bc57fef18d181515e3886e8550a8739f68ab3a8241d63aa32eea4d402579c6900a800756724480001240a07a14581235dfebc57fef18d181702a150339f0, 0x92278500a00000a0500a00001502306244c280000927462780009e46c93c248a00b27e85502b1c5174548ab4106602c80005018c5580005018855000050fe4500000501504f000050344fd02b02a188710dd15223847000, 0x1e82b8560d7154f1468bc634605c568673220b8462070b4ed11a8f81ec000140461ea000470a08ba1650385a4623e121a422123780045c05e05d3b02f0000a1ff8d10000a0a28ae0000a2048ac0000a1fe8aa0000adf61fa, 0xb27e8338a00000a0258670000a015bec3f46bdd61997fc7500c24b0b20004703f07e0002c8a08ba92503c5c0b435c7a0aa1582b9e28d178c68c0b8ad0ce644178de1ea3d80a1c737a0fc7c3b407e0004705914117524c5c, 0x32c0b00a1a132e19017800408794cb80004e8600d1960000fc578e24923d8ab9903cc6541381a322000141e63a6fb4159fa748370c800007e3d0561e61ec1952b1450000a02a8f60000a1ef0f50000a1ec0de00117415bec, 0x24e09cf286811e0001f8a03a6ef0fd02b0448507a3c275e2b0db0de7b823c7abe14580bdda091138349e402f0000fc501451e82b8561d37787e8158d7154f1468bc63466441782f0000fc0b8ad14074dde1fa056fb53882f, 0x4922bdde24f1c20982c21e4389c8121bf1a408ce103115a0001f82f8b8388548ab32a280e9bbc3f40add402d02c9680b0000422704e00044a920260f83348186b09c0000fc17c5c1c42acf58a03a6ef0fd02b152ea12d279, 0x3d6798710a932a74ccc0f5492ef0489450cc3780b8e1472870690de0003591d89c28a0001fbfe492388118311ac7086f0261ea000710664d855c3425a3ca49c6f0001c49e4ab8d60000fe2e0e21522accabfe3d6280e9998, 0xd2da817c28a0001f8de05e0c4838a08b8924a10c72684005dabd1ea000c78bb176000c78c718e0020c8ad8750ee0f43c1bc0020d41c15a0001f8a08b82b4578e21ec2a4f31951bc068188270620001f8a08b82bc568f6, 0x832378c899715b07e1037f3322b40017d62ed44ac997714e14be185332611bdc213320021e9592b2001cab943086780037e332668cd800714e24bd99a000e41bf179734e64c69990010cd7d9970010f4a2958620c58be191, 0x2e2d28cf8008750c8be96b68066c0043d87ed95b344123b108cc800662cc8ae11d0000fc6f41905f170500e21567ace98a933023c0b8664ba55c13bbc3f40add417c1ea644cb9853366788e8ad29a458ba2f27225447a800, 0x2d6c14b580086708991b112e8694001996b0ce8cd97d6a267cd0b092b4695863062ca684001a4674d60cd96d60c69400197349088cd9746986900019760cc00c33406a2594ba318348000b49712e4c3d8315a342001a1169, 0x32e0be2e0e2156280e9bbc3f40ac54ba84922bc5694d22c5d09a99f25a695ac14a222b6c5680007e0be2e0e2156280e9bbc3f40ac54ba82a246d791a5000664d09616ce5759895b2d6bfd9199f2fac5ccf8008750c8d297d, 0x2bacc4ad96b62ec15a11742d2d48d580087a65ccc9a4336cecc33406a25d0d295a612c6cb49a8000d09a916934a0021119b2e8d30cd80007e28017c5c4920c47e8b525aae49a80031e2d45a80031e3006000007f0646f191, 0x7da2a5049c4044851290e345e718dd44d49e6ba333f21c026c5421f1d82a00044b1502a00002889a9c9f90df786f20d700007e3d46f4191400be2e2490626458b35032e2b46013a2064d4cf9a830c6ac5680033265cb0b67, 0x4786ec0b82c78e38c348002121311c1bb0001a426a3c0d2000140e2030f1d2e1b90000fc9a4191ec6e0578650ae53033c5c04c7e85402b360454d89b50004e8a811a5be6c4001db3a6268708264a46c0000287fc6bcfd02b, 0x35e7e81582242838cca9a23387102c2244d41286f9a0790f0c6f80039c7acff1cd0981a4dd9bc3760001425b212750f3240484eb0793e53786f00044b7c86f0002434782a5f62357da3c8f31bb0000a0261cb1ac1a4d38a9, 0x8ba38d179eb3386883325e3768306589313e274e48903a409cd30641ee1286fa3848693c69baa790ea5e18250c80002cc5d328739f68a9372ff8d122f3a87ad2e0664bc6ed060cb12627ce49d204e854320df338000143fe, 0x4d8094e5ba9376ea8658900b6000143fe1c68bc0ba761c4188f59a20b024cd00f709416d21a4037a0c084823060000140174ec388311eb35e7e8158224283c9e1bc87f48e92184a126000143fe35e7e815bed15282411214, 0x78e6e9278308cc7c11d0d5060000140174ec2a4710620ae09871bfe35e7e92902b044385f69c442874d04a5c060156269ae7e43804da1f1d80c0000a90b66e432000050ff8d79fa05717471a2f1522a0ce1a20c80c049a4f, 0x7787e81582242826de145c1c455c55a5a3cc49c4d80007e7f84fa0c14074dde241768999021b337a648250d43a026c0002b0b27e8e9bbc1260001f8a00b20c0e70640000a0ca0157da2a4e20e2412eb1f40643cc74c54055, 0xc8640251ce1801280003f8324e89a1eb0c8640e99e639c660ca8dc1267e81121415009cf28681ad171e12350941312084a0000fe0c85a1363e0938f9034784fb24313e64c2424020040d5e0a80000fc119fe13e830501d3, 0x1ee001cf39f31c3800017c3143546f800866cd8cbc48893129a73142b83580043d644d5cac0d5000cbcaf34a67c5a46a000690c34ae0cb000dd9ba172150002111630d00021ec48893129b115c628c08b384c0000fe0c9b5, 0x6d6648b9439312c91b9b9e2c06217f8df000ce1ab16c32400190b2f33c60870163000e6219b6c66c65e244498950d21ab4b2f03586f8f72bcc84cf1706eadacb61726b2584c4b736b85f4848006b63dccf0f7000d8cc10e0, 0x72ae50b68d46ea37cc90d4000e208497b324001c33872cc42400419150c118b1802de354cf3957285cd9316d6d437cb018765a37c004338690d61b437870cd8cbc48893129b6398212561881781ac37cb195e6ac678b8375, 0x94350189002683ec948b156837c0018f1622c40003f1c42ac54ba862cc10b10de832c88b999766d12224c4a0d0558be92364e520862ed1a80019830473ec58acb406a2130340a81a859c340000d02a224304196600b799e, 0x1ea2b49a1001761286a0df32e648b9b5733e3f45a92d5702b40003f1400be2e2491761286f0e215674dde1fa0562a5d40af32e5ccc3174240550a03576a26aca511125cb74c900007e0be2e0f514074dde1fa0562b5248bb, 0x3d623c0b8667787e815ba82ae6584e2240b093c1181611a244692404920c46210527eae8c900031e3106200007e28017c5c4920c46013a2064d49a800832c2c7a8008470906f80007e28017c5c4920c4e9bbc3f40ae0c8de, 0x15ac487aa5d04e96cfb09f3f80c5ac17d6a2b04d310717a2f9cf99a35c6bc003846fc608cf1ae0010a8b2965000e21c317b34c0001f82f8b8388558a03a6ef0fd02b152ea0a51115b86880003f14074c17c5c1c42a455998, 0x2ae658f599802e1984e02302c234488d24808902c24f15ad44d33124ba09d2d9f613e7f0d78c773e2f45f1ae3342f80003f14074dde1fa0560be2e0e21562a5d408f2ae658f599802e1984e02302c234488d24808902c24f, 0x8bc9245783126a3f45a92d324e44be9512364ecd133a6a22a0d31656eac185f0741720dc849662f64d8a731a6366bd7b15e2b46ec04a800520a4000280ba6ec0002158c6bc0003f14074dde1fa0560be2e0e21562a5d408f, 0x17c56d919a22fa0a40033030acb0d100060cc60b20be0000fc7a99714074dde1fa0560be2e0e21562a5d408f2ae658f599802e1984e02302c234488d24808902c24f15b0886fc26850c492e8274b67d84f9fc02849ccabfe, 0x3780021e997676618cc9a82c2d08ba1a56a4c145f15b34a000cbb0030c6bc0003f14074dde1fa0560be2e0e21562a5d408f2ae658f599802e1984e02302c234488d24808902c24f15ac487a9978440a4cc99f342585a1352, 0x3784d47e8b525a648df1a46a2d00d3165150dd4849662f65d98d31b66ee39b69600da390ad167694df43e9841d2a801480007e0be2e0e2156280e9bbc3f40ac54ba82944456e9be001088d7999350694b0b17684d48ad8be, 0x3780007241901b0787480083306e0e8e40000fc501d37787e81582f8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56c221be97413a5b3ec27cc98ec4922bc189971eb09a1402935e480aa140, 0x16a08c0b08d122349200311fa31ca11075762d40003f14074c17c5c1c42a4559983d623c0b8667787e815ba82ae6584e2240b093d2482987a4b45a82302c234488d24800c47e8ad8443a4de1353243549a80086837806c35, 0x70d0818ec213245b4bfb2d67910e22807000cd4af00300c3f40180000c01e214433251140300088e570c900087d1007e80007e4d4501d305f170710a9156660f588f02e199de1fa056ea0ab9961388902c24f4920a61e92d, 0x65a704c732369ecf8c41c25f801c001648547080032d31c5fda7b3e640c30c41755fed58b89c100110a21c45380000df16734cc74df8002d6c28541be0010f59ac498943f4b5b0462c619963235fe5ccbe8a81c859e0f9a6, 0x7e2ac54ba81e6250850ed5deafcdd8a22941114b8440000a02204400063c510a200063c4a0940000fe2e0e2156280e9bbc3f40ac54ba8290431769c30010f59ac4989400c7e96b608c58038de1d308e124268506fcc91c0, 0x69ecf8c41c26d41100003f62c2ec5045c49274dde1fa0563502544d0ac388558a9751064603042c4378cbb36891126250682ac5f4919c36225348b0445da17050aab5263b4220000501ec7680031e284508000501702e000, 0x31c7099e0b50000fc17c5c1c42ac501d37787e8158a97500a61ec488925622513516a1a02215624670c148002d61107a9af6005f591844000cd4b5b0462d0f47ec4989400c038448466fe1219284b09ce042965a704c7323, 0x5f170710ab14074dde1fa0562a5d41232ac23cab9963d66600b86613808c0b08d122349202240b093c56c2208870c5a8f535ed60be8440005645a80165a57cc734f67c2f85a8002b23d4cbc2384909a141602b6cbd84b1b, 0x1c42ac501d37787e8158a975048cab02911e55ccb1eb33005c3309c046058468911a49011205849e2b6110f535e5f591b581da664b095b6ce474040f30000fc1482f8b8388558a03a6ef0fd02b152ea0a51115e23b40003f, 0x5208c0b08d122349200ad4ba09d2d9f613e64d2483167ed40220f387b122248fb2523b62511637e57005871224bc55914608ab40220000501142280007e0be2e0e2156280e9bbc3f40ac54ba82904316d1160000fc17c5c, 0x7e280e982f8b8388548ab3307ac478170ccef0fd02b75055ccb09c4481612782302c234488d2480924188fb2522c55b8450000fc501d305f170710a9156660f588f02e199de1fa056ea0ab9961388902c24f15e50c91956, 0x75023cab9963d66600b86613808c0b08d122349202240b093c5682763e3ccd319a2301e553079000d518f15e1e60001f8a03a60be2e0e21522accc1eb11e05c333bc3f40add415732c2711205849e2bca511125cb7876800, 0x7e0a4501d37787e81582f8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56c224ba09d2d9f613e64c939e168ad10399135464d4000730eadd43980007e0a4501d37787e81582f8b8388558a9, 0x448161278af87b1207ec498941147693522c4a87680007e0a4501d37787e81582f8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56a5d04e96cfb09f32600c0306d21c1e4059352b86fc9a800, 0x8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56c2215e0c4ab123286110639071da3d48b17c6ae110001976006148b00007e280e982f8b8388548ab3307ac478170ccef0fd02b75055ccb09c, 0x1da280e9bbc3f40ac17c5c1c42ac54ba811e55ccb1eb33005c3309c046058468911a49011205849e2b61125d04e96cfb09f3f8324640e0286dc1c13712d0324000de70250c0039b73a6387680007e0a4501d37787e81582f, 0x5f170710ab152ea04795732c7accc0170cc2701181611a24469240448161278ad8443a4de0df84d0a12e8274b67d84f9fc32649cf081432aff9c13712861cce103d106dd1ba8b906ea10a6800844dc1c09682860001f844, 0x2ac0001f8c914074dde1fa0560be2e0e21562a5d408f2ae658f599802e1984e02302c234488d24808902c24f15b0882233b60112224c4a4ba09d2d9f613e7f00a1957fc2d8380345063240003f192110768a03a6ef0fd02b, 0x11e55ccb1eb33005c3309c046058468911a49011205849e2b6111bc6763a5800af2b25288892e2acc8c90154280b749700007e280e982f8b8388548ab3307ac478170ccef0fd02b75055ccb09c448161278af2a246c9dadc, 0xa564b633a308000c6b215fa5b1a6176618c4cbf18862ad00b496c00063590afd3085c58634031060d80b152c85b0002fd6425b0ab000642bf61d1706e0dd4c142a2c8c54a500007e280e9bbc3f40ac17c5c1c42ac54ba8, 0x25c02c389122bcac8a518c6c0d78c504400052a1516429400190afd874ced8043e88112224c4a2ac590b9382308585a033a31ce6cc1b4c2ecc81c6c4388a649ce1896525900043a676c021f4408911262535588511223192, 0x57c3240003f052280e9bbc3f40ac17c5c1c42ac54ba811e55ccb1eb33005c3309c046058468911a49011205849e2b6110df4ba09d2d9f613e64c0a1957fc111800e96766f22444984d12a140ed29a6389339c6de0f4418c9, 0x4808902c24f15a111a8c226802a0749bc1bf09a141656ea424bdb8234c599c094e02809c939957fd1785793605292418b586c05449d80d192678c10c90000857d0c90003260c8e401b0780680086a3008193a8684fc62105, 0x67259c798fb2522c55a80d0000fc501d305f170710a9156660f588f02e199de1fa056ea0ab9961388902c24f15e5448d93b5c23900003f14074dde1fa0560be2e0e21562a5d408f2ae658f599802e1984e02302c234488d2, 0x1620001f8a03a6ef0fd02b05f170710ab152ea04795732c7accc0170cc2701181611a24469240448161278ad844111a00a86a269814b691be924578316003a4de44884d0a0b2b752125ec649202a85007235c01a3009d103, 0x28655ff167672614bc42772ce621498d2cad79ba8b60e00d03a0b906ea001a00007e034148446c8280e9bbc3f40ac17c5c1c42ac54ba811e55ccb1eb33005c3309c046058468911a49011205849e2b6110df84a5f0c2b57, 0x6385a48c1482184a9761602960dc1a000042bcc1b80007e2c4068a03a6ef0fd02b05f170710ab152ea04795732c7accc0170cc2701181611a24469240448161278ad844111a00a86a269814b696c837d2e8274b67d84f9fc, 0xfc2234002c050501d37787e81582f8b8388558a975023cab9963d66600b86613808c468911a49001392732aff9120588bc2bd278ad844d44d30a8052da4588f5890925b200d28431c1890708a0d07999a2ccdd49897b, 0x32649cf080300c1b4870792ced10399135460d00003f0880a4501d37787e81582f8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56a49062d91b480d18e508838b11eb1202283468c3f49a80d, 0x4481612782302c234488d2480924188c728441c228370000fc501d37787e81582f8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56c22088034acb05150c5cd343d1fb12014a5d04e96cfb09f, 0x14074dde1fa0560be2e0e21562a5d408f2ae658f599802e1984e02302c234488d24808902c24f15b088acb1760a6985403406ecfda81670680001f80d25c280e982f8b8388548ab3307ac478170ccef0fd02b75055ccb09c, 0xcc2701181611a24469240448161278ad844c5d829a615059c2280007e3d40692e052280e9bbc3f40ac17c5c1c42ac54ba811e55ccb1eb33005c3309c046058468911a49011205849e2b6111162f8d5c1b80007e03422029, 0x4ba09d2d9f613e7f00a1957fce20d33197062cc6403d1061c199308634580b43090e60001f8160280be2e0e21522accabfe14074ccc1eb0641b13f8700000fc220a03a6ef0fd02b05f170710ab152ea04795732c7accc017, 0x84437e1342808897413a5b3ec27cfe01432aff83996760e2a1bb374166dc8e10c807a20d8d8702c0cc83980007e110501d37787e81582f8b8388558a975023cab9963d66600b86613808c0b08d122349202240b093c56c22, 0x2c0cc9988321649fc0780021e03d998024fe2c8078000e8ccc0106c0f2000b006d6641d00003f052034970f528a114cb8a03a6ef0fd02b05f170710ab152ea04795732c7accc0170cc2701181611a24469240448161278ad, 0x2ce2a1b900f0000fc3205a1363e0f30f93ec27ce71d33307accabfe24eef0499fa044850f081a326121203c234e9687102d02805c172240b07f0079a601e0001f89f41664dff33073ed45c195907a20c6407901eaac92b2f, 0x39c190e99983d61684d8f832aff8f312777824cfd0224287840d0f93ec27cc9848480f08d3a5a1c40b40a01705c8902c24f49290d9830462c03c5d900269064261972e6c8860103274af0078002b213026000608c5a1100f, 0x707098c042833cc98b015f60cd5a15975090130010006410b82600085b0b0240000d065d9830473ec58541670045bd9117334c0b5c198005a000cf395728c98b696060c0b40034819647401160004001990022c00680003f, 0x32c7accc0170cc2701181611a24469240448161278ad84497413a5b3ec27cfe01432aff81a0f528a0dd9fb9f08a1cc0781a0043201e88360e1c0590020000b5a00681ea65d9830473ec58b38022dec88b9c23710e18d3424, 0x7787e815ba82ae6584e2240b093c1181611a244692404920c4cb8f506e03c7b8c420a4fc6013a206af80b0006c6d7c7018b734e64c680f000da5b416101a0001f80d25c110148a03a6ef0fd02b05f170710ab152ea047957, 0x2a0a40044d092158fd02305609c0003f0040c00d0230000580d01a00076cf80f20340001409a33a11cd51f87fc1181319402c0001480201a022250168911240100007e0a40100d14074c17c5c1c42a4559983d623c0b866]
private def c_0_2 : List Nat := [0x7521100002f0620942200006e0090103d0000d00103f0600dc000340560d0000313f40d00002f13c0c4000270460bc0000205a0fc1182b0627e8f802f0ce370ed0230000ac681fa05e0c4000287580bc000020520b4003ec, 0x46420c0000207e6503c80008c6e0398000ce0081f9cb0e0000238664b619c0004504e0b4330660000a0e3066000118189b708e000228271ec1180003707e008e70450001101f8021201100004404e0d1d50440000d022027, 0x1d8194000ad11a0dc230023fa2c40008f1061cc708ad0002684989c03227c0008d45e270000930626cc498000e024d0309a00023c4880206e118d6093000235ff09100023418a5211e000398791060984680008c0b401034, 0x3fc31c000c005a0086209c07e19c348690002181f9ea1880004f8b33a4300000b115a3b05980015a2181f9d515a0002308306221843000050194430008966e0578658b8188ca0267fcef8d902b1c2710ce9ac10c875101d9, 0x1f65d5cb8fb000d40cd1791b83907cc1970c3a4c2b6b2d0599bb0fb000391a59452a04689d4351db0d07c8002a64fc8fae11da002114338745ccc2b501c8001cd39931a3700019a3845a1ba8d20004a4859475b432400069, 0x1a40009d1505b04000019a1a44017eb5f2bc348003508330c87a8e968d122249422aa48a250c91e66687d985200d7d9595e1f6000bc8dc2000007ac48832d1a24c4a6a10c8749422aa488648f333508e12427852349b6179, 0x8ba06226bf20343c9f68a9352388dc8620b6060000288ba060578e21ba1545485439c060000288ba15c310d2464154ce1ce03016c0c0006963eca291a1f30e86f435600cee11c348911261244a84d0a0690f325242ca3900, 0x3341e85fa9a1e6000c78a714e0000c12d292150a11550ae3c80031062c5f06e8000a80620c8f568c560a492d62c508aa8571a4000911105bc15c00018874150748540010e98033b292440969586205408d13a5b815000028, 0x23ee447c8000500541819439c12cd80631c4068db3d70aa8002a0d229e644cb95214e1847901825a440a49b737009938a0238c96ce5a527fc6b10309d0ca7a8d685845e6cc0c9e209a7f9782dc24047c9d3912fae15cf9ae, 0x328738259b00c63880d1b67ae155000f20304b4881490a8348c899736e6e0132714047192d9cb4a4ff8d620613a194f51ad0b08bcd98193c4134ff06114e5487991b234dfc7cadd27ee44c339f35c6683d0bf5342fc00120, 0x43234d202062362608d3951f23c16e95314a181c8a9b57c17c67af75a23cc660fb00044437a9f1e6000c78a514a000c78981300001405538c18d6f12323c4657c86f1e4ab8300525ba148000280be1416e0f20000a00a830, 0x5d05405212013247c7cb9a5363c4302be5a4be067042198a782100031e2644c80031e290520000500541819439c12cd80631c4068db3d70aa8002a0d232265c0c1492204b45f85227c4e4db9b804c949ff1ac43a7192d9cb, 0x2d2030004228470921e80c636c2613428384dd1ba9092d05edc500c0000a00a830328738259b00c63880d1b67ae155000541a4644cb81836e6e0132527fc6b10e9c64b672d0c8d3480818a491025a2fc2913927c3ec792dc, 0xe0000588ad08e34c300000e0114168270a81500002835a1500008d06e9c4210000680081f80c0300001403039c068db3d70aa8000a8631c4650259b00301506919132e3742119933e618d5b4034866da8974018569a1352, 0x60738d80ab1ec389190f236b0c2178230005408d13a1da3c800422866588a61152685cc693391e2000880ce1a4000969495b6338000991c42fc0004505a2ac4c80006e0081f8790626c01880011a0bcd002f00018017a40, 0x8604fc8f9535b23900002d0682fc138311063788a8f91f20020c92921651cc894c268b5c7c8001880f42289c12630063c3d891126250b70e21a04f09e0000d4af32f1c02141f0ca5062780007907e00816c31046278fd02b, 0x164d0404075356004370334f6004000ba170dd45c0000da0cc5a15e6c63804203e1949fc1f00017e0b41883410609c720d501e468a813a13c4a4859475b0390000271060d01882d17ed40724310463dc4f12921651c7cc2f, 0x6725a98017c1f23e4003646c06187c8001ea3a4ac98660a2a0b79676f22e8004192984549a173362d5c3700087a65cd40018450e8b117330cce57f1ab010000cc9a82c2d9e1e997676d08c30b834ac5cadb06662cc88e836, 0x40c274329ea35a161179b3032788269fe600174be0a501ea60068b701e0007ab392d4c007c86f0ba4442e8000c43d48d1502f9170cb85d5e02894c2990f61740018f1861ec0011a2a01ec2e85d000bc15705d0ba0007a997, 0x891124acc4a6221754c0a55e05197a92b64a5bd850a80ba000141200fe444760a216e2d96e35f014364bd0f359a39c2e800050d5c0a830328738259b00c63880d1b67ae1550000c1e26dcdc0264e2808e325b396949ff1ac, 0xba00014357672054181ce0346d9eb9c62401fd0104b04aea5d50900aa800329ea3706501322f1c69c5293fe3586ccdba5b3968184e9ad0b0064f104d3fc0300406f2226c0318e21e26d10ea191a6888a811a274ab83e00f, 0x36018c7101a36cf5c2aa000181b901025752ea8480653d46e01322f1c69c5293fe3586cce31b74b672d0309d35a1600c9e209a7f8040f18470909007f0de444efb396ae2ea1311a01e176142ae2b21f18891770d0a8b3b74, 0x5604bc06c4a1ee45a2444901a0009e0da718d559017814ae21c317b14a001a63112b6294002225a6b58288da542144000cc1ccda03db5b0141f45b2960f60005b8355161ec0002855c17c280ed0c400014015060650e704b, 0x360030371c62401fd01025752ea8480653d46e01322f1c69c5293fe3586ccdba5b3968184e9ad0b0064f104d3fc020379111e28750c8d34806d1110e11e41888d89872a0487807b1e633c758510bea59508a25ba2955f08b, 0xaa8000620204aea5d50900ca7a8dc02645e38d38a527fc6b0d99b74b672d0309d35a1600c9e209a7f8040f10ba54c9f80d1ea3a4ac98630acc09490b28eb64068000500c00d1b67ae7382aa000ba4fc0a8631c454cca04b, 0x5fa5818b9742ec4245280064acb8c009800054c9fadd0f60008894925a144ac1591aac9c3111b0ba000a811a274b702880025a5247a8e92b0564c3330284554912de024000140150607380d1b67ae718901940966c0318e2, 0x14a000b010d1cab305d000370260ae92c560b14a08b27322944c00066465cc6b006102945d1606425c18716862ac6e0d174838d460f95b84030e109562fccf05280069ad1cbf0c3000c5d829742ec5c884b74174000c6b76, 0x2884655895d666cc59716001a000140631c4718889202924b43db226006183f86f096154329df370b749f0522aa1845394f73ebc08d91972a2605295d666cc4b00610003b1582b128236c840dc7322e852b312562c87e2b7, 0x4aea5d50900aa800329ea3706501322f1c69c5293fe3586cce31b74b672d0309d35a1600c9e209a7f8060080de444d80631c43c50ea191a6900d007f240034a492d0241442eb0030c1ed910612a4148a113927c14dcfae8, 0x84909e1485266048c410060da0ccaf05314eb782b820288ac54495c0400007039e67cd3cc41c26d415c0006d168a542980025a524a11550ae1480012d2921461ab272facc0a11550ae048000280607390101a36cf5c0a84b, 0xba000140304047380d1b67ae05425825752ea848055400194f51b8328099178e34e2949ff1ac366718dba5b3968184e9ad0b0064f104d3fc0300400d32f12224c4a2b23f4d80631c43c61a06f2225249695802506474c23, 0x1c01740002867e65e24449894564e706f1d86e0ca20004c9c5013631083294c89816c028732a214a3599e96714a000dc14458a6307539859c62490b9714a000c78b01300022144400b118c9061000018af3631c021065053, 0x160de9c597a31ac5db518c384cf8538000720e93ea8d0fc2c0000c2182e4c1d0000720e9c98390000a0be3276b61f052a9214e000cf0c214a00014197891126251591fa7382a9b83288001322f4041749483e0c2585b18a5, 0x752ea8480653d46e01322f1c69c5293fe3586cce31b74b672d0309d35a1600c9e209a7f8040f13be8650e8e1222034cbc481fa56624c4a040174de1422aa488648060da0cc5a0a72bc034001bc39c80853c1984709213c29, 0x346d9eb85540003101025752ea8480653d46e01322f1c69c5293fe3586cce31b74b672d0309d35a1600c9e209a7f8040f132e3d58007f24061807b6422c03c0002802a0c0ca1ce0966c0318e20346d9eb85540003101025, 0xca7a8dc02645e38d38a527fc6b0d99c636e96ce5a0613a6b42c0193c4134ff0081e2da5b20b706a1c407c482bc081818b80badd43a8385001740017206ca382e8001c0214652990400001400d02a0c0ca1ce0966c0318e2, 0x7e0081e84418e300228931390f6244498940f9a80f10ba0d4388b70c2d919d0206062e03b172500dd41c0380010f6244498943f4ac9610c21840002801a0541819439c12cd80631c4068db3d70aa8000620204aea5d5090, 0x18e0d03303e0ba0bc380730a80e1b18e0194211a843d1e239074c1967f12224c4a6c802c918fe25e2d8ae02037e1a8862aa2105115d8200000a03506a000150620730b01740009a07a1084e83e00020c138bf0620b41a0c4, 0x5a0c45f82710600a1ec488931299fb501e23920c8381ee0802c95937ebfcae0a80ec0800016f2ced203b0000b22382c8001240a00682b7d87e825bac746164e70d03207c02c80010609c5f83105a3102103f0040f4228c0, 0x3468d4de8171180b9178140000fd8b0bb14074dde1fa05665cb9b9a609170578e24922a45599832a7adff0d409493c2c0264e40900a0380641b01db8f2de2a1b70140000fc4003b5100ec000f52d4c1cb396f61a0e000034, 0x2e058da8643207380a00007e124fd02b89a1580b03002c0001f8297fc8bc460640b6800d50f602e6e80b8000511980b80007e65d8b173644280e9bbc3f40ac112141760506b8f47842a8560ae78a12868a0778c1684d8f8, 0x28002110a86ecdd1b71c22f0e200b000646d60ac8f532e052114236250906e97c84cc105ac2873e058543766e805db71c27345e1c40140002a1b936e31205c001672de699be0160000fd91b582b23d46f0dd2f8c10b5014, 0x23e1ec0b80000424c4683405a0c45f88304e0621e8202b027982448893128341101e23f42c95902801ce0c34380048c941937e050003236b0564cb8f5028c41913952e708a11916848c105ac2673f0a00b16734ce0dbe180, 0x405604f3048911262506825a4407e95c3247019692431cd3d9f0246c2510a182930c15e12c278520a4003586745fcbe8a8724c90b7829000085748240001741f0863be088000340620b45f8271070f496949220146128d5, 0x138108498c00290f41015813cc12244498941a0880f11fa018038330da2d21a0128322c0dfb563240b8e03583820480018d102e5dcb0c50789f81700011a38c15800106060138bf0620b41a06604427c3985487a3c46f814, 0x87a3c46f81205c4300a0202b0279824488931283412d2203a41912330caaa13c290ae320a21080a6a5412098318aecb18fe0ec2a1a18120000a0410320000a03582e0003101a02d0622fc4182706e1101589118e0601e845, 0xce31c0a43d0405604f30425a52478c488931286f817024d619d0a82ce32dc41a670c5bda98bc1aa2d963933590be0533566705c40900010609c5f83105a1143303407c174210730a83006203d18e0081f89f05e1c00c029, 0x6209c418bf87a3c4090201be1480b8e90480000c03410609c5f82d0623789a11529805010000284554912e00280001a03103009c168bf1070f4101100244d08a94c19c048000310682fc168270881081e8181060dc4c846, 0x25e29157a961302ddad80b014678ac8e6278b1164aca5842202480005013c1d80008a0081f82d07a31c188340cd0f4a30a237712224c4a2360c94b0a414abadad90b21800c1c0000501f0190006b0c8cac8290000601a02d, 0x1a43a4d8b5723e1242c84a6b846c1c0625b60ec248000501fc250001060605f8310cc0d02282705a0f82e80207e31c1e8ad1621cc2a04606f0f4788120286f0690e9362d5ca991f27f12224c4a05246c190385b6bb81d928, 0x70c699c4422660d44ac8533842f9ba9600acc982980033c5c02b0002b2c24b015f65ac199c33e85661c2404c0a60001a02705b0f42490a09c1716b84f0000a02704e000060010450cc0d01683117e20c13c3d1e20480a1bc, 0x31c60dce36f64c6021595e7281219c42e2ea14c0017c30a3542980071108a11c2484b09a140532fac019db8089201e250cb0acdc4c718365ac98b00070005f6114238490961342838450c2b1807281580017f2fadbc2b000, 0x87a3c624449894050690e93786c5ab93f23e54c24911214d708d83207013d5384a5f04a097ad76bc51cbc00700e0019142234c01c8b0536a2c5cac8070010899100722d0f624c4a19708e124250a6e01c338884d0a02b371, 0x1e312224c4a1fa2508590a218038018060da0501c34a25a4bc5804901608c2cb2c01c001ad99e14a1f549049000085738380001e45f81818019c6382a0bc28d3e01400020c188660681144c84604e1503982d17e06009020, 0x26eae02980031e254280002f90946a98509e0000c0bf05a0d01888304e0380943d1e2b88118e9244509718490000a0280230002fc168310681984d09f1061503983708a1104e02b12224c1f83d1883006381804e00803c3d, 0x6220c138660682683982f0e0150210c008a2701589307a110638371230f47881204037e24449894488a104f5cc140888101dc14c2b17b6f41f81c83a5200e40003708c300228c7088d316387e178de82b00070ee185e901, 0x886a762299255222d4c178314e002b8002d8bf02642a8561202d800600cee1f4400b40002b83c730cacbc18a1ac15c0018d102e5c1e0c65040f0000280fe61595a941b83182b8002c05799a0560000a02f84f0000605f82d, 0x36cf5c0a84b04aea5d50900aa800329ea3706501322f1c69c5293fe3586cce31b74b672d0309d35a1600c9e209a7f8060080061583883516e6c0318e21e28650e8570b4379800e937908e2410c0fe4821242685016c72c42, 0x70003c0002801ada41820239c068db3d702a12c12ba97542402aa000ca7a8dc19404c8bc71a714a4ff8d61b338c6dd2d9cb40c274d6858032788269fe018020018560aecbdb20e010a3294a8570000a006b69060808e701a, 0x7ae05425825752ea848055400194f51b8328099178e34e2949ff1ac366718dba5b3968184e9ad0b0064f104d3fc0300400d6d200c31a1943a1583880f8901ac2b8b2008394860b71c46c03f9200dca755488b530614bc18a, 0xa006b69060808e701a36cf5c0a84b04aea5d50900aa800329ea3706501322f1c69c5293fe3586cce31b74b672d0309d35a1600c9e209a7f8060080061583883516e03c1e3986565e0c50d601e000140304047380d1b6, 0x6a2d30c180f0000856a80d0000a0181ce0346d9eb855370651000264e28080a9c60966dd2d9cb4a4ff8d620613a194f51ad0b08bcd98193c4035b487109a7f85b825752ea8480e30180200185601ed91978851c0a646500c, 0x1d0f47881204037e24449894124959292501381c8e937805c1904f0460a5728ed0b2030280ee672d3007b5f0a66fc7429c31a395940150003003389f0cc0d04d0700d211c228070bd0f6244498940e1a534f2223b806843, 0x87b12224c4a0204448801501c01c0caa40bc05caf00b01e4bc0d0000f22fc0c0c413e300338c701c01c1544887a1a8368170bc28d40819000085720170001144182d04e2fc1883f0040d04d07307a0bc38054084060588ad, 0x10609c3983d05e1c02a0420ce3004f8b31622b40a80e00e0a80902087b12224c4a2220407701a2564a49404e0a6a901185e01e57801acb0083940d0000882c4568371222247428f046000188340cc2684986718027c2a073, 0x891126252a40bc05c1995e1680e1a512d07607d4b0a504c000138830f20f4220c727407c1d27d03e0001383e0ba20c3985402a03a1ec4889312895929250139542e55484f49e00f33c579930250001e45f8180cc0d04989a, 0x6607d5799e2780540003418827c338c087a0682802502a03803c480d41b5560170bc098000c413e19c6001501c01e2443d0340941306a0daab00b85e034000338c01262704f88304e0081f83d18e0380d0255c405403c3d, 0x126300638660680540700787b12224c4a0bc05c1995e16803da512d25e02c2c9590522c08d81a0000d0210c707a19c6009f04e24c4e03e0ba1cc2a00e00f0f6244498940540d0501302d85b8255c40995205e01e05da503b, 0xe623c2101f15a01c150120410f6244498940ccaf0b404a0e13e38825a0ec0e12f114029428d90140004989c07a31c198b40280940006003e8880f8000562703382c03e0003389f04e20c2a0730040dc1e84508827015891, 0x52b0c8d91c2f6de0160000f22fc0c06710609c498540e631c1e80208c0dc1a0220cc01c518150540481043d8911262512d07607097a811302dc058592b20a56191b2385edbc0260001e45f8181380f46389f10609c49854, 0x654ce4bc03a0000a03783000031c3389f0e60f4380540840f82e82f11e0dc230ad0880680701704c01c518150240821ec488931287f0b62b814d5c2a52f633563a9c2b20b04380500a0000104606e0d0110660240802c959, 0x16e064050000f22fc0c09f0ce270498c018831c1e80e00e0aa1ec488931280d00a02e28c0283a06a1c45ba8100a0004f8c70ce0082283e0ba0f42101800e0380d00a02e28c0a8240240822443d016164ac830058ab4591bf, 0xe01502103708c060010532f6b1d8e9780b2ca80c80008a3006209f18e19c1f05d0040f42101800a0280380e8901b40b8a30bd0f43502e02a0900902055a02c2c82c1646fd953392f00280009c12631c1ec3d89112625035, 0xce31c1b84687a4a009020891126250b61fc14c271291fa28c1297b00cb1cac80a0001146209f18019c6382f0e00602103d01c01c120120410f6244498940141706d02e178518260143f8ae1bf6720645b0050001cc1e82f, 0x894e201c15e0c2031b035e2f00680007917e060418270e60f4178700a81084e0931622b44f8b387a014941298904ac07007054048104498943f85b0530140e0af0350c200c020231cab2c050001061082a0270e00bc1e873, 0xce31c1505e146a04030000f22fc0c08304e150338c713824c600c400e0a81243d891126250fd00a4a42701b0140682f0a304a050030982b202c1a8715020140008304e27c1f8020680600543d00a4a09482402408224449, 0xa0446244498940407701204002897853046570072cb02e360948040080003309a1263006209f04e20c1f8020680621ec4889312802810222140070070480481000b2bc1c40338802e4a4063606bc5e0050000f22fc0c0c0, 0x33c295600f00080004182705a2fc0c09c126300620730a80d01887987b12224c4a0144bcaf00f0da0cc0a8070543c48d0131d2a181c80e0001082a07005e0f43989a1261981a07917e0605989f03e2b41388300e0aa1e805, 0xcc0d04d07307a0bc3805408419c6383708c0481043d8911262500700a140888ee0144bc298041465ed638040000d0398540d20601783d18e0084d07087b12224c4a0144bc028ee0a005412012040e200215e6940348100e, 0x2b201c8bac351806c0380000431c1e842106060138bf0620b41a43d1e312224c4a16c0905b80b2b21657f8a80520481038770c01cbc9776ba01c00423213091bab6b8545b5bc42685001c000c70882681e8bc12ee1c02800, 0xa62588bac72b20285912b5860280006608c1082a07005e0f4398440440dc0c0040240802989622eb1cac82437e0659c80a0000601887908431c1e866044118488370a824c090200080140882487b12224c4a1302d85b80b, 0x58e02c3d035502028000180621e4380270a824c6004508c2441bc3d8911262500a1f40100880d09c06d3e07a58ea30ac80d0001982384606e0115a0ef58eb0cac80d0000bc380440cc0881e8420a81cc2303700804810448, 0x410f6244498940140380a0764a00e0065021e9479595e8b0c508050000f421002030090090208900345900a0b2565951bf6725e0c53140140000c0310f23103802f06e1186004513824e1ec48893128050fe08201008824, 0x4801cdfb392f045195059016a3caf0031de1dc8580a55210001800042b500500007a1081787008c0dc330471643f161ab41de01c000220882681e89612ee1c030000300c43c827126150600451222642303705a01008812, 0xe61501b8910cc11c3487087b12224c4a25e07094005008044120032b202d4795e1de029450fa006000398541261e4138180040dc4886608e1141a0310d20f82e8701890f41d80402312224c4a038a049792802408002b88, 0x7a0080c012040e201243d1e312224c4a16c2dda500b0b256414aff2e22a1a216701a000138540e631c1e8020300481000400c0141243d8911262512825e00c5bb4a016164ac8295fe01cb89bf68800c000180621e413893, 0xe60f42a0421343101787007c1746004500a03401812040010033880490f478c48893128039bf37cce4bc11465416563b4522e14c848ee0823f9baab02e412840b6c00e0002a07325601c0380010609c5f83105a0d0210c7, 0x5720100003708c088330470e60f42a04205e1c0348271060fc010340300900902087b12224c4a008015c40060060340395958e45c778531fc3e80595e0144a4063606bc5e00180010609c5f82d0680601880206e11833022, 0x85658e8b22b84ac7e28c69c0ccc08616b66785293c208ad4018000f2060418440840dc4889c1260f4638730a81c01781204000c9c38870c2f0d344887b126250cb03a091a98fe25e2d8ae28f6280d4c0b5b33c2949e104, 0x1060c41e8450883104e02b08424c600c703000c02c228743c4da9730dc0219119f00c000018f500a000019970080000c0830f21102109106e24c4e03d18e1cc2a07005f0f624449894048100240064e00e8cb710699c30bc, 0x2fa02800008008016140080000200200584c0200000100c37c040000080601a08304e0c4168bf07a114220c41380ac2109318031c0300300e0149a1b522a530b986e6443480099f0020000300360001c0002d0080d05f827, 0xa824c2e88d2d6c000611025a03c1911b5ca0794380f000c9593b5a2ba03c0030e6925780700005a0101a0bf04e20c188180061b8d3167672cfc8b00d000014019a8342030000032d6d017f9af016000018052d6c0188b17, 0x1cc020180cc088018931383106009f0680b4188bf04e20c0296b1bf09a141a6270c00060a82ca034b3b7560c598849172f6c6c1986d0a44b4881490705780715a0125b82880f6085740480010609c0183108a01433034, 0xa0103302216227c5981f15a2a06fc26850595ba96e212679ca1172f63a0082cf1b4040000215d4040000340300c42291501eab0078000501e0078000060601a08304e0c4168bf2d602c543000180240693422a53069009, 0x2365f4541a201a67c969102920c02880f1be69a131382cf0a00816555edd4ae8b92cc425999172f60cc368b401c024000050cc0d01f0450e620c0103f13e174468541260c88daac55e1c898291070b94ae80e50e07807000, 0x60601a08304e0c4168bf0145ad8000c0162a00680e268454a60d20160000196b012c20051a6634598070000041141a02d0622fc138830e60600280407c174210030cc0884989c1883001e8c70145ad800090b2c8d7f832, 0x66902c802000024030030100600084207a0bc380540e6c1dbb374384c6cb03321f84ac590a86dc059cd0c520c5055b00a0000083300300a0d0188452d6c000500966a02c2cb235fe0c88d8a801a038cf91001e0c004800, 0x6cc40780001600d9900e00002c0180660c0300000a0125800580008831c0400600400c0083d0841503982f0e0ccd84b1b170709ba8ff2645a18d0b22563f15980a00001804003002025bb374384c6cb000a00400800002, 0x60149a1b522a530b99741a4c88cf80f0000f4220c70160180180c0562700080f0200380c0021883005c0be2e40d9c427b2ce1d5bb80e0000384e0930140cc0700001400c600c40121d00800001c1080783d16403c0000b, 0x18a418a0ab601a0000c04207a31c048030a81cc1787034c59dbb8b91fe4c8849662f6c698d8b42c0cc4958fc5660400000500802401b00150034078df84d0a0b2b7560c424b017b636034000450300101a08304e0c4168bf, 0x5a0101a0bf04e20c0c03101b08a1d06e01e0100000305a0101a0bf04e20c0c0316000343700f01a0000280401200c0c04207a0bc380540e60346fc2685004183b766e90aa159c2090c6cb03320982c8958fc2ecdb80b39a, 0xcc010038030100d01683117e09c41805012d099c33e2224b4a48522ea38028b4a304678020000080240515f0120000400b098020000080061200400001802001c2b01000005801006c600180000801403b516985f402000, 0x2001004060b380100000c00b88002000028080065d40180001c0259c005000010070096880100000e00801000006]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 1581345 628384 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1374 88 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 628384 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 244640) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005a471000564710005e2710, 0x564810005e281000568710005e6710, 0x5e2910005e6810005e4810005a4810, 0x5e6910005e4910005a491000564910, 0x564618005e2618005a931000569310, 0x5a661800566618005e4618005a4618, 0x564818005e2818005a861800568618, 0x5e6818005a6818005e4818005a4818, 0x5e4918005a491800564918005e2918, 0x568918005e6918005a691800566918, 0x5e2520005a931800569318005a8918, 0x566520005e4520005a452000564520, 0x564720005e2720005a8520005a6520, 0x5a67200056672000526720005a4720, 0x5e2920005a872000568720005e6720, 0x568920005e4920005a492000564920, 0x5e2628005a932000569320005a8920, 0x5a8628005e4628005a462800564628, 0x5e4828005a482800564828005e2828, 0x5e2730005a932800569328005e6828, 0x526730005e4730005a473000564730, 0x5a933000569330005a8730005a6730, 0x5a934000569340005a933800569338, 0x990620108906201005a934800569348, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109946201, 0xbd462010b4462010ac4620109c46201, 0xb1882010a9882010998820109188201, 0xac4a2010a44a20109c4a2010b988201, 0x9c4c2010bd8a2010bd4a2010b44a201, 0x9ca22010bd8c2010bd4c2010b44c201, 0x9c883010bdaa2010b5622010a4a2201, 0xbd883010bd483010bd083010a488301, 0xb9ca3010b1ca3010a9ca301091ca301, 0xac4e3010bd8a3010bd4a3010bd0a301, 0xbd4e3010bd0e3010a48e30109c8e301, 0xb5623010a4a230109ca23010bd8e301, 0xbd0c4010ba0c4010920c4010bdaa301, 0xbdaa40109c904010bd8c4010bd4c401, 0xaa4e5010a24e50109a4e5010924e501, 0xb4525010ac525010ba4e5010b24e501, 0xbd925010bd525010bd125010a492501, 0xbdaa5010b5625010a4a250109ca2501, 0xba506010b2506010aa5060109250601, 0xbd126010b4526010bd506010b550601, 0xa4a260109ca26010bd926010bd52601, 0xaa50701092507010bdaa6010b562601, 0xbd907010bd5070109c907010ba50701, 0x9ca27010bd927010bd527010bd12701, 0x9c928010bdaa7010b5627010a4a2701, 0xa4a280109ca28010bd928010bd52801, 0xa4a290109ca29010bdaa8010b562801, 0xc000000040bdaa9010b562901, 0x540000003c0000003400000024, 0xa4000000840000006c00000064, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5d4000005bc000005a40000059c, 0x774000005fc000005ec000005e4, 0x8a40000089c000008940000088c, 0x904000008ec000008d4000008bc, 0xab4000009940000092c00000924, 0xbb400000aec00000adc00000ac4, 0xde400000dd400000cdc00000cd4, 0xefc00000ef400000dec]
private def c_1_0 : List Nat := [0x7fc1dcef0753bdd6ee2c0016eb82b961725700045bef48241deaf87cbe9f6fc7ebf802120f04c42b03e000be68318b0240083c11fe0c0081d7a01001f0fa11091f8220069b94be5f, 0x358703c096732400b80f2595a3d690f81c626480160bd282e0007c78960c21c3eb259cb05e888129d3581026125b8003c0a091f40096568f5a43e07188c200068887a611e800bef4, 0x2f0f800cf68174bcd12f000480f09160005f3e3c4b03e7238dc4b769885c0e11f000f8f12c32424d35c0292cad1eb487c0e310f8005f090f01ead4e828089744111a6006489042ad, 0xa088c4620018822010905848b531000be58692d41c1609004d6d46ab5888a22994188c52c968c2620031d8c5030800f83e56984b03e000f8f81c3eb389609338f800573e2dc7c58, 0x389e866ff6304404b700004081157000be622f0f828ae0e2ecce1135ad5743c291c52e04488844ec81002cd267000404e69138002c534424488525c9ac00df008482c215a99c003e, 0x2907922100017cce622f0f828bb35ae8a487232dc08c82e8954a4f2419568101e1c408004881160a26488008002f8b09a713282d92002f8f0e2970602c220448884406902000beae, 0x668283c4934040001c0eb399a1e249a014070881c003e0a188081c08010001012a74d6ba5b9482000128588e8b2312d6225000413a250b11d1010002e964460f1311625001ad74b2, 0x2c968c20c001f12cad2c0f446d2038000807020000e0c0a05572ba22058248800ab822bb2c08846d203800200756888461c69344486307830220c00088463f69070006d4b0703ace, 0x2e0f400cb6616c4a00092415c2400054461008000201c08000b02408848021c0017c08d25b058240108834d4d46ab5888a22814d88c52c968c2100005572ba2205824885714188c5, 0x38303a230e32820003e878221200830005f0201c18102f2eca2240b0947a3c1f084e29713b20400b3481c00df00884243e0017d60242486d448c570cce23d000959a3d1280196cc, 0x2f8100e954a351aad609841600c0d89408000201d28950e084bc100017c08070e8319c102f0582208331f8d44a6a275aa1e3608560d60981c000108ab806c00f001e8ff1f2e02c00, 0x4aa2c2c2a46814c0651c8c508160017d168844a38203342208641600310b4596304000ae00844140505af816002fb5036d58240e0ad66bc0a0cd880b66000c00249262a15a500e00, 0x80cca082028786c6e0c1516c9a5a1040a000e2f93c1f132bd50d224175681e002b91a65028140016442b8568d02980ca390e2983a8a418c03a00148a1a41d0013c9cac0e00110ae, 0x2804220c442f4420f2f004005f0201c0ad46ab595c0c199412e0c00314200c000302401088284a49442b9760507814005f0201c181200844142524a20161657351aad60ea251c1c, 0x84c2c7e336d36db8dd06214207b3f834041663a58a4010000810bc0b0012eb02f0fe0e110700da2c063834127a4b144200083844bcde06039a20d3b1e88a0c001dcf646060000807, 0x518480001061d0200000b981800021140e00021180a0000810080054aa89c4f55810005f0201da8d56b01402441625c02002f8100e056a355acd76c00424135825c430784428bc11, 0x2b8901c0359a848c260000418043a95cf246120003e01063b03e001007cbeea0f8003e5f74880000c00ba03e000c0843c0006004c81800040bc120b048001106858000c088440001, 0x4404513d0e400180f8440827018b06c2176978ae0e59a848c270008008b05c11cae3600010304c0d8945800060043e18021d448ed09884e27b580bc8c4c4b09c001f08811da5e, 0x22a1940141caf4324c1286400185e86c7a3b408a032b40c801828f140f400182f88478391d90d1e80150e400984086472001017c08111309cc62f198f17a4c4b11c72c72900cf627, 0x10d0a26f0d00022040c17c8e275709832c701145746f2321d42151408478390d0ad308021064008f408e872005e8b0508f408e850000d0a5682800044084713ab84c5201ae8e051, 0x1000220c63b0004093f008000c020443227570bc34c7010d0fc9c172841cad05025801a0003008115700c6a7e4e0085aa006ab414085f868001113ab8321a639480635380640011, 0xf81030360100d760f2ba59da2f1098c10000880c12ce0400c0001060102208251d010000083008113a9f896086700c001113ab8321a4b028040200044080c0080806753f12c10ce, 0x691141cab3d91812000f845dad11203834000f97c40110202098022ba59daee79bbde4f00c800085f0f844043601aec1e08239c4123c06bb5a22407020000c00810e8453d0240011, 0x691141cab231c05c0610850469503000102c012044295488a91a801c084002915b051a1a10800b45963868000c008c882734f8180c002f844020423808104c5d8b0c6090686878b5, 0x7ad41a6f168b03495480ad1a801b8680011008300847031d08aba0102098bb0483d6a0d160f4541a4686800040102098bb16054449506800220102008104c5d8241e471603584b5, 0x260641206059c89abe5d83c8e243c0396c462aa841a000083022040102098bb238241e063a1f88a0e5d1bd6ac316834348e4095880b4030002201060108e063a1157402041317609, 0xc91c1206058cce44d06bb434f279a6c42ab230c534020017c401f0880418040413032090302ce44d01035da1a793cd3633239146099108003e5f103b9e0ef0d000020c088100408, 0x4d028622511024161b11800020c3908800024508400024406c000234064001e032c0100938894140d00044140a0006036090017c40330400004a203000405f0607c220102008104c, 0x5089761c0788c3a0b000083a1d000091223000441e0f00008381c0000916210000556170000418750a0000aba038481a190d88410144ba68460b12a00dc1709000082e128012e71, 0x24021e0080004a80480016120604c12032f2ec3c530301800187b84c000c7b03000180984800120a02c1a5e008381600088381c0000a9002000905c0eba0c86c42ae040552e0b, 0xc0a050007dda0500004ae030002c02190d94c0abb018280200058043602120641c0f04b480a165c8400e0500080a0020002c24240303802055cacc0e1e080082c01000094e02, 0x80200a580200010181402000140497010000e03010080007040140009023cc080002810080002045e4040000c0a1a028000e065702400060c81800060d81c0003028481a06]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 1581345 244640 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 202 39 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 244640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1547936) = true := by decide
private def ptags_2 : List Nat := [0x5a4b50005e2b50005a2b500007c063, 0x5ed150005ecb50005e6b50005e4b50, 0x5ed158005ed350005e9350005ed250, 0x5a4d60005a2d60005ed358005ed258, 0x5a2e60005a6d6000526d60005e4d60, 0x5a6e60005e4e60005a4e60005e2e60, 0x5e2f68005a2f68005e9360005ed260, 0x5ed168005a6f68005e4f68005a4f68, 0x5a3070005ed368005e9368005ed268, 0x5ed270005ed170005e7070005e3070, 0x5e5078005e3078005a3078005ed370, 0x5ed180005ed378005ed278005ed178, 0x3a902005ed380005e9380005ed280, 0x3b1020006a9020006290200042902, 0x439020006b1020006310200043102, 0x621820004a182000421820003a182, 0x4b9820006b182000631820006a182, 0x653020006aa0200062a0200042a02, 0x6290a0004290a0003a90a0004c382, 0x6310a0004310a0003b10a0006a90a, 0x4a18a0004218a0003a18a0006b10a, 0x6b18a0006318a0006a18a0006218a, 0x4c20a0006aa0a00062a0a00042a0a, 0x43b120004ba9200043a920004c38a, 0x4bb1a00043a1a000543920004c392, 0x4c3a200043aa20005439a0004c39a, 0xff4000543b20004c3b20004c3aa, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x11340000112c0000111400001104, 0x116c00001164000011540000113c, 0x132c000013240000119400001184, 0x138c000013740000135c00001344, 0x155400001544000013b4000013ac, 0x159400001584000015640000155c, 0x17840000177400001764000015a4, 0x188c00001884000017ac0000179c, 0x234c000023340000231c00001984, 0x23740000236c0000236400002354, 0x238c0000237c]
private def c_2_0 : List Nat := [0x1212008e4e3896979901719a7677796e7001007a7979008e4e3896979901899a716e7093008e4e389697999301949b89008e939c889489010100719c6c6d6f9c, 0x2827296827005a46027a0009080b4909008e61621a71304e38310250571333003a421331003031336a30008e4e383b510371008e8f9389929190017b65666162, 0x8e8f93899291904e3861621a71303364329442482199030a563f260a001271309442218e4e388937412d277a99007130128e4e3889090237572d217a41279400, 0x718f9021710058430590005e245540048f0030255e6421710041560564005742045e007f5e61621a263d514d2b48006c3352033d006c3d33003b372b260012, 0x78760e50571b480f0f000e0c0e000d0e5d0e007916364c070700465a07790021101b4c0d585625770075767776007879780087484b00888b8a4800354b487135, 0x761b2a2d4248090800358d8c4b71457e7d7c7876770f2a2d4248080b490800374717480078768c4b0f111c264d070f000f4358070f0030250f0f004156073d8c, 0x520b0c0f2d101655400208004c36022d00086c6e70746773720f002d2f690c000b4d11195830503a020b000c033711194350300b00358d8c4b08597e7d7c780f, 0x100384e120a010c0f01008e4e386a6b0f320b1e5843030f008e600f000b1e2c4358030c000889018e4e380b7c0c7d2d7e101945595e303b5105010035086c33, 0x1b00013e530f1b0f00309012166c245540041b0065662216003e530f5e120f0023206512003e6490256c630f00421b7576780a657b31610c0001081d0a008e01, 0x292824682000302005581e215b552928246820000b1e2e22585630271046020b000e031020220030431e21475529282468200050571010009e757f876d736f72, 0x87989d9a22000195080b050d03373b2c20004d512c0d000108394f0405002004040004571d215a2741560504000d04421d21465627040030200d04581e215b40, 0x6f2200010f080b86851b33758081878284831000106c33520b0b00220e1024555a1d10002258562522001e114d22000195969774081b0b202261621a1b000175, 0x543f060500010f081b0b05103c346162041a0d260e0922235057311d444606185c0400010f1b1034080b61621a26050d33242a792300010f1b1034747372336d, 0xe260704085b04000105260706570e045b080500011c16081e080004171561621a040001434125070009420c460527560605002112060004093a074614613118, 0xc000443583d0b00047f0800043307000504520600046c05000104874a34050607035658250400010487344a050257552405000142402405000105242a465a09, 0x1000607050408010341277a0b30423a0a650c311f195f2609000605040708010b30093d423a56277a0a650c311f035f2b03009509033a4d1903006c7f656113, 0x201031a010001086101000108620200020103110100020720030001051602000607050408010b300341277a090257500a650c131f195f26]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 1581345 1547936 autsM_0 autsA_0 autsB_2 specs_2 [] 8 8 255 63 114 28 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1547936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1048288) = true := by decide
private def ptags_3 : List Nat := [0x5e4c50005aab50005e4b50005a4b50, 0x5a2f5800562f58005e9350005eb250, 0x5eb158005ab158005a4f58005e2f58, 0x5ab458005e9358005eb258005ab258, 0x5ab160005e3060005a306000563060, 0x5ab460005e9360005ab260005eb160, 0x562f6800564e68005e2e68005a2e68, 0x5eb168005ab168005e2f68005a2f68, 0x5ab468005e9368005eb268005ab268, 0x565070005e3070005a307000563070, 0x5eb270005ab270005eb170005ab170, 0x5eb178005ab178005eb470005ab470, 0x5eb478005ab478005eb278005ab278, 0x5eb280005ab280005eb180005ab180, 0x5b1820003b182005eb480005ab480, 0x3aa020006e1820006b18200063182, 0x6e2020006aa0200062a020005aa02, 0x6b282000632820005b2820003b282, 0x3990a000543820004c3820006e282, 0x3a10a0006990a0006190a0005990a, 0x4318a0006e10a0005a10a0004210a, 0x6e20a0006b18a0006318a0005b18a, 0x6e1920005438a0004c38a0006e30a, 0x6aa1200062a120005aa1200042a12, 0x4c39a000543920004c3920006e292, 0x543aa0006e32a000543a20005439a, 0x101c0000100400000ff4000543b2, 0x110400001054000010440000102c, 0x113c000011340000112c00001114, 0x176400001544000013240000114c, 0x188c000018840000177c00001774, 0x1984000018bc000018ac0000189c, 0x1dd400001dcc00001dc400001ba4, 0x1df400001dec00001de400001ddc, 0x1ed4]
private def c_3_0 : List Nat := [0x6050500894a4b0606006c813b45826d1a3f1d19426c00826c813b4543441e193f6d0044824400787b6b6c6c003b7c7f7d7e6c006a4c506b6c6d6e76456f6b, 0x7304d141561070081453b1c3000453b077571747207003032346808006c0506813b452f1d46313d56838508013301005a5b0f33003537396931002f3133682f, 0x3b094c330e4d551132006465232300804540464125070081010100453b6c010507463130670f1e01003e570602095a5b0f0f0036303000383a693000016b8108, 0x9784007008209330e55341e1f3f0900822d3f232234002124652d0085532b006a6b4c5019263d1900292b2d6629000507463130470f831e2322328559070077, 0x277879401c7a2d5056138586618837001760133600436006046263171700070831306735000709054631306707008249090001078284424729193126125e152b, 0x5733020900013707080905353c5f6129267879401c7a2d504e1552100d5b1c00013707080905353c36277879401c7a5013126138000107080905353c47678336, 0x500d000b0d105b0b00080131460582484384270913122b1c550c0e000c0e330c0034201f5c1c006a500900072f0800070809070001090637381c126a17504c1a, 0x2023020007515d0a0a004406020a580a002c2e660e000136272c2e660d0008010e0c0b59303646270d05031382888487030001080c3013462b5305840303006a, 0x40a11154655051c02000801061709412705480a006a5029062a46440506006a6b502506001416186304000801035e4d290d48060546250e60040a281b540257, 0x8410300010806030008010203290478400e4405463130110f1e23224d320b590100010829252a46440504000801415e05041115821c84552b0c030001080302, 0x307040205020082846c05063f1d4c134f322124650500061e0600707172234c221373328587538806007071726c8240732719440500016a04000305030003, 0x201034401000401190100038204000205041a020004014c04000109050003023e02]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 666115 1048288 autsM_0 autsA_1 autsB_3 specs_3 [] 8 8 255 63 80 25 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1048288 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_3 G hModel
