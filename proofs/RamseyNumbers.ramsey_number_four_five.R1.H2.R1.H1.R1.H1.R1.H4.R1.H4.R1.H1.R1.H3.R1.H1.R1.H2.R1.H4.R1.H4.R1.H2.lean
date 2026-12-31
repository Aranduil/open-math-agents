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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 746529) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 494368) = true := by decide
private def ptags_0 : List Nat := [0x1001718b000650630006e14b0006e04b, 0xc01728b1c03918b1c02d18b1803518b, 0x1c03928b1c03528b1c01728b0c02d28b, 0x2d47101801b38b1801738b1002d38b, 0x4187100059671000516710004d6710, 0x5a47100059c7100055c71000598710, 0x5e67100056671000526710005e4710, 0x594810003d4810005e871000568710, 0x55e810005dc8100059881000558810, 0x566810005e4810005a4810005e2810, 0x496910005e881000568810005e6810, 0x55e9100049c9100059891000498910, 0x5e4910005a4910005e29100059e910, 0x5d6a10005e8910005e691000526910, 0x560b10005e4a10005a4a100051ea10, 0x5a4c100059ac100049ac10005e4b10, 0x59ed10004ded10005e8c10005e4c10, 0x5a4e10004a0e100059ee10005a4d10, 0x569310005a5010005a4f10005e4e10, 0x4566180059461800454618005e9310, 0x45c6180045a6180059861800458618, 0x5e2618004606180045e6180049c618, 0x56661800526618005e4618005a4618, 0x454818005e861800568618005e6618, 0x45a818004588180045681800554818, 0x4608180045e8180055c8180045c818, 0x5e681800566818005e4818005e2818, 0x49491800454918005e881800568818, 0x45a918004989180045891800456918, 0x59e9180045e9180049c9180045c918, 0x5e4918005e2918004a091800460918, 0x5e891800568918005e691800566918, 0x45ea1800596a1800496a1800456a18, 0x460b18005a4a180059ea180049ea18, 0x460c180059ac180049ac180045ac18, 0x566c18005e4c18005a4c18004a0c18, 0x4a0e1800460e180045ee180045ed18, 0x458520004565200045452000569318, 0x49c5200045c5200045a52000598520, 0x5de5200059e5200045e5200059c520, 0x5e4520005a4520005e252000460520, 0x568520005e65200056652000526520, 0x4567200059472000454720005e8520, 0x45a720005987200045872000596720, 0x5e2720004607200045e7200045c720, 0x494920004549200056872000566720, 0x45a920004989200045892000456920, 0x4609200045e9200045c9200055a920, 0x56692000526920005e2920004a0920, 0x5e2a200045ea2000456a2000568920, 0x45ac20005e2b2000460b20005a4a20, 0x5e2c20004a0c2000460c200049ac20, 0x5e2d200059ed200045ed20005a4c20, 0x5e2e2000460e200045ee20005a4d20, 0x5e3020005a4f20005e2f20005a4e20, 0x454628003d462800569320005a5020, 0x598628004586280045662800594628, 0x59c6280045c6280045a628003da628, 0x5de6280059e6280055e6280045e628, 0x5a4628005e2628005a062800460628, 0x3d4828005e8628005e6628005e4628, 0x458828004568280059482800454828, 0x45c8280045a828003da82800598828, 0x4de8280049e8280045e8280059c828, 0x5de8280059e8280055e8280051e828, 0x566828005e4828005e282800460828, 0x456a28005e882800568828005e6828, 0x5a4a28005dea280059ea2800596a28, 0x5e4b28005a0b2800460b28005e4a28, 0x59ac280045ac28005e8b28005e6b28, 0x5e4c28005a4c28005a0c2800460c28, 0x45ee28005a4d280059ed280045ed28, 0x4a0e2800460e28005dee280059ee28, 0x5e4f28005a4f28005e4e28005a4e28, 0x454730005e932800569328005a5028, 0x598730004587300045673000594730, 0x45e7300059c7300045c7300045a730, 0x568730005e4730005e273000460730, 0x51ea300045ea3000596a3000456a30, 0x460b30005a4a30005e2a300059ea30, 0x59ac30004dac300045ac30005e2b30, 0x45ed30005a4c30005e2c3000460c30, 0x460e300045ee30005a4d30005e2d30, 0x5a4f30005e2f30005a4e30005e2e30, 0x5a5030005e303000568f3000566f30, 0x556a3800456a38005e933000569330, 0x5e2a380059ea380045ea3800596a38, 0x566b38005e2b3800460b38005e8a38, 0x5e2c3800560c3800460c380045ac38, 0x5e2d380045ed3800568c3800566c38, 0x5e2e3800460e38005dee380045ee38, 0x5e3038005e2f38005e6e3800566e38, 0x456a40005e933800569338005e7038, 0x49ea400045ea4000596a4000556a40, 0x5e8a4000568a40005e2a400059ea40, 0x45ac4000568b40005e2b4000460b40, 0x568c4000566c40005e2c4000460c40, 0x59ee400045ee40005e2d400045ed40, 0x5e0e40005a0e4000460e40005dee40, 0x5e3040005e2f40005e8e40005e2e40, 0x496a4800456a48005e934000569340, 0x5e2b4800460b48005e2a480045ea48, 0x45ed48005e2c4800460c480045ac48, 0x4a0e4800460e480045ee48005e2d48, 0x569348005e3048005e2f48005e2e48, 0x5e4b50005a4b50005e2b50005e9348, 0x5e2f50005e8b5000568b5000526b50, 0x568f5000526f50005e4f50005a4f50, 0x5a5058005e3058005e935000569350, 0x569058005e70580056705800527058, 0x5a4d60005e2d60005e935800569358, 0x5e8d60005e6d6000566d60005e4d60, 0x567060005e5060005a5060005e3060, 0x5e4f68005e2f68005e936000569360, 0x5e93680056936800568f6800566f68, 0x566f70005e4f70005a4f70005e2f70, 0x5a5070005e3070005e8f70005e6f70, 0x569370005e707000567070005e5070, 0x5e93800056938000569378005e9370, 0xb9062010a1062010990620108906201, 0xb9462010a1462010994620108946201, 0xbd462010ac462010a44620109c46201, 0xbd482010b9882010a18820109988201, 0xbd4a2010ac4a2010a44a20109c4a201, 0xb4e22010aca22010a4a220109ca2201, 0xbd883010bd483010b5622010b522201, 0xa9ca3010a1ca301099ca301091ca301, 0x9c8e3010bd8a3010bd4a3010b9ca301, 0xbd4e3010b50e3010b4ce3010a48e301, 0xaca23010a4a230109ca23010bd8e301, 0xbdaa3010b5623010b5223010b4e2301, 0xba0c4010a20c40109a0c4010920c401, 0xbd4c4010ac8c4010a48c40109c8c401, 0xbdaa4010bd904010a49040109c90401, 0xaa4e5010a24e50109a4e5010924e501, 0xac8e5010a48e50109c8e5010ba4e501, 0xa4a250109ca25010bd925010bd4e501, 0xb5625010b5225010b4e25010aca2501, 0xb2506010a25060109a5060109250601, 0xac906010a49060109c906010ba50601, 0xa49260109c926010b5106010b4d0601, 0xaca26010a4a260109ca26010bd92601, 0x92507010b5626010b5226010b4e2601, 0x9c907010ba507010b2507010a250701, 0xb5107010b4d07010ac907010a490701, 0xb4d27010a49270109c927010bd90701, 0xa4a270109ca27010bd927010b512701, 0x9c928010bdaa7010b5227010b4e2701, 0xb5128010b4d28010ac928010a492801, 0xb5228010b4e28010a4a280109ca2801, 0xaca29010a4a290109ca29010bdaa801, 0xbdaa9010b5629010b5229010b4e2901, 0x62c8311082883110728831106288311, 0x62ca3110728a3110628a31107ac8311, 0x7b1631108b14311073143110730a311, 0x6a8c4110628c4110a3d831109bd8311, 0x7acc411062cc4110828c4110728c411, 0x7314411083cc41107b0c4110730c411, 0x9b1451108b145110731451107354411, 0x8b9451108b54511083545110ab14511, 0x8c1e51107b1651108c145110ab94511, 0xa31461109b1461108b1461107314611, 0xbb144190731441907b166110a394611, 0xbc144190bb944190bb5441908354419, 0xbb564190735641907b1641907316419, 0xbc1a4190bbd84190bbd64190bb96419, 0x828e51906a8e5190628e5190bc1e419, 0x7ace519072ce51906ace519062ce519, 0x834e5190734e51907b0e5190730e519, 0xbb945190bb54519073545190bb14519, 0xbb565190bb1651907b165190bc14519, 0xbbd85190bb985190bbd65190bb96519, 0x73147190bc1e5190bc1a5190bb9a519, 0x731671908354719073547190bb14719, 0xbb56719093567190735671907b16719, 0xbb9a7190bbd87190bb987190bbd6719, 0x6a90621062906210bc1e7190bc1a719, 0x6ad0621062d06210829062107290621, 0x7b106210731062107ad0621072d0621, 0x7314621083d06210835062107350621, 0xbb946210bb54621073546210bb14621, 0xbb1662107b16621073166210bc14621, 0x93d66210bb966210bb5662107356621, 0xbb9a6210bbd86210bb986210bbd6621, 0x735482109314821073148210bc1e621, 0xbc1482109b948210939482108354821, 0x9b968210735682107b1682107316821, 0xbc1a8210939a8210bbd6821093d6821, 0x6a92729062927290bc1e8210941e821, 0x72d272906ad2729062d272908292729, 0x735272907b127290731272907ad2729, 0x735472907314729083d272908352729, 0x73567290931672907b1672907316729, 0x9398729093d67290939672909356729, 0xbb949290bb549290bb14929093d8729, 0x9b1692907b16929073169290bc14929, 0xbb969290bb56929073569290a316929, 0xbb9a9290bbd89290bb989290bbd6929, 0x6a92831062928310bc1e9290bc1a929, 0x72d283106ad2831062d283107292831, 0x735283107b128310731283107ad2831, 0x735483107314831083d283108352831, 0x7b16831073168310b41483108354831, 0x93d68310b3568310935683107356831, 0x73549310bb149310931493107314931, 0xbb94931093949310bb5493108354931, 0x931693107b16931073169310bc14931, 0xbb969310bb56931073569310bb16931, 0x939a9310bbd89310bbd6931093d6931, 0xbc1e9310941e9310bc1a9310bb9a931, 0x6ad2839062d283906a9283906292839, 0x7b128390731283907ad2839072d2839, 0x7314839083d28390835283907352839, 0x939483908354839073548390bb14839, 0x931683907b16839073168390bc14839, 0x93968390bb568390935683907356839, 0x93d88390bb9883909398839093d6839, 0xbc1a8390941a8390bb9a8390bbd8839, 0x73549390bb149390bc1e8390941e839, 0xbb569390735693907b1693908354939, 0x93d89390bb989390bbd6939093d6939, 0xbc1e9390941e9390bc1a9390bbd8939, 0x3a10209b969410735694107b16941, 0x6a102000521020004a10200042102, 0x6d9020005c1020005b9020004b902, 0x5a1820004a1820003a1820006e102, 0x4b182000431820003b1820006a182, 0x649820005b9820006b1820005b182, 0x4bb020006e1820006d98200065182, 0x6db02000543020004c30200053b02, 0x64b820005c382000543820004c382, 0x4210a0006e58200065b8200065382, 0x6210a0005a10a0005210a0004a10a, 0x6a90a0006290a0004290a0006a10a, 0x6e10a0006d90a0006510a0006490a, 0x6218a0005218a0004a18a0004218a, 0x5c18a0005418a0004c18a0006a18a, 0x6e20a0004c20a0006d98a0006498a, 0x64a8a0005c28a0005428a0004c28a, 0x4c38a0006e28a0006da8a0006528a, 0x6538a00064b8a0005c38a0005438a, 0x542920006e212000652120006e58a, 0x543920004c3920006e2920005c292, 0x65b920006539200064b920005c392, 0x6531a0005431a0006e21a0006e592, 0x64b9a0005c39a0005439a0004c39a, 0x4c3a20006e59a00065b9a0006539a, 0x653a200064ba20005c3a2000543a2, 0x5432a0004c32a0006e5a200065ba2, 0x4c3aa0006e32a0006db2a0005c32a, 0x653aa00064baa0005c3aa000543aa, 0x543b20004c3b20006e5aa00065baa, 0x65bb2000653b200064bb20005c3b2, 0x240000000c000000040006e5b2, 0x4c000000440000003c00000034, 0x840000006c0000006400000054, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x5a400000594000005740000056c, 0x5fc000005ec000005d4000005bc, 0x7740000062c0000061c00000604, 0x9a4000009940000089c00000894, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xaec00000adc00000ac400000ab4, 0xffc00000ff400000dd400000bb4, 0x1054000010440000102c00001014, 0x110400001084000010740000105c, 0x11240000111c000011140000110c, 0x116400001154000011440000113c, 0x118c00001184000011740000116c, 0x11bc000011ac0000119c00001194, 0x1214000011f4000011ec000011cc, 0x12340000122c000012240000121c, 0x12740000126c000012640000124c, 0x132c000013240000128c0000127c, 0x1354000013440000133c00001334]
private def c_0_0 : List Nat := [0x4a7d51683204a000f91eb45a308fa80086304e0286904a418f2025001082099361de160fe9f300096a191f53e27c8001f13e47cc261f10010c92d8333e87d4001f43ea7d8261f40009752f25f34896c0025a4b6970d225a, 0x81c83a564468900022544688c002234484a9118004109552b0003c079051255000094eea08000fd8ee9dd00081813a07000094f8a060009552b1923ec001041f33e60010320712a7cc000253c20c8001f280b04a119f3, 0x46e0010440841600012c0680e8280020941482c4aa09000819268193d64d89ba3626e0011b23846c0011b2372aa8d8002081689352700040c7d12d01849a938b9a4d00092d261734b4000129f43e8000fb2070d4890f2225, 0x47664814a604829680f25b12a7dcff25c4346906222b3d216c62000210299211e916c16cf525c000094f325b000094f2a5a0008181a23b000818fa033474001049f34708d82ca390008e11da380008e51d15547000104409, 0x389751d23b4829692f26046a64815a5f0b296d06a2e12b044fb9fe0102a062a1b1880010420d3d477caa85b460778f106d16a020fe00800081a0825f00081a07a5e0007ca0725d0007ca069a40007f52713740e8f12023a, 0xd8794360003d67809b1f73f8000129f73c27cc3505a3ec8a48307c43a7dc000690b108a109f700084116955348000f92081845540003220c310620003fa9389ba4d4ac7cd04a0a4168dd1c936816842062071886911e173, 0x41a2900024e148784fe86a0007cc191061881a91e02704e00013a4e3c209c001f24100946123f43a288f0a230d241cfb1e10008e41920a4168de051fc26e09d0e827000818f902506809c3d86c4a00d83f1e504e00012829, 0x7eefe0370003e6894620270d8168138004127ccd20c404e1b11d07c0b28d41380014881d14a3b3ec1a41906c20c875271374805cd2082b0dc96c3600046c29083a4e49a4d8f58a4000784fb9eb20e000f01e44ac88c35107, 0xd88fc349073ec81c3600049c4dc361a43d61a5039f60d80003606e0b01691c3f93f23c09506c0008a09512a0008991392a2540011b06c3ee1611686c0007c83d9f70003bc621fd3c200126936188001fca390dc29000208, 0x3e61f0ab05d4687944004c3cc82c001f24148fd0807b1de7f50500020c1a4fea0a000818fa02604c000fa2064468a4132193ee7f0001f440c0950401848a0652a9f50b04da03407815022049f70007c83d85a3e641c001f7, 0x4b65c84023d01c0011b1554143bcfe9e53ce1ad2d22901c7e905a474680682fa5b01c000f295534a20119a5b2ac1340d20f3d87ec5420b000094f39e70007c81287b3e61f105a3334a1f91a1e50be130f31e50007c81287b, 0x48c8ccf805d01e968fd81a01c0011b0ef3fa794aaa0a01c17cd288048c8cd2d85d06e968f820b01c000f295548e8d0ab05f4668392d87e4b40d80d1f03d87e85305f0008d8aaa0a1de7f4f29e70d6968072213e00d826a46, 0x3fa17477a0a3487d91205d0008205105d00003c360320000c81380e01e000521a41de310f0a1d0d841c071f30f8038001a446c7f1148264b27dc6200e4ae960c880e0008d877a292aa828fe9e53ce038c886d0be96cd2837, 0x100295e0bc434e3bc0039a14a294003997366c452800738e79ce9b110000219c3c8a01f8401a6376ec43f000866e01d29a61000022843c712e00dd87e000778f10a50f800106c011e07e43580049c4d8d21eb40e7d82f800, 0x10f05200e04e1b02ea4d25e2b8b224e3c24b05515c5a279c002081542a80020815c2b8000ef86a794000ef868694004331de41cd28a510069cdd3c31de002198a51003bc839a778af0cdc9a50003bde03c237241c00433, 0x8791405200e04e1b02ea4d2c24bc571644ac9389ba074788ec2f9e15a22dc4b3330e46657a0e622e3ed8e1ec3e0000070a404e1b02ea4d0be418300f52f4a94f60003e4664cc8003e41c8390004102584b0003e48205b8b7, 0x4e1b02ea4d8785902fa0f0c63e0f620f000290070270d81752685f2f47c0fb9fc0c10f0978ae2c893963a0a416c794607241e000778c6416001040c618c000778b9414000f92081722e4000ef2e87f0000ef2727dc001e7, 0x27e51d43227000f2de63cd38a898003ce79ef40e2a250008204c0980001b829a3846cfe51192a1e014c001f20e81d00000e14809c3605d49a17c8329b54e5a11080001c2901386c0ba9342f90630c1907daa74320005200e, 0x25446c8823947200012a7b472001132253e68251b88e46e0011306c3e68dc4788f000824f9c3c44a2944022846021d1ba3700009535a37000818fa03a460001031f40808a00043c0071100180040c7d01284014a0e91c236, 0x116cd49a9000934af97e6bc9ec0044f35a709f3a6b00020052a5d35a9792f8007d0fa5f51da4bc001f63eb7da7692e8003ec934b8190386d9d2d80040c0649b24b4985cd2d00040c0652a80087820052a3044c89514223, 0x4bf11623c4a89620112a2711e8dd1c85d49a5a12b2554b46910386e7f4ff5ff1864b6769dc9a97026fd8e38c8ba6c1c11c47eae34e11ca766f4cdab82000718dfc60764a198e0008bf1794300035316e2e1a90006a62f1a9, 0x44a89913a370dcfe9fe88f0ba935ff2564aa968d22072d06f4c30a587d1022144300697e22c4789512d3d9c74b6e09df3e671aec9dc9bf70316cd79af0010f0d49b6702e30dfb8d0003bcdda2637b0f052c3e88110a21803, 0xe82f06ba8d12615c342a359c3990480041035c6b8004107c85e0bc0008204da03000820f90be17c00103049092001272103d681cfb2090d28309ba3c4748ed302032e68092407d40400124a030fe80c000ef3768e61e080, 0x7c8700003a275e700e00008b66c8d90003e8818242490008f0990b12d69e017b24314d9da908d08e30131a48000820f90c01800010304708e0010302f05e001040b1162000373fa7fa935ff25a348124b618d4f02f901b51, 0x10089c52a3087d102214430068dd1c88f4ac175269684b4690373fa7faff8c31bd88b11e2544b75a8262644d89c71d2aa074b68f12727805e925a8be20caa3cd938137ee1dc63b23b0758e03f57cc6e4da9c2768f4e279ca, 0x44a23c4708044e8dd1c85d49c7e12686e7f4ff5ff3ff801004688c92d09592aa5a34881cc325b4608a1be0740a6245241c017c80c6b0d76a2bf14c98a13415d671c00008204d09a0008206b0d60003bcddc3c6f889912a28, 0xa8d445e28d1422cc6baa459a399240004102cc598004102845080075aad8e515977036524a6249000077b5e574188e50001de24c3408811ad9cb595e574234000ef376898dec3c14b0fa2044288600e22c4789512dd69c7, 0x6f8824e024838000077bad0dcfe9febfe7ff002008d11928c11408d4902c4b496b4f0adc0bbb82b2d787ba632fad9d2400046011ce12637ce284d6aa423ac1d318003e805c0b80075a1b9fd3fd7fcffe004014789203b065, 0x124b84e5140158b75048004102b0560001de6ed1cc3c1008951322746e1b9fd3fd11e17526bfe4ac9552d1a440e5a0de8a587d1022144300711623c4a8966193dbad38e239271f87ff002008d1192418ff8a340496d18228, 0x75a8f1272094f00bd24bb815a140970e2574c14328541cc269668ad0003bc373fa7fa17526bfe4ac9552d1a440e9ed271f84048f11d8ad5b615073aa352a3984d0625902b4000ef15a2e4e53400a82b4000ef1ac35d4c856, 0x7f4ff42ea4d7fc9592aa5a34881d3dbad20c7fd0123c4748ed1aa4e15a4c8589694f00bc0bbb8394d016d8b94900007792e27438937b051c84c08eb02394000718e444a390000ef0dcfe9fe85d49aff92b2554b469103a7b, 0x280531a02db172530000be1ac35da8a9931415d243254c6000f90794900002498d4f0d445f1ff0003bc373fa7fa17526bfe4ac9552d1a440e9edd688e49c7e1ffc00802344831ff1468a046a480925b13c20911a0007786e, 0x30c96d1e23a4768d5182286f871e22c4789512dd6a7b3801c0468740a6244ff96c2642c53c02f02e531923347706289d32568065c468001de8ecd21ff4c69e017a49298d45b63b831456592b6f32e7fc001f232e65c000ef, 0x2d65a5d6a304c29e04387005e9250130c7704b4919ca5ead00cb93a0010060140311c000779bb44a8984788e87820113a37472175271f849a1b9fd3fd7fcffe004011a229464a564b4808de9684aa69103c3e88110a21803, 0x246aa586a482740003a82f4d4700001f20ea1d40005d49a2c49916c0dcfe9febfe7ff000474014ac9692a9a440e8f11d23b46a419272285a84fe0213a1a233cfc087520a3c4993a0003bd1d22246a9349916c49c2c56a0e1, 0x4767285c26119ea4049a483fe7fc002080fc2955409b246a3d868b83fe00186123552c35241ca0001752686e7f4ff5ff3ff801005d6a564aa968d22074788ec8323a4448d5272304505b09913a1922e0fc087380ce070b0c, 0x3fe00077a560ba9552d1a440e8f11d86e7f4ff526bfe20c8e91123549c8c0e01ff1c20d04d8544d4925dc10d55ac503889b0007c838871000ce05c2d41aeb5548057136001032083d60d03f0a513639d6a3381700d000256, 0x15a0007786e7f4ff42ea4d7fc9592aa5a34881d3d93a7ff00200bad4788ec8323a4448d52723045026c438704047e0648d11467fd318e125ac31b61230e8c3456a481360011d2354dece01a0e426015150a630002f817a78, 0x27426c2498d19ed443a0bc2302502a20959a2b473144192a153a9f81c22ec43a66536c88968f947c21c002304509a8439f81922b501a695464608c0004608a05f1c015a21c649f819e001182284f0344679f810e9a948094, 0x37b0f052c3e88110a218034bf11623c4a8966bddd08d1008951388f46e8e42ea4d0dcfe9febfe7ff00200a564aa968d22072d06193dbad38e8f11d9064748892da3549c8c11437c77cf98dc9b8764f90e61bf384e05ea1b2, 0xdcfe9febfe30c96cd7bba10e251c09bf70ee31d909b36afd5f21c210e000eb1c436ce8c4d8001de6ed131bd8782961f44088510c01a5f88b11e2544b8b62362e1a9638ec9dcba1392741c409400116cd888d0003bcdda26, 0x87d1022144300697e22c4789512dc09bf70ee31d909b080001031f40800e88811b0900e8002063e812092a7a090000779bb44c6f61e0a587d1022144300697e22c4789512c4022544e23d1ba390ba934b42564aa968d2207, 0x52ab6c2a09b0009591d9ca170a3c49aa95202844d8000ba9392b2554b469103a3c4761b9fd3fd49aff88323a4448d47820d1467e0882304f41204e12409eaa449a484c4c345c048000a153d0e7090000779bb44c6f61e0a5, 0x46a3c1068a33f04413dbad1161482402f092ee04da0316235d048ad61815c9e8b85aa120000d61ae8257085715a0007785d49c9592aa5a34881d1e23b0dcfe9fea4d7fc4191d2223f28d47820d1467e08809b106aec970ac, 0x4b4954d22074788e91da3509e1b9fd3fd49aff88324e4600bc24847068ee186083170148a62d44e415045a9508e001040ca1160006b0d7532b542b8520003bc2ea4e4ac9552d1a440e8f11d86e7f4ff526bfe20c8e9111f9, 0x352251d93be3986e1ea0477a6100000ef0ba9392b2554b469103a3c4761b9fd3fd49aff88323a4447e51a8f041a28cfc1104f6eb5180484cc21823a7a1ce2709212009e11c0023009e21938ab31709218684f0003bc2ea56, 0x77c6e0238001de6ee1e0a51008951308f47295913a370ba9552d1a440e8f11d86e7f4ff526bfe20c8e9111bd87d1022144300697e22c4789512dd696830c96ce3c4c89b139358873f20e88d9af7749ed1437c7eaf9c201b2, 0x35eee8201c27c811dc09bf718ec8da8400003bcdda2544d0f05288037a89c47a37472175269684ac9552d1a440f0fa2044288600c373fa7faff8c325b4be71e22c4789512e2644d89c9acd7840384f91dd27b3642344a398, 0x3e464c240008a10f0070274422243a0a40d817526a4e0805a1462f416e11c000ef3770f112a2687c2944022737b1022144300623d1b86e472959fd3fd0ba9552d24d2d0691ff20730c96d2f9c788b11e2544b8991362726b, 0xc8120001f20de1bc000ef2ae21c004501480381386c0ba9342f8601ea5e90ca0f3f90f12b24e26e81d1e23b20c785108740a62254d09808ec2c5b84f63e148fbb4c5a620c430004102c0418001de4b8290001de12027800, 0x2f4218242a70802aa1e24e3d8a304c06f000290070270d8175268aa25817cbd0608a10f1271e10e814c448480807b14609809000077a4e4207ad039f620c1a49ba3c4769362815c2aeb4d9b08313412037af72183dd53b4c, 0x15410169886000290070270d817526b4b63c1484300041e290070270d81752685f3f85e87a8608a10f12b24e26e81d1e23b20c7844312c10e121538400de1c828863696ccc2786f001140070a404e1b02ea4d0be4187a860, 0x878290070270d81752685f49c784300f52f483c378e622e2684329a3d84b0550405a61bc004500de26a1e117148398070270d81752685f0c03d4bd21941e7f12b24e26e81d1e23b20c784390510c62190504f590bcd851f7, 0x1df0f052450284038138511c61b02ea4d0be419271e10c45f87b9742faaad4e84025c2b0ab95e5b426dab89a0c8ab04e00049a4d927131106b684d80011e2192ea5e39c250003df7c0f84ec08f000f79eebdc3b021800450, 0x158b64590b85d4328002081a42e0002081982c8000ef8782922843486b0da1b80e04e1b02ea4d0be1f8c6894870514288e311e419271e12ee624c40fe0ce615512b015a4d0ad167382b85f38b3316d5c580004102c856800, 0xa238c3605d49a328569342de33067a9d0e214040b4b5942e86328b1a4001041f21742e8000ef1483884baca19e0010409712e000778a401c09c3605d49a938f095f25c2b16e8cc0003be2843c1480381386c0ba935ad92e, 0xbe1f8c6894870218718512845144e0b01a4608c01813d8ca47004e258a684e0001df0f052450284038138511c61b02ea4e26e95903a3c49a328690ad2685bc3b0cf198a7438850696cf8cc8d20003be1e0a48a050807027, 0x3bc5200e04e1b02ea4d0bf0f0318f83047b22843486b0da1bc3830260194931290d5c59acf58c31c7080041031c63800878290070270d81752685f1f018c7004e5342c0000ef8a10f21a43586d0dc5200e04e1b02ea4d, 0x8790d21ac3686f0e05200e04e1b02ea4d0be608318f8300604f60e12582a9680b219cb9470800410338670001de290070270d81752685f87818c7c1823d91421a43586d0de1c1813002c070935280d5c98883588b64630e1, 0x3bc5200e04e1b02ea4d0be1f8c68941c31421e43486b0da1bc3849c784650ad2685bc7cb2c19c50167ae1318460000a401c09c3605d49a2b49a2cc1f2000778e18a0290070270d8175268ca6b65209732c19400077c50, 0x290070270d817526b50288c6da492c298000f91952880022843c34a7961b437870290070270d817526a4e15a4d0b78f9198ea04c0b219ca74201c11122314c13d0003bcbe93a0003bc7b92d0003bcbf1240003bc3111b, 0x1c09c3605d49a17c3f18d1290e0432560469389ba0747841870918236490969fc2744f4a60ba2fa9d416b6431873c7485655c384000a401c09c3605d49ab305fb266a64d4c60004107c85f8bf0008181682d0007c8cd17d, 0xfc6344a1850ce3f8479883125de1e1a53cb0da1bc3820c938f0aae27a531503e715a4d0ad167316d5c9a8b35c262c000ef366530000ef2be4f40000e14809c3605d49a17c8311b2484b5571180011421e1a53cb0da1b8a4, 0x40e8f11d906316630c990c224b1c4c0ba32ac794b04f32e668a630d218000779a63340007799732e0004f0ad17ebecca8004102784f0001de448890001de430860001de25cc98001de388c60008a0290070270d81752685f, 0x3122901386c0ba9342f98d1283f8339188a06161e10c3166998f0ba332b598f9af262d30860001de2b0d78001de140d30001de1c4c580001c1f8c48a404e1b02ea4d0be6344a0fe0ce4622843c34a7961b43787095927137, 0x1480381386c0ba9342fc3c0c63e0c11ec8a0601271374ac81d1e2c5650318550b712c14c988e65e8c754d8bc0ec205498e1000290070270d81752685f0fc6344a43c20c270709891fc19c861820c63e15809c0000383f0e1, 0x1c65b8000a401c09c3605d49a17d272e25ce260591b2534b904498651c6c4000ef0fd1421e00e04e1b12b207148175271374809342f9060c63e0c11803d83847013909c4b14d2a515c4bcb09b25ac319ab2e72dc430000ef, 0x1b25384e1b13660007790c878290070270d8175271374ac81d1e24d2dcc9d628e30a2318550b712ca698eb491021d85d2913620003f4508780381386c4ac81c5205d49c4dd2024d1c0138963542dc6c45bb490e42e94d2cb, 0xba938f09374ac81d1e23a4768d52685f20c888781f90b27e10106e7f4ff5ffc000d65b04308f1b24ccd89b50001bc070270d82902ea4e3c24dd2b2074788e91da3549a17c832221e07e42c9f80dcfe9febff8001ac4308f, 0x3706d4000ef36c6e0000f70c4ab0db0001480381386c0ba9342f8b06ba4b580b0422e2c0000a401c09c3605d49a4c441ac41600022843c1480381386c0ba9342fb541f0600582ff6ac258988835882580007e01c09c360a4, 0x49a17e1e4500fc18c7c1823005b0f61b9262d58960aa58a6e4004501480381386c0ba935669b91066e4000a401c09c3605d49ad599412c3720022843c01c2901386c0ba9342f90636a258960871542c0c30641f6601ad124, 0x290070270d8175268af15c4bd659300000381386c148175271e126e95903a3c4748ed1aa4d0be419110f03f2164fc2020dcfe9febff8001ae1e22514a2000a93015e8c09f8c94de2bc001f402a054000a401c09c3605d, 0x3940005200e04e1b02ea4d0be3d4e49c90003bc5200e04e1b02ea4d0bf0f03f0602e85b0e035a1c6144aba9a392000778a401c09c3605d49a17ce03272e8cadad12e380000778a401c09c3605d49a17c9c92c656d50ba1c0, 0x49c7849ba5640e8f11d23b46a9342f9064443c0fc8593f01b9fd3fd7ff00035a2544c344a3ad039c000070270d82902ea4e3c24dd2b2074788e91da3549a17c832221e07e42c9f80dcfe9febff8001ac5288027e32518271, 0xba9389ba074788ed2685f20c784970ac2c0b6c011cd750ab9df8410ac1dc23342058a0d450e30040010302c058000fa04608c000f90770ee00103041082000778a401c09c3605d49ad68970ac5927400000e04e1b05205d, 0x1e07e42ca0c0561b4f1a4003877c3e07d4a64291020214a2012f9ca27e4800b9ce6c47403117e1ee5d9e297f0047582b0670ee2495c0720a2c8cff80001c2901386c0ba9342f90655ca80b79d60003bde280e04e1b12b0a4, 0x5967fc0008601c09c3625640e2902ea4e26e6492024d3c25b1f12d42da6c8be3876fd174df9a876f178dd209000ec5d29bf37e00077886406290070270d81752685f1f839c9824e26e95903a3c4746491da603c28d483222, 0x1007fc649c90002185200e04e1b02ea4d0be3f073a03260724529e149c4dd2b2074788e91da351004fcc926020c888781f90b28301586d3c69000e1df0f81f52990a4407e0373fa7faffe0006b3fe825b11d02ece9068947, 0x3c24dd2b2074788e91da3549a17c832221e07e42c9f80dcfe9febff8001ac528801924fd629ff000219018a401c09c3605d49a17c7e0e7260938f09374ac81d1e23a4768d4832221e07e42c9f80dcfe9febff8001ace48a5, 0x40639cdc9b12dc6cc000a410c39c070270d81752685f1f880cf0a4e26e95903a3c4748ed1a9064443c0fc8594181b4159df3c66492001c0f89803ea2a0088506f1303927fc3f16e2d8b15aa0aa2dc000070270d82902ea4e, 0x4ee050002063e8128250007defc1f89db46e00077c4344e00077c403920003787e01c09c360a43c2175271374ac81d1e23a4768d52685f20c888781f90b28303682b3be78cc92400381f13007d4540110a0de4a66ccc69b5, 0x20c888781f92606e4860861ba0021e0a401c09c3605d49a4bc571648a10f4e4c4144e938f09374ac81d1e23a4768d42f9064443c0fc8593f0808373fa7faffe0006b2c48de2225d4bc128a80db4ec0540a3d12c6fd06e954, 0x6ae618320fb3006e193b2b3ee550001e78791405200e04e1b02ea4d2c217c831f01c07dc271542c6618320fb54e5500035765a7f0b180001c09c520531cca6caa0001480381386c0ba9389b9e14ac81d1e23a4768d52685f, 0x26e95903a3c4748ed1a85f20c888781f90b27e0373fa7faffe0006b8891192ea5e129120251501b65b05f2765be73cb182d64418c7c1803d8d58b18006fb124b18003cf0f2280a401c09c3605d49a5849785f20c550cd17a, 0x40e9389b99a7506b12f09439e6b8b63582a8000f3c3c1480381386c0ba9349785f1ba550b198120a1a11f1f064e5e86e80001c09c520e009ca711f0003cf0f2280a401c09c3605d49a584978ae2c90f4e4c4144e1f9271e1, 0x1c09c3605d3c29389ba5640e8f11d23b46a9342f9064443c0fc859404584f38141ba83caa1636ac5b09988f1ba002280a401c09c3605d49a17c7d86430c418f80e009ca9cb180041e79c5200e04e1b02ea4d8785903f256, 0xfa8a8022141bc4291043c8a01f8d29e586d0dcd9964028374c68948707c0cd1ac7506cc001e78791405200e04e1b02ea4d2c21bcf81631c0139aba0f3e0000070a404e1b02ea4d0be418c81050d0aa5078000fd1421e0a4, 0xba9389ba5640e8f11d23b46a4fd2685f20c888781f90b27e0373fa7faffe0006b192895130d128e8a137a0f0000381386c1487842ea4e26e95903a3c4748ed1aa4d0be419110f03f21650606d05677cf19924800703e260, 0x5641e58d3193381e40008611e96d3100001c09c360a40ba938f09374ac81d1e23a4768d52685f20c888781f90b27e0373fa7faffe0006b14a200648d94b496c002491002951813f29c9c52d00014a201180a401c09c361e1, 0x1c09c3605d49a17c7e0e7406d3c5d2cb49c7849ba5640e8f11d23b46a419110f03f2164fc06e7f4ff5ffc000d6664a132430c1907db4509272a1ec4088310c3ca5d4bc5406d9cf198d68bf1b61b6000f944439a480e9923, 0x17651d658bb0003bc520e74060381386c0ba938f09374ac81d1e23a4768d52685f20c888781f90b27e0373fa7faffe0006b1b71422915014a2022a13f1931562bc58294355690db000541ed150000f61ec9cb2a0000778a4, 0x480070ef87c4c01f51500442836c71851286a8969077124bec5d28b0e01859a19917ae3c5e800644b2c5d0db0002907380e04e1b02ea4d0be3f101a4e26e9590386e7f4ff5ffc004788ec8323a4447851a86b69e36d12a26, 0xfcf88528804be5b51813f192480b4834364e1dbf0bd44a899140d128e9bca180001c09c360a40ba938f09374ac81d1e23a4768d52685f20c888781f90b27e0373fa7faffe0006b14a2006493f58a97c9802b4181b4f1992, 0x6a82a8962c5286000778a401c09c3605d49a17c30174568d68ab9b600023d018a401c09c3605d49a17c7e0e7260785271374ac81d1e23a4768d4832221e00acfc8594181b4f190a440649201f80dcfe9febff8001ac5d96c, 0x4c6000430a401c09c3605d49a4c858a094e28a0000174128240000e14809c3605d49a17c830631f0abce000074aea0e69b6000290478e701c09c3605d49a17c7e20349c4dd2b2074784c0a187505e72a1e07e2d8700289b6, 0xbe4183117e1eeab5350001de83c52880460290070270d87842ea4e26e95903a3c4748ed1a93f49a17c832221e07e42c9f80dcfe9febff8001ac64a5f4045905712f36cb453795f2fc6a00abc74b670161a2860c3884bac7, 0x9a85200e04e1b02ea4d0be700c10f94e4700000ef1480381386c0ba935ad92e158b1d390001de290070270d81752685f36c700af97e6b62b49a2cc3800005200e04e1b02ea4d0be608e026b0003bc070a404e1b02ea4d, 0x4e1b02ea4d4ec4d0b4b234ee678e00001480381386c0ba9344c0ba15cbe93b8001de7005d0984d40381386c4ac2902ea4e26e81d1e23b49a17cf0b5b6a057c970ac33c9c97d071162a553b00067ac78c12720007c8cf19e, 0x49a17c310f7554c044f0ac5249e00026310c23d2da630003bd07a5f1480381386c0ba9342fa4e3c2634329874c69a9359c01c614550a761625a5ad95f25c2b16da63000290070270d817526854264a853b0003802e85200e, 0x1de038138a40a238c3605d49a4bd271374ac81d1e05f5421d8492fa1749e13d98236c57d80b4d12e1c5492b915aa0c000ef1480381386c0ba935ad0ac25ca843a854124be9901d01741c46b2924f6000778a401c09c3605d, 0x214880c92404eca0cb60b12d29c52d2d405ef88d916d70edf8df95f2fc6a02818217ad6c7f0bd0003bc5200e04e1b0f085d49c4dd2b2074788e91da3549a17c832221e0abde389228ea895cb031d23f84f05012eb2828000, 0xba9389ba074788ed2685f20c5b0992715a00bc4c0ba1b6c58c11bf0003bc0702741e290288e30d81752692f14a201181e149c4dd2b2074788e91da3527e17c832221e07e42c9f80dcfe9febff8001ac64a5f056830369e3, 0x2966559198f198c05ad0f70ec000070271b6be93b0724b40005200e04e1b02ea4e26e95903a3c50a96968076174be83b0001480381386c0ba9342a1324b4a14000a401c09c3605d49a17c318f85429680000e04e1b12b0a4, 0x7d01f83f0003bdad2e9158a2c000a41c626137a8a0003bc070270d82902ea4e3c24dd2b2074788e91da3549a17c832221e07e42c9f80dcfe9febff8001ac528801924fd1820f4b623cdfa5f0ec9683a82f33ca84e5072, 0x4768d52685f20c888781f90b27e0373fa7faffe0006b14a2006493f46083d2d88f37e97c3b0981f0a2961ad00a852d458622fc3dcbb2ad53ee91d81cd1980fd470d34f21241f8001de290070270d81752685f2fc5d9dfa8e, 0x4e1b0f085d49c4dd2b2074788e91da3527e9342f9064443c0fc8593f01b9fd3fd7ff000358c94be8081f96415c6d968a6f5a06a00a94b78e735e52df35a2fdd334305a0fc000ef01c09c360a40ba938f09374ac81d1e23a, 0x440011826f01c09c3625640e2902ea4e26e9342f9ad0ec590c10415865e5663642681d8000ef1480381386c0ba9389ba4d0be784db2d15be57cbf1a82683a42b34d60ea5c5c8e20c6b1c3b0004b623d078a51008c05200e, 0x27e9342f9064443c0fc8593f01b9fd3fd7ff000358c94be809378761a66fcb20157941d8002c351c290df94b6b4330df8001de290070270d817526ac351cd699592e37e0005200e04e1b02ea4d0be608113ca1a6000fa022, 0x4f2664e3b1871245c8e9ae612a3c000ef8a0296294538a91562b9bf8b4e99d045839e720d73894f20022c45937e0005200e04e1b02ea4d0bebe9a78f81a6001078a51008c05200e04e1b0f085d49c4dd2b2074788e91da35, 0x46a2009fa3020c888781f90b27e0373fa7faffe0006b19297cc92604180ac369e3480070ef87c0fa94c852204b650d318bd07e2f86b0b14ee9bc3b28f39aa54000a401c09c3605d49a5bd2b24e26e81d1e23b0be4186982d, 0x28eb8945ba42ec968000a401c09c3605d49a4c9142c55360005200e04e1b02ea4e26e95903a3c49a2f858b4f4eed883902d5149ed50a78124a60001b341e290070270d81752685f304591310a53c29389ba5640e8f11d23b, 0x49a17c832221e07e42c9f80dcfe9febff8001ac64a5f15e5905712f5a26d94e16c2642c56f0af0003bc070270d8959038a40ba9389ba4d0be57cbf1a86c0a70000a401c09c361e10ba9389ba5640e8f11d23b46a9352d277, 0x25c000778a401c09c3605d49a17caf92e1586d8c13272963316518f1580007780e14809c3605d49a17c830622fc3dcdb18264e1509914b55ac04661cd0c4000430a51480381386c3c2175271374ac81d1e23a4768d44013f, 0x3fe2f858afa0c4001078a51008c05200e04e1b0f085d49c4dd2b2074788e91da3527e9342f9064443c0fc8593f01b9fd3fd7ff000358c94bea29378ba32a1885612e50a7fc5f0b15f4188000a401c09c3605d49ac9dad132, 0x64e4c83100015e219078a401c09c361e10ba9389ba5640e8f11d23b46a9342f9064443c07c2856107fc588ac0003bc3120f14a290070270d87842ea4e26e95903a3c4748ed1a88027e97d2685f0820b4db15f2fc4b87c285, 0xbe419110f03f2164fc06e7f4ff5ffc000d6200528c94604fd31164304a6101362082a292d0755421443126f1ec3457fba42b25d9ad0ac0002bc430a51480381386c3c2175271374ac81d1e23a4768d44013f49a18856362, 0x2ecc05e285235e5fd6d80239a3a44f0cc0040005200e04e1b02ea4d0be9d8a58720a2d3cca99e6465e4c7a8e198d692d0004c483c07027148188ff8514ec4b80025f41e0381386c148175271e126e95903a3c4748ed1aa4d, 0x3c2175271374ac81d1e23a4768d44013f4609342f9064443c0fc8593f01b9fd3fd7ff000358c941e97cc92604180ac369e3480070ef87c0fa94c85220404590c12952dc98d4c29b6c42b020a8a25c3d93d25a3a046c9212d, 0x290070270d81752685f36697d3100236c4909e8a53c29389ba5640e8f11d23b46a2009fa3020c888781f90b27e0373fa7faffe0006b19283c15a0c0da78c852204045b9318af6b4a614d8ac0006cd310a51480381386c, 0x83c5200e04e1b02ea4d0be3e031a6214a785271374ac81d1e23a4768d44013f460419110f03f2164fc06e7f4ff5ffc000d63250126315ea153d0be1629dc69b4d6c0c2016a0a3160b13202c0002914db0131864d64a7a]
private def c_0_1 : List Nat := [0x15818c7c02c1f8481018e715ea6d628d31ec0b0000ef10c0381386c4ac81c5205d49c4dd2685f3c2208e6ad474a6a0af97e6c034c000ef10c038520270d81752685f20c95903a4e26eea15815f2fc249b02b835020952882, 0x44a898110d128e9bc560001480381386c0ba9342f9b34be988011b62484f4529e149c4dd2b2074788e91da351004fd181064443c0fc8593f01b9fd3fd7ff000358c941e6493020c0561b4f1a4003877c3e07d4a642910202, 0x40e8f11d23b46a9342f9064443c0fc9b62be5f94e35a700734560631f0209808e91fc2787109759425c000a51008c05200e04e1b0f085d49c4dd2b2074788e91da3527e9342f9064443c0fc8593f01b9fd3fd7ff000358c9, 0xea5d51c5158000778a401c09c3605d49ad68afa4e3f07850120c26e9590385f0dcfe9febff8008f11d9064748891a86b5fe565e29582c09f53d8511209bdd48d1120000778af10c97c528a401c09c3605d49c4dcf0a56, 0x4788e8c923b4c07851aa4d0be419110f03f21650602b0da78d2001c3be1f03ea531003d90110a440294fc06e7f4ff5ffc000d63249fa3045025c578864be609b1041514240bf0f72ecc05e29752fe5813e8ac1a251d37890, 0x83c52880460290070270d87842ea4e26e95903a3c4748ed1a93f49a17c832221e07e42c9f80dcfe9febff8001ac6488615e240310e30a29d8ff8be162c74382fa6102e816a6105a000778a401c09c3605d49c4dd2b207, 0x14a201180a401c09c361e10ba9389ba5640e8f11d23b46a4fd2685f20c888781f90b27e0373fa7faffe0006b19297cc92604180ac369e3480070ef87c0fa94d0102d4b623c5e83f17c2c46b2774de1d8e6a8f2c8055e382d, 0xfa94d2685f20c8887b0a5460428318f8304e95e395f2fc089a6a660e22e430ac94fa388c229d5104bc310001480381386c3c2175271374ac81d1e23a4768d52685f20c8887802b3f21650606d3c64291002d4c60b40020f, 0x3722944025f3948c09f8c92400bc2483458af88d917c1ec738318f8304189e39692da089bf2660c29f4c2165510a88a3885612188000ef11e6e4400a401c09c3605d49c4dd2b2074788e8c923b4c00ac369e3480070ef87c, 0x1df0f05200e04e1b02ea4d18c2a85bae91302e979871000290070270d8175271374ac81d1e23a3248ed301e146a9342f9064443c0fc8594180ac369e3480070ef87c0fa94c852203f01b9fd3fd7ff0003588f4063f073943, 0x26e95903a3c4746491da603c28d4832221e07e42ca0c0561b4f1a4003877c3e07d4a67e0373fa7faffe0006b4e2081cf88d2f60062c0900a6398a52a7720e44e6001000b48590d55a0e4c71851376a94480003e808010000, 0x20c888781f90b28303682b3be78cc92400381f13007d4540110a0de4a67e03124913a3a07e9ca878430981b10c03d4ba0710024e49632b1c61454d0010003bce50a401c09c3605d49a17cbd0f50c11421e4518a91562b24e, 0x4180ac369e3480070ef87c0fa94c852203f0808373fa7faffe0006b002219018fc1ce5b8dc8a510097ce51ff1924fc7b12039c18c7c18241234c5712f5a0004000ef01c09c360a43c2175271374ac81d1e23a4768d52685f, 0x3c69000e1df0f81f52990a20c888100f60c099c332812f6a25bf9f727661196020000290070270d81752692c154b4038800312621e5062000290070270d8175271374ac81d1e23a3248ed301e146a9342f9064443c0fc859, 0xda78d2001c3be1f03ea530fc9342f98d11e189e8c50878694f2c3686e2521c124334531c2b8e30c081ab98120a1a11f2d041631d75020000290070270d81752685f0fc6344a2560466392713740e8f11d1924769801586d, 0xb28301586d3c69000e1df0f81f5299f84041b9fd3fd7ff0003598d046218478d929c2521c09c2c45905712f2c29d40a862040ea0b79ac38e73dc71903aada4100000e2038520270d8175271374ac81d1e23a3248ed3002b, 0x20c888781f90b27e0373fa7faffe0006b54ea98b435d2d8218478940aa364bb8231c208c000ef2ae569ad82300000416c50878694f2c3686e1f85200e04e1b02ea4e26e95903a3c4746491da603c28d52685f20c888781f9, 0x900005200e04e1b02ea4d0be7f0bd4508789592713740e8f11d9e125821c550480463988b89a5a6100f60720a218da5b3309e08c000a401c09c3605d49a21c964500be1807a97a4327f03f24e3c24dd2b2074788e91da35, 0x1ea5e8fe219046121108740a62254d0981f011dc730b16e13d4631f38214a2235a1285b00080001c09c360a40ba938fc1e14044dd2b20749a17c373fa7faffe0023c4764191d22246a1ac73117134bfcb608611e36499acd, 0x4f81853e9c56ff180ec2866f6bb1050010000381386c1487842ea4e26e95903a3c4748ed1aa4d0be419110f03f21650606d05677cf19924800703e2600fa8a8022141bc4291000105b0f22807e87a72620a27040374da860, 0x4ac81d1e23a3248ed301e146a419110f03f21650602b0da78d2001c3be1f03ea5305a39c7e2033fe3d852a303f01b9fd3fd7ff000358c927e9c51500101a83c022141bc4292d84905e50df103478e18c7c1b22f808a2ea66, 0x20c888781f90b28301586d3c69000e1df0f81f52982d4c439c7e2033fe3d852a303f01b9fd3fd7ff000358c927e9c52f92041e429102020025b857a090c63e069801000290070270d81752685f36697d311b624820127137, 0x3f01b9fd3fd7ff000358c91f880c739ca0920bdf101669a828c5ac9318a745712f5a0010001b341e290070270d81752685f05a004c116e4b650c008003662005200e04e1b02ea4e26e95903a3c4746491da603c28d52685f, 0xdcfe9febff8001ac64a0f3249810602b0da78d2001c3be1f03ea532148800226317a0fc5f0b14ee9bc108227a20040020f1480381386c0ba9342f8f80c696d310a53c29389ba5640e8f11d23b46a2009f9064443c0fc859, 0x4401f5299b34be83d3100236c4f49202c4b6004a1a6317a0fc5f0d61629dda687641463d750010000b05200e04e1b02ea4d0be6cd2fa620046d89213d002294f0a4e26e95903a3c4748ed1a88027e8c0832221e07e42c9f8, 0x4be8085f0d6162a0d3ba6f0ec7354796402af1c0480016c8509c22b0fe78c3e0020b87a4020004100240100001c09c360a43c2175271374ac81d1e23a4768d52685f20c888781f90b2831301920da0ad201e33be0708507c, 0x41dae3031ee084000a401c09c3605d49a938f093d0a46bd6d820000200529a834eee00b0004b62945200e04e1b0f085d49c4dd2b2074788e91da351004fd1824d0be419110f03f2164fc06e7f4ff5ffc000d63253120f, 0x25ef1d378150580012d8a51480381386c3c2175271374ac81d1e23a4768d44013f49a17c832221e07e42c9f80dcfe9febff8001ac64a6241e97c0483f25e38c28a834ec5b0b4ac55a80581002128ee90bb35b1fc19d51023, 0x4768d44013f4609342f9064443c0fc8593f01b9fd3fd7ff000358c94c483d2fa02046634329874d40b0e00e30a2a845882d0460005200e04e1b02ea4d49c78499169040d6cb20ae25eb78168001480381386c0ba934b20ae, 0x1e07e41f8505065a41780014839d4282300098907a5f1480381386c0ba9389ba5640e8f12685f0463f0902031ce4c0e504905e0806d8bb1c6144b4aa260419c96b5b0400012d8a51480381386c3c2175271374ac81d1e23a, 0xdcfe9febff8001ac64a5f58a3d93302f2400d1d31471a2b401780001c2901386c0ba9342f90635c2155803400096d078a401c09c3605d49a17c101827000592fa6236c4909e8f80c69389b9e14ac81d1e23a4768d483222, 0x41e290070270d81752685f0403e0319824c4418178fc0caabc178004c40bd0180905e0001020f1480381386c0ba9342f9824b6f1c1138002c988118f80c6294f0a4e26e95903a3c4748ed1a88027e8c0832221e07e42c9f8, 0x4b6080c100915c4bc162d14de6c8113d1306599bf3c63b20bc0002014a290070270d87842ea4e26e95903a3c4748ed1a88027e8c12685f20c888781f90b27e0373fa7faffe0006b1929890782305e63424a7140602404800, 0x46a419110f03f21c0ca2a569a3d85f1ff068000528a401c09c361e10ba9389ba5640e8f11d23b46a2009fa3049a17c832221e07e42c9f80dcfe9febff8001ac64a0f0029810624103c5cd0f240052421100043be1fd2a202, 0x36c4f49229c6c00d01f8f61043a47f12013c33d808340002945200e04e1b0f085d49c4dd2b2074788e91da351004fd311ff63a2f81f8001480381386c0ba9342fa5f4c46d89213d2d8634400a549c4dcf0a5640e8f11d23b, 0x4be7341fba8082a2823a9825c7412d047000291018e73a011c000a401c09c3605d49a17c9e9246b40fc000a401c09c3605d49a17d3118d15e97ce696c41e20052a4e26e7852b2074788e91da3520c888781f930418c7c023, 0x750105452025304b87b28e5fe5e4ad8480e42e950a781241200034f6a06782400001c09c360a40ba938f09374ac81d1e23a4768d52685f20c888781f90b27e0373fa7faffe0006b1002946493f46083d3116c31a2bc1a362, 0x381386c4ac2902ea4e26e81d1e23b49a17c832ae62a1dc2480008e0381386c148175271e126e95903a3c4748ed1aa4d0be419110f03f2164fc06e7f4ff5ffc000d6200528c927e8c107a622d8634578346c497ce683f, 0x4768d44013f4609342f9064443c0fc8593f01b9fd3fd7ff000358c94c483d2f98d2d8734578346c40fdd404151411c8d92d0904810191809215833877124828280720a2c8c1a0001480381386c0ba9355c2911982e8ca850, 0x3f2164fc06e7f4ff5ffc000d6609e382228e34537822000290070270d81752685f08e608db38053811c0000e04e1b12b207148175271376c40fdd2bb10806f5eabd639811c000a51480381386c3c2175271374ac81d1e23a, 0x7faffe0006b192b51e38211a2b2c1080041e2907180e04e1b02ea4d25e9892f8a53c29389ba5640e8f11d23b46a17c832221e06d9e393d35051c108210000381386c148175271e126e95903a3c4748ed1aa4d0be419110f0, 0xbe419110f03f2164fc06e7f4ff5ffc000d63253120f4be808578472642c56a1ca02e059d03ad044084debd21aa529700160002945200e04e1b0f085d49c4dd2b2074788e91da351004fd2685f20c888781f90b27e0373fa, 0x1f8194c3a6a4d6084b20ae25e6d9c026f1f24f4d40156c26b8d6bca0440013526b02e038138a438038c28aa10420005200e04e1b02ea4d1620b40b8000682945200e04e1b0f085d49c4dd2b2074788e91da351004fd1824d, 0x8a10f0f39612a8d58b182d000290070270d8175271374ac81d1e23a0028ed301e146a9342f9064443c0fc8594189040f1f82e687920029210880021df0fe9510106e7f4ff5ffc000d62944025f41e98864a3027e0bc1a016, 0x5a11c1198037280c4b12c10e2a858023000290070270d81752687e2d817cc686f8a10f01fb5425821c5535a05e2c1018e758a11c0000e14809c3605d49a17c831860c83ecdc02f000290070270d81752687e2d817cc686f, 0x3f0364378014c08312081e2e687920029210880021df0fe950c018105a270f38142c2d5c23800878290070270d81752685f1f018cc102310c418708e009c4b152a9a2a80b40006f0fd1421e0a401c09c3605d49a17cc696c, 0x4788e91da3549a17c832221e000520973480878842202c8050f819a358ea0240000451421e1a53cb0da1b8231290e0430a401c09c361e10ba9389ba5640e8f11d23b46a23ca724d0be1b9fd3fd7ff000832220d63c0fc859, 0x49a17ccd15c09c614178d264ecacfb8500001be2843c01c09c520501c01382aacb1742c9a4ae416e1380000e04e2907185153415400327650508280000451421e1a53cb0da1b8231290e05200e04e1b0f085d49c4dd2b207, 0xa01562843c34a7961b4370462521c0860de1f85200e04e1b02ea4d0bed502718630ae38a63a805e5a8690ca05e0022843c87a72620a270fc101c71c146f112231d5387121bec490aa0001189410c1be280a401c09c3605d, 0x3be0a4020040000381386c148175271e126e95903a3c4748ed1aa4d0be419110f03f2164fc20c0dcfe9febff8001ad300014825cc0f24043c0a48422000877c3fa540441bc1188611e364a70470902701792c154b1400800, 0x4443c0fc8593f0831300043240ad202532e60703ea1f3c41f0011ea00400006a0e0042d4efa140bc008000a401c09c3605d49c4dd2b207002908f0a3c4748ed1aa4d0be419110f03f2164fc20c4c09052a17303c1fd2021e, 0x2000118861480381386c3c2175271374ac81d1e23a4768d44794e49a17c373fa7faffe001064441ac781f90b27e06c86f0042701682f2582a962804000290070270d8175271374ac81c00a423c28f11d23b46a9342f906, 0x4443c0fc8593f01b9fd3fd7ff000358c925eb452fa6236c6a09213d31a3f0329874d6d847c80d000200529ae35af28020001480381386c0ba9389ba5640e0052124d879140d28233ca2521b437870010b20143e0668d63a8, 0x36c4909e8a51008c1271e126e95903a3c4748ed1a9064443c0fc8593f01b9fd3fd7ff000358c927e009010af4b6080161802d8d740a0000022945200e04e1b0f085d49c4dd2b2074788e91da351004fd07a4d15c5902f906, 0x3f2164fc06e7f4ff5ffc000d63249fa6241e97d0116415c4bcdb26f5a26a00a80474c0340a1508a4080114578b00b06a94a4e00340020607c0b0000ef8aa088000ef8a80800000141e290070270d8175269610be97d31164, 0x64958072073ecbdda60fb01a0021e37c0120012f894046008000a401c09c3605d49a17c010014be83d3100d0120d00b0fc0ca61c10801000004528804600381386c148175271e126e95903a3c4748ed1aa4d0be419110f0, 0x8a00b61f38605e74ca61c174a0d0004507140bc000ef87e0b40000902d141c302c00003c1925601c81cfb1241481752693d00459c0696f028665a5af61f0058000021480381386c0ba9349a0ad49c784b20ae25eb7c0a000, 0x5f2a803b84e0007c8ce04800003c190021481752682c2d208cb793d4ac039039f624800514a3b20c0b41783487c05010b5a69a3e0cf03e60248091b1a08e000f919f07c0005200e04e1b02ea4d0be6347e06530e08410800, 0x6080f88eb486343b40b00001e0c82381605808e1f1c988489c0194c004958072073ec4905205d49a4f4b380d0905bc00a29476418271202460f98d0500000c8078a40ba9349ea5601c81cfb1240043f07392069ac80b49a6, 0x52ec385d0470000082411d62411c0000f0640585205d49a4f52b00e40e7d8920025f2d387f02c00003c190a40ba9349ea5601c81cfb1240028a51d9063c20089a16f05808cb48472ce05806c3e09072621227006530282f8, 0x1df14c2f00001e0c85205d49a5b00105902e1700000e14809c3605d49a17c831820c63e15805900003d7caa00ee1400000f0642902ea4d27a0081619e09cbe0b60230ee2fd2b00e40e7d89224e1fc11c16c3e02e608318f8, 0x1480381386c0ba934b785f31e4909e8a505b0fa2902004515e2c25640e9389b9bd390e01b09a80c20001900f1481752693d0040b0cf04e5f04c81187702c958072073ec4902385034cc80c385c0bd1482431267c39823800, 0x8e000010610c471c330001480381386c0ba9340116f0be63c9213d4ac81d271370fce24529a835cd84310001480381386c0ba9342f92427b14052b8600495903a4e26e63cb79cd0c2e24d41ae6c2184002798a0e18011cd, 0xc8078470121385205d49a958072073ec4909e802058120069610ee058282b91fc18dad8500000c8078a40ba934010502ce0343a048332a79879170a00022838609c000078320582902ea4d27a008cf04e5f05b023866, 0x1c81d14a3b3ec4182491d626ab03a050000290070270d8175268492dea817c877092000201c775011c003a57621001600006403c5205d49a958072073ec0089213d02c0b02380909c120069312c2140d331f300615ad816, 0x411d2b00101c81d14a3b3ec4185205d49c7848d9a60de1c02431367e3983800001e0c8c98a40ba934d7a0a4ac039039f6004be5a70fe0e00003594267eb685e06f000841390ba5b0b1cc106b0000c80781600411d2b001, 0x5ba1400003201e0592b00101c81d14a3b148175269f63c20082811b34c1c49a16f2ced080684801a0001900f148140d325601c81cfb11b02c0b000a29476175269e10041c00498d2d8735a699e5f2d08748710000c807816, 0x5b4a502987c00003c190a40ba9340685202c00823a5600203903a294767d8831e10e23a4a431567e1203b00001e0c85205d49a1492b00101c81d14a3b3c20086634217e1c40000f0642902ea4d35e149271e10042b49a16f, 0x1d2158a5b15230c80cf0760011405282d87d148100228af160271b639a9e5d89bd0e00000783202c9580080e40e8a51d9f620c2902ea4d0040b02380d0a46bc2807639a0243807c1342f18980d000290070270d8175271e1, 0x3bc458820000c80780202c0343804e8a00b61f0a40ba934db1640429580080e40e8a51d9f620c3a42b14b62a4619019e0fe0001900f0040580687009d14016c3e148175269b62c80852b00101c81d14a3b3ec41829071, 0x1302e97b0490000c80b25601c81cfb00214838c4c0f8092214000a401c09c3605d49a17c2489e10a124000e91fcb304280006403c0101601a1c01a02f4ac004072074528ec5205d49c7843fb4217e1dd6e8825c2a642b87f, 0x13689daeb4d0c83ec3aaa30f20580000f064034c9a5601c81cfb12d148175268022c860810b4b6b42e858ae902c0001900f14817526a5601c81cfb00202c0362802d09d0f8db1643041d83f9a610a1254e85101a00001049, 0x3c24b4c61930d61ac0000f064058069931486312b00101c81d14a3b0ba938f080205811ce6871290b699f8bc092000078320046d81180d326290c625601c81cfb12d0028a51d9060ba9340b05e87d148e482c08f108c696c, 0x3c1900d326290c625601c81cfb12d0028a51d85d49c784010160121382386f02c0001900f01a2902ea4d00408cdb0160a01241687087c1c4359641d2158718515440580000e04e1b12b0a40ba9389ba074788ed2685f, 0x1f02785fab069c19c28000148630c9ac70a00001900f09c024069931486312b00e40e7d89685d49a0089a0e90ac5202c84915c4bd6384900003c1904e0122902ea4d02c4f40698c4ac039039f625a009a5b5b3326158f849, 0xb2d2c5d19958ec7ca10490000c85200d318958072073ec4b4010cf6422fc3780006403c5200d318958072073ec4b4010670eec843580006403c5205d49a0589e80d3266312b00e40e7d8969060045905712f0281416b863, 0x32617135a775d41400000f0642902ea4d02c4f406993318958072073ec4b40100909c124c796f0ded38a40bf090c7cc035b5d42b82480001e0c8270091481752681627a034c998c4ac039039f625a008248500d61bc7f185, 0x33c121bd05c00003c190490462902ea4d02c4f40698c4ac039039f625a00837934296d38cf0500bd148a404867c1400000f0640592b00e40e7d8248a40041bca580d25a6302ea4d27a4d1a719e640634330651f82fc2b0e9, 0x592ba4990ae07e0340000f0641252b00e40e7d80105030e2902ea4d02c4f40698c25ac81a69320bc0001900f092958072073ec008281870ce3f8c782302c034968014528ec8305e87d148e498588489c0194c224acd2431a, 0x49c4dd03a3c4769342f906092278568bf6344148935355c19c2800001c09cc5a0a0042903605d49c7856ea960ac124000ef2bc0580003201e2902ea4d4ac039039f60040349698c3260582485031e3f8339870b81642f0be, 0x36c5901085f3040bce085c32e9592713740e8f11d9e10a01249a96b13c2fda435a230158280001480381386c0ba934290028a00be2938614a058101b60447062bc580a07353cbb137a1700019701c09cc58020d89585205d, 0x1d21582cb5b5d42b82e0000040381386c4ac2902ea4e26e81d1e23b49a17c8309e17ec6882912232d4d811620b8002280a505b0fa2902004515e2c3860046d8281cd4f2ec4de850001141c302d87c0085200e04e1b02ea4d, 0x2685a5650fe0ce61c2c83f2c82b897adf0a00002806105e5305200e04e1b02ea4d0be4909e9978a00b61f18b4140092b24e26e81d1e23b20c1707f0675404498d2b317e231492b915c178000021480381386c0ba9342e2ca, 0x7ed20318775241ac000021480381386c0ba9349a0ad05e1402f1978a00b61f3863168292b24e26e81d1e23b3c26d94b1c10eed20330001de5002f0008a00b61f3864140085200e04e1b02ea4d0be938f08502481842f0ad, 0x40e8f11d9e10ac1dda406b0000bc520500bd14016c3e0040381386c0ba935271e115a4d03314c0d6b8467066001141c302d87c0080a0211480381386c0ba934b493415a0bc2805e32e62d0525649c4dd03a3c47617cf094c, 0xa46302f0660de8280105f49ca59502922483f831aea0de000010a401c09c3605d49a17d271e11302e8570ce53ac08288631d23f89006f5c2d6d351d30de000070271480843a8546441bc0000201c09c3625614817527137, 0x46e750eabf57e4fcced82f00000a2802d8a4e1852c3e04008a2bc5805e7353c861762e94de82d0000d0178a40a0178c600e04e1b02ea4d0a465cc58020cc1ad5006f13c0bc0000e04e62c17c5070c0b61f0a40d817526850, 0x3201840002c0047341799738e0381398b4141b12b0a40ba9389ba074788ed2685f20c7843e0501342f09a97068cc64299125581400000e04e62d0507c1782685206c0ba26d2685f20c65d7e905224d49560640a000047886, 0xa0ea02000e04e62d050a40d81752685f20c9394a2ac1341980002c01c09cc5a0a0042903605d49a17c8324e39a71c179970a06302f061528ab04d0500000381386c4ac2902ea4e26e81d1e23b49a17cf08740a6191a3325, 0x3346a05282f000290070270d8175268022de17cc792427a95903a4e26e08ce68a57126a0d73610a000007027316828010507501003307c0922e0248000a00381398b4140085206c0ba93527052318198489d652c27833000, 0x84b0ba1342f84f0c08342843b0a40cc2a8590ac0c80045a8fc0c936496930b98660000051192a7f83c11c06200003c37050000290070270d81752685f05a1249213d00495903a4e26e63cb79c70a02183102f39e531b0b8e, 0x14014002083e40280500012a970ff033000860f19df00a2a0ff005000818fa0253249050c23c0667d8f31df0d2378628b63f07792a24200a014000323fa7900f01e0004a9111060dc00012819032000f91f10cc7761242d, 0x80828c4721800a64815a4045c5cc0e008402378051de00a0004a85b3fc7a8540c54360280000f0641891b3fc0ba939039f64528e91d86e41a28d0c0197faffe0040411c9553010645e9040f1734808001480506616d0d1e9, 0x17c1d40682d3168285205d49a958072073ec39c990080c83ed51a931060280000f0642902ea4d01a0b42493d4ac039039f624882975b5d1060200000f0641891b3fc40e8a51d8193ecff5ffc000ba9552723a0dc9808320d, 0x4ac039039f601a0b4249240049ac0b81e0000c8078a40ba9340682d0924f4c5a0a4ac039039f60c83ed49a9e106070003807121000c80006403c5205d49a0341684927a62d0525601c81cfb0080c8ae9498830100001900f, 0x3145ada98030001401900f17c1d4118a51481752680d05a1249ea5601c81cfb124316829fd0054aa7e400a0d0040296498c0105b0b48193500717589a106c154f0915403f89001e44c33445291014000078321481752696c, 0x4ac039039f601a0b424924316829498530c8b201980001e0c85205d49a0341684927a958072073ec4912a802002d8598134038000078324ac039039f60143f00118733c1d41180d05a2902ea4d2d207a1f1c988489c01997, 0x17c2009202f41400514a3a3c28ed1a86e20c9558d11246e188771130d6d209a14b290d856c9ad178e9da311a3841015831744c1c8348007e4fcdfa1db0c40001925601c81cfb00d05a124920021483a44f0cf0b60001900f, 0x461cd418c0386b43791321a16ccf0be4149549a14b290bf96c97113420d2030032457520869000fb9de3bd3b41bc0003201e958072073ec008051871481752680d05a1249e8fc3161d401a9f0b6630118a531a064d419e, 0x31a064d400353e6300e03317033c2b06907c8dc311a00f4305d029938470c0200300003c1900d05a1243494c0c42902ea4d27a958072073ec0287e18b0ea00d4f8014528e91d86e05e6340c9b2046e50db9dc72a6ac400a5, 0x3ec034168492488285205d49a021649320100001900f4ac039039f601a0b4249244142902a0655920100005001e0c8118a51481752680d05a1249ea5601c81cfb12405e62dfd0054aa7e400a0d4529380107517c028c38fc, 0x3500140005001e0c80682d1782902ea4d10626801a5601c81cfb04924862d050014528e8f0a3b46a1b9fd0054aa7e48320d49c008a594859261c7e18d630bf0c304003ccb9130cd522b78398e462c0140000f06495807207, 0x3c23a48eb485c212050b190140001900f4ac039039f601a0b42492441414c322c80100000783201a0b45205d49a268418bc5f801400004066014020000640080682d17008c52a5601c81cfb0492488280418731ab280c805, 0x2488280110603817876857594acc7481c00065c178a401c09c3605d49a17c168492484f4c58024ac9389ba074788ec831e1014a80890cf63452024346038000cb82f05a008070270d89585205d49c4dd03a3c4769342f906, 0x38000178a401c09c3605d49a0b42493d3160092b24e26e81d1e23b0be418cb81c13c2fd8d1121daa803581c00065c178a401c09c3605d49a17c168492488280101c0ac1ad6505e038000178a401c09c3605d49a17c16849, 0x1481752680416280c028080043581180d05a1249ea5601c81cfb1243168288329f5744c4b41675903ecc2ab159416cc68560391111381e8850f8e480800003c1900d05a124178a40ba9342c96107e0780000d05a124a601c, 0x162359018050102483281e6ba6187d985608b282d93403808c2ca775d40100006246e895131c2046000078324ac039039f601a0b4249244142902ea4d0044c4b41675906156501c1d28dc3101e44a898e101e0000c807803, 0xba9340682d0924f40111d240c100400006403c520043181752680d05a1249ea5601c81cfb124316938f08022d84c85881730418c7c29d15c4bd6f0050000c8078031481752680d05a1249ea5601c81cfb12405e82801004, 0x2480bc0100502e59c0a02107ed74c00050000c807805148010c605d49a0341684927a958072073ec490c58082c2d6c318f853a05c0003201e2900218c0ba9340682d0924f4c5802010a80490915740200000f0642900218c, 0x3169580080e40e8a51d9f63c20089a1672d2d215d29e0901947db510060001900f148010c605d49a0341684927a0bcc5a5601c81cfb00200a3f833987540164b481407e0140000f0642902ea4d01a0b42493d4ac039039f6, 0x640092b00e40e7d87f0a41d2414508ed59e05c0000f0640340282332e0b42494c05e0105205e0d66302ea4d27a62d2b00e40e7d801061006071500fe0280001900f008290028230bc034cb82d092530c60030ba9349e82f, 0x1c81cfb1240040100282332e1780a1862d0020b48036ba1d02998a64a00c0000f0642902e80d05a9340a16800a08ccb8492980bc0205e0d66309e98b4ac004072074528ecf08025400207489e23a05cb5b485fa12004000, 0xceacc0280001e0c80699705a124a6002148175269672682b40180905e62d0525600203903a294767d88324e3c21ada42e1090284598ce5faa488e88c5660140008f10c8dc311d40080001900f1481752680d05a1249ea56, 0x572a485700500003c190030080140699705a124a60091481752693d4ac039039f62480bd05106004178768570b83f833ab3010000078320042902ea4d2682b52b00e40e7d80682d09249017a0a20c5300285e1da15d650fe, 0x3c281d2724d4528ec0682d05e1240180429865c040051d22788e817014d21709680902cd7e8010000c80780d006010cb82d092530178080d6014048a40ba9349e98b4149580080e40e8a51d9f620c00950112634acc5f88c, 0x80262225d4bc49c2500a00800012a840140000445087a89ce4c4101200000a390100011b862008294402304464a88812900a01400025504014002063e812c020000024a80180000288c0100001e0c85200e0020082ea56, 0x81a0d82f0007ca0d02d0008220c8270007ca0c0230000960b8210008220b01e000140523fa0380010306602e000010034708d8780140000280680e0008220a80d0000040280a0000960a0050000080180146e18802929, 0x1c050fe9e44aa4d81f9a447681d1e03f0000c80080e00400cf21fd4aaff09b01740e0cd1e0f04748d41f800452834198330001401923a03888dfd80501a0781082304e0b41786a8387800c2554769281980040c7d00c018, 0x1e28d42d80004a0a4849ed0520000a0017f81640004b0a8e39c01c739a1382700001012dc70550802962902004515cdfc588b46f42a0003346a05284b000125c71c7390128248007aaf5deb1cb094000d71ac14a12400032, 0x7f6034198f00527f49b2554788e91da350520002820706607111bfb00a0340f02104609c1682f05217128a3c4a107c2ec1d42a8586182900081a0f05d0000c91d12a4463c07885b46a8ec2e00041016c2d8003e4780f20c2]
private def c_0_2 : List Nat := [0x280102f0140000501405a0280000a01c09c050000280281180a000028008210140000700a03c0280000e0280c9271363c06901482b0000fc008590520ac1480005642c2f82b000094f705f000140192070380151192a, 0x1de1a4348003e4660348003e4688330001de504310000b20fc010320663c4d21f605263cf000a0ba174002081b4174000590020fc0100a0640cc7885c83e6911e05d3ec0a49241d3c0bb43080a0003bc3086100082065861, 0x2201743700070eeb8d486c00075ce8be30d60000083f004124381c7058e38e69ac10c23c5288024c92488a300ba124000255001740004909c174248000640500103f056175121a447e3c4a78622aa198349e06828ec2e800, 0x37ce89db3923541d80006c6fce58ee3e472e1ccd83837246f8398007caf24e20730001b0469a90e2e49d09be0e2000d908d7081c4004588771241d3857266f01d00000400cd383a7580e8000030040044308f49229440230, 0x1b0124000040680e80000207e0202494c3820d0db3a538e218479d539e4983586c0dc69628c3d358794101c986c08a20c378ac89e1cc4587511c1d38b0e2df9cb0733b8f91cb9d20eceadc23d13546f1d7bdb3960d0001c5, 0x8a0524e43440ec000f91a10e60001f8320049792f87e39f1404a2243ec0a4c69e00d41243638e0e2618e42ef0d8001040d40e20001f80206497c3f0940527802486a4487d8c6a5e39e6b83597a5cc1b0002081901ac00208, 0x2aa1cc3d1e071c8ecd707927ccdc360003e46743d0000560fc010320289792f87e39e250d223f1e2534aa8733c08ec3b38e35c1e49f3370ec000f91960f20000103f0640ac0a23f2aa7811da5f0fc250399a429a3c52f1cf, 0x382ea0428008a01f05287f00000c010018a05402508023e115181100ec1f0000254fe1d8001f440c114228000741d81d0000d897c4a07e0ec1d8000043a61d80002b07e008190144be1fa280944bc73c361a447e1d87894d, 0xb200c009af57a184f00293483c4198ff04c9140c2174b28fd1dab94142fc4fb776e2fb9f383d2046d045ba70480553608d000094f788b0008181e83d0000081f8593483c4198264b295d2c191114000778881100000414c, 0x5849204608857aae4308ae3c00a4d223f1e28ec1982648a060450686d43fc46a970a8dc5d308e71c6685283b222114b0985090d48250000060080095009447c2287608a0010303b076000201bd0942380000e0560c80103f, 0x1528584b8000560c8469e00528fd4c8bf1222544b00001003db72b90e42540001401c020078322aa780149a418862c442c22c4db84807257e244001f23362400000801e230442b911a0002c80f0560c80103f010038d7a0a, 0xb0071fda2334805c6223b3fa3c479a3402e0001900f3c8780858250b0001040250b0094001f23eafddfc0c247e2d20ac147f22882c1e40b0000129ed1340001903f052781120a72128544c0000640081f8293c01a91210b, 0xb60340d84c4347e82f80615277c030003e40180300007e164008330b80152881d0b017c068000a00c80e2237f60140681e04208c1382d05e4a91ea1b0b005c85a073fa9560e13648e8351d23b1e08d4028000a00c91ea1b, 0x204018001f200e01c0000207e0ac190010b200c4b85f052018f408b4480cc2e23c03093cf006a1302692803500a5c8fd2430fa40d293ee204034000030041641902b00203c1fa240661711e01849e814149e00d42604d0f0, 0x64890fb01600e46c922bd00e0001f80e01003c158324487d80b1626b660831abf00e0000105907e0ac1900101e00c4b85f052018f408b4480cc2e23c030814f006a1302687805b01a64928835434068fda4400e40d293ee, 0xb200c0400e0280c8078022aa780149a41883c41982648a0610ba3b17e27df389157a1a43109515c58897ac24901a1a98ff6e2ddc1e9b44e6e9c0a8170000200702b4146bc4104a2c4258aaa3f00c01c0680007e0380782b, 0xb20c80400e006780149a41e20cc132174b231057162524da84f9027dc06800032028020079553c00a4d20c402e068460885720700b80001c0c80400f15c589492c211807000014064038f0029348311612991660680003f, 0xe41459d8210000fc2c80801e0500703200400c009e00526907883304c85c51a5918823044068034ae55f85202cda87f9027dc3ac4fa965b80f425a7471c154200a51005411811023c0783b01a0007d02201e0000500103f, 0x18030000140041641f8010100381900301e554f00293483c4198264b26452ba17146310958f20be8441508b14c84c0d2c2166058b129917e27df71021d4084c591b69c0840003201e0200a1553c00a4d20c457aae434862, 0x260a8001f402604c0003f0b20080a00e06400d4b0523c00a4d20f10660990b8a3046fb8758274e8b701e82a0007d0188270000fc2c83200400c0a00e0a4780149a41e20cc132171460c13281107aee56e151046001041f2, 0x7ae9dd31c205a0000700f0020fc2c802064050040032aa780149a41e20cc132171468ec2685f1e68d10900c4263112281806c9187f816584220462480a4965492960382e834abf28c0a9bbb3b6e83adf73e704870932ba7, 0x640081f80e028020291553c00a4d20f14761a416a6c02af29d3946120104da33c02a0000103f0b20c80a1553c00a4d20c41e20cc132450308ece101505cdd00a8003e80b8170000040fc2c814052690620f106609922813, 0x200781401c0c80103f0b2004019553c00a4d20f10660992c9914ae05c0b0c45841a1b50ff1102312424503085d1d8211341341b05f4a68a92310a11606d0e02a17e27dbbbee7ce0900aba877e6d009ba64d810410800, 0x10c1d4180000040fc2c8322aa780149a41e20cc132597dcf9c1201502a0000103f22c451dd02f0000501900207e164019553c00a4d20f10663fc6202648a0610ba594762fc4fb777dcf9c12015750efcda01374c9b02082e, 0x7769b81e17f0600780801f4fc478728fa65e0400000321c37c7a32a03e0000a0293483100803803ed640800003c10dda81e000708180300000082c8140060fc078293483107883304c9140983d748ee8231213a845934b0e, 0x280c82c83f00400caa9e005269078833188da87f8264b2645188f21341342f90105eafca306942e28d1d9564688491610a48a0601b24611606d0e00c426810368526eedd19d91c082055340130220f5dcb10774544e33e6, 0x1889140c2594766452b81702cb092408c11015c3436a1fe085162311e45584d2344241341b05f48c4288088b0368710200c0da84c1729252c0705d06957e0bc080237dc09d3281107ae988e0416209b8e300c00003804001, 0x280c80105901c0fc009553c00a4d20f10660992c01702c311610686d42204624848a0612ca3b2563cc4d23206c06919a4611606c1421c4a60a8170100001640180e02803c008080640fc011553c00a4d20f10660990b8a3, 0xbe400843b91166a62f11503b17588a1c4084f0e307d50e9b41c81b0000081f85902800c149a41883c41982648a04c0c0bf13edddf3bbf05a0540000207e164018323c00a4d20f10660990bbbd77427c1ea960220000400f, 0x6405004003002554f023b0526907885f09a268792330660990b8a34220dc028ff1102312c8c4524a580e0ba0d20f55fadc28c06d1881a1d622df701d2a48710980b016001041f201602c000590040041f83274c4700289a, 0x220000403f00400c5d11c132dd1d38270160000400f0280380103f002164191553c017c1b8050526907883302e058622c20d0da87f8881189202902642e9151d8130240440aa9603802c1eabf082e980280001e1640103f, 0x82c8030663fc132dc772768803ee4623ac090000b2004040140040fc01829348519490ba0be1344d0f21e20cc7f8a304c964620114d04508aadc0de06c75a31022000008080040fc018ba0be104213a67544504cb11, 0x1fe28c0881374c0482091c4d0454088000961545288034e04c000030b2004190140040fc040293483115fa655243c42f84d1343c9198331fe28c1324503002c089ba02445025a6871c1542084014b16a291bf04115c11011, 0x4ca1a55f8110244500980b4d0104213c80160000105907e0c8078030022214b1e0052690790f10663fc13217146965dd2dc374ee4802310343ac45bee048048000030b2004190140040fc149a4188afc2f84d1343c878833, 0x3c00a4d20c41e20cc1325942e0312c0170a4059612481182203436a02017c1ba544560140589f05cfb84590200a0000a00801e164008320040fcaa9e00be1344d037052690788331fe220460c404c9140c217476a494b01c, 0x200001900f056034aaa3f00c01d61248018de05f80600003c1902b07e0151fa243ec0a4f000600eb0924068018d4c5f80500003c0402b0642304429203802d5f80c0008206800b0000fc010590280381900801e00c00955, 0x640ac0180f01c164028063c00a4d223f1143c51d8170661480b0265849150ba481182202b86803028db50ff020a480e2961743395f86928c1519e2dc11ce38cd0a50764442294830a2c967005000008018bf13edddf3929, 0x36ce94431d500c7801286a140035121f6208bc4c80060008206e00d0000201580207e050e094c36c219d29d52500a4d223f1e23b0a9a3b00c199a38060007c8d18060000200294c382ea00280001a014028000100501f802, 0xfc1900200a4a00300d09c041120293c02808200a00a0001580207e050191283488fc788ec0c4554330693c0d051d8100000fc0087038e0b1c71cd2446b08788611e294402494601740680001003c0103207e4a0a61c1, 0x110a895e96135e21c050bf170de0aa879528db43a00600003c1580e0642215e9af10a0314b00a0000c80400f0560381a3a80ab1402380510a2cc0b16257a2355118b00c1c844b6e12c120aa86b6e0a34418060003bc40806, 0x6a4028000320560fc010140102941a3a80aa0188e00a3c00a4d223f1e24f8a30900f28ed990060000081583207e020528552aa1a80586b47e890fb1822f4b8c050000100381583201e0d1d40558a011c0288500cb092408c, 0x3e4308089eb022001041f21847802d07b3e60440000f0569201a08547e2283d0686d4d48c28100000200703201e0ac528063341541a08571d1403917d332afcb1161584028450686d4d48c280d0000c81f80f4487d8c3068, 0x2c0491f9550d2258030000641640400f07e0081580e0286682aa243ec0a4920330c604478b4b32e13d9cb6b2580480000801c03c1903f0b20ac1a08514a018cd38e8a0588b0ac2490041120290140cc088486f002800208, 0x2c01802ba857a608c59a6236dc9a587254447224c4788a02440230220114c2847090c7db813101a0000700f0560c80b0b3068214aa8963161a55e80a000020078320280381583410a2940319a0aa034052bf118b089a8b3, 0xdc4940b80007e0c81580e028020078340148fc03a243ec6140692402c2cc9a8136980549888334cb395c9810e4d2c0980001c051a631f26205400008090665b70130000c80400f07e00c0102b01c0501a00a47e01d121f6, 0x5849200637817e0280001401c0ac1900801e0d04293502c0291f80d00e6682aabf0e4048038000560fc190030040200780e0148fd121f601a4901a00702c018402302201140998b57218c0b9872d6d68038000060084308f, 0xc0141a08500eb092408c11015c46abf5446bc8e44988f1140488002e8c08809308a100061553c00a4450686d4615b4131106c95780741aea4c0280001c0ac1903410a01d6108d35e8fc050293c00300003201e0ac1a085, 0x47e890198f16f0d209a8060000200783f0b203815832068214030052c4b084407c00e890148333c0044051af0c2af40280001e0c80400e0560d0428052c4b08450686d4584c28106d001c0000807e00c010320560500700f, 0x10a58897b6a3024e991b2c120189d40070000c82c80f07e008070140100143b856068215121f60520cc338f1022018be80725ed0d9198200c0001f8320b20ac040294480cc089f66a0dd4c10070000c82c80207e0ac07014, 0x3c0402b0280381a08500a1583b80611419c038096a0605b513502cc99b719700a000078080560380a00700a0184506747e1dc2b03410a240beb65302da9931350120000780e0560200a00500c22833a3f3481dc2b034, 0xac070080280152f87e12874e280063488fca687300edb82933a28c509d433e3341e9c70060000200a06909eea02a94627ccc40380007e1641902b01097c3f0944487d81498d066780088496ea154c100b0d65e971006, 0x9216d1e01840a1e004ba857e4903099a0c6ba5c70b230cbac0080007e0c8040293c0890fb05530402c3597a5c40240002b0100503f1a447e53439807012ea02a9460f24f9988070000200a4500c46699d38e2841e99f009, 0x66911f94d0e6241d40620d26699f38e2920040003f0640203f4504487d81498d3c012404ba8248184cd2e971c60038aeb0060002c8030020fc0102b06403c040054be1f84a1d38a0974030074487d81498d0667807805c, 0x10ae391f9a44be2522807e0aa524a687375018834b3e00a000020010020000a00805603802a5f1291403f1d30d8004570033488fc0394d0e6664483a80c41a4cd33e71c524008000560200a0054be1f84a1d38a00045d199, 0xac0080e0080201900f0280149a0ad25e2b842b8e47e554451a42ce064200470c41a56b9af1040180ba0b01223031a99014018000560ceb300500001c0041900f15aa5d46084012000070012d21cdb78060000ac02014, 0x292101d40620d20300b95a2682b403155012b5c28a9756a2100480001c0041587f0080201900f028064d208571c5251f87a080ea03106901805d0588200a2b4aa88a01214446063532028048000560511f9a429a1cd9f00c, 0x20101587f06403d1f88571c1e802819348524203a80c41a4060172b42b403155014a65480840140003f8080080ac1900f71c1011f955114230342b55d01800500001c0040207f0100501583201e8fc42b8e0f40140c9a4, 0x1e2008000323c00280000410a0240002b47e0180002b0281fc0080e0100104523f348215c70190805243d3a800a0183106915a4d0b380c02e568048ce01482c5b80d2ee7f1650050000ac0407f114d55a518001a0000a00e, 0x3e0022843c300605ab81f0000200218103c0003f8083000740000e0022b40e0000fe11c0d800010050a301a000020480190000509f0180000380095a0260000707f00259c09000028038009340200002c83301a0000103f, 0x19d401903604c0901c012554450222ee7f011a0a048095a5af203c088000041040940000e35e0900001c00c554451773f8bb81180000c5544534903a0780fb4a040085780220001fc5e021000038020b30400000201f, 0x50a68220001fc1601f000004071690020000908a00c6900999a0f2061d401903408813828046c6c0f818000691d401a0360480801c1145dcfe0235980900e82a04600015b5f054000070040105881400001c02057027, 0xc40b400001024070048062aa2280f81b0e60880f01d058081792f030e085a88220002280f01d0580b00002b6d00b0001a47500680301903e1cc11010038024aa88a64461c11acc5e40a8110000080206702a000010c5023, 0x4c85c1803130ed5855b510e62f819ae40680d41b02f0000c94b8360001fc040b206a0003f84006800015b660660000786706200015a45060000078080c60bc0008a03a078031550420b97802c0400b00007f0f40b800014, 0x400000801c1140801baca02a0900a8000fe0540a8000084e81b800024070048062aabc81b0206a408000012038024031551140780e82c05ebc81b0206a40bc000041800d8000090240b04501d05e0040e0062aa6900100d, 0x5c0c19d8380720ccc382364cb3c1b020000019a78330e60cc00014010010a28390000500700825e0e00007f0900c00007f0106641300005e018110693480b4008122aa0080682642e0c04501530ed59a88ab17cb9171035, 0x760f00d00c07a1002080c00003c328410000c815abe08000015b6307a0003f8140105081e000028020078510760000801c04c0c19db790720dd932cf06c0cc0007f30a0b80002f00c088349a405a0040901003822810026, 0x24040aa80a4760080688a0180b8c39786a2d04cf00c000018110693480b400810038024aa88a02a074062cc6580a81baf2018000030220d269016801020070049551140bc1002e0660316632c0540dd7901a000228d2038, 0x140001d0090120000300a00e0000282900c0001d00500c014000060120312f89433401dd401900c000048062aa0291d9a4004034450100240605288002e08816869096068060300580cda0978018000030220d269016801, 0x280301100c0000500d014000018100200000181c032000018120240001d0070120140625f1281f80198d0920d40aba8248184cd2eb71c060018000fe6180c00001002c0a80000a028fb00c0000140500a0000fc19224, 0xc20701701d5d4b28138206b40700001401c1481000000601c0280c0120180918d09203430924002d7575811042d440d01c0380000203e03800015b760340000700402c0440000700a0303092401a0617580d0001fc3880d, 0x5eb3c1002406c02d93029058000078770520001f83201e0200a0293c0890fb2ca236491d400b524b5c2880b0000c815abc05e0000791b05a0000728b0580003f80f0c80a8000083040880000500e00c0601003263400924, 0x6e00f40000307401c08019024071d40150360cc1d83d5ae0bc1003300003c0407f1120f40003a00e0640181c75005424a915240cc1980001e2481980000e03009019074014080037500541101b0540b9660380720b016837, 0x3160580000401c0380000e02c61cb5b5d01c000078041100cc0000f028698160000060e8028070180480098d092071d402202a0b01982d5d2d741201c00000c0301203806c19a0a0480f41783e0660000787f0e80f80002b, 0x240400c80603807c309240020b019aca05c61c0701607e0f0202d7068034210270862f806800056dcc218000102e8210000640ad6084000003c3f85307e0000281900e040060030c2490162ca05c0596431f0420580000f, 0x524b201a80d0000140801901800c0380603807c30924002b296b98708409c1a8155d610c5f0160000140180c0320400900d03807c92001040039ae98708208d67aba06c0f81fb2501c0000a0040bc0380000500e00c06009, 0x5988281203807ad2c1300d0000040b80100001c028030240640600103807c9206101a0601502e03a0397501608210813b4f0020000787502c0001902b5800380000500e0400180c0320340e01f0c2490072ca02c0c41d83c, 0x18098183480280d9bcacf03c0580000432e050000143ee04c000120320400180c01a82812025698b3c1303003cde40700000200c0980a000028010020000140180c0120041d007020064030120300b80eb8e334ea00aaea, 0x200180480c01a0e01c83c01c084130306900501b2ce03cd2c100245900380000c0060280081201c5dc1e00d69413da631f040038000100320480083c072034072ca04004c0b34c02813d9a80e00000c0103a00c0240c810, 0x2fa0100001201403002809006018010070020400c80e02c0340a9446945dcbd38e0aa06d99861026b28038000060981801502c0000c8100040e80300100a03003b430aa0880a86b2f466961813684b5d0501500000c0103a, 0xe00c0d8080000100280c24801c000010240400c80d01c0580384200813da6020048b5c020000240300280101401c0200801c05806b4a6da03cbd0280aa04c020000640ad5a81300003c3000f00003c0407201000004004, 0x20000600d0200e801007012018090080080a817820022d080d0140120000200a01c0040400700c049abb4a02213c1e80400001006037008000078050180880780000e0e9d400f000010060013f8038000040180b406800, 0x4018290020000100c0060b801000008080020000080900300000801c0900d0100bc020000040301500400000802002000004018300040000400d0240380500f0200181d00200e0040483e04c05817838040d25a104f, 0x30040040040281007406405801]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 746529 494368 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1153 96 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 494368 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 776864) = true := by decide
private def ptags_1 : List Nat := [0x526710005e4710005a4710005e2710, 0x5ea71000568710005e6710005a6710, 0x526810005e4810005a4810005e2810, 0x5e2910005ea810005e6810005a6810, 0x5a691000526910005e4910005a4910, 0x5e2618005eb210005ab210005e6910, 0x5a661800526618005e4618005a4618, 0x5e2818005ea61800568618005e6618, 0x5a681800526818005e4818005a4818, 0x5a4918005e291800568818005e6818, 0x5e6918005a691800526918005e4918, 0x5e2520005eb218005ab218005ea918, 0x5a652000526520005e4520005a4520, 0x5e2720005ea520005aa520005e6520, 0x5a4920005e2920005e672000526720, 0x568920005e6920005a6920005e4920, 0x5a4628005e2628005eb220005ab220, 0x5e6628005a662800526628005e4628, 0x5e2828005ea628005aa62800568628, 0x5e6828005a682800526828005e4828, 0x5eb228005ab228005ea828005aa828, 0x526730005e4730005a4730005e2730, 0x5ab230005ea730005e6730005a6730, 0x5eb240005ab240005eb238005eb230, 0x910620108906201005eb248005ab248, 0xb9062010b1062010a90620109906201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xbd062010b4462010ac462010a446201, 0xa18820109988201091882010bd86201, 0xbd082010b9882010b1882010a988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bd0a2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c2010944c201, 0xa4a220109ca22010bd8c2010bd0c201, 0x99ca30109c883010b5222010ace2201, 0x9c8e3010ac4e3010b9ca3010b1ca301, 0xa4a230109ca23010bd8e3010acce301, 0x9a0c4010920c4010bda83010ace2301, 0xacd040109c904010accc4010ba0c401, 0xaa4e50109a4e5010924e5010bda8401, 0xacce50109c8e5010ba4e5010b24e501, 0xbd125010acd250109c925010b452501, 0xace25010a4a250109ca25010bd92501, 0xb25060109a50601092506010bda8501, 0xacd06010a49060109c906010ba50601, 0xa49260109c926010b4526010bd90601, 0x9ca26010bd926010bd126010acd2601, 0x9a5070108a507010bda86010ace2601, 0xb45070109c507010ba507010b250701, 0xbd907010bd107010acd070109c90701, 0x9ca27010bd927010acd270109c92701, 0xbda87010b5227010ace27010a4a2701, 0xbd128010acd280109c928010b452801, 0xace28010a4a280109ca28010bd92801, 0xa4a290109ca29010bda88010b522801, 0x40bda89010b5229010ace2901, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x78400000774000005e4000005d4, 0x894000007bc000007ac00000794, 0xac400000ab4000009940000089c, 0xbc400000bb400000aec00000adc, 0xcfc00000ce400000cd400000bcc, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_1_0 : List Nat := [0x572c0a8420037dc26130800c6c5678ee248c0b0293e3d212c8f25d2100138b31f8519ef400390749c2c16912e4001ecf85a1ca71c80031b4da8383d954b4c160175a600723d0c663, 0xc3a0e2781288dbc5a00305805d2c000b41d661e0401886c2e184200015a604211ecd07c1ca70b01d3c061fe861c8013297179e0006302b4c08e47a16112781c90828611da989030, 0x6e89440781c800c60569810720d62850c25a1d844dea61c10990b512880f0110010912582100030e8389e04a236f2240063628c1eaf6463dc2c111c2059854282a822003d9a08458, 0x741c4f02a2d001b4dc301840063628b0f0278944daa8c8a45405164a45c53188d464b400088e4840c2d10800631c939065a3d8c1ea802d00112482c16800905189458146c90800de, 0x201e4800031844840d6205058903c09dc51289c6c268c8a456380a8b3262e028c296331a2d1ec30585d11cb4001f8f53e5a0004484c40a16826e27189c587821001885a71b64c220, 0x6480800112103588142d38c26402f829b851743fc40185a90000c464b688051743fc40185a900008c4584c28e27189c58704c8bca20031b8c2c0252b3cbcca69144706d521ecf81f, 0x7c8ec7ee27d2a538134311ce81b480280063201a0de307abd9eef87c8441ac40a008763f713e9529c09a1974740d91d20020018c220d620508068378c1eaf67b8e1c6cf09a301402, 0x4c2815718280063201a0de307a808141128378184e4000800ae581502200318088068378c1ea1162051680a71b642674460a82c90408d4a437500280063621a0de307abd9eef8, 0x249b0a20031bd5ec37463dc9c175804524554321c92420018c2830088dc9c40003d500370018d240a030e118d00185001068900420a6050001414620100a066a014000c06839bc14, 0x4ead42a3b0937c2000834482001630040063071013a420510dfee7432302e87259b43c7172b981400071013a9205019181701b40aa864396ca20a001449c6c118792a51002415023, 0x6839bc0a00a302e1044a190e2d050001c016f0285a3716800c68c0b9b48049448dd3ab91812962370018e0900369c89301828de050320000140e0f8796a6c0a8b49c49558b40063, 0x82a0605030f000c68c0b834c220749a4e272750bdd6f37607c4c86438781a0076bb9de26003c1e2f20f80118170803430713c1c83a1f5c2cc4c15153601a004321c3e40068000405, 0x308408692031558e03000a820434901806556800c000b262480c03648a800634605c3c0d7b205eef87cbe9f6fc7ebf8a8920a018065564a7416140018e01044321c801e361c49301, 0x101412e87f828f6680c008006389419ea301c0ed4c0a00009168d0b024000145a342e050042c0201000080a02000141409028001b0b00824000900804008c0b8343c14018340003, 0x1004c614181bc348a0c9cc2cb553080710a83b0e13080f000c60d1d8a5bee0160fc26650b000f6680d0500001012381a0004b01825c0500004014402400e87f804147b340600200, 0x70d53848611195e3226a7c5a00318140c3868348bc1e00008c6010a079ec827b8e054111a8b58c504e11c908a0a000c60101079ecf77c3e4283b0b3e8ea880c8b4006f530585400, 0x6b900001e0290d3a0e261846e00010500a5c0caf4dc4751818b29619001bee1310b40063028782a3b6fb84c41e0018c02020f0154cc6168c0220e410d538470f000c605533186011, 0x3d050345d490dc8a82089f868480ba7902360d0003c05033119a0e2ba7480000080828050a8782429310c910404901988ce071793ad02a8c80002008780a37411f8a64540a741e0e, 0x2f15d94a84e83c6c792000068474e0c800023d19c3227000040414028545a3220068326e399104ea24b15834000100428050a8c8801e440693a0e6b02c44921b934fc1a000080288, 0x5404c105e719b5a03e158bcaa9c4d308363600008020d440780a531b2b86ea6033114e132f15d58ca4eb081e493c8d800010118c4e1a0a0780a5c0c910e6e5730c95ce71ba980ca7, 0x404270d0503c40440d8689c210dc909d6102c8c9f578c46c00008141c612602c9a7e058001a05530198813561197c552bb408400010041a404409c3414028d96037530198890, 0x181ecd0432c075ce990d09c0063733943400010041a14028783427070313ac66f360ae0609b41465527a20dc190a00002021386828051b1b90419440dd4cad033107c2b4e2408427, 0x31808dc2e410500a0e0637848214cac86cb7728a1cce71bac55a19201b49219001882abd2c919464000210dc19590a15a2931055240803338320048a945019590d800010118d0484, 0x180449e50240d1bc7706100000d0283818de278d9461509b606c00068140c04658d8000d00808286e410b84e050f038320c4e9e910de1b89042994d86082923301810950c800020d, 0x180448e353b91400630c8d88445341bc60500890800201136c8a000d0646cde279042ce7210002c7b340602c00318c0de160c2d42c00582b8a641000040463068d8f48845060d06f, 0x120a052d920000582b6c8e8000d318646c142010818452392d8077250a8703a68348bc0c0011d8077250d496003d9a0304a0003402191b100840c22868d67f12b9c2c450018cd06f, 0xc80002020c9f4d211250c910350018c02021820822354e11c908a0c800c6010c8d818691d1a0de30060000202061cc5c99120646c14128e880bb0e075143a00008020c398b93225, 0x18c02270c8a870f77b1bc181a73858c2200b00002020ca10de0c3e9ec421a2539d10411909c00010103028733c07566b6160ac44216c884000c0c9ecd02f138d48658738743499, 0x81c3c0506051d26939ba85ceb393b02e85768dc2c9203154109d6503c1e0001004e62e4c81c3c0c0a0853a225b2c8382814afc2c0006804c619378bc4e2a1c058e4932f01da207, 0x18b095e460b0000401061840e140b02c98b64dac90411238a0f4bf18848fc12000487a2934048000d1701c0a0c0a2480cc40a84d58be718a056b248254c046042e0da490b0000463, 0x718f9389a3703c341420a41ce030d9d9783c0b800186103850164c5b0449016000081a0702830246e33a682c92033102a13562f9c63e4e118369009000186103850164c5b26c2247, 0x15a54105e2db410e55040001a070283028120b2480c17620b82a135638c502b592f1209530118b6b8090000202339b80e05060182e3244155a4d02f05c000d01030cec4038142a13, 0x400018070f03c10124e9844007000201e1a0c024b0e7089048e12000080282088001e1a038780a0c09274109263055664808b9c6e080003402070f0493a05060182ec41705426e3, 0xb800282c1685800631d85000024504800050f2741c0a06000c2200500014090480018090d39c2241048000e0a0483d2e1c0480004013983c00070491c10110e39d2e1a06000046e, 0x5d41b00004d21900005d2120001c080f4c25c361c61010000c3d84808470886434040018c601a000090819001ec2e1202010006b48010b2d36a01808000681008000b2d44a0a, 0x38505a3f479dc7a0d7004c000d0983400070484832970d87042ed081ec34160fa982000318e03e000481c44f30c848361c108983e0508038c21000004e0220018dd8210018dd61c, 0x10bb4aaa6162cc48231c828000408030f61709ad42c0a100884a500fa98080031bdc4a0008904440000bd8400004840187b0d2996a1f104442cc31143c2c0031c40440000c382c00, 0xa84142c61982d5eb62204800023d04000017c80400637c03c0004049bd240503155a4d02f030000404848321b2187124212abb414000202808000481c30120c83d30970d90c3a1c, 0x88d8449c5b0d020a1220cd5e0c0002414201283c02fa11044f6350a1416a0100024140c218802222129541e017d04894350a1418c0a00024184310094aa22240440a1e1b2716634, 0x30793a0e620541aac71af88c9c1f0cd420b00010141111004de92028786c06620541abe56119383419a8402000508822010f0d93a0b0611c20c21a1193eaf18804000a008793a0b, 0x300828f6010000802091b8040002008680600050240204039bd24050f0193a0e01b10c86a0a835c60b480ac100218808000233808000a021bc0a92]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 776864 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 214 34 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 776864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1040096) = true := by decide
private def ptags_2 : List Nat := [0x5a4b5000564b50005e2b5000562b50, 0x5e6b50005a6b5000526b50005e4b50, 0x5a4c5000564c50005aab5000568b50, 0x5e6c50005a6c5000526c50005e4c50, 0x5ab250005aac50005e8c5000568c50, 0x562f58005eb450005e9350005eb250, 0x5e4f58005a4f5800564f58005e2f58, 0x5aaf5800568f58005e6f58005a6f58, 0x5eb258005ab258005eb158005ab158, 0x5a306000563060005eb458005e9358, 0x5e5060005a506000565060005e3060, 0x5eb160005ab16000569060005e7060, 0x5eb460005e9360005eb260005ab260, 0x564e68005e2e68005a2e6800562e68, 0x5a6e6800526e68005e4e68005a4e68, 0x5e2f68005a2f6800562f68005aae68, 0x5e6f68005a6f68005e4f6800564f68, 0x5ab168005aaf68005e8f6800568f68, 0x5e9368005eb268005ab268005eb168, 0x5e3070005a307000563070005eb468, 0x5e7070005e5070005a507000565070, 0x5ab270005eb170005ab170005ab070, 0x5eb178005ab178005e9370005eb270, 0x5eb478005e9378005eb278005ab278, 0x5eb280005ab280005eb180005ab180, 0x431820003b182005eb480005e9380, 0x53982000439820006b1820005b182, 0x42a020003aa020006e1820005c982, 0x43a020006aa020005aa0200052a02, 0x5b282000432820003b2820006e202, 0x5ca8200043a820006b28200063282, 0x5cb0200043b020006e28200065282, 0x3990a000543820004c3820006e302, 0x6990a0006190a0005990a0004190a, 0x6210a0005a10a0004210a0003a10a, 0x6510a0005c90a0004390a0006a10a, 0x6b18a0006318a0005b18a0004318a, 0x4ba0a00043a0a0006e18a0005c98a, 0x6e30a0005cb0a00043b0a0006e20a, 0x6e1920005c9920005438a0004c38a, 0x6aa1200062a120005aa1200042a12, 0x43a920006e2120005ca1200043a12, 0x6e292000652920005ca9200054292, 0x6e31a00043b1a000543920004c392, 0x4c3a20005caa20005439a0004c39a, 0x4c3aa0006e32a0005cb2a000543a2, 0xff4000543b20004c3b2000543aa, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x113c0000112c0000111400001104, 0x12440000123c000012240000114c, 0x155c000015540000154400001324, 0x1774000017640000166c00001664, 0x17bc0000179c0000178c0000177c, 0x180c000017fc000017e4000017d4, 0x18bc000018ac0000189400001884, 0x1a940000199c0000199400001984, 0x1dc400001ccc00001cc400001ba4, 0x1de400001ddc00001dd400001dcc, 0x1e0c00001dfc00001df400001dec]
private def c_2_0 : List Nat := [0xb4b5f56f3bf65c40f364f1784814156ef70073a40df600b1b23b3b00b4b55af500f24a4bf32c88a0050c6ef4006a9405f300f163642a8623249cf200699203f1, 0x1cf200f2f44cbc844849f32c88a0050c6e4c00f7f8b1b2cee3674ce2f3642c5088f605245c780b148b75564c00f2f849f800f3642cf1883548248ba02ff800d3, 0x23249c4b004b494db249004ca1f364f1f4f729e56776483e7814156ef80088f224f557508be5672f48a0f700a1a5adaebccd84bec033c2f2c35076c4f4008da4, 0x241a0911a25756990e0011902f31ae11004ce88283167063646a4b862a4dadae0e0e004ca1f849f163644b864da5adaebc843733f24c002730e567f2f5374d00, 0x496a64902d2cf7a0f4310e004ce882707483160e496a64902d2c30f42c006e6aa5889623079b8f2d2d00241c8b7357a500e8484a6b90004ce87470830e699223, 0x92a22356992d00453230f445000e4c88249245a1f4f7450088249231a090484a0bb2784547ac1c5cb945006662bb4c00f36ae88283162c004ce882837074160e, 0x14785e9673a5f5030096484a3daf99f55096006e484a3daf75f5509b00031a7803002c23248896484aaf29bc8466002c450e4ce88283777f741650a52d73905e, 0x3d0003490e4cf169e88368777f74174250732d000e2c4c452df1668b0305880df429bbba65030003a10e2c4c2df19b040c878c3d03000e2c4c2df145038b9b04, 0xbc651b8437a18d0d040003490e2d3df17a45617481a1041c9c1c00f161814b040c86938c27bc6584367400bc89650045e545006776404500e88283687716427a, 0x4c423df6ac0bf5575d7204000e03492d3df11c0504bb451bf6a1554d2eae030086234b1a99a255550004e56703f5371b000e032d3d1c0549f1614b9c86042779, 0x3b401c0083ea09eb9e0e00c5010100038a0e041b0400f673e88283161b0004455e42a24ed3b4b56f3b40040004f55737a2ce675d5e6261b70e00038a31322a91, 0xb9201f55737a267507a5c60b91c0049038a049269010e0b14151cf557a25d5e7e04004904926901038a1b5e421c1c00038a1b4969920e0b1415a27556b4b56f, 0xe2d2e38404001c0470038a452d2e4ed3d46f9740d53b00a2720b2e00047049038a9269010b14151c1b752da256d46f9740d51c005c60b92d000470496915038a, 0xe87f3b0004038a62616a2d2e72e88317170004b0946a08b71c2d005e2d1c00035d475b70b815436d08959d220800038a04701c3b1bf557372eced1676261b75b, 0x1b170004033b9a9d9e6425944d00e576c467e6e757c3c23b00038a17e56776c43b1c1b4d9a57f5c2c3170055bdbf5700bcbec0550063642d4d002ea23b2a3b00, 0xbceb0229882292081b1c192d02002de42d00ea2ee26f35e32d00f550080003ebbc17048a6a9402ea150d781c2d28a0ac08020004038a174d624e94d3f56f9719, 0x99240400022e141558597503000302e56776c93bc4c697c3c7c2c85502001704038a02c5979d9e258894322908841b1c78a2355692990e0a0d7502001704038a, 0x4c2c453d4e2e2d0002bc84652324175937a288321700028d993258a217000265bc9d9e250832a2514e9a0a00bc8465888d37080002789203830e092311a25859, 0x27789204011700e5c93bc8c6c72d000ae17604272a000ace6704271700bc65840a494835a23132a00a00bc8465cd040a172d861b2a374c2c0a00cd046517862a, 0x2b248f93071700025162912c2a00020ba23849ce676b03785162912c17000a313217492aa0d390480b6778270b00323149a090482e0bce67784e2a000a172a2d, 0x204514c4e61dd6f4bde409d9e94252a00d3e54e04000b17867804010100020ba259580a4938174835c1f0d36f57ef2d2a78038283ea6816ed6a6e29a78d0f, 0x8059e9d2504001cb75b5db91f4b209e9c220300020a0ba258591b178601514c042acf674e61d04b9d9e25948d993d0d03750c07a37c1d010004e0df2a762d2a, 0x82831608000401c5cee1e8e93ef1eb070002011c1b5904c5cde1e518278b0400040504006776c42d6555c3c2050002011c1b5962617ab75d5b7b0d038b27bc, 0x90c7d0c0002011c1b595b0b8b1807048428b779530c6b77411a690e2000020704011c1b597a08150d6949882c0a8b310ba0471700011c3132ac0b0022269e0a, 0x4011c1b1a16f10d497a66530d000207011c1b82837716537a160002011c1b595b0b8b0704203e690cf11a82837716537a0c0002011c1b595b0b8b18079e0e1f, 0x43b6b3540b000405070001c5cde8e9eeebec0400011c0401001b07170550046f04000204011c1b595b0b8b180cac0d9e9d1fab33a65a711209067a8054040002, 0x1c781514756e584f3679b1433cb30b00050ba40c05000129adae330c00020105625350656f290b0a88493a85f1680b00240a0a000259928b492faca05b3f4ab1, 0x70462051c780c8d0a92490b8208906ea00f138faa1e0b00070204620c8d0a9249051c781514756e3958480bcfb1d03cb3981e0b00040207620c8d0a924905, 0xd05493af1850500010207040d0b5065051c59a22f6fd40c6288a00a19924a4885dcd6dbd7dad8d905000407020b5065051c59a22f530c62683a88a00a90920d, 0x70149928627bc65ae848e3437f2a4a8400c00010205072c94850a0b0c924a38b08b2830a00b000107052c0b940a856127b0864a0c0001bc8e0b00070201620b, 0x20104050c210d8ecccacb0a853a8d309d9e03067ab7151d7caa1003000201040c0a3a8d40420f33a95f466c09067c060049aa9f440f0005070c494bf1610d00, 0x1048306000b0c03000b010100050c0a019c0301000102070506580c0a0d853a8d49614f696515307aa21c01000102070d853a0c0a49990361691514750600, 0x301070251010001046901000b4904000108720300010405030607080a020e09234b1152a299590100030a0a00081c080008057a0800010408080001050b3d07, 0x0]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 666115 1040096 autsM_0 autsA_1 autsB_2 specs_2 [] 8 8 255 63 166 38 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1040096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_2 G hModel
