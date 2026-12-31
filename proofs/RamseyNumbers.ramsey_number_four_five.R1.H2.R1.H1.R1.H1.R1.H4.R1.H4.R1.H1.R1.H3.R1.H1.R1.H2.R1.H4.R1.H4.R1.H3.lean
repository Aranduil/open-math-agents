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
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 746529) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 494368) = true := by decide
private def ptags_0 : List Nat := [0x270630005604b0005504b0001d04b, 0x5c5630003c5630005c0630003c063, 0xc02d28b0c01b28b0c01728b0006c563, 0x1803938b1002d38b1c01b28b1c01728b, 0x526710005e4710005a47101402d48b, 0x5e2810005e871000568710005e6710, 0x568810005e6810005e4810005a4810, 0x55e9100049c91000598910005e8810, 0x5e6910005e4910005a4910005e2910, 0x5e4b10005a4b10005a4a10005e8910, 0x5e4e10005a4e10005a4d10005a4c10, 0x5e931000569310005e4f10005a4f10, 0x45c6180045a6180045861800456618, 0x5a4618005e2618004606180045e618, 0x5e66180056661800526618005e4618, 0x45a81800458818005e861800568618, 0x49e8180045e8180049c8180045c818, 0x5e4818005e2818004a081800460818, 0x494918005e8818005e681800566818, 0x45c9180045a9180045891800456918, 0x5e2918004609180045e9180049c918, 0x568918005e691800566918005e4918, 0x5e8a18005e4a18005a4a18005e8918, 0x526c18005e4c18005a4c18005a4b18, 0x460f1800460e180045ed18005e6c18, 0x569318005e8f18005e4f18005a4f18, 0x5965200045652000554520005e9318, 0x4de5200045e5200045c5200045a520, 0x566520005e4520005a4520005e2520, 0x45a720004567200055472000568520, 0x5e2720004607200045e7200045c720, 0x4949200056872000526720005e4720, 0x45a920004989200045892000456920, 0x4609200045e9200049c9200045c920, 0x56692000526920005e4920005e2920, 0x5e2b20005a4a2000596a2000568920, 0x49cc200045cc200045ac20005a4b20, 0x5e2d200049ed200045ed20005a4c20, 0x5a4f2000460f20005e2e2000460e20, 0x598628004566280059462800569320, 0x55c6280045c6280055a6280045a628, 0x5a4628005e2628004606280059e628, 0x594828005e862800526628005e4628, 0x45a828005988280045882800456828, 0x4608280045e8280045c8280049a828, 0x5e682800566828005e4828005e2828, 0x5a4a2800596a28005e882800568828, 0x49cc280045cc28005e6b28005e4a28, 0x5a4d280049ed28005e4c28005a4c28, 0x5e4e28005a4e2800460e28005e4d28, 0x569328005e4f28005a4f2800460f28, 0x4587300045673000594730005e9328, 0x49c7300045c7300045a73000598730, 0x5e4730005e2730004607300045e730, 0x456a30005687300056673000526730, 0x59ac300045ac30005e2b3000596a30, 0x59ed300045ed30005e2c300045cc30, 0x460f30005e2e3000460e30005e2d30, 0x5e933000569330005e3030005e2f30, 0x45ed380045cc380045ac38005e2b38, 0x460f38005e2e3800460e38005e2d38, 0x5e2b40005e9338005e3038005e2f38, 0x45ed400049cc400045cc400045ac40, 0x4a0e4000460e40005e2d400049ed40, 0x5e3040005e2f4000460f40005e2e40, 0x45ac48005e2b48005e934000569340, 0x566c48005e2c480049cc480045cc48, 0x5e2e4800460e48005e2d480045ed48, 0x5e6f4800566f48005e2f4800460f48, 0x5e2b50005e934800569348005e3048, 0x568b5000526b50005e4b50005a4b50, 0x569358005e935000569350005e8b50, 0x5e4d60005a4d60005e2d60005e9358, 0x5e8d60005e6d6000566d6000526d60, 0x526e60005e4e60005a4e60005e2e60, 0x5e936000569360005e6e6000566e60, 0x526f68005e4f68005a4f68005e2f68, 0x5e8f6800568f68005e6f6800566f68, 0x5a5070005e3070005e936800569368, 0x5e70700056707000527070005e5070, 0x5e937000569370005e907000569070, 0x527078005e5078005a5078005e3078, 0x569378005e90780056907800567078, 0x8906201005e938000569380005e9378, 0x89462010b9062010a10620109906201, 0x9c462010b9462010a14620109946201, 0xa9882010a188201099882010a446201, 0xa44a20109c4a2010bd482010b988201, 0xa44c20109c4c2010bd4a2010ac4a201, 0xb4e22010aca22010a4a220109ca2201, 0xbd883010a4883010b5622010b522201, 0xb9ca3010a1ca301099ca301091ca301, 0xac8e3010a48e30109c8e3010bd4a301, 0xa4a230109ca23010bd4e3010b4ce301, 0xb5623010b5223010b4e23010aca2301, 0xa20c40109a0c4010920c4010bdaa301, 0xbd4c4010ac8c40109c8c4010ba0c401, 0xb4d04010a49040109c904010bd8c401, 0x9a4e5010924e5010bdaa4010bd90401, 0xa48e50109c8e5010ba4e5010a24e501, 0xa4a250109ca25010bd925010ac8e501, 0xbdaa5010b5225010b4e25010aca2501, 0xba506010a25060109a5060109250601, 0x9c926010ac906010a49060109c90601, 0xa4a260109ca26010bd926010a492601, 0xbdaa6010b5226010b4e26010aca2601, 0x9c907010ba5070109a5070109250701, 0x9c927010bd907010ac907010a490701, 0xb5127010b4d27010ac927010a492701, 0xb4e27010a4a270109ca27010bd92701, 0xb4d28010a49280109c928010b522701, 0xb4e28010a4a280109ca28010b512801, 0xa4a290109ca29010bdaa8010b522801, 0xbdaa9010b5229010b4e29010aca2901, 0x728a3110628a3110728831106288311, 0x7b1631108b1431107b1431107b0a311, 0x7a8c4110728c4110628c41108bd8311, 0x7b1451107b1641107b1441107b0c411, 0x7b1651107b945110735451108b14511, 0x73564190835441907b1461108bd8511, 0xbc184190bb9641907b9641908356419, 0x62ce5190bbdc4190bc1a4190bb9a419, 0x734e51907ace519072ce51906ace519, 0xbb9a719083167190bb9a5190834e519, 0x72d062106ad0621062d06210bc1a719, 0x831662107b1662107350621082d0621, 0x7b96621083566210735662109316621, 0x7b168210bbdc6210bc1a6210bb9a621, 0x7b96821083568210735682108316821, 0x829272907a927290bbdc8210939a821, 0x7ad2729072d272906ad2729062d2729, 0x83567290735672907352729082d2729, 0x7b16929093d672907b9672909356729, 0xbc189290a3d692907b9692907356929, 0x829283107a928310bbdc9290bb9a929, 0x82d2831072d283106ad2831062d2831, 0x73568310831683107b1683107b12831, 0x7b169310831493107b9683108356831, 0x8356931073569310931693108316931, 0x939a9310bc1893107b9693109356931, 0x6ad2839062d2839072928390941a931, 0x73528390831283907ad2839072d2839, 0x73568390831683907b1683907b92839, 0x93d683907b968390935683908356839, 0x941a8390bb9a8390939a8390bbd8839, 0x93169390831693907b169390bc1a839, 0x7b96939093569390835693907356939, 0x4a9020003a90207b9694108356941, 0x3b1020006a9020005a90200052902, 0x6b1020005b102000531020004b102, 0x6d9020005b902000539020004b902, 0x6a1820005a1820004a18200042182, 0x6b1820005b182000531820004b182, 0x5aa0200052a020004aa020006d982, 0x6db020006da820006da020006aa02, 0x64b820005c3820004c3820006e302, 0x4290a0003a90a0006e58200065b82, 0x3b10a0006a90a0005290a0004a90a, 0x6b10a0005310a0004b10a0004310a, 0x4a18a0004218a0005410a0004c10a, 0x4b18a0006a18a0006218a0005218a, 0x4aa0a0006b18a0006318a0005318a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x5c38a0005438a0004c38a0006e30a, 0x6e58a00065b8a0006538a00064b8a, 0x4c39200053b120006e29200053a92, 0x6539200064b920005c39200054392, 0x63a1a00043a1a0006e59200065b92, 0x4c31a0006e21a0005421a0004c21a, 0x4c39a0006e31a0006531a0005431a, 0x6539a00064b9a0005c39a0005439a, 0x652a2000542a20006e59a00065b9a, 0x4c3aa0006e5a20004c3a20006e2a2, 0x653aa00064baa0005c3aa000543aa, 0x40006e5b20004c3b20006e5aa, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5ec000005e4000005d4000005bc, 0x7940000078400000774000005fc, 0xbb400000994000007bc000007ac, 0x100400000ffc00000ff400000dd4, 0x102c000010240000101c00001014, 0x10740000105c0000105400001044, 0x1104000010b4000010a40000108c, 0x112c00001124000011140000110c, 0x122400001164000011540000113c, 0x143c00001324000012440000123c, 0x1494000014840000146c00001454, 0x155c000015540000154c00001544, 0x1594000015840000157c00001564, 0x15c4000015bc000015ac000015a4, 0x15fc000015f4000015dc000015cc, 0x17740000176c0000176400001604, 0x17b4000017ac0000179c00001784, 0x18840000187c000017dc000017cc, 0x18c4000018ac000018940000188c, 0x190c000018f4000018dc000018d4, 0x198400001934000019240000191c, 0x220c000019b4000019a40000198c, 0x226c000022540000224400002224, 0x24340000242c000024240000227c, 0x2454000024440000243c]
private def c_0_0 : List Nat := [0x165599670bd65000185a168001695a16a0bd68001c3711c5459c3000212255000018af15008400b76debbef1b3c18574711f08963818002f1bc0180859c06000baacfb3c00b3edebbc3729cd75c2cf, 0x68136a5c100168595c5065c070506700006f9bf419c50016959d6a54c555e454599c645dc4001775e1791a1790016508d6a0015070d6659d1771969001655a02259c005a16570dc7089660001859565, 0x165061a308d93664a9604b86e9176ecba0756008c00061542e10657dbf06c4754cb80001855193575532a437655a30019468d95001a4694eb6500064d94654cc64c005941a068005c157705c500165, 0x1a83ddb86a000595686ddb9049b8001655a1b86d8126a000654380e5a8699a73aceb0017a5ec696fc005a5a45a953155a55e5a4001c011da5001c308c545e43912199690007016954dc5068b508c23, 0x5650500018560b900021595680615b6019554d5d0dd54b42d15e4a7b4ad3b50d763855665a10644845c59709a04141c0f1aa58958050b95bc1900018552cf001655a012af0005a165065c7001a835db9, 0x3adb90e59971dafaf1c2b3ca75a41945c57685b12e4ec0f9050bc14579625b8b71d17f05000691c470c545e5bf3adb90e59971dafaf2cf29d69681b03b03c684192e4594142f0515e5896f1d41900018, 0x3b1a70e17d5ec680f000061630f800b3c2f65579414393b1a60e17d5e8680f000061640e4006e4a75c02f001c470c545e43905019680ec684251650505000711c31502415cb906400691c470c545e5bf, 0x15dc4afd93164a91d57004cd80e4ec0f824055b00e4007102505db13600056013574d73619504c005941304c000847c56000086e01d400062df16400086be15c00086bd15000b3d790bd950f0302e43e, 0x5e455001626e5ab6381a29da358c006055d0696200283a1d3b578004a70ac230956400bc8054a4000fa77a30d80f8004a70b36000c8b11c0131516870f800050396e42f5c1932a439000145a5530f054, 0xbc9c36656f588e539d63439804416f000de41e2b60000bc9502609a2416f671c03e1013fa025bc00242f226898394e7379fa5bc0008490240000849a268000849826000bcaf3bd5640016a54d5d0dc55, 0xa76adaf400aa2ab48ead00298c0b04c1706c1d23ab2ad4e69d0029ba6a9b0029ca752fa68004892ba629900298a669a4be98002f8be62b001b046a6e6fc00d091f6c000c464f6a800a3a8f485a300195, 0x54055bcadd4423054000bc99566562394e78c23000269a32d4b7400aaafab50009767f46aaa00300a629bab6bda82a9aa939a8000c029ba6123beaa04aaa000164c029baf6beaf800bdaf4af800c0298, 0x12000595680a6b6002b4ad94cad6b500195155c343af24416f0fa98b7b13c513b9f299492308c0000fa984c677a6524542de0016470d6fce1a36a9bfbde2b4c653a66fa5416f002bebde2ba810e4c595, 0x9fa7bc6731c4307c6b32c7333c7b34c7ef0c8737522f100335cdaf0003420040100118ce11800312c5b15ba800b7aead0aef46f45b7800d0b43bbc0099a504baea002889d52eb78005881a54c3712179, 0xc0703c1706c8b0cc370ec3f2bcbb2fcc2eac62769fa7bc6731c4307c6b32c7333c7b34c7ef0c8737521480003ec2f11c0301c0f05c1b22c330dc3b0fcaf2ecbf30bab184c0d848a604626f4680147676, 0xc771ec83215253698548003424791f9712c00311c8af146a5894d45468000f9189bc014691d47d484be5794a7ea15259865e4b13fa265f4dd1a0012f94a575294ea26614b14199a5f4d67e0030bc4700, 0x49940a11250012f4c25c96d189de7c496f20140651406001304be5c96d189f277ce33ccf69894a574b29e52314cfb13d0740cff02c1305c1b0748eabab12549400a613b51683c4f15c5f18c6547c6b1b, 0xce6769473a4952100d250027246d2000e94ced1900c009611a01a534b145a5d4f97125a113649a654940094e589c91a01a4f9ce95ce54d52f3a9ee564952146d2000e94ced194b0009625ca212d97e6a, 0xa1e6550939a040300140bbf4400803ce339ce80200345d19400012c4be88a01369953549a524b0004952e9826a49d2da12574fd2f00125a326b4ba88a013549e654b00046806962534b145a5e549e14b, 0x996604992e95e524bd3548688008009da7b5292f0000246806d1c034b27b4852fa012c0014e53e6c4b00098684bbd4000c0046806d1d2c50002bbe7b00e615394f9b0020011a01b474b0029ed2549e83, 0x2609a5274c6ad4b0005a165ad2b719c2d19c00b79259431193eb419e8c9a51819c005956806130a5698a6829185d1198675e0670005f1857718400d091e47eef00a7546f454940046806494024b127, 0xc7f1cc7861001259432118700c2f0cc8b2bbab2ec3718cbf0ec671acc30fcc710c7f1cc786100125940614c2dea692c1712fa0d274c6ad184009de8cb792f001655a0184625a9ba70099cf16c5c5e05c, 0x308cb1845f0001877461001650b82e002b5a629bad8375e4611985f53467ae12c17c00595680b52c00018744670016859467496504c32118429a7300c2f0cc8b2bbab2ec3718cbf0ec671acc30fcc710, 0xb846600066afaf78aea0bc855578550003ec4d29567145785519800655638c05570d0e588e5bc83ea3131c4eb5c513317e7c51cea4563115400ad698a6eb658c55589b971c486bebc62c5f54d700b8a7, 0x298a6eb66c26e9c02629cbd520c1659973354a0001876548001685942609800058db5015c1d01600018585400001857d39000185813500165ba12f002e3b92e64391500021b950e00018b886700021, 0x54f11ad698a6c5bad8c1172530b8cb1845c001c4665955a71317e694a559c513b5be6417000461b09ba70099b9a629b966b6529700dd7916c5c1797a5ec6916c0059568060295e45b73c5e5e97b1805b, 0x2bebde2ba805f5285f0016436298bdc604ae699813152800c8b11c0060488d8980d8002539614518000afaf78ac5f17c00be9c470ebebdd50a8260992f24ec5f000395a5c466455051950bd936e570, 0x4c8c40aa8b0acc776978001685942b0ac005a1650a82a001c358508655778b4d25dc00655c392d088aa4834177001958aa4834161000211dc77002980e595711c342ce28a90b00279ca95c00274c6550, 0x1705f461bf68cde70d0742e9eafaf78aea0bc99316eeac61506c1a471dafaf0ec681176c4591d46619d154bee96093554c244e4166c9615dd0c4ca509f696535142f92132e172f8005e282a193c5e000, 0x71199154146542f6e5702ad971705f461bfafaf78aea064c5bbcb23c9726ca329572eac61506c26e2f67009ad42f8075192c328080acc776c09000070253c01c000e56971199154146542f6e5702ad97, 0x16ef2c8f25c9b28ca55c70da341ed4691c76bebc16475198674552fba4ec681176c5824d55309139059b25d856231830f47e0f0c84f4e75be1582d802c4f234833915f1118460016b5c87e1f8000e569, 0x855db3142ca8d0c001650b02c0002b31ddb2f8005a01e078001647564d2c329d61e887830b10002121c87000211e87a0002120882000395a5c466455051950bdb95c0ab65c5c17d186febebde2ba8193, 0x711991545f16dc342508209186feeac615068d076c26e2f67009ad4691c76bebc16475198674552fba4ec6818245db14d55309139059b2231837092c328b1079bd071402f90c322b3a8ca43958007000, 0x4d55309139059b2231830701e31c208560b500c534eae600a207000afaf70acc74f215314c3a9ddb859454b020ae420002bebde2ba82b1a8d3107800050396542f6e5702ad97172bebde2ba82f264d69, 0x44a4c02400050396542f6e5702ad97172bebde2ba81935a5c46645517c5b70d08bc909119186ff23c9726ca329572eac615068d076c26e2f67009ad4691c76bebc16475198674552fba4ec6818245db1, 0x6542f6e5702ad971705f461bfafaf78aea064c5bbcb23c9726ca329572eac615070da341cde6c26e2f67009ad4691c76bebc164756247758577421095e08e1b0091181c4c8c482a153c0d231d80ac4d3, 0xd9e402400084992380008493214000e56971199155c317d186fda341d9537abebde2ba82f2078206010f11a2c7f0e82100008485118000849608000084840780070e2a7e482070000e5697119915414, 0xbc8847e88e119fb600e84362e0c8000e56971199155c3051950bdb95c0ab65c5c17d186fda341cde64c5bafaf78aea0bc9a471dafaf0591d46619d154bee954c3c42c09070df0c8e1211fa2148e7ecea, 0x210000e56971199155c317d186fda341d95378140bd9316ebebde2ba82f20c8e638484221fb7e0920c800084922480008488220008a62c42084000395a5c46645570c5f461bf68d07654deafaf78aea0, 0x16cdfc0703c170602707461bfbab18541c368d0737ad4691c76bebc198674552fba4ec681176c5824d4244e4166c9761588c60c3d1f9f01085090e2e3f51221e067dc85108000bc591d5b939cd30d1f0, 0xa82f20c8e51647534833210e371199155c317d186fda341cde108797f02021de58b85010800084791e4000516954c3c0e5950bdb95c0ab65c5cafaf78aea0bc832394591d4d20cc8438d93711991545f, 0x24c000e56971199155c3051950bdb95c0ab65c5c17d186fda341cde64c5bafaf78aea0bc8591d5530f03237ce3394d20cc84109108b8877ddfc21442000145a5530f0396542f6e5702ad97172bebde2b, 0x1c0de45db14d4166c9761588c60c3d1f83c4250f44046140961103d002bebdc2f164756e5530f1e71103581a283ed00388d08de413d044002bebdce932e28830d03d247258001e8871c20c1c00094321, 0x665c76bebc64c6619d154bee93b1825a553680244e5702ad971705517d186fda341c421dd89afaf78aed46c26e9c0262f6a0bc85bbab1854323c9726ca32957301c0f05c1809c1d781b31ac731ec7c93, 0x8aea0bc8444450d600d292a493c844000140e5950bc591d56971199155b95c0ab65c5c17d186fda31087770d073799316ebebde2ba82f28b8d538e4c600ef4224611000711c3050396542f16475691b9, 0xbc85bbab1854323c9726ca32957301c0f05c1809c1d781086c1647568c7770d0737a0c3c0d50f444384d38a24942070000140e5950bc591d56971199155b95c0ab65c5c17d186fda31087770d07afaf7, 0x16475198674552fba5824d55309139059b270c7044913ae5464b07e2f808ad8c17600800319c1d321f800050396542f6e5702ad97691697119971d8964c551705fafaf78aed46c1189ba70098bd6fea0, 0x110e734eb182cc7020000e4146542f6e5702ad971705f6c16971199155186febebde2ba819316ef2c8f25c9b28ca55cb52eac61500271ac731ec7c93c0703c17069b8bd9c026691c76bebc3b1a045db1, 0x6257054dc33b0ab6818265d3545c246c539059b2172bebde2ba805fb52f26c11816e709b9bfc8f01ba8262f5a3c9703c6107c9b0554328c1b2957009c6b07c7178c7b1f108771b093020ca32eb944c3d, 0x60077421610240032b1ac1f1c024c3c7afdc7efe24d4c01eb005a5ebfc0700143512b3058004a82b31c077682a01c00beafcbec09000395a5c466455691956e5c76bebc0502f64c591d46619d154bee9, 0x16ebebde2ba81a471dafaf0591d46619d154bee90703237c1c000395a5c46645570c146542f6e57054c08684254d4cd6585c17d186fda341cde64c5bafaf78aea0bc9a471dafaf0591d4e74422e38c32, 0xc615070da341cde6c26e2f67009ad4691c76bebc16475624ca32eb901c09ac4c70707758577421095e0c38546c01c000e56971199155c3051950bdb95c153021a109535335961705f461bf68d0737993, 0x9ad4691c76bebc164756241c1dd615dd08425781b20c3c0d59262e34c09000395a5c466455051950bdb95c153021a109535335961705f461bfafaf78aea064c5bbcb23c9726ca32957301c0f05c1aea, 0x710943e478a0d007000bca168b8c034e14925080700001c395a5c466455051950bdb95c153021a109535335961705f461bfafaf78aea064c5bbcb23c9726ca329572eac615070da341cde6c26e2f670, 0xafaf78aea064c5bbcb23c9726ca32957301c0f05c1aeac615070da341cde6c26e2f67009ad416475691c76243c01c09c1d780703237ce3394d20ce28211098b807002bebde2ba82f21dc6c830f03d0d5, 0x5c16954dc4021a10953533596171c301c876645517d186fda33799316ebebde2ba82f2164750f03237ce3394d20cdf7210857f009000395a5c466455051950bdb95c153021a109535335961705f461bf, 0x5a41454c39655996e42f5c1931647515408684254d4cd6585cafaf78aea017ef24605b6fda33790701d11434091dc1c3b8d28b0e635a476010901c00bca4a358f28b24937d098a41c000140e5950bdb9, 0x65419072bf08d7909038064005e97b5f068090001505708c0064ca92a198659973301c001a669cec0640001dab0500001d9c024005a5c401c085895d08c19695ba1281b2e407001816716902000711c3, 0x5483a12c58555515c47412c0064c592a0666557e19ee9b8d2fb92e643844001c02d4ba4d44200165b6c3d00165b683900021b4c3200021b482b00018b442a00018b402500007700756a059638b507000, 0x340057581069ad4199d5f9956a56a59da26e01d109921118e6b015721c0b2c726284b6345502d5b0e8aa5540b0009d02d511a4685c40b0002102c0b001b841573152c915ec7b02c5b0ac4154002355b, 0x6e4eb0f1570940001c08700b55758e70567649c86881c04d62095790a8240ac380c9955fad5b5ad7b62d90e43db707202d8a3dc176b1054181b678b90e84a1a15a5c40d0298c028000840a028000840d, 0x64d5b548ab614a86659d650220e9b55b812045ad0440006021b7ee064c321cc7c638390008a225c30c80001da90ad676882b000076a56711192659973342b002cf0942a00007071c02d58e561790900a, 0xc0000616859439551ab638b86f84754d936595f1c830629602e8110f0126d422664a82a585044005a1652757f6a5ac6b422365c866c8d0f000084185a1656ad8e550b86f84754d5f0c1602e996b7ee0, 0x588b65618e0640001d95021c064ecf15057b06c3b12c50ac13b3811b36c6b22ccb2812000180856859439b7ee0b86e264d8e6acb8044cd65c720c1996759408ae3b91b5b9412b9ae9ba011000a82a585, 0x638440c8000847d1f1b66dcf711000164671983d000076383c000220c030000076ad8e700b52a5930c0000642f0bc0002414050000a9a5050000241408809000196e42200007064080a823afc1c64c12, 0x11d02894e635a248ecfa11c00c47003c0ee110d2c2e3a3ea3f890d311c00c47003e4fc8e84400014024220bc300f193110b65f830000190e4440000764c1c0f5154bc32ba44804c110e400084320e471, 0x11c48128df3e8ff8f623358550004a3fe3c890d3128008f6253584a00322c470bc00f93f048340ef888e8356238fcff12000c47003f0f9c8b0b110f43563b888ff3862612000c8b11c2f003c0ee34844, 0x361186fda32415d58808700f81dc4712195048552d45c6385f7057959da20e02409000086ec17c00086ed17000062ee15400062eb12000c8b11c2f0011c48128e31563c3c8d38f6264084700300c2f22, 0xfc008f0b0101e9138007003e361186fda33e322c2c1c3bcf2138ae0fde80fc00c8a338ec4e115ef13800084811ac007003e361186fda33e322c2c1c3e8ff2c8417a8ef3ca3b1a4000846b1a00001c3e, 0x6e9860fdbb61c8b09000074420fc0001c08070240f8d8461bf68c90575c0154b51718e705677200a17c480c43f599c6458240003e361186fda3070771a069700f8c2f001ac3f8d5091404e7a8ee2fe09, 0x138f03b86c8fc448090223a0311000084781b0005fac62a16d1080001d5d58808071c0638b52e03f0ac1161987af1b559dba6ec8b0fc0001c3e361186fda30201c24162574240aebc04db56381159cb8, 0xc49fb1069b1442110f234c793cc701c63e8f6024089781044000b0101e91c400588080703f04c2b029c01545c17c483486c3c5fd1c0000f8d8461bf68dc01545c17c483e01c11c3127c69c8b11c2f00, 0x24b0b3e841801e210c730001c7d04733c690001c70204408fc8f23d3c84700007090087003e361186fda33e30bc8b11bab1854300071625743f04dc13b42b59c552d40a689921705417c57122c011ec2, 0x248201d4e11ce0411d023f0cf1d1f71cc00c00920f8d8461bf68f0b3e8737c8311cc00c4700080927003e361186fda33e322c2c693e8ff1ce000c4fc7f0741d400afaf78aea03a0e38947400311c0020, 0x7003e361186fda33e311c2f00072023e4fc102041e8747d0cf8ea3f3bc7400311810871e83e361186fda3c8b005922bb530b350e10d23f8e5e033d091361d1d0007003e361186fda33e322c470bc001c, 0x398730001c7020140a001e8878e47e00322c2c8e214fa3fe011f4007003e361186fda33e322c470bc00731d0fa3fc411e0311347c37ce17e873001f2874821f00078062101e280c751e0000849b1d400, 0x3841200300070731b0d2c44f07003e361186fda33e322c2c742148e1e4461f8f97ce0333d028fc74001c00f8d8461bf68cf8c8b11c2f00070732148e1e4461f47e3e63c8e0cf079f380cdf38d027e226, 0x4d626a6e95f82b59cb5689922a03e00165b9c3e0003004824000070201c70300c2f11c883e361186fda33e024110325618e2d593166cf2d8665f82b04867b8c733486c1d0fa3fc411f4780c44d7e87c, 0x5207c0027fbc86619c7457a646fc6700073bc95e991181d000c0159afa2ba8073001c0bc8fe2610126a0519c005932cbdf2d19800a6e9f566bd164006599733444000d70f83e000070f92f0201c70158, 0x1f9aaad481208180600001c182112c06000adeb85348400018a618e6adc02d593308cb774180028c9a518208009f258460810022b1f6dd1f800afaf74c4731f400a6e98306b6a0e606c1189c26e098bc, 0xafaf71cd4a164811d1184ac7da3067001b0a6193a6c44306b69c26e2f4265205900018be839afaf78ac18002986ab134a481c51241d0390001901d930703d4543e638b611039a6e98ad8595906619c7c, 0x21c16058006aab305a8c9a51805800c454d4da954c01605800058890580097a80d0aef46f45224000593f99e89a125546c16002839811821c00c455919ab56a93b51e8c9a5182140049650c847c00298, 0xafaf71cd3bbc867003134a7144ec670001901c1c0f5150f98e060670600019d290586700311a62b556466c4f15c5f18c6a9b6a92ac6f1cc7b1f1f085204164ad46ac48405800c469ba612a6aabb2052b, 0x125715d0b71fd8c5488c0e95a02c0067dae36c3d000d729c375c03700129058160001901c080729ba62b664c3d4543e6383f110c1060671648a212b54b0ca18418002bebdd452280020a691645900067, 0x6a8080a9a5700182d5570681c6381319c853d90421cf13f9339103e00007071c02d58e04c422a00bb2ec7b2432001a959d7e0c979695535a9c87016d654372d40b649701c8f705d8a6b1724181b6783d, 0x255186ef184009567ad0b4546c61001434f949a16629a28a4705900264a1ea7aa93212400a62b54a713c5315c5f18c6816c771ec807c53536a56a14a2a211044002a4a953e1100001d29c4f14566b5, 0x2449c75c27000160e65d9feb5a6e98ad85e194599b6aaa347c175d0174005956809c7c00026169ce16400aec494cd36aa131165aa2044900059a612216400535244daa8a853148a954c128a885918459, 0x496504c2954e2bb49e6153aa656408700fe060b56381c3c65d9fc2a695570ba73068137156764823b02c2b12c568842a6e98ad895270277568d381183b4f812a6d3708f099d40a4005a16509c2d0a495, 0x55c2e9cc1c6381306823b02c2b12c571567689920c96d10958a6e98ad82d5b09527027a3428771d71a028001650a0280012ca6e98ad85e195cd0b40001c19ad4840f8396a8814a713c50741114605849, 0xf839204749fe5d3c4fe11146aec49496504c127a56614e14ea985d5b09509c29a34a5391183b4f80a04a9b4a03708f099d209c0006407ad4840f8396a8814a713c50741114605a7f0202a695c0060b5, 0x60b555c1a0718e04daac4d2956416c502720867404f30e4743c4fe908160000706529c4f1405959ad6736a808071c0060b5638130a9a555c1a08ec0b0ac4b15c559da2648325b4425629ba62b60b884, 0x28ea3e9048074002709c44a194009ba6f1285d003424784a000090704900009700440003908c3e000090a83900029bc82d000281cc290001609ef70a00005abe09c000c02405816000070202a695c0, 0xafaf71cef28ad5e1f677a312419e9922c8b00073bc81c702dd404f322d5e992d422c0007013700f13fa4222c0001d922140001da221000066c220800066c020400174651d07c4647c00291a4a934807c, 0x4cf76b01b705677211663017719a27002b2d592028551705f1205415ec0b0ac4b14426956c5f458549560380c6115a5443b030000840c030000840e038000649f230000c04405009060b555c1a0f298, 0x7574080fdc159dc84596207013689c00acb56480a1545c17c4815057b02c2b12c5109a56b4f705dac6300c0380b67ac70f6c92decb6457136c58611521fc0c000a80e16d0380001c08575620703f, 0x201c0fc13575c159da27002b2d592028551705f1205415ec0b0ac4b14427211603106075ac6f19a054f70404b02800628101c993040006055d069ad419c06118a368381c99064410040006b1ae36838, 0x56015135e33b63d3582b7d415000211ec2b000152205380df50741e358a6879ed0cc15000211b41d0024d8804f078d60d8a67cded28415001c03f80c04000bc9c0404412c9a52d4b0101ee0300001d62, 0xa6e9804c15a0e6021cedb51bf4aaa348c2b0323e3486c0e02b002be8aea01e1fa134e67d6202203800007071c02d58e04c3127c780746c8442b00007695c02d58e070fe3c41533c3127e3d7a8f205400, 0x70372d58e5600a598120ac15ce0044c68c9a5a36fc04002f27010115057afe83980876a9bf0ada30ac0001ef270101104b25922b2d5a555c1a07037715676885415ec0b0ac4b15920c98e5600a59812, 0xe000064d30ac00110090e473bc8ff0100c0000715057afc1c0ddc02d58e5600a59af22c8100108e1e44603203054040001d07a0e0540001dc02d58e0706c3c6030300c00007bc9c0404412c85415ebf, 0x6fdaa18da33f10d7844d938630000715057afc1c0ddc02d58e5600a599a5bc9ec838637993b3d8877b5aa3250d5161a16000982644ec53000440ec3d2c9f412c000846e0f400064a30ec001242b1e5f4, 0x8564e4343600007071c02d58e560551705f120d70296604866041a52c0febc83618cf30d80001dc0100b03f85415ebf070372d58e5600a599a5bc858348634edfe798360d80001ef25784098087865ee, 0x3e0ed3f010100b0695570681371567649a215057b02c2b12c510958029660d886141e53ce3f7b0f00d80001dc02c0fe070b5639581545cbc85f0404835c12028665995e14d186fdaa68cfc3e0361a06b, 0x945f120d70296604866bc8fe2c01057853461bf6a9a33f0ed3e0361b01e05420810681ae0a0d800bc8461e43d1b0150540001ef2700fe070b5638551702517c4835c121995e14d64461aa8aed46fda3, 0x781c1b01370164bc95e14d186fdaa68e2b080ed3e2d48fa344a9231aea311d010f4001240911039052bebdc73bc84b2d43c560201d43680df3410450cde60dc00064330cc0001c1c700b5639581545c, 0xafaf71cef212c542383615df30cc3300049024140e4442d43c560730d9e680c4515c00112bebdc7380a043f054000141103012439024182d43c5600a5995706a9ba62bebdc73bc86c0543d11c1010000, 0x1812b9a6604c43800030024441248b060b50f08c2b4683b4360d8000c04402449afaf71cef20600c0e0b50f0363f8f18f0360003011009afaf70600c1cef212c37100331510423a030d836000090e437, 0xbdc733c4fe22c7c3b4f8bc80c8f02b1e4548082015000064691500011009124306a88b060b50f1581f2bebdc73bc83814c7e1004b002f20203f7001c3f9013c4f33b4f88f040000d8a61aa952be8aea0, 0x1f03622c182d43c3b4f85600a59abebdc73bc8fe3c4541ae3413c1e434453fcb28f4f23d2128d8b3114001243911073bca3c3c82b1e63d7d8452d0577b44500019284570003011049024182d43c6aabe, 0xbc90f11a4d7944f0480001dc02d58e095a555c1a070551705f120d704a98a6c665600a598150f41e1b01dbc841404ff010549cc771ae34010001b2f24c42079c620d5ec7fcd3150000c0090e449111aa, 0x18467ae66c5240c0001411039024490c045a629b6a88bafaf78ac4bb512a6fc7c0d8182d43c3b4f85600a59957068131cef2105013fcb204004032a31ad238f81282c2b1e470010000c0140e40a59873, 0x58c1d0000c9669ba61aaafaf78ac7d04addac52a048006a87d04abebdc7319c1d961bf1d0400bc1e64c120001916c1e001274b889074009de8c49d2e22412001aaafaf71cef26c1251283814c021f87d, 0x3c00700b5705672141c0a82320482b12c50c835598136d0f705dac6cd8f4181b0359b569510e80f5580d0001903c0f001670d5666f5066f188034380000772035000190d4250002f079930780001c19, 0x20180fc0a615c00702a2d4137056659c850380b1785a1645219062094430e00d05dde281cb06c80750201d5df05c00278ac86c1b00026a6e98ad89e339cb280af88483725d52007a03e0705c000846f, 0x23dc9038000769ba62b61945d099aaafaf71cef254c1257853078080603f7001c2d41370567210850397e02c111785a2548f7240b00153074170882f044110000704411000266281da6e98adabebdc73, 0xad8267249472817141d38d4dd1adf406c000643405c00050440244955c1a0f0130b9033d640044000f8140c0440244917465060b50f01355c1a715672148420482b12c50c96d16a98a6c5e10ab609895, 0x295ad14b51d33a941d0003e0503011009124396aabebdc73bc8182d43ca629b5601257a2b14ed44a9bf1d0f83b40b046b13cd0155c2c1746504c1a715672148420482b12c50c96d1685ea2c4202966, 0x4d0010011d4625a0780046806a6a9807683016774ad2eac95ec9314c4f27c9a9dc941d00287a0c05a5d4b53d42ae9474f6af01400a1d4557af2014050011a01a9aa61274ea779f13607531aa6ac48c1d, 0x8746b7d03b05dcc0080001803004051f40100003004026c25e9de8c4b80100001009b09791a01b4700d1807a5b9da7b4b53e97e68a053700c000091a0181d4601e96c019da7b4991f97e634b54199a81, 0xc044024490e5aaafaf71cef2060b50f1580495e8ac53b529855c1a04dc559c842148120ac4b144225083a6d2a6fc743e0ed02c11ac5010b00e0298a0e05d194325b45a17a8b59ab60989e375cb280af]
private def c_0_1 : List Nat := [0x24390c044174182d5c555c1a0f01359c842148120ac4b1442200325600a59a9b194266aabebdc73bc8030ec17730ac1a9911da3243c05870a02d0060180001e180180001e2f01400064e600c000f814, 0x3c1f68fcfc00400064d2094000643108800110090c049060b50f158029661cef21ac688d50f05e270741e83421000192981e000193581d000140c044024182d5c559c852129b280d1824170003e12414, 0x715570683c04d672108520482b12c51081b201aaafaf71cef2a629b5601257a2b14ed44a9bf1d0f83b40b046b13cd010b12b19c0a0398a03438194325b45a032590048325002018217d0222304e0946c, 0x40e060b555c1a0f013715672108520482b12c5109580298a0e05d194325b45aa629b179aaafaf71cef20495e14dbf1d0f88aed44aa8bad826230bb72ca02bdf2004000f830050090e4491105d060b5, 0x40200c4d42a350040011009124390c2bebdc73bc8182d43c3cd0119d5802966008221363505c4643c057d00300c00024490e444afaf71cef22d43c3cd01138f08fc432cdeb008000f8490c04405009, 0x1a2350090a0882105c9e875cb2bc010003e0503011009124396aabebdc73bc8182d43ca629b5601257a2b14ed44a9bf1d0f83b40b046b13cd014ad5706813715672108520482b12c51080a0398a03566, 0x3e0c01411009124396aabebdc73bc8182d43c56012578536fc743b4f8a629b8aed44a81355c1a715672148420482b12c50c96d1080a59ab61945d0980b1785a0398a0e00d046b1404f306c800046b, 0x23e9ba60956aabebdc73bc812578536fc743b62bb512aa2c325b40a59ab60990f144051190a72817131d2278ce376290741e820030016507c05000490c0090517d715670d43c5600a6d0f76cd7515803, 0x48c2b1e63e1c00300014024490c0440e474060b555c1a0f0135629ba62f28d42b1e4f387ea31c02248e3e1c4050003e0503011009124182d40100c5d195570683c04dc559c842148120ac4b14425616c, 0x1d0ed3e22bb512a02966ad82600c4d00ab1228f5045d60807503deb19062798020001411039024490c1aaafaf71cef2060b50f1580495e14dbf1d0ed3e298a6e2bb512a55c1a04c03015012c810a8e0b, 0x6fd2a1d0f83b4015b09523c02230680ddd6046b119d010cc6c05447004000f83011009124390505d194182d5570683c04dc559c842148120ac4b1442560015b08fa6e98255aaafaf71cef20495e14dbf, 0x9a9ba62b62549c23dd600c001243004d58bc82b1e4f31c2a38f923008000f8300504412409060b555c1a0f013715672108520482b12c51095802966a6e98ad865174266aabebdc73bca2b0495e14ed4, 0x3e00155c1a715672148420482b12c50c813174651cc028f0f08fc432cc0384c010001901c08071c0060b5638130a9a555c1a08ec0b0ac4b15c559da2648325b4425629ba62b64b0035b05e164030012c, 0xb143222cf83b43612ed46fd2a11404004b03f0020ac793cc70a8e1148c0100049afaf71cef28fcf03d20f840c6008000f814024490e4440c00411698a6daa22ebebde2b12ed44a9bf1f036060b50f0ed, 0x1444024b5014000c0240600500001ce0010002d00c2814c04000010091800c000901622c0200024004010003e05009110490c07c6aabebdc73bca2ba629b060b52043c55dc52095804c1a59ec421085, 0x1010160a0270087e0040000c160a54a00800010010083001429100010000512558014000143c01400]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 1581345 494368 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 584 95 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 494368 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 391600) = true := by decide
private def ptags_1 : List Nat := [0x56471000524710005e27100c01b28b, 0x5a67100056671000526710005e4710, 0x5e2810005aa710005e8710005a8710, 0x526810005e48100056481000524810, 0x524910005e2910005e881000566810, 0x56691000526910005e491000564910, 0x5ab210005e9210005a9210005e8910, 0x524618005e2618005ab310005a9310, 0x526618005e4618005a461800564618, 0x5aa618005e8618005a8618005a6618, 0x5a48180056481800524818005e2818, 0x5a68180056681800526818005e4818, 0x5e2918005aa818005e8818005a8818, 0x5e4918005a49180056491800524918, 0x5e8918005a8918005a691800526918, 0x5ab218005e9218005a9218005aa918, 0x524520005e2520005ab318005a9318, 0x56652000526520005a452000564520, 0x5aa520005e8520005a8520005a6520, 0x5a47200056472000524720005e2720, 0x5a67200056672000526720005e4720, 0x5e2920005aa720005e8720005a8720, 0x5e4920005a49200056492000524920, 0x5e8920005a8920005a692000526920, 0x5ab220005e9220005a9220005aa920, 0x524628005e2628005ab320005a9320, 0x56662800526628005a462800564628, 0x5e2828005aa628005a8628005a6628, 0x5e4828005a48280056482800524828, 0x5a8828005a68280056682800526828, 0x5e9228005a9228005aa828005e8828, 0x5e2730005ab328005a9328005ab228, 0x5e4730005a47300056473000524730, 0x5a8730005a67300056673000526730, 0x5e9230005a9230005aa730005e8730, 0x5a9238005ab330005a9330005ab230, 0x5ab338005a9338005ab238005e9238, 0x5a9340005ab240005e9240005a9240, 0x5ab248005e9248005a9248005ab340, 0x910620108906201005ab348005a9348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620109146201, 0xa446201094462010b9462010b146201, 0xbd862010bd4620109c862010b446201, 0xb1882010a9882010a18820109188201, 0xa44a2010944a2010bd882010b988201, 0xbd8a2010bd4a2010bcca2010b44a201, 0xbd4c2010bccc2010b44c20109c4c201, 0x9c883010ad2220109ca22010bd8c201, 0xbd883010bd483010ad083010bcc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbcca30109c8a3010b9ca3010b1ca301, 0x9c8e3010bd8a3010bd4a3010ad0a301, 0x9ca23010bd8e3010ad0e3010bcce301, 0xa20c40109a0c4010920c4010ad22301, 0xbccc4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010bd4c4010ad0c401, 0xbd904010bd504010ad104010bcd0401, 0xaa4e5010a24e50109a4e5010924e501, 0xbcce50109c8e5010ba4e5010b24e501, 0x9c925010bd8e5010bd4e5010ad0e501, 0xbd925010bd525010ad125010bcd2501, 0x9a50601092506010ad2250109ca2501, 0xba506010b2506010aa506010a250601, 0xbd506010ad106010bcd060109c90601, 0xad126010bcd260109c926010bd90601, 0xad2260109ca26010bd926010bd52601, 0xa25070109a507010925070108a50701, 0xac507010ba507010b2507010aa50701, 0xbd507010ad107010bcd070109c90701, 0xad2270109ca27010a4527010bd90701, 0xbd928010bd528010bcd280109c92801, 0xad2290109ca29010ad2280109ca2801, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x44c00000334000001d4000001c4, 0x4ac000004940000047c00000464, 0x504000004f4000004dc000004c4, 0x56c000005640000055c00000554, 0x59c000005940000058c00000574, 0x5e4000005d4000005bc000005a4, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x8a40000088c000007bc000007ac, 0x904000008ec000008d4000008bc, 0x9a4000009940000092c00000924, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xa7400000a6c00000a6400000a54, 0xac400000abc00000ab400000a84, 0xccc00000bb400000aec00000adc, 0xcfc00000ce400000cdc00000cd4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7400000d5c, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xef400000eec00000e7c00000e74, 0xf3400000f1c00000f0400000efc, 0xf9400000f7c00000f6400000f4c, 0xfbc00000fb400000f9c]
private def c_1_0 : List Nat := [0xd2d3ea07d3dbea9800ced3b4a00a2add727d3dbeb4800ab68b46005f6874400d022d1d0bd0802188d47c2f4000ced273e00ced233c0092ced3f9d00671861d0d30b38000f071859c, 0xd3ea8e029d5aab5800bb8335600a66a1bfa933ea800ce770d3520040699bfa800612c745cfe974ceed38033a4dd30033a43d28033a58cf8028b4ca60028f9ccf67f46b9d252e994d, 0x1f105b1b300309561e1f2b766000db09561d568f880d9d90035f2693ca0cfb0d88035f2693ca654436f9c25776b9436eb74d80024a9fd78035ba3d7003599cd6802992fab58eef84, 0x9dcf28b63bbe128d3da84fa953fa25028741a14ec00a35491a94009dd16ad63c251a9f49a752a9b46006764fb6006764db5005335dacd2ec4cfb25aed001b261ab367b2006cc38ad, 0xa8d22a549a9d2ea94da753ea07b3ebea7800d7b39dc34b9deb0b72bce1f1189c562f18164db064815602ecdf3d004f25f450f99d9d3c002a55a1f672c0ce1b5c1f0fcf99e003472f, 0xd7d92e565b35cee967b65d6d176b4daed53f006bc9a805ab7c360507b0e1c160acf9707b3f3e67c0084ebe4d27d84a5ef2a3e9be572c64c2a5a5b974f801a39e2a75eadaacf76147, 0xa000345af661f5733cb25cacd73ba59ed975b45dad36bb5500012693ca6544d404adbe29383418ac7244f001a351aa677af56cf27d64b94fecb73ba5b6ea05bb2c03e3414c027600, 0x3ba007c5c4a4e12a95d04003e20b5193a2b6cff5e4d402d5be1b07b0e1c160ac26808603c1dc0a6a0a344cda5911cb25275d0000b48517a8200d14fd0109a03b050695a429b45b, 0x3ed0001401f105a8c9d15b67faf9349e82b560d084c7b3ebea524395339dcf2958f128297ec646341002f086b9a1002db3fd7c9a4e1ba085b190e07b7cb17ac2e2ef387c56231341, 0x5d9be7c009debe4d279413500df5aec01e1b02b0e810e50a9c2c1584bde7cf81bb2488696d03c01af26a016a1b61b7c1e05870542d099f1bd693e006887cc9a05043ece339f172fa, 0xa68016adf14833654b00194c4e4a48035dac0fd129000a66d76d29950d20029bccaef77da1d10019dbe50c014c07cfa8200d1d927f65b6a440b1c024f83e67554f801a3d830580bc, 0xbf57e9f60c06070583b0889c61f33a019ce300676ff4f00534803e6ced76d2e6d089699ca2d5ac72996caa594e0028f3945ab58f094dd367f4aeea680146c81fd2c3f2f5607434c2, 0x2d23d1d086e05137a46142763510faaa9c00090402e198f5440121a4d347c406cd38c6e3ce68d682280bed1e8e2cc20b4c77107e9200a69007cd9b1516ad63c256ef15cbdd76875e, 0xdb556539495656596596e5ef398cd16a109b84a00ceee86001412ebc8033b96b28033b93aa800482080d50003e2031aa60032199c95200673474990d369cb41f10044a16cb1a02fb, 0x5904af800aa5269d52a9e6c4021865e8019ca4d3aa55356cef49b154e8f36c61fb498ece3e9ff4d6f684fedd5428a4618da8e20aa8008648564e1a928c3a1a614be8b63c263f6b92, 0xb4daad76cb713ca2c78d000207180ec000190bbd60cfc4d3e22477cb000b6f474978a2e5c98019caa01689008c4246dd2071ba71470810b49444cbf80124948ddf401630100800dc, 0x75c40ddb0b234d4ad22059800b10e841b7017e2582f643e9c578eb0302a2d640025748a5b78aa344015a8d52646e978deffb2001b3250faa99c800546a3963b25cae966bad9eed68, 0x1f5be351a0059c3ea26728800a052a02c6c25587d54d222a898e6328c6c0f1c0522564a2004bd57670033954020db083ba2b26c1a4a52059000ce5500836c20ee89011cbea311d96, 0x62b40931a0033964dc865f0148f013ae0a7801001541b67009855175848201dd1202397d3f1ecf0a5895fd63935a28ecd1a01001541b6700985510ee8b48b1b223e109c1ebed4471, 0x7f8900d1587a442fa99209000a1473fc48858ac3d2217d4c92c800659e220e64d9e9ee2400672934ea954d5b3bd26c553a3cd8fd60cebd2c602fba50d6de021246b4c519fdb80400, 0x616c6a80250890430c59a2d18c17145415a665dc8d07eb9d933f090100030367a59000ee676a4323891c9031150052404a1aa6729d52a9ab677a4d8b09539b58c05f65b1b592188f, 0xcd56eb95daf57ec162b0ed76d29954b25b2ea4d36a45b120858c3f100d58eb226e944800ce9349a0055338148026c41be1226802188b4638a159f12002939bce53aa55356aa677a4, 0xac21c6006ce9ac73fce4f984b128c6edc06b7b588a07540900121a480a5f45b1e104953a938f4ba6d4808019b016125f21b1d5a8b8fc95572995b2e5f3178bdd0efd4fc06070583, 0x74bede8030685e20b3001b8f750a31f9f2147e834f0b08638e10b34e16a24da4188992b0002351f0b8099c20ba860001a1a582b64b2693ca03eb521ae8212114c091ec071ac00014, 0x53001f6b306ae9b84b2580028da7eb68000d6d2351ebf80841b4006038db4003dac1d203a8518fcf90d19d54ba0facd5a2257b3d600020909b2d692c9a4e04942a15e1f37b015e00, 0x994ce68807708c70cf20909b22300068f750a32f83ead3f3d166174608dfacf3c0e9fe23001f8f61a3768160b56d3a5e80325a3580a60b862104b001eea1463f3e54cba5790d5b25, 0x3fbe886aa3698196d10190992d46c1a80d0b5f87c060021aa84c416c49a4f280fafd4cfd0bc1db8603000064108129800230d92c001a3d9faa0f9a312d7cc133aa9741f4fcc262ad, 0x90662060001007cd95080859536f00dd02d4b291b9ab0da3b39a4613f36217d4c40144b0008b42401f67c48ee89e94e9455bbe738b92580c0600ce80c06003f80c7c406880c001b, 0x8fa10e4e9120012d7c881a0d6177a298019d5229001a35e19c86b552002a64b3336cc8401f3654202163945a9652315b9ab0d89739a458bff628c308eb530f3002a12d643218000a, 0xfa7e6131994ce6880773c808c9748e14c007c99d54ba0fa7e6131994ce6880773c00ccb758f14c001654c7ca101bfc6e61cf901b3a97be989963cf6728fa39f29048c20532d4d05, 0xd3054c7d7d2bcceaa5d87d600497a7c08000d07e5f3098ab665339a2026af29b0121c0d0748a6f389cce87c406c81000140abd96000ab2f95e000d3044750a32f94c7f7d19d54bb, 0xbe1809a8e8385c0600013385a1f8145a330543890003e508b01b8c6e0dc28248805001127fa204800cee284600cee2008001f286a60225999b686018934b45ce2e7481b0200c0023, 0x43000079c51e8d5a026d99829027387c56c7258005a9663b985614000087c40a98b142d9daed80784c2e433986c3e474604c488f1614d230b6329954b25a24976990064742da96de, 0x2009c002d4b3711ce615b19a4203eac6de51b72380064262c5ee8b30bfd1c0001e715b3bd26c552a3d1808968616a5828dc321311cb1693fc422b30bf896000137dca1f3331dce2b, 0x4608182a1138662085408aa3624004b25a2a003de146113800079c56cef49b154a8f46021212f4d729fdcf3e8e804823c9d4f09def1f1513056c61200220fd44b383e2797aadb2ad, 0xd82984d50309c00e0628944800cecf028000100c492fa2d5ac777dad376d29950aa5c64d3a1828030000c059c56e8d46a99ded749b6d8ca654244aa5db8e691190cc4c972c5b68b, 0x25ae362ce02a454aa040bacb2e22ea38960047a360c8e001149ef140803641b61295401d2769362d00c92c001da53ad96170c8edf0465a1b44c6a833f0b2106e06401abbe09942cb, 0x68020da6a83c193608006addaf84398106c30e0218408006af64b9d8aa5daf83030d4e3e2089902eb47975360f7e419841141a36070e4b20c011cbea3c00912935102005ab7f57b2, 0x372219a27002d5bfabd902082a76586c14c26707763a404001beb513820803e63b4596482932810005ab7c4e4b6a14996eb1d820100064b5357b2046c4e8b88706cb2a004000bace, 0x5ab7f57b2d7b0896ce69244144861a84e81e29060bba477a0c030858a2c020034ac48ac720109a8d0039b22211394050600683a8842503b81ac523a000f9b15b92c00df5ab20cb7c, 0x1209410fc00976200f002d5bfab138041e1c2911d9401005f142260e003641b0512d9c0f002d5bfabd910484010da84a44707b38f9b17c804001b6187364059f3bc1e7b5c83c00c7, 0x48b2e38204140c9c002aa3c9600a6ad0802c112c4c6e816b498e45b7db89e4e138b4003e203584e00cedd44a00daeda51299500c052b154b8c463a690058de740b52c70673490014, 0xbb0b4cadb2597c9c5648a1a369642bf404000100c1f63daeda513fce6c6e573d4cfae825bb0b4965f312c620eb4b1c50d6fcfdba008427000966258bb6244a4a938960039a5edf6e, 0x3fc1632f24524a082d6a0bd50d10882c82c29d8b400381fc39a22b16801b041213641e009da95414a01802980297e715a3e203640400daed806029403ec7729fe736373ba6a44b3e, 0x33ad43600beb7e019fc26430aa95e0c085b282e470e8a02413127611aa316116105b184e0029d9609548c0850568a28ed04048005c3c20c41520905b0c960067459bf00cfe10ee7e, 0xc2a52fa928b3c05a096a0e31d0e05aa57840166ca0b91c3a280904c49d846a8c583b1a090002d861d0d30816006fc033f84258249c0b6187436c204800341bd1af0f950a36bd7342, 0x5e27024ed5921c8eb47218896007543cea1b005336385c861b23a6a5b498e450d001a44563b18c60b00530040307ec74741d4b3b201fc8cf452f38b02526d6048019cdf8067f0990, 0x7ac382605d96a40a000c06c0e1e3f1d496a97e478d6568e9c5d227528341d50594628c4702ebdcb42068015215272807c366b158009c2e3b5ca872a2d09c003abf0d67e0da58f31d, 0x52bfc6c2737331466f25131c20500034301b03879522702a95407c222f1ea0e4e3b426fc2721c24ff508c40a000826164a17f898260038c75f610342c81c000c0782b237a1f0e2bc, 0x814581a7854bb462946b460660d00449fe870680298020183f63a304b094aa05102e89900d645dc29a5c58c65c50b1a46062285d96a8884900a090006036070f0340a7b3c3d02a9c, 0x552034cdf2685df97c3591c00a1539103400a6024040307ec7461fa26172186c3e440829a5e2601a611c5b160e504f718a40b0380100319714323c63080c17920347a0e003ae2010, 0x68075349d1db2c88a1a8b71186b8307400d32134154eb88110ea7125ac83a4e629603a007c0f5ef08349b2024e00075b81038d449c1d000f610285a16cbd1d27001186b8092c00ce, 0x1313800df8067c8e000fd11bf85d36181c00a6008060fd8e8c1242072a99cd0a0b094aa00d02996443d91d1f72b987496df8067c1200095f2206835e589600ce8743a005534dda42, 0x6100c124107ec7460ed45cae64751158b06e550296458000090263729b8014c0100c1fb1d1a8ae57304905a0a56123c3a7b233ad683b369aa250139960004e232243a8f2b00146b4, 0x2c0094ac201824820fd8e8f6bb694ca922d4031b8deb23194a974495c34a40031948a4002918968a3121480093272148cfc6dbb4bc6f0000c1fa30fa25557c4098d8a6e0053004a5, 0x6e1384c46323fddaf8730cd1e3c0a3482800188c9feaa135f06200208081e63223ac76592ea58e46f6a249db1239964009637a51db12399c80117789c8de0090c74525d62974014c, 0x43941680d0053012020183f63a3610c752ce776403e3cc8c90534b8b172469e0c30c0c0d0680298025280c124107ec4b0522c850771075a5864aa685f0d06b808c4014c20e8c6310, 0xa600b460307826c777c269f547014ead540200530040307e8f62092083540c4a0ea59d900fe467a2979c5a04872a2d01200a6024040307ec7460da0d0352cec807f233d14bce2d02, 0x5aead86c20f284383e5a2948c6676b898e3d7620c1a009299c87b16fddc180c002d4ca642a5f18ee2048240049361addacd1d8f5ec09006b482c55aad09c08be1101000d68080400, 0x704c411f2b94a1ed22d08ca47983038006b8a43e3f80294694ac2079841c002c90a93d324512b56fb8356296130c3c07d1e90180d54a8e946674b258e5b1b449d9113d03400df, 0x6a244283b2f441d61b0480299ae5aed76d29954ac524162a95400832df08cd02a025da3b2d9789b06061a1d609002c90a935083438c3a2d5b09a933e9418b5060003956d1af43c1c, 0x2a8161a21029a0cb47910960c005335bacd750540a5616d76d29954ad00295a824161a211809a0a6805d9707221aef809006b299aed6ed76d29954ac5280a0a814a4162820ca09, 0x14054007d0adbc2a0088855841ed22714b673eec5f0ed4da4e2eeb02854019dac0c4019dac8700118670a4360061ecd581a0002832140000b5865be1d4d6e608a6586ff3017a0e0d, 0xc24c2ae9870a1dacd1eb3064a022b74d28e832d10a6259054003eb829ee271589a0d30319002227d39b32243d51d28c2a058b744228003083d114e3b42acc1b295414a2d119bab4, 0x221ddd7121d82001ac0103082c5682a81065325f04c0d0a30c22e60a84c0e3b6a3ad22080006b3d1c8a51f621b48c6c2a150006a299ea3d683831abcfe396db70542a0061b083d11, 0xd680b59a9a0b094aa00467f4c5131dca377412dd852aa065f09c46323e0765b87259cd10088198608006b299aed680b5341502958409b95d04b7614aa8184168021446e2b23ef81d, 0x852713c617a374ec0b006b759ae20349543ea082ede01138334c519fdb80200d6eb35d41639909eb4b74fd00242414dde0c006b35dada0a44156e50a9e7e6331201682400804014c, 0x530d42112abf9baed3083001ad112d07c0b13a4414e950a9c6e55253b41600d680ade225a10016c733130aec5768dc746174bd104767f02c01add66b804b4a0e7f4d3fb72090909, 0x5384440fe818d92d0e0680004cb75882f85f7fa6133030680359ad041007da9a0b0954d200ac444b4059f4d20c13b2cd17c0297df0edcf95d8e080000b5910840400ac3028035802, 0x30049eb100b848014cd6eb35c025550585b5db4a65491055b9873f95e98551a97188c8a163850280017045ccdd310856214006b7580254a8c06aa61528fa7b58b48d42106a4414c3, 0x1a8d534106dbc28aa0dac4417c32929d6352f8733fa68523d1b124c266061c0000a34e01cbd0ee6d7f870000231190351a173998e2f0d8035bacd75074c519fdb83400659f894a1, 0x612a88ca5b78503612040035baca66bb6bb694ca81185c3643222a14b3a8379d30240209006b759aed4d0585485502006a354836de140906c38b1402127f6e0400359ad016a69008, 0x68001a09db0340009da83401acd6ed364ad5503c7e406c82401b40402001add602364ad5503c7e406c82001ad04a8d5208040035baca66bb6bb694ca81185c3643222a14b3a8379, 0x52048000da66b813ac010229190c8e170d92aae532b65cbe670e04c488f162a0fb7e000e1f0e25d8cc6e68c6c2c766ea6a1080b09edc8cc144e88078001b4cd74a81a0006eba9929, 0xc488f162a0fb7e000e31971438c91b0820176e492209e033c05a140200152ed4822168ff2a8c132d4734b8c814006b811b404eb35b4ca46432385c361c098911e2c3f00076327a16, 0x700368ce5502902b2070035c080483759ad0107e91006fe172186c88a81e12615e54a632e012463c92278301361b72204e031182806006b81a09d602369ad015232191c2e1b0e04, 0x616a1551c0781cf6c30c83c01aed6eb013b401021a0cea0ea2e57323a894ac50703c8c777403801add76b01208da33b5172b991e82c2478741e00da6bb58090433b5172b991d120e, 0xa81623e200891884692d2360b349f4182747b2c0eed02b0cbf516e00401add602013aeda0199da8b95cc8f41550054aa2213401c5131b501e0a44ac80200046bb5a09d66d19d41, 0x4eb80dac06008073fb75bcf71b8e32dd6071ab0e1c1015c0c1c0002eb1840c000075aa30580003ad548180001d680c060000eb67605006b811b4d682758065533a83a8615cae647, 0x82690020001403ad0182768060582004ce03ac69462325bc361a63469ce2f008035c09040140db40180819ac676a2e57323cfd548c425ba376f3eb48420e0530c22070a81c0005, 0xc010103454010000813860100005acc2808000102de4020001804080100004063f018000c09c88180002d66400c00]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 391600 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 358 55 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 391600 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 391600) = true := by decide
private def ptags_2 : List Nat := [0x526710005e471000564710005e2710, 0x564810005e2810005e871000566710, 0x5e88100056681000526810005e4810, 0x526910005e491000564910005e2910, 0x5e9210005a9210005e891000566910, 0x5e2618005ab310005a9310005ab210, 0x5e4618005a46180056461800524618, 0x5aa618005a8618005a661800566618, 0x5a48180056481800524818005e2818, 0x5aa818005a8818005a681800566818, 0x5a49180056491800524918005e2918, 0x5a69180056691800526918005e4918, 0x5a9218005aa918005e8918005a8918, 0x5ab318005a9318005ab218005e9218, 0x5a45200056452000524520005e2520, 0x5aa520005a85200056652000526520, 0x5e4720005a472000564720005e2720, 0x5e8720005a67200056672000526720, 0x5a49200056492000524920005e2920, 0x5a8920005a692000526920005e4920, 0x5ab220005e9220005a9220005aa920, 0x524628005e2628005ab320005a9320, 0x526628005e4628005a462800564628, 0x5e2828005aa628005a8628005a6628, 0x526828005a48280056482800524828, 0x5aa828005a8828005a682800566828, 0x5a9328005ab228005e9228005a9228, 0x5a473000564730005e2730005ab328, 0x5a67300056673000526730005e4730, 0x5a9230005aa730005e8730005a8730, 0x5ab330005a9330005ab230005e9230, 0x5a9338005ab238005e9238005a9238, 0x5a9340005e9240005a9240005ab338, 0x5ab248005e9248005a9248005ab340, 0x910620108906201005ab348005a9348, 0xb9062010b1062010a9062010a106201, 0xb1462010a1462010994620109146201, 0xb4462010a446201094462010b946201, 0xa18820109988201091882010bd86201, 0x944a2010b9882010b1882010a988201, 0xbd4a2010bcca2010b44a2010a44a201, 0xb44c2010a44c2010944c2010bd8a201, 0xad2220109ca22010bd8c2010bd4c201, 0xbd483010ad083010bcc830109c88301, 0xa9ca3010a1ca301091ca3010bd88301, 0xad0a3010bcca30109c8a3010b9ca301, 0xad0e3010bcce30109c8e3010bd4a301, 0x9a0c4010920c4010ad2230109ca2301, 0x9c8c4010ba0c4010aa0c4010a20c401, 0x9c904010bd4c4010ad0c4010bccc401, 0xbd904010bd504010ad104010bcd0401, 0xaa4e5010a24e5010924e50108a4e501, 0xbcce50109c8e5010ba4e5010b24e501, 0x9c925010bd8e5010bd4e5010ad0e501, 0xbd925010bd525010ad125010bcd2501, 0x9a50601092506010ad2250109ca2501, 0xba506010b2506010aa506010a250601, 0xbd506010ad106010bcd060109c90601, 0xad126010bcd260109c926010bd90601, 0x92507010ad226010bd926010bd52601, 0xb2507010aa507010a25070109a50701, 0xbd507010ad107010bcd07010ba50701, 0xad2270109ca27010ad127010bd90701, 0xbd528010bcd280109c9280109452801, 0xc0000000409ca29010bd92801, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x994000007740000056c00000564, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a6400000a54, 0xbb400000aec00000adc00000ac4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e7400000e6400000e5c, 0xefc00000ef400000e9400000e84]
private def c_2_0 : List Nat := [0x9c120b065105428a053168260006a8950a7509782a00008355098098514e970f84c000d4c2a12ca60d84c000d5604c2cab068002a175583401038da2c0e00904c26c0103835ea01, 0x3b9186495300030575aa8400b24880d400003cbe6309974ca592d4b800020d4c05922170a22c000d4c25d7a370b80068365f058000d51374d8150a80238de511b42a00038041aa8, 0x692d41e2910bf59a0003c120a13009820f2f98c225d3284cb658600001d16010a84d40a148c120b078425d4ce49ba9c1f399f4ea7b3b9e2a0000700cdc26cd8d4e233168c45d4e00, 0x384d86e424a9d9a35a023424046a3d814827935cfa35001b0ccb37c9f50400023c9040a74be5cc74020000e6e20b0d9a0003bd4922961ad4aea80022c021550245506066a800009, 0x37349bb2a7e80007296e8000e8b00854272153c8a512393c924d25690000ea0008551613824160f084ba85eaa861cdd4e399cc296b3a858b6770c674f0a73d9f4fd5635a0d086a00, 0x349b256b76cca8fcfc212c196361788d1edb6f9a099018080128dc1b0b160df2a0919909001f9f87f212c1963611a3d28df43931e4cf7a19e0600038042a8b09c120b078425d4271, 0x84801666c81831e41208366060046a4c7f030026812bf808000ea0958042a8b09c120b078425c1a3566a9da4a66e95c30fd4d4a8887e81bf2024259b3d60cb1508dbe350026a12b5, 0x5e38cdf178c000a08d57848a2ed8b8000e8b008546a6009c120b078425c42b5504ac1afd37405a4dd55ca8887e7e1fc84b01b2c5285281c2444df260a9e8cf33c5800f2650a846df, 0x641bcfed11614460e26c1963000038041a940da786c34958551613824160f084b8e56a4153b4892a66eca9b8ab3f0b230fc37bb62e8a79361fc648c800020d4f20cfcf281a506c24, 0x20c299cd78590e19180001c020d4a06d3c360aa2c270482c1e10978cb0d60602a1596b0c57462150b8c0000e0106a50369e2b1511615300d25613824160f084bb49bb2a559fa30fc, 0x1c90614b56bc2c5b0c6710dfa00038041a94500d868154584e090583c212e6010ae56b188cc6000b34981a3200038041a940aa2c270482c1e10979586d3cfd8c0854ce461a9c5a39, 0x1d16010a8d4c013824160f084b8856ace3f458884180a9df8fd37924fe6c76addb02f452e5e8ee3419cf0e78c0000e0106a51412b0aa2c270482c1e10970dbf53d185339186a7, 0x3bf4028b0a8d4c013824160f084b8856a03559fa2ca006b1e349e81900322e5cbb05e2f0001e2cc77e80516151a980270482c1e109710ad406ab3f280367858c0c802e5cbb05f1a, 0x9c120b078425c42b5671f85edf41bca300355c581a6c5bb605c1081a351e9e270798b1a0001e30ce458042a13824160f084b8d4426050035fa6c5bb605e6f0d1e968b04f1005e00, 0x171fdb05d7a3b8cc1278ab00a2e00305380c8d000a8525831c34df84a0e300003a2c02151a980270482c1e109710ad59c7e50036302f80c6928341b2c17842178000e8b008546a60, 0x458546a6009c120b078425c42b5671f85eb31a23e2d18808b960c70d0b80007458042a353004e090583c212e215ab38fc2f6783540b31a23e2d188086634504a00d5656203155cd5, 0x33b3c800059b3c542f0001e2c8b008546a6009c120b078425c42b5500359c033f2ac5eb3678d11e9417110830153bf0324937c69da50771002011560b800d8759748000038041aa0, 0x1f8000efd458042a13824160f084b8d442a00c8d054e1588307e9c1f8000ea0958042a8b09c120b078425da435300856add951f9f87f55c581a425831c6c6f58a50a44c81c25e82a, 0x8425da435300856add951f9f87f53c585e3f2491202fd37bb456885cbd1dc68339e1ce2f0001d408b008546a6009c120b078425c42b595b49bb2a3f0bd560d20405fa3f81a3d3c1b, 0x82c1e109710ad540341b12d724b0017dd85e25a4c0c4b001783eb325801b8ee2012d6240002c5b6b1003b5b85f5880160c71597db6400012c56b01f8000ea0958042a8b09c120b07, 0x2f3b0f67562be88c3e3fb4c7c003e1dd8abc1f1f500d32f0000ea0008551613824160f084b8b85f0a85c306a6010ad483160692d1e542931e345f2f368960003a2c02151a9802704, 0x1f279c654292c18e360d25096da3619d6eca0e89446e50e800da685bb283a83423949600038b9408b008546a6009c120b078425c43165a8bc830a85c3080870692d28d11a0d972b0, 0x820bc000d4c0585c0006a88d6696f08c000700834261545c120b078425d402e17c2a170c0e8b0988f0e8000ea0458042a13824160f084b8d4422e302d45e418542e183f8b0348087, 0x1e0a3f0001c021d1183426350b0d06c2c824160f084b8f93c1b88b7e1e24868fc76b8352e430215329e150b120007caf29ac198211f800a852578f8001d008351e941e0d40007, 0x780ac009500834d2940d8d06c9e5c964d8553bb85ce5031371e08736000c2f0640b108e33b80138c1579841456641b000010e88c27014d2a1ba670001e505e0001e464b0042a1640, 0x4388452e4148022b1f0c21c009f48070ee00338043a2309a9950226e8a800792da3038955a804e20d559b232344a168d68f5c8ac5477783044422000a9e06371940ee006d3845622, 0x1cc702a0d2da65541b0e0000e77148701aaa0d9e0f48f4a261de5a820560a8b83a9a11374bce2150b8614ca8c60e0000f0482c1a0e878425452214ba2c00072b8e53e87004da6115, 0x90a9e444b924964d272f19c369e1518042b55cc65ba592c08a2eec0e145601c0001c38010688c72b58c904b06953a50921b1b3b93cb9161662eed70a28c2d97f1903800039dc3895, 0x1c9224000043a230684c490c0e23d2898359a45e3f83c212e4090a9e444b924964d272f19c546010ad573190cc68a0cf159f8380012430021d1183426161a0d85e3f83c212e40, 0x5586468368c960d26c689f8febc0c802181300874462f1fc1e10972029e432225c924b2693978ce2a300856add110701a8f4a1acd25a5cc65c6ee0d064c6248d15590ae12a11ce19, 0x538694ca82b86232b91d0ed5e19000043a231704c5e3f83c212e191a8d8686010ad573191d8e95e1a0043038010e88c262f1fc1e1097204854f2225c924b2693978ce2a300856add, 0x34b71be61609d9e48975364b822003193a7602bf038000087446132bae4768e58110a6fb0d015f81b00018ec9c0d000021d11834262e178647e35838d06d081f25d3c1b88c3e1a40, 0x3d9198c2a004801a694a2d4fcfc3f909a2b0658a070cc5bab8984f6fba8c25c6089400694a2d5b822262204b006dbec764458330502200131109e8036cc43b0e1f040e54702c4a00, 0x38910fe2568c659e311100026cd53a9834fc0e8ecd63500815021c56344b2228cb3c62220001e401455bf14e6a34834444909095e4fb308a844006f835020568ab0980a4f395927c, 0xe00240c13b3f1e405092b0580023109f62b000d43a01068e8a4538ca79981f100a04ee71500026cd53a9836350e8ec445229b319628110003a6b0088c26cd53a98ae350d3f044fb, 0x2a0466ac68bd0d26667bfc201b0004d9aa75306c541a7e0886a38008744657570ad9628660f038fb389fc4ad18cb3c621c00069f8010e88c265702a0438ac689cc664f6db80580a, 0x721254ecd09011e4f63e9d574e9130a800079e09400079d08800071c87000010e88c262f1fc1e10971ab3642a79129896570c4924b2693979baab0d8e16e2215069f81c22091f6db, 0x55810147f6bbe478634f37cb40400074020d6b3e0d6626bb7c86704f02800010e88d861c7802808d67c18808007a8040aac0901008000cbd97430130dde88d05304540a0001c26c3, 0x1fc1e109702084c0b5220d484b01c2b96e7f3f034406f4f0f0a4d18d1309edf7520cb8f28c8c41400008744613178fe0f084b8d41a1b50bd550c326cdd4f020e14e72229d8967b3e, 0x7a04512cf763c8d23a15030140003c823d1d9a84e680d4a29e42ac0da3645331b87e47314f49043255aade4c5c93ca1baab02bec887f573449e4c750a800160b86c00010e88c262f, 0xe8044660098bc7f078425c42b53f028223506b45b8434f07d1a0c093c85400359a5aa11000043a2302180262f1fc1e109710ad406ab221f86a423fac014c74eb08dc710282c50f1, 0x150e8a4d54f0ed60c7100280013008744604300bc7f078425c42b53f029f86e220d41a2a158b13c54262c18e3379b40b2626f8a8011a0f9ed1aeb06049e42c0022912fa15800091a, 0x1c2e95c476893066f079b40c42b004683a110f8b11a2b06371e412158006a1d0083474526aa7876b06388072000390454000087446043004c5e3f83c212e215a8d41a7e22029f86e, 0xe88c0860098bc7f078425c42b51581814350c836348d1b87d749e400f0a8d1263c106ca312e5a0331600014010e88c0860098bc7f078425c42b51a8641afc088a8dc3915a78a8b0, 0x5d0f00a8155b44124c78018000a0087446043004c5e3f83c212e215a8d4323a29c646eba571145800050043a2302180262f1fc1e109710ad46a19158b074538c8dd74ae228ac0001, 0x10ad4591946960d2140634556f2080490cea6c97018000302808350e8041a1f4f0f1a24c18bc1e48316000560a0087446043004c5e3f83c212e215a8d4320d032b0591a4687c6e9e, 0x83c212e04300856a0a15818183a8cb3c6e4a18ae9e08168bd0c604000ac14010e88c262f1fc1e109702084c0350c83102ba1b8e172af1d83000048d018021d11980262f1fc1e1097, 0xe88c3204460502e13178fe0f084b86042e4530180c0003a9c03439ba301e149f4f42f449ccf2753b030000235020183614020022a06030012c0d0b2600c001a864021d1184c5e3f, 0x1965f6cd37025e00f073b4140003064088c5dae8060c000043a230c81118140b84c5e3f83c212f1180c421c4053bed5003050000c010c81118140b874461350ad438606181c0001, 0x7b839e08366be02c00350f5b8b71904800010c8111814560759eec79038c2f08a04000451ba040a921eb3c624e68bd0ba6670030000600864088c0a2b03a13050306e38499a96ab9, 0x580c054d9538902000008744619022302817098bc7f078425d580d1bab48a554f07c18fc089021d1088c48f513080c49cd13a1c1c0126a858ca0b4903000fc00864088c0a2b026e2, 0x4d878e6724f140a2ec09000320446074280c499a80cb5019a402ac068415a385e2040ad14d878e69e283c8c2bf7816110ec080003a1902230280c499a80cb5348f56e385e2048cd1, 0x22ab470b034a01a20300ab01a164f079809b1302d98e204839e01200004320446051581d28145e6ec041617e16000743204460501893350196a10241155a38581a500d100ab01a05, 0x50191a37568041a9c0fa78acac0e9617e0830b28180003064088c0a074020d0624cd4690811500ad688e172122cafd88610f1c9c29e2801800120e864088c0a031266a032d42048, 0x501938010bab03a23041e4186004bc01e0e6dbb4b2060004d9aa653830000c0c8111814050191a37568041a9c0fa78ac475604e02bf668214eca5309c34f4678c410000c8111814, 0x6a606e385f00c0001098343a230c81118145605c0e0303250d6086698012f007839b60100064088c03b74021d118502e13178fe0f084bc854f222f12e4f249349410000c8111814, 0x30051610000240e030c03c000c040054a0d000281a0c00024520a000200295048000e0600a1c10000201a0c07004700c0600054460600010063f02000062f020022a03018005cbd, 0x2b51ec66058002c0d0803cbe687405c000d040042a160803df0d63697cd0a36a2a5f20b3a39816000603c02aa0b0002807083342a000980e7014000481537098001e10530480003, 0x241c0800098500739098002c0f080543c3873099f2190d06036003f9f5781a00034d6695c064000b0c02c00090bac99c2d0c0001e107205c00010502c10100a834fef90ba9004ab, 0x2eaa5d0a3029a168050003c201506858100142a09d0f851b50be055201c00030504a7a030000c0c25018000e030a4ec06000981844070001006060525c0c00020180f08020000e06, 0x7c8dc68185d1ad02d6010002a1007858100d0d804d6196b0d840e8143e4fe815d004001607804060d0d8600a36102456ca99f008da0e68004000d008201e100b05434f903b99ec7c, 0x8700800010143006000a0100c40010001601068f00200008311e010000404010003410150805812171a0dc641f7089df2023f9f5ac1136ad804000485c2c100685410010f8c9c227, 0x200810071000800080b88810000b06858b404000040602]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 391600 autsM_0 autsA_2 autsB_2 specs_2 [] 9 9 511 63 240 49 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 391600 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_2 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 519968) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a4710005e2710005a2710, 0x568710005e67100056671000526710, 0x5a2810005aa710005e8710005a8710, 0x526810005e4810005a4810005e2810, 0x5aa810005e8810005a881000568810, 0x526910005e4910005a4910005a2910, 0x5e8910005a89100056891000566910, 0x5ab410005e931000569310005aa910, 0x5e4618005a4618005e2618005a2618, 0x5e8618005a86180056861800566618, 0x5a4818005e2818005a2818005aa618, 0x5688180056681800526818005e4818, 0x5a2918005aa818005e8818005a8818, 0x526918005e4918005a4918005e2918, 0x5e8918005a8918005e691800566918, 0x5ab418005e931800569318005aa918, 0x5e4520005a4520005e2520005a2520, 0x568520005e65200056652000526520, 0x5a2720005aa520005e8520005a8520, 0x526720005e4720005a4720005e2720, 0x5aa720005a87200056872000566720, 0x5e4920005a4920005e2920005a2920, 0x568920005e69200056692000526920, 0x569320005aa920005e8920005a8920, 0x5e2628005a2628005ab420005e9320, 0x56662800526628005e4628005a4628, 0x5a2828005aa628005a862800568628, 0x526828005e4828005a4828005e2828, 0x5e8828005a8828005e682800566828, 0x5ab428005e932800569328005aa828, 0x5e4730005a4730005e2730005a2730, 0x5a8730005687300056673000526730, 0x5e933000569330005aa730005e8730, 0x5ab438005e933800569338005ab430, 0x569348005ab440005e934000569340, 0xa10620108906201005ab448005e9348, 0x89462010b9062010b1062010a906201, 0x9c462010b9462010b1462010a946201, 0xbd462010b4c62010ac462010a446201, 0xb1882010a988201099882010bd86201, 0xa44a20109c4a2010b4c82010b988201, 0xbd8a2010bd4a2010b4ca2010ac4a201, 0xb4cc2010ac4c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd8c201, 0xb4c83010ac883010a48830109c88301, 0xa1ca301091ca3010bd883010bd48301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xac8e3010a48e30109c8e3010ac4e301, 0x9ca23010bd8e3010bd4e3010b4ce301, 0x9a0c4010920c4010aca23010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xa49040109c904010bd8c4010b4cc401, 0xbd904010bd504010b4d04010ac90401, 0xaa4e5010a24e5010924e50108a4e501, 0xb4ce5010ac8e5010ba4e5010b24e501, 0xa45250109c525010bd8e5010bd4e501, 0xb4d25010ac925010a4925010ac52501, 0xa4a250109ca25010bd925010bd52501, 0xaa506010a250601092506010aca2501, 0xac906010a4906010ba506010b250601, 0xa45260109c526010bd506010b4d0601, 0xac926010a49260109c926010ac52601, 0x9ca26010bd926010bd526010b4d2601, 0x9a50701092507010aca26010a4a2601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0xbd927010b4d27010bd907010bd50701, 0xa4928010aca27010a4a270109ca2701, 0x9ca28010bd528010b4d28010ac92801, 0xa4a290109ca29010aca28010a4a2801, 0x240000000c000000040aca2901, 0x54000000440000003c00000034, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5ec000005dc000005bc000005ac, 0x69c0000068400000674000005fc, 0x89400000774000006c4000006bc, 0x9ac000009a4000009940000089c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xef400000dec00000de400000dd4, 0xefc]
private def c_3_0 : List Nat := [0x78144b504610b85c0064325943e580011e882647940cf5780534ae1503a331a45abc008f2013140cf008cd5c030742a3412152655e00572bd601e57000f282a1aae3c008f4c91e8f, 0x8b229b10d26b2000ef66868b2506e41a087164800f62361b1080c800402030241abc008f262215e0b501e50543a2408f6235830e8a40138a9541e510b99a6030ad5b02b1700022ce, 0x578865d2a95cb6587b00446251343320008f260b990a0678055c030742d161419c65342a170011e2e261e68744579ec46c85bac1888032d1452aa152ac3c20532899211833387a5a, 0x652c202f1164aa572c96cb89c9a203013253558ce0cd56a4084a985f814a600563f4205a66408008f1b15601010046e391d46400008fa552cab4c78d3454ca0023c5d469acd1907b, 0x23cbc427514c008f173228cae01cd66949501049cca584aa572c96cb95f01788b0a6c11990234d54c9883cd44c2b04abf7b434f8330004cdaa85f8011e2ea35266b34642b806a0, 0x2f0011f1f90150008f5f2d8844e0023c5c412610080006451866ae200012cba018cc008f173226b46a4cd15c033da8066412a1399488583020240788b062cb6a414a6b5120f1fe2e, 0x7b001a2b412bc400d27f9619400602c13224143cd820047c7e402290b000079402a97e00478b8804e4900d900e679e55f212a2c0485e26908f6980023d7cde1b95a007b00361420f, 0x60801146d8c30400ae1710124036440e15190b22012bf60b29a8f65f8011f0b4933c28c865bd8c0b4698bd889a9447e412790c8a4d247b00124cf0a27d22f1309416cd2848905ec2, 0x7222148b8d0481703742f0e8995c2412a3978095a26030ad9ae2b19801229524254008f19b207c3f1c2717cb66d85c9a74841d0008f2114dd4901e14c008f1bba884c168090c8af, 0x58009cae171012403640dd60541ac86a879aab3cd8530023d5c2e2024806c82726206bf0b30560c02a484f2cf7fb4916120b908a70b4402c66db539d89c0047ab92cdd19b2098cf, 0x122bcf27a3233dbc0e29c0c6400479395c2e2024806c8190399e5e3c93484af6f194a6da190009cae1710124036440d7e1629bfde479058c95f213295132df101ad56320002d04ab, 0x45848a70b520ccee3300048e6a4298011e2e194d26a4c5b1389abb222b9240385350124a5212800eb763b4ec4e0023d5c2e2024806c8192d89a425d8c800ae171012403640c980b0, 0x3a128008f5d2580344269ec8842942523f20a2c8e4f25931d0008f170ca6935262d89c4d5d91196ae4900c94333298162bc2398400c8009e416c41f30c12805518000ae4940c2ccf, 0x26248064e071bd9ed83c9d0886058af08e610023d5c2e194d26a4c4900c9cb626aec884a0733cf2af329d0c0b15e11c9400478b865349a9316c4e26aec88ae4900d964a19994c279, 0x570b865349a93124034a138c3030b160670a04a90eee85e0e9fe22332bc660047ab85c329a4d4989201986064a4a138f34457d14cc2b79340b037302c578472c0011eae170ca6935, 0x9e4f412b161094120012c29170b6a9444a004414216d445894008f252b85c329a4d49892018fc12c344024008f640055c4c3033c1cc4858f85e1461c25560912a419850048011e4a, 0x58011e4a570b865349a93124034a1386609679e41744a28adb04d3a421c30d300d578b4801c4b6168b024008f199295c2e194d26a4c4900e6d374a1381d030b3a86e359c4e6753b, 0x6a354a40c0002428755282c014e06024000194cce9c2a362e806001700e67462000524010023c5cae194d26a4c4900c120b67838a70a4442c28755280c008f048ca6935271e4caaf, 0x87b28b48468894000157282070a0b42d0d0f063282820129499a7f40aad8e220a0013e913fbc5decd2c8940001433142852671fde6aa33088f4bb0a0000290668fd02c70a002170a, 0x65210660047c01dd1517231fa7e671719a847fb48ac32000591d1517801408612b38fef3778b82c8e8a894000187a35ff103e0b8000143149a8cd3fbc04b144623a1e25000054016, 0x154d41614128b8084d49b48447c57850000163c34562e002804b05178c866f01d1f9062e79894000112c15402f190cda2fd4696621176a0109e2b498e80001463f61e7e67171a8cd, 0x937482532702c86d46a9884a0047858ab000900140095703824140480231198d224280000a8012ae07051baba0b0a83714090c53212000ec36990d8011ea004ab81c6c299392934, 0x560b810db5c06870f0879f834000a42c5c043e2b45c0047804280920a50544e218955cd431125aaa43aa943c9b560bc10dc5c86872ef879f45e0000c29703f63a74082f000051eae, 0x151b1741a000042809128692cdd15405601a0023c12412710c345517354ea8b72b511c4972068008f2a904965f728b8008f00824824e21b2c2894150955c2f459cdaaa425a943c9b, 0xa1b09c94328a996434902ca6f479a1416004782406ae071b89c6c2098e9e92a80b1600e0023c121a12904dc4e04800028f0d00d5c0e04a59ba2c2aac2a82aaa89400010a06a5333, 0x28014ce30c0600009a1aba001652b951ce47c02ccef7548641c005338c320b0000c03070480002030482d740e162c0554510d1006000082d74dd0485054b0118d9dc0e00024060e, 0x48a54a4b8128003c08532e0ec1a0002442af2a4849c65a1ab869000b015c8f83b2154ce37caac320500024060110abca9212719686ae1a4002c8e1dbe50aaa0c1d8e2685c4315205, 0x6b018e0e003000122157952424e32d0d5c34800584af0672ac7a8e77b920a27152e410524809400483b2414c1e15000122157952424e32d0d5c34800590a2977b35548e1dc19ca1a, 0x10abca9212719686ae1a4002c25033e1548e1dc19e0e5148692218341193cd6080180009128855e5490938cb43570d200164289de0ce558f51ce4152e40c5a7bb8cce060000c02a2, 0xf2994406670460a085c9c61887873185a06003ec8c5a5cbe810676d81800092a084694357c8600ae119382c65070140c5708391f07642a99c6f0558640a00048ecbab2080001203, 0x63820000902ac2529411c046caf318191c3b0dbf1328514a683ca65106023060d0217077543a43806003348ab804324300004804060594a5160235798c6d017da144efc4c8f53420, 0x5d020a811319382aae9a4d4307a1131c300001a3cbc56791bdbc4d0c0015f2132938220000824068f032e961294a2b88263492bc2c6580368105e21159bcf2020b52e0800004f824, 0xf00006018731c561b00024241a0023c12550c00006cf040011e090081974082a044c74899cfa8f429f8628055a081800010481974082a044c7335724831000b0600009478040c92, 0x47824aaba20b66a294aa554364d17400af349b4de705491c964d27942cc56d70f238baf95909860cd0f0011e092ac00af51aa10529556ccd26d379c15247259349e50e47c12450b2, 0x2a48e4b2693ca166af272b8cc1e4b83dae0a3c125cab2470c1f10540878000147824ab515d1052954aa86c5d002bb6669369bce0a92392c9a4f2859ab824a40507d709b1f0280001, 0x2ac00af01081045ce4599e07ae51000013010f800060900a3c0ccf2ad455d545d10528d9aa86c9a1e50b401e1e00004068f048199e555d105b3514a552aa1b268ba00579a4da6f38, 0xb884c00030203c1f5815025210c546a95511190dad0128011e42110000609478800ccf2ad46a41e80ac2a7002b8415c129a3926d379c3e01c693b3e5560b09000068f048780ccf, 0x582c002090894a81f5807c00015d094008f2088000092b87800036c050000300c382400030501e00030203151a92b8341e0fac0a9531004a4225132a04e7a07b400c00479344e00, 0x1bac052004795850000781824146806201510f32cf8c83d07d285491c964d279402c34786aacdc82859350601a00024ba28000245c1a0007c31515706a001e12841f0e4349d9f2ab, 0x988945078329adccfe1887c0009470c400090b05800925008c5e00140de002e0023e5a2d0023e582c0003d2ebb0689d5cc8020a80006090684ec8a35249eae65810f897790a2014a, 0x178941478170000d29570b206ee021f1422d004a55c94580584625490805800048d84600078a4542b584a6552b4a2b8582d173784ec89707d5e7c0f8001f2e5787e5e0817cc04616, 0x240c2c0157b2c3c08490840e000303c1aae0240c2c2e5b8284a050407820014381db6a63b004000619005147106004000170004000101c3064003c19410180f0284010720280023, 0x101000045751804020003c246d06a50360c068001234060001e07111b4340a000181e290f81c4cbb6f1e056b094a50582077020486550b98383c4c81c000f0307c522d15a5c1aae, 0x624802000781c082c0906cda05118326734043643c100e3926e789c02c0a0047cd8380007c00081236ccd281b060100006023ba067c508884f339a034080047cd41a000340e000d, 0x940c16405000040c1213851a0183d401ca0e088786205723e1aa494235006890180006f501800125f02800153300804000f0301c08ae0b01459340689c381a9b8ad260157b2e701e, 0x18ac0a27151100e1b51831cae30c80c00473934c0e0007818a80315a4c0b030200976050003ca803158580a18062480a000083c0d38728382323188224ae40f0164c496aad64ed4, 0x7304cd4aa020000c01018880eb01640206ee0c0a05ede7480814a703800121d050001e03110144ec8a480a94971a8ad80f2038001e125d8ac0a000303c02ae2725268a52a0343937, 0x12a484001000247a0a0001406042a4840e1468060f54aa481c000f01810a921039b4c8d0040001e04018480a6d0280002060380d602c16c01dc0409099761812021426531b9c6314, 0x60400a480200008080a01000242a0500008300400008060c018000329018000351010001e0600ab80604028200e2b5ea5c05030b05dd20a]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 519968 autsM_0 autsA_2 autsB_3 specs_3 [] 9 9 511 63 226 48 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 519968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_2 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 913312) = true := by decide
private def ptags_4 : List Nat := [0x564710005e2710005a27101001738b, 0x5a871000526710005e4710005a4710, 0x5e2810005a2810005aa710005e8710, 0x5a881000526810005e4810005a4810, 0x564910005e2910005a2910005e8810, 0x56691000526910005e4910005a4910, 0x5eb210005ab210005e8910005a8910, 0x5a2618005eb410005ab41000569310, 0x5a2818005e8618005a8618005e2618, 0x526818005e4818005a4818005e2818, 0x5a4918005e2918005a2918005a8818, 0x5aa918005e8918005a8918005e4918, 0x569318005eb218005ab218005ea918, 0x5e2520005a2520005eb418005ab418, 0x5e8520005a852000566520005e4520, 0x5a4720005e2720005a2720005aa520, 0x5e2920005a2920005e8720005e4720, 0x5ab220005e8920005e4920005a4920, 0x564628005e2628005a2628005eb420, 0x56662800526628005e4628005a4628, 0x5a2828005ea628005e8628005a8628, 0x5e4828005a482800564828005e2828, 0x5eb228005ab228005e882800566828, 0x5a2730005eb428005ab42800569328, 0x5e873000566730005e4730005e2730, 0x569330005eb230005ab230005ea730, 0x5ab438005eb238005eb430005ab430, 0x5ab440005eb240005ab240005eb438, 0x5eb448005ab448005eb248005ab248, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xbd862010ac462010a44620109446201, 0xb1882010a9882010a18820109188201, 0xa44a2010944a2010bd882010b988201, 0xa44c2010944c2010bd8a2010ac4a201, 0xa4a220109ca22010bd8c2010ac4c201, 0xa1ca301091ca3010bd883010bda6201, 0x944a3010b9ca3010b1ca3010a9ca301, 0xbd8e3010a48e3010ac4e3010bd8a301, 0x920c4010bda63010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd904010a49040109c904010bd8c401, 0xb24e5010aa4e5010a24e5010924e501, 0x94525010bd8e5010a48e5010ba4e501, 0x9c925010ac525010a45250109c52501, 0x9ca25010bd925010bcd25010a492501, 0x925060108a506010bda65010a4a2501, 0xba506010b2506010aa506010a250601, 0xa452601094526010bd9060109450601, 0xa4a26010bd926010bcd26010ac52601, 0xa2507010925070108a507010bda6601, 0x94507010ba507010b2507010aa50701, 0x9c92701094527010bd907010a450701, 0xbda67010a4a270109ca27010bd92701, 0xa4a280109ca28010bd9280109452801, 0xbda69010a4a290109ca29010bda6801, 0x34000000240000000c00000004, 0x11400000064000000540000003c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7740000067c00000674000005e4, 0x8b4000008a40000089c00000894, 0x8dc000008cc000008c4000008bc, 0x994000009140000090c000008ec, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_4_0 : List Nat := [0x492a843d200b0385e2f5dc5a2e8f14a8d279483acd3b8883c0072bb4ea1200008361e4a02c01088746c040b093480400098703e9493002360c0184da6130000e1003000321c0c, 0x7e8ad62096ab41ca1746b90b62a3fb5400127339c4ae975ba9ca00091603c8e3ab94f6a21b9e5104a26889984d00048ea8e12c95fd247e8ac42b144a487e4a783bdca00764384a75, 0x4e3bc4af078c95fcf2923f5e8f77b134006f2c1341cd54d80c06007680c0600091d9269408825a01a0bb90e6c2689accadb4fb287e2e31a59b04576800ea9340a504a110ec95fd24, 0x721cd84d1359955ab2650b0d0793fa947604001bc067c072543c750200c00127c93408e673895d1258b39649188d46408004ba85443441811a2990a061705d5c9cce8e40200024ee, 0x624d280408874b09b04b403417722e8e6c2689accaca31941b08d1613406000189c3c0e37a4d288b08874089b2ac5a1e4d130c90717880a840c30200024793f8dc9a0004b403417, 0x1c92d502e0024d281d2d970acbe2e83012d34dacc346c688c4e483718ac180049a503a7b4696cb8be2e83012d34d8ac34b60f0015c980d0b9760c001fc9a5b46810006f0189c3c0e, 0x130c906787339dd0204431986481092c58854dab4c40c0004926940e80c081e061f86435409d9cce7740811037170c4129f359015eb01803000d3188c400124dacc563e8e4746200, 0x418c86aa218000241c03099e0db778249a2e4120c6a2e00049cce726ba0401e8ec6a3919154618716120b800121f87950913519d9826000487e6154078001201a4d281d061f1164d, 0x1f2b110443331c7a000900da62079a20542b220f9869b542c0dc531ea987200090c49a307339dd0e9103a910eb1f091ac3200049e1097793460e673c29d02a85881870c124346200, 0x900c6226193bcf68d78bc808397ea45fc246b0f91069333305c00469fc085e5e8100003060705c32468f4fe042f2f418000900c181c170c862ef78bc91a7b6985872fd48bf848d6, 0x111dc800069b783c248843c30005b85030e20a000243d470e1504b292407a00090dd104a28a407a002f9791c3900049187d192386e8825089203200048fa8c1c2a0f44b11a406400, 0x1800060c4a8b83a940c1e4fe84269ed18391d8510c771588d8803000492a1d4a0c8723d779ede01415060802b400600012190f5def078bc8f64048219e63c159e88000292a1243c, 0x783bc94144e8e0967a540b864e41e800240301110f40e4a020221a680c80003010392694040442ed017000180b010c040140002c049134999980c0000dd8ee7e43a364d1009054c3, 0x499116891c0b800120bb90882b0d1ed124b1700024030130da40c303c1de4a1e829bce45d8b8704b4482800021586c66834f02814000120542a20d8d1061b00049860306009a460, 0xc049449b9196c40b961a08b0412960340020136096805c34e419800060a068085c1b1588576cb2b929162e0002c041b418cc360009028060206a50209317341820803ac1b857, 0x669a05c000900c160205035281017031228f33b2d9a4434225821a0500014030103528104982c5c331912d1a8b2e0b8001201808140d49a50202e198d0887a5406864d003825b832, 0x5886c7efb12c25f50d85c3064000900c04382c22c64000902806024a06526d0608200edc3202512441fb11e0da7790470764009c4e0009028860305808189153835288f08064cec1, 0x4b03888d30f019b642049910c340004816023d200708d2f9717a330006c4232000485c0a2180c04934a09c1e1070a9c2214192252c210d89c00120180928270824c1ee1089106480, 0xc85c34e4138004e3405225500e05000243401828862706a9c282e0580888c4070cc36258b462323d303947e9a46ac4be5b5e828001278469de3d00048060a2189c1aa70a0b86433, 0x1f35c8000090f87c000181c1a0e13828160213019ae340001c2c156f09c000249a504e076803c20117081c00024a24c1207043700e000180912a80724d281113b400e086e0245c00, 0x12900820b06245d0c666a341a682824d28c85a85c90000939c82000939880000580864913519d9832000487e3f0000c1602171006632489a8cecc170001403038341cac138d1ac05, 0x9206e4b1d128fda632243cca438299b81a544a03d664704181a0cd3a1a18448003054a472380004934a03c20e1078018cd63014c00121c0e0001277bc9e2520000c641b0102a4925, 0x94844e000947c1c0001028661b19318180e4482800c406c723a3f2983800122203400030389d9e0503358140001808160a1712066071a0341c9b138e1688d2e00c002e01808151c, 0x79948705459af8c0cd16a501e0823b409e2f4c02000320d8081b1c8ebcca4381fc924a54599819abe8f03a40279102e4605169c88c2e281f95e363627c5a0001b090e7024aac5c00, 0x7804000081981c1ec4698fc0cdb21024c8860780006081981c140b010342ccf6e8140ca0180901e000502c043254310100c48b34d090238401000192a0360262036391d1fc924a0a, 0x60018ce9b4893896bc5ea34ba090000c1602040cc0e0f540242ccf60018ce9b4893896bc5ea34ba080000c1ea8040cc0e0a05809a62603041a8db67bbc12640a95120bb258240012, 0x78000602190cc0e090b0541e9b5d8184c6108351de2d2a1294e09000486e2d0002c04913519d98260000c100b01028aa4b62a44ce0f0002c048d2e17d7a0a0000c64330382c04cf, 0x77a3414101fa242abb2f16d7a150000c1208130cc0e060ab2c5c14250e0aa96583507c2e0032d764a170000607030559e1500020041b7283c7ace8b09a30260004a3226000203625, 0x5041365215bcc0a000181c2a16678180a090402c04265026c60141c15552dd168a960050000c1208058082ab1050e0aa2644b7dc11608968fa28518c02917658a82a000482c042e, 0x4a23d161d48a3498070000a4c13268100a000102c10090283122cd342400e3308b04341965808000202bf4360f7f01c00020a814661b078ae4b240280006150101c2ccf03015de7b, 0xe07d28070000a0702020a8402461828010080824000220105f8e803871228d02020482a61998d2cc0380080417401df8ef0814a04f5820220af8833e60e4c0400024f604001f893, 0x161d82c0169ac4aa0100008ec8816814272618878c2062ab352ebe009f95e3536a7c020001a900287610e8b2aa0080246e271a4d281705800042a049e414000910c120003c0c120a, 0x93014023000800040509c98631500c5a1f178844415141001910071f235605e2daf402000944c0e00094480c000101427261881dfefd1009110c305471e71e2903a40279102c8a71, 0xc23522080300024de561100c000280802ef08148f63e692c00cfd7f09008840ea31203b289dd242302001e606030000206448fc1ad903000026110b64f40d0300002024a8140013, 0x7fc804f22059c592b704010000501004f6043ca2040fd7f0184a80038751a392e2f4080001004f6043ca2040fd7f0184a8045231203c111dc0e000100408793da2040fd7f091fe06, 0x168a51ce02a804000500808084d7401c601d0c2401082440881000010045a09472fcaa08001008207000080206470b4948803000024b1c2240c00779ec20520202a38f35fc79fa0e, 0x802060080002ee0080002fc010000a020080c084d033a010071807430904108910c3]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 746529 913312 autsM_0 autsA_2 autsB_4 specs_4 [] 9 9 511 63 177 35 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 913312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_2 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1820592) = true := by decide
private def ptags_5 : List Nat := [0x6d14b0007314b0006b14b0006b04b, 0x5e4b5000564b50005e2b5000057063, 0x5aab50005e6b5000566b5000526b50, 0x5e4c5000564c50005e2c50005ecb50, 0x5aac50005e6c5000566c5000526c50, 0x569350005eb25000569250005ecc50, 0x5e2f58005a2f58005ed550005eb350, 0x5e6f5800566f58005e4f5800564f58, 0x5ed158005ecf58005aaf5800568f58, 0x5eb35800569358005eb25800569258, 0x56506000525060005e3060005a3060, 0x5ab06000569060005e7060005e5060, 0x569360005eb26000569260005ed160, 0x5e2e68005a2e68005ed560005eb360, 0x568e6800566e68005e4e6800524e68, 0x5e4f6800564f68005e2f68005a2f68, 0x568f68005e6f6800566f6800526f68, 0x5eb26800569268005ed168005aaf68, 0x5a3070005ed568005eb36800569368, 0x5e50700056507000525070005e3070, 0x5ed170005690700056707000527070, 0x5eb37000569370005eb27000569270, 0x5eb27800569278005ed178005ed570, 0x569280005ed180005eb37800569378, 0x3b182005eb38000569380005eb280, 0x631820005b1820005318200043182, 0x5b98200053982000439820006b182, 0x42a020003aa020006d18200064182, 0x43a020006aa0200062a020005aa02, 0x3b2820006d2020005ba0200053a02, 0x6b282000632820005b28200043282, 0x6d302000653020005ba8200043a82, 0x4190a0003990a00064c020004c382, 0x6990a0006190a0005990a0004990a, 0x5a10a0004a10a0004210a0003a10a, 0x4b90a0004390a0006a10a0006210a, 0x5b18a0004318a0005b90a0005390a, 0x5398a0004398a0006b18a0006318a, 0x4ba0a00043a0a0006418a0005b98a, 0x6d20a0006420a0004c20a0005ba0a, 0x4c38a0006d30a0006430a0004c30a, 0x6d192000649920006419200064c0a, 0x6aa1200062a120005aa1200042a12, 0x5ba9200043a920006521200064a12, 0x4c3920006d29200064a920004c292, 0x64c1a0006d31a0006531a00064c12, 0x64b2a0006432a00064c22000652a2, 0x64c2a0004c3aa0006d32a0006532a, 0x100400000ffc00000ff400064c32, 0x102c000010240000101c00001014, 0x10740000105c0000105400001044, 0x112c000011140000110400001084, 0x1544000013240000114c0000113c, 0x166c000016640000155c00001554, 0x16bc000016ac0000168c00001674, 0x177400001764000016e4000016d4, 0x17bc0000179c0000178c0000177c, 0x17fc000017f4000017e4000017d4, 0x19a400001994000019840000180c, 0x1a04000019f4000019d4000019bc, 0x1ba400001a2c00001a1c00001a14, 0x1cdc00001cd400001ccc00001cc4, 0x1dcc00001dc400001cfc00001cec, 0x1df400001de400001ddc]
private def c_5_0 : List Nat := [0x5a6400f4056478f5f9caf6f80500f4640578f9d2f5caf7c9cfd0c8d1c4c6ca00f405f50500f46478d2faf605cfd0d10500f464cafac9c2c3c5c8fa00caf478ca, 0x52a35fbfcfecf5cb0cbccbfff2ecf00055f2d2ec12e00052ace785eca7eafb00fcf00052a5fcb5accbbbf2dca00cd8fbf00c0bf5a78003335b435001e20bfc0, 0x5bf2a83c43590c62ec8cdc9afcbcc2e00afb05caf00054d648e2ac4c6bf83c8c9bf00052a3592cecf810abf7d7e5cbf00052a5fcbcacc5cbf7a2d63c1bf00, 0x89c27b00054d2ec22a668eea1e647dfdfbfc2e002a4d8eac1c6600054d5fcebffd2e8e1e785e90817d70795a617b7a1a1877554eaabd661241852e00fbfc90, 0x52edfe06f7b2a895a8e883ee2e3e4e5e690e7e83ae92e00df746a3a9000052e89df6f5a5f1e266478bb9dfd9c5e6157907a7581185a007bdfe0c3c5e1c789, 0x73ac2ac2d335925a8174191d7a6163c12e00052ad38179132db47400fb1013b45a00052edf7b892aac569d58267488503a65590089df769d075800585956ba56, 0x70794e1d002e26251da0a3717a531d008c8648960b858b3b3b004a484bb84800ac2e7cc2d3359281262519139691a0a3b42b6579481d6771535900055f2e594d, 0x3e6dea7e19040400052e964818806094250a0c950487c2290400d46a4b007870795e3b191877804e4a00717a4f3b002e7cac59310e811913b5333b26251da0a3, 0x786123336b535001d3e2535b02500053eea6feb4631ecedeeeff0f140f2a6f325005c5e781d002e1d0481ced4ea1e04001c3e961e001d2e4a1e5c9640654b46, 0x6c483f479679b76b260b8c33a82b11b185421100133336b5330004562e581708963848d46c08002e04fb357cac13105ab531040004fbfcfd2e64968e4825d46c, 0x44707dc0673d0d30aea6390d0005967cb4858bb5290d2b672f5b5db12b00beb32f2f0005b5b4294249b1b75b45bcb9512b0068950d0d000804562ed44b811971, 0x110004560d1d7108191a820800042e7c110dcedf0638960d002e7c1108045681197671543896268c330d32b3a85b4479672c0d007c8133960b192b34b3a85b5d, 0x3a70070004848a3a07002e04560d1d71aa08694811fb07160f129480b5626030c10400112e08690d044b403a701100112e08690d04383e6f11000d2eced4ea1e, 0xd4d7d5486c07081716776b0dde97c2d6d8d9dddadcdb070004fb481d4039a90f86aa0a579e0d0007d4486c4b8140191870776b390800d4486c1d56aa070f4b40, 0xa4564d719d0a08000405d40708a40d11164d56769d0a07000405a49783112a8e280b99476e9809160069960b1100fb810d000507d4d7d5c2d6d8661c96080004, 0x1918247795a2379f8d554eaa7f140f0004071dcea40d1108167a19180a776e9449473cb89384aa9d372d120f8e012014b28d230800055f6163c116000405ce0d, 0xc948660121493a74043780c00051d07083eea7e46485f166895940c0f00050708c2890f0dea1e66080004080f961124a50f00050489c2071d5f662a4dea7e8e, 0x66070005041d0708463eea7e0d01959a87a540290a78c2032001000507083eea0d1d7e18196f38460c0168254c8e722301000407083eea0d1d7e18190f804648, 0xa595875f297cc2d30d0b0302270200040507080da40c564d769d0a0700010504070d081673ac192a5a677a8f742d3f930c000501c2892a4dac080005ced3dfea, 0x5655a07509060007017c0300010504025fa20803ac2a2d8f0200050402085fa24d509b030001027c03ced4064696020004017c02a50d111948466c0300050104, 0xc000a480b000907960a00060224090006c20800040107050203cea40d11190b486c670638ac338627a0a3626053c1714c22ab721506000304a4ce0d0b19769b, 0xb24c41b6040008030b01070904ac0e0d33861967130f8b11bea3213b71a1520400046260a111000803010b0902ac0e0d338613193127a055711f22b20f000689, 0xc3801000108030b0c050902ac0e310d193313678604626011c1274ca0adab57227101000b0a0803070102060c05ac310e0d13b5100470196c46a7be5b7e1bab, 0x10203190100020d020001020b6c010001d40200010a]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 1820592 autsM_0 autsA_1 autsB_5 specs_5 [] 8 8 255 63 113 35 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1820592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1029280) = true := by decide
private def ptags_6 : List Nat := [0x5e2c5000526b5000564b50005e2b50, 0x5e2f58005e9350005a9350005eb250, 0x5e9358005a9358005eb258005e4f58, 0x5e2e68005a2e68005e5060005e3060, 0x5e9368005eb268005e4f68005e2f68, 0x5eb278005e9370005eb270005e3070, 0x43182005e9380005eb280005e9378, 0x6aa020003aa020006e1820006b182, 0x4c3820006b282000432820006e202, 0x3a10a0006990a0003990a00054382, 0x6e18a0004318a0004390a0006a10a, 0x5438a0004c38a00043b0a0006e20a, 0x5439a0004c39a0005d38a0005cb8a, 0x543a20004c3a20005d39a0005cb9a, 0x543aa0004c3aa0005d3a20005cba2, 0x543b20004c3b20005d3aa0005cbaa, 0x110400000ff40005d3b20005cbb2, 0x1984000017640000154400001324, 0x1cec00001cd400001cbc00001ba4, 0x1d3400001d2c00001d1c00001d04, 0x1fec00001ed400001d4400001d3c, 0x1ffc]
private def c_6_0 : List Nat := [0x8040130a1c0c58e1082920000c402012250e1c005a6140117c500112644033284c9806ad8a1400cda146602b3d30f803d7c65e8076f0cd6, 0x5c3153a000c38a992250c7908f0c014432e021881a9cb0020549802059cba2e40037705c8007f00d87001119d281400502100100e062a7, 0x932a5cc9d34e00133e8090126889014ea5504080530408001388839230f4b443a353893c400802e40f8d40a442f60308005cbd8151a3149e, 0x26800d20424e1025584115ec0f0b189962d1e040431a554a010ede1910002072680082a424e105648c3d2cbd81e163132c5a3c900891a3c8, 0x1c29402353be2d1010a48958b206080070a21f142c5c081001408604bd82a1839381001c29310003858308d87000429a0e002810200207, 0x8808800807c50081001c29602353825ec0601]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 666115 1029280 autsM_0 autsA_1 autsB_6 specs_6 [] 7 7 127 63 44 24 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1029280 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_6 G hModel
