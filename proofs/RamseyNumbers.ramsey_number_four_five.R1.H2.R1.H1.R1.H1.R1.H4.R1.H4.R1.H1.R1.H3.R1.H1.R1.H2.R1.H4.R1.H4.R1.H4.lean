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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 1581345) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 251552) = true := by decide
private def ptags_0 : List Nat := [0x5a671000526710005e471000564710, 0x564810005aa71000568710005e6710, 0x5e6810005a681000526810005e4810, 0x5e491000564910005aa81000568810, 0x568910005e6910005a691000526910, 0x564618005e2618005a2618005aa910, 0x5e6618005a661800526618005e4618, 0x5e2818005a2818005aa61800568618, 0x5a681800526818005e481800564818, 0x5a2918005aa81800568818005e6818, 0x526918005e491800564918005e2918, 0x5aa91800568918005e6918005a6918, 0x5e452000564520005e2520005a2520, 0x568520005e6520005a652000526520, 0x564720005e2720005a2720005aa520, 0x5aa7200056872000526720005e4720, 0x5e492000564920005e2920005a2920, 0x5aa92000568920005e6920005a6920, 0x5e462800564628005e2628005a2628, 0x568628005e6628005a662800526628, 0x564828005e2828005a2828005aa628, 0x5e6828005a682800526828005e4828, 0x5e2730005a2730005aa82800568828, 0x5a673000526730005e473000564730, 0x8906201005aa73000568730005e6730, 0xb1062010a9062010990620109106201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xa98820109988201091882010b486201, 0xbd482010b4882010b9882010b188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010bd0a2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0x9ca22010bd4c2010b48c2010ac4c201, 0x9c883010bda82010ace22010a4a2201, 0xbd883010bd483010bd083010b488301, 0xb1ca3010a9ca301099ca301091ca301, 0xbd4a3010bd0a3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010bd8a301, 0xbd0e3010b48e30109c8e3010ac4e301, 0xa4a230109ca23010bd8e3010bd4e301, 0x920c4010bda83010b5243010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010b50c4010b48c4010ba0c401, 0xb49040109c904010bd8c4010bd4c401, 0xbd904010bd504010bd104010acd0401, 0x9a4e5010924e50108a4e5010bda8401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb48e5010a48e50109c8e50109c4e501, 0xbd8e5010bd4e5010bd0e5010acce501, 0x9c925010ac525010a45250109452501, 0xbd525010bd125010acd25010b492501, 0xace25010a4a250109ca25010bd92501, 0x925060108a506010bda85010b524501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xb4906010a49060109c906010ac50601, 0x94526010bd906010bd506010b510601, 0x9c926010ac526010a45260109c52601, 0xbd526010bd126010acd26010b492601, 0xace26010a4a260109ca26010bd92601, 0x925070108a507010bda86010b524601, 0xba507010b2507010aa5070109a50701, 0xb4907010a49070109c907010ac50701, 0xbd907010bd507010bd107010acd0701, 0xbd127010b4927010a49270109c92701, 0xa4a270109ca27010bd927010bd52701, 0x9c528010bda87010b5247010ace2701, 0xbd528010bd128010b49280109c92801, 0xace28010a4a280109ca28010bd92801, 0xa4a290109ca29010bda88010b524801, 0x40bda89010b5249010ace2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7740000067c00000674000005fc, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0x9b4000009a4000009940000092c, 0xa1c000009fc000009e4000009cc, 0xa5400000a4400000a2c00000a24, 0xbc400000bb400000abc00000ab4, 0xce400000cdc00000cd400000bcc, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdf400000de400000dd400000d84, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf0c00000efc00000ef400000e94, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_0_0 : List Nat := [0x1b2b75e00288e4b4afd70029641d68005217103875800a6154127ed5802980c2c1ff5400a596c74b6d4802987eabd54014ca69aa495aadd3ea152aad52a400a5d3f50009252cc94b, 0x26ed0014ca6ea2a151352c4f5a9d56ae35acd7ec56dadd9381181fd9a9b64000284c18fdd980021167e07c04a6d900297b0d8801eab620ec0014c350593094d7ebc01ad7feb9b04e, 0xa86d91951dc0ec84c4dc802994d35492b55ba7d42a3b7382640a5c5b2c4820c7abf427b8004902e295b3d483b7005710db6005329a6a9256ab74fa8359ae7eabed2a352da801ecf7, 0xc2e1041bb14841d96200530d524ad56ce07a0be16bb84af082bfbbb08a6c565b1d92c2006a460a85a746ec014c401aa495aad8ed8899214859c4617044cdba005329a6a9256ab74f, 0x9a530d52492c9ab55bb0d89329b0158cb8f6c2ca6561a30e125aa2974be6530b1801f2b658825b8106a3d0721d49d8c0166b0d329a6a9256ab74fa85882f515b0a482f5b1002986a, 0x3e776d404941d0df2d6dc014c35492b55b1d9098965005329a6a9256ab74fa833ea25077d90014ca69aa495aadd3ea1bab1ed91951db9c132052e2d96241063d5fa13b1802ccf9, 0x7a150b25c8ec6d125a0f838df6200530d5247cee6c2dab2596c4d46a94082286fbd0f2b04a05c1c89b080052704e84050f1b100373667cd30d524b1d92cb62b0edc20f1208a12961, 0x6c0a49cf60b16d28411b3fd5a57b1800a2df2a169591d19834f16300586986aad56da8c4b136900516fbd0a85a2e475120db1002986aad56ec45028bdc2c5b4c588014c3556ab6df, 0x4e8a5ce002a1663bba0037dfc5031bdd3016db802c761b3145be542c96a3b660058ac34c35492b55b67b62ca29273d82c5b4a1046cff5695ecc00b1586986a9256ab6da406eac6cf, 0xb0801889914d5c014c73b59ae7eabd86a4f67b935ce00a6534d524ad56e9f50a8d91ef6100530d561b158ecce767b60529d0b3d9ee4d73802cd63b1586986adb950b3ba8db9c3f64, 0x501f20698a6c400a61f102331caca660097cce633100530d557b2c92b55ba9170f4b1b0a311bb9028302cfd098464641091a2c200dad30d55aadd62c36100170f4b101026b2ac, 0x49aa8601b0fb815400381e83861514c80131994c26000a65850c6aabd9404833d20c0124a65369c5c7b1850cf71d808e01c4b135b4d74193a6601b158dfcc274169060000821fd63, 0x96cba6283984c954b104b701e4340ccd060058ad4405049a6c3b33006d6694c3556ab761c2e124925934a6572d974c107317bbdaaf657398554a21987034d84ded1540030a88381a, 0x939242c9a980001f6373800765c3d2c40409cdab33b9c55002994dad1aab724a7d410787a8e190d67b9da6e56db7db90600dacd1cf4c354924b26ad56ecb57b0bd9ef85434a65784, 0x60e862fd6184914760005c40e15891266008fc802330004924b26939242c5b4c39c0083924964d27cce6954c44c8402e2b3d11159319a255ce8445cc1f2b2280c5b4aa004924b26, 0x208a02468ad80249259349eef7cbc5eef37aad00249259349dce3b2e2d8743120b0d540041c924b2693ca25582c964f039496e565d96cbe61547646235cf30999c132051d97162b6, 0x951db079fc34b33d88c5e28ec0041c924b26939daafac382aaed5ab0df80580bf9d8012492c9a4fac3855d188dadd86c20002bf4180a8f1483e0b37d840011adc8c52133856c0124, 0x9d4ee793d1d971547a94025b91a8d840187247094460f4926d56f46a0e048937407a54009c190e28c4681418fd8d470221310c8d5241090b4d128000ecb8b155001072492c9a4f28, 0x78884831c5e1f41777004e0c8420837012b1782a54e7210c71e2415e1e41766004e0c842451c5182b6e3c4444158af1e00b54c704362000705cf078000925b664b000833b4e0c939, 0x79000ed38323108499b1598f4f93e9c91c1c173c01edd15bc950238dc181062839f400769c1908562b31e907770e0b9e0dd15aa0471e1202cde7d189f40162b34e0c84254a9c56dc, 0xa050e8b2a62266584215d89e2b120bc1787939148240b663f4087d000ac44dcb1002714738ca800833b4e0c9399d4ee793d9531132429658acc7a3ebc94e2b11370fa000e0945cdd, 0x5406acc00419da70649ccea773c9e9f4765c551eac5b02496daa987301418fd16aa43c307a1f401383923004098209036e673003668c08025b962001d8fa839c192733a9dcf27b3e, 0x9c1f50cf67bd9aee6438266c402bc5e4e43b0d5e956610dc09d024bd80188769c1f50cf7321eb600901372f08e07bd1a8512836af40087c40bf79000141902bc0001222385dc00a7, 0xda368a44e745ec00763ebd9ef669c218c883bbb7158e2bd8ad897abe1e8c21c4b6d1b452273a2f4001d8f6f37c001da707d433d9ef66bbb72f62b621900578bc9c8761cbd5e80076, 0x782a4e42183aed95b44b17e260420180f2ca0036994311faf594003b1f5ecf7b3372f6c44c8aef6003eded597a3b4e10cf77b192f8b130a58381a382ac041b813a0497b00389ec83, 0x30991063120b69abb4b510400769c219eef64b300381a382ac201b16bc6d4009c1907642bcb8404613827c389f004e2cf6ab85b2dcf0005eef4763ebd9ef669c19106c44c90856b1, 0x6a1413e00078a8866765001aac430a59801c16a753e00080ace07d001da70833ebd9ee86b9dc6f4ca7827d626120af0a4dada5a92cc06a8705a9420801947d7b5e8ecf79c2193eb1, 0xa15128d2a2da61cc0c8a46a382d10aa53e00248c56c4900104ed383220decf7433b1b7663ea7c6252585a81e2a3a1f400ef6a146d4006d6d0ecf67bd9882ec9c2193ee1bbab194ef, 0xb1000827d419da70649ccea773c9ecfa8142622a8765c24b69aa9f7cad87498730c1a8f42827c00a916c86284812a4dcc00419da70643ece6753b9e4f5883b2e125aa7a551067d40, 0x8d3f4aa09412340803899d800833b4e0c9399d4ee7841cf1f67b3ea050a89a0a368655a2d1e934ba64fd89322b8fc834e8c08a3482004fa0ced38324e6753b9e1f67aaa1d972c47a, 0x14c4d4c1614381e21046a28060b7ea28007da6d3ea151211a85269a96d4828e46042b0dc2a8220e01aca0d4c2885a0c005b1d2c90600208c894b13d124a6764602420dc3e8001813, 0x356c8985c0ba0cd300d56ae348a2d8e9d0940fa0c014b1d0e800a6870a11400a59f50600209f6998319128a6b13e800fb4d3553ea151210a4d28309a28b63a581e4080b7e9f40013, 0xd4542a283aba7cb87ad4aa82c98ac0300baf7e882b71a468250600a61fd184e04808ef04890d8aebd810fab0003d530d557dc6c5181004809f8aa0052d549f005329ba8a8546a555, 0xd68a17ab69c5659913299dc1876552a4362d6e9d801383906c5a776e8f8b0c03b802715939230362d04809bb041256401b30601554fd548b6b20018079e8aa0052c929f005329a6a, 0xc5564014b9e4f0014b9dcec0017cfac440cc0020cec5c25106af2c62266701953aa038f217374471e832e8487705a381d075d8fcec003c9bc62770052c62310020d627a4fea530c3, 0x9ccea773c9f5028544a34a8b8190b124014b3ec00824a299e89386d4c3a26987305954a93a06c5add06094488c5282403040b00297007cec16d87730c1e90d31398014bc6d88014b, 0x8043801924623a3f2107b980094530e9540041a7f52983e800ed92cf20d99399d4ee793ea050a8986a36265559c658b1d8fc8125627a111f6348c061240191049f40076c96799883, 0xa1452351c16885527d00649cc2d39199ce455b1dc0076c9679067d2e1282caa96311990e0c9dd4ea817071e4dd0588e3c160064b3ccc46398e50e17312004a299ea3409870004a2e, 0x8a4fa85400b000d2b10639f3efa5b14d32da02bf45a454b2b49ab6006a5069f61ac492690b1db259e061f5cf9f7d2d8a6996d015fa2d22a595a4d3e8002c76c920e733a9dcf27d40, 0x589276621df2499208642f399d4aa773c9f5028544a305c014b211dc014b191d8014b1d924008324858b84a4c858004934858ed92cf20d629fd4b0cee0c3eada733a53cec5b3c, 0xcc0e96c2b99a442e00c9665188d982d8014bcba7c014bcaa0c0016249d98877c967933399d4ee793ea050a89a0a31f655a215e8e3e8317694e5a69869d1a7d0052f48830052f427d, 0x56130fbac4516c74f53ca2cfe12023002c001b9616e8b00130ab4c8d46f54586c1fc960a7a22d1a8f0785417163e8002c493b4b132c43be4b279e0b9f7299f1020dd7960f9493e98, 0xd656afc7d66264e161016002c000b5db025bc105e9b8bace230c4a3b14d62cc0052efe7d0005aec17a6cf6793b9cce8b600a5d382e000b1242f4ca69ab5150a8d96a477aac00aa34, 0x58aec8f17118fa140f219d122301f0007f05308f95a3e0015070bb8a00232d529438014baf3ac014bafb9c00162dd7598000b16ece7d0005ab85b000582f76c0d3717592de0b1186, 0x2f3f1787002c09282454a9c54278c46400bd589047c194a45042308c0f800b1208647e9c1c4500093588647e002daf482b16217950714ac51a83e041d05e268b8f8005b38aa14ebd, 0x66058b76073bad62416217a1dad5e149b43e8ba1ce41c30a52042487000b61620ac5885e8c8654ea838871f1174a92e2e000b16df8c46a03ce8840e8bc0a888bc0815170010562c4, 0x1548a280020ac579194a266593d54a9c30211837e580099891fadd30cf401ad16a5266002daf17ab120a64e0942f3f020718a06060276fcb000162d8654e2e0e21dba0b121a23200, 0x18eb5863a9fd06874595065325e9643d0e6187000825e4f43c3205384b000cc2dc3ac0e775ac482bd5e149b5194c9c1292c8a29d507112042442c7eb74c30e00106281813aedbe47, 0x30d00001654a9c303077cfc00311d261873e9f000b73e539c45b1f908c01e749f0002c3f16aa4303077cf8011f908a8903f1f8002d3fa0cf400cc0b16ec0e775ce6753b9e2c4830e, 0xb02c482e775ce6753b9e43a853d9f2f578526d0f9ab193825228a7541c4211f900b07c000b16db4bc58906809d0cc654e3e0e45d0e3e00058833f16d01da990e500001616891dafd, 0x3e85ad0b175af1c0ff0d8e9f0630f2861c003e858b7681246a38e313870e89c07020a85a413ac007d0b16c7d6858905981953aa038e34388e3c0b341bc62e7002513a3166001985b, 0x58c20bd1e0c8ff367016917346646814220a4b339dcad2699800163eac4823e6dda1cf0ed6af1d6a9538c04e186f8f8007d2d85ad0b120c38e4a953864309972cb04ebc7f8ea1c00, 0x47800b67d0b0f8d568a685d62410faf074ff846b4bd123323d442d76c8438302424ccc000b16cc2ed438480a0347a3c007d2d8587c6ab407d794d0b8e9ffadc9e5107964fe616c41, 0x2d858cc3ea685f5150355a162411d6b72753ca23d0756cb5553f985b3ac323f4c97b379a4623422ce775905448498fc00162d905465e73bbd120f0a9d5d6002092cbacb738029754, 0x1f42c5b330fa9a17d4540d568589047ebc4a1a032a2abe4ea79447a0ead96aaa7f30b675bb47e002dbb51c150701dfced00058b6192f28dda870e18544a20004816047ebb4007d, 0x18181d0573800b63f330fa9a175890474bd5e250d01948bacbc95870380ebb7f11c8722758002c5b44a04970e00058b74d0bea2a06a20d5ea68fab55544894092dd6000701e0ea2, 0x738002c7d2dbac7e4158865325e858fa9a17355a2291794cae5b2e97aec66434e37c313e0052e4d170052e4b14001f42c5bb4105465e73d5e26efc9e5107964fe616c0f46234ea0b, 0x75bfccc9858905333e2f42c1f408c16a1600a61f8d4c26a33d020114afce010a0000e099080097f3e0016c7eeb7f999303ea685cd4b120b9c32994a17a7c5a6c270ae3610ab60461, 0x33000b616a6d96aa17ab6a11f50a98fc00162d9047c661fbad30ff51a25030e28969aebb280e072b31f000b63f75bfccc981f2c482e73f42c32a32f00597072d28c005b1f39cfc3f, 0xc2a0e21d4439ceec470926583f0032e604908401ce002de05f742c14f6733c9d4ed96002d859123e208fe4e663a0614ea838a543aa33bcf85cee908bc7e0020b11c25e518022917, 0xb16d96e7172a54e2b0c48260ef398bd96002dc7e422b079c5ce002d9c9cc2e658017ccb5f0002c5b1f594ef2762385466624cb21e8730a8c00162d8f88289470fe1c4b93a10dc66, 0x4fa3330105b0fc007d2d858823e1fa8f26db5f126009965da7296b41d372da84fd4331535b23c5644ab1941e426792eaa3e004908410c164a42efc091aa290171c0654da853c8400, 0x3a075dc2c17c848c005f1047e464ca407e000b16d96893a0614ea81707642ee17a40003e2092484703d3c832a723000b7b34604012027e10800162daf9b7931f65040834c9c32db3, 0x8a39ce002d9aa4720168a8e815341bc62e700058b62c91bb85a1a43ab424453432c00e67e81546002da9d5071232401f1f900b08c000b0fda921778b1a6ee28240005b0b2a14e89, 0x392a6f018013d11a2a9831c005b0b2f87ec4249048c193d0f8442551b2dce736a3bc96eb08a1d18028131df41bb518130c700140bec7638002cef1fb51a6ee283ac005b659cdce14, 0x73b51de1854a4d20924d8e08c002db1ce0461fb107ce7472301f77013f1ce002daf87ec4249a98ecc381187c410628dcea99f8aa4730179cdce002d9197c3f621247c410c888f4c7, 0xb4dad7d4dd4542a68fab5561d93ca20f2c9fcc2d9200f46031468d0a48c244b4e06060753a800b67d0b36c8d69b5afa9ba8a854d1f56aa8fc82d47792d20000b2f87ec4249048cc7, 0x182a48c003e96c2c3e20e4db6be1fb108d69ca082d683385372da84fd4331535b23ead55872401e8c468300a1451c8da6ee3abe09a9616b2d563f001f4b6161fb11b63e23080e041, 0xd685460684e001516617bcd36000b16c7c757c2247efc1102264e524d96fb5a4f240000204bf0ea001f264e046010241efc23000b63e4c9c0843f4623418050a3f6475bd6848d02d, 0x8aa8c005b0b2248c3f1f03d20c4ab9dd36a9790945c7a8a82520002da72442f0a1cd36002d859120f233e07e3e209d520012f1e893653bc9ccca14d88aeb74b8bc138d58b1492000, 0xab9984127381191c81870300ad77e942b688638002c5b3e8f91246485a0409000058b690448fce2c7548a936900016c2c3e44918449046851f03f12a8e47ad0a9a0f21b63800562e, 0x79b5400162db1d203f1f1051c740c1c54ea81787510de0532c2477173c8f41004c5424002d85910de0548de7ad18070d0dd09048003e4c9c00a0204c0996003e858b6901f8f88368, 0x31c49aa00091198e901f8f8820f4daa5aa191128df8c42e809427a24b5400c71f8481e9b5491950d5170b247ad0a8b4d0d500058b6c71f8481e9b549187cdd8ad983809441e82877, 0x3b8acf51509a40005b090fc7c41129c952a706064307a7a1dc8c001f10520c709119aa2554a9c30120016c244663a407e3e20b551a710a064441854a8de723699435a154b9e4c45d, 0xc31ca2da429e892a12e81d908500058b6127a35188516d14110f36aa1d181b0126204606d0000a117eb5400127a3507ef57d6b4a0b06d1498e002d8f844410c918243f392a430f4, 0x9e0fc7c46429c54ea33b8b9e47a080262a4600058244162351205e0e255f04b5180024d46251c7e417a12d2a02b19ea3449a2cf686900016c8c6a090f882191146920a362351e84b, 0x24eb666bd548e0302157a40005b090f88c9938109a86a20bd10a1854a40128c46b55e6d328214003e4c9c0851a6d31d20002d8f88c9938108d5399d4ee787148214005b354e6753b, 0x44018c2a17a0608c000b16d32701f031180204a1c92cc0d89208b01d24000162d918e0991f1050a5e4832c1287811850a002d905325e090f8e0426a0fd188d38816f0d5963f646d3, 0x9d4ee78121fa1096952ebf84ce46f51459436ebf67a1c01be8f46024c4d08002d8588c89209d030a7470f84a0c3821400162d9a8243e209193270212141887461c804904f5e6210f, 0xac3200a003e96c8c3eb4080e03fab81596fd46d6c0a000b16c7c41232251c740c1c54e8565a1012906200af046000b8211548000b6162323912413a060e28565aa03a8853d1cd539, 0x4e9fc00162d9f47e46ab8fad02038014188c0119a4e7f09109a9652092dae952b14030ae498e082003e858b6121f0fc8d57b4080e0426a19a4f65208150e8c0480a04617a6c49660, 0x3349ed0596ba001a89872b0683349899561f0f3a024003e858b63e1f8488d68ab998412738109a80506239180920b7cff1d069650005001f424416f8f87e46abda04070213503e5a, 0xb014cd27090fa9a1725b59ae56280c07e491ba955a5d27c0990fa300c00005498e17ab41d13d86dd569147e000c0792ae02e8c1fc30000176aac740d06693578787c003e858b605, 0x6f93cc6f51f8002c5b02848cd27a685c60981d25170b01a359ae372b2b5726081414783000058b6123349e9a1718225beaf1f0cd703a2430c60000b16ccd273f03d9ad1140f8005b, 0x3b10558e21994d7642000580a762612d62e529904007d2d8580b683349e534d9585e5b2e090c03e6f4c0e9da941f8d25e9118000b605a685c92986b35cfc9a688dcad2f223295b0d, 0x9094c271816800b6e6390b45a002d9aa733a9dcf074405f4f5fca180eb686d1a28aa547f0016c0a6a3b261283a5f6b534d123101fca1151c000050b1d976935794c30e2230002c05, 0x6c68e6580608cd830000142c5b351d9262655aa0e62706a24901e7419c00673c06090002d814606a3b1a4847016aec8c5353aa2382323000b61602b64d4761c2f4fec3d6921b62d, 0x231a48abb49abc13b6358608a000b16c0ad9230e17a673349e9bab6b05d624f2b0e9baad619148a00169fd306700150b2d9230000a5b0b0c0d47634918b2d9338cd584c25ac51253, 0xb95a6df6db719c00052612dd445001f40a162d8c08cd9229da9a6adab582f68330dcac4994ab6564f26cb5f52e33a25be3e378fc2a3f00078c0638299c009864078baa50f0002c30, 0x27a19ee0230c252c1a99aade21b42800b6108c03c547442000b67d0b534d417b419a5d2996cacf0000296cfa163b0d29a6a9885ed066974a65b2b380000a7d0b16d62e13b1dcd4db, 0x248000a5b3b1269a171f8002c052d8c08c3f2a91668f67ba1ae667279c0d2bb19cc4f12733599088583a4132984a10060000da58be6089a640016762c9e3ad48000b6050b3b0d2f6, 0x6dbc2e29e00015d0e0580c75bb55f15475084e800b616435cdd84942bc75a79583b54c283514ae2f04c8002cf62719d0a000b3ddec9955a9834604b19c005b0b3710c3f34a1412b1, 0xb21ae67018a79607000014e03fda9e2693119a4d3ae82a95176700016c2c86b9bdcb4a157aac3a9d00058b686b9a753ca1a6ed42f34551c0e0002d9f53c6ab407d42000b49ca466, 0x48ae03e4500058b6945e86c8e3836259825f01a20d8002d859f0892c835008836c9c4c1a332a4da000b16c60f67ba193270289390a891f83cd2df080201af4091ccc21a4b048005b, 0x14ecd66b8dcac5056be89e6c00058b645182255edf728e4f2b00a948d41f55a507ea603a945f239111054910a8002c5b0284860517c138daaf6fb94726c3b1a9ac78199165e55, 0x355a1aed6283e95ce9278d4b41f43ab4de0b0a800601222854b46d5812c6256090002c5b228486015259b0ad2718998f2b04a14a380b121c82a0002b59ae56283e89ead1b0d56656, 0x8f3816053d6b6c600025848b4d9282b870930c09d346c000142c303b3dce0506c95158e819a4c3a2755914005b3e8580a12355a02a5425ab1d0f71a0cc3e935587460003e8142c5b, 0x4249583819b6460000b014b40e3789c25273b19926a912214a71a2a82104990001562ba260e1b285001f6d01f0f800b61602c7a3ae05815411ad3f36ca645000142c12181d88a6c, 0x4d250feaf4994030f9168000a1693998ecd916abd765029b905a0002858b727331d884412abd9ee865dd9866844810400050b16c243044be08a5a071bc4e1f352a4ec9949bdd0c1a, 0x2b5dac375cab4704d57108012f48904000555848d2941cabd769325ea83ad76b2e55c351c8002c052d8c24e76330b462523ca52380b121c85a000b0146076349064e66093645a98, 0x702c0abad6d94f56d634960842d0016c0a30090b69a6a3c05c3e3937a61da3a4a10468d63f269a24265110b11816800b605169a83f4d0b9e06012380e47ea61d10468d62115c7200, 0x1d1a08234dab583c42059611ca2058002c5b530b4b40e4d22430635287800050b16c7e2d0947a3a55dab5dac7e1b9615a422713410886f2251c1e08981fa11000580a12180b63d1d, 0x4c9b1121e00014b6163b1a64e668f474a65504b91186b06471c6215486c34ab088000a12059a4231e8eeac16002d82e9a17350b43e94d70e9301100014b74d0b9e0d4121f8443ea6, 0x9079742d08968a8d91c24c4e214d0e400050b02cec1e588485a1134c9cccbb18214a451728c000162d815ecf7435989e8433924600002858b6121682c22763494e3609db230191c, 0x4b048007db408022000b015eef6588709e963097e0c0e00058b605090b41676088c0b41e4989d566f07224d81d7b82c0005180e4242d05844b4760f2e870856cab0661e000141676, 0xfa6824000283824b18f06498a74aa6838242f376002e09000b6050b1a8a6e48d8894f6612b8c24000b16decf707044d566090881c000b015eef69399acd1b6e14c56b1800709e61, 0x2da1ae624000580a1e0584962bb2c919b24c7b3ddb9660e13c56968018440000b16c0a0b09198232758aecb2466ba00980d7b219b87c0e13c2096801843c0002838241158c78324c, 0x100000a162d82c241e35080a6db785c4482d5a9e896d92c8ba388c0607800050b16cd4536dbc2e224ba026357512a9c5c000b16c0a6a6dbc2e2240586498a75436446598e0b40016, 0x9000f1b519cd2622d00058b60505848cc1193ac69a192605d2a9a2f07d79081d04800050b02c24205886498a74ab64385e2cbe20e5d090000a5b3502c2453169e85c8c38830451a, 0xa800b612058383c6ada8b422bb36968a8517403800050b091eef6938c53c665e598a6227107800052d858161e093d9ee2d939984166588709e724b184bf00898acc004763c4f3ad, 0x296c1612070564e3133078a6200c888f51a17031180e0016c2c71538b84a7a71870400002ac57819264652b002f078005b028581c12059a822b10c9312ad62f13df0512b1742b07, 0x3c64ea6cfca23d0756cb5553e34cc4bccab607838007d0296c2c0b071d87f4d351e02f68b48475100a81df276da9e52dc8f41dbead96b95553e2425c38699877cbccab60782c0016, 0x10046caa610f8240002858b60b3b0fcd4d8408dc1c7780044b08a5693c24d726a21f4f30a3d184630700016051f838ef003b360685545848007d058580a5b3b5342fa8a81aad081, 0x4683238e3109d152a506819c8a40d030000b02858b6ac093624e533336de11b8d5c42b75ba2311a0a090014ea81185400052d83816588d2dca74d351e102d73f05c232f1a9a52abd, 0x3093c0496348703c000702cb60c589e103b53f4bc10950097a0e1200048120c000141c7d04da0225334eac12000296c1c6a29830e220049a4120002838b6163514db62234826508c, 0x16c0a16072a14e71b313c3869083405922774cc44000b3d9ef66100000a5e0f078001e924964c207b49eb8863093c04966287076690f000b84aa75da9a20004e0c86a250c9ec86, 0x63186002b34841188d01c4a203a021ec4a000b16c16f67c060e8972e88c48002d8584662032204600894407407319e446000705816b1542543d0010089f05d6125e0e2f0e899bc22, 0x2d8316327330943d00110909e2c188e97dad688acd210462080813600b0000507058b60b588909ebc0da89128e3a01030c95918c58003c9a0c01b4b06c00050716c18b1110909ebf, 0x3f05e5e950f00600c24b83d9a294e2aa2c1f168001c162d83162129399844241287a002c898b45c032fa202400028389e96600702669170001c5b588791c8c040060e2d000142c0e, 0x9000b60b0283818b1168884a12120789f00648b91c8c00830000e0b16c161256031626a1109458240c87a11135317d10034723002978389c24000b16c160e09031626693d34f081]
private def c_0_1 : List Nat := [0x583818b1093d9f0253349e9a813f05c32950f17600c24bc1c1e08668a538aa8b07c24000702c321849a5c78230c8004424128000a0b0716d624f64a5980c60e078d30009a391801, 0x7094d6950902584c9889609f1a3d14c046a40b5c224d553e87c4e128002c052d82c1c6b4a84812f67c21cbac264c44b11a56b74a66a40b5c220f1a9a59a755e84c748a128002c5b, 0x6894005b058142c0940920a6e213800165b0b0141c25090258497648a8b0dc8d060a6897c35d9a4f26a716ab49111c30002d82c0a16090252a6b1280512812e94dc42500014b60b, 0x4bf0b11a299a9027e0888c1e697c0409ef4128000a162d8264e533336de0e28dc6ae3744623414180001424090c09604c62c04800162d8144a1204830782700ed8fc8d2e94d5f1b, 0x1a380c1461024001602824052729860cd1b8d5d42a020016c160e128269a6a409f82e11009a5840207aa99a1f1445804002d82c12fc4add430d8409f84a0f61094000b2d8382c05, 0x3c8c474825f4f69343a451438002d83804221202424b130c00188e461c81a1c5dc1cd23c083f038000b16e4e666dbc1c51b8d5c6e88c468284a0007058b60b0900962618317d10de, 0x6125c1ecd14a7155160f85c00162d83804b10949ccc2212184121c441ccbe1a899c9526002098f2bb8390038000716c2c0293998457512ce6753b9e049622430832941c01c4cc004, 0x588664e6611090c2174bc1c421c00038165b028582e0258831b081da9f89e087c0652a010e06401071e979621c0016c0a160583804b1060729a6a6c2076a7e0b93df0194a8780300, 0x702d624c7b13e0ec930824001602838165b0604804b10cc9ccc221213cc3000e025763c5f8ac866969040268c010002c5b010664e66110901217109d0100d4682400160702c2402, 0x6c49ccc2043004242339b7c5e2a4dc802e002d8082c05263d89e867b8040d798901c741b0900004050b02cb64c7b13db12733219ee7454a5c02230d37ce60f0a01a140c000082c05, 0x380a020b16d624c7b8242e893103227120f024000b2d814041607025624c7b85d12627b13db127330303aa0472ecc63a5e06d64ed023c45c438c030000b0b014045b06131ec4f, 0x44a38dc620ec0e2473050ea041b02010005b0b014040805839624c6e2b10cf627b624e6610329841e008f2007c08030000e0101416162d955624c7b2189ed893998400910820e808, 0x3346e35750a824000e010200a160596d6209263d9ee86563709ed89399840ca6101024730d2a52c263097e0c04000380a020b02cb60858931ecf7065e5b8ac4313db1273308194c2, 0x5acd479310080010040b02c0a5b11be00e064417e04586c25a4e180d19aeaa8030002c040282046f8894400e3a0d9e4b0608101c00093c03000090596d020a000580a040449ca618, 0x184dfa0900024b60a00a0182140900016050216022000482db00b0001c1c69080000e040881c00092d9a80e000082d840100004169703000100a0b0141c020601a6e01db130bb36, 0x3004050b04416070701b69369acc41a4c7c2b46a925a07404000296c1c0b0b01814110093c9a885a0506ade7703538b99110c1a0004818020a2d8402280090519c9c91c881e8c, 0x10441102010000a5b468140007080200404bc01000052da300e0003045ba0600018120d030000c05328180005050041e05000140206150180002043f00a00010226e02000240402, 0x60081c201300800080200c300200028041414008000e050100c0400]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 746529 251552 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 563 47 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 251552 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 255136) = true := by decide
private def ptags_1 : List Nat := [0x564710005a27101401d28b0c01728b, 0x5a8710005e671000526710005e4710, 0x526810005e481000564810005aa710, 0x5e2910005aa810005a8810005e6810, 0x5e691000526910005e491000564910, 0x5e2618005a2618005aa910005a8910, 0x5e661800526618005e461800564618, 0x5e2818005a2818005aa618005a8618, 0x5e681800526818005e481800564818, 0x5e2918005a2918005aa818005a8818, 0x5e691800526918005e491800564918, 0x5e2520005a2520005aa918005a8918, 0x5e652000526520005e452000564520, 0x5e2720005a2720005aa520005a8520, 0x5e672000526720005e472000564720, 0x5e2920005a2920005aa720005a8720, 0x5e692000526920005e492000564920, 0x5e2628005a2628005aa920005a8920, 0x5e662800526628005e462800564628, 0x5e2828005a2828005aa628005a8628, 0x5e682800526828005e482800564828, 0x5e2730005a2730005aa828005a8828, 0x5e673000526730005e473000564730, 0x910620108906201005aa730005a8730, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0x91882010bd462010bd062010b486201, 0xb9882010b1882010a18820109988201, 0xbd482010bd082010b4c82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xbd0a2010b4ca2010b48a2010ac4a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd0c2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xb4c83010b4883010ad222010ace2201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb4ca3010b48a30109c8a3010b9ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd4e3010bd0e3010b4ce3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bd683010b4e43010ad22301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb4cc4010b48c4010a48c4010ba0c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbd104010b4d04010b4904010a490401, 0xbd684010b4e44010bd904010bd50401, 0xa24e50109a4e5010924e50108a4e501, 0xac4e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b4ce5010b48e50109c8e501, 0xa4925010ac525010a4525010bd8e501, 0xbd125010b4d25010acd25010b492501, 0xa4a250109ca25010bd925010bd52501, 0xbd685010b4e45010ad225010ace2501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c906010ac506010a45060109c50601, 0x94526010bd906010bd506010bd10601, 0x9c926010ac526010a45260109c52601, 0xad126010b4d26010b4926010a492601, 0x9ca26010bd926010bd526010bd12601, 0xb4e46010ad226010ace26010a4a2601, 0x9a507010925070108a507010bd68601, 0xba507010b2507010aa507010a250701, 0xac507010a45070109c5070109450701, 0xacd07010b4907010a49070109c90701, 0xbd507010bd107010ad107010b4d0701, 0xb4927010a49270109c927010bd90701, 0xbd127010ad127010b4d27010acd2701, 0xa4a270109ca27010bd927010bd52701, 0xbd687010b4e47010ad227010ace2701, 0xac528010a45280109c5280109452801, 0xacd28010b4928010a49280109c92801, 0xbd528010bd128010ad128010b4d2801, 0xace28010a4a280109ca28010bd92801, 0x9ca29010bd688010b4e48010ad22801, 0xb4e49010ad229010ace29010a4a2901, 0x240000000c000000040bd68901, 0x6c0000005c0000004400000034, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x7ac000007940000078400000774, 0x7f4000007e4000007cc000007bc, 0x894000008340000082c0000080c, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xab4000009940000092c0000091c, 0xadc00000acc00000ac400000abc, 0xb2c00000b1400000af400000aec, 0xbcc00000bc400000bb400000b34, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_1_0 : List Nat := [0xda8000d27918dc105e3bed0003f13a5f6600858b5701da13a02eb0a708ccd3a61c549047292f5c6330133004001bae0ae1d81878bcacd90012ead1bd78001e173f28400a1578be5f, 0x168087f3f171192c020057b650b16c653a655c075d1424b2b0056d44c05edb3581c0cc232830ddacc8180800b885c64b3132902da4ca4793b68cc900536ada260cd7acc000588279, 0x4b3e76b0382b32a658660002c799d2e0cac64b6d5f2cc03c56105e0a26dfa492d329f2004eab0a43965330005f61ae1f93fa0900ca960a39e10074eab0045e6654e02020057b650b, 0x64e998c9a9e86a54fa8545f2002f8e06e9d8c8c0a47e660005ab80ed08041713bd804002fba29d4fa81996070a888ea53a0523d20020b1e598304e9b070071d48c04000b1e674c6, 0x18150fe8e0017c5a021fe7f413f9e8b88c9631858228f7c87516fcd08e06ecc4ec667430069f91c4a01000bf4fa81996151178c0375241275443824d4e04fc0017f3e9047e81d0f6, 0xa9c4e065dab800bf4e3353ea151a91be7f3e7b85427533d10d2a301c276aa002f8ff3fa09fcf88a953104d228f054e91cc983686b14fa83f2a352a1002a755abbf0005f1c0dd3b19, 0x48abf0c6f3340e05b32827542052692e26832e8242b1f8f8029d78335edd97dc2dff0581d9800bf4e3353ea151a929aa70381174b71392812bc002fd38cd4fa8546a4304e8e074a6, 0x66acd6023a10004e177b47c002e0f3a59a00012cc5d425c0799a270bbdc0400a12e1674e332bc433a61556ae6563035228faf47cae47898100acd4e920a8be718c59a00a74e81a8f, 0x2f80970cd598b43ae88fd3a9f50332c0e142a888ea53aaaa74d8a26954cae388ab180e0b47b480103809249d5785178b2d2690002d574155c001102b2aae002f8c0a0c6aa8027139, 0xb259acf69318b48ab3310ba7c1347a3ad53a29188005f690ff3f6064d8ac7648f8e06e029fcf5ec2e232cd58635b8742c1145b30b31331800be3f8fcfc5c464b47c002d22a563e00, 0x17da43fcf99a9f50a8d48049d318ba593fac0b48afc4a8e004002f9b13ad21fe7ccc2f012cce0a216cfe7a460b55c22965b925f28b0e98c005f6947c7f9f185819237b10e2c719, 0x17f3e66a7d42a3529dce4c5584ebf0708e599bd2a2e74cc83c450a9dd98001698e642e232591c00a70b664e817074e0770b18c001f28198c4002fb487f9fd047cc49d010e34202, 0x180e13acc0009966704b0945a0f693a0ee1d69000bed21fb480046cfea27f3e158b5609cd493c6cd769000bf9f3353ea151a93304ab3378b81ce9964fc3d583bbf08a95180e13acc, 0x2f8fc4ed27b094c66300539666f173a6821e0a9ddec002f89e9c3f132cce0251683dd0770eb48019fd43303fa966000bf9fa7d40cd51a93304cb3380945a0f744ac3b583bbf06ed2, 0x7cee726227a74d8ce6f024801453afd105831800046301001986331800bed2318fc4e407b3e566254718c014e17336647712838def90017c04cc13d387ed216accdecd0a9ddec00, 0xa71bd56a68d8e0ca05479e40e0c1cc51a40084ba2724f671741077660029c660109612e89dce6641d3113cee9d363381092480440a0b83a38005fa719804b3581c04ae80e86ceefb, 0x3d02542002fd38deaf1318ccc02071dc3ce914d00267a21a5480306f284aa8e0017e9c66a7d42a3520118c4c8e579bd980e3b879d2b714b49ecce2791dde630017607532bbd8005f, 0x47a40260706c211c0009014170750800be2631d38cc0237a3a77393113d3a6c673788095509dc111604a44260706c211c002fd38deaf3353ea151a9079d2f614c594d402b84c868a, 0x5395ddd0131125728226045111d03a080105819202e667c800be6c5137880124b1e5043169000053b9c9889e9d36379428f0383610cc0018e9c66010991c259dce4c44f4e9b1bca1, 0x251c80082134e44a0e2a9a5040059896720f2b1a90400a7198c68e59ac0e02515b301e770ea089e477718c005f472ce9c7033094c6b015b301e770e80a80ce6db4860f932979589b, 0xca6542f963ba099c721303d667348a48d425044de130f2884f32d971bef31973f02c24eb6f130c6002f80904cec94e67025071a4e4924814c12db71c2a2011ccbeb31973f851fede, 0x4ea200e730017d1c261be1ec360a7d42a352a99947cc5642dc7aa692094b339439880a9d4d800be374b29c7c8e0017f0f61b06203f8ac6e30e6002f90060de39000be023187f2593, 0x48a3c091c0884a58652026c005f912b59d0b13159666a12cde2e0a47a400d1e0a04ccb2b2026c005f318099c37b0e1ec072329ce9f50a8d4aa68e1326e4b26880f52a259dad8c45b, 0x3507c9e66350015a9d6742d366a35000bea713159666a1283e6e52051f85e770e91ddc6a0017e71392a094aa6959838187f179dc3c4777a9c005f912b59d0b4dce2731812954d20c, 0x2c27536000118f3fa83519a0c7372a088e7741000be2f1bb38e6000fea4d4002f808c67317d7ec066b087ef237bc1a936172c19572ff50a3c0e148f18c005f1c102449b0033a16ad, 0xa7d42a35241561f80227b386ea75f9dcca9b4e98a18d20a2441e098c36400f56d931a4002f8c0709d53801f954ab26c005f31e7f506a33009cb0639a099c574dafc60384ea080048, 0x539949e027cc5a76cc31275bc1450a3d98002f98f3fa83519a9f50a8d4905587e29cca0227b386e776cbe62d3b66189bc1450a3db2001303ce116000941c6f7c800be63cfea0d466, 0xa23cdc7a094f4862b4a9e40065cfd027c12369e452414b1e4005f31e7f506a3353ea151a920ab0fc539949e0231275bca14781c1a1484188005f31e7f506a3353ea151a920ab0fc, 0x4113eb0ce7e0dd36a76cb30c4b93cb79a4962538c99020f2cd602515cccc4002f808c79fd41a8cd4fa8546a482ac3f09ece1ba9d98793136537017a07566af130a66896001973e79, 0x1bd8ecd67b49e4a53a61150647f328350400b51f8f2000118a16ea319aa061d2eaacd40001189d50b0f179586a0017c2e57a753ea066a9d46a4630017c0463cfea0d54fa819aa352, 0x36a1c26215987764fd0396898d1560026a9605a3d200d874c40e0609c812c009acbe750d06a451e1102812429600008c4ea85e7d04172b99a0c5041000bf9f0118a16e5285819362, 0x479fca93a6182c686556000be02314d5050b7518edb7818140cb79bddf6ff81c12b11e6e05e130b3a9be1846af41000be023142dd463b6cd4a03032a5af17906cea71317682ca490, 0x118a16ea31db46eb3632851e1406cc558002f808c50b7518edb3541582c2ac598e0ca0d9d02ca47e41000be023142dd463d92cd561e2ec0d66002f808c50b7518eda82b05846f35, 0xb0d8310e5c4e2f238cc863b1eb30017cd48256100603864a08006a0118a16ea3199558b356002dab35cb091e880297246b3005b42807a048c245a43b0800a1478501b3159800be65, 0x3940c3a5d26a68040041008d4ac6f189d41e27288e4002fa08d86a0118a16ea31db6dc38b0d82e2b3201c92d70b7b083c4e511a8005f31db6c360a7d42a35281bd83aa661000bf6d, 0x318030e8a81824bb2639000be630125cc830afd82c2571c22a06092eca0d4002f8093aa33125cc838b0e1ec0474540c125d9318c005f178debf60b098800023142dd463411a958de, 0x2b80d4e38714a09a08449c8005f31978046b350dcae034b8e250082ea24d4002f808d6a33197ac38793580105d181d92e3d35000be02319a86e62b0e1cd760181c890be828f8bb26, 0x2fd82c563449d9d164b290ecec7b40c8f2430017ec387b013cc60e490241f10350030f0f9c8201e923180004632f1a8c44e321cb0f2668020ba4744978005f011a8c4644b98c9c5e, 0x290ca24bb2c9c914720017cc4645c1a80666a1d1071280420124902a83e730a0b04680fa219ca8d47a4524ecdf195292643000d096bc3b000bf60b158ec9652059dff68251e4e400, 0xb3988005f0110d465e1ba5c68bc262518e385c1ac100e55c245615a03fc84620017cbc023125cc8b83500d4e384e90c1291490201d090985680fb3937c684c63bfc84430017c7117, 0x5994090b91a000be02219ad465e1b80d2eb8310c976c7250d0d472490241e168500c0008070561272003fdb64435000be0221a8c6e97181ac0760b158cbcdf701e4ec6244d92cb68, 0x4750e88620017cbc0221a8c0787b0d8060971a0fdd46535b8d40625c92094fa80a1e08120dc312a051ec907a002f8d30f61b0620a052c698e6d8c0708f146f31000bf87b0d806106, 0x22b206c466b8d0005f1f8be7ed6230d590340017c045e21a8cd603b0e1ec0304b8d07eea1e98972502a18e700e07a4806002f8f404435180f0f61b00c12e5e241328b04811293e19, 0x178d9c44d1a9556c36001586c4e5b8d8005f0180938971a42c5e3d218d5c4561b1396e3d0017c5ec85e8d89ae221800beb90100d389717d7ccaad7fa851e1403c787a002f8bc7e34, 0x21800be360100d5a38c3d86c0303623d0e072d48c7a002f808069c569952e2fafd82c234858f4b036219724e052d21c6c007dc10861403bfe4e5a218011e880296238ff0910c005f, 0x2f8c13a6c1c01e1c620017c6c0201ab4709cc3d86c02f5c13e0c4021bac606c0282e1a5e0017c0403568d87187b0d81382f5c13e0d88c6e33154fa8546a553181b07a059397078bc, 0x93c900e882e16e0b012706544360017c6c0201ab4709cc3d86c04323acc80303623c7a0775834c515278f4005f1b00806ad1c61ec360181b1382f5c13e0c4021bacbc8f310348600, 0x9e0b088611e800042c16000be401b0029d92cf84030eb080029d6dc967c0618103ac5000010a040000108030000106006000100c6c020017d5a9c1b0e2c387b00c0d843238f40aa9, 0xbc0a389248f3c3c3d1d4b64023d4c86b82213cbd9a836729f5020000bf512f000bf5222000bf9d2180248b3448d810eb05c4e1a4f20000be2f17800be381c000be30180006c12, 0x33060c6001b050253c310007aeb05902c0663f98430389b33ca8400017ec261000f5d60b488c19e051c1021b2491c1dbc181e0469e75a0d40b65e2254d66891f854f4400017c7e3f, 0x2fe58ca0008101720b0c198a0cf02c1cc6913704449417f4e89ede1fafc3c644e03c130a0f0003c2d58878000212090000d03c44c60020188c6051c01e464000101d6cf0682c6136, 0x41a68966f004db5224371a00010202e4161ec9cda6e24069a1226e2a14f299567b90ca0583c3423997f660d560701b093635a596d875b5da03c002fd9cea002fd88d8002fe5cd400, 0x948901a20371a00010202e4161ed41bca136340343c000c140cc50000403da8202e416cf02c1cc69108d05fd3e34062b14f331baa0241597a751158abcde442786536de804042a5b, 0x2833c0a6331800317901de0d0000f02c21077301434cf2812a6c242a278800001068340005848d01e000403c1000101720b0f048d01e001a0306f37034292d340005824969bc0136, 0x16800201c05a451003a799aa0482f112a65867848583da04f1f0e71f8698caf11cec1e0a324b85a1e00040161e201a0c691370443824a0b9de02b0d2bc16000107038000f02c1b36, 0x9db12663316af1bc4d27bb8c6002f8dc6e000f040380b090b0c5409e3e1ce3f0d3195e239db105b2e744241470490980c646582138561eb91b04a200009a335e0f4002d320541e92, 0x1b92892c672375021f320581ede9d9543c002fd10de002fd0cc6000f040380b33102180503c8e4e581c0de0102630695e9825125c8dd318ae66252a991bc0e0b24880006339d9623, 0xbcd828c61a3d22924086014ec072e22080004caa0354aa5c02034c25d35c07600048413c20000801e090b0413c0f00020400198cdf45b018439000d5e2f3020f02e1805038e24e98, 0x3150278e67c0fc42c68c4ed8a7632250f40e4e248aa167480408ca0080002da18939760100131a8e42d8ec02ba00800be01008001272491e800f9669dcec000f02c2063019bef145, 0xd00532a5310a8530c9a4740a382c0864f00760dc98c61313cc8de3d0040002150a80001840403c4057069606e05c69cc0510c62760406248c4000807880ae0d2c0dc660581e1812, 0x8781610094300a264caa2461a2c10201019a13096116e245241309002189991c9c70581bc0202c62612db8e42b3785a694d1c8ba77200000e5c372200626000781610201995cb0, 0x6526551239386870581bb15e90080b18984b720c5765d4d094c80e40248130a0b139bc14101b84a0027939de4e00050dc03ca08327a059e98c5a2d21a4ec002fe8cd2002fe94c400, 0xd06a2c9a1d16a4d3a43169b4e421501526374e0bec1633601400287588351a90f85de60500040034eb680c02000802c3c010969ced0c028984aa820068020005cec24010f0400a26, 0xcd657379c32880860bcc8e0219867cde6c6a2a090fe0c4023024a02695570ff1f81400201385dfe12000a33238cc33cd452b05a8d968b19d6ca10000a0c39eb002c0028009e1d620, 0x49231090225a64b7280241c0421790780002110080028009e00b4f33540605e2226ea638678db5158ad6aab80baeeb055add884361af02800bfae08000bfab0580050013c0143193, 0x8bddae490f000508d40924440014004f0051b2cc7066180795caf164f27cf50886d229246a1602494c16650068409046f10f00050013c19860051b2cc702a9e4f5e82c372c02619, 0x18a45248d031664c26004e26c0a188000586130005050185e4cc25000a1cab3280e19e22000a00b78009e06da072acc3d7ad15f0d360bf690d97f3158f01a6b360f4e75c25a4f222, 0xb0092744f6f218810080ad0363a5348cb640003ac04249d0c41e1674d06601915ac48000141c11a191880050013c0780b78758959e3830d804579bddf6ff81c16130a2657290490e, 0xf0000c3b3d8780028009e00b780f3ac4425678e0c360130629f502f111f959add7404405829486310cc16045b934900805000e201015a16c75242180050eb01060f17812b3c7061, 0x4204e3b080609808393e0980127890dc107d1300050053419834ae0e0903c50243b44a001401434ae0e39c58af15d056a016796930a42c0e1110224a1423078d8283d278a0dc127d, 0xa7d40bc4480412a6472bb544c0014014d14f33540bc441289891532c33c56ae0e09058e712800042a730ac002812814d0018040438ae372c004ec732d0a02a14b3e825c4ca949638, 0x44408b325032481537acd6c72006789402397a8d810d58c8bcac7d4283c72001409402373eb181e084902000281c8dcaeb83b83c10921c8004a016ac645e472b1dd0a0f1c8005066, 0x2c0e201020f16930494288c801e000967601054de24088983c9e862000050ae0e19a9f502f112a6a4801687600140155c1c57d74cd4fa81788825678b1ce239dc5c4c39a9bf148f5, 0xac8200028330786025572bc0a1c2440094982d43058e711b11eb022cc6250880082232393e83e2c923e24d3e0627b2e3b1e770f4822d6c020003f398e4002802ab838af33004723b, 0x8040438a52e16e19269245c6c04491f03c3f178f99c0400094027d630383c001419a9f502f1104a05aeab95e1c0f122008881129305a2cc3251181639dea23043f24a064902a6f5b, 0xa00a080d096182a730267621051c0120014094cc041cc306cc6009f40a080d0a9cd84c1079f29205460129c279570284245e2ff7bbe8240028028203466a7d40bc4412806a6b3, 0xd6eb0080014024080504068025880405e81c2e1b9609914930973f9f2102623000a0080504068cc25008e412581c402027d63070b8b04c93096847207a76218b159ccaa151c9bc09, 0x319be8b78bcd80c36e04026e573ba5d6ec0b3658ecc75b49e5aef7248400087bb82c005fb8024005fb78200028128169e66a817888080d01013a811c3055b17a6c13758d7ea8200b, 0xa00a1a128101620861693003319be8a8a409242000140140803319be8b60309b2c76e045e2f209b9682e766d15d0ea69bada749763c98817a6d3840228a409241600140140803, 0x9a804014aa5d301400140140803319be8b60308941620860e0021a2d260941011a22044970b89ba118382a76535ab9c667b0987a36370349c020002894080b10430b41a0e1715023, 0x259a9c210002851e1403c201600020140e063c0e07524050000228478140001142400800140144a043180cdf78a2de6c14630d1e914905882180180404385c4c92dc14d052c83e27, 0x88e8f0b906861e0e705ce21c512904caee47ea709a0b0048e4e570880050013a21c20381d48c2000008100a283680cce785c834300b8464f35389b4382795cd944a5997eb70cb98, 0x15c21cd360986282fd14ac1621b05800703a9185c0028009d10e100502e0817088e82200029e1720d013c02e001400cb14f3354ea0442f0400001140100a74439b4ce03050420817, 0x2804500b3c2e41a25678ac286d0c0825427000a002509b008a467128000228059d03ccf180c8fc23000d884110f0000a049e4f42611000a00204029d10e0b0802822173c2e41a02, 0x5907058f501800162800868da6886080066337d1592600f4658c37108005005020050e0b1189c074f331b6a0482f33c4c44158a8395308b99603910b1a760c074e1164f2bb541600, 0x1283418789b8c0a47e018000a210f1e01a1408844002800844406d1500a5a11000045011950a8306d0880172eb0f08400011b078226015078000b008a0346d019a2f10cbc880421f, 0x814330803828f0601e00980190000416040280c180d121e070233000a6ec10c2c14a19030f1fd09638a680450c800060a0b88c000b008a03468368500004028045003108459e50, 0xc84e82259d4d8306627b7846070d8382d2e380a436000281050183353ea05e22095bc140c84db8fda09ac5cb05886c3ab53b9187f584dbf044376434c661b0002c62860b08c0003, 0xc84e82fd01180da670505c31793c64f357806e5736259b43a706509370a39938e60d4810b3fdbc4d0100006040285032130106c480d061e213371c01830a5010000a03020a00414, 0x308e0ce4a30168145c0339d6b020992682dc8db84823364018000b1400c0a04008084210bc068db79b70201371b0184705a8449c263799b183e0e388280014010080028008140604, 0x39720449428282a0f9a828000414014060105808421a33928205c81125c807bc1b6f36e04026e360308e00c0c621f50c35050000228018100a0b0108421780d1b6f36e04026e360, 0x1806100500004110300006040282c500101084201a2d5baf06d33822f209b8d80c23803032760a5449c383781318921f409c41e02000040a03058100406064ce76210d19c9410, 0x702966140004004126304800060a04800020f0080010068443e10000342379088001428bc044000f062c8200003008140e0e0b1ea0f000340420070001828009b41a000302c340c, 0x40a2e208000202209040002a0d04020000a145b82a000a82c0249060001801338040014054082a0007818065c0a0001e0c0a2a01e000302c065a0a00028108584000120a0dc2800, 0x8020080d0c010003c06050380c00010581894010004004121a0080010040102c04000101d3f0200012050204c08000a03814f5048001808142041000]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 1581345 255136 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 402 46 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 255136 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1526560) = true := by decide
private def ptags_2 : List Nat := [0x5a4910005aa7100002306300013063, 0x5e931000569310005ed210005aa910, 0x45a618004586180045661800454618, 0x454818004606180045e6180045c618, 0x45c8180045a8180045881800456818, 0x45691800454918004608180045e818, 0x45e9180045c9180045a91800458918, 0x460b180045ea1800456a1800460918, 0x45ee180045ed1800460c180045ac18, 0x454520005e9318005ed21800460e18, 0x45c5200045a5200045852000456520, 0x45672000454720004605200045e520, 0x45c720003dc7200045a72000458720, 0x45692000454920004607200045e720, 0x45e9200045c9200045a92000458920, 0x460b200045ea2000456a2000460920, 0x45ee200045ed2000460c200045ac20, 0x458628004566280045462800460e20, 0x4606280045e6280045c6280045a628, 0x45a828004588280045682800454828, 0x456a28004608280045e8280045c828, 0x460c280045ac2800460b280045ea28, 0x5ed22800460e280045ee280045ed28, 0x4587300045673000454730005e9328, 0x4607300045e7300045c7300045a730, 0x45ac3000460b300045ea3000456a30, 0x456a3800460e300045ed3000460c30, 0x460c380045ac3800460b380045ea38, 0x5ed23800460e380045ee380045ed38, 0x45ea4000456a40005e933800569338, 0x45ed4000460c400045ac4000460b40, 0x45ea4800456a4800460e400045ee40, 0x45ed4800460c480045ac4800460b48, 0x5e93480056934800460e480045ee48, 0x569350005ed250005a4f50005a4b50, 0x5ed260005e935800569358005e9350, 0x5aaf70005e9368005ed268005e9360, 0x5ed278005e937000569370005ed270, 0x569380005ed280005e937800569378, 0x9ca22010bc4a2010bc46201005e9380, 0xb5222010b4e22010aca22010a4a2201, 0xb4e23010a4a230109ca23010bd62201, 0xb4e25010a4a250109ca25010b522301, 0xb5227010b4e27010aca27010b522501, 0xb5229010b4e29010aca29010bd62701, 0x835441907354419073144190bd62901, 0x628e5190735641907b1641907316419, 0x62ce5190828e5190728e51906a8e519, 0x730e51907ace519072ce51906ace519, 0x83ce5190834e5190734e51907b0e519, 0x7316519083545190735451907314519, 0x8354719073147190735651907b16519, 0x62906210735671907b1671907316719, 0x6ad0621062d06210829062106a90621, 0x7b106210731062107ad0621072d0621, 0x7314621083d06210835062107350621, 0x73148210735662107b1662108354621, 0x7b16821073168210835482107354821, 0x62d2729082927290629272907356821, 0x731272907ad2729072d272906ad2729, 0x7314729083d27290835272907b12729, 0x735672907b167290835472907354729, 0x7316929083549290735492907314929, 0x8292831062928310735692907b16929, 0x7ad2831072d283106ad2831062d2831, 0x83d28310735283107b1283107312831, 0x7b169310835493107b1683107314831, 0x62d28390829283906a9283906292839, 0x7b1283907ad2839072d283906ad2839, 0x835483907314839083d283908352839, 0x73569390735683907b1683907316839, 0x735694107b169410835494107314941, 0x6b9820004b9820006b9020004b902, 0x6bb020004bb020006ba020004ba02, 0x64b8a0006db8200064b820004c382, 0x65392000543920006db8a0006538a, 0x543a20004c3a20006539a0005439a, 0x4bb2a0006dba2000653a200064ba2, 0x543aa0004c3aa0006bb2a00053b2a, 0x6dbaa000653aa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0xc000000040006dbb2000653b2, 0x540000003c0000003400000024, 0x994000005540000011400000064, 0x100400000ffc00000ff400000dd4, 0x10440000102c0000101c00001014, 0x1084000010740000105c00001054, 0x13240000121400001104]
private def c_2_0 : List Nat := [0x4d4fe44009e4ee7a99908028342a1a712600af245240046caa528b9248d273298a492200afa311b2b46802be8c46002ba90afa311b2b48002bb299524116900048a429197cc12090, 0x97238015bad26c00934da4c009c4da6c015991236532a4da2d36009449d3b45a126d36004854abd53ac556af220048a469c4ed19380090d16729b9d261353e9180243449c26e7498, 0x2e0029e08038193ead56174ba00a78200e064faa9565d4d8011ea05081c0e0052a880c8f0028d4807042941000a92251c0048249268d954a6a956abd61375c44a391200964b51c8f, 0x58ab8e8af581d8e8002e09e945d000184c27a489c0006135204e000351c4c00a70200e0613018009e2e89d52a713098014e0401c0c9e542984c5d0053c100703170b8004fa6cba5c, 0x671113a9e0014494db4e801204805981809c00039369b0018c96c34d80257263b2312f254600269364a9d80003499b8ea002e80d26643a002a074018200600a823c06af581d40600, 0xa035bb1b229e5bca200241369ca3d22934ba6535228d954a5168c2ba793ea0619c8e2f850801202a279485adc50001202a278b13a9f002412257a38a89e8d954a5168c0a89046dc, 0x51a9084316f9e4f71a5100148dc520012093a38489e7b669485adf5d101480048a36552945a30e4717c28c009049a868f48a4d2e994d48a36552945a3186cd391c442c169924a02b, 0x46caa528b4653542a21208d46a460b4c9250158d0c4dd5d9f880de48801206f38bdd480048a36552945a30b4596728c00934826d3947a4526974ca6a451b2a94a2d18a2291685a59, 0x438211e07028116404002cd688843ad50e0001a41267054800069238aa00026018d54e00019b54c00019740c5c4da9400032e818b89c51000065c0317522a10024e8f48a4d2e9891, 0x1810714aa5d329adc71220ca7f3c3fd100049828ce5f48a2000060224032870001c0c9009020000701d340e0003970bb4c03800ba5c13d2c0e00020180a0500241d8c00c8140151, 0x4901cf87c0017120922bab000902e09854ab0001cb89027aa8008e3ab0d4e7450a994aa254b340a0843a4522002e23d220013a404c030252a974ca6a20627f86ba89a8f0009c4c06, 0x24d200440a0dfab2000112681588000c04498756000022412683578011c743aa8544a561a994ea848aa956ac6e304f8ad0d439daae48800087f570000806490683400039e15a00, 0x459e00007369b40003021b4fe78869b400031324062db001711088002395eb058ac966ac24321506363c3034b476ad4005d0197d68002e80cc66300174b89024120005c4824cb0b3, 0x3240170e002ac90e27c0004c031822000a85a9b566ac79304346d00288c6a7473341087833f510db369e1428c458503705368000c040d86c00060385028002ea4cd68b00236532a, 0x485c20ff478000e5d0300c082649a40b80b91064448f1a8f190f12c23c005d03099205c0201ea4190902dc42a47bf602803bc351e004801808150948a440048018321c83488005d, 0x29c94005c2ea4c99240024c0e5c79c58a723002394e6336ad110f866c381087479e118140686e0a6d001740c0d06801262649240065d020180e19090881621a91b0dc5f1823cded0, 0x49212500013010783c002d4dac379c8e492559c98f8cd870210ef193c5474de3523cf08c0a034370536800ba92351a8009202098743a0000d209237c9c00262e24c5d26001700e93, 0x2e998cc00019b262000220260003c2325e00438221c140686e0b2e002451cb355cb150c36422044ba968000c9049888440059aad58f2582c58eed95a21752c002400c9210cac0004, 0x368f2512d66cae1c220421e5d2f9819987385334012107f9b400070304020002e81812090000d24a49c0010e0887239688847cc4ccff994d1aeea6d998005c039366800039de6400, 0x9183d4cd0a20000c5d4983c1e0003a41267ba18020cafa0c8db8a7a10000826480e682000307e7a00031741d3c00018081c9d8000e060ace800064908e7200030904800489b4da00, 0x603489e158d51c00903788caec1a28000f22a20011d4498d168448a32ca11230b2a1a142000180e930b058005d4824cd34600239554359422460f543428a004728a84aaa1aca7108, 0x17124592c8011c6d124e6753b9e4be7b42549d54544602a956586e29cc8002e13cb00013a480c900224c074a4e26e974ca6b0e441c0a93cb09ea2c1aa547419e5e7083213c0090, 0x1c4c5c501bc00064809806920201d265d2e26d38210906582dc831bce24236a11011a40becf24c6f8480090150c472ec36800b8552a800b8072914800262e0b45a002e174964b, 0x1d267942000c8521692cb28e124e6772f2acf500b4444c4d2f85eb6e82a85e45010240000d205d03a4c08261817dc4da349e5bf081e9a40055290b4965947289821237c9d8080, 0x18d28400480992642210004c904910628002e168b40016a39684b443e0ab314f2e9b7415e3a82ea0000100c170b800a44b472205ab46d4381087714193cdb4f0011d3098cca1a9e, 0x1740c92060300024321485a4b471d568886d3e108a097968280d0dcb975142136e82df783f28d42a3ac60ae38b1e8c3288ab7c005d01a48c2610024920073d1e800033951c0026, 0x53aa1b8c19d06a5a2400238c859258b4a4246fa88dea12aa00241a6049db6ed5d41424000209871050019096df511bcb28e50cbd16140dcb9812760830261a83a840007032482613, 0x4da7186230a871df222b93d48f760b4ce04915940c9063dc59023da9378026b1a145ba4f0009c069248011274aa5d329a8241bce2a5332001249067330ae570029544aa55ab0de58, 0x138184c034924d2004279c46b4aa5d329a9b4e08c2a1c91305a6c0281c8e0316e1ec02387ea090715008004c0449a0471087119c7000a900402001381924900224c0626a552e994d, 0x83fc4e002e13c70001209d802700295448e54c9c4eac378e0b0c15386a58270024806062e51470000096500270d09c00db93a3982ed9cc159aba1689c00126680402002e0040200, 0x30904657162ed724112000b8901333454ba5c9104800090904f2f1c4ad98012d004002797890244f1c4e28ed31c000b8a32780048a5510484f2b110210f44402447138533401217, 0x70ccd2351fc8c7a1d5c10c1c004900d2026021712607208a862395dbf5e2bc678cd027f26b6a1e79198011d31258b4a455504ee7a695e36c7000470051012121684e0013241245c, 0x58011c01440482a1c070380024074bc1c000aaad668e00a20ea12072e94e3c5abcc1c002412cde1c0000424cc13cbc70cd0705400072e80d2604032484c8e360c0be6e11854381f, 0x2d8700092032419ccc10864005d49899245c038b8a64c15941bc1500019249001810b8260c8851e7846224600b208a862bb1a0ec58f0058000c902e80d242605884be307110c88bb, 0x470741c0b258b4a4da0f8004c5c14874005c4995824002e01c9c0e00170ba47058002401074ac164f4f004000e438891c013a84816639e1a990b30a864392f334c15cfd05800b893, 0x47004161d8703810d78a08a56123e360c221639d4492f9709da6240000d2673138011c0b0ec381c086bc50f8d810a1e02229584846ae56b2dfe0912000b85411800b85d491244200, 0x90021f4707424291532174b01e3cc5200120043e8e0e848c73c14b21602a79ae8782d002adb6c5150015275690a400010fa383a120702e1c220435db6248518e791a641d44800, 0x1851c631b639d4480012238021d14a9d75140702c5ada3e360420c540968ebb630b0620013170582c000192625128000e7d18000488e0087452a75d505b60b16be046a65e3a82e2e, 0x2e248a01f001740c0a0500008060c060000603844220047004160e090743e2d124ea76da8229d62f3549d0eb088d50c0200168911c010e8481c0b14a9d50ba6d450f8d8060845d2f, 0x221460002ea412468170000c9310080008e0086014119d4ee7904168011c010c02823041e4a1b41d440915029120011c010c028232730c6a047a148011c010c04622ed0f8900007, 0x492086600470041411108adb031001704c92158ac0024291f05a8e008601420088f25102308b81821889d510c77c38a4adba0c0410c5184bd5aa68c0c0008e09004301c183f06000, 0x504462348118441113a88000243e0d51c011031d6638100006024291f11c010c49424fd590ce2a3800238021805044181a810d40030121f11c010c028223a19b62182e1a0000890, 0x8c7e26af3ac8c6200121f0f48e0086022339447c6000101a8966347004300a08c0875286c07510ef120011c010c02822243e14860200ea21dea8888ce18fd2408000243e2380218, 0xd4804020023802111018c487a3e0c0623c153a1102d1480400240f880966347004301d443bddb2816800487a1012cc62d47004300a08d045501870a800243e1e8404b31a380218, 0x9527588080002a00804002000cdd29369aa58020012006800100080489812000ec979accd2a2a00234522900080492995228520000c84480000cfa7e2010000029a4cd004000, 0x1b8d00026018bc5e002e99462002ea4cce300000404b309071f81b1507a570e808299c210a8b4000214b3192060f0000c1e0300053259209268286b0a8005d2e1185000131705024, 0x2e80d20601c800042916c04600b5a0286310938e0741a608843e351a80222ed0f8e00002148b6570e1140460b418c424ec7108ac3e351b80052e16f0905e340b2fdfe101a8004c04, 0x178d1d63c0009926451b8012626200d400260224c7a2e00008522d1b8d491461c8ba20b4988f07e2d000a578ea0b8fc0029124d050e16b0ac643a0b31e04131e0000626490c86400, 0x852b95b0185a00100b44000008a4042d931085c351b8f478e7874b8830105ad0143161380862d00174066221800b807289040001010a64c42170dc78e70a2e56c061e8005224, 0x98bd486002e970944900008144723800047aa18c016b46f18442c12380002023d50c280d0dc82063a0d0c016b405378c221609180002009e81126210b86a371e0b4281b74c807444, 0x90128860001080887aa190c181a6f408604300004522022118f5432390c943b1e2ddcc10218004c041d8ec000449a18940021c0c86000080852203d50d54494590df8de8908cc221, 0x8815408221182e120e0a83c1700004522022118f5435502086412385c943c7304268c90b80004297e08d92f90b85c0002158c874f288ac168c7810308e0000880f443158c874f2, 0x100552751388028468c8800029008084e755485e8287688280ccf17ad8583b623b954480eb5c40000080840085505d522a3a89c8cec6202c3a2c24905b2170009806931b0a80002, 0x7749c161d6235c903b0001d267e218000217a0a1c7c3ba14487c00010a5ce3e5b390203e000987c3e000080217a08cc280d0d91a41030f82d680a7f28858361b0000e5c2ea746c00, 0x1f10c823b0e8e064610f2d88c060991c0c002e15c8e0003975264623002a4de7319cef0223000528757890781e598780002a0a1d5e120e8f05a1d00004043e2085e8287198ee851c, 0x30875bc3c9201800293d50e2a46308740002008d84017a081968886b920721d208780c00008a6828757870583c722d8201e000068287625083a2d0f0740001010a46c200bd050e33, 0x10066526210a85c371e075c87a728ac643a790740002008dc6a420883828415ccac2ece1587400260b85c0093229017617000082e87030a86a441e8180017578cc4006a19ea2a32, 0x34c8220e549d61a0519abd66ac7d8800029010183b3208a101c08551e83ce6120bc6820549d5801e000a40532424621f27578fc4000010a40d324203856321d3b4eb318c0780029, 0x10a4401e034c8220e124c406a26a00c0004019704c6d01800ba032f0900002008a43c06992101c24178d0410f57ac0951d8690473277e3fe30b35602426cb1000052021a0bc481e, 0x16125c62600008021107065e80da138c4c00010a402200f0183b3208a101cb355ab090076a0a012f65f8c844257311c26220001c4c5c2ea7c0e001480840060ecc9082b0fb980800, 0x140240e145f00c00021480408200f0183b3208a101c22098a1ad4645c2428410c81000021488840060ecc908268c3d827245eb581213000080c110749c646102ad11026130000226, 0x86c5d0e146781c0001010a44e7554cc821340346410aa5e018002900cd0201420af80c001480c04ae028000602588100002148040c0e42046641d0f0800604549d0ea2702b594517, 0x18083009000a4080587d0e4a3c758a00e396db500e0002014020687c947843a1c362f41a13900e000201402a93a09c0c078050c87170300052a9140240e08552f00e00028044ea9, 0x8f49c741a60b5442080004c0a066a3fe821400018522f030000c291204c00061480a6207000180e06000a40f340981c000500824040475acc241c0886436f97d0cc2600108542200, 0x500004290082862b97003414000180a0a03000100a0600845f63a0d32c4aca5b8b024000102402055984838110c86df2fa198440002148100a070484c0c239a28828085550cf4c0, 0x6b00c00020b8941600020140e090304c040305045aa7a0fbec66ff8751944e1070f40600010a6641009084561f0502800010300c12020384c08056c0c0170b70a8834421b85c152e, 0x89c060001aa40c000250c0a00020090802000100a1303021ac040002014080000c54050000ce804000200603000100a11018ac74fb0180012010304c14110198418216383c2c0b, 0x80a070300c0319008000801218040003]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 1526560 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 421 43 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1526560 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1690400) = true := by decide
private def ptags_3 : List Nat := [0xc02d28b0c01728b0c00f28b1c02d18b, 0x1402d48b1403348b1c01728b1c00f28b, 0x526710005e4710005a4710005e2710, 0x5e2810005aa7100056871000566710, 0x56681000526810005e4810005a4810, 0x5a4910005e2910005aa81000568810, 0x5689100056691000526910005e4910, 0x5ed51000569310005ed210005aa910, 0x526618005e4618005a4618005e2618, 0x5ea618005aa6180056861800566618, 0x56881800566818005e4818005e2818, 0x5e4918005a4918005e2918005ea818, 0x5aa918005689180056691800526918, 0x569318005ed218005ec918005ea918, 0x5e4520005a4520005e2520005ed518, 0x5aa520005685200056652000526520, 0x5687200056672000526720005e2720, 0x5e4920005a4920005e2920005aa720, 0x5aa920005689200056692000526920, 0x5e2628005ed52000569320005ea920, 0x56662800526628005e4628005a4628, 0x5e4828005e2828005aa62800568628, 0x5aa828005688280056682800526828, 0x569328005ed228005ec828005ea828, 0x5e4730005a4730005e2730005ed528, 0x5aa730005687300056673000526730, 0x5ed53000569330005ed230005ea730, 0x5ed54000569340005ed53800569338, 0x8906201005ed54800569348005ed248, 0xb9062010b1062010a90620109106201, 0xb9462010b1462010a94620108946201, 0xbd062010ac862010b4462010ac46201, 0xbcc82010b9882010b1882010a988201, 0xac4a2010a44a20109c4a2010bd08201, 0x9c4c2010bd0a2010bcca2010b44a201, 0xbccc2010b44c2010ac4c2010a44c201, 0xaca22010a4a220109ca22010bd0c201, 0xac8830109c883010b5222010b4e2201, 0x99ca301091ca3010bd083010bcc8301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010bcca3010b4ca301, 0xa48e30109c8e3010b44e3010ac4e301, 0xb50e3010bcce3010b4ce3010ac8e301, 0xb4e23010aca23010a4a230109ca2301, 0xaa0c40109a0c4010920c4010b522301, 0xb4cc40109c8c4010ba0c4010b20c401, 0x9c904010bd0c4010b50c4010bccc401, 0xb5104010b4d04010ac904010a490401, 0xb24e5010aa4e5010924e5010bd10401, 0xac8e5010a48e50109c8e5010ba4e501, 0xbd0e5010b50e5010bcce5010b4ce501, 0xb4d25010ac925010b4525010ac52501, 0x9ca25010bd125010b5125010bcd2501, 0x92506010b5225010b4e25010aca2501, 0x94506010ba506010b2506010aa50601, 0xb4d06010ac906010a49060109c90601, 0xac526010bd106010b5106010bcd0601, 0xbd126010bcd26010ac926010b452601, 0xb4e26010aca26010a4a260109ca2601, 0xb2507010aa50701092507010b522601, 0xac907010a49070109c907010ba50701, 0xbd107010b5107010bcd07010b4d0701, 0xbcd27010b4d27010ac927010a492701, 0xa4a270109ca27010bd127010b512701, 0xb4d28010ac928010a4928010aca2701, 0xaca28010a4a280109ca28010b512801, 0xb4e29010aca29010a4a290109ca2901, 0x240000000c000000040b522901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x204000001f4000001dc000001d4, 0x564000005540000033400000224, 0x5a400000594000005740000056c, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0xadc00000ac400000abc00000ab4, 0xde400000dd400000bb400000aec, 0xe2400000e0c00000df400000dec, 0xe8c00000e6c00000e5c00000e3c, 0xefc00000ef400000e94]
private def c_3_0 : List Nat := [0xdd60b11c294833241989d2ea1229400a65283d4a00419e047320048960b13e8e21c00582b46eb00042a8edb14c2c003017426140084c2a167284801d2ea759add600874c8e874, 0x3a08d5f0f884445c3584b95c8cd389599ce90053dca8f0c39400b06e2c55e38578006e3957b70007475d168c3711c2cfd0e3c88264a5530c08d09118018af11d0a8af3241b70a0a6, 0xe046afa2d1a8e2975a49d2db78990d4285423dd8ed32c2e1600858603afa773641e1115bd616006d0442cd97a0c81efb8580124930fa48002357d168d4714a39282874b6dd400, 0x3c406506a19085321a2d68150b3dd0c0084b95ca0011abe8b46a38a5d6ea4942dd2db78990d42853a3dd8ed32aa1f2186d0442cd97a0cc1efd14001f2ee19845b2fa1603deef9, 0x43000502357d168d4714a19b6b617425c84826a609a003a515242811abe1f1088cd26b46a38a5d66a47bb1dae5100b9e2413226d525207a194e24540390e852991114b40a059ea86, 0x763b4d628003ae8b4611abe8e2914134fe8e4336de269322a446001408d5f45a351c52eb491350cdb789a4c8a926800e82357c3e2111a2cd26b369bbac5d099cb94e33a674f0a33d, 0x3e1e074eb28985aa8e001d0464d3f880f8781d359a85f430009b454aa583e7f0008dd74547250506a26c44c81e349f8fa2726800e90f881a400743e20c746400220acd66b9809a00, 0x3e1e075450fa1dac604e83c1ac40eb642c147a8a00074a29343e8d119fc407c3c0e90e809a4d48279493ac50262a9acd4d54e97c1e6706b11561884919cefe00804007411934fe20, 0xa781ec30e86d9ce723004007400d149a1f4688cfe203e1e07487404d26a41759a844281c2ac1a8e6b14cc0c30e86d9ce7230040023269fc407c758a0a261500a0007411934fe20, 0x6a8f2331b8ec7e400166b0c8c0f78b10b01890bb802003a3ad0d4500a30464d3f880f8781d35ca6ed352343a1c673a08c01001d10c23269fc407c3c0e9d7450fa1d1a53303b0d48e, 0x1e000027499d10f3349ad028342a19f0462e20b145000419e04223001d0464d3f880f8781d004c25f6a8040074435168c23269fc407c3c0e8f3479a4d4d3138ac5e3041493adae60, 0xa0d0a87369bce2753b4aa583e949ecf87861350a016629fad824b228a0880815f1d8e02d3fa904c2c7121800552db88fe003a1048cc5350013ec51713401336aa20be28102552c1f, 0x438021f108888c42416dd229229a552e9b4c11800e83a1d000022343000f8642819000012814000013a4ce69403cd126b41a150c7861141350c200f25078003a00667443ccd26b40, 0x91c911a00101f0f8003a004f94fa82324f519348e49253e000e80120989068c001d0f8236e2be1ca53e000e87c118b846000f5201220000803c940f000c886170e90ec543800e823, 0x7984d36a847a08a2566fa04e02c5faa4868f00004e83c3088cf88e209896c094aa583e940910076be3b0b11e00a42552c1f4a02dff000623800013a2324f48a4c9a4a8d11d284600, 0x4e88f1e184467c47104c4b604a552c1f4a048160c79bb833198d47130c73016da2f40d1b9fa47179dd30001dc7904514c00002741e184f823470252c95209896c1f4a048160c, 0x502fe56f4961ba5cfd978698ee76a19876df411451e00009d07861119f11c41312d812954b07d28125914504da201c17cd4003cd8f302daf1e8be21b1c010c868697e002d8b148a0, 0x470252a960fa501641312d824ee0cba1a6553037d02c6289010498001d0023c3088cf88e04a552c1f4a02c82625b049dc19063cc270647a6231178a448d27e3ea346e2f92c9a5129, 0xfa50240b47bc826ee0ca80e05a68a70342b829d85e403ba7000013a23c7861119f11c094aa583e9405904c4b6093b832f43726034fb73b445e543ba0480a000004e88f1e184467c, 0x5849dc194e26d1e980d39da2546fa04a2404110000013a0f0c2233e23812954b07d280b47a714e41312d824f209bcce02b3b2a488406023c00013a0f0c27c11a3812964a904c4b6, 0x42a2cc03f45329680d2b3bdb41d4c0013e7c479f0010e6e23c000162a7c9a2184d3ce2948643432726c9517e9145954f80045240a854001d002611e1f0468e04904c4954b2d83e94, 0x494321a1939364a8bf48a2caa3e001d0c2403e3153f2257b7124303f4243c469936022980fa2908601f331680e2b3bdb41d1f000e922309013edc3f1f124c5578c212460f4c9b011, 0xa41138000a8720a98000047c5c309018a9f1e1a49a218544a134fad5422871add462ef06d0a630b6241d6371d2a26c14954b2fcaa008f144a8000098480c54f9f07c4d10c269e71, 0x1d14c56000064e55001d24c42001d24a40001d0c2404fb147c5c2ac895e8f6e0c1247e848788d326c0a9381d73158fecc4587c2a8a42304b4427b0f800f007829f49845981141b, 0x1500078641f4259e5f4f9a8b80b5b3b8246100004c45c000f2448d20108aa3e57a3db8920f9f8301e0ec25185661b3c8c0f0717d0732663dd14d873164546c7b380cc2a001d08c46, 0x498603d09461915e8f2b0748cc367a0e64850797dcc8b362d4766206a11140402000e8040200194f51e9656ee235988003c9123480422a8f854640f254fc1f4a1e8686117ab95a38, 0x308007862048403c950fa507c7338b3e125f268b91c610b8012c1e080029e090b8240148a702420f1048010c3a119358b093898800018a1540001890a8003e1e4891a40211545496, 0x550bc0a001c0ad34d922094cebe73ae5d00502800e8050280068772393232be538ac9800048403c950fa50168e77104b8125b1a80074209040009080792a1f4a135e2570941a0e13, 0xb8f87862048403c950f9e9286915154c20b471aa2c412e45d6d18148480af2063ccd89b540e058993fbd08666409fc00dd70144fe0017c64ee47360003e7a09bcc184c619b80aa7, 0xadd46a51742462a885ab55c98c57895c080004878d8104a87cf49405904b9585b04ab29309bcd7a0c2629d862b222f89800792f018f3540b1e8be21a4c0074aaa140074a9a100004, 0x424b256a053108808d148152647411dca2276f814015095559408553108808da955108840000650a60000652a000315e25e3f8007c3c021a45455310243c104a87d28173fc26b550, 0xbb3d1e5f4f814003e048403c950f9e928041e1c4fe8e209716c12384200b188b95454693f0bd5cad1c0140009080792a1f4a010e27f4717082b6091c2100b1f1e8786c264b53757, 0x3221e44dc029f80a001e19212041f4891eaf583700a925895870464ecc81ed8780440a003a2940a001e0100a6431372448f3f059241d088620604000107c090f0412a1f029a8fe73, 0x190ae083200024201e4a87d1e693085c548e6d95453161080002210b8021205049a83c104a87c2e4d4fa3c0a0002824201e4a87d28041e140be3a5b308bc1278369b0630b802123c, 0x1c26876d95a11096fd1d8004ae75c925d0fd338ec0009080792a1f4a014328e2e36c2441058f008bf108f8f4f06d1b986f464145643b3b89d02324c9380cc08204c0c003a0180c00, 0x1e02420040f2557e050fa5032211f1e8168e2e105b612031c1e86e1d9787a06002647a406c899d0bb24bedce661e80080337e900001f063ece44a74204ce400028932a44d0f47a00, 0x1d8f5f0e35e99c88811e801645937b317cd93699c9e4412ae94eaa038f400010381c00f65e19886811d800acc5578e90c210001478090f0412a1f4a0640cf162848af068384c0c00, 0xf8083c031904205182bc5d0c869c9874fad56c5286240e97e8a1e83998f80a9657cf65e10c7a001e018c805108c15e1748218748a1f0105d0c869c9874fad56c5350a8920f439, 0x869c9874fad56c5350a8a18903a0b8f5169120109940d369e9f039039ac76d93781c006d59384debe6c93c86265c2a1580703800a6e12cbe17a6722365021421001228b45240a640, 0x1d20c0a001e018c8050208460af1753c0e954b2fc08000381478063208460af431205d4fad56ea151348a8ab178c46e3a7502045e0da051513607000f8083c031904205182bc5d0c, 0x4a02d1c5c20ad824137903150a97a0b04c000282420204a87d288e2e1056c128341c26230001519339a08c0a003a4d446004aa583e07004ce9e0943cc40c001e0180805020004650, 0x79030f66a54098dcc4658a876931a11db2821389800040282420204a87d288e2e1056c1205bc8186e65a2446573e9e8ec29300fc86a25dacc483b000b0b67a150000a09080812a1f, 0x3d30d48330c800080510238b8415b02512232b8412a1f4a048166a0c9ec26261b8bd886e7a1c1b50411069bae86994cb6a23d30c6426000100a09080812a1f4a238b8415b0481613, 0x7922446573d8e4702b52269e844372057cc9128097202001d00402000100a09080812a1f4a238b8415b048162679831e4891195cd4193d8dc5ec4373d0e0da8288834de73b44b453, 0x100a091004112954707c825c4a2d8161211899e60c0ca6d4e023e9e8eca914910dcbb5ea69922401ae404003a00c0600020141210102543e9405a38b8415b0484cf3060654e9b, 0x4480c720b3d0240600011f0a03a41ad812574a420240900018080244a592a073d8e51e7a02b149a365f82c00501d1756c05000100c0203a5112964a9913e501d2d824578341c2603, 0x227d8a9e620d8180002008f40c30358125b02b153eca478ba154fad2a6b66d14be0120002008f4d7048158a9f6623c5d0aa7d6ab629549b594f62d030000303078160002018f607, 0x6806c00020227d8a0954c286e30911eddcfa49078221d4e08000501d20c340002359ae600c8000c0403a4988100c42420000301004070f2493cc40606184ee2c3c46c463c0400002, 0x453e1c61432b84020001010200945b3146bf0a8e120e35380402000082002000201812070f0401e9d0d8643420453bcc01d45b4838090001808090f81c3c9d0c8691620303bc3a1b, 0x3248021d0c3e8020003010041e0480586c8041e450ce43119e2587a0585a98400b06705008000464108d410000300a021e04864c81a1c8846aef7d0585a306d2bc2e4d00980b6ca, 0x163d9506d028000c1e048040a01000141014028000c880c85000c377864c8394785c5a050280008052d8b146050000832057c38c285a7b384ca050000808e37c329426515b842800, 0x98040001028401e01000080c010f025281432068108f108309a863142a135a2456c52056c9a1b4115f1142ea81c29d2e4302800ce445d05c000204815f06d7b29c560500008126f, 0x62279b836789605308040000c0302008160c0d065aac40a0759a7943119e2586bb5a0d072c81c00060080c1e0a4a01400040300812013d81d2a96448e528644f94074b62b84a0d07, 0x200c16050606832d56205124180eb34f286233c4b0d8290202cd76b054de917a94c1a90048000c030202c040c0d06588140eb3524186a820f10323161e2080001016020606832d5, 0xa0643ac30100008030302c04056203034140c874f2cd43119e207040a404000300c080205814181a0cb10281d669e50c460405812f736bf01c920c355e258812ad0031040000406, 0x8080c920080002064a00800020080c140100010160301310181a]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 666115 1690400 autsM_0 autsA_2 autsB_3 specs_3 [] 9 9 511 63 232 57 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1690400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_2 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 913184) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a4710005e27101c02b28b, 0x5e8710005a87100056671000526710, 0x5a4810005a2810005ea710005aa710, 0x5aa810005e8810005a8810005e4810, 0x5a4910005e2910005a2910005ea810, 0x5aa910005e891000566910005e4910, 0x5eb410005ab41000569310005ea910, 0x5e4618005a4618005e2618005a2618, 0x5e8618005a86180056661800526618, 0x5e2818005a2818005ea618005aa618, 0x5aa818005e8818005e4818005a4818, 0x5a4918005e2918005a2918005ea818, 0x5a89180056691800526918005e4918, 0x569318005ea918005aa918005e8918, 0x5e2520005a2520005eb418005ab418, 0x5a852000526520005e4520005a4520, 0x5a2720005ea520005aa520005e8520, 0x526720005e4720005a4720005e2720, 0x5a2920005ea720005e8720005a8720, 0x5a8920005e4920005a4920005e2920, 0x5ab42000569320005ea920005e8920, 0x5a4628005e2628005a2628005eb420, 0x5e8628005a862800526628005e4628, 0x5a4828005e2828005a2828005ea628, 0x5aa828005e8828005a8828005e4828, 0x5eb428005ab42800569328005ea828, 0x5e4730005a4730005e2730005a2730, 0x5ea730005e8730005a873000526730, 0x569338005eb430005ab43000569330, 0x5ab44000569340005eb438005ab438, 0x5eb448005ab44800569348005eb440, 0xb1062010a9062010a10620108906201, 0xa14620109946201089462010b906201, 0x9c462010b9462010b1462010a946201, 0xa9882010a1882010ac462010a446201, 0x9c4a2010bd882010b9882010b188201, 0xa44c2010bd8a2010ac4a2010a44a201, 0xa4a220109ca22010bd8c2010ac4c201, 0xac883010a4883010bda62010aca2201, 0xa9ca3010a1ca301099ca3010bd88301, 0xa44e30109c4e3010b9ca3010b1ca301, 0xb4ce3010ac8e3010a48e3010ac4e301, 0xa4a230109ca23010bd8e3010bcce301, 0xa20c4010920c4010bda63010aca2301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xbd904010ac904010a4904010bd8c401, 0xaa4e5010a24e50109a4e5010bda6401, 0xa48e5010a44e5010ba4e5010b24e501, 0xac525010a4525010bd8e5010ac8e501, 0x9ca25010bd925010ac925010a492501, 0x8a506010bda65010aca25010a4a2501, 0xb2506010aa506010a25060109250601, 0xbd906010a4906010a4506010ba50601, 0xac926010a4926010ac526010a452601, 0x9ca26010bd926010bcd26010b4d2601, 0x8a507010bda66010aca26010a4a2601, 0xb2507010aa507010a25070109250701, 0xa4907010ac507010a4507010ba50701, 0xac527010a4527010bd907010ac90701, 0xa4a27010bd927010ac927010a492701, 0xac928010a4528010bda67010aca2701, 0xaca28010a4a280109ca28010bd92801, 0xaca29010a4a290109ca29010bda6801, 0x240000000c000000040bda6901, 0x640000005c0000004400000034, 0xa400000094000000840000006c, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x334000001a40000019c00000194, 0x5740000056c0000056400000554, 0x784000007740000059c00000594, 0x88c000007bc000007ac00000794, 0x8b4000008a40000089c00000894, 0x9cc000009b4000009a400000994, 0xab400000aa4000009f4000009e4, 0xaec00000adc00000ac400000abc, 0xdd400000bcc00000bc400000bb4, 0xe0c00000df400000dec00000de4, 0xe6c00000e5c00000e3c00000e24, 0xefc00000ef400000e7c]
private def c_4_0 : List Nat := [0x4a81444336c86c012951a200a0500068361c4d06800381c8e95c38002ad58ad1c2ac007d13cc6693299ad0007d94cc098ec988d94a99001acdcb44c0012e984c8692e007f460fa7d, 0x7d3edf87a1d000fb1b94c6876a15ea6472003b1d1e41c001f4887524bc637299811a34974c0ec06864cb4168ab528a4701b3f06c007d94c6e341a5787da02c71be04f0e87c422312, 0x1e9823278322d924400d244e8003e93271424b8e8284e23218764941468c0ff8050e38af8ec7a050382c1a0f0884c2a170c749e16c502030c8c006432594662480060ab13d0c8c00, 0x21000fa4c1d13a71421da0a34ff8050e391d8f40a07058341c84384d94080c320001409c21108007d1c9197a3b24c64c03d3a2dc845350248701a3f11800542a94d7253001f47649, 0x206c007d2b97c78b32a000fa1b0e119c84c9c50874392028460aba1bfe004e1c0d936bc28109868480950ae5f1e2cca0003e86c383923390804c9c25c74146124c1054001a0cccb, 0x9c86e753b9e4f67d3fa00e42840722f4bc40001d40e03a0a9d083820001008d0e8e4007d0d87072467213271421d25c284e2028460ab7fc028650502714e4229a6c68c3809518493, 0x2a800fb389186e2f2220481ab2155c3a1f10889197c76379408b148b154009759a396a04069c9d2950894001384b8e82a3143918007d8bce0810e87c42231289c5480003ece12e3a, 0x889d0a0458a458aa003b06d1c5004250a00037b752820341d0008751020d0003e86c80e0229a91cb5041a4ac845ea846866001f67097a115598e079d0d56465f1a88ab3471e41af8, 0x33315302059ad4545870b080666002011a1f4c0023e35420682e8a4aa384c6600371bade389540138a10ea5055512f862aba1c9c812520000fa559c48ccccc9045e452155c3a1f10, 0x1ad584564e000fa4d4cc361d0f4bc42231235239661502035c29a001f49a2f1ca053a130ea5d641502031c299001f49a1b8f998a06f3a251566817998007d2ac7d2e4d510bd5631, 0x68500056592d4185e3539dee784e000fabe55c361d0f4bc422312229a9a28e5a83408692b3858ea1180c0007d2006c9a664d2885eab868c52e9c152e018294026800a266b853020, 0x21b10ed1528e05a84718680a95110cdb42d001f5ff0018000fabe180508b29983c52f32024cd0f340f0a1a214002f82897949a8048e0a00060395f2718e1417275421e01b451ce1, 0x1d30c8c151a9011c5127a6c5a000d098e67f29ac1364f5c23c1c40001557cd13b1d0d826538b4007d0d90134be3b052031f182ac5a742294028000d90134be3b05202308fa5caaf1, 0x100d41e553bc5c4000344c2657c0a05a3e21adc80005aa743a2d001f4291941469231b344723a2d8f0785ebe041151c14001f42919489a0351a8da0860970dc0a0695820a05a66, 0x420201ce56705ccc00080b1142c001f4281d1e150af3559a392e0d2007400f67c3dcee40001f4281b24c65051a48a5c731b0d01e38928ec78802f4c9355481168742a5959334181d, 0x839fd6e3832a6da25126b0c4a000d2cd1cb51403ce49d58094a67f12800fa1d2ac7c281b1e404be3059ae15698102053a2c33069286f39b959e1933000361d2aaad311f452547073, 0x24a6202ab181d8007d2ac7e4a3c24a0a3491309647c309346c34d1812489b0321b0e0a7f28c1871074d998007d0e9563e140d900cc494146922591846c3502492560705830947c43, 0x33000ab1f92850363093404504940a744eb22c109241a08a50e423589f8a642001d438250019c841d0006c281d8f9552e25331d81a6140a38922080aac60140047d2e5559ae0b20c, 0x448201ce56705c10008fa5caa140d909568233080548e5a940801f2faf8ec152c19d8c370ca2884008fa84e86e4a1d800865081ce8008f90904ab4b95436814e8343e405a97d4474, 0x210023f250a074364259ae0103028405009d4919810008f868209439891627e299980126139400042599563e1455880101a4a1bcb8a20400084b32aaac40810da61711f452547073, 0x5f1140a2219b680a000da023e970a07418400b404bc30509d0ea89500e02c003e86d00088f8503a498d248851b0d0408a943337cda712d33d74900b05800552c999446600154ec58, 0x6140808216179d23601af40a003e81410558f8503a1f558c202498d248b11b0d115286e11b08fc4104000fa088f8503a1b4005964762116c92941e4043468038c114950e0997837, 0xa0744abc59390ac184904801359c04816e4058000a140e89540bc1b2f5c81686c90a0160025c1049411804e400b0000a1b2f158808d0602000140e89540bc0dc7e4a9702821648d, 0x20a8824000a0744aa05e0fc909e5d0cc16000a0744aa01c2f0361640284169709030c40824a4834100c1f8a6b10e0899c7338b7c10003e1e9fa220016cb0d30e00036164002d4205, 0x510dc28003d88816003e8f010008ca480e000d8503a25500e00a08059f80e8d1c9a61b0e87a0a24120b014007d88858007d8804800140e89540bc0d82d724a208497c3705800284a, 0x24ae62303821c4a1b80b465a2897094007d96094001b1d1189e9b118000a081c02c281894bade1305225e641b020c0388780cd03c2868888007d99870007d2686c007d2286000be, 0x1bba47e0e149890c42003d5703c1f800fa4c1e000f0777c8dc00051625da28e0683c08e8198023f29350091c2c0001d0a380408978235f0604b2f118000a970406096f0954c1488c, 0xd08d0a2c4b8cc84040b855da3300014583843a384c95350794842000143a1a118b12e851c0cc846a78290081e438cc00050e86846331621470554a9b0e02639a9978875802c1ed5, 0x5c10888000e8690a0e312193036212f46c003e910840040a38ae268fa5466000e8684607428cc28be511091c2622aac601e808500031103608a000285dc40f598dc4ccf210000a1d, 0x98003a1a03a14461419911665f9a9012e0d0a000341d4281c461419970aedd8f9652e9522010e0c1220000a1d0d21470070a15e0230522ae3e97118ccb8b007b74b2e50ab186cea, 0x9a5c467342898704451010e0f0532f0d41805955aae2768d82a3f22800464459b4436151d08c000507835c4e80b8117c44000503a1a03905665f0690046008fca66b380115026be, 0x8c281d0d01d0a41198cc00050d050a68c0e81d0a3809a5c46452095cab012c8c156a424129ca170ab898c36752e084230004d2e5f069009400021c1824800014341429a303a07, 0x6887051340a0003a1a428e00e1429a304633438991c225e0383025978380005118682853460750a33438991c075f14436e29c5088ceb558c28628808d81c6213a181c006a3a8d236, 0xaba414851c1f91253180a16f01168889cc70e000fa3b110000a0e0eca5e1304b8111c0843851570e87a2424380b22941122aa5038df2d0853c8303070006b0f96d421c004c45f32, 0x9461012b8790e2500015570e878482c2578448d85512800d4182aa044025000152e1c0707408f035405283039a252a38052804600028383a1c0c2cc588e2525c080d203a1c279, 0x157c461a86dc4b31589c000859a389426000701c131195602941817156a21008c00132baf9441e55a2462201a891ae23004363e132b8790e1300070471f949a838000e08c4a23, 0x38b7c4e003ec7046003ec6c38000e08c4cbe5100e1b381780c00050e08c4ca25f0383a97138c05e14808ea84469805686281b17926c20600dd0a63c0e1d2850480c00a255a244e27, 0x3a890e1802029660d08ba4620001c66341c4ba08922c688a0800d30a397c18160000a038cc6838238ea5d040e0e8bc7542624782b4305a511c287109ca437588b000721389c0073, 0x5949c4b11b80400310e80c0e493098c0211470f882b6008000a030e8c4c6e205b10926116466341c41039e8cf13a51165320adc5a01210f57a01001f40201000b007198d0712e1d, 0x4071941038b8940f22c82818d070471d8f1a892594b8740ee50a8659abc0dba858600c80154bd170b000038cc68381d03a0884091c86c0005018383a3100acda2410da2d8827, 0x410383a1e2aa504073121f94c53362c57c3717b89880b0d800320101c652e82088350e1e144de6c110006407194b8740e82200a144870202822e908800020324970b2193098da619, 0x4b8103200018397ca21a844000e0582c000102aec1c00018e00e00008153e03000143a0e01c6634070e00432110da890e6a0525178a03982c70e23f0dca6b1008000a110c8040719, 0x72b44aa1b100c1561b000040e0b02a890e190c00966973501036c0182ad141a05251c6ee398dc2ad6740fc186014a1818000081c171f80a44347f4a94c4e705838c6e1b0001652f0, 0x223a0f2e9678284e7f4594c04000282c220c0e47caa973606d0e0d223a1287939b3c36000195456241034956280d800060e060d5a2e50d870180000814d5295f8644a1c0000c1c35, 0x6d00800030701c02050121c3611470617f299805156f02383054af4529496b71a8adcd0e878482d128a45a2e040f9ad50880301000966d84078b2020000a0b0384418190125c080d, 0x182ad28240207c680954a200c040003806211936412000081404262b954b2c0360213aaa110250c040001402070700c221b012390e181aca660bf0a43a1e8a090682d124a0104232, 0x200006050080816074b86922081315caa9480964e624183019e81559b094e50ab1808a503275544201800060e0f8d1a010322617a42030000a010100c1c1a48898ae552cb00d901, 0x1018084c010000c0213008000319018000e0b010041c03429fd1443021752acf2b8703c6548b950217008000e010102c06853f90ca62659a39226507b3d6027]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 746529 913184 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 216 42 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 913184 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1308832) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005e27100c00f28b1000f18b, 0x5e4810005e2810005e671000526710, 0x564910005e2910005e681000526810, 0x5ab210005e691000526910005e4910, 0x5e2618005ed310005a9310005ed210, 0x5aa618005a8618005a461800564618, 0x5e2918005aa81800564818005e2818, 0x5a6918005e4918005a491800564918, 0x5ab218005aa918005a8918005e6918, 0x5e2520005ed318005a9318005ed218, 0x5a8520005e4520005a452000564520, 0x5e472000564720005e2720005aa520, 0x5e4920005a492000564920005e2920, 0x5ab220005aa920005a8920005e6920, 0x564628005e2628005ed320005a9320, 0x5a8628005a662800526628005a4628, 0x5a682800564828005e2828005aa628, 0x5ed228005ab228005aa828005a8828, 0x564730005e2730005ed328005a9328, 0x5ab230005aa730005a8730005e4730, 0x5ab238005ed330005a9330005ed230, 0x5ed240005ab240005ed338005ed238, 0x5ed248005ab248005ed340005a9340, 0x89462010b9062010b10620109106201, 0x94462010b9462010b14620109146201, 0xb18820109188201089882010b446201, 0xbd4a2010b44a2010944a2010b988201, 0x9ca22010bd4c2010b44c2010944c201, 0x9c883010bd682010ace22010a4a2201, 0x99ca301091ca3010bd483010bd08301, 0xacce3010bd4a3010bd0a3010b9ca301, 0xbd683010ace23010a4a230109ca2301, 0xaccc4010ba0c40109a0c4010920c401, 0xacd04010a49040109c904010bd4c401, 0xb24e50109a4e5010bd684010bd50401, 0xbd125010a4925010acce5010ba4e501, 0xace25010a4a250109ca25010bd52501, 0xb2506010a250601092506010bd68501, 0xa49260109c926010acd06010ba50601, 0xbd6860109ca26010bd526010bd12601, 0xba507010b25070109a5070109250701, 0xa492701094527010bd5070109c90701, 0xbd687010ace27010a4a270109ca2701, 0xa4a290109ca29010bd688010bd12801, 0xc000000040bd689010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x5540000033400000114000000c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x89c00000894000007740000067c, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xcdc00000cd400000bb400000aec, 0xe0c00000df400000de400000dd4, 0xe5c00000e4c00000e3c00000e24, 0xe64]
private def c_5_0 : List Nat := [0x959449f900b312f731f800b3b4b5f68d632ec6dbe5c5e6b6e714e899e919f70028c44a6b10f600484a924a005f695114d26e101200f6107071121000737212f6, 0x1125640065252500257d7e2625002524807f262500706413652524807f266400c5d060d1b3c7c8c9cacccdf8486000f96a70136b48479594494800cf116b4847, 0xf0eb29d907e3238685e1650521761829a758002291b238ea32f4ea81b00685e1616008a7e76682c396288231b987e005150857e00be5d7d00144b3b79650064, 0x3b791c001942798e0028318d7f00706064b3b4b5b7b9e6eceee5ebef65bcf0bdf17df21b752e28348d7e007071f3afb00e7500711b1b0013b3830a19427906a2, 0x60e5e7e8e9dcdddedfe0e1e2e3791c04554d70711b83130a065d42aba216154c0f0e9e90378ca32c584587870083851915761500e4a9aa70710579008ea4831c, 0x87aba9e731284c30e8999ea05de9190a16a23a0e8286903e52587898013780881a01007064b39dbb1bbc7dbd1b002e7f9d006064b3b4b5b7b97f1c87bb9a00b3, 0xbc4208bda10d150c72060aa51a009e91503c687715be381500b3dce5dde7dee8dfe9e0e2e11600707e9a06014b4da90100707e9a0613716064b3b4b5b7b91be5, 0x146e51539f15006064b3b4b5b7b901111ae6eceee5ebef65bcf0bdf1f2f4f50d99428e08042e150c72060aa5010001116064b3b4b5b7b99a04e4e316659dbb83, 0x12f8b7f6f7e6eceeb963e5ebef15192ebcf0bdf1f2f41b7d7534010063f5345c1f1ab10c6c6f1b507768984c3aa6744627621b006c6f3c1b001f343521741a00, 0xa68c4f0500743a685e41188c54ac7c0505005e623a2d419857ae88592100121025b3f731ecebe6e5eeeff0f1f2f4f5751b0010255f6915120060011025b3b4b5, 0x1500016705810864b39915a44be4c6e5c5e616e315000408a415001025b312f6f7633115e6ece5eb2e191b345c1f1a8167b10c6c73726f212774053a77684347, 0x564b3961a1b2e30c679a7c516e31a0064b38da4282b086a1b0064b331e6eceeafe5ebef0ff070f1f5f2f41a00010564b367150d31f5e6eceef4e5ebeff2f0f1, 0x685e41187b1f000408060aa51b00010564b3c548c7c8c9cacdcc1a00010564b3151a341b2e8d284a2b6b6a11150015010564b3c6e5c5e67f1630e3791b001501, 0x1a6583b3b4b5b7b9bb19428e1108041b720c9e9121621e7729761868338c98565aa50c00621e248c7680563832267c689e4f1e001f413833988a5a4639882100, 0xb4b5b7b9bb8e0c0d700f060aa20c00010564151a6583b3b4b5b7b9bb19428e0c707113060aa20eb25b3285761d611b2a1f0c00628c185598a5581b0001056415, 0x1a6583b3b4b5b7b9bb19428e0c960858707113060aa20f0eb29c900d621b3868178023a3554ea80c0062838576231b1b004068382c8a0d00150105641a6583b3, 0x628c242361b20e36228b687a0253188402008a1342190a76a20f0eb2900c628c230a00490d2c78975e2045a30c00150105641a65830c816708080001056415, 0x6ab2f8a0a8389143b76020f8ba209628c245c61969b435395683e369c01000d494495a3475c8f090076838a020dad90090ca202000e8ba249447aa336225e0d, 0xb5b604116b6e02020002929349020002479f943f0200016664b4b5b6706d6a13026b04003d2a680200010564b31508c6e5c5e616e7e3e879e91c045567707113, 0xb3b4b5b6d36ec56bd5c7d6c8d7cbd8ccd9ce043d6acf04006dda04000166d364b4b5d4b6c5b8bac6bcbd027dbe11bf6b6ec0043dc102009293490400016664b4, 0xba4070001ea0800080902059d020001c3090001ed08000204050665060001d2060001db050001c2040001c4020001020100660210122504f7310200ecebe6e5, 0x6020169010001050403010001040908070400edd2c47f075f69140700ed07]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 746529 1308832 autsM_0 autsA_0 autsB_5 specs_5 [] 8 8 255 63 102 52 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1308832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3],[1,2,0,3,4,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[1,2,0,4,3,6,5],[1,2,0,5,6,3,4],[1,2,0,5,6,4,3],[1,2,0,6,5,3,4],[1,2,0,6,5,4,3],[2,0,1,3,4,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[2,0,1,4,3,6,5],[2,0,1,5,6,3,4],[2,0,1,5,6,4,3],[2,0,1,6,5,3,4],[2,0,1,6,5,4,3],[2,1,0,3,4,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[2,1,0,4,3,6,5],[2,1,0,5,6,3,4],[2,1,0,5,6,4,3],[2,1,0,6,5,3,4],[2,1,0,6,5,4,3]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1048056) = true := by decide
private def ptags_6 : List Nat := [0x2f34b0002b14b0002714b0001714b, 0x5ab158005e9158005a9158005a2b50, 0x5ab258005e9258005a9258005eb158, 0x5ab358005e9358005a9358005eb258, 0x5ab168005e9168005a916800522d60, 0x5ab268005e9268005a9268005eb168, 0x5ab368005e9368005a9368005eb268, 0x5a9180005a307000523070005eb368, 0x5a9280005eb180005ab180005e9180, 0x5a9380005eb280005ab280005e9280, 0x3b102005eb380005ab380005e9380, 0x3b10a000631820005318200053102, 0x5318a0006218a0005218a0003a18a, 0x5d30a0006e18a0005d18a0006318a, 0x4c39a0006e31a0004c38a0006e30a, 0x27540000176400000ff40004c3b2, 0x276c0000275c]
private def c_6_0 : List Nat := [0xc0602d1c09b9634f0300021c58f040800118f891166d5b9f0ec0700365c9bc1801734801850084043000c2870802040081841d0801020c0, 0x14280214aa5e8a000c30600812287a1800a181838310e05bb1a0c0234eade8d002838618d5b8b7034483060112654f45802c6893c0e0050c, 0x40800a0c204b90c0033f58c1aaf0a1400b02c8600161c5800c280846aec40c6c2c0061409d8c3a64a840800a1838f010014180827204003, 0x4041b1020013e0600086020058402d8080180819e0401f8204000b00a1c336]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 1581345 1048056 autsM_0 autsA_1 autsB_6 specs_6 [] 7 7 127 63 33 12 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1048056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
