import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 104096) = true := by decide
private def ptags_0 : List Nat := [0x3904b0006304b0005304b0003304b, 0x4d14b0002d14b0007104b0005904b, 0x4e14b0002e14b0005914b0003914b, 0x1407408b0007664b0006614b0003614b, 0xc01d28b1c01b18b1007418b1001d18b, 0x4d47101804738b1007838b1c00f28b, 0x496710005d47100059471000554710, 0x5d6710005967100055671000516710, 0x55871000518710004d871000498710, 0x55a710004da7100049a710005d8710, 0x55c710004dc7100049c7100059a710, 0x4a07100055e7100051e7100049e710, 0x564710005a271000520710004e0710, 0x568710005a671000526710005e4710, 0x5d48100059481000554810004d4810, 0x59681000516810004d681000496810, 0x518810004d881000498810005d6810, 0x4da8100049a810005d881000598810, 0x5da8100059a8100055a8100051a810, 0x51c810004dc8100049c8100041c810, 0x49e8100041e810005dc8100055c810, 0x5de8100055e8100051e810004de810, 0x5e081000560810004e0810004a0810, 0x5a681000526810005e481000564810, 0x5d491000594910004d491000568810, 0x558910005d69100059691000556910, 0x4da9100049a910005d891000598910, 0x4dc9100049c910005da9100059a910, 0x5209100051e9100055c9100051c910, 0x5e491000564910005e2910005a2910, 0x4d6a1000568910005a691000526910, 0x5e4a1000564a10005d6a1000596a10, 0x564b1000568a10005a6a1000526a10, 0x568b10005a6b1000526b10005e4b10, 0x55ac100051ac10004dac100049ac10, 0x59cc100055cc10004dcc100059ac10, 0x5a6c1000526c1000564c10005dcc10, 0x59ed10004ded100049ed1000568c10, 0x5a6d1000526d10005e4d1000564d10, 0x520e10004e0e10004a0e1000568d10, 0x5a6e1000526e10005e4e1000564e10, 0x564f1000520f10004e0f1000568e10, 0x568f10005a6f1000526f10005e4f10, 0x5a701000527010005e501000565010, 0x554618004d46180049461800569010, 0x4d66180049661800456618005d4618, 0x4d861800498618005d661800596618, 0x4da6180049a6180045a618005d8618, 0x59c6180045c6180059a6180055a618, 0x59e6180051e6180045e618005dc618, 0x56061800520618004a061800460618, 0x5e2618005a2618005e0618005a0618, 0x5a661800526618005e461800564618, 0x4d681800496818004d481800568618, 0x4d881800498818005d681800596818, 0x41c818004da8180049a8180045a818, 0x5dc818004dc8180049c8180045c818, 0x5de818004de8180049e8180045e818, 0x5e0818004e0818004a081800460818, 0x5e481800564818005e2818005a2818, 0x49491800568818005a681800526818, 0x4569180055491800514918004d4918, 0x596918005569180051691800496918, 0x59891800558918004d891800498918, 0x51a918004da9180049a9180045a918, 0x49c9180045c9180059a9180055a918, 0x51e9180049e9180045e9180051c918, 0x520918004a0918004609180055e918, 0x5e491800564918005e2918005a2918, 0x4d6a1800568918005a691800526918, 0x564a18005d6a1800596a1800556a18, 0x568a18005a6a1800526a18005e4a18, 0x5e4b1800564b18005e2b18005a2b18, 0x49ac1800568b18005a6b1800526b18, 0x51cc180049cc180059ac18004dac18, 0x526c18005e4c1800564c180059cc18, 0x49ed180045ed1800568c18005a6c18, 0x5a2d180059ed180051ed18004ded18, 0x526d18005e4d1800564d18005e2d18, 0x4a0e1800460e1800568d18005a6d18, 0x5a2e1800560e1800520e18004e0e18, 0x526e18005e4e1800564e18005e2e18, 0x4a0f1800460f1800568e18005a6e18, 0x564f18005e2f18005a2f1800520f18, 0x568f18005a6f1800526f18005e4f18, 0x5e501800565018005e3018005a3018, 0x49452000569018005a701800527018, 0x4565200059452000514520004d4520, 0x518520004d85200059652000556520, 0x49a5200045a5200059852000558520, 0x59a5200055a5200051a520004da520, 0x45e520004dc5200049c5200045c520, 0x4e0520004a0520004605200049e520, 0x5e452000564520005e2520005a2520, 0x49472000568520005a652000526520, 0x4567200055472000514720004d4720, 0x55672000516720004d672000496720, 0x49a7200045a7200049872000458720, 0x45e7200045c7200055a720004da720, 0x5e2720005a272000460720004de720, 0x5a672000526720005e472000564720, 0x554920005149200049492000568720, 0x45a920005569200049692000456920, 0x45e9200045c9200051a9200049a920, 0x5e2920005a29200052092000460920, 0x5a692000526920005e492000564920, 0x516a20004d6a2000496a2000568920, 0x5e4a2000564a2000596a2000556a20, 0x5a2b2000568a20005a6a2000526a20, 0x526b20005e4b2000564b20005e2b20, 0x4dac200049ac2000568b20005a6b20, 0x49cc200045cc200059ac200051ac20, 0x5e4c2000564c200055cc200051cc20, 0x45ed2000568c20005a6c2000526c20, 0x5a2d200051ed20004ded200049ed20, 0x526d20005e4d2000564d20005e2d20, 0x5a2e2000460e2000568d20005a6d20, 0x568e2000526e2000564e20005e2e20, 0x564f20005e2f20005a2f2000460f20, 0x565020005a302000568f2000526f20, 0x4d46280056902000527020005e5020, 0x496628005d46280059462800554628, 0x5d6628005966280055662800516628, 0x49a628005986280055862800518628, 0x51c6280049c6280059a628004da628, 0x51e628004de6280049e6280055c628, 0x5a062800560628005206280059e628, 0x5e462800564628005e2628005a2628, 0x49482800568628005a662800526628, 0x4d68280049682800456828004d4828, 0x49882800458828005d682800596828, 0x5d8828005988280055882800518828, 0x51a828004da8280049a8280045a828, 0x45c828005da8280059a8280055a828, 0x55c8280051c828004dc8280049c828, 0x4de8280049e8280045e8280059c828, 0x4e0828004608280059e8280055e828, 0x564828005e2828005a282800560828, 0x568828005a682800526828005e4828, 0x5e4a2800564a28005d6a28004d6a28, 0x5e2b28005a2b28005a6a2800526a28, 0x5a6b2800526b28005e4b2800564b28, 0x51ac28004dac280049ac280045ac28, 0x5a2c280049cc280045cc280059ac28, 0x526c28005e4c2800564c28005e2c28, 0x4ded280049ed280045ed28005a6c28, 0x5e2d28005a2d280059ed280051ed28, 0x5a6d2800526d28005e4d2800564d28, 0x5e2e28005a2e28004a0e2800460e28, 0x5a6e2800526e28005e4e2800564e28, 0x564f28005e2f28005a2f2800460f28, 0x5a3028005a6f2800526f28005e4f28, 0x527028005e502800565028005e3028, 0x4d47300049473000569028005a7028, 0x5d4730005947300055473000514730, 0x556730004d67300049673000456730, 0x55873000498730005d673000596730, 0x51a730004da7300049a7300045a730, 0x4dc7300045c7300059a7300055a730, 0x51e7300045e7300055c7300051c730, 0x56073000520730004607300055e730, 0x5e473000564730005e2730005a2730, 0x4d6a3000568730005a673000526730, 0x564a30005d6a3000596a3000556a30, 0x568a30005a6a3000526a30005e4a30, 0x526b30005e4b3000564b30005a2b30, 0x4dac300049ac3000568b30005a6b30, 0x55cc300051cc300059ac300055ac30, 0x526c30005e4c3000564c30005dcc30, 0x49ed300045ed3000568c30005a6c30, 0x564d30005a2d300059ed300051ed30, 0x568d30005a6d3000526d30005e4d30, 0x5a2e3000520e30004a0e3000460e30, 0x568e30005a6e30005e4e3000564e30, 0x564f30005a2f3000520f3000460f30, 0x568f30005a6f3000526f30005e4f30, 0x527030005e503000565030005a3030, 0x556a38004d6a3800569030005a7030, 0x5e4a3800564a38005d6a3800596a38, 0x5a2b3800568a38005a6a3800526a38, 0x526b38005e4b3800564b38005e2b38, 0x55cc38004dcc380059ac38005a6b38, 0x5e4c3800564c38005e2c38005a2c38, 0x49ed380045ed38005a6c3800526c38, 0x5e4d3800564d38005e2d38005a2d38, 0x460e3800568d38005a6d3800526d38, 0x5e4e3800564e38005e2e38005a2e38, 0x5e2f38005a2f3800460f3800568e38, 0x5a303800568f38005e4f3800564f38, 0x527038005e503800565038005e3038, 0x596a40004d6a4000496a4000569038, 0x526a40005e4a4000564a40005d6a40, 0x564b40005e2b40005a2b40005a6a40, 0x49ac40005a6b4000526b40005e4b40, 0x5a2c400059cc40004dcc400049cc40, 0x5a6c4000526c40005e4c4000564c40, 0x5e2d40005a2d400049ed400045ed40, 0x5a6d4000526d40005e4d4000564d40, 0x5e2e40005a2e40004a0e4000460e40, 0x5a6e4000526e40005e4e4000564e40, 0x5a2f40004e0f40004a0f4000460f40, 0x526f40005e4f4000564f40005e2f40, 0x565040005e3040005a3040005a6f40, 0x4d6a48005a704000527040005e5040, 0x564a48005d6a4800596a4800556a48, 0x5a2b48005a6a4800526a48005e4a48, 0x526b48005e4b4800564b48005e2b48, 0x59ac480049ac480045ac48005a6b48, 0x5e2c48005a2c480051cc480049cc48, 0x5a6c4800526c48005e4c4800564c48, 0x5e2d48005a2d480051ed480045ed48, 0x5a6d4800526d48005e4d4800564d48, 0x564e48005e2e48005a2e4800460e48, 0x564f48005e2f48005a2f4800460f48, 0x5e504800565048005e3048005a3048, 0x5a6b5000526b50005e4b5000564b50, 0x564d60005e2d60005a2d6000568b50, 0x568d60005a6d6000526d60005e4d60, 0x5e4e6000564e60005e2e60005a2e60, 0x5a2f6800568e60005a6e6000526e60, 0x526f68005e4f6800564f68005e2f68, 0x5e3070005a307000568f68005a6f68, 0x5a3078005690700052707000565070, 0x5690780052707800565078005e3078, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109146201, 0xa44620109c46201094462010b946201, 0xb5062010bcc62010b4862010ac46201, 0x91882010bd862010b5462010bd06201, 0xb1882010a9882010a18820109988201, 0xbd082010bcc82010b4882010b988201, 0x944a2010bd882010bd482010b548201, 0xb48a2010ac4a2010a44a20109c4a201, 0xb54a2010bd0a2010b50a2010bcca201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xb50c2010b48c2010ac4c2010a44c201, 0xace22010a4a220109ca22010b54c201, 0xb4883010bdaa2010bda82010b524201, 0xb5483010bd083010b5083010bcc8301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b50a3010bcca3010b48a301, 0x944e3010bd8a3010bd4a3010b54a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xb50e3010bcce3010b48e3010a48e301, 0xbd8e3010bd4e3010b54e3010bd0e301, 0xb5243010ace23010a4a230109ca2301, 0x920c4010bdaa3010bda83010bd66301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb50c4010bccc4010b48c4010ba0c401, 0xbd8c4010bd4c4010b54c4010bd0c401, 0xacd04010b4904010a49040109c90401, 0xb5504010bd104010b5104010bcd0401, 0xbd664010b5244010bd904010bd50401, 0x924e50108a4e5010bdaa4010bda8401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb48e5010a48e50109c8e5010ba4e501, 0xbd0e5010b50e5010bcce5010acce501, 0xac525010a4525010bd8e5010b54e501, 0xacd25010b4925010a49250109c92501, 0xb5525010bd125010b5125010bcd2501, 0xa4a250109ca25010bd925010bd52501, 0xbda85010bd665010b5245010ace2501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0xb5106010b4906010a49060109c90601, 0x9c52601094526010bd506010b550601, 0xb49260109c926010ac526010a452601, 0xbd126010b5126010bcd26010acd2601, 0x9ca26010bd926010bd526010b552601, 0xbd666010b5246010ace26010a4a2601, 0x925070108a507010bdaa6010bda8601, 0xb2507010aa507010a25070109a50701, 0xa45070109c50701094507010ba50701, 0xb4907010a49070109c907010ac50701, 0xbd107010b5107010bcd07010acd0701, 0x9c927010bd907010bd507010b550701, 0xbcd27010acd27010b4927010a492701, 0xbd527010b5527010bd127010b512701, 0xace27010a4a270109ca27010bd92701, 0xbdaa7010bda87010bd667010b524701, 0xac528010a45280109c5280109452801, 0xacd28010b4928010a49280109c92801, 0xb5528010bd128010b5128010bcd2801, 0xa4a280109ca28010bd928010bd52801, 0xbda88010bd668010b5248010ace2801, 0xace29010a4a290109ca29010bdaa801, 0xbdaa9010bda89010bd669010b524901, 0x7a883110728831106a8831106288311, 0x72c831106ac8311062c831108288311, 0x834831108308311082c831107ac8311, 0x728a31106a8a3110628a31107b88311, 0x6aca311062ca3110828a31107a8a311, 0x734a311082ca31107aca311072ca311, 0x8b143110831431107b143110834a311, 0x935431108b543110835431107354311, 0xb414311094143110b3d43110b394311, 0x8b563110735631108b1631108316311, 0xbbd83110bc163110b3d631109bd6311, 0x7a8c4110728c41106a8c4110628c411, 0x72cc41106acc411062cc4110828c411, 0x830c41107b0c411082cc41107acc411, 0x7b1441107b8c4110834c4110734c411, 0x7b94411083544110735441108314411, 0xbbd44110b3d4411093d44110bb94411, 0x7b164110bc144110b41441109414411, 0x9b56411083564110735641108316411, 0x9c164110939641107b964110ab56411, 0xbb9a4110b4184110bc164110b416411, 0x8b145110b3dc4110bc1a4110b41a411, 0x935451108b545110735451109314511, 0x93d45110bb945110939451107b94511, 0x831651107b165110b41451109414511, 0x8b56511083565110735651109316511, 0x93d65110939651107b9651109356511, 0xb41651109c16511094165110b3d6511, 0x835461108b146110b41a5110bc16511, 0x93d46110939461107b9461108b54611, 0x941661108b5661108b1661108316611, 0x8354419073544190831441907b14419, 0xbb944190b3944190939441907b94419, 0x73564190bc144190b41441909414419, 0xbb964190b39641907b9641908356419, 0xbc184190bc164190b4164190bbd6419, 0xbc1a4190b41a4190bb9a4190b39a419, 0x6a8e5190628e5190bbdc4190b3dc419, 0x62ce5190828e51907a8e5190728e519, 0x82ce51907ace519072ce51906ace519, 0x7b1451907b8e5190734e51907b0e519, 0x8354519073545190ab1451908314519, 0xac145190abd45190ab9451907b94519, 0xb4165190ab56519093165190b414519, 0xbc1a5190bb9a51909bd85190bc16519, 0x7b147190bbdc5190b3dc5190a3dc519, 0x9354719083547190735471908314719, 0xab947190939471907b947190ab54719, 0xb3d47190abd4719093d47190b394719, 0x7b167190b4147190ac1471909414719, 0x9b56719093567190835671907356719, 0xb39671909b9671907b967190ab56719, 0x9c167190b3d671909bd6719093d6719, 0xbbd87190b3d87190abd87190b416719, 0xac1a7190b39a7190bd187190ac18719, 0x62906210b3dc7190bc1a7190b41a719, 0x829062107a906210729062106a90621, 0x7ad0621072d062106ad0621062d0621, 0x83506210735062107b10621082d0621, 0x7b94621083546210735462107b90621, 0x9b166210b414621094146210bb94621, 0x7b9662109b566210835662107356621, 0x9c166210bbd662109bd662109b96621, 0xbb9a6210bbd86210bcd66210bc16621, 0x831482107b148210bbdc6210bc1a621, 0x7b948210ab548210835482107354821, 0xb3d48210abd48210bb948210ab94821, 0x7b168210bc148210b4148210ac14821, 0x9b56821083568210735682109b16821, 0xb39682109b968210939682107b96821, 0xb4168210bbd68210b3d682109bd6821, 0xbb9a8210b39a8210abd88210bc16821, 0x62927290bbdc8210b3dc8210b41a821, 0x829272907a927290729272906a92729, 0x7ad2729072d272906ad2729062d2729, 0x83527290735272908312729082d2729, 0x73547290831472907b1472907b92729, 0xa3947290939472907b9472908354729, 0x94147290bbd47290a3d47290bb94729, 0x73567290ab1672907b167290b414729, 0x7b967290ab567290a35672909356729, 0x9416729093d672909b9672909396729, 0xa3d87290bc167290b4167290a416729, 0x735492907b149290bbdc7290b39a729, 0xabd49290ab9492907b9492908354929, 0x8356929073569290931692908316929, 0xa41692909c1692907b969290a356929, 0x9bdc9290a41a92909c1a9290ab9a929, 0x729283106a92831062928310abdc929, 0x6ad2831062d28310829283107a92831, 0x7352831082d283107ad2831072d2831, 0x8b148310831483107b1483107b92831, 0x7b9483108b548310835483107354831, 0x8b168310831683107b168310a394831, 0x8b56831083568310ab168310a316831, 0xa3d883107b968310ab568310a356831, 0x93149310831493107b149310a3dc831, 0xab94931093549310835493107354931, 0xa31693109b16931083169310b414931, 0xa35693109b569310835693107356931, 0xb3d693109bd693109b9693107b96931, 0x9bd893109c969310b41693109c16931, 0x7a928390729283906a9283909c1a931, 0x72d283906ad2839062d283908292839, 0x831283907b12839082d283907ad2839, 0x7b1483907b928390835283907352839, 0xa354839083548390735483908314839, 0xa4148390a3d48390a39483907b94839, 0xa3168390831683907b168390ac14839, 0xa35683908356839073568390ab16839, 0xa39683909b9683907b968390ab56839, 0x9c188390abd88390abd68390a3d6839, 0xb3dc8390a41a8390a39a8390a418839, 0x7b94939083549390735493907b14939, 0xac14939094149390b3d49390b394939, 0x9b5693908356939073569390b414939, 0xb3969390a39693909b9693907b96939, 0x9c169390b3d69390a3d693909bd6939, 0x9b9a93909bd89390b4169390ac16939, 0xbc1a9390b41a9390ac1a9390b39a939, 0x835494107354941083149410b3dc939, 0xb4149410abd49410ab9494107b94941, 0xab56941093569410835694107356941, 0xb3d69410a3d69410ab9694107b96941, 0xb41a9410b4169410ac169410a416941, 0x52902000429020003a9020bc1a941, 0x3b1020006a902000629020005a902, 0x631020005b1020005310200043102, 0x5b90200053902000439020006b102, 0x5a18200052182000421820003a182, 0x5b18200053182000431820006a182, 0x5b982000539820006b18200063182, 0x62a020005aa0200052a0200042a02, 0x6d20200065202000642020006aa02, 0x6d28200065282000642820006da02, 0x65302000643020006da8200065a82, 0x6e3020006db0200065b020006d302, 0x4290a0006e502000543820004c382, 0x6290a0005a90a0005290a0004a90a, 0x5b10a0005310a0004b10a0004310a, 0x5390a0004b90a0006b10a0006310a, 0x5c90a0005410a0004c10a0005b90a, 0x5a18a0005218a0004a18a0004218a, 0x5b18a0005318a0004b18a0004318a, 0x5398a0004b98a0006b18a0006318a, 0x5c98a0006418a0004c18a0005b98a, 0x52a0a0004aa0a00042a0a0006c98a, 0x4c20a0006aa0a00062a0a0005aa0a, 0x6ca0a0005ca0a0006420a0005420a, 0x4c28a00065a0a0006d20a0006520a, 0x6528a0006ca8a0005ca8a0006428a, 0x5430a0004c30a0006da8a00065a8a, 0x6530a0006cb0a0005cb0a0006430a, 0x5438a0004c38a0006e30a00065b0a, 0x6e50a0006dc8a0006540a0005cb8a, 0x65a920006d292000652920006ca92, 0x6cb12000643120006e2920006da92, 0x6db1200065b120006d31200065312, 0x5cb92000543920004c3920006e312, 0x6e5920006e5120006dc9200065412, 0x6521a0006ca1a0006421a0004c21a, 0x6e21a0006da1a00065a1a0006d21a, 0x6d31a0006531a0006cb1a0006431a, 0x4c39a0006e31a0006db1a00065b1a, 0x6dc9a0006541a0005cb9a0005439a, 0x542a20004c2a20006e59a0006e51a, 0x6d2a2000652a20006caa20005caa2, 0x654220006e2a20006daa200065aa2, 0x6542a0006e5a20006e5220006dca2, 0x654320006e5aa0006e52a0006dcaa, 0x40006e5b20006e5320006dcb2, 0x3c00000034000000240000000c, 0x5c000000540000004c00000044, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000e4000000cc000000c4, 0x1440000013c0000012400000114, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1c4000001bc000001b4000001ac, 0x24c00000234000001d4000001cc, 0x564000005540000033400000254, 0x59400000584000005740000056c, 0x5bc000005ac000005a40000059c, 0x5e4000005dc000005d4000005cc, 0x61c00000604000005fc000005ec, 0x67c00000674000006640000062c, 0x6c4000006bc0000069c00000684, 0x8a40000089c0000089400000774, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0xabc00000ab4000009ac000009a4, 0xadc00000ad400000acc00000ac4, 0xbcc00000bc400000bb400000aec, 0xcfc00000cec00000cdc00000cd4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe0c00000e0400000df400000dec, 0xe6400000e5c00000e3c00000e24, 0xf1400000f0c00000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8c00000f84, 0x102c0000101400000ffc00000ff4, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x10d4000010bc000010b4000010a4, 0x11140000110c00001104000010e4, 0x11540000113c0000112c00001124, 0x1194000011840000116c00001164, 0x11bc000011b4000011a40000119c, 0x12340000121c00001214000011c4, 0x127c000012640000124c00001244, 0x14540000143c000013240000128c, 0x14840000147c0000146c00001464, 0x15640000154c0000154400001494, 0x15ac000015a4000015940000157c, 0x1604000015f4000015dc000015c4, 0x179c000017840000176c00001764, 0x17cc000017c4000017b4000017ac, 0x1814000017fc000017e4000017dc, 0x187c00001854000018440000182c, 0x18bc000018ac000018a400001894, 0x199400001984000018d4000018c4, 0x19d4000019bc000019b4000019ac, 0x1a1400001a04000019ec000019e4, 0x1cc400001bd400001bcc00001bb4, 0x242c0000242400001ce400001cdc, 0x24540000244c000024440000243c, 0x2484000024740000246c0000245c, 0x2564000025540000254c00002544, 0x275c000027540000265c00002654, 0x29840000297c000029740000276c, 0x29ac000029a4000029940000298c, 0x29d4000029c4000029bc]
private def c_0_0 : List Nat := [0x1751a342142040e3c779f75428675275074e74d83a0cf74a74b83b00044544620383a00083817640e83900075e17617600075e19083800083483640483700075e18f8360008341fd2263e883500075e17583400075e74c74c00073475e38175e, 0x7497798410cf4278420007497920ed84100074907511138684000083583683783983b83f1fe3e983f00083c79f7a076583e7a183b22783f00075e74f7a174e74a74b74d7a100079f7603ff76483d83e00075e76283d00075e1a383c00075e, 0x84900077278984800084778a84700077238884700084684784600075e73684700075e73584600084584684500077274b84600084584500077274a84500077277384400084377277200077984084300078879279f83583f840842404386033840, 0x75e7a67a600084e76c84f00075f3a484e00075e7a47a400075e76884d00047b47c22a84c0007723a784b0007723b884a00084a76376300076384b76300077276484b00077276376300084a84b84a00077276084b00084983d84a00075e761, 0x7723b277c00077976084983d76477a38877b77c77f7677a478084d3a73b278176b78484f7851ff76b00077976084983d76477a38877b77c7a077f7677a278084d7a478176b7a578484f7a67857a77a80774364101ff7a40007793af785785, 0x3863dc8368500001a48387a57a67a70794877a80007341a311107a3867a70001a48384607a600003603746b7a500084e17838274078400077976084983877a38877b0ee44d1a476b3b63b777f1141a638278100048248307977f00075e1a41a4, 0x4003ba03403746a8570002292003e94281a48560004884861168550003e23e30d50d34428540007793a73b220385300077976084983877a38877b78176b1a47a844d8500ed1118514654883bb83605e3a13f34731a585200048848707b851000, 0x83683c4657840007793b13a685344d76b77a38877b8573d78580ed1118594880370773ba47305e85700075f38877a77b0ed44c46b11103676b3b78590003863dc03785800044d7793b13c877a77b8540ed1118553e84650770d447344085605e, 0x83644c74c84585785a22b85b3f13e50ee1912023e344b43b11785c00085a8523f522b85b00085217a85a0007723b18590003fc3fe17a85285700075e18f1a340485200077977a38876078184677b84973983873c3c873e73f78476b8521a4857, 0x47b47c05f85f00085d44c3f383c85e00075e18f2853e885d00084784876376c85c76576a76684d85c00041b41c84c84b84a84784874c84576b77c78485385744185917b3fd3e683683c85205f44c47f0ed0ee3e23e385c0d13c385c000847848, 0xd03e90ee85f0f005e3920cf1118658660000d011243f86500038739d0d08640007658638630001a483886246511183c38686300028583639c86200084a0ed0cf47d3b50603b500084b84a74c8453bc3fb0ed17b85f8608610007723a6860000, 0x47d85f0603ba86303586685086800075f38886476084983d7647658620d08661123e93a63b70ee05e84c47b41d83a0cf38639483c86600044c4654880600353944483d68670773963940001131174858670008640d03e905e0ee84c84c000864, 0x3e00d54432853dc0d011243c4651177a748686a0008380353a286900076376585c84b84a84784874c8453e717785e8618363b53d686886606047f0ee3dc83803586486100084a84784874c8457638633bb8660353dc86600084784874c845763, 0x42747d85f3b50608603b42033b400085c76376584784876684d76a76d84b84a74c8458611ff3e417776e38586986a0cf86c44385f20386086100075f77838876084977377586b7770ed0cf11142786c00075e77686b00076376584784874c845, 0x7a3e286786600084a3e33960d206043247b0ee3960003b486185c76376584784876684d76a76d84b84a74c8451ff3e442317776e38586911344b3b54432853dc1124654867a786a0000d520328b3c53b500076376584b84a74c8451110cf86c, 0x3b58360ee4593e20ed39600077277a3b400085c84b84784874c8457637658613b486a3e717785e3e43968662854468682003960002860d03c886800084784876376585c84b86a3e717785e4263b486184a74c84511344886886606047f4710ee, 0x47d84d06076a3bb86276c86685c0008663c846546c07845e43828720044686600028686143f86600003507845e86100074c8453b478477b0ed4810ee05e38785c00084b84a84784874c84585c3963b477c78477b1ff4413e41773853fe3f90d5, 0x84784876684d76a76c86e06047f05e22938d86e00084784874c84576386385086a28686e00076376584784876684d76a76c74c8450d011286a42883822940586d0003e939d05e86a00039684a84784874c84576385c7650cf86c766111427865, 0x20322c8573e617b74400084b84a74c84584684784839685c86d3b473973c76b77c78477b73e73f86e48147f3f906038685b41b1ff1777457407423960007427447420000ee05e38786e00084784886d86e85d4813dc05e83838786d000763765, 0x3e442317776e0783fe86983683c46574400039684b84a84784876b77c7847442281ff4414403e44231773858573fe3a23fc3b583683c85c07846346c2894871130353d440186f3850001a707911538486f00046b46903585c00084784841c41b, 0x3a587287120044643e0cf2853e23e33dc1171904873c21a31900000d01124280ee87122947b47c05f8720004154170798710004874881a987000076376583c84784883676684d76a76c74c8454651128663dc0cf46500085285a22b3f1869000, 0x76a76c22876d84a74c8458647441ff39b1903fd17b86085f86c3c20d00ee3e919000084b39638576376584784876684d76a76c22876d74c8458647441ff39b17785e83683c8694658618701903f222c19000075f3887607347617627647653a6, 0x83539642139b39b00017683986828583a39b0008354201763853960001fe2273e938500084784874c84576384a84b39638576576684d76a76c2281908381a48637a840586017822c3e43f21ff17b39b19000084b39638576376584784876684d, 0xed73773874473d73b87600083f3858748750003fe3fd87387400042142017b87300074473d78d00017684039b78b74478c8351a441a1113cf0d00ee42839b00075e79179079244774f78b74e78d74d74a74b7440008401768384051a47a97aa, 0x75675975a46d11439048248311546d0001768384051a411475448346d07b46d00046d47005d46d00075e74e78d00075e74d78c00074a74b39b00039b38538500084084673873b78d83538587587478b78c83c41a1123cf8760cf427385000846, 0x83683987c00042275487b0001a483c85187a0003de75a0d387687843507b1154848790001a475840575583887787800075175387700042b0610f147d8760003b13900d38400008433b83b617638539b38f78c78d74f7508387524053c81a4754, 0x1ff41e87f00084346d3b03b673784638f8403b817639b78c78d87987e0d34410d243c07b11548687e0007793b03b84058383d287d0382893d34410d10d243e43c07b87e0007884684663b63b803487d00084373784639b78c78d83487a87b877, 0x74a74b78c78d3b83b63e03e288187d7513d275328903887b4413d31a40d20d143e43c07b88100017641f3e03e283840a4051a411442248343307b4360d11ff4000343da83628a3be3c03e88732268810001160d43e844522687f880000418203, 0x1160d44153ee3ec8828733ee0008813e805e28a4548830004804810618810008433b846d73784638f3b084087c3b617639b78c78d87987e1a41144224334824830d207b1154360d18808813be3c088287387e0002262023e8882000737846779, 0x1113bc44e22b47b0ee3dc3e32850d144644e0003c72854460d11ff3cd44e0008431763b63b846d3b073784639b38f84078c78d87987c87e3c838d83803587d87746787b0382891a43d34418510d18833ee44e45105d3ee0003ee2263cf3ee000, 0x3bc4460d18630003ee75f76084983d7648383b83a53887657661a484d40544d76a84f1782293e420044e3a687985a1793fb44e00075f3a539946d20144587900075f7608493880cf2852023c746d0008381a440544d2291783e420085e87a851, 0x3993fd3c20cf1113f087086820007843839900083685a83c8523998662023990007793b087973784638f84087e0007793a53b03a63b120187900076376584784874c84544e8381a486340544d17822985e3e406020047b86c0ee3dc3e3836285, 0x86484977583d86b76477776686684d76a84f3990d03e93f00ee05e0cf28547b47c3c785c06122b03845939900083683c85c85103886146c86600087e75f3887607733a53a63b677884977584c83d86b76477776639984d84f76a84c000864857, 0x38539b78c78d74f2864050d21143ea4230f005d47f45a88703441f4001778880008341fd22b3e88870008853c72858363f088600075e1fd1753f088500047b47d05d88400084338539b78c78d74f83587587500075f3887607733a53b63b8778, 0x8813e844c1fd0d41168741fe39d43a07805e85c44803803546c8860003fe3fd39987584338539b78c78d74f38f3b83b68863c21fe2868738883de88905d47d8870f13a905e88a45a03888600045045828688a00047b47c0f18890001fd1fe843, 0x7a73f043a46d88d0003e442376e07707803503446488600084c39984c0003998433853b63b839b38f78c78d74f88688b88c83711648448207739900083485288c0008348363c788b0003998433b63b887588438539b78c78d74f38f8860f285d, 0x3fa85105e07847388e00074c84576376584784876684d76a76c86386419088d0354480770784884867a788d00074c84576376584784876684d76a76c86386446588d1123c23c80cf2003f088d0008633fd84784876376585774c845405870200, 0x2860cf48147f46539c06046500074c84576376584784876684d76a76c86386419087283683c46586148803507744887200076376584784876684d76a76c86384c19076d74c84586488688d41d3fd3fe17b86087285f88e8720003873c20ed111, 0x4628910002013833d717928a3ec8900007403bc88f0007723b688d0007723b08860007723a587200074c8454653b477b76b84784848144d0ed1121a43c23dc83686d00019084784874c84576376576684d76a76c86386484c87205d86a86d05e, 0x3ee44e87975f8930838178270008076ae81700082a80780700082b80780700080782782a81782982d35f8070008278288170000810833b80830006ad0810810008178276ad6ad0003b63b807f89300007b1154868920001a48387a646a115038, 0x3dd3de11e8960006ad11e11e0003b63b70818950006ac82982b69d8940006847e637d82b00068468d3788290008070048280007b56957f10007e668d68437c37769c7b50008077f168468400080768d68d0007b568d68d0008077e667e7e6000, 0x3c328789c83828875175387b1a443c0791174868970007a546a89c0007793b73b139007f3b23910d589b0003df3dd11c89a0007b589489589689700108389889900039089811e8980007493df39012089800080700100100008011d38d897000, 0xd41114278990007797b589473717684689981782889a89b8973af38e11d11c3c83913e38383d303846728828789d8970004424460d489d00017689708007f3ad89700073784689b77989317639b78c78d08089707f3de3b23bb3910d54411ff, 0x1110ed4734880773a73b22033950003e23e312089a0007793b13953ba89a11e4423d703789b46b3950007790362893b189b00039511e0d53e189a00089776b78177977a38877b7b58943b03a58990800010833a63b12013a500039311e3e20ed, 0x46b0750003b73b903379f84107544c3a50003b73b97880330330007798977608493887b589476b39581782808089307f3a73b23bb7a83a63b120339500077989776084983876b1a444d78177a38877b7b58943a50813a63b139508005e00189a, 0x4244490d403639c43803746b2883f043f1a40750007923b63b747d3e13e31164824244491110d403639139c06103745046b8383a62882863af3b90003f03c20d43a60004003a841e4131164824114244490750d42013b73b6445443036037288, 0x25a5228a00007e625a25a0006ad2ce2ce0006ad2322320006ad11f11f0007e668468868237c89f0002d92de70489e0002ef43f72f89a0007e62f043f0007e62ef2ef00075e01401400040084e3e13e30f20758342267923b73b63b9485079482, 0x6952d92de37070267e1c32dc36471a37572d82b7337326fc1e315951871800071967e67e00080768d7c667e7c87ca7cb7cc7187cd70270336667e0007e637037000011f2322ce5228a20007e668437c8a10003e13e355e89e89f6f811f2322ce, 0x3608a40002d92de7021c32dc6fc5187b515a2f411f2322ce5235180006842f42f40007337321e31595185180007e66842592590008a269c3522532e95b98a300068d2e92e900068d25325300068d3523520007e635771900089a8a125a8a289f, 0x89a1a483c71872f82b7198a325951889f6886b42322ce5b07337327010b11e30252dc2da4db7031c751800011f0d41163592f45b052333215a0cd61d2711eb5b55b00006843593590006847e668d6ad8a46886b936068800037c37769c6d6, 0x1650006ad35f8a80006ad2c72c700080768b8a700075e7e61a01a00006ad17d8a60006ad0180180000d611e8178282901af5945291651ee20e5688a500021e25a17059459400075e7e61701700007e621e21e0006ad0d60d600011f2ce540718, 0x43a1a43eb3c13f67493918a051871889f8a55400188a616525a1705946a569c5052fe20e1c355016500080768a55000068d36920e0005407187b569589f52916524020e2455054897021a00958a38a737067e36471a3756b12c78a855063c0d8, 0x6ad6847e668d8a435700082b7b58a06ac7337321e30b14ce01b0642f003c03c0007e62f03576242f00005948178281af8a00006ad1b15940007e632532500072f72d1535180003e31113e183c3e80d42884442873d305f03645789a037116, 0x6a62b04600024020b70162b34420b0007498a94a448918518500075e1851850008074a44a40000250226fc8a900082b1a405f0810392f063706414d50f8a50006ad03903900035737c2605b08a30006842602600007e668d68437c3776d637c, 0x37d69d6d735e8a90006847e67b97b90006847e67b87b800068d7b77b700068d7b67b60008070050050006ad81868b0008076977c668b68c69836820b00071932582b0367497337321e30b18a548d15918551f20b4a40467016fc245185000046, 0x43a1a43eb3c13f648074939116551882b32503c11f2322ce8a37331855948171af68169b20b8ab00537137936b6ca6b535e1650007e637137100081768b00520b7b67b77b87b97ba6c18a981935e8aa6ee8ab0006ad3608aa00068d7e6684378, 0x7cb7cb0007c67c87ca7ca00082b3718ac6968ac00082b73237171724b34b2e15ad52006413d48d7121598ac00082b7335948171af68169b20b8ab00537137936b6ca6b535e1850003e31113e183c3e80d42884442873d305f03645789a037116, 0x71a8ae8af71e68a3737cf0008076ad8b07d07ce68a6b081881968a0007cf7ce7ce0006ad6996d28188198b000068468d7e68af8af0006ad8a46956c93608af0002ce23211f25013d2e65208ae0007027031308ad0007e668d7cc7cc0007e668d, 0x3f648074939189a16504672f72d5188a125a8a289f6951313703757c667e71a8ad70436404600089a83c82b32571903c11f2322ce8a37337321e30b11858ac7c67cf8ad7041317016f82dc04625a5ba4db1630460007c667e7ca7cb7cc8ad364, 0x2bc1dc5874db0007b510010000011689f6951001312502e61654db69c12d2532e952a1000003563756b16202bc7d06d269981a68b4db0007e635635600070281c16500005f0364570372883e13e383c3e80d411643a1a43eb3c11114442873d3, 0x4db7027030934a408158736636871a4db00082a6975870007ca7cb7cc67e7c61c32a236471a8ae8af71e4db68a3734db0007ca7cb7cc67e7c611643a1a44448ad1281c32a23647ce71a1007cf8ae4db1000007ca7cb7cc67e7c68af71e68a365, 0x2a28ac7ce8b18b22bc3261dc5721000007d06998b20002902fe5688b100082a68c8ac00080768c68c0003646986907b636b7b77ba7b87b982a0008076986980007c674970270336709371a3685ba08111e4a46200008076975ba0007c674911f, 0x7ca7cb7cc67e7ce7c67494db2902fe1af5680433084fb0815878a736671a1ce2ac5694db0008074fb4fb0007498178b208111e2bc3261dc5720db0434a44db0007ca7cb7cc67e7c611643a1a43eb4441111004db89f7b56958a06201c330d, 0x7494db1c51bb8a708111e1b38b38b23723261dc71a6084a413189f7088ae36571e4db00067e37271a2bc7c68a708105f04308a62048a29413460848c0ac60800067e7c67492902fe4fb62008a71a3152ac5698b300080777967e4fd4a70bf620, 0x2ac5691000000937c674962036611f5ba4a40814db0007c67047ca7cb7cc67e7ce4db2730bb60862011f2322ce8ae51f8af24568a70836537271e27300089f7b536769562000067e71a7d53727d07d27d46080007ca7cb7cc67e7ce7c668c704, 0x61b2711eb5b48b40007d483c82b32503c3717172322ce37c2605b08b30008af37024b34b2e17d23522532e95b77d40006ad2737d200069c6d636027300011643a1a48853eb4441117c667e10070468c2735507038ad2902fe1af4db71a3151ce, 0x5212461496d315269d0644998b30007e62462460002e98b88b80003522535b78b800031c3532ea62d8b700068d2ea2ea00068d35335300068d31c31c00071e71d3768b600025a8b48b50000d41168a13562ef6956c98a22322ce1530c85af332, 0x3910461008b30460008b337024b34b2e18b58b88ae69c8b30007d40d411637024b34b2e18b869c8b511f8b50006d669c2322ce5ad5203320c26172711eb5b28b50007d48b37f18b572e11f2322ce0ac8b631434c2e28b77273522532e98b864e, 0x2ce8a38b48b58ba0008b58b972e7273768297157323808b500082b3717178b900071d71337172e7273808297338b50008b58ae8b40007d425a3708b48b300005f0364570372883e13e383c3e80d411643a1a43eb3c11114442873d33f6480749, 0x8ba72f8bc24b34b2e18b48b869c8b40007d47f18b92322ce37c2605b08bc0007d48ba2538bc24b34b2e18b88ba0002e93528bb0d41167f18b96c911f2322ce72e5ae5218b63321490c434c2e265661a2718bc00068468d3778bb00069c232, 0x7327331851e30b12c654b71a8ae8af71e68a37354b00072f82b67e1ce2ac5774c25898ba3735ba72c08129448d54b14d54b00009b09d71a8ba00071982b83c7b58a003c69c6ac7327333273522e91e30b16a24ce2cc0646508b40008b38b48b3, 0xb12c657768a8af1378ae71a1ce2ac5084c258911015906e62118500082b7322ce11f0360e63738a571748d8ae1597125770003e33e11160d428843a1114442873d38b37ca7cb7cc89a67e7c60371a43eb3c174939172f82b8b411f2322ce8a3, 0x48082b03c7327336ac3271e30b168a4ce08103901807c0648178285875965af2908ba22522d5774ef71a25003c0003151ce2ac5695770006ad22d22d0006ad07c07c0008a17ca7cb7cc89a67e7c643a1a43eb44411f8a251882b1857327331e3, 0x5502ca0550aa3646456b33615af0006ad2052050004c27302c232c1e05744c20001e30b12c64ce4c20818ba5874c200068d7e668437837d6d73780007327331e30b12c64ce4c20818ba5874ef00069505f3f68a07ca7cb7cc67e7c6036457037, 0x1a43d33c18743eb0148853cc4121a944b45f03645703739e04642b8b37c667e10089a54b8a135625a1858a069503c72d51837571a1ce3152ac4ef82937869d4c26aa5af0460005af8172fe2905775af00005f08111e2945772052ff2fd522499, 0x3888853a838941e3fe3fd3f03c217917b62140d40440807a1914114143981132873df4440d46450002850cf74f74a74b38174d74e6210003e13e311648283c1117493b73b605f3f64803e80d443739141140038984e38d3c83ce28844443a287, 0x3b73b605f48022783c3f63e80d443739141140038928844443a3eb2871796453c63d341e41242b1a944b45f0363c54570378b339e7c667e10089a54b8a135625a1858a069503c72d51837571a1ce3152ac4ef4c28293786aa69d5af03c000749, 0x6207047021c730d2a28b115d0008178282907b56956a36803707c667e57771a6207047021c730d2a28b11000006ad15d04600040084e3e13e311648283c3e80d443704603c3db2874444421fe03c00084e0461763c13873e33e1116482111749, 0x8293532ec31e5af6236368a30641dd0aa4cb1000006847e68a38a300072d72137d37b7338a30007327333805af0001d62b531d56a54b0007ba7094ef0007047021c74c24c200030d2a28b14c20007b67b71850008178282907c667e8a757771a, 0x1e50018a96f21262d55244ef00054b4ef7097b95777b871a1854ef0008a536e72a0a51d814848b8b300072b72936e8a50007327331e30b14ce4c20007b569589f8178286a86af2cc29010015d1853623707b88a769c7b94c236e6204ef54b729, 0x7ba71a7b91857b88b40002f535a3787b56aa00168b8a980a8083392d18095b522d81b6be81c8090007b517222559680900075e68417217200080780880980800068435a35a0006842f52f500082911e23289f1312452de8a58b36c28a822d4ef, 0x7c636280900083405f3f60140363c503748023220504689f7b56951000814c24ef6208091e58b47c63624ef0007047021c330d2a25688b400082923289f8344ef8091e58b454b72b20e7047021c330d2a25684ef0008b46c168e8a98b4000577, 0x20e2e95211497c28be72954b8b07ba7c07bc7bc0007bc7be7bc0007bf7c07c17c000082936a7018be0007c61857b87b98bc54b70e72b5778293532ec31e36a71b6236891d209d13c06448a8bd00068d36a36a00070a7ba8bc00089f7f16208b4, 0x7327337177011e38bd36c7038ad6fb1c55061401400007c168b68e5503658bd0008af54b7c168b81768e0815774e671e0512e43166324e60006d88197c10008b457771b1d209d36613c48a8a70817be0008af80911f7c61857b87b98bd8bb253, 0x11e0811521dd0aa48c7bc00080782170a00084e83403739e80911f2ce8ae7bc8b41401312452de51f14000080911f7be71e8b414070e54b70a8bc7b97b81854e61304db1400007037073654e60008b48af38984e8bb2532e95211494e6729829, 0x7bc7be71882172e8bf7cf58b3711c871d8c013c48a71800009b09d71c8c000075e7e61c81c800072c72e3278bf00025a1538a28210007f18af4a40956b23616f33052d33398096f772e2dc1537187180007193256298090002ef43f72e7be000, 0x7e66842ee8c400032132563172d2f42f55af8c30007e66843213210007f12ce8af81738984e7be6b26f636125a8216308a26e20570e64e88c200011e0810931c51304898c10001312452de51f7cf0007f18af11e0816b17046bb1c330d822, 0x8c20007c67188008018038050007e68038030007e68018010006848058000006848007180007f12ce81711e3b708170a84e83403739e5507187cf8c17072dc30e8c27bc8c36308c48c563158b2231635bb16300068422322300075e7e618c8c5, 0x7c572e8b92602f415a5237c30007f06b17f00007c643f89a7be8b67bc3637f06f58c60006c27c28c30006847e47e400068d7e27e20006847e07e000068d7df7df00068468d7ea7ea0007e67e97e900068468d7e87e80007e67e77e7000685806, 0x6b17067bc0956f708a00075e16716700011e08171e71d8c01d213c48a7c40006b067f81968b67f0007c67c77c97cb7cc7e77e87e97ea7df7e07e27e41857b87b97f12ce8af11e7e57eb7cd7bb7ec7bd7ed7c07ee8c37c37ef7c48c67f07bc821, 0x7b87b97c367f7c436337131434c2e28b708a13c71b7ba0bf7c53792b531d7e46325f41ce7e535166608a00068d68435135100068d6842e87e50001d62b531d5737e400072b7268bb37e3727157c50007c681711e08184e52016723948a4e108a, 0x48044228729081708111e29442b08a8ae25013d2e67b50034c249752037835a2f516309b0482ca59667063f64b1e33333033056616f036100300068432b16300080700300300081784e83403739e28744b3b73898af7f12ce1637c68051858c2, 0x3c652054516921518e6335430eb0ea6e718e0007e510054263258e5080e018e00075e68418e1000000370368ae25013d2e610000600111e2cc52008a00080700600600084e4271fd7378460d47793b044c0373b70363af2881a43eb83405f3f6, 0x2f42f51007324dd7330b154500007905f3f61a945f44c7f12ce8af03644b18e13c0df71b5452f42f51007137330b166163448d08118e0008af32b1105a967c1ce19c69866100075e19c19c0003c663332b54e5232255450000eb0ea6e732b000, 0x54566166658e0df48a5080810056380641106251890008af6ef7f111f1a11725236667c36c97332332d03785b533966600067015a7317c30008bb8a182982b7276700001e31e07306e715a66600075e6841a11a10003c632b54e523225661000, 0x6905bc21c0030008c70ea32c54e8c80003162e46338c700009b1d013c48a8c60006928c26858058ac18e0003e13e34270d41fd7793b007983405f3f61a43c11a945f44c7f12ce11f8af7378463d33913c60140363c503744b3873db18e027189, 0xd41fd4427793b03af3b72873c63db07928843a1a43873c13eb83405f3f61a944b45f03739e7378463913d34ef0140363c548038914000308a8af7f111f2ce18981968b8170817c418e8c671b3162e48c87e52f42f510063273332c58e1ce169, 0x1591106b662e7cf8c134c4e67d67c40008347e52f42f51007135a97331ce1695bc25370e70c37b1890000390d60378ae25013d2e67b54c252049782982b3782f504869d2ff2fd2ca6a763f32d1400008172ff2fe00508a0003e33e184e44c427, 0x7c42f42f510071373348d0b11890005232601727137c47c400052348d64b22505c7317c40000810af48d64b00032b0ea0eb8196b668b7cf8c18c24e680532b0007f12ce8343f68c671d8af03618964b7c45232601725a948d1ce0b1715189000, 0x3c63db07928843a1a43873c13eb83405f3f61a944b45f03739e7378463913d34ef0140363c54803890030d60398c608a14071b18900300083405f3f60140363c58c671d1892e418900005f4808343f60140363c58c671d3167f12ce8af18932b, 0x48008a4422877378463d33913db2881a43eb3c18343f632b09b1d013c5456616668c771e63431532b0005a963367027651c5890cd63400071d3162e463432b00082d6f018900080782c1400003e33e184e44c4270d41fd4427793b03af3b7287, 0x35948a68a081714008a11f8ae68b1af8af81900520b6ef18932b71b6cf09b1d013c2335456616666384f12132466335a92e22df6705c28a251c14d0030007e62df2df0004974f108807e6f34f10008af81768b8193e13e30d41fd7793b005f, 0x6340008af6d01b630429671532c1e02c25714f10002602f415a52332b0006ce81914d0003e33e184e44c4270d41fd4427793b03af3b72873c63db07928843a1a43873c13eb83405f3f61a944b45f03739e7378463913d34ef0140363c5480389, 0x7f171b6c66ce14d11f2ce68b81769208159432b4f109d4e454521521500042784e1fd7793b70d43b08170816927f111f71b67e83439e44c3894e416754548a1046346385a926015a5235450007f111f1a11721e067c5237c36380000ea224523, 0x14d68b8176920814e454571c6d104a3052d35a97322f532d63f5450005941e215964b5a900034c37104c72e72f5af35a2f532d62e5450007b52602f42322ce5bd4f100084e8344270d41fd7793b044c03739e3b705f3f60140363c53af4428af, 0x84e44c4270d41fd4427793b03af3b707928843a1a43eb28783405f3f61a944b45f03739e4ef0140363c548067e21537024b2e14f15455bd2ce0188a64c282b72e72f1de0ac4cb2150002532e95bc5bd00069c7d211f54554500067e6c66ce, 0x5456c66c268a73237237a7257287e463800011f0d611e8a015d6340008341853702e17b84f17b97ba4cb5bd69c7d211f6c66c25200de54573237a5a972a08a2ec31e6320de00082982b7275450000372ce0188a64c282b72e72f1de0ac4cb4cb, 0x55e0000372ce0188a689f7b54c282982b69d70b2cc8b35507043644f10000372873db8343e13e34f163825a2ef1372ce0188a689f4c282982b69d2cc5507ce3648b289e70437213151855e1370005205221371370002ac3151ce8344cb5bd7d2, 0x2873c61a43c10140363c53db8343e13e30de7c67ca71a7cb1ce3152ac7cc6341372e44f155e7cf89f6886c66cb68a6d132b3392d13722e06b923363872f6f882b3647337326fb1e332c2c25740de00025a8215b472d719638000704702364, 0x4a425a2ef82909352c8b35d41525870de00082982b7225870002ce23211f13189e24551f5740007ca7cb7cc71a7c689f6882ce6c66cb68a32b3726b989a2332d06f882163872d33982b3736ca4f10007c655e3647038ad0933684a4587081137, 0x3708a27f16340008af72f72e5743765d400071d71b7ba7bb3657bd67f4f15740007bf37e4f10007c64f155e7cf4cb0002873d33913c61a43c10140363c50373db8343e13e30de24b7c671a63455e1374f189e5747cf23d1317b58a00184cb4c2, 0x8af6c632b4cb1857b87b97ba7bb7bd5747cf70470620e36336a7104cb0001857b87b98b97086ff5d425a5745740001857b87b97f12ce11f8af0363c52ef8216345744f137667f5c236c0815946385740007227241481d70a348b63800072f518, 0x57470e1d637931d7305a75c21670030006c66c215937a72872a3532ec31e5bc63262d64a2510d61045305c200068d6842512510002532e91495215740007f12ce11f8af6c632b0363c54cb36413767f8b937289a72d72f8214cb0007f12ce11f, 0x84e3e13e303c41348544c4278341fd0d47794423b03af7373b728705f0793c63db4803f648241128843a1a43873c13eb0141a944b45f0360373c539e8463913d34ef0032150de8af7f16c66c211f2ce32b4cb71a71c7151853162e47b87b97ba, 0x47e17611648247111183c0f17493fa3903b622785f00300001447347e1164114710f122a3cc0140000f247b47122611641301400084e3e13e300301441311648242483c0d43e80030008343e80d41fd4247793b01163b7485079014000400389, 0x47b2280750000033e13e311648211183c7493e83b73b60d442443705f47e4802293c83ce1ff44444228603c03c00078884901476074403c00074f78901474a74b38838174d74e01400078a0cf0ee1fd2273cf0140003e13e384e075003014473, 0x7907b48603c0000033e13e303c48547344c4270d40333810793b67497790cf0330004824373813810003e13e321538b3ce07b2292008553e91a43810003e13e31ff0de43974939107b2150001110754270d40cf4404421ff0de0000ed0f247d, 0x2883980030003e30338413b63b73e10f20034cb1164490364240d448283c39c03746911139147107b03c4741a42283c13c63811913984ef0003e13e34850794824244710d44383811ff0de43d39107b4cb00038b3ce03c2292001a43e9381000, 0x3c144a1a506105f4743b90003983e13e30de17774974a3883c13af74b1a417678c40578d83874f0330003e13e30030330f28413b73b64cb11648242447144911183c0d403638839139c03746946b3b922640b4ef44a06147f2293ce87483a192, 0x5f47f4ef0003e13e33b98563ce2280de1ff74974a3883e774b17778c78d40b1a44cb83483c85287374f3bf4420d40d343b3b90003e73fd87417b4020364490f24310d41fd4424cb00048741783c17b3fb40b00000339803338b3ce3c6178038]
private def c_0_1 : List Nat := [0x5743c84cb83874f7517534477544cb0003e73c84cb8348733bf5c20d35d443528674f4cb0003bf3ed0d35d400044444228674f5c20003e73fd4cb17b40f4cb0001ff2282292004325740000754310d40cf44207500038b3ce3c622903844a061, 0x5742003c85c20002884693ff4675740008383c117b3fd8363ff00039803317779f7a03c13af1783c88383ff7a10330000f205f47e4cb0003e13e33b979f7a04ef4cb3983af1773c11783c88383ff7a13b900079f2281ff07574a38874b78c78d, 0x4143c63e13e36343983af19146746928585d4430f220142463400038b07b4144843ce3e13e33812004cb4240d42014456340003e13e33b985f4cb4244490d403640244a5c238b3ce06147f22775f38841d0ed20142f4452003b90000331ff446, 0x4674698363e839c0f20374496340003b93e13e338b3ce3c607b03c4841a43873c107663438a64a3812004cb4240d40d34450760003983af19146746928585d4430f20d342464a00038a3c507b03840338a0003b938b03c07b4841a43870763c1, 0x4768420038460cf7374423af7601ff84938b4ef8360613f83f34781a50750003e13e33b90760364490f205f4cb4802293ce0332281ff42607507b7493910330003b93e13e30760331ff6340d443921544207b79f0cf3910760004462003c8288, 0x1168424423af1ff3ce21538b0002151762150004402003e922722942a47c05f21500085f47d4ef2280760003e33e13a503311684207942747644c0d405f0753883916210614423af42a47f1ff2273ce0750003e13e33a50331164270d444c079, 0x330003e33a50330793e10750f207611684238839138b3b92264164ef3ce3c622703847f44a06138b0003e33a55c20383db3d33ff4ef00040446122603885f47d3c62283b90003e33e13a50331168420d438b6211fd40438b0003e33e13a5033, 0x35238b2e962d07500068d31b38b00020b2cd2312cd0006ad2312310007c667e6988ac55e7038ad2dd24451f2cd0006ad2cd0760007798977608498387813c83953b684e89503317881782811c3820750003e33a53e10330790750f207638b0ed, 0x3e30f389128a3ec1933f41a540043c44144d2c31631e14be0300ad63903000080c80b6210006ad80d5c200037c6c94ef0003132e134b6223b90002f435932a6253a500068432a32a00020b2cd11e3950007f18280750762cd34b3702e131369c, 0x87a8511113b477b84673973c73e73f88f17841c2013e23dc89089243c44137803029703000044e3ee78174c8458447748383c884a87988d76b87a1a48511113b477b84673973c73e73f88f1783e23dc88687241c8908924620384642014250f1, 0x88689089189246228a3e882707503b06301a3953b94ef07d8af5c23a52014250f13e30f33ec1933f48086ef6f16211b681718e03023111e73273315b1e30b14d82f826452303000044e88d3ee76b1a487288678174c8458447748383c884a879, 0x6303b3953a53b98b94ef0303382d030207d32472f8b50300003561e12ef6293240007e63241e100035238b2e962307d00084a44e3ee87988d76b87a74c8451a48511113868728447743b477b7813e28383dc3c884673973c73e73f88f17841c, 0x7546407500080781246400007507500080781107500030230337c3786ee03b00084a44e3ee87988d76b87a88678174c8458447748381a48511113dc3e28723c83b477b84673973c73e73f88f17841c89089128a3e889246238682707501a, 0x80a8a881767c0008085c26ef30562162263955066600003b8084d85c26ef30562164a66100062263463936355064a00063436567e68e37136c6d76390003786ca6340003786ba6220008af46431334b2e135238b2e962d4d80008af7d2370464, 0x7df7d67e06d10006cf6cf0007d67d76616cf0007e67d86610006847e34b30001a485105e03b07566181366635767c03d3053786ee7327338aa15b1e30b16ca48d4b311803d0006ad1181180006ba1b08170011b36ca0007b58946ba0008086f0, 0x7bf7c47cf0001c312e4897c40004b36d167e09208970462071a13a1ce48a7bf00009978a78a00013a1ce48a78a00011e81782811c7890006cf6d16d10006d17896d10007897e278900068d7e17890006d16d10006d16f06d100068d7d96f0000, 0x2a330e1c481968b6392971b756d3057e20001cf12848a7e10008a71301327047e000067e4891bb18648a13c5ba2317d94e323b7df0007724e34e30008074e34e300023107651f7d900011e11c8177d80004b36d167e7896ca78a71a620702704, 0x4e04e00008074e04e000071a4b36d167e7df1307e07e181271e3677df00089f6887071c430e2a37e27e470a80580d36581167e8120003653716c169d36c81100069169682980d0002ff1b02915688050007e36ef8227e40008a88aa6f27e3000, 0x89242522a4628913dc28a3ec1933f467e78a71a7cf2ce7ca7cb7cc4b36d103844b07740043c4417c47047df0261284891c47083678af7e168a6f91500a84a21280008af71e3713737c67ca68a7cb7cc7e10007e01282315204e023b128000772, 0x80582682112800080782582100067e78a7ca7cb7cc4b36d18af7e171e68a3656f91501dc0a848c7df00019074c8454653b477b05d86d86e7840300ee76b1a48798511113e387a84784884673973c73e73f88f87205e38d22941c8862013933e2, 0x4653b477b05d86d86e7840300ee76b1a48798511113e387a84784884673973c73e73f88f87205e38d22941c8862013933e289242522a4628913dc28a3ec1933f467e78a71a4b36d143c4411280920427047df3676887081c42a33657e280d6ef, 0x6d167e46574c8453b477b19005d86d86e7848720ee05e38d22941c88620176b1a48793938511113e289242522a46284784889187a3dc28a3ec1933f484673973c73e73f88f3e303078a71a1288ad7027032442dd3667d95ba12800019074c845, 0x1b50001b71b66f31c400046574c8453b477b19005d86d86e7848720ee05e38d22941c88620176b1a48793938511113e289242522a46284784889187a3dc28a3ec1933f484673973c73e73f88f3e30307cf2ce3957d81281b31af8171280004b3, 0x4b36d167e22a1905ba8a782136623271a1ce09959c4e32148250008216c66b66208210007f17b589f8176a868b8197e269f69c37a6c26d337582100068d36981b16536736e6c27e200011e1b348c7df0001c46ef1b500c6f31ba1c400075e1b5, 0x46578487288620176b87987a84784839374c8451a48511113e289128a3ec3e88924253b477b84673973c73e73f88f3e339703032462706d8af71e7e11c468a72f72e0961dc1547df5ba8a77e082508b4b48264b40004b367e6d1365702826000, 0x20176b1a487939374c8458511113e289242522a84784889187a28a3ec1933f403844b3e33976414b433119b0fb06516411e0763615ad52006d13c4ef6cc3381640004b36d15ba8a77e008b4e048e16416400019067e0996987ca7cb7cc4b36d1, 0x16400081a81982700069871a11e07652013c0c08276063616cc2d04ef6f46f206d2975f06060006cd6062d026f26e00d6060006988276cd60633826f26e00d8270003613316cc5ad33806d4ef82700019067e4657840304e309969871a872886, 0x60600074c84546576b1903b477b05d86d86e1a47848798511110ee05e38d2291283c94b36d167e3933e289246203844b07740087241c88620143c8478488913dc3974410304e304709902671a1646061408175ba8a768b36616582781b1892d4, 0x3b477b05d86d86e1a47848798511110ee05e38d2291283c94b36d167e3933e28924628478488913e33dc41c87216423223189f7f16ba8218281408175ba7e06062372d412582c55e71a2e613c5251640002de24552482c00082d18935e35d00a, 0x55e22a1933f41ce14081720b5ba8428a77e021423c36813e2dd4e048a04463d35d1191895241ba23759c0440008171b01af0058420004b36d167e23223189f7f16ba8218281408177e025060623771a2d412582c55e84100074c84546576b190, 0x762cd1191b37ce36448a60813e6b33616c76c323c8af68889723d2de3314e00450696260440004b36d167e8af6888974e302606d5ad89700023d4e00210695ac8970006c26c637a23c0008ad70324411911900049651f0231190004b36d167e, 0x3954e01b704506956e5ac0f711936429b5ef60233123d00019067e0994b36d155e46576b78487987a74c8453b477b84784884673973c73e73f1a485111188f87288620189242522a89128a3ec1933f41ce8417ca7cb7cc03844b3e803004411e, 0x4419067e09946576b78487987a74c8453b477b84784884673973c73e73f1a485111188f87288620189242522a89128a3ec1933f41ce03844b3e844103023d1c44d401c01f6f201c0004b36d167e55e8418af6882d52c726f21623d2de6f46f2, 0x24f23b2ce8af71d5ba39568a37311e1b337272f72d48a25f13512952c01c00019067e09946576b78487987a74c8453b477b84784884673973c73e73f1a485111188f87288620189242522a89128a3ec1933f41ce04401c2d418301d4d401c000, 0x12900023b1191294e002151f04400077201d01d0008074fd01d00046578487219084784887976b8918417ca7cb7cc4b36d167e8862011a489242522a87a28a3ec1933f474c8453b477b84673973c73e73f85111188f0301ce55e09901c620250, 0x73e73f88f3e339703067e1283c916484101c71a69825024f1f17f18af4ef71e7e15ba2ce1c41cf3161b356e1290261836f16cc36101c00019046576b1a47848798518478482d03384b418300024f5ba11e4b36d146501d48a04482662268328f, 0x6ef62129764a1640007f131334b3702e169c35238b2e962d12800019005d86d74c8454653b477b0ee05e38d22986e78487976b1a43938511113e289246203844b07740087241c88620142522a84784889187a3dc28a3ec1933f443c84673973c, 0x3133144ef2cd2d03384b44d432a3592f462a2cd00071e71d71782b72f72e3764d40002d03383244b400080d63480816418381711e23129b2cd00022a71e71d1d213e09d23d49721429b00059c56e1f10c027752023d00035e80a1830005c2808, 0x3141cd69d31c1d559a7e800075e68d1d51d50003a507d3b94ef8b93382d032472f8b57e80007e77e97e70007e87e77e70001de1540ac0990266416026c782d3801406947df6410000881274916020007ba7bb4fd00075e1cd1cd0001282ce4d8, 0x8511282ce4d805d44b4ef71d71b3713141cd7ba4fd56e7bd1642d033832472f72e0ac1541de64128f3724f16946c87df60214082d28f0001cd3714d867f7eb3657ea6226837e729728f8ac7e84b619828f0004d86ef82203b70a7e82ff80d371, 0xe10001a47e918b7e559a59f1cd27c6685f435159f00075e68d18b18b0001a462d63e19f3512d001f59a6ef6f11cd1236687e82f47e90007337326417e80000b11e315b49264100075e68d19f19f00035238b2e962d6020001857b87b98911a4, 0x3ec89242522a4621933f43e84d81c403844b07740043c3e339744103024f1f128f31334b3702e12503c96026d654559f31c0e172b72a7271d83713251db7145a151d37b1356687335662f459f0006847e614b66800075e7e61db1db00068d0e1, 0x21b00054574c8450ee84784831c0e172b72a7271d821b3713251db5a151d13566852a5667e51db00074c8454653b477b19005d86d86e76b78487987a84784884673973c73e73f1a485111188f8720ee05e38d22941c8862013dc3933e289128a, 0x76b78487987a84784884673973c73e73f1a485111188f8720ee05e38d22941c8862013dc3933e289128a3ec89242522a4621933f43e84d81c434b3702e16025451db21b51d18b19f62d56600059a59d1c851d0003253218bf72f5af3592f462e, 0x84884673973c73e73f1a485111188f8720ee05e38d22941c8862013dc3933e289128a3ec89242522a4621933f43e84d81c46025458bc1db21b51d1d51d672b7e900087a89128a3e80382e527728f28f00059f74c8454653b477b19005d86d86e, 0x22941c8862013dc3933e289128a3ec89242522a4621933f43e84d81c47e919c1018411d359a38b1db1db00075e68d6841d31d300059b0e932a51b8410006840e90e900056659f1857b87b974c8454653b477b19005d86d86e76b78487987a847, 0x3844b07740043c3e34410305664ef28f1db4b48086ef16462181711e23127729b1db0003141cd59c56e1f10c027752027700056659f74c8454653b477b19005d86d86e76b78487987a84784884673973c73e73f1a485111188f8720ee05e38d, 0x81771411e2312f826415952301c00075e18718700074c8454653b477b19005d86d86e76b78487987a84784884673973c73e73f1a485111188f8720ee05e38d22941c8862013dc3933e289128a3ec89242522a4621933f43e84d81c45c21282ce, 0x86e7848720ee05e38d22941c88620176b1a48793938511113e289242522a46284784889187a3dc28a3ec1933f43e843c84673973c73e73f88f3e344103001c1284d82ce1c42cd1db6c659c1cd18719c63480d71c6021d21ce71d6ce37035e545, 0x36771a11800068835e6062d42372f882c7040922a24fb2f80007724fb4fb0007025362452f80006ad0b30b30006883574b36d167e3786226346ee7327333658268aa2d523815b1e30b18ad6ca48d82c11828f00046574c8453b477b19005d86d, 0x24571a60851f1ce0992ac3647e048a01d6b38a810513e28c3316182f80006ad28c28c0007021191190006888af4b36d167e74c84546576b11141c2014410d13c919007740011e0b311814081720b7e00f72f86ba80d2ce2322ad89701d702099, 0x76b87a74c8453b477b84784884673973c73e73f1a485111188f89188620128a3ec28f6884b36d13e88924412ce2323951198971982f87041c30922a24894e04b57e020f28c7e356d1b71b70001987ca7cb7cc67e7ce6888af4b36d14413672de, 0x6888af4b36d167e4654411908ac0ff70436771a0992ac01d1e42688972f80ff0006ad26826800068846544176b1901c30922a24894b51327e00ff1e428c8a84e06146bc20f19956d0ff00075e1991990006ad1e41e4000190465784872879030, 0x68b16581981b1180004b36d167e74c84546576b1901a478487985111187241c8862014410d13c907740087a84784889128a3ec3e889243c3b477b84673973c73e73f88f0308af68828f1181b76ba6ca0ff55070229136771a0992ac01d0ff000, 0x3973dc3e23e389246203844b88620142522a84784889187a28a3ec1933f403084673973c73e73f88f3e803d01c0ff8212317f189f4b36d14410d13c91b73672de24569c71a6084e01e12ef3640426472f800036e3676c21b70004b36d1817825, 0x28a3ec89242522a4621933f43973e303844b0303e803d01c0ff1c44b36d14410d13c989f8212310761192f87041c30925994e020f2f80007ca7cb7cc67e7ce19005d86d74c8454653b477b0ee05e38d22941c86e78487239376b1a4879851111, 0x42522a1933f403d01c0d13c92f82322ce11939703844b0ff1c47041c30925994e030e20d20f70720d00074c8454653b477b19005d86d86e76b78487987a84784884673973c73e73f1a485111188f8720ee05e38d22941c8862013dc3933e2891, 0x67e56d2977e470a29080501d80d2ad5360001302442dd7d92dd00046574c8453b477b19005d86d86e78487287905e0ee39303038d22941c76b1a48511113e28924624b36d18862014413e38478483dc87a84673973c73e73f88f89128a3e83ec, 0x41c8862013dc3933e289128a3ec89242522a4621933f43973e303844b0303e803d01c0ff1c44b36d167e4410d13c907740043c2f82ce23239511920d8251b32dd8122de2457d94e00bc0890424e35361bb48a04471a59c13e21721671d1bb000, 0x73f88f89128a3e83ec89242522a4621933f403d01c0d13c903844b3974b367e6d10ff1c411811e2310761bb11962263436501c00074c8454653b477b19005d86d86e76b78487987a84784884673973c73e73f1a485111188f8720ee05e38d229, 0x1933f403d01c4d81c42cd1db6c659c1cd1c818719c71c6021d271d37054521b7145a123c37f72301c00074c84546576b1903b477b05d86d86e1a47848798511110ee05e38d22987241c8862014413e38478483930303dc3e287a84673973c73e, 0x84673973c73e73f76b74074288f83685b3d641b28874503d00019005d74c8454653b477b84784884673973c73e73f76b86d05e86e0ee38d1a478422987287988639303041c87a8512011114413dc3e23e388f89289142543c46228a22a3e83ec, 0x41c21b00077977a38877b76084984673973c73e73f0d274074144074320174541b20d0003fd3861db1db0003fe1181bb1db00017917b41d1bb0003fa3f506011800041d41b1770ff00074c8454653b477b19005d84784801c83886e4810ed86a, 0x7b07748539700074c8454653b477b19005d84784801c83886e4810ed3f976b0ff85b3fd1db3c287988611221b3e01bb3832f83930000d38924250610f147f2f800078175f38877a77b0ee3e976084984673973c73e73f0d274144174320d745, 0x62d5a100068d68431931900080d63457128363f6332ca6330002720ba6277e806661800032a35967d5a10004ef31334b3702e16026d659f00012801a0633b95660003b93a507d5361e13562ef6243b90008b98b572f5360006ad301301000418, 0x8bc7108291457175198a11d71d67237258b664700068d1451450000ed1d31d959d38b0e15196330007e675e6841d91d90007e63113110008411d359a38b0e151961800063431334b3702e16026d65455a17327331e361863331932151d18b19f, 0x83886e48147f76b0ed3f903d0ff22b3c739341c1778603971283011857b87b985b3c21124793cb3cd1174024773860603fd8738564402f838344186a5a171e71d1d213e6183113176c26336478bb71751b1565a100068415615600071e71d1d2, 0x6c26ca16f7137307325b71d20492638292f521271569d6ce0ad2362d34a652811b0490006c62c432e5712720ba5546ca0002133175b771b16e7ba67d0000ed61851b31163363300015673273315b64700019005d74c8454653b477b84784801c, 0x3b477b19005d84784801c83886e4810ed76b3f903d0ff85b3c21392e21857b87b93938603fd47f22b87341c8564403cb1122f821b4791773cd1174023860603831933d44774413973c786a8bb35238b2e96476331c819c6023115a359d1d367d, 0x47f22b39341c1773cd3cb3fd87386026371b71324e8a17272ea14525652a2630001857b87b98bc16f1d60a12638a16477306333791d271526300072f72e7270ac1541de14549526300070e72b8297328a172f72e37616f0005a137174c845465, 0x3fd8733c23114956476331c85a36ca31771b70c1ce70e71537b49500084784883874c8456708a132a7275a52ea1452566ca52a2134950001857b87b98bc37174c8454653b477b19005d84784801c83886e4810ed76b3f903d0ff85b3c21392e2, 0x47f22b3cb41c1773cd1174023fd3860608608738564402f83831934774413973c786a49561819c32e1d04a632a3592f462e32e00071b70c1ce70e71537b4a60006c66ca32e3785a532e0001857b87b98bc74c8450ed0ff22b1773cd847848838, 0x3f903d0ff85b3c25a113947f3860603938603fd22b87341c8564403cb1122f838304926332e1e21e37316701567156331d24a60490005a126337174c8454653b477b19005d84784801c83886e4810ed76b3f903d0ff85b3c21392e2393112479, 0x2d01816ef13900019005d74c8454653b477b84784801c83886e47f4813f903d0ff22b39341c1778603970ed3c776b5a12e237104931334b37060254572f72e5af32a3592f462e04900074c8454653b477b19005d84784801c83886e4810ed76b, 0x2f821b4791773cd1174023860603831933d43973c70491390490002634ef13932e3384954b453635238b2e962813900032a3592f462a4950006ef6f11b632e00031334b3702e16026d613962715619b6f12630006273386d638b2e963e156000, 0x3973c731334b2e16024a65456477327337e81e30b14cf48d11b5a100032a3592f462e4a60006ad2922920007ba68e26300003d39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c2112, 0x85b4a619c10158e1d351958d0e15a30002e218771e71d09d2784b627800001c03d39386046576b84784883874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd1174023860603831933d4035, 0x22b39341c1773cd63359751955155250811b51900068d68413f55100051918b19f16e5515b30fb5190001d31d95195900e163300019005d74c8454653b477b84784801c83886e48132a47f76b0ed3f903d0ff22b3c739341c177860397128301, 0x3cb3c21122f821b4793cd1174023860603831933d45c280862164a2d38175941857b87b92632076f11283015a33110dd51919c6570fb52555416916900074c8454653b477b84784801c83886e19005d76b4810ed3f903d0ff85b3c211247947f, 0x3cd1174021933d40355a12781698bb8b972e72f0ac1541de4cc48c49111b16900053654516916900074c8454653b477b19005d84784801c83886e4810ed47f3f903d0ff22b3c72f439341c17786039776b35932a59f3026ef85b3fd873856440, 0x2ef3561e135238b2e962f27800084784801c83846576b74c8453b477b86e19005d4813f903d0ff85b3fd47f0ed38606039386022b87341c8564403cb3c21122f83835c20493c717739759f3028086ef62181759444129264a32e04021b479, 0x2632925942d31698a13701e13562ef2780fb2ec18b02a72a4b727d0490006471857b87b926364a0fb51919f5545901d91c851b58d0dd0fb00081721904e52648b11b12000255400080700200200068d10751900062f6590e121904e0fb49d0fb, 0x5c284784846576b74c8453b477b19005d01c83886e4810ed47f3f903d0ff22b3c739341c17786039759f1283011857b87b985b3fd8738564403cb3c21122f821b4793cd1174023860603831933d44410493020408086ef6f162120781764a, 0x2ea14554611b5562d02d36ef2ec0007e614f14f00072b72a37b27d00072e72f5af1690001e13562ef6240fb00019005d74c8454653b477b84784801c83886e47f4813f903d0ff22b39341c1778603970ed3c776b85b3861283015664d8049049, 0x7cc4b36d167e68a03d39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd1174023860603831933d43973c73a507d0fb6d654573273316937363480d27d14f43f, 0x47744186a0b50f759720b5a11b01b000077976084977a38877b3b83b07a48991120ee44d83839f5941b085217a1b00003fd3fb1b01b00007c667e69868c8ac55e7031c72a430f5685a10007c667e5508ac59700059419820b51b0000497ca7cb, 0x63963300068b23052125621a7c15a30007e610a10a0007e60e50e500004901c03d39386046576b84784883874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd1174023860603831933d4035, 0x494b36d13938603fd47f22b87341c8564403cb1122f821b4791773cd1174023860603831933d44771b05460e510a63531938b5a370a8175975505947e46332d323631f7283095541d31c058c1c000005031f48b19f1d86596db33131f000622, 0x2d11220235566350e502300074c8453b477b8478482d11225565570e521a6305bc0231e44fb0230006ef6f300c00e1ba1270883323022d07e849531f00074c8454653b477b19005d84784801c83886e4810ed76b3f903d0ff85b3c21452ea2ec, 0x39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd1174023860603831933d44774413973c78292ea1451c080d68924e2e436582655070368b30f2a48196ef31f, 0x86046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd1174023860603831933d463531221f3210e56322e418880d5a81b01d352258e0460460002ec0494b36d167e03d, 0x8564403cb2f83830492ec51b7ca7cb7cc4b36d167e68a21b1773cd1174021933d403502304672b72a1d80a514a4c948b1b002300074c8454653b477b19005d84784801c83886e4810ed47f3f903d0ff22b3c738b2e904604600004967e03d393, 0x4400ed3cb3c21122f821b4791773cd1174023860603831933d40353c72ec51b0232f27be89a8c502d1544cc48c1b002300074c8454653b477b84784801c83886e19005d3f976b48103d0ff85b3fd0ed3c211247947f38606039386022b87341c, 0x3cb2f838304951b21b1773cd1174021933d40353c72f27be89a8c502d1544cc48c1b002d00020b5a12920460000497ca7cb7cc4b36d167e68a01c03d39386046576b84784883874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c856, 0x6d167e80d37368336582670330f2a41c55681b00004b36d18175ba8a768b81981b16536671a1d209d13e48a14500074c8454653b477b84784801c83886e19005d3f976b48103d0ff85b3fd0ed3c211247947f38606039386022b87341c856440, 0x1174023860603831933d42e424e2362d34b36d10772f23973c75cb1b60843616bc6b71223026414957154c90004b36d167e55e6b66b171a5cb37f3743616c731f00003403845d2f20001c07041c30921324892ec00030f2a41c55681c00004b3, 0x3cd1174023860603831933d42e424e2362d30f751b3974ef3325b24c91ce09910548a4c90004ef04967e03d39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd, 0x497ca7cb7cc67e7ce51b0f71454b36d10772f224e2e43654e66f731f4c936771a6083646f931f00004967e03d39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b479177, 0x21f17156b1f772d65d0a810d48c10d00037c6b94c90006ad33733700084784801c83846576b74c8453b477b86e19005d4813f903d0ff85b3fd47f22b87339341c2368608564400ed3cb3c21122f821b4791773cd1174023860603831933d42d3, 0x55e6b171a71e37572f72e1de2be32856b1050000f767e10524736771e1050001ce09937248a72f72d13e37571d2470007ca7cb7cc67e7ce0f711771a6081ce09936472f48a6b335613e1053313615b45e12471050003374c97073322432dc5c6, 0x83886e05d3f947f03d76b4810ff85b3fd0ed39322b3cb87341c8564414401773cd3860608603c21122f83834791174770494b36d151b0460f714529221b4021933d40237ca7cb7cc67e68a1b02cc5502ec63370a7e42362d302d39731f10d105, 0x5d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd1174023860603831933d447744151b02d0460f71452921b02cc70a5507e46332d32362ec10514f25d5271226f16bc36102d00019074c8454653b477b84784801c, 0x2923830843616b20c714f72d4b10a82470001dd2be32856b14f0000e510a0c75ed0c700084784874c84514f43f25d52710d0006f16bc3611050000230497ca7cb7cc4b36d167e68a03d39386046576b84784801c83874c8453b477b86e190, 0x7cb7cc4b36d167e68a8602f821b4023860603831933d40772f23973c786a2921201b02cc70a5507e46332ec2d323610512210d2471f70c76f72432dc5245c70bd0924fb02d00031f72e7be1e135655a5275ed1f71f700014f72d1de0a848c31f, 0x1933d447744102d8175ba8a768b2cc81981b80d1b016524e1e43664e371a09902d00074c8454653b477b84784801c83886e19005d3f947f76b48103d0ff85b3fd22b87339341c8564414400ed3c21124793cb1773cd11747704904602d0237ca, 0x1174023860603831933d402302d59417c8170230000230497ca7cb7cc4b36d167e68a03d39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd117402386060383, 0x64744147911747704904682112050e1002926ba4b36d16a75501736332ec53510522e2d112252802d00003d39386046576b84784801c83874c8453b477b86e19005d4813f90ff85b3fd47f22b87341c8564400ed3cb3c21122f821b4791773cd, 0x8564402f83834410237b56ba8a082164704612050e02d68b2308195351731746e70230008478480237b574c8454653b477b19005d01c83886e4810ed76b3f903d0ff85b3fd47f38606039386022b87341c8564403cb3c21122f83838a01773cd, 0x3c78732305351731747301e300f3788a967c6f22d130733802d00f00032469c35238b2e962802d00004974c8454653b477b84784801c83886e76b19005d4810ed3f903d0ff85b3c211247939347f22b3cb41c1773cd1174773860608603fd873, 0x1c83886e4810ed47f3f903d0ff22b39341c1773cd3cb76b85b3fd8738564404413c21124791174773860608602f83835940492925a11200238a83576474b36d13976ba50e10000f6a75501736332ec5356bc22e2d112252800f0006ba35722b, 0x8a800f8aa6f439341c7e32368608564400ed3cb3c21122f821b4791773cd1174023860603831933d42d34414775940492925a11207ca7cb7cc4b36d167e5507ce2ec8b26bc6b212214f10d72d31f1540bd00074c8454653b477b19005d847848, 0x3cd1174773860608603fd8738564402f838344129259400f7e30bd0c710d80d8263651c070300f0006228a935e68910d00068b35e8a98196ee8aa0c700084784801c83846576b74c8453b477b86e19005d4813f903d0ff85b3fd47f22b873023, 0xf0004b36d167e16555e82771a1891d02ae3173061b856e1220004b36d167e1c055e71a1d02ae3175690bd0000233570494b36d167e74c8454653b477b84784801c83886e76b19005d4810ed3f903d0ff85b3c211247939347f22b3cb41c177, 0x3b477b84784801c83886e76b19005d4810ed3f903d0ff85b3c211247939347f22b3cb41c1773cd1174773860608603fd8738564402f838344186a0238af68800f14081720b5ba8a768b1af0bd1e428c12236771a1ce09913e4e348a24e0b580d, 0x74c8454653b477b84784801c83886e76b19005d4810ed3f903d0ff85b3c211247939347f22b3cb41c1773cd1174773860608603fd8738564402f838344100f02320b04659400f0007720230230008930838170230000494b36d167e74c845465, 0x86e3f948147f0ed03d0ff39385b22b41c8603fd3c23868733cb8561771120604414403cd2f84791173834770494b36d100f14f30114081720b5ba8a789f6ba82168b6061742981b81223102a41c556d00f0006ad2fb1740006ad30014f000049, 0x84846576b76984d74c8453b477b84673973c73e73f19011101c3be3fd7818387840493dc87287988641c8902018913ec28a12200088f03d0490003c28381783c803d00083c88b83e73a76701c00074c8454653b477b76b19084784805d01c838, 0x44c0ed00f8608598793a03841b085c3e33dc0d586103544239445289b1db00085376b77976084977a38877b0ee1123e917c20d1db1b01b00003e083683c3d64874880341173da1b00000ed11147a17c00046576b1901a4784851879178000847, 0x86006105f1db87285a88f17703d7811120ee3e94791f72000774231f700041741907b1f70001110ed4784730771db00046576b19084784874c8451221783fd1db1e485111212200087a8663871e400074c8454653b477b1228478481783fd836, 0x86124700046576b8478481f71db78405f85786041d20322c3e720d00000f74c8454653b477b84784884673973c73e73f76b19087287985722a85a06178141c1db03d88f1db00000f74c8454653b477b84784884673973c73e73f76b1901bb41c]
private def c_0_2 : List Nat := [0x7b1a748624700074c8454653b477b00f20d47e0ed84784884673973c73e73f76b24787285785a17978188f41c03d03d00074c8454653b477b0ed76b1908478487840603fe83683c24786685138711224700046578400f8603ba1b03943dc, 0x5f1db03d00074c8454653b477b76b1908478481e488e24700046503d85976b1901a47842474251f71db20d00000f74c8454653b477b84784884673973c73e73f76b19020d47e0ed03d1bb41c8602ec04987a86638703d0001120ee2474772ec, 0x3b477b76b8478488608598791bb1797843fe41d38783683c20385c44c4422890ed3c48541b000003d74c8454653b477b76b1907811120ee1db8608598791b003d00047547f1a70614771db00074c8454653b477b76b19003d85920d2472ec1f7, 0x21b1183e08798863832f81b000012203d00f74c8454653b477b76b1783fc8701122473873bd8590788544730ed17800074c8454653b477b84784884673973c73e73f76b19003d1b01e42471a478485187211117904941c03d00003d74c845465, 0x32469c35238b2e96281b50001c467c1b562200e00e00068867e37863400e82636533d2383482455de00e00068d7e66846ad00e6ee8a400e00074c84546576b17811184673984784876984d01c3b477b73c73e73f88f38612203d1903c21120ee, 0x76b11103d3830308861a484784883844d8173b477b19036671a1ce09913e48a0b311c4b63c92ad63480d2fd35e00e1b58251f70004b36d167e8af68867c03b1b51405ba7e01892d423712582c55e71a2502e513c5251b50008a87e36f22d533d, 0x7c067f2e50006ce59c1cd1ce71c1cd0008a782f2d40006be81c20d00041c03d46578438387281768b1404b367e5ba6d11f716555e82771a18981b2e524f13c1252d42375251f70004b36d18a75ba20b67e00f46578487241c22a47184274c845, 0x44d8518728860303831118543e23e33dc88f04944189189241c28a46242543c3e803806122a44b3f40774711f718559f1284d87b82fc8191c46ef7b92cd18981b82e33820d2d41cd36668f36d8c37c18202e571b6733501cd0004fd81f7bd81d, 0x1120ee3fc87017c01c38688f11821b8798863833e02f81cd00003d00f74c8454653b477b76b1cd8598797843873fc3bd8541110ed8704730781cd00003d81768b14000f74c8454653b477b84784884673973c73e73f76b1901e42478381a4784, 0x84281744143c03044d3e367e5ba71a1ce09913e48a0b34b62ad63480d35e18300e1b580882503b00e0006203372ce3b94b35ba6d13668a71f70001283372ce3b91e400084784846576b76984d74c8453b477b84673973c73e73f19003d1cd781, 0x6d181768b44d3e300e16582781b1b500e00084784846576b74c8453b477b1781b07811118383dc19078487912203d3833e289184673976984d01c88628a3e800f87273c73e73f04941c2011a489242522a06146203844b0774711cd1f788f3f4, 0x20b00e3c97cf11c3372ce14507d0fb7d200e00084784846576b74c8453b477b1781b07811118383dc19078487912203d3833e289184673976984d01c88628a3e800f87273c73e73f04941c2011a489242522a06146203844b0774711cd1e44b3, 0x5ad1031cd0000927c414500000f4651b078487284784874c8453b477b84673973c73e73f76b17811176984d01c78104941c8862011a487919012203d3833e289242522a06183846203844b0774713f43dc89128a3e80303e388f8171cd8421e4, 0x1901b046578403074c84576b1781117813e384673984784876984d01c3b477b73c73e73f88f12203d87904941c8728862011a43833e289242506122a3f400e8918384620763951b367e11e78a71a00f03844b0774717cf3372314484e3026520, 0x74c8453b477b84673973c73e73f76b17811176984d01c78104941c3e28381a419089246200e23189107611e4b36d111988620142506122a3f43951b367e00f03844b0774714483e388f7cf78a33771a1457041cd23b4e00217d95ac0fe0fe000, 0x1b07810490fe3c978487287912203d38303041c3e28381a419089246200e23189107611e4b36d111988620142506122a3f43951b367e00f03844b07744888f25024f23b04471d4e01cf08948a0440004651b078487287912203d383030847848, 0x74c8451781117813e289246289100e0763b477b84673973c73e73f76984d01c04941c87223111e00f88620142522a06103844b0774714480300444e30265205ad10304400074c84546576b1781118478483b477b84673973c73e73f76984d01c, 0x1a489246200e11e2dd0fe3c90302310764b36d111939567e00f88620142506103844b07744822a3f43dc28a3e844d40588f3868971c410503b04471a1ce09959c4e321721421671d04400067e8478481b083846576b1a478487919012203d383, 0x2dd04433789f6202453482de71a6084e07d91ce0993646b30450bc48a33136113e6bc6b76c361403b23c26f6260440004651b078487212203d38384784874c8453b477b84673973c73e73f76b17811176984d01c78104941c3e2190879891838, 0x8478483b477b84673973c73e73f76984d01c1b07810490fe3c97ca7cb7cc67e78487287912203d38303041c3e28381a419089246200e23189107611e4b36d11197ce88620142506122a3f43951b300f03844b0774713dc28a3e844d3e388f386, 0x490fe3c900e12203d78487919041c8728862011a43833e289242506122a3f48918384620763951b323111e00f03844b0774483dc28a3e843c03044d40588f4e325024f1f18af7e171d1c46bb1cf21703b12923d04500074c84546576b178111, 0x4e01320450261031298af1b528f8a88971cd35025004b2976bc52003b0c05f00260006ad3301cd0001c46bb59903b12900021020f7071030004b36d167e04455e71a74c84546576b1781118478483b477b84673973c73e73f76984d01c1b0781, 0x74c8451781117813e289246289100e0763b477b84673973c73e73f76984d01c04941c87223111e00f88620142522a06103844b0774714483f43dc28a3e844143c03044d4053e388f3864b367e3956d11b31190fe3c904470455e1c309271a489, 0x61800e0004956272e153635238b67104b00059f4b42d018719c1560450004d82011a489242506122a3f489183844d23d2771c818719c29b6024a637054573373216927d32531c1d559d0440008478481b083846576b1a478487919012203d383, 0x73e76973f84d00f12203d17811101c88f1b07818381a47843e23e304944d3dc87287988603038389189241c20128a46242543c4413e803806122a44b3f407747100e11e23107602659f1284d81e41c42fc2cd0441643382d04b404504b34b101, 0xd076084983d76476583c04486504500075f77838876084977377586b77785217a46d3eb0440001120304157a707948703d0000d03e92290ee85f0300007723b702600000e84e88d78486301c00074c8458468478481904653b473973c76b77b, 0x3fc3fd8731117a73c20d01123eb3f041520210300000e02676376574c84584477401c84c84e0d003d0451123f085707687046d7a743a0fe00004b3fd07600001c3ee1761a40494053fb83819246646703604b00083483c41a04900075f388, 0x77377577677710318f1a34043a43fc3bd3c82863eb0de3e20d344520241d17722839847d1ff05f4264251a93ed0de00075e75f7607613c82867783887737757767770cf0de44541d0d32013cc0de0003fc3fd1038701123c83c22860cf3f0103, 0x84f0cf86c85f1292298563e93b32860607a545615600075f3b786c85f3880cf0de12212900075e75f3a43887607618687aa7a91193f04461a317a42741d2281ff47d3b306012200075e42142087483a18f28640e11900075e75f760761388778, 0x1c43e51b50000d32024434452881c400000e88d8478488583c28381b500000e88d02684784874c8453863c27a81b000083683c44c1900000fe74c84501c84c00e3c20cf1563e817800075f3b777838876084977377586b77783d76476684d76a, 0x7727931f700068d27b1cf0004454460d51cd00074c84584477419085a1b51c40008478481b08363dc8383bd3e21b51c41b500000e88d02684784883c85222b3e54490d320207943b1c40003e200e88d0268478480361b58368523dc46922b, 0x8384058731a483575675924f00088c3fe23d1768384052470001a488c3fe23d00075475675923b00074c78c22a00077238e21700044e39921400067c6ef21000000e84e88d02684784874c8451f785f7942298638680de3eb03d04546d3f020f, 0x78d74f75075223b88c07624727b24f04b17b85f86a1fe28687340c27719589c04b00087539604b17b04b00038584522a78d74f24f87585f86a1fe28641f8732778877a545688405e3ad27b0008341fd39c27700038584522a78d74f750752176, 0xff27b03029b1b083683c3d62cd29b00017728f1914032cd0001110cf43d28f29b0001a91a548528f00074c84584477486887344644420227b00076376574c84584477400e84e01c3fe8573ef83619003d2861563dc24f00038584521722a75a, 0x38c3000007723912fb00083f88c85f77f0ef1134262f80002ec75c2ec0007722ec2ec00075e75d2ec00077275b2dd00004b74c84476300e01c84577476538224f0ff29b07604519085a1561b529b00004b00e38276376574c84584477484e01c, 0x2864260110ef0f30ff3f201100075f77838876084977377586b77785217a0443bd3eb44544601101100038576376500e84e21403d04504500021429b2dd2ec8758347448522f88373df2fb30031f48446f07b2f800005f06147d31f00011607a, 0x24f00e84e27b8690303c20300008082105c26218176f10756cb8135976bb1053613666cc0440002143fd2f838501124f0110003fd21438584476300e7747651900451560110110003fd38576376583c84477483600e84e21429b3bf0333dc867, 0x59a18b19f62d66b6712e263480d3333300000ee34c19c1013281d359b1630e951c3280000ee59a31c0e151a32800074c84584673973c2930001201b34b748b04526855154f27b0006ad29304500076376574c84584477485e21485f86c01c011, 0x77377577677731b0ee85d44c1a31113c239600039316332132a73373259d27d39439500075e68d1d439400038433367167235139300066b66c35138400071d71e1d238300075e1cc1cc00033031959b1a110067266c62e2e263480d333330000, 0x1c800074c8458478480ee0ed1b08363dc8383281857b87b91954693301cc1c81878b738337169d6d73953960e18bc72a72b3b31d813351e1330007e613313300084784874c8450ee3dc8383960e172b5632eb3b300068d75e75f778388760761, 0x3133143110dd3833287108292ea7171df2c151c5895512755631330006842c12c100075e6841df1df0008bb3963944d459d1da32800075e7e61da1da00074c8450ed0ee1b01333017f13702ab1cc69c3941c813300068d1c81c80002b431b573, 0x1df32a2c172733072f72e56c3532ea66937266569834a1b35ba34a00043f2f172f3300008478488361954693dc8383e200e84e88d03374c84571d71e38371013e2e38292ea5637175511df51c32800084784874c8450ee0ed1b08363dc838133, 0x39572a72b72714a1d81da2bb51e58a1341cf5633280007f13014ef8af74c8450ee0ed8478488363dc82931c2ea1691da1e12bb5705fc2950c36cb5630df39500068d0c30c30007e62bb2bb0007ca7cb7cc4b36d167e8af68a83619546983c8a1, 0x3e839c3fd06031b47d05d3ad17b40c03619546a39500075e42142040e17b18f3fd34a00068d2b42b400084784874c8450ed0ee1b083683c00e84e88d0333e28674634881337ca7cb7cc4b36d167e8af68a7f13011954693dc8383283732e434a, 0x31b47e3b322742142087322c3fd3b74314272031a344579f7a07a134a28634a0003b77880143b700034a28528645439d0353b700075e68d1fd1753e839c31b06047b3b300075e68d05e38739d0d074974a74b38874d1fe74e74f28634a1fd175, 0x5f3e53f11773a70613b719103846945228a18f3e83be00075e45545928a18f3e83b700068d75e3fc39585f31b47e05f3f134a75f38876077377876177576277676477776676876a76c76d17776e3a719176f40377007777142334a00068d75e, 0x74a74b22c05f74d3e53f174e74f85d3b74541913a400075e3893821774211fd1753f00d074938e10300075e34a3fc75f3887607733a47787617757767773be2293961031a30de0f011238248717703c3a70de00068d75e75f76076185f31b47e, 0x3fc2271fe85f3eb2293895d488541e3a817b3a63b30d444674418f40840d1912873983b300075e85f3c73e318f0370ef45144f19505f4503b30000de34a3a422785f2290f03893a400068d75e0de34a3fc1030f085f3b331b0ee42142047e749, 0x76176279585f76479676622976884e76a76c34a00001422773873d73b34a00068d75e7887a17447a031b0144273e81a301400075e68d34a0de3a43b33c83b72867887a17447a031b0144273e81a30de0003bd3fc3eb8855d48733b700075e3bd, 0x5e38e8741a31a848446e48205f11346f39107b38900068d31b85d44c83b3fe3fd3e88731fd31b00075e0de34a7493880142271fe88585f39d22905e3890f064518f8524041a848446e48211305f39146f07b34a00075e73573634a75f760396, 0x2eb1716d211900068468d1192e85215ae10710700068465554f10e11900084e75f3883fe3fd3c21bb0f011238241703c1773a710300075e0de01431b85f3891191758853fe2863953c81030f001400075e85f7921fd28540e3c74042860cf39d, 0x21d22847d05f0603203920f03e23e33ca86744b4264880d10d53983ed4251b10796ae6af0046a840115c11c17d03610746906411954f2e82ee5be52121f2220e272c71f54c15214b00068d7e668413f14b15b49852153173305237d8a972951e, 0x6ad1d41d40007de2733696826b43601d40001a31dd1b10000e705548c1a30003942b41da2bb3295786d326a8af68837020e67e69855068c36417d00075e8076ad68d6847e63c785f39d05e84e75f3887957967607613771d41b21a317a44c41d, 0x6995e821f0730008176d38a88aa6f26f42c70f03e32283e28674260d148844b05e1a08c527365f26a3394b700905212372255b3270580c65002e80007e60c60c60008172c78a88aa1d465f6f46f255068c33912e2db242009235123524273000, 0x17d0000cf2853c717a05f05e83c44c0603920f03e33e22288674260d542507940101803646944b32021d3942b417d8bf1b12e81a307326a0c65780730008170791a36d38a88aa1d46e455068c0730e615469969b36b1a300050948c5190e2073, 0x47d05f83c44c0603920f03e33e28674260d54250794010364693ed48844b3ca3c83208bb0180732cb2cc0051a26d33291b18bf0730002c78a88aa8106ec6f46f217d8a91a373380c15b80b50f8081001a23396621a20006ad80e1a30006ad80f, 0x32721f0e672d5222f12e80000f03e20603290e70558bf1b11dd0815098171400e268b8ab2e88196d81b10008aa07c4b212518982d35d0092e80000de34a01439675f38876084986885f39d05e1220cf28579579610314b3c717a84e41d228, 0x814b70527297223270586995000e22eb0c618c0730007e618c18c00075f38873476076150954618c18c0006d38aa39d22f68c31b71f8ab3270817224b705231b00031e72972257936b82b3276ee6b035e31b0002e871f31e0e27295212eb2e8, 0x1cc2ab5881b10000de34a01439675f38876084986885f39d05e1220cf28579579610314b3c717a84e41d22847d05f83c44c0603920f03e33e28674260d54250794010364693ed0d144b3ca32021d3942b48bb0731b16d368820e2e81e631b817, 0x8498680de39685f39d05e1220cf28579579610383c44c84e3c717a41d22847d0603920f03e33e28674260d53ed3ca3203942b48bb07311e81711c20b8ab31e0e27291b13290e78bf1dd51e82b37173373270b37b37468f0730006d37228af371, 0xe254f2ee5be21f22272c71f54c15213f0000f03e23e378989f28531e0e27292e87221b182b32767e7ca7337327d07cb15b3797cc6a77ce31b70270354f1c61301005063690002cb2cc00631b0003290e78bf5091dd2e800034a01475f388760, 0x794010364693ed44b3ca3c832021d3942b48bb14b07389f78920e36913f3290e70552e84aa55101854c54f8c40730000f03e23e378969571f32772272d8292ea73373237e3806a772e31b37013f67e22f37269813f00068d6847e63c752113f, 0x6a514b00089f51955154f7e52f58c47336ac54c2f610a1526a75b972c2ff17158b6301c618670213f00034a01475f7608490de39685f38886839d05e1222850cf3c779579610317a84e41d22847d05f83c44c0603920f03e33e28674260d5425, 0x42644b13f1da2bb37037557867e71a13a2e324d5201e500600168c2ff36458b7021c60060000f03e23e37893c717a41d22883c86744b75f76084938813f14b54f66854c50918d13f00078975f7608497e52f552118c7331522f672c6a715022f, 0x13f14b1dd1c972e57682b3731f273373270b26215737b53c70d13c00600072969589f5780c65094aa55114a0aa4ac72e6d40a63738a86b670b36714b0001da2bb57813f00075f3880cf0f03e23e378969589f7608492853c717a41d22883c867, 0x26a81768e4ff11e1c937305248d50870b0a013c70d0a000075f76084928503646905e3880cf3920f03e384e3c717a41d22883c3e28674260d139844b3ca3c844c21d3942b48bb89f69578920e30b00601831b8176a700169968e26a4ff052729, 0x48a0970008ab59311e14b68b2cc1a26d881918d00069968e3727ba6987b97b67b87b714b00044c3018674260d139817748844b1d91a08c51dd72c72e82b73373215b0a08ab11e50f2cc68e2731c93736c250871731813a58f0a00001d93982cb, 0x8674260d54250794010364690d139817748844b0971da13f18d26a09700001883c44c3010364698674260d139817705f0d542548844b0a018d2cb26a81769968e4ff56b11e0520c672950948c14a0aa6d472e8a882b3736c271770d1d109713c, 0xf03e322883c3e28674260d139848844b2853c72bb13f0450b41e64370a08af37037571a67e13a2e324d5200a00000456c26d83756c928e58018119a61a51935350958a6dc10a43f3056290a000028583c44c3010cf3c717a05f3e33e2060392, 0x1810000b41e61818b06d881968b68e7ba7b97b818d33021f5507c67b67b70b40001a230e0db20c70851f2db21f00058b6301861a200020e30b55058b1861c616651f70412e18d0006881d430b58b1c61667047022db12e51f18100039d05e0cf, 0x3e222883c8674260d53ed39d05e0d139844b28544c3943c72b48bb0a00b456b1810c618d0db55070270311c1c51305050a00001a230e0db30b70855f2db0db0007c61d47b618d6c27b75767b81cc1d07b971b7ba18d0007e62a718d0007e627f, 0x1dd62472e6370f682b08173373215b48d50f0af0b46d86eb3052d33336290060008aa8a86e40b400039d05e0cf0f03e322883c3e28674260d139817728544c8bb0a08ab59314b68b7c16888aa8a830b6f258b20e81a1c61650a00000cf0f03e3, 0x2e30060006ad1b209700007334a01475f7608490de39685f38886839d05e1222850cf3c779579610317a84e41d22847d05f83c44c0603920f03e33e28674260d54250794010364693ed4883ca3c83203942b48bb0063010970a01d91da1a08c5, 0x2850cf3c779579610317a84e41d22847d05f83c44c0603920f03e33e28674260d54250794010364693ed0d139848844b3ca32021d3948bb0060975948a66957898176af6a815c2ff10706411954f7e58c45be63715254c37037524a67e71a5bc, 0x3e33e222883c8674260d54250794010364690d139848844b0975948a67898176af6a815c2ff10706411954f4ac7e52f58c40310745be73363725c8a35c068f26624953013c1045e607400007334a01475f7608490de39685f38886839d05e122, 0x63a31b6a755037e2db1865a60f60000db3010d60f60db0007337326ac15b2ff54f6a72f60f600058b1a21c67020db0001d91a01715e83537297221b182b67e7337321c937315b37b70b70d51c13c0b400043f2f172d0a00003c717a05e3920f0, 0x22847d05f83c44c0603920f03e33e28674260d54250794010364690d13981773ed48844b3ca3c832021d3942b48bb0066d371f68820e30b0740a00b458773373215b0db2c70f658b1c67047022db63a3070d86ee55d3052f66e9006000174301, 0x4d0f600069d2cc81711e0b472e1da2bb58a0db0001dd1525090b40007296d31b18af6887c667e07436770b71a2e413a24d52a0a000070470236b07400007334a01475f7608490de39685f38886839d05e1222850cf3c779579610317a84e41d, 0x73310737930131b6a70db0007298bb73373237915b1077c671820e8016fb8038068001070008bb73272973337b3793942b40740f66886fb7016c236b68c2cb26a69213f3656f870d3803666f610700039430b1c658b1d91dd58c69a11e48d48b, 0x82b75f3880cf3e27608492853c711e18c0b45210c66d41e68a813f56b6c281972c1d91351ca6c537351c1190001dd3800b459311c1070008bb8176a768508130130936b6302dc7087060f60f60003207290d53ed3942b48bb0188a60db82b, 0x86744b42605f0d542507940103646907300631e0e22b439421d3207292eb0a00db0d13981773ed8bb82b43f73373237915b37b0f61193012ff6ac0f600068b75f3880cf3e23e38bb82b73373215b3942b41076376d41198a889f6958197e2119, 0x2d13391077332f535a66211968736b6b531a62a5952091735b510700011c22f52111900037973037b1077241070000de34a01475f38876084986839685f39d05e1227957960cf10328583c44c84e3c717a41d22847d0603920f03c83e23e33ca, 0x84e3c717a41d22847d0603920f03c83e23e33ca86744b42605f0d542507940103646907300631e0e22b439421d3207292eb0a00db3ed0d13988bb0f610781711e18c0b40c672e58a1da00600031e69d6d70e217786748822844c35e2ff80a808, 0xed0ee1b083683c00e84e88d0333e28674634881333dc8380267f18af4ef3010455c23282b439639401456f2958086ef6218175971b30730002b400639456a0140000de34a01475f38876084986839685f39d05e1227957960cf10328583c44c, 0xcf0de4c91b726f0b85251e87e381720b11c17f5200cf0008aa2956cb0de0000de0cf76539c15f8520cf00038c38615f0de00000e84e89f7891b729926f0b85251e86f267c8228a870a20b31b0a05200db00041d41b22f0a000084784874c845, 0x4c96d62a53101e12bb5f60db00067e4b36d171a55e2e300e0ff38284e88d74c8450ee03313a84784874073f73e2930603980ed8363dc8383e22b439639456f0db3010cf0cf00067e4b36d171a55e13a00e84e88d02684784874c845763045014, 0xf827c0c352a1f372823c0a336d6b78a770310308111e8ac1d848b1b31070006d569b36110300056f1d319f5f13390f83785175850c90f80006840c90c90006c284784874c84531c3190e172a72b21c52a7e523c36d30a2d76490f6000045301, 0x55e00e84e88d74c8450ee0333e20f38478486cb0f60b626d59d1d318b5115585510f60002992956cb12200067e4b36d171a55e7ca7cb7cc74c8450ee0ed8478481b08363dc46928800e84e88d0333e20f38380260db8aa0de68a6c26cb3720f6, 0x46928874073f73e2931334b36d167e02617b40207943940185207331821671a13a2e355e0cf10789f78969c2a53101da1e12bb5985701661be1220f626f0b828c5255f61e80396f267c8228a870a20b8a77e00a009349607300067e4b36d171a, 0x73e29302617b4020794014ef4c90cf3106d61da1e12bb5985701be1350f60b80cf0001351d359a5100e113500059b5110e913500041d00e84e0ff3981ff74c8450ed0ee1b083c88d0333e238286743d8478488364634884262280f33f23dc195, 0x17b40207943940183871a13a2e30cf1220f61072b439639456f0cf00000e84e67e71a24d10769c1070001da1e12bb5700f600067e4b36d171a55e00e84e41d24d8478488360ff22888d74c8450ee0330ed3e20f33f21954692e338213a74073f, 0x2b113500069c04554531c3197273737102af5fa2c173273327d1220002b439639456f10700007341d00e84e0ff3981ff74c8450ed0ee1b083c88d0333e238286743d8478488364634884262280f33f23dc19546928874073f73e29313367e026, 0x1b083c00e84e88d0333e28674888478488364633dc8380f61077d269c54568a30104533012213f1d318b19f66971916932a2c157112200054584784874c84556f1351cf0c35670e510a0c615059d5f25ed72f1d937358580d33313f00068d684, 0xb855818d00084784818b18631c72a72b1d818600084784874c84516629926f0b86425588c455155d18600068a16626d26e6ef16600063e6422e01660004b36d16d67d22955c28086ef6f16bb6218175971053613666cc13f00074c8450ed0ee, 0x8b00670001da1e12bb5751860007ca7cb7cc4b36d167e74c8450ee0ed8478488363dc28883813f8a11da1e12bb18659d31c0e172b21c18d1cf58a82b73273327d13f00018d1a22951eb6ef0b726e52618d0004ef4c93753676b11a200029926f, 0x39883884e88d03302674c8450672eb72902b18d78962055e70470269812e2db1b154154066806700026801831b4b78171b31b10003010455fc18d00059d1a05f567e3f238759e26e0b76295143390674900716091de1cb72f5ba70d6cc3738a8, 0x3e23828670268478488364634262280f33f219517b40207943946948843d3dc74c84559d8c50670c61b13010455f92a82af68a8af06700078962054c70470231b12e2422db6a25291f61b100084784859d8c57e52ea4b36d167e0d33f200e382, 0x83c88d0333e238286743d74073f73e2938524262280f33f246319546902617b40207943948828813367e4b36d17ca7cb7cc12213f2b48383963941860673250e572f72e51e1de06700059a7ca7cb7cc4b36d167e00e84e3981ff1b083c88d033, 0xee1b000e84e1ff83c88d0333e286743d1864b36d102684784883646319517b4020794393dc4692884888383253210e572f72e69d6d71de58a1811b130104556a3935ec19e1975ba18100074c8450ee0ed8478481b08363dc2ea00e84e3981ff, 0x43d84784874073f73e2938524262280f33f283646319546902617b4020794394883dc28813367e4b36d17ca7cb7cc12213f2b483839639418659a8bb2ea7e506755151918159d1a08c55f50c61b13010455f90c02762af56506700074c8450ed, 0x3f13f217b1954024690792884014392931334b367e7ca6d17cb7cc0730cf12213f8bb2b439639459a1860671663250e572f72e1691de82951e18151906700059d1668c526f64216600074c8450ed0ee1b000e84e3981ff83c88d0333e2382867, 0xd000084e7793af3a73b21ff0cf00001c00e88d84784874c8450d028615685007300001c3fc20f06706700000e84e88d02684784874c8450ed0ee0333e21b083683c8523dc8383bd1b541d0ff3983821ff74086742673f43d4634882280f373e, 0x4b75941976105190731ac1ae00700700006704149007300001c3fc00e88d02684784874c8450673e93f50600730d03b42933bd77b73e1220f273f22b3920ff7400670003f505f4800600f238c12200075f38877a77b0ee0cf3af8810d20ed392, 0x64a1857b87b926319519185e2eb03003d00703300700021429b6f121012374c8458447741cf7e518b01c86401176376524f00e84e8085c262181708141d03d17b3e21b040283683c07911746b43940143d2862ea3e972b7298bb02b27b001045, 0x2107e55525250c90e91e82355ff6bd1742d83645f763155026707300007581367e21070470255e12e2422db6cd12323552403d0008af3702ab1cc3137d21c839403000021485f86c01c01176376574c84584477424f00e84e8082105c2621044, 0x3e284e0330d183c8674260f30ef8364633dc2860d34452ea1c441d0260752100072d38af68803067e81303d8a53672a531071a13a0730d80b81251236016cc6bd3680070002e300e84e7637650fe17801c84c74c8458447741901561c441d24d, 0x3fc0ff38284e0333980d183c3e28674260ef3f18363dc2863e920f3eb3bd2ea1cf7e500703b3392d106707337c66235a0b835173273355d27d0b638b5f100700068410e0b800075e1b40730000fe01c84c00e76376574c845844774178190156, 0x8360fe01c84c00e7637651901563dc2ea3e21c483c84e0337e53fc3bd8700ff3828674631954690073786226346d73714b367e6d136537355067f3576ee7327338aa15b78931b54f0070007637650fe17801c84c00e74c8458447741901561c4, 0x2bb58a1da0c90003786226346d73714b367e8266d136537355070367f6b08af3576887327338a536737b71a0040040006847e668d6ad8078188198a98a46ee3606de35f69769a00436837635d6b300400048848711706700074c845844774178, 0x2eb13f0000600063208a609758764f7890aa0644aa1660002ab3131c813f00054535a6702863e919083c8367f18af4ef4d409710e00667e0442e43390732950f866703b2fc34e85f01422830504542661f1ff13300035a6702e234c66710e000, 0x8458447741781901563e28363dc2861cd3e92ea1c441d83c1cf7e518b8640263701cc2ab5883712e272772f72e69d8bb5af15413f85f22822947d3ca05f0603928674264634880d534c35a42507940103646916657331631804c4c102b729709, 0x7221ab00000e84e01c84c0fe03376376574c8458447741781901563e28363dc2861cd3e90263010450141810005940971661408175ba82160610419e18108612548f1040006ad1ab18100009759482816600000e84e01c84c0fe03376376574c, 0x22822947d4263ca1ff4371040061b01b100000e01c84c0fe76376574c84584477417819015606039282b18b1cf8363dc2862ea84e0333e21cd0c972f72e1545456707e50261817891ab26854f54c5518c55091b000072e56a0394aa4b70aa02b, 0x641c80002143fe24f2f83851b50004444371ff1b40004714742281b200000701c00e84e84c74c8458447747637650267e51cf0fe1788361901563dc1c441d2ea0040333e22861cd83c06707911740103646918b82b0c913313f54569d3e985f, 0x7651901563dc2862ea84e0333e21cd0c972f72e15454569d83c06735a6700260364693e91c441d7e58640601b01813ca22924e4231ff1b51c88175971cb27b1204aa02b0aa5871b00007721ca1cb0008170010831ca00000e84e2302cc4e3655, 0x1cf0fe1788361901563dc1c441d2ea0040333e22861cd83c06707911740103646918b82b0c913313f67e54569d35a67086434e06e1b138b1b21b41b05940971048173ca1c824e06e00067e82b01c74c84584477418b1cf1788360fe84c00e763, 0xc913313f67e72f72e15454569d35a3e92e406e1b00061b18082101832d381759765712033b3331b21b464f0601812681ab06e0002d13396571b10005948a681764f8a93332106572d11b000000701c00e84e84c74c8458447747637650267e5, 0x15454569d35a3e91b01b10068082101832d381759765712033b3331b21b464f0601812681ab1ab00000701c00e84e84c74c8458447747637650267e51cf0fe1788361901563dc1c441d2ea0040333e22861cd83c06707911740103646918b82b, 0xa05221ab00035e2d333b30569967433025c2351235271b50000f322842e1b000000701c00e84e84c74c8458447747637650267e51cf0fe1788361901563dc1c441d2ea0040333e22861cd83c06707911740103646918b82b0c913313f72f72e, 0xfe1788361901563dc1c441d2ea0040333e22861cd83c06707911740103646918b82b0c913313f67e72f72e15469d4633e91ab2e369871a70f1d12eb5882af2764444241b40d505f0603181b042e3922293ca7d81b52106d282233025c70a2cc]
private def c_0_3 : List Nat := [0x1b500069870f7d814a54370d8a60188c61b500067e0260794010333e21cd3e92e369871a1d10275882af2764444241b40d505f06031842e3922291023ca1047d800658d48a03910400006e00701c00e84e84c74c8458447747637650267e51cf, 0x1021b51d12af58806e0007ca7cb7cc4b36d167e71a70b37255e36e68a6881b500067e4013e93e20330264444241b40d51ff05f06039842e39219d2291023ca51a5511b571a70b37614870d1020007ca7cb7cc4b36d167e1b537255e68a367688, 0x27d1040007ca7cb7cc4b36d167e3578a168a72737310200074c84584477417883601c84c00e0267637650fe1901561c407940103646983c84e0333e21174630070673dc2861cd2ea00441d1cf7e518b82b69d0c972f72e54513313f06e1ab104, 0x68820e8af55e36437236e36770b3653736f91c800067e73327d68820e8af55070270336e8a53671c609370b37b71a1336b06b537237337916972d7246d91da0aa1b80864d01ab00000435e6a08a86d46c35af36868c6b335d133000102732733, 0x2106888af00e84e01c84c0fe03376376574c8458447741781901563e215b8363dc2861c441d8528644d31d91e33ef0d51ff44529e1f24e301b21658021c5045012620255bb21c0007e66842b921c0002950b655d2160001e20af4d31f6000, 0x5881f66fc21c0b10a70b61d951c13613c3ca53a25d0a70000fe01c84c00e76376574c8458447741781901563e221f5800b648f4911360b60007637650fe17801c84c00e74c8458447741901561c441d3e284e0330c62a84913981271774d521f, 0x6f53750a700036570f3640b600073327d68820e8af67e01c84c00e0261781ab1c871a36707437b84e7637650fe74c8458447741901561c441d7042421d10333e215b0048363dc2862102d16d91b80868a88a75ba69a6a013209b3745af72d373, 0x64b1f600077289513600067e7ca7cb7cc01c84c00e0261781ab7ce0040a77d06d210d35e36580d0a700067e73327d68820e01c84c00e0261781ab8ac7637650fe74c8458447741901561c40a068b8af1c871a3677041658270a70b670f373169, 0x15b0071c441d83c1cf7e518b02667e7ca7cb7cc1ab8ac7ce0a78178b28a81365941201c871a3677042421f66fc0b637b07421c6d90a70007332ea00437b6d46c35af3748c672d3c43ca43f03623625d4694612d31175c64632d821c0005941e2, 0x7ca7cb7cc4b36d167e00e84e01c84c0fe03376376574c8458447741781901563e28363dc2861cd2ea1cf18b1048bb7320a768a3730c91691f600074c8458447741788360fe01c84c00e7637651901563dc2ea73327d68820e8af84e0333e2, 0x42405f42e00713f7ca7cb7cc4b36d167e06e40103646983c1174630672ea0043e91cf7e518b8647327330a715b04468a2d121621c1da1a22aa07358021c0002ea0043392d183c83618b16933071932765f6290730413054bc02b7296d82eb21c, 0x1cd3e92ea1c441d1cf18b5882af4444240d51ff05f31842e2293ca21c7b58bb1df09730172a72b58e14a32f51a73113c27d71421c0000fe01c84c00e76376574c8458447741781901563e284e0338363dc2861cd2af4440d51c441d1ff026079, 0xde72a72b21f36d14a7b58a77030971368ac48b12002b00071273237a21f00067e4b36d171a55e36e89f6884c90970de0440730064bc56f0410de0001780071d106e01c84c00e02607984e0fe03376376574c8458447741901563e28363dc286, 0x46906e02b0de8bb7171f63710c916902b00072b7102eb1048bc1857b97b80de00006e7637650fe17801c84c00e74c8458447741901561c402607940100784e0333e28363dc2861cd2ea0043e91cf18b86413f4b367e6d11f621c71a70b55e02b, 0x2d13392950737cc0c972e0f868a72f2093725b57152623807300de00028683c83610e3710c91690de0000d50d344406e00000e84e01c84c0fe03376376574c8458447741781901563e28363dc2861cd2ea1c483c1cf18b026079117401463036, 0x1901563e28363dc2861cd3e92ea1cf18b0267f10970060de7174d482b0c90de0004ef8af00e84e01c84c0fe03376376517883c74c8458447741901563e20678363dc2861cd2ea0041c441d8521cf7e518b0de4b367e7ca1f60446d17cb82b35a, 0xde13f8bb00e02601c84c02b84e0fe03376376574c8458447741781901563e28363dc2861c483c4610363c406e42505f0f347d0672ea0043e982b43f7320a70442d133903b8090a70008bb00700e84e01c84c0fe03376376574c845844774178, 0x673dc2861cd2ea0043e91c441d1cf7e518b82b35a0c972e72f1b51d15882af4440d51ff1b042505f47d45542d1630f870f2ed70d3741f63676884c90443022d133962a1f60007047026f52d834630e62c1f600055e37236768a6880f8000007, 0x38b1860a716935a1f616334e21c4522e41b12102d333b65700700034e31621c21033b30567221c00033903b67221c0000070de13f7ca7cb7cc4b36d167e01c84c00e02676376517883c74c84584477483602b46103648584e0fe0331901563e2, 0x83c84e03302602b4610363c406e42505f0f345500772a72b2ed00700000e02601c84c02b84e0fe03376376574c8458447741781901563e28363dc2861c483c4610363c406e42505f0f347d4850070671cd2ea0043e91cf7e518b8bb0de13f67e, 0x39a3ed2140a704b0de00017683802b0a70003c84051a411477f02b00074c84476300e01c84e84c8457747650260fe0331788361901563e23dc2860070113ed0d500700074c8458447741788360fe01c84c00e7637651901563dc2ea2863e21c4, 0x7a91f67957a27ab7973df21c22b7ae7997af24a25d79b7b179c7b379d7b479e0781130f00ef4791f600075e7b025d00075e79a24a00075e79822b00075e7ad21c00075e7a31f600083713f1cf00083c1a848448211313f00038584522a78d74f, 0x1768380604058841a475422b0003851f63df0d344484522a78d74f22b3fd83846c46b28b22b00038584522a78d74f83483f83988986a22b00038584522a78d74f1cd2851fd8393fd39d3ed0d506e0113dd0261cf1f63bd1f600088c83f79f7a0, 0x22b2140a78753e93bf85f0f00de00077239022b0003851f62fb3df84522a78d74f0d322b02688d2170a78753fd3eb31f88c83724a46f48407b1f600024a11624a00007a1a838624a0003851f62fb84522a78d74f75075222b83685d8623fd44e, 0x27321c7b17ae25d7af0de00027621c21c00075e7ac2760002732762730007727b32760007727b22730007727a926f00083683440e2660000de1fe38584522a78d74f2864053c821404b0a71143fd77f88c1f600038584522a78d74f0de1f63de, 0x4b85f7a50600f045621400038584522a78d74f75075244e1768383c84051a426f75423b7ab21c7ae7af25d7b12731f602621702b1f600075a7b41141f600038584522a78d74f7507520de1fe2864051f60262663fd3fb1a41a626f7547b47ab, 0x45a19526f0000263fe06088425d05e3ab3ad17b25d00011845625d25d00019325d46b25d00028503739c25d0001fd3e81f68852773fe87538588884a2fb06021c23b00047b47d0ef21c00038584522a78d74f2661f68741fd3e82773c8875214, 0x1cd28546c46b1953fe3fc1cf25d00088d39921486a22b88923b00077238f2140001f68750de38584522a78d74f3c82663fe8742771fd8853e821402622b23b3dd88925d84a26f8840f11fd0008433b63b805d8847441fe2868738873a905e88a, 0x83777f30046e48405f11346f3c11a925d0008382868851fe0001f68750de38584522a78d74f1fd1fe8853e923b25d04b85f0f086a2293b341e3a86451797a58373d74013001fd0001fd1fe1f68750de38584522a78d74f02622b86a8893dd3df, 0x1131cd47044b28524719585c04b0003851f687584522a78d74f1fd28623b3e91fe04b85f0f086a25d3df3bd1cf87464522904b0001f638584522a78d74f1fd28687523b85f86a04b3e90f01fe0de25d26687464522925d0003eb3a626600088c, 0x2863e976376519083c8361070f61fd54516973273371943f27d3532ea6690f60001df32a2c15711fd00000e84e84b1ff1f60007727950de00000704b00700038584522a78d74f0de1f68751fd28639d04b02622b86a03588947c4483dd3df0f3, 0x83c8360073e91fe3942b438b6283533516622f58c423b80925d0000c916923b00037c65c3533511fd6622f51fe00073273327d1fd00000e84e88d0fe03386c3e276376517883c06774c8458447748363dc01c0732950f610700074c845844774, 0x71943f65f27700037826f2760000fe01c00e88d17874c8458447747637651901563e284e0338363dc2861cd3e983c06703b25d10737826f27300037c6ee26f00004b17874c84584477476376519001c3e903b3392d110725d25d00037c190, 0x1eb6f12d312352651933b5b327c0002108085c204462164a1eb00000e84e88d0fe03386c3e276376517883c06774c8458447748363dc19085201c1eb1622090f616200019083c83600737c27633b2d31fe3942b438b1862771692f535a66227b, 0x1002824b92560006842822820000450972fc0142b10008a572b6bb20e2a800033933b2102a700007500727c8af68803067e81327f2d22d300a6cd6bd8a855e8a728527f0008af68803036771a5ba36828500067e03d36771a24d2e35c827f000, 0x4262283e20f347c8363dc2861cd83c0674633ef01119546927321027b16227f80817b4020794443e90071850307b85c26f11eb7b96212d22a72638171f32562551365947292a872b89f3963940452b14b762807135164436118e2525e35b509f, 0x6332d304103d2c72a517d0001c50934ba2c70005c21a31a300000e84e88d0fe03386c3e276376517883c06774c8458447748363dc01c1b92990f62b90007637650fe17801c00e88d74c8458447741901561c43ca3bd84e41d1ff03302629b113, 0x29b1134262283e20f347c8363dc2861cd83c0673ef01146319546927321027b0754443e98643bd2560448138aa1b92992b96ba17d81720b8a735e10d35d6348266bd28517d00004468807581321080800e88d02684e8a86bc81017d1a3621550, 0x2613659411e8a86cc6bc8c68c171a55e2560004b36d167e41d00e88d02684e6226343658262e45507031a320b5ba7d80a02cb36671a24d13a5200a00005948c11a300074c8458447747637650fe17801c00e88d1901561c441d84e1ff033026, 0x8012ee0008082105c26218176f11232d200e88d02684e6bb5501a323f10568c12e2db5242eb00089f7f12dc2e06bb1b72e80007f169c3702e00007f189f7c63622dc00021000e0a00442d78aa8176ba35e2d80000442562d700007581367e88d, 0x8447746b26b77bc5a972d5e330a35130b00071943f65930a00015025c2f15272f100067f7eb2f80006cf2ee2ee0002ee2f82ee0002f830a2f800030a80030a00068480430a0002f82f80002f88032f80007e68022f80002ee2ee0006f07187d6, 0x671c441d11346346927321027b16227f8080264020794010072d81850307b85c26f11eb7b96212d21232a726381725513659411e2e80452eb7e72ee7ea8c22f82522f110330b1a36b65a95d11002820314b903100011e59400e88d02674c845, 0x71932543f62f2d800034c2e26562820000fe01c00e88d17874c8458447747637651901563e284e0338363dc2861cd3e969b1b318172b72531c2bb1e118d25200000e84e74c84517876376588d0fe03384477419083601c1563dc3e22861cd83c, 0x23f7ea7e76bb31b15f1b31974e06100223415b102200017874c8458447747637651903010fe01c00e88d1563e284e0338363dc2861cd0453e983c06700718172b31c35356a2821d330b2c132a56c31b00031c8292d871737030b000829353169, 0x1901561c48363dc28684e41d1ff3ef0ff03302629b11342622844401117b83c4631953e20f347c17d0313f11cd06746927321027b16227f8084020794018525c20446f11eb2e86211852d21232a70458177b81367b92631f32552522f167f2f8, 0xf322846947c27307521027b16217d0220308aa67e81315f2d32d26226346bd00a8263658a870328502200007581367e21003d62071a03124d2e31251235ca6bc6bd36815f00024d13a2e35250310007637650fe17801c00e88d74c845844774, 0x23f19123f00028701c3fe3ef23f28823f00084700e0cf84802683603846b23f0000cf00e0cf00038274017d00000e88d02674c84584477484e01c7630fe17876503383683c1901563e21c43dc06741d2861ff1cd3ef29b01111317b463426195, 0x74833300074c84584477483641d40d17a32800003803606105f45532000000e74c8450223b477b84477429373e73f17d84e01c23f31b3fe3fc83646c2883ef1ff41d40d17a23f0001771a540331b00000e74c8453b477b84477429373e73f17d, 0xf31a54783330001771a541032800074c8453b477b84477429373e73f0cf00e88d02684e01c3fe3fc8364690360383203281ff3ef3e722847e4520ed0603da3d60d033313f0d000044c0ed3e23928677407410d14637434260387460ef469747, 0x6f232c1b85a43950008197e239300068d1441440007e614e14e0001697278bb38e0002ea38538900031c3536283850002f537737d00035a16362a37700043f80936900030330521036000000462236a63355035f0004164181a934a00047e473, 0x8a12ef14e7337321fd2e91445563951218081838171365944c239a11a3a70008a173373215b3fd1e34ef37039570a8175973995941203a43950007321e339a50f08135e8173a40000b11e315b48d39a0002108223990004c94ef68b35e3936e9, 0x3da3e00007725023da0006f132e2963b73be69b2bc3261dc5703b70001d62b531d56f3be00067f2f87ea7e768c2a21c330d56d3b70002d12d037826f3b30008361123c20ed3fa3693a73a70008361123c20ed3fa3fd88d02637d38900469d38e, 0x49a0e90002108080384697337320b80b11e31825c20446f132e6212e83f14d94be7e82842c211a54d0b80002ca2c80023f10001822d54d91820000b80e90cc5f30b80008175971857b87b92633b76882d58a846420e0096bc55068c2960952a2, 0x3601128563c82322ce1820dd1018b772b7292e91442585212580005205441f016821256e1820002e12e218771d71e09d13e48a0e90001110ed3333605940384693572d58a80096ec29639a0b80e935a67b0b80001630e97337317b526505a232, 0x8af3703578a916937163480d35e25800011202631b0384698363c211188d0333b477b0ed3338563c83870103e82024421a54780ef3fa3fd81735f1365942a73603a73b30203e01200b80446f132e1850e92967b87b92633be2582e80b800035f, 0x68b8a98278198af3576882587337324b367e0b11e315b6d116528436712a71a81e1ce31581d51c49470334e8ba0281328b75ba68c0045941203a40b80004b36d167e68b8a98278198af35736773373281e0b11e315b81d7030931c5493284000, 0xed3fa00431c3fd00c6f31ba0887e88a18bb1555171d31d95aa0e53255153f10006841551550008361123c20ed3fa2a73603a73770003782f52a73603772d500011202631b0384698363c211188d0333b477b0ed3338563c81a54783fa3fd0b8, 0x68b8193f10b800011202631b0384698363c211188d0333b477b0ed3338563c81a54783fa3870100b82103993b370a2d537763400426f3f131c3538aa3f46ba67e3352ff34e31666b0100008af3703573786341693713f40002103c237826f121, 0x4b36d18175502d76332d141a0003b33f92108af2584644102e11388172e91442ca11e5424150008af37035780d37116969d8294100001eb3f43f90001123c20ed3fa37863400426f35f31c3530b83f48aa67e6ba34e3163352ff66b3f100035f, 0x11e39a2d53b32e82d741500073373239a39a0006ba7b58361123c20ed3fa0263f13602a73fd88d2842d53693891691fd2ef14e2e91443955561264150003b341521028428400088d02641a28428400068b4b36d1827819165688131284284000, 0x8200011f11188d1120330ed3333602a78563c81a54780ef02631b0384698363e882982b67035a1632d569d67b3b32712c928480804432e1838171365940e91820dd1016722840008361123c21110ed3331a54783fa3fd0267b58a0415821136, 0x17357101000036938938e3950008361123c20ed3fa1113330263f13602a71a54783fd88d3775948171af00535e2103b33693891691fd2ef14e2e914439555612137700073273315b0268363f11123fd88d3a439a2100823b33773770006ad082, 0x73e73f17d0d031b0384698363fd0ff3281a517788d1bb3c540203c0791120333c20ed1113e83fa47833334a8560ef2023c84240103d43f12a736041523211f2843773578a137c1552f45c23953b32712c980821032e5236211fc26554d73132c, 0x87317a3eb2021cd4453cc20117a00088d84e74c84501c3e90ee0333eb3bd2842020d43c728400088d0261cd4453e22010ed3c547e32028400074c84584477488d02685a01077f1bb00001c74c84584477423f0220cf00e02684e3b477b293, 0x1c3e974c84584e88d0260de1f785f7967942290fe17812903317a83c3e229b8671bb0de0000d10ef4261bb00001c3e974c84584e1f61ff41d1bb17a0de20f79617a00001c3eb3fc74c8458447748363e984e88d0ee0333bd2842295d417a17a, 0x69e2638aa7b90447b818520f0006f16ef2351f700017874c84584477476376519000e84e0fe01c88d1561c441d0333e283c3828673980220264850791b23018363dc28617a4441cd0450de3e906700718172b31c2d82c11df32a56c1f6000, 0x88d7637651901563dc28639817a44484e0333e21cd0450de27321080883c02248545e0260113ef3828673e91c441d0670077d272b5c21eb1f76f131c3532d86212d31232848171b31976100c31f352629b0003575c237c8bb80821020f621284, 0x2245e3e929b39684e0333e20670078bb2d80042d33941cd2b41f617a4440451c441d3828670264850791b28084630113ef5c21f76f12a86211234c98171ae1b31972526102f151972c1de1545121ae0001f674c8458447741788360fe01c00e, 0x8360fe01c00e88d7637651901563dc2863980de27321083c84e0333e238286746302245e3e91c441d0671cd00729b8bb3962d80042d31ae6880308a503d1ae00074c8458447741788360fe01c00e88d7637651901563dc2863980de27321083c, 0x1b32520002100048a52d303d1f600074c8458447741788360fe01c00e88d7637651901563dc2863980de27321083c84e0333e238286746302245e3e91c441d0671cd0071ae89f7b569c3962d80042a88a52d303003d1ae00074c845844774178, 0xe88d7637651901563dc2863980de2737f137004467e6ba89f1e11da84e0333e21cd2bb1c441d83c3828670220264850791b217a3ef01146319517b21045e44403d3673102a571a57213a1c61be3bd78915f50816225227635e15f000817597, 0xfe01c00e88d7637651901563dc2863980de27321083c84e0333e238286746302245e02617a0113ef1c441d1cd89f7f12dc37067e0441f68297337321e315b15f2d32d262263400a6bd8263658a828570315f00074c8458447741788360fe01c, 0x2e22b466515f00029b04b17876376583c74c84584477483601c10e2b43940c910e0003708a11fd7102f510e10e0008a13708b929b0002101be2d36888aa0301f603d31c0db18d2b41f600037826f1eb8aa1be0001ae8a174c845844774178836, 0x18d7b926318d00025514652618d00000e84e7637651780fe01c88d74c8458447741901561c441d0333e283c3828673980220264850791b283646345e3dc28617a4440de2733e90671cd0071ae8a12bb1e115f1f604410e37031c35330b18d34c, 0x264850791b28363dc2860de27321007546345e17a0113ef4443e90671cd0071be2d318d8af3576888aa03067e81303d0db3672b439618139471a81e25218668b8a92d882773373281d37b7031330110002108085c20441f76f16211851237b8, 0x3102a52bb1e15fe02200003067e21003d36771a0db6bd15f55070335e28500a8a81ae00071a7ca7cb7cc67e7ce3646086b315f0002351230310db00015f00e84e7637651780fe01c88d74c8458447741901561c441d0333e283c382867398022, 0x2e804417a0000116ba2dc7f17b589f00e84e7637651780fe01c88d74c8458447741901561c441d0333e283c3828673980220264850791b28363dc2860de27321046345e17a4443e90671cd0070301ae2d326e37862263400426f82631c2d8307, 0xe84e88d0fe03386c3e276376517883c06774c8458447748363dc01c33919937826f0f62950de00075e0150150001170154740150007723af02200074c8458447741788360fe01c00e88d7637651901563dc2863980de27301102217a011000, 0xe84e88d0fe03386c3e276376517883c06774c8458447748363dc19000701c21039903b70a68b0de1074ef4c96f21ae0f61801b839300d65c12751955812700075e18018000037c06726d1ae2f535a6621ae0007327332f915b2161ae000, 0x7581367e6cd6bd55e3642a555070335e2c700a03f00a00000e84e88d0fe03386c3e276376517883c0671cd74c8458447748363dc19000701c3e903b0de10737c1ae0f61801fe3942b438b5f13533516622f58c423b1f60de00080903b1f6, 0x82b8291cd03f2b45451da1e159003f0008171cd0c956a72e72f0451542f354c0012cf03f0001627637650fe17886c1c441d74c84584477419000e84e88d0330268af6880301b92998aa2b967e6ba00a2d212303d36771a24d13a2e352500a, 0x74c8458447748363dc19085200782982b3782f535a1638a969d2d362a8172fd20959403f19f3945b320f16e0f60007637650fe17886c1c400e88d0260363c43e281711e13682974c84584477419083684e03301c3e903f3960e172a48b05003f, 0x8c11ae00036220e70e10100003110103100031c3536281ae65619c1011f65076595518c45521010007e63491f60002e21872e780d71b2fd31358d1ae0000de01c3e90fe86c3e200e84e88d0331cd7637651781c40ff3fc3ef0d53ed12783c067, 0x446f162133b2d31851238170f67b859411e7b926316e2551ae89f04521603172b8bb2b401423b2fc80943f00a0000073e92162fc38572b70f8bb2b437123b21600001470e3131cc2ab56921600011e5946f10441eb2a80316903611016bb6bc, 0x6701c3e91c40ff3fc3ef0d53ed12727b0de2b91eb33b2d30f616980943f0310000fe86c3e200e84e88d0331cd74c8458447741787637658363dc83c06701c3e91c40ff3fc3ef0d53ed12727b1620de8080260363c441d19000727f00a5c21eb, 0x1426a03f8a93351693252f001400074c8458447741788360fe86c3dc00701c3e96a203f33016963532503f0005941668176a38a935d5af6d516600076376574c8458447741781900fe86c3e200e84e88d0331cd39438b2b41868bb8363dc83c, 0x45512727b1900078bb3942b438b1860312b16ba1660142fd37800416935371932543f62f0140006ba76376574c8458447741781900fe86c3e200e84e88d0331cd39438b2b41868bb01c3e93fc3ef0d53ed02605f03645512783c0678363dc591, 0x3c401c0ff3fc1900077d269c5c21eb0450972fc62133b2d381720f5b311e16e56a5910c32cf18c0e55906358c516600074c8458447741787637658360fe86c3dc3e200e84e88d0331cd83c06701c3e91c40ff3fc3ef0d53ed02605f015461036, 0x1908520401661da2bb1e11ae2fc21616600004509756b2160001da00e84e7f12e067e0441b92994bd0981ae1681f24bb1ae0007724f01ae00076376500e84e88d0fe03386c3e217883c06772b35374c8458447748363dc27b1628081c4026036, 0x83684e88d0fe03301c3e21c40ff3ef0d53ed3fc02605f01546103645500a3923dc1cd0673e912727b0de00701472b31c1662b91eb33b2d338501400074c8458447741787637658360fe86c3dc00e84e88d0333e283c06727b16201c1c40ff3fc, 0x8191fd35721600074c8458447741787637658360fe86c3dc00e84e88d0333e283c06727b1628081c43c441d0072b95c21eb04462133b2d32e081720f38508209711e25572a5b35ce14a19f07048b16600000e86c76376517883c74c845844774, 0x68b1868197d226a00072820f1d768b35e7c16ba8aa26a00074c8458447741787637658360fe86c3dc3e200e84e88d0331cd83c06701c3e91c40ff3fc3ef0d53ed12727b19000421633b8170f65941fd7b51df2c132a0452fc56c0f600068b8a9, 0x3f00a00000e86c00a3920fe3e284e88d0331cd74c8458447741787637658363dc83c06701c3e91c40ff3fc3ef0d53ed12727b1620de02605f03644941d1908521660400f631c35326a1eb8aa7d21ae2bb00a00000733b2d35b32551f520f26a, 0x3e442374c84476300e01c84e84577402688d0223e985f0070fe17876586c03383683c1903e23dc1c41cd06741d0ff3ef3fc0d53ed1b042e05f01542d46103645545212727b01400a8bb3942b438b0311862b16ba2d80042fd35e8170015942cf, 0x28a88345903426d00040640a03526a0008748821ae00016639d83819246646703616600004b0f603545205f47e22606042042138c20120389d3c416600089b28a85c0f600022b0313dd3df1130d543e03f0007728400310000781a639d014000, 0x3fd17b3cb26e2263fa3e805e28a3f340a1770354062d20008823cb8742012274413e90d22b900026d3c22262858742b10002273e92730d228500020026e3c92730008342262273fa26e0003fe8813e82271ae3a941f05e3f347e17706126a, 0x3cb26e22640a3fa03505e4063e41773490000340352f345a42305d2fc0004033c61132f300073784677977a42277d78377e7827802e80007857860d27873e90f02e70003fe3fd8433b83b617b3c53cb03826e2263a98812d20f046c4540352d2, 0x772273de2b94841142d24793492f306139f34a1a734900077944a42503828b3b234a00077973784639b78c78d87b87788b3b62e72e83b03b841f26e2273cd3e90d24414332fc34911411347905d0614533490000382894093493490003fd17b, 0x44144042901442822703f44642f22642042120300a00004b73784601403f40516684a2143ee0770d30d443e4193de8543492030494208822d203f00077973784639b78c78d87b87742238f3b83b63b088b3fd3fe26d3c22b12264414338740d3, 0x1293e20671c441d22819006002603645512727b3ca0078bb2b43963941862d800430533b2d362851903f0828aa0975c26436210a481748b11e1660002d374c8458447746ba35e8170016a259411e2cf33018c6420e503f0004233e400a04b022, 0x88d03301c1293e20671c441d22802603645512727b1624013ca19083600700421672b72a30533b2d381720f14a13659411e2555b319f48b0500706430308aa5975492cf2cf00004b74c8458447741787637650fe00e84e2293c883c88d03301c, 0x6e3ed0ff3fc41d22883c0671cd3c874c8458447741908360260073d63920600154614250364551270de8081662cf31c3533306341eb03067e3162e434e62d16600030533b2d362833000004b74c8458447741787637650fe00e84e2293c883c, 0x3f8aa0975c264362107081713611e48b03f00004b17876376583c00e84e0fe88d03322901c1293e20673c874c84584477419000731c3533306341eb03067e3162e434e62d37700004b01c00e84e0fe88d0333e92291293e27637651781c43ca, 0x11e7b948b2630712556442a836189f59130118600004b01c00e84e0fe88d0333e92291293e27637651781c43ca06e3ed83c0671cd3c874c8458447741900260070361270de40127b80807942505f3770042cf30533b2d32b4396394628186519, 0x46100e84e0fe88d03311346301c3fc2291291c441d2283ca3e20673c819000727b3052d333016210751919f27f0751868af6880308aa67e81303d6ba8a536735e25571a55020f6991c82cf00080802688d05f5c20446f16211858177b8136594, 0x19027b37730210727b00004b01c3fc17874c84584477483676376583c00e84e0fe88d03311346303f3e92291293e21c43ca06e3ed41d0671cd3c819000425d21027b2cf16239627f21620f21916200000404b17876376583c74c845844774836, 0x84477483676376583c00e84e0fe88d03316611346301c3e92291293e21c43ca06e3ed0ff3fc41d2280671cd3c819003f46101516282927b21003b25d10726f01500004b17876376583c00e84e0fe88d03322901c1293e20673c874c845844774, 0xe50568c548c0560007e668435516200067e04403b3578aa80d7327337892ca2f915b54f10700035331c82988d02637c4ef2762d873230533b37067e04403b80d35e81713659411e8a85a96cc7128c603f00031634e67103b00004b17874c845, 0x4b00e74c8458447747637650fe84e2293c801c88d1293e217883c0330671c43ca83611346312703f35331c82980819002633b3851070305c26f16212708175f113659411e1352b40562d830b37034c2e26651070008a132a5f31626756698bf, 0x67e6ba36531634e5503352ff66b03f00000704b00e74c8458447747637650fe84e2293c801c88d1293e217883c0330671c43ca83611346312703f35331c8291901076341eb3570301b92d873273367e1da1e115b03b59d0f91d35170f9000007, 0x33b30507588d02667e04481303b80d35e81713659411e8a86cc6bc8c68c171a55e0f900004b17874c84584477483676376583c00e84e0fe88d03311346312722901c1291c43ca3e20673c819000731c35303f0f93056226341eb36a0308aa, 0x59411e48b50c0706432702ca18c0e510a0c65f207000004b17876376583c00e84e0fe88d03322901c1293e206700433b3058081c43ca74c8458447741908360260076280f90305c26f16212708175f113659411e1352b40561fd35a1635f3056, 0x76376583c00e84e0fe88d03322901c1293e206700433b30502605f1c440174c8458447748361134633ca3c819005651919f07003025681720b35e7d86ba50c09705600004b76376519f74c84551900480800e88d01c0fe0075c26f1621817136, 0x1c43ca06e3ed0ff3fc3ef41d83c0671cd3c874c84584477419083639d0260071661134630154690361270de40107942503f00433b0563960e121672a81705013659411e48b19f2d71850307b86f11f77b91232632195b349d02001500004b178, 0x6213052d326321916e3303535191860500007637651780fe01c00e88d74c8458447741901561c441d84e0333e20260110ff24f1ff0d51b08363dc28600a83c47d0154850791171b203f00004b01c00e84e0fe88d0333e92291293e2763765178, 0x3700568a916937163480d35e05000004b17846439474c84584477483600e88d0267637650fe84e22901c1291c40794010364693ca83c0333e20673c800781764a13659411e8a83052d300664433007151948b0560002108082285c21eb1f727c, 0x700003573352cc0701692f535a6556628aa07000071943f2776528aa0700001857b87b904b17874c84584477483600e88d0267637650fe84e22901c1291c407940103646919006039205f0ff3fc3ca41d83c0333e20673c80072100508af357, 0x8458447748360070702750be2ab5085635510be00004b17837c1df2c107329557e07000004b17874c84584477483600e88d0267637650fe84e22901c1291c407940103646983c0333e20673c88af3704103f407070a0563990560003392d1070, 0x27d3532ea6690de00064a70a39930504b74c8458447740fe00e84e2293c82d117876376583c88d03301c1293e20673391c43ca81711e59413619002637c1df2c107329557132f6c68c60be1cc18719c71d71b6273160be00004b1781df8bb74c, 0x35351919f63851e1540e100004b17876376583c74c84584477483600e88d02601c0de2f535a5456622b439400607329556f0de00004b17876376583c74c84584477483600e88d02601c73273316971943f2770de0732952b439400656f0de000]
private def c_0_4 : List Nat := [0x7b904b00e84e2290fe01c88d12917874c8458447747637651900603921c43ca83c0333e20673c885202600770a81764a26339913659411e3392d13050be0de1da2bb37029b4ef07329557022232972d0e133031e0e221963853f1540be00072d, 0x4b7637653538290e174c84584477401c17800716972e72f37c1df2c10732955853392d12828b61cc2ab0700e500004b76376574c84584477401c1780078a11da2bb37029b4ef0732955833392d110e82935371734c2e26560e10001857b8, 0x77483600780d3352ff2cc0f971943f2f030a6528bf32751919f0976e06d26b02f80b43417ea11c64d7e768c2db0b400004b01c17872e72f7278b62b43941cc2ab5880f900004b76376574c8458447740073530e571943f3716343392d16590e5, 0x40103646983c1900603920134633ed0ff3fc0671cd3c80070500560be0e10e50043392d10b437134c2e22827273518bb6571692f505000068b81904b01c00e84e0fe88d0333e92291293e27637651781c43ca06e3ed83c0671cd3c874c845844, 0x3e92293ca0d53ed1a305636a7073102a51c65680560008082105c26218176f11231f75502eb10552668c12b2db24252405600004b17874c84584477483600e88d0267637650fe01c3e984e2291291c40333e23ca06e41d22801547d05f425079, 0x2f172505600001c7637651780fe00e88d74c8458447741901561c40110ff3fc17a09784e41d3e203383c8363dc28602624f1ff00a0440504851170791b21b41810072101eb45e2d306039218d72b3011cd0454638085c26211857b87b9263817, 0x88d74c8458447741901561c48363dc2863e984e41d0260110ff24f1ff00a2293ca3e20330d53ed3fc83c0075c217a1eb0441f76f162109705081745e48511e2d30791171b41b246318106039212318d72b8290566bb6b67e75a97ea7322f88a1, 0x3e28674630566888af2101c43dc2863e941d0260110ff24f1ff00a2293ca0d53ed3fc3670b42d70be1070b40008af1d437010700088d0268a81a36bc0be00081725867e71a20b13a2e324d11c22f2cb5200b40002108087637651780fe01c00e, 0x2863e941d0260110ff24f1ff00a2293ca0d53ed1b03fc1cd03d0300502584641072ab1cc47d4858172b439455070407959411e2db12e2421b440157618126800151f1e503000017876376583c74c84584477483600e88d84e0fe03301c190156, 0x1c00e88d74c8458447741901561c48363dc2863e984e41d0260110ff24f1ff00a2293ca3e20330d53ed3fc83c8674630b40302d33f90a003000017876376583c74c84584477483600e88d84e0fe03301c1901563e28674630568af2101c43dc, 0x7ca7cb7cc4b36d167e01c06e3ed1cd0268bb2b40c972e72f4d41b51541d10f851e51a6981dd13c7d87225ba70d0a313659448b0b400004b76376535119f35367e74c84584477401c17834e2e46572f51048bb2b423b0560002107637651780fe, 0x7cb7cc4b36d167e8447748360261c40794010364693923ca41d1cd3c88520070560b41fe72772b72a7101da0c91f507151e0188aa68a13451a53b16c0180007895494a901801800004b76376519f74c84551917883c00e84e0fe88d033067353, 0x8447740fe00e84e2293c843f76376517883c88d03301c1293e206771982b1908528360071fe7101fd2953578a168a5673271340c65f251a20918816c19d5b205600004b76376519f74c84551917883c00e84e0fe88d03301c1293e20673537ca, 0x5600082b0047ca7cb7cc4b36d167e04b01c7637650fe17800e84e22988d1291c40ff3fc83c0333e20673c802674c84584477480d0568bb7320b432768a1ab7ce8b27d035e6d205600043f7196293052fd39970a3352cc2f00b400004b74c845, 0x1882b0562100442d703d3576888178a573273335e37b6a001800082b0047ca7cb7cc4b36d167e04b00e84e2290fe01c88d12917874c84584477476376519006039283c0333e20673c805634e3733162e410468a1b16278bb3053077336e92f6, 0x732951da2bb14a5700e632951e7221d703d00005004b17874c84584477483600e88d0267637650fe01c3e984e2291291c40333e23ca06e41d22801547d05f42507940103646983c1900603920134633ed0ff3fc3ef0671cd35351919f351004, 0x1da2bb1d78aa6d86d32553295b357020905600000704b74c8458447747637650fe00e84e2293c817883c88d03301c1293e206730a69d0047ca7cb7cc4b36d167e1900603921c43ca83602630533035e8175505942d77ce0068b21fe72772b72a, 0x8361fe7276511da0c98aa51e1f568a10a1500e611966f0be00004b17874c84584477476376519085200e88d02684e01c00700621d15c5ae0b400021000704b74c84584477476376530a17819083c85283600e84e3941fe72772b72a651073295, 0x41d22801547d05f4250794010364691900603920133ed0ff3fc3ef1cd69d03d39970a3352ff2cc6230560b472b72a0be14a01300000704b74c8458447747637650fe01c3e900e84e2293c817883c88d0331293e206730a69d2ff1c441d2281cd, 0x7281fe6518aa09705681b6d820d0e336d8a713611e48b05600068b8190c735705600034e2e465603d00000704b74c8458447747637650fe01c3e900e84e2293c817883c88d0331293e206701830a0507ca7cb7cc4b36d167e8360261c43ca06e, 0x6344b36d10ff3fc3ca05670a81739913659411e2d733031e05200669e48b1fe0c30e38aa2954b761a04500600068b04b01c7637650fe17800e84e22988d1291c40ff3fc3ca83c0333e20673c874c8458447748360073352ff2cc62331e0520b4, 0x2cc6516238aa31e6d87281d700600063488d02670a81739913659411e33031e69e7288aa1d76d36c27bc8c672e71d37505600000704b0fe00e84e2293c817876376583c88d03301c1293e206774c8458447748360261c440103646967e03d80d, 0x500a03392d100600600005067e04b17874c84584477483600e88d0267637650fe01c3e984e2291291c40333e23ca06e41d22801547d05f4250794010364693ed0ff3fc83c0671cd3c839d00701830a01303d63480d0063941fe05635e3352ff, 0x3750700de0150008af8a83182af1d164060502728c4b601300000e01c88d0fe17874c84584477476376519015603f0603928360261c43e284e0330110ff24f0d53dc2863e941d1ff00a2293ca0f142507940103646903083c1174633ed3fc067, 0x4250794010364690303fc83c1174633ed0a02d10673394b36d167e0061b41cd55e70416570269871a2db12e2427d801539970a22f2cb51f01500088d0260360f130582768b8171365948c60136b16b67bc5a90157e171372e8a10150002af1d1, 0xa314848b0560001402d482d82e05000088d0268c13665ba0270004b36d167e88d02620b8ac1a370301800074c84584477400e01c88d0fe17876376519015603f0603928360261c43e284e0330110ff24f0d53dc2863e941d1ff00a2293ca0f1, 0xc306e3613726b302700062004530109706e0b40be7081c63105680c300062004530130e36556871e1bc3182af5690be0006200453010972a529c70836571e3181d15690b40002db12e24251f06e00011e5946c36c75a96b61a36b27bc6d31d7, 0x76376519015603f0603928360261c43e284e0330110ff24f0d53dc2863e941d1ff00a2293ca0f14250794010364690303fc83c1174633ed0a02d10673394b36d167e0061b41cd0076200971811fe8aa68a02705070313611e8ac8c622f2cb056, 0x1901563e21c40110ff3fc8363dc28684e03302624f0d53ed3e941d1ff00a2293ca01501867e03f0f142507940103646983c11746306039202771a13a2e324d06e0270007d822f2cb52006e0000157ca7cb7cc74c84584477400e01c88d0fe178, 0x1365941a37ce3058b206e71a6208c63011810450130561fe3610732956c86c40b436b72837b0be71e7133656706fe0130003182af1d15690be0000b40be7081c631056d0b40003640db3726b306e00000e0fe01c88d17874c845844774763765, 0xfe01c17874c8458447747637651901563e20331c40110ff24f0d58363dc2863e941d1ff00a2293ca03f0f14250790061b406039240103646903083c1174633ed3fc0671cd0074b367e7ca0a06d17cb3392d17cc0150187d802770a817550399, 0xe88d1901563dc84e03383c3e206703f0603920261c40110ff24f0d52863e941d1ff00a2293ca0f14250794010364690300131cd0e50e10150061b43fc7f17100971810060000042d133934c3712e228238e3512f51b101500000e84e88d026, 0x83683c1901563dc3e21c42861cd06741d3e90110ff24f1ff0d500a2293ca03f0f10604253920794010364690300130e50e10043392d10150f982b27730a07329519f0062ab1cc07057d1fd2b400600074c8458447740077637651788360fe01c, 0x130130000ee3e911244d17c2883923d60138360377a73fa44906001300047a48706007947501300000e74c8450063b477b84477429373e73f17d02288d02684e77f23f3280d001100000e88d02674c84584477484e01c7630070fe178765033, 0x1552f45c23953b32722c980821032e5236211fc26554d58417301800000e00602201101374c8453b477b84477429373e73f17d84e01c8361900ed3dc1c441d0ff1ff0d03ef28801500000e74c8453b477b84477429373e73f17d88d02601c21b, 0x272ef14e0304ef4c937067e81325268b1af1aa82720b8ac4d91651368ad0944a30270002108082328aa2c95c232e52262125f1f954a5821710300002108081697193255f26782bd8aa8b05c23b76211b38170270002328360ed3e83578a137c, 0x39912170a4ef4c96f268b7e212501800029735e5970304ab3702c28af4ef57112132e03000081713632c05b4ab0300008363c23bd2660ed3fa3e80d488d0331113330ef2003c836011f0187330267320b115b3fd1e33873b30202720752103a4, 0x14e2ef2103993b370a38968b1fd3932e91445561211256f20270000260384698363c20ed3fa11188d0333333603bd2662003c80ef3e80d43873fd11f0187337321e315b0b10273693893951fd69d2ef14e2e914455654601b39a17f030210, 0x5441f016821256e03000081718e54d1200270000260384698363c20ed3fa11188d0333333603bd2662003c801889f7b57f16ba0271693957193253b32725f28082bd1836a201800073273315b8363c20ed3fa3fd37002735e2528173a411e027, 0x4783334182000d40f30ef3f13c84422a73600d501882982b6702f535a1632d569d67b3b32722ca8085f31832c38177306a718e8c202713611e2328aa1b32ee0cc1590446bb6f132e0e91056c63610301823667150dd0c16050270002e1138520, 0x3000000e84e01c0153fd74c8450063b477b84477429373e73f17d3fe0110220133c21112cd17728f40319588d0330ed4780260cf06147e0ef3d50ff01002702700002631b0384698363fd1a51773b477b88d0333c23bd0ed1118552663e83fa, 0x47e0ef3d515b51c44c2e91444180ff31d21970f72952a1d225070d21f03f00000e00602201101301c01574c8453b477b3c20ed3fa84e0260cf11184477429373e73f17d3fe3fd28f47806147e2293c843f3608512d10300300001a43393fa809, 0x19588d0330ef3d52293c838782b43f32503080821018381726303f6420202ca3e054212003f00000e00602201101301c0153fd8bb7323fe7331e384e74c8453b477b84477429373e73f17d3c21112cd17728f40319588d0330ed4780260cf061, 0x80d84e2cd17740319588d0330ef3d52293c83873b30202ca8082105421838173e012005b00074c8450063b477b01c00e0220110130153c20ed11144c8447742e91443fa6340260cf29373e73f17d3fe3fd28f47806147e36080d84e2cd177403, 0x72f2f51631de15451e05b37d63f33980818381726313616e1d652a70f72921237604a70d4a81d711e3bd03f00074c8450063b477b01c00e0220110130153c20ed11144c8447742e91443fa6340260cf29373e73f17d3fe3fd28f47806147e360, 0x71e71d1d213e09d48f05b00074c8450063b477b01c00e0220110130153c20ed11144c8447742e91441857b87b93fa6340260cf29373e73f17d3fe3fd28f47806147e36080d84e2cd17740319588d0330ef3d52293c88513701382e103f38e72e, 0x63400e84e01c0153fd74c8450063b477b84477429373e73f17d3fe0110220133c21112cd17728f40319588d0330ed4780260cf06147e0ef3d53fa2293c844c3878bb1442e903f7f18af4ef4d42ce14e2ef54611a5563b302032e05b03f000, 0x5b0ed01077f11187044c4733398563c83b337d3950100002663bd05b00001c01574c8450063b477b00e0220110133c20ed3fa6340260cf11184477429373e73f17d3fe3fd28f47806147e36046472b7103705457271fd03028432e1643be030, 0x133c20ed3fa6340260cf11184477429373e73f17d3fe3fd28f47806147e36088d84e17740334a0792cd02745c03f46472b7100303700105452106f132e1fd2963be28401000001c3e974c84584477484e88d0261783fd3fe3b477b0ee3033c2, 0x77429373e73f17d3fe3fd28f47806184e17740334a0792cd02745c3fa47e2293c80102ea85130b7b52ce2f415537c35763436080d1950330ef3d51382e154311a5523b38082102841833b781712003000001c01574c8450063b477b00e022011, 0x110220133c21112cd17728f40319588d0330ed4780260cf06147e0ef3d53fa2293c88510108292ea31c30b8a18bb15503071e71d38313e51c1d31d95a75aa31101000074c8450063b477b01c00e0220110130153c20ed11144c88d0260cf844, 0x133c20ed3fa0260cf11184477429373e73f17d3fe3fd28f47806147e36088d44c84e17740334a0792cd02745c0371950330ef3d52293c84188510ff3392d137d3a701801800000e84e01c0153fd74c8450063b477b84477429373e73f17d3fe, 0x2a256d01000000e84e01c0153fd74c8450063b477b84477429373e73f17d3fe0110220133c21112cd17728f40319588d0330ed4780260cf06147e0ef3d51ce13e48a03f0004b36d167e6cd6bd36403000001c01574c8450063b477b00e022011, 0x3b477b00e0220110133c20ed3fa6340260cf11184477429373e73f17d3fe3fd28f47806147e36080d84e2cd17740319588d0330ef3d50104b367e6d10188082100441838175972525501368a81206cc6bc8c00302961b603f71a3667041c330d, 0x446888af2104b36d100e74c8450063b477b84477429373e73f17d01c0153fe0ff0220110133c20ed3e811184e1773fd28f41820288d0260cf47806140334a07943947e71a6cd3673042961b67047021c330d2a256d03000001c01574c845006, 0x43901067e3164b36d12100301ce2ac03f06e6bd29607003000074c8450063b477b01c00e0220110130153c20ed0260cf11184477429373e73f17d3fe3fd28f47806147e3041b656e0700004b36d167e36436870306e0000445ba6cc8a803f000, 0x2452de0705243bd8ad03000088d0267b58a00704c220b0810700001af2fe4c215d08107000074c8450063b477b01c00e0220110130153c20ed0260cf11184477429373e73f17d3fe3fd28f47806147e3fa0ff3e884e17741820288d40334a079, 0x77b84477429373e73f17d01c0153fe0ff0220110133c20ed3e811184e1773fd28f41820288d0260cf47806140334a07943901044c2cd02745c03719503347e0ef3d53fa2293c84b367e6d10303b301837862226f35f0b88263652388aa121688, 0x3b754612000600000e74c8450063b477b84477429373e73f17d01c0153fe0ff0220110133c20ed3e811184e1773fd28f41820288d0260cf47806140334a0794390103fa47e2293c80302e231485134c2f535a16362e07000000e74c8450063b4, 0x110130330153fd3fe3c20ff1770ed1113fa44c85128f2cd47840341806119534a47e0792290ef3c83d502745c3e820243901003018534c3713142e27b88b77b900469d36001880821018381726307038e8a114e2ef3701fd7f18af1442e92ce, 0x300002dd2ec04b77c2fb0d10300000182fb02700001884601800000601501800004b73701500000e0130130007793b001300000e44201100000e44001000000604b00e00074c84400e01c84e84577402688d0063b42930cf02277b73e73f17d, 0x28846746603601c00002b1a401c7378463ee44185907903c4862fb77c1170d13de0b400001c73784684522a78d3ee17685987b43587707983848402b07b3de2fb11702b00000e8590a00000183dd0970000182170730000183de070000018030, 0x110100300700d50a007375a0130b44250790b80be7580c37550c60000c100e8770c30000c100678d0c10000c122a0c10000188450c10000062470be00000e4340b800000e42b0b400000e01c02b00044185901c1763ee02b1a44058380b443c, 0x44120001c3fd8590c92880d23c20cc0cf40644907a11639c3bd20217941e0cc00003646903728a39c0cf0004423e54240d124a3e10cc0002002883c30c90003fe3fd48787440541728817b41f1793e520239c07a4490360374690c7000027, 0x7550dd0000068370db00000e4350d000000e42a0cc0000068340c70000270110100300700d502b0a00970730133fc3a20c605f42407924a01c4850780c600000e01c01c00085942505f43501c44148743c83c3fd3fe0c70cc46203619546a01c, 0xdd0f10b44253e60798730b80de0e90e10ed4010c600019483c4040ed0000060e10e10000060e50e900026e0e141e1790e500026e2271220e100000600e2150de0000270110100300700d50a007375a0970133e54240cc07924a0d00db7580c3, 0x300700d502b0a00970730c60130f10dd0b43fa47e0e986a05e3ad0f81ff2883c30c600001800e0ee0f80003de7793b23913ad3bb0d589c4412871ff3c30ee0000062270e90000f20603860dd0000c60270110100300700d502b0a00970130c7, 0xd22873c310400002b0100110d11143c83c13ce17b5743ed0ff0000100110970f90d10fe0000183df0f90000100110130270300700730970d50a002b0c63e54240cc07924a01c4254850f307847f39d0e93ad0f81ff2883c30c6000027011010, 0xa002b0790d042506132047f4020e910e83c3fe3fd17b11110e00000600e1111110003e542a17922741f1110000130a00c642532040206101c02b0100114850ff0730771044781ff10a42110e00000622610a0000c601001107807739d38744b, 0x24a4850c685110e0cc0100110d11143870780331192033ce2f30e911a47f06111900000e34a11a0000134240793e50fe24a0cc0c641e40210a3204761190000134240793e50fe24a10e0cc0c601001187f10a4764780611110000cc4240c6013, 0xc60100110133e54240cc10e24a11186f4874850260780773ba87f0c710a44c47803705d3f345201428728846a0140003e54240130fe24a0c60798514851110770731191201a40c312111100000e87b1210000060a71200000134240793e50fe, 0x2b114e00013484a88d0c783c39714400000600e34913e0000063ee13800001821413500000e87e13400000e88612900000e4411270000140130601111190000140fe0130dd0f20c738c1110000140fe01305f0f10cc10e00001822b0cc0000fe, 0x3de0d316e00016c0d316c00001816616c0002dd2ec04b22b3d215d46828b03877c1660000d32893d215d00012713813513412984a88d3c214e15615c00015002b88d84a15415507015600000e87615500000e2e715400000e0062e8150000006, 0x84a88d0d41713e817817c00015017303088d1351381548843c20f217800000e78517300000e00616e1710000d43e80f23f03fe3fd73784622687422747f3f505d0611db16e1161a739741617b16e0003f5449471193078458453387288114441, 0x74a38874b83478c40478d83674f75175344775418d00003803406105d45318c00000628518800000626e18600020113517c1820d33cb1820001341291812021783e818200000e00622683488d88617d18100084a3ee26d17d000138135134129, 0xe8541ab00000626d1aa0000771144791a300088d18c05d1381351291271934230d33fd3fe1712f33cb17b1930000181931930002dd2ec04b44044121419388c87d15d1930002dd2ec3ee21484a04b02243318d34907711648419300079f, 0x7041c41c71c400070270412e0954891c400067e09913a1b91bc0000181b91b90007721b91b90008074a71b900000600e2b91b500000688c1b400007707b4831b200000600e1b01b00007378467793b083488c3c73d287d28928a4414450d21b0, 0x14e2fc47f45a3ea39f30f1af1c51c44d859f1c614d21018978a3022d033871c4b413956d4953711d42e213b1e91695253780ba0ba00000624c1d40000610cc1cc0f30f91d100001800e0311cc00068b2588191c60004b35ba1bc6d171a8a7366, 0x4ef4c936713900013512916c88d84a1344031b21b407b0d313828944a1d10ba4593d81781710ba0001291350d32893c520141f84a13440307b44a1d12f345d2a41403c611c68b02313816c88d1b21b43fd0be48528a3f03e81781710e93c2, 0x12916c4031b21b417c3c215415018114e1934210e947f0d31b540940d1aa2f307b4850ba3661396205ba6938aa3012ce1c63b92103323022d013b71b3132e134b6270ba00039970a68b81b20d0505ba68f18536d23c7b87c17c28207b92e513b, 0x1ae0003c21890d41890008743ca2021890000061ae17800013512916c88d84a1344031b20be1b417c1383c215415014e0d31b540918140d28a3ea1af3c611c68b0231aa3fd2f307b4851c44d81c621081b05020d0ba0ba00084a13413888d135, 0x3fd3e93fa11910a1cc0d38743c517b3cd17c1711d72000d21dd3d91df0000060e51dd0001da2270e51db3e92880e50004060360374691db00026e2273a83e92001da00000e0221d70000e987410a3e83fd19517841f17b1890f03f3177191407, 0x10a3e81e501410e1f547e3c21f70260131f90101fc0000f91950d401101410e1f52874cb1f70333ce40717b1f90003873e305e0f24801f700010e1191e947e0f01f50000140fe0c64808810f10cc1e90003fd0d31783c541f17b1e50000270f9, 0x1ca00077200f00f0007b51ca89408000f00000e00a00a00000a02244144078500f86a2e87371768461fe1a443307838d1143de3dd0d300a00000f73784684522a78d86a17640542883805e87738d87b0f087875a1fe0003fd1950f91df0e9874, 0x1821f2220007724a421f0001396208aa0443022d033832449521b5452e935238b62821d0007337322151e30b14b921b0007327332c62150001731501271d71190450b32926ba82112800f1bc14081720b5ba28c71a6062ae31734f33c3065f0, 0x5e073037f3506b68af2580003780ae15825625600012423649f25600000624f24f00022324f56c17224f00024c1fa73224f00068426124c00009212e23f24a00001823f23f0007724ae23f00040011411347905d06145323b00000e4fb22f000, 0x39713e83c3c21244b36d17033cd70412e22222f4211541500e91aa3cb20116c3fe3fd3c767e40341403403818c27423b47f4792360d61144482f21a739f08524a49b33924323a20c25837c2f432a3022d063b23a00024f21b82b35a2566f76f5, 0x70412e22211c70a35f39912423a11307b0f74232f205d40947f45a28a2890d645d23b2d32ce7b57f12436a724f2e63182f71585525280c02365eb41135023a0007b57337322151e357b2430000fb07d3a554521b23b0001291350d307013888d, 0x7040952a622f21d00088d13839713e83c1293c21350d30701541501aa16c3fe3fd3c74b36d10238a77031b321d70423a09223a00013888d39713e83c3fd3fe4b36d18a71b37033c24211291350d30701541501880e91aa3cb20116c3cd3c7023, 0x6d17cb7cc21d71a09955e1bc01d11c2b08175507ce15f6088b23616c76c323c35721b82982b1c872623a2b80a54b721d00072a72b1d823a00000e01d01d0004b36d188d13839713e83c1293c21350d30701541501aa16c3fe3fd3c702323a21d, 0x1c66c126500000625b2610007e625b25b00072f72e1de0ac2c04b825f00000625425d00068d25425400082982b23b27872f72e1de0ac2c04b825800072b72a23a2b80a54b723b0001291350d307013888d39713e83c3fe3fd3cd0234b367e7ca, 0x67f7eb72c36c7ea2687e772507436b0a17007086b337926d0bc70a69239909913a1240844af0bc00011c1c60156c508913a4a50bc00000601501500001584604b21f4fb0bc01500071e71c36726d0001de0ac2c04b82680001857b87b92637ba, 0x28a05d40140947f17f21d4b35ba1bc6d171a8a72ae36601d70408b2a622f08b0001283373013b921d00088d13839713e83c1293c21350d30701541501aa16c3fe3fd3cd3c742102321d4d825821b8a18bb23b25d25f26137163426514753e151, 0x4b367e17f20b6986d114f25855e2a427427500030f3475ea2740006ad3362580004b367e6d10bc17f0007038ac0bc00013888d39713e83c3c24211291350d30701541501880e91aa3cb20116c3fe3fd3cd3c70230bc1b381711c1af3ea3e4, 0x10a11912821d04530133701a08b27727b2a42742740001191280454d86b16b627b28535932a2c55ee27b00027c8be27f3634d42e134b3136025451fd2850006fa70182b27f00020e36253627c0001191e13562bf5ed27b00068c0952a622f277, 0x7e72867ea7c97cb7cc28c70530c3432d928f27c35932a66a28f0002ef1e135662b28f0007eb7cd82a28c68137e28c00069468736428c00028628c2860007d67d728c00028628600028628c6f06612860007d67c828c0007d67c728600013484a, 0x68c29d36b6901ca00017315059f1d77030bc2ab68c70a35f09239922f12408529d24a60f30233834c34b4b44954d429d00017f70368c29c12e09211d2222ab00080d1c637129568329c00081136567e2950002ee28f18e8061c66b529300017f, 0x2b97d62bb2b900068d7f32bb0006847f22b90000752101c667e8130bc2b400026569469037918e1c66c52742930006903796b58068ac2ee27400017315010a1d784a1343971351271191ca08b27526512859f21d27430133701a2c9293703, 0x59f2b43b33023384b44952ab7e72b928627c7ea2bf7c97057f97cb28c7cc2ab0002bb2bf2bf0006847f82bf0006847f72bb0002b92bb2b90002bb2bf2bb0002bf2c12bf0007e67f62c10007e67f52bf0002bb2bb00068d7e67f42bb0002b92b9, 0x7ea2c62a43472f82cb60c3727dd27b00068468d7dc2cb0006847e67db2c60006cf2c12c10006f02c12c100068d7da2c100018e17315012833726512737968736b55028f27b2a634760c2b400059f2ab1c62772103023384b44952852ab00017f, 0x2a455067e20b69829237222f08080d6a628f29d00037337167e28f00068b8a98193577337322150b11e34c027b0001731501271d712859f21d30133701a2c92932ab2b469b27b27729d01a00018e2931731501283374d81271197e72c128f27b, 0x70470209512e22201a0000452922dc8a729d00084a13417315010a1931a94261d739712708b01a4b367e6d129d01a0001731501271d71198ac27b29d0007027032a455068c0951c727b6b029d1283373013b956622f26c29200527b000702703, 0x1b00be15481720b1823fd38615007f0ba41f1881aa19503418c1ae1fc00a1a31c42f21af1a93ea41401a1a739f00a00084a13417315010a1931a94794261d71a347f3971354694671271191ca45801a0450b329229d2dc12800f1bc5ba71a366, 0x341e44091b000013813413e1443c288d12913515c0d307015415018241f1863c784a3971aa16c29200a8171c621059f3022d03384b449518c5362e935238b62800a0002e134b31362718c0001351290b313813413e84a88d0d316c1ab292070, 0x301cc16c02b4453ed39d86a3e90d40e929d3fe14e8741780f610a41f26a3f31772ab00000e0f60f60000d20c783c1ca40487311428a3ef44846828729d0000060491ca00025d0a214749d0a200013488d84a13841f1863971441291aa400411, 0x1a443e1fe1173f344a10a0f38733e71cd00000e1fe1fe0000061762d80003fd3fb1922d40000180062cf2cf0008343dd3df88c83c4043d186728a43d2cf00000e89b2cd0000182142140002142dd2ec04b3d13d289b2140000183d12b40000d2, 0x1cc0f90d126a1171134832ab00000e43626a0000d20301cd1b40be1fe39d86a3e90e987417841f10a3f31773f02ab26a1cd00039d0f61341aa2ab0002d88381a44051fe0000d22ab1350f92b42141cd0d128a2cd0f62cf46746b39d1922d42d8, 0x2e326a10a2e413813e2eb1160db1cd0000068802eb00077f3001148512e40001f51cd0302ab1b24842d41210c32d947e1d14781162db3862e307a2e300000617d2e300000688b2db0000f005d4812d90000301350f977f0d107726a2d40000cc, 0x6e06e0002102581c667e2ab8ac35d25800003f4b36d16cd6bd06e2ab0002101cd1271f516c81735f29225812408524a70468c6bd3612ab1b36bc2a434722f0425ea3010d61287bf2580007720832ab0001f50300d21cd1210c32ab2d41b2484, 0x3971283011b059f4d82654233e93cd3863fe3fd3323380663b92103f92ce1242364094011950342f21a739f01a0a23ea06e32e2d48bb27828506e00023a72b2582d400084a88d0a11464902580002102585507027031c603f2ab36635d71a68c, 0x4264795b408b3532e418e1fd2562560000062592e40001383fe12988d28a2ce3ea63532e0e204e4902e300032449518c5362e935238b62818c00013813413e13512914415c16c0d30701823c288d15415041f1863c70e984a1881931a347f1aa, 0xe225600000617017000013813413e1443c288d12913515c0d307015415016c84a18241f1863973c71aa59f18c3023f92101248084d85c26213860400e918819347f12830126500a1a34233fe3fd65919f2e34094010342f21a74001a939f236, 0x13e1443fe13512915c16c88d84a3c20d307015415018241f1863973c71aa4d859f18c30218840928a3ea32e0e91931a32893fd4031a945d45a3f921047f1283011b02361243860402654238a129b2ef1e13562785b425617018b2ea02a5ab490, 0x2106218173f91246f13860400e918819347f12830156600a1a33cd3fe3fd28553672f72e6bb5502e93521de0ac24a68c08b1051b33614264b81a92be2f26d340936d28965b28500025d1475261470002e918b2ea02a49072b14602a000138134, 0x14728523a72b25802a00013813413e1443c288d12913515c0d307015415018241f1863c784a3971aa16c8bb2852e134b3136022850008b913813413e1443c288d12913515c0d307015415016c84a18241f1863973c71aa59f18c3028084d85c2, 0x39f01a3ea32e0a22d427828501a00013813413e1443c288d12913515c0d307015415016c84a18241f1863973c71aa59f18c3023f92100e91881931a347f1283011b02361243860404d82653cd3fe3fd40340945a1a928928a45d3ea32e25602a, 0x2103f921d4144011a92892f245d45a2d301a00013813413e13512914415c16c0d30701823c288d15415041f1863c70e984a1881931a347f1aa3971283011b059f4d82653e93cd3863fe3fd18c3020402103f912423602a1950342f21a94141a7, 0x41f0e984a1861881931a347f3e93c73971aa16c3863fe3fd1952f21a942641408b1a72758ac39f45827b02a00013813413e1443c288d12913515c0d307015415018241f0e984a1861881931a347f3c73971aa16c3fe3fd12859f06e01a2d02c9, 0x23051f12f0000062410bd00013512984a88d4b367e1bc6d171a01570308901d1b90c00ba00059414f4b36d103f0440bd8a86bc0a20001291350d307081720b0ba06e00001a4b36d167e00a13813413e1443c288d12913515c0d3070154150182, 0xd31b53fd1c00ba1c601521001500084a13413888d1b417c3c215415018112914e1930e945a3b30234231aa38613512859f1e42ce3023384114b449512f01570309204202163d6263610696b26b76f86ff38001500027c70570729c0bd2da12f]
private def c_0_5 : List Nat := [0x846ba35e55024a70462071a09913a0ba12f0000180ba0ba0007724b00ba0000062340690001291350d307062263435f82601502100084a13413888d13512916c1b417c3c215415018114e1930e947f14f2920be28a3ea1af11c02345a03539f, 0x3c212401a00a88d15415018241f0e984a1861881931a33cd3c73971aa16c3fe3fd12f3022d03384b406949502d8aa81968b59708b4261a92f245a14e2e935238b62802d0005451fd16925d2ea26143f5cc14e0004b36d167e84a88d0442ab8aa, 0x12f38b35213512916c2e91a928944a4b36d167e0d307013813484a88d3012ce07d51b06304656a5920f71f435e78a1c465b55071a8a83611451396c014e00000612f12f00075e68d16d12f00000625108b00012913513813413e14415c0d3070, 0x3b35b516d00013884a13413e1443c288d12913515c0d307015415018241f0e91881861931a33fe3fd4031a940928945d2fc39f3c728a3ea02d37c12401a00a47f3cb3cd3971aa16c3862e93525b308b25d53814e6ba35e6a715715873314e000, 0x3245b41702e426153818c18b7e52ea5b51fd2165ab1a10ce81725231914f56c14e0000696d62ef5b42e417044a37c65919f35116d2f51fd25d1475267280c518130682d65e1401f859457818c00037c6d61a273223c18100000616d16d000234, 0x1dc48c07d00084a88d0843314f707d0fb7d218c00013884a13413e1443c288d12913515c0d307015415018241f0e91881861931a33fe3fd4031a940928945d2fc39f44a45a06902d37c12401a00a47f3e93cb3c73971aa16c14e6d62ef1e1356, 0x6d637c3c723a72b1fd2165130f781759714653814f69e1432ce6ed0fb3310fb0006d637c3c718b2ea51372b1fd2161460f781759769e53814f2ce1430fb6ed33115100000624c0f700013402337c13888d15415084a27807d1696e50f71510a8, 0xd307015415018241f0e984a18618819347f04602302d37c1243cb00a24f5381a345d2fc3c728a3ea7ca7cb7cc4b36d167e3cd3971aa16c7337320b11e31574cf4b935e2c45506a77ce2ce8b218c07d1510fb14314707d0007286df37b143000, 0x3cd3c73971aa16c3fe3fd40340945a1a928945d44a2fc39f14e19906e14f59424f04653807d82982b8a91580fb5506a77302e935227838b7ce2ce72f72e6238b23723803316c802d00013413813e1443fe15c3fd01a1a912928944a3c288d135, 0x40340945a06e1a928928a45d44a3ea2fc14f39f5940460230a23b302102d39970a11c01570470214500a00013813413e14415c1291350d307018241f06902d37c3c212401a7ca7cb7cc4b36d167e00a88d1541500e984a1861881931a347f3cb, 0x28a0784454130d22003cf01500000a13813413e13512988d0d316c1ab0701b418215401515000a0000062d201500013813413e13512984a88d1443fd3fe3c215c0d316c07018215441f1501860e91883973c73cd19347f1a300a01a4b36d102a, 0xa0001381351290c316c87d01501500000600e01501500044177973784638f3b83b63b075575875a0150d416e44583483c0ed0d285139742739f0f201a3f53c822701500003507840044822805e47f4810f201a0002b183483c0ed3c785139f, 0xa31f0b401500088d84a12913413513800a0d40151713e88840f200a00000a13513484a88d0151b201a48411601500001818d01a00013512900a0d413484a88d1b483c0154278840f201500013813513484a13e00a15c2db0151551563e2, 0xf911311747207d00000a0260a00cc0230d30f90d502d05d05e48142647f10a1131178670603aa48383c20139c0460f606e0003c440130004600015002a17378605d78702d00000e42c02a00010e1191f547e48002105e02300038738d2d8021, 0xfb1131172cf48307d00000a06e0a00cc0260230d30f90d543242647f11306042344839c0342880f646a0fb00000a06e0cc0a00260230d30f907d0a24484530782890674863c407a2013aa07d00003403546a4582890a20000cc0a00260230d3, 0x1d107a47e12410a87406e00001800e1241240003df8383d11241240007793b13903ba0d503544246789b1240004234481cd0353c80fb00002602307d4800fb07d0008814810cc1cc0f30f90fb0000260a00cc0230d30f90d502d10a07d0f3426, 0xe77c06700000a0a00cc0260230d30f90d502d06e0213ba1cd06742305d0f02d947f06002d00000a06e3ba0210cc0a00260230d30f907711406748607a06700000a0260a00cc0230d30f90d502d06e07d0e90fb07707826a4260671ca405486, 0x11a12900000a0f91270d102b02d4450d23bd01a3ec39c3e80fb3c417912406010a21c12400002b12787420041e12400039c07d0fb00000a0cf7a528807d0000f906e13f01a01a0002cf1b421406e0000260a00cc0230d30f90d502d06702d000, 0x3a339c0e913e0350f613446a1440003fe3fd1958743fa1193e90d22000213c241e17c1340260a01cc85c2013c428a03739c1340000061da13e00000a02d8731342002f341e17b1350000301950d11290610ef45845328813400042647f1a905f, 0x12400000a0f902d12702b0300d112401501a3e93ef3ed0e98730c710a2021891ae3c441f0f02cd28a17b47e3c54590f301a00000a02d1270300151240f90d102b0d23bd01a3fd3fe1892001860e941e13517940041341114407a01a00000a874, 0x4263e702a07b48542583c05f32007647f4020e917b17841f14e00000a02b12714502d0d444514705f0f243014e00000a0d202102d77f47f47d0e93c828844840005e0330d11bb43107b10a48587483c1470001f51240230031450000110100d1, 0x77f15816c1b43e839c0601203f003014715c14700000a02d06177f0d416c1201b43f039c3e806015105d0ef1d70030d215c00002d1274450300d214e0614300f215105d0ef00315800000a47247107915100000a02b12714502d77f14e0f90d1, 0x2d07b11307742543b0d00331d105f83c47f3ec18218c00000a02b3c10f910e31f3200d40e944516e1820003c83ce28817b40716e00000a0d402d77f15816c1201b439c3e80601471d717342315010a1718740270e90ef47f14700000a0d402d, 0xd31930701a300000a02d16c1200d31470d41d71731663ea1503fe1711a518d85507819300000a0271130213bb11448848607a18d0000181661660002dd2ec04b4404410223de16688c88b8374331164840771132fb16600000a1274450d2030, 0xe89d1cd00000a10e1d105f31f32047f0e940220320141f1ca00000a02d3fd3fe3e83f01fc10a0d23db8740331dd1c400016c0d41bc39c3e83f007d10a44911643d87f1c00001b40db4841161bc0000308840771cd8550210781b0000127, 0x78f25800000e42225600000679124f00000a07375a0970701551e41b20d04840792410001b47580c37551e400000a05f0d30700301c031f1c400000a1471931b003002d16c1200d41c007b1131c40db83611644928946944a46b1ca2881cd1c0, 0x14514727b00000a07375a07024102724f1e40d011707948427500012707024f2567570b42581b42750f324f00001822a27500084884727584578e3d022a78d74f87775545142c28722a00077278b27500025827525800075e79027500075e, 0x75a0970700670270c63bb0d50d412702b44539c0c73ac1ff3c328728846c46a8361940c312212105e85f7587551220004302b10f24492850000d41c42852b11c400000a11607943b2b100000a0d41c444505f4490fb27503027b18c1d1474285, 0xe00687c2ec0000100110d10d50702eb0000970730702410d31942d22dd05d2e300007375a0100110c32d41212874517587552dd0000183d02d400010e0140fe01385f4cb47e38c10a2d20001190fe0130c71900db3000b819400000a073, 0x2f03f605e05d0213f80f02dd2f78383c640511a1a40790b82f90000730c60100111ff2033c32f12f62f700003405d44b2f60001a90774122f100001001101302607312005f0d10c32f01211a42f000001800e2f02f00007793913d303c34a2f0, 0x3030382874673060000183d330300000a0360701227a50374574691192880d40d34452e30000970731221cc3ba10e11947e48005e1220000970731222e339c0d410e1192d248005e3a302b2f91220002eb10e11947e1e90140c60132d82ec, 0x1a945f30c00000a0cc0701270300153fe3fd30c3c21880d21b541f8733e917b10a0f03c547e3201b500007001a1270cc1470d418c2e33e830b30c00000a44639c0fb43d06007a44930b0001a31c40d44452852e30fb03027b18c0d11bc3062e3, 0x3118a172f37271a6983663615ba3170000c60137337320ad0af02631100063462237128f67e6b03651b500000a3fe3fd0cc0701270300151b50fe10e1191f51454258813c207b03c0e930f0ff3cc0ff00003632003830c45f47611630f000079, 0x626033200000623333100000632f32f00037c23332933832f0003592605b532900036a36c70332800067f6b537e3240007ba31831b00035f68b67e6c13f481931800035f68b81981b20d1b500c6f33786eb62200436a63467e36570367f6b5, 0x5a90500931c54d11e21e20000110100730d13e30130330142f03c12763781e35170b94be1fb2c24f61fb0002872883db34300041e3327b50fe0140f210e0c73f60260c601340703630f4061a523239e33633c0007b511f0820b015a49a336000, 0x6930932c71c53664ec4d06c21ef1ee36d6f869a0ac1ee0006f30fe0140110100730d13e30f210e01303341e0c73f62f03c135f68b81900c1ba0c602608881b20d2761eb3313786eb3c83ce3cc3e80031591fb7337b533211f49f0b933c288586, 0x2873db7b511f6f310e3f635f68b81900c1ba0c602608881b20d1e21d91ee0500931c54d11d900008159448d1ee0000100112873c63787333328a16f30c635f68b81900c08881b20d2761eb3311d91001ee3616ab54e2cc1d90000c6011013050, 0x7c335f68b81900c2761eb3310f210e0c73f60266340c63cc5391d90b039e1a530f85544a4571150fa2d00b835328203d67e03d0000130110100730d103341e0c70fe0143e30f23e82763787333321eb3317c35390b92f03c10036eb33c34305b, 0x3c10030130333a80c739e1a585500402610e0f20c630f44a0790b835345735f68b81900c1eb2763c63db17b2ea3c503d0fa25d1d903d0002d03315b31d90000040110100730d10142f03c10130333e30033786eb73333c2873db2ea41e3320fe, 0x15a3313325288550043537b511f35f68b81900c6f34cb63403d28740717b3ce41425d2325343611e21af2fe6a91ef3351d434c5d803d0007c667e5ba8a78b457736671a1ef00000e1e21e20004424402901e20000fe0110100730d13e30142f0, 0x100730d10142f02d210e0fe0c60131e90f03e30033c10333a80c73f639e03d1a530330f28746703d0000fe0140110100730d13e30f22f03c10030133786eb0260af7320b00333a80c739e1a51eb27610e0c630f4572d044a0790b82f432f478, 0xb011147e1e90f03e30142f03c10030333a80c739e1a58550040c63f630f44a0790b83536f300c1ba72f72e1de0886e337f3171857b87b90a681b20d1eb3611e20506a96930932ff3353664d06ce1c57ba3eb1fb2c70002b631e5ec1fb000011, 0x35f1e200410e0140fe0c601001307f4fe2b605d86a2ec1d50dd3f63f84df1de1d50007027030932c70000133786eb35f68b8191b51690b011172f62200436a03d2c73248ac36c6c103d0000fe0110100730d110e0133786eb35f68b8191b5169, 0x1035f68b8191b572f0110046223171857b87b931b36c67f2bc32410e0133786eb1690b011147e1e96e372e37f8bb6b53280a681b20d36a03d05e2c709e1d569468736869308121f0f002103d00001821f21f0003de3dd89613021f21f0002d2, 0x3786eb8a173237f73381b20d00c1eb00462236c3286b532437910369a23c36637513b71b09e00035f68b8193786eb0046223171857b87b931b36c6b503d3118a103d00035f68b8191b53786eb10e0131690b01111e947e03d0263ba05e03d000, 0x39d0f00c92913ab01d08107f20b23c0000188961d500036168c69870310e11947e1e90140fe0c60100110130260732f00882c70d10f03c10a61113bf1ba1e31c74d113700001811111100077213711100011f11e3e20a600035f68b8191b56e3, 0x131b40be0dd3f62f11a91ff4253c62eb31100005e35f2766346220c60100113f48aa67e8266ba6203162ff71a0992ac23c2d22d80e939d2ec29123c00000e2ec2ec0008075fb2ec0000c60133ab40c03803646a2d200005e0c6010013838387, 0xdd3f63f87337321ba1e30b14da23c0003576f33786eb2760c601001383839d0c94203ab0c73313320883a34f90b03170002d82293870f03113c33110000c607305d2dd0700fe0100112872f60773110b848311531100010e0140fe0c6010011, 0x823c60b84fc28728b29146939d0377a61370000140fe0cc0f10a00110d50260c601001344a28b3c61ff20341e4120c70770dd44b47e05d31100035f68b37810e0140fe0c601305e05d23c1eb6f381900c31138d4203ab2d20f00c7088838317, 0x8191b56e381b20d00c6f33786eb62200436a63410e11947e1e90fe0c60100110138a173373237f09e8bd31831b37a3657b972869a6b53247b836e3612c218589f69868c6a62ac13705d09905e0210f00702dd1d523c1110a03113ba2eb203115, 0x2292d02f41a987332f47831b0000c607305d2dd35f68b7b53571be81900c31731700007305e10e0140fe0c60133172d20e92292563c31b40be2f60dd3f62f131700035f68b81981b20d62200436a6348bd31872836536d70331800003d35f68b, 0x67f2bc3287b572e81b20d1eb36a27610e11947e1e90fe0c60130700733171300a807f05d2dd31b2c722211f2db3f63f83bc1de1af4b83470000c610e11947e07305d2dd0701e90fe0100110a03112eb2031153c60b828728b1900be3c34693f6, 0x35f68b8191b56e313772e0130260aa62200436a3781698bb31836c2c76f30c600c0880330fe7b53e311f6eb15a72f67f2bc03d2764ad2220823a80c73f63e81de1ba0b94bd03d00035f1e201068b8191b513772f0110046223781698bb31836c, 0x11947e1e931e3286e36eb72e37f81b20d00c6f336a0140fe0c60133611e26a96932ff3666c236d3470d10f002105e0262f00882c70aa3c103d8ad3bf1de1ba4bd4d029a1c55fd3eb2b63470000110100d110e11947e1e90f001402105e2f03c1, 0x72f0046223781698bb31836c32434768732872e6e300c6f336a10e11947e1e90140fe0c60100110130d10f003d0218ad05e0cc2f00882c70aa3c13bf1de1ba1c74d000c00001035f68b8191b513772f0110046223781698bb31836c67f2bc10e, 0x6226348262768aa62071a0990100112ac35f1e207f01d03d00035f68b62200436a27637810e11947e1e90131eb6eb81981b1b520d6e313716972f72e8bb37f31836c32832434769468736869300c31731b2c708121f00c00035f68b8191b5137, 0xb828728b1900be3c34693f62290371a98737a645c48647886a31703d0000061b53170007d48aa67e6ba2ad34e3163352ff2915eb1b500007062200436a63400c3f467e3657038262768aa62071a0fe0133681115ba1d51370000c600c3f467e, 0x1e910e47e03d0f002105e0262c78260fe6880110100d13e31312768aa35f1e20b282822213619000034e34d85513700000c62200436a35f27663410e11947e1e90fe0c601001101307007305e05d2dd23c03d68c1370a03113ba2eb2031153c6, 0xa07903d00010e11947e1e90fe01001101362263400427635f36a00c6883f48aa67e8266ba6203653162ff71a2ac03d0d10f00213e305e1310260032c71371905eb3350f485522233408182800c00001362200436a63400c3f467e365119, 0x1271cc4270d428a46646844928707906748548788103417507311432800000617517500075e1751750002271753cf17500000a05f23c0000f43067550d175813719000007375a1370000f41370f400000e7531370000f40f40000c100e7510f4, 0x35000001834a34f00077234a34a0000941314a434a0004c94ef2b93622bb34900000a0333470008810150e902b1270f41907550117581370f001a3284301890d417532800002b12723c1c43283c232800000a3283280000c312183c0c740416c, 0x1191e211547e22f0b805d2dd1b40be1fe3e83f686a29e1a93554782f63c320087438238801d38f00000a67e09c09971a3880004ef2e134b37d3820004ef3693703776d637d0000068b837700000624b36900045745919535500000a11f08234f, 0x1224c909409734f1d581735082838f4ef3670730c601410e1191e24cb22f05d3902dd1161940b83e83f63f829e3550373922e134b2e02e935236e66439400038801d39200011910e0c647647807b3900000970730704c94ef1cc3110100c610e, 0x24f00000a12207375a0970704c934f3500941d581782838f3940d40d317102739624f1e40d01170794841e400044502b1271220970703e80f224147d0b40f339600000a10a8740e90c97a54562410000700970d302b07315524117117100000a, 0x2f93944cb3f63fe05d86a2f73902dd3553c61160340b83c320087438267e39882a29439a00081739739800000a4b36d15ba20b8a78ba1e207f01d3942b036671a3970007047022a209222f39400000a0970730702750d30c60141944cb2dd05d, 0x704ef15517101101410e1193944cb42548005d0790e93902dd3550b887438267e38855e82a71a29039f70a39939f00000a4b36d10974ef13913d16582768b8170811d51b939f00000a24f1e47027040970730700d32eb0110100c601410e119, 0x730701e470470239a0a01cc3110110100c610e11911539409247e0b805d2dd1940be1fe3f686a1a93554782f63c320087438267e82a38f2948171e400009724f39a39f0270c63960d439a00000a24f39a02b3fe3fd1271e4702704122097073, 0xd14414400d515d3d246828b15d00008181785107f82800508208038639c38d1160d443a4400d21a60000817847378461763c84051a442277f1a60781143dd0ee87c39a3bc0ee00081707f0778284840821163ae2263f347805d39a000122097, 0x1922883bc89d2874683d34510360f345015d00078477973784639b78c78d0ee83887787b17687875a1a415d3df3d10363d24671920351a63b20d10d54411a600038d08181703c07f44a82805f06108247f3ae0f02263f31a60007791a63b2391, 0x1cb00f39d82802107f0670270c60d539601200f00000e04904900078477973784639b78c78d1760ee83887787b1a40491a62e885f78515d3df3dd0d10ef42c04900078417677973784639b78c78d0ee83887787b1a40491a62e878515d3de3d0, 0x20c5ef12d0000062531a600070a3993495502764ef6d669e3753562ef07466372b34117619200030529715d1760002b631e5f115d0002a22a37060ee00070a35f39930504900001801201200077289801200000a12208209707307024f049081, 0xc605d2dd1fe86a0103491e407f70a3992970be1943f61a90a02f741448005e2f63c32003ab8172310120495502eb3c601987485512235503745c2a74783e801167e0824c94ef55e0ee71a13d25052027a2d61921a635252f0c412d61551f340, 0x213491e40140397ca7cb7cc67e1220824c94ef07f0198175500122317ce8b212d1313677d524571a51f2d620c69e7d17d30120004c94ef1a62e91b71921c85212120e463220c0000065bd19200000a2760730971cc11910e47e0703111150b8, 0x20c6a551821253301200000625a21200010e11947e1e901028f7192bd32780d12d20c0003352ff2915ed12d00000a0730971cc11910e47e48005e0100703111150b80c605d2dd1fe86a0be1943f61a92f63c32003ab8740a02f74142eb3c6355, 0x3554782f63823c387420001200000a67e1223491e40826ba09707307027637c0a01cc3112eb0100c610e11911547e4800b805d05e2dd1940be1fe3f62f786a1a93554148552f60373c345c2008743ab01220b5978ac6aa1d523135e6b56b037e, 0x1e400000604b04b00004b7852e84404410222012033c441f0cf22726e3fa1e43ac03706040d47f1910ef3e404b0000342fc40d3a30371e40003490700730971e400f1cc3110120100c610e11911547e4800b805d05e2dd1940be1fe3f639d1a9, 0x68b1c63932106f26e96e14103390690862306710a917416966b27a3371740000f70ae4ea27a0000a92614f50a900000a03906266b0620006ad06206200000688224f0001271d71953c51e40d50340671e40004023c51a90d54260670ef1d1453, 0x3706d627637c42377f0ef1b40be3fd04b3c51e42893c445546a30c24f17805f4854120e948035234b47738b3130603a303545c17470a3990852362fc6a76a20a91690f70ae4f80a900030133766b2fc00000a4ef3706d635234b0622764c937c, 0x41741920338d00000a0271130301d702d05f34048047e0f005e02134000000a1731501271d702706710a0603bb3ac0782284884863fe3fc1a83400003b520344b41e2281773e422800000a02d0670270301270d50c62141201731501d74ef, 0xa01202d0670270300c61d71731271500d50a90d416c1661203fd3fe3e80f210a8730e947f0ef42311318d8550780a900000a0670270301270d51731501d70c602d2141200a911334018d07848848607a07938d1860e93ac3f522813f3fe0a9, 0x8ac39f0004ef3706d64c968b1c63936f28a839b00021b25f82b39a00037c6f26e96e118d29a3913960001ba08839173382b72f72e2bc1de0ac4bd3910000882c237e72f82b7320b13403910001ba1e34be3400006e137c6e96ed6e537e18d000, 0xa4ef3706d62653494c934f12a07472925300000612a12a0002530a414949812a00000a4ef3706d61a63690a901202d37c08159439a29439b00108c1e608c00034968c2930a92650124c94ef55039f0014e411f08c22212b12a52f08c000550, 0x2d0a907b1ca11a3c62030771d71ff41e3690f94171143cc0d31194763706d61160b83522762a71a634b5df44a0364010c73e88810144cb3031203fe1a539e3fd2653494c91c681755008108c11e3eb34f2971767040ee25334522d61339b000, 0x2c00ac4bd3a90004ef4c93701b76d63a700000a01202d1200c73fe3fd44a03611a4550f24763553823a500000a0813fe3fd88111811959429239a3a400001202d4ef3700a91d70c73fd3fe3961c68173e93f00f008c05b3a200000a4ef012113, 0x39e2661db2882660006e437c6ec6ed6e53803ae0003494ef3700771d73961c655081707b26527637c8a83a76b66b17040743452a21033a96ed6c436469235b2c237e61272c33b5af37f3768510f75e734b3a90008170881ba36118e39172c1de, 0x3611a46a0771d73c61ff30312020341e0c73fd4ef3703fe39639b1dd85f3692563a93ae3a530433a6e41c61a537c5af1de2c00ac8292533583265f226600000a01202d8170810c739e3fd1d74ef3706a24ca11f5942531182320f0266253000, 0x6d61a63692653494c93a96e43ae33a30426672f25b3b06a211f35023207412a4e87210aa2660002bd3273b03b00005f23b01a03b00005f25707191f61618515df3523b000000625b25b00025a25b72f25b00000a01202d1130f90a907b1ca44a, 0x1ca44a11a0363c630346a2031ff12041e0c73fd3fe39639b1dd85f3a226629726600000a37c01202d4ef3700a911307b1ca11a3031203c62030771d71ff41e0c73fe1a539e3fd3961c68173a444a03646a0f939b1dd85f3a22884062563a5081, 0x3337c16972f72e82935a1de0ac61e2532c335873061c2ba2530002762a737c2106e90692d133a1692f50f735c16d66239b00043f2617195b433a0002764c94ef2973996f270a29868b39329800000a0a90771d70121130f902d07b4ef370276, 0x81708125382b71961c2bd6a272c11f3502325af2be07412a72125300000a4ef3700121130f926601116c0d40c73e810a25602d0a90771d71cd39c07d0f244911607b31f11a46a8510d30d21203c13bf3c617b3cc39b1c62762a785f6d62981a5, 0x333c12533a841e20117b1db3c62880383d925300000a4ef3706d60a90771d72660110121130f91cd29802d16c1200d23c10330d33bf0d407b2653492764c937c0c739c3e807d10a0f225631f44911a1163c646a85117b2882a73cc40639b1c6, 0x11902d0d187f0f911616c0f248444912023d1b42891df1df00000623d23d00000a0a901202d07b1130770f91d725302b01c0d042511410e1d105f0330d447f43b18283c3fd0d000000a0a90771d70121130f902d2660111cd0d316c0d21203bf, 0x1202d0a988110a1191d71141df26a4261a41d13e93f72532be3bd1353fe0be0ed2b41df00000a26a1a410a1191d701202d0d416c43d23d59f8732662001dd2be00046c46b19526600000a0f90333c10d441e43d20117b11641425300000a10a, 0x1202d0a98811191d711410a1df02b3e91dd0d13430f90334080f23a803747f4491d10794251dd00000a02b3e902d88110a1191d74261d14253e607913f87313520013e0f90601dd4497a51dd00026a3fe3fc3c10be13f0ed43d2b40d413f000, 0x1b43f52be25343d3821162664492880cf1dd00000a01202d0a98811190f90d439c0f216c0d34ef3706d627637c3430cf1db44945620111607941e3cc11a3691a64632e12e91df2101c681708129259425f21b82b2be0003b30695c81df00000a, 0x16c39c3e812010a3fd3fe3a631f21c03307d44911607943d44a11a3433c63db4631db2032e12e93cc1df2101c681708129239a1b317e00119223217e00000a1d70121140a902d8811191dd25631f85f1a40b43f71bb3e90f90333c10d416c0f2, 0xf90331160d416c3a84844491201b407d3f017e00026a1a413f1df0d33bf25387321c0e91df0000f921c0e98748732cf3bf1df0001d70a901217e0f90d11bb21c42610a1d147e17e00000a4ef3706d61a63690c71d70a901202d27637c0d30d4, 0x87f2be0000110100730d110e11947e1e90f03e30260fe01311a44a47603611645f25300000a1d701202d17e05f1df0f90d11bb26a47c47e1a40e910a13f8748732cf3bf17e0000d40f24273e811683c4841df00000a1d701202d17e1df0d187f, 0x20c16935a3a53a900037c8226e970a2c332d3352ff2915ee3a500000a6562652d10202722101c61768175500812cf39a29468c2a236b3a22a80953a42cf0002101c68171078a86bc3a400000e3da3a20008171b319700264e2ca2cf0000c783c, 0xbb2a67033b400000a3492654c934f0744ef3706d629469b3b06a13b229119700164e26b3b200000a3b172914953248b12f3b200072b7290a43b10004ef37026527637c8291767336e96e137e3b00004ef3706d64c937c68b1c63932106e1410, 0x69b5db3b06a172914921a4a50c23b52ff3b83bb3b000000e3bb3bb0007047022a230d3b93bb0008075f83b90003352ff66e3b800070a04918e3993b529732d3b63b500035a2c35f33b60000c60100117337322c20b14fc3b500001001122222f, 0xe94144501792e12e93eb2cf3d93a98170813b02cf00000a01202d2f90790b80112be0762034141793eb4ef3706d611910e0a90fe1241143c130f4574502e92e13e82762a70144cb2653494c937c11e23134f7040743b239a3b41b319708d090, 0x8111e0a63d900126c1b339a26c0001b319768c5db36b3b200081729426b0013b000000a0780121141dd17e11910e02d0a90fe1242f93c12530790b81d70112be07630f4572762a70330144cb4ef3706d63494c937c87f41e3a887435234b203, 0x1920ac19200001001172f72e2bc1de4bd19200000a4ef3706d61a636911910e45701102d0790b82be3e80761241142f93c10fe26534937c34316e3a94674078175502e10160814142311923b039a1b33b268c00210836b26c53201600000a817, 0x46783608c00000a0781dd1d70121140a94ef3706d602d4c937c17e0110fe0141192f91242534cb3c10330790b82be0763e830f2cf01605b08c81768b1c63936f26e96e11b808618d29a19272f82b7337322150b11e34be01600037e73382b72e, 0x1140a94ef3706d602d2760d10f90333c108c1820b44250e90798733c83ce4843691a610a17b2a743047e30f4574071f93032e117e3602d33952d508c0006d62e937c2106f26e96e118d3911ea3b35c817e00000a02b3fd3ed3e60c7343320408, 0x47938d11a0e931f01600000a02d03c01c1d10ef47744a47c47e2890e910a04641720108c0000a90120781141d71dd01602b08c0114261d10b43e60e917e1bb47e10a87313f0160003e60b402b0f93c10d487343010a17e00000a02b1dd1d7012, 0x5d0604740d00008810f042347e07711406147848607a0d000000a0fe0f902d03c08c42644b1ca11a01c00000a0a901202d0d00160211f511448885503c01c0f908c42644b1ca11a01600000a0a901202d01648885503c0f90fe01c08c42644b, 0x791144850460001271d73fe3fd1953fa1190213c217c13f0d40f63c43bd3d72010354021a91a748645c07813f0003c217c1d73fe3fd19502185c3fa39c3ea06003719147f4520ef13f00000a02102d77f83c01c1a439d3a30d207a1d74230d0, 0x43813f05e04613f00000a0f902d77f0210d08511a439d0d21d742343805d0f044b04613f0d000075e2f603846946718f13f0003fa1191273fd3fe1e420117315010a13f1d719504628a0f64693a31910603e447f0ef0460003c40464011cc870, 0x2d77f0d013401c1a483c0fe0f91d10ef47c42347247e44810a0798744710e90600a213e0a200000a0fe0f902d77f8514851a407913f1d10ef47c42347e10a0d140443d28a2b445f1b423d1341ae13400000a02d77f8511a442644b0d11d7423, 0xa0f90d102a02d77f0760fe1340e90f03ca17813400000a02a3e777f88143245a10a28887340085613400000a02a3e705f32047f4020e920117b41f0d000000a0fe0f902d77f0d013483c01c0761a43fe0a242644b0d104b1e40a200000a, 0x3706d635227637c1d71734232f215005e88147f45a10a38b31305f0600354774000cf1a445c3fe8742fc0621740016a770a8171b33994c20852360ae0f74f806200000a02d77f0a207b48583c0760fe0f90d10d011a44a4721340361202b4134, 0x1201614502d77f0a90620d416c15c1b40be07639c3e806047f47d0e910a87306200002d0f90fe0a207b0621d10ef47206200000a02d77f0a207b48583c0fe1341d74230620212d90f047f05f0604773a31a406200000a77f48583c0764ef34b, 0xf735a69d6622ca2d127280861e1832c36a75c42320a900041e4043ff06200000a01202d0a901614506212702b14e0610b442507907b13f0d41df4451510d205d0ef00301600000a14502d77f0f90ef0d147e44847110a06014406e13f00000a, 0x70282734530d8ac6e933435b32c66a2fe0a900027637c6ba35e3352912106e92d135b66261128314400000a1e303002d0b11a527637c8172520812924cd4b935b2830ca66248d0a60f56ba6552ca13f0006ad0f50f500028827637c82982b2f5, 0x30d8ac6e92fe33435b32c66a13f00000a01202d0d416c1c02561b439c1471931b021c1203f00d203303031f07d44907911a3db2881db0d30be0763c617b3cc1160622768512a744a47d85f01667e3494c937c0a973373213f68b144350165704, 0x2502500067e36715f71a30431534d67214e00000a37c73273301203002d8511201b43f039c01667e3492764c94ef13f36735024571a6ba34d35e3352912106e939b0692d135b2122ef5c66112d62831b114400068b34937c165704702827345, 0x2d0d41b439c1931b021c1203f00d203303031f07d44907911a3db2881db0d30763c617b3cc1160622768512a744a02147d85f0163494c94ef37c7337320b11e314470a8175502523990812924cd4b935b32c2832c414e7046fc30d2a364822f, 0xd41c02561b43f00d20be07621c03031f39c07d44907911a3c617b3cc3db1472761168512a701667e37c0a902582982b2f50f735a69d16d80821003f1832978ba81761e0812922c301d6a70bf11f1b902500000a0a916c0121c02560be1471a5]
private def c_0_6 : List Nat := [0x1ec27229839627d2122ef14e15100000614e14e0002542ea5cc14e0002f50f78a916d21014400000a1b40760be7ca7cb7cc67e8175502520812927ce21b8b28292f50f735a23b16d03f0448ba1c801d71a2ae0a900000a0d301219302d16c120, 0x1470d40163492764c937c1b01c025631f21c1b40be07639c3f00d207d03344911607985111a2a73c63db17b0623cc02543d4630a968b15116215c35e8276ba1653500250002762103960692d12122ef5b415c00027637c14473373221561e297, 0x1df0782b14844494742cd0610b406217e0ef3c845328802500000a1860e113e0ed07d06200000a0121470d402d0d316c12019303002505f1df0f24cb07b1130778813e811a0f00c73c63bf0333c141e17b02500000a01219303002d16c1200d3, 0x2b41212890761a485103c08c44a0d00e10000f90d10303e93ef3fd0e91ae87318917810a0f03c447e28a1d14590e10000300f902d0a213407b0610ef4720a200000a02d77f26a11306200000a01202d0d414702512702b4450300d202118c855, 0x300d106206e0a21131bb42606147e30b47c0e10a200001a0a20f90d106206e0e10ed0e10000d106203002d1134260ed1a485108c0ed0001131bb03002d0d142606147e10a0d20620763fe1891350e90ed00000a0f90d103001a02d0e11200c3, 0x1200be04b0a700000a0a21731501d701a0f902d1130e108c4864880d507a01c2143a10ed0a708c0000060a70a700022688217d0a73fd3fe26e41f17b3cc8711140a70003ac2280ed00002d06742685108c08c0001140780210e100001a0f902d, 0x5f1731500174801d727637c23613481725208129257a4b92620590325d256c3012056ba5c52ca0320003492764c968b35e8276ba1650453013373102a53485ea13400000601701700000a0f90a208c4230ef02d77f01a44b42628b0d53c5214, 0x15c00037c7337322151e303203200027637c2106e90692d133933a13e2f50f75b515100037c7337321692623565d27e58c465935235327d13e0000be27637c3511621a135a7337322150322106e90692d12625d27e58c465933913500000a177, 0x21e15100000a29208167e03f0448a86bc0ae55e71a2af09b01d1350000932a422f0ae00000a0361d703545c05f17315042301748006077f0be27637c13515108523613403282982b2f50f715c69d4f82ca0ae6a765333703200037c2f50f75d2, 0xd700025d2ea3535b309600000a7ca7cb7cc67e02d3492764c94ef0852361348175500812927ce8b21352d10963672a515f71a22f12313a24d08949c0890000ef67e70455e12e24271a2af01d0890964eb49b25c1510d712389a646096000006, 0x45c39c24f77f0be07627637c1770320892103996e90692d133970a33a09669d0d723000d04527a1691fd27803200000a67e3494ef00d8a75ba0ae55e71a2af09b01d00d00000a39970a68b6f23498a881b00d20d3610ae17f00d00039e3a3080, 0x48047706039c3a303545c03240d3ac0892d100d00d00000a06034927637c06933933a0a909613469d6e908023000d04527a1691fd27800d0003494ef21013513481708900000a02d0361d746a1204230ef45505f1731501780174800603a3035, 0x1fd0b16e93563520854f808b2e45e200d0002760692d133909633a37c0172f50f735a16d0320001691fd27801700000a0a70f90a208c4230ef02d77f0761731501d701a2760d52141200be04b1a91e44123c54850363c446a45524f17801705f, 0x43343611304b0000061cf03200000a0a21731501d701a0f902d27637c08c77f4230760ef0a700d06707b4852f20d044a0362b43c446a45512020124f1784120e948047706039c3a303545c0890692d133933a09603240d15c73373213e169, 0xbe32e2ab0a90ed0000067d40a90001b61ba2106f202504b0002e91a61d90250000160120250f901a0a200d01c0c32141210d506e00d00000a0c71d70f902d1201b40320db04b0893fc1130e148401c07a0ed01c00000e43308900000e04b04b, 0x4b5e25b90ed4d906920a23722d2ef8c507c21013a6bc6e45a25af3270585e94e837b35d1336981330002ab6f10a913a0000100113931b768b7047020ee70a1c339957c2970ed0000be04b0ed1801345b304b00000612e13400075e16012e000, 0x27626171913325d3535e206920a21013a0441b622d4d907c01e05805800013e2e918b6d65a02ef0526294e50580580005b96282ef8c50525a24e505813e00000a26137c73210e1191943f67331e33a839e17917b3492764c94ef1fd3521a62e9, 0x3e82764ef37c7337322150b11e30581691332123562ef25d3535b95e22e918b06920a1ec21013a03f0441b68ba22d4d95a007c0524e21f216a57e0520001691fd2123562ef3521a62e95b913300000a37c73210e1191943f67331e33a839e0c6, 0x35625a5b415100072b72a00437c4ef6d61fd37082b05869d13e0004b36d12b88082100441832978175971b38a82946bc4b736f07c6bd4bc1b605800000a3a819439e10e0c61198810e90b411a07b3f603801001128740717b0794140b803c457, 0x3561a06d672f72e3962e904b2c00ac10c2978a90ed4bd81759707c7df17400000a82b82969d35a2762a767e3494ef12f1a66d672a72b2571f40a572213e3750693a571a15c8a955e16055015f16a00018027001e4bc16000000615115c0002ef, 0x2d0c61198810230142f01f51243c10110103061943f63e81f90e90b414527611a0790b803c2a70210fe0164ef5e206922e80803f5da1838ba06481759711e2941b901d0c206400000a82b0790b810e1191943f60fe0c60100113492764c94ef, 0x30610e1191943f63e81f914527611a0790b803c2a703828740707b17b41417905b05282b82969d3a839e8810e90b44573494c94ef37c17406417021225b6d672e3962c00ac2e904b2978a94bd0ed81759725207c29439a06400000a00d10e012, 0x3e81f90e90b41452760b803c2a74570210fe4cb01639e3a805282982b35a69d16a06419f3526d672a72b0712b813e0693a515c2978a91804bc81759725207e29423b06400000a01202d01600d0230fe0144cb1f50211240332f03c10110100c6, 0x17400000a00d0fe01001101667e01202d3494c94ef81759755008111e29434f16a55e08d71a1b913d08d00022f2220bb16a00000a00d01202d0110100c61243061940230142f01f510e1193f603803328740711a07b3c117b07941417905b881, 0xee09522f17400024409313149b18f00017e18218d00027635e3352912ff6da1fb18200037c69d1fd21635a2103a517e00037c35135235369d1fd17c8a92103a517d00000a81759725208129423b17c00000d0fe0163494c96ba80d683350826, 0x100c61450fe0144cb1198811f50232f01243c110e3061943f611a03c0790b83e81f90e90b403803328740707b17b41417905b17d4573492764c94ef68b18335e3352918086f23960693562ef18d2e93936500868a81258a720b18f019704702, 0x1f510e1193f603803328740711a07b3c117b07941417905b8813e81f90e90b40b803c1450fe0167ca7cb7cc67e3492764c906408d68b17420c1913506ba35e6d26b07d07ce0640001657028277ce6d27d019100000a06417401202d01600d011, 0x4ef37c06439011119281725204908123129421b0f735a67b32d05c4e905c0002902fe1743bb71a36719200067e3152ac2902fe2ec17400020b08d11e11100000a4b36d167e69868c11108d00000a00d01202d0110100c61243061940230142f0, 0x8290f735a2f517c16d03f0448ba8a81c801d6bc71a29e13922f70409506400000a00d10e01202d0c61198810230142f01f51243c10110103061943f63e81f90e90b414527611a0790b803c2a707b03803328740717b4140210fe4cb0163494c9, 0x5216d1360821406ba82118335e6068083962372d12ef35633a09617d1fd6592e905200000a67e21b1b38a75ba8ba01d29e2ac2ad22f26d09570416d00035a14414400000a7ca7cb7cc67e3492764c94ef37c8175975502520812947ce21b8b2, 0x40707907b03c0e917b0b84142a70b417905b05c3d90641447337322150b11e305217f68c2a60951c74c005200000a27610e1190c603845711a03c0790b82a70111943e83f68810e90b406414407b01028740717b4143494c94ef37c290192390, 0x2f01243c110e11902d0110100c63061943f60523c617b0fe4cb0163494c94ef39047619207b11130f3c505c00000a00d10e11901202d0110100c61243061943f63e81f50230142f03c10330218810fe4cb14501634927637c03828711a1f9457, 0x17b41e3db0fe4cb14501667e3494c94ef37c73306445735530f1921a513f20b17f39e08127734f0b213f00006443f26171917d1fd3521a62e95b906400025d2ea3535b917d0001691332123562ef25d2ea3535b906400000a01200d1f5023014, 0x5b535535b1923bb6aa3501a700001202d00d0c61198810e92561f51240523db0110103061452762a713f0f735a8a92f52100692d15b513f00000a01202d00d0c61198810e905c10e0b42560231f51240330142f03c10110103061943f60523c6, 0x11d3e33e111f00b00000a01200d1f51240523db02d0110100c63062768a92102d10690fe1198810e905c11613f43a82b82969d2910144cb2ff10e0b40232f03c11943f639637c6e92f50f71458551a539e2560333c617b41e0163494c94ef15c, 0x5286ed0410d829a00b81b1a220d11c34f0811990005ba8ba71a2b01d24bb11c00068b37c6b96c981981b7e200b6e96d66da3707c667e7ca1657cb3677cc6c26c681e71a68a81d37270336d72a82973373237969b10311c69a69f37f72d373696, 0x50823353a88550c71a50d70d700000a8a921001202d00d0c61198810e92561a71990fe0144cb37c6e932d1f51240523db0110103062762d106910e0b40232f03c11943f63966f22f50f714513f8551a539e68b0210163494c91a110f35b5a4, 0x19900000a00d0fe01202d0c61198810e905c11613f43a85510e0b40144cb14502301001101634937c82982b8a969d6e92ff29132d2c31995ee3340d717f2770d70000130110100730d110e11947e1e90f00330033e30142f03c10260fe081828, 0x2d0110100c61243061941f50142f03c11450fe13f8551a539e1198810e905c11643a10e0b43f63e80163494c94ef37c00b29016d00b00000a00d0fe01667e0123494c920b6988a855e00b34f00b00068b00d0fe3492764c935e8276ba165350, 0x2150230101243061941f50142f03c11450fe13f8551a539e05c11643a3432560333f60523c617b41e3db0214cb0163492764c94ef2106f23960692d135621200b13608203920b6ba29033419201b5ee3552ef5cf62432200b0000d701200d023, 0x1202d0110100c61243061943f61f50230142f03c10fe25330f30c45703705c00000d01202d0110100c61243061941f50230142f03c11450fe37c13f8551a539e0d77331996e900b35b00b00000a37c00d10e01202d0c61198810e90b40110d7, 0x40b0b800300000a00d01001101202d0160fe1f50230142f01243c110e1190c63061943f60523c617b00b3cc1112904cb67e4c94ef44b05c2fe39e1af0d757736771a0d70004b36d167e7047022a21c330d8ac8b11af0d700000a05200d10e119, 0x2762102d137c6e96f20333c617b41e8810fe4cb0164ef6ed7331ba29a0883612f532d5ba11c62a8ba13d2501a22080d849c0d800035c35b73313600010e11947e1e90730f00110100d13ce0033e30142f03c10260fe0c601385585103c1a5116, 0x3f60523c617b00b3cc11129000314567e3492764c94ef07b33442547644a1160360b84012a71360d82c211c36771a2ac34d60e00b0007047023452a260b11c00000a01202d00d0110c60101f50230142f01243c110e1193061943f63960523db, 0x55e2a271a22f13d09c2503750904a058714905c00067e3671b771a1c80d700000d01202d0110100c61243061941f50230142f03c11450d71a500b39e19900b00000a37c6e900d01001101202d0160fe1f50230142f01243c110e1190c6306194, 0x33f3615ef5550b70b700000a00b0167ca7cb7cc67e3495507ce8b201202d81708100d1f50230142f01243c110e1190110100c63061943f62525970330523c617b41e0fe4c94ef37c05c07b42547644a29411603639a21b40182917c1a60d7704, 0x2f00100111241f53c110e11902d0c63061943f60523c617b0330fe14505c39e1a530f4073433eb3db27600b70a3992d38173c511e45725330c85533b44b0814cb88104901625234955059767e4ef70455e2a230d71a13d2e68c61b9048627640, 0x1600d0110100c60fe01410e1191f51240231452f04cb8810333c13061943f60523c63db17b00b70a81759755025204939908105c39e1a525330f30c4573c540711e3432d33eb0b71313672de8c122215f04336163c00b00000a00d012023014, 0x8740520b72662d13890b700037c0e92d005c3894783c805d0f00730b70002f405c05c00000632905c0003310698730520007193256750160000e917818941f0f017b0731713bc1773c32f12f601200000a30f00d00000a4ef4c927634901202d, 0x8810150e902b1b48740763e80be3530d824f18941f0f00731713bc2f61770cf4060cf00000a0cf0cf00088101531c0e902b1270110fe1901940be0b721028417686a0730f00d11453c23473c83ce00d2ea33017b4070d800037c3600e91940be, 0x925021a70001a68af6880a923820e67e03f8ba1991f029e4ee3a20901a200000e19019900077250319000016332167535671916913f00000a03711c0008810150e902b1b40be0768740cf07b42510e0d824f40241f17b0cf00000a3200d8000, 0x8196ba8aa1b700000a1ae1ae0001a41b40762108080be8bb0733c305e86a3a31a25c21eb17a62130533b0821a72ee8c23b67337321e35712c21ae0008082105c26218170736bb1a710521f0931a700000e1a71a70007721a71a700068c5502a2, 0x34b24b2e15b21c80006d26c131203b67171719d06d4de06d00002b86a05e12782917626567e03b80d71735e3886994de31219d6711bb0000738297320be1b40767331e33e888135321013a2960841b61765a41ae1b720f1b800068b808210183, 0xb11e30110e98741271b81bb06d1d13701dd67e7ca7d06b07cb7ce7cc06d00005e37038867e03b3124de67119d1dd0007171cf03b67e1d10004ef2d033833115c0251ca5362f41cf0000061c81ca0001c84ef6d63701c80002332d0329151536, 0x1bb00000a21013a0442970842381a215c7d21a200000a2d001f27103f0448ba8af1261990ba0c21b800002b0158813281b40be3e807601210e42503d07305e3a305d35511c40107b2f645c35331c3600168290cf16939035667513f86a732733, 0x2123565221530c861b1e400000a3820a91160374010d42e136934b3772e02321b82c95200c213d6171dd00000a0a90371162e136934b65813d09c4971b800000a1160374011b81a233115c05c1bb5451691fd32571931c3536751a2000352025, 0x24613c0000df13c71b71d2ad34e5f00df0001ec1f21ec0002e136934b5b21f200015c05c5361a62e93525b31ec00000a1160374011dd7f12323820a92d02c901f1a71e41ea8b94d45361ec1ea00020e3636fa1ec0003325b01ea0000d41162ef, 0x35665d0ab15349904800000609b0df0003577b52606c611f0820b015a49a09b00000a0810df1f209b04871b71d06b2ad5f004800049713c1672131f248a1b31972932051f633e5d71f20005f06272792050000062391f2000006167167000006, 0xe987412707305d05e86a2f639035544b3a33c311c45c06d3bc00b1a23700481cf21006d00000a0d400c2972a71c68170811d53821ea1ec04833104800000a1c68171d50810a911603740107013a17a0842321a71b80486c20df12a5362ef212, 0x3e807601206d00c06d00002b0158813281b40be3e807601210e42507b0fe0110e912736006d0f00d10233c83c23ce34738900d17b4072d12d321006d00088135301531c3600168293280cf16902b1b40be3e807601210e42507b03d0140fe011, 0x3708a171734c2e23146270f800002b12706d0670c603007309727586a0cf2e33fa3fe0e93863bc05e3ad0f817807d17728840606d00000a0f80f80000b402b1cc3e83fa0d43c215685f31f05f0f002747d0700f30cf00002b0158813281b40be, 0x1ec1a200011910e47e42503d0b832802b0151e90e98740fe0ff89207b00c3603fd3fe1270f01240231453c23c83ce3472a700b00d17b06d45740716e3eb0f82d10522d53958a12122ef1fd2e91a65cc1560002a73602101b72d38172d52d7395, 0xb81b40140605b31ea1d91f26283195a41001a162a1ea0000062061f20005b30b81b40130140602102076283191b82385a41001a162a1ea0002108080140fe0135c217a65a62108223204f0e38174981d51b80002a707300b1a20482102d0052, 0x3b65f311e2317300ce5231e32c867a2060000061722050000b81191e910e47e00c3602051f205215c05c5451fd1f200037c1191f26d62ef35615c6291343215a41a110062a20500000a0374011a62e93525b31ea1341f20001a62e98bb013037, 0x26d2c709270421300000c0b82a71191e90e90111ff41f10e47e07305e0213553903600fe1f22d11802d02d237c3821112061fd20735220a00037c7327331331e30165a431920700037c1802a744b36082b35a16369d5a43a52051008a9297817, 0x6d1a23bc20a21013a2970841b621c2132652268bb3521ae31913f06d00001172b23a0a12b521e2260000c60100110841b62964bc21e0000448af6882132130004ef4c938221321c00000a4b36d167e21013a03f2970848ba19929e2ac2ad3a2, 0x1ae0d41c42851710000d43a60fb1ae00002b0150e93e912717115617100000627315600002b3fd3fe0ff0151270110fe01410e11900c1e947e4254303600e903d07b8928740b832815607305d86a2f605e39035544b3c33a31ff11c41f45c2a7, 0x2e30d12db30622800011902b12706702703007309707027586a2e31863862410b447d0f31ae00000a0dd18600001502b3fe3fd06d17110a24f1868813e841f01217b47e06123c0d840203d07b47406d00001502b1278740e93e91710d201a3c2, 0x38c2db3c718c0f411c12144983c03d42543b05f01a00000a05f05f0001cc05f0c312183c0c740416c1270d428a46646844928707906748548706103447f07317511405f00000a06018c00001a2280d415818c26a43d83c15800001a1270300a0, 0x11228748577c1140342171140000262271da8814560600c300083446a83688c88b40e46b42203822785987e45b45628b0600f24423aa3c420106100001501a8810e91270c72750f03cf15801119412430605f0001191ae01510a17127501a158, 0x87d4663d103402602203887c2873d24420d38760c340a11242042107b11422c4260220001143e617b1793fc11400020120344211400040a3c840511483474c17184511211200040f43520117100040a3c840546a42040e20183644143546683c, 0x4010d438607a88d84a1381aa3c21501540700d315505f00000a85f03400001506d27505f03401500003410e11947e0340000c702b12715838c2db3c711c0f40224661212883e94453ed0e917529d03400000600e02202200046a737846834061, 0xc60300730972752e338605f01a86a3fa0cf15607d05e17840a3ad2881ff3c30150001270a00150302750670c60972e33bc38602b3c23fe07002703418887417810a41f47e3331ff0f305f06145928705f00000a1db0610000c73e820228a3c4, 0x153e801205f0d30970f90a702b0d50620ef1172b40670763e70d035528a01200001507002b16c21405f00000a12002b0000153e83fe3fd3fa0e90121890670270f00d50700120000100c610e1192eb3f630619401a0001270a002b015067, 0x33a7278a11fd0f72f55b50cf0000e90691343780040453537327331e35a53193216753567191690c30003787b535732a3590453013376eb5ee2c504500000a03607d00000a12906d0000152d805f4214200d32030970f90620ef0763e787302b, 0xcf0f42d118037863400411204525d67e73273324e09a1e30b115b5df5a51144fa4a110609a00000622311400063400434c1d42e225d3532ea5b711200033a0960f338e8a11e13561fd67538b0f400035a0f72f55b50f30003533523510042d1, 0x2922b467032a3595ee0cd2c57316b655c1004920ad8c218e2ee1050ae0cd00000a0ae0ae00000a08112700021000b03f0442ab1068af2990841231990ba0c212100000a8ba10600001500b18c0d30f90d50670970a21d70620e910a3023380c3, 0xcb1386fd1546ff0cb0000150d50671321c709548e15400026521020e13823a13800036220e8af72b6f11460a11230844901380000158171272920d30f90d50670970a21d76bb5500ae24a10568c1290000152100970f90a21d71211c6817127, 0xd50670970a21d75500cd24a1380000151272920ae7040cd0000152100d30970f90a21d70d50671211c681729200b1170ef0d044a07d2b40e906d45a47747f8670620fc33d17a6f130133719b0cd7e882935a0f72f55281292ee8c21570ea5ee, 0x8a13688be15771537e3797261570007c66fb7113621570002b92bb3703626fa15600000615515500068d23e1550000150d30970f90d50626887081293440bd2da5b11540000152650d506710720e2a872a2550a114a49d14a0000158170d30f9, 0x150d30970f90d50622103f923609633a1c62650670a21d71387e72ee10714a7ea8c21542f813209549b1550bd1561577c50a114649d1320000d51460110970d314600015671b2c12c62cb7dd2b92bb2652dc3498aa7e77ea2f87086fa705, 0x970f90a21d70d50671213f923600b1170ef0d044a07d2b40e906d45a4778670620cb1320d91236f18af46434b31338b3526711320000150d30970f90d50622103f92360961c62650a21d71323a41292c114a2c67051547072cb36b7dd0b6132, 0x33713814614a72b72915412300038b3522b75ec1540008293532ea36a6236892ca14a0000150d50672550a114649d1460000e204e21949d1380002101c61073a413812300021000b0d90fc1236f18af46434b31338b3526710fc0000152100d3, 0x170006708a18bb38e71010237110200033730137034b3135eb2af6c21545452fc38435332a1fd1290000150d30f91170970ef0d50670d044a07d2b40e906d45a47747f8670a21d70622101212651c63f98170852362921320fc12317a129301, 0x4600001501210a02b8740e93fd3fe0d30970f90a208c0a70d50620ef1d71178670670d047f06d44a47718c45a07d38639c3a32b400b03540045c09a2101211231c62653f90fc40d8170852361284d821d2921381292c90cb33a0960f3102017, 0x3563707f130133766d1170007b53578a112910225d3532ea0d072e72f8b634c1d42e25b70f60002610d00d000043f71917d0d000001509a0448168af1350cb00009a0cb09a0008078150cb00009a09a00080781409a00000a0f606d00000a046, 0x10a12825d3532ea0d01691e135637011762f7172ef2df1d45d512800010a1fd3521171698b934b3132fc12817a40d33d1291280001fd35238b2651171692617198b95e234b3131232552fc3072a889f12900034b31367112300035238b1e1, 0x1e135631967504500021008535f3f92ab0cb35d20b0850000152100e90ef45a00b47f1b70858172920cb2650fc1380f611708500012882935a0f72f51291233701177101170005453524d434b3132fc17a30733d12312300034c1d42e25b8129, 0xe93fd3fe0ef47f18c23c18638639c3a32140a208c0a700b0461d70891a945a06d03548547740045c0450852102363f92ab1212353ac0350003023380c30850000e90ef45a00b47f0853023380cf0f42d11803780040457327330d01e31695a5, 0x6888aa8a82dc0015500456bc29470416a09504500000a34f04500000a30c0350001191e90e900300c0fe0102880f83eb02b00000a11607947601700001501210a02b3fe3fd0170700350f91fc1863c61c017b3cb01200001707001210a02b874, 0x933cc2221300a70000158171277327332151e30b157132c1144e908900001500c00b1b78171271190fe10e0170b80100116700463597316b661d2c28c268518e2ee10529406d08500000a09316a21f06d00000a33233604600001581712700b, 0x1632d52f569d0a75f32ca3eb5940c329418e2c20ca54e08900000a21b39a82982b21223b12a7221530ab4990c300041e0130140fe4cb70a3990c60f288135f30581708101082982b3b62f569d6a718e8c22ca2328aa11f3612ee5c46bc6bb0f7, 0x72e0cb0f46d302000000a7bc0f400000a12a0cb0000157327332151331e30b14be38902002000001501101a2eb3c617b1191e90e92f71f53cc0fe00c1ab00b1b781711e12714502300310e0170b82a73c80101ff3600c63062f908982982b35a, 0x5a90f400000a8c608900000a0560560000150fe01101a2eb3c62f71f51ab00c1451191e90e902300310e0170b82a717b3cc00b1b781711e17a2320856f10441273c80210101ff3600c63062f90893551dd8b90201632d50a72c93eb1e4594545, 0xc63db8383fe3fd1e31b357156c1b603914f3f321b1f70260a70000151190fe10e1ab01740707d40100c00b1b70b82a71e90e93c80112eb0c60103061632d50a708900001581711e1275940560c30892946c618e0f413673267916305600000a, 0x3cc3c800b10e0170b802b40700d1a539e07d40103500c1b781711e1270032a787436017a6f12321ba0850563eb0897327330b10a71144e949a0ea0560000150112157332eb5f30a735b18e0a70008170112942150fe0140130dd73273370a399, 0x1a2f93fe2eb3c62f71f51ab00c00b1b717b1191e90e93cc81711e0231451ff3063c810e0170b802b40700d1a539e0456f129607d4018743e802005602000001501201101a2f93fe2eb3c62f70231451190fe1f51ab0c60101ff17b3061e90e9, 0x3312d13892d53958a12121fd1a602b44c3563525e20030002ef2e95cc02b0000150121190fe10e01101a2f93fe2eb3c62f71f51ab0170b800b1e90e93c817b3cc1450230101ff0c630602b40707d0350204760200000150120110102100c60fe, 0x2a705d07b47886a3c30e987436030601a20a82931c3530b70161d17327332151693701e30b13981111271b32944b90200000150122f91191e90e98743fe00c3600112eb0c601030601a10e0fe3c62f71f50231451ab3c800300b0170b82a7020, 0x2132978170841b62650a91270562ee8c20890b78bb2263531760030000157327332151e30b14be0b70001633b608900000a1a705600001501200c10e00311a03d0b80fe2f93fe2eb1fc0700c68920100112871190384571e907305e3a311c45c, 0x62a1b311e2940ec32d4b754d0190200000c100e8780120000150120110100c60fe01410e11900c01a1e92eb2f93063e83600e93fe8740030382871fc11a4573c307307003d07b89205d86a05e0b84783a311c45c2a71a23bc02021021c1b713a, 0x5b508900072a72b2b82470c987300482b35a54569d2ef35625a0567d43707102e234c1b12106f116432e0844bc05600035a6702b80d52472883c31773c60c98730582d13395b42330208226e970a2c332d3352ff2915ee05600035e305817597, 0x88c3bc02600773784622b8590314420d52fb05d48105e3ba2477e518b87e2882ea0c93d63c30048732e903717772a72b3c62b802c2ed44a1151a945c4864780561fd37c3592600893570440c10560002106f116432e0844bc0c10002d1339233, 0x2473390f837c4ef6d61fd37082b35a69d3a58a92970208175971801b32944bc4b70840826ed69e6a73790f80002332d03291fd5452ef35625a5b40f800072a72b2b800424713e0f80440588aa6ba0580002477d40c10f80003cd3c91770f6000, 0x35e11b69e4980821140004b36d167e8296ba80d6890822322ad34e31636582655070368b0fc27e0c52b672836d1f47c14988aa11e6da6df20b35d0fc0006155f429731e7286da36d8aa6d80fc0000580f805800072a72b2b800407a03728745c, 0x844bc1140007ca7cb7cc4b36d167e2472332d03291517d216972568a2bd0a81dc4c311700033935382907a03740188c0c52b61f411468a1812332d032915169c1690822327192bd32749812d11e8171140007d235625a5e223312e22d6da513, 0x2975f111700033982907a03740117905d88c0dd4812471147282b631e11737c6dd6df7327332151ba29a1e35a04bc0da03e5135165815841411140007ca7cb7cc4b36d167e33982907a03728745c4011141176d66df18116015112e2376f2297, 0x82900787e02673784622b8590314420d52fb05d88c0dd48105e3ba07a03728745c4012e97e518b4b367e7ca6d17cb7cc0fc11427e1172332d03291517327337d216937b68a7197283272bd31e5f511400082937c73273337b72831e3796e9305, 0x4903da0fa0086887d409482600800082900787e02673784622b8590314420d52fb05d88c0dd48105e3ba07a2472660374604013ab46a2e97e511426f2332d05d31173381140003291517327d22646eb1170002e97e53391141c8114000339353, 0x6887d47d208723867e82625a1512ad2450944eb27119009800800082926f21087e07a03740119a0660081e82710fa5d30080002602512597324f22646eb8af7d47d267e0984ee4d21680fa00082926f06662236a63487e73784622b4bc0c52a1, 0x833b30529715d72806681769e20f11e0824ef6d61813708a85970091b31b60844bc48b0c500800000787e02605e3ba07a03773784603144228745c33b3534012e922b85968b1838190fc7d406600082987e07a03740162263426f0081eb8af, 0x2bd5f20fa00072b82937c6df7327332151b60841e35a04be57104d05800002600773784622b8590314420d52fb05d87e88c0dd48105e0f10563ba24726603746a2873c32293ab19544a2e93bc0f63e87e518b07a45c460058829353114808210, 0x7195af68a8bf3732bd80d12d11700063426f1b51eb2332d05d311711400072b35305d48170a0fa39917662263336a5500fa00081770a72b82905d48188c24769e2636997e47b97b81854b36d155063330529705820f2332d0151329169719327, 0xdd4810fa11411737c6df7327332151e30586da6e96f231e0ad1ba29a5a04be0da03e51658415903e00005d4813052970580580001177d28aa2381516ba2d035e21011700068b72b8298192101c82332d04b367e7ca1513296d17cb1697257cc, 0xd52fb05d87e88c0dd48105e3ba2477e518b0f13bc0560f62662e903746a19528744a3c31a92293ab11548647840a45c00802c72b03e0fa33821033b6346221eb36a1b555063300800072b82926f0583392100fa00072b82917924726605d88c, 0x33b2100c90002472873c32298730040f833b2100fa0001162e924719528702c44a3c345c72b1a922982985587305626f33933b2100c900033821033b6226341eb36a1b55506330560003c646a17b0c93ab03e00002600773784622b859031442, 0x2e97e518b2fb2103990f81c870a8292ea3531140fc3352ff2911fb7286da1172332d032973273337b0fa00024700773784603144222b8590d502605e87e3ba03703e2873c322987319544a1a985511545c2e97e518b2fb0c90fa82905626f339, 0x1c882935312126f0fc17635e81769e59711e0821b329448b4b70c50f80001c87ca7cb7cc4b36d167e2332d01513297d216968a7192bd3733276343052975f212100002605e00773784603144222b8590d524787e3ba03703e2873c32293ab873, 0x6620f0660003538292e902605e3ba24718b00773784603144287e22b8594ef6d626f37017606681769e59711e0821b329448b4b70c50fc0000fa02605e00773784603144222b8590d524787e3ba03703e2873c32293ab8732e97e518b2fb0f8, 0x8aa6a72c332d5f309b0006f10844bc18466062a62965d3230b00000374017b53578a135909b2600447275b03712c971066013d25009c15a0b04a109b00080802605e3ab2478732e97e58292ea0fc06662211436a6395500660003538082e9176]
private def c_0_7 : List Nat := [0x19544a1a94780c92873c32293ab87385511545c4012e97e518b0fa0f806600472b29727e21681709b37c4ef6d61fd37082b35a04469d8a802000901e1844bc00900000429705d88c0dd4813050374013e824781723109b1fd35a5452ef3560b0, 0x2b505d07734e3162ad6745f006b29769427406b0000100114c106b0475f029728d39957670a1af06b0000100112ac2b50a10994c106600000600902000000773784622b0f10268590314420d52fb05d87e88c0dd48100824735505e3ba03703e, 0x6600035363471c2a73601761393852102d00b000034e3162ad5f409b0000cc0fe3111150b80100260c60774860781a439d3870d20140f10133ba06047e2f62d40be1d60660a14800042a736006b71e71c4dc09c06b0001d60c60660a1010011, 0x71c2a73602e136937034b09c3774dc6d63852d006b0000140cc0fe3111150b80100f10130260c60774860783ba06047e1a439d3870d23a02f62d40a10200be1d60112b505d35548006606b82931c35309b6347160b02a71763790746b58062ee, 0x60fa0fa0001721a11005b80fa0000c60112790284c10f800067e0100112b544b0130140604780c606b31434c0b00042a73606741606272e110271571137906b00034c3141b431c35362d2e14ef5a72d03383311a65b30b00001a463471e, 0x1d60112b505d3553c32001ff42144b47848006667e0a90c106b0f80b00660000b06342a73600fc34b4ef2d033138515c1024d40b000037d2d03316275b20fa0fc0000062110fa00031434c0b00042a73606271802d059a4ef31936959b0fa0b0, 0x12302900000612312300068d2181230000be06b4b367e6d11ce19d16807471a1392d03383315b20fc00016719c37d2d03383315b206b0000140cc0fe3111150b80100f10130260c60774860783ba06047e1a439d3870d23a02f62d40a10200be, 0x781a439d3870d20140f10133ba06047e2f62d40be1d60112b505d3a03553c32001ff42141444b4784800fc18718a4b367e7ca71a6d11687cb0747cc6201398aa0822322d033833168a15c1c902972f2bc0a84c30290007e13252bd0295754e2, 0xf10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c32000111ff4214782b51d60a10660290750a88af6880a903f8130741d236771a0290000c60100440c10a80000660260c60a10cc0fe3111150b8010077486, 0x3c32000111ff4214144788af6880a94b367e6d106607436771a2ac1ce0994c10c10000c601001155e7047026906c40922a221e39970a07f1e222f0740004b36d167e2004212b61f372b8a535255e71a70f25034e5e50660000c60260140fe0cc, 0x72b2a73521d94ef4c90660740004b36d167e0130740fc69071a6c462021e08239970a1e21af4b70740000c60100112ac1ce0994c10fc0000c60260140fe0cc0f10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be355, 0x5bc02818770f59a3140280000fa16759a0fa0001d94ef2e106b0b00000b006b06b0000c10140cc0fe3111150b80100f10130260c60774860783ba06047e1a439d3870d23a02f62d402005d0be3553c32000111ff4214144780440742b61f3004, 0x1ff42141444b4784800200c10740280a806b1870f82e16c44ef70e1603383311a63525b30200005c20102000111ff4210be0130140600fe0c62b61f300472b7292a73603520b08082102a817a32e6214c90822328171d54980e36282c90fa4e2, 0x2e901005636062263427635f36a02531766607400044b01001138515d6762700560002a70282760280000060560280000290c60260140fe0cc0f10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c3200011, 0x48063427635f09b31767e1eb06b09b0000c60260140fe0cc0f10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c32000111ff4214784801cf2e136934b06b3777e50a80b01ca06b0000060c90b00000060080a8, 0x1ff4214144784800a002006f04e3b12b602807409b36017615d67605639929a7e570a6f20b00200000061170b00000c60260140fe0cc0f10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c32000111ff421478, 0xb81a43a001039d3870d22f62d40be3553c32000111ff42147848004e3b102805636062263427635f36a1d931766604e0000290c60260140fe0cc0f10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c3200011, 0x72b8bb1633215af67572671909b00001401001359718e0a92b25715844be05a07400021080818335d6a106f00031c05605600018b19f12f63400427635f0281d93171eb0280000c60260140fe0cc0f10133111150774860783ba06047e05d, 0x1a439d3870d22f62d40be18405672b8bb7293a03c31ff4142003ab1793554214780a01d906f8171d52310743612c85211486d409b5712152b20ce7300b01fa06f00082b82969d3788081838176a718e8c211e2318aa2ee1056bb13024452d0b0, 0x48005d2a736005672b3a00103870d22f62d40be3553c32000111ff42141444b4786766282705f106f4ef4c90662e136934b3770660000cc0fe3111150b80c60260774862a70140f10130783ba06048047e36005d67644b0116282705f101e010, 0x2a70140f10130783ba06047e05d1a43a001039d3870d22f62d40be3553c32000111ff4214800a04984e70d635e56c21021502535a3a50740001d523149853252101906f0000cc0fe3111150b80c60260774860781a439d0140f10133ba06047e, 0x663190e306f8170746a18283352325db0200008bb0100260cc0fe3111150c60774860780b81a439d3870d20140f10133ba06047e2f63c32000111ff4214142d40be1b407f1e21af0742042325960740008bb0cc0fe3111150b80c6026077486, 0x2843592f42320203bc0465b06602c90290000c60260140fe0cc0f10133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c32003ab0111ff42141444b4784800a00d50290201d312f19f18b04e0282a736005672b729, 0x6a72241fa8aa58405600001173321505a05a00005e1a439d0140c60100134be0ad05a5848aa6ba6a735e31763405a0002050567337321e306600032d0ec0b005600000a08204e00001511c0cc02d0970d33111150b81193e87b535737c31b332, 0x133111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3551b43e83c32003ab0111ff4214140a05a41d92715712150ce2c37300b01fa05a0001b40fe0140130dd0f13f617948047e05e1a43872100be06605a32d8a9056730, 0x3e82710be0c60100260a00cc3110f111547e4803f605e05d1a93ba47844b4862f603701f1a445c40139d3871042003ab13a18405606630563435f1eb31701f0000cc0a00fe01001105a2051a15f32150ce2c30b00660000c60260140fe0cc0f1, 0x1b781711e11c3111150b804417a04e1dd01f09b5362122ef35665d0ab15349901f00000a0ab0ab00011c2e93520cb65a09b00001517a0440cc02d0970d300c00b1b781711e3111150b82c91e45361a62e935201f01f0002100fe0140131b40dd, 0x1191e90e91373111150b801210e3f61793eb8733e800b01f3312d01f215c82931c35316901601600001500b0cc02d0970d33111150b800c0c60100262101b713a29781708423101f8af1260a93881990ba0c201f0000150cc02d0970d300c00b, 0x781a439d0140f10133ba06047e4803870d22f62d405d4783c32000111ff4213a00be35502818b12f1d30203ab41444b0a00d531c31972b7293b18bb0e306f8170748288ab06f0001191e90e910e3f68730b81f238509b0000150cc02d0970d3, 0x2d405d4783c32000111ff4213a00be3550282a736006f67644b18b6282705f118412f1d34141b40a00d507407f1e21af35d2101d937c5a46e91630592154b90740003b86ba6a10052321d55320c50740000100cc0fe3111150b80c6026077486, 0x3c32000111ff4213a00be3550283602a718b02044b06f67662818427001e5f107481726368e1d57b903b7b81855972c85470c570f0992ac1ce4bb03b0000cc0fe3111150b80c60260774860100781a439d0140f10133ba06047e4803870d22f6, 0x3111150774860783ba06047e05d0b81a43a001039d3870d22f62d40be3553c32000111ff42144b47848062813f05a1841802ab6f10a906f0000140fe0cc0f10130263111150c60774860783ba06048047e0100b81a439d3870d22f62d405d478, 0x6047e05d0b81a43a001039d3870d22f62d40be3550373c32000111ff4214141b44784801d312f18b0282a736003b1d87288bb06f31904b5a405a1d95b38082102385c217a65a62108223204f0e38174981d50280000c60260140fe0cc0f1013, 0x3870d20140f10133ba06047e2f62d40be05d44b3a00a001105a1a103b6e91e067a7332702c35f303b0000100d22d410044b0112975f32150ce8a92c38175977301d51e354d67a2c803b0000200130260cc0fe3111150c60774860783ba0140f1, 0xcc0fe3111150260c60774860783ba0100b81a439d3870d20140f101306047e2f63c32d40111ff41420042105d3a00be3551ea1a62e98bb02847848006b1d927636003b31913f04b0002760cc0fe3111150b80100260c60774860781a439d, 0xc605d3f81a92f74192f611535505e3ba11c45c2dd3ab41f4783c30b82a78730290163bc0140101370121793eb0210a809b1802d002802026504b2076da21620659704b0000150cc02d0970d300c3111150b82a71191e931c35304b0285a0028, 0x3f81a92f61153551e905e3ba11c45c00c3602dd0e93ab2f741f4194783c30b82a78730290163bc0202650140101370121793eb0210a809b1802d002804b3526da1fd2162065970280000150030cc02d0970d31191e900c3600e931110e3f6026, 0xe905e1152dd3f83552f73ab3ba0b88731a941f41917911c0124782f63eb45c3c32a70290163bc0202654b367e6d102821013a0442970848af6883881992ac2ad29e26d3a27047020920030000150030cc02d0970d30260c631111910e3f605d, 0x1512716190c82aa49e19009802800067e72b82926f6df3052970846192aa1906040470280008897873dd02000001800e01201600022b8593dd3df0ef0d542c0120000150030260cc02d0971370d30110100c610e11900c1e931105d3f63e8360, 0x48105e2293ab3ba6887d47d281335625a0282b67281f45e22382372081e86df6bc08429f3da6000940427020280007d225a4223567d48af02673784622b2e87857860208590120314420d52fb05d87e42a88c0dd48105e3ba3e8028126087238, 0x824b950a0ad14250d02900072b82973784622b0262e87857860208590120314420d52fb05d87e42a42288c0dd4818080285c21eb62117620f72818102800007572b02673784622b2e87857860208590120314420d52fb05d87e42a42288c0dd, 0x4420d52fb05d75722a24742a0f187e88c0dd48105e3ba35503703e19544a1a985572b3538292873c32298734781154010281c81214b337c4c926f0586d173273321517602968b35e8276ba16511f08234a0280007281e381759769e11e1b3294, 0x8733ab0c900902c72b8292ea3530282103991c870a11411737c4ef6d66da6e96f26df7327332152ef3562b631e0ad1ba29a1e36195f14be0c82aa0da01e55961557d37e19e1035ba00700042273784622b0262e8785786020012791258859031, 0x26d3a270470209200800000600700700000787e73784622b8590264227912e875725878578602086a01203144242a0d50f12fb05d1f72e722a18b7e524788c3fd0dd4813e805e3ba0083552e903703e19528744a3c31151a922940145c855478, 0x840082650a93821c617a81704e11e0090123bc01f1dd1020080000150c602621025613a08400c1501732973111a94862a71fe00711c02d0cc1b62268bb1a63520560661b862801200035317600900009a67e0448168af6883881992ac2ad29e, 0x16935371920c3271d965a04967521a01e0003823312d01ec0120000150cc0030160d31190260c605d3f810e3f61e902d3111a92f63c322987305e3ab00c2561154863553ba11c45c2a74782dd1fe86a2f74140213e801115017321013a305297, 0x5da4e50e006319750e02800001537c8290e47332155af5211e34be5a404d49804e0196a502000015c6d61a63525b301f00002d0260c605d2dd00c2a70127ca7cb7cc4b36d167e1fe86a1191e905e3ba11c0141bb3312d031b15c7d254568a1fd, 0x6d100b3bc0ed23782d14011e1501736f229737c6ec01420862822d1a67ca7cb7cc67e4030210116e43ae08402002882b8a972f5501de2c07ce5a24bd8b205402000001562800b37c73321538e1e34be7195a465904d8c55a20530e84bd1f8531, 0x3c32298734782562dd1fe0073551a60202122ef3565b90200000150cc0030160080260d31191e905e02d0c631110e3f605d3f81a92f63c32293ab1152f74142562dd3551fe00747800c4863ba11c45c2a787301e01f86a1344c94ef1790124b3, 0x150032560cc0160d331111511910e3f60260c605d3f83551a902d2f74142dd1fe0074864782f61e905e3ba11c45c3c32293ab87300801e00c2a70206d62ef3566590200000150cc0030160d31190260c605d3f810e3f61e902d3111a92f6, 0x3f83551a902d2f74142dd1fe0074864782f61e905e3ba11c45c3c32293ab87300801e00b4c94ef37c00c2a70124b36d167e86a02101115017301f13402035335219f1fd72a82b10917e69d51381759725211b29450b04e3923942ac2ad26d01f, 0x3ab87301e00b4ef37c2a70124b36d186a40302101115017335335219f1fd72a6d682b1092122ef17e69d5d651381704959725255025711b5a029450b58721904e37554739415f2c80200000150032560cc0160d331111511910e3f60260c605d, 0x2c80290000156d64ef37c2a71fd72b72a82b35a2b825769d5873a537529770b34e2ad6150280000150cc0030160d302d0260c605d2dd00801f18000c2d125631111511910e3f63f83551a92f74141fe0074864782f61e905e3ba11c45c3c3229, 0x11910e3f60260c605d3f83551a902d2f74142dd1fe0074864782f61e905e3ba11c45c3c32293ab87300801e37c15017301100c86a2a701267e0206d62ef2123565b902882973373212f01f18040302170a81704959739911e5a00090e4143547, 0x127ca7cb7cc4b36d167e86a3e80111501736d62122ef3565b902882902968b02c20c18219180d6ba68903104e36538f70300521f02800000a0940310006d62124ef67e18d80d6ba2ad04e2323925c326b02c0000150032560cc0160d3311115, 0x2680d6ba2ad04e23239226b5c182968982636503155070338f21f0050290000150200cc0030160d300c02d0260c605d2dd00801f2d125631111511910e3f63f83551a92f74141fe0074864782f61e905e3ba11c45c3c32293ab87301e4c92a7, 0x200281a60ed02902c70a8170495973998a803b2942976ec03e04e0426a732d0597332154be1e300700000a07c0420004b36d167e3923942ac2ad26d03e0004c94b36d102d02635e2916f28a820b07f38f39403102c0004c94ef4b36d167e02d, 0x160000150970700d30080000150031501732560260cc02d0160d30110c610e11900c1e931105d3f63e805e1152dd3f83552f73ba1fe1a941411c86a0074864782f645c3c32a72293ab8731790080124b36d101e37c4ef4c900b3bc01f2d1180, 0xfe10e1191e92eb0203061ab0f03c00733bc05d0f63903553820200000150110c60fe1ab1f507307039811112729403e0200000150080d20a21ab01f0000150fe1191e92f91ab0f086a07301e0000150070031501730080a20d305f3e93a60f0, 0x1200000a89c03b00001744c47611c07b40100d1793c502c0000152031793c606128702900001500d3c520317941402800001500700315017300b02001e0080a20d31ab05f0f03e902000001500b3864c94ef00325600707615017301f0110c6, 0x21228c4e10316b10ab15349903e00000624003e00036936237001734b01226645707d4011793cc03e0472d133104d33a09638e01200037835a2f50f704b04d00000608904b00017a6bb3500470004642381a63525df03e0000a901217a6bb350, 0x1707d4013cc41e0c602c00c1452a73060127f18af04e23211f03e2d133104d0cf33a09638e1022123561fd5e21a60120000152eb0731f534701102941e00c0fe0c62101b70476f18177e72862ee03e2965947ea7c98c20850c37cb27c2947cc, 0x26929418e13603e06405335503e00001501611900701e0c60032560760fe2f93fe00d19500c10e01743a86a0731452a71f51501730112eb3060a773332c0530000f732d2f55f35230ca03e0000150112eb0731f53470293c519503b1190fe10e, 0x9637038e0120002d133104d0cf33a09638e1022123561fd5e21a60530000150070032560760162f93fe19503b11901e0c60fe00d86a2eb0731f53471501730113eb02941e00c10e01743a1452a73061e90202101b76f13058172965940850c3, 0x2d13310cf33a09638e8a12123561fd5e21a602c00001501600c0032561190070fe10e01e01743a2f986a0731452a72eb1f53473fe1501730110c63063eb02007602c02941e3c53cc07d19540103b01289f68804e23211f03e2d133104d05333a, 0x2ac01200001800605605600077205605600025013d49c4b02382343786ee05600000a08705400001502c0441b73570458aa81759725205329421b0530000180530530007720530530007b589489589605300108389805300008011d387053000, 0x11c28745f02800001501600c0032561190070fe10e01e01743a2f986a0731452a72eb1f53473fe1501730110c63063eb0200760281a51a939e47644a11a02901207d03b41e3cc67e40105367004d2102ab03f0442961068af05412605619971a, 0x32560762f93fe19503547600c0fe01e01743a86a0731452a71501730110c62eb30602003e04d02c02c0000150070160110031501730c60fe2f986a07301e00c0201b701281711e04517a12711910e01707d03e40123203e00040245740707b, 0x1920600003533521fd05a0007333312d14012a771943f5b42e40531fd1a63525b37e504b35b05862922065d0548aa4f66ba6a735e0590003050414f60580003532ea30a0530003311bb05c15c1fd1693532ea30a03e00001501610e11900707d, 0x5b365a64c21a0630005b471972e72f0ac3584e849968b1528196e006000000a0df05a0003312d12562a77327330b10591692123565b48c405a5e208b04b35b0580600590004011501735e21a61fd2ea62821a31e65a2658af6888aa1112dc6a7, 0x5e28c535219f54572b72a3540722b826558a17c0c868b21653f4f31480547c10590003312d10174012562a703e3550597b53578a18bb32f04e11f2327e58c405a06006371905365d10224813d06449703e00000a09c06400040138e72f353221, 0xca54e02c0000150fe11e0117322150f461d0590000150174012562a739d86a2d133103e82982b35a2f55b508b2e40593561a054572e72f3520ac2c05b318b58a0c453f1525870604f205404166062a22403e00000a0a406000001582b8295b4, 0x1610e11900707d0032560762f93fe19503547686a0731452f30fe01e0174010c600d01200c43a2a72eb1f53471501730113063e83eb1e901402002c03e2101b730581712711e59404517a6f12322960850c326929418e1360592f532d5f32c2, 0x18e0f48aa2ee2946b625f23b06d2121a610502b33103e0002f532d62a03b00011910e47e0c60100112872f63db0731f502c0000150070162f986a2eb0731f534741e1190fe10e01e0173fe0c601100325607615017302819502c03b028000015, 0x1a528744b2a703e2103992d104b70a03b62a2253352ff2cc6b56c56548062901af2ee5778b47150456881928a526554b03b0006c56b539970a68b81b6e781d0eb81e13d2e656404500001567082b8298a92d381703b12711e5947306a78c2685, 0x6b56c52258062ee8ac2fe2901af56c03e0001a515017328744b30625682982b67035a2f569d03b2fd3050492103352cc04b62522532d6546b56c52901af8065772ee7153bb0456881928a526554b03b00082b82969d1501733062f525635a670, 0x3470c63060140fe7327332150b11e303e32c0600b226729008d26537969b5af37e7be72c6b021237029c4f47f18af2fd05728e63705903e0000152150581965945ee08a0600000157327331e321521b56c04505800000a039045000049305058, 0x61a0590005b465917010934251e5dd0c81ed60a0590003fd3fe23a0570000151191e900c3052100731451a52eb02c10e4572a70110c630603e3322f404b03e0000151191e900c3052103310490410731451a501128744b2f32eb02c10e4571f5, 0x2ef07b1fe00b00c1b72d01941e90110de0e90691440f70b45b52eb2b87e502c40005933505900069d10e44a0b800c00b1b714082d0501193f63e80fe0100113c34071f520341417905b2910593561a087f2125cf5cc10b25751e5271091250b9, 0x1fd82b35a69d2ff05987333121215c5b43901a005d0731f51241450600333c83ce16e2d533530c2f517b0b404b4072b82cc58a6250c832d22551e7306ff12c14289e56105700000a0d11f906000000a82b69d0c610e44a03c1190fe0170b835a, 0x7ba7b97b81854b36d170381d81e8ac2840508b08a16707316e737e72f72537337b7146b73616b36e23643747e16f636705900000a00c00b1b705072a72b36f2161190fe10e0170b81fe1940570c644a03c0be3f63e82d01e947e0100118a12ef, 0xc00b1b714082d82e05068b72a72b21636f0575457d269c1fd81b11f1022f405920d15a09336d1306c236613d0188312e183054368c2222ce01945f0570000184db0180006707313578190596e73790590003578196c181b20d8bb7287c136d, 0x1191943f600c00b1b768b1e947e0fe0c601002602d31105d05e1221153f80370b81a97a68552f686a3533c345c0638567d23ab81981b31b20d16973236620c6c66e037f0660002d02e902587406925d5b306300000a0c610e44a07b1190fe017, 0xb80be1fe10e1191943f617b3c641401917923207805b16920c05b00000632b07800068c39f8ac0bc68b70236636881971a6942741857ba7b87b90750002b98302bb83207400068d83306f0001fe19400c0c606335235385106b00000a82910e, 0x11f31e20d1303660936c614d81e81d67f07522200f08207f14539e05b1a505b00000a0c607f00f1f51240331450140391190fe10e0170b80be8291943f601001130f44a05b40728702c30c2ea2ce63605b00000a0fe8550c607f0820333a811f, 0x1f51240231450333a83313695b25c934c02c80d2cc2ea33562300f00000c00b1b705068b11910e0fe68f69a0660170b806b7d205b81905b00000a00c00b1b705014082d82e06f68f0741190fe10e0170b80be19468b1e947e0c67d269c72881b, 0x5940391e652307810f6e701800001525f23b05303900010e11945705705b00f01800000a0fe85535300c00b1b714082d82e0502d068b1191e910e47e0147d269c81b11f20d09336d1306c26d836601831e83169383013b22271b03900f0822e1, 0x21b1ef1270570000150731451a52530112870352eb02c10e1190c60fe00d45700c2a70173061e93050492102d103e3511620250181fd2ea0536591692ef03e00000c2102d110e1190c60fe00d4571452a70117b53578a13322f411f2ce018127, 0x1743a41e45702c2f325303503b0577327330b11e33e839d03e2a73062d133104c1690538b91fd2e13691a62e95c804c0002122ef5b43701f67172e26275b204c1674dd04c00011105705700001505781725212729421b0570000152fe2901af, 0x3503b2a73e87327332151e30b104c1b781712711e5940f40534ce21b1108aa28e61d04c00000a1ee0530000150031501730072560760160110c60fe2f93fe01286a02839e0731451a52eb1f534711901e00d40728744b02001400c1e93eb10e, 0x2941e618e52310f0390000158bb8a13572101b72842d33b78172941275940390530000150030072560760200160110c60fe01400c1191e92eb2f93eb01e3fe10e01743a86a0731450121f534741e02839e1a500d45740702c1501732872f3253, 0xfe10e01e01743a2f986a0731452a72eb1f534739d3fe1501730110c63063e83eb1e901402007641e02839e1a525300d45740702c2872f303544b03b03e04c7b53578a18bb3322f411f2ce0532d104b03968b018819012000015817127594039, 0x1510e11947e0100110c62eb30619400325602000c33833985101e0002d12d02660180000150032560070761501730160110fe10e1192eb2f93eb01e3fe86a0170731f514534701220317902941439e1a501200001501201600c003256119007, 0x3b7e72ee7ea8062f837e03e00001401001168c2a222f03503903b00000a04303900000e3b90350003578aa8a86a802c0000153802f90100110c62eb3061943fe01a82d6e86c714037e3761276d22683791b36900290001701a08c55b4028000, 0x1e92ff00c35e0201b768b38002902c81b32420d81d04304b04c6866933660290000152f90100110c62eb3061943fe01a1271b326804c0006ce81e04b00001538010e11947e0100110c62eb30619400303e12720b69329337604300081b32420d, 0x14d7dd36770506f0000150532a61c74bf06600000a0930530000150290112c02f90100c62eb3061943fe01a1de0ac10e11947e01229104c1406936063766c808802c0430000151ba29a4bd02c00001510e11947e0100110c62eb306194012291, 0x2911e92ff0201b700369468737606605006f12703b70306f00001500c35e68b81b20d0290112c02f90100c62eb3061943fe01a1de0ac10e11947e0122911e92ff00304369468737669306612706f03b7030430007e72c17ea2c62f82cb37271b, 0xc35e0201b768b81b20d04306f04c1400506060660746b80880290000152f90100110c62eb3061943fe01a3800ac1de2c002c6b82a61c70954bf07400001500c35e68b81b20d0290112c02f90100c62eb3061943fe01a1de0ac10e11947e012, 0x70a8170490016a71cb04355025239929416d67e7ca39a29782982b32d2c37cb7cc7ce8b20d70ee55e5ff71a30e3756f506f0000158171277f10013702941b339a0430000150290112c02f90100c62eb3061943fe01a1de0ac10e11947e012291, 0x2491ad3760bf53707f00000a8175ba2908ba01d07c00002601001101340103703639e1a544b41428720340701300000a03c03c00000a0de07800000a3000750000152f90100110c62eb3061943fe10e11947e0123e801a2dc7f17b589f1e900c, 0x150780100112eb2033c62873c31f50c610e11a03c03811947e30619402000c1b700325689f7f12dc1923903382f93fe01a0523552d05b308b67e6ba0122913e87b516d82b0f335a3d95b58c46593561a072e72f39a0ac10c1b35274915ba07c, 0x2dc0140fe67e7ca1927cb3903557cc3383521bb2e92d006b8740755b307841e2033c63cd28711a1263c340003c0230133353a805407f1270198a75ba62308021a70455e19172936f71a20c0837223740190006d469a8a808300000a18f080000, 0x2f90100110c62eb3061943fe01a2dc7b51270421408a76a86a360607472f82b7332150b107f34029a0420006d56b336b3796b507f00001500c2f90100110c62eb3061943fe10e11947e02001a06f1b70527f189f68b3931e96ba2ff003256012, 0x157f189f06f68b3936ba10e11947e0100110c62eb30619401229100c35e2f93fe01a2dc7b501926537004239a1b31408a76a86a360608407472f82b7332150b107f34029a01900000a0860840000157f101937026589f06f68b3936ba00c35e, 0x47e02001a0ac1de2c00293578aa5af01982972b72a23a0a52b84c302900001510e11947e0100110c62eb3061940126ba2dc7f17b589f06f68b2913930196aa8280421278a83702776b76b26a53800190000152dc0c601182817f127277042000, 0x10e11947e1b40120073e83f60be0c60100112e006f8170011cb17c29416d82906f00069c2e06ba2dc7f189f10e11947e1b40120200070033f60be00c0100111b72910520421923552d039015c06f0000152f90100110c62eb3061943fe10e119, 0x424b81b308500001502910e11947e0100110c62eb30619401229100c2f93fe02001a1b70520032560fe8af6888aa2dc0192e069c0421923903553383562d02ef06f5b487407507826141e72d20325e4114140130770130000152dc7f17b589f, 0x6b00a10a508f0731f51ab0a61314a220e72a0e631e5fc08500001510e11947e0100110c62eb30619401229100c0201b72f93fe01a0861400506060666b308802c0870001271b34b80860000152f90100110c62eb3061943fe01a0198212e0127, 0x20e3622bd37972f72d8a173382972a23a23b0a51ac4d60886ea37f71309d2b01d24c108700001500c35e68b81b20d10e11947e0100110c62eb3061940122911e92ff0201b72f93fe01a0fe08508769b68106605017f1272652b536b4fe703705, 0x1c709527736f0897e76d17ea4b32f82652932bd36b36872f72d6b56c38a13703791ac7134d037f0886ea08700000a0932a61c74b508900001512768169b2f90100110c62eb3061943fe10e11947e01201a17f2652932b536b7037056b06b56bf, 0x1d84d60970000151c53662a91bd57f0940000531c708a6d536f68f3683666d00930001ba0884d008a00069b68108708a20b36f29368f36808700081720b0501c621008a00001568169b2f90100110c62eb3061943fe10e11947e01201a127087, 0x112b52a026522f2bb2b90940000a51d84c809300001500c35e10e11947e0100110c62eb30619401229102901368b81b20d0850870201b72f93fe01a1400506060530936b31ba29a08808a1c509468f5ba36d2650971c17295812b608a0000a5, 0xa8c008f00001501101a2f90100c62eb3061943fe1b312710e11947e0141033616b308909308f1d31c24c403956858c58b2a26b06b532208900010e11947e1e90140c64c808f09456a04f6d836b31e70370572a20e08f00000a04f04f000010, 0xc62eb3061943fe01a0140936c36d92a92b50946bf09881d1d304b4c856a37404f6d304f00001520d6b76bf2ba81d4b904b0b109737473172d82b09800000a0af09700001501101a10e11947e1e90c60533664c46ce1bd4b656908f316094000, 0x37b6d936b3796b508a00072d6e02bd08900000a0aa08700001501300c35e68b81b20d02910e11947e0100110c62eb3061940122911e92ff2f93fe01a08508708a1271b308904f09321b82982b72604f0008a18bb72509300001520d2f9010011, 0x56b0941ba29a0885820b75948bb05036d72a72831e2b65fc01300001500c10e11947e0100110c62eb3061940201b768b2f93fe01a82d1401b369b68108a8bb05909436d37a6b709400010e11947e1e90100116d972a2b531e5fc094000732733, 0x4001f502341e4171ab21225b26169d6838292955af6b033c0290290008bb6708197310596e772537e02900001501300c35e68b81b20d02910e11947e0100110c62eb3061940122911e92ff0201b72f93fe01a04f08772d6e26d36e008982b327, 0x2033c23d93ce00b1441b72d106909633a1fd38e8a10940005b45b52e40890003532ea65905900080d82b28f6896b029504f00001510e11947e0100110c62eb3061940206ba8aa81980d2f93fe01201a0fe03c44a11a07d46a3c62882f717b1ff, 0x2602d6c26d886a2f63662b65ba69313b61a71b0b913d2e155300f00000a3530700231f51240331fe1940ff0be82910e1193f600c1b72d00c60940380363c63db30c17b2ea30a47641e16933105c0980002eb1a410e11945700c0110703c51f5, 0x206ba8aa81904f69d3531b701e2f906380d6832958290fe5af3248a13596ab09839047629004c05d03d07b07300f1f51ab05b00005b00f00f00000c00b1b71940b81fe0fe8553530637d268b81981b20d0501193e82d010e47e0c601000f36d]
private def c_0_8 : List Nat := [0x704b36d13970811d509808d2d01e24c939434f09800000a39970a0700811d508d1e21b309809800000a7ca7cb7cc4b36d167e39970a21000c2a739434f6884c968a33120c15c25f09800001500c10e11947e0100110c62eb30619400325668b, 0x45c2002a78740983050484b36d13980811d508d29439434f6884c90440992d002a00000a4b36d10700811d508d2941b339434f68804433115c05c25f21b82b09900000c2a721039970a68b0980a981b20d3a72d03311ec09800000a39970a210, 0xb48047e0fe8734182290e925d02a3565b33a85e27e52e408911052812681982181b11f04e20d0531304a302a00000a8551a43fe11607615088431f85f1730f20b405d86a2f63e83fa30f02a35544b0d405e44a46700c0213a31f50370703c3, 0x113f617b07b4032870fe01741400c00b1b705005268b2eb0378aa11f23281981b04820d5cf13024410b52c03700000a3810480002eb11910e47e0c601001189f7f12dc8282e03981920731fc0370000c607b8298a17327330b10be10e1193f6, 0xd34420480000be10e1198363f617b03742511a2eb3c60370000be10e1198363f617b00c00b1b70502ef0521fe0633e82d068b48047e0c601001107b40302a21215c5b447805d0730600370e90b403700011910e47e0c605d0731454800f0010, 0x7345c05d86a3984783a91b72d00521ec00f00010e2eb3c611a03d0c603c07b0381fe0be1198363f63e868b47e00c0fe01000b1b72d005206b05009400f2ef03702a04815c07847805e05d07300f00000a1f905e00000e04804800040738a287, 0x1a2f93fe01805268b0032565b41700136ba8aa81902904f69d3530596592667e508905b6a672f72d29021208787407841e2031f800f08600f0001fe0be10e1198363f648047e00c0c60100112eb3c628711a07b03c03d00f3e33863cd0f011c, 0x26635909616987321202900001500c10e11947e0100110c62eb3061940201b701e01a2f93fe0188c40522e45b568b8c50130296ba8aa81904f2ef05b72f0370002b936a2bb69136302a00001500c10e11947e0100110c62eb3061940201b701e, 0x1568b10e11947e0100110c62eb3061940206ba8aa81904f69d82900325672f16905b35944c0370000150100110c62eb3068c501368b10e11947e1940206ba8aa81904f69d8298c400c1b701e01a2f93fe0180520032562e40295b503744c, 0x1e01a2f93fe0180520032563535e208b5b50372ef04826667e2ea28202900001510e11947e0100110c62eb3061940128c501380d2ad1e931668b0206ba8aa81904f6832956b569d8292f93fe01a8a12ef5af2157333556a632c2902fe5fa048, 0x20d69d68382902a29570302903c87044a11a07d28002e3c646a06617b1ff2882ea68c41741e29008625d32f1405cd5af73382d07f02c08800f00001500f0290100110c62eb3068c501368b10e11947e1940206ba8aa81904f69d80d8c400c1b7, 0x4f6832956b569d82900c1b72f93fe01a0145af1697327336a672d35629037f3906c632c37437505871b1b313b02900001500c01101a0100c62eb30610e11947e1940202f93fe1b701805268b00325601200f8c58c401380d6ba8aa81981b04f, 0x1940201b768b0032562f93fe01a00f1a001380d6ba8aa81981b04f20d69d68382902a2957030298a172f0ac2c03240666ab6b829004c1406a982d07408800f00001568b10e11947e0100110c62eb30619402000325600f1a00136ba8aa81980d, 0x8a18bb81972e8bf72c72304f2bd2ff29156b01302972b23a5aa31d39035505c87407841e2033c628711a40003c20c02c00010e11947e1e90102b631e5fc02900081981b20d2657c136d68017f1b301300001500c10e11947e0100110c62eb306, 0x2c00f68b2f90100110c62eb3061943fe10e11947e02001a1e90142ff04580d6ba8aa81904f6a469d68382902a29521b7031b327702a0000150100110c62eb30610e11947e19400325600c2f93fe02001a1b705201801e02800f68b0121e9357, 0x11947e1e90107298a536d7077052a330e5f603700001502c00c10e11947e0100110c62eb3061940201b701e01a2f93fe0180520032560121e91fd72b72a82b5452b869d5fc31d39035535615c87407841e2033c628711a40003c12d02e000015, 0x2c00f00c10e11947e0100110c62eb3061940201b701203704504872e82b73273337b03700001501e00c01101a0100c62eb30610e11947e1940202f93fe0180032563903553563522ef2e965904800001510e11947e0112b831d5fc04500010e, 0x56b00f68b0372650134b369a6d11271b327717f03700001568b81981b20d0100110c62eb30610e11947e19400325600c2f93fe02001a1b705201801e02856b02c00f03769a7246d41271b382b73221573303e0b107f29a08834003700001502e, 0x325600c2f93fe02001a1b705201801e02856b02c00f0378aa0836ba0192e035e72b23a02e0420a51af1b31406806a839860636f27d0846b84d71ba02e0000150100110c62eb30610e11947e19400325600c2f93fe02001a1b705201801e028, 0x1510e11947e0100110c62eb30619401202e0292654b36d100325600c2f93fe02001a1b705201801e02856b1e90fe8af6888aa6ba01969c06f0421b31923983900733560751455ed12d1984860370000150100110c62eb30610e11947e194, 0x5201801e0280120140837287200483273123262ec72d2ad02980d08502e00000a0550290000150100110c62eb30610e11947e19400325600c2f93fe02001a1b705201801e02800f68b01256b02e0292654b36d103701369a1271b317f277013, 0x6d23273122ec2ac2ad29e71a26d0353757026f530e02e0002654b36d110e11947e0120031e90108197c18b081b32720d36d7036f72a330e03503700001526567e10e11947e00f1e90138bf0100110c62eb30619400325600c2f93fe02001a1b7, 0x2200456b07d07ce04500072d67e2dc3123722ec71a29e62060a7026f534604500001540106107d39e4071a520341403700001510e11947e00f1e90138bf68b0100110c62eb3061940120200033e800c2654b367e6d102e0378af6888aa6ba35e, 0x1502e10e11947e00f1e90138bf00c0100110c62eb3061940201b701e01a2f93fe0180520032563e80140fe8af6888aa3702dc6ba01906f04267e7ca35e8741927cb0783903557cc41e3560752ef2035b43c626128711a3c340003c023037335, 0xf1e90138bf0100110c62eb30619400325600c2f93fe02001a1b705201801e0280146b07eb6e081d7ea02904b7e73750551857b87b905871b36668012708603b03b0008ac05808636d6800580007ba81f82005800067e7ca68a7cb7cc055000, 0x11947e00f1e90138bf02c0100110c62eb30619400325600c2f93fe02001a1b705201801e02801404b36d6c26d337536602971371b06613b68c08602900010e11947e0120031e90107036f730e2a303504b00001504568b81981b20d10e11947e, 0x5936d05b6c202900036d3668c382071b2e505b0000156d14b32867c97cb7cc7e77ea2ee2f90100110c62eb3061943fe01a6806f712736a05871071e71d38320e09d2b04b67051b380628c0590002b93632bb05800001504568b81981b20d10e, 0x2e04581902969a6d412703b72482973221573321b0b11b303e07f29a08834001300010e11947e1e932729b4b30556d103b00001310e11947e1e903b02932702900004568b81981b20d02e10e11947e00f1e90138bf0296d14b31853707b87b9, 0x7ea4b32f802e3702bc72405972668136f0290006d14b329381982973273303e69b68137b8be36a20e6f715670c36802e0000150100110c62eb30619404b27702900001502c00f68b2f90100110c62eb3061943fe10e11947e00301a1e90138bf, 0x3fe6d86d37290ab54b39e03b00068069a36d6c26d337536671371b13b02e00068b81981b20d00f72e02c02912768082820b8ab69a18537036d7b86c27b905b02900001500f72e02a01302c68b10e11947e0100110c62eb3061940030297e76d1, 0x1801e02868b0123e81e90fe81981b20d02902e1271b321b82972423b01904805d0731f51ab0a60c848c03b03e36d36e1496f704b70548b30e2a30458b102900075e68d1bf04500000a0a303e00001510e11947e0c605d2f90100112eb306194, 0x3e80fe72e0298af6888aa3702aa2dc01906f67e0422ec04b19287439007807541e2033c63cd2871263c34000230373a80540807020ee30803502900001500f72e02a01302c0100110c62eb30610e11947e19400325600c2f93fe02001a1b7052, 0x73332400f00001500f10e11947e0100110c62eb30619401202000c02a0130292bd72c29b4b367e7ca6d17cb0557cc8aa6ba35e6d26b07d07ce00f00001502a01300f00c10e11947e0100110c62eb3061940201b701e2f93fe01a052003256012, 0x2f84f101900001500f8171272f90100110c62eb3061943fe10e11947e0120203e801a8af3576888aa2dc01900104329416d17c82901300001510e11947e0100110c62eb30619401202068b02c00f29029180d6ba8aa81904f69d6836a6829295, 0x1905801900059729382936a1560197338a172e72f37637271b02900018e59701902901900015720e15671b2b92bb2652dc3498aa7e77ea2f837e37972d6f910116f3686f737437f6c602900018e1857b87b97ba7bb7bd39f7e71073797ea69b, 0x47e0100110c62eb30619401200c00f70a3992971e90493162ad60303500071071d20e36870502e00001500f5502f90100110c62eb3061943fe01a37036272e72f7050ac1de2c02a61c70954bf02c00037e37972602a00059738e8a1370733717, 0x2c0007e72867ea7c928c7cb7cc02900001500f59729326518e70a3992f90100110c62eb3061943fe10e11947e01201a1e955067f82482302901932d2c302a68702c02e05803571b15709d2b01d220e2a872a23a2b50a54c101900001510e119, 0x30619401200c00f70a3992971e904967032d2c302c5ff30e27f70737036871b03b0000150110102a236b10e11947e0c62eb30619401200c00f70a3992971e90490032562f93fe02001a82932d2c32a872b5ff01801e30d3095f33553512e9628, 0x1943fe0fe4bf2221c31311ab3bc1f504b0007317338a172e38e0ac1de37f04236c6fe0420000152f90100110c62eb3061943fe01a36871b37072e0ac1de2c00420450001c70954bf0420000b50a603e0000150110102a226510e11947e0c62eb, 0x36b69b04503b00c70a3992971e90490032562f93fe02001a0146f77076fe5af0ac1de2c03808a104238e6d36b12b604b03904f0594c305201801e12f18b19f5b304200000e60005900000a08e04f0000150110102a200f8171272f90c62eb306, 0x19401200c00f70a3992971e904981700329459718e2652930190298ac68c36b2a203b04230e36c05972b38e8bb04821573332c5ff03b0000150fe10e11947e0100110c62eb30619401200f81729400100203e59729301918e0298ac68c2a2265, 0x100110c62eb3061943fe01a21b5af7332521b369b26518e3790450000150fe0c600f5500920731f51ab0210110102a210e11947e2eb30619401200c70a3992971e904900330e05901e5ef06a06885504200001510e11947e0100110c62eb306, 0x5ef0680fd48625300d16e4072033c602404525f72f1b314b18e00902c38e02400001510e1194576f70fe1ab01703b47e0100110c62eb30619401200c00f70a3992970032563e88a12ef0450f35625600c815310c61b04500001500f8171272f9, 0x6f70240396b66b16bb37f01e6fe6136700687304863b632d0240000150c603b00f8171270115500102a222f0950427071190fe10e0920731f51ab0172eb47e30619401234334714500c70a3992971e90490032562f93fe02001a05905201801e, 0x1501101a00f8171270c62f90102eb3061943fe1b325f8a121b8297086f98a504c7240a51d82b84b702c00001500f55003b10e11947e0100110c62eb30619401200c70a3992978171271e90490032560140fe2a222f0950920731f51ab017042, 0x11947e0100110c62eb30619401200c00f70a3992978171271e90490032562f93fe02001a55002470468c1b325f8a121b82923b02c30e2a305905201e0485ef05d0731f514534734603c87011a0423c641e17b0240001a63522123565e2042000, 0x47e01201a1e903b0242ee8c20191b325f02c8a105821b82932d2c323b03520e1570190000150246d14b303b00f8171272f90100110c62eb3061943fe01a25f37071e71d38308f2b04b602c00000f0242ee8c26d14b301902901900001503b10e, 0x2300001501301910e11947e0100110c62eb30619401200c00f70a3992971e90490032562f93fe02001a0550442bd32705201801e5f271903c44a11a07d3c646a17b43f41726114e02400001500f8171272f90100110c62eb3061943fe10e119, 0x6bb10505306d21f0a61f50240000151191e901101a2f90100c62eb3061943fe00f81712701301982b21b8bb23b10e47e31e0122b68a100c70a39929704900325602005201801e02800915d03c19f11a4b75aa5783c68bf2c02f7093023072253, 0x350001a621202b02b00001501310e11947e0100110c62eb30619401200c00f70a3992971e90490145ef03961302c0006bb05903902800001500f55001301982b8171272f90100110c62eb3061943fe01a0fe2941b321b7b58bb23b024265023, 0xa52b546432e58156f2570e349803b00001570a39910e1194570c62eb3061e900c0fe3312d003982935300909625d1d92653d97e505703b39003900000612103b0000151fd17c35a0f75452122ef3705b47101f61d45e003900072f25b7195dc, 0x3b03b00037024b2e17d25bd03b00001570a3990c610e2032eb3c611a03c0381191e900c0fe03920f03b00911f17c2e003900001500c70a39929710e2032eb3c611a03d0c607b4148172311271191e904917903c0140fe20f00972b72a23a17c, 0x1de2c048c5705820e704200000604504500037104572e04500034c3715d872f3515af5d924c0450000152650c62eb3062e91a681712770a3991191e90492e13695bc3b039a1b33b739034b37704200001511f7f16ba17a37026c03b03b000006, 0x4570c62eb3062e91a600c70a3992971e90491f503c2a703d0fe26503b0438aa32e0422122ef5be2ce2c904852b1080e262803b0000fe1530c865d5821a004800001532e1a68171271191e90490c603c0140fe0424d48b91d404572e72f1970ac, 0x2e903b3312d01bb02539002b04239a2521b326504310811f4985320710513be6441ac0250000158173b02945bf00110811f52104200001500c70a3992978171271191e90490c603c2a703b0445972528aa29421b6a732d3b603b00001510e119, 0x13c5c80452e14d40250005cc8c502f2815754f432602f0003b306914433a09638e0390003be6441ac0380000152eb0731f53472f92033c605e00c0c610e11a03c2a703d07b4141791190384572873061e90fe70a8170493991272312970391a6, 0x1085264985321260b90710512b502539e0cb6c26d35811ac6d46c33740250000152b50c62eb30610e1194572d000c05244a03c3395b30731451085260b907b1f534716e3434072031971b303519f3c60211e90fe0250380393050413d911102f, 0x1194572e92d05b335287f02b1971b30350fe02526514b08d0393d90250000150032560070761b31271501730c62eb30610e1194570202d000c05244a07b03c3392e95b335287f02b39019f0731f53470123434070fe0172034141791458bb3e8, 0x1730c60072eb30610e1194570202d000c25607605244a07b03c3392e95b335287f02b0120731f534716e0fe1b302511e11f3d90010390250000150032560070c610e44a07b03c0122eb0731f515017307634716e34340720300c339020052306, 0x59726568c36b0110102a201310e11947e0c62eb30619401200c70a3992978171271e90492f93fe02000301a0140fe22f0920731f51451ab34734301703702801801e02302c06834100d17645740772b7292e915e02562821a023000015003150, 0x8d3710050000151190260fe10e0731f51ab0170c644a07b41400c03c33945747e1b40202eb34702114581705020b8288ab00568b0391c68aa11f1083d981b53220d05324413049652e07e36b4ed0050005af73372c37e02b00001500f550024, 0x1703702c06834100d17645716e72b7292e91e700562821a0050000150102eb0731f510e11947e0c60263061b401234300c01a0200523e83470fe1ab1458bb44a45716e40703c2d02e92033395b306b00512702539a0420392910b23d980d69d, 0xc01e00522200903c44a11a07d2693c646a2f72ea12b54800500001501e00c01101a0100c62eb30610e11947e1940202f93fe01802300f55002459726568c36b2a201301929b00270a3991e90490032560120140fe0920731f51451ab347343, 0x1271e90490030140fe55002400100268c2a202303e0056bb0590280dc22200100001500f55002459726568c36b01301982b18e29b69b02b8bb72b0fe10e11947e0100110c62eb30619401281700100202303e12770a3990032562f93fe01a1e9, 0x72a36236f70500500069b72b02b8bb0050000151191e901301910e47e0017e77ea2f83270100110c62eb3061940122bd6d14b326500c00f70a3992970492b631e60700200001501310e11947e0100110c62eb30619401200c00f70a399297817, 0x700000202d0050000010080020000c610e11947e00102602d00705d1942dd0010000152eb0c601001101a2f93061943fe00f81712701301982b0016d12ee4b38c229b0020052941b321b23b8bb0010006d14b32650290053797336878bb102, 0xe111319348648838600800300000201500100700c0f901c0d52140070000010150d316600c0000050010151d70670070090c785206e16c0070000020150010051731501d700342308c0e107719385148638600800900000a07a0080001b226a, 0x103fd3fe0163e90340e98731e510a0d847e01100000300203001000000d00100505f00f0000070150010d300d00000100301f00c0000082db00900000701500116c0080000030020010a20070000020150011d717315000700300942302708c, 0x511a01c00000901901a00001500700500101701900000a1a30d307003016c1200d407907b1df1bc4493f00fb0170000090140160000030010050071c401400000901201300000700100214701200000900c01100900000f001015007005, 0x3cc02f00000320002d0000030020d202c0000071cd02b0000031ff02800001e01302701e0000022f30270000090260260000070010d402600000900b02500001e02346a02400001f02002300000507d02000001601a44a01f00001601a01c01e, 0x804d02d00000503402b00000801801800062263436502700000501085102000000711601c0000070f201900000124f01400001901201444a01c02002746a17b02b41e0110c701200000328802b00001e00902802b02c02d02f02800000d, 0x3650427030450000050150010ae04200000101529204100000512703e0006e96e78aa03d0000010152c403c0003511625e203b00003903b5cc0390000088c403b0000087e50390000050100b103800000329103700000809603500000833a034, 0x4828f0496f555e71a37572e04b04c0480002dc7f10416f555e04c71a04f3751de72f04c00000508604f00000508704c0000152ba04b0007ca7cb7cc7ce62071a6083646f90490006d27d004800068b6ba2dc03e04110d35e1c682763467e165, 0x71a71255e82936e70b04f0000410491de04f04900003e04c0511c74c50550000100050950510000010050cd04c0007b57307f104104837037172f72e0491de04b04f0480000050100ac0490007b56a70456c56b53657302dc7f17ca7cb7cc7ce, 0x1200d41df0f24cb0778813e80f01b40220333c100600600000e0060580060004227793af8348378360581164080e54342885d40580007793af83488c8378368733a807a4084342885d405800001500501021b0570002dc7f189f72f72d370375, 0x1d05c4b705d05e12f4f304900001009205e0000031f005d0000152b305c00000713d05b0000071260580000032a30330000100054c202200000300e00e0000150050020010a216c0300c72db8520171c425606244a1c007d00600e00000a27b, 0x72b72a23a04b05c4b704b0000100050a504b0001b32dc05503e0414b90486347b573003c6a70456c56b521068b7f189f3938a86f20526b204b04904f82b05771200e6200110227046fc00c05406408a0b603305805b49c4c736c22f1676d9090, 0x7302dc1b303e0414b903c0480496e746404b82900c05771222f00e6200116fc03300c0002107b56e96340526e76c56b52dc7f182905771200e6200110227046fc00c02c05406405e36c05805b02149c01d09105d05500c0004f608b4f3055000, 0x46f02c01902102f47d4492fe01c02002d2a703403569d38e0373358a12127307331fd1a60381e30395d022503b62a5ee6250400d903c01b6e703d8af00c3700505ba04200e55e02271a00c00000705602200001000510600e0007b56a70456b5, 0x200316a02700000711f0220007b56a70210000251b71c61be2ab04535d20b01b00002504181768b0378196ba8aa00e00002601a01602301301e0250240092106b56c50270188062ee8ac39970a17b01241e4060c73310140113e839c02b, 0x2602300902501302417b02841e0c73e801944901c02001102c02f01240601446f02d33139c7b53578a18bb2320276eb01833b03403572704200000704602700000902501b8178c268518e03e2ee0210228aa0276bb10503d02100000505303d, 0x546d104516505003d04924549b03d00000713104900001302401601a02602300902501e17b02800c04273041e0c73e801944901c02001102c02f01240601446f02d7331e303804681718e03e1b34cd0480000030070021b004600001601a01e, 0xfb2526a721b44935c2c31160f561104b00000a4b36d11c085f47d19204800067e0d30700450bf20b01d29204500067e0d30700300bf07c01d29404500002302601e02500917b02800c41e0c739c01240633104868b1c68198274b36888aa058, 0x7047025ba2a204b07b34511a44a2f30362031ff00641e0484490c770a35f6a71163fd3fe3f03998511b333b2971362436122c301d00000a1a367e2e30451b90b301d2ac69811f7f17b589f0d307027b03016c1200d48551df1bc0483fd3fe3f0, 0x1c40d400b11a44a2f30362031ff00646a41e1c04490c72561163fd3fe3f08511b30d23cc04d21b8a18bb25f23b26171943f17d00b00000a4b36d167e1a32e30d30700d127b03016c1201c40d40451b911f0b389f7b57f101d2ac71a6986202ae, 0x27b1c401711a2f31ff20341e0c739c16c0d103044a0360061c085f4554b36d100b08181720b03a2901743bb71a08262000b00000a4b36d12e30171a30d307003001d8ba5ba03f29200b17f27700b00000a2e32921a30d30700d127b03016c120, 0x29701700001601a01e02302502401302600917b02841e0c73e801944901c02001102c02f01240601446f39c00c00e02102d04203d1a543d00b1c601781718e04e1b305700c00001000504301700000100500700b00b00000a0d41a32e30d3070, 0x1102c02f46f02b39c33102d0420187327330340350381e332c16927d2121a603903b62a30501d5944b903c02148d02289f7f12dc37055067e7ca7cb7cc7ce8b20d737e6fc82604f0300000020030ca02100000f01d01d00000a11801d000003, 0x5903300000300506d03a0000070470390000090258172dc17a5500580548a86bc04c0513a223f0360360000020030bb03600001601a01e02602301302502400917b02841e0c73e801944901c02070a39935f33b81703e04100c01240601447d, 0x2900003e0410451d04b60470000150012ae04500000501008f04300000812903f0000033b603d0000082f503b00037a37f6d403a0006b67ff03900002500902b70a39935f0170368aa6f130402281703e0415500396bb03a10570768c03330d, 0x441857b87b902b6f130426523244901c02033b81700c02c02f46f0297ec7fa7dd1b33617ed7fb7bb7ee7fc7bd7ef7fd7c07f07fe8c303902703a7326c782982b03b0f735a03d02a03f5e431a32d32204316101d04771c3643156ff51d20e23a, 0x3a04371c01d49a3681d25940476ff4c620e23a01d00000a09f0470000020ea03a00000705a03900001601302502602300902401a01e17b02841e0c701240601401139c3e801947d0300332c12c62cb70a39935f0170368aa7e77ea2f82b92bf, 0x1601a01302301e0260250090246c76b717b02841e0c739c01170a39935f0170300368aa0124060143e801947d0337e77ea2f802b6f130404426523202244901c02033b81703e00c02c02f46f6c26c603973282982b03b0f735a03d02a03f32d, 0x2301e02602500901a01617b02841e0c739c01170a39935f0170300368aa0124060143e801947d0337e77ea2f802b6f130404423244901c02033b00c46f6b76c701d3660456b66b102737473204335a03d6163221f667701d0000032c3043000, 0x2602501e03017b02841e0c739c01170a39935f0170368aa0448176f13612930431ba0124060143e801947d02b30423244901c02033b03e04646f4bb16b19c4e45f03150460000471d20454bb04500000501009d047000005010088043000013, 0x11f10480000010070c004700001300902301e02602503017b02841e0c739c01170a39935f0170368aa0448176f13612930124060143e801947d02b30444901c02033b0460470485f004600001004a04800000a06c04700001601a013009023, 0x3f04502e1560bd0463445b601d0000082da0460006876b836104500000902301e02602503017b02841e0c739c01170a39935f0170368aa0448176f13612930431ba01240623202203e04504604704849706471d71b04a0430000032ad04a000, 0x37e69b1b34b948d02102900001601a02301e02602500902402917b02841e0c739c01170a39935f0170300368aa0124060143e801947d0337e77ea2f80442656f123281700c44901c02002c02f46f01d36129304303973282982b03b0f735a02a, 0x7ea2f804426523281703e04100c02703c02a7331e337937e4b969b1b301d00000509702a00000902301e02602501d17b02841e0c739c01170a39935f0170300368aa0124060143e801947d0337e77ea2f804426502281703e04100c0381e3379, 0x3d69d31a32d03a3225232ca02902a02e1a06290170000088c502e00000f5ab02a00002919f62802900000818b02900002901d73101d00002301e02602500901d17b02841e0c739c01170a39935f0170300368aa0124060143e801947d0337e7, 0x7b502723201d0000178a901b73304201d00001601a01e02602301300902502400c17b02841e0c73e801944901c02001240601447d01102c02f46f02b39c70a35f39901733b0300360228aa2320446f12653040337e77ea2f801d82982b03b0f7, 0x3300000751803000000e02e60d00e00001302568b3358196ba8aa02e00000300100530b0030000032b602a00000811202900001601a01e02602302502400917b02841e0c73e801944901c02001102c02f01240601446f39c01d21002d733731, 0x2d33139c7b53578a123238e0270356eb0290270000082d10290000230240130260250090c73e801944901c02039c0112a762263400402935302a36c67e00b04a34e00300e2106b033137e6e625b72d72f0300330ab09e49e05800e000010065, 0x1f00002301302601f0240250097323e801944901c02001102c7f16ba37003733500b00335b61103c01502162a02902a6eb03605801500000f51703600000818002a00001528301500001601a0260230250090240c73e801944901c02001446f, 0x1744901c02001102c02f46f21002d0277321691e301523201f01f00002600902502841e0c739c0228aa04e01f02137e6e001f0000260090c739c2120ab02149902100000715302100002600902841e0c701102c02f39c25b72d72f0300ab499, 0x214c02100000f51501f00002600902301e02517b02841e0c701240601402b00c3e801947d01d32c01768b01f8a901b8190428aa7321690151e301500001601a02600902301e02502417b02841e0c701240601402b00c3e801947d01d32c, 0xc73e801240601446f01102c02f00c01701d00e0150d920939c04037901944901c02021002d0277321690381e321201f1fd00a7291a602149d00a00000714902100000a3b100a00002421025d3530355e202902a1a062249201f36c0216b001f, 0x24503104949b00e00001601a02301e00902601317b02841e0c701240601402b00c3e801947d01d32c01744901c02001102c02f46f37900e01500a1c602e2fa30467e00b6c400334d31535b66c00a00002301601a01e02602502400917b02841e, 0x37f37a00b00300000d53d00b00001601a02600902301e02501301d00c00a17b02841e0124060172654b36d100e6d237e0c73e800b00301944901c02001446f39c0400152a70336e600300002602500968b0c739c01b819827331688058054165, 0x80d000a00001601a01e02602302402501300901d01768b00c17b02841e0c73e801944901c02001102c02f01240601446f39c00a2654b36d100e2106d233102d37e25b72d72f0300ab8a173200349e0580d97c10152a70043186eb25d021, 0xb00c00d1a53f20030000020f000d0000080071bc00c00000f3f700b00000f00d3bf00a00000f3fd00400002402501300902301601a02601e17b02801241e4060c70140113e846f02c01902f44901c02001700300a0042a71b7018331034003, 0x900100100001000100200700500800600100000400300b00300000800203200b00000a02344900a00000400a0031a800a00000300a00a0000080db00a00000300a00300000f3fe00a00000300400400000f3fc00400000901301600300400a, 0xa003023]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 1581345 104096 autsM_0 autsA_0 autsB_0 specs_0 [] 12 12 4095 63 3761 101 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 104096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
