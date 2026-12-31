import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 453408) = true := by decide
private def ptags_0 : List Nat := [0x6904b0003904b0005504b0001d04b, 0x7804b0007404b0006c04b0007104b, 0x7414b0001e14b0003914b0005514b, 0x5c0630003c0630001e0630007814b, 0x1000f18b0006c1630005c1630003c163, 0x5d6710004947101401b48b0c02b28b, 0x49c710005d871000598710004d8710, 0x5e2710005e0710005de7100049e710, 0x5e67100056671000526710005a4710, 0x5d4810005aa710005e8710005a8710, 0x5da810005d88100059881000558810, 0x56681000526810005a4810005e2810, 0x5aa810005e8810005a8810005e6810, 0x5a4910005e2910005d891000598910, 0x5a8910005e69100056691000526910, 0x5d6a1000496a10005aa910005e8910, 0x5a4b10005e6a1000566a10005a4a10, 0x59cc100059ac10005aab10005e6b10, 0x5e8c10005e6c1000566c10005a4c10, 0x5a8d10005a4d100059ed10005aac10, 0x5aae10005a4e10005a0e10005aad10, 0x566f10005a4f10005a0f1000520f10, 0x5e7010005a5010005aaf10005e6f10, 0x5e931000569310005ab010005a9010, 0x45c6180045861800494618005ab410, 0x56661800526618005a4618005e2618, 0x5e8618005a861800568618005e6618, 0x4e0818004da818004d8818005aa618, 0x56681800526818005a4818005e2818, 0x5e8818005a881800568818005e6818, 0x5989180045891800494918005aa818, 0x526918005a4918005e29180059c918, 0x5a891800568918005e691800566918, 0x566a18005a4a18005aa918005e8918, 0x5a4b18005e2b18005aaa18005e6a18, 0x45ac18005aab18005e6b1800566b18, 0x59cc180045cc180059ac18004dac18, 0x566c1800526c18005a4c18005e2c18, 0x45ed18005aac18005a8c18005e6c18, 0x5a8d1800566d18005a4d18005e2d18, 0x5a8e18005a4e1800460e18005aad18, 0x5a4f18005a0f1800460f18005aae18, 0x5aaf18005a8f1800566f1800526f18, 0x5a901800567018005a5018005e3018, 0x5ab418005e931800569318005ab018, 0x59a520005985200045852000496520, 0x4605200059e5200045e5200049c520, 0x56652000526520005a4520005e2520, 0x5e8520005a852000568520005e6520, 0x4d87200045872000496720005aa520, 0x5a4720005e27200045c7200045a720, 0x5a872000568720005e672000566720, 0x5d492000494920005aa720005e8720, 0x4de9200059a9200059892000458920, 0x56692000526920005a4920005e2920, 0x5e8920005a892000568920005e6920, 0x5e6a2000566a20005a4a20005aa920, 0x5e2b20005aaa20005e8a20005a8a20, 0x5aab20005e6b2000566b20005a4b20, 0x59cc200045cc200059ac200045ac20, 0x566c2000526c20005a4c20005e2c20, 0x45ed20005aac20005e8c20005a8c20, 0x566d20005e2d200059ed20004ded20, 0x5a4e2000460e20005aad20005a8d20, 0x5a0f2000460f20005aae2000566e20, 0x5a5020005e3020005aaf20005a4f20, 0x5ab020005a90200056702000527020, 0x5d4628005ab420005e932000569320, 0x5a4628005e26280045862800496628, 0x568628005e66280056662800526628, 0x5d6828005aa628005e8628005a8628, 0x5a4828005e28280049e8280059c828, 0x568828005e68280056682800526828, 0x5d6a28005aa828005e8828005a8828, 0x5aaa28005e6a2800566a28005a4a28, 0x5aab28005e6b28005a4b28005e2b28, 0x5e6c2800566c28005a4c28005e2c28, 0x5a4d28005e2d28005e8c28005a8c28, 0x5a8e28005a4e2800460e28005a8d28, 0x566f28005a4f28005e2f2800460f28, 0x5e3028005aaf28005a8f28005e6f28, 0x569328005a9028005e7028005a5028, 0x51873000494730005ab428005e9328, 0x526730005a4730005e27300045a730, 0x5a873000568730005e673000566730, 0x5a4a30005d6a30005aa730005e8730, 0x5e2b30005e8a30005e6a3000566a30, 0x45cc300045ac30005e6b30005a4b30, 0x5a8c3000566c30005a4c30005e2c30, 0x5a4f30005e2f300045ed30005e8c30, 0x5e8f30005a8f30005e6f3000566f30, 0x5e933000569330005e7030005e3030, 0x566a38005a4a3800556a38005ab430, 0x5a4b38005e2b38005aaa38005e6a38, 0x45cc380051ac380045ac38005e6b38, 0x5e6c3800566c38005a4c38005e2c38, 0x5e2d38005e8c38005a8c3800568c38, 0x5e6e38005a4e38005aad3800566d38, 0x5aaf3800566f38005e2f38005aae38, 0x5ab03800567038005a5038005e3038, 0x5d6a40005ab438005e933800569338, 0x5a8a40005e6a4000566a40005a4a40, 0x566b40005a4b40005e2b40005aaa40, 0x5a4c40005e2c400059cc40005e6b40, 0x5a8c40005e6c4000566c4000526c40, 0x566d40005e2d40005aac40005e8c40, 0x566e40005a4e40005aad40005e6d40, 0x5aaf4000568f40005e6f40005e2f40, 0x5a904000567040005a5040005e3040, 0x496a48005ab440005e934000569340, 0x5a4b48005e2b48005e6a48005a4a48, 0x5a4c48005e2c48004dcc48005e6b48, 0x5e2e48005e2d48005e8c4800566c48, 0x566f48005e2f4800460f48005a4e48, 0x5e934800569348005a5048005e3048, 0x526b50005a4b50005e2b50005ab448, 0x5a8b5000568b50005e6b5000566b50, 0x5e935000569350005aab50005e8b50, 0x5ab458005e935800569358005ab450, 0x566d6000526d60005a4d60005e2d60, 0x5e8d60005a8d6000568d60005e6d60, 0x526e60005a4e60005e2e60005aad60, 0x5a8e6000568e60005e6e6000566e60, 0x5e936000569360005aae60005e8e60, 0x526f68005a4f68005e2f68005ab460, 0x5a8f6800568f68005e6f6800566f68, 0x5e936800569368005aaf68005e8f68, 0x527070005a5070005e3070005ab468, 0x5a907000569070005e707000567070, 0x5e937000569370005ab070005e9070, 0x527078005a5078005e3078005ab470, 0x5a907800569078005e707800567078, 0x5e937800569378005ab078005e9078, 0x5ab480005e938000569380005ab478, 0xa9062010a1062010990620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0x99882010bd862010bd462010bc86201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd882010bd48201, 0xbd4a2010b4ca2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010bd8a201, 0x9ca22010bd8c2010bd4c2010b44c201, 0xbd642010b4e22010aca22010a4a2201, 0xbc883010ac883010a48830109c88301, 0x91ca3010bd883010bd483010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a3010ac8a3010a48a3010b9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xa48e30109c8e3010b44e3010ac4e301, 0xbd8e3010bd4e3010b4ce3010bc8e301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010920c4010bd64301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xbd4c4010b4cc4010bc8c4010ac8c401, 0xac904010a49040109c904010bd8c401, 0xbd904010bd504010b4d04010bc90401, 0xaa4e5010a24e50109a4e5010bd64401, 0xbc8e5010ac8e5010ba4e5010b24e501, 0x9c525010bd8e5010bd4e5010b4ce501, 0xa4925010b4525010ac525010a452501, 0xbd525010b4d25010bc925010ac92501, 0xaca25010a4a250109ca25010bd92501, 0xa25060109a506010bd645010b4e2501, 0xa4506010ba506010b2506010aa50601, 0xb4d06010ac906010a49060109c90601, 0xa45260109c526010bd906010bd50601, 0xbc926010ac926010a4926010b452601, 0x9ca26010bd926010bd526010b4d2601, 0xbd646010b4e26010aca26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xac907010a49070109c907010ba50701, 0xbd907010bd507010b4d07010bc90701, 0x9c927010b4527010a45270109c52701, 0xb4d27010bc927010ac927010a492701, 0xa4a270109ca27010bd927010bd52701, 0xa4528010bd647010b4e27010aca2701, 0xb4d28010ac928010a49280109c92801, 0xa4a280109ca28010bd928010bd52801, 0x9ca29010bd648010b4e28010aca2801, 0xbd649010b4e29010aca29010a4a2901, 0x7a883110728831106a8831106288311, 0x7ac8311072c8311062c831108288311, 0x728a31106a8a3110628a311082c8311, 0x62ca3110a28a3110828a31107a8a311, 0x8314311082ca31107aca311072ca311, 0xa3543110a31431109b1431108b14311, 0xa4143110a3d43110a39431107b94311, 0xa3d63110a3963110a3563110a316311, 0x7b14411062cc41107a8c4110a416311, 0x73544110ab144110a31441108314411, 0xa4144110a3d44110a3944110a354411, 0xa3564110a3164110831641107b16411, 0xabd84110a4164110a3d64110a396411, 0xa31451108b14511083145110ac18411, 0x831651107b165110a4145110a3d4511, 0xa4165110a3d65110a31651109b16511, 0x9b1461108b146110abdc5110abd8511, 0x9b166110a4146110a3d46110a314611, 0x8354419073544190a3d66110a316611, 0xa31641909316419083164190a354419, 0xbb9a4190bc184190a35641908356419, 0x9b145190728e5190bbdc4190bc1a419, 0xabd45190a3d45190ab145190a314519, 0x73547190a3147190abd85190a414519, 0xa4147190a3d47190a3947190a354719, 0x73566210bb9a7190a3d67190a316719, 0xa3548210ab148210a3148210b356621, 0x83568210a3168210a4148210a3d4821, 0xac188210a3d68210a3968210a356821, 0x7b1672909b14729062d272906292729, 0x9b1492907b967290835672909b16729, 0x9b169290831692907b169290a314929, 0x62d28310a3d69290a3969290a316929, 0x9b1683109b14831082d283107ad2831, 0x9bd493109bd683109b568310b316831, 0x72928390629283907b969310b316931, 0xb314839082d2839062d283908292839, 0xa3549390b3149390a3149390b316839, 0xa3169390a4149390a3949390b354939, 0xa31494107b149410a3d69390b316939, 0xa3169410a4149410a3d49410a394941, 0xa3d69410a3969410a35694108356941, 0x5a902000529020004a9020003a902, 0x4b1020003b1020006a90200062902, 0x6b102000631020005b10200053102, 0x639020005b902000539020004b902, 0x3a1820006e1020006d90200064902, 0x621820005a182000521820004a182, 0x5b182000531820004b1820006a182, 0x539820004b9820006b18200063182, 0x6e18200064982000639820005b982, 0x62a020005aa0200052a020004aa02, 0x6da0200064a0200053a020006aa02, 0x6e2820006da8200064a820006e202, 0x4c3820006e3020006db0200064b02, 0x3a90a00064b820005c38200054382, 0x5a90a0005290a0004a90a0004290a, 0x4b10a0004310a0006a90a0006290a, 0x6b10a0006310a0005b10a0005310a, 0x4c10a0006390a0005390a0004b90a, 0x6d90a0006490a0005c10a0005410a, 0x5a18a0005218a0004a18a0006e10a, 0x5318a0004b18a0006a18a0006218a, 0x4c18a0006b18a0006318a0005b18a, 0x6e18a0006d98a0006498a0005418a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x6da0a00064a0a0005420a0006aa0a, 0x64a8a0005c28a0005428a0006e20a, 0x64b0a0005430a0006e28a0006da8a, 0x5438a0004c38a0006e30a0006db0a, 0x5ba920004ba920006dc0a0005c38a, 0x6da920006c2920005c2920004c292, 0x4c3120005bb120004bb120006e292, 0x6db1200064b120006c3120005c312, 0x5c392000543920004c3920006e312, 0x5c21a0004c21a0006dc1200064b92, 0x4c31a0006e21a0006da1a0006c21a, 0x6e31a0006db1a0006c31a0005c31a, 0x64b9a0005c39a0005439a0004c39a, 0x6e2a20006daa20005c2a20006dc1a, 0x64ba20005c3a2000543a20004c3a2, 0x5c3aa000543aa0004c3aa0006dc22, 0x543b20004c3b20006dc2a00064baa, 0x40006dc3200064bb20005c3b2, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0x124000001140000009400000084, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x59400000584000005740000056c, 0x5d4000005bc000005a40000059c, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x71c000006fc000006e4000006d4, 0x784000007740000073c0000072c, 0x7bc000007ac000007a400000794, 0x8b4000008a40000089c00000894, 0x9c4000009b4000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa4400000a2c00000a1c00000a0c, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0xf3400000f1c00000f0400000efc, 0xf9c00000f7c00000f6400000f4c, 0xfd400000fcc00000fbc00000fac, 0x10240000101400000ffc00000ff4, 0x105c00001054000010440000102c, 0x10940000108c0000108400001074, 0x1104000010b4000010ac000010a4, 0x112c00001124000011140000110c, 0x1164000011540000113c00001134, 0x118c00001184000011740000116c, 0x11c4000011b40000119c00001194, 0x124c000012340000121c00001214, 0x12b40000129c0000127c00001264, 0x143c0000143400001324000012bc, 0x1494000014840000146c00001454, 0x14e4000014cc000014b40000149c, 0x15540000154c00001544000014f4, 0x15840000157c000015640000155c, 0x15ac000015a4000015940000158c, 0x15e4000015c4000015bc000015b4, 0x165c0000165400001604000015f4, 0x16bc000016a40000168c00001674, 0x171c00001704000016ec000016d4, 0x176c000017640000174400001734, 0x17ac0000179c0000178400001774, 0x17e4000017cc000017c4000017b4, 0x182400001814000017fc000017ec, 0x187c00001854000018440000182c, 0x18c4000018bc000018ac00001894, 0x1984000018ec000018e4000018d4, 0x19ac000019a4000019940000198c, 0x19e4000019d4000019bc000019b4, 0x1a0c00001a04000019f4000019ec, 0x1a3400001a2400001a1c00001a14, 0x1a6c00001a5400001a4400001a3c, 0x1f1400001ef400001edc00001a74, 0x1f3400001f2c00001f2400001f1c, 0x2424000023140000210c000020fc, 0x2454000024440000243c0000242c]
private def c_0_0 : List Nat := [0x76f068003df7a0eb209c19780ec901413000f01dd20d832000f538c724808f03d382600201c9d8090460900082304a099fb822000ef1e77310100041983506d03c0300100a01c043df008004ae96003e5880f001275ca52d, 0x70684697800704e2106a027db4b8001db3ab04e0d1d7a35421db509a3106e85d1696345294512a54001da50fa50001da50e962002953f1836001f7bf07e2769f88007694a5db000a50ed1da000768ed5db1d7768000eb9d9, 0xa5ee6cf1530000e25c1a0ca5e001d33963ef4a8003df7a14a9f252f826762971ea788f31011e073504c0052a7e402609c1a3af46a84d18a1745a58d14a5144a098003a14b8f552fa5e000edbbe788f31011e03dee68e8389, 0x704ee8e8413000f41efc13a6276df25323a0e55d29f57c8002955323daf11e62053c4e6e99000712e0d07a057db4c8003dd79c7d6988007bef4209d2a410f90edd303d0e25c1a0041ef4de11e0826002953ba832f01e1200, 0xa634aa9b1f5774fa0f42157074d8003d37b4800feb9ba6c00109a157d14d4003d379cf69003897367a0f1bcba68001f21da3b874dcbba7a64f4ded1fa7d0ef5069e57154cc001d33b4770fac137d0780fd38a7ac84a99000, 0x82f4dcf43897068010a3ec7d08429b000410ee9e01f6401029cd9fba6e0029aba67074d9e9bce7b4800f439b79678e9b000a6ae0dd35367c67b1e5bc33be811cdd360014d90440a3f8e6d003c07d87a1023837c08569b000, 0x72cf69ed00041281df1d33000f90ee1daa66fa1f2000a68e99cb3da7d00029b3ba7d07e1ed3d63be841c4bda0007d1e9bdaa5e78cfc3bda6c0029a5367c6f769ba04712e6cf61df7974d0003c37d87b297d370014d29b208, 0x7c8f68ee534a6c0029a3a670681cf5bce778f0a0ca033bee6e9a000a68e6dcb20340ef09eabdd79c781063c0a680029a536774f0109a01a5eef1ea9e2a680029a1e9778f0907a01712f4cefd36000f75e71f4a6800299ba6, 0xa734e9c4d3ba54f6cfc9e477d4e0003e97787e4f13dba7600107be94227e5ebd3a000e59e13d57db4a8f13e97128469c800a6e825d439842a7e1f4b9b42280df6d38000e99c1a093d6ea1cc3bc78484901b8b73678e9b800, 0xa76001d2b953ecf6deb9e041ce229d8007c94d8ed9da7e54e29e53b74ce0d049eb7caf30f6d36000fca9c53ca76825f03d142a7e1f4b9b42280df6d3b000e5a9cd3a7134ee952157b6fa8fcd3b000ed0e7d3c0014de9c396, 0xa5ce55d29f57aaf6d069e17114b80052e3d54b8005363a0768edbe4a774f9cd201784fb4f4a0e8274f8001db3b54d8e853b7c94f6099e97987a8f0bd2a7c0029d9f67b6f5cfaa0e778e20f4d3d000e55d2d3b3ecef1ed9f5, 0x7c2f4a9dd3e3d2785e13d34034b8003ba781065073eda7c0029b1d07e4024061d476f42685cb1a5144a8a516a31469f23e97794ecf4bba780e469e9da3cae8e9e80072ee71009da0014d8ed9da3a14f9f0bbe7d34b8e8000, 0x3c0e84001d07c8f4de7201a7a001c338c4154ec004d27034b8004ef70ee1c0050876d4260dd0ba512c4060003a14d9f9009018752975103b075e9400596342685809000741f253da5cf31df53ba7c7a697000a7a741f252e, 0xa3a0328e512a374528c516004000e8536a2075c06387a5d4edd0baf414e79d953d3ec78609ba10007428800c70f4ba9dd2da6c75dd0ba93fce79d9419a7a785d08003a14400652e70f4d8eba0a73cec8f94ac7434f60cb8f, 0x474ce83e4714e70f49e079c0240053600474cee1d07c8f2c03b8a7387b8f2bd100e000011dc3a0f2de05363a6f920ca01708f8cf70070007429b0093aae840141aa340328c512a2d45001000a6c024eaba13a001c011d4, 0x12e15c5a103a0000013bb012000013c100e001f25363a0008ee1d301201dc23a17d883500bdd004000015360134f4e98077094c8ee1d5424f81d080072ee71031d5000024038023b8741f21e97c6818f73c300e00003d36, 0xa2600288511a2744400002a2b454003c47d904c0020a3fcf85f6000a5ae1debbd23fcf9000508a1342df180093b4b407509a160380052e77142685bb80012b2634d29de74dd08003a6f85e91f23a6000ff1e678874c00007, 0x41eebd051f973d4d8003b2738828fbbafa6c0028ebb2414815d4d3200083d01ba7a3a001c3d2da5d44e8b53b7647928dd1c3da80dd63ac000009e7d1c001460039e4a36000013d4a30001ccb9e3fd4580052ea5a7f9053a9, 0x13502a0d410007a68e51d738781cab9a401504005417387dcfdba772a7a4f480042c83dcd3a73e87a5d2d41000e29c253fa80000013bb78283e9f800a2a762889d7018e1e973ac01201e9ed3e00000a9b53d0014c9e7d36, 0x3dee3e0d38195d2c1ca3a096477e59cbc96b2ee5bcba72800202390a8e001da54639f011c2b8b41673c005453bc79de8d46000ef5e1a0ba8a001c43824195100000278cf18001e43db472a18003e0e3a9f41aa8350800007, 0x93b27a4fca194529252ca79532b8eb3cca77521cb1e8956f3aa49d272800255b95a92000f81ef798ef0efd483a476dcd3954027a1e83de3ef520001df3deef2583d33d0805d33d03ef520004ab79d2c00038a78475a57000, 0x3daea5cc9f2728001c0b8771e7c655b8e3a8761ddbcfa64e50003b439f06e94d47702e1ea3394956e38ec9d471eeee9b1d83d2f3e8eb9c3c0e69caa003d2001c4bc13a92ac003b439f06e94d47702e1ea31ef3e0e3e0d394, 0x7774d8f4800768e520dd2971b015c0b87834759c73f23e32b9de4193a476e9dd323c8f79d539e42b520ed8004147fa0c5480014ecf21ed7334c8003b48374a5c6c05702e1dca41a3ace39d039b72cfc8f8cae42cf00e953b, 0x706000ffa0b750f81ca4ab3bee6dea1d474c0010620074cf78ea3940013fdc43c0702e51051fe752f84e9381000e79eb9d2728000ee9f270cef8e9381000ed0e7c1ba52e1ea3381a8e7a602b8d3ce76dc79f1956e38ea1d8, 0x752e18f33a60013ba5e4d1706e0c004b49b6e99c1a1741c809d51f373af5a559df736f50ea383001060f3b8577afe4f8389782751d5000706e75eb4103f8e51cdbd43a8e0c004b49b67ccef38577b004f84ab418e0ddd9d4, 0x832f05ef9dc3b80010b20d402f05f91fe3cc821ef2147f07c600bf9416f04003f282efc8002147e4f79f900079e81df93f2000828f940a3fb02e081ff7e4001cdbcf400f3c001da3acf41eaa01776001d320a3e4e79d5000, 0x9f129e67cea9753ea54cd09d72ee7dcec9fb3b67f3817067720238571682ce78003b8e0aa49d43b8001ca3bb956e26571e2736f50ea1d400080506ba77be759c48009a531a561d3754760e93ba960e51c4b9b77678a57201, 0xa012b680cc99ad2be814ca9af2ca824cb9b52ce82ccc9b72d0e79cf000ed2a31cf8374a5c39e995931a644d29a739256cf093d27e64cd69cb2be794a199535e734b29e728a65cda9cf2ce7aca499b3a25acf794b33a74cb7, 0x769434f4800743009dc00e7c6e1df2413a84e34f4d3e740770f200e000e85dc49e93e7a6501e9000e85dc3ec826f5e8d9f27c350de31e9a4d426859e900100804bc6a894969f1dc3d2000e7b8e3b80029752d70f2b2644d3, 0x3d2e86011e4a87471f09ec3e4eee08d3c3bce61e08007a4f95cd9ec7760028e3943f2e6c000027bce500000e3d32c6943a1804e1e96d2e82750a02b8da7d446881dc7027c5c1b8fa34745c4800005465c180000545dc0800, 0x3aa7b8fbba7956000fe9f872eea0f74ab000fc9ced1d3cae720c000420811d43f20007468d3e4000fb9f52107c6000071e974300a08bd43bc8420a1fca38811f0398a78f78003c63bce75eb53c7a8001c5bc3a78f180000e, 0x7148628c1fc3f6f70ead3c7312d4003a180a01e583de7af2d000007012e850ba117f4f84ff4b0000e860280e3d32c6944137d8f5e8dbc10135129f511a20e05c1bde3e4f8e9e3e4a81061e080083147255c180012adceb98, 0x96e000f69fe7892d4003d17314f25a000743014071e98053d279bc19e33ca089de968e50049ec7a2e629e3c1000e867a4f37833c679405805044ef41401c7a5ea4b43e32d5fda18a307f0fa1fb7b6ee9c11d1968000071e9, 0x80af05f9cb501201e58213429511f4bf47c72ee0c53c782001d0bc19a9355f9c0501c7a658d283e2fd109b943d92d0f1d1896af49f0be53ed4f1d41fa96f4fa5d4bb714e5d01cb5001440e8cbb0014e1e84ba000e21caa00, 0x978e50049f0788ef9e6bbb3d88165a5183c73200021342b085f53bd7bd460039f93c6f725e000422f5def1f27bc001c23a73de02403be93dd2d1f01e5960e7101cb5001471ca1f8960001debc3420fa40000e3d32c6943a1, 0x9572ac004c9830741c29ef42ae12558008312ae0c000957501c21e33eee61ce9d59560028c51ca3b061c5418000e50049ef714e12649ec9952d1d45183f480dcbcc9000025ca1ec3c72d265000716e15094c9000038f4cb5, 0x976e8dd71f4998001c4cab9927c1e23be7988468c1df3c6e8e65800716741c29ef3e0841e65183be7e1d1cc90014f806006a20738e8bcc798000e750839c000034c800c00288d10a2ae04043833a346a6400001c7a66453c, 0x99b339fa21342b08665800782f7a503be7d8785ebcce001335d42157792edd5b9a401334001e741301e0ea0899a002658077132ae6480e3d32c6943a1805330ef1fd3f1055d41f93f879ddf3e180e7aa6600073a861083c2, 0x956f49eb9ea40a7f9e739599a7469f53999c0010ba1884d334001ef00f3325580e3d32c6941e03c2f49ebbdb3d48165dba5a387d1ed800788ef908ccc000e25e0cab992038f4cb1a50e86014cb00f3328e3f27a90464f49f, 0x7a4001e0cab713326659ef00ef6e674cf7dafc9ce9e5974e55cd200974000071e99634a29f4bb9752e8004cc957471cdbe13d4f39ca9d1a74fb5f68007832ac071e99634a108a177c2e69029fea7d2ee66d3999e002663c1, 0x3bef6c004ba978e85edbf47d3331ef1e17c2f8df53dc40b2c1ed80001c7a658d289560365db940127a0f8395788ef9e69df77746102cba0000080680d000f0655b89974e50049e83de7c1e23be798e55d29df3ed461e9205, 0x766001ca39b420ec1f50009def79e9521020f84003a101c7a658d287134228f51fa40f0655bd2a780365dcba7b6e55cd3bb00f33e672007daf780000e3d32c6944ab01b2ededb9a72a7c1e23be79a809ddbbb000f6e8c007, 0x7d5321d2399963460039e37dae4cf84ba000ecdc8b8842f461f69e3748fb4003b340ae52582117612c400387019321d9bed42f099f520440aeb5f5000a3001e8d9fc726e8cf1bed000e31cf3b3a36fa9023a875a840f6809, 0xa550990242600080a649f0012815cf1e1734e55001ea7368440020242e845cd1ea752e95029f4a38814003a970c7a8f50009dee19c621199a025fd9ef9920028c0073be7c1cd39570ce30f4202736e650100070e031f09ce, 0x9947c5e8bd67f679d034039ab352504268287ecfa1d57a0e0a5d9d500127a4fc26000e1c06211a7d44288b81706f92130073e07bdc9211000e1ddb41b9754f10880ca214fa88b81706f925acc93e00269fa15764e71f0217, 0x12b2634d23a6ea8e73b20007569da110013bdc39d539cf7a90810a47490ea800974e1c064ef423015fd1d542e859fdbb23e276404cbba88f9288b83702754003c07754be5d8009df015c3bb68372ea9e00c805460039e3, 0x82203e0120a80932dd838b3e002403a107600025641101f0160220a806ea4ff4cb000738e93b79920024ecc6a5a03e0141280a740f821139cf125d4ba000755fdcba000fe9e949d82403e029d04147c1df3fb000ec8e7bfa, 0x766ec20fc2070d075d6b9b41332c001d53fd080001d5a2d07c001d53f2ec0003b03fce65d6ba941534a024d480535a6c4da9b907e0ea09a38e50fc9f900079e6f41e83e001c2b8b4170780041e83f08109c0400100e4ecc6, 0x1201df4cd10000269f4cb99f34000007a8351267800974eb5d84cd0007665d3ad76132c00515a7cec1db80c76000288d12a28ec0004cb7a5325d9bb0841335c9bad99c79e013ad000755d94ce00075689ccd00100de94c9, 0x3d0e55d29df3eb461e82039c80000100b016000f79f180b378001d574d3700052da5d4ee8b4dc74cea5c71e43db471d3000a5b45a9739b3e52b1d038ea65370004d03a13466c53c9b60020dbc976c7726c000004f25e4800, 0xe0aa21f4a313ac004d298d3be563aa742e21e01d29d4001e43c99d13a4001f03df01a740003aafea73800a7906ddb4dc3d203a6dcde80ae3e72ce60007be9e1d695c02dde1d29c9472951df7a0e69caa019ca000f7bbc, 0x7294f0f480e836eda734dc3e27b0edb8f00339ce94e93b6002731f1a7906ddb4dc3d2038eb4e579476e739db00136e9e41b3d2ed8074dc9cd39e744e99d474800b823ac751e53959d6e52761eb3eaf4273000778f7cf5cec, 0x9d0e0a7520d714e72789f596f3e00038474e7ae7a0009974fa774e79d1511c14eaa3084cfa38472b3c4ed4ee001460039e29e200266ccba7d3b5db41ba79379c538497884d079ce70480a770009974f9c7b8d3df3b400009, 0x9fc000059db0014f0edc1b3d2ed8074fd9cd3626e1f101739e74bca3a47580080b0014f0edcfd9b1398f8c1b76d370f480e71e75a7280b71a748058009dd3427e800a7906ddb0093b73e276ce73b600265cee7293d29f402, 0xa12fa2858003aaeaa848000133fe6f3a199d4267f80075941673cf87b4fa28480039c74800be8000f69f43da001379c7d05000e5004cf49fce29093c37ad3fe7f800960e12a038a3f478dcbd184073fc00009728f81de9ec, 0x9fb371ed50ba1b44803c0393b44e868009ff2f10acbc0013fa7ea13a6b2f210be89b9436894ce00f00e4ed139780020141101f44e02bbb3e073908d13000778f3bd1a260020fd0d42346e890003ab4f68680095931a693a1, 0xe30a0004288848650c8007e70725e0003b6f6a0e000997335f43f300076dd7be80013fe7ebdaa172f1c23a79bcebe68cd87d07ba5abd17c0f95e0cb0411071d78009793fe7ebdaa17371db41ba1b2d5d7bf3428ebc004ff, 0x64ace7e80043310e428bd1b29f9210004330cd3221f4802f53f0821b2b516b8384820012024148417d200000c3196142278849692c0258d6000590b44c9108002198cb116224768cd0a633c778551a46cc2b8d419635a97, 0xa240001902e5a14340021904b1ac65a410c290010cfd58f3fd3f2b157e2f4388385a51894b1238c2559198650c08fa8580043232d2002158e9046cc8692122248c8991522e4648d070a596b956104375172491a53fc0002e, 0x54c19c6f2688d60010c8618d632d20a4248142d285121b321a4848892322438c8a57122c1902e918b4e469270708d56b8bd1047314125e55c64520800432909200614fcac5610bd0e20f11a94a4f7435691230ea93519822, 0x17b10d19a352903053da760780f491ace520000128264c0a3c0028e51ea40a428e00086430a51448958658260c0b1232c764800856325a19d1dd1621a1b25494b83355c0f153c6b5248888a0685591ac002ae29446d2722e, 0x8acafc002194831ac5ec4388911465a404c0085638259fa1851aab157e0e14b15645c3494822a47d2345924e23449862268520001248c019a9364680043287547c4388890222a9004232d30290000864300615893f465a51, 0x59c0cd4822e2e24588da684589586d923598afc0010f1809a10d22c0cea4000241520904002198d62f54744343f1112044519698010a5d8b5165480d9920afe48a9000086621a1f889116284518a511a244538931622ac57, 0x482879478604961a8592204345208b27b078afc194fd4d00846da5054a46c168008cb1ee4282d0400dd588200009050f28f0c092c30a8e8868d519a402909ed2703c57e0ca7ea908aa9e62a80017c331284550000f430296, 0x4d60cd5703c07b15a2b0004401a11d22c57e9a0b8aa754a44ce5a8c8ac000618db516afc002924ac2f81b8004801850e22e8aa9050f28f0c00b527118290529102560d08e9161134d60cd5726807836d4582d0001850e22e, 0x2a49f1160cd4ea0001082e561160002198b88f11d45d4c889c344570008662f45f8ac0010c8614389053cc5543ca3c3024b4800b41bc5649d108594294410aa159134d647c91d0d5a40b4000614388b8301494401a11d113, 0x66ab93403c07b1648991f54f435692d02e2ac091c5854cab22d1cb5163148a27f05a0006915645d1680010f4d0ab92b0c54440dd462731060b9272962331640026b43c0812024b226958628374ea944a72c4043161630e1, 0x4fe8f147c575300bd3f8002de5c555a8f000865692758690d53222786e1d43a4384d69e21c94e570adc692774fe0010cc7a8f320e3e47e9091fe3c4808ed2064127500090430a1e49618147c550409023002d21f15a2ba75, 0x8c11592002d8b88f147a984c889e210698aa0c81726821a99c3a8745a7154000604601a430a318aaa4d338821b8b601c2ce56047c12a3851a938a54550000bc3aa684f043e2a8004331754c0008c11592002d48218686ad2, 0x86a89e1b8748709de1c94e570adc6945a00019438a6b8b20012002d48218430230463154329138690d53222786e1a61c43929c9f8412930ea1d169ab705cae13c0d28aa0010cc388700010cc3786e001208610c08c51827f, 0x4fc0995724e078a9d46919294a69491148d60022cc3486b0de1c4390c289e2145a8ba9ad1803323f1793f02655c9381e2cc51a72ca528c8be0004103d526ab54a2ae2a1178001130d253949a7e105174000754d69e032c34, 0x661d43044c5a08810d44e2463013f27904d13d574580791540021989712c0021988d1180021988b1140024005a90430c608ac9fe2ac578b30d21aa6444f10a1bc3887317c1902e8d69ad69c5d0e89fc0007523f1751845e, 0x8ab1851e28f8c41c62b86046317c1902e4d0b4c8790d18449d24a501660952727f000184302314f117c178c55223008b2678be0013c0614d0a508783c462b381ec5f0008e9199168ae0022c86589312a86ad24d68c03f44b, 0x46a8e05ec2a0008645e8bd00017c30a438aa0010c8cb1960022c8658f68c121860854000100604870a4002198549fc00219852904004334508a00024105a9fe19c5b8f71641680005a90430a404fea390fa3588911623448, 0x2331f8002aa8f31e800433886aa63c4790009053fc2b8b31ed3ac7800008154a1e55400232a42196aa40002d4468a120a7f8528ae152a88b70ad1ea8e2280b4002a8552aa8b7aa80001961542819690a2aa430c08fd1f11b, 0x8a016a234829fe3f06543a8c11fc281969b05ea754fc1c63f971558a748a28052453c93ab89000011442819688d0e82d45a30c702215289ec598d0570978db99156f1fc0028e4682f88a0c32329b1360008568ed1ea34, 0x4ff1f832a434fc3641dc909221c64148da17450c9953322a752f2ad24e0c03a222a2e0013daae24b450000e010a86e85800504adc93c8d000ae14f1542329393d8859040010c8d91b200032c594d69d418a8e5a4b3c90481, 0xe31646ca978fe001142414fe88d0e82d4871fa4048185145c65a2d1868d05ea754fc1c63fc7f00120016a234509053fc7e4870a065d1717aa391a44488d122248d95621c4930315a0b48905170008a2140cb9000b511a41, 0xa340003b1b54aaa706291b2289b43b000240b4d399b7a32001588c31a28853d8df59c481699274aaa3041d1700095239c730008663847000086634c690000806c83b90d21c65a5117a8d1421499000011447f8b71ee42865, 0x1969d622c440ec00010240562a5c6582488b19a3b2c658711233c771982f634c6a8d91ba37c708e51ce8ba2d436554b851959c1d9668e139a9a53d86a2949543b0000ecab8e6a8c18b4694e03045c870350760005c48a26d, 0x99e8ea9551849c62a9ca354680003a1b88ba8e80055a52861a555188b50d86a1640e926a2e22a37133d17000a391a4444d82f861c4545a86c65a51234524932a74e64814e16f0cea99269cd2a0ab93600090008158876, 0x4d89d45ea511960923347658cb0d56c678ee33234c6a8d91ba37c708e51ce8ba21a3a8b48710f1a29c93d9201be72d4b28c22846d368760003328d16f2e0ab15314f074a9d170e1a3a0028d1710d4a712a92024e3153a51a, 0x18aab41da6da2e8d11a91a074a9a8d0004ea44c8fa97a2e0023fa2b04090d5683b05a87487a1b45a88c62d1706ea4946255a3472c408e12e09ed2f2a72a89b4002704f22f9471134a2539632c31989b0000204812003b031, 0x2268b51a0c3a3400016a1d4468a23fa2b04090d20a7f8fc1d93610f18a8b50dd1a0629ae8ea5106ea492a95529d465630d24f820c70a7b52c4668c8002264691a51d0000b50ea238fe8a120a7f4560823f2430ec9b087a2d, 0xa2e8b461a344ea47e8b800062080b896f526a701dd1751c8d05f12018649939d170000b50ea234511fd158204869053fc7e0ed464122604a34695627021e3146922d436b1d2fa7c29e20c70aa752c0ee8a2a52a14640051d, 0xb50ea234509053fc7f45608121c7e0ed4668ba510489b4a72c65863313c90f18a8b50da550d488c0047f4560812182d43a88d142414ff1f83b519a2e9441226b0629b556a790762f81ba8a23636953a6d0000828d26b, 0xa3c000878c545a86d2a86aa32000102401971fc120ce2a48b28b80058cb0c10c7f000aa921a2343d0a50da2145030ca529445e4953c1b624c9d92890d17e09115a7a0740ed4626d0008711706d4560010da2118646517a28, 0x1063868a2b04d800128a404460b68f26c4f243c62a2d436a492a9702aa2c92f021588539542ab2289b00002d17c0dd4714a18b18110a4a4d915a2145c5309b00025148088c16d194f29281b94a4421a85923b4bc53810ac3, 0xca8ee8f9704d80011daab0d846510d1f0000b532226167478002234a345d25a6c4d80012882048088c16a6c048648a923a45853a22c668ecb12220214b519e3ba758d31aa3646e8df1c23947317c9e4878c519a86d2aa7c, 0xca8ee8f9704d80012826c44888c16d1e4821953fa3b856a3d1a29147852013a7c07ca1d4687ea4600219c5b0cb4800022305a081362504ad479208654fe8ee15a8f468a451e14804e9f01f28751a1f9360000400b53651e, 0x8b2a5e140cb1b342e412d591b4501c193322b012f08290400136523a3c88c16a348885288cc4588c8d6244490fca315383ea4a0028f2414fe88c16aa88c28ee15c6251ea3838a3c228a794e834a4600016a6c4494828f523, 0x52e9f91ac4607c32e242a74611288a4818969b919c4c17f13924c4f0eb16167a490000b64122d4d948e8f2404461c62ca9785032c870d9a16b541c2d710492461a7b1a0ae12f48d3234940026ca474792022305b4953a871, 0x3251a51621a5891aa3646e8df1c239473228ab08d8684ab494002494d892e4129206e451374820003148da70904001362498671ee428710fca5d248004d888c16a40a3d48e4122da4b20d3ac8451c8d22207e29430e22a8c, 0x446a9c1c2d8515499258be1c29e69300039a0f91202048094465c7f048338c922c4349ee8a14a4d49547086845d498002414fe925120204a320865c458890ae92a75a4a00124a2404090128a6c44720865c668ff19c120ce, 0xa286486825e0d4000591cc106a95579162a29369900049292e9422404090128a6c4460b41c5294e09e45f0372948854406a1be8b69480005a43c628e14369f0590d24bc09066a1aa520012525518b4a0002494480812026c, 0x4362ca8ca961c29f013a5e0483350d5250000b892a73a3200124a2404090128a6c4460b692d261b292d35d28a52a581706a06e9e487d194369ccdb1b74e4a546e08355b450c9083000a581694a18a49d10a701641a916d32, 0x10600016a494489441003744d1091386a19692e9403700088d2d25904e1a80024944808128a6c4829fc41c8692121e488cb49720a94d285434983552506f0b12442e8650c2188370000812022305aa391a0be29430d3ca35, 0x2d0358844caa883f8830000dc4183700095841c33a3c20c0008306e9592822385032d2127e48036410c9058f244138719fead4170830000dd2b26c4460b51826b04147838c7c9071f6422750fc8d148a8d2908d54603e, 0x17a44d182560009b5552438528990da21451200870c3188a512492559c9d8db25000094465a2404090c122c65870a41ba2f29e20d10a1b21c92532a550fe520612d84f48701d2490000dc3688652aa303c8c24ec8b818249, 0x8b887930c550c09891e23a8c11594c22544e1a1318008aa1811aa3c8ae988002a84808ed479704788e9558660d69690da214824688ca7f4a30acaaa9146c9705f8214ce9f41803e52a984002614c498c5925a00110e2d820, 0x478a3d3621f4c48d6312328ae1c62f83205ca516983c24e9f4128219fa9b000455478a3d31c5c550902304565309691386643a2d155a6a0d21c819079a1a895342d30c047d1c23122c30926a4e0449b00021d45e1990e800, 0x22d0b0004614808ed4786c2e08f11321b44347d1d2418c49fc38c2b5228d85fa67060b4d34a9505c43c1f26c50eb386caa200098e30a404d88ed4786c2e08f11351f4831893f8718569e11b02e068b4d360004c718520455, 0x85c934a915158e085138b404493947a6c46243d3402f064a59692b81c247d3e2832949b00011622e8e2170005451551e28f8c287e2226246b18a22c570e30b03f2b11969b1188c521e8d9340328bf0b00028f5400e54fa84, 0x1681b51aaab22c1a148a4d294089272a2001171542405451551e42c8c11594c25a44e1985a23d5561a51286085c934111522a2939638214d82f541a382949b000240551172164608aca612d06647aaac34aa28aa8f112860, 0x18ab053b0dc8be0013094e8ae0001685f0c098d3624e0722116642e0009ed571244d80011c25646a2f5181134c298c002634d89853080005a9b131aa24868ea1625144945d3180017a45d19c2c0011551e02d0c0891150bd, 0x22e985269130d28d9150c50d08ba418004c717d1823e2368e52b0bd46d17c002638be8911cd202369851748218a9f9192761bb17c0006529d0e61a43543f0e21bc8200098d2b26122687e2223650a1962291b43d15d170d9, 0x2908e5488bd8be00131c834ac98489a1f46c194a522a8be2194b48300098d12239a4052930c5f0caa59138869060001685f0c098c179b72490b8112b655a094c98398be8fd4e26a9068911c86918a9351711685c00131a56, 0x4c21964125a86887d3f07286a20968c374af0e21d43b87836518a3218b17c002564c244d47236241211178c517c9d27f8002364514dc840008c11f23f2368e52b0bd46d20c002ad05a98d5b025326abe41a3047c8fe2f91b, 0x1b232d5d5290009d93c0cd19cade9900005a0e4422cca520014aaaf2a233533d260000b52727b1080e56652500117e1702d0be1813187706493a4194a9fe8e68f80085c0b42f8604c60bc112ad07317c194839fe8911cd20, 0xda2054ad38000b31585261b89d9338d2a648c29b152042b1e9300047295930a362274d8000bd47208563ac41974c80002d0be1813182f8bf47e9294885c2d11521c0f02cd26d26a534c870ab0598b38690dc56e99ca9230, 0xa4d4e69d038a80b56a423017a3651228352e32c38a580be002a322450748241261a900012b1134c351800038042af6a00000780e56653a00098e41d36a720013194a290a45222965988ae9324da708a84128d59c49a93000, 0x4809ac108cb5888dc0005f46f17c30a2007947e92d2500091118224a802cd418cb8509629280007808019a4052e9ac1c0d95ab47c0042e04aa062f80004a64941c2e0000b42f86005e91131c2e8bf47d6952529452148d29, 0x46e00146a7da528c11c8d90c20c943a4447ca5a99156a520002f8200670a52026b042365622d719637528a1a1054a40052504b0b96327d50747c65a30a4c00214a39a4a0002fa374400ca2fd25560a2d4688244894410033, 0x17c16a56a8d15530a4343e8d51986506445d160c01828ad0f29c0666d53bd2900017c16a374ad15521832a4c0ce8face4d63645ea8746e0012b2304c68f85ea33182459165260000b51bd250c349a9483ca3e9ed31948, 0x481529342ca2a08e9160c0522882a591344e1d01726b5a447e170004829fe159134ea9ac8fd4b000958191b5570b481991f4608790fa610cb5280029555e54466a2ca7400115a775386d69c8004c287e2206588a9462bd32, 0x5e0011bd29a4a0c819a780409003085f05a09a2bc7f58854810a2c4fa0f01c53921a3846682f4f80bc000615acb606cc2e0c00891821e55c9b29007e0640bd4aaaf44e1b4a8a9c05e00030ad65b03669d26c04a64a17256, 0xa409869906590552112a7e04a2085986952693890a8b0795001780046f4a69285f05a0812026105f45d28a834fc194128d907a896a02d71040bc0002d46f4a4105324c2902928320c217c17a515061941282144ab122d45d, 0xa520bc2f82d4c315e4147f448648a9033a2eb1116278a734a0108c519aac13e08619a0022dc6529c8dc005290be0b528a7ea409022aa614874c83283244a20834a938b43656bad40701a40005f05a8de94d250c20bd12244, 0xd20b41e51f0714996aa7e1b30b8000cd0d20bc2f82d46e1841924448032e3f9925880855803ca3e9ed3194a46e002328201968c12200085290d184651968dc000694609ac198cd00017c34a37480335218690000c830869, 0x4343012600017a8d11994946e0001c2d55ac734348004840bd3f2b117a4991a05f00088c17877436884621254720c80002d0be0bc348cd46e909202430650b958296042b1cab2ac2281992602f00017d1b8cd48490e2aa40]
private def c_0_1 : List Nat := [0x2950b8002424800bd1ba514fd42c6cad55ac0e16b00005e9091ba7e1b29441bad64c2b5c3288244ab58002424800bd2607736e0b90da2144cb4d688c40e29456b000560a5810ac704e64cab22b5581992e25d1682cd11220, 0xbd10a7b0eeac01099358f1740002104eb1e170000be909200d90d2b5ce62d60760be170bd06e9451c45d4429ec3bab004264d63ad6000900179248b4a583b82e44cb4d688718ba001158c245a86c35c5a0008d143a35, 0x5ae0ec19296560374e602f47294632a2d4708853d8783263415ba7636b1940002f29547d1c2824ec0e8ab1b552a8e0001191868b68f80023255110a7b10b1940005f1b2909200695ae7316b42e4faac092a858ba2f41bad6, 0x8cab591182fa529469c87f4b524438ab84860ec6e8824729151c0da45e8e0000d9a16b569c8004862f51a2362925294223550c0ea94800484b592185f1b20bd6b83b064a5a328bd4688d86211945b194002d60be909218d9, 0x4715011b42b0caa79411242911695ba7a0468e0002420be366484655ac88c17d294a34e43fa5a9221c521a823265595629d29e6d52e2ad16808d11282000ae120a7f4a31f8a5065524a094f156228ab2a000048417c6cc90, 0x98e41a380000c82f9b50011956b22305e17d210d9a529469c87f4b49053fc909221c685ab84708853da853270ad5b86536aa7835a2d21c3413b05f0009082f8d99211956b22305f4a528d390fe96a488715709053fa43, 0x478a3d36800920a814a02f44c86d10c918b23449285f4a000111aaa4869b52822417b11222c46197120daa9455c8a22a8225448e131a2a8925c06ca425041e67fa42000a715b154504001589234f493440874582a54a9a42, 0x59089817a50000a8117a3d9fea80004ff4369b50fa8286f0e21cc3a8773fc002431a030d10a850449b5632828770de1d4389fe001219542e246510a858aa08936a3c58ca0a1dc378750e1500008690d54100005f15615294, 0x4893533868900002a00724ca2d12d429436886400c451a95090548000901148204520011183705c95920540000a346c83b5af3fc000d9a167327fc555a8b5d3183c0ff20d2d2610cb20c0003da173fc004904a0a821e491, 0x1028795682048115c1726b4860c52d8001690a510a1b04090c432950da8bc6d10f186b613ba360760c6a42ad4a2092a500017b52ea4000a801c9328b44520ba14a21436081218794b55224010e188219462cd4fca54a4031, 0x16887924020198900174294868bd0da2106253c36aac4d237886a672e0a509312551a9441d82455a96c005400e4969328794520ba40248a942d214a2143630d3ea5b199530005400e49943c8b44b8974c999258aabd2d8cb, 0x4520b9328791690a50da21a988bc36a954d23792d925232a512d800a801c9328b44520ba14a1b0f35311786d52a9a46f25a900922a522104090d3ea364b752135a8d4a20ec1228b55a4854a2ae2aa96c0025ba801c932879, 0x4700ca2aa94a521ae3e2210640001b9192e2a0d5615429f1f23e00057aaba3285f0fe1dd2e47c0015003925a8f71f12047d05c9d5472362411ec00065a409852d800a801c92d22905c96d12256a90a391b120452002a0072, 0x650a694c8385032e3ea940d71f110c7d0015003925a45296e3d8714d6a5c6cc854800b819429a530a0659b70eea755ba212ac49541c7d0000ec6e882434374005400e496914a5b8f61c535a971b32152002e9070a065a3f, 0x4a66c9b480031c729b4a53000ed0ca995000ed0dc9b9000ed0b9973001500390b44b48a52dc7b0e29ad4b8d90643756bc85906b552002e0eea5035a2f1b491c900c54a6480005400e496914a5b8f61c535a971b32152002e, 0x9013a8e7d2c7fa76473a182186cda354c000ef5e1b69a58849c23a740c7ade8cb0a58001c539c84e7890bd18a58000ca9b92e7421db41ba5709212c059deeca40000380680bf36784a0029640284800211c2484a85a11800, 0x22c5689d6522740021920e41c002191d03a0005400e496914a5b8f61c535a971b20c86ead790b20d6aa4005d0a694c2819643d0d9205061dd5719358e5ccca9b9786da5168b31b49145a24f180934a82931c2abcf8405, 0xa9d09dc552e41476473bf820c6c1a2d4f000654dc973a10eda0dd3c786f350c36939d002118fba9c0029f3da3a4e99c65081f7534000fba767fa6900f93a3ec00399752275054ac01e3ec000e820e2747d89d0008647d8fb, 0xa2c73a9720a800430d9b463ee000f7b843bee55cd1e83b4e50fb9da001346a65400e496914a5b8f61c535a971b20c86ead790b20d6aa4005d0a694c2819643d0d9205061dd5719358e5ccca9b9786da611bbd1c2abdf4a18, 0x5aa90017429a530a06590f4364814187755c64d6397332a6e5e1b698468b4598da48a2d1278c049a541498e155f532033cda9b53e8c1f780b200e7d16000f35e1bbd21e77ced39a72a764739e87292c10abe9828fe24eb9b, 0x372655168b31b49145a24f180934a82931c2abd21bc36d308e68d163df015e5ba19d411475d2c3b239ea6427430430d9b469a200083a170b8c2ea6000004c2d858009a35003925a45296e3d8714d6a5c6c8321bab5e42c83, 0x9df34a634ac84d45a8c0073c67c5e8c063cc776a69ab30eda0d5800372715b436800102651d4d00128a50d160015003925a45296e3d8714d70a065a971b321641a4005c0ca1490f4361dd57529240a0cc9ac72e6b546ead7, 0x81ef09c53fd6d0765b4bda7ac3acce1aa1fcd24d5000004d25a480081e7f605c103feda0002191e23c4005400e496914a5b8f61c535a971b20c86ead790b20d6aa4005d0a694c281964814187755c64d6397337265612c02, 0xa9e002a00724b48a52dc7b0e29ad4b8d90643756bc85906b552002e8534a6140cb21e86c902830eeab8c9ac72e66e4cacd184b00a564063bb3be694c684d458f354d356e85168b31b49145a24f180934a82931c2abd0b217, 0x487018789aa9d53a025bb17b411475b071d60000130760e0029f00900f504ecc1a3a1421db41ba57090e01a02fd53dd73b1001541cd3b1420ea1d72043e9471d700042e831d9bae39c841f75500005e2a7d4f0006f0cdb6a, 0x55e698f8ad558e5ccdc99584b00a694c69df2b1d53a1762f69a11d21cf504d3000a801c92d2294b71ec38a6b52e364190dd5af21641ad54800ba14d2985032c87a1b240a0c3baae326b1cb99b932b34612c0274236859a45, 0xa524814199358e5cd6a8dd5ae6e4cacd184b00a564c69a53bdd0baa3563acf880934d3aaa220c3a4ee8758009a23ac7bd400e496914a5b8f61c535a971b20c86ead71c321641a4005d0a487a1b0eeaba94c2819648141993, 0x800ef5f4a0a354fe0d58003262b0c633b354002a00724b48a52dc7b0e29ad4b8d90643756bc85906b552002e1681dd4a06b45e36875a4734c002a00724b48a52dc7b0e29ae140cb52e36642c834800b81942921e86c3baae, 0x39ee3a029ab3e07bdc788a9a2dccc842795c829debf842a6a8d580031c729b9b73000229e1c013ac829de3f942a6aa68800a5ce1dc74053e07bdc788a356641e1c013ac829de3f941e6a8d5800326860c80b1678640004ae, 0x39c690f88f58374ae121c02fd53ea8bc4698d30003d77dd46c85b4c00043cdba1836842da610b00085d0751877c78cf23dcaa2000ca9b90fe64d2e1734b53a0f79f084b538d59cf3b2e3ea8000a5ce1cca87f326970b9c25, 0x72b524744a91ed29e8c1fc3f705651ca494a6d0000f69d0025e4be9a783d8001731ec860da25384eff10b8f60010092d3c37ff4f10bbf1793004458f612ac9c7b000a2ad31f6d113ae03002805000761dbb91710e0a843b6, 0x30c000c98a130cce4c30001ca6d072800a2a6d004807a88762889d7018e1e9753d3680006d10f36e014ca9d9900e1e96d2e758761c438271b2b0e7ba193d27e50ca2368690f88f56866d0001953725ce9653c3a8fc5dfbb9, 0x2e08eb1d4794e54f11f47a0e50f59d700001e744029594b6973873a675e9e3c3796ff0e908e08a0044519084e41c5685c5c275c000027d675c0042780d2b8c33d6368002694ef98d2b24f49f943288f31dda9b03db4186, 0x71a85d0b4ac39ee8613baa6d23940088a3687c47b3c31d14f0fa0f6000009f81f400100a5652da5ce1ce982f0ee86c8707f48a64d2e1d71ec3d8004029594b6973873a61fcc9a5c2e696a8c0079d075db9bc37ff4f1e41d2, 0x698000038092e66e4cad3c84afa5a600032a6e43f9934b85cd2d40684a6aea72530001fcc9a5c7626e4b9a5a6dccdc4c87c80d538d587c0005fc4c3372fe000ca9b90fe1dcc9a5c2e60bd0d90f1b491ea8480710e1e96d2e, 0x804f26564c69a53bdd0d3c754749ed03f0001fc3b9934b85cc17a1b21e3692390e48a3d804d447635044517f0f8065298995ded32013c97434f01fbda5ea2380c800004bd57a8007680fc1f8003721fcc9a5c356d31db41b, 0xa18760e93b5a20fbe8750f0f800003d1880534a77cc695927a4fca19446e4b99e33e301a8d9e6a9b02cf618738adc81f8003721fc1787743643c6d2473269700cd3e07f54240387356e9a013a13a4f6a74d3c0320029f34c, 0x1f6238001b90fe0bc3ba1b21e3692390e48a64d2e4801ca6ac1f83f00100a564c69a53bce9baa39c6e43f9934b85cd2d0079d00fceb8e87e21f29e001710f0de588a6e66404704584e2b42e0f607e000012f91ec000e750a, 0x1bab5e94a43906b56140cb1b43ac61a4548ea0c3c8d053aadd5706803299d3d12107e0003f82f0ee86c878da48e0668c00707f3a0f808ea7c764ed0190001fcc9a5c372654b9c254b46ae843b68374f1e1bcd6e673a11b8c, 0x240a0cc9ac71bab5d6ac2539f01447000a801c92d2294b71ec38a6b52e36642a4005c0ca14d299070a0659a64420fd17c7c5286dc92a9d56ea0cab03f0015003925a45296e3d8714d6a5c6cc854800b81942934c86c87221, 0x4800b8194294361dd57529240a0cc9ac71bab5d21ad511d009dfce97933a9b4845a98396034013e2238004027e2968f480e1163a07889564e394005400e496914a5b8f61c535c28196a5c6cc859061dd5724005c0ca14d29, 0x24091d4190f1a4b1cb988e1ca73ea153b1d67bdc79d99ca0fc005400e496914a5b8f61c535a971b20c86ead790b20d6a9dc7623ac004e8792394005400e496914a5b8f61c535bf13d20387441b76ce1e140cb52e36642c83, 0x45e36a14d294870a06583f4368848710f18691523a830f23414eab755c1a00ca674f44840c80007f4f20dbb6a5ce1cf480ea801c92d2294b71ec38a6b52e36642c835aa0c86ead73726552002e8fa8bc6d429a530a0658b4, 0x1d14fa135161e22544a80012a2bc838ad64c254004273cc774c354d73ae60ff8af000858c78af678264000b39d05fe03099096bbc4700076e00cba03f0015003925a45296e3d8714d6a5c6c8321bab5e42c835aa9001747d, 0x39f3a407000804eddc853e340770068e52e6e60f39ec2fc618000027c45f8001de3c63acb9800004f64758003805faa78e5000f69db804006744e900d01a00256402822e89c81de15e001d0cd298d3be563aa764edc3e08b, 0x9773a84c89580c7c5e325c01a5e0cd9bc31c6c8e536b01c002a00724529692dc7b0e29ad4b8d90643756bc85906b552002e8fa8bc6d10e48a2ce14d2985032d108c35063412e0198367a5db00e70f4b6970af76e619d51d2, 0xb8f00c380001c066013a19a531a77cac755325d93b7a7c8a6a00724b496e3d8714d6a5c6cc854800b9218328523756bc835ab1f5178da21c91487a4785032c3cab7a522cd108c35063414e8684ceab890a7a0862241f88e, 0x15f4b8c9bc07a635d94891138c98639ef1eafe1fc98c42acec4880071ccdc638c7000864638c700064c648d73f677c7ec0a00ee75cc0a53128119d0d70014628e3701aee75cc2041ae0010c8c91920002190715afb16e9d2, 0x8052b2634d29dee85d93aa76f4f83e0431120fc474ea1322540742741461c4580e0014e43fa5a15a41d0d90f1b491c87245a16ef9c31ce1d022c6a0e6a5aedc018af3fc10c4497413a2450b85c5e822c003be70c739db9d2, 0x9d0225ca1e87567b10238b112001dbbb6836eb872b85716840448004535003925a4b71ec38a974d60c86e8d990a900174295af20d6ac7d45e3688724516688487a470f2a7434267a530a0658c3506341571214f4adc0ca43, 0x1134f8f7ce8006021c5384a10ed8061ce837440458e570ae2d0900800001cf83be789460ef88b3c6f704708b000e6de8c143d9274f93cd9a53504ecd511c001c9bcd39c749db88b0002268c1df72ae8cf41e3960e1444800, 0x45e368872451670a694c2819688461a831a09715710f48e1e54e8684ce065f5006748e66588070080140200000f460efce83de7c0d0889a7c021e6387a5b4b80680439e2be09b9093d27ce90e5942f625154794601000007, 0x1bab5e42c835aa9001747d45e368872451670a694c2819688461a831a09700cbfa30d421fd9ce3f23ec028000333bdc380439cf79e952102001000387019500392294b496e3d8714d6a5c6c8321bab5e42c835aa9001747d, 0x3e001400019a801c92d2294b71ec38a6b52e364190dd5af21641ad54800ba3ea2f1b50a694c28196439228b344230d418d04b8038023fa00a619d99ce7a4f12094053a07c00200001d500392294b496e3d8714d6a5c6c832, 0x3e2f18c71b2394dac070009d0022031a21e8d08040001e212d7f008000065d9d400e496914a5b8f61c535c28196a5c6cc854800ba3ea2f0643756bc835aa36a148044362d123d29240a0c692c7804618e73d278904a029d0, 0x45e0c86ead7906b546d42900886c5a247a52481418d258e638d91ca6d604000019766015d0cc99d35003925a45296e3d8714d70a065a971b32152002e8fa8bc190dd5af20d6a8da8520110d8b448f4a4902831a4b1e033fe, 0x4b71ec38a974d60c86e8d990a900174290088b641a1b0eeab859ad75ab1f5178da16891d22d2985032c902831a493c6024d2a0a4c70aaf02109d0c1b3214d1808000a801c92d2294b71ec38a6b85032d4b8d990a9001747d, 0x48b4a6140cb240a0c6924f180934a829358e38557819486ecc02cac742ec9fd4c976f3a69f0431c81f0068031d06f0cd97832c022754bb01c774083c673a78e8c08942cf3a079a81f8d2402800004f3c448004535003925a, 0x196a5c6cc854800ba3ea2f0643756bc835aa36a148044362d123d29240a0c692c7033008c33fba10738fc8fb01a00114d400e49692dc7b0e2a5d358321ba36642a4005d0a40222d90686c3baae166b5d6ac7d45e3685a247, 0x5d0a40222d90686c3baae166b5d6ac7d45e3685a24748b4a6140cb240a0c6924f180934a82931c2abc0ca4300a41c06cac98d349d93fa754ede9f0431c800ccb0089d485c2e30400800002d400e496914a5b8f61c535c28, 0x2000117a1d106038002214365206127a4380ec1d2d801a0016aac81b41fd39a5a4ca0152d87153c02000019008e1c063e139cfaa643a47332c68c0073c6fb5c99f000a00114d400e49692dc7b0e2a5d358321ba36642a40, 0x58c330c9a5949f0a13280d01c0003f82085290c1200d108b54070100763653d2ad4f25201890f4f69ad1695501a00214820486090068845b00413d8e14f28706883a45aab4aa83152e040001484f40e90e0c21c28b51786b, 0x4460be2ac294da8e131a1f4c320aa30104628c86281900088d54a514fd20c6cac8528aba1e010540040002a94469f928c8355ca514180e2a834117810000aa521a399ff49511a684361ac5a22f108ab8040d94fc32c122c3, 0x4508c81024344c8ee408320009080c8190000668a2ae05e0c95485f44c32e140190009080ca7b55c0bd0d8c34508c81024344c8ee4083200006619c435531e00c8004469400ca264428a12d87e528a5c929b60e2b480c800, 0x200c80008b0e488e1488e8aa8e131a610ca87ea30104648c4628910010ce2dc2a11c0004588e11600047520488238004294471551c2619042380003208622c0002f4424941905f0861c8002a919689a140430008850d8c3, 0x186529178724a2a491211404822c488314f038124ace0e40013b2ad1b62440000524aa684580029430d55548188525472352281c8029255341c80021e4f00c53b10d1b69293d2cc0462193e0720001c845891436884190c4, 0x322d2148328aaaa84703200088d1c22aa4098432a2706400111819064aa9218728531541ca1e44898c5eaa229487e224508a893a22c5104432c4aa7a55b14c918d9562064002198a42540003255490c0ca2343688514226, 0xe40004ea2343c8c1195460d8a49168be21e9e4568004468e69b0bd460274000bd1382700022d4770e4659b54fca507009c00088c3586c47e2380047906406511a5b47e8c035c2845a32cdaa9410a9faa40c44681c800223, 0x17a87d1a08e1891f9168760d68bc4e0004829fc4700006406511872554879120bd4683111686b2348fc3900006406511c790e49690fa8286f0e04722d476271190ad46030c62c82a349e53f0be10aa01442941981fc3bab0, 0x45a8ec68c394f70e07043750519e3ba750ed1a63546c8dd1be384728e631c029279081d80009159c0c4638000cc20c418000641c8102230322d04e2552948d1288cb4868bd1e876872a0a1c43715a000390204860c80ca23, 0x49e9ac118d2062ab55b03b0740143baa75b09cc6d07600088c0c8b40ec9293287204090c1922d21e4350e89c00a1dd4d0ad0009e13b03113800111819168994390204869001909c4a29546582429519a3b2c34682b435883, 0x45a1ac3623d4d72043c0314b487d414378710e61d43b18e0154e2962de211382ae18a54127ab61a431c002d04e62b61e0be87d1061fc4018e0021e43d15a000390204860c9118191681d9250ad0d68bd1ed2818a43e8d222, 0x4090d200324460645a0c721e30d3ca1c4682fa3c4414b4a0a2043787f0e06a0d715a390728ad000b3e3dad21ca000188304ee390000ad8790f8568008730ea1d8d700088d5423d0cc350000760e408121a4006488c0c8b4, 0x5282153f0bd1888d07d8000be1dc7a000196092142571e20003b07204090c190194462b51786b45a8ee40a5a18e874730e84f09d83c29410836d660ad0000143ba9a1d0000188304f0b4c028e600089913c4218e0003b072, 0x10cb614607f24891566a6936c1a13383200088d32a5501a064002230322d01907204090c3b0b315a3c47a0fb0d61b1178fd20e3669c83b5ae0203f8da21c914040000409f9588bd06287c7287120e0004208554e3f40022d, 0x1a01c8000841c0a3439000a4a8e554a434fc32c120328508992b8b30640011caa94869f8120cb58cb0e7fd254469246601916886c190df0640011caa94869f8120cb58cb0e7fd254468990da2185043868a4955c43c66019, 0x1c8331662bd0fe10c0029455c1b13583155aa4ca80100000223ca3613b0a45e8d901d241130439221c40805f00a6dd6980e000aa4190d990c90d1ccff4460ed6a07f4b521c658f401c1c8070004461c94a2ae0d634517a83, 0x8f20211b4784b43504ec2918e03921a23904091358311caab48f83a51ab603f85f0009f95891f062394218000111e51b09d85290d1183b01d1e12d22618e350428100f010d35c8201c0003b8784d69e15c06c45a43c68279, 0x852995240b4a942186621b4421e5460912489b14a1550e40001900e44617d32a4810ca996c06d1b48bc2f8000640391187f548b610e8861c29282f8000100395523617a0c8190000111e521a3613a0382185f17a0c807000, 0x51a17d30a4313a10e2bc398710dd414668cf1da3bc698d409161a401cb1b23746f8e11c83907f122b600c8860e40001bc730ec2440007f8e91d43b00001caa804236446a342fa6148627421c578730e21ba82048b1961832, 0x51a17d30c57586b1a1cc3886ea08390310329952454a1981e53c019000020072aa46c2752184304888d4685f8aeb0d204764c30e61c4375051dd3ac668cf1a63546c8dd1be384720fe2456c01910c0640000801caa91b223, 0x629ae2bac65870a45a21b0be8bd0ea780da0143ca9b0be000878cc4f217c0000801caa91b09d48688c5ed464d60c48f8e50640000400e5548d84ea434460c80cd464d60c48f8e50320001900801caa91b09d48610c12223, 0x8730e21ba824eb19a33c698d51b23746f8e11c82fa550e40344880d000039552430108d84e8190760c92882455a0c53d4294469292a948244885698054f0a588786b45a1c80000801caa91b09d4860c9288244460641daad, 0x46c2740c83b0649441200d1b232d5c808000039552430108d84e8190760c92882455a0c511a6b8aeb0d6300d4ca9206622f4f01b4a78050f2a6c068000100395523613a90c1925104888c0c83b55a0c535c575869015ca61, 0x4ca06400224040901288cb8fe64962021a2e0dd4925401c0e1584584faaeca50d949ca9c358770cca68070004a233912024434648100cb8eca286cc77574b512c08001c000042a94800e0348861b2b600680001003955243, 0x4661802f8004368846203200002154a401971163fc443242f51200ea2e0c807000480b1010c458891822b4768cc961274678eea62348d98b91a93ac6c8dd1be38472032ac22c27d54e4948c9145340c8000385b11d443474, 0x4808cd3d24d544206248d9584b601c0ad000aa45a0328aa2f4392631229384e8228588cd160c10e40022a822a4c2740014a290a444880017aaa62244588d1205a05f44293931191892365612c110c1c8000bd552310a4a1b, 0x641c8568c1198350302624348b2248681b2a99610860e4001288bd5531551ac4488b11a240c11988fa9311654499e249231b2ac46a0001822f554c4488b11a2426122f125338d9246ac4660000109445eaa988911623448, 0xe4918870ad1b41c8000080429145a2468b09f5582724cc1e46a2745a26d8878da2289bc342951bc2068a2945805406d00051c9508f8da0000143cad31a80012e25d1a22b400008168aa52000e4a29745e82188911623448, 0x5609983c8d40cc344720001a24390da7305e344002745609f5391b64e643d378e41bd45068a515842f4620d950a344002a9480abd4a8cf2a2938700c4196944720000111fc700000111606d0000100845680001a2d154a40, 0x4a390000080c23440007201a2d154a401c83443326600aac078a511e8b1c5e99346a93848872000022170f4000aa5200cb1c0b10c90f1000390068b452c0143c8d4568344c9ac456632e328d10001c8068b4552900568da, 0x52cae0aa10a000022140cb5522f41945546a2452702501cac689072522094001230e23943900055236641a8501c000068b45521c80725117a0c9474441a311623235890245270e44faac1610050f2366422a189203400008, 0x5529005a00d21487c5e90e4fc32c70258324034002a901a4290fa8286f0e05a22605e36641ac88c8a521e0d721ca3c870008c28f22aa2621c438004638c443800008168aa520428196b5812a7e1b320c34ac8528ab8388d4, 0x29e00038c28196ad54182129e000040692420000690a21caa5202ae1082153f2b15842f4568f443eacd1125b0e4014902a752241c8da3e2400000424c240000042d621c00154a401963821425932489d2c02316689485000, 0x85096c900b301a429548bd01c245589074681c84ea4d01c000040cb5acaa641a9448036434c4401ca1e23119890a862480e00096c9000d21443954a404fc366419215aea51640dd0d61c51f2962a60164694f29e0000414f, 0x1f63664186b242a85640d78780380000d21443954a404b6038688f41f61ac7e8690fcb084e9075b00380000807c41c0000807027400121590ac038805068b4c348000100d01a00016603554a2229e2f40723343430407000, 0x3aa0100200001aaa52010a21c03834a274b60953f0d99064856429455cb5c388dd47c5c4a9a9658f23456a7d01c0000700d21443954a401a23d1130324fc366418690d20000690a21caa52000e43ea09138bd86e3453f438, 0x88b1d8704448ee6485e8d949c5286128d4360f017aae04a0000403c07800006aa944e8700722a48043928a5f17a0c82fc448a01813124e88b14519c5432633cc889519914d340d92a6ac5612a6246274e6ab659401012800, 0x45819d1dc398710dd414771b23744e9075b0374000080d237400021561161538770cca683480001145c2f80001c03554a4004a345132210649452a8cb1e252a3b0ad4fb1dc4e9071b2b601280001aaa52022243889c128cb, 0x4c48ce248c11983650d22c0ce4593429454c3786080004a03806aa91a2374872514be2f51ba34046310a48914f48b526880074469572862a6365530dd0003441280d01c99554a401963c622c761c1110670bd44817c1221a, 0x18232c2f8e019c6481221a4580e03390f0d20340022d4d00bc348000100e01c0005880845a0674ca0e06caba5762101c0000d20e0422a455c1983ba6a070000068dd4380391522204aaa48725117b11048c4588c8d224060, 0x6e95816a8e43e8d0a4a914664508cd1f5508b46224b0cb2051800e000aa52000d05a0dd1b8bd06487e2223488b1186214912232e240695228d47a11a4c148c59c494bc1f811ac258241c068005529000680e04a3751521c, 0x88aa440a4614770b63111a85f48d38c3017d0c52443201c0001bd4b05a8d0a4a9102946832a4b0280001bd4b05a8d0a4a912948d51980e51c88d2026b4609c418c811862f92422d437465372965380f80a27c49a08c0a000, 0x33a740dd00139c670008f487c6600001a878658000d286c338c4000051320c10011e80680ea3d1092505f0011e86383e0011e913038000035258320011ea8f0250011e80680e02800120a7f05a0dea5a8e46911007149, 0x4805440047a47453c0000d06e9592000e88547913a601e8480000fb0187388710e0013a2738f13de7c1c339283e429cd9e872ae94fb10e0014fa885117c8e05c190a0013a2738f1776f48058fb00100e4ed2d97544c058f1, 0x5513701f25a3a410a0e390312638c79950c4188003b40c41880047a6366540047a5da63c001872c4638001872a2124c48000101242480080461c001511b46180015105c0b80000805c0b8001745ae5e0001512425d00047a, 0x3c703d808fe34c0000404708e000689a020cc0cd0800010168d000001a38873a79336001da0e21c40025d3ad7b4ec0cb000768560ac0002a2104ca80001010420800768104208007e63041681404a0c81c05f21e3115594f, 0x32c66ded02d44c17c878c795931a693a19cf426741d29d4e0aa221642ee527f1a184f2dcd33c3a8a812113d13ed03cfe8511fcc04d3000010144288008f403673cac75e03a8f24b32c66c16a260be43cf89ec80cf44ee847, 0x11e806baf01d47925996336f6816a260be43c63b943427a2763953a26ac0047a01a545d780ea3c92ccb19b05a8982f90f18e69a014de093015e1bbd7d27c10c1a17f1001fa1a834c000eaa0a3500023d00d75e03a8f24b, 0x5a8982f90f18e4302f30436a000ead163660023d00d2a269a8c3af01d479259963360b51305f21e31e014de093015e1bbd3e077cd59b242b4b9fc1a88004302f3043560000405e0bc001db00c83642a9e3e9776808e71b2, 0xa0340a8250694d41ce280080531a694ac97d2fe601c038b30e0ac0d988776a2c063e2700001d5984714001d5982700004089466f0003bd7868550a422417298dbcf181b28e524a5372001febf6a8a6dc0047a01a03a8f24b, 0xa9aff4e79a6000f45eb1ff39e0023d00d7b46add0cd298d2b2849d29cf3a1c1426366699d780ea3c92ccb19b05a8982f90f18ef0dde9b5372e50d09b79e27acde4c5381292529c5a8b088d41f281e728004029df2b269500, 0xa3c92c16a260be43c639020a8c08e98000101502a000805019fecac98d348f31dd39f09aa69b3394001f03bd3ce6ac001db34c6980047a01aebc0751e496658cd9a6a306ae564c69a539e131b33947c4f1c067ac798ee9b5, 0x8f4036659d73e203a8f24b32c66ded4037a2f58f621872874de141d3a3082a24003e07600047a01a7c5d780ea3c92ccb19b7b5460f1bd17ac7b0dabc23a272a739e780674e0ec2080146cf841f7b8e34e71d70011e80680e, 0x3dae35d49ce446000ead2243a002014063ba8280047a01a7c40751e4960b51305f21e31cef1f39d0fda759a1404000f1d1c3e3076041ed3bd018ff0008f40340751e4960b51305f21e31c288fe6027e4001ec3c6e58ed000, 0x4b47f843a1d000ed0438870005463d25a804125768963fc0023d00d01d4792599633732ded02d44c17c878c78067c4eb9d83b478df051c3f27f903a03784745caba54050460a9f641539e9221d7bc88dfc215342760001e1, 0x326af9190000410a521a2a45e000120e121eb611683b4f4ab4a40314f69acaaa2a0000363d22701c1ac17a224381b0b821e0c08b0602204662f52895555c210402a54520012b0bda9689c5e80001a8791825b450000a8841, 0x44821041a71a5043d178210486493daae2901dcdb033440a7116867042000878e1108081202325025213d8264548b51b02152a0840016f2308b13d8c032454d40abe042084002815204883bab646c00010a3257a8c800021, 0x2281ad48a1b22a2fd1d2670621fc0028e4768d147a7021e86c5a06b4caaae1911517ca443f8008f403417a2701c8890e06b4528c13886018aa41102331662f41083354eab81e8330000222f8330009ad250374ca1fd2aa51, 0x4448711483d55c3901327d560314938054549c64245951c9445e92700002286a2a0000363d26b01ca9cb8aac0cc9963c28e4664503928d45200230c624829fe15c4488b0b617c30862a395400e4d68c038a624768d03fa71]
private def c_0_2 : List Nat := [0x2e01950f060458301198bd4a315caaac449cab85694a0789f4198002a20363d02f44e8c13586024e0f04e92155cb287202600a8a63c07e4669f8390720000363d2514bf52cc8a3356c48d148008f454406a300c089c3f82f, 0x1a20cca900001b1e913a224380bc198695284348783c1bc49d182710c00f5162a623645946a33a960cc0000d8f40393086543c181160724a352c8ba3324e0023d1518ae548700720000363d15105e89c072224380cc39261, 0xd63a04e00001a9c5169484422703325a4cb1e04e00001a9c435a301d0ab04e1164582700047a1228d11680001a2d11124f0d71e45986c8f08951826b1fa08c1887855cab4a983a076a987e80001a9ad1807506286914800, 0x6e9ad27a224aa345148e50e287d130fd1661a51289c0469347e80001b1e86889c4d643d252794e08a472a670e2458b7a2649ea483c02717ca513e8df1380000402704e00006c7a06e9ad3889c4aa8a472a760e296913066, 0x1faa491802f0c00990d2ae0d00f01eaac54ea348a23900003535a300620901daad4700014903751821953a8d0da451562370000363d0371fa2d135a30452395338714b4898178604351783428c558218332a745e00006c7a, 0x15a5212e2211c85500000d06e9ad490fd45e9451ba384588691c8c40d08f1382ac36c1d087a954e22186f1144faa51571541fa000069514ce2d03427055843d38a760cc4503cd3852aab4431924fa97056a3c00003517a51, 0xcc5512a5383984511e26c4fa86c7222f000034a8a304e2a58878c54369f41322f15a8bc0000d2a2ab1380371689ad180750e89454a88610255138a9621e3150da7d04c8bc56a390000227ea2f0005441b8664a84513ea8b, 0x10c205538662a896838a2f0000363d0fd4348b0342391ca0dc5a26b4608bc38a2605f1791780001a3f50d22c0d08e5380371688c128a2f10ca543ca7621e86c1782607aab91780001a9447ea1a4581a11caac4e00dc5a22f, 0xcc1ac742ac4ec46cdb28d516a50e60830000dd53a8d0cc46d5623c00086d108c24720023d00d1fa0dd35a301688bc3003144c86d108e54ce1c4611484a29c01206849a8bc0000d06e2d07ea6b458868342ac47239517aa6, 0x4b48a518024470ab51e03a13ab604180001a8bca90fd4ca92928a390428f11c22c4340cc6209c1060cc0047a4348b117a270660cc0000d06e8711103345b1e1328c421e20d389160ccab01980001a0dd3590f1849c510883, 0x48ab51c0604b431c1d28c5b08f04e8430011e806a6b4600c4728604a29f83883b44c1e0428100200023d00d4d68c07ea2f2a48b419c7844c2cc3c22510610c1d8850200cc0047a01a5447ea2f2a48b419c7844c2cd12a27, 0x13ab604315249495410a39086000069510660dd35a300c00c4728100488e1568430e220d0da2121a2fd2527049a1b440aa75b02740800001a9ad180311ca10c388104700dc5a2654aa0851e0830000363d1514d68c018810, 0x1065484e29249e8888a027558ac0b88e81168844180001a20ca90434788b52d47813800146aa706e2d11b86d2948f15625222820c0000d0660dc21aa71068dc36a70558a986e15416810c000434ca9551e08300054406837, 0xd09c46fa942486d965a9c0080100000d4940851c89c0011e83f22644a2cc4580001b1e8218104d68c01783d55c0992887e44a1d62f08300054406c7a06e9ac2188313ab60431072a488913a2d0fe1c53a8430000dd53a8d, 0x4d62749088311601128a924aa2d04321b4424345fa794e08811986d0d09c46f815138a04c92ae36ca7002879596010000084642700021902a0540015101a4844e8430200cc1ba6b1162705a0864368851c8bf4e088036918, 0x100680d0000132e8031d075b061e91ce976e38ee3b707e1f04417f3765de031bf2fa3a07e800004dd07400000d370060060000363d00408604135a3005e0f441aae590b5c132510e2209128830011e80695108604019837, 0x54456ac41683f42081a0340026c01aa780680047a2a22d056a5c10e01c04ac444cf69f481a5de2584dc0280ce843d97d37a5e47401a000544048077d2f682481a8052b2634d2743424de9793a43a26787b2eccdc0d000, 0x77a3d424aff248000069519cf379c7bb6836e11c527908238a9e4fe424f187a8495fe490004ba00cf48e71180000353cccb99a388cc4ee7293d27c4e79db379db38a8374f27f21278c3d4d23431fa0000481aa7d33e6581a, 0x3546a1fc1b20006a90a9aa000756689d00005447a896092b64cc0002a339ccb1187203d44b0492a8110b997e00023074ade2e600004044088000b9b983d879cbf154000034a8ce79bc9e5c238f76d06c8c0411c54f092215, 0x1a5445a0d015a97013a799cf3789217e08221c71176364662029f03a13f9e19aa320fd1fc400350490001761694f2571e9320ee0e81d000054673cde16834056a5c08221c71176331014f81b2a5ce266e1d09ca641dec00, 0x1682b52e0873214f2749d2002e08bb1d63a8265e13d572a788c289f672614001511682b52e087588f69de9bd2f274800b822ec6a8bf42242871cc519032000001376320000a88e210e104828a80aeb70bf00001015c2b800, 0x99ce8456ac4168970c299675a00dc883f7173a43e088132230220e93765dccd10884e640c69986d6614001d5392660001d531a634001d5362640001510b62b8842e12100000405b0b6000a8c029d13aa694c6959426673a1, 0x1021e557a790343f4924029d12b2634d274333a84cea30a7c47a9a480c6fcbe9aa7e21f000bb72ec10443d3c132ff485bd636878d0bd18034000a8a1b21616c572f4216000dd977334da8d50002a300a744ea9a531a56509, 0x660dd35a514aa2d11321b4421fc868bf4f29c1102330da1a13aa7152ca955f81500a1e440a7d5962b46825c58923e4701a90d232440f51fb2280a8004332247e80043322c7a80001a544028ad16886c682ae36cac96225c, 0x8664b10b000866498d70011e806a8244c31d12c371690e12510d0d231035aab52c35c02834878b446800001b1e845c785ae894410820000363d004086041358151172416b88244a1c648815000034a8c7a52401021810, 0x4e01b46b8008f4544068100860104181545a2081983790d2416b9cc5aa3403fc87911246490fd1af22a4a0f592b23085c8e92f2624c92400a3694b48f4ca2d036a394e03400000d2a326932a489362d24e22115a5293e924, 0x1fa000040530a6000f1d183e201486a737b4670751da7c05f87e8fd0013a1fb5443604187e8fd000009a58fd0000080500a000544790495b23d40008302a0cc1b8d7472434358691ae000068100860104181545a2081ba4a, 0x4e6b407ecba32cf4a6691876e0183e1aa2163c8249542483f4001512e611092000805018df90b000544f880521a9cd6804110e3887ac0280d2b2634d2743424f31dd37f098d51b37e21f2a6d3c0153e07ecb43d814c80302, 0x37438c7e90b2e6de092000974eb5d81f11ef2eda11a21fa000a880515a1dd599925643495a2c521a9cd681f11346087e82a2e63c87a9962a8490790002a2104438e21ea3d40040280c67cb98000100a8150002a27c40290d, 0x8d88823746f8e11ca3982a4d40143ba7355c20152a650ec084000c54fa21070a6ca740a80047a01a5451380e0d21ad1121c4e231410a7d52c2b4690050ee0a95a342332084004029a531a5650999c024e610d99aede0c197, 0x33a6f47b8d52e660810800004df0c10004323546a80001b1e8a880900efa5ed06944e0384722243886d7f06b09300a564c69a4e86849d299e8b45ec784a208615a7544915caa9708cd1d8702c48cf1dc120ad8d28b2350c0, 0x136e65cf89cf37a02ced3e12ace73921aa000a880515a1dd599925643495a03421a9cd680b41e40844b0d504200004ce71ea356669181aa001c753e83533c6a8009a0434920e2042084001517934f020c02742731ed021, 0x9cf37a029f0776844ce9bd39c749c799930a4928c3e91c4000ea9f730a002020054e6388e64029d12b2633a199d425fa99d37a7480099924885109c222e6002020055a03d6111b020cd149200038e6b4790f5000009c00f2, 0x21a9f545a7315a348e62b358aad0c92b204336c6a8e2974659d6bd2230eddc838b00c1f0cb9ba9ce6ecbb99a9d13a67508c0883a4841247fc6410b9986f6084001bf33e60db5124000015398e29b6732733bd7b45fa02173, 0x55c0f4e6263294521458150005444e86d10ca8c080008f40353583706604021804106055168824a23406ba7152c0851321b4428e43fa7517e5292522057e9f54581a0080000695100a8b44125106e2d03ba654954a1482d0, 0x4fa934628c04de088000088d60840001552c054001518f40340221f5050de1c26187315d3f2512a42d06882f13a0f04309c594a51418052e0ae00aa6a5381d5128604c68c46281a0011e92d06644c0bc68952020ac07224e, 0xcc2194b01a0005463d00d43ea0a1bc384b45485a0d105e01130c398ae9453f01a02a0146a22a0f2085128604c68c4110695283086f24e55e33c0a8001a218131970044198b8a9b044000068d10c08c417aa5072ab872022, 0x34a8a2c1809e515a715382f802a7d5942741980001a0b40a8214a31e0110008f54c8020210000f01eac203400006c7a2a254817a5a43e056a32304d61808fa251ca8a83a01a0daa581e086528ab95795302a00156295, 0xa903451a89149c0bd140604660ce224458ae3900d29424e3011715345645c4e886594abc029225380e40047a01a084a4a3405e5485a24e1c887d14026034a5068a350c0a3935923066458a827056cab460079434a5440833, 0x33c70c6bc0938835c000026fe35c004a0a2c348003b402e05c003a87312c06800099a460ee4062164d1aa8830007bce09336aa2080000d18031493a710ea0023d0d146a87d4722b2e2450602ac24e10c0047a2a25485a015, 0x4c51522845112b14cdda7d2b800c9528e75aee9ee8821073a0f44e71a0e40f38492a84c89730f05005c6b9be6f23888e817000009ad0e20013348c52e9742be130d2947470f18d0528f48033b70f86ed5834d2985edae371, 0x25c3d5fc14039020c0b800004d6c4180042884dfc0280011e8a880b99a0188c3b705a0e4a90b41a2056a4235122938722280c08cc19c4488b15d6111724e30115aa5374ac03c82f034a511715355eb1e5d3d20f83511519a, 0x9ce1249930f1ae001da12912a000a8c7a05a5485a24e1c8055140260440e55807905e0694a0d14fb5211a86046610c3aa2e2a6abc1991754a8a86a2c250aa3a744e71e27c0cb3d299a460033b772005e9707c2a80a0dd99a, 0x82ac1150d450a98a744e73e0738e952e1aef1dde95c334389d29e8728855fc16c38e6b5ae8e20011e8a882d2a42d1270e402a8a013022072ac1150d458406aa42850c08cc68a3505e0a07abf8158501998e20005463d28e, 0x4fab08199171a88a821aa502e02dd7bbb996f68de8e29b8845c641fa1003ccc19038669ccd37d01e000a8c7a05a05514152168938130e40440e5615480c08cc1991705e0694a27d086a940b80b776ebe65bda37a22947095, 0x2a20363d4e89ce43805bbd357414209d843b52d470e212a35c7a8008f487d48a2829205d1a0e20000363d1ef02a03c3054b2928cc0b8008f4546744e71e27c016815450180a90b405e938720260340894a5480728cd42ab0, 0x7e8ef1fc21123a744d41ce71b000f43953bf4610c3d6244420288fe602458004023bcf5200c05837509db1220007560991d00034404b9480d39c8c390a5c7b0aa398751328ef1a17f0420288fe6024580041182a7c884000, 0xd20f85906a24032d2d03729c5548d2a829ea3d55a7b048200bc27a55a48c182d352a0b870ace30caf0313b732a560739a61ea458c7a150505ac3d3f86c871c180007681e83d00080d39c048f172932c68916016f6a7f1a1, 0x15a369582a50f21b48a29b01e0001783d04cab81e8003def0a7211d0005463d00d0173f820ccb05a03a8f22618e92c2f9a033641887b030f400006a6b0c4001f990ea5c374f7b8f1820b40a03812e3ecf802506417c878c4, 0x173f820a61a8c9f9464579041c87021e4aa0905a08a1582191621b0b44345fa2b440a94408610000202d05a0001842d2f30b400006c7a2a27bc178d12a405407a282948d63c54b0089454903d04d15c3928c55cb10431cb, 0x451114a49242523d0138244f89e81d0610011e9612b08ae01492aa72284654d1290005444e9075b04900047a4668d0a48da0000363d1510f41853580423e49aa42d044c31c028b449e09d5809d20eb60308008f45440687a, 0x76530001510f402e7f0ad2903d163a223265d8c60b41142b19d9480011e8a88ad2545222b8e0588648a40008f40111c54844a898638b204e93ca40008f5110108da88a8e22b92a0011e8a894a0f41854721f8880846d235, 0x4500812ad481b40ec11ac01b2000a887a0173f8208b41142b02d07f0000363d0c746a082a5a510e20023d00d45096e3c0200080cc6d4815220800008e0411861587f8c498838a3b468a5c6c94c22a8cd4203b0400011d29f, 0xa962d00221b8ae1c8700243248b28a10d3988ad529150011e8028340feb4c8f8044aa530a70009048ec361702aa939559192980023d1485600143d071068b4c3f8d943e8988f8044a21e08a8000d82143c2940f00023d24f, 0x178000040560ac0023d0044aa530a600001b1e8a887a0173f9ed0b41582183fa1b44c9f131d4b00915c390e0048648bc98b4585385f88d4405540000267c5380000d8f4544a50612901e95800524ab408a92a29c31d11263, 0x26acc8b88002a2528591421522e0b580042a43d110d1668b942bc048446a0b596c3f0139808b81fcb8c4f41182a7c85c0000101382700073af58eb53c7ce5b00010f4201598210c17909d730ae2d6000ea8bc1780010c8bc, 0x84e3e882217692c91cd06f0de00006cfe32c2d1250c54ca21cb88e7012e5155240083328f61f11344d5e8ae209211e014067ecc06561dd3e63fa0a973000025ca1719e8f19dea12714e70f11faa30f45021710002d0f889a, 0x58f4452209278811720530a500e0ec16609082a290c84e0b0000080a41480000d36caa9200b4494878e88ea3381bcfe8a0272b8c2784e82ac0cfe02c1f4411cd3486481c01600001013c27800a30860581475cc1582db03, 0x27e2a1750700006d90a1c735cde83780001a5466dce79d134a634aca133386a8b24944342088712b399debda3a4005c10e72d60b1dcbbfa8a1480000d7b4aa9201960822d13288749431468b940125c473cfe3425cde34ec, 0x4d647c729b652819d160b249448d571924f4371680050d6a584e89c5025292795352aa25388e018e96a564c69a533a73d099d0148cb3ad76f3a5dd07c32e6e89708c0886ecbb86f0e06fc9898369c2800039070b39dfb857, 0x18e96a6d8d51413785204110e256733bd1500b10a8b070839c500002a2528a10ab1702c00000d1649288682c1600b0000027cc2c00015127e2a02bae51500006a9187202900047a01a5446acdb4708c01e8041b552113225, 0x24a280001518f4454908612941e82092a2aa532a45464b48991c08710822cff0a01160023d00d2a28e11803d00836aa422644a9ac8f8e536ca5033a2c16492891aae3249e86e2d000a1ad4b09d138a04a524f2a6a5544a71, 0x8f41e9d000b7b45283094822a484e188b0e21fd278a02923710f8da45008c1da7a0c2000a8c7a01a48405841a915192d2264d621c4212623e7f872bc733a6a4dd8b81b80000137e1700023d0044a2081130840f01b15c294, 0x824b0a1b111b8000a88044422d12a94c0d89f842a941702e0000088ba2e0001518f40345a00b083522a30bd4b49ac4391f3fc395e39b633a6a5680050e2ac14b0270cc93d5611b140000a8921248210e19bb1701c400151, 0x1400105c0844f63713f2510f0080360c75283e83b8610005455c0f41f40023d1518ae648700dc0011e8a88040f48845a00b9fc2e06e1a018e871140204a315c390e00486491627b21a30034a200d6201528b800054405cfe, 0x456929102934d41d002acb2080023d15101a9450f07a00915c700241b81fc83a554954e91ca6c1082e00047a2a201130a5b904055418c71e82800047a9d139c875053e07bc141f67f01ea769df74002ded0fb01e1851a221, 0x1a1e8022510e487a2b8e00488b06e2c415a0845c1044f6ab8960b40ee9552545a0549a85c00001a9ec05bda2f28781207a9fc86c868bf494880560862aa2353614e55e62c960002a20344ea2c1087350da2121a2fc6f8db, 0x1b5193591f0623945c0002a31e80680b08236aa45464b4895130c74d621c8f8b83fc395e39230e66756807100aa2d4b0800d6a503880034e6a4728b80011e8a887a00828128c571b8b1056a7d1700bc1e2ae1400023d151, 0x10e229329040005442d8490822549914561c1c40010e76f3a273d059da3ecf79f0050e50f43953ecfe03d11d0c2280388610011e8068714608a2a321f0e20023d4e89ce43a769df74002ded0fb02e1c45c23452252438800, 0x4909940c8b414a0f4962f45e4434798a60a8c34818ff65c184001d51fe3fc002191fe3fc001d520640c0021920640c001d514c2980025a2584b00047a01a0390d820168994960000100640c8002a216c2489615cbb057000, 0x3e0185d29e8a38e51cd9df7f0e69cfd2a42b099f03bd356348ed0493b128e043d640d00206c2042e16d0e88e4503d4108048f10ad28a758ae1c86e4668ec381624678ee09056c694591aa3646e8df1c2394730e29f4820ae, 0x3ce50c001512721109e00032c4e4001872a82b8003f321d4b86e9ef71e7c00a0250640b41c05f21e0f81bbb70c2654738f522c854143f874a6a0f4400961040daa100e20023d15101a439db80b0833a273d059db4b8789ef, 0x7202b89e52e1e22be131b33de7c00a0250640b41c05f21e0fa8e0d03c650dce94583a6f21052a800ef10c05e21851d85948000fce0e0d00280941902d07017c8783e2041529a14528e514001391d851c0000261251400187, 0x278520f61e8750e61eebce29878c1416b28e3fa0a908352fe1a21063403b9828300000501283205a0e02f90f07c3f8289711fc000013082e2001f9d372d65ac004ec7a07d4b580030e778a60007e643a6e0fb0e274a0e0dd, 0x9850ee00015cd04221ba000a88570ae0009c84608c0000404608c00057bd239c1c4003f31820b40a0250640e02f90f18832c1f0cc06e7c0f78dd1f6439c7d2e9b80c03111f1ca6d818a2c0e238ce9197838e40c48ae, 0x1a0ea1f91f8a30520003f3730ea00a0250640b41c05f28e0f8230cc974f481b806230edc3e12da5c0c264bba7801c4879f13c7460448fe4188590bbce80103cfb1dd312374770ba6265209b0ba0000098b9480008645d0ba, 0x1822c83512000cedc3e1771980dc96d2e061325e01a83144f87f1312fad407f0002d65ccbb17b42d03cf10fe1fc0000a0250640b41c05f21f3c585c0f2185ec001510b65d8000ce7fc5cc000ce80c5ac001fd1fc53000398, 0x7212e8030713ec774fe17da310790b9732fc000673f72fa0006720a2f60001681407c1181283207017ca3b982982e9c594875043c7f4151ba7cc7742220c3f8003f32302e9c838b7300501283205a0e02f94707c11a5d3d2, 0x7c0e0608b20d4480c23d2230edc3e17725a3f8c6b520d4000ea9441fc001f981404a0c8168380be51c1f0462314b8184ba7a401a64bba7801c487ba81a02e9c5b902903f8f917b2fc374f5bce1dc82083417174001f9918, 0x73a305060282ecc2c5e3141fc4d87f000004c607f000a9b28e1040e182001f9830974f48034c97741a8594de80a7b28e3943c80a0350007e72e8030712314b8f91dd2f65f4b99f183c2c8003f3974018388141980dc9b82d, 0x218c2c8600019cff49b80072851509a1482e480004cd2314ba5d0af84c6ccf31dda9a418003f31741a80a0250640b41c05f28e0f8230cc974f481b806230edc3e12da5c1c6131b3061325dd3c021f37a029893d8768a1b94, 0x3e2e2ca1d1c28a480f14203785ccff86a000fccb5918a5d2e80307184c6cd04a049e26f2051ff8405cca18007e63f85d06a0280941902d07017ca383e08c0c25d3d200d325dd10f3cc418901ec412e2e052043ff3c49b85e, 0x7d01ea952154122e8900007e61a9f43d07be1ea952151743f8f610c00076dde8fe00076df00ba000fcc184ba00cf4a6486aa68f41efd31a601a8003f32314ba5d0060e3098d98307a5325dd02d0280f8230ba0d43f88616b, 0x19c76cdc97700076de1920000fcc353e832a481ea90c0f483d0a9441fc430001db3ae510003f3218050128320d4fa0168380be39ccabbc9d87c68e3943a63f8fc143218000edbd12860008606a240ef2761e2a38480003f3, 0x338e298c00076c671c0314000674c530a000671db36e610003f30601a9f441c218745c107a4261e8001db9fc60c003f30601a9f441c218745c101404a0c8168380be39ccad44289014904bd98f38cdac262ee6ccbf000, 0x7017c7399580a4825ece33088110b21728709cc6c223e503cfe9f90f4001f983080b38e63cbd84c6cc351202fce503d01404a0c9f402d07017c7399536a612789eb378614c54a494a630c6c223507ca0798400076ea298d, 0xd4001f981404a0c8168380be43c1f0300d4655f40e7838430e8b827105f9ca1830f47c4a21ec22c8590bcb72867b5011e3309044fcc0f3ba7d91183000076df2984000fccbf3940f40c0353e8838430e8b880280941902d, 0xbe43c3d10c0003dc26afe0f40000404d09a002680070120308c10a0175103520542e739cd3db0d40003500900f512681180161e8e73db7c6f5dcab9a7368003500073c785cab9a3d4801cd87a00002403d4499873902b8c, 0xbe43c63bbd1e03b580302408825eb40a0a23c0002191da3b40015101aebe6586a9b8e25ed1960828b13384b08a0c53591a620610940310000098b184000ef1e153f2fc00006c7a06e03898a1f28800006c7a9b6039130c7, 0x71c772031d2289510bf0311d43c17f04b47444d3591f1ca1ccce91a01c000069514d68c17f11a0920ae0311a000009a391a0000363d1517c0ebe6586a71d2b0ee1960820b4cd90c80c776969e6a5d098d9d4d0a601c07226, 0x5a0e02f90f07c655f40e701c1e835215420e3818cbd2f60dcfc1f33f30540700019cfd81b8003b6f58188003b6038070002a31e80680e4c80b51305f21e31034d1e43c87c1bcfe77aebe65bda32c66c208070d4431c4cdc, 0x94644cf8d0601201d0a2037eb028941e6244002014ef98d34a69cd69af369fbcdd42937e714e09c24a0001d5a0844c001d5a00430004ba75b36e680070134d1e83dfa7f4a9e13f23cae74780007e60c26d80701205012832, 0x9740c08c38e2d6798030712f73609e3d299201c04c0a82a515f9207412e75eeba83e684c91122001012111a82445b20838474ee71cd9eb40601c91000809088845073512c0914ac98c43273c263e5405fb3b936703e813c6, 0x43c0bc078170089446e03d55ca341e014000fcc1681404a0c81c03e0be43c184db9b00387813c28e488268f760e038003f301c0501283205a0e02f8301e051c8c38e9b04f00396b20c488a639d730860ff937244001f980e, 0x76ee403e0492a84c89688c088ba01900001b1e80a21e170a3a220e24688b419c4544493c138234f40ec921290600023d00d1689280a21e4c351a8e8e24688b46d0691865251124f1cc09c6782356cab526d141000940000d, 0x1b447ea42251ca1cd680052469e8402940d6a59388e155c2744e28118a93ca9a9551219d160bd4cb3a27390e9da104058871ea2545405f0580b00015110e104a514242a2ac583341ce17c001513e043a972111f73a273996, 0x5e42ac7b8009d139c789f021d4b9088fb9da29005bda3a41842fc261a4305debc33de7a1cad4974a77e8c218409001e89a87f07d60aca43e7296544aa160002744e721d3b5cfba03be17c0047a01a5445a24a04a9ac0a030, 0xd69c54b0e121e2744e28118aa24190410163d44aa1d3360b08b3c3148841823121780b00015121d4ba744e71e27c1088fb9da29005bda3a417e130d20c2ef5e188708216c2b0c11612c07bbd10a629000394960f4451af1, 0x44a394918735a00141603249e97cc92ae10025c4228b04a000068c54e21988daac12e00013991560ab8420320011e80695104a9ac0a0b40603688fd4844a39439ad000a48c4b8bd494996744e721d416769ef3e09e840294, 0x4d41cc0000d8f45450f0b4494094022514aa0b22b8721b83816202415a8b01510d0d21ad3507755c210402a504a00006c7a2a29290f0044a29562b8721c0091162201800b00000d8f42d125265028095358301b55205e91f, 0x785002101a87f1534d5a157281fcf43a511605ea5a2d46a2c0004e89ce43a82ced1f62812880f116884458002a2035252792949f44e8860321cd5726c4eeb2d4a9b600a1b54e0a40005444309d39837d49874596a540286d, 0x17a106744e721d3b6971ef01e2549914a5e0c38270511bec64078003aa4f46f8002a2104874e851c084710d712a2f400212786f58ef1fa82a2f00000d8f49945a25a43c43a974e89ce3c42fc261a4185db80ba0b3b4f79f0, 0x8cd19e34c6a8d91ba37c708e41c90f0e00488b056a651689392a52e3e07be7400b0c22c05e3f835092273d05208106769e3960778f441572ae945082801e9f40c83d258bc0868f309c14579b0c14c40c7cb2d01e000a89e3, 0x4302c57a00f000439db80b9d139e76bc37ac03ced3e001e0008752e3e07be743b7016184580bc7f06a2738f10bf0986900f7a2f58f3a0694705a0720b01e0023d15101a968873b717b520022518ae371624768ee23a15a75, 0xac0023d1514ca9680a10ea5c3ee744e71e2388022518ae370322c44fa2b4320002a31e84709d2422183ead825471cddd48856010b38642b8d983200001b1eaa58e21c4000a88b04ca2d00a4e89ce43a82bb72081067680f, 0x65a03c0010e76e02cef856786f58f18560005463d3953d0e505839a4029945a01444296a744e721d415db904a5c3c42fc261a4184058419da7bcf805e0b6304d58bc960159fc3d13ce14de3af20c8528a12356355209da54, 0x11e8a880d0284b05826516896a744e721d415db90443c184058419db4b8f79f001e15a8c51c42c860f411d734f0deb3a517a7b0ef028a90f820a8044a222c50c570e4fe1780e0350138288245e68b05310d1e6c30818f9, 0x42a6bdeeba86c67a0f3966a394aa519df82ad88d38560013a27390e9dae50f43dd15462d9d85600059cd69c76ba1440000d0e86d93b84e0005440a4e89ce43a82bb720802c20ced4ca2d05800f092f0d0c0b1a30bd02b00f, 0x4f23ccf810ea5c846744e7a0a3ec4e8860ec0653e00f0e67483e0882eaab82705600a1e56580f00054406a939d139c874ed7b402dc81540894b8788af84c348248fb376570f79f05394e0081625f63a53c19a0a2fe02b213, 0x43c01128c570e4370702c40482b51610d49403d3eab00f3451348db0daa940780001b1e8a881404a86d108044a21c86e4575882b50f0e00488b0868bf44089a3b47704223a15a758cd19e34c6a8d91ba37c708e51cc5224a, 0x280951300fa968b51a8da43c8850d8e21863994744488b15c7a056076ab411a7c20ea4e234484c312472ce89ce43a82ceda5c3ecf79f00163d45ebda78e578dd99a0a2fe08aa150b6000921290ac0023d15101a05012a1b, 0xa3a394f810ea5c846744e7a0b3b47d8f13de7483e0422b4f68ae1bb33402c288af720fe2131541a41102fba83d879e954a38114d05285411e1842a000004bdc308009d139c874ed42a681ca31e3d05a5ee85f0005463d00d, 0x1c430c7328e8891162b8f40ac0ed568234f89868e9075604954a0de21c1e46a05b76e9a42a0540011e8069510280951300fa968b51ac4488b15c7a0da43c8850d8e218639947056076ab411a7c20eac06a29388d12130c49, 0x4a8990da2101f52c7128e1b430c2a0304e21b48a2ac01e00006c7a2a28780a02544c03ea5a2d46a36910a1b1c430c7344488aa3a2b8f40ac0ed568234f841c2a0d90a8000a8c7a01a05012a2601f52d16a351b487910a1b, 0x8f4036a585400005c488250600023d23504a0023d23402e000071899b7014078140005463d00f02898432c8243e055130c71e95183627e0f02155c2940ee03c0000d8f403d1800402e0810fa261702cd128140000363d014, 0xa602940000e1681d93e2af4be3151b192138000a889c11c000a889d116000070b41661d86206721ea503e884100378332b0516ab0ab0974f81980000d4e21f40000d4941d80047a44a1900000d46017c0003e0601502d800, 0x2795183111f1ca65ddd4ce0066d96802e0d6a58422ae1169a85a05f170190598761c223892174246604a983252a9e94082937425db606f5125c85e3512622f0001510e02f0001391182c0000ce9d22a8003f3a68f41efd31, 0x18336c07ce398f2f684ba1838749c15460c447c7299d36cb40172962e84c48917d1888509f1c722220c620003b6d846200019cee4608003b6db45e8007e603826cdb01f379d0ce398f2f684cc914ae443e12d0a8968550b0, 0x3a42f5c105212a2a06234f2e402862c2234284c0500001d5183111f1ca6d96802e4d42d02a05f170190598764283146280001a546a326b23e394db2d000aa584e9211c22116c1ae38e674791bb18a000ed80a014001f980e, 0x30668454037052000073f3a8c1888f8e536cb40170b40a817c5c0641661d8868690d69a94b0e11169689188411cab84e03250225d44a7a2a6a555612409b36c07cde97b31e71ba1a126045e1957d039c43c1c1fc0a4de99d]
private def c_0_3 : List Nat := [0xd46241a99c7125acde82b30421c0000806a0d40002980a624438007e7070869b697b31e71ba1a125acce9d23cce0814a1410e0a40038221a84e75bbc82ee547520735840443887000009a5087000fcc0709510efa073995, 0x8f03c7e1710e20000716b2622f6a306223e394db2d00a817c5c0641682a509b3606e37c8f0c46ee314548003aa7186280037e4c5ab8c4000338858bd000fce6db8e06a5adbc02b178001f980e2486d9f441c10e03e6d97e, 0x5c198a7a2c0145ac158b41661d8868690d69a94b0841c2ab84588e13854d4a8324f4a044ba8910f2e9e90069922a83897b230edccb9243742f0078a528e119dd3c02e81f0dd92da5c26854b949947b28c0897308590bbce, 0x992461db9972486e85e00f14a51c2352e2e8ee83787c3764b45e96b1544c438b851ba2247708c0e20009c88c118000a88444364b05588c5c0230000bb1b0d584480001cfcea30620be16c2a0381709683211f1ca6d891ad0, 0x4f4a044ba8901421c0311876e65cdd0bc01e1c602989014001f980e0b61512d5460be1888f8e50702d05c0641661d8db1235a00b83322c21a1a435a6a52c21070aae1162384e15352a0c93d28112ea24a780a10f2e9e9006, 0x1120a93507755c210402a5054000a88ad112000a88e010e0023d4570e20023d2610cc001f980e0b6152a325a07017c310b417047c320e51666d8918765a00b83314f4584343486b4d4a58458e1108490472ae13854c19295, 0x4580903c0000ef0dc3b8004330d83b8008f51d8360008f51981f00001c0801603e058000070040400b01c27e0d82143c2941f41dc160008f547a41261058000070040d286c359701681b065a510589543b0711b821d62024, 0x54a3100000d4f22f0000bb1782ec001518e42f0001518e22ec000ad1762b40047a8dc2ec0047a8da2b4000a98d22a4002198d02a40047a4ea230000851182140047a86a2300008510a0023d43410a000070044a21c439087, 0x2f26f46288b18ea71158102b03481a19b1b00dc3fa130fe0002b96820abe86c0001b00b81a2d306800006a781b00000a4e398f2f684ba1056da9af9941a40000702e0f2b2c638003b6dd46280001ca4c2707455c9a43986d, 0x1880d86d88155c1393e07f07f325db803716e14550a53742209e0c56de2644593718f078ffa9c06e521159a01583483f800004be06900027223c6280001cfcc0a16b06c2f00dcdb01f38e63cbda12e84cabe88383f8e9382, 0x4411aa360ad8df1de380bb8e62903fa8c032205582a50f21b5348190005440c819000fcc0702c4a232c0207110e0901510d0ec2d1108bf440050b581b9c731e5ec263665ecf354d0cc5866d80f9d4371620890e5426673a1, 0x15b1be380bb8e6292131b39e25ddeab9411a7acde1853152925298c31a5d97a0a75e65380f4222aa4545001e0012f65687f000038050040589446e071588224658870481b01f072054198868bc0ec2d01c22111919c5f8a9, 0x9e13c004e397a774f917d1a4000edbe914e000073f39b603e71cc797b425d0c1c3a4e08162510081c4439797d0410900fe32a0a86587821a1d85a2210e4371620890482fd1006c0cd0e61c07710b1dc4603e8ce2a63546c, 0x98f2f684ba1838749f402c2084807f1959b603e75251196010388870480a83c10d0ec2d1108bf4401fe57cb296607853a1772909cf5cb7408634a18d281e788fd09f82cbc25c84f1b0078000ce1b0360004b697036000151, 0x32afa20e120208749c101e1628350b2f4a313c4bb01394c27e0a9083ba7f0b9b958408060b81e00128e524a513e00271cbd2194068109f14e04e838130003380981300033a830a700027c8989f0007568189f000039f9ce3, 0x10e0905a22117e8826700376e220bacea1b9098d981394c27c538b142c07c7b01f000039f980f9d42d058a166793c40fc1516407c0042781a85e788a7000039f9cdb01f3a8160cb0f00a88687616938e63cbd84c6ce84ba1, 0x1a013cf587f164788508d8032000012f61b000207c0a8402c80000e1682c50b0f60fe00263ce397a1fe57cb296636008cb902200067011022001f980e05832c3c02a21a1d807ba19c731e5ed09992294628aa27894402071, 0x9c731e5ec263668628c0073c67c4b597b3cd536059ff40c7b009ca681427e9540e82e6a03f80001c028160cb0f00a88687616805271cc797b098d9d0974336c07cea03207a64b8b1542949e0c503f078bb0d202328cffb98, 0x9ae3646ecdf1c1386710e218a000673f51c4000674e01c0000674dd1ba0006c8dd1b2000eacda1ba000eacd91b2000eacd61a000271cd318a000073f318a2360e08d000fcde13d53e33c4f2cd89687b9023dfa542c8003f3, 0x9c731e5ec263665acbd9373cc82ea69ff174348000ba7502e8003f301c0640502c1961e01510d0ec2d00a4e398f2f6131b3182348098119467fe5a04718b4bcf1d181b085c50c0f1a000271cc797b098d981194604c628d0, 0x8e02ee398a417805271cc797b098d98d01a4134f880900f3610ba1021309c5d1ff0907b9024a383a6f28e061a547ec514075c26205a8c65d637c6cb536340740e8002a20740e8003aa4e86c8003aa2885100001012024000, 0x9b14bc0da172128109e3e8838410e92f2704288640b503000006b2b16a0000133d0c2000073f30320281602a1961e086876168884022510e437038ac411221c120bf4401b0334398701dc42c771180fa338a98d51b056c6f, 0x148e85e138a1a43046283727884c5015522a100000149c731e5ec26366060b597b26e798ffd4d030000073f30321200502c19605271cc797b425d08404a20603c02a21a1d85a0040cc1c61cc380ee214438dc1367c430807, 0x19c0740e8004307fe069c59492940e8000320280a01d0302e8201f101201d08018000039f982c05432c3c10d0ec2d1108044a21c86e0715882244382417e880360668730e03b8858ee2301f4671531aa360ad8df1c05dc73, 0x9ea306131b39f67fc0e8c53c13ea0601d00033a7c8c5000304628c10007567b8c50007567b0c1000756780b500033a7e0a200004e0b1ff140000690370c2001f9a1017481271cc797b098d9d2a426074629bc1a47b820000, 0x240480000e03202816251196010388870480a83c10d0ec2d1108bf44005271cc797b098d9d097422c8468189d403c048074202e8200613dc2800e9bc3c0f4dcd1d2030000070a29d403c048074202ea71cc797a2d6794f3, 0x97a5ec094e398f426673b708ce741f9ba08edb8079e39d54606c21714303c0e80021a061460c41b6ab82729c18f45045a7d03000007086102a940c00003205271cc797b098d987f0305d89b81394c27c090a703a048000ce, 0x394100003f301c028160cb0f00a8868764a2010388870482d1108bf440064390dc588224360668730e03b8858ee2301f4671531aa360ad8df1c05dc731480611584d78423436a690f2ac04327c2481cc1a874526050b581b, 0x440371620890d819a1cc380ee2163b88c07d19c54c6a8d82b637c701771cc520184561b5348795604903981906a1d14981409a5ac0dcbd2f6e85c501d32b070820402f26f4238e801e78e755185e085c50c0f03a000671db, 0xda1353496b0f21d00dab0526218920350e69f00e831838edc0183f1106e84cb6e9d403c0500001d38e63cbda12e866497937a0c47400f3c73aa8c216062001f980e0140a80202c4a21c86587821a1d8388870482d1108bf, 0x360000cc45032000090190011ea22012000fcc070149c731e5ed0999c028020660540b065a510e21c86e03e0d821e1cac40490e0448770f04343b08516823233c774422a45fc6a4411b056c6f8e02ee398a40320480c22b, 0x940000a16b2fa5cc26c1e096000073f3028028108da060331140359d45b82e21763e1280047a476100003f300e02671cc797b425d0cbba887481d0000281282596b06a000a88f4062000068e603a0000703b0741593e027, 0x19c76c2584b000ee5dfd4539e78ced0eb7c07cc2580001cfcc050cc4500c0108da03a0654701745a5254881b5265bc200e50689e8120310ac5e00a4e398f2f684cce742edc0187c084564ae1bb3341442504b2c20ac1b35c, 0x7d0410ca87d07452514426366798ee96126c0ac1b54d660d50258931201383081c6b81dd9f91c2f4324a6b4e5b43182387f056000edb410fe000edb650ee000a881c0eeb6c0e0004323283b8007686e03080076834c27000, 0x8ee50f584b2d41642d02b0000099105a00131cbec1731b080b984b000039f98b44262b02d047000039f9cdb01f38e63cbda12e860e1d2704480cacea169098d9a0c2ee2c42f2f406c000073f302938e63cbda12e860e1d2, 0x7e6038050300423686622802e5240ca8e45aa440da7a0480c411a7c10cac03c8b443630c0eac730cb25498340280d41d05604138e63cbda12e845e2690da1a0b787d080128cabe88384104a9d208a579c102b2d61347f036, 0x1b40c00002a05832c3c07621a0ac0000e0143300ca8e04205d168da0608a01014952206d3d0240460ad2f80a0000380522d0600846d017292065470cc450a440da7a0469f05a21b1860d00e9265260ac6f2ae52854015800, 0x49e97c4b992516ab84202a0000d41502c4aa3083b02a000038a4a7a06a08c2024f0be246a30350000385c02345a93c2000001c5253d030440152a325a0701885991f24c1d96802e06497d2799212eab94588406a00007021, 0x2640d40018712c0c80000e0ec9946582b0b60a916a390a95185c06212e1908f8801ca48cdb2d055ca501706b0faa587088b11ca044e1910580000702b05405d10854a8c9682f86217047c320e516648cdb0764f4b4017032, 0x65004c0000e12a65671cc797b098d981302328c2013809e2797181100076ce7840000038201957d04104a84a01f014190355c40c8003f30d4e38250007e603a5d0067a4461dbb9071c1f05703206a4b49e0b05d010000187, 0xa5c2be5d4d808936c038ec60ec141695208040c268b411f019830133cc7748304f12814dceadf0ba40a0505d0007f4169521422d04785d0ba0000132a0ba0000405d09e0010c8f809a000f882d2a42d04d88f02610000002, 0x3361a97e2fea5ce388182d2a52b17e8b411413427ad97ac2496d325010020000080a00200000d2a33426c4db0161108c3a871c7707805d4f23a58382d2a41005a08f80c04c830940a64016f813000544058f09a0460ee38e, 0x100010c8b6026000ed808010000a8be075e1aa9752d9a0e3a56426366770cb19b08336c03809010bf8169520aa04c452fd80cb647f9e63ba2516dd4d0a6020001510820b4a908a136b64098002a336e68007026659d7841, 0x76e00c550e337465c0993c1600a49896b0803f437cdb77403c040002a2100200000e03f60313212c125740400000380531530803c148002724b80980001c655f410412a044540fe01003cf8829010001f9995014c4004013, 0xf4f08e88ea7044685b8d63041b8d1ae280c124148007e60381624f05616c150300a80e032080a8c1888f8e536ca515715304eb40172b020ea5445a8924819d1606b0fa48cc8a810ec33d6426597b31e71ba199d424044c9, 0x17460c148480f40e8b58bd346608088002a24d4f889a3d8ef1711d1092122014e880cc0a633823cc4090a417090000069514d6674db2940d69c509c210524d44d2e209300a744ac98d425c11d20520000695121a9acdb53f, 0x16028d7482900054429829000039f980a056994185460c447c729230b60b1278270541501c0641006d957191502b40172b011641d44832010e854a15352a49033a2c0d61f43b0cf590655f441c208254cd85237a674088a8, 0x99d42404011992edc018aa1c66e8cb8132782c01483701eee98a86f2621000400001ce8671cc797b426648aa2780266d8ab42a5087eaea06e15c1b80074338e63cbda133245501370a2e87e96b20c4ec148290000381493c, 0xb60a86582c49e09c040231700ec43a8e02e4902b27d010001f980e05616c1624f04e1d93282a0140c02a5460701903108023e394919b65a0ab96429405c33ca99910d619d582810fa8b045907248a254a83297b31e71ba1, 0x2b210807cea3e3078b996e0b885d8f82a000039d099a376198ae16133e6fdae0290011ea8e827000038040b4070081140044a21c41208702e00008a7f02200120811000038158080403301c54616617c320b80100000702b, 0x845641496b0540e98e963054000073f39c6198040b40708a00b85b4368842a14952230c0e8e50328b54701b2f09e8120310ac0d1d0cc797b426673b70f8668dd95c0a20a4be96b00608d3e0865601e49302752837934a93, 0x39f98081680e00502b5de18c15800004c841580001cfce71cc797b426673a101005c2d8b40708a1109490a806516a8e52206d3d02406208d3e0865601e50d8c3068498330275283793485603aa4c72978014edc0187c, 0x192471a732318c0c97d82a00086477832000039f9ba19c731e5ed09055070e906602e09ccabe80102d01c0202088a0228540328851685b51c5254881b43630c0ea932bc0ac07b822d67c47f03608ee50f584b2d41642d02c, 0x369e811a7c43630c1a1260cc09d4a0de1780744302458e619648310aca4c7297804002a5ecc79c6e8684c263660a8cabe88384104a8452bc7481580f058798ee96126c67cdf829a9ab89aa1f412624027061038cfdae17a, 0xa2709fc0280b05a42d013001379c702c000039471957d02542500f1e3015e082b0187388541f710e08161e4a3750e8e4b77527d81580070ce310702c00061c6b82b000fcc070081680e00b85445a16d109490328a147291, 0x55804c003f301c0200b85b1680e1142212921500ca2d51ca440da7a0480c411a7c10cac03c85643630c0ea931ca0d0931780cc09d4a0de4d20a815cba00cf4a6491876ee429702c71c1f05703501e570dd99a0264f1ac3ba, 0x8ee0461588c07d19c54c6a8d82b637c701771cc520184561b5348795604903987452621c051957d1070821bd2f2bbc4c07b2d63a0c001b000fcdc704a230fa00b80001c0205a2214360e00b854292a39488c30261f436914, 0x4501e0868bf4411cc520180da9a43cab010c9f1159240e61d14988702e06e6703a00cedc0183f374220bf96b17a601b701d000039f9817074e84040b44360e0098300a8010102510e48851407817e880868dc0e2b104486c, 0x230ac4603e8ce2a63546c15b1be380bb21b1cc520180da9a43cab002063a0282400003807ba17823c41180001cfcc040b4070080098300a8011288710d91dc08c2b1180fa338a98d51b056c6f8e02ed108721b8b1044a1b, 0x230ac4603e8ce2a63546c15b1be380bb8e62900c22b0da9a43cab0248028e907c838294ae1bb33411828b200485acbe9f183ce2c0f81f000038040b407004c18054436010102510e437110a280f02fd1007158822436477, 0x3e01a6e38c83949c139983206f4ae19a6bc07c001d52da09c0000e01e0205a0380260c02a1ce03eeddc696b03c7c40f80001cfcce752e01e0205a21b0708a0100130601503c10d008944390dc4422fd1007158822436477, 0xda9a43cab0020028034dc32afa0ac00c6384280600001cfcc040b44360e1140200260c02a07821a011288721b88845fa200e2b104486c8ee0461588c07d19c54c6a8d82b637c701771cc520184561b5348795604903a293, 0x4561b53487956049039aae04607cd280f0e8090061ce71a7483e15c334d801500001cfcc040b407004c18054436010102510e437110a280f02fd10071588224364770230ac4603e8ce2a63546c15b1be380bb21b1cc52018, 0x4d21e5580104564900500f04607c154bd98f38e671610534243e3b732a5618e01f000038040b407004c18054008081288dc4361c910a280f02fd1010d0e2b104486c8ee0461588c07d19c54c6a8d82b637c701771cc52018, 0x4f88ac9208703e05e5ecc79c6e866703aa1206ddb80307e1f04417f0525ac0180001c0205a0380260c02a21b008081288721b88851407817e88038ac41121b23b8118562301f4671531aa360ad8df1c05d90d8e62900c06d, 0x3ec80b015f0c6b78190ed68000c001392ba07c001391d206c0000e7e60205a03804004c180540089443886c8ee0461588c07d19c54c6a8d82b637c70176884390dc5882250da280f04345fa208e62900c06d4d21e558086, 0x6000074e398f2f68481d04603c040b44360e1140200260c02a07821a011288721b88845fa200e2b104486c8ee0461588c07d19c54c6a8d82b637c701771cc5201845600c1a06d4d21e55801017802a648a51542342301b, 0x39f981d04603c040b407004c18054436010102510e437110a280f02fd10071588224364770230ac4603e8ce2a63546c15b1be380bb21b1cc520180da9a43cab002002a5ecc79c742401995838560e931c2c25ac0f1f1, 0xc07015010000073f30140205a03843688408a2804004c180548560103c2511184345f8710e43711003e0d8b1233c771122a63546c15b1be380bb8e62900c22b03a03c11803048030e738d0f8748ae41c14ac8023003, 0xe4ab92703c51aa94a51cb5180100001e01000c9381f0000200d80e0081500e83303c0023d23303a000050030c006c000030260600000d19a04c0001001c2d00880000654808000006030060008f5154060000100391400a, 0x3e05c07c0545659086869054000070220100780d8724a21508b81d0480000f0080401941100003c038330200000280700c0220600f8030440101303d4569395710d0781a546919026000070154505485a0130080881303d, 0x4fa0696144f062a50dd96502c144142af7f0720a00830080009c93006200018031060000a8c4e062000a8c4d060000a8a2a0580000902c024000160300580023d4480600023d4470580001601202400222c460580000700c, 0x4fa93872004000fcc0401b0180400701f02200c0501803c0800b82301e01a64bc52b90145713c2314b852bba9bc0519002a0080e42a2a552c0640901d04a0b8160d40f21c624c4a29248c6019a4d312d2729917913072030, 0x720a00001903c038388190000500c819000074018e40460000d81149c074000160265240d80000c0580992f02e0000a01b03a058000130101500a000008e8403000026010020000480380401b02200c020390a807415949, 0x44000030303a40c4000300080c419509060000024e3064000024c7062000024bd0600000302a0486f417000056090142a50480000f80c01c8ac1580004a0580f8c003e0000a00c04a094000230320a16102a00004c0180e, 0x2c245cae32001200266d3c00e01c001963b34f804d337294d5c24b5797510f880700e001cbba7a634d404b943d0f2e0c9f1714024000049d40e0000040740dc0003406a2541b0000460a13e8350000514703400003811104, 0x2960e80047a2a20351a152168938720d146a0bc10a1f5229f44e9210782194a2ca5b00143f21e0c00255c12356c5414e22c456300058005ce93813009000546694c695942673cce7433a403bda016111db8090f801c003a1, 0x98d349d0ccea12798ee96184c6cea680775a74820b1c2ae56c8800111402c5f26a00a3511507959448ccfaaf13aa4d4c8815840e9771bf37a24c4835c3280edb384e038cbd9f8b9192cb00080098d2b0bd17c6700ec003b4, 0x6ca014000042d601c00003008050008010011e8168154501811984c0020040047a2a2034109494685485a24e1a287c1992746a3011702f8891162ba281c80694a15351c9862344889312a25c4c89c9e627a2b0c045c32cac, 0x168d0a90b449c39010cdb09818131009034014918d45700140047a01a5462244588d122248d146a0bc6abda804e86694c6959424e94db9d087d47196082a50218754f28b85f16f4e29a94996100ac716515713ab08df9bd, 0x680d49f80900004c0203503600c0303200a014001db19c014028008f40b5d795232c2286abda05e055140b449c0987201a528182a4039466a156103322e10c02aa57ee6f50a00900a000a09c7106024001518f4354cb041, 0x6620340002502c4cc048000200384d808000038078050012f0188177d00881b19506e0e1c100100e7c47f12000a0242ba0b5ca02c0421701a0540080002206df9b3502a0000b01328c03400008064298040000085cc05800, 0x40025e01705c0040280800e034078020020000501b004008000026b20080002301400c0c81a0140000b01326803c000040540245e80d000024104490120000a012012000008059b6fa01103601002406808000fcc0d811, 0x2400001011022000150240606e80880001e01c0380000a03c07800008078048030540341480f0000200800e1a8034000080060b0018000560a14b008000008028050000c00307c00a00000802004000013b7004000024ce, 0xc5700380000401cf88020000081b80200001c08802010008000080480280d81604afcc41008000030042af0100000401001c1e404000024074061530180000f80c45c0300000a030a5009000004048010000260581812b, 0x40000080f016004000020080060f001000018078040080000217d0080000380800a0180300001a0a8048030400781905100c0000280600a0000300d0066680300000a0200400000c0a8049bb0100000280700e0000f020, 0x100400a004040076bc004000010060040000301a6400180000201002000040078138040000040100200002415198]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 1581345 453408 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1965 95 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 453408 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
