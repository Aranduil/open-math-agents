import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,5,4,3,2,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 906868) = true := by decide
private def ptags_0 : List Nat := [0x5704b0004f04b0002f04b0001f04b, 0x6d04b0006b04b0003b04b0006704b, 0x7c34b0006e24b0007324b0005714b, 0x526710005e471000524710004e4710, 0x5ea710005e871000568710005a6710, 0x5e48100052481000562810005d6810, 0x5e881000568810005a681000526810, 0x4e4910005e2910005ea810005aa810, 0x56891000526910005e491000524910, 0x556a10005ea910005aa910005e8910, 0x526c1000568b1000568a1000526a10, 0x526e1000568d10005e8c1000568c10, 0x5eb410005e921000527210005e8e10, 0x5626180059c6180055861800594618, 0x524618004e4618005e2618005a2618, 0x568618005a661800526618005e4618, 0x562818005ea618005aa618005e8618, 0x524818004e4818005e2818005a2818, 0x568818005a681800526818005e4818, 0x562918005ea818005aa818005e8818, 0x524918004e4918005e2918005a2918, 0x5e891800568918005a6918005e4918, 0x5e4b18005e4a18005ea918005aa918, 0x5e2d18005e4c18005dac18005eab18, 0x5ab118005e4e18005e2e18005e4d18, 0x5eb418005e921800527218005eb118, 0x4e4520005e2520005a252000562520, 0x56852000526520005e452000524520, 0x5e2720005a272000562720005e8520, 0x5e872000526720005e4720004e4720, 0x5a292000562920005dc920005d4920, 0x5e492000524920004e4920005e2920, 0x5e4a20005e89200056892000526920, 0x5e2d20005e2c20005e4b20005e2b20, 0x527220005eb120005ab120005e2e20, 0x59c6280059462800554628005e9220, 0x4e4628005e2628005a262800562628, 0x5a662800526628005e462800524628, 0x5ea628005aa628005e862800568628, 0x5e2828005a28280056282800514828, 0x5e882800526828005e4828004e4828, 0x526a2800556a28005ea828005aa828, 0x526c2800562c2800526b2800568a28, 0x526e28005a2e2800526d2800568c28, 0x5e922800527228005eb128005ab128, 0x5e2730005a273000562730005eb428, 0x526730005e473000524730004e4730, 0x5ea730005e873000568730005a6730, 0x5aaa3000568a30005a6a3000524a30, 0x568c3000524c300051ac30005aab30, 0x5a6e30005e2e30005e2d30005aac30, 0x527230005eb130005ab130005aae30, 0x5e4a3800496a38005eb430005e9230, 0x5e2d38005e4c38005e2c38005e4b38, 0x5ab138005e4e38005e2e38005e4d38, 0x5e8a40005eb438005e9238005eb138, 0x5e8c40005e2c40005e8b40005e2b40, 0x5ab140005e8e40005e2e40005e2d40, 0x5eb440005e924000527240005eb140, 0x5aab48005eaa48005aaa4800568a48, 0x5eac48005aac4800568c480051ac48, 0x568e48005a6e48005e2e48005e2d48, 0x5eb148005ab148005eae48005aae48, 0x4e4b5000562b50005eb448005e9248, 0x5a6b5000526b50005e4b5000524b50, 0x5eab50005aab50005e8b5000568b50, 0x5e4f5000524f50004e4f50005a2f50, 0x5e8f5000568f50005a6f5000526f50, 0x5eb150005ab150005eaf50005aaf50, 0x563058005eb450005e925000527250, 0x525058004e5058005e3058005a3058, 0x569058005a705800527058005e5058, 0x5ab158005eb058005ab058005e9058, 0x5eb458005e925800527258005eb158, 0x4e4d60005e2d60005a2d6000562d60, 0x5a6d6000526d60005e4d6000524d60, 0x5ead60005aad60005e8d6000568d60, 0x4e5060005e3060005a306000563060, 0x5a706000527060005e506000525060, 0x5ab160005ab060005e906000569060, 0x5eb460005e926000527260005eb160, 0x4e4f68005e2f68005a2f6800562f68, 0x5a6f6800526f68005e4f6800524f68, 0x5eaf68005aaf68005e8f6800568f68, 0x5e926800527268005eb168005ab168, 0x5e2f70005a2f7000562f70005eb468, 0x526f70005e4f7000524f70004e4f70, 0x5aaf70005e8f7000568f70005a6f70, 0x5e3070005a307000563070005eaf70, 0x527070005e507000525070004e5070, 0x5ab070005e907000569070005a7070, 0x527270005eb170005ab170005eb070, 0x5eb178005ab178005eb470005e9270, 0x5ab180005eb478005e927800527278, 0x5eb480005e928000527280005eb180, 0xb9062010b1062010a90620108906201, 0x94462010b9462010a94620108946201, 0xbcc62010ac862010a44620109c46201, 0xb9882010b1882010a98820109188201, 0x944a2010bcc82010acc82010ac88201, 0xb48a2010ac8a2010a44a20109c4a201, 0x944c2010bd8a2010bcca2010acca201, 0xbccc2010ac8c2010a44c20109c4c201, 0xbcc83010b4883010ac883010bd8c201, 0x99ca301091ca3010bd883010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbcca3010acca3010b48a3010ac8a301, 0xa44e30109c4e3010944e3010bd8a301, 0xb50e3010bcce3010b48e3010ac8e301, 0xaa0c4010a20c4010920c4010bd8e301, 0xb48c4010ac8c4010ba0c4010b20c401, 0xac904010bd8c4010b50c4010bccc401, 0xbd904010b5104010bcd04010acd0401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb50e5010bcce5010b48e5010ba4e501, 0xac925010a452501094525010bd8e501, 0x8a506010bd925010b5125010bcd2501, 0xb2506010aa506010a25060109250601, 0xa45060109c50601094506010ba50601, 0x9c52601094526010bd906010ac90601, 0xb5126010bcd26010ac926010a452601, 0x9a507010925070108a507010bd92601, 0xba507010b2507010aa507010a250701, 0xb4907010ac907010a45070109450701, 0xbd907010b5107010bcd07010acd0701, 0xa452801094528010bd927010bcd2701, 0xbcd28010acd28010b4928010ac92801, 0xbb1451108b9631108b163110bd92801, 0xbb14611093965110939451109354511, 0xa3964190a3564190a3944190a314419, 0xa3147190b3165190ab945190ab9a419, 0xa3987190a3967190a3567190a394719, 0xab948210ab9a6210ab9a7190a39a719, 0xac9c8210ab9a8210ab988210ab96821, 0xbb1493108b1493109b548310bb14929, 0xa3568390ab9a93108b1693108b94931, 0x9b549390ab9a8390ab988390ab56839, 0x521020004a102000421020003a102, 0x439020006a102000621020005a102, 0x641020005c102000539020004b902, 0x6e102000651020006c9020005c902, 0x521820004a182000421820003a182, 0x3b1820006a182000621820005a182, 0x5b182000531820004b18200043182, 0x4b982000439820006b18200063182, 0x5c982000641820005c18200053982, 0x43a020006e182000651820006c982, 0x642020005c20200053a020004ba02, 0x6e202000652020006ca020005ca02, 0x5c30200053b020004bb0200043b02, 0x653020006cb020005cb0200064302, 0x5210a0004a10a0004210a0006e302, 0x3a90a0006a10a0006210a0005a10a, 0x5a90a0005290a0004a90a0004290a, 0x4b90a0004390a0006a90a0006290a, 0x5c90a0006410a0005c10a0005390a, 0x4218a0006e10a0006510a0006c90a, 0x6218a0005a18a0005218a0004a18a, 0x5398a0004b98a0004398a0006a18a, 0x6c98a0005c98a0006418a0005c18a, 0x4ba0a00043a0a0006e18a0006518a, 0x5ca0a0006420a0005c20a00053a0a, 0x43a8a0006e20a0006520a0006ca0a, 0x6428a0005c28a00053a8a0004ba8a, 0x6e28a0006528a0006ca8a0005ca8a, 0x6ca120005ca12000642120005c212, 0x4ba9200043a920006e21200065212, 0x5ca92000642920005c29200053a92, 0x53a1a0006e292000652920006ca92, 0x6ca1a0005ca1a0006421a0005c21a, 0x53b1a00043b1a0006e21a0006521a, 0x6cb1a0005cb1a0006431a0005c31a, 0x4bb2a00043b2a0006e31a0006531a, 0x5cb2a0006432a0005c32a00053b2a, 0x40006e32a0006532a0006cb2a, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7ac0000079400000784000005e4, 0x8a40000089c00000894000007bc, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0x9440000093c0000091c00000914, 0x9b4000009a40000099c00000994, 0x9e4000009dc000009cc000009c4, 0xabc00000ab400000aac000009f4, 0xadc00000ad400000acc00000ac4, 0xb1400000b0400000af400000aec, 0xbb400000b3400000b2c00000b1c, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xdf400000de400000dd400000cdc, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfc400000fb400000f9c00000f84, 0x101c0000100400000ff400000fd4, 0x1054000010440000102c00001024, 0x107c00001074000010640000105c, 0x10b4000010a40000108c00001084, 0x11240000111c0000111400001104, 0x116c000011640000115400001144, 0x11940000118c0000118400001174, 0x122400001214000011ac0000119c, 0x124c0000123c000012340000122c, 0x127c000012740000126c00001254, 0x12c4000012b40000129c0000128c, 0x13340000132c00001324000012d4, 0x13540000134c000013440000133c, 0x1384000013740000136c0000135c]
private def c_0_0 : List Nat := [0xb546b22dc960efb6e18a27844051a6b54005f6bdafabf244385f9a6052fb0003a119d9b5400b16fb606bc002bcb557d5f400caf2ccac00d6f63d8c00d6762d8c00d726bd8800d675bd6c009822840f61, 0x60893051a8af0005f6bdafabfb547dd90523f32c7a8cf244386e982280146a365001806303ad90005f6bdafabfb56fbcb0ce33de56fc7cb54005f5b875c7bcb0005f4e83a5fd7107cbec005f6bdafabf, 0x1d1c9b6000bd6cab60005f6cab62f7b5ef8b26c6b1ec8b28005f716c02d5c1f02c1305c1af9002d6b56d60017dc0d81c0301b54005f6f9beabcaf6bec0703afefcbf6d53f07d14b64d94e9278446e9c7, 0xb1ac7b22c9b32ce7987d7248b300df765b019d83052fc1019a070336dd8d236fd0017d6097e1a6fc002d4612d4001e6b3de60017db62d61af091d1c91f70075302c2306c12fa0017db586baf2f9b607d, 0x726fdc01b0618de1e01360f01764d210db76989e7bc3d05d98c00003a4497bf010017d1adc919d831303303d9a349d93a4187bf000017d1ac6760c8b6603c66834bf18d234766dc48131ef130005f46b, 0x1e01b7b5b7124bf76478000df051b060c6705000bc598c00005f46bb1ac7b22c9b32ce7987d7248bb42d2b53006e18a3a4e8279fd3edc737c146c18319dfd0017db1ac7b22c9b32ce79ad0b4ad41ac7d, 0xb39e67f6e6ba6eabb2eebbc6b1f5c9131b0618130500013033bc59a0f04c0017db1ac7b22c9b32ce799fdb9ae9baaecbbaef1ac7d7248b628141e1830d1866684c0f2f1050005f48b629b819db0618de, 0x1aed8beaf7be2c6b1ec8b26ccb39e61f5c9051ae610763780f679b060c68050005f6c6b1ec8b26ccb39e67f6e6ba6eabb2eebbf001ac7d7241460c670f5b0764de125ed050005f414bf6c6b1ec8b26cc, 0x629c96a0691c83a71f023f0df0004c1d8780017d1d8b71cd8b6e41d1d8002e0931d9cd2498b6e41d1d8005f46a24dcd1d8006e98c0784c0017d3a0e9711ba228cf62816b28732e1f4058005f6d6af08b, 0x794df0017daf016c32cab547860d8a1a4df058005f6bc05b0cb2ad5c17041e0df6eafc13c72229c7689bf1ec39c08df0017daf016c32d5b2878bf305c10df338386ff021cc6a1f1c860c005f4cf2e093, 0xc98563d9979475231b706c4acb0c07c5f10017d6788a67dbc0fde50017db581405abf07dd4c0b0bc1306c2309c29830017daf6be07c005f6f9af016cb0ce33d8c6fcdf1f1ea794b607eca058003f0fb, 0x3abd002bd7719aaf84d05c326d9856644a2e5f2af400668330c98563c75231b71344a7cabe000416e98c0604d7b9da2eabd002d0b49fd0017db1ac7b22c9b32ce799ae610de03db063068104bbbf19a, 0x72c7e2c8967407e000ec29196724a33f1e87e47e7f4005f5f13b0a4cb1c0658431a4946a5f10017d7b1f23f0a372cb271d951c81b701f10017db1ac7b22c9b51846baccb39e67c5fdaf5e6002bd6c186, 0x28d9a104d02e9ba631990604d036f37a458725f52c8206a6f41f8000cc3263185664412e5dc1344a7c8a3001d4b9ae9baaecbbaefc01e661186038330c9a56318f664d12e5dc05df17f5ec7c8fc28dc5, 0x28c00612e6752e9baaecbbaefc007e68c946199a104d06e98c6641879c22081e31f8000cc32631992589465894001d4b9ae9baaecbbaefc01841f80f2ed8c1f800752e6ba6eabb2eebbd84c02f21f868, 0x711b20017d68ca02c8b4695c510f2cbece83f1c471c8a0498a71400bf1b1049c50017d68c68106fc6c5e5370122306c6c9960fcb46f9cc1a9b20007e799846199a1a0416c5ba630dc37418281f07349f, 0x2c5aa0fdbe1f073721cb0017dcb0e93a01b7118a229cb0017d63196280b26a59510f2c3a01b711f31cdc5000b42cd966ec005f47e7998468ca30cc322518c6158f665b2715961b1e510f2c6ece93a08a, 0x751b08c6a5b72c44a74daa7a05671400630417c46f27dc47cc4d1bc0063df1731a76ec3f715be1bc6f0017d1f0731a9c87c4005f5b21f9e661186038330c9a56318563d996edc51bc976ddcb10da9, 0x348fc089e2798005f41405ad6611e6c27081fb06c13026c9cb1a2fc1bd9a105ba6304c060a003dc93f0227e5c50017d72c686c87e79984038330c98c6158f664411bcdc698b21a49e6599e7a9c53f06f, 0x2bf07d846003366986b99f1689f5ba6eabb2eebbf00bc8d1341ba665db062f3082f479c0f035a86ccb212dd07e8fb12c000882078c20001f1601e63740f6c440cb0e93a1c47d400601a8281ba7b0d1, 0xbecbccb1c610097265ab0800008820becd2cb020001e7061ba34b2c78afb3f04b00183b581405abf07dc50344a002bf07d846003366986b984b6b80f79ae9baaecbbaefc00d02e99976dee0344a6cc0d, 0x2ec112cc4b718e915f2c7a8c0044002cdc61502508de77f0a112c0064cb17299404411000a02c9ba64c9610000602bf07c206603c345b0619ba04ca06a020001800cde66180f1983c6bd8512c2215020, 0x3f0fb6e5d327c54001986e9c43449f669d30d04012c003a4e8710200017d602bf07c20668330d198bf0406a0136c066681af615ac045ba3a41c6ddd62305415c23635f97ec69285930440004c34bf033, 0x6287b1a5c71c8540002508de312c006199a0f03c00180045f10832c12c33668d2799ba3740f061ef044007c5a26019812cdd6a0a0101ba0d0d16684b000207a8fc3ec4b2805474da62c44b0032c7a842, 0x2ec48375f1689c413b2c7bdea108ea1edbe7098d23010001b07b448120002c89664c5400180afc1f046e6ba6eabb2eebbf000f034770d0665db3444b7a4ba04c106cc547b447040005f6fc7c5a26fc42, 0x108000d0337a5a5095c92c8b464c1a0017dcb18c0d2fc6e81c04db07a5f1375bf7a8421ecfb5fda17008c1fdc1639fa068110017dafc1fb9980046e9baaecbbaefc003c0d2fc04033071ba344546a013, 0x3484805c54002bf07ddc6ddd6120816c1fb7c420120006ddd61dc817a048001da754557b1c928042002bf07c1019d860f5ba6304907034bf04fcb01106842758ba2f9ef0680007025724a0770d06644b, 0x15047769d5156fbcb043301ea698fb2c4b274c14000540cc3263d8c1241711c487f0531ddb77588111c005f4d22fde27a47b0918a1dc0019cfc15448788d2120000cc3263d8c19c42124477b0fc155e2, 0x5ad7b66dac7adbb771fb9adeba2e0baeecbb6f0c0096b8590128005f414689b51cc4800016052ff05000052f5bf816002bcb5814b16f5bdaf805000b581405abf07d831281019d86069980cc3263185, 0x1917e3701f6004c0d1b82dabfb999a64ae72f8a4115f31fc000517d05848191a8bf17e1c87bc784ac7dba15077000165f5a814d8012045191a62d5cf648340717e2288270c54001ea71ca614c000517d, 0x17d050203a0737d0bc0017d050166a06b600b60400d281ec6e8d2669e1094a4001d403410000160341003400058146007709dec0d048191a8648b5698dc1fc81128a1001b57d851204005f41405872, 0x1dc005f46b24cc06e9bf60d94000145f4ce2dc9269dc860c1ebf18a1646971d830017d7a9b816469699830017d050731a9c869c8a6e0b6245ea69859300005f4146a06b60072291b862878078bc040a4, 0x3717e0d1922d0b5641d0089ec2047f1287700016698532d5ba6489c0cc346419b25982001a8afca429994298005f414bf1a81ad801e0a12f01029800078a6608a1001806a01f1dc277b01e286bf29194, 0x288a20017d05016b5ed9b6adbb76deb81e173c9566ee168000059986409566c0005981b9ae7ba2ebbc2ecbb5820017d058777b0a61f71fc78b4001b57d045298005f414059a807d80120641dca660872, 0x145f6dbb72dfb78b40017d050166a0771aed7b66da22c1f6d4642d0a22071eb6eddc7ec0b06deb0ae0b0d9e1b990b84a2002c46799e000145f4161aed7b66da1f71eb6f1f608e9c01a03f8fd739f9, 0x6b07d7b0533a4506e1a62d49c648df6b832621990f83f0f8005f4160519122ec0b0599b0ac36788d684660f9aa6f8980f8005f416604fc140fb1ecdf6997e26c3474d922d5ae000145f4b4b76e0b79ac, 0x2dd90001802d038620005f48a6201e5f98a0e038000145f416229ea301b8b5cceb64dfb6adb62000689bf0e4b4002c0b0498002c46799f19066000145f416288dc1cda81dc6bb5ed9b688b07d90b84b4, 0x1ccdc0fb0dc530ec54b71f5b962dec14d90140cf5f9b80743e000160517d288dc1cda81dc6bb5ed9b688b07c3e1b866b0ec2262db2dc7d6f1ec259900f8000597d051a814d881aed7b66dab6c7d37c81, 0x28abf0681f661da6d84261832080336158f6672c0448c349be6843f04400051f1259ba6fccecb07813efc28800050b824c3d725d515496000145f4731f1f61dc0005016c4c66000160517d6a07722ca2, 0x14059f1069ba631bf060b72498469c390fc000517d33cb824f2c724783f18a1c86971c1a00014044496e83d068cf2e1ec3f0557881100016044496e83d19ebf6601f6183211d85068000501619df1, 0xb46d3b506761834bf04f165d706800051f10441a6e9bf33b2c1e04fbf011000140583f045f1afc1f6107e6c9cb1bc20668416e98c2800f724fc089f904400058110febf07d8472c6f668416e98c0603f, 0xb1ec8b26cbb36cfb4720b4f21b532219c960f455c8d86125e2c90fec95f8c98173ab27625c27cb281d72905c00050116e98c069bf3007813efc068005f414058ce2dc9269dc80e6c6b1ec8b26cbb36cf, 0x269a66941211c0005832664330fddf085e12fc426959626842000bf25da510800058942eda30fc00058670f58677d98154330c8217b199784bf6949a25d96068000517d05811c781a33cb824c3a726c6, 0xc85827da5735bb2c9a9038005f414080e82787371df4374410001605c1103868106fc7859a0900e0001605ebf07c1106984618330c98563d99109ec168fe784d179447658971b1a568c0e03800bf0b2, 0x10849108000517d168fe784d26e0721a5a611c0005016750a03a5d77a843348dc376fc7859a735c9048fd27df37e4eb068000501605ebf07c117501a6100e105d77a843348dc376fc7859a7b1f40d012, 0xfc00058170440e0683f10cd2bf1e166824038000517d0581105dd4038a03a41a11dc9376bf07db81a5a61a1861083d0fd840fc005f41405817afc1f045d4038a03a41a11dc9375b81a5a61a186661dd, 0xc483ac40521df117b1c91088b5f8437d8513ed7f14c6c074ec70df31c41264843000146e1ea2d86c00014370b714cdf10c00058650fc527b07711b0dc383ad91bf284cecb04200016c7b1f119ba0384a, 0xc5f18c671ac6f1c60b00680fdc7466160fe7d0453a1b47a8121b800059926699b198005f416050521941f0fc8b1aed7b66dab6c9860ac2c02c36819e3f46e7383f000141997d0583e1970dc530ec3f15, 0x60b00680fe3f71d1bdba2f03d7a9873706e1b8000597d0501fafc3e10c467b052c5f18c671ac6f1c60b00680fdc7466160fe1948b20d7e1b873371a17a84506dc31bc000517d0581fafc3e10c467b052, 0xf86510c467b0520fc6e0eadb6e88b5f86f1c4dc698262783e000b16e1ea244fe09de165c99099d2098007d1cd27c71000160517db5edab646f0017d058140f843119ec14b17c6319c6b1bc706507ebf, 0x25db86281d1d400050b625c00699c7168960017d1a8940017d1ac7e0017d22c770003e0fc1710da8291b52c994699c71b8591d4005f414139eb760732dc200406e001806300e10c00059810fc000517d, 0x6044305c11039d46e8e9281c909efc1a05a619ea75c1c095e9784be09c00058270d1ea75d866684d160be7a42700014370a2000142dc98000145f47325c000f83f1d4771f9a8725cd248b1251b962c96, 0x1d0203a044228737ad7e1f2ebbb2edbc300344bb669b10d03d6007c00016c34bf000145f474260000f83f1d497260bf6a07e24dbf1d4001d4972618b6e4a20f83f09c771f9c9258916e18a074bf00016, 0x6e8e937c00050dd338000fc6f0e70e1c0a500014375ea2e2dbcb0df338700017d05016604dd1d07c6e98c130e93b30dc39880e0656fd7e698b70e5a7295c37cc7004d920e4000517d058b8b9ae7ba0dd, 0x2fca53b188624ec0001075011624005f4141d043374b8301ba6fd8362000260bf29443338df040ea3b1babf1836fd8525c94629a772091165c73b0005f48a61400050783b000050b83a80005c11039d4, 0x698466e8bbc0182cb0fb1ecd2085e45f99a0902100016660d22709b6698f785df08421000523edd363c00050dd2ec3d6c4bb0018962d8b00016b998b00075260ec3a9ba3a58962400620701bd8900098, 0x94330d020278731a8b3730fb001932cdd1654232cc000f89b09cbb000750f83f6a0a41f8b210c10035c7281ec6e8fe784d1091df0889b0001666024000145f416606d7b66da0e470b9ae7375ea1d065, 0x26800058145f47410dba2e02534598035df088d2040dd7a9b822869711a26989f16457749d326840000145f4161d01003443375e1668130d033096fc660403edea15da52ccb16b5d316425000145f443, 0xfc4b10c4d0709a3ec0005986268000517d0587410c25268fb06198610d00f19904c1c12de912c00059980f03c000143741803def06000058d234598774183ec000517d058251d0436e8403458666033, 0x14064785b415c57001c46884563c003ece92ecce7a81f11abf60018198130d08260800209e9208005f4142097e19057689b41cc820017d22882689c311482000e92ecfb07c46afd800601c198fb000bb, 0x52576ac6bba8d515912e9223b45d91003398958f0018b6243f0fae726039085823498b000145f47415dba348005f414058dd7a8b8b9ae71d18063c8a1cdb815cd26685700014058b80d03304d983457e, 0x5bce5398e985c530017d059a807d6f14d90afee6b9ce61408960048150641eda65f8b50d192140005f4e9395a814c501508b22217140005f4161407b6997e85cb52219260034140008a29955d63aeab7, 0x141ba7646b1f6d7c7ad9c7edab6ee6ba2ebbb2edbc30029873371a03f9ea3a01b06c005f4161f71ec7c6b22c446997e2d5cf6488306dc306c00050165f5a814072371b51fc8922053c53152047d14000, 0x24c1b000165f414110481918006da814450b9ae7115eb1ccdc081a6cb09c110005bccf32ccacb0a17b0fc3d8f587c500017d0581b6a16f22c6b224881287d7b053c370e33ccb32a13110000597d051a8, 0xe800050165f41b1946018844109c914b17c7b18c7f1911b1a6eb1b0e80ec72e6ba2ebbb2edbc3003443d6819a3f8583f71d61cbc7a8dc049f46d04506c005f56f22c89222091100007da806c4412abf, 0x22c68169860e83d750427a8dc7d1cd27c3a00014278e871df4370420017d0506b22c6c0f5c7244b1629cd0d0762dd977781d0f4000517d1ac8b370b67d1cd6281d1386a5fc3d0001414c4f751b87a8b6, 0x155867dc3412442370b67d1cd6e01d248766741d00014bf1c9698b1099cd65c762dc1d778420017d0581406d810eafc09c6b7247d2208922c531c4dc698262783d0017d0581406c276046b7247d22089, 0x3a552394d888c1d000143681b000165f41b6041d6a06b2c980120a4699c71646e65010034a07b1ba3f9e1345df66022034005f4160501b606c6b1ec8b242722c6b7247d0eafc0f5d4b2ecdb46d3b5067, 0x1203f0e4d23981d128000e83d109881104b114480017db8c4500016b88440017db9042000145f4dd1d0e9080e8278411cc6a699eb69c590f40005ae50e80006c980840e05c116e9d43981d08800050dd, 0xca98f9922d4e23d955914f04c45c4e9615154979ac84f0022d9212c138009252e12a2b130005bd5203422128003389808980128bf294103a9886e84c60efc6fd8525c94629a772091165c7088000881b, 0x3569564945e48961515e578ac8580023e8dd6515400d645315000d828314c00d785214f47d232dd3b2bd334a14800ce73ad7852d234ecef4bd34530034fd78511480090f5614400d735d140008fa28, 0x1ac481098803811111ba114182806c0f06704c1c0d1a57a6fc3f8ed2ccb11b9d36e0f9165a725dbf310cd8743a0017d1a46e000145f4161d1810398c05d840cc0f28c6c001ea71c9e1ac004f12aac464, 0x1c8450018b2edc91f844000750f89b09c427503f1f9c91dc961ac9e16826bf0260003e0fc7e109c9108005f47d10800260ce3b03a0fc6f0e421348707a9800606604c1c0d0820e8003b0ce2603a0f443, 0x114a21086f1f9cd7509f250717adb93a4eb6e072310cd1d84f0016f3e8ee874760003e0fc9b09c7e724777e5c02007200077260427503e0fc262887e1c4e96e1cd2509f725c37cc832f9e11bc000517d, 0xcc2b520400cbb2f1fc008c9064426a1f400146465487b001174167d4b12e8c8580018b62756d626049b5bd6763d86288f91e13c5014b5f150551612e549549211741405132328ae77192990e8262ec44, 0x9597bd623ccac9c47103d6e6c998501fca114b30ac28c520a30032d4aca1002558f32b99e6d24c7fad330270004362722d5c8d89224c00982764b492002275965622d178ca5b4e88b002319693522c00, 0x8db30ac2b45228c47267292972955e5ba799a2aa2dd5128c002d4b68e64095d622dc008e6405a8b6000a6420b2908b5001645ae572c8008ee79420a6001725be4e29400cc2b45726720539290009557a, 0xd63353716490952394d888cea00330cd3323700032d5f51e8e33c00cab2bcb4ca9f1541474f32c00ce73ad234ecef4bd34ca0015554a7c2fc00d5b60930bc002555e97b8f32b28e288b9661fca15064c, 0xcaa2d9b1003e8002c5d3165402ae3441cc43ba723e8f229e1c82c362ac00500ab8d21941cf29c8fa000f5a56855bcf6001715ca953d4000532acacddc04e95c46336e8583d6f398d59af62cb72ed6f2f, 0x694ea97a263d8ab63e6d2b4f23e8fc454ed0d8360021929ca923808871073243682c3600014368e65bd28494dd3a4fc9da7c8fd6b90952394d888cfc0016f4972a4bd31a955490923592af95d3b3f000, 0x4daae5512c924fc00014548d8a95541860e2ac0005128981724972acae6dcb667420e63681d9096b475235908e95ca70010b43eb6238009325559068000144972a4222b175283a4dd7a8a02c5d316468, 0xcab2b4a1429b72dcbb2f4222b9817299d5f37701354a72ae425ad1d48cfc239008fe57a115ca3731ccf36cdf38526b65cea3add3629c004972acad2850a6dcb66099d085ad1d48c8e0223f95d079c92a, 0x400fd00232999003f00005125cab2b4222b4a1429b660cb57229e36d60bc9335f398dad741dd6e4247564954a7000144972acad2850a6dcb72ecbd088ae605c8a7a0f35398da3701d5924229c0005125, 0x605861d00e63034bf05d071e9281a53770103ce97a85a2cc69628b174c596d0736fc3629cfacb5235c96b5fd7f0005c19d28494a78c8fd5f8fc8fd5c42a67a3ab64b545a957f0011545a325f80089e5f, 0x60474038676198c0d01c7a4a0694ddc040f3a5eabf05a2cc69628b174c596d0736fc364222b17525cab2b4a06829e323f0fa42b2dad97f24a85ab564516b35fc000517d05925cab2b475088ac6819c46, 0x8f257d7d152a4ed0a75880b5b2c35da5e6d3c8ad864310017159e7624a7aab5555464b9f907614000517d059088ac4660467618740398c0d2fc174ddc05283557f5c46336e0f5fc000517d0591d48c46, 0x145f416119811d00e19d8663034071e9281a53770103ce97aafc168b31a58a2c5d3165b41cdbf0d9088ac176618d265b7231bd0ecb96918e1b45d4972a4a1235fd8529e74a0c538c8925bd640c56b, 0x4972acad084a1230c44699e6d9832d4dd414ae3b3d5715ad3a95c682383100014377013786750d4411a3b2fd329f0d84ae6b474d5ab60e184460001437701378673a8f611800050dd1186cc043137831, 0x36a7c07446000144972acad289da859816f398da0ba42422298e5310b8005501d1472d32b4f0b8005f41405b2acac74604431b0676181c37701378a19b5430b9329ae7c354e53622083815179fe05400, 0x3746cc04de19c4361834bf0e97a85a2801c7a5a503cb32c5d3165b41cdbf1a5b8495284205d0c6422fc158ac360b81d5c572354aba967c5500f000465c4db24a859e96f3981d0740005274a0d545bce6, 0xb66da0e5ea1c2e6b9c21600d206066070130d08203c000517d3747410c0f37c3d040b81e1babf1836fc8a1cc6a629a772091165c703c000517d1d188afc1f12c11039ba7500f03c00058145f4746040e, 0xf89b09c427503f1f9c91dca27347127cb1250e96e01d1c8eb70df320cbe7841d00077750e96e0a2168fe784be7cdc6134eb7008d2188077c956a46117207074005f488054000517d058743740fb5d81, 0x7ada669c59040000517d05c7410cdd0b8102e1836fc8a1ccc01a9a7079c8bf18a1649171c1d000145f47405c11039d46e82e05c0032cbf9d9715ca778e6a533e6a03c3e26c27054260341da0c1500075, 0x6001d6e82ec370e0e0b40400005016074102e07cb9857b9c2e074005f4140401f1d01dafdba2e01d0016f1946018a1205c00058145f4dd1d18110c17075ba2e010094d16603361840080e8278411cc6a, 0xbf32c155501005e855bd64036778e6a503d679a95b562b3040005c572a9417000bf55010a15715caa504000550cb2fd6fa95710426a53958a381000010034100017d050165be771d0dd368d804017, 0xd6a9ed743100356d5c2e0035bd6825001555501714a778e6a5494ff4926a9cd5b0541d51d8f9381e4aa7e08358d6b5cd7420001155f8554bc20002adacd18078000342207400d2051d274ad3f4cd3815, 0x11c33000175be4e0558f981254926a9ce8a585404aa7e0c5155fa4d4be488f9699043a0f87526c260fc27114a21f842725cd7509f250717adb93a5b8310cd1d8723adc37cc832f9e10c40014a36d615b, 0x1c9c00705a3f88d202fc785a177c120a8d0305a578019159ab06400670198c92f0b0ac80204274c686819000750f89b09c427503f1f9c90cca21c41a3a447068001d43e26c27109d40fc7e724961ac9e, 0x1b8a974db870059265a76dc97231bf6f58e2f43b08da42b2193c8f19a224584d39aa21384230001436027001554557e4be481dc981086f0f89b068267503f2887e725cd1c49f2c494394e9134eb7ac9a, 0x6419000192ec233b019000192ec236e80e0fc39084d208c002ec480380e000192ec27339554557e4be485527d8ac20394e97a8fb6083f12c6c10ca003867c04490609a378240d1e9696fc3f8ed2ccb1, 0xa4e9e975428caa0438240022b5ca778e5254926a9cd5f50136a4cf59754244632a810e090008ac199d972041520767763d2549273a052a08c006262b041545545205e600816f63c500942ed601593831, 0xcd1bad935ab2b35183300111a45079cd259f28d51833001164557a4ed6899e529350b5c572a56515010fa5a9fad9574d6b30b0008ac100667608f478f23559348d2424055254926a9cd5f5295050136, 0x153405415f92cd47500b3470cc2c003489f34ed2b4c0cc0040676459418ad7250234455299de3941d139ce819a525531464468e42c2c95ab84d42c00140459418d1135f9019d82c0cc2c0014050511, 0xae14a46eb60e00050919412664350ea8eba52939adc3b00347912320b142898380010154e764582c0d8f50ce3b8af474ac2c00276d47500ccf58ee2b4ac33001539d9154b17e89e3150e675710fa8036, 0x9142499d5f9a92598686502349c838912320b12c89819001154350493e9143c380001908f479162b04348d263c9d9725c42498686501350e02400234d1f48d24158f0384562693d420ee694450e99aa1, 0x898bc93e4c551725b95ea682354b5f9016a58a550e26d5012a9a281ac5220ec00d675a4775d0933f1390da72b94e0380033acf33ecf424003489f349495409a0230022b040199d9715c823d1f4805749, 0x104008e756d60408bf5c500259ca9a8c16e936844104000239982405aa6757a46a626a4b2489d50d10272a8e9a4116c9065951938ad2b95e44000064502b99a12310000066674426a45b56d611798236, 0x1023cd20cb14635d2759d691ad712c9110dae538961624d6290ec009803b5c570a601945b5699d1045d528e646901541018f9b4410904e58b3f43655ad13810000ce62cd122e99e6d42c24a6f3fd0342, 0x14c008ba6099d7257a6349668502339ca9a5b847a624d410499d6914b175a7c4b0010e41291124005a95e5a15cae047002639a95f11800d1ccb91415550400026099c194591744356d626a0ed715c298, 0x15c1799c460667d9dd0257b568da3d9a22e5c05d5014e8ce72a6aa35b8499345e0023f8e1661740099e601183b10152065548fcb64227757a6814d1415c0099e6011d728b84b502339ca9a5ba4da1104, 0x5e17063e4da125ca610450a6f9f92a1780010152066768fcb642263041724901da067363d2a15c00066679803b1015211857179254232acae6d918b6cb90295f2f9d33556a8ccc7330ec000ec4054a60, 0xbb5918000101520ec1917a769386098c10074310c4000643b1015217a4e49508cae3991a405b90248d62a2a53cd657488dc4f47f9926b51d42aee31a850e1800005e63495088e646900b640a579d162, 0xee26508cb9904e9b147412a14350ea4c6600356cac57d612a1fe9a5ba4c5c2989368450a2fd7135d6e552073046d0dad06500281ac522188005c57293c5700057550520c72ace42e18050d68310032a, 0x8b14213a985c2501894755aa19a10d4393fae866002b5a715c188000ec190c51645f561ed549d85798d252fccb8e6402d8621962c199425c2980c40006431459171ed549d85798d252fe39d5a4c5ba50, 0x356d623f5ca2fd71400969a1956cac4650006654a390c41914a469f4504590298c105c96fd6a4e0b869001528e4310ec1963d6f98c669d95491a7d40866001528e58f5bd6ea6a4058b392da574587b, 0xd20cb0563510349551169db5815f59d6a63d711a50a985c24f5b962a6a40960234d939542b1aed4f198000c43b065528e64019869552765c8b68fd16d586550a985c24c5ba9a9412a502818c67041066, 0x5bb5fa6850500259a28e5586d0001919914d603145c4054a779da3f5a9720ee985093bd72af09469a6a305ba4da1104a066953111ae06a002764a94092a819a15ea395693684410690003b06466d1e3c, 0x101520c6779d97298c6a40a7d8fd6a5a2af1b43b5c25e50aa15213911d14a8eb7a4d2a5013692a70959041c00043112a3c6d002761a9701b6361a80006466453580c517101529de765ca3f5c047930bc, 0x9da3f5c96a98c6a4086d9f470a61424ee6e97a6550073a6aa3ae1601a80042948566371cc000646645c40548319de765ca631a9029f46d8fd6a0ed705a25eabd42a8548a3c704454c928700001919917, 0xa60fd04358d68750006a550521401919917101520c67d9dd140ed424be379d500d623d0951b042af98d1d1c2b91d10e412a3aed2a5b2781d4008c2474a8740014e51e8e1c0000c41919917101529dc3b]
private def c_0_1 : List Nat := [0x595424be4e1d23e9fd6e4128a1a8001d46a550521401919917101520c67d9dd14d62368f4255c1650407093a635b91da6a53a29409a27044504aee564d8700006a550521401919917101520c67d45075, 0x41281a4d4643a9c1dc009b2665210eade93464750004054a7763d6e9da53a29549f5028b23d509398b6574126c99a7f4650e52eba1c00006466451170c44054a77296630ec6a5527d1d5028da3d1c170, 0x93c78000190ec311991445c4054a77296631a87063d6ea622d5c0774086d9f68797aa15510a8fe8f5a9684e556abe64acd19add0e5324a1dc005c22d63d6e101528b236941548fd6a5a0474e6af95475, 0x13a311f47f4d4811f08200255d623ccad7a958a31f09c47103d6e5f9b2661407f14b5fcc054a31591f0009557a5ef588f2288b9661fe362f35f1435b472671dca411a42a60a51e2979dd291f00042102, 0x8ee422292c8b6324e9379544f0023d8d96722800d580441a791395120d2c8f6364e16795a5aac978220008b6314a4830035691a408e52c1396f8c64c4d48b9544e00356d6359caf63548581ee404b12e, 0x591679548c002298e52922c0013f56d60824b62cd732d0972b2080013f56d62459d90349b63d6542cae2dcb48200356d6260d8526d8f59cac4f14644cb52c8b44f00356d626049b63d862813c8222117, 0x5c6b428ca30014a54ab94f97c9aa2bae240559089dca300257971632780094e8a4109d00356018914116ea289900356d622cd7025cae262323b45e2f245415016ea68960032d22c91003565bc8b45e42, 0x4963b299022db35a0e5756a8cccf3119800248310ec004e53dab431000190ec311991445c4054a77296631a98f1c07750a2c40a7d97a6b995541ce3f28d6a4ed1a29019002b8ae512290005523f8e13b, 0x29c00066679822e118b719a4c5c470298b691a3f54ca3001705c6a81c000118b74972bcb47f1997205d7157e39a0d089096b48d1d95e3f1a953ada49a9d005728d5cea3add36198005263f42c6a000b7, 0x50a3b9e51640a5797a6b9953b09073cfeb42b0005098f29e3b9e51640a5e994701cd532ae3f2ac00508b64ecab9dca63d564908a44f4ab001725b962a6aaaabd302ac0063d715925e909029a90c5629b, 0x4c0b82e0009d916454f594a3b8ad7054a955ba96951302e6405a962ac6564f0b9002814591541e6843d1155a67a38b895a5b4653eae8b90013b4f2b12e00045516924b40018f4226a43158a6cb00023c, 0x2ac00065422acac5c9718e6772c2425ae572f8b44bcab0023c454b48b656508bd2f800107398b18f9d93b8fd162e5448ad722e234a58bd546778e5079ce6949557990bd00281ac51f5a688945072f400, 0x99e2e436a14415f8acab0033a63c1917b588b14299e2e9b446ced259dd725ba3ba6aaa45d104c2409187058b609575f0e05e000192af4f05cca8ee79459028ba7d1785e0033a064ab8ba6d2d33b4b041, 0x2e82a340c730da5671e0810950c8560b5aba5ca80c2022a0005f4892240092e8141cc10005e8b51563c198ee79a61175c0b68e6405b962aaa508f25518946cfc249b104a1e934751b43510ae4c00022d, 0x5ae3c2a15f562b52a0006251515d175c57263e6aa852503d0d9903e26c1a098bb5183f114a2224421be931f9cd751077249f2c4941c6507ace63a4eb134af861b81c9f02688d2005a3f81c685dfbf1e1, 0x9dd625baafaaa5053075412931d4002a05e8b58f065725c6399dcb2909089aa71119589929c49282a4d0e530ba57650a1d0030000aa2a75bcba0005e2ae2d63c194562c300575c81745e774b64230564, 0x9e63b40a749792d8fcb62986d30c00178c0a6170066798eca82ae2d63ea11d50242a749792d8fcb65a13929a77a3d6e5a956aaa87abe64acd195311aaecc10015c5c22d63e2c8d92d8fcb65a13929a55, 0x8eca644a779a16e5029a2a0005c4705c0a6a60b64be3f1d4000645e2aca8302985c0c130cc68b2361d52da723f5d1685f2b8178005c23b63cc38b2364b63f2d9684e4a644ab095677588a4ad94831800, 0x9284b002a3ade934a9404da4a9c256410c0000199e5258ed0297a7445a8f9a140a6aa312d42a62a15744b0026712c6a12c00066798ec5e2a24c4090c30e8399d255de8f2a0002a0b68e64095d622a000, 0x70c43bafc785a177c120b4d0321a5671e0810950c0f70a1a98745c0dca80a000059ff2a000930a812c4b000198ee7940a5e9d11617a35a0d259dc4b57a675092da62a18fcb65a1395aaaf520c04454c, 0x92b2e561465d32f93330432b6add780dc00625728e4171d5254200fa0e420f89b068262ed6b0fc45288421be3f1f9cd751534b5c927cb125071a9cf57adb93a4eb135406e0727009a8d296168fe23480, 0x4a6774932acaf2ecbc8b41e34422639a95fa3b304d5125c5589310cadaa52a17a2a00057e675ac374f5299deaf4910754e8e8d24a5197429148a7eb64e4a80015f99d71984f5491074b539cab2ba3a34, 0x9852441f2acae338d32e4232f98e6a5c4f557e8e56330cc64ca0f33cdb37ce0374b63f0dc0022d299dd2441f2acae34cb908cbe639a97157d12a968e56147cc24ca0d35432b62a23f54eafa011b2a000, 0x924b45e9152a1d400064a31d45e8d44b5ca390a0a85012a306829050712c004da3c4aa579e6825c5723d56b985074924acaf2ecbcdc301538da74ce336cdcc1002b0a011f300000de732a00022ca8, 0x5be399d8a30667341d248d253a39125d8c32793dad97b5eab8ac14b30c005be76a789250aa5a5ea01d54b576b0302b7594c300167592b31d40028c191784b2de639a84605d58a3924a0a731d5403d44b, 0xabeb8514d1000cfcea2d42a66a71009af3bcf33dcfb3fd0342340008b34433c0093958500c64aa8241d2492e41a39124d97695eb3a793931c005be3ccb564cae420551224a95a795b3180012e4e9a958, 0x4bc080024e94d6e8e6282793d512380643b31d254224201e345ed40ab66b54cfaabd3b01c0093a535ba39064a68a2389a8c3560c7cea64cee2c2c29b90808428d0590d14bcc7000b48ba574eeb0ad17c, 0x3ce1b31c008e6405883b0024e8a23894c9e5ba399dc070212d0c4070024e8a1444a2639a95894c9e4f408502738d230491124328cad91c0200093a535ba288e33a9922c2c29b0833b90808428d0590d1, 0x10c48afc6b0f40e0441f6e86c3eca006067c043c378347a5a5bf0fe3c8b32c46e74db83b85969c976fcc93121b0f000625400f8262ec3f114a21086f1f9cd751c927c941c5eb6e4e93adb81c8c9310ef, 0x354005be6a9cd585033a33e64cec240764259343d04cf002612b0d3002288e24e4c4072b0ac00189512775bd6e8ae63a69408b1029f665550d02b03b31c983b03c0fc3908582348ac001893b0ce26140, 0x9dd0733d2503d280403e26c1a098bb9083f114a21086f591231f9cd751c91c49f250e93ac4d6e5b81c89a3105a3f81cbf1e10b4c88102a2ca578e17bab65554e49abd3b355409be693f10e33c003ea6b, 0x4ee55278e14126955d11a3a9e5249900356a5d655a655964e1410e59a4e800111576a0394004a936ac8e10035659167954df001414a40733d04368dd000d8422735022c2c0da0022b98d08360006256f, 0x9a16e44556a2a8e47d49adc0200356d622cd7025a1676550968996f37cd33850841e739a68a505574468ea79493740020b56d622cd7025d8d26a16765509654f2b8984f2649d5b8d3298dd37eb03a11b, 0x3a000d5903418043740098e794b8820035613c82009435092d248998ca3845d0620e639204e0080024b6140d2d8e09900082d5b588b35c89b63095269da8554d542589900c01008558fa55374a62b0d3, 0x9a0543a1538fc5d5aa581500018358d675b3a0993a000264921c12e0649900060d6359024ea9fc991c1548fd1e5aaaf2640054552aaaa85ba4e931703a80040c099fd0654a3b02400930bc55b5f99050, 0x91248544990012e064540000215c82d5b5849b59cad283740101904150e85c0f1a632d22d2c264010022e4b54350a385c171a60f100356a1a4ca1d6e3a000d5801d6359caf5b15d438bb2d22c505075f, 0xe240544235794fa4c38000571523b20b56d616a58a3f8f35f5454e50c9c99c3844038001514a85e5380093f5693255961623dc0015f561c24c93d6e942aa26504a1cdd95658588e80011b476b037400, 0x5fe5596178add4c601414cd8f0ec3800229a815e6000050e671753a5ed1b442b95fc00436275722d9809350d7e5ec00a0759a32909f146270000085720801150e854e814b356930bc93d6ea1e623dd1b, 0x99c57d598050698a85704424f14e3f14c0099d8fcea2e8b66d4373b0929c5473f0ed3300057d5a985c24c93d6e9429a4122d8c540270000085720801150e84b1538ef56d62810e170a61439ca675689c, 0x40c542ae3b909714e8680180000b5615c82004548ece854d2c0e09c50e6701853cea2e8b66d4110dcec249069c4673f0040001a670089c14d418c5044364a14c0000b5699d3314d5c89d044340601800, 0x2dd079cc38000025c4bc14e679c95f412a18cd0d2ac00d5b5849903d6e451435f14c00009712f35693172d62610e26749905d6e451435f0e0005ca9757d5ca810f2ca3fae5680e00000402d5a2e8b517, 0x11c6911c008a2619a1335797f00233a89114cc00d59415012936298a6a775c16e930e800002d5b5800e27421702f35f1435b49a6711e77985292ac0000b565c57293038505402ae3245e458cd2907677, 0x8f35f1435b0951d9a8465628e0e0004b153004060e05345e3b8ad2e01800005534b0060e08200b569163f2ace811cbc5c05da62554b937298e15fc530023fd5a4500402d635f14c5015267094a69857f, 0x4e65514e2b362983a2685c26144a4ca856e52250a69114dab70e0008ff5691402d61715c96b930bc12b5f38450d6d260dca8a04b55467714c00019434b00100b56d61178ae325c503930bc1524259068, 0x942624118100356966b2411519ce772dd8100356954d86029a5b963a1a779652654504a05800018b3622bd5a552ad6e58e619643c31d800035694104a1e784994e2ac00019434b15300402d58389163f, 0x402d59534b00650c3863e2d60d1740e2b1505e909648f151a064b410060012cd58388b58f0194354c0100b583c6458fd39955805c96b129812ad63ac95153a7749928d666a9915860c00d5a5560563, 0x478ab53963ac8380000600402d59170e12e8ec709093a1a0380000145f56ce98f01a2b0e23c9133b5910332e420e0000080145e2b5c58f01b56d604c129039085e1a15192d04a0a814752dd666d0e000, 0x14c00d7ce11435b498379c94e001262987089a6757cf146cddac26a4e8f1000a6d5a551a0e190a7245d078ccf1003568b0382ac000180100b5663c383c62e50d424b62d9163f4e655600685c84aac181, 0x5aaaf5380000b565c64c14c4a5524514c00d58025c64c2c8bc5c83801b58ac0535e91b8fe57d652dcad4ecb4530035600971930b22f1720e001d625514d2d53b2dcaf5949a67524462d6619dd35536b6, 0x3765511d2d99d493aa775895ead847003563a929984ea0035614c820180136181d6038008702f35f1435b37655932a88fd688fab06017911eaf4a447001549155253a7760400549544ba7f8e23f0651e, 0x11d179096b590684748111853000380180100b56d6053208d860470930478f245cb52dcaf59498dd99d49602619dd35536b611c005895ead9800000600b5600453361811c0bc930820e358d7c50d6d26, 0x8eca6931179a16e11d5eaa9434cd2a3c4002ac02d59524a5511c24c1a1725baaa3740014e611a00000b5614d528e6a75c2269312e128d814c0000b56d607089a4c2f24f0e35f29850d6c25cac7f3c543, 0xa06729a5465828e5686545e3f1753dad865002402d865194004a54122e7736068000ab00801018dd1a14111d178ad7214e7714c00018ab008685c8823c52b150478ad061a000008061a172004abd5870, 0x2af5c094684ac708eca654d179a06957a30a391155a69935041a0005c1718ac19361171c26854d5e44869a3aa35cc6800356d6053d8d2600a265c1712af5c09541501298ac198c29a1c1531a16e93504, 0x3560180211d2e1c24c0e14150c01d623c9172d4df2bac3594991b99d4960261299254911857e72ada944d91196402000ab00853899711962f1a261298d84ac53000531962fd5b58d8d2600a265c171, 0x4b85491527415179c66a986774b14a5013554244ada349ce91471191250dae8060024245e4554d2d9d6808a10849e7f99d5c5369100800d5b582ac538f235cb72bd675a49b5c15001009178ee4259001, 0x1940059570d1e3c0e280911424b95498e6a59c5319550abe7f46065002b8a4518194008a10d11e9dad536502baac50e4aa5d8d5175be2914c00a66a257447002809c52e0e0008f2355916fcb72b00954, 0xd6b5c194824692549c92150021a12c97e705c1415024fa696e19400ac07093cf75b9389c1415029a1a000d5b58cb72bd675ad72358f0015bc0615e4f8a492505404d5279ce589c66a4911c4b158a2065, 0x8b18f1944aa012549c9299c5743d5ca4468003568b18f194019b12c50a2e9b4095bc4aa01274192890a8637c090008249d064a0091300900001d5b481962cd267b9b12c19400d5a358f001d632dcaf59, 0x922c006751a1424b438495279fc9215151a04abac2b25a11918b3f1a000d5b58d651a476552ac00d5b58027598b18f194018b8682092549e7f24854544708eeaa45d6e93c68003568b8019d75802759, 0x8b0090906854d2c99a2d18a712092e50e2e4369dcfd649091715c3b546a9ac96302400007568b0684b26697d53d6009d6465091272ac921515c99d4317951a06b246655cfd391886200356d6009d6465, 0x4b1429d57024a2849c82a01545492b9fe6a4152451c8b922409cd6d4612019053ad0620006502756d6359d6850d7cbc0065f99970249279c4384b943506289c10549088a090d4a8471880019401d598f, 0x8d6445be2b3767a054f10012c4ba2d9093737400548549fd281a0000052c9d542188091975620a80551524ac5412a7f9aa4c51d70a36284148b922405b52014c530000919401d5b58d675a1435f2f062, 0x969364dd11a8d500015047e70540003de619a150d5b588f52c54e6e8b226aa52749b5c5a560096b756692a357454000541534beae5a53ca6550000f78e2a9405699baae4b150002769812f3dc001823c, 0x261459014566e3c4609a1504b1538b6278c6705f92b43d433763b9597247983aeaa247d694aa7854000ad546aa6b15a583002619b8f1182689d27d545529fa4b90a3b59d6f5856d5caae63e4d54256, 0x40e759fd45a328d56404000559540445e58921785e55154ab2010008f80492405549544b9119fe32a8d1e190040026898516405159b8f1540b48f9529227f9f51e5512e8ca2b5bd6163c64a8e3444550, 0x10008eeaa1e16e1e00015d6490908618009fe9151585000011952c14c6802756d61274a35b9fc504a75f984042f0058ed0601000538708a2384b4050026e18268984a55bd615c98f24950d624cd6404, 0xcaf2d1ff30a38dc50d4214e554e65724e66a86b45d91ba30530014250d7ecd657408fc4e575acc53000650275618b2b1fc01d612c50a7514c680109299c705724c2f28dd7f301435b61586298780ed51, 0x501299c6771a0928e12741a8ca3e2b58573a8c68003565c1729329a5b8680000402465004389fe704a43800001194040e06899a5f18809d5b584a0921c15c930bc99f5f14c5061b5b298780ed510e000, 0x4a05499ca614c3b15000d5b58024650040497d702f35f1435b93266570680e14854c62128571e27150e67414b28fd1c1f120386b64cc57003564a18699c531e00000404998385215397c62024659c141, 0x436a21507ccc2b50e0004dce1150001a03854c010126697c650275618b2b1fc5424a384a1059c48222c4e9012e50d0d5b52011c782053613800aeab253078000680040499a5f18809d59705724c15c82, 0x8b6270e226955650e00089d5c5f9164052b9267652c380000919401d580497c6813952544385c057930a6aa96e22c040006513951548680e1530040499a5f0275618b2b1fc928e2a94a1055767122143, 0x97c0489a665646502756d635c0972b1fe2f505404a63002e9f9010e4d53d95838cc2b502c0095c385d6658f2269545546d6552e4d1904e5bd7122e889d9050e0009491722e2f5b941a684e001759963c, 0xa455d532a90e000d5b5802404d7025d8e261940197d7002e70504ac9c49649e8502c0002c048980197d70d58a60e24e8e0df54e42a010802c0002c048980197d70d5b580275c0946525905a143800001, 0x75613a3834d532967f3a84e00356d60090135c097638986500496a168449e809e5530e26a5062f45c4e90a554dc4e0017059d6590ab045d538e04e0015b0e038000389866858438001404a69f9dd61, 0x9626194015c171a2684298968bcb74a44e0000bd5b5802404d7025d8e2619401138705c17154e89a22848ed275b896aa85d8fc69546552d96aa693715d414ed7f02c00ab4a45214ca7c570000402465, 0x8bc8b505299aa401a1204d5102040b002799096d1a0001884e02c0489809194012316f37e3822e4254d08a00620004e02f56d60090135c094659e4a64a22f22e85505405ba9a1880002f56d60090135c, 0x12971a10620e27f00400012260246502d2bd5b58d8c1949e635c44a93b5c09401a126a51d52cac7f4162f901204d4819544e5946200256ad10d1380019409d5b580135c0972b1fc0b13862a164e4a105, 0x5c277d5b5814850d6d269fd27094514ae7198e6a56d470e161a352f52e9e11d4002c00007569e48a2964245c090000407c040018b626bf01000d5b580046502404d7226d8c2502d545492b0652798e6a, 0x8f409aa91d4aa9f5d68dae51b194004ac19188004a6619a145a395e536760e000d5b58004521435b1452702d524a62f9840902c00d5b58004521435b49d260945191a770252b02e63a104a02c0000636, 0x5c0e85ba849352f4127202c00004511d356d6052140258d9111968ea4d56a1570a124d4106500001144628f756d60521435b0251d909121d11145ca50955ea156e5586519400d5b580045214025d6c51, 0x909089a8c39c55856d409922da701e43abaa414b46eb0194004a2639aa719cd5856d26502908b69c4386500356d6001148500975b146368f47402c3891a77188094764245c5d294659a141500aca6870, 0x4b43195c3b196779f56f5b9628ae63a629aab50249d40476360668a8b565aa904ac0a49b14b53119ae831002388a12d5124e196a55be2b98d081940001d078a2384b43195d425124e19419a28a658d64, 0xe0000045118b56d6052140258da3d5995e95e8e99ce15cd43a8c690000114756d6052140250e277918628f75b0251d90917296361740b9a0311c1663a257509384d667ae14b1940001e285124e8e142, 0x49d2602c25146368f4094ae7198e6a5093812971228a551d61a1117a366896d404344702400986774a4650000bd5b580045214025d6c518f43818a469dc094764245ca5195121a660a154314d6e3869a, 0x9195102e298da3dd5a2e175310e0005bd6eaa80b00001146368f452d5b581435b0940b0e12649d1c194091ee469e6804a5712956f222689c2845156150a8d9a90d11eb51500900356d600114850d6c38, 0x1c170a22514127e9a5274751ba0693ac94b4feb81f0000047b14646546aa9e40963c0b8a6368f756d6264d64ab49eb258c785c166a2257ad51b1387c00276981311e0000063b9088a1a40063c011ec51, 0xbf1e1685df3088f0482f671e0718320a456255ab804ae0a40062c04260ce3b0481b01b10c0e19c5f18dba26b0104cd78408c000018d9711f07c000011ec5191951aa80963c7c55d459e40b8a6478da3d, 0x1ec515440b8a5310e078d5a2c1a5069e48aa0ab23008840e478da929a90d11c8c26c1a098bb11045288421bc7e225cd7509f2c4941c5eb6e4e93ac4d380e66e0727009a850c9168fe3d08d2001c1e61b, 0x3a4eb134e0399b81c9c026a143245a3d08d0707986da13083523d9c8283218c920d400059842480063d584429d0bc000047b1a4389198f1455102e291e1069e5310a5584429d0a4000118b624019198f, 0xa6a90e18f1ec0b8a478d5a2c1a5069e48aa0ab23008840e360be929a90d230470d4290018b624040047b1a43863c519195102e2991e36d589b068262ec44114a21086f1f889735d427cb1250af1c5b9, 0x248004c43123c00986774c47c000350258f004518da3dd584a5bc699867745e2e175311e400d58098b18f004511ee465440b8a4381a47c1e106a0a7922ab23008840e880a54350a710d4000045191951, 0x8ad3a63e9d1391b1f69113800435388b57b1f53a5052b8c64245c7d0025b1390d58ab81380063d5643e9d24c001e435d58098b18f006368f75850d428ae2da61175c05d1f16e23e689c1562752699359, 0x2ec44114a21086f1f9cd7509f250717adb93a4eb6e072310c93b8f486cae000018f7560262c1e43524a2e45e2b4e8511f50d96cab00291ae51b258000243524b568b8011447945e3b54a7724e7d8f62c, 0x8b9178ee2b5493a9f6775ba5424e6813947258ab99d2749a895c0472b898338ec0f4481b043038111ac676e89a3eca0060130d1e9696fc3f8ed2ccb11b9d36e0f3165a725dbf310c986c090018b62426, 0x8db5663e2c8b9051ee461a679545715bc2f91e820a6299a9249448c438262ec44a8845288421bc7e735d427c941c5eb6e4e93adb81c8c5324f03d21e0a4000118b62401146368f7560258f8b0351e492, 0x451298d84ac35000090063614b56d62674a0291435b49835416285c171a2429000018f667d5b58148291435b470510972b1fc81498094a2361ec8b9e5712296f3868411c350018b6240999d2800451, 0x4a170a148c00356d6001148500975b0a409146368f4355c44e1a50845c5d9387950d411d29e41d5b56682a5151530ba230009a958a3926a02714bc79000018d8355c409147564ac19129059384e00009, 0x8b1428b54363c09004518d87b918385464702d0e8a4921e2935c09c97c960012840e71248000a409004518da3d14b56d60500972b1fc8c1ec8b919295462f91c0b50d424e4832050eae9369a5049c684, 0x249c50e678b9052ac00d5a2c63c09004513604a1a50845e6a8b95850a9c2700002401146368f756d60292318f8b14350896361715bc4a1a50845e6a9c45d5608f99297d652449a8aa4d5d23000d5829, 0x4e267ae1289e68222922ac892001424e666a808146d35ae0810000900451d598f8b0ab1ee460e15191c0b8a42f50d424c62d99892412810bc00004ab1ec690e0098da674a2795c42f13e920bc00d5a2c, 0x2300002401146368f452d5b582302f1435b0972b1fc920d44e2ad712286917628939081e4815069e56eb9a491b20400139171a4ab000011448c0bf56d605214025cac7fd6c098f47b919295462fa8081, 0x1d588a296b9440ae000018d8352ad718a0920000114636d5929918352ad710c4310000900451d5874231414a646139071a4da23000d5b58004521435b204098f62fa78351397622869ae50846e92, 0x228a5a147d436b0220af00009006368f7569e528476852b97052e4d1750d2bc00ac2a8230ae002aaac96923000d5b58004521435b204518f48c0c6a050938ae0921ec8b91869544ae9e6aa4756cac831, 0x2401147560c5750d474a794150129a7e46438ab41c033680300356d600114850d6c098da3d2bc35138ab2488a1a45d509434214b9c6b046c3500356d6001148500975b146368f47b22e465440b2bd71, 0x415179b6601a759495705c68946eb8ae51851eb40c400d58038b081024011463d0c50545c7d4346996c194e8310035600e2c63c8102401146368f62e1754250d4b361712284a5bc8fac2975943100081, 0x1ee460e15102c7d4362d15651220f75c003000010c47b1a48100c38440091f6b8ae48a48e791f400004510c64654647d58038b23d4e22d9991b4127e1f400d58038b009004518da3dd6031271434ea2e, 0x9c431000030250844a6a0e0001a40302431155431f438421129a83100117434961f400d58298b90d154001a409004518da3dd5a2d155424e22e959172225a9b5180c400004518da3dd588100d8f8b031, 0x451d58311ec4e63e2c128d850c298b90f0a40000c0900451d58690c62c1d0354211241d11a5031003568b001146468bd290d4001a4030240114452d5b580c4500d75b09429509430e2465168e4a126, 0x114403919455442f0a4098d8389e6825c52413e8d0e0000045100e465140949528992679808b578380002f1a40900636299170e17150e280c4000a403007561ec4e2722c0bd4343e2e0bc0000c09, 0x56c03001054a12697a652997156e4e9a964152b99bd1f47907970030035600451024030bc690a62c1d03541d1142112a50010002900c0114452d5b580c6465143850943a7266a84505df5b0968e49829, 0x1c4e9398e4858350017d21c31000011955e294ac9e63b9b9020bc000072acaf2d49a65978031966e505404a67d026a34314a56e3b0a400445608a80900001cab2bcb47f49b353725e9952800ca13626a, 0x5dd0f0bc38505404a44ba8c07444290010f298a55de953d64e8e14d0d66a4224259c7548d49ab4380018b0d498338ec0f41b0500e6e8e638e220d400050d6050006258b098bb114a21086f1f8890c5d4, 0x15000180059ba652b1701c15a9d5525523f5aaaf4781999d4413c000072acaf2d4a54000cd81882f5c44b05e5e2d02c138003632aa142f45ccf8d02f000d830c07420cf0bc00a372acae64cb42918a8e, 0x250e93ac4d6e5b81c89a3105a3f81cbf1e10b42a3220406800004654a57298e2b45902cd66597a7d371705684f4d553ae23f1505400054a2266a453b8b9415005515000a6aa2580550011e99d3b51298, 0x37335070000118962f2acaf2d1fd40138542b1178d01a260ce3b03d1206c10c0e1ac676e89a3eca0060130d1e9694fe3b4f22cca92b61907000625440f89b068262ec3f114a21086f1f9cd751c91c49f, 0x298f5071052d28e9d94b0a400510a593835070000072acae64cb68d0a41c4ad449a29e00ca6a38f542e852943500c0000429a372acae64cb47f07268a7aa000cd818a8e3d576a14f79a90890a4959100, 0x5d438a78540032a2956f4168513800cab2bcb4659b8353d42d0b400006638ad020d400cab2b9932d4ad440a4659b82a3d42d0a4000072a2956f542850b4000063b9e5020a800005449932acaf2d4ac03, 0x3632acae64cb529501284166a9cd078aa340210c05e65a7d26139535324a02000a36755744e00029cab2b9932d0b4d83d44ea54544a1059aa4e8e15b12a65a78790e02d002640a42d00f2acaf2d18a8e, 0xcc733020000072acae64cb4030a42d4a4081942f13a6597a7d1cc03000010d5012944e0028e5d6650d56f5ca850bc000072acae64cb42d4a5400a4033600818a8e0bd755717205c66996a70b00800001]
private def c_0_2 : List Nat := [0x5c4a7560be9a8b240a420a4005bd560d6685102f0032acaf2d188650a96f5ca850b4000050149c2951268985562958f8d6794ac290000149d010d44e9a87c5624563c650a4000072acaf359af2d1ff30, 0x3f88d20086bf1e177c12718956a45c01cf63d463820070000163c030a4b05626a4a010909643572a0b4783dccf2d00701c000052863c5e5c4b54c4be0b40000408ca8290b58f0be619dc7c510782fc35, 0x735d42c4713a4eb134727009a168fe23480212fc785df049c6255a916c638182d001644fa57040000118b6240363d580a4089a92803c9b098bb11045288421bc7e225cd750b11c4e93ac4d1c9c02685a, 0x63c030a72a01d44a54f50b5058e01006d3290807000019d8f74c8b40424206c2d000010118b0b498338ec1206c06c430386716c636e89ac04133520d06c000118b6240126c262ec44114a21086f1f889, 0x9da525c0070000100c2901cd851295299323558f0232a8e2458fc5d5c15251d3e4eea7ae41094a564082d41e4a4c05751978aec1000294a2d570b4000050042a89a79285ce9f4c24aa050704000004d5, 0x4000004030a72a63cd501d6f5b956298d84c944a781041e548ea2a459308e2458fd525a93babc0700001a2e629e12808d514c1469da9342e3f5a93babc100000100c2901ca636132512950411741515, 0xcab2bcb4089a958a14f55c97150129a94a80b0b40bc00cab2b00c2901c230432d021284152613a6a9c6805d1584be4e8fcf55c56b4f53b47129a9642292b65202d0032d2846251e6a4a023000a6360a1, 0x4dd3e89e3c01e695195dad6a00e0070022d8f12a01c000072acac030a407cb47fcc01008c0f511373d6420711600c00cab2b00c2901c230432d1ff300b42f03d0890964a14f5501298d04b0680f00001, 0x97a6e5000f8ee9a4596e9147c04000005645c6422b11603c0000f5c0942e4952429a8201e6a9cd2a5023c8d4f55916f31a42a550506c070000100d254928229b5c0942e510f507117415152d242a28f7, 0x100c070435c0942e0aa798ee6597a6e4586d4a4ac9f4705c15a1cd53a623f4ec1c08c00ae5215f267ae14407145a3ab44681c0027717940a6aa35801c00001d70250ba3cd22350574ad334ed4351, 0x9ba610a96f295728d517454b45410f9082c3dd374f96d9c256ad51b516ad01c000040700f5c0942e0406508d6f2957245d152d17e90a4d3dd2f5b501542659794042d5956e349aaa34451a486b860c10, 0x1952b1895213a7d9965e9b9541cd4a502a19a81f8ad162b23f5693b0701f0018b2957245e34068270401f001893b0ce26154122bf0381f6e86c19c61c0463378db844100000100f5c0942e01c1051268, 0xd2954d3245d391741515d40199db51510f597a525c023000010118b01c03d70250b81fd2015d2954d3245d3917d435197a6e505408ae345c41a260ce3b0481b010038d96eb0107c000040700f5c0942e, 0x4c9528e23f175704fa97a9e894ec1fa05309be694014653252a6eb94301f0000148126ab66552873ae41f00003d70250b80707d25490234ac62362734144a5024e3d4070000107c0700f5c0942ed2015, 0x1529de76065725c1684ad44ce58f8b6685b95ea5a544f111ae8290000101d8f00f39ceb3b12925490d8a2d444c96ea541f45d05454239d97007c00949715be769466141423000015118f12a8b5ba95, 0x15c008b90b99e9d4073f9ac24150000058f9dd6ece6689b9560d69b4c8d08e23f5a93e4eeaf0bead17696a99300e00052948ae42f0000107c0763c03ce73acec4a45d158ae2d949444c9502e4298f82d, 0x404191052b0f8006251654a77550609ba5e5c276478578ad6f63d408d2990e83e098bb0fc45288421bc7e735d47247127c943a4eb7adb96e072310cd1d83e000604b92bd12659ad441a824a7454d0b40, 0x9965e9f4d05681a550732e23f0701f00152552779fc1a8e23f5aaaf5a2374025e13c1a0018954a7f9dd54455168fa379203e0a5504994497a2b5c16f63d408d01a260273b0100fc39085823481a0003e, 0x49c3900125492730e0000a5514c02d0b40098a9a4916f9dc2d002aaaa5710a4000058fce56f590a7909162c0d309c00cff41d0c210000100c07ce73aced8f5484a07e775b82d0e1442b22b98c35a686d, 0x928c70f01c0018f5bb39ceb3b028389dd510e43e8e1710aa799941c028000043f5ba77545715c15a8ee884586d8fc5d9281c4107395aae58c1c0002a49d719d83f0000145d158ee5603c3e00282a066f, 0xf3acec2463d2f02a5e0a81c8e0a72ca56cfe420e69b028004290cae4390000145d1590a565901c000014bc1f00c07ce73aced8f0b56e02930071718e276415500f80a0018b07c0763f3929a3b9843e, 0x74401f3900f3acec240841f09c2a994d00281c4ec0a0000107c07ce4a60aa3b97a6e458ac8fc704bc1c0001f01f3900f3acec2463c0a8fab00711a5927902800007393473f42a9b070000041f01f39, 0xd4350964909089aa7156112431009929c4911802a90adab057565a1c1b0012549282a414c028000057e01c000074400c07ce58fceb3b0901f0840a5101c5bd643d6959091606c03000a60aa6e07000, 0x726a9c41f1ff2b49038a092a0700000730372b3cd50c4023207c004952814c1c0000100d435097e63e2d06e3c95d39072422c97c8e12dab55192d07a0a7e494fa06c00005089a958432b3070000058f, 0x971784da344490cad83c0000100d439a81c09d070f24b9051243178ad83c0000100d439a9425f92a5463430d1243120ad83c002829cd2a09c00005435097ecb645cad2d0541f0000150d425fa3c95d39, 0x5f8a59869706c1c07c3749528422428c964939710a283544fc92d0e57107a4c1b0000100c1f071435097e2967109d070f1398fe5c4b5368a89e939710de74498370000100d4307c2741e6a071425f83c, 0xdd394f56b909089a912432b60dc000057e2947c9de458fe384a5715ae2da1a42401029c4370000150d425fa3823c28003394511350234070000040350d4206f2a181143fe329c10006c000040350d42, 0x5284aad98fa0d240e2904a9119281c0000350d4206c7701c1c294285c4379144a5498f9dd404a0389c6834981c0012d554170dc000040350d425f81b070280de3f4b53105c1b0000100c1b50c1c0a142, 0x4b5559f43c000011b41c0000350d4201c1b072384b4520df2ace42e18050d681b00143508078e12d0a24e128ca07c3700001d3c280001c00d435081b1dc075c5720de618fd284e5209aa71498609d245, 0x998530000350c1b0d4d850a2b072a101d14a603c8e1709d1815228fa187798e3f485399156e55a9aacd2a4da4aaed110fc0000d4306c35361428ac1ca8407452980f2385c27460548a3e86026a30f800, 0xf8000fc0350c1b0d4d850a2b072a101d14a603c8e1709d1815228f1de638fd214e6454a94092911ade904d85c0fc009ba6895c534b1539c24a479049585c0023c9d27d5c1665164d8f6b34283947d3c, 0x8b43fa3c3ea626301d115763a94d4c53c5e9f52d8fd215a2b0174000050a0fc0000d435081b3622b0d41ca8514a626301c770f23f8e139485709d28660548a3c3e0fd8f5b956a1e64acd19aed4c4464a, 0x4d861002aa9296041290178000f80350d4206cd88ac35072a14529863e2d0fc5d1792d1f0289f40b3295117400a428f63d43508078fe384e570ade8655a64acd191780000d4306c35361428ac1ca8514, 0x8ae63a681c46936a86b0439689701b000035094306cd88ac35a6114072a10f85d07c3f576aaa692a00c0007c6550d42a86980d407a8d2a5000b9a270939709d12d8fd395a0610fd488f83f0005eade56, 0x445608e83f000601952a02668504072962ba681c576a10f8001823ccb72b0541b505379a261908094456007d3694e5c9156854eb006c000051607c001832dcac158d63c00c078a2455c153a1a445bd6e, 0x4543e0006006c5d0f86106c0018003548654ae7d0fc0755181a3e288fd48184610000118461002a14314a8ae425ac610032dcac154b95401e45174001801b1943e0fe68504072962baa81c576a106c00, 0xc058d72dcac154b2440fa286057002e860140006c6000c650fe68a3d414a67d4b27f1740b1840c29405526632ba8399d1a4865701400004b418400194625514e0f81f8fa2b47972ac6a95a45d00001, 0x334f93bc731d0006261d1cc0062c711c40062c9f1bc0062c941b400625d41a40062c7e18c006246f1740006c6000e3c8d72dcac154b2440fa2860570a196f5ba79a1d1a466b05a25c444490300006c60, 0xbf0790018b28077001893ec7500004268040018b1ac6b0018b044110018b0380e0018b10c43000041b06c0018b120480018b0f43d0016e098bb110452885d18c42734691b46f1c5b97ace93adb81c8c4, 0x3341801400624760600000c618a0a58ce3ba696e1d098338ec0f4481b043038111ac676e8041d477060130d1e9694793f8f82cc7b1b9d36e0ee165a725dbf310cd1cc110018b1b86e0018b2c47b0018b, 0x4a81100065181524ac629f40c604a54b298030000f8588dc0c0006000c1b0140c1952a544099f6684b1410454e0f81f8ae3413172a643a098bb110452885d18c42734691b46f1c5b97ace93adb81c8c4, 0xf400007540d0000075006c00180030141bcb72b054340fa289155454ea81c0a5a18050024489d2c0d000014601941b0f81f936525bc1b0000503065180a5aa01150529a627d4b01b0006500e685fc3f, 0xd4b530d03d07c3f8ae675c55b03e6a13098338ec1206c0400e365bac04340018b040100016f098bb114a21746310889130691c4e9398e28544c0017d2144c0000142c3f002289157054c3d0f400d5637, 0x5026f0d065024188ae9a07d6e8a2335c04993405000032956f5c81fa66340e8262ec44114a217463109cd1a46d1bc716e5eb3a4eb6e072310cd060180026e5065e994608f3488d72dcac15d2b4cd381b, 0x130104c5b83013000013505b0000116c59002971252c12400aa1715ca86a9d2549151a08490012b024034dcdc1ff2b49524a092a9c9058a2575ac3d00001cd43a000d82992b02400180030165e9b941, 0x70004858c43bc5a3f88d2007a1cc79051a110ccc240120ac1616dc60c8301589580dab2a816001897805b001890581600016664160018977c4300189784140001f260ce3b0481b01410c0e19c5f165ba, 0x114a218c420c4891a4713a4e638e16058004ad41014091800307d088a0a53d5719d28349282a1d2a8ce72124e54b28004c9b098bb110452885d18c420c5cd1a47b1b46f1c5b97ace93ac4d39ce36e072, 0xe285c674058604226a119120ae670c0324903812954a1d2a8fe4a5ad20ad97a2915d43a4d0c00049038a092a0c800a0e8c56030000014302b000050243a180035052b0f64207c168a0a53d413098bb, 0x980190fd71186659d12c02400058050246000e285c430126422ca830c8300003249432000300140900e285c67405862129544a2838fe6a0e1205292a92911ad97aae049438490025b8ad6b1240001409, 0xcb645cad54d2851d334fd3830000600263c0172dcad1849125054d80e26a50016065544164505800182358f1645bc039081f4482b8a245ada655c553a1eb04e297a815d0580001403024160c10501e67, 0x81f026459115300800005000240000c60014098f235cb72b0541650537124a69096f07e283d413098bb114a218c420c4891a4713a4e638e1601400504604b8305525e0f81f416765c023124004af48, 0x909375ae57ca8ff0440004c9b098bb110452885d18c420c5cd1a47b1c4e93ac4d1c9c00105a3f88d200161e41410c12718956a45f16605010000048405800d1e3cd232d4df2b0574ad334e06f514ba42, 0x1942600001238110000500d410092b0a81107c6104a4204e679813705c3f43cf5546684eb3892eb3051090583d00800007360580000737050000042c04c000050104800014024ac2a504038a0113d404, 0xcaa575e42c54e49026804a11d99ca30c54dad82c000011a83100026014020d4038a2425ad7219432caa5705d5192d07a092847672ab9360b000014020d40307c6104a4204e67981721191d0457948eab, 0x9c0045e284522e4da578f12a30508986685c91257aaa99d6e5812149e6e2b85c9fa904b1489c2b94784200001408310000309a28014020d6420b3478d4b20b000098050083500e289096b8fd7219432, 0xd4260641249e289a8465c82c1955205d5452a3f4811cad9114ce4a4a80200347cb645cad540542c000050083500c268a1720b1140c44699d26a0027cb645cad5305426000031942741e334a94010a41, 0x98d88ae6307121a8ebb4a9404da4a9b80c604434b02f95a70a4104030008a2575a0430004a5c572a0e8649125a426a5282600228189524ac3549c179a8465514a51ea28fd1cadeb34d8050000301402, 0x4c175052e1266e014000142cd1f2dcac150fa4404c03064074152c0d0170012b1880507c124162b180650301850005000015400c001524ac0200e280140c05e7d360050000300805182281892b5523f, 0xd01c46804a8ebb50042018000140305c1f8a347cb72b0564554c7091348d2b4cd381b008a509b51024060180007e5ea1804495249aa900ac26003478f2358ee425901700005d1e35cb42ccac3e05644, 0x3fc270000600e28071721940542027504043d426000038a005008a60aa3b07026a8d7f5041c00006014a61942a8ec1c9e40200d4010a68aed5e99eba484260000500803d1f2d8f32b05c1f018a69e42a, 0x50701f8ec064146503018500180032a0b860d6813140520980001805008038a01c5c572194269096b8fc272ca574dc32a0c2f57c4211aa35451d4dab7ab949070000046610800a8aba4d82f0032a, 0x4951da0c160001c0f80395827504149810503014001410141c07e428ec61019723d4654143d0d83a05b3805014000010d836000050701f90a3b0180200c07062679817257c46196a348d40044f54e027, 0xce8cacec2832e644b0120200600002ce4038b81f63e3b909640140000c050701f1863b9082605137008185ae60008000141c07e428ec06008035e5644dc2f0fd0f04416980124168f0080059d7211865, 0x63c0612a2b5483e049051600c9de7d9965e044930514847a9105000004140500042d16456258fa5696d5352179592b896a2b94a3b5c276405059b93451277a755605000004570440000b3900e2e0fa2d, 0x140000b3900e2e07d8f0143e01a4412a2b54a378fa2d99e601043f5c12e4e2a5600160000500b3900e2e0fa2d07d8f0195212a2b9481499e601043f43d705712ea9562602b84e00600002ce4038b81f, 0xb3900e2e07d8f0163c12a2b5483e95812414140327f9f4114781400002ce4038b83e016568f22d99e6d1043f09138cfeb30180000b3900e2e07c3e63c0501a448f95212a2b058124140c9fe7d0451e, 0xc02ce62e0fa2d0163c01812050610352c9941600800004540580000b390163c00e2e07c3e958064141263c148ed6fa180d5c6775462d9faae4f11fa66885a40d00165936525bd67909520342203400, 0xd70140608b8a0a5072794966e9f529088000088b5c82a0d52b07000d234ecb72bd2b4c06000ca82e0941400003ce4068b8ca9966b0fc160929dd0b4003400ce4058b81201800104ca014000074400c00, 0x9965e4a2639a95b09c0000828d70140608b088624ad5213a7d490389f92a0880000828d70140608b0881f8ee425c96d9802590026088001801514850d6f58545299f9504902600228980120940000828, 0x9c28d701406022cac7f22c3a9965e020dc0ba670d9514a40b9faae9b93647d280f68da10470f4005c570a243d000029027d5e52890a7907ca50d8000fd5a8a02e000020a35c0501822c624ad5213a7d, 0x8b3a9ae9dced45088000088b0d022000280375c05018088250700d000020a00dd701408b2b244181fc3d09c3a9965e371650ba670d9514a40b9ba4d4a03e9e4a5088000a35c050180f4250703d00002, 0x23b8ac110d80000a659782e99d1e9b834501299be4047d35a8ab1ad5460d0009ba5e99460a44220d9415003d0fd5e8a02200055a8971582990f40063e2e5583fa74360000297a6518239a21708a03f, 0x51d24a3023000028a41f0f8235b970a66a94c0160000299460046358f0170ed4a4d26a0440097a651803656e6a5041163c1690964044009965e0ba671826e0891e8fc1f0d18fcea6bcec160d84a03c22, 0x6c1204c050140054e65979480ba670892805a925282b56e3b0580054e65520229782e99d281811e8fc3e07c110598f8d64d191709be9947c23ac416000604a1058a56e63e35546401a12b8ae6a9cd5b, 0xa95210023000025ca880d034001714972acad2893e298e4bf909235ac9163e6d591444c6575f83450a5e0d0008e4bf93e7c8fc8b454b49b4fa969422f434000028fcb65a2895ae4254b479142300351, 0x5c090c6800d0000f81218462d1e4408c0000953058250163f2d96808c310d2895c83622f398b81600347914360000249809945720a95210034000028fd6808c0994a515c823000028fd682d82349c34, 0x20186006b3a9ae2ecec3e1864854806000069786006a440fa280b07006800008069965e0ba6706a280f86192152068001c1714ac1a98d28068000041a06800d442506c06073470d006000230b244, 0x29416000028a6394c411002388fd3b5a01a03400ce414d70060000d014050001601953044250141a8fd6801400004fd068000080d0195305a65979480ba6608a67479288fc3e07e31044110001601816, 0x14160f81f0481a06e298e4115107801c195c46105c132f413000125c96f9d98f54c2306c00008160481f0fb5106c060142a0d652551449da3106970328bd54a4806800004330680001805035540442a, 0x97861909535b64020d514ec29ac56903c000081f0fa5e994068a63994411511708ae7656e6a4a00f22c918d417cac4c260ce3b0481b010038d96eb01038009780600d8fcea6bcec245482103c0f00002, 0xd524ae4063e6b58824084100000504c0e0196f63e3503c620400f000020183e014130396f9363563e5e5c66556c3f551524ae40920079a8b84ed28a8e6e60d3504000008060f80504c0e5be4d8d41f, 0x59530454913d2849408a381a000028e23f5c0b64ee5f5462747a819290405800009548e0368fcb65480f00013978060143e07c0e03e3b8ae52551445c2769b928042355ba8b4932b9af2d0380000806, 0x5c15a1c12fa61449b92849408a3813000050d80d05a5e034000180504e5e0380f06a792957104638038000080e03c13978060141a8d63c0d83b54c114c6441c16e9b9284949d9ec1a0000e04e5e99405, 0x68004c81906800038060140d044a50682a0d532034000181a0567a06800018112941a554109f66306528068000083a018112967904e4e02d519f43b494dc9ac16cbc1a00060cae7acb8160027997a65, 0x741207400004b90740007c060681b554274ca7d63e2b0741a0016f065540801d4a2a5cae6a56f2d5629b074000081107c3e1863b05e424bd6d20e4006c000081107c3e0481a1842a05e424bd6d20e40, 0x681d8ec1790820544834eeb108a515a429a9805000020341f0140e074178ee42081510683e018834eeb15bd72936a95a42200002902395b420000020681f0f8280182763cca8b44a54a2b8e64851010, 0x48159e81a00002946398a40506969ac5685ea38ab80e4d15201e444b01a00002946398a405aa5705a2a68fc0e4d15201e444b01a0000207c6105d2c20c0e00002ce74722c0d00002014060380d0f81f, 0x46290148b5462e0f86103a5120d38076ae5c569a981d0013154eae5a53ca641d000028e4050683e8e0368fc8b545688ba4a50a5f4111ea041a000028e6290141a544998d63c0d96407e424d0070652c, 0x8153908374ac62094079d27d4e1289a95b51e8c07817000020f8055555120c1b03938ab9694f2990380000a298e40d068115541d05c1f8ba2824418505405c72b0a03854e860d00d000028e40d06955, 0x5052b06e4208137098dc05b2f074000041b06c004051645550416298c4f14b0b49215206c000083e01e315041a0000d5bd8f5c80505c60050251412d14817000020356f63d72014a58d43e07e4d03a48, 0x18fa912b034005094301c07000020140d5bd7263c17a92389d83e0483a069380740c4a540902484d52c3727dcbc380580c0016f63c1d0481f0301b4a2749a95b586b61a15251e8c0780c000120e81f, 0xfa525c27404b469b41709021048000074505c00d1e3c0d83e07e44374280541600018328150000c016389d81f01c128ee2b1812e034159e80d00002036389d8121803e5492b8e6488b56eaa6994c00d, 0x98c1f180368fd685e8b6a615254542aa2aa8b92c22d299d27eab96e4f11fa11259a03d5780d0000d014160481600012ce460070120000550c1207c048b81200002015430323b4b9524ae408e58f8b962, 0x88b030351822b07e63016745c2984e0174a26728d5e0b951adaae5b019aa817000020140c0d6745c2984e08b9f5514a6ae9a13c0f55e05c0003035034055092da62745c0160000203005034168ac35, 0x9e2ae5543c48a4005c00030351822b07c168b817058000088b030351822b07e630341703d53aa07010c18544994aa400ed35a0d259a27f0695e05c00a8a3358104a1c1a0000c98c352300b46a8306000, 0x8a0600f81f94a3b039544ae408e67d9227463e2d4a1655ba8ba65224c2ae038000080d030058ac3598c1f180168a24e5088f0452d5ba988c674a696505d514aa7d4a1252766c05800008050352d032aa, 0x9ac0d000020143e07e5a0300c0025b9597903000008050300d03b478d63c0543b0a1554b48254e3b0a861aa2288b9685c32d0132b4951aa18ae5ba9a502685794f0bc05000020340c0141650c1298025, 0x40000080d50d449ae299b8104967903800d1c0d03400016358f0150a00c0d80f54eb05900e0a9370340d00005d1e3c8d4150a00c03c3654eb05903598c0d46b2dcac0e003470303605428d222ed252d, 0x48000322e03a6363d2500d42a601000c00034108e0114b40b9f55104000034025c274a192d02e3f544b6040000080d0322e03a634942463c0397a659b8ac084101c0130ed1a0b551ac96300c00004d0, 0x5c53d90ab09d25ea1a5a4b139006b65169ca300a00c0000439004000340c8b80e98c035481903d289f4030000d0322e03a6363c039ad42a622d9b0104a0128e04b5464aa050400c000452d5ba7427570, 0xa830024000080d8b803024350a944549328a6408e23f5a8030000d0080500c0c8b98f5bc4a8a411512388fcb24f64296831004099aa7156142a6c09000020140d0322e63c035bc4a8a639046388fcb2, 0x9000e9f40f2d97c8e2b054c0e000050280c8fe5754d79ac00f0000d0080c00c8b2940a9e4090e8324a32b12c7f938dc0ec0e00002034090300322ca55492b0640f98e7d4a00a000020340c00c8b29435, 0x3e3f9281004521ac0014b05e9c0010028199d0450a70044008a65a5a810000020140d0324e00c8b2940a9e40954d2dac07099e8303d2195c0f002b05e51aabe7954572a0a864900f000020140a0240c, 0x280e5440b938a5aa9290266e9a15e580019d170a614299c3d03e570bc0100002034099fa740300322c0a02e4e296798ed66486ae14ce103c00034020140c00c8b0295102e4e4a668578099b8a59e63b, 0x10000080d0300322ca502a790240e5440b938010c928a0d701c24da100f4127ea0553004000080d0300322ca50280e5440b9380900432a0d70a603acac7f3707092a414bd368cc0f000020340c00c8b, 0x40082500800008030341c010000073900c00004600080003001004000140d0080322ca50243a02a3b9e401504049966e0ad284972b0207fa38dc5d537ae40100002034010300322ca502a3b50c04, 0x3004048e001000020040700400008030052d00c00004060040000c5200c0001403140030000105005]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 746529 906868 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1405 88 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 906868 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1822496) = true := by decide
private def ptags_1 : List Nat := [0x5a4710005e2710005a27101401728b, 0x5aa710005e671000566710005e4710, 0x5a4810005e2810005a2810005ea710, 0x5aa810005e681000566810005e4810, 0x5e4910005a4910005a2910005ea810, 0x5ed210005aa910005e691000566910, 0x5e2618005a2618005eb31000569310, 0x5e661800566618005e4618005a4618, 0x5e2818005a2818005ea618005aa618, 0x5e681800566818005e4818005a4818, 0x5e2918005a2918005ea81800568818, 0x5e691800566918005e4918005a4918, 0x5ed118005ea918005aa91800568918, 0x5a2520005eb31800569318005ed218, 0x566520005e4520005a4520005e2520, 0x5a2720005ea520005aa520005e6520, 0x5a292000566720005e4720005e2720, 0x566920005e4920005a4920005e2920, 0x5ed120005ea920005aa920005e6920, 0x5e4628005a4628005e2628005eb320, 0x5a282800568628005e662800566628, 0x566828005e4828005a4828005e2828, 0x5ed128005ea828005aa828005e6828, 0x5a2730005eb32800569328005ed228, 0x566730005e4730005a4730005e2730, 0x5ed130005ea730005aa730005e6730, 0x5ed138005eb33000569330005ed230, 0x5ed140005eb33800569338005ed238, 0x5ed248005ed148005ed540005eb340, 0x8906201005ed548005eb34800569348, 0xb1062010a9062010990620109106201, 0xb1462010a946201089462010b906201, 0xb4c62010ac4620109c462010b946201, 0xb1882010a988201091882010bd06201, 0xac4a20109c4a2010b4c82010b988201, 0xb4cc2010ac4c20109c4c2010b4ca201, 0x9c883010aca22010a4a220109ca2201, 0xa9ca301091ca3010b4c83010ac88301, 0xbd0a3010b4ca3010b9ca3010b1ca301, 0xac8e3010a48e30109c8e3010ac4e301, 0xaca23010a4a230109ca23010b4ce301, 0xb20c4010aa0c40109a0c4010920c401, 0xac9040109c904010b4cc4010ba0c401, 0xaa4e50109a4e5010924e5010b4d0401, 0x9c525010b4ce5010ba4e5010b24e501, 0x9ca25010b4d25010ac525010a452501, 0xaa50601092506010aca25010a4a2501, 0x9c526010b4d06010ba506010b250601, 0x9ca26010bd126010b4d26010ac52601, 0x925070108a507010aca26010a4a2601, 0xba507010b2507010aa5070109a50701, 0xb4d07010ac907010a49070109c90701, 0x9ca27010b4d27010ac9270109c92701, 0xb4d28010ac928010aca27010a4a2701, 0x9ca29010aca280109ca28010b512801, 0xc000000040aca29010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x33c00000334000001a40000019c, 0x39c000003840000036c00000354, 0x3f4000003e4000003cc000003b4, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x774000005fc000005ec000005dc, 0xab4000009940000089c00000894, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe9400000e8c00000e6c00000e5c, 0xefc00000ef4]
private def c_1_0 : List Nat := [0x6411c001423b7c8e000c2c9985d06a0190720e8b57b2b001c0e4db39000a01e4d3ec007d44879be003c0edaa4159358007823b548ad500379b8766a801a8d56b1b9a8006fbecf078, 0x1e1a8476b1b1bf2c0c01c06a934a207480588b488d169374ea0300061a86c0480e5aa906b20e4cb16918f80300184ce8f96800300d641c9962d231f258006a359befb95aa48e0d, 0x961d00078214b9bea90c034e4bf39ac9865d400745a8822379b8753a000e6743bb78e6005eb2cc4bf004411c03213ee5cdf548601a0f392fc9e1d4000c003b6aaca5c0002909be42, 0xf3ecca813186012d4441b07480588b488d169374ea030044006744791c852e6faa4300d089c94ebc5f928f8880e9dc00d423b58d8df54cb08e00351ace874001d1a8476b1b1bea9, 0x191e21138c9d1acdf5482c060048a4926192380006742380c00782390a5cdf548601a725f9cd645d400745a88221dc8e006f371ba753b801f66131b50e8003c4400674479dcd250, 0x5532860a103004f6a3001e08e0439af4ec336134d686b1023d2c105380478985180110801d288001c30a69260001a4621136b248a0610e26924008caa5120b4900144a3520d92200, 0x1a289323a54031901333a3c20cf5e1bd42d3100551ca20019c44a033800f10b86c3148003c381c2937141a110923ac93473160d17b0b864361d0f51011623a51b056c6b111691cc2, 0x8bc6146a41d95552d100205340552000482c5f28c009201a44a0a26a450c7155926858a2001e0a0694911c06917038526e28342212a3319b21f0e522890218440e888b1510008e91, 0x23a241a720c349346c65910567c69000f0a201a4524d16b2a48e89069c8305d400ad7acb5f86c80d23308540d20011c300d47868228d4533d4e5921b35a4003c11da9078a41a2b16, 0xd94d1ec10d044648d4529cbe594c34002010011cee14069c842533a97cb27f68068c88e29800f0b345990340f531ec027500260b65f652d0eac35a94ca6003c288069149345aca9, 0x2e9651a53004648e0d6d36ce2030000d229223a89a2d654a241a0112369b67100800f0a201a4524d16b2a48e89069ca5018691de3f2990caa4523924964d275fa908c5d2a9f11062, 0x298340271561c048a44d3219e6f049d5a86c3a800f06240381c2cb3aa485a1b4f260ea004424094bc0f944fe98003891c8f4614524003c2cd164f1c220ea003c13d10381f230c400, 0x16c29d8e4733add0e914000500155b219a143710e56ce4fab12a29298000a6f668a000030591c1a1838004e20f5614cea91410a1489a6a3219e6c04b2cc42d4003c00030591c300f, 0x182c8e0d0c1c002ef5fbb8e6ed59174aa803f41856e070c1e1077848b614ec72399d6e87494c00780780c164706860e0011414ddebf771cddab22e955007e830adc0e183c20ef09, 0x7038464e25806d10901c2347851438140078401f0706e001e0fd064622dc0e112420bc3c49425387b850d8568415800aa5b4618800280182c8e0d29b219e1408ac8aa5b4614c0078, 0x8bb8dcb1673c5050006d36ce211001e00a81239c048913f0d5be2637131504f4c811a8c8360b9640f001e002033802c8e180683d562829815a8c867b34d81103b2cc42b370b522a0, 0x4026478ac678fc108c1e0008ec84004d3211391c4b66255b60103d502c1362f1e00036604c8ac007802a041f1a8e0444c918dc74581c5922450418341c1e003c4723b1a8db81c318, 0x1e06558cf149347ecb55a302659452cc0c06001e0e44c540e558cf268fcccab462f0b28b0a8195e29001e022393f090e4712d98956cd268f52a8b0c8190ab0148c464d90c800f039, 0x82c644855408140078028041e502e95d1272088e4987e832a1c0e1838adc8e6743a40cea03000f00f0294112398341cae113f381c25d39131502b72399d0e923805d6ec76bb9dec8, 0x1b8c0feb7288c8004f2a2f462002824c5200008188e056a4522a0f280714819001e152be2283c0078783f20b1089c663cfd70385c6fe72bfdd10074c05d5023cc0e0806000140cf0, 0x4d0d0dc3115ac57a04060c862001a1cc56bd19040787f1b8cd289e5813492876119064003c1cc983c269250eb761144780039aad2c58182dc78003c1cd624c5633c9a4b042a92cbc, 0x318640078008188e05189a4a01e7da04d8183722070b1220b4ee32001e152be078e482774d0b862003c005c0e17138dca19740c5d2ea0c800f0e070b8802062381452a95f0e48273, 0x29800f0190081a0d07844240aea191d2140f1e000f106839f9c0e188b91cd12743a46400008180a191424464d46383df6630c800f00103014329178bc9e6f419351eaf77cbe81efb, 0x18fd299508c208c2f8fd36b43d89c92ab2c8000cac678fc108c2c000f073589300c47442a018535633c7e084614c00780311c988854030fd299508c208c2f8fd36b43d89c92ab, 0x33328b2003c0188e5806130b25f1fad12a4956a504e58001cd628c5b020eca06c2dc1c271e9e8b20039ac40c582c96d18b6041d940d85b8384e3d3d160005f1fad12a4955a504e5b, 0x3b085821f001e0fd2995130f82339a316c766c2dc1c3d450f400595b12d2aa7109600078299cd62068341e110985130b059462d8104b3b2814eb7600847a1f4b07c005f1fad14e76, 0x84426144c1e93cb4a81f800f04c3e1cc0cb11ea3d820819a807a00398f460b7601447a004a26c9251600f4004b19a5442003c01a0d078442614732617562530f9f0b03d2f8fd6895, 0x7707d7eef11830f81f001e032010341a0f08848141f0a5490498be1e1f88e1f4d0d0f8215b3047a3f27aa018ac26aa92851182d03e003c0040c193f41a0e055490478be0787d3434, 0x69880869410800e6bd0311d100c778851ec1081d958cf6002040d34a10c1000399ac44c255255403021a7842003c0f032010341a0f08849f88e0554af81e4c39ca6152a193add8ed, 0x60a78122f50084000633a3d821024055288e1004000bd5625420374f210ca156104000c06999428003c1dc0d068391ce6145ea04104058959de215b0f8b4ac04000e6333b25540c0, 0x328853c8110050000733a3d82150a000f106839b1021a03cb5189e500bc6cca4e09cbccd682ccac07001e00d06839b0fd11892f562232b050208110a38352d4633cb410001acca8f, 0x1e0101f348040c47029cc88cc442a0c60c09b2020003c0f002060c9fa0d070f8a464eb763b5dc503491c0a7704330c61009851806b32b05929e10a209408002554e2710800288e, 0x8188e193f41a0e1f349401010108a623125e88c78633601d32672b23c2abc2d03960cd3781c00216108400211a0b040cc361954221001e1029a0c1b0ca88699104200662685814, 0x1c2c40e003c0040a1e48b8038e17101800b85cae8bc05001e0020503064fd06703860e3c0f9a4a02988c4810105e88c28633601d328b47248ac654f334408104a819e2700800f005, 0x39709c39711f4306e4402122095eac44a40393501c1a479acdacc0b3080c0047234a40e001e0882d3b82400787038410000301d3407001e0d2010298d5c976a078d8810c1b9102d, 0x1684000780303802051411d12812628c68243e1dd7c131725c08bf589502000784663c0f5182d020e001e00c01028e552892a80c0e00008140cf08844c9c9303000f006348040a47, 0x6a1b07009588240078030040a0e2384122f1793cde8f57b0c5f01444a048226590448afa08000f00102860066e383e83abd441102800030388e01028a02018370d03623522f55c97, 0x81420e2042440c0e23824308920b5084815f0986a4c150dd5896268540078038181c470486102890081420e2042448a2e3b8500078008140e107102122060711cdc350ea913488, 0x783c5e47e798e5e8f520ac88a2e3b81800010201000c462b18d404001e002050301c1c1023b8810910486112810a2f96426209c9a8045f84c2a834e85cded7681c402003c01c28b2, 0x1e002040393038be079cdab1e8fa194b20062a1966003800f04c03892331c088a23a05830b0af07591040e00009e00891783c5e47e1311de6bb393d026a87ab2cc00700010f091, 0x781f9e2f279bd1ea474880c1a5552a91352c3601c0078020040c0748bc1e2f23f0d48ef3373d030f5449a09c61591cc5cbd5d8300c000201838a9448900607001e098061a01cf806, 0x83a920c55048000c043c2a410d483c4e0c4727290100003010f0a93401cfa93309399805829ccba4758860808804000f004031f5e0f1791f9e6f47a81d524e30a680e003c0100206, 0xc04d02bb1c814ae090047824080000cf04c038000c01021f40e080182c8e1806a94120e0d8acdc7c028e8060003004107d0182c8e0d52aece0bd541181c003c018107d0182c8ed4, 0x200e0189c64040a658040006019e002042382030811c8160c5d1dc1d4a2b062f4020003810f8880d81c00010382550880411c260c5d82000040381802033c1ccd01b5f1f01047, 0xc013c00c82010000408f500800027802bd00200009e00af300800020203bc8020000809e2070001c0c9a030000a78018e40e0000808fc0500005e002]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 746529 1822496 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 195 49 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1822496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1759904) = true := by decide
private def ptags_2 : List Nat := [0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x5a481000564810005e2810005ea710, 0x568810005e6810005a681000526810, 0x564910005e2910005ea810005aa810, 0x568910005e6910005a691000526910, 0x5ed310005ab210005ea910005aa910, 0x56861800526618005e2618005ed510, 0x5e2818005ec618005ea618005aa618, 0x5ea81800568818005a681800564818, 0x526918005a491800564918005e2918, 0x5ea91800568918005e6918005a6918, 0x5e2520005ed518005ed318005ab218, 0x5ea520005aa5200056852000526520, 0x5ea7200056872000564720005e2720, 0x5e6920005a492000564920005e2920, 0x5ed520005ab220005ea92000568920, 0x5a66280052662800564628005e2628, 0x5e2828005ea628005aa62800568628, 0x5ab228005ea828005aa82800568828, 0x564730005e2730005ed528005ed328, 0x5ab230005ec730005ea73000568730, 0x5ab240005ed538005ed530005ed330, 0x5ed548005ed348005ab248005ed540, 0xb1062010a9062010990620108906201, 0xb1462010a946201089462010b906201, 0xa44620109c46201094462010b946201, 0xb1882010a9882010b4462010ac46201, 0xa44a20109c4a2010944a2010b988201, 0x9c4c2010bd0a2010b44a2010ac4a201, 0xbd0c2010b44c2010ac4c2010a44c201, 0xb5222010ace22010a4a220109ca2201, 0x99ca3010bc8830109c883010bd24201, 0xb50e3010bc8e30109c8e3010b9ca301, 0xb5223010ace23010a4a230109ca2301, 0xb5104010ba0c40109a0c4010bd24301, 0xba4e5010b24e5010aa4e5010bd24401, 0xbc925010b4525010ac525010a452501, 0xb5225010ace25010a4a25010bd12501, 0xa4526010acd06010ba506010aa50601, 0xa4a26010bd126010b4526010ac52601, 0x8a507010bd246010b5226010ace2601, 0xb2507010aa507010a25070109a50701, 0xb5107010acd07010bc907010ba50701, 0x9ca27010b5127010acd27010bd10701, 0xac528010bd247010b5227010ace2701, 0x9ca28010b5128010acd28010b452801, 0x9ca29010bd248010b5228010ace2801, 0xbd249010b5229010ace29010a4a2901, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x66c000005e4000005d4000005bc, 0x79400000784000007740000067c, 0x8a40000088c000007bc000007ac, 0x8fc000008ec000008d4000008bc, 0x9ac000009a40000099c00000994, 0x9fc000009e4000009cc000009b4, 0xaac00000a3c00000a2c00000a14, 0xadc00000ad400000ac400000ab4, 0xb2400000b0c00000af400000aec, 0xbbc00000bb400000b4c00000b3c, 0xbec00000bd400000bcc00000bc4, 0xc3400000c2c00000c1c00000c04, 0xcd400000ccc00000c5c00000c4c, 0xd0c00000cfc00000cf400000ce4, 0xd5c00000d4400000d2c00000d14, 0xde400000ddc00000dd400000d6c, 0xe0c00000e0400000df400000dec, 0xe5c00000e4c00000e3c00000e24, 0xeec00000e7c00000e6c00000e64, 0xf1400000f0400000efc00000ef4, 0xf2c00000f1c]
private def c_2_0 : List Nat := [0x56a5098383a90801229486263323798c545e2f000bcc317a34442418278bc00914a4307f604b42a7e6000030803f06c300061b04bd29004ca512a94ca00132934a2500062b74c337, 0x3f06e540062b198e7f0aa00bc1c3a300006538878e800641e8f2753a124bc0020b0a4531923164b28963065a7d3f0548400914c648c592ca2593294861805e1f1048491208007242, 0x25180005f30308be0020b098ac663c89812a0a9f4372d641e0f6733b120900020c8a6332924958ae33a3865a240f23e5a007123c981242aac132d0014c8a8571001bee270b840080, 0x70b2468ca42a5198242f8b880cd31055007e971cc18031d2b126ab49138800097ab90c0c028300016062b0180067208e60062c8a49251c9058cc76425870942fa5d4460300014296, 0x20c8a492562a59c29571a85404931001865f20c8a6332924958aad4a1312ce14a93dc69d50124c000914924ac51c98128e31a3849c0020b0a4531923164b28964c98cc7240e4c0e3, 0x49220aa03001058522924958b31994ce6ac663901865f27180c536649d25a53651fd3ca3660580c2426335324d491cd9c8320000863a320ac5a86398006c4948a74865d26a409a00, 0x574bc4887010003602402ad24105f890244f34808000203adc180062c8a4925240e4844020b0a6328964c98cc70aa00fd2a0e4b8bc6f31b8dc23442a50ee240f0cc5c7c061244003, 0x48a632462b198f25994ce6a4161108800261980c45f1ccd9932d29b28fe6f31a7946cc0b09040cd46b38623f32008004220c8a632462c96512c9912072033f9f6552e062ac1602, 0x610ac2a6c400b02c89458bdaad76cae17225072f0560091008d8a13c8805e000148986c10b1b8562d448ac0002914a4306d17a31143117002440230999a0d16934d50d46cb59b003, 0x159acfe7d9506cdc32132ac183904994040013488042e159acfe7d0d9b8652a3302c20bf26048d22600488042e159ad847f3e86cdc2d5c2e416265e098000391008c26668345a4d3, 0x8b4ac07038d49e68fe7b3f5f2fc7d3ec06007fc5a560381c6a4eef79bc1e4f101801e8ff8b4ac07058e4d802741a0e528030000414ad00801ff16958f452133280c012201184062e, 0x1802371a05002432b62cc9d5178c80e360300486560362c9664de754322b0f8a4422511018022d2b6f3a006c574cca0109814120cea8441c060095b7a2d0a9a40204038200c010a, 0x370bc01371a1c48aea3d968b2a5170026e65348ac682c00378ec5228a6c56009b8099ef585c8e6133944d40626004ad9ef591c980603004ac06cf6eb79d4f585c822f1f8cc78151d, 0x2d1654a240000a6e2c170bc7a941cbd5dced203add86e190cd162e004ddead469b487ed06890000240f2787e0017b3dd474178026e71163b9da2f3a1b86433458bc0137759edd823, 0x170001824009f426941593028000784812065784c00027a84c020100008362405bd4260106002540c0a2ac1610092fc16000c05034c40a000180906000042c17378cc24148fd3c7b, 0x8aac820006090032a3e850341704904240f5d050004020ac40e41002ad6410022c48200080357440000240cb2048001824009f428ad178240cb50a0013cad299ec5c2f00168b2a5, 0x703576050001408b30200018140ea042c402084484b00282164160001c08b22100018140ea0480ab5d0200e0e58104000c0a07502150b10420ab0401d661600030281d40aa97607, 0x3e8117a0e06af8080001c2e541008af80800014dc08cf7ac8e6133944d4060300030281d409f42c180c8100a40082bc100759810001406075027d0b0603205022a9760708abc8000, 0x19a2c1000014dc070b8c46414077bc71f007004dc040385c361d0f880122712888ac0a0b3e81c3417148250a070000e160b3e8105e940981c00029b8b0e8291ca500a0001c2e541b, 0x3f810013701c2c080733341a2d269820580905b51c40300010102c0480e167b1702c00029b8247a9e01c2c0e661a25016133e8240003859c51e0b091f57a0f04800070b0201cdc32, 0x43ddf045428196a5b2b2d8de3b2191122070001c3c08160240e0001878b46f3fbddf04542818aeb55a2d8783a1da4412007114c5685040026e66681b9a22369389a6d4038004c03, 0x33340dc6d688cc62d21622514d36a0210a344783c98bd139757c09004dc72064783d52170a8b546200fa7c4e5d5d82001370181cccd0371b5a23369021a6d4038000607381fc3c2c, 0x190c6e83671d592ca65b35980d004dc06061ca3c1ea90b85546314682106841011cde8e4f90c6a272ea4010000198cce3626a447c0c004dc563464a3d944c6582c00039b81cfe80, 0x32d5685b5b034786f2a9514e0d0000d1e0f5485c2aa32a9bc743b488340137018b012c66381cfe8005a1472064783d52170ab11469906020c868069bc4049468a9245b2aa201000, 0x4b198e08148fd3d0d8c43e331005036260b892500b111c8181e753b2a57a500a8a1309a518300a007bc71f00d0000c05370481cfe8016021ef017c40a090506a14684c478200003, 0x133400a000089a6e023a0f468694a0fc730580c12040400010021c008000b0b00890020001814f47b033200e6e368840a009bb198e070000c0a7b3d1d4ec4a030000537019fd0007, 0x13682200131a9b8100000a6e3d078001c4506838000138834000c0683818009b8d01c00009941a00009a4180000cdca6393882c0137698280137690240026688200003131b40c00, 0x133841a009b8e416009bb801400009d002001300cea0900099be0800098cc05000100a060402414d46ab5c160c072501e3006888669d4609c50bf2e0957c100884808000136c2400, 0x12994858018000202010004c033d00800040282012010503c160d4a03870520804538022592424a72300400260904800e7390480002730080003378440137728400002720380137, 0x100c028c008000a031980c00040600c0005018084002000040c05000040e010001002c800800040304925389a280100001]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 1581345 1759904 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 172 43 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1759904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6],[6,1,2,3,4,5,0],[6,1,2,4,3,5,0],[6,2,1,3,4,5,0],[6,2,1,4,3,5,0],[6,3,4,1,2,5,0],[6,3,4,2,1,5,0],[6,4,3,1,2,5,0],[6,4,3,2,1,5,0]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 63920) = true := by decide
private def ptags_3 : List Nat := [0x5e2b500005a04b0006604b0001e04b, 0x5aab50005a6b5000566b5000564b50, 0x5a9258005ab350005a9350005a9250, 0x5e2d60005ab358005a9358005ab258, 0x524e60005e2e6000564d6000524d60, 0x5ab260005a9260005a4e6000564e60, 0x5a4f68005e2f68005ab360005a9360, 0x5a9368005ab268005a9268005a6f68, 0x5ab070005a7070005a5070005ab368, 0x5ab370005a9370005ab270005a9270, 0x5ab078005a7078005a5078005e3078, 0x5ab378005a9378005ab278005a9278, 0x43102000629020005a90200042902, 0x421820005d1020006390200063102, 0x43182000621820005a18200052182, 0x4aa0200042a02000631820004b182, 0x5d2820004c28200062a020005aa02, 0x4290a0006cc020005d3820004c382, 0x5b10a0004310a0006290a0005a90a, 0x6218a0005218a0004218a0006310a, 0x6318a0005b18a0004b18a0004318a, 0x62a0a0005aa0a0004aa0a00042a0a, 0x5d28a0006c28a0004c28a0005d20a, 0x4c3920006dd0a0006cc0a0004c30a, 0x6d21a0006dd120006cc120005d392, 0x6dd1a0006cc1a0005d39a0004c39a, 0x5d3aa0004c3aa0006dd220005d2a2, 0x6cc320004c3b20006dd2a0006cc2a, 0x102c000010240000101400000ffc, 0x1324000011040000105400001044, 0x157c000015640000154c00001544, 0x198400001764000015a400001594, 0x19c4000019b4000019a40000198c, 0x242c00002424000019e4000019dc, 0x275400002454000024440000243c, 0x298c000029840000297c00002974]
private def c_3_0 : List Nat := [0x62191a6308007778797107720700737574070003601718610300191a6103000901080b4745045f0c0e5e010009878f01034607045e0d900100800404008c0909, 0x919338380818209000336330001172e2d0d0c5c1a0033420307081617001617191600188d900519008d8e18004e761700387616000378162526086a130800, 0x26690e001a011607090a0b84850e0f865e020402000117160709381c3b03352a332e2d575c280e560e002b2f30706f6c6e2933008081820b000945330a0b460a, 0x90a0b04844785860b0079353500787f7a7d7b7c3500021c190d3157491521003f55191c0001172d2e6c6e020e3b1c2065671b020021201a200068661b1a0025, 0x6d6b1a3e3b2c252622050d4c5359120c4b01000f0d5d5a2b0d00053c1805003c518d90050500201b1e1f1a1a0065671b1b00021c21487e350b0f57491521005e, 0x35034a4d0b091c302c6d6b431a502205020c0612530d00026111140c0c00394f88898a8b616377781013640c000212153a0200873711143902000117021c2130, 0x10419317e35034a4d1c432b333d221d500a001c487e350b0d0f04063241150400010d487e35034a4d0a091c474304332f5b226c1a5004005749150f0001487e, 0x200010a0419317e35034a4d1c0f0b060d50102b1d520b006d6b1a1000011c0419310f0b0a067e35034a4d0e222f6d6b5623706f290d000419311c3241150b00, 0x2e2d87440a0005022e050005022d0800014a580304071605000201084a2d2e0e0400011c0419317e35034d4a0a0b302c6d6b10502205020c1253065623706f29, 0x6e1a010001025450041607034a2a06330100020150041607034a0a0b09542a342e3840560c240649531206004157060c000102041607034a2e2d2728690b0002, 0x805010100016c]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 1581345 63920 autsM_0 autsA_1 autsB_3 specs_3 [] 8 8 255 63 65 30 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 63920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
