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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 746529) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 1581345) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,6,5],[0,2,4,1,6,3,5],[0,3,1,5,2,6,4],[0,3,5,1,6,2,4],[0,4,2,6,1,5,3],[0,4,6,2,5,1,3],[0,5,3,6,1,4,2],[0,5,6,3,4,1,2],[0,6,4,5,2,3,1],[0,6,5,4,3,2,1]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 481952) = true := by decide
private def ptags_0 : List Nat := [0x1807108b1407108b1403508b1401d08b, 0xc00f28b1c07118b1802b18b1005518b, 0x1804738b1c00f28b1402728b0c04b28b, 0x5e4710005a4710005647101802b38b, 0x568710005e6710005a671000526710, 0x5a481000564810005aa710005e8710, 0x5e6810005a681000526810005e4810, 0x564910005aa810005e881000568810, 0x5a691000526910005e4910005a4910, 0x5aa910005e891000568910005e6910, 0x5a461800564618005e9310005ab210, 0x5e6618005a661800526618005e4618, 0x564818005aa618005e861800568618, 0x5a681800526818005e4818005a4818, 0x5aa818005e881800568818005e6818, 0x526918005e4918005a491800564918, 0x5e891800568918005e6918005a6918, 0x564520005e9318005ab218005aa918, 0x5a652000526520005e4520005a4520, 0x564720005e852000568520005e6520, 0x5a672000526720005e4720005a4720, 0x564920005e872000568720005e6720, 0x5a692000526920005e4920005a4920, 0x5ab220005e892000568920005e6920, 0x5e4628005a462800564628005e9320, 0x568628005e6628005a662800526628, 0x5a482800564828005aa628005e8628, 0x5e6828005a682800526828005e4828, 0x5ab228005aa828005e882800568828, 0x5e4730005a473000564730005e9328, 0x568730005e6730005a673000526730, 0x5e9330005ab230005aa730005e8730, 0x5e9340005ab240005e9338005ab238, 0x990620109106201005e9348005ab248, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620109146201, 0xa48620109c862010b9462010b146201, 0x91882010bd462010b5062010acc6201, 0xb1882010a9882010a18820109988201, 0xb5082010acc82010a4882010b988201, 0xa48a20109c8a2010bd882010bd48201, 0xbd8a2010bd4a2010b50a2010acca201, 0xb50c2010accc2010a48c20109c8c201, 0xace22010a4a220109ca22010bd4c201, 0xacc83010bda22010bd622010b522201, 0x99ca3010bd883010bd483010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd8a3010bd4a3010b50a3010acca301, 0xb50e3010acce3010a48e30109c8e301, 0x9a0c4010bd623010bd8e3010bd4e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010b50c4010accc401, 0xbd904010bd504010b5104010acd0401, 0xaa4e5010a24e50109a4e5010924e501, 0xb50e5010acce5010ba4e5010b24e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd925010bd525010b5125010acd2501, 0xa25060109a50601092506010bd62501, 0x9c906010ba506010b2506010aa50601, 0xbd506010b5106010acd06010a490601, 0xacd26010a49260109c926010bd90601, 0xa4a26010bd926010bd526010b512601, 0xa25070109a50701092507010bd62601, 0x9c907010ba507010b2507010aa50701, 0xbd507010b5107010acd07010a490701, 0xacd27010a49270109c927010bd90701, 0x9ca27010bd927010bd527010b512701, 0xa49280109c928010b5227010a4a2701, 0xbd928010bd528010b5128010acd2801, 0xbda29010a4a29010ace280109ca2801, 0x3c000000240000000c00000004, 0x94000000840000006c00000054, 0xcc000000c4000000b40000009c, 0x11c00000114000000f4000000e4, 0x17c000001640000014c00000134, 0x1d4000001c4000001ac00000194, 0x36c000003540000033c00000334, 0x3cc000003b40000039c00000384, 0x55c00000554000003f4000003e4, 0x5bc000005a40000058c00000574, 0x5fc000005f4000005e4000005d4, 0x62c000006240000061400000604, 0x6b40000069c000006840000066c, 0x714000006fc000006e4000006cc, 0x88c000007740000073c00000734, 0x8ec000008d4000008bc000008a4, 0x92c000009240000091400000904, 0x99c000009940000094400000934, 0x9fc000009e4000009cc000009b4, 0xa6400000a4400000a2c00000a14, 0xadc00000ac400000aac00000a6c, 0xb3c00000b2400000b0c00000af4, 0xb7c00000b7400000b6400000b54, 0xbb400000bac00000b9c00000b84, 0xc0400000bec00000bd400000bbc, 0xc6400000c4c00000c3400000c1c, 0xccc00000c8c00000c8400000c74, 0xd2c00000d1400000cfc00000ce4, 0xd9400000d7400000d5c00000d44, 0xdcc00000dbc00000da400000d9c, 0xe0c00000df400000ddc00000dd4, 0xe6400000e5400000e3c00000e24, 0xe8400000e7c00000e7400000e6c, 0xf1c00000f0400000eec00000e94, 0xf7c00000f6400000f4c00000f34, 0xfbc00000fb400000f94]
private def c_0_0 : List Nat := [0x3ba73520014863520f7f08731aa5904351a80049e635fbc6472597c9e5b2995d5002e5a993cc67753afdaaf191b8daee16cb7db6dda9000a560b21288a0c13096a352000c8620ba8, 0xa8502f04c90032342ad0024f2894cc665339dcf2a754afde3252a9a4f6ab9395cd67d56ca4b26d3fabe565b37a05632d2e9c506b39797ce6855acc666613acdea5b2fe365080051, 0x94cc665339dd4ebf78c8eaa5534cc4ae6b2c9b4b66f2e9c4be73309d0f8b28bc900350b358e483210152c02e0e82648015a59ac7241915041601707413260059ac43227110aa0eb0, 0xbe0a560b21288a1efa0e06c1e10828880192c0ded66b11388854fa882c0201e0e83a097c005e3237abd802bf79bd0024f319dd4ef380bd5fef77ebe5f6f200d464b2400c9e4a4f28, 0x100783b138700166b1080a9ff0b5807902fc8509af200c0c563029be83e170e085e5650e00456310086de560b20904e177d00606f629592c044fa07841ff0b0e0921f7c0064b037b, 0x5949e633ba9d7ed578b8daee16cb7db6dc0f004622b81bd43af229582cafb0b0820a010e0003c2500be80166b11505560ff0a07a142013442f2008c457037a872cd6379153ea02b0, 0x808401d0a07003037b0c2cd622a5808af2ff898403b0187003037b110a560b2be084301c0dc5030008c4381f4259ac4322a7fc5160100aa0e26201341c30008c0a430fe8a03c3372, 0x800331aa0708832ff08061602a09ac60c0f12040002207065fe10cc6a82e2989ac44c15838600022c0dec30b3588a9600e10099f51008079fe0e00606f61859ac454b0115e61c1e, 0x5783c0022070401e1859ac4322a5805c411307002bf91bc4eea72798cca67349acda6f389ccea5129954ae592d974be6010075687c59458600010070881e210780331aa082cd6429, 0x3d9d184e4600bc82fb1c0dddeb1001084efb7e3a0f2b00003952934a2a85c29000392622000391a210003952200003a40870c8001cae0c0001cae578a82e00072b95eb315040000e, 0x898543aa5241c56cb91d2cc0029110844018bc57ea73b98c9e351b8e4763d1f0cac49467462cc3cff898543ac2528e890b658800ce21743b4daff0a9ed84d6202cc00216d249c615, 0x8443902ef6e1b962001e0e2230e002c4522110062f15fa9cee63278d46e391d8f47c324a33a3166ed36bfe261535a0db10340acc008c0c5e2bf539dcc64f1a8dc723b1e8f8643cff, 0x8ec7a3e1958bad669271878e8ed72300d62f20c45de3858800946d4ebb43cb3000a4442110062f15fa9cee63278d46e391d8f47c32b159b6924e30a948f6483a2d9c8c017905f6d6, 0x4d30eb62e345706ad469070e2ee8c8001cc78cc6a373b9e54ef1918e4f63b3e8f4fe3f4090d06454391920c8bf63801b49271854d0b98a8005222108803178afd4e773193c6a371c, 0xc8d52ab56abd62b251631e1555b3ed72503418b2a52005bb10a32800039182a0bde2bf539dcc64f1a8dc723b1e8f8672354aad5aaf58ac9816e4663d128a50a32e98aa42704cf089, 0x604a4000e4605ef15fa9cee63278d46e391d8f47c332191646934aa5d329b4ea7d4232b6232de5352a8c8c926460464000e8cad88cb7460a82f78afd4e773193c6a371c8ec7a3e19, 0xbc57ea73b98c9e351b8e4763d1f0cc864591a4d2a974ca6d3a9f50aa556ad57ac5656c465bca6a2a3a91458cbb3c4aab6a9ae200cc3468b4d086f77ca4000e24931472a0048c9264, 0x518bcccc33d20a06dc0f19555290060c5919000391817bc57ea73b98c9e351b8e4763d1f0ce46a955ab55eb1598cca4c0b72331e8850629e2b6a9ae1ec6ac3658bd8e00074651817, 0x55408627c944ac000e63b311817bc57ea73b98c9e351b8e4763d1f0cc864591a4d2a974ca6d3a9f50bdad8c0b7680b23323c15446b52282e98b291507026a481138e2d2948001ca9, 0x21275244f968005e3520baa5800074a48c8c0bde2bf539dcc64f1a8dc723b1e8f8656f91a4d2a974ca6d3a9f5090c898e60678ae4751a91458d54aad5aaf58acd6eb834660a83813, 0x678aeb723ae544695228b19772b54a8e546644345086f7540dde590aabd5e00072bf559a17201288f44d77366832d7946df964b5d636972dca2c662208f8db578009e525e4b80025, 0x57a3492bb28b00c0156131d98d3339ec74d67e10252003687a02c7000391817c8d4e6378afcee4f49a552e994da753ea11a8dc723b1e8f866a955ab55eb15990c898ecc949196e60, 0x36b1c3ced400b8f2cf5f1f0ea686dca4000e5485ef15fa9cee63278d46e391d8f47c3260663fda6803389de6e82c875c4a538cac000e4605ef15fa9cee63278d46e391d8f47c32b7, 0x60244c1291504928aa608c45ccf4db28d2160fcae5908128922929000a086e296000da1c764ac000e4605ef15fa9cee63278d46e391d8f47c32b757a3492bb28b00c093548a6532b, 0x21b9dc27096001eef513cb4000e0bde2bf539dcc64f1a8dc723b1e8f8651a495d94462be4a308ea2a3e265b654960001c8c0bde2bf539dcc64f1a8dc723b1e8f8656eaf469257651, 0xbde2bf539dcc64f1a8dc723b1e8f864a28d36be8b2f7304b5ea944310dc2d838059f6540927e5e000705ef15fa9cee63278d46e391d8f47c328d24aeca26d7d165ef2c96bd52886, 0x95236a2a3c18aea46f3b3457473980001c943b051852c000395e8d4605ef15fa9cee63278d46e391d8f47c32b73012522bb6014652646633cc47f964bc62be611d4f27c6dca4000e, 0x990001c334a0a91a17c8d4e6378afcee4f49a552e994da753ea11a8dc723b1e8f864c5323aae4f8d822bddc427990001c8d312514b2c6c36c4c457e4c0f2544ccc8000e303f9b249, 0x8f8642a1499b6220589a0004e26854cc000e4605ef6af46b30db824a078549394e46a731bc57e7727a4d2a974ca6d3a9f508d46e391d8f47c3233684c952e62ccc1d4511c30a0079, 0x72bd1a8c4a0aa6464402a66400072bd18941524e528d0bde2bf539dcc64f1a8dc723b1e8f865986d0f4c99e60243405eab9a309f8501336264000bde2bf539dcc64f1a8dc723b1e, 0x2c0783ad39400094eb36b98b0855b3de522f8a8005222108803178afd4e773193c6a371c8ec7a3e1958a005ceb7b454949d9a360f8c75cca0ea2f70bdc82b10012890745b4ca6800, 0x2d0683aa28885849099b0016229110844018bc57ea73b98c9e351b8e4763d1f0c92919154019e50a5242da524517ba8793569bb43d15000391a879a20e6a0036929a73400099e6e8, 0x5ab385493548be74000721d1a48554d8b13879a404d390016086f39c0001caa43b8e6c9323a497e2779ba0b4371d2ddd31119cde6c0020901eb3700039b0e3550a924a722051e6e8, 0x8f864a4c2174ea841e1bbacf7007d901e68572450d942003a1922630a7e8400304e67400072a91a87244e674d828308ac145ab394e2a49aa45f390003a728746921545879898bca7, 0x948788a2fad4b4f72800062f15fa9cee63278d46e391d8f47c32e8649796c9f2196d72d60456800b669ca478458a51800298aa49b4155888842200c5e2bf539dcc64f1a8dc723b1e, 0x8f47c32da29324bc8a4f8228ca56b1d1c8455d828f4d0050028ceb0f3a1925ba30004e5d743303d4600062f15fa9cee63278d46e391d8f47c33159d0a524da0aac44421104a16d46, 0xec0e2a0014888422058c55b4920ad0a5080173ad84b90f029f8b1000395d78afd4e773193c6a371c8ec7a3e1913028caa534121360a000384ceb0f2baf15fa9cee63278d46e391d, 0x9de464f78a9d52ab56abd62b35b54cc6bf49a552e994da753ea11a8dc723b1e8f866435c9148ea352292bc6ceb181ed00aa8ab4e266028161a8c3798d6705e5aca0003441b0d2a81, 0x98c9e351b8e4763d1f900f8b28b9400162296d0282a0a00039b52814a4d1aa9575e2bf539dcc64f1a8dc723b1e8f8648e30612e5d61e1cbf014e37b120d0ed35b462346050001cae, 0x41876242772450db460003926879c041388b17a65527f5582e840005898b0ca41876240b0064662f474a0c3ad28902c160007216508749965388b17905e8a93fce00010bc57ea73b, 0x6ca44a34617ba8708368b28a9029a3904ef5171f18542000390e8d24b64a2601524d32a92a518c47f750e106e78156984153e4b5ea6413b6a8c0023901ea315b2fc955a000a956ca, 0xa6d3a9f5030518935151d4898517f20cded1ae8001c10bc57ea73b98c9e351b8e4763d1f904864591b0586c563b2596cd676ca44a235b43aad22c91d18000e154e10e8d49d089260, 0x9c043235398de2bf3b93d26954ba65369d4fa846a371c8ec7a3f4290486455d4e22c58461aaa646fe179eaa2c3a9206400007042f15fa9cee63278d46e391d8f47e4191a4d2a974c, 0x24dd9b291ba95127001c578000e085ee4182154e1388b8ca35262f5498cfed955ea684150a5743b33890e078e75d314904272128c8cfa100194e92c57400c2808746eeea10001c2a, 0xa05068901a1854284999a4624e81c1e6013300508c09bae876402a9c4a9b25180d782b1299852e400074e02131c8de2a75f93ceed56bb65b6dd6fb85c6793d9f4fe8141b9d128777, 0x300bdd55e1c27da3330eccc000ea1180217b9060855384dd743b724ca2266516c9251aa3c199af22785bdcf1720026eba1d84ba02a8085b3cb579000382191a9cc6bf3b9e4f67d3f, 0xa753ea142b94c0a3334caa6bc7f75480000e150426391bc54ebf279ddaad76cb6dbadf70b8d0a934aa5d329b4ea7d42717b9060ae53028dce793d9f4fe8141a250eef76baa4c9291, 0x8dc723b1e8f8653a0a36b98b12042b3dee2f022cc08000f062f13313449f8043e1e60404004cd7c743329666003a9a14b3300038217b906085538c8d4e6378afcee4f49a552e994d, 0xf214b2d45b905c30e242dae400238c1989d1caccda1e73214b2d017ccd8eb97e3104e817b360d142000c02a797d909ed0a3e4cc00225888060eb1c91c52210c5e2bf539dcc64f1a, 0x8f47c3247183313a390f2c008f60550966f7998bd8ec45ca04d0d8020005222108803178afd4e773193c6a371c8ec7a3e19a12c51827b9330dae62cb416e2fa1002848c4019dd0f3, 0x28028429110844018bc57ea73b98c9e351b8e4763d1f0cac5182759a01ea2f5bca4c0b65980198b31731cc0495b4c96600682dc5ec7000a4442110062f15fa9cee63278d46e391d, 0x148884018bc57ea73b98c9e351b8e4763d1f0c811628c5989d78157e35c3ccc404e9e6b669ca43a7117815ea59020001d397c2a90e9b4529c542749aa5e6e82d07998d46981478b7, 0x98c9e351b8e4763d1f0c929b40a29014ae82803ed5c415a97092bb489813ed10b0a0d6d805001c8f7248bd6aae000395d78afd4e773193c6a371c8ec7a3e194991c60c24e9480a00, 0x1811cb4e613bcd66153cbedad061c99562f1179997cb300129f8d783878ca526b2c5e3053d2cc008336411bc8158800b4925e09c2a5283ab800225888060eb1c91c4218bc57ea73b, 0x110a4080a599295c4223969ccf89d3ccbec999a9d3e749cd09bc5241419f000289520d42003396a2f9c800281d133f666001811c94797db5a0c393294962f1179997cf8001295c42, 0x11e66656b5caf2de40b74906835b2a6600361259779000c08f331cbeee4ce24945bd33000bcf4b55d926e40058bc60a2f28ad666000c5e2bf539dcc64f1a8dc723b1e8f8644021, 0x72a946000756c52000728c1400075440a0010062f15fa9cee63278d46e391d8f47c3221110a4084a05169ccae2390966f802ae585332fbcee4dd40b11bc2fbc8100048341ad9572, 0x6191868d37e980bcb5550004018bc57ea73b98c9e351b8e4763d1f0c8132349a552e994da753ea1219148c0b5229552ab56abd62b229ae2bc6ccc4028cf6302834c69154a8512a00, 0x130d106c3453c4c02f5aacc007c0a14136ae000103191a9cc6f15f9dc9e934aa5d329b4ea7d42351b8e4763d1f0cc86452302d4aa955ab55eb15914d704052578d99830401ede695, 0x5e0d966a37989df0812837a0a661ac5588148a8003178afd4e773193c6a371c8ec7a3e1950a7cbf2a6745401041a20e0a516a32cbe7a9cb0df00040195988f5cb80f2862faba1104, 0x1d5c0f81b1c15ec52691868c67eb44a25e5aca800ff59be1f00002063235398de2bf3b93d26954ba65369d4fa846a371c8ec7a3e1990c8a4605a902aa955ab55eb15914d7040da, 0x99801c0f332c5400040c646a731bc57e7727a4d2a974ca6d3a9f508d46e391d8f47c33219148c0b5205552ab56abd62b229ae08155153a99d1eb995204a0144527c8c4d633306caa, 0x380d5109f68a905e2e0ebbd1000072914800628d086fda88004018bc57ea73b98c9e351b8e4763d1f0c81243229182a2aaac8d52ab56abd62b229ae0d88e4475bfcf695618d086fd, 0x14d7040aa8accd5e52a8a051105630d554004a862f15fa9cee63278d46e391d8f47c3204c8d26954ba65369d4fa8486452302d48a08105552ab56abd62b229ae0806caf5e3189a75, 0xa5d329b4ea7d42351b8e4763d1f0cc86452302d495e522d3fd10c5850f5100002063235398de2bf3b93d26954ba65369d4fa846a371c8ec7a3e1990c8a4605a902aa955ab55eb159, 0xab55eb15914812b8201b0fdd6ff181ed2ac31a0f5fa20002a8313bc8c9ef153aa556ad57ac5645204ae0811036238fdd6ff3da5586341ebf51000550103191a9cc6f15f9dc9e934a, 0x1f0280018c8d4e6378afcee4f49a552e994da753ea11a8dc723b1e8f86409219148c0a0aa92a9102057948b4bc3a9351eb94a940289f020018b0a1ea5400aa0c4ef2327bc54ea955, 0x8d46e391d8f47c3251489808f5e803a86e2f892a4807f7a35886755b390b4880003b0420002f3235398de2bf3b93d26954ba65369d4fa846a371c8ec7a3e1957928b405a92058d0b, 0x8e4763d1f0ca3492a648ce1b26049a50a8885520c70ca813ecfd5a561a110000711dd42f549feba6b5544874b65f929540023901e8d6219d57eaa0003a70d92a042f15fa9cee6327, 0x38afce464664cc00e76b0dca7018a8008e8335b50dabf1d44880437a2a8000e49a511a10bc57ea73b98c9e351b8e4763d1f0c92522884c8b85eac440001c10bc57ea73b98c9e351b, 0xbc57ea73b98c9e351b8e4763d1f0ca22408800039288d085e2bf539dcc64f1a8dc723b1e8f866709323a2138a0458bd32a9309fcc75d6ca9b524b55454813380c48a63880220003a, 0x8ec7a3e193fb40b330548003178afd4e773193c6a371c8ec7a3e1910928086466274441646988fe90681265e319924c0018bc57ea73b98c9e351b8e4763d1f0cb3d566063a340018, 0x548000818bc57ea73b98c9e351b8e4763d1f0cded780a1088894644eb30da204424d8ca967d751a602c07d8efe7a105260002063235398de2bf3b93d26954ba65369d4fa846a371c, 0x980019f5d301603eb763bf9e8419800092596cc8000040c5e2bf539dcc64f1a8dc723b1e8f865547f67bd8b115003dda059550000818bc57ea73b98c9e351b8e4763d1f0c9d8a0cf, 0xc5e2bf539dcc64f1a8dc723b1e8f86553159800d1a623fa41a129301653eea2a0e1f686ad3d5847c468015e8c4408842040c5e2bf539dcc64f1a8dc723b1e8f86640d0639fd5730, 0x4856c00af46220315f4980c082146990f022bc54e773193c6a371c8ec7a3e1930124b29b4fb01c8623f951d4387da1ab4f5611f2b4004a3082b33000392894002bd1888110852604, 0x469e2675a902def8cbbd0e0fb5e20902128d0018cfe2f6ca1482f4be00126af460111a7899a2044210c57c075a5bd6ef47f17aaeb40065cdc715ebd001f6e73dd780004402acc431, 0x8ec7a3e194696b233c9ecfa7f40a0a4ca544a192ab49c492fdc63d42ccdee437a9f6b7090b56c00492cb92b4000750e8600498103178afd4e773193c6a371c8ec7a3e1957a304222, 0xad98cfec0720b27022be0bc06ab468003178afd4e773193c6a371c8ec7a3e194696b233c9ecfa7f40a0a4ca544a192ab4044e32eb66224575361fad8003178afd4e773193c6a371c, 0x252540191a9cc6f15f9dc9e934aa5d329b4ea7d42351b8e4763d1f0c8840aafa9168a495498000818bc57ea73b98c9e351b8e4763d1f0ce46793d9f4fe814149a34a45aa250c9492, 0x67ada52641e2f2fb33bf000863a895f400040c5e2bf539dcc64f1a8dc723b1e8f865c86425456f80002062f15fa9cee63278d46e391d8f47c3278291de617a00120b0d8ad801248c, 0x9dcc64f1a8dc723b1e8f8651b5b0218cff5d6cdf0ee5a57a319eb694888c82f1e2f1e933200ea257f00062f15fa9cee63278d46e391d8f47c328dad810c67faea15b37c3b9695e8c, 0x253005e417a230003a80b490457844a483800003ae77300062f15fa9cee63278d46e391d8f47c328dad810c67faeae9b03d42b64ef7c2d2319f29322f2663cbea30017e0c5e2bf53, 0xc5e2bf539dcc64f1a8dc723b1e8f8652b7a4623000043f862f15fa9cee63278d46e391d8f47c328dada6ebb7f9c07cb37e461aeef7631e46d56bb65b6dd6fb85c6e775114cf00b6, 0x97800308d49a32f15fa9cee63278d46e391d8f47c3295ad81178c532129993057b3da088311265f3218a2000043fa343178afd4e773193c6a371c8ec7a3e19ada3178642533d1800, 0x9dcc64f1a8dc723b1e8f8651a93adad95e8846254093067b40c45928b62664318bd660000c5e2bf539dcc64f1a8dc723b1e8f8651a93464beb60442ce1b0fd3107d37320032dd459, 0x295daf9739c5d43f334ddeafc00310c5b08521bd6f400085e2bf539dcc64f1a8dc723b1e8f86492634e4e0008802062f15fa9cee63278d46e391d8f47c32523c4c260000c5e2bf53, 0x46a4d1978afd4e773193c6a371c8ec7a3e194ad6c08af5b4cefd7aaedfc01320c5e2bf539dcc64f1a8dc723b1e8f8651a93464bd1095ad813236ab5db2db6eb7dc2e23c41ca6ee5a, 0x2bad5195d46b2da42f0eaad18001c20e008d00188fee367214faf7460000818bc57ea73b98c9e351b8e4763d1f0ca352695462226530bf96af8745d362fc3daeccef488004c11018, 0x8dc723b1e8f866793d9f4fe81412d14a8943c863d182dc73ad1a36460001d8c468003178afd4e773193c6a371c8ec7a3e192d646793d9f4fe814129512864aad220082223a518482, 0x71de50b7c058003178afd4e773193c6a371c8ec7a3e1910d6932881111d2804419ad96e3539fd0a0b058011004168fe2b30002200818c8c9ef13bafcc6a784c2e1b0f88c4e2b171a, 0x980888e2102062f15fa9cee63278d46e391d8f47c3315181e0c93361569448205c0072d49907d56a73102c00d3899626400108103178afd4e773193c6a371c8ec7a3e1905d74c47f, 0x464c0440b2111d2821020c0f064af4cd84823eb5af4ab7a0744ce8bd000442102062f15fa9cee63278d46e391d8f47c32623fa9e5e380f9bd237a00109989d1c879ceb058001108c, 0x699d8c0c25a95af40018191ceda214540130440888e948aac11800440103178afd4e773193c6a371c8ec7a3e19464c0422223a501642581e0c95ebd4cc735d6998ab6a79602c0088, 0x8a91d2818bc57ea73b98c9e351b8e4763d1f0c988feddbe4be587c138e14ae8379b97d7e003754e14be0003178afd4e773193c6a371c8ec7a3e1902574ff2f444c04447058e47104, 0x1111d288c181922adabd10afcc2bf988ecdd4600156f40e899f97f00222602205810428c323688515bd0c08e94bf2ade8140ea144cdd891d03e3848df8000b024c0428c323691022, 0xa3a30000ecd22000040c646a731bc57e7727a4d2a974ca6d3a9f508d46e391d8f47c328805a30b4da250840a2da945416008abd90b0b7b9de2a003f9d9ef0a42c54000b440126021, 0x9dcc64f1a8dc723b1e8f8649464661b5f57a54b3db048bf0028e04311d9b17a0002dab30a3800080ba4062f15fa9cee63278d46e391d8f47c33919e4f67d3fa0506868ca2cc0000e, 0x8ec7a3e193c14953800051c0818bc57ea73b98c9e351b8e4763d1f0c920e89bbfb78f05267dfc00040c5e2bf539dcc64f1a8dc723b1e8f864ee51d4b2c3f7f0051c16040c5e2bf53, 0x103178afd4e773193c6a371c8ec7a3e1931de70400bf51c0818bc57ea73b98c9e351b8e4763d1f0cde9d37f6c204a09bc0378c7382487d9781000103178afd4e773193c6a371c, 0x1146a371c8ec7a3e192527408940f4404d8f311fd74a57bb40ea4524af94a000c5e2bf539dcc64f1a8dc723b1e8f8659eab30179a0b517e3c000ed3638000bc0bea8e04311add38c, 0xc6464f7898d7ea73bcf67f41a1d168f49a505e38091a8dc723b1e8f866604a36aa74f0a112948ec59491616f73bcc00018c8c9ef131afd4e779ecfe8343a2d1e934a0bc73acdba7, 0x98c9e351b8e4763d1f0c92b20f76818092515b2ec8b92002a40818bc57ea73b98c9e351b8e4763d1f0c9fcc67767b65764822aeb20006c3d8c58f003ac16da98355f46d98001b4eb, 0x292a71f907bb40c04928b3d766222aeb2400758632327bc4c6bf539de7b3fa0d0e8b47a4d282f1c048d46e391d8f47c324a36beb4ea91163d4b9223a94000b759b5f418bc57ea73b, 0x5b1fe52457be500018d502d1192cd88a609d9991d4a04bc57ea73b98c9e351b8e4763d1f0c98090b7682fcc6457265000e37b18b2600980103178afd4e773193c6a371c8ec7a3e19, 0x24a472e00022972618d502d1192cd889f530bc57ea73b98c9e351b8e4763d1f0c988fef7bce548ac04891c513353e5800bf482e88f2cca80031aa05a23259b114c13b332381328cf, 0x81d0996d23fbd08a5e5b4c001300c6a81688025e2bf539dcc64f1a8dc723b1e8f8654b92cdbe84593ca65b04e4cb9148306413088ebf241ad94a5003032e47cb80185332bab56a28, 0x251d4a646d1e031aa05a2336227d60a60c023ccc60a75598b24000251d4a6405b68f0fac139031aa4466c4578afd4e773193c6a371c8ec7a3e1920c1abc7b410e132c2839548e37, 0x11296f15fa9cee63278d46e391d8f47c32c05d91c84c283508a6b5980028e18d502d100452991b478cdbe84582724c180915d91c609461265047d831716a5b7464850160ebf54a00, 0x8732ca8de99a086f03bd0013392bd3d1d25cca32d381fc90028e04319dd76411608b28004cd1c31aa05a20099b114c082e77a0e0c47f6c656583718bbf2400a382df5820c6a9119b, 0xbc57ea73b98c9e351b8e4763d1f0caedbc41831ed04c283b708e2e4a89d345f639819eb631439c303040dc74d10400133470c6a816880264956623fde920a7cdbea6022c11060ce7, 0x36258e941e4928c2998514f2c0011c5cc05f8bc74efc9001b07fcacb08e2e604de1cefc90ea5800238b9813777c446f92004b266a796002fd7aa382f02fac10635488cd8894a04, 0x7d60831aa4466c457e5281258bc238c084946141af87996878018c6c51c17817d60831aa4466c457e52812f408962f08e3021251850670852f8793d2404ee80f3c5070e88af8dc08, 0x463031aa4466c457e52d1ef15fa9cee63278d46e391d8f47c32862144978955f8ea670e0002318d80c6a81688c0e6c457e52810ff957507933308721a0ef53e0780008c651c1781, 0x98c9e351b8e4763d1f0c9092abc604cc5e2e9bc38014702062f15fa9cee63278d46e391d8f47c324a321b5981e0051c17817d60810d90f3a506ea87419e87a0400017817d079d283, 0x6732a6a62ca90d282613a9d9c000c6a81688cd8881178afd4e773193c6a371c8ec7a3e193017a5ace1733800c29c9e65a0083bd4f32c0002df41ea3e0831aa4466c44a5bc57ea73b, 0x874199d2c9b91d28c241374289022cc13e602b4b53e00602fc8b370051c0818bc57ea73b98c9e351b8e4763d1f0c988906b654b0014705beb04d90c6a9119b110214a043d3a9072c, 0xc14b19c076f2eb010e006464ebb6c81c0e0002062f15fa9cee63278d46e391d8f47c327740945ba78293419c000451c31aa05a22f15fa9cee63278d46e391d8f47c339b7d08b041e, 0x4fa968e18c8c9ef131afd4e779ecfe8343a2d1e934a0bc7012351b8e4763d1f0cc3b4e22238c0849487ac0725296b39bade829d8a1387826c3eb00051c0862bfbc25a00042968e18, 0xbc57ea73b98c9e351b8e4763d1f0ca7d604a322a720d030124a2cf6caecc4455d27c009f0451c0818bc57ea73b98c9e351b8e4763d1f0cac1787829641a060249456cd95d9156000]
private def c_0_1 : List Nat := [0x2433e1c0054d1c0818bc57ea73b98c9e351b8e4763d1f0c988917f652c00008a38103178afd4e773193c6a371c8ec7a3e1925191539068180925167b65766222ae952000451c0818, 0xa9cef3d9fd068745a3d2694178e0246a371c8ec7a3e198718c937965b434e522e98444bc8791c70b5308015208a38103178afd4e773193c6a371c8ec7a3e196f3657652c01157462, 0xc6a9119b110226e4523ae920946105152004fd1c0818bc57ea73b98c9e351b8e4763d1f0caa560ce309e1bade3b140c73824b2956cb0f98400a9583393e9952d1c319193de2635f, 0xc480ba3e2060f0e0002cc2fa0f0635488cd88960475e51f04a96c8595008962fc87070a811eae84d1fc7456653380018d502d1061cda518414580013e993082df41e984b28f82, 0x22c1567f750e1ce8683bd4f8b00051c16617d60952d99607831aa4466c449f4c8214b78afd4e773193c6a371c8ec7a3e190b2a160475e2fc8707410560c5d67438facf3015940b0, 0x5985f41e962c1ba9f4ccc031aa4466c44a5418e204e74121a0e990002cc2fa962c1741e6eaa431aa4466d3e08022ad4e7f998c486f555801529f4c98416fa0f4c031aa4466c44a5, 0x418736fa962c174ab0209886940200008a94cba8fe0b30bea58b05d079bb47c10635488cd8893e0852de2bf539dcc64f1a8dc723b1e8f8660ee28920a0cdb211b92aee99df40800, 0x9dd7ef11a8fc6e3d1c8e9840004078402eb20c0983c220005022fd8407c3a23124483c000203c20175908c4c0b0c00016120b4201600044443e1d8182c001b0d40c10000c6a81688, 0x971d512df11a94002298d4cc219c8de2bf279dd82c362b1d92cb66b3886d29957949793c9ecfa7f40a0d0e8a8c43168bf486fb9912f23a89e54b9408518c972327c000eb42640127, 0x4f800082298d4cc219c8de2bf279dd82c362b1d92cb66b3886d299579493eff5e29548b911845befb3827c0004114c6a6610ce46f15f93ceec161b158ec965b359c43694cabca4bc, 0x4c72353bc57e4f3bb0586c563b2596cd6710da53384c2e1b0f88c4e2b177b7f8d8408dc1e345b15528004531c8d4ef15f93ceec161b158ec965b359c43694c98432af2927d260a, 0xb0586c563b2596cd67b4a668a8cbd8f9fcb01ae0c40ce00148f0aba43dcb07f7b2c0002d7bb3cfeab00010453bc8c9ef153aa556ad57ac56454234ea86bc2d0a06852c481d706aa9, 0x282a54889673112cbb2596c48fe5806c52d1ae20c960002209acfb3a92e1c1b5a4bc7a6671b34d44b002bc72cc3e8b5470e000847ea598d4cc219c8d7e773c9ecfa7f40a0d0ef127, 0x9f4fe8141a1d151954aad5aaf58acac0535c1b452648335000082298d4cc219c8de2bf279dd82c362b1d92cb66b3886d2994f8fd4a529e4f67d3fa0506874546552ab56abd62b281, 0x7f4a800965111a2a605a4a8003520c522a000227c42221fa94966a1f4a22a12413109600022165024844540131a99843391bc57e4f3bb0586c563b2596cd6710da5323f5294a793d, 0x6b3ecde730001112960dbee045b121cd90db969cc00667b9e100a39680008e61b33210fb790c100c3518d034d36497a580002331cc2298d4cc219099ede42343224b6c895048481b, 0x1b14a552c11a18e6244b11a2ac33980008212588a635330867235f9dcf27b3e9fd028343bc49ec161b158ec965b359ed299a2a32909f730d8a52a8a0d4e68348c08367300010e623, 0xa0506877893d82c362b1d92cb66b3da533454612e90e61b1cd4a866fbc9f07300010429f114c6a6610ce46bf3b9e4f67d3fa0506877893d82c362b1d92cb66b3da533454612e90e6, 0xc8d4ef15f93ceec161b158ec965b359c43694c9cd029f30866793d9f4fe8141a1d15184ba43986ca582a186adf7931176b337a8df61159800429f114c6a6610ce46bf3b9e4f67d3f, 0xaf06ce600114c6a6610ce46bf3b9e4f67d3fa0506877893d82c362b1d92cb66b3886d299a2a313e4ba43986c73409416652662a5a6a3418d0fa807f35188f22e105684b000104531, 0xa1d10a50b40c298a434f800082298d4cc219c8d7e773c9ecfa7f40a0d0ef127b0586c563b2596cd6710da5334546552ab56abd62b244529496029ae0d9d7141920d46d31508cc0a2, 0x41852069f0008a635330867235f9dcf27b3e9fd028343bc49ec161b158ec965b359c43694cd15187357a7ca45aa439aa2817f3186a730046042af98ceea75f9e1867a199f4fe8141, 0xc1e34f085553d8fe9f00010422298d4cc219c8de2bf279dd82c362b1d92cb66b3da532525792ce636660c85aa311d78349f5496650d40da7c00af16bca587b54800082a40941a6a1, 0x1190148b4972c0e60002090b8a058000429305028009f2588888a5548009673114c72353bc57e4f3bb0586c563b2596cd6710da53384c2e1b0f88c4e2b16610cdeca4af2227c408d, 0xa8a04a0c6230d5150539b7ce07526bed480181b443a0100010429f5488a6391a9de2bf279dd82c362b1d92cb66b3da5324bcf67f41a1d168f49a50563b4f5140b188c610c9415e73, 0x219cc0004098a9f61c661e146f2401340001114c6a6610c94894bc258000822c8c9ef131afd4e779ecfe8343a2d1e934b60b0d8ac764b2d9ace610c886d29925a7d52af5e02b1da7, 0x122a4f1939c10e6eb6242a40004114c6a6610c8052a4b5e13454af4a218e6242004dcca354ad8863171ba4d6a9000044531a998432503030d3e8b22aa400d87e9ad3e00721d1c6bf, 0x9a2d9a83a28c0d8a00022a44531a998432014a8a896af4a191986d0e43d0cb35b33c8676c7acc0001114c6a6610c940918f5d10d66000208a63533086402951512d5e945e1350c73, 0x98d4cc219251b5986451a01e486203fd821359800082298d4cc21900a54544b57a5152b37328cdacc403c90c407f84cfac52827d86435480008013688a6353308652a2a25abd2935, 0x5e04c80fb548a886f851ca8c67f603d05ef8000125eac0dca8004017315f000218c5e8c5000104531a998432014a8ab548854e6d28b35e04e0cc1202a400041508b5488cda51f401, 0x2d1cc7c856038ce8f8000104531a998432014aaf026a9203ec38377c2fe58483a4056cc02d15c715a693e000a90088a6353308657e4835ad8b47389a1658000208a6353308640295, 0x208a6391bc54ebf279ddaad76cb6dbadf70b8dcd52610c8052a2a7c25242afbac88b57691dde58c0720f9f0000088a635330866f26396000082298d4cc21900a55781354be182af, 0x24e44531a998432014a8a894af4a330c8a334a014cec6286d6cd4303140004114c6a6610c8052a2a252bd28a936b30c8a334a014d304339d8a1b5b350c139004c907146a1666000, 0x7dd46d07980d1ce4125331400040088a63533086494a94a8a946ac32049a120b4000082298d4cc21900a55f0c50e3edcf39252a4547aa39e5469a321fd9f5b2b54400dc809ca8e00, 0x7fce55351555fcf479a3ce4000475df8da4a4e8a838c87396d60d97b9fceef667be8b17f00012f52b25276fc0007262f40002191012ba880008f89c88a63533086402951531438e7, 0x308640249bccbd38d00da01d94700190c6d09c800082298d4cc21900a5454f8252bd28a962a1880c19ca8ed0643fb3dec586280008c54308a63533086402957c1295e2a4a1018213, 0x308640295153e094af4a314e8495bce54747b4332fc6d0e1985d005e9e4863180ba474c5000105401114c6a6610c9289339519d101516a1b1d83837af486311e3a6d0000208a6353, 0x1e0ea5ed219b3ea2bcaf1e0b6a3642009600020a8c95151d44015d7e9d862a3b4001a8d31e51c00c5548044531a99843251903e000c5548044531a99843250adba400045488a6353, 0x1d191c6da359e202c1413140004118983af4778bd8ac18420429036280008113d40d8a000212c64804a08c4cf4548000801114c6a6610ca5454a96292d5e9474ad887297c51c3968, 0x5192846e779069da6d9920e28d42cda000040885211290012c022298d4cc2194a110863151989b0e33b3a4c8b3553e0004a4e99064a3748008c4b00b299e9b1e2a58a945191c8843, 0x768edda003a1adc934c60008eeb7b9b4767a5c1c2007740de9ccedadb0c943167e080044239d300eb7b9b4766631bb57a3121bdb02000219d00645ea8c862370e00000422190657a, 0x32600a2dc901d5cce19a1ad8a000208c4d29c030b000002098462a258044531a9984324722304220b4e1255064b43b4f6597fb98db80001108f816ce08ce8032601717a241ef18ff, 0x9160401814a3e0627f51be00001114c6a6610cc84572291e0400041508d42260f02f00000088a635330865169124b7000040088a6353308648cc519be054234ea844d2905a7092a8, 0x67e045a644a2a48e444d2d1b45b3c304267b7a37270a854800081f090a1fcdc00010960162b7300f867a6f022d322508e4421b8db4743c2ed821262800022298d4cc21991a8d5321, 0xb7dc2e3731310cc219249108efaba1b302c17f04c049d50154bcb40100064a332390c779c0800957fc0dfc000475bdd3a6395e0400046627438f80028d587f6e00008c54512c02ca, 0x13a78438fad9688e435b09c009e10a52675b2d099438f000390e9e000fc7aaf2d15d3c271325c4e00072793c000208c80944495cb70e64608000498e46f153afc9e776ab5db2db6e, 0x4a4ceb6951306872a17595cfac90a8002a572f2284d0e4a0540004448544c1a4bb24727d7585400042390c6f8f5795d927d75870e092c7801749e10d6ce8b67212b1e004121a0d08, 0xab05879ba91184e234303e312798ceea778d55ee9288a50f696d87ed30694d1053b074f15d41ec0516990e8c00a8020d081e89c0082c14182a15000104e828439dad8f0a8f53c21, 0x3216dc8c89c06c56000225026957e8c946647218ef2fd0001026eb7ba74da55ad3919ab4319d062439b3f4001990dd6457691ddc5a3675a5c00c161dd47b767eddc682b00011050c, 0x60a502695c0bacdae43a38d74431580008868c08c1f53988561b3b9e4f67d3fa0506f1278d46e391d8f47c3344a1daad76cb6dbadf70b8dceb62b09a552e947ec0476eb8a0c9469a, 0xd503c200809438009e61254890c32390c77986001d6f73698dc90c000102b0d11a181f1893cc67753bc4f2d51a9edae373eb64727f6d8ed02dd1ea0dbe3f700cdc68973a18adf574, 0xad84d2afd1e8fc6cba8a1d06a1b4889c000409a5584447e90c4c8a7e800082760c302627000126c1b7f0498627138027091a30b139360030586278c00008e76abea0cf209c333688, 0xc1bac5a9f000105718098561ce78689e03770d2101f2798ceea778c8daa356b8ddb2396d8edba3d6f8fdc033714addae77561111d7141906d4738322a04e000227c2a2b8739c4f7a, 0x2d392286f158015eb66110c56000a8adcf0e8c09c429f9b24c7e3d13800083675c505a354186ef48b89cc8c03d2aad07a0007842193600010101286000082180869080fbda4c403f, 0xb85c6e6274a8a85686203091e89ba486eaaf2d826b722bb335c923bb9fef209000102a18bc436a73b98c9e351b8e4763d1f0ce46793d9f4fe8141a250d2a1373c3a10d60e56c564a, 0x8d4f6d71b9f5b2393fb6c76816e8f506df1fb8066e344b9d0c1247615d056090025c7e2b000102a18c8d4e630d9dcf27b3e9fd02837893c6a371c8ec7a3e19a250ed56bb65b6dd6f, 0xacc6a6610ca09838223b9d29330d0504e582b3d1927c1e801429b2b9f19227000fc33219148c5af7319fdc8f6251619e180003c2eb20c0502a000ac344e1893cc67753bc646796a, 0x7ead202551da8a28d30f824000498d4cc21911b9c350c80a4c4c0c3012144e3250300131a998433789de31c2e3064d6280c0024d424a7229ce89300160c0487a271169019a4c0004, 0x72008e809001108eda7238c86ba482f44c0240bf8d86f96bb0c6787b808004423cc6a66101024306660bdcf60200010121598d4cc2190c0f5844722304260c74d69c87471a9cb043, 0x12c02ed04824000425a5088470084df6b860b0cb68158364132d0600008e715320b689202690c1798d4cc219049cc957f5799256ec7fc5026839ab06045004802635330864657f, 0x5507cff03519e41200020482d08200009694220044531a998432dc193313af81d831b46d04856147c809dafce655165405b1ea98d065708f40074333847a00009b412858796d6015, 0x918b4c4cc5d0d8ed737d0ac120054b15144b008892847222d07a091928cc464718085009000118aa925a508eb41e9111401114c6a6610cb313af81d831b46d0485448e787bec8111, 0x90150a2b46111c12000088a635330866686b2d8009601339d6d0b91e80033219108c00041185400041503000c5258044531c8de2a75f93ceed56bb65b6dd6fb85c4c219548264322, 0xb55aed96db75bee171308641250b998096015103166a01595928472230426ff368ee025b0001026130012c022298d4cc21962a28120c0ae004c9d514a492a83248c463d70b58b6e6, 0x6c16f2378afc9e776ab5db2db6eb7dc2e250b9980960c598ad28472230426127fc2c386da88ece6f668405ce7f3ca8cb60002090e600020703800020482400114c72378a9d7e4f3b, 0x3606d215e7dbfc24072d800081b0d8004531a9984320104921b05b4e992462349855c2671ebd1ce7c2b25d923d0001034970012c022298d4cc21974a512600114c6a6610c8041248, 0x24bc3d114c6a6610c804906025a81124301240505b0008a6353308640209240f4b05e2d83166892810d743d0008a635330864123d2c004906025a75446491b98466d49b502a26, 0x77b78fc2700010223d0012c022298e46f153afc9e776ab5db2db6eb7dc2e2610c824903d2db8db044285cc56946103028a7048005774158007a2298d4cc21900824905b060994e5b, 0x60044531a998432092529c90744526d50272dc30fd082d800101b86204fd06979f80004040200001311d04531a998432fb88848d6bb730cc792f2d80018a84d8f5f7084b86c4e7c, 0x2da508e446d38ca4483a305c8132aaa168733f18862a32d801e8f63d9f80001114c6a6610c824940c0a96c16a83a12670e370a70b4667916c000b0f02c00040f07800040582c0015, 0x93ee0c1b4b945a4070016c022298d4cc2190492896da29225f7066086d0a398a224002298d4cc21904948b6012512c26822ab088e435a1214e02142240001114c6a6610c824944b, 0x5a124bca001000045b0088a635330864124a0609950a73a01c0001114c6a6610c824944b038550c734a009c87401000b601114c6a6610c824944b44968885f4a0304ca7241d11407, 0xcdb2db6eb7dc2e201258249402118ae4724b98b64a52930da58b16f3c4ee01000044531a998432092512c0e9401111b4020008a63533086412520116c024a25a508e436084caaa8, 0xa8880131a99842a00078402eb20482c0001010482c077e07851120f86e04090025c3b0203800020214425fc3d0a07c370201000020b0f1ce12020008a4f319dd4ebf78c8da8c36b, 0x4000020c22378e8a7be3f212080e8a0e7112200018926d0fc88a76e85888000084818430b11209021b2122044000043a6b8811000b298d4cc21911922469b3110c00220c898000b, 0x30a227a19ce4fb3b3f1b5028343a2a3290f33426d5a602714100b5823c86a7139c48bc0000808248103bf0961e1416c0001884486c838212c00010629dbb7c40bf212080e8a0e711, 0x524da1fc5c215398d7e773c9ecfa7f40a098433aa4466f399d1b2a14e747050e8a8ca43ccd09b30138a08b820d4e2d22f800020c493687f1722355c0082daca633ba9d7f553c, 0x68b4c0c6c2ea2dbe4c0300018926d0fcbc1098d4f546144067379cce8d8be4b0a20589051a97800010854e62610cea9119bce6746d040ea0c68fc25c147ba928b0d388b208bde44b, 0x98ceea75f9e10cc33d6ab80333e9fd028343a2a3290f3191a15a060003124da1f81896442db540c000097818926d0fc29077e16d02970e8ec20a882c5a4f31a9ea8c2880ce70a19d, 0x1048960000ba1f87d2200002060624964a798ceea75fc8dee784330cf4333e9fd028343a21493aa116980a183510806cd40da0ebd0239a08250921800020c493687f172f01964a7, 0x444a0d418010002c19bd0b404020000498150800824077e07851120f86e040200204ec027c84262612600018524e8b706444b87496d31b3b0407bbd81c201601058000c30288a007, 0x34bcc62c60018000207d4f2331bc57e7727a4d2a974ca6d3a9f500a86578af295480baacda22d56bb65b6dd6fb85c6e775bb5dc6a6c60018000c49018860201000059b048435415, 0xb88145b4803ac60af13b8580191a9cc6bf3b9e4f67d3fa05042a19a1a328a070054ae60515814000207d4f2331bc57e7727a4d2a974ca6d3a9f500a88c33aa5e2bca59ba92200b23, 0xa753ea16ab5db2db6eb7dc2e2060288c3323920b42d252949998360f000040fc8c9ef13bafcc6a784c2e1b0f88c4e2b16da1fe351a360ad26954ba65369d4fa85aad76cb6dbadf70, 0x2e1056843000081e15a9e466378afcee4f49a552e994da753ea16ab5db2db6eb7dc2e206028780e191685a905235275f12809bece62b000081e15a9e466378afcee4f49a552e994d, 0x218fa121240945a81f0dc087c00141cc80f2620f87c0000a74042d51a00640f0ad4f2331bc57e7727a4d2a974ca6d3a9f50b55aed96db75bee1710286550a230124a2c484b388cf2, 0x294aa955ab55eb1590194480ea6a1dc6c29ae00c001f0dc088000008081e150cd4f2331bc57e7727a4d2a974ca6d3a9f50b55aed96db75bee1710294af69d16a8f06323ea004036, 0x93d26954ba65369d4fa85aad76cb6dbadf70b8814a40384bf83e1b203eca02555b29467c0180008251280026150cd4f2331bc57e7727a4d2a974ca6d3a9f50b55aed96db75bee171, 0x75b505a602e28da6321a259691521800260f0a866a79198de2bf3b93d26954ba65369d4fa85aad76cb6dbadf70b8814a40339935f6590d871a80300004260f0a866a79198de2bf3b, 0xb55aed96db75bee1710294af643753f8ee51c1b504036218001e150cd4f2331bc57e7727a4d2a974ca6d3a9f50b55aed96db75bee1710294b0985c361f1189c562e518d26a344a36, 0xa85aad76cb6dbadf70b88173d9fd068745a3d2694337b290f8064326180b7a7c74a0d418018006c836996c009c458d63220260001e150cd4f2331bc57e7727a4d2a974ca6d3a9f50, 0x91a8c30a4210f86a8382204a05b65174f8b4620c406006d0081e150cc1502516ec11a8711a175a4b4270f8012351bc948df32860000207856a79198de2bf3b93d26954ba65369d4f, 0xb3687e18210f82c0029331a8323e980a2c4451182c000103f2327bc4eebf31a9e130b86c3e23138ac5daad76cb6dbadf70b8d26954ba65369d4fa805446190280db43fc6a346c16, 0xa753ea16ab5db2db6eb7dc2e20511865b5041f940309b129a14e0300018040fbd8af06201b28c3ca401856a79198de2bf3b93d26954ba65369d4fa85aad76cb6dbadf70b88144619, 0xcd2ed94cb6d36dd4eb7d3ee150b88180a2b51e0c40360b0d5060329330b6323e9412cc40906e0402000081f7b15e0c4016418186ca30f2900615a9e466378afcee4f49a552e994d, 0x93c52108313a440328412a8511240c0006008429e2412d4e06000093c5210b308803060154ea124014001d25b4c0a004a28c6403000081f2798ceea75fbc646f749b5056956b, 0x10853cd77e5c876dd58a060a1e00005989d7c0ec4afc7db9cf2180000404214f1480a064a28c06471da75f0fc09bec4a167b33cb06024141ccba8120efa7322a2c0a003e0c58616, 0x6f2a1c481398a21020000853d793310c00da01278b4e67917456dd281f19a3e0000404214f1d2e4a8711cc5600733684a207908000da1280842797d85838f0589ae0add408800001, 0x571d0906bb937950ca8114412390db2d141619af8960058c1502dd821ac86000083004214f3ce745a5082550a2248f8000102b68049e4a28c06470c169cc1e100f8f2b80b1955a43, 0x48140001010840a4310031b49e25b5df81eb92114edd728203a81282a1951662126f20d198685e655e82000040d068002a81bf83a1a68b9c485d510680002108148620062787b7c, 0x6e940ec9b6507c1a00010853c089c18ce84965a9dba1f281d9940800008429e6f2a102513b849bacb31120809b04000020210a780ada100307c08731693a807625df97c3a12150a1, 0x404214f0141052031e1289d7c3308e131dbedd0fc1285b26cf30120a058682ea0510319dd077d5d9140a0001279b40812835bda9289dc24cb7d86c1000010853d38319d092cb, 0xd0000202028184208311fd4ecb0486c3e9423b050412849cc5111068000202028193c0804a508ec14104a0efc84d747673141f8b41f6a020000210a794e9b2402001330991d8206, 0x6405000214f124e8c1238bd28c20e850aedb5d348663c37bb828000a0f52e1d81074000202818420d544e01a00010140c214f034c01a6091d280953a6cc40d00004429e4104a0f20, 0x83b5df8c26c8207671429a226a31f02000010a0340405032794e094a00c8e9d60a0825078496850e30e800020d010140c214f2a0e84953a89388b0a208ab077e308b43b7580cf697, 0x2808429e6091c8494614181809be16890a1040000205010853c06068503a742402182474a30812a10d3e9e70615818000901278b4e439a144e1a0000404210e9d0280d02a08241a, 0x4049bc7406a513c496d0154e140d3eaf26c31bf946733cbc8340000a50429e249693a031918deacb951cd0a1f88868000183bf2125a1d9cd0ad40d87e22140003012a7068000cda, 0xfc1c3a080000528214f124b41e31b2da01b193a1ea3a42c443e0000a50429e24848281d2d078c6cb6806c3e3288bd450140025146030c07800214f3eaf26351bc8f21d000084206, 0xd0c81a00008080a9423b0410066d0853d0706851941a191e430cd29a80ba49a1378300000ba1343a29ad034003e370280030159400d000040cda02808420809378e80d0d0942890, 0x53051f46bb9329b80d00004429e24250b41e315759e71193a02800008080a9423b0410066d0853cdd0c1683d386f2a14c2506bf076cc192b1b87aaeb9c746e5e834004706852bacf, 0x5f81aba3a22021c75a42a2e243c068000abc4904c049e12969f6f80400004054903128316e0180001010853c0503368100d062a0e849be28a0e5a0280010066d01404214f034e848, 0xc001c6059bb903a0002af1241375871f60c010853c74243014ce40a1059ec129060000549031780210a781a7453052ba7122021ece44283400686e050000101015240c4a2f0429e, 0x38b280c0002af0304406809240c4a0853cbf718740c3a9c12546e645a00d8457745038060003404054903128bc098853ceb0e0617ee303076704951b99166c22bfafb02772045cc1, 0x8180abc4904c04214f095f6d60e06c1a5a0435088492c9b9c408000157892098093d06291341a0002af12413012781a0612c18a44d030000a92062f004214f06088063a1214c14, 0x12781021ad0180a920625178135b851f673721d17e18360f2015d810c4eca30a0001002108180abc4904d3d5a0a3ece6e43a38d7eb7062525f7d19d74300003015241c0db502800, 0x200c0202a4818945e04d3c14293043a737d8706eeb220500001012780abc0a148312f04248189410b92247431afd463a18d743a00040180abc4904c04210dbee0073363903000, 0x3a1257e1d1d06197147f18c38a3810c502ee608b80400028084208030501a73721d17e92062503a3a5e04d3c1b0c1b2045273140f07667860000104018280d39b90042188448d81d, 0x4046d73440c8724238a1e73082982a0c0ca74940800008020536b9a213831a11d50f39818000202de8c86378814000225125a805000093c2102a49780c09a500c080a034e6e4, 0x2913e0a5140b4a083438ae81200008080c0804992f52379928d2806a35dc4f23e9ce0a1048a98a215208f446c10300004cc78928320d0aa441e17590241200070341a0043a60580d, 0x9384c000bbc040000b9883c000baf838000ba9834000b9d824002600808160610b55c0756f81e90e6048d8e4af97449a4522e180a2c620919680600004040670354437a79b98d2cc]
private def c_0_2 : List Nat := [0x381c0009068381e100980416021345f3d9fd068745a3d26971c147369c424a0405410001300a72490a80004260a018da8310b546a36579498c5140930241b81050000bbd850000b, 0x7320c28216ab806a7534b7dd6cc78174a50440940f8c66210862b4030004c02008180ee641bcc104a364d1986034a01aee2791f4e6ff51094280013008114803928c8cc0380016d5, 0x501e08b1050001409826c2140002c1d600a0000e0804d640e00038402758038000e0d05d5c0e00038201356038001791040000e1009d540e0005836a807000040426030200ef3, 0x9800c88977619cf6305c028000613086b808578d87f300480010260302c43694c968a40a5282000090403ece0800024200db302400090702eca0900024200db202400140484ec609, 0x1cbf01c03000040467182001ce86b9c81e005c238220e0001c4426010040c0a148264623255f93aaa0625146471dbf0f2b80b1d4ccf6712141a00038880c26010a413231192998ff, 0x7f9a4fad70180044071300802061482406950628e46234a12aa204550b814795c058ea667b3890a0d0000404d77e1c81400024ac0800038880401148264623051b41a0307bb0e084, 0x7a840f4c808001fecc210c1ce12000080e26008a412d734a8c18957e25cea032557884b83db201a108484400122a288200013018b2735103400071300802290492806950628c1acc, 0x21038ea67713b00a6c068000401131292ee8891a436e251124220013018b20d6a289f61b068000e01010980c290492998d77e1d4d2a30625d2a11092e0208506b862271080000309, 0x3888040113018062904c8c464a66034182551878d28073815c4a62c86da805000084c06251d00a4937addc2382c2f68e05000880e260100420290492998039188d2a1e1e83422fb, 0x38000803011900a00058980c03108215e2d350fd54853fbd80800038884c021482495231180c0a6d050112a9d0f03dd8701c8380600038080a0a018a4120c1287008a37d9e40800, 0x3b301e000482dce0e0002416fb068000a077c02c00090409412000182c420857a745a08000980403251913a0b000980a060380d547f0482400061301c0af667960120002098044a, 0x78ec1200010211e02000201808000040c262c8040003058262203000040c8501800040101b8802000201c061501800220f011c8040008005d011000341c0a3c840000f050280005, 0x802030515802000802134030000408260356c040001828200d00808101a00800020e028240ec7008000411]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 666115 481952 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 831 65 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 481952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1305968) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005a471000524710005e2710, 0x5a8710005e67100056671000526710, 0x5a481000524810005e2810005ec710, 0x5e68100056681000526810005e4810, 0x5e2910005ec810005aa810005a8810, 0x526910005e4910005a491000524910, 0x5aa910005a8910005e691000566910, 0x562618005ed210005a9210005ec910, 0x5a461800524618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x562818005ec618005aa618005a8618, 0x5a481800524818005e2818005a2818, 0x5e68180056681800526818005e4818, 0x562918005ec818005aa818005a8818, 0x5a491800524918005e2918005a2918, 0x5a8918005e691800566918005e4918, 0x5ed118005ab118005ec918005aa918, 0x5a252000562520005ed218005a9218, 0x5e6520005e4520005a4520005e2520, 0x5e2720005a272000562720005a8520, 0x56672000526720005e472000524720, 0x5e2920005a2920005a8720005e6720, 0x5e692000566920005e4920005a4920, 0x5a9220005ed120005ab120005a8920, 0x5e2628005a262800562628005ed220, 0x526628005e4628005a462800524628, 0x562828005ec628005a8628005e6628, 0x5e4828005a4828005e2828005a2828, 0x5ab128005a8828005e682800566828, 0x562730005ed228005a9228005ed128, 0x5e473000524730005e2730005a2730, 0x5ab130005a8730005e673000526730, 0x5ab138005ed230005a9230005ed130, 0x5ab140005ed238005a9238005ed138, 0x5ab148005ed240005a9240005ed140, 0x8906201005ed248005a9248005ed148, 0xb1062010a9062010a10620109106201, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xa188201091882010bd462010b4c6201, 0x94482010b9882010b1882010a988201, 0x9c4a2010944a2010bd482010b4c8201, 0xbd0a2010b4ca2010ac8a2010a44a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd6820109ca22010bd0c2010ac8c201, 0xbd483010bd083010b4c83010ac88301, 0xb1ca3010a9ca301099ca301091ca301, 0xbd4a3010b4ca30109c8a3010b9ca301, 0xac8e3010a44e30109c4e3010944e301, 0x9ca23010bd4e3010bd0e3010b4ce301, 0xb20c4010aa0c4010920c4010bd68301, 0xbd4c4010bd0c4010ac8c4010ba0c401, 0xbd504010bd104010b4d04010ac90401, 0xaa4e5010924e50108a4e5010bd68401, 0xac8e5010944e5010ba4e5010b24e501, 0x94525010bd4e5010bd0e5010b4ce501, 0xbd125010b4d25010ac9250109c52501, 0x8a506010bd6850109ca25010bd52501, 0xb2506010aa5060109a5060109250601, 0xa45060109c50601094506010ba50601, 0xa45260109c52601094526010b4d0601, 0xbd526010bd126010b4d26010ac92601, 0x925070108a507010bd6860109ca2601, 0xba507010b2507010aa5070109a50701, 0xb4d07010ac907010a45070109c50701, 0xbd527010b4d27010bd507010bd10701, 0x9c52801094528010bd6870109ca2701, 0xbd128010b4d28010ac9280109c92801, 0x9ca29010bd6880109ca28010bd52801, 0x240000000c000000040bd68901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x8940000077400000664000005e4, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e7400000e64, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_1_0 : List Nat := [0x572cc21805e9c14e754935f0479663b0b383003fd783cc100303045e1158c5102a4924004221a1581002140f04c0002c00abf80116954c984e17e73130e4d230800dc49b0459217e, 0x67800626106dfd661045e0d5d51a96117a70bf1b8ea64808bca2d7c11f5f4cf401599851001f4fef13e8010c515e2dc8a51004098c2f178000f0484a1f08004b54aa40018a2c1b7f, 0x59840a253c02f4e0a7bf1d59e924c2f1090a6e021407f11b316e56288016064313e94000288c4c20dbfacc208ba8e12a4bdbf1b8eacf808bd78053ea80a6566914c002422b316e60, 0x9b259ccdb8b130e44f6914c008638145160dbfa7d4ea4599b8215faf14cc35b84beeba0591c91612593c98a6003aa19084f6e331402404260c2003f9f599012794c0031459841b7f, 0x3e84309045e9b8eb6317bed796502915382f0059ecc7d00255337e30800625342a1ea15184d48c2954cdf8a6000681d6661000c57a5385212a15117d48dc53001c0628b4314d2b7e, 0x914dac17f171846200188be6d7f308bc0031458bd2a99309c12ce68b130e45f690bc002f298c5160d5984209805e9c14e755e1158cc90290d382f0014ca23145d46a5683083548b3, 0x1fc3d1a8f8a2480031170eaeb7430800a23117a2c1a974d2cce02e0858ca7646d0e81a00188bd165106a5d6670082f4a651006030853000c516954c984e0967345898722fb48a200, 0x40be56e0018c585d61b1d8ac8a0b2940fb51b45494800458bca292068c4e0da4fc585d61b1282fc5f73348989f002554622500006296645f8dca3320a1de9f0036a007038000c2c8, 0xc0a120cc4161c0000d4422a26510045a2f18a8546b752ae4647422768bc002f2883516346418548706d2f8e40d00034a23117a2d3ea4483216ea32817d82d243956088b000a1e283, 0x2f3516a2c5f0022d178c21d0b09a8544ab52504653e002f9556c55001122c0d800ead36aba5aeeb6cb6dbadf70289c178c57fa2d1f714baccecde560152e005e3fcea7747b811600, 0x282814743a20a28af928a0cf8cc5c928bcd45a8b13e00224581a974fb157c5528a82c145a225c00448b2f18a555028e87445f5157c008b45e30223f50e32f99ba0cf938662e4a04a, 0x1fdb2eb6db75bee171b92cee78162a7e270607019680e00458580f49ad09c058527c000d17a5d3e8442c1b02336225c009722035789f800e87f69ba452ea8f28bfd3e004b8345f16, 0x224580285282f19a22a2514a297628a1f2833e09598b925179a8b51612800073f2bd2e00068bc89164b8390a505028d3ef9141f98a0e0025546254f8005e448b4007a3a8a5a6d574, 0x8b5aae96bb65d6da51b75bee0a047bfd0906638b094008b5a428140016074144a8500116068bc1c4a800ead36aba5b2eb6d28dbadf70500f51e707f83801698a5c434b3500001a2f, 0x250001acd7fb65147735b4e0ad75113404a9268022d178c2f6005866ad26f3846acc34be539dd08d95f0022d002c3351abd8331c5838b0b62c4713238dcc775f00232645a0001b00, 0x802f4284a4a97cb049b55d26ed6b65d6736d28ceadccc9ddbee04d423fd168fb8b81e44b1224448008331c584d000397a0d8045a2f1825234b0cd5a4de70be0f85c9a8427b1d2843, 0x4c9241c008b45e300d25542a35ba9572335daf57ca2ff4695ddacc409280024074581a504ab34027aa2514a2ff25138bccc41ab8081f4a0e486f2620f094006a2e0584a0003a2c0d, 0xaf946ad57ac564484a29acc095a25002a15bae546a42f8b45e31005e96168cd250012a992489001168bc601c24252150f50a8d6e1352ae54e335daa57aab5fab55eb159ad2cc0e95, 0x63a88401f092c56200a0a9d8c002545a2f1806c66351c8f144d6be6697d98793188578c40045a2f188c888c8bd5f000a07a669ac000e8b45e300da8546b62fa9572a719aed52bd55, 0x4f22d78766f2b00a9e00400844326a780c9e004010981381347b73b8dc8e000800e91a4d7fa119e0006c018916254de733a9dcf0748d2c4f92abd66cfd02ec4544d8c7733b65084f, 0x91c924b2606c9cd64a003101d4207000940e8b0353c85281ad9b44a2946087e78be5060e003122c4a9bce6740e06c016344a29459f6a9edb27d6da05b98d6fb81c208ff47dc540b3, 0x912412d23924964c0d93ca6572c4695ddacc3f20df2b100145fe0e912412d23924964c0d8227a4f2995cb11a5776b30fc837ca78000e912401a5035b34fcf17ca0d3c00074892096, 0xb441e894058a53871000359a0e9125920482b97978dd6a354e25d7a24cd2687397400af7983d26a62086a2a93001441d2248035625035b352e7e7cabd06cc2f3514c0f58800a20e, 0x4b48e492593034a2ff4f2c4bb2784ca6572c46a31db113e1b1f2e54997400517fa79620e91259200d281ad9a5d6620df27146a312711729b0ba003a9a5ba930003a44ae06bc91e8e, 0x6d11d147a452a994d358c1fed9451d0906f89bc104a20604954300003a44962eba28947a452a994d35a401a8d2ba31db15471f106d766288de0c5e2686030002ba9e6b0003a4490, 0x3a44904b48e492593034943042a1e530995974def93f335da58180001c4a182150ec184c89200d37a5d9aed2c1bc000e91259200d1227c4a58769bc00e896174005d074892c90, 0x801619a96609c44846140f5ae9e4c2fc3c69582b0d0a6001d4e87673a78000d074892030801619a8d4b07c941a37af48c944c120e2003a9a5c66f000c01d224b26c50bd3a9a5564a, 0x66a352c753a1217adf1421190ff230312806000341d22480c2005866a352ca6019d4e8bd6f8a1909b38ab5840601800600e91035b28601c1586984502dd8b01480c000d074892030, 0x93a109c786ca84901251014000d074892030801619a8d4b2b9f26ba680c0cd94241a140b289b1d8df6c2ecfe69378f960ba4d8140600915112d47a6522940b000341d22480c20058, 0x7c30321a7a8907a06005f40c06001687a174a81801314d014000d184001d224825a472492c991a586680e4e6440bb1151302b7ce84731365424f09288060076489209691c924b26, 0xbc5e6f57bbe01816bd6f8f49c788a5f5eaa10cacc0c00074892c9006924c8cd058001d2201a412d23924964d27944aa5974bb5def179bd5eef92e980141a308011cc4cb50b380cb3, 0x45818000d184001d224825a472492c980606573e5d0f22e9451e177f8907ac814334921942419be6c01802532b0c8001d2201dd01a30802412d23924964d27944aa592ebb4c2ee05, 0x184001d22484280c8d2c33506ec45145e0d331364aca206021349c118180030074892c753a37cc400068c20c038003a44904b48e4925933a0ba5136065bed85d9259a8376330824f, 0x18060d184001d224b241fed945144ea9e82bc1d0bd3d96172cd12830000601834610007489209691c924b2642064ba8d2c33506ec451460af069a18acc15108c109c03000060d, 0x46a3c852c97452603f028959a5f2e2d81800068c2000e91259200c46a3e28066697c925c5e9087eb6030001a30800311ae828a3e28060183a44964820d98485e108481d0d2bc9406, 0x181816bd0608d9a8312b20503f7b00c00300302d7a0e912412d23924964d27944a81b002f962592e980147a468a0fcb8b611800600605af41d224825a472492c9a4f289500c1b00, 0x60000c0b468e990287b20506f905802d3748a23c7a0b143222e22bac628919a3386934aa5d38d683762201861898441600582a4d00c003d9e6810580006251eba40c00068386100, 0xc0c0b2f979aa6068ad418c81d08858e803000503f19ba8180003030882b642887e0b058000c94058fd90b68b850746117888b918a23a23346a4d2a974e35a0d98886a138b6fe, 0x2f979a2d5300380014058743eb30d3d81a07838241a005f2f54e693bb8c1a0003050165f2c332d574b5dd4a02d5f2f56c4c2e384180001a0c16ca74a54b40b0000d028374ab82e0b, 0x68912b372c4e2e850baa205a8926c4d08115e2a4e60c0000cbe5e072e058338903c00060a02c189506a88bc0e07ae01800018505843b0d8e2562b2204408d50bb01e124e83c0003, 0x46a3e17147e1b834bd5981016000181819224b02c480d5117cbc0e243557098300d994ec46a3c830b7e1b0f8e25e99c0c00058743eb30d3d8debd0481e0e0d00018280b0603d98a2, 0x6407938b213044003f2e3216c46068001722030743eec4d2cc263d0d336285806002449603090161d0fbb166130d33492bd0481e0e0b0000e449612019445f2f03890cd5c2606cec, 0x40055e80c0002e4496033341894230dd90921a030005e24355a0983011854b50600244960302c18a22f9219a98210ddd80b0002c0c0c5197cb00d8a0451e0c0028e44f68a0f4b491, 0x5e8240f0706000261087830000391018180b66a8c3e9a598f434108682c00030602e44062f9601b141e96934ca0b87904b205800060b91018185f2c2501a468a268b41765209f4b2, 0x60000606912581624060359a075e9b8eb12081c9560b0000c0eb30b811f807000680e107e81c000b9125a472492c98b0495e941f727960641a00912581624030743eb30d0319a49, 0x9c4e675178c0199a58285d276bdbac6e7a4d8ecf89d1fa04818c4b90b456a2c06800161403090180d66960936a5edaca00c0001cdcbd0680017178c466351c0a58ebf1eb257ab75d, 0xb8001a890585019379c4e675178c01ad53bb6512373db6d1a3b3eb75263f40b7d2a40c6b852e9c6b08a8d408f0bacc341087844005f25b324291415c5e8b00a8440003058501937, 0x54c4ce606000f4b491068007e5c5b030000b0a03418bd4c81c0e0001834180b0a018236389590e4585428c200c000341614064de708908a35fe17088002e850b8000684c0c0d8e2c, 0x801e818000181a00ed28542a22fa948e49259349c0e25653e4a47e8482c00c8608a0f8f9038000c0b0a01c7444308bed57466db2ea5f285b5296eb7dc0e0bc064511e0d7f879106d, 0xc0d0076c892d23924964c1164268501403be50a833e3f1729e6caf02c8e51454bc5920ad40e000649c2800803b44a0d93be4507e61044004676896000c42be4507e6283400ed, 0x230ade8c8519a0d4345594c1600033b6000b03c5c882f114610a0da1d1232bca2855f2283f3140e000181a0085769f1f8b9339d952e447055fe886a0442a000193a07063d1f15c11, 0x1410aa35e120c6946604c2c000181c6323923200b251a49a2528954b25b2f0a8000f17174623d1a8e034000374b280e31033e5dcae172252c6e6d1410aff0b238b31572251988c, 0xae58eca160000d940718818160d4b4dc8822174e6c7129d590693c9f4fd8c1551841669d0f82c004b283682a00038181a1523058c87a6d03400060b368927551af1304f3c84d9816, 0x5806dfe87043f1863b04000060718819940ba8d6ea5683e85a472492c9a4ef9772b8326e9636a5b2f02cc88d339a279789804a1c3c1a84a7164a313154160093c25f27e0d000622e, 0x182c0e3103546b752b41f42c08890d1909b61118209f24955b4080001c6351a956ed07d0b48e49259349c325d05819126e96b6a5e0512918105f2428d78980482000034a33104f7, 0x32582c1b642686912449b96eda51a1408ff7e2e51ce47b9941600040581607031193e1a6d21578483a27928e50987dfeaa0e06c0003189d4dc988907c20b30d0000c5024b682c00, 0x4202001087c1e010000381a6d50b00044801000041500008000606038c4100b220bac3638958ac83406cde733a9e4fa7ec60da91b477392fc0e0018841669d0f86c00030402c0e31, 0x1c0c244aa666e5f9c14200084485d98ff05398e44c690200003038182a77652f0ce8221bdd924005000060603a5449379c1420099b0d8e2562b21c9cc153bb28ce081c2318ed9, 0x10c72216490052f40a8026f389cce80e17043994ec60f85414940e0b5fe0a0025144211ccf6813e0e0000c5f281312900169c9a415001b968ed06800be0a058000e5e072e0580a, 0x34de701706b31fe154a2f03eb35394ccc10570301a00038297a50058200c88448b5a8ed4a0443e0d0002c11178c01c0c0d9b82a70770baf0382d0500198ff0aa51781f3a9dd4e1c, 0x30201361b1c4ac564b29f4140c082cc3e0b2f9781eb80d90c10004a288420b00546d1520500011178c01c160a5e8363211662885a6d04af012001098d28bc048440007052f41608, 0x352f082296482c000303804109612239d2fc8a20808b059860160001804109603455ca8e364381400008212d23924964c07030525089374a97b2c429e9fe8c2bbe19880048000607, 0x6482400030380410961225c14933abe4f8677e2e7040a003fc02084b01c140b6617890b85e10414000480410960b01d126e5ea15fe0a05b30bc485c2f0820d002300ebd0302dc8f4, 0x42589063510340007008212c247402890753a279ce73781a944130fc4d5412058000607032f1b28c8aa38810e648d81400008212c1603818120d76c010a0a441b623135e3648235, 0x8212c240321702848040d8e1019a6c16000181c02084b0900c0a42e0509005ec0d8e1a1b028000304804109691c924b26038900c0b0a4a0272a06af1b20a9742e603c028280001, 0x50000607008212c2403026240a05bfc1a1076831dce84195d98090000c1a0a05bfc1312038041096122cd361f19839989415105d60d0000410960b01d704e23aec1a00018262407, 0x380410961202820b30f82d28a24dc8e4925930264e192e8c88a2902bc25f2d06000020803a58480a0826cbe5e072e0660b00004109691c924b2604c9c0e24033b6009784810f8ae, 0x4b092472492c9813270500a246e5ea24a6b3024252eaf4d864ba0613be1183e87810000305004109691c924b2604c9c0e24082cd36af0f82d4a0c64b0d3833138099709819500400, 0x8080690008000335018000316010000607008212d23124924b2604c9c325d0500a252d449ba5ebd0294d661f0232580453a26002000181c0208]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 746529 1305968 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 274 44 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1305968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 513968) = true := by decide
private def ptags_2 : List Nat := [0x5e47100056471000524710005e2710, 0x5e2810005e67100056671000526710, 0x526810005e48100056481000524810, 0x524910005e2910005e681000566810, 0x5e6910005a6910005e491000564910, 0x5e931000569310005e921000569210, 0x524618005e2618005a2618005ab310, 0x5a661800566618005e461800564618, 0x5e2818005a2818005e8618005e6618, 0x566818005e48180056481800524818, 0x5e2918005a2918005e6818005a6818, 0x526918005e49180056491800524918, 0x569318005e921800569218005e6918, 0x5e2520005a2520005ab318005e9318, 0x566520005e45200056452000524520, 0x5a2720005aa52000568520005e6520, 0x5e47200056472000524720005e2720, 0x5e872000568720005e672000526720, 0x5e492000564920005e2920005a2920, 0x569320005e922000569220005e6920, 0x5e2628005a2628005ab320005e9320, 0x566628005e46280056462800524628, 0x5aa628005e862800568628005e6628, 0x56482800524828005e2828005a2828, 0x5e68280056682800526828005e4828, 0x5e932800569328005e922800569228, 0x524730005e2730005a2730005ab328, 0x56673000526730005e473000564730, 0x569230005e873000568730005e6730, 0x5ab330005e933000569330005e9230, 0x5e933800569338005e923800569238, 0x569340005e924000569240005ab338, 0x5ab348005e9348005e9248005e9340, 0xa106201099062010910620108906201, 0x9146201089462010b9062010a906201, 0x94462010b9462010a14620109946201, 0xb4862010ac462010a44620109c46201, 0x9988201091882010bd462010b506201, 0xb5082010b9882010a9882010a188201, 0xac4a2010a44a2010944a2010bd48201, 0xbd8a2010bd4a2010b50a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010bd4c2010b50c2010b48c201, 0xb5083010b48830109c8830109ca2201, 0x99ca301091ca3010bd883010bd48301, 0x9c8a3010b9ca3010b1ca3010a1ca301, 0xbd8a3010bd4a3010b50a3010b48a301, 0xac4e3010a44e30109c4e3010944e301, 0xbd4e3010b50e3010b48e30109c8e301, 0xa20c40109a0c4010920c40109ca2301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010b50c4010b48c401, 0x924e50108a4e5010b5104010b490401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd8e5010bd4e50109c8e5010ba4e501, 0xbd5250109c925010a45250109452501, 0x9a506010925060109ca25010bd92501, 0xba506010b2506010aa506010a250601, 0xbd506010b49060109c906010a450601, 0xa45260109c52601094526010bd90601, 0xbd926010bd526010b49260109c92601, 0xa25070109a507010925070109ca2601, 0xa45070109c50701094507010ba50701, 0xbd507010b5107010b49070109c90701, 0xb51270109c927010ac5270109452701, 0xac528010a45280109ca27010bd52701, 0xc0000000409ca290109ca2801, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x5540000044400000334000001d4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x664000005e4000005dc000005d4, 0x6bc0000069c0000068400000674, 0x89c0000089400000774000006c4, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xce400000cdc00000cd400000bb4, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdb400000da400000d9400000d84, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xe7400000e6c00000e6400000e5c, 0xef400000e9400000e8400000e7c, 0xf1c00000f0c00000f0400000efc, 0xf7c00000f6400000f4c00000f34, 0xfa400000f9c00000f8c00000f84, 0xfd400000fc400000fb4]
private def c_2_0 : List Nat := [0xbca4d7e1f3e2d0900093105f8496713ca2486809d70af1a8ad7e480049882c723419f67a122fef27a00206f07c7e092f2bf7e000663562de4002a40c197c7a123f2f00085c990b26, 0x7d8024c4a188da144c17abd7237578024c4825566d0ce49beef0c5188a9c848000bc4e1d71de000587dbec001f5c0bc4e1d71bec0024b4b3801266c90687447e1e8ec782c3d09145, 0x12802168542802c15907d80017256c28296000111f30026410f30a7c20e4e00b012a4f040049895598da2d271c8ec795ec517875c6d4853b84c838fc80832180488f30842411e46a, 0x220024c4aacda2d35aadd72bb5eafd86d56c17875c6dd6a589dc26b6a5edd27b7896e0250013c887f12be6008826410867904c2ab2dd64ad6c04d56a1470170623d46c71899ce0b4, 0xad56e190d461121c852e175da8c004989559ad56c8368b4c321a25461121c85579a5702500499b8b9201a846ca428024d2894caa572c45da25b699dcbe7b309f4ca7f33a015a8342, 0xb2980f300240024c487412ab35ab43ee190dadd72d241aed7abf6112a25182f19b75a90ab15921c83189355b6687c4629158b13c876744400fce57c1d80ac75a18c4a0093566d169, 0x2258a1d0f2644631148bc5490009312ab35aad906d169ae576bd5fb0920caad431309f0a71a0c62603f35a0099029e5824f001f8cad63f000c03a80268e47e001945e33b1591c6b5, 0x8e2d63b1e278be14ee418c49b1f902464205912d20e580631c9000935e49559492418a021887c6cbd61429de40351319a4f004989559b4568ad1986436b75cb4906bb5eafd84904f, 0x6312000ab4da3c4a25004984a652b1209ed920d0e892a7e4a4f479bca4d6a1f3e2f84a00930928b48a351cf2009312ab368675e526b5bc13c9e0093158cae825564911b45de52493, 0x49a547a0049871280ba7ccc687113c00170aab42e009326c4aa3240e268250049946a01c120012655a6c4a38244a13c3b2b25c4a00930e0884a74121c458320f58e48000ecac61, 0x3c9fa88ef0049a1aed0049a18dd005e524c9004a5169f3d1f918d9962bed12db4ced4f2f9eae67d329fd0282bd2aa9684be0027a66bd0049a60b90049894af0049a568c00498827e, 0x2694532742abb1ac6c609bcf6e46d834c68d030009e8e44194aa516db955c5f18b41006273354e0064c018009b1293c2ebe47b25baed872915853520024d5f7e0024d5d7d801d0d9, 0x873bd5f5ab456eb9693f3eebcfc5258432ad035885e850694cbaca1b8024c37068009e175f325baed8743e235ab456eb8ceb49f9f6e8af3f229618ad89044c178462f188c8186aae, 0x21a118e9a791e0d80092dd05e6c0049ade630049ad8620049a3c5f0028ca9285014401268e93c00258d4a274540da3c6e004d8949e37a1d64fcaf6c894009b1293d1e175f325baed, 0xdd921749895202f0f38d2e27130ea00d4219bc00250d8de371c2797e3f20909ad921749abed122b5c8cc524b6db8c771b99b120ad1787a14e3baa5d064d1389aed0780422ee0c, 0x6a214123a418c5caf83b9d40acc5a0f0780042a3da90a818b23579490540aa35a9950a000b05215030781d6e2c490cc6ac5428016a6732b7d083104ae1c61e42001f0b54199dbe84, 0xdafd58007b208241547a8c5eb3562918a3129148003510b9018524c148003a28149a2b014948009d4d130acc656000581b78290011a42009ec3c04a4442314c3c4a075640f000f6, 0x788bd6665300d86c001a884e675723d4541b80469267b1b35574691b000989d1d10d66430023c6221720a86ae552202349049054120c51a4ca4a61b00958b561c00ce7d6a830006b, 0x8f28d271f141ae004363025f03606000041551a3c6c4574364547c7b8d801264daac950a17a0966e5301c8ece415400f8418311400020a8846cc872842060522a606c00109ccead9, 0x41030a2a462830008f061d4eec57a86ca2006ebb48a00478dc4a1b8dde5931c0b93ca25f8f9adb26c4e9bc782f063148600932091e311a885c82a061d5ea1b8d46e388b4824a3a15, 0x54031b2527a878dc56598300071109616852000dd1e4387115921751de44a0c178794aee1e2bd3a0c0010e1c451ba40180c000311e3712de592c50b8c442a3532110a02060011e25, 0x3a2acd200931ccd743954a4a88f112b0b0001b8951e0c4586c86a70b961b22c52209070a060004a8f1b831161b502a0a4f50f1b8acb32c000ea777a90c008f1b894870e22b242ea3, 0x261598c3600499f00259855468f4daac944c2b1da0ecc121358a361b0002a69718418c9b55930ece875205f002391060ad9258ed664100044962e4492c01263e1ce0c9b209040075, 0x25801f0e539169ae4b00016125e124a1163c000a8c88d5a0140a007c0091ed91b09c5ef61b0024c1551a3c6c4b250b1369dbc8f06c008541c62246292c00f8012cc2aa328a6d5636, 0x34904eeea718418c817c008e6361e01514b31d81400f8258b84e0584978492845814012645258702e942820a724d3cdcc753b899d4c6320e9c42e004985e8a4b0e0942e6f12cb6ab, 0x9aa2d3f39954d8372b9ba2a59389712a60f9988152e9e1d8140005999840a000a9a5c6c608104eef50289df2736b16d1e225601400272614514540dca1162700048982f4509c0015, 0x40c244200060942af538884b2b40a80018250f1b8aeb30a8006e25060154e17544ec8b3c8709140107c949ea1e3715d66100009418051629104838504001263a9ddea582d9525129, 0x882a370822c42f9128300aa70b89d3a93bcaa012e56420906023315d6af52387e00260100126c50f87c00d46f808d0b5010024c3813800203712a414a1e110004a0c02979d27f, 0x8cc5a2f1801000048a1b8304f293d1f84a055385c90a84f38888591eabd8ef9320140037128300aa70baa0208b4985442f9010243c576287d6631721b451000100150f57187c5e09, 0x568140002ac814020f7c80401430080401490401400251b830045494a2cf41b35a31152c96cb95eb97ccc57a3b2b9858c02000306e259d809142794a2cf4459e44225148a8147657, 0x49880100001410540846d931c5b93cd65f8f82000082a06d6e6ba253e8a09a652818bc0d0ac46e7080001a532eb28180093538120002ca5169f3d06cd6b7331a1c408000082c18, 0x1d064361b0028552530d80010cb8dc709e5f8fc8242cf06841b0159152a9a09a805ea553aa062aac671d592158ab860000202a48fe0b83a415aa91684e14180049aa217004989215, 0x103ac242356c241c20002f1c21a15baed023b4880000d29b3c3e0001022371c2797e3e7e65860a66a5e06c080b7f079d4fd1001d221b000081c29488780005492415a97192c57693, 0x200a1b649161f11103a1962c3f516881b0001592243cc4e88200006c407ea253e8a0957d32940c5e384561b0000836086587d781a1002d5aa903839ee1409b844000012f034e3, 0x2a49929056a5c64b149938329c108029020a5116970fa34468913100024d471000004080286db2b7648b2b568add719d697db2c196aaf370c4fc081aadb6166db89863b15c2c01b, 0x198c976170000810050d89d961f2f528411b49062384f2fc7cd4b66c0782b4d04d402f52a9d504290568c81c9384864c2a104800040baa88400021082d8d0940879a4fe7f9083c00, 0x808036d85c00020401413294f9e9192c96cb973315e998cabe5032c2e0b0c38dc01104800040b0938c3000048153f293d232592d972e662bd32a80cc8b56a5c323954a203494, 0x2b27c3c0610adc08f609045e6060001592241008400027432c24af7b01808b703000040b303b03c000105c360b7432c24af034056e7e0b80004170dbd8241b00009b2e002045ec1b, 0xb800041b03024100502351661208bcce81d4c85cce3e713683c210b800040779ac48c7e4c3e8f070063d204c05e0ac3c00470b5cad60b85c00e86ca04f8fd0b8000409040142e65, 0x850509a8718adc087e808280002040181e0b053a024d40200e00060000810177432c24af7b428080f26add0e31078002c040a2de140f1624866356283c00050bb656ec9120b2974a, 0xb0d8eca1d5930820100006846cf7f0403a00ad34e3f5b2fc6c9f1c0d8000abe3f47eb65f8d93e3817000081e0512086129f5003854674685800054924c64346283c00027432c24af, 0x680004080302816165b8340c0001020140b023d8240607814201b5e0357c200603400b25e0541af4501707e9a06800342b7a06c00020402816047b0181f5ab405c3769ae3eebcfc, 0x104241e610ca842000010241005030344ecb1082cbc2084a481e0e3220522345880c201208bcce899729405a304c2cdaa702b35c0c007b350c2100000808036200c00054f998d0e2, 0x30240a150b27d3c5532a6554390d2192a3219aec12000a8400c0902884400c5e289421a2aaa82c0008018120545b2524900e0c954bb29a8942650a8000406568201a276587cbc0e, 0x301402a7038000205028000206030000408032b420077432c28afad4282e4c5ba185e06000082006568201c090c83c2a21102dc18075e3dc341409bd00e0002a7d409e328540010, 0x48200e0d0502c18b7023d8249f703ccb40e000300c050082192459e43848be65830000600cec1800030140207528248b0e4fa78aa09000180a0103a9524900e02400070310c1000, 0x30000c070400818097a9d9d0f305845c60600010020f06000084502000080687010000804811960a1382800050400812060081d3e0d0503016b7023d81c1154280b404000140202, 0x100002020484802000082418110180002037b004000a0102416030003418010480c0200020040ac9008001c0d1a034000e023141c000301c1a1c07000080102a481a00050240c18, 0x60104009e601000180e74]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 666115 513968 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 242 52 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 513968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 510752) = true := by decide
private def ptags_3 : List Nat := [0xc02d28b1c01b18b1c01718b1001b18b, 0x5a47101002d38b1c02d28b1c01728b, 0x5e8710005e671000526710005e4710, 0x5e4810005a4810005e2810005aa710, 0x5e881000568810005e681000566810, 0x526910005e4910005a4910005aa810, 0x569310005aa910005e8910005e6910, 0x5e4618005a4618005e2618005e9310, 0x568618005e66180056661800526618, 0x566818005e4818005e2818005e8618, 0x5a4918005e2918005aa818005e6818, 0x568918005e691800566918005e4918, 0x5e931800569318005aa918005e8918, 0x526520005e4520005a4520005e2520, 0x5e852000568520005e652000566520, 0x566720005e4720005e2720005aa520, 0x5e2920005aa72000568720005e6720, 0x5e9320005693200056892000566920, 0x566628005e4628005a4628005e2628, 0x5e2828005aa628005e8628005e6628, 0x5e682800566828005e4828005a4828, 0x569328005aa828005e882800568828, 0x5e4730005a4730005e2730005e9328, 0x569330005aa730005e8730005e6730, 0x569340005e933800569338005e9330, 0x8906201005e934800569348005e9340, 0x89462010b9062010a10620109906201, 0x9c462010b9462010a14620109946201, 0xbd462010b4462010ac462010a446201, 0xb9882010a1882010998820108988201, 0xa44a20109c4a2010bd882010bd48201, 0xbd8a2010bd4a2010b44a2010ac4a201, 0xbd4c2010b44c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd8c201, 0xbd883010bd483010b5222010b4e2201, 0xbd8a3010bd4a3010b9ca301091ca301, 0xbd4e3010ac8e3010a48e30109c8e301, 0xaca23010a4a230109ca23010bd8e301, 0x9a0c4010920c4010b5223010b4e2301, 0xbd4c4010ac8c40109c8c4010ba0c401, 0xac904010a49040109c904010bd8c401, 0xbd904010bd504010b5104010b4d0401, 0xba4e5010a24e50109a4e5010924e501, 0xb4525010ac8e5010a48e50109c8e501, 0xbd925010bd525010b5125010b4d2501, 0xb4e25010aca25010a4a250109ca2501, 0xa25060109a50601092506010b522501, 0xac906010a49060109c906010ba50601, 0x9c926010b4526010b5106010b4d0601, 0x9ca26010bd926010bd526010a492601, 0xb5226010b4e26010aca26010a4a2601, 0xa49070109c907010ba5070109250701, 0xbd507010b5107010b4d07010ac90701, 0xac927010a49270109c927010bd90701, 0x9ca27010bd927010b5127010b4d2701, 0xb5227010b4e27010aca27010a4a2701, 0xb4d28010ac928010a49280109c92801, 0x9ca28010bd928010bd528010b512801, 0xa4a290109ca29010aca28010a4a2801, 0x40b5229010b4e29010aca2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1dc000001c4000001ac000001a4, 0x5540000033400000204000001f4, 0x59c000005940000057400000564, 0x5ec000005d4000005bc000005a4, 0x7740000067c00000674000005fc, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xbb400000aec00000adc00000ac4, 0xde400000dd400000bcc00000bc4, 0xefc00000ef400000eec00000dec, 0xf3400000f1c00000f0c00000f04, 0xf8400000f7400000f6400000f4c, 0xf8c]
private def c_3_0 : List Nat := [0x8e0017a9d2246c00f078bc9101e2d23a340078466352496cb10d1b92bce39268ec9e3d1f904864523444e90e2b132f510001a9413b3a000789287440011c6f04a1c008643a203886, 0x42929007e1aadc00ee7799d6ebd6392960b4282c000ef7719c96ac5a16894c35b801d6ec769996c005aad96e585a801e0688f802391d8f002170c8c4a0933a8e801fb0b8c4ae351b, 0x65001d0e975190c800783c5e488220f958c9004321a6c7845a2f0e87a196b2f61cc18600782da20c36430c00c864b28c0c8004ad601644a283ab7259bd001e2520d860044a283a78, 0x3c07428890a8d9424a5d3202c178844625138a45412086d85400b54da89464a23a91404c3e85582c23005400572630498002a1487437510e800b85c965d0005b324f010323344c87, 0x51958f81d0e060fa74558c814e36915c1400861b16a523209a2d17780f92a373dba0246551b88787c0e060fa74550c814e36995c74008e964f90d363c22d178743dd0b543148a83a, 0x4821b63a003c02e2b221ac1400861b1e0865ab29d0520ab35747b5b928100a3c2843a121b1f144e12b06546e2638180c00861b16a5232098f6e87845a2e3e1b9112adb1d289c248, 0x50f1684a240018ecb6618478005ab22307e419287400861b10c06053c16ae829054f63a3c0dd36b7250598e1500430d88605435e1168bc3a1eb50ea282cc72526d91118944e2915, 0x30282ac9242b0f1110484225138a45536b72a0580c00783c5e4882a028ac4a6396896ac2a001684b5e948c93a5c2e4b256003c1e2f2444ae5eb09815000f078bc9e63a5ab219416, 0x50dcb51135c4a27148a959128a0e81800160436cac00861b02a26618190cb58d1bd0ec81d0419a0a0b2d0784a240018606861b16a649494a551a0a802190d363c22d178743d0cb5, 0x1bb20741525b3414165a0f0943700430d8f06181a37168ba196b1a2d12d9cba050dc00f078bc9e6c85a97096ac470ac2a0061c321a6c7845a2f0e87a196a060a898905225ae936c8, 0xcb582a0006069ae1a0043190b5363c186068d94494b85c960fa4b1d0dc78e75986ca40065b30c251004306e3c0330d0c6c05059ce48002196a0f289f87800861b1e0c30346d0cb5, 0x61c6e2d170a9699c1a5ac68968605310327b740dc7844540d93c394fa9c9e53260ac00f08dbc5e4880f168d6ce22068010c363c186068dad5903a0a92c9052159bd1c1a41185020b, 0x8844010c3621986067846e2d170a9699c0a1b8f1aab58d12c34c40c99cf6593e0acfa0d0db51ca13050021886030dc786c7830e37168b854b4d504338140d0db60360086018d8f0, 0xe818010c363c186068d85634e85a8dc79168b9699c44540d8961a05134c27b0e9f0227d1ea7d4e4f2ab08140003430d8f061c6e2d170a9699c1a8d0289a7b0c8dc78d50686da8e4, 0x2b86800fd431b0d0130ab9c2e2d379ac6a1a003f42c2c3985400964ba6066130001834fe7f9a2011b80926040a401fcf4791e84400441f2b01400860180c003630c0c150d029128a, 0x2283a1c08844000608bcceac80dbc5e4110004dfa734187c360008cbc36f0980ae34803fa15084f088000c499d0ac0006340686a493c06c00138e2196c1a0abb9de67332d166e6, 0x1632096510884c401f35a65341d19a08e44e068e92aae2f034005c1025474002d8355c942f0340006798dc0006248b000061a8ac011e8f8450cbd8dad82cee7799c36008f2242211, 0x986e3d1f43320a2200fa1d329a48148660a47a2d183d2b001b8dd6f188a4009bce09c000340498000340090000dc7a3ef18d3c86e3c0047a3e2b4e8b06e0d78bc81a008f47c569d, 0x18b65b00164d8687f3fe010109c0a690399c10bd1b97c16645900168925b470b4bc002d125585b004ae5c592c801fb0b8646233289a4c6665900018b058004d605362c000781a, 0xc0000c5e07800371e8f8450c0d1e04dfcff0d122724c27158b1022c96cb40a47081740f5435410254d1c43a1c3c9c8fe3d21b61a8321886162e42983400b2729546200128c58a25, 0x4092c9a6d119ac22a95685cbace0680036181614590118f2183408098e83e1100018341a003c1e2f279970921e47068000d0dc7a3e3c2b04dfcff3812099022d9681e8e100bc46c4, 0x5d4081e0f00035fa863404c22640c080de8e439499a5a1f05c2a515a07d328c4d0cd1e8b1e868000628060000608844002708044d635088004e1037844011e4347c360d0c0ac58c8, 0x388cc428f459dc9e4760294ae1b00035fa86079a0261132061fcff24131910281c120a0a3c2e82eac048a468cf3898c28d00d0001a1205b3c160006bf4d0fe7f92098860984434c8, 0x1b02ce01a0d995a0bf061c4662147a2cec4f23b014c57050001afd431a026110799030fe7f92098c88140e0905051e174175602416700d055689b8341e1109850d98ecf5f18da014, 0x293343415168d18e9a0f86c001337a1d1ccd1f0542ec75a07d329a460cd1e8b1e868000d07bf50c6809844c8187f3fc904c642e937020ac0e09058302a0e788405e12ac63ad21409, 0x16ad8887809065c21200035fa863404c22640c06d0e290e2b05a2f7086c000d09829fa8634044c8180da1c689a0f8a41e093c2147c3f0437d44410e0001a0a07bf50c6809844c818, 0x78828000878024000d7e84cd08608990300f0506d321f041499a1a0a8b58e0800034260a0da643e0f7ea18d011320610e1256024f0851f021bee031820000d7e86ce00f431a02611, 0xd0003009050f832000a84d1c1800048100d13054001206860260008829ec1200028108805000220f0904400067a848000a078442200033d02200050dc1e000502012f2050001009, 0x383c1b0b038000b072241c000f06836170b80036130687410ca0f000260807c683a000e06830100582c001b0686820100006c261543870000e4306c001a068481c0e00054266f, 0xf06c1c1c0c8542c0f10024da6968050a81f572300e043b81000060201000060381c001109029f00a0004414127b844001d0b84c2c20632cc9e17000382e135a080000e0b8758e16, 0x91503eaf4610c44000984038190aa3df8c0578a8868c09000ee6a1084400150e86516a01101800100d034140b0e0581e207cbe9f6d00a1a4da047e2b80e383b81000100d0341608, 0x28e17c8b501dcd40100800340d0707810130c8542e6677850ca0247a2c8a3b4e0440400080681a0a0b84c101e0d83c1c160e0642af97d3eda01432aedc804030448cab6d0ed1e22, 0x469297c14349b40e383b810001a0b080380d0804c2a1768194028d252f9241419818228f230ed560200070340d0503816170f02420150e8641e0868050caf911199deab011a4da04, 0x3491c708b501b860245e01c00050c068180600010201c6801400020699408000084038cf01000300b0b870321531805240234811563049a2c800100068380d0802c2c0f10340ca01, 0x3b9a80608018002a1310058484f47820000b050183a010985c08080f06c1e0e0b0703215039a922f97d3ecda695011472ee6ca3c06e5091503eaf4610c0600058543a190305c086d, 0x1058025f008000e010736402000200c2e2e0380004100e34404000200c04280100026190a82c2e040300d1e8b039d822461daf0dc210200026150c85c028b4791472aa038000c07, 0x404190ea8002000100c0a420100006063500c0004018cc0600]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 510752 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 185 53 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 510752 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1436448) = true := by decide
private def ptags_4 : List Nat := [0x1d0630003904b0003304b0002b04b, 0x5a4b50005e2b500003c0630002d063, 0x5e8b5000568b5000526b50005e4b50, 0x5ab45000569350005ed250005ecb50, 0x5ab45800569358005ed258005ed450, 0x5e4d60005a4d60005e2d60005ed458, 0x5aad60005e8d60005a8d6000526d60, 0x526e60005e4e60005a4e60005e2e60, 0x5aae60005e8e60005a8e6000568e60, 0x5e2f68005ab46000569360005ed260, 0x5a8f6800526f68005e4f68005a4f68, 0x569368005ed268005aaf68005e8f68, 0x5e5070005a5070005e3070005ed468, 0x569370005ed270005ab07000527070, 0x5e5078005a5078005e3078005ed470, 0x5ab078005e9078005a907800527078, 0x5ed478005ab47800569378005ed278, 0x5ed480005ab48000569380005ed280, 0x6290200052902000429020003a902, 0x53102000431020003b1020006a902, 0x5b902000539020006b10200063102, 0x421820006d9020006c90200063902, 0x6a182000621820005a18200052182, 0x6b182000631820005318200043182, 0x52a0200042a020006498200063982, 0x64a020006aa0200062a020005aa02, 0x6da820006ca820005c28200054282, 0x5c382000543820004c3820006db02, 0x6290a0005290a0004290a00064b82, 0x6310a0005310a0004310a0006a90a, 0x5c10a0005410a0004c10a0006b10a, 0x5218a0004218a0006d90a0006c90a, 0x6318a0004318a0006a18a0006218a, 0x5c18a0005418a0004c18a0006b18a, 0x62a0a00052a0a0004aa0a0006498a, 0x5c28a0005428a00064a0a0006aa0a, 0x64b0a0006da8a0006ca8a00064a8a, 0x63a920005ba9200053a920006db0a, 0x4c3920006db1200063b120006da92, 0x5c21a0005421a0005c39200054392, 0x5c31a0005431a00063b1a0006da1a, 0x542a20005c39a0005439a0004c39a, 0x5c3aa000543aa0004c3aa0005c2a2, 0x5c3b2000543b20004c3b200064baa, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x10840000107c0000106400001054, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x11940000118c0000118400001174, 0x11e4000011cc000011b40000119c, 0x143c0000132400001214000011f4, 0x1494000014840000146c00001454, 0x176400001544000014ac0000149c, 0x18c4000018ac000018940000187c, 0x1984000018ec000018dc000018d4, 0x19bc000019b4000019a40000198c, 0x1a04000019ec000019e4000019d4, 0x1acc00001ab400001a9c00001a14, 0x1cec00001cd400001cbc00001adc, 0x1de400001dcc00001d1400001d04, 0x1e2400001e1400001dfc]
private def c_4_0 : List Nat := [0x613118cc4002f57ec1020158ac37f801faff0384600330f145fa002dc002f0000130b629800001c113784400077201c00fe1e0d11aff001e50a187f001f83c1a19dfa002918030fc, 0x2f85d8800198dc3c513c2b07428302141aac0019d1a0d56001b6e06eb79beab002a956ac212a800fd6632990bd5fb05fec463116009a5105d44001a0e8ce8d03c0000fc7f01d8c00, 0x538d074675f000a4600f8a0cea7002f980a6002954ca71829400da5131000fd512c564b4552d988a2003f5c6e2512ad58c47e31822552d85d88007eb8dc4a25591469001d19c2255, 0x3494c12270d23d209b2f054264623a512000089c4180f459cca86510b7400cc0fb000e5c338a1b400291e40ecc001d53207089544e4b39831940058b00641f3cb200082468a18000, 0x8954b666128b842532a09c8a404d95000070896caa6929990121a47a20bc1509a3928352a0000e11388301e8b39950b4211080120250fb000e112aa4000ca140e90ada08954b6dd, 0x3315086341a00158441a40074c033844e2552d9984a2c4c89ca60c07a1cd4091a001b4a7089c4aa5b33094882c3ca644e530603d0e6a0491000c85f2c58ec561a9958902a1500007, 0x5b29868ac5f3200e112a96ccc251d9048802218840253320243488439782614472506a010001c225538b29322c1394c180f438081202000b83899220018eb15631586a65f3200e11, 0x5399c6435000083e8d3381c3e006e2ac6800068789874040840066460201a0000aa9b64906a604acc010f002001d90404250f944f08d338341a00269d40e020029562b25a31d8ac3, 0x238f9026d5212c5c0f082a4d03811800461b4f86c00ae57ac08c46002f46834003608844003648844003114ab1592d002e12ea0c42341a90554b6640e812a7220003eb1271259009, 0x499dc28540019c9a600d9d0f0235e2ed74304b10c7c6c2804146361888c003e2803cd662158d800b75c0c0006726980362318a0472a8218f8d8a9280d81e105218860230027d4639, 0x1f15126775184c6289490ac240042a589673182e976bc540e4b6315191d2aa409850162e47194702300384683558ac96867268c84a600d88c240826144a8730a24d2a4009000863e, 0x1f91c127e09850fa890c850005707958c419238001c102b8fc00aa20a601a481fa58449f0d210be081a800503a30214122300384683558ac9681207024ea8d128c898514286c4643, 0x4bf904320a001f85c19064001204bf09a3a192a8b82a0a001fc751d0c954821504800b123384681211aa892410688530ad12b306435518512c2d2e208120d000884e1a4b9091664, 0xf3186412038644267152a81a00092083012001b8de700787800b1592d08ce11a03506e70a12460b910838aa170f16c1a007e0c8746710801c8e57305000b123034280d000503019, 0x309542e12003709c0d0036c920500384684606a94240402878420e309542e04000354a46708d18c1259ad40c301d2e43e12000354ac6708d17ec12330864210901c2400232c41a5d, 0x780a0d0929408013f88c320e04954ea250480032d20c801b8db5888c3009339343a19002c5b6c03a87430000228972051804962b35a8480004512e43c211803824b25a04800bd, 0x170840050258f83e00369b08012000140825269488a3c2faa82e0952ad962b25a03400cc010e81200020780a0d0929402b13f8644609339346425301543608299d0f010369b08005, 0x4a956cb1592d0100002810e878228edf860662a94a011419c361208140963e078000a0406930a2451dbf0c0cc55294022833848361f07884b6395427c6c0d000c53e39340e152a0, 0x1285c045f1e038c60600114a29a07018c68d1e018000502034100f51318c6b9228f00467030953408000c962b3032d4600600010b001078000a1473810100f12934a4451e2115417, 0x121598252893076aa600a0361f05084c45b1caa13e431f0ad26774904c0200753ac14ec76828000652ac564b40403c1c0502114a225010f154095b00800050401c08a2632e48a06, 0x106404000081094720c814000101010009c4ea784c02001100ae4773bde4f37bbe002bd69b6de8f9783d5f40200801e2f67db51aed56b00800050a010100703294020f3f839d0e9, 0x681c12c00e81c000403180a4160780014b90782800043f960320f000281a0e1802800046d83800046e034000a03021680a0001810b20500008d30400008bd030000202010009e76, 0x80000494488f428000117ca2220d16424000101002070f064125f289ec441a40044000501028be29330dc5e5112071421000014040a228ec66660782404000881c1200020200c0e, 0x678f5a08a688440002020040e1e0c824be513e2203816000501c08628500014040398614000100ca60a0000404028281c060081c3c190497c52661bb00207c088541813091409614, 0xb01c3c192f8541813019e90c944733c16d016344bc3d018002420259cc160b00191160b090000814028281c060080820c965b359c160387832091b84580150604c247a43250a04b, 0xc040133804000207034740200008100d1900c00010780800020200412072897c3c190800cf6870d0040014050140c0400808121133104301064b2d9ace]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 1581345 1436448 autsM_0 autsA_2 autsB_4 specs_4 [] 8 9 511 63 151 39 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1436448 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_2 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 778160) = true := by decide
private def ptags_5 : List Nat := [0x570630006734b0005b14b0007304b, 0x5a6b5000526b50005e4b50005e2b50, 0x5a6c50005e4c50005e2c50005e6b50, 0x5ab35000569350005eb250005e6c50, 0x5a4f58005e2f58005a2f58005eb350, 0x5eb258005aaf58005a6f58005e4f58, 0x5e3060005a3060005ab35800569358, 0x5eb260005eb060005ab060005a7060, 0x5eae68005aae68005e2e68005a2e68, 0x569268005aaf68005e2f68005a2f68, 0x5ab36800569368005eb268005ab268, 0x5eb070005e3070005a3070005eb368, 0x569370005eb270005ab27000569270, 0x5eb278005ab278005eb370005ab370, 0x5ab28000569280005eb378005ab378, 0x5eb380005ab38000569380005eb280, 0x6b182000631820005b1820003b182, 0x42a020003aa020006e1820005b982, 0x43a020006aa0200062a020005aa02, 0x3b2820006e202000652020005ba02, 0x6b282000632820005b28200043282, 0x6e5020004c3820005ba8200043a82, 0x3a10a0006990a0005990a0004990a, 0x4b90a0006a10a0006210a0005a10a, 0x43a0a0006318a0004b18a0005b90a, 0x4c38a0006e30a0004c30a0006e20a, 0x4aa1200042a120006e1920006e50a, 0x4c3920004c2920006aa1200062a12, 0x6e5220004c3a20006e51a0004c39a, 0x6e5320004c3aa0006e32a0004c32a, 0x102c0000101c0000100400000ff4, 0x1114000011040000105400001044, 0x11540000114c0000113c0000112c, 0x11b40000119c000011840000116c, 0x17640000154400001324000011c4, 0x1894000018840000177c00001774, 0x1ba400001984000018bc000018ac, 0x1bf400001bdc00001bc400001bb4, 0x1ccc00001cc400001c1c00001c0c, 0x1cfc00001cec00001cdc00001cd4, 0x1ed400001ddc00001dcc00001dc4, 0x1f0400001ef400001eec00001edc]
private def c_5_0 : List Nat := [0x55f5b220a00940441509b9f7a9c9e0400944104509f7e839b9d7d80817c827a7b7a0094049b040094415083959c04808182040094509a9541a0997996989795, 0x8f8d8e9092915c005c7950000a46104f0f5810000e11574f000a414600a4574100048b8c0aa14144462f214b0a00a14f4b000a938c8b26224b41008c8b8a7f0a, 0x452a2d712a0056383a772800100303000a45294c72282b0303002a2d714c0045292c7129000a4d4c3233317431000a5c4d64323331743500353273320004508c, 0x380e000e45051356383a770e00a4060968450010463531a7a544000a2a2327000441a1580f2f444b435321452327492300042f2e4b4400460aa15844540f2826, 0x234d324b333673050004414f050e5b5f2f4d3024420500041c0d0e0e00a8700e0004050e795c1c2f6e0500455709a6680e000e7f0505000e571109a668135655, 0x840f851b865e6d871614881189336b0100465f740d346c11000a2a4f0e0fa20f0067a30f0043532925563937770e0010460aa12a0127a5440501004105a1580f, 0x1b797020611a196919000a10460401030e0f082f6365210800035f5b221300012705001046353101a6a5010010460a03040109505c474d353144808132a58205, 0x16026c7507374e49340200292a783b3e6629003d40662a003c3f66290046145175a516a627005639377724004605040d19231c1b0f1900796023004605040d08, 0x54609070001054604130d020f081c230200460104100513190d2e5e6d02523739176f0b20485d33110200050a0401461013192e5e6d2412a3a20d3c3f27291a, 0x81042090008090800092d09002c2b7209000705460159080d0908000309220b6e09000a100328260b000a10036a216d24250900460a1062590c1d0e080002, 0x1b0c796003000204012e010005020a100b030651150d76241425630200010409082f1f6e0d000d085a08000b02180d00093d3b7806000b05020605000907290b, 0x301020b140100020551020009023c020001045e01000208091e040002010703030004466d4a]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 778160 autsM_0 autsA_0 autsB_5 specs_5 [] 8 8 255 63 84 35 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 778160 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,2,4,3,5,6],[0,1,2,4,5,3,6],[0,1,2,5,3,4,6],[0,1,2,5,4,3,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[0,2,1,4,3,5,6],[0,2,1,4,5,3,6],[0,2,1,5,3,4,6],[0,2,1,5,4,3,6],[1,0,2,3,4,5,6],[1,0,2,3,5,4,6],[1,0,2,4,3,5,6],[1,0,2,4,5,3,6],[1,0,2,5,3,4,6],[1,0,2,5,4,3,6],[1,2,0,3,4,5,6],[1,2,0,3,5,4,6],[1,2,0,4,3,5,6],[1,2,0,4,5,3,6],[1,2,0,5,3,4,6],[1,2,0,5,4,3,6],[2,0,1,3,4,5,6],[2,0,1,3,5,4,6],[2,0,1,4,3,5,6],[2,0,1,4,5,3,6],[2,0,1,5,3,4,6],[2,0,1,5,4,3,6],[2,1,0,3,4,5,6],[2,1,0,3,5,4,6],[2,1,0,4,3,5,6],[2,1,0,4,5,3,6],[2,1,0,5,3,4,6],[2,1,0,5,4,3,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,4,5,1,0,2,6],[3,4,5,1,2,0,6],[3,4,5,2,0,1,6],[3,4,5,2,1,0,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6],[3,5,4,1,0,2,6],[3,5,4,1,2,0,6],[3,5,4,2,0,1,6],[3,5,4,2,1,0,6],[4,3,5,0,1,2,6],[4,3,5,0,2,1,6],[4,3,5,1,0,2,6],[4,3,5,1,2,0,6],[4,3,5,2,0,1,6],[4,3,5,2,1,0,6],[4,5,3,0,1,2,6],[4,5,3,0,2,1,6],[4,5,3,1,0,2,6],[4,5,3,1,2,0,6],[4,5,3,2,0,1,6],[4,5,3,2,1,0,6],[5,3,4,0,1,2,6],[5,3,4,0,2,1,6],[5,3,4,1,0,2,6],[5,3,4,1,2,0,6],[5,3,4,2,0,1,6],[5,3,4,2,1,0,6],[5,4,3,0,1,2,6],[5,4,3,0,2,1,6],[5,4,3,1,0,2,6],[5,4,3,1,2,0,6],[5,4,3,2,0,1,6],[5,4,3,2,1,0,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 2072056) = true := by decide
private def ptags_6 : List Nat := [0x5eb168005e9168005ed3500003e34b, 0x5ed268005eb268005e9268005ed168, 0x5e9170005ed368005eb368005e9368, 0x5eb270005e9270005ed170005eb170, 0x5ed370005eb370005e9370005ed270, 0x4c39a00065d020004c3820006a182, 0x132400065d220004c3a200065d1a, 0x29740000187400001654]
private def c_6_0 : List Nat := [0x4630460fd8c011081494f6200455080641081e21016f901cedc6031f0520c210292bc9c0839b26, 0x3207610082c08041690020b86010f42]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 746529 2072056 autsM_0 autsA_1 autsB_6 specs_6 [] 5 5 31 63 17 7 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 2072056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
