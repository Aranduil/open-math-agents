import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 707360) = true := by decide
private def ptags_0 : List Nat := [0x6604b0002e04b0007104b0001d04b, 0x6614b0007404b0006c04b0007204b, 0x3c1630005c0630003c0630000f063, 0x1002718b1000f18b0006c1630005c163, 0x1c00f18b1002d18b1002b18b1001b18b, 0xc02b28b0c02728b1c01b18b1c01718b, 0x1001b38b1c02d28b0c06528b0c02d28b, 0x1802d38b1801b38b1802738b1006a38b, 0x1402d48b1401b48b1401748b1400f48b, 0x5dc710005d6710005d471000494710, 0x5e671000526710005a4710005e0710, 0x496810005ea710005aa71000568710, 0x49c810005da810005d681000516810, 0x4a0810005de810004de8100049e810, 0x526810005a4810005e2810005a0810, 0x5aa81000568810005e681000566810, 0x5da910005d6910005d4910005ea810, 0x526910005a4910005de910004de910, 0x5aa91000568910005e691000566910, 0x5a4a10005d6a1000496a10005ea910, 0x526b10005a4b10005eaa10005e6a10, 0x5e6c1000526c10005a4c10005e6b10, 0x5aad10005e6d1000526d10005a4d10, 0x5e6e1000526e10005a4e10005a0e10, 0x5a5010005e6f1000526f10005a4f10, 0x5eb31000569310005e701000527010, 0x5d8618005986180059461800514618, 0x5a4618005e26180045e6180045c618, 0x568618005e66180056661800526618, 0x49681800456818005ea618005aa618, 0x5a4818005e28180049e8180045e818, 0x5aa81800568818005e681800526818, 0x49e9180045e9180045c918005ea818, 0x56691800526918005a4918005e2918, 0x5ea918005aa91800568918005e6918, 0x5e2b18005aaa1800526a18005a4a18, 0x5aab1800568b1800526b18005a4b18, 0x5a4c180049cc18005dac180049ac18, 0x5aac1800568c18005e6c1800526c18, 0x526d18005a4d18005e2d180045ed18, 0x460e18005aad1800568d1800566d18, 0x566e1800526e18005a4e18004e0e18, 0x526f18005a4f1800460f1800568e18, 0x527018005a5018005e3018005aaf18, 0x454520005eb3180056931800569018, 0x498520004585200049652000456520, 0x4605200045e5200045c5200045a520, 0x56652000526520005a4520005e2520, 0x5ea520005aa52000568520005e6520, 0x516720004967200045672000494720, 0x51e7200045e7200049c72000458720, 0x526720005a4720005e2720004a0720, 0x5ea720005aa72000568720005e6720, 0x45a920004989200055492000494920, 0x5a4920005e2920004e09200045e920, 0x568920005e69200056692000526920, 0x5e2a2000456a20005ea920005aa920, 0x5a4b20005e2b20005eaa20005a4a20, 0x5eab20005aab2000568b2000526b20, 0x5e2c200049cc200045cc200045ac20, 0x45ed20005aac2000568c20005a4c20, 0x568d2000526d20005a4d20005e2d20, 0x526e20005a4e20005e2e20005aad20, 0x526f20005a4f20005e2f2000568e20, 0x569020005a5020005e3020005aaf20, 0x45662800494628005eb32000569320, 0x4606280045e6280045c62800458628, 0x56662800526628005a4628005e2628, 0x5ea628005aa62800568628005e6628, 0x516828004d682800456828004d4828, 0x45c8280049a8280045a82800458828, 0x5e2828004608280049e8280045e828, 0x5e68280056682800526828005a4828, 0x516a28005ea828005aa82800568828, 0x5e2b2800568a2800526a28005a4a28, 0x49ac280045ac2800568b2800526b28, 0x526c28005a4c280059cc280051cc28, 0x5ead2800526d28005e2d280045ed28, 0x568e28005a4e28005e2e2800460e28, 0x526f28005a4f28005e2f2800460f28, 0x5eb3280056932800527028005e3028, 0x5d673000516730005d473000494730, 0x49e7300051c7300049c73000458730, 0x5a4730005e273000520730004a0730, 0x568730005e67300056673000526730, 0x496a3000456a30005ea730005aa730, 0x5e6a30005a4a30005e2a30005d6a30, 0x526b30005a4b30005e2b30005eaa30, 0x5dac300045ac30005eab30005e6b30, 0x5e2c300051cc300049cc300045cc30, 0x4ded30005e6c3000526c30005a4c30, 0x5e6d3000526d30005a4d30005e2d30, 0x5a4e30005e2e30004e0e3000460e30, 0x5e2f30004e0f30005eae3000526e30, 0x5e3030005e6f3000526f30005a4f30, 0x596a38005eb33000569330005a5030, 0x526a38005a4a38005e2a38005d6a38, 0x5a4b38005e2b38005eaa38005e6a38, 0x45cc380045ac38005e6b3800526b38, 0x5e6c3800526c38005a4c38005e2c38, 0x5a4d38005e2d380049ed38005eac38, 0x5e2e38005ead38005e6d3800526d38, 0x4e0f38005e6e3800526e38005a4e38, 0x5e6f3800526f38005a4f38005e2f38, 0x5e703800527038005a5038005e3038, 0x4d6a4000496a40005eb33800569338, 0x5e6a40005a4a40005e2a4000596a40, 0x45ac40005eab40005e6b40005e2b40, 0x5a4c40005e2c400045cc40005dac40, 0x5e2d400045ed40005eac40005e6c40, 0x5e2e40005e6d4000526d40005a4d40, 0x460f40005e6e4000526e40005a4e40, 0x526f40005a4f40005e2f40005a0f40, 0x5a5040005e3040005eaf40005e6f40, 0x5eb34000569340005e704000527040, 0x5e6a48005a4a48005e2a48005d6a48, 0x5e6b4800526b48005e2b48005eaa48, 0x5dac480049ac480045ac48005eab48, 0x5a4c48005e2c480049cc480045cc48, 0x5eac48005e6c4800566c4800526c48, 0x526d48005a4d48005e2d480049ed48, 0x5a4e48005e2e4800460e48005e6d48, 0x5e2f4800460f48005aae4800526e48, 0x5eaf48005e6f4800526f48005a4f48, 0x5e704800567048005a5048005e3048, 0x5a4b50005e2b50005eb34800569348, 0x568b50005e6b5000566b5000526b50, 0x5eb35000569350005eab50005aab50, 0x5a4d60005e2d60005eb35800569358, 0x568d60005e6d6000566d6000526d60, 0x5a4e60005e2e60005ead60005aad60, 0x568e60005e6e6000566e6000526e60, 0x5eb36000569360005eae60005aae60, 0x566f6800526f68005a4f68005e2f68, 0x5eaf68005aaf6800568f68005e6f68, 0x5a5070005e3070005eb36800569368, 0x569070005e70700056707000527070, 0x5eb37000569370005eb070005ab070, 0x56707800527078005a5078005e3078, 0x5eb078005ab07800569078005e7078, 0x5eb38000569380005eb37800569378, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0x99882010bd862010bd062010b446201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd882010bd08201, 0xbd8a2010bd0a2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd0c201, 0x9c883010b5222010b4e22010aca2201, 0xb4c83010bc883010ac883010a488301, 0x91ca3010bd883010bd083010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a3010ac8a30109c8a3010b9ca301, 0xbd8a3010bd0a3010b50a3010b4ca301, 0x9c8e3010b44e3010ac4e30109c4e301, 0xb50e3010b4ce3010bc8e3010ac8e301, 0xa4a230109ca23010bd8e3010bd0e301, 0xbd243010b5223010b4e23010aca2301, 0xa20c40109a0c4010920c4010bda8301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb4cc4010bc8c4010ac8c4010a48c401, 0x9c904010bd8c4010bd0c4010b50c401, 0xb4d04010bc904010ac904010a490401, 0xbd244010bd904010bd104010b510401, 0x9a4e5010924e50108a4e5010bda8401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010bc8e5010ac8e50109c8e501, 0xac525010bd8e5010bd0e5010b50e501, 0xac925010a49250109c925010b452501, 0xbd125010b5125010b4d25010bc92501, 0xaca25010a4a250109ca25010bd92501, 0xbda85010bd245010b5225010b4e2501, 0xa25060109a506010925060108a50601, 0x9c506010ba506010b2506010aa50601, 0xa49060109c906010b4506010ac50601, 0xb5106010b4d06010bc906010ac90601, 0xb4526010ac526010bd906010bd10601, 0xbc926010ac926010a49260109c92601, 0xbd926010bd126010b5126010b4d2601, 0xb4e26010aca26010a4a260109ca2601, 0x8a507010bda86010bd246010b522601, 0xaa507010a25070109a5070109250701, 0xb4507010ac507010ba507010b250701, 0xbc907010ac907010a49070109c90701, 0xbd907010bd107010b5107010b4d0701, 0xac927010a49270109c927010b452701, 0xbd927010b5127010b4d27010bc92701, 0xb5227010b4e27010aca270109ca2701, 0x9c928010b4528010bda87010bd24701, 0xb4d28010bc928010ac928010a492801, 0x9ca28010bd928010bd128010b512801, 0xb5228010b4e28010aca28010a4a2801, 0xa4a290109ca29010bda88010bd24801, 0xbd249010b5229010b4e29010aca2901, 0x82c83110828831107a883110bda8901, 0x8348311073483110830831107b08311, 0x8b143110831431107b8a31107a8a311, 0x7b943110ab543110835431107354311, 0x7b163110ac143110abd43110ab94311, 0xab563110ab1631109b1631108316311, 0xac1831108bd83110ac163110ab96311, 0xac1a31108c1a31108b9a3110ac58311, 0x62cc4110828c41107a8c4110abdc311, 0x7b0c411082cc41107acc41106acc411, 0x7b8c4110834c4110734c4110830c411, 0x7b94411073544110831441107b14411, 0x735451107b145110831641107b16411, 0xac145110abd451107b945110ab54511, 0xab9651107b965110ab565110ab16511, 0xac1a5110abd85110ac165110abd6511, 0xab5461109b54611083146110bbdc511, 0xabd46110ab9461109b9461107b94611, 0x73566110831661107b166110ac14611, 0xab9661109b9661107b9661108356611, 0xac186110abd86110ac166110abd6611, 0xab1441909b1441908c1a61108b9a611, 0xbbd641909b564190835641909b16419, 0x7b0e5190bb9a4190bc184190bbd8419, 0x7b167190bbd85190835651908316519, 0xac167190abd67190ab9671909b16719, 0x72906210abdc7190ac1a7190ac18719, 0x7350621082d062107ad0621062d0621, 0x735462109b1462107b9062108350621, 0x735662109b166210831662107b16621, 0xbbd66210a3d662107b9662108356621, 0x8356821073568210a39a6210a418621, 0xabdc8210a41a82107b968210ab56821, 0x7b1272907ad2729072d272907a92729, 0x835672909b167290835472907352729, 0xb3569290835692907b169290ab14929, 0xbbdc9290ab9a9290b3d892907b96929, 0x62d283107a928310729283106292831, 0x82d283107ad2831072d283106ad2831, 0x7b92831083528310831283107b12831, 0xab948310835483109b1483108314831, 0x735683109b168310ac148310abd4831, 0xac188310ac168310abd68310ab56831, 0x831493107b149310abdc8310ab9a831, 0x8354931073549310ab1493109b14931, 0x7b1693109bd493109b9493107b94931, 0x8356931073569310ab1693108316931, 0xab9693107b969310ab5693109b56931, 0x62928390ab9a9310a3d89310abd6931, 0x829283907a928390729283906a92839, 0x7ad2839072d283906ad2839062d2839, 0x73528390831283907b12839082d2839, 0x831483907b1483907b9283908352839, 0xab5483908354839073548390ab14839, 0x7b168390ac148390abd483907b94839, 0xab9683907b968390ab5683908356839, 0xab149390ac1a8390ab9a8390ac16839, 0x9b9493907b9493909b5493907354939, 0x7b1693909c149390abd493909bd4939, 0x73569390ab1693909b1693908316939, 0xab9693907b969390ab5693908356939, 0xabdc9390a39a9390ac169390abd6939, 0x7b94941073549410ab1494107b14941, 0x7b169410abd494109bd494109b94941, 0x73569410b3169410a31694108316941, 0xab9694107b969410ab5694108356941, 0xa4189410a3d89410ac169410abd6941, 0x3a9020ac1a9410a41a9410a39a941, 0x5a902000529020004a90200042902, 0x4b1020003b1020006a90200062902, 0x6b102000631020005b10200053102, 0x639020005b902000539020004b902, 0x4a1820003a1820006e1020006d102, 0x6a182000621820005a18200052182, 0x631820005b182000531820004b182, 0x639820005b9820004b9820006b182, 0x6d18200065182000649820004c182, 0x52a020004aa0200042a020006e182, 0x4c2020006aa0200062a020005aa02, 0x6d2020006520200064a020006c202, 0x4c3020006d28200064a820004c282, 0x6e3020006d30200064b020006c302, 0x64b820005c382000543820004c382, 0x3a90a0006e5020006d40200065382, 0x5a90a0005290a0004a90a0004290a, 0x5310a0004b10a0006a90a0006290a, 0x5b90a0006b10a0006310a0005b10a, 0x6d10a0006490a0005c10a0004c10a, 0x4a18a0004218a0003a18a0006e10a, 0x6a18a0006218a0005a18a0005218a, 0x5318a0004b18a0004318a0003b18a, 0x4c18a0006b18a0006318a0005b18a, 0x6d18a0006518a0006498a0005c18a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x64a0a0006c20a0005c20a0006aa0a, 0x64a8a0005c28a0006e20a0006d20a, 0x6c30a0005c30a0006e28a0006d28a, 0x6e30a0006d30a0006530a00064b0a, 0x6538a00064b8a0005c38a0004c38a, 0x5ba9200053a920004ba920006e50a, 0x652920006c2920005c29200054292, 0x53b120004bb120006e2920006d292, 0x6c3120005431200063b120005bb12, 0x6e3120006d3120006531200064b12, 0x64b920005c392000543920004c392, 0x4ba1a0006e5120006d41200065392, 0x5421a0004c21a00063a1a0005ba1a, 0x6521a00064a1a0006c21a0005c21a, 0x53b1a0004bb1a0006e21a0006d21a, 0x5c31a0005431a00063b1a0005bb1a, 0x6d31a0006531a00064b1a0006c31a, 0x5c39a0005439a0004c39a0006e31a, 0x6e51a0006d41a0006539a00064b9a, 0x6c2a20005c2a2000542a20004c2a2, 0x6e2a20006d2a2000652a200064aa2, 0x64ba20005c3a2000543a20004c3a2, 0x543aa0004c3aa0006e5220006d422, 0x6d42a000653aa00064baa0005c3aa, 0x5c3b2000543b20004c3b20006e52a, 0x40006e5320006d43200064bb2, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x6740000062c0000061c0000060c, 0x79400000784000007740000067c, 0x894000007bc000007ac000007a4, 0x9a400000994000008b4000008a4, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xde400000ddc00000dd400000bcc, 0xe2400000e0c00000df400000dec, 0xe6c00000e5c00000e4c00000e3c, 0xeec00000e9400000e8c00000e7c, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xff400000fec00000fdc00000fd4, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x10740000106c000010640000105c, 0x10940000108c000010840000107c, 0x1104000010b4000010ac000010a4, 0x112c00001124000011140000110c, 0x1164000011540000113c00001134, 0x118c00001184000011740000116c, 0x11b4000011a40000119c00001194, 0x11e4000011cc000011c4000011bc, 0x12240000121c00001214000011f4, 0x12440000123c000012340000122c, 0x127c00001274000012640000124c, 0x12a40000129c000012940000128c, 0x143400001324000012bc000012b4, 0x14840000146c000014540000143c, 0x15540000154c0000154400001494, 0x1594000015840000157c00001564, 0x15bc000015b4000015ac000015a4, 0x15e4000015dc000015cc000015c4, 0x165400001604000015fc000015f4, 0x16a40000168c000016740000165c, 0x16e4000016dc000016cc000016bc, 0x18840000187c0000187400001764, 0x18c4000018ac000018940000188c, 0x18ec000018e4000018dc000018d4, 0x1934000019240000190c000018f4, 0x199c000019940000198c00001984, 0x19bc000019b4000019ac000019a4, 0x19e4000019dc000019d4000019c4, 0x1a9c00001a1400001a0c000019f4, 0x211400002104000020fc00001aac, 0x23240000231c0000231400002124, 0x232c]
private def c_0_0 : List Nat := [0x42139a19000bcd5d2199ff40116e5b9fa8d11b50e22e8f5131124d20015d25acb696f2e2332044333565b80040f1fe3c22141f1525b80096d34e5b0009a93490ecb60012d65b4b74272d40057486310903de600168a12424, 0xaca8a50ac83bd0002dedc0ac1586b1dc1acb59400574b9a024048008490ca6a48dbce0021bcb743f350005bd8572dc0056086f0dc004324536f615c320011be41a15ae979a692144152e2219ff40116e194b73f51e908a12, 0x178aefddf00178aef5de001776ee800bc7792e85dd001776ee5dc00178aee5dc001776ee800bd3776ee800bc7792eeddd00178af25e4001736f1de30017a6f4800b9d7a6f2de900178ae7de9001736e75ce00173404c24, 0x159664cc90013ba782349e0002bd57bbc0002b2cae994002ba4ae9955e657000ae92da5aa04af20000558daec002d1576af002abc80a00162ac658c00162abb5df00177af05de00177aef000bbb77aef000bbd77ef2dde, 0x4337b109a0dbdb0a2f7c893f57b00044f8797baf78008970e10cdee0016f656c684617b40046f8d48c21ac749597ad125ec001136459fcbd600272ce64417a80058a95b326f1a09bc97a4004d59ac876f200042884e5dde3, 0xaec8a6f4a30bd889a45c4d86c84e1ac743f90d80046f8d5632bb229bd28c21b579be30d63a5f286c002344283f97c8004d59ac816f88008eb0daf84360011a2141fdbe00023546fb195d914de946931d184f099562a3e5ea, 0xaff32af65e34275e63a4ac9ac806f9c2742f2250758989b62100587b0536d154948ac7f6c2000b0360ac258200178cfe5ebbe6899124e6be600108a068757cc005bd4608d245cab9e289909a25959399125ec0011be3558c, 0x98f3c2c54b596d77ebc00bbc15f6bfcca9771d2bca01be9226c4d88b0f60afaa2ab076161b00092915af85f50008c90cc6885136102a178cf09cfe5f40010da3546fb195d914de946931d184f0b152d65b5dfaf002ef057d, 0xb496100056542a8a641d83001582b2a1f8ea0023546fb152daefd8caf12d6bb22999402ef057daff3c2f4a3046931ec2436be2816bccc88eb7c214a16b0336d13224bd50d8004368df1aac65764537a518584850802f6a34, 0x4648c21746db0b6ce3ac7c4397da5ad60acb612d2da7b516a6d54e541a89e3a4c13f885a16a21bee8aad75b2b5f7dc004828b57dc001fd8b5168005f78b48022d0008c7168ffdf70013aa75a31bec00244c4b3f5614005b4, 0x44f7e40021341d2e508a099877e40022942b6f65b4b5bd93250f4d54092e25ca13bf000237de78d57a2ee5de86d60ef0cb5ac1596c25a5b4f6a2d4daa9488cad9df7b596c6d6dafbee00235436b071bef3de8bb977af0ca4, 0x85a7f2f5c3f4397f00022d4331fefd8009cd395065f90017e2d100aac15950fdf99031e91a5fa42683a5ca119cc8923642dbdc7e644c7f4337e0004b88591ad08ce64208923642d3f37e80021e43922efccb8422826734c3, 0xbf31d100dfbb673aa44a0ebf91fefedff4556bad95af86c002b2d60bff1f241a1fbfe002b2d6040f1a90aa19b4569273dfe96b696d3da8b556b2d6db1b5f7fc005a29456ceff0008ff2650f45a8757f400201bf72251a221, 0xb6400246c6a41f7dc005b2bce81ef743d41f24506a218d96c80047c91083e25c3842f79c0048a8ce836f7438910816d90008490cad70008df1aaf3de8bb977a1b560acb1d6c1c7cb09786d2cb5b4f6a2d4daabef7e2f1a13, 0xbbd786525f6bce8c117e00c02002f3dfc42920e4e4f340f0f7004684388ba3d224915130fce000017f100c5a8517f50e48a874893000008510b9175fd0008d119cf3bf80010a42e8da7e900db2bce002d95f792b0e2f3a07, 0x4612267548341f816c1a07b151fe5ca3341b3caf56060017dd07c7c40e856bccd5c0a0021746d3fb80a23604000852d75e8bb977ac1de19491d51847c85d1b6f3a0790c7f701446c06000fea003ff18f010004296baf45dc, 0xb4b69ed460996b6a51560900168a754ebbec8ad16ca4c11824002144272cf04000c02852d75e8bb977af0ca4c0d7f303800b06852d75e8bb977af0ca4bed80e41a07c0f79f0022fc060010a47f90d813035fcc0e0011922f, 0x16baf45dcbbc852c1de19488cb00c8941f80e3e47f40f80400214b5d7a2ee5deb0778652232c0322507df6c0686e73a1696b81e1746d999827055f941a8863642d3f980c0046ebf90be36c2e3fb828005a2015692b0565, 0x90681e1c6073f27fe4ac9bbfb81c00607c128c51721a9e71eb05e070008bd12cddc1600276c4c45f7f279cce44886e3d6090010fa1ca2e46689276c7a45e86e676070012350a201b65254fd42885d7f64dc8044c86a1d603, 0x94380b0700040480650ca1000852344284027ead95b200180646df7c071d63c48340f81c005f791a85301c688db81e3aa2696d1eaf260cc1a8b90d44b9010f8fce030008c918e0cc1a002764ed42d83000214c071b6345f7, 0x40184ef84908d28810b4dbc280022942944085a6de130017cb06c898967e7090004291e244a074657d23e4838d10a23aa2daf3843088009330bcfee100011a236a1844d1eb07800c0779ed923246112e41e0043982e3d43a, 0xad8882b7570ae55c000568ad35b2b6000b152e6bccd642f25613df2c2c00246c7596d83d18a18c1b256f8c273f90ba1d226c2a0030747840f20e3e489b195da5b58a429845195f44528b61457995b3ba5ca2640b22309448, 0x748ed8880017a3386daa462000187b106227d58780096d6290a60e9131e103d738f920f07e14c2b0a30b5f140b5e706488c251221f200457842b84ad9dc89b09df092d2410b2209b72580047501487eb15649c9386b3567, 0xa8697ea3000a869796d8009e8b696d000a868d56d0005b2b696d97e5b2002a1d28a5000281b11a86002a1543aa0c4688b110013d2a2d52a8d51ea4d48a22002a5503a2344a9152b620c454594f0de43536b110014fe8187b, 0x30c8323f4c02c9408004feb392ed12a454ac37a804ba000a790d4daa00002ce61ca293fa5e4be9603383c0deb2d4217f49430c70a3f5821fd2e800a7ec2d8625e4be0f12e0004b69712e8674b60013fa805022c93f800, 0x4809708726856cadca828b586bc06d8cea854ee9d2b80008d93f87b2409c15b8004ff3d27acf646d3dc3790d4e0ad8002b656eae0a1a360009fd450dc46c11d2025c4ba1ed31a8448e0e92f06807cb2d40a4a2fc5fd6f83a, 0xaa54e95ba8b17a3395da70a562cd3026e20c2fd252610e8b7ca82fe4f60ac1d0004c49bc61d2b000ad91b27f9e8ae15bac351636e910009e93d67b4f79f13e988cfca7d4ea9ed3c5700013fb114b611c1d2b80740013fcf4, 0x62b5240027a5086981727847e2caa400010aad58387b616ae0922b9a8e000871215854f80027f62296d34522a78c4989a5e4be1229e8000540ed72d3c0009fd88a5b9e811d1d2404bc97c6e0670744853423656d48aa8d3b, 0x5ff4eaa4cf7aa0ad55e2741135c837a784e2a2ca18ce544bf4d283a0015483dd72000480868bd517540002404ff3d27acf6a8e9d2a42b99eeae09010d17aa2ea5000508a8ca25485449e6a488a608c1559922a90000fb1f5, 0x608c14915480014f53fcf49eb3d98931355abfea4cf7aa0ad55e54a4f18395101f286c391e87b09490709800544b900f81f000694d32fdc1c000448875095280027f62296e7a4f59ec0ea9ed3e4800ee9e54aaa34ed892ad, 0x1649e0a80cf4969e800312626122a4000a7b4f951a7f9e8b08a8613a8ea113d5485f29e0670b24769e4aa82f47e92869a9b53a3095d2bc5704813d0004f4a113fb119e98397d27919c2c91d82c4bc8f6a42bc286a8aa488a, 0x4b611d2f25f0ce8fc45aa2a7abec672804c6a2c6e03e496bb43a8805838500015049634d250742acb7e9e8004fec452dcf49eb3da9ed3e5469e81da5e4be94833d489eeae2a82b55789506d88509498d4226d5640b0a1a3f, 0x9eb3d9294f757185c4287b0deb0f0c0004fec452da7a08f3d1294f59ed3dea82545789792f867074a1136e14286aa1502692a021c250b24968e46e0e11a63093181f5c841983288398a1c38e17000a113fcf49eb3da7bb11, 0x494989368741164816faac22986c0027a21c4852ee1a0009fe7a4f59ec8d9384f7aa18640027f62296d3d0474bc97c33d22c3043890a5d4969703d8dc50898d40a4a4c41d16facc2fe0f165e180014893fb114b69e823cf4, 0x9ec8da7bd50576ad961b114b611d2f25d4969696f8dc0954ad502e2116200102c15c8bbcaa52b0009fd88e18aa35492da7a08e0eb0ce17c3586f0b8005089fd88d3ba75546a925b08e9792f8679e8adc8724b1b898d408ce, 0x57895145ac3094339502e22864891fb0e59abbc45880544b0411acd0009fd88e18aa354b0b87ba774e92da7a08e9792f8670753d30d2b6516b0c6752b2a0bc30da6f47244c930e25834ac0008b1001d560e1b0009fe7a4f5, 0x9ecb35342f94f14ad3ca3f47385c6190e4969a00025e4a53de7c4fa9f95415e254286309542a01a61294e8ce54985c000b3164a12958004fec452da7a08e9792f8670753d27acf6c315469dd52a7585c3dd2b4a53dea806f, 0x4bc0aea82bc4a80b136aa40f61bd45aef1c4495722e00013d27acf69ef3e27d2b85c13f15c00059a9fd88a5e4be19d1ca3f0573d061a4b21c5415b2fe5f80b06724cc300030727959a0013fb114b69e823a5e4be19e7a4f5, 0x4be97815cf49eb3d9294f75715412a02c4daa917eaab0f61bc4284a2a0bbe9dace0794e8402bf582b90110220009fd88a5e4be19e7a4f59ec8fd1cacdc3094a7bab8aa0b80d32ab2a034d25cfc0013d27acf662294a7ba5f, 0x11608b0c52b4be9781586746c9470d10e0f692d420dc18698131a4a1a38743a17f5be9800027f6229612f25f0cf3d30e55046c9470d121228b2d2d03ec3a00136aa40f61bd45aef1be0f15fe1c0009715c12146d86000311, 0x9ecc452d83a4f411d2f25f4d00ae7e08ba5608b0c2609ef5430e82c34c905512e40f649b0d30e576494110004ff86188a5f4bcbf57f26d548aa8a807b0df86977a5a5be9b81e04a21eaff0e8004fec452da7a08e0e9344fc, 0xde21561e1d0008ea7a4f56233d92f25f9ef3e015d509f53f17eafe4daa90678859ff4ee9d4fd9fd868003114bd3d0162470f61bd61a8b10a33a9dd3a9f800281a454d00011d24b0e09800007c10c1c16103a0009fe7a4f5, 0x7586a9fa5b08e0ee9e30b619838e5ae4a938795c2825061f69f80046d4f9592ba245878002404d13f30c61a0009a188a5e4be19e7a24047586a89a36a2843928d154b030e8b4fc4948e68be1d50a9b43a1145bf3f00007b, 0x5821d1ee21000aed5e53ec4000281a825068d52da3c16411c1da44a78b94172fa4d787ea48875c8c4d8ab0507ec4044925476a8434041516a012b2552a28d4002c2624c118807d61c1f8901cc4ce9d06191351387c00022, 0xa7cab6a3ab9574a14a1aa24d752445304c3cc151a80062296f0d53cc1cbe81dcf49eb3da7bcf8aa13ea7ecfe9ff88310d49624c430ea3b4cea153a26d0582f953143c3e8f711000544b90a192560ac383d9cc50a9b520b04, 0x1b6a2d4052c5f34ba9b52fa694c299d31a6586800543a654c800622a6d4d8005434b788800543a594b0002dba8c19d1fb15586229402a25f34f70d000a8cb6c2404a62b4fc0002207586a9fa3562296c2383ba7983b11236, 0x9e93d67b4f74818630ed2f48f4c01f53161d4c890d33a6f4d29b62500150e9d53a0013f67f62400188b11e2300011c430dc47588c002684818627a4f59ed3dea85465b75229f620c3b4dd42a474db4fd7b2a05c450c1f61a, 0x9e93d67b240c309811aadba8c19e7bcf8aa13eb0d6239ff8929653a5f6be697150a774bf0ee25a60a1523ae2a62120255325694ce9a536a6e4856580f5be5fd250d31863855100f00003c87a6901e002a32db0789a29652e, 0x150d2925200150d1e62600150e90520000b6ea30670440e9302404d18627a00fa268db0d51421c30e8aa584948e68b517c3aa1408adf29e4513680f00150e8b51600150d2c25800150d28e1a00150e89d130000881d268, 0xa7f480002845b7518338be4c6a05252964721fc3a30d580730242e250200007adba8c19e89d2046d8992961aa4243a7a5154b092e8b0be18745d252964724996125cc3a0452ea6324e33936a5d000b08432850221fd66011, 0x9753fab89e93d67b4f7aa003f0cadb4da9041624b502af2a3067a408fd1c943038309542a051034e9f9255c8386900004ba9fd5c4f49eb3da7bd5001f8656da6d4820b125a815789014252b0e89e134adf2865ff0a2d5, 0x9eb3da7bd50c324395e2414da9e134950286a8f0a520000b6d2ea7f5713d27acf69ef54136a4105986407d460ce92d40a405794812552147f4ad3c614a90a8d5a8cf1b698d40800286309542a01a74fc6e0e152ab9092d21, 0x4949b8002dba8c19ca82ab5fcbc08702b576b8844a7b4dd86ca1a3f4dc002a1d445020012ea7f5713d27acf69ef5416dd460cf86536a41058a048724057948295a3f286aa0a82f94729e690a7900150f0bd210009fd5c4f4, 0xeca2d2d2df07c128bf2bfa42002a1a44a40002a1a45612002a1d27528002a32db610c241e27900097407adba8c19d3fcf49eaae27b4f7aa09e43d86fc3ac3545ac35035201e54519cbb13724b4b4b7c6e04a528afc8317e, 0x97407a794b15415226ea0941584d0610d41d6c50829f85000543a0b41400543a09410002584dd484435274d14e842d3ba420013725dc4621a7fa68c493d67d4f69f149c002585b751833d485858746db09a40230402c1, 0x24c0595101100030c69a3f54438445315c520016d2db4ba03d3ca58aa148536a410589b9305460ceb616f886a4e90142afbc4e30c708d35458a00024a4721d313800a8cb6c1e03e61b85c0025801e9e690e140f61bd61d21, 0x2a14fd7dd279f8002a1d2302c0016d00f4f29b92eadb4b1486a826d4820b30bae20954fc088860220016d2db4ba03d3ca58aa148536a410598a1402f94dc9817d8cfc294ea9dd460ce90142e294948e54b6272ac1fc08ac0, 0xec9512514f186a90462b05822f840a974dc0013fb090e09740030f10a1ed81811000b6aa32db01e97537279529498088704d14900b4fc48f87540d48a8b49c078005b49754a00f4f3499370110e09a2920169f985d74ae2, 0x2a42058728b24a1d95124a1a73f0002c15c8548a90004b15196db14548120a7ac34b40f8162e24dc00007d465b69e408a7f4ba98137617600120253144c00016d27902389987a58a0941683507a10c42a82dba8c19e9025a, 0x61e9627e61d571861294fc000b6925a5861eb6ea30674ff413135056134828307ca0eb092e5081175418826e9f89692a07629e929608c3102a89780d39f8002a32db0953f01e03e61d3f0002dba8c19d712bf0580ad552fe, 0xb696da604da9041625d9eb3da7e4f701f51a91b14586121402f25f6540a80005b49b52082c61e36c2528b5e4a00a82fba460011b25221d3f0002da01ec3d304fc4bb3d67b521c3b3dd1b25221c980002b8c3094a90800, 0x482b6d3682c01e9757103ea8c0f187617540bc8a80676289b958afb2429015e07c286a111fd3d114a8937000a8cb6c2404a628974002da4bb3d67b4fc9ee5415c5502a00013000fa8cb6d36a410585401f2e20901298a150, 0x4dc948a824bc3430d2500f2285112d2df4ba44b13aa04d40ae7e0005b45412c26eaa09715c2794fec243e26e000b68a824b4b098007b0fa8cb6d36a41058975792e20780fb0bb0e4dc36d45a805f633d3187cc4a9b800260, 0x5b342685000a1142a84d09000b6a83d23000b6a834fc00141282a6e000c3d6c80f2a0b411b2ad21c9800030f6245412c000c4411ca80005b4b6c07a602a096137513a293f136a41058338a7a5d5c4a2c1f00f000b6ea3067, 0xa409b69461da520013cd21a500016d00f5b35196d83c398b99872ef1b649815a8b4a4af486d27000b6d2a2bc09450d502bd000c3e942d957a03e85a582a0c4d68260a554a53fd0a0e021d412600009ff1326e5073f038523, 0x22892a9e8c35378500012124cb269e80010a2329052a000b6ea35480cea897252724ea9136885103482948005b4b6ea3548a4e19d730db5174a56129b608c382412556630c89a4aa4e00007ad9a8cb6c339264809484010d, 0xaa09715c2794fec243e542000a912f25f000b6ea30673ed8a29562a48b5c92f0004ff50987a5e4be916a408648a002a1d51c5400120e1807cb8b140004da90416618000b6807ad9a8cb6c33ae61b74a945a6d21a8d92961a, 0x46c03e9e921226af94324b1b98b8005465b619ea4529c2897ea161ac5b4a4005465b7526a46144be5115002b56419c07a36c4d4a03da7dc580f01f2e347622862239c5a0015fb04c574f7160002fe5f96f62b000b6807ad9, 0xc54a068ba45aa55168ad504da23037a3951638a8b0005b544e8b515a2a002a32db0ce97ea16264a586a9407bc5d8bd250c3188a751d90507ca6318000a8cb6c33d42c3494807e2b22844d2d2cb07d8bc005465b619f0d252, 0x49830c37a3f4ea230a7aa449c0016d62b5a6af987b0ec6036d4d0e05a443d57abc2438c00031456238090a8857843f180005b4c3c07adba8c19c2425d6289046d8853ec932902d30ed850002da01eb66a32db0cf8c173614, 0x5c0b80005465b630c9329861c0f13a80001eb6ea306761f85168a4ec56b4f0c52a5a8a90a9a4e000b698780f5b2b6ea3067540b457162b078b4d2563007c9043f24e1b6b515206f19c9d5270004a890407ad95b751833a4e, 0x5b403d6cd465b619e94d16544b917054224f44d2962e5cd4528ad171b6a2d4d91418692970000a53459722a25489b5272e04fec24432e000003d6cd465b619e9407b0deb7945ae04944495e126226b3970000a504193aabd, 0x49c9b5522e001eb66a32db0cf49f0a06f5bca2f181064eaaf15e925056bbe9380049589c891544d58c00027f61221b0a0005b4b8007ad9a8cb6c33d13c4c94a8a52824d4568be1d4da49d732f01b6a2d4d9141a692a94800, 0x5bd459609122a8aa9550005b55196d86748b4806dd2a516b043b631000b692726d5495196d86701e97d60e2ba5291584d20c2836c3b075498b569fa5f0014a03dd290015196d867a5350936d271034829407ba4e00294d42, 0xceaa91fe1aa84a913688c5c003d6ca5f5838c715876a50b78aa2efc380f143a5f000b82a32db0ce03e93aaaa8494a8b2c122844d6f24bc6030d5500055550a8b62da2c00293ae001eb66a32db5489b52fe31a5187437d48, 0x50e43d5e2bb242bc14c0d3aa4002a32db0cf459252aac3550936a3f4be205702fe5de34ce5a3a530202938005b55196d86755586aa126d47e97c40aa45c003d6ce2b0ecb79459541b6bbf1524539754943e1ca2c002a32db, 0x5c0aab0d23fa849b52f881a2c9296506f48ac2693b10100bc14d8d34be0016d508a2944e83d064dcae30ed270015196d867a2c9295561aa849b51fa5f1022cd7000f5bcb2945906a4e69534d52078c384023a4f634d65000, 0x2a15152faaac5a0016d4f5c380028b2caa43548003086149e584d1600072ce630d61cb8184800c440ed7000001eb652fadbc4c9baa14fc49d48f0a50829eaa92628b0594fc1f2e25940016d0ce5540016d00f5b35196d867, 0xc700016de1849d5191da8bc500f825048a7ead31ae37c6e0016dd460ce03d6f627c6ca1c8310551ea746e63700043c38a69c6c0014228510d8d4004f7c678d0002daaa18cc0000fa52b654586fc640016d4f6c6200187a81, 0x4a200281a825062c92226b05c910000220754491b25b47811c1dd3e5caab6a3ab9574a14a1a5105ca8935d49114c130f30547800187a60c705428b2ff5c0bfc00517502b6ea325f59554aa461cc5b51718e32a2a53f1a637, 0xc413dea8251000be572ac29e93d588cf69ef3e27d4fd9fd3fd28aa205c555250d34b7546a254ba22944004f49eb3da7bb10c3a99d2d8009e93d67b4f7aa0be6a4b12608a818861d2448ed33a854e89b5828be114a991f82f, 0x18881103a47811c1da35616c315c2825061f4110004788d41103a0774f1612e5a9b53128b1128848152aa04d2c3983d3ea92225428875664940fac12aa8d400620286a9550269a7c9d15a88962200172a449e93d528cf6, 0x4ee0031326e9f948d3fa5162542c44d09504b65680704ee0016d0db4a20031326e9f948d6527f55411e842355b20a97e2770e0b716e9514780017cafa34c8d4002fb5f20a823800c440a8150004828ec1d03b000b685e83a, 0x474a6c40503000b692f9a6a8cb6c3380f19c3529d2fb4945592d4fe5878506dd3b9fc0016d30f5a8a2c6dcfe00003f159552acb552d53f4b4000264f45b73f40004c0cf51a7a000c4c0e93bb11000b291e2a44a29dd87950, 0x29eb7947e271b88e925a9d1844151fa98c37510002da4be69807ad9a8cb6c33cfe51740ca7a3fa408e6962fb5f34a2968d3a255414ea75184af28180020c4154ea9c19f4480025f34c03d6cd465b619d4594f2acbed250d3, 0xe98d52d000a0751040adba8c97cd31cc5c412033a3ba7e9771a87f5c6b03138d253aa706e551000b6ea325f34d40ce62e209019d1fd2047249e948d449c9069f84ac6aad06154453abec69d44000b6807ad95b7518338ce, 0xa8403d6cd3aa1141e8326ea7749d20adbc3093aa30674958ae81e3550b4fc3aad5a880012d5465b619c3f8b2c4e9a560048114b8951123a060016d25fa8cb6c3380f34d40ea2081aa23386a5145f692a899564b55096f24e, 0x1b75196d86724786f0f620000b6b0d23f17aa906a2a21c222c7008a4cb8780003c07cc1b0d8005b497c6754420d45289d4201eb669d508a0f4193753ba4e9046da5a5b74fd8aab5c509d583aa210022942d51000b6a8a513, 0xb683794fa0989a82d08a0d41e820005b497c07ad9a8cb6c6753aa2942289d07a854192726ea7749c6de18a8841aa8e350fe2c934e205c4a1c242b458043ea88005b497c67514a2750807ad9a7542283d064dd4ee93a41, 0x398207118dcc768e94c080c78000831054c6a746e63b0008e9200c3c74000458e14758e4002db4bf5468282c4b403d6cd460cf5229fae25400f0e6617246c3945e1a10053d202fa2438969162000097c07ad947693282505, 0x53b40c0025f01eb656dd51a0a0b31025aa07510a7a8b398205716354ba968005514b58e55163a1018f14ea9b20a7314c25a00096b1caa2c74b6d2fd51a0a0b007ad918694aa124e57b8f06e086a0898f1e000aa203d61a8f, 0xceb656a10d18986a81800a8cb6c33a5a47e97e8282c60cb895012360c00282d465b619d2d52047e97c07ad909012a81a8b60c53c92d2c5694b6a13060015196d8674b48e51fe3aa0a9744304a091482949274c6ad06e0c2, 0x24cb05778005b454007d465b69ff1da875180f06e5441889b520e184e033b0b83ea74c3a9d9211b6af30d943090a8138000a8cb6c1e00f5b29fd1da9dc2e0f861521516c3b0c9214a4af086d44000b69878db5b751807a4e, 0xaa20f0a1b0e578486a880001f5196de1761ab1d7162b090b255a125aa20013f9505b7518078675b28fd1ca700df4a03da8b20ca306e2874960f177b0e5de0016d0c401eb6437d465b61ef0eac350238aa28ce5de0ad5e913, 0x5b35196d8674b548294306a918751ca3f1884186da4156b4fd3ae284ea0016d5465b619d2d520a508e51fe3a4be03d6cb0619c31281d3a10d4ed778dbc3b48b1ae18aa21215a0c224b8d944306000b6f0c241a8d8a1712a0, 0x9892b1000060cb90ab0d35e0c180030e3969d5511251864515e30600034d782ed34c9d40008b5b603d2f923a0b8e51d2d929e0b144afb5f25fc67a8c4b40012fd465b619d2d23f60c9d68282ca7eb89501232460016d00f, 0xa488f93f8870e0a0983000a8695d2b800516a6c70e3960d8e4002da53638545b0e58248ce5950616b4d3aaf45440a8928c35e0bb55e2ba4d854c86a9459605a93070a489ff1c8005c4afd8217f2a697d781500558397a0e1, 0x61c9d54da8a20ca60e5ac15c85546a2f04ea0016d306516b0c6db0f4eab927f0d32a0b953a80060ca2d871cb4eaa88928c3188af13a8005b4c39832c1396c2f1027554449461abc57431086a94c720596ca57a4cb095983f, 0x4709941588b491480a89535bcb0c3807b508994002da1141f690237a498600b52760c00148a902a2a4400298600b805e8005b441b0f04c5440b86a2fe5486946902d17a9411c249c6c551242875820f41e800a8694128000, 0xa8c0f1328005b438870b0fa06c501e84c3ea380620bd548ac4670d4a28bea8982a528bf17da914cab815f30321c7313630a1161c293520a480440b284c30c191ba4851004c1e8005b4bed7e291a2944d4a2a45d0a6693306, 0x56600089914564af091306000c4972ac2522ba089914564aec912e80008d8aaa6b54c1d4155364b8ba0002da01e97d2e2685b253ea2d2c5034ba9a52fa674c2995314b8002915375220013ab0e5364187129860e0f4a82db, 0x19e21931e1e00097c151cb582a24700e11a6acc61a6b54c2329f26d476b642690dc3540c002da624c1c6da9b516b956130e396555722e860c9ac46075476a142688ac34acc5f10e52e98d6ca805f5894152e8000ac959922, 0x5ca34d875035382f9592b3244af0a226b11822933503000b69893071b6a6d728d3584c38701055662f86190e52e9ad6ca8c1185fd1da63a06134a994fc34be41561ec4b40c002dba8c03d2fd05078b668202c5c4bb69fa5d, 0x4f60b174000a869592b000a9236d3a8004ea99470d4960836d328005b4c38e5b0762436d45ae8582a26818db000b69893071b6a6d72b0e1a740d1b291c72a9815536c3c97281800186ac8911445798e4002da624c1c6da9b, 0x5c2c0d8682a3ed4a93f300476a141607d4f740c0028b4ca928bf87650ea157408a3ecc5281800516995871cb5129d41e5462a01311c88b0eca151d87dc4e2292b2e8054bcd7950334aba0002fa5e4a030c61a22940c002f0, 0x9892b1c8810f61d98524c5c00f985e3900092b0f237476a141f627114a1d693142fe7d96fe285c4c00162e04fcc2c1512053f868871444e38e4000b2166a170f000116a2d2d15009940d242371641cd42d03000c3e81ae0, 0x9ee435406185f78ec006322a0c3d8a52ac720027a503c7340c0023947e3871d29d2a038187b14a558e40023b4ce1a070a39a0600045d03c3c991412371c38e694d4601e969428675bd89d2d000117879320e146ea0a81950, 0x4b53d11cd2047e3854e8e0184a8681e394778eea300fa500af1e086c329c2a262b5314f7172bca849c00024e4ba5115063c000b6a7a25aa408e470a9d1c18e51da3f1853d67b1506287d85e83e5d0a2d702e161a0a81e250, 0x47ac51799f6c40bc89160e1a0be94e28017cae938000a869552a8001c24154ea5a000b692d2705b69211b9500988e69023f1c33d54ecf61c030b1cb143ec2f681a7328893d5c4f7aa02f40054349e93c0007d0e2b0281800, 0x9ec53d7da700009553802a516abe8208c5cd3d80008b4d8954261504ce9f942cf529e2c8452fc47ac50681f6538afc5f12255eabc000e1114929600749ea00026150516b854fae061c9954da3949422c3b17f50a9545908a, 0x29e0b282239a28bed7c88ba268e92028521b3d4678b21140f14e2695c4064fb2b44e00012d28b2a01311ca4a1165fc3b2854762c8452706287d95fae85c0b841527e4f60b1380005161312d2394941d8bf88b4e00a93f255, 0x55c9c4bf90e5beab80015017a968262391178794288a6287da7ae2750499d2527047b3d93a503538a485f17f55ea7c152af0002fc682a1a06000a261a5704827b0004f6bc8154f5000b6945a5a4e0b6ea300f4bf41433ad9, 0x6160f91ecf6286af13510e1a0a294e0be0980005ea704b48ed572db4bf3d01f02c472b88459f54ba7d8442674d037134a9c9ec2fd5a25d0008ec5ea704b45402623949422f0f28550589c452d26287da7aaafc300fa7b2bf, 0x14116caca4fe2f52d5495ec54d6e2bf0e01f94125d000b05721564b4000a804c6042f4004fd17a9692ea391162cc2604c0009745ea704b4a0a9487bae4540262b8c548e52563946d86a950810ec7d44530a498b527aae0, 0x13d172544000b81712e9a920a951cf45c8a88934f5000559382c10813d0002825061cc3eabf55e0031303b5944813baa44989692e82a46abad572770015258aaaa34cbd8172705b0555250e01a6a755700029e5592ba70, 0xa922317b1a62a69ad6e62ec7200089a8959230c8729d57630b170005940a97582ea402303b2c1aa00031303b5949fd3bb0d5ccb0e8225a5b3525578705aa54c23cf54ee0015528b60eb827ab09a895257b02a5d60b9384f5, 0x59144038018520060002da03006000622a1f43800622a1d4340050ba1943686000c4c0ed265505942f71cafe547524462f6a4069535e2e5aa1ccbf951484a256b0671c09371d800a8690921000c72b0572156c7200151d04, 0x61b432a4af655e1c16aadd2a65457f018000b057225a0ecbfa9015405a95a860005958981db1117a9313bd505469ba7e5234ff8e57f63b582b903b17f2a8696902f605a22526a534aca09348d2a122fd4b50c50f4349150e, 0x60e102902570ed4340030d5b2b2984a7fa1a54170b00054225410705b85fc88a574d2100a9af0a1a0016527f4ee2254107058410040520a1a0016530955ec1040040a409dc00626076c45262ca4fe2f53bd500318cc902d9, 0x5dabc09284c34ca8aa2000c4c0ed6527f5c2bb0a82355549328250f5b2b0972b070e091141283113442a20005b587e880005c2540205445d7524d302e5ed43c005201022cc3b28249420132d0e000b2b1363324143581950]
private def c_0_1 : List Nat := [0x2a6c01658890e0a0b1c8005949fc155505c2c270f950608b0844870505540002a4a08b656527f4bac270faed5ca54ca82cb5621c08726c4ba001650810814830f800030b2b1303b62293287040a1ac2586d4407e0a929ae5, 0x112b6563a4204819d6425324a0900024cc4c0ed651505c20a92ee39c7697400626076b293f950098b855f302054c2440afe601480448405049097687005669565a534d654492accc76002822d9aa0b293fb09c3eb9576950, 0xa92ae9511254ba00091ae55461009361a048003132ca076c452601861343687040a8897572ac26080baa4aa20494131cad962b5400c0005949fd84e1f608b083828250621ea8000594c24152e9c4c0ee8702e5f4a917ed50, 0x2a15015c62a614b52a0a36c34b8293b0b618339521244e293c8703c5be9408927100150ea0540000130709064c9510000800fea1686800246c240c61cc628ed2607b0221bd869505b33dd1b024054bb174e0e2a6b715f90e, 0x48091c1e2aa058559852bfa58be97da69a5b5400d2b40340016d01a034002a480f5b7518338e119e9291ca8dc562214626917f540003145ae5406e17f01ea31850009fb5112504c1189c5388005b4a083b2c3a521eeb9081, 0x3ea50d5a01a00003d6cd045869152280048f8a922d7248a0016d00f5b34116dd2719c9314783e058b8aa4e234ff8753cd2148e0027ed440348e40d000098a0b16a519fb5112527150b89c452c0628b5ca817f5b75192fa3a, 0x4d752538b045ae00091ae01002070f285a1a9c5511274f29c40008024c9d13c800246c240d54911491d5fae3580545388005c4bd98482a5d691c0004c9fa06845a39a408fc830e21888dc1eaa42a021922d28c33862a8a69, 0x62849e899f5c34c0d51040554bb57f1a54ba0016d51460600187b034a2b5c0012303187318ad7054b95518240804981dcf747e1ec378b3100c3561a7b0fe2313e2a234a9f00025d246c240c2e9c1cbe9552ec0f690493aa2, 0xa7e970002da5c01f007a5f4d0b64a7d28a8b4b140d2ea694be99d30a654c5340002a14f2a2000c454f29e00001eb656dd275f3861850004ba06008b020773f70d27c00006091b094ba9f0a862d5c20456bb004a20a92083b, 0x5b7518339234beaaa9653aa5b4eea161d614945276184d29a00d6355c98e46a2dec4f4a0001234beb0572156c72001272dbc309069fab55c58a30b8db03cb0d2e2680015116da5f0595191b2b6a6f4d93430e4b80f0432e2, 0x60645089d155b0945685174f80012e8184f8950a80bd022c0920cfd0343111c88bc3c9500027c4ba03f1dad94a894b19a5400003d5f28659237089a4bc760013e1505b751807d050cea1a9423fc474ad3e0005954a007ad9, 0xc7c2157331556a96a7a9f5c5c54d6ae3e000b4156e2ec7c000a263bc7a0e86224f51219c8a2594a044b1d80028987318a3b4981bc8a4f7512ae5278c30cea75280c2c7a0013e23b4981bc8a257c76000a203a18944d5ca4a, 0x9ee95e89a362fec0d6e2aa21ca9156a5155a00120e1cc638fc37ad99ef44d1b303554a9128ad055a4396800058694540b12a8b5246f889554b057223705c19d7f2592a98fc000184ba9531da410f787318a4c0df3de89b03, 0x2a98ec0007bc398c442e1d5ccad561ad99ee03e89a3660643a7aadc2a6b40002544ba0631da4155ab6ea300fa90b670eaad0000612ea54c769043de3e5a0ab561a516255246f8895828dea42594a644956800c398c437ad9, 0x6068d83d8855ccc5583ac39ea12e879534ac940152dc03aa8c0e8005549452faf80540b975e3e000c495654955800156a544ba0630e6314821ed68281625516a4ac15c8ab27b86f498b0e7f2aa1be225762370555217f259, 0x1018793627b504068930115449f8d355400188aad50f00150eaccf5000b6aabaad000b6aaa25d001899375239f895000018c398c52ea5455b8ef1a513c34c0d5663e4769303d885c3ab980ea5a0300016c80fc398c71a513, 0xab2a2d868762fe1fd42875100b2f1f8004948e491b09103564262a224e9e6ad0755965fcbf2dfab20011ca79494a153a07fc4e44d6655a0008e572aa310049942aa20fe22b13ac0ab200134a3d05955c001232a0b8415516, 0xaa8bb5802bea2c060d363fa5787844070544b2d451530e4b7d67151082bb92564059c000928c324eaf320000a2c06091b092a0b84155545da0b0d324203555d1b81154450ca20d11809cf1f87f082c371f800246c251ca4a, 0x24e9b7210000f620690641000b38919505c20a986af0aa98fc00123080c22aa000246c2570308a408ff0e12524d8c55d2bc9ef8cd840002465417082a61355176ace5fcbc0d28814fc9b445927544b38001236125417082a, 0x4ccaa8832fc50e5472300059d9111cb0d4cb55322800a2c0616763fc8648ca82e1054c2434041080c356baed5364941fa8b52e940a9a55c66af15d8bec8800135a3f05f90c002cea2c0631f841c848ff1f800a2c06020e41, 0xa2c0617682c600c0577648596923238d120a21d333000000b0a99515bea23238c210e9cf24000aae8dca18c057892889e470014580c2cec7f90f22927246543225200228e57082a612c0184126602af0a18c2aaeaa144087, 0x526b7d1c95422434c61aa9552003071a634a0a97f1a5000b38a8302600c040008b03587980000a2c06007e17592b1f15ace00048d84d1603054170abe054b3b1fe43c894811c811c8a49f23300c80495452bc57643808800, 0x485918002dc59cb90d284760454160d160309b54011446c8fd5606805d8f92424f546a5b220bec8a0016aa90c88a746e8bf542b58aa644000aa86f8c15499100029c52c4154b00048ebd96a955c7e000d2847c86aaa7a02f, 0x4da9ec44a6f000b39811505c8b068b018584aa72297e2feb7d548005c8b05676455be5517f2fd055914002dc59cb90d2b022a0b071fd160319172506f5cd91b22800a2c1ef24e265498cf25000a2c0632307bc9200025089, 0x60f92800011c8b914003015539140026f59c5405ecfd4724181eaa9000b3a8b018604b057215034a11d549555eca8c89a3fc861a17c2fe2a80b52b26fc56b1d6f2c8c8aa0127a502449bc0006fc8d9140010e46c9bf19870, 0x49e69461aeb53a0a8612fe4a00af268004dab43270004a23115264d00048eaa50d0fe203258b34e4233262a234b55000123612ba53d82ac98000929264e49c80051603192b20b0d5ccc1d61b08a081d92be4b00048c20840, 0xa5c0016d52fa5e0016ae52ca60017c2d82a7948002c9c579440010620aa772800028893f1983a24095545953c9e00154a6f59d4580c64d09abe01502e5d7934002a94df525892cea2d4811ca3fc398c726e4e2898d1502b2, 0x34a35023af65409c069944286a4f172bca6400167516030bad2382a05993d518c3ca092328953a618b949d31000a8f0e631624aa928d2cca74b48752e9eea4699d36a5f4c0002daa694bc0061cc633de96532a5d4c697d30, 0xb38bf17f0e4b7c3aa7b05455575e560001d4aae1e4f795400645a2c06137e4da6590e9a654001525675160301a02682f62abad2384b054a8f27e532278b944aaa20c3817e2484925469a00059c9bf26d204728fea4d31, 0x58299045d495c491d7b2a005c34c15650cae2ce958b20e1961552ec4da4932880053aa4c692704fb960005160309e03823707cbb15527052795c002c1512b3823d16c3ca093da690340aaa4aeb6240b869a644b63030d264, 0xca2b716b94f554a2d8100059d4580c2e6604a2d6ba512a0c48250df490b5c002ce5d80a9735160301d93f26d0ea4516e28046d86a8a86809b45d2424f604b9128a962a195b22302000370678be547958002ce08f9472b289, 0xa2c0632ca854fc22aabb1528651128abb52e99c5f65900152589516119875682c303a95c8a65900006a8b018c4c9083402c5f0bf84602bc3090f19a574ac1d32c000c3c1c83aad5cae002a1a434860032a2e45826972a847, 0x152589516119875682c303a95c3b01d00006aa4b12a2c06141659cb4c557c2c31140b0a9a854ab8772c80050587318b0d035525892a3a2c0612888509aa2d4ba674fd868a98beaaf8d15fabb24596800282035525892a3, 0xc688f54482b1869414e8c2cb6000d2ae45d60ab2cb0d035525892a3a2c0630e63103b9692884d516a5f0d6349ee9b70c14faae54d1bafc57e3409129d5762f94b80034ab92a4aeb054c557c2c311454d422d50e01d564e5a, 0x4e011f2d000ca8b3b22d160300bd75ae405552426af662b94c4504b4868e070289cae1d54ba850f7964001a55c8bac15658c398c40d549624a8e8b018cb20754be5a4a213545e5b05955ca99445ab91d4b8005fc9b4a2114, 0x9e8a4d6f8c3c60a40002ce5cab08152eb34a0b8aaa89582992a4e4d47ea806a1442878b95e65c000b38152eb46a695386514c8555482dfc60a40000d3ca0a4148000ca2b3964ac14c822ea4af65aa0a83852b4f0990001a5, 0xcad40c002a32a79796fade5244385fabbcbe000a890f5ee9cc4565e0014c967516030a40d282c5c993ea4e5d1662cb2ba7351230a98a66478a4000237aae30323a895aa4432e800a64a4151e5c59c11d7b26455552489ae4, 0x5d60ab31000c8ac0aa4e54cb39692395352f9816ae1ea56b2438661001915671a55d60a951d160300b2a4e5952186b2a65ccaea5eabe5846e1ec900d1cbeafd6a875a06a145f8200e8a23300004e6aec4510ea06af94329d, 0x59c11f1fad7a92b932ae635b81d94026dc34453320005beb60aa074c929f731800a2c060342cec9b98b319a505d95728e3f5fc920aa02d5ac9246ee62000b3a8b0185d6b901504d5f198c0064d59d4580c2c14c8134d2af8, 0x517985732eccc4230156644da9f97f2f651295d64a9721a2ca95d134cc1c1818e05aa0856b0210014c967516cc99443917e2fe6954badf5d61d4152824fc1ef32000a64b3b321a55d6b90155495f0b54460754fd99000532, 0x46f53c6ea6147c00140e2a61eb36a6d4ca974469006807e9091f087cc2002a1d4ba960031154ca9800091b09a2c06172b0405412974aec46a53ca9a554fc0017064561b5518154962408528ac35cd98410800c8ac0aa4e54, 0xa408e539d0a47c00091b095ca0a974e0e544b0a8b62124a308382c84ccb1c38d0a001878590754cc9cd250c24c200008b12a9248d7282a612ba7072a258545a85b135038a98781824b9843fa3ea9142a88d4ba9953695d4e, 0x9a9097207e34ab8b1080050342e8bd094a81eea2a80a2b53c00260c7096187950a9208583d4e604c080027e47c94545d4e0000458954962648d84d16030b956102a5d38397d2a247cc3420e41c8449c162aac8e98443acd, 0x454580c50bc674252a553a8a976aad5655b5627ad0fab75718154fae59955baaa4c757415656546a4c8754f00097d526614dac3c3d950c8cc4b328004be9b552085c8d88720d2aa40b90599a5484b881f66100191834041, 0xaa92614f5b208a8b018a0000187a60c70542afd0250cb82a254dc275745f500a02a1800260c70c3ca82c24b152572d5c612c4d4c0dd53a37d552a4aba001722c12ab57000286ab7572aed5e50c00187a60c7054140e2a, 0x54c54132d0124ea9eabd00a0200132e4018649d82abc56aa9c438c2112aa933501001524a91a55c0102aa501a2c0617530d2fc9c493e42c82b011ce485d4002a49525c0102aa516030ba92ba4a61a54719e42c82b0324501, 0x54a694a92a6612ba96130ba0340987307a9c494112bb5b38cd75000abb94280d01000c25529a554c5411b2c2616a6280d0261cc1ea7125044aed6ce33aba001529a55f4a9893aa755540020d57c829851cd02000a94d2afa, 0x10b91982040c3f43945d0e00048d1f0405038a9878116134811fd1124d52d51d4c05553574acda9a00091a655c0c35840800ff43541e1cc629c95161a1193dd732c3a0957c002e554649aaf0002865115dd5d000542a4a36, 0x4728fd842655cac109382a4daba51aaaa05805150800a934580c041a1c48d84ae55840a970ae9c1ca8893a6dc8e9851cacda149cd5e014186a854ea981a0050005160319291fb0824cc355a92761000091b09a2c06325a51, 0x54430b24000246c257130434c9c709800a2c06325123612b9583ac26080aaa4ae9c1cbe9511274db861556474c34280051603048d8481147f578152e9472696afe42059482a6aa14a2c100a2e10014580c64aa1c48d84d20, 0x4e0a2d6fadecaa08960a3ea15574001231009c70f1a5c99428002e10288f800011246c268b0186088fa8750a4a3538256480280500051603010491b09c4d4809026dc2752425242c3c2c8402664e6b956102a0eaba70724a, 0xa7d75150a92b956155c612a1d5dd5d54e8d680041c90a98a1d02a02ba80015549594069e48000c2d86309244b91529a5aba000a854946cbaaae83a222a2c90124a2cc2d702ea001575531a508eaed5390f5554032182f, 0x4a987288d53a8b8c6a5a5d9f1532aacfaaad89156d589eb43d4350160556d5ba540009831c25861eb82a22eaa0200153a35554a7e801505d4c1d4584aa02ba80023529f4056c822a020011a94f4aa54cbfae94aec272cd01, 0xa9cbfc002b79fa54aae2ed2a400172b04ab95255b8004beb8020645cc4ab400022a3ea7800622a3ca18002e046c94890a8100188a8da60000b6a8ca5d0009812a25400145d7fa5453d4552a000a9e98140e2a61f42f19d09, 0x604c127a800099525810002884906083a50f44f0d111606aa8a910f4a019d1b8716049a8a900005a545512e29fb5258100055a97d6fade2a41057fa590440fd87ac04a212d7aaa20546957695200004491d160301042064a, 0x5728da81259a12a1d5facb1be1248750b5a821ca826956e69493aa2a1e0018ab142a142c006362a34240025f5fabf815502000ab52f9242a4c2e7d1200f789a808004761067c2e0c8b98a7d0009eab90d282e5db3e00004c, 0x61648289e2649ec0c3d8680cf4567d25048d43c2497fa1295a8ba51a174468c9a505cbb4248005449ac4551900049c62289a2200143abf1be126858874d2695512e424e1240050155ac2c9024f0d18983d86748c9412fcfa, 0x5c942e7ea5155945c002ad4beb0544cfd1c4b968582ea3343c0051360745680a4f0ce1241f2b9c4c8d92fb09a048e12307bae41faa0516c549a6a09a51a146037ae44ba9667ed1a2a34f29f2605194727d000a0340956a5f, 0xa16380248004998f48a62624043562ac500097c24b09a034095686849e8f49030c5701f52182d5c813425d0b9f400024d0107493c1f0674a13ea87d112284492ca5900097d84d02a1f45cd29544d2a803e88758143c00519, 0x5b648ea94fe9ee0e81e61d5c893971635a933f80004c6049d5824fa000b0b130499ed8692792707cadd628004a944d81a51554c1d520494f98692c8004bf40424b094b33e91da4c58a1f934a3d34a19d7226b49a1d846289, 0xecb7136a802298686f8004be085782655ccb0a7f03f513570bf9f64eaafe808004948e43b07550b3f8004fe4beb9810a514cabc18782a2a0bb2a42c262408aa48dfab89201fe2b49437c0023c5558729653a08f8c696d3b, 0xa02a257225a2fe69578047ab80b965adc4721f43b2694daa00a261a1be0001f87f473404006390429946fb0907e928bfcfe59637c006395c8968d28df1be0006fa8b4be08423a655e00a97ed012a01317a02d4948e67f17f, 0x4dab1532b0e9f54054755c4a055584d1b53c0028782aa2ec12a4ae45444968d8002a01317a517000b957684c34ab9151125a1e001458df09952680b0457eb88109534bf4040028b1be1313a83c042b6e80800c72085328df, 0xe20f91ea37180b14006275b38ac890745a348025248ca030061a4f578ae319ac5000b6ea300f4be93833ad9a8544f0d30329eaa92602cc78938002545028da89b03a2b4612ed1a4c14f172ac2a394754329e4b28ed4794f, 0x5bcb504484a50a999240dd20a8e43aa8a596c25721a5c605515826a5e6b8c5f122054aa2a28005a8b79272be5c0c3c261f6a554f168b044ccbcb15951612a25798e0a3c0016a2de516931272be5c189d62ad30987d968b04, 0x3ec22a9e2d15e4bcca8ac5000b156a2de4989395f2e061f47969d455458acd29545a29a53504a4909085f8854cd478002d45bca2d2624e57cb8187ac5a3cb4ea2e2b224b442523d4853d842a7358a00169e2b5a29392628f, 0x7c49127ac5000b4f15ad15b293a8f114a8a90536cfe29e96823b09058b2c89e4757821c892d29fc0013326d4e6968613099fcb2e7f0000de1da90545000a891fe1a2ac1d886a6da3c0015f24e5bcb5162a3fa3c1d16984c, 0x50d47d430004a8af928aaa5eaaf80028f58aaf8172f457c00162a4e57cb8026549a78b45822f2c56c24a9a895fabd4a884d5a438025a4d57c001272be5c0b6587ac59fc132a4d3c5a2c117960e4ea54d7d2f5a548ed36a80, 0x2a0a182623b57c53d45ad25da694162e454493c20943ab2ae8600c3530a180028b46cc241f2c15c893c17ac5c3450c882ba490438602dfc60b48006264dabc024cf6c3493c9383e5c8bb4d2abe00144d81a360554728eabe, 0x50c0032e2ff47c54800513606a0411adb4be48d5514fa0b8dd4583ec5f3d56082300095140d13606a78a82864a2aa97aaa45cd408a9049573868938c4a228e48a113600b516fae404608c0025446d44d81d15a309768d260, 0x55b9653e0004a944d81d15c4c8db0ed184bb46930023c8a5494327c55b96543000c8a54967021ca989b0d290a049b7324f64f8a253224f57230c15a9d4a03093e000c8a54891840aa809010e1a0554289351c472ae94a8c2, 0x28786a7eae434a0b9769244829b417af5000b716e97e57c0012a5136061327eb004a2aab0d2395483115b8004aeb067ea9e00095140e2646c9ea9f2e5584ae6a3d5c0e0add3aa742489e8002865b203f136452a40843da7c, 0xbd722a814f8a196ce2646c510a1a505744395f25707ec383d841482bf400645502add432d901e9f184e1a5440b8d2aed5ea001432d901f8991b27c5029e94f2b75c86955f55c21cbb55caba244c383daf54f80015caba, 0x50cb6407a7c4a00901530946c54982022a7d5255caba5e850c1761a4c40013e513606a1b1361cc633e67de245b203d1b6452a0add40af55fa93d5c90e514b716eabe17c30d2bcff4c419e95a504d2494d29515e8bb815250, 0x5a49312c8004a88db13024a8150689b03a2b4612ed1a4c154a8b281616c241186f4f54f12ca8fa389400025450cb6407a7c6129401202a4c4b8010840a1cba685257c34b355f127590090001135789d0929120e0b2164000, 0x618975412830fa9800027f96c27c532594ba002a1b324b20028b30b5c0940006220bc178006220b21640002357009000254a2789981824a8145aa954150208d858850dec256187e4a05415bae434a9a4922a455496411800, 0x10d90a60792d7dd07c7c40e98ac558caed8165ca0dc009f2f528600179ed923045f20e794988531a503a1c4668b8fc43d4f50e9122259bc9f0001ff4011893d0000155d114cc795a8d13100096c0928b2ca5c01642f250, 0x4650c10a4288d0bf510a2741b16e365eb5fa002734e58a87f24522b9e53cd102fd000b4a27c8d5eab2107214426ade54a315a40011622256ebd40022841f0aa352b74588c5644a9426b480042e8da7f96400089b22cff2b7, 0xa4d3e400023528cc80012359cbf4002d2464bf59946f4290a2344f944f39a72c913f913115cf29e6881690005facc9692329f28ad10c8a8997ae7c8009e53ce4ddeb85a836734e54413e4002d2464bd55bac841ccc8002d2, 0x5328dd2462b0e243d44a66540308d2aa653200182309584b967f12217e50d4ca6654d90c69874512a64002a05646955311351230f284fe00008d1e1a6594c257204c4fe4814124207d8631da4c5c1411612d90e13ec002da, 0x34cc257204c56b3ec3f244ca9980592894cc381220000467d51e04c5949fc902e0a78b951aaa75069128824400008c2653c46ab816103b3ea1c16ca9929ea3c5f29d1c0a243a913c86a9c002d954e8d4a7ade5778a182309, 0x9fe000119205486991e2445953fd704f55c89fc59e414ec1068024c5e8ac682153054b656e10e0e09b28800059542d1e4fbca93f859cff00069972654cc02c944a661c13f800254c8a54a852a19f600011acaa164815223c, 0x54f454000c0226a2688800544b9323841a200016d5249fe000119205489fd6523c4893fd412420598631da4c5c1410a9ad95961c122000046910902a4478b28d34ff5c13d5512e4a200ec20d20164985332735963083924a, 0x5dd44000023c30b6e8583b5486991ea371a34428c2a25c830184cfb082929701105964400004c3eab616a953a3000011aa4c308dc68a3d5b742c1d9a6a201315ad159f79517588aa069985fd10000b827ab09a2346542a84, 0x512c4070266a300012a0232409103de185b742d521a6a20b928c3101a28d52402a2a6bf16f951a200016d310620000119204881ec886185b60ed521a66133ec20ae0584a29659502a6ac56f8712a25f939a4a1c2bd00f82a, 0x95011aa434cb930c2dba1654e8c2355d6c402651dc56b79448711c099a8c00056a08a9f2b1a3a000a99a65c87d4155185bd46868d1c2a13f58003d4734600023ca61470001a65c81327f53ca340012a0230e2544bf2fc, 0xa8854d7e2b15a8544872bc4e807c38288a563091caa70007d67ab041a25418003d4720f400332046950902440f64430c2dba173e67f816076a90d32e43eb461240d10993fa8d2b5a3ab811aa9929ea3c5f25b54eb3695a5b, 0x48800199023240a927c9a64881ee7f83bc300596dd0b2214412db099f61057003d544a9d30a39a3041728266c8021d442bf0e20f400618490a60a98c35789d06126652404e8c0004a808d521a65458616db101a28d52402a, 0x8eb897031060491176a4c054105756414b63754c28754e92869d10544af061a5b00034c612a2a200001517ec56b7c111555e8a9c0002a538a753329217d89d5a8d3a2e96c0004729eb65552e25da0a974822604bd32d02e, 0x5ca1312d2c14980f9242372fc1c96fe439f6a9c0011357850d502a86055727d8000469518850b5480a97504c1c0ab95aa9c53a30c5f2a65d40017255c1a6a2975000530bb67a8d35c8a9c002540460f4902a4246c267dd0b, 0xfc1f72a8724cd479452485e606e8f8005b406c0d80050b54a8b2e0616c24d2847c4c90d8802d4cd480692890ea551632df501478002895dab94262e44b49301f02f4908dd1c872a3000011a5407a11d8825b240a9153aea, 0x5e547c905245e643a932df038a70bf27349189c8281c0004385f28aa4c0017924c5c80bd60abc0395732aaa8c8650d79800046a7d62adf57c5f8aa01c490bcd1f8dd0e89980e0000f61f92152400008d2a2f2570c3121520, 0x54e0012d83d53eb800c654ca29214383e53e00011a5407a11d8850b4b6481522a75134601529f3eb3d4262f22a408a8062b07c9214f8000469501504762096aae2c25be540bf01c50ea7c00023498b9017ac5582a2c1f29f, 0x498b096facb05e540aa07407cac56a500a489986e8bf540b50002bc4d549b13a9c20b400000234a80f423b104b648152645ca9945322a7c7e1d5812d84b4bcc0026459c11e8b018c3ca093d87b054a157587405e555382df, 0x550b50000234a811d8850b5487d4262ae540b555aa6ba23400000234a8bcd7029f07a11d8850b4b6481522d43ea131572a05ecb555aaeaa2aa243d8b30eaa096a00004695179ae053e0f423b10a1696c902a45c896960e55, 0x469517004762142cfa84c5ed4757562b512ba8000234a811d8850b5493ecfa84c55ca815aac24d7445570004b4b052617ec86b7e7dcfb00008d2a2f35c0a7c1e84762096c902a45a94017225a4980bf21a39ca0ba8600c3, 0xcea3f118dc5088e94ee271163091f8dc000540266395e60016a29f5b78616a00059403d6cd5255cb5000254c3aab800023a84a7c005165fa0f410a5b00008d2d83d240a914faf35c0b51572ea5c896960e552fcb7c1e800, 0x614aa8a78ce5163700000f5b35196da5e548914a7a41c318a01f04819cad0670005b4b8aa4e3501eb656f0dc19d4228a5131bd41d3750619c0017154901eb656dd460cf89c6f0e150e8e92590f0269a46f00001eb796dd46, 0x754180025b5c0c294f80f4be93a942d9a082667de35a0000011a689f60016525f5554ea9da5146ab6f0c03baa54fd342a04d00017029f5949396a521c738c9798dc6049155030a00008d342450009506e0dc00003d6ca5f, 0x1419882a447941e88d14a2a11e8f8d1c3092292000a0cc41368472a74768f800a308f16183d049474002544a34600050649d4a27d899c6b45400254a4f450000239ef44400507c6341c0061ca0e00011a54620c4000023, 0x49eae2900885821d4392d8526920a801b62806c00516aa4b8185b0c0fa1f9521a64e648823d26541498002a45554591d82f4e18dd7030b6187301f07d49ea15332b8a40221608750e4b6149a482a006d8a52600188832064, 0x4cc90d720e00987d425a3949595c0d800aa54597030b61206d32ae6586a24ab01b00145aa92e0616c303ed260fc4900da7da3cae12783e0789180d800aa46968b2e0617498922a06181f43f28561211d5523b4cc0bc1f270, 0x19ea8d2704c61296a980004da8d42382ac3054d7e2481a149c00047554a2d223094b41313ad260000f40da4622044000023aa54597030c616ae12126907c0f0921224a6918000234a954a8b2e0616c258650b5701f83e81b, 0x5494f84d50402d4953fa8212a2bd99d4000150d99b330014967fd25000cca92d25000b6a92d25000cca7cb32000a9088307a4cbcca9e185629569814fa7c00136a3504349c1529b61ca729850f17caf298000538a745f656, 0x53eb6d65639c64c0a7d6286d40025b0590c9502a0d475b2b70b717d6d4da8005436d4da8005412225fd6ca57a8e12556af09f40a8172f45d808aa38002a6a81223024b551c0030908091122000046436a08000c962a5acb6, 0xa90002c5579973632bb5006d48a641a07a811e21c5e7b648c917a1cc171a63d43ac04da80020f41b7aaa0000429236fbe038f122503d739071d707cb6c2b0a30b5f140b5e706488be50f915e10ae13ba805246d54000036a, 0x6d20025b5480b362abccb9b195da5addfaf14010a5864c51e241a0f41b39a72d82aff5f6f005e12d506a3ad95b85b8ba36912c002a1b696d2002c54b5a90a929f50412c05a92a7f4b225c4b00053eb6d65639c64c0a7d628, 0x9735e702cd540f7d241c89bcf6c9180960002592db0a12c00280214b15632bb096be33565ca07be981641c89bcf6c918096001632bb5006d332914c83c0081c4b0960015e6c6576a00da93e09640f1f241a0f4532267722d, 0x96b2da6a4ca95a8d27725b42f36244612890568e73a93540913727f594da44a8590c8941b5333a102be7e2820fcccc000235013f000023a46da8000239f8da40025439c738004ec9da8a92d80042940300d8ab195d84b524, 0x40f1ff05605bc32d656cf344339a72a0c97c0024417c76471ce50244a0b2a568004a87c644000429236fbe038f122503d739071d6c54b666687eb84e17532e63742fbe37c306b330015d25ad794192f9d480091b20e3ad8a, 0x4fea2d7302129f49a7d2d92a637e91adc486afc3808750552c0025ac72c2691800516085870df1be002771c22f0ec6800004a87b277000b5d7a2ee5de42932a5f5e7c008c114ca4bc32f8004cab5d7a2ee5de42984507c7c, 0x5784489283f5dc3401f800492a201f83f000b913588ca9600165309118130fb520608102950004a94aa8c800620b2a85d4b07b4592801b5c0c25212466180f8d283c4989357224309952470519584a2583306000b2a85b10, 0x48453e8102b594696a0cfc504c198827fa334a84606855b52d26a531840fd4482b0005fd5fb0907e54172ac205c9aca19135640fc0017f57eb44382c29fa0fd722692a84896603f000938d2ae4544bd184914054a1d65913, 0x6120f840e4da40b8033a4d4a60fca1a894d6348158004a89443d88c102b2960a490ec930408004a81ef1088c22692400085c82b2b235205c82ccd2a425c40f8898005b33f1882ca34a0ad72309c3eafd8262b5e6b4c15800, 0xe00fc0004ca92b5524800594b898483f540a092127f2ad408aa2490e055415af02aa0015f2cc9f95041e122a8a94c34249000a098827f512b053284c056b083803f000a0921306620b293fad929f3f2a0d02056a8171246, 0x561c16104c5c8a898492757e9430c153c83409688672a294d6651b05600170021a2c060aa82c5a2ba000254cc2b440002324055400242594b881fae00434580c03e07e001652e2612a09213104fe0fcbf9555c8ba12482b, 0x594da52836a6134227e07e056918fb1a55c8718004bebcf6c91922f9d53b8bc500762090e326e594da52836aa113f03f02b48c7d8d2ae407e001213105940fcd2ae8056a6e7d6205c8c24158005949081fae834aa098827f, 0x428ccef45aebb977a5f03f38d402c25765d1786525f6b193aa5aa32c0d58244ce7a5569507a2a40f69e3fda895b6aa795ac4433941f8009fab223e4759074a800565ac10f10fc419fa002df5c09d4000055c15d00001226e, 0xc3d480344be49822557abf0fc085872f200008c1dcbe000059992d997c54cbfa57488b072ca9ea9208a9e2f25e40000b52551693199cad48495e9007297c0002684105eb92568000580f8252e2666001655526653fd99000, 0x5e037c152434acbb31382205cbd01100007e0596cd256649fe805164a0b81862c60e0a094187d07e0000b5254ff461795025b255568a6d13420521282a401c033adc5ba90d29d09a000000b2d9a4acc93faf25b895438282]
private def c_0_2 : List Nat := [0xa6a00295536a5400311535a540012a52fa000012a023a5c37c0025410a21400022a83461372ca6d2085b52659f4c3a840df29f3f17809a4840ac252535d80b97251b61226800545494bb00051802cb657952566408532cfa, 0xb591fef560aa980001181e03c0015e2bb03c078002caa8cb6e80d05c658a31bd3fc72132a580004636c6d8005b697e8282c5958c807ad9a858dd4053a5f34ef1c84ca92b8b146171b78943e0db0015196d867a8a0012a291, 0x780538a7000b1579ed923090780103a2f9ab5e65cba62693a80002323aba0005aebd1772ef214b095d9745e1949632754b54657d8f85609ce678e1da57c569cc75a89736aaa65e745e8c3001f000085244a0f41b1f272a07, 0x5b7518311c10001282c214b5c7c2c1cee2f1629d8ae89d453a143670c722507e0597283648df28a8800ad1ce796538005839d52dac521446522507e058f92e503a1cbe24d106c7f4c46e4ca3a69cd397051c14408be793f7, 0xeab0171a4aa12348a748dbef80e3c48940f20e3ae0f96d632bb1f0463836764ed92b7c4e18ad1263aa0fb701b20fc002541b2364002da1b23640058a3e12e6bccd642f25613df23e00025b545be24d3061c1280d4cf8000, 0x7c7c0001c2355034f800039d3b807adb5b2128bc15a79653800214a300fc1154113409042cbe9f89b51a8dfa6740295535a60b6c91a4e5fb5156a6391b752c2c04a5e6a817dcfa50898d4d2e224207867a7457a92f2188a, 0xd80004b03f0d85ad0a58ab195da4b5f741f816d747c97281d06a6292226a3fe00a809f01f80041a83e5f518428b4b055409e48ce1746d3f91510014e3e00884d5419f80906fd30a674d68052a134000e74ee3e071928255, 0x9cd396c157fafb78036024a0f4444aaae4da25c4d454be48725ea0e8ff0f4fc83f0008890742e3f88380020e4451b507000a3aa2c1e9c23553b8e740d1340031bd1512e00011e3412a002c54b596c9fd6509512e1642f259, 0x6d2da90726d478bc81ed3e042838005089f88380005e96c1653058caec25d2ea8312e00283d1112aab93689a9f811e93953c30999240d112e0010a607b152daefd8caf12581fcb5aed7dd07e05b5d1f25ca07be2836c3491, 0xfc5568b30b5c0dc0002820b0d4db38000e6a0d98aaf57e1f810b0e6a600044887a16cc40021497c83a832594f816034282c3ccc42c000a86cc5988005949fd3e5475b2b703827c00008f19a7c000b6ea0d474aa9640026e, 0x57643a068004baa09e00004c08cec65764282c0593b1a0f4444aaae4da26a7e04746a694c802a6fabf0d1bb100017a5b0594c1632bb58a4bb481b3ba6134ec4003a64db418aaa8b74c001b8311548a2d2662174c0028328b, 0x5244420fcad81b3aa912740e14af21a39184a48004be21d4543861e4cf90d1c8c3a440012a522a2a002aba3717f3a80004ac5107c000736e107e8c51d548dc0002df5bcdc206a8b498a483f0c24721072a4f85c107c002bc, 0x8f4cca9e1855b40068d2aa6b4c01e9f012e0016d9a54908dc388b24d6dc206aada0cab40026b97d03556a8b2aa49c1201b5c948026aad001504bf9534ac95d5684961d405568004daa48a9c0d0009b65f2de5be03e8ea8b, 0x7e001198b0164cc12000049ca7d426351b73ecf80005a95154fe37135461885284749030f2855f78a51c89a00003d276375bd4a27de3510c1c4592ef1340013058caed2d82c85e12eec5e0507a22255574be4da26a7e0df, 0xbe283d06ce69cb77ebc4b696b1f103d86b055febede04c08514347fbee98b055ea9e48ce1746d9227f22a2005a56b81f89753e03ea32db59493aa2ad45b215c32aae97c268f86392f0569200dc0349a522cee39c539e196b, 0x40f61ac157fafb7813021450d1fefba62c157aa7923385d1b6489fc8a8801695ae01f5196daca5fb5156c8570caaba5f09a3e025c4b240a515218509700003d6c95a2f13b8e714e7865ac4b80086d81ec558caed25b02cb9, 0x53aa707db300012fa1b607b15632bb496c0b2e6f8a0f41b39a72ddfaf12da5ac7c40f61ac157fafb7813009607a16010ae6a4d41ca982c12a9229f0d148a0021b607b15632bb496c0b2e6f8a0f41b39a72ddfaf12da5ac7c, 0x2b49b46f847a4ef0e99953058a714eb302c94007b35767d4a829166a6ab16910520012f936af37628d423d44054c270c1535f8a8d240d052ca745f5220008d5b804705454d7e2a350e3414e29d17cec4002d4a7eb89b8000, 0xd8975b385800025e1b607b15632bb496c0b2e6f8a0f41b39a72ddfaf12da5ac7c40f61ac157fafb7813021450d1fefba62c157aa792338db246171fc8a96b922d189dc7382906c0b0148004be0bc16500507a222567e178, 0x97c4425696600017a5b0594c01b12ebc062387945a4ca400f71096400141d575110d80004bc36c0f62ac657692d8165cdf141e836734e5bbf5e25b4b58f881ec3582aff5f6f02600a416283aaea221480005e96c1653058a, 0x8cf13e406ae264580b210edf5719a3132002aba37180d5c002734cc4486124a67c000b24be0bd2d82ca604baf030f52074c0bd3b30655c9740031097c1a024a8b9f89657926d55c0025f166092124004ad0921240026d, 0xc26200fb2c25caa8b242b30001d160d49114accd30d35ecacc002c1a92acc5f515576a9887d3c5aab24092b3000af15190f054afd75ab35c0c1559800ca030c602a854a0a9528004854805936700189d0a19055a26728099, 0x1a64154e26617c2c93da42aaeacc26150560acc000c3c60f0c001a64e05597da4a1a6f00004ad47e2caabe2720aa7328367a0f4456db7d566b8322ba60012b5b3e271641d2abb57566131512c11a6c2576b7d00189f282b3, 0xc6c95656e275c0df7218c06aea95502a83ec21c1501fa2ec146000004607c0f80034c34d542a50012f936cad83ed9e83d115b611e7e292c4f94152a3f164e993a27b5660a95327b0012fa8c26d05ef0145c1fc6ef0d1f9a6, 0x97d07d36ae4544cf84c8c01320025f41f4db2b5b3d07a22b6c23cfc524301242370e2300004be4db2b60fb67a0f4456d8479f8a4b13905ca0a713d8be4e8301d36452a4a413caa6612ba4600000554f2af65454c0005f2bc, 0xc0b2e6f8a0f41b39a72ddfaf12da5ac7c40f61ac157fafb7813021450d1fefba62c157aa7923385d1b6489fc8a8801695ae07e25c291644bb41c4aa6d5254754583d3846a8b31b59dc73a0909934a61823bdb33a0fc001f6, 0x46e8fd510b209952539aa021e9ec0029c4cc2fb1b2bb4f600124aa25c8c24932cb4920001253c4f28d53c8004a99393c80033a609ed96400011cce9827fa264001a530c11ded99d12e002b05620a40021b607b15632bb496, 0xa3aa2c1e9c235507cb34ee39c77e0930912eb90260992c837d1aa79a660ab30500546b2695249a6a4384b800526a4b1ba6d498a2d2497e4f6928a88c347ea882654958584d702eb054bdf2f51aaae9240017e4f6928828c3, 0xc0b2e6f8a0f41b39a72ddfaf12da5ac7c40f61ac157fafb7813021450d1fefba62c157aa7923385d1b6489fc8a8801695ae12e16122d079dc738efd1112b3f0bc15a4da11de595312e0025f260401632bb25da0f4444aa6d, 0x53e03d2fd465b648d272fda8ab504d1f05b215c32a5a3ae7686e4fc5f6650128964814a2a430a04a00007ad92b45e14fa5f246969270dc5a93b8e714e3bef25fd16b2e4095ab025001888128250000fe1b607b15632bb496, 0xafb781300250d8b281f8250001612e83f0000fe1b60796d632bb58abbf5e25ac9641f8165ca0d9cb1f103d86b055febede001614ab2566acf5b10a2868ff82af556ebee989694f24670ba36c913f915100455be36ba5f097, 0x96b2e10614e00158105a038f826400574af32e04b80045a866418960000f41205260c1600025061211d739a50a400235c2c3f40fc0043604a09400607b152daefd8caf125a5ad7641f8163e4b940f7c506d869cd396c157f, 0x9712d6b2d608f9236fcc92b07612515a5464866d3ca49d36a1055aab58592f74782e4842519dabf52061f83f2c8001169d74567e64d9da0010b613a2b3ae00226c8b3f45c80023244f22e2683f3fa8b510c4e9e68a8b2000, 0x3b477d094a44632552dcf348a8cd1242c8d7130fc9df0010ba36a4048a000efa1e8f50e9201df000902291fd94324120000c047ea482400011e21c1724637d90dc958f4804ef800464866f74a48f0848b91da0000944c94e, 0x944b9648ea264a74b5acb582c24a2b4b69ed45a9b556b0efa284bb22e2683f4c08aa79a2b4429ecef800915132f5a7b00113a461fd4c000119231bec86e4aa5b8f50ea4e4f38b47f110c4c4ba0001289713328a3ac83, 0x504a0d57b314f8002b003d3706a8de1ce566b4a07ae7000950f12d2000950f3ab30018882805000110a18a86b16a9800565ac1636c958e50ca1800591b20a180048b04b1341fc9c9e780910c264f68ad3000084d198b925d, 0xc441582b0004f9459282e00a4c41832c65169303f03e4849f00027f6621f8e32825b2b18382c6000c4573a8b042c393e4faa0290d98b0654811d2d1a50fe9d93e000ac073959ad20445b4b995a78ecc4003112aa9f010b0e, 0xb687a8f50009f25f08f5ce0858fac360cb9983a0e08e8f02633111e000d282c54593d98800a30cc545b1f0009f25f0640ac9402931060cab84783e516cc447800a409fd21367c3cb184c08f63e23c002855082bd63000, 0x34ac394dcfaa0345e9182ac40a1cf71e91bb0312689505853d2a99f000bed7e19f12a00100565ac1656ca4398a685d534450a023c125070d8b9e88895042c7d61d3e2da5ccad0f51c83e9c408f000b687d0fa000b68720e4, 0x5c8132a4ac25401c0682de4905453e8004a89f53e800a2d5497030b4da9f49251e49eae13e800a307192caf24da7b80019f0b067c0050b042b0d73307a4c54ccd99f6207a42919f00141868a3c4901b30c1e900008693153, 0x11e00012a5d8eb22e26a404c00fe41cb896b5812da2b9377ae2da0011f0c4cfd1839cacd6931f5ce0928b2500a49f17030997c0f8f727d304660c9bf911e00136a7d2489f40030c6169314583e47a1f5332850489fe8127d, 0x3f480198c6d8b68b98380041484a3d3310010e90521abfb2021f1f960e000cfa3184d19983c3a41486afec399007e4cf8003fe7ea1cc7a434c1c0048a9bd1310dc7a8747f0cf8008ea09645c4d07e9012e88f9e488515a7b, 0x8591ad121f9898e980023145f3b5be80084d22705cf345c8924544c3f267c0002512f1d64189996b2e10208f33ed5918ced4371ea1d03f4593312da404433cc4780004a25e3ac8384d19983ced92a86d00c7a6ac001839ff, 0x4b09a3330792a804fcb318db1eb04a1e78e00012d83465289e18008f50e8febc00010ee3dc8304a84914245be130ccfba643277c0002512e264a71648ea77ec188f4248a122ba68d10a12008f000094cfa316fa8b24acf3, 0x87e9e9e580045332a7822a79200012bc9b15790a747b876f01092283be915131df0000944cc7529d20e3dc3b3bef01053c9be0f24004759068284c825786f1d18ced92af250c60479200117a2c99d1ad0f2018f4f2400483, 0xc200279cf287c96d0bbfd0012564da2b7f40010fa3499277c0002511e77e3e48d2c962a5b5dfb195e26ade496b2e0a7576432ea6fcc7b87709af03c0afa89ebfcddb02f25e5a2a9e68921fc8148023c003c09e5261121f8, 0x45512800097bc90ede01f84489ea1fc550000944cd8394514c004929cb2363e0254648661b099b072d65c4a4415149024c197e89e2900087730de02278a40004bcd586c000b995a755048002b339c608cc3da81800311061, 0x8a76284bde497128a2945542316a174813f523c002254493ce2d0008f50e8fd4550008a655cc94691480048d04b14a29c4ab1425ef24a24532ae64a34894002494e591f23412c268a625ef24558773ce793c03f089e254dd, 0x494592827f5c0c31942825061f6488001302ac48b28650003110530a600243446781118000258f923672c4a91e8c90cc3613360e5acb894882908cc18f50e90249190cf03014468940023d172943119e049100009613466, 0xa5626c49b2a654000364be2ab07d36d180926f159c7a50a99c601a532d27026302822c24ddbf63309e72a09b16424d952790009d1722a2ab430e4e0009225568c0530c21593fb2850587a901661121fa08c9600014c30856, 0x6a69e40028ba820867d30e4db3f293523a606968dabb97e00145d414ff454365309f8ca8002b339d462488530c215a3d1553546f24b06c97c1260fa79650a11318c055aca91c905ca12707f8f168a9e40029d5383a24e000, 0x45685e4dc47bd730c0047a04b0e81fc6612c77e418564f73b64aa5b0c37ae794988ae75d108539229e685858042b0d735262a67a54dcfaa46a1d5f8dd5392707f8f168b30c004910a61842b5184f208945b2a6512fc36282, 0x8811e812c3a07f19a230969c677e418569868c6764ed92a96c309fc9e52622bc4c3ae88429c914f342c2c021586b9a931533d2a6e7d52350eafc6ea9c9383fc78b454f200260a04781102230258cd38e3d43a07e77e6dcc3, 0xc324429856a1616010ac35cd498a99e95373ea91a8757e3754e49c1fe3c5a29e9001772e8c9d00127e2f45f0017364c49d8bb750fc5d68c17622f0008bb17a2e8008bd17cffc5e0017364c49800174ae7c98001305023c0, 0x81a54cbf0715169988810595a928b30002cc0f542a744cf89c600c334aa881e8008226ee079d878af10b79eb76f040e01d8000950f59eb00008c8532a0007a68c06192214c2b02161c08945b2a97eca0362af112a0957800, 0x23630313aad220e9dab91b00147c88547516554125164feb818630b6121f542a6620aa24bf62b5be1c08800097c9b4b30472205fca7a5748896b2c84d5d44400026da3f2f94928b2fc1c48826695a415251100009b68fcbe, 0x2361b98f05d00008c8591b0007a68c2af92325836049a0f445023c08813242b3aa2e2ca8b39d83ca46e07e452a46c4ddbb676a5f81cb680720025f1e9922abcaac1f4db460248610a6158fb1e507b03d941b1377455423b6, 0xb1963e4b5070d94465f0494db07e0929207255c2e8330880a1ed1820da37c2382a28b4cd7e2c551f400a8950a5492151d351a02f94e8030008d4c106d000d8db016f0880002203381e0cc00507a225c59506d2ced7daf05d, 0x9c677e334c14172d65c20488c259fd1fc86320de027988e00d0bcec00600105cb5970811e043b8813262345f8632763347a8740fcef856b20018ebc4700685ee9ced4b713029c910c33c9109e9a3073959aaf5ce554d51bc, 0x7c1295f844000b652b95857cd88bc84400146024ab339c0e4aad164a0149703094fa608cc3da0720025f43a4daa48143da30461836847054514cb2fc58a546a22c76126edfb039000568aea5700c0021d47a04a0fc47c4a, 0x4903414e29d1fe3c5a086d5e42d0ab8e37200cc002e72ab632c791b68ed289893257838c000231682d0002da1682d0002da1c61b4002b339d4628b2500a4b8184a7d304661ed05d0018882704e00117c221576c0d88b6363, 0xe0a083680009c1f95f85d000a913688909c000428470a469440a760880028c2f28194501c80039cacdd55180c31e812c3a07f198ef8967f47f0ebc5f90615a5f0490660181c84409c174aaa6d83ea4a0604746a0a97e151, 0x66340a5a9c53af687f8f104c315a0826000acce747a04b0e81fa213bf20dd5033073408220b4a2c941703093761f986246392694ca9a37ee0cc00085a310e8aaad1498568ae86d0e65c0159f63caf5c5a0005b29fd6e05d, 0x3550320904746aa48152fc04c545240260000963d43a07f1984b48d8d423e71a0b8621628c1554dabc8de1df7f47f260cb59708102b4835676425f22b4673b276c5789800c309ce354b9d10c7b011032094d68a011d1aa92, 0x168315fe1f63cab0611bf90ea7ad613fb2a0070c9026000694cb2e47eefe42619c584fec381e158a3140054365e2d0000588751e81283f8cc25a46c6a11f38cefbfa3f8ff515c57416802189ce5674625f1553789b60faf2, 0x7f423cefce304c0023d0258740fc2c5180932fa3309691b1a847cc19c682cefab396b2e241bfa0ac7f1fea2b4673b276c5789932430a004430c4e7026049459280524ff481703093760f9861ee6ce7253ea853046604c0ab, 0x4b1ea1d02686c4c4994758de23c4ccc196b2e10248688d8081300004b19a3e48dbf71bc47c4a26400012c368f50e81fc5540309a1c0e38ea8b646931000fea4da324568853d8e30011e812c3a07e09a2aa0184c25a46c6a, 0x5a558159c75a312f8fe16686316ce72e7a2c940292e06120f8f727d304660c9bf92ce000fe2008b68ad10c4c2cc002b456a2ba00012c6b8cd0d9e1a314593b50dc86c085600044d85c8b0ab80026358ca5800ac158498800, 0x2d8000b646f8d48b4b600004b0d847c4a8eb20d051572cf22e36a2c2d8001009fa1c70e0b380004b0dab014baca09a3346b8f04ca3ac6f90638c4789941455cac2609b7292c1d66acf5a0aed6dadc96d159679164c800058, 0x432f961ae6a4c54c162554912fc689320000941313243c8763e4839b11d44b82600009812c362645b12e9868eb1f246a1c26400012a5d8de23e29c4a78e6180002586c5b2161724648c646c6a92b1d5009f9906cc636e09, 0x7f2f5c6d4586c40045b8ae8acb900087455d0515700120e378252e47fe26c3a462861054952b07e4ac0008b715d18a2b2e51acb90008de0952ebc73380018fc314010ea19a0a30c0001313204c000995180452fc99000, 0x2b1236c1d7630cf0e5148b89a0fd16c6f2c8560001648945900058ab16618000258eb1be41899970618abd838a6f0ced2199171365203f2ce27071deb1263a8ebb6d1e4560004838de094ce158858fe8ab9723f86c598957, 0x3c50c5f8cf4e990d25d2b1141d56024ac6c562c50979ad0daf247a8746c65e83f8df20cec21942f234abbfa2e6acce8a003f9799fec4c00c885e515800109a331fa3b00023d0258740fec558c97b5d8efc5291a6c400025, 0x5b226aa28251eb5823a8992da5cc7d15700c802188e40003900338800c0017ed486147840002601eb65652fda4226a7e0dfa67402955355a8bed4fa5f246969270dc3e15156dcbe04b460250dba97520263b154098d4d121, 0x33c70cf6be24880025acb83686c400026a50094720973637923d0e40000944bc36363790d880004a0fc131f01655156dd4612f358d8bfa3f8ff432a331607a4d88000b4874503343d200246c751c920c720008d52341300f, 0x9e73c8d11c83e4f8cac00004b2363525584d1992eb56339156f24754aa00235026a8a7c04d1583c34a0592394caa7e7dad401eb667e2fb4be48d2d24e1b8bf4128e489b0e918a189d93b61b09996b2e0d898e3b89112a800, 0x952a958b156304bc36aed7922947a87520cec2192b00012adaebd1772ef026a8a7c04d1583c34a0592394caa7e7dad401eb667e2fb4be48d2d24e1b8bf412d83bc32d65c1b1944f0cc71dc91713674a4407f3ad16a2b, 0xa8b2f9b83004734494397f594bf690825bd16baee5de4bb582c1de1944f0e45c4d9480fd16c6f906590b6a0a3705ccde3c14c000012d8ab1825e1b576bc914a3d43a9067610ca5d000b6d2facaa520f81da3ba26aa981a55, 0x4ee4972325304400145ac3a303900002504ca7c07a5f246b297ed21134b652d1584bc7853048d4f225ef247a874760720260015823a9731f46f2418f52da6e1c22790000984d1584aab5007ad99f8bed4fa5f246969270dc, 0x4a74241c800a2c941703093761f986246392694ca9a37ee980000225954a4ac0001c80897350402d495993064780869330e9f469680a5a4ec90c3f8220003928c02210b412a0aca042995874fa5e0bb28082a05d45d722a2, 0xd86f0d52d160d0313d800467412a0a5fa04a91302b339c6f0d54124ee0021d47a04a0fd10a404660980b3320b1461795024c06f0d50390660cc0051810a0e53fd024c055440ad1a40930b9ad90da1cd412420e019d6ea43, 0xb200882c0858f50ea6083f3b0810efc832aefe9002013f90c6233fd4f88cd15cd60073b276c4c01088419c500060021d0258f40fd198260674513bb104989ec122ca60d88530520a04a3c1980016620521246058a3c00155, 0x436a3cfc4408768aa7956e960886b620c980a3c0047a91686e3322c91d1c64ba0c45531279a2151e000111580b02150f27c86c0cc000250111d61b0080000950f21d8f93623a89701000012c6a91a098ac08f9c682e5c4b5, 0x4b2363508f9c682c01808906670aba1e4140ccb64788491765bc318671ad478e32cc00c0047a43d1fe3c48b43919918a2c9db3b236a1b41521a6aca9ac2822b1d66acea3e5c4b4b168a94356e961652b659551e0023d48b, 0x3b025800003462e9a4ac8140223c00468851287010330011d6378990068a2c1c533b40980002504c56001de8b5c976ee583bbd786514b5970f0e45c4d9480fd168968df20cb396411e828ed4c11c65990244600600013158, 0x63e7847d0f500c0180000f5b2b297ed215b697d99a793c25b000566ace59c005682bb332b6d71ade598000038d48491402584d198198e344ce98ab80085d204ec0e300000d1402586d1e21c4758de8481303374c23e17481, 0x4ee930b600000684a1720045091664896ae6096b014b13253a189662ce018111585ce9f012006000095004319712d65f0062641602b0615cf460122500929fc1f52048587856898168018004beac003ea289a5b25b0b996d, 0xa669994e29da0189e9553517ca8c262a26ae2c8580a06fc568000222b01628c085088acce716c2aa6f0d527b1020e6063aa4994828115a0da1cd2106748695929951c6c0e4000222b016042d184a09803f50248c9097902c, 0xa49413fd205c0c24dd83e6187b9b39c94faa14c119818aff0fb1e558308dfc8753d6b09fd950038648628000724c82c51809273959cbe2aa6f0d52d183ebca0641208e8d68429234a6581536a5f8da4d19514dc9206f8d0, 0x18aa7ea32db5949397ed455a94844d1f0c721942d16c9f6dc29fd48540078a1937284d50030000ca569800b03d25b000150a8cb6c33a5fc294a00d505c658e6aba8bc6f3d8ad0000732fa649320b1461599ce09256812516, 0x9c20e462cbe53f5196daca49cbf6a2ad4a42268f86390ca168b64fb6e14fea42a003c50c9b9426a80e4001570071a90909645009447a3174d1ae4acec9db0ba40a453f915dfea0000d62a5b58c12f35af314eaed3841ccbe, 0x6667c030000068a012c6a42401913475992916c521f29d384030002ae00e3521245025ab982500d1a21403f480fe8fe3fd2e48cd15cc99d80e6b014b13253a521662ce018004284011a01fa3348162a5b0979ad798a74a4, 0x9451be5acb87877eefcca4bf084100c74010000018254500180446f9068490f4368f10e01303374d1b6171fa00c00001a2804a01a41a268eb326c521f971385d480600000d1402512c01af702643362a334a28a51bd090e3, 0xd0c621a00010002f11f700c0001280300d1f246808b152daefd8caf025e1b4b59715daf2219bf314a132278df12a47ba99253761dde07975f6bfd814553cd1248187e7600180000d236d75e8bb977a3e00304b60cb25e1, 0xbd48d2638394493225620511e0021d4554f5762e9dd6ba80e40058caed62a5a89786d2e2f25f901113d0cc268cd1562902604c00001a274337b812c664052051219f8b60ccfca108d80980046684c7ec1280000625ef258a, 0x86085103cd29ab276bccb918b0ea2aa7abb174eeb5d42ae002182141331fe3c20d445152171ff18a00001c3042880819c8146425a7345444a7fcfccf3bfb2284c80041a89305cf312c002c657601362914cb79953c2f4c9d, 0x8a93ca2ca33ba7206175d44047f2eb5dbbb3768b200000623ef7026b195dac54b5bbf5e25b43788579af02198615f6c4957aff62113d879cb608b20008f50e8ff1570000984795711e0000195700c8022195700009804d8a, 0x9e17a64ede0bd48c11a57d41a89e63d7f8f481d0ca0286b626f5d88bb761eed582bb3144b65d6ba823c005d3baf754b600096e598fb9660015963e96600000c47dee04c026c51643ef2761821440f3561ed79c152e506d40, 0x2e4002b04762e40000182601362847a1e439792bc96497298a344284047fa3fc7886182906cd2a811524ec593ff7cae9ddbba976aeb5d911e00104de32c800001826b195dac54b5bbf5e004cb611f7b8b222996f32805966, 0xafb5fcc9443401798d557995485a6e58104c0000188f89e01813192886802f3157b152d66b5f19532e4d1df944e6a80019c42f1e21c1fb34600244c4b3f66700000300c87af21822c8648005748850cd001820010dcb91f7, 0x5949fc2b09839c7380054364073800157354894e48009030fcff1aa00000c1343c01001a5b58aaf378e5c982866814ff4c58d08370699c324002c54b596d1121a20411e00001d8caed62a5addfaf12d81308f89e5c8035e0, 0x98d37cf513c448ea0f4b912163c1eb4b53b84f0002da1e03c0004cf964814f480084968a3247c8787dcf28005b4408810000445602c51810a738ed282c42d4d261ce001480e7282c3c7680045d5941413fcb511a738e7000, 0x2787f100c2e3d30ea2fcca9a2408be22691a7a87615e866e287813c0017be3e1f73d40021742845e7a4004d840a85e33c27be57d2764ed3db2a50eab42a18512f80f5b2b78a7d2ca5a1323d46d4588be78cd12045f1131e5, 0x356f9c9e0002a185007d525b25689e635c3b8cb1693c000542a32db0ce2c91fa39c74219778712784f00044b8717d0a812301f8ad6084c1c4312a32db5b38516f06fc742195b551090ad0614d843a8150bca98cf09e7696b, 0x35a749f0a5d00064cf11b87ca7e8001320b14625f1eaa82966a395507cb10f58000065ae4451897c9b60faf23dc5f0af1c735aec0f50004a8748b580097ca7d2f92349cbf56a09a27896a7dd3f5ec372a418e33c60cda1c3, 0xac184285180927aced0242aab453041f52411d1a82a5f8545240d0538a74788ff1cad049e0004a8981300004c0026571a14ba980001c73e29752e800ac15950f9a138e7c4fd43c4bb7364c45e8bb74cfd9f88c098000187, 0xc24648005869aa25c9e000007632bb58a04d0f0b300601023cc95e4be331a5c9c99a27391493c04c000018263253621e5e42af62a5a808be32e6fca273473b66320c9b872668c8200d10d0021111f174b300997c4f099058, 0x96c64b0642a4c10e25e478bc080819d7d8db836bfd829b285a6ea7743e8d26393c0008ba20b079e68953b80085513d07a6000000ec54d5af32e61b5e304d2d93143088283e1c4784040ce36a324391eb058969e68ba2648a, 0x3c2ace7716b7a69e40000301257ac65762f0098738fe4f29e4001731f4e393c8005b43f87f0005b439c73800af3791d4ce297b3851399200000e1b4d5af378c9e0063044f00000386d356bcde327809ac6576b152d6efd78, 0xaec0253c9320b0ace7716b4f89b547852378708d6c1b4f200001826b195d80498733067603a8f00000c1358caec0249f27b274e953e0000464e89d0000464b13d8000464f89f00000609ac657601203c4d2d92f0578b9a79, 0x87e0140046300a010ff804001792218269a93566b28f86110503de63ff15d0bc663b115640b3145067e3428f00000e6acd6bc809804157be28a0d1ced95285103a7c9a2a3c0027c5908bd3e0008d07a4ff27c00000c1358c, 0x8f4895228008f601e315d33f001c0042a8f6f011421248b7c11344140e67d0bb7d4593ce1646b4487e64500700000e154638771262020700974eea5d600b09a1600742e77d2dcf2467205011fcbb376eed0040000e4ffa25, 0x45d22911800008af803c2a55e85c02cca90487de044145081e2846b4f57f21f80500118802a5b8a11662c22300a0000180785574eea1f8bad20922a02bb176557dda42f3b62bddb3f90e8f4a1257c00244c6641eabc00481, 0xc190a930207ae7106244d4c25276405dbbfa7fe25a2bc1e80920610bb55c2eccf02d8882285d4bac5b00000304d62a5a809af37926b4d53249e5479f793b0a802007418afa310054052063d24544d169142129e7140199f9, 0xc1a8b8ce2c748000279ac42ae72513a289ccb1c0021e43b341620003549e84bcd59ac8753d000354b213d2069aa9e8001aa5905913d000b1488e5c58caec5b13c80b4530c220a0748000001d8a9712e502df1bc609804cb6, 0xb0d2e6f8de304d632bb4b5bbf5e25b60c8549821c4bc8f178101033afb1b706d7fb053650b4dd4ee87d1a4c74c000001a40b1488e5c5e300c608c100000762911cb89737c6f182696c900b916600c9e93ca1f867830ff468, 0xaed62a5addfaf12d8b916600c022f021f11f5f4e757fbc72e619df14007fa3460d33883d145899696213e5878d360911c8e0100022ec603f088c00026b1488e5c5e3480609302794c52f21820f30400001982b1488e5c240, 0x732d65b58caed77ebc5e0afb5fc9e5f44617d4b33c92d80004780827809ac6576b152d6efd7896d5e4b62290177a6f6de046089abed7f2cd0a10b4298d27f405800b0336cb30000104f21844140e23c000032786081358c, 0x9a90c220cd240e865989d82e4002c54b832425ef202643e77e5596c00000c0413c04d6284780bbc935af8cb932487e654f0bd289a3d2022d90a92daaf42e02c000030177901308fb157c65c99243f7a51347a4040266a49d, 0x27809ac54b501202c4bcb8bc9358c916c066a3e4e80400eaf90646200a80a36c688f49151445a9e7141171f991402c000080165b220897bc84f0130092e48664ec661c70981983945067c198000104f2c54332e45c800026]
private def c_0_3 : List Nat := [0xbc685109a069a95e4c942a86b2766b5e043f5f6f4dec9595fd132304057cc1c9668cef250bc56928f000200000602c0413c04d62a5a80912f2e0b65e49ac64a18441424cc61d2023b086547c9d00801403a0c00800001808, 0x2d64f93d93a74a0980000300e03c4d2d92f0578b980b3c25ad59cee7a602c0000300e39c7f0fa71c02c004388f07ec0480000801ca5808000012b0007000012b280500000ec54b601377ec657896b5d81313c01002c0208f, 0x4a0c243f2464846941f2e44987d81580b00001c0180b0445602c4ee5665acde1ad38506c1300000601c059320b05ad59cee04c148de1ad38506c0580000601c059320b009936cee5665acc399833b01c1300000601e772b3, 0x7cd4600345d8489206829c53b9585f2c5546528263b46b50248d94520e735cc90700001e772b3330675f313c000738122ca3b44c82c05255c38c004da2bb5c6b6d6f11e002f14988bb74c19800016088ac058a3021422026, 0x83e4f8bc1e11fc3e9c311b00001cb99764ae4f80000700601a1200b8be7ee301ce1c6555369c23792f90119c4651742c050a30ace7741f95abc8ed13c08e8d46f9a5314680155337ccbf280028a554d48395181a46c00003, 0x2364c87229fa8cb6d272fda8ab50f86390b41546e25c28b4a13495a3c3521b812103caf49b92d69c46c000b2140248a294500000d010556585140000300e01a1200b8be7ee300e339d2f9141553787088d80f5b75144d2d9, 0x6ee20c37079738ed0660346800d0006220680d00025410620c000231702de5a8b7000b685b8b70000200280700800caba280135cc034242cf1d50a80b8be0cd011fb8c088e5047b4096566bccdb2868d4308f30c73a5f0e3, 0x680000200300e03d6caca5fb4844d4fc1bf4ce8052aa6a9394fe391b8b517d98e3827c2a2adb4bf2fa3ac3000d090f08dba9752179b0256707d31a9a242ac867a74578af4a024bc861d45889c114929719046e43bc6b8b7, 0x54407d84d596af0848854a57e07c0000300801d122288eb0c0d1a11988812604d7338a7c07aca49cbf6a2d211347c16ce3927c5b67e0dfa6740295535069462944fb1ea3e85923947e3871d551496218faaef56804c61392, 0x3dd17d3e96b30e660c9c0416200099058a301265f01f048941b383e03e000020072641628c049566b4a5f1553786e136c1f180bc9b3aad34a659f219846a37c155335f94006852a538a769ae5617d4e55e2a3a71914262e4, 0x8eb0c0d1cc4409656ca28630d35c04cbe0684c82c5185a4acc0fa66162554de1b84db07c5b84746b49c152925f8544682480680000380433064df20b700000c0380426416159ad2a312f8035161c6149282e08c0c241f1fb, 0x71d61800697455cd52284228908dca9347311025959af65143186068088ac1ce0b11828c085088b49599fb8be5ac5c2506121f92324234a0f97224c3ec0ac1a00000e010019bc3706b60c0b800000c0280700884512228, 0xb2d661532a3408820000445602c51810a33040d20c429302202b57e1cc778000445602c51810a33040d20c42930223090fcb90159f61ae000ac0220b011042d184a0c243f2464846941f2e44987d8158cc00001402007, 0x1ae3bc4494a48419ca500000e00c111580b1460428cc10348310a4c030b80d28d72aa94e8d90449b3d67c1bc4feacc449105041c16cd042e7408682872378add73d435e5280015e2c317c8d8004a8440880003a47522f910, 0x88acc6608137948310a4c29452d8487e2cc35c1582e3ec442862c18385ccb13ae294000d69ae8be598001581980882c085103483108185c05568c2e25db3d44482e5449093486728694ca58000445602c085198206901a5, 0x1001a148eb0c2f1a13c100d10300945001a124ba8bf1fc05a219525c8bb182000add0d47a8747f8bb0002c978e6216c419300b900096f0de1221440c84ef1cd597558506563ad159ab396c00001c018222b01628c085, 0x1f4e18ec0000068cd014be264392a32db49d514f8370c721543295a6002485832e33e0011414a3244c87229f01f5196da4e5fb8e56c83c1b93f1872fb3686ace418e306689f41920008a0a525537e554e105808e9b49e192, 0xc8554de1c2a30ace7741f4da4f179235054bf0cfa922a29206829c53a760788e56840d00029d53840cec00000e5ccbc3b433e00003a28294648cf955378709369d80b011c9e19200001e5f00f49c269b82d95e65ccbc0fe, 0x42884e5d5e30697e618608012818ab9aa4485c80000300a01003a144272eaf1c75861820034248ba0d0b22060128a0a54be3047ee1ec604425c8bb4a98ce85405cd106688e3d96cb2b336ca28630c38cc92d42641602b050, 0x3f6024d1c60446818aba118f6812cacd7b28a18c30e338e77cf70004a87e8ef800b69190ed00000685109cbabc60d2fcc30c105c910a2730455cfda0687a6480000342884e5d5e30697e513c30c1055d10a068fe60800003, 0x3a5064e900098d35d02230001034a8a260000140183442884e5d5e3910684f71fd87879514ca93473626ba043dc000018042d661cfc9fd00064d694053f20000180700a010d0c8806885109cbabc778a2f9da0668a627ca9, 0x2aa899240d053b78d0a213974a70789c70ad2201a5f900c0261245d40c8a4ab9aa952845121a3460b48cb1b848af962f8330527ee302230a11ed024cb19a395a12600000140200337071cd6a4048a0012a1d2480000f11f1, 0x42884e5d5e30697e513c5f3045acc3c883427e61e1e52ae8a4b24a99b05d8f7000a30bc8b91eea292f999a605b65c80000400a5c8f70340a49827ec4f48a8a4ed26000001402003a305c8f704746a0a97e2f2a292f999852, 0x4c000001a34404c24d71ca7ea7280000300e014022144272eaf1834bf289cf72028f522cb2206438018fdc2487b18110e0891068514ca92ed360fe8334471ecb6595b28a18c30e338e77cf700089f0f10e21c00001002803, 0xbf289e8c2f240462a3d48b2c88190e0063f70921ea21c108a6442343492a4bb4d8394940e39554c477ca9d1446aa48151515f89880000500800e4418a404695139c73be8d4152fc3349815fb0935cfd5310000067d888408, 0x25c8863fa062af3f4dc24025c00003aa222484e36147810f7c972797344b8000232389e40000300a01d09c2d8d809ca3b387605c5ea1fc1d70e8b220690c51c002544ba9dc0025d3429740000300a010d2a144272eaf1834, 0x2ec4b80000500800d3145f35a554b59a542884e5d5e30ac0d2fca27a30bca441c74ef4228a2356d52f824c1f3d40a9b4a925f89b8cd1511be922998d0a009994e29da5589c78d3517d9595e2a358b914262e05c8c2565969, 0x8be768199af3148a5bd47a89f2a4491643f65da43a231040012a1e628e0012a0821040028c2f23dd4525f3335b64b82392e0000100280342884e5d5e30697e513a628be5acc148825c148d09873f30f0f295745259254cd8, 0x1c02005007461791723dd421b53694dc090e3d1497cccd6d8472aa8d4152fc44c6946fd33a014aa9aa481a0a754e0be5461317230957e441334adab2a89ab8b242884e5d5e30697e4cd12e10451d13ad23709160cde2, 0x8f75dcb65e0af85b00058aaea51c0025fa2c940662e06132f936a7d07c9649700000685109cbabc60d2fc97244e20a1860830455d109fb40d0f44100000a00d0a21397578c1a5f92e489c4143c3ca55d14964953360bb082, 0xd09114ca92c889d089a34609162f8333f688e3047b39c810a3d7caef780b200000a00d09a1432401a122299534604112e2ae5d8b24d848a5b22f9fb2c8000020078c05921208232485109cbabc655522a6d06673911947, 0x7b05b0000043705b47ab852c80012a01502a002a480f5b751833e2310ca351d0e14948e7158155189a45f815000010029920694604112e2c93f627a454527684100000a00c02007105460971554da6490a21397578c1a5f9, 0x42884e5d5e31041614f80f4bf5196d9235949397ed455a9484ac09a3e09556ce280909686e0ce5f671e5f1e12f94fd5a1de1bc6388130002b5411caefa2446d4c1b42c90f00345d2d9180fdc5f1ce6b5c181500073cc19ab, 0x89f2a4fdc5f2bc5c8b68823c3220b5ad27a0608001724195a26117200000cb22302e4000bb1a344e8a2731640000140180401eb64be1da3ca578b68823c3220b5ad27a033800005006010810e71eae344100000a00cc9034, 0x4e8af7218db4c633d25875086565e41d10848182db580840001190a2140005d10a238e00850005b42e85d00000a01001ad2910f40219cd3aa6bdb336146816e1e84300019814bff35e0000400500601007ad92f92e8b3a29, 0x66f21010554463565010a25a10804a270bed40210000060200200502a39011132c720d0c90ce45313cf0c8801eb66f1a144272e8b3ca92e45b4be2d297c97d6dd455a86094fa4e1b853d7d8068bb180c1b025fa9727d121, 0x6054720222658e54fa4e1b8b512f80f5b253d7d83432433914c4f00d176f1a1442660a3018397459e549722dabf65f25c2f8b2a90d455b751afc9e19f436d814885a4484d5a635409d15e2bd19f90d25875086578acc5f, 0x86085598c4f0840028c5065488f01206c2641601a000006016f1a144272e81a19202a3901113253e03d2fa4e5fb5156a1f0c72b646e14f5f66386722930513c0345d8c010a944fb1647711ca653685b00a80001001402007, 0x9712d67ed18a0ca911e0240d80d0f852816493a7da3947f8e8432ef2ff41e8891b5b72fa27df942b0925149d2f68651906307289e3c2020aad94b6000ae93f421a03086002deda28550c11484300000c0245f3b4808fdcfd, 0x97cadcabb5b4301800498200001c02518a0ca911e507a225cc7d16d1eae307d00000601003d18a0ca911e507a22090360343e14a05924e9f68e51fe3a10cbbc8d8421ce0567ec302da3d50516c1f45cdc616c00001001843, 0x481b01a1f0a502c9274fb4728ff1d0865de5fe83d1123639cb98261f46091400939a6a919dfc9e53412d9a330400001a1d58864a6c1afc18734000254571ae161fb35e0010ea1e9ae64800003068b6e8c5065488f01206c, 0x49d3ed1ca3fc742197795c3f71acc10252ff41e8895735477919dfc0133caf52103ae238504d02da16dac08e001462832a4478090360343e14a0592dba8c2802d323140000d51574447780000700601a12025a314195223c, 0x2feb6e5f507a225e1190636b87340000300d09012d18a0ca911e0240d80d0f852816493a7da3947f8e8432ef2feb6e5f507a228790c1cd2f018dae0a000000c020150845b100518a0ca911e0240d92f81a2db0a27c2940b2, 0x5488f01206c0687c2940b249d3ed1ca3fc7421977adb97c054b60063f6800288252b90923598211c280049cd3cb3ce795ea4b689d18ab711c00115a219be79400518a0ca911e0240d80d0f852816493a7da3947f8e8432ef, 0xccd74c1000468338b60004677f0f9cf2344721ee0ce00001002803a314195223c0481b01a09a3e14a0594fb49cb6e5f507a220551ca3fc742197797f11d1d46717c45313cfda000a257235a340ccd744700000610a8c506, 0xa502c9274fb4728ff1d0865de5fcc1006848735880dfa6740295535aa2bf491d46354280048382e25dcf30450c4eae7603506a0031103506a001ae3594621802fcdf3cc001dd35d070196790380018881c038000014be234, 0x68268f852816493a7dd454728ff1d0865de5fd882d45f68d6896391c32f96dd46a0f4446fd33a014aa9ad5109186d4c2fd3040d519dfc3e73c8d11c87b80d40000300a01e8c5065488f283d110481b25f0345b626aa29f0, 0xaa21230da985fa3381c0b00cac9c228006200d16a2fba3141952235a8a8f01206c3e14a059239a253ec4d6391c32f96dd46a0f4446fd33a014aa9aa3faa21230da981a8bf491cf39e4688e43ef0700028c5065488f01206c, 0x9db59664a18437354670000695168c5065488f01206c3e14a0592dba8c89c2fb25160002a2a31382c98500006200d16a2fba3141952235a8a8f01206c3e14a059239a253ec4d6391c32f96dd46a0f4446fd33a014aa9aa3f, 0xa2237e99d00a554d51fd5109186d4c2fd356938e798384892f1d0d42460d4350458ea8d116866354c9c520aa14137e764ed16070c673ee33c0d4000ce4648621c4783f680a1544f8da828b8c4119c002c9a1f2e200119231, 0x68268f852816493a7dd454728ff1d0865de5fe83d11236b6e5f17846418c22b651d81140017b0c63f99d0450000100380500601a2eb10068b517dd18a0ca911ad45478090361f0a502c91cd129f626b1c8e197cb6ea3507, 0x1406bc1c1022f8199b333b1d80d400310068b517dd18a0ca911ad45478090361f0a502c91cd129f626b1c8e197cb6ea3507a2237e99d00a554d51fd5109186d4c2fd49d3b2769ed33c70ded8a000000e8c5065488f01206c, 0xb536ae12dac3f08823703800001401d18a0ca9188235068bf56a2fb4780903609ac7341e888dfa6740295535a8a7c2940b247f5451cd129f63865f2dba8c1230da9800d174c1a4e39e6acb6424c742197797f2360d427845, 0x5805430a2dba8d4a41f067c6a0ed1da41c4f868620c4000a15421712ee000280610bc2985588d6485c4002550a01842f07b0fc9fd410a6156235920ec000408738f57283380046e85e7e0580008bf210fb9f88ba29000493, 0x2e8d64620001d88ec1f2555b23131992449e310002e50548ec280610bcad54c93b27e4a5a50c4000732400c410e7d8fa41e10e0001f25539942cfaae483c21d1ea372483746d2a453aa21cb82fc4e3e4438003a874d8ab14, 0x5724fc9d9296943b0002550a01842f124244aed5e13f2764a5a50da0009fcb8a835041f46200061cc30e61b838e5992a8ce1d88ecbb8874b07486204c5c869423aa0248a90cb987342fc4438004aa1403085e584310bc95b, 0x2764a5a50da0003130e6311b472d5c6349ee3e4911660fa5df0e86f4b0b0c448c400059934ae434a59800275034598000500c21795dabc27e4ec94b4a1f20012a85e0c21406d0ec188ae03d9202ee0ed3687daae36800236, 0x1e97d6524e5b221e9653a46b4b69dd42c3b52f0c2685da7a0f69cf306678ccbfb10e0012fd4655461cc99a1a026e0e39ad7e221c000870780f0000c45b75181e03c000178308501888d8760da244ae8620000a01842f13f, 0x14adf05280026c504963a027e00181a3508f44c151a5528b967c84c5c8a88928f9c6649c0b5019fe90d3b07f27600118aaa4794b29d23508f87296d3b054694c50d1c638d27be1d12a5df0c2371642b04937b18800185adb, 0x2d3fd3fd202e2a0b0f05c0002d48410b2cc0005d90b70442c002da1762ec002da16a2d4002949f264cc38c40c21790aba027247c9eb5569e15452cff02c53d459b835afc4528000c21793fa422e2a0f0f0ac1254818f02f, 0x1f21708d50fa360bb2d28b38e6b5f885c0003e6ba19330f6f6d159b14a460940b50b84705d0cb3806ddf885c00168acdd7472c32c7a3f3726630d83f01960016d0f41e80016d0cb1960014a4f90a01842f34a6904742e166, 0xc393ff18816c689b43d86f5161bc0052bc3c5c45d0002869a42763324095d4591416a000280610bc3b30d14314a002ba5bd10e1403085e6163102e2361d83695d50fa3650c1761a0b8002deb0bae821c6213b34264cc393f, 0x14a001859442703b3199202824b145a9b5cc453101f63e875167ba33c4294000500c2179859a55c4bb41502e0de3e4528ba47e8e4a22651d8480378004d29e0a2171c34a0b1a61cc62294000a55293e45aa3f1749e0b8a82, 0x4b09fc271715041380030bb7b5d04385c14a408738f50749b58889e1202b9b703a0001403085e0748d8760da182ae94390f222b7c5aade2f256dac83a000b796f97416a000438500c217837d1b1f229535aa217406982549, 0xf65102e1770de9ad510ba0342298284e0006e0d69c719c8c47c84e0b8c0d1a847a260a8d298a5ca254a804c61ea88e9143562369361714fe1ecbb83baae2e8560926f613800187326685f885c0006b4e39b85489b4e907b, 0xa85549652db37071cd6d29c503381de37a7f8e42603c0016f6ba48087c0f18583a61c6e0e39ad19c1396da5f49d4142e02c46ab8976d3f306678cc9e83da73dfd83a000c2d871b835a71c6705e0c214027120a2789876303, 0x9e45f48186f868140ad8e566e21c000561e25a59e86f000b6ea300f4be48d6555259c1516ca813566f4e183c09c40873aaaa754ed28e1d5860ecaf17c0cccec1d80001eb652fadba0aa2c1614f5f68d4c199e332fb427000, 0x8491748197d12a1beba5bdb17676b0a86b3d58eca59facd682b389e2bb5a51059ab2f13acca2a14a002cada1ad22780045d12b2d61a06f0de0002815b1cacdc4a8009e53bd2e8900010de1245d8651aa46a0b96b0ad0fcf3, 0xc58544872df14a000d2ae4a2c0602681aa92c4928aeb0559614b87bc398c55182caae8de7b65dc353df2fad557f40c5f92252aa75330be1158669bd36a5f4ce972c014a1d1648a500173843dcf120296654f34ba29400437, 0x5921c16ae521c4998702f75ac5440d00034abac152e4a2c0600d65852e1ec52b155f02281655746e345330d017e9a80d00034ab917582acb14594b87bc398c40d549624a8c0c25109a2957f26d2413d91b61a47b96c1f2bf, 0x9953cd2e9a1014028001c73e202ab01fa43f1f005000ae92d80522991b1a90fd62ac959ab3d687532e25ca0fbe33904f8591ec3ec5305e636028005160300696da5f058068001a55d6b901501a1674af0f0b211022f2ba89, 0x2075854359e14b58eca59facd682b389e2bb5a51059ab2f13acca2a13c000280e511ac5c52800856976790889e6220004378490ca3548d41687c444f21160025ac5d2062bc444340a039446b171100002b0f1130c6844000, 0x516968ab54948e2b8002ce03411d550bd4c9945538755b853d6c29315c2b8002ce03411d550bd4c99468b018b9d2dc3aad55b8128a7a485be1d14b6495089984f0dd6262b8005ceb9e02a1bc248ba22c44090ae962ece8af, 0x4deaa6a4e4dc874d290239a626946a0475eca81380d328850d49abcc5c068002cea2c0600d047ca2990572d76038fea4ae4caab73318764daa008a2365598683402ec7c92127aa352d9105f01a000069322ce08eaa85e8ae, 0xc3d931411a54e2c368687f03a9c95101100006808923a2c062a6aa14a21a0208404fca2c2080003553408aa14a343891b09a2d73a5ba3947f578152e934ab357d55fc8449d709264e8af06129d53827834000a2c0616701a, 0xad006a3b80c03a8aa4a44e39264a3c47f90cbd504ac803400029c9c122c600e8009e73c857c2945406a32e088e614e4e0916300680042f8527a4ffa008c60680010315f5ad1043b0b23d84fb1c0280000d1230221040a080, 0x3a0017f81a47c068002ff246c2408d16b9d2de1bdcf849176aa30dc8342aa6a3947ec22af126c8449d2882a5788d53a2e9184b354ea9c01422c440904bb5d2ce8af207586cf0a5ac767e30461acd680ffd670047ec0a5a1, 0xaea7feb0d7700558ebd1fbacd5eeb381daf95ac3400c3248a8e4c4e03a0023fc789e65f54e29d2075f2b5c840188aa14c4e0830b97ac940a7270afb3b0d0003042118cd135192319da1040017d2075a11043b0b23d8b733f, 0x3a38082af746e920a8d2bc3c54c082df0200028b01a59c695725496258cd682eb05547151818058046e74b786f73e1245d4cca754e0b21142f94bd5746ec5548e5fa6cb5697887a674b84825d9e640cbe8950df18230d74, 0xaae8dd211200f63454b105ca005f2fa66576afc3a08a040b00080005b405c0b800034b38d2ae4a92bac155160300b14861aa64b252bd1c0209fd210b3c3c2c8382665aa3817bad62a20400001a59c6957582a5c94580c02c, 0x122c6001000034a430d532cb8b3a8b01834a0b175ae40555255181051395d4bd5746e9089007b1a397d5fad50eb40d42a6702e0803a2880200016d01902e0000d2ce34abac152a35c95268b018058a430d532cb80432ba97, 0x2011f28a645558fea4ae49e995545a935b0b7d53e490941d1242844cca586eb1301422c440904bb5d2ce8af207586cf0a5ac767e3046102959ad01ffb4359c015683f71dc0622a853138e48413250ba3c47f5eb250298e8, 0x5ecc5729a6b11412d21a381c0a272b87552ea143d80200006967516a6400b32289592b0532257a92695892eb054a8d7c2fe11894536e3346d868870c35aaa74a88e05ac0080001aa6597167011a2c062e74b786f73e1245d, 0x1487ee1c445161278fbdd00740ec2f0610a0b8010d16c8a0600100acca483130ec9ec10331002000b828b02135a71cdc018c8a0a42e23508e0a8d298a5e2fd4e92716100280051603006967002cc40bd75ae405552426d34, 0x9518c8b35f396734c542282a5c574b3768adeda3b7f586d2dc2ac769ae1d66b51712b3802bd56b2e280ab560080056e9975b00500097166ededa2b47696d35a8ae88565521e35f20012a319692c6fe46e85f33c1c216, 0x531174c1a4e39e6acb61aa848ad06f2c0c742197797f23692c8117c45a1985036635e2b0e08020aa13cebc6c8becdc958311ce1a98e8100200001191d2160400020804a8c4d7c8b4200091400943d36268097ac15950f802, 0x9186d4c2fd49d3ce791a23e4721ee014000010028030695168c5065488f01206c3e14a05923902a23a1342c00d1821898650c0d4731fe6208d57ead45f626b1cd07a2237e99d00a554d51fd51a253ec70cbe5b75182461b, 0x8c0618c19cf356a181a9fe1cc0400a1af1405e07f2320c61142a84f8becd87386a71ec581887977c04000310068b517dd18a0ca911ad45478090361f0a502c91cd129f626b1c8e197cb6ea3507a2237e99d00a554d51fd51, 0x4882b275810000010018345b751a8c5065488f283d11048c406fd33a014aa9a86ca8a7c2940b247f544244bec3626b1cad45683796024e9f68e71d0865de5fc8d8c25f68d6890e153092c0a88e8590997e92300d0922ec31, 0x5488d51e024a0e1b06fd1197d4ce8052aa6a0d2a32db49cbf56a1f0a513ed7d8b21358e6a2a3947e23a890e1aa38ea1304810d86d77a9823604021cfd96b2e0d8c313b863af10e71f513ef7df942a8c83185f14e89e74b35, 0x5ee0680001020b9414e0f31fec64100004908dc38b3ec8620328cfe2a2bdc0e8002ab4554226318189c5f2adca006800158134064001505e65604d0170000127e84302b788ed43142a10a27c750280000180402b41a8c310, 0x95accd51cb502b2e02b4eb9d01840d2854ce303138f318669556905c869254e2710e83fd649792d2cf00e800032184080e40b0a8e8b24c2aab4599cad52406a5a8159701584c0ab03a08125239c4e5f83aa665aa9246e954, 0x1bf4aa99d00040000080e44980642c02aa79458aaad195a06a8c81d0340012a11303a000020070063928b1559fa0642c2d20860414901d42b13e154ec9dacc55981a4040f62f9d5170068000e4a2c555490104980642c2d1, 0x5a45b40f14331d90c452e358142417a153b528a5195e2d6865193d14057e245c30422841094e6040000020070073f4b6ad202b13e15173662accf02023ab009e794805e0000b821a781628b0182aab457914fa0948907535, 0x2d66b4c3bde0400000802049c084152e00b145b228182aa06951ad15e453e8252741ca714e8df17d4ce9ad00a540680000400605421cb896b3f4080170340814f80f4beb297ead4a42560f8639a0b52e9fb703c2b65502f6, 0x50a27275ce81561845a03b00001d599988080e8000040066e0d6bde0700001113206a002a401906200322952042000020149fa0681001a0000814fa5f2469380ca5a1b80800000400608570058a2c06169155370b451a993, 0x940025a8569d73a0308450900013fcb51302ac5a045000d4d410410000407224c0764b82003b000b44aa84000000c02014020068188e40b05ae7ead249810e5a81597015a56a3566664cc38380489fdb3d2007513d0a8cc, 0xc25e59e05c0000100180706a160b5ad25662e02980000800c1a8582d6b48c99870701340003b020068188580952f825af246a53c1d80025c100258000080400d03102a10e5c4fd10a1042421589e128a504a00113e15212, 0x3a074000030080c41a8582d73f56904397c12425ac5666170120526ce64cc3a8507412227a150900000203106a1625f04b66612421cb50ad3f4aa84d08ebf0d2a265c892184d591a0b2f2829c2d23c429c4f42b3ae740ff, 0x5542c0850880753f84d4994081d8415b21b43817f5bab08a8a9e296c242400000800c1a8582d6b48e316d2bc6e0d6bad0760000a0150872e00801a0420c41a8580760aaa253c0981206604a03a9300d0002aab4656d19, 0x4653a4244be0929b60faf209a0ed1a847a10a4815544a78694d036a5f8b14262e4544da51303d613564db33e4dcafd65b57158048f7a612d34542e18a8f0669138a76fe04800003812f810111e776e6c2505c00008c8404a, 0x380a82e00097d3a86110547e92059072a5643c1ee450998d5702a258aa943828a07a00082aa35647da882c16122014c03d0009528f02100001001821028160b581a02a10e5c4b59fa040aa9ad48a14e1844fbf285651219, 0x20a2fc8011207aa81581333de128d747844e6f87e398038000020035c93f50a84302b289194e9028f820e94c404ebefd84a860e7cc884a001461332852641241ea892fc1d56105c07a0028ee450998d5702a259669984aa8, 0x1082d0230002484893983d000010018126180692804302b3f42c2d20285ac0812e0a464cc383a89e856511c44648665acb8bf2330122ae97cccdb3a6650a9097903ba40c253f950098b1560ae40e01c8d28215be9200e26a, 0x96a0565c056034040090240a49406612e6189fd5730997cbc99999330f4801db67074a153344fbf22610aca24328c8e24e9038b956155c0e01d5812c55bc92882a482f40f5501a008cf80d74782ea89cdf3c20240013f846, 0x25a782fcc1642004800010024a7d6d958a0a064f0c1f024000020149fa0402c012040b8015516c8a061519550960760faf209a11e842fc6d4899b4a484dc3406fa9c53b4cc5f500a6b4a80900000800c0a0582d73f569043, 0x2005421cfd96b2e00a01a02439011035c732f94f80f4beb6d6524e5fb5156a5213e152c189e16041316c8dc368a816916b5ecb88b695e03c638a182fc86854454a25c6b010ca3238250284bd1404156fc48b6a30c109117, 0x566f3c100000060101aa9f594bf690810062b5072639604b895001ea8ab6c114be0240180aa274200250f05b3548921681c8590c51a203966080001433fe4a828b490380001191a0340000181202b1ae161fb02800002003, 0x848856a58223e097e5f2a05954857101e28790c452e35814262e81504aeb4db81a040adcaba314313b276bd133c0bcfd9818c0f9cd582f000678e1bf005e0000200300e3901a80f5b2578081e12d65b5695454220827313e, 0x5a40480342442b52cf808a5c6b028481504a0815b95746286104cec9daf45d219e3862b4fdb788c0604d4be70940001191608c000020030200d472639098b51812f653e9386e18e5fa0c4da00f5b2578f096b2dab4809006, 0x7cf0c4d39a84011ac3543f4581b0001929081a80002325e1a00002326a170000040060d5652fda420bc230770203931c84c5a8c097b29f49c370c70313680886dd152429d12fcbe540b880f143c8627007ad92bc784b596d, 0xb64dcd53394663224005b00008c3786f000b685c86f00000c0201200d0902e0354be08a5f0101c98e5812d4540a7d652fda420c57101e28790c6dd152429d0262f649c3722e81504a8c6764ed33c70c56b786e860434130, 0xb81b02da023f6155a8c6006c188d59839d93b5f399e05e000020030de3901a80f5b2578081e12d65b56929fa978e4111f04bf2f9812d4540b297ed21062b880f143c8622971ac0a1236e95a9a5b60480ac6b6f2f4413a1e, 0x74a0680002327216c002543b2128005a2ae880d0aca706c000020030440d54fafd0200c46dd152429d12fcbe1c98e5812d4540b2a90ae203c50f2189c02401a12215098bd9270dca8ab6ea345d02a094da18e05e1dc2304a, 0x340815b95746287a76bd13862b4cf1fb6e31806c85b35660dbbbdb0c47446a80170edac3482000008c8486200008c5d85b00000c0200500e3901a80f5b2579652fda42a7c1101a0b81a1d6b770ee118418aa744dd42505b, 0x63901a80f5b2578081e12d65b56901200d0910aa9fa978e4111f04bf2f9812d4540b297ed21062b880f143c8622971ac0a135146dd152429d1270dc4c7959258754954ad4d0bf098bda2e81504a27017cb506c80e5d0f2, 0x53eb297ed21062b880f143c872ec4d81aa8a36e8a9214e89386e263cac92c3aa4aa96a687915e1062a84e86e75e1dc233760d81bdb93d0910068000232181bc000230d81b0002da1781b0005b4b461a0005beb7e0bc00004, 0x5c4078a1e430ea92aa5a9a1e47c04d88a5c6b0284d2b17e1317b1e102401a2e8158c06acc1bdb3a235400b876d61a4008000060100281200d0910a8e40200d4f0ad201eb64b696b02a0825c2030447c12fcbec72c096a2a0, 0x28790c3aa4aa96a6a5d8f23e026c0acb8114b8d6050917e1317b00f5b2048034246e2ddc6c8620027ee38c737162d8c439b00200001835a8a0894fafd0200c46dd152429d07263949c37131e5649697e5f3025a8a8165521, 0x3c50f2187549552d4d02002b2e101cbb1e47c04d81200d0910acaa01eb64af1e12d61317b0363866780d37100216c008000060d6a282253ebf4080311b745490a741c98e5270dc4c795925a5f97cc096a2a05954857101e]
private def c_0_4 : List Nat := [0x1eb647216d0207856901200d0910a8152d6578104b805e1a101dc2b4b2aae1da6b896a000dc5b528aa5a17c910f40008000060101ad45044a7d7e81006236e8a9214e83931ca4e1b898f2b24b4bf2f9812d4540b2a90ae2, 0x9760cd11c698ba2c21202fb8570ee203553eb297ed210200c56a0e4c72c09712a003d28096c2c0452f96d85540450ea29674541191a066354d490414201416c005c5960118005ba06c080005b4b6a0680000300801c02835, 0x200c56a0e4c72c09712a003c0cd11ca025b0b0114be5b615501215287514b3a340cc6a9a9209410008a14824b602836000287515189c1280d443480000604afe482354824310000100140200302a048030018be7ee18a03, 0x452f80900684805412a1500317c19a023f615511c2c8632801781a4064b6e15b6b876dee25b8b720802d8620d296e548460d80040000800801c0280302a048030018be7ee18c240356dadbdb8b720802d83553eb297ed21, 0x200280302b1ae2f81200d090b3a290173ca66a33ad06a82dcb829c8266306c0000200200700a59eb656eb9166017986b84a1ae1d94b8965ae385b00000c0200700a0d54faca5fb484080315a83931cb025c4a800f2db, 0xa5752d4d0bf3e0054090254051ac3606e8ea8d0d506f9ae649040a21f0024f2c6c1d424db787200000c040050081ba3a81200d090b3815ad816eb74b59713b0b906f0000200280302401a1216702b3ca669afad93b2b706e, 0x46819a6bc7e3548210e8303ae025df9e50e92becad9454c8009534c0600001191f0e800311030060000020030020d6a282253ebf4080311b745490a741c98e5270dc4c795925a5f97cc096a2a05954857101e28790c3aa4a, 0xb42811064c60e8002ce59d09e0000200300a01c390010440d54fafd0200c46dd152429d07263949c37131e5649697e5f3025a8a81655215c4078a1e430ea03d6cd45246b6c0a81204a0182a84f8bf1ac3615e0dc1be3a97c, 0x62b880f0699d95bab64cd8eb1fa6b943a8ab6c114be8590c511a340cc1dcd535241050a57877001628a382f09e61898d77b8567943563bc170ecfd94acd5f2e25a0b2d59eb45c50e96603b46e0ee001152209c01d80057c, 0x5c40783480104436e8a9214e89386e263cac92d2fcbe28790c3a80f5b35156d80684859e7656ead9334be0773f717e3595e468199b30770000200200700a00c0081200d090b381504a0d4080e4c72c096a2a053eb297ed21, 0x4c795925a5f97cc096a2a05954857101e28790c3a80f5b35156dd4602401a1201504a1dcbc2320c68a5a8b659e41e4af0428588cc32b520ca0001193d0f2000040050060540902506a04072639604b515029f594bf690831, 0x4c795925a5f97cc096a2a05954857101e28790c3a80f5b35156d81200c05666c7e2f81dcfd92d85888d1a066940d98af0300000140197c8bf1acaf2340ccd983b80000a00c1103553ebf4080311b745490a741c98e5270dc, 0x3c50f2187501eb64f0d452470900a8259dc5e1190636ca578ac83344728096b515d0ee5d59d10ca0000180102401a1201506016c37c310d87ec1800000a00c390300ca0041103553ebf4080311b745490a741c98e5270dc, 0x3f68081829f594bf690810062b5072639604b895001e02a09403033447280968694b78324106f00000c090068ba0401a8315fa7ee301ab0452f96d855404a7c6dd152429d07263949c37131e5649697d812d4540b2a90ae2, 0x2429d07263949c37131e5649697e5f3025a8a81655215c4078a1e430ea03d6cd455b6054090254047ec2ac2c0ca1bcaf07235e1a496c808d868d041de0d200002a5bc197f26897c0ccd9839000006194114be06ab6c2a812, 0x11552d4d1e104a6bd18ab70df3426c4759108d0dccc5354840548fd41228db9cb20e47221107200095039072000b686c07200000c0901504a8c55b9af346590ef2204228225906f00000c180010440d54fafd0200c46dd15, 0xe5090b3d680600052dcec9db830e1cd18eb318de84e0ee000040050060100a8698d6048034242cf5a01800106b5141129f5fa040188dba2a4853a0e4c729386e263cac92d2fcbe604b51502caa42b880f143c861d5251f0, 0x604bd94fa4e1b803d6c9e1062bf62ec318c06acc18779dc5e11480b0fe200d11c8441318dc9947d620c000030257f268cb435482440000006578b587b2d0f303f8004a876c3d8000100140180402401a2e81006a0c57e9ab, 0x49c37131e5649697d812d4540b2a90ae203c50f21875098bd807ad9a8a054129a24b67211017846418c05cc66b86e4ca1467d6455a585c0f2e7828800006020028150d31ae2f81200d090b3d68060004080351c98e4262d4, 0xc1910028800006014090150d31ac28dfc35517c0083501eb64720103c201a124ee2f08a6688804121fe5c05c00000c0400400a048114be06ab6c418514001c834c5f00d090b3d680600054fafd0200c46dd152429d072639, 0x5fa040188dba2a4853a0e4c729386e263cac92d2fcbe604b51502caa42b880f143c861d407ad9a8ab6c090068bb0900ac829a3100fc4752f80ce3bcc62bc538a3d77bc15f238a023f6156165fc0ccd982e0000e41442e077, 0x3244dc2d1aa0388ce18cb30fe0700000300e0142881402401a2e8150b97f0d520997018c580660d41942e000006170008519ae05409025bf86a8c9208412026591e50cc0010fa0b96818c0000500801c018510020881aa9f, 0x2ec8a0008000060700900684819405c5f044000028030b800428cd70600d54faca5fb484080315a83931cb025c4a800f00f5b2786a2adba8c08a5f01402401a1201504b30af506f4b73b8bc2324521955bc5f42089ceb809, 0x20702c2d202014cb585225c64cc383a060000020038ea0500902201268cc925b3553c91982200001001c75028048ef2284105da54a5b415334110000020414f8193c38e52f01c00000c090010601466b85c0380892d9a3, 0xc0400400e0140900684859eb447502a0c01984286288c0d05bb6c882dbc8cb708aadc82006c000020070071d409006848054114d706117c198424050c511b3128f5def057c06d2c25d22a4b600a461c904400002003, 0xc3c23457b22060000020038ea050090060457f0d50360608281984296888c31022000010018150251d4114f335f3b40a5fc3553444021b424adc1b000010014020038ea0500900684859c0a822ad00d83725b35e1be68022, 0x6d28981426e20e37e9ad33a554001b00000a0100181c02405412822464add1400932401a1221543b3602c8148ea8484000b0850c417dc2b87710230648bb180280010b0040120521984b9574be6674812103006000050d2b, 0x4da930428414fe2345789f6440c0000040100140380302401a120010440c0e11bc2aa59c0a825464add140093255a22e81c8ea02c214600a117d010589dcacc082f227867c2223508f42126049054694161a0314da97e3e6, 0x4980604284408267d7027f5b21b43817f0e65ecb0ac2056130883d506c00002804006070090068480890a8148ea05412a3256e8484000b0850c417dc2b87710230648bb180282280120042c0103248766c0590605541b040, 0xa117d010010b13b9598102aa6f0e10365e44f0cf84446a11e8424c0920a8d282c340629b52fc7ccda5130284dc41c6fd35a674aa8003600001c0181200d090008223846f0aa80b8be8080a8254640702c4ee5660402026d, 0xb8b7d6f07004400001a022fc580b7bbd0b800001a0220a3dc74b950a20000280400e00c0901504a089192b74511d40342442a050181aa467340d1a129668404000b0850c417dc2b87710230334467264622a9b51740e460, 0x4555be4656c4472141b00094b6a41800000800c0081c0b005009006848054128108ea0890aa32016ade2f8330848a1118099400c0d52339a00d8125160a49406612e4feb815730935d2f97930c07c718dd36750a99828a48, 0x11a27d9104200000c02a1e43b3610481202a0950c2b7045315080068492a2701af452b101f0000100140380400604804d7302a018fdc318481a2d2da6b50808110142ce55cd52334697f2795ea39284259a039a068c18571, 0x56e0890f21d98a8426c209976070c905900d0921885b2cf5a0345a5b4d6a22ec600a00042c01097c12d998490288803203e4540c0d7ac4910109b38242aa301131a438e1891aafc0540f80007b366635f1862000a1142ac6, 0x4a794ef2279cd37ef52110052c8010000060880a81204b35e62cd8c1a89d5b8630000200280302a048031fb86280a121678ba09404d7306c6490ea1843d5b02dcd84120f858493ae35bc1f00000e0200180502405412a18, 0x24054d786fb8b2bc3300000800d0401200d0910aa0a9532ecbb1644221940000800e01402003024050ef01500c7ee18c240356dadbdb8b728081116704a18d0a8203ca028012b746296e76ccf436008000030280880a812, 0x2eed9c121551803e60690f0e28f43700000801403803024050ef20802a01a18c240d1696d35a805f70ae1dc48c00040e0580212f825b3309208a2ea279cd395088660612a0bbb67048554600f981a43c38a3d0d200001814, 0x43087a62ab74201a400003028048ef0024101a40000800a01c01815024018fdc318481a2d2da6b51180110142ce0941f1de0048203286956e5d9194ed06086e6306ead13081f0000060040e0580212f825b330920480345d, 0x5f70ae1dc428f5def002202805412d7cb8a1d254216455362fe4d19646a9149e543a0243880000885501ca90de0000180800e0140204fb3d67ed002202401a12167ad1686614ba4061b800003044054090250d20241b21d, 0x7c9222ec600a012411014848095109e59cd3b82f1776ce090aa9c2366300d03e231a8d4152fc1a0a714eb301fe395a20790012be5922a0ee0025dcba0e81c80000400e0140181200d09037868b4b69ad403009f67acfda0, 0x1080000280400e00c0a81200c7ee18871045090a3d77bc013ecf59fb401bc3906e0d1696d35a8060052540774666a83c8091008750b4d8106000018120120d8c908000000c0e06102a048031fb8620042c07b0212f825b33, 0xf200002007006014114c602a048031fb8620040e05884851ebbde009f67acfda00e41ec374600212f825b330931743ccaf45421cbbcd1446d9e440330485acd69b338f0543c80098d2091008700000c0900906c87504cd8, 0x7c1a43707935e1980100906c2016221e0b72211a0849b12c82c864084d9c12155180694c51a4394afcfb1108140f80000500e00c0a81200c7ee18c240d1696d35a8044050128300de1c4418843bc8266321156e1e5194ed, 0x106000018050020702c03e8be5ac084be0960550f2c49b122104cb89761ec3c85230e634d0c011000000280336671cd6c150f2000020050060040e0580212f825b33092050090068bb0900aa023f70c63002f0a170ae1dc4, 0x1e2d18638eb92609c000040060565c01c96a158008585a4050091aabf8190e483e8be5ac084be096ccc24806049458292501c69fe9036748464cc39bb877879633de408260193290f0252428840000040803ba827871ca5e, 0x10018120120040e05807d17cb581097c12d793330920880a006848054129af46268c401aa4697f2684b39e4724322155a420d01ce09212d65c22a0ac210aa84d5248d42382a32cbf01c22604e92068266538a74ec627, 0x108000ce9c23d8f8042000006049000068480040e0589dc0fa2f81097c12c0a82530e6051a8470554f0d29a05f8131132e47fcc24e82bf10600040083100000fbde5106002ee88000000c090068ba05652c714547e227038, 0x6661240a82596b0c42b2049855ac08883048149280e34ff481b3a4230e674e2c4ec3cb19f022a1300c99487812924c08800006048034240020702c4ee07d17cb581097c12c0a8252aa708d6883108f80239a01060012a084, 0x56e89c138000060480a80904e0450f19243b36104cb89501c50b4a50220000182707c0500a81204a6a919a2c4697f2791c94b72401c0719700440880000800c1101200d0910acc60020702c4ee0c80fa2f96b1000425f04b, 0xa01c0181200d090345a5b4d6a0370270287781145d02a094378710611c41920990d318fc211880add1023295e79413800006056388220280480345d04b2a0580774547943603200000c090143bc0880a82543a8610f4c5, 0x99e0292d8320000200280307c0880a01200d090b381504a044ef02796b2e104df944eadd18a3295282a6314ead13080880000801401812028778110068480541282f0dd70ae1dc404e8c4332b70c689d054e697684413800, 0xc6854104df9da7950800a56e8a90dccf0de0000182202a04812a084308795bcc54201b80000304405009157354842fe4e63921b00000800a00c1101402401a1216702a0965acb8bf28415b9574628c9042184133b004a21, 0x8ba0541283e0220c80d5b6b6f6e2dc86c4101b80486f0c66bd18a15414080052b744f39a72dea4221de67caa0d48580880042288239c2f3f01dc0000800e01402003064048034240356dadbdb8b720880a16702a094ef208, 0x9da845192b704e0000180800a0880900684859eb44c207c0000e0111980042c01d030b80080020c717c2400200000c0e0111980042c01d030b80090100d21b22fa080dc120048630640000400700a0100182202401a12167, 0xb31742808d64408800003064088090020ca0f813ce62c931913a0956f2a10d80200001003805006008190110020702c0850203300ea4c0829fc090068bb0900a82529c0bc34027b85694fddc3b4d182e25a80cc0c0b8ca8, 0x9500c10b0020000140181502400804a1d43d36104cb80020702c0329761ec088cc00cb1259488045180fdc5f2d61e4110000060440081c0b0214080cc03a93020a7f02401a120020126480aa1d43d36104cb80b62bc3209f, 0x38044660010b00740c2e006d17c244d03460cafe1c99e52401c0718628021225b3853b812a2c49821440d200893e03f1ac0567d8e841302a000038050060c8090068480540100943c6490ecd84132e0345a5b4d6a0111af, 0xd0900a001038160088cc10a2040e9554ff48126018082b80011aa3bc8cd1a5fc06d3ca2f96b0906b6681a34b73b8e101561252c779a511290833a53a36410382d92bc5e1d780100000c0901500c050011de3548cd1a010, 0x4fe9300c0415c00456caf20da1c28117f5bab08a8a9e296c24088000061ecb595e2d0eb008800006a7c07adb594bf6909580338e56ce2835a6ccaf16860439c78381020000008034010a0fdac804b1ad1600200000c08012, 0x6180f5501f63a10380a0000066b4d9bdd02800001801004019004333f717d6a1a530a6402c0112d61ec092502aa6b4d9bdd30e8d4152fc44cafcfb1d07f004800001004801849ac36afa4090000074606608503a554d69b3, 0xb8b6b6d8daf0240000080300c802199fb8be0401a0580232f80904b020000008033f717c0320086604009047028634090000060040900200c802199fb8be0d02c01108e5ac3dcbe09261d99814049459283675c0c24d61b5, 0x601a12167ad08021984fb3d67ed05a101a008fdc5f59083672cc00168a1029768fe96efe015000010028078481a2d2da6b5013ecf59fb412ead0da90256cd18a32952050004b786f092ba5a3b7f696e15a6b876a2e25aa, 0x4019004338481a2d2da6b500bee15c3b8851ebbde0850b22e2d7cb8d6a4095c9b67729165cbb980480000800e004028040060190043309f67acfda084859eb415db4203006d6dadf5c40a809ae60300000700201004005, 0x286ac00e0273646c0113a12544a63081c0000100382209503c110000464641380000801cc618b038eb1c082209409a0201c000b6863026000950eb022000b686481c000010008728ea09a59ca9bfa0540000400200c02807, 0xb3d67ed00104be0d09704b97c0617004802b4080101c31e0700000300e01000a5f0b00d025cbe10a4b840d20030b802224c3f717cd69552d740803200867174a587e1aec24d602b4d20b8169f63a143155ae54a6578a4950, 0x50ea608215c2ff424382d351c959601502bc77572bf878c610b19658c2088468e57ba098c04170d6db013832718088002da1dc0c8002da1da09c005743606c9de0220000140200100e00c034244007ee2fc3328f5def004f, 0x2961f86bb090569a41702d3ec74155ae54a6b04a81432444d0aa2b0580775d092a2531840a8000060040200797c2169027f030b801a24c0827ee2f96b004019004338ba6946ba6b1df3d4449d048419d21a4d4a63428d8c2, 0x44807000001006054fda00850b211647f32c860c2ad434ac24d61bb7d80700000700a010018010200080320086613ecf59fb41090a3d77bc07ee2fc5d4bf4081a05825c12caa9ad97c9300c085088205705200900540e022, 0x3f6b2102c7fbf87793e22043537813800b576c2d682600161ac3d880440000080300c80219c280040400a1fb5908b23fa050393626be0d038000008034010a0fdac84591fd0c157464df518ad40b117c0e2500a69166fcf3, 0x95a0b0175fd0653cd3e5ea0c888029c4e988090660500b2d9c2102c0000142c48848a148d09fd0640000080400601a1221559096e6fdfc4511fcaba1e05c000020019b13150b4750173b6685fd05a0000080300483500428, 0x8fe96efe00d000010008070060080e19cb12088034244010cca3d77bc004816582afd6001600000a01c00803024019004338500080801403867106db35a80d00a8585e5090345a5b4d6a0fdc5f8ba16ed882604e0b41da4c, 0x5fb4840cad935a0b0de15e2e65b5de03600135e699b8058000018040b011cb5ad230e64c1d01c00002003805008004018064010ce1400202005027d9eb3f680fdc5f84859d6401c338834164e5ad1302d080d0168a102976, 0x4010ce1400202005006012b340340ac2405f70ae1dc430ca1aca147aef780fdc5f5915facbd80b3360ac320532535caba1506c0c8230769e77f5124df06c0000180400a0e01903200008c1e03800000c038049ae07007aca, 0x5fb4840cad935a6e0de15e2e65b5de01c00001003805006004034244010cc1b01ab6d6dedc5b90400e0fdc5f02a0c82dc280040400a2c8bf93ce3fdfdae68341703c00002002967ad816eb7d710700000380500601000806, 0x20050060120d1696d35a83f717e6c60d02a67016a0d01a00253026c1b6c412db302a0000380500200c02006848802198360b70a001010028030068150356dadbdb8b727ee2fa150400f03b01c01a0000200700607007aca, 0x104784b5ad2910f40080000100040180500e0100320086613ecf59fb41090b3d68b420325d20b4073080600000200c0120085001a19c24020050060360b6035028270120340000500e0040180d00d0910043306c16e14002, 0xb0cb1c1e0000020100380301a390fdc5f06a03d6c95e0048021400686709164009338816b9a31464df50c4ec2ae0e26b96d0213cd124df2e6070f08e71f40d80000300e010b5ab35a4f3c0e0000060100280f5b25b4af17c, 0x60081b20d01a390fdc5f06a03d6c95e00c80219c240356dadbdb8b728541016d0200bafecf30ec5cc0e1e11ce3e81000000801c0080306c09c0120d0240341a8e400d0910043328f5def01fb8bf5fa6bd800200bac15fd, 0x1ce3c07f38904e000bc4ee0fe09c0000300a03d6c9682bc5f0101e12d61ee443cd040000018051ce3c08138a040000028070060040900200c80219c240d1696d35a83f717c1b20d04e0f0104d805a0540a80000a01000807, 0xbfb342799644400540025b9d93b6fe4d19e685a3fa2405c0d8004b6acb580c947a8753041fdff2af3f503c2a42a866d15a49cf7fa5ada5b4f6a2d55acb5b6c6d782e000006f54f3bfb37c1680000603d6c9682bc5e0139e1, 0xa01a121fb40117e19c2828e0bebbdc2bc170ee200201a3901a80c0240542dd7eb0160ac3036028119028109ae008000044060826683600001c020010060341a8e400c802199fb8bf0916401202b2e905a0304009c16836, 0x6009642348591d4ce20db133941158201c00004003008014008068480bee15c3b88008b3ac80b7714070469751d514a3487a0b80680a44937e1cc7945d7c80500087b0b10280d00000401c688507f80600000600403804, 0x1a14cd4e29da0033695535cac2f962aa329a2572284c5c0b9009015000c25492cb5265f9250125e89255102a578cfb202eea12048001a51a6bb4090000203900c83206812d26010000014080350b07ad228cc02000002001, 0x42a81721f6036000028040320d07224c096162444d705871c0a84734277c1900000200c020051c871c0c8580689300e955096ccd794ad910b48012c84690f4034608ba694cb3e53420a51ad08054da97e36944c9b9240df, 0x68161262d20972b599832049458660524a0909b3ae0326c24d71bb6180f40d9a5314fc80d800006092900cc036a801091083406c002663ec131716575409281e8e05c608400024a2c331232ca478b800da50618c243e83d, 0xa00e6b9920680d42c2d2910084aa82c38e0c80b2d95e549425a6d4fe060220410da1c1700732fe584b82c2056130883d206c000028042f85b5d98320000d42c03425c71979021000004020039ae0096423487a64872019, 0x4680361ec2c00d1c911c990360d94f80fa8cb6d652fda8ab5290958c72b642a0579f837e99d00a554d41e0313c2c0890aa0578af49a03e0360010092d69a0f800001a8cb6c2b8542b07c2a2d18a51490590926560f000004, 0x375141f8361ce3e80d8000060110145f01f514f0ad906c4f8b681c07e0000195e2c495c1b0000a60840d80000201002803018008034245911d514a3487a0b806cd701c8c5becdf4492000801b8be80807000006004012c8, 0x4068365982d0000040180c00c00a302c840406caba1e0131fc524865ea86e4a01b000010008033fc01a1221559006c16a248b53ce7027c0360000180440517c0d8e40320d02c0532d6b489705230e64c1d01b00000d0145f, 0x296694c498fa3700e109dd0940001a8212aa1cc2e8460000040180c5906704b2c74508ba6f83f0000040180c5908b0ef19c06c000008070060100342428f5def057cafd600012c80130f57aa3304a0b6c358205a0026bcc0, 0x6040c5b82a003c4b49a14369a0b00000700935c1a0350b0084161bc566b48aa84a03e9b5330b7a4e0b00000700800c008350425542c2d25666f01a47910a1104081d0829fc5bd200301f2810464840ac339f622094e0c1ae, 0x1c092205a260c6000720190b00d12604b6668d42382a5f8898682480ba000878bf4901280000400e161692b327408caa852326661ce82300008c9b0230000063c82c53f5196daca49cbf6a2ad4a425631c83c0a815c0bcbe, 0x1c80641a24c09608c0f84a03e000020070060040c8344cc3902c24c096cce56ad25671e549273094cfa756430ba64ccc0635407d8882a20cb02c6e9dd4905f8b016a79c128001541a4928328000686955130209995d25105, 0x404554de1c22788d42382a34a628cdafc4c08995fb0935cfd00d80000e0100080300d090a3d77bc15f2bf58001c030012c89ae8540dc724460b4c915706d0b01fa316fb3ce4ca249be0b0720190681612601f19807407000, 0x4212d59cee3787097919f03e0000380301717d0114a97c3900c8340b012d5984966606c125160a4941b3ae0330c24d71bf6180f40faa03ec4420e01b00000d011a5314fd00f80000e00c720190b0acca54be06812c05c5f, 0x801c0180101401a12147aef780060025915f25d00e01a8b2fe03604a6710d22241a96e455ea01652a2fcbe40406c0fa9fa8cb6d6524e5fb5156a521c720f02a05702ec0818b7054007896934286d340700000e0d01a858, 0x87a0b4000010100140200300d17401460306bf40701784859eb400a018b211422244f39a1643dbd46640a20598b1e50acdf45d3ce6781032917d0103c0626acde9b97d408c0000301801a120093395cd18a320713b00b800, 0x4967d70da980266acb643d01a87a6c01300073c432ef2a003d6c9e302604c002dba8c19e9023f01f8ac09ade580ada9ea5221aad01c125356b2409800548ad0a79255f6be5649943066e5ec8380000040180c004b2116218, 0x25ad413c90a770ea86b03d00000c0095897d5156dd460180080342446402c12c5f0660502b9340aa88c1f4a00700000080300d1740146053e9386e1832b12f8f82d4a8abf56dd46591462944fb16473d1ca3f20c386a8e3a, 0x35648559aa019e9d15e2bd49790c3a83807b17caf03e4677f11025b2c9340b681c070000008030180096443d01a879624d845d8301f00000601ea2a4a2b12f807ad9c72b297ed21246b6c01006404155b215e2b20cd11ca0, 0x97d8e56d80e018018ab82d04a0500999c0701801c000002020028070060100300c2ae0b41281401eb64b9c75594bf690a5f29e37e99d00a554d56a2fb2b12fb1ca9f49c3721216701d5a0050028c1175640db06278581263, 0x590a7c07a5f5949397ead4a438e56c8dc29ebec6f983a674029553504655c1c02d04a0510681307b398189943326acde9b97d404c004e64417f26721d43d3141e80000603d6caca5fb4852f94f1bf4ce8052aa6ab517d958, 0x2e01a12167ad0028060028c11756415705a0940a20d0471d4a54be4da07d7903e4677f13e2204b7230b21f89a00cc1d81f000004018025917aafe43d01a87a62823000004040050060380b80684859eb400a01800a3045d, 0x1800a3045d59004c1a0350b01401095503e8a111227bd539a1643d02881662a155a46e26fa2e9e733e441c70b20c80b2f2a4a9b53f84111a27c1c013000b293f85e14cc841c0000100140200100604c1a8212aa1601a00e, 0xbd539a1643d0bc05102cc542b37d174f399e1640a8244ff4812161e1502344fb2102a000028041c80642c488068930259b838e054239a13be05400019068930720581980740b00000200c0400400a0380b80684859eb400a, 0x49812e56b3302c054ab82d04a051068238ea06c1f233bf89f11025b0c9230b21f89a1310198590a6108123670140000080800a00c020131c80641a24c0b012d99cad00d174014600a00380bc242cf5a00500c5908a111227, 0x30e68600814000004018070080140520341601a1202fb8570ee200c004b202ddc599b35d14a3401b0f65782e45c8926f8130015a26100e0000200280400200c06006005182121678bab200500ead005c098e40320d02c050, 0xa4634284240356dadbdb8b721a2d2da6b5051ebbde02cf3ce592290288326f83342e68d11d89b6608ad8d8204c056bf58002a0016527fad15b00a8870b227d0b0389c0054005bcadd6ec0a8000060142c07b2d72203c852, 0xb4b69ad400c591396f54e698b7f02f0a6858034da81545c0c26fcee33af881b87a648054000080020100380500602905a0398a009645eabf80361ec2c9cd3940345d0489fe300191c81601a0160934825f04b66690b0f08d, 0x2d2f82580a31a1603d80684859d05a0301c00a3045d4f88827048c9dc674fc0332d661e0001a0000040280700800c0345d0489fc014600323902c03402c126904be096ccd2161e11a0282918d4a14583d85040682e12068, 0x2c3925f058096ccc24b674cc9418480a0a463406002590874dd15706c89d1200d3391b11937d9e60522f9ae0a2171240140000647205806805824d2097c12d99a42c3c9fd6fade0e006c0000400e020028010060641a0e4, 0x66690b0f08d014148c687b0a1090b3a0b406038062c802a06afe43d02935e6c0170b227d138382ae06d0d9f89c00ce7719d2d661e00015001878c921d1435a26c21b0b32302f0a664206c000010060900d819a2cb8186034, 0x42e68ec481b00130abf581b000540000100601c0200501480d058068480bee15c3b88030012c802a16ee2ccd9ae8a51a00d87b2bc0a22e9be0500000100801c0400500601a2e8244fe00a300191c81601a0160934825f04b, 0x91071c0f85d342188118000060147201438e0642c4880146ccaa81697c0d025b335e41ec2481300c00a3045d4cca714eb67180694c83e33420a51a8df05433699d00a554d72b0be58aa8ca6895c8a131702e402407c00003, 0x260290180c590068134f39a28bb0601a000016441c73421881300000201003803010014720142aa0641a01697c12c2c01300d090b380a41680c07147aef780012c8af95fa6b815b001dac15fc8590f41102e03737d124f3, 0x460a6fe4f385807c0d00000801c0400500200c0980684859c0520b4060393e2209c00a4000010060100b0e40285540d05d04604c052030180096423345d0b12de0c03f3441180000200c020230280641a0e402d2f825858, 0xc030028c11754e29d6603d872b4305e002bf58005a00000803018b227348c44886cab8290000100380800a0040181300d090b380a41680c0727c441230118000065acd6c1403e000008031c8050aa816004b200d05d, 0x801c0400500604c034242ce02905a0301c13ecf59fb4051ebbde001800a3045d1c80640b0340b01425f07b096050aa9b30348c914cee384094ce5890456080f83344621c11cf31601d01485e05a1641785d31a675f1014, 0x33209418cfb39e78cf43f9046000018060051822e9ab37a6e5f5025000010038030100140a00684859c0520b406038014608ba0d01a8580a01642f02f03421420a7f11a27c1c0230000d4109550b00d136d275e53f00d000, 0x44e86cab81700000c0381401482c030028c11761248c3f00cc0fce003e000138350b0084d99c20f73b80f81f000010038030100140a00684859c0520b406038014608ba08d4f80f4be9397ead42b18e56c8dc29ebecc1994]
private def c_0_5 : List Nat := [0x764074000050060d4109c72aa1624407b3660d008c5f4042142208103a1053f826a400603e50208c908158673ec44129c1535c52cd299531346e034203c8074000050400d42c1eb022044000070060290580c02e08e7301f, 0x5913980f9644f886efe15787a035124679e60462fa0203aa7d2fd465b6b29272fda8ab52909583e01502d4be28b4a2ab95a1b60c4f0b70a2a4840f2bd26e4b5a701e0000141a0350b0084d987b910554e381d4dabc8b417c, 0xaf80b6c142c04406c0601f46537e2d0118bf3b406c673240554fd465b7514ac1f0c7216a5f145a507841025e02a00001afd0626f40345d005180d59c309c080000033396240f80000e0100080301480c0bcd702882c06002, 0x84859c0520b406038a3d77bc0030012c802f5f26b82db04079105fc8590f40682205c6480dc6703e8ca6fc5a4480540e8150000100380800a004018140140796400684859d05a0301c04d105fc02e00a1e82e9ae51ebbde0, 0x200c050068667fa38010848855642200233c80880044a0455bced45e0440022545cadc08800010014018070080180146084859e2e80a41680c0701302805443cc63f088019cd10220280000100801c0180800a05009806, 0x200d6400200d090b3813ad11dd11c8244a9f0054333fd1c0074d80165da768140000040180a96a0096420c9720466c00d4668d2fe4f244004c0000300202a5aa0c00d0ccff4700050c5640100237f25a43d40e04400004, 0xc0280146039d2fa199fe8e12d62e81553e03d2fd465b69397ed455a87c31cad90be1506e14f5f660cd118e02e0c6940b212429d9681500000c054b500c00a3045d356720da3e802e0001a0350b00ec25af202a00004005, 0x1001400803008028034333fd1c25a80c005182121678bab2009d688ee88e4127c44a726349921c673804c3d90d2f919a349e40510aced435302438151c8064aa8400681403205609a1754e29d3b039478b4202600000803, 0x9c13b5bea2e2c86726220f41b2cc0980000200c0980a00d0ccff47084931a6c00b2c93b40d8000020100181301401a199fe8e000a1880c848b22fe43d0288540821e40f3ccaba2e4492a662205028000024c69a31d40a000, 0x90004e18cb58c1176464e03f083e59caa40806e4200f0320f16c95e2da5ccf081c03600001801008028034333fd1c2122150293800d8000a6330588140000040200301401a199fe8e000a1880c848b20098144f806d0a810, 0x45c8c679cf2338b1e1e83644486a4001b0235a2474c04471a64a0e339c0565f0e4032100aa8340a01902b04d0baa714e9d81ca3c5a10150000040180400e0316400684885676a2e00402a199fe8e00411899c58f0f41b21a, 0x84859d6401b4668ba1eced46402cce00e4192e502a0d98a06c0000800a0040181501401a199fe8e1090b3ac89e73ca682254405d8074ed01606c0000800a0040200301401a199fe8e12d4060028c1090b3c5d590854084ed, 0x538a74ec0e51e2d080680000200c010060150c56420501a02519a34bf8836795ea012000008030260080300a8632d4062c84668ba1eced9bc8c91219c05c835024b903a0000400500200c0a80a00d0ccff4700050c65a80c, 0x338e56c85f0a8370a7afb306638d10170634a05909214ecb404800006018050028c073a5f0e30680d42c04b2aa0340f01a0ba03400001006028034333fd1c0b59ad84861c4201e00000c054b50ac1900345d00518028034, 0x131d514a3401d3b67043d4188c65c99c40a8366280900000401815026028034333fd1c25a80c0051822ec24037230fc01d9e73ca681649db3791900b33802563a279731b1021ce9080354f80f4bf5196da4e5fb5156a1f0, 0x8667fa384b50208780a4f32af7e51200e00002002801006009640094f97f21e80c02686cab8060150ccff43184859e2ecb916081642d68c1a67106a289cd3140880d0000040400400a00c010060150c65a80c84859d64015, 0x5b21686e14f28abee9418331c678189ab3866d1f381100000c008040129f1645fc0040180601343602a199fe96a035024854472661e9578e10c6122059ae8540800e9e60651722405937c0700000200c012c8bf90f405006, 0x30e6282381500000c0395e2e6eb80a0000080040180a96a04c06a0400401a18ac80129f2fe43d01d0ccff4708497e40580c8eb3cd174a940f35e454ec43721511c998c073a5f45d53e03d2fd465b69397ed455a87c00ce39, 0x680d42c0500c212cd69bc2aa5ad59af20280540bbdf46a1741429c53a3947f8ca6880200025402e05c0019837879def8170000040180601400a3000d39d2f81a8340960253e2c8bf803009a1b8667fa5aa0490a88e4cc70, 0xc72b642d0dc29e5157dd28306638cf03135670cda3e7016000040050020100180701c018050028c0034e74be96a04d020e35900253e5fc87a0310d9578667fa3843184859e2edf98ea02d144f3ae68ba764a940f33447811, 0xac7ac309554ee1754e29d1ca3fc78b410100000080300a01a120094f8b200601343655c042249e68a51399c4633b0054b501a812199fe8e00426b80290a88e4d5fc933180e74be87b1754f80fa8cb6d272fda8ab50f8019, 0x4030038bf1c1010080000082180600000c030028c0028068e339d2f80425f0800d401000002014018068480253e2c801804d0d95701089279a2944e67118cec01400a3000d39c38e199fe8e12d62e80b0680d42c050, 0x1202c030350b05ad6919330e0ea27a159497d9194e70c20d17903b02c12426824a4093199a42c3c1582280e0000300143001a000040090200300000696a02c0000801297c1a03525c1025f018090b80050000040127e809, 0x40301a8582d6b48c998707513d0aca44388ca5120701d2e402c2fc151ba1ec7f7802640700000a01c030020080240580189e856522329cf612d2da7b516aa515f645e7a51546db0b6b106ce500a0000080a00602001004, 0x53a9ba526271bf7d91953320339e80061a554d72b0be58aa8f2284c5c0b900917900a15878969678028000040120340300100403227a159488ca512074392e402c5cc151ba1ec7f780264028000060200500401a02403001, 0x603caf00e0000380480f0085b40800001c03c0397300e0000501901e000072d901c0000500f01c000050080040240200100c02c1a0350b0bc81d8164981259980e46a11c29508054694299556d513d4905d6d28553329c, 0x40e0240000694403c00006003290070000080250a80400002efc80b00000a2780a00001c0280500001c050070000400501101c0280000f0120387d00e000020018e70220000500f3c2028000100120380401c02000007008, 0x1800a2d80200000d0100300000617001000006368100008bd1700d01a000064f301a000034a300c0000500401c8c80780901b0900420d0200e408808000030010c5022000015ef0200000449d0100000121c01a0000480d, 0x1c028010020000500b00803afb23201e0240400601a04000803b0b1fd108028d87f000800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 1581345 707360 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2420 92 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 707360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
