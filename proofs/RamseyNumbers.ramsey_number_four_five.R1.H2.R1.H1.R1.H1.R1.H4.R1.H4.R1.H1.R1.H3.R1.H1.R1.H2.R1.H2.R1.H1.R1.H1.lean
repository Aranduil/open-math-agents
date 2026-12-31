import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private def cube_s : List (Nat × Bool) := [(141, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 666115) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x456710004547101800f38b0c06528b, 0x5a47100045c7100045a71000458710, 0x568710005e671000526710005e4710, 0x4588100045681000454810005aa710, 0x5e4810005a48100045c8100045a810, 0x5aa81000568810005e681000526810, 0x5a49100045c9100045891000454910, 0x568910005e691000526910005e4910, 0x5eb31000569310005ed210005aa910, 0x45a618004586180045661800454618, 0x5a4618004606180045e6180045c618, 0x5e66180056661800526618005e4618, 0x5ec618005ea618005aa61800568618, 0x45a818004588180045681800454818, 0x5a4818004608180045e8180045c818, 0x5e68180056681800526818005e4818, 0x5ec818005ea818005aa81800568818, 0x45a918004589180045691800454918, 0x5a4918004609180045e9180045c918, 0x5e69180056691800526918005e4918, 0x5ec918005ea918005aa91800568918, 0x460c180045eb1800458a1800456a18, 0x5ed21800460e180045ed180045cd18, 0x45a520005ed518005eb31800569318, 0x5e4520005a4520004605200045c520, 0x5ea520005aa520005e652000566520, 0x4587200045672000454720005ec520, 0x4607200045e7200045c7200045a720, 0x5e672000526720005e4720005a4720, 0x45692000454920005aa72000568720, 0x45e9200045c9200045a92000458920, 0x5e692000566920005e492000460920, 0x5ec920005ea920005aa92000568920, 0x460c200045eb2000458a2000456a20, 0x5ed22000460e200045ed200045cd20, 0x454628005ed520005eb32000569320, 0x5a4628004606280045c6280045a628, 0x5e66280056662800526628005e4628, 0x5ec628005ea628005aa62800568628, 0x45a828004588280045682800454828, 0x526828005a4828004608280045c828, 0x5ea828005aa828005e682800566828, 0x569328005ed22800458a28005ec828, 0x45673000454730005ed528005eb328, 0x45e7300045c7300045a73000458730, 0x526730005e4730005a473000460730, 0x5aa73000568730005e673000566730, 0x45eb3000458a3000456a30005ec730, 0x460e300045ed300045cd3000460c30, 0x5ed530005eb33000569330005ed230, 0x460c380045eb3800458a3800456a38, 0x5ed23800460e380045ed380045cd38, 0x456a40005ed538005eb33800569338, 0x45cd4000460c400045eb4000458a40, 0x569340005ed24000460e400045ed40, 0x458a4800456a48005ed540005eb340, 0x45ed480045cd4800460c480045eb48, 0x5eb34800569348005ed24800460e48, 0xa9062010990620108906201005ed548, 0x9946201089462010b9062010b106201, 0x9c462010b9462010b1462010a946201, 0x99882010bc462010b4462010ac46201, 0x9c4a2010b9882010b1882010a988201, 0x9c4c2010bc4a2010b44a2010ac4a201, 0x9ca22010bc4c2010b44c2010ac4c201, 0xb5222010b4e22010aca22010a4a2201, 0xac883010a48830109c883010bd22201, 0xa9ca301099ca3010bd083010b508301, 0xb44e3010ac4e3010b9ca3010b1ca301, 0xaca23010a4a230109ca23010bc4e301, 0x920c4010bd223010b5223010b4e2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac9040109c904010bd0c4010ba0c401, 0x924e5010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e50109a4e501, 0xb5125010ac9250109c925010bc52501, 0xb5225010aca250109ca25010bd12501, 0xa25060109a50601092506010bd22501, 0x9c906010ba506010b2506010aa50601, 0xbd106010b5106010b4d06010ac90601, 0xb4d26010ac926010a49260109c92601, 0x92507010b5226010bd126010b512601, 0xb2507010aa507010a25070109a50701, 0xb4d07010ac9070109c907010ba50701, 0xac9270109c927010bd107010b510701, 0x9ca27010bd127010b5127010b4d2701, 0xbd227010b5227010b4e27010a4a2701, 0xb4d28010ac928010a49280109c92801, 0xa4a280109ca28010bd128010b512801, 0x9ca29010b5228010b4e28010aca2801, 0x72c8311072883110aca29010a4a2901, 0x72ca3110728a3110730831106b08311, 0x72cc4110728c41106a8c41106b0a311, 0x7b94419083544190730c41106b0c411, 0x83564190731641906b16419083d4419, 0x6b0e5190828e5190728e51907b98419, 0x7b94719083547190834e5190730e519, 0x83567190731671906b16719083d4719, 0x7a906210729062106a9062107b98719, 0x72d062106ad0621062d062108290621, 0x7b106210731062106b10621082d0621, 0x8354621083d062107b9062108350621, 0x7b94821083548210835662107316621, 0x83568210731682106b16821083d4821, 0x6b127290729272906a9272907b98821, 0x83548310731283106ad283107292831, 0x835683107316831083d483107b94831, 0x7a928390729283906a9283907b98831, 0x72d283906ad2839062d283908292839, 0x7b128390731283906b12839082d2839, 0x8354839083d283907b9283908352839, 0x731683906b16839083d483907b94839, 0x7b949390835493907b9883908356839, 0x7b949410835494107b98939083d4939, 0x407b989410835694106b16941, 0x3c00000034000000240000000c, 0x124000001140000006400000054, 0x17c000001640000014c0000013c, 0x1c4000001ac000001a400000194, 0x204000001f4000001dc000001d4, 0x574000005640000055400000334, 0x5bc000005ac0000059c00000594, 0x89400000774000005e4000005dc, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0xff400000dd400000bb400000aec, 0x1ba4000019840000176400001544, 0x4350000046d]
private def sub_c_0_0 : List Nat := [0x350d40020e0d435001f401deb841e1844af00c6a5ce120020e1a86a0020e00c030020e2bcaf0020a1ba110020a2ce100020a01c070020a830cf83c0083a0c830008260a334cd0020e82a0a0020e82609, 0x1dc59275771840082a0c16c9d002098285916400838771dc0082a0e1849d68c610020a186140020a1ec7b00209828892240082a0c22c8b0020e0380e0020e276130020e820d535400836088200083a0d, 0x6c1b002081e4790020e8208685c00819e2786155ad6f214a167e160020a284a10020e8348521400819f478407049c067c6b854008346b1ac0082812048008183578a1381df47308b226111ee141857e, 0x858008260a38ce3001eb7d2107861181da72fda562c7769c0083a082fcbf001eb7d2107861181da764c7969c00819d30d40e0380081e067d1e2785d3350d584c0e1861685c795ac070481b6dc0e0020a, 0x834b02c0008356b32ccb0020e82d6b00207819f474ccd83e12064491649d69d830d4190020a12449002127d00783ccd7861181dd3039a738e1670c77114195ac190020e064190020e114450020a830e5, 0x3c363596c670875d0008356b21c870020d5acd635800834360d8008340f03c0081e067d1eb785d3700cb1acb0011c25d16c364c2119a60100083446118008260a308c2002095acd9364008340401000, 0x2090441100207011b7069d311de11e4e0819f47ad6e0a5762fda5351c067c6b5b000828290a4008201a068008204711c0083a08380e000207819e174ce31ec49010d403c365d16c2140400206785d3, 0x789e174c046dce011d6c22614069812a9a300cc95bd87154040020e834551540083a0d324c90020e820aa2a80081db7069d311de11e4e0819f47ac590a56d04574351af694af068007d1e17019e1ad74, 0x278390020a0e41b0020a830da068008260a3601900207819f47add30640406c1a380472a8af325c035036695870a40400207784190101a1e4e006e0674daf35061854aa002077d00706db70680081df4, 0x819d30101b2780e066077d1e10e47a6d9ae380aa002091e87a0000403e06065f47ade12bc031a8c96fc390186d5c89e002092c86d0020901806002091b43900206049e2285d306c0f0d8395c00f0020d, 0x208830d703800819f4789e174c040641a06ca103c9e038aa2c99b36070241bc33404001eb789d3240255f8900020e094250020e24090001f47ade166d8a1c06d6f0d80020c1c0700008585d9e2c800, 0x7d1eb0186d5d4060020883088220000109e819e2040d581df4784600e47a691ae3809f00209180600020603de2041d30dc90278115c49e002092809e002090e090002080dc370020827c10002080400f, 0x786070109f2807727a067881074c37355ae600482a800824481200027a060380f355f47ac6d018bf285a803c008220c304a10009e8180e355eb280d82fca0002060380f355f47859b1c0886f00628000, 0x9f819e20101074c377d1eb0a06d60010002090a028001e17d00f1a9eb2bc0427a06355e2244606289f0000427a06038d57d1eb789e127ca085c0f6f0aa1c0b52459503c008249124400830b52d400, 0xa1952a8008306218800830a2288008309324c008220c330a00020801405002082c410002081b00f0020e820ca01000819f47ade1010d50389e03caf00c6a0418a6a08927d7362c1200c0082a0c3109f, 0x5f993248070020a248920020883058188007d004184a08183578a1381deb7317f24ca2188aa180392287a689831dc5a16578180008256b1685a002095ac8a228007d0057ac107300f280048180660c90, 0x20c0ec3b001f400ca001207819e1224392287a6f1ae0381a048e0181c935861002088399c684861800083a0d37c1200003819d33540701c008183578a137d1eb7300403c1001461180622756e01c12, 0x2248a180030020601c61045d3241f400c057ac107840f280040196d1586260c030020e82056158007d003015eb041e103ca001206789d3184066f03b2888603992184007d003281eb789d30a09160886, 0x5c451193d85e3d51303491000053dd150880941d0856159028860000309061001cc3a8240002408d0908c0000c0704400015084242201c0000c05018004110541823014007860601c61064d927803, 0x2880017c5e24405024d04255a444d2029073ac731d0fb2dcba0cc9224d2a52d4329c1c5309e0007f3e51f0841853093001375041c530134f4dd371272480056d5c340910008624486000914591817891, 0x424d11ccaa24d372e11e304c4238653ed2a260534b093000f947c17310000cc973ed2a198534b0c1000930ccfb198804b093000934a94b2b46510d2c3e48005d2724c00288534b14d298aa0012a52ca5, 0x295a43cd73681f14d494a94b294d70005f3b471024f23612c5351c2b8a910cb64a93a490823680002414534d80000a1d8f90ccbb3054907c1e518d70001505940304002785e2440541ceb3c0080895a, 0x1780a5690f34071428da1d8f90ccbc2ecfb0052c200845253a0554036c43490010005e43caa524da4b0e82012a3ec670ccf9368002b8664a8fb1fc333e4da0009308c05088d7420d70005f3b45e0255c, 0x2789308cd74240a5690f020ed3c8011c6002ad2c14c3310c97004002a92a4749719cf925c0024c232785f244054240a568083b4f2368430000a1d8f90ccbc2ecfb211454e81e28d4949015375400cc00, 0x794917c004a50f1414d1004449453000ae19d2c3b4fa0d03310d2943c5010c0052ca229d2510c0020ce83ed21524160cc000160121a020920381205735ce73df57ddf87e5fa7edfc7f5fe245ff1785f, 0x44091014233b04302022569090284300091015080295a340433c85c17c7123d0a19d291414d1011d48c30050fb10c002b0ad4b0541413052415100a249c8119c0010cf23e83414cac2b52c150334c0a2, 0x508909080214e1453109a17c000144417d4b47c200849a5144400023081074242208000088fb0206823c4417d4b20d2c4ec721012548c1319c0029d25100dc5005f001114ac544ec401112511000, 0x14433455a3400841d0808cec3c4763b4fa14cbc0d0ac2b52c150334e4a54954929c1e4c043000910151010d073acf8020220c15a424fb2e0673b0442310c172004445f52ca705d4c4fc1c2689450c43, 0x17c0008808238653ecf00c0531fd37100675101c3a541534b714c00088fb314c824867000223ec300214b1101c14d37140542dd3650c133213e14c004b14d2a054000403712714c005312b29c4400091, 0x2a14b4e4bb2340001c05028d11cd0744008088533b05f52c17060444991e070b819cdd4f88c3ec742105414c00320c550c8c001271d084534670000702907014200852b110ae17d1f2e09926931510e8, 0x73df57ddf87e5fa7edfc7f5fe245ff0044314d5a0210708cec3c48d1943400400244d1568081d8ed3e8340d0001955a4a50f3407f1414b4b14d2a065000652348e014fb48921088094200a4a47f07d2c, 0x14d3e1094b490bb36d465152121043000150fd3852cbb14c000140841c07028d0448ad4a41e1a0ee07cd81514d0583426c8d5191d318430013d4e4b61fcfa48c710d0000160121a020920381205735ce, 0x4913c1c4b63e88d0008d2f0c84a9463a08d000d03e93e51471490db5348407cee23400318c7518e807d2a3b8bc3e94521065000070140841c0a08cd0448ae2b4f24a50f078433b0f913c2f0c89b3e871, 0x24800078e84e12a2ec8d000050210708cf910cf101c0a341125241e1948d248b60c8bc4f0ed3c92a1a4e8360ee19400448fa4f842378f25346907cee24800524d0448084748d2ed2a3a04f43c663b8d8, 0x498ed1088d000150288d2992943c1e13c5314c000140841c2310cf101c0a341123e4650548d2992943c1e13c53194005348d248fa24d44398e92112f505212548d000c631d4024c000c8c83b4f248469, 0x43c985189614d302aca9801254287114c00208523b453000650140841c2310cf101c0a3411205453234924a4a6534e920c333b89807544504b60cc00248e853492000dd2993943c4f248004e52a1d476, 0x434731c4002388f20cf82e1462e94d270a948065001114ac5214c0001c05340084490708c0a10cf1194335241e14d2a1d8fa1c4bc10c004a8763b4754e48d1050e2384249471001493407f3a04f4754d, 0x2b8d114d4b2a03f1c4f84dc742014d1c4000bcb8311381c4003440a4412a14cab800651a4712a44f3acf80bcb83113819400198731d0f05344f1752e42c7e13c0014d4c480213a452270f9518b80c4f8, 0x311434fd4031471000070290734405440ae1a12b3b01c17d4b2a017060673e0b84fd402305f000734986719c0001c0a41cd1194ae1a12b1c4ec17d4b2a01706138588b8210f84987319400028ad3c068, 0x17c3f4a82014ce7144ab1a60013ceb3e02f3e4832050d42c521c94c534a90040014cab1984f4b8a90714c13c0017c0702907344052b8ad1a1114ac533c01c52ca80fc421c4f84dc742014d0fc000bcb8, 0x7b02f3f8fd2b9352b1320fca3599670544300164595633703f001d07442f000037d4017d80100007090057d60121a027ddcd80df873a047e5cf815fa7edfc7f5fe7fc91004435680a34507088ee3cc65, 0x1889d5f43a168535ec6b215860105f6f1c135065000612288906457670d517c001848a22419365a115c008356b15c530016b0e83a0000341c2373d01408fe3f49a13c001840304401735ce41c237b5d2, 0x60c7500061004d50d59f60c6b011bf1cc001848a225a1670d51c4001848a2257d5e0561a400184661948a224010e853620c91ad83158355ed9c06c680006122889168595f5781586600061228890043b, 0xd5039bc1a400184011986a214652288906c5960c550d5886f0cb0386867cd61a00082a08838601b9c26f4ca1a0001846522401198681a41b1c4d61cc75039bc704c9198001840167c6b621bf15404, 0x1a18332c5562057000d915dbe038680006119401198851a8681a47132c75069bc0d5836145a198001848a224736847500061228893583a67d7d0dc7300061228891c4d4359bc1801a1c4007059f06871, 0x8302b0ac001848a225855e09d1c4001840115c0f1946632cc985c8a225bc0683b6703a614560958b0a61062468001bf7040e198001848885c8a224d43599c6741a194001840119466240d915c5f3546a, 0x351bf700191a0001848a2240115e1722065240193659c0d46860d79324536206500061228890ec9d0ad7865c2a1a0005ac2a0a800184571940103c8885c66324cb1acb01a0351c45a60c3b0ad9119400, 0x681b6758d0e8255e08000061004b51c08a1acb01f81a675913587e00061004b01accb2d47083ca022889670d60e9916403b0a579624561f80018401350d50d46832c6b2c1910683b709790e875000d5, 0x387e65c730016b2d07e000611d61721401194a0224d61cd9f164290dd902c026618730020d0982600061004652d47083ca0228891d47e2019c358d90e9bf0398d095795e09d1d400184012d47022889, 0x3546867cb00699119400184011d46a85c85194b51c20f2808a224730641a06c8165cd60e9915f4b00ddbf1cc00004800a87e6a18409481002095acc320000184011d46a85c652d47083c8a22473685bd, 0x6106c1a064011b4cd194d4354352c87522192678a109c101adac61c261d4008202709c00185a0654870ad795dc5a1d4008256b3387300061004650e4650006122401194a083c702d475216171ccd4, 0x20d9b654852d5a06f8d61d400184011946d064752041b06873334702208b20ca1648376f83a16d7d154875ec830020c829846145b16c001b4736a0822bdac6f8d620c0083a0d2f882000611a8af62881, 0xe88116c55158256288585da05e88b1657b23400184750046d1cccd195bd1a8042bc81708900dc836a58b0a88b6259d274875dd7c15483000011cccd27c296a9890a883000610046d1cc650641a1d481, 0x6f5c2010830006100465334731b47520c0e238d63643a2c88116d8a09491000612808d358d97006b2c18f238008220c828cc33dc223400184011b46520cd9234702d59520c00184011b47333465358d9, 0x1cc6d1d483350d50d48e1603a16cc9011c01600018401194cd1cc6d1d4833548e0d4d47080403c5b14c2a1b08767c3822c580020983208678385f17a16038002081b0b16506c00075004733348303891, 0x36483239bf03c10648a0308287041a0edab6202623800184d9358652c8011acb06798f220286803b5dd7c1548e00061364d63540e1b4751c069198c920c00185a066c851d400010a01a46d00065004cd, 0x4c932c6b2c1be0683b6f61184094664275e97b164970006185c8862d7c0945a6149400061245bf32c6b2c19e220926801a24400185c284610640920006103c106799221c80650910006116065004d6, 0x2389125c363501a0ed88168590a0812506f1f8601b86c22d8709c566497985c6c0020a1b8b36586e0016b1bc6f00061005bd61611840562517b25000005bc2bc81200286a9880ac98000610d8d423865, 0x1bc7e1685961c27159945e61720400184011b07019458238913508521d9b0683b2347e630255dd791686e00061004651608e24436350972601a0ec6c6208521c5a0a18a1802522d791b0001840119458, 0x6aa17350382080020480668910020d5acc020400184702d48d1bc7e65c6e000612385819401244d40d86c1c0b51b88166d9585c285e97c1886c000611b8011b07083ca019458238910d81a0ec8d5f0cb, 0x160650046e09c8822d9f0d8975e988188270006c064902386509ca127c2b6b57c204366ac27000611b0192408e160650049165c6f208c26b4bf09c106a8d4248b00998609c00184652448e6688209998, 0xec9d0ac6e65d782007e8459816caf098001846c06490238581940109c3b2057c154360997785c6a6399f60c108448d700cb04000184270ec6c06490160011c08822d9f0d89762081000611b0192408e, 0x22da10400018410214011ac6c240581942609d885dca015986098001842604087214011ac6c06490238580ec622742b1b99d65d860d42a1f8045e05b8442700061040872146c06490238650045514d77, 0x3249819836098001848b004700400e0dcd5238261bdbe1a8042bd8b27c29841aa6242a098001848b220011c010038373548e16065670851a8696f8901f97a658530a57d098001848e1b0190408709888, 0x184011a8c9010af6198d1542b5dc2a0006183cb50a1bd1a8af63429000611bc7e65c2800061098100383735458194011d59b0d88585c6a5e8690a0b565427000610400e3548e1606500470098191b469, 0x4bc093605457c0200143508311b000171124c40902d285514843cd30503c54162008020011a46d171704f00061735ce0044313c651608e040d50dc0e09827240190a42a6f87e0a09f0ada960c2510c00, 0xc4c15255d4dcb90509352c411b0001493650c140c94d484fa210540005c3dc0500809448540080015143504c7150002552f4b8ad150000240b54c090004f08cf51745c3dcef01c050781f0086c25528, 0x1300001c051404e024130f5624ec3e230304f8090015f578170240013c07015073d8231704c3d4f7148020241e07d3b0515f57841008001484c41c23014091502c3e86c3e48f484140595d0240001c05, 0x20180b440544521b0f8294544a402001103c40c1b00001c210141c0244c08c2204c3d148f84dd410b45454d29020a25440c19c0019c7454854000ee3ec2d0b4000c02e50052000170f94b4e5494dcb9, 0x3d919178f51300914840525603794b4e4b902400179444dc400241c4414b110085504d5353b2f409000d134952070004a5552880d0240013c07014020881c3dc5c4645e3d42308409130675215f4d95d, 0x2c001700701549554160554a589610cc1d0f1480700013c07014093dc2241cf608cf51741c43d49554a20581534d4d5481d0cd530240002c0a0701605552070004dd601094b4e4b90700013c070145c, 0x5181c0004f01c1e138f402c0013c050240b3d423081073d0223dc1c02400070400f9625844d04d5e070004dd600c02e04d465744d070000244f01c05174513d119170f70700b0294a55c15075605743c, 0x780508807080170847f04c3d3113a4ecc8070003e13c1fc2d491e01912c1d0725382100050078230142217007529624e1610303d3782e4f14f3e02d0207f445242a4724b020000400f962078000c02e, 0x585302a417000411096105800054165880d000310c945030000240b13c070145c3d919178503d41c078080614b0300d55808000070154c584080341753c08000130f54c4e94d4ecbd0780008c50070f8, 0x51c3201c0013c07015dd779df0080902c083dc2241cf608c1f3d40c3e40d059391fc0a0503c5353b5313a2f4020000c17523475e0028414f42c3e8634ac341d94f02800529624e00a43c964c41702800, 0xfc13599670543e3d002000030450708c4313c023d8f51743f4583c599670540700024751d5218ef759d700807021da76ddc00800761d9020000140708d073d100088f740c3001c0013cf54045d0c519, 0xa8296f87e0a09f0ada960c2501800008010200601c09044037b5d20fdec0bc133fd6659c153f0ad291334d0ab00c0001c060880900008008617380800002185cd020000080100400018070440313c02, 0x403184050140081c0501de33bde4795e67b1e77b9e87bde97c1ea7c5f27cc083fd2d07405000052ac953f90308808001685a56a39c0700006021cf0180000c01008651608e0402609cd50dc0e24019, 0x1c192400815db10240a020008304b0280000461014025f05514d7760e171de0f6f5af1bc7b1257d0240000461014022820f619af14c7b1257d020001848521d9d01c0000c01364196f9bd83c0600006, 0x1dc45229790340000c02014610e80b6c07766d9d2280c0016b1280b000610040300808334730e47566c363588585dbe6f57a2801b16989024000040602073020000046100c05008d90186f6747785ccb, 0x3009bf0d9876185904000004610140300837020091b40d32c6f0419d1ddae1207a618750d80d0000100c61014d620c7a6b9b3048100000100c05008610dc080246983c6d0318906c9d125bd6bc83, 0x180000403008610140d0246211c0c32c736f0a06fdb60d8d61207a01d7c02400004030140202447188560340c614a083d8406c496dc0c0000100c020140d025bc2820f040cb0318906c496ddaf38009, 0x5e80c0020d1e00d0000300461014021bc7332cd9064900d4d5350688460f685831e4626c9861180c00003354090000335008000011840500803034092401936406020731bc5618847181838447b281b7, 0x390150020d5ace10500000c050040218435354193640c2341104c0b16d858449d6857885c0c0016b1f013002088320a6ece2395cb044000040300805184900d4d432c73030a003c5760c62029b51180d, 0x74008220c3881d0000183c1c00001280180000301402004610180c0d4d53501702985169830e5772c8170000300461014020180c0d4d4059bb7143a049b51ac771c5a005c0001414055ca058008256b, 0x5ec24000050084708c00184051e4220006100439084000080512420000610147b07c00184050340d00002014460740001412048000741e71814055c9050000141505400014140500001616078000141d, 0x20090301405c24705bf06006000011cc240000132c170000603009020170601c0501609025719c40981400005380260000538c25000060200c024170601c05016728120740d711a007c20085b608823, 0x704693242e000051847a0b4001848a0b000008030dc2b0000609c146fc2809021701a006c0d6c823625870a42a0000214c290000200c1b06c00004cd0a0000040409c00004c905000004611a80c00006, 0xcc00008030d832000033643100003008900c0000180c0a8080b99b6742c0a80000cd60b800018270500c0a8090ad9b0b0210b42e6cc1c0758661c2f0a800008590bc0000c010b82e000d50399d358d9, 0xdc1e00002014450dc00008050280a000130d1c06e82b08187624290d8001840504c13000610046f0d00000c19064000a8310c00609c14030080c8076742c5f0330d18661c2801c000089d0d00000862, 0x8809071b207586620330180000c680d80000c5f0780001c2a06430018270500c078090d5c05dc2807033029866d41d02800008030d435000070a83106430018270500c6743404c36071bb0780a72177, 0x5dc1a0000200c3a0d80005c140a01c60d850782a000021681e000060380a01dc00a01c6fc305dd880b0295e41a0000200c3b0380000c1a0280000c0e01c000180c050270a8300c4070282c0841e67436, 0x12343c0000200c380e000184b20ec00184018443a00061224390006185c2a000612141a000060381a09c180a81e615790d018000060397760c210a8000180e028070681405c2a70836611790bc2c, 0xb400060290180a01c1a0a99f0e0390a800028070502770028011860c03d0000101004000c9011bf01000008560ec00008550a4000180e028070601a0a80c67c390e81f0ec380c429075b405d850f018, 0x180a0c43607028091af0818903d7b5f42503c0018487094001840103c0f00006060350dc2a0b4290380a6b8380957c6bc390718807000184011ac3900005008480e000028070e42c0842d67031011ae, 0x20060380a01c3a07dbd6bc34060260dd7972c0b098000140202c0b0000518477060000180a060290ec350dc3d03c3a07daf03c00060370d4060280703c1c0d0136c00f000611801c000180dc350ec29, 0xc82e0981409c1c0e81f709b709023041860c0060002609c0f0b832020060380a01c1c0d0250b0135f1b80bc2208d7b0700003c2e0c8080180e028070981c0d0250b0130f17c6c01e0dd850980003c2e, 0xec23615b809c1100005044050000607c060006122c1f000060701c000610141c070008307d0700003c01040210400000c0215c1000006004010006100470004000180f03c001848803c00018070280f, 0x34396d40e09436614110ec370557d70c200a1af0440007001715850dc110000603d9f0e427011c00a0040000603c01684340942c04d9f01432038115e83b08db809dbd60c280140003c060041e0bd7b, 0xd9b5078170a00205c000085b0080000c690780001801014070459c6f8340600007001030186c411000010700603c050b83167c39035b503804044246cc38621830a4050000f0181c004050b8310119f, 0x14080243567c3906825035a16d4310d80e011786142f091830100007001018050ac0704417050186703404dbb014000041c03c2e0c5b5704120740d085c75e8380600007001014076c4120dc180b831, 0xc6600c0000814038000082702800028020080001c01070056f1b10a0240dc026f8360080003c10014080240a67839028000140707001059b570412091c5028000100a01c00010190140003c1c01801, 0x4070700601002048376d42e6ec1302d78008000080c008000101b010000040e01c1c03c100142e061b50ac0d6780a00003090030000a0380501c01070036e4320e01100c0003801029866203304400, 0x10080d00400008050400f00d9e00800008090080000c1c01c0e005b5004000080800c0000c0200800004070141c028026edc7054020000e]
private def sub_ch_0 : List Nat := sub_c_0_0
private def sub_pt_1 : List Nat := [0x7a24b0006e14b0005e14b02d97923, 0x190630003e54b0006e44b0005e44b, 0x61063000510630004906300029063, 0x1002d18b1001718b1000f18b1402d08b, 0x1c02d18b1c02718b1802b18b1004d18b, 0xc02728b0c00f28b1c06918b1c04d18b, 0x1406928b1403328b0c04d28b0c02d28b, 0x1002d38b1002b38b1001738b1c02728b, 0x1401b48b1402748b1804b38b1802738b, 0x514710004947101402d48b1402b48b, 0x516710004d67100049671000456710, 0x418710005d67100059671000556710, 0x598710005187100049871000458710, 0x4da7100049a7100045a710005d8710, 0x45c7100059a7100055a7100051a710, 0x55c7100051c710004dc7100049c710, 0x51e7100045e710005dc7100059c710, 0x4a0710004607100059e7100055e710, 0x5a07100056071000520710004e0710, 0x526710005e4710005a4710005e0710, 0x5aa71000568710005e671000566710, 0x494810002d4810005ec710005ea710, 0x516810004968100045681000514810, 0x49881000458810005d681000596810, 0x4da8100049a8100055881000518810, 0x45c810005da8100059a8100051a810, 0x5dc8100059c810004dc8100049c810, 0x460810004de8100049e8100045e810, 0x5e081000520810004e0810004a0810, 0x56681000526810005e4810005a4810, 0x5ea810005aa81000568810005e6810, 0x554910004d491000494910005ec810, 0x49691000456910003d691000594910, 0x458910004189100059691000516910, 0x39a910005989100051891000498910, 0x45c9100051a9100049a910003da910, 0x49e9100045e9100051c9100049c910, 0x4a0910004609100055e9100051e910, 0x5e4910005a4910005a091000520910, 0x568910005e69100056691000526910, 0x516a10005ec910005ea910005aa910, 0x5e4a10005a4a1000518a1000498a10, 0x49eb100045eb1000568a1000526a10, 0x526b100059eb100055eb100051eb10, 0x4a0c1000460c10005aab10005e6b10, 0x5a0c1000560c1000520c10004e0c10, 0x5e6c1000526c10005e4c10005a4c10, 0x55cd100051cd100049cd100045cd10, 0x5ded100051ed100049ed100059cd10, 0x568d1000526d10005e4d10005a4d10, 0x520e10004e0e10004a0e1000460e10, 0x526e10005e4e10005a4e10005e0e10, 0x5a4f10005aae1000568e10005e6e10, 0x568f10005e6f1000526f10005e4f10, 0x527010005e5010005a5010005aaf10, 0x5ed210005ab010005e701000567010, 0x494618005ed510005eb31000569310, 0x456618005d461800514618004d4618, 0x45e6180045c6180045a61800458618, 0x5a4618004606180051e6180049e618, 0x5e66180056661800526618005e4618, 0x5ec618005ea618005aa61800568618, 0x59481800514818004d481800494818, 0x45a8180045881800456818005d4818, 0x4de8180049e8180045e8180045c818, 0x5e4818005a4818004608180051e818, 0x568818005e68180056681800526818, 0x2d4918005ec818005ea818005aa818, 0x594918005149180049491800314918, 0x4d691800456918003d6918005d4918, 0x458918005d69180059691800516918, 0x5989180055891800518918004d8918, 0x51a918004da9180045a918005d8918, 0x49c9180045c918005da9180055a918, 0x45e918005dc9180059c9180055c918, 0x5de9180055e9180051e9180049e918, 0x5e4918005a49180056091800460918, 0x568918005e69180056691800526918, 0x516a18005ec918005ea918005aa918, 0x518a18004d8a1800498a18005d6a18, 0x5e6a1800526a18005e4a18005a4a18, 0x568b180045eb18005aaa1800568a18, 0x566c1800460c18005ecb18005aab18, 0x5a4d180045ed180055cd180045cd18, 0x566e1800460e1800566d1800526d18, 0x5e6f18005e4f18005a4f18005e6e18, 0x5a5018005ecf18005aaf1800568f18, 0x5ed218005ab018005e701800567018, 0x494520005ed518005eb31800569318, 0x4585200045652000514520004d4520, 0x55a5200051a5200049a5200045a520, 0x4605200051e5200045e5200045c520, 0x56652000526520005e4520005a4520, 0x5ea520005aa52000568520005e6520, 0x51472000494720002d4720005ec520, 0x498720004587200045672000554720, 0x51a7200049a7200045a720004d8720, 0x4de7200049e7200045e7200045c720, 0x5e4720005a4720004607200051e720, 0x568720005e67200056672000526720, 0x2d4920005ec720005ea720005aa720, 0x594920005149200049492000314920, 0x4d69200049692000456920003d6920, 0x458920005d69200055692000516920, 0x5d8920005989200051892000498920, 0x51a9200049a9200045a9200039a920, 0x45c920005da9200059a9200055a920, 0x5dc9200055c9200051c9200049c920, 0x51e920004de9200049e9200045e920, 0x4e0920004a0920004609200055e920, 0x5e4920005a4920005e092000560920, 0x568920005e69200056692000526920, 0x496a20005ec920005ea920005aa920, 0x498a20005d6a2000596a2000516a20, 0x5e4a20005a4a20005d8a2000518a20, 0x5aaa2000568a20005e6a2000526a20, 0x5e4c2000460c20005eab200045eb20, 0x49ed200045ed200055cd200045cd20, 0x5aad2000526d20005e4d20005a4d20, 0x5ece20005e6e20005e4e2000460e20, 0x5e6f2000526f20005e4f20005a4f20, 0x5ecf20005eaf20005aaf2000568f20, 0x569320005ed220005ed020005e5020, 0x51462800494628005ed520005eb320, 0x51a6280045a6280045862800456628, 0x51e6280049e6280045e6280045c628, 0x526628005e4628005a462800460628, 0x5aa62800568628005e662800566628, 0x51482800494828005ec628005ea628, 0x456828005d48280059482800554828, 0x45c8280049a8280045a82800458828, 0x4608280051e8280049e8280045e828, 0x56682800526828005e4828005a4828, 0x5ea828005aa82800568828005e6828, 0x498a28005d6a2800516a28005ec828, 0x5e4a28005a4a2800558a2800518a28, 0x45eb28005aaa2800568a2800526a28, 0x460c28005eab2800568b2800526b28, 0x45cd2800526c28005e4c28005a4c28, 0x5e4d28005a4d280049ed280045ed28, 0x5ecd28005ead2800568d2800526d28, 0x526e28005e4e28005a4e2800460e28, 0x5a4f28005eae28005aae28005e6e28, 0x5eaf2800568f2800526f28005e4f28, 0x569028005e7028005e5028005a5028, 0x5eb32800569328005ed228005eb028, 0x51473000494730002d4730005ed528, 0x498730004587300045673000594730, 0x51a7300049a7300045a730004d8730, 0x49e7300045e7300045c7300059a730, 0x5e4730005a4730004607300051e730, 0x568730005e67300056673000526730, 0x496a30005ec730005ea730005aa730, 0x498a30005d6a3000596a3000516a30, 0x5e4a30005a4a30005d8a3000518a30, 0x5aaa3000568a30005e6a3000526a30, 0x5ecb3000568b3000526b300045eb30, 0x526c30005e4c30005a4c3000460c30, 0x45ed300049cd300045cd3000568c30, 0x526d30005e4d30005a4d300049ed30, 0x5e4e30005a4e3000460e3000568d30, 0x5eae30005aae30005e6e3000526e30, 0x5e6f3000526f30005e4f30005a4f30, 0x5a5030005eaf30005aaf3000568f30, 0x5eb030005ab030005e7030005e5030, 0x5ed530005eb33000569330005ed230, 0x498a3800596a3800516a3800496a38, 0x526a38005e4a38005a4a3800518a38, 0x4deb380045eb38005aaa3800568a38, 0x4a0c3800460c3800526b380051eb38, 0x49cd380045cd3800526c38004e0c38, 0x5a4d380051ed380049ed380045ed38, 0x566e3800460e3800568d3800526d38, 0x568f3800526f38005e4f38005a4f38, 0x5ed238005eb038005ab038005a5038, 0x496a40005ed538005eb33800569338, 0x518a4000498a40005d6a4000516a40, 0x5e6a4000526a40005e4a40005a4a40, 0x460c40005ecb400045eb4000568a40, 0x45ed400045cd4000526c40005e4c40, 0x526d40005e4d40005a4d400049ed40, 0x5e4f40005a4f40005e4e4000460e40, 0x5ed240005e504000568f4000526f40, 0x496a48005ed540005eb34000569340, 0x518a4800498a48005d6a4800516a48, 0x568a4800526a48005e4a48005a4a48, 0x51eb480049eb480045eb48005aaa48, 0x5aab4800568b48005e6b4800526b48, 0x520c48004e0c48004a0c4800460c48, 0x5e4c48005a4c48005e0c4800560c48, 0x45cd48005eac4800568c4800526c48, 0x45ed480055cd480051cd480049cd48, 0x55ed480051ed48004ded480049ed48, 0x526d48005e4d48005a4d48005ded48, 0x4a0e4800460e4800568d48005e6d48, 0x526e48005e4e48005a4e48005e0e48, 0x5e4f48005eae48005aae48005e6e48, 0x5eaf48005aaf4800568f48005e6f48, 0x569048005e7048005e5048005a5048, 0x569348005ed248005eb048005ab048, 0x5e4b50005a4b50005ed548005eb348, 0x5aab5000568b50005e6b5000526b50, 0x526c50005e4c50005a4c50005eab50, 0x5ed250005aac5000568c50005e6c50, 0x526f58005e4f58005a4f5800569350, 0x5aaf5800568f58005e6f5800566f58, 0x569358005ed258005ecf58005eaf58, 0x5e5060005a5060005ed558005eb358, 0x569060005e70600056706000527060, 0x5ed260005ed060005eb060005ab060, 0x5a4e68005ed560005eb36000569360, 0x5e6e6800566e6800526e68005e4e68, 0x5ece68005eae68005aae6800568e68, 0x566f6800526f68005e4f68005a4f68, 0x5eaf68005aaf6800568f68005e6f68, 0x5eb36800569368005ed268005ecf68, 0x527070005e5070005a5070005ed568, 0x5ab07000569070005e707000567070, 0x569370005ed270005ed070005eb070, 0x569378005ed278005ed570005eb370, 0x569380005ed280005ed578005eb378, 0x910620108906201005ed580005eb380, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0x9c462010b9462010b1462010a946201, 0x9c862010bc462010b4462010ac46201, 0xb5062010b4c62010ac862010a486201, 0xa18820109988201091882010bd06201, 0xa4882010b9882010b1882010a988201, 0xbd082010b5082010b4c82010ac88201, 0xbc4a2010b44a2010ac4a20109c4a201, 0xb4ca2010ac8a2010a48a20109c8a201, 0xac4c20109c4c2010bd0a2010b50a201, 0xac8c2010a48c20109c8c2010bc4c201, 0x9ca22010bd0c2010b50c2010b4cc201, 0xb5222010b4e22010aca22010a4a2201, 0xac883010a48830109c883010bd22201, 0x91ca3010bd083010b5083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0x9c8e3010bd0a3010b50a3010b4ca301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xaca23010a4a230109ca23010bd0e301, 0x920c4010bd223010b5223010b4e2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac8c4010a48c40109c8c4010ba0c401, 0x9c904010bd0c4010b50c4010b4cc401, 0xb5104010b4d04010ac904010a490401, 0x924e5010b4e24010aca24010bd10401, 0xb24e5010aa4e5010a24e50109a4e501, 0xac8e5010a48e50109c8e5010ba4e501, 0x9c925010bd0e5010b50e5010b4ce501, 0xb5125010b4d25010ac925010a492501, 0xb4e25010a4a250109ca25010bd12501, 0x9a50601092506010bd225010b522501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac906010a49060109c90601, 0xa49260109c926010bd106010b510601, 0xbd126010b5126010b4d26010ac92601, 0xbd226010b5226010b4e26010a4a2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd107010b5107010b4d07010ac90701, 0xb4d27010ac927010a49270109c92701, 0xa4a270109ca27010bd127010b512701, 0xbd227010b5227010b4e27010aca2701, 0xb4d28010ac928010a49280109c92801, 0xa4a280109ca28010bd128010b512801, 0xbd228010b5228010b4e28010aca2801, 0xb4e29010aca29010a4a290109ca2901, 0x728831106a883110bd229010b522901, 0x72c8311062c83110828831107a88311, 0x7b083110730831106b08311082c8311, 0x6a8a311083c831107b8831108348311, 0x6aca311062ca31107a8a3110728a311, 0x730a31106b0a311082ca311072ca311, 0x83ca31107b8a3110834a31107b0a311, 0xbc163110ac143110bb9431107b94311, 0xbc1e3110bbd831107b983110b358311, 0x828c41107a8c4110728c41106a8c411, 0x82cc411072cc41106acc411062cc411, 0x834c41107b0c4110730c41106b0c411, 0xab5441108354411083cc41107b8c411, 0xb39441107b944110bb544110b354411, 0x73164110bbd4411083d44110bb94411, 0x7b984110bb584110b35841109c16411, 0xbc1e4110bbdc4110bc1a4110bbd8411, 0xb3545110ab5451109b5451108354511, 0xb3945110ab9451107b945110bb54511, 0xbbd45110abd4511083d45110bb94511, 0xab1651109b1651106b165110bc14511, 0xb3585110ab585110ab5651108356511, 0xb41a5110bbd851107b985110bb58511, 0x83546110bc1e5110abdc5110bc1a511, 0xbb546110b3546110ab5461109b54611, 0xb3946110ab9461109b9461107b94611, 0xac146110bbd4611083d46110bb94611, 0xb3166110731661106b166110bc14611, 0xab966110ab56611083566110bb16611, 0xbb586110b3586110ab586110bb96611, 0xb41a6110bbd861109bd861107b98611, 0xbc1e6110ac1e6110bbdc6110b3dc611, 0xab9441907b944190bb5441908354419, 0x6b164190abd4419083d44190bb94419, 0x9356419083564190931641907316419, 0x94164190a396419093964190ab56419, 0xab584190a3584190bc164190a416419, 0xbb984190939841907b984190bb58419, 0xb3d84190a3d841909bd8419093d8419, 0xa3dc419093dc4190941a4190bbd8419, 0xac1e4190a41e4190941e4190bbdc419, 0x828e51907a8e5190728e51906a8e519, 0x82ce519072ce51906ace519062ce519, 0x834e51907b0e5190730e51906b0e519, 0xbb9451907b94519083ce51907b8e519, 0x93165190731651906b16519083d4519, 0xbb5651909b565190935651908356519, 0x9b585190ac165190941651909396519, 0x7b985190bb585190b3585190ab58519, 0xbc1a5190ac1a51909c1a5190bb98519, 0xaca05190ac1e5190b3dc5190abdc519, 0x9b9471907b947190bb5471908354719, 0x6b167190b41471909c14719083d4719, 0x9416719083567190931671907316719, 0xbb587190b3587190bc167190a416719, 0x941a7190bbd8719093d871907b98719, 0x9bdc719093dc7190bc1a7190a41a719, 0xbc1e7190941e7190bbdc7190b3dc719, 0x829062107a906210729062106a90621, 0x82d0621072d062106ad0621062d0621, 0x835062107b106210731062106b10621, 0x9b5462108354621083d062107b90621, 0x9b9462107b946210bb546210b354621, 0x9c1462109bd4621083d46210bb94621, 0x731662106b166210bc146210b414621, 0xbb9662109b566210835662109b16621, 0xb35862109b586210bc166210b416621, 0xbb986210b39862107b986210bb58621, 0xb3dc62109bdc6210bc1a621093d8621, 0xb3548210835482109c1e6210941e621, 0xb3948210ab9482107b948210bb54821, 0x6b168210bbd48210abd4821083d4821, 0xb3568210ab568210835682107316821, 0x7b988210b3588210a41682109416821, 0x9c1a8210bbd8821093d882109398821, 0xac1e8210a41e8210bd1c8210abdc821, 0x7a927290729272906a927290b41e821, 0x72d272906ad2729062d272908292729, 0x7b127290731272906b12729082d2729, 0x83d27290bb9272907b9272908352729, 0x7b947290bb547290ab5472908354729, 0xabd4729083d47290bb947290ab94729, 0x731672906b167290bc147290bbd4729, 0xbb567290b356729083567290ab16729, 0x9b587290bc1672909c167290bb96729, 0x7b987290bb587290b3587290a358729, 0xabd8729093d87290bb987290b398729, 0xac1e7290bc1a7290b41a7290bbd8729, 0xb3549290ab5492909b5492908354929, 0xb3949290ab9492907b949290bb54929, 0xbbd49290b3d4929083d49290bb94929, 0xab169290731692906b169290bc14929, 0xb39692909b56929083569290bb16929, 0xbb589290b3589290ab5892909b58929, 0x93d89290ab9892909b9892907b98929, 0xb3dc9290b41a92909c1a9290b3d8929, 0x729283106a928310b41e9290ac1e929, 0x6ad2831062d28310829283107a92831, 0x731283106b12831082d2831072d2831, 0x83d283107b928310835283107b12831, 0xbb548310b3548310ab5483108354831, 0xb3d4831083d48310ab9483107b94831, 0x6b168310ac1483109c148310bbd4831, 0xa3968310835683109b1683107316831, 0xb3588310a3588310bc168310ac16831, 0x93d883109b9883107b988310bb58831, 0xabdc8310bc1a8310bbd88310b3d8831, 0xab5493109b54931083549310bc1e831, 0x9b9493107b949310bb549310b354931, 0x83d49310bb949310b3949310ab94931, 0x9c149310bbd49310abd493109bd4931, 0x731693106b169310bc149310b414931, 0x9b56931083569310bb1693109b16931, 0x9c169310bb969310b39693109b96931, 0xbb589310b3589310ab5893109b58931, 0x9bd89310bb9893109b9893107b98931, 0x9bdc9310bc1a9310b41a9310bbd8931, 0x941e9310b4dc9310bbdc9310b3dc931, 0x72928390bc1e9310b41e93109c1e931, 0x72d2839062d28390829283907a92839, 0x7b128390731283906b12839082d2839, 0x8354839083d283907b9283908352839, 0xbb9483907b948390b3548390ab54839, 0x6b168390bc148390b414839083d4839, 0xb3968390a3968390835683907316839, 0x7b988390ab588390a41683909416839, 0xbbd88390a3d883909bd8839093d8839, 0xa41e8390941e8390bbdc8390a41a839, 0xab54939083549390bc1e8390ac1e839, 0x9b9493907b949390bb549390b354939, 0xbc1493909c14939083d49390bb94939, 0x7b989390bb5893909c1693907316939, 0xbc1a9390bbd89390bb989390b398939, 0xbb549410b354941083549410b3dc939, 0x6b169410b3d49410b3949410ab94941, 0xac169410941694109b5694108356941, 0x93d894107b989410bb589410b358941, 0x5b1820004b1820a41e9410b3d8941, 0x5b9820004b9820006b18200063182, 0x5aa020004aa020006b98200063982, 0x5b2820004b2820006aa0200062a02, 0x5ba820004ba820006b28200063282, 0x543820004c3820006ba8200063a82, 0x4990a0004190a00064b820005c382, 0x6990a0006190a0005990a0005190a, 0x6210a0005a10a0004a10a0004210a, 0x5c10a0005410a0004c10a0006a10a, 0x4b18a0004318a0006d10a0006490a, 0x6b18a0006318a0005b18a0005318a, 0x6518a0006498a0005418a0004c18a, 0x5c20a0005420a0004c20a0006d18a, 0x4c30a0006d20a0006520a00064a0a, 0x6530a00064b0a0005c30a0005430a, 0x649920005c1920004c1920006d30a, 0x4aa1200042a120006d19200065192, 0x6aa1200062a120005aa1200052a12, 0x6d2120006521200064a120005c212, 0x64a920005c292000542920004c292, 0x5431a0004c31a0006d29200065292, 0x6d31a0006531a00064b1a0005c31a, 0x64b9a0005c39a0005439a0004c39a, 0x542a20004c2a20006d39a0006539a, 0x6d2a2000652a200064aa20005c2a2, 0x64b2a0005c32a0005432a0004c32a, 0x543aa0004c3aa0006d32a0006532a, 0x6d3aa000653aa00064baa0005c3aa, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x9c00000094000000840000007c, 0xc4000000bc000000b4000000a4, 0xec000000e4000000d4000000cc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x2440000022c00000224000001d4, 0x2740000026c0000025c00000254, 0x2d4000002bc000002a40000028c, 0x304000002fc000002ec000002e4, 0x33c000003340000032c0000031c, 0x39c000003840000036c00000354, 0x3f4000003e4000003cc000003b4, 0x554000004440000040c00000404, 0x5740000056c000005640000055c, 0x59c000005940000058c00000584, 0x5e4000005d4000005bc000005a4, 0x604000005fc000005f4000005ec, 0x66c000006640000062c00000624, 0x7940000077c000007740000067c, 0x7c4000007bc000007ac000007a4, 0x804000007f4000007dc000007d4, 0x88400000834000008240000080c, 0x8bc000008b4000008a40000088c, 0x8ec000008e4000008d4000008cc, 0x92c000009240000091400000904, 0x9c4000009b4000009a400000994, 0x9fc000009e4000009dc000009cc, 0xa5400000a4400000a2c00000a1c, 0xaac00000aa400000a6c00000a5c, 0xadc00000ac400000abc00000ab4, 0xb0c00000b0400000af400000aec, 0xb5400000b3c00000b3400000b24, 0xbc400000bbc00000bb400000b64, 0xc0400000bec00000be400000bd4, 0xc3400000c2c00000c1c00000c14, 0xc8c00000c8400000c6400000c4c, 0xce400000cdc00000cd400000ccc, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7400000d5c00000d44, 0xda400000d9c00000d9400000d8c, 0xdcc00000dbc00000db400000dac, 0xdec00000de400000ddc00000dd4, 0xe3c00000e2400000e0c00000df4, 0xe6c00000e6400000e5c00000e54, 0xee400000e9400000e8c00000e7c, 0xf1400000f0400000ef400000eec, 0xf6400000f4c00000f3400000f1c, 0xf9c00000f9400000f7c00000f74, 0xfcc00000fbc00000fac00000fa4, 0xff400000fec00000fdc00000fd4, 0x102c000010240000101400000ffc, 0x10740000105c0000105400001044, 0x10a4000010940000108c00001084, 0x10c4000010bc000010b4000010ac, 0x1664000010e4000010dc000010d4, 0x169c0000168c000016740000166c, 0x16e4000016d4000016bc000016ac, 0x17140000170c000016fc000016ec, 0x19bc000019a40000199c00001994, 0x1a1400001a04000019f4000019d4, 0x1a3c00001a3400001a2c00001a1c, 0x1dc400001a5c00001a5400001a4c, 0x1dec00001de400001ddc00001dcc, 0x1e1400001e0c00001dfc00001df4, 0x4360000046d00001e24]
private def sub_c_1_0 : List Nat := [0x7df7bd7bb0007df7bc7ba0006ba0087bb7a60007a57df7a70080080007de6ba7a57a67a50007de6ba7a57a50007b97ba7b90007de7ba7ba0007de7b97b90007df7b87b80007df7c57c50006ba7c67a40007de7a46ba0006bb6ba6b935f6b9, 0x7c00007df6637bf0007df6767be0006b96bd6be35e7bd0007df67367533066534c3556696750007df66634d35666a6750006746756740006737c16750006737c06740007df6736746753316730007de7bf7bc0006ba0087be7bb0007ba7bb7ba, 0x66e66a34d3696947e70007df6657e60007e17be32f7e367a3397e46977e50007d43277e40007e232f6af7e300067332a7e20007d43317e10006737d47d40006b97c635e7e00007df6667c60007c136035f6be6be0007df6647c1000673330, 0x68c3467ec0007e06be6bc7eb00067d6757bd7be7bf7c06be35f7c67e034d66a3596ad66734e7e567b7e93287ea68434a7e500068167c34d7ea00033e33b6b97e66bc7c06be35f7c67e168a67a7e732f35933a7e86b03427e900066b65f3597e8, 0x6733247a90007a57d67a80007d46737d57a50006b96777a77ad00b00c00000a7ab7ac00b0007df7a500a00b00c7a87a97aa00a0007a57a77a87a97a700067d6757e57e17eb7c16be7c06bc35e34c66935b66c6af7ec3266826883427e50007ea, 0x3697ee0007a47e57c57ed7e500000c7a87ad00b7a77b87bd7b97a67ba7bb7bc6747c27ab35e3567e66bc7c07ac35f66e68b7d53767ed0007d468a6603277d50006733237ac0007a87c67c07a97be67c7e17aa32d6be6787ab0007d43257aa000, 0x35a6946b23397ab00066c6683687f10006737d47df32b33066567635e33132c67c66432635f67866500067332b7f00007a47c57b87b97a67ba7bb7bc6746b97e57bd7e66bc7c07e26be35f67b7ac3287c37ee68a7ef0007c667535669466e66a, 0x3f70003ad3ac3ae0e13b00003b03b13ad0e03ad0006cc6cd6cb3706cb0007c46cc6cc0006cf6d036f7c40006b97ab6757c30007a47c57b87b97a67ba7bb7bc6746b97e57bd7c47ef35e7e07ab7c07f06657c37be67c3557e166966d7c17f1352, 0x3a33a43850f53cf3ce1633a30003773fa6d47ef3ad0e140f3a33843a53870f43a30006d26d37ef0003ad3fa0e140f3993a339c3a51fe3fa0000e20e33af40f0003f73f939a3a41ff3fa00040d40f4102953f90006d13773770003f93fa3f7246, 0x7f23e505005241c7f30003ad3a43fa3993f83f624639c0797f23e505005241c3fa00009d09f42e7f20003a43f73ad24739a0e13af3a53f905405341b3fa0003e74142143f90000a10a042d3a50003f73ad0772133993a40003773f93fa6d47ef, 0xe17f737d07941240109d7f63914032df2183df3811ec3b73e010c7f70000e10f816339338107921841240140309d7f67f700029729640c7f600009c1bc37d3930f87f500041841304f09d3e942909c7f40003ad3993f83f60e12463ae39c076, 0x7fc7fd1360f33fc7fe00037f3c10f61393e83f304e09e32039f40b3f41ff7fd0001ed3de3d318f42b4141bc25e2bd3fc4221bd3c90f516139037f09d7fc00010f1623c17fb0003833e913a1bc42b7fa00039237c0f67f90001bc1bf4297f8000, 0x1ed37b3de3d317217580042b4140513a039d05409b3e880100017237b80009e3a039d0a104e3e880000037b3fc4293f329729625e1bc0a140c3a07ff0e23ab8000003bb37b2180a04147ff0001ed2df3de1eb3d318f7f907d7fa2191721757fb, 0x6d26d86d36d66d58040003786db8030001751bf3f38020003d13fc1bf7fe00018f1ed2df3d33de7f83e92191721757fe41141925e2bd3fc42232080237b7fb7fc7fc0000513a039d05409b3e880200018f1ed2df3de7f83e92197fe8017fe000, 0x70b70570a70670970770870400018f4161ed17580221717924680637b3b407b37c3920f080600010d37c80507b39139529729625e0f34063ab3ec37f10c05004e3c88060000e00e38048050008043ae74f8040003ae8036e670371072675e6da, 0x3dc1ed3de2df40041618f25c4177090001ed18f7fc4167fe1bf7f84293d03de31f8063bd1343783b470c10d13a7053ad7073e72173f33821fd07b39170800025e2bd70641c7070003d339107a7060007417047050006e670371072675e781704, 0x3b93ed70b40125b3927fc40e80639d80741413609e37b40e00039d4162df3d33e921905437b39f3ae7fb1612017413c938d02409d40c8070004173ed04e8060003d439207d7fc00029729640c1bd3203da41426170b00018c18f41770a0003d0, 0x32042b4147092488087090008082613e83bc0f61333c08080003927fc3ab09d80737b3c00543e83bc13380800038f3790f38070003b93ed0f326137b3920547090003211bc42b7080001ed7084124171bf7091eb70a4163e92df2191721753d3, 0x9b8080003201363b53b91391fc3f480b00032040c8081fe1903b93bb1368080003e93fb42b3204223f18093bb1363b91fe1fc40c80a0003201908081fc3b93ed13625b38139205480900040c3da2958080002df3d32962971eb3e940c219172, 0x2bd3fe4223208080002df40e3dc1eb3d141241718c7083e970921917817280a8083fe4142972967f680c7f980707d09d3ab7090003813c080926105439280c0003e83bc13380900080a3e93204227f640380880b3813bb09e05380939639e3f4, 0x18c3e92198000f313880d3b53c910f8000007f980707d0503ab80d0008003bb2488000002df7088083d37f625e3204148080002df7081eb80880a41418c3203e94227f617825d4033bb40c1362953b540b1398080002df2dc41980a00025e192, 0x18c3e92191781723bb80d40380e25d80f40c29539240b0a109b39f80d0001c01383da3b625b1393e880f0004221c01383c93b610f80e0002972967f60f380d1383b53c910f80d00040e3dc3d17098084291bc2df1eb3d32972967f625e80a414, 0x1bc29740080f00080d3d329725e40041232180f0001921c241680d00070940e3dc3d118c4114171bc25f40080000040e3dc1eb3d12df7098084291bc80080d25e1922bd3fe3e980e2191781723813c00518093960547090001bc2df1eb80a414, 0x39207b3918121903da81410d3811782173bd0f113b38a3e804e8150003b53b60f281400025e2bd81307b05139681300039181281300041641c81138110d10c3b53c91378120001782163ef81100018c2be41781000070940e3dc3d180f42b3fe, 0x3f23923961fa25b09f3ed8188110003ab3a11fc81800019081710d3b53b616181700081737c3b507b1373813bd17881700019041181639739609d05342a3812161782173f43bd13b81700007b3811782173bd16013b38a3e804e816000416295, 0x43700041643729729681140681537b10d0f33b543700007b07a3963ab09f8150004374113fb4163e381581139107b37c39239610d25b0f009f0e14263cc3ad78278578678778878978b37e1fa3ed8184370004113fb41681741c81281107b07a, 0xf00007b39239629525b09f0e13ed81880f0002171eb80f8103b53bc13704e3bd3ae1781726e672639137b37e00f00f00010d37b81681000021737c39210d25b37b3e817813b3bd80f00070940e3dc1eb3d142f80f8104161bc429813321437, 0x3df41a3f12951ed18d2bd40c3d31ff3bb0f50f63b680000018b25b3d44370003dc3de1ed40e00040e3dc70980041600f1bc70842900f00043770940e3dc1eb3d14161bc3fb4114293213e721700f07b80f39239629509f0e13ab3a125d21641c, 0x4161ed3d33d48013bc0f680100000f41a41580040e1eb3df7f83e91721ed3d33d441480f7f90f60a109b3bc39f24981000040e00f1eb3df7f83e94168013bb24980f00040e00f1eb3df7f83e93fb41142b4293204228008000001eb4371723d4, 0x41280f7f90f60f30a109b3c139f24970b00080000f40e1eb3df7f83e91751721ed3d33d441541a8102bd25e4223fc1bd80124981337b3c005113337f3c81358010007f981109b39039d09d8130000f60f53c881100000f41a40e1eb3df7f83e9, 0x70a3df70a00000f40e1eb3df70b70a40e00000f40e1eb3df1ed3d37f83d43e917217580070b4194173b82bd25e2614223fc4014151bd0f08133b637b13505137f70b00080000f40e1eb3df7f83e91751721ed3d33d480143726140141470b42c, 0x1fe6e67263ab38d00e00e0002df4168028003b437b07b3821073dc2dd07841c3a03a90532601fe3ab8010000f310a40a3d11bf80000070b26170b0003d83910543820f03b416216138d3c905370b00000f70a3dc18f41741a2bc70a00000f1eb, 0x3aa0f280f0004058018010000f280138d1623b41603bc3820548010000e105341b3ba0541fc3a08010002df4161c300e00e00000e3bd1623b437b16007b38200e0002df4168028013d839107b38210d3b41071603dc2dd07841c3a03a93af053, 0xe3d33de80121280f0008012152484043f225e29629741240c3208010003a03f00e109e3aa3a13f21ff8010001912bf07c00e00e00070b00e3ff1c34162de40480100e00080f0f316216139138d80107a8010003b437b05438216080107a38d, 0x2bd41b3c910c8130003bc3b43bb37b8091602bd0514294223c937f1358130003dc1ed3d070a40e00f41241741a1bf25b4163e93d44042181751793b980f1360f33e739100e81000080f3bb80f0002bf3d43ff1c34163e91913b437b054382133, 0x41b6da07a6d83ad6e67107266d26d66d36d581300081618d07a3ad39474170470c8180003d481581618d10c3b33b60f08170003e03df18d81600041b10c3c83c916381500000f4158103dc1ed70a40e1c34163e92181751793bc81310e1393e7, 0x543921eb3821632bf16100e3c93d30532603aa00e0003821633bd3924168171eb1c33ff80210d3d33de1073b21610f33c940a3a905309f38d81700037d3d50e23a03a91fe8170008103dc1ed3e23d070a40e00f42f8138173b437b6db818428, 0x8010001913d32bf25e2962973933ab1eb1c33de3e941640c2128190f33b921517541237909d8190003b437b0540e10a03823a01332483f28190002bf3e941621221537f3b93c13be2bd0511331603c942239537b3e43f00f504e09d3aa818000, 0x2de3dc17537f3b905100e0002bf0543821633bd2dc2123ff13980137d0760e237e3a01332483f28010000543822dc3ff1392bf1633bd2123921eb1c300e8012183f21333b23be1758010002dc3ff2120543923823d3801818133404378819076, 0x3d43ff4041c34163e921817517900e3bb37b80f05137f00e00000e3e71393820a104e39500e00025e00e39100e0002bf0543823921633bd81780100e37d0e207c3a03a93d33de21525e18b41700e0002bf0548178013821633bd3921eb00e3de, 0xf01bf3b64163e917517921837f3e23e20003e83ff3e270b3e20003e73bb13610a42c3e20003e23b437b6db80118d2bd3dd42507a3ad39470470c3940004284186da07a6d83ad6e67107266d26d66d36d58010008103dc1ed3d070a40e00f25b, 0x41610e3e92188154223c91611383b937f3e726105139139400070a40e42f3dc1ed81081300e4113943e241810c3c53c910e13441600e00042f40e70a3dc1ed81081300e3944113d000f18d3dd10c37a3b305007a39570c7053af80509b3ff42c, 0x2613e03977066e400042f0532bd3ad41741a6e67037267416e54376d26e46d36e26d56de6d66dc6d86da6e20004163e92183d410e3943e241241741a3b94371361614013e70f339107c05338d3940003df3d418d81610c3b637a0f67063e2000, 0xf63bb37b17800f00000f40e70a00e1eb3df1ed7f84163e91721752183f639437b3c03bb6e24284226e405139d71c7043ad70372678171171b71471a71671900e0003df07a0a03e041841b3f21bd04e42c37c1337040003df3d441241a1bd054, 0x6e22de0792153de3b91ee10b37d4020000e14123dc09d1ec3943912df7f64046e20000e13dd07741200e3dc39421838110e10c3b74020003de1911be4143940003ad3af0502bc0e13ae3fb3d018b37c3927f54163e97f700e0772de402403260, 0xe13ae6e27f809f09c4123e50772143dd42a3de42b1c07f80003ad3af0e137d70b37b19117738213b3f409d4123e50773f93dd1c07f800037d70416339138217770b00037d3930f770400000e1ee1c337b3913de2148003b96e20004163e9402, 0xe1ee1c30773913de3ff10d3821793bd0f713a4063e72607f80003813d58013e71913917040f709c3bd3f21fb80500032132213a3e540a3bd1fe8010003940792de3de1911ee41437d13a39400041200e3dc09f37d39410e3940003923ad3af, 0x39218b4026e23942473b93e509f13737d00f0003818053943940003ad3af0503924020e100e1ee1c36e207737b3913de3ff3dd39480010d3b93821731793b23bd0f113a4063e72606e20003ad3af0502bc0e13ae25b39218b4027f8381394805, 0x2123934007fe6e20002982974044020003f73ad3943af39924739a3a53e705405341b3940003fa3a337771271371471771871971a71b3f73ad0e13ae39a71c2473f87f324639c0e07f405041a41700f3940003ad3af0502bc0e13ae00f25b7f8, 0x3d31c180000032132242c7f80003943fa3a337771271371471771871971a71b3f73ad3af3ac3990e071c24739c39a07a6e26e20006e205404e4144190a12123ff42c7f33216e20004164002637f30002460e041a3e80a109b3fe41442b40225e, 0x3f73ad3fa3946e20e13ae39a71c2162473f824639c80039400080041a4150523e909f3223fc3fe41425e8000002478003fe4141ff2002bf80f3e925e09f3e580000040440507780f0007f88003e907604f4192bf8000007f84007f34023ff3d4, 0x71b71c39439b3f72473f824639c0e08003922001fa4038000001771713de80000039439b00e3ad0e140f39939c3931fb1fe4016e20003ad3fa0e13ae0753f739a39b2472113f639b0003af3ac0753fa0003a337771271371471771871971a71b, 0x7b2468130a00a14133e805304e41939c00081041409b3e80548130008103a50a007542a81000041442b05405307541b8100003943a337771271371471771871971a71b3f771c6e239a2478003f82176e20003a337771271371471771871971a, 0x6e90003a37346e800039a3f86ea6e700039a3f86e96e200037770f3f80006e76e83a400039a6f739c00039472339a0003b03f739439c39a2478003f82173940003b06e23a43a337771271371471771871971a71b71c39439b3ad0e140f3af39c, 0x7ef6ec6d57516d66d739b0007537526ec0003ad3fa0e13ae0753861073854333ca4340003cf3ca3cc1613ca0001621633cd43300043042f4312dd42f0004304334300004344332dc4330006e86ed6eb0006e86ea6ea0006ec6eb6ea0006e86eb, 0x39b00075e4303ad42f39b4320776ed3f739921339900075e3773a376e3ad43042f39b4323cb76f7707716ed7647727667676ed00075e3a337776e76076176f7636ed0000773ac3af3840e01093873ce3cb1603cb00075e3a337739b755754434, 0x10b42e6ed07b3cc3cb0003ff4156e63843871623cc1601343ce13542c2de4164002633cc0004333876ee00081013442e6ed0a03fe6ed00042e4164000a02624146ed00007a07b3a54300003996f042f00039b3f73f70003996ef3f70003996ee, 0x3fc0751081376f06f70003ff4157f36f00003ad0e13af4300a10a03b03a46e26e76e96ea6eb39b3f742f6f140f3871603ce3843fd42d6ed0f207510b3cb7093cc6ef00039337d0f13cc0003ad6ee3850e13871603cd3863b03fb40113409b3cb, 0x70f0003fe4142626f70003b03a46e26e76e96ea6eb39b3f742f6f140f3871603ce3ad0e13af3840a14306ef1096f740e0751087f86f06ef0003b03a46e26e76e96ea6eb39b3f742f6f140f3871603ce3ad0e13846ef1093af0a13933cc0f43cb, 0xf12984097170001083ad0e13af3b007571209b7174000f14024097120007127fe1371c30f20f44123df40618f1ed07a7074147170006f042c1377120001083ad0e13af3b00754000f10f470f70f0003b03ad4166f00a109b6f740707a13542e, 0x3e038f7536ed0001bd18d3e57530004156f005404e13441f7340003ad0e13af3b007570f71213441505404e41f71200070f1377121091083ad0e13af3b007509b1c33d43e07174060f238f7233e541d3f904e05341b71200018f18d41c723000, 0x41341841c04e2be3c83e71383cb0003b03a46e26e76e96ea6eb39b3f742f6f13ad0e140f3843871603ce6ef6ed3933cc0f43cb70f1371344073840003ad0e13af3b071200e10910b6ed07b73409b42a4113fb04e0f141b4004060531c30f23f9, 0x3cb00009c09f4296ef0007f23e505005241c6ed0002463b03ad3831623b90503cb37c1713d06ed41841c2be25c3e740013a3cb0003d02dd10c00e3dc7043cc7063b31ec6ed0003833cb2dd10c00e3c839304e4113c53cc1344013e925f3cb000, 0x1382bc3c873400037d3831797120003b03ad70f2dd10a3b905041341841c2bc2be3c83e713870f00000e3d570f37d1623b93be3cc3fb40113425f41670f0006ef41604f0523ea70f00010d2172df3b03ad2112463cb6ed2dd6ef3e904f052417, 0x2172df3b03ad3cb70f07537c73410c76716271276e4167720523ea3cb00004f07641677200009c09f3f076e0003b93be0503c87554163c976076700013a1343f27600002be2bc3ec7550006ed7121623b905073441c7340000502be4133e73ec, 0x70f1623797343d57043911ec3e12dd10c3b68003e71be13a4123fc41625f70f00018e1913c780000000e1ed2dd3910f74064000f513a3f92604183c804e73400037d38317500e37910a70f0003b03cb3af3fa37f0e010a16237d00e3cb00010d, 0x2172df3818133e716210d8003910f73d54001bf8161733ba0502604124062dd81600010d2173b61eb3b37601342114293dd2dd8160001ec8003b680000013a4004160f73911ed1ec1be3e12dd4123fc25f81300038110d2df3b03af3fa0e0, 0x4004061eb1c313a2963d63b23e77602601fa41340a09d81b0001621ee8183e13e713a1c042e81a00038116210c8173918183e713813a42e8190001ee3e11911903c741c2be8180002173812df81610c8173911ed1ec3e18160000f70f5406817, 0x2dd81c4121fe09f3c37f31fc40b81b00021738110d2df1628163b581981b2dd81c81d0f739181e1913e713a4162bc25f3ec4172118160003c73c805081e0001623d54001eb00e3b221176081d00038f3d107781c0003811623b581a3910f73d5, 0x70429709f09c40780500007637d70413a10e3fe8210003af81d3ad0e13ae2483bd81f82037b39170b0f73d507681f0001771743823b216082000081d2470e116213737b41219117707710b3f93e13221c03f481f0003b93e509f13737d81d000, 0x42a18b81f81b0001c11ee3ad81e3b71ec1c081b0500523c981b0003d53b00e03ad81b7f242e09c41d42a18b81f81b0002bc3ad3af0e13ae81d81f3818213d580529825b3911913e732113a3bd37d1fe09c40781f0003d53818058013e7191391, 0x3bd1793820f640a8012964068230003e72bf4163bd09c2463f28220003813b03ad10c0f57f24063fd29729813840a3e726241c4160501c33c780581b0003ad81b3e719181881e10c8180001ee3b00e03ad81b10c1387f241342e05009c3c741d, 0x2bc0523ec4233c41716d86db6da3cd0003b00e032109c8052bc05241d8050003b03ad3c90508233d58052988050003b03ad2612bf4163c93210508238058240003ad3af0e11ee39137b1c30504120778233e726126040a4062978230001c313a, 0x2bf2623c83911908240006ef41604f05241781b0000750e000e37d8050003ad2173813cb70f81610d3b03cd37c3b50e037d3831753cd0003993a339437721738110d3cd7ef6d56d63ad3cb70f8162df3b07120e081839181b81e822824805416, 0x3c370f00041241a13682270f0000500523c93cd0003b03ad2df21738110d3cb70f8163cd10a16180537c71281b2118241791ee8253bd39141204f09f3ec4002623cb00081b3d53b782409f3fc4121fe8258240003bd3830528250004167723ec, 0x3b03ad0e070f3af82438124982582609d09f3f52161763e070f0004123e521482600037b3917f98240003cb71270f37b3811778160003b00e03af3ad10a1613cd41a70f07641700f04f3c970f00010a3ad3b00e03af1613cd41270f7f2249216, 0x2028161ed3df2de2dd4003e01c23e719019241c8270003813d43b03ad3918240f63b51753b937f05018f81504e2613ec8160003cb8163d470f37d38324920238110a1613df1ed3910f60f33b63fc7fe1bd13640c3e726081126170f0008163cb, 0x9f09d3f58220000e082437c3d43817f98222022958253bd04f2633c44151331394098220008281ed8223df2de2dd4003e01c21903e78220001ed3df2de2dd40041b1c28228220003d50793df1ec3b73e010c8280003cb3d470f37d383249246, 0x8292de2dd7f241d09c40082a2988290003993943a33773ff4050f53cf1bb7ef6db6d56da6d66d882a00041a4174021938288290003933d50768280002491778253913b92002141fd40482700070f3cb3b03ad8270e03af8222498253b9826247, 0x3e780100041241a09f1913e73ec1be77218b3dc82b0003813b00e03af8253bd04f3c482939181841241a41709f1910763e77f31c13ff82a0001ee3b004f3c43b90e03af3ad2de2dd8183d57f241d1333ff4152638180003b004f4230e03af3ad, 0x3af82782a17924638180139182982b09c82c3e43ff41518b25b81f3d080100009c3223f282c0003b00e03af3ad41607607941741241a00f09d42282b0003b004f8293c48290001792463b07120e03af82b2de2dd8183d53e141c416202190801, 0x82639109f0f740082700005205010e81541641c13a09f2dd10c3fc3ba2163e719170782200037b3811778010003cb3b03ad70f8227120e03af8273818010500523cd81510c41c41307909d1383fc3e719125e39170f0008223cb70f7123b00e0, 0x8011633b93c78271772143912001fd40482d00016310e82d39181a1912dd3e77f81c17f33ff82700070f80116310e3cb3b03ad0e03af8223c782782d39181a1912dd3e77f81c17f33ff8220000f74003d513a1c33e73ff26182d00080110e177, 0x10c82e00010e8131631623e782d3c77f304e2613c47601341fa40982e0002bd2be18e81539126182d00070f80182216282200070f80116310e3cb3ad82282d82e81982781e3c83792bd8133e78220008011773912000f77043ff4001c382e000, 0x1600f88303df3b22de2144003d53be1c27f51fa4098300001741ed3b937f3933d58280520796ef3e98300003b03ad37c3b50e01741ed1ec3b937f3933e00502dd2163e63ef09d25f3fc82f0003d410e16216337c3b582e2003911ed1ec3e13b6, 0x3b63e00f42dd2163fc1371353f58340003d43b03ad0f88321ed3933d58280e02de3af6ef3e904f0524178330003d40f81603df2de2dd2144003e040613b1371764153e583138f05041c2be2bc3c68320000f225d3ba8310003d42002493b082f, 0x3cb70f8223d482e37b38124983083337c0e08343df2de2dd2143e01768363934004061c21373e583138f05041c41b2bc2be3c641f1343cb0003ad0f429538f8351373e505041c41b2638360003b03ad42e7f309d41540709b8350001ed1ec393, 0x3df8322de2dd2143823bc4003d53e040604e1371c21763e53f383109b38f41f0502be41c82e0001623b03ad2df4003d513717882670f16013b3e83f324721400e3fa0503ef2bc2be3c68220003823bc07504e00e41121431f3f370f0003b03ad, 0x3b03ad4008302183811610f33911ee37d8280e03af3cd41782b04f8310003b03833bd0e007604f3af4178258300002de10a3d537b1ee82e0003cb3b016237b38182282e1ee3933d58280e02de2183af6ef3e905204f4178220001623b03ad, 0x10a3d537b3811782143836ed0e03af8220003b03df2df8054003d53af37c82410d38117838382509f8268310008223cb3b082e8312df8053d53821ee10d37b82e0008223d18318310008318321ee37b3910f38310003b037d8280e06ef3af832, 0x3ad3823bc04e1913c64253cc6d83d66da6dc6de6e03eb3ea0503eb0006ed3ad70f37d0f438f3d90f83bc7f326381d41c05070f0006ed3b01783830f43d90f83823bc8367f313770f70f0003b03ad0e06ed3af6ed0003b03ad82282e8312de2dd, 0x508340006ed70f37d1ee70f0000e080537d3df1ee8320008223cb3943a33773ad2de2dd10a37b3813852147ef6d56d66ed70f1ee37d3e10f417638f3eb16082e8313ed3ee0503eb0001912bc3c683100041641c81d05082e00039938f1ee3b0, 0x17837d09c09f4093f332270f0003993943b03a33773ad1ee37d0e03af38281b83419183681d82677209d4253ea3f43f51fb1c16e04091bb1336df3ca6dd7ef6da6d56d86d63ca0001ee37d82505241609c76e09f1fb3f34091c18360003ed3ee, 0xf43af38210d3df8364123ed1361913e78370003d10f43833bd0e025f38241210d1363df41a3e71918370003d10f43b03ad70f2472483833bd0e025f3af82609f09d3f570f0003d12970f43b03ad70f2163ca3df8053af3928342957f32633bd, 0xf40f840483700019118e41a82200010e1613b770f0003cb3b03ad8223eb3d10f42973918323af70f2df8303df2181fe1ee38137d1610763cd3dc4173ed18b3eb0003b03eb8223d10f42973918323cb70f83738170f0003d13b070f8371fe297, 0x3d53e140283737d3b71613811742163ca8343922957f309c7f840983900037b3910f30f64048380003cb3822df2de83337b3910f30f64048330002de2df3cb3823af3eb3b01ed1ec70f3812188308331608228373c639382804f6ef3e9833000, 0x3af3eb3b03ad83910d37b3813851ed1ec1743d53e121683483b39283c37d3b73ca81b0122018313bd0120000f41603fc83113741683c0003d52982957f383a09c09f4093f332283b00037d3930f883a0008333cb3823af3eb3b03ad8381ed1ec, 0x4043fc3bc1372633e93ca0001740e01ed39337d0f41ec3e12dd2163fc1371be4163ca3bc3c204e2bf13541f3f409b3ca0000e01ed39337d0f416216083707580640118e25c3c63ca0003eb8330122dd10a37b1ed1ec3e10120003998333cb382, 0x508330003996d86da3eb0003991753b937f3be18f0506db4286da6d83ca0003cb3b03eb0120e03ca37b39116210a0f37043838053fc7fe8384024041363bc4008062610120004143e72188060000e01ed39337d1620f43813ca2df2de218837, 0x7043e83bc13910d0f61633d43831c34004162012623e78390003b00e037b3917040123943a33773ad2df2de10e83000e3872182127ef8166d51eb6d63ca3793b23d16db3eb83304e1934238378370003b03ad05025e8153ec04e837000427426, 0x6dd3b83b26df18f6e041683c3831638133c173407501e01e00001e3ff3d41c301e0000123cb37b1633c13913943a33ad82d3e783d01e01e0007fe3f913a32237b3bb0a02472003f483d0001758023c11c310d0f63d483c0004254242bd424000, 0x1758163b510d01e0008373b00e037b3917040123cb01e7343831723e43b88091bc40041620175501e0000e07041eb0f71634003c13bc3b51bc13a73441f0752613d47340004243a33943773b00e037b6ee7ef6d56d63eb8373917040123cb6db, 0x1621633c43b518f8370000e037d3831ee1ed1783b583238110d2de2dd3e07343e713981682d0003e042d1c081600019219041c7340003b00e00123cb3943a337737b3917048376ee7ef6d56d683904e01e3b93c44233eb6db1eb734383172248, 0x25c3c483f0003d482f0f882f0003b001201e82d1ee1ed3b516338183e2df2de3df83e0001ed1ee3b51603b23793b03ad83c07500e2dd2143b905041c41818c83e0001ed1ee3b51603b23793df2dd2143e03b973405083741c83c0001eb18c3c6, 0x4e1913798402633ff1c109b41f8400004163ef7f805041f3c41348400003b00e083e39301201e82d3cb2df2de10e38121882f83f3c13bc17404e1913d13c63cc1083fb41713425f3e983f0000e039340283a1603ff4041c109b13b4093e925f, 0x3e83c404e84200025f3c404e25c3e83fb09b8420003c13b51748400003b00e03938403d482f0f82483c182f0003b00e03933ad84083a1631603ff13b41683184140441a25f8400002dd21441b3b937f0508410003b03ad3c13bc174247214248, 0x3ad1631608423b937f82e8312be3e83c609b25c3fb8400003b082f0750e03933ad84083a1631608423b937f82e25f2be3d93c61ec25c3e14012dd84000041682e13b2163f33f409d82e0001603b03ad1742472142483793d18424163ef13b050, 0x3b03ad0e001e82d83e39383f82f3811633bc04e8003e713a8134163b582781a0752dd81c41725f8130001913b51ec8003e110c8000003b00e03933ad82f0758403c13bc17424721424804e3793d141725f0503ef82f0008403b082f0750e0393, 0x2bf2bc3c682e0002de2df41a0503ee41b21682d0003821603d50f839281a3e813b4168278343ee82d05025c3c481a0001c11742148203d11bb29740982d0002161763e18270003823d50f839216016383119182e3c682018b81a0000123cb, 0x3b93c421410700e81a00038216316037b38181a1ee1ed1783920f882d83c40013b3e882e8128263f30502473ef8120001ee1ed82d09d8123f40502473b98120002df2de3df82d00038216016381a2df2de21882d82e3e913b3ff42c83a09f81a, 0x3f58270003d53823af3b03ad4163bd24820183183483683b39282f0003ad3cb0128133af8123823b010d38181a37d3d582782f4163bd24820183183483683b39281a00024817881d83100005204f3b93c421410781b82f0001783833bd82504f, 0x3cd6ed10c81800081d82137d3d509f09c1fe4078210001fb29582c3ff82a0003813ad3cb0128133af8123b005204f3b93c482f82a8181fe41a4042638180003823927f92632953e880940913982f00037d3af3ad82782f0523b982624809f09d, 0x26041c8180001c34004164022621933e784181a0003ad3cb0128133af81238281a8181ee1ed3df2dd3e07348271782148253b98180003813e713981682700081a3ad3cb0128133af8123b037d3d58273818184163bd09c09f82a3fb4078211fe, 0x10c4173cd8150002df2bf19182b82d18e82f0002de2df41a82905081581500005207941a8290000f63ff4041397f680609d25e41281a0003ad3cb0128133af81238281837b39182410d0f63ff13981a37d3d529740280f2dd0f56ed3cd3f9829, 0x3913d307c8120003ad3cb0128133af3828128182df2de83021838181537d82f3918240f681a3ff1c33cb0001ee1ed82d82f0008183ad3cb0128133af8122de8302183812df3823b00766ef81a39181582f80613942c1be09d82d3dc42d18b, 0x10c37f4141758363e983b0001eb82437c07c0f041437e8361723e983b00018f2bf41a83600009f40c09d1bd39081800040d4313a73a60794013fc2dc09f09d40240c81500007673e0e04012de0794313af6e671078173573d73673c73873a431, 0x37b8240f683f38239f1718400000f620038283f0008120e30a337b41583c26105610e3e73bd21883e00042c41532126141483c0008124028183ac7414324107107036e67ef6d56d66d86da8033201bd3db3d21eb1bf83b0e337b0f63b6161, 0x2953933d51ec8423913d307c8420001ec8423823a00f617337b3a13ee0538420002953933d53af74175e7267107036e66d26d36d56d66d86da78171171471671971a71b1fa20071c3f237e39d39f8030f017305537c39e1bb0534153ef219842, 0x1bb25c41183b0003e94162192dc3823de13901d42b01d0003db40c1bd84300032109f4143a92612958423db83e0003fc3d18128154324044024108183ac6e67037107417ef6d56d66d86da80383b40c7fe3213db83e84007c41426184283b000, 0x3db84439d2151733e939e0550a041483e0001fa3a08441733e93a10550a04148440002151721fb3d58440001eb37c0f037e1723e918c05541983e0008128153d13fc83b2df2dc07d7093de83e8432983923a93aa0e209d3ae37b43a40b70301d]
private def sub_c_1_1 : List Nat := [0xf013b37e3bd1728420002953db84284200083b0793ac74175e7267107036e67ef6d56d66d86da80338f2de8128152dc07d3a929584083e0a242b4141bc2613db8428450002950793ac74175e7267107036e67ef6d56d66d86da8032de40c83e, 0x74175e7267107036e67ef6d56d66d86da80378171171471671971a71b2de8128158420e30a337b4153ff43726105671f41941471e13a2123bd8420003ac74175e7267107036e67ef6d56d66d86da80338f3a98400a24142610554158421eb37c, 0x5a00000800a0c90c900000a0970970006ba00a0b30b300000a07007000024e0e81f14e48470007de1f11f10007de0e80e80007de24e24e00000a25a25a00000800a2828460006ba00a27527500000a0ef0ef00000a1f91f900084583b0793ac, 0x905f884a0000080900900006ba1a01a00007de17e17e0006ba00a2cc2cc0006ba05f05f00030b2f15f88490006ba00a2f12f100000800a30b30b00078175e7410700b30970c94a705a0830296198480007de0290290007de0830830007de05a, 0x17e84d00061757120884e0000081ac1ac00019a11746344184c84d00000800a1dd84c0007de1171170007de19a19a0006ba0880880006ba03103100078184975e71005f2cc84a61957120884b0007de20820800078174170317e0294614a71a0, 0x84784884a19a1170834411d384c53c8480006ba00a1d31d30006e671072674184778175e84984b84d84a5712085d56192d584a00000800a2d52d50006e671072674184784878175e7030310885f85bf09005a84d84d00084d5f830b1ac84e463, 0x3e472072100072171e7207200000e339584b3950002bf1913e939518b1bb3e44112123950000e30f684a3bc26184b84d00043705671f4193e971e21284b0001fa20039f84a0007267101f98488480006e67037107267417810ef27584625a, 0x6737cc7cc00000800a7cb7cb0007df7ca7ca00000800a7c97c90006ba7c87c80006ba7c77c70007df0090090001cb1cd7be84b0007d41cd1cd0006731cb1cb0003ae75e7102bd2be41b3ee3e902284b02200039f2483ed39d25e07940484b, 0x75e6e60f91451130e484e84f5be2b82d51065524ea20e85000000a1061060007df67084f00075e6e61050ed52384e0001021056cc1050006730e40e40007d41131130007d41451450006730f90f900000a1b61b600000a18a18a00000a170170, 0x7c97ca7cb7cc7266e64bb1534e05091ef2588528530006d10eb15314d53384c8514b98520000081d585100000814d14d0000080eb0eb0006731ef1ef00000800a1531530007817031b674118a71017084c0097c57c77c87c97ca7cb7cc6cc848, 0x7101f52564de8540000082562560000081f51f50001010eb1275c78530000081271270000081011010000097c57c77c87c97ca7cb7cc6cc84878175e7417107036e684c1d317018a1b685085310512e0ed5c82cc2d55608500000097c57c77c8, 0x8487417036e60ed4be1534bb18512e5071ef2585360ed00074171018516d4de12e00084878175e7267036e610512e0ed85353652e1ef2d585485552d0ed0007417106e618516d8514de15314d4b985500000816d16d000008185185000741726, 0x1130e485684f85884e53685952436f2b83701f72d52104ea8572b31ac51c4d955336d0ed00000800a2b32b300000a21021000075e7266e60ef10652485900075e6e61011278578580007417266145bc2568570007df671856000673141141000, 0x6e60ec2571f64df8500008487810f91130e44d953685951c84e00075e7417266e60ec25744706d09361551c00075e7410970700476164d900000a04704700016116384878175e7417107037c50096cc7c77c87c97ca7cb7cc8500ed1410f9145, 0x1064ce0ec12c1025c885a0006ba00a14b14b00084878175e7267036e684e85a5361ef85b4be10512c52e8532d585412e52d84e00084875e7036e615310612e52e4bb10585b0007266e60ec8504be1ef20385985a000673203203000741726710, 0x86000084c17018a85e4ea4bb15385f00018a1b617018616e1b157885e00075e7416e685d2b350762310185d00075e6e650962510685d00075e7266e60ec10285b85c00084875e7417265cf2d56235cd25685b0001d384c1701b618a4e014b153, 0x84878175e7417267107036e685a1ef2038618628631058640008487417266e625718653684c4bb5330eb86300074172625718652386200084875e7417106e685c85d20d86085f07052486100084875e7417106e606d20d85f859524454210, 0x1e31e16ce1e100084878175e7417107036e60ed84e84c17018a1b68640f91130e44d95be8662d510685c5524ea20d0ed00084875e7417267106e625718604346a1701b65be5f010686512c20d45486600084875e2d52cc07046a1d384c560865, 0x84878175e7410c909006803c4a261e04386700000803c03c0000080680680001b118656c86400074171018616e4df84e0007d42c72c700084878175e7100f91130e46154d985952485c06d2104541e30000097c57c77c87c97ca7cb7cc6cc, 0x84878175e7417267107036e685386786846084c85e43c5230f986700071070316e7411867818612032c784e8647be86908186a00084878175e7417267107036e610512c0ec85386786846084c85e43c5230f986900084878175e0970705c8868, 0x1062108654e00430932b385350786700086943d43d00078175e7038671b109343d0f986c84c46f55206843d00084875e52446007086c00084878175e7417267108672571f686b46009707004761f86700078174171070317018a1b657886b000, 0x71086f2b362357c20c86f00000820c20c00075e71057f62521086f00084878175e7417267107036e643d0e41ef86d85012c85312e85443c86e09006803c18661e0e400085a52d52e2d586e00086785086d0006e671072674175e84884e85a52e, 0x7107034bd4ec16d4ec00029f84f3723716ce2a10007df67229f00067324b24b0007d42a11e300067329f0ed00084b1bb13942b4141eb78175e7417107036e60ed1e185e18616e1b11e386a1ef84e8641050e486f0812c77be0e400075e741, 0x6ba00a2a72a70008487037817102a174185e53a1b11861633ff75e7266e61050ec8698534ec5245bd2d50815cd5d025615a61e86a1ac4bd15a0008487037817102a174185e53a1b12032c74ec7be86a0815f35f13714ec00066c66836986a, 0x1b171016e3ff75e15a4ec2032c77be4ed08143d44a06d15a0007817106e65d02354ed5a21314ed00000a13113100000800a2352350007816e64eb59e1275d000071070316e74118678185e84875e8595242cc2d50702108604ea2b32a76304ec, 0x4eb16d44a00084878175e7267036e610512c0ec8695235362c71b67be5f00810810002a184878175e7417267107036e685e18616e1b115a0f91138595242cc2d507021043d1050ec5bd15a00075e7414544ea06d2b32a763043d0002a1781703, 0x1b674118a71017084875e6e685f4ea1131065be86900078175e7417107036e60f92038634ed85f5f320d8600007817417267107036e684c85f5d01f65f300075e7266e64bb1010eb52d5d00008487267107036e65364be1f615344a4ed0004bb, 0x8621f68698595242cc2d507021043d02200084875e71006d20d87187252407087100085944787200084878175e7417267107036e684c1701b68698632571138705be10687100075e7267106e652353306d10220d0eb4544460c9870000781703, 0x7267107036e67ef6d56d66d86da80378171171471671971a71b84838f2de8128150e337b84d7fc3ff4051eb1bb7223957211713bc16313941442b0222123ed3e92132623f53c33ee3db84316141d38884b0e40ed1e324b2a115a081860871523, 0x84083e0811080f038b37c3821eb1fa2003db39d2151733e93c30e41610810003bb3810550e400083e29540c0793ac74175e7267107036e67ef6d56d66d86da8032de37e3881fa84421210b3a03d22131093c308100084284583b0793ac74175e, 0xe00e43ad37740f3af37b8240793d13fc09d09f81843a29840240b2df01d04f26280a01d0006e670371072674175e78176d7777707767717757737740e400081281583b07938f3ac6e670371072674175e7ef6d56d66d86da8038420223a9295, 0x4208250507700f740a7fe8110774062dc10e3de3ac00025e82516313a3824143e72177700001bf09f3b23831623ac0001eb15a3e93c71933950003e982518f1623b215a0007780e43ad0e137b3918247041eb00e3de2de081000812081076778, 0x7737723cc17218c3e977400009c1bc13437d7730002dc01d3ad0e137b3917047713fc4027fe09d40c7710003ad0e137b3917048242dc2de0774050f638217938310810b3953ac13a2614147710003ad3af0e18241eb3911c34153e81793ac, 0x73a78771a73c78871b73d78971c71d73e78b71f09b43741571d00001d0817716e670371072674175e7817057117357826f370c7147367856f47167387866f671973a7876f871a73c7886f971b73d7896fa71c71d73e78b6fb71f6fc7746fd081, 0x3ad1723b83e477309b40c41509d2613fc3ec2152003f37750001eb3d429871d3ad04e18c4153bc09b2007711fa40740809d7710003f232240c3e909d3fc3f02157710006e670371072674175e78170571173578270c714736785716738786719, 0x3c113615a0007042dc38310810e1623c405015a7fe13a07741440541b26115a0007042dc1eb3d40f67717753837761081623c43b83b518f1fa3e93bc3c17fe13a2613f97750001eb3831081623c43b518f3e91bc1bf4077760001eb3d429871d, 0x77500008101d2dc71d3ad0e137b39177515a04e41509b80f0f67763bc1fa3d73d64074081bd15a0002980f63bc2003f232240c09d1383fc3f03c82150503833c71627760007752dc71d3ad15a2123e409b4153ff2610f63ec2002182484143f3, 0x41425e15a00080f10710d15a1ee3d53db0793d11ec15a0000813de3d51eb15a00001d08115a7780e43ad0e137b39170400e2de0773de3fd09d7751722153f03e509b05040a3f34180f62197710810001eb3837fa16316218c3b541918f2bf3c7, 0x42f6f13ad15a3fe1070f50f680f43429715a0003b00e03928284340763ff4001c34340003b00e03af40f3cb3ad42b3fe13309c0f50f640b09d40a29740015a77115a0003b00e00793af7710003b00e03923af40f3cb3ad0f515a40c09d138412, 0x3ad81b42e0777770000f50f640b7760003b03843856ee0e038615a1393af4333cf3a46e26e76e96ea6eb39b3f742f6f13ad1070764346f04340003221387f842d0774340003b03843856ee0e03863af4333cf3cb3a46e26e76e96ea6eb39b3f7, 0x3af15a13843438609c6ef42a07715a0003b03843856ee0e03863a46e26e76e96ea6eb39b3f742f6f14333cf15a1381397763cb4344030f03923ff3913af7770798302193e819180a04f00f4223860004343843854333cf15a1383b06ee0e03af, 0x3af05038216310d3bd2488023b93e51360f309d41481c3fd2603860003ad3af0e11ee39137b1c30503854123e58232152dc3bd3ff13a2613e738500009d3213e726126040b38500074f7513840006f215a15a0003b03ad3843854336ee3cf0e0, 0x3ad3af0500e11ee17937b3913820f63ff13939b3e726040507741240409d7f639b0000502482182013e541409d26040c39b00000f3ad3af0502bc0e181f1ee1c337b39138583f3ff38621117974e3bd1623b93b21fd1bf40a38600083f3ff3ad, 0x74e83a39b7f937b38117839b0003911ed1783b23df38110a2153fe3e513639b00000f2bc3ad3af0e13ae3864163e97722dc39b37d3933a43911913cf2492183823fe0f81c13ff3860003813e71631c13823ff2023cf0003937042013813a4000, 0x3bd8211c21ed3f73e710d1903df3e00773860003cf3bd1631600f837b42f3933d50763cf0001ed3b23d61374123e52141fd3f742f0003fe3d31c23f70002483b93e581d1bf1783d637b3910f33cf00039237c3ad3af0e13ae4163e97722dc212, 0x3b93e513638600039237c3ad3af0e13ae7f539b37b3818313bd0f813b8281c240926120041482609d1373f43b924739b00037c3ad3af0e13ae7f91633914093bd1c282139b00000f3ad3af0502bc0e13ae38637c39225b39b3cf3817f9163391, 0x39b4284272bc3cf00042342439b00015a74f38438675238600039a3996e83863860003ad3af0e13ae37774274374574774874974a74b74c74d8332bc42805000f38618b37c39225b39b4163e97722dc83a8241781ed3813df7f92152de3fe, 0x7b3fe3d33f70a11ed3e94162191782dc3e800e0542153bb3f313609e3796e90001eb1ee6e26e70003b00753de07b8136e20003cb07b4340000e471d77807543300039b42842642f00042338642404e3b042800039a7114240003f8713423, 0x3f86d26f10003ad1900533de3cb6ee0000e03931ed07500e4334343ad0e13796eb4143fe05405319225e4214201353c910b1374006eb0000e03931ed07500e4336e73ad0a01c27f64006e96ea19238380a21904e3e86eb00010b10f3b56ea, 0x37870c7056df4193de7511093b23c418e7760003dc41718e7510003ad3cb07a6df0006dd6df6dd0006f13eb7130006f17136f100039a6e86d67130006f17136f10006e839a6d571300015a6f16f10006f17136f10003f86d37130006f16f1, 0x6e83f86f96f800039c6f66f600039a6f86f60006f56f66f50003f86f66f60003f86f56f50006e83996fb6fb00015a6f47f500039a6f46f40003996fc6fc0006f26f36f20003ad3af0e177700037870c7057764183dd6ee3c61613b23c418d776, 0x6ee7136db2143b204e0f34203811351763ba6ee0003b839b7136dd6e037870c7053ad7763c53b36ee4193c63cb6df7fa40f7770e107b3a53ff3e729539300e21410a37f21400009b6fd7776f97fa0007906f26fc7f56fb6f56fa6f66f86f9000, 0x1c33ff83c8210003823bc04e3e43b809b6db3ff3eb26142581f0003ff4153b871d39337d26381f71d0003b83c613a6f03e921281f0001bc1723833e983771d00043343081343000007b43071d3ad4300003d94334143fe42b29625e40b3da42f, 0x3a33943773877ef6d56d638337d39137b3cb3b03ad7121eb3de2dc21281f0f63ff3ca13921541481a0774050f52603c941b1933870003b03af37f80709b1613e404e3ed2bd18f3c981a0001eb3de2122dc39137b82183881a3ca3793ca000, 0x2982614153c809b2603f23f082381f0002152983b03ad0773ca20024681f26141541b09b2603f23f08233ca00032132040c8230003b03ad4143ec04e41541b09b0503f03b913681f0000f63bc3c104e2611610f34193c20812121ff3ec3ca, 0x77c0e13ad3ab0e42980f777a3d438d77b2191618097fd05441477c00070418c00e2de77521537e3ae39f0e420124977a3ab77b77c07780977e3fd25b43709d40a7fb3e51330503c13c916177c00008101d3913d30e12de2df3ab3a7404295831, 0x3c12611614143c913600d3e500d0008043ae71f70371072674178171171e71b71471a7167197fd0003ad3ab70529870d3d41eb7fb00001d70408100e2de3de77521577c4193ea0512bd39f4182010773ab77c00070400e2de7752151eb7f937e, 0x3aa4024053ff2de10b2130a13b94140513ae00008137e70e01d00d37b0e13ad3ab3a77050e40f13cc70d3837fb1eb2012dc2193bb77a80c77b00d00008137e70e01d70477c2dc1083837fb0e180f8043ae39f7fd8400f620074121824818c3bc, 0x7041eb1723830f710e1631623ab7753b52dc1083d470d41483713a3e900d0002613c72bd18f41b3e90777fe70d0000e13ab3a72981fb3aa3833a23ae2df10f70d41426270e3e910b1373fc3ae0000540513c770e0000a109e40a70d0000e1298, 0x18d3b31721bc3f077a0001757ff0f61613c97533b33b61eb77a00001d29839300d70d10b16200e7fe10840c3b47ff8373e970d00038f37f17583d3e918f3ae18c2bc3c71631603b470d0003c410800e4192de3ae00001d08183100d3ae80437b, 0x1d70d38329840c7ff0f600d39338f17537f1613ce6d17ef41077a3c97533b61eb77c1793d76db3f63bc25b6d54256d66d76d86da3ce0001ee1eb4163e921200e3de2de77c00000d01d29839338f70d38317537f77a3fd40c7fe1bf1093e53c9, 0x3ec00d0002001ff3c23d70000f31610f63b03ad20024681f4143ec00d13604e8113e518d3ce00000d38f01d29839370d3831758068233e518f3ce3d73222193f300d00038f1757fe1bf2de4143223f34152001792463bb3ec39d7f904e3d7000, 0xf629800d00e3df2121753ca2003ce26181f41a1610f525e37f08100d0003b03ad4143ec04e41509b3f013682337f81e0f53ce0000f63bc3c12610f34143fc1363ca0003d40f63b03ad2153ca37f8071610f33b63ce3bc04e26141900d2123d7, 0x3d70003b00e03af0760796ef3ad3ca41241709d04f7f642201d2603ca0003cd25e0f501d3ca00039137b3cb3b03ad37d38338782400d8050752192150813de04e17280a3ea2bf2bd3c941816107737f3870003e83bc09b13942b0810003b03d4, 0x3c100d2193d70003cb3de38737b13a1631623913b03ad00e7040e004f3af8243823e918b21941a81e0501384223ca00039137b3cb3b03ad3870e00763af8243de0798306ef3ca4143d741904f82b3cd05013842238700021938280a13918b3e8, 0xf71631623cb3b041413a3d72dc8281083f670d3ae3b841077c1eb18f3b23ae0003b004e3bc3c74101eb1793b23e918f70d0003b500d18f3e941000037b3af8243823951793f60003cb41437b3871631623913de4193ca7717047751eb215824, 0x42b3ca3ca0003ae39137b3870f71631623cb3b02dc8281083d74108243f61c370d0002dc3d71080f73b082816316241013a1c309b3b53d41bf2613bc3c720025e3f24071fa41000070d3c43b82be41077c4100004153ff2613d700039137b387, 0xe009b71d7736f000d10838337d1782123ec3870003cb3b037b39138716216370d3de3ae8240e070477500e21500d3c121900d0003cb70d3de3ae37b3871633913b01eb7040e07713af3826ef3ca1bb3d72193e905204f4173ae00070d3cb411, 0x3c63ca39337d70416316213a3913c47fb4163e921238700070d25f77a7fb0002952634074151be1c13b577a0003d43ff1c170d00017238383713a3e93ca0006dc6de6e03cc1eb1723d43831fa0f01083bc7f313a1c237b3ae000430419075433, 0x38337d2123ec1782492483d33f43f32981ff8233870003ff4153e47fb6f07fd2122633833931088377ff0006f03e92127fd0003e43ff3217f83ca1fa3f43f32137fb00041e4083ca3ca00040741d25d3ca0004304190754257130e03873e43ae, 0x71d7733870003c60e03ad4143e741f81307a09b0e107b3ff71d1bc39337d26316210e3c43e141c18d3797ff0003ff71d6f02de71d0007f32183e938326339370a10e1083c671d0004333ad0e04304190753870a13a50a03ff7ff71d7736f0108, 0x38300e2192153f37ff0002bf1721eb3e93d43f726171d0003b004e39b7130e06db6dc71d3876de4110546e00753cb3cc3ae1eb3fe3d42613ae00004e0e06db6dc3877736de2bf6e03e93cc17271d0004330e03874143e741f81309b07b4157ff, 0x42c2de3fe4143d78310004007f30f83e838320283000037c32080c0f83832023e83f37f31fe2153fc80c00032037c83a4007ff42c2de80c3ab3971c03d30f63d73bb1ff2003a180c0003200a08241ed80539680c00042c81607780500010f2dc, 0x38c3c805383800037c83a80c83083183883b2198064152613fe82f82d1bd3973e070680c0003e938316316010f82e41583b00037c83080c83a3e88383e93832bf2bc1631603c68380008062613fe2df82f2de82d8241756e43a00518380007ff, 0x83e3932022633e983f0001791933e983e00083a8301eb83b1793e819377c83c3d838e0f670c37b7053ad3af0e138e0000f025b3b883c0001ee83a39337d3822021773e92638383e73bb1c013816237a38b81e37a0003822be4203c7162135801, 0x7290003f87287280006e87277270003827123ad3af0e13cb8011623c781e1384143fe2be7043e917938e00080c37a37a00037a38e38271283f4158403934001eb2dc2df3de37a0004153822982023d33913e92178383e73bb0a013838c840000, 0x6f13863eb1eb3956db3950003821791ee1eb3b416239538b39500039a73272d00072c72d72c00039973172d00039973072c00072b72c72b0006e872e72c0006e872d72b00072a72b72a00039a72c72b00039a72b72a0003f872972900072a729, 0x7270006f13863eb02083a1eb1ee8036db70c3b47050f63ad3af3910e10200006f115a37a3863eb38271283f38e79072772872972a72b72f72c72d3953932952982027333a88031bb1714093200a04073f03a73a202002000039a6e8020020000, 0x3cb1ed72872707713940e3df3812dc1784003830f840e0007281ee1c13933fe29872800037c83a7271c01393e03811787283832dc0f840072800083a7281330f03fb7280001c01393dd3811783e93838371927280004143fe1920f63e9381178, 0x38382f1784163e719272d0003811783831606fd38a72c0006e871b72b0003f871a72a0007187297290006e87197290006e871871800071572971500039a71672900039a7157150004237287280003f871472800002037c83a37a3ad3af0e1824, 0x71a71b71c39d39e3f072209e3a74091ff7220000f81604006fd10f80337e1723e918c8372be1926e43c410b73000037c83a39672e3e938318f0f81631604006fd82e10f38841a10b72f0001753a024671c39d72e00037c82472c1391637f93fe, 0x37c83a40e7904247056f27286f47156f57296f672a6f872b6fa6fb6fc72d72f0e173038373270c71c17202000080317271e37e71f1330f018c7203fb4161077311752153df7320007223f03f23207310003ad781726741703710711714716719, 0x3d73e84202117087210006f115a7777903866f26f46f56f66f86fa6fb6fc42472871572972a72b37c3eb37a8031721bc37e7210f040e0e139e7313a72481fc3f240732040e00039672e40e0006fd6fe6db6ff17237a0006f115a3863eb37a020, 0x71471671971a71b1eb3df3d483639d7fe1bf1bc42c41279d32205125e3d34096e421624741b3f00541fa3a039d00039e3ef1726e40003df00e4163e94222121756e471c05139d39d00015a3e53b90150150002471731fc3bb3d10510783f7261, 0x8094164372183b13d31ff39d0001eb3df43200e3e93ef7fe1bf1bc42c32241441f21641c41b4373b140929640d00040d3a707673e3b16e671073578173673d73873c73a3b10003ad7816e643274170371072679179379579679779879a79b711, 0x3a23ab0153963881bd0170f23f34071fa01500039a3f80170170007210150513bb8371761ff3f70782167fe25d39d41c2df01500039d3ad78172674170371071171471671971a71b1eb3df43200e40d17217524971c37e71e39e71f7207221bc, 0x3bb71100070640941c25b05341f6e40001fa3fb4092112003d73bb4320003a03e51fa4074097072003bb40d00018c18f41d39d00015a6f102037c83a3863eb7777906f26f46f56f66f86fa6fb6fc40e3831606fd8031bc37e13b1630f8397389, 0x1c237c3863eb31f13b3831783813f27f91723f78033cb70c70539d0006f115a37c83a0203863eb7777906f26f46f56f66f86fa6fb6fc40e38316316013b6fd37e8031bc0150a00e13961ed1bf39d83140d4323e86e426171183d0150001fd261, 0x1eb1ee6db3b46e400002038637c83a0158241ed39639d40d40e7904383ad09d01500015a83a1c238172c6fc6fb6fa6f86f66f56f46f23cb3f74142002613e840e0001c21ed37c1637f93833f717882f10d3e73df2dd7343e040d0006f1824, 0x80317171e37e71f1347177203200a073140739e3a71fc72d00039a73d72c00071b72c71b00039973c72c00039973b71b00071a71b71a0006e873a71b0006e873971a00071971a71900039a73871a00039a7377190003997367160006e8735714, 0x2000071216213a3937042953fe40910e13431f7307313d81778003e773000017118b3b87310004153c72173e70512bd8193c87300006f115a0150203863eb6e483a39337d38229580177779042471472871671571972971a72a71b72b72c73e, 0x40d3fe1391368308057ff72d0006f13863eb1eb1ee6e48030f670c3917057770200006f13863eb01572d02083a0f61eb1ee39180377770c7050150006f172d0150203863eb38271213a16238b7301eb1ee8036db70c7057773ac3913cb261414, 0x7320001bc1c21781723f272d0007904354363ad09d4360006f183a0200153863eb8036db70c7057778241ed3b272d3811783830f873140039d40e43939d00010f10b3df7310006f13863eb6db83a02080370c7057778241ed3b23cb3af3ad7f9, 0x40e0e13973ab3a21763bb3f20517213b940d00015a83a0201ed39639d1bc43640d1c23860f816013b13740e7770e17333973ab78573478773578978b37e1724323a23f37217360003f83997887350003f8399786734000732782733000790783, 0xf62df2dc2193fe00e4031392150772953f309d82341380b25d7210003d181c2de2153fe1398162193f309d1364133b905043600016316040e3e91781723c040e00083719240e00083a0201ed39639d3861c240d1bc43672d3830f813b736, 0x7c029e63e72d0007d40e60e60006731121120007d40fb0fb00029e2a07be7210007d42a02a000067329e29e0003993b13b10001721780201ed3963863c037e3b87f971c18c72b41672a82d7293fe7151397284243ad4367213df816077436, 0x84875e7108595242cc2d507021043d73800084878175e7267107036e610212c1470ec86873652e46a1062100ab44144e1677370007de1671670007de0ab0ab00084878175e70384c1d31b65c82cc2d55607360007de1471470006731cc1cc, 0x84875e74172671073a20d73c53673825773a00075e71073a20d74172670384c17018a73b8704ea25773c0006e615314b73973b00075e7417267107036e65238621f673884c17018a5524ea10114b73973a00078174171070384c1d385e4ce739, 0x1701b618a4e014b1531064ce10312d0ee5c873d00075e6e685573c1034be4bb15378200084875e7417267106e685a73d18516d1ac4de1010eb1534be0ec12c1025c773d00075e6e673c1024be4bb15373d0005555522d573c0007d41f01f0000, 0x1ee1ed3e385e1e57c029f1e21e76cd3e30007be7e185684f3721e56d01e50007861876cb1870003f81867860003f839a16e78300073773a1f00e673d7820003f873d73d00084875e7417106e673d7c50097c77c87c97ca7cb7cc7c47821d384c, 0x20d2a172d0007d41661660000082fc2fc0003f88663e30002b072d7be7e12c72a063e1cc1056cb8563551b500015a7827831873e31b56d06151f01057381050003991051050003f88646d00003f81b51b50001b51b184f1b500039a3e33e3000, 0x20f6ce4df2b579b0003f88617910006cb85635572d0006731961960006732c62c60002b07217c65060fb1451120e62a11b54d93e31052fc30016661572d7881b500039a3f87887880001701b618a56d78800084875e7108572d520c52459e1cc, 0x7106e679d12c85312e85486e18616e86f7ff0003f879b79b00075e6e679b85079d10279b00084875e7417267106e684e85a86706d46a0c979d0eb1531274694be18516d19656b79d00012e44679d0007c50097c77c87c97ca7cb7cc7c41032d9, 0x52855a0e81004c37ff00075e6e60fe05a4411d10007de0fe0fe0007de1d11b500013910741572141640e1501b57c01cc2c67ff7be72d7e11051050001121967c02c67be2a072d7821877911f079b8507ff7ff0003f87ff7ff00084875e741726, 0x1315c88000007817417106e680015314b13180b80c5788000002352284fc80c0006ba00a2282280002b32a751580b00084878175e7417266e68000700970477ff61f2ca8000007de2ca2ca00084875e7267106e61d17ff2cc2d521043d800000, 0x83184f8567ce67c68c35b69f6603468360006b96cb81e8303337a929f8310007ce6778300007c56cb7c77cd7c87cb7c97ca81e0006737cd7cd0008007828190006e670371072674175e7818481b51b116e1d785e1868001021470ec14f4c3106, 0x32484400069e84336069e0007a57d46777d669f34566068a32784300069e68f68836169f66034269e00068567b68032d3546818420007c50097c77c87c97ca7cb7cc7cd3238308400006737df3233326713230006b97c01cc2c67be7e181981e, 0x6737df7d47ad6bb7a700b69f7d66726ce6cf67137033067066e33132732f35965f68a6853423270006737d47df36f67233032467684233169e67084567200036f33266169b35535b69f66034237567867e68584435034b6a884500067366268c, 0x32a00034367867e68567134b6a667200036534f68a6710003716cd0097c57c77c87c97ca7cb7cd84f7e135935665f7ce3756777a83237d568b3616700003716cd0097c57c77c87c97ca7cb7cd6623567ce6777a832368b3613343273310007a5, 0x34a6a967200066d7c07a87ac7ad68b33100b7a77c635e3616bb6700006ce6cf33466d7c029f37184f7e43316706cd68b69b3757d567267c3337cd32e32f6a268035735268d69434c3310007d432e32e0006846a632a3527cd00067366d6a732a, 0x3f81857d20003f839a16d7d000067313e13e00079b6a97cd0006731c81c80000f920479b6a96cf0003f886d6a90007d42042040006626b96cc6cb81e83129f8402a18307ce67c36f7a86707d06ce7e43343763473737d268a6806857d3352, 0x8007376a96cf81916619678857a4d979b2550364682550003f818279b0007371451cf78220479b6a96a90007d41cf1cf0001391074157214161056b983667280000c7376cf8191661961c87cd0e613e8584ce7d07d27d656b1050003f81ac7d6, 0x1e57c029f1e21e76cd2340001391074151721781903ec4162151613b972110536135e2346b92556cb81e8318408307ce7a832736f29f7c07be7e17aa84f84569e8421050006b981e8307a87d57ce8406cb6cc6706ce334376327327000848, 0x3558570006cb32383667b68b84384d00084467c3478430006cb7a933329f83600066f6cb1da2d335629f1cc5506cd0007c02c655055000000981e8318408307ce67b68b7a884357a68f36067c68c34766f0006cc7aa33425557a0007df66f255, 0x29f2a12d836f7e13286ce8612db1e956986200069a37565f6983573363346918610006cb37634737367b69a85a36f85686032884f85a0006cc6ce37086000029f7c085685733885a0007be7e166c66884f37636966166d66a6a87f034600c6af, 0x8640006ba11c11c0006ba0ff0ff0006ba0e90e90006d118a17084c0eb1531271012db8475690005275c119a2db00037637369a2d80006cb6cc2d836f8566ce8607c084f6627e18613732db1e95691e90006cd84d6cb6cc67c68c85a66168b7c0, 0x15684f2d80dd15c2b95200dd0002d869a69815f3740dd8665206b80962a735a67a86751764b11f0dd0007f034a68286700078175e7417267107036e64471708642080fe05a44e8660006d184c1d317018a5694ce0e90ff14b11c8475bf52519a, 0x1391074157211901ed3df8160773ad41682d40e6cc6cb2348620dd33d33e68f15c29f2a136f7e46ce6903570dd00033e33d68f6cc2c632984f33769035a2d42b162115c0004161078626cd84d6cb6cc1394151e929f7c07be8566617e13262b5, 0x6be8007376cf8191661967887cd4d90e62b96901482ce3291315be1480003991063290007374414470ab2ce00035f2d42b16212b900068f67b7e17e47be7a82346907e232f35f2d42b16822aa2ce62f2aa00015c6837d92340007a57d815c000, 0x7d432c5170002c76cf2aa7378002ce0006737df6763306636663606bb67a66435e32f67b2aa00015a8487bd6908007376cf8191661961c57887cd4d90e613c2ce3291315be1d20007d413c13c0007d41c51c500015a72119084833d1d268f2aa]
private def sub_c_1_2 : List Nat := [0x13244751c2b90935bd13200039906d2b900066c66035c1d20007211611901ed1481d22ce2b97e11cf2aa81914800068b7212b968f6bc8008197371661cc7cd1417be7aa7a82342d85171c914066e4d23362b90007d41401400007d41c91c9000, 0x1967cd4d97881410e666114844751c2b90935bd14800015a32915f5d314800013910741572114833b33e1327bd7e91320001391074158001327376cf1320008481391074158008197376a91661cc1967cd4d97881410e66612d866266e5f61d2, 0x1d47c06be67b7c67e16a97e22aa7e47a867d67534d7e366a1e70dd0006b97bd7e66bc7c07ac6be35f2d47c67e132868a67a7e71da7ee32f3597e86673423506ad68115f1d40001eb2cd1d455f15f0008483fe1391074158007376a96cf819166, 0x3813bb0e11903970dd00083a1ed02040d41682d01542239d43a40e3834360f01721783963867f94033fe1071393df8164152150773ad39738d3b14241901617283ec3b971572972a72b71c3a839e09e3f03f32027211050dd1321486b97e66bc, 0x39975b2cd00039975a2aa0006e87591e70001d41e71d40006e87581e70006e87571d400039939a75614800039a3f875413200074f75010500039d83a40d40e3831781720dd18c1923ec0dd00083a39d40d40e3831780201ed3960154220dd, 0x1723830f816316083740082e05110f3c441a10b51c00039a3997694d20004364d24360006e87664d20006e87654360003f839a76440d0003b140d3b10003f876340d0003f87623b10006e87612d400039975f2ce0003f875c2cd0002aa2cd2aa, 0x14b4cc0003990fe6a900039a3f885e67600078662178362f6636645746660003f81a06640003f81b16630003f839a16862f0006ba1681680003f817f6210006ba17f17f0003f81b55d30007d42c92c900039a3f801a01a00083a18c71f75d71e, 0x7908501db1db00082d7902c91517377821668501db1510003f879d1db00015a7c01618487905d38006666766b97bd6bc7c61db15135f2d34cc32867a4c532f55c6a955f5282cc1510003992cc2cc0006e80e855c00015a67b55c32f6a94cc4c3, 0x1015f300082d1517be7e61cd1438007374c524c4cc73a55f2044ed15100078175e7417107036e65f385f20d55f0003f88634cc0007d424c24c0007d414314300010714129e1511510001514c58006bc6be1510007907371db2041667824c5000, 0x36f8621e96ce33e7e433d68f69035715100015a66f6cb0096cc82d1077be8567e11cd1432b51562a184f2c62da85d24c6bb16f1b21d886b55085971c4b972100039910071c0006bb6cf4be8596bb0003f884c6cf00015a5524bb5f36bb000399, 0x7e11432b515684f2da85d6bb24c1500006cb29f14136f1410002a18561e314115036135e3271410001606722b015050615000073729e7be1cd1434c524c4cc73a55f2044ed1cd00014129e4c529e0001071516cc6cb6cd84d7217c029f2a11e2, 0x5bd1560006e80ec2b000015a78324c1f01cd86f29e1cd00039910229e0003f884e1cd0007be7e11606cc0096cb81e72d85684f16f1e21b28307ce15635b2da86b7a866085d57a24c8458593762ba5201560001cd6cc6cb1417c01cc2c67be856, 0x3eb7906f26f46f56f66f86fa6fb6fc37a37e10742472871572972a72b71e71f0e139e0512603d382d07821801a41241a3b909e3f201342d1511501871561418006b97c635e01300015a7907c01cc2c67be1431566766631cd4ec86c2b029e07f, 0x6fa6fb6fc1056ec1321481d41e72aa2cd2ce2d43b140d4367684d276a42472871572972a72b39d0153eb72f0e139751c4163e942217237a37e39e1600f076c38d3a776b01380609e01a3d382d07818d4120130000f61ff3bb01a0006f115a172, 0x1723833a216013b0e13f43963881fa1bf0f240714100015a83a0200dd82477779038673378573478773578939d0131bc78b0154082950f03ab37e0e11721fa3963833a013b0173f41320006f115a83a0200dd8247777903866f26f46f56f66f8, 0x1fc3d337f3b921610c0513bb01a0002dd1092133d337f3b901a05101a0000208241483961503d10783d326001a15100025d0f21fc3b91500001bf18d1733e514800015a83a0200dd82477779038673378573478773578939d0131bc78b0153f1, 0x39672e1bf1731483833f03a041316001f3894077062961510006e839a01f01f00013201a39d83a0131bc0200dd8240153f13ba3801720530e138339616313b1bf18d3bb3f48262003d315100001383a0200dd82401514115141301a7fe2960f2, 0x1fa7063a03e826183d71113200015a83a0200dd82477779038673378573478773578939d0131bc78b13201a1510e138d38916001a00015a15113201a83a0200dd82477779038673378573478773578939d0131bc78b42472871572972a72b015, 0xe139672e1bf38316316013b37e13201f1411560130003ba3f40531fa3bb3fb20021170642d15600015a0e177779071471671971a71b72c01f3a03e82471fc3bb15105325b41e01f0003a673e15100001f3fb40721129642d70601f0004083fd, 0x1c183f4213c70500dd00015a79071472c71671b71971a01f0006f137c3863eb1eb1ee6e43956db70c13a7057773ac3913cb26141401a00015a01538683a02039d0dd82477779042473372878571573472978772a73572b7890131bc78b01a397, 0x3b08037907141eb71639371929529871a3a871b14172c38b1511561d40002970f437d1eb1ee3d81560000e20e139814100001337c38271201a3930dd2953ad73e01f13200001337c38271201539329529873e01f3af7773913cb8013fe162730, 0x2c72a02aa5514c51960e64d93e31d90002c72a055116619665030056c61520d2aa00039a39920d20d0001eb1d41cb5511e70006732c51d40002951347173223214214071500dd00001337c3827121d401a3980dd01a0006f115a01337c3863eb, 0x4ec86c2b029e0805bd08000073773a1d900079080081973773a24c13e0007907e08007371d900c1127be1d41cb81973a24c1120008007377902c72a04c58191120e613e1661c88584ce7d07d27d656b1120007e08001eb79035e1d92d21e77be, 0x1f62aa0007378482b91d946a1e72710006e81e71e70007de2711e700084878175e7036e62ca06d1cb4471061315c252819a1d900084878175e7030970705c252819a1cb0001d41cb13e6bc6be14508024c4c51871cd08000015a7901d9676663, 0x2a12b615736f1451cf8561121d485d24c6bb16f1b286b85952413e2a02cc4ea2b32a76300800003992d52a000039a39921013e0006cc6ce2d91120007901120807be7e62c72a080013e4c51661960e64d97883e327186f85b2aa08000039a6e8, 0x7906cc6cb84f1e58561592d785d2590966cf5d016619678809600084879052e2a01421cf4be0961662ba85412e52d0960003f812e12e00015a2b52ba0003996e88532b50003f88651cf00015a3291420006731421120001088480806cc6cb29f, 0x7902041f079109600071210842e18b1eb39301f0801c13d32162dd10c3bb2be3c741215609e15108000010842e18b01f79041542115015109e4204073fc0510783d31773bb0807c00ed1127be2c70964c51871cd79185c1661db0800007be7e1, 0x79071380318778367607f7be1d40960e685c73807f0007907911cd0960003b07906636766667835d37138031430968501db6d01591e529e07f86812e4c143e2b507f00015a14b2b500015a29e2b06632b529e00015a29e1e500015a147159000, 0x15e1433751875031430003f839a17018700016215e3754dc1430006cb36f35666f3273610ed0000ed1e32a10960003b007f0ed1e324c0968007e06be6bc07f00073773a0f92044cc4ed55f0960003b079071380307f7824c50f907f0003b0, 0x15700085d1031030007c50097c77c87c97ca7cb7cc7c41030ee5231030006cb6cc10c2dd21684829f2a12b615736f7e12c98600ed66215e0e61cd1431430001f820f5231cd00084879085d73d20f1f014315e0001435d213e1425034ea2bb143, 0x84875e7417267106e61010eb12785352d84c18516d52e56b8651960938550090090004df5d01f81570006cf12e12e0003f885512e0007c57a46cb6cc1032041574df1f815e5d012e10300015a15e15e0006e885215e0008480ee12d536736, 0x7401082983a820284801a01538c39e3a70dd3e942e0807173fe1bb2162dd4154213e71502be1901513d13fc3c784b07f6cc7c56cb1e17a40961437c01127be8567e12d784f2b81031f012e1570ee12d00973685452e52d2a00150003f8009009, 0x1f38217101538b0e139f80170b0150001561621518010e101500038671301337c1323b080301f1eb3932952983a80150e138b15115601300001337c3867131328033821713b079042472871572972a72b71e71f18b71237e01f1eb39329573f, 0x3d13fc2df1371bd42e01a00015a0110110006e80110110000133923867138031eb37d3930153cc37e17138216338a0e13a93880f40150000133923867138031eb37d39301516316038a0e13a93881560150000133923867138031eb37d3933b0, 0x37e3891711fb3823a116338a0113880dd3c63c40510dd00018b25c3e83e913b0dd0003921713821631eb0113a901a3bb0510dd0173d110910b07813226226041c0110003d33fe1901c041313200081d3ed3e982e0dd0001761ff3d3216078404, 0x38a1503b93c40172471fc18b3bb3d13e807821313b15e1323fb2623e941621213200038a37e1710513c63bb18b1761ff3e83d315e2163fb40909e40715025f41c41b2dc1500001bb13337815e0000133923867138031eb0153983aa37d3933cc, 0x8031eb37d3930153aa3980dd1321603b079042472871572972a72b38217171e71f18b3c772039e01f73f74010838b38c0511503bb3e77047601380804160800001711772471ff7223d31bb21741515000038671380337e3893881713823a1163, 0x7c56cb1e10967a41437c01127be8567e12d784f2b81031f012e1570ee12d00973685452e52d2a000900040940709e1500001341374071320000dd0133923867138031eb0153983aa37d39313216038217108039f80170b080000013392386713, 0x13741609600038a3b001f15182e2623e815015e07f0003b001f15116273f3aa79038642472871572972a72b84871380339217180137e71e39e01a16074071f3bb38c10818b1324162621501bb41540a83809e42e4213fe1091903d184b07f6cc, 0x150003ad16316138337d3c91eb1ee0503d600d1754163e51bf0150007128011620110000133923867133b080301f1eb39337d0153aa3980dd0801561621510093823a116037e38938a01101a3bb07f09613b15e4163fb2120090003ff40a10f, 0xd1630f34003833d61c380201500001339200973e01f7770113820121560156f701a13613940a0150003820133923867136e437b37d1c11603e882e01a00001339200973e01f7770113820123af3867130156e437b37d09613b1c13e93fe3a4, 0x38d1eb1ee6db70c70577701239100d3de01a1fb2013b825c3c94163853ac01a0003921ee7773910f300d0123af3867131eb6db4001c37fe3ac40a07719313640641c41426001a00000901339238671373e01f7770113820153931eb1ee6e43d8, 0x38671301501a6e43cc6fd0117906f26fc7f56fb6f56fa6f66f801100038671301339201a6e439337d0f40153cc77701201137b38207f0801c13fe6f73a43e90110003e809682e08000013b13740a07f00001500901339238671316216138337d, 0x133923c738e05042101a00037d0090133920151603cc38273e80101f77701500037d0110090133923866fd6f97773cb80138137b3820123ff3e810f82e1914163c641432118b3f382001500037d39313b1c13fe6f73a43e9012000009013392, 0x3926e41c31bf3ff40a29729640607741277017980201a00000938601501f6f973e6fd3cc01500037d0151633823930f70133927773cb70b3913fe1c113a3ff01a1910804163e92190150000802bc2114190800002bf2bc3ec0800003ad01138b, 0x38371221217581a01500000901e39100d4000f76f77121393bc0130001931eb1ee3b41621633b23c718f0110003867130133920090110151eb1ee6e46db70c3b27053ad3af7773cb39100d01a3f64004161636f71937121393e8009000386713, 0x1e00037870c7058281c377c0114000760130000091eb1ee6e23b43b03ad19341509b0111c37120130150a107a41b0533e741f01e0110003bc16338321840083925c3d801e0003ad1ee1930091eb6e24150130e10a13d33de6f7414807400410, 0x4243b00e03d301570412e00012d12e12d00039a74712e00039a74612d00011212d1120003f874512d0003f874411200015a75210300015a0ee0ee00039a7430ee00074f7420dd0002bf82871d01e2613913fe3f780d3e92120960003d43ff013, 0x1560004230dd3843864240ee1033ad3b011212d12e13274914315074c04e4264272bd4143e781307a40525d40410a84112e0003f874b1500006e839974a1430006e83997481320004234243b03863d432270d0a100d41612e43012e000386423, 0x1e10003b03ad0a70a97be1db0007d40a90a90006730a70a70001eb1ee6e23b03ad4153bc09b1c313941677c00d8063f20e12182483d381a1cd0003b03ad3cb07a77740509b15641f3e704e41b15784110a15e00041a40425d15700005405341b, 0xcb46f2c900054e52e0722c700029e2b62b82bb56d2f130b6052c50006e825a2bb0006e82752b80006e88462b60006e839a1f929e0007d426f26f00067326b26b0001f820f2a12160006732e620f0007d42e81f80006cb6cc3b03ad0d60d46ce, 0x2c90003f818a18a0006cb6cc3213b03ad26b1ef24c26f7be8562a184f0a92890d420f3163707884722c554e2c720e2c92cd25659e48257d0cb0910923132870062c70006e825625600039a6e81f52cd0002c97d646f54b0cb2c900059e60c7d0, 0x2e800039a39920c2e60002ce2d25382430cb5a253430b2cd59e2da0002c92d42d92032d400039973c2d90004142d22d41871ba5a22d40004725382d42d40000723755682d400029e2bb5a259831e2d20007d07d27d65762ce00018718a1ba578, 0x6cb6cc1db3b004e3ad0503d326141432141d3f34382120772984064258022c745f1f725928d28984f8566ce7e11f87c029f0ed3146622c94722ce46f2d41042da2032e831e1275024e904110400015a1271270005765b804131e0002cd2e6522, 0x1f82c71e80007c57a42fc30b2ce8568607c026b84f29f7e11f80ed6622c92c72d42032d22da4602d200053452206a2d40002b62205e62c70006e822022000000827a2200006cb1e828929f1f720f56c5a224c29e5f01e80006732201f70001e1, 0x16f2ce1e82c72d245e5eb28d28984f85631e7e17c03272e829f2030ed5a24866621b62da1040003f81b61b600039a2353270001ef24c26f56c2a120f2d20002cd2565762c70001c33214382ce7c57a41eb3d630b2fc1e88568602d226b84f45e, 0x2cd25656b1b40006cb6cc7e126f7be2557c023e29f31456c2592c55f030b59e5eb2cd17c0007d417c16f0001eb1ee6e21c33ff3d32614143ad82107742d3b004e05032141d2161e16cb6cc1db3f34383de2122984061ff8023d64251041891b4, 0x7a82642da1c553c1ca00015a2c72da0006e80e92c70006732642640003214382c57c07be3722cd0eb2564de56b57d0fa30b2fc3136116a832d6a436566035b59c64f1e820a00039a39920a1e800015a0eb0eb0006e80eb0eb0002c55f030b5eb, 0x20e56b36e0414b610400048357d04120e0006cb6cc3272e62395c74b620e2d24861890cb54e1890001277d630b2fc1ca31331e57d3273295991ca00039a22c32900000822c22c0002b32ab63b31e0000082ab2ab0006a84b67f01ca09167d4cf, 0x3b43831cd04e3b877c1c38023d38071db3b21613c53ad0506e23ff26141432141d3f34380f63c23de2128210772984061ff42d0f33d60e14253b36cc7c57a41e121610416616f78817c2a184f7c028d3168603703722c51b420a1ca60c1895a0, 0x2c52c72d24e12c70006e824f2d20006ba24f24f00039a6e81f22c50006ba1f21f20006e824e20e00015a55c20a00039a6e81f11ca0007de2ea18900015a12c12c00056b7d225678859e78320d2aa52d2c52a052e17c0000090113b01eb1ee, 0x700700038c00938e06f4690415a07c026b4a338e00054b54e06a38d48331636d36c6c438e00066c66836538d00052d52e2a038c00029e2b856d84938500052d5c137a3800003992ca37a0001ca20a20e2c754662f6645a72ea00015a2c72c7, 0x39a16739700015a2d52d500039a3996e82d52d50005273952d54ea5281f92d50001060ef52839500039a22838e0006e825725700032143817c18966356b7d22562b37880e10092ea38038538c38e20d0070070000e131431858048704604406f, 0x2aa2575c157f4df58037a2b33186366142390fa64039e0003214387883f305056b2b32567d217c12c1890071e72aa25738557f4df58013e38e31839839d37a5a762563a2f10fa24364300700039a39920839d0002d55c23972f15a73980003f8, 0x2db5a21ca20a20e3a139f4e43a20003f82db2db0002e67d02cd32766312c18939e52d38037a1ca20a20e39f4e456d3a139e00015a1313a100015a39f39f00039a39939f39f0002b32a76290ff2094e139f0006ba2092090002e62cd3273211e7, 0x15a11c3d80002572aa1e73277d02e657f2db2b32a737a6303aa3ac4e73b100015a3ac3ac0003990ff3ac00039a3992093aa0002cd25656b39e0001b42aa25756c1b40003213f34380500073272cd7d02e639e3a25c72aa25756c00700037a20d, 0x78856b2b37d22ea3803852a03e306a38c4464a137a06e5284d73971c636b5ac06a0002572aa1e71b418912c6637883213d30f35ec3b156b2b37d238557f13e38e39839d37a5a76642f13d86434ce2433e315463a56531831800015a5f33e3000, 0x3b21613c53b316f6e23ff3d30f63c21668071db3ad05026141432141d3f34383b83de2120772984061ff42d0f33d64250077e126f7be1b466318939e5ec31806a3277d02e652d38037a1ca20a20e39f5714e43a106a00039e1b418912c6637c0, 0x4270003f86e840d40d00017f24f54640d00030b7d63272e656d3f15a278320d52d3f60002bb2a72b330b7d666318952d37a3985275c23eb2cc6293f10003f817e3eb0001ca20a20e39f3980007836d038500029e2bb56d1c60003b000904e3b4, 0x43e5c22a02cc6294830001ca20a4e343e00030b1c63857d61277883f640d38c37a1e520d4eb4272b34e92a34365a21893f12a05c21ca20a4e33f600013e38e5843971ca5284360007de2a32a30001c656d13e6160fa7be26b1b41896195c220e, 0xfa7be6437c024366263a30563b5fb31e2547bd24300015a2b02b000030b1c63851277883f62cd25648352e13e2a02cc56d2a76302a348762938500015a48748700039d6a94e34870002cd2564de1c678837a1e520d4274e92a72a34365a2189, 0x6e23ff3d32614143213f34383b23b40f33d63b004e3b83de2123ad8070772984061610f63c23c50504253b316616f06a12730b3851e72b02aa25756c4df2434e93272cd2e656d2a780b3ac2da6305d537a06a0001891c62b356d42713e37a616, 0x66312c4d72392390007d62e82cd32730b1275a266331444a51e0fa23953423900039a3f844a44a0007832aa5334270002e62cd32730b12738556d1e72b02a780b3ac2da6305d537a3f60007d678625738553324c31e0001ef2032e8254000009, 0x2211ef20345e2d42d40007d422122100030b7d61273d63b23272cd25431e2392b356d24c45e2e84270915a266312c4d744a4ea0940fa3f64865345f40cb23900015a3f63f60006e80ef3f60002cd32730b7d61273d63b23f624c45e0914275a2, 0x2432430002b330b04e41d48324c3856421e72b02aa2434df2430002562b330b7d612745e42709104144a5d36766635a213e29e10261f5f037a1e72d548300015a1021020003996e80ec1020001020ec5c80ec0004275332b05024d728944a000, 0x12c4ce3ac2da52b4cc0004e92b012c5f05a229e4cf00038557c2aa4cc00030b7d62211ef2032d42b65f45be2a02cc07246048367656037a1e54c507200015a4c54c500039a3996e88644c50003f81d34830007d63d604e3b82123b22562d431e, 0x1a01ac18516d5731850002572a37862b60eb5364871b64c55f012c2430001ef24c56b23900004e41d3d63b23b812730b2392430724cc7862a325731e4873852b624c5365f04c512c07200030b7d61274cc24c4cf78320d2aa4272b65365f0483, 0x4cc5764e912c4cc0007832aa4cc4cc00045f53752306f4cc0003e30eb5bc31e00056b63f20366312c6143e34e920d2aa5232430002572a37862435335eb6cf1851895365702b82bb39739d1ca8495256192cc1ac0003f839a18518500016817f, 0x23429d5153ac2da3d852b57362f4d90007d429d29d0007d429a29a0005eb2b65365f01b64d700039a2242240007de22422400037a20d59e4e91893e30eb6185c120e4d200031e4cf4e978320d2aa5234cf0002b01e512c5bd4cf00022120331e, 0x5764d77831ac0001ac4cf4d24d11e72aa59e4e91893e30eb5c139d2c057029a23429d5906303aa4cf0006732c02c00001ac4cf4d93e30eb2ba66345f52d0946cf1855362b85de3ac2c34d14d10006732c32c30004e97832244d718957029a7a8, 0x44a3180077e10410005331e742744a0695c139d31e5ac29b2c78495f85713d84cc44a00039a80c4cc00015a6a931e00045e3e323931e5c14ea39d38e29e1875a74604be2f10fa5345f40cb24300015a1532390003d62391ac2434cc4cf2b012c, 0x42d0f33d64251ac2567d22d404124c26f0070410003b000904e3b83de3b43d38073b20f31616e23ff0f63c23d62614143213f31db4253c52123ad07729840643805041d1ac2567d22d42b31ff42d45e42704159e5a066312c1895331e7257243, 0x3180004271ac7866635eb5782b03a14ea2430004275332b02574ea2b52394ce62f6214e71ac00007729840626124c26f0070070000093b43d38071db3b004e3b21613c53ad0506e23ff26141432141d3f34380f63c23b83de2120772984061ff, 0x93b43d38071db3b004e3b21613c53ad0506e23ff26141432141d3f34380f63c23b83833de2120772984061ff42d0f33d642506a0720413272cd7d02e62540074272432b32a73185331e72b02572db37a6303aa3ac4e70070007866633a261e, 0x24c19752d40d37a2db20a20e2432b523950d07200015a24324300039a6e88472430002cd2b03b11970007d02cd2a72bb18a06a37a38c0722570720002e67d02cd61e63038c12c3aa3ac2aa4e70720002e67d02cd2db39806a0007d4197041000, 0x722b331837a2e67d02cd32766312c1ac52d24c3b13a20002e67d02cd3272db1ca20a1e720e2432c72b51422393a16191971894c16056643180003f819a1970002e632707278678366361e37a1e506a4ea5783a10720002e67d02cd3270721ac, 0x63080b3ac44a0002e67d02cd78625752d3f10002a72b312712c3f125763080b3ac3b10003a266312c1ac4bb55226b0fa7be3a20003a252d7867835783a20002aa2575783a20002e62cd3270722b331837a3a25c72b02aa2574ea5783a1072000, 0x3aa3ac6191974d15274e11ca4d70004cf3b12d262152a2cc3ac6191974d14c14d200015a1174d100020e3eb5274cf0002b32a72bb3985273eb1976295c22cc3b100030b1272e67d02cd3273a22b32a72bb3b13f163044a2cc1023a20002a72b3, 0x20d1e55275594d91ca20a1e76646662c75335c426b24c2647be3a212726400013e3b84eb4cc2b55102420fa6273a20003272cd7d02e625407212730b3a237a3b14cf4d24d74d93971975710720004cf5275591ca20a24362f4e12b54d90002cc, 0x2cc3aa3ac4fc1272db20a1e740d5d36635b12e32f14c26192e02640006732e02e00006732e32e300037a4cf20d1e52643aa3ac4fc1272db1ca20a4e126400037a4cf6292b32641973a26172f126400039719761957113e3a200037a4cf6292b3, 0x4253d607220f1ff2122642b60eb2564e97862a32574c54bb43e53626b1ef24c7be57d0fa2876246693130466184721974d12e05283954c807126400015a3953950003996e839539500020d1e537a3b83b23d60722122d44cf2642a72d262152a, 0x6f26b2697be53c51762f6216085742570010007d42692690007d42e12e10005c26192bb4d70001973a25c22bb4c20002c52da4fc4720003e32a020d1e537a2b62564e97862a34c543e5283971975705c230b3b100020d1e537a04e3b83b2261, 0x6948245e06f26b6087be5170010001e76192f130b6052ea6632ea0001e520d47237a0012e44d784900100020d37a1971892e12e02342695b13aa2c562f5252e40007d42e426900020d37a32130b4c24d74d11892e12e00012344c609148245e, 0x3e34724e98492a34d726400020d1e537a04e3b83b22614253d60721f82643e33b12d447200120e2a33eb4e92ea2b32d50010003f806f2ea0001d384c53c06f0001e520d3e34723b12a037a32100120a1e743e2b32ea1971892e12e02344c6269, 0x6d184c8514c353b0ea2d40007d67d23973eb1975702690003f885126400004e3b83b22614253d60720017d27d62640010002641ca20a1e720e2c74e35700eb1892e12e060523426926400020d1e537a2e42640eb3b14e96182a32640005c12a0, 0xec52e0ec00015a0ec0ec00039a0ec0ec0001318003771b118614b1537ef1d71b516e6d46d506f6d66d71060ec80b80c5780ec0006d16d26d36d484627525a0ef1f98474ea14714f06f4c306f0006e827c27c00015a2d42d40006e82d42d4000, 0x1f24e514d0e80ea1000003943778511691824c11a017f5720ea0003991170e80fe0ea1221005c00e800039437719a16717e56f1860006cf1852642690ec2b82da53e4c01470ec00015a1471470006e80ea1470002641856cf53b2d427c3f6142, 0x2b04ce1f90001973eb3974e14ef2a723912711757050f2ab1b50003eb39762f6214e11b10002b82da1001823973eb2c718200014d48366653e27c22038c1820004c14c011714d00015a14d11700015a1001000003771a63941691821863a324f, 0x1a60003f824f24f0003998511d72ca56024f0000ec3975d33eb1971f92b53ac3d85bf0fe56e5a76212fc52b5f727c10100038e62f4e40fe2b30fe00015a0fe0fe00039939a0fe0fe0000fe2ca56010120c4e30fe0005d31b11b53aa56052b3e3, 0x5a62e40003ac3d811c6212d51893005bf5f739d1f35a662f2e00006e839a1f31f300061c5c52572d50003ac53c52522053b24f1a62cf0ff11c00015a0ff0ff0006e80ff0ff0003990e90ff11c5c30ff0003992cf2cf0000082cf2cf0003f81a6, 0x6e80e80e80000ec1821012e03b14c153c0eb0ec0000ec1012e07a700b48362f6216646662d92e42c37ad50e2a33b11894c23b100012c3004e722422d5a64c200039a22d22d0005742242aa4ef2ba3b100066462162f2d51893005bf5f739d1f3, 0x4ce5d378327a47227a00053c5250eb3aa4fc4ce78327a0007d626900a5c12a02cf1d51dd0003f81d51d500084c85155a1d50006e83f800a00a00000a0082821dd27a1d553e00a0003ac2da3d85bf1820003e30eb1275c110100015a0e80e8000, 0xeb1171d74c00ec0003f81d71d70008511d75461d70007865d37836633b12ce14d4c20003f81d73b10003ac3d852b5c56632e00002c762f6216644e156e3ac1892d52820000ec31e1594d10e81011821dd27a62f6214fc4e622d2ab4e50ec000, 0x3b40113b00093831cd04e3b877c1c38023b21613b33c56e23ff3ad3d33de8212618070f62980f32124144250770503c24063d632142d4383f341d1db1040070411f820f0720017eb0ec0010000ec1ca20a1e720e2c72822e04c252b3aa4ef1b5, 0x1fe0150002bf1fb2953e93d43ff19132237b0010070003b012e7133d415e4143fe0010093af0760076f73d54001c300100007641609c09f1c38280f72973bd40782a2010070003b00e07041eb1ee1c36db0153e94161794100010010001eb1ee, 0x2121ed3833b216201e00001e70d1fb3913830f70150003b04110753ae0e03ad39b7130543cb0960076e06dd71d37d0153d419139137b7040070002bf4112983913fe1910153e932232141d40780518e0f43790150002462127f33223214073f3, 0x3b00e03ad39b7134110750073c641f3874306dd6e00153a50a00a17fb7fd6f03ff2122953838281623c43b218f00700039b7136dd6e04113b03ad0152951fa82801e7f33f709601500032232113a41d3f33831753b28071610503c509600000d, 0x78012e12e00077f77e12e0003b81720963e93bd1bc1040960003c641f13a1040003c61eb3b817283718f38382539638f3798070560e325f1613913c525d01541f4141bc82d4000960001c240040c80a1c04153b61390150000073e40070003ae, 0x3c41cd2be83718f8253791cd0003c41eb3b81723e93bd1bc41112e10425e3f71cd3cb3910e41ed7793b538a1631cd0003b81723e93bd1bc10412e4113c41cd0510e43887791cd0003ad3b07770e138707537925e1561ed7061cd00077b3e477d, 0x1eb39b1cd25e1621370f40f23f74353a50514254d939237c3960160170160000170090170000512be0a207c7074323903a001701700015a0160160000e36e93ab15607a4d90001ed82f39641c0e307a3ab4250003cb38a6f96fd3a50003b8172, 0x41112e0167fe0173f70a21092131cd0510773ad0e477939038a1630f57f93c13ab0a32113d70160003781eb38a0f71633913b51ed39000010921337f1cd00041c2dc71d41b0a20002dd2de41c0170000962bd3b81722be3e91bc41e3ef3c53bd, 0xa20003b80163c40511922bf1723c516137b05500938309610b10941341b13507b41d3d31bc26240009600000e41241a1351372dc07b4214000a16f70960001720510510003e93bd1bc13741d0510001eb3b81720962be2bd3e93bd3c53ef1bc, 0x16212e37b4002623d32dd07b41a12e0001922bf01d05539000900e41a2dc07b0a23d30a20001921eb0550530093833ad10b01f0a23d307807b3d412e4002950f41513900001bc13741d12e00039137b2600a21620f301d38301d000262260406, 0x84a82901f1510960003b80163c40511eb1722bf1920960a202238310b00e41a2dc02200005581237b8242600f30e00220220003b81720163c40510960a21921eb12e05539137b8242621610f30e04003891bc81c41d1bf0a20001922bf009383, 0x13940a0a20003e53ed1363e741421712e00038a37837e1723bd18c3831eb3913a81ed1922953d93923d425f0563c41613c30a23e53ed1362113fe70a10a0a20002471fc3e73da1361c04123fd2130a20007fc80a0f37f90f63870e30563bc3b0, 0x7913607638f3963e50a20561fc01501500037e3781721eb3bd38318c0a20e20e305538837c3923963c62982631ed18f3d310a10d41a0a200037837e1723bd18c3831eb38a0a27f92622972980563d93d418f3c41613c312e2471733e73b6136, 0xa212e4002471c23e70960003927f937c10d4143f71361397f34201510001ed0153b80163c40510228373c61eb3df10a4141c21364006f041d0a213909b37c0960003b80163c40510228371723c61613c33831eb80a0968121ed82f3df3fe419, 0x3c40510228373833870560a24154000a30560000960153b81720163c40510228373833c61eb1513870e30560a239112e4000f31bc0a37fe4113e802102100039939a0210210000153b80163c40510228371723c61613c33831eb096151387056, 0x9b1c03f32193d481641529581c75540c3c925d0210003b009b41504e3ff0e02140153873930543d72953cb4030160003b81721eb0163c40510223c68373830150960213d40568247f90e23d339610a41241a1bf7f30150000210153b8172016, 0x1612bd3c90220003b009b41504e39b7133ff0e00166db3877730543d76f03cb3914031913cc0f01ed00e3b50210160003cb3fe77100d10b37d3831ed3f72151721783811611360211393f32193d44150f04373b80210003f03e53b03ad37c3b6]
private def sub_c_1_3 : List Nat := [0x5100077100d3cb1ed6ea3831783817f90510510007713b03ad77580721517221907708104e80a3ea4182bd0510003b009b41504e39b7130160e03ad3ae6db3877730543d72bf6f03cb3913fe3e910819137d8161ed1783df3810772153793ea, 0x3ce16181f0510003d42983931ed38377510b3b537916007705618c3e913b1c23d74140560003c64183c42bd05600077100d3cb3b03ad05137d7043933a410b10f6ea38129829737c1ec1743da3b937f1ff18e0503e63ef41909d25c40a3fb09b, 0x220560750960003b004e00701639b7130e06db3877730542bf4163e93cb00d1910564033a405170905600041600d3cb3e93cc7091780512150213813fe3b980e2bd05600077100d3cb3b03ad0513d42983931ed0562151721783817f90f63b5, 0xf31754063790771510000a24330e03936e74340751ed3d96eb0514001c21bc42b05100000e0516ea4033830212152193b93f38080510000e039307500e4336e74346e21ed3d96eb6ee1c24006ea3832193e804e0960072140a20003b004e007, 0x510003e82193833e983b10b18f3c73a500029640b3da0a01bd41405425e4203900004330e00754340a20511513d339300e6e73ad3d929640b0a041442b0541bc3e84002196ea3832170003d339300e3ad00d37b4007757081bc17240a3f0296, 0x3ad6df4304341563ff3d440509b1c341f40004e2de41b1570a20000e03934330754346e700e05109b42b4110a132204e40000d1ed6ea3832191780813810510000e039307500e4336e74343ad0a20513d315121739040a1bf4003a504e054419, 0x2170004333ad0e10e038f3792970f47063831568061510001eb0116db71339b42f25c25f18f3d60a20000e04333930513ff3d409b1ee1c340000d0a10a20510000a20e03934333ad41442b0540530754153cf3d40017136e40a20000e0393433, 0x1083c01510003d43ff0510e04331ee1c30a241600d1510a20003ff0a13d41c31ee1eb0510e04331512173833e939001115100010800e3de2de3900003ff0a13ad0e13d41ee17580637f1560540536df7062176f710b1093c921700041a40425e, 0x4333ad0e12de10b81041437f0532133ef3ce0003d43ff3cb00d3903fe0120f73ab0003cb80137b3bc1ee01201200019170d4143900000e037d09b4331513cb3a42173fe1510003221c141600d2170003ad0a18061566df3fe42b2010f7212, 0x37b0f715e0003ff4331510a170d00d1510001510e00a237d3ff09b0514333ad3ab6f76df2de15640241f40925c1510000e00a237d3ff09b3d40514333ad1513e93223ab0e13ce4024043fe4090f46df15e0f137f1564053c61fc04e3ef157151, 0x13b3c84251cd3ef2012463f24350003bc3820544250003ad0e13ab3ce1ec3fe3e16df3ce0003ad0e13d43ff40229738f1ec3e16df6f741439041605318e13b3c83c71093ce00038f3790f43ab0003d43ff3cb15e70d3903fe0120f70120003d3, 0x540534213ce0002011ff3f51570000540534211510004330124340a20000514333ad0e03ff09b0a237d1510120e10a13ab3ce4358101564053e13e741f04e41b15718d8413f982675313742e0120000a13ad0e16df7066f7414402416054053, 0x3cb3913fe7fd19132113a8163814d918e1743e54dc00081c3b50f44d90004333ad0a00a14213e841543005140b3ce43532140a42025d4210003e94162194350000a10a01514190e325c4033d03ce18c7043ce0002970a10a040a40b3211573bb, 0x3c418e3ae0003b004e00701639b7130e04df3ae6db3877730542617f33cb3914031913cc83c7091ed0213b50210003b004e0070e02140153873930542612953cb4034df0003b009b41504e0223b83ff0160e03ad01538737d39383a0543d72bf, 0x4334034df50250300009b0754155020004332952984df4034150754ed0004334df3fe43440941509b4ec0003b004e0963b800709b39b7130e06e06dd0153874dc0540753cb0214033ae4df0002bf39337d3a47042973e937b40a1911373d9, 0x51e50e37d83a3e925f77a53440710b4d925f0003201be42e4d94d90003fc3d11be53400025f0f43c725f0004df41550e3830f81c13223ad1ed3ab3b53df4d90f451c83551e00010b3831782122153813f013651c0002023bc83a13917838150e, 0x3c64d950e00039b7136dd6e03ff2954007fd2123831623c43b218f4d90003b00e000d4d904e0960210153b807501e7fd82e01e0001ed1ee0e03e841521907538300e6ea4d900029573e01f3ad2980e04df4ec4303d34034ed5030750a13221c1, 0x21950e50e0003f73ad02100e3de4201bc1724113f018c17580707705041c50e0006e73b00750e038313a1627754143c73b56e218e3a50003b00e039305140001e50e3e84152190756e738300e6ea3a501e0003b00e004e0960210540153b8075, 0x4340753f720050e3813bb0531513cf0a051e42b1bc3d06db1fa3c050e00051e53751e0005375385370003996da5380003996d953700051e51e0006f151e51e0003996d851e0004154343f70f650e50e0004154343f73b00753e88073a51ed1bf, 0x18c70450e0003b025f02112e3a500001e3b00e03930513ad3e841550e4340750e13f700e2000773810f63a55372462194060f581176705026012e12e0004153e82481753810f61792193b51613c84060502604203e73215370003b03ad3e8415, 0x4194112143b82bf2be3e84203c41711be0f43d90f10004300e043329729801207550e53753832232140a50e0003e94163a400d6e71ed3d953800025c2624195370002980120752970e04334df3fb3d009b3e840a32132043540b262157387381, 0x4344146f70544353e842b09b54b0000093a90e254b0003b00120754303ad0a042115104e4195370002980120754333ad0a26f73ce50e3ce0003e80510e04356f742150e3d34033d93d90000f14351fb25c4193b81923cc3d90003e938325c0f1, 0x21917808138155f00025f01207550e4033910e009b32241104e25c4354163e93bc08110f38137d17855c0003b00753a50514340e03d954e04e0963fe3d33b80f11fb0f10003b00753a50512973ce0e053853754b54e00029829754b433012075, 0x40000d1ed37938f10b25d3838231782153bb3f008124608100043441455f32255f0003b00e00510120a241442155f55c50e3213f73d340a37d13a0f438156857d0003ab37f1745680003b00754340e00f10a155c3934006e700e00d1ed6ea383, 0x3220123ad5986df3cb41b0e11563e75a224837f3ed10a3e23e20001c21783e75a20001390f63fe59800025b0075800004002de07c2df00939343300e82f3ad6df1568063e938310e1088373b41080003b00e039300e09b2bd3ad0504140a1322, 0x55f0002bd3ad0503b00e057d25f3a539309b00e55f0814306df3cb2de3f91084063e225d3f038f1bf0810003b001209b5800e02953933ad1fa3bc0f013b3831723e23b45a21ed1921788323b23811560531093c93e20003b00e03bc13b3831c3, 0x10818d1c338f82d25d4065ac0003b00e001225f3934306df3cb3e01081c35800003b00e03fa01225f3930a132240000d1ee1ed3df37951c5030003cf42f2bd39b4283863b00813fb55f01612e3a543441450342150e42100042338642409b3b0, 0x1f5d00000e401f77801f0007050e401f6f970c77973e6fd6fe77b6ff70077470270101f00039c5ac5b85be0005b86f55b80007f55b85b800015a6f35b80003b03ad38639b3cf42f4210e04280502bd3fa50201241525f5033934146df3cb580, 0x5f34140a112e5374ed5f40005be01f5d043404e5ec5f30004153b00e001225f3933ad4306df3cb58015641b0e11083e71c35ec4065f382641a3f98413ed1372493835ec00018d25d38f5f300082d2de1bf18d4125ec0005be51e5d2000386777, 0x1f0966db3ad0e16080531514133e609b0a11cd41e3fe42b60c07525f41a61125e4226166270003ad81c3b00e001225f3937fe1bf4073e23f01752133ef61600004f18c39361100001207560c00007b07a1566080005d25be5d001f0966db387, 0xa112e5374ed4ed0005be62701f40f5d03ad0546080531513c83c57fa0a13fe42b60c25f0f683a6366111923b46360003c942213b6360005be5d25d001f3ad6db0965f460805315162709b0a13c841e42b16060c3c925f6116270005d25be5d0, 0x1480003933d264f40000d7271ee3b63c710964f0001c36423b63c710964f00013b59838337b3811786420000a105341464000063a41163f0003b009b3a505163a0003c55373c43872bd5f30003b33c53b23c418d5370005be5d001f5f304e414, 0x3ad3b00754155ec6405020e001225f39341a14832250340007700d1ee1ed51c3e03b93b51901c02158273f51761480003933ad4143fe26064f19014800d0774061480003fe41426019037b00d5988074004063c71bf1481091623e53c3175, 0x74007fa6405a242d8077066360003c65371623b33c53b839b7136dd6e037870c70518d6403e51364146df6a964000037870c7053cb10a7fa77707b42c42d1bd6a90001733c31fb1758286400003b00755ec4155023ad1480502bd503414148, 0x3e97fa3c13f900016216313a3b23c11bf3f942c3c100063f38337d6a96ba0005d25be0158033b201f1753ad37f0e16a90000e30e25d038863f0005d25be62701f3ad0e140f5d06364ed3b85f33873c63c51626dd38337d6e01fb63f075148212, 0x63600015a78562700015a7843f90005be01f3ad0e15d06276363f90546080531514133e67fa0a11cd3fe42b07541a25e2be6164223e60005d25be6366275d001f4ed3b83873c66dd7761616e060c0753b23c46ba1fa25f1638283bc6a918f007, 0x6dd0154154113ad3b08280e03872983834093224303e93d32be3c441d41a0f43201be10b42e81c6d00004153e82116cd0005be01f3ad5d06a90126bb0000e10a03fa42b6a90007906273b078b63600078a7327353f962763673462700015a787, 0x3d51fe6d10003e93bd13b6d40003c638a0556d30001390f64096d20000e36d138a0f66d10003e441139b7133bc37c2112464153d41fa6e06dd0156d04336d12983933d50e30a338a3e98293a63880f36d00004093a80a16d100039b7133e46e0, 0x3e46d538a6d30e36d43921fb6d16d500013910d6f73fe4167f90a36d500039b7138030156d03e44114153d483a6d12953d52126d46d38291390f63883fe81282d70f1ec6d200039b71380301583a3e44116d16d238a6d30e26d43a62462123a0, 0x6f93ad4110090753d483a6d51390f641f3fe6df3cb1560f60000153c63b41ed1923df3b26d41783810531563c51096d50006d03e441139b7138030156d22dc2113d53e86d500937d16313b38a4160a107b6f76d200039b7138030154112dc3d5, 0x8282952980f84093224166d72be41e4083ca42e3c41901be81c3b70100f600015a0100100006e80100100003ad3b00e03af09d0767726d63c680d6d70003ad0e13cb3b08280762984163fe0521c04123e10776d60001921786d46d500039b6fd, 0x40f0763af3cb4084080003fe6f72976d44161fb09f4074080004113e43ca39b6fd6f97136e41ee1c313977c41f2620110553910110008280131eb3ca0004113e46cd6d20f60f600039b6fd6f93ad4110f60e040f0763928243cb5983c63816d5, 0x3e11bd2dd0006d44162124080003e441139b6fd6f93ca0114080110004081c113937b7770a14080003ad3e441139b71341f40800937d07516313b6d81566df6f76d44162124080008136d26d80006e438137b8281c13fe6f72016d46d20000e0, 0x9f0a30006f72be10d3c441a10a10d0003e40f639b7134116cd0118031712dd0090e23a06d86d46d305513941f0e20001fb1fe3a66d800039b7134113e46cd0f60118030150e30a137d41f13b4086f72be07b3c441d41a0f410b0782dd38f42e, 0x3ca6d00110004113e46cd39b7130f60118030151710a33933d52dc2126d46d382913916338841f1610552be3b73c53c33ed41a19001d21301100039b7134113e46cd0f60118030150e238a13916341f37d10d6d44081fb0a36d13a82973a9407, 0x61625e41a1091cd3b93793ef1750140006112be1923b41615983c70a30005be5d03e601f3ad6086bb25f0546a94150a042b0118283fe40f4000143833e96111923b44100140006362123f22002484253be3f001401400015a0140140003e4011, 0x5be3e601f3ad5d06086bb0a03fe0530540e10140a33f22004253ee0f02470e237f1350140004073f01fd0e20005d26db6dc6de6e00a30a30000f01fa3bc0a30005be01f3ad3e60a05d060842b6bb25f8280546a94158103fe0530e10110140a3, 0x1b3c92dd10b10f41a01b00038237c1712dd0003f801b01b0005d20e30543933c86e41927313c91cd0005d23793d54006e41923963c90541373c842013b10d00037b3811760f60005be3ad38901f0e20005d23c86db0a31603e43c96110a3000, 0x17337f3e52be25e3c93fc10b10b0005d20e20e137938f25e2970550e30543933c86e418c7313c90550000e20e13790095d039605537e18b3c92dd10b10f41a0550005d25be0e23ba0f60e11ec17637938f3c025e29710d1cd0095d0396055803, 0x1b3b410b07f37938f25e2973d54006e418c3963c90541373c842013b01b0000e23ba0f60e11bd17337f3e52be25e41607f5d03a93a037e3a61fa07f0003e52be3c90e30543c807f13b83a3e81bc3f043207f00001b3b40e23ba0f60e10551bd, 0x3558408317ce8301cd7a857a84284569e1cd0001737c07be7e184f6cb35535b83169f66067c68c3461cd0006cb29f36f17300066f29f6720ed10d0006b97e510b00040e13b1c23f73d74140e20003c93b718c07f0005d20e23ba0f60e13fe414, 0x6e839a79740e00039a6e87963ca0003b93ca3b90003f87953ca0003f87943b900015a3a93a90003997933a90007817923a800063643943a31f3a600039671539600072842439600010d66f7c01cd8563890001737c07be7e184f7c57a481e6cb, 0x2aa22d6725835842ab66f0002cd7d02e652d6720003aa2ad66f5832b332958466f0003aa3ac4e131e2cc2ad58362a1e866f0006363b07323f93a83a93b93ca40e41043279c79e09679f50261600015a42543200039979a4250003f8798410000, 0x3b93ca40e41043279c79e62778c03206078d6d07a06d10007a12146d00003ac3aa2cc6b91173890eb3e366f39739d1ca69e2245271d57d21e85904e52ad69f0005271d51d50002e67d02cd39739d1ca52769e0003ac3aa4e115966f4e778320d, 0x56900039a3996e856956900020e1ca2b32ab50f4e21421e862a6dc0007d02696da6da0006cf7d01852646da4c331e4d11dd6da0002b53954c031e6da00031e20a4d11016d900039976d6d800053b53c2646d30006367183963b07323f93a83a9, 0x4c318718a2436ec00031e39d2b52396ea62f4ee4ef3296eb0002392b54c14c02646ea0006e779b4e26e90003f839a1696e70006dc20e1ca4e33e323956912739f24350f57013e29e79b1976de56900015a6de6de0003996e87ff6de00015a569, 0x2200eb2cd6f248362f6216644e65732b53ac2da1822fc5d41971e84c36f479b6f200062f6f36f40003f86f36f30001a017f5726f30002560eb2cd6f13ac2da1825251976f20004c13973eb4e36f10007d06da2695696ec6ee00039d20e6e96eb, 0x2ab25279b4e35263976fa0006e82522520005272db39730b39f3a26f90002e669e4cf52739f2c76f66f80001973a28496f60006f220e6dc5693272e63296f52b52393a150d4d24d20001ca20a4f16f50002cd0eb2566f220e43e6f2000256, 0x4d237a39d48362f2823eb6eb4c36e71a679b6f36f20006f24d26f83eb4cf2a03e32cf6fa4832ea4c12da4d20006f952855a39529e6e779b4e86fa0002bb18a5286f90006f86f92a03e32cf6fa62a2b32bb18a4e36fb6f800039739d1ca5286fb, 0x5713d838e1b56fd00013e2a01422db4e431e6fc00030b2fc5fb4c20006ee4d237a4c21f91f90006ee4d237a39d20e1f92821f90006ee4d237a6f86ec1e72e01f91f90001ca20e2c76f80002e67d02cd1ca20a1e720e52d2c74c22e04c20006ee, 0x6ff00039a22c2350004ef23522c5aa5a62f122c0004d239d3eb6e92c74e22526fd6fe52a5292cf6ff0003aa3ac4ee6fe0001973eb2b62cd4c26fc6fd0003971975702692b32562ab6fc6fd31e5c162a2cf6fc0003971975702562b32c78495f8, 0x4834f16e71f37017070006ee4d237a39d1f96ff7016e71a63b16fe7025607020003e32cf4c10ff70200053b2d22da2c514d31e4d17001012cd2564e67010005275262cf7000004d239d3eb6e92c71976ff1e83291f35296fc3aa3ac2fc127235, 0x3b00e001679f7a04344146f73931926e27a118c70f0003896b96d870270a70b00015a76f70a0006d91176f27020007904241f94236f20006ee6f21f97026ff2201f325227c6ea7074c31d77091f90002c52da2d24e57090004d26eb39d187, 0x2d02d000013e29e52e7150006367183963b07323f93a83a93b93ca40e41043279c79e3af09b0e03ad4df4ec5023e841512e54e70f79f7a03d04346d01bc7a241437d7047a31377113c071271400037f56824715e3ef0537120002012463c0711, 0x3a47043ef3811ff71e00029829740a40b09d38f1bf71a37d70415e38118e19171b71d0001741773ed71b00040b3da1bd71a00067329c29c00063671700909c7727190001031053b063650204e7170001873896b925227c62a7152d0716000399, 0x7123ef3c06e372017157c5447d22ab7e24667be0407e172159f63d08c7220003a64382e77210007d42e72e700022121f7be72000067321f21f0002143d06dd6e56e16e30006e36e16e10003b005129740a4340e03ad5381bf71d71e26071f000, 0x9c0763cb43a40041609d6f74381bb37c3928241396d743a0007323f92d26216363b03a83a93b93ca40e41043279c79e3ad3a609b43809d32071451e0e071904e29c0163a570f3e812e4340f10664143fe29738f1bf71f37d70405313771137f, 0x72c2e800031e15927a72c0002b02aa4ea72b00026b26d7be72a0007d426d26d00021238313a10e4147290007903b009b0754384393204143fe3d74390007903b078f43a38709b0755024384393d70543203cb3fe7280007903b03ad0093af777, 0x3ad3a63b063609b43809d32071451e62778c0e06b90eb3e352c2d07152aa2577223b878e7286e30754392c30126df3cb25f1561083933c61bf7293b238f40616172a3b33c52e85240005cf1e762516f5241874836cf72b2e85522b52395d34c1, 0x2c46684d328d72e0007d42c42c40002cc3ad3a63b063609b43809d3207147323f951e62778c0e03b878e7286e30754392c30126df3cb25f1561083933c61bf7293b238f40616172a3b33c52e872200018729e32738900c6d17323f92a72cc70b, 0x5285d37165d75241e82d079b2641d74662aa25772271904e29c0163a570f3e812e6255094340f14143fe29738f1bd1bf71f37d70405313771137f7123ef3c06e372017157c71a04072e13c1137a868e56a08f5240003ac3c80fc10f7be3e17e1, 0x2b01e727c4ea6d352439772e72f0006e96fe4e41f31e872272e00013e29e18752c72200038915931e20a00c6d17323f92a72d26212cc63670b3b03a83a93b93ca40e41043279c79e3ad3a609b43809d32071451e0e06b92390eb3e332729e187, 0x3a83a93b93ca40e41043279c79e3ad3a609b43809d3207140e071904e29c0163a570f3e812e5094340f14143fe29738f1bf71f37d70405303a13771137f7123ef3c04ff72029458b58213d5820007323f92a72d26216b91173892390eb2aa257, 0x70b0002396b91177323f92a772e5243891590eb2d262172f1d72cc70b3ad3a63b063609b43809d32071451e62778c00c3e34ea78320d22d5465866cf52e5823b878e7286e34d60755022c301203b5cd29026b6615820007323f92a75866363b0, 0x52400044f4426e772f0002cc7323f93896b92390eb6212d272f1d752439739d1ca2ea6d36de5825240002bb1f35825820003f629e2521474e85820007323f92a72d26b911738923972e20a31e5245822ad70b4e81f35240005861e85d462a2cc, 0x31e73c0002391177357384c06e773a00062f4834ee3296e74ef4c32397380004ee73473500038e3aa2c562f4f11f31e86e75297340003971f17300003993943a32081f15261f10007183966166b91177323f93ac3aa38900c69f6216d152472f, 0x2b86cf7d22d273f7407862a331e52e6292cc73f0002b86cf7d22d273f7862a352e2c72cc39d6297400002d27d22c52b87d06cf6305902cc78352e73f0002c52aa2b02d22574e773e0004c34c048373d0000eb3e33ac2cc1f31e86e77301d573a, 0x6216d172f7470000eb3e33ac2cc7301d573a31e7460006d97323f92d22da2c511710310515973e7407424e71f31e86e77447307450002c52d22a32ad7437440004e166f62831e7430002c52d27094e72ad74200020d7833e30eb52d73f740000, 0x44f79b0601704627a00b46d068702a74b00039a3f81701700004454521701700001f31476212524e574a00020e3eb6b91170eb3ac3aa3897484e525279b6d34c07457480006b91170eb3891f36e76d34c07457480007323f93ac3aa38900c6b9, 0x4e774c0007323f93895242a33eb6b91173ac3aa2cc74774848374a74b1e86e722d52c06f74b00015a06f06f00039a06f06f0003ac3aa7323f96b952411774774874a20e3eb7183966162396363b03a83a93b93ca40e41043279c79e38900c4e5, 0x3b009b43809d3207140e06162393a83a93b93ca40e41043279c79e51e0163a570f7a04340f10660516d04143fe04e2973e838f1bf71f37d70403a1377117123c04f94ff6e32941a157312b5927f034834a6626036a03090660002aa2b0257621, 0x3967323f95243eb20e7462d073c74b3ad3a66363b009b43809d3207146161172390eb3e33ac3aa00c31e7454cf2ea6d37d07d253e62174c4e50660755022c30124dc03b5cd4d626b29066103b0003aa3ac7323f96214e529e7183963ad3a6636, 0x7183963ad3a63af09d4387323f951e6366db1331bb37c0660006b91170eb7323f97183963ac3aa5243eb20e73c03b79b2647094e553c62103b0007323f952420e3eb6b91172390eb3ac2cc38973d31e74503b2ea5826de03b0006b9389718, 0x6e07193b859200071963671839662778c4ff7323f951e78d78e7286dd6e02953ad3a60753fa2113925d009d3823cb4386d26f713952400078d3b84ff0002bb3f629e25772b4f90003e30eb23973539739d3095272644d60002390eb4c32ea309, 0x3b00e03ad0e13cb09c09f6ef41142b07707904f32241c05000f42073c0007183963ad3a63af09d3b05d03cb63600909c7323f951e2cc7720762c343a4004165556256dd0526f752459241229507770d40537b3910f53b33c516f6de0003d0, 0x6e80230230007780e474b00e81b73c3ad4034317520e40007f629609d3db4121c025e4147520006e843143100029774f3fe3921c175000029729540374f00073c3ad0e13cb3b007707940041604f41941826274b39174b0001921903e174b, 0x24883424441b0fc10f7be51a3b77e10a924513c4a47a80db6872440002cc0652c40fb5192445d97552440007d975315c7d57e466c3377546b13486b235c33967c7550007d975315c33733837235b67b6b23487540007a87537530007a57d7753, 0x31e62a2d025723972b1874f92b07477183963ad3a603b3af09d4383b05d03cb63600909c3a83a93b93ca40e41043279c79e00c6de7a074b6d000e81b4123fc29c04f00d0670507506255093e90e47523fe2171c037c3923db59802372a381249, 0x6b91172393ac38900c3b74cd7f06623406877a85196f54e84d62ad15913c5095190007a82cc29e1876fb6fe20a31e13c5284b91c45190006731c41c40006b93897323f979b2cc6e71177092640eb3aa3ac4e56213b140d1e753c3eb2a74d6, 0x3ad3a609d43874b3fc7500e439200e09c7523fe1c03db72a81b37c2442cc1e82d006751910f3e00655d929e1876fb6fe20a31e5285d33eb71654554a52f3401c46870670006b91172393e33ac3896f54e84d62ab2ad1596235092c40fb4cb5d9, 0x29e18754a7226fb2527566fe31e1d562a3eb54a0001f314720a1ca25220e4e275600018729e1f31e852c54a00003b06663643a7183963b07323f93a83a93b93ca40e41043279c79e7a06d038900c29c6b91177472a72d26215d08243cb0093af, 0x3a93b93ca40e41043279c79e7a06d004f3fc81b00e3ac3aa2cc38931e1591d55d33eb44462a2ab2ad0385094ea20d22d6235d941b10f3b75190f20c44f84fe5204d53434d500003b0662447183963ad7323f93ac0fb2c45d94d30c35d90002cc, 0x43279c79e7a06d04120e402337c59838104f3e92482446b91172390eb3e338900c6212d22a76d174729c06754a2434d53093973eb72e0670007323f92396b93e30eb11703b06624454a2437183963ad3af3a609d00963643a74b4120503b03a8, 0x1a173d4d574653e7d07d22d006f57312a1af5915e47e234824066964b31706700031e20a5272a02cf55a4d500003b7183963b05d08243cb06663643a3ad3a63af09d43800974b3fc75000e09c7523fe1c03db3927323f93a83a93b93ca40e410, 0x3963b003b5d03ad3a63af09d4383cb39237c59838182406624463600909c6b91172390eb3e37323f93a83a93b93ca40e41043279c79e3ac3aa38900c43a7a074b6d000e4123fc04f7503e90e47522490233fe06769f7483eb20e2a348374c74a, 0x3963cb3b06361bb31f1c12173de00d52440017400003b0667183963ad3a63af09d4383b05d03cb63600909c7323f951e37c3928245983810676dd59229540007677121400e3fc3dc6e51ec1743db12a0670000f06dd3b36e10103be12a000718, 0x3900007183963cb6363b009b3af00931f1744143fe2400790765244162400003b03ad0095d03af09c07974b09d2973fc2400003cb3ad40007600d0791af00e7523fc3d109d8184222600790003b004f0e03af05241141709c7714001af000718, 0x1ee7773cb0093b004f3904152173fe4143af3863ad07682829529740280f07702441c0240006e80240240007770093b004f3904152173af00d37b41673c1c30018282954370007773cb3867130093b025b4373923ff6db3903de3b4772001322, 0x6b93892d01e829e4fe4e824c2ab2ad6235190002b64f95cd4fe0002ea6d352858243700031e20a0eb3e33ac3aa2cc38969f7483eb2a374c6f96255cd24c3900003904150093b004f7773cb3af21741443702442b74b1bb3dc822024000437, 0x66f5d55912cf5d900062f6216282ab5846292e65910003ac3aa73d3973eb4e172e2a75190006b91172393ac1e839073d6fe3973900006b93892d01172390eb3e32cc20a31e7453906212a74375d351952025754652e6cf3900002e862524c520, 0xc6b93e30eb23911703b0095d03af09c3cb09d4380662440671bb2406dd5920243b82140130762c32954160526f74121c107737b4051383b33c539051920a31e1597451d53975d33eb69f5d92a754a62a2ad4ea72b20d5466de6cf013000621, 0x2440004e348743e4d157030b4d713e0675712a71d50002a02cc62906700038f37939c3863cf42f5b82bd25d3b03fd0e06df4143218231367f63ab3bb3d337d38317803b00020a1ca4ee4ef3290240007323f951e7183963b03ad3a66362cc389, 0x4d12391176e16f300069f6ee4d239d6ec53c7072c52da4c34ee6e76e10006ee4d239d48362f64b4c36e71a679b6f369f00066462162f3eb19756e64b00018718a4e461800057061839d54a0003d82da3ac3e30eb1275c4390000397197127570, 0x7f603b51e37901f3ad3af0e074615139337d3ab1510000e07f64301363d36e41511783833f50f417640c4008147311510003bb3810a11511510003fe0a23cb25f10874600003108344b7450005764e912773d0000eb3e35c761e25772e000197, 0x7e47be7bf7c035f34e7c67d56673597e775b0007bd7c166835175a0007593726b23407f066e7590006b17e233f66d7590007a82347580007bd7e57487570006657eb7e07c632e7e66bc36067a7e23287317480007ab6b967b68034c73100038f, 0x12c2ba75f0007d40a40a40006b975710b7d97537587c375b74875d6c637475b0006b97e57bd7487d97537ab67575d7586987aa33c7be7c07c67e87e774800069a75c6c775d0007556ae3377a868375c0006b97e57bd7487d97536a575975a7e1, 0x6757617bd7e17aa7c16be35a6bc6786650b50b93af7620007ab7bd6b97e034c7c06656ab7be7e17c16683516650006c53347617610007a57616987d97d77610007a56886c56983577d77db7da76100046a4473f67600001e720a1ca4ef4511e5, 0x3ad7ab6b96757656c60b60cc6a57650000b33b00b47ab6b96757617627be7bf6bd7c07e26be6677e07640cb0ce3af7650007e17be67b32876332e6a16ab34e76400067a67f34f7630007be7c06b97bf7c635735e6bd6bd0006b90b33b00b47ab, 0x18972e37a20d1e539f73d4e425778613e38e29e4366055282f17453ad3b03af15176644b4410320b40894110073e46103fa4153e203b00075b2f16b97577587a47c510b7c30a40ad75f7607650320b408948249d3e46101ef7660000b33b00b4, 0x10b7c518972e37a20d1e539f73d4e425778613e38e29e4366055287452f13ad3b03af76644b4410320b40894110076103fa4150121511510002950113e40f01fa3bc1510003a603b1d53e30eb2392441273906d954a2c76186f37a47c310b7c5, 0x6e779b58371c0002da3ac43f14752952b3b161800043f1471220ff44b00015a12212200015a71c43f0007ed67d43600044b43f62f39f0003ad2bd18d25d3d26df4143211be7f67061d50001d53e30eb2392441273906d954a2c76186f37a47c3, 0x1471ca3ac2da44b7323f920e74537a59176652943e7672567450001d71e77670002e67d02cd3ac2da52a7660001e761862f4832da3ac2b511743f1471ca20e62171c74558332943e2562b35de2432a029e52c7450002ad2ab6305842e6745000, 0x46a76f0005d33b14c376d0002b520a1ca76976b62f7323f920e6214e176c0003f61423a176a76b00014712243f5c676a00074511743f14720a1ca7687d02644ef3aa2c55297690001177674c17680005d314f4ce76700015a14f14f00011743f, 0x2392b51e720a1ca4836cf6ea5d34ce1e56724ef3aa2c552b7750001e720a1ca76f1874836cf4f11f31e83296e722d4541e577314d7755d376f0007737742c54ef3e30eb52d7750007735295463aa0eb4ef7740003ac2da5297730001e720a76d, 0x4c07790001e720a1ca76f29e2b83f67767783841f31e83296e722d10345412c1e52ba7793aa3ac4ef76f0005295c566477900020a1ca29e3f64f17780003f62bb2437760001e720a1ca76f2b514277546a5d33b16eb6ea55a62f1e84ee76f000, 0x77a4ef2cd7d054677b00020a3ac3aa2cc2391172434ee29e1e852c77a0003ac3aa53b1ca20a14d4c07d01174ef77900000c7e520a6f23b01ca4367794ee3296e722d4ef49275f2390be7324423f94831b14c375f0001e720a2c562f4675d33b1, 0x77e0002e67d02cd3aa2c552a77d00037a1e752e6635c877c0001e720a1ca20e7566f86e977b3aa62f5294c02d05d352b77b00020a1ca20e6e96f87561e74ee4e11e83290306214ef5294c00eb77b5d340d6cf77b0007795d33973ac3aa20a1e7, 0x6550001e720a00c7e54362b53f614223976c6f276f77575f3ad3b077b38439b3cf1033a177c0243aa2c562f6ea5d319752b2d065530010220d77f10200002462f77d20a1ca4530be0ca03d4ce4e326452c1f344c02c75877e0b677f0007a8699, 0x6846af33722c0007b71690da22800066166d3551690003993943a337719a16722c1f22281682095c35292f11695aa16700077f5747807820004514540307800004cc4ea77f0001893293005a677c00062f20a1ca20e6214e176c00078320d672, 0x6827847aa66c77e37400400035835b6a07840007e15177846ae00437034266c0040006ad6c55177847850047ea68034233e69a7870006837aa36b7e13626987846a86817f133969a68434278500068367734334a32d66266e35622c6ae784000]
private def sub_c_1_4 : List Nat := [0x66966d36234c7f10b87873703586b16a05170040007be7e100466135e35b66c6af7ec78a68251734a3426a268835f0040007aa7897586ad51778a0007e132633678878900066a66e86a7880000da0b87870046987aa75877e0b60040007e1004, 0x2b52b62cd2200ff1a652948362f78b79153e20a7920001221a64c37910003971975a778b0002da3ac2e04677872e00005d337a2d03b155878700000c7e576f20a6f23b03ad4367ed7a700b7af7b17b37b575f77b3862280040b80007be7e1004, 0x25304a61d61000032969e3272b54f143f1470ff7940002fc7927920003ac2da3d87925c42e62b51221a679419778b5f838e62f6f55291f37920001a61222da3d87927933ac2b57911874832ea5296f51f379400020a4d15f87930003d82da3ac, 0x1ca00c7e53841033d82e062f6105c51893005a61f31e85c32e000000c7e51e73841032e062f3903d83cf39b2da3ac2b576f20a6f23b03ad1ca43637a20d2d07920ff7946542201f34921897786f50be0ca03d60513e44c4e330b09102c61077e, 0xb7af7b17b37b52280042e020e7566e96104836217954c337a2d06546dc06752c61000020a1ca20e6e91e748362f62176d4c367265458452e2562a05de7950002bb3f629e3973eb4e46540001e720a46752976d1e81876f56100002da3ac1e7, 0x4243ad3b04542280046100001e720a1ca00c7e50b82b53ac2da61038620e7566e96dc79552952b1e876d6f51870b800020a1ca20e6e975637a2d06dc5294836214c306765452c6dc0000b82da3ac2b500c7e576f20a6f23b03ad1ca4367ed7a7, 0x48343f1474367ed7a700b7af7b17b37b56107972cc05f52c3ad3b03f677645438622800461000039905f05f0001ca11774520a76962f4ef2e62cd43f1e75de37a7967323f920e59179700043f1471226645c379600020a2b86f852c423386142, 0x43600c7ed7e57a700b7af7b17b37b50b811714f74576962f4ef3272cd7d02e66554516103b167246937a00476b7323f920e6214e10040004540b33ad3b00ca7b700438639824300400000c7e50b814f76962f7451e71ca11720a4ef655451327, 0x20a1ca5d378b2f14696cf79813e29e52c79d0007ed4e42a44ea57812c79800079875879a5172a46ad2a40007a823468251779a0007aa2a56826ae5177980000b87aa68239851722c6ae61000068269834239800075877e0b60b80001e720a1ca, 0x7566dc7956e952952b1e876d6f51876dc00000c7e51ca20a1027346f23b03ad76f7be7e10046604367ed7a700b7af7b17b37b575f77b38438639b3cf4284261032284ee0241f31e83296e722d0eb1276100ca04879d4c04c348377b0001021e7, 0x7af7b17b37b56f276f3b077b3ac2da6dc38679522877b00077b00c7e520a6f23b03ad76f7be7e10046601021e74367ed3842e01036103900ca7927786f513e32718776d52e20d1e54537950003d82da3ac1f31e85c37927920001e720a1ca20e, 0xb82a62a56826986c66ae3412a60001021e720a1ca43600c7ed7e57a700b7af7b17b37b57be7e100466077b11714f74576962f4ef3276554544510b33ad3b076c38639b3cf4284262286100484e44ea2a400400010220a43600c7ed7e57a700b, 0x1221672353860043b00a73ad4514543292e67d02cd39b4284263cf4837c04367ed2a42a60ca0da44649d4403b102c7580b603369c6895720862662b12ac2af41565f6c905d55a2cc79761b2b830b60a35e66237536366a37266c6af32e235000, 0x65576c38410366477c78214742342443f1221673b03ad4514543297d03cf39b4367ed7a700b7af7b17b37b52357b72ae0ca57244003302c75823500010200c7e511714f74576962f1ca20a4ef3271e765576c38410366477c78214742342443f, 0x2af0003ac2da3906dc7323f92b100000c7e51ca20a7344360243ac2da6dc38439b1037926f54e23272ac43e2af0001021e720a1ca00c7e511714f74576962f4ef3276552354e14e478023500010200c7e511714f74576962f1ca20a4ef3271e7, 0x4280ca07148221f3e855f49d1ef3fb7950007b72a67820004e74ea03077b0001270eb3e31e512c5c774e00074e4f04f000020a1ca2393906f54ee38e74500000c7e51ca20a10223573476f2af2b175f4ee4e11f31e86e70304e413e29e18752c, 0x10273476f1e74367ed7a700b7af7b17b37b53e30eb2b174512775f1f31e83296e722d7224f074e77b7820ca0da04879549d48224a21f1ef3e83bc55f3fb0752036202ac03761411443b1983d426668b34c68008b5a75b11890040003860a739b, 0x1022356f276f7343ad3b02af20e38439b3cf4284261030040247927786f513e32718776d52e20d1e54530ca03d7b74e92e02a600400000c7e520a2356f23b02af20e39b3841030dd0ee11212d13274914315074d0043860a74284263cf3ad1ca, 0x3ac1146212a752b52523539724a13e5861140002da3ac1f31e86e752924a00037a2d02ad62a2350002da3ac6282cf2d05de6292561140004246d842370a44b08b1f910200031e4d118208b00043600c7ed7e57a700b7af7b17b37b51ca20a1e7, 0x31e32966462f69e2cd5a61222fc4ee5f82da2e000032966462f69e2e67d02cd5272db1972fc5a62af0002da3ac2b52a37862ad11439d31e37a2662a667252b4876212b371c4e47222a60001471f34e22a600043f1e84e22660002ad7862a32da, 0x52855d7b729e18375f4e875f00004a0486996c62a575f0007923d818239d5a75a62fc18200032769e6f54f14d17450002e06146f50003292e62cd32761420a31e4d15c130b2fc5aa61400077d7663297d04ee11743f1471224c11676140002af, 0x2a00697b752855d29e1835724e804a6c62b76ad6c52a975f00000408b00c7e57923d844b2da3ac2b54367ed7a700b7af7b17b37b52a342339b3cf4243ad3b07454531821971895b15c57d62fc37a2d011c0ff48322076d4c35d54472a00690ca, 0x76f0002da3ac00400c7e52a63841033d875f1e512c5c575f0002da3ac2b500443600c7ed7e57a700b7af7b17b37b544b3d879208b75f6f21f93ad3b074539b3cf42842645318203d1971894875b15c55252fc2d04830ff76d4c32204475d50ca, 0x4264241033ad3b044b3d879208b7454531820be0ce03d1971895b17d62fc09111c0ff4832cf2d076d4470ca7b75b465c0756cd76f48777862c0864a60330b86ae22c2b76ad6c534269a75c6c711c0004876297780007824a602c08669677e0cc, 0x2b779c79e06303774b79f7a041941781b7a100d3dc18e4250002b74252b70003997992b70002da3ac00411c3e30eb3905d573237a3f95de25711c0002da3ac2b500443600c7ed7e57a700b7af7b17b37b575f2b025727c42338438639b3cf428, 0x13548269c50943b3b237f05d1941654153ff5e67be24d1650007d40a60a60003a61031053b03ad6360093af42544c4655b40850b60bb0b86820db0b169d62c0000850842345b40001031057773cb3af0096363b07323f93a83a93b93ca40e410, 0x3f96217737663a61031053b03ad6365b40851650be0630374920b60336894180651650003901031053ad3a60853b06365b409b43809d7323f93eb3ac2da3e30eb62152a7662a731e2b54650a608a0b60330b85c45110ca0da0981281ad2fd140, 0x5a65fb4920871650007e539d3907323f93eb31e6217732663ac2da3e30eb52a6cf24a2a76361031053b03a83a93b93ca40e4102b779c79e1172b562c09b16544c0c506308e03779f7a05107a10da0983d066160a26b52f5e6194165000390732, 0x58d48246f1661953dd3d21f05bc20359371700909c7721660005c861f25719400000c7e50eb3ac2da3e30045d537a5de27c2b03901031053b07323f939d63611c2b54367ed6212a776624f24a52a72b53b6cf7d229e5d33eb44716554a2fd091, 0xc7e53907323f93e32da3ac0040eb5d531e37a11c1656302b32b51172ab50f3eb5de72b1874c36e776d2b044729e32713e7d252a3a61031053b03ad71339d6364367ed2fd08e1a75c444c6db4c80ca09849219408a3017586ae02c05c0a4303, 0x3e30eb1173905d573210363639d31e37a3f91055de3ad3b06272b027c78c3a61656302ab2b37d250f72b3eb32729e18776d4474c36e716657219524d03d0ca78d7b751f16500049246308a5b424d0005a65fb0980877b749203d78d51f195000, 0x18776d52e44a0002b500443600c7ed7e57a700b7af7b17b37b51664ea19532729e1874534470be3b146824d0004ea3274530ca7b751f1950002da3ac2b34e92cd2e65d544a37a16600011c2da3ac2b500443600c7ed7e57a700b7af7b17b37b5, 0x25227c1f31472202da3ac2b51591e544a5de4f14e82a039739d6f959300016511c2b500400c7e524d15914f1e52b044a5114f13296e724a5904832ab2b34c350f3eb58d0002da3ac39d69e5d45902cf2565de5110002b01e514f15913e29e, 0x1e52b044a5935114f132924a5904832567d203d76d46951100016511c2b50044361664ea32745359003d5bc00016511c2b500443600c7ed7e57a700b7af7b17b37b578d58d22014727c5825931664ea19532718746a5905d33b176d7d24d558d, 0x1595254534e94ea5d303d18744778d1951950001652da3ac00400c7e54363d81821895b10914531e52b05c558d00011c2b500400c7e551144b3d879208b5746f218974518251100011c2b500400c7e54367321033f910562778c58d5bc15914f, 0x58d7321033f96212a710562778c19562c14714f4534e903d78d24d19500024a5bc4e962c62c0002da3ac2b51e52b044a52b4f15d339d52562c0002da2b52562ab7d250f53c3eb5bc0002da3ac2b500443600c7ed7e57a700b7af7b17b37b531e, 0xc7e50041023b02da3ac2b543611c16519563644b3d879208b7451f918239b18924d1e52b05c511c0004534e903d24d0002da3ac2b500400c7e55111953272cd2e669e3297665d562131e3844f110344b19500051116511c00400c7e5436, 0x4b144d61f58d2fd30157308a7586ae02c05c0a43033c545549d5db0e662c0005c35aa08a5b458d0007d244603d0690ca6317b75110002da3ac52b6214831141822a02cf52e5d45821950002da3ac5d56302561820002da3ac3d81825c5189165, 0x7ea6820bc02b0002b531e2bb4e42b67e54f111743f1472da3ac4b144d08a08775861f58d02c05c0a430163345549d5e030311124b5db1c60e61f03ba4550002da3ac5c35732fd63100031e4e47e54f111743f1473a663678d78e7284c80ca098, 0x77e0cc0b104e09b0ce69605d4150b10003ad3b00ca77e0cc0093af0cf0dc6976980b10b10003b00ca0910be3ad08a0870b86ae61f2ec5aa1a746202b02c05c04e09b0ce41b3e805d1fa5fe02b0003b03ad0093af09c04f09d74b41641205e02b, 0x2b779c79e62162778c3a63ad52e2b62bb6545de4e451162c71979f6314550be0ca7b74f64c85e002b4a60b105c0bc02b0003b00913ad08502c0bc00909c0cf04f5774161fb05e5ff0bc00009104e09b0ce41b3e805d1fa5fe0bc0003b00ca3ad, 0x7e50041022da3ac2b54367ed7a700b7af7b17b37b511c22d7832aa22420d65552b4831657323f962171519531e4f111714f2a602b2a05de63025602b0002da3ac52b4832b54477e571531e4f111743f1476363b07323f93a83a93b93ca40e410, 0x4ea11400037a2d05d40bc00002b62f77d38e00c7e50041023b02da3ac2b54367ed0b137a20d1e52d05254545d43972201477345d508b2a03e37324533f90690ca1143eb16662d24d0b100062f2da3ac2b552b6185d352539d31e7340b100000c, 0xb7af7b17b37b52b53ac2da1023b002b38e62f77d24a0b12b02aa27c4540bc11439d31e4f143f11744b77345373224f0690ca3f92a07b725716663724d02b00027c2aa2b062f38e2da3ac2b55255d439743f2cf7345d508b0eb7323f9257166, 0x39d00c7e527c2aa2b002b0b14511024ee3296e74ef72252945448377b4c325738410366478b1270b10002b02aa02b45131e39d00c7e51174ef4cc7d045476877b7962577323f910200031e39d62f7345297682640b100000443600c7ed7e57a7, 0x6ea24f3f62395d34534445600be6cf44c4680ca0b810225739b3cf03d02c4e30b100024d4e939b7d210200000c7e527c2b002b0b123910262f5292643b14ce0b100031e39d2aa2b04ef2cd7d02e632952a4ee7967323f92576214e710200031e, 0x3cf4284261032e019711c4e44e178016500031e7820ca0da44002c7580b669c08605d41511c0003aa2aa2b02394ef7d03296fe76b7687323f92576214e711400037a31e39d00c7e527c2aa2b002b4360b143f1e82cf6f24ee3ad3b062f77d734, 0x8495a72c55770006e777951100000c7e502b39d31e1142b02aa3aa45105f3b03ad4831651176fe3296e74c31b13841036641271975a74550002b02aa02b45131e39d00443600c7ed7e57a700b7af7b17b37b54cc4ef4547d077b25738438639b, 0x38f16417a30018d3dd0756cd2033e062664e19811400067316416400005f3ad2cc06108a0b63fd25925d56738f18d56700075839b4284263cf3867820ca0482a529a6ae2ae2582286200a748221f2033e83fb55f5db0004e44e178058d0002f1, 0x2cc37a27c0044367ed7a700b7af7b17b37b50eb1176fe1e83296e75117225d345477b2570dd38438639b3cf4284260ee10383311212719712d78b57713274914315074d4f058d7825db0ca0480da0610a608a0b65674823fd6cf25925d46f65e, 0x7d02e669e5d552705f5d31146144ce7322393f945425777b17a0002aa2b02af7323f92576214e71140002aa2b002b39d31e0b13aa4551144ef17a7d05d34ce0b10004c14fc7d017a0000b145500c7e502b39d31e1142b02aa3aa45105f3b03ad, 0x2d05d33eb6fe4476f66363a61980610b603362e63846f7b70985c261f2ec19800022c3496826ad33446f0007581980980997b76c622c75d6103983346ad66b3421980007585c261f11919d2ec4d31980002b02aa02b4510b100400c7e53272cd, 0x7935110002b002b2aa17a4fc2390eb3e30b100400c7e51983841031011271974d12db2d41980002b02aa02b4510b117a4fc0eb0043e35d505f3b03ad2cc00c7e511723927c4367ed7a700b7af7b17b37b52574e72a772b29e1876fb5d75281e8, 0x3cf4284264241033ad3b07d61971020be03d5704687820ca1980000b12aa2b002b00417a4fc19851174c38410310119717a0001984830b12b002b2aa17a4fc0eb0043e35d52cc00c7e511723945152752826429e4c345477b257384103664127, 0x1271170eb3e31012db1974d12644c019800038410342342469e61417a00000c7e527c2aa2b002b0044367ed7a700b7af7b17b37b50b117a3aa62f77d0bc5d45252cf5d35d54445602b60eb1982572564e90b10004537e52646cf39742338439b, 0x19778b7825770ca5fb3002586cf5602cc5db06108a0b63fd65e2592580007e517a4234243b039b4284263cf38652c2cc0712582a45627be0a748221f1643e852f55f1ef3fb2580004234243b039b4283862582283fb0a755f4823e821f258000, 0x5c22a02a400002b0b173e4234243b039b3841030dd0ee11212d13274914315074d3ad4284263cf2b02aa2c54512b800c7e527c0044367ed7a700b7af7b17b37b517a4723e30eb23911712719839d31e37a4ee4f01e86e77224c045477b58d5d3, 0x53e11400002b00400c7e52b02aa0b12c573e4233844241033ad3b02586645622e669e32911477c31e37a45565b4ee12776b1650b10002c52b84720eb1275b11895115a739d5620005111016f52a44725110001ca69e1012a44725110008495c1, 0x2b84831144721172582d27424e71f31e86e72a32ad53e7433971140003843f91036645627332580004832c52cd7d02e669e3291142af5277325d33f91654cf4e75832ad1140006214ce40d0eb16500032969e2c52b831e37a4ee6721475d33b1, 0xc7e511425817a2d27424e743f1177444fc69e17a0002c538417a10347219811739d31e4ee17a00000c7e500402b0b11142c54512b81f31e83296e747272223911745477b0b37307443841035621982f131e37a4c02ba1973005fb2580002c5, 0x7d65aa4475c130000a5770330307584e83a22ac61e2a52ae6ae17a0004e64e52ac5770004ee4ef1175670005a75a62fc5620004d11894ef2ba45500065520d7832c52b82d27404e62582567d248338c2580004e64ce7d22580002c50b102b004, 0x1810007586ae33425100025118138f1810004c04c126449200049244f0be3a200022d2244ee2ac0002c52b80b102b00400c7e543617a22d78322420d65525842338439b3cf4241033ad4555622f166444456731e0e81985c24ce13e2a01426cf, 0x14f1596f23b02ac4ee69e3a239d3972b80b10044924833954c376d46a1817323f970979b1810002b800c7e514f1592c54ee3974924836fb13e69e2ac6f23ad4367ed1f912c39b3cf4284265778336645b130b1816820330304e85782ae6ad251, 0x5291810000b102b00c7e52c517a15914f1e56f21811f31e83296e77304ef3e30eb23974e7323f973f2c752d3eb76d4c048317a00017a1e500c7e514f1592c50b102b0044ee39739d1813e30eb74e52773273f3f918100000c43602b2c57e517a, 0x1970ca04812d78b10138013266437a6cf7495292ba1432cc30015061d74d2ae4f07987be0a749d4821ef21f5493e816455f54f3fb2030dd0002f130b8496051894c00001e53e30eb74e5de7322cc3f93095d31b165477452e6cf2ac0003aa62f, 0x45238439b0ca10357755d4c079103018361d0ee00000c7e56f23b03ad17a0b102b0044367ed7a700b7af7b17b37b51f31e83296e722d7227301814ef3e30eb2393092ac5d345158d45477b3eb0dd38438639b3cf4284260ee1037821124c0127, 0xb139739d69e22449248362f3954c376d4fc1e50ee2b652e2cc1017323f979b6214e50ee0001e512c6645c510100000c7e539d00439702b17a0dd4d649248339569e22462f4fc44a4c32644366f23b03a276d0b17ed5274692a02cf0690be6fa, 0x4ef2240ee00017a0b102b00400c7e54366f23ad3b00dd4d60ee6fe4ee73562f77d3f66ea5d346752b37a20d1e50bc45327a2200be6cf44c46a0ca0b81011977d65110dd0007326363a63f90910853eb7d257010100000c7e500402b17a0dd4d6, 0x7b17b37b512d6721128003b13ad3b053e3f645458d77b2a338438639b3cf42842610311c2e011200037a20d1124fc12d0003975d31014ef67237a0bc11212c0007d02cd2e652732969e6fe7682af1b17323f91120003aa62f0bc52b1010004fc, 0x3eb2352522a762811200017a02b00c7e50dd14743f11262f1817682640dd00000c7e50dd14f11714717a0b102b0040ee2cd2e61120bc5de11200000c7e50dd14f02b0b11170ee65545100417a14712c2cd7d053c2ea69e3274367ed7a700b7af, 0x30061f2a52ae6ae11c0000dd15931e17a0b100443600c7ed7e57a700b7af7b17b37b538e3aa62f77d5253975d310152b46722020d5d55462a03e36cf4531d93ad3b010211238439b3cf42842610303d1977d65115703f64540ca7821020002d0, 0x46cf11c3e31985d57322cc3f95822525284e55d33eb2a752e62a2d011c0007d06cf00c7e51f31472201020dd15931e17a0b102b0044364fc78322420d71546752b05f2cc3ad52e3f658244738439b3cf1035774c04550330305aa7584e8619, 0x7323f91652524e513200031e2af6644d156214300015931e4d55272a02e63e32cf5284fc6fa29e22420d3841034c01a64555aa1320005d33b14d512c00000c7e522017a0b100411c54653c5d311c00000c7e51f31472201020dd31e17a0b102b, 0x2cd2e65c11650005f75bf2fd2cc5f82b62cd6fb5a715000015931e2af6644d11325f74fc2fc2245a71320000eb6641277931320001020dd17a0b102b00400c7e522011c13274a3841036647d64d15f811c0004831f314722015912c132397143, 0x3b07323f962148315931e0b14367ed7a700b7af7b17b37b52ac5c12a03e32cf2e04fc4e60ef66f78320d2b37d24472a34690ca03d0697b763730900015a0ef0ef0003996e80ef0ef0001060ef5d70ef0005d75d42b82e00000eb2564e62ac000, 0x63648315931e0b14361503092fd0915c043f1e82d04e52ad2ab4e75157832240eb2397154b14475aa08730900000c7e500402b17a0dd10211c1327323f962115931e1652ac3095c12243e34fc30900000c7e500402b17a0dd10211c132103105, 0x5d84b90e61105991f03bf6e01ef0e60001031053b03ad3a631e1190852ec3b34621ae0630374256a555d3c50c50b60da0396b74260007d07d24e63a20000dd0b100c7e512c46938000000c7e500402b17a0dd10211c1321031053b07323f9621, 0x2fd3097323f962148315931e7ed7a700b7af7b17b37b53e32391171285d52cc66f3eb4cf2a36fa2641ad4e71e82d07834e54470e60987b74da0e60007323f97136dd48331e2cc52829e6f91031053ad3a661f4267580610a60b655e49d1ae1c9, 0x2280da21f5b70e60002247304e71e82ad4e51ae00000c7e500402b17a0dd10211c1321031053b07323f96216364831594360913802643a21170e62247304e71e82ad4e50e600017a0b100c7e500402b0dd10211c1321031053b04366360914b1, 0x6361031053b07323f93a83a93b93ca40e4102b779c79e3ad6213a64831590b14367ed7a700b7af7b17b37b54b13807d02647d257308a7585b42e11ae5843eb2a36fa5284624e71e829e06308e7834e579f4470374250873b851609b0c55997b7, 0xdd10211c1321031053b07323f96213a648315931e4363e32391175d52cc0e60be1ae5274cf39766f0e60003b03ad7d02647d21ae4455840ca3eb6fa4621e808544f0b81ae0000dd31e17a0043e35d52cc00c7e51172390e630902b10211c132, 0x2244fc0e600048302b10200c7e500417a0dd11c1327323f96210e63a238012c6361031053b03a83a93b93ca40e4102b779c79e15931e4367ed7a700b7af7b17b37b53eb4cf2a306951539579f03d4475160ca7b710500030900c7e500402b17a, 0x46f22c75d6103982516ad66b34212c0006ae6c60b612c0001592b62cd0eb4fc72c78320d6cf52b52e2cc10500011c1020dd17a02b00400c7e51327323f96210e62cd2ac0e600000c7e500402b17a0dd10211c1327323f915931e0e61055d969e, 0x1021051d753b5d34673975467d23eb7d05840313b03ad2a72693a66366cf15931e4367ed7a700b7af7b17b37b522d20d52b7152cc58652e2ad3f644712c0984d761f1ae11919d2ec4d34db0b62280002cc7580610330b662e1ae0007b70b812c, 0x7ed7a700b7af7b17b37b53eb7d22695846363a62a70313ad3b02284fc3e32395d54472cc12c1ae0ca0984d711919d0614d32ec12872e5762350610001ad1283b31280000610330a63d23ba49d4821f00610000b117a0e600411c00c7e502b0dd, 0x3975d34675466cf7d006142338439b3cf4241033ad1980e84d17d64c02a44fc5c129e3f622d20d2a05aa44757730003003361f6f64e87582a52ae6ae00400000402b0b117a0dd1020e610511c00c7e51d753b5d35467d06cf46739715931e436, 0x3650b734221e6b049637203000035e7e17be7c066e66a37534d68a7d53287a867b67d7e20610000b33ad7ab6b96750b675d3746987aa33c7be7c07c67e87e70300006730a502b00000c4367e500402b0b117a0dd31e15910211c0e61051d753b, 0x7a46b910b75b7c57577580324e138e3aa2c544e62937a5de6302aa0440300300000047b86b97ab6750307b97c27a66747ba7bc7bb0300007ab6b96757bd0b37653b002b0b44820306c67617627be7bf6bd7c07e26be35f6677c60617e47d567a, 0xad7a47c518910b42f39b74e2ba60520d66473d45146718838e4b24e42a92a87480a50004e13aa2c562937a05c5de6303fd25908600010b39c5b83b039b4283860320b94e17313aa08662941505d06100039f03003000039c5b83b03ad3cf39b, 0x1513cf39c5b83ad3e30eb3906d924473a75b7a47c56b975775823903008612754a0610ad1890a52aa2b01e74513aa0b15d50860002c53aa37a05c5de61e3fd2590b10001513e33906d912754a24473a0eb23903006175b6b975775839c5b83ad, 0x5710617a47c310b7c52502a815972c4fc48318078354d2aa06100030b2fc4c25aa1f30610003a615139c5b83ad3e30eb2392441273906d954a73a7a46b975b7c57571897580300ad0610862c50a574e2ba45120d0300002aa2b04510a50003a6, 0x13e29e5c20300001f31e85c00860000614e34d157030b7d643e08b4877a46b97ab10b7c575715972c7d948362f6647535844fc5bf0327832aa20d2cc45052e6190912b62a865752d0690610004e34d157030b7d643e08b4872b82c55c258413e, 0x20a5d46292d20a50004d713e0675712a70860005843aa2c56292cf5d462825206100043e4874e31514d139c39b5705b830b3b00612fc0865aa13e29e5c203b0003a603b15139c39b3cf42f5b83b01d50304e348743e4d157030b0612fc0865aa, 0x1595d30bc2ad0b752b2aa0e60002cd0eb4e90b70000862a02cc1420676212d22a75255d55bf2200a570b1e843f79b0b73890dd06303779f7a06d00670004524650870dd0002cc2a05d30bc0b152b0b700014213e25772b2b32a76300b100031e, 0x38912835e1cd12c1510007ed83667084312c0007a87ed57a11968f84d36012800067b68035211c0007ed6cb3231190006cc7e433784f1030006367183963b07323f93a83a93b93ca40e41043279c79e06303779f7a06d01020006212d279b53b, 0x67d7a843657a1886a333136f29f7c07be7e184f84519800067d6a37ed32318800034b34a68518000067d68230c2f369817a00011c68415100067a67f15117a7be7ac7e211c11c00075367f67a1517d97a87aa51767867e76317a0001197ed11c, 0x57a38911967d17a2fd5f712800010315157a3898361191807ea67c19835e12867b1ae1190007323f979b2d26217183963b03ad6365bf0e638910246508a08975857a10315117a8361191807ea67c19835e12867b1ae0e60007d567a3451ae000, 0x15a0e90e90006e80e90e90004444670e90e90007323f92d262163600c4361021500dd0dd0007323f979b2d26212b65d70e63aa3ac17a1592ad1050b72aa0e60007323f92d26217183963ad6363891024656d11287a875867d08a2fd5f717a000, 0x10152b1956cf52e3f60dd5c00e96d100c4362fd0dd00046545008c0e90007323f96212d279b53b5d31017a700b7183963b03ad63643f0dd6d14650e945010209209108c5f72f26877537ae7d97b02f41056b47b70c36c00dd0007b47b6105000, 0x2a72d24e348743e6367183963b03a83a93b93ca40e41043279c79e06708657070b79b0e60dd0e92cf17a5d50670003897323f92d26216365d47735c01810e92fd6d112867d7a80e90007323f96212d279b53b6361595d32ad4e92aa20d22d40d, 0x2574e910500043f1e818738e3ac0dd1595d32d04cc7152aa0dd0005287323f92a72d22201471f325256f62a2cf5d50dd5d327c2d052e0e90003ac7183963b063638908e2fd44f6d167d7a81190dd0007323f92a70671f32525860670007323f9, 0xf10513072f828a67c29f15083631130d1951d50007c07be7e167d6927f03267aa67c68669369d18019534436767f6a633519500066c6603353536941950007d46a466732c18000066a6a87f01500004654680871280001871595d30bc7152aa, 0x67c3362220006cb8567c010d29f35684d66286084f09b21e0da2d877e7e421e0008567c06cb10d29f35666286084f7e16ce6cc6b768b84d35732865f86129209861221e0000e00c522f4811f00007d42221d70003892fd6cb3b009b0163a5561, 0x29f35666286084f7e13b00a76ce6cc04e00709b0e03ad3ff0750563b821401538737d3930542bf1fb28a3cb3ae3e93913fe31413a32138140a0f43c42bd18e3ef3792471d73f31f084d21e0dc22268b32886109829161205600084d0da85a698, 0x85a2d867c7e432833d69068f35721e0006cb8567c010d29f35684d23d66286084f7e16ce6cc68b3288610982425ba21e0003ad0543d72bf3cb3913fe3f74161911ed3e98163df1780772153813791611621363c93e52bd2150008567c06cb10d, 0x3752924b70210001f31e86e722e72248621e0006cb8567c010d29f3563b00a704e00709b0e00560212950753930224dc2153b83c61fa4d93143c138321e0c52220560007c026b27e49c2220008567c06cb10d29f35666286084f6ce6cc84d21e, 0x4863272424828610be32867d67b7e221e0007c06cb10d29f35666284f7e13b00a77c57a44df04e0963b800709b0e002121401538737d3930542bf2a21fb28a3cb3ae3e93913fe13a32138140a0f43c42bd18e3ef3791d71e121e48157b03865f, 0x1fa3932153c64d97293143c138323d8025a23b21613c53b321e49c27d5824a206e0441e12c980746070616f42d22804102100056c6152032280006cb7c029f23d10d3560a77c57a46cc0630c20c584d21e2035cc27d5824a221e0007c06627e1, 0x1cd36f15601e3c630772984d5e267d7f00560007183963b07323f951e6db6dd5926cb3af6361d53fa5020120212890440004df3b004e0963b800709b39b0e03ad6cc7c56cb8566ce8607a47c00a784f10d29f3566620560210754dc3ff29526b, 0x3b03af09b0e051e0dd5bf10538908e2fd1281a51a76db6dd5920440560163a55612144340f10510892f804e3fe3074913e829771138f7041bf0440003896cb6367183963b062778c3af09b0e03ad3fa5027194392d10120214ff6df3cb25f173, 0x1490340001871595d32d04cc7152aa05600003b7323f948743e0612d24e303032057008606713e38e29e1875280e95d72cf1e804456f79b0e65d517a1595d32ad2d04e97152aa04400029e13e5d71e82cf18752838e7323f92d2621636718396, 0x163a570f79f7a04340516d04143fe04e54e2973e838f1bf71f37d70405313771137f7123ef23e3c06ce23c0620003893ac6367183963b062778c3af3ad3fa5027194390630120224df0214ff6df3cb44f1cd1fa1566d10620344fa3c615167b, 0x43279c79e3af09b0e051e3ad4e30303200163a570f79f7a04340516d04143fe04e54e2973e838f1bf19c37d70413711b7117125893c030f3116e369219b0670006cb6cc6367183963b07323f93a83a93b93ca40e41043279c79e3af09b0e03ad, 0xe03ad4e30303203ac0566cb3890340163a570f79f7a00620674340516d04cc4143fe04e11654e2973e857638f2ae1bf71f37d70405313711b71137f7123ef5883c00ed72029f59e20f05600003b6367183963b07323f93a83a93b93ca40e410, 0x516d04143fe04e54e2973e838f1bf71f37d70405313711b71137f7125893ef3c06e372019b7a27a328467d29c39e4de11006200043f1e818713e43e48729e52838e04403b7323f90616367183963b03a83a93b93ca40e41043279c79e3af09b, 0x36f15619939301e3c65c55c819f7295e25da2f60620006cb7183963af3b06363fa5020124df02128908600004448743e03b7323f90616367183963b03a83a93b93ca40e41043279c79e3af09b0e051e3ad4e30303200163a570f79f7a0067434, 0x200358a0330b246503968968e34110248b1810020006e802602600004403b7323f948743e0612d26367183963b062778c3af09b0e03ad4e313e29e1875285d72cf0565d51056cb3890623fa5027194392d10860120220214ff6df3cb71525f, 0x4de11000200068769836667e6923437ea0030007323f92a72d26216367183963b062778c3af09b0e03ad3203fa5027194390124dc0224df4ff6df3cb25f1fa15639301e3e73c619f1bf7293c137938f4063831351182483b33c519d0267a8758, 0x3963b03a83a93b93ca40e41043279c79e3af09b0e051e3ad4e303032006270b79b53b0020163a570f79f7a00674340516d04143fe04e54e2973e838f1bf19c71f37d70405313711b71137f71258958b3ef3c06e372019b00337336319829c56b, 0x7c06a77be35b7e17c10440006b97e50b92297e23487e60c522f35e4910260006b97bd27f2817c67c17c07e17be02200003b7323f943e4870612d22a70022201f325258613e62a2cf0565d500200004403b7323f948743e0612a72d2621636718]
private def sub_c_1_5 : List Nat := [0x3b03af09b0e03ad25f0120a20750f14143fe6f779f7a02976d038f04e1bf3e837d70413771137f7123c06e302201871a0180003f839a01801800031f2956b90227e50260447f02772f87c67e06033070220006b97bd7ab7317ea7e97e066534c, 0x32003b7183a87326363963a93f93b03af6273b951e0e009b78c3ca40e41043279c79e0026b910b71401839301e05112e1bf04e3794ff1371fa3830227e20b93487e627e35e0c54b027600200010b6b90447f02f822a7c67e03072305af022000, 0x22d7154e82ad01843809b7fa31f0093af6de3cb7a074b6d000e81b4123fc04f29c00d0387503e95076257523fe2171c037c3923db5983812480303e010f0fc3cd7be0f213c4f87585170300003ac0fb2c44cb4d30c303000009d002018000030, 0x4ce72c78605605600032777f72b6550560003ac3aa2cc00a3a26212d243703b0003891590136367183963b07323f93a83a93b93ca40e41043279c79e3ad3a63ac3aa2cc00c6b93975d33eb66f6212a76d17474444ce6cf7d02647d24fc2aa20d, 0x52e0620003f66b93aa0133ac0247323f92cc3896eb52803b48349272c2cd2e65270240000137323f93ac3aa6b903051979b6e76fe4e53976214920300006b93aa0133ac0247323f92cc38931e0306f903b0564835286fa2b62cf527030000159, 0x10f3df3e018e2c47d94d30670d623f66b6676395e436503000075315c68d7aa06700031e0fb13c7a862b68e0bf0300000137323f93ac3aa3896b90303f60243975d33eb66f6210621591e52b04ef6720240003ac3aa2cc4ce6cf7d04fc2aa20d, 0x62a20d4382ad09b7fa31f0093af6de3cb7a074b6d000e81b4123fc6e504f29c00d0387503e95076250e47523fe2171c037c3923db59825b72a38124924883412a03006c1500c45457f06625323401c468703000005038920d3ac2cc00c0303cd, 0x37c3923db59872a3814272481c812a0380003896b902414f43f1470136367183963b07323f93a83a93b93ca40e41043279c79e51e3ad3a63ac3aa2cc00c3975d33eb66f6212d22a76d10627674442b64f96546cf7d02647d231e4fc450465018, 0x37d7040531370673ef37f7120863c05796e30c424b5330dd00067317b0c40002067be2210860003a40547113e80670006e57323f951e7183963b03ad3a663638900c0e109d3cb43809b31f00904f74b3e941600e3fc00d7500e47523fe2171c0, 0x3031e20a7323f903b2cc43f1475d72b65272e64fc5263b16e779b4f929e0ef6f90566367183963b03a83a93b93ca40e41043279c79e51e3ad3a600c2c37a06d00383af09b0e001604e4383a54343e812e3203d97144143fe6f729738f1bf71f, 0x3af09b0e04383200e67193fa4390123cb25f1083931bf3b21353b33c516f1020003a66367183963b03af09b4383200e07323f951e6dd5926e30163a54346e20f10513fe29738f1bd1bf3b337d7041353c05680e60003ac0133896b902414f3aa, 0x4e73f10130002aa6550560000303896b902414f43f1470137183963b03ad7323f93a66363ac3aa2cc00c20a31e0ef6f903b5d75260562b679b3b148352762a2e62a34fc20d0dd5556251c810209d43809b6de21403803b0007183963b03a6636, 0x6b91173896d91f90620000133ac3aa2cc3896b903084880070273773903b06276c74c1d952e05600015a72503b00039a7240300007183960130240130006160660240000137323f93ac3aa3896b902414f03003b0ee7d00564c176c62112d, 0x1225696ec0ee0000ff1671050ea4ef1f110d0003993943a33771f21682094c152985110500020e1ca1970ee13e38e1b52b53d850f5a776a30b0ee00020e5712433a10ee00032961462f62164b0664e17940dd00062f4831a61224c34ee2b5066, 0x7760dd0000dd20a0dd00020e7561ca6f80dd0ee3e30eb2391176ee6e96e169f19752a11611877a0dd00020e6f82b32a71183d850d4e13e30eb3aa52a11800056e64577d12743e11800018718a1b657111600020e7561ca4e32b32ab0ee26610d, 0x4aa4640086cf4400080000080bd0080002f130b5c32c52d257361a2ab12800039907010500076a52e1b60ff0001a611743f0ff0ea1050ea0000dd2b82c52da10011648374a53e1180002da14d7010e81f325270911600039764b0ee0000dd29e, 0x2ca2755f718957416e1f652d0ff0000136b90dd3ac3aa3890ee18574a1181321f90ea43f0bd0bd00053b52648366631e37a53e1f90084f90bd00076b12243f1471170e867210d8480ff13e2cc10512800820e24343e2b30080008485fb197083, 0x10818d1c338f82d25d4060130000133ac3896b90620dd0bd1280e86da72c69e6140130000bd0130623ac3896b91f976814743f1227d02642690ff1280000ff2c51810ff0003993943a33771f14ef1f516d20c4c11d31a017f4e124e2a352653e, 0x5d512800055855a4830bd0000133896b91ca20a20e6f87561e77976dc6e92b53f614223977576c0564c152c5d32d052b0560007d020e7d243e0560000563ad3b001338639b3cf42f0e04280502bd4213fa50201241525f5033934146df3cb580, 0x3892d01e520d37a0133973eb1492a03e32e01121561f325271658611200016680b15600038937a0136b912d0bc5d52201490002d23973eb12d62912d0002d22c52ab5836281e812d0006b93892d037a0135d37873b152662f74a0bd2202da2a0, 0x79b4831495252a32d26281280001874836cf18a4ea2b52394ce1490006b93892d01e520d37a0130bd2641140bc2201475d56fa2a01140000133896b92b82da52873e1142a05591140000136b90bd5262a02201471f32525d57090bd0001286b9, 0x6b93b15d301314d31e15a72c5592e614d0001176d97323f90eb3e331e20a5d52b812d52715a6cf2641e853e70925215a00031e3e320a0eb5d52da2c52b86d97323f95276cf26453e55874a15a0000560133896b937a20d1e52d01281120bd114, 0x2b82b65d45d52cf17a00012805638914d16d2aa2572b014916e0000136cf4835603e32e638916652b72c2da16d0006724836cf56052b3e32c52da4ef4c13971660003896b93b15d378678318748318a14d2b52da4ea53b59314d0006cf483389, 0x14f2b071517b52e19b2a019c1a50007d27d00133896b973f52b5de6210eb00a7783eb19c0000133892b015916619962162f6726b952e38c2a00eb2562ac6302a619b00056052b2a02b852e1990000136b93f658265417a4c339d6e74f117b000, 0x2af4fc1d50005ac6b90dd0133892da3d80bc1d31d30000dd22014727c6da1d31862fc1d30000dd1471f32521867096f453c1860005f86051891d30003896b97836636667865d33b12ce11611600011670153c22011600016e1280563896b9159, 0x3005fb1f20000623891f12aa2572b061f1561f20000133896b952e0082b62b86da5462e41f10000133896b92a00b10086726da1f956052d08b62f6212ac1d50005ac6b90dd11606201338937a20d1e52d01d31d54ce7d02642695581d300062f, 0x3eb0180180005ac3896b90dd1161d31d506215914f1f91160006cf4830623896b94c54ce31e44b1f90620000623891d51f12aa2572b01561f22f130b3a14ea32738e1f55b11891d500013e32729e6fb5a71f50003891d51f14f96b927c1f2189, 0x78c70f7193fa50219b78d3c53ff4dc2bf2633b364082801c3df01c0003f801c01c0003af6363b062778c7193fa50243978d4dc82e53710a19b0001163a65ac3ad0133896b915914f2b067216671517b52e19b2a01422647d273f5de4c30eb397, 0x2cf52e2b858252b10117a7306214e631e4872a617b4e91231a21a475863402c23d44d51b0691230006b92647d01bf01338900c5c55c35731231b05641503153056325dd3437f06621230003b06363af09b3a83a93b93ca40e4102b779c79e627, 0x7d21232aa25727c4f94e952f3e310262357c2031020005ac7d26b92647d01163b063609b4380183ad3a609d0e007501225f39301e1bf38f7190243795022153c61613c54396df3b872940625d1623834dc3b343001c10a01338971519c2a03e3, 0x5ac3894f96b927c11663600c50f51a3eb4c36e71ab5722e32f25e619b0004fe5cf2572e82b32a76301230001163b063609b4380185024df0750123ad3a609d0e025f39301e1bf38f4396df2150247193b83c672940672a4dc5ac3896b97d0264, 0x6365024df0750123ad3a609b43809d0e025f39301e1bf38f4396df2150247193b83c672940672a3791623834dc1613b343001c3c501300c5600b162f62112374c6302b51822b32ab31e2c072b68724219b43f52c5e36e71ab5725c62f2123000, 0x43809d0e025f39301e1bf38f4396df2150247193b83c672940672a5ac4f92a02cf5c905852c6fb3e34dc3791613b33c562f74c71c2b53eb4c606918245e02c1c975819b0004404410ca1820006730580580005ac3894f96b927c2571023b0116, 0x4df0750123ad3a609b43809d0e025f39301e1bf38f4396df2150247193b83c672940672a5ac4f92a02cf5c90132aa3e34725d42c031e2574e925652c6fb19b6d34ce3eb2b571c0fe0fe0006873b03896b927c1166365024df0750123ad3a609b, 0x3ad3a609b43809d0e025f39301e1bf38f4396df2150247193b83c672940672a5c92aa2573e31566fb37916238343016101c0134724e95d42562ab31e2c06870fe6216d34ce3eb2b55862425e35121ab19f56f0fe0003896b927c3b0116636502, 0x72a4dc3791613b33c55ac38900c6b92a03e352e2b63f62bb58253317a1c939d31e7587d96544e402c7534c644d0690690001021163b063609b4380181230fe0fe0000fe2e60fe0006b938927c2a05ac4f92cf52c6e73b01166365024df075012, 0x6cf18a5603e34ce2b52da52b25772b0180005ac0133896b91020fe67219962f62106952d0eb2562ac6302a60690000131020fe1997156723b01166365024df0750123ad3a609b43809d0e025f39301e1bf38f4396df2150247193b83c6729406, 0x72a4dc5ac0133896b90187837865d33b106f06914d53e2201471f32520fe7095de2a052831e2c04c40180005cd5cf2a00fe0003895d37836b93b178606f27c53e18748318a72b53b2b573e0690001163b063609b4385ac013389018069187483, 0x6b91e82cf3eb39701338962f6215832ab2ad6301020005ac0133896b901837a20d1e52d01120bd1142644835595252e63e34720180003b01166365024df0750123ad3a609b43809d0e025f39301e1bf38f4396df2150247193b83c6729406, 0x65459131e19b0003eb3895d30560136b97d07d21122a03e311448752e2e05821230007d27d02aa2572b04e91140006b926405601338919c27c4f90b152c1120003895d30560136b92cf1025607d07d226419c2aa25727c4f957c16f24c52f102, 0x3b41383c53b33b81fb15e3c33e54381393827201023895d33c40136b92a02e63e319b2aa2572b027c4f94eb1564722e052c19f55562516f1ab0003d401338900c0fa2c07be6877e25dc1aa5c65c32f219f0001233eb3895d33970136b952e199, 0x774050136b91021231ab56062f62159171c31e2c76541b06725de5842561020000133896b927c0b152c1b00005ac3b011602471963662778c78e72851e6dd59205601800907609c4002954165243ad3af3a609d0524120774055d03cb6f770d, 0x1874836cf18a5603e316d2aa2572b04ea4ce2b51020005ac3eb3895d33971160243b07193b863662778c78e72851e6dd59205601800907609c4001fb5d03cb4166f729552470d15e3a63b41383c33ad3af09d0523e54381393827203b33c5412, 0x6a102c20644c0640640006b66a03412060006732e51f20004dd4be16f1f100039d6fb5272a01d30001172390eb3e33ac2b15d51b00001495601233e31ab0001232da76653c4e92561230004c180b4cc31e4ea3951230005ac0560133895d3102, 0x4f15205182c02411f119f0fa7be1f27e206457256a1a229a7581aa0006b95ac6e96e71160243b071963662778c78e72805601800907609c4005d03cb4166f73a651e6dd59229552470d3b41383b33c53ad3af09d0524123d44381a81aa68e6b7, 0x62f74c2da2b56216e779b1160243b07193b863662778c78e72851e6dd59201800907609c4001fb5d03cb4166f729552470d15e3a63b41383c33ad3af09d0523e54381393827203b33c54120774053c400c3e30eb11715a1b00b16301d36e92b3, 0x78c78e7285ac05601800907609c4005d03cb4166f73a651e6dd59229552470d3b41383b33c53ad3af09d05241207740516f02824c29a46045e7a86874c60ca1b00007d40280280005ac3890130561022aa2572b00696b927c4f914953e2641ab, 0x3af09d0523e54381393827204123c401338900c6b92aa2572b027c4f906914953e79b6e72641ab62f62174c2b52da1aa15672b13e3276fb5285904eb58331e2561b06252c019f0fa68743f7be2411f27e256a0640640001160243b0719636627, 0x19f57914900016f24c53319f0000136b92643893b119962162f67205652e38c2a00eb2562ac6302a61490001021160243b07193b863662778c78e7285ac51e6dd59205601800907609c4001fb5d03cb4166f729552470d15e3a63b41383c33ad, 0x16f02824c29a45d7a868e1ab02800053b08f0c753053f7aa7a82341a25176011ab0006b901319f2cf2a03f62b829538900c6255092c00fa6877be2917c07e266e6625e15dc35d1aa0002b62b85de19f0003896b979b6e73b12647151492b62bb, 0x1800907609c4002954165243ad3af3a609d0524120774055d03cb6f770d3b41383c53b33b81fb15e3c33e54381393827200641491023912626402973c40133896b929e2b62b83f62bb58219f6d317a2e63e362f39d31e4ef4e417b2a614f1aa, 0x7609c4001fb5d03cb4166f729552470d15e3a63b41383c33ad3af09d0523e54381393827203b33c54120774050133896b914902853e2201471f32527095de2a052852e31e6eb76d0180005ac3b011602471963662778c78e72851e6dd592056, 0x3e900e3fc3dc0281ec3b33db0640f23813be24806400009d13841241418e0640003a63b03ad0095d03af7713cb00d09d4383fc7500280005ac05606401814d16d0180000641021160243b07193b863662778c78e7285ac51e6dd592056018009, 0x6385f82ec1aa0007d42c117a00067329916d0004fc4ce62f14d0000136b95d45d52cf1490002da73e1020002560b70b70006360243b05ac3a83a93b93ca40e41043279c79e7a06d03a651e3ad0e66e30e109d3cb4383de09b31f00904f74b416, 0x6e75830181166360243b03a83a93b93ca40e41043279c79e7a06d016d62517a00c7537d902a1143a63ad0132d55c31aa1ab1b01f51a808c6354a60b61b000038e3a64d81ab3031f563508c0b64a61b00007a83a66362ec2eb6c01ab0000cc092, 0x2b572b38e05627c10214939d16e4f952c6e76215833eb31e1280181166360243b03a83a93b93ca40e41043279c79e7a06d03a600c75302a16d7d944d44150914003d1b01a21a13b31b00007a85ac0563896b927c10214912838e39d16e4f952c, 0x20900e1bc40077100909b01e2090003933d509c05e5425fa34020900031e6360243b05ac3a83a93b93ca40e41043279c79e7a06d03a63ad0e64c60e109d1823cb4383de09b31f00904f74b41600e3fc05e7505425403631f10005ac6b92ab389, 0x20c0e741618c04f00901700009c30f37d4710e70e70006360243b05ac3a83a93b93ca40e41043279c79e7a06d00280e018c37d30f0fd47120c0003b009b01604e25f0a23d918c0003b000e1bc18c01741677100909b01604e25f3d90170003b0, 0x1a21a85c321e00002c08505c41320c0003a663629525c1fb3e931f09c0e73ff0093e805d24117154105d0007904383ad3b009d04e3af0e700005738e4e95ac0b76360243b03a83a93b93ca40e41043279c79e7a06d024d03d08245e1f5209017, 0x4e92ab15672b38e39d2a02cf52c6e76215833eb1b06871f11c84be2d90136361a12d50243b03a83a93b93ca40e41043279c79e7a06d07a231e3a63ad0174f57a305d2095b408220c14045344721e22e4c90cc0170007a869322e00001375868e, 0x24201700038e5ac16e1280561166362443144003e917224254253a2c224e00001338900c15023559563417206c39324400025c1fb28a59523523f0007f034066e2350002e63e33895ac11414d2b516e00c1160561280180b74f96b927c102149, 0x3eb31e1280181166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad01300c1b06871f17a21a11c82d55c32d94be01744d4411820b40984f548a7a308c08f5f868e2e117a2ec1aa6336c014023f61124441c24e3c93140fd24b3e9644, 0x3a83a93b93ca40e41043279c79e7a06d00563a63ad01338900c75302a7d944d4411a203f03d2d55c31a81ab1f508c4a60b60b46b408f0005ac6b93e32e64e92ab05638915611414d2b572b38e0b727c10214939d16e4f92a02cf52c6e7621583, 0xc68721e02c44d44118203f0b40984f54c648a1941b07a21a108c7a35a72ec2e16c023f6112443144003e91722425426442c21720003993943a31b05752101b000061d5c625a1b00005ac6b92ab38e6e76215833eb16e1280181166360243b0, 0x16e4f927c2a02cf52c6e76215833e32e631e1021163a608f21e17229a08f0002a05ac1286256b92ab38972b38e39d16e4f927c2cf52c6e76215833eb3e31142e631e1020181166360243b03a83a93b93ca40e41043279c79e7a06d00563a63ad, 0x41043279c79e7a06d03a63ad01300c02729a75868e17224d18211e1a12d55c30820951241f54d82fe1240003b31f111e57211e0001241a83b31f100031e39d4f54c622e7a21c803f7a345e24b1720006730270270006b95ac2ab38972b38e39d, 0x243a66363ad01300c75868e14011e4c71a103f2d55c34634460822fe1f511e0006875ac0560b73896b927c1021493e32e64e915611414d2b508f2ab72b38e39d16e4f92a02cf52c6e76215833eb31e1280181166360243b03a83a93b93ca40e, 0x38e39d16e4f92a02cf52c6e76215833eb31e1280181163a66363b03ad00c68712462550911e02c17a44d4413dd03f0b40981a148a1941b008c5f82ec6a54d814011e0005ac6b92ab38e05638927c10214939d6e76215833eb11431e16e128116, 0x1166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad01300c08f11e75302a16d7d944d44150914003f03d3b34d81a12d55c31ab3031f508c4a60b60b46b411e0005ac0560b73896b927c1021493e32e64e915611414d2b508f2ab72b, 0x1c82d55c34be12402a02c6874f27587a314005d4c720903f08244603f00044d44c03f03d08c22e5f82ec6a54d81401240005ac6b93e32e64e92ab05638915611414d2b572b38e0b727c10214939d16e4f92a02cf52c6e76215833eb31e128018, 0x6e74e90b71021491280181160243a63ad01708f11e03f0e63dd09d0500774120170005ac6b92ab38e05638927c10214939d6215833eb2b511431e4f916e1280181166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad01300c7a21a1, 0x7523fe08f0003b03ad09d3201bd3af38f09b01604e43412e3fe29708200031e39d0243a66365ac51e3b03ad0e66e30e109d4f53cb4387a83de09b17a0093dd74b1ec3dc03f0005ac0563893e31562e611414d2b572b6b916e4f927c2a02cf52c, 0x3fc02806c3db11e03e75254872a3fe7f05351965ef09200600531200500074f4037f77f629625e3db4141c011e0006360243b05ac3a83a93b93ca40e41043279c79e7a06d03a63ad08243809b7fa31f1bb0093af3cb39282474b3fc74f1c000e, 0x12e3e857d7083fe37d7041373ab06737f71271f3c00530401713ef50154708628f3485815630fd00500008f3b06360245ac3a83a93b93ca40e41043279c79e7a06d003d3a63ad43809b7fa31f1bb0093af3cb37c39282404f74b6d441600e412, 0x27c10214939d4f916e1280181166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad01300c2a02e63e32cf4e911415652c14d2b572b38e0171233eb71c03229c46662550903d03f00509d3203af71470f0e009b01604e3a54340f106b, 0x62f6211a11c874c6302d55c42d94bb2b572b32700610f0fc41c7be01717a2137a87586875172415df53931131003e47122e03d00600067326c03e0007d40590170006300533b63c71400fb18e63309528d4535650400060005ac0560b73896b9, 0x3a609d3af09b5ac1280183a50243a83a93b93ca40e41043279c79e7a06d004e12e0e00e63207140160f143470837d3ab3e83fe70457d06770f1377123c017171a71f0533ef37f2970820050560b73896b927c1021494f916e01300c114156560, 0x12b1403c810f2d917a1aa56603f0005ac0563896b927c10214931e39d7344f916e1280181166360243b03a83a93b93ca40e41043279c79e7a06d001300c2b37d22ab72b50f5603eb6211a153e05d5c46e744c46357208c03f0001166363b03ad, 0x6d001338900c63057c29c0400006b91172395ac0133891280b105627c10214931e39d16e0181166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad00c2b37d22ab03f50f5606873eb6211a11c87387a875302a2d55c44be7d9441463, 0x71470f0e009b01604e3a54340f112e3e857d7083fe37d7041373ab06737f71271f3c00533ef72000603f6300406210590060002e67d03277665603aa4ce4e72392a74ea0590005ac1280181166360243b03a83a93b93ca40e41043279c79e7a0, 0x37c3e959838124812a72a0050560b73896b927c10214931e39d4f916e01363062156024f0596d311252f0401e843f1c41644f203f0000055ac0b71280181166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad01309d3200823af0e6, 0x1407587d524553a5422c200500010f0fd3e053553a01745e4600cd0400005ac51e1280181166363b000643809b0093af74b00e31f0243a83a93b93ca40e41043279c79e7a06d004f4160287fa00d3a63cb3ad3fc7523fe1c03db6e52173920e4, 0x3a651e3ad01338900c6b927c4f910214939d00500643809b7fa31f0093af3cb04f74b4163e900e3fc02800d0e47523fe2171c037c3923db59872a38124812a03f2b37d22ab56062f6211a11c874c2d952f1ac2b56e771c4be5723eb1a90403b7, 0x72002d57946203a04000008c08d4b14470b403f00046244d08c0060005ac16e1280560b70056720064e93e319c52d0050007150b72b37d24ea38c3f60060005ac0b716e1280181166360243b03a83a93b93ca40e41043279c79e7a06d06e5056, 0x9b1bb3920400005ac1280181166360243b03a83a93b93ca40e41043279c79e7a06d025c29505616e17b6b95822bb3f63a63ad3af0e009b01604e18c0a24383e857d1bc32037d3fe1373ab12670437f71f6620670532942917123ef4f75046b5, 0x1166360243b03a83a93b93ca40e41043279c79e7a06d07a27a308f3a63ad1ef24b0401c663a0093af74b09d00e3fc4383db26d1f27be0400005ac1280181166360243b03a83a93b93ca40e41043279c79e7a06d03a63ad29524b03e04009d438, 0x5ac01312816e05619c2a052e2b852b6213896b95821013e32642cf19b0bd48731e3f67150181166360243b03a83a93b93ca40e41043279c79e7a06d000c1a11c85c55735c35551ad00602a0576874f503f46b09804045d0060005ac128018, 0x3a51a11c831e43843412e5c353317b3206f73d97144143fe1bc24b03e29770437d38f06713712671f7126623c02942911ef4f76b557902d03a79b46202d0006722b82da38c2ac02a0001165ac12801806416e0566b919c0062a02cf00a19b006, 0x12801300619902d6212b663052e2a00060005ac12816e3892aa7156b922d6552240181166360243b03a83a93b93ca40e41043279c79e7a06d00563a63ad01300c19952d40d38c62f0382a02cf02a5843f62bb5823af0e619b5d40e009b01604e, 0x3b93ca40e41043279c79e7a06d03a63ad01338900c6b90052aa22d7150062562b37d22ab1990381c83af5330e009b01604e3a50a263a4383d93201bc71470f4143fe37d24b7041375790671ef7123c00050006b938900522d2aa6552245ac16e, 0x5ac16e1280133891a50052a32573f171500619962f62102a01652e38c2a00eb2567780050000566b92b63f62bb58214939d31e4e401600016e1280566b92647d219c2a03e32cf19b4870bd0060001165ac12801806416e6360243b03a83a9, 0x7ab7bd7c01cc2c67f07be7e67e134c7c135a75a6ac1de2d65540060006b93890050306d880073703b70a0060050000620561281d50060000133896b95ac05612816e0057837865d33b106906f53e2201471f32527095de2a052831e6eb76d005, 0x25270975622053c01626431e0180160006ea4c30180001f31472525827095285252cc0160005be18718a2ea3973eb58601300010b0067e00137e67e20060002dc0130130006b97bd7ab7e57c67e07311da2d37e915f7ea01300000575775b10b, 0x907640041629527f1fb5246f703570d4fb15e0340005be2a71471f32524e231e58613e62a2cf38e7565822200e95c10300005be1471f33972523eb4e231e58613e62a58227c2d05d352e02d0005be58338e77d5860612b302a0005be1f3147, 0x5be0053b01471f33972523eb4e209b7fa1bb0093cb37c39204f5986d411a25b27e3815872490350005be5d20051f314725270975631e2202cf5d53ac6367183963b062778c0243ad3a67190630343b878e72f0e109d7283cb4386dd43931f592, 0x40340129703a0007183963ad3a609d3207140380005be0056367183960243b03a83a93b93ca40e41043279c79e7a06d00643ad3a61471f33972523eb4e20354380e709d3204153af70f4340f10e063a4143fe1bc27f37d70411b067588035000, 0x62f3973eb58302d0005be1f31472527097562200163973eb4e231e02a2a702d6f60160005be1f32527560163973eb1474e231e02a2a758613e62a38e02d7186363963b002403003406403503843809b7fa1bb0093af3cb8240e403a02d00074b, 0x1472527097565822206da1862fc1a60352ea53c4d51d306603b0000dd3973eb64b6146fc0350006e76d803470a1a603400078174171070316817f1a05720340001f314725270975658222048362f74a2b53ac02d4c331e5285d52a0030000621, 0x5be0052522201f375614770901301662162f03003403b6360641a75720243b03a83a93b93ca40e41043279c79e7a06d03a63ad74a09b7fa31f1bb0093af3cb37c39282474b04f09d5986d412000e4123fc81b38111e02324927e58e0230001f3, 0x8708e63b03f0005be0052201f325275614770901301603003403b6363b03a83a93b93ca40e41043279c79e3a60243ad62f74a6210647a01a76d05720234380e709d3200384153af70f4340f10e063a4143fe1bc27f37d70412106758f023000, 0x6dd5923b83a63ad62162f4386cd09d3203af3fa0e04390123cb25f1fa0541088283c63e71bf3c13793831352483c53b301c03f57208e30744c51a0842424c803f0005be00509d02d2b54e813e52831e62f11d1a27585b42e12ed29a46444c48b, 0x71c3a63ad03f09b7fa31f0093af3cb07609d40041629527f1fb0525246f741270d07739115e3b44054f413802f3b33c346444c1ff08e06357261d11f1a208748c7582ef03f0005d25be00502d2b54e813e52831e3b002471963662778c78e728, 0x41270d07739115e3b44054f413802f3c346444c1ff08e0635a661d11f1a308748c4a833e03f0005d25be0055822201f325275614770901301602d62f74a2b54e813e52831e0300343b003b02402371963662778c78e7286dd5923b86212641d3, 0x62056a2050400005d25be00503f5822201f325275614770901301602d62f74a2b54e813e52831e0300343b003b02402371963662778c78e7286dd5923b86212641d371c3a63ad09b7fa31f0093af3cb07609d40041629527f1fb0525246f7392, 0x25f8283206364393cb1081bf38f6df0247193b86cd0540e03c67294063791353c525d62778c78e7283b33e76dd5921fa3c138324858202d62f74a2b54e813e52831e6212641d371c11d1a21a458c75828002c29a6a244c50530736006311163c, 0x2b56214e813e52831e03f4386cd09d3203af3fa0e04390123cb25f1fa0541088283c61bf3c137938313501c04057208e30744c51a05b2424c801c0005d25be0052201f32527561477090130160300343ad03b3a603f43809d0233b03af3fa012, 0x3c137938f4063831352483c53b325d02e2801a858c57211d02e00002e46404c04a6b702e00002e02c69002e0005d25be0052201f32527561477090130160300343b003b02402371963662778c78e7286dd5923b83a658202d2641d33ad62f74a, 0x29a4dd56a11103f0005d25be00501c2201f32527561477090130160300343b003b02402371963662778c78e7286dd5923b862f62158202d2641d371c3a63ad74a09d3203af3fa0e009b5024390126df3cb25f27e1fa0541088283c63e71bf729, 0x3b0246271d36363a678c71c0237193b878e7286dd59201c02e43809b7fa31f0093af3cb07640041629527f1fb0525246f73e570d15e3b41391383823c53b33c372003f1a804046402f02c69101300004a04d6b80400005be62162f5721a2758, 0x36d1df1554bc02d0007a87a967c7f04361190230007c07be01c7a87a97aa67c67e32d01c0007c07be67d6927f032667c01c0000051cc35e2d31da5500160000055be5d22201471f325258275670901301662f62174a02d0300342643ad3b0, 0x1447e11cc01c02367d7f067c32602d15002e36c6ac03b3711e415803f02d0001627c01cc7be7e11444bf03f0007e151718067803003b33f69838d33969a67134567f03b0006856b033a03b00066d37233a66c66869b36503000066869433902e, 0x57c07f01507ea03f33937204a66d66969a36204c0005be7c07be7e184f66c04a15b03f7835d37863b167653e04c03f00029e3f62bb4ea04c00066d66936804a0000057a80407ed11904000067304004000032432b67c68134d0400007c07be, 0x5b0003717be7c066e66a7a805736d36665f69835037336319805905700069433569236669869b34033e67c0590007587a869267e36377e69834105700069769135105600004c7c003f37285604a66d6690043622870d369a0ae3394ad03f000, 0x7580575177a837167a67f68435867805d05700005d66a6a87f005d00036d36e3536aa7e234866967c35b32666166e2d805d0007587a83717be7c066a66e05733567a67f2d868435836e05b32a7e269a35b2063636b769335105700066e66a369, 0x3456b00610000050407c07be04c6823267ea68c0560d90046cb72d85a16905d00066d3472d86b03350560000407c07be32d5176a837266d66978504c0000057c07be7e104c03f6a832d6823267aa68c69705685736c6606a47ec05733503f000, 0x2d0005be0dd02d0e86da08b62f1320ee11803f0005be1f911744b43f1221670ff0ea02d0005d26e47c01cc2c601602d03f36b1de2d65540160000050407c07be7e103f66805d7f01507ea37237132633966d66967f36269a69806103f000342, 0x4003f22480553be0060130160060005d25be0055d025f8286e401f40f3ad0dd01602d6cc6cb2a117329f03f8566ce1e22700ed49c0c584d8621e933610332869068f3570160007d40aa03f0005be0dd02d31e0e808b6d91596da03f27a69e614, 0x1738566e317171a26f7e26a767b01132869436e0d34852cd7d069e61445e1c80140000a77c00e00ce36b2364850110005be5d201f3ad3e60a05d06083fe0530546366bb6a942b25f4158280143c85986e40a301101b3b307f61113b0e24086d4, 0x7ea77e35733601b6780140007d434132c65f01b00032832f6840160005d20055be01f01302d6cb29f3565d00063ad3e60a06083fe05409b12e54b40f5023a529740a0e138f1bf37d1347043ce1370677123c037f3e80533ef7202a103f1f084d, 0x550005be00501f01302d6cb6cc3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7202a117329f03f8566ce3561f066284d01467d0116a732f01615168b10385a373758690]
private def sub_c_1_6 : List Nat := [0x68f0690690007c07be7e184f6618566cc06636006966034567a3373386900690006cb67b6a13235176820690007c07be84d68251732d6a206600066c66035a0620000050133760df49732729e18747c1d81b253e59e1974c20610003b03af0d4, 0x6f0007a815c06c0001737c07be7e166006906b0690007be7e12a184f6cb85636f72d6cc35a06634d3606a832d6a067834b57a7a869068433806b0007e12a106657a32669106600067d7a87d543657a6cc1886a336f29f7c07be7e184f06235b, 0x1347043ce1370677123c06e337f3e80533ef7200dd02d6cc6cb0147c020f7be1698567e123c05536f0610690627db08206f10375369a2d82410da4970140007be7e184f85672d75806c7a86897db69006f33818806b68468a3440820007d97da, 0x6a20a30006ad6c834208d0000057e20866623567e308708c00066c6af3450870000053473733767ea6c733333d2d80860000a77c035e1f00610005d25be00501300601f3ad3e60a05d06083fe05409b12e54b40f5023a529740a0e138f1bf37d, 0x57e208c68b7ac0162a100b7af7b17b37b50aa36f0ae7b731428a66229131a61208c00043600c35634d66a0ae0000057e27ac0166af0a334b33a7ea0aa00066866c6cb7c07e205b00c6a36af34b3456707ea08d3366823493426ae688359357, 0x8c0e20e60000040bd6a70e26af7b70940ae28a66229137331a6120e20000050cd00432f34a3490a366c0c20ae3426a24816882310e20007ed6820cd00029f66a66e0b10bd00043600c7ed68236b34d36369837536634369a69567c33e0b1000, 0x450d86c26c32380e74850e60005be01f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3ce0537041340673ef6c26c323836c71209103d64d0946ad6ae34922b2f95b30e70000057e27ed00b7af7b17b37b5, 0x67d0116a732f01615168f1033576900e70005d20055be7e25d005400609b3e801f3ad0e13e60a06083fe12e54b5023a529740a40f38f1bf37d13737f1347043ce0677123c00533ef7200110610a766a6e378f01462778c78e0387a70040e6371, 0x37236f7e30aa08768b0e60000055be7e201f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef72006166a0140387a70e68600e708c0e60000050bd0616cc84f1730ed6ce84d, 0x3627b51d27b70fb0fc0006622d83733766c73713396ad6c567c3430fb00066e66a36a0e90005be00566a01f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7200617e20e6, 0x7be7e166c66d6690e91d23716621112d87a87537ae7aa7d906f7b05171807b26781121140007db7dc34e7dd1120007be7e11d266c33975567c5170ff11100037237166d6b03470ff0000057be7e166c2a14367ed0047af0d97b166d6697b30e9, 0x6cc0cd67e67835037111f69875923567c1206ca34476333e68569b33f11f00037636305912000036d36c6c411f0003583716603743756ca11d0003706cc3715171166b20b132d66e11b0003703715176b27d97597f075366e698343116000005, 0x23c12000069377e3641200007be7e186a6692d833833d11f69511f00036669869b37311f0000057be7a87537ae7aa7d906f7b011b5171807b267811211d0007e137011b67e67835811d35066011f84437666d69b33b33867c67a34611b000370, 0x5be0057be7e100601f3ad3e60a05d06083fe05409b12e54b40f5023a529740a0e138f1bf37d1347043ce1370677123c03e866066c0fc1143720d935b66a66e66137336a11d2d811f33875400367b5173487ea3357aa2290b96a41204936c5, 0x536934d66212600075805b12412400068267767d12366e66a29f36334d6997c67a700b7af7b17b37b57b76ad33567f69a3441240006686a632e1230000055be7be7e12a101337266d37666235e30735c5e959b24b32922d63d2ab2ad57c121, 0x7aa75851712412166812804a1266a40557896af12b68169d3461320007a823437436769369736b36936d69668c35934d01b84000c6b36aa33f12b32a35d12b0006a07e266133f12b0007be7aa7e12a143666878804a12636c36f69778a128000, 0x57be79a7e12a17ed68200443666878804a1260556af34a34268113b33a0fb69b13b00067d34d13b66a6a87c08677be7aa13b00035e67d7e87aa68268834a3493597ea13b34578567b6a733a13b00008d68b33a13b0007be7e12a10047ed436, 0x33a1497aa14d06c75806f1807db7dc36c7dd0e60007aa7e166878912b77e69d34086a68114d0000053487ea7be7e114466103034c6951490007f133f69569838d1440000057a87537ae7aa7d906f7b05177b267867e11211200013213b140000, 0x14904a33a1490005be5d20055d005400650201f3ad3e60a06083fe09b12e54b40f3a529740a0e138f1bf37d1347043ce1370677123c06e378f01462778c78e0387a737f3e80533ef72066a0e67be7e12e72a100b12012166804a1403481127ea, 0x5be0057c07be7e166066d6697f17f000601f3ad3e60a05d06083fe05409b12e54b40f5023a529740a0e138f1bf37d1347043ce1370677123c03e835e0c522f34c35267c02369402e32675515011b5176b02290b94910230007be7e166866c, 0x2304a67f34511b0005d25be0057c066d7f001f3ad3e60a05d06083fe05400609b12e54b20f3e840f5023a529740a0e138f1bf37d1347043ce1370677123c06e31710235e908e1a730753167c1c87a94770b902b54467b2b833e49869a0da023, 0x7123c06e378f62778c78e0133e817137f0533ef7206615e93760df08e1a730753147a68c8440c418718a32656d1b71b86981580000057c07be7e120f85666d6694367f136b34c05d5e93071550000057c07be0407f01507ea32614937233966d, 0x677123c00533ef72015835e22f72d3554367ed0040d96af7ec3266828675173426a268835f30859b15b0005d20055be7c07be5d000609b01f0545023a53ad3e60a06083fe12e29740a01403803e54b20f40f0e138f1bf37d1347043ce137067, 0x3ad3e60a06083fe12e29740a01403801354b0e67c003e7be7e111b15b15566c0d90690040e60005be0055d000609b01f0545023a53ad3e60a06083fe12e54b01329740a01403803e1557c07be7e120f0e140f38f1bf37d13737f3e81347043ce, 0xa06083fe12e29740a7be2e77e154b40f0e138f1bf37d1347043ce1370677123c06e378f01462778c78e0387a737f3e80533ef72011b66a2a112100b0fc11b0000050e65d015b05d04c66035e3606a011b0005be0055d000609b01f0545023a5, 0x1400005d25be3e65d000609b01f0545023a53ad0a06083fe12e29740a7be2e77e154b40f0e138f1bf37d1347043ce1370677123c06e378f01462778c78e03837f3e80533ef72011b66c15b14011b0005d25be3e65d000609b01f0545023a53ad, 0x54433e2b84980df15f69a15f00006408f3a63ad09815f09d43809b31f1bb00939274b0db29500e3fc3db61372a36f5f08561f215f0000053a60983af63a0da09b25f1694387c032017329f71461228a15f0006cb6cc28d28a84f29f7e17c07be, 0x69a4980da1670005d25be0057f05d000609b01f0545023a53ad3e60a06083fe12e29740a01403803e54b20f7c00130e138f3e840f1bf37d1347043ce1370677123c06e317171a6cb14072d1695e908e1a730730153184d67c1c84770b902b67b, 0x3e835e0c522f4951680005d25be0057f07c07be7e101f3ad3e60a05d06083fe05400609b12e54b20f3e840f5023a529740a0e138f1bf37d1347043ce1370677123c06e317166066c35b5e908e1a730753167c1c87a94770b902b67b54433e2b8, 0x5023a529740a0e138f1bf37d1347043ce1370677123c06e329e2b62b87764f91685e908e1a730747a4836cf2ea5465d316d0005be00500601f3ad3e60a05d06083fe05409b12e54b40f5023a529740a0e138f1bf37d1347043ce1370677123c0, 0x609b3e801f3ad3e60a06083fe12e54b40f5023a529740a0e138f1bf37d1347043ce1370677123c06e317116e35e0c516847a18716e0000055e953108e3071c849847702b16e0005d25be00500601f3ad3e60a05d06083fe05409b12e54b40f, 0x5d000609b01f0545023a53ad3e60a06083fe12e29740a01403803e54b20f7c040f0e138f1bf37d1347043ce1370677123c06e378f62778c78e01337f3e80533ef7201673760df16d16e79b6e71a75e956a0c50274981670005d25be0055d0054, 0x609b12e3ad3e60a06083fe16829416d1680000055be5d005400609b3e801f3ad3e60a06083fe12e54b40f5023a529740a0e138f1bf37d1347043ce1370677123c066122f0c535e5f549802b49138e16837531a6981680005d25be00515f7f0, 0x17f2aa1862b362557f13e17f00057c6232e618600017f6232a06255cf2bb17f0002b32567d262552d2a017f0005be7f067c01337d29e2b62b83f677629459779b17202b45d0c41c84e06d313d65417b00049147762f1720005be5d001f054, 0x7043ce1370677123c022f0c515f01403803e20f41510f6e378f62778c78e01317137f0533ef72016804b17b5f50986983751b85390c417f59738e49158f03204b0005be2ab2ad17f57f57c32717f0005be7c07832aa20d17f52e0fd14250b17f, 0x7f015f04b66d0233760df16d16e79b6e71a75e956a0c502749804b0007c07be7e116766104b66066c35b04b0005d25be0057c07be7f066135e67c3267a95d005400609b3e801f3ad3e60a06083fe12e54b40f5023a529740a0e138f1bf37d134, 0x1403801354b7c003e7be7e104b15515b06966c0040d904b0005d25be0055d000609b01f0545023a53ad3e60a06083fe12e29740a01403803e54b20f7c040f0e138f1bf37d1347043ce1370677123c06e378f62778c78e01337f3e80533ef720, 0x29740a0e138f1bf37d1347043ce1370677123c06e378f01462778c78e37f3e80533ef72066e05b37637516966135e1f00c522f02702b57b79b1723403466986c567f3351550005be0055d000609b01f0545023a53ad3e60a06083fe12e29740a, 0x3a53ad0a06083fe12e29740a2e754b40f0e138f1bf37d1347043ce1370677123c06e378f01462778c78e03837f3e80533ef72012166a15511d1550005d20055be7a77be7e12a100b1205d005400650201f3ad3e60a06083fe09b12e54b40f3a5, 0x9b01f0545023a53ad0a06083fe12e29740a2e754b40f0e138f1bf37d1347043ce1370677123c06e378f01462778c78e37f3e80533ef7203760df24166248930702759b57e32915b0005d25be7a77be7e12a100b1203e65d000609b01f054502, 0x57be7a704b7e12a100b1121557886685d005401f3ad3e60a06083fe00609b12e54b5023a529740a40f0e138f1bf37d13741510f3c767867e36d38d2b434f69815b66103035e68c6813401680005d25be0057a77be7e12a100b1203e65d0006, 0x16d33a68116e00034334069816d0005be0057be1685177a704b7e12a100b1121556685d005401f3ad3e60a06083fe00609b12e54b5023a529740a40f0e138f1bf37d13741510f3c736d38d2b436c6886986ac34f15b34066166235e15b0005be, 0x1347043ce0677123c00533ef72016815b69212616e17b66168f3767f117233a6626813072772f860315b0000057be5177e166804a78816e6613767f166269530736017259b6a123117b0007e23486696816a833a17200000569235e34c662695, 0x7be7e12a100b12015566878815b7aa06c75806f7db7dc14d18036c7dd22e15b0005be0057be7a704b7e12a100b11212015566804a7883e65d000609b01f0545023a53ad0a06083fe12e29740a2e70140380130e154b40f38f1bf37d13737f3e8, 0x5d204b5d005400650201f3ad3e60a06083fe09b12e54b40f3a529740a0e138f1bf37d1347043ce1370677123c06e378f01462778c78e0387a737f3e80533ef7207be7e12e72a100b12015b43600413213b1210d966a66936b12100000504b7a7, 0xe13e60a06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7203723718604360040cd0110450d86c36c231023836c15b48503d64d0946ae34922b2f95b316800000543634d0b166215b0005be, 0x12e54b40f3a529740a0e138f1bf37d1347043ce1370677123c06e378f01462778c78e04b1211680bd37f3e80533ef7200610a70387a700b4367ed0040cd7af0117b17b37b50e20556af34a68133a68b67b7e30870e20005be0bd5d00a701f3ad, 0x5be5d212104b5d005400650201f3ad3e60a06083fe09b12e54b40f3a529740a0e138f1bf37d1347043ce1370677123c06e378f01462778c78e37f3e80533ef7201680e715b0e20e20005be5d20055d005400650201f3ad3e60a06083fe09b, 0x6a617b1947ea19b0003ad0e140f33a66e7887e132e1867586b223e1884880551940003341883636c169236d1880006c768776137518800066b66736618600001136e17b17f0007ac66869432817b0000052772f860308e1a730754446e1c8168, 0x5400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7200617e267b7ac0a717f6a719b36d6927ea1a019419b00033e67a67f33b36d36e3536926a766233a19c1a000011c67f66a05b36369a19c0000057ac, 0x37d13737f3e81347043ce0677123c00533ef7201210617e267b0a704b41510f6e31716a701117b0d34851a53291aa0004852cd7d02e669e4711c877d7661a420a31e1595274d45d31a50004ee7681a40005be00501f3ad0e13e60a05d06083fe, 0x3e60a06083fe54b29740a0e138f1bf37d1347043ce1370677123c06e33e817101301403804b1210a737f0533ef7200617e216867b66a1aa68133a1aa0005d20055be01f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf, 0x1bf37d1347043ce1370677123c06e33e817101301403804b1210a737f0533ef7200610e27e216867b7ac71a19b66a6811aa33e33a6cc6cb14084f0ed6ce3147e16628612d829131a6121ab0000055d25be01f40f0065d009b05412e5023a53ad, 0x1347043ce1370677123c06e33e817101301403804b1210a737f0533ef7200610e27e216867b7ac41510f66a6813723398606a70116940d34851a53291ad0000055d25be01f40f0065d009b05412e5023a53ad3e60a06083fe54b29740a0e138f, 0x7ac6a701136e69269431132833e67c30735068867836666e37135c1d23421b022b2f95b35ae3291b20007e27d975315c6b16b033734267f1b00000055d25be1ab01f40f0065d009b05412e5023a53ad3e60a06083fe54b29740a0e138f1bf37d, 0x47903208964957b2ab1b800069269436d1b70005d25be0051ad1ab01f40f0065d009b05412e5023a53ad3e60a06083fe54b29740a0e138f1bf37d1347043ce1370677123c06e33e817101301403804b1210a737f0533ef7200610e27e216867b, 0x5400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7201210610a704b6e378f01462778c78e0380131710e27e267b7ac1681ab1ad1b23720d93381b701134d30f1b81730e20005be48878322d4730c41c8, 0x65d009b05412e5023a53ad3e60a06083fe54b29740a0e138f1bf37d1347043ce1370677123c06e33e817101301403804b1210a737f0533ef7200610047e216878f62778c78e01134d30f1b81ab0005d25be00501f3ad0e13e60a05d06083fe, 0x6083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7201210610a704b0140380131733720d966e0044887e222d67b7ac3382d81ab69436968a69a35329131a48160a08e1ab0005d25be00501f40f, 0x6627e212c3630047af0d87b16c37b37b57b76ae6c61b215169a3441ab0000056a733d3357ea1b23471b20006c26c83641b20008604367e267b6a77ac36e69433533c6b075822e34922b1802f93102385b31ad0005be00501f3ad0e13e60a05d0, 0x1b286a36336901669a68b33d3477ea12c0006a666832f1b20005be0050e201f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef72012106104b7a71ab86000b1ad01134d6a7, 0x34266e65f3591c60003fe28836d01329740a66267c86a3692ee33d2cb7e126f2d869a68a18649e29131a0c060a65849948113e30222d5b91c400000506112c1bd7e267b6a717f12c00043667d29f0ed84d1bd00000506101134d6a76627e212c, 0x37d1340673ce1377123c037f0533ef7201210e21ab12c1730610a70140380136e317171a4151bd7e267b1687ac17f17b36d2886aa1c43071c675822e5172f90d260349e1d51c40006732681d50007d432533c69435336e36d67a68a6676aa369, 0x1731c434d66286a1da67b7e21de0040550550007e17e37be1de00000586a7e118636334d7ac32869a3691236a67583467ec33433a6b21da0005d25be00504b5d005400609b3e801f40f3ad3e60a06083fe5023a512e29740a54b0e138f1bf704, 0x140387a701108c67b6a717333a36f1aa6816af34a6ad6a06aa3597647ec66c08c0005be0050e201f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef72012106104b1ab12c, 0x3c00533ef7201210610a70140380136e317108c1bd7e21681aa6811736ce33608c0005be00504b05566a0e201f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef720121061, 0x533ef7201210610a741510f0140380136e31711bd7e216867b6a76817ac33d6940d34851a53290e20005d20055be04b05566a0e201f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce067712, 0x6c27e20040450d86c33102384850be03d57e64d0c424b13045d51d2643b10eb54c0450005d20055be08c04b05566a3728600e201f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c0, 0x2f860304b0005be5d20055d005400650201f3ad3e60a06083fe09b12e54b40f3a529740a0e138f1bf37d1347043ce1370677123c06e378f01462778c78e0380133e817137f0533ef72041510f04b1210a705566a08c37237128f8600e20116a7, 0x37d1347041370677123c06e378f01462778c78e03837f3e83ef72066866c04a04b1587f034c7ea68033a0550000055be01309b01f3ad04b35e1f022f02701757b2ab57e6242e604b0000057be7e166c66804a15066167b37633a662681307277, 0x5be0055d000609b01f0545023a53ad3e60a06083fe12e29740a01403801311b15005515537203e66902334c1580550005d25be00511b1507be7e10e601f3ad0533e60a05d06083fe05400609b12e3ce04541c50254b40f3a529740a0e138f1bf, 0x55d000609b01f0545023a53ad3e60a06083fe12e29740a0140380133e854b40f0e138f1bf37d1347043ce1370677123c06e317137f0533ef7200e60557c00a706101166a67b6a733a37236f6811686af34a6a06aa6ad76435966c7ec055000, 0x6083fe12e29740a0140380130e138f3e854b40f1bf37d1347043ce1370677123c06e317171a37f0533ef7206cc6cb14015f0ed36f3142a16628566ce7e103f0617e216867b84d68133e2d886129131a61203f00043667d7a811908c0005d25be, 0x140380133e854b40f0e138f1bf37d1347043ce1370677123c06e317137f0533ef7200a70617e216867b68133e33a6946a70d34857d069e3294711a51c814a77d7664ee7680e20005d25be00505508c1505d000609b01f0545023a53ad3e60a0, 0x6e378f01462778c78e03837f3e83ef7200e27be1551207e104b6682290b934804a68136f33a0e666135e0c522f49104b00008c33f1443366bf6c538d0e60005d25be00503f05508c1505d000609b01f0545023a53ad3e60a06083fe12e29740a, 0x6083fe12e29740a01403801304b7c003e7f07be6817e132602e69203016702304a0230005d25be0057a703f00b05508c15001f3ad0533e60a05d06083fe05400609b12e3ce04541c50254b40f3a529740a0e138f1bf37d1347041370677123c0, 0x29740a40f38f1bf37d13737f3e81347043ce0677123c00533ef72003f00b1127be0617e27ac67b03f0007537d97a815f1032a111c32e03f0000057a70557b208c03f00b0237ae7b00230005be05508c1505d000609b01f0545023a53ad3e60a0, 0x6b27d53437840e600032f32e6b10e20007e17be7c066a66e18637065f05535867a68a32e3466b20550007e17be7e43283357a869b6983730550006ab6ac36e36b69404b0005be0057a701f3ad0e13e60a05d06083fe05400609b12e54b5023a5, 0x4b1e86e722b2f92ee7305a80c000067a67f36e35368c67c36911b7ed7ac7e268011b00068469a34011b0002973ad0e132e04b0e669436d2880d249e0e600000536b7ea6a719433a0e60e60007e17be7c066e05537566a18637032f32e0e2758, 0x33c3690d269d0d200033578866812b0d20007c067f11b67a36d36e1a03536aa6672ee66233686a3700576b222522b2f95a80570007e27c00133ad0e140f29738f1bf37d13737f0a026f3280e667f11b67a36d36e2881a03536aa49e0c00d2481, 0x33767f67a35335a6a211c0001d27be37235c3716ce7c166766b7a736500b1b000c7ad3566836ad6ae34222c11b0000057c01233381ad69231135068867801b36622b2f966e0e65b33562386c001b00033933769d0e600036d353692667660, 0x6e31710130140387c07e20a716867b71a0c001b05778f62778c78e66869436b34d30f7ea6a733a0d91b80d20000057c033e7ea67c0d26683381ad69235068867836634266e1d205700000567b7c005733e7ea67c0d201b6a675811b11c6b201b, 0x7c00a716803f02371a0c001b0570d236d36e6aa3496a104b35166036934205b6627e801b0005d25be0053e601f3ad0a05d000609b0545023a56083fe12e29740a0e154b40f38f1bf37d13737f3ce7041340677120533ef02303f3e83c0720061, 0x33a0d91b80570007e136d36e6aa5177586a104b7aa3516926601260570005d20055be01f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7200617e267b6e3171013014038, 0x5d25be00501b7e101f3ad0e13e60a05d06083fe05400609b12e54b5023a529740a40f38f1bf37d13737f3e81347043ce0677123c00533ef7200617e267b6e31710130140387c00a716803f02378f62778c78e05766869436b34d30f7ea6a7, 0x6083fe12e29740a0140380133e854b40f0e138f1bf37d1347043ce1370677123c06e317137f0533ef7207c00a70617e216867b01b05733e7ea67c0c036d36e6aa6925177aa75801b0007e17e267b6683381ad6923506886785171167551b00c0, 0x609b01f0545023a53ad3e60a06083fe12e29740a0140380133e854b40f0e138f1bf37d1347043ce1370677123c06e317137f0533ef7207c00a70617e201b17316886012c19b01b0005d25be00503f0235d000609b01f0545023a53ad3e60a0, 0x30f2845ee0610005be0053e65d000609b01f0545023a53ad0a06083fe12e29740a7be2e702301403854b36d36e28866905703e1675ee66130f35e01c05700002336e66936d7be7e103f15512078812636f6926bf14d0570005d25be0050235d0, 0x38f3e854b40f1bf37d1347041370677123c06e317171a37f3ef7207be7e12e705766815503e0616940c003f0005be7e16682133fe0c031159f2cd7d02e623865122e17a33c3372735276a55172c45d612d0c00006927aa3357581800c000036b, 0x677123c06e378f01462778c78e0387a737f3e80533ef7207be7e12e706103e2a100b15b12013203f0007a701b7be03f7e100b2a115f01b0005d25be03f02301f3ad0533e60a05d06083fe05400609b12e3ce04541c5023a529740a0140380e1, 0x7c67a700b7af7b17b37b57b76af33505767e69834105700033537105766a05700034d04566269836305700034d3666620450005be5d201b08c0235d005400650201f3ad3e60a06083fe09b12e54b40f3a529740a0e138f1bf37d1347043ce137, 0x36b00b15b7ed0047af7b17b37b57b706118625105786a6af32e0570000d90d83716a76c605705700000508c34d66236336b7e17aa86a75877e0d95176a76ad37105706100005734934434b68269a67c33d05700068467767d29f66e66a34d363, 0x116677640060005d25be5d000609b01f0545023a53ad0e13e60a06083fe12e29738f40a3e854b40f1bf37d1347043ce1370677123c06e317171a7a701403802301b08c36b30f28403f7c00576cb14017329f60d31401400000508c34d662363, 0x38337d21200e0230005be01f0143cb5d001b0000a225f0140005be01f3ad3e60a00e140f5d00546080533fe00609b50212e3e83a53ce54b29740a38f1bf70437d13713437f0677123ef3c07200147ab10b75b0260447f07eb7e07e16bc7e66bd, 0x5d23b813816110c3c402363f00907b6ba1638170383933e10148033880e170e07841f03f3d43ff1bb0140002953a703f18d25d3d103f00041b41c26303f0005d25be3c43b80158033b201f0a24ec7235ec5802157461fa3c103800010e2de07c, 0x6dd6be3577c00a77e26e07e16677c627b1fb3507640510ce03f0380007c029526b4a103f0005d20050e03b837d3830156dd6e027e1fb05103800009c00943331f12e4df05109604e3b81fa6b910b0227e20b92763487e627e35e0c54b0022000, 0x236df4060a207b5ec4df0e141f3876e301464038f72a09b03840f49c08e0635cc6592c30670005be0055d00a701f3ad3e60a000641407b5ec4df0a201b40f35e0c52220610005d20053b801375b10b7ab7bd0e05f316237d3830380156bc7e6, 0xc000015068133a07c0005be0050617e201f40f0065f44ed3c65d03873e63ad0a04140145371623830a23b807b5ec4df1fa41f09b01b10822a2f80673072305af0780005d25be0050617e25d00a77c001f3ad3e60a000641401b5f44ed3b83c6, 0x7ac7c01735d00a701f3ad3e60a000641401b5f44ed3b83c60236df4060a207b5ec4df0e141f3876e301464038f72a03840f36d0c066e3660d236334d69849c1da0630d95cc4a32c31025dd10c0007ac69417b3380d200000536f37233a6c17ea, 0x5d00a77c001f3ad3e60a00064ed41f09b41407b5f43c638701453710a42c01b3b80236df4060a25ec4df0e16e364038f72a03840f34d7ea66249c06733e33a3632f969a19c7586a16b23420c37614a328910e0005d20055be0787e26a768007c, 0x5be7e210c6aa6800780615d00a77c001f3ad3e60a00064ed41f09b41407b5f43c638701453710a42c01b3b80236df4060a25ec4df0e16e364038f72a03840f49c06767c2f933e6a168a0c80c80005d25be0057e210c6aa0786a768007c7ac061, 0x4ed3b83c60236df4065d00a207b5ec4df0e141f3876e301464038f72a40f34d2830ce4a110c0000787e27c06a76807ac07c10c10e6920d20c836905b66236f33a1c66bf12b69d0c80007e26a768010e0d207807c0c835366068a3280c80005d2, 0x6365903f0000053567e267b7ac36e0d336868107c03f28310e3656c86b63591160006926bf33610e0007e267b0c010e0c00007e267b7ac69417b32837135c6b05e82e37215af11b2c534960210e0005d25be00501f3ad3e60a000641401b5f4, 0x1b1084ed41f40f5f43c63870145371623830223e724809b07b10a42c3b80236df4060a25ec4df0e16e364038f72a8071fa0383072300ed35602d10c0c036e0d311668103f1d233e10e0eb2857e168a45604b34f1466a03c22f91d75af47e3aa, 0x5f43c638701453710a42c01b3b80236df4060a25ec4df0e16e364038f72a03810840f03f66249c06767c08e0632e333e33a5cc2d82c35dd2b85e631a31b6986c833603f0005d25be0057e206167b7ac0c80785d00a77c001f3ad3e60a0006414, 0x36b36e6b27880626796a233735469468b7ac0670000591806c836605900032a36e12366d7e23700596c906705900036b36e35467b2067ac3506946923350670005d25be0057e206167b7ac0785d00a77c001f3ad3e60a00064ed41f09b41407b, 0xa25ec4df0e16e364038f72a0382d866135e0c535b49c66005805b5cc6942cf30f36b65207800066d6690e90590007c07e20610c867b7ac03f66a66e0e936b36e0d217b0590676b137003f00066d6c87c066e66a3753661806a46676c23437e1, 0x6733730c03383463406a66776af36936f35566a6613300c800067c33a33e6a83633696940c00005d25be0050597be7e178866e3e65d001f3ad0a00064ed41f09b41407b5f43c638701453710a42c2e701b10840f1623830223b80236df406, 0x22e77e6bf6c53640030003482952892764b310c0000053387be7e116966135e35b6600c837510c6c50c800037569b33c33d33569c67c3466a636936769710c0003753730c868b69b33d67c34634067767d3553636af33537266b6ad66a32d0c8, 0x23736b5a00d900000535e30723059c0780005be00515003f7be7e101f3ad3e60a000641401b1084ed41f40f5f43c65d03870145371623830227a707b5ec4df0a22a166e78800b11d0590d90783380c80e937311f6800030b93487aa33510c7ea, 0x64ed41f09b41407b5f43c638701453710a42c03f7be2e77e140f16238301b3b80236df4060a25ec4df0e16e364038f72a8071fa3c51083e71500031f77f007867c7a93260d901c1b731136d2275ed2cd0eb25628539e00222e29a00200030f, 0x69869a34203b0007be2e77e102e66837137203b6696ac2833105ed02e0007be7e103036c6ac03b37166c7f114904a68007c02e0007be7f067c3267a97e101c02e36c36d6ac03b3153715f266c28b04a6c036f0030005d25be3e65d001f3ad0a0, 0x7aa7587e166866c14d36c1801160000053075e835c35166810e0000057be2e77e172a1fa1f77f007867c7a93260030d902e67e5176a26ac03b3516605e804a30807c68f69534c0030007be7e166803b37103b00067e6683723396c266d67f362, 0x3606687f168f04a17207c5af2f802e00067321c03b0007be7e166202e34016d6980ff67e38d02e0000056627be7e17ea02e67e03b5176a26ac35166004a37616e66102e0000057be7e17aa06c06f7db7dc7dd10e66211637266d11437611d000, 0x7e137266d11437666230735c5e810e0000057be7e17aa06c22e06f1167db37210e66d1146623760ff0000057be7a77e12a100b1122e71fa11d02e0d930f36b34d2036525cc2cf02e0000057be2e77e11fa02e35e3072300781d26615e803b35c, 0x1b1084ed41f40f5f43c65d03870145371623830227a709b07b10a42c3b80236df4060a25ec4df0e16e364038f72a80703803f7be7e12e70020032a100b11202e0ff69210e66866c38d04a68869834f5e83076623763400c069b0020000057be, 0x3b80f33c63b425e19202e2461783817770530543c53e809b41d41e13502e00025e0f33e93bd13741d3e509c31f1fd00942038105402e0007be7e166813b04a7aa12836f7581806af78a12b68169d3460030005d25be00501f3ad3e60a0006414, 0x5d33b15284456eb03f00001570681c02e02e00037870c7053ad02e3c43b225e18f3c603f0e137f1751fd3e93bd3e713a02e0001ed37870c7053cb00d03f41603f0003b83f71ed3b40f33c425e18f41413a3223bd24680203f00037870c7053ad, 0x7ac67b0c10000e07c00a703f7c607509b2126f006308e0c20c50047e20c02b02aa27c5cc2032c348665938e2f80894515dd2da0fe0007c62124a34a223d29e5824865cc2030c00007c649c2201471f327c7565824a206e0fe20347d13e187715, 0x7e27c06627c61fb0ff4a34a20c023d2b62cf2d00c15cd2030c000000c7e27c06627c62121fb2b02aa27c2574f90c120303b5cc2cf2d00ff4542b514223980b4fc6257d025416f0ff00013e18746016f6236252b30ff0004863272424826870c1]
private def sub_c_1_7 : List Nat := [0x5bd5d12e323d5b507a0003b006e09407509b6f00e039365d2f807a2b858219f5dd2cf07a0002e33b009407509b3ad5f02f12f21ba3a643843968746009d31b3cb7a80ac38f07a1c547546427207a00007a4053fd2950a04063e721807a00000c, 0x45b4cc02b4860ac00066266a36a07a0003b007509b2126f03ff0e01fb3932467c00a726b66203f0fe00c7e26a70c009406e07a2aa2574f92c946016f2282e35b565d3aa03f0003b006e0946627c624609b0e01fb3930752126f080207a3aa2c3, 0x6f020f66966d66236a66a3733ff0c12e30fe65d0c10000e03480b927667c5dd4b03330636870fe00066d2cc3aa3ac2c34e76532a720f62566229d3767d97557532d80c10006535a32030c00002aa2b009431400407a7f01f76a836a45c2b5239, 0x7e07e00066d66907509b2126f02461fb0e01e72b02aa4f90ac0c137a06e0fe7c627c2d05d70ef13e4540ac00024620f1f75a30fe0002572aa2b066d07509b6f00c020f7c66627a727c37300b7b70c14367ad00c7af7b57b17b30c100007509b, 0x10e0ec16f10e0001b417c72a3857fe10e00066d6697be3ff3b824639b3b07c607a23d0c10c07210412e70ec42c0720ff00037a1e506e2d00040c113e1877605d33b155a0c10004542b53f60c11ef03b4a245102b0c10005a348607e0c1000673, 0x20d65523d65322d10e43843909d10a38f3df26d11643611d7f02c311f5e22c52da2d27404e60ff0002567d253311f00020d4367f02c367c6a85e27a91c71e02da7402584c615911d00036b1166a800c7f011600034c28359c5eb2fd11600039b, 0x756f08025a202e40642d3c63b21613b33c53c139b03f66966d0ac0ff09431400407a7f06a836a4b82b83f64b345c0601e55e203f0006697be7c33b00e03b81fb39301524609b2140752126f08023b21613b33c53ff39b3ad0ff20f1f70fe783, 0x22d65310e43809d38f26d1164367f02c35e22c52da2585671590940002120943140040e91f77f06a807a36a2b02aa45c2b52394cc45b48602b07a0000046a836a4b82b83f64b345c0601e55e207a0003b83b00e01fb3930152142123ad24609b, 0x2142126f08023b239b3b066966d07a0940e923d07237a1e506e2d00c11e74f927c0ef5d745413e06e0007be3ff3b839b0c07210412e70ec42c0720720006697be7c30153b82462142126f08023b23ff1fb39b3ad20f1f70fe2aa22420d65523d, 0x2f24a90600bc5c50ac0000e04a16810ce0d33336943396681237e47580ac00024622a2f85b50940007e226b0a77c00e00724a52b62907b76877ac7ae67b7b03544a10ce7b67b40720003733766876b57ac36167b0720007c33b81fb393015246, 0x753ff26b0a77c07c37a700b2126f02461fb0e035623d00c7e20720940ac4a50b26877ac33367b68135407200024631a2425ba0b200035600c3b00a77c07c309b0e029e2b62b85827764f95ba4c04393cb0ac36e36b35468b7ac69468733e0b2, 0x2e40642d3c63b21613b33c53c139b03f06e7c00ae7e26a707231407a66a06736e36b35467b7ac6943287883703356b16c96922063500150007c00720e966a06736e36b35419868b7e27ac6943287883703356b16c96922063500720003b009b, 0x7ec34c78a33a6956800303450030007be7e16613726af66c7ec34533a67b0150007be7e108c3ad0e12a100405700b0fc0033713720d866d6690df36201503f0030006c66c537403f0003b83b00e01fb3930152142123ad24609b0756f08025a2, 0x5be0050020045d00a77c001f3ad3e60a000641401b5f44ed3b83c60236df4060a207b5ec4df0e141f3876e301464038f72a03840f0ae0c249c03000000508c3ad0a041407b5ec4df41f3b87be7e12e70031f70780d905d66866c04a36f6af015, 0x68134634a68c6a035900c0006823493426ae6a168835704600036e36b6c103f00000566c7c02a100408c36f0466af03868b0aa33a6817ec34a6ad6a03590380005be36f66c2a10040df3760874a567b3f62bb29033a0af45851f1590380005d2, 0x38310a42c0227a70020030610a77c00236df4060e16e364038f72a2a10040570300383713720d86ad6ae51766b3416c66c92903730da4a503800003800c0380000a300c00c00066866c04a7c005b6a77f103f6cb00c6a36af67034c08d046336, 0x308c37137225566b0040300d86ad0e26ae3411516c66c93287e436204669604a0007e137166766b36c36467f7e433977e69d3730460005d25be01f5d03e60065f44ed3ad0a041401b10841f09b0a23b807b5ec4df1fa40f3c6387014537162, 0x53716238310a42c0227a70020030a77c008c0236df4060e16e364038f72a0210570301de6a72830ce4a10230005be0387e101f5d03e60065f44ed3ad0a041401b10841f09b0a23b807b5ec4df1fa40f3c638701453716238310a42c0227a7002, 0x145371623830227a709b07b10a42c0a23b85ec4df1fa0037c006103804a02317336f7ed0571de6af67b32e33a68134a6826ad2510030005d25be04a0385d001f3e60065f44ed3ad0a041401b10841f09b0a23b807b5ec4df1fa40f3c6387014, 0x7b0a25ec10801409b4df5371fa1623830227a700208c0030237c020f1f77be0780d97e105d84f85703068c32600200066a6a81507c07ed6827be32d03000029f66a0570230005be00201f3ad3e60a000641401b1084ed41f40f5f43c65d0387, 0x152d837337685775d5176826ad3350060005be63601f3a83a93b93ca40e41043279c79e0243a60023cb3ad0e043909b63a0647a04386d032018c4143fe70f71d1bc26071e0030005be01f3ad5d040f3e60a00065f44ed4143b83873c641f01b, 0x5600635535b6ad6603357ec15101b0007be7e166885766c36769d0150000057ed7be7e108c66a66e0590bd78834d0067aa35b75866051712401400000508c7ed10b7a700b7af7b17b37b50060147b700600037336366166a7c00140007be661, 0x147be0a90047e108c01b36b00668c3260cd32d5176a26b20620c349a35f35a68838d34269515133e00600000508c01401b36b6697ed7be7e10b186a00632635b7ea6603463761510c80060000057ed7be7e108c6a803032d3267aa69701568c, 0x3923db72a00635e34d0c66a803049a32d3267aa3606976a001534b1513356a436c0d00230060007e126d28549f0230005be01f10b01302d71906408f00363600909c04f4160283af74b00e3db3ad3a609d4381bb3920023cb00d0e43fc72a752, 0x7640029503e01501b0cf03000600036b03e2844a00300005be0057be01f3ad3af0a900935e0c649b0150005be00501401f10b01302d3ad3a60033af09d4387be0a963600909c7e108c0023cb04f71941606408f74b00d0281bb00e3fc0e4752, 0x1b40929328e4b80140000e03934333ad09b3223fb40007500d1ee1ed3df51c3793b50771393e03811c01761783f501b0002902894b80140005be5d27be10b01308c01f3ad02d63662702478c0030093af09c0a90140063b878e7286dd6e36e0, 0x1f0023cb01425f03e03860c40304a0005be25f60c01201f0023cb50e3ce29741403842b38f09b71f0380000120754333ad0a20e06f73fe41442b29753809b71d40a26009d71e41300e0770380005be0da0d40e037600201f0510144df12e09b, 0x3ff32013632140b3c41576db1073ec2dd0670003cb00d15e4163bd09c09f05d4071fb06100009f76e2481fe82c40a05d0005be39201f3af0090023cb3913fe0570590003ad1c153440a7710777f20570005be01f3af00909c09f4070560005be, 0x3914ab53402f0777f242e4074200853196006462bb02f0005be5d205939200943101f0023cb3af03a3ad05737b06104f05226206713938206e4070726db6dd3b86e005700040a3921bb0720007f21360773c44026db2111bb3e406e0005d240a, 0x90023cb3ad4003d509c09f7fe3f707740608f41c26005041441d32240a4200250250006e80250250005be00901f3af09f09c04f05241d08f00000943105640007a0005be01f3af0093260023cb3ad03e26e2674310564160526f7057298263, 0x82437b1eb0f37706db3b217980202f0005be01f0023cb3ad00d77107600e6ef7523db40c3fe1c007a0005be01f3af0090023cb02500d7710766ef5340793fe0250005be01f0023cb3ad07940041400d77107653400e7520790005be07a01f3af, 0x32137d60f13a0f43815680710005be0051693767be7e100201f3ad0093af0c749a49b29328e29849807973c0760715e55e32d10710005be5d232668801f0023cb3ad04a0093af0c702f02526d07a4003d540609f3f707741225e4143221c27f8, 0x6730a80940005be0057be7e10062a108c0406cb16985606937668c32668232d06b79a1031ae51704b72d06684f6cc04c11c34268834e39836b10b01301f0023cb3ad0710e001425f01260c0383914033fe49a28455c0be0c749f0f13133f7, 0x3ad06668c32668279a32d04c51710336b11c39834202f0710940a40090030140dd25f03801260c4033fe4ab28455c0be4ac0f13135ee0352e24636cf7d00a00a202f0002bb29e3f62432b81851dd26931e2d40a20007d02642696da53e1470a0, 0x5be01f0030dd0e036c7e10130023cb3ad25f03801260c3914033fe55c0f13213f740a37d13a0f43815681db0d049f0236fd00a40b47b1c01e63da0230000055be08c7be7e10062a10406cb16985606937684f06b72d6cc10b01301f0023cb, 0x55d25be0693766cb10b01329328e4b80660cc4b62cd0eb6fd07100a4787014431d82b544b08b6db7074c80660006210ee62f0eb2562200710a22fc07100048353e6e779b6f40a20004e65733d80710000b857a10311968269815169a342066, 0x7e100684f6cc3702a108c02f34d04c6a404068257a32669736c6cb16985606937669d06b10b01301f0023cb3ad0e00030d40dd0230513930140663913fe3f71ed1ee01e40001b31731d0a32892c86135ca2b62cf5ce01400000e3df2dc0a3000, 0x761c24000230005be0057be7e10062a108c04084f02f34d04c6823266cb16985606937657a69d06b10b01301f0023cb3ad0140093af0150940c649a29829328e02507949829609f73c07a4060770734125e525e2d74147f80140000055be7be, 0x6f70572982633914ae5340777f242e4074206d608a1c10a81ed60146d3d61a708a0001cc1ce3d60a80005be5d201f3af0090023cb3ad02526d07a4003d540609f73c3f707741225e4143220237f882437b1eb0f37706db3b2179802073000828, 0x34e34401408a0e00030d404a0dd0a80513930663913fe3f71ed01e01b31731d2896132b64b660e0d009238f40c26d0060005be01f0023cb25f03e03860c4030a80005be0057be01f0023cb3ad0093af0940c607303e26e26a03a431056416052, 0x37566b69833402f00000508c36301469a75d3351806c50450140003756c50d62513356c61513440140000055be10b01308c01f0023cb3ad7be7e10066cc6cb72d85606b0692a184f37016937604002f34d6a804c6826a432657a69775808269d, 0x37af3af7b17b37b57b701478802f6af6ae32e00600066e66a78885703f7e17e302f68002f0007be7c07ac66a66e86a32802f04018866b66736602f00086a15c06f7d932e6a667a3696c73636933517db68e04000086a6a36af36332e6c7683, 0x39102305d2461fe3f303f0005be5d200901f3af73c0763923ad2978286e41eb01a0f36db3b201a0005be01f0023cb3ad4143fe25e01441207702f0002972964060140005be00510b0137a708c01f3ad0067c029f66a66e0bd02d7ed00400b363, 0x3cb3fe29829740a03f09f03f00029829740a3ad3cb09d4146f742240b26003f0005be39201f3af00900209f73c08f40a07602f01a39102303f3bd13a0f43818013e83823f319116082010418b01a0005be01f3af00909f40a73c07602f00201a, 0x1f3af73c00203f29505605d0005be01f3af00900204a09f08f05605d3bd2021fe3f30560000f813a38237c80105d0005be00907601f3af0023ad7724167f36f00524206cd3e809d3b83ea2023f510724704038113604a00038b3c7052040000, 0x660005be01f3af00200907640003f05204f3ff3923ad3e83822bf1931073c63c41621361613b740a41229707739142e1c005d0005be01f3af00900209c09f73c08f01a07605d02582802f1c282437b02013a3823bd1790200005be00909c01a, 0x1f3af00900207640041603f04004a04a0005be01f3af00904f05204074b4170400005be00901f3af05204f3ff39200207640003f05d8012113b81070664200401360400005be00239280101f3af00903f05204f3ff3cb2bf080177391297067, 0x70437e3fe1fb13a3e905d00042851e2bc2df2dc00939218b8046db06601f1917713af00f4143dc73c4221ec1383b30660002dc2df3de06600042851e25b05d3925d018b80305d0002bc04e0540e34143933cc37d37e13a1fb3e905d0005be020, 0x2bc4353e925b3bb2483f332040b3f44221ff3d31be17606709e37f3a00690e33b73933ab0670000a13ff40b07b0f23d338f40a1be06900025b4282dc06639200f18b01f80406700004e07d38a3cc06600025b2bc2df05d06604e07d3933cc37d, 0x41903f0002df42825b51e05d06606904e0540e38034143933cc37d18b0a110f06732140a2970f43d33b53881ec14105400042851e3925d018b80306900005d25b4282bc2df2dc37b06600939218b19180441401f2173af06773c0660002df414, 0x1af3fe3e905d06625b06741941737c05018e83c4223df1fa09d80e3f338124802000025b1914190670003e841543506600039270d4353e819105441905d0005be00201f0093af04a74b81b00d00e0203cb03f03a29539204070d4353e8191054, 0x4a1c10e439226b05d0005be01f3ad40f04a7713cb09d3fc3fe41441225e04a0005be01f0e03af04a00000568067b34c0460007e17be32e3411516af3287e433969c69704603f0005be01f3af0090023cb3ad02004a74b81b00e00d03f0790e4, 0x1e72745f15eb40007a28506b0005be2b64f95eb0690005be5d201f3ad3af3a609d43800963609c02405d0663924b41bb2916dd5920670005be05d01f3af0090023cb29826b3913fe03a1c16d737c1390660005be01f3af0090023cb40000d076, 0x91e72745f15eb40028507a07d0005be4aa0b50984a65f02da73e07b0000055be08c01f3af0060090040d76677be7c066b0450d56ad7587ed6ae22c34a6ac7ea3ad0ad10b01302d3a609563609d4381f209c6620fb6a20de0c30670694b44aa, 0x6ad66b4380451f203f7586ae7e422c0950ad32f34234a69a7ea6ac04633a6a734c30e06b3620c606905d0663921bb2400640764160526f74121c107739140526f03f0005be66b00909c01f3af06907b1e707d5f04b40980690005be66701f3af, 0x7723b807b0005be01f05d06906b0000094003b00761af3e97773cb7713af3ad42240c05041782b00f2193ed3822483811394143fe2600690005be0057e17be7c001f3af00900610b01308c0023cb3ad02d7ed0046363a60240d50d709c09d667, 0x5d27e17be00909c06b3921bb6db01f3af0023cb21407641607d0526f73c41c113637b0800005be5d23921bb6db00909c01f3af0023cb3ad41604f0526f72143b84121c107739137b01426f13980f38221107d0005be01f3af0090023cb03a6e0, 0x7b1277d630e0914bd4b528409500015e3fe4140f72bd19138171b0920005be39201f3af0090023ad09d07d00d04a1c108a0005be3921bb00909c7e17be01f3af0023cb3ad3a624006409d05d0764160526f74121c107739140526f05d0005be, 0x6a71518612d834c32e0db7580674b40dd0352b62b83f66d32ea62f6211856640a109e7935c42db4413ac39d20c4e10670003e32e629e7763f68482b82b60ee6644835822cf09e4d179110d0a10005f85f72fc09e0005d200909c3921bb6db6dd, 0x28a4040541ec18e42271b3b30923c01450a10a80aa2da10011853e6cf0a10000136056d31a30aa00008c10b0eb28400a4bd0a80000132b62b86056d31a30a10000055be7e17be7c000603f0ed6621732556cc00910b01308c01f3ad7ac016328, 0x6707d04607d0005be5d205d3921bb6db00909c01f3af0023cb08a0a141607d04f0526f73c41c113637b07d0005d25be10b01f0350dd3921bb6db00909c03f6cb7e17be7c03af0060130023cb00d7710761c11ee1d003a7506e32143dc4146f7, 0xd505d09c06b3921bb6db6dd07b28a01f3af08077274b3dc0023cb04f21708a42209200e3de1d06e33ad05000f71b3c01ec3b314509516124b1f22553710ed10b06707d0463011b263e79b2ab4ba64111736d50805d0007e17be00909c06b08c, 0x6b06704f0526f741141d1c107639137b06e13938207d0005be01f0023cb41621707642b0670005d200539200603f0ed7e17be7c000909c1bb1f26db6dd06b07b08004f24b05d03708e63e05d0005d20055be08c7e17be7c003f1730060096cb, 0x41100f0ac0005be00901f07d4167710764290aa0005be01f3af00904f05241d07d0005be3927e17be01f3af0090023cb05d07d09f73c08f3221c38284143fe2970613fc0a105d0003ad77107741c3e11900a10005be5d201f3af0090023cb3ad, 0x901f0023cb39205d3ff01a09c04041643500d0763e81ee19141918b0543d001a0005be3ff01f3af0090023cb3ad01a0aa09d40b26f3fe0ac04f0524113e46cd2112bf3821073c63c413601a0005be01f3ad3af0aa09d0094164354220763e8, 0x230005be7e17be01f3af0090023cb3ad01a26b2703913fe4030230760561c132237c7724167f313905238104042e05d1073b82113ed2482473f501a00005207741a05d0005be1c137c13900907632241601f3af3ad09d6d707d1330400005be, 0x5eb2cd05d00007608c10b59d1e83296500584820cf0915a105d0004167726f713837b3c61c080d3e10560005be00901f3af05204f0023cb3ad0764007f32986f73911c104037c42e13905d3811073b82113ed2482473f50400003af00974b417, 0x910004174180500720005be5d200501a00600903f6cb0d57e12550ed6cc7be7c001f3af08c0023cb3ad04f0520230760404003926f71c12e939137b15e29713905738228a06e07d4123e50720776db42e0563b81fb21f3c323e05d2fd30159e, 0x3815eb2492483ee12a1d71a739e5320c40ac0000055be00905d41607601f77100e00200d01a7e103f2550060ed6cb6cc7be7c03af10b01308c3cb3ad0724114194171f275118e1bb81c37c7501335ea07a3b81a72fd30128b5325eb16417d39e, 0x9d2193fd3823e83ed2483811394143fe2600ad0005d20055be00905d4160760916e501f77100e00200d3e901a7e103f2550060ed6cb6cc7be7c03af10b01308c3cb3ad42209d04a1c01f80aa3fc1c175039237c5ea0e407a25b1392fd30128b, 0x4163e900d77107600e0910ac0ad05000f82b41243509d3823ed3a606910f2480dd03a75038129528a1fb5343d11463923f21d01f20950350a85eb1b330145f5330176da5bb43f00f00073c3b03ad74b07204f3e981b0e00e13cb05000f41282b, 0x34a3427587ea66b7aa33a04669b08702f0006cb84f36f86001a0005be01f3af0090023cb00f09f73c08f3220764143fe02f0253fc2983920611ee0a100f0000055be01a00600903f6cb0d57e17be7c017325501f3af10b01308c0023cb3ad05d, 0x5322560c46410450005be00500600902000f01a0040d501f3af0d76ad10b0130023ad1d235c0c649a0a966b11b3422780a64ae05000036b30e2835ef04c00008c7c004c66936b04600008c7be66d66951778503f0000056ad08c3726af66c349, 0x6ad7ed03f04500c0450000055be02001f3ad3af06909d0aa00600f01a7ed0090040d50d76ad03f1f210b01302d62778c1af0023cb0793fe21737c13306478f78e74b81b00d0e402507a39272a00e08c04604c6c20500fb5ea6c82fd1a70455ef, 0x460007d53600466846af33c35c68266a5177c07be04600032e3491d26a06a834b0460006c56c82413733195a50450005be00602000f00901a0040d501f3af0d702f10b01302d74b81b0280450280005be00600902000f01a0040d501f3af0d7, 0x3c338272004504605037508d3741516c90e600400000508c1d26606623437ea3391513496ae05005000035c35a6a205000000501a7ed08c0fb35e34d1d204634237431d5a51512410e66c60460003733761d26c775d0467e137177e66b6ad341, 0x10b01301f00902000f01a02d63600409c0040005be5d200602000f00901a0040d501f3af0d702f7ed6ad03f00c10b01302d6361f27c03ad3a609d0240023cb02871943a0763b86dd40041607b6f75240520401fb4123e570d07737b15e056139, 0x9b4200280005be01f10b01300400302d0066cb36f0210e00023cb09b3224143fe42b03860c0751483931c36423bc3c82003811613b53c700c25e00f0003b00e001225f3931ed5ec3fe41537b00d5984003bc1bf2004073f23e200c0005be006, 0x5be00500601f10b01300400302d0ed6cb36f8567c06620a786002101a0e008c0023cb00f12e3e841525f0380753fe4033f732137d3cc42040a02813a0810f43812492233ef2473be0111f00e76a784d08601668b00f00025c4194112bf2be, 0xf40000d1ee1ed0a305101609b10b01300302d0066cb36f0213cb42b03f7271483c83b541b10903f0002dc2df42b03f0005be01600401f0023cb03855c3fe02f0005be00f01f10b01300400302d0066cb36f0210023cb12e41525f0753d9016, 0xe07ab75b7bf6bd7c67e066734d7640ce2834a10060005be00201f10b0130060040030dd02d6cb0ed01a36f8567c000f01602f05103f2e901b26b5ea2fc1a61220356da70148353e2b63f60450040004d54c30450005be0040e002f39300201f, 0x6091a62f102d5fb4d102d0006643d84c102d0005be01f25f01e00201b0037e17be7c026b2e900600f29f0160060005be7c50ed7a40130dd5ea2fc1a61220356da70148353e2b63f604501600001302d00f0000057e17be26b0a70047e27c025f, 0x2890d402d02f03f29e2b82bb6090456646d303f0003973eb1975718490450006134b809a03f0000057c57a481e7cf7d16cb2a17c01697be01a1506cc3763730627d37db08206f7aa1037531b702f0005be0dd0132b62cd0eb6fd00a07111853b, 0x1260c03855c0f14030060005be0050030e000400201f25f01e01b00603f00f7eb6be7f06bc04435e0c527e0460060000090510b92763484b00460000055be00601f25f01e00201b0030e00047c56cb01a2a184f7a47c07f08600130dd169317, 0x75375875b7bd0020060e001f3cb0383f737d13a38132125f60c4030283227eb7c16be7c07f003e35a7bf6bc0446687aa01b20f41104e3e84202490813ef0262473f001b0003222953523516ac36d3136925ee28401b0005be01f0023cb006051, 0x1e0005be0050020060e001f3cb0383f737d13a38132125f60c4030283220047bd7ab75b75775801b7e17e47be7bf6bd7c07e235f6677c67e004467a76427f2772fb60330741104e3e84202492230813ef0112473f001b0005be0050047577d9, 0x13a38156800301b00f1e16cc1db60c4033cc0280047e17be2557c07e237029f1730ed28c0216a76623e84202492230813ef2473be0111f067b84d32817b17f86123a29134048567c33669236c6ac32e76301e65f4b70cb01100067f763365688, 0x280da4a429e2b83f62bb45704513d1152ea7915e90260006a16b83440280005be00201f3ad35a0c749a0260000052a17c072d7be84f6cc6a05177586a111c57a06268834201e0005be00501f0020383910e03cb0063f737d32132225f40a0f4, 0x1b70280000055be01f00301b00f6cb0112a17c016972d6cc84f3708600023cb25f60c03840303e0047f001a15002f81e7cf7d10dd0133910e00063f737d32132240a0f413a3815681db67b33233801e0260826a157a1801b72867633507d37ea, 0x63213220030e000401f0023cb3ad25f03860c40a3914033f737d13a0f43815681db01b00f81e6cc6cb7cf7d101101a2a184f02f1507c003e16902633f7d302806235a34567a1037a822e19536c0d028649f0110000057db08206f10357a753, 0x12e3a53f71c209604e4df26107537b0073b813a1fa38380202202e00f42d6cb02121617336f1cd7c07f01f71500127be0780d97e167c84d01c01e01b36d00300069410333e69369034e01b0000b90d443304e4df41910c0750120120005be005, 0x5139326112e09b42b07514841b00629625e41a07764f0071ed37b5980f33c70030003798071090f63ba0070005be01f0023cb0033fe41403805126112e09b42b07514841b3ad00c81c0060005be0030e000401f0023cb3ad006322011051393, 0x7e20c77c67e004427f2770ba4af00c00000575775b7ab7bd0030090047eb7c17c07f009435a75a6ac0cf03000c0001ee37c3927f92613812006d53e80070005be01f0033af00902507925e09f4120060005be01f0023cb3ad0e00034143fe038, 0x6b97ab2fd01b0000055be0117577582b62b829e7768492bb04500401f3ad08966446105c02c01261901200013e2cc1425252430120005be29e7762b82b62bb04501309e6d36640110005be00501f0033af0090043ad7bd00c7e17be7bf7c0, 0x3067c064c7be2b27e17c101e0007bd7e67e967b7e201e0005be0052b829e7762b62bb0452ea3f600401f4ca4c87538367d900f75701b0005be00529e7762bb2b82b68490110125f801e01b25327f64c0120005be29e7762b82b65f85f701b01e, 0x575775875b7bd6be35f3577e17d566b37501b0005be2b829e7762b62bb0452ea3f641600300901f0124d14ca01b01e01300f6e16f36d38360ea1857004c618205e0120005be00529e7762bb2b82b60030200047a47bd7c54f94c001e7e035e, 0x5be0136d32ea0a253e1a601b0005be0dd0130351974c20120005be16101f0033af00900429e2b62b83f62bb7760452ea01201b29100f01102f4d17e11e31454c850a0840de44101100000575775875b7bd01b7bf7e17aa06268837501b000, 0xdd00f01201b2cd00a07101e70143f79b02101a2a11507c009403e28472d49b0280650120007e11e31457be7c029f5060ed0210005be0dd0132b62cd0eb6fd00a07111853b1a610d31e4d15c001e0005be0dd01301201b2da10011853e6cf01b, 0x6181b13904f05238206e0060005be01f3ad0033af0770200090023cb4140066f729729806181c3fc3920071ec18e09d09f0671bb3a64224163e909226007681575100c4021914358092013b73810110120060005be00500300900401f3ad013, 0x5be00501f0137bd83a3db3d58280e040f00d7713af09d0e43fc27e2806bc0110005be00302001f0023cb0063fe3911c13923223ad3af07700904f0520404170070005be5d201f3ad0033af0770200090020063220792972985343fc39200d37b, 0x1c001109d0aa0e40047bd0127eb7c16be7f030a6bc04435e2762f76040120005be75b7ab00302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa0e41c139207a72a0047e11f87be7bf6bd7c07e26677e004c764012000, 0xa5f01182f160900a0005be0135eb30b5f029e2b82bb6090456646d30210007e11f87be7c029f0160160006cb6cc28b2896ce01e0005be00500302001f0023cb0063fe3911c13923223ad3af07753400900741607675006937c5983813e9178, 0x57be01f3ad3af0a900935e2300c64800160005be00302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa0e41c139207a72a00400f6cc01e01601a2a184f7f031602d00a01b2e32b860900a0005be0dd0130212b66fd, 0x7e26677e004c76400a0005be01f0030200023cb0063fe3223ad3af39107753400900741607675006909d0aa1c137c3920e40f021478f78e78c62700a7bd3b85983813e91781c00112490047eb7c17c07f01f730a0440162762f760401b0005be, 0x6e512a17801172a60408e1a754545d1c801e00000535e30660401b0005be00302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa0e41c139207a72a37c0f000421478f78e78c62700a7ab75b01b7e11f87be7bf6bd7c0, 0x75306c7aa02169868f6785170b549829e3f677648d4f65b414a5fa0100007d421a0210005d25be00500400302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa2f70e41c13922760947f007a37c5983813e92481c000a, 0x5d20055be01f3ad0030093af0770200023cb0063fe32239153400741607675006909d4121c137c39207a5983813e92480e40f07c00aa1781c00110047f001b2490944801f73be0103cd7be00a25b8346e512a72a1a730a45d7db1c806f465, 0x3911c139237c5983813220073e92493af2480775344160767500e400a25b8340691781c001109d0aa07a72a2762f701b66133f01e0c649a3602334802070100267587aa02168f5ab11a2e10855bb44c43f0100005170225ad0260007d421d022, 0x37c5983813220073e92493af2480775344160767500e400a25b8340691781c001107a72a09d0c649a3602336a04805172077586a17aa02130a5ab11a2e10855bb44c43f01e0005be0057c07be0030090940047f001201f3ad0023cb0200063fe, 0x3fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a01b01e60408e1a754545d1c801e00000535e01e0280005be00501067b7c07be00300909401201f3ad0023cb0200063fe3911c1392, 0x5be00302001f0023cb0063fe3911c13923223ad3af07753400900741607675006937c5983813e91781c00110e407a72a0c735f49a02e0005172fa68502d33e02d00067867e76302d0005be5d20050030090940047f001f3af0200023cb006, 0x5be7c07be32600400302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa0892e30940121c139237c5983813e92492480e400a25b8341781c001107a72a67b49048002220721b7586a15bb35f43f5ab11a08544c02f, 0x37c3925983813e92480e41c000a6e512a1a10892e301217801172a67851775803556a29c5b405c5c02cf43f2d00385600350003aa3ac4e50380007c07be32667851775820721b5bb5ab2cf2d008556048a3aa0350005be1ca20a20e7696e9030, 0x7a1c137c3925983813e92480e41c000a6e512a09d0aa1a11780115451a70122646e779b08972a49a02f72d3b10304a603502f0005d25be7c07be32600400302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa07a1c1, 0x6e72641a702d7586a202e02f0655bb20717a56a65629c2ef08504b0bf4744663973eb2cd0eb25602a43e01e0005d25be0050030090940047f001f0023cb0063fe0203223913ad3af0775340074160767500697c07be01001e67c32602d6a202e, 0x23202a0006a16b835e02a0005d20055be00400302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa07a1c137c3925983813e92480e41c000a6e512a01e1a10892e30107c07be0947f001217801172a67c5457a932679b, 0x110e407a72a24949a49802a35f6a26b85170b60dc67e49069834f3296942ac0ca49f02a0005be00501f3ad0023cb0030200063fe3911c139237c5983813220073e92493af2480775340094160767500e400a25b8346886780dc5170b502a490, 0x1c001109d0aa66167b33e2d802a08e60b31d31969a02a0005be0047f002867c7a97c066101067b33e2d801e2d22da2c52b87be32600300909401202001f0023cb0063fe3911c13923223ad3af07753400741607675006937c5983813e91781c0, 0xe407a72a0376472e302d5e67586a22f202e0656986785bb17a6562ef04b69a34267a67f35102f0005be00502801e2b80047f067c7a90107c000302001f0023cb0063fe3911c13923223ad3af07753400900741607675006937c5983813e9178, 0x75006937c5983813e91781c001109d0aa0db09860b0350005be00500302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa02a30602801e2d22b87c07be0047f067c3267a901009400a1c139237c5983813e91781c0011]
private def sub_c_1_8 : List Nat := [0x6937c5983813e91781c001102801e2b809402f49849a09d0aa02a3067c07be0047f067c3267a901069869a0de0dc60b6b831d02e66d67835b51766804b3510100005be00302001f0023cb0063fe3911c13923223ad3af077534009007416076, 0x8340691781c001109d0aa07a72a0047c07f00947be02867c01e7a93262b802a30602f49a4980356980100de0dc2276b877e02e2322ef5ab0100000055be00200639101f3cb0030203fe3ad3af0775340093220074160767500e41c139207a72a, 0x5ea1965326e77a72a100b0041f27be1122e307e6620de69833c01e75877e02e5170995b65ad38e01e0007aa33d69101e0005be00501f3ad0023cb0030200063fe3911c139237c5983813220073e92493af2480775340094160767500e400a25b, 0xa6e512a17801109d0aa72a5ea07e19653279b6e701e4604a418718a1b957501e0005d25be01201000200639101f3cb0030203fe3ad3af0775340093220074160767500e41c139207a72a37c5983813e91780691c001124800a6e512a09d0aa, 0x7675006909d0aa08e1c139237c5983813e91781c00110e407a72a00449a49830a0de7db06f75306c69833c0280005d25be01001200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c0, 0x3cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a00401e30608e1a75321c80280a902b7be4767e201e0005be00500302001f0023cb0063fe3223ad3af391077534009007416, 0x5be00501000302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa0e41c139207a72a00466201e0db34037367c33e33d69b68b37530602a4a407e01e00074f4035ea27e02a0005be5d200501066200300901f3af020002, 0x980485f619645d53a79b18757502e0005be01200302001f0023cb0063fe3911c13923223ad3af07753400900741607675006937c5983813e91781c001109d0aa0e407a72a2490040a902b07e0177be5e65bb7e20983191e849449038e02e000, 0x6e512a17801109d0aa72a49845d0db0981965f602f0005d20055be0030090c635e01001201f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a02e49a4982330db, 0x1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a00402e1a702f0a902b7be7e24764831c852f02e0005be5d200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a, 0x41a703503f49a02845d30a66e1961d25f631d31c6b70280005be0050030090c635e01f3af0043ad0a902b7be4767e203f0004831c852f0350005be5d20050030090c635e01001f3af0200023cb0063fe3220074163ad07739153407675007a, 0x72a00403503f49a49845d3602331965e609977e2ef22633c5ab0350005be5d200501e02e0030090c635e01001f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a, 0x41960c41c856a2045bb2cf43f2d05603aa3ac03844f0320450005d25be00502801e02e0030090c601f3ad0023cb0200063fe3911c139237c5983813220073e92493af2480775344160767500e400a25b83407a0691c06e512a17801109d0aa, 0x3e91781c001109d0aa0e407a72a00408902b0324985720b82c52ef5f70460005d25be01201f3ad0023cb0030200063fe3911c139237c5983813220073e92493af2480775340094160767500e400a25b83407a0691c06e512a17801109d0aa72a, 0x484902767e22f74a67be5f70a95b449a4803600260460005be38e3aa2c51010bc2b02aa2570b70481ac0480002b32a76302e63e34e90480005be00a00302001f0023cb0063fe3911c13923223ad3af07753400900741607675006937c598381, 0x450461e703053648301e0005be0050102a100300901e0c602801203579b6e72643b104502e35e01f3ad0023cb0200063fe3911c139237c5983813220073e92493af2480775344160767500e400a25b8340691781c001109d0aa07a72a004046, 0x1f3cb0030203fe3ad3af0775340093220074160767500e41c139207a72a79b6e72643b15330450280000055be0102a101200200639101f3cb0030203fe3ad3af0775340093220074160767500e41c139207a72a01e0c602803579b6e72643b1, 0x5f70350005be5d200500300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a0041a11c85f753245d2f035e0a967b7be7e20350005be4f92b6012002006391, 0xa6e512a17801109d0aa72a0350c65ea1965322643b15330350005be01e29e7762b82b60102a101200302001f0023cb0063fe3911c13923223ad3af07753400900741607675006937c5983813e91781c001109d0aa0040280356d346519e089, 0x12a09d0aa1a708e30601217801172a24900453245d0a902b01703f7be52162f7e21e84900460005d25be0050102a101e4f92b601200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c0, 0x6e512a17801109d0aa00401e29e2b62b84f977603508e1a70461c86d34653973eb19e5d308903256e10101e0000055be5d200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e5, 0x6482cd2575eb0500000052fd2ff69404e0005be3aa2c51815452d02d53046683532ff64a6072560350005d20055be0102a101200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a, 0x30203223ad3af39107753400900741607675006909d0aa01e0e41c139207a72a37c5983813e91781c001108e00402b49a30a7db06f75304e0120102a124800a6e512a1a70461c80890ba03203519666869430405025603d49f03d0005be573, 0x1c137c3925983813e92480e40691c000a6e512a0040100461c809d0aa1961a708e01e2a101217801172a0890ba02b03249a30a7db06f75303504e03d05064a5ef25603500024835336d23b5456a25b22780500005d20055be01f0023cb0063fe, 0x3cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa00430608e1a70461c80354764652760350005d20055be00300901f3af0200023cb0063fe3220074163ad07739153407675007a, 0x2480e40691c000a6e512a17801109d0aa72a24900403d35e0c605162f1c845d0a907e0177be5bb7e21e84900170005be4652da10244243f14f7307442580500510002c52d24e70500005ea53219603d0005be5d200501000300901f3af020002, 0xa6e512a05c03004802801e2495ea5e635e02e4902767e22f74a65f766108431d69a0280005be62f6211a157205c0005be5d20050350102a101200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e9, 0x49a7be5722d24a65f72e15b406c51706f5ad7db35f0280005d25be00500200639101f3cb0030203fe3ad3af0775340093220074160767500e41c139207a72a06937c5983813e91781c00110120102a10172643b16e703579b04500409d0aa248, 0x77e24531c5750170005d25be0050120170102a100400302001f0023cb0063fe3223ad3af39107753400900741607675006909d0aa07a1c137c3925983813e92480e41c000a6e512a03579b6e705c0303b126417801172a04504802807e1f22e3, 0xb00300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a00401779b6e72643b105c0300280c66625ea1f21962e37be0485721122d22a75f76042e134069a, 0x2e0005be5d200500401702b03501001200300901f3af0200023cb0063fe3220074163ad07739153407675007a1c137c3925983813e92480e40691c000a6e512a17801109d0aa72a6e703d0c623349a0280005d20055be03501e0127a70102a1, 0x6a104b35166835a35c6b20450005be00401702b03501201f3ad0023cb0030200063fe3911c139237c5983813220073e92493af2480775340094160767500e400a25b8340691781c001107a72a09d7be4807aa20402168f5ab5bb11a08543f44c, 0x500400a01703202b0030090ba02001f0023cb0063fe3223ad3af39107753400741607675006909d0aa08903501e01001207a1c137c3925983813e92480e41c06e512a17801172a57279b03703d45d49a35e3601965ad0bb7587d975302e7e2, 0x1109d0aa07a72a0040102a101e0350170890ba02b0320280453aa2c560401b5c30c62d049a2d536005d7be4800227587aa02102e5ab2e10100005be0030090040ba02001f3af3ad7e267b6a07ac0bb04b6a135166835a3176b105d0005d25be, 0x767500e400a25b8341d70691f807a1c06e512a09d0aa23336059a6a01a704630a1c86a14760bb0120000055be01201f3ad0023cb0030200063fe3911c139237c5983813220073e92493af2480775340094160767500e400a25b8340691781c0, 0x7500691f809d0aa0e41c139207a72a35e67b7ac32801267a68a7e77e83426a03596676b03657640d204c0120005d25be00535e0040107e17be7e27c001f3ad0023cb0030200063fe3911c139237c5983813220073e92493af248077534009416, 0xa6e512a17801109d0aa72a0126625ea3061a704667b1c87ac3284760ba02b54567c2b849802f0b80de69a66b69833433605b6b205512300a0005be0050040107e17be7e27c000302001f0023cb0063fe3223913ad3af077534009007416076, 0x74163e90761787500e406907a09d1c072a0aa0110107e11f87be7c000a0c608e5ea0060005d25be0050040107e17be7e27c000302001f0023cb0063fe3223913ad3af0775340090074160767500691f807a1c137c3925983813e92480e41c0, 0x2031d41fb1c140559d39137b2961395e73820c722f6a167b5dc7ac3282b82772d85e665a6b72f400a0005be00302001f3af0090023cb29503a0760404160070005be00500302001f3af0090023cb3ad0770063913fe1c153432239237c598381, 0xa0005be0055d20030090c67c601308e09c00602001f3af0023cb5ea0073921bb6db6dd07b00a74b3de3dc3dd1ec00a0005be0050030090c67c60135ea0073920047be7e266200602001f3af0023cb3ad0767720634167f242e6503b86f72c3, 0x47be7e201308e09c0060200023cb3ad06b0663921bb2406dd06407b0767720630561d54166503b83c53b36f72c32031fb0105dc59d13922f3820120003c619005337b0100005be7be00300909c00602001f3af00a06b00708a0804137720ad, 0x767720630564166503b85373c53b36f72c32031fb0101c059d13916239101d6e722d3823c301473022f1ff5e767b5dc0c72c52da2d22771026a17444e767c27959412f33e67a3585f100a0005be5d200501f0030090c67c600a2a100f0243a6, 0x66c1141113175a40170005be0137e267b5dc2c52da2d27444e759015914f2b32ab50c51357f29b0120005d20055be0030090c67c601308e09c00602001f3af0040023cb3ad7be7e200a2a100f3a602409d0125ea0073921bb2406dd06440507b, 0x7300a0005be5d200500a0040030090c67c67a77e12a100b11201f00f0243a601366208e09c0060200023cb3ad0073921bb2406dd06407b0767720630564166503b83c53b36f72c32031fb01059d1393296e722d38272273022f0126612d8376, 0x2000a1f27be7e12a100f3a609d0042e301308e09c0060023cb0794000733913fe7710761c01c107200e4121af0643e037c03703d19610f6e72643b13cd05c11303004857229c50611714f4bb0170000050030090c67c601308e09c00a0175ea, 0x2cc2c302224c01e55154f19318a1ea62600a0006e701e01e0000050135cb52122f01e0220005be79b01e61a5723aa01e0005be79b0136212d22a70305f75c32e12cc2c375862029d01e00065a5c327701b0005be00501f3ad0033af0090c67c6, 0x1383b807b3b31fb00c03e0415b00135216e70170005d20055be08e0030090c609c00602000401f0023cb3ad7c666201300a1f22e37be7e12a100f3a60240170073921bb2406dd06440507b0767720630564163b83c53b36f701004113938201b, 0x1f3af0023cb3ad2e301774b81b0ad07200e00d41304f03709d04a6473fc1c11c02d275039237c0116040170005be0055d20042e300a7f008e0030090c609c00602001f0023cb07677206340041642e65a0076f73aa2c33921c11bb37b6db6dd, 0x4e50bc76652b5602b02aa2573e34bb59015613c5bc02800011743f14f5bb4ce2c23ac5d40280005be0047f001f0033af0092c52da2d25141173a24d04430cf0d101c0220005be6476042d201b0000055be00400a7f008e0030090c609c006020, 0x1107325b13343510f3ee3cd1fc0f23be1f701b2f70891a102d0447586a20c76880225456e756a29c0c402838e3aa02e02f43f5bb2c25d462820e02e0005144e82b502f0005be2bb18a04946002e0000055be2646e77c058e72d3b1030028038, 0x5be0050030090c60047f06a201f3af3ad0be0bf01c6ac0d101c0000055be01700a7c07be0030090c60047f067c32609408e09c00602001f3af0023cb3ad74b81b0ad07200e00d4137f404f03709d04a3fc4121c11c075039237c11e3db3e03dd, 0x1bb1c16db6dd37b15e3b80563c407b1391fb3c53b300c03e3823c30135bb7202c30fa65a2f702d7586a203901c02f0eb23911715a03545e6cf2644b900a0005be16f1c556a5056e718a4c303500044902f32916f56a02f00043c4497d002f000, 0x5be0057ab7e16be6bc34c7eb7c001f0033af3ad0a90023cb4004160076f700c4a005726e0170005be0055d200300909c00602001f3af0040023cb3ad0c608e00a7c07f00947be67c32601702e0767720634004167f26ed42e0070526f7392412, 0x1177ab75b7c16be7eb35a6bc7c07f075a66834c6ac14e0cf3810177710760ad7f424923b48401c0005be00501f0033af3ad0a97e100a00909c00400244843b6e77ab75b7c16be7eb35a6bc7c07f075a66834c6ac0cf01700d1dc1d647001c000, 0x601f0033af0093ad4167f204f0524120230fa0f93c402f0005be00300901f0023cb07326e03e0070574316f741602e0005be00501f0033af3ad0a900a01c75711744843b6e701c0005be0050eb01f0033af3ad0a97e100909c00600400201c, 0x5be0057090eb3e300a00601f0033af0090043ad7710760720641a705c52a3aa3ac03844f0320370005be00570900300909c00601f3af0040023ad02e52202f00d7710760fd0ad07241304f04a3c91c01133dd1a705c56a52a29c0380350005be, 0x6406015431a201d0005be11701c0eb3e37e100300909c00602001f3af0040023cb3ad6e726479b7090352a100f3a602409d03740041602f00704f0526f75223920233c40e51bb1c117405637b5534053c53b312915424c1a860656a2e3038000, 0x3935f30a5fc53f19d03a0007d42650390005be5d201301f0033af3ad0a97e100a00909c0060200040023cb51703845d07302e0072a139200f1bb3a60246dd06409d24007b0767720564051d54163b85373c53b326d6f71fb1c046c01d35f30a, 0x3e301f0033af3ad0a97e100a00909c0060200023cb4004167f242e02f00704f0526f73920231c11bb39137b6db0142621391383b83c46403823c53b321140503a6e726479b0381a870955352213f15412903924c4d65fd56a11001d00045d46c, 0x75a6683526ac0cf01745e4a000d0761d600745d0e427e0170005be01c0eb3e301f0033af3ad0a97e100a0060200090023cb01311701d00d7710760ad41309d3fc75007345d6e726479b0350372a100f01c0005d25be01d7587aa11701301c0eb, 0x48001b67c72d2e32f70893263b103056a02202d04829c75802801600000535f00300909c02000475b7eb6bc35a7f035e66501b2f701c0005be00501f0033af3ad0a97e100a00909c0040023cb0eb01c7ab75b7577c16be7eb35a6bc7c07f002e, 0x1d0005be00501f0033af3ad0a90200023cb00907600d7710060ad41309d3fc75007300a07204f04a21739200e37c1c001145d2643d24123e010f3cd0f213309c4357f411e25b3ee1fc3be0043dd1831a77e107949a59838116c05c7c07f0016, 0x60200040023cb00d77107600e0ad0724137f404f09d04a3fc4122171c075039237c11e3e03dd01107907325b59843510f45d49a3813cd16c1a718305c01c2640162a13b103004801d35e02a1134484bb14f01c0000030044807e258e490032, 0x43b102d01e5bb02f4484bb14f0170002e301e01e0005be5d200300909c4000070203921bb6db6dd07b00c01f3af3ad0a900a2cf43f2d044855202f02d0006cc84f35a02800079b1847bd0220005be00501701f0033af3ad0a97e100a00909c, 0xc3b33c53ad0a97e100a0040221a816b26447f0283b101702d24c01e56a0170005be5d200300909c01c4000070203921bb6db6dd07b00c26401f0023cb4166f71c115e04f3af05202300642e0563b81fb3c33b316b1a80133c50173ad0a900a, 0x3b300c64038201321140501745d46c1d535f30a0287585176015431a20140007e17aa03a0280005d25be00300909c01c40000700641604f0203921bb6db3b801f3af0520230023cb6f71c137b1393822114056ed15e42e0566dd07b1fb3c3247, 0x1c5f701c00000500a00300909c0200042e32f70894af35e22f59d01c00008519d4620170005be5d201f0033af3ad0a97e100a00909c0060200040023cb01c4004167f242e00704f0526f73920231bb1c16db6dd39137b3b805607b014262139, 0x4160560596f75373c53b32621c101064046c13938201701c3060282f70894af0350000055be7db06f06c7aa7537bd0135f95176a17e23482296616a233f36069853f68f3973eb5a956e33e2a769a04e15d02851002800031e20a1655a7028000, 0x5d45562d955731e28f1660380000030044af5dc0600370005be5d20050040147db06f06c7bd01301f0033af3ad0a97e100a00909c0060200023cb45d07302e0072a139200f1bb3a66270242406dd06409d78c40507b0767724ff26d0391fb1d5, 0x730073921bb0640766ed77262778c4ff0246dd07b1fb3a63cb0564166f71c115e3c324747f3c53b301013938224040524c26d0593b126402d0041d57db06f06c03979b0133061254dd02f0377e222962283e0383ac06044f0380002a10130bc, 0x5be0147bd03579b2646e77e100300909c00602000401f0023cb07302e0072a139200f3b11bb3a602424006440507677205602d3c524c03801e56a00f0005d25be0057e101f0033af3ad0a90147bd0356e700200a00600909c02e2a100f020, 0x7f049b6a272d51701e6785bb15202f4480150002a10380380006e701e59d0380005d20055be0030203921bb6db00909c7723b813938221100a00430612549b7097e20370240000050047db06f06c7aa7bd01300335e0153607e26786a1517015, 0x6db77200642e0565373c56dd07b3b81fb3b30107e16ed1c115e3c324747f01543f44802f13938221140539126402d6cb1402d152301e0005be00501500600300909c07642e7bd79b6e70047db06f06c7aa01301f3af3ad0a97e100a0240387c0, 0x7e100a0060040023cb0767724166ed42e0563b86f75373c53b31fb1c101039115e3c324747f0152cf43f44802f01e5225533b128801a1500100005d25be00500300909c07601f3af3ad0a90147bd0356e700a00f0070023cb4166f70203921bb, 0x1af2a13e03dd3923b143505405c03004801d35e02a2e32e15725f72d200f0005be00300909c00602001f3af0023cb0073921bb01074b3dc3de3dd1ec0100005be5d200300909c0200073921bb6db6dd07b00f0147bd0352646e701f3af3ad0a9, 0x105ea35e3606785ab5170856a148a2f70325720100002e32e15a60100000055be01f0033af3ad0a97e100a00909c0060200040023cb0147bd7db01306f06c0356e726479b00f0100250794000693913fe49a7710760161c01c11a900e0720e4, 0x2da0895c30140005be00500400302500901f3af09c40007a3ad77102006909d4120020793913cb3fe1c137c0061c03e010f3cd0f23920760e40f00ad7f41af80e3812483be03b1f77e10730a900a00e01149a4350720543ee7db06f06c7aa021, 0x160267aa7580100006886783430160005be00500300909c01f3af0790040023cb35e02a01b2e30150005be01f3ad0033af09d0200040147585170266a02f70140005be01f3ad0033af09d00a0200047aa02168f5ab11a0854f31a448a43f3ac, 0x7e100a00909c0060200040023cb02507940006907a0733913fe77107609d1c01c100e0720ad0e41af4123e03dd39237c7f40f080e43510f0540113813cd3ee49a45d2480f21a916c1833be05c1f703b7eb2a126401035f01435e02a0156622e3, 0x5d200300909c00602001f0023cb00f0100073921bb6db6dd07b01400d15e3de6ed42e0567722213b83c31fb00f0005be00300739200602001f3af0090023cb1c11ee4143fe6f72974160a13d10761ec3dd0140005be00500f01f0033af3ad0a9, 0x6dd07b1fb42e0563b33c500c0133af3ad7f23912971f20047e200a79b0103061a812567b6a17097ac0150374af2cf0ba0600330bb6a036067c33e04e61b5c425601000000a0030200042f70894af0150007be7c056a59d24c3605e70100005be, 0x3b837b00d4166f713938221140521f42e0563c56dd07b00c0131f200a0150374af2cf0ba02b06067c45d33e24c04e39e5c40150005d20055be00300909c0070060203921bb6db01f0023cb0143de7723b837b00d4166f71393822114057be21f, 0x4af0150005d25be01f0023cb00300909c0200073921bb01400d4166f737b12500f0106db6dd07b3de7723b81fb15e0040152c52da2774fb0150005d20055be00f7be0047e200302030667b7ac00909c0070063921bb6db01f0023cb0143de772, 0x1559d35e3605e765f6a01d54af02b0b546b47d1870100005d25be00500f01000302000909c0073921bb01f0023cb0143de00600d42e6db0567723914162626406f76dd07b00c0132970047be7e200a3af3ad30630a6a10153605306a01d50bb, 0x6f713938221f00c01300a47f45d08a0160000051f27c035e30659d0150005be5d200500f7be00302000909c0073921bb6db01f0023cb0143de7723b837b00d4166f713938221f6dd07b1fb00c0130063af3ad7f23912971f20047e27c000a010, 0x3b81fb37b00d4166f713938221f01500c0047e200a01602b05801a0160000130030044af2da1d545952143f01a0005d25be01001f00600300900209c0200073921bb01400d6ed3cb15e3de42e6db0566dd07b7723b81fb3c324700f7be37b416, 0x67b7ac01679b01a0ba02b47f08a32867a68a32e6a104b1a859d5e77e734e3596670100005be0030040024af2b82c52d21d548f2797586a17d51a85e65722f501a0005be5d200302000909c00f7be0073921bb6db6dd07b01f0023cb0143de772, 0x1e86e722f0371d545d5210580100005d25be00500300909c0070060203921bb6db01f0023cb0143de7723b837b00d4166f71393822114056ed15e42e0566dd07b1fb3c324700f7be21f3b300c0133af3ad7f23912971f20047e27c000a010015, 0x31d7e75967e804901a00000300402b02749056a03b01a00000500300453245d35e23002b03f49062f0160005be5d200500400f7be7e200a00300909c02001f0023cb0073921bb6db6dd01407b00d37b3de00c4167720136f73b8139382211010, 0x1f3ad3af00909c0104000767710721af0020793913cb3fe1c10691c03e043502507a3dd0ad37c10f07f0f23920e40f025b3ee1fc3be7c006b00e7f40110161a718316a5ea35e01a67b7ac09d41238e03b47d59959a09809936077e49a7d5328, 0x23cb3ad00f7be7c07e21f201002507940006907a06b3913fe7710761c11c000e0720ad0e41af39237c3e03dd7f40f025b01110f4353ee07f1fc0f23be0161a718316a5ea35e01a49058e03200f0005be00500a00400f7be7e20030201f2006, 0x5be00600302001f3af0090023cb3ad01074b0ad81b0724137f400d09d04a1c11c03fc39237c3e03d23dd59813310f38107f2480f23be0100005d200300909c0200767724003b80076db3921bb0100005be00500a00300909c00602001f3af004, 0x6a407c35001d0005d20040030090ba04401302b08902013300f00a09c01a49816429e2b83f66e345207640806043f4000400375c352412201b00049847d29e01a0005be5d200302013300909c01f0023cb0073921bb6e34086d26f7139016000, 0x77100e02507a67b3ad7c01f27ac06b01b0b401d0b85ea66267c1a70de0742cb5456982b82da2724cd5d743f01b0005be00567b7ac7c000401f3ad0b40b801d6987aa33c7e869a7e701d0005be0030090040ba67b01f3af0b50de6a066e3596b0, 0x726e30c41c816419601b4761a718356a01b0005d200f00302038213300909c0164000766e316400a00402b01b48001b0005d25be0050040030090ba04401309c01640000602000201f3af0793913cb3fe1c10691c03e010f00f1330766e31c8, 0x2c52b801300600300909c07642e00a00401f3ad56a5bb5e679b2ab0582c37304e601a48a2e609809977e02c2c70a50210003ff3d41bb01e0005be5d200500f00a00300909c00602001f3af0040023cb3ad3821330160794003913fe7710761c1, 0x42e0023cb40002004021101e6db05601415e3c32477206dd6e000c01300f3b30413c516f3913928016f701640567b00a0043ad4af2c52da1d545911743f02112548f2797586a11c51a873048a0a402c49b47f2c732831e55b0210005be2d22da, 0x24f0260005be00402b0030090ba01f00604f3af0520230766ed2473ad7f267b00201a49b0b401d7c07ac0b866267c0de04d33e69869a2d87aa2250b06b664348e35f31c6b70240005d25be01f00600300909c01b2463e904f3af0520230766ed, 0x3e904f0520230762110404006ed42e40501e6f76db6dd0140566e039115e3c53b300c3c316f04101372024702102b06002403e26f1d52a147f0372cf02635f30a6a056a0bb79b75803901701c01b0000050137db6a106f1c906c0391c552553b, 0x1c11c03fc38239211e3e03d23dd75072a01110f0c41c816416a07f4760ba02b03204467c5451e832924a2cb2b82c57227304cd4981170b44e64ef0b82b320a13c0ef4e00210005d25be00f00a00300909c00602001f3af0040023cb3ad01b246, 0x67b01f0033af0090043ad02b06049849b0b47c07ac01d0b86620de69857a22d0120120006e716b7bd0260001f31f47bd0240000055be01001b67b00f00a00300909c00602001f3af0040023cb3ad74b0ad00e81b0724137f400d09d04a246230, 0x5be01000a00300909c00602000401f0023cb01b02107620b4004166ed42e0070166f73923822dd1c18012462116db6dd15e1384056e03c33b302400c7200260373297227302c52da2d22771d50124591174e64fd4500420120005be0372b8329, 0x3ad7be0a90202f701000f00a00909c0060023cb07677240041642e0070166f739249b3822dd8012112296db6dd1384056e03c53b31d501b0605296211c97580391c501746256e02c01b0005be4656211c97580394a601702c56e01b0000055d2, 0x1fa16448001d0005be0050040127e27e601334801000f00300909c00602001f3af0023cb3ad6e701b74b0ad00e81b4137f400d09d04a2462301c11c03fc38239211e3dd7502761c854501b0005d25be0040127e27e61e801301f6e77300033af, 0x3b304101638201977253721137b0017f239129722966133f2f73484fb59d2b530a1706dc0280b801702100039a3f80190190005be01b01f0033af3ad0040127e27be0a901000f00a00909c0060200023cb0070794000693913fe0761c00e43dd, 0x2a100f0510213605430bb7580391c553b0210005d25be0040127e27e601301f0033af3ad7be0a900a01d49b0100203921bb6db6dd6e01d56e37e100909c02e2a105106052943f01b1ef00200607301400d6ed1fb42e3cb05615e3c324747f00f, 0x7580391c57aa01753f01c02835f0170005d25be01f0033af3ad0040127e27be0a901b00a7e601301d49b0100203921bb6db6dd6e01ef7e100200600909c07301400d6ed1fb6e342e3cb05615e3c324747f3b30163820192114053912971d502e, 0x1c0005d25be01f0033af3ad0040127e27be0a901b00a7e601301d49b0100203921bb6db6dd6e01ef7e100200600909c07301400d6ed1fb6e342e3cb05615e3c324747f3b301638201977253721140537b0017f23912971d502e2f700f0211c9, 0x6dd0160142a16e36e038239100d37b15e7721fb1d51ef2112292976ed42e0560013c34055373c53b301924716f04147f01779b26456a12530a4487db06f06c0391c57aa01c6d353d2cd0eb25613f6f172c0010005be6211c94e56a213f360678, 0x1e0146f70418016db15e1383c33c572016f02256a0170005be00302001f3af0090023cb0790693913fe1c00120005d20055be01000f00a00300909c00602001f3af0040023cb3ad0127e23487be7e67e10a901301b01d39249b1bb07302e6db, 0x72d00b11200a09401302e01a0173af3ad0510890600b40b85b065a6981c538e2c543f0de53b01850077500b00053b01820a0180000055d25be00302000130601000f00909c00601f3af0023cb24622f3e904f0520230760402114006ed42e392, 0x32600b62f6211c97586a21c535f53f6781ca20e27376c14c5850070005be5d200500302000130635e01000909c01201638222f00f0062dd6db6e307642e04124601f6ed0023cb05601415e3c372059d0157be0047f067c3260076dd6e000c7a7, 0x55d25be00302000130635e01000f00a00909c00601f3af0040023cb0120070163923822dd80124622f0176db6dd6e30143e96e007677221139115e05200c6ed42e0564052972623c33c401304164072024701559d7be7f00947e167c47f, 0xf19635e0ad41377100e3ad0115ea7f000b72d3e010f1c85452da2761024cd04443f14f7307442580500040007c029640302a26b00b0005be5d20060073d200300909c02001f3af00204f0520230760403e13921eb1ee6e46db3b33910f500a, 0x760040005be00500600302001f3af0093ad09c00f01000130600700a4167710763dd0721960c416400416a18356a0010000055be00401000300909c00a3e924638201602000130600201f41600d3cb0763af0e40060073d20253dd1bb39272a, 0x6d04309386b7361f60020000013b00010005be01f0023cb0030093af0200060010040aa07d32273c4143fe07641c0052603d200100000541c0050005be01f3cb3fe4141902604062972980610050005be00100601f0033af0093ad09d7f242a, 0x8b2690ee27a00600000570a0050000016d80050000011d90040000017370030000010020020005be6cf4836d870a67600273700373b86600200078174109704700300300078175e7410c90700b347806d04309361f00300078175e741726710, 0x6ff44000800900039905a00800039906800700084867252e2cc1421cf0060437c57a40086da19938c62f62169f2ac08b00600084852e1cf1051422cc2a07156720067c57a40086da19938c62125663000600084843d0930ab2242ba44e46431e, 0x4ef00b00000c3973eb1976fd2c78495fb00c0000a24c16cf26453e00c0002b32a718a50d20e3eb53e2646e779b4c16f400b00084862f0ee6646210711d300a03c46300808302961700a00057358409002946300a0005603e30074ce44b08b4d2, 0xd00000c00a00a00000a31e00a0002b52396eb4ce1b100a0008480a000900a0ee76b00c6eb0090007816e613175e1068487035c252819a00c00084800962f00a69e32914300b69f00a00011714776b44b12200b00b00000b00c1ca24332738e]
private def sub_c_1_9 : List Nat := [0x61e09300d0000ab0084471cb00c00084878175e7417107036e615310613114b00c20805a80c80b61f18909357117e4640c90b345a00a0008480092cc3ac05f00a0e800b0090008486fb0a000a00d5284d20ee6d94ce00a00031e00869f6ff39f, 0xc0000055be2ce00a0005be7860090000055be6660060000056630040000020030040030000040060040000010055be0060060000060097a47c52aa25710200a0b700c00d4a705f00e0060000b308803186661c09300e0000c900709003c866, 0x1001400800c00000100800800000f5c201400000d00e01001200000f46401000000519700e00000100508300d00000c00d00e01001100c0002a02cc14255900e01100000f52801000000184800f0000011d100e0000053a100d000001005097, 0x1500000f53e0140005be0050ee00c00000c00b00b0000055be00f00b00b0000050e800c0007c36cb0030030000020030040065d300978300a00c00300000c01101201447400800c0000011cb0140000010c90120000010b301100000c012011, 0x1501601700e31e0181650190140005be0056fc01900000500f4c20180005be3eb0170005be0056ff0160000055be6da01500048300c0141ca20a01500c0000055be01501500020e48362f6216644e10152b51974c301500020e1ca62f62156e, 0x6f801700000b1ca20a0140154e201601700844c0080000015be0360170005be0054d20160000055be6ee0150005be20e01400000b00c01501401618701801939701700e57100c0000051b60190005be18a0180005be00570101600000b00c014, 0x1100b0005f701901b0190000052f101b00000f5fb0190001870180195750180005be70901a0000010340160005be79b01500000b01300c20a0080170150161e832901a01b18101c00c0000055be1b501c0005be6ec01b00000579201a0005be, 0x800c00000c6e700800800000300b00b0000142cd0eb00b43e00b0005be25600b00000b00300300000300c00300000b00d00b00000300d00d0000051a600d00000300b00b00000c01500b00b00001300b0166e701a01800801900d00e010461, 0x20a0171e70141ca00200e01052b00f2cc00200000f52e00f0000055be28201000000127100e00000300b0080080000087a47c51e720a01701101200e4b100800000100e00e0007902b909386800e00000300d00d00000c1e700d0006cb7c3, 0x1200000c0110110000055be31801100000c37a0100000015be03c00f00000100700700000500109000e00000200300900900000c78300900000200300400400000c00400400000200300800800000c00900800000800300200200000c002002, 0x646600a00000600e00f0100060005be2c701000000301400f0000031ca00e00000320a00600000200300600200000c00600600000800900400a00a00000b00d00800400900300e00700f5c75760100110070000030110120110005be00506a, 0x800300100100000c0010010000012b900100000e00800f00a00461c00800000a01000a00000105f01000001000277d00200000e00800f00900457401000000a00f00f00000500108800f00000a00e00e0000015be03100e00000700a00200b, 0x200100900400300745300100000800300500300000c1e500500000400500400000512700500000f00400b00d006605004000]
private def sub_ch_1 : List Nat := sub_c_1_0 ++ sub_c_1_1 ++ sub_c_1_2 ++ sub_c_1_3 ++ sub_c_1_4 ++ sub_c_1_5 ++ sub_c_1_6 ++ sub_c_1_7 ++ sub_c_1_8 ++ sub_c_1_9
private def subTree_s : CTree := (.node 134 (.leaf 10 10 1023 63 604 57 sub_pt_0 sub_ch_0) (.leaf 12 12 4095 63 4207 106 sub_pt_1 sub_ch_1))
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 666115 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 666115 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 666115 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
