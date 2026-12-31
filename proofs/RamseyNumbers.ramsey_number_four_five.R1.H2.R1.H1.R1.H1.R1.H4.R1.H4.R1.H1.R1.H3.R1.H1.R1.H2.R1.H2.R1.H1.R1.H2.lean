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
private def cube_s : List (Nat × Bool) := [(141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 666115) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0xb063000070630003e64b0006e34b, 0x1002b18b000430630002306300013063, 0xc02728b1c04b18b1c01b18b1c02718b, 0x1804738b1802738b1800f38b1c02d28b, 0x496710004947101802d38b1801b38b, 0x45a710005187100045871000516710, 0x59a7100055a710004da7100049a710, 0x55c7100049c7100045c710005da710, 0x4e0710004607100049e7100045e710, 0x526710005e4710005a4710005e0710, 0x5ec710005aa71000568710005e6710, 0x516810004968100051481000494810, 0x59881000518810004d881000458810, 0x51a810004da8100049a8100045a810, 0x45c810005da8100059a8100055a810, 0x51e8100045e810005dc8100055c810, 0x5e0810005a0810004e081000460810, 0x56681000526810005e4810005a4810, 0x5ec810005aa81000568810005e6810, 0x49a9100045a9100051891000458910, 0x51c9100049c9100045c9100051a910, 0x4a0910004609100049e9100045e910, 0x56691000526910005e4910005a4910, 0x5ea910005aa91000568910005e6910, 0x5a4a1000518a1000496a10005ec910, 0x568a10005e6a1000526a10005e4a10, 0x568b1000526b10005a4b100049eb10, 0x5a0c1000520c10004e0c1000460c10, 0x568c10005e6c1000526c10005e0c10, 0x55cd10004dcd100045cd10005aac10, 0x51ed10004ded100045ed100059cd10, 0x526d10005e4d10005a4d100055ed10, 0x460e10005aad1000568d10005e6d10, 0x5e0e10005a0e1000560e10004e0e10, 0x568e1000526e10005e4e10005a4e10, 0x526f10005e4f10005a4f10005aae10, 0x5a5010005aaf1000568f10005e6f10, 0x5ab010005e701000527010005e5010, 0x5ed510005eb31000569310005ed210, 0x5d6618005966180059461800514618, 0x45e6180045c6180045a61800458618, 0x526618005e4618005a461800460618, 0x5aa61800568618005e661800566618, 0x55481800514818005ec618005ea618, 0x5d681800516818004d681800594818, 0x45e8180045c8180045a81800458818, 0x526818005e4818005a481800460818, 0x5aa81800568818005e681800566818, 0x51491800494918005ec818005ea818, 0x518918004589180051691800496918, 0x5da9180055a9180051a9180045a918, 0x5e0918004609180045e9180045c918, 0x56691800526918005e4918005a4918, 0x5ea918005aa91800568918005e6918, 0x518a1800516a1800496a18005ec918, 0x4deb18005aaa18005e6a18005d8a18, 0x460c18005aab1800568b18005e6b18, 0x45cd18005aac1800568c18005e6c18, 0x568d18005e6d1800566d180045ed18, 0x5ece1800566e18005ead18005aad18, 0x5ecf18005aaf1800568f18005e6f18, 0x5eb018005ab018005e701800567018, 0x5eb31800569318005ed218005ed018, 0x514520004d452000494520005ed518, 0x516520004d65200049652000554520, 0x45e5200045c5200045a52000458520, 0x526520005e4520005a452000460520, 0x5aa52000568520005e652000566520, 0x51472000494720005ec520005ea520, 0x516720004d67200049672000554720, 0x45e7200045c7200045a72000458720, 0x526720005e4720005a472000460720, 0x5aa72000568720005e672000566720, 0x51492000494920005ec720005ea720, 0x516920004d69200049692000554920, 0x55a9200045a9200051892000458920, 0x45e9200055c9200045c920005da920, 0x526920005e4920005a492000460920, 0x5aa92000568920005e692000566920, 0x516a2000496a20005ec920005ea920, 0x5e4a20005a4a2000598a2000518a20, 0x59eb20004deb200049eb20005aaa20, 0x460c20005aab20005e4b20005a4b20, 0x5ecc20005aac20005e6c2000566c20, 0x5e6d2000566d200045ed200045cd20, 0x566e20005e4e2000460e20005aad20, 0x5e7020005e5020005aaf20005e4f20, 0x5eb32000569320005ed220005ab020, 0x5166280051462800494628005ed520, 0x45e6280045c6280045a62800458628, 0x5e4628005a4628005e062800460628, 0x568628005e66280056662800526628, 0x494828005ec628005ea628005aa628, 0x516828004d68280049682800514828, 0x45c8280045a8280045882800556828, 0x5e4828005a4828004608280045e828, 0x568828005e68280056682800526828, 0x496a28005ec828005ea828005aa828, 0x5a4a2800518a28004d8a2800516a28, 0x568a28005e6a2800526a28005e4a28, 0x5e4b28005a4b280051eb28004deb28, 0x460c2800568b28005e6b2800526b28, 0x5eac2800568c28005e6c2800526c28, 0x5e4d28005a4d280045ed280045cd28, 0x5aad2800568d28005e6d2800526d28, 0x526e28005e4e2800460e28005ead28, 0x5eae28005aae2800568e2800566e28, 0x568f28005e6f28005e4f28005a4f28, 0x5e7028005e5028005a5028005aaf28, 0x5eb32800569328005ed228005eb028, 0x4967300051473000494730005ed528, 0x5da7300045a7300045873000516730, 0x4e0730004607300045e7300045c730, 0x56673000526730005e4730005a4730, 0x5ea730005aa73000568730005e6730, 0x518a3000516a3000496a30005ec730, 0x526a30005e4a30005a4a3000598a30, 0x5a4b300049eb30005aaa3000568a30, 0x460c3000568b3000526b30005e4b30, 0x5aac3000568c30005e6c3000526c30, 0x5e4d30005a4d300045ed300045cd30, 0x5aad3000568d30005e6d3000526d30, 0x5e4e30004e0e3000460e30005ead30, 0x5aae3000568e30005e6e3000526e30, 0x526f30005e4f30005a4f30005eae30, 0x5e7030005e5030005aaf30005e6f30, 0x569330005ed230005eb030005ab030, 0x516a3800496a38005ed530005eb330, 0x568a3800526a38005e4a3800518a38, 0x568b3800526b38004deb38005aaa38, 0x568c3800566c3800560c3800460c38, 0x45ed380055cd380045cd38005ecc38, 0x460e3800568d38005e6d3800566d38, 0x5ed23800568f3800566f3800566e38, 0x496a40005ed538005eb33800569338, 0x5a4a4000598a4000518a4000516a40, 0x51eb40004deb4000526a40005e4a40, 0x460c40005e6b4000526b40005a4b40, 0x460e400045ed400045cd40005ecc40, 0x5ecf40005e4f40005ece40005e4e40, 0x5eb34000569340005ed240005e7040, 0x518a4800516a4800496a48005ed540, 0x568a4800526a48005e4a48005a4a48, 0x5a4b480051eb480049eb48005aaa48, 0x5aab4800568b4800526b48005e4b48, 0x526c48005e4c48005e0c4800460c48, 0x4dcd480045cd4800568c48005e6c48, 0x4ded480045ed480055cd480051cd48, 0x5e4d48005ded480055ed480051ed48, 0x5aad4800568d48005e6d4800526d48, 0x5e4e4800560e4800460e48005ead48, 0x5eae48005aae4800568e48005e6e48, 0x5e6f4800526f48005e4f48005a4f48, 0x5e7048005e5048005a5048005aaf48, 0x569348005ed248005eb04800569048, 0x5e4b50005a4b50005ed548005eb348, 0x5e4c50005a4c5000568b5000526b50, 0x5aac5000568c50005e6c5000526c50, 0x5e4f58005a4f5800569350005ed250, 0x5aaf5800568f58005e6f5800526f58, 0x527060005e506000569358005ed258, 0x5ab06000569060005e706000567060, 0x569360005ed260005ed060005eb060, 0x5e4e68005a4e68005ed560005eb360, 0x5aae6800568e68005e6e6800566e68, 0x5e4f68005a4f68005ece68005eae68, 0x568f68005e6f6800566f6800526f68, 0x5ed268005ecf68005eaf68005aaf68, 0x5e5070005ed568005eb36800569368, 0x5ab07000569070005e707000567070, 0x569370005ed270005ed070005eb070, 0x569378005ed278005ed570005eb370, 0x569380005ed280005ed578005eb378, 0x990620108906201005ed580005eb380, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620109146201, 0xac4620109c462010b9462010b146201, 0x91882010b4c620109c862010bc46201, 0xb1882010a9882010a18820109988201, 0xb4c820109c882010bc482010b988201, 0xac4a20109c4a2010bd082010b508201, 0xac8a20109c8a2010bc4a2010b44a201, 0xb44c2010ac4c2010bd0a2010b4ca201, 0xac8c2010a48c20109c8c2010bc4c201, 0xa4a220109ca22010b50c2010b4cc201, 0xbd222010b5222010b4e22010aca2201, 0xb4c83010ac883010a48830109c88301, 0x99ca301091ca3010bd083010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb4ca3010ac8a3010a48a30109c8a301, 0xa48e30109c8e3010bd0a3010b50a301, 0xbd0e3010b50e3010b4ce3010ac8e301, 0xb4e23010aca23010a4a230109ca2301, 0x9a0c4010920c4010bd223010b522301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4cc4010ac8c4010a48c40109c8c401, 0xa49040109c904010bd0c4010b50c401, 0xbd104010b5104010b4d04010ac90401, 0x924e5010bd224010b4e24010aca2401, 0xb24e5010aa4e5010a24e50109a4e501, 0xac8e5010a48e50109c8e5010ba4e501, 0x9c925010bd0e5010b50e5010b4ce501, 0xb5125010b4d25010ac925010a492501, 0xaca25010a4a250109ca25010bd12501, 0x92506010bd225010b5225010b4e2501, 0xb2506010aa506010a25060109a50601, 0xb4d06010ac9060109c906010ba50601, 0xac9260109c926010bd106010b510601, 0x9ca26010bd126010b5126010b4d2601, 0xb5226010b4e26010aca26010a4a2601, 0xa25070109a50701092507010bd22601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xac927010a49270109c927010bd10701, 0x9ca27010bd127010b5127010b4d2701, 0xbd227010b5227010b4e27010aca2701, 0xb5128010b4d28010ac9280109c92801, 0xaca28010a4a280109ca28010bd12801, 0xaca29010bd228010b5228010b4e2801, 0x6b08311062c83110bd229010b4e2901, 0x6a8a311083c831107b0831107308311, 0x730a31106b0a31106aca311062ca311, 0x9b5431107b8a3110834a31107b0a311, 0x83563110ac143110bb543110ab54311, 0xac163110bb563110b3563110ab56311, 0x728c41106a8c41107b983110bc16311, 0x6acc411062cc4110828c41107a8c411, 0x7b0c4110730c41106b0c411072cc411, 0x9b54411083cc41107b8c4110834c411, 0xbbd44110bb944110bb544110ab54411, 0xab56411083564110731641106b16411, 0xb3dc4110ac164110bb964110b356411, 0xbb545110b3545110ab5451109b54511, 0xbb945110ab9451109b9451107b94511, 0x9b1651106b165110bc145110bbd4511, 0xb3565110ab5651109b565110ab16511, 0xbb965110b3965110ab965110bb56511, 0xbc165110b4165110ac1651109c16511, 0xabd851107b985110ab5851109b58511, 0xb3546110ab5461109b5461109c1e511, 0xab9461109b9461107b946110bb54611, 0x9c146110bbd46110abd46110bb94611, 0x9b166110731661106b166110bc14611, 0xab5661109b566110bb166110ab16611, 0xbb966110b3966110ab966110b356611, 0x9b586110bc166110b4166110ac16611, 0x9c1e6110bbd86110abd861107b98611, 0xbb544190ab5441909b5441908354419, 0xbc144190ac144190bb9441909b94419, 0xab5641909b564190bb164190ab16419, 0xac164190ab964190bb564190b356419, 0xa3d841907b984190ab584190bc16419, 0x6b0e51906ace5190bbd84190abd8419, 0x7b8e5190834e51907b0e5190730e519, 0xac1451909b5451908354519083ce519, 0x7b985190bb585190ab1651909b16519, 0xb3547190ab5471909b547190a398519, 0x6b1671909c14719083d47190bb54719, 0x9c167190bb567190b3567190ab56719, 0x9b58719093587190b4167190ac16719, 0x6a9062109c1e7190bbd871907b98719, 0x82d062106ad0621062d062107290621, 0x835062107b106210731062106b10621, 0x9b5462108354621083d062107b90621, 0xab9462107b946210bb546210ab54621, 0x6b16621083d46210bb946210b394621, 0x83566210ab1662109b1662107316621, 0xbb966210b3966210b3566210ab56621, 0xabd86210a3d862109b5862109c16621, 0x7b948210bb548210ab548210b3dc621, 0xac14821083d48210bb948210b394821, 0xbb568210ab568210731682106b16821, 0x93d882107b988210bb588210ac16821, 0x829272907a9272906a927290b41e821, 0x6b12729072d272906ad2729062d2729, 0x83d272907b9272907b1272907312729, 0xbbd47290bb9472907b947290bb54729, 0xab1672909b1672906b167290bc14729, 0xb3967290bb567290b3567290ab56729, 0x9b587290bc167290ac167290bb96729, 0x83549290b3d872907b987290bb58729, 0xbb549290b3549290ab5492909b54929, 0xb3949290ab9492909b9492907b94929, 0xbbd49290abd4929083d49290bb94929, 0xab1692909b1692906b1692909c14929, 0xb3569290ab56929083569290b316929, 0xb4169290ac169290b3969290ab96929, 0x6a9283109b9892907b9892909b58929, 0x6ad2831062d28310829283107a92831, 0x731283106b12831082d2831072d2831, 0x8354831083d28310835283107b12831, 0xac1483107b948310bb5483109b54831, 0xab1683109b168310731683106b16831, 0xac168310bb568310ab5683108356831, 0x9c1e83109bd883107b988310b416831, 0xab5493109b54931083549310ac1e831, 0x9b9493107b949310bb549310b354931, 0xabd4931083d49310bb949310ab94931, 0x731693106b169310bc149310bbd4931, 0x83569310b3169310ab1693109b16931, 0xb3969310ab969310b3569310ab56931, 0xb4169310ac1693109c169310bb96931, 0x9c9a9310b3d893107b9893109b58931, 0x72d283906ad283906a928390b41e931, 0x7b128390731283906b12839082d2839, 0xab54839083d283907b9283908352839, 0xac14839083d483907b948390bb54839, 0xab568390ab1683909b1683906b16839, 0xbb588390ac168390ab968390bb56839, 0xb3dc83909bdc83909b9883907b98839, 0xbb549390ab5493909b549390bd1e839, 0xbc149390ac149390bb9493907b94939, 0xb3569390ab56939083569390bb16939, 0xab589390b4169390ac169390bb56939, 0xb3549410ab5494109b5494107b98939, 0x9c1494109b9494107b949410bb54941, 0xab569410ab1694109b169410ac14941, 0x7b989410ac169410bb569410b356941, 0x6b182000631820005b1820004b182, 0x6aa0200062a020005aa020004aa02, 0x6b282000632820005b2820004b282, 0x64b820005c382000543820004c382, 0x6990a0006190a0005990a0004990a, 0x6a10a0006210a0005a10a0004a10a, 0x6b18a0006318a0005b18a0004b18a, 0x5c192000541920004c19200064b8a, 0x52a120004aa1200042a1200064992, 0x5c212000542120004c2120006aa12, 0x542920004c2920006d21200064a12, 0x6d2920006529200064a920005c292, 0x4c32a0006d2a2000652a20005431a, 0x6d32a0006532a0005c32a0005432a, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x11c00000114000000f4000000e4, 0x17c000001640000014c00000134, 0x1d4000001c4000001ac00000194, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5d4000005bc000005a40000059c, 0x5fc000005f4000005ec000005e4, 0x794000007840000077c00000774, 0x7dc000007c4000007bc000007ac, 0x844000008240000080c000007f4, 0x88c0000087c0000086c00000854, 0x8ec000008d4000008bc000008a4, 0x99c000009940000091400000904, 0x9fc000009e4000009cc000009b4, 0xa6400000a4400000a2c00000a14, 0xadc00000ac400000aac00000a6c, 0xb3c00000b2400000b0c00000af4, 0xbbc00000bb400000b6400000b54, 0xbec00000bd400000bcc00000bc4, 0xc4c00000c3400000c1c00000c04, 0xc8c00000c8400000c7400000c64, 0xcfc00000ce400000cdc00000cd4, 0xdf400000de400000dd400000d0c, 0xe5c00000e3c00000e2400000e0c, 0xe9400000e8c00000e6c00000e64, 0x113c0000112c0000111400001104, 0x1194000011840000116c00001154, 0x11d4000011c4000011b40000119c, 0x1ddc00001dcc00001dc4000011dc, 0x1e0400001dfc00001df400001de4, 0x46e00001e2400001e1400001e0c]
private def sub_c_0_0 : List Nat := [0x2f45e8005a5b7800c0180000801ec397b16c2e4bf0416f5708005a5b7801c038000082dae0800008015155c0001696de00500a000020064576fc005a5b78018030000085eedf0000080d6de800b4b6f0020040016f2d2da5, 0xb92000969058997200000320a4140000325a4b400165142fd2e380000628450800006594b280000a46ee300000a706e2800008015075c40000140f01e001706a75beb7a5e8188b56ef70c0000316a2d4000030620c400003, 0x1ce19c300001c8edce00001403a5ab9a002e59518877300000400a544a8800008018a95cb0015380f5c4b8b71ae50162326f9c7b8f00000cdf1be00000c8c91900000c0b01600171e0d12db91222e4dca00001002a4b, 0xb9974400006042084000063847080000623974c0000400c842e90009aa466e6391b9e156e8b910000588c9be720e3ae85d10000182a8550000189a5cf00131ae6cc7b9c70ee7c8b723741c8800008018f15d000001c11dcf, 0xbaa2e050c11bac000030b8170000028cdbaa000021bfba2002e4dbd986e3ee1800008326de800a9d6f6df5bfb81706e15c371ee46e95d3385746e3c9a837750a641e722000018072985300000500e7aaea00004374c8cdd1, 0x9b7600000309a1340000409e13c000042cc5980000420c41800391a9c4b482dd633a67a314c2b9375e3f5d60000100324fbae002e25d28c51880000400c678cf000008014ce99d0004b5c8d4eb87722e25d2ba330e6ac87, 0x3b8000031082100000317d2fa000031682d0002a719d33c418b34192ca286315d8984136ecb701d03a6005d8000010030e91d2000020051d03a0000760f4eeeec8000080183d07a000010028760ec002e4dd7b7a13e3f370, 0x8200050dd2ba771c740e97df1880000520e41c000052ce59c0046288631e615c3886000018c718e001fa0e81d300221800a9c5a0be90883710cee5dab8d07a6a841042e4c2080000e1042080000a01cab5da00000c039dc, 0x71f7741fcc309a31db83d90ec10400005265774000041442880000400a786ee000b9710ee1dcc9842e01f84d18edcaed80000c0fc1f8000084bee180000846a21800bac105c8dd8a9d10cb3907834286313f61703a66ab8f, 0xb8b075c70006e0ddc835db00153aeb0e9148e42e59086e1762ecbf433b7640000403176000006148290003796e4422eb00016a0c6a717a1705f41fb7971e000018074508a000391a9d75aec0412cb76e0cddcba028a0d49a, 0x19c1d80054e09e1daec5c833a679dd84f001539c71dcbb375874ddb0ed762e399d33ceedc7000a9c0843d5db1443a074dbd914fda08a4533d712265d900000c03a4548a002a75d90421eaed8a21d03a5c73f682372ca8968, 0x4500c45ab8f71c4b4278210aa1ea2719e6ee3a074dbd823132e204100053096d4e09e339bc99e2d0421bbc1e1d0eedc337310813c0000500e2104200000e295dd800a9c1d874b7733a679ddc7e0a4338000050a414800006, 0x4580005c17d6f65f00002107e156620ce00000c0386d0da002a73782ca415b8951833772e80a27b2dc03d07a00001403a2c16e0001e084a9c13cbd03116ade01880000a0f01e00000a2dc4200000a5f0278007235382097a, 0x41210400391a9c104278840780c4268c7142339b997cbae8b0188000820c41e084a9c13c5bb910f41b4268ce2f8dc6ebcc26e7710b2bf509a00243cc2ba2dcc0022c988772e99c2916e4c9ab7100001c9a935001226621c2, 0x2a306df78b803c000028a30780000f02107f31e4d0b703c002a73d97200781e05221174c3b44f03c000b39078341d8005cf0ec155b9055000136ee5d00db73c2ab900da00244cba07e149ec86d00106643dc309a00001807, 0x7085216898e916e68528fcfe436852000014039a60da000038cf0a40001884137c4640b391a9c1b5228c70aa078e15d02d106628443b860fe6281e00001cbf03f0000c40b1197226f8368c70aa9142081ebb80f20cdcb, 0x2fc338d3000146b9cbf000146ba0be00019c1745c0cf00028c4c89c5ca338000a35cc2e000543a9b53aaed73b0f669c883103c0588c9be0825e9140b571e1542907a98f74c10b9014600122dcd26b2eaea5dc83907ae587a, 0x726001c3027934001c305a912001a03346f2e39c980070c119c7000146ded71b86000b957209a6f60018633927ade4000a35acdc8000a35a8b50000a35a6b4c003326666d9b8800660cb9979b765e000140476988240017c, 0x63ebcd76910bb2000b0234182d4d5e21a052c7d5f10dbb0002eb21a69ac7cc28c021abe2eb0005e04358fa1b398bf99b8c0bac0015f2f005372c000ce9352245c05d052d5a6280034c26965b93912c859cc9a052125c7350, 0x57cb05d6bb37798c5dfbc0bc10d90d63f764005df5e0d4c86a3363ecdce65e0000868e4b4d6788ceef800bb7766eb5d846886d9e31f392435785de000d359b9ccbb6002eb15f2c07f8e6b37bb0c61198bf6a6bb90d0fd, 0xb36e5b12618d2d1a1830937650c21b058d497db5658eb985d8461a350eaed9a5dc02855dde464ce004008000b797016d0c0cb6ef0006b2bf86bdd900057cb05d9618c4966dcb21ac7d0d21b5fc3f5770ab66e8d6ec5d8, 0x624b36e590d0100a6efac71381304c82c5b0d39799b6278c2d7696b1ac2aeef008000b340402943572d8930c1fa35d770d6156029a0b3558d77c005cb46977c532c604e119a92c600060d1a33bbbc11aef80038e5b58f00a, 0x17eb180033869c736ef00021a022ec1392be5810d1c9052cd4090d76827ece6ac667eb79903180b45ccc0b2d58c000e4b35052b1c4e099058b8171ad85e67eea758736cd049e26e616cb426012630048005d827257cb030c, 0xbbe868e482966a606f01fb3fcced6f01204e35d925de6585fc09000684c449e5e0000cd9a5dd908e734162c768435eef800bb03588680827257cb031b156b1aeca18436734163245984f2ef3412de5b599b2c2fe031a9314, 0x27977963341bac7242634b58e124090002c0ce19cb18bbf75aeb0006704e5a09c95e0d2dac96f21a60519a18436cb57db526483585d17f5f377c001fb39ad64e48295bcb1c4cac6000434045d827257cb00d658cb299b0bf, 0x4347259addf38cc90b632d302c61192356a4b18002e067e166ef8000bf7650c2fb6ad7582cae0bb20015e2cd14f758005d81b0020569392bf779a0dd63928c91add967686053afb58c000045d827257cb00125dc3f46c2ed, 0x5fe4f0e6b41010000045d827257cb0012578b487e8ad58c7ece6afe392cd6ecddebc0c6023a335bccec22ac7024001192356777800013c57617eefdd9001760b0012578360040ad1fa4349c95f58c4f185acc5da17c6b5d9, 0x43472414b08682d1d3605c6dc8257454eb0f5b2b6d6eadf5c2b88126cab18e30a75d2bbcb610a65abe0c0ac6000b82b92c60002b460de0464719a9012000580afdd8272020092be5e172ce4abc5a4cd47e82808ed306b2ed, 0x640be1609823706dc16308658b68e485b6975b4000081fabb0b0b38570361632f05fc8610dafb02429eb6910648428bfb0758c0016082cad89b09db4b5a4c6023d6d000d09b2b2c3025b58456c0003607eaec6082b59c2b8, 0x398495782fe6bcc81acabc1801744db374d8db9a135a246c6eb7308620d1c24b6508e605969b6ade4418d800660b604cd595cf562a7d57aa555aa9d6f0005bcb6b2dadc0019c0081fab1aedd6d63e8690dafe58c0015c185, 0xadcccd9605d6b28601635d5f6d596605a220b617290aa87536aed87a754ca9cd33a714d69b56c0001244db10682176b6365220605969b6648b6013d6c000af1611612dec42b8800bb6c7c6056dae000163338010ae10d21b, 0x4340a5669615d83f4602c269a4f59ca3230ed4990218636000042b858cc6ce4829620af0b0ac60000219c31bae0b1978571ad89b09d8d66b2bb816161598c6c002f0570d0ab63086975b82ed6c000d09782b81375b0b796d, 0x26d5c0002c6010494b0b0b5d835c6034dadc000042b8670b198dd6c1375b9661616188c824b136a009d0c3202204296c2c60000b026359672176b7000010b34929615d83f4602c269a4f59ca3230ed4990218ad8000042b8, 0x63e4417c2f33046e0dba18610b697cb583922fd35b4b6ca16eec00043486d7f5720015bab82cdae000163570616b30260616735c0000085700a4b093c618126b82184360b17db5863e344882c1ae00017f3531808c9b1313, 0x4f54140000858d5b86b93c5d8b180000857176014dcbae15b9635dbbb2302f0a1b6a612519b186a848eb700063e609a9a186b0bec68de1000ae014aecae4bf98f82c220b06ec800ae15b963008570af07eaec27976c60d72, 0x8c428b5ac8b4e002b856eb6969800506a0b6ceb8000a0b41ed656e00141c03804b5741c0050700c00ed550700001003d07b5341c0000300d41ed4507001696de507b4f41c005a5b7969a83800a0b6ca83000b4b41683507, 0x9a73055b0c581c08c0000400e6fe9891a14a3e20fcd323a2940000500c011072109956a400505a0d69510222a1154c0054fae766aa9558aa755eab54f00011d04b182776a000161ae40a57f21839a0b1862c1092441a8324, 0x3142138a2240745540a2529310115a2ab520600056ea0b6f2d300600a01283007ae66fe9891a03161d3ca6f2868827e51586ea091320716c8ad1517bb526eee10a50465a484c1f030002de5a600f5ba8aa82ae6de811857, 0xaf45538d084f250d104370ae002b7004b7969a835a5a0a49d1b02325e15e8aa71a109e510437046002b728144a526200570016f2b7023a2aa0512cf6046002d322640f2fc11800b4b69a835bcadc01802804b0f5ce9891a, 0x5049c5132079a015d5185700169682d6e00942137b04a63341510ee81436862bde97e4bc2b800466bcc85531a9f5655ed9a03008c11800a0d694020230ae4bc52d0844480e5f0230014153ca209da29400505b4b41ad35bc, 0x82849e4024b49f37452800b4b69a835bc0095ba82a335fcc1298aec0af4213d27144480e8a8a5990524978c9544a8df3c041b415c005a5a0d4168427a4073225f2a31dc30e020a50015ba82dbca0d69919afe5d89bca1d15, 0xa9f5655ed9aae75c8090230ae8390811a38084852823001696de5a6a0d5b802806009415198a5a109bca1d15828a09131bb39f05e4b12a1dd211ef24b49e30e6e8a50016f2b75a6a0d414028060089c501d1544a5260b9cf, 0x8583b800004392468e02128403b80000700b4190a1c123732cdd91482a3240000400d4168321023815c89927201118528c50000140300449693e770a500001c02c388765582b80000a018022fe392c22a9af35d842982531, 0x875349f0aad024002b7505b4d4186d0c37e6294c4c6814a0028300500c012650ee376784f148f1dc002835a5a0b5bade5a600c014039c99946ec8a2033fe3ba105085449be8aa828b2410b20572693189925a82b31cf511d, 0x3f67f8e68d8024d197f2f3392440b9b0861a42998324b50ba1692daae761ecd54f277565ad3655b0af56fa330b8ced9fd530462d915a2a2f60d6e10c5193329011144067fc2bd082a44d1378ee98d4540c13219aa09130a5, 0x59ab08858b60002985d33b14a002ef34e436de41184606ab35613242221700018008cb081a8006a48d18b3502c20a40c023000af1668ae030002835a500801a82d6eb78016d32c6010ae1822ecae54c4b093cb4eb355e5de, 0xb247ec532bd6365ad7db2043030c000121aeb185d54c57a5fd9021839abed8d8c30000486b8fd58c17013a18584c81a7173ad8170002c60242b06b8fd010ae02e0c014abed778b6434735a93202fe170002b85d2bed77829, 0xa67632a3580aed5869ad8da8f606bbd63a6d63aa4582af15929c58fa9360ebcd65a73642a5584af559ac8d4bb0b5eeb38c3bbcd390c586af82dabe8a6a74316b5d68b275aab4812001650530c5000b18090ac1ae30061b3b, 0xb96d39a9de10928cdaa318246314002bc58449488b1f186000560c066e2d8002ecae5764b0b1f59a440e6af30b8000042b80b8deecd012024000090d71fab1804543a9b53aaed73b0f622a257eae957a9958ba8b5febad60, 0x43648d7f85c00043d7cafa37208c000081f83ec929602c2c7da691117abe98b10f180bb409000010b180905c1fa2b05b0c366f72c119252c2c7d8b1820100015c029136cdc2e0c543086ce6afb61829811ae008c08c00029, 0x1860497715f0b83145e8c06103258b36963e44087b325f54d0669b81b4c32ef1c96a6861ac35c6443449b5382d94e69fd3ca7c0480031f69a6186d000a6d4d46680043486da98c900176d9bb0c152b258404918a00011b1f, 0x1dc06016046092b8d67ad0a9d576a7d5cab6600852fa6566042e000436860b08c55840b024ad01dc000889806483140021b430bb95c9602c211d6802c584444c0324186001b213b5dcc5cb085c0000207e0fb60d4c699533, 0x1dcc81acb5a052b24549c938ede5a1b42099781190605a05ada91105b009c77000430d485d2325dec30bf9cd656cb1a0b422da3b80021a436d646180002435c040d41f83ed835316c6d399c5de17a8610db796a41706195f, 0x1dc000040121a83f06b85c18030c771602c24f47c2186a42e9192ef6725fce6b2b5995c41605c00030d903591f0ce4e4ac96200a4b9ac21f0001191876a4b081391f052b3c7c0000240207e0fb5dc4ecafabc0b83006b8d4, 0x1f84688f9c6590c1c4c845584c2cb991a0003f1921b65842644e114616c40bf9c96a4d2c5e91a0007ecff2e0228000040fb1f8170b0aed046aec0913d2c04950c02c648b08858ee18ace4e696c616b20228f8000d49898bd, 0x5825ac2310a590468002bb62cc2c1609913812579ad85925ac54ae02340002e0080243507e0fb24a580b0abb5da08c7c2f3234de48dac20982644e316616b602496b592b80548f80006d8c3b4e62c17cc1ad86501648d800, 0xa4e4ac9238000040fb1f81707c2ee0460489d95f5783508d23546413160abb27830da921804ebfdac829592b3ce390a5b0180e4b43234000040fb1f81707c2ee04657d5e0121a84689e0c369cd8d9c2180582f592352, 0x34c3385c05d0b6d947c00062cd405d02c000af161111024000040fb1f80486a05c1f0af17715f27608c8d30c238d2d8e8bd23b7781600800030daca18648d48bf82c5820b00013c4dcaedb282c132270c0af35b0be8db11d, 0x6e4474b612f00028d6e91d00069997b713f85b569b311346d96a2cb6e443c880ce576b31c98ae5e9316e582c150bb88e00034c580b080824abc8090ce9342e15dacc5fa0a4160470923e19c91c39a0b0003566b23448e000, 0x2fe4d0f080070c114e000070d568df80029355cbd800147550b2000293548ab000293544a90001474c55b94900028ea81430004bca192f000d11a2b463f850c0032f25e338991342d64bc000a35aa4d0000a35b84c80032f, 0x3c4dc8db3313d46dd6a09a592438863183021299ab0a66e4e50100030060d9d1ea0006999792f286548ab164aab558bdd5837edc4670b8268268db2d4596e4c87910576b30572f493473414d5c60e7858bb5308e788001c0, 0x69cc2d9e05941c8d1b633f57cc606a80d6ca03400182094bc9aa02a41c000e61725e481c001802d8ce90180070c098f500034ccbdb891c4045c16a09a170b4d648ce218dc8f510e618c60ff181678ce8f091c00069997b71, 0x5a84d08e12f286548ab164aab558bdd5837ec258718121757166abc3d47f501af36408406cb4f2ac000a480d420000068ad01a000519fe3fa7304d2e640ebc80685e0bed05a126d2e0cb406800146e184d2c95cd76c2504b, 0x4400017e3551788480013d1aa444b01611f43495db586acd290c925380c9daab1621e2f176a100003f0b032124abf4dfb3915429d869bf0002f85db1337e0005f3166268c8bd80059aaf05516400069997b716e46d9989b7, 0x146b1963000a634caabd33aac336a8554aa4b18000cdb334dd5e8006d4dad192b9000526cc2b700028ecaa5a00028ec4a2b00052699a2a00052699226000d2d9a9c844a001092192468817533717872984a22000c75a5982, 0x626700a90002226fc9e8d51f8580b0a105debf581925444d2d8b31344a864f094366ec9daa8110220011322a45696ac5596b2eadd5cabd28654a9bac6ab0b21b8acf6d2700bf934286000d3047302b4d6780070d56564000, 0x1aa4f49ba106ac865aab2742461112b3737e000d30111f8581602f21340a892ac96aad3c250d527a4dd9bb56390548001a61f8580b097b022b017909a0544945c35569e0ac250d527a5499b8fa44a848088005feaec5e316, 0x10c3056b37466609aab1863e48d0800063ad2cc1b4f6185bda09fb67e1688a2de1366fc001a61f8580b09522226fd7e8fa420aed90b3915429d842c962011c4d1fe39ad942dddf6b2d38141c06a25480015222204492b4f, 0x57a0015ba3308ecdd651ca57a0018bb091807299bab70000207d8bd600cdc919ca158c452d000444021760fb600bb491a2b0003f07eaec444001acb1d696020dfb215e83f07e8d842030424b3769ab1c921cb098c2d09000, 0x36cb6163000600d6c6b2bd000db40434b63a848b01616348897a111306d3c9eb1f4569695c09b57a48d803556c02fc23b371582ad663481335bdbd90ba8753ac3ae9a654ea99d3919b4e10900057ac01aa8bf08ecdd650ab, 0x222b218fad3456b200022263e865800fb570b499b8c017ed8daa8495a6000561c8620b48000082c0585112f42228489eb4f57ab198431659071c2613b5a0b28142c8000c218b1c730ed0d9596f590000249835a0cac4c89c, 0x7220c40b11937c1040f17a4502d5c78550a41ea63dd3042e416300069ec308a1733f616995b3f2de45000099138b60db32b5aa60d8616f228d056a800610c58b784c6f2b5400212010c7d69a2b5a6001090082c0585112f4, 0x5a600190af41b03f5a6aed1822fd8c2d0000021112f458c6e0dcb2b58c000042225e8c69642126dab4d6aabb5a0b304d8ac228b198431618061c52a32bc0c8195b686c27ece2b52432c01b02bd1f63582d301014b95a4d4e, 0x13661c8a2d8598265630001f63595f09b412b61688995a2001772ed1fab70002da5aabb86b00a66ad04c1973618b540032b5aabb86b32c014cd4c1981630b680016f014c48050001fa3615db4f09860db1ad5000434dcb2b, 0x5b40019505a5b0b5c4dad70003617a1b6650168302d85aa0019591069ec85681b669cd8d9c124092c916b9c523cb4583ad300009c2334f5a2001a7b2130eb40002c84240216315f242b4169b1f5b46d96aadc1f6b455f363, 0x10c857a0fc1fa3616f320248c7da69b7182be58c0bf5bc0019091063e8649092464eae1a709b5bcca96c05a5bc0008517f628c4cc0ade000b190900865644169ad563e4849234e5ae6d88517f5e8c51898fc466ba5b10d2, 0x390b68002c65908496d2de014b7c050005be5bd8618330ed8d6f80066ad04c1973618b7c002da424b21632de3700219012463eb7d702ee1ac0299a983302c60050001fa36160b4f306131b1ae0000cb06b2ee5f23f56f800, 0x36eb796ab4f22818030000618450b7b41228000c1b6346a8c989b5223cb54002c6590020882de5be6d969ad75aab4c0000a2beb1964212010c857a0fc1fa3615c31f432491a72ff5b4c31aa8ad17ecdd6f00046a1259bb35, 0x10db5092c601457d69b206564903031f69a6e0dbaf464eccc7e0fd182ae1822c15f20a29889917eb91b5d5dae6e441881e02c464df0412f48a05ab8f0aa1483d4c7ba6085c800a000b1969b20248cac0515f5900209db2c, 0x10058889b863a078108d70463ed5f03169ec3135972650d00b60210006e18e9860923699bb353900c4001b8222bb98010f246afc6d02869eb64308230000797c0fb5dc08c108001f83f57c01e000c857a0611fab040b000, 0x2644e2d8132001a5b1d3061e80026b4dcca830000042028043215e89ad370611f83f59531f58eaec85161248bf90c9215feba411849176d842a800618d54568bf66e08c0000a010084881b9642bd0308fd5760840000a, 0x36c181a7ad00f42647e8d763eca90c9211a2c007dab85d21249b3160aa0001085536c2640400a0c0d3c8a2bb1b44f04c8000aa0200502136c181a787a5a086490a2b2784917fb541f62fc4e337228000909c8570cd42489c, 0x14c1e90c9216003ec4e2b866eb685fb54014001a7b0c4d6180b634067e7f4530000420286bb1f1fa0202a816132d3d358610c0b305b0ac6805b05330c2c042d8b2e94b41840007a242b499ba34180c584c80004202804055, 0x69e1848889c0aa000b013d456c7c4e000010d3c052bc59a0786c16f420cd430800014058888210aa000b022b5d8315920ee216084002bc59a078b798366a05800055014b046700a0000200505502c0847e8d763e184b0924, 0x3c451a78611b0c7d081b7696c9c14055000af1668ad02c30590b371b045000008578b347e01e15aae086b1f648361a7b21182600b633b14c000050080aac857a01e444360b010d63eb34908ad696cdd082340aa00004055, 0x4568897a1b91b40848d8260420015e2cd1822b59b8d8642b40b9b0b22800004161220af1668ad0463059b93c1b0c8568173670184000fc2c2021a78d863e4917f219046bfc11800146e18052e8010bcc130552c24915e0a6, 0x10bd088ae869e4f58f85566e2b1693106962a4fe1fd570cf823a1000002060316466d558b9230aa000050080aa18410b4f138af166a221b02b4afb375b8c605f821000020b009c4444457a09c000e18050550c20208a160, 0x222314088000bc9b16002118a00051b86014ba0040211fabd15e1112c05850807a13235c9eabd4320a15c21264009862b241dc42c1080070c6d88db2404c848002100143f55e161010bd06d0991320005180a1faaf0b0960, 0x1b2b01aa97b222c9ca900036e61195b372e25ec003136c24dca900017c5ed8b11f1848c95d8ce3d4bccc3ad018a4ddb08c5000b09908d518a000d31602c2044a90be62cc211a8c2464aeda934a6a04949ba19390c85adb37, 0x58e000151ca246b0188a2b158b180018569acdce4171620afc001a6170aed66047134365aaac00505ed10359424cdce597b000d358f982424000d302863abc02d8d56ca5ec001a627a580b0b16696548e00b8576b304d028, 0x3907f57faf1302c956aac23726d9952d50002f86cb395aa0005189a5cc0a815b545a6001c3059590000d31602c2c81acb4e57eb017909a096b1d9bac700028d731602c249564ab858c72054ac0056d65ad34e1a6b41800d5, 0x1b29ad7998562cc2d09171650d00b597b0004f4b01612a45ecf52c759036579ad75b2608c2b286165c4b5b402a40019bb622e270185ad9000b21602f20c0b542597f6c4b5c000ce2f8b4c1589a0548cda72b8592cdd640bc, 0xc2028000a3042b98052e8010aed660fd4202640c2f40f44f55e828132000b0161022314a934f5ae0440011f58ece45f3166268c96b80038c2a986ac7000584b001118a3f06a93d2a44950c2f269a5ed9034e30a5480034d, 0x444092f4935225c734a132000d30112c05841634f64244410ac05e4268152c96b6c002f0d30f47219ba35468c581080034c04416321222d3cb01610143507d8da6008ad6325a66ec591a821000028108992c2af07eac1, 0x22580b08081f62717a300222c7c2aac666e5480002127a044b0161132c7ca9125456bd12d21062cc4d190990004dc85b2a420000d313d2c05858fac024a2697a0b80563151aa3230ed899026b2a4000d309a170c596a8c5, 0x152591790112160a8159c8042264a90006a6d50c0899000e182284b62a084000110424f44c911024bd24d48924ad600880034c5484c82127a044b016163eb009289a0543157a0b86aac00e0210178c4c4c80034c2641093d, 0x543258034f1b2b18000ce2acbcda6af24b417d853386c67f936b394b400051b8604cba00409a056298b0161444ae17a11163ec909e90b69e3b8c025a000bcd6082b2ac000d332f6e2dc8db3312686dd6a09a2ac43164ab8, 0x58c3385c09a672d3c14ddb6a635ce6aba6164f16c80019c2e13705d69acdd12ad70003385c3630bace5a7dde58c000d337159e7849a33119c6ddb92d43002682525a58cce1a73630300ac8734d5e4ae06a25a0006982fb4d, 0x1f0000d33713c29696c9b66e4339c70f81702696a1b763a0a4143551f0000d31346626dd6a2d363e1782fb645b2000d31e16e2b3d2d1b66e4339c70b8134b50db98458cb5d9cb4f5b20a6eddcb576d2c6a110574968001a6, 0x216b504d2b8022c281084a5b2548001a665edc48e1e2404dc8db33136e5bd6a2cd13443885ab861e0448e00034c47197b712a43385c1341346d96a17136eb308810a574c1c7c1e11f6ce19edcb08e61190ad72380007c32f, 0x69a78512b3d59e3e000184182d54f100034c3385c09a268b508e32f2d6b30882ba2146d87e0fb5e83e24d02962ad405e8f80006988e32f2a43385c1341345ad6a2cb598440a900034c47197b716e46d8b6331268b34db90e, 0x5844488e00065e3e07c00034cdc48e1521f0dc8db16c6624d1669b721c42d6a09a592ae0088a9042bc81502b3902647c00034c5488e32f6e23385c1341346d8b5ad45985c0db910214ae87c5cb5e0c857a0280ba360f1315, 0x6a872d678005fc7a97db561a49680034f6427850100019c2b56690e03c6e4db187654549641e1000d399c1cb2e2c7ca9000268b097a4c5268001369b936cc7d95219435225802cd2383ec9d21062cbb174b131744d0002bc, 0x614af97801e0506d8c3b5b5eac2c6b0bb5fe7a8e5b525ae0007eabb19c5f1110fc66ed3456acd4044e912a5a4327856a1e100011d5f10e302c9d6a0004443f55d8ce66e2b56696069ad54f0b2159e8c9b131526e7840030b, 0x62ec2d6991a244bf8f51cd5f6ce4690d86b07840035569e4806c13a63e8808d0001faaec672223c2361a7b215ae4516681615a4e5850160003f460abb19cb348a0ad234c288a0003c236190b4f1faaec6717c4443f0b010e, 0x62ec58af914000c616e0bf5ae001110fd182785a78ad1b04e96bad963eb699f11a156bb48d0004443f45f9845dabc4902da000864e435566a8cd6c80069688119b1f67cd54e52d70003f55d8ce2f8888b00fc614b2c2504b, 0x630c316c8fc1fa88856abb2bec296584b6167ed6d1ea39ad55a79201b0beda00d2228001c330a096d382f859680b68002bc19c2e0bf2bb59826856173596bd0042d900028c8a2bc19cb9973abb598268248ac5960217a187, 0x15a12965914000058040fd5763396691415abcd659cd096c2c8a00002c3f55da221f8488f08ad6724e92d11a0003f55d8ce2f88887e0161824698634f15a3616b95f59612c2530b228d54fdaf3240d00f50d25f605800114, 0x1fa3f1822264544506695e5d2ae1898d2a7416c141436ae46a9c53925e001b035f4304680053425e450000fc1fa8895d8ce02d5c80411469ac286c0ad59ace4912fe3d4d497d8bb02c0000b0081faaec6717c18246966914, 0x50d4c9204663e4e423000648b608f046626118000cf4da0596cac22746e4b9a1062cb31899c0444001602ba26861087b372e05c5889e100033d3692f59ab009a13a57ec5897800580ae8881340003e0d30cf59a4e89a016, 0x3c28888e0fd15a08d6584600028dc3161014020230ce5d0af16686115abcc0f0262482982dabf69e08d369b76b0cb1358230003059bb521b02ed90aef300afc000a3014021732e758216c4d061220175a7b215a0d6c249b6, 0x5982d82a8003726d83031f66cd31b21ca30eb2d9b855138154001a608c16c4d0cf4da4707e8fc046bc1658ad59a4e89f15e2a4ba46906108e8499b34c394184003086265b8bfb2a0c2000d305b13433d36828412d318f12f, 0x6304bc23910592cac869e1000bb58c0bc25e0000880898a049669641aa18535dde6822b8fd9fe39abcc88185576cece00a6000b359fdd638cbf5ab21a0c2000d305b13433d3686102cb095e1b94204e82a847626c58e02bb, 0x17cafc539fb6823656c31025e57c97800220bcd609ea248bf56c000146b35860ce092b995f80014cbd06a8fc0232246926b59a591a0b3515c2f8f0a22576b04882220006988795f64eb24918285fad64f52220006999a811, 0x34c3385c09a0bab00050a6000044531b83724bd5e0ce9122e02eb2b6509b818b0c2e45b1a0031000355958d94d6b05940ce59a590b633f25e000530115e83551112f2c82a9862bf71cd84530004442997a0d51f80459ab3f, 0x5e0c74548bd274c202a80034c16c4d26d08c155602ba2680c5781b721ac78530474246099b3373941180030862c5b8c2b3714c000d30110622995e1641f83559aaf25802f84d02a170b241595f242c61ac8bc1b2bfc18800, 0x8c1544d13a5780586aac057443578028242c79a698414c000d309a66cd3014055580ae84e03121abc02a800580ae8188125e0bb0db8d9658270000165781558f9ca59627091ab70aa0015e2c20246e165855394d342a800, 0xaa11c5330862c2700b2c2578add08313380aed660b60aa0000b2bc584048dc2cb25e2a4e02ec4443015b80062a4dc85b626509b511000576b305612f0006982a8476102696009c050c78c233769a7204e00034c9b46785b, 0x3c08cb72cb1380015e01227cb2d961fc308cd95b80034cd3504a1217abc05300034c2684e30808ecd9a61ca596cdcb0923468c604e000138b355e1fd1fab2c1189c0005849f2cb6407f0e5b42138000d30460b626867a6d, 0x580ae886af0050485a631e69a6116c80034c2684e2ba2c20c566ad93fac2023a0966cd31781ca424270001a6134ae818ac066eadd961b7308bc1a60285b2000091614d6365a02d8bacadc001a61342718fb4d14cc215b8fd]
private def sub_c_0_1 : List Nat := [0x6c80ac2534d138000d304617033d368552745849f2c95702a59bacb09412db205500069966abc15a3f59b8235e6b2cf504a05612dac364590154001a619e9b44d05b08c1544e13a59aaf06aad915a3f56582308c000d309a, 0xa6f4e1358d936f4e5952fe21448575d3a58600051ac3138000230b819e9b42a89c274af06aabe5b8b79602ba21a154001a62ac0ac150d96b4b78002f236ecb1358d96b0bccf52dc0006985c2c95700c4b22ba27c57810b20, 0x18208d852de00028dc32cd238ba16e2ba134b9969af2372b78132fdbac2ed83b4a5c016590dde5b80002d1371a4af1700006a8d382fb4d468d4ce3b3c3f65c56d2de000441602f22480a9aa2dc0006989a02b054d7dad31e, 0x57c11572ad361c0009f0d8274c7db19825ca0007e8fc6142b59c8d869b5c8e53555c80005d8c15d4c2855ae30006988e134586bc9a6a1236e6142531e5b8d909026b6a6d60f52c3000c5c8e30959ac616e0fd5bcb70000ad, 0x46c24af3145c6b91872ea5ca2ac22acb5cc26971800612c5cb095e628b8c7e8fc5d4ba455b0a59626969abe5cad3c931225fcb940030e15ace49f0d21b0548bf985654c38000a370c5787e8231f8c3d658a7134ce5732b8, 0x5c6000d311c1fa2b57182366eb2c252c30003e0d304617033d368552383544e2b857c8989d22a59a45066ac31fa2b411b3759612825b4c5c6d91699204d6849a9b583d4154000a35d04707eae359ac616f2e3000e18518fd, 0x60e60490d3e6a1502a154160e0017bb2a1a4c68001b936ec9d870001f04d18c2dc30e70193b1436e031722f7018000d32e465417972ae4000d6dad26e5ca001642e069cb417200070cb81700002920300600034c12825adc, 0x580c7cab02b6404f86cabc5860007c1a60aa1185c0cf4da4706a89c570af9131382748a96691419ab0c9a2e366ed36ed9fd3fc0ac1535fa6f4e29c80c61cc68db10a64f4e8c0b076785fc0600034c4d0151b6214c9d75d3c, 0x44ccce9ca2a68b4e066b4600028eafb45000526b0333000526b0b3200028eb133000028d62b2f000698230b819e9b4db9b8584c1c6aab821aae81531b3d4bcd900d960e0017eb581a4c6c0032664e7a90dafd6b034983800, 0x48cafb5562c8cd838001f0030230b819e9b561b0757c0c46aaba584cbd5e22627c57915320042bac8a0cd3d40adaeb49a6eb0c000f86b0b21a3338690d24000da63ed3d9cdde2e47ed64340690001983321a4b8197d3a, 0xa0a9e5b8800add415383570003e11322a2286f850965ba2288b33f460e002831d03a00006731c5deb219c3644d8b5da435d68cb5c000ce69c86ce582b69ecdd6592460ec5d19b6362c58166ad7578060b9ac01aa6e17c2d7, 0x7c200282a744e8002d2d06b4d6f284271a2a9ea7d2b651340e852807bc002b727b7260015b0987aee44003860d41a80056e0d41a80056e3b0760005bca2ae3c00506b4c9c5bd800a0c9e9bd000b4b421b9000a0a8e91d000, 0x474dc9bd37b71f436849d87c2a8948d0c9fc9d20229a72748df08006e4dedc786aa12dea81b919f4f9d51526a28a2a020009f54094d3e70001185c3716e4dedc786a6f4d5c67a6d9f5281c8a56a0745286393512f793a525, 0x3b4002d3282504001c30640c8002828640c8002b75054df07c001fb6e4dedc7d0da13028ec2a25234327f404534e4e0a523808002075af82800282d6e81d6ba07000a0b5ba83dad81c002b7281814000fd84617033dabb71, 0x1414ba1740014193ba770014183406800169a832724e4000fd84617033e0241f0c8e3d4137b3b490a16438a033e5f3aa256cf068988387400136a6856b2de1c000a08f267e29e54740a89898858002d3242484002d31da, 0x7f4a8951a959f342e804384e6a7a8b5258811640056e881100002984f945220000a0a9cd398001f01185c26d66e12c5eb6919f3f1e0c380721e27cc8e1d4a44ba21c74d254ce86d172fe9fd00000e2e45c800a0b5b90e21c, 0x4e49de854960003e0d32c308c33d5e13a592ae0549612bcc3d6593e1709b59b84b670031901ea056d6197a26454450ee1fb094b086d33e3a0775aeb077c2c7cdc0bd6d2b5d89855874de9390684eedca8741f1bee3ced242, 0xa271f1bd9da4cedca7ccb10c8955e0d290fd304003860fc1f80056e3286500056e482904004be5050861680008c4e964a6d3b490a589318430b4a042100141ad314028000136b8fa1307d2b3729412de5f000a0c8ee5b800, 0x56d3054138f83f02a81d0c726a0144c14a4af84000f834c9b4060cf5784f9900461705856193a592ae054acb056c7e4b4fa5853f0daab556c57987b37096ce0fd84a1b4cf8f50bd6d2b5dac055a14a1d44d0c814904ca38f, 0x8b2002831d43a80028327585a002d306c0d8000d32c308c33d5e13a5703ecaf0b85840309f3202c2b2454acb0567a936b370962f5b4b5d692ba987b383f61286d33e6b0cbd1322a228154ee1d03bac1df0c5992d3ea16cfc, 0x523452863839fc20d4d2809f7499451790003e14138f83edca16d0996e9b58fb3744c8a88a4fa8b32f92b5d114459a6da00402fce0417916b338bc800a0c80500800a0d6990020000102a0fd14a18ad944bdea06e4e0a525, 0x51cf2e930537270528d383000e1829853000698230cf5784e964ac35703ec0613e640499801612bc2a5878b85969b59b84b6707ec252c20563699f1c73d4d745eb6965e1554106c71f07e050e36e50b4ea50da125e5510ea, 0x9fcad95aa8955344e80caea0020d1c2647832a2e82640014191c238000dc9b8a9aa3740548aa6a1d401472b2a4d020005053a4748001a608c2e067a6d71f07e0506a3b0dca8642d96e75286d09808a46ea4fea1d2954d074, 0x20a002d301502a002d3118230001bdb726e33f0230b80c890867a6d4c94326429aa3740548c3854c7ae8ecb378a9f029c14a347ac0056e4f89f00037ba053f95aaa9a034753f4c8000dc9b8cfc08c2e03241f19e9b604502, 0x706dedb93719f8748322423b43ec5eb696bad257531f370b5c933003d73e61c26856b750e1ce64004600acdf4712b257074796e2c299054c943147519106f05dc9663d60020fb713291d539d1aa3c9f1535004c8000a4905, 0x5969b59b84b6707ec252c2018c80158da67c7a9ac32f44c8a88a055706769211eb490a32571eb0006987c05508c33d5e13a592cbd1322a228b0d5c0a92c257987acb27c2e136b37096ce0063203d40adac1fb094b086d33e, 0x2bcc3d9b84b6707ec250da67c6e0f50bd6d2b5dac3130aadeced2426e507c3250b4e69928b2548f0620bb3a19ea0e532000adc5d8bb000a0b5b8c4188000921464ae4c8000d30cf578584af2c308c4e964ab8152c3c9f0b8, 0x2281185c0cf71f4260fc0a0d47622cb7279c95a5b9d4339281d65d1144598bb4db400806673f416a5d8001eb544991c7d0983f0b5b91eb0003e0d326d01833d5e13e6401185c1615864e964ab8152b2c15b1f58469551aa2, 0x19e9b610dd1bb85980aa564a93e68b2b54e74128cd0f338a5a933c55622367f015000abd5929f82940a92d0ba26a20ce00034c3e271a002300566db8b47046482c4c02a000a49192320007c28c9f471d36b1f3707ed1322a, 0x3f61286d33e5aed6189926600cbd1322a228154bc9eb9f54283a2872ecdedb93713a405660cfcba0ad55b289a0343046cc84fd4bc49bdb2f2002d327d11a000d30f808c2e1bdb720c907db8a42274b24ed2cba141d1464fa, 0x74c1f4004fc65e89915114bb97405137e1061e289bc2796ad95987d0d34b83480070c1a434800adc1a4348001f0699f0ac308c33d5e13a5703ecaf0b85840309f3202c2b2454acb0567a936b370962f5b4b5d692ba987b38, 0x5861189d2c95702a58793e170b2d36b37096ce0fd84a5840319002b1b4cf98f9b83d42f5b4ad7626cbd1322a228155f09796f49c83427792cdca8737183e37ce938f3b4909324ae09c1a5e0bfa0721e2ea48e78a5d0d62ad, 0xa1ea5a8037e53ea1693d2611aee4005019f2a6dbf00034cdc9b8cfc6fc20828d12962ad4f2cf90a200197a26454451e0b7e144df800383a2f6e5d60002f36e1c18002f36d93e800b4d5bab85b52f20007c1a619eaf0b095e, 0x772a84412a334b42dd0a7831143a3c29352a9528e522a0145846bcb4a254124cfd35d2b9e70ef2ca285f0c010a2000a4be17c2000df19d20f189f08002ca6fa273ce00105292d18538f2c0037b6e507db8a82a154493c50b, 0x8c2e067c2c8703bc001a61f033d5e13e08c2e0b0ac3274b255c0a95969b59b84b67057987b7b6e47483241f6e2155211fb094b08063200563699f1da5043ed7c87d4faeb18f9b83d42f5b4ad76b0d7597a264544506f851, 0x5864e964ab8152b2d36b37096ce0af30f6e47483241f6e21f53ebac1f6b08063200567a85eb696bad257531f3707ec6d04a5aecbd1322a228a84412a334b3e685ba13111e098b94280508779dc8570a073875144dc03a800, 0x1705856193a592ae054acb4dacdc25b382bcc3dbdb723a4dc42aa423f61296100c6400ac6d33e3b4a083ea7d7583ecf50bd6d2d75a4aea0eb3ea854213cb3e55aa85a0945a20524a462343a8001f069867abc27c1185c161, 0x94b099002b1b4cf8f535d65e899151140aaa09bd9da484dc9b8c1f0c8748288751cea84414f97823bee88a22cc541dd9c37ee144000072d25400037b6e4dc67e2829f54295aa89a0343046a7ea5039c001a619eaf09f046, 0x2a070dfc9690015ba82da5b4d418bca79a109c53d2705454253aa76b6d6e2882959fca7a9429cb7345c73800a29431430750006987c00c58611867abc274ae07daf90fa9f5d61612bcb2454b0f27c2e165a6d66e12d9c1fb, 0x1c6001c7c1f6e4dea7d4593a94265f1e535c000d338f83edc9bd0b80d50293ebac6400ad8f9b83d4d7550882a134443a8e75466967dbae31119cb4d0450cad6945025385a4000f844c8a88a29e4a740a543911ea70852168, 0x96ce0fd84a5840319002b1b4cf8f50bd6d2b5c7db2f0aabe43ea7d758145c7c1f3b0dc9bd4b73a85a67d45935c38e88a563cb2802880083edc9bd4fa56a3d5428e31c60020fb726f53ea2c86a81542a8c0e3540e167d898, 0x578584af2c308c4e964ab8152c3c9f0b85969b59b84b6707ec252c2018c80158da67ce3e0fb723a81565bb7a3b07a85eb695aecbd3ebac2d27952aca00fa0007c1a619eaf0b095e5861189d2c95702a58793e170b2d36b37, 0x65e899151148b295a5f292ba259983d109b6801008e39d062d238e3000e3e0fb7285b42a8c0f554115e339763160028318b2ec002d31971ea000d338f83edc9bd1fb4dacdc250da67c1185c04b6d21d0bb0e30003e0d30cf, 0x808a468a1dc9fcad8f5a80a0638c001a61f0e3e0fb720fb0b6868cf578584af2c308c4e964ab8152c3c9f0b85969b59b84b6707ec252c2018c80158da67c7502acb76f5028288fb24cc00e3b1f3707a85eb695aed61aeb13, 0x8141458f9b865e89915114a221f616d0d1c73ea81404522540ee5d494a7ad2e8f5500f51dacffa0621c3e80071f07db907d85b435bd40a19eaf09f0461705856193a592ae054acb4dacdc25b382bcc3d97a2645445071aa2, 0x8147a85eb695aecbd1322a2285a616d0980838d511dca04f9e8a50c3d6a0281d265145a4001a61f033d5e1612bcb0c2313a592ae054b0f27c2e165a6d66e12d9c1fb094b08063200563699f38f83edc8ea05596ede8ec06a, 0x6f52dc3e9699f516471d0985aa153ed0aa303d5501a04a8eba338362e93b01b00070c0d81b0001f069867abc2c257961846274b255c0a961e4f85c2cb4dacdc25b383f61296100c6400ac6d33e71f07db91d40ab2ddbd1d8, 0x4faeb03e9e54ab2c4718004faa0a855126f6dc9b8cf956aa16825168814929188d0fa000d30f80a233d6126d018af09f32008c2e0b0ac3274b255c0a95960ad8f9b83d4cdc258da0942f5b4ad76b05798985571f07c35372, 0x6981b282a254293685508c33d5e13a592b0d5c0a92c25798793e170b2d9b84b6707ec252c2018c80158da67c38d43c966f6dc8e90646e2cbd1322a2293f260ab556ca26e8501a182366427ea5ef1c49969000908ed282, 0x2d2002d3104208002831901c6000d30cf5784f8230b82c2b0c9d2c95702a565a6d66e12d9c15e61e0d9bdb723a4a087dac2018c80159ea17ada5aeb495d47ec250da67cd609330065e899151140aa38e4b16984205583815, 0x4c838d3bcfca1d2b89704e4710ac349182082c1f99698954067ca9a4a03821a481316642dfc47403158cb9989a91b92306900000c039983300007c0b52f4fd9fa19e32e000a4908320000a4dd331600136ab58709a0e1ce6, 0xa0140001a61f005467abc27c1185c1615864e964ab8152b2d36b37096ce0af30f06cdedb91d20c907db88554847ec252c2018c80158da67c769410511f67a85eb696bad257531f24cc0197a26454452e8dd0144599839eb, 0x65e899151141c69de870394c8695512952ca284df1dd7431803c5c478a2c01c80007859dfa8b0000698230b86e41920fb713709b59b84b44c8a88a0cf782208418390f12390e0b09eafe8285d4002f15489ac74c0e400386, 0x228154348393d6770eec3a072000d30f80d205467abc27c1185c1615864e964ab8152b2d36b37096ce0af30f06cdedb91d20c8dc42aa423f61296100c6400ac6d33e3b4a08288fb24cc00e3b1f3707a85eb695aed61aeb13, 0x758a84411a39f2e84719740d23bdca5d42010920ab8807a030001492a2400005062001a4001a602a33d5e13e08c2e0b0ac3274b255c0a95969b59b84b670579878366f6dc8e93715047ec252c2018c80158da67ccbd1322a, 0x66eb2d8c04a0180007c1a65860302a84617033d36ac265eaf11313a2c24f8af22a592ae1901141523ecf533761eb2c5e84a0960adb4b13670c7c6d35d5ae7ecdc33e692ba828836504deced2426e4dc60f8643a40541ca7d, 0x4851dc82000b4c65477800a0c9b13d23b8cc1540003907adc828800a0a6301e800a0c6381c80034ccdc0b04a096c5d85ad32be7ed8dada3d40d8002c05744340a80034c11867a6d0aab0c060d51faae011938274b3456ade, 0x318dedb90646e2ad55b28931cdfa6408d7534bc4999500146e80d2354c9f28018e000dedb90646e33f15aab65134068608d9909fa97893752630002421dea08cca8c4911d0b48004faeb0970004aa6842ab7283ee3d410ef, 0xa034329488d4fd4be801ad549468c60006f6dc83241f6e2630ca9eb56aad944d016fd44046ba95534be7f093318000d01aea36a39495103d60027e1a0a09498ce1ae000dedb937132a682825234f8654004fca08a6cd0000, 0x29241883000adc64cc980034c3e1368461aaaf8060165700545c0cf274b341b1fe61612da682b054701b12c86b576d9030e6346d9938512084ba4b4fa504dec77a422d3429b92876e2190c619e8ee95a7e3a456aad944850, 0x212000d338f83edca16cb71701a9641df0e8a1d44a8e798656509cf726a7e8d523a6014d31c6939e002de56ea0b696835154df4213d2a39f4a067fd0352cad9545109fca3684d26536ac29852750e73c00506b4c73cca800, 0x560a8e0362590d6aedb2061cc68db3270a2410974969f44e188b683fa2711322a228631c7c1f8141a8c9c596e495a16855a1a674cf106b7c5994951076873e8c19f9f6ad84c3b82120fca841c318000a490921200003909, 0x6c4b21ad5db640c398d1b664e1448212e92d3e9b409c44c8a88a41f8141a8c9c59726dc92b5030aaad84c106b7c599dc10907e5420e23b0005e6db9cf0006987c26d08c3555f00c02cae00a8b819e4e9668363fcc2c25b4d, 0x36cc9c28b5a2084ba4b4fa319050e7db9476e3d4137b2d3429b92876e219139d2935cacd5ad0111b4bd579ad11cea48200070c2384700034c3e0c64144da1186aabe0180595c01517033c9d2cd06c7f98584b69a0ac151c0, 0x9f8a8285d135108ec0038fa1307e16b7239e0003eb8fa134460fb726f53e942ab5a1546282440a49494c618c0016993f98c000698230d557c0300b2b802a2e1368cf274b341b1fe61612da682b380d896432005576d8731a, 0x4a0002d2d06b4d6f2b75084e34568c290a354813daae9fe944002826f61f68950a6e53e64b16950edc60fab54773f28227333943e9308d5634bd24aa84a0002874fe4ee9240018c92c73e7d2826f65a6853729f345a0fab5, 0x2e1b93be0c898c000b871ef3c35250000699368cf08c3555c13a59a2e00601657c0541b1fe61612eedb4d0540ace0362590c818731a36cc9dad1044a04100025071e73e84d1183f0293e8756e4631bd2769f544142a51, 0x380d896435a270c44f3ddb640c398d1b664e7f531b7b0732ddc7d09a2307e05075547285322531cf411298005473ed4f253a053fa37aa850b3fe929ad4a6001c7c1f8149f5d62a1a234243aaa39f6ad94350253ca7294264, 0x20833c230d55704e966a6d1700300b2be02a0d8ff30b096d341582a380d896435a270c44feb8f39f07c973723ce209bd2504a66553800034c0300b0461aaae15f0154faeb0412a119e4e966a6d1700d8ff30b096d341582a, 0x138899151144a6654e9a506f63bd214f94e2ad5345028f6a7036950a392c149a4d8f29340037b6e507d50cf99f941151a9e33944e814fe54aaa149cfda5423538800a0a74ce980034cde8ea86877c1a0005063aa754001a6, 0x61612da682b054701b12c86b44e1889fd4faeb0f3aa11041a129a4d32aa092824d0006987c00c02c1186aab857c0553ebac104a846793a59a9b45c0363fcc2c25b4d0560a8e0362590d689c3113cf76d9030e6346d9939fd, 0x54701b12c86b490aedb2061cc68db3271dea08821386227f44e2264544512692e67479c411810d0ef9aaa7132a3095aa685db1ec4e9506f92c0650ca0014184e89d000698678461aaae09d2cd4da2e00601657c0541b1fe, 0x6d02711322a228ad53447b3300fca848643a0c278bca4701d23a2530016981803000141ad321d43a002829ba374002831632c6000d30f808c2e13837b6e4191b8cf90180586aab857c055368cf274b341b1fe61612da682b, 0x622754ca96349a9414137b1de909b94f983e19129cfca089c551a9ea272ca81254130ad294baa3646c8000f834c33c230d55704e966a6d1700300b2be02a0d8ff30b096d341582a380d896435a270c44ea9953a176d9030e, 0x6346d993981674934e7a8236420d281b2000dec77a426e507e85cb24e61428b1995189223a250000698678461aaae09d2cd4da2e00601657c0541b1fd3fcc2ce004bbb6d341502b6c4b219030e6346d99398167474dad138, 0x56d896432061cc68db3276b44e17f0c26306059d0d25f6c45af89c44c8a88a16337474cd95d12cc7a628a53000698678461aaae09d2cd4da2e00601657c0541b1fe61612da682b054701b12c86b44e1889953fb76d9030e, 0x4a8ef80d8834a142cde2739c81428b1995189223a2480015b8de1bc0003e1645d12cc79cf4ba48a220cff8019c81412a000a0b5b8ff9ff0006987c0cf08c3555c13a59a9b45c00c02caf80a8363fa7f9859c009776da682a, 0xa3cf0d3f1eca0094c001a619e1186aab8274b35368b80180595f01506c7f4ff30b38012eedb4d0540adb12c8640c398d1b664ed689c2fe184c60c0b3a49a3497db116be2711322a22873d4137b1de909b941f0c894db883d, 0x17020d514fc49a9b46793a59a0d8ff30b09776da682a056701b12c8640c398d1b664ed689c3113faa09bdb7283f42e89a73514ada8616931cf9ceaa774a7439298005442e041b7b6e507e89cfca16a2a862730c81e148d1b, 0x6b4e3e0fc0a0d464db950c762dea5bc2d33b43548cfe8d6a692ed0056540e9328a4ba001514fc49a0300b0461aaae15f01517020d29b8f83f029b94fba18dea16ab6514f9e9339382948d2980034c0300b0461aaae15f015, 0x274b341b1fe61612da682abb60ace0362590c818736813889915114a3740548ab54d11e63da4c07e5424524c0006987c2a29f80300b0461aaae15f0151709b46793a59a0d8ff30b096d34159c06c4b219002abb6c398d1b6, 0x3e23dcf707e9e8001a601833c230d55704e966a6d1700595f01506c7f98584b69a0ad7f0c2054d7eed8d04d091a03cd40829180050643c878005007509f81045d8a67fc1000034c3e00601608c3555c2be02a9b45c0cf, 0x274b35368363fcc2c259c06d0d3490a485440adb12c86400aaedb0e6346d8feb276b44e17f0c26306059d25349a975bdb720c8e92df19d2a6e59210ef5053f1889d54ee45664a1e43a2c679a464f4ad5549fa790ea043086, 0x540adb12c8640c398d1b664ed689c1215fc3098c18167492129aa29f854d268d25f6d7db425d504dec77a422d2dc832396748674cf5be498a6924820552f9c8a886ba483e290200006987c0461700300b0d5570af80a8cf, 0xbb60a815b62590c818731a36cc9dad1385fc3098c1816743497d8516be2711322a22894c105d12cce9228813040001c301302600282813026000d30f819e1186aab8274b35368b80180595f01506c7f4ff30b38012eedb4d, 0x1700300b0d5570af80a8cf274b341b1fe61612da6921490a88103576e3452863724ec9d1bd37ba1ae3d48cfe53548dc9d03a4ca281000034c3e1368461700300b0d5570af80a8cf274b341b1fe61612da6921490a88fe9c0, 0x640c398d1b664ed689c1215fc3098c18167474d1d3571a4bec28b116beda04e2264544512b055b7c598d0ceb94267d07a7d4e90b68850d52467c0021da30eb0efa8c43d24c431bc233339078001f0418b341910c00136846, 0x52c6713e1f34c54425da473e6000103576e2dc9bd37b9f4e3e2c99f39f42688a7d4eca168825133e000d30f8040dc5b937a9f4dedc7c5919e1186aab8274b35368b80180595f01506c7f4ff30b38012eedb4d0540adb12c8, 0x35aea51d80034c67c100cf08c3555c13a59a9b45c00c02caf80a8363fa7f9859c009776da682a056d896432061cc68db3276b44e090afe184c60c0b3a6228ed3ec1492c73e7d2826f7429b94f93bf07d39ab5a1743e7e504, 0x4f742686d26524a6e801790006981027d92d3ea0a1f333e1186aabe0180595c0151709b46793a59a0d8ff30b096d34159c06c4b219002abb6c398d1b664e145ad37283e19139b8f5045a68528735cad55b50111b4bd5788e, 0x302ce8692fb0a2c45afb681388991511471f07e2cb724ad2de16855a1b6f8d0a929d740107a9b53148d078003e667c1027d92d3e91db7b85ae3e86c0a8b2a48bcd105168ec005bca0b694bcc0ea0d5ba8aa6fa116dad7a75, 0x39c7651417a893231051503f517d05000adc764ec800a0b5b8e71ce0006987c02092d3e91d9f333e33c230d55704e966a6d1700300b2be02a0d8fe9fe61670025ddb69a0a815b62590c818731a36cc9dad138242bf861318, 0x184c60c0b3a1a4bec28b116d02711322a22925a7d20f504dec77a42a14dc8efa8783e191052569f8ad55b1fa5134068608d3b33213f52f97024d33ba9a5a6b4cf8001f142a4b4fabb6d363bdbe2cd3d10eceb4712ae439bc, 0x590c80155db61cc68db3270a2d68101f347667dd6255342155b941f71ea0877a428ee080001a63e667c100cf08c3555c13a59a9b45c00c02caf80a8363fa7f9859c009776da682a056d896432061cc68db3276b44e090afe, 0x184bb44e8551069402a80034c3e05c3720c907db884b69a0ac151c06c4b21ad368138899151147b0df027074b832ae57c741980d082ba410c154001a608c3555f00c02cae00a8b84da33c9d2cd06c7f98584b69a0ace0362, 0x13f28628a33e0014428ea054428629053d47a822a6198000d326d08c3555f00c02cae00a8b819e4e9668363fcc2c25b4d0560a8e0362590d6aedb2061cc68db3274e0328b4a421deded411040a24e1889fd3a0654d9355, 0x6b4da287078068740643757ca4141a0001f11d0bd10590ee6ae09007d2740001a61f142c270348e921c82dbfb81704e83e9068000a4dcc3a0001c3014028002b70140280006650e33ea54d9500a4aa606600053ca56801b2, 0x6aa3080b0341c81d06e0c8068002830dc1b8000d30f8096701b12c8106d340d82b9c944e8582a02cd55a88c20280d03a28819000dfe3ec2123900000300e390018001f0dd5b7905190000d30f810612da682b054701b12c8, 0x36cc9d380ca2d2dedb941f6e33e5210ef504411240200a24e1889fd138899151140aa98c0d883a1744d28273a2c142721171987645033a302d54612ed068594509df7fc0d0001a6096701b12c8106d340d82b9c80a9a8814, 0x1dea08820200421449c3116beda04e2264544501a1e94a93f1a8ab54d09ea3da1d2120fe1e4f10aa0d00050524e154001a61f09b4230d557c0300b2b802a2e06793a59a0d8ff30b096d341582a380d896435abb6c818731a, 0x36cc9c779040a27f44e226454452ee1663d33f1d22b54d01e23dbc30daab5d40a00006987c0461709c1bdb720c907db8cf90180586aab857c055368cf274b341b1fe61612da682b054701b12c86b490aedb2061cc68db327, 0x1de921b44fc33ead5341d931c9e99d08d40c88d3f2273033640d80034c3e1382821940d13bd0e19e1186aab8274b35368b80180595f01506c7f98584b69a0ac151c06c4b21ad138622755bdb720c8dc67ca42bb6c818731a, 0x36a54d9500a4aa600d80034c1185c26d0180586aab857c0546793a59a0d8ff30b096701b12c84e0dedb941f2087f5a682b054d689c3110682803408303690aedb2061cc68db3271945a685a73a2c142722824a144db8cf9, 0x1187bceabc30d0001b941f71e6393f0340006988226d19e1186aab8274b345c00c02caf80a8363fcc2c25ddb69a0a8159c06c4b219030e6346d993b5a270c44fea70504dedb937183e328b48344ef4385006810742d39d16, 0x5424b8cfd0ca2702147083493495d229133a6788351e752e592e0560ab1a42a80070c1582b0001f0699b927383ee3c5c0645453f15092e59a7f41a19fa1944e0428e10692692ba4522a5157a6233c41a8db9611a1569546f, 0x71e3bd211690ab42e87883528e912499db7c5994d24c040000d337283ee3c5c0645453f15092e36cb34fea730d14002a98e53423524a91552ab8f8d1e7cea90ead2e786232951ad11cea42a8001f1401b92730c907d514fc, 0x83f02841a919f6924cfa9aa4ce4e0a523040000d30f820806d514fc5424b8060cf08c3555c13a59a9b45c01657c0541b1fe6160801084b69a0ace0362590c80155db61cc68db3270a2d689c3116d02711322a228dca0f864, 0x5424b9510206aedc6863724ec9d1bdd0d71ea4524d0e534a3a93523726080001a620806d5092e5441186aabe0180595c0151709b46793a59a0d8ff30b096d34159c06c4b219002abb6c398d1b664e1441037b85ae3d2ed0d, 0x6c8cacf505b270d755c34617abf42a80063e6e46d0ce2f8d60f535464a480142c938ecf8b91fb6800d80031f420314108200004100daa15444b8102824e4e3e0fc0a6e54328a42da1aa467f29a50140e9328a0360008201b, 0x8e299a6336394118001fd3f8d0c10000592ae05481b0009b4678461700300dac25784e964ab80620815d2cb15203000020370158259c04440800031618a1542b00019c5f185b4d63e36919982372dad8bb316900d96434e, 0x1a83690db2536c6e4c3912654325a730b4681659babb158314000a35cc268500a0000280db2c164a8610d9265fab30040ac596280002ef430c94dc9125eeaed66008158b2c5000063e368b93390d0000d300c03616c10308, 0x69c16450000146e18672e863abc0642ef43047d929b95ee0206a2cb63eca8549cc0b2315840ca5923140005b6b472823b361940018eaf036c42d92a18436bf4040d4596c7da68a92e42f462b08190001c331d2c04e975b39, 0xa70c1466d32a66280000fa1f8bac64000146c958eaf06bcc65741b6372cb85053a18aae9658fc1a8b158fd323994cd6e8cda6f4e29c8a000028dc309a5cc085a70590beca86280070cc94dc9b663abc1758a01a831410b2a, 0x69a1642c800146e1813ae8134b98e602a59a47c10b4e6a81642f8c9178bfc642c236c6e595059000e1851b5e23ec6413ae85e0c74502c25ac3f06a8c85d6aea9d09a5cc085a9b4e17c17d9c9c6bb62a9a204a6d6d969c8d3, 0xa74335afd37a714e42c80070c28c13ae81341647e0fd5fcae091059000e18518275d02697311f042d382faeb1f41650d12269ab24251c96a871d9f0bb468c4c2c80070c28d798275d02697311f042d382f8a06a6bf907337, 0x306c4c64a3220800165aba434488650cf224c809f0d763e368b93391c8001c30ac598c2c228c062a33c002f3224bb07d8a95feb24140ca000e185191f63209d742c25ac1655d2cb1f83f456afe608b7491532570ba699828, 0x543ed7889922e0005189a5ccd382fa1a244d346d2c9094725aa33e38e410000a370c1648f8275d0ae9658e41406e0871045e6bf8db112152aed883082e660c5eb3962a18022b4e08a000871b819e4499013e1aec7ce6339, 0x4e11566abc01aae9658ad01a001c30a304e115669c659caf17409a5ccb680680d000e18518275d047c2c845134b981090414045cdc0c55e46d8153261321140038614611413ae8134b988f82169c17c2c8a03704398fab8, 0x466d888233922eb505e0be6004100021a01ac701a8bb17cbec8b8002c04e88221a01ad58820005a82f17fb001b24100032264a7a8500001f86d81a90b64ac54f50bd6a01640038606a0d40021b01a86992b2236c11400386, 0x21c114670fc1f6c010c859140c888e1873d4121a984800045d9ba3362e57d658485a62e0be0ce090001859fe396afda7160208ae80b0ac25ebcc672c82e2b09951b622e000820b82fc2688200057e581a70ce5905f16982a]
private def sub_c_0_2 : List Nat := [0x19c5f05630b6208c8549fc22eae1a105b24e001640d76c445c001a603603054b0862011c5e9fe090120000d40b6d35a1b4c394120001a6018ae96584621c1a022b4f0908095f2f00b20a0230006b6c009c05b156b282c800, 0x34c2685c0ce59ad3d8c5db0945cc000ce2c83f19ab5917cb21a78612d2000242c002c3f56f05c000618b9337090000060462c2044889605d8b002405c66ed3d1a23562c1180000c090bb05630b620300fe9276721200012f, 0x680bcd64110576740000a3588604001a62d20c40889a1703396696459257c9c97317c12190ddb46a1296e33c15c7357997e0006987e031022bc96009a17033815acd2c8b24af9212d24e4b98be6a68d4615db5a0bccb4800, 0x170c85ad9b8372618142c1676c95a80c23de7bc0011e38ac2cf780034c5a4188112be4e4e83210906186d2cd624cdc671ca170d6c2d9d00002f8089d059a339c749a170d40149d00002f8b48aabb68d6ef33c15c7ecff1cd, 0x6a0bf50d202000cb5039b9658b21a03292d87cc001a60b6db996b1e3720a19632543086dac2fd59002560809000699842c908e16db29ef000698b48310222f8e83082c82a86738e170c4c2db433f87be4d0296a0740001a6, 0x578170230000b8ae9658ad0b80000605c69e5f8042c0370bc15f1c93a07bd6c85c0006982d9d00005a47e0310225f8c09d069ece4551ef21a57c9cb18bb6611198091707cc69a025f2bb48817e0003380c0fa6787019d1c6, 0x642b08f9acd6728195d0fc1fa306b934d08c000b08112c04957634d1848d18b206000338232c2018c86eda02574b00bf206570740f99b7308bc1a620a3e6000d30284140000aabe3a0b65030000102b565a02000338232cd, 0x5805f89cab841ebc105210610d6ce4a2300069904a100006e0dbb2d41e00166b3940cae96016102258088aec6423e892ae95fa47d0700002c3f07e8c12c25798a8bb5d27cd9091221c0790300024c4897f1f300033806046, 0x62c61c2300019c8ed5e2c208c9b0060d448e7f4b7acb5e0af80420a57a9200000c48cbc15f20a420d6d8412248e0000610e3dec20c1a46000ae960012484000230ce01883911a3b00088c0b0fd15a08d65a230009b0062ba, 0x6a0c219d1391b47299ba35678d4ce2a3b0002e0e800c010d6d05321686ce4b08112c0bb1662475e05b4c1b1616cb406bb2c16c000060ce08c9b11dac25789086a24848ece5a19fc5960209c96157abb0e38d75e05b4c1b2c, 0x6b68285b2cd57ee391d96d5e03507d8da5dc48c5b000018ce45b2cd71cafc5c1d0010d6d053216867f0b6a481b4cdc91a355dcd4c5f92462e5b4000b83a00300435b414d409cb13490b41962c11ae920003166a647924000, 0x58491c5300034c11c5334c394298000b83a0031a18ab040ce566abf5dce398433a2dad6d2420a1a8d417810c498b41962c11ae9340033c6a671526000686ce590b5b1b472924000053269a816d0002e0e800c686ce404321, 0x6764e4e2b1359847853000018ce4230b83a02d96592f040934af0a661094129b5071c0d56132248c2980012f4a69511911c678b0456253000e1968a54000ce98aa4c46a94c0020a244d6d2800001874010343672298248d4, 0x6b65bd780111a83ec6d2ee246120002cb14c1185c1d0018b012120f71c5b5909863721219db252727ed89acc23c1200002c934af05b00008c2e0e800c672d0c532ba5809090784971c5b590b5b30c6e50523b64ad40fe337, 0x49a000d30474980010535b0520b15e0b6000b2c230b83a00305b35b09082824000018b2c5b34f6421185c048306125782bc0221200000c5962d9a78486105809cabc66ee391ab3a498120002cb14c1185c1d001812004321, 0x2d8cec04800644d40c1a50000e381aabc6445bd2324d000030230b83a0b2c5b0480580215e2c030202424b8e6a00240000c17074107dcb010d952635049ab192833701261004800272c589e250000c88bfb2558286c5d2fd, 0x318a153b251a209540037b71f0283ac2d4fb07dbd2641cea8e824fb53d3fa812a850b3fe92b934a8000332a149a0027d459102689d10660006982404800141833048000298230b83a00316584816c02590b4f49ad4128234, 0x1f16f9340001f04188300070c1fc3f80056a25cda3b64c6000d306b0d6002d306b0d60012e38f39f4260fa7d6e46312a25d0014467cb7b4b8001b8b726f663e84a554ac001bdb8f81507c2437a85a9f49724da221d52a4fa, 0x52a9f0cd51039c000d30720e4001bdb721f69c47621340837e010ec001419022040013e45c37283ee3c35a826e27f9661fd3d2a8e85d134e74583fbb07a2419341ce3b32346602e28ae1ce700034c0b817000a0c0b817000, 0x59849192972170dedb94f983e98e821cea241f6852b492ca14ce26f4e6a228b5135407380038f50543e9308d5634bd24aa84de0005c1723fcb30923256f73e531d046e507d600235467394f50b4e63b09728c0e492692bad, 0x1403a1400e001c308f11e0012eb7b6e507d2e07554742c970ec56aa1a8829554d43a7ea7811b40a9429e47200282a3939c0012e0b82e47f96612464a958c62639f8630001ce71e73e84d1183e9f5b918c4a8630001fe, 0x9706fd12a14a146f8004b81d4b0abc6429592eb7b6e473a0fac02bebb87d8231a2c049235e54742e89a73472a1146072a1ca54d9500a214954319a11ea60763bca526bd334fd54a5628120428a37e703e200f7566f0df, 0x418399172a682174ae24639ac670a28001f05e8ce000a0d6986d8db0001f52eb7b6e507d2e50ba269cd3c0cca2c330002b59f8a8e85d135103b00025d6f6dca0fa5ca254283eab55689de7e5043389bd39a88a2d44d5007d, 0x40255400386032064001a60700e000149b8c8e400149bb4850005a61662cc0050ba1ea50d78000fa975bdb7283e970923256bc3ec11961578e39b30ec198555518ed7d53f2860db51cf8287945a04a769308d322ac693d00, 0xd6971af3082bebb9c733a6ccb00c610332c37c3e945a1c6bd39d162aaa54d9500a4aa606f80083e6bcb095f5dc08d5e04971cd41b34fca1825ccfa29a2655476bea1b62cdf014287b7021f214472561cdcd607006497405, 0x85a9f60525177544039958000698400800015b920155001698710e2001699041450007f4ff2cc2c2af05c34f092cf16812464ac84b92564ba37d410df0002e0ff2cc2c2af1909723fad3c24b3c5a049192a564badedb941f, 0x505435c7c1f6e49c8c62919fca6940526410001bdd0da12e3e0541f6f4a8948d0ca293f945280a066300038f83edca052c02bebb87db215790b52a92e31420150cfa8b2688ac28551a535f300318f032708412b00020fb72, 0x544a44c650ca1ca38a2800580584afaee1f608c68b01248d7990abc5049c8a28e271f07caa94b6e4120ac208480198c78e2000a09c7c0a4e5435044fa8b2a4a805105365e54728ba3148d4c240000e3cbcd26a46e4cbc800, 0xcc5168950a8b2a4a80510536a38bc86600107db937ba1b02950aa25224ba86249a1ca69475267270529194500107db937ba1a121bd40a31e19926945544a449750c4929d14d523a4ce4c330006f6e3e050486f542686866, 0x465855e38ea354b155aa49fea7d184fb2ba3ddf20af1b6fb4a44448768a057800a0c2bc578006e4de9af0fb9ff40e93aae45c3de7f2171e504c208078c735cac0f20003e0be9580004b94ca9ba5052c0041f6e4dee0550d, 0xa189f057800248c94b095f5dcb015e04983f029b906685a9553e92e1fe63cc52a1a2542a2ca8551a536882922962bd445039f6e4d4fd1aa59411520660009f60f9240465855e38e6cc3c9c9d1aa582bd5250415e0020541f, 0x5181ca8729135f3f54d0f7a1867ccd51375a3b4819917d4ef06d87b7c0e64a10ff001439c7b7b6e4dc45c06b2e47f8cb27e3b2eb6800f2552ab8f8bb67a62207b8001f0660790006f744a8528551aa3280a7d11a52e92528, 0x3a02d80b87129040c95bb729a5a9d9bd60a607cde44b02e001c301f03e0007c06d29a001b8bea1b62cdf014287b7021f4d6472520001a602e05c0038f6f6dc9b88b80d67f9661612bebb8b92c0046af057aa154454c974fc, 0x11414c0fcde8b88000f80070c228450001f05a8c50002925a8b500009e1d8b50001f0594ae8001f0414a10006f6dc9b886b75a40cc8bea77836c3dbe07325089580071ededb9273a3cdc67e28a1701ad661612bebb95e00c, 0x2ca75cbe9089f10785b9080011f8ce96720f2e8df44e8c475c005bfb813e0de0001f0668cd000378669141c39166680019a08201ce1cd59162dcde0008a131c1f99a000526e798f0015b8eb98c000e3dbdb726e22e035bb3, 0xa3d02292a295424b8a99ce0d657d770fb1a2c05af3506ccd1c0b92b284574c501f206645f5148732e2c6d8b34021ecc643d80ae42dfdd231e668840170003e08410800052484108000916e693537842026cbabb8420001dc, 0xa26a500b9961ee07c3894d76e05c0000c08c2e0e836e14c024ff2cc16cd6d909723fa5855e34f092c21c723b6844e46d33c46ad896812464acd86f8e2a154389b06671ededb93719f86bd45513528b00118ed6743fd48a73, 0x6e4dc67e017513449f3aa14ee4b80b80008c2e0530093fcb30061d016cc85a7b5b2e47f4b0abc092c219e2d071c8ed9b1391b48d5b134226cdb86f92464a3883338f6f6dc9b8cfc6743fce706b6a142a8729135e9cd4551e, 0x66cd091ab621be5c8711360cc3fdc7b7b6e4dc67e017a374055ad125430214892e49205c00046170298049fe598030e80b6642d3dad9723fa5855e049610cf16838e476cd89c8da46ad89a11366dc37c923251c4199c7b7b, 0x16c4e46d12464adb9ada3b66cd091ab621be5c8711360cc3fdc7b7b6e4dc435817102a88d1512a14ebd449963d69dddc81700011853009018c84fe9fe5985855e0b869e1258438e674cf1681d016c4e46d12464adb9ada3b, 0x440880038612a1c40038f6f6dc9b886b58008cb0abc102a88d1512a14ebccb51052546cd008d296a6d5b2a91cca1e89a49a5ea58ad0f3a42fc8a781f00011853009018c84fe9fe5985855e0b869e1258438e674cf1681d0, 0x35eab8f8a737a7478450170014a1c7b7b6e4dc6800b80d67f9662c00465855e1fd68f44a8549656c7e954a8741839a643d6a5e5687987111104a96bb2044708768f7724220000f82ce3dc000f812a3b40014920e25400386, 0x3e000230a60127f9661615780305c1d016c7f5b732169ed6cb904971cc219e350476ce89c95f5a08d59b3421b4d8977136248d79928df1c4199c7b7b0d6dc9b88ff02e07e7e50c32c76531d0111a9fa80528110a6924a91, 0x19c09d732fb052220000b866cd09260d72dacf16097f0cc000061ef6101240b80008c298049fe5982e0e800c2c2af00bc9a01007d60207278cb5a117001000051b8619cb9814ae7398d62edb1f0b45c91005b65a6119b170, 0x39807cb90681a891d5e49a02f72d921b60ccb04558d75dccb086017000730ff2cc3fa2e0e800c584cb414c9a03e351781b764805c86066156bb8931f311035c0f8001463397302969cd046a0885fc2e860352110001c30a3, 0x574b00bf20f308bc1a620a012000230b83a0030530093fa7f96600857405d90b4f6b68280fabc2bc91d230d41b47299b24c40694d91008000d3d660b8092e399e3505a08d529ac123cc806b9366c407c001fe3fa2e0e800c, 0x6984d009000030230b83a002004b3941c125c716d6b6829a80175740587e0fd182bf98a91e010000230b83a003004b3901083824b8e2dad6d053212fcbc0dc2c002c3f411817000020230b83a00311185c642cb5015db, 0x1a118000080122e0672cd018ce40fab857c439909220463e85dd725fc7a9a835246808c002eb5f647c118000100245c0ce01807d9cacd40c07c000080123f15c0fd02c03056ade614d3c0b9f36cac609c01f00069825017, 0xcc298c304a6d6d242f26d6ca1280030a6a4d34b91804dace45300034c0a81586864cc959009959070025b621100002f82b6401a0000091701182e350244869898662bcc582e00038012da90660007005d8c95fa170001ea, 0x176298001a65746d8dcaf75e40a815a1a18ab905000034cae8250a0372bdd7902a0563157200d6442982500034cc7191ac85c0265ad1875a012c2f339bb6298000a01106e1790a00006995d1b6110bc8dc32563a7a9ae2fd, 0x9f83388e88d4fca6a80249990a44d61af55c38d3b9d64e6e9a9288c0f14a9e088eba0f1c4600034c2304600056a5707b3ec18a002b714a174000d32d316c000d302a0540017b3291a62ac0000917055979af23d46197eb52, 0x9e000b40a4ba0709fb1be0831401f86d0a5002df8840790660d15109e0007c00318e286615c9baf2225d04f2d11f9fc9980060007c5c0b836f8470c9000526e508e0006983a074000a84970091714320538f6f6dc832357, 0x48a13df799031efda281980a4000a492d09e0007c5c5b8801d1c8c900730ae4dd79885f5fb3ce20b2e82684d0005242684d00070ae816809e916e69bc09a6f8b2c4e09a000b40a438413cb29988a010403c111097543b44f, 0x1699120760003e0cc2382ed1902900089efe2ea84d0003e2e2dc400e8e4290841d065c6484d11c00c2799e834fd8b28030003e11cdc40a42d4bd3f633c641fa3efb7a1b429000293720368001f08e403dc4b8a3240184d, 0x80000184d18e1483b0a4b9375e7484d000285b98a4001702dfcd58222d43b000109756618520003e001c111097541e4d59876fcbea4509efd8b2c1a2d440026c19bae63ee8dd02cc14a1987699b0f44704d0015b88b08e, 0x200018000f8006135140b52f5045fb0b0109754b417d3213180241d4282560f44d2a0914278067e0878294ca0ae00c0050522615c001490ae148000f833c0182947600c002d31920a4002d323f00c0000280600892d27cc6, 0x71efa07084d0003e8048b819cb346410b5ee5c0250a05de7a99005f590db08730323b43205357174e3e7e37b1c2dc8320c5a022353f08ca014a28950a92cad954a870e9322979f642c24de3bdb37c74401d0f1d23c1f43eb, 0x23e510ab95e69e8b510a328721d80029254542a892b556c1d1c7d0d83ea3281a7d296e4e8d52c5481d0002a2a24aa55b2b5525428048b819cdec57b72a02dfa0f88d29744d43874492a5a979f6a4224cf03db0e8002050ba, 0xec6c1ee3bd3843ca31840000698490760004b93e8080122e03541f018ce4610ce59a5798b138616da48eb93a3549155876a083d14f8039f67084c1f97b8f5c3e04013f271c00b9080000d3040080000d307c0f800282a79, 0x5902adb110e616da5818062a8a8875d12a14136882920e8101bdb729fadc4d0006001441491700100319c8c216c720048b83d4c802fac86d83396695e616475c7d0d83ea3142a0b6e452dbd0409ff40d572881307e67f527, 0xe8e3e0fb726f41d86f07c7be134005052881f0001a02f21d8002a26f6dc9b8c1f3d69dddc8740000200f80c6720245c0ce59a08c5f05c642128500a61f432085aef3d4c802f8da054d80610b65ee619852481a65798b138, 0x245c08c6f6dc83241f6e233944ab556d42a87501a266bd5488d53420cf42944e740292bc155e75a9552f12424c005029fca9c4900071e21289459118001c7c1f6e4de8a2a6485a210001545443ae8950a09aa3544a8e, 0xc1344980600024c4f8930013f28a35713e000048b819c231bdb726e307c32093a24a84970984ee75a871af51544c419e878224c005126e507c4abe751d3f6872911300015092e71ea0a85d0f5293fa8729a53aa3293095, 0xa09c7c1f6e50b53ec0a4e4ada81b935013fa92aa951b44052000504e3e0fb724e427c26a084c90b449800504e3d394fa8b21340000c6720200f8091703396682317c1719084a1402987d0c8216bdcc330a18457985b16, 0x5453e8118eb0100245c0ce59a0319c8be03e1719084a140298610c82bcc58aa28271f07db90fa216bbcf53200be368153605ee619852481a6b2055b6221cc0e16a7d1481007294e51afb820000544e3e0541f08144128840, 0x6f6dc5b907c0009714127271e73e84a5d83f0293e8756e439d3b4faa20a15288400000319c82317c0200f8091703396685c642128500a6184320af31600ca093938f83edc8499545443ac202401bc1f1ef80600001939093, 0x1920007021600701820803001416b713f18e000048b86e41903e0833d0ef841800174384628b0000a54d9500a4aa6052000a12dedb941f6e21f02025c56a3b04fd04a1ca78d7a73a2d4954c07d0001012e512a14a168487d, 0x6e507db887c0809705f05c054d80610b63900245c1ea19057985b166d23e981d0e35e9ce8b0a413e5707b0b033f44d4a0833ac278e8d027c6a746385718a00e7eaad42b40064d23192000af36945e56622a2816f26e6c1c2, 0xf82f82e02a6c03085b0c82bcc2d8b369a12dedb937183e1f46480313f41151a9ea174093c0030001f684b7b6e4dc43e0404b87207d3031905707b0b0198a8c41d0c3ac279475027c6a7463857a4c314018030001f684b7b, 0x546a7a85a730f140a7f0ec54aa5692cfd4f856478d101ca539f88780009703e2546e507c4faa3a169ce89809170191b884019c47471a783ace86870820f0a545212e78aa12ea52979220c3c00070c2504180034c20841000, 0x2bc42d8b30b5debdcf5186640c282fac8490369b63621564e06997000c9702007c006951b937183e9743c2b550c2c286510546a994ad0b9fb43846a8c4f14a28129e0060012e07c4a8dca0fb710122e0672cd21c27e821a5, 0xb80ac151cc6b6bfc69878000020048b8018bc8b932108c19aef05f590d602e0000100245c00c02e12c5b2f200c11aef05f590d6011800642d3cc300600007c040091703380633959a474118be0b8c84250a014c3e8610c8, 0xa7657a9eacdbacb7a9fb4f639779640230003e06681f000020048b819c0300f803046c28ff05c398c85a784a1401e0fe95657c308c1b3c0060000181f046c280605c398c84b934f1541e07d0be5ee80c3c0000100245c00c, 0x17033801abc0225815c023000020048b819c0300197e570af8b01392be4356697363e0ac15121046bf8440fa184b8d7b899bb66d993803000020048fc1388991511403e3f40b0b819c0317f1ea056d717d866a6f4e29cd3a, 0x1b4d35a7b3909611aef358590250000230100245c0ce006af16100c0944885034f1040a9790da00c20c2fb0a658170b83430b8000d305e1060003c003018c01ad8d31040000400917033801abc584ae15f10e0f000004009, 0x59200c4a0830be08185017096d90018000100242e2c90f008c5c0ce006b080602a1041150d16f1101299c91c30e3502b0030001e0118080122e067003578b088705c1a83ec4a02a08ac002e000046020048b819c00d6100c, 0x24444dc9b859aaf9958aa590184100000060245c0460cc021b1dde69cafc93055018080871b8036bc8100000062e18eb2b2442800d820000338be30a5968cc2f05f6c80300000917017d64358010000060080122e01185c, 0x57ccac5f1716720318d80800000d9c3630122e0dba12106031961710aa00001809170338102c2014bc81184a00008d5c2be21a08c000030142e0670112c8b359aac90c22f8afac83c2d045702300000c048b819c080052f2, 0x34c3902a80000602165aba19c118102c8650d61a526e094b081a9726720800020241c1280000319cb2d5d32b3725c561338404058e018559a5798a82000000c048b819c0816104a08c19804363bbcce1a72bf24c05979055, 0x1f4158002f26480290c00d09400001808596ae80f1b836e5b99aa12040b097d4c51ac83c0f0004043619cabf40c08000003010b2d5d31d0402e0978290aa8080f04a59a5c49f0d8670d34c281e000b095e15e0aa4982a800, 0xf0f466d01d03a002831bb0f00014107c15e1980028c0e4665d685e0003e00780f0003f05491c0b8c54af10a618179a7af40ba5c9a08600b8001c31cc04ed482f0001522f59ab3c1a81756818563ece4e605c000c0983305, 0x7442200000319cce4ff1326832685c0296acdc60f9ce71ea09bd86b1de178970664aea84f381d8d127d2e26832a25d5aced76c8703c08292a220000f82a0208000f807e1e00000319c2e1c786b6f60a52baa13cea8e4f995, 0x838074000f8212250000036727f9a0c9a19c2e014b5611027c4a2a21ce9702025d4a81ac77b720bd07ce712e03a220000ce1701f03308171f07db937a0910b5d112e342250000ce170221b937a6f61221692e4c81f0401a1, 0x39d07db88b80d635c6b0568d032d2c519a26004cfa8a0a0765ffb827562d4508b209d20c4f00034c138270001041e04a1064d02720e0780003e0b309c00169896099000338990b803a95cf389f8d025c8326876c2503c082, 0xa32926812734f14585201d0004ba84b7b6e507c670b80d61f42025c5961259c9fe264931b5b6557425ddb0f2128209cf9401321e04f1e954746539d160feeade886332ae284a00034c18c31800a0c18c3180025d425bdb72, 0x6892681500522938ea9f1948278003726e2a8a7e41f71ea094d40831d4304a000006b2c670b8092931b2b6b5743597d3393fcd046bac125e1704449a052d592e040a121f5bd86b1dedc9b8c1f39c0749709413f41151a9e, 0x1700a5ab008596ce4ff341410a884f8846f6dc8e73710d60782531f57435d609b626427a341064d02703c4ed76c87012c5e2302820b825001698de8a000000d042a213e211bdb726e25155092e3fcd052c50ba269cccf894, 0x67a2229e53ea7eba80eaa15448209709f28a211bd8ef6e4dc4e702556aada80d1353496124c685226bd5489e14c9a139d008db3b68f0910a60b5d281d000e181682d0014141682d0003e0cf0a60003e0ce89e00000e4d0ce, 0xa1944dbd86b1de766808257ac2349707150f4a697d2d52e0b400080342ebc128000060216581e63e3385c049498d95b584a574ce4ff3411aeb04db0d65f41464d12f052d589b35d2641591322a03f4e29cd3a5f8bec2e00f, 0x15b81782f00142a8907c3fc3385c1fa5120b4408ab1de2bc16800a2542944ab656a1f1bd86b6e5405bf3af6e27384694ba0029a4b2875531c297cfe4ca2bc0038fa1b029495101560028950a512ad95a87c19c2e22c88c, 0x1698ed8af0001f1659fe19c2e01689f1020bdb941f71e3bc5782d00027e855120f84c85c37b0d61d1b93af04b029ab9d91384b8d05047a2a1d4fa6f4f89ce918af000de8243a220c9a1ca9407390fc1782f000e181782f, 0x1ae4d9132c14546d80fafaa701469cd3aa78bed7e2eaa7c1705e90ca7e03d9e88803a1f016a824e42bc49a40156205b88653a69d1d1106138685cabc025c2c0a02a0855460ef80f001418a08b0000e183286500141432865, 0x21633d7600f000338b68b803a0000181e0940216580f3face4c1a3406ab09a949a01e0000181e09403d612bc21c60c85b0d6725b0078000060782531f010b2d5d0ce9342e097b5d49812414b396cadadab1fe1acd0499056, 0x5a2bc2038f12707e0506a344a89b94fa0900e5d108025d0b52050d474a483bbd4ba83ddd3aa53e12da3625b0a2002d324305a0007c00e01c0007c0100200000181e09402165aba01ed2d9a9c9152ce41a81d584af02a90e, 0x5134bde3cc83ec1940037283ee3db888025ca1d461fe0e8ad55b289a02dfa8808d0f6aa697bc79fc7d82e000006dec2438fa1b028351d85241de56bd41337507bc2a74e15552c310ac000a494c0aa00001a6e6827f941272, 0x1414b106500141ad31890ac00165aba03615817b7283e191c7ba292cee417800a154483e1fe1004ba4b28c3be9282b3726e307c321d271e1ac7785c0cb3f680a920eea95e2bb21ee1580008025ca1cff1a011aa6c3dab6, 0xa181ac77a4104b1f0970f23661e1252878e54a5d785004a00001acb36cae88701b4dcd04ff3350200399f1c06c8146855120f842d869a205e158329740721a5b941f0c8e3c35baf04a0dc974964945d82e4364824c63902f, 0x720e40037b6e507db89b64dca44d7cfd4e69fa8f50055c980d3c7a0720015109f108dedb941f5424ba872494ee2504aa7305e00001acb36cae88701b4dcd04ff3350200399f1c06c81443e512a140bc4fc594d4ad94488c, 0x4544500fd37a18262042774926bd3999f41b44cf401c0fd23a07a1c16b25e678a00ca0015109f108dedb941f6e2a84970085967f80f2b556d40689a9a3d0926471af55287139d000694324ba8941a2822c4cf33817000241, 0x4544515d0a94dcd04ff335640861ae81fa6e0400733e380d907dafc414d58288bd542a887512e13e211bd86b1dedc82f37183e190e902f35e0e4cfd133d0f041b85c0ca170002a213e211bdb7283edc55092e3fc861aea26, 0xce7b7b972222194201602200000339ededb93710d3438efa4a1987a25c88886508058069000526e18880001920fb713fc6bd39d160caa8cf407e7821a40051635f44c6619f14819400003010b2c0f31f98a128db226, 0x2ba77dd68a40e027ddb1b40e0000019cf6f6dca0f9af4e6dc51c24a93e290283c115e00001a26454451b6ddcba027183c78bae93a5d4a34702640000339ededb941f682db6872493be928445dcba0270f44784a57265d098, 0xa0c4a044000a0d6991b87000000d1322a228145373413fcdb4e7b7b0d63bdb905e6e307c321d20d29044c1af4e7458382a33d01f9e086900000ce7b7b6e507d1322a228260d7a73a2c1f4323714b8d04ff36da2626457888, 0x3294252e8751ce03c0000325c95d3ea5c6822612a3726e307ce925d93e1c04c8884e30815aa8620d40a3c29c547492940754f822000506478264000036834268b37b6e4dc60f8643a527c3808884041a3c2a30fcf044c000, 0x4dcb09959b60200000181e094c7c042cb57403e62a6e584cbd5e1b621c89885b200368a90c12622807dae92f19f4de9c2eca723ec548eea74be576b35682c34e00105f80385e9fe414cf9b235604a1712e06925c79c440ef, 0x140206749a5fa3e95dac1268040000085740798f80f4043601033941c075c700f00000c0f04a63e02165aba01ec7408046584338148b801e000019b665635d60af808cb205485c67ece4b6046000c71a51800b800001cc5, 0x5fb4de9c0a7a734ea9dd3da7ec70232c821b779a09c0154d4ab6820000ca195ac808c0000181e01e0287d0ae5fa7a8e3320278b2185b343800800000301e0280401d2684f1902c14303e97e81e000aed660ae03a0000180f, 0x67e700551c9616bf85701000000eef359380614e4b3b6827f8578000060200780a3028991511403eb01aeafda6f4e053d39a754ee9ed3f638b22ef1c030ad484c0000060780400f0146051322a22807d600205e6860e6b5d, 0x484838e4b3546808d2621203a4d0b0ac16561858c0fa26c57d7eac75d20b0000ce0522e0100000060200780a5800412102c19c2e014b1d69683d26049276c60080000060200780a5800410701e0404d04c1ea38c2bd64334, 0x1e028084c54849b935b1b67e71816000006028b0020040000b09255d83e974afd23e0800000301003c052c0020d3510020484838e4b354240b04c2c86b0cfce301000000d95dde30a26000003020d340400f014b0110020, 0x1e0c40400a484081668981b20b12d1c90580000181098a03c18808014908102cd130b02ef1c015e725103596a48604c000006cd5a09823fc7ed9d8af00000d8e80801e029601c9059779a08983807f8fdb3b13000001808, 0x57aae960242278018b938e598cecfd8100002e00480803a03d90b4f1b44f15d2cb15a03c0001d170025370d963eb049a11015ab2c078000060200780a02131418a42040b341601e03ac6c9a218582c806c80800000c084c5, 0x590338042f45780402fa6e484d3c050d70f4171659ea03cbcc871b6650078001a61940780000301eb218f9723726e1a00462d80400000301003d7a0104dc9ad8f972370d019416c01e0000180801ebd05c00969e3683d20a, 0x15a7f4ff33567ec2d090a7220ca17590a01e000019854409b9640ce6807ed8591027cb2c048175c6d519e92038eb241600000607807ac8010c85a78100be0816580a5806e4dc0462d86019a0100002b4b92c00400000180f, 0x440079b1b3869c8491a2333f67a995b6a6aad01ae9b94140b17a2be5fa3f00f0001f0d1816000006d358f8ce01e04025985596c80050123d4c6c0f0000067f4ff3410200000180f5900780826e1b2c7da6b583d4bccc282c, 0x1e040041b95e82b8061ea69c700c2b3b0180000181e0106e57a0d801e0417e8d2668cfdab31c3802bc553630184f4880b05d8af88680c00069ad40b00000d45d8af000b2d8501710612db209800000c6700f0200218fb4d, 0x4d4ada2ca89336dca864616e20f5208418a339cff8bb00028d6d8b200000d103596a47a85780057cae08680c00000c0f00f020db40400c656c80dc1b73d4bd193b2c15c36041af95fab2cc08150160c55c35641402c001fb, 0x35c7ad3e273a463200008025cdedb93715046e55aab6a02df84687ba014bdd4aa9362924640001004b943b7b6e4dc4dc89f56aad944d01a182343da7e9914bdd49b118a0003e3203737444e1e63ca27c2692e11944a8537b, 0x3d4c80dc8101300c4060091644f46707c176321c7c1f8141a8c9b726f4120ea4fa77f1644012e85b435490777683b47bb9e71031c648000f8024672826f61aced066a25429b93d06e307c3203d1004ba4b28718a320d0504, 0x6e2828f5320372c9d9c0ce1c0e900d4513fe3841d0e21c916e252411c4002d31781c8002424d14823880050ba272c8cfa411c2000831a485d2c86f8e00015b8950df00032d5109f126230690004b8e3e84c1f4a8dc865800]
private def sub_c_0_3 : List Nat := [0xb83702dfdbe7ee10403dc79aa62ce141b0da13eeba2c00e001b8c37162879eec420aa398002a212627c4237b6e4191b8aa125c6e50536019c691d201a075144ff85786e8750f49199a6f87280054424c4f8846f6dc83241f, 0x13e4c2dedd7b9239685d1385c3e5450c711c37dcb0e60356fee000700a874294ee07e62d1c004083714368040001c11c4ac0da0007c3ce0820007c19007e00002cc090a704028001f001c0380044c8aa9a0cda6e2e41fa28, 0xa4000ed06b504024eea8c0e4f34208000fc14070807000e908339671831c02800006349bdb720c907db89ea6404401880c414d689db116827699c1c027a3395e0c2160d858c00a0126051322a03ed829bb6d542a887112e, 0x13e7e0028070a49f4975164ae68c1c0754832c2422451c91ca5595d0e4000018106822601880c2204ed888d2082dedb906483edc4ed06b5046e4048b219cdb403d164e7464d7d0f3494383ca4a336f4a3e8f7b931fdd41ee, 0x3d4c8088031018829ad13b622d04ed3383804f4672bc1842c1b0b18372c9d87009164010392a34b23825946517201000505adc8d85c8000069706937b6e41920fb710202608813b622d04ed0310181acdc8091644f46736d, 0x220bb1a0a0a6c06e593b0e5ead689db111842c1b08c91a4dedb903d008270c08a2ba307db89da0d6a08f32a34b27912e3fba1744e328b14e61c04cd169c8104ff92e4e27e15abd504810e660cd00000c6937b6e507c08098, 0xa027e07300054424c4f8840d6025488777a4210000036e507e328709c91281d0e497e394002571c24b871000baf7265d4a34703840000301e0400f0980620297900c0122c80400b67070057b5219c4f55e33b14eba4f5320, 0x372c9db00093022c9a0b6d5d2bb061318160d84648d2504deced3726e307c3203d009746ee5d0138c1c6689f8a2e90ff85737438872aa1108398974fd31e1054d07b05ef09e31af1329ce51d1e0a6010004237128503dc27, 0x3b479497041ba17705d88405f3f4d7a9a0f69cde13c6a3c2653b8890a749651cb419a3340056e47c334003861122240000301e0400f098014bc805b38380d48f53202200c4060af414d689db1119c4f55e33b14e021872f5, 0x62815c7318f10944a8549618a2100037b6e41920f809165742ee08405f3f4d7a9a0f651d39bc278d4784c8899470bc9988400000da09e612627c4637b6e4190f53203720404c0310180245909c19c0f5b8ba483e4409db11, 0xe0a8e720e200000eee5d0144271fd89d189196ebdc994633400506188310000030202601880c0122c84e5d0bb9744f53202204ed889b9670701a08ce6da798f289f1264b8460416f6769b93710c80f628ba4374335b0a4c, 0x6db746ee5d0144271838844b81003e0d26f61aced3726e307c1ebfb19abb4610b163038a28aa34b279285d1388c9cc4cd160824b9389f856af5412043998210000030f8349bdb720c907db89ea19cdb4ff9ba1c439632ba4, 0x4712ca559a42ba7763e8cb000dc939b7113e67d59834b62ea62a0e60440880040eb603980000300803c0801e1300297900b670701a91ea6404401880c15e829ad13b6223389eabc67629c0430e5ea6e593b6001260459341, 0x164028c0a2645407e9bb3819cdb4531064d0690d1878a1744c972730821f68b0224b232c730e83867e22a822000f560e0431d00007c0e61cc000848e61cf120730002924d4738002937387300000632dbdb7283ed04ed070, 0x6e507da09da670db6594b01960e94e8e725d0714e043a5e3a8001a612c258001498863a4000030f8349bdb7283ea8d2ccb28ca1c03c0000061f06937b6e41920fb71020260f53202204ed88b413b40c40606b080970dc809, 0x1a4dedb90646e20404c110276c45a09da062030358404b86e4048b219cdb43c09f8a2e90fc2b5ba43a6e23d512c1b632dd7b9337436800006d043e0d23b4db44cd021d495eebdc925c8e036ce937c1b4000030e01f06937b, 0x8294680c8000061004c110276c45a087c1a47692e2b57aa2c99c36d56610c7452993a3992b8ea1cc00001a5c13ead43e0d26f6dc8321b96e2339d241f1304409db1167144c008434af276328ea1e00007c1681d60000187c, 0x1304f55e338380cec538315ea7a99007c1a4dedb903d0c8dc48813b622d04ed00c0d61012e1b90122c80518144c8a80fd370441e03689f8a2e92ea5c51eead6e90e9032f5629c5212ca98f60eb2b13f4468f007439a979ad, 0x6f719475099a04108000034b80404c0310181003e0d20d64409db116827686713d578ce0e033b14ebd5bdb7207a1e04fab50127e1ea8960c86e5b8ba425c104290226c34305804244f26011000a534594182200000c67010, 0x6a47a99011015e829ad13b622d04ed00861c2106713d578cec53af56f6dc81e87813ead4049f87aa25812064372dc5d236064e064ff8b20fc0e8112578ca108380cb1d32127127d1ca3428b35581a1d45a02200000c3e0d2, 0x83edc48835a276c45a09da0d61012e084372c9c0487813ee90fc2b57aa08a85d1333e10e4c0244ae4b82936116089c110000061f06937b6e507e594650e0090000034b803c0801e1300c4052f20181003e0d20d602d9c1c0, 0x43e0e8ee48783213c0c8001d12787383a0009a0830a613c2c92cdd7b9227e349f84703a23f0552ba6704302400000c6701e01e0404c13d5780297900b6707019d8a706203057a0a010d48f532061cbd43e0d26f6dc81e864, 0x200784c00a5e402d9c1c06a47a99011006203057a0a6b44ed888ce27aaf19d8a7010c397a9b964e0245918144c8a80fb60a6ed05b6a5c0801f06937b0d6769b941f07a064dd02220c9a0d21a3a1744c970410fa09065c80, 0x14e0c57a9b9018024592826f6768643722a6a855137183e1901e92e13ee9285d1385c10559a7333ead81789406863948d02a5d400a387ba3c265552607527b2350eb35a3b61a83a0015b8810240014fa9e02200000c4200f, 0x27aaf0538315ea6e4060091640e9c78d283f028350426e53eca68ed1eede8241d484ae227d08756cee027800372024670c871f07e0506a326dc9bd0483a93e9dfc591004ba16d0d5241ddda04200000c8813b6223389eabc, 0x4409db1119c4f55e0a70620310530e5ea6e4120c711c13c292826f6321b92a1544dc43203d25ce902081a05f16d48cfd28e9f83db980da000048b271e34a0f8426e43b47bb7a09075212b8877e1e4290002204ed888ce, 0x5ea1481d04f71e64c1d0000064409db114146e593b0e012338292826f61aced0c86e454d50aa26e307c3203d7184b80d0418a20bcdd29135ea527ea7311aa683d83f3eaf184ca77a4aabe951aa4bd1a829000730ea41f83f, 0x27aaf053831018829872f53721b41d05709e149bd86b3b4321b9153544dc5c64510340680000919ce3c6941f8141a8213721dade8241d49f4efe2c88025d0b686a920eee7829000a0a3f82780019c4f55e0a70620310530e, 0x6220c406009164d041d38f1a507cc9b726f4120ea3bf9422003812e85a8e239cab2ba0e8000031304409db11062031a0a826f6321b92a1544dc60f92e13f42e89cb20829cccf87005e0d148d008d49801d0002204ed888ce, 0xa8429d9035a220c389daf5623506a00041080641101a13c298210d2542a88d22826f64b84fb7208307c1e82fa260e948ab6baf7267ebe78d2264020000062608813b6220c40634113c108691a43b40e81d0000062608813b, 0x5e46e4dc32b0080000180f0200200f0980140c57900b670700060af4140111a9856aacacc21b864e0100000301003c0801e1300c4052f201802d9c1c015e829b00091646051322a03f4de9c5396823389eabc6dad499d9ea, 0x1e2e0671ea59ac6c9e88357403c00003008025052ba6968495f93d01e0000180801e040020b8012b2c052f2016c857a03103a44160b2b6403e886afd5d2478020000066e4dc32b0160000180f0200200232169e3684c00a, 0x836986328216d346701a4840840bb0b62e0d80d0000060106d30c65042da68cf180b2d8581762e0d80d000582bccf501900000c02008656c80059b75e8c9d9600f1b03f07eb4d424b057ca5a182cd45f9c767c03c00004, 0xa74ba4770bd246c540f0000060217a00a0082e1608095962b1a09fc6843598020a0341e99f01a000698238280b6d2c0d0000060100400f4dc9adac0191b2bd0dc0da650c308591127c0685c009574b2c6780f00000c042f4, 0x454fc049806c69319f1fc6c835975355414d59748bd158be4128d26f6dc8e906483edc47786b0a2a855112e0bc0bcd783933f44cf43c10380de4721c9a325c5001c0006980f01e00043989847306dadaab14050d729c539, 0xa70d8d9c5394982b29d0226c8d559f2e9a7e359051fc17abe57535604a3487781c0d24b8441e701e0000180f63e9b9790d80340217a00419cb35901ea64842c050986564380d91d65e8991501f03c7019c35da6f4e29cd3a, 0x23e42d191875dec71a90d1436c800e000696c75090d84dcd640d12f19c7a96132436c0680011224cbd00d0000060100400f5e4c7c0526e1b0cad902f4034338f509823ab3597b5d6484391310b0368a80481f03d4dcc01c0, 0x4d8078000165840715d81e0380000b2c22f8079760a9610b24c184704a3502db4d698cd8e501e000b08be07a434328141ea6a20d59231c372b2195825000438912f063a3ec6a13a5dad349c21b686bfce501e0002b067b0b, 0x5904dc85a504327218035b6a2c4012ad468234c0f00070c0941280069ec859e18766ac21900255c2098263505788648735b600af8698250001650c9ca6a0d081305b5c4094002f33726d8c3b4e590181952bd394865a187a, 0x21cd046985b57c0700001c02cb08be2bb03cd34129ea5e66e4db18769c1815e8261f63517687a2364800f0005d8bf88702857c0980034d6a40d58e3245906e4dc2f8656350128005760700b2c22f8078f51cb6168c9a5315, 0x1343f05f2c0574ce59f3792c23558597103cd3510182050cadaab544d6861ac01e0007296781e000070b000a24ebb1158d469a070000162f8b080e01e15833d85acc2168c8c39176407a9a92ef638941702195a47218035b, 0x134b00052cb63ad2c23b36698728fe21203c2b4ff3414dcd943d049584078001a6134b00052cb69611da6336394afc0d3650f48d024b21038b082515e03c5fd8a81e000afc0f0fd5e0bf8932121b0ce59098303c0015f847, 0x1344d0052cb0508259aa253f87f413b436180988913e63ed686c1265e80980033544a7f0feb4304cc7c6c11c04ee3813800146e188e0ce0b4b99a505d04ebd0891b6372ca0302df04e0018f34c2e2611a134d4dc098001a6, 0xd3700419cb349e89801e020dc9b6224bc9920160347a9a71c003c06c8722257c2a45eb3504c0000181e4143598001e0006984d2c0014b2c0f0284120999aa2502c4bcfe1fd63e339a1ac24dc6d9ad3243d4078001a6, 0xc0780419cb341331f69a61413808372bd11026b27cd61a030b3d45acbdb28050c380b92062e09c003405967ecb02cd050000a917127cc2c13800006010672cd01e0213713d1300997a0d85e4ae8b8883682d08fe026, 0x10bd06c2ba27ade566abf0500a40034b71c0a5b0b219120a00000304c2e00480f010c7da69b94406157a20a64e788c22ba26843d8b82700000c0780804cc7da69b94406157a0276c6d39092344667a9aab1b4143f15f026, 0x2c30566abf71cd8db0b1526c0680000301003d909b936cc91792d069e1e86d00403c2e0671ea59a471a711b5904399401a00000c0400f04c2e0048274dc0a4dcaf20143616581e25e068df91c01e0000182704c2e004804, 0x140795ea0a170339668191aecac4c10e0360640000301003d90b4f0f43680f2bd4142e00d01904a0640000304a1711aa34590d8c1280003402007b4f0088187eacd5823380f00000602007b4f642011681b95e40280d206, 0x83edc4ed06b080971ea89713f2aa822a304ca7a85d2ea049ce2008f4f1459ed06e04c001c305804c0011322a228270515d1104eece1bf704a0000400f6420657900b69e3686705f4840780000303402007b2169e1e86d004, 0x4b87f1b018160e0983e8ec56a106873cd13e4b949a950e7488130000060640f0b80126040400f642d3c3d20a6c009583a26454452e8242092e39b0af20161f06937b6e47386d2ba278b3003335008445ad93b6247f19d9d2, 0x4b80683d20a00cd486d2ba278b319a804222d6c9db123f8cece2b263701f55a84113e4b8d2a574e31947182700000c3e0d26f6dca0fb710080657900801ec840f0b8012ae888b4f1b41e90535b276c492104966a76835840, 0x69e0785c009484125c7361016739b881a0f4828033521b4ae89e2cc66a01088b5b276c48fe33b38ac98dc12e4af19471a71a04a294e29ea5009c0000301003da781e17006404a42092e39b0b215e402c3e0d26f6dc8e7371, 0xf4829b00066d06051322a22807e9c539370c019a8045744446d35b276c48542f53f8ceda9542a835001113c54669685a7304e1068b07f7606201246573a4c0138000061f06937b6e507d51d13a160657900801ec84d2827, 0x5744446d35b276c48542f53f8ceda9542a835001113c5981f06937b0d6dc9b8c1f3a4738130279444c12ba588440046385073a0980000301003da781e17006404a42092e39b0b215e402c3e0d26f6dc8e741f0d6069608d1, 0x35ee39b080b39cdc55109f034019a913c598cece2b263709612751356c67df3a7e1c7402351ac04e0000181a03cb040400f6420657900b69e2e004a42092e39b08d10f4829b00066d06051322a22807e9c539370c019a804, 0x3f8cece94a2ba3370ff89c83ea095092e0820bcd79c5034b04689b86002a17ad138b467cca02900000c6937b04ca080400f69e0785c01901290824b35008bc990aba2223683d20a6b64ed891fc5424b82082f5233f5b941f, 0x12e1c5e680206a0080012e56cacdf3bd5a529e01abcd06c000d306f06a0000180f0100657900669e0785c009484e39a90496c2c84058d26f6dc8e702704ca89b887a414d80c0a264544506d2ba278b319a804222d6c9db12, 0xa714e4dc30066a0115d1111b4d6c9db12150bd4fe33b6a550aa0d400444f1660d2542a894137b0d67689709f6e4105b8c1f3a473817a9135f3f413ca2ba3771838259b815c149e306c00954c2694c4cc11000012f9deaa78, 0x13e24c46512a14dec35c5956a6d55b2896e5406863713a4738469944fcede805280e2aa543a49a5b4bd329f295209c0000304c0680f2c101003d908195e402da78b801290824b8e6c23443d20a6c0019b418144c8a88a01f, 0x3028991511400ce39a93006c0a08359da7a1744511e57024b86dc96806df40981300000c110260340796080801ec840caf2016d3c5c009484125c73611a26e03d20a600cd4022ba222369ad93b6242a17a8063f8cec9e2cc, 0x1026051322a228011792ba222369ad93b6241259a9d43f8efc5137d1b62700d00671cd480593c598cece2b26702dd87a82900000c0c81e1700252102604e2041100801ed3c24b35008bc990aba2223683d20a6b64ed891fc, 0x6b6c01c70492784451313b6a4cd56622a624450fe33b38ac981302204e20409b8f83edc9bd0483a8efee88a2138df46d829028fce048f50260000180801ec85a787a03c2e10530004406409b8f83edc9bd04801290813027, 0x4803793a2f504ee8d5051849466e39826001414c682700069836026000e1811022001416b70620440000400f6420657900b69e3680485f1700780000301e0200caf200cc840581a69e1e86d00403c2e004a0a484ae8c0b60, 0x600a4000030441f00980801ec840caf23700180581a69e1e86d0045049c81309371e8395d18183e1a92238e27844513372170b05a92cc57e8a9050811f4cd48a35b276c48fe1d4676efce28a21387959337d25c3d6168ab, 0x100657900664202c0d34f0f43680220e5746046738e278445130b8582d49b42cc57e8a90506b1840519a9146c0d6dc793b83f165893176e4204fe1d4052de99dbbf3b1746ee5d060e7966812eb7f7024948f43c050001a6, 0x163695d13c5984455fb356b64ed891fc676715932c1184c5cc0a26454451b09b883f164aa9d86e4f41bd37b0902884e1e56fa4ba16a4a3362ae39a8e5123903b4f21ba089bb8260006981982200000c135120441f00980f, 0x36aada94bb70e20c00000302602007b4f0340100f20e19cb0461321032bc8058da5744f03d0b8414d6c9db1700ce39b41810442d5bb82900000e8551203c0503e01a01003d90b4f0f404c0220e19c2e1050195e4019c7352, 0x5120c00000304c04c0780403c8386701a0326051322a22805179008642ae888abf66ad3c6d07a170829ad93b6247f1c79da7a0271608c20164f18b80671cd496633b38ac98723b0144e045a512a141f0f292e50e1983a2a0, 0x260100f20e71c065793215744455fb6100cda241c921be2de0b4180aa0cc000030320780a18144c8a88a0045e402007b215744455fb3569e3683d01341c3385c20a6b64ed891fc04ce3ced3d0144e06855121680c04fd0c, 0xf404c0220e19c2e1050195e4019c73520163695d13c5984455fb356b64ed891fc67671593360302899151145823e81338f3b4f42ee0a2138c1cf28257024b92519b0520c24183306aba80a000b4c3181a80000602007b4f, 0xcc855d11157ecd46d07a19c2e10535b276c48fe33b6c202c9e2cca254280a08110027c9708c56aad944c9650edee80d0c990dc846b574fc748e752fa00996549f282946a96aa402800001d0a03c0503e01a01003d90b4f, 0x5984455fb356b64ed891fc6767159318144c8a88a2c11f46e03e0145049c84982d1eae3c40c1f6e4120ea3bf144270f2b7d25d0b455a401bc9d17a827746a828c24a3371cc0a0000061f00400f69e04c0201e41ce380caf2, 0x6c06051322a228069608fa13e25dea9dc776095e538494418c983876fee306d8c75d40a4000d26f6dca0faa212a27d39a8e1294326402600000c0d00801ec85a787a0260100f20e19c2e1050195e4019c73520163695d13c, 0x6b64ed891fc0829dc1325c0fb40814aa353d42e825004e6a9a8f5165200a40000301003da78130080790738e032bc990aba222afdb080b028349bdb7239c3386d13c5980199a87a170829ad93b6247f19d9d26e276835a82, 0x414d6c9db123f8cece941f6e276835a82034d48e2b266c0604dc02925c95d509a38ca9702b0e31d8ec138aa312f289ea825052000018141a4dedb941f6e20100caf201003d9081e5744455fb3569e3683d01341c3385c20a, 0x39cdc40d07a19c2e1050066a43689e2cc66ad6c9db123f8cece2b263704b92b9a35271968e0e35389c6812b505a0000180801ed3c0980403c839c70195e4c855d11157ed84058141a4dedb91ce19c3689e2cc00ccd43d0b8, 0x170829ad93b6247f19d9d26e27683581a5823098bb60302899151144b80b42087da2c2904f8977aa771dd825794e12510224b1250328b404400001a5c01003da78130080790738e032bc990aba222afdb080b028349bdb72, 0x278b30033350f42e10535b276c48fe33b3a4dc4c0a264544512725f4bd28a955d055e9865483000000c0a0d26f6dca0fa82053438d7a7301003da78130080790738e032bc990aba222afdb080b39c3386d13c5980199a87a, 0x19c3689e2cc00ccd43d0b8414d6c9db123f8cece9371302899151143711a87b9ac94c0cc000030520506937b6e507d4150e35e9cc112919faa6a9288d54402007b4f0260100f20e71c065793215744455fb61016738670da, 0x5823098bb68053438d7a73044a894889f9fa2354d5250600cc1b8e39df4085baa956aada785004d2abe97822001418ba83700000c0a0d25040a68702252202007b4f0260100f20e71c065793215744455fb61016dedb91ce, 0x676715930370acd840a0d26f6dc8e741f0d66b156aae7673bc1f02900000c0400f69e04c0201e41ce380caf2642ae888abf6c202c0a0d26f6dc8e741f6e2a080d07a19c2e1050066a43689e2cc66ad6c9db123f8cece2b26, 0x6149020834a4743158a8ea4a0cc000d26f6dca0f9af6e29f15799fa5f44d4a52a124ab158cfd0600000181301003da781a008079070ce582309908195e402c6d2ba2781e85c20a6b64ed8b80671cd496611157ecd5891fc, 0x1a4dedb91ce19c3689e2cc00ccd43d0b8414d6c9db123f8cece9371066236514fd4ae960282910020040000313e0506937b6e507cd7a736e20100caf201003d9081e5744455fb3569e3683d01341c3385c20a6b64ed891fc, 0x278b3088abf66ad6c9db123f8cece2b261c6159b08141a4dedb91ce3a507db8b6030289915114053402535c5bb83de6f1ff8b80054a1b2a274095402900000c1100801ed3c0980403c839c70195e4c855d11157ed8405814, 0x504d80c080106609446cfda02a944bbd50020000182201003da78130080790738e032bc990aba222afdb080b028349bdb7239ca881dcea0720000181a01003d90b4f0f404c0201e41c3385c20a032bc80338e6a402c6d2ba, 0x6e38c14a4e07227c00ca2a0009554c907aa1100080000604c0400f69e0680201e41c339608c26420657900b1b4ae89e07a170829ad93b62e019c73525984455fb356247f19d9c564c0dc0a02949c0e44f8e31a476835b7b, 0x4bc2365152aba009654bd54ca98438d2e0520000180801ed3c0980403c839c70195e4c855d11157ed84058141a4dedb91ce19c3689e2cc00ccd43d0b8414d6c9db123f8cece93713b41ad4101a6a4715932c1184c5db0181, 0x5429f89719f0040cc0000313e0040400f69e04c0201e41ce380caf2642ae888abf6c202c0a0d26f6dc8e70ce1b44f16600666a1e85c20a6b64ed891fc676749b89da0d6a09b018144c8a88a1b8a00aa4d62ad55d1aa7ea4e, 0x414d6c9db123f8cece93713028991511437177019aa956a6d6534714b600400003032078c080801ec85a787a026011070ce170829b002560e27c0a0d26f6dc9b8af25744446d35b276c495fb353b41ad411fc7aa25d2e501, 0x19c3689e2cc00ccd43d0b8414d6c9db123f8cece937113e0a400ca24ae9609751308267c1a00100000c1489f0020506937b6e507cd780801ed3c0980403c839c70195e4c855d11157ed84059ce19c3689e2cc00ccd43d0b8, 0x440506937b6e507c020195e402007b2103cae888abf66ad3c6d07a026838670b8414d6c9db123f86bd398015441fc16d1608200400003028349bdb7283e6bd3980801ed3c0980403c839c70195e4c855d11157ed84059ce, 0x25c2012ba9c4b928a940ec0660b40000302834941001a1c089bdb7283edc4020195e402007b2103cae888abf66ad3c6d07a026838670b8414d6c9db123f8a895187f4b942c7627351c9e28b502082a78975285380a400003, 0x504d80c0a7305a10417a5ca2c1f44b8507ab2881282d00000c008141a4dedb9282a1c9e27f28e0520880400f69e04c0201e41ce380caf2642ae888abf6c202ce70ce1b44f16600666a1e85c20a6b64ed891fc67674a0fb71, 0x5b42d2c4a2138a0800d0e034d48e2b263701052519b05f1f4008000060a44f80104402007b4f0260100f20e71c065793215744455fb610160506937b6e4738670da278b30033350f42e10535b276c48fe33b3a4dc4ed06b, 0x6e307ce91ce0440a416d0b4b12884e00125c2001c4659d40dc008000060640f18144c8a88a02902603c0220e19c02190af2016d3c6d2ba278b31c7006222afd9a87a170829ad93b6247f19d8141a4dedb91d26e2d84e741f, 0x64e0200000317033806012062044b202366ad3c5f00400000c0400401ec85a78da0f40680caf2016018dc01303c8395d18119ce389e11144c2e160b52598afd1520a184cd5b09146b64ed893173f8cece2b26028349bdb72, 0x3200000a1a0280000080318604c00001436048000030028955fabc15a0440000301403c000030020105c0ce574031611b863a1155f2191f6c000600000601165aba1703387e8fc15aaf9071b836e9680400c0000050d219, 0x2030150b8056d7c020ce032b095e32f3726e11333308c1155f22a68a42d8001f1f74e175d39a7406800019664064000f8660064000b819c0316000f5960440dac26004387dabe026000090130280356401902400001b56, 0x6c4894b81713802f19e8330000040182a056d69a7083096cdce41716820b400001006559958d90520000180163a868dc80b2ac1a1640d900cd3c1102300000d94362300088000010066e0dbb2701030c06ac86ac07800003, 0xbe0685b01703ccdd7fa251b22f9a781e00000401817178cdd1281e000b202f84b380d880d0000022e00200c0560a80d01e57c08c020000060041502b63a86811b2164e0a41685f5903657f8333086145b02300000401b37, 0x64c410db1cc64e038000030020a85c02b186d65ad32069c20d6804b380cddb122539004164abf2424dc10821000004018b863aaf90d2192d23f16002b03cd699034e106b401084b380cddb12250204dd5f8230000040182b, 0x68951a0196421e8c1a19044d8016a42578cbd8000a44cccc7da2a68a07e9c5390665789781c5900400e00062b4e8c02f50660010702005a000d32d4052000018010082e01582a04217d6401a6542d80bb376c4894072d5, 0x15ab015d17021ec241600000600512a3405a8c9b1137058ba58a9600580000080344a8d03d1830400895fa6b05acacc383800000401a25468bd1212bc0f460c0502d4448c81b80000200ce421959ed509f1cb6820b400001, 0x18b0007acb170339b00130083f47e0ada6ec108e81f01c04c0000e4540380022601c000018010082e06702301cb00050fd1f8b2d5c57244a2b408a0e1b09690c8296aa0b0020000060040e0370708945f219010d80162bf, 0x1780a40000367e0e8000012080ac000015aa0a8000030028940d8000022d8098000020ac090000020a808800170338062c001eb2c0d81102404c1183921cbd1908fd1f80e8060000069681d000006c741c80000286411800, 0xc00a255e8c846c26e580ae80800c57e0440013d222c84060001700300881204217d6401a02605db13370360a8159fdbb60e81480403c29ca1b01008000060b8042068098170be0499b81b0540aeed81119caf180029, 0x401a25012044092ba026080080174dc1e9a781100000401809024ae808a25498afc09a6e1b005dac87a396cf9a09fc02600000a19420c006b01700000c00b4f40c1e95ea1902600000803022894052c00185c95f812, 0x2404cfe8105e89acb933f6545b00b800002d54091ca15ac255d12302600000b5567c7280900000200d128091868690d9cc57e49406aba6ac9ad9ca060f41256100d00000401a2501204461a1a3989b99c87a092b0907011, 0x22895260090928d00e03717c0e01631d034afc0f2ba1fa0592d13e2bcb058a95246405800003002028b0161580bb0db8c264ec5c9181e00000c00b1d3fa7f8080ad1b2ae80aafe6204900d00000200c04a250220352634f, 0x14b019ba204340190c921010611aa82846a8d1b1b1656e0a4000030501241400003c0700782102a0e4108000024841080003c03c078000360716581e0000100481c0000100d8174980580d01b000d9d5c81a0000040180d, 0x83f42c9729d53949c1c80066cc249d83800003c0e2c006e0000f02a0380ac160000060040513c2684919002b00006c0202905400000803012b2c052c066e8810d006052444059b830c9ad863406505b01480000200c04acb, 0x724b950a7d706349bdb725054583edbaa040ec1f2785274381d8004fb47edd83e0009f5bdb7283f42e87a8fa34a5e93d2611a0ec0012e1a4a094e03907547147293a1c0e40012e4faa72925284f8a7a8603a000349bdb72, 0x4dcc45892ec0162b97a0450000ec2012e5429713eb831a4dedb941f6e2a0add03e52743946a78a1743c222a351e2344f875a353f53e2a6a000f80027da494a293aaf088000972a14b8349bdb726e29c55aa86a040e820000, 0x116128000030020a404acb014b001c24c6964850d21908a11cdc1b701011c00003002d2d0d00c2424ec2331201002d3713c69ec5988de03f611c002a11a4decd184608c000018991c71942300000203172b1e6b649087831, 0x6f6dc9b8a1a432710041b71c611a2aae540a13000003002444dc80b37059166af84dc4f18e8ae434c2da78c2096000691da25ca852e06b012dedb941f5054394683a9fc9e285aa313e11046cfd54d488f684a7a40e8001a6, 0xd568095960296006b5046e0db9a9098779e6873768021a5a202ee0ca4a032000de5ea02809800001aa14b8a1814809596029600b21a41ad413d5104771e687348412ddc04c63ad2d1017706525025800002a852e0d2, 0x55ea852e28613f07cd7a8e012b2c052c00d6c7490a1a432854233272226e4059a564c9b89e46540ad3c80cde26697dc684f7a8afc6738e62614447ba00a2002b71460a2000358096f6dc9b8a823bcf3439abc72e0743204f, 0x961b842bcd0645745083c1eede01900000200c6937b6e4dc556d004f907cd7a8e012b2c052c05421ac1931d0a28690ca155cad6d8f12440a4f5371a31c602e3284c8a64a4278ed06400001801132349bdb726e2ab68027c, 0x14b00dc1b702a0201e3271864950d93c57ec61aa310bc07ec2580000200d508d26f684d024da07800001829012b2c051811644b950a5c4fa34835b7b6e507db8a823b40e8d7a93a382354e4fd55aa9680522a04a3a92a7c, 0x14b00970d26f6dc820047064cd526046420d318e83c3706dc0aa0f47acb01893d186d049a2ec57ebd05703200000c00b355960296013b096c74231214348640400c6aa02d5f93c62ec42f01fb08c00001801132b2c9db35]
private def sub_c_0_4 : List Nat := [0x440000080301a895262f4032d3daaa19394c759f1b83fa0413586067e5b00c80000200c06af444a025410190f41251a23144e60d0ca42578cbdb0300014899998fb454d140fd38a720cc5d15b882064000010060a404acb, 0x44e2f819b624640f0e402d67eafcfd9f73b32641100000600406a254980258e83c64e72984b3d24672d5d2fe1fa0f00004a0d6025411b71de6a1d903c00090533cf70660000180144aa08100124688c51398304490533cf7, 0x9785c8b632a01a0000180101a8952603b0800e4972a14b80246937b6e507db8a82a1c3b146a78a161115188d13e1d67eaa6a014893e52e03204c24822642838100190000040180944a9300880d044acdbdb7283ea091a231, 0x69e1152c83a13ea4d4351ca4423556cfd02000000b4c6ca48c9eb180200000080307c0ec2003925ca852e27d012349bdb7283edc4192254980440681935ea4d3c51ca4a2367eaada009f03a81669e048099fd0207a57a26b, 0x200596582901495d6001149884024b1d484055078be4dcd65b2124184bb006800006005a5a1a43248572b5b2489b818b165d802c612f4022000018010764b950a5c012349bd8175960a4052575800412634b66a8690c921, 0x184c5c0900000200c0480a0929085f24c5809b89e80b0204ec091210106dd95adc2683097601000000c0080a63ad640a9245d8c5c6101200000c00809014125210be498841b231d6b23080a9245d8040000030020249700d, 0x6e507e85a73016b20dcaa234b459d80500260006937b6e507e85a73a26dc54106533ea8809000006024052c049812521010024040000010244ec91b4c0240000180117c049908c3ae44f0613170240005f18337202d7c13c, 0x1a4dedb941f6e2a0898258a169cc0cd0e05f45866050328ec1ce81313831e11013000349bdb7283f42d3980b590dc40919402627c1a50055a0568f019000349bdb7283f44e859b96e2a54d62ae11467dd999402a0006937b, 0x5226be7ea73a3c054012a9a01298488537b2f083180200000c692820d627c0c82f522dedb941f35e9ce8f4fd54202565829014b000593c598dc4cf83606878e8001502a00004a5c0fa25dea81900002c9e2c85986e560818, 0x5827ec529d2184061892ee3b4104542f5026008d2815004000018d26f6dca0faa2547196859884e6ec28b07f02a000018d26f6dc804acb0520296000b278b21661d23f6738c08b20d707db8a8213f28aee5d060e0940c82f, 0x200c0680902cb2c1480a580041a5a1a2420300126e06202db1af4051780615d65d8b600100000200c04acb052041a5a1a432d80052c00180449d92166a2c86906b6f6dc80332137202cdc13c62c8caf0361626739642cc, 0x200c048175960296002969e8698eb4b41e9309db180260000180a02233960abb26804400003002de4052420220c45534f0c230d6413c57604400003002de40557269e9b808934248c800880000200d7601d24296808800, 0x1a4ded4102f5233f54d08d6e507cd7a7313edc4133e7a4aaa41850003200001a6e656349bdb7283ea8951a59a169ce8b0183c82e4704650300006937b6e507d519e4964060000036b2becf501600000c0080b186bd00a800, 0xc00b720c83399c0c383edc403dd114427228bfb7488145889d0fd2428984300e000320ce83edc40280700e0000089f1a41adbdb7283edc54121105ea440c9af9fa81539c5120c270d242e00a0486387b0680fc09000, 0x200c04acb014b0014a6e02a3e81882b03a0590c9ea5f82b9a08d201602087b11082768dbb2b6f6dc97a83d186d80320ce3022c835c1f6e2a084f8124b81f4fc3d512c01e8b27335f42e87a4953b49846ab1a5f40155007, 0x6e2a0aee5d0138c1c12ba48a2f343d91509c0fd3f26255e67e5d4bdb9a080000010069b8058160106dd958d26f6dc97a83d186865b03386e21c8095d1bb97404e3075f91447101200000d371b7656db46937b19a1c809000, 0x5eac441e9da08206003b5a02484417a910326be7ea771329cc46a9aa3d494100050f60881352a35aabdd4805000339571ab112ea0130000066dcd525e8d4088000030029dc14a6e1860256580a58002db69811641adbdb72, 0xc0080901a0080bacb0520296000524a03001000006004048175960a41580a302b01bc8b21a41adbdb7283edc5410110269b81880b1860547d0ae03ad059c0ce0c87000b219160484043606aad858998436e43d9db2b, 0x11a08000018a1a0640037b0300000d81c16405c0000f0386040b00085a04c098000241980980071f07db9012000084162ec5da2a006800006d8405000006cd404800006d2c04000054079a613b6aac600280700000492805, 0x78c0c0001a61200cc0002d7260c80007c55f05291a9b13e0bd448280694401800005b1641780071edec168000540de8d8190400a0149a0044aa544d2ba200ac110000249f81580004c7381480004cdc4140006e409800012, 0xd93783900107db9036000098e90340013e83e022558a95568300680a2808203414bd5b0220000cc1a2a8068000194ff068000195030660020fb8f6f60c8000040360727d030a57476800280ce9d0ea032a460ccfa2b0, 0xc9ef03b0000605583a0000b0154969f4a1c672cc3f72243e0290680e41d2b15606815b52f4cb2a4f903ba5aa901c8008294681d800a37405492b513e0e8004969f4a1c18500072ac41d28ea474413e0390000993983a, 0x5e0e81da8e0780e400004036070140673a8064251ed7880cc004969f4a1c3e0390500bc0c83a524a38185260660f8180006f4dedc7c1f9fef9d542b69fcac158d3007c0024b4fa0f80e41783a076a381e0390000603b03c, 0x7e6d55b2890a1432949940e20d81100006cedc1b00064328ae88a2139370ff83f3293960583507e002253f306a0fc0001702c03c0d81c7a028aee307702f481a83e9580f8001a60a80f8000123b40f0000120d60ec0007c, 0x1440c9ba2a01b63728c033336088000187fa0cc000327460c8000125040c00001e0580a80201702c0de4b4fa018af0672cc3f62a17a1b82760340a8d15ea6e64487ca14a1d250224920c0198390760f01483407c2004089f, 0x5792246703b0780a41908010227c1f9b556c1401b5290e20cc0001b02c05c0781c92cf404e0a26eceac6d8636fa0c80002a03c0100e01b02c05c1bc96150bd0dc1b9018af06707c0440c07a84d4807502403a102efd3a09c, 0x6e0781602a018af0672cc3f62a17a1b82760340a8d15ea1f0098223105d8b1827481429250330720e81100003000e3983a0000b4aa8390000a80f00402e0581bc969f41f009a40a14a1c542f43704ec068151a2bd4dc80c, 0x2c03807000036078150370580100d34c0700089d87c62e01c085e04640200480a6a20508d00c01a3095e2f4600338dcacc38ac981112e3ca200138070000700d80404e0c01d83c7a009c0000403806dbd1d4090efc13800, 0x4940d6260329584641203885209000149bba0e0001490660cc000a3b37682ce59fb3b6781980003e0cc0f80070d6881980070d6840f8000020680d000146ba5759215e06e17bac02d8b346709b5cc0680000e02e07c07000, 0x2e0780d8210580580700401e0701b82a00e930040146c14dd8b0154dcd3d195e0018bd004b00150af0672bb00cb305281ab48d6c0100a0f809cf292e04568c0f833370bd583dd0bb97445109c0600ec1e034a14e047099b, 0xbc00317a0096002a15e0ce576019660a5035690051fb6b6d829b8020f809cf292e92d3e809825ba177051022b4607c198240647501c82d09006417b7d5243125adcd07129e1818f18f08c1100005a7601680005b02819000, 0xb486e41132638b68c0f8330147edad8020f809cf292e92d3e809825ba1770510323a80e4168480320bdbea921892d6e683894f0c0c78c78460900001701c0780d8370540841601600803c0e007498c580401402a9b9a7a32, 0xb48089931c5b4607c198240600ec1e029069429c0a4a1b60d459cac6fb20ee682e4512080d00002e0780d8370540841601601c0100781c00e930040146c14dd8b0154dcd3d195e0018bd004b00150af0672bb00cb305281a, 0x3a7981784d03e0edbeb811b603c000260c807c0002103c05c0702c06e06c0b00405403c0e0074980200a360a6e0083e00904e7949749604ac1eee0a2018c595e0155e8c006726e3722a15dacc69ed6c030a5bc08c80d00a, 0x6e05c03a4c010051b0537004c580482703403d7890f36e034610fa69ede57e0d9062074f52f53802ec0500f00005c0b00e0420a80f02c00803c0e01a00e930040146c14dc0107c01209cf292e92d3e851316150bb061379, 0x25d25a7d02f09a07c0b50a0340580001218a0680002607a0580000365600c0002101c0100f02c0540dc03a4c010051b0537004c5804af121e6dc068c21f4d3dbcafc5d43641881d5ea7006480a01a0001080e0080781602a, 0x420b00d83702e01003a4c010051b05370041f00788025c04c06316012034542ec1843e9a7b795d23640e80b64e6dd7a80302c7980d0423a81200c0191da3dc6387771000c000180a406000012190068000370083383e080, 0x18c580480f1004ba4b4fa006af00aaf460033840a6e3726e0542bb59827c1784d69e01852ab536aad81403ba15781192f5a02a1d449fb0680281050c0534bcca02b0160d9328719534b4f900200004a6400b0000381501e, 0x60112600300000c0f02a008040030000060200180000408c018000080841601b0380781503700e9300431602803001045276c49889fbbc0d3c08a6e15c054010000420780702c06e0100d82a00e930040146c14dc0107c, 0x20081503703c0300080000207802802000018018016300040000203c0040080000248c00800]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2000 96 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
