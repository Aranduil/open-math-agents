import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 187040) = true := by decide
private def ptags_0 : List Nat := [0x47063000270630000f0630003e14b, 0x71063000650630006306300033063, 0x1400f48b1c06928b0c00f28b1c00f18b, 0x496710005d4710005147101401748b, 0x49a710005d8710005d671000516710, 0x51c710004dc7100049c710005da710, 0x5a471000564710005e2710005dc710, 0x568710005e6710005a671000526710, 0x5d68100049681000514810005aa710, 0x49c810005da810004da81000498810, 0x520810004a0810005dc8100051c810, 0x5a681000526810005a481000564810, 0x516910005aa81000568810005e6810, 0x5a491000564910005da9100051a910, 0x568910005e6910005a691000526910, 0x564a10005d6a1000516a10005aa910, 0x568a10005e6a10005a6a1000526a10, 0x5a6b1000526b1000564b10005e0b10, 0x568c10005e6c10005a6c1000568b10, 0x568d10005e6d1000526d1000564d10, 0x5e6e1000526e10005e0e10004a0e10, 0x5a701000568f1000526f1000568e10, 0x59461800514618005ab21000569010, 0x458618005966180051661800456618, 0x51c6180045c6180051a6180045a618, 0x5a461800564618005e26180059c618, 0x568618005e6618005a661800526618, 0x45681800454818002d4818005aa618, 0x51a8180045a8180051881800516818, 0x564818005e28180051c8180045c818, 0x5e6818005a681800526818005a4818, 0x45691800514918005aa81800568818, 0x45c9180045a9180045891800516918, 0x564918005e29180059c9180051c918, 0x5e6918005a691800526918005a4918, 0x516a1800456a18005aa91800568918, 0x5aaa1800568a18005a6a1800526a18, 0x45ac18005aab1800568b1800460b18, 0x568d180045ed18005aac1800568c18, 0x568e1800520e1800460e18005aad18, 0x5ab2180056901800568f18005aae18, 0x49652000456520004d452000454520, 0x4da5200045a5200051852000556520, 0x5dc5200055c520004dc520005da520, 0x5a452000564520005e2520004a0520, 0x568520005e6520005a652000526520, 0x4567200049472000454720005aa520, 0x49a7200045a7200051872000458720, 0x5e2720005dc7200049c7200045c720, 0x5a672000526720005a472000564720, 0x4d4920005aa72000568720005e6720, 0x556920004d69200045692000594920, 0x4dc9200045c9200045a92000458920, 0x5a492000564920005e29200055c920, 0x568920005e6920005a692000526920, 0x516a2000496a2000456a20005aa920, 0x564a20005e2a20005dea2000556a20, 0x460b2000568a20005e6a2000526a20, 0x5e6b2000526b2000564b20005e2b20, 0x5e2c20004dac200045ac2000568b20, 0x564d20005e2d2000568c20005a4c20, 0x568d20005e6d2000526d20005a4d20, 0x564e20005e2e2000560e2000460e20, 0x568e20005e6e2000526e20005a4e20, 0x5a5020005e302000568f20005e2f20, 0x51462800454628005ab22000569020, 0x598628003586280059662800456628, 0x51a6280049a6280045a628005d8628, 0x59c6280049c6280045c6280059a628, 0x5a462800564628005e2628005dc628, 0x568628005e6628005a662800526628, 0x4d48280049482800454828005aa628, 0x498828005d68280049682800456828, 0x49a8280045a828005d882800518828, 0x4dc8280049c8280045c828004da828, 0x5e282800520828004a0828005dc828, 0x5a682800526828005a482800564828, 0x456a28005aa82800568828005e6828, 0x526a2800564a28004dea2800496a28, 0x564b28005e2b2800568a28005a6a28, 0x5e6b28005a6b2800526b28005a4b28, 0x564c280051ac280045ac2800568b28, 0x5e2d2800568c28005a6c28005a4c28, 0x568d28005a6d2800526d2800564d28, 0x5e2e2800560e28005dee28004dee28, 0x5a6e2800526e28005a4e2800564e28, 0x56502800568f2800564f2800568e28, 0x55473000514730005ab22800569028, 0x51673000456730005d473000594730, 0x45a730005187300045873000596730, 0x59c730004dc7300045c7300051a730, 0x5a473000564730005e2730005dc730, 0x568730005e6730005a673000526730, 0x5d6a3000596a3000516a30005aa730, 0x5e6a30005a4a30005e2a30005dea30, 0x5e6b30005a4b30005e2b3000460b30, 0x460c300059ac30004dac300045ac30, 0x5e2d30005e6c30005e2c3000520c30, 0x5e0e3000460e30005e6d30005a4d30, 0x5e2f30005e6e30005a4e30005e2e30, 0x496a38005ab230005e3030005e6f30, 0x564a38005e2a38005d6a3800516a38, 0x568a38005e6a3800526a38005a4a38, 0x526b38005a4b3800564b38005e2b38, 0x5a4c3800564c38005e2c3800568b38, 0x5e2d38005ded3800568c3800526c38, 0x568d3800526d38005a4d3800564d38, 0x564e38005e2e3800460e38005dee38, 0x5e2f3800568e3800526e38005a4e38, 0x56503800568f38005a4f3800564f38, 0x5d6a4000496a40005ab23800569038, 0x5e2b40005e6a40005a6a4000526a40, 0x5e2c40005dac400045ac40005e6b40, 0x5a4d40005e2d40005e6c4000526c40, 0x5e2e40005e6d40005a6d4000526d40, 0x5e6f40005e6e4000526e40005a4e40, 0x51ea4800596a4800516a48005ab240, 0x5aaa4800568a48005e6a48005e2a48, 0x568b48005e6b48005e2b4800460b48, 0x5e6c48005e2c480059ac480045ac48, 0x5e6d48005e2d480045ed4800568c48, 0x560e48004dee48005aad4800568d48, 0x5aae4800568e48005e6e48005e2e48, 0x56904800568f48005e6f48005e2f48, 0x564b50005e2b50005ab248005ab048, 0x5e6b50005a6b5000526b50005a4b50, 0x564f50005e2f50005aab5000568b50, 0x568f50005e6f50005a6f5000526f50, 0x565058005e3058005ab250005aaf50, 0x5e7058005a705800527058005a5058, 0x5e2d60005ab258005ab05800569058, 0x5e6d60005a6d6000526d6000564d60, 0x527060005e3060005aad6000568d60, 0x5ab26000569060005e7060005a7060, 0x526f68005a4f6800564f68005e2f68, 0x5aaf6800568f68005e6f68005a6f68, 0x526f70005a4f70005e2f70005ab268, 0x5aaf7000568f70005e6f70005a6f70, 0x527070005a507000565070005e3070, 0x5ab07000569070005e7070005a7070, 0x8906201005ab280005ab278005ab270, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xbd462010bd062010bc862010b446201, 0xa18820109988201091882010bd86201, 0xac482010b9882010b1882010a988201, 0xbd482010bc882010a48820109c88201, 0xa44a20109c4a2010944a2010bd88201, 0xbd0a2010bc8a2010b44a2010ac4a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbc8c2010b44c2010ac4c2010a44c201, 0x9ca22010bd8c2010bd4c2010bd0c201, 0x9c883010b5222010ace22010a4a2201, 0xb5083010acc83010bc883010a488301, 0x89ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010acca3010bc8a3010b9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbc8e30109c8e3010b44e3010ac4e301, 0x9ca23010bd8e3010bd4e3010acce301, 0xbd243010b5223010ace23010a4a2301, 0xa20c40109a0c4010920c4010bda8301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd0c4010b50c4010bc8c4010a48c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd504010b5104010acd04010bc90401, 0xbd244010a4a240109ca24010bd90401, 0xaa4e5010a24e50109a4e5010bda8401, 0xacce5010bc8e5010ba4e5010b24e501, 0x9c525010bd8e5010bd4e5010bd0e501, 0x9c925010b4525010ac525010a452501, 0xb5125010acd25010bc925010a492501, 0x9ca25010bd925010bd525010bd12501, 0xbd245010b5225010ace25010a4a2501, 0x9a506010925060108a506010bda8501, 0xba506010b2506010aa506010a250601, 0xacd06010bc906010a49060109c90601, 0xbd906010bd506010bd106010b510601, 0x9c926010b4526010ac5260109c52601, 0xb5126010acd26010bc926010a492601, 0x9ca26010bd926010bd526010bd12601, 0xbd246010b5226010ace26010a4a2601, 0xa25070109a5070108a507010bda8601, 0x9c507010ba507010b2507010aa50701, 0x9c907010b4507010ac507010a450701, 0xb5107010acd07010bc907010a490701, 0x9c527010bd907010bd507010bd10701, 0xbc927010a49270109c927010b452701, 0xbd527010bd127010b5127010acd2701, 0xace27010a4a270109ca27010bd92701, 0x9c528010bda87010bd247010b522701, 0xa49280109c928010b4528010ac52801, 0xbd528010bd128010b5128010acd2801, 0xace28010a4a280109ca28010bd92801, 0x9ca29010bda88010bd248010b522801, 0xbd249010b5229010ace29010a4a2901, 0x728831106a88311062883110bda8901, 0x72c831106ac8311062c831108288311, 0x734831107b083110730831107ac8311, 0x728a31106a8a311083c831108348311, 0x734a31106aca311062ca3110828a311, 0x9b963110ab5631109b5631109b16311, 0x6a8c4110628c41109b9a3110ab96311, 0x72cc41106acc411062cc4110728c411, 0x73144110834c4110734c4110730c411, 0xac144110b3944110b35441107354411, 0xb39a4110b3984110b3964110b356411, 0x7b165110b3545110835451108b14511, 0x73566110ab546110735461108b16511, 0xa3986110ab966110ab5661109b56611, 0x9394419083544190735441909b9a611, 0xbb16419073164190bc144190bb94419, 0x9bd6419093964190bb5641907356419, 0x628e5190bb9a4190939a4190bb98419, 0x62ce5190828e5190728e51906a8e519, 0x730e51907ace519072ce51906ace519, 0x73145190834e5190734e51907b0e519, 0xbb5651909b56519073565190bc14519, 0x9b167190731671909b947190bb14719, 0x9b967190bb5671909b5671907356719, 0x9b9a7190bbd871909bd87190bb96719, 0x72d06210729062106a906210bb9a719, 0x7314621083506210735062107310621, 0x7b16621073166210835462107354621, 0xa3d86210bb9862109bd662107356621, 0x73148210a41a62109c1a6210bb9a621, 0xb39682107316821073548210ab14821, 0xb39a8210a39a8210b3988210a398821, 0x82927290729272906a9272906292729, 0x7ad2729072d272906ad2729062d2729, 0x83527290735272907b1272907312729, 0xb354729083547290735472907314729, 0x7356729073167290b4147290ac14729, 0xab987290abd67290ab967290b356729, 0x73549290bb149290a3149290b39a729, 0x9b56929073569290a35492908354929, 0xbb9a92909bd89290bb969290bb56929, 0x6ad28310729283106a928310bc1a929, 0x73148310735283107312831072d2831, 0x73568310b3948310ab948310ab54831, 0x73149310b3d68310ab968310ab56831, 0x7356931073169310835493107354931, 0x939a93109b989310939893109b96931, 0x6ad2839062d283906a9283906292839, 0x73548390735283907312839072d2839, 0xac148390ab948390b35483908354839, 0x9b94939073149390ab9683907356839, 0xa3569390735693907b1693907316939, 0xbb149410ab1494109b9a9390bb56939, 0x3a1020b39a9410b35694107354941, 0x5a102000521020004a10200042102, 0x4b902000439020006a10200062102, 0x541020004c102000639020005b902, 0x421820003a1820006d9020006c102, 0x621820005a182000521820004a182, 0x531820004b1820003b1820006a182, 0x439820006b182000631820005b182, 0x6c182000639820005b9820004b982, 0x63a020005ba020006e1820006d982, 0x53b0200043b020006da0200065202, 0x6c3020005430200063b020005bb02, 0x4c3820006e3020006db020005cb02, 0x6d402000653820005cb8200054382, 0x5210a0004a10a0004210a0006e502, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x6390a0005b90a0004390a0006a90a, 0x6d90a0006510a0005c90a0005410a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6d18a0006518a0005c98a0006c18a, 0x63a0a0005ba0a0006e18a0006d98a, 0x6520a0005ca0a0005420a0004c20a, 0x5ba8a00053a8a0004ba8a0006da0a, 0x6c28a0005428a0004c28a00063a8a, 0x4c38a0006e28a0006da8a0005ca8a, 0x6d40a0006538a0005cb8a0005438a, 0x6da120005ca120004c2120006e50a, 0x5ca92000542920005ba9200053a92, 0x4c3920006e2920006da9200065292, 0x6d412000653920005cb9200054392, 0x6521a0005ca1a0005421a0006e512, 0x6c31a0004c31a0006e21a0006da1a, 0x6e31a0006db1a0006d31a0005cb1a, 0x6539a0005cb9a0005439a0004c39a, 0x543a20004c3a20006e51a0006d41a, 0x6e5220006d422000653a20005cba2, 0x5cb2a00063b2a0005bb2a0004bb2a, 0x4c3aa0006db2a0006d32a0006532a, 0x6d42a000653aa0005cbaa000543aa, 0x5cbb2000543b20004c3b20006e52a, 0x40006e5320006d432000653b2, 0x3c00000034000000240000000c, 0x5c000000540000004c00000044, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x14c000001440000013c00000124, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x24c00000234000001d4000001c4, 0x564000005540000033400000254, 0x59400000584000005740000056c, 0x5d4000005bc000005a40000059c, 0x604000005fc000005ec000005e4, 0x674000006440000063c0000061c, 0x79400000784000007740000067c, 0x89c00000894000007bc000007ac, 0x9a400000994000008b4000008a4, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xaac00000a6c00000a5c00000a54, 0xacc00000ac400000abc00000ab4, 0xaf400000aec00000adc00000ad4, 0xb3400000b2c00000b1400000b04, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf2c00000f1c00000f0400000efc, 0xf7c00000f6400000f4c00000f34, 0xffc00000ff400000fa400000f9c, 0x10240000101c0000101400001004, 0x110400001054000010440000102c, 0x11240000111c000011140000110c, 0x1214000011640000115400001144, 0x12340000122c000012240000121c, 0x12740000126c000012640000124c, 0x12b40000129c0000128c0000127c, 0x12d4000012c4]
private def c_0_0 : List Nat := [0x510a2852537000c518b1f21b8c5e9b00097533a9a8009308d26700095135e5d4ba0013900d4ba0012ea5dcce9e2068595340340008b1305274d0002794800680d00003535c0d00099d39278d339c8002730770cc21d64533, 0x96200258caf95e0026bce595d4cd1a4a99552b65653c0014ed312dd0d94ec002623261b16fd3b00094d2aaa153a0ba9d00054b4da7fcce62ac5cf9538a721dd49866936ac5590b8a700024cc9aa720029ba424720ea9c000, 0x97b35d1b4bc03e2c92053e00135d352685d40b41930fa7a0013a4d74692a6552429592b6572634c01aa9d0009af3613a4d94e800259aa5a6d3fe6708ca703651b03b0729552985aa741de54a3b51490e5553b9594f257cad, 0x6244c13cce59cd2624cc9a9373626d4db9b93766f4df9c138671173a801a9709710d2c053b2e45183206303c9c62914da8e538aa03d917170b1d6d27201602c0017346d4f86453f602a60b8d4000032063b01a7e000620c9, 0x2e6b84b88694eca31388a44ee9c85c00b0003229faa420c9c85208ea80aa6a08004dc9e85a5400014f66ba6a4d09d0168326244c13c80b4963246453f5489c5481064e41f8362e61b42396b80b0009d29ecd74d49a016832, 0x4dc07c52286a820013ca4003f4cc002749ae9ae72cd84d09aa9d4989cd36a4cce79b726a754dc9373ae6ed339bd37e704e1036c000580b0014f66ba6a4d09d272c989cd2664d49b016b941b83c63035a9a279a828d92586a, 0x586b541cb165c635818aba6184c6a20009ae9ac05d41600bf8dd3010409d11d5424709345216f0da5d1372635c045aa02a91b0b0d6a8395c60bc18b13540746a180018a329525420009d00eb015fe320631ba5454cc5923a, 0xa8c0014aa902de0bd632e311c0ed8cd470002914602049a940b786d2e82c920545a8cb5562ad83e40bd84a9e1b49400008d072c59718d6062c32a30000fa1f966d45000290101ba20c9352816f2e82c92027a168aa46c08e, 0x1ac37560d44a8cb18b797452b50400136262a72a300056c9e844d440015057f300374c053a4d7148a32a2250194a8c592404f55183e87e538c4d731310623755d2e3076940002a35fcc00dd301a8d51cba2c611cc657a8d6, 0x4e935d35b005d40769e3015fe98c630c82e45c14a5480009d172ac6a86074ba2fe3745bd702dda7819975b104fe1eea3800602bfcdd54300002d3a4d74d7396a0afe6006e980820a869411c23e488314650b9931399548b2, 0xa78a8c002749ae2903f26d5d61f69e2904c45d1758003749d11c24d0fc5d0b7aeb5bb4f2a3800a8202e6ba6ba8f522a1af50402386ea385ea002a181d5fc6e9732a95eb5258c8395c6a989a2f500021d3f88c0f6b8ea4800, 0xa78b7940000a86c0180a749aea05400a40fc1f5363135d222c3e53c58898cb954700135e72ce65d6bac002749af3964cce79353aa4dceba78bac002749af3940eafe6006e81054718a32951aeb48939a4cce79353aa4dceb, 0x58e1f43531351e1f17a80053c37584ae90001ec3e31305e92c3586a5a0a8c0026c512a0525a8f05e1f18987b5440003586a0d2b85408009ae9ad3a00ba82bd551b015ff50c63300190a8975a8150151c3f07d58eba4b906d, 0x5c6b10359720d2b857a8005eb2a12228a06422d7203c9aebc18987c5c6b114d86b2e40b570a350d22253b11956ead098cd70007443da9b9ae002542f5488a28194d73a21ed4daf5000b1d8986a0f8a3e6b8001481f936289, 0x502b85449711482253b2f06069106203252cc246e83c522bdc8e00d4eea8c0008b118c646caa41882c9552a20012a1510a4488a2951a9b51e1e4352c7116ba416ae35ea9440ea51000bd66b8a40fc9b14488b0fabc18987c, 0x4d09a8192a2188a4cb706b4c0944002f204006d812a20012a135a514768d1402a25c6b106406b0d4a0570a67546a24b88791489d981b074884640f8894d0aa41bb0956e4dd288009509ad28a3450098d6388b5c6b106406b, 0x2644d15e2f50013924c499934c4d892ce0cd26d2d132268af17a800626c48e8ace526b3c622f25e25d1670009c92603d87c544c4d518000f89ac17a684d40c9510c45265b835a60544001404a84d68d29ba510f61f18982f, 0x9312664d49b93b34d31a5a941352514a3949296534a75784685b28f94a0025391894e001404e44d72624cc9a546bd417a364782d899a5a58326c5911626aa4d518009c93e64c2f50ef3ca7d31161f3ce7a4fb9f13d67b25a, 0xa2529e6ba6c4ea8f06401d60729c00235526b20462e3588c58352813e40dd682e14dac5cb88dc6068e25307e53d35c004a716c9b14788c0d4a0571ae12e24653b4a7000abd60ca64d8a3c351195c329c000db190b8e53000, 0x9f2a8e52cf894e1de794fa620c3a7a4fb3a33d67b4d7622944000324b24c49b2bd9ae002724980ccb2043cc194f2f2604be94e0024c4e40ccb2043cfb9f54228550b5263124cc9a9382ca86c9fa1d28a87ca3a2129288a35, 0x59cb21498c416529d55aee168abe5329e0647451c24d5a01b55180020c31979b0394eb3d794bb2e8b825380018a5bd48cbb0000c83f23894e00128cbb4b48ec5a2a3578af45b28f23446531ae10cd294002804a32627226b, 0x5920004588c5b729c002c41162318cadb0721a1342c905ab240024449a2903f06d512b34364a60000c9220a40faa2555800502b104588c114c65408000f61f15131354400252a5120ca024c49954726a4d86693927e50877, 0x5009448326b546b269ba34544a05448a44881a970a6794f29a53000148a454f2e3612320b883c6069d97d01f238225342775ee06e530004694dd55ace0f929940a895921a970ca75c65c53b2e42320f15bb16238b694c8d6, 0xc41872ab3a2c4540800500946544e44a200252a804d6a8e9ba3454494435ac41162318c8394c05b88b2aa4a200135aa3a6ea011a2a2502a245224494a944832c9522c42532c411623253b195900f0982bb57447528800, 0xa3d2593505e4d189ac9000af95e15e5560012881a99c9ad402a393698e9cd370d4b796e1935460008b01a1648e949d3494327e4e539a6ea043d83126ac45350320f4a305227220ca58342c71162246eab456eb188baa3, 0x5b864d6e000a802913ea72172a8c002510349ad51a5a5562d96491a236b848cabd1685792cca55364c963a764d88da530a49ae9dd74820072a9d3b0004d829137a7704032d784a60001a445a765c65c53b00026a4d1684a5, 0x4ec9e4622a3583298834a74dc9f4522510004185c2a494e00128a764f2a025316e0353386227253329e530004a2291462764f20694006d0d898d7096e94e0012881a4ed33940279188a8d2d49b4c6b729c86aa6f298002de, 0xb4a8c0025154a8e80d26b49c9b85206852c92947276500a8c6530003a5cc63a4b51c002a1b004ee07c5c26a54e0b41e2e55460026725149c5b96e1730d54dd3ad3923526d2d280000a18653036046e93b0005009440d4ce, 0x4869125553b9594f257cad53a00186a9d05ca74004ff54b4d951ca6074c641ca690b533a845004e69ba588a44888fa9cd01a142e251d0b4b128a8649f9392ec0026e9492c4002a5a6d3fe58a3a4e60ed472a394c0013426a, 0x5460e983030620c38e8a9d00133935a39502a3a9baa294c0027fd009672994ea3949ca3a5dd010eea4d73a8053a002674a94774de5506a958b7256d3c95f2ec004a6966a969b4ff99ca8c1d3190729a42d4bb53a1de54a3b, 0x5e4002535369ff3395183a62e0e53485a60aaca694d19f74d267cd04869129dab20013912eaba0773ec000b8166b02720009feac92c0b85640027faa360ac18e883061cc14000dc1aec565300054b4da7fd0853ab8a84ca6, 0x50b4300028e4a2a951d01a49c9e53b0a40daa31420c55e54297288e11b42c9831026a0c51e07b0f4c2a850004b4aac8d13559942c0026b4a29383f07d6224c12d2ab2344d564ac416a3655eb0a2bc2395450a000a857907e, 0x600c550ca60009cd1d2a59ff2998b03b546a0127293a1a3658b88b4782d558aa726032a722a894c0011b24b0d5434002a553aac92aa4e4733fd35ca6a6d42280039076c558b88b1134de80d09a714280fa80506b686286d, 0x5b93b6530009ff33a802a347293a868db562aa862501a74ac8004ce1642dd2bab10013fe67508a00a969b29d5648e52750ca1a3658b88ba6e8f29cd01a122d69c2b1a1526e53534572a74004ff4749ce5328e54607c1dae3, 0xa20001594ff99d4028724e074c5d6983998343c592aa1894069ba43115438004ce4e92f2604bea1e0027fcce94c311550b29792fa604c15b94308d2aba1c0027fa5a5660ea860009ff33a802749cb405714e8a6f3a8354ec, 0x4989c08e2664c419a54a449542365630595b2ce57a700013fd2c259a1e2e260a4c4c44728900053aaca7fccea1c8e41d3170729a42d510188aa8592584b343c5c4c14989888e5110000e98b8399ff40280a824860784527f, 0x5b89c0005391882ca4da794bc1983bace05ea3c8d2752e407581d380000ee7fcce074c5c1ca690b5448592794b8974460b8a6e9329c91c936998335120013fe6729d188aca8883b4720e98b8394d216a890b24f29712e8b8, 0xa6e1ed59800628c58f94ff56743d584c15a2b4c8d2b0000a767fccea00aca8883b4e09d272d015c42ca744f04813aa9e4ec9df3b93800053b4446dab20773fe675081889c28926b49c0e58b88ba6f4269c50ca1eaae6091a, 0x52e0009b11c59eb88002c0582579688009532a9610009aca767fcce1649c18a3163e4c5c6bd369a6b0969cd59672a6554ac95ab44622799768e54588d4881681e2524a4002594b05a20018a3163e53fe8450960cc1018239, 0x9fe9c18a3165609493426a06e94800270566a767fcce1649494baf4a794cd2900053b3fe670b21889e529270628c58f93171af4da59caf95b2b1615390cc1de4e2ce93f28a51ca44da8d44683747cb449b2e259ea5d70193, 0x16ab693786d4de0027fd08472a5d3583962e22e9bd0949d29a6750e07636e9c29d0013fe675084d09a951a6b47293a86a70564a946cb1562e0dc45d374794e6848b5936a9e9a0205a2aa14b8009fe9a93431462c0dd38000, 0x4d216859130a68a8150ccf53b3414e80099d2a51da434892aa9d87e9589ce56d3c95ea74002974a53fe6750862ac5cf903a4729394e88b94c9569b83ba734264dd344deaa93a81f4de0013583949c8e552a55076aa95ca80, 0x9db3aa762dd0009ad3485a07533a57cad958b097a03b554b6cb74a60009012e25d0cc47132af40013fd3583a60b2cd3485a99c64c36d105640ed2025c4ba4716eae095e19a56ac2958b74002bb574475590009a533a68a6b, 0x4d68e41e23849a1b56e80052e94a7fccea11401378394d69a42d23849ab7446a43a7340684c9b966a76532f40da0ed46aaa0ee198622934de001294ff52e9bc1ca6b4d216926a3807533a80305966a756ead394d39680ce8, 0x95416926caa00064cf93179ff33a802690b48e04408d51890d1e877a734064d866526b3965ae01880b9712f355c5d655000628c58f93179ff33a8003c47022046a8c5121de9cd0193619949ace1880bd7181e03ac0e54800, 0x74948002529fea5d37b1462caccf94b362eb754924e5a60c254ae35889a54ed3303c1681753c47093446a435e81dc3301f5dcb2d70b030180300026f628c58f931752eace59a529feb7654caa53ab74003166293fe54a69, 0x9383624fca29472914ba6e1643113ca6f0001dc3308c590a5c0008a51a1dc3308c5909bc0023c46c2d9290009fe03287cc14a4a8d2ba6049c9688d00c0013fc0650f982ac2862ab4a4b708d2520013fc0650f982ac1272d3, 0x1654d1598004df3fe4dab0a18aad4ea635a60e958000234b714e8000193fe672a34a29151fd394de98d3826f00126d302572349c00000c9fea8d28a3f4a49a284245a1333a80501a0540e82505a0d41e9ca709829be87b17, 0x4d32982d26652e0027fd08a1340280ccea72ac260d0f93927e514a34de0316583962ac5c6d0d89492c53629752e0027fccea114269cab098343d59cb3a014053780c4d69a65303a0b49358bac720c0c01729b54836565800, 0x62c7c963cff99d42284d3956130687ab3a0140537a790ee199672e15969ac17ae303aab581b025c46e9572ad0000c171ac403c5c581acb0013fe67508a134e5584c1a1eace59d00a029bd4b8c45549e41d8664ce0e98b839, 0x98343d59af4188a5d71ac42e4c0c0e9714d69325553694c00156a790ee19949af40005b949a4f06207d71aad0013fe6753956140280a6f52ec518b1f255a310b729349eb6d772970000c56eaee00007c1dae35ba0014bb14, 0xa70c5c1d0db0009ad34a654b81697125d5c40014bcff99d42284d3956130687ab3a014064e49f94528d3780c5e83113c8770ccb3a5302f4d69a65503020d4d979ca446e0780e07a507298004ff99d40280a6fa114269cab0, 0x1b60327fa5148a0300000c9ff33a84500a7340684ab098343e4e49f94528d4b8db1885b9498779624194ca72326b803686c51a36c004a652f3fe67508a134e5584c1a1eace805014deaa93c83b0ee1984629359c36d71039, 0x488c5e9d839486a5c002e262ac5cf92e200036d37cff0729ad21ad311a911710000b40f134ad30013fd8a3163e4c5d580370789a55800062cc506dcff4894ec4428956000169a97628c58f92970009be7fa635a60e94b800, 0x476a5c004ba9a69bc005350183586d8009ff339378db476b0a564ad018a5e574af966ac18a3166087c8183060180027f8db477339614ac95aa5e574af96603137ae2074c155800001836d37cff52eac1712d232697c2d03a, 0x1892a40053516529800535a72c5c002a55484198b00060a9858305a628c548e2610012e9313150012e92cb140012e92c3060012e930a610012e934b050012e951b04000ac155ad25c40025d29d4c6b48004ba4b4ac0004ba, 0x4b14e679c9c93f2cc004f1060c4417a690b490e59244110a22598000601e988cb2000b8d8830e03c745734b00004186bcaa474a946e27656ac600fa770763157b4aa0002e059ab556a0006dca64e92a5432f818b2a800535, 0x516292678000180c17301e54d2ce5db0d62621c17cc1035304002a64d21680e2f698330400498a724cd1ea580f526d41ab3110b451f4c10001dc189354812ec004f19e533a58030622b981781e4d2071532fe5ec4ce50cb3, 0xc05818c403e8ea6900001821c3bae75905ce68800982b8c0f2e65892a267afa03a5c534a4358a9302d02e18e91183a9b0fa35d4f4d00000c17301e9832a267b0a05e9a52185a0381e9222f6510222608005a691046a89, 0x9313466901a03b356598000192ce60ae358934268c9803cb993485a05cc1e6ace84908e00f8d75fa9d86b2a49aa000064985522369db195f421c6b1719acb615591a9d00011d53403e9e66b00046ea312388803e8e13b4d5, 0x5c6b125830903cb99548333a24dd1f2a80fd3065423b468b0a682829581f69dcad5672bd2ecb403f2d581acb03a931652691952d92686750400144a8b1493400023e9313440d53351a9669dab398200259cc15c6b100f4d0, 0x4a2a351f87a4a4a08004ba468a8d1a0000192cd4103058eb980f2f954c084baa4d5aeb186591a4692613103126a9015d8874680000630d5423593100049b2a11da344893413107d622c4d4fab3062b052e8b8468000064b3, 0x937270b949f497286510c826128d1ca79188a9658ce44eeaa05203c518c283d4b00012ea9aae658e9a9342344d65d40d820196c093123918943552b0d4781a96b837078bde5400026a2d553ac10784696bb0d0014d589a62, 0x9605d40d820522bb416cb3000aa17c91d2e4b5e58000a6b2a163a349604d53c8c49672a0004b34a29f88d0b64972cc004ba4d49a11caa5a1aa385ace4580b05541182340dd6a4b30012ea9aca85ccb1d352344d695d1e2a6, 0x5052a259a395db306582e55f296819172622b5c9806d5649c86b2820012e80653558e9a934037078c61850d60649c94886d9820025d26a4d05d40d8205220c816aed5da0025d2e658e9a9342344d694546a3f4a41e98503c, 0x12e9352684d60c816ca8950002543129500025d1934d49a187ac35940de582a84b4470982d19500025d53549c98d28a8d47e4d12bc9c93f286512b39469e46216e962b84832725321b1768009740329aa6a4689ad63ae6, 0x20c9c94c86c326b817b0009605c17cad72e4bd8004ba0194d5352684689ac1b83c63035a599705ecbdcb924b19031d52970000b516a97254c4d08cab89660025d26a4d08d135993950b941b83c5a8b54b92a62684655c4b0, 0xf6a0152a3c526c3541000a6b2e8622ed4e04d0b7257478a664e07b93e8e650ca220d28e58cb30012e91a26b0405d554afa2684741e2b79600025d5355048d17b2a94e04d12ba3c9381ee4fa3951aa1e50ca21885ba51cb1, 0x49c98d63a5151a8fd290695b0b841e16e6129e49b91b56ea08004baa6a5c954a7023495d1e49c0d527d1ca8d50f286510691885ce51ae096264c832995da0029acba4d49a11a26b504bb57b01b040c08624b09668fd28d0d, 0x12ea9aa344d693931ac74a28fd248c605e4d018aab54cb3a9991618c0025d53546893928a4947ea3563a634d6b8d6253303a07d814d23743186428653674572b1011aacd6c2a7556464630009748d135a6a504b8d622ed, 0x9749011a26ba66b8d533005fc0bc189ba626aa49a2820014d65d5394689ad410c659c9696c11a5880bd768c60014d69cad8268c4589cbb5da0029aaab54d26e4e53393eace50ad80014d69cc9b93927e50ab34f2bd0622ce, 0x9b539e6dc9a9d53724dceb9bb37a6fce09c33880db005b01dc43866590b600028d190b60648d64965cc34ad95c0b841e1935b4b6000534a8138c5a2a4a7e92cb986952cb848c2d80014f939a3a03e8d91e0c816c9e064000, 0x5c85c83ea4b5980283d23c61a0013a01a99cbd2a1b0003e5cd3526049645a7227d5502903683c5189e953ae40141f51e2cc0f4bd8000ca600074b98c7496bd000543194bb4002a34d69a9344e59b08e51fa4593136673499, 0x3431d393010da5c96bac49825c06300051c9455281a4d69393a2ed5ec9e5430a4518bc8982ea0fc1f58881a000bb51d2f661aa4d7b0004e806a6730003e9aa9e9309c89f5540a40da0f14627aa1a31d53b0d61a0013a301, 0x4d69a81e2575a4199642db5b4469592c426aa080000ca6abac43d399372703349f5912843b9700000329acbaa728d1358c64e936272c9b9b539e6dcea9b93ae6eab39bc9e66fce05049a1352d89c206d28b0049d43464aa5, 0x9748d1358c647691528a4ea6e1a96e2c45852b256cae5441ed312825ccb5cbaae5950ba80053505e0c588a40566a080000ca6b2e91a26b18c21d759704b4a0955ad20ccb6c8d2c405ebd4630000192e91a0c62e096843b19, 0xcc4591da890014d4064ba1ac21d2aa454a2a08002346302354628d148988000db0769cc6308e4680025d5354689ac63245476b0928d37958938354ad5b8b12572a20f6989412684d4ba81b83c5a8c283407a51231800535, 0x5f23181ea5b0012e95183a0b49a41cb0a05e0c97925b0014d4064ba55435934a534b6bd52ea5416694c004ba5460c019af2606074102ef5ea0025d2a303c08577af20009752a2ea5a2a945c2ea0009752a2d194eba8004ba, 0x95a938354ae5b8978004ba4bc90127a555ec945692455565c12f0000194d65d0665128ed614ac95b2b8b72aa1ac94d22a554a2bd8005350192e9550d65d4a8c2d2694a696d733030740f40e8205f294c004ba54607810a5b, 0x4a22c92725a5564685bac94920025d25e50493d2aa894a334d31a459a8b7186cd14aa00127a3a512b703591b4eac3400535974979358b24b4aad690b75ecb253391a5040025d535480a095525e1889d175ac248b2b128d37, 0x492a0934a461489214325b040c0d23000492169240a40daa112681c1662e17354611cb19410009754d40623a1ac9255183a552c640f0394ea91c4525e0014d4060d61649d0622e716e4d547a550014d65d26b4bc95524a3a, 0x492a092311b234afc8cae05b264d332da5a6918005359748e93a0c4492a8d55abc57cafd2f0c654c5c981a8703a9193483005c0e183a460012ea9aa3a1649d06224954695555abc57cafd2f2a65880781828748ca08004ba, 0x4d69a81e26806ec606b25e064a446ea390d0a944701a51d429462b52dc1e93ea7b59e4d52f000472938340680012ea9a80c5469ad3503c4d00dd8c0d65c8c201002d5223751caa511ca395aa774bc000065359748e8590d6, 0x12e951a7b4729151f8b62e0aad3d800a6a0325d2a34f6a8a9ba3c10e5c03325a5904749aaba4f60025d5355474e975a7b0000325d535588b7151a6b4d49a063037078c616a1934bc21d212455454e92f0009754d4062a3, 0x5a89ed410890daa314f91d5509f40d82026aac5422ff5265b92f0009754d48ea5a59eb049a916164a4c8e80016a47099a9059e0025d5355469452ba3c54cadc3d87a622a7d59a795a23245c27253e0011ca3f16c4755ba82, 0x3261b54f91d6120c816b0e594acc8e2d123a0025d49b5469ad352685509f40d820504bfd4f800a6b2724fca1566a08004baa6aa8d2d26b4d49a01902d61eacd608b5232a413d800974a8d35a6a4d03196e2c44969796b993, 0xa6a97951a6b4d49a063251a1a1aa9ba3ca724692d1709364741b83c11cc606b2a54e42d40d2c1504474004baa6a97a8686a47846a9bd3954696a4da7b23ab188e8009754d52f06aa6f4e551a3c23496a4d970a1a9ad35268, 0xa7298c63170938a353cc9f5b0310b74a194550170ca39481a46c0b4496ad05b25e0012ea9aaa318c9788ea3948a8fd295394e04692baa62e1270b928d93ea1c34ad82e631250ca2504b82a04a32312915a0d823a0025d00c, 0x4af3085b4c34973108dcc594a2d174a9b05a9c0004baa6a0315191d49c9451fa5248a98d35a6a4d09793a50f4af3085b4c34973126295e4e021d5d037078c612f00051a9e43496e5c29c0004baa6aa8c8ea4e4a28fd29245, 0x194d45927418835951a55236b6d3803a4f60008eae1596b412f2e354c4d5380002e207981a5e0012ea9a80c546475272634a29169ca5e4e0acd414eb9cb3aa7391d0012ea9a80c4bca8c8ea4e4a28fd31a6a4d03193a50f, 0x6260c96500001821c4380060857a58a6220caa1490210403141813253ebb158800a6b3494f80020c35d312341673915b2a51b6988002404fa8d18c08d518a34522340004186bcaa4c49251d24694c9ed5e2be166988004ba, 0x59e2e15f0b54dea5e6a27462f276504a2946b494ea610b4b7d2b119562a3c3bae94ac0018202f060c4d748009749592b0004dea5e6a27462f276504a2946afd5eb06556b494eab110e1dd6530c0780f58cacf00016819b05, 0x12e922c9d0014d656c9a0014d6564990012e9612c20014dc45ab1632c341da499300017fb191b62311d30d000c101d03b632bfc0003911490d5880097490d218005e4b195483d552001824bb5d2a74004ba4be97c00316, 0x95ca8a55000a6b2e9512a200036d824a895cab6540001885b81da4f55a0029aaad188310000db62b2a01e8334b6b9a54000608b198aade07a3181da4f2e6bbc1825b5cd2a00025b5cd280004baa76c3400304074ac586ab1, 0x1b60ed27cad000c108b16e4a6aa81dcac0012ea67ca8000c101d3195fe36d1d24f5ecc342d3054be19e50030066bd5792c6950be8102f200021d4bac293326a5449d9549465400010ea5d614999348e5275371181a96e2c4, 0x1939e67800a6b3aa6700097539660800a6aace58000574b445c4a754b29c003066282e2560004c4371522f200126158adb000a5d6149993527545b04074ac54428a5e40e6543050b4c36574ac95ab6d6d1930d8b8158800, 0x9b60025d4d89b0001822db0748e97f83b072c142d2f24e493446b0d0d89306ccd59a4aed5d2b258e0c09ba9e9c20013a3066285ba69cd5000471702e132734c003165e52b253cd25e40018bc9b960a0a75cc199d33e69000, 0x1900029a8c81900018203a1b72a58ca749b00e653305a66aec2d3005fcbb6a181c46e9317308a2e80c13fb155d136a6dcdc9bb37a6fce09c5398af27d5742353f8004f538e73000a6a032704e00012ea6f4de0014d4064db, 0x190000643045b64de692749533853928c148320003040749017f83b072aed8285a4702914627a11a5795d137000c101d28d9c236e54a7f6329d01c88a94cc14642bb0b4c017f24d47150cba01c11a931732ba1b20c09ba9e, 0x3261b57028d0d89fc0024e5c29443628d4fe0018203a1b62dd8cafd0723640f2374ea2289b8004f2c101d0db632bf41c81e60a1680e24d470be142088148bf1469751149ed3a888000c116d8c84fe8e97f83b072c157905a, 0x2386ea389c20008eaa65c60c12c3150012e89ab1305e4cd2c2580009c91d279526a653fb04062bc9622e34e0978c9ae05e4001822ff0723651ba980d8bc8004a92dc8e9392994fec10622ff0723651ba980d8ba00027f, 0x16cb248dae14cf2948cae357a07cb895e604c0d53a593740f1542670012e924a6b2680c417b139cc0008ea7962a07981a8718e07552a4c22e97934800974474632c4060961532bc57c0798181d4d21681c4e15a8b5c8b917, 0x5a492535a740720ed8cac55c8c60f94ec5b45b9552fc2360812aac949a2da852399d8000ba2a82bc4715ecec0012e98830e9aec466b80023a9a5584e84d200155ce65c6b129991a4cf3a00026749c99c004ba23a9ad2d2ab, 0x4aab245b23954a2d46cabd54e5788c259040aa13b88e0dac641da6806eb0c9902d54342c5a00097496955a6b476939288b659246e52ae1232af4af0b44b2a6c994d75a01dd468694a40e6762a7064074102ef1680025d2ab, 0x1108e9392ff0760e573afd60a0c40f01c5d8a117f0784b2a78440004f24dd1d2595fe36552aa420c964002e84f28e9392f222ca5d8ba694b2bfd820391b2c151ba4c0b41b126a590002d1412590012e92d2ab4929ac5a11a, 0xc101d23a5fe0ec1cafd60a16a6281c98d2b263aa4548000064c45420029acc3536000064c24d20025d50f4b40018203a474bfc1d8395cebf58283103c071762844b29d9432a519696400078148bbd398cb4b20018203a, 0x749e4442591b72989bae7632bf53a25a07207934b0560ca6c2d2a16292b004a37498954450314eaa3c8c8090009953311c4aa0014ba796080e9520db632bf41c81e60a1680e4ac5f0a111b8094ea46d2a80900003004809, 0x974a8c0f0c65c60c49aaea0420f57c821000b29500880009bd4bcd462cb3c5c2be16a959583044c21692fa9d51e4656f993552b28198320ee96d7800903ab8c198006080e96d8c84f202669261072bfd8ca3a1b602400304, 0x190001822974e836e54ae75541dc04b1503c0754f888000b8930b044dea5e6a27406636e54ae75eaaa83ba5b012c0d8a81d06600019a6f52f351822611101dc6400954c0780ea9f0660014eb040ee0257182103aa7c64000, 0x66220642e94aa9512b2c45c607a68a59066001820095c60754fa59000c101caff4ac00137a979a8b8930888066c592aa550009118bc9b6282e15fabd2bc9540023761b341220009749111b8006081dc6400954c0780ea9f, 0x5d21f14502100095819c9b62e9112a85a60ac116dae354c0c17482f042bc010800974905208004aa0ce4db17488c116d8c607a1698281d040be52b00006726d8ba5593ab729b86a4aa0025d2634aa00137a979a8b8982261, 0x3b4000061da2e600010a4f474bd81980006608410800936c5d222556081696db0518c0f52b0211b7299554a90cec057c81e042002a18200ce0012b033936c5d222550b49052fb05608b6c1081e53ec0c0fa4f2e6b7962067, 0x12e93526300097d24a534812a52da6100008527a3a0cc97c005355d696c0002195c9640002122c95800021488954002c85ce5b9220000194d4670ce000084c6a41000084c4188000084bf17e000b21498db3d2000061e9, 0x4c69bd58a424a222d27319a1a0f06cada564a96532a90012e921242000945272a5a1a3658cab91162d51e2a4000a3d3a25a56095caf2d298a9a550a9b5460025d2574ae00131a8f0780dd8c29f0012e93428f0012e935a6f, 0x554b3d6800b54893a868c960150c102cf0012e96c2d0000aa58bc9c93f349551705653e15eac89e8b2654ca29472c55223947ea35291061149c94cad90d8b3c004ba9e4b24005350193d564000a6b3d95e8009753e559000, 0x974a0140000974a05408006083253000023a3245a4d256290954a5122c9393006a1920025d2604c00008ea634deaa94fad0016a9127067a1ac00648c90009bd4faba546aa88eca95492758bc9b2dcb3d4f8004c69bd54cd2, 0x41844caa63222e9b9701693915d089000419272490354294029353e0ec0fb18632b68458890daa0d428c51120008324e4dea3d31d0d53e329722a70642d56323c2ea22d7d29f0009bd542e59c80b4190b461e4c14f800, 0x9a4ac521251116231272a5a1a1a86cadc960a043db0a0f53413928e11235d5aa3a4ee90c000c5194bdd1d000112c101d2435fec651d08c10f4dc448006080e58285a9f72b2695374862292180020c9bd270891b20e686889, 0xf6c453b800552ac5548001b6a911caa5937272574af93ea0156a82942a6547aa951cac6724b64ee291678000192d5588000192d1548004a28fe4eb179372725749f2dca0a50ca253350251906948a90000c91b6475378b4, 0x9549e52750d23a36d528d94c6a3d378374ee35836a8e9c89f46b0009740329a9934d49a01b83c630b546b2720da1b1468d60009bd8c0db548a951ca4e59ec5e9b86a5b92ba57a8055aa6547a8e56a9dc524d096caa54087a]
private def c_0_1 : List Nat := [0x9452750d23a3246daa51b298d47a6f48422c6b020036b917d2f70645d41bac61ac0016149993490c64a519549e69d28049d4348e8db54a36531a6f1acb95540325a2b145c2681ac0014ca720da1b145a6800090c64a51, 0x9352656125b60898c8ea604d0b4005a6f0ce36d3924e54ac013506da1a22863a915c80c8058001b22291b08a000a31468a44d40008eb042ea32443a421b6b400d26800036c1983b60890cbaa7910e9080029793ab6c6b175, 0x955275289720000848b4d2526359408005ceaa86b4d24ce00124c9da6e9446b24e9300c4352c41ac0000f24903ea5d582ab9cd3a1620872e4aa9339720000792481f1b6b9d5503194cb11339724ee002a1b004d00013a259, 0x5c6a99749355160000ea815c60bc18af15020001c83b5f6a040001d4ee07400277502079248b403e0ed552770002d121cd25b62d000021602c0cb74a903e93d408000425c980b031889dc0001e49207d3b9724cea0699887, 0x5620013508d11a000048305c6aa40001d062a0417b005fcc4d895423a2a815200004207540a682dc31256839516c658c2d954e2d0f92ba5b4471408005b60e40483a10ec654580003aa0524a53516b6c1c8095f621d40800, 0x196000470a45ca9b9420c55200008ea4c52007417ae351a00138ad25aa9d83628c51a291388000424740f8c4600bb56a80023aa8018ae353c9dc63ad20009c58b06c4e49c40002193eb3c00021938ad4002d1572ae93e88d, 0x52ea4c18aee1acc4171ac42600752f2d84983580002123aa24332975852664d4ae55ab618b2a051a0c46b2e35889796e0005a4a41570ca606c08dd2d8000b445c29000031938a8d5a4b553b0cb4e20014827350e37465ae5, 0x4e236c9811d18c07c622e36009a018974618a34f92d56302351c03d0ce9bd6c000042474980c44e92b92dc9a58526498000042475388d626007c622e3600bf934031a84a8138800554b9c18b100ee4c14b93000047443adc, 0x49d4348e8db54a36531a8f4de0800d8675c8bdd404a19440c81ba93946b1a5886d53e9c86c80023a319388db260b61738315c6b118481d4ee5c8f926f2e2a1d8c2dc51a2386e2382600018203d0b4b9582820502b7000021, 0x5bb5095226f5528f5388005fc9d12cc9a932b0a692614b6c1004ae354c0c574b1360a4cc2d23d5628e03e8d947a001343004e89664d499584c5d5aacf9a496d3ca611b750948aa0260bb804ad01b23640024319294655279, 0x11aae91ea6f548b8c1cb1958a4d94f2a51b49d51caa4000a993a88b4ea00253a9e16a36952aa50009d12cc9a932b092daa947a8f4002a011a234003196307c95000004006d82a80000bf9802680169d12cc9a932b092d8db, 0x48276869a554e8959520e91e6e256c000a6a3a474800a6a030698d30007a4bf1884825cc672554e8959520fb1e6e2552800a6a3cc79800a6a3ec7d8004e89664d49958496d30a790174cd38ab16009a17f280a849351c174, 0x42a25740002fc621209da3c6f40b9ae2000084b72df0009d1522565bc000bf1884823cd6c2dd0003a47db895b0000f4aa5482620bf2d87a078c692554e8959520e91f6e2552800a6a030690d2000030f19e30007a4bf188, 0x60c471328004c0b7d752eb5e20016d2a04c07a41caeb4de0c4182ec5d600124ada5d89981eaec00008524b0418d2816d8094cc199760005b60e5378095a65c03bb06628c41871363a2c4575800974b4d6980004231175000, 0x85300c42dc9957a8315f40013028b5e4b6c1d3190729bd828092e0c188e05a628bd4002600749bc5a281072ae4ba3182387c95403a000b8d622772e2bc8002e15c064d45800042925822db51602582af62e016932b14, 0x624c4ce8c980000848e9e94f245a4c03062abccb92f30013a158498000c3537b050b4c34002605020817e2a0078c34002fb60495804b156180001096e512aa9810004c09bc0ea495f69545a0315c6c04002aa4aabc57d2fb, 0x505394590003d298175af2062925760305d80017d4a74d41b257000554c3652a48013292538004922d2524a500047579031948000109e94885b86d833484475792f310e35a4c28a46eb2a4eaa29400006d83310e35a6807d, 0x9a49d04424460a1dc048c62e22382d2484760005911d2e2b1018258556a993c01e2e20025d11d1649d06223b4e01988da8754c078b8800a6a0325d11d22c2c959ae153493d49ceb0633a971ac403e5c58181e4a29169cce7, 0x4c12b97616e55529e52a6a01329165a446221f5230000429256324448abd927a661b60f569b194880012024648a00163291492c111db10060a49638dd48800010a496088ed4badb16494d200c4a788ec0002149297c6da61, 0x1b72989aa46556af8442bf238320000215d85b95528922c96934a9b542c3652a4d110320440006289bd82b0695802662ca4167519220c8000a5c6408811000130246604bb17aafa062aa81993594caad5f2bf23891800021, 0x4755301d4de319828385682395b95e148168b903303eabd2b2e84e89a93703a166a3526ad20db5145980022c925378c89400e41da466322201d03a00032250304012b6c4387748c45800021940475794a418892419a53, 0x27e0013a26f60a4580485a516a3526cac2a80001883b03ab8ca60002e678ced13f298551db93f000c1121a4f000a956eade5beb89550b326a001742565bcb7c19a60602c31868310740240e81e498b1143cac2368e0598b3, 0x9bc99a7024d4708f4b788d4deae9372504fc5795b27a9c7389250d818cc641c8d80009391c86d4dc00010cdf4cc00010cdd4be0025d4fa4b0000064fc4a6000109542a80029acfd2a80012793554a36c9f83352e53043954, 0x47aa345ca4a000aa978a60a66bf934300012bad37820072935502b9632bd062aba58d51aa22394fc2e45c800194314ba16f52a8f4002a44e89664d4995849852da790174cd38b004d0bf9404fe2a894d2c4d89b536e6e25f, 0x10e1981d2664e2000108660cc0009aaa549e4fd3326e0740cd3a4a627e00130266062bb17aa6e0009413028b5b2b692fad31b89353300051a9301ca5f0009813781d502c058024a5fc940002744b326a4cac24b73486c0ca, 0x4c0999372ec480bd43c07c51000138a97584b6e9ba8a5112646349d9349641d2891b7260198d60621e171b0703a0e182878000941412fb4ad34945ad95b52a1448004e89664d49958496e692404f20246c28d5aaa080025b, 0x1b69096fcd3532a605c29800036c43aad4f2ab80002155aab40052480ca9400524a590309f80054a4d49fa881b6768f1973548a548ea4235e674d43e726a001440db5480ce568315dc0e971a8b51a9dd4ca90194ab94a800, 0x5c0b143eb1056e8d91e0b55804615f0000f81e9352b700008534ab30000867a2af00036d27aa423a908ce9af2e6768e01cc7b2ab8000219f0a64002994e49fd390005a2bec6d88755c9e54c2df238a658b0b85300008ea60, 0x4fd2cd6580005a0c9842bf0002d18b2904fa3691ca8e11c2246d000042a85258000420e8641162ea324438b41b6908b727262ca413ea6a0d2c5d39a7e20c2da58a5793927e50ca29464180024b46c1a43480023a22927ae1, 0x4e80e83f0000f01f15c0004920c48ea604865d5210db62e21c05adf5309c93eb164d49fc452c50d23680530a0fc001822434f2c594827d5961f80d0a451c1ed634b34f48f0472b057002805000a6a0280500060890d3cad0, 0x4262cc5800608474ba874392cb9a6acb5a00001085d5960003f3044a29388e97557017d65874392cb95c0007def0c8a2cb0000842f05f00017c2f05d8b6178003d069a450e5bef5700003f3040600c419ab8480916532cd, 0x23a5d537a8f31618c15b301d0b2d9bae200008431863000f419d2d01f20ad6e800a6a3e47c8000425f5680000fcc1128a4e4dea3dec9c1048ae1cfad078662c158e866ed04852b80014d4740e8000e0d9d82c05725815800, 0x39e0a815874392cc9a886302a0018211d48436d27aa42ea21d6fa984fa9fd8bcb30fcadd2719d4dea3cb9add3160ac7cae26887048a3c07dce7c8502b000c108e9750c636d27aa4484674199735c4de0122cb780b8800304, 0x532b2557ac857aac15f0691b49fd8ba6f4c62294790651ca7c6babf47495c5aaa718ebbe59ae60fcadd28a4e58046161a5a566a6d25cc698e468ce9af0665cced135a4949a93d28a534ac9faa5452f9c0a8c03551f0b4ab8, 0x57000246c8f4646a8003044a29388e975054f64e082469acb82f82a000c108e97539e0a8c5b510c60a8001cf054cc8c58008f51f11087400149207c7b8f28841580023a9086da4f548b7d8217510e9c94c27d4d4c59572b2, 0x38250decb9f2564ac003086066bd9800090120918b0800120e422316060021e4294223e4002511fc2b87cc2873e8457a12212f12a26341462fd04a0e16a62b8002e24230bd7a00043eb7571000354ae1112dd00124648232, 0x2867247b1cf85ae610e22643b2447b0008510ec7cb03610bd221427286cc80043b850838a18000fc9bc17a8f4c60c93011d2ea21d2100b5be90d4c27d4feb181b8db4e49a98b08a62eadd1b00a1b4b1d1e0b5580b048c2c3, 0x2e70b5cfa1c44c546482dd9226d9d78fc0010a21d8f96061f93782f4c0c20ed2f423a90805b301b6b7cba8874e490d4c27d4d4c58453174feadd1b00a1b4b1d1e0b5580b048c29616d1722545933a8c47e1738984ae21332, 0xfc9bc17a434c036c8e97510e90805adf4e4c594c27d56e8d91e0b55803d9609414d4229538c716c9cc5228362e9fc050da5cc67e1443b1f2c0d841da66098c101cf1f8704edbd91ec0021443b1f2c0d841da5e910a2d143, 0x7b27041243a6ec254388ae1ed0f5a09581d0e7c371221420047e2117e825070b530020006643786a860a4bb01f8000d146d8d8690660006d44a0370e5199085cd9990dc001c93520dc1b8002e212ebd22ac2e1ec8907b000, 0x7e88084a0ae838db4738b16ac00400423842808570007e61ba114201c824c2231b12a001f9c283ec1b80002ba490349ed26a4f4a294d2b27f1ed108742ea21d3509c484b7c6da7251c3d03f2b74a2c58ce9af0665cced2a5, 0x4d49fc452ae592abd642bd4b4ac159abe4aea6c8306916a92d28a8e1b4a9d6024e53e35d1d0c798c4608d2bf5df31d6187e56f2cd730153c80da3dc0d0561d07a09c4424f41516900273cc5c3a0ec278fc1f712b0f5088a1, 0xa8a1f43686a6229343c0369580d8000219ac0d8000db0660ed1c23702a21c15000074ba946a7602a0006d8332e67689ad24a4d49e94529a564fd52a29608a3d3191d49e9bcbaa42548c5c43a9835e675592df4e49f54cb16, 0x660041d94c9489bd82a820b40a8358010001ae6826a10e1ac000db06653182a6f0620ec6303860e0b971972948b117703650e9c43c0d652e1ac3ea95622254358000434d04a80060a9bc6303860e0b82d28d588b8c47309, 0x5f6aee9988d4fa360f92686009d45c23d4be2e48cad41420006d8013d2b796fa4218c4741b02a1429bc0ea8154cb8c104e65e6a151faa20020016e2ca142000f48db5bcb7d2111d94126179a6a5c6074b903650e0d8000db, 0x2560029351881e3d910d2827f4a6958fc0014568b8f600035870b871e00029a8f01c2000109861ac0011b28a4e231a99a794faa9971a855d4b5568831a86bf94693318a8f48cb134d8b5d4a2a91ba1a05880054098269170, 0xa8064270357d4df008884000030420110012e924a6b0200440945c020000798f78f65c0005241f8540d49e527b088a893d000b88a4c667fc7fd1148e2a20010894129200236c6c4305040012b15c7609f39a27a0005719c, 0xe8b60b8084000618c4c7d8f4620c30008f91f8c41860000054491c4c007d531195ae3187d8e926b49293527a514a69593f27b1ee0717009e538958ae5b04f8b4862108e0095075658e980c8840009bc908706ca0419c32b, 0x398701c017000000530135a4949a939e94aab9d2097e4e89667f2de4aca264d1541d23ec6c4995849843325303eac53ea586009a17f11c18a2e4632f254c4cc8cb0b626b5d549341ba9f850a4e0d01ed462351623c042186, 0x1953486c13700036d304a616e9d155ca9074ac09baa651a9dc638b700000530084316c041d19f4cc9c56f80961a0551c084000085302db46e3118699f0009d12ccfe9345524cac29a494d442a44b0904bf0e91f65c0c5800, 0x9352656125b9a54cc9b800348b7d812fc50c234d2000516bc575ada5f0318f91a400094130137348c3145af15d6b697c0c63e44dc0026026e9552801d03cc152605a1949357d2fd5f00e0d20004e89657f49a03b265262c2, 0x4ee4dcb7ac34b4acd4da4b98a4c54f4b24d81b417292622b5183135a4949a93d28a534ac9faa54531ee0718a3962b8ce13e5b02b47a8c081e80a101bd25e6b9d33dc25a2b4003a77ba4b897c9625e001301373489d12cb00, 0x2df31436ad45864c41729e15a1d1710fc2931991148e44c878c89d081b0e8ff1c13eef2c56800002bed2aa60074998598b7108b7d44a970ccc0404b0c2e4a1c520e92fc9047d9704d4a340eb0d958c50633050702357e24d, 0x5ae4643e8004d436c19b16076b54632791962543eb1161e7443e80010800530135a4949a93a55602bec1d2894cca5d2d2412fc2cc332df618acc748fb16e02446b0d03a9dcb929b1e031946afc958c518293750e92d26838, 0x15a301199f192c574dcb9c15a0024b95d372ea8600008ee255109e68fa540d639a15a0023f150358ea04a800a267cc42000002980420ad4e8964c5c9a3d32652b2c21b096c3e8010009a83ea8911a1b176256a66ac45caa6, 0x27a0024ac93466690002411f749293479a4e3c09e93d0004bca8991000794d61504823ec989511e0629fc9510004d50898a0011ae34a1826a0005719c27c75dcd1310011f63f22125e0021142015c4aceba022762b465800, 0x4666d80020845d0e8a88004e89664d49958496e692790174cd342a41b6a2580174172ac5531195ae62d79133616318f497e1b01f53eafe1d200497ae22a06b0f293d2a34728a5163e746605d1a40746e431a42ba7c0dcba4, 0x3af12a01a2a08a000f2209406690f300041325e4b2333c800208c0b15c4ad0195127875e3a9b62ba7c0dcb9c3a00023dd1ca29458f9d1982302e8d203a365463a9b6925214ae9b946721cff425278671d51bd00125649c94, 0x4b326a4cac29a4a906da5b4f202e99a68512c00ba0b918cac5531195ae7c95b0d80fa9f57f15c370d8cf88008ef08d9f93c15a300eba3080627c002032a21163a9b6924798ae9f03728cd0241a2f617210b1c278ca5ce09f, 0x670cd4b10458ef1ed894fe2a894d2c4924668123c41a87e720c485c5b0c70690110eaf0cf88004e89664d49958496e692790174cd520db4d0a2580174172a986c07d4faac4bd85c842c709e09e3e3258ae9b96c627800274, 0x89475d1540308a0000093d4e89664d4995853492da405483ec6dab14f202e99b004d03603ea7d5125d05caa6316bc899b0b232b5d899344fcbf850aa918c375270685186e8de9d00861ec588e63f110a1d0541d27a52097e, 0x2e82e43ea405e462d58aa6266c4c9a27e0f62c57f1195ae285548c61ba1a1461f256c939859ba3d25f920a7d1f63a40093d37a740fc0431cd0ea21054670cd4b10458ee7904f97b13d0860b9a43e24f0ae1b84087c11639c, 0x585349520db4b69e405d334d0a258017417231958aa6232b5cf92b65e462c99b13268c2d7f1ba1b01f53e80108b00603a2e8162121142015c4aceba022762b4228004e89664d4995853486c25b54836d3c80ba669a144b00, 0xe6f241187027a0443abc30460013613d6386c02a37827a001ad8e91d91609e8000433dc6000045e69101c9792c8cc568008162121193c8ee10c5689f18075c2a40313c8c2023f541e27c004277e47e04f0004e89664d499, 0x8223002193c3ed1082732f64e2401a800845046899f31800009f19c3aed85cd09006acbc1a8000421843080046a0e80fafe4d0c01402744b326a4cac2180af5642af59300e04c5a15ac21818fb1d2d39a5b8902016c69327, 0x170b0930a5b03e10c5ca68600bf8632a6948bc9400c529c46499ad7626c498588d3e4374e8aa95a89391ca6f0d01ec272354da9b0730230c25a59385b66a1500cc272860d41a090020f45ba811020002229862d244031035, 0x18a285548dd0d08d5272804823ee1193c13e670afc0e806cd45685413c50cf30108fa61a3b2d8696574f81b91a42b00a3a4028001304113f1168f9c0e80702456b086071088e03a5d89d12c97e48295a4d2aa5483624c8fb, 0x5a8bb0c30610465a5b5035000084870230000053a259935265614d25483a52d8db56262cf4a790174cd802681b01f53e97e5125d05caf254c4cd859195af02c422fe374319899343e4ad8659918ee9013f07b16239821845, 0xe6438004d24f2c5e4d96e4929bd67039076c658c2b95b27c96d2ba2380e40030890227c0043a8027d82d8004e89664d49958496e692790174cd30aa41b6a25343002e82e6522b154cbc899b13552360631195ae375271f2, 0x13e3ee0105b4c61049e1f6650f440c8286c51b8ce1952be43da592f442534d48f78e0eb1c49ec15312c5480021e62593c7c0c243c00402704f207b87025f1689e94e0007e601c09610c0cf22094526909e80025272993c7c, 0x1bc001268ca51a2a5b9075022f91e09d70e108a898a90006700715f844d2e8992f1eee259a0a91520029a8de1520004f8fb80416c8e83105ec4989a810824f0fb3d1022438a712a1521040024d194a348c8c65ae7c96a316, 0x4d1f63f12f3124f5e4c450e144e2d0413ec3b0ce3386e406454800845044fc04100027c7dc020b6a988eae30620bd89b123a2a445c25f232b1940841152065a633a08e0f87bbd16943780890829cca09503e0011fa3e9c8, 0x326c48e8a914a2198632c63e48d05c0795060e46cb184bea302f88112130667cce9d69893623560019d3d2f3034a05208fb07c13c1312f27af2622870a27168239f61d810454b3833875c088197c8068004020b627c7d84f, 0x1d27a4bf1918ee9013f07b162398219f808aaa46ea4e1429bd402411f73f8aa2534b0658b112b66adfe074030a80649507515a2781ab78286d2c0d04e0340020105b13ea988eae39cc8fd248314de0bd8987ba6eac12b2c1, 0x3cc0e4c34765b0574f80d2158ef41f00041cfcc9e0100720024b497466098002744b326a4cac24b73493c80b54836d44d334d0c00ba0b95e4005588d80fa9f57f1ba18c62d531336164656bb132687c95b40b10832c0a1be, 0x878ffc0b09e00000a744b326a4cac29a4a9074a5b1b6ac4c59e94f202e99b004d03603ea7d2fca24ba0b95e4a9899b0b232b5e058845fc6e8633132687c95b0cb3231dc22a404fc1ec58aa91ba93850a4181d00c56943, 0x2ba7c0dcb9c0be0000a0014e89664d499585349520e94b636d5898b3d29e405d336009a06c07d4fa5f944974172bc9531336164656bc0b108bf8dd0c66264d0f92b61966463b9f808b00c1f0ad85a13cff4914387f60103e, 0xbe0f8000ae3e7096122020340013a259935265614d254836d2da790174cd342896005d05c8c6562a988cad73e4ad97918b266c4c9a30b5fc6e8f497e1b01f53e8e900302c420cb3231dc0a01a04c0f8571d827817c0a000, 0x266c4d548d818c4656b8dd49c7c96a2345d824054bcd30c08cb48cb798345c20c315ee8c57800a6a030688d1000084c08cb000084bd0a90014d4718900001c1063f63e70ac4080080b0f8f9870001492070660000689f19c, 0x17231958aa6232b5c6e9f2468986522f2266c2d760668062be08988418f35ff0d11b252cf0bb315e000a09354183640002120e34400513a382053a2599352656125b9a49e405d334c2a906da894d0c00ba0b9948ac5532f2, 0x4f202e99a68512c00ba0b918cac5531195ae374f92344c3291764fe2a894d2c411310831ff0d9296ecc6891e14adf9f61c21ee0029a8a514a000061dd1c60028e2744b326a4cac29a4361520db4b69e405d334d0a2580174, 0x2ab20084000a2619a8e0814e89664d499585349520db51296d3c80ba669a1801745d836204c0315e348718f71202a5e60cb70a3ec7d30870c8bc839a415e0001098420e0028e0661c63493a259935265614d21b0a906da5b, 0x6dc3e80053514e29c002744b326a4cac29a4a906da894b69e405d334d0c00ba2ec482c2117a6117329158aa65e44cd893135fc6e89a2780f23606287b4d83fc7d47f70c8a8c64961f4000060831060003206590443800159, 0x1060013a2599352656125b9a49e405d335fcc00dd2a41b69a144974172a9979261948ac499b132689e1548d818c4656b8dd49c314653120f29b689d1c102bb12090e3e4ad91a1089fc55129a581f4d483788f6fcd64938a7, 0x4b326a4cac24b73493c80ba66bf9801ba54836d342892e82e5532f24c3291589336264d13c2a91b03188cad71ba938628ca6241e536d130cd47040aec48243a019f256c8d08416d5a9024690831ee240548fa30c08cb4b6a, 0x6d81bc005351562ac005134e89664d4995853486c2a41b696d3c80ba669a144b002e82e4632b154c4656b8dd3e48d15b4fe2a894d2c0f723c4e1df3b70e6201b707300003040080000ed1e69081ee3dc000212243dc00274, 0x9a496d3caa41b6a2405d334d0c00ba2ec15e5b558c03172319531195ae7c95b0d81ba8d1209085fc6e9792619484cd899344f0aa5270c5194c483ca6d21c0d4419d19fc55129a588122405487315649ca30fa78a2608f06f, 0xcd47040a744b326a4cac29a4361520db4b69e405d334d0a258017417231958aa6232b5c6e9f2468ad930ca45e44cd85aec8062bd2096d2101be08a0c7fc3643986f000698a59e17421cc00066a2747040a744b326a4cac2, 0x2e8bb0c40f370a294005130cd47040a744b326a4cac29a4a906da894b69e405d334d0c00ba2ec8062e558aa6232b5d30ca45e44cd8586f3d6c21208d81aa3186e9f2469044c40f3418ff86c94b3c2ecc688a570a20c00513, 0x1b019a04c03a274704086f3d6354f4308482044418901527cc52c4515e184118cb7082ada908f6b2dc05386f000e14690ab79ce10839a4412616140af0014d4770ab0009d12cc9a932b0a692a41b6a252da790174cd34300, 0x49c618b48230c28d15b26f6173f8aa2534b07ad81b080a806408b7c06a138aa92a6bcdfcc488337cd1c4780023e482100830009d12cc9a932b092dcd24f202e99a6854836d44b002e82e558aa6232b5d30ca45e44cd85aec, 0x4de3167f1544a6961be03509c5549535e77e624419be68e0d4002744b326a4cac29a4a91308db51296d3c80ba669a18017417329158aa65e44cd893135fc6e89a2780f23606287b4d839821b352323196b9f25a8bb1548dd, 0x2b254e1cb4614a14808474408148004454164f62e8a50009d12cc9a932b0a692a41b696d3c80ba669a144b002e82e558aa62323196b9f25a8bb130ca45e44cd89aa91b0375271862d208c30afe3744d13c07b6241e51a2b6, 0x3744d13c07918a1ed360e60868d15b26f8061399f1ca312f6c293a614a8c5faa0f3bc60de98230009d12cc9a932b0a6926154836d44a5b4f202e99a686005d05cca4562a9979133624bfa1cc00376651f08a500102601955, 0x4a69602a01906a1d5df88337d08c11c3a0b61062ec5c88a82c0c8004e89664d4995853492da79016a906da89a669a180174172bc930ca4562a9899b1337c0642a11918cb5cf92d45d8aa46c0dd49c618b4866046621892fe, 0x8221982089e87483877b84196fe49a82300100c3306f84423d3a259935265614d25489846da894b69e405d334d0c00ba0b9948ac5532f2266c4989afe3744d13c0791b03143da6c1cc10d9aaec3103188cad73e4ada7f154, 0x2e8bb1308b9948a9979133626aa46c0c6232b5c6ea4e3e4b50c3110624bf8dd1344f01e46287b4d88d15b30b1f619837988845044218e6032cd4690540471142945c28a0d40c80088a82ca045d06a148004457727701a800, 0x54836d58a790174cd802681b01f53e98b5125d05caf254c4cd859195ae051019a407d044f815d54a115203132689f83d8b13d25f92085f2c40656c0ac1a4ed4118004e89664d499585349520db51296d58a790174cd34300, 0x4b73493c80ba66a906d98b562a25343002e82e5792a6266c4d548d818c4656b8dd49cbf89a27e1429bd85a803d29043ea7d4800041f4111801be0184315a08c9e421847008bd84e032d2c0c8000029d12cc9a932b092dcd2, 0x1bc619cbbc31a413800023822210600438062b41a9d1232b5d790c62fccd42a09e286798e90397a31f86f1863d883de2bf537c0e400421847009f997b41ccd61385406a002088c03f008c0001440669022a744b326a4cac2, 0x5ae285548c61ba1a14624e624c2c62aed3d29053e8fb9fc55129a5800304460023806210218e615a0d43f93c072040bdc1a4668c2494047ea8b90789e020002018ad822210602a582e8a9aa0110ea138081e640912808000, 0x932b092dcd24f202e99a6854836d44b002e82e558aa6232b5cc5af2266c2c0c81003475c08000032051018454e89664d4995853486c25b54836d3c80ba669a144b002e82e43ea405e462d58aa6266c4c9a27e0f62c57f119, 0x720000a2034e89664d49958496e692790174cd342a41b6a2580174172ac5531195ae62d791336163603ea7d02125204a2e41006a1393e33875d0b01990c8881ac66020000a09a6296785cc835000b75000190009d12cc9a, 0x3487990a42e8da87107c7e02800000a744b326a4cac24b7349522791b036c0598b512ac69987d6009a13e974172bc953133232c2d6b81440604097ae22a06b0f28399292191720844509d0b1498cc040001a42ba7c0dcba4, 0xa581480021d8fc8390e42e09c0024a42f924811199e600288a3148590e8982284e8028390e42e08a001529ff3fd04a12c1a3fb49629d284374a60852ca541380047e25f0ed0e8ad8de1140020385e004a8a168cc88a4348e, 0x5f69992097e166358748fb1c2e1c41800020475302423b45cc3a9af33a689f287f000030ef8750014728a516a35464378009290be4920446679952c6290b21c274073fd06a055253e74a212d293fb4aa2985243614800410, 0x8be799044924081140a00015a8aa2504500080d5280102811633052a3748e9106f0d747a90d200280000807f07420c6d82a0d60ccf494c4dec142d06b0001d4b99da4825f86b3cf0d6000150360540003583606c00008255, 0x4740e82f5c623c0003e54036c19883190a35628b826cb481f0001b60cc1daff4c69bc100830000681f1d707c001303010749dd3330c0fe00247c91444148001f9847085010450010bd018148c91a835c6644489a43427, 0x7b276552510780001f083608a3d31a6f0360dc1e2f70360003fa810549bd8285a1060001f08314a0e856250512b4d8a03e00036c1983b0543181003d4de2b0003044c69bc100a5000a80418c623a3216288f4de0f415083, 0x3a0817c8a50009bd8285a07c0000d2606021fc1d01b4cca256fb0261896986afc012074b92b3628670dcb055365749f24b755314af03d0000e80d83c602a813325f5a6c086e23811a06c000db06c0a819aad076a1863271, 0x63a2940000102902c4242f02088a472263fe27a00c2284006822a0209c1490e47e25f1d907c778608281e8db14ac1147a6323a93d379750809082ca9810eb7d3ea724d428c49b1620a39d8e83d00036c198830360a81d83e, 0x7a000008148162100803d9171981306b7f206852a606021fc1d01b4cca256fb0261abf004b143386e54695d27c2e11c26a14624db181b0000686d8a560898c8ea4f4de5d5210440b2a6043adf4fa9c9350a3126c58828e7, 0x10eb7d3ea724f8c585281a08824c738ac8ee098578a320ac740a00004c1645780025e1407c09c6362b00000102902c423f98441ae332223ff238528001b60cc4182a0760f80e8205f20f01e0004c0c041d266512c318301d, 0x4c05d5210db10eb7d390de62c3b8000ae126110738dc1bc0007904c132c686e0009a09a8688d50009c443a601a20010b82634880c5c00025e844528002824d43581b000040008140360f46d83c60898c8ea4f4de5d5212d1, 0x106a252603d4ccc525614b604c309f2384d4694cd0ee126d800a000132354770001dc23077b0423a93cbaa984fa2300003a07807580a666183bc000d133ea281e08c23a230000ee0740d80eb014ccc30770001aac113191d, 0x84b89070009d137b050b43e9788fa0000866a8fa0004bd710f70000500d0190540000800102806c528b88ef0250181a54b21a4a222a368b8a8a080df09d072168fd1f507c6743a86e2ac523e90804626f07cc108b02a, 0x60a168880b26292b18324c23816800021492c142d2404ba9717b1102200016d4d322000010a493269157b2d64c80e08780020e075532e305e0c589ae926893928a3f21c0013526f60a1692686c260a0970d455be41d3c907, 0x6082c98aa7703a9c12f24c5ec31d23a840f5321361120000854bcd01641b1202e15ec44000244492c1188b1359a8ec363095cb3425d97454c9dc2d00048831887a92492c106eb095ca1694082f2e8b341780004231887a49, 0x5e0bc0002f1b60cc17800488925820c621e0bc183106128ec178004923196e24421e0bc2d02f000085490c648892582254470168882611645c53da744b4c555e4e11492a53481d612a6d82aa1993318891170b400010a49, 0x28f0e9dc1cf246e008780034a2fa353871642f8000212cc2c8000145ba0404183c1de0e9448fa4ccc081f24c9588e046afc36e9a85131407a56c0d94b1dc699b481b00036d3025862094c1815456099e7f4a90b400122265]
private def c_0_2 : List Nat := [0xda4393554505f32a65afb4aa2cc7497e4823ecb82974f6aac2d2926132c83f0145ba6dc5130c18ec501e95b0540047b8666d22a892b8721adedff084844fe4fc1ff37f0b5c88e26b820065ad81a443e3f47d1ea32c0020e, 0x5f62cc7d8e96185f920b1407a56d4b82317c32c410600e4fadc3bc415473dd1427874751074020e4000108600c0000060821040000d8100740f0419376023bd82a891f40717e83807c9325624d4ccc091c08d5f85bc04a87, 0x8fcda4410d2392491ef3be7223340d800a6a2fc410000360a8008141ef044423f90200f01d2666043bc1f2894992b11c08d602025350fa60a20c9b81c50e93436d45612954601bf5fa0e17e16f5a85f16ebf444e1f8dbb18, 0x958070ada412fcc09860b35668e126afd50e9a8048e91f6a6c468a20da0e0b824b5f84393dd4598a5bcdbaab05ec256a2c30b53283f29299606dfa2272f86fdfc86b0e50a1f9c6d8d8798cd0f18850d9c398241e2c8302d8, 0x23a98127a6f2ea15d210db10ea616fa7d4e4354513160b4408008000b469114c9792c8cc2d0000b228c82b260b4000008141ee0aa08884046300334095ba0401d0830783bd44a4c26e95580afb07a9998283e52e9687d314, 0xe40002d48b4441ac0048e9167fc2d0008b71650581b00102e0f01004cfe46ca1702800205c1e418099ff0d942e040005131ec00802006a3346802000a3601803000a263d80151800400000810028b74150f781206d82263, 0x15e28c82b1d1040000d9f91540012791d6085d53008748402d4c27d1aa36d6fa7262c98d478010088a401513844050fc4588b41180d8ed3c825835add1441c8410004c036d8211d2ea21d2100b5be9c98b26f4c615c81321, 0x9800e8201649d01d3016189985f0004c0a241d1744b29364d07d9329c5610b20000f87781d0cec003380000201114d1360898c8ea6049e9bcbaa421b621c05adf5309c93eb161aa208570e703224c220aa8a088a45826, 0x932b086580006c098828e719634a562890fa0e868a5958526a4c8cb0003bc0eaed6003480003e15e1118e8cb00024c518364de0f92686c504a254588307a3e98a30227c57446afc3386e5b18c00000d87781d502c005f0bf, 0x600bf98b0203388f46dca646e8f944a615a23449f0b911ea9a5230b232b5c2f9d70be0013783e46e8f8688094900553a2829a4bca522d1a660c153313266388000d519632c0002614624c5f8c01969301d2744b21f64d0d1, 0x9343464cac20fa00144a4c958434000674709346a83617e2884b06c4dea2545a8260c3e98a30210656ca288d26ebf0db99e6ce3d400002a2632e110143f11680d9e41e20001306715c32c2fa38196000710ef03aa0469274, 0x8a08880a000002011148821e219c01513844050fc06b8b11696e81b1ea1f51ba3e1c43447781d50234924274600bf98b4d236e6791e8db5a22e54495b28a23d534a46164656b9dc3dee800a0000ce0d85f90d0749d12c87d, 0x478890d149e9f48f80022093c8929823c0018211d2ea4480024f2204400010f548440000db4c043c0001488a3dc87000a4820a0721f0e83c40020015c208000148ad23911019000006898044522087881415c0645548b, 0xa38fc09e80025447c9383e1b23c89b0ee6464e0001300984d8001300ae4cc0013007c0f8002632600009392a25400087b16254000929121a2c109392700043d3912700048c882df24a0008e9232460009024224600130120, 0x24e544a880029c934a88000ce5380011f1aa4a89383e266288810f12710e10614c2980009810f28e5300042985e51ca3800a384f5fc8ae28c80181add28e0018b0ae126110a00e728c00080055140c70a000062c40080000, 0x5f860c0015311a608001536045ec0014e6285e80015307a5c4001530fe1fc001669525c000162078598000332bcb792aafb166588001e94dc578001534cc570001535125540003c2a6000338db0780d95227446f3481e000, 0x97a64c0018c3220025d4bc318000a724831600093989312000a72383120008918630c000a723730c0008f98530a000a723e30a0006a8bf0fa2887726f2a21b1411552b85c03f9712f45eca595b30460cd31b76d261000153, 0x3c46c984370000c218530c624710d103aa047798b600bf8c89a636e8f4ca99633cb45534a411e52cad919360b5cf09ef744610001536166c0001531726780024f32c6580016694c658001534946540019132664400535, 0x32a658cf2d154d290479452b6464d82d73b87bdd01c80003545f87d144259379510d8a08aa95c2e01fcb897a2f66f8a295b30460cda9a16ce7200015326e6f80045c8ba82cde8000280647890e2986e21c20ca38fe4411bb, 0x4c024849000050dd9bd391231114541ea3d4000f50fa614c30e21a2075408ef316c017f19136e6851e99532c67968aa694823ca295b2326c16b9dc3dee807a800390614c31891c43440ea811de62d802fe3226d4d0a3d, 0x8b064db80002856d6ec8891c065111bd86322d0b22985aa940251b3ec81837c182b60000a1bb37a3d64448e4450c645a164530b552804a367d90306f83056c000143766f47a83e24e47c95133092354510962043b5908f5, 0x238540d60b911ea9a5230b232b5c1c9e50720001e1620ce0e8418ef5f60f654a894cc43574314470574a80d514627046afc3726b1b583d00056c0a1bd36f21914c8b0d689827c250b66ec0001437a88a45a2954a0128d86f, 0x91f245111d0000728f4a664dca541d0334e9298e5000394b792aafb166728002410283ecb11ca00147222c0b14a240549411c2359c21620000f0b106790c6901ea744b2a265349a1b12643e8e25848f80ea811a298568b00, 0x3a02551c24d1aa0d85f8931381b145a6f512a09830fa62820d8130c27c540469ab6c2bf09589500019c3ea3747c388688ef03aa0469274982c017f3169a533cdd19c47a36d68cce1724fa75aa65c62554ece612a0010e21d, 0x9a46e8ce1a947a36d688b94944f86308f54cb8e523132689f9d454429a254000674709346a83617e24c7706c5169bd44a8260cc5041b0c27c52ccd1a56c0694001fe3fa148e800015c0522b22291c19c27a1e84111497a02, 0x948bb185919482b5ceb8354183846b40b1202a5c20b90000522b22290c8a64722685e19c570958030e82d9fd0d67422e45d85d23e46c1f40a81e3ac73442836022238bc6943ea3747c388688ef03aa04692484e8c017f316, 0x17e24c3628b4dea25413061f4c5041b0227c2357e19c2688786ca0c8026987706b6e22e4000d588a4bcd6150138d849a000a494703387d46e8f8710d11de075408d24909d1802fe62d348ce23d1b63ed688b94944f847aa6, 0x6c0029a8ba174001114864532391321e1b2832009a61dc1adb8c25128250000fb4834700a45644521914c8e44d0be22c0b14a240358a9282fc8c38e17084d000095a494700a45644521914c8e44d0bc338b94709346a836, 0x4e8c017f31647a36c7da895d8904b121e8021ae12c244040d8000b912b4928e42f02915833a3849a3541b0bf0d8a2d37b05512905410fa1069557db026184dc5988d0125c87dafc18ca1cb78385a84d0799881285805d385, 0x85c131a44521ac005321b24d6925268f71e415d2841a74294bfca574b698d2ea5f4c033800078052228f725f15a17a2291c0e514c0b3947fe110cb06c0f0000148ac88a4322991c89a178951720d83e8e21de075408d2, 0x2b6050ddc2f8ac0d9111ff07c49c8f92a8a121a128d545213e05c1e0ce0f07389310613c001301b820c001300880f00003c02915a17a2291d1411321e80219c35c8606c8a41b0000291591148e44c0f10f4013fe0da0f036, 0x42c8ba13a068112550fa1c40f02637c5740289d14415128000ad84f5ba7f5131ff84a20e1222940525204a1f1ef0210f2068742340001409f22e2b22936f218278002b613ce82223ff21841a2909e00212c2483c80841800, 0x23e4a8998d51444089c08d0003c40251b0de20a0c8b900013d6e8f10290c44a22912a830599b807c49c8f92a266354511022702500051c7f2208598000290c4ad84f5ba7f47889412a8328e0071280007bc7712a0024a431, 0x280ad131ff875096120833ee80914c5d8132517a2068100ac001fd0290c4158948434729220c056000fe8144047fa04c575e87de0143a4482500002b8468328e02b00013d6e8f1028236188941728a44aa0c1666e01f127, 0x1114fcc5d8b882c4a0004190c51321e8022340008284413c000142b613d6e8f111a6f48702b8702cd0602b000b740a1fd0568790e43180484113a2487912c3a20ca391a211a183fc7de1802b0000ac6c8670040ac001fd, 0x5987d8f700059848090000598708e1000116110ba00013c15a2291d219132298031dd0e12f17200027814917159149b790c2540002b028b74788f509f470468f712b0244a2299288ba00bf243885a3f40841e8523684f, 0x2541249a0f81aa2584e0ed63e4e0001300a04d0000f72464409a1372706bccb9a27c63dc001202704e00000c3aa4e0001200ea4dc001203b44d0000f73d25707d83a32c6447b8002a6a207d8001c22407ba41152359c20f7, 0x30a618c48e21a2075408ef316c017f19147a654cb19e5a2a9a5208f28a5408c9b05ae770f296209c000a9bb92c40009c0d517e1f44b09c4de544362822aa5703f9712f456ca29503406adb296000054d8615b0000f89391f, 0x7c49c8f92a1ee356104222c02b8498e71580ac001301582b000130080580004382828442900012a13d1148e05689a00a1e172fca432298ee4bd074610a48763c01488c13a46c0b4162e87bc6d42b074fd4044471249c160, 0x25449c1f28f841088b00ae12639c5616000043c980b91ee000a398a1720008783312a0008904f09e0009008709e0009284e09c00087a9309c0000a02b09e2551148e90c89914c017e48785cc0b8ee4bd0746109c0d82928f, 0x3266ecc9800a6b2f8dd80036eb3cdb800043278db80009ca3ce31c4620c381682d0004c01682d00043c9819734a0003843e62cc0c8005514051856c0925e61ccb8000a03e04e32430e000901732e4000901d62c40008f8d5, 0x4a48d91c8b539429153be55063059e9d002c728001af03120ce8000a6a3046080021e728e50001a8045af9ca0004a88e91f1aa228dd80021ea38c980031864cc60003266ecc9800975300dd8009752fcc9800326630c6000, 0x8965049b9a205af5cde1c07ab284cd80f36ead4c62b04aeacd5f29b4961a4834c598c64e638911ca2ee108910010fa028842c047c6a92f1380f89a12a24e3e0561ca12224a1189100013cdd92a23e4409191207c47547b04, 0x2e01fcb897a2f64f8ac9823064acd9b6217600015c3e80a2101f12723e35448c3c812c0c4909100043c981461240008f8d5224c5c2704f25449c929102460f84a91d51ec121f4051084bc7ba0e2c07e0b145a2e4674d2c29, 0x395338e5000a6b3a4e50002a6578af000879025818ae176614c31891c43440ea811de62d802fe3224ad1e99532c67968aa694823c9f119360b5cf59d73366f0001b32b2e6ccd80015c3545f87d14024d379510d8a08aa95c, 0x31c0d1e539e2420d00018e9092092098e00120e421cd39a0007799132c55c299d267834c298005a2c0cf59593a475000153778748001661d83b0000e91d9168760002cc398730002a628450800246740e80002a6aa8e8000, 0x3aa04778d2316c017f4c1322578629ac47a6566799633c728e82d118cb8d534a411f3aca829d232a71899b09ccb5ce8a3f142374f29310f693a110b13f010c730ec8b45f8ea429896504c50e11ac12d9b0120a650e419cd, 0x82d088fc1d10002b8e69cd0003549589327cd84e68002fc6022d18000063831b7d0c60001096a31c0009098e242000c74b831c0025d535972638001212420025d4b7242000a9a551d800097a0e87d0144218530c624710d1, 0x50e5bc1c06d586b52a290705cc2417a9259b32a658633007361117c1e0c0c501b36fa0d00040587c212111bf25f0a4a098a1ac718e91d11d312de20f039d20e420fd1e0000b30f01e0000b30e91d20022d51389a744e9000, 0x2aa570b807f2e25e8bd95b2a0608d598339a3f400084845064fc45a85a80d0e1ff916ae0488000570fa028841226f097a0e0683545f87d1389bd829510d8a08aa95c2e03b03f9712425e8bd95b37c540c100903c6acc18c6, 0x25e6004889100047c6a92a24e0f85709307839c561800010fa028843784bc488fd1fa0007e98530c624710d103aa047798b600bf8c89ac47a654cb19e5a2a9a5208f2a0464d82d73ca4c47e8001aa2fc3e89c4de54436282, 0x3226b11e99532c67968aa694823ca8119360b5cf29311fa0006a8bf0fa271379510d8a08aa95c2e01fcb897a2f6540c11833587347e8008ef1d62120812200015c3e80a2101a0fd07c49c8f8d51230f204b031240d000084, 0x32a658bf19e5a2a9a5208f2a0464d82d73ca752148f9282628708d6320e20e6800042640c80002cc40480800a6a4048080091687d5c1800004bcc00fd2c000097c222c03f4988001fa614c31891c43440ea811de62d802fe, 0x5ea4966cca9963c1818a0366df40680087d014421313f1168bf16025e3e4780f00000840680d0005985b8b700054d7d9d50004be1f4051084c4fc1ff8aa87cd51018b43a4c29863123886881d5023bcc5b005fc644af23d, 0x4801702e000030f682e0004be1f4051084c4fc1ff8aa87cd542d8b43a4809cd1aa2fc3e89c4dec14a886c504554ae1701d87543f9212f656cbf19016e6f8c100903ce28c18c650e034be1ac0701b561863a8a41c17309, 0x2464409391f2703540d9a54065c8cebf4300294a098a85c4dcd121f0b40b8da3e606800015c3e80a2101a09125e4c4fc45a2c1065019803ff1550f9aa01a0b81f12322049c8f97233a6d06a8f734b0a47c94126e689f300d, 0x28a259b787c0001e03e07b5ccbc04591d06292419a4048a36e53315524b345f0fa4bc45c3c00046c1e29b8314920cd30a4506129966a740741e0001664f63dc0015329c434780002a6c044880087d014421608324c49783e, 0x7e8c0c501b36fa0700002b80b0f84213125e5820c80d03680cc01ff0680c14918930460cd60d51380246342e85087cd91ce910df51608b02325e4b3c777e4102c04219a2f81800029cd005f0004588b64ac9740622c000d5, 0x4e93f8180000570fa028842627e21d00d068580979701d80e8ea8910fe5c4779552b8ba05b9be60a3c09097a2b60240e151312540632871aa270c10380da60ea28f720e6b0b7b0905e18d6a07837f328be07a9961f0180a5, 0x2ab268aa0d80b01f5611851c434530a535a24700ea81086960a819e600b8d534a411e6b14e9196266c2732d747e7943d9d4162fd0730a528262870a133007fe1684b0a70a0a29a13b8e780e0000b12642c000a6b2ac2c000, 0x5c6a9a5208f358a748cb133613996ba3f3ca1ecea0b17e8398529413143846b2133007fe1684b6665e0bc8530370b874a1f71016880843000514d09dc73c14c0002b01a0d21f4051085820c9313f04be1d01c32296418196, 0x3f006d018e92fc600ffc2d41c50e1721f0b4404c80637e8280d9b7d0c6000a098a1c2359c40630000d21f4051085820c9313f04bcc8a59060658aac9a2a83602c07d584614710d14c294d6891c03aa04af0434b0540cf300, 0x5ae75cf599b0680000682b25e0d00e0432e00e8ea8910fe5c4779552b8ba07817a2b6624a81ab1aa270c11830c65144b1a16ca070000340865c01d15c3aaba0778f0312608c192f1aa2703f8912b66ae1f4051085820c931, 0xc61e00052481c518318002601542180021e4000e0000570fa0288401a07204c7108ac0c0d83407c49c8f84301a000d28d5086000570bb30a618c48e21a2075408ef316c017f1912568f4ca99633cb45534a411e4f88c9b0, 0x560ad48b80038e701ec10d0010a617b031d889d0c9aa20800113ab81d8000980cd1cc000a08f2098265910cd0010ae1f20c17c000901e31760028e081116000981870f80018191f1aa49c1f4090f024a8e0810f000087930, 0x8862f455897688ce9b996c17a0029a8bd17a00087b5d3140005f20c3f0fd8be00021e028bc80021e368bc00023e44868b0424a9fcaf000260afca18002600dc1b8002600801000023e3548931709c4a8929106092855f1b7, 0x39609c5eb76356b2c4b8ab1e910cc543f0c0118751d4684d348a16c222da83000021ee2cea0002601182300026043cd29ab000154800a0648694003044a29381f11f24ec0c0e0d51404a82187c0e813c881121302743098a, 0x2be586118ab0000f8dd92322047c93b030383545012a0861f03a0be33a5c85d9a87d00808f06918eab1821064a2939278b55824682791d2f04498b95e51eaa01b9435de5e57304e0fc1e8c9a0c1cc410458928445f092895, 0x20822c4942223afd8b111262e1382795e49e2558206920c31cbc251148ab177a4e4f42d43f1bf2f2b043d2e6230a0d618607acf60078ab77c2f472b3531c3a830b7588625c078004424462039e2443a8004238426645e800, 0xaa281910600004409183e23e49d8181c1aa280950430f81d0d40bb09c2f90619d2e43988210d22e03c248ed12cc80078003760f94791e2464408f9276060706a8a025410c3e07417c674b90bb350fa0102a806e50d060e6, 0x1aa4a89383e01a0ad8181c086280078020f04100d8491da2599000f00047c6a92a24e0f86c9361dc3c83087800047c15b031aa2801f04324e0709500d0f01f03a08b12403dfc8d926c3b87906101e000879300c018400100, 0x2280021e40308a4440051ca482047500023e3549512707d44c0108b1b225ce901b0923b44b00b156001300db608474ba88748402d6fa7262c93d4c27d4de98c770f2098c78058002603784b800a270a5fa04503622c0011f, 0x57e9454d23a03e2d5538c7148bbc6d317014c283d2835cc304d8816688058002ac03f4351e0c70d4b916607a03e0010695f7e34ba969610010e61320d2be002925262440008f8d525449c1f0491da258058d9a484449c074, 0x224474e202d22e1a40b0eb7cb12e168113cedd5f31a705a000881233444dc2711212ac7c123d738845c0b3e51a6045ac86a0000848b03a19236c6417510e908b727262c2d14827d4d41a4452494fe9bd31a8f20ca38448d7, 0x486c594827d4d49bd318028b544e1116c356c0c8005514061c9797c8664d4260993a83c8b60001b6181843033b4750001da3d462a3fa3135600289c488287de11420404628004473a4768b600022048cd113723e3542712a, 0x2ea21d21b165209f53526f4c6a3c0145aa261010142312639cd5c291b8504ec20c25e1407c09c6367740051c7f51a50c1d800036c1983b6085d443a4362ca413ea6a4de98cd5b032001545031c3560006d833076c10ba887, 0x138695843035ba6940021f25e7763d47c44277c001c40ea689ed1de0006a0f19c77b6774000db0660ed8217510e90d8b2904fa9a937a638b544cb61dd841084498e70886ae238111a6769aac4d3f05b00016c1b60cc1db04, 0x846db162dc008d29de85311cb51af18271c978f8292e34e2075302f08d280004236d8b1e338e831e19413023c9c59c7000c5998055200280c392f41833617a271d86a90c9de00036d8b1dd25e140ef1498530bcef8f8, 0x544e104213ec7e0498e708916e028dc3ee5f0ec1dd00036d8b0028b544cd293d8664d5088f2098264979dd35e304e3a187ee77ce93300aa281911a5000808efc233be000200931cec68ef800a270d1fd1f7845081011c7, 0x34a100ec1000aa280c392f28d088f39cc2f90cc9a8f2098264300400002802a802a264f402a0c4323347642f3ce00184303398760000028b544e14c4739874a269dd08080a118931ce370a09d84184bc280f8138c6c20000, 0xd80018b45a86671c9a89a1e41303006c000084b19642cb16c20000042101300880d867c3bca71885b932af50620c40006c9a09a83b86c0000840145aa2636c19ca4076c1147a634869bcba8874f25b9393165209f53516c, 0x1342663689a000340440c400033867c5a1100022d51386671c9aa181348447904c7ef0ee011df3ed0883b80004236c1983b6085d443a6a4869e4b727262c5b137a630051688005514061c979a83c61b0ef20c7ce334edc38, 0x3c90242d21f8fb1f9108cf00123647a3291c7fe4548b41233c0042284080a118aa8a07f10048d19a000108db0660ed8217510e90d3c96e4e4a398b089005168d41e3418f9ced8c419a3100026a62d0e0a089a1e4d6066800, 0x10e9a921a792dc9c98b16c4de98d478028b544c7b06c610c0d98077a33468032291884bc66a225c50be2b1493b61d4d13e50d8002058cd19f16a281f888a340fbc233ed11227a1f19a00223451440340000cd81606c228cf, 0x856748ee9df110000108db0660ed8217510e9a921a792dc9c98b16c4de98c0145aa263d8978501f0270a4a1126a3328c875a3401909c0b0ee7e21f35a35e221f280600108a100ae1c824c2231b0ee000108db0660ed82175, 0x98e2386bac3264b982006c85311c031a83c63647904c132220019c7432861fb9df3a46bdf39db8acb742b8a2204c8c0300004236c1983b6085d443a6a8520086c8994de98c262434f25b9393161e511d47c5aa26311061af, 0x4d41a584303660768620330011161c20c062000108028b544d594f8062b25230db0672901db0451e98d21a6f2ea21e7a2795905b95ea724b495d51ab02d8c5934a7d5369a95088a0d33145a8b698ca9d4d2390bc46147089, 0xeaf94208000430f00145aa263208b175074324438b41b6908b727262ca413ea6a4c69be17c330620ec208ae28c801843035ba0ec0043385e00819a271d86a90c83b0000841d0c822c5d46488716836d2116e4e4c594827d, 0x614b983d0405060ec209a83c6364260f213275030330066f9c019db4331595c057144409918060000861e45aa263208b175074324438b41b6908b727262ca413ea6a4c69be228413b62b8a30931ce111981ab1b85049a8cc, 0x1a6dcdabb222ce38014333088038113df01c0003030306600010ca000d0f00145aa263208b03a19236cba8874845b9390b462ca413ea6a0d23684527f4c6a3d8ba494de29147251112a686b85e57e8e80f8b554e31d7780a, 0x51e04469b226ba0a40c3e26ea7041209d896cb4e2a100445601dbae1510e61320d044002259351323ca8e15675c2a21fa0d7ef0b0efa1a44708a0b4553fe8924883b0010f5cb10a294ca8110009072121dc023625d9f3811, 0x614b983d28300c58c2e93d17251c9a84c1e426419c4d2e603a500227ce5a860818672c88b38760766c5a1a122190f5b210a044000af83b1500ec002c36c8e7885bc37a84a01d8004c69a8a3935098c58790990671349e87a, 0x1820619cb572ce1d9c99c5386fe1ba3f63f0088000111a6d5c20000042459378c82ea0e947a6319236c43a422dc9c98b0b45209f53508a20ca38448d757e8e834a494fe9454d01f16aa9c5227a582461618da62e31d7780a, 0x2c60e8648db10e908b727262c2d14827d4d41a4452494fe9bd31a8f51c2246babf4a2a691d01f16aa9c638a45de3698b80a6141e941ae64f4b048c2c39414709e9471724d4260f21320ce2697301c0898f0247b0101f396a, 0x68642886364082000109160743246d8c82ea21d2116e4e4c585a2904fa9a83488a4929fd37a6351e419470891aeafd28a9a47407c5aaa718e291778da62e0298507a506b98609b16aee503b041000084641162ea4180305d, 0x7ce5a860818716604b3b3a0823d1ea0180000848b03a19236c6417510e908b727262c2d14827d4d422834a494fe9bd31a8f20ca38448d757e9454d23a03e2d5538182d43059c8c7148bbc6d317014c283d2835ccb04d8841, 0x9404592483a19278c642423502f86d97510e5b939316418504790b45209f5351061349bd3184c63c091ec0270665243488a4fea3d470891aeafd28a9a47407c5aaa718e291778da62e0298507a506b993d2c1230b0c07040, 0x826758dfc4b01c7387f35d022191f3bed716f18e59676ec0ec4e9b18090f4bb80e0000848b26f07498c648db1905d443a422dc9c85a3165209f53520c282130791061340cdfb0be492c781f8188262b8498e71b806000021, 0x190908d41e30442f8b9a0c7ec204ba85d2c636c4396e4e4c585a2904fa9a83488a4929fd37a6351ea38448d757e9454d23a03e2d5538c7148bbc6d317014c283d2835cc9e960918587280a09491341307903303037a111d1, 0x39cd7c3238d2d0605bb1c9724394534238422b9d9199826f19eabdf022170923d26c26c4a7c72030000108c822c5d41d0c910e2d06da422dc9c98b2904fa9a931a6f2083640704c1e42661e03301c0001090600c4581d0c9, 0xca045bfc130501119e8180000848b26f07498c648db1905d443a422dc9c98b0b45209f53508a51e419470891aeafd1d0694929fd28a9a03e2d5538c75df282029bf3ad0f8fc0a41b4c5c0530a0f4a0d7327a582461618fe, 0x1905d443a422dc9c98b0b45209f53508a51e419470891aeafd1d0694929fd28a9a03e2d5538c75df2820292f0a03e04e07737e2906d317014c283d2835cc9e9609185865250887534406241c84850fccd88e52ecf946a35f, 0x3960b1c180a00084d01a29856088005247fe06000021190458ba90600c174b183a19221c6da422dc9c9470b462ca413ea6a4c69bc0743e80a1c0b99978784bc280f81382e43b9f88960621480e0000848b26f07498c648db, 0x5209f53526f4c622947a8e11235d5fa3a0d29253fa5153407c5aaa718ebbc6d317014c283d0a44f4b048c2c39410a61e44d4423d0269738f8270a48753445840b3e502234cc3b5f6b2dd4140e82d2f899d9c104814597496, 0x22c5d41d0c910e2d06da422dc9c98b2904fa9a931a6f01d49293527a514a69593f014c0c8005514018cc3a218f80180002101d49083006a4d49e94529a564fc0c4060445f4641162ea174b183a19221c5a0db4845b939316, 0x2466889b92a24f0f07c03e26847c6a89c157134b919d224c5c271bb12a4758206a05af5c121c094245cdb86920c0180b2b51d6945f2ab04ae9380891a16add5539a72d2f99a680a4210b4050002407b805000042418030c8, 0xa502709a0f8292602949373454ac9f9614420280706920c059288a4326f9408a4e4f409c6983764850d1d01f16ab048d118598b0c3f0280e2f880500021e2241380022048cd113723e354271bb58a45c389c47ae03800110, 0x6446c408816022000e70289060a0000d31820580f8001904581d0c94846a0f1be702c000a4a114184d407000056034078ab229134b91232206761e11f1aa138279bb2bc4a89391e2240f92789523aa3d822a52441d101d27, 0x2c512d5a9784a2290c998c56095d2727a04eacc8c0b506ea6d6194347492c9931098cb998507a37f31c0f81102c09038b2d016715c80e514d0845ebb61bef589492887e018003ca7c46380b00022007c8928f39c0a241c84, 0x2506ba1d3a97c08b09747302200098032016000dec4d0140001580d01e2ac8a44d2e448c8819d87847c6a91262e138279bb2bc4a89383e49e2548ea8f6080285d9a81b20388689726c3b8794a122f08a0b1d136e1a483006, 0x2466a05d9723a280c0f8117207161689e3fe89245ab80160014795e58c0dc27b0423a49cbc1bb224c5cbcac749e4a85aac05824616183e54e0817302b01f058068ab1d5088271bf2c50648f1101ca29a040bd76cf59ef929, 0x1dc3ca0480e876435f411704007d54037286c403f00b0521d99100b00047c6a87a2548d8dda3c16aa9c63b0449eb045b239148a0c9284f23a49cbc11262e578bcac75804617002b01f058068ab1d5088271bf07c02e0c910, 0x85d0a0a08f126f22c089a291c0580300022048cda02e7cc0580021e4490ea069d13fa2b80880023e3549512707c25e072110e80380002b01a03c558ea00c028b91232206748f8d509c6ec9512723c0f9478bb3503644b936, 0x23b19247024432058911a2a4e058001203c009000082354080001102468649152726e6880b01f00122c412b802200101aa59288310b46a01c0001f0ae07802c0002b01a03c558ea22048c0300a33a5c805aa524480e9380e, 0x1e3457417b30c3603e8160007a4ae0fb074658c880f00003415a8f2464409391f254354078ab1d401a14bf48c02b8228e701624c0519d2e40380881f04005a3121e4191ee3c8740482707c31b00c0009804d04800088123, 0x2f409c1400029c54c590270000580ad430fe07c0001f4de0240a815000054c498204eaa00a80003e9bc0481504ec196899604e000a89892382fcc115504860c138002a63e8120000fa3880a81d6000540001d1dec000f800, 0xe86b0a689c6ca0b4000d5606280d9b7905a0006a9bd12c0b00000602c244048ef60a3181c1d50743c0c49512e003cad81e50e1b47bab41aa554bd17103e05415b031400d0ac9b38121d0d614d138da81480003e0580a985, 0x520022680a08a0b0a29a17f23647714b34cd901700000c058488091dec14630383aa0e8781892a25c00795b03ca1c368f7568554bd1710563a80f81524549e94529a564fc14c4d0140b0d082d0520006a82d89a02888945, 0x1fa0ec0048e8c48790647b0e83f41b80005c0180682b844fe60b05a3546e01900000c0ad818348450782d2273540b8000061de0e8781891aa554bd1710563a80f81602a03414a0c05cc0c500342b26cdfc8d91dc52cd3368, 0x3848080f1d2104208002fc358c8388082000148061de0e8781891aa554bd1710563a80f81602a0350621900e80c1703215c4f8958201260fc6c8ee296699b0040000fd23003707e0001ba190771ed0f2108c80dc00074]
private def c_0_3 : List Nat := [0xaa0002897f8b7174bf0510011662e17e0a2000a9d440a00001090909e000272d15ae464270002a6ae8270002a6ac4268000563a80300d0521015292240749c2082e09908a04c160e81690f9aa0800001d8208f72390f04c, 0x4a6a416881d5029608e3005fc678629ba18cb8d534a411ea748ca9c6266c2732d747e2846e8500f2939368512c8156048570e8884d614d3cad95d6b9e0c45dc2e1d379c13c0000c3b2170000fc81c15c000060561141d9bc, 0x1eead01682c89a6f1818a00e86b0a689c2b26cdb501e0014d45e0510000180682b05c1321140982c1d02d21f354130002a55a00ac75122a4f4a294d2b27e0180783a3229641819609f268aa0d80b01f5611851c434565a61, 0x9c6142688f3607c8168516067acac85503c000a9bba0aa0022680a2221d0d614d3ca14c288002a6ad8168000563a891527a514a69593f00c03cb803a3aa244b88ef2f656c2895560a3c00481e2f4544c48c650e3541c06d, 0x27c4aceb82006e364a59a63c2e641000000c100c89550563a80f81602a03d5292209f49c110e11ac13080990082e200f01e000338158ea24549e94529a564fc0301e322658aa8a704e360ba1861c43453081d33c319534a4, 0x6a0800002b1d40180f81602a0342019132c55413d334801346c17430a388cf08f948a98d804e03c8310c807040fe46c94b34c7841b84c06480c0f00089a028ee145342e74260006067acac9b30e60dc0021903e0580a8ae, 0x3226580f81602a5d0cf53354c138139511c423d204a4360614268ae27c4acebb990600001d19132c0580f8152e86786302730c5447153354c0c0aa2534b0bc94ece647e1402708f481290d82fe30a136104223304ec571d7, 0x9c082303033d60d0ac9b38130650182e4321d0a81e5358e8c1000000c0e8c899603e0580a97433d4cd5304e04e5447108f481290d818509a0adfb00d28252cd31e10407fc184094221d10c83291c080001aa3700c80003a, 0x12a34201891aa5c4bd02b03d0ac7501f02a035818a0068564d9c0983280c172190e8540d609c6d40b80014e958100001534a00d40002b03d0ac7500603e0580a80d0745d0c895132c09c71533480134cf18511f291531b0, 0x1aa24c77360040000158ea00c07c0b01503c0801a95537c0254117a374a34b81711dea1c201891aa0ba3014113452cd304f15c4f8958936c00780002b7ec01806c228127fca48744320ca4704f0000181015506aa0877816, 0x1d40ba0cc0903c0346c9350e8088c0030000078158ea00c0a006811040364a093554a84c17000040b44b89963220800001f02c054d312b15c4f8a582031262c7101d1debf8c899547a6581819e94823d531b009c78410000, 0x8a08800002a3e1340051ca3c0c0000290563aa0cbf90440b80001e0563a80302803e0580a80d05d064181a608122d01c2b052644cb15504f4cd2004d1b05d0a58e233d29047aa6360138f08370980a4002b83701000002b, 0x9e00d0600300000a8988b208c0c0d834174fe50617c7ec0450c9ff89c078000ec8cc0440002b1d40781480e02322dfa2b860689c07000052078158ea01a0b8112a5208114de80e8cc2095c00e0003a901822060134821bd, 0x2cc13c27800a6a40c27800050088a581f02c054d301b342514149893163880e8ef322bf8cb15547a67a5208f54c6c0271e13b8e74170001aa3b84b364052000142d12e2658c882200003a8982b01a0180f02800436410219, 0x5fc12c3e8e247a6502b19e74ad215313a024000fb42304407c0b015284108cb155a665d15319e084000c8abc1224e42104a0b0108004ba68a160001b334c06cd08550ae000a59452b2eac2a8002cc3cc2880004264828000, 0x74aa989e03a00102902c7338e0a00f81602a03ccb0b7322e381d0912366f825048556af0dd1a9328108a69397500e8004ba6921080001f01e7da119fe922109d59a0024658c88912b6048003ab03e0580a9d03aa9006c012, 0x424862443f78d10c9080128b67de1183a7560dccb144322af0489392b6e94cd0120000881401f02c054ead33480360c8afe0fa388aaa3d33d29047aa63601381b83700144cfbc2304407c0b015074756998d85fc8f4ca19e, 0x91089112c9100c0001580d00c0a0075130040786c82084400c2002e8b474a2b0123f0fd80180001a0380120c0560180f0d9050088a58040061024584f01e142898208130880f81602a698c40516066ccac8578b5158e3a08, 0x3ee0ac0000327a06106006050205fb020844048ffa190652380f0000060602000e83321837d1b0240000193d0800364580e00084d01c3101a000140030304f68980505c08223c5a8450258418a14a8c50c97c8fe10245a2e, 0xa4a0e8000030300e8092190652391321e874048004090060601d06f0841000751b90c0e8000184320ca4722643d0063fa3105684a1ec043ee108004090060621141901c8641948e44d1fd1882b828848fbc3d074001fac2a, 0x9020c82000e9172511700e0008651303291c0c80000605000c0c13d0240801d06fa514a69504208003a4351b0240009e8184188641948e44c878214018ff0e8ffa31056861fed2ca5b4c69752fa6010800401a6410800524, 0x3e00c0c1a600c03852c778120803806f0240782048691c80d1344513f204de9b3342154030003086a8200003f746d0189484b0910101e0000180181805003852c090401be3b93d01b46e432b8308048000060060600f012, 0xa3610437c1915c5804a0480000580a82205007c0193da2601109c7725e580a81ac826c2007159024624c58e203a3bcc8afe32c5551e99e94823d531b009c7acf2ba30800006a8a0138da8090006106cc0700002c05411028, 0x8ee0580a92f3580a011150816128209312c07fe09c88610038ac8558aa15a2ec4640c84a4bc960568ad16c7f056001841f740f0524ba314591fc2b00002c0541102803e6f4d0945758154002193f702c250000060609ec86, 0x303640b0150440a00f93d09084e05c7725e540d602b0b52389887044c27e40c7f8026ccaca3143923d0e81230c6247101d1df304c8afe99e658aa9ba47a729d899e9d6bc95329d9cc0ac0001f006060030d927a50424213, 0xf6318271f205a7409e9411c20a00c36a13026d91013096da1bd14836b18c2d0002cc3fc2c0006107ac2b80008000c0c13d8ef02509c94090155138343541bc0f05600120638a2e0aa001f9c286107e61e048000018a0803, 0x53b3991f87b1623146504e044284630dd0d09b4d80181b20a097a1f3cb0b829ba339a15e40a260a81602d08510d2082d0003541f4710ef3225540b19602a07c0eafe47a6797908f3172918998654d306679ca9d6a767323f, 0x904168001aa2820609eba301838de112638ce85dd9a32b518c30000018788060006100482f0002a6c602e8002461702e0002a6b9c2e00002c1f4710ef3226580a81f03abf91e99e3165557908f948c4cc32a698333ce54eb, 0x5985805d0000606c92f43e07c0b0153580a01115027a03ca08d60b4544c491c1aa2fc1389c06a6f926305048644c636a01256cdd16f3a0171598c618ea1d4d8380da92c2ead4a8a3de62a9e0bd205131cf31e18042886, 0x3e0580a92f35803c6b0e10440a00c1513124706a8bf04e2701a9be498c14121213226300495b3747402e2b318ea1c8a85d25a5494d86d70292ea28f724d3154f10838d2051342d340ddc4005e01838ddd80c00054df485e, 0x322bfa6799639467a758c65e529047aa653ac4cd804e9cc7c8f2a3f1420b42987b2102c640a260a8160ab92c904085cab3938412dedc2d10c11c2e85e5960300014e6621780014e69e1740002131a44e400210004f420c3e, 0x94823d5333953ac4cd804e02612e731e585a8fc298472841ec2eacb6e02604db7a026000b30c30420000c0d927a50497a1f3541061f00f3204061701f02c054d60280445406b0e10b40303e8ca1c4618c5b8c03a3bcba4c1, 0x4b0b63186e46486898bfb043104fdc468247d40480042284a328210004f420c3e02c0540f80e902898079902030b8979ac050088a80d61c20603e8ca1c4618c5b8c03a3bc2a17498264667996394740cf4eb2da084d6af2, 0xc364a084027a03c6b0e102c0541102803e0ac2b12f43e6a820c3e01803a40a26026544c491c1aa2fc1383537c93182824322024ad9ba2de170630c736405d438389001b56a2c3a8a41cb5a9e05ed40e7cca996309c09c6, 0x23e3549383e0060609e80c6103b245a1390d46c37c19124024000030304f4030d92821000480c6103b245a1390d46c37c190680180000327b204064774261564a00c00000c0c13d25e60109c9445c2060c96001800001818, 0x1e43b80bc310432041251310221012c1e91620d5c20002600101a2e9280940008c8260900011f1aa49c1f3080c20840001300c4401f0030304f50600914b44e0488c02e000030030304f46c94101201109c773004bc09800, 0x27a2040980644c0ac6c94105a12a3bc8e3544bd0f82b00000c9ea1345d25016800a261bc9511f24e0f89b0f21dc05d0c84a14a0781580023e3549512707d238d5133144409918170000189511f24e4401f0030304f409936, 0x24e0f89b0f21dc2940ba1902e0008f8d524e0f80c30803810c3c0a005e0ac005130060603781300c47c6a92a24e0f89e82b13f2043c0a003810c7302f8ee07909c8644e6a80f00023e3549512707c4bc3e02f00144c01818, 0x48084030000260188f8d525449c1f00327a07a3bc090162b84b8e71265042402b4261564a00b00043c98140056000b002b8260780001300c00c0c13da262040f409057205130171b25049782d095238d521f0260009511f, 0x64f40c20c00cc2008a190172390f013a26205134013feff80f4258488081200023e3549512707c0f0738930560780001123e3549383e125089ff1ff026001139aa0160000181800c0f88812723e4a80980b1b24d8790ee, 0x3f22b0dec778e20942000023e3549512707c0180181827a830124818c0fd21488b06a068570388620b0de9fb44c12476c8e35428839024001096122020700000193d0308300302b8ccae1000350008651348e4006a815800, 0x340c4161bd0923b590009000019fa0400700240480000c22e14bf40072041212a23e49c1f01a15d0f8161bd0923b420c310120240011f1aa898fdc8e3542883904100001845c297e800e4082423e3549512707c0f073893, 0x2c0540f81d1de2fe6c2fe31262c2019547a658cf4a411ea98d804e3d611c2380002c0541102803e770a29a173e11c002979b2100000ec0167ec1200000c00c0c13d07c49c8f92a1aa09004b0803810c5002f8122480f513, 0x3a3bd7f4d832a8f42019633c23d534a409c6c02b9d7336090000d514024db104b00000d8400906944c140222b20580a81f01c0180d0380490bcde8470906246a8a00940900009628a685b304a0001f4710480000a011159, 0x9b06551e84032c67847aa6948138d80570a60480001602a0881401f358540f2ba30a6000120036100180c13d418045ff2190172390f1ff8450068988144c12c0000905008801b082b20580a81f01c0909f19c096624c58e2, 0xc04845c297e800e4081827a580978810486f4fc8380970c40600c0007ed1348e43e6a82580000c048458030304f440c813e6096058240000240b0150440a00f803610038ac82481212c979ac2a0048c498b1c407477afe, 0x920b0768410120028e51d00c0000193d03001804812902fd21488b018832300350342b81c1bd8627ed1348e9186a8e40030000180908b852fd001c810120323b8558e20b412c311286f5130ae071220fd9aa91872006000, 0xc135065131d421218a19012032471aa1ea27e4080b0120028e00609a83042431a263a8ff88d0180000304da388304243143344c1d528a534a87522691d230d50f50130f21c14c08402400084a263a8de9c807c49c8f92a, 0x4180241c024862096330d917002400200570094000030120e28e00609a832898ea4320ac05c8e43d1bc2d80c0242b40a308048000dec380240000180609b44e8e03aa514a6950ea1b21ac4f8420f0030001aa40002c0051c, 0x4c02c84400000c8f8d525449c1f02607428c82842074000980420840000d04412639d8e8420004c05783a0000962b1bd3f20d40000315c09618c662822e05543c048c218181405a0005703403c09000003a274700304d, 0x1002c0a03f2822e0040000480c1840140840000180915c0941683500e0085520c8790bc9e8300d636416800048c0c180000060e865a0354a83018520a4348803d2300e0000183e24e47c950d507480cd20441464142103a, 0x68881f8198a10bd0f2260d7004338190011341800900000c048ae05a02005c3c0480c18403f0330bd0f06b8f6364040005ba3c40a10e2986e21c0b34180fc001bd3f202c0000305a024570428782a81d00719680d52a19, 0xc4fc8115a03000003010024de80b412790228383490200313809a03c2884f120620280a970c0240000301002689d1c00c3a826a0c8630e0a085203285e0402b9020300480015c0d4048190300ac4fc8106807804800, 0x17e300038000061f42f807000024030ae08401c010aa11711c6c8141560a0100060000240304215c0201d007076066300149020ac12c6600e000018b81b20640000301344e8e0061d40a80601a09a0ad060258cc2e06c806, 0x1f0c940580012802cb012fa381480480707c49c8f92a07839c6a8ac12601c000033480990980900000c03008a267cc1d01a81601d019a4010000018062c02b82143c8e22a80a03a90232d1720336c01c0400000601cc48d5, 0xe2ba8e01a8100240f4450a4068000030346900300887c0991480715d44e8e00d23e3549512707c0e0de82c0923b42089f902070218a06400780000301001805c4537a8240d00000649c9510523e3545183e0884bc4e134, 0xc01c57038a274700f1bd412690f200d3f606a4748c3547200d0000060680b0150440a00f80800c01c5751c88a4bc291ac2a00241e95d373360201962aa09e99a401b05d07119e11ea9a5204e3607c0f2ba403c00004006, 0x2a0881401f412790d222913f204070470906246a807010000039b300e0005015909401c0000300c0221f00715c0e289d1c03c6f5049e43490200480d452069131ff9031fdf94014548c50741b8da80907c0400c00001808, 0x14a0341900800000c082093487911481602a0881401f610038238483123540381900000c0301b37a0500613d030fd209c03170064f986f25e5261701042687c1cd1b020000018ad610030000080366f40a00c01000001816, 0x34c1d0f30290a2620c498b1c43480e8ef71f360ba04032c67847aa6948138d81e109801c0014126a024080000100580a82205007d819b308e120c48d500e01c00006006020082093c86911493d0300240cbf482700ca0d13, 0x2ba6e40783d9b0100cb15504f4cd200d82e8388cf08f54d290271b03e00640d00002c0541102803e6b0a81e57480640012f0e83640780000c00c0401602a0881401f01e824f21a128a6902785000efd20181014a8441714b, 0x3a3bd7f4d832a8f42019633d29047aa63601380d01e0000a01115902c0540f9eb0e6068000d5140da07700c00000c5680c606050040000060200381b37a069818ad00e0000300300e6f40d81602a0881401f7e900c5c010, 0x480000180602c0541102803e0200f0206063aa15a2f2b26cc04bf926a0dca59a632c03012186313334710ef03c0025d4cc0480000383f06c0800000300e0580a82205007c9eb0801c8bcac809870504a59a6018624c58e2, 0x44e8c11448901c0000181602a0881401f0480818400e45e5640814b34c030c498b1c407477afe9b06551e84032c67a5208f54c6c02701a0180000181602a0881401f6068bcac9b30200dca59a632c03012186313334710ef, 0x27b2040683201c0000300300e0321e3f402c0541102803e0400795d3720f66c04032c55413d33480360ba0e233d29047aa6360138f801901c0000300703d44c0145a84403217c3301c080820be80a7e006000006c20c522f, 0xd60680013021e0cc0e80000c00c03d1380704c5286b1560680000724e064000151aa0580000723e0540000707c038000072540300000600e030071d288e0800380000c00c0380c8780387c8747e885c131a414a2e226820, 0x2a0580d01008828c8281f1b2198078f82682719280f00001c0300301700d178088511150481f00001c03003a2600a1101a02036405c0345e0783745a0340000181b4120780000c01c0540b01900e00c9b0f21dc0681081d, 0x680780a014000018b801b0f80500a0000300180e02a0580c80703403c5c0ee1e44d80ec4d0144500500001c0300c8150060180380f42e098d20ee1e44d80d06b27a08406c8144c0620181701a0000180601806407007, 0x1f44c010047f283002a2902809a1c01e0040000300a01a00a89bf9418015842190220140000300c034050076068bc07d13005089fc8092f804409c4e43203c0000301a0180530345e0207542b7f202407800014019fa00d, 0x8028020000580a80701c0640600300c011060090cc1d0220a320a3e09a09c64a01400006015471fc8040000280600303201c0700d02a0580100801f0e00902c412790248ed3488a58401c086281900020000180180a, 0xe10c078000060580a80d14002c0000300e0340c81c00a00006805006c2181a290060000080304c00c000010066900280000e0340100601401001a2f016c21818660020c4dea0900200000c090471680d9e44128a4d2001, 0x1c0640601c086280010310240b0248ed6400040000e01a0180100900e0580a8190182802181c01008e2d4580361184b0ed6400080000751e024000010080240080000a0183300b0000140380b00403c1780500000c0680e, 0x501600c008010000340b0040020280a807]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 746529 187040 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1854 107 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 187040 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
