import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private theorem hmB_0 : autsB_0.all (isAutWord 7 842400) = true := by decide
private def ptags_0 : List Nat := [0x63063000470630000f0630007304b, 0x1400f28b1801d18b0007106300065063, 0x514710004947101806638b1802b38b, 0x5d67100051671000496710005d4710, 0x4da7100049a7100051871000498710, 0x51c710004dc7100049c710005da710, 0x520710004e0710004a0710005de710, 0x5a471000564710005e2710005e0710, 0x5e871000568710005a671000526710, 0x49681000494810005ea710005aa710, 0x5d8810004d881000498810005d6810, 0x49c8100041c810005da8100049a810, 0x5e2810004a0810005de8100051c810, 0x5a681000526810005a481000564810, 0x4d4910005aa810005e881000568810, 0x4d891000556910004d691000554910, 0x5da9100055a910004da91000558910, 0x4e0910004de9100055c910004dc910, 0x526910005a491000564910005e2910, 0x5aa910005e891000568910005a6910, 0x4dea100049ea10005d6a1000496a10, 0x5a6a1000526a10005a4a1000564a10, 0x4e0b10004a0b10005e8a1000568a10, 0x5a4b1000564b10005e0b10005a0b10, 0x5e8b1000568b10005a6b1000526b10, 0x564c100055ac100051ac100049ac10, 0x568c10005a6c1000526c10005a4c10, 0x5a4d1000564d100049ed10005e8c10, 0x5e8d1000568d10005a6d1000526d10, 0x5a4e1000564e10004a0e100049ee10, 0x5e8e1000568e10005a6e1000526e10, 0x5e8f10005a6f1000526f10005a4f10, 0x5ab210005e9010005a7010005a5010, 0x456618004d461800454618005eb410, 0x45c6180045a618004d861800458618, 0x564618005e2618004de6180055c618, 0x568618005a661800526618005a4618, 0x456818005ea618005aa618005e8618, 0x4da8180045a818004d8818004d6818, 0x4e08180055c818004dc8180045c818, 0x526818005a481800564818005e2818, 0x5aa818005e881800568818005a6818, 0x4d691800456918004d4918005ea818, 0x55a9180045a9180045891800556918, 0x45e9180055c918004dc9180045c918, 0x5a491800564918005e291800460918, 0x5e891800568918005a691800526918, 0x5a6a1800456a18005ea918005aa918, 0x5a6b1800526b1800460b18005aaa18, 0x55ac18004dac180045ac18005aab18, 0x5aac1800568c18005a6c1800460c18, 0x5a6d180055ed180051ed180045ed18, 0x4dee180045ee18005aad1800568d18, 0x5a4e1800560e1800460e180059ee18, 0x5a6f18005aae1800568e18005a6e18, 0x5eb418005ab218005ab018005a7018, 0x5d4520005945200051452000494520, 0x596520005165200049652000456520, 0x518520004d85200049852000458520, 0x59a5200051a5200045a52000598520, 0x5dc5200059c520004dc5200045c520, 0x520520004e0520004a05200059e520, 0x526520005a452000564520005e2520, 0x5aa520005e852000568520005a6520, 0x456720005d472000494720005ea520, 0x598720004987200045872000358720, 0x49c7200045c7200059a7200045a720, 0x4a0720004607200045e7200059c720, 0x526720005a472000564720005e2720, 0x5aa720005e872000568720005a6720, 0x45692000594920004d4920005ea720, 0x45a920005189200045892000516920, 0x51c920004dc9200045c9200055a920, 0x5e2920004609200045e9200059c920, 0x5a692000526920005a492000564920, 0x456a20005aa920005e892000568920, 0x5d6a2000596a2000516a2000496a20, 0x5a4a2000564a20005e2a200059ea20, 0x5e2b2000460b20005e8a20005a6a20, 0x5e8b20005a6b20005a4b2000564b20, 0x5dac200059ac200051ac200045ac20, 0x5e2c20005a0c2000520c2000460c20, 0x5e8c20005a6c20005a4c2000564c20, 0x59ed20004ded200045ed20005eac20, 0x5a6d20005a4d2000564d20005e2d20, 0x520e2000460e200045ee20005e8d20, 0x5e8e20005a4e2000564e20005e2e20, 0x5e8f20005a4f20005e2f20005eae20, 0x5a502000565020005e3020005eaf20, 0x5eb420005ab220005e9020005a7020, 0x49662800456628005d462800494628, 0x55a6280049a6280055862800458628, 0x45e6280055c6280049c6280045c628, 0x564628005e2628004a062800460628, 0x568628005a662800526628005a4628, 0x494828005ea628005aa628005e8628, 0x51682800456828005d482800514828, 0x4d88280049882800458828005d6828, 0x49a8280045a828005d882800518828, 0x51c8280049c8280045c828005da828, 0x4a0828004608280045e828005dc828, 0x5a482800564828005e282800520828, 0x5e882800568828005a682800526828, 0x516a2800496a28005ea828005aa828, 0x568a28005a6a28005a4a2800564a28, 0x5a6b28005a4b2800564b2800460b28, 0x4e0c280051ac280049ac280045ac28, 0x568c28005a6c28005a4c2800520c28, 0x5a4d2800564d280049ed280045ed28, 0x49ee280045ee2800568d28005a6d28, 0x564e28005a0e28004a0e2800460e28, 0x5a4f2800568e28005a6e28005a4e28, 0x527028005a502800565028005a6f28, 0x4d4730005eb428005ab228005a7028, 0x45873000596730005d473000594730, 0x45a730005987300055873000498730, 0x55a7300051a730004da7300049a730, 0x4dc7300049c7300045c7300059a730, 0x4de730005dc7300059c7300051c730, 0x5a0730004a0730004607300051e730, 0x526730005a473000564730005e2730, 0x5ea730005aa730005e8730005a6730, 0x5e8a3000564a30005e2a30004dea30, 0x564b30005e2b30004e0b30005eaa30, 0x49ac300045ac30005eab30005e8b30, 0x5a0c30004a0c3000460c300051ac30, 0x5eac30005e8c3000564c30005e2c30, 0x5e8d3000564d30005e2d30004ded30, 0x460e30005dee300045ee30005ead30, 0x5eae30005e8e3000564e30005e2e30, 0x5e3030005e8f3000564f30005e2f30, 0x5eb430005ab230005e903000565030, 0x564a38005e2a38005dea3800596a38, 0x5e2b38005e8a38005a6a38005a4a38, 0x45ac38005a6b38005a4b3800564b38, 0x5a0c3800520c38004e0c3800460c38, 0x5a6c38005a4c3800564c38005e2c38, 0x5a4d3800564d38005e2d380045ed38, 0x5dee380045ee3800568d38005a6d38, 0x564e38005e2e38005a0e3800460e38, 0x5e2f38005eae38005a6e38005a4e38, 0x565038005e3038005a6f38005a4f38, 0x5eb438005ab238005a7038005a5038, 0x4dea400049ea4000516a4000456a40, 0x526a4000564a40005e2a40005dea40, 0x4e0b4000460b40005e8a4000568a40, 0x526b4000564b40005e2b40005e0b40, 0x51ac400045ac40005eab40005e8b40, 0x564c40005e2c40004a0c40005dac40, 0x45ed40005e8c4000568c4000526c40, 0x526d4000564d40005e2d400049ed40, 0x5dee400045ee40005e8d4000568d40, 0x564e40005e2e40004e0e40004a0e40, 0x5eae40005e8e4000568e4000526e40, 0x527040005e3040005e8f40005e2f40, 0x5eb440005ab240005eb040005e9040, 0x5aaa48005e8a48005a6a48005e2a48, 0x5a6b48005e2b48005a0b4800460b48, 0x4dac480045ac48005aab48005e8b48, 0x5e2c48005a0c4800460c480051ac48, 0x45ed48005aac48005e8c48005a6c48, 0x5aad48005e8d48005a6d48005e2d48, 0x460e480059ee48004dee480045ee48, 0x5e8e48005a6e48005e2e48005a0e48, 0x5e8f48005a6f48005e2f48005aae48, 0x5ab048005e9048005a7048005e3048, 0x564b50005e2b50005eb448005ab248, 0x568b50005a6b5000526b50005a4b50, 0x5e2f50005eab50005aab50005e8b50, 0x5a6f5000526f50005a4f5000564f50, 0x5eaf50005aaf50005e8f5000568f50, 0x565058005e3058005eb450005ab250, 0x569058005a705800527058005a5058, 0x5ab258005eb058005ab058005e9058, 0x5a4d6000564d60005e2d60005eb458, 0x5e8d6000568d60005a6d6000526d60, 0x565060005e3060005ead60005aad60, 0x569060005a706000527060005a5060, 0x5ab260005eb060005ab060005e9060, 0x5a4f6800564f68005e2f68005eb460, 0x5e8f6800568f68005a6f6800526f68, 0x5eb468005ab268005eaf68005aaf68, 0x526f70005a4f7000564f70005e2f70, 0x5aaf70005e8f7000568f70005a6f70, 0x5a507000565070005e3070005eaf70, 0x5e907000569070005a707000527070, 0x5eb470005ab270005eb070005ab070, 0x5eb480005ab280005eb478005ab278, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xac462010a446201094462010b946201, 0xbd862010bcc62010bc862010b446201, 0xa188201099882010918820108988201, 0xbc882010b9882010b1882010a988201, 0x9c4a2010944a2010bd882010bcc8201, 0xbc8a2010b44a2010ac4a2010a44a201, 0xa44c2010944c2010bd8a2010bcca201, 0xbccc2010bc8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0x9c883010b4483010bce42010b522201, 0xbd883010bcc83010bc883010a488301, 0xa9ca3010a1ca301099ca301091ca301, 0xbc8a3010a48a3010b9ca3010b1ca301, 0xac4e3010944e3010bd8a3010bcca301, 0xacce3010bc8e3010a48e30109c8e301, 0x9ca23010bd8e3010b50e3010bcce301, 0xbce43010b5223010ace23010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0x9c904010bd8c4010bccc4010bc8c401, 0xbcd04010acd04010bc904010a490401, 0x924e5010bce44010bd904010b510401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010bc8e5010a48e5010ba4e501, 0x94525010bd8e5010b50e5010bcce501, 0xb4525010ac525010a45250109c52501, 0xacd25010bc925010a49250109c92501, 0x9ca25010bd925010b5125010bcd2501, 0xbce45010b5225010ace25010a4a2501, 0xaa506010a25060109a5060109250601, 0xbc906010a4906010ba506010b250601, 0xbd906010b5106010bcd06010acd0601, 0x9c926010b4526010ac526010a452601, 0xbcd26010acd26010bc926010a492601, 0xa4a260109ca26010bd926010b512601, 0x92507010bce46010b5226010ace2601, 0xb2507010aa507010a25070109a50701, 0x9c907010ac507010a4507010ba50701, 0xbcd07010acd07010bc907010a490701, 0x9c927010b4527010bd907010b510701, 0xbcd27010acd27010bc927010a492701, 0xa4a270109ca27010bd927010b512701, 0xac528010bce47010b5227010ace2701, 0xbc928010a49280109c928010b452801, 0xbd928010b5128010bcd28010acd2801, 0xb5228010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bce4801, 0x6a88311062883110bce49010b522901, 0x7ac831106ac8311062c831108288311, 0xab883110734831107b0831107308311, 0x828a3110728a31106a8a3110628a311, 0x730a31107aca311072ca31106aca311, 0xa4143110bb943110bb543110a354311, 0xbb983110a3983110a3d63110bb16311, 0xbc1a3110a41a3110bb9a3110bbd8311, 0x828c4110728c41106a8c4110628c411, 0x7acc411072cc41106acc411062cc411, 0x834c4110734c41107b0c4110730c411, 0x8354411073544110b3144110ab14411, 0xb3944110ab944110b3544110ab54411, 0xb3164110ab16411073164110ac14411, 0xab964110b3564110ab5641107356411, 0xb3984110ab984110abd64110b396411, 0xac1a4110b39a4110ab9a4110abd8411, 0x73545110ab1451108b145110ac1e411, 0x8b945110ab5451108b5451108354511, 0xab1651108b165110ac145110ab94511, 0xac1a5110ab9651108b9651107356511, 0xb3166110b3946110b35461107354611, 0x93144190b39a6110b3966110b356611, 0xa4144190a3944190935441907354419, 0x73564190a3164190931641907316419, 0x93964190bb564190a35641909356419, 0xbb984190a3984190a3d64190ab96419, 0xbb9a4190a4984190bbd84190a3d8419, 0x6a8e5190628e5190a41e4190a41a419, 0x6ace519062ce5190828e5190728e519, 0x7b0e5190730e51907ace519072ce519, 0xa31451907314519083ce5190734e519, 0xbb945190a3545190835451907354519, 0xab965190a396519073165190a414519, 0xa3d85190bb985190a3985190a3d6519, 0x73147190bc1a5190bb9a5190a39a519, 0x7b167190a4947190a4147190a394719, 0xa3d67190a3967190a3567190a316719, 0xbbd87190a3d87190bb987190a398719, 0xbc1a7190a41a7190bb9a7190a39a719, 0x6a90621062906210a41e7190a49a719, 0x72d062106ad0621062d062107290621, 0x835062107b106210731062107ad0621, 0x73546210931462107314621083d0621, 0x7b16621073166210a39462108354621, 0x9356621073566210a31662109316621, 0xa398621093986210a3d66210a396621, 0xab14821073148210a3d86210bb98621, 0xb35482108354821073548210b314821, 0x73168210ac148210b3948210ab94821, 0xb3568210ab56821073568210b316821, 0x62927290b39a8210b3968210ab96821, 0x6ad2729082927290729272906a92729, 0x73527290731272907ad2729072d2729, 0xab947290b3547290ab547290ab14729, 0xab167290b4147290ac147290b394729, 0xab967290b3567290ab567290b316729, 0xb3987290ab987290abd67290b396729, 0xb39a7290ab9a7290b3d87290abd8729, 0xa394929073549290ac1e7290ac1a729, 0xbbd89290bb989290a3989290bb16929, 0x7292831062928310bc1a9290bb9a929, 0x83548310ab148310735283107b12831, 0xb3948310ab948310b3548310ab54831, 0x73568310b316831073168310ac14831, 0xabd68310b3968310ab968310b356831, 0xab9a8310abd88310b3988310ab98831, 0x93949310a3549310ac1e8310b39a831, 0xa4949310a414931094149310a394931, 0x73569310a31693107b1693107316931, 0xa3d69310a3969310a35693109356931, 0xa4989310a3d8931093d89310a398931, 0xa41a9310941a9310a39a9310939a931, 0x729283906a92839062928390a41e931, 0x72d283906ad2839062d283908292839, 0x735283907b128390731283907ad2839, 0xb3548390ab148390ab5283908352839, 0x73168390b4148390ac148390b394839, 0xab988390b3968390b3568390b316839, 0x73149390b39a8390ab9a8390abd8839, 0xa35493908354939073549390a314939, 0x7b16939073169390a4149390a394939, 0xbb989390a3d69390a39693907356939, 0xbc1a9390a41a9390bb9a9390a39a939, 0xbb549410ab549410bb149410ab14941, 0xab169410ac149410bb949410ab94941, 0xabd69410ab569410bb169410b316941, 0xab9a9410bbd89410bb989410ab98941, 0xac1e9410bc1a9410ac1a9410bb9a941, 0x521020004a102000421020003a102, 0x439020006a102000621020005a102, 0x4c102000639020005b90200053902, 0x6c9020005c9020006c10200054102, 0x421820003a1820006e10200065102, 0x621820005a182000521820004a182, 0x4b182000431820003b1820006a182, 0x6b182000631820005b18200053182, 0x639820005b9820005398200043982, 0x5c9820006c182000541820004c182, 0x43a020006e182000651820006c982, 0x63a020005ba0200053a020004ba02, 0x5ca020006c202000542020004c202, 0x43b020006e202000652020006ca02, 0x63b020005bb0200053b020004bb02, 0x5cb020006c302000543020004c302, 0x4c3820006e302000653020006cb02, 0x6cc02000653820005cb8200054382, 0x5a10a0005210a0004a10a0004210a, 0x4290a0003a90a0006a10a0006210a, 0x6290a0005a90a0005290a0004a90a, 0x5b90a0005390a0004390a0006a90a, 0x6c10a0005410a0004c10a0006390a, 0x6e10a0006510a0006c90a0005c90a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6518a0006c98a0005c98a0006c18a, 0x63a0a0005ba0a00053a0a0006e18a, 0x5ca0a0006c20a0005420a0004c20a, 0x53a8a0006e20a0006520a0006ca0a, 0x5428a0004c28a00063a8a0005ba8a, 0x6528a0006ca8a0005ca8a0006c28a, 0x5cb8a0005438a0004c38a0006e28a, 0x4c2120005ba120006cc0a0006538a, 0x6ca120005ca120006c21200054212, 0x5ba9200043a920006e21200065212, 0x5ca920006c292000542920004c292, 0x4c3920006e292000652920006ca92, 0x6cc12000653920005cb9200054392, 0x6c21a0005421a0004c21a0005ba1a, 0x6e21a0006521a0006ca1a0005ca1a, 0x5cb1a0006c31a0005431a0004c31a, 0x4c39a0006e31a0006531a0006cb1a, 0x6cc1a0006539a0005cb9a0005439a, 0x653a20005cba2000543a20004c3a2, 0x5bb2a00053b2a00043b2a0006cc22, 0x6c32a0005432a0004c32a00063b2a, 0x6e32a0006532a0006cb2a0005cb2a, 0x653aa0005cbaa000543aa0004c3aa, 0x5cbb2000543b20004c3b20006cc2a, 0xc000000040006cc32000653b2, 0x540000003c0000003400000024, 0x84000000740000006c00000064, 0xa40000009c000000940000008c, 0xcc000000c4000000bc000000b4, 0xf4000000ec000000e4000000d4, 0x1440000013c0000012400000114, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x204000001f4000001dc000001d4, 0x554000002540000024c00000234, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7740000067c00000674000005fc, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9b4000009ac000009a400000994, 0xa0c000009fc000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xa7400000a6c00000a6400000a5c, 0xac400000abc00000ab400000a84, 0xbb400000aec00000adc00000ad4, 0xbe400000bd400000bcc00000bc4, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xf3400000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f4c, 0xfd400000fcc00000fbc00000fac, 0xffc00000ff400000fec00000fdc, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x107c000010740000106c00001064, 0x10b4000010a40000108c00001084, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11440000113c000011240000111c, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x11d4000011b4000011ac000011a4, 0x121c00001214000011f4000011e4, 0x124c000012340000122c00001224, 0x127c000012740000126c00001264, 0x129c000012940000128c00001284, 0x12d4000012c4000012b4000012ac, 0x12ec000012e4000012dc]
private def c_0_0 : List Nat := [0xbd5abb578002ee6587cb46d5c000508b611eddb56800d51786d9d22a4ebb56de6dbbf4c2d366ecdf9c33c673cef9db56000d54abab0eab000ab956d63d5400333ea8d5360a9aa9bd500033f693575aa400667ad548d4dea8, 0xbd37a35b800d657ab5b6b6000c4b5ab192f8e235b000714e2107b88000dbdb69c6d6a002f3eb3d68003592f1d66002fe81ed64002f3e10c418a72064fd5babf58af665c0780f000251ac3588001f2445aceb000179ef45e9, 0x76d9598f31f099958006b2070c046f8a5679af8005e7bd17a75e6bad5d7aef6decd7a003595e7c258eb08e3bc79abf1f63fd7800359312d75aec001c7d6bae8006b260bad98cb88d6fae35c800d64c004a33f67a37f5c000, 0x6122ef619136b0e8888ec412c5f99d3120497a9859e1d8a001bfb863c3b10002f561425b61800c9eee02632003e0d5c7ec20000801b390d82001dce4f2244a5c7bb84dee435f82006ac859004cd800018f31f099afc0064f, 0x6c2d91a9b281fad840064fc9792af3e3bc7594328e52ca79532abb9cad7a2f4ec0d8ac798febf770a68272f46122dd7c6c6227b0c1138d7400e088ec476025850b28d80001c8358331b18006c077393f60b21d84a68252f4, 0x62584f0a6156fec64bf3610017ab62ec7222784f1b49d90001c36c42eed67638006b2e44cb6c5001b0327e4bc9579f1de3aca194729653ca9955dce565e4c198febf3c6ee1bab7f5341385b8a370db117daf411ed64bb901, 0x745b136404a09cc7db0800bce446f45e9d90bed890b7bd4c98f08a168db20005e72229bcbf344632400f0b46142c99940a3d900036064fc9792af3e3bc7594328e52ca79532abb9cad7a2f4b61d82c876129a095b21b2611, 0x193f25e4abcf8ef1d650ca394b29e54cab959dc6bfcaf9611e336172d00508bc6ec784f437ed84001c7b5732fb00003b9c9ed85dc6bfd83b0990b61000d85ac390d8193f25e4abcf8ef1d650ca394b29e54caaee72b29a, 0xc27b17639113c279da330b32c099b5b092f24a5a48260018470a613c26001b0e4fc9792af3e3bc7594328e52ca79532abb9cacee35fe57cb0ca7636c0d84cdc50b91178cdb6208f68c4b97984c046c83620006fcdfcf3ec4, 0x16f95d8fb0f09d7aaf5af4bd84a6f75f2be0098003b953593f630266ff85709ec5d8e444f0b4632cdace31797165ecf2b5c04c00327b7fbd4d90e3179624c5c2537f000099bfdea3ced91c49c62f6db813000772a6b27e15, 0xcb79732ee5ecbf98013650ca394b29e54caaee72b6c5d8e444f0b46142659b5b612f2d05c58fb2f6ca1988936c200198370cc45ef30b84d7ed840064fc9792af3e3bc7594328e52ca79532abb9cad7a2f4b61d8809994e58, 0x65c5dccb346bec0005088f68d994006bf5344b87cb2e178bcc2604f6402100fb166ae71afb000be97dafa00068399b32665cc800331663bcf9930a11172ccdc50ec4000c99a70a1c2800327e4bc958ef1d5e7c2b84f2ce5a, 0xccc4b87cb2e6e0284478bc76acbd7999909813da1b1c2f40980066565c5dccb346ccc002f39113c3995a333032d990005fcd7f79ef45e9bd77b2f75f0cc97eafc5f4bec444f0b0b09ec84103582f23eda5df600179efb665, 0xc778eb28651ca594f2a655bd17a5dce5604d7a9b2613c2f8630d3616fe719b182600186d87b6100009b27e4bc9579f1de3aca194729653ca9955dce56cb396b2de15c279732ee5ecbf981b0a9a771aff30e62cc7b12fb664, 0x423819b33500009b27e4bc9579f1de3aca194729653ca9956f45e9bd588711e24c4b89b13b626c4002fb3b76fad894cb7e6c65f1b1000c9f9594cbb86fcd8f5f978c517d80004b09ac79bf80076f959b2000c9f92f255e7, 0xbd97baf8299642bf19ab161702e842b4014223f329116bed8dbeb966c60014cec032edd0bc1e7beec2afa12a6fa0011dec06f17f0bc5fa6137e07d5f46c600190a996af79d7e0b8174d03329111f2d7d8b23b10acd5902fb, 0xcaad914cbb8d7e12d9084c64195c0f823cb1b099b6c566e2f1be800bcf7a2f4debbd97baf831e09acd5bedf21703ed7ab3500179d790fb614bd4bc8ba68028447e656f0e2c888f93305edcd35d3cadf4005e7d5d7a2f4deb, 0x65c4451e34671c0e9bc000bce28732911becc29be12a3317cb62378bf97d2fd5f86f0000bcb78716660bdb9a6ba796fb000bcebf585b1d142444bcb78716660bdb9a6ba795cb000c9e09b25e4abcf8ef1d650ca394b29e54, 0x6c6000f088f65cd880064f04d92f255e7c778eb28651ca594f2a6556c8a65dc37f6439672d65bbd17a5b1615c27972f5e5dbd997af765fbe19835736338cd5d9ab7dcc2de19a8006f078447b2e6f00014c9c66af79dcb378, 0x642de1be37c00179f573626e0a6594e6466199850b7d71ed5cceb7c73478cbdb8b6f800026299476e68cd3b5730de9378212f6dd1851e22544b1ab34f2f45a1a437d000c85900855fac5447b1d6385edbc000be42e0952f5, 0xca594f2a6556c8a65dc37f6437a2f4e15c277af575ec6e17baf83626c7991986c5142df17e3166be2e84284f640cbd8512a258c90960006528ecf1b8b3cace1cc0e006ecbdb997a65e001bfde7bd17a6f5decbdd7c1b1eae, 0x6dc5edc4b8741ee58001c62fcdb1c497b72c00180afe170df40037c6c6df5cc8386f8001c6bad0440841db996fa0001102573edf000037072eb5b200004208dcfb6300021042b2165e0019ae4f04d92f255e7c778eb28651, 0x1882f3de8bd37a9cd313096c5d8fb7f6dea65abb686245e842825706e61cc000c4179ef45e9bd4a65cb31a71412d8fb0f62e719abb1210a09411b986e80ec1cb99734002f3a103c4c2c889287222859bb3b170e6000396, 0x730e2907b746320e442b43be8bf57b0ff730003105e7bd17a6f539a62612d8fb17730e2907b1910aa65ba03b1422d9c8911618d48955f4001882f3de8bd37a9cd313096c7dbfb6f532e60be1c7706c64bd0856d2bf45b398, 0x624718e3b6fbf000190b1310a719895f6000e45bb1e1be80014cafd5edab888928c2184f0b618c32d85cd04b626c10e30b86aec499b81f7340018f302170ced820226fee81cd00053379ef45e9bd5881cd3136de12d8fb17, 0x254d4f0b8fd6d0da4e36ae6d985400332d5cc49b79c7c2e0005c2f26804a849b4bc2a001cd5f4069b1597613c2d8630cb61bec12d8f885624718e3b6fbf4002f3b98d5ae6afa0343c2d8b62e13c2d8630cb61bec12d8f885, 0x68c0901d38e6da002f3b98d5ae6afa034bf17e888e15096c844283a048c81c704c708db5b4e1a5f82e1a03261264a9850340005ed8512a1fad4f0d00064221757312bec71db6b6d0000d14cb1f10a0e81238ed7ee130ab28, 0x5f0c085b6ad724ed1d9398330c4dcd000d60c2cbb9e16b2e60005e8bd3886f5622c220d30904900179dcc6ad7340d0940496da12d8f88509f7e35730f624718e3b6f068001b132e68c0901d38ebf0002f3b216da13db132e, 0x678cf599b877304a17b30b178255b9b33000c6849b8970e83dc3800678bdd78dfebff80701301c06ccd8d01f126cd1c48966660014cbb863cc7c42b636c8df1bede7092e685c3045f82db56b92768ec9cc19861edf4005e7, 0xbce12594e1272584756eaf5faca4005e7532ee024b7d0979241a648c82ed1d964306b915c7e4603ec4d949986520014cbb8608bf1808b6bce1275688f724ed1d938463ae60cc17b6d8db00037d65e12d4cbb85e2bdd808b8, 0x6424b2f3a996520e5b238f75a08c0fba4c920d324641c8791723310332cad99b0316c29efa36c0002901cbad666001be84b642cbd4cbb866779c24b29046e3c1abb2069ab7092fd5ed8447cb29000df425b2f6d82e14cbb8, 0xbcecbdb6612c758471e63ec7fab757afd6d8001b632f096c84965e75339241a648c8390f22e4662784dc4b6138cdb9ab82303ee49d999a7680dcccb566562e5818b614f7d1b600006a0e5cab9200185b0ce187120019784b, 0xc758471663cc5b8fb1763fd5b8bf57e3165cbf719024c66e91d3635476d5dc7b9a09813efd61538db030b8b8c284a87d30a5e8c244b616001851a6b412d05e184e14000cc31be150000e81bbaebf4001c7356336e680012c, 0xc3200191af56504a30c111c258447cafd048e91d323b044e7f0c000676e801161800179d91b23000a6727bb86ff8580012cbce12db6616c920d324641c8791723313c26c48e33896c2db00036c64012d9092cbcea670962a, 0x646001918b6d5a23f20e4ac8793322e4dc3391b27648c938640031f63cc8f08b0fc25865b4369d75864003846ecc8d7ae19222e801102165ace8bd8a768aec8cc619000dd97ae19616cb41d022768e341c619000e11a597b, 0x2543e9852f461225b0d0006d8c7c965e7bd17a54cb0f5f17ac5c5ec6464a9835f2bde0d356eaf65cbf599085048e91d323b6af7c480090613864002f4658402f8800bdb7c6f7def000a657ae166fe12d8f31fc30c8c24e19, 0x6fac09bf88f626c298d979636000952996247187d3135e8c25bf89668a0e0543adc40000965e7bd17a6f5decc3592af6e4cc9d9370d000c32db18fb1e25979d4c834d5babd972fd10a091d23a6476d5dd29c604585c5c2f2, 0xbd17a58ddea092c8f0b049000c4d8d3966460014cb6c63d8670d31b5e4c185c323c40c48e317865abf1848226fe461cfb1b000db18daf2170c1b0cb1f10adf5bfafc6085e447b1dc400030d6196d8c7d8f12a6462e310085, 0x144ecb0b8fd200da024800092bdd78dfebff8070131bc06a6590b01170cf19e8ba771ac5b6300666ca5948001742e14c8e064c4a9856c3126e0db6000092c6d808b870ecf18d80009212dbfb175fcdf580319120c6c005e7, 0x6004a80004909ae705c000d64ed01bb215f4088538a4720d00248df6a8cb4e304b000126fee29c8193c1a049000a6424af15ef7faffe01c04c6f01b29097859bfb1e63ebfb58b7d170c019f8e0c304a983353120c25ba0a6, 0x1bee419432d092134e30fd6ca12c006b2d77ae75eaf1d5c5dc7cb4633cecd906be76871c1bafa14829d9084b25412c006b268071d90339170dd49538f6702dc5db546d471895000d6471d1e3566b4719af1e7632dd35e8bb, 0x4029c52390680c9c2484d1beca1968fd6cada07d92f692c2448299000659383b432c0035f3b37629bc95000d65ae75e84b60012c006b2d77ae75eaf1d5c5dc7cb4633cecce3b20d7ced01bb2163ebe8538a4096d0193820, 0x3ce12c006b2d77ae578eae64012d7d92a7685dc7cb46338c2c1d2fa14e659d98a468037d94327642a642484d170d501132d1fa3edb434925e24184a99001acb5deb92ee3e585b46d5c12d7db207686581d19c766c858fafa, 0x6360007019667aa64000df1c0cfccb000d64c0053800d73aec25de7d6faf357debbdb7b025800d6412d7debbd725dd902f11f3ab9a330b254ed0cb03a338ecd90afa14e291a03271beca14cb906ea089950fd6d42edabb74, 0x6fa0017eb2e09e092fc3a66d800359300672c65c409467ecf46fb5e001ac97baf1bfd7ff00e02c0678488b466720002484d76cccc006b2640cb4006b9636ec5d9a6f7689c1948a7532ca80008f16cdd994800d73ab453a99, 0x1ac990dfd000088100b81700035931f76c00025bb6774db05b29914edfc006b2640cb97e84f048e381b83a76ad7af3de8bd3ad8961286d8d42fc3a4476e9411115650c29a91e51469bdbcb3064db0dbeb6c000bed7a0fa, 0x11e2db20e4a6ecd6721e4cc8b9370ce11c2444709b0b7138681d6206c2c81da3b233188f120006d612426bbac4600309b13becd85c4b966358800032f10ac7f0d000c8d93b24649c320030b8a7d702f5ba618001ac980e17, 0xd6579ef45e9c49886f56b6c4584591e1a1098499130f66a2db1383409aeeb1200063ec7af3de8bd22157eb1416dab5b5dea38d899b76270002845b3b0c4a660cd3b5c4c0030835862608812838076e5f12800d6579c966ad, 0x6fb869810b66d612426bbac6e000258bd6504bd848945f58a44833064d8a314800692e2f1417a6e18a4003286643ef14000092cb70c03809aea9bf83676d86000049096cb6feb7f098e39b9bab4df863122fd65c0930c000, 0xcb42484d6feed85c61873212d99eb9769ab5973733cceeaf3928c52bed7a12f6a2ca07f6406cd92c0004b17abd1bee3725ed25a2891c8000359637108c02f3b2038cdf59ae2316c4a193637001ac98f2fe5f0bc99a9c6, 0x1acb01e4f5e2bdeff5ffc0580728000d644b2f3e12c558eb08e2cc798b71f62ec7f8bf56e31c2b8cb19e34c6b93c0032d092135bfbb6171861cc84b667ae5da6ad65c8f1b9babc96d5f603666e193f258002f45f1c1e4f, 0xbe40000f2fdc34c81a35e7ca237d7daf41f459daa34b224245c7b9f6e2e013826f126d4593808044e64040005fb869943321f659daa3652263f728b27ca2001902f4612241b88a271eeb51e038674e6452651001ac988b11, 0xca800359312ca60035961ac92003596496c00019a92c6c18599a800d657a991e1600179ef45e904c4b30b360bd4d800004b65c8f1abb9fbcfaddbfbb6d72798f238b7065e0be330ca0c44045ebbe57b2f85eeca4001935f2, 0xcb4c106fb2c0468edcaa70338d5b5f84e75b96c00025076089cbe5a000718e3b6fcb200359641cb0002f39116c1add9ae42c87920f0e4561791b24e53d759532ab2d71388f2b1c6cae00359361cac00359620caa00359613, 0x179f57e1061ec798fe59624db842e265ec4449439174596d89b6fc4a094ce35775e13b0800063ec7b2db752f79701bbafd7e139c1b573cf96c0037563ec79b96bf75e9c0ce3796ac79c10b97cb80018f885604c78cc19a, 0x2f2d25c58fb126ca313000bcfabd97111bd17a6f53622f6e2da51791fb99194091c4c003085e7bd17a58fe27c4b7ab56b625facb888df8d7e13db4b6b70ce10bde25000c7ef3b0f624719b58b6250bf427df862ec64bc625, 0x6b4dd0cd97a1fcd0dad00064179f57b2e2237a2f4deabd77b2f75f0be4d89a32fdc4cdd5a5b866da0d81c0fb2cf991b83095e82def98fd1217d5a7df933a9c2fdb57bf88f1cadf900179f57b2e2237a2f4dea6c5899b8331, 0x44d6afa967612bd04b37506c0e1ca35a0017c9a334bbe6d0049b8b69483d849291f4e0dba2fb6ae9c05423c71cd4495df50017cc48df5bef7cc005e7223abef45e9bd4d8b323701bebed7a1292ced2c48b8b126ce11e1e7, 0x692c9810022122dd4518387297dc006b5bcf84cbe3886c4e25b09c6c385e1ac349041876fa800069896f3de8bd37ab57ead5fad6842085642214005e7d5ecb888de8bd37aaf5decbdd7c2f92fd6c4c82fcb586d6cc9b6820, 0xd31288565e2845b6ad760c8c42036640ed41c03400179efbeba624db82508465ed5d90b135ec08c0f911250e89c93743cedd58519a2303f5a7b2f00179f09afd65c44597b20625882fab19612d89c4b6138c3e9ac332, 0x6e8e0c1cb8e6e608cf239fc40003595fbc34bf7125fc001ac990b1f1097ec005e7d6ecd72be5810aee888af6c93ae4259e16cf7e5c136b70c5e6fc80003cbf70d32009b7e590df900179d971115fb7e0265f9001ac81a085, 0x42d55c6b3806f971d799a14abf19c0000700ddd7e5c0017edc73a106e0e5c6b7269f964f291561596c00022042e872c800774126fde20c4ee39d083971e79dc2b8642189c00620bf608dcfb8f072dcd081e470989c005fb, 0x1ac9dd0495f8c5989b8714a5ddb9386127974006b2bf786811b636aee3d9103906a211d965b33abf18b31333dabf62b3e70ece4cf00071ed5dcfbba092ec1c837533c795b5b832fd96c006b2774126fde27094c7b2d823, 0xc4ac058d000d657ef0d65dcbec05825e7bd17a58d62411ee598d000774125c23866165ec7cb68d74e58006b2634e5af531a001ac9dd04970e295c6b72cbc24dd33a270c7872f8006e4eb5d71e54e0dd53799d72ad5d1de5e, 0xc238f2f563ec7fabf56afd33c003595e7770ee81a641c84e6189e13712d84e31986d0ec4cd361001ac9dc3ba0937edc8375cb68ecf3ba46e80d01cbb472c003593b8774126fdb1a720dd72da3b3cee91ba383072e4849bb4, 0xd744445d357744cbd1db9e65e003595fbc34cf97cb03bcf7a3125e9d78df2f53235f2003595e773023d89b1c63a5edbe000d657ef0d33809c6798d084644ce00037c6c8c68006b233cee30d31a67d79ef45e972cd870963a, 0x628c7982b5962f88c889c66588f012ba662e0035930b6b22118f31462ec33119791f6e29a2a103cc0e01db74cb4140273a162e0035930170ecf19f0df602002f3de8bd2cbdcc5ea65e003595e7646c4d8812c6f8de17b304, 0x1286599e996001ac97ee246022118f31770e1342831a62e0035908463ce1f5fe59cb8e281cb97046095d0b87001ac84231ecb9965c73af0460edcbb8a001ac84231e634a6b2cb8d0700ddd7b87001ac97ee246022117f196, 0x5e37faffe01c057ed9a603046c05d302562e003595fbc34138266bf108be58baf15ef7faffb01c02e6301e025f200359084bf786997ebc32cc59bc317001ac982996c35ad98cb88d717a2f4996001ac97ee2462ec6580388, 0x108c88cf000d657ef0d3385f2cd2f3de8bd37f35e388c2ce62fa6ba65808dab38e338cd0006b2bf62118f04dcb8099c5625072ecdc4000d64ce17cdfbc34bc57bb17731ac180b0b108c7826b8a072d1108388668003592f7, 0x73884006b233d7ef0d5e7bd17f2f4ebc04c08d966babd4e619c000d657f35e5e7bd17a6fdaf971cdd9c8df40738870b322c442102802604c00359026c4a0980037471e7a1910006ace38ce2f9001acafde1a09cbe4cf31a, 0x6d2e10bdb34001ac8892fb60179ef45e9d6daf496320642c7f119c66cf86f278347137b709decbd6678006b2c357ed9a19e670bc57bb17731ac0cb301108c331082304a449d0b9d092448005fb65871c7d3660924a5c538f, 0x680c2b099e5702de5080a3000bd585091c26003591125f6c02f3de8bd3adb5eaf4c26dadd810038cbd57c0a3146003591125f6c02f3de8bd3adb5eaf40924bdb3b0a1f478d83613000dd81d38e098ee824b6b70ccd19c000, 0x252c1851800cbc669ba9e570679cbf357c42003591125f6c02f3de8bd3adb5eb59258bd1906245fa091c739a6700eafd037644785d9bb5c258a9d23a6c238b11de2d74b8b81162fc638cb198a3c6b854e32fc6d62e82492f, 0x6a6d30b426f69e448006b2640089079e52fcdc97d99ad864487eb47224001bab9012c44d7a912001ac8893205f6bd1805e7bd17a75b6bd6b267b120a35fa130123ba6d2ce0249e16d6e91d310038c8ef27b3074a08b10e13, 0x2eed657eb00232e9580000d64ee824b00642c20111e6742c0000021bf4e3980000202dad981c62020005d8b725a4a59299e001ac99062465c090cb36c670d89d31e874a089083a47757e9b4849686dac8930a6ea44c7e99a, 0x33c38070000d6440578af7bfd7fd9ee011c180993603d60380006b2774125dcde720238356b25c8392b21e4cc8b9370cb12d6a3f880800d6579ddd049772c8193101625ac31d63cc7d8fd806af708e19b5b692f640400168, 0x6d8092fcba471c6781bbb076a9bd78800bf8cb5ac8a3074091c73a60988eddd1126d2381d28496d7884cf000d64ee85b8e00944058faf209c4a5a20a9072dd9c8b8e6e679870000d6586825302202003593ba16ec6584929, 0x65ae39800497569bdda6ad5facb9990244797f426bba250ca2f88a2660c9b14300000dcdc76b925979c25b2d75ebc537dfd76ceadd903810bab72832e6648f0f33a53c8e2da1179228e19a6928c50c000004b65b8917eb2e, 0xd5a24d93b47000125806b925812d96bb4d5ad1efeb6c098ee9a3800097ae4963b4d5acc9972fd092c02f3b2d09aee94d04f250ed9940b87328f1abdf162471880371660c244834700012f605f166028989000d724b2f384b, 0xc1237c5132871e4bd4d3096e6251cf800d64bfd7f800d657fdc2000d657f9c1800d64bdd7b80065a12426b7f76c2e30c399768ee99984bd7379f5692865c8f325a9a71ee7f2937b610451a3b8070683da3800c30ed35cb47, 0xc30ed1ccb47d66bddc1b8414ee7c94601532eadb8e0265ca6b01e04478d5f02e07c118246f890664ca18490068e0019684909adfddb0b8c30e65da3ba66612f5ceb35eee0dc20a75fe4a300a99c04cbb01e0447981703e08, 0xbd2001a384965a135bfbba66612f5ceb35eee0dc20a75fe4a300a99c04cbb019e173ea6b148bd702ca097b09120cc193628bd0001970a675add0523401be241cfb4973e0035965173e0019684909adfddb0b8774ccc25eb9, 0x9aeeaf40b665d79c9437f76dae5078905f6bd0bc12fca0d2cf0dff000d1d9684909adfddb5e9666eeaf45e7250d493834516cca1078916e97c6ff00065accc2484d7757a2f392816c12d983266fb8a05edf10000e01b3aa, 0x25eca05eafb096cb9bfbb6700e05b883668a24d9897a6acd98f3640c32002f8b2d66612426bbabd179c940b66ff7fdc0a10c52d257a61325eca2ff8001bebed7a0fa2ced95b334b1fc245843802f584c005f1096cb599849, 0x612dd0b3a7064cd3b0c8a2336bef110006acd991e6c0c32001c05ff25ec26ff80065a12426b7f76d7a425b337757a05b32ebce4a1a3b2868ad49385fe70186449b22680d2709b80000cb59984909aeeaf40b6bce4a2ffb09, 0x7757a05b32ebce4a1a3b7f7017ff116255e9865abb684787a1ab3463329c1d6b7f000cbb0c8902f0cc30c800702dc4be619c3200025b2e2cec9b12e296cd864bc371c4a000be0fe6118a4002fb6ae240f4349c4a00025b2e, 0x96dd1d9b79636e02feaf5614db0498a368037f11000096cb97eeb965ae01843430480e9b65f4bff865c000074ce9411619000e99d223bbfe0002596825adfdc28fc70000194093662c9cbd8fc6d43f00004b65accc2484d, 0x172cdaf9800d64c7d90b8c75408026b58c9e0035936dc96002f65ebc8200329eb51fc66da1e40001ad025eb95ee29f12a99c02cbb0135ec0781138111c0aca0540df768bfb04e07c10bf8006b25fcbf80038370989400309, 0xd738897f640be79472962cc798b71f62ec7f8bef9800d658eb29000d658ab28800d69ae57f6b7c8212d96b62d637b6f730b68cd2d8de6610b7c138626bf2ca2f9373534db325bb6c9ed1c1b6c1720d50115f3d80e35a023c, 0x2854c8a1000d65c3049774136fe82467197c005fb09c2132d65d635978006b2d7f974006b263d9680031b4de12f5cb2d146bedbeb6c33aedb27e5010b90000347256bc5c73af76c4588a03674aec9d5885c440035a309, 0x65b88f30eb9c327859a660cc400324eb94797fcf0b34cc198400649096cb59c03a09ee3b30000d6992425eb965a78488e5f66995efce605fe2e598b271facd0006b422228efcb285fe37c5cb3ccc0000518a15339632be57, 0x62ebd94cb17001ad051e4965bae425e23cc3988123b66699430960374a71b08e02044d5f276016662ef26e255e79308b91425ae6da9b091438a04b0bd6ea0e05434f6660035964a73600199b9b66600359611c220032484b, 0x476e68ce84ccb6be0006b4666c5c88e575ecc60006b4c258458b9965fb80f01601c4a23d82b0b62e002f3eb766a4a17eb59d5a4472c651c8f90f15e45c8cc14006b260a65afdb18633adb5c6b732c0035a612c2212f5e0f9, 0xc7d8ff1662dc5d8bf18e32c67ab57eb59146d9f28330c2ac7d7c0b7c6c091abba6476c64006b26b228d8f31f5f071b11b6b62cbf02482417aee99c322098e697c000d64c7d8f359146d9d8a2f80920905bb6b670e91d3322, 0xc558aef3e3cc7d8ff56afdbf8c81ac8a363ebe0123a474c8edd2b570444a5dd6bf6ace381d3ac63c2f57e2f525e3ed84af260c240948006d6ec004b1e00028c248b76d6bc87d929d86c2494800d658eb1dde732d8ab15e3c, 0x6bd7d30f92c6324a728e5262ebe31e62cc7d8b71fe2ec5ec1b19633c68081d323c048e959a333228d4da80fb070d497c000bfaccc1011774ccd0006b2642c20101e674cccc006b2c62c18006b2c3cbe0006b26338eb1d996, 0x3cc28d8cba574d8659a6c023200359321bcfadf5b3426f4454479775eadb05ebb06680017f04b65ac62fee24098bf59738e048c60006b45fd889a8a6f764d358de40150ca1801285f0c60006b4cbc12f5cb2dc46d658c376, 0x68c088101e1746e8c0004b65cbf596b6c0497e6ffba6c32e95851e56300035a04bd72bdc53e2553380597602c06444f0b2869624c6fb405fc0035a309097ae596b426f2dc97f3184e0ed5bd26f6c423da965165c4a08ce2b, 0x64594729650c578b31e62dc7d8bb1fe2f60d8cb19e34040ccdd323c6aee97601c6228d39dab5864edf5a3807336be80380068ac61db5fd65ae8dc8270044d45d7b8d2d04ad94327127854005e7097ae596b907602d89432e, 0x69c0035935a69c003595f725a0008cb18bfac2425b2d68ad39ba0fc5e62499897b2f588d4d37f6d43f00004b2d04b5bf8fc1f80018c5fd096cb996e15092135a3b7f7749c14d00769c0035a3b6097ae5af12c16c4a1a31e1, 0x1523f0006b4be64657f6b96303f2febb606cec717b5aca38af1662ec5a3f0006b4762edafe84b65ccb4429116e393eff34e6b40035a6b9096cb8f092cd6e4b6f5decbdb7b9a7626be0d2dbadf21f659c1b3305e8c25b8890, 0x6e0cc4bc89270a2ec5cb681240035a3092ce12d976b9d6e465b15f9222db1a35f2bfaed97f64125ad1c97a706e8c60005edbe17b97f000d699472962bc598f316e3ec5d8ff17919001ae6f99195fc3f35688f16cecdbb0a3, 0x1acb180fc001ad025b2a65cc275c8fc2cec617b8a7c4ad7849601684de5b96024e180c88b261be2899934d2004adc73ab22c2ddab892001ad0b384b65dae57b8a7c4b80701603222785a9b2669237f0bb3267f7a0800fd, 0xc70cc8e335716f8e5ad3b5698d35381146f2c20f234d000ea9a6bab256d340004b65c8f06fb3238cd5d7e824bfac24516c66f24bcf23806b400025b2ed72cb451afb6d97f5db650c68718103a66b08f024b7fc9ea6b60116, 0x74b9431a63569ac03636c0be2c000004b65c8f184bb5600dd1aba701f58518000068012d7eb2e0497f584df1720d69a13796e4451380a85e6c005cb0000012d7eb2e0497f4f238061059cb43266b400025b2e478bf4120df, 0x748679dabaed80131a6b8e6ac661ad31e6144bdc0000bcfadf5b5ebbd8cd1d2df4bda2db1335a001ac9900223cac859a037668003593215f82f5b58be6d8d34006b422d84b08eb9c0780b00e25096cb97eba60488f2febb6, 0xd68c5d7b3042224a19b8a31be458006b4d7212d84b2a65c2487e306c2580f23e11c0591b00e45c4b90f2c632c66459803804797fc49000d69ae709611c0780b00e25c8f91b22e43cb012d9532e5facb5d2822bfadb012319, 0x602784bbb1638c401adb70628d10898fd06ad319b800d6824b24b17bf608c12a3b22cc005192816cc3985af7602460f0977688cddadb921f6c301280065cd7d4c8a7c920958b337001ad14ceb716d85afa6ad152ecd80000, 0x17ec1c84e0921405ebab5ea0d4510fb5e57b8006b2646c8c006b2626c4c00092c92c5d9ba996002d9d765ec4e3819b800108e232ebae001ad012892bf628d9612816ccdf2f08470f9682804dc40cdc002f7c92c2d8bb0e, 0x2224a17bebaca8e4451b6e6ae381d7304626c8c6f8bd712d032b38a614de47f82500179f5e8f96dc5edb799c1fe5e9a18ff000dd58519814a3f47db4c61400324dfb09c0e6f73b9714ebc5426f60985dd5bb2c49af042b8a, 0x922e897baa71adc9a226f1260e5bdb993c8cec005fb70e1419b8001240958164962ea65800b6cbcebb138e06000035a64962ebf57b0f92224a35d3a267628c248df17ae798135703ec08006b41259258b82566ebf57b0f9, 0xc92c2c51b876b0e418730133a9bcbbb2c046e540fb0c6283eda1800d6824812b0260028c5b2f7c924a185b17bf61399bb0e602784bbb5f676e41d0823658400ceb446760035a09204ac09800a316ccdf0b928c92c399f5fb, 0x258bdf12e01c0581302e06762ed137892000ee5db8490760035a092c937ec12b0260028c940b6616cf99db74072d0c2483b732d7c5d61767f9784ab7304a002fdb637559681ab5f0001241da6fc2eea85d03b0017ec1caf7, 0x1fa254006b4d72cb4962f714f8975f601c0580f02605c0ced1d4837bd17f449000d680944932dd7212c962f714f8954ce0165d809af603c09817033b32549c1da0250000941ddfb12413849000d699258bdfb04add1bf039, 0x676cec006b2640cb1ab99669b88c5f29a65ccc9b60df17ac7da03586d4080113a56b87858037575e24cccb7a4e0259bcb3b0000d81c3946000035a32d06e12f5caf714f8957fa99c0229197602680cc7018df222cc994327, 0xd72cff29119c78c1b1f63f6378c997633c68081c837f5f0a6803b744e0cfc006b4d720944aeb7c82cb41bbb6bfa2498484b1f9ac5b15ed5fcd198de6610b7c938318bf2dd1a2a9ac4cdfdac02073ad511e0fa676cfc0004b, 0x68f7f5af80009628d7db6c2017f5db358c68081af800d680944933f768c6d84e11ca7ad7090fe1f8d458c34300009449309096cb41bdfd12acff29b111fc66579b7014871998e2316ccfc006b404a2559683776d7f44904b, 0xc68e40102f2001ad01289267eed18db09097ae58c1002ce3f183332c658cdaf8df5e4c99b79281f80035936a64188d7e3216de001b5849774d6451e23098c597e02417ace1cd3225f80035961a108c59b500009628dafb6c, 0x1becc9a71001fa13497b681f80035a6b9d6ed0f2084b04a2499fbb4636cb97eb091f8d44b43525e4216fcafec96db2f934776c3e9c83540403e8006b4096ed18db2e5fbae48cb06c658cd790246d8679d22f20017f5db347]
private def c_0_1 : List Nat := [0xbf2bc9d804968eeeafe84c048e387d000d683e97d825124cfdda31b61212f5cb2d250db2febb668ee41d7b757460801129a5e4dd1b10851f8e31ce35165028895b4069424c7d000d6859c25b2e65b7e488b6c6a6c9afebb6, 0x48dadc719a098da47d000d6809449309097ae59fbb4636bf5970fa5ee29f12b5ec0380b01e04d6278702e07c103f2febb65fed1f04b9075e2ec6fb326504008c357176000126601f800025825124cfdda31b65cbf5968fa, 0xbf62ef2f21012edcc51b3770ed902691800012f5cb175fa3e9b1305616400000a75323e800092bf60972f084cb40df2e38e09a141b18bb0000959684b1242ec1c5fd1f4c6f1212a14e2480032d0717f41be18096bf59736c, 0xc48c6c006b4d6ec68000a7532ca1930df6300018b900cbc2101de5a230141792f72300035a6b15e40035a0bbd6ecd724dfbcbcc5dc4050634c2d7b33712e28c28000d699258be5ebf6444946277401432c8500019257b30b, 0xd6ecd7568a9caee4effa3c6a40018c092d7237c4b32669623da8800630c69a9892097ae5968a35e8bed8db3f6878a5db32ebe4c4720afeca05e1a4a103d0c21d2e19228cfc000b6258d0c005fd61d92425b1b67e001b60fa, 0xbfacb84932d6e2d0424e2867e259a8b5f420c89c2a9a6f2000259c65f6c987de28696259af800692c9848326000d61ba822040c01a8800150259bab3f001ad09432900012f5cb18258cfda8b28652d0da93596300035a0a3, 0x96de597100124cb6fce5f2525f9b7b6f0004004904bd72cb71208f6877f72fe232fcde4006b9686ca025b2e636edafe892696d15b1036ca0df5bc8a8bfcc89bd29a644001c2b4b420de80031a66aca45b2f6c9212db63b6, 0x96de5b7b6c76d7f75c92c250cbb5b89265a25907af4716d27148936fac459e650c837b442b7103cd5026ec103c0000f2fdc34d89dd36d010a6afc613650cc87d9676cad997a3091fa241a53812f40780033c6802d99e000, 0xd722edb10974207a18cb8574b8644b1790459676330868245f1433c00024825eb910abdf128a75325e99732864425b01b4b3c2214006b4c04c88006b4c025e80004b636ed8496b9686ca1910965f6df40f6506c4214006b4, 0x6fea65bd32812c214006b40a040025eb9177add9a8a36b2be1bfb3c6ed97db78fc12c83f29bb67165edb8352bf39488ce3c60d8fb1fe32c678d0106c1694d051e62874a45cf230822e001d0b7f694000282f86fe12dac8a3, 0x6b2444f2611d7380d9117ac4acb7119176300004904bd72cb44292e146d6761911c4679301917c22c8b1297a10a0035a6123c80035a11122200025b1b125ae59483b2584bb5c30825c0004904b65ac60428a3d8788d7c117, 0x65ac6dac824670784f433c6780035a3a5ca584b08e49d7380f01601c4b8ef2764dc98e6f5684b65a091b63a674828d8c82233ccf0263ba6d2448248e06d78859e0001477f5c735606ed41da91563db017a8bd6780002592e, 0x128d257d9781280035a63369600025eb95ef894538fa2f4c99973223c380da500010aae09f1672b6fd1a08006797f44904bd72cb451b59c46be08bb7f5ef8954ceb870a5e907b22c06785afb8b6e05ed0780020024825eb9, 0x682d298d34365c25320e11ca67917f1e15e8c997f000d69ae496128096de5b66b71258a4b3b11be59057f2fe00046324b18d7283c5db4a6877c825b2e258d4d9e3b65fd7bf2811960d8c9a5e34040e991e3a5228c2179b33, 0x9aee982800bcecb72d649bf82118e6bd1f2c75b73132f6c70001005704598123b4348c64e369000c2d7b3546ca0017bb2311ed50006b4712d48006b4caad40006b4ca8ccc000bb23192596eb90962158c06267883ddb078, 0x69e4e85336f64ada40004bd7228851afb6d865ddb6506de0035a1626da0018d3355e57b59e6afbf8da40031ac2ccd708b133c8ccda8352cac6f4e31a76cada447b1d60a5e5c5b50000c72f3eb766a4a1bb3051fee198e849, 0x6fc0004902514b85c42038cb4dec0030e62cc318a0fb618000bbdea602c69bd000d68e61bc800bfac699ae166a1905b4b17d799242d0836378919689210acf051b59224db41204c71d7fdd23a60740ddd291376ae008abed, 0xc92c5efe2f732ce6312e01c0581302b3e6f6dfb58b6abf61399bb8e75ec59870230924bd963ab6887181ab1466e0035a1961259258bdfc5eee62fd8250720ddba65a62ac359bb6a1fac39b50001257ec1de06534ed1ba039, 0xc39868fd61a0035a092c92c5efd996bf8bdf12a997318059f602c09815bdb7ed62da9da607c10cddba388cbc211c3e20cb41359b800c92c598730cc1382b05b866ae719b860c1fad4dc4000bf608c0fb9270c0035a092, 0x3c2a658631667c3119eb531fadc18ab5d37a718d382122acb22001f1b0cd85e3a173a1259e800bfacf324b0b5eede97b337420c594cb0e603894bd322c06de70bab827c59cad8fb842dc06c30d1facf45e3730720dda7b3d, 0xd5158e91eaba67485662c1b4d4ee9a2b1594acef15e6b84bfafeb695ef8958097a64580f0260567abc9ae83bc0c4b94d3a87700e72ebb206abf8006b4d60d74002fe602bdf1297a64580f0bdfd570cf324b79616bd98737a, 0x5deda400571a47aa2b1aa1b09726bfeabbc39a6d0e6b571683562fe6d34c2d32cccf149ab7e77cdabb56f676cdd781bce6fce0bf80036acdf9cdbc800ce59d1b50005d6b6a9a56f5834e99eae7b84da40053aa66b8d9e800, 0xc4b85d9f65d1745e991604c0b819ca3a90726741a8350000d5c33b26aecb05084a17ceb01a800751819ca000d683e5c9800bb976959b92000b1e912e65b7745c6000b6777163b88000abdbf55770e001783696fc002f1de5, 0x6799257b624532138263646c607da98fd6e0da0e301f0003edad81f226cb1c7b9933a07c005fd6799258b31561a13c005fd0760d59e64909cc2ddc37a098c598ab0d06a0001ddfd222e4daeb2e32c4b94d04fc48a65dc316, 0x3ec4c1a800bfa0d57933cc92c2d7b30e6f58914cb3732cc318b61767c840f084f03e2840f8001422e9c297e65808cf3ba1142001b9837072285b938d09424c10b8173ae14f112f658d3ce30fd6e0284003646c6e3850800, 0x142d9599b1c1746a194b526a83e41365622cc0811a1a2fe210001c046b278bf800d69ae87cb0b2ee5fef50bbd6ec047c800d64de05d000d64c405080006b9259684f09e000259006784b9acafc2220919ddff09e0018b918, 0x74a8681d03722ad79c03b5632d3ccb9a72fe2100003bc92c5c8c01f5eec8db2b33bf8ca5a90f914609b2b36e046d5dc51e23c4000805fd0464b010b9706e669d7bb417bab5821e20000ed76ab865b96b2488462e07d7bb23, 0x6ca4b2fe3291f2d5db702361d9742632f6f8c0d7e000c92c5c0fb235ee4b1b2b296c2e598700065bae425892200cf09704c6b244888af7c4b80cbd3225f80001daed570210f104b2002159e12e146d6488824bfee91d338e, 0x588ac2b7b37000ae18859a65e002f0b925da212febb6bf62ec3eb180c1ae42588561c83da5094686c6b20e1162394cf26296c4bd193310000ae0b393e2befd98700009e21042000108bf0420005f99272f04e62e07d7bb23, 0xca18459117ac4ac69a1e4165c2507de286facedadb466760035a6b9d6ecd728e522338af1e306c7d8ff19633c68081ac3a668e2f51e27071ed6c00050097ae711b4365ccc85db623d0e959d8222f0d60248bd6e3b019d800, 0xd6ed5dc78fe336bd184b476c97aef65ed67ecc8cee266ea3f8006b2bead90006b4d724b025e51ca594315e2cc798b71f62ec7f8bd83632c678d0103a6478d5dc79c6336d61a3b5b0017eefeb1841e21425eb965aed8f2603, 0x49496a71b090017ec25eb9bfac6107b4365cd889608565a2eddb311ca6ccc9697cc52d4824b7f68e135842f4cad8714d326c3a3f9cfe2847834a270c28ae0688819d612001db5fd5da1f4afbfd33a0035a04b65cd6f5c92c, 0x612bdf128fa2f4cb991226430d7b0260525581942a7767ec240024a4b538d9f800bf612c7d32e6bd7f6f40a765a2ec953b4720dd53809504479dcb92a0017eefeb1841e12f5cb1a258d0db12854eecb9a3226430c2720ded, 0xc6b24918c2d7f07cafc09e78abdaf9046cb1abb8a1be2f46930a1fe259838256883f4cd16875e9545232583c5244cc816580035a1516f00035a13c27800025b3c25c445acb72000cee9d3096c8002fddfd63083c25eb9, 0x6f7e98ce5822aed5a1009d8079424a88703348fd03e8202dc0036b70aec00497e660d9d7db5716e024006b4c8ae34006b4c8ce18002fc07613db96493c44600fb656664f194b78222e457bb23142d49be656608c0d9637a, 0x22ae01dab42012d3f6026f3ca1254424b70334a2fa7549f3725d9f73ee0017e03baf75becd37a62e79324e1165bae42589210acf09706ac0791dacb18146c89c30242f4e359c5ff748e99c7356c4b90cf78973fc841d299e, 0x1be3491ab577142f58509604ad10cd16875e29192c1e1850a47b11094c2dc002fc076c5cf2649c22cb75c84b1242159e12ec0791dac93c6f028d913860485e9c6b38bfee91d338e6ad897219ef12e7f9083a533c0dd8ce58, 0x598b06d3533a74cf573dc2220001c653bd5156176d23ac6a86c25c9affaae915275b769ae8dbc5cb7099bd3a6c813d7e03b16e7ddb96493c44600faf7646d95998a1bf84f194b786a43e451b7c04d95982116604c0c119c0, 0xbebdd91b65666286fe13c6524458e35235e3e451b916f8098f7e56608459813030467006fa35194d5e50b8a17a88d121cc3eec2ad33977ba3fc4b2eb33404983b4475e3f4b40a47eb09cad364001ad0831f7001aa291eab, 0xc9384596eb90962159e12ec0791dac93c146c89c30242f4e359c5ff748e99c7625c867bdd2a3533c0dd8ce5822a891c03b538c701a7ca14963b4c316d8bcd90002edadfaa291eaba434997e03b09edcb249e20f64632d01f, 0x93a8c1ca800bf77f58c20f097ae59daf7c4a3e89517a65cc89132186bd81302e0650a9dd9fb940014e9b5ae75c7709b5800afb4c1b3dbb5394e973ab0b84dac00580a66a71b38005f80ec27aedd5148f55d26aded918b9e4, 0xa435bdb236b728e56d35d15cb70984b3716e0019ddc9b84c25848005d77eefeb1841e12f5cb2d176ceddb31a258d89a1a854eed1997226430cfef6e4162394d9992d2f98a4dfb52170dfd842f4cad8714d3266be69b0e8fe, 0x5704f8b39537e4e30006a8a47aae90d6f59ebfa9d3095b4af2d336b0014ee9a2e9612002915b35c0bf8005b1bc3769c42d07194ec88000ae348f545635435ff55db1bc3726c22fe70f769c42ed7195629db2f16eafae6110, 0x10acf0973726b228c125ff748e99c735674a8a10d03a06e455af38069ec64cd9b434f269c6000bfb7ec5db18718251a53260017f44a5fb63083c25eb9176ced8d362686c9b20af45f6c47148940017ec42dfd76c180382d7, 0xb66e71cf5a616e0016dad0a68e7800568b00aedce000a7576567b9a000ae16bb2609ebf01db8cc927898b91803ebdd91b65666286fe3296a46a07cb7c04d9588b3020466d11421a934e64003265f80ec27ad7570cb425900, 0xbc36ced52ed5a0b6ecd5a6572e895dd7fa74ad973dc674600290d33576e8800532afea85d080016f48f545b1ae378550d61a72a995adda710e80006a8a47aaeb8de1ac6a845b91070f67ed0ab8b40dadccd3b566e6965309, 0xb92b5dd480016faa291eabac4a7ed8de1746b31d4d3a734b3d60ac7b357195c2c6750e8c002ccb635c6f0aca7537196bad057d61aee2b7752002f0af059177176d9a65eea1d4800aef5e15cba80002df54523d575894fd71, 0x8420017e03b09ecb42590010acf0973726b228c125ff748e99c735675ce951a83a06e455af38069ec64cd9c035d285db800748e9911bae0017f5db5fb7281f43488512859ca515f7f2eb000667b3d67d4f29fac6ea8005cb, 0x17196bad057d61aee2b7880001d1ea8a47aaeb15b1ae37869d39a59eea56bac7adf7195cab858ceaabbb87bb971dd604f5f80eddbe493c4c5c8c01f5eec8db2b331437f194b5235e3e5be026cac459810233808d511ca1, 0xd576c6b8de1b43621c3ad0bb4e21d1800ae348dd0ea8d5758af0ba3a43086d9daa5dab4175d6fba2ae1d5387bb510172dc674600175ae6ba3100006a8a47aadd1d2116f5894fd717436c6f0c215cf1015b2c7b41769c3c21, 0x19a735802cd8008006a8a47aaeb157116ee81d1d84842e1ed0a9f5716805b800740e8ec25c9ae348dd08b7d51aaed8de1bb4e2176aa665f4de985a1b10b6d9edaa582d915f521adf731cac21000e55ca395000e8f54523, 0x7e411124af7c4a3e89517a65cc89132376bd8101726bc0b3a7032950880002212c6c4d0d4ab4665c0b9132379d29b924c834920004a5fb10b7f5db0600fac3987000bf77f58c0bb6942504a000cdb9b9d18006f39bf383a0, 0x196000770f1920488006b42443380033b216926fd88512859d7a5fd630bdd7f8fa1dc3c46d0cb86b098670cb001ad0788f1001ad0770ee001ad08590b001ad0a714e001ad084a490017ec428942cf7f58c20f097ae48c33b, 0xd8284d79a8678d28006b280ecf00033cc92c5c8c36503e9b8002e76d2ae16d56f594b06b8dfd76d7ed9d8bb63018196eb910a83c3589427c59d875db08850d2494e7ec1d5f710b1964b1428ce244c472997c37ec22480ef, 0xbc09196b384187f9f205e000bf01da6e65228d50d73b40d297939380ec5dac934c921683a02465afa6ffba671ce001bb4a000bf01da6e65228d7939362ed6724874048cb5f95ff74ce39c003780e0017e04fc22791b91e2, 0x598afa9d33db98b9db4e7da6f9f33d677cece81d1d7319613d7e26e6dade1a505ec22bdcf2372c92788365fc23196850b230a26bd8e3fe4187f87216a8d232c006b27fcff80026e6f0db57e03b652bc9c9b1732cd6724874, 0x931098005ceba152d75c21001aa334e6ba47aaeb13aa5716814f802d5978465d30b4d9e166677a4d5bf3b3a35dab79d05e019600354669cd748f55d62754ae2d029f005ab2b8d63542c405bdb1bc2b6975ddfadf4d2a62c1, 0x4f8303ef9060016c53a6fcae17e26e076ca5bc0a384cbc9c985e62ed6603e490b41d01213465b7fdd338e7d20ddc0426000bf01da6e65213d662b8c22bdcf2372c9278afe0262302847c8236466bcd437c22cc090d223, 0x7ec1d429bee2162e491311ca6cccd83527fccf32b19f088001428ce244488005fbbfac6107eb91760ec960bc534bff5c3b86102e495b271720017c65ed722f17f92c16c2f0002b859909afebb6bf6250348852ce52a41c26, 0x67b77eb7e7da6f9f33d677cece81d184409ebf13736d6f0d282f6115ee791b96493c41b2fe118cb42859185135ec71ff20c3fc390b54690880015c56f6fc00afebb6bf6cec4a06065bae442b182ce1ac9f20f088924a7143, 0xb4ce7822000ae348f546abac4ea95c5a053f58d50e69cd60085beac0894ce90ac157f4eeb72b3594b4eec844001aa334e6ba47aaeb13aa5716814f802d595c6b1aa16202ded8de1197086b3abdb98b629d3096fd09ad32da, 0x14cdbc9d3251960016c05ebfaedafdb3b7282e75c84b630c69b120f68cd0d3ba8565c8990c33fbdb90496b7f68ea6939a7048c97a85875001a4e9f85e001aa291eabac5785d52b8b40a7c223996d74ed59b9a612b29ce5b3, 0x666c71be0f95f2d48ff30422cc0981823cac37dab9017142f5850963c6095c099a3d8ebd2325e96a390002fc0769b9948a35b0179bc32d096248800856e415dac874048ce2ffba474ce384bba52260e81b91576ae01a7be9, 0x58e4895f5ccb063914fd63088003546abac54eee02a61c958491000b635c754523d56e1eed38816f58af09105a0a9ab08e4b8f701732dbba2440002d80bc1d427afc4dc0ed948a3197924f1317230445793236b2e457b8a1, 0x1f2be4d1b5222cc0811e56450854da49229c002d8dda7104ac000b7d5148f55d62b635c6f0b87221769c41221c96f2e62dbb557015f110001586b1aa62440005bea8a47aaeb15b1ae378422387bb4e2176b2f2215f56ddaa, 0xac1c0429382ce54df499f000b5c27afc4dc0ed948a329ccb42590010adc9ac824bfee91d338e6ace95142150740dc8ab5e700d3d8c99b36868a4914e000bf01da6e65213d6be493c4c5c8c1115e4c8dacb915ee28599b7c, 0x14613d6632d09640042b726b2092ffba474ce39ab3ae74a8541d03722ad79c034f63266cd11ae922d28005fd76d7ec4a085678cf000167ac358d8833c000b30a50695fec4000056270f957f80057d7316b94ebfaedafd894, 0x230bc991af7142df0d19be608459813031808c50a8d985b79c005a6b78aee13000d5158eb0d23d5758975da667813d7e26e076ca451b4ac927898b9185e4c8d7b8a16f868cdf1af608c0c600db1950ddf70005f80ed37329, 0xbcf7ac005e7bfaedafd8940f0cb442dea2b779c001670b04e1f5dea00013d7e26e076ca451de765a12c800856e4d64125ff748e99c735674a8c50a83a06e455af38069ec64cd9a237b252f38005f80ed3732909f924f1317, 0xcac8c50a9bd9297ac002fc0769b9948a309ebad9684b200215b93590497fdd23a671cd59d2a3142a0e81b9156bce01a7b19336688dec94bdc00175dfd76d7ec4a07865a216f515bbd800354563ac348f55d627dd4ce90c26, 0x4d60005cdfbbfac6107a9550a12d96b3b76c0e01b32a76aec59726b4b48991bce946e00354563ac348f55d6233f606f5dd15d77b027afc4dc0ed94deec927898b918222bc991b59722bdc50b336f83e57c9a36a445981023, 0x178a69993572fc2f8005fbbfadfc5cb1841ea14428942cebd025eb965a2ed9dbb65b0088103a76007851337575ed184b1e74e097a7539717c2559934e17c002fddfd63083c25ad8572dfda38bc4f2a69970074e097926d13, 0x6f7e89a3e4700fa40e8480793f80e8005f80ed3732914613f54523d5758b249e20d8c5c8c65a5e4c8c3baf7142df0d19af608ff8660537a8f54698530017f6fd8941722ec2588563059d07af450a8dd35b906ea2f84b1e7, 0xae59d5d1ba009000354571a46a84915b3573aad6c5335b55bd662be67b9f55ad56ac7586b12fc4dc5381db296dade33e5c11479eb3be76740e8e9285365bae4259006e4185ac8743c809308b38bfee91d338e80e830ff215, 0xcd200ad0e6b543586b1922b6765895ab5aad7ad6c53317c122d35d1598fba93581746539d057dcf19db3b8440015c754002b4348d50ab5aac48ad9deb17daad6c533b2cae6d0561cd39ad75adab03632b781d59812024000, 0x16c6b8de1bb44ad63922542a7aafaa6ac8ca800044b635c6d992b46ea54000532208dc002af5c42dec5ab9b3f6855c110000bb1715ceba0bac5b8006fd79163de55d0ad5635670a6002d8d71bc3aa291eabac42dc22110, 0x5a0b31f25c776ede3249e262e461793235eec71029ef3fd1bdf7000d68565f2000d274d9ea8000895c733da157368195110008ec40000474e01000667cd39ac01005cdee8dd3800cfc00c02800d0001401e86d05a1742003, 0x3c4c5c8c1115e4c8dacb915ee28599b7c1f2be4d7b5222cc0811e5646a88ce04a1a26000225b1ae3785ea8050a776895ac75db77f37ba37dd3a9f7000ccf3a675000cd19aa748005daf553713c5f80ec27d5854d4c28f548, 0x5f80ec27e493c4c5c8c2f2646bdd8e1ef3fc81637def000112d8d71bc2ec5f7110bb44ad63d13a3ca9a9dd5f57cb429b29bb99588910e4742bb299d21582fb8006ab5374d80029bccea6c002ed5f80ed3732909eb31dbe49, 0xbfa091d3113d5b7fdd291565a2488904c71c0dda60a3700d3db78a664abb03e15c7d77c8006b4c9b7c40026e278a6e9b5625f80ed948e474372576378a96f92f7b2dd7212c80359048ce0f79fe40b1bef80004dcf91bc13c, 0x74c44f56dff74a45596892224131c703769828dc034f6de29992b56336c676034d0af7c89d0e2a78b89745e5bc6da4e1a3992d7cc0004b25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934bc6821480318, 0x1bed5c808bd614258f1825702668f63afbe691afa8001257ec1ca074cf2def98005f80ed3732965a12ef98576b240ef910300012c9735922279308eb9c06c88bd6252524b3275f1c98e6c8cb06c64d2f1a085200c62fe824, 0x334620758fd3d8ebe40cf58d6919242593e72d0c4000b7b4e984df8001a4ea05f7000a6e9b5625f80ed3732914613ef85cc57ae857654b207924f1317230445793236b2e457b8a1666c71be0f95f2d4982116604c0c11e56, 0x7c848950d7bb437d56858857b5a57357e278bb57e03b65228c27e493c4c5c8c1115e4c8dacb915ee28599b1c6f83e57c9c56a47bd02b0422cc0981823cac37d1ab57380405c50bd94cc28ef23a43a3fcf1b97942c1db8b81, 0xc03808002e255eb0eb5601001a4e97dfe0019f92cd265c5aae9adf90019fb49941968000ef2482885333f259b6f6d566526d574f29aae22880033f51d4b20035a148490001ea941cfc00cef000d68504a08005374daaba6e, 0x420679ab009092e058cec05d6a46e8dbc9568c96be054b67fcb898ebef72e204b2978859390efb8a2c0211831313e1e49050210c0828005af812e3e05000b5d6c5cbc080035a0e91d20035a11e23c000ef5f9283a4eff002, 0x288416d55c028641400318bfa12d9690025cd6412338d73a4c011113c984701b222f58949492cc9d7c72639b232c1b1934bc68215d3113d5b7fdd29151244482638e06ed3051b8069edbc533252895a8f7d3cd574feb15fe, 0x4e450a7cd67542a7ab8d89b446395c3c90015beb42e131c0002592e6b2444f2611d7380d9117ac4a4a49664ebe3931cd91960d8c9a5e3410a4018c5fd048e9889eadbfee948ab2d1244482638e06ed3051b8069edbc53325, 0xd5b7fdd291565a2488904c71c0dda60a3700d3db78a664a510cf3566708400494123c3a749eabac54fe909055d8f265e142b977256b90500159e902a153d5c6be5a231cae25e000c054f349eaba42bb2b11432117dee5a16, 0x554ae0d3a1abbd7817697fc0400024b815d96a575a91b4b354fd4bc001ad0a2bc900180a9e105cfd49b5590500180a9e04b25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934bc6821480318bfa091d3113, 0x4200265e6020f98209e1ef7be1902956eaf6fad6f93ab67586b1aa854ca754fd970a4002ff5715b2b7eef5e0c0f5bb03563a80a7969587c1000303ddec0e002f060655181c005dfbc0bb703000acf48150a9eae35f2d12d9, 0xa40018c5fd096cb48012e6b20919c6b9bfc815f26aba7eea55f802ac4444f2611c06c88bd6252524b3275f1c98e6c8cb06c64d2f1a08574c44f56dff74a45449112098e381bb4c146e01a7b6f14cc95ab19b633b01a699e, 0x10a4018c5fd048e9889eadbfee948ab2d1244482638e06ed3051b8069edbc53325288ce10819e6ac02424b81633b01a6b423ca81429143210b32fbdc7b70859392ca58f2227cde6b8a38cd105a0e2fb69ed1e3feb903b413, 0xa7ba6c290005c86f6f34ab5cc2c6d45be88711863cbc00050d665c7b816e2d32c75c97988400020b2d29e6ab2834fdd4abfbfc12c97359222793088e9d7380d9117ac4a4b08f1de79358894e4ebe3931cd91960d8c9a5e34, 0xd7380d9117ac4a4a49664ebe3931cd91960d8c9a5e3410a4018c5fd048e9889eadbfee948ab2d1244482638e06ed3051b8069edbc53325288c918cec069ad58a091e1d37fb4a802a7fa5f4c69a7523bc29108b5509a5e605, 0x67084004908b5549edba164e450876120ba369ade426464a3dd105ea743bd74cfab8e8a0840004b26f518aeb9294ccd13a9a483bc772bb95b731478b1b5110e230c72400035a1201de0029e4b4d564142592e6b2444f2611, 0x5a065e0000a52d29e6abac44142592e6b2444f2611d7380d9117ac4a4a49664ebe3931cd91960d8c9a5e3410a4018c5fd048e9889eadbfee948ab2d1244482638e06ed3051b8069edbc53325288c91ab19b633b01a699e, 0x1244482638e06ed3051b8069edbc53325286b32e3db556250ac4d88b76500322b95d81f1fa6090012d29e6abac54ce9d2ec5d371ca190aa4f6dd0b2722852267e57fb7668950d24ae380955608000b11645d7bb6b4301000, 0xa61732bee09a4f6dd0b272344a74a1489af95d4851d20287bec44110c8050005c3afa1492c9087c84142592e6b2444f2611d7380d9117ac4a4a49664ebe3931cd91960d8c9a5e3410a4018c5fd048e9889eadbfee948ab2d, 0x964b9ac9113c9844776b9c06c88bd6252583bc294b4a79aaeb1129c9d7c72639b232c1b1934bc6821480318bfa091d3113d5b7fdd291565a2488904c71c0dda60a3700d3db78a664a5118cec069ad08f299e6acce108009, 0x14612dac9112017f4125ff3c98475ce036445eb12b1910ae99d29152524b3275f1c98e6c8cb06c64d2f1a11365a2488904c71c0dda66c069ad08f2ead33cd599c21001349d0b272344a7644d7caeb620099ef0c9044e9000, 0x33ce39ab3384204548983769802451ec069ae01a7b6f14cc94a21050a4420778eec1096502cb4a79aaeb11de092e056babb4b67fee3db5b69492b29420d474963de63872b85aa8d88f2ca6d0c83200c44ebcc0620018c12e, 0x71c0dda60a3700d3db78a664a5118cec069a679ab338420024778eec100515d831b6a3b01880010a4b825b5922279308eb9c06c88bd6256324018c5fd048248893a665a132ffba525993af8e4c737ab49491960d8c9a5e34, 0x86a6044dcdf062002dbdb5598afadb4da000b5d2ddc75c97994b4aea3664ce90002101488284b25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934bc6821480318bfa091d3113d5b7fdd291565a2488904c, 0x25393af8e4c736465836326978d0429006317f4123a6227ab6ffba522acb449112098e381bb4c146e01a7b6f14cc95ab19b633b01a699e6708400483137a8c575d333a5732e1ae4b8e50c854daa4f240a12164e42c64a4fc, 0x69828dc034f6de29992b38420679ab009092e0537b19d80d35a11e528642a6d5272849590b2729133f0719a20b5490fd4c24c80c1f59d200012c9735922279308cb40a5a025e0eed7380d9117ac4a4b077a59a79aaeb11de, 0x912a7e5759e3de2d54627688f340458b5001616e3ab19120002592e6b2444f2611969a025e0eed7380d9117ac4a4b077eabac44a7275f1c98e6c8cb06c64d2f1a085200c62fe82474c44f56dff74a45596892224131c7037, 0xd012f0776b9c06c88bd6252583bd8c5fd65a400123384b242102be4a79aaeb11053bc28effb1910ae99d291525393af8e4c736465836326978d089892224131c7037699b01a6ead33cd5908009b9970ce95c7a69604e1ab1, 0x71c0dda60a3700d3db78a664a840cf356012125c099b633b01a6b423cb71e9a2164e49daf32964752ba7d9933a204e8dc134b61f29d5bf59450adb993000cf4e1aef472aee4b5243449d8000310964b9ac9113c98465a052, 0x4e45094faec9f961ebfaa116a0005a8310964b9ac9113c98465a052d012f0776b9c06c88bd6252583bd8c5fd65a400123384b242102d3cd57588829de25393af8e4c736465836326978d042ba6227ab6ffba522a2488904c, 0x2592d0296809783bd8c5fd65a400123384b242102be4a79aaeb110525393af8e4c736465836326978d042ba6227ab6ffba522a2488904c71c0dda60a3700d3db78a664a679ab2100122d4c9943214b5ce9527b6f5a699a16, 0xd5614b401089783bc188b502864ee3d34b027495dd24acaa740a000a674e9762cab7f6dca11d20009665a6abac450c852d7a4f6de99a164e4509764fcafea86b8ad955581cc9800063ae42592e6b2444f2611c06c88bd625, 0x12d0ef141bfc00b008310004165a04b25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934bc6821480318bfa091d3113d5b7fdd291565a2488904c71c0dda60a3700d3db78a664a510cf35667084004d3c, 0x5af49c5aa1534524829000220abf54535ac3aad50d3ab3f6855ba1a34f2685a8009687792ce805c52f2b5535b803bc775360a54ce9d2eb5d2bc2d35c659850adb852000966132bb37b6d6da4ad1d8a3c58dbe88711863852, 0x25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934bc6821480318bfa091d3113d5b7fdd291565a2488904c71c0dda60a3700d3db78a664a512b553620b2d192356336c676034d33cce1080090a450c850f0, 0xbe3931cd91960d8c9a5e3410a4018c5fd048e9889eadbfee948ab2d1244482638e06ed3051b8069edbc533252895aa9b56220ac91ab19b633b01a699e670840049439b56aa939421d8858900b50007780a0314b2b8a9a84b, 0x700d3db78a664a510ef319d80d35ab1050280c52ce805c52f2b5535a6c148778eeb782d6e01bd5d72b6998b188c322218ed1d96dc0a0000a5730ef014062965715bc9694d42592e6b2444f2611d7380d9117ac4a4a49664e, 0x5576cc5a80055b5a6b82ab5a577d6cde15b6b4298052000b63025c90620025a04b25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934bc6821480318bfa091d3113d5b7fdd291565a2488904c71c0dda60a3, 0xc6821480318bfa091d3113d5b7fdd291565a2488904c71c0dda60a3700d3db78a664a679ab3384200258cec02892d00a378062556ff6950054f82f5cab97a5922eab28647a91d2e0a4a8956a7416b4aa85254028002b798e, 0x5d8c26c718865bae425892200215b90570d4d6412338bfee99c71ef40a841d283a06f1c48ab5e76ae009d34f4b6f9578a4b0281262fb813fe1480004b25cd64889e4c23ae701b222f58949492cc9d7c72639b232c1b1934b]
private def c_0_2 : List Nat := [0x10adc82b86a6b20919c5ff74ce38f7a05420e941d0378e2455af3b57004e9a7a5b7cabc52581409317dc09ff18e00176d695f80ed373291474ba9b29bac448a93aa1b435ec9e5f55a14eefbd885ccaf6e6be4bf0afeb7d21, 0x5ecc305b2f76025dc5b0006e8094495fbcb40df24b8e046d5c77049068ebf5f37b67c0d0006b2092ee41cb8e75e08c10a6f74aec81a034000eaccbb146cc71c770004dc4f14dd36ac4a85f22fc076ca451b2dd7212c49100, 0x681381d8b61462ef24b1717b85d7ab04d6e4bf0b344be82a454800cb424afd834098ee05b3ba1dc1241a0001257edb1bb8177924518ee720e5b2da3b532458770001462ec4964962e0975f3611dc0035a0bb1259249430b, 0x5b62d80055aa52b355f834a65799740a90014a6dc2c6068001c131d2f2084006b417624b24b17bf60972d0370681381db8e16c08c108a3152ebf5f6b7bf98430b3b2d7ae62fa35c6263b80500a001ac9878ee001ad0495fb, 0xaa93ab36e6ecdf752e92cf23200290d33a6ee8854d1ea54918f65f31dcb8aaa10a5375c48c8007ab552f1e7e9d4bc336e6ecdf9c6ea1085dc428005debc0415769080017533910500152ee829bae2a91550b61dc002ef5e0, 0x53d626d159057050c006b4c92c5efd9d01167fa2c3d803978c87c2957f59d50a9eb1368ac82b82860016be05b8e7f8a10005cc36702bc31164b8006b40142eee82052b32ddfd8302400029bba2a674848cacd5976d561bd5, 0x1487981cb44177adf0b00aa434cdd106f2a4b5e8f0a923379aada463d97cc9012eb9e3b9732c2b8e3b8006b4bcd4cd6b80a1241be908bbc92c11a2168d6f8590295996e0c1f192eaa05086e94325c000a1831b96afeb3aa1, 0xacf6a550ac7af4480006b41257ec1c9f59664b9281458f6510006b440a3008d45d13d05445e93a4c7e4a412e286001029598cc4b80052bac0b1d4dda9b0eaf4900000142ec492eb0eefec8c800d694dc12892c937ec1bb03, 0x23373902d1e5761382538148c7b0902e62851a1f193608d58a6411a2400035a092bf61380504a7027b05deb7c2cbb01cb442ba466e720504b4d2c0dbf7f6b60235c7990acc900c02351a22e9434c427a0a88bd26f5693144, 0x38e00216c9645c64c005fb09c0ef24b1708ca31f3d080188b6169770014dd6bdfb09ce04130a3077320233c31162c1ea831b96a30e9d08994780a28008d0f8c8d04699050c006b4177adf0b2ec1257ec1cb442ba02837ad7, 0x72d10b43041bec947715d0de5496b9195d973902d5ba9c7b09054d286508e28dd48d4795d9e633808c6dae928a4685545d82a644458b0d26f5418d40b97498d19d32ee64c063db38ef20d502f86e510574aa05e00359402, 0x5ae466a75ce40a382f355b3d8482a69432840be9a581b7ea7eb357e58eaf6d482f001ad2f30bb1259258beb7c2ce6189dfcd7adb80504abf61381de5471395810d37146380bc82506e5ed83826be8df186b816e23f5818a4, 0xb9c0bd712ea7ab5533f4eacdb9bb37dd4ba4b3c10800d6824afd84e04d9258b8bbd6f85afa3986260282503bca8e272b021bf9af5b702506edf186979702dc4bdb071fac0c520396885a051b041bec94772ec2bb4dc37952, 0x380e285eca66148e51d09672e084cd3af05e0035a092c922ed8beb7c2ce6189dfcd7adb812dfb06ec341cb4409c09afa00a0940ef2a389cac085be179702dc4bdb071fac0c52168146c106fb251dc575765370de5496b919, 0x3de7f902c6f154002d0ab953d680270005d973aa75305a0bb6b4afc0769b9948a309f4d94daa1ac5686bdd8e1c971d74d3a57f5bc63e493c4c5c8c1115e4c8dacb915ee28599b7c1f2be4e2b52608459813030479591ab57, 0x6e41e5ac874048ce2ffba474ce384bba52260e81b91576ae01a7bfa14cdbcae3251dc00176aeca9d73817d3cac8b60270aad2772a9fabd1c15ec1780053ca82cd0e00009b9bc3e45f80ed9493cbdecb75c84b200d6412338, 0xb435ee9e2bd5b172adeb78155738776493c4c5c8c1115e4c8dacb915ee28599b1c6f83e57cb523fcc108b30260608f2b0df6ae405c50bd614258f182570266903baf4ce97a6202f000b617e03b4dcca451b2d09624880085, 0x5e4c8dacb915ee28599b7c5f2d488b3020479591aa3928450c001c638070e53142001785f75b35da112d8d71bb414953530a3cb4017d88573669ce2b25d94e5d0a9eac84800051ea60bf01da6e65228c2782f738e895cd36, 0x33a51000044b635c6f084f5f89b81db297dd6cd76ddf240441bf3d500b9bef23a30a53a953122ac155eaa0e0af6b1af2943096401b93590497fdd23a671c8d51c83a284d798c920000bb57e03b4dcca427e493c4c5c8c111, 0xbf62144a1675e97f58c04b65a2ed9dbb669ccc9a88962ee001252639c8514005fbbfac6107eb91f4d0c7d000bf62144a16776d7f4225b1ae37848837e7aa01429de4b66bb6efe6f7473a891560aaf5507057b58d79440964, 0x6608f0e83363a54d87053caf76215ead850f72a80a263a4001d153a5d8aecd9a27adf26d5c9a6b1c7480004b65cd6d96b4e092135a3a7075add0cc9936e0718e8000096cb97db576d08f0f434673e9c195bad33264c000fa, 0x3a600027218b0347a984e44ce74dd12e9b8f7192f2d89e4179131de00147a9b0e0ab76399b9d3000cec275fb0963e997218bfac61078b94efae4f0b4610a250b3af465a2eddb1770922e1bfb4709aa693819373e021c7afa, 0x67612c7d32e3c2d1907b2d172ed891560a90139472774308bca292a2ee748248b86fed1c26a9a4e17a4ef24db1074d762673c14f12f2d850f460e9000d56780f00004e091939d0d3c00028f5303a7639d13375d356ee38e4, 0xa60b42c0dfdbf6c635cb3b0963e9971e168c83c5c9d2ccfa4d4da774314f1ca28544c5ddbfb475349c1c79d3a028bd19dcdb9cb9933dc65b097a8c1de0017eefeb1841e2e547290b9c74c005305a160576d1ebfb7ed8c6b9, 0xb635c5d8ac7a7757d5f2d0a6ca6ee45cc244e503a977b76dfda3aec4cea414d2734e091a86875000482fd88512859d96bb6bfa112d8d71bc3478a25da256bb43e95f3bc1ad6614a7f24ac002ed3bcb1abdab9565668ef000, 0x4e0919d6df8332d49c7a5557edc30e509c3a9ed13d013bc0019ddfb0963e997218bfac61078b94eea6e9b6b93c2d197654b45e514951776fed1d4d2673c0510005da25778553120bfb7ed8c6b967612c7d32e3c2d1907844, 0xbb41d6b4d2ea6ca6eb1122a4e13950d7b3bca3a10d4b5d81d40033bbf612c7d32e4317f58c20f1729dd4d922a6d58b5c9e168ccb44a3b6289739d0a2f1c8af4a2dccbda4a96831a2ef4eefbe416fed1c26ae6622ccd4d273, 0x57363976521a6ca8a97120000a5429de15da112d8d7146ecbeb2acca277f5db5fb1281f4348852ce57ca53f90ea00095844b635c6f0aed54d77c3a9100a6e9e97536536e1c2980025778553120bf77f58c20f172112d8d71, 0xb341d4005e152abb6ef844ae214c3a920220df9ea805cdee8e75557a6d4b9532a2ac96694f8530001d54a853bc2bb42257165f5f6b29205764ae9b29b744489762a1b1c480002eda5ca9ab255b53eb12cd53a5444ac0056f, 0x722bdc50b33638df07caf93466d5a91ef40ac1181303047958690c06aef185e80c6150b1249d58de798005fdbf62e4a231851c83ca2000ac95894d92b0014d951564b34a7c90000bbe441bf3d500b9bdd1ceaaaf5815129f, 0x6f83e57c9c56a4c108b30260608f2b2356ae701c50bd94cc291d09672e084cd3af3cc0029d29b2455a6912a6256a7dd5537b0960c722bfb52bb2a594409ebf137103076ca49e3e4c9278839943146c5c8c5c7222bc991b59, 0x38ad4982116604c0c11e5646ad5ce038a17b2998523a12ce5c1099a75e7d40053a53648ab4d2254c4add52ed3ccb415dd7758cafedfdc65d952ca204f5f89b855103076ca7249e228628d8b918222bc991b59722bdc50b33, 0xd7212c4910010adc82b86a6b2790126116717fdd338e6ac7bd02a1074a0e81bc7122aed5c013a69ef94cda644ba05074bff8f4604748005f80ed3732914613e9d2edc92788a1b17230445793236b2e457b8a1666df07caf9, 0x4308bccea7751cd18b2bc93c851593bf969f7b49502b070c68bbbb4c82dfd230a462394d4d2738f0bcccc9b6a12389b827b37929d168004d093a721e400148576567742b6ee853a53648895afc4dc0ed9493c7c828cfab2d, 0x769905bfa46148c4729a9a4e71e17999936d424713704fa6f25382b000a6eabd3a244ae56dd69a44a9895baa5da79a90aecba0e86b38e457b731685c71d37f5db5fb6762505c8fa0facb75c84b10ac60b395f65c209079e1, 0x256ea916dfe7520c69ee050567d47490357f59c1580053755e9d122572bb6febb6bf6cec4a0b91f45103eb2dd7212c42b182ce57d9756710483cf0a1845eafccea7751cd1a90965792790a2b277f2d3ef692a0560e18d177, 0xa794aaadb3d5b15fec22ec7441d4002b95b75a6912a6256ea815ab60716a5d42ec7454de90ac41d200163038b8d61168038000a6c910e457b71ee62d00700014dab95b60af4052697879815800a74a6c912b95b75a6912a6, 0xa7757dcf2be537732c1922ac4ca9d55841c80e0002c746ebb55312b754a7ecd2b91d20e2b3ba85d8b3290838000bb69e52aab6b3289b3d7580c474800bc2a5429adb5da112d8d71ad348953075bb4cbc9012b53f6695c8e9, 0x46f76963838b02ec55f2d0b99720749e6a6ca6c912a1be164976144a960e00055fa54a98f30005dab3289bac1d2002d88750895c51bdda58f7854aaed0714daafaa62400e0005e152abb6d8844ae21d51bb2fbb4b1c29838, 0xa7d59d22b8eb6d6857d45c002f09e645a8b4005dab8eb1d1680057cb42e61e6000bb6d0d9f570c384259a0ea00022031584aea93053001aa69f844574b36dadb75981100053fa4cae822000bc35c6d884452a14d6d875, 0x12e841d283a06f7ea371156bced5c034269e4e8510a8624d013d4cf0802b9ecbbb10e1000004bd737f578a99c2ebf5970a8672ebc1d0a800171d5b02b5b6b9ac682b00171d4d9225434dab15c0a680ad5358ea907d48182b, 0x202f19c50bd7740318542c1fe258f1a493aac1c12b44702efccd1683d80fdd7cd148c9705227c8b906c8d09a95e0ac0026e490bf01db291464f027aa1a6ca6eb132dd7212c4910010adc98c0576b20919c5ff74ce38fc9ef, 0x5364895087527813d76d3670ecbc1c05345b76ab159a056b42bed84b877316db3d57b36a9124854d4f4206493c41cd8b918222bc991b59722bdc50b33638df07caf93466d5a91f93dec108b30260608f2b0c51be34860357, 0xc82125bfb4709ac4729a9a4e69c12339f75a664e838f6e0cc5aab324785e062b8b89a2244d11a95e720e4000442a026f11a0002e6fddfd63083d4004b1f4cb99da21d72785a327743092929ce207e0017e03b4dcca451de1, 0x33a592e19e3a4ca001fbc9254fe4bb82c6fed1d4d2734e091a8482b000b355dd773c6002fedfb631ae59d84b1f4cb8f0b464302144a1675e883d968bb172eda9b29b0a648950d625a1612e62bd9b48854003fbda4a98d177, 0xad2b6d4d9225435ed635360eae1efedfb1727498c2a641e7794702c0000e29b29b0a7784912a10eae1d16ddaac4bb597a2eb340aefebb6bf6cec4a0b91f44603eb2dd7212c42b182ce57d9720f3c2d18e45c756c20a9d557, 0xa3cb4160dbc6cebb0160005374daf09225421d5c3dda07014d1682baf75a566adba420b2e65bc57abb1d082b000a6e9b526a42bb6b7d695b648950d7b0eae1d685c7b10ba573440a757357658e0580bc63aa63117dc16000, 0x65faa42982fabeaceb6ac7a44b6d7358d18e00176aa62400bc005e15da0e29b29b245589508530eae1eed02badb6c16682c65e8babbacc056002b3d7b5995dc162dbb02b4160dc367a0b0002ccb480b2e3d815cc0b0002cc, 0x241764e4535220f55d3e6f00ae8e7538705f51eac2d056750eb6d9a538b1ebed225b60bc000c7bc2bb41c6a90a60bcc4680a4f2f001aaf0eaae6b7acd5996d4e4000574b0dea988000b2d5bd6f24000015de15da0e2ed53c, 0x3f27bd02c6b3900017e03b4dcca5bb0fc3cc002febb6bf6250408852ce674b219d0008dd665b03bc0029a581544748005e15da0e2a3ad0a877314e57d5b7488f30c7b615dd669c8000b315f5b018e00015de15db77c1c0c7, 0xba1175e3cfd47571233000b0d745e345c002dbdb55987d400038bc2bb49002f05777d5c87555ef5737805746aea7553570e72153543aa8b40e92dba3d520ef57b593794ceafc4dc50c1db29278921f26b9096401ac9e6, 0xacf605762dba9e674002a6d37501681430000aef0aed070480e456f59a7d561988a6a938a15e55d0ad6b3920000bb4ce84f5f89b8a183b65212c803726b2092ffba474ce391aa39074509af31928400088233bc759d5aa4e, 0xaf6b1eafaa633b4928f2ba5b60c6e558157c720002eda277f5db5fb1281f4348852ce57ca53f933a0001c6a90a7784912ed5847d55d695005a5f4c69a2875929e99d1c0b42c057b3a4b316dd1e286000912edac94f4702d0, 0x5740c6e502f001aa429d36ac9584275705797269baba58a016ee2af05e0001c5e15da0ac17920a79aa4299c8580b36b7db05721d6c42d0b936115d29ca494c074adbad20ac000380564829e6a9bb40bef0aed2875bed82b9, 0x40b1ac748005f80ed37329146ae59684b200dc8353590c8091f7dff74ce39c00370ea0001c6a9ac214e9b564057786b802f5536715ca9ead15e56d54f46f76aee2c705e00015d70071aa6b0853a6d592d80e0b10af817d24, 0x1c0a7ab4579b40b6aa7d481d37f6fdb3b1723eb5c84b630cb9079e14308bd3ba8e68c514951776fed1d4d2824e09352bd101d2003548e9155a5b4a8e90009b9f213c5f80ec27acd4901d7249e262e461793235eec70fc9ef, 0x1281c03c0852ce54cadbfa1d20001c6a90a74d9602cd057784178e9afe4815c2a2b3e722ed392bb95b563d224a0b9ac682f001772adae44a0000c42af7aa014e4000adf5a16d2eca9e48000038d5358429d36ac8b36f0ab9, 0x230445793236b2e457b8a1666df07caf936ad488b30204795918a2837b28c178001d2bf01da6e65228c27aeb65a12c800856e4d64125ff748e99c735674a8c51403a06e455af38069ec64cd9bd36928d310005d77f5db5fb, 0x4ec00166aeba434da9ad3c592441345e55c89bc002c9bc6b0d7167ea3a9a00003859a0aef0ea958014c17aad54b5bed82b953967ec21c8bb577163d70a4f489c92ba5cc0c6e55cbb1abac7484f5f89b81db294c5924f1317, 0x2260dc8ac6d700d3c483f714c57192a95000b5d3e2fc0769b99484fc927898b918222bc991b59722bdc50b336f83e57c9c56a445981023cac8e5141b494a9f4002efbfaedafd8940e0204429672c8ff0a9a7c0015c2912a2, 0x7ee298ae32552a0001c2cdad0ae6cf82fa434da9ad3c220f5402ac9bcaadef22683a57851bac5adb6c2d3ab354b64aa1ad74f8bf13703b6529209e0a34facb75c84b12440042b720f2d64368243cd7fdd23a671c7e4f7ba5, 0x4ed4d69e2375e20001783859a0ae90d68a6cae4e9535a78b255b9104d0f56f25e500a9d91ba95b4eae14e592a86b5d3e27d5f89b99684b2002158db720769203cb590da28c125ff748e99c73a52260e81b91576ae01a78a2, 0xc927897b918646c70fc9ef40b1ad85800b996115eb060000ac178384deb36f0a955b55bed82f15ebaa2e052657d7316bd3a5ecbf563ddc60200178369586b2e932fd001716e22f0586da57b0000568deed5dc58ebd400536, 0xae55c59fa797714dab6a4d4e96bdc05d974185b0c000c2efedfb6762e47d04b630cb907a184428bd3ba8051d3fd858005f89b81db294904f1f230b62f9275c84b6b2798fc9ef40b1ad858004dcf909e2485f813db92f2, 0x76d7ed9d8941723e81f9180e0cb75c84b10ac60b395365c4a82c20f7d2784bba775004cda337f68efc94d2704ae0a68830f0000bc1c2cd05778537a955b577eb7db0572bc580d7057167d8330c70eabf3f6939d59bdd1b01, 0x652920516493c4c5c8c2f2646bdc50b7c36ac1181b141a0c90002e91ba716910c03470e98a0005f80ed37329146cb42590010adc8350576b2092ffba474ce39d29130740dc8abb5700d3c513e514c4e9928a2000b5d66dfd, 0xc041783859ac9195536a6b4f185910593735bf5e4bcab9992000057485766a870f76aee44065400180d65afa0bc1c2cd056a55766a8a6b7029b2d7579589c3d3aae14894fddabb8b9d8656db0caf69cb0f09ebf13703b, 0x142df0dab04606c50683380015c2ce59258eb7ad8338000b5eb1561ac653afebb6bf62503805610a59ca99387d2c900030105e0ac1c57dacac92c75ce572c2f54535ba34d950d6270f586b1ddabb8b9ae02bc29d5c187b0f, 0x616b2557dcdb9cdfaf25e55d8b994aa95000c3d8083859b4859c2ec61773987800070b3690b0105e0af54535ba36f2b1387bb5771735c05af4e9922a1670ae1ccb267195b6c304f5f89bb249e258e0ed94b17230d7591af7, 0x69e241f78a6280c94898005f80ed3732914613f249e262e461793235ee285be1a338a6d5823031a43746043a696002c533867000333d4ab9d74175d4bb16a819c000754c3d87800570e4ad030f000c041783861f4da9ad3c, 0x57772ed301ae1686c084e5eab5eb0d63adb70ee62c52277f5db5fb1282042b0852ce5909c3ed2260015cacd5f89b81db29490f9051b4b65bae425892200215b90616b21b4121e6bfee91d338e3f2815d291306e45639b80, 0x61e13ab0802cd39add1d967419d73b677ae0b3690ddcbb4c06f0af5b6044d74ae6a7569167e782260014ae6705e0e0022c3a794dab102b61e13aee581226c9177dc32260001783852b99c022c3a794da9d2cda42bb19c562, 0x52ac04005b7b6cb1d4a8003eb5ceba2b92260001c2cd05e44f3f259d0149a5e53600b4d69e2e205e0018082f070b3415a95cce01161ddaa797729b521ac4c3c27113b79101925c02260014ae6705e0e0022c3a794dab102b, 0x65e9d9514405cd7dec6a50d363a53104f5f89bb249e2076ca58b9186ba44591af7142ccdacb7c04c6d5a90f922cc0811e564628a0deca3698002b6db054b592b0a9e5535b99c00005e0ac1c5b73eb6d97ad35226722ed5dc, 0x58b5b6d82a5ac94a54f2a9adcd3400570566ac6cf30b698bb2b45cf4ecb99a6800b9d7417234c0014d98082f0560e2f0ddaa7977354ababfda5401697617a634d33858f6c9a62a55535859c000ae0e4a9e031b95772ed56f, 0x6ace951ca280740dc8ab5e700d3d8c99b3866d252b5c001aa55d5fe004c2dad800bb862161d35bcaba15ad6769a0029b30105e0e19c1885874d5a6de55d0ad6b3b380000e19c02fa6cc04c453549cb0dbf5e4057785a6af5, 0x59ed84005675d94da9e2c359693af235cae0acd58d6db3d5dd85dcf5ccbc69139c55b50dae000a78b2d61de449d59d762ccaeeac6d0b0bb9eb9ac0ac16cf50d3ea7c65a12c80085636dc827afc6b228c1d824bfee91d338e, 0xb01102a9aadac953eb08e05b4d84000380560be9b30169ace2f0b5ba78d7161acb49cae55ab6161799c0235c001791eab4c5d9602e7ae66c33a9d1e6f6c775303539552d840066fce3750842d36c6002ab54c55b592a18e0, 0x740dc8ab5e700d3d8c99b3866d252b7b00176b54580880b7aa9d9a55ae4aadd3db02bbd3ea7c65a12c80085636dc827afc6b228c1d824bfee91d338e6ace951ca280740dc8ab5e700d3d8c99b3866d252b66001aa29b2b9, 0xbee3a53104f5f89bb249e2076ca58b9186ba44591af7142ccdacb7c04c6d5a90f922cc0811e564628a0deca3670003545534ec74956acaab74f53ea7c65a12c80085636dc827afc6b228c1d824bfee91d338e6ace951ca28, 0x9d4d99d1e6fba8b3ea1e9b60200333e7e6c2d9800693d29a674be986c200299d3a5d4d70006a8a6a14da680005e0ac1c5e1a6cc059c34d6b9aa29a988574b0aed69500572b4be98d34d86b75676ccdee202e6ba294156e9b, 0x722bdc50b336f83e57c9a36a445981023cac8c50a9bd928e240002b070ce180a9b705772ed562a4352d85b0fae0b317aac1b02b99725a471200161afdaaee0800520acea85bd8006700e2f0b0169ad6e9e2c36b8f55bf557, 0x5ee28599b7c1f2be4d1b5222cc0811e56462854dec9472c00017b016f6ce14dd6207014c15aeca434cea59f5616e09c4b0f09d76aee5c3ae1586b1ad7576bd6c0ae6b497b027afc4dd7b81db29c927898b918222bc991b59, 0x1282042b0852ce5909c3ed6bc0017784f5f89b9a583b652cb42590010adc851b590497fdd23a671cd59d2a3942a0e81b9156bce01a7b1933670cd1496336001735d1bd813d7e26ebdc0ed94e493c4c5c8c1115e4c8dacb91, 0xbbefebb6bf6cec4a0fa07ec6040b2dd7212c429672c8cbaf692a41e160392f43c2c68bbbed68d90424b7f68e1349cb11ca6a69cfb2736c74179b321c4348603c673000299d62ac358dcb5c05af70ee62ef3377f5db5fb, 0x6fed1c26b11666a69385e973eeb4ccb523a0e3d2e3706638719923cc3a33113c4d9e42659880005ec059c29b07014dc4d213eae0aed02bbb8d7950d6ea6758ae02c15af5c2915c3b98e4958b0fadb61169d9a730101a5b9b, 0xe2d64121e6bfee99c70973f27bd083a50740defd11576ae01a134f3ca2a189049506e06679ff07d04454000b42b5ec41f5bfaedafdb3b1282e47d03f65bae42588563059d975ed25483d7a1e14308858d17768d904248b8, 0x151924f1317230445793236b2e457b8a1666df07caf96a4c1181823cac37c663577142f5850ff12cc1c12b441fa668b43af4b829192c1b2a4266420a8000cc57e03b4dcca45184fb42b5ec41f565bae425892200215b9318, 0xbb5102e002f6f6bbee1b245435b96f0ffae0e495b59a1fe001652c7b603fc00389070ce180a9b0a60bc15de1a434ccfab82bb5771af2a1736b9adf5d15c970cf1acf5aecbec4570b42b1eb6b3109ebf13703b6529209e0a3, 0xb87732de4da5b478eb8522724ac58799badb66ab0ab9b08e6189040056002205c05af732de34b5b548963ac1b60c48002ef3377f5db5fb1282042b0852ce5909c3ed33600163ac1b6078c00038670c054d8537120aeee0a8, 0x567795742b2afe3fc00044ba4b3c54000a6fa6c220005fae0aaba595c410000582ad5aa4222c25b14995d604b920bc0003805ece180a9b056e1dc111305600054389670c054dd6207014c1782bbc376aee440b803fe9d2d7, 0x819fb49cea6cdaa561ba333666c0037ecdf753389085dc2a0cdd89b3ab54cd8006fcd8c7fda2570ac6f299b5d066c0066fba975489ad5336002f25e5a779bf38dd5210bb555ddda74b4edfd7f5bab8159590226001bf5e4, 0x5dac3c91053ac4a797ead0b0b73197b12acf5ed7622da420b01600059b486d82ec57b5fd89000bc278d76dda05766c1c366d52bf568585b99a6f4eb2fa61a796d8c7ad2c3c00589b8eacd7e80005766eceb923c600017b5c, 0xbc20e116ea92440b355943adf6c1502beaf6c48005e15a00aecd82c07160ae658545ad9b55d3ca86a994e56f59ab2cfadd9587560a15e3466acab3a2d000b4176e9bd3b4c34f2db18f5a51680005766c1c5e105e66eed1e3, 0xbb4a9959d5f624002f0ad00580e116ea9d56c4ae42ba65e50edadb7b6067516800bc20e354922058b356056fb60a82c229ca614916d99dad2cbc005e10708b7549225a00b1892cd5815bed82a057d612b4a9c5b74c189000, 0xec5cafc17200015d9bbc2b4116b12b0a2118722d0000b01c5e1d52489892cd5815bd5c2a0b08c4800312bc20e35492265e7d589000059786b7db0570a8950577afa6756dd2265e00016038d53aac15d9bbc2ae8c453d, 0x7240008003a0740008002404800080100000baefebb6bf62503487810a59cad94a7eee240067ea4ca8950563696001669f56620033f68065e001169e3057676cd838b05732c2ab8adeb3565cdabb2b0d59de55d0acab3b12, 0x6bb7f18b03b532cfb0ba9a1883286cba7770c542603b0006bcdf1a887ce9c003982304600039862ee6c006497300005ca6e652bf027eb9096dc9ac824748e99c75ff074ce58c9c6724e48006a8aa749d75a3137a6b911c9f, 0x76d64260a160445b5e9af37c88d1da3193e0ec0039822c4580004c2581300012cc1c4b0006b42584b0006b2c1e4b00004c0980035960d09800324b17076bdd91b13666d509635263ac172b38b2f20ec0064962f7edc9af2, 0x704b0c42c3b04dfaecab3bcaba1595675ee002dadb75784b0000b945a78c15d9db360b01c312d5262355a5965f2f001ae26635bed82b8544d2ebed27aa76115f2eb5b0b02dedb57129b827afc652e49cd9183c444579323, 0x5668b40067ea496dab0d60552a7eedd27566af15f2c5b828b40002bb360b01c5df45b674f183b732bdd66ac9adea8982ac3cfccbda5d2797967d5e682a49a1345e85d13a1c1d8006fd796ecab360a0001da2d3c60aeced9b, 0x560b2cd83b5daa96ce9e345ac4961e7ea4b58154a9eadc0ec0002bb36df97bde460aaceb055853ec48004eacfda4dd1b050000af37ddf5eebdc0059bbbabb6ceaf75ee002eaab3bc579177af7000b3564a2d586dfaf2de4, 0x6a00014fa9dbcec1ac82b96ba0033f56253f5aad35245b579ef629db205395cb06696001662c1b4d4cd6d33e0019f997cbc007499565f9a78c740031559d8198b000bc37756731500078eefaee45a003035dd3c6002f0838, 0xd42febb6bf625030078682d04000b95709b827b2974fae425b186e580dacb50048c89d23a6bfe5e918a1a706c64e31bd34f271a8000706e11c1800706e0c003a92f45e8006b4c00ea4000b97364617935074e001a804c, 0xbaecf80003b5599f997cbc5dcc598eb314b2bb7032d967cc1ab83060000ed2caeec0cb673f32f978c598eb31558cfad5527ad5588faa9fadad2d835bc84d4e9a860260c00174ab6b00d40005625b4e89aed61542c19a0b06, 0xcfccbe5e0034b20ed7731663acc583523a78b89830000779f997cbc5dcc598eb313ea9655656260d7796cb3ea4f6a9a5a9fb2ed76132eb682c180053aa66d41642e0bb6d7400570ad2b5570533696001662c1b4d4e99eac8, 0x200798f30005aee8a9d2e9c04d740067ea49a2d9f000cfc0ed97cbc60d77d672595b34d755d2666358ac131daea139665ebb68c740067e076cbe5e306bbeb392cad9a6baaeb1526754ae2cd29f73349ee62cc57d6d18e800, 0x5160005ca6e652bf027b2dd7212c493726b3947018243cce11913a474ce3affa094205e91883774e0e9d2b8376a85914b19331b01d82880929ca7d381518a2dd5cdd3be77c002164e53edd58002017e9d38000998adc2000, 0x91c6dcd8c091ca0035a0e51ca0005caccae0b396cd82bfa9b827afc6524f0519df73678888af272213050b336466d4d1b52517959be3ab604458de8c01a4cb118c391de92458d06658001cc304756001cc3036f8001cc37c, 0xcaccc8500e21ec301e4032001ad0938e600040019032000400148290002e48c318d729b99d84b1f4cb8f0b4610a250b3bb641ecb5663f41ca13329b116664b4d8352170d1dbfe56c389c14d1c61cd875c7c99444394000e5, 0xae0bad622ce5b34d6c10bb230cb75c84b10ac60390584dc83ddb33b1283e93ba920f059cadb2e7d67850c23426a4e5a33271ca17014ce54d2904195ed254ff58d1771cd905a3b7f23794d88b334e0a68be35269e74287b08, 0x4308d1a30e570c3d893e5825590c968004949a6729270003d9c68f6001ad3220f60002e48c318d72cec258fa65c785a309476c83d96acc09994d88b3325a6c1a90b868edff2b61c4e0a68e31a6c3ae3e4ca221ca0005cacc, 0x6a0d40026e41f7ec9a800172d8194a775249bafedfb1f5ae425b2ec907850c23468c39493b86cb04a87b6431ca0005cac659cb66c1535542b32b835db78cf55fdcc658460196b9096c60efa0f6763e93ba926c0cbb241e1, 0x59d4d755d2666200f41684d0ba1f44b3e5996a975d273eb58ac10e51464d488af26b2e4426333097ae98d5fb2300d43636ec2cbf0da9a36a4be4f1656046a2cdeb7c756c088b0c01a48c61cc941ac0321d3fe3586b000398, 0x63039507832000e6d9d9df3580033f32f97800d835df63ba0b42685d0fa259f03b59c9656cd35d57498fab315996a9aee8ed19586b858270f70d625d9b78cf6e6527ac4b1896d9a358e6d9d9df25a0005ca595b39f997cbc, 0x5995c2c11f570ecc6d535db876f19eabf742b12ecdcca4f58b4768cac24b6b6da85ca6b0195fb2300d5372fc03ec8d949e209828c50a8b36a68cdf37c756364600d28720c8002ce6bb7316cdbc67ab32b81acb0477efe832, 0xcfc0ed97cbc60d77d672595b34d755d263eb6098eb87007a0b42685d0fa259f3315996a9aedc3b78cf55fac4bb35c16d832b2f61150ab2a720c8000b9cfc0ed97cbc60d77d672595b34d755d26006c7741684d0ba1f44b3e, 0xd12cf966527b540c95556164970ede2c467abaeecabfbcf4e6d42c60640001da5960d77d6ce7e65f2f167535d574999880363ba0b42685d0fa259f2ccb5549ec13873eb589aedc3b78cf575abf064a7da0d9ab08ae419000, 0xd3750d20800a55a2cef800d26c14d666f5866c4002ce5494f0d600025ba4f33e8525a00096e7ed064b40012dccfa4f4112d0019fb3f92d0000ef3f25965f2f001b06bbeb6567582a6baae935623eacc58eb87d05a1342e87, 0x5ae3a53126e09ebf1cd91865278888af2646d65c884c66628545eba5f2d49811160479591423137a6d2518e90000ed16832ccfa4f5436660a4b4d62a4362b3b37e8755e2df449df482e71d12bc60cc740052eaf8a8983000]
private def c_0_3 : List Nat := [0x5b2442e7b7eab176573262001aad52360000baeb154b5f2b66b1d35554cb0000b95d77b13704f5f97b9949e273646088af2646d65c884c66628545eba5f2d48d1b0222c08f2b2154626f64a2f900150aa1aaa4c40005caeb, 0x59cb52e4b8d000bac17ad9bfd52d672a465950d960005dd77d75a625a8db996543536aaab0a62001a6d96366658002efb60a794d6a1ad9220ab74ddcf6fcd9aecd585ccdb8002eebbebaee4ace4c5a6db332c55ad829e535, 0xa66d819654359da4e9eb2c0014cdb058055ba6db3b66ac6a82cc56eb08a95962ce5817fa91ad9658001b75856580001daeebbebac19262658d81c6d82b0b4f2a1ad9538d9d56e9bb9f5bd60b66a5cb2d61dd9ab0b9931000, 0xbfe25d049ef420e0f21a3106ee9c1d3a58e4c672c38076a455149bd0126636034f50ccd12b09d1e03b0b6c6c7600005cc4318c2b844c469572ec780ce131070780001722c44ecad9d062c4e800d68578af00059c0c5b7000, 0x4aa2204ccbb9e2738e70001723a5310b6076bad9636ea86a92b0b60a96b66c12a1a435b95fd8468368537ac1a7b73019651736cedc232dd7212c490854dc13d7e31bc0791caf13c146d6591386048798bd0f6748e99c7356, 0x10adcafebb61283e98c1672b6cb907af44308d0f0a77524d1893ded254c68bbe410921345c3476ff94ef4a70534eb5c780873e8f1a033a1a4078e74282829261244e15c2244447599c8080f000675672d0d6e1b2356d4450, 0x60e294b40fd75e291d88d91ab6a21125515626640d1123c078000b98ac9250e41e8a42ac57089a0933944bb10002e5d80e94c42d81daeb658dbaa1aa4ac2d82a5ad9b04a8690d6e57f611a0da14deb069e83265bae425892, 0x76bad9636ea86a92b0b60a96b66c12a1a435b95fd84683672d0a6f5834f41901ebf64601aa6e5f807d91b292bc4449e1e2098ccc50a8b63828dac8266a4df1d5b0222c824f7eba047958692316aee285eb0a12c24c12b44, 0x1736855fac1bf64601a86c4dcbf00fb236524449e1e2098ccc50a8b146d672d0266a4df1d5eba0be08f2b0df1a4d5dc50bd61425849825688c1c529681faebdf80a4282f2592c1e29230adc42958c354000b97603a5310b6, 0x5820c81d8d565bae4258856e57f5db0941f4c60b3b2e41ebd10c2343c29dd490e568d6e093ac6bda4a98d177c82124268b868edfd99e536229c14d352360eb5c7b9f3a1958cca3c674699aa8d29328710f44e8ae3086a800, 0x708cb75c84b1242153704f5f8c6f01e472bc4f051b59644e18121e62f43d9d338e6ad7fc4ba093de841c1e4306ee9c1d3a5633961c03b522a6f404998d80d3d4333449695a30cbb4be9604496da3310c58a1e0002e6d0abf, 0x1d29885b2eb658dba9bd436c0a9290d4bac2b056cd825435b95fd84682d2c0f59a56087aab81e0002e474a6216c0ed75b2c6dd50d525616c152d6cd82543486b72bfb08d06d0ac16969be9ed37b980c9585d91ab945cdb3b, 0x5617646ae51736cedc232dd7212c490854dc13d7e31bc0791dac93c146c89c30243cc5e87b3a474ce39ab5ff12e7bd08383c868c41bba7074e958ce58700ed48aa2937a024cc6c069ea199a24b4ac2765d8f02da25c0003b, 0x7004571f99869ecd12b0f01d85b6360f00003d8cf0f6001ad31f19e001ad31e8f6000400cf0d50002e47481ed36d981da6216cbad9636ea6b60a9b5625f358d50d21adcafec2341b42e1ee1ae4ab0b05a5dc94df52ee6032, 0x65a0ec74a6216cbad9636eb054d40f69b6cd4dab12f9ac6a8690d6e57f611a0da1b929bd60d4b064ca4af31827828dacdfd222090f304f5f989328e52632e91d338e6ad7fd049ef420e131e1c637a3541bba58e43d9abbb5, 0x4eea48390786c459cadb2e0921345c3476fef11a32184689c12329a75ae3c0439f3268f198340674cacd83362f0349b888978663d24c7d89c4c44cc851120005cc438502b844941a011d5112029ac224000b910a24825eb9, 0xca0dc19834e1b012426b7f650a687e8086a6360000b910a24825eb965a0ed758e94c42d99636ea6b60a9b52158207b4db66ac4be6b1aa1adcafec234169625ecd59c5b7686e4a6fa97730190f04dc83efebb66762507d177, 0x68cbd10c234bd29c14d0df12ceb5c7b9f6808f0e7050001ad02804bd722ef5bb3522ed0c9432e6d8ed86c3624207a32830874b864e31145f6d5da9a9ac50dfc4b3850a00035a05009645f5cb436d8ed9976b766a4a05db5f, 0x11214194b186b37f4888243cc13d7e624ca39498cba474ce39ab5ff420e131e1c637a8c46a83774a3d9abbb54538fc4e8095101400008512412f5cb2db422d93720fbfaed99d8941f45dc283622cecb82484d170d1dbfb32, 0xadcafec2341b43ae42585070613053a992f4cb991339c06dc888a184684a907a4a4d29dd494e50a00005c892096cb41daeb1d29885b32c6dd4d6c1536a42b040f69b6cd5897cd635435b95fd84682d2c4bd9ab929bea5dcc, 0x64628dac8266a4a2d8e6ba047959be3ab604459049ef6ae3485ea31714c284b09304ad11838a52d03f5d78a476234c6cc22b502ac4ca559034448f0500002e41d8e94c42d975b2c6dd60a9a81ed36d9a9b5625f358d50d21, 0xa5cb0d345585c825c002c157d5a2d829c54b660448001723a40f69b6cc0ed310b65d6cb1b7032b054d69b521ac552d60af9ac6a86b72bf4df726c23416976844bd9a0a17edcd91806a9b97e01f6525789e1113c4131998a1, 0xb64b0d65ad5ab1752f20e05b2b9aa48500000c81daeb1d29885b32c6dc07b4db660a0b66a5dcf6c0ab69e56312ea82b42c1a5cb2d61de4ab0b980f0000763a5310b65d6cb1b701ed36d98282d9a96d829e2adb980cab7089, 0xb2f5c15889d000b65765ce14e000d8d330a6e0a9e2a105eb65765ce13a002b0d485b353db02a105e25c001e303c0ed6bd30d36d99b75bc5b373976050a96140002d703d4c34db66afa0c81deab55aa72b1d68584b36de53c, 0x5dd77c191b112e3c15509da6adb84e800ac6ab592053b783c00001e0640ecf185036225c4e8d8ac629d56b240a76f028000a66d9d56e75ac6e81828d80006c44b89d6c0a8156d8014f4d4c455f880ba6f35d9abaa957029e, 0x12e0002801e0640ecd889713a3c08a2ce6dc62029dca6c0ab5502beabf602b6c4053d57428000a6b609509140006c56c8a7bfd736a5ace6c0ab69e2c36fd562f22e613a0000f03b0a0bbaef89d5beb66e70500000ec0f050, 0xa475a9b02a16496f16736ea7e1400003b45ab6453dfe59c25f33b6660a6b15266f55e45d6bd33b00a806c51e250af2970970014aaa1b9c5455f2c4abc2500029869b22e0001da2d14eb644bd4b6c0ab69756354063ac02c1, 0xd35a70cf2e6bccbbeecaee54b660e7202562b82ce21e000e894e568b00aed01000d3d5b0e7000d278169faadd5557ccf000afb4c34db6714f6f167097005a6b4be982620004be9512e00349e9412e0000f03b45a1404bea8, 0x782803b45ad8299d3a5d29295c399adb61acd2be4be97c00050adcba41da2d6c0d2d70399bb75b573abd74297c00562648e1d5b84eb40e652c000b31639682e7bb6928005d145a4c5eadfe12f4fc01601d2ed834c54f, 0xd5148db02aa6496f1c6a1e0000781da2d0644c50f2d914f522a5b6755a275b0565a5caf0988000760c91681e2621410f2cea6b609b0324a674e9552e9adc9292c25fb38b8168262adf6c1585e6baeb190f00059ad76d3262, 0x5741400003b45a0c80f050ccfa4f5436660a4b4d62a436229c8be6fd0eb5d57e896b9601832bca55a2c0f0000a00781da2d0644c56bb6ea616f2e609d5b229d0f54b6c022556d2e0a00001da2d43cb656fdce43c0001da2d, 0x1120005cad7a7eab6b05615457299338c4dc13d7e39b230164f13295e44472d04c66628591b5904cd48da9a3517ae811e5638ec088b1a702686a4d09d0015a691535a78b65ae05054560044800bfc966e82ecd51aae91d35, 0xa7eb6556d5322e0029ad435b3742a62ec55b52c8b80063a0781da2da442248bacea6b50d6caadba152d7608900148aff53d5b2ab6d534d22e0000f569a44c741da2d5ae225675fea7eb6556aa2ac153d4fd9a13b6016d597, 0x172ca4af24827871d0f6b9096c61acdfd3cc824fc9ef8d871c005fb06a7890f0003c4bf0f1000278920af31a65a4630b31c4127e4f7c6c38e0005ca6e26b7ed9d8fa4eea014904b65c8611a221a004c40011759cdbaff53d, 0x5d0ab6c0561a5496161ad06fd796d6a5f1120015f2c7b8897c002a05456712c0000768b40f31d22eb5c44832bfc00a9fdca5b2afa91d53adaab6b029fb264c4e380026271c9880017271dc184c2f4e4d7932232d80ce3800, 0x63213c121c635c69dd23a6bfeeb90d4982f40005cb830985e9c9af264465b0184c000ae6cfda1570988001c7cd271c00667cd071c002d9ba152d76117000c740f03b45a0c8449175aeaf0e3acea6b4f16cb5cba1530282df, 0xb79486b7abe5b56b534a990009a5375fd76d7ec4a06910a59ca54834d20005cb290985e825ebc7263e6fd91806a879998a1646bf145b5235009981116cac08d11a1a35d261348007303e47c80017213194dfc6b2c6088dfd, 0x7463c1d00f00000c81da2d112d818e85303c45ec11314c5681c156253e13ab4d616483c0cfe75ced70f3bb3dcf0b06d6d21adeb68780000640ed168896c0c742981e22f60898a62b4158ab1d22228aa82759fadce6566dcc, 0xb540beb10024c4b3ad0032754e66e62beb70b31348320000ed16b1d0040c8e3e6b746e816701e112d808b8f0b540beb104eac2c92f5e7533f6e33c0320019db3b99f0000ed1681e63a225b011706414ec113138f9ad4c802, 0x2317f18d0235e58587cb33142a2da91a360445b2b22342a6ba48832000b315c2694d20001da2d112d818e81e22e0bc193871e16aad35b857d732e2ad7648b1d9e9145555b9635dbbaeb40cf80003c0ed16b1d112d808b8f0, 0x3c4099cd918bf8c6811af2c2c3e5998a1516d48d1b0222d95911a1535d2440f0001720ed168896c0c740f11705e0c9c38f0b555895e2ccb996f2e1abe18ecf6b6aee5aa9a6ce114ac358d9e26e09ebf1a53290987881339b, 0xbc181eef2d2a44b401d889000b6d6edba0760016a2aaa654e5738320000ed16b1d112d800f2ce6dd4fc0f0001720781da2d63a225b01171e16aab119f578b30195ccb7948463aee5b56608a561ac6cf13704f5f8d299484c, 0xbf62503487d10a59caf94a7f23c0002ed5980d5dbb18bfa0d4000b9098c6994aed5997edcd91806b7f10f2fc5e58587c826666285458236a470581116cac88d1a9ae9420d400563c0eb52990c71e000173ae3b8431c0001e, 0x96a788002ecafea854f571af16196caaa560ad2f05d7b84b40cf8005daae1875861082100053f59d4ce9d032bc177968562c0f58c448531e045ebc0f0000a86cfd841c845c0001e578b32be8f054f782ef2ed06a9bafebb6, 0x33e0011325a50b3a12d00063083da3b7f4e09192f29a4e742d4c8001729b827afc196ca4261e204ce6c8c5fc146c6b2d0235e44470b0f96aeccc50b91516c7025352756df0ff65617ae29850962f2095c08a53d8ebd2325e, 0xc0f77844ad2ac6b417683ba983c0421e206ab31375fd76d7ec4a0690fa214af94a2cefe478000a754cccfd9309d699508e4b2431cf10001734ea9999f3c57f6fdb3b1f5ae425b1841ecb942a8e45e785a32992ee4a931a5a, 0x14eb101ea674ea9face1e148dae2e15d8a6553b1dbc0b487800003ca9ef0607bbc226afad0076b2977d6f5f6adac929e5735e98e800a5cad17d800bcd57d63ab400158e996075a8a640053f59d4ea99853ac4078195e0, 0x9f48f19d2551348486e4531340005cdfdbf6c635cb3b0963e9971e168c8bd07a8e4c69692d000ac407a91b22bc181eef0895a558d60d21adebb2bfa9e5735e98ed5716f57d7d94263a00291aec5d4c758e80054eb7e99322, 0x46ac2a1a0962f273cfb825702f845297d024ebe220a42960005cdfd76d7ed9d8941f41f596eb90962158c20f2becb83596750aa39179e144cbd1fcb4623c7dca5b274b44a8bb84909a2e1a3b7f4e09194d27375ae3dcfd09, 0x48798e31c0c7ee91d338ebfe8146aa3506ee95dab8022a891a7ca14c83b4c316d8c4268000b94dcca45184c7c8bf027b725e4462fe21e04cccc50b23d7596811b523826bd45b1c0eed5f2b3ab604459be2050943705e8ca, 0x62b5eb101e54f78303dde112b481dac1a9949a90d6f1340bc8ba62742ae0a5bac72b6984d0004dcd901adb82960005cd2154ebb1d0d7fb76a7abd09a4dc13d7e3297c81305194bca3949cdebc7098f196eb910ad658c8f6, 0x1340005ca6e65228c26262278bf027b725e4462fe21e04cccc50b23d7596811b5235e68d45b1c0bed5f2b3ab604459be1ef0943005e8ca42ac2a488962f273cfb825702f745297d024ebe1c0a4424000298f06dcb596c31d, 0xc0eb716fdd1b500bd7cdaa582afa93521adf5f95ca6253f611caa6e09ebf19493c09828d09651ca4e6f5e384c78cb75c8856b2c647b0243cc718d163f748e99c75ff3de3550a83774aed5c0115448d3e48a4b1da618b6c5e, 0x66a002d158fad966074b2853cab6b232c001a4ea0522578ca0002a0b316715c31d0000084be96d2fa634d53dd36968002ce574cc6d62eebc177976a12001586b1aad1e00005c81eac414c782d76dcb596c031135586b1d32, 0xb1ece40001eb94b4b55aa5ac34f6a78e95b554ec02586580012d01eb94b487831d6596018e800bc00084be96d2fa634d6ab658ce6b85935783a74f54fd38cb0003d5bfc0084be96c02276a9d5f66aac59c800bcd762202d9, 0xbfc25c01031d2d8052d09d54f592aed5133cab57355313a0012d00212fa5b4be98d3407ae52d2d5748c785e0262c7596339adeb36d956e578d0c74d53b26ab44ed60b44a784e800a9f5974e69e6860012c2a0aa767074ab8, 0xc7ee91d338e6ad7fd080d54500ddd2bb547402543296a0ece4001002244480027c4fa9b82784b636dc826359632090e31b4386e91d35ff4728a252a7d0014baafacc58f6e196000a655fd5031d000268786ab03d48d093d5, 0xa6347d68abea8cd4c0066fce0d38005b50142482a93755b596d2aec45cd2d4e58069a000050bb124b0ae186f5ae549f534b0000285d8925981a1f33430002e53704c652bf328e52737af1c263c65a24889359c483d8121e6, 0x176248aeaeb0eefb1ae800b6a0284905526eab57622e697601b3d77540d4eb1a2e001a4f3f667d29a5f4c6999d39b73752955ba6e96e9cd3c73b50565ceaa9751379d46d3aefb9ebc0b71a9ea45a3a96a32beaeda9da9800, 0xd07a0884800b536c970086001ad0050920aa4dd568bbc92c135be1662e535a1db569a8ba9056755ca81aed80584d2ea3ac3596b056b8d27ab792f1d227cd7315923137a19cdad9079c36573435ab0424ea8867b419c0000a, 0x1257ec1180a55ca82bbd3cabfaa54a9f9290aea60d2f063500152512b28ba620183ab3d8ea8003f2815f0a2e001482b3aa029a00156d6fad0b8552aecbb1482b38b75d4aa5eade4bc7748432b2d0d682bce8558f5633f67f, 0xd56ab951b53a5b5c4d7223558b7d525debc08d4e04a13aa0035a2ad04a24b24dfb06ec0c520bb61a0e5a216860837d9297b60e3f75be160ce4254e14d40e99d19de63ab58e96ea96a770e9e2bc546bf6d1067001ad0a6aec, 0x69600333e93d28abf4bd78d31a7b4c844d38a54006ab55d48296b53598944002adbcc801966ab55d48296b53598800005e655a24afd83921253503aec4ce7569753cabeb1edc5a75cab9a9a2bcb84b612f2009888000014d, 0xaa5a06fb2526eab528d2e598332dc1af697694a6b5db00b069dd3458e6f6f14425c4366e7b4b000ab528d2e5996d4050920aa4dd762e8bc6a56b1b4b582d36a3dc25b0d2c0000a1762496086f2a4fa9a6800b00d9d50577, 0x5c568ee7ba86c8a81b6563b7399f4a4e9d2f9b74c66ed32de42238669caf1c6d340ce001c6add5b9781c6800bad77d52b8d000b96ad55ed36b995e53470c001502b9a72b62a3d85578db00056eb3eb7d57d716c800005092, 0x66628591eba72396811b52516c71abe56756c088b37c0942f5850962f2095b8b8114a19dd79d5001ad156825125926fd837606290bdb071fa2ed8230d072d12fe19cd6f85b5e8230ce801a5909538534eae755d8ba2975e3, 0x140001402214a7399a5800bfb7ed8c6b967612c7d32e3c2d184a0852cebd107b2d76c124268b868edfd3829a75ae3dcfa00478ce8500d07ae280002ee4d4a528e2000002e53704f5f8ca4260a3672dc979111230878135fc, 0x5179598111634e8a10d49a1400005cdfe5b207ae52d2bc0b7d8e98e59aab5eaae233d5fe91328595a7ad12b24fa756febb6bf6cec4a0fa0e0cb75c84b10ac610795365c208b3a8e45e785fe3462ca399938a02ee4a931b4b, 0x2ca0005c89d1343c35581e7ab7f84b802062969712d9d2da5ee56985a5a6af02d454eb7eb255d63a67956e9c31ccb166b0b1403a5735a55995c159d8d64ce313704f5f8e6c8c21e65213179026bf8ccc50b23d7408da91b5, 0x31ca814e5846d8000786ab03cb5ceaaa7ac94b156d2e578af99453858ed900055fab04405bd786ceca0005e0bbcb40ea8001408496709d135aac0f564a58ab6972bea714c563d5fab0b885bd4c5bb7816a2df63a63ac02c1, 0xbc17784489da54b301a89a000078502ce1343c0b2aa7bc0b4844e07bbc27509364d56db1d1835b70ca03e89d000b1d2fdc15de1f4002ed06a9bafebb6bf62503487d10a57ca53f92ce0d4002ccb70ca12faca7460016c2c1, 0x6e4d658ce52048798e316535d8f1d23a671d7fdd71ef1ec3541bba5c7eed5c011546cd3e50a4b1ea5d0c94616c8000801652ca003595f62ca00291d2a58b57eac110140001682bcb5e2740001e135aac780a059c848b2aa7, 0x5f852d9493c09977ad78a3634d91cd91843c1ec135fc5e585b2d0231f2ccc50a8b0bed5da93ab6f99586f8bd714c284b09304ad11838a52d03f5d7bf51485699294b0002e537329146132b7a62278bf027b2dd7212c42b18, 0x56f771d38006d807ab0d6054e26ab8aa1b39aae9bd3022ecf55c2b15835beb45dc5b4e1ed7da04d2e540009aae207ab0d6054eaa04ed3da6f4c0506ab22ecf56c2d574252d60b6c0002e6b8d215d75bd76262570e553704f, 0x5d75bee8a625d8391d0b6c00026ab881eac358153b6c72b48e952cc5794dc502c5bb976d1b91056abc2ce55753e962bc8a0000db04d57103d586b02a7d56a86b759c72ab5d5e533a756be8f2da74f5bd652c8bb6e54002b6, 0x703348fd03e820ce8000b95b17f5db5fb6762507d39465bae42588563083d971776c459d42a7744c8602484d170d1dbfb465e8cfef4a70534ecdc780873e9551e340674cd86922289d3c44c8990016f6dd2eb72a00290ae0, 0x5badb16957e54ea86b75d1b503a56daeba7a45dcadaf682b60270994dc13d7e37a65213328e52737af051b84c78cb75c892630449acb191ec1a8121e638d8fdd23a671cd5aff9fe3de8406a83774ad5ddab1e33012544334, 0x6635d19d000ac15844d01eae2282d9aa85a54ba912a15bb5f99d59f09ce66982eb6822800033a14007ab009ab66aa2976abae3584723ac742ce8006ab5d952e999445af7c1d6000173586b009aae2282d981e5514ba916ab, 0xb949f1d826e09e12d8db72098d658c82438c6d0e1ba474d7fd1ca2894aec4000b95ae9f13704c634ca57e04f5dee6c8c21e04d7f1796160463e5998a1516d48dab0222d95914239387295d8000bb957d543ac000009312ba, 0x487987dba671d7fcff1ef06ee963838022a241a7b2514ced0000b9bfb7ed9db94d7212d8c20f2eed893bb476fed193825749aa69415107640005c8aabfb7ed9d8fa096c6107b2e50aa393ba2f44c862808aa000bbc18a5a, 0x39156e98584b06ec93704f6521318d3b47364602ca1e5e585b2d333142a2c3bb5236a68dd5b7ccac340601c37710e86b3b2000e61e7bb80002e537329146de02613c5f813d605845756d996eb909624842b720ead658c94c, 0xac02680f568760bad62d53bb8aa1d80001722815d0030a7aad9d1c8ab7582b089a03d49edbaa8bb95c177ab153eec96bd864f89b827b29098ec025b726b2c64121c636870dd23a6bfe8e5144a57600005cac0ad0ae92c8aa, 0x552b6aebbb0000b1693aa8b3aa7d58da267400050053d575804d01e674722adbac762ae93b3314ec0000f09aac028029eab674721d655b574966920aaa9eec162ae4a4e9d95427600028029eab674ae92c8aaa9f490e455b, 0x463e5998a1516d48d7b0222d959d822372400175a3137b27dd800014014f5592c7ab7f84b802763a5b00d5b2580013b0a00a7aac0f561ac0a9c4d2ba4b200d98d2467556e9bae2258af2a7ac9a4eec154258258002b7d68, 0x90652a925abd17a1b44e877680005cdb64dc13d7e3290985e825ebc7263e48c05943c099998a164796811b5235e68d45e567fcc088b1a702286a4c3b20002e6db527aa6e253704f5f8e499484c7364610f026bf8c6979616, 0x55b58f55d23a6a0095d574538a82cf92c0002680f561ac0a9c50053d569d8963ac31096597b31a492f001ae2a9ee4954258b3b76eb7d6853eb256d5a2b6eecafebb6bf6250348852ceed050000ae99fb40681d05a1342d99, 0x568af963e8258b4e34233e54fa15d93b425800197cbc006964502e2a4614d988f055b6d896527aa6723412bed09a153b3b2b58ed154a7600007af05de3aa0edda000d0fa25d9000a4f48d98b3ed18e495e68eb1e9d8006a8, 0x77f5c531574582e8c960000a6cc6ba2a053967ddf800abf49d97cbc006967410aad095c742b317656d99f2b458aee40032f978966b58aaae214d98dac552a96ef3b40009daafd27ac6cbe5e00314007a91d530a6cc6db12c, 0xac4cbe5e0034b22800f2a8b66b056653ab5f6e1652c8bb976d7138756ea9ed31c74ed5aeb95a0a739ac0e8be03a002cfda153a9d8000a01340793b12c55b58829d26758aa2d9ac15954e8960004ec2804d563a4e4b1da3b9, 0xac607ab1533a74a9d6512c5435b9645db13a45c1d884a9878896000a4757d7512c0002680f25965f2f0966abac414e935713ea076b1d2754eb056653ab5f6e1652c857d76c4e917076210f101d0004b355d263ea26829d71, 0x63028c890f60d4d658ce3f048798e33a474ce39ab5ff3fc7bd080d506ee95abbb563c66024a88668e06691fa07d0401d80003cb7569533a74e5574e025a16bce3800140b04966aba46e8c96000582b32dc2beb9426ad7d71, 0x2960016eb6c258002b8d63b674ba916ab5bb589b60990002e44d571ac6078965b3a5d489696ab542b76b157e54f5b8e3ad75b00c48b83bb756bd75d4b682138555a8132de93704f5f99472939b652131c263c65bae425892, 0x75e291929633ea35c64c528a88ac648008530a86310e8a87d4006b421c438005714c413ad02691096bc42000ae22748b81e5a4a9e90d7eb7452e9d1c71c813934884b5e788003a118e71c0001e5a4276e45715b0b55d094b, 0x1aa0df1fbb563c12549b8141a35e561b72e92ae6ea8c1920005ca7b4fd3706b8001729b82631a65228d7e04f6d2e6c8c21e04d7f179111c2c08c7cb33142a2dabb52756c088b37ccac37c6e0bd446e298509604ad1052968, 0x71e021cf9934ca8f1981c266c718bc2386e235e4bcef9da3852910b8ee210000852ce034813e51ae0008000d01a0005cb694dc13d7e329098de064b2dd7212c493186e4449acb19ca4090f316535d8f1d238e6ac7f9080f6, 0x5c0b8006b42ac324000b9ae24b08bdc854f4869d084154391d09c75cf69ae103558b77864dfd76d7ed9d8941f4e505d86965bae42588563083ca532e2eed88b3a854ee8990c04909a2e1a3b7f68cbd19fde94e09194d3b3, 0xbf6cec4a0fa7282ec34b2dd7212c42b1841e529971770fed88b3a854ee8990c04909a2e1a3b7f7f2d197a33f4e09194d2732a0325d9b8f010e7cc9a3c660cacdfb3638c698cc8d7919275aacdf2e07580b82e7c605c00100, 0xbf81ec51b1a5e44470b65a0463e5998a1722a2d8e05f6aed48e0bab604459be1fe3de12b2b0bd446f79dd1ae615284218961268ad1282560e2947ebaf7ea994791239213a0c68170002e56ad6f5709896c3a1a4207afebb6, 0xb70dad6d2be5d867ee7043000a840f2a7b38ae1d3917a74b5c1700017207ab1d6254e0ee9089a1335c40e8a013ab4ae4117259530f10845b0b54a5ba1adebb1312b8b4c0d6ef0174dc13d7e3646524f0263787364610f026, 0xae2a840bd9c05d5bc21917108b61d0aec1936bed32da02e002b8a69af36815f387bb8e2162dc1192002b78844d35e6c32be108002b8dafb70b695f07db4d7711b8840000ec4d563ae35880b82eadf4840f0995aeaf29fdaf, 0x56897d778430000784d03b13358c50562a4205e91aec8420b96babca74ca1ae5b85debec0b800a460795389aae2968550044c4139d55a0220a7934bacadd5fedc2bd5b01f417000cce0100200003d58eb12a70774844d099, 0x1c20015f2370fb57c6b800d5748c4d571140b604256fad0b55765bb5d61401752c57c8ddc453805c0005009aae20781d89902faac21d23ac76bedc2a557c8deb7d5f1081f56c0c9000a814e58410800291ad7578ca2dc237, 0xd562695e2beacb5d874ab3aa7675ad82e00158c5009a03d5c41d89902faae918434b4324170d7a58a9c70817000384880046fd560555e4a98b9ae6da75d6384006abac757d62de6bb00d552d6f54098ace0aa567532b32e6, 0x19235cd3a284352680b8001724586b800172c0864800172d484c800172ca421800172bc81d80003a05cc42ba140968cf3b1bcc07818dca5a40ba915701d2b9959d8d05c0000e817310ae85025a33cec6f301e06372969053, 0xbfaed84a1180e0158429382ce54df481d0000745009a03c05c29aba31025c010314b467ae5697762b4b4c5d8d34a974e02e539a7ab7accae0e319339b2308793704f5f80ec88843098ccc50b236b20984c9b55163e411e56, 0x9220b80053aa6607ab12a8b675c6d7db857c1f6ee35c70eade91da6b4071d4f8480900005001755b4ea99d6203a9684d05303caa2d9d71bfaed84a11810a59d885b857c1f6ee35c70edfa91da64ec71c5f02e000ab56b94e, 0xbb8e21105c15de70e4b0be0016e290b8746e98ad356f5b41f40022335d2442400014005d56d6203a2682981e5516cc1726e09ebf02184c6341216634a7364610f026bf807f0b0231f2ccc50a8b13268c648d7cac88d0a9ae, 0x17c12da53726b36bedc3190481f55f1c6344e91d35ffbb8e210adc15de8e4e1c9617c0013704c63410d7e04f55b5880e81e5516ceb8b9b230878135fc03f858118f9666285458993463246be5642a122d7db857c6be4887d, 0x5af7f5db0942301c02b0852a64e0b3be905c0000f09a14005d56d620a6aa2b8db303a0b9608bebfaed84a1180accb4429382cec42d7db80faaf835ddc710bfee09475de205f6817000ab6b101d03caa2d9d714dc13c2184c, 0x134002e85ce1d21f40069b5ae076a202e4dc13d7e043098c683eb9b230878135fc03f858118f96662854589936a3246be56450854d149205c0001726e09810c27ad7096dc9acb19048718d11b4748e9affa154512483e800, 0xd260781709aa6f4c19ead8a84281542a7c0eb3b37d71b66441d929b75877d6282e00026a9bd3067ab62a1017d53a4c0f564a824ad6957159caaaf00a000005f54ea8d2799c0f2d7a674e97607d1555c5671d55a80c991564, 0x64c8a975441400b8002bc57d6e05000002faa5b369303c26850537a61a759ead8a84a9c5f57159d78044dde5820d6bc69e1340004d537a60cf417017d53aa349e675362aa972c1a42bb175dd017c0000bea925ac15b36a8, 0xcce07b4daadd380c94d8aaa5c1f55e2ec39da7ae7ad0ceab72f03a00640000bb66d37a70172add53aa349d7159c7556a2dfa64aba972bcaf1a781900002faa5b36a8d2799c0f02e135a6d6bd33a74bb03e8aaae2b38eaad4, 0xb66b3af02d46442680003202faa54dd2aac9a4f33ea8154c140f2bca6eb144d03554f5096a2d15b0eb157b7ebcb756ea2e817d7404d0005bab82de8be000b32f05de06a0d4002cecdeeb08809a0000b80bea960ad9b54693, 0x2fa4f5489aae2b381936603c7541ae9daf1a781900002fa4f5489aae2b3b5401e112b519108900005f49ea91355c56703205daa00f56455c2f8eade0a82b48170005beb52990be0000c80bea9d51a4c0f29bac826a972a8, 0x66668e451b91e2409fe05c0ecf9c85bf10b80035a130216000708e6916408006b421e398000b91cc384000b951c268000b94e22240002ebab7517783200178af1ac605c0000f017d51aa44d57105c0c96a32202e00017089, 0xfab5efebb66762507d1180e0cb42589210ac610785832ccb8b3953112269099e145ebd1a305cc50d7c608966a212426b47bd02f53838f73eeb51e32b8926646b355894f400d81b000bd02599665b99d98370c3637c4cb32, 0x9b82631a08628d7e04f53f5f1cd91843c09afe06c0c607f0b65a0463e5998a1516c71ab899346eadbe04acac3005e8cc714c28810961265e4618c2688c1dc09682fb0621e8f7186001cc3d12040035a1360b800074d52, 0x13c42c0055253f64b33d204dc13d7e04309817051b1a186cb425892630dc8896b60c2d6728e52632090f33841ee719d23a671cd5aff9ea40a8407b0d506ee95abe3f76ac78cc0494e4cd1c0cc93e0116090c30002e71e0f7, 0x65c59ca988913484cf0a2f5e842d98370c3637c4cb3266668e451b91e2fe83b3fc1c239a458c30004618c34610a59d7a04b65c24996d92aa58a1af8df182259a03510921345c34717b7a53838f73eeb51e44b4991250ccf3]
private def c_0_4 : List Nat := [0xc7eed47091542c8918f198684d3d392816689912b4c99bc3991eccb97e7b873000172a3073000172e007080002f732c3d4e1d35494fd7c5781f5715c506956abc52a5af6f6c00c3bfaed99d8941f44603804b10ac6107996, 0x714c284b17904ad11c08a52d05f5d78a482e35858c3d9506e81e8001722c4588004dc1318d043146bf027d5253f99e9032d09624842b72225ad9ace51ca4c64121e67083dce33a474ce39ab5ff3d4815080f61aa0ddd2b57, 0xed0483b0002002004000002f732c3d4e1d35494fd7c5794a83eae2b8a0d2ad01b4dc1318d043146f902e2fc09f6e0618e67364610f026bf807f0b65a0463e5998a1516c703bb5713268dd5b7c3d4815ed84acac3045e83d, 0x98c68218a37c81717e04f5bf5494fd92a9d9fa902ee65a12c49318100dc8896b60c21a9ace51ca4c64948243cce107b9c6748e99c7356bfe7a902a101ec3541bba56af1ab1fbb51c25818f1987f212539334793331fe9f0, 0x146c681e8767364610f026bf807c88e16cb408c7cb33142e4545b1c6ae264d1bab6f812b2b0c117ae29850962f2095a2371702294b417d416ebd350a44ab30e0b9f61ac30e1e994036000495fb0729a905cc6186000c726e, 0x695680d80002e079912d1b9961d6faa7a9c3a6a929faf8af2bc07d5aeb8ae2834ab406d71ab0b0006c0001e54e05d912d1b9961d6fd4e1d35494fd7c5781f5715c506956abc52ab719fa902ee0369b827afc0861302e3e4, 0x5af61f522a7ccf9f9b301b03ba735183db8b71300b7e036002a90e9a400f6af2b3af8af163db807a001632b2b7163b4fea107a0016f81703cc8968dcc0fab656bd8754f4817754e1d35495429faf8af2dc0325c406ee2b3d, 0xbfe8147b0d54500ddd2e3f76a3848aa1b69f2693216b1d060e3007600005ee601d6ccb5ea2587a634e29069c55a0f6a96a35cda9aaf6a758c0f40001703ca9d912d1b9806c0e81b000c907801d000b7c0b81e644b46e607d, 0xbf81b051b1a03f85b2d0231f2ccc50a8b0eed5c4cbab6f99586f8bd714c284b09304ad11838a52d03f5d7bf8148525928760009b82631a08628df22fc09eb5d9684b10adcb5b359ca39498c8243cce107b9b438ce91d338e, 0x22c0007d5fd230c619384b32cced971e168c250429674e0d3c521995f443c005fd230c60259966763e9971e168c8bd0789a4c639873000172398730004849c509ce01cc001ce2bc1d29b827afc0ec10c263e47364610f026, 0xaf0af08b0001d399d6babcaf8a88c739c0ed7f5db33b1283e88c07065a12c42b1841e188cb32e2ce54cf0a2f7e4d189f8e6bda4a98d177c822e1a3b7f66794d88a7021ea684c9b06e0e3ce861c3798748b076000b31114a0, 0x10ac6107e426345ddb132e2ce54f2084909a2e1a3b7f68c84d17af4666c46f4a704d4a694a099766e3c0439f3a195b0e24c478d019961da283048e4497e4278074f32460005c91c2380035a11c2380016bae3b00a895857c, 0x142c8c118f9132a2dabe56756df1c50c117ac284b09304ad11838a52d03f5d78a449905c6b09e831218960c1001ad09d92c000b7c0b81ea64b46e6399b255480ee670fab5d775fd76ccec4a0fa1cc46038658bda4a99684b, 0x63430728e52737af18cb841eecb44908510044b5b3591ec184121e6c7ee91d338e6ad7fcf52054203541bba58d4ed58f0e122a58140b4f7ec9593211c8bb4491e8d60009b8218a3098bf027d92aa4dc81d91843c09afe333, 0xbfe7a902a101aa0ddd2b5776ac78cc0494e8cd1c0cc93e0116090c1000bb80b81e5bf4c968dcc03a06ea2aa45af5101ed4e1d354a9c520b0e1f43b034ab445aea57873364abe5b8ccf4c4c75802469b97e043098171f20a3, 0xbfaed99d8941f43988c658254cb425b1841f908bbb2e6c412426b7f4268bd4d10b010cc01a000b2554b33a6e09ebf02184c0b8f9051b1a1839472939bd78c65c20f765a2498c112d6cd64e30f60c2090f363f748e99c7356, 0x68aaab253ca8b4b15f57ca5ca76c283d03600156e75ac599f3f693cd19ab36e6e6f2d3b388b7586e8abc03d00006d772df02e07a905325a3732a2d38a6361d6b87d03aa92a203da9c3a6a9076af00d1ccd5a22d7506b0c1, 0x86e6f5e6b66b2798fc9ea40b19860800cfd7f59d8fa23012d8c20f65c1d84489a42688517cf81120005ca800ec0000daee5be05c0f2a75555929e545336b4556b1d31ccc565ac3bc97516c9b1a99526ac2e60680000b81b, 0x5b399d4dd3c55f751bf034000bb96f81703c06c1a5325a37303e81d5b399f3f089a7830700dd46d206c002e859348060800cfc2253704c0b8921f20c16e40ec8c21e646c70fc9ea40b198448001129b82631a7c99f92405c, 0xac2c6b00003cb480bd7f7434f0882b57aa01002de3bcad3185d2cb66af86b00002f732a2ad755d5101a00002e0796faee0360d153aaaa79514882d16fd5feea2b55b378ef2b4c0360000daee5be05c0f5325a37303e81d, 0x3f28b8250bd082c284b17904b361b88a50ceebc91800a93531731160000781a2d2b3b5c40baaeac466db3089bb83982258556242c002d70fb4cd760e60000795381b02eb49688d65d8b72a85cfa3eab95f53cb66441ea804, 0x1ec090f363f748e99c7356bfe815080d506ee95abbb563c3848a998092d3d9a381486990f5cb824600137043146f9198a48098bf027acd6e40ec8891843c09afe333142c8dc8e5a0463e44ca8b6381ddabe567563246bb7c, 0x68c250429675e883c4932d76cab4bb84909a2e1a3b7f4e09b487a9a52eeb68d3686e0e3c0439f138685af9bc4791664aa142580005c8ef1de00156a6e09ebf02184c146c6891e51ca4e6f5e3197083dd9689210bad9ac9c6, 0x1a6db32ad662b0eac2b14676eef1acb59b726d4ac1598d9c91dfd76ccec4a0fa2301819684b10ac610787232ccb8b393e13478517bf268c3bd249542584a8982632580005cb4b2600007d5fd230c619384b32cced971e1, 0x5524589b5a21feb8961a590680016ba9c64ce313704f5f8e6c8c21e0861301d826bf8ccc50b230463e44c9b5517958648d734e8a10d49a26c000cdaad06805f4dd85108d9ab7b31596b0ef25585628cedd916258bada0916, 0x27e3053ede518200119a68a404fc0001e3beaf2d9d2e5504ec0003402e07a9e5455a34ca9cae826c0029b089ae24580003402e0786b07da657316890b000bb16e5cf1ac0000d81703ca9c1a2d25a235ab8d9d2174f2b219b, 0x2163048b136ac358c0ed6255173168d325d94ce90ac1b675c198a9f53b67ac2b0b0360014d889ae24d8000c121605e9e35c5c4b5dbf557482d988b0002160d00d8171e0d998292d22d4f1209365c4b5dbf66fd117934513b, 0xbbd3704f08613060b9bd78c65ac9c634470c123a474d7fd0aa3992c3040026e09810d7e04f5dedc81d91843c09afe333142c8c118f913268d45e5619235ce1a154732586080002e078eade0b98b481a00002e0780d834, 0x3d732e1d855a5772ceab12760035581b22c07550d6e59b49985a62b43682cfb9922c00355840ac406c0b81eb9970d695dc216a86b759c59aac6933aa616458002efac5586b18c1bfaed84a118102158429672c84e1f690b, 0xb0f7614f2b0adc52d66d6f296000a5aec5bd64ece2e0296002bfd67b24b0170582b3ab84a58005ae05dccab864ce32c3a6e09ebf1cd91843c10c2603b04d7f1998a164608c7c89936aa2f2b0c91ae69d1421a93451c00017, 0xb677715e0a0b717156395400005c0f5cc5a56cd5f14eb70540005c3bb8b14a70005c4e1c0214b001aac2056222c4ec0e94b22c0000dad7a754cd7614bb456654f2d0add63aee59c59ab695b56f2960000b81e28f675692d0, 0x638d5c4cbab6f87e42565617ae29850962f2095c08a540eebd2ba67982558006ab84352d7613600006c1a2d922c4d88b0000360d16c81ed575888b5712965416b81da754cd50954550275682feb5f762cc33722c000a8017, 0x2accb42589210adc83687cd6cd658c8243cc3edd338ebfe7a8fcc6706ee94480e122afdda795c14cc94b18002001f03e0002001b4368004dc1318d043146bf027acd5d8e6c8c21e04d7f01d911c2d968118f9666285c8a8b, 0x2eed1dbfa67534a40b291a000bb294963bfacec7d118096c610799665c785a311a2545dda3b7f4cea69481652c6001382cd4aea0a8a9650002e48d11a0009c509e7e48494c8d11a000b357626e09ebf02184c0b892051b1a, 0x2c6af08d5b2a5ab7551569276001762cd2349b827afc2ac10c2624865a12c42b720da1f051b59c48c64120fb748e99c75ff1aa0ddd2bb51c2455fbb4f2b8299b7b25234001765fd6763e88c04b63083ccb32e3c2d188d12a, 0x6fc06c1a66f60b55ef21565d01f6e85435ccab6ac07d00005e9e37eaaf792f1de55cd53156d435ae9f4ab000220b0eb893b00006c1a11626ca909d9160004592c81b06807982a9bcdf5c56193b5ae3983eaae5d973ec00d8, 0x33e0028fd6653d63ace3992ca0000d834cdec140b916a78dfaab8f0bc807ae6543b76b4956d582ad47eb329e567670b180003cb495f5b257a5580001722d4f00d8344b24edbf66f60b55c3edcfb9a1417593b00005c8b53c, 0x22d4f09dae2cdec15bf5571e17900f1635ae59569545afcaa14f558adc9f53452e13a58c0001722d4f09dae22c606c1a66f60adfaab8f02ca67d5e237acb674a3965000b5c0b916a784ed7137ebc806ed9db24d0b253ede5, 0x5c406c1a66f60a6dcb2b7eaaf562edaad3726eab029f57d598dd000b536cd649ba001676ce2b53720029e37eaae3c2f2545afca7ac92b353f560db80002f4f1bf5571e17900f2d2a8b5f95429eab16495996500006c1a017, 0x97071c000b96b46e8002b3b3b67185a9ea586dc002ec0360d00b916a784ed7166f60adfaab8f0bc858d7596536e6e8e12bea3f5994f2b3b245940001722d4f09dae26fc06c1a66f60b55ccfd22a86ab4e100002e45a9e13b, 0x5cc7b80000a17688c089077cc788001496867540026e098c68218a35f813d56aeb65a12c490856e5ad9ace51ca4c64121e67083dce33a474ce39ab5ff40a8407b0d506ee95abe3f76ac7870915330125a79ba70290d321eb, 0x46276abed8e0307bae6da72b2f6d0cd2e578ad29dae258f788f7000d567a90c80055a7baf32e65cb57aafaae3dc00156ae8bc6abeb8adf3dd4b8d72bc3eb7dea3ace3dc002ef5e054a8d4e04a13ea00156eab55ca92af38d, 0x55a4dc050553aa094cd0bb3dd27d338ea35c61ec731d7cd4ba3c8300cdaacc167ed27a5200697355a634de990cc000750ebb703a80049f30f3d0f70000142482aaadbf608c5d9eea694895e57d02c431f610c001ad2cfaad, 0x2f6c1c7eaad072d109b80a0aa788ead680cc1980029cb3e24afd8396880941b97b60e3f556937014154eae49176c34cd0232181987a1919e8956db5a737d4d29147e579a6db0eabac74b122066000a72cf892bf60e5a20fd, 0x5beb52e75895c4acef30f400024afd8396880941b97b60e3f556937014154eae49176c34332ec1d6a72b7ae154b7605bbd5bc578ee92c6cdf6dabce6ecdb3aab1d58552acece5925c0198002ec6bb6387580004a24afd837, 0x9d39b73737969d9c47a52ea455f0f50c5350432f30b75c573c6c90637ce35e55ce060058f7016001ad005092c92c5c831cc022f6483000566acaaf10c000ab6b1e93cfd99f4a697d31a64222cc35c88d5e546a774d1d81f5, 0x5922def186600024afd8396880941b97b60e3f452649176c34b40df64aab49b80a0aa7541186602c05800016adf5a170aa51e97615a8b7bc60580056aae2b847a0005399d4050920aaab6fdaa057218eb1da2ae399f3f693, 0xd68ab433568538a815ce75ac768b3f693d533a8a4585cdb9b9bcb4ece2b0ef353c5faac90cabcabc4ba912e6b9e4180000a12415556aec2bad76e72050cc41ab7ae154b76033000d68c75502c0ac74f33f1ea29119883000, 0xab9245d825bf60dd86839030814accc14cf5fec72c00614f1eda190300035a568b4773ca4018d52aea978180017994e00a12415556dfb04770e9e2a34336897ec5b7b2af16b9b445060032d2237d28e002310316380c000, 0xcc001342cd0142482aaad5d8d743357facab034f5c3a79a7355e67cfcd840c0000142482adfb072d10128a4c922ec1bb0d2d037d9293755a5ed838fd3aa058fd9064d006075a9cadeb8552dd802c0035a56853895c05092, 0xccf9f9b0d78089a734f06600024afd839688b352b9fb4d0062b429cceb596b6066d574f16031d40e99e60818001ad1529fb59a0284905555b7ec11e7ed27aa675148b874f336b9e4339ba2dbd96f28fc0934e9eb30ef01dd, 0x1ad156db80ccbee9700a124156fd8396884dc128a43395e2b8a9c31c3adb3ac169aafefbd3ba6951ee12c73fc5457420e4db78ae0dbb2c4b88dec64b9e6344e0d988a028005715d8d747a0b75d573aea2d91d600355a9b, 0x722a2d8e357132eac648d76f812b2b0bd614258bc825702dc45280a75e058006b404a24b24dfb06ec0c520bb61a0e5a216860837d9297b60e3f6fe6b7c2daf5569370ce0580c5b80ccbec0502e55eb885bd8b538ae6cf80a, 0x1f44619684b63083ccb32e030268f0a1845ed18a29e4bda4a98d177c822e1bfb33ca6c454d099348e3ce8656c386f30ec95428058000b94ee0600026e09ebf02184c146c68e3b9b230878135fc0764470b65a0463e5998a1, 0x27c59c4d1e145efc9a30ef0aa5dc952632601800011863083d9684d68edfd3826d534a5dd6d1a4b81540001b22c4ec0bd3c5c4011ea8056fd7901a66f60b55c782eb384b1cdbd71b7028162acca875e556816bfaed99d894, 0x5c4011ea8056fd7901a66f60b55c782eb384b1cdb816616182ce81600005c8b53c5c4dfaf22c75d606c1a66f60b55dea805008c2ed1147570ac6a1d79bc64b160acc2477f5db33b1283e88c06065a12c42b1841e1c8cb32e, 0xa54c2ed114702c0017581722d4f09dae26fd7900d81e02cb4ae65455aeb415427da442755e268b5c058002eb0360d00b916a784ed7166f60adfaab8f0bc8f5402804384b1cdb816b0f73185abcb700580001b22c4ec0bd3c, 0x59b694338006fd79163ad75789f6d2db8bc6b243300002e45a9e13b5c4df80d834cdec16ab81e55b50eb051e550af0cf86000005c8b53c276b89bf01b0699bd82d577aa0140201e5d605aac5e555b50eb02a83846e55e29f, 0xab0059bf557bc8b1c33ad75781993edb846619800017a875f5b3a9c5835a0338000360d00b916a784ed7166f60adfaab8f0bc8f540280403cbb0b28160c15617352258e19ae6543afaa7033ad2af26dc0b00022cb05d1acc, 0x6169a2c2db229a425b3ac11d60017252258eb14dbdb8aecc2d58d9d0cc0000d83402e45a9e13b5c59bd82b7ebc8078305580cd4ba912e62c68cc33dccafab4958d700c00016ba7d0ce0000b916a784ed7101b0699bd82860, 0x68c516f692a6345df2084909a2e1a3b7f666c46f4a70534265d9b8f010e7ce8656c389111e34066587462a1489f3b44f0f400005c8b53c276b880d8047aa015bf5e40699bd82d571e01800f5cc5a550d56d580cd78d74016, 0x65a12c493186e444b5b0576b394729319048799c20f738ce91d338e6ad7fcf7a054203d86a8376af8fddab1e3301253d1ba70334cf584581e418002adbfaed99d8941f44619684b10ac610799665c59c0c09a3c286117af4, 0xae36cd1bab5acd6e2962e65995a07a26e09ebf02184c146c688339b230878135fc0764470b65a0463e5998a1722a2d8e357132eac648d76f812b2b0bd614258bc825702dc45280a75e198000f44dc1318d043146bf027aad, 0x2e078302d213b516972a80c0002b88160ccb5ec00601d205c8b53c276b89bf01b0699bd82d5733ebc55e5b80c0000300160360d00b916a784ed7166f60adfaab8f0bc8f540280403d732a1ad255b560335e35d06e5598eb, 0x220182a1d8555ad9d4e52e582638330005b214053aeb0a00000d83402cb652c81722d4f0d8ac30801f6e7dcd0a0bac3000002e45a9e01b0684ed7137ecdf79182d571e0058332d7b00a82b70604d0b2433de502c00033116, 0x17a8a5853972f2295c0baf2fa2921d860000e61b281b00005c0d83422c0596c8601cc905b3421a96bb00b0000c006c1a0165b205c8b53c0a173c3e9100ccb5ec03065794aabc3670c00000b916a7806c1a0165b2142e787d, 0x74ce39ab5ff1ec3550a83774ad5f1fbb563c8a5442729f819800016d5158eb0817a6baaeb139b2308780fdfd752ccc0d8a1626c8d7e38313210cda9a35162e98e656146099d58c91aedf07c8231be340602156ae4061638a, 0xac358d4fa9db216115c86700005c0b535d51aae99d215820796bdcc5a55c2de56257eb36d5341b08452b0d630cd7b0338000c024825b2d02daa2b1d6102f4d755d624dc13d7e31b6e4131ace51ca4c64890247083dce33a4, 0x3c2d18428942cebd04937f2efae1b9b854e02544b34f6658a07eb7012a0000bad7b9805a9aea8d575880f2a75a21803304b6763e8cb1e165c1f40001702d4d7546abac56080f533a42b5d60dcc5a55c033db26f6a9d68adc, 0xc50348603cd0fa0004a82010a250b3af41f4edafe8920965ddac390d703ec1b3306e02407eb7721e274005fbbfac6107a9a1782144a1675e812d968bb76c088100b8600dd44b1e7664d5cbf0200017f58c04b32ccec7d32e, 0x516264d18c91af95824215076002a658c53eeaad02b814e0003381702d4d7546abac56080f2a7ac6076e65bc5a2e8463860a74cb4258850fa19afeb3b1283e84a89d6301c82c16765cbe02484d68f7a17a29a010e7d98340, 0x6345df20b47ca6c44879b62f8dc1846281c4348603c61760005ca921760000b816a6baa35583bbfaed84a11810a2e01d80062059c5c00002e05a9aea8d575893704f5f8d282184c7364610f026bf8c681de160463e5998a1, 0x4127bd080f61aa0ddd2b57c7eed58f0e122aa213d34f9a89753228aa322f00004b32c2144932d02daa16083bac205e9aeabac56098c0720b09b89abb66762507d0bb0301a4b394a65cbd1f2a343c28609cb4664e49ef692a, 0x5c0b6a8b78baea6259b054d755d6214e4c6d55cc57d6e1c3dc367ab041dd6122807969421b50b72ce29faf2ae2c232d096248429961777f53704f5f8c6db904c146d6728e52632448121e67083dce33a474ce39ab5ff, 0x5a54d7546abac56092cc21a9829c98b87b5570d5f33db716a160adc0775848a59c53f5e55c584178e6c8c21e03f7f5d4b3303628589b235f81cdc18990866d4d1a8b175958518267563246bb7c1f208c690c0090f18060a7, 0x63c3848aa884f4d3e6a25d4c8a2a8c83b00005b542cc0775840bd35d57589cd91843c07efeba966606c50b13646bf039b8313210cda9a35162eb2b0a304ceac648d76f83e4118d2180121e300c1780000b816b78bac0f5cc, 0xb98af80f2d202d6f29aea8d5758ac103bac34dc8a2a767b6714fd66af29895c584178cb42589210a2eccb5fd4dc13d7e31b6e413051b59ca39498c912048799c20f738ce91d338e6ad7fd049ef4203d86a83774ad5f1fbb5, 0x9828dace51ca4c64890243cce107b9c6748e99c7356bfe825080f61aa0ddd2b57c7eed58f0e122aa19a7a6417767ec20bc70e39ae1d1967a9745e000172a2473000b3167d6d1efadf3513d0bc000b315c17a17600166017, 0x3788f0680e957120c5e00065c0780bdcc5a56700b5bca6baa355d82b3167ec22da70e862b7dc318acf6281b61a7118748000966584289265a0780bdcc5a405a9aea8d575881dd6354e452ce2cc14f6f2c126e09ebf18db72, 0x730f5875800598ae134d791d20000f017b98b480b535d51aaeb103bac6a9c8a59c59829ede32d096248429961797f5db33b1283e98c0692ce529971355e88d0f0b4612aa684e84909ad1ef40083269c1cfb30680e3d7d628, 0xb04b301dd63228a9ece0bc7364610f01fbfb969d4b3303628589b235f81ddc1899086579458bacac28c133ab6f83e4118d06aee285eb0a12c095a20a52d0ebc520e9b3167ec22da70e4f2b7dc318acf6110731a63ac1d800, 0xbfaea59981b142c4d91afc706264219b5350a2c5d31ccac28c135f47563246bb7c1f27e4118df1a03110d3572030c1c50bd45287185397930258bc8a5314e05d79ec48d2cc5380002f7315f0a703cb480b5bca6baa355d62, 0x48c95e8481900012ccb09265a9b97e31b6e41b42615e490d6728e52632448121e67083ddd23a671cd59049f91ec3550d0377c58fddab1e03211d3c503032000800190320000b6a802f4d755d6253f58d2d5cc7364610f01f, 0x4003206400012ccb5fd6763e84a89d630cb97c28268e7854d27968c9c12ba4da2029c0001702d60898a62adebbad001eb98b4a9aea8d5758ace29fac629c259960337f59d8fa12a2758c32e5f0a09a39e15349cda3270, 0xbe8eac648d76f83e5049f9046340602156af0b1c5229438e5e4898a8c73ad2001900005c0b58226298a9aea8d575880f32d09665853a6e5f8c6db906d0c8579240a36b2090f33a671d7fd049f906ef88708547def949a054, 0x2d4d7546ab6634981d80002e05ade6a84b57329aeabac56080f2be0776d2dc38226370d3133d5835bd772dab5d5b00c914ac358c2a39b2308780fdfd752ccc0d8a1626c8d7e38313210caf24836a68d458ba63995851826, 0x5a358e990c7a741819684b10a658335fd6762507d09513ac60390582cecb97c04909ad1ef42f43c2a680439f660d03140d0180f340c80002e05ade2eb03d73169535d51aaeb158203348ab85aa53e0ec98a62b4006400017, 0x13b7a04aaf8534ceccb1e165a134248086618a1a00852cebd1a3b9f2a6ed83801e02e05a9aea8d575880eaa7228b5e9d2a80b1672edbe953ead86f133b0cfc86805d7ae1500001702d4d7546abac407ae65bc5a4066f02a7, 0x64d6982703b2621500001e02e05a9aea8d575880eaa7228b5e9d582b3976dc627c56d67ec33875677983000003c05c0b535d51aaeb101d54e0d08a2d7a756096959cbb6d41c6522b3e2801d9310ba0007d04b1297f58c32e, 0xb70af033000478cec0f01702d4d7546abac4075539145af4eac12dd5a0372cc32609d6490c2e78a0da6eb8c24711683300003c05c0b535d51aaeb101903aa9c1a1145af4eac157f5ce1502edbe0c0b7568522baf6615e33d, 0x32ccec7d32e3c37f58c32d13a1344aaf8534124428942cebd1a3b9fbd00217d3b65e63f91e3366618a1a001e02e05a9aea8d575880c81d54e0d11a114adcb5e9d582b7c19ace060718bc173ac8b3f63ae2d265d6b1898d22, 0xac40640eaa7229662cfd9c0695b96bd3ab04340ab3c6aec6c8d5abc94488a93579262adad524a5d61c80001e02e05a9aea8d575880c81d54e0d08a56e5af4eac10665a4176ce2e7590e329359fb1c4c575daa1401980004b, 0x6762507d09513a1c18c1672a6cb97c020092135a3de85e88d0f0a9a010e7d983405e6beb1435f1fc8f19b0540ccaa02c0c0b38fa54fb8c1c567dc38720c171573ac858d63a935765d64c55e5aa0a80000f01702d4d7546ab, 0x3df714305864f0ace6a24abb681973cd35141800001702daa00e91403d4d755d6254f67024b815af4e93d2b69a892aeda8a40cb9e6986000012ccb085124cb40f01702d4d7546abac40640eaa7068452b72d7a7560afebb6, 0x92e042599603c05c0b535d51aaeb101d54e4516bd3ab056f8302dd5a0a4ecc38c09d648f7ae79a8da6eb86641b374300001729d43300002c05edf092420125c084b32c07a9aea8d575880eaa7228b5e9d582b38e32cfb87, 0x38ce91d338e6ad7fd048f61aa8a01bba56af8fddab1e0c0b4ace38cb3e17573ac8b1d49975931b542801a00002e05ac16a8a6baac0e91403d58953ad2b38e32cfb8750cb5e9d05dbb6859392ef53179a7da3a0ba00049210, 0xb1cae1ccd790ba0000f2d202e05a9aea8d575880eaa72295b96bd3a590b36ed8a05d36a82a00003c05c0b535d51aaeb101903aa9c1a114adcb5e9d58265a12c491960a89b827afc636dc826359ca39498c912048799c20f7, 0x2295b96bd3a5a41529305d5cf76d748604ae7e65985d000058505aa0c00000b816a6baa355854a4c075230255af4fec13a10ba970f9cb50ba0000f01702d4d7546abac407553d827425588a2d2b3891ab74b34ae282d52eb, 0xa6baa355d6203aa9c8a56e5af4ead52bcb716999e866baeb416d59cbb6ad96556f0cc001782c6b8a1980001602f6f80f535d51aaeb101d54e4516bd3a5d6b7574d9c494ae1ccd860c00000b816a6baa00ea4603daaeb12a7, 0xac40780c81d228a9eb70347364610f01fbfaea59981b142c4d91afc70626421a8b174c732b0a304d7d1d5b7c1f208c6fb57202e285eb0a12c5e412b8114a7b1d7a460ba1981d9f90e0064002cd4af2cc380000c00780b816, 0xb874ddc3a62b409dacfd224d2afadc5b47041740007d0ce05c0b535d51aaeb1582ac358c0edbc068e1d315a04eca7d5ad70bb642eebadaadeb056553a0680000b6a803a19c0c817a6baaee1ddc2160d00001702d4d7546ab, 0x6382800026e086dd8258a06b2280001001f82800001702d4d7546aba4c1f48a56eb057f59d83f230c632c12a0962544e935c84d89413475349cda32464ae9c28487200019c0b816b78bac0f2d20fa0d08a59ca6baa355d82, 0x64a2f0001000b4168000a04dc1318d04314605c0b5822789217e04f0cee6c8c21e0e609afe01fc2d968118f9666285aa1ef3f21ddab899756df32b0d217ae2875b0a118258bcc6b6891b4ad0bc0009b82631a1404610f616, 0x2296729aea8d57589d556eb08afc33819b04e1ca80721409b82631a08628c9e526490bf027dbcb30b6ab7aeba45530a70bc65a12c490856e416836eb66b2840f93193f2090f43731f6e99d28378da4547089069ef945313a, 0x346eac648d76f9958690c047270de3496018174000a04dc10c5181702d4d7546aba4c920262fc09e1f48a56eac4cb42589210adc82d06d6b28418c8243d0dcce31c3748e99d283747285870c967ca38c6a8000681f40b816, 0xbb6e1d64a62b4167ed526957d6e02e80002e05ade0670bab8e9aea8d56cf40f2d20fa0d08a59cadc066b1582562eaac238757e5403926e09ebf02184c146c68500bc1aae6c8c21e0e609afe01fc2c08c7cb33142d504c9b5, 0x141799242b3af2af8ab2c6144ce48c21e03e285aa1b5756df0683140680003381903cb483e81702c0d08a59cb054d7546ab0bab5e9d3a7b4167dcc8bc0000796907d02e0581a114b395b833819a6baa355d82b78bac2eddc, 0x336082a586618ae1685980a80000b816d500d2e601d2294d7558670cc0edc12d75ec1f40cb99567662ee2d00a80003e86703205c0b535d51aaeb158203cb481a114add6702ead70a94ea933a7178e1caa5dc0e4bbd3704f, 0x697300e914adc19c3303ba6baadcd91843c09afe01f22385b2d0231f2ccc50b547227e5ab899756df02565617ae29850962f2095c08a53d8ebc382460ba000338170697303307d02daa00e914adcb369aeab076e096b860, 0xadcb36c101e0e49b97e0a00861312413c6341759684b124dc836eb66b244b12210ca3948949ef3f2090f43737083ddeeba474cd59d28370743d80703e46ced71fd03012a4c070004dc1318d0431462817e04f0fa05c0b6a8, 0x2c05e9e2c3bf205c0000ecce0095d2c0ae8a82c459f57005c00053a4ce0a9e01600005c0b6a8a6b60b55d620697300e85401c1380700002e0d2e62d70fa05b5401d228152ce2d0b314d755d3a0ce1981db8203376158586, 0x6f812b2b0bd714c284b17904ae04529ec75e1c12301d0009bb55d264901b40c81d0009b82604bc48dc996afc1402490837306e0e9da8436b27a05182474c38442ba522ad3db784f6323ec53325d561689d3e503200002667, 0x1f0f25e44783000780066702faac0edfd6763e88c04b12a2758c19665cbe1413473c2a6939b4648c95d3850902e00355d264dc13d7e0a008613051b1a03ae6c8c21e04d7f00f911c2d968118f9666285aa3913f2d5c4cbab, 0x74a0dc1d0f642a8e9dae3f0129c94b4fe9166b4cabff9c209c1a000bfaed99d8941f44602b32d0962484289513ac604119665c59c9c2f8092135a3de83c2bd14d008326e7da3330680bcd7d2574e18a0bc0c01badc5e83bd, 0x13268ce2bab19235dbe04acac2f4600dd42ae298542e12c5e50e825702dc6488a52fa629d7ceb14809e1ebc80380700026e09810c502fc09ecb4258926e41b71232e22484328e526324a4121e86e6e107b9c6344e91d3356, 0xb3eac40f00001c05f338f0a4b48029d21704bb2e3dc0217102f301c0000380266702f586b18f00a749ab1382b8e42ef301c02e0000f26e09ebf05004309828d8d0347364610f026bf807c88e16cb408c7cb33142d51c8b57, 0xb12a9d6fb380380033380400405c0e03455c0ed5d2c3a7805c00574ae6a801d80001c0700be670a74869356270405ae3834bcc0ed3104eb40acc1a00001d6257ebaab40ae01d80001c0797637bb12ea9588340016088a04e, 0xb64a7abca37b136881a5aea3cb681d8000697f5db0942301a4429679065281a0004dc13d7e0a00861305d84bd78e4c7c91843c099998a1646d501189935e3246be56446868d3c98068000072aea8eab6b253529aa815156e, 0xbc8c2d735cd07c000070170763c2906a860ad4d7656807ca8ac4d365734f2b7054cfc0ec002df616b0c6b2f70a8000076a8a40bb1b353ba8f4b444ac5b9e4fef338607c000072aea6b4f2a3aadac8072b456f5d8aa555d67, 0xd574d844e7e235742e734c5d6d06f35a25660ec0003b5929a02eeab1139f88d2c36997942e80001c0ed342c902e0faa3aad545592b429f16ebb1ea805bcad3158b0bb441740000eb136069b26fa6b4f164910bcaf5402b7e]
private def c_0_5 : List Nat := [0x5a8942f0adb07c0000703bd523c15d5f7b96b0355aadab60fab20175d7604e929fadf5e555ada553772ef5aeb644c41a5a207c000072e43a55a2b7aab5b4aa6d75b258a0f80003bd514d75583b0000380b83b07c1769e5c7, 0xbb5bc302ad55756eee2c50ba0000753b568b143000001d6d4786ab29a7495056e0bb53ee8a9c5b963d9c05d000cbe5e0f0d56e4956d644a0a9d6db150ba0000703bd523c355ababef72d56ac0ac953c1f5683a4a82b72a7, 0x6a87bcff357132eadbe6561be2f46038a614ee04b08c1b4d12379682b4c94330004dc10c51817278130502fc09ecb42589210adc83ae2465c8418c94c0487a1b98fb690e99d283712045470b2569e29833000b6daaedbdb5, 0xb44aa6cc066bfa29c8c0660000381dea9d5756ea7ae4b02ac4e903e65f2f10905d5816fc900f0adeaa6cc5247255914fda2ad16d92c8174dc13d7e0a0086131bc13c146c683339b230878135fc0f61640fe160463e5998a1, 0xd09a142eaada774d293ab40c0b1d7233eabb76ae8bb25baa9ef003e0000381dea907ccbe5e2120bab02db6abac819ae33ac58d7682e80001c0ef54eab07d492a7b92ab759197cbc424175600f05c9604e95bf53eac6b7920, 0xbb6ce83300065f2f0018f0d56ab69385d552a96ef3157641999f3920ba000072ada696dae8d8f5baa72f059d7640d19f066000ab597cbc007aaeb7dac538ecac7b3e7241740000e077aa4786ab02e0f997db6979a0909003, 0xa3c1740000e077aa75581707c620e432f979a0909684d0a176a7d24724198339d2544b6ece83e0015a2b7ada0ce0001dea9d560f8c4017390cbe5e212d05a134285da9f491c9564b6c3c18ad99550a9d2c59d0696c964dd7, 0x68d6c5569612e0d00000e55a17433d1eadeaac1dea91e0aa41f18ead1aaeb259d53f5e6d159b0696c9605cb57400c5bd5bbb8ce81a00001c0ef54eab55b5901f0f03a4a81515885815bab3d7b5beaa553db05eb6756d99d, 0x7c0ef548f0d56ab6b20340baa81515885815bab3adf54f7841a000068ab40b83b07c17754eabad15bcc72abb3b6643318816ef540285d00156eee2b10cc00354b5b4b2cbc554bc0ba0015683e077aa7558170ba48033dce, 0xa749ab10406176241f2b80ba6380b000562ae2e1dd8adeb3c2e800b1d6894f03e00003801816a8faa40b000ba17397583b00014f548340000380b83bd53aac7803e0697dd092ba006966db5275c4181dcd2476800c0000e, 0x3a00001d215d80ec0b816cfc22585d3c3360580000e02c00e90aec02f49ab1040842c2ee3d8953f68ac3a9d562ae2b0de631d5e56382c0baaa153d3ab64ba55edbf02c00007003a42bb00bd3ba68c2575d3ab9c05844d63, 0x1c05c01d2106805b54535b05702b1387b8f102f310b228076b7567554a9d950030000380183402e05b5458270f71e90dc088179885d26a6a076feb3b07e4632c12a0962544eb18c84be1413476c4a6939b4648c95d38509, 0x53aa7ed103e0000381a003662e0ae3d3cac4b35bd816ac358c85dc3bcc05d7613603ae89315a053f6057cae6b48b1eb8122551762eead903a00001b316164d80e80001d71c85de6b80d7a20017000a86b72aa54e0b00b000, 0xac41013704f5f828081843098e6c8c21e04d7f051b1a03f858118f9666285aa357132eac64b7ccac2f58509604a08452baf080002feb3b23012c4a89d6306597c29068f7a1b129a68c781338400000b116ad907e002b0d63, 0xca39498ca050487a1b9c747083dce33566ae0dc1d1682743d9dabebc7e02422a839aa14c0026e098c68218a3140bf027b9b230878135fc03f858118f9666285aa357132eac64b7ccac2f58509604a08452baf04200299936, 0x68a2441100006ce41baec1044e5d1e1e773add14d0220000381a003662e0a9e01d05f58ac483eb8ea7ed12b153a1015c590a66b349b03f550a9ed926e09ebf050043098921f231a042cb4258926e416b5b62465c449081fc, 0x8014efeb3b1283e88c32d0962484289513ac60cb32e2cebe02484d68f7a1b122145ebd14d2730ec2680419373ed18f04f8660d010be280443304f45106c0035931f64271825b20c9e0d8cb82209aeb45eaf46fb8dc97b49, 0x962484289513ac60cb32e2cebe01004909ad1ef43624428bd7a29a4e61d84d008326e7e7c330378bcd7d2176be6ce520fe66c89c2980001c00d66d6203a0bc1a3317054f09b03f5516241f2a7b64a7ed129d57171d58d90, 0x4dc13d7e0a004210c262487c8cb42589210adcb1232e4207f104651ca4c64121e86e71d1c20f738ce99ab3a56ae0dc1d1681ec455dae3f684d3ccc0093ca96d320495073166c1ff06c000070036637f5db33b1283e88c32d, 0xac4e0a9e5c703a0bec493607c0fd53d6e06ca7a9a5a2562ae2e1de65cd641763095d76969d2bb03a0000756203a0d2c483e05e00d98b82a784d81faa7b8eb354fda2562a76e1de65516c963aca06c3a6b353a5d947973053, 0xd25a3748e8fd201800030f45aa902980001c0bc0eea806d73c1a5d007d71da62e6bcc0f80002fba000d66d67b9c0775419b2209395ade55c80f8002ec0760d80001dd5199c1a003662c2c4499ba780bc0000e06800d98acd, 0x5deac5d1565b44b9159d34ab8a7c1600001c0f81781dd500dae7834a7814d6e29bb1371e9992d006b36e1de6744bf5732e5b454d2f1a9d1520b2942c7b5d6c967b0e4dc0842e05abe40b000060554a9c1602c00181ed73b2, 0xa6ac2c1b5cfa8eab6b254359a93965de405eba182de5aac0197301c263605ce301562acd6e2a8aed6c96380600000d9881dccfaa18283e05866c1781d00015174110cdf74c1780001c0775402f06c0d29e5c753762416489, 0x9ad1ef436245ebd14d008326e7d981bc5e6be9af8341fc8a913b360680016b9b39480d0002a954e3801780006d73ae834105800001b31586010c401d59b4da9ab0b49c01ab3b4c56b7940300001c00d98ac30086200ed36, 0x7aae6c8c21e04d7f02c87303f85b2d0231f2ccc50b5440a1ddab899756df32b0df17a3306038a6140f84b08b1a2d11f19682a509c29800730f381f0005d77f5db33b1283e88c32d0962484289513ac60cb32e2cebe010049, 0x74ad5c1b83a2d03d88abb5c7ed09a79980127952da64092a0e62cd83fe14c0000e006cc4c4006b0407566d2055d51d56d43b135914fda205959c17ac3c0eb65892a8b64b32d2aebb7e0d13704c63410c51be44902817e04f, 0xa80000700359a076b3d2055ccc4c454755b59017ac300d626c129fb440b303ad9624aa2d92ccb4abaedfd430689b827afc14010c262487c814d9684b124215b962465c840fe208ca39498c8243d0dce3a3841ee719d3356, 0x76ccec4a0fa230cb42589210a2544eb1832ccb8b393e5f012426b47bd0d8910a2f5e8a683b09a01064dcfb466606f179afa0ab8a2478fe0c03bc6616e47907e2886d110232668550002e45586d0002e45786000178ef2ab1, 0x1eee99ab3a506e0e8b41661ec455dabfcc7ed3c048ef48a9913950c8c493c3800020020c3000001c14c01acd03b59e902ae662622a3aadac80bd61806b136094fda205981d6cb125516c9665a55d76fc2a587008f5565dfd, 0x90e53c3900001c00d9898800d60ac481d59b4815754755b5914fda20589b9f224809810c502fcace0bd61e075b2c49545b259969575dbf0a961deaacb65a12c490856e418038e2465c449081fc411947290243d0dce3a384, 0x58601ac4d8253f688166075b2c49545b259969575dbfb0e9b827afc1401c02184c490f91cd91843c09afe0a363407f0b0231f2ccc50b546ae265d5b7ccac2f46638a61425849825688c1c529681faebc5225c8463504f425, 0x490f91cd91843c09afe566146c680fe16cb408c7cb33142d503bb571326bdd5b7c45c12b2b0bd198105c530a12c5e412b44702294b417d75e292118b31a72aa221b808200007053006b340ed67a40ab998988a8eab6b202f, 0x132eadbe04acac2f4660c0774e298503e12c2c0458d104ad104e1688462c84f4b207c0000701d006b36b3d2055ccc4c454755b59017ac300d626c129fb440b303ad9624aa2d92ccb5d694298554dc13d7e0a00e01c82184c, 0x7c0000726e098c68218a3006cc4c4006b056240eacda40abaa3aadac8a7ed102c7c8920502fc09f59c17ac3c0eb65892a8b64b32d28416836fca6d80b2161deab9b230878135fc0b21cc0fe16cb408c7cb33142d5102b57, 0x624aa2d92ccb4a105a0dbf29b602c8587a869b827afc14010c2631a07ccb42589210adc98c6b60e3891971124207f328e52632814121e86e6e107b9c674cd59d2b5706e0e87b11576b8fda10093ca12541cd89aa7fc22c13, 0x65a12c4908512a2758c19665c59d7c020092135a3de86c488517af4534022f499373ecc1a02f35f58a0110fe1989711e45166c27913cf707c0000700359a076b3d2055ccc4c454755b59017ac300d626c129fb440b303ad9, 0xb872241f00001c00d98988596b0ef2006b056241f2e8bca15159da200c0000700366262003589b04b0c0eacdace536902aea8eab6a1d6453f68ac382c05f81d6cb125516c9665a5083642c0341b7e0fafebb66762507d118, 0x6cc69aababeeab6a7d64b96b08782cdb26baec02a0adcb5153d9d2861040000e03a00d98acd5d80fb54aba584d6f558f0bef72ec02ad540a8ab256e5a8a9ece94307c0000700603a00d66d3cd56aba9b2516a76255139c, 0x5f012426b47bd0d8910a345e8a680419373ecc1a01bc5e6beb140fe3483306023c87914c6a0540000380eea81e1aac01b31a6aaeafbaadac8a894f845585602a7acd556b6ad95ae59814c002a954f6682280001c077546ab, 0x1ec5a08abb5c7ed3c04a454c89c941d0e9ae3982a80001c00d6681dd503c355b31a6aaeafbaadac81055129f08b5b8298e05516c80355bb44ac5d6607b22b0ac054fbfaed99d8941f44619684b1242144a89d63065997167, 0xd51aac01b31a6aaeafbaadac81040355b53f68958acd1e0a8822d6e0a6381d66072bc920218a05f813d545b2585602a7dfe65a12c490856e5adb1232e224840fe651ca4c65048243d0dcdc20f738d1d9d335674ad5c1b83a, 0x53f602d1591562116b76070a6381d62a8b641513704f5f82802184c49057851b1a0aae6c8c21e04d7f03d85903f858118f9666285aa357132eadbe65617a3306038a614ee04b0d41b4d1212968082000070544dc1318d01d, 0xadca82c02ebb0201aadbac5637f9cd91843c09afe07b0b207f0b0231f2ccc50b543f27bdab899756df32b0bd180e29853b812c5e4463448db1acad0450000380301d07daa3558036634d55d5f755b56eb22c21e0b3420aa2, 0x10adc8326b6c48cb9081fcca2c64f78243d0dcdc20fb74ce941bc078da45470955120d3d928a608a0000726e098c68218a30820fb5400366207755d355740089e248140bf027acdbeeab6b2607262c05545b259953d610f0, 0xd574d55d5cb59b5b822dfd2302544eaf84d6a1c2280001c00d6681d07daa355b31a6aaeafbaadac810401607262c05545b259953d610f0adca82c02ebb0201aadbac56372d3704f5f82802184c4904f051b1a08acb425892, 0x1c00d9880603ab341f52055d4f15d5cbacf7f48c09513abe135a8708a0000e80359b481572adac959c435b21c0aa02080001c07401b3107daa3558f0a6aaeafbdcb55b590208455a8a9d8083e000038208036620f80eea8, 0xa79aa598aba0044f1240a05f813efbaadac959ca6ac2b000bc20accb4b6b96d0e0550baec0e0726219ae5b2d09624842b720c9adb1232e4207f328b193de090f43737083edd33a506f01e369151c25544834f64a29829800, 0x26219822a6e09ebf0500430989209e0a363414dcd91843c09afe05903f85b2d0231f2ccc50b543f27bc3bb57132eadbe65617a301c530a770258bc88c6891b63595a004000070454dc1318d0431460180e80359a0fa902ae, 0x4d7f1998a1646d503b8231f2265d5b7c6af9585e8cc180e29853b812c34c12b4414a5a1d7c251480080000e03a00d6683ea40ab998806a78aeafbaadac959ca6ac2b000bc20accb4b6b96d0e0550baec0e07d5200aff35b, 0xab557159cb66ff00300000c0100200003966b3103a0181f56729b4815753c574b0aff5f7b00ab6b229e05f81c20accb4b6b975adab0238154002b44198280540aa9b827afc140e6c8c21e0b210c262482bc07f2d0a3, 0xa58da820836b9c8c4de845a5cab50a9a2928114002cc35e88dd80450000080752caf168ab557107d5f16618e54158982e715c557563ab2b8c1040001dabab887f83e00003959ab2b8c07400002ad55c56a0be644aaab2006, 0xa856fd57246be61b8003e440b1a038000d684103300001d7829dd340aaacc5b2ddbcd78ae6ae20b200177ddebc05082a8000054b829e07ac8150005debc0a982980001c00abc5710068b6b52d45be2f803322aff6fd55675, 0x1e931e58540b214f0386e01e0000726e0997f07c8435f809811b571464605039b03ed51d58bd43cdf18d6166662672b0a109ec284b02514aebf2d04a2f2e0488b91ac199f499ea0b8199bc1fe0e0f7a2f836b9e1b92f2dd, 0x15e34f0450000088c0a073607daa3ab4dc10c5184c63585999899cac879be0a109f7f07cafc04c08dab8bd614258128a575e2932d04a2f2e04be8d71935c401a2dad568abc04506b77af057c3823711a9a81890ca209cb, 0x1c00adc26e0997f07c8435f809811b571464605039b03ed51d58bd43cdf18d6166662672b0a109ec284b02514aebf2d04a2f2dc5c08d7192445c8d6aae2aba952ad0154eefbd2e5deb3963a2dbc815553adfabad317106e, 0xbc0bb4e0a350e2ab68f0b6b027490d1a793c1b80000e4dc132fe0f9086bf0130236ae28c8c0a073607daa3ab17a879be31ac2cccc4ce5614213d8509604a295d7e5a0945e5b8b811ae32488b91a774d02a8b601547838800, 0x1134e0750000080752aa3d585520b645b77af05815da7051aab843469e4f072000db96705e0e20000100e230e6c0fa6e098c6b0b333133958503541ae3250f0a1bf83e421afc04c08c27d6aae21b8780bed26c59675de, 0xea1b800002ae28b43b2a7ac4d983e876001a734d87d0000380157145b5aaef5e00a6bb4e0a35a774d02a8b65bb7343ad7c58f79af12e20ec0015c21a34f2783a80000403822d6aae22f8395debc014c9153b6cc1543a872, 0x4626f6be0d91946bd11c330ec00001035bbd782be2ed3828d43a8720000080711873607d3704c63585999899cac281aa0d719287850dfc1f210d7e02604613eb8db808a1b838a2d0e41da9551e5542daef5e0b02bb4e0a35, 0x614259a216804a295d78a464a35c64d710068b6b506e0e4b516f8be00d72d9157fb7eaa9bc1fea581d9f22051055f29729d10400001043146132b5571598328c72a027b58a90c6fcce36c444191040000156a06d738165cf, 0x5bebb85f18eb5972d9157fb7eaa9502b80c64f4a09fea58ec2b1521af8fcc3b5bbcce574652050cb1bc8108801e000070024dc10c51918140e6c0fb5475637c2784cbf83e57e026046d5d8d6166662672b38a43cdf0508bd, 0x35cda9d8041b9c18c0000e0049b82631a08628c502fc09f5c401a2dad4e6c8c21e04d7f00fe16cb408c7cb33142d51ab8997563246bb7ccac37c5eb8a61425849825688c1c529681faebc5232501e1b84107229241c752d4, 0x403ab50729525b073cbd8de93d02a590ec000868f324b23c390000da2b6d006d00000807043ad44c87391c9523b4d70450fad9ab12ad48a7ae5b0704b293cb6c5b0e000333d625416543700001c00adfd7f38d5e33aacc, 0x635ad83b0820e420e548ac0da1c80016c1ce20c418000055aab8be08de80c418000046b82287d6cd5898ed957ec4704c5121046184100000413c1bbb53309b8218a3098280308280db4483b08230c1d8001873136d441000, 0xa74208000927ecf00f808e7c01d80000e0056febfdcb5f8280492104dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a19683776a02424b81146e987088574a455a7b6f68013d8c8fb14cc95a11e538cd5c94912, 0x463416e7a8f0840008001502a0000100e5f8280492104dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a19683776a02424b8174ce94429156847958c84f33028c70b4f5407c2b14bd6cc1f74d84574496da5309, 0x684795b78fb14cc94048497035c6b50be0068b4032d4b96c896fd7f6f07f8892aaa58a057706e0e0892df960100d01d21296301c83b051050208c72cc08a1f5b356255a914f5d3b96d0396381505b5769c555b76109710b7, 0xae200d16d6a5a8b7c5f006644aaa962240c61094e82ca76ac563afbbc4b88210000040393704f14003c2589210a1318d6b6086dc98cafc420dcf28b84c48cb812356ca43dc7b63f65a0dcf40a374c385d291569e0e9da998, 0x1edc93704c0978919702474ce9027843632718490a03d15c401a2dad41081addebc15e2dc2ed46a7003ad8116cb768f5cd0a74ec2aac7bcd789710420000380100f6e42485026e09812f1232e3d0e94123a674810d8c84f, 0x1c2215d291569edbdab6517099487b8f6c7e025d204f6323ece3129224c6b5b5710068b6b55debc015176a35380a4c3ada24369e02cd0391c14f038613083a2b0667d26170b5b783fcf7a2f82d13705a0e8bf0c20000100e, 0xaf94b94eaadb455880eb66abba6c1e83e000038015710068b6b500f0855f030ad45be2f803322aff6fd5552e53aab6f75a2b9c0f80780000410abe00f4dc13025e246e4cb57e0a0124841b9837074ed5971e808628c123a6, 0x31e8b0ee3669cd15658c210c622cfb1a44294ee49b4c51a6ce6d832000ab6f55620c6000b3acc2941a5fb8610002e542842000038015715a800d16806ad4c896fd7f17caa81f5bf01f5e33aacc6d4e2420dce0820000156a, 0xbd02557c29a676659b104d0920219862868032ae584244d6fd4a34768c9a9770852cebd1cfafa76cbcc7f23c66c248c9822332d54bc371716d7c1025906d73ee73675ba3643d15b7a6f0430a5506447c761f708af327387d, 0xae2c755698ea76b2963dd4abab883180000403a965fd2302159689476d5a97595b0f01842287d6cc18e9dac7abb555710610000080704101f7f6b8d6a17caa801a2d5a8c8a9611865a0196fd7f07c1ac7d04b128c619709d, 0x6b5e2dc30eb022d96ed1eb9a14e9d85558f79af12e20640000100e01f7f48c085128edab880345b5a96a2df5dc2f803322aff6fd5552c07c10419061b7618eb13660fa115010b86134eeae2c700c0000100eafe0fa9656a, 0xd77af02ed1b857c3f832af8151875a20b218862053c0ef49e056049847473e67d26d983322608538e4625e3195080ed37a61a755703eab800c0033d5c74856269eb0b5e16103e0000080700300d77af02ed01f5c516d6a, 0x3a00001003ad55c56c83600d4a89454374403c00002ae35a96caa426c01800002ad55c401a2d01f7f59d8941f44619684b1242144a89d630659971675f012426b47bd0d897a29a01064dcfb46660d0179afac50088bc371, 0x666285aa0993823246be560ea8d42280000403801d89ad5614208410016894f83dac19fab20b75875c6bc3a2544ab2b7d805761040037ebc80f80000e00400ec4d6aae2b6403036a8e03d4eaadb0b5e00e8320014ce90abb, 0x3d0c65d23a638c69d0d17f08a00007003b1377af06075db5642adc707c105872b84dc13c50043098114258926e5891973190487a0e31a7748e990d17f0c200176b0e4dc1318d043140bf027b9b230878135fc03f858118f9, 0x5b20181b52e53aab6c2d7803a018000020c278c0300fa5c03c0000201c00ec4d6a0c351c035debc016422da20c200007003b1203eef5e00c2bb422da25fa105bf5d40c200176ab808ac3825892636dc93704f140d6426024, 0x5554c968d385fa105bf5d401e0000100eb4400ec4a9fb0b5a95683db8ebf6ae5e65de03c0000e00401801d89ae28b6ef5e006a116bc00600000807003b135aab880f00c8b6ef5e00a61142cda200c00007002007626b5571, 0x7a9801c8005af5c5675896c14aaa3abb5455bc2c8004635c5561615dd4a85b2ce4131953003d576b5eb4547b12a8820800b000f514547b12a881e8009473d8c603d000008075a2ae20c8032eead4b7d16803b12a7c07d64, 0xb0b5e05b81d7364610f026bf807c88e16cb408c7cb33142d51c8a0c6ae265d58c91aedf02565617ac284b17904ae05b88a5072ebc1c800bfcba17826db9d7401c9bd07200118d711257ec1cb4408230c5b2ce412d802ccc6, 0xc1ad9ace24224840f6e51ca4830121e86e6e107bbdc748e99ab0370743d80683c462ed71fcfd012a3c0680001c0093704c63410c51803b1368807d3b5675c41922d00d5a96fd475554c968dc507cdb4502fc09eb89a655a, 0x6764602589513ac60cb2f852ed1ef4362534d193826d4000340000e0055c41900600603ea3aaaad4b7e9dd89b44acd16d325a37141f2e269956ac2d7816e076e75cfa7158e9a26e5f82802184c0b8db58d03965a12c49372, 0x1242144a89d630659971675f00802484d68f7a1b12135e8a680419373ecc0d0af35f4d7cd98fe9268f113b360720000100e00762407d3baf1616d12b3ae20c916806ad4b7ea3aaaa64b46e283e16ee715b2e269956806dfd, 0x702dc45280a75e0340000e4dc10c5184c140bf027b2d09624842b72c48cb9081edca39498c8243d0dcdc20f774cd59d28370743d88a8e176b8fda134f3300252d9e54861265b3813fe0f40000ebfaed99d8941f44619684b, 0xcb7d16803b13616d157801f4eea3ab35554cab1ad1b8a0f9710b7698e700eab6b880341ca6e09ebf05004309828d8d03d7364610f026bf807c88e16cb408c7cb33142d51c8b57132eac648d76f812b2b0bd614258bc825, 0x5554ca902d157f61da82b3b8800c0053bb12a741600000403ab8d6a00762406ab831c0c8032df058bb91680fa65482a72d157f61ec02eba68a7e9c2fd5c4baaea00f00000819006ae28b5552a7ac803c0000201d5aab8832, 0x58b46a353255ab717655001a00007d31a8ab716c53205800001d365375880780001c01968d38a6351156d3ba68b980680001d51a9cd3255b4ea99ae700c0000100eae35a801d890648b4032df01aae0c700f53a0b29a547, 0x7553e6443870d4b187698935b79a6f0c104f771771607f2b224b4060340b000002550ab5912ec5d1772d9d21182b32f35b87100c80000e00400d56dcba46c886b2e87594f0608aabcc9893b5a05640b00000e00403407d23, 0x65a1f93704c097891b92fc1402490837306e0e9dab2e3d010c5182474c38442ba522ad3db784f6323ec533256ad945c26521ee3db1f80974871894912a8d4e6992153449c956aa85b80b14d832ba36a2f7581b54a7540a24, 0x40b168adcafc0353704c0978917e32e048d5849372ca2e13290f71ed8fc218a0420dcc1d1e865a0ddda80974ae99d211242a9c95429fb035c2f734aba36e1762814480ca90cf957e0e4002dc5a36f41900001c0080180d, 0x224c6b5b31855a3c29b1eba697df33ea8a8e2a96c1fe0820dae740eb7a8c40583c51f3f4058002001d0208000060381caad1e14dafbe67d5151c550d60720000180e0580e6b183d536b62a383900003a9d5336120f40000e, 0xb34f16c0aaa660d82c800006d70882d36fd9beea05900000c0756307aa6d6c5470780000180e5f8280492104dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a19683776a02424b8174ce9442915684795d2129, 0xca2e13290f71ed8fc502106e60e8f432d06eed404ba538c4a4892d8082b52d9b4ab70a05124883126ae6f40304e184000020060381e5230b3084a5d3c5b02fae553aa67770552e94c5682c0a9f0b800001003a4799f49b05, 0x98dc98c9a2c48cb8123a474c8557e356125945c26521ee3db1f8a0420dcc1d1e865a0ddda80974a718949126956e140a24910624d5cde92409c09c030260000104f4dc10c2584c6e4c64d162465c091d23a642abf1ab092, 0x7c88151d2968df22e7f01458c6b635db89227340580000603ae626e09812f122fc65c091ab0926e5945c26521ee3db1f843140841b983a3d0cb41bbb50124493953a0275c14ea9f755619c3ab6b8e04c0000209e9b82184b, 0x1402490826e09812f1232e048d59b96517099487b8f6c7e10db983a3d0cb41bbb5012125c0ba574ce9027b1938c4498d6b601a0b168839a4002c1e2153449c95405c53708430dcc026b4d5f9ffade988f913c70e05ee2dc7, 0xc48bf1970246ac249b96517099487b8f6c7e10c502106e60e8f432d06eed40484f632719abba574ce908903c42a0355fd330760ff545c0ac57b948a72ba33f51900d00000e90d6f0769881fea802ee1c06800006038012fc, 0x6e0e9dab2e3d010c5182474c38442ba522ad3db784f6323ec533250160ad16aee10058006adfd5158c7807102ee1d312760c8501fb00b00000c0700b0574c96a00d55b4daa380d00000c0700b0574c96a5205dc9b82604b, 0xd26c14d62afcde0b00000b0a604d6c814058002a554b5d80500000e00600ab100b02f701c3dee4c49dad05bcb4cad54f81d6955c1532e0baf5bd62426a7404c0000ea8c0f0068000069b82604bc48dc996afc14024908373, 0x48d58278436e4c64e32bf0826ae018620002e430861001ad0930610002e45a03c00000c0700201614c1603807358809aa80296cca5b4ab8f6e060b88bcc050006a86ccc157669b0fae800ee9ecea0e40000301614c16667, 0x22ad3db7b40684e9094b19224c6b5b04f01a14d0a9a20280e438d620709c9545b36956e2d7a814493e64406a1da6266f02747f45c2383c0c2f08454633d2829fc862b967f831cc70280005ca840c60017e26e09812f1232e, 0x1c2215d291569edbc27b191f62999281455a3c29b5f7a8daa2a3b785b01057607c2b8fe80a00000403805afc1402490826e09812f1232e048d59b96517099487b8f6c7e10db983a3d0cb41bbb5012125c08a374c38442ba5, 0x8f589392a8b66d2adc281449220c49ab9bd00c1385e00000f33ea815411c0000e0074c9568f0a6d4d2fbe67d5151c552d806d7386c0b60780000180e4dc13025e246e4cb57e0a0124841b9837074ed5971e808628c123a6, 0xac404d5414bb6771da50c1b71799c401300000827a6e08612c2637263202c0a03c01a68b1232e048e91d32150a7482992fc6ac24b28b84ca43dc7b63f140841b983a3d0cb41bbb5012e94e3129224b6020871a661781c03b, 0xdc394b4ec4500a000006038016a86ccc1496a9bd3751e9e35c220dfb37e88ba8d8c29e8a5dd6fcef81d694b82d981300000c058140780342985e02799d82a9bcdf4f15780b00000c070020160501e00d0bc0b01c421, 0x2e864a3085d00000c072a7b867fc2eddebc1651678453df5be5ea4b08a0000180eb86b659a85d59e13ab79ef4972f42e80001c00ab100b02971c60de60780fd53aa80a6b66d9b886956e00a00001d7001603c000e5a2002c, 0x1402490826e09812f1232e048d59b96517099487b8f6c7e10db983a3d0cb41bbb5012125c0ba674a2148ab423cac6427998146385a7ba438cc6b5b03f296a9c22855386ac6ce04e46cb809e1efade92c2ea3994c114000f5, 0x9e660518e169e719abba422404e10d620294ee9a03da8ea840b3a157e97690b09522baec7045b79102e89ff4641742f56f5a76710d2b1a057993c387b4004c0000301c7c95c24b97a178002dd5c17642e800007486b12fc, 0x53c1980000300404c2f00bafeb601ed334ec0ec55047a4758865862001a4e9f8310bc00007003016bf0500924209b82604bc48cb8123566e5945c26521ee3db1f8436e60e8f432d06eed404849702e99d288522ad08f2b19, 0xc0700201604c2f062572a843306ea469641b5d0b9d086e7d6fbdd4ee9734c5ccb32f15e652a04c0000300404c2f00b54219a91836ba173a10d33a437b9b32d6a5da6d662cfb5e1b800002006a8691ab908e2aab15a0, 0xdc00007003a6751e9e27670eabdb30396fd7534d87d59e074e706600000c0126e09812f1237265abf050092420dcc1b83a76acb8f4043146091d30e110ae948ab4f6de13d8c8fb14cc955c864280a8691aec0f8571fa062, 0x146091d30e110ae948ab4f6de13d8c8fb14cc94ae00b0c4d5b28b84ca43dc7b63f012125c0ba438cc6b5b05e5b0805bc5880dc854d129d4ed610f781d8df594ed9729281c00000e00600a9dd34a5cb32dc2375f6b9158d65, 0x74c38442ba522ad3db784f6323ec533250e04e839070000ab93705abe41c80000e00604d76521a6602c3126e0ccb60385882781b93b070000038018135d948699a6e09812f1237265abf050092420dcc1b83a76acb8f4043, 0x224c6b5b2153449d93901453a4f0f7a016f16112d81d8bf6e2d30980d57bad528344922076c1a114321ecbdd10e041de44e02a1d000100020040000130169b82604bc48dc996afc1402490837306e0e9dab2e3d010c51824, 0x380100301604c315210e148f5456202d4cd5fd88b9752c2d26e09812f1237265abf050092420dcc1b83a76acb8f4043146091d30e110ae948ab4f6de13d8c8fb14cc949d3406ad945c26521ee3db1f809684719abba4, 0xb3edb5063418d3744e51694641e64a3eb1e61d80000201c00e9a53ba4348f5456202d4cd5fd880ea0748bb41563746f32e60ea0000180e0054d29dd21a47aa2b1016a66afec45b8b4cd0572584ad9799cf3880e2aa85b075, 0x1604c315210e148f5456202d4cd5fd88b961693704c097891b932d5f8280492106e60dc1d3b565c7a0218a3048e987088574a455a7b6f09ec647d8a664a4e9ab6517099487b8f6c7e02424b8138cc6b5b2016f01d5c3804]
private def c_0_6 : List Nat := [0x6e5945c26521ee3db1f8436e60e8f432d06eed40484970213d8c9c66aec6b5b533a42afee5d880e94ee9a07684cd05723aab087bdc39ff03b79adc56c566b1d7339eb216cd3d2aa9a5781048639a81d00000201c00c3a534, 0x65c7a0218a3048e987088574a455a7b6f09ec647d8a664a4e9ab1c625309ade5264b746477876a2c624154ab7fe3ccc0c7a0fc0005ca7b0ec000070030041c29180bd515880b0130c4bf0500924209b82604bc48cb812356, 0xc48dc996afc1402490837306e0e9dab2e3d010c5182474c38442ba522ad3db784f6323ec53325274d58e3129a2c624154ab7fe3ccc0c7a10000001802b4d48f5456202c1693704c097891b932d5f8280492106e60dc1d3b5, 0x38cd5d48aeb0fcde100ba574d745195a6a4616b545621463844291569edbda03423cae9094b184b6aee9308010420c3b0199640443288d81c72843c480220005c8ae1060005c91e10400001802a47aa2b10160b49b82604b, 0xca2e13290f71ed8fc049c66af4ee9a5f707ac2548aeb88155c3f2d8b100448bab1bcd709b68607da0440000201c9bafbd3407a13025e245f8cb812356124dcb28b84ca43dc7b63f086281083730747a19683776a02427b19, 0x9143cd8d6b64ec7bc9e36f1f61f96c2016f162237a9d11b6121025b1312080c80000403801d230b49b82604bc48dc996afc1402490837306e0e9dab2e3d010c5182474c38442ba522ad3db784f6323ec53325275aa2b1356, 0xd50066ff0310280500000301c13c42a6e09812f122fc65c091ab0926e5945c26521ee3db1f843140841b983a3d0cb41bbb50121d18c9c66aea44386a8ac4448058130c428dd30e174a455a7a660229c8d13a442abaee8a32, 0x420dcc1ba6e09812f1232e3d010c51b72048e987088574a455a7a660229d9c3d62a460529d2e95cf71ee30e4028000058130c41c03a32d5f8280492106e60dd3704c097891971e808628db902474c38442ba522ad3d33011, 0x76a02424b8174ce94429156847958c84f33028c70b4f38c4a58d6b6026188386a8a475882d0744cc044d1276029606e05aa53a178721fe695612d320698a62c16a5b80604c0000201c00c386a801604c3107465abf050092, 0x76a02424b813d628dd30e110ae948ab4f486d08f2b1909e6618d6b63fd2d9bc36f1f629992929aff6ec3214005afc80a0000060080700b5f8280492104dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a196837, 0x12125c09eb74ce94429156847958c2ec0762a80211002810607057a59575638140000380100301604d5752355b51efbaec0762a9311c75f8280492104dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a196837, 0x15573d73019bccb91628600280028f5656ce18000533b014d95bd23bc84400c8000060380126e098c6b5b0a0026ab6fb80b55d51cff52ea7748d7e09242012f1232e048d59b96517099487b8f6c7e10db983a3d0cb41bbb5, 0x74a455a7b56ca2e13290f71ed8fc0484970204cf5aad486d08f2b1909e6618d6b6bee02d575473fd2d80a25b5b14ba9a53ba46b30375b8b108dd7d8625c96ec0c80001c00c0100b026ab956d2ea8f7de9a53ba46052c0262, 0x92e05d33a510a455a11e563213ccc0a31c2d3d8d6b601604d572ad4867ae91df7a8e7fa5b0145b096c42019ad0bb01d9c7b7602c0000e00600996afc1402490837306e0e9daa6e09812f1232e3d010c51b72048e9870885, 0xa696055101400003801aeca9d4781b5cb7436febfd6453d68055547a782dd5a83ebcb78d732c5b1aac6b82a85c1668098000040397e0a01248413704c097891970246acdcb28b84ca43dc7b63f086dcc1d1e865a0ddda809, 0x1c22148ab4f09ec64e312938722cc0ce14a40ce85076a1862c16a5b8181800000300471aaa01460ad71b18190014de9b52aab6441ead54bc79fa752e85e19b73766fce374aea1085dabb954db3a9cb30d7223578b6ab43b0, 0x65c091ab0926e5945c26521ee3db1f843140841b983a3d0cb41bbb5012e95d3112474a583006000000805d644dc13025e245f8cb812356124dcb28b84ca43dc7b63f086281083730747a19683776a0248927274ce950b0a3, 0x10ae948ab4f748c658d6b609f4f05baea7aa0100283e2787bc0c860bcaad6c7065176b32c098eade0e1702a7b38064000027aa01432d3a48a2d52a1faa151ac4106500000801804576d8c5ab0570e1940026e09812f122fc, 0xd2d63a4d46b0b6695e4c017d038c08000006f54020aa0ca0000180e00402eb226e09812f122fc65c091ab0926e5945c26521ee3db1f843140841b983a3d0cb41bbb5012449390135d953a9851e06cf910404970228dd30e1, 0x22156c085a009ca7c0800000619405d30a3c9b9f22fc1402490804c097891970246acdcb28b84ca43dc7b63f086dcc1d1e865a0ddda809092e0451ba61c2e9027b1938c4a58d6b610a4f0f78aa7e51bc4b8100c8744b79f4, 0x8a0640000e00400c05d1e06c0429dd47a5c19562910ab60400000365abb005d4eac815c098a01248201b26e09812f123725f8841b9837074ed5971e808628c123a61c2215d291569edbc27b191f6299928195b0104aa865, 0x214d95080f07f6395381955181ece2d91776cc080000060381b010a6ca6ca5aec0175380980f19771d50d8ea6147996afc1402490837306e9b82604bc48cb8f4043146dc8123a61c2215d291569e0e9dad346120f52dabb, 0xdca6c1ea5b57611408000a8f6255186e00003801003b02bb15cd7f06c7180caae02959020aa85c00aeefad90b60000180e4b15c153aa958a0acef5c75a8104000032560fd53aa8b3806400003004bb005d4ea3c0d825a6e, 0xb02dcf03ad91cce9e6a53a5b0976629ff3fb7302280001c00c1b2ec016cb57e0a0124841b98374dc13025e2465c7a0218a36e4091d30e110ae948ab4f074ed5d231909f47a9854e0209895cd8e5716042dd3bbeec2455547, 0x1402490826e09812f1232e048d59b96517099487b8f6c7e10db983a3d0cb41bbb5012125c0ba674a2148ab423cac6427998146385a79c66aeae4f91d24f44ac1fcd355011553ad1ac21714d84500000c075343a40fd542b9, 0x140841b983a3d0cb41bbb501213d8c9c625244ad78bb5986bacc5790c8a851f2818114281502a00000c15d9a5c21b8000030040db49b0553611eb253c53e2dd7566f6c781eea5865dcb441c05b00003801dbfa6960405afc, 0xa696fc2285bac35813929fb404f0f7c600dcaa153e075b36cc15067598a0edc52a0e08ddbd8e4710af6e2810001aad56a74ac34a922a54a141c000003005681b96517089b8266521ee3db1f9830978917e32e048d5849043, 0x70f47ae8dc75d31002ede6ae0b141500001c00c0100b4dc13025e245f8cb812356124dcb28b84ca43dc7b63f086281083730747a19683776a02451ba61c2215d291569e13d8c9c66ae4498d6b65d80d9043e4020bad32581, 0xb60000100301c02c086a8ac348d50d36ac0e8465dc05d747ae8d8e08b685c3dc75d31002ede6ae0b142280000400c075c0a474db5429fb40e1ee3ab18817982280000400c0700b021aa2b0d235434dab0581b11685758cb, 0x6e60dc25e2465c7a0218a36e4091d30e110ae948ab4f08a999ab6517099487b8f6c7e0e9da8092249c90b56109ec64e3357748a4575dd1465380c0c8a1e65c42ddc70bcde0ff46f0dc00001003a474d974c4037779a4b239, 0x1ed8fc04849702d01a11e5330e90e31290fc81a8f2cc0901f80000ea751be6287413696df6c16a6e06843c968d25d83f000d6855c3a00000400c07010a474db5400bac00a94fda070e9b82631ad6c280f793c65abf049210, 0x19c20c001d83af7444000001c00801810d5148e9b5574dc1318d6b61417002f1fe6f16a805d610b412f1237265abf0492106e60dc1d3b565c7a0218a3048e987088574a455a7b6f09ec647d8a664a4eab0356ca2e13290f7, 0x8628db902474c38442ba522ad3c22a666ad945c26521ee3db1f83a76a0248927242d585b784f6323ec53325274125c0b40684794cc3a4a741f8c08808df3144189b4b72c20b0870fc00103080a613812d8838f4200000b9, 0xc0100e02148e9b6a80175801529fb40e1c22d610dd702d50cb0fcb9ee32ca5df5e6f32c70dc0000100301c9b82631ad6c28008523a6c1bae005e3fcde005ea8ac00a94fda03de4f196afc124841b9837097891971e8, 0x6323ec533252754d824b81680d08f299874871894b1ad6c115335a02787bc375fe4b352175a06b816a865b783fd1be6289b49e0b69b91718f0585dab1aae21edc5c6502890ac4de7db1a4c081a2eb2580d0004b60b5f482d, 0x4cd17e6289848e23503420a901d10246405a0000180201c02c086a8ac00a94fa6e09812f122fc65c091ab0926e5945c26521ee3db1f843140841b983a3d0cb41bbb5012449393a674a85ab0d230b428c7088522ad3db784f, 0xa6d4eb545574dc9889e02a570280491f2017582b0afc42013025e2465c091ab372ca2e13290f71ed8fc21b730747a19683776a02424b81146e987088574a455a7b6f6847958c84f3303ed8d6b6b8032c2f3783fc45dd0a5b, 0x1ee3db1f843420dcc1d1e865a0ddda8092249c9d33a542d5855084970228c7088522ad3c27b1938cd5dd231ad6d4e816a915d74c2a45d1b1c7fd192669c06064505b08b71f02b7805a000789718de1140000200603808523, 0x13f746c723243513e812780da0400000200603815010a474d805ea8ac15840d26270e0b55b5c7196e86e32e70340000100301c04291d36d50069313874dc4f0152b8140248f900bac013025e245f8cb8123566e5945c2652, 0xba8aaeb85d558a0440000200603805afc140249083734dc10c51b2d06e13025e2465c7a1b902474c38442ba522ad3c53356ca2e13290f71ed8fc1d3b501213d8c9c66aee9089010d5148eb0d365420a80d534022a4575a66, 0xa46e90490a03d005008847b9ede0cb08f5f8d5b28b84ca43dc7b63f420dcc1d32d06eed404ba52255915c9d2464a3c0d0eea8d6215101a000039a653b42c9ca7e81a0000080700360b99e9b52aa8f50e9e39c55eadd5166f, 0xbbec556cdfe05a00007002a774b96282a0000080184b6369b826372632d64123a609e71805d36a46e90490a03d005295010ac20440d580738b62a101a0000080180e02002eb0e93096c6d3704c6e4c65ac82474c13ce3536, 0x5981b40000200603a9b02aa46ae551588082b515460762cb66ff05b0000081c5b35501680000201c00e9b00ba5412d8da6e098dc98cb59048e98279c6a46e90490a03d00501501aac804166568572a8ac4041550aaddb82b, 0x55779415ddf58c57904db03f41c23608200a00001003a6c02e9504b6369b826372632d64123a609e71a91ba4124280f401405406ab201005a1682dd80ad00c43702d00000a955640dab302d2ce45b81d5386e00000a9552e, 0xa469b827afc140c6db900b0201310808f146d6728e52633592953730487a1c20f738c0dc1d3a474cd59d28141ecd5c70bb522b8fc04b4f092e040d02a05b50e9e0117384415ba625727c80e2a27aa0141f13cb10104302a8, 0x1c00801d36a7948c8803e56eae5515883a498956d2aac8016fe89d68ec60259966763e9971e168c9c04aaf85341040e2a855777d6c850b9e04573548bcab6d4ba6d58c802d85981ca0680000e0060082599610a24996d36, 0x60095caa2b1074a9b2ada5559291d3c2200441c05a550b316281a083796a72e8022001c4a6e09810c5004f096249b9359632090f41c635ce91d33ae760068000020074da9e2b7a464415681aac2c1408e6f5c375008800, 0xab6442aa5e3214c15740380b59bd6601ac0f5395381100000807003572a8ac453655b4aab201103816d6a561c0fa4d6701100003801802572a8ac40115b074a9b2ada55592918380b4aa16601ab38106a72ec0640700000e, 0x59d50c18800004038018380b4aa1662c5bb95a2b791046ebb175113bcb5e582ab553f586ce2a705a00001802a5559291d37ab6e70882ecaa8429828380b59bd66607ba4a9c33d4e038000070030054d956d2aac948ce9011, 0x48813a762180302a8c650106d73cec5809b25c00280000400e9b52355b592950110380b4c72c406381d7702fba82f88853c02200001802a6d48cc72a75520bd6fddfacf5fc282bfb000bc000020074da955235b2142ff39c, 0xa6d51c2104b1f4cb99da26a5d4d29d9963c2c619689d09aa682488512859d7a34773f7a0042fa76cbcc7f23c66ccc314092326088ccb552f0dc5c5b5fbd20829182a5c96e2951d3aca8dd639a1428ac74f55d9261f5b3563, 0x4c42a81b5cf5cc0c8152e4a555954e00500000ef35e22200c80000e00400e9b011a5d51efbd3ba460141152cb70b32b457906c2a823865ac6440275e6566014000020074ba91afb46e0880000201c00c08df700b7f44aaf8, 0x5f8098118ba1f2d5dc537c17ac284b3442d009452baf148c9449b071fa404bcb81be8282fb82a6f14aab2937538ac74f07d6cd58d2204e8f87bc5525e06cd32c426740e9365f01100003801802a6d48c08d3ba697dea3805, 0xa46bbef2110abb4f008aada54b142d0130b75845f69335981c0880000400d56d30a6d4aa91b9c06204f03ad40260000100e0074da91aefbc8442aed3c00a461cd81f03610c51a1e752e0c50b23516eac6fb136662672b5fd, 0x5cd7369b52355b592952c50b4b6703a2d5bea9ea702d00003801003a6d48e9a1d255b5929502d06381d7702fba82f88853c0260000180e004bbe9b523bc84429e55d022b929a1d255b4a816831c0e0bc5f01100000c01536, 0xac8aa155db005a000070020074d808d3b55b4aab2523a780a8c702d0b781eb0aced260a80000e00400e9b011a76ab695564a466385f05b05a000010387580a8000030054d80882da5c0a963db8022000018025de04d72011, 0x98c680d39b23009afe01fc2c08c7cb336a8264648d7cac88dd81ae034001772dfb615395386000000801838bb8a9c88561baba189685000003801d3b05b4d956d64bb6106bcab95456702080053eacace04100000e9b2ad, 0x38010030340469dd36a462d4152b9544442bdd7007d79416ac6054000070020074d808d3b55b4aa91acc0544411b83e0340680000200603a9b53b55b4a966564a460b42085031c180e901a034001c4a6e09ebf050043, 0x752e0c50b2351609811b131743e5ab8a375637c80b33133959be0bd6145e5c0a0e5d0258128a575e0f9360042794ed56d2a054b1009b8a6885a0523252939683456403416849b071fb7d1515707e0aac2f8c3b1d6616d813, 0x74d809d3c0234ed56d6403416a91831c0e2f81782a00003801003a6c0469daada540a96256403416a91910bcaba15ad7faceafc09831b0175170813000038010030234da91910bcaad402918bfa2817e21e73607c0d843, 0x66606c50b13646bf05038313210d458bacac28efa0267563246bb7c1f208c6fb572022f5850962f2095c0b7114aebc088140140140000301c00a9b5230234ed56d64a540682d013a780a82dd6117da4cd66070220000100e, 0x7c8e6c8c21e1460998d5fc03f96811e161f2ccc50b540eed5c4cbab6f82f72b0df614e284b09304ad11838a52d03f5d7bfb1485499281100000c02ad9bfc0daa5b053599bc8800a00000c01536a46015cd91843c07efeba9, 0x550a9c2e29ba94e1ee3811ae0b1edc33c5989b827afc14002c2184c7364610f0266357f00f823c2c3e5998a16a8264d18c91af9590a8480260000180501cae6b3d7f570adac753a5f2afe908344dc13d7e0a00161cc2184c, 0x7563246bb7ccac28c7c8df1ba3711aa3b6af0d85eb8a474c29cb896126295a230775e5a07e8a47e6c94a902a0000156faa75555feb105903400001a2d57214d6fd7f5a8b440980fa8a0500000301c00802ab9afeb46e6262, 0x5c8eaac256c3dee1cffb9ebcd6cd732b35556405b27a41334a6a06305a00001003a424ad665b8a3cb1da0ae4755799c382d00000c072b84c4e6c8c21e03f7f72d3a966606c50b13646d517e0730bee0c4c843278714e08ba, 0x174ee9a02d03b4de982e405a0000700300402c0853ba6948436a9b5434cc9581657f62016df75f8280492104dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a19683776a02424b8109ec64e3357635ada8f341, 0x1ee3db1f843140841b983a3d0cb41bbb501244816a7274ce950b0570214cdd204f632718948854626f64a1811c60be91d43be4b62bfab90c8a78d0590816a3c184e005e0000180ea434cd5081657f622c234105e00007010, 0x3d0cb41bbb5012125c09fa146e987088574a455a7a540aedbc27b191f6299929c6252c6b5b5bf0c57c83e15cb0838c99ab880b681fa1902e47bc144ba050000010030174c095a6e09812f122fc65c091ab0926e5945c2652, 0x2787bc3c98108b01417800006059d0abf06000001810a434cc0592b03a0a16c2bfa86058140000040380180b2560b40801d05f6054fd215996aa980925f82810826e09812f1232e048d59b96517099487b8f6c7e10db983a, 0x97891b932d5f8280492106e60dc1d3b565c7a0218a3048e987088574a455a7b6f09ec647d8a664a4e8180724aca6ea5db86ad945c26521ee3db1f8092249c90b05738cd5d8d6b605f612d55c0570a0d123783fd682c84de, 0x74ed5b784f6323ec53325274d5b28b84ca43dc7b63f01244816a7242c15da034238cd5d8d6b65068926f1819103b4b69a97b221e0a0c87790b00a815000008070030164ac16828a54a8408533a420595fd8853f72d3704c, 0x6de13d8c8fb14cc949d0300e547816815b54d06b62dbb661c55560702a0000100301c9b808533a4202c95828a540595fdcb6f16e19686a5f8280492106e60dc2604bc48cb8f4043146dc8123a61c2215d291569e9594dd24, 0x4626f5a0c947546049e1ef70f71d72554bccb991d296b213853d2479a517c77809000038018020160a2952a10214ce9092b02cafec426e09812f1237265abf050092420dcc1b83a76acb8f4043146091d30e110ae948ab4f, 0x4dc13025e2465c091ab372ca2e13290f71ed8fc21b730747a19683776a02424b81146e987088574a455a7b6f09ec647d8a664a719abba4224c6b5b02d42c9c81452aa3ca6d5093a02c0c15f872b976214f82f3fe96c0adc0, 0x68ccb8b3820092135a3de85348617a008326e7d38330366699c7b5f9368f113b3602a0000282a096024cb33b1f47859701500000c010100174cc04d615374a80ed42a86b600480000400c07010a434cc0592b5f828049210, 0x50000019102140900000300a038192b94c48b40a53ba697dc0683d5cc06af05de16d5bae68aaa8ea6dc3dc302abb29081d57f596c42b80280000180e57298abfd8e570054505fd6762507d118630cb42589210a2544e935, 0x864f0af0ba7563246bb7ccac28c7c8df18a8edab8bd714c284b025688294b43af148c961115219b0780d00001c01401ab94c40c80522d0294dc95824ab6a6eb093603581ef05dea777dc1eb9e15405414014000014202ec, 0x962144a89d26ad1997167092135a3de85348611a2f4010e7d3833071f8a11e0c566d141138cd89c0900000503412c0489d32d7f59dde86c40680000e006ae6c45cb4c4e6c8c21e03f7f5d4b3303628589b236a8bf1c1899, 0x666285aa0993463246be560908541500000400c070054c405354387bcd58a91ab9a6f5840b2aa0481c703d3ba681d620028000014070034c5aa1c3ab9b8171e202e6a67486e8abf16d72ec401a1417f59d8941f44618c32d, 0x2caa812014000014076a8ac48b415607bc177a9a2dd5b7744150000060380100545a98b54387ac4ae55380d02eb514cd39b10b715c5d1b50be5635aa750cf16626e09ebf05000b086131cd91843c0998d5fc03e08f0b0f9, 0x13268c5d0c91af9587ca3b42a1201780000a17b54562050aa01602a05a002ee5e059c0a80000e00b4ec3ac4005000007005005aa2b15c0b8e0f1735d1b50e79c4024000008028034c405354523ac4e1ef30280541c40bdc3, 0x380180200a98b54387ac548c1c2b91c962016d34b54aa1c43a7b714e95d83105a000188a0bfaed84a11806e0c4000051702141b80000a00c2f02f096024cb33b728d881880000ae6c8c21e03eea5998a1626c8daa383, 0x66c0e80000e0054ee9a2e6ba36a1cf3880620000180e00a051316a870f762f3562572092e182da68034140240000081c2a80b4e22dc2cc0620b400003004015316a870f5895c82405a0349105a711671d3db8a74aec18824, 0x1bed5c240bd7148598539712c24c52b4460eebcb40fd1484659295a0780000280301c1799684b1242140489513a65afeb3b1283e9ca2f804012426b4763059d97362534020c9b465e8899981b34e0e7daf9bc71f2911e230, 0x1747fb2b0a304ceac648d76f83e4118c06ae1205e80c61424ce4b0781a3f4463fb78e3c81f00000a0382f2bb03a0e9cd91843c07efee5a752ccc0d8a1626c8d7e06f70626421b78346a2c5d656146099d58c91aedf07c823, 0x68ec603485829459d973625341080419368cf957a21844ccc0d9a7073f8a1c7af35f43151e0e237f13a538c616220e120240000140705e576075cd91843c07efee5a752ccc0d8a1626c8d7e0a00f61bdc1899086de0d1a8b, 0x6d5fec70340200841080001c014018020280e15ca62d5148eb1387bcd76012537ac20c55405abb8e22ce3a7b516e29d2e603aaeee05260bc391d083ca900f99684b1242140489513a65afebb66762507d3945f09cc2484d, 0x7098a9b821062075760365d753ac72b80336729ddf707a054555d8a8ee1d4d81900000c01032b7147ad782e5b6441c4031000038028030044ae9b8320280e15cd81a68ae15405a74f4e81081db708ddc40210000169baec, 0xb8e0440000301c0155cd8e5716715353b07a0541f0000060d2e1a5a1540f00000506d52c1a0006ccc1496e9bcdee81d967b0620c400675d17a6f3b679cee0c400005006441c3e8625a0840000201c01401824064ae6b7014, 0x38028030040501c2b94c55b812032032086ec011b71a2c17388764a9896d3ba680341eafb0680f163adb02a5102956557004400002006014070144c409010dd8cfa064190380635881a03c03abb01f2ebb034d00882d, 0x4014018140709880883e256a9eb0ea8536086ad811000008018050220501c2b94c40bab138754f7980980d02e0b41f00000600802814bb00c81c262ac40f15380d2440b5c4013b70bb00e81300000c02a9b072166bf82e, 0x570044000020060140a0384c40f809ea8ac4e1d53de601a05c168130000080280307c0501c2b94c4101c381302600001805d26a6c2cd7f5d8358330470800000100300a0501c2b9256a9eb0d5ad50a6ead8595d15fc1f000, 0x5d20540000300a03a9a00d07ab980b2a159f5bd5f830b10bb159d90028000028030bc2a80980000400c0280e4c4ae40a03802204eb75e0bbc0900caa60654ee9a5f707a2d96edcd15551d4db870780557652103aafeb2d88, 0x160bc1e000bc177acaaed0600000180501c0d0a5d620640441e013b8f4f00c80abbc14c0a02400000c0283402652c1e0320237600a81900000c0100501c0d0a583fac571e9e014550169c45b803ab32b7d7959ea7e9d581, 0x60081229bcce0e0110210637633e8310004b582831cdeecb45831000008298540440d6dc02200001407003064046b1034296092d00300157601e2a62454ec272b30480000100300b58ad9b88bb96e159acc09c0359e0a0, 0xa1e104002eb6820f800005007aa2b1011ba2baec8341566eaaf338706a0000180200a03b54562a460340b2a107b4d16edd15d6b6eb459857ed06c4031000038f1de00a74d05b2ddba209000003048a6c1880a45a08811000, 0x40fad35bc03a9b827afc14002c3d843098e6c8c21e1460980fe5a142d50379a837ceac648d76f836c6221a1d70c4630cf45610a26012084001cc3d408400002dfd1f44618c04b12a2749ab2e4e6a5da3a9a00e9c12326d, 0x230e6c0fa6e098c6b0b3331339590f0a06a8df1d58a109ebf0218260477f07cb571462f5850c937c6a01f5a6b780746d8c41ae86a189dacb41be91ea80f6108228511d61404596a81a108006b2808140006b281411400005, 0xb3e0fad3269b6749d675bc84c076b7b0959f75c20a6e09ebf05000b086131cd91843c28c1331abf807f2d023c2c3e5998a16a8d5c4c9a837ceadbe04acac36c5e8c4614258bc8257021085297d75f0fc520420000140100b, 0xac4109545235f369822d9cae0a856633c14002c178450000080180501c08b54562084be6d32a853aeaabeb8703b79a2019eb8e0a8228000060080280e04409354562a460469dd34bee0341eaa102c0c6ce0355cd799c3da0, 0x5f369ade01d08a141c3da156b75d535db058ba5cd02c00003ae05e6b8f1002800000603802d6253aa7dd5597b34e1d67dc7a74d402280001c01401822049aa2b104208b606e029d0e2ea9c3de605a10800002006014116a8, 0x603808822d5148eb10240840ac38dc00594ec0683d54205822b87bcc1417356806aafec40220000140700300548d50dc0d5158808da009d67d5983ebad6f2132cfade1140000e00400c0282204810815871b81aa2b1011, 0x20500e6075364d80514b02b7600a00001c014018220020c895d370234eea38145364daef14b0157600a000004014195370221781252a0380740083608e0040000500603895a9b26d58409da009cacd4fd3b04800001005, 0x5f828008043098e6c8c21e1460998d5fc03e4472d023c2c3e5998a16a8e4506357132eadbe04acac2f5c530a12c5e412b8114a7b1d7a464db2e40800001c046f35c70a0b9ac056806aafec401c000014018222574dc08832, 0x70f798146070e20e1543880556a17301000000c02802a46a86d003009d67c38a9f07c0e2d30314d36cc0e000006008070050444ae91ea8ac205950d54a6e0440e387b4013acfa9f07c0f6d342603b5bd84acfbae1053704f, 0x17a8910eb9792c294e23af8702900e00000601401387ac40e016aa7ac20500000e00a00c010110444ac0a6a80216069a5aab80a7f03da00e2e1c1c5e6550e22dc5795980400000300a0081112b023aa291d615420402f01c, 0x960244a89d32d7f59db945f0a51a3b186c4d181126a0280013829a5729e526d1404400002ac65996d5cd91843c07efeba966606c50b13646bf1c189908668cd7a8b175958518267563246bb7c1f233011a15180d5e15b8a, 0x200500e534b021780084753a0901200000b5881a3aa02609000002ba0b7c6b0380380000700200a00e9a58102004754523b55702b105e53f681c3de6028aa838a2d532bb96a5615b95be9ca9db51641662e758d55ebb81c, 0xa74ba41200000601733b6660aa6e9e1106b8085bf6711504140c80000a038018100280900ca9b0b34f2df9105d178c0a00001c014018240280400e03fa6960408d62296a7e9e5a00326396fb226f6b455fd8603200007005, 0x10a56c9c1677d6090000050060540085e06405008d2131d5bc1b2e008e04ca5da00780640000301c014190140200440cd6206852c1fdc7b86a9eb080d5f2aa01202857663aec01502a000015b8acab1d4ed7005000002d33, 0x17c0f0008000060080281902a0042f032028045b329b08e1103eb2c06d73dce69eaca0913704f5f828005843098e6c8c21e04cc6afe01f0478587cb33142d504c9be19235f2b23142a68a4a019000016febb61284603c056, 0xe0893501500000802801d515880a010070a9eb080d5f216ad333c5982800582f00800001805002441ae0046fce1c10dd46cc2a00080000a0400cd620680041faa854e0340080000a05400832020046b103407e04d53da0, 0x4ec0553704f5f828005843098e6c8c21e1460998d5fc03e4472d023c2c3e5998a16a8e4504b57132eadbe04acac2f5c530a12c5e412b8114a7c5d7a6a49b30008800006040022eebfa3e88c3180962544e93565ca51a3a9a, 0x803eb152cabb48e9e69308e0e5c4036ba0b76e781000000800805070305545dc0080000100300a0400a001d5148eb100455558406af9ba2045c38170e2a6516adc0020000100500600691810008aa806ea8ac2bb808d95, 0x3ed51d58bd43cdf18d6166662672b0a109ec284b02514aebf2d04a2f2e05c51117220501c00401f58a9655da474f3498477100d80e2ddb9e0540000349a7c55ca6a4173000a00000a04005071d5005c8a01100001401038, 0x4eb2277496328064006a8080054000050040441c00401f58a918400080000885302a0440000200a0557703800803eb152cabb48e9e69308ee201b01c5bb73c0a80000a00805afc4dc130218260477f07cb571464605039b, 0x9e461cd81f63585999899cac281aa37c756284518bd6145e5c0804416258128a575e445c8a6a5dc0445217d6e2e28d10c91ae85516815ac4304602a7b8e2f94cad45b94e6e8da85f36a8d78ca8710ad2aa1f02473de2cc3, 0x70ebe5315a0b02a7c0880000a00807d62a4799c10810000010298100080000280101c04005071d5171eb10c1020000010050220100c80a0e20ba918175540100000e00401400afc01687b2d26e09810c13023bf83e5ab84a, 0x38008020060140200a0e3aa2e056270ebe460a624ed69ade2b503b76d7056f02e0a0000040162800885a0320bc1380000a05d6669b0b4d9ab101900001400abb5894e80b8000040140180eb716bd535b346faa2d3562, 0x702e2888b9145abb80a27602ae1c0a00000a00c0200b5f89b82604304c08efe0f96ae28c8c0a073607daa3ab17a879be31ac2cccc4ce5614213d8509604a295d7e5a0945e5c0b8a222e44080270140a3542ee70e0513b028]
private def c_0_7 : List Nat := [0x42a688020280a60500882703203eb152109148c2cdb3220bb1755bfba8b800200000a00c1405300802d7e26e09810c13023bf83e5ab8a3230281cd81f6a8eac5ea1e6f8c6b0b3331339585084f614258128a575f96825179, 0xa00c070530097f48c09476c0440c837a4216ad980fac548c2c9105d8baadfdd45c00500000100a460429675de204b23ed016000028020060393704f5f828005843098e6c8c0266357f00f823c2c3e599b541323246be56, 0x70e3015390bb8e2f94cad45b962003539ba36a14eaf9b096a81d33c0d632a90d777766c16414678afb4c00338fe0180000200201429838028072b12a854f7708581400000c02667d50a6e9e01306c0706b024b9c07000002, 0xb8ee1d315a0adea7d705700280000180e00400402804bfa4604e8491243e84ab1826aa69a3b2d09a64c25b2ebd0cec4a1963c2021981786e38a003a7010a59d7a39f5f4bcda013876c1582981445abb9352940449d80ad62, 0xbfaed84a1180ac2149c00b0280e0035c7bb8179542a601f58ad7d2308e0641b5210080000a0060097f48c09476c044080370b40180000201c01401804bfaed84a0562302149c00b00c02838ea8b815897cda6b780dc0b81d, 0x6605e1b8e280084ada00c075abe97985876c0e02d2a8bb8bbd6280bb714aa8f5af2361ac6529b5c9586c081648c389589334aaf15d51b01d80610c5210cf425180c54feefa878294c3202720832480ec0300000a00807004, 0xa780296c60745ac880880000400c0280e00201095d2aa3ca6eb0aaac0e02838dc0b8eb90080000040380280300212c04dfd13ad1d8c32d09a2557c29a0922144a1675e83e8cb33bbd0d89cfb2e01001d3838f478cd849193, 0x6c40219862868e214b3af473ebe979b4012464c0212b0b0ed97780ba740454dd611c4050058000060080280158abbc0212b180161552a1c0e02ad52e4ba34c06c87a5cc075e385d37f5c2c72b10280000280300401095d23, 0x5cc075e385d0f75c2c72b1016000018050084ac38e0745ab5153b22ac3aa0058000060380280425601805dc70e381d16ad454ec8ab0ea800c00000805006018080091f412c4a5fd630cb84ede812abe14d33b092cb426996, 0x9e1180ec9d66980180000e0060080280100c4610f39b03e06c21ba970628591a8b75601095b7c1817f57e026046c4c5d0f91ae32599899cac68c0800ba7971d4da39386bbd62d6192caa95080cc0e02ad52e4ba34c06c9be, 0x6f83e4118df180d5c808bd714c284b17904ad11c0b7114a5a1d78a464a02c1c05a5517711c9c35deb164b5b8a5547ad79c935e3294dae4ac360522016018ac508a5578aea80906c2787be90867966568629f885f2e4c2a61, 0x6038008060084ad62d2aa3ca6d72387b02ea95880c000014018060084adc3d614c56802729f0160000100e00a00c00804256019cd91843c07efeba966606c50b13646bf05038313210cd1a8b1757d32b0a304ceac648d7, 0x1a0340000b002bbc0800000c00405ae40180000200ea7602c0000401d4d0030000060140212b00c02f33ea860aabdae0216fc031b1e0745ac880200000a00c0100601799f5402155e010958380b4aa0065d501800001005, 0x43c07efee5a752ccc0d8a1626c8d7e0a00f61bdc18990864f0af28b17406b2b0a304ceadbe0f904636c62b571d62f5c50d119ac2a110962d0d100a80000202c0685545aa9c0a0000080141e812000010075f702200002005, 0x92135a3de863059d9729a326d897a21846801c0439f4e0cc1a02fa71f8a0d98d937e8f2230cd18b140050000200040580d0180140100300c0480887101509ade114a46aaad32c5ba2b9a9085dae0ac6cc2cfadf639cd918, 0xa013643b007000030030010160081c5d1b4cb7562db300c0000880602400c0280c00202c0800d00405005071a47746d342603c452de2aa5ccb169085dae0ac6cc58e59f5bc0ab2d0962484280912a274cb5fd6762507d2f8, 0xa42bfab784e53749c031360aacb42589210a0244a89d32d7f5db33b1283e97c0203a612426b47bd0c604087f2ce5919729a03064db13fd5e886117807010e7c3090e3c8cc17d38f6be5e0d31b647926e46b363a8870b9a27, 0x146099d58c91aedf07c9c30468e46e35794c2f5c504644a4391b30a72e258498a5688c1dd79681fa292113f315a30890c589a022c03800008008068050160040800301c04806011a5c0595080a070a9ed9942b30ac6c42bf, 0x1a014010040060040581001c0480880a00c0e153855b674b8a129b5420589b598aae52d5884eb1004d5fd215fd5bc03b9b2308780fdfdcb4ea59981b142c4d91afc1401cc2fb8313210c8893c7c8705458ba3de815efe56, 0xc0040580258e0040000300800a9700200000408005ab80040000100600a960060000040780300000806010016004068030140e15380600eb16dc51eb5f5951b942563a782759c0faa85b353c06804c00800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 746529 842400 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2545 110 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 842400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
