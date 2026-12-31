import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13)]
private def cube_s : List (Nat × Bool) := [(43, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 104096) = true := by decide
private def sub_pt_0 : List Nat := [0x7c3630006e363000730630002f063, 0x4947101c02d18b1803a08b00075463, 0x49a710005d8710005d6710005d4710, 0x51c7100059a7100051a710004da710, 0x5a271000520710005de710005dc710, 0x526710005e471000564710005e2710, 0x5948100051481000568710005a6710, 0x55a8100051a810005d6810005d4810, 0x5dc8100059c8100055c8100059a810, 0x564810005e2810005e08100051e810, 0x568810005a681000526810005e4810, 0x556910005d491000594910002d4910, 0x59a9100051a910005d8910005d6910, 0x5a2910005de910005dc9100059c910, 0x526910005e491000564910005e2910, 0x526a1000564a1000568910005a6910, 0x560b1000520b10004e0b1000568a10, 0x5a6b1000526b1000564b10005e0b10, 0x5e0c10005a0c100051ac1000568b10, 0x564d1000568c1000526c1000564c10, 0x51ee1000568d10005a6d1000526d10, 0x564e1000520e10005dee100059ee10, 0x526f1000564f1000568e1000526e10, 0x5270100056501000568f10005a6f10, 0x458618004d461800569010005a7010, 0x49c6180045c618004da6180045a618, 0x564618005e2618005a26180045e618, 0x568618005a661800526618005e4618, 0x558818004d88180045881800556818, 0x51c8180045c8180051a8180045a818, 0x564818005e2818005a28180055c818, 0x568818005a681800526818005e4818, 0x5569180045691800554918004d4918, 0x55a9180051a9180045a91800458918, 0x5a2918004609180045e9180045c918, 0x526918005e491800564918005e2918, 0x59ea18004d6a1800568918005a6918, 0x568a18005a6a1800526a1800564a18, 0x5a2b1800560b1800520b18004a0b18, 0x5a6b1800526b1800564b18005e2b18, 0x55ac180051ac180045ac1800568b18, 0x5a2c1800560c18004e0c1800460c18, 0x45ed1800568c1800526c18005e2c18, 0x5e2d18005a2d180051ed180049ed18, 0x4e0e1800568d1800526d1800564d18, 0x5a2e18005a0e1800560e1800520e18, 0x5a6e1800526e1800564e18005e2e18, 0x564f18005e2f18005a2f1800568e18, 0x5e3018005a301800568f1800526f18, 0x594520005690180052701800565018, 0x51a5200049a5200059852000596520, 0x55e5200051c520003dc5200059a520, 0x564520005e2520005a2520005a0520, 0x568520005a652000526520005e4520, 0x458720004967200045672000494720, 0x51c7200045c7200051a7200045a720, 0x5e2720005a2720004607200045e720, 0x45692000568720005e472000564720, 0x55a9200051a9200045a92000556920, 0x564920005e2920005a29200045c920, 0x568920005a692000526920005e4920, 0x51ea20005d6a2000596a2000516a20, 0x5a6a2000526a20005e4a2000564a20, 0x5a2b2000520b20004a0b2000568a20, 0x526b20005e4b2000564b20005e2b20, 0x49ac200045ac2000568b20005a6b20, 0x4a0c2000460c200055ac200051ac20, 0x5e4c2000564c20005e2c20005a2c20, 0x45ed2000568c20005a6c2000526c20, 0x5e4d2000564d20005e2d20005a2d20, 0x45ee2000568d20005a6d2000526d20, 0x4a0e2000460e200059ee20004dee20, 0x564e20005e2e20005a2e2000520e20, 0x5a2f2000568e2000526e20005e4e20, 0x526f20005e4f2000564f20005e2f20, 0x5e3020005a302000568f20005a6f20, 0x5a702000527020005e502000565020, 0x59462800554628004d462800569020, 0x4da6280055862800596628004d6628, 0x5e0628005dc628005da6280059a628, 0x5e462800564628005e2628005a2628, 0x59482800568628005a662800526628, 0x51a828005d882800596828005d4828, 0x51c828004dc828005da8280059a828, 0x5de8280059e828005dc8280059c828, 0x5e2828005a2828005e0828005a0828, 0x5a682800526828005e482800564828, 0x5dea280059ea2800596a28004d6a28, 0x564b28005a6a2800526a2800564a28, 0x51ac280049ac28005a6b2800526b28, 0x5a0c28004a0c280059ac280055ac28, 0x568c2800526c28005e4c2800564c28, 0x5e4d2800564d280059ed280049ed28, 0x520e280049ee28005a6d2800526d28, 0x526e28005e4e2800564e28005a0e28, 0x568f28005e4f2800564f2800568e28, 0x4d4730005a70280052702800565028, 0x45a73000596730004d673000554730, 0x5a2730004e07300045c7300049a730, 0x526730005e473000564730005e2730, 0x564a30004d6a3000568730005a6730, 0x5a2b30005e0b30005a6a30005e4a30, 0x5a2c300055ac30005a6b30005e4b30, 0x5a2d30005a6c30005e4c3000564c30, 0x5a2e30005e0e30005a6d30005e4d30, 0x5e4f3000564f30005a2f30005e4e30, 0x496a38005e5030005a3030005a6f30, 0x5e4a38005d6a3800556a38004d6a38, 0x5a2b3800460b38005a6a3800526a38, 0x5a6b3800526b38005e4b38005e2b38, 0x460c380051ac380045ac3800568b38, 0x526c38005e4c38005e2c38005a2c38, 0x526d3800564d38005e2d38005a2d38, 0x460e380045ee3800568d38005a6d38, 0x564e38005e2e38005a2e3800520e38, 0x5a2f38005a6e3800526e38005e4e38, 0x5e3038005a3038005e4f38005e2f38, 0x5e4a4000564a40005d6a4000527038, 0x5e2b40005a2b40005e0b40005a6a40, 0x460c40005a6b40005e4b4000564b40, 0x564c40005e2c40005a2c4000520c40, 0x5e2d40005a2d400049ed40005e4c40, 0x5a0e40005a6d40005e4d4000564d40, 0x5e4e4000564e40005e2e40005a2e40, 0x5e4f40005e2f40005a2f40005a6e40, 0x565040005e3040005a3040005a6f40, 0x5dea4800556a48005a7040005e5040, 0x5a2b4800560b48005a6a48005e4a48, 0x5e2c48005a2c48005e4b48005e2b48, 0x5a2e48005e2d48005a2d48005e4c48, 0x5e2f48005a2f4800568e48005e2e48, 0x5e2b50005e3048005a3048005e4f48, 0x5a6b5000526b50005e4b5000564b50, 0x526f50005e4f5000564f5000568b50, 0x5e3058005a305800568f50005a6f50, 0x5a705800527058005e505800565058, 0x564d60005e2d60005a2d6000569058, 0x568d60005a6d6000526d60005e4d60, 0x5e506000565060005e3060005a3060, 0x5a2f6800569060005a706000527060, 0x526f68005e4f6800564f68005e2f68, 0x5e2f70005a2f7000568f68005a6f68, 0x5a6f7000526f70005e4f7000564f70, 0x565070005e3070005a307000568f70, 0x569070005a707000527070005e5070, 0xb1062010a9062010990620109106201, 0xb5062010b486201099462010b906201, 0x9988201091882010b5462010bd06201, 0xbcc82010b9882010b1882010a988201, 0x9c4a2010944a2010bd482010b548201, 0x9c4c2010944c2010ac4a2010a44a201, 0x9ca22010bd8c2010ac4c2010a44c201, 0xb4883010b5242010ace22010a4a2201, 0xb5483010bd083010bcc83010acc8301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010bcca3010b48a30109c8a301, 0x9c8e3010bd8a3010bd4a3010b54a301, 0xb50e3010bcce3010b48e3010a48e301, 0xbd8e3010bd4e3010b54e3010bd0e301, 0xbdaa3010bda83010bd663010b524301, 0xaa0c4010a20c40109a0c4010920c401, 0xbccc4010b48c4010ba0c4010b20c401, 0xbd4c4010b54c4010bd0c4010b50c401, 0xacd04010b4904010a4904010bd8c401, 0xbda84010bd664010bd904010bcd0401, 0xa24e50109a4e5010924e5010bdaa401, 0xb50e5010ba4e5010b24e5010aa4e501, 0xac525010a45250109c525010b54e501, 0x9ca25010bd525010b5525010bd12501, 0xbd665010b5245010ace25010a4a2501, 0x9a50601092506010bdaa5010bda8501, 0xba506010b2506010aa506010a250601, 0x9c526010bd906010b4906010a490601, 0xa49260109c926010ac526010a452601, 0xbd126010b5126010bcd26010b492601, 0xa4a260109ca26010bd926010b552601, 0xbda86010bd666010b5246010ace2601, 0xa25070109a50701092507010bdaa601, 0xa4907010ba507010b2507010aa50701, 0xb5507010bcd07010acd07010b490701, 0xb5127010bcd27010b4927010bd90701, 0xb5247010bd927010b5527010bd12701, 0x9c928010bdaa7010bda87010bd66701, 0xb5128010bcd28010acd28010b492801, 0xa4a280109ca28010b5528010bd12801, 0xbdaa8010bd668010b5248010ace2801, 0xb5249010ace29010a4a290109ca2901, 0x62883110bdaa9010bda89010bd66901, 0x62c8311082883110728831106a88311, 0x730831107ac8311072c831106ac8311, 0x6a8a311083483110734831107b08311, 0x72ca311062ca3110828a3110728a311, 0x73143110734a31107b0a3110730a311, 0x939431108354311073543110b314311, 0x7b16311073163110b4943110b394311, 0xb356311073563110b31631109316311, 0xb3d8311093983110b3d63110b396311, 0x828c4110728c41106a8c41109c1a311, 0x730c411072cc41106acc411062cc411, 0x83cc4110834c4110734c41107b0c411, 0x9b16411094144110939441108354411, 0x9bd641109b9641109b5641107356411, 0x8b145110941e41109c1a41109b9a411, 0x8b1651108c1451108b9451108b54511, 0x8b1461108bd651108b9651108b56511, 0x941461108c1461108b9461108b54611, 0x73544190b31441907314419093d8611, 0xb3944190b3544190935441908354419, 0xb31641907b16419073164190b414419, 0xbb564190b356419073564190bb16419, 0x9b984190b3d64190bb964190b396419, 0xbb9a4190b39a4190bbd84190bb98419, 0xbc1e4190b41e4190bc1a4190b41a419, 0x828e5190728e51906a8e5190628e519, 0x730e519072ce51906ace519062ce519, 0x7354519073145190834e5190734e519, 0x9b1651907b165190731651909414519, 0x9b9851909356519073565190bb16519, 0xbb9a51909b9a51909bd85190bb98519, 0x73147190bc1e5190bc1a5190941a519, 0xbb547190b3547190835471907354719, 0xb31671907b167190731671909414719, 0xbb987190b3987190bb5671907356719, 0xbb9a7190b39a7190bbd8719093d8719, 0xbc1e7190b41e7190bc1a7190b41a719, 0x62d06210829062106a9062106290621, 0x7b1062107ad0621072d062106ad0621, 0x7354621083d06210835062107350621, 0xb316621073166210b35462108354621, 0xbbd66210b3d66210bb5662107356621, 0xbc1a6210bb9a6210b39a6210bb98621, 0xb39482108354821073548210bc1e621, 0x9b1682107b16821073168210ac14821, 0x9bd68210b356821073568210b316821, 0xb3d88210b39882109b988210b3d6821, 0x9c1a8210b39a82109b9a8210bbd8821, 0xac1e82109c1e8210bc1a8210b41a821, 0x62d27290829272906a927290b41e821, 0x731272907ad2729072d272906ad2729, 0x83d2729083527290735272907b12729, 0xab947290ab547290835472907354729, 0xa41a7290ab9a7290ab567290ac14729, 0x9bd8929073569290939492908354929, 0x7352831072d283106ad283109c1a929, 0xa3d68310ab5683107b168310a354831, 0x9ca09310a356931073169310a354931, 0x6ad2839062d28390829283906a92839, 0x7b128390731283907ad2839072d2839, 0x7314839083d28390835283907352839, 0xab5483908354839073548390ab14839, 0xab568390735683907b168390ac14839, 0x73149390a41e8390ac1a8390a3d6839, 0xb4149390bb549390835493907354939, 0x73569390b31693907b1693907316939, 0xb3989390b3d69390b3969390bb56939, 0xb41a9390b39a9390ab9a9390b3d8939, 0xab54941083549410b41e9390bc1a939, 0xbb989410b3d69410b31694107316941, 0xac1a9410941a9410b39a9410b3d8941, 0xb55e9410b41e9410941e9410b41a941, 0x5a10200052102000421020003a102, 0x53902000439020006a10200062102, 0x6d10200065102000641020005b902, 0x3a1820006e1020006d90200065902, 0x621820005a1820005218200042182, 0x53182000431820003b1820006a182, 0x439820006b182000631820005b182, 0x65182000641820005b98200053982, 0x6e1820006d982000659820006d182, 0x642020005ba0200053a0200043a02, 0x6da0200065a020006d20200065202, 0x5bb0200053b0200043b020006e202, 0x65b020006d3020006530200064302, 0x543820004c3820006e3020006db02, 0x4210a0006e5820006e5020005cb82, 0x6210a0005a10a0005210a0004a10a, 0x4a90a0004290a0003a90a0006a10a, 0x6a90a0006290a0005a90a0005290a, 0x5b90a0005390a0004b90a0004390a, 0x6c90a0006410a0005410a0004c10a, 0x6d90a0006590a0006d10a0006510a, 0x5218a0004a18a0004218a0006e10a, 0x4b98a0006a18a0006218a0005a18a, 0x5418a0004c18a0005b98a0005398a, 0x6518a0006c98a0005c98a0006418a, 0x6e18a0006d98a0006598a0006d18a, 0x5ba0a00053a0a0004ba0a00043a0a, 0x6ca0a0005ca0a0006420a0004c20a, 0x6da0a00065a0a0006d20a0006520a, 0x53a8a0004ba8a00043a8a0006e20a, 0x6428a0005428a0004c28a0005ba8a, 0x6d28a0006528a0006ca8a0005ca8a, 0x4c38a0006e28a0006da8a00065a8a, 0x6dc8a0006540a0005cb8a0005438a, 0x542120004c2120006e58a0006e50a, 0x652120006ca120005ca1200064212, 0x6e2120006da1200065a120006d212, 0x5ba9200053a920004ba9200043a92, 0x5ca9200064292000542920004c292, 0x65a920006d292000652920006ca92, 0x543920004c3920006e2920006da92, 0x6e5120006dc92000654120005cb92, 0x6421a0005421a0004c21a0006e592, 0x6d21a0006521a0006ca1a0005ca1a, 0x4c31a0006e21a0006da1a00065a1a, 0x6cb1a0005cb1a0006431a0005431a, 0x6db1a00065b1a0006d31a0006531a, 0x6541a0005cb9a0005439a0006e31a, 0x4c3a20006e59a0006e51a0006dc9a, 0x6dca2000654220005cba2000543a2, 0x4bb2a00043b2a0006e5a20006e522, 0x5432a0004c32a0005bb2a00053b2a, 0x6532a0006cb2a0005cb2a0006432a, 0x6e32a0006db2a00065b2a0006d32a, 0x6542a0005cbaa000543aa0004c3aa, 0x4c3b20006e5aa0006e52a0006dcaa, 0x6dcb2000654320005cbb2000543b2, 0xc000000040006e5b20006e532, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x554000000c4000000bc000000b4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6ac0000069c000006840000067c, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0xabc00000ab400000aa4000009ac, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0x101c0000100400000ff400000efc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10dc000010c4000010b4000010a4, 0x111c0000111400001104000010e4, 0x1154000011440000112c00001124, 0x11740000116c000011640000115c, 0x119c000011940000118c00001184, 0x122c0000122400001214000011ac, 0x12540000124c0000123c00001234, 0x128c0000127c000012740000126c, 0x12b4000012ac0000129c00001294, 0x132c00001324000012d4000012c4, 0x13540000134c000013440000133c, 0x13740000136c000013640000135c, 0x139c00001394000013840000137c, 0x14540000144c0000144400001434, 0x14840000147c0000146c00001464, 0x1554000014ac0000149c00001494, 0x157c00001574000015640000155c, 0x15bc000015ac000015940000158c, 0x189c000018940000188c00001884, 0x18c4000018bc000018ac000018a4, 0x19b4000019a400001994000018d4, 0x19e4000019d4000019cc000019bc, 0x1ab400001aac00001aa400001a94, 0x1adc00001acc00001ac400001abc, 0x1bc400001bb400001af400001ae4, 0x1bec00001bdc00001bd400001bcc, 0x1cdc00001cd400001ccc00001cc4, 0x1dd400001cfc00001cec00001ce4, 0x1dfc00001df400001dec00001de4, 0x1ed400001e2400001e1400001e0c, 0x1ef400001eec00001ee400001edc, 0x1f1c00001f0c00001f0400001efc, 0x15d000020140000200400001ff4]
private def sub_c_0_0 : List Nat := [0x5157b0004fb1a77ac004fba6d7a8005e4a6b7a4004fc9f779297d0ea1b4cea3d46a6b4da9bcfe11a1ac3dab4bd0002f206abce002f2547bcc0027dd0ebca0027e4fe9fa002f24fb9f93f67e000bc93ee7e4fc0017927dcfb, 0xbe60027d8e3be40027ea91bda50935270bdd7c2f880031b7bd48df00013ec725ef0013f27dde4a1d4bea3d33a1b51a7f5351181aa9b2b3a6e1eaf7000bc81aef6800bce632f2de6bd14ce86d46bd2506f5277a6f7acac142, 0xa242328a2db58345477a49bec5115edf70769453081a4a20015e8f007693efb800a1895e8bdf60013f6f65f1be57cef45eebe89dd64142bea002f2de6bd14ce86d46508a0ef4870bd4b269b9424ef7ccaba89be80027d8d2, 0xa0b7e00d1904b2984a28164d8aa13d06ea0d41d41d090db42efc800a3ab716f18f02c96efc000bc93ec35a514dea00c6d0ea5f51e99d0da8c348a0d355134d8abd374a2002f24fb0d77b83518d4e0b78a150ca1b43e88511, 0xbf2002f24fc4a33fa8ed274bcb16945f80349652e945bf26413629b0f4245672510013f2f24fb4df7e68752fa8f4ce86d469fc348a0d355134d8abd37bf2002f25f90d6635405f90013f2f24fea0147693a5e58b40a94504, 0x9fd4c698500a0541282a515b8b7afc18e1c89696225b28e05d54a56a1635283508a157e0004fc9f77928ecfea634c286d0fa2149e94529a5544e95d14a5945a96df6bf2b70c725ba5d7e8004fca3b3f8c92c44ba50c0d25a, 0xbf8002f25f80d6944c75fb28850d3827631a1b2f727abf6002f24fb0d69ac36284bdc63538142a1b7da87d10a2344a8ad14bf6002f2251a3b49e945fabf064afcac431c9ac3606d5081e8462cebf00027e5e49f747693d28, 0x11e9168bd26a9a0e92d25e28745c002ba54850ea68005dabbaa6a604c20f1768009f73f2f218ebdc390c6cfea3b49d2dd2802c05c3d25a492ad8a387b552bb0acaec000b7d6f192bfa002f24fb0d61a937a8028263686d0e, 0x5081aef45179fd4028ed274b740a9401602f4112d256a0a51c72aa9a0d4228550b4ac0027e5179fd45c005e49f743298d0da6143c72510a3d49e8fd28a401ee90acf1df44e91546a2948ea4516a4952692d4aa97531768f1, 0x11c9f00051d58896d5e88e074a052f0704f8002f24fb4a2b7cc6d0ea5f51e99deea1b7f2a326fa6a34a9b289a6e55d2b000bc97e035a51a194bca118d4e0944005f84a37eefe25658c944004fcbc97f4c92dc31cbb13e070, 0x4de9456fa56a3b3fa98d301c949e9426a490a614c87b11aaf52da8ba103515525a53abb0ae0f407496575ae555e01a850009f93f9542a95d9420002c3588515760004a2b7cc786d4f4af4002514fc9596fada4f863d3d2d6, 0x4dc35c1d08e52e9147827c0013f2f24fb4ad4767f531a6143687d10a4f4a294a515be9f93e546a5544ea452ba2952696516a954b6fb54ba98bb68518fa9a9e84727c0014752dd2ea140027da7c1dca268527c0013f27dde4, 0x5a2565572ac4b49b8a303a11cae12e2611220613c0910013f2f24fb4ad4767f531a6143687d104a2b7c72527a514a53e07a59ca256a08ca8d4aa89d48a57452a4d2ca2d52a96df6a9742aa618f28953576ad12b2ab95625a, 0x5bf51a95513a914ae8a549a5945aa552dbed52e8554c31f53576a7a11cae0004fcbc93ed3e256a3b3fa98d30a1b43e88527a514a528adf0f4b396a08ca8d4aa89d48a57452a4d2ca2d52a96df6a9742aa618f28953576adc, 0xa3a2381d2814bc1c2848009f779178af307a3b846248a0e00283507a12b50004fcbc93ed5c2511229f96fa56a3b3fa98d301c863d5ea7a4d43b96d2d611caf4004fcbc93ed288914fc95a8ecfea634c286d0fa2149e94529, 0xa2e39288ad52af4368850f4a2002f24fb9f89456fa569fd4028ed27a6340a94530a0839282a7c1229bd3f2b857ab1161a5ba1142ca32aa4b0b513d01749223683d0955ea20ac8910013ed40870124a21780d41dc99144000, 0x568570a32e757ca30ad0d61e4a968f0005bcb7c73d090013ec48ac8592b0afe8ee1c8a455e800bc8230352c25700027dde41237a03dab4514234722565aa9bc3d27c001792a0d45a809452b000bc93eef40910f6ad14508d, 0x9f634a86251a81504468ee5b6348004fbbc82469c528a4f502a0ab81dc9214ca9857c9615550707a3607a29b4b2a700c2be0013eef2538a815047729953142448a53a5149d5c2484dead0a351e57c0f530017052b455f000, 0x5709be9fd3ea734ee9e53da1b43e88512a29456fb0ee57c3914f8d21aa99069000bc93eef40915beb7869248a1345d2b08d568b6d4f87b0fa0e069ae7a1b43e88512a29456fb0d55260acae2581a40014c2991cf424005e4, 0xa2b7d8ad29f1c894c0ba4f4c23954ca471dc0f9782cc0013ed3d28155e9bc488925e0bb95e0ee0e099163ac928c1b938a6c320b79660e6100a294415a558a20002995303d12b000bc93eef427ca71502a088d57a24694527, 0xa1a34c1c0009f7792f407d568236a0d45a8cbb6a0548a9952ea4d4a5100027dde41229e9442844fd7a166541a8b51976d40a91532a5d49a949f8005e49f77a15788d5681ee94538a7349e9fd3ba7d4f29ed0da1f44289514, 0x4fc3c132a6848e35c1d24a4c20a9250005ceba03f27e0017927d88e50823d5a07d0f6a169c5401e1505342471dc0e97926107c34c004fb4de24557a7e510a1141a80124bc1772bc1dc1c12426a58eb241c0e428c1ba87273, 0x4dea12f4247a83516a007b51545c725115aa55e86d10a1e91c005e49f6a12f40d35022355a07ba514e29cd27a7f4ee9f53ca7b43687d10a254528adf64945694f8e44a605d27a611e09a1238ee07cbc923800a70a1573ae8, 0xbc93eea054107024469a47494a01408924f494d350171dc93d3024b59c3c015a905d21c0402b14a2002f24fb50224937891bd0946a054111abc9600ee0e099163ac91e0518372994e23906aa9f494002f24fb1220e069a7a, 0x4c22480ba4e5ac0e8730001ae519460d300179048d38a5149ea05415709bd4829707035c1c000bc82469c528a4f502a0ab84b0aaa839430700e0005e49f60e0488d348e929402811249eaa05414a23bc732f24c83b81c000, 0x1dc0003edf353c348004fb1dc1f4005e49f77a048a7ca514e29cd40a4f4fea0d3ba7c2369e2b4a7b43687d10a254528adf65709bd5e8d25b6bc9798e44a69581c0d34b0aa86a0e60fa0a522838000b3a9c2e75d00ac1524c, 0xa1b43e88512a29456fb15a1aab9d322850561b0a1a584ea5701c800070a0013800a715140a83904eb3c0a800a8b4e2f3a4a498acd27000bc823126000bc81e925000bcb4bef350da8c3b9238009fb7d4488381a4a45355e7, 0xf499078a65514a653906b1e03527f2a4072002f2545a8350078a99530a58781575483506c2a94ca0027dde81c6a254b18ca2e944005e49f77a07188d59ea7c3dd28a714e693d3fa761acc653ea78b2544a9158494a9e88c, 0x1e344288d121de97d67d15bec35532a8b4c8b243608f000354ad14450a994004fba2897c004fb1de3bc004fba1e3c40050ca5e0540a14231897c478009f77927e5e81c60e6a0d45a8d502a407ba92b3ea554ba98bb447a51, 0xe0abc00285512acef907da5f4cd442a40017929a2880017b0c653250a0027dde80703901ca7c001475342710014bd2701511e636f7a534d0000138394e023ef2d2fa1b7b0a15f459023c00039be4631382844d423ef5d0d, 0x11eaf1662ee4d57be97941bd943c002cebcb79af750da8c9bc3e941512504005e75dd7b137ace2821f688d0e5dc002a2a88a67436880f1a1c0028652fa8a348c62ee0017903dacc000a295a5ef1df4be99a8857800164ac8, 0x4e3436910004e349e90800bc94a2900004e23ba8f8004e35428f000bc95468b80048f451238004e29f2f2de6bdd4ce86d46506a127edebbd343d3bdea2af4de8a0005482441c2afa1f79d7753811e9a8a0defa1e00157de7, 0x4d8a093c0d711c9bd5d5e7a8e0027dd4ba82002f254aa740027dd49a6c002f2548a6a002f2541a680006ba8c4cc518372c8a640001c2804d57be97000bc94a6948009f940293000bc94c692800bc94ea920004e344291800, 0xbf464a88ac8bce9bef9d0da203c6a48001235154453359351ea4511bce9bef9d0da203c6a3800a8a9795d25d5720faa4000122b2563adc070642a386f0dca0ea3800122b241c545a6950144533a8d4d69b53aa8353176a66, 0x7435d22a971e0ae4005e4a5945800513a2c97e898002b17cd56aa128f52800091a8b4d2a02c8a9492af3ad19fab112eab905295ca1d4d4b40f95c800071515445335089bd3d5f30d9435620f1a23442a500012351544533, 0x51494d5ca994d4a45255e75a33f693029a0495d2dd04a9b4147852c57200283245a5800048a53514b72a2d34a80a2299d46a6b4da9d541a98bb6a3d4957352a87511a2749efb529a554ae8b52da1450ea6aaa4b4a853708e, 0x5737c951cfd3197c14488f494ae4002985335169a5405114cea3535a6d4eaa0d4c5db43a88d13a4d49efb502a5341295505a5745a96d0aa9a958782a3a583601d25a546002a2d34a80a2299d46a6b4da9d541a98bb448838, 0x5009be975efa64924772aa55005d2dd2c286351482b9000ae56887d59ca781c0911dd49698524a4d4e68124aa08a0d3d505a64b52832aa55142ca18d45203b800038122a453524cbceb3a9224aa72b4400288a6951699d40, 0x55a569558009f93fe7f8001235169a5405114ce868f1a21446935faa04a42820e5a0b41922d4b000b381c51d9fb4969850d1e34429724c54744ef7df64e0b546a95a52751c00038123476925399fb49698526a0541282a83, 0x4cea395b1900dd5393c54f4ce0013081a4c00628483812299d471924bcb1d6486ebce9993626f1aead8000914a6a2aa2d34a80a2299817a973f67f958a0341282d2c1caa66f9a6f55c92af3aab55a00164ac828eaaca1ab6, 0xa6151a9ad36a75506a62eda1a3c688513bed49e94d2aa5745a96d0aa9a0e048d26a0541282def49299c77017a583c14ba901e650d512a11a634c000381235169a5405114cea3535a6d4eaa0d4c5daab56e509a92b1d480e7, 0xa9850ea6aed5543c06ba971a60027e4fe590b2555aaa5423cc79800324b715018e5d83cc002cea8e1f4698271e634c004fda3b4969850d1e344289df60702456fadebf2b1ea406f3209ec79800a3ab3aa387da494e67ed25, 0x1e3440770009f7792f403807239071a8a5221ecc6528a4e3900051da494e67ed25a6149a81504a0b43478d10a4f4a448838572929675471a61f5642c956f51a95513bfa3ce9ad2bbed7be9b5164923ba9d52d02f5068552c, 0x2b86413c0d249cae179af21cc39800017076b59270004c298e8651da5f515270141a54b8690005ceba0152780009c52c19000023c770f30017b9275e71c8b2564270bfb7c9448ee494932a05341dc00148ac2bd63be86d11, 0xa5544e9ad2bbed4da8b0d5a754b6962a0a834292554ca9aa2576aa1074b152d143544000c886f4f6a8400264a0ca80002714f9452f7a70bd743478d10a223cc77d1259e97d32d15bec98c002471a748878d23a2224479ae7, 0x5bab7d4ea7f03238c1d0704909f43d08c030b852682949a00138d14bdea8877acf4c74929ca7c4e17ae93502a0941469df21aa56950293494aac002714c74929cd144f97bd385eba4d40a825051a77ca93d29a1a3c688546, 0x5b60f071ad7560064ada871e80f92a88c0013ed4028350838c4906c490ac5358191000a8c72d2324002f22a8552bb28625759f49e94531a6051562a5c28e96926816324a6935ad94fa0e8362f15e6a094200700e0027dde4, 0x122a2869d34a2299d26d0ea9493400271a80934002714f8a8a8a2635577bd385eb1de01d54aa811838d418d3590b00c8a7b5ae240c90004e298e925391a7452f7a7c49892950ab31c6002f24fb4babb162a5ca0e648462f2, 0x5e0a84002f35e495943800324a45338004e2b452a80048f45e8f51fa41486910f1a474492fd15bed7c83e891070b394f28a4a6a0c735e72b4b2164a741ae51c00247be4244c90d31e69343ea9ea3e51d550d728aa306b800, 0x50c95cad8295d49fc0027f4fb4253e80048f4828bd21a3d47e910f1a474492fd15bec51d2a98c4cf7c2f688f4e09f524a4c28942556a8b53aa2c0028b1a8a653e5ef1aa9c14580050ea852b2f007623922aad000a652b0f0, 0x5a94153e8004daa1136800bc97b924a7d02a9b43d528a4e1a8c6a914da002f24fcbdc9240aa82532a614b2890d41be7f2c55869fd4626d1b050d54a6d000a615526e1ad42536a6d0009fd54a742889fc000d85549d86b144, 0x51d4089107034d418f3bce929642c95669343eab700091ef928100051d45a6d28e00136a7d4fe9b4005e44ff4a29c5271c81ad3f800bc81e83da964fe0027e5e40717a140a480283903586d9fd40293d08a054a285d04, 0x55ab9970aaa54ca74a350958ab0c3618e4f2a14000d85525646a2935c200141a7d5b6001512a35a20015b947548a15252d15a4a140024704f7c81ca6a5a400123df05a200138df558400048ab9522b00002471a74baf3ab9, 0xbe69a000247be4244698f3bceb2164aaf49aadc3ea4a59cb6c00247a2f47a8fd20a4348878d23a2497e8adf6be41f44883859ca7929a845054c87307f55456574ab700051d5ba985329b5602c250ab456da4a4fe93144a49, 0xa9359ea5000421522a4800aa5762ecddba90002a95d84208400056682b054004fda8e98ea3800a6947ea3800a62a8a9a000a62a05612a3a62001428d35814456dd0e5d14c4002479fa9a1740004d023cc6def1c97d53526f, 0x4e2232fc00047c8fe7cdf5001526a6c1c8be84efa000bd95451f4f7be0002a4d51bb110aecdec00161ec45d9001262c4dd80012624d21daa2002a4a2f83917ea754f00153510a13b7726aa7000a9352ea6800b0f12ea5800, 0x1a77c924019322a346b246bf8b64b10963637f6ff0002de70055359bfa000490905e37f0002715443bd3e5144c6aaef7a70bd601d54aa811838d41a84bf234ef92484bab753dad707a241312d90357ec002f35e424afc800, 0xc04002f208dc02002a6c9a8c180109a1a8bf1b11447a86c85300000a9b5260ac1c84c8a23d21485d7ff0022045f3db0000087b0e91f60000152621c4647d7fc0054d5443be8a5ef4f898d55cfd00eaa5545f81c6a0d425fb, 0x512a927ea58c0a9f155dfb1df7bd54807322233030004d4a59666050009600c83d5369600024a3da79f0120840cf970200048f7c544a675a2928f69e7123808e51c1410819f2e030018093e0ef506a12fce020009a943e01, 0xbceae16729e590b25270e61af824ad274c1400138a57c1200123e07be42441c0d31e6a11255e759cb216487d49b82000247c0781d51cfd4d179f0380048e954e51c1c098194b2873d07b903a097cb81c002710fa93297248, 0x48ea2f03e08be44888a8911a6a2957d0f3d068305607000690f6b91c140027d91522a0027d92224400123e0a51781ef909107034c79a8349579d672c85921f526a8b00091d36e08be545c488381a7479452531e6a0e8f87d, 0x57e00123d4dbfd45e8f51fa41486910f1a474492fd15bed7c95b87d1220e055d0f53d7e54525355e3ce990e649d79cc82aa2b4348aca730801397489605692f042b20e050d4724f1a8a5c7d9115e98280009211cbc304000, 0x1226340cae74e0b4ca115a4ae1e8004fc4c33f961a57286aa92d26e1ac0694e60b0017927e5ee4920554107e0fea5944aea0521a92dcfe4ae568a1a764ec002f206e0deafd44a914a42403d07f122b9d74acb03298930028, 0x55a636892c14e097c3851558d7d8a206a0009fd36815076002f2298bdc9240aa69504afc3d2c558e1a8c6ac14e03d0a12f25e17dc1d9444ae054005e45057b92481557ea613b2b050c241792f00769830586a512a452907a, 0x481058a1000a9353523c1585b6ea0ed4fbe17d2194278ac8dd1c4f29e68f6fac439ea84d15c998d92dd0edfe44d8026aa8bc0f4828bd21a3d8292a98c4ce1aaf687a00091ef8d221e348d51a675129253524a4994801dd21, 0x4c4a4400549a9b0760adf05053de7c9424577662ea8b43d11a43213504002a6a1d43d6264f214516002a4d4d82b7c20ec5646e8fa21cf542650915c9990c84a5ba1e89f0a50a2318b69d9174e75040010c2199269d80022b, 0xeaa5545f81c6a11418bd1a77cafd99151a35924019522ac1235fc5620b03f29422613c55ac158c00138a7ca297bd385eb4c6a8877aab00e34ef92a9550232fd99151a38d240194c49749385a5f8b04002714baac000271, 0x48f7c8699225dc690f6e0bc1600123df21a679cd011572382c00247a417de90df22444555b89155e690d039fc0000123d17a3d48290a5531899c355edbee0026bcd6450bc0004f29e68f5698004f8a8a8a2635573f6f78ef, 0x53380c93913572b08e51c15a381302a96c0c9fc1da49156ab5732e1101839750291a413f07e100002f42d2fcc1e00138a5ac1c00123df224445448838c178305c0af6a9834005e415e2bc005e41702e000283508abf06000, 0x15260ac5646f6ea0ec278650b6a7df0be81e9412c65a68c57861028e1e80026d28e51c00247c1aa614ce034daae56118c39470568e04c0b8193fa4955ab9970aaa54ca74a350958ab0cc706c4f29b40024758d80306a98, 0xbe0002a941d8c084708800a93056794f34349b626216bb3072d4a2f50509969c6d4229e50fcf69f08fef800045ea0916a26996a08004f282b2dec658a4f287e7b4f89968f91a4e59628b141000b552653c800a9310efaa6d, 0x1526a6c158ac8de7907a9e686a265d9bb085a0e5a9c249e62ec904297fd10a1f9973e11323496338d166130015250d211899848005490f50562b2374713ca79a1ab531320e5d9bb09b6f86119731813ca2d4433da7c23f, 0x899766ec216b52b4e6e46d47784a2ec904297ff0a2429973e271a2c96d2c513e1500091309c6d4428453ce140010b613a44c26002a4d4d82b1591bcf20f53cd0d44cbb37610b41cb5309a1f6138c0a0affa1492f24109282, 0xadf5bc00430afd8540014746251c004d728e51c005490f50562b2379e53cd0d5a98997650b5d8504b4f0ac6dc249e648617504002a6e16426852175ff47c88110cf6c2e0021446e42985800549a9b0562b2379e41ea79a1a, 0x837566aad6aada002a4d53aa95a800549a9b132cb41baaf662ccd5900165e4c49942755c00552aa7552aad77af55f2bee15854006b3d6aad75b6b7d57ab7576afd73c228921947242200400557ab355c00555ab356400571, 0x46186800549a9a1ea0ac5646ea08a3c2a0035b6394d347d132cb43042b55e2fc7144d2e62f571c328bd15cf728e002a4d4d89965aabcd09d58610d4459268530c80047e87916455c3000112a338ab3950f22b9f55c400549, 0xc0085d0960dc351754c299c06ae56118c39470568d26c0940b02a96c0d86d3f83b492ab5732e1100aa9532ea28c0a4ebac55874b0ca0f9c3844cf219d712650005498392e51322784d2d11ee1c00140e82505c36002774f0, 0xf50562b23746335e6ac298df8426222696f179c4a1347d2650944245687a6861e00152615001ada8f9c4e1d0013c272a1a4573a9c48008bf7d10ac9a3ae002a4a47be051d4107a82b1591bc4c83800518cc69af35614c6f, 0x8ac8df0ee1e98d35e6ac298de85ecb41baaf87e2123e9ee8bf0cc9a8bc8551346c8e38430c800a9a84f0ce190008ad0f4d0c3e002a4a314660061861e000652f82820f50562b237c3a8c70f4c6c3a002a6d493297c0a3a82, 0xc332e630215c068c669c7144c51c0024798d35e6ac2944d1c662600c1aa614ce0324e3f55cac239470568e04c0aa5b030b84fe2bc1da4970826156b755cc025708805ed8397505a05234b01800a9b524ca5f028ea083d415, 0x42b1c43d000a9aa8877d14bde9f131aab9fa01d54aa8bf038d41a84bf634ef9248032645468d648d7f16c96212c6c70ee200002c8ba9c46b5874002473957c918cd73838130c8004e34e4ca000be0a083d45682a51cca1d7, 0xeaa154df81c6a0d420d3bf77c8c8a52032a346b246bf8b6400d6d8611311216212c6c60ecb9bfa75ca380048f5262b4150f57c1411474f898d512abbf63bef7cfda4834d54aa800e652f95f8322a270c8018e534e26620, 0x21e2af10e2200153531cfd556aa154aa2a297bd3e0ef00e34ef95fbbf0645468d61c69200ca91560a0d42246bf8ac41607e528258208fd5e9884001d7bfd7c0002473957c8e0e0450400123d4da92a8877def4f898d55cfd, 0x8c188c0054da921ea0ac4cb2d06eabe2283a89215a2b43d1127d23ec4600123d4983713131cfd556aa5542a2bde9f0778071a77cafddf8322a346b0e3506a112901948d7f15895b100a5148d26a0586d502b03af7c25c84f, 0x8615fabed79aa7552aad7aaf845800578af35eebc8009f64588b0009ad35d1b62400091e0aaa24c634e92194be57ed3e2ab9fb7bc77807550aa6fc1915121e8a3a828ac8dd1c2318531bf11dd942e84aec4909337d178617, 0x32a455828350891afe2b10581f94a4d58e645ebd8005449f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa808b5fb322a346b248032a455828350891afe2b10581f94a4d79ac46c8c00023045abb577, 0x51a35924019522ac141a8448d7f15882c0fca516ccd58ef5ec8d917b137662642b2c4258d8a1e999338c10c63aad72bf0005449f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa808b5fb322a346b248, 0x89825aa9d54aab06ebbd7aaf95f70a9919fa135124329af34e3904138a8559845f8e25a0558b25e8d687e98451ece0ce968001526a6aa24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a8250554045afd991, 0x6710551f23f98f5e80022a4532f65e228670000e0a063cef99478009f63a8750009f63746e8004e354aa9d54a973f6bbd55af55f2bee150031320d9622105a20ecb98c01050ac5f8e25bc66330662128b40004e354aa5801, 0xbb31310ad7c8890b6bd1179f589515626001626ecc2b84a9050f455c4a00110a1d9eb3debd57c0009c68a2631a74929c9d35443bd3e2abbde9c2f5807552aa0460e3506a12fca0ebe57ecc8a893eca3d67be63d135e02cd6, 0x490064c8a8d1ac91948a84506ac304d082d1763135d983789c00271a28375510ea4c73f555aa85537bd3e0ef00e34ef95fb118645468d61c69200ca624baa0d42246bf8ac41607e5294929cd26a0541282aa0aa57624d498, 0xa0541282aa022d7ecc8a8d1ac9200ca91560a0d42246bf8ac41607e52846d134d5c520025bc61b3365714000b13662ecd95b2d654005495449f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa808b5fb, 0xa92461510ef4f945131aab9fb7bc03aa95517e071a835097e469df2bf664544d2432989f14559bb3626bd9c544f2ea31e29bfc800da1db8623a8f3be0af60015127ca2898d55cfdbde3bc03aa95517e0718d3be5490ca526, 0x6596e824dbb0b600138a7ca297bd385eb4c6a8877aab00e34ef92a9550232fd99151a4064ec9e20d8a0004fb202404002a21de9f28a2635573f6f7807552aa2fc0e3506a12fc8d3be57ecc8a89a48651001b43b6f8313800, 0xaec00212576848002a4c98b2f6588c2631a77ece2cfd556aa154aa2a297bd3e0ef00f7cafc19151a35871a48032a455828350891afe2b10581f94a52432949a81504a0aa8144e091d479f13c5bc508c11acef9da16c95216, 0x48d7f15882c0fca505084920d8ad154f99f488715800bf698c69d14be4a893e2ab9fb7bc77807552aa2fc0e3490064c8a8d1ac91948a83c132f65e04d154be3158000fa932971ed394821f0e2a0011522da3746b3be76a16, 0x545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca527ccfa0c44d463a445ef2904b6298638b0002639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a84, 0xbe5490ca526a0541282aa022d7ecc8a8d1ac9200ca91560a0d42246bf8ac41607e5297e544e0993165ecb05b8490aabbd79af15f70a9172110c87c83faec800da1db4378ab15c6dc591ed0e05b001536a4a639faaad542a9, 0xbf634ef9248032645468d648d1304b52432949a81504a0aa808b291560a12fe2b10581f94a609a110aabb9688615e08ba2a865342670411fa1889a8c75ef5d800549af64615127ca2898d55cfdbde3bc03aa95517e0718d3, 0x12c6c6ff61d978440cf5761d479dcc57c42b0b622117af50ae7d22c0b6001318d3bf69f28a2ab9faa8af78ef00eaa5545f83237ca8419293527313901332e61cc000a9b5253e2a2a2898d55cfdbde3bc03aa95517e071a83, 0x112e26218af8002c4d8b8c363230800a9b526bd9184c73f555aa8552a8a8a5ef4f83bc038d3be57eefc19151a35871a48032a455828350891afe2b10581f94a2d9a4865293502a0941550289a10648e285bb1376626162, 0xbf69f1515144c6aae7edef1de01d54aa8bf038d418d3be49200c99151a3592357e0b7186ecc4c12ca12fe2d936258b0e9188b08d62d9c5522ac15882c0fca500d2cda4865293502a094155028922e3b2691e7c4f89a2f62b, 0xa0aa830485b8b11851add98995f0b10963632cb0ee2bc4d0c2bb4322112f4208fd09a2ad7a05b000462bf05b8b08d62da631a77ece2d14be49f155cfd5457bc77807552aa2fc191513490ca0ea3cf89f1345ec4c002a4d4d, 0xa0aa808b2b10fca4544ab059f826845772d15dabc4643c440cee3a8210002a6d49af75f88c2639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca516cd2432949a81504, 0x528a27049081d4888f3c5e97389c26e28736ca0cc8469384200054da937ed3e2a2a2898d55cfdbde3bc03aa95517e071a831a77c924019322a346b2462315f913c61bb31304b284bf8b64d8962c3b65aabd2432949a81504, 0x21e4425d85b001536a4918afc16d13c5846b186ecd7c9e098d55d083253c8d42a24f94527edef1de01d54aa8bf038c69df2a4865293502a094155012b89965aabd7bbf6714c8a8d1ac9200ca91560a0d42246bf8ac41607e, 0x51a359235fc5b318628dd98985884b1b1c3b1b0e70bb2f8d6c84000afc46131cfd556aa154aa2a297bd3e0ef00e34ef95fbbf0645468d61c69200ca91560a0d42246bf8ac41607e529490ca526a0541282aa0af616d13908, 0x322a346b2895618268419289965aff5579752f232c592066648819eaed5f0751e7c4ee624584621e8c18eb2c09a17a5a1100013ec8a10f001526a6aa21df452f7a7c4c6aae7e807552aa2fc0e3506a12fd8d3be49200c991, 0x42e44000118a2898c69df2bf69f155cfd5457bc77807552aa2fc191513490ca0ea3cf89c8a000a9b5242daa24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a8250554045a3c918afc42113dfb38a9200ca91, 0xb64208c2631a77ece2aa24f945155cfdbde3bc03aa95517e071df2a4865293502a0941550116322a346b248032a455828350891afe2b10581f94a479221766ec589b5526e3a5a922f7fa2ca1891c4521543243885a17cf1, 0x8756c5cd8005443bd3e5144c6aae7edef00eaa5545f81c6a0d425f91a77cafd991513490ca1ed394821f2b980010662a21463a002d75ad220002a4c1cb5a42000549afc16c8411044d882d4c1cb556b2d685b001536a4d7e, 0xbf8ac41607e529490ca526a0541282aa05b2069668f0535875b21b21b25f06795067eeb83933f001790390720009c68a2631a77c95127c5577bd385eb1de01d54aa811838d245fb032645468d648ca11418bd177369d4000, 0x1de01c69df2bf6aa2fc19151a35871a48032a455828350891afe2b10581f94a0d85b206966bca77ad7842576001526a6e208997ed318d3a297c95127c5573f6f78ef00eaa5545f81c69200c99151a35923283164a4558284, 0x49006548ab0506a11235fc5620b03f29423735710508c136a6d5168b5842314c4cbb216e4cd8ab192dc885b0736b646f0ea230a24f3a2263ae61d41091643319f95daec6b4dc37893a8499f8004c73f555aa9545452f7a7c, 0x32a455828350891afe2b10581f94a52432949a81504a0aa816c81a59a3c14d5766d46e06d97c19e541a43ae0e436c00549a9aa893e5144c6aae7edef1de01d54aa8bf038c69df2a4865293502a0941550116bf6645468d6, 0x6fc8486d8004c73f555aa9545452f7a7c1de01c69df2bf6aa2fc19151a35871a48032a455828350891afe2b10581f94a0d85b206966bba78e209d700055698e7eaa8552a8a8a5ef4f83bc038d3be57eefc19151a35871a48, 0x54045afd99151a35924019522ac141a8448d7f15882c0fca508dcd5c41132ecda9164b646f0cc0b64600d2cd1e0a6944e09a116aad61689323a8f3d8a2118a484d8c96e8888831db60e61cdba867e24c6d95d75c6c8d644e, 0xbf038c69df2a4865293502a0941550116bf6645468d649006548ab0506a11235fc5620b03f2945b23308d8de9aa2c86d96513e6ddaf0cc001526a6aa24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a82505, 0x823f484bba7b67ee368bd24e1697b139001525510ef4f945131aab9fb7bc03aa95517e071a835097e469df24908181a0de21200138b311bc002a4c79b531321adaa4252646d8000b6a893e5144c6aae7edef1de01d54aa8, 0x85af64fd95d0015348c2631a77ed5127ca28aae7edef1de01d54aa8bf038ef952432949a81504a0aa808b4d538a3302d99151a35924019522ac141a8448d7f15882c0fca506c2d9034b34b295d2731b06d896362d69e3866]
private def sub_c_0_1 : List Nat := [0xa9298e7eaab552a8a8a5ef4f83bc038d3be57ed545f8322a346b0e349006548ab0506a11235fc5620b03f2941b0b640d118a4865293502a09415501169aa715e50cc0b6b368419242627e2643186b0b1af0ea32a884333bd, 0xbf6a893e5145573f6f78ef00eaa5545f81c77ca92194a4d40a8250554045a6a9c5198645468d649006548ab0506a11235fc5620b03f2941b0b640d2cdbf2f28ae8db2c46c5e3b310828181a0de2ba001debba3f6cc40054d, 0xbf038ef952432949a81504a0aa808b4d538a3302d99151a35924019522ac141a8448d7f15882c0fca506c2d9034b349c95d35a6dcc346c1b65884b35a78e198208fd212ee9ed9fb8da2f49385a5ec4240054da92461318d3, 0x93326f13914042574c30004e2ce4ae8004c73f555aa8552a8a8a5ef4f83bc038d3be57eefc19151a35871a48032a455828350891afe2b10581f94a0bd24e1697b1390015348c2631a77ed5127ca28aae7edef1de01d54aa8, 0x1e0a7f04d0832440ccc846422c7c3413f79c1a0004fb24648c005e41122240054da923315127ca2898d55cfdbde3bc03aa95517e0718d3be5490ca526a0541282aa022d1e66a909278462fd9c50b664544a48a10648cc993, 0x2125d93913c38aa26841927eefd40806893326ecbe27229658109952ba1a0002639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca5292194a4d40a82505540b640d2cd, 0x9368008a000a9b525510cc0b684e363a81129f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa808b283bf69200c99151a35923096522ac020a84bf8ac41607e5283f49ccc62471b63cad936258a6a918, 0x1a77c924019322a346b246bf8b66fcab05ecd34080357ea64c005495449f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa8091925872574002a21de9f28a2635573f6f7807552aa2fc0e3506a12fcc99, 0x5b26c44b52432949a81504a0aa808b4d52124f08c1c5522ac15882c0fca500d2cdbf21047e9398db318c33db1d27ec42068228844ae9935ec850083447ea0d41a8005443be8a5ef4f898d55cfd00eaa5545f81c6a0d425fb, 0xd84f0e2a91560ac41607e52806966a8959e0d61942786e79c5e9270b4fb00d9d630c4e5ebbd21ee210182fa060002a68cc0b684e365fb5443be8a5ef4f898d55cfd00eaa5545f81c6a0d420d3be49200c99151a359235fc, 0x40d0a8b44324381047ecd099c1889a8c75ee0c00054da923302da138d8a893e5144c6aae7edef1de01d54aa8bf038c69df2a4865293502a09415501168f37ed41a84490064c8a8d1ac91afe2d936225a844d5230424bb272, 0x9ecff5f01da47efc9d44da3925f1af835001536a48cc0b64615127ca2898d55cfdbde3bc03aa95517e0718d3be5490ca526a0541282aa022d7ecc8a8d1ac9200ca91560a0d42246bf8ac41607e5297e704d0812c84e3c830, 0x2124f01844c8630d61342c1b66547d0ea3ce87c4f9b77b384cb283506000131cfd545452f7a7c1deaac03ab0bf634ef92a95517e071a48032a4541a84322a346b246bf8b640d2b1058b3567e091040fc9cc6d98c884fdcd0, 0x51a35871a48032a455828350891afe2b10581f94a06226a31d7b8350015246605b230a893e5144c6aae7edef1de01d54aa8bf038c69df2a4865293502a0941550116506a12fda48032645468d648d7f16ca89a1064a6a9c5, 0x9c68a2631a6706f91d3a494e53e5ef4e17ac77acf4ca7dd54aa800e2312e8e3506a11245f940c839f31e75126456ea7b5ae0f4482625b2068420009f64c0340004c73f555aa8552a8a8a5ef4f83bc038d3be57eefc191, 0x2317ecc8a8d1ac9200ca91560a0d42246bf8ac41607e5280c08bcd2324211449e71bab640d2cd1e17e5a2af73647f809ae07d6760480004e298e92539a4f4a53e514bde9c2f5d0d1e34404252aa274aefb5162894b685084, 0x59a3b1678822720d67c4f63ee240458b57cc725af97c9b53711f8900017904588b001526a6aa24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a82505540458660db0b70b10fc358983e81acf659f3e0fb868, 0x1526fda631a7452f92a24f8aae7edef1de01d54aa8bf038d240195238262603f0b6a0d4219151a359235fc5b3490ca526a0541282aa022c3306d9b713e5961621f86a3ea13118512ac15882c0fca50181179a479c6e81a, 0x86a3e8c950832a460c8a8951a3595828350891afe2b10581f94a03022f348f38dd5b2069668ec1e0f9a038133b0c72079ab1ee002fda631a7452f92a24f8aae7edef1de01d54aa8bf038d24019322a346b2460cc4f1af0b5, 0x1ee22da2af736415c09bdd292d70bc3012122ed1fcdc1ee00138b32212002a4aa24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a82505540458660db0b70b10fcf659f3e0fb8681217ed240195238262603f, 0x4f8aae7edef1de01d54aa8bf038d240195238262603fa4865293502a094155011619836c2dc2c43f0d47d42623064544a8d1acac141a8448d7f15882c0fca50181179a479c6ead9034b347629f59e6489c8359f13d842068, 0x24ec118d97c27f1be612120cc4f1b58f700098e7eaab550aa4983042f936a6e23f2d0002fda631a7452f92a24f8aae7edef1de01d54aa8bf038d24019322a346b246506ea05da3f9b84c00054da92242fda631a7452f92a2, 0xeaa5545f81c634ef952432949a81504a0aa808b0cc1b616e1621f9ed3e2262841ee25541dfb490064c8a8d1ac91afe2b0522b640d2b1058b343f2940603b0c950886a654483d9c120fc4f9651f50988ba9f0ae10cb40bd, 0x32645468d648d7f16cd2432949a81504a0aa808b0cc1b66dc4f96585887e1ac4c1f464a84195522ac15882c0fca50181179a43740d2cd1d98241f8907b22d6664c82646ad8e0621ee240005495449f28a2635573f6f78ef, 0x5280c08bcc83564c84809f2cb0d6260fa32b09a690dd5b2069668ec1b0a254facf8895e8fbc487166c8a481c63815c218132d0f245e97860804c005490b6a8877d14bde9f131aab9fa01d54aa8bf038d41a84bf634ef9248, 0x231320098434568be5d4b844404c0022148914c21800a9353531aaba106495127ca293f6f78ef00eaa5545f81c634ef952432949a81504a0aa808b0cc1b616e1621f9997ecc8a8d1ac9200ca91560a0d42246bf8ac41607e, 0x1bab640d2cd1d816d220438768bdcc41c63a8887b8005449f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa808b0cc1b616e1621f84d7ecc8a8d1ac9200ca91560a0d42246bf8ac41607e5280c08bcd2, 0x3647f9701d87da725f51500f0d7c09800a93534482a24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a82505540458660db8590988c5fb322a25468d649006548ab0506a11235fc5620b03f29406045e691e7, 0x1de01d54aa8bf0645448cc51a35871a48032a455828350891afe2b10581f94a526a0541282aa006045e691e71bab640d2cd1d816c8b0f0bf2b3e841928990d61342c1b66550f96513e6dc4801316af647bc449f15e8fbc48, 0x22e3302d8134271d2361168f2b64d88969a43740d2cd1d8462fcc44af51227d21443d0ad09378852fdd1f82e82aea21da224542402d46597ac202782e00179051090001526a69184c7490ca5141a77cafda7c5573f5515ef, 0x8e845a3cad93633486e918c1284908b788a6428522f409a13e5d4b84442880054da9298e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f294a4865293502a0941550030, 0x51a359235fc5b26c44b162304318eab5c148002a6a7c54545131aab9fb7bc77807552aa2fc0e35077ec69df2490064c8a8d1ac9180989619816d09c6c522ac020a84bf8ac41607e5283f49cd2432949a81504a0aa8018117, 0xbf0645468d61c69200ca91560a0d42246bf8ac41607e529490ca526a0541282aa006045c6605b02684e3a1168f20b85142b43d3e0524ce05c002a6dfb5443be8a5ef4f898d55cfd00eaa5545f81c6a0d420d3be49200c991, 0xa4865293502a094155011623016c6603022e04d09c798d91d0170ec43d0ae64a12144291224298773d11f8130015266942f99c8492242b43b14d17a2b8372e9110ec00153531cfd556aa154aa2a297bd3e0ef00e34ef95fb, 0x5089480ca46bf8ac4ad880528b6548d26a0586d506090270765ce2207e3e50d31a8384d8c2063bfa0b80054da9298e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f294, 0xbe57e1581911c694944a8d508a0c0c8d652291afe2b12b62014a14750588e794f325c17b120c246d350281a105c8925bcb815444c27afd05c00123d49a9a98e7eaab552aa1515ef4f83bc038d3be57eefc19151a35871a83, 0x144331331451aca387b800518b1c6b29851c35c660004e2390510005b6a62fba7f494924352b958583968ae1498b981daad0b600123e060600012387a82b1591ba7c4c6a8955992bf63bef7cfda4834e84609552aa003994, 0x4fe9200a0e40d749e9407b4a33f94ca985549d53715ca12a546b29c1e43d171aef11a2340006f5129283fa955ce0a43f8004e29808b00048e3dc48df2584a62fbad11ac9193327f49180b0283d1ee0000c83d056b2c1e800, 0xbc93f01c5e84fe9200a0e40d73f94ca9811a361548161a81b5320140013f2f2038bd09fd240141c81ae93d280f69467f500a0541282a994b742d6a2641a8aa92d2754dcbb0ae50902c9657582c050b400b0009f97901c5e8, 0x48f7c961298beeb446b11325c0581424c4940ed520c20d6ac02f04f5fa1ec0007028ab143580048f7c9612d149180b0283d0500008b2464a89403fae84d4b44510144fb806f6816a48b30ca0160009194adfc0fcb940b000, 0x1e8001238a211b7c9612984d4b446611325c9302f04f07630855afd1c800138a59198000510d30fe3cef3a67590b269924d53c1f4468001ee2a83d8911a63303fde70dcb203d80048e98c4798d1449a941df2a649bc3f800, 0x2264b87a11800091c725f212234c79de7590b2557a4d56e1f5252ce1c80014c27f2264b8352b9584b446624c0bc13c1d8f41c80003d8e40f6001238e41237c9612985a23308992e0bc13c7a014508055260e400030855afd, 0x1e2360b8180a46a62f909107034d29a84a223085587dbf29386905e09ec189900048e391742a91986415505e09e462fbd2e050390002475d148878d231a8b4af909107034d29a84a221f6fca4e48a93f0414356456440292, 0x5324b889a85bef8154b0304fe16c1da490f6ab65bae609a2007a2ea0bc0a4690e400013c268d209a0003d8e40f6001238e42644fd4c27f1b01a9552b93193f47200048f7c8488d3bceb21648d727e001238e45d0b4a912aa, 0x3193f49f800a9b09a362132e0002a4c1b2d0001238f11e800142a985337dd6011325cb087224a0509a9489900281ec3fcb728a1342f0f41c80027e9325606406614528a00138a5c26400123df7a5c0a014000580b0968a98, 0x3481f6fca4e48a93f04143564b1cac88033ea48899186401508c00048e4fd742d2a44aa1550f11a836291a98be42441c0d351494d47284a221c03eac7bf21b92727348a56b042925642009f80048e4fd4c27f1b01a9552b9, 0x640bf0cd8897a8224002473845e00007b5224602d87f05034d409180004616da98bee9fd252490d4ae5612aa5a2b85262e6076ab48c00048e4fc3da915d0b4a912a9198aa87884e1a948c145f22442441c0d34a783142511, 0xc18a41425223205e1771a41563d291d110fb7e5272071a413844e0a4f10b0f522d45f3da7c23e41e61a72be63f2224002473a8618002073da7a0448599b8824c018411200123984308000f41c240ef94c200048e72cc0000, 0xc144461342c5a68b517cf69f04602c8bb5f864c004da9b88fc8c0009a5353059120001e91402e50b0562b2374485a25bdd9003760b808911200169cf346489257cf24504614ca975024896d9121220e069ae85a4a292988d, 0x5692f042b20e050d4724f1a8a5cc9cb7b19178b82d3385766c549939227c820478588bd0fcf69f04602c8bb5f42240054d4267240019b33f0ad0d4b14568b0d6cfa47c708005498886b400549af867c0054989866c0004e, 0x112002a4c30326002a4c1c2240003d45645022518801adb349120890001e91402e50b0562b2379e53cc72281244b6c488381a6ba16928a4a623706284a44641542aa5dc2ac7a523a221f6fca4e1a4224892782b256974a73, 0x45706eb9a5c001526b3d69ad95ad2c80047d8627d254001536aba50001526cb1d40001ea0a9129717d0eba24bb1262ecc2b4566b51f6189f47080007a82b1591b8892252e2fa1d74497624c5d93270ad18a2b35a8fb0c4ec, 0xa935351722db137662621a4c1065372304329d6494e943c9f40023147131d3a8009e53c118a389bd1bd1ca1e84b3411926e0008b521a378d73c91323199d1e50f260001536a4cf58870aa2b4e14b2862b84efae486a2241d, 0x42a98000549a9b0a916a5cadc9664c4f59348762244345d05565a374c08613ecf1968ae530000a928ba0ca2d9eb0561556e4b32624d21d8889f54acb45733cd658004628e237a1e99d341142b9001535182194eb3c54a800, 0xf4709142249a42257802e50b0562b23733675215a50456950d6cf65965c0e4c7943d3e910243926b410d4f14718426e2cb0015350c2d000126a2f21545a9823ccf943cb2c005498548b621cf54b95b92cc9893487622260, 0x112002160db86a8bd0fa129ed3e237a3f5c60003d1c24502257802e50b0562b23744934965dd9bb0b5ce4c2c86a8bd0fcf69f08f91fceac018347261a9e485d65800bb37624cc79b1484ac642985e8fd0f4c99e88b56b800, 0x9e70690bafa0015350a2fd0013aa7d21647f3c272a364585c253a3d5f4000e4aec43e8867b2ef00152621aec0005a22ee11596002a4c1d3840003d415112709142cb2d12de2edd9bb0b8ce4c794250a617a3f43d3d116cf5, 0x584c6d8fad1c098154b0301702bcf99f7076ee44c11c21ed01900009f64708e00048e7058f80048e7298d8009ef3e70c30600022565c603841ea0ac5646f76708dd893272577a3e5f4886ffc2c9d17d67bcf95fa8d916490, 0x584b445f91c6629a85c24c6a80ec59b31000a614c91b1faa140a0c41302cda0b31000a16fbb314949a85f8c46ae2fc005e4188310005e417e2fc00285beea58f99f7772cc40023f47ca151bcd68e380306a98532b007e935, 0x9a289d900004488ca5a33f00066cea25047cc1942a37c310ae72a329e73ab0f320662a056d8381a6ba169284a44ce4c30c71e8e1e91d110fa22afcc0641ec80005e4114228002473a2ce40023f47ca151ba98532b008d935, 0xb5576516a1f8c222400549b521e8004158ac8dc3d02e11270a5cc60596be8cd9d43ae9419034d43b3d916a609d53a10d02e000981172208b698000549884d340019b3a89410aa3747cc1916b209f53b10ec2b9ca8cd9fccc, 0x90e289c96be881b5a766fc002a6a764ec000ea25045b3b91922884a8e565c519b89057d4fa6b8d7db5acb001526e4b6b00153509a20919729af800a9a865ae0009e53c11d2fa00090d214fa2e1895162cb0001e8cd912, 0x82a86a55cee45a85a5bcb9954751a6a50596dfa67cfa43c8b2321c993ae1efbac0584c6d8f9b45a3813028b815e271beacb0017904e09c00091cda1b4000a15409225b64548009107034f061a0330691ccb870013ec80100, 0x79c002a4bca79400225d7c4333c9e500045a8be5cbc90009725c4ab5a13be76a1a6fc70aa722b8a4d3709d744648dabac74772002a4dba6fc0001754aad0966b725c9ec224522cb59600142cf635a0baa55684b35ba7125c, 0xbf293903a011a4f5d3c1ea3bcf81ec8003d0771f03d700091cdabd4000a16fbac0584c6cda2d179d817011ed3b6821003e17a4001602c25a2a16fba4a4fe9314b249076a1cf41dc55a81d00ae67c0200bc2ea4e00a4ad609, 0x6fab080054d4271d90abf580e8ae078008ed09d0ea408a101c0054da9284d0aa1db74fb64c5bc7ea002dcc1db7cfb4002858d889a6aa33795251b5dca7a4a056d89107034d742d251494c46a84a445e1ea1901e948e8887d, 0x464f64e4c0f938b466bc7a7a4a056d8d370eba28751186000142adb5a45e1ea281070a104888d4a6a2a8f87d3217e52720140e349eba783bc7a9f0387000b0913c675a200142b87beeb016131b63e6d168e04c0a2e05789c, 0x4a623706284a44f50bc190550aa9770f4a474443edf949c805038d27ae9e0ac9ea5d2f80ef8f40015d6c558fb1b12c002855960baa55684b35bab85724b9055dca2f79270a5ccac9e93810d4ee42c7512821d8a68e522425, 0xbf0ba000247bde9e0002cb05d52ab4259add5c2b925c82b0c03d19b224226d55d9ae75d117cf49c0884219c29732b229c2642c901134ee46d1da6ac4b8d4896340f4b95241b5b5c1e800142bd2502b6c488381a6ba16928a, 0xa297c95127c5573f6f78ef00eaa5545f81c69200ca91508a0d580b30a6bfe258004436aa4d87a43a2927a43000098c69a81bf69f155aa21df3f554aa84f001d7419151238f015243286d1001db5dcbb800247c54bb800247, 0x6fd12e7e4260f466c8950045e3d0002440873f93cd0000114e0c2119fc002a6a7c54545131aab9fb7bc77807552aa2fc0e35077ec69df2490064c8a8d1ac9184b291560a12fe2b10581f94a0411fa0d67e0000277ed318d3, 0x45e188f40437550988fc4b5960027d91f23e0001754aad09660ad6e4b8b2c7a27c4c6a8955dfb4f03be7ed241a6aa554007328a05582e81c664541a48508a354481918e3594129148c18afe2b12b62014a1355dd0c2ddc7a, 0x33644ad522f08716a1321646d3c277237860000175bb6fd0547a23ea955a13e263544aaefda780263bd774fda4834d54aa800eb3e4f194502ac1741013b8870719919f53e541a48508a267e01918ea08f687a224a4668daa, 0x47c0b90e4d19f552ab421aa1d45a77232a514a400566a9732915c1d42d132cb425aae8e50ec53a50002b341b97115a54a1c9f33e917c1d95885a8b00046e8c67950e001255ae2379df428004151e88fa7ccfa05d6edbf07a, 0xa1d1665622f8600020a8f447d52817568b76df965d2a5850b97ec9c4393ea7cc309a34a62d49145eb4255d0e596000175bb6fd0547a23ea955a2e549e6d68727d430a1486a94e1a42c8c8b44258568e515c53a540020a8f4, 0x4708925ca27999309e4a428a54b4002306b93be95000584bb96100082a3d11f54a05d5a21752a47e87237d2b5a0d72744ea8610c0004f19de8c69580082a3d11f54a05d5a27d4f99a30c1684f19de8c695000a940bab4415, 0x9dc859191688568b29400082a3d11f54a05d5a27d4d1a1d3b90b2322d14a29400047cb0b0d49b93a8591921c8573e90ed2e000b2d0ac151e88faa502ead10c1615ca937275b5a114385a27d4f9a549d90ec5b9d93be95c2b, 0xa5d1be2ad2ba5ab41ae4f39e08ce9480082a3d11f02ea955a12ca3f4391be2ad2d464894b45739535be97000995351162289714b4004fa9f28be5c22445732a948005963d2a502ead10550ad2d4354ba94d2847f1be2ad0e, 0x8e7862bb00082a3d11f54a05d5a30d4e895685d179d42d10ad2a250aec000170f443976e96c1547f15637d4aad0b0ae536b4b2894b4573adf2a519217a553ceb3000a9376a96800a5070a0a8f447d5281756885d4a51fa1c, 0xb1489ec6cc8b2290a5f592a500001754aad105694ac2b94dae941c21e8872edc9da5a726b3576460d7276c9242e750b442b4a1862bb00005d52ab44155843d10e49d39376e96a3f8df16e4ba31aecb4276c5842e89cb442b, 0xa501ead55294388fe2a91233752ab42594430b27ba28458874e15738af5bd0b4acaec0027d4f94434a4002cb82a3d11f02ea955a12cd283854a5615ca6d75da7d4f945e8865c4528cb26d3b2244575d615d74bb35bec4caa, 0x4c6a8955dfb4f03be7ed241a6aa55400739e65140b1f5d1810c8a89b5c002a4c92bb685eed57e0000b87a41547cb2e9407ab554a50e23f8aa448cdd4aad0966164f74508b0e15734235be2bcac42d5ec0002e1e90551f2cb, 0x7034d2aa8a4a623479adb0fa6415426f509831670ab1437e705a4e1cc348ad0470b213939b0f1777a00028547d4a50e23f8dea058db1fbef81302a960602e0579e83ee0ed438a141e81dbebe63666cc002473666cc0027c, 0xbd04616323950b4c62851f3662441c0d34aa94c468f3244b6c3e990550aa8bc2842c82ac50df917a81d2734e1a43687404709cef5819691b40027d8e81d0001238da1b40027d8da1b4002d75e8a637a0005ae50b47cd9891, 0x1534ec9967145a40054d1f83f0000911a63cd29df949cb61588e80e039d480e80009c55b0e80000baa556882ab0ae536b1e88f965d280f56aa94a1cbb74b51fc6f22466d2ccb7ae75be54a1792f4a9ae216afc70914426, 0x6d68fa94a1cbb74b51fc6f50b4c68f9b31220e069a554a623479adb22a1f4c82a8554618bc26f509831675f9c1668107a0749c398691595d20ac151eb4978216d2b21d050c1e24f5363500c2975b83f0d81697ecaecfe969, 0x2d34b8e121142d15d12a2c9943680052b9d4d70b480005d4a2bd8891e90551f2cb0f56aa94a1c47f154cdd4aad15986d22c9905a46d0002d29f131aa25577ed3c0ef9fb49069aa955001cca2815d0a08c8a892d2001615ca, 0x99e0ba654d4366876cbc758d47517ea40bb31ce13ab68c2855134308b286965800a936a6ec4618e76aad5a26210ad80047a8dabf5204258d5766c49b30010547a23ea940bab42cba501e8cddaaa528fd0e46f8ab5d86d42e, 0x9ce871ec8001b50547a23e99f3dd1082eb541ea182cb9af0baa5568c2691181a1a2d11668722569cf26774a74668fde54e7a50002654f74488be67b4e00036a6bd4a05d5a20aa158608690b50e9dcc0c004151e88fa170da, 0x6061ead552947e8722addb4594b62ba1742d5fa79b5c6060006d4151e88fa6782e9ee886d507aa51149eca2f9f8709ec8001b50547a23e99e884175aa0f50c165cd7a955a22922f79270a5cb03434752872509dc8cdecc94, 0x11ea4e2fd7b2001658da9af0547a23e85d33ea502ead0f650eb03b2ebf4ea49ba528fd0e45545915e2823348125e13b5c42d4ad818001b50547a23e99e875819c284e8ad20450606000170da82a3d11f4cf43b65cea42e, 0xa3ee1c488381a6b4937a84c18b3acba8a4a6234cc3d42f031efc9a43a8641542aa40281d273d71cc564f52e97c00aca524b77b8204aab228693c6a0cb52ee647e065682e147106500091c710e20013ec710e200179032865, 0x1973b272c90462902c5212a2d6361f58f97d6b942e07a637dd5badb0fb7e56920140e825ea178300ff15b800460d72768cb00036a0a8f447d5281756899f0ba6bacb6076ee3d3d96fcbb90e3d250b4c67ca81244b6c8007d, 0x93c8727d4f99f94c542c939d916ce4a338ec89e5ca2f9568e30060d5818654b0303e677143a0141902d658001b51b60a8f447c0baa55680cab0a4f21c9f53e5225bb6fd729b5d0abb285b0d21a2242261322f97289a66476, 0xc2584d6580005d52ab44150cab0ae536b1b43d11f5bb8db42a4f37e4393ea7cab733686a7e61a47309565a306b92ae5522f792b4673ccc466adc002b71b51b60a82ea955a032ac2b94dae855bb6fc66d0d61a4730947a23e, 0xfa2441c2d24dea13062ce51494c46bd43017e7058e6550aa900a093bc591f0bbe2a20ec004c6a62a154c299beeb009ab1b63ea0b02a960602e13f8af3b87b81da8749231d56898402825ab3757c23a8d74020760022cc52, 0xa54adc6d0f447c0ed1fa1c8ab27510cf743a8b0b445042c9021383b001528175680ca8c20aac2b94dadae4aaa54adc6d0f447d3e694daa9372743d21d5968bde4dfe38539d42d3142d47e15a339aa89a3624498c0ed40adb, 0x47c36aa55680cab095b83b2a28fd0e5db8ab2764bd2d44285e7b9684586b8004fa85b3a90e21693a66d0a951000adc1754aad105432ac2b94dac6d0f447d4a81dcfa85a8710b49d3368541d800a940bab44150cab0ae536b, 0xadc1754aad105432ac21b43d11f03b2a26ba7cd29b5526e4987a5a0b4695acbc248bce103b0000ec1754aad105432ac21e88f95b9aea5324ed507a5a13b27c8da2a316e6aa279732a917a388a5319222d10000b87a415, 0x2a930a880017a26055b3e2a2002a4c2a1e8002484f09d58486d00005d1baa5415ad17281da59c34daeb70cb9c5243090650008fd0e489076002a541505d5a07a23e1b4195615ca6d6adc1d8cb9cb2410ea5485a5a10882e, 0x508b394525311b7e44c0ab320aa15520f49c5b46905135c1815ba734d85680c0e65b07c8fb83c11457cb90de114002a48de1bc001b708a824f410288a0003185930b56e002a684035c00298a85530a64898fd24e5440a284, 0x1e93db0d23045d2425bcb98bc847092ef69a67e95c9dc3e3680002e8a91ba16c159f41962b0da4603d000d6d9a68fccd9d4c4489d1acde9bb224eba154a0a1698cb98e28798351f88b38d214a32a2a056d87d1220e16926f, 0x266c9568800a62a14488d34aaabcd512f234c8d929a21f6b1d4707040a002a68fb1f60027d92f25e0027c4e343c5c8002d046b24c0a800a62a14b92810289a92601502800298a85070955422db2e40022b08a05d1523742d, 0x9bc4611c4d09d6897094b19268d54e00050a24446ad10014c68fa855383486613f532a056d87d122b4afca5349ca7000531a3e641428980a26b8302b74d806168a974cc4fc1c601538a0683a5653800102a81530a647e919, 0xadb4c68fc5605d05512cb147137981ca32a2a056d87d1220e168ad2bf294cc82a8554938b20d20b2144d730a1649cd3317440acd4210420009c59ab3500137a6e8bd6060001742d42b2163745444f2e60aa42538b4540951, 0x52ea306a06e64ecbd470f81f00002284c66813000271668cd000531a3ea0568aaa5500e1b62662f446a1e2f51f8db8000914a6a296883850a2c8572734ccdb90295404cf9caa00050a004cd89842b1c62f4b93a8940eb993, 0x42b2741746e9a6054b947190b15113cb93ae64eb6d31a3ea162b08a82a26055a9c0853430fa3f9c937981a1a2a33c540adb0fa4bc48ad15a57e529990550aa8c333949c83d0616d2c8348289ae2a8c282c854946db826205, 0x4185b4b20d208ac8c2924b13cd98aa33462a1642a4a362c02c19069158f059235419c0c8005e41582b0005e40d21a40000a062ffcaa0001a4a140a02e60715117531a3e1842284c49728c4f05962a114000013367512842d, 0x6588800a11461240190000294c68fa858ac228174548dd0b60a8f8c348c248211c2466cb419fa573c6731d742b3566823845d2164ecde6072e4a88ab502b6c8a87d25e2441c0d35a2b4b065f94a6641542aa672680d524e, 0x3373766ddd9b121951fcf65d887c32800a9a194328009f53e11021090b3750fa1389911d0949047485a7586500125643c859268f42a00005d1ba16d4a0655a2e5065c34dae680cb9208470919fa560c80002e8dd0b62b0da, 0x8e466cea1683ae8552847144d178452fd46a2b1104f89c786067000336751284fa88b86056000a9b85845000ad00043280085b528190650d35a2390320000ba37230197159b5dca0d20024f02e90f0564ac909e01510d23d, 0xca16c1519c36865b5c5fb33e6bced91d16118d2bb1324aec9723368687c49a3ae85516a7d9c8338002594375b87c00019c0c817428c348c22b4ed5a08d61eccb47622635c464403680003285a0baa54151e95a269865, 0x45d37a6ecb42a2a056d9150fb8289789107034f062ce3ce7d8d01aa724c9c0045605d0544527593526279e1262c000674f085a0ba0acfa9cb3a86d21a47a1e8cdcde8db7651fa119ecbb13c88943f7618a8009b7375208da, 0xa149f8f727e00163281532a609391350b7dc0a0aba62059a802849416d262bf54813562e0f0e0ac15f8004e2afd5f8004348f61eb6e0015358eb2f000c5a2b02e82b26a2f498423848cd99fc453c6731d750b4c51c260, 0x3ee098733232b414939a4b1822558800b6b2decd7b100007acf3ae95ce564f580048f7c937a9e4941f68bd1e77a00163531a3e051428ab502a614c91324eafc8234613e4fc6635052216c14104000b180a28515613707b50, 0x1a695568b1051494d57d0f22a1f497aa855427cd01aa77a7ad39b922b47dc733160014c68fa345a08c46d99f028a14488381a695568a8a4a63cd57d0f5b64543e92f320aa1553393406a9dedf92c25b5270d208e170f5b92, 0x8e466ccfa1a3ae8567347144089a2f0320010b58b21b1f13d92e4e21128698b00085a0ba0ac5662cc9d97afdbe88827b4f89968fd13cde9bb1065bcb96dcb4d634e6462a16988145a08d11d8db8de2ae8fb0394641048838, 0x340830b69642f45519a00b6c0c54c539f62c0012398a314001238df62a0027d8df1be0001754a82a3d03299b3a85a0c999f4a0890e14b98c0868eba159cd1c516a2660d1c11732f19c002a542d06433a7831562d5a269865, 0x96f186c621f44162a4db270000c86745605d0556821a3af4ae78ce64ea8e1184de9bb1bd93b2f4408ba4ac9096f2e508a2458d0ae12a85a62050a8ab915747d81a815b64543ea421220e069ad15a5832fcca34a6aa155339, 0x5d0558b07a33644aecdd8114cbd1836e9ed3e11fcde9bab4d1ea319cd0a637a3b42530a2ea7944f87251a2458d1a942d310282ae8fb03208b45882a855427cb697a6d8c400011264e8ba164b9450db800549899072eca2d]
private def sub_c_0_2 : List Nat := [0x52b0a14a80035a0ba0acfa8908fe6f4dd47b3a94ab160000c86745605d055883165a086a78cea4ea8c1880009f40c86745605d054cd912bb3760452309d53951b0da8588f66f23f9ec87d16c9996f632c53160000c867456, 0x4f2a169881447689055d1f60730a3522720824469a555a2a2957d0f22a4bd542aa3406a9de96d3d65e9c936c3b427db30c9274e346480019d1594acf3463055684e645d2de2f224be8725144995af86215ad70000ba0aa30, 0x31c000618af70c4e8004fd208410004ffa0340d345e749430c57a895484bc8a891070d58775ef208002f20c31860001745682a0c8672959e68e26ecde4631be14a75620c58d69c25ae1e8cd9126dd765092c69cd7622ec90, 0xbcd7ba99d0da8ca0d424fdbd77a687a77bd455e9b8ee0009f2f79044e143478d1031d444478efa243b967a5f4cb456fb0ee0009f2f7a7020898a925261a697a9cd0238274ef9504275415242a05080646aadda106383626b, 0x1aa001239040d60028a5ef4f80f8478f3122704e993a07c00138d1420943478d101dc9f2f7a70a4949869d39a04704e9df2a084ea82a83508a806aaa95517d835d134ba3bc1f20641d0141f0005e6bc81f03e0009f0775e5, 0x643394acf34713766f2314eac418b1ad3843267c03e0d68b9b72850292de2f303be88a055cce48435540abf530a647d91324ecf87713f198d414885b0503240054d12c3b80003e0294c5428911a69555791525e680d53a0, 0x3ec4cddb10a0017903a875000a16fba990294c4850ea21ed193424a4fe9314b2493e6ab5d82e60e81d000285bef4c70160541c79cfb3e64d00015ca2d4ca001239d33b4002a690431c0022a31d4376264c1040000ba2b415, 0x19cc418b1ad3840ba0aa959e69d518a388df37a6e8c965f2bcc749a8bd261125d933f0ae7321e07c355428145027698fb03530a6493a658be2848307469442859cce0e80001f2851aaa06fba986942bc3a8284d58140b2cc, 0x30861000014a62a151c23fbeeb00ed31f57e9293fa4c186a5afc9ee3d082503be530071dc42d700091ce39c70014c70126840cafc0002e87f06569a2e2e11793b80005c22a6a5d8449764b410a00137a6ea3d1920022b032, 0x9fa34d54aa800ea058fae8af438d036025ba000d6a3f9f0a1698814a3e3096ba815b61f4978915a2b4937df959ca2929990550aa9271841cc5657482b3b27e925e0856450d278d452ee947e2dd001534ec9d9000824c01ee, 0x2e03922f4a445c1d00041505c3251fe240d63566703e5027698fa4250b4c40a2985337dc725f48d69a15fa4a4fe93061a4955ab9970aaa54c5d8c1b625e6002988af10c9a134000bc82184300035ab753e263544aad3c0ef, 0x709b1398182b4b615a8920782017126c0013ec94128000051428b3130a614c8fd24e46da031600066cea2509f4c185661845ad7271b100011581902e82a339881c235ac583a2361928fd1c4f82148c13badd1aabcc1f281, 0x3ae8544c47116689a3832f6208ba7c23fc3137a6eb039c938dae43c62ca056d87d2504bc488d35a2b4afcace51494d579a6320aa15524e3545ccb217a1a4da8d704e13cc392282b0ba351922900ae1c0a1b084d82a82b800, 0x5c40026b4d7166b60004d79acce20aa3e47f31d3e80005c1d30d08a9313c21435c8ad0553ac922e5762ec99b8bd268eba1545a9f6721470001d2784560640baa54151e851c32a85a62050cd9d42d064e8fa5044870a5cc60, 0xa629f4174c782aa614cdf7580b888320b4949fc2da4c620a254b2a449247c999ee55a999d9ae60de08162af90e01255836c0009fc61b56620001601d03b4a16fbd31c0581505a0e3ec7c9f3a0b00091ce81d000135a6b91b, 0x1862f9db296bf2e226f18428e0005e927694ed8005e417c2f80001450aa049412f12234d579a6354e85d280005c22aec5d933726a2b1c235abc13ec5f9d2291428146d8a049412f12234d579a6354e85b6000028a1450ad8, 0x2e451e7d21e9ef32916a243ae708a380005c1d30d08a9313c21435c8ad0553ac922e5762ec96833717a4d03245c51ce11ad6d84291222885717e5221e9d229142d3102828459ba5530a66fbac04164188d9da3a09293fa4c, 0x15282bd680d21d12c82e82b5b94a8f81933e91f9470015282bd684b20ba0acee9e186ab70691150a13aa1b6b93ea4921c0e80022b0749e015d4a9470ae0003a4f08ac0c817415c3422a142758bd7624c35cbb3248cd968, 0x5a0ef9e85d90640ba0aa1b31c0edb74f87a4002a4bd07a0002774edaf8f40004f65d8225df0000e95282bd680640b8349479533b56835c87b0a20ca3b46aef90db6e9ec51c004159f511844cf647e8726145544a8b2643be, 0x412f84190008dd37864ad3a560f86aa85a62051409da63f7dd5fa4a498a5afc9dc3e68050640b7ae002a5057ad0965df56e28e1d0174159f53a91f8c97a4000a38740ae0ba0aced5a0ef9e94fa9d48fc64bbe00015c3a4ed, 0x52c4eafc9dc3dcf50c0201412f842b80005d52a0a8320af5a12c87428eefab73d21f11bae503b6d73e22a36e45cb422c1c993b215eba389e68696e83e1aaa16988145027698fdf757e9293fa4c52c4eafc9dc3dcf50c0201, 0x42d0b216a366dc0027c03205c86e2a05733644844a1628f0b02b800a921d0a380085b11114a2883a1d00021bb94dae7c02e8a88ba3754aad10556821a95516216add3928d81f4791aaa16988145027698fdf757e9293fa4c, 0x8390561607443ab76b9cb7ade8ba54af3bb511eeda1c0e80010948947e85e4bce7432bcc0058c44c8bac6cc8b1eb74004f805d0542bc56470db90d1c285a8d86710a4eeb757983e1aa5c140c5e1c88ba522770000c8cdb27, 0x6c41ac0001450a2cc8db547a4002a556819c3380061e4635a1df000336c9d0bc475e60027c03205d0553bcf34708ea2b4ef436b40cfc95904225088744ee002dcc4cbb3626c544d2088a6b3d68ad35aeb621bb95726dd5bb, 0x5a09dc64857471159ec80052b3bd3b8009f00c81754a4ef37a6e8c95a6bcd684ef77d342638ce07c1ac6aa85a62051409da63ec0d4c299beeafc93a4a4fe93061bd24d0a5924df999c7cd56a0c485052612e1554a98bb183, 0x293a638a2d539179100ce0015283299bad00b8e14b98c075d1721565f1c6382260d60001954a0af5a0328ce8ac66e16cd043587a758570001ae7c02e7b33ac648576dc86a2b2303850b4852360ae00035cf80640ba0aaf3, 0x5d056ff22d50a05274e1e4709d6674de9bac0c6ab16502db80008a392881184935380022b4f80640ba16cd03af87a794e94608b44545e2140002bcf806552ab4065327158cd9d42d094035a2485b34269c72c4475f0f215, 0x530a655f9274fef493280019c15e7c03205d0562b10a53917aec49845cdbaec9c22d089212c2b4ca8c14aa756d88e674cde148a169881474b7dd6020b3b47412527f49830c5f296bf2e20c210a0013ca592654ca000ebc56, 0x84a89119cd04ca0017d4de9ba8e56349550b4c40a0a115747d81b6c502b45542aa2c85b4bd3666dc0016301450a2ac50a9853249c8990668cdb0000ce9f00c81754a82a8e1df4de9bb3401f0d5484a140a2813b4c7e67303, 0x4613c90bbbe8524280002e82a86c1d8ce0000ca7c05719cc9d79ce90ae000670579f00b88521b8a97291736b4ca7254e276954338004f805c4290dc5445d2e65bdca6d71b82b8328c31462c5d96b8f293b1d44a099655b6e, 0x4e6cd0bf96c7885b0002f32317f9634bb9728a993800a9b7ed510efa297bd3e2635573f403aa95517e071a8350834ef9248032645468d648d7f16c9b112c588e70bb2f8d6d798003850b5122650011581754abb2196ec08a, 0xbf23a88b9f73e6ab507a0c526f9a0a1e9688002a50ce8acefa0aa3f4fa0b997a27984bf4cdcddbe8c9d428146074c68f9d44a0a056d87d1220e168ad24df7e529990550aa8c333941e939061641a46b827059610c3455048, 0x5b40347429b078148001aa340e49b70000640ba0a85747f3797ec3c47233a2b54a77c9f51819b9bb7d193a85028c0e98b2f2d07512861885689e65a243851804c16c530a66fbac024e3f4ed31f6889a12527f498d014b249, 0x2d0751286188573794e230926bf61e34497289216ccb2a2a056d9150fa4bc488381a6b456926fbf2b394525355e641542aa30cce507a4e418680d517a3d6349b71f704c55473323788568ac8522e2dc174a4b10c0ab043c3, 0x1227c8f9ad5514ad2f78efa5f4cd4404b00066e98d1f5a2640691ae550751282aa2c80501732f5fb0f0bd36613cc39228481a8cd14b84b40a1200003282a15d1f8ce21466c174ddbe8c9d428146074c68f9c9a95159df27d, 0x8e251c4c303a6347ea545677c9f4b41d44a186215cde4482aca8cd38e4a056d87d122b456926fbf2b3945253320aa15518667283d2720c2da34828848926055440e63e8565f3ae92aa7e9e24e62fc0540004b3eef9d44000, 0xa620528fb030a51c4a389802b2e63006b44f34d190b362d39940adb0fa5b13b091070b456926fbf2b3a49c3c51494d542aa30cce507a0c5105e8b98e66e05680a8000650542ba3f19c428cd82e9bb7d19381450acbce4852, 0x6105f82ccb498489d5a0003ce7d9b716c00005298a852a2a048a87d25f828488d359c79cfb2af6dc51c004708bd268eba1544d1c4290000af528190ce8acef93ec1547e428b419b3a89430c42b05d3766f32fbe872593a85, 0x5697dd601da63eafd3424a4fe9314b5f93ee7cd07a0c7cece4e3b8402a00298d1f4fa8c00a285502b6c8a87d25e2441c0d35a2b4937df959ca2929aaf320aa15518667283d2720c1a46b82716c1cc7d0ad3e74e6554553c4, 0x7ccc3800531a3e05142df758082ced24a4fe9314b249bf27a0fbaad41e81df32e62f0201382ea05256b0494700015c6703282a8fc8519b2d075128618856994ebc5605d3766f54a77c9f40ac5ebe014942d31028c0c4c147, 0x10ebd443800a6347c0a28519c75e2b41547e0ba4d45e0a48c14acc728ea056d87d1220e168ad24df7e56728a4a6641542aa30c5e107a4e40e590bf30e1cc7a8ad1597cc9cd749551540ade1a4b2ce3004f3672ce000fb1e8, 0x554aa097adb514398acae90560a925e085b4ac8740702860f14724f1a8a5c7d8871d6098aa9fa3cd34de897310e00298d1f5a2640698911e69543ea53028a16fca4e1a46b828a053cc001c99f53cd3c6082321d600075833, 0x4ca75c0ae229e4a140a30313059c4532f3928c2388875025458b4b99a689c0a80046005298a8512234d2aaafa1e6989792835421cfb1f272621c00531a3eb44c80d31223cd2a87d4a605142df949c348d720fa1eef5579aa, 0x7ceba4fd1e60000ba0a85747e054648ce8ad3766f032a9466cea16833e94278ce6c30efa15a7d4ca75f111519721ad172309683ac0054a0caa5679a1777d0a4438000ae33a2b02e82a8fe6ecde064428cd9d42d09430c42b, 0x801000054d1a4458200605ee1000003205d0542ba3f19d1580a8c910e67c75cf19cca04488d3324a2879a85a62050c33395b61f537df941e830f31f33eef9c0a80012264a98d1f5a2aa9542851a605287a53514398fa159, 0x32143cc328a0710551f83205d529df3394190a637cc780c85d0e23051066cea16815864c732506b8994fa1de2b4565830980a49cd749c90560a925e085b4ac8740702860f14724f5363500c2975b83ecdb3f119339863133, 0x9ef32044a1f5a1250f3000bb28591cc488d4bf6c48eb0005a11622585615c0041502b3e91f8320811590e5db8ab1be96a3342f0acb422c080001408d31223ccc95310fa94c0a285bf2938690159f483d6da6fa3eb45552a8, 0x41e34c79986a955a0bc2078080b81d9009bd374202d34a6938692db4df47d68aaa550641818321d65a677cac92d0662423542258639c6a2f4799164b797013855a050f56a8508475f0c44650956c6c58001c95a125102800, 0x92d066242351568462817a6232102ca3b60b2506516a142d198a8ed784328004fb1da3b4004482c28446904e40a1ea235aa45a28423ccb6225cc4a8b16c8c44000159f50551fc5643915637857502244c9531028a143edf9, 0x8ac8722ac6f0aec586523242d0b465000502244c9531a3eb44c80d31e61f52981450b7e5270d282a0567d23f8ac8722ac6f62c8965c4b709c15d07986a955a0bc2078080b81d9009bd374202d35b69bd552a86065a677cac, 0x2da6fc4f24b48a0ac6a2975203f08d070286bd5360b237e00048992a6347d68aa85545f80a0d31e6d9c6027a36c6fdae9bf0000b885087192428002811226494281455e34c17415076870801987385a80041502b3e91f832, 0x5d0540acfa47f37a6ead3064328942811a6244c9285028abcd316a2145a05635c9e266cea2501e74c43ea53bf29386951f5a2640d72aa55143d6da8a4ca75c4c23299e8c0294d38e4cbd7e9c92c889e44c719732c4288ab, 0xba0a8159f48fe6f4dd5a6100194562142b215b5c4cb3c4eb9514652e6304cf45a855184cb8e28986500005d0540acfa47f3766f0325022446999250a051578405a6328941a62d4428cd9d42d09430c1bf85610000040, 0xcb624452308ad4581dafd89085908c960ae0000acfa05d055836180ae66c895d9b136284532fb1963513a2db1f3202b80082a0567d61860c0b91fcde9bab4c1954a1955a01da1c8ab1bc2ba25bb332875d894613bd02857, 0x640ed0e4558de8b112cca1d68c277a353cd1cc650000ae0520a8159f48fc172856061026ecde065528b4573971176280654b28711cd6f8de5a656496890545b607ab543280002e82a0567d23f9bd37569832a9415cb45d9, 0x51a35871a835089200ca46bf8ac4ad880528a455802e82a0567d23f9bb378cd9d42d03b9286188569947e8412723280005719466cea2500ae0020a8159f48fc190ca8ac42865000a941946505705d0540acfa47f37a6ead3, 0x65529698574f898d512abbf69e077cfd1a6aa5540075d038cc8e0251232aec86527222a145d86b8872bf05700098e921941a6a8817415460c7d031e78ad89c1d93900098e7eaab550aa5512784f83bc03840bf634d74191, 0x5478054383d22ca44b5299560b10c786d4d65106a2a755c9581d15c5cab297580600c0005103931e63c002714b05a80005705d0540acfa47f3781954a0ca85e20c294668c4b4c561d60ec9c8000800ba0a8159f48fe6ecde, 0x3e683d064136b88c27347146489a65815000a44a285a082bd83680048e6301e800532a607e81450a26093a670d401af6a7f0e00a01e9450b41057b0060009c52f03d00091d3fa67bdb7c693502c36a8292194598a2529091, 0x35a3d01941542d3894a8874713cc200000640ba0a8159f48fe6f4dd08015c9c99b3a85a0560ca4a0c1b0c285a620514c2995810aefbb0324e8cd32c6f98e2607ea1c8ac75ca8cb98c08b50a80607a1b41424a498a5afc9f7, 0x9623280019b3a89400ab4d2d13d81902e9ba15d19a251951712121e9d33ac648570008cd12c5c95128d0f22e9f43280019b3a89400ab4d2d11bc2ba1e0ae0027d0159ec3d01902e98f341122329733891723067e15c00015, 0xc000cd9d44a0055a69689ec6b41902e82a15c650da43c8b120c5c8788cd1c4e24b8869192429571ed16a158a32757e85700015cb40159ec6b41902e82a32a682329c53ad1c0ca00066d19a259d68691ccb39d30f116bca, 0x156725102815b61f48aa420a82441c0d35a2b4b065f994694cd02a8554ce50616d2c85e8aa334016d818a98a73e02c0001450a26298a98532b02fb8061fa49c1e86d0509293f85b498a5924aad5cc201750291a46b82d2f6, 0x91c488d31e6649452093dc72df08570000567b1ad1e80bab729c4b3178eba2d07a000cd9d44a0055a6968a6347c0a2859ec6b47a03205d52a0a85784a8e67156e52a96679cea3ae8e1df2754c137581c6f973178032b9, 0x1721dd24a6a49416d4b3a409a0757a01d0017903b8770017905c8b90014c68f81450a24469a5551494c79d0f0faf51dedf94021b4ee1de1cc1b400531028a152a87dbf282469d0f77a244799804a6a2a8f8577c2398f806d, 0x45b2a9e536b6bf15ae54b99e47512801450a260b45311e905617af046b1dc36a81368c7d4c299bee3f40eb151da3292560240c801fe01d000a16fb814a62a58181dc3dd7e5f0a011940014ca98226a16fb8141560ba0ab3e, 0x9ec6b47a03282a9051d4fa9d686a7483d8ad2ad16caa794daee535f03b0a09c86d5026d18fdf779c5730281d000928f39dbc04819003e02b80024a49c42a4e4000159ec6b4cd82e017379a6a410648ea75a1a9f53a41ecab, 0x162931125c4b35b80580002a6b47a03205d054cd9d469a94005cde03b36e12c3c07a8e1e54f14348c9374c546002c000159ec6b4194e24b8869192429571b516a159551453b2fd07a0001700b9bc66cea25002ad3698a85, 0x85298e7eaa2a297bd3e0ef55601d585fb1a77c954aa8bf038d24019522a0d4219151a359235fc5b20695882c59b7e66b4d286a818e089636284c523787ef1b2644f40cc9110e23f7b70ee401fb02a0000a8f435b3d82019b, 0xbb3626272145443bd3e5144c6aae7edef00eaa5545f81c6a0d425f91a77cafd991513490ca03245f3f92243a47f0aa7a20638279d0fb9890a0c80054da931390a41c8408aa154f444487e32832001880524c803a002a6d49, 0x2ca27cdba1f9902c8ba9c46bc0c8005d94f8a8a8a2635573f6f78ef00eaa5545f81c6a0d420c71a77cafd99151a35924019522ac1235fc5620b03f29426a18809d08325624cca128520540e8329aeb6029aff02a002a6d49, 0x5573f5515ef1de01d54aa8bf0645449e738238d41a84bf281ad4c2648810d17c1c21088ad5dd8900c75cc03d001525510efa297bd3e2635573f403aa95517e071a835097ec69df2490064c8a8d1ac91afe2d903b6a55b279, 0x89735e6ac7b16471108a215ff84e4e8210690e90a39887a0540054d9ad34a3c83d4261000054d06535a694744420f64e213064002a6dd902a0ca6b4d28e80f5098a4bb13d10e015001526a6a214c7490ca5141a77cafda7c, 0xc416a40ea1e8d49e5202218da0740046f8f69050ec6a03a002a4d4dbb29f1515144c6aae7edef1de01d54aa8bf038d41a8418e34ef95fb322a346b248032a4558246bf8ac41607e5284d4310135b37e5448150656242001d, 0xbf634ef9248032645468d648d7f16cc6a8e89012083d989370b10963627385d97c6b60c8005494f8a8a8a2635573f6f78ef00eaa5545f81c6a0d420c71a77cafd99151a35924019522ac1235fc5620b03f29426a18a25cd5, 0xa0cb97f8b10cc9c99197628065ddd3027b60b474b1e05a002a4cd686236c1e832001536a4cd68f28864e2138620f40e800bb20540e832b12878200150015340ecd29aca8877d14bde9f131aab9fa01d54aa8bf038d41a84, 0x26a18809ad9034b3704c6c48909e0c0504488bd972ff9752e0e28884440b638dbb05a00009a639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca516c81a59aa7f04992, 0x1c6a0d425fb1a77c924019322a346b246bf8b666b01d0645884b1b11493f2dd02d44284edddd803a002a4dba4f8a8a8a2635573f6f78ef00eaa5545f81c6a0d420c71a77cafd99151a35924019522ac1235fc5620b03f294, 0x26aad31cfd550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f294a4865293502a09415502d9034b347829a6823e86cb7805a002a4d4d5443be8a5ef4f898d55cfd00eaa5545f8, 0x1c69200ca91506a10c8a8d1ac91afe2d9034ac4162cd7ef0dc4104000098e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f294a4865293502a09415500fa1f30dc19000, 0x4f3761f81b70cc00131cfd545452f7a7c1deaac03ab0bf634ef92a95517e071a48032a4541a84322a346b246bf8b640d2b1058b354facf75c100a4bec7ba208200004c73f551514bde9f077aab00eac2fd8d3be4aa5545f8, 0x64100d900889cc70d59406c462e7a1f7746524ec2e0102f34332213fe9e5091ac7fa054005d94c73f551514bde9f077aab00eac2fd8d3be4aa5545f81c69200ca91506a10c8a8d1ac91afe2d9034ac4162cf8f68490e1d6, 0x9fb7bc77807552aa2fc0e3506a10638d3be57ecc8a8d1ac9200ca9156091afe2b10581f94a1350c404e92194a4d40a82505540b640d2cd1e0a6afca8953eb3f04d083240540ec4b9af354596202ea7117fda90420d016863, 0x322a346b246bf8b640d2b1058a7d67821364eb8a49637d89c84a82d00152410c6d4890ea1eb98042002a4dd0b936a510a794248464ee1303b0f5cc0210010920ac7fb97746e6dd44457540e800a93536eca7c54545131aab, 0x9fb7bc77807552aa2fc0e3be5490ca526a0541282aa01f464a8419549006548a8453f8241f8956389c8a016378c0c8e98400009c59983200153531cfd545452f7a7c1deaac03ab0bf634ef92a95517e071a48032a4541a84, 0x72c0fc4a9a16386aca037105a002a6a639faaad54aa2a297bd3e0ef00e34ef95fb5517e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca506c2d9034a7d679b2080fb1e3949080002a6d49bf698c699b25449f28a2ab, 0x5449f28a2635573f6f78ef00eaa5545f81c634ef952432949a81504a0aa807d192a10656fda48032a4558062322a346b28350891afe2b10581f94a13518f12c0a8135b37e54fe09165880ba9c45fed040f82d068d5420436, 0x581f94a1350c404d4fe0986ce581fcfc3424f81ab1c042254d594010cdc433000a9a98e7eaa2a297bd3e0ef55601d585fb1a77c954aa8bf038d24019522a0d4219151a359235fc5b20695882c12c6c67e0357d806c1a000, 0xbe5490ca526a0541282aa01f4b3c0a9e8068a0d425f90cc0850302100098e92194a297bd510ef59e054f427c5573f403aa95517e0718d3be549a81504a0aa807d192a1065541a8418f7ecc8a8d1ac9200ca9156091afe2b1, 0xaa552f0b10493176712c39342494d2b9e1100010da1c8d2204002714f9452f7a70bd698d510ef55601c69df2552aa0465fb322a3471a845068f91fcde9ba49c5eb530cc0015127ca2898d55cfdbde3bc03aa95517e0718d3, 0x86c9c84a8e90009c6a5c4c872258d896234ad69f593c036e44a902366436c002204368f921c7e1b200138c154529f5318d34f945155def4e17ad510ef00eaa55408cbf6644c9524a7349a81504a0b7c871aa0a111ba5421b, 0x58a503308882a8a4342d9a494e5449f632549a81504a0aa82842cf3a6365da0dbbb37610a42332a3e9a18931d2e586d8004e298c69dfb3709f4c927c54545155def4e17ac77807552aa0460e3509420d093e9a8d799c166, 0xb99724ff1b27bc070119a19a91d59c1038f4fc9a589b6ed894498230009c6a5b92346501c8bbb0464d99d0230009c6a954b4f9452f7a70bd6aad542a94c6a88778071a77c8465fb322a346b0e35069200ca465621f93125d, 0x9b336d1f0930009c53e514bde9c2f5aab550aa531aa21de01c69df21197ecc8a8d1ac38d41a480329195887e4c4974162940cc2220aa29b9a9f4342d90354929ca893eca12fca0e32549a81504a0aa82841d3aa552c6dc69, 0x425132159b1342fadc69d613600138a7ca297bd385eb556aa154a635443bc038d3be4232fd99151a35871a83490065232b10fc9892e82c52819a0aa2910354a92539a4d40a8250554008c928938731f493c3b90084411800, 0xcd05511a2910354aa58238ab0684dc9893284cb289f36f131af1951f44f9d1b96724524ff1b2280eec118004e352efd9924c74929cd144f97bd385eba4d40a825051a77c9512ab1de01d54aa811838d5050859e6650f103, 0x280524ec01c064b80118230009c55157a1d42193e514bde9c2f5aab550aa5318ef00e34ef908cbf6645468d61c6a0d2401948cac43f2624ba0b14a2d9a494e4e9a84bf2839449f651e64a93502a094155050859e1a13e9e8, 0x9ba100005494c7490ca514bdea8877acf3d09f155cfd00eaa5545f81c634ef9526a0541282aa01f464a841950277ecc8a8d1ac9200ca91560a0d42246bf8ac41607e528b640d2cd1e17e544a9f10c819a0b550804f9cab8a, 0x9b73752092534a7ba7a394744608ea93e292f18108004c73f551514bde9f077aab00e34ef95fb552aa2fc19151a35871a48032a455828350891afe2b10581f94a135027490ca2cf3eeed02024448530420000a930e9cc23f, 0x1536a4a63a486528a5ef5443bd678159a67a13e2ab9fa01d54aa8bf038c69df2a4d40a825055403e8c950832aa0d420c7bf6645468d649006548ab048d7f15882c0fca509a862026b654f834b52084d90230818521d398, 0x1de01d54aa8bf038d24019522ac03119151a35941a8448d7f15882c0fca509a8c789605409d2432949a81504a0aa816c81a59a3c14d28959f8247d02d9a67a0109c101ccb9928a40100fe1b61303905dd1a2f376785f4808, 0x1526fda631a7452f92a24f8aae7edef1de01d54aa8bf038d24019522ac03119151a35941a8448d7f15882c0fca509a8c789604d6c9c401d34d970a4b538520ba2f45b2e65da23042002fda631a7452f92a24f8aae7edef, 0x3dc8bc11a2d3813d0d5a419b672816a267680b400549a9b7ed318d33653f551514bde9f077aab00eaa5545f81c6a0d425f2490064c8a8d1ac91afe2b1512a7d679563c2fa00e02d0644d8168004e2cec168009732ed11823, 0xc402927e3b47d87dcab01b064084005494c7490ca514bdea8877acf02a7a0045fb1a77c93e2ab9fa01d54aa8bf038d24019522ac03119151a35941a8448d7f15882c0fca509a8c789604d6cd083256a6276148750fa0ba3f, 0x8aa8a810800a92022ed0218540050e5db010002a6d4902a086fda631a7452f92a24f8aae7edef1de01d54aa8bf038d24019522ac03119151a35941a8448d7f15882c0fca509a8c789604d6c81aa486514facf3d00b4b11b1, 0xfca509a813a4d40a82505540872eddda1f4e8c16da984d6aad58432108bc19000a9a98e7eaa2a297bd3e0ef55601d54aa8bf038d41a84bf634ef9248032645468d648d7f158ab012c06c1a82d001526125770028fd0e578, 0x26a04ed4c264884c28022f838421155ac9788841e9bd4532030b35547e72848380068002a4a63a486528a5ef5443bd678150427a0fb8089fa9f1558071a77cafdaa95517e0c8a8d1ac38d24019522ac141a8448d7f15882c, 0x68002a6d49011764195d80693f109c6c9329127f43b45e8fe2fc4045484a33032001526a6dd9065760108084f8a8a8a2635573f6f78ef00eaa5545f81c6a0d420c71a77cafd99151a35924019522ac1235fc5620b03f294, 0x3560d23624407b0611783400098e7eaa2a297bd3e0ef55601c69df2bf6aa5545f8322a346b0e349006548ab0506a11235fc5620b03f29426a18809e09a10649226138308ae5d4b8445350d08506460f40054d44284edddd8, 0xbde3bc03aa95517e071a48032a4692194a4d40a8250554064544acfc13420c90150100ca151e80696a613614a008be0e223979081111951f53521a1a10a0e298d01c010002a48328540200add94c6aae841921493f27a5ba, 0x1c6a0d420d3be49200c99151a359235fc5b26c44b1624890ec0a93047f37a6e1ca2f8d6c0a800a9b5240444c9f89120c22fb2d55d31aaba1064a154423568ad0f03d82d1bd2081500152409dfb4c634e8a5f25449f155cfd, 0x322a346b0e349006548ab0506a11235fc5620b03f2940c44d4638088993f2dd54e02b12f10432c27356295fe45e08c04000a92022264fcb755380ac6c02a002a6d490111327e5fb5443be8a5ef4f898d55cfd00eaa5545f8, 0x8fe874190150016eede834001526dd4520108a219427b800541922b4811410f21d90d6eedea3fb7f10e5bdfe02a0027acf747e8fa6e8320010563fdbfb776f00a800a9298e7eaab550aa551514bde9f0778071a77cafddf8, 0xfca5292194a4d40a825055418241edaab52107105fe1fb2e65da2a8553d51185f2633559285307a002a4d539331feaa03243a87a2d4688a718116240455556ab4168875610b21aab53b81e800a92022dd0157da0d2de499, 0x1c69200ca91560a0d42246bf8ac41607e5291480a83d22613c55e21b5310e1d27947e0c90f48602a002a48158a402009a639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c, 0x9fb7bc77807552aa2fc0e349006548d2432949a81504a0aa80c8a8959f8268419289910e1d0683ee8fc194dd87c17cd5a3e32a3e9c5c466380700e000a9202131cfd556aa154aa2a297bd3e0ef00e34ef95fbbf0645468d6, 0x8000009a7c54545131aab9fb7bc77807552aa2fc0e35077ec69df2490064c8a8d1ac919425fc5621fafca89a4865167cf59ee0c8341f73a683a1241551e8a99c4d71107a121bb407a002a4808bf698c69d14be4a893e2ab, 0xbf8ac41607e5284c70485fc4084e35ad93622580984080e2cc29c4b450cb853cba9712805a1bd480d01ba43b1be26c0054d42788009dfb4c634e8a5f25449f155cfdbde3bc03aa95517e071a48032a45582150831d992853, 0x51a35871a48032a455828350891afe2b10581f94a22b1363f47adba80e14d950499356ec4d800a9b52515aa24f945131aab9fb7bc77807552aa2fc0e31a77ca92194a4d40a825055417ecc8a8d1ac9200ca91560a0d42246, 0xbf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca5292194a4d40a825055418240a81cc4084e3583d0be4c44dbf59356eedd0fd0800540054da9284f100134c73f555aa8552a8a8a5ef4f83bc038d3be57eefc191]
private def sub_c_0_3 : List Nat := [0x1a77c924019322a346b246bf8b64d88962c404d48ab05620b03f294a4865293502a094155001a59a3c14d3a80f02f660cdc16614c91a41646eca5f14c312d680e000a9b524042639faaad542a9545452f7a7c1de01c69df2, 0x2a0ec80f8766460f5bacdc3129065f0400009c53e514bde9c2f5a635443bd558071a77c954aa81197ecc8a8d1c69200ca624ba49c2d2fe07a002a6a63557420c91ab5e7882fdaa21df452f7a7c9fa01d54aa8bf038d41a84, 0x3eec8a8301036105f601c00153531aaba10648d5af3c417ed510efa297bd3e4fd00eaa5545f81c6a0d420d3be49200c99151a359235fc5b26c44b162026a45582b10581f94a52432949a81504a0aa800d2cd1e0a69ad8cf, 0x17a5400db01020002a68155e7882fdaa21df452f7a7c4c6aae7e807552aa2fc0e3506a1069df2490064c8a8d1ac91afe2d9362258b1013522ac15882c0fca500d52432949a81504a0aa830485f262070200e0020cb407053, 0x5e60727acf73ee74c0811817a49c2d35b65a5400fbb2020002a6af3c417ed510efa297bd3e2635573f403aa95517e071a8350834ef9248032645468d648d7f16c9b112c58809ab10fca45580e0020cb40705303f305d93eb, 0xbf8ac41607e5286484257a10c19a0aa2a4532f25e91309e2ad6081c0015340a80802698e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f2945b3490ca2cf2c4258d8e20, 0x1a77c924019322a346b246bf8b6558a91561420c900e0a607c0e4469ee6ad203925169e640c6a2ca27cdb9a116b354200004f8a8a8a2635573f6f78ef00eaa5545f81c6a11418bd02634ef95fb322a346b248032a4558246, 0x1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca508c0bd24e1682032d07a2c820000a9202008443231452f7aa21deb3d31d243287dc3444c043766d48150269f155cfd00eaa5545f81c6a0d425fb, 0x557420c91ab480e48d0c6a43a87ac4a8b93d1191009b000a8877d14bde9f131aab9fa01d54aa8bf038d41a84bf634ef9248032645468d648d7f16c8b22ea711b08780015240401088605409a639faaad542a9545452f7a7c, 0x1c69200c99151a3592328302a1005dacfa48650040108867dc3444c04376409a91560a12fe2b10581f94a19207a1d8598b29aaed04dcf710890f0b1048c28b853800a93452f7aa21deb3d31d24328022219f70d1132ec813, 0x1a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f294a4d40a82505541824c9076166ed213c6d1f20fd08b254f217c221069eeca842243c2c11000549a9b7ed318d3a297c95127c5573f6f78ef00eaa5545f8, 0x556aa154a7c00e34ef95fbbf0645468d61c69200ca91560a0d42246bf8ac41607e5286484227d0cc7a20abb445490c44066001526a68a7081452f7aa21deb3d31d24328020084433ee1a226021b5204e7eaab550aa53e007, 0x1ac919418bb5097f16c9ce0100422186889808409a91560ac41607e5283600d52432949a81504a0aa8304d08324110334469ee6c82f9ab5fe315391636b6f20318f907ec7022000a297bd510ef59e98e921943ee1a009cfd, 0xa607e6abb40c621abd4f735626dc93cb27c03800514bdea8877acf4c7490ca1f70d004d4faaba10648333619ee4f8d5b920c6002a4d4d14e05531cfd556aa1548402f97ec69d14be4a893e5ef1de01efc0e3490064c8a8d, 0x380258d89626b20400054901004d31cfd556aa551514bde9f0778071a77cafdaa8bf0645468d61c69200ca91560a0d42246bf8ac41607e5283616c81aa486514facfa106480a81089910c108683ee100e70bb2f81e02200e, 0x65055152291032f25ec9822613c5581002a00138d52a969f28a5ef4e17ad55aa855298d510ef00e34ef908cbf6645468d61c6a0d2401948cac43f2624ba0b14a2d9a494e693502a094155025793562423102bb2ca22616f, 0x32645468d648ca12fe2b10fd490ca526a0541282aa0561420c912b350eb19202504a0010ea1e938100002639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca527acf7, 0xbf8ac41607e529490ca526a0541282aa059f826841928d884c0a85f2626ac2055793165aecc61bfc0110c48eafc770808259e28589705eb74cb2dd8490080013e2a2a2898d55cfdbde3bc03aa95517e071a83bf634ef9248, 0x49006548ab0506a11235fc5620b03f29493120412cf59ee8708c21b93849c2d628092cac220004829026e025001536a480801d0b131cfd556aa154aa2a297bd3e0ef00e34ef95fbbf0645468d61c69200ca91560a0d42246, 0x98e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc5620b03f29443886e4e628092cac3180001003a160045e698e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e3, 0x3e618ddba2e9791951521b8be1d8004fb25218c0000801d0b0022f34c73f555aa8552a8a8a5ef4f83bc038d3be57eefc19151a35871a48032a455828350891afe2b10581f94a0440813d67b91824e16831c9a09241995844, 0x8f3199164b845488e150760015340400e85801179c51bfc11001a180ec10012c810880013e2a2a2898d55cfdbde3bc03aa95517e071a83bf634ef9248032645468d648ca12fe2b10fd490ca2cf9eb3dc341f72308f678cef, 0x43a87a4e088000a8a7acf70650904357a01e00155a639faaa154aa2a297bd3e0ef00e34ef95fbbf0645468d61c69200ca91560a0d42246bf8ac41607e529490ca526a0541282aa05b2069668f05358240600f9a803000549, 0x5620b03f294a4865293502a0941550609a106482f931356c8c205578e765ac79a1bb331230d8b4836362805f0015340400e8591b109dfb4c634e8a5f25449f155cfdbde3bc03aa95517e071a48032a470480c01f03c28473, 0x4c634e8a5f25449f155cfdbde3bc03aa955023071a48032988c8a8d1ac9766bcd60a67119509b001536a480801d0b23621302698e7eaab550aa551514bde9f0778071a77cafddf8322a346b0e349006548ab0506a11235fc, 0x51e8a91488102003c00271a2837531cfd556aa154aa2bde9f0778071a77cafd88c322a346b0e35069200ca465621f93125d058a516cd24a7349a81504a0aa81422579352602310213688e5ecbc15613c8981002000138dfb, 0x5097f15887ea4865167cda9b8460f7123854ec83a8100015340400e858a8877a7ca2898d55cfdbde01d54aa8bf038d41a84bf634ef9248032645468d648d7f2fca89a4865167c6c4262202fcf59ee0c8079f73a683a12415, 0x11800009a639faaad542a9545452f7a7c1de01c69df2bf77e0c8a8d1ac38d24019522ac141a8448d7f15882c0fca509385a65a220005490269f1515144c6aae7edef1de01d54aa8bf038d41dfb1a77c924019322a346b246, 0xa9203807808858bcc080880197ed318d3a297c95127c5573f6f78ef00eaa5545f81c69200ca91560168c8a8d1aca0d42246bf8ac41607e52849c5ead9362258b1013035490ca6098553d43aa407652f8a805060206c20bec, 0x1deb3d31d24328230fb80e01e022162f3020220065fb1a77c93e2ab9fa01d54aa8bf038d24019522ac02d19151a35941a8448d7f15882c0fca50938bd5b26c44b1620261d40e3b29ee5412035b603360e401b7d60700054d, 0x322a346b246bf8b64d88962c404d58291034ac43f02c53eb3e6a94e764fb0a801b6020400000801d0b2fda631a7452f92a24f8aae7edef1de01d54aa8bf038d2401952382407af30202200e4d29a614007800a9b452f7aa2, 0x552aa2fc0e3506a1069df2490064c8a8d1ac91afe2d9362258b1013522ac15882c0fca53048bd24e1681eb400183f5ad0100a13265f240018002a6af3bf6a8877d14bde9f131aab9fa01d54aa8bf038d41a841a77c924019, 0x1d0b009a7c54545131aab9fb7bc77807552aa2fc0e35077ec69df2490064c8a8d1ac919425fc5621f944d24328b3d7980c9b53708c1233dd0a9d91e73d135806000a9a0200742c5e603efdaa21df452f7a7c4c6aae7e807, 0x4277ed318d3a297c95127c5573f6f78ef00eaa5545f81c69200ca91c1303c2005f8e61400d800018038044240200c82f8100017ed318d3a297c95127c5573f6f78ef00eaa5545f81c69200ca91c1334a69850020002a4808, 0x4b36022213018a8877a7ca2898d55cfdbde01d54aa8bf038d41a84bf234ef95fb322a269219493318a4d9144568b0dc1db97b8a913e16018002a680801d0b00780c8d884e358100373d67b866018002a680801d0b00646c, 0x1d0b0022f308884c064f59ee1a0fb91864e00d0c23d9e33bcf986376e8823c49d108872388030000200742c008bcc1280cbfd27d15a2c9760300054d01003a160444261d90f4620188ad164bb018002a680801d0b0022f3, 0x4f001d7419151238f0152432802c0182ea9588a7e5684b33e6b71f61f07690746e0080200024751e0100054d4f8a8a8a2635573f6f78ef00eaa5545f81c6a0efd8d3be49200c99151a35923284bf8ac43f524328b3cc9008, 0x5089200ca46bf8ac4ad880528a4544e02a4d40807aa0561490ca6090060ba0acf93ec769070041150a237275436f2a74c9a9e21782310225ccb00800048f86c07800a930c80600033698c69a81bf69f155aa21df3f554aa8, 0x6fc7091791214953a73c595a006c004dd9bc9100800001666cb40086fc70915c2b44909c0824445f53a29008000020b41c20168ae15a24018d34cd9d44a098e7eaab550aa5512784f83bc038d35037ed7419151a35871a83, 0x322a346b0e3506a112401948d7f15895b100a5148d26a0403d502b0c1204c0582e82a0403113547006e7e03f1f21e88903564a8bc4acb9a009c8b7c3d84c0701284a036002a482504a00138b3004a002a696303800005803, 0x7b7f6fa00800002e5bcb94560f40054d3620d40054d2c40b0002631a6a06fda7c556a8877cfd552aa13c0075d0645448e3c05490ca1f63b48380208a8dd7610d82500002131cfd556aa154aa24f09f0778071a6a06fdae8, 0xeba0c8a891c780a9219401600c1725c9f27d8ed20e43601237004000a8877a784f898d55cfd552aa003ae81c6a0d420d3bf6a0524019322a346b246bf8b640580305d528045d90ca06e7c825add3d5762590583b81add8, 0x4a00131cfd556aa154aa24f09f0778071a6a06fdae8322a346b0e3506a112401948d7f15895b100a5144e02a486516781363e818f3e27c50ea8ee49d93c8840d800a940222b5684c634d40dfb4f8aad510ef9faaa554278, 0x5443bd6782e016010081ee2473f53e2ab00e34d40dfb552aa17419151a35871a835089200ca46bf8ac4ad8805284d463d4a01115ab4289a4d40807aa002622a373553b61d5d5101bb727296a212056aacb87a3a83e9d102d, 0x59e65140ab05d038cc8a83490a1146a8903235948a46bf8ac4ad8805280222b5684b20100806218e4d4919ee03622a370253b686eb857205a7a1d5101938886d507a9f8ee4e122f0080026bcd68960b4004154c7490ca278, 0x3b6e39d518a0363aa0182500091c6e81b0000ba3708aa955a12c80b82a0227ccf70800651fa1c9bd1552022c8a00200056e4b80640054aad03e10da5c0100000582ea950553e263544aaefda780263be7ed241a6aa554007, 0xa955a00201450b05412ac005a6d01c8354fe603029db7de06cbc3535b0094000b99bb3785e8350000100a53150a0ba0aa6a494931d9df91d48260702d0000ba3754aad00100a53150b0554087d20024469df959cabccc209, 0x24849e6d84400152ab4004a630540d8ea7ca7b9450915026d14b3fc4948030103f0000ba3754aad001298c1504a7b83ba8a122a04da29649476d356024000e5a981b1d4f8012800028a156c02d072002f20b005a0001746e, 0xad0a61601353680e52527f0b69314b0ca4937e5569ee938b9a0722110081c434795d4b90148d20c40cd7f83300002c0229826aa140a0c7a6347c170284d4a448b0a2bda0e693145a0418807aff540112628500a73501c800, 0xa62a160a82562a3b41f833502b6c3e9001220e069ad2bf2b39452af330610ed9ee71ab60223ef706f502f34c7a617c12800bc820c2f800bc819c2f00048e6202200005d1b80581082a0958a804a623b41fa8502831c4554a, 0xc43481c80005d1baa556800805298a8582aa056d87d200245695f959ca28c21db3dc0cdea2010ae0cc0002e8dc01142814122abc699980714c60a8ed62b52ab439a6981102fb837a61781980005c02c0846ea955a002014, 0x5d1baa55680094c60ab151da0e40d8ea07ea043ec03072002988ea036a61602e23687a1fe29640092b0103f00152ab40250ea0114281401631c17010a620cd4c03926a9293f85b498a5924aad3d0b9a6b880040ba97f829, 0x6b4986b0670c4df6812a954ab943400f289271502c44421b83b4c548914a363c9232c640f81f00046c8bcd40ec002f209d0d00012b0f25e219c0024731a198000040294c54282e82aa056d87d5a57e4c02098060fc00025, 0x498a5924aad3d0b9a6b880040ba97f8290c4348100000080514282e82a9a9a983506a002a556804a1d40228502802c6382e0211b845531a3f0540d8ea07ea61602e23687a145296494b481426a3001994899002c51499601, 0x6941102fb9a0aef501000005c02c0846ea955a002014a62a160a8250ea0e40f820502b6c3e90012234d695f959ca295799830076cf71e871c179c1b4a08817dcd0577a807c00075008a140a00b18f4c54c13506a9293f85b, 0x4a0000201450b4c43edf95b6b48bc20707e0800054aad00129880b05c0400fa9904006c7503f03e00002285029056a5568a6207d4c87dbf2b6d6902e016041408915146116c1ee8dcb38ed98055e34ccc100066e382f383, 0xa6347d6dd20a421fd552a85a4a043e8914a77e52726fa1e398ac9905d20ad25e0856450d278d452ea28ad03818f1ba68b561f086c198250013466b4d75020e2140d1268dca704cc2e68d1ae4c05f40cc00004a6206c7503f, 0x49c398691592b4ba53982b05492f042da1d00f14d8185b80826bad804a8feb7570ae40ce7a3c9112ee40400082a0116918005c2294280b08036920cc090270c5db83066002a556805c02c04010008a140fdf704a050102d8, 0x5a08be771c295914d0b21d3a965c198000160b9222409b60940054aad0966b7570ae406405bc9112ee40f800a955a12c804a6347c0a2850160ba0a80802007e905f7a42a056d87da1e1fc488385a49befc990550aa945253, 0x9dd1b709cac43a85ad083f032002a4da007e00005bb95a08be774539588751946a0720000587a33644a8022f06a002a55684b202c0c81f9e80941987a2256a917a218a60cc0054aad09640c81f9e8096b74e0ae15c805bb9, 0x4497661583900002c12a2f4572e01280004a06419808a955a005c158a68850edaab2f26c3d1d443607d1c2309d8094001c29588690b4ee03e002a55684b202c1741547f5bab8019ae407e704f41b490522035772b401ca2f, 0x160b9179129700e655ad09db2aa77d94434dfaa7452c268911b42b8e9766c4b2fb1489ec6cc8b2290ac959307200005a2f9704481281901152ab402e82a8e1184f39e53b16821a1f139dbf454a9c8ba2949bb1916309d8a, 0x4a06419808a955a20a86695807de842b46419e73bca6d7116e521b0ce0025c80b05c8cd1d4d59b689d224a60ce0011c2309e73c90d0660007080454aad1054890444708c279cf2434110001123852b255a1a08800012808, 0x66de821a9d28cd1d4250720000c83301152ab40040294c54280b05d054128393852e4223c90ce1e8cd835b557661ec2644289a2d4c899885b0d0cb1848da72c7643663a4f49070f6296badd9520940000b072111e49c2, 0x9f286ee536b05d1500454aad1054e14b945c07d1c2300cd3cc2219b88e8590949003e002a684408800273c974321100002e06606412cf94371525ca2e01089e661c2b94daea55689580e40fa1688f86865c9042584a4f01f, 0x9e606412ce94b20ceb781f9f286c0582eae61124dc829208e50b42790e8911b06708800110cc945619c0054aad096419d6fae75d002285028021184154713cc0c8259d230a7ca1b92f4c50957585ee1d6b8440000cc0c825, 0xad00100a28517ab4d19cd51aa89d40caa6d8b42558750009da42c939de8f43380003e0cc0c8259f286ee536b05d1500454aad002e0aa38460110cd96879419915ce78568b91245884e72569c850880000454aad08c20aa38, 0x4b3e50ddca6d6022a55680080b833a1592a0e51ca1a1ab36e55a812a20e40016803e02d15c2b448111e802e84e1d66da3a4733cc3a80005c0cc0c8259f286ee536b08866cb401f0168ae15a2484e19dbf5bb7a11500454a, 0x9911a90e8670001100f8330320967ca1bb94dac1745401002cb43d04570ac1cb5c95489d174cc9ce8cc1c8002d007c05a2b856890cd84406606412cf9437729b58750731b50aa769273bd0d0390001d4223d033607c19819, 0x8581d11448284e8e43a000072110170330320967ca1b8a802005ced9553bd0b22745cdfa664e7b768cd1d4c88d48743a8000721101981904b3e50ddca6d60ba2a008a955a0058cba54d710b4aa6fc89d175bb99939d19a3a, 0x4b3e50dc5403e1101cdd90ce1d43a61a9212a56858945644a1658a5ba064000750720cc0c8259f286ee536b0e885c3bc2f0e8002eca3347485e35447b129d8e48770001d43383903e0cc0c8259f286c174e99e6b410b112, 0x9bc0cd0e0ce8ab76e7ba2ca5a90228217080a2d02c4604a0001700b0320426e83301152ab4415c34b411dc2c4691ac0f83b19cbf62301f0000b8058190200cea55689f311d0dc890d32410901f0000cc0454aad002c17019, 0x8534ac64a169d2df9df233b772a90ea2745d3201c80005d3791c82510e0e4004ed9de8e412800bb20b8058190213766f03301007c12cf943663ae536b6b8b4d0bc2988e8cd3b1c9b1318639a2703e0000fdd905c02c0c810, 0x200cc0454aad007c1ce1a9da3251852b8531bd0921c9213e50d81f00007c1700b03204019d4aad10541c83b43833a37ddbafd4ae96afd19285e234943920e40001903e0e6ec82e01604019808a955a27ca1b31d22641212, 0x72001183be9267262c22745d3303380005c06419c1503e5a00581033675128306437224674dda955a064cef4eef5c2200005c06419c1503e5a00581033675128306437224674dd01152ab461a7a01a5eb8390000b805819, 0x888cc6aa8163e7694c299bee0195fa6824edf8e124a4fed52ddb6c52c41a559dc3e643dd68080010ae12a400880001703382a07cb400b032040cd9d44a0c190dc5419d3780454aad00e4224e90cf2a812a2745d09666233, 0x672aa1452ce4de0e04c4c70a51c597a26033308c320f0b2c20552732b4398fb1f37ce07c0022745d3300c8000080514280b05d52a0ad680100cc0ccde9bac0c0801f336750b425060c86c675ca912dac1c99f7949d9ae4f0, 0x1a000170088ad0551c4c70160400201450ac0e6ecde336751281c2973180eb89800c8550ea819eb3dc0f8d556807c00004a6347c170088ad0551c4dd9bc05142b0300ca05689903aeb6d6907d12294efca4e1a4138d720c, 0x200100a2856073766f531a3e2441c0d34aab45452531e6abe879a05b61f497915320aa15533930c6a9dedf92d87ad2720c41e399b70d22b2568131555d2c8de202b054144b8a4bc10b687403c53606006bcc7865f443370, 0x6a8a254b2a4492ab48c9f35cc9984006f5d4b1561a8c3bc790ce999350f580680005c0222b41547131c0201450ac0e9880d502c7ced5f74d0afd2527f498a5afc9f73e683107be767271dc200d0000b80445682a8e26380b, 0x5b61f448ad15a57e529990550aa92716d1a4120288390000202900c066000b400b05c0222b4154713782201f4493540822b9ef3d637cc700805142b039ba66cea250a62036670d5502c7ced2985337dd342bf24e9293fa4c, 0x554ce52720c354590690510cecd46693d29a1a591b9204c03400285028a0448aaf5b69bc6693d7401a4002ce0140c4aa04877e54c3380003c02818be20900000201450a022fa0ab2d002c222243374c68fc7201826003281, 0x27a53591b9204c0cc001c20188900f8003367512816801115802531a3e0514280b05d0551c4de9bac0c084c78de1100fa2b4493d67bcd501b1c80603300c85540adb0fa4be388911a6b456926fbf2b381ca8a4a6abcc82a8, 0x8df31c291c98e2cbe6ac7246a89c198512c93c65ccb11bc8e4b684c8784e06431c06600002531a3ea0568990028a143edf95b6b492983349c348288330000114281455e94d450088ad4c540adb0fa4bdd28d34deb38d50cd, 0x8c13c65aa272c8f2a6143c0b25e986b700ba5b99204c06600002531a3e66c174dd9bc05142b032d064c0f806502b44c82db5a41f6fc838492938691ae82a3d0ea250016041830d3122abcd52aa5509bc0445601ab4dd292f, 0x7951140c80001066cb419303e148e4c7105ccbc0201450a2607a00d3a89422b531a3e02e0acde9bac0c084c78deb4d83006502b6c3e92f74a4a069ad15a57e4c82a85540e048a4955e938d31aa1a46b819a244642ccb9cb9, 0x8ac0ba6ba309e73c90d4275a68e66d833000034b419b01002c174151e864c0f9d70a4cbc1988a47e0666aa279728be7499f4353c40c80082a3d019a3f05c020cd96832607c2908a65e034ea250016891194b98c13c40ca1d, 0x77c5a0cd80b0328c279cf246486a159c24560640054a01115806bbe0160b845428aa2f2a15cf14640640019b0111580582e01a0641984c52a8c11908a857544068003360340c8332d002e79cf246486a159c245613000008, 0x1115806bbe3367512816800805298a850160b80c83352a8c0454c5bd95462f0444728966da4447b3de74cb328e59d40adb0fa70848ad2bf2b3b0528a2f061903a0f61c064004f39e486a13ad347336c19800a940222b00d, 0x4a002d1246043a260eb8f401b158174159e1390080c77928fe71bca88ae954c2991fa4d48db410ba00115a24856064001683360222b02ea94035df01932607d12852114cbc262244652d4068009a60cd1aa279621300054a, 0x16020b40198c08765c9c201b1581741503e8e0084f79c867d0d4e345c1ae5a23003e000059680327080699b0111580fa30c353cd0d01f0005a0cd99303e174cfa1a9e207c00004028a140419b2d064c0f8523931c4599d4, 0x4937e556ae65c2201552a65d460c14b62c125d8ad4d54e14acc20c90d6000cd9d44a05a00400b4568763005d000034cd9d44a05a0044560160ba0a819385180eba1d03e22a140524eaf2a78ce3434f267201f00066cea250, 0x4deb394525355eaa15516c0e8398f59ea9aa1d00061a33e45540ace1a6d367bce325edb8b61fa1ccba4ac8740000342ee1a33f38c04456461395a681f0094c68f81450a0ba0aa98532b02fbb1f3b49a15fa4a4fe93061a96, 0x8e42291aa1d9c7391e48770000340400b05d86845428aa2f2a724e37921dc0019b33e86a788750001740f80d0111580200b46186a7299f9c61ac3a3c9be917e4d2210d600215b4da6347c0a285502b6c3e91525e24469ad1, 0xa267c1c96d9c72243384266a3349e869646114068000bb0ac0f80d2d00222b0040160ba0a86b1150a26ba758bcf2a95a250ef38dbf1c2a9f3927b8c945c0825e0e40400000419b3ae07c069d44a002c170759e01dc294d3, 0x3e0800600d01a000022853360b80445682a1dd1c4dd9bc051818065b6b4940d310fb7e448a5349c34906339a3eb45552a8320abd4526f1a602c0801f01a751281681e814a69c7260c229979c943a590979aa44f1c6724b9, 0x9aa8c6798c99903096ba815b61f448ad24df7e56728a4a65e0c218040e824731ea7ca7c26dad34773041c80001115aa500d0ca0baecdd81148c197a2045d2425bd8cb140800000801b766ec5f40168bf08c609328840f800, 0x2b25697482b49782062ab26b0dcc380d051ca5c964e70720001700801b766ec08aa941970d4564617d005ce504138d6803906a8be1ee115fb2401a8005a00222b54a01a194175d9bb022918004a6347c0a28582b3d616234, 0x1148c197c15c340d41ea279aa8c679a1a192bb11f8399d80e40041505c02006dd9bb022aa5065c35159182319e63251f80450a05061531a3e02c102d7502b6c3e92f1220e168ad24df7e56728a4a6641542aa308938c08e6, 0xbb02291832f0160e61384206a0f5202279b735569a3106a00004456a940343282ebb37604523082a4291c4f35a68e66d8420000222b54a01a194175d9bb0229184150724290b2389e60e40001f01115aa500d0ca0baecdd8, 0x69401000004028a140403501b766ec5f403e726162288c02865caec05c22aa5065a6347d40adb0fa4549789107034d68ad24df7e56728a4a6abcc82a849c5b0690e609c11c2c95a61e9cc550390000222b54a01a194175d9, 0x93cd1b0c98585c0e48665a0b4e4cc3f5fa1510ece59c60800200005c02006dd9bb022aa5065c340d40fc564617d00201450b0551c2319bd37581c298de84a4cc90392bf6164461668a23061c1433081ca9853246c83127, 0x1a002ec5d991922ccf80b0011ba2a2220100020ad4a05c02c0445601b76432dd81148c00f835008428212389e73c90b23246c70a1fcc9858bf5159c90a91750e8040000d40f8088ad5280686505d766ec08a46002e0ae1a, 0x52c926fcaad3e67dd0620f5ccf9c400335d4ec0f203300091c198330013ec708330000111822265f762ec99bad555aac0200668e11d01f05c0000222246156806a3847407c10000a930e40f8000093ce794b646c88d154ce, 0x1869180335a61d61383300001118014a62a15112319aa0cd134bc45435540b1f3b57dd5fa4a498a5afc9f33c68310240d066000022314448c257814a62a166747945487a5ecbc0e8a614cac0bee44d8f9da57e9293fa4c, 0x95f8681acb494c8f4100000095aaab558444cbeec5d993002d1855a05d2bf0d19f8b00cc1acb494c8f4198000088891800d47007d18814a62a151242b4823566728163e769145f757f2f12524c52d7e4f99e341881206835, 0x7a122ccfb5c794bea5923303f3551f8d599ca058f9da44ca614cdf76d89a15fcbb20c49d253b652c0d4f19ee75e0e4004fb20e0d400004ad555aac22265f762ecc19040f424599f6b8bea12ca167e080000044448c2ad020, 0x50a88997dd8bb266e4d03342a2841042d84f7b2a88bd0728c0172d3c341d11ea98532b02fbcb420cc7ced36c4d0afe5e3b64940d487a963e678dd802000001142814444cbeec5d933726819a1504109c5ec2d0897b050c19, 0x4833e0170005a61d41e8420015261d83d0008fd1c4e7072002792fa47007c19800bb17664d48b01667dae2215f53da7c01f47e0b800004444cbeec5d93375aaab5580413e67bd5148207d1f9adab538a70a1a04000002014, 0x482d3672a1b084000cd9d44a15667ccce436d342a4d04488da5a05d00087515a408a6150004e34833e10ea2b48114c29000b336682280000888a0cb2fad5762ab5d9ab066d798204840b91855a06667c1c81f0848ea71d51, 0x91c85834800008cbeecd894713ce792d347729ae148e42cdfa13dbbb79706df86500001118222336752aca50b30116cdd9c0856751c066b3cb4ecfc2767e174000043367512859808b66c1999fab207c2123a4621492105d, 0x46776ef05dc0d61dc00004336751e8250b30116cdd9c0ca8e9e54920d20000fd9d0ca0000202e444cbc042300bb766c48650d28c6f006b0e885e96ddbbb81740061a91c8ec3a00000977aef86b001766c4cf39e4b4d1d83d, 0x9ce908440000081aeee52d4241d03b88342c211bf46ab776f11cbed07b70a13dbfb8221c0000442c8c9bf5c0b776f1f6dbf10800279d2a106000025de0d688ef006b0001a6ecd890e81debf35c4773c83f80047485e3552d, 0x832cbc0402e0ba1fc4388833675179a50b30a1698845b36e1d605f7368c7de715cc0a0b8000040ba0b91141965e21ccd9d47a0942cc045b3767032a3a79420c12a321102200041979466cea250ab329a13e1f434d350e4e9, 0x336752aca50b30116cdd9c0ca1fd18087c348f65a224c3ed3672a1b10e000cd9d44a15651cb3f96987da6a1c4373427ca4410e000cd9d44a1565e802547267dae4b4964cfc2ee1f436d343f8009d48bca14f70ba00002222, 0x48e244698f3324a28f19be408f7c4600048e6f844800336bce37c2b84a1110f4f89f5341214ce11156a7088933e220004ed9c48e4448001aaa058f9da530a655f9274fef484400010e8483a2171062111cc6a0e800002222, 0xab0c0c44531a3e8c99fcb482c2adb62815b61f448ad15a49befcace51494cc82a8554225271732c85e9bf8d26d4164430b16089e92581e0140c4e602b79e2316d096414218002e75d256840159562ab0382c75925184b000, 0x4d0afc939064949fc2da4c186ed944a964924e95683523278d7326675eb84378ee044aa9532866ec070a7809602070000044450640432f05d37a542238531bc3a48b6b9762ec99f96466d79814934a14058a17a1262b5556, 0x1aaa058f9da530a66fba6857e49d2527f52cd50f99e306a43dd80220000111132f011064174de95088e14c6f0e9762ec99b5e74c68f81450ac0e4d48b01667dae21514221a6ac2dc277b27422a99c35540b1f3b4a614cdf7, 0x9a33e67d22397b2f11788600116230b5c47776419874001536c406f000d711dcf005c00002008444cbe0c82e9bd2a111c298de1d2b55d8aad766ac19b5e6a140a303039569150229f33e80801c000011152305a6a1511a22]
private def sub_c_0_4 : List Nat := [0x10c0025ecbc5e026d0854b85c2750f4ca9ee25917cb699e86658cf145a8ca718a700126231a1413a0025e4bd85d156a44698b952d0a49c11133d144d444825a6b09b0008c519ced95e8644b00045f3dd0ea4145714044000, 0x154002f20a514a0000218ebb28a94281417b35e6b0b3a6331d4c299beeb8893b534949fd2631052c9255689b3c6b99d78803dcba80f9ef14e0027d90b136002170864552f65e09b420872a58a769c87915c9899e85112475, 0x5203f03814351c4997b0ee4e69b0ad02a56a2a800004a6347d40ad132066d42adb5a41f40a5f912294d270d235caa95403817b35e6b0b398f0a06a24549f8204f1435b4ac8ac880524b88938e76aced96e0a51ecdfd931cd, 0x8ee1b5ea042778d70b716b8b09cdb90a6132dfd3d1cd084001212449f02c00000450a0505ed31a3e88c0e4281140211508643663a4c49abb266c53a815b61f497891070b45695f951494cc82a8554225270d20b26b855297, 0x132000020aa160bb27ad5aab155ab52850282f698d1f03888e6bcd616731e1408a010752aca50b30116cdd9c0ca1527c1ad13001940adb0fa2441c2d15a49befca53320aa155089408938b997a1a4d902c95e60eda82885f, 0xad4a140a0bda6347c0e2239af35859cc71142c27aaec0857663089944d2e85309800ca056d87d122b45695f94a6641270d20b26b828b0a0840000237e35b6ed15dbcb7c298005d98c3626c5c73b1f6362bc500ee8c9204eb, 0x5b61f448ad15a57e52999049c3482c9ae0a2c285a800ab3142ecd8918a001160408a02d4002424893d85a0009eb3d1210aa0008a5154d11320000201c44731c550421333d67a24208400120a2c9422640000415556aac556, 0xb1362d5b2a0506a12d50b317b6ada990824a89862d8fb1a04c0000403822a1422398e1d26bcd650a0505984213356aac556ad42a85a0b545d3e520a2c18a108000b45d82a94281417b4c68fcf64802d6660c514c26003281, 0x194002dddbc18a0003d19bb55766d5d89b16422c6a26b1e2d4004168a1766c4874000095ae23b5f41080000403888e6bcd698f0a0450740849f131aa25569e0098ef5e73f469d26552aa00387a336a06812e8bb203c71dd8, 0x4773c19f8991693840980000804c0e2239af35a1408a98089066dd8917765ae3d067e8c84cce2bd83380000416a334ea0654a1662ce04519a000025be18adf85add9b1362ec6d8f44c32a2d4ef42a8ee2c8cd0008591ecee, 0x4668926b8d000001045461bb266cea250851161ae23b9e1300226250848e67d4e29508a46780000804c0e42804a109ae23b95131e0d2d39e08cd0ba390885a67122919c0000201c85022911cc79ae04c214c00e833a2c35c, 0x850228212d36b922e7788433675032a50b3167022842000070450ce0e93000984246634263cd697a336ec48bbb28ec0f8cf169384210000088a51fcd119e0021408a97716230b5c47776569cf019e8cc684c782c10821000, 0x12f65e2281a20002101303822a1402e91d62437c5819a8c53acd69af31c0f8ce9c8905204d19f08ba5ecbc4503340024216138d208ce001172598b443d38e7222d19a000584e9168000214ee9da8ec21000008070674c0, 0x456378000cd9bc0721402e9da22a475890df3446724143c07e492751ba00271cf74843380001c1150a01748eb121be2c0130843351ecf1a569d66b4d798e07c670d11b73e67ba4119a0006b22e69b3d9200db000011148d6, 0x39c748e7001526aa0e900039c73800a9354c73800008114228001c366c720001c038470800a93854708001c038470000a935f4708001bf5a8705791c0002a4d771c0000025551be002c486f1ac8b9a6cf643b7b229d59, 0x1f03e5541905549cd9c88949c5b4bd8d27826b82c95f1f43f0005492123e800004112224001924a63e4005344183e0005340088107b000a698047a800a681f4790009d73a51b0f0000012ac0ed00037c748e9000012ab0e9, 0x33626215c25532a62fba0b2363f52531068143c901046854180790700151c82502208002a3d26208002a3af3028a144c0fc532a610593f2363f42d8cc08214d7a8fc00151d7981450a3c940adbbf2a786989111a23c7a8f6, 0x50a3c940adbbf234c478f61f0ce444c0111e002a3a248570952099b5e6051428fc17641c7928125e4a16ddf953cb386989111a23c7b0f8210abd542aa672224d31aa2daf04a9b937c87d8f2a7e1f8000c928a2100000a285, 0x4512e9120191c90961584548214acc2421ce3a476d5a1e09d41e8fc11f7dc8490a4957e54b0f61f07cc85c0d1ba000021e32160029a24c2140014ca981fa46c0a2851309a814107522514208535ea424000a2bda41c00014, 0xeb3901700050b39dd2a2d53282e7485b0f61ec004cd19c9090f4e72240022e48e8b03451b0de9663391421e8a73e90e90f000011118fc0003366f01c98b0a0174ed11523ac486f336bcc0a2853a91626b2d81ba37868ca6, 0x4511ce7f0dec4b65615cfaaa243c0035c4773c86e8009ad35119a329e33cdae0cd0000704542805d162475890de66d798cd9db3166f0dd1f88c695c5c21f350890de94d2f25b224ab21d0738e91db5683da4147f38c1ea2d, 0x8500ba628cd9bc2286ec5821f3c5196249804488a4a64512e88c91b4582a8878000088a88d8009cf3a521119000264552419cf345171140000104c89900034659a268e637b12cd12240022c0fc1a34ad192361c92cc22a26, 0x2324800023e4532a08c8000de212ec11400022918a759af31d1d4c00e807d190d042f16a111122240001701c1153166f10f4753003a2321a116a0c1123367500f86542a9413ad9c016116ca90f0001bd08dd80ee4480001c, 0x1be39c7a11b4391702100002637c738f48dd0a04521b1bb2490e4e79f2908170001be39c7a0d64371500e0000390a04502e21e04c211121bb17278a3947b3003a0b4464450cd9d403e9410f0aa47e48267b0648804c00004, 0x9f40411c10f46685e1790f0013b67723b21e0000981c1c2380170429d93e67d24216139dae2354762a85a4d39995fec28dd44a8925a8439fc8ca4782e001602c15841ba002a6d861680000e19b3a95b61e4454a015055000, 0x1e90908923824af411991200066cea25060c9091fa389f42c268ccc24689e5da2445f1b694c5959667e779250012f65e22f246000098f421f5b40e424336751283061be39e2acde4382c08900005c04c0e0e11e909010cf9, 0x5a42a4340b97a8601bd068000010548a9001790548a90000109813000091cde9300014d12a92c000051428f2502b6efc82724c4a5ea1807fc4ac005344024a400534412498004faa5210e36a2424a0000990fada0b80e0e1, 0x7f22a40001450a4b2fb9300d0429255f952c3d893129216770f74090d00000e0f42373e80801450a37c738e18493bd1900c8da86a94c5945f29913c585fa4ac965f72601a08524abf2a587b12625242cee1ee8122a40026a, 0x4ccd1c8e8ad000010ce12b0000105c90d0013ec868b900004c7081c21f5b47a4243367512830622446c5812505d3e8082387a02a9212259993457981450a37c738a947716517ca60d03c940adbbf209c7b126252f50c0089, 0x336bcc0a2853a89407928121a4016ddf91a6244468271ea3d8930f955eaa0c82aa49c4accc1641a46b82c85115a2ec2f2734cce5ded16e23447c2fb686ac28c2f000a6817c2f800028a14cd9d44a0c29860a316427856b46, 0x8b2178965f73684c051df90602b48e9323b6f7c2f00000878899000a680110191d0014d1000ad0014d01803000151d42df70283d47b1264929a88524a55aa597310b3dc201f1aea3000a5386092b428c0054744f1611291b, 0x22446e7d0b00202a91c1251532757ec9c0bc89117acb8b33bccf8130002a40990f0383d08911b9f42a870d6d84866cea25060c2c092c9d5fb27112c790200b91c3d0474bcd4281418e90a664d11be39e5341844e2622c23b, 0x1e80701090f0033ea7cdaaa01852d5a2815a2c00054986243c0019b0de1e82f5898c31aeec279b562a456daf44c2c000004b5a2b4000042202a40032f1140b82f000008888170000270907a0e10380b88799b3a8942b6b06, 0x9743f0170cf14e0011fa2527916694a151ac86c0e1398332c9ae48b4609d41cce914829dd28a700067c8913947b3c677a3827800213c184484e40034d35a8749b00042a44a2c93400067c3aa1a4713bc8900002666c3d0b0, 0xa5334709a4443b1649c99fab35b695c8b4649d41cce5148a140a0c71844f4962995317dc9a92e6b0b313fa5105ad54f913206aec4538000080d41a800028a14792815b77e41392619e5e0c040327a0029a20719e00053d6d, 0x3a0768850be1869fefcb881462245f000008020040003a89409a13647e29e2a13d1ac4f294c5914e002a4c1bada0209e8003a89409a13614ecbc452fd1ac0ba240aa14e000ea2502684d91f8138a31ac53cbc1ac89e7ccfa, 0x14e000ea2500264d09b23f14e3847242585602022a1db313e216cfa44035a35cbc1f82f97d19f9168e27880dc482906aa85028a058f9da57e4293f93abf22245180d0003f06b41947ed7245a304eb35b10285028e949620b, 0x1c80b82288ab312685f00001a7512803f026cbe2a4199792ea4e49a907662d15bb08a29dbf0e42248965935c9221fc7a01c47f3e67d2440fe00072087b3969a6bd9db4e8c83fda80fe000538be14e000025a417c000025a3, 0x267512800d0fe2f89d01c05c22a28c9a9076606d845b3b670068000fe034ea25007e04c9d02e85022a4d483ab3662d113c08a29ece5a6b3b69d7d35c9220951cda8274000ea2501e95b51fb062793ea2ca4424a4e8000e1, 0x1186c5c6b90720694d928c5642c69490001bc9d0080bd626ec481b96dac9ec8e4753c50b2396fd09ee1483b79704a01440004f8a0140000012df940000012df13e000b41ae2fa27a0000207f274002e6a22b9d73c3f800, 0x94d06229ca20873f88921d45a2a8a4c6b44e89a628cd9c73c1ae1490002297ea274ed33273ce34665240001301a1bca20f41c03840e021aff3e67d2442936027f1394488463680d000524e4c628b24e56821a9e33bd1c149, 0xcc1980000d0265242f4518d689aff144906530a6cf99ef3348c24143c0809b43c0d2198a600045a8be7b4f847e5340005e94d06017112851316668cd45b3ba782386b924a73ce343c5300000d0263d070a3f9f33e92222f, 0x2254ac9b23d906524004e99c28e03480047ed3520a1e0801d212c9c9ec6b49e22d42b3864a2380800000681329217a2894c0cc91116cf89ec8fc3300001a04ca485e8a31ad135fe2893e67bccd47e9050f0400410f0349ad, 0x80000068130cc0702f1448a21001022d29b3e1220de94c0800000d0cc0702f0132891442046b44d7f8044ce29286c6b0208333504b4e94708cde80200003f06b4bdbfc67c9e52b91625a5b07b12c002a689612c0003499f, 0xbac100000f40380867ccfa0200800001301a081281d42883d0700e10388febfcf99f48bd224a208729a0c22d936100452fd44f1285a4ccb0a3751286642e85a5a80d00123d680399da1980046b90289913c2898a4f466c8e, 0x1f92a0a78009f13d90e14e0001bc0822d9ed3e08d8218aa1790e5d82980010da1c9f452400010278510004dc01017a425d8902379204f52780010e21b9f237800549ba02580006611422800004ba822800004ba6198005d5, 0x2780026e4f90380202f46b90976240a261bc900a7cf42a4000a80f40380867d1500005303786b0101002f08a8d7212ec5d144d7704b52d29c37a7a9ad29e20e5402e45d334a80001f88b26b45742e858418830013e66722e, 0xc34078002503a81bc1005ebb004e4214429c1aeee52d0113706f4f535a3c0a602e45d31c7e16919232a59a311e0002544ba458530002503a80802f4f929e8ba540fc98f34078217c35239680f00001bca61502a44f07a021, 0x3d2f0a522e03c000100139b92f0174c72d2324654b3462528002811e42447ca4e1a4940ea0200101bc2f5d81a6661ea108252b394f100b163f07b08998e0b88a9a03d72e9c6d8d29407ac83bc63c5b428c7442b1690b0c9, 0x98e21c73c9a1d28547680bab43c0000134a0750378200101002f08a909762e8896288526309ad27807820000a8e940ea06f04017aec013908510a70f014805142b0390364a35cdc00c3c940adbbf22444682755eaa0c82aa, 0x9341bd0a80b2893e88da1e9518967b82e98f33d3a8758b28b62296979538d1914a00004e6e1201f846e6383e50a050113032880022ac6f2363f27d01c27800009cdc1e93d8d68080bd62628c840ded350f4fa45d2a20c8fc, 0x46b2c91322d99c0ec0005eb121be1693c9f51208da1e9518967b82e98e5a464a327a13c118b5c9665c9168c900037c0e0e79f40eca483b000036eb8401e05286f81c1cf3e81d94929400006dd70803c0098080bc526c4c51, 0xbae1006481c040c1ab68200000341d810bae100098080bd62628c6b9081bc6f5519ee4806b1442363f245cc799c67d1aa26964324005d701a100098f02785281d8080bc526c4c518d61bc649201ac5108d8fc9173e26399f, 0x7600312c738d51563224144f328200000df626c5c61b216362ba3a2293c679b5c076001222409ee0800054d82b0930b31d444040005d70260366e040076040100f49ea17aa8a40b13656ce86f08a112ce00d0000341d810, 0xbb8942969d4106324002444813d42000027572db5c51436080a4cfa9089048d93d9ef1711d03b9c68b41d8004373e88d9499089064e03bab30ae332156fd0b462a2427c0ec0021b27572db5c6bb245267d4842360ee5e040, 0x4e3cafc8f949c348271ae210b3a7a898252f5041ca897a2af053083b60d8088247c220c0006bbb94b49d5cb6d63f2674d643c21c4188300004c5800d8493626d0108fc0201dcf535a4eae5b6b0d73ea66a4105d210784a8, 0x91c1dd1ccf103c000098b001a04235c5144d0926c4da8fc0201d93ab96dae7b22d9ea20e4213d48324812cce46220c005470262c006c249b13680847e0100ee7b4518d6899168c945d7f94281417a6b403281122234c82db, 0x2dc268005470eab4e74c594602926b285028260598bd00c3c940adbbf2a784888d04e3e554190554938b997a1a4d90d70600a257985b6a13421c000131600366c4da8480423f008076100419ad27572db5c510df6240f13d, 0x502b6efc89111a09c7b0f95506415508949c5ccbd0d20a2c1c1b011800034005471f8291428141302f4030f2502b6c47df953c244468274603d47b0f81f2aa0c82aa112ce66b2d849c5ccbd0d26c86b8300512beadde0a73, 0xdf626470774733c40800001b36da68db48036a7d01000151c098b001b0926c4da0211f89d0088a31aee5b6b0761027b1ad106078ea34dab2942cc0f008a4f5208e404b3e9174bc1f93404389a99d881428141662f4030f2, 0x27a04c080d69871482f0089253c40f49aa528546d11b6fd3de59d4e46d33c0f0002923790e54e9a2df87e0759660780005e01b3766d86fb13762470774733c40980001b36e0bcdd9480ba1413d04a17a2c55a1da3a473810, 0x14d10788300151c0a28514335c35281122235542aa2e65e8b236a0ee0000a285142a654c1065c4d289203b0d40001d9074fe4115000f07600142df74929a83524abcea594990405203e9603b0000360bcdd9b729017428, 0x9214d7c8870009c428050000a64282644949fd4b2934920a4280001a89682805808c21c2800024845c8132910e002a381450a3c940adbbf2a796709111a9e8138f81063e4842a8320aa80bb3930ca21258e605656574817, 0x8504f661c520bc094080d60267512801e4628e84ccd1c4a36a72ce39ee0b24d49c438040005471480526ba851667512807717405c43aa95500b07b9821dc319b282c00151c1da9922ea6083285bee050508b30a03506960e, 0x9663f04c8b045d3d2738da02000006ca40bd14a0bcdd9b60ba1413d0213140f4c39e28da598fc1333446d34d9941bc8a58991c2c00000d9bb36d1d48e9db6251c06f07a7510ac539342f91255903c00006c179bb36e5202e, 0x9f23680f0000200366185e8b089a6ecdb03d4ac580da9ce8e918ced03c00006cdb9c73211ca3298a2c00000d9bb36e6baf099836a7a4e39902651d23296a0780005e01b3766dc5282f290174289864f62c01098a07a78a36, 0x11320bdd9b1326230a2e45b15221a1b0640000f05e8b00400400d1b40c80acf59ee2f94281423686d3ecbd9168c65b1471e4a056de0abf2b384882719e20c8417830cc380a800a930e85f0000bd1600800d03c8b5174f7, 0x9682e8438f2502b6efc89111a9e8138f61f03e5542aa112ce4db1cd7f45e8b24000623601b0de0009c59b0d800151d4ca9807621d05aa94d64286c0e5542a74438009e33a7120c90003f295a3197b2d83d87b00152419032, 0x7f46e418800a8e2447c80d9bb36cdb1cd7f5000188361b00c4000339688d877000a8e17a2c01001a8b40acf90657f80a28503d30d130089bb36e7a98e4361be4d4989170ac3dcd75e11dd6c0d194c3251d2389c91fd1b077, 0x62a654c03b0d482c3b09b06200006cdb076a6492285bee0508524a620a854b08e5cc42dd78791360000209b11c002a380d9ba8e23f81450b36c792815b77e44888d04e3d87c2a85542259c97a2c80c56b2dc4f4239012da, 0x1ef4bca08f00006d4df1d17dc3dc0051d9fb49698524a737bcda9be3a2a28ee1f33c6fb878000028a14965f72126d0e810a4957e54b0f8252770f9be213600006cdd470041784a698735c6881450ab602f0089b686e4d47f, 0xa7812c005e4a760e8000040340680003812212c0d24a3b6a0137abc2ae78e865251ef4c00d000070b38782805beb79382d5bdc930ac545a8d4369a8f1a6d4429d511a837eaa625e574bb40d03a4c2068000911e0af0ee1e3, 0x14e28bd50a4149e9c83a097500780f72414fe9f13ca1a3c6885124bf456fb0381237bcda9be3a250683abd570af9422835e42481d000402831023fa2820027dd3d278002f2d44a1a480004fba863dc005e4a843c0004fb, 0x1f83466282502690118c2d9d21d409800a8e3782f458020035168159f20caff01450a07a61a260113766dcd75e11dd6c0c91a32991d025026902470ee063568d68ed1d239c4da815b62444681a04e6401d0310000101d03a, 0x264f4cd87a02a1bed8589bb02a53cdab026002a4b9b02a00006cc302017a2c22603c04c0acd79983446d11b9e804c0001303c04006cc30bd161134db1f94ac688b098b32d200150000782f45801b30c084db45a0546f031, 0x260ba0c80d9bb36c2f01527b161130314508da5361a4720c40002ea574aa5a4d54500c40001305d06406cdd9b61780a93d0df626474734744527881e00066c3d42602a1bed8589bb02a53cdab02a0002f00d9bb36e144c3, 0x96d22d1804b00139e6722d0620000685e02a0400982e8333766d93d8b17f80422603c751280319aa0c91d2319da078000fc50a0ba494b646122eca8451c80c8965f763e6d025bcec0a0c8005342b812c0053470e0c800010, 0x69a86c8dc9a97a2845584b258a654c03b63e7688990257e16c26af808c1246901e00005298a855021f70512f22a24469ace2d8abc2580003c1780982e8320366ecdb02a4f62c01006236825cf49ea8b4188009240b88da1c, 0x109424c48e3a88e50b4276fc0f462dc22817040400001a1780a8100260ba0ccdd9b64f62c5fe0100c91d2319da0200000d03d1b02f01502004c174199bb36c9ec58bfc051428080628ea470cbb132bc3785245b3386d4e5, 0x1109006cdd1e88fc0e4fa1c23826da3a9d804278b5c8502a91ad7f16934ec28dd44a8925a8100000366dcdd474022120f447e0727d4f91c28c91c80c98a858cdd6d44a130918100000366ecdb0bc04c1741902a4f40f52b, 0x1550a00f013000020708e0afe1bc06b5c46b0f45a58f5a16140f03191e7240f000063624188008c362ec6d82b080c4000ddb0360c0f00001109006cdd1e88fc0e4fa9f237c73cdb5f5395682400f505ed522fa5314c09800, 0x1492cc36868502078000088480366e8f447e0727d4f91c204009ced4713c40f45282f539bf21a9672b912810000040098081e80366ec249da0e51f81c9f53e470a2f45b2ee56a2503c0000442401b3747a23f0393e809b5c, 0x1b3747a23f0393ea7c8df1ce04e76a380733c40f4858a56a917a2d0f44fa56d8c8b03157eb7e15486837c8fb1404c000130103d006cdd8493b41ca3847e0421781c9f237c73cdba5287e4e5bb8b1239bf22d42505e52075, 0x9a763e6643d8322aac2a321481bebf8dd50a05018a2440b2d4340f2502b6efc8271ec4a4930897a8601fc8080000366dcdd0268e8044241e88fc0e4fa1c33c5192399a603236a16a522aa364858a4bf51345803c00004424, 0xb0a375124b58b489694cc2b541e9028681e4a056ddf904e3d894926112f50c03f9026000025cd020002a4c2a8490ba1423e01a000068080100026dcdd01037e120f41c03840e0e747f3e67d0109a204d1d4ec03c8d5ae0b4, 0xa9370c230000105c279b5c6d604c9d01c03d6c51bdb091a2a418a213937fc190009196b16807a062002a954b8751fd0981e00172ae581c00002279b5c6d68f2120f41c03842100101a8fabfdcab968d57701016934d42814, 0x1421a14ca98bee4189734f21492afca9619e20cfb9e88221780001450a3c940adbbf209c678832f061a020680005c00081eb636c05484689e14a4cdac4241e90285e0000200f1c982f7fd10a2fb8a1302900000971826000, 0xb800c8000082e072577a210da2f91f4f9b676e010892b6e2a80009215424800004b6a2a800004b6824800549b641b4000080645c00081eb636c05485e6b8bf67945b5a08d91a02e0f53563d5ac5de8851f4f901ca140a0c2, 0x9ec8fc8da3e9470b91302e996344190009e53cd0b23685a2d0000082745c05501eb636c054dac0621e91bad09e42c0005aa0381e9b5a765fa2a8000088483d02123e9f417800170064859bf05e18b6ec9f1401551491400c, 0x1067e7923c336751283ca1691ae4d47e46a8de1748c47c8549b0b40001bc195d81680c8000081690907a04247d3b11e35c8d60351a8b40004e80a81c5a0dae7935c16800004170064178581c917d05c5a23c6b97fd0fcf8, 0x1a0780edca0bc0000435c6d666cea25033e8de46559b300702293a1c83d006a3347c2b11acd588a0651921d8b40340000806466cea3ca33e942790b4393148584241e83842105e01a8fa7ca3588a8be69a1d8b48c819000, 0xab207177010274a140a0f447c2b222b0643a31eddb7e1302c0962995304c18d9b426a3f5a28a8170271bd0b4000010540a8001790540a80000217701450aa049110021a34c48aaf34866095b97160000cd9c9064d71b5896, 0x3a2d073c8c1be8c51c07f90d5691f44585d3a10f02e9f507891a1d45e1522d42184a8ca7e2850298004792c1b40c14b5f93e642c7b0f881a07400534c32368000040fe1fc0007fab155ab55cab961fc000086d666cea250, 0x45e85a110de0000202f06b42f4b6ee9c989cbf617c2947e8e177a6d43f2367a21643d0de3aa321ba0005a0aa16800000db01520c518a388522d0002171e838410a3385e1780000806466cea19f3929422905e926bf5b5896, 0x1bc00037a170bd7629686bbb77705a0000640750bd2d0bc1ac5a01ebb77700e8000100c80e85e27485cb85b1b602a45a1c90f505e275ab6b8bf62d82e1bb0f9368fc4623791f23fa533ea46a2f42d0885a00043ebbe7b48d, 0x1ee000044fa9a20b891b3f9ab8814281411f800960da060a5afc9f32163d87c40d1e00000419b3a89410a93647d4a58321e44311616b5c4653a8770000102d0cd9d44a08ea6cd9d84a8e2ce045b3126a4621526c8f91fd29, 0x1ee48d1385d0000208da3e9d41747b80e2468994281405d354599001e4a056ddf904e3e041b3930d0182e800010051428c747ca654c03b0ec4d5aa8bf1709fc8e354200002a6d4989965aabdba972fb65da2a884876dddbd, 0xab48f9830f02363de7523299f3541762097aa140a600157834962995300ec6d113254a5b028bf5982e08fb5117e000040e71d23b6ad19b47c751283061e046d1780e24729e5d82e0bb35d900f700046c2ea3285b3566ba2f, 0x1db5691f46f3367512821e2370ac6d4ea45e03a53cbb50a0502ee036623c940adbbf209c7c08367261a0300e0008e5194c61b40000403203a2d0cf8de9891bccd9d44a13643a59d84b67022d981cf268748ed1dd1480580d, 0x1c0000233801a0000401d9342fc190b433e37a3799b3a894005a1526c8fa94a1e88b0ae7bb5c1b48867500b000020738e91da2fc1901d16867c6f4c48a402c06d5a47d3a0074fa9a35451782e8572d06d00b000020738e9, 0xc40a140a0491a62449608d1ab43c798f9210abc7912f22aaa0c82aa354682fc9eb724938130d26461440580001151c0a28515628540b1f3b4a654c03b57e44c921020b6d185e13f19813c24af8092000044ea85a90c06cf8, 0x5d2ca5a22f016000041d4336942cc0451c95663780e69a8782a14e9a090d9fcdc8a236c2480043635a2d80e000022a38bf0640745a19f1bd310cd9d44a126805c7e8fe8f10a93607a8e4075514433dc6b4b29688a1784d5, 0x20ea44a28410c4bdc2e8000100c80e8b43367512819f0163f119a311c90af12845b3126a4655142b4a67c1364868fa3f00b0000c80e8b433e3789d19b3a8942378bf0175640e5986d6115ae0e41b4126744ea0a8d350e4d1, 0x172671ce86200091ef909132434e52cdd47c488d24fa9f28be5e8b9338e742e8009f8a140a09818ea654c5f70764d47e85d2149293f85b542a5924ae6100ba8148d20821897b8410013f14ca981fa4d54281413031d35028, 0x5549a4a18d449e0e0000f6112795ef86200091ea4df2122649451dc1a6a7af9d221e348e8883859c92941a84bf280557c248555dc2ba1caf02302e8570001748ccfa9f21882e80048f7c8489921a69126f4a724469117cbc, 0x1224207c8f259ca7a120f447d3e9830df1ce4a5ea0571cc778ac862070498c02e9246f84f8c518d689c2e8000080e01c00048f7c82e89107034d642c9324a29298f349b47c3eabd53cb3927609c189287315a1ae9d2992af, 0x8483d11f4d19f466cea250adac1a7e285028104792815b77e56709111a09c842a85541764e4778de4d1109263008be362269771447b0891187b485be317e002a38081224207cace53c398ac9e55d2f8cf888c00151c04281, 0x1dc000041ed1bc002a3aaa1ae002a3aa80840006f8e71c23d2120424388fd19c6f0640000423e03a0001901d16802c6fc241e838473a3317e8711fc6f016000044241e88f86f8e7adb3e85fb7e0183140c93e17e002a3808, 0x3a8940cf80b1bf0907a0e1ada39c0eb060653e92213924b3f020c5950a050792815b68befcace12223413c532101086ba1d88ad71e52764662c268810246cfc7b0899a7318931801dc2a82e88c8f31451305d00037885be3, 0x5844340019b392174469d44a002d0a93603b4a48de258aa87a7bc4544384dae4ea4643c00019b3a8940cf83311b230e4c9a42a4d80ea3fa522340013a4a16600e0456d6392ce13db3a2340008c0660cc0000846e2300019b, 0x1320b88f8000114388e0001e01744693a336751285980382a822b6b1c9671ae3ca4ed6751990d8de12668a1c43cd348c8000ba2349d19b3a8940e48f0935566cc01c08adac7259c6b8f2acea331b516a4a8d021a3c000008, 0x43a91117c5311a000738e91db5680ec6f3367512849a24b0ad0f21d9f44940049a1ce3a476d5a03a230cd91f0e84826bcd64643de751250000741733f98c9127d11b64f2f542920240000046102400006d4ea0408be53cb4, 0x3a89412222f8a6875a6c2b1ac36a5a11f0011bccd9d44a13a08ca1e9f491117a1d8a64640034d85647c8c8008530687e0f0000174cd9d44a067c0588d1e11648c8e79183a44611c1db3ca49c6fab4076741255fb1150f4fa, 0x28a14792815b6ef6fc8915a209c418f81f2420211411ae938c33393e8590693e7090164aa8d87885dc24000a8e3606c000a8e640a080050a4b2fbb1f3b49295f93c0000206c8d90004951022d8a24ac000084864940019b, 0x9143e920d3328a058f9da0618154ca98076a59345f91869fc8b8fd3e67ddbb0831f0d05f3944242ce53db541782f0000081782f00054d3645100001450a4f07928125e455de8481a62447caaf1cc5b024000a8e39873000, 0x7e2c91923f1be49cf23367512834d85686c6b0d91b52327c4b42369f5938bc22e4f02404b9462f0002850282f455d0fa4834cca281c0aa654c27f24e44da891700005142a7d1ad1bc0f99b3a89426d03d98c2611241e, 0x672ba9380292b447c90800a8f8248f80003f1648cc6f92666cea25023e4aca74f89ec46d0f27d64e35a5e8bc50a0524d480156bf45e91783c4f07928125e455dedf91a6245688f51f2421578421ae5b0b697a1ccdb4ad0bc, 0x2369f593c8c97aa140a0ab2424f07928125e12c8abbdbf234c48ad19463d47c90855e1086b8482d926a400e65fa2f4bd15a83cdb4b694400005142d0fa4834cca2813b40c30283b52d7e53faa13e67dc418f8492b99f3880, 0x530a78f12a1488a90f10014727ed1f4c6548004fbbc946ca8000bc9468a7800bc9464a600050b7dc0a0d6278929784d75b12d084a39830528000d650223c6acbd5e05240001f8b246637c939e466cea25043cd350d8d6, 0x2b41c1383397e2fccd798729e7e1bcbd881a260d38f607b2d08b87c000010f014f0009c52d94c00151d708f10003c43e87d00091c3e87d000a2559df20fa34e8887d00151c788f10003c6918f10003c4a60f10009c68c14c]
private def sub_c_0_5 : List Nat := [0x6d639d7e8490f80005e14499c07e2c9198df24e790f03367512821b1ac366464f8999881428142924b14ca98bee0eced14a52c0c30287da1eb30f9df954230d248f85cc20078aea1aea994e9de0521f0a35091ca47ca62c5, 0x1ca0011842e6d61fead0d69b83f119ca397b7f91211750a0521b1511e4a056dba5c157e44882710633c841862f0c385e0000108f03e800336751284f20f88cd188e4918116cc07c00124e2c81f2322f03e4e1ab43b43f8e9, 0x33e66c05c590f81f5ae4dc6d61fc0e48c8fd7311855a85d0cc6b0d983c2f2612f09af3593ee2097b0867c285028261220e55b13a4030f2502b6efcad104e3d47c0f608435d9c8892e65e9b23702c05b9e087c00007a6d0bd, 0x2da3ea0f1481904e1c5917638bc0132339f01102480050234c8a9a072a45c005471f43e8004ea0403c4004f2336724ea250ab3660228e44661246d4e82333aa5904305c340248000fad723f36b0382f00005d1e02340f93a, 0xc10ac8361376780980008d03e1749d19b3a8940cf80b0f87245e4f20931fa4d2f342aa140a13607a2845ea391e24946b4b2968db0558f2502b6c97df91a624568a9e59c09c7c90855e108a08d749c6a8b217a1a4d98d7059, 0x92001b587fab48c2170d683d0ce6d01f336751280fc97ab19122850290d8728ab2a2260792815b6e96fc8d3122b454f2ce04e8784198619e3e4842af0845046ba4e2f0c38d517a2da3487336335c564f52e97cc0ac1324b, 0x397310bc99bb0849102059288f51a45a9988453e9ad5d89104680015b1656807ab556b03e0008483d00e85d00002ccd99f0ba4e84681f0928e97d13d0fa2f1b5cda3922a90287fb9916646230ab50b9100264fb3e274a44, 0x42e84969c948f28c11aa3d91b35508a288422340052d85f08eee91b43d3d08b80009202dae2d38b62d17e8f10004e82480b5e0235ae2d342e2d2178aa5fa9f473c934ecbb074a3d4883b67155a11a0026b0490de02db5c38, 0x6d62d1ae2d311a0003e08d1f812473c991d23b48c9379195686b0f1846234000491f92648c8f0016b411d87ab582a6d7a3489cd7169a334752f89b80042e84a2e1190001ac9d0490de02c4682e1e2dac0e5cc93376110117, 0xfc0acef9f54978216d2b21d01b01e24f5363500c2975b8414969b0770fd8fc9fd7b86a4cd38f288002add5d27a000e4aec48887e7b1380001ac9d0490160705536ba5ad710bad326e002edddc1540009d0490162340e0aa, 0x46a454b64c29aa399209592b532174a732e61f815a4bc102c56d0e8078a6c0c2dc386731b0944000a04488f91e405142df95b609d270d21a6abcd52209f0619688d7282108840831eab394f12f19e5e1870e62b256974a73, 0x9aa8d4a30000162342486f26f7609c01d39235878c4e42eb4c3ecd84724e9b5dcc44107c738e91db3e08d91997b57d6313d50a052468e56d83c940adb25f7e4698915a2a79670271ea3e4842af0845046ba4e2f4348a22f0, 0x398fa83f0000107b0a50001223e6fc82749c348bc0d7282108840cf1eab394f0d61f83462e07d46a8d11305186d3a65188330cc38731592b4ba53982b16492d89895022dddbe9af164000a34bd23733274a34290001142f0, 0x1825294ba8c3521b9d0a8e23c44c833460dc0000411e23c0008292d5f6528000911f205142df904e938691785a235ca084221033c7aace53c20cc330e1cc760ac95a3d4ba539be60fc0aca524bc10b687403c5360616e1b0, 0x1f84665ed5f58c4f54281491a39450b6c1e4a056d92fbf234c48ad104e3d47caaf0845046ba4e3545e8690471653203f4e90b81b9332732945d05736f0dc00140ad12822447c8f2028a16fcadb04e9386905c08eabc508ab, 0x933681e87d42d3cd0bd2d1e02a91d4808fa844468000ba1b82481d9b40f43ea169e60390bc801e08451d47d0fc0002486f0164e8469371cf760749c91da4e00e8d61e2dae0fc4eb9885d102d30fb3611c94448890216148, 0x5d82c9bf1ad83109edb22fb822483e140b66886de86d0008d91a4c11640002e86e11b7083f06b09285c5a52d1e02a91c0e71d23b6ae55eabf3f85748d8da85ae0b7e2800d057000422bbcd687c43a8be7a8ae0001743706b, 0x1193cd0ba381e01f80046d6fc0f41a5bbb8450000dc10dc0002486f0ba4e83707e11b70836b5c118dac3f81cb99572ec220abd3d27b55f43b23636a16b82df8a00340da0005705d0dc236e107e09202e794f35a08ed0b06d, 0x5df4a51f89200004c368498483d0108010bd3ea7cd299d81f2d535c45e1e9b5c18082072e50101602340006d0921b90b08d1e80842f0139d920c3e813000124372162741ac3f01c154dae96b5c42f3cc468000dc85a4048d, 0xdf7603681311a2b80591e5df4a4491181e08ed0bcf223c0002486d0262345707c9333f908c274516bc54831b581e9684f242e8e07811e0004e83787d6b93726d36b85c2300e235bb13044907c9320c67f0a94516bc57000, 0xda1240988d0d62b88f0aaa5a85e79cf2290b405487a29404c005abb54528005492885200057cb0e860a223646934ed839b47a8ec591440010c6d79440001243681311a2b80591e9b40f51da164233a27549944247800049, 0xa5a3c2eea3a43d2663e93847e374000490de04c0586d11a0c89bdd80d69127b8ae932a2d0f5dd88d4b502a1715c0003680b0269127b8200921bc4683226f760e4c466b83c545ad305d1f6350dd4662b8004fa9f291046800, 0x53c39974959270000691612372f12589561213a51a3f9b0904bd4c82e62c5b202f0002447c82f012fe0048000921bc0980b0da23419137bb13dc6ead36b90ba232305a07264611e000124378130161b44683226f76035a17, 0x30c5840482f0564e0a7cd82f43e8a94c22a6904088959909e8b99b078afe0e18825b4024000911f209d1fcd84825ea643012e6045b235b1626c13d153000618418cf2f0540a90003ee7a1f31500000230594f0002447cace, 0x5a73a90b8dd42d84e27a321e332817009000478570490de04c0586d11a0c89bdd80fad721744805c8c11aa1691b3890891b9332f65e42343eb1a65a850282ac5eb6c1e4a056ddf9122b45670271063e4842af0845046ba4e, 0x918724178004728f4190095a73a00582e8b72c97ec581681d11699b03f0967b23f4664800580099e02d194258d53290b21e35b1708d8130000c835ccf465096354ca42e87a968aabba02c0000b0921b40988d0642b88f009, 0x5676525e085b4ac8740702860f1eaa9b0da0615dadc4046d9f006d001534cb06d000b180a2851563c8852995309a81412722641d48945c1e13c27800008124248009ef3e50f22a8d21240019b3a819612a50b38116cc48b, 0xc4ab1a34849232a140a21e439230e4a1f86b32027df91ea92436adbbeeab5252e652c200a92ea4e00a4ad11f0160000a285bf23d5248cf4d4b4940a4e2f034c48ad153cb388b0d223e421578d72a4680f58e6270778ac82a, 0xa5a85ccd9d403ed36aca50474879164551040001900947a8e40982e016dae2407f42d0580f82f159568058004720c80584999e6b51921684a02c0000410c1240000b4728f4190094600bd0b1ad85a46d190d197b2f075c6a, 0x8aa8790e42b9ee9085247e50a050598e510c3c940adbbf224568a9e59c09c7a8f81063e4840421aece4c32882e65e8733702b4218000149aca1459a995300ec3b1276a89fc620286aa058998860000c835d5a1da3a4738aa, 0x2362191f8f08aa85d0f19b3a8940430000641ac0fc7d42e87a96ddd10c0001906b01202e78cef9cd3a84608642f4b4780aabba8ea6c47d48487a7b80b00002405cf19df3a8460822360ca95a309ad33e7319b3a807d2823a, 0x1bb384728000117d46e8001096ee3521d15c00005a449ee0801900910cb4e78a301182561701f0de21145c6a12a0011808c85c07e3e86f516254000320d62185552d42e66cea4250ca942cc59c08a218000321ce3a476d5a, 0xe4d19bd035222d280b02d050e01331af10add005800a9a25c4280050b7dc428a80e49a878e051eab307d0de8181c8000081f43e8005344103e800534c043c4000040e41c800004a6821442800bc821442800010c6c75800, 0x9ef3e51523f97b1a60d2284250b631a2b10a00019009016910100039eea140a0bd12b3bd1e82f9c21bc6511b6fc2baa8c8c39311945c7d8d514072a324563c22a93e97b2ed0bdbd05d2cc50cd70d04b14ca981d64c093906, 0xb80df8231400a56f57eaef1248844291b05d35c3412c0e43ac9809512e2b82900050b7dc8d8142149fd255f9700a58a90ae0000205c097000a16fba6a1e38147aacc1f44746f1328182540000810a2140000410a2140023e, 0x8aa4650f42582d3dd1792305c1ca6ba329de2166207200023004cf1a571687b8850000b91f91b0d04b0390951d64c04b8ae0e40026c8321ce3a476809931266351c933757c294efab44f42900039305ccd9700060c919216, 0x69b3d48ca1643f08a2922f124002f61700120c8738e91db56a77ce01f82150b37e1253d50fc529188bf1223605d0de10a125fb274428004588790eca08f60d11413e124001a6c1645821400052007364190092368fe528f0, 0x26000049adab53bc4921612a0021299b0133bc17a324350b4490000132624cc6a39266eaf87227b3bd1921685a2140055aab95783900006439c748ed0161ac048520e556a705ec9de2144921e43b1a2ee942a5a46429000, 0x5b08863f88c2003c940adbbf209c7c08367261a030130014ae734ea45a8c2582f00a4000190e71d23b40585210a2548d8130260026c8320128fc784a58aa84a12c16158248464ea0268c8174bd8b72dab8afd9893562c226, 0x641ac5552d0133c695cef10c85d1c34d8de8704a8000641ac5552d0128e5204f1a568e90bc6f69a870428000160c8048e71d23b409a3904b3c695d5a4751bc8d8f094a85ccd9d44a087a7b85200648d17a850280ba2d4d7, 0x439154728000643c06f0fc8de8490f34d1bc000190f08aa4650f34d1bc0001906b0262aa9693a038dac058859b36744a8ac1701bd0b084516dfa654f7b768850910d93a328001d484b662ce045170002cbc6a3a821056000, 0x11840009800028a14792815b77e4138f8106ce4c340670a05f042da3867196e0520013be7305248529409800064024058131942551c8259e34ae7523a8de2310e082016000194d9b3a254560e51708fd0b1ad12a0006f11b, 0x8ea0b84e800a9a2744e8009ee48d1782e9673291942742c1d4650000643c10b99b3a89410f42b1b48cc4a8000160c804cf1a573bd1d46f1e137263217336751280de43c46e7bc2b02600c91a850280b96c0c79ac1482083d, 0x4651666523605d1e632a125fb13c7b80002602c1909d1bc3944e8001ca66cea2501ca002afa160e4df81ec271db70874dc11ce500628e500004c0583223729e2aa1c12a32aa8a1e457264e499b42c1fa13a214651197e89d, 0x9188c0800002362740980b0648e920a3f8b80f50e2160eb200cdc2b5f48551948c99e8c07d00002602c1900313a8e920cf71ee46d1f92307a0b90b4ca3368c820cd70d0274004f71cad367f06f42c32917d8984e1b87e2ef, 0x13e4740001450b7e47aa492372f25e8ab1a6244962d153cb38840f35b6108a08d72a4938731381a45681584709c9cd8909f13e000045ae222000098fa2371544aa1c13a02c1919b3a89410f42b46533e13c6d05c1d50acb6, 0x2640000460015c0014291b05d2f00a0ab142474962995317dc7591320c479a403012f7e45708324027c4f800028a16fc8cf13ea058fdf71e25412529613e00002120240001239bc2400000411e23c0029a28223c00079281, 0x2740980b0640248d9181f43c253c55438256589000de8588c87ebb00f613c48932bf51947505c4465e4b650a050508ab13e2b89912c532a601db1f1d64788992a20ca5b02b4759825c57894708df5ba9af1280000460d, 0x9de208430f069a85c4300002602c190091bc25037cfeb122090b4270dc6b5192ef43a222650f705c85e32c4f5fa220000099e33bc41238104000cd81f84b0589c91205e0cc4a0000160c80989d1286b472a161bcd3520813, 0x1281f8000949fc8451246d1280000f89494e8926346da578481791c12800035a112321fa968aa0fc002354502722204e80011066cea25011000035809abe85a78cef42e4f6968ed1543a47388800004c0583201222072cf1, 0xb1927c430006fc02c1913a07b0621381db84378d6dc110450062834bd8875778139eb73117b6b8b31951b02e19a1f80000847c88177cf49328740980006402c098862362743f03d47e3c08cc2582c4e4058000121fa12c16, 0x9908c2461c986a33c36adb2597dc9e1da63ea58a806d0001f9bf00b0640246f1ad1048e4435bbb7a39ef61401d370076a32ab41c8224e0ac0882b0c9eac558d0f564aca218001ad26c87437cf59e9626c52214884962922d, 0x1ac46c40cbd6fc0c804dbd934502e006da573bd3ea3092a8817ece689e4640cc1e0da0004311b01635a5e87e97807440c9a03cb180a28509f7e4418326fd6f4a05c001a1ad1ca3d46407e6c4d423249696c4fbbabf50f45b, 0x2372f040cbd03a1f8190099e34ae77a7d46116c6cce6006a140a1212783c94092f22aef6fc8d3122b447a8f9210abc210d72d8398ad0948b02d02599b0060025e4bd1560797e8bd89e4640fc1e4745e8b6b6d12800005886, 0x4fb1e0a389f502b6c942d104e505270d20b21398b8c013cd49878cd014df0050000083346680048e334668009f637066800b196351358f99027c0044f5fa46c6b4bd978b194281417a725b611d86f0d40689400002c430d6, 0x19a3340027166e334002811a64bca927d22a5b0600004628c13e89400002c430d603a1f801a3903e1bec491b23313d7ec5b0641ac40d2dbba87a5ecbc126b180a28509f7e47aa4917a2aec54d824a8f43680996225246230, 0x58ca140a0bd1028f41901d03e1bec491989ebf62d894918db140a9e59d7e47aa49122abd6d82718039927116143360bf164024048000831ea3588d881052568692700b261823b0419a0481b8dc788048000082f237000547, 0x12804a461086d82454080300002c430d603a1f801a3903e1bec491b23313d7ec5b97b2f049ac6028a1427df91ea9245ea3d0da20419094918db140adb04e939688d723e048090000fc2188d80b1ad2f65e00347224c2786d, 0xc157e448ace04e421578c0014000058d62372f001a11336c9c0e81f1032f4190094751544ad2b9de9f49093c09012e5180a00002c1907e10c0746b11b97a2065e06d0068e44981f58c8f43791950a052c4c4f17abf62d80a, 0x9e34ae77a7d2422509e3bd92aa056dafd122b4413c23210abc210d72323000fc1e1cc8e8bd16d2b4db45e80a0008e50b01f024000058d62372f040cbd0060c804a11336c9d0aa8502802a5887596d2311827d28e3c940adb, 0x42d3c4412171e00cc0019b3a8940050000640240180a1bc2090b19b69a8692082f03e0cc0180000602c0e8d62362040501e17d1fe4d215014000058d62372f040cbd03a00c190090152024d2c609ea140a5f91563d524812, 0x1cf264748ed27a0941e86e03b4a4190000123842f00c9e28c8058000120c80580301557c1981d1ac46c4403d10239e3e8e904a3b49e80300000c0555f0641ac048330e46b4768e91ce2aa96a179e22b07288506600019009, 0x27d2306284b0000f66c88d0900000e9259b00dc0037e0060c84e8338fb2624c81d3933ea7c88da5305edea2f27c0c80006b0122a85652d9e285c198000d6df8048321543169694042f702e0cf14720f6e103200157c01809, 0x93abf4240000160c801a320968e41ec180dc07694cfa9f287517cca195166290fc46c3b23c84b0008c8048039ce1bc05832b12df81bcfa9f33b10f84811812d224180dc8bd0ec599943291b0fc8f23b0258008a52fd17a36, 0x960f66ca4447b11e461c90640021106ba5a2a87806fb120746e92345e0ba104ca392876464520dc8f4258000de02c195896fc00c04ce709770213c2d2808e46283406f4a67ccec090b2c4622f45b23011e2485e0b909421, 0x5024bd6ddf95a209d3d0f508435cdb3562c85cc0db5e036002664c224a120000466fc37eb685d01839e7d019b777102603200000c0480b0653c695a1785e02c0006f0160cac486b0061210bd2d1e10be248aa4743f119a31, 0xc04d2b9e202c0fa3a33672648d2909035a2c03d9de029bf044a9d33b1022650a0525e4ba0368c047df7278a581810b3e77e47b0f881a06c0001450a28401d291ac02695cf14751be778d05b135e5a07716c2e8438f2, 0x8ca8c1784d6960898368000134ae778039f53e06b0481b31962da305e135a582260960000580a07e66dbf00301272648d290373e092c7eab3688258a70bc06c000e1b4a178000d60133be789251b31fa2d8c54604f86804b, 0x5b77e448ad104e3e4211411ae938bd1731a41442cb070ee00001809a573c51d0483378814281417a35a77a268b12c17eaf083c8c0269490b00000a285156a614cac024e44d8f9da57e16da804d1a4bf02c04d0014ae77c5b, 0x411482c22f0360020ac7fb7d6eede0580000f4058099e207d1d01b09611295cef33600c6b0480da86e3fa4499d8814281417a1625e4ba0443426bad89690857ec7e0eea654c03b4161d89227f6a8088002850282f479281, 0x18e0b8918fc15c4c8962995300ec8f135204a581860559842d508af6acb981a880752ba8ee8200000267780b336df801d2b036074464fa9f3346a702e9688be5d45203384c0d8000133c405b7e0060f40fa3a03612c114f9, 0x28bf4638200443c940adb0b0456fc8d3122b45670271f24215784228235d270773407ac693910a209191020000020d207700002091058000051428fc2597dd8f91e52c0c302accbf22bc51889240e18110009f4a167c814, 0x45f166296134648d80ccd49740b81000001666dbf0039f53e6a7032013060468448a408268a3304739d1682000002c01cfa014df89f03443b1141901b8301111919b9f353846c6c8a48e40f80905c48c7e4d544d8822c285, 0x1769ccbf96e7820c8000199748bd144ce04400229c800335641000003e00c048129b449673cf847406d198da024000ea0e48561150ed9890006c000030160c80d82003a0f40fa390160000180b06406ccdb7e9f53e6a7020, 0x13008a584a79688c26b2d844d2e81912cbee82ced1d021430d3fa4abf2a587b0f82167cdf2059112e18100000081642c80048e6e82c8005e6051428f2502b6efc8915a209c7a8f61f03e42114149c2259c8d235c1442cb0a, 0x46012c36cd69ae1110de2044d1fd428149742cc5e8061e4a056ddf95a209c7a8f61f01086b8896725e8b9b702fe5b9e082200000c0e81f01202c2e8880253c51d52b0913bccd8d69b531892ce604085436a1b8febcd42814, 0x99c079134580400000e81f01202c2e8880253c51d19b0073e0259253931f819000028a146b05d1aa8c140df7278a581810b3e77e47b0f881a0c0000200060740f809016174440129e28ea958489de66c6b4b08b52f65a215, 0x85e0800000b0ba2206b01d01204a95822040bc0184ba040000110090ba02c0e8880254ae789d49ae3400c8e4064116cc0300000881000303a07c0480b0ba220094f14754ac244ef3363581f0d54600c14080e9780c917951, 0x1dc12c000df1ce3c9ea05707c000018209f402e7cc2f04466e7e041502b44a0a855b609c794d10133c6778301bf09073a388de0e1ea03a0ae0c80002e46048c478300000250b2179e20880000b0060242e82042d3c695a17, 0x4e938692d11ae5042110859ca78cd8f611212c731382b2794fa02a05692f042da5643a038143078a3927a9b1a80614badc2343ece93e441a7f15d9a273ee509318030afd00c0001123da12281122420792ce07d1bc93180, 0x50a05020a81122abc054d10120601802f4748e46d01b29e2b80c00001600e178223360c90d0209f53e420cfc9a202470a329a606091a278b12ece4a2f8b2060002811a6a140a09155f0903b8580070bc1156d1f23cafcadb, 0x1ecf50c00897f2160000039d80267380a9f33e8172302460bc7b08947212e15c450af4a6464948b24a5ea22d7f71617e84b0011b629a2445f2ea5c2220ae0002a21d97514d1784b00002c01c2f04466c1921a0413ea7ccfc, 0x5a2a79670271ea3e484042282938691ae0648680c4e70c012c70a329a6160468bf2e072428c9456e0f9398e62b4060004249f53e4cd8419f931a36d2926925117a2d0b12ec2c000028a146f8e78483c940adbbf209c94926, 0x890940da3a07002c0000b0120601152b42c66d0d0fc0060827cce79632cd16832000060018209f202c048e14673c673a16ada1d512cb19668b4110000060827ccfa01602617cd104466e7e04150a050792815b6262fc891, 0x42c85c5a1ada5b13e1121f2468bc552fd9180ba29478c268d80c00001202c7a2319c14ac7e0e408a00ccd9d4015096cc23a47322e6e4a7392495214529f48bc0c000006024058209f53e40c0221103f295a1633610419233, 0xb125110f910b556b0100000163d00481b1cf22c74d5a1da06c0000b1e9654560e547206c0000b1e800c048fca5606273cb145b2f25982e45d0ba6a4fa9948d8d9d2943b14a350e5080060000090163d2958fc0d68c670018, 0x9e206072045017890111ad42c1d41100001200e73cf10163d01121fbd9654560e54720880000b1e80ba5d0ad01200e73cf18cb149222429b4436f65ac4401e87ba1a4570601100000808010000a9286ad4c4cbb285aafced, 0x9188d9211700300000181885e3902280b1e84e804cf19ce06d0f820038dad7ec9b93b661091d4036000048039ce39022cf103687c0c42f0163d073c991d23b6ad0729180831202235a0b917c188421117ea1293a08000009, 0x961169168db42b2f44d452036000018184670bd0b80a016d34cd8f40128cae04d09ae5010e8570688e5bf21a0833f017830036000058f4006024720450310bc0da173a802a12d9847439c748edab53be7048b04a87e634dc, 0x303d001d5a1da3a473d59b3029822a1ab393c83288c0a804a7d02200013010020000012e3820000060058f400602519c2f42e66cea34d01406e77d5a1da1fc74b6b1cf566cc0a608b67032a3a0a93ea7c4d024a121124dc, 0x470be6ba1205d27610afd040000058f40300240dcf14657201019b69a08812a390ca248178b843a86ae284604000005b4d3360600481b9e28c801ce71e91b613a1dc24856684591f88b65882500002da69d43360240dcf1, 0x696eca00e7b803a476d5a9c28d91e970040000058f401557c728724723b4198e91ce06c0000b1e800c048180373c6738200142108a49943e0600000b1e80600481b9e28cae014000739c10216228df8d6a1f068b2d16a2f, 0x73e47a01b04075001559b3029822a1a024392ce0699d21946d2330040001001b016061764f51e839c748edab53840121a6fc6b49b03427c500a15c0b8370801000a920080100003602c0c4f51e81bd0b5896fc6b50e86e, 0x240180b1e80627ccf55d800a78cefa5756a17cce1da85c749d401439eacd9814c1147259c0ca8e82a0488df3e26862024a891428149b92c22d0b31b68990acbd67f1944da815b6b441381a2820e801000016061764f5, 0x17a018792815b77e448ad153c09c7c84228235d271732c85e8693646d46b8288c80bec1d7a836016f3c03000a683a80580000467e958757a066c2446fc401b54281416626d40adb5a209c0d1410740240022c48287a2a803, 0x3373ea674d024a8926d4b08b436d0acbd9680240346b5fb27632dfe50a0505980bbee4248524abf2a587b12921677205006000051428f2502b6efc8271ec3e094889672f51fd00b0008549d01c6d7881132850291484c0b3, 0x9a08922d215b3f67a7b4fa24b3689d01c6d601a784ce6b92c06dcbd8b289aff46b50a0517e8b393a02efb90921492afca961ec4a4859dc8140180000233f4aeacb4d14c1d4ea59808a392ce0650a93d9e859fb3c4e80e36b, 0x3a9660228e4b38196cf13a038daeac99b69a2982a4f60073ea7592546336a682248b48540300933f2c1168db8cb14a5eafd1351ac030000053c22cb5c45b2c004800005565a68a6336752cc0451c967032854006f4275a31, 0x44935d1800e712060000028b52c10a81845b39a71a1d0300000145aa571480c11b0349110ecda9c63389281800139a7d0d61b31940d00097b198170d64393440c00027c501125c00240000100e9cb3a82a009000009e859f, 0x4372f64ec65bfca140a00b5b0a654c5f707682c3b102494c414b08e216771d480e0013e67b8030360001723096806800002ab204862b7e7a066d124d7460039c480e00000a958067a167cea59808a392ce065b3d564cd818, 0x3920786c87c013391224f82369f44a45c04c038000540073e0048002747500e559b30dac228e4b381940300901cd7003000005564ea59808a392ce06500c024090c56fcf40cdcf1a560600745a9608540d4d79ac06c6b00d, 0x1cc06000285028b606b4d79ac3462da995317dc1da0b0ec4088524a620ed950a9611cb9885ba90e2080000021ac00c4a4e38b63640c00000538c04809000009e80e71d23b6ad13a33667e7861a0fad70464da6d70ba3f5cc, 0x134ae78bd01ce3a476d5a27466c0e8d603036492dcc8b736a3f36b1967240f4d79ad1f036c654503466145a9617f9428140403c940adbbf224568a9e59c09c7c0f61f2420210d7672224b217a0ce3601b011048f8c859e5, 0x50a0a1aa8162660580003b530a643b285bee0508524a542b98400715d4eacf4823000051408175a2278210d72e65e8b236a02e0000145a230014672158fe01400002028a15e819b18e8842947f0829109c8220000080300e, 0x9ae8c272cea0a8014000194493ea158030320000119b00c038048180362900a285a573c5e80e71d23b6ad45a03535e6b4d185cb6001c2b9ca230110050591fd210bd8fc05d7ea995300ec3b10276c08d3501618801400298, 0x9cad72718a450a0516c4d19ad35de808c8560b23fa4217b1f80bafd532a601d876204ed811a6a02c3100b8000040b9184af01c000013d000c39c748edab40140f81d1193967522b43b16802800004019e800ea5606002819, 0x4d44fc2d8190b414d7f02200151c66019000051428f2502b6c295f9122b454f2ce04e310630181f03e48404267261939a882b43980c000a6822c0c000005345e84e5119115ae19b02e4601e8ce42b1fc0b80000466e7bc2e, 0x82cf40030e71d23b6ad19b8571167bce56b832c464f1a5738e6bcd69a2291428145b005e48c8003c060962995317dc1d9d00ec4901101621492afcaa152c3e041ae63ee7cc403e75d4388f4bb504a0014ca850282f4620c6, 0x34c590bd0d20ce1386c05606c04412324780f8c3090b29692c9c27313c1cd89005000010140280011a63e223050000013d000a03a0b006336096170289347257ea7693b4ad0f4d104a0010ecfa2d29050f46f05000001005, 0x9e819b00c39c748edab40160b00e04a0746b4af83d2e9ae4f1a572b44a2f09ad7fa2d4bd44ca140a4cc090364928289b51f80f0201e4a056d92825f7e4698915a2a78138f51f03d87c90855e108a08d749cce4449aa, 0x460000121d9ef39510a2f0f914a76ce3484910464da04a0000286fb123d0700e1002086bfd8000c845bf00c18a8909f00c0013ea7cc5a45e89056c6d2942343d452392018000027a00161205dada23272cea4568762d005, 0xdf624d6cfa9d51208dafd1965a61147c4240a00000200a8440606fb12094d6cfa9d51221691b5fad70659698f93b678ce65e13590e21e4242327bcca8400781e8a4484a140a4d81660614ca980761d892102044ed80b023, 0x9a20c8000029ee8bc1424405e1f2768ce119368180000053dd0f9c99c6d721741f05c0bc0045282e724140000040300286fb12845bf02327d3f86282843b3de72a214891fcb85b11196c27783115208c000020460150880c, 0x1f020d731f73e6201f3aea1c47a5da80c000022850380004e91852a91adac0e03300000811c5a01801437d890653964aa2b5fb2be1702e0640001180c2740c91852a91adac0e03200001437d8901808e2d03085cd7145d2b, 0x30000010050df6240606b047168194fa9d40ce174cf5fad70b4c9e0713b678ce65e13590f21215a0a017cf799433a96cda9b02a873dac1d21e8768a4ab4a140a0b30304b14ca98bee0ece80762480880b10a4957e550a96, 0x5641b1278d452e41496afb0460000100c0ba4e80286fb13754450186d62580e5d244139a7b4f823635a11a128b82527748d5a08461a43601a08800002018174358050df6257eb5c9db4ae3e212a5b0bc5527d1cf568748ed, 0x17d07ee922809eb1ad7a850282a45edf90623d450b6c492a056d91525e34c48ad159c09d5794149c5b06902308e088002815a2504488f91e405142df95b609d270d20b835c211081eab394f0e62b256974a7305630525e08, 0x9eb194281417a2aefc84d1eaa056d91525e924698915a2a7967027210abc211411ae938b60d21cc4e02e04e2b40ad8c27318208c000020181749d0050df6241161a05c8c2950330cd3be7136b12c8456801d0390b41ec21, 0xdf6241100d5fb16e4a8d64226b4068000040302e823baa228114f027401437d896d62580e5d244139a7b4f85a10d11a00d996034000020453c00605d00a1bec4d8a05d2be5a45bb188817ece69ecb400e8be83e8ee6d4d8, 0xb121749d36b0397311058a4228740983d9e938c0f0d65a091257c1f85827c1100001a0302e8050df6257e8188b72546b0220300000106b0df62577a1d93b37d0955aa5a3b4550e91ce088000020181746581803000006005]
private def sub_c_0_6 : List Nat := [0x90035ab0244ac20a25d2f01f88c611c964240a000002b188aeb158d9c7392c7ad04690b01400000401437d890181749d0186d6072e62200fe03435cf304516a46a31ab44f46b56095e45eb0a12ac51ed1202300000a7806f, 0x2864ecfe83c67aaecd4805000b1827a850297e47aa491561754ca980764f078aad226490812960b6b99a4880140ba89f8290324582760f032000118050df6240605d274061b581cb988803f80db1516a468331195689e81e, 0xfa91210cd89c8b420fc2c28c13d6309f4688a07e2850293221b0abbf363c7a8cfb1c9240ca815b6454978d3122b454f2ce04e4215784228235d2716c2c8348731380b8138ac9d83d45681502b4978204f2da565021b48e8, 0x6d60283780d6b93c2482d05fa1eaec14a4362b67b2ec45e0340000200b15e734e34560340000227402aaf87f0381c89ec8a018000010050df626c500c0ba4e8068186d6072e62200460a108a1d02713c1ecf49c6079090d6, 0x6d60283780d8b404e76d2b02b2c00d4d65fb26ce4aef0f40613e94a9982b51300d0000080555f1cf2287493d1da0600058991c0540000201a0142e80c6d6029ae4f09212d1682fd1ac1e80acf65d9400098000040142e80c, 0x45d26e3e01397a72577cda9b02f80c0190260000ca630469e0141010c7491679943b842cf9ba7032000020280500027d90e0500029a0ef046001428140162f56c06a032002a68130260030b21446f16c098000040142e80c, 0xa560557ec901971d66ba2401a0000105d018dac0506f6b93c2482d04403643d5d85d8528958ad0340000100d00a1740636b0141bc09b5c9212d11022e8c204c000028b4034928050ba031b580a0df3b678d2b02b2c00d2fd, 0x39396754f900c04115a211604f93c8c50f4df8208060000080280a0de0567680d8af2424d88c3930905f52b4613463acd78f8890098184380680054da9284ed4c4343f4027b0130000080280a0df15c2e80c6d60340981a, 0xa02a94a219d4d71b580c1e80841500000401802c8f4f2b403d02a000018068050153ea7535c6d60307a0210520000100600b3c27735c118dae1200c0340000100d00a02837c579da0540d2fd6d6032120f41c200446021, 0x1da0180000200a0340301a5a01e81482a921119ae0050000081480d00a02837c570f40a9764469f33de1602103046d7ea2b56d2ec5a8290000081480601a0140545705516915a2f9ca2b5ae14a6d60040602a0000a80300d, 0x4480680000200a031b587a01b3b40506f02abf64808c17c32d3ce2447a3f118cda8b80680c4805de060000052942a6d7a368dabbd0e4e7a524940d0000040140506f6b93c2481485fa2a6ec14a01a0000555f1ce06074872, 0x160c80c80050a0514ca98076284599060eced8190004c6aaefdba81a60bc210312f81e01880001073c18800a8eaa41780019339d0f82b0011f07e2318b80a80049e8f4871124538ce2346b02900000a3a80a8aebbc09c7a, 0x9da0557ec901962323a8be03052854daf0340a41521c03335d18ce99ce87c030004480640c8000053b44621ca5235a5e8fc0560666d1259c653a6603150a05005a995300ed058b32621d988019000872948199b00de66031, 0x2901e85494a034000014f09dc2300c800010bb80c00000401a1200c9e12417ec8e01ab403d00d000009ae08c9da030000020141bc0636b00c0600aafd39326c03000004d71684f003000001006018dac0506f8ae1e93c80d, 0xc37c738e11c066c3d10f0df5fca5236b1360056cd3b1489ac600a0000140100a00d0907a05d0020867ccfa01adaee501c0300414281416031c962995304c0759b426a0646112e0353b44635712e2a04e37a00c00002ad0, 0x5c0840000200a0180506b1554b49d01c6d73c10d37e18a4f8a05c00301bd09589392bf64e8210000181fd59b448905385e0300000100500d3c06fc241e817473ce5014869bf5bb43b3e806821ada028000084a803400005, 0x13e8b419000004014050211ce3a476d5a9e10bb120d61f88c65b03100001627c4e4340ac00005004018050211ce3a476d5a9e116c170d605589272a1e4633b01480000c0283593a0382a9b5d2d04266c37a12b12bf62d82a, 0xc01676829014084738e91db5689ecf00df582c4d61b14bf415a120620b80758cac5636c78224348460fa2684d0b11ea2d9012201c822000018050120df626c537e8428909c83485a0c8110220016310ecf7442910b8452, 0x1d23b6ad00d1b20740481f01a000010069ca87406cfa03e00c0680000a008034f004466d0d4ed052028108e71d23b6ad2fd0620b80742102509615854013121100120000140337e0244e51203447b0b40f02503a04800002, 0xaa32000f244042000025e3024000010069da028464244608788d82a8aabf52087401c0000259901a0000280200d3b67800a04239c748edab40365780e1ad892728fc4633b22e21e014000010069da0840949a0440a4050e7, 0xc488c67b8213361d5bf03da9c91229021000008028069da028464240df6240f03047b3f81080000c2aaacd2d4240480000200d3b40508c8488c21700e9f33ea688fc46204a2e021bc55641121201c002a4de10440000321d, 0x7aa140a06847a308962995300ecb847f2607403b49a1420880b27f150095c1016000a16fb81421492afca962a40940026a02c3100b0000040187e45c0442c416b7b704e04db02200001048022000014014ed01423212230, 0x45a5c80b000004014034ad9da028464244601ae1700e9ef38d16caec483f118c5c02408667a3602c1bec4afd43f1e007000004014074f795b38d16cae9da028464244601af120fc4631700902199e8da7d4ca09266c3a8a4, 0x29692c9c27313c1cd8900e0011f26bd594251d62ba320520000280200c0386b4ba95b3b40508c8481ac7e23197b170090160424966d47e03c8f6724e943c0880000200d3b40508c8483f118c5c9c739d0f0210000180122f, 0x5e09f468a2685f3302412506e36516cda8d719c150291920790919bbfca140a0201e4a056d92f2517e4698915a2a78138f51ec3e07c90855e108a08d749c2259c9aa34c5e8b20d20ce1386c05606c04412324780f8c3090b, 0xb3b40508c8488c01555a0fedad7e8158b124a4e06f46266c9b6249ad1dd0aa268b20380000200d3b40508c8488c03580d01d5687687f1d2dac73d95024bf41500d0000080280695b3b40508c8488c0070d697408a6bcd6, 0x8488c01500e006bf6170d61b20241081fc493593e86f99962ac622683f164e48030000080280601d3b40508c8488c01500d02b1624949c0de8c4cd81fc4935a3b80944c3662c81b0933450a8990078941603d00600001006, 0x121240d89945b2ec0900000a018014ed01423212230c4800c0686f42562a17d8c4fa87a7bce343e8b62c8110000080300301b3b40508c8488c03593a5fadae1701c1ac3640482122e07d0900e0000080280601b3b40508c, 0x28235d27339354698bd1641a419c300d86480882b24b09027828b1404800004055044000010030153b40d80b74a06c00002028a146b0030153b6fba0b21492afca961ec4a4ee10b81406c0000200d3b40508c8488c17800d, 0xc80a40000414a09c00061044c901100000a008034ed0142300681103e02612230c4866ce4c590244966d2f001c35a33cd69ae3453e803148a140a0b3036078100f2502b6dd292f2517e4698915a2a78138f81f242157842, 0x122a79318f92103cd428145a2ce56ddf955e108a08d71f0938d51a62f4590690671b00892582713c088000029da0284642446135a6ba63028a14599074fa3598a04a0a2c4824027052159ab32106a09c000040520a4005e4, 0x409f131aab32408d3c028c4041017842a1001c2400f33c664d28272bae5c1490354001c005341c60a4005345d009c0054700e01c0053400e01c0000200d3b40508c01a024091259b5091182f01ad19c018f25024bc940d3, 0x119091186249af3580899b03e7262c8121ac9f46880703698d5599205040710508090678cc9a52bae5c0380000a008034ed0142321223002207f1219b3931640927d0483240680924b3697800e1ad19e6b4d71a200c0f022, 0xd3e67ba1e0240000280200d3b40508c84801c7e231962084018d624b2f65e4da02c0380f2c647a1ee7221e022000010069da028464241f835a5e23196200c358aa4394b43da12bfc66c070000040140300e0060367680a, 0x14441c1000f01e0000310401ea16fbd08a165316a02101e002a385004200003199342695cc8200004b0980fc4d42a012b82022000010039da0284642400e3f1188219620440921f45b1640b45200e00002a429b48f40b000, 0x4601240922d01f892688999668790e49a02e03c0000200a01806ced014230038150de07c0499b0060485201450b16116c244601247e2319661d40b0c26fc0f652c52a9d3ea67a1cc4a1a24d12c532a601d9d00ec49083011, 0x1a98d559920469e014101a49420ccacf328678ee10b7180380000200c00c06ced0142321223000e0543799b03e024078d61b249635c7e43803a6bcd61a38800d8070000080280601b3b40508c00e0543781f01316001c24, 0x2484293fa4a680a854b00f5cc77085b560f24307fba6022000040b701e000030029da0284642446005142ad89ad35c0380dab43b4748e70061ac5552d424d345319b01626c0580000401a7680a11909003d5a1da3a473803, 0x112f51271731a4180289ae56ec013995e2dcef00880000a008030039da028464240d601ead0ed1d239c5552d42466c06b4d14c8c26b01f0128782a4fa24b1af102850282616c21a8b089a2ccd79b4a654c03bbee4247e876, 0x42b19c0581119202c0000200c00e7680a11909035807ab43b4748e71554b50919b01ad34532309ac07c04a1e0a93e892c6bc40a140a0985b135cea59808a3903fb6b0223c940adbbf22454f2d15a43d47b1291f2108a08d7, 0x9ad35c068ed1d239c0186b1554b50934d14c66efb90921492afca961ec4a4ee10b8140440000500c00a7680a11909003d5a1da3a4738030d62aa96a1246135c0c4d601a07c04b4d43c1527d1253362990d4588d689b10459, 0x1b568768e91ce00c358aaa5a849a68a63363c885109022000014ed01423212007ab41fdb580b5fa3b4748e7006a140a0111e4a056ddf95a43d8948897a8fec0580000c00a7680a1190911801450ab6003d5a0fedac05afd, 0x1d239c5552d42407c04b4d43c1527d1259b402c6dc585fa66c53098460b626b4d73a9660228e4532a601ddf7212ab47e8762489297334052c200079dc5d4d58f48fe75603c000060053b40508c8488c00a2855b135a6b807, 0x16046fc8f525292407a815b62454f2ce5a5830843d4008398ef0620080000100a50234e769a6250010f9004000010090040006705c9e27200480000200c0380a2850237e47aa499da0284642400f5683fb6b01a00c358ed, 0x69a0245321e4340107e2319632ce74a2d006000030029da0284600d00709035807ab43b4748e71554b50901f012d350f0549f44966d2309ae060024bd97636c0200000401a7680a11909003d5a1da3a47380301a03942814, 0x133892ad4ee01a000058041da02c0000b1d202c0000a1ce02c00007012028000030040700d36b9e0d70048000084e80380000637e120e70320680200000401802ced0142321206b01a00c03d5a1da3a4738aaa5a848cd81f, 0x9fc2c97180e00000c02ad09b42f91e80b0000080200300a01f0d0fc4688da6a80a0000100280b00601c050021f9892784ee032d703ed5a178dae174da9b046c0f5cc1b33e1222409c801c000041f80b80680d00000805805, 0xb128ecb82365a02fa0b81a0020b815c2e0110d9090d624a8467b46845e02800008bfe020000040040180180d00f868cfad00df6240517047603805c1f5fb16c060070000080200500601803e1a33e1bec4ad01f88ed1e80b, 0x180000180500c67c37d895fa5205481a5a01ead621d5171ea4f4f946c848b84200868bc06800006014010062902a40d2d00f56b0cf80105c1bec4a3b0fa5c05f236014bf63d2ef42207616ce543a0280000300a018cf86f, 0x1536249d02eb580280580c6d60ae17434011731090d64402cb0bc689ec8f517c170020000180500c5205481a5a01ead619f0df6257e80c5d8bbd0fc7a93d3d91b2122e108009a2f018000010060180767280d9f48791fc55, 0x47e02400002006019ae4230fa040048e71bf2f2770194622f22e01e4240980680001401e5e00c00001c0080a00000c010019e13b80cb5c848029b5c2e0fe35aad0010010920aa220140000300300a67c0d2d02901bc0087a, 0xe0000380100200004001002000010060072f65e0099e12be2d99f5a01bec4d8a5fb63211a128aa0205f00b4760200000829a0200000300a018080096b81f61180d33eb40a406f4241e854d898ab6b00580824687e7c4f6, 0x4000020020068d001800008024b8004000014010030080180380c01202000a3b47a02c592e300800004806b12024000080de0240000200667c0400000400d6800400002001004c340080000c00201d7800800002803cbd, 0x18020033540080000800802a36]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 2486 97 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 746529 104096 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 104096 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 104096 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
