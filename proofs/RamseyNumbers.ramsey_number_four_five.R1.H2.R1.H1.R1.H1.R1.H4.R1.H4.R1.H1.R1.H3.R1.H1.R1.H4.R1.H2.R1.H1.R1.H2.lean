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
private def cube_s : List (Nat × Bool) := [(43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 104096) = true := by decide
private def sub_pt_0 : List Nat := [0x7a16300075163000730630002f063, 0x1406a48b1002e18b1c06a08b1402e08b, 0x496710005d47100059471000554710, 0x5d871000598710005d6710004d6710, 0x4dc7100051a710004da7100049a710, 0x5de710005dc7100059c7100051c710, 0x526710005e471000564710005a0710, 0x4d48100049481000568710005a6710, 0x498810004d68100049681000554810, 0x5da810004da8100049a810005d8810, 0x49e810005dc810004dc8100049c810, 0x4a0810005de8100051e810004de810, 0x526810005e481000564810005a0810, 0x554910004d491000568810005a6810, 0x5d691000516910004d691000594910, 0x4da910005d89100055891000518910, 0x51e910005dc9100059c9100055c910, 0x526910005e4910005649100059e910, 0x4d6a1000496a1000568910005a6910, 0x51ea10004dea10005d6a1000556a10, 0x564a10005dea100059ea100055ea10, 0x568a10005a6a1000526a10005e4a10, 0x5e0b10005a0b1000560b10004a0b10, 0x5a6b1000526b10005e4b1000564b10, 0x51ac10004dac100049ac1000568b10, 0x4a0c10005dac100059ac100055ac10, 0x5a0c1000560c1000520c10004e0c10, 0x5a6c1000526c10005e4c1000564c10, 0x55ed100051ed10004ded1000568c10, 0x526d10005e4d1000564d10005ded10, 0x4dee100049ee1000568d10005a6d10, 0x4a0e10005dee100055ee100051ee10, 0x5a0e1000560e1000520e10004e0e10, 0x526e10005e4e1000564e10005e0e10, 0x5e4f1000564f1000568e10005a6e10, 0x56501000568f10005a6f1000526f10, 0x569010005a701000527010005e5010, 0x55461800514618004d461800494618, 0x51661800496618005d461800594618, 0x4d861800498618005d661800556618, 0x3da618005d86180059861800558618, 0x59a6180055a618004da6180049a618, 0x51c618004dc6180049c618005da618, 0x49e618005dc6180059c6180055c618, 0x5de6180059e6180055e618004de618, 0x5a061800560618004e0618004a0618, 0x526618005e461800564618005e0618, 0x594818004d481800568618005a6618, 0x49a818004d88180049881800496818, 0x49e818004dc8180049c818004da818, 0x5a0818004e0818004a0818004de818, 0x5a681800526818005e481800564818, 0x49a91800554918004d491800568818, 0x59e9180049e918004dc9180049c918, 0x5a691800526918005e491800564918, 0x556a18004d6a1800496a1800568918, 0x59ea18004dea180049ea1800596a18, 0x526a18005e4a1800564a18005dea18, 0x5a0b18004a0b1800568a18005a6a18, 0x5a6b1800526b18005e4b1800564b18, 0x51ac18004dac180049ac1800568b18, 0x4e0c18004a0c18005dac180059ac18, 0x5e4c1800564c18005e0c1800520c18, 0x51ed1800568c18005a6c1800526c18, 0x5e4d1800564d18005ded180059ed18, 0x49ee1800568d18005a6d1800526d18, 0x5dee180055ee180051ee18004dee18, 0x560e1800520e18004e0e18004a0e18, 0x526e18005e4e1800564e18005a0e18, 0x5e4f1800564f1800568e18005a6e18, 0x56501800568f18005a6f1800526f18, 0x569018005a701800527018005e5018, 0x4565200055452000514520002d4520, 0x45a520005185200045852000556520, 0x51c5200049c5200045c5200049a520, 0x5e2520005a2520004605200045e520, 0x2d4720005685200052652000564520, 0x458720005567200045672000514720, 0x45c7200045a72000518720004d8720, 0x5e2720005a2720004607200045e720, 0x5a672000526720005e472000564720, 0x556920004969200045692000568720, 0x49a9200045a92000518920004d8920, 0x45e9200055c9200049c9200045c920, 0x5a2920004e09200051e9200049e920, 0x526920005e492000564920005e2920, 0x4d6a2000496a2000568920005a6920, 0x564a200051ea2000556a2000516a20, 0x4e0b2000460b2000568a2000526a20, 0x526b2000564b2000560b2000520b20, 0x4dac200049ac200045ac2000568b20, 0x4e0c2000460c200055ac200051ac20, 0x564c20005e2c2000560c2000520c20, 0x49ed200045ed2000568c2000526c20, 0x5e2d200055ed200051ed20004ded20, 0x45ee2000568d2000526d2000564d20, 0x460e200051ee20004dee200049ee20, 0x560e2000520e20004e0e20004a0e20, 0x526e20005e4e2000564e20005e0e20, 0x526f2000564f20005e2f2000568e20, 0x56902000527020005e302000568f20, 0x596628005d462800594628002d4628, 0x5d86280059862800518628005d6628, 0x51c628005da6280051a6280045a628, 0x5206280055e628005dc6280055c628, 0x5e2628005a2628005e062800560628, 0x5a662800526628005e462800564628, 0x5d482800554828004d482800568628, 0x45a828005d88280049882800458828, 0x4a0828004dc8280049c8280049a828, 0x5e482800564828005e2828005a2828, 0x556a2800568828005a682800526828, 0x5dea280049ea28005d6a2800596a28, 0x568a28005a6a2800526a28005e4a28, 0x5e4b2800564b28005e2b28005a2b28, 0x460c280045ac28005a6b2800526b28, 0x5e4c2800564c28005e2c28005a2c28, 0x45ed2800568c28005a6c2800526c28, 0x5e4d2800564d28005e2d28005a2d28, 0x4a0e2800460e28005a6d2800526d28, 0x5e4e2800564e28005e2e28005a2e28, 0x5e2f28005a2f28005a6e2800526e28, 0x5a3028005a6f28005e4f2800564f28, 0x554730005a702800527028005e3028, 0x5d87300051873000596730005d4730, 0x5e07300049e7300051c7300045a730, 0x5e473000564730005e2730005a2730, 0x496a3000568730005a673000526730, 0x596a3000556a3000516a30004d6a30, 0x5e4a3000564a300051ea300049ea30, 0x4e0b3000568a30005a6a3000526a30, 0x5e4b3000564b30005a2b3000520b30, 0x45ac3000568b30005a6b3000526b30, 0x4a0c300055ac30004dac300049ac30, 0x5a2c3000560c3000520c30004e0c30, 0x526c30005e4c3000564c30005e2c30, 0x5e2d300055ed3000568c30005a6c30, 0x5a6d3000526d30005e4d3000564d30, 0x55ee300049ee300045ee3000568d30, 0x560e3000520e30004e0e3000460e30, 0x5e4e3000564e30005e2e30005a0e30, 0x5a2f3000568e30005a6e3000526e30, 0x526f30005e4f3000564f30005e2f30, 0x565030005a303000568f30005a6f30, 0x569030005a703000527030005e5030, 0x5a6a38005dea38005d6a3800556a38, 0x5e2b38005a2b3800560b3800460b38, 0x5a2c380045ac38005a6b38005e4b38, 0x45ed38005a6c38005e4c38005e2c38, 0x5e4d3800564d38005e2d38005a2d38, 0x564e38005e2e38005a2e38005a6d38, 0x5e4f38005e2f38005a2f38005e4e38, 0x527038005e5038005e3038005a3038, 0x59ea4000596a40004d6a40005a7038, 0x526a40005e4a4000564a40005dea40, 0x5a0b40004a0b4000460b40005a6a40, 0x5e4b4000564b40005e2b40005a2b40, 0x49ac400045ac40005a6b4000526b40, 0x564c40005e2c40005a2c40004a0c40, 0x5a2d40005a6c4000526c40005e4c40, 0x526d40005e4d4000564d40005e2d40, 0x5e2e40005a2e400045ee40005a6d40, 0x5a2f40005a6e40005e4e4000564e40, 0x5a6f40005e4f4000564f40005e2f40, 0x5e504000565040005e3040005a3040, 0x526a48005e4a4800516a48005a7040, 0x5e2b48005a2b4800460b48005a6a48, 0x5a6b4800526b48005e4b4800564b48, 0x5e4c4800564c48005e2c48005a2c48, 0x5e4d48005e2d48005a2d48005a6c48, 0x5e2e48005a2e48005a6d4800526d48, 0x5a6e4800526e48005e4e4800564e48, 0x5e4f4800564f48005e2f48005a2f48, 0x5e3048005a3048005a6f4800526f48, 0x5e4b5000564b50005e2b50005a7048, 0x564f5000568b50005a6b5000526b50, 0x568f50005a6f5000526f50005e4f50, 0x5e505800565058005e3058005a3058, 0x5a2d6000569058005a705800527058, 0x526d60005e4d6000564d60005e2d60, 0x5e3060005a306000568d60005a6d60, 0x5a706000527060005e506000565060, 0x564f68005e2f68005a2f6800569060, 0x568f68005a6f6800526f68005e4f68, 0x5e4f7000564f70005e2f70005a2f70, 0x5a307000568f70005a6f7000526f70, 0x527070005e507000565070005e3070, 0x99062010890620100569070005a7070, 0x89462010b9062010b1062010a106201, 0x94462010b9462010b14620109146201, 0x91882010ac462010a44620109c46201, 0xb1882010a9882010a18820109988201, 0xb5082010bcc82010b4882010b988201, 0xb50a2010bcca2010b48a2010bd88201, 0xbd8a2010bd4a2010b54a2010bd0a201, 0xac4c2010a44c20109c4c2010944c201, 0xbda82010ace22010a4a220109ca2201, 0xb5083010bcc83010b4883010bdaa201, 0x99ca301091ca3010bd883010b548301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b50a3010bcca3010b48a301, 0x944e3010bd8a3010bd4a3010b54a301, 0xb48e3010ac4e3010a44e30109c4e301, 0xb54e3010bd0e3010b50e3010bcce301, 0xace23010a4a230109ca23010bd4e301, 0x9a0c4010920c4010bdaa3010bda8301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb54c4010bccc4010b48c40109c8c401, 0xbcd04010b49040109c904010bd8c401, 0xbd504010b5504010bd104010b510401, 0xbda84010bd664010b5244010bd90401, 0xa24e50109a4e5010924e5010bdaa401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010acce5010b48e5010a48e501, 0xbd8e5010bd4e5010b54e5010bd0e501, 0xacd25010b4925010a49250109c92501, 0xb5525010bd125010b5125010bcd2501, 0xbd665010b5245010bd925010bd52501, 0x925060108a506010bdaa5010bda8501, 0xba506010aa506010a25060109a50601, 0xac506010a45060109c5060109450601, 0x9c52601094526010bd5060109c90601, 0xbcd260109c926010ac526010a452601, 0xbd526010b5526010bd126010b512601, 0xb5246010ace26010a4a260109ca2601, 0x8a507010bdaa6010bda86010bd66601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xa49070109c907010ac507010a450701, 0xb5107010bcd07010acd07010b490701, 0xa4527010bd507010b5507010bd10701, 0xb5527010acd27010a49270109c92701, 0xb5247010ace27010a4a270109ca2701, 0x94528010bdaa7010bda87010bd66701, 0x9c928010ac528010a45280109c52801, 0xbcd28010acd28010b4928010a492801, 0xbd528010b5528010bd128010b512801, 0xb5248010ace28010a4a280109ca2801, 0x9ca29010bdaa8010bda88010bd66801, 0xbd669010b5249010ace29010a4a2901, 0x6a88311062883110bdaa9010bda8901, 0x6ac8311062c83110828831107288311, 0x7b083110730831107ac8311072c8311, 0x628a311083c83110834831107348311, 0x62ca3110828a3110728a31106a8a311, 0x730a31107aca311072ca31106aca311, 0x83ca3110834a3110734a31107b0a311, 0x83543110735431108b1431107314311, 0x731631108c1431108b9431108b54311, 0x8b563110735631108b1631107b16311, 0x8c1e31108bd831108bd631108b96311, 0x828c4110728c41106a8c4110628c411, 0x7acc411072cc41106acc411062cc411, 0x734c41107b0c4110730c41109acc411, 0x931441107314411083cc4110834c411, 0x8354411073544110bb144110b314411, 0xb394411093944110bb5441109354411, 0x73164110bc144110b41441109414411, 0x73564110bb164110b31641107b16411, 0x9bd6411093d64110b3964110b356411, 0xbb984110b3984110bcd64110b3d6411, 0x9b9a4110bbd84110b3d841109bd8411, 0xbc1a4110b41a4110bb9a4110b39a411, 0xbc1e4110b41e41109c1e4110941e411, 0xb31451109314511073145110bce0411, 0x935451108354511073545110bb14511, 0xb41451109414511093945110a354511, 0x73565110b31651107b1651107316511, 0x9b965110bb565110b35651109b56511, 0xbbd65110b3d6511093d65110ab96511, 0xbbd85110b3d851109bd85110bb98511, 0xb41a51109c1a5110b39a5110bd18511, 0xac1e51109c1e5110941e5110bc1a511, 0x73146110b5605110bc1e5110b41e511, 0x8b54611083546110735461108b14611, 0x73166110ac1461108c1461108b94611, 0x8b966110735661108b1661107b16611, 0x93d861108bd8611093d661108bd6611, 0x941e61108c1e6110bc1a6110a3d8611, 0x73544190bb144190b31441907314419, 0xb3944190bb544190935441908354419, 0x7b16419073164190bc1441909414419, 0x73564190bb164190b31641909b16419, 0x93984190b3d641909bd64190bb56419, 0x93d84190bb984190b39841909b98419, 0x9b9a4190bbd84190b3d841909bd8419, 0xb41a4190ac1a4190bb9a4190b39a419, 0xb41e4190ac1e4190941e4190bc1a419, 0x62ce5190828e5190628e5190bc1e419, 0x7b0e5190730e51907ace51906ace519, 0x83ce5190834e5190734e5190b30e519, 0xb41451908354519073545190b314519, 0x73565190b31651907b1651907316519, 0xa3d651909bd65190b3965190bb56519, 0xb3d85190b3985190a3985190b3d6519, 0xbb9a5190b39a5190b5185190bbd8519, 0x941e5190bd5a5190bc1a5190b41a519, 0x73547190b55e5190bc1e5190ac1e519, 0x8b947190ab547190935471908354719, 0x8b967190735671907b167190ac14719, 0x93d871909b987190a3d67190a396719, 0x941e71909b9a7190abd87190a3d8719, 0x729062106a90621062906210ac1e719, 0x72d062106ad0621062d062108290621, 0x735062107b106210731062107ad0621, 0xb31462107314621083d062108350621, 0x9414621093946210935462107354621, 0x735662109b1662107b1662107316621, 0xb3d862109bd66210b39662109b96621, 0x9c1e6210bc1a62109b9a6210bbd8621, 0x73548210bb148210b3148210bc1e621, 0xbc148210b3948210b35482108354821, 0x735682109b1682107b1682107316821, 0x9b9882109bd68210b3968210bb56821, 0x9b9a8210bbd882109bd88210bb98821, 0x9c1e8210bc1a8210b41a8210bb9a821, 0x6ad2729062d27290bc1e8210b41e821, 0x73527290731272907ad2729072d2729, 0x731672909414729083d272908352729, 0xa35672909b56729073567290a316729, 0xacd67290abd67290bb567290ab56729, 0x73549290941e7290941a7290abd8729, 0xa31692907b169290731692909414929, 0xbc1e9290a3d69290ab5692907356929, 0x82928310729283106a9283106292831, 0x7ad2831072d283106ad2831062d2831, 0x8b14831073148310835283107312831, 0xab5483108354831073548310ab14831, 0x73168310ac1483108c148310ab94831, 0x73568310ab1683108b1683107b16831, 0x8bd683109b9683108b9683108b56831, 0x8c1e8310ac1a83108bd88310ab98831, 0x731693109394931073549310b314931, 0x9bd6931093d693109b9693109b16931, 0x6a928390629283909c569310b3d6931, 0x7ad2839062d28390829283907292839, 0x8354839073548390731483907b12839, 0x73568390a31683907b1683907316839, 0xb3d68390abd68390a3d68390ab56839, 0xb41a8390b39a8390abd88390b516839, 0x9314939073149390acde8390bc1a839, 0x7b16939073169390939493908354939, 0x7316941083549410ac1a9390a316939, 0xa356941073569410ab169410a316941, 0x3a1020a3d69410a3969410ab56941, 0x621020005a1020005210200042102, 0x5b90200053902000439020006a102, 0x659020006d1020006510200064102, 0x421820003a1820006e1020006d902, 0x6a182000621820005a18200052182, 0x5b18200053182000431820003b182, 0x53982000439820006b18200063182, 0x6d18200065182000641820005b982, 0x53a0200043a020006d98200065982, 0x6d20200065202000642020005ba02, 0x43b020006e2020006da0200065a02, 0x65302000643020005bb0200053b02, 0x6e3020006db0200065b020006d302, 0x6e50200065402000543820004c382, 0x5210a0004a10a0004210a0006e582, 0x3a90a0006a10a0006210a0005a10a, 0x5a90a0005290a0004a90a0004290a, 0x4b90a0004390a0006a90a0006290a, 0x5410a0004c10a0005b90a0005390a, 0x6510a0006c90a0005c90a0006410a, 0x6e10a0006d90a0006590a0006d10a, 0x5a18a0005218a0004a18a0004218a, 0x4b98a0004398a0006a18a0006218a, 0x5418a0004c18a0005b98a0005398a, 0x6518a0006c98a0005c98a0006418a, 0x6e18a0006d98a0006598a0006d18a, 0x5ba0a00053a0a0004ba0a00043a0a, 0x5ca0a0006420a0005420a0004c20a, 0x65a0a0006d20a0006520a0006ca0a, 0x4ba8a00043a8a0006e20a0006da0a, 0x5428a0004c28a0005ba8a00053a8a, 0x6528a0006ca8a0005ca8a0006428a, 0x6e28a0006da8a00065a8a0006d28a, 0x6540a0005cb8a0005438a0004c38a, 0x4c2120006e58a0006e50a0006dc8a, 0x652120006ca120005ca1200064212, 0x6e2120006da1200065a120006d212, 0x5ba9200053a920004ba9200043a92, 0x5ca9200064292000542920004c292, 0x65a920006d292000652920006ca92, 0x543920004c3920006e2920006da92, 0x6e5120006dc92000654120005cb92, 0x5ca1a0006421a0004c21a0006e592, 0x65a1a0006d21a0006521a0006ca1a, 0x5431a0004c31a0006e21a0006da1a, 0x6531a0006cb1a0005cb1a0006431a, 0x6e31a0006db1a00065b1a0006d31a, 0x6541a0005cb9a0005439a0004c39a, 0x4c3a20006e59a0006e51a0006dc9a, 0x6dca2000654220005cba2000543a2, 0x4bb2a00043b2a0006e5a20006e522, 0x5432a0004c32a0005bb2a00053b2a, 0x6532a0006cb2a0005cb2a0006432a, 0x6e32a0006db2a00065b2a0006d32a, 0x6542a0005cbaa000543aa0004c3aa, 0x4c3b20006e5aa0006e52a0006dcaa, 0x6dcb2000654320005cbb2000543b2, 0x124000001140006e5b20006e532, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x8ac00000894000001d4000001cc, 0x8dc000008cc000008bc000008b4, 0x91400000904000008f4000008e4, 0x944000009340000092c0000091c, 0xaec00000adc00000acc00000ab4, 0xb1c00000b1400000b0400000af4, 0xf0c00000ef400000b3400000b2c, 0xf3400000f2c00000f1c00000f14, 0xf8400000f7400000f6400000f4c, 0xff400000fa400000f9c00000f8c, 0x102c000010240000101c00001004, 0x10540000104c0000104400001034, 0x107c00001074000010640000105c, 0x10b4000010a40000108c00001084, 0x10dc000010d4000010c4000010bc, 0x11240000111c00001114000010e4, 0x115c00001154000011440000112c, 0x1184000011740000116c00001164, 0x11ac0000119c000011940000118c, 0x11f4000011ec000011cc000011bc, 0x12340000122c0000122400001214, 0x125c000012540000124c0000123c, 0x128c0000127c000012740000126c, 0x12d4000012c4000012b40000129c, 0x13440000133c0000132c00001324, 0x13640000135c000013540000134c, 0x13840000137c000013740000136c, 0x144c000014440000139c0000138c, 0x146c000014640000145c00001454, 0x149c00001494000014840000147c, 0x1554000014c4000014b4000014ac, 0x15740000156c000015640000155c, 0x1654000015a4000015940000157c, 0x18940000188c0000188400001874, 0x18bc000018ac000018a40000189c, 0x19ac00001994000018d4000018c4, 0x1aac00001aa4000019cc000019bc, 0x1acc00001ac400001abc00001ab4, 0x1bb400001af400001ae400001adc, 0x1bd400001bcc00001bc400001bbc, 0x1cc400001c0400001bf400001bdc, 0x1ce400001cdc00001cd400001ccc, 0x1d0400001cfc00001cf400001cec, 0x1d4400001d3c00001d2c00001d1c, 0x1df400001de400001ddc00001dd4, 0x1edc00001ed400001e0c00001e04, 0x1efc00001ef400001eec00001ee4, 0x1f1c00001f1400001f0c00001f04, 0x1f5c00001f4c00001f3c00001f24, 0x20140000200400001ff400001f64, 0x15e0000202c0000201c]
private def sub_c_0_0 : List Nat := [0x64d64c00064b72364c64c00064b7232f42f400064b7232ef2ef00072364b2f872400072364b64b00072333371000072333270f0005ea5e96b96dc0005992bd6b90006b96dc5995990002ba68268168000070f2ba7102ba00068070f7122ba2ba, 0x7236556576597292f865a7290007283ab0d90dd3bd7290000cd0d13b672800064f7257263537270002ef1557260002ef1407250002f42ef13064f00064c65165364e00064c65064d0002ef2f464c64f64c0002ef2f464c64e64c00064b72364c, 0x1e3a31fd1fe38237d0ba04a37f3880002ef64c15472f0dc7306506523886546553880002f42ef12f13f31f7300003be3bc0d972f00072332872e0003790dd3be0db04872c72d00072364b2f972c00064b30f72b00064d64e72772972a00064b, 0x72f2fa04904830a3bd38b01a0d90362fc36f0ba73200072364b2f42ef2fa3331301403533201550da3bd3bc04814000064c72364b2fa33365032a01c3a301e3100ba1ff3827310002f42ef64c72364b2fa33312f2f931338835213f65032a30e, 0x13f14035215472f0481593bd34b0d97326516536553ab3aa0cd0343b538800064b7233332fa72f0483bd0d937937a0ba73235a38c1ad0cd36733713173200064b7233332fa72f0483bd0d937a3793521ff31d3a41ad73214173200064b723333, 0x38a7320000be0ba38265400038872965164e65265337a0be0ba3826520000d90dd3bd6530002f47232ef64b2f833238872912f73013f3520dc3be3bc0dd04664e3793100be65200064c6506526546510002f464b7232ef64c12f3332fa388731, 0x13314400064c64b65031038337f01a1fe3a373400064c64b6500dd3c13bf0460473133103150be01d3823a31fb7330007320d90dd3bf73200064c72364b65065438331035236f37f0cd0d11fe3b83a13293a30bc0bd01a30f36e2f6311048035, 0x1fe0bd0db38a3362f60353ba3b80ce33900064c72364b32b6502fb33401e30f0bc1ff38332800064b7232f832801a1550002f464c64b7232ef12f38865215435213f6507322f83287333643c21557340be3821fb1a93a338c3671440d134b339, 0x3783790bc34b00064c72364b2ef1442fb33465032b1553283a201a31230d1fb3830bc33904a39c1543c13bf37d0da0bd3363390002f464b64c7232ef1443346503283a232b2fb01a30d1fb3830bc31231115512f37a36f15403635237f36e, 0x64b1442fb12f3392fa34b13f3521543347300dc3be3bc04631104a3aa3a937d38800064b7230cf0342fa37d00064b7232fb32b32a01e34b0002f47232ef64b1442fb33412f33973013f3521540dc3be3bc04631204a34b64e6553aa3a90cf339, 0x31138865564e37837939c38b01c34f38a1ab0d03693ba1ba13f0002ef64b7232f41443343392fa34b73012f13f3520dc15438865564e3780bd2fb3be04a3793bc04630d31137d0363b938a1ba01c36a36935c3a41ad1fc38739c0002f42ef723, 0x38800070f71072a3390be0bc38333900071072a70f64f72b38272d72772672e3531421fc14438637e0bd31604837c33900072364b2f930e0bd31600013f3161440007232ef64b2f412f1443342fb3392fa34b73013f3521540dc3be3bc04a046, 0x3346500002f32f764f64c0003aa64c3aa0002f42ef66b64c0003aa64c3aa00064c65065266c66d64c00067167066d00072366f66c00072366e65200064b6726500002f466d64c0002f466c3aa00038832b15539c00072332b32b00072364b2fb, 0x1ab01c72b73200072c70f65067272a65438373000067067114034b67200073114067100072364b2fa67000064f72532066f00064f64d66d1f972535c66e0002f41a766d00065266b13366c00013f34c66b00013f34d65200013f300300000723, 0x13f34334300064b31373700064c32001b38904764d72e38f7360d90463887360003c00dc3273353367336543b873573600073436f0d103667073500064b3107340002f41b973300065070f72c3220d93653c004930066c66e66f7303a13a2, 0x3b90cf3353bb0d073e0000320cd38873d00031a73b0dc0d03b073c00013f34973b00013f31a31a00064c32001b3890473c136373273666f65266b66c36536804615613273734373873a73600013f73973a0000350d02f2739000344342033738, 0x66274700064b6607460002f465e74500072365c74400064b65b74300064d7411fa3207420002f41a874100033c30103374000066b65236a36913373f00064c73603332001b3c13633b273e65070f3220cd1bd3b973e00064c03373c66f72e73d, 0x73d38870f7103390db0d173f74073b36d7337420bc37366800064c32001b73603373e0473bd3bf39e34e66872666b73f31a74073b73374274374474574674774866466566770f0dc0d039d34414366700064b30d6646640002f4663748000723, 0x3366873673d3bb74965072c3220351be30073f66e67274a0dd36f66800067273a65070f65474a0000d073a31a32733533672a73373e74900064b30e3130bc37330f0cf0363b773e00070f71072e0cf66f3ba31a0d073600064c0336673b9032, 0x7500001fe74e64d1f974f00070f6503833810ba74e00072332932900070f65072c67272a65465337a74d00013f33b33b00064c0470db7103350dc74b3c20d974c0003886500460473c03c20dc74b0000463880d90dd71074900066764c32001b, 0x33b64f74d72772632935374f75039534314275000074d72664f72c6726507500dd36333b72732974f35373072a70f0cd3bb0ce64c3220331ab75175237e01c1fc3a475000064b30d75200064b31275100070f65072c67272a65473536f3b80cd, 0x6636647550bb31133c6650ce6666650007232f464b65b36b65c65e6606626636640bb33c0ce6663b53b66650343127550002ef2f412f1301ba1b93497540002f41ba75300070f65065266b35813339a3670cd131343358000145133358358000, 0x64b72375433233373e2f836b65b65c65e66066266366412f13075537d3b63730331bc0bc30130531b3831fc1fb3a73a501d7550007233333b73b53726661bc75500064b7232f53320320bc2fb3730d16660007232f464b36b65b65c65e660662, 0x66565c33233365e73e6606626636641aa36731b66637d3730bc3830be1fb1ad31e65b0007233333b73b53726666660002ef64b2f472375412f13065b36b65c65e66066266366466533233373e75533c3491aa7393b73b53726667390002ef2f4, 0x3860bb6620003c13bf0da66000033b66d70f6500cd3bb0ce64c3220337547523740ba65e00072c70f65065266b73b35836a35a7531453983a41413430cd65c3b775103435800075364f74003374165b2f365c0002ef64b7232f473965b13036b, 0x6706600dd3c20da75875973b3ae0ce3ae00065266b1583440ce3893b534214175373335136913375900067075772a0be37a72675800075172b75675700064d64e66e72766375565a7560006556576597550003866627411fa320663000384, 0x7593880da3bc3ac7260ce75a33c0bb75264d1fa75b0003ae38a01d7593883b53b73a90ce75a3b075172601c03666533c3a63911fa3a90000320ce3bb3b903575a0007583ac0ce0cd3b97590000da0d93c07580000496600486700db3ae6503ae, 0x1a3a430400013f3043040000ce0cd3b975c00036d7590bd65075b00013f2f22f20003ae36d75938a65001d3a96700bc72b6620bd66d31f3ae0003a93ae38a01d75938865036d01c3a675b3b03c075304a3613501ab6620bd1ac31f3a90003ae, 0x30075b75d0481ac66d31c73901c3683a435038b1bf3b73b97330ce34739a34314175e00013f34734700030075131475d1ac66d31c72b1fd3a43a601b75d00031475130830465264f75735c1ab01b3a431c1fd75d00030830475113330a35a145, 0x7620006503ae75d75e30c76101c32976272565266b76014501b3963930cd75e00035c3970ce7533b576200030c3a43a601b30276014265276100030230613130a35a01e1413a476000013f30230200075f30c64f30c00013f30575f0003ae2f2, 0x65075c75e3750bb0ba38537500065075c3b53ae2f230075b75e1fe32931c1f91ac30c39376376464f75339733c01b0bb75275e00036a3691bf1ab36e72b0487640003b975336a3691ab72b7620480ba37933a72713366b7630003823841f9, 0x3b503435800065070f72865437465e00075033b35866d65e74e1ac35800033b65066d65e3b839534375b73475e34739a14165e0000d103667075e00072c70f6506540ba6703710347543ae32275b0003ae2f230075b3750dc6600480db6703ae, 0x66873200072c65e3b63b567003466800064c32001b6676683890477493c03c274c7323583227503693b51be66700065070f3580d97333c236973275000072c70f33b75066b73b35874f31c3291f974e1ac73f75365e6656703171323671bc3b8, 0x76600067071033b6627333b638f03672538c66c76476500064b7232fa31d1451ff01e2ff76400073f31f7253a13a21fe1fd6627630003ae73a37d3b83ba0ce75b00013f31875000072c04804930073273f7257303a175d1fe74c00035873366d, 0x7100dc0db14436314266c7650003533653c03c274c36366c72564d3a13a272e7631fd1ad38374c00038237e0bb76300074c0db0dc71075075b1587372fd76376566d7667253a138f1fe73339574c00067071065266c66531d7331453b838c036, 0x65266b66c15630b36834313276773876800036836a1be7670003536673653c03c274c01b76576776866b75f15804930374c0001427253371fc3801fb0ba32b7680003653c03c274c76535336366c14272533764d1fc7633801ad76700035370f, 0x38935336c1fc3633ad37e1331bf1ad33a1bf00035338936c1fc30172564d14234376a3ac36137c1be36930c1ab03572b73704a30c00034334a15876934204803531476a00072c7370db04a67076900013f34a34a0000467493883630d9339, 0x66c1563093437687333b530c0000340353b876800036c3bd3ad72665273f66c30135e0bb13170f7103430cf7333b574c0001bf30b04638936c3bd01a72635b3011fc30c00035374c76838936c01b1fc30114234a34330c1bf36a7677333b51bf, 0x66b73f76c36835b1451413501321bd73830c00066b65238901b3ad66c35035e1451313a534314373373876a76b66566d76c00034133e0bb76b00013f33e33e00013f34134100070f7100cf76a0001bf66730c74c0da04638873731533965273f, 0x3893a801a65535b38c3a73a564e03637a7493b81fe7336623691ad76900064b30e74900064b66966900072366a66a0001bf30c74976d72674d76e3bc67276930c0003bc3bd0db76e00065266b15a76d0001bf66730c0473893bd3ad01b726652, 0x3b536d3af7330bc0d133b38866d03672b76900076f7660db0cf3ac77000036c38966b71075b0bb73734101a66d35176676600070f72c3583757320353007320003b83b673376f0003aa30c1bf66772666a74d3be6690db7257106706720da737, 0x75f66b65238c3b314504935030730313277500073f66d36d7723af1ac72b0d130777377400038865037d0363af77300077077135077200066b6521451fd39f77100066b6521331ab36077000030c1bf66776973f76f7327700da71076a0db, 0x65a74c00030c1bf66773f76f73274c0cf76a7660da73200073f65276930c1bf6673b573334377438914135174c76c74c00073f3b573333b66d66773276f66b76930c1bf0da04771077477577672b3090bc66c3383681327740000d1036388776, 0x320bc3b31b936936a1ad7320002f41b90d03721b90001bf6673533653c03c272530c73d0ce3b430c00076572e30c0006671bf30c76973272674d3bd0da15771034374c36b37937a73336936a1ad1bf00064f64d64e66f72572735376e7550da, 0x74d76600070f71072433938839c73276500064f30c72704676e7320003aa1bf66730c72673266a74d76e66971067273d0ce73738c36f3ab3bb3b901a65576734e64e1a937730c0001bf6677260da15774d3be7103391440db74c3880dc37937a, 0x36731b01a1ad31e2f60002f42ef64b7231303443b933338230f1aa31b1fc3977740d10362fb13000034639914377400072364b3333320cf3ba0d02f63210351aa30e3820bc2f60001bf64f65214101a3377341fb76c00064d74c766769000727, 0x36c0da0d938e3c03c201b0493152fb00003201a36c3370da0463c03c235115934c34d1331313671590001bf64f33c74101b38e39b04736c0bb2f80ba75e73430f00038864c01a01b3312f800064b7233323332f82f61300bc3833810be1aa2fb, 0x7533b53743920d01f933b2fb0001bf64f73b33c74176c2fa7547393b566831a0d02fa0001bf64f33c7412f673b65230f64c75f0bb36c3372fb38238115603538c7372fa2fa00064b7230362fa0bc0d13342fa00072364b3443b91592fb3130cd, 0x1b32a14576c3a664d1f92fa00034166b3a73a51fe74f33f37d0cf14374930f1f932a00072332a30f0001bf2fa7533b576a64f74165b66837131a2f837d1fc0ba2fb2fb0001bf64f72c73701a3a52fb75e3b83b60d07533447742fb0003a739b, 0x6700460363b43710000da04764c34d00074164f3b565b66831a37d32a7493330000bd0d033b32a00064f65234133c7533b538f76a2fb66866537d31a3162fb0001f966d31f3950d072c0350343042fb0001bf64f66b6522fa7533b52fb301341, 0x31000073f66875333c66b65270f6501323671aa38233736c1591310d91453511ba0007232f464b35031d3343320dd0be36f0cd0d13943b61ba75433c3991a81fc31030d15901b2f315900072c70f3ae39739364c01b1fc75238f00037d0cf737, 0x1d04938a76c00072c74f01d3003950002fa3891bf2fb3337537417542f634d64f37172c74e1ba38f39200035803503430075d1fe38f00073f74e31c35872c70f65066875333c38f0351ba3170bb38236c1ab7580da3103081ba0000340483b2, 0x64f2fa3b675333c76f7412f633338e34d33300036c64f66b6523ad3b676f76d75333c3991aa14536735166c3330001bf64f66b2fa3892fb7413337547532f634d3923b93443933b01581433503c13a466c3950dc76c32573775e2fa0002f231f, 0x65215a39277077131d0bc65070f1590be31736f7587280cd36c75333c0bb15900064f65266b15a0481586707510bc65070f3583170be37536f0357280d10cd30075d75439274f1ba74139200066b65274033c3b87537337673691333920001bf, 0x3b676f75333c7412f633338939434d14534635166c3671aa1313372fa0003463b215a3460003331bf64f2fa3b675333c3921fc3330001bf64f2fa3b675333c76f7412f666b65236c33738238134d15638e3b23c001b15915830339200064f66b, 0x2fa75131173f3b076f7330343b53b00003433b835833b65273f1bf66d72431175175275b37d31a0bd38336d0ba0480dc3883bf0361563b33b000064d7417421fa0da3533920007513113a23a101c33300064b3113110001bf64f65266b2fa, 0x4601a39e3930002fa7513113337582fb3b83b639401c39373a7663b033c7532fb0007582fa3337513117240342fb3ae3b066f2fb0002fa3333893117243927520bb66f3b01aa7283b539375435630601d7580002fa75131103476876f306728, 0x1f97537523740ba7710007241be75433b66d7523740ba75e00072436a76733b66d1ac7523830ba75800075131135038b75e0343b93b775336836a13273333833b1ac3b600015a65031e14538b39372431175137d75b0363b93b7326753394000, 0x1c01d3a672800066b6522fb2fa75131103476872876f30213114130a3513b672800039415a7243117513b60d901c1457580cd0363ad3b60003bd3a37273577513113960347583ad75e35a7710353003061f91bc75233c1aa75800072433b73b, 0x1fe36172772537a3a504604a01e01a39e66a0003a33a101a3610007283b02fb2fa3117243b53ae66f3206691423aa34a3023433427267333663690491323612fb0003aa66a3aa0002fb2fa75131164f7283b575475333c7417521fc1aa397306, 0x35376e0da76c00013f31975e00064f6723a90bd65070f6543a90002f23273213a93a900064f36966e66a67275872772636635376c0bd65070f32974f37501c3a43221fc1ab37e3800dd74f00073437a74d04a0bc37975800066e73431131631f, 0xba36175e76c1337503210003a966e66a67273a03575872732901c1fe76166a00064f36936a66e3a93821ab1ad66a6720bc70f3753223a900064f36936a66e74f1a93a972c73731131631f3211fe0ba36175e76c1337503a900064f66f725727, 0x66a0003216723b000064f30c76966775b3752fb3210002fa67265070f76674e74d0dd0ce32938f7263b22fb0002fa3117517283b02fb0347683b876f30073a66e32174e2fa00064f66e36a3693a966a1ad3821a974a72c73731131631f3211fe, 0x36f36e15a74a00072a0be0bc38374f00033632b32a1fb38574a0002fa75103472467236936a72803533b35834566e75b76c1337523203273471fc32a0cd38532b1fb72800013f3453450002fa30030230666e1bb13175233a1a972800076676c, 0x64f67266a74d73072a33372675265e6542fb3537331fc3a938772800067272866730c7692fb75b33938839c04672776e2fb00067272874a73373a65065e72a7280002fa72875103472467233b35834566d75b76c7523201fc74a0cd0ba74f347, 0x77c74130930713277d00072c74972b0bc77c00075876177777a3bb77b00073a77977a0003b93b777877900075373373f77800076f77664c7770002fa0ce7760002fa03376f0002fa73d7610007653b07580003b072874a000358650751724, 0x7840002fa31173703272c77c76974077e77f0330bb7827830002fa3b93117400cf7807817493820bc78200064d1fa78100066b65239b3991457800002fa31173703264c31a7420337493b932a77f0002fa31174067077d77e00066b30377d77d, 0x71078b0003813820bc78a00078572478974113013000073b33c7247107863887340d10be13037373f7331300002fa65c7890007873887897870000d17887107890002fa0cd7880000367867517870002fa0327860007247657847850002fa740, 0x70f64d64e7411fa75573f65666d78e33b78f77a78634433876f0bc30b36e66c0db30935938a01c79000033b30003578f0002fa65878e00071076a3b70320d138865800065865665600072465a78d00038871070f73478a37378b78c0000ba0be, 0x79230703373b78079378179200073373a73e7930001be33b66d1ac74979200074165b7547532f678c00078572470f77a73a78778613073f73378c64d1fa79079176f39777413000066b65230b66c30935901c1453a579100078578d765710724, 0x67367300067078379679700075175813079473379676179600075175865277977a03579579600074e72b3043083951ab31c79500065e77a73a7873723730bc7940007241307377927867791300002fa76a72476574071070f73777f03278c73f, 0x66a67b00067a67b67a00064b67e67b00064b67d67a00067967a67900072367c67a00072367b6790002ef67a6780002f46796770006766776760002f46786770002f46776760006756766750002ef6766760002ef67567500072367467400064b, 0x7637491fd79900064f38867034b67272772531135330c34d04a3bd79800064d64c74266f76f33c72f00064d67b65266b34133c7841f966d67c35273f04967d72f3be3673883b613367e0002fa1bc67d0001f966d30467c000760304304000672, 0x66566c64d3591fa67500074174273f75b37566d78f67400064d64e67365567467567667767867967a67e3923bd3bc67f75131104867300067e31172f78474c67e00031172c74c79974c00031173767064f79830c0d904a3bd72772664d36130f, 0x1ac03373438175f1fb1fc39f3a701d67700067571070f1bf30c74073f66b65238c36f1453503590db1fa3af76a79333b73b39803375f6761fe01d74967600039d34f1fb1ac37b6760001bf30c74073f66b65266773d0ce38c73b3b9145733767, 0x65266c66664d65172e39c7436567447457467477486641fc35914538c0320d17343730be66600030c66c67571070f1bf74073f66b6526760321bb73735e34e0db35d6777331be38a36d6661ac1fa30035901d1453a766600073774033b73b66d, 0x76e66635130c65266b1456773681bf74073f65838b0db39903375f30b03201a6763a439d13201d30339900038b0db73b3991be1fa36d3730bc39900065a7101bf65139c15565630b39103376a0d13b967700067570f71076e65a1bf30c74066b, 0x74239267473f77673731166d7861bf66239b76d39939339200013f3993990001451ff34039900067565a71070f30c73f66b6521bf76e66635136814567739973365633b73b64e1ac03374938338175f1fb3a439e01d0db39d1bf00067570f710, 0x35901c6760002fa73a73b03375f37d74003201a38c39a76d01d36e3a53ba1fc38167400037d0bc73a32a3ba3b871031a0ce3ba00064f72413078973b6660007513997616580007516707837777583bb78479739239900064d67372766b7411fa, 0x67767800078571070f1fa78a7341fc1a931b67700078d72466965172e3aa65667639078e3723731fd3913900006672fb73f67670f3586657336760002fa6672fb74037d73a75b73b71003367438873430b0be66c36e72b38276d0481fc1fb39f, 0x35639a14179d00039266d34179c0000ba72f38574279b00038867f78e73f66d79a00075b72f31a0bd78e0003833810ba72f00067267e67f00038867a72a67e00038873465467a00073776567867900066613033b73f66d39072473b76f30b791, 0x3023637a066c7a100064f67b72833375b1423207a000067b7266693aa79f00078877b75b65231a77a33b73b78e0bd64d79c1f979b73f39a2fc67d14135679e00073767967f65238878875b77b77a31a33b73b0bd79a78e79b67d64d79c1f92fc, 0x74c76e7a37a40007a37263707a300031172c64f6670bb79978a7a300075b79e33677b64f67b7a032033332b2fc1fb1fc3853870bd7a200077b75b65879d79e64f79f67267b7a03207a174f3332fc04a1fc37e79e0003117243c23653c0049048, 0x64f7653b07ab7a47ac00070f72c35874a7a97aa7ab00073f78f66d73a7331be6653227aa0002fa65070f0cd3583b93b77787a90007a67a772c7a80007657a57a70007657a67a600074a7a57a60007a27a47a500031177773764f30c667046799, 0x6526503587a978873178f03567c3027520ba73437436f7333b63061317b200076572470f75f7b076f73a73b7b100076566b72470f2f230075f0bd33836d1580dc3bf3c10477b00007ac7847ae7417af00073f7ad7ae00079c66d13033b7ad000, 0x33c77931a3447417887527b51aa3677b600038866b65213313231e39436001e7b47b50003886500dc04836438b75437d0363b77b400031172473303573a7287b277873f33c3767417b300065078835875265e6547537333763061aa37600066b, 0x72435874a7a903578f3663660007b174a3277b236665e64d1f93660006527b13273047b266d65e3660007337517243117b33ae7b664f67267f67b7287a079f3203273332fc7a13661fc04a0dc37e37c0bc3270007243117b33ae75173377873f, 0x2cc7037be0007157162cd7187bd0002ba5897bc0002ba5737bb0002ba5647ba0005ef5ed7b87b90005992be7b80007af7b67b70003663117247a27ae7ad7b600064f66675b31a79e6587417ad33c7b367d7b53677ad00034133f0bd7b3000311, 0x6ba7c32c17c30002ba7c05ee6fd6b96fc6bb7225e12c37c30006416432c37c20002ba6fc7c10002ba6fe6fc7b87222c22c36407c00005992c32c30005992c22c20006bb5df7220007207212cd7227210005996ba6ba0002ba5887bf000700701, 0x7097090007c25e22c12c22c36407ca0002ba7117c90007c77137c80007127147c70005e96bb7c60007bf7bb7ba7217be7bc5a05bb5cf7c45a15bc2d27c50002bf6ba2bb5ec6fe7c07c12c07c27c32c171f71e7c40002ba71e71e0002ba712711, 0x30766c77530934f01c01d3593a41fc7ce0000db0497753bf0467750002ba5907cd0002d52c75a17cc0006dc6c87cb0002ba6c77ca0007bf7bb7ba7bd7be7bc6ba7c56b92bf6bb7c67c87c97ca2c07c072270a7c500070a5e17092c370a0002ba, 0x73a73b7d40002fa75b73d64c3b90337d30007ac7777d173b7d200077733c39266773f7336657d10007ac78477b0bb77f7d00007377657857ce13077f33b78c73f1ac66d7497cf00070f71076513033b72473b78973f66d78a76f75f786785368, 0x3353237397da00059920920900059926d26d00065266b1627d90007847777d478277f0bb7d800038174e74975b72f7d47d67d700067034b66f66b6527d51aa2f333638874b34e01a1fc3317d60003263241337d50002fa75b64c7d3321033, 0x2ba6b16b10002ba6b06b00002ba6aa6aa0002ba5817e10006836807bb5792e82c52d35a26a90005796a95790002cd6837e00000947de4007df00007607a7517de0004ba3ed0247dd0002fa0240240001ab1333577dc00076d66b6521453937db, 0x6aa6ab6ac6ae6b06b26cb7e37e47ca6b45a52dd2c07c27e50006aa6836806ac7e36ae7ca6b16b26b37e40006c86c97e30007bb57957757d2e86820002ba2d45736832e95a32c66816826810006b27e26b20002ba57f7e20006b06b16b0000, 0x20919465b3f07da21a24436f04676d7db39b7dc1fd39e01b3037dd17516d7e860b7df2802cd6254bb2277e80002d917516d60b7df7e77e80006277e02cd6806a97e17e67e70006aa6ab6ac6ae6b06b257968168262064a6497e52cf2d960b7e6, 0x7ea2dc5a86042bf2c35dd7c17ed7ee0006fe6fd7ed0007bb7ba2c22c47ea7eb7ec0002cc2da6047eb0007e963f2dc7ea00063d63e2c27e90002d973772c3117cf7867d07ac7af7846587777d27d77d83b938265266b7d977f05809473b26d32a, 0x1c73d17f20005991c71c70002ef2f41287f100066b6521947d97ef6706587f070f7b11050570793c47ef0005990570570000ea0e86507f00005990e80e80000560940784007ef0005990560560007ba7be2cc7ec7ee2da7eb6402dc7ec0007e9, 0x7f70007f666a6727f60002fa7f47407f675b73a64c73b0337f60003580357aa7f574174e7f60002f23000bd22823620a3587667a928526d28b51e7f500059920a20a0003ae7d366f7a97f40007b10570797f27f300070f7106667ce0e810573f, 0xe97fb7fc0000570897fa7fb0002ba3e27fa00064b7233e23e20005990e90e900033332b1417f900073b34473a7f800077b75d6507f60002fa0cd7f664d73172f32165467a36f3610dd7f73587a939503538f75d38b01c75d00075b7d332a31a, 0x31138c36f8008017793af3b304980000080073f31172403578f35873b66d78e7523261fb7fd66c35580100073f65272430030266d1417520ba32666c13135580000065231e38c66c1317fe7ff00065276d15635e7fe0001a967d3267fd000115, 0x2fa27d4a30006707516587af78470f7b178a05721f7dd1b00007bb6257ef7f166b17e6521947d90560940787f27f63667b64057f875b79e7527f931a0e97fc1063d17f51b03834a37fd1af8021af00032666c66b6527ff7fe145800802000, 0x2cc7ec60d5f62cd6251af38867979d75d3661af0007bb7ba2d92cc60d2cd62566b7d97ef16d17e7f17f36587f60560781af3661b075b31a0e97fc1067b33d130019619773f1af0001b00560787f27f63667b67f875b7524a331a4ba7b321f1b0, 0x80300036672c70f74a7847a93587aa7417d765003575f78877739903478001b7dd38220905606f2204497f20002ba44944900064b44944900077764f33c7611aa0ba34e73436f0467dd0002ba59a1b00007ba7bb7bc7e87a62d97ca7cb7cc62a, 0x3de80800064b7233de3de00072431136675b0fe0fd33580700064f7657a43b079f67267f67b75b8037a08043537a133334a2fc04a1fc80537e3380bc8060000561610e81750fd06f3c380500059916116100064f66f2fb3338040006707517d4, 0x8110007b63663117247a275b31a80f37332a7873b781000037237337d80f0001611753c380e00080c7f277b7107b10e80fd05707080880d0007f280675131180780b80c00080980a0e971031a75b80b0000e880980a00005606f8088090002ba, 0x35501c81100073f79c7ab75b77a78778881381300031a66b65273f7d57331b93730bc8130003667247a575b31a7b37f87b675279e75167d7538108117940bc03438381235401c01d3988110001fb1fc3318120007233b53723440bc3173320ce, 0x33132f01e8150003667247a575b31a0e966b75105606f80780d8057f881181473f67d3671d51c63d08110005991c61c60001d11c73d08140002f41d11d10003667247a575b31a7b37f87b675279e7518113208133261fc33b66c0bd3837fd354, 0x7a575b31a66b65279d79e7513b631e3601457b48180007b67523667247a575105606f8171aa1fc36735601d3541d51c63d01d500033c77631a75275173f75367d3678160ba6507b57b381700033c77631a3413853740bd788650816000670388, 0x81203473a30634e81415635481901c04835536066c1d500038b81114581900035838b3b101c0dc39f8110003667247a575b31a80775106f05666b0e980e7b37f86527b675279e80d8117d58151d581481866c31d01c67d1fc3541d5000366724, 0x72366166100065f74665f00064b65f65f00065d74565d0002f465d65d0007ac79d77b7106667b17ce0e80fd73f0570701c71d63d080e00080d7517243667b680706f0567a579e75b75265266b31a0e980e7f87b31d53003020bd3833387fd, 0x7603ad1f91bc75233c00800800064f15977235038b1ab34f38f0bc71075b64c31a32f0bd30034101d7413a41fc01b75232f00034f65070f0d935d38f3ac0cd1bc3b938f00065d36b65f0007433747440ba65d66465f74866165d000661747661, 0x7ab7a974e78865f65877703478f03526d22120a78075f01b7dd3821590083b234d3773bf32f29938f0005992992990002a127a51132f00015964f66b65277232f1451fd3a53a334f38a7dc3ba65070f3580d91be03539d35e30830075f01b034, 0x6496ae2d96b06b22ce6cb5b07e46b474300064a6492cb69c0007e16aa6806833ad6ad6616af6b06b22ce6646a26990002ba56a6640002ba56c6610002ba6965796975a46996a069a69e69c3ad0002ba6eb3ac00080d1d57ac7af80e65070f358, 0x7e67e60006887726322bf2c45dd7e60002ba5927720005eb5de6b92c45dd7480001b07ca7cb2d47cd2d62c85655be2eb7470005796a96816207460007e02cd6806a97447450007e67437440006aa5793ac7e16996ab6ec6ed6816ac69c6ef64a, 0x2d400281e0002ba5645790026806886846860020002c22c460081d0007e26cd81c0001b081a7e66f76f481b0002ba6f46f40001b07ca7cb7e680e81a0002ba80e80e0005925902c780e0005796806dc6846866887482bb7e67cd7e60006dc2c7, 0x68368168057e6ac6ae6b16b22cf5a56cb6b47e482000071e7c97217bd2cd7c757e71f2d471668068468662f6888200007c92d681f2d45785792eb71859e7162c87c77160002d42cd57981f0007bb7ba81e2cd81e0007ba7bb7bd7c957e7c7713, 0x6e26c12d76c08230002ba6de8220002c02dc58669300069369169100082081e5796aa68368168057e6ac6ae6b16b22dd2cf6cb7e47e36b46b57ca6b66b76b88216436412c32df5775982e88210002c02dc7e18210005996b86b80008205796aa, 0x7127c76805a47bd6837160002ba69669400071e7c98208217217bd2cd7c757e71f2d47166806447cd6956456846ba6867c66882c968a5ea68c68e68f6926920008236906926946920006ba7c62c95ea6bc5dd69169363f2c28225846e12de, 0x69469769882069b7c971657e2c669f6a16a26a32d66458248252c06936618265866a42d95c45a72e06930007c97123ac6ec2cb7725972c68260002ba5905922c082500063f8218235fb2c28240002ba56b8230006325fc2d98210002ba69a820]
private def sub_c_0_1 : List Nat := [0x8258292d72c06486612d96930005a463f5fc8282c25fb2d92d76488290008228236df2d96482d72c98276bd8280006bd6bb6bd0006076be8270006a16496392c52e82c25a26372d88250002ba5917115957122c66a100069f6a169f0006925a4, 0x6a663f5fc8282c25fb2d963b64a6482e42c52e862d5ec2ec6a782a0002d72c959f6a70005b92c02e36615978265762d95c45a72e06a60006a26a36a46a56a76a66a50006936ba6925a469469769882069b7c971681e2dd2cf6a260860769f2c6, 0x2d12d861782d0007c97166925a469469769882069b6a86a569f2c66ba82a6bb6bc8278292c03ac59d6615978266ec7b82d95a75a082b5b45762e05c82d16172ec60e6086c46bf6c382c0002cb2d92ee5a082b0007c97166925a42c66ba81e5b9, 0x82f00069382c6ba6925a482f82482982a8276bb6bc82a0002c06a63ac5976ec2c782f0002c62d669f6a282e0006a86ba6925a469469769882069b7c971681e6a569f2c682c6a16492c52e86fd5bd5a27c182d5fa8272c32c26bd5e46b982c000, 0x6925a469469769882069b7c971681e6ba69382c82e82a6a164982f2c52e86fd5bd5a27c18306bb6bc8272d86482c76ec3ac2c063f5e62c36930005ec6b96bd5c38272d18300005a46a169469769882069b69f6316a22c263f2c06615972d5, 0x7cd8310006925a46937ca6c86647c971682c2cf57e2c62c864582c0006925a46937ca6c86641b081e57a5742d682a59764882c6316322c482c0006495a42c52e86fd5a27c12d85fa2c22c36395e42e42bf62e5e62e382c0002ea2c72d55a182a, 0x6726523526657520bb33c0ce7533b87677331333697590006521f966d35276004975903576873b0ce3520007103ae67267003576873b0ce83500064b7233eb83400064b07106d3123120006305fa2d783300062c62e2ed8320007ca6c82c62c8, 0x18f30276000064b7233ec35200070f6500fb35872c3750ee11378f03505131576075175967a64d66e35205100005e08706e3e476000070f6500fb11772c2c45fb31283408b0518087f075905100075967266b7590008353006707103ae034731, 0x1176428337f076867a3123de83475108b7680002ba0710563de3de00074272a7607680002fa74034133c7243117606503580cd7783b77aa0351bc30666d7523740ba7600002fa74072433c0ce31a31175109266b6527b311a11f19335248108e, 0x64b7233e33e30008242c45fb8332e38322e46422e62c32d760965070f72c35805176867067209205665266b7607a931716274278f29003529519374e23d24345b4c607c18240405100013f40440400064b45b45b0008242c45fb2d76090fb, 0x35245b1aa08e0e87d53000ba0bd3838390001ca1c973f8380002f41c91c90002f41ca1ca0002d760964f83667266730c75775b38839c04672776e83700033972a67a0ff0e874f3de75775700031175167209205611e0e845b8360002ba3e345b, 0x7c00059931331300064b3eb04f08b31331300072364b3ec3eb0683eb0002fa6522e62c32e38322e465c03366775f75b83508e09311e0e835210911a46414418f18542083a00013f46446400066b65272431175175b09205631a74211a11f752, 0x34412a7100321bb19343511e0e830b46678c1bb0002fa03305e08706e73b42d73a1d33b94350324350002ef2f412a12a0002fa2d760966b65217683382473a7d371011e0e807c0ff3880323b93b77783ec0002e62c345d1093eb31308e07c404, 0x83b0001da43573f8390002f41d94350002f41da1da0002fa6526931b06925a47c971683166457e2cf57a7ca6c857482a59766b16282c8242c45fb83364a6482e38322e46422c37c16fd8382ca5822df5ba2d760981e83983a73b73a3ec7d33b9, 0x11e0e876e83b0ff07c12a14d83c50d29b29c3bf3c276d83b0002a62a73bf3c276d83c0002ef14d14d0002fa6522c37c16fd3882f803201a31208b75b31e38c78c66c76d73f3bf36335e4351c929b2a62ac1311e91d350d14442e1e011a0593dc, 0x2d760966b65217682483e71011e0e80ff07c3eb11a14418f18542007c0002fa73d75b34d0d964c3b403383e0002fa03301b04738e83d0002fa83b71073d75b64c03373b3b973a83b0005a48332c37c16fd8386946978392d760966b652176824, 0x52403100083382a64864a03172475175b09231a74211a11f35208e3003060bd1b90310002fa73a66b82a64a6485a48332c37c16fd2ca2df5ba8242e38322e483a3ec7d33b934431b03228e19318283b83d3884f275f07c03103100083375f08e, 0x2e38322e46425fb8338377600310310002fa6925a47c971669383166457e2cf57a7ca6c857482a64a64882c1b05978242c45fb8332e38322e46422c37c16fd2ca5822df5ba81e65266b1621bb03173b27427d28a83a72475b74275221023421f, 0x7c16fd1bf76e76d83c3bf29b07c1bb3940ff45d3eb10907c0001bf76d71076e65266c36335e2ac1311e91d350d14442e1e011a0593dc1bb00012a14d50d07c0006931b06925a47c971683166457e2cf57a7ca6c857482a59782c8242c464a648, 0x5a46976642cf5742e46422c358283908b3120327c16fd57a7ca6c878c07c04636f38c14501a1553a424b25513c1090a30f64aa0091f03ed00900045d3eb10910900012a13c4fe13c0002ef13c13c00071066b6521766945a469783908b3122c3, 0x6700e305880807c0005990e30e30002fa3117370323b911e0e81090580cf77c78064d1fa1bb00045b8080681090002fa3117371b08242c45fb2d760983371011e00964c6677420332f675473e07c0002fa1b07100e865266b1622c45fb176694, 0x31174964d64e72566f72775535376e65a0da1e00007106700fc0588348080e31bb0002fa82431173708b6641b02c45fb5a48312cf57a7ca6c857482a6482d760931264a8332e38322e46422c37c16fd2ca5822df5ba83807c77f0fc0ce1bb834, 0x81e03173731131208b07c76064f30c6670461bb1e076976e0bc77c72637e04a03100082431173708b6641b02c45fb5a48312cf57a7ca6c857482a6482d760931283307c64f30c6670461bb1e076976e0bc73e7273826510bb65665a07c00064f, 0x66b8398387d54fe1e21f00002f41e21e20002fa0cd72f1f01f00002fa32a0bd3b93b733b0337788361f000064d74266f7601e90006931b06925a47c971683166457e2cf57a7ca6c857482a59782c8242c464a6482e38322e46425fb2d7609833, 0x7ca6c88312cf57457a82a64a6488242c45fb8332e38322e46422c37c16fd2ca5822df5ba0516946971e91f00e811e64c76007c2f67517d30330d073b3dc00005809245b2f600064f83666727d00064c7106703351f081534b24c25b25666f652, 0x1e91f011e0e827d76007c2f831a7680ff11a7243131091e90002fa1b05a48316642cf57a7ca6c857482a64864a8242c45fb8332e38322e46422c37c16fd2ca5822df5ba05127d64c3883dc7240332f80323b97362f80002fa3363881b06645a4, 0x5ba0512d760971072433911e0e80ff65266b76010917616207c31383a11a73b14473a16718f3b928e27327c4e21f00001b06645a47ca6c88312cf57457a82a64a6488242c45fb8332e38322e46422c37c16fd2ca5822df5ba0512d7609694697, 0x6c88312cf57457a82a64a6488242c45fb8332e38322e46422c37c16fd2ca5822df5ba0512d76091f075b0fc11773731131208b8341f00002fa1b06645a47ca6c88312cf57457a82a64a6488242c45fb8332e38322e46422c37c16fd2ca5822df, 0x1f038807c71072439c11e7327608380090090002fa6641b08242c45fb5a48312cf57a7ca6c857482a6482d76093121e964a8332e38322e46422c37c16fd2ca5822df5ba05175b0ce31107c08b7603701bb34d72676e07c0001e91b06645a47ca, 0x57a57482a64a6480092c52e86fd5a27c12d85fa2c22c35fb6425e42e46a762d2ec0090006925a47c971669383166457e2cf57a7ca6c857482a64864a59782c1b081e8242c42e35fb8328332d72e46096422c37c15826fd2df2ca5ba0510311e9, 0x754301f00002ef2f412412400013f46f1f00002fa74006e75f77d0701e900065275f4074211600701448080e907c0001751684680510002ba59a6de2ee2d95a156c2cb2bb6df5ea0310007c97166925a481e6937ca1b06646c882c83157e2cf, 0x5a40097e91b06ba6a17c97162c68285fc63e66b1918236092d764819469469757e8226df2cb0315752e059c2d05c67b85ca8395f92cf6170908260540ef63d1190fd2c381e5a12ea62b2e863c5a95b908f07e1e98080e91f014412415b40705e, 0x7c97162c68286092d76480315752d08226df2cb63e5fc2e05c67b85a95a15f957e2cf6172ea62b58c82681e71072439c0fd1190ef05409073265266b19419105107c06e8341f01e11e273f07c0002f41e11e100065038871072439c732652692, 0x13f41f31300065266b1916480fd1190ef05127d0902f864c42175b2f80002fa73d74006e0338343b93bb08f0cf73a78077c64d1fa2f80003117511f008d83427d00075131106f0716091f000038865000963d7e959c2c36928235a41b06ba6a1, 0xe327d83406e0c90003193111f005780832e00005406e8083190002fa2d764838867009434b66b65219465064c30175b0ee0ce0bb31142173b73d1750513b90b40c927f0d04c33fa31821a7620c900013f31831800031831933032e145318000, 0x2cb5a15f957e2cf5752d06172ea62b2e85b963e5fc2e05c682659c63d65038807c0c97980fd11976c27d32b32801a3a207c0003886502c363c7b85a92d764865266b1941912f867009408f3130c90fe0fc31a0c90003886502c37b85a90c932e, 0x72f65433a36f0dd0d96537267273533630c927d7523330fd0fc1fc32237e1ab0c900072664f6670c97630c900064f7277263613533631fd1ab39e36814213334a0c900081e6925a40097e96a18237c97162c61b06ba8286092d76480318226df, 0xcd0547403c61231e21ca65c73b3b903572c77f0ee1024941230002fa65273f6671e10ce75c10248e73b7671231230002fa64f3390e60c967067273731130c6670d904a0fc0ce75c3bd3197263073633b21bd0c90002fa3390cd64f11b72a67a, 0x7400cd66b64c31a74203372f73b3b932a03531732e16832e00013f41132e0007100e665275931a4661603020578080fe3587a90352f80007100e667065266b19419109408f3cf31310b1233117591f005731a8080fe3587a90351230002fa0e6, 0x7c97162c68286095fc07c0c96522d764866b19419169469757e2cb0315752e059c2d05c67b85ca8392c381e5a12cf6172ea62b2e863c5a95b958c71067011c12373706f08d05f2f832e0fc0ee0ce75c83473b7aa10b1021e21ca4941020002fa, 0x1603020750002fa0e674012364c74267a0540903193cf0f40753e00750002fa7400e666b0fc0ee0ce75c05173b0d012372c75f7aa31974167a1230000d00352f012300013f48010b0002fa6920095f963d63e7e91b08235a46a18226df8266ba, 0x7c97166925a42c60097e98236a11b06ba8286092d764807c10212063d59c2c35f963e8226df8265fc0c965266b19181e0312cb5a157e2cf5752d06172ea62b2e819411b10b63c5b92e05c60e607531175106f08d8340fd0fc3587a9466035, 0x63e5f97c971681e2c657e8282cf6095fc2d76480312cb5755a12d02e06175c62ea7b862b5a92e807c0c965266b19119410212011b10b07570f7240fd0ef0e90511231e93cf83406807500004f08d8081e91e900059904f04f000737303319123, 0x6172d05756242c42da64007c00069d6a069e0750006926947c95a471669769882069b0095f97e98221b06a18236df6ba07569f62f6a382e57e8282cf6096a42d75b96482ea2cb5a10090006925a40097e96a18226df82663d59c2c31b06ba823, 0x1e90006426432e71230005db5bf5e15c52da10b0006802db7bb6832e20c95691020006aa3ad6ad6af6b16b22cf6646a20c900000969269481e7c971269769882069b07569d6a32c657e2db2cf8256a42d78265b96482d92cb5a85a12c02ee2ea, 0x6b959c7b800969281e1e92d96482e92d65782f02cf2f86175a92d02d16241e90002e12da5bd2f80006aa6ab0c92f00006ba7c66b959c7b800969281e5ae6612bb2cb6482e957858c1022cf1e91e90005785bf5c510b2cd5a42da12364358e2c0, 0x81e2e92d65786472f01022e862d62e58f1237b82f81e90006ba00969281e07c7c66b959c7b81e95953192e92d65786472f01022e82f864264332e07c00062d62e2e732e0002ba59131900007c6922d71e96462d92cb5ae1e90002d76ba07c7c6, 0x2d92c75ae4070006446462d92c75ae3ec0006ba7c600981e1e95796453193dc2d66396492c26372d82ca5a92f81e90002db2e23305782bc3dc0005be5a32db2cd5a433000000981e1e957e5956491022e86392c26372d82ca5a21e9000009692, 0x1e971269769882069b07569d6a32c657e2cf6a45ec5c42c52d05985c37b807c00007c6ba00969281e7c65ea1e92d73ec4074112d96482e95782f01022cf6172d06245bb2da2d11236426435a958e7b82c459c1e90005ae6612bb4110002d6648, 0x4215e95ea6b907c0001e907c1b000957e1022cf57a57482a64859763b2d72c463942100081e2d67cd57a2e92cf57841f00007c7ca00969269481e7c97126976986c883182057e69b2db2cf69d82557a5742d782a6481e90000096926947c907c, 0x6b92c459d7b85ee2c86452e92e832e4aa0002da2f82e15777b849400081e69207c6646a23ad0090751e95ab3dc4116ba7c642164963946f5952c26374800002d82ca2f85a946f0002d72d964842100069469869b8201e900007c1b01e941f, 0x56a69657959158f2bf2bb5ea5a56982c069a5fc69b69d6530002ba56c56a5a85ed2c02c46b95f95e52db58f0002ba5be5a381f56c5da4e24e20002ba5ef5ee2bf59a5912bb2d45a55645ab2c06a15fc2c12e15e84e20004aa3192e92e832e4aa, 0x59e5ab5a52e36a163a2c12c36416930002d52ea59e2c758f0002ba5be5a364981f56a69656c4e258f6975ab5ae2bb4e20002ba65356c56a6ba6932bb6bb58f7b859458f0002ba56c56a6a26965a55ab2c06985fc69a6a069b69e6930002ba56c, 0x2c36ad0002ba5ef5ee5a36b92bf59258e5962d456a6ba6bb5a52c15e85e32c36ad0002ba6492d658f6936b92bf59259657c2d460860756a2d26ba61c6bb5b159e5a52d12e35c363a2dd2c36416930002ba64959a59157b5942d456b2d257c2bb, 0x5a36492d65be6936ad2c75a56af6b92bf5e958e6fd6c86fc6c72c15e85e32c36930002ba5a564959a59157b5942d456b5ab2d26a15762c12c05e86412c36af0002ba5ef6495a36ad59a59157b5942d456b2d257c2bb5ab5a56a12c02c163a641, 0x64981f56a6a23ad6966ad71269871169a69b6af6b12c05f969d6a069e69a0005e76436412c35942bf2c25e56b10002ba56a6a23ad2c12db5f96af0002ba5be5a364981f56a6a23ad6ba3305ab2bb6bb5e77b85946b92c45e56ad0002ba5ef5ee, 0x5a36492d64e269369a5be81f6086a059e5a52e35762d22dc57b61c5c46b95c35e32c22df64261c0002ba5a36492d64e269369a5be81f56a6ba6bb7b85965942c76b95d95d75e52e76a00002ba56a6a23ad5be3306af71271169e0002ba5be5a3, 0x56a6a23ad6a05916532c258f5e55922bf6ad0002ba56461c2e85a45772da6a000062c62e2e669a0002ba5a35be2cd57957368361c6806930002c52e85da61c0005a35be6492d681f4e269369a69e61c5e76436412c359658f62c62e2e64e2000, 0x2dc6530002ba4e269356a6a23ad69e5646ad5e36a05ee5da6b92e85916a00002ba6935647b82ca6a06302da2e15776a00002ba4e269356a6a23ad69e6ad2c35ed6a05912c26b95e56ad0004e269369e5e76436416ad6b10002ba69a2c34e25be, 0x6396a059157b2e862d62e32e63b6412ea2de2e560e6ad0002c25e36376b92ca5ee6a00002ba4e269356469e6b16a064232e2e85916532c25e36530002ba4e269369e6a05e82ca6426b16085be5916536466b92c45d72e75d95762c72d25a55c4, 0x5745b96ba6bb2c72ca5ef6530002ba5be5a34e26935646966532cf6ad6b171269761c7112db5916312c263f63d63032e2c12ed5747324e20002e42e362c7320002ba5a35be2cf3303ad57f5bf6a36a46b10002ba5a36532d65be2cf4e2693564, 0x38219d1f548573e0002f419d19d0002ef13613600016218d17f4606b10001121167106ad0005ef5ed2ca6960002ba5915794e22e26312c263f63d6302c42e46eb5926cf6532dd2dc6ce5cb57658658f2c72c156c6ef59e6c76cc6ed6ca653000, 0x7347603ee24f1cf1d80e43350fc0e54920e40007100e90e40994974923861dd0fc7413240e40002f41d81d80002f41cf1cf0007102db48524f2547683354950e41e848624f0002f41e81e80000fc0e54ae76800019d1f54857600000980ba3ee, 0x2ba3e20ea73114065266b18d17f1623ff4970002ba6ad3e20e00ea3e771010349500065266b16218d17f3ff32400008a08675124f0006707102bf2db5c75a62d05a03887376ad1030ed73107805614065266b16218d17f6b146c12413673e, 0x6550360002ba64f38832b3281553a211310d01a3203e33111420933021550002ba2bf2e463d2db5c75a62d05a05647106700e424f05807a32449573e34b3e266f1130e40006500e90e875e75016218d17f3ff73e00024f6ad49549705d311495, 0x5020001e81d250b6570002f41d21d200064d1fa30174074b01b3891550002ef14614600038824f6500e832464f15572566f03635311375172b72665a64e65565765903600064f38865072566f35311372672476e0463be0db36e37903664e3ab, 0x64d3b511333666f2f315574b32033174101a74038903600064d64e65065a75572765218d17f40c12413616714614415550235338e75365c3b53430d03b50007276522db2b22a26575021e736936a1335020002f41e71e70004f650b2541cf502, 0xea72b2fe64d64e6b17296527275020002ba5792db6962bf5ee2ca5c75646886866846806503880e810524f7de0363e205804d75172b2fe64d6b13b565264f72566f72735376e0da03600038824f69657968868668468003605804d75172b2fe, 0x6045646886866846807006fe6fc5a060d57e0e40366ad0ea10750250b73745a65266b6b10360002ba64f6ad50272a72d7263537273820ea2eb07805649749573465422572472e0870801421fc45a3e31443860b845a0007de05849550b000107, 0x49504d45a0bc49772a65266b6b10e400038138322520f23345349700065070f6ad1070ed3e745a0003880be0ea1077342ff64d64e7296b166b64f7257263530e40002ba82a5926962bf5ee2ca5a62d85792e463d2db2eb61f2ce5c72d05a72e0, 0x73773107805614019d65266b20b22916217f3ee0e40007342ff19d1f566b34a18b16717d46c19d00016217f3c41f500064d0ea14066b16218d17f46c12413645a3ee19d1f548519d00064d2093857411fa09a32045a0006ad0ea1070e424f7de, 0x38338564d7411fa32011309a3e22ff0002ba07844d44a64d2273857411fa3533200da0bb11337b3e20480e93bf2f204937b00064b44d44d00020b22944a2ff0002ba38824f71067034b05832473e3e266f11319d0006ad0e47106701030ed50b, 0x6700bc76e15704734a3143090572fd3071323b50002ba0e46503887de19d0bc24f5640ac2ff05d49764d64e49565266b18d17f3b53f81132293363851557413202ff00066f72711375565a4950002ba31175107805672465038824f2ff37b209, 0x2ba82a5926962bf5ee2ca5a62d85792e463d2db2eb61f2ce5c72d05a72e06045646886866846807006fe6fc5a060d57e0360e465038824f7de19d0e81050bc2ff3e205804d75149764d3b565266b6b103600064f3b57253533b500072664f, 0x2c26316402db6882da2c36867035cc6fc6846806fe7007010360002ba4e26535872e42eb6c756459157963d2db68861d6866846806c86c96cb82a0366480360002ba5792e463d2db2eb82a61f2ce5926962bf5ee2ca5a62d803662a5f62ed036, 0x2ba4e20366492eb5915797127110e45642e26312c263d63f2c12c456a59256c2d519d0002ba7be7c36c75875655746c86cf6c96ce6cc0e40002ba5915796535647be0027c36c70366c86cd6c96cb6cc0360002ba6535645915794e25872e4036, 0x2ff0000364e22e92e26492d32e85685a27b85ed5e95dc2c76bb2c22c36ba63e5dd2e42bf5f157457c2dc2ce60419d0002ba4e257959103619d0022e26315a42c263d5dc63f6b92c45ee5ea6eb5927b82c757d59d6ee2cc2c16ef56d2d5036000, 0x4194190001070f10f10000f111646c0f10006ad3390ed50267172a50b65473465300024f3e906105d75150b00073731124f05d3e950200064b7233e93e90002ba2ea82a5895d05ea2bf4950007e92c26402da2c35cc5772e662a5ce2ea2ca648, 0x1690f17106700ed50250b46c73107805608840c3e23ff41905b1616570a738433b0356633382352273f805b00023f66d1f944f31f0993840000a70ba3f823738465923f44b0a700038476209966d31f6590007340a70ba3f838223765700013f, 0x2af04a53274964e6553a83ab0322980002352272095325320005992982980002ef17365300065266b18d17f1693cd40c10506167044f00038824f65011471067034b11306166f65266b18d17f16940c0f10002ba2bf5896ad65365266b18d17f, 0xb3a23a825c25c0007234ac3a800038824f65067007a0f144f6532982af0f100064f71067034b14072566f0fc6622af31666d1f935c2af0002a975e75018d2af00013f4722a900064f38871067034b14072566f7273113530da3bc3bd2a9298, 0x333ab00013f4793a80002ba38824f6500e83e256865325c3a80bc1e00567513b532b32801a3a225c0003886503a872465a39c72776e75504664e3be3790db3a80000fc66266e72b0563162a975e18b18d34a3a80002ba64f66f2f732032b328, 0x5ce5a65c72ed2d056860c5a75f42bf58905b65038824f0f11051140e850b3e225c65266b44f18d17f16907a3a846075116105d7b33ab72b23921d3bc41205306e45905b0000570633144590533bc00075109c0bc3f53380570d00cf31473b3b8, 0xf100065070f0ed18300065216217f0f10f10002ba64d1050e83e246018318c0f10572f23007b366d1f97411fa35c0f100065264d3032fd05341016746266366d0bd1f931f0f10002ba6806832e47e92db6402da5cc62757e2d36486962ca5e9, 0x1fd3a20ea00065266b2f316217f0534613c316f21d0002ef16f16f0002ba7515a65872eb49561f2ce2bf5ea5cf64857e72b2fe75665216217f0f111410a65070f1830fb0ea10711310d3e52f331747d0531703c30f10002bf5ea5cf3e90f1183, 0x2eb49561f57e06507a75105d0f10ea3e91831050e80bc3e221d65266b16217f46018c2fd33805773a0cf31473b3b803323900075174f3b532b32801a3a221d00011410a65070f1830fb0ea1070be11310d3e521d64f72a66f3202f738332901b, 0x2ef18e18e0002ba7f02bf5ea3e205804d7513e92fe06d1830f121d0f10002ba66b5872eb49561f65217f2bf5ea5cf3e91831050e83cd3e218c05875106d0f10bc2fd33805773a0cf31473b3b80332fe0002ba2bf5ea5cf6806835872e47e92db, 0x1f52fe04d0533e50f10002ba18372c70f6507f064f65318e72a3222f74686543832fe3cc12105305d3c375215e0aa34044d20a1210004683cc0533c315e1213401dd1ac36912100013f3403400003d13d512112100006906e3e07510582fe000, 0x65372a3093c73c365472b15e3832272093401ab24331c44b0140124af4a81340120007511130ea2f372b7560ea0002ba7f05a62bf5ea5cf6806835872e47e92db2eb49561f64857e2390f111410a65070f72c1830fb10711310d12165266b2f3, 0x3ed1ad12236a3d30ea1210002f41ec0ea0003117510880140007f02d32d260c2ed56865070f72c1830fb10708808175106d05d0873140570ea64c01265266b30117f1620bb4603c318c16f17433d33e24320a3f001200072c08170f6507f064f, 0x5715734a18b2a911f15e1c61c836815e0003d03d313415e0003c32d31223d01cf13448e3d312c11f2a91570002f41d013400064f7f072465a33908039c72572735376e75515704664e34a1443be37a11f0db3790bc20b1e038108821e21d309, 0xb64621741853c33c60f81570000fc0bb3c316f1743c633d33e0b620a3f00b60000b60b96480b600065364f64c1147f02d32ed5681210fc15e3111e03070800bc75666272b3161ac0582a936915718b34a12100064f2d32ed568088081314309, 0x66b30117f16246018c0b64621741853c33c60f80b60002ba7f02d36806835872e47e92db2eb49561f2d260c5a66482ed5682bf5ea5cf57e0f101210511401406d08712115701200064c2ce65266b75f30117f16246018c30308808105775106d, 0x10d0002ef2cd17316a47d12100073705605730066d30830a1330f10007373880140880870b670f67a72a65266b30174130930b1330b60002d32eb6482ed56801408708831405764c0811077f02d260c1140b665333915e0fc0b600064c2ce652, 0x72a65266b1f50f101200073738872433906e65266b3151f505710d0002ba3881077377f02d32d260c5872eb6482ed5680b610d70f33911465266b3e20560f173472b0be0b60002ba3887f02eb0fb67a72a65266b1620f13e23c311310d16f121, 0x3c316f1261744003d04010590933d41c01c130a0b60002ef2f412612600006906e40040118510d0002ba73731564c0571133e20b60002ba2d36806835872e47e92db2eb49561f2d260c5a66482ed5682bf5cf7f00123887371070b606310d67a, 0x1731c006910d41c31564c3011850bb3370ce0cd73b3b90350b60003ed3ee2142177341c00002ba65258716f17440040115e1730000590933e92f21130e931715e00038809873445a6630991f966d31f1570002ba3ff3880ed0fb7375870b610d, 0x1c80005990960960003ee3ed2142162173831c000006d06940140018515700066b7506710e965010d0002ba6707102d35872eb49561f2d260c2ce6482ed5682bf5ea5cf57e6806833887370ed67173105608807865266b17f1623ff18c0b6157, 0xe90e10996501c067117366b18c0980002ba6702bf5cf0880583ff7105ea58768068316f18618540105d1c01c833d09864d14033f0bb7411fa32009800067038309820f34b1d014023433f09800064b4541d000071009620a209650662671317, 0x31d0190961453ee4b922725f6623a51fe01900056872c0e92a91c018c0962fd0e10002ba67007a2d35872eb4956482ed56810d16217f0980980002ba6702bf5cf0880587102ce2d35872eb4956482ed5685ea6806833ff1570984000932f2300, 0x75e0e50fc1130ed3cc3e907d0960002ba6706806835872e47e92db2eb49561f0b607a0587102d32d260c6482ed5682bf5ea5cf57e09872c3110e906d05d2f23357500e50fc11316217f0e116f1264000803e43ff3d80e00eb18c12c34b3182fd, 0x3ff15718c3177b30f33c316f17440040109305d3000bd33d0aa21f4504482040960002ba6806835872e47e92db0b66702d32eb49561f2d260c6482ed5682bf5ea5cf2e057e01965265318e09667114034b01900067071072c3110e906d05d335, 0x34a65318e18b16740840907d07d0002ba31172c71016217f1f50f33c316f1261744003d00803e23ff11318c3352fd0ab0bd0a633e3ee45309b1953d40980002ba67007a0587102d32d260c2ce2ed5685870883e211333567265266b16217f1f5, 0x2ed5ee5cf5ea5685f62ca2d25a65c760c0127106700b605807a01909672c31106d05d07d65264f0803e211333566f64d7493160ab34044d1d020301200031108708064c3070fc0983d01cf1344270800001c61c73690980006702e47e909866b, 0x8000073731108672c5685a27b85e95ce5a65c705d2d060c5f465307d3e908025c0ed33907d0007100ed2af2980800001146ad71067034b11366f07d0006b92ca5ee0190002ba5872eb4956486966806832e47e92db2ff05b61f2d358962a2bf, 0x34b3180967491f934133e0bb0b60000a63f823522e7624d70bb0960002ba65266b17f73731105d72c5a62d060c1051140e84603e23cd15f16107a3032fd05306e0bc41072b16764d73832a31a1440fc6623cb1f966d1260804890530002ef138, 0x5f460c5ce5e957e73731108605d07d65266b18d17f05371067007a40c1670b60e00e131634133e76b7d605300064d67071015581576b1f93a73a601e0e10006ad0ed3e90e000065273731105d40c16767071072c3350fc1132a93e93cd16f0ed, 0x56857e07d0e911f7b30b63e23022fc1130932348157d53e044d2511d20f31971f14820eb0002ba6507100e97b33e211364c7d673833d32a0b600067034b6507103353180fc1132a93cd16f09638133f0bb07d0005a66806832e47e92db5c72d0, 0x67034b6500887102f233531807d0fc1131f92a93cd33b16f03509633807d00067034b0882d32ed5680eb10d12c2fc33e0b61f93180b600071066b6527410bb7d512c00067034b6503417b31f931810d0002ba67034b65008871066b6522d32ed, 0x46e16776b09605d15e6573840a70b60003022fc0bb33c0ce3433420350960002ba67008871066b6522d32ed56857e65038834b0b616740c05d07d0e911f7b33e21138157d52511fa1d275223421f44d1971f14820f33e047d06916f3f607d000, 0x65218d07817f3cd0a709a1f966d48909a0000e92f208833b34166303509a37b23533809a0002ba0886ad3e20e92f266b65218d07817f3cd6570a738433b34166303509a37b2353380eb0002ba6ad3e266b65218d3cd5e90e00ed2eb6483170e5, 0x2e47e92db2eb49561f66b17f2d36485ce2ed5a62d05f418d60c5685e957e7106700560880783243ff15f16107d6ad7310e03cd3e20b60f30e92a92f23351260800930eb05d09a7520ba0bb38334120a2430a644b07d0002ba0886ad3e20e966b, 0x3140bd3380cf73a73b3b80330b600072466b65224f08808730178c30b3091330b60002d32ed2d05f456864c31a3170e911f10511447d16f0a70140870a70002ba5683cd3e20630570a60a700013f4130a600010710565009a0002ba652680683, 0xce0c14e512c0002ba11365266b17f18d1070ed46c16776b0960eb0e005d05967a64d0f11f966d3e23840ba3377407411fa35c09600008608767a30164d1f966d7411fa35c0eb0002ba66b65218d70f7241051140e80b63cd3e20780572f2300, 0x6480195c709a65266b17f2d35ce2ed2d05f418d60c5686b14601610a70b612c0b60002ba6522eb49561f66b17f18d6480195c75e96960fc1130966503881050e824f3e23cd0560570637512f230031474b05d7b30bd3e40bb33833d36c027167, 0x76b0fc6502d35682eb49564812c0eb06e0993cb0e016f05d05967a0f123f3f01340002d32f22a93a809316f07941c3cd08712c0007510140783cd0a70000e870f6507f06522eb61f66b17f2d36482ed2d05f418d5680a70960960002eb49561f, 0x67a64d0f13fb16f12112c33b33e6630c00cc0b50974bd05900009923f3f012c00065266b18d0e818346c16770f6502d35682eb4956480fc76b12c0eb1340993cd0e075f06305d0590573cb67a16f23f3f00eb0000e870f65266b18d18346c167, 0x2e47e92db2ff49564861f05b6960195ce2ed0535a65c72d05f407d0591141166500590002eb49561f6480195c709a65266b17f2d35ce2ed2d05f418d60c5685e96966806830b60e865070f18346c1670961610a70eb64c31a06e0870e005d059, 0x67a65424f3830e005d7517520563e20e80960bb38720a44d23572d72638037e0dd01200075107867272a75233965438364f66f32065132972901c7263a21421fc30238738009320a2430dd44b37e22709600011411665007d0002eb2d3680683, 0x57d0530002ba19d6806830364e25872eb2e46492d37e92db61d2ff0125fd5ff60a2da2d05cc61b5c72ca0120002ba6806835872eb2e47e92db2ff57e2d349564861f05b6960120195e95ce5a65c72ed2d056860c5f405305967207d25c72a339]
private def sub_c_0_2 : List Nat := [0x2d360a6806836b90195ee5ea7b85680966280590972d405360d2c12d27e95ff6272da0a700060a57e61b2c12d05ff5fd2e60970002eb6482ea2c75d00960006492d457d0532cc2c17e95ff2da05b0002db2cd7e90532c10590005722cc2d3, 0x6830360126ba7c66b95ee5ea7b86bc05905b6be0b564957d2d42cc0a70120006b95c95ee7b82d30190a72d664861b2d52c72d05705a85a72c40b50005c95b560d2d02d26250a70000126ba7c66b90366806835ee7b80595c919d4e205b0a705b, 0xc063d63e2e50b500068968b0c000068d5db68b6890b60007b85b85a92cd2d62c35cc57e2da2c163d0b50002ba01259a6ba7c66806830364e26495942eb2d42e97b86296287155b87142cc7115cc2c12db63d05905b0002e52c3640059000680, 0x2d27b82ca60d5680962d46280970120002ba5ff63d2c36fc5686ff2e82e62ca6280961210002ba7115957142d47150eb0002ba2d359a6ba7c66806836846867be0b56fc59c56e5686ff2c12e82ca5880b66bc0966be6286bf2d06c169068f68e, 0x5a26fc05b6c759a56a6c87e92bf2c72e456c57c5742ce0970006ba2c15f963d2c35e16bb6bc2c76be6482d805b0002ba4e20125645a42e20120002ba6800364e26837be01259a57b6ba7c605b2d30b560a0eb2c15a55ff1212da2e22db6275cc, 0x6ba5940597227b85cc5b82cc0120002d32c55a95cc2da12c0002ba0b57e963d63e5882e56282eb6492d32c55a96fd2c36fc1210002ba2e42c15870eb0002e96492d32c52e85a20b50002ba0127127110364e25642e92e26492c52e85ee5ef6fd, 0x6316422eb2da2c36285772e60970002ba6b95ee6fe7b86fc1210002ba0125aa5732cd4e22d46496392d32c512c6a05a96fd12159a5886fc2c36412c02e75890970002ba4e20360127127110970b55730eb1212db12c6492eb2d45876280e4629, 0x2da2e82ed5cd5db62a2e31380002ba0976806836846860125aa2cd5916886312c25e36416b92c45ea5c95922e02c75cb1340002ba0124e20970b55795917be1215e32c26316422da2e12c35770970002ba0124e25737be0975911215e32c2639, 0x6432c72c35ab5772cf2da62113800062561b2d22ca6095a22d81340002ba0125aa0976806837be2cd1342d464961d6392d36a059a6ba7c61382de62561b2e02ca6436ff2c36fc0970002ba6a059a6ba7c66416372e02ca69661f6275e85a22c7, 0x2ba0975a46805640124e22e96496396a02e859a57b6ba7c61346416372e02ca6965e85bd2da6855816872c02bb0b61340002ba6a059a6ba7c656b5a42de1341382e06231405e87b858b2e72e56101340002c32da5771400005a45aa63b5e7, 0x969281e07c6646ba6a23ad0751e95ab7c64113dc4804946426431382d72d93ec2e932e2e815559c1577b82c05e86352c807c00058c58e2e71570006436426b92c457c58e2e01235bb1550006436424aa6472c85e81347b831959d2c4138, 0x15560800981e57e2f02db2cf6412c46615972d557a6ba7c66bb7221e96a669d82515e00015569207c6080096947c941f6ba7c67126971e92c669d15700069207c82300969481e7c96b95ad5a77126971e92c249469d2c657e2db63763c46f155, 0x1b041f2c257e6422db1570005a659f1402e615500000969281e07c82360815515757e15e2f02db2cf6395a76422da2f82e160f1731855eb2c564a6192ea2d55a107c0002cb2bf59718500069d1e97c65e95eb6ba2bf80e17300069207c8232c2, 0x81e4946431852e957832e2cf2e85b96352e32c058e19d00015700969281e18657857e2e22e96425794941950002f02db49464218600064569d6441e92c95ea18500069281e5792f02e957815e00069207c8276070096945ac5a66bd6976ba155, 0x2f02db81e1574946431952c419d1b01c000069207c8271576ba6bc00915e57e2f02db81e4946431952c42c059c5e17b819d00015769207c82760700981e2d641f6ba6bc15e18519d2e92db57815e00069207c82715760741f6ba6bc2d6195009, 0x969215e57e2f02db81e15749464307c6072cf82757a6ba6bc5b919d59d1957b82e35e119500069207c82715760715e57e2cf57a6ba6bc0092f02db81e49464319559d5975767b82e05ec5d86182cb1950006096072d51c800000969215e57e, 0x6376446172e22e863f6192e02d16228272cc1950000097c96aa5c16ab71371518500063f6412e215e00000959556f2d915700000956907c00081e69200907c60782715715e57e2f02db2cf49463c1c05971c857a1956ba2e86bc185009000, 0x6be2cc6cb6b47e41950002d16176212ec2cc60e6086c46bf6c31c000000960c5691952ec1c019d2e12d863f6192e02d162260e2cc6c46086c36bf1950000095692ec19d2d863c6196352e42d160e1c00006be6015f019d19d0005f35fd2e419d, 0x5c86495ec0095698271c05a21cf2e87e964582f1c00005a95c82da1cf00015e2d86372e27e95a42dc6ec82d2c71c00005ee5ec0095715971575692d960c5a75a02c22ee7bc57615e2e05c81852cc6082d52ce19519500000960c1955bd1c0827, 0x6bc1956493ac56915e1857e16f15762e75d62e86452c76ec6ee6f08275a42e246f6371850000095695715971572c215e59d7b86b96ba5ec6bc1956495ee3ac7c92e05bb5c81852e76f36f21c07152cc6f07135a26ee2e82c76451850005ee185, 0x6491856391c02e27e95dd6312dd2e46ec2e80b560f2c75a282782d1850000097c97bb7ba2db7155dd7131c000059d7b80095715971576b95ee57e7c92c21857bb7ba7bc7157135cf2e763f6412db1850000095715971572c259d7b86b96ba5ec, 0x6ba0095713ac56971e7c957e5971571857c66bb71271f7136ec7207177ba6946971e971971a19571b71c7e971d69f6a22d56456a882b6a55762ce1850002e27e92dd2e45b919500000957159715757e6ba59d3ac5697b86b95ec5ee6bc195, 0x2c86456442d92c956f60c5a75a02c22cc2ee15e5c85762e01380000095691852e97725796ba57159d1957c65a47b82e22f81c02d93191386b95ea1380008235ad6b91c00007725793ac6ec1e969d69f6a22d564562f82b8246a85766a52dc195, 0x1612037377f803365c75f30b73f07005766c1d143d0920783e020400065266b18d17f7de24f3cd2030001e81e773f1ec0000092d92ee56f5a06b91e00001856ba00957159d5697c92e95797721387157c77136807c66847b868668868a68c68d, 0x23900013f47c22e00039c12e13e4a54a448c1db25448b21d0002ef13e13e0002ef2f412e12e0002fa66b2143ff46105719375f7f80332170002fa66b0091617f803365c75f73f0700571d14253e01220923092140002fa65266b18d17f60c460, 0x783e00f10006ba7c90097157c77137c67b86b960c2cc5c809a2d35a72e763a2c263f6411ec65266b18d17f5692e45ec6bc6362ec19d61970f72411e0e82046ad10a3887de24f21721d22e4610fe16115f23930315b05e40c23f00047447e16f, 0x74166d1f97403042540002fa09a66b16121465072c3587a93176ad7aa0ce20333c67a74121400066b16109a00960c56911e0e80f11121133883367de7b377f2042140002147510560923e02040000e811e09a66b65220320473767a7510f1092, 0x7f80331bc7525071fc2140002f41ed1ed0006ba7c90097157c77137c67b86b960c2cc5c866b65217f5ec6bc5a72c22e76362ec19d63f6412db2d361956909a23f2142540e80f14631130f10002fa65265072c3587a96ad7aa03578f20367a64d, 0x25c7b37fa77f05625c0003353170e925c00067071065266b18d17f00956921420338873775b07864c31a3cd0e90874601617b37427347520ba23f0002fa67071066b6520095692e411211334b64c3368157d50e925f2621ed4631617b374277f, 0x25c0c611364c3368157d525f2621ed2981617b377f7427f80331bc7525071fc23f0002fa3ff4dc05601f3112980002fa67071066b6ba7c67b86b95ec25c1613ff05631174004b77f3e90ee25c00071025c0ee75b3e931130305e25c000670336, 0x56965266b17f18d1ec0f171067023f65072c3587a91036ad0920780353cd75f2a90871937593170f100013f41b2a90002fa6707107c90097ba7157c77136ba7c66b95cf65266b18d17f5692e47bb2db7b85ec2c800223f1030c438834b7de24f, 0x24f6677fa0ee04b3e72af0002fa64f6706727987373116ad7de24f30c6670d904a0ee0ce75c3bd3e772605e3633b23071bd23f0007c90097ba7157c77136ba7c66b95cf5a72e72c26362ec62864163f00260c2d363a7bb2cc7b85ec2c86195c8, 0x64f6ba7c66b95cf2ec62823f67e7de24f2af32100d11210f6500e87512f700d0000560923e02f700032175105664f6ba7c67fa0e80de76674d3e733332972600d3532f325d00d0007234b02f30003112af6671132af00072c7373110e87de, 0x7106701030c46503887987de24f65266b18d17f25c0c61132983361614ec7b341878f32a7420ae3833814d622523f0007c90097ba7157c77136ba7c66b95cf5a72e72c26367bb60c2cc7b85ec2c80022d36195c85690f176500d10309a7980f1, 0x38824f7de65065266b18d17f25c75b29864c3367510337d373b0d02980002fa66b65062875b0563367fa3ff0c61614ec7b378f32a7420ae3833814d62252980002fa66b62831141874016177f3ff0ee11304b3e925c0002fa6286ba7c66b95cf, 0x39c7ff14501a31b3a413125e4a53684b81ee2623591ee0002fa6286ba7c66b95cf10738824f7de6500e80020c429819218e76c47f64d32b3283a201a14131175175234a0560a517f18d7fa3f80aa2980002ef1921920002fa6286ba7c66b95cf, 0x3265266b1ec2af0fe1ee23913d26414501a3a44b425010000031e38c4b966c76d2623503a52642640002ef13d13d0002fa3887240327657407ff1ee01a78c65c7363b91ee0002fa76572474031a14478c1ee2af0002fa76566b652388724032, 0x63a2c263f6411ec71070f0e863611e7240095692e42ec2cc6193887de24f20321710a41821d1614611070002fa6ba7c66b95cf2e72c26416362ec6282e463f7ba0022d363a7bb2cc7b85ec2c86195c85bd23f10710065038811e29872476539c, 0x7157c77137c67b86b95ec6bc2c22e76362ec19d2cc2d36195c856970f71072476511e0e865266b17f18d1076ad2034607371612047f802627428a03365c4e44ec30b73f15b78f1440bd66d3833816761a931b10700076565266b18d17f2d32e7, 0x6ad0cd2037371ee3584787a92541611937aa03578f6704601ed2f275f0560920340994003f007344466c31d14501c01338c3a54b776d01736e3ef22f0130002fa73766b75b64c31a0e94601617b37f87420337347520ba1ee0002fa0096ba7c9, 0x7c67b86b95ec2c86bc5cf5717bc1e057c0027bb56960c5a72cc2d32e72c25c861963a63f6416362ce2db2ec62819d0f110010700d65266b1ec17f18d0136503887de24f20325c11321411e0e820446300d0002fa65266b18d17f2e72c26362ec, 0x5e95ea6b91b06807bb7ba0026840b66862040006362c35a963a2d30990002ba6e70730000095711387bc6ba7c97ba7157c77137c61e057c59d7b87bb6b95cf00d2d25c82cc5a91cf2c35dd63f2e700d0001857c90091387ba7157c759d6ba713, 0x41e05e0853e907d0af67031807134b7623f622008500013f46a21d0002fa65266b18d17638865075b3361150e945d0fd6707d581507105f34b08a1ed2562623fb4080571683007b37f80bd7421bc3815061fc1bc0002046402c82c3633217000, 0x1767bb6ba7c97ba7157c77137c61e057c2d258459d0027b80736ea6e96e82c90991852e72172dc6248393886502cc5a92e35cd2c86172df5a26285691bc31173d08b74077f0ee0ce0bb73b3b928526d28b0d04dc4db17b0c321d1681653032fd, 0x7108a3e93cb05e0220c33034e11682390002fa65073b3b90d031174077f65266b18d17638807d0af67031807134b08a7623f617b22036f7493941fa66c39b7641bc00066b6522220711763f617b0002fa13800d7bf6527bc66b18d00957156f, 0x23f16815b7f80330143027fa05708500065266b18d1763886502396700fd0ef46723f00065266b18d17607105f08a4082390002fa65031173d74077f0ee0ce0bb73b3b928b1bc23967077c0cf64d1fa7801bc0002fa31165266b18d176388650, 0x27403328f75101475205f21023b3e952c0ef7537d515b0002fa66b65059d6ba7c90091387ba7157c77137c67b87bb5717bc1e057c00d56f2d20020736ea6e96e82c90991857bf2e72172dc6242cc5a22e35cd6285690851bc75b64c3361150e9, 0x77f0ee0ce0bb11873b3b923f28b0d005e02230316877e78231834b76225c74974173f3071be0850002112354c025c00064b7233ea23f0002fa66b38865075b64c33611515b1682397517d303373a73b15b0002fa33664c66b6526507b37f8742, 0x3a201a31175101405f3e90850002fa3886501387bb0095717bc6ba7c97ba7157c77137c61e057c00d56f2d259d0027b80736ea6e96e82c90991857bf2e72172dc6242cc5a92da2e35cd2c86172df5a262865266b18d08560115b31173d08b740, 0x31175105f0140cd64d73165407d33a3743e90ef0de3583297fa73339505730415b00013859d7ba7c90097157c77130026ba7c67b85717bc1e000d07356f7bb57c2d26ea6e96e82c90991857bf2e72172e362865038808579876c07d0ef32b328, 0x31101415b2646727596523352981150e97fa05730067c0bd72f15b00066b6527513113587a931778f03516823967c7527340ba29800031175105f01407d0ff66a3e965266b0ef17618d3587a93cb78f03507167a1f966d3042640002fa6ba7c6, 0x75d72c73708b29864f30c6670d90ee0ce75c23f3bb76705e0d03071be3691d71cd1bd4930ff67004a3bd3b27260850002fa72c65266b74018d77f0ee0ce75c0bb23f73b05e02228b30316826474173f3071be29800072f38225c2640006ba7c6, 0x72476574071070f73a73777f30303278c03378073f7817931bd0002fa1387bb0095717bc6ba7c97ba7157c77137c61e057c00d56f2d259d0027b80736ea6e96e82c90991857bf2e72172dc6242cc5a92da5a22e35cd2c86176280850cd11715b, 0x3812af1a92fe3681961e64262ff0002ba44d2fe00072b3832372af0002fa76566b65217670f7100ef7247b87ba7bb2cc5a20ff4671681bd33b73b03365c75f30373f05708907966d3e91d705f38372b0be1bd00022823620a44a1d70002fa76a, 0x72474071007d70f1bd3880322ff73a0d077f14478c7ff76714113131b1bd0002fa76572433b73b03365c73f66d2ff3077491ac2ff0002fa33b76572473b65c73f66d03375f70f7100ef07d7b87ba7bb2cc5a20570890796763e91d731b05f383, 0x2ff0323b977903365c33b75f73f66d1d73077491ac00d0007b87ba7bb2cc5a20570890793e91d705f3833813382af72b2222101684cd1d70002fa66b6521763887370ff46716834403365c75f30b08966c3e930905f2ff0002fa76566b65218d, 0x5a22cc0850007bf5cf6b90730002fa59d6ba7c90091387ba7157c77137c67b80027bc7bb1855711e057c00d07356f7bf2d25846ea6e96e82c90992e72172e32dc6285cd6242c82cc6175a208570f71072476507d0ef65266b83974017618d1bd, 0x890f40005713142d53140005695712eb2d959e0972c83140001387c90097ba7157c77136ba7c607300d59d7b80027bc7bb1855715692eb1bd6472d360c5a92c321730400063f6412da2db1d72170006276262d21d70002e72e36341bd0005bd, 0x6f03146ee6472d35a25a92c30f46282ff6412e72e36340f40002db2e463d2ff0002fa76566b6521696b97bf18d00956f17671070f0ef7247c97ba7157c77135692ed07d6332ff4670320f40fd3b946c6010332dd2e475f5b961705d17e3e9303, 0x1d75ca68f2db3186010fd47016718f4670df7b07fb73703208b05d3b940903307177e0320005990df0df0006906913180000c06880c000000d59d6ba7c90091387ba7157c77137c67b80027bc7bb1855713ac5696b957b56f7bf2d25866f157c, 0x64705d2d368d5cd5a90c01bd2c363f0320002fa76566b65272471070f00d1387ba7bb7c90097157c771368068468659d6ba7c67b80027bc1855710f45ec5cf2c818d6472d360c5a25a91762c32172e71bd5dd6346280c01cf2da69507d68e2d2, 0x850737bc07d0320320002fa72476570f03279273a73b65c03378f73f66d67631b65259d13875f7fc14413130b08971000d7ba7bb7c90097157c77136806846866ba7c67b80027bc1855713ac7fb0e80df57b56f7bf3e92d26f157c6f03146ee, 0x8a11777c7697401bc77f6011181bc0007bb7ba6ba7c67b80850730f465018315b0ff32165266b18d1761694670f40002fa0ef75b64c0f47d332103373a73b0f400007375101405f3e90f40007101387bb7ba59d6ba7c90097157c77137c67b8, 0x6242d92c92ce6486365b12c82dc6333140002fa1387bc7c90097ba7157c77136ba7c60735717bb00200d1853045cd2c86472d360c59d7b85a92c32172e76280852ed6330323ac5695dd6b957b2d26f16f06ee0f472c7373110ef08b05d3e923f, 0x7fb33609574f72f2fe38623633700065266b18d1763cb3220002fa72c73731105d78308a3e90ee64c66703364f33c77f3140006ba7c67b85a92c30733140f472c7373110ef0fd05d3e908a77c76965266b18d1761694670f40006b95ca2d257b, 0x8b73336f3e93e543203e04114833a19953472b22003e00062862908833a0006500ff35875101406f32264f76674d73072a33372675265e6542fb3531fc7333873a933900075b0fd7d475101406f32264f66a32064d3337521421fc3020577fc, 0x7157c77137c67b808500d1855cd2c86472ed0022d35a92c363357160c2170320737bc1bc2da1d72db6010f41cf2d22d05ca6173143376503581830cd1170ff33932165266b7407a918d17678f7aa0354671da74175f74e67a65e65405e077236, 0x75f7bb7ba6ba7c67b808528b26d7aa78f65007308874005e7413e974e0c10de0ee18323620a7fa3176ee1d04bc0560412100f48222646e10de00059915c0f40007bb7ba6e26e36e46ef6f02d26f10410002fa1383046287bb7ba59d6ba7c9009, 0xed3880711481673020e17403817d60de00013f40a1480006ba7c607367266b65218d6700887bb7b85a92c32172e77ba0856503587a973178f0350de15b67c5dd1cf74e2da2d223620a5ca2fe18304c3e90de00059904c04c0002fa3587a9035, 0x59d7bc6280320de7370716ba7c607308a31172c7bb65266b74017677f0ee3e905e04b05d3033fe6ee1616f057b6f12d204b0002fa6707bb7ba6ba7c67b808507367208865266b1760de75b31a0e97fc7fa30005604c0bd57b3e92d26f16f06ee, 0x7ba7c97157c771300200d1853045cd2c86472d360c6280327bc57159d3ac03e6700de73731104b64f79830c6670d904a3bd72772664d36130f7637491fd03e0002fa03e6700091387ba7c97157c771300200d1853045cd2c86472d360c5713ac, 0x72c73731111508a07173d08b3357500ce79965274018d1760af3f604b64d7411fa67539b76d14539304b0002fa07d72c1153353117997400bb73d0ce3bb00956974966538273322073f32360166c19a1ab10c32543a1e85dd29804b000009138, 0x78f0350ae20a1d02fe4bc2100560f438257b1482112d206f5dd5866012db0e10002fa74073d0ce75b0da3750bb0af3bb78f7aa28b74174e38220a1590083bf2b00de0e100026d2995130de00070f6500d90da3b40da0002fa07d6702e7009569, 0x711480f40002fa0095711387bc3046287c97ba7157c77136ba7c607303e07d7bb59d7b80855cd03200200d1852c86472d360c5a92c32172ed63304b67266b65217618d6700882e756973d7400e164c31a74203305e11574e3bb3b931726d28b, 0x6285cd0322c86472d32ed60c5a92c321763303e07d04b0e10f42f233583500d0006ba7c607307d67266b6521766700887bb7b85a92c32172e77ba0851156503587a973115b78f03567c5dd1cf0ae30274e7522da2d220a0ba5ca2fe73416704c, 0x5be6830c90c90002ba04b04b0005992bd2be59a59c2c104b0007ba1b06ba2c107c00d2e22c05a45fc0326a182803e0007ba1b02c107c00d6a12e22e92c082403200000957159d7c96ba1851387bb7ba7bc7157c77137c60027b800d073085304, 0x78f2762853927d77342122280ba38220923752844a0291bc0002fa0290290002d52c75ae15c0005931382c75ae15b00064964a2d913800059b59c2bc10c0007b82ca5932c864964a2d71c80f40007ba6942e25be0c92db6970e10006803305a3, 0xfb6ad3221bc00024f1c031275865266b78417618d26470f7101306667b17ce10533b73b73f6670600791ce1de76f66d1ac3d541438109e21f2982bd00064b45229800075877b6500fb6ad32226400038873767979d67f6583587a9784056078, 0x3663117a275b79e3367b339265266b18d79d24f75107805673a77a32733878727c2bd3734e82be30400023520922744a2be0002fa2892bd0002fa27c27c0001c01bc31224f7862bd72c7cf7a47d877778473b3b977f3927d10d07397da66c325, 0x2333f61bc0001c05a40e17ba2e207c2c10f46647b810c64815b15c64457a2e82dd57756862e62d58a61b2ee2d161d6091bc75172431136605679e7a279d75b33665266b31224f17618d3fb1617b339275230433b0bd38321e2333f615b000724, 0x7a279d75b33665266b24f1f00f018d3216096618077d930440406032100036672431175b79e3360f01c079d1f07a266b6527b810c7510561763fb1617b33927521bc3830bd30006030431409f32100039221029831400064b7233e630400021e, 0x10332532366c33d00064b7233e833d0006236210763390001c07f280678479d7d97b856833767071005877b3923fb3ff77f7d716b0bb76b3822212094493370001c07f27b80e80fd1143044640f03370007b856810c1c075172431136605679e, 0x3373427cf7b107033700079d78678410c7d95682c864465877b7773403927d805877f73b3b97d74043ff0bb7d10d006c7f13821ed7da43f1ab34200062177b73733905d33d3400003117377867773bb3b90d07a47847d831a3920ee66533d733, 0x73b3b97d11e836a26465077f7d80d01187397da4a766c36c0000fb6ad32236a0001306667ce33b73f66d1ac3813831bc35c00060960706d3430007ba2c86442e862d62e7b856857710c1c06096615ae7f28062d179d65266b62561105d18d076, 0x2c85931c00f46442e862e62d58a3217ac78456857757a2dd3372ce6252d137938873767979d2643923587a90627d773403578f0ba75f22821238205e45323737a0007ac65266b17618d7ba2e207c2c166434336c3790007862e378435c777392, 0x2c52e959837b0007b87ba5a41c00e12e207c2c16640f415b2c864457a5932e82dd57762e62d58a3217ac78437a24f02938873767979d6583923587a90887d773478f2766110ba22821228538252823737a0005a40e17ba2e207c2c16647b815b, 0x3537a175733375b04a3a41fc33637e38538700700700033332b1fb3a400065266b16217618d3fb39c0006946971e90e169d8312c564a6492ee3860006643ac6613806ec2c580e3840005965932d53800006946971e97ba6646a22c107569f07c, 0x5405876f78966430973f66c66d36878a1ac3832af21e3f600700000764d39267372778439c7510580070000073117617773bb79705839c64f30c7a304604a3bd0070000077617777583bb39c79705800700075175205839c64f79f67267b74a, 0x70713121f06706646077860ac7837777583bb7847973920070000546707f078670f7650fd65266b13016217618d33b73b45d76f78911630973f66c66d39478a72b36f2070ac3ef0ac00000770f72471076565266b13039c17618d33b73b, 0x5c983161f61d2ee0ac0002dc2c05743a60002c263f7ea2c42e75763870006df8222e32e407c2c138438663f5fc2c20075a70ac00000708a75178639976565266b13016217618d33b73b76f78930973f66c66d36872b1ac3832af22220b4c7007, 0x35872c70f3751180ee03575f05e08c3d73750003921fd72b38201c0bb72c77f3a90002f41a73813821ac0bd1fd31c3a80006df8227ba0ac2c107c00d2e22c015e5fc2c20075a70ac0000ac6df8223843865742dd3875a70076095fc3a66252d0, 0x6680470003c164f65266b14572c70f65033c3b23080d93c038c7350490cd0ba3001ba3a80d900064f65266b14574e72c70f65039d38934e0490cd1aa3003963823a82f930800064b7232f931c0490341ab3082f90000473bd2b229c4f6047000, 0x2f278f15938b3a830a1311ea3a92376df82220966b18d8380473753171611ba2e34cb2c02bc00d1ba00066b65263f5fc2c25a71762220d91ba00018d2374c70d900031c32964f1e81ca66b37564c32d31a31701b25f24c1323500470d975365c, 0x5657b82762a058a2872ab32d3892ce5852a628055f32d0002ba38938900058157f2ce38900066157027a2a155c32d0006645f92c13080007ac73779d7a935803575f67938878877765803478001b7ab7843927d77340ba38200831034d34e652, 0x8227ba38873767979d7886587773923587ab7a90567d773403578f0340ba2f275f78038201b00815920923731038b34d3a837734e3bf30a65d1311ba0e17127c92c13083ab2e32e463f5fc5a32c206e5a74492221ba0004cb32d7d93ab000574, 0x66b65279e75104b6df8226946977b87ba6ba2c16bc7c900907c00d3088277127c82c00fe83871715e7182c23a85a780a3a80007d534b8151da1e225624c25b4fe3a80000095723080007b804b0ac79d1ba3661ba0007ac65266b18d78404b6df, 0x5be5a35fc2dd57a2d52d66483e80002ed2ec6383e60003ab6647ba3b52e45fc5743bc2dd3e28312e98247cd03603600013861f2c52d57cd3e20005655742ce3bc0002e20eb3b50007c907c7122e483157457e2dd3ab0003663117247a275b31a, 0x2c53fe0002c02c41b03ea0006646df8226946971e93e82c263f69d2c559363a2d52c75a13e80006646946975a703662e62c3e63e88316483ea61561b3f52ce6096042d02d16263e800057a57482a3f50006642db2dd5fc57a2d53ea0006640e1, 0xf72f60e335207f3fb1874063ce0607f143018700013f4064060005a37ba1e23663117247a265266b1762e40e179d1f03ab75b64c7510563de46b0e313683401807f4861c41ea42a4120000780e811e1052f741000064864a2ca40a0007cd593, 0x7d518712446d46b7f117e0f73db7b37f83921a628f29475375253023b1870002fa2942940002fa28f28f0005a37ba1e23663117247a265266b7b83fe0122d76091767510922ca0e183379d1f004b6df8227d966475b31a0f064c056694697412, 0x77280e2d93a86616ef3e80006ec6ee3a800037a1ba04b6df8226946977b87ba7517243113667a275b79e65266b31a0f03a86643843e83ea5a73fe7cc40a8312d60e10125a32e42e95743a66462dd6276252d70925c910660941007817681534b, 0x4137cf77f6587777d039266511811d05873b38138228035220924222703041852f0300002220711763ed4180002fa03003000079d7867ac77b77a6667b17ce73b73f0791ce1de76f4334130003ea5bc3a67322e462e5d93e68316483e60003ac, 0x7b87ba7cc40a2c82d60e17120125a35b57c92e42e92c15748243e86462dd2dc3e67d92ca2d760903065070f72c3587a91170fb65803505609275f40608c1933eb31711d18700062562704b40a2c85c97ac7d964601278466b65279d78608b05d, 0x2e22d06c16a561769f2ca2e959841b0007b837a37b04b6df8226946971e97ba1ba1876a83fe6ba2c16bc07c00d3088272e22c02bb63f5fc5bc2c22ce5a76a53e669f82d2e95981870002d22ce6243e60001877ac66b37a1ba04b6df822694697, 0x79d7a405675b77b79f67267b0923207a08047a10e811e33334a2fc04a41f1fc37e3380bc4250001611933c641f0002d582a2c71c86615a82d02c03a63f56252dd41c00004b1875bb5a07b837a37b6946971e97ba6a83fe6ba2c16bc07c8276bf, 0x41200041b7b837a37b04b1875a05bb41c40a2c85d72e40127127c92c17ba2e93e80e18243a65742dd5cb6df8226464257d966b2d76092ca69469703065070f72c3587a91170fb65803505609275f40608c1933eb31711d03000064f7657ab658, 0x75b79e79d81564c31a34b7d50f01061e24120f72f60e335201807f1a63ce46d1931361247f848667d1c442a01800066b7f117e3db4267b31a61973924321a60002ba43243200064b44e43200072436631175b65266b1767127c92c146b412124, 0x3845a35b52e42e90365748333a62dd6256272df0300007b804b6947ba37a6df69782237b1875a05bb41b41c40a2c82d60e17120125d77c92e42e92c18243e86468335743a62ca2d74252dd61e60965266b625030751724311366056092410078, 0x77739905839c64f30c66704604a74c3bd7a315b0007b86947ba6973fe4942c107c00d2e92c06458241360000307b815b3fe2c15982ca2c56441240000187b804b03015b40a37b7cc1ba5a05bb41c0300007ba2c80e17160125a47c937b2c12d6, 0x73772c04679974c76e7a31c40007617773b93bb62e62d65266b78416217618d3927971ba7370350560884041c400024f3120583fb1ba00073731131224f15b71076518739c0581a600073778377c79278678d64d64e3b7755656187000737786, 0x7c62e62d5c16992c166457a59358a0f42dd32137a6252ce6093377f224f79d0180005685772d160962d62e1a600738867979d67f0fb6ad65835836665266b7a97d90560357771c417618d28540447102917e4ed37a0007771c464f3b030c667, 0x6fd6806ff1245ad2ce2d26645c13213370007c16fd6806ff1245a47ba3dc1366426435e810c2bc2c459d3210006fd6806ff1245a47ba2da2e15bd1360007be6831240005a25a92e10300007ba04b7b80180301241365a41c00e12e22e149410c, 0x24f7840763ce6587d039234205838138222020944934200079d07605d66b65218d24f7101306660e811433b73f4640bd66d4973ce00062e5d65c169937a6253376097f279d80624f7de65266b32418d17f05841a75165876f13073b37b0007c1, 0x1ed1e825f2623047b37f805a00e39228f75367d75236b42b1fc1c234e3db4860d754003a29d3c03420002ba1e825f2b25074fa2b85796455906442db2c15782e42e26286292ec3db0002fa2742733b93bb73a3ce0007f280666b65218d7d979d, 0x3043420007ba5a42e207c2c11b00186b91c066457a2dd7cd5932e858a37b4945e42c262e2e35e65bd5d60300e13376097f22d12d879d80661163624f65266b7d918d3427517243118071f005675b79e3ce80a8093fb64c31a34b7d58150df175, 0x22801b05e7dd30438231202406206e2097344e923702944a3e80000187ba5a42e207c2c17cd5932e862e58a2e31c01b066457a6b92dd37b4945e65bd5d60300e13426252d16090071a638867979d67f0ed0fb3583667a91c40355f375f06e05e, 0x31224f18d1763fb16115f7b37f839228f7521bc3830bd32a33b4ea77a27c3420002dd7ba5a42e207c2c16642ce6251b00e13e879d24f3793e80007ac66b65217618d78465070f72c3587ab7a91837880fb65877739278f03403505674e78075f, 0x7b37f839228f75221023b09f52541b0002fa0c20c20005a75e41d72da4120007ba5a42e207c2c157a2dd1b06b97cd6640180301c05932e85d65bd62e58a2e337b4945e45e62c23426612ce6252d13e87517243113660567a275b79d65266b31a, 0x17b7107cf6667b17ce1440e873f0570790981de1063d117b00079d7865767ac66b65218d7846587777d039273b3b938138233e26d28520a22852023717b17b0007517243113660567a275b3ce79d65266b31a31208a18d1760e93fb3de1610c2, 0x1837880fb65877739226d78f03428503505674e78075f20a22801b05e5207dd30438206206e2375f344a08843d0007ac57c57679d31217b08a0836706581876667b17ce73f0570790981de0ea42743a00079d05d7ac66b65217657618d408167]
private def sub_c_0_3 : List Nat := [0x7f278865877739278f03403560974e78075f00717620a01b7347dd3822220d94440007ba5a42e207c2c157a2dd1b06b97cd6640180300e11c06613894121d72ce49457657c6252d92d16472e85d632e5e641b7ac78443a65070f72c3587ab7a9, 0x44479d0076094487107cf7b10e80fd05707080844800044479d0076097867ac66b65218d7d97846587777d039205808a73b3b938138226d27f2202094494ba3ef0622353ff61116d2d15c84480007ac7d966b65278465070f72c3587ab7a9, 0x79d8067cf62565266b7d965817f1940587df3420007ba44862e62c6152ce6097f279d80680c78478680d7cf77f7777d039266573b3b938138228726d27f22020923551b4480004487517243113660567a275b79d31a0071f00e9609808807448, 0x1e90326b944e5ee5a75a08312c669d69f3876a50320006fd7c16946971e96b944d5ee2c669d64583344e0002c22c35e444d0000187ba5a41c02e203007c2c11b06647cd57a6b92dd34243d4485bb5d62e12e85e46473ea63a2d96097f280d2d0, 0x3024034050aa06c05a45345021506c0002ef1631630002ee2c764745200016117e3ff44f00079d3117cf7a478478677739277f73b3b96651180ee7d10d07331e81ca49944e0002c263f3873ea57a1853420002bc1851850006a8018694342697, 0x77b7522ce57679d65808a0563df7a275b31a66b65279e7f13d112217a52527c4a377a5f333b07d45431d4591451354ab17a0002ef13b4590007520bd78e3833a445400007c21f21e2155f338307d0ab7d544a19717a00057a3ff17a4c1167163, 0x44f7b339206c06c00077b7527a23422db07c2c157a2ce62557657c2ee61d65805607879d08a66b65218d44f7f828f62775b31a1063df3ac6ec3ce2d14522c221023b06c15f4c116317a47d11f0b833b78f0cc4f006c00011f0bd0b84d80b8000, 0x16117e3ee06c0003422db07c2c157a2ce57657c2ee61d6276256fd7c179d44e06c7106667b17ce0e81050570790980b83d106c0002f41d91dd3690b800079d3422db07c2c157a2ce57657c2ee61d6256587a275b05607808a65266b31a18d0e9, 0x7ab78877774a7841e81ca7413b937503564c08c05e43775465f0b80007ba3422e207c2c157a6946971e969d2db6fd7c16612ce57657c6256272ee61d06c65070f72c3667ab78865877774a7841e81ca7413b905607866b37574e78f31720a228, 0x3837fd1d980f75332032624c25f66c54c80230201d1dd14536955236e37d1dd00004a04839f36900080035076d1dd0000cc17a2e862e18d08a2373ef1d900064964a0941942443f017a0002ba0cc0cc00020b20759a0cc00065070f72c358366, 0x81590dc3c12b229c4f61dd00077b7527a275b31a66b65279e65879d2e232733b73b4540bd28f7533833207d51d925f36e76d0db7a13782b227227200027224c29c54027200077b7527a275b31a66b65279e65879d2e277a33b73b4540bd28f, 0x21020f38545a00078627204676d3bf2720006753b370f77a7797922720006587a275b79e0567d931a1dd39279c33c7b373f67d7b53671dd0007a275b31a66b65279e77b65879d2e27521dd78727236b3731d93830bc81534b7d524c25f1e81ca, 0x2c234249469d06c3ea5e60b879d44e3ce1dd7247107657851306667b17ce33b73b73f27228f66d1ac04978a38345a36d37823b76a67431b1a946a35336576d7db36e46b0b80003813837841fc7d771031b0be1a931e46b0002b229c51846a000, 0x44847e0005bb5d647947c0007ba57e2c17cd2e86491386092d72d061b4790002c100d57e4742dd47800057a4722bb2c05e64740006a857a6a52bb2c03ad5a83214704720002c32174700000320186947ba8236081c06b96971e95ee5a75b45a0, 0x57a7cd6647ba4485932e862e58a00737a60961d2d72ee64837a00062e5d637a6253376097f279d80624f7de65266b32418d17f05841a75165876f13073b37a0007ba0320186b95ee3422e207c2c157a2dd6640300b86946976fd4947c106c, 0x5bd5a24946252df2d15fa47e0000186b95ee79d0b80327ba3422e203007c2c16647cd57a2dd47e37a66138943d1d71382ce7c12e857662558a32e2d147f1365e63e83e800079d24f3127247527a275b65266b81331a17618d33b0bd1bc38347f, 0x64964a1382ee6095a180d8063ce60d65266b48075172480b75b79e0fd7d548900079d78478677b77a71073b78a28f4a321f21023b52548000057e2c15a237a3b52e458a44d80d5fa47f0000b80320187ba6611851386647cd57a2e83892dd2ce, 0x7733603c03731ab38381234e2b429e5184740002fa2744720003e864d7ae76567b3e80000b80320186b95ee3e85bb5d64792dd57a4741853e80000186b95ee0b80323e85e447e4722dd57e4892c16643e80005ee79d7ba57e2c17cd47f2e8593, 0x38380f48966147e1382ce1765e45a906c2e857643d18d08a58a1bc43d0004781b005666b65257a2dd47c7cd7ba47f7d90cc2e817a48900066677b7ad75264f75b31a79e65866b65279d81721023b1aa36730666c7b53b67f836428f472753049, 0x43d0bd32a3b77873730081593ba0dc2203c13413bf6092b429e21023b1385392e847e47f3e80000bc3ba2097103ae44931a3920bd3413ba0000180320b84781b03e86b95ee47475466677b7ad75279d1f065864f66b65257a2dd47c7cd6647ba, 0x2dd47c57e1b05bd5a237a2d13b56255fc2dc37a0006580582092dd57e7ba44922019a6091382ce0fb0072e862e5bc3b505d5a43d41ca43d00079d0180320b84781b06b957a2dd47c5ee7cd7ba3e864f66665877b75b0561f031a7ad752474754, 0xd07337da66c32506a66147e3122ce0fb5e45a906c5762e73045e605d37a0004781b020977773b7d178439266b65265878657a2dd47c5ee7cd6647ba7d905843d31234302422037a4792e828761d64a17a19406a2ee52d3f022f06a00047857a, 0x62561f08c05e01b2287332d97dd61d3820780082093e831034d34e1ea1cc4372df4945fa0320002ba3e83e800064b44c3e80000180320b84781b06b957a2dd47c5ee66479d3e83117cf7a47847867777d077f3927d873b3b93813826650ee7d1, 0x75f7807d701b20a2437dd38200815931034d3bf2992b951437a0008221b06df2c15a457e1020b80000187ba0320b84781b066457a6b92dd5ee37a65070f72c3583667ab7f278865877774a77978460905678f0340353922ce1d778075f74e65f, 0x78439265f7337ab77765803478001b74e7dd38200831034d34e1ea08c1cc4370322c87ba7f28276076091c86bc1386486ba37a7c16fd1365a47e22e22e12dd58a37b37b00065070f72c3583667ab78865874a77926d77778478f035034295392, 0x185ee2c80b865070f72c3583667ab78865877774a77978478f03403539278075f74e01b7dd38200815931038b34d01c3bf20937b1c05a75b46fd0472c27c15fa26d29927f2212a55112a500072c35870f74a6507887790353660185ee75f05e, 0x7520bd4a23831060f50a82336118082ec06561d3f817f0f500079d24f7ac77b06d65266b7106667b17ce18d0e873f05709309835c0ea1743d314411f47800064864a46f44c0002d52c77cc5a82e743d00063f5fa2e77cc64864a2d837b000032, 0x31a0e979e7510561b938380f33b73b7fd23342819644a0a82292f761d4280007547ad31a11f0e90bd32a30033b3413b70937941aa7873d38153731c71fc15935438b01c47c0007247a275b31a11f83266b65218d79d24f81373f7ae33b0ea435, 0x6fd2c27c137b2e22f82db69d07c44e2c143d64864a61f44c8322e86092e75bd2ce3bc5e624f3ce4787517240567a275b79e31a0e911f0f57ad4747527540ea43547c1b938345a80f42873b21e06528f4498082060c252537b0007527247a275b, 0x64803064a2d86093128320b800738957c2f82db3bc2d25e424f61d2c23794252ec75172431165266b5f305675b17618d31a3fb16115f7b37f839228f4a37524ea1bc32a3833790002a579d0320185ee2c80b86947ba6081c05a75b45a06971e9, 0x2c76ec3ac2c06643f52d541c2dd7ea5b65c86252d142800037b2a50320185ee2c80b87ba2e203007c2c166437915c2d541c3f56fd6615bb2dd7c14482a50007ba03064864a2d86093795bb5d62d22e861f5792db37900079d7ba2e207c2c1664, 0x6945a46975fc63f2c25fb1380322c56318240320006fd5e67c147003200003e0186b90180000320187ba5ee2c80b837b2a55a46fd7c144d63f5fa42864864a2d72d85a22e87726313ea0180002a50180325ee2c80b85a46fd7c144d5fa63f37b, 0x3b906206e4000d030316c17942816c00013f47642800079d78677b77a66673b7ae47248037b00003e5a45ed8310323ea5fb6647ba1380b82c52e86fd5d87c12e362b00779d3664442a50001387cd6312d542164859f2ec2ed62b62d2e40b8000, 0x34b0e324c25b4741e28344350724fe40045916c00066b6520fd0f78157d534b47d24c25b1e27f14594fe1790003ea5fb03e7f280666b6522dd0186bb6ba5a48312d061d1947d979d66478478608b09037b7cf77f6587777d81180fc1bb05873b, 0x66b6526946977ba80b80a4068157d534b07924c25b4741e24004354594fe1bb0003ea5fb03e7f280666b6522dd0186bb6ba5a48312d061d1942d17d979d6946976647ba7cd8332df16c7517243111f005609475b79e31a10617980a8098157d5, 0x1bb00003e7f280683866b6520186bb6ba8312d061d1947d979d6946976647ba7517243111f005609475b79e31a1061bb0fd1798157d534b3fe24c25b7ad4741e20e975275443509f4fe4494593c40793000bd38380f0cc17900003e0567f2806, 0x6ba66403e2bf5ed8310323ea5fb2a56095a17f28062e379d65266b7d95743a62dd5c661f6272d02d161d60d5b61942ee83861316c2c517978478608b37b7cf77f6587777d03926651180fc05809473b3813822718342202090243f017a20d527, 0x66c3250fb0ed3c742800079d3127517243117a275b65266b31a1760e93de2027ae7ad2020003117247a266b65216975b31a75105679d06175209f3f144920f2023830bd33b77a3277873732020007c13846fd3840006ec5eb20d0005a40186bb, 0x20a46901b1617dd3824287342224494ba02446900031205d3c742800079d3122027ac05d65266b1691764287101306667ce33b73f7ae1ac78a38320f21e3f120200077b42842800079d05d7867ac7847cf77f7773927d866573b3b97330d0323, 0x3403526d46846e74e65f78075f20a73301b08c7dd3ca83438206102406e00815930a60c14966c2213625112994680006bb6ba66420265070f72c3583667ab7f21837880fb65877774a77978474105665266b78f03403526d74e16917678075f, 0x64b45745700079d78606d7ac78477b7773927d877f73b3b96651187d10d07338347da0fb66c32546e00003e0181bb6613ac20d6bb6ba5a43844695fb2c263f7ac66b6521911697845fa66465070f72c3587ab1837a97880fb11765877739278f, 0x7ad45723b23a33c81675347e0007a275b31a8137ae33b4570bd23a38347600003e0181bb6613ac20d6bb6ba5a43844695fb2c263f6647ac78465266b16919146879d06d05d08b40917446e71013066614433b7ae0bd78a38323b21e457468000, 0x7a266b65219175179d08f75b31a5fa0186bb6ba66475247f3830bd30034148007021f60c4800007523663117247a233b34177a32723b27c28e52e4800002fa28e28e00020f23a3f447f0003663117247a265203e7510564098081742fc09f476, 0x79e7513830bd0081590bc0dc81534b3bf3c137f25f24c2b329e4f64680000186bb6ba66403e5a41bb3ac66120d3844695fb2c263f4687517243113667a275b79d65266b31a06108f1691910e947e4807ae7ad1bb00003e5fb2c263f366311724, 0x28e23b2104c14890002e12da6164800001bb0e13663114747548107b67527247a266b65279d03e7510567ba2e20186bb6ba6945eb20d6978313ac1737d94681d947e0001d90cc62d17a2e81d90001ca3663114747548101e87b67247a275b31a, 0x6020705ac83169c2c52e85bd62e62d06608a40c1800003663114747547b67527247a275b31a38337481678728e23b2103735180081590dc3bf3c129e48c0002ef1501500002ef1771770002ef1801800003113663ce7b67527247a247f374816, 0x46820f48c46800066b65223708a18d3f348c00058a2e85965932c74890007b61bb0e136631147475436b7527247a266b65279d7517ba2e20186bb6ba66403e2bf80e3ce0611696613892db48048919118f18017715030248c20f21e23a451312, 0x47e2bf80e18066138908f2db4804682e869c6382c82cb57a57c2ce1800001bb0186bb6ba66403e47e2bf6613897ba2e22db48036679d75118008f3117247a265266b16906180e0e14747548107b675262e62d6162e34893bc4696256022d15ac, 0x62e62d61608a18d47e3833748160bd00815927c2100dc3f33bf3c137f23529e2a348c5155f821f47e0005ba59f2d148c0007b675236679d3117247a275120f48c47e00069c63a2c82cb64746800036679d7517ba1bb2e20e10186bb6ba66403e, 0x47e2bf7d95eb5a85e269783148e1731d95e63832c50bd00815964964a0dc1940942d53bf37f4051561800002e114048e0008107b67523663117247a275b31a66b65279d7517ba2e20e16bb6ba6643ac66138920d2db1733ce0611694804682e8, 0x32064c66421e4952d52ce5934056158022ee27c6135f55460780103d144919647e0007ba1382c52e85d862d00749500062061b10647e0007b67523663117247a275b31a66b65279d03e7510567ba1bb2e20e10186bb6ba664694474754810180, 0x6527d50e879d75105666464962064a1940943f53c611e61b47e6095a15a82d12ee3ea6136022d047e0003663117247a275b31a79e66b6527d56497510560e879d64a0947d91943c611e47e61b73f6946976204357b675232681333b0bd3831a9, 0x72436631175b1803207a231a7b681333b45425f0e173b47228f03e79e66b6527d50e879d7510567ba2e20186bb6ba6945eb20d69783124c3ac2db1737d948047e2e82c55d862d6165a908a18d48c3c507d47e0003663117247a27d979e66b75b, 0x2c857a6472dc2cb57c1800006bb6ba6647b67523663117247a275b31a81333b0bd38366121e38980e79e3261a966b6527d573f79d7517ba62e62d61608a18d4353f32331a14893bc42a6251961064494a011448c59f0300631c14304950001bb, 0x5184fa26129829b24954c12d0002ef2f412d12d00069c4682c857a6472dc2cb57c47e0007ba1bb2e20e10186bb6ba66403e7517243113660567a275b79d65266b31a7b675218081333b0bd47e2bf80e06116945a6613892db4804952e869c468, 0x7390ee66c3250fb3042c544e13d0000186bb6ba1bb0e103e2bf6646613897ba2e22db48047e1807ac65266b16980e7847ab73f7ae79d06d05d2720ea7d27107cf1307b17ce39078a3ce33b73b04923b2101ac28f3784c13831502b712d13d21e, 0x78075f01b05e7dd38220900815931038b34d01c34e0471cc30437506d06e3177345f816123748c3ef08812d00018012d6667617893b97ac73b7847410186bb6ba1bb0e103e2bf6646613897ba2e22db48047e80e79d77b7d80d006d05d77f7da, 0x7ab7a97886587773927d703403578075f01b7dd38215938b04701c0470001807ac66b6527847ba1bb2e20e10186bb6ba66403e2bf80e6613892db48047e2e862e62d61618d12d6661e87417896587617d773b3b913d65072c1830fb056034035, 0x3613a930f3a201a39b01b1fc15078a39515000064c75f66503573372c31f0d015000004779d7867ac78477b77a7106667b17ce33b73b73f7ae27228f4721ac78a04923b21037836d46a76a3533c076d7db36e46b13d0007ac78465070f72c358, 0x186bb6ba03e6947ba1bb0e12e21807ac78465266b12d5eb20d6978313ac2db1737d948004779d78613d7cf77f44e6587773927d77d27d07391180ee2c583805873b3b91501e83820d020931f17a24b36f4867db25f39b12d0007847773b9, 0x6971e98313ac7d90581800322a53ea6095a15a72e35743a62dd5c661f2d05bb61d2ee1bb0007cf7d21ca7ac78477f0ee39273977773b79d7863b90d031f7d03827d715011865866b6522e21e82db69d48044e2c524b17a48636f25f7db39b180, 0x2c75f606a28725a27124b54806a0001ab66b65218d08a3ef2351a043430f0005a41bb7cf79d12d0186bb6ba66403e66138480e46e08b63f2c244d5a72c51382a50007ac7847cf3927d703e7d038220965879d12d0186bb6ba6947ba5ed5eb20d, 0x7d720960912d3ea5a72204497d97d21ca0186bb6ba83105d66b66430f06a2353a206e30317518c4c706a00060d5f72e43a66256272d13a200012d3ea5a76096946970ed7ac77773b7867843927d71500187ba5ba7322d03a662661f28025548c, 0x38220965b65812d0186bb6ba6640580640fb06d46e4493d408b19a63f5a72c206400003e6580587ac7d95a47d21ca05d7843927d71ab20966b65212d0186095fc3ea5a722044906a5bb2d006462543117f19e3ee0640007ac78439203e658058, 0x73b79d7863b90d07d87da66c3251bb0ed05d0186bb6ba6648312a50642dd3f557464864a2e48322e30861125fc06a06400006d0fb3e406a0005a47cf7d21ca7ac78439277f73977773b79d7863b90d07d87da66c3251bb0ed05d31f7d703e7d0, 0x7cf79d12d0186bb6ba03e0645ee19e2dd5c94315a75a03870640005c75be5a41186642a52d00360fc34308b8344310005c75b32d02a500012d0186bb6ba66457a3f55740122e45d55d75a32ec2d664819e0005a47ac7847cf3927d277f739777, 0x8311ca3d708c0503031801611800007cf7d20641e80e17ac78439277f73977773b79d7863b90d07d87da66c3251bb0ed05d7d703e7d038220911865866b12d0186bb6ba6947ba5ad5a76971e98311ca3d708c0503031801614310007ac78477f, 0x44e45e46a00013f45e45e0000fb0fc60d44e00059926c26c0005990bf0bf0002fa02c02c0007cf7d20641e80e17ac78439277f73977773b79d7863b90d07d87da66c3251bb0ed05d7d703e7d038220911865866b0186bb6ba6947ba6971e9, 0x440007ac7847cf3927d03827d72207d277f73977773b79d7863b90d07d87da66c32531f2f203e20915065866b65208b08c02c0503034491611753120244ba26d0bf26c78025f46a00f54e03d14504438b03d00066b65254e54114503d38b03d, 0x6617d93ea00626c4ba17512730306e46b39b7dc25f60d25350503d0007777867ac7db01a3b434e34d46b0007ac66c78666b6520441457db01a05038b3b436434e3030060060007ac66b6521457db38b77015805000066b65238c7dc76d1fd38b, 0x65239b38c7dc25f04676d1fd39e4b224d1270004317cf7d20641e80e17ac78439277f73977773b79d7863b90d07d87da66c3251bb0ed05d31f2f27d703e7d038220915011865866b6520186bb6ba6642c25a622018003d3d71cc199298312024, 0x23b21006418000047228f2b429e51806400079d7867ac66b65278412d7cf77f7773927d77d27d07d873911873b3b91503820d07da66c3251bb05d0ed0640e11e803d1271457db01a46b3b47701cc34d3d739e08c15830303d0007867ac66b, 0x31b1a91bb76d39436e0be03d00003d77b7107ac6667ae78a79d7ce78677a33b73f1ac3837b127204936d67631b1a937878423b73b12d0186bb6ba66403e1bf3652b41800e15ee5ed19e5a429b20f2dd5385c95c72c25a72a52d021f2a45351bb, 0x5e1cc04783129c0b85a75a02c234238763f43d5742e764864a2e48320b800003e1bb6647f25a66092c20b813850f2c52b64370b80005ac5ad7f21bb0007ac66b65279d78603d77b77a7106667b17ce33b73f7ae2721ac78a04938336d76a676, 0x5a77f20363426091173e50fb34200034306f34200062b2872ab56225300003e01812d03d1bb7ab70f6507887777ac72c6587a903478035803575f01b7843927d77dd38200831034d34e1ea65266b15938b1450443bf37708c65f7336bb6ba664, 0x2dd67a30a5be1cb2e42533875a749803611703d0007ac78403d70f3927d77ab72c6507887776587a903478035803575f01b7dd38215900831034d3bf37708c65f12d0186bb6ba66403e7ba0e15ee5ed19e5a427129b05d1832dd5be2e4253387, 0x7ba2d02a50366092dc3e22e92d67cd0b800012d0186bb6ba03e7ba7ac78465266b03d65070f72c3587ab7a97886587773927d703403565f78075f73301b7dd38200815931038b34d14537734e3bf0441ea1bb0b80e15ee5ed19e34227129b183, 0xb88312c25a619e0306946972dd2e248066466106c2ce43d57c06c0006946971e969d2dd7ba2e24806643862c561562c6496202ce2dc2ec60461b2d119e00012d0186bb6ba03e0e15ee19e2dd5c90b85a75a03870b80002dd5c75be0e15a4664, 0x57464864a2e48322d81cb5b406c0006946982c582069b69d7e96322e31cb00001803e12d5a72c25a66bb6ba0b85ad8316946971e95a003d3663117247ba2dd3872e248069d19e06c3ea1dd5e23ce06c00003e12d5a05a73877ba0186bb6ba5ad, 0x5eb2bf1dd00006c0b803d36612d0186bb6ba66403e7ba57a7e23f55742c864864a2e48322e31dd1cb5a45ac2db4802d72d861f61d6042d21cb00003e3795a463f6fd44d7c11dd0000b812d0186bb6ba66403e6945ad5a76978312c25a606c3f5, 0x6bb6ba6647ba37915c43d2dc6156252d05bb61d2ee37900043162561b2ce2d76046472d843d0002d062661d2d142160443100064864a61f2d72d82ce2dc61d6042d04805c03790005eb5c06992533420006806832bf1dd5c12d02530001c05ad, 0x66b65279d7516642dc6152e318d08a46e7d966148941b46e0007ba5a42e21cb2dd2dc6152e30b803d3113660185eb3ce5ac79d06c1f07247a275b31a66b6527b675203e7510566bb6ba3fb40317516718f7b37f823b21028f4c146e0005ac5a4, 0x2b429e5183b60000186bb6ba0b812d06c1cb2dd7ba5a42e203e5ac3424803792c87cd5eb03d6642d06265bb2d146e6042ce61541b5685932e846e0000186bb6ba0b812d06c1cb2dd7ba5a42e203e5ac3424803792c87cd5eb03d3663117247a2, 0x80a5938157d534b2e826225f4741ed1e862e62d75418d08a36b8103fb1757b37f81fc1aa3b634e3db31d76401c13a4b63690d73c14fa2b70d700075223b21067d47228f64f31a66665866b65266c3b631e1457b47733603c03731ab38381234e, 0x8316946971e91cb2dd06c12d6647ba5bb62d47941c64a2e869d63213a0001cb2dd03d36679d06c1f00b83117247a275b31a66b6527b675279e03e75105612d0186bb6ba6647ba5a45ac2e23424803792c87cd46e6252ce2dc6616047d90fe80c, 0x6273e261f6096612d02d15bb61d60d19e2ee6155f617916c2e80360000186bb6ba0b80d78311cb2dd06c66403613a0ac6152ce6095fc19e0360000186bb6ba0b80d783106c03d36679d12d66403e3860ac5fc03241b0ac0000186bb6ba0b80d7, 0x567a275b79e79d75265266b31a0b806c1f01cb2dd0d78310366fd7c10e944d8085a68070fd09f0307d54497ea4746257542d081061d3ba4213836610cc0360000186bb6ba0b80d78311cb2dd06c03d3663117247a212d6647ba8380362dc625, 0x3b91ca1d20d04930d70007007ac78438873767979d7883927d23587a965f1d203573375f06e0ac0b80007ca1b07ed1216c87c11ca05e7b842f0ac0006fd6806ff12406c0005a75a038703d0007ba03e0186bb6ba66412d03d7517243113667b6, 0x3c139e1541fd34c39d1452f90bc0dc3231ab1333570b800072315a04a2f10bc0dd3340b80007ac7840367ca6c96cb7000b87860d765070f72c3587ab7a93921d203565f75f73306e0ac0ac0007ac78403637b7cf77f7773927d27390ee0fc73b, 0xd01ea31f46b25039b48424c13a0007867ac78465070f72c3587ab7a96587773927d703403565f15078075f73301b7dd0b834d12437712d0001241ca1240002511d22a212412400029c24c4f312400064b2ef34838238130d3b40463773460b8, 0x815934b8150dc1243c11540000367ca6c96cb7ac7840ac13a38873767979d7883927d23587a965f1ca1d203573375f30a08c06e05e66c42e3671ea0ac0007ac78403678612d37b7cf77f7773927d77d27391180ee0fc73b3b91501ca1d2492, 0x78a0be30b72b1331a931b1fc1fb3593a73a50051cb00031a7b373b33b0bd3837fd66b65275336b37237d1797b537c1243311451fb35519e0001580dc3b117900021021f52516c0003663117247a275b31a79e7b675132781373a36b810794372, 0x3b77537f476f7107b07752f100038866b6523af38a15a39414313335015a00037d7873b775333b66b1cb78e7247107b076f7753af36d38a0dd1431fe39339a0dd00037d7341cb7d30ba7521cb00073437d7873b775366b6527247107857b076f, 0x1b05ee44d5a663f0ac7517243113667b67a275b79e75266b31a15433b73b4540bd28f4724a338323a16c7b319e01e17932037837c25124c2a229c53f0ac00066b65237d7873b77530dd38815a1582f175172475b32613335001c01e39601e000, 0x7a275b79d3ce75265266b7d931a0941944050e910618f1330793000bd38323a15a28f28e73b77a2f900016720f4c115a0002ba13313300064b7233e11330002ba6d40dd0000366ef1b060b0ac6b95b26ed2bf3ac0ac00003606c7c17ca6c96cb, 0x5ee5bb2ee6152e40eb6db6da2f97ac78430d38873767979d7886583927d23587a906f65f1ca1d203573375f42f05e30d0007ac78403678605d0d765070f72c3587ab7a93921ca1d203565f73365806f42f30d0002c71b07517243113667b6056, 0x2170eb3346152e30ac0002ba5873340005a22e81388312e95b85be2cf2d657a30d0000ac0366ef06c7c11b030d2dc7ea5a844d6ed2bf3ac0ac00061f6276250366ef06c7c17ca6c96cb0dd6d66d93ab2d12d05a95b660d61d2c36ed2cb63f3ac, 0x5796496472e96814e26ab2c86dc39300081c2dd6273ab7be6ce2cc7ed7c134c63f6042c33790003486cf2e42e361534c0000eb3346152e33480002ce3e230d00003606c7c17ca6c96cb6cc81c3ab0ac2ce1381d761f6a92d52cc7cd5a930d2c3, 0x73b3b91d21e265078f03575d20a22875f62b3e806e0880784225c91c205e42d41b0001b00366a93937ca6c96cb6cc81c2dd6276255be6152ee5bb62d3db13a38873767975d3e10007517243113660567a275b07831a0e91061333db0007bb6aa, 0x7773927d77d27d065b5c909405873b3b938227a28526d2092273f04bb21a16d4ba41c0007ac2e40367ca6c96cb6cc81c2dd3ab1b041b70f1306667b16797ce37b73b73f07905d1de76f1c943341b0007ac7847bb6587777613927d77d277b056, 0x79d75b79e7525c95bb65266b7d909431a3ce1540141944050e973b7f928f4a342f7b319e4337d51143e100018c1613c543300023b16c42f0002c73fe1b00366a93937ca6c96cb6cc81c2dd7ac78465266b7d919441b73772c7cf77f78613a658, 0x28f4724a340042f17e7b346e0001b00366a93937ca6c96cb6cc81c2dd2c73fe2f93db5c92f90001b00367ca6c96cb6cc81c2dd0ac30d3796a93937e161f62762563f5a82df69c2c74316043fe60b7b859f3e141c7517243113667b63db0567a2, 0x7d77a905607873478f0ba2283823e820946e0001b00366a93937e17ca6c96cb6cc81c2dd6276257517243113660567a279d65266b7d90941942f95cb5a12ee5bb46e2d02f90003663117247a275b31a66b7b675203660b5b27b815440673b079, 0x3d42092270623e84790002c73fe7ac1b00366a93937ca6c96cb6cc81c2dd62762537b41b65070f61575d2ee62d4790007ac7841b00366a93937ca6c96cb6cc81c2dd6276255cb5a12ee5bb2d060b5b27b87c17ed70013a38873767979d658392, 0x1ea2850d026d46b36731f38c7dc1ab04676d2592483bf35d4894950002992aa53c4890005992482480007ac83846e2c73fe7b87847e10367ca6c96cb6cc81c2dd6251b02d060b59f47973772c7cf77f05d6583927d77d27d00ee0fc0581d2382, 0x7ca6c96cb6cc81c2dd6276258384795bb2ee6154953a237b65070f7ab7a912d7886587773921e21d203467a78073124c25b2514fc3a20003a260b3a20007ac66b65278473772c7cf77f78608b05d7773927d77d27d07391180ee3d773b3b9382, 0x6c96cb6cc81c2dd6276252f97ac78465266b7d919446e2c73fe7b83a25c95be2a52d059f41b73772c7cf7866587773927d77d005809473b3b938228526d2092273f03e84bb21a06216d3ed2f90002f946e2c73fe7ac7841b00366a93937e17bb, 0x12d7886587773921e21d203467a78073124c25b2514fc3a20007ac78403673772c7cf77f7866587773927d77d27d07d865b7391180ee0fc73b3b91e21d23822874924910d026d2092201ea0af2f27da00651b27e3a20001b00366a93937e17ca, 0x62761f3797bb6a93933e12f96b92cb5b25ed5a12d12d02e32ee70c60d61362b70b7093a27517243113667b61547a275b79e75233b73b65266b31a45428f4724a342f7b319e8057d52f90000367ca6c96cb1b07ac7848383a237b65070f7ab7a9, 0x477cf77f7d21180ee0fc1e81d21ca4920470000092c11b00366ef6ed3ac2bf7ca6c96cb6cc81c2dd5ee5c95be3b52e40e45796816a962064a2c73fe7b85c703d2f92d02dc7ea59f2c341c6043790000367ca6c96cb6cc81c2dd0ac30d1b0625, 0x66b6527847ca6c96cb6cc81c2dd0dd6d66d93b52e40eb0ac2f96db2dc7ea6da5796a90b562064a1942c73fe7b82c360413a48c38873767979d41c6583927d77a961b05673478f0920ba20a3823f02440b50007ac7840360092c17ca6c96cb13d, 0x92c10367ca6c96cb6cc81c2dd37983161b6111b07ac6ef6ed3ac7d966b6527846a939364a1942ec2c762d3fe2e660413a38873767979d6583927d77a905609273478f0ba20a3823f02443a20000092c13798311b07ac0366ef6ed3ac7d92bf, 0x3a241b2c564962064a2df2c76043fe13a7b838873767948c75d62e62d2ee0ac0007cd6322c741b0000092c11b00367ca6c96cb6cc81c7ea2c22dc3798316ef6ed3ac2dd61161b3a27be7ee2cc6163e12ed3a200064a6202cf57a57482a3e1000, 0x7d07d865b7391180ee0fc73b3b91501d23822714922850d049e1ea31f66c1ab46b24b5045492590b50000092c10367ca6c96cb6cc81c1b06ef6ed3ac2bf37904703d0ac0ac0000b50092c13798310367ca6c96cb6cc81c2dd1b00ac2f92dc7ea, 0x7886587773927d72851d278f03403526d05673467a65f20a22878075f7317332873e851e24c25106e05e30a0781a14fc42d6130170170007ac0092c10367ca6c96cb6cc81c2dd5cb8388310472f962762578473772c7cf77f7867773927d77d2, 0x1ef3ff3d318a11f1440ac0006426400170ac0000092c10367ca6c96cb6cc81c2dd1b07ac7840ac6ec5a15a83ac2e32dc34834c3ea6256275cb6ce8310476a939361f2f92ee5a762b6b95b22d170c5b670b8387090b537b65070f3587ab7a912d, 0x2fa0c43a20001b07ca7cb3ac80e6ec3790007cd1b07ca7cb0ac3ac80e6ec0ac0007ca1b07cb6c96096cb6cc81c7ac65266b17f60b7d981d0ac2c35a67ea4947b83345bd82a64837a2ed79d77b62a7de7106667b17ce0860e873f098057093, 0x65266b79d7de7510563791f53a27b67520a581d7d917f79e7cd60b5a15a85b27b81215bd15441c33b73b82a0bd64838346e7fd23347909380f30275318a8024c42bd4980002290cc3ee47900075b31a11f0e945b46e0006293a663e6402e141c, 0x7457467be7476202d37cd81b6c90ac6cb7517243667b66cc0567a575b79d75281c65266b31a7de17f0e93791f50a53a24982c764846e0930923003020970bd1673ce45a4bf4980007247ca1b07cb6096f881b6c96cb6cc81c3667a575b31a0e9, 0x2c12bc5a54a00007bf7bc7bb7ba7ca7cb1af6b92bf5eb5a15bc6c949e1af0006cb6cc2ce6cd49e0007bf7ca7cb7bb7ba7bd7bc5a05bb5cf6c97c86cb7c97cc7cd6472d97e81af49860d2d43e11af0001b07ca7cb5a05bb38f60960b6f87e7]
private def sub_c_0_4 : List Nat := [0x5e52c24a40007bb7ba5a15d05bc6c949e4a20007bf7c57ca7cb7ba1af57a2c77cc5d06cb6c91af0007bf7bb7ba7217be7bc1af4a25a05bb5cf7c45a15bc2d21af0006ba7bb7ba7bd7bc6b92bf6bb7c65ed5a15bc7c82ce7c95a54a02dc7c24a2, 0x7ca1b07cb6c96cb7bb7bd7c87c93347be8311214a44a52d62eb5a34a50007ba7cd6472d42ec5a30eb0596334a50007bb7ba7bd7be7bc7bf6297c57ca7cb1af64a4a22bf5a05bb5cf7c88317c95d71212eb4a47cd0eb2d47e92a52db1af0005e3, 0x4ac58560d15b0714af0002cc2d357d4ac0005dd3874a80007bc1b07ca7cb4a22bf1af62a6c94a564a6492c72ec4a74a84aa6426372c34a50002c22c46414aa0007ba6cb6cc81c3341b07bc7bb2dd2e46206157ec49e4a80000596334a70007ba, 0x6e04b80005a55796805db5ea6882c96466442cb2d55ae6866844b70005797e96dc69d8311e96ba7be7c07ed5ec5e17c16b92c35df4b60004b06834b40006866844b000072c7cf6583117376805eb5bc5c22da4946275ca7ba0020737b87e008a, 0x1094e500008f08d7374d80001b00fe0fd3357100e711d3154d70006701b03e364c4d67373158353150003191b009405445b4d60002ba0550913e33e30002d96452c82d55a54cb0006466442ee2d95a12c72cb6df5ea4c70008236e24b90006df, 0x3bb0e677a6503150004d85791e969d2c96462cb6ec3ac64427d11b1200fd35270f09439267a3520006503885791e969d1190ef0fd27d7860544e565266b8381910517d87ce13073b76f78975f30373f0600701d63d427d00064f7656670e711d, 0x8d8343520008224b84b93157243113660fe0fd75b3353150003198226df2c96462cb6ec3ac6444b84b94d765070f72c7883153993150008224b84b95793196df2c94c75757bf6e66e56e36462cb6ec3ac6441b07587843527107610f7777315, 0x2ba5220d400073b77a73a7f833c0d172475275b7420d100033c7617867103880d178a1fa7743970d10003a267d34e0d44d753c0370383c00370005990370370002fa4d74d700026b29753c4d70002fa26a26a0002fa29329300075131106f, 0x1f82941fa67266b65264c3887d534b8151da25624c00b4855440372632630002fa26b1fa0002fa2831f800031167266b65272436675b64c75157977a32778829326a3887d534b8151da25624c00b4853a254426303733c0d13921f82080d40d4, 0x2630004b68223194b74b84b96df2c94c75752d05797bf6e66e56e31e969d63e2e062563d6446464cb2cb5a12ea5b96ec3ac1b07517243113523664d805f06f1190e375b80867231a8380f00d433b73b0bd26378e79b39220e4563850b20d4000, 0x72b72470f7657f878976f71078a7b17853887341cb30b1a936e66c31b0db1fb1fc38a3a73590050050007617773bb3b926365072c74a0e611c0353e375f2630007617773b93bb73a7370542634e52630007860547777843bb77a77f0e711d109, 0x78b00500076572470f7f878973f79065200578f32a6761ac14431b36813100500079071070f0bc72b7657247f878973f39076f78a00578677a2f133b3af0bd1ac76d1440db00500030166b65236830766c13135031b14501c1fc3a50db000790, 0x60560d6e56e31e969d63d70a7b800559c0050005794b63194b78224b84b96df2c94c75757bf6e66e56e31e969d63e63d6462cb6ec3ac6441b05a53150d426370f71076513027d11b1200ef65266b73b3eb19176f4d805177e79000578a72b383, 0x6bb71e6bc82772168671f6846800d40005a54b68221b03196ba2d76be6bd2c96df5ea0d40005aa5a54b68221b03196ba0055e96bd4b86be6bf4b92d74c75752d05c36c10050005aa4b63198225794b76df4b82c94b96464c74cb5757bf6e660b, 0x2d56646cb5656ca2ea2c76f35766ee6f26f01200005aa60360c2c26416016372c42d83ac63c18580e6ec20d0020db11b0006801c04946830db0005aa0052c86447cd0d42bc60300d56f2c42c26410050005790d42c862f7cd6456886ba2bc2d7, 0x80e2d76ec20d64900246f11b0000057e911b6406391cb2d92c75a12ea2ee62962b2e11cb0005792da64a6462d760160b1552c31d72ca1cb1cb0007c106c6fd5a47ba6825bd57d1362db3212e86426431b02c46611201cb0007ca3ac5797727cd, 0x68768526b0002ba0010010002c32c210c26300057968869d1cb6804b05ae8274211cb0001e971f7211cb0000055795aa7e911b6ba2bc1856bb7c94aa6404947ba0027bd7c811b0007e90057cd1cb2c211b64111b00011b5792c22c46016373ac, 0x82257557b2e70593017bc3070002d96a74c76482e93010001b027d7bd8224b87c86e37c96e42bc2e05ef6f12936f02f10002bb6ed3ac2930005796816a900164a2d927d0007bb6aa5796496472e96814e26ab0012c868068d26b0c0001000683, 0x1b027d5a92cc1d706c7c10856ba6405e16bb2f13075ef5ca2bc2d207c5c857557b2e72d92c95d06466482e92f10005e16401b02bb00d2bc5ee5e83302db63d3072e057c5762e73153597bf2e830700077282b58f64535900082b58f647315000, 0x5f98271e96bf2d769f4c76a35756a42d06c111b0002cc2f15ca5a12e02e757538a0001b027d0855a92cc1d72cd2f12c03ac00d2c15aa6422bc38a5c56f02dc3a857c5762e73153597bf2e82f10006f16f22d23075752e738a0006f37bc307000, 0x3b91cb65072c74a0e606f03578f7847aa2f275f0a23921da0550774493d11970a20008077617773b93bb3991b00fe0fd73a3357370e74d61cb0000055795aa11b8221b031910c6ba2bc1857c26bb6bc71e56f2bb7b81cb63d63e26360638a5a4, 0x7773bb3b90d07847d831a3920e766510973311c32532366c05100070f7107657851301190ef65266b83833b73b19176f78905175f73f30379006007078a3d483420819b04f44904f0000a270f7100fd0a20008071b05797610f20f77773993bb, 0x7b53670f700036672431175b63e63d1193350bd6727514d85db70a78e79b39220e4563850b20b200004f7617773bb3b905165072c74a0e611c03510975f0550510007617773b93bb39973a73705405164f30c66704604a74c3bd7a3051000761, 0x34167d0f70b20003723730b12204570b100063e31136663d11967266b6521915db70a83872475b33564c7514d87e91b033b73b0bd1fa0b23887d534b8151da67d00b25624c4364850370f77523831fc2401fb4d931e1a30b200067239210d66d, 0x5db4b84b91b06ba63d70a6df31962f63e5a50055795aa82482860b60d6612d76484c72cb5755a12d02e02ea61b5c65b97b859c0a20517517243113523664d805f06f75b1190e367233580865266b0f01940b232773a77a7877887d50b139233c, 0x2de6bd5c36be6bf6c11090000b211b0055796015df6371097ba0027be7ed7c17b85ec6b92c931900500049446f63c10900011b5a55797e95db63d63e8221b04b870a6ba4b90b27be6e37ed6e47c12de7b86bd5c36be6bf6c10b20007e982211b, 0x57be0b26806dc4b01b00b60b20000055aa2c670a7ed2c57c163c2c30b200057911b0b268869d00510d6402c31407c12e17ba0027be7ed0050005792c23191091e95e94b710d0002c21b06ba8225a57be4b06804b870a7ed4b96e37c16e47b8, 0x7bb6816836a968063c64a71f2c32e171e2bc7ca59358a6c982a6cb1cb0000055a50b26aa7bb6816836a968063c6c86ac2c32e17ca6ae6826ba6b02df6b26236c12ce60b6bf6bd10d2c26b95e011b00064964a82258b6df2ee69c5a110d000, 0xff0fd6503af00075131106f39133b72475b05678778834538833624f0bd39c33867280539700031175105672432773a3b778778838824f39c67267b3283913910000055aa6062d363c6352c830c00071f7ed71e7c12bc2c31b06422c220e, 0xf011a6ad3e53883123970002c375172431105606f75b39139737d80434565231a39c1761620f011a24f3eb38806008e0fb3e534500013f3fd3eb00075131106f39133b0567243973b73473bb75379a24f39c7a067234a0e83af1761623c3397, 0x1773970002c334565070f72c35874a7a978839965266b03505606f1761623eb34500034539773731224f15b71076518739c05834500034575865266b16239773b13077a76139700075865266b18d1762c376f77775f71006008e0e83af45e45d, 0x66b17632800080305631224f39c64f3b07a079f67267b39134a7a10e817604a7fa34711278732838b3280002c32da60d2ce5851d71402e12e662a65070f72c35874a7a936678877739965266b03529005617616218d75f3eb0770870243ff4eb, 0x39c18b18967217c34a0e818d7fa3c311210f0f247b17c0002ef17c17c00075b1402e12e662a67f34731a39111a39100065266b18d75b3886ad7880fb77a45d47733b73b17779a1f84dc7530bf3b73910002fa28a28973b77a34700032867f652, 0x47278973f66d78a23418917c0002262105281890002c32da2ce5851402e12e662a75b80332817c7d964f3b07a079f67267f67b32080434a2fc7a133316104a1fc33837e0bc17c0008030562d92c32da2ce5851d71402e12e662a39131224f1ba, 0x55aa72011b1cb7be20e30c2da2632c31406037c110c05357d2e12e61362bc2d33345ce62a58260d56d2ca0732ce5853455f33971a60966342d917c64811b0005aa2636032da1d71402e12e662a2c310c17c72471076578513034733b73b1f8, 0x7247107657857b10e80fd13007008e80980833b73b04c76f78930464c30973f09e66d1e729872b43c19a04c00065070f72c35874a7a93667887773997847aa78f03403505606f39278075f7d701b2217dd44938220917c0006396342c8136000, 0x6dc75b80364c05606f18b65266b7d931a19417f0fe80980a0df30405e7df38878873177a33b73b0bd79a78e67d79b77166d2fc39a3561411a60008033b067280780a18b0002c26037ba2e11402c35772df6236946975c06b95c12d260b5685aa, 0x6235c06b95c12d241158a6996215685aa04c18b04c0006dc75b64c2d260b18b31a0fe80306f8090df30405e66b65217f7d90567ba2d71a66482e905c5f71cb1751717b340039207a7527343880ba18b00066b65218d4733fb11224f3881cb000, 0x30476f78964c30973f09e66d1e729872b43c19a09e0006947ba2e11406972c26032c35772df6235c06b95c12d25ae6dc6215aa04c73731133905d33d7657857ce13077f33b78c73f1ac66d74904c0007ba2e12c36941406976dc2c26035772df, 0x80a09e00005664c6dc65266b7d931a19417f0fe0f030406005e18b3880947de4001a60007243000bd72f64d67c18b0002c26037ba2e11402c35772df6236946975c06b95c12d260b5685aa7247107657857b10e80fd13006007008e80933b73b, 0x6dc6b95c12d260b5ae1362d717c04c5d662d2e909e64873731133905d33d71076518765266b7d905809417f19440004c0002c26037ba2e11402c35772df6236946975c06b95c12d260b6392d76486996215685aa09e75b80306f1a63b0672807, 0x4117c869771771920e0005e12c57b85e91cb00063c64264382310c58b5775e11232e548c2ca64803157b2de2e06101a60001b02c32e110c14068d6970c068026b09e00011b6947ba0055aa2c26406032c32e15775681402df6976236215c0699, 0x63c6352e91ed09111d07c3913910000553913910000e71c53d33910002c32e158b3560001c85f32e55752de2e061a3450007b86b92ca2c95943280006066426431b06ba8236947ba0055aa2e832e2e971a1a61cb2bc6bb7c957e5956bc827421, 0x62e2e929f10c6bb1852bb7b85d829f0005e12c55ea5e921129f53729f0001b05753566436422de2e06256232a71da3912e832e58b3972e91e22ac2995955081c53560005756436422e032e58b2e926d20a29963c2b729151424324461a397000, 0x3117377867773bb78439266573373f0bb3827d766b6523b904c1b011b7ba0051fe35734f1457db01a36f3b436435434d37739e15830335629f2c32e159c5771400550e72df3396236211331031400001b06ba0055aa64239112323c2b52e8, 0x14076b29f2e828725a63c6352c62e91ed2c811d6805e90b607c5e126b2760e77b849057d1c528025554824e35735401a14000066b6526066426431b06ba8237ba0055aa32e2e963c2911a626d1cb2bc6bb1855956bc1608274e027f1714db29f, 0x2c85ea5e95e132834529f2b500029f7107b10ef0fd07006030429f00075b80305f77b06f8073040f00ef33529f0005aa11b7ba69404c09e1b00057373117867cf7777a43bb3b97847d80d077f3920bb6657d738273315073f31f32366c1ab325, 0x7ba69404c82309e64364260620e63c6352c62e92c85ea5e95e132834514065070f72c35874a7a93667883997aa78478f05f06f7417d721222129804c00071b11b04c5aa7ba69409e20e1402b51400006066426438237ba0055aa63c6352c62e9, 0x1c06dc11b1b011b00070f65078839972c06f74a7a978f3667843587aa7417d760622103575f77703478001b7dd38200831034d34e66b0055aa63c6353912c62c83175ea16817505f2113f111b0006412e82d832e6372e909e00071b0055aa11b, 0x4aa2e91e225b2ac6613893452da6201400002561da2a74f83450007ba04c11b2e16946010055aa4946976801c026b2b52e96376492d72b500007c5f817c1b00b62bc2b50003613a37341ff1400007ba6010055aa64260609e63c6352c62c85e9, 0x5a43ad0c02d06a268d6be6bc3610002ba58035600060160360c09e2b50007ba04c11b2e136672c70f74a7847a93587aa74165003575f78877739903478001b7dd7d738200831034d37715938b3a91406016410052b57226ba1b06647f260332e, 0x3ad6976993616a26a36dc6a44112bb2ce5c239100069469735636168062326b2d20b641136100060164260609e1400006947ba04c60100511b1402b57f21b06ba72249469735636168062326b2d20b641111b0001b06ba3566807c668326b1c0, 0x7cf7867777843b93bb77f3920d011373910449f3b000064f65266b1763a37373117cf7867777843b93bb78077f39227e6654eb28c3a300064f3a380b75180378913073b3a30000fd71075b0fb8153a30006376332c83970006947ba6ba722494, 0x5747592ce57c5762d51167cd62b2e92e86491e082b5eb6ec11600000d1b00dd7ca0095713ac56971e7c971271f7136c86ec6d683172071780e3b757e59771d3892d571957a71a3fd71b71c4560002e22dd7e93fd0006d86643b700064f737311, 0x28352847b0002fa73a77952b27347b0002e97240aa75223222d22a4d92320000095692e959745600d1b05717e945d2d96032c215e5dc2dc1e057645d0005a46496392d32e82c25a26375dc2ca45d00072400d0095713ac56975b113650565334, 0x7522102265281260002fa65217d16766b64c0091f273a77933836d2822731611580494e445f3bf12608014914e4f71260002fa33b73b27428354854f00e1f21f93f45283832231f20002fa6527240c630067c0bd7523830aa20f22547b73b274, 0x32a0bd77933b12600066b7423417b30bd2381613854d93c60b714e0002fa6726520095692c215e66b1913357240c60852dc2e957e75138834b8157d508f25b2561e241d47b1260aa75222d22a45c1260002fa12632a0bd33b341779742282273, 0x3567c74e75220a0ba5211260002fa67265200956900d1b02e95975712d96032c215e66b19119411633557a45645d60160c6372d863c0db5eb82b5762ce2dc0032cb5a02ec6805ad6832cc5e92e17510925aa05672459d0e90fe1260cd14e72f, 0x25d7523aa1fc24d25872637027428354800300065266b19419148114e0002fa72400d00957157a5692e959745645d2d91b06032c260160c6372d863c0db5eb82b5762ce15e2dc0030c659d67265266b1941912321266503587a90cd73126d78f, 0x65266b17619140916616730241d09310a00056562b2ce2e75760db0002fa00d57a45d0095692e959757e5aa4561167241b05712d960c6032c215e6016372d863c0db5e95eb82b2cb5765a02dc2ce0030c612610a10f14e64f66a32064d669333, 0x57e11610a10f14e25825633310f0002fa7240c612654833325b14e0002fa0c625d5481260002fa72427828310f67276c64d6693337523aa1fc72637010f00000d1b000957159d65266b7f873b1761911614eb4db26810f00064c00e24d33366f, 0x900d1b02c26016372d860c57a57e5aa1167515712ce5761126503363ce10f81532064f66b8057b37f87422837520aa21022652810f0000095aa72457100d57a2ce5761126503ce7515691b02c215e38808f2e33896016372d860c06f606597, 0x4e40c37f117d36d5761580dc1531123bf34b14c25613e4f913e0002ef1841840002c260175106f05672432064f65266b31a1761910e93417b30bd8051613858153c30a172f4d52381f20002fa7240c67427520aa21022652814e0002fa7240c6, 0x60660c45d57e5aa11672459d3ce14e1f213e67276c33324d25812610f0002fa45668000d6646837240c62e82d85a22ca5eb5e975100960c06f5692e957e1161b005657159d65266b31a3417b317611f0e90bd8051613fc4663c316712e1844e1, 0x18413e0002fa2c215e2dc3587240c610a65266b7a931703526d29516130216717d4e44dd18412600075172464f67267e66f32008f33310a25812610a0000095692e900364963945600d1b02c26372e86012d85a22ca5e95eb57157a15e0db10f, 0x1844bc1260002fa72400957100d57a5692e90036396492e81b02c215e0db0c64566376012d85a22ca5eb5e975160c06f59757e5aa11659d10f6503581120cd5761262742702673b903530213e64f66f2fb33310f00065266b31717d1614dc4dd, 0x65266b31a33c73b7427520aa21013e7a934411f0e91614661841664c013e0002fa0aa0c678f73a26d65074e1120cd0ba20a52113e0002fa7240c60095692e911600d1b059d2733ce3bb3b927026778f80466b33c31774216175274e4e00aa20a, 0x6ca2ea2c76f35766ee6f26f00030002fa0095692e957e5aa45611600d1b057157a0036496392e82c215e6016372d85a22ca5e95eb0db10f28312613e64f66f32064d6693337523aa1fc7263700030002fa7240c60095692e959711600d1b059d, 0x66f32011e64d66933332b2f77523aa24d25d2570c41fc72654837027410f0006476341bd2d32c25e660c2170db00000d1b00095715694561202e900357e2e23fd7e95742e400300045668000d7ca0095713ac5692e95970032d56646cb565683, 0x3347bc7c97157c77130025692e42047e92db57e2c859d5eb7b80730db72411238824f57a5861163366500e90c67510562c22e76335e62da62607a10f65266b1ec17f18d3ff1617b37427520aa3f80a52f721411e0db0002fa65075172464f672, 0xc67510562da21762660c07a2d364710f65266b1ec17f18d3ff1617b37427520aa3f80a52f721411e1260000037bb00d1b00095693342e47e92db7c97ba7157c771357159d5eb7b86b90db5a75e41d72da0db0002fa00957100d1b00037bb7ba, 0x7ba7157c771356900d3342e42047bb1b07e92db57e2c80021265a96352d31260002fa00956900d0033342e47c97ba7157c77132047bb1b07e92db57e2c85717247bc1126501163360851155ce6b94122c26330732e738824f57a58659d0e9002, 0x7157c77130023880c67bb7511b05715692e42047e92db57e5862c857a2ce0db3ce1267b85ce13e2c32da6331d762610e60c07a2d36472ec10f2f75cf65266b0c416917f4e418a2fc0a54bf21045a3410bd0c40006355ff2d313e0007c9009003, 0x57c12664f66f10a32064d6693332837523aa1fc72637010a00065266b1761911694091260007bc2d76032e70735eb5ce82b11557c6122e010f0007bc00d3340095692eb2ea5970db0002fa11600d0033347247bc11233659d6500e97c90097ba, 0x7130020c40db10a6436062e32d36350030002fa0037bb00d1b03347bc0c459d2c36412e37e92da7c90097ba7157c771320460100211672411233638865075157156957a63310f6476341bd2d308f5cf07360c5eb5ce0711d73ce0611156122d2, 0x4546503587880ba7333740f20007ba25625b0db0db0005763473ce57c75b80377b31a80b11f0e90fb0f248a0030db1f85482464ab4a924a0db0000c277b75b33c0d10c409f2105240db0007422347520c400000d0097c90037ba3347bc7157c7, 0x7b11300e80fd05733b73b80866d76f31239030b7916770f200066b65275b80380b0fd0fb7d50f20004aa2d860d2da3e65762e762b1d75f85687ba5aa64f1e21da65266b1913a33b066677b0db64d3330f27521fc0db00075234133c81777631a, 0x11b7ba04c6016410055aa2e81403911b07ca6647cb3972d72d813660d5685a24aa2c57b83895eb2da3e657657c58f57a0db0f20db0000f27657a46728030fd80a0f200073f0f27373117cf7867777846673bb3927336650f200073f0f2724710, 0x65266b2760d03927d177f7da7d765b1ed0bb11d7390e715028728038231f4901ab25a2551c554824e7dc35401a0db0000db7ba04c6410055aa10a4aa6611382c62e932e6dc2e12c863510a00004c6010055aa6403917ca7cb3971362d710a000, 0x57a2ce0db00063c6352c810f00000504c7ba0db2b58236034aa7435aa6dc5df2c649463c10a00011b7ba04c6016410055aa0db10a1b03616ba39172264260663c6352c62e92c807c32e5e15ea7b829f57d7373117cf7867777a47d83b93bb33c, 0x14b4bf16714b00036b37237352911b0bd0081595163000493b229e3bf14b0002ef14b11b0002fa28328273b77a1160001b056f2bc10a00004c6410055aa7ba0db6038236082b54aa3ac66174310a10f2e149432e72220d2e96ba64a3152d5576, 0x31a0e980305677b57a1163ce66b65275214b14e7531533418177b30bd1611b93723c64050cb17d1f20cb00013f4ee1f20000c41891530002fa28a14e00066677b75280305664f75b31a3ce66b65257a73b7f833c73a77a327161226210787405, 0x65266b1910b765072c3587a936618378810303539975f05605e0870773d542643e1c10b700064f65264a64966b19466662057a5933b075b80331a0560920e90cb74133c3417b367d66d0bd2381613673854d93c67b50b70b700059364f66675b, 0x71078513033b73b66d14e78a1892340cb00065266b1946012d760364119173f7ab60c75b80377b31a0920fe49d79c75281333b73b79a78e0bd0b308f3263833fa7fd1a54420cb0004aa3ac74349420d62018557a5932f82e132e64f6661e21da, 0x5a02e757656749e3bc7e30b77ab0cb7657a475b80377b79f67267f67b3207a08047a13332fc30204a1fc3c137e0490bc36d0b70007ab5aa04c3976012d760c0db30c73f1d11e70cb7373117cf7867777d13bb0cb00073f7ab5aa3973ce1160cb, 0x5aa04c3970db30c6016410052e10b72e92c832e6346032d70b70005aa04c3970db30c60164a6492d760310a4aa0b73ac7432c749420d0b700004c6410db30c2e15aa3976016492d760332e60c64a4aa3ac7431852cc4947ca57a62020d69c, 0x5d08678477f0ee1133e91a500066b65262975b77b31a1531a50005cf0736125eb5ce7fc16930030218b0bd18a17d7f967c75238345a2252334d01530007651927a480377b67267f05609208f7a00e811e3c634a41d15f14b0007c26032c40cb, 0x6295eb2cb61e11665070f72c35874a7a936611203575f05e08714b1160005e93e90ed14b0002e72e06126262c60735eb5ce6292c814b1a57247107857cf1306660e83ce1163477b133b73f6677fb66d0af78a1891160000735eb6291a5737311, 0x18a3854d54670a10cd0006c96ed49e6f06f111600020d6ec07310a0005aa04c3970db30c6016410b77bb2da57d1166492d760310a0cb3ac7bc2e75a069c6b920d0b700057d5aa3976016410052c62c86476192d760310a0cb7bc2e75f55a0073, 0x1306663ce34733b73b73f1f866d78a2341891890001a573731178605d39908f0711261a500080377b06f0cd11238806108f1261a500075165266b1911761690cd38808f0614090cd0002fa72475b31a6520cd0ed77a33b0bd79b72f2fc742238, 0x15931038b34d3a93773292ac25b3451a50006496392e82c232e6411890007ca4aa3ac6a92da1d75aa7bc3342e710a1160735cf5ce2ed32e6122e057c2ea57a18965070f72c35874a7a936611203575f05e08714b10a0005aa8061a57107857cf, 0x22336b79437337281534b00815925b0493c12ac34522300080677a78881375b31a80366b74133c3417b367d8050f72230003003020bd7f937267c21400065070f72c35874a7a93667ab7880357777841e239975f3920347d778001b7dd382008, 0x20d3ce66b65219175238345445a7fd22a80f75328828173f7d53203260ea1e780525b25666c4a67b33385480b31fc37d4d335536e13701c36922d00066b65217619123e2223f722a0001a580675b31a77b80365273a77a3278137877881e2214, 0x57746f5aa75b80331a06f05611f0e922333b0bd22d78e3922387b33854d51610a13c30a10002da1d71a580622373b33b75b31a80366b22d39279c7b373f80567d0f722d0006412da1d71a580338808f80675b31a22333b0bd73b06f77b4aa3ac, 0x6012da1d72d71891a580666b6521766411914aa3ac46f20d2e15770a173731178605d7777843993bb3b977f39207108f26d2950bb6657d740938228c16720922a4f276b1662435230a10006012da1d72d71891a580666b6521766411912e1, 0x5952bc0450006a92da2d360d60c1d76012d76415aa4aa18510a46f1891a580665266b0a17247107857cf1306667b133b73b73f09376f0ea1e766d44678a2106787867ce27208f7751ac04572b30937838366c2b778b23e3945105381bf29e045, 0x6492c910a0004aa6dc7cb6b97ca5ec6ba2c57c07437be0b70000db04c6016410055aa30c3970b72d360d60c2d71360452c60a11854aa10a00d2bc0450001b07bf1662e71850007bc5d02bb1660002e82e95f80a10006012d360c2d75aa0451b0, 0x6052de2e062304c0000055aa04c0db0455df0b75e06b91b068d0c04b46802c66376392c904500004c0455df0db6016410055aa0b78221b068d0c04b46802c64b86df10a6374b96e33286a946f6e40857bf2d02e02ed2e76100b70002c66df637, 0xbb7d738222023c2115250b700075b77b31a80711a3520b70005a472471004f0fd04f0000450055aa04c5a42c671d71c63d7e963c20e0b200004563e63d5aa04c5db30c26304c0007150457e91b082263e63d5aa7c84b87c94b92bc0b227d356, 0x6df0b22c326359c70a2c513857d60b60560d10d2e648c0db0050000db65070f72c74a7a936678878f78439939206f4d87d723d2214570db00004f0b70db0000b77a477b6728071193520b70000b77373117867777843bb3b977f39229027f276, 0x4c2200b200066b6521760713ed04c00005d6586427e157c5762da6275857c204507182b13608b1172e33e50fb5652bc00d0450006614b47e068800560d5712e32d32bc3344522e162b0450005aa0050457e963d63e8221b004c5a48232c6, 0x2095e50ee66b6525dd6805a71760710b241804c36f04676d7db39b7dc1fd1fe39e33e24d1673c720e0a360722d6837e624a22d00056d2322d357d24a0002ba23223200056a56d2cc2320000054aa7c264211725e4b222d00006d1740fb3c720e, 0x6dc4af2bb7af7847d77867773b932a7d038220973b77f6806837e62da6277e060b60d2202d327f4ac61e26d2c32c74ba57a64716f16a1042d70943f022e6370b90b90002ef16a16a0006580587ac7d96dc2bb05d7af7867847d777773b150382, 0x3190db0005fc5a41b06ba8238291383192c52670000052632d662f6352c52630002c28226df1b000564863c2c531962f69f4c74212cb6a35755a12de2ea61b2cf6a45b926300000500970a2bc3215e82c325700073772c7cf6580583117ac7d9, 0x7b85f98237ba0090db2676482682c531962f4c74212cb57558b5a12de2e62ea61b60e2cf0db0006488226df13869c57d10d5a12df2e661b2cf61760e2ea2680002d662f2c52e957d5be2df2cf6172670002c28225a46df8231b00db2672c6824, 0x3192740005f95a41b06ba8237ba2672688282c53192700005a47b870970b2c28226df3286946971e95f98237ba0052630db70d56870e2e62df26764826861b2c52cf31962f60e4212cb2ea5a10db0002d626762f2c62670002c28225a46df328, 0x2682d72740002c31b06ba6bb82231962f2d74216484c75a158b2ea2e65d12780008226df69c2c53192d72cb6482740002c32d626762f2d72c55942700002c28225a46df5f90057b83280db6092702742d662f6352c50db0001b06ba63c8282c5, 0x1b06ba7c68233194b76bc3ec8272d72740006940056971e969d0752c56a263c6352d62630008231b05793612570002c21b06ba8236947ba0055a45f96971e92570db6bb6bd8276bf2742632d757b2de5c36c10db0002c32702742782c5649, 0x6432c257b5942de2e02e858b1232e561030c0002d746f59430b0005a56642bc2880002c21b06ba0db2637c67b86438237ba00527863c2ca2e864856858b1a61232e503113457b2812e06101a60006346332de2810002d62e963532e2e8278, 0x32905c00017d1671a63290001030ed46c1a60007ba0050092c21b00db25748e1a65e15e82bc0db0000db2c21b06ba8237ba0050096432637c67b82743611a66075a52885ff41130b30c4212d92e932e2e857d5962d12bb61a5d92d22e75751a6, 0x7d92e969a62d61118d05c7247107cf1306666780e807d33b73f33905d24f4640bd66d49705c0006946976991dd5c06b95c12d26097f280665266b18d7d95ae6216dc34075131180701406f05675b8093243fb64c0df07a17130438805c6ad405, 0x62d0073887376790ed0fb67f79d3587a936603575f05e06e3040db0005e55e36b907d0006947ba0050090db64063e2c32e148e5775685796976992f02572df1dd6256dc6215c06b95e55c12882bc1362d258a6095ae7f22d780661b40765266b, 0x39206e01b7d77dd20a3824490081592422213105f434d2ec3bf5ba29921644b0270405120270002d62e957a4802cf3440006246262cf17100005c63d5796406946976991dd3917e26646dc0052f07ba2e11363972d76092ce2d95c261f2e962e, 0x75231d39838b34e7b525e76d0487b34b53b33c02100b30d829e5380100000f80f32f721900075876177778473b3b939278f0357d775f20a06e44921921644b0400002d738879d67f7883587a93667ab39926d78f03503477778405609275f780, 0x6582d75a70092bc7ba2e10100705f42ec0b35eb1dd6610d864d1f939a39814501000036675b75272f3837d575380f21352621e0d80008312c564a69c2ee5d40b300036631a77a33b0bd73b66b65264c30218b7f97ff8157d567c14514101067d, 0x3c67d90b300065805609207804036675b66b31a77a0e933b0bd2198080b311e01003433816119317e40001000065805607836621980875b31a77a33b0bd66b0922f71050100343381611933c60b300036677a73b4a347275b31a33b0bd66b652, 0xfc3040100006587ba2e12d72d85f42ec5ba5a72c55eb2cb1dd57c02705609207a04036675b41067233565266b0100e911f7880b37d501000066b6523666580920560092bc41f7b37f83924724a375375221021f5268312c569c64a6ec1943ac, 0x4945775df1552bc1363972d75a71731713443e12c52d85eb1dd5f42cb57c2ec5ba01070f7247107657cf1306667b16790e811e10573b73f0930573e076f1e70ea0744460400002d72c51dd6615eb5a765801073772c3117a406178406d77f0ee, 0x7867773b932a7d078a7da66c32531f38220966b6526587d905822d0b97ba0406092e12d06232da49448e6145ba6412e362b08a18d2353ef07400005c63d7ba6400401b02576ba4947220400007ba05c63d6402e164100500907d2880db2f82da, 0x7390ee20932a7da31f66c3250452bb7d905822d0740b95c15bb7ba6646092da2e149422061462457730f44908a18d26d1cc0240623ff0b34ba7dc16b1fe33e04500001a46b31b0b30005a76425dd4af3117af72c7cf7d27ac78477f7397d7737]
private def sub_c_0_5 : List Nat := [0x7de7517247b60567a575b75246e65266b31a09309217f0e93003020971f50bd1673ce0a53a245a4bf0b90007bb5792e82c55bd0740005dd6dc6806425a75e573772c3117cf4af7ac7847af7d07866587777d205d65266b7d777f38278a73b3b9, 0x5a86366332c70740000741b07ca7cb0dd6d63b76c94986cc2d381c7cd0b95a15a82e75a738f60b1712d67e70ac7517243660567a579d7de08a3240740002d37cd7ca1b07cb6c90dd6d63b76cc81c0742c764637a2d879d60b1712cd2d66270ac, 0x740007ca1b07cb6c90dd6d63b76cc81c5a703d4aa0b98315b581f7470b90001b07ca7cb6206493e164a2db2ee7bb5f72e20b900069460969738f1e95a72c24aa2c463f69d2db0e12c66200ac0001b07ca7cb07460938f2d85a72c24aa2c4036, 0x66b17f18d1ee0db00024f3117cf2fd7847af78605d76f7d87d277f0e03b973932a3257da66c0d80002db2e24800b90002d36832cc7e02d46200ac0000743ac6616ec6ef6ed0740001b07ca7cb0dd6d63b74980740ac0b938f60b7442cd3e1747, 0x7d73822092424cc04e0001b06706580e811e4651410004250d87f814176f7510d800042566b6523ce4107f805671076f7760db79e7b631a0c67d57527b37530aa21052a1410002fa0c60c600075b0db24f7fa0e90e83350db00038810367f652, 0x7771ed03565b7393cd4400d80294ed0d80002f41b40d80001b042566b65217f18d2ec61157a7ca7cb07c24f7de41a04e65070f3660e005d04e00057a7de24f1b042566b65217f18d7ca7cb0d816144f19304e40c1671410563117cf7847af7d0, 0x7de24f05d33b1ac4971b40002c22e763642566b65218d17f65877b6503587a91036ad03501375f0780873cd18b0003341b07ca7cb45264a2c864742566b65218d62617f2ec57a04e61138867979d1036ad6583583667ab7a947a0920787af784, 0x7c263f63663a57a6472db4252ec1ec62665266b17f18d0b93345ce0d81b47517243667b605675b0db79d3ce34775231a0aa7de24f2fe3f82253830bd1ee33b52a3271ee0005992011ee0001b02c22e76364257ca7cb7af18b6666791307ce73f, 0x45a0cc80f32733b73b75373f19622d0a53a25282fd0001333d17f122d0003660bd20933b8103272190002c72c864a2010001dd60938f1f90000746804981b07ca7cb3ac6996615676ef6f83a881b2d30ac45260b57c64a38f5a75b52c22e72c8, 0x34500061e2e14946145eb2e345262b3350006277ba4116091b030f60d80d5776822e12db64230f0006646271712cf2f02d057a3f52db2d661a6392d730f0001b07510563667247a57d93ff75b31a0e93c57b67527ca7cb3ce3470aa3ef219383, 0x33440317d62730f3fd4aa2fd0006275dd5ea6805a77517243113667a575b31a30f4b46837e06882db60b60d5e564200560506f2d30fe4ac0e93353612bc2c000d30f0001b00563342e362a6143451153dd3610007bc5d062a2bb0881b05cf2bf, 0x7510563470aa3ef21938345a0cc02880f73b3270280003917b675202852822530f4aa3992db7bb0280002e42e27e93990003735dd3875bb3910005dd7e92c263f2e32e02c45763730006276267de3610001b03667247a57d96527510563ff2fd, 0x64760b64a61e38f2e95a70cb03d3342c42db63a6261ec1b41b40001ee0744981b07517243660567a575b79d65266b7d931a08a18d0e93c52fd3610283345653fd2cf0cb60b38f02800036679d3617247a575b31a64c1b07d97b67527ca7cb3ce, 0xb90280000746801b01ee1f97e60ac60b38f5b52d37ca7cb20102857a0280001b01ee0746801f97e60ac60b38f0cb03d2e23342e45a72c22d34987ca7cb2016476332ec62a0281b40280007ac0746801b01ee1f96834987ca7cb7cd2d30ac452, 0x2ca1ee0006157bc7bb7ba5f77ec2d46201b400063663a2c30d80001b07c24aa6422dc5a70452c32da63761e2d42d960d0280740001b07ca7cb4980746801ee1f96837e62d30ac60b38f5a70cb2c22c45b563f2db5a86270285f745263663a0d8, 0x7337ce33b1ac30f00065070f72c3583667ab78865874a7797847af77705608803403578f28b7d765f78075f23627a01b7dd3822091590082fe3b234d3773bf2a12ab5190de2211ee2fd0006806836846862cc7c157d06c2d36885dd2c25a6630, 0x8102441f200067d7531ed81042b22f19744a22f00079d7247107657857cf1306667b17ce7af78a33b73b73f2721ac04938336d76a67631b30f3a376d1bf3651803b000066b65236e38b78b14531e3a30007af7867ac7841aa1a973f7d2383374, 0x65266b1f209417f7847af78677b7d87d07777d27d73823b91e81ed32a7da1ab44308c07b41a30318c1f200066b65264719417f79d65809407a57a1b03117b601475b05675231a7df1150e91613df7f87b33a20a53f922f81333b1f20bd292383, 0x64a2d42eb5a30740004a50027bc1b07ca7cb4a22bf3341af62a7bb7ba57a6474a82ec4a70742db2e462e6152dc0d81b42ce22f0740002db6472ec4a72e45be2d95a760a2c22cc2fd6263b01f222f0006472ec62062779d2e407c2c165807a7a5, 0x7ba7217be7bc62a7c48224b80412922d65f75a32d52c63196462ec3b30006ed3ac7be7ed7c17bd7c87c96cb7e37ca2935a52c02c17c22920000747bc5d01662045ea5cd2c069c7c22eb2c107c1b40007ba1b07ca3347cb4a24a50020742c7201, 0x2c03a65742dd6256275cb3e560d60b2d140700001719e3e50003663117247a275b31a66b7b675279e7510360092c17ca6c96cb15433b73b4540bd28f4724a342f7b319e01e17932037837c24c2512a229c53f19e0005a54a02c07c23bb0007bb, 0x2870d026d2097da31f17a25a25036f5427db2487dc43e0007ac7f66667b16797ce73f05708906d1c71e11d14224430005931b03937517243113660567a279d75b65266b7d909431a1944051060e918f13307907231343e0006ec3ac5a15a82e3, 0x2da6b97bb6a93932e12ee5d644a0002c181c2dd2ce61f2d56276251b03ea34834c2e36ce6a93931385932ee5a760c62b6b92d148c5a62e643e7ac78465266b7d944373772c7cf77f7866587773927d77d27d07d865b73905873b3b915038227a, 0x7fd4cf34e1471515181510002cc7bb7b848c6ec3ac7ac7847d944373772c7cf77f7866587773927d77d27d07d865b73905873b3b91503822850d02097da31f4564430007867ac66b6522c527124b17a36f7db7dc5492594560005e62df63f5e2, 0x5cb5bc83161f2d57cd43e44a30d3fe2c57b860c6495e22cc2d148c2ee2df5f52e462b4437517243113667b60567a279d75b79e75265266b7d909431a1944051060e91157f91741330790727f531338317821e4601827b37f823b21081228f472, 0x30a1a10ae66c49a1a10001510092c14070367ca6c96cb6cc81c2dd2ce5cb83161f2d57cd19e0472f95bc6276251b044a63f3fe2c52c22df6496022ee44362d62b2e41820004070366ec3ac7157c87c92c11b07ca6c96cb6cc81c2dd2ce625627, 0x3d6b918234834c2e36ce6a93935932ee62b1a173772c78613a0d70b50470000092c18310367ca6c96cb6cc81c2ce19e0472f97ac7842dd62762537b65070f3587ab7a912d7880fb3927d72851d278f03526d73467a65f20a2282f273328751e, 0x6bb13a0001e082b5eb0d70005e95ea6b91b02c10b55782e42e25cd0b50002db2dd5bf0b50000476c87ca2c17c900907c7c82e47157175b96942dd6977180470000364071510092c11b07ca6c96cb6cc81c2dd2ce5cb5bc83119e61f0472d52f9, 0x6f16ef6f013a0007c907c57e7c72e92c87cd1020000475eb6ba2c17c900907c00d2e42c05a85de2e21020b57ba7bb00216607362857e7150537c77b82c85e60852e621760c2d36470d72ec13a0d70002ba5646466362c363a2d35a92c57b85cd, 0x19440017e7b37f823b21021f28f4724a35251a100033460c60d0305f87b82e81385931821820006811820dd3345742e96db6da5a36d92c82c66d71820000dd7ca6d85652eb5a32c86c86d71820002ce2dc5a81510006806837485de3ac2dc3a8, 0x7391180fc3b932a1d21e849c1e00000475eb0d71b06b95745651515bc2dd6806dc0364b413a6886837bd3341023b56272cc1822d461f0307b858a2e86492ee5bb5932d55706250c97517243113667b60560787a279d75b75265266b7d909431a, 0x43b1020007ac66b0476800d71b06dc0364b457413a6885eb6837bd3342dd1023b55651516272cc1822d40307b858a2e864961f6521945932d55707d90c94947860901e037b70f3587a965803505640630d0007ac78472c7cf77f7773927d77d2, 0x1826806832e33ea5d05bc6f33ac6f23a86f01a10005a15a82e31820000470d71b06dc0366806837bd4b45eb3345745652dd10213a3b56884941516272cc1821a17ac78430d38873767979d7883927d23587a965f1d21e803573375f08c06e, 0x1b02097ac6806835eb6b942e0242662cc2a143e7b82a01ee50c06f1ee00066b6525ca5c815117f2294ca43e00078f66b65260c60d5f806f1762225f34ba28b23626d2665247c121206c2660005992662660001d206e42e4070005dd5de1a130d, 0x17f18d2374c91ee0002322da7b84374430005d062e62c2662872e82360de57d2322660001022e40476800d71b06dc0366832e373262e5bc26628b2362dc0de58223243e00062c62e2b02660007ac65213166c15900803575f4071d31ee1ee000, 0x7841021820472e40c96800d71b06dc0366834b45eb6b938873767979d7886587773927d77d23587a973465f78f0350ba73375f38230a08c05e20900815966c31036736234d1ea1cc3773753171611ee43e5de6882db2664431d76266275a0229, 0x7867ac78474178936272c7823167da3160001ee7867893b97ac73b6666587847410d71b020966b6521021822e40476806dc0366834b45eb6b900815977b05631065041834d65f5a75a03bf2c243e63f68826608618d2373ef3620007ac66b652, 0x2097af1ee7ac66b6521021820472e40c96806dc0366834b45eb6b96667891ea1cc75465873b36272c37500805603564c43e08c05e5de6882db4432666266271d708617f07a5a03ff18d2660000bd0bc7da3620003167ab7d20bc7103160001ee, 0x66b6520471022e40c90d71b06dc66c13130f38138233e3161613741ea1cc3623753171310007af7ab7d278a7103740007ac65213166c7af1ee78633e38138231637436f04676d7db3bf3501fd3962663160002667ab7d20bc7102660000d71b0, 0x1a1583b439e34d3160000471022e40c90d71b06dc08c05e3d72660001ee7863747893b96666580470d71b06dc1022e40c91cc1ea7af3823817ac66b65265072c37565f00815903478f31731038b16114334d1453bf7dc2661430007af1ee7ac, 0xd71b06dc3743813826667891ea1cc3b914377b7d832a77f7da1180ee1ab2663033161fd15838b36039e01a36239b3d726024d08b50314300078601a00c39b48626036200034d37136000066b76d1583601580007867ac66b65235734f1457db, 0x53b35b0002fa75a2660007af7ac78470f71066678a35b1fc1430007af1ee7ac7840471022e40c90d71b06dc1311431aa7ab73f7d22723687cf1307b104933b73b1ac38336d76a3a376d1bf3651801310001317af1ee7867ac7840471022e40c9, 0x6dc0366834b45eb6b91310b338c04676d3bd34e3bf35e66c31e1437777d77d265f73b3b939b7541501fc26024d01b35a38264c75f0441ab7dc1180ee26626c35d3951fd7824b22c21a15de68824a7b82992485e635b21760a1310002502a127a, 0x863622da18206d17636c36c0006275821513620002c882a61f35a00057a3f52c840a2660006804b46881826835eb1b06b96dc4122c21a15e62da2176275b41512d357a6202c81430007af1ee7867ac66b6527841021820472e40c96800d71b0, 0x56835a5932e807318d1826f16f03a83ac7d91ee0866253622da06d7861e037b65070f1126580fb0780583cb3ff16a1ee0007ac6521310475eb0d71b06dc1022e40c90366806832db1432661515bc66b4b46887b84ac56835a5932e807318d1ee, 0x1310471022e40c96800d71b06dc0366834b45eb6b96882db1437b84ac5682661515bc2e335a5932e82ca07336c5a760c2c22d41ee63661d2ee1310007ac6521310475eb0d71b06dc1022e40c90366806832db1432661515bc66b4b46887b84ac, 0x16c14300018d1761ba36c00066b6526804b45eb1b06b930d6881826836dc5a74121d71767b82cc2325682661515bc6f135a6f05933a82e83ac0737d918d1ba1ee0005eb1b06b930d1826806836dc2e31a15bc5a74122dc1d77b82662321a1000, 0x361022e40c96806835eb6b930d2db1317513663117247a279d1ee2c21a175b31a66b6527b67520564b46881821432667b81514ac5bc6256f135a5686f05933a82e82ca3ac0736367d918d24f2ee36c60c2d461d07844f7b37f823b28f4724a3, 0x18230d6882db1317517243113667b60567a279d75b75265266b31a1a11ee2c214324a7b80e95e62da4802176266270735d060a17f07a18d24f2d33ff7fa6201610aa0c62c87b37f83f857a21047222552a3833270bd33b0470000d71b00476dc, 0x5d916c0007bb7ba7bd1b47c87c90741af7217be7bc16c64a1a17c469c8226df16c0005a15d92d53bb1a10007bb7ba7bd7c87c97bc62a3b35a15d92c63bb2d56462ec3194b60472c07c216c0000476805eb0d71b06dc6b90364b46831022e40c9, 0x5df63d7b82db30d36c0005cc2da2cc5a930d0008223192ec4c71ee0001b40747bb7ba7217be7bc1a15a17c469c8226df1a100064a7bd7c87c97be1382d56e260a4b82cc8226202cd0cb4a07c31a10007bb7ba7bd1b47c87c90747bc16c2bb2bc, 0x1af07416c6472ec4a72c07c20d80d71a12cb2bb7b85ec0740006ba2c17c67c97c81a10000741af7bb7ba7bd7bc62a1b47c87c916c1a12eb36c5a15bc7b92bc59e5b92ce16c0007bd7c87c97217be2bb7c459e8222d64b84b91ee2c65aa2c1059, 0x595a52d66496372ec1b40002bb0741af0595df63d7b82e25e162e2e11b40002bb16c2c02c17c900907c15e2e22e42e52c359e63863a2d52cb5fc5ea7157c81af0006472ec6444a72c07c22c107c2e42e95b957e2dd16c0007ba7bb62a7bc7bd, 0x9f45a0f75263b300079d5685f45bb0f280631266665266b65819116917608f06140939600057c5762c782b57a61d2cf3950001b04aa2e057c5762c712357a5f42cf2d06253710001712e062757c2cf2c757a36c0000742bb16c1b47c22c0005, 0x5d31122375b80b33b73b31a0fd0fb75367d0bd0f738380f22a0f20007ba1a50092bc1b080666b6521760f266679d3124091673b331178477f0ee0fc3043b30007ba1a50f26666588063ce22375b77b80b33b73b31a2fc0fd0c20fb75367d0bd, 0x140c231a09f1703920c42104535260a832733b0a800066b3417b30bd0a843345a4530aa17000075b31a11f65805677b66b6524091743022fc09309f3147b31611703c60f70007ba1a579d0092bc1b00f280631266665266b65819108f3b3, 0xc43f44534810a406700001431a0d13920c475221f2104cd4ce4531840a448131400066b33c7b34a314e18c4e10d100075b31a11f64c6580092bc1b005677b3ce66b6520c20f70690673e00f35ba0a87522fc64d3921740d17b314e18c4e10a8, 0x2bc1b04aa3ac20d6613897ba80e2e832e0f25ad66b6521691911a579d36c65808f06106731178406d77f0ee0fc3040670006586520092bc3bc1b07ba3ce75b77b05664c31a0e911f0a88080690673e01065ba01431417416e2fc40c170210184, 0x77b79f67267b3207a07a13332fc04a1fc37e0bc0a438504a00072464d7520ba32632b1a91ad1fb1ff3550a40000092bc1b04aa6613897ba3ac20d80e2e832e1a579d0677247107cf6667b17ce06d0e805773f0930981ef8083d30f8067000009, 0x79d4250677106667b17ce0e811e73f0930570981ef3d306700079d2d75ad42566b65216919165875b08f06105609231a0e911f1063e00638080f70670000092bc1b04aa6613ac20d3957ba80e2e832e5683891a579d39606764f7657a465875b, 0x63d6417ba0050095e35df5a62882bc3971b04aa3ac66138920d80e36c2da27810f09e2e85a95682c537104a61d2d75f42ec5ba06765070f72c3661830fb02705d06d3040270000092bc1b042579d0673117cf78405d06d77f0ee0fc304067000, 0x5e95e32c61ad0006496372ec1700000595a50f25df2ce6f07b810b6ed0f700002704005c63d6417ba0055a50a40a86dc5ea2572743284942786370f200005c63d0270a46947ba6976c84947ca2630a80007ba5e15ec2f86b92570a400004005c, 0x6587b879d7a531206165266b1761691483143117af7d07493822202113f13140007a565266b16965879d06108877b75b79e0574087b631a18c7520e91157f83dd0fd09f7d53f17538102112133833140003ac6ba7c61ad6ed1956f01ff000, 0x21f0572084493950007b86f00852cc6ed0306804b432b2d468c68a37e0007b860160c31470f7247107656797cf7b106d0ef3af11465266b0890573dd1761690e921d32b0007b865831465072c3587887a606f05f77965266b035176169148314, 0x7887a606f05f77927f77765266b12619117602c4eb02c0006b98237c22d66173953142d15fa4946423b365072c36675d31400065879d7a53123b33b300008f0611263b30006b98237b80303145fa31400070f7247107856797cf7b17af06d78a, 0x3d81260007c21b45763ac5670746f37436f20f72dc68d00d7b85ec5c56b969c82237e8231ee2d22e957b62e2ec3145a360132b10a5a449464202c70f7247107656666797cf7b17ce06d3af11473f0891e61d63d802c0006583b365072c358366, 0x1761691b33117af7d07493822202113f11b30007a566b6526586b982377b75b79e0887b680731a4087523c711512a18c0ef3d87f87b37d51b319c1fa2087532ba1b30002ba51c2ba00070f7107656666797cf7b17ce3af11473f0700891e61d6, 0x2c364202c0007c21b45763ac5670746f37436f20f72dc00d1701ff7b802c5ec5c55b16b92cc8236075ab1952c62e95a35da1261b365072c3583667887a677928b27f7af78f26d74e20a23622151b02c0006b982312665879d7a506107165266b, 0x2221760713f132b0006586b98237b865072c3583667887a605f06f7797af65266b78f03574e17616920a75f1480552214493140007723192cb1ff0002c105963d2db0e130d0f70001b474300d07402c2c10595df63d7b80b95e102c00002c2e5, 0x6b98237b865831479d7a51b306107165266b1761691480a03117af7d07493822112203f10a00007a565266b16917665879d07106177b75b79e0880577b631a4087520e918c8087f87b30fd2087d54497530a081038321332b0a000066b652, 0x7220f70002c00477c20a00006ba0741b456700d74357602c6bb2bc7b86bc5ee6b969c0f77c25aa5e82c32f863d2dc1ff2d42e982782362e5be2d26240a070f7247107656666797cf7b17ce05d0ef3af11483973f0570891e63e41c706542602c, 0x2e579d7a531208f65266b1911761b33114157af7867777d27d016818c7497d873b3b938228b0d025c7da2750500440500007a566b65877b75b05f7b631a4097521687f87b31fa4a321f2082ba3f732723a33b3830bd1b30006ba20d3ac0a0059, 0x23522a3d35211970500007a566b65877b75b05f7b68074774097520c80b01681653f77f82182944c60b00002fa0c80c800065072c3583667887a677928b27f7af78f26d74e20a23622151b1b30002d63956172d105065072c36675d050000658, 0x7b95bc5a10743ac00d7436ec2bc5ea6dc5a41c05ab4940a40301381ee2d22ce3e65e62c157b6422ec2e50506012d11266176581b379d7a531208f65266b1911764170b03117af7847867777d27d009105574977f73b3b91ed3820e711d28b26d, 0x5bc5a10746940500b08236081c06b92ce6975ec44d6a41e916c6a30750500007e963f10b16c0002bc2c000d10b0001380b007c2e91ee6b95ec2c86476442ec0b00002d21382bc16c5ec3bb2d56b92ce1ee57b2c62ec10b0d82c00b000002c5d8, 0x2e25e110f05000002c0f77b805002c00002c7b95bc5a10746fb6f305016c0b027d3ac6f23a86f00500007b96e216c2bc68d5ec6b98224b86804b46830c06fa5de5db6f92c06f76f416c0007c900907c00d56f7150cb7c82e274816c00002c7b9, 0x69c2e93192c92cb6460f700000d0b05ec5ee2bc0f70006b969c1ff2e90b000002c62c0746f35a15d45bc7b97b85d80500470a07c23ac74310b6ec3a86f25ec6dc6f08228232d230157b0500000507e963d2c35e16352bc2c815764a0500002e1, 0x1b40005ec5a74216496392c52e26311b30001577b86ba6bb5d17c616c6df8223997c24aa2c05e016c00069c2bf2e92eb8223196444b86a74b916c0006ba0f76bb7c65ec5d169c2eb2e96476442cb6a77722bf8224b94b81570000f72bb5ec6b9, 0x1952c61ad1ad00016c2c10e17e91ad0001ad2c32c264216c0005665752d21570005a05bb2d20500006ba0746f302c62c0501577b86bb7c659f5d116c3ac5677435766ed6f26f01952e964969c1381b38285b03992ce1b45c402c0002c22e0641, 0x5793196e52cb6e36468272d725c0006ba7c62bb2bf5d21e62184b62c07c22c12e407c2180005d74a43992180002e92c65d71e600069c1385a01b300002c6ba0746f35677435766f205069c1576b91ad6bb1ad0001ad6dc1ad00000d3ac6ed6f0, 0xf75ec07c2bf82256657530127d6e56e34b86804b40c05db2c02c17c21b30007b82752c10a45e163d2c33010007c20f22c02750006ba6bd7c62bb6e62188225665751576df4b825c2e92c607c6155a32d48272d05c32cf6af5a57c22c025c000, 0x1b30002bb25c2c100907c7151a17b80f725c0007c22c05a50052d62d463557962f2c34945df25c0001ad2bb02c0745a52187b80f75e162e2c32e163d2180002bb6ba6bd2186be5665752d06bf5c36c12180001ad2bb68d07402c6e61b325c7b8, 0x7cb0dd6d68313b764a2ce3f51ad0006ba02c1ad5a15bc0501576b920d3ac0a07222c32c264002c00002c6ba0741ad2bb1b369c5ec5ea6df5d27b88222185e07222c21ad0002c07c22c139907c2180001b31ad0742182c025c7c25fc2c12e207c, 0x44d57a7ea0307cd7ca7cb2dc7c215e01862e62c0ac6835f73bb3bc0502ce22f0ac0007c263a0b93bb00002c1b00745a15bc7b91ad5eb1b37b86b937e7484940475e44aa3b30007e94946405e62c437e0006806837e25ae6642ce1b30001b07ca, 0x73b75b79e33611f0e964c65805677b64100530209346e41f3c62782e81841641893e602b14e40302b00013f4e63e60007c106c6641b07ba6fd5a40306426432c22c46611203802e858d32e1232e95d66376b92d85a63dd0006800747b802c1b0, 0x79e33681333b0bd38321e73b7fd4a347245432666c32066b11f0e965805679d46f6b924d2521fc1fb7b316101e17902b7fe39f01c39854724826504c4ad1961c84837cd0ea04c0000277ba05c63d0401b04aa6613894942ca3dd37a7a266b161, 0x79d73f81332679c33b73b66c7524540bd4724a33837fd21e04c35534e14501c3693543630981ef29e2a43d35150932103027b37fe01e81104c00000500928805c3970277ba63d0402bc1b04aa66138949410f2ca3dd37a77b7a273f79c75275b, 0x79d65808f33c3417b34724a375367d0bd7b538536779c1b975201e36b80f21e17923e37c3f731203f1c06ec29c45a51503f00005c3970277ba63d0050092880402bc1b04aa66138949410f2ca3dd37a7a266b65275b79e33611f0e965805677b, 0x37a7a265275b79e33611f0e90092bc1b065805677b17403f3927521aa21021f18973b7f873a3277947b521437281531d3670931fc3a946e3540ea1c73d303f0004724a37534be5261676ec18900077b7a265279e7f917466b19175b33664c, 0x4c03f3022fc09346e2e832e5d61235d85763ce3bc16433c3417b367d0bd7b502b36779c1b902b0007a275b79e3360092bc1b065805677b39221021f0c41644a314e52416400066b73b7f873a3271613723c60bd18416418916400013f4d2189, 0x930571ac0981ef8084724a366d0493833d30a338136d11f21067614431b32c1741a901d4be39d1470465153652a402b00005c3970277ba63d0050092880402bc1b04aa66138949410f2ca3dd37a3ac6b964165875b77b05679e3360e911f7a2, 0x20903f80e36c05d2612552803045441ca00a3d444919c02b0003ac6ec1202e85d65d812303f00005c3970277ba63d0050092880402bc1b04aa66138949410f2ca3dd37a79d46f02b7247107657851306667b17ce3430e865233b73b73f667272, 0x928802b0a40a86dc5ea25727432849427863702b00000500928802704005c63d6417ba2bc3971b04aa6b966138949410f2ca46f3dd37a79d02b3117cf7a47617777843433b973b77f3922957d126d0d00bb7396650ee0fc7d72f238231f150, 0x5ee20157a44d0747ea04c8311ad64a0ac2dc7c215e3e55f71470006476336352e15d60a82ec2d75f20ac0005a75a02c22c42ee15e62e0a800002c1b07b844d57a7ea5ee0746800ac6352e149462e6832e202b04c00002704005c63d6417ba005, 0x1d21ca05809405d7d07390fc0ee1500d04933d43827f506620922724244b39d00070f6666797cf7ce7f373f1de3890005ee32c63c4aa6372e15a75d62d72ec5f23360002e23e55f732c0003ea4aa15e2dd6152fc00002c3b31b07ca7cb2bf7b8, 0x7d960960b5f27e71942cf2ec6256155bb5d638965839d3113663db75b79e05609207841031a34b4007d58151151067f14591e225b48a3360001b04252bf2ec5bb3896585d67ca7cb0dd6d63b75ee7af7847f67617777d27d773772c77f73b3b9, 0x39d0007e96352e149462e6832e202b3360003b302c1b07ca7cb2bf7b85ee20164744d07483164a3367e96350ac2e12d90a80ac00002c1b03b32bf7b85ee83164a7ca7cb0dd6d63b714720164757a44d0742fc5a71383362f96374252d765266b, 0x2dd22f7eb5f76202d422f00068068357a7cd1b07ca7cb3bc0502ce22f22f0005dc5dd2c214700002c1b03b32bf7ca7cb0747b85ee44d2017cd57a6471470ac6803362fc5dd5e42e149462e6832e939d64a0ac0006236aa6ab1dd5c22d9253609, 0x2c1b03b32bf7ca7cb0743362014a42e20c93360000ac02c1b03b32bf07457a22f7c22fc2dc2c32e15a66143422da3360004aa6422fc00002c57a1b07ca7cb0742e22dd61503622f22f00022f62e22f00062c68068302c57a7cd0742dc7c23bb, 0x747e939d5a63a92c46405a71362e157939362e2e92d72e26373f400015e62e2e163563a2c73a90000ac02c1b03b32bf7ca7cb07414733639d5a63421362c44aa3bb0b92c76353360006405a70b95e53971362d71360002c32c264039d0000ac, 0x6cc81c2dd57974468113860b3e50175c75c93db0170001b07ca7cb0dd6d63b76c90362e26cc81c2dd6155be1ad32c32c0001b02bf4aa2fc41f2c341f0005a641541f0005a71b07ca7cb5e52018316476372d74150000ac02c1b03b32bf7ca7cb, 0x6db6da57968161b2f94312dc44a0001b07ca7cb0dd6d63b76155be2dc20183143d44300002c3b30ac33641f3f47ca1b07cb6c90dd6d63b70366cc81c2dd07432c2bf03d0176ce6cf3996155be1ad3e560b43e0007ca1b07cb6c90dd6d63b7036, 0x7cb0dd0743b32bf0ac3366c96d63b73f441f03632c6cc81c03d2dd43e4432c37ea6252f92d08315c90ac0007ca1b07cb6c90dd6d63b70366cc81c2dd44344a3993936cf6ce4430007ca1b07cb6c90dd6d63b70366cc81c2dd6d932c2d7443399, 0x74322f7c23b320157a2dc10f1ad39122f00000502b10f2d42cd2da62010f0005ee4a47b83b30000ac02c1b07ca7cb80e5675763bc7433ac0743993360c920157a3912ce0b922f66413e22f0001b07ca7cb1161ad0360e17e933600002c1b07ca, 0x2e93ac5677435763f43360c92016472cb57a6b92dc47e3bb2c35dc43e00022f69c0ac02c1b07ca7cb80e5767c23f42dc57a2015aa2d42d66643f400002c1b022f6b90ac7ca7cb80e7437e939d10f5e33f40000ac02c1b07ca7cb80e5675763bc, 0x6203e12db00504c0000746f302c1b07ca7cb0ac3ac5677435766f222f7b96ec3a820d6f06b904c5ad2c813802c0000ac5767435673ac02c1b07ca7cb07480e22f69c2e93f43360c920143e7e96350b922f00022f02c1b07ca7cb0740ac80e69c, 0x3113667b605607875b0db79d75231a0aa24f2fe3f82192253833f40002e30477c233600002c6472ee0ac3bb6332e322f0003bb2e72dc5a76402d71554940ac0002c82ea64a0740000dd1b06ec6d61ad8313ac3b75a864a2c43f51517e96402da, 0x7af65266b17f18d6587617777d773b3b926d27f43e65072c6ad10307878f47a2033cd22120a0bb73402951b38223743e0007617773b973b7d27847af79d77b7d80d008607677f7da41a7390ee66c05e3e932511243e00065266b17f18d751724, 0x1ac3f838322518b0007847af65266b17f18d2ee7617777d218b73b3b973772c77f0d00860767d87391137da3cd66c10332518b00065266b17f18d6113f47af43e70f7106797cf13044308673b41a76f41a00007607838873472b0be443000784, 0x64a22f7cd2d43360056336355fd2db4252ec2da2d741265266b1ec5c85b418d17f41a18b7517243113667b605675b79d7520db31a24f7de0aa2fe3f821922538322f00065266b17f18d7af78418b70f7106666791307ce78a73f08607633b234, 0x5822f0001b07b904c5eb22f6b904c0001b002c5eb7b822f5a85b65ae2cc0856ef5c80283a82e073772c3117cf3ac5dd5e47ac6582e165266b7d905807a3345cf17f18d3ff08622f0001b05eb7b844d7b902c3bc05007457a6473912ce2ee664, 0x5f42ee3cd00042566b6521947d917f3cd75136622f79d22f0004257af7843cd70f7107cf13034778a73b21f2342104a34725243cd0004257847af65266b17f1947d96587617777d73b922f38873773405609278f0ba20a3823f02423cd0007df, 0x4257d97f011e3c645300079d0861b042566b6521947d94436706581411877b118a0573ff44a0000940584004430001b04256527517243113667b615475b05609234775233b31a4050e90bd18a17d3c638310e2332254604c43a243e0005f6, 0x1947d900562b5b22d73cd48c2d143e7af14165070f72c12d7a974e65805609273478f0ba20a3823f02421410001b042578466b6521947d97ca6c96aa6ab6cb7e27bb79d33944a17d1410940584537107d277b1d21e21ca77f0fc0ee113491141, 0x1b07b902c04c5796aa7bb7e23937431b32c66ab6c91ad64a6cb5a82ee1512c47e939d6402e162d62b2e20746370053e122f1415bb6b904c0001b07b91b35792c67e27ca6c96aa6ab6cb15139d7e97bb2ee5a82c46402e162d2e263742566b652, 0x8157d534b25b25124c1d21e24fc3cd0004257af7847d07d73822092423f033900042565070f72c36612d7a96580560927af73478f74e0ba20a3823f024222f0007b902c0743366357e939d2e11415a62d72d15f41ad0007b86b95d61410007ca, 0x2cf3e11ad62b22f79d3f06707516581876667b17ce73f0790570981de1e145342608322f0006aa6ab4257d966b65219422f79d7bb0940584537103393113db75b79e6137d53cd1ca3f000079d42566b6521947d909405845371033931175b79e, 0x2ce2d50cb3fd2dd5f57e96352ee2e161444a0003937bb1ad3db62b5bb6b91022c32e15a65e27e92d72c404760343e0002fc10239d6405e22c41020001b039342566b7b904c5c25792c664a6521947e17d902c2ee7ca6c96aa6ab6cb6237e27bb, 0x73b3b978f03522820a75f3e807745f0000570567b165845d00022f02c1b03937b904c5c25792c664a2ee7ca6c96aa6ab6cb6237e17e27bb31143e74645c43e00002c2ee5ca44a7b85b260d2d74565f545c0003fd2cf0cb60b38f4560002cf2d9, 0x46400079d39342566b65219402c2ee7bb7b96707516581877af7846661307b17ce72b78a21073f73b0570980bc76f4724533833090830be66c3941bf36529e4607462261f82a85164600000571ad0791de62b4261e14600007847af7617777d7]
private def sub_c_0_6 : List Nat := [0x4257847af6587617777d77f63b94645bb6b96a748c60c4650003db7af07805678f22820a3e84640001b045d43e22f7ca04c5c26c96aa6ab6cb7b95792c664a6233937e17e27bb45c46445c00039342566b65219445f70f710679460453094, 0x7b904c5c25792c664a6aa6ab6231b03937e17e242565266b7d919443e1ad73772c7cf4600580943391ad00043e22f1b039342566b7b904c5c25792c664a65219402c2ee6aa6ab6237e17e27bb45d45c6201ad62b46570f7106794604530941ad, 0x5873b3b91ca38215026d0d020917a7da31f36f66c1ab04676d7db66039b7dc24c1fd1fe24839e33e12910425848519f1dc3e835d0264895495ca2711290002fa02602600024873b3b926d7b92c662028525954950148926e35d4ef129129000, 0x6aa6ab7b938b01c3a137712478f20a65f26d45d5792c664a6233937e17bb45f0775ca44a3e87b85b260d21632f19f0007ac66b7b904c5c25792c664a1b03936521947e17d97847af6237e273772c7cf74977f7867d86587777d27d065b7390ee, 0x7b95c25792c66236587617777d277b7d773b3b965026d03478f03578020a75f01b7dd3821590083b234d3bf29919f6202852282aa51219f0007ac7847af7d77d277b6507617776583b903478073b03575f01b7dd3820081593b234d3bf2995c2, 0x19412945d19f70f7106666791307b17ce7f078a73f27278633b73b0981ac04947238336d76a67631b30f3a376d1bf36529e1337462a81f85611290006797ce7b170f6237bb0791de1331060c514456114c4000834263ff12a1330007ac7847af, 0x7b95c25792c664a2ee6237e17bb2cf1333db5bb6b90cb2d160d60c1381330005b25a613839d0cb0470cb0002cf31102c2ee5ca44a7b85b260d1d54565f51330007ca04c5c26c96aa6ab6cb7b95792c664a1b03937e17e202c7ac7af65266b7d9, 0x2d76370cb0006cf6d03367e96d114c0001291b07b902c0743367cd7e910f6352db2da62013300004c7ca1b07b902c5796aa7bb7e27e13935c26232c66ab6c964a6cb2ee1ad1291336203db6131432fc6372c31290001432e27e914300002c393, 0x63719f2d92d75b25fa1ad0cb0007b86b95ca5a02cc2d95b61ad0007ca1b05a06b920d5eb3ac6c93ea6cc5fb19f00064a3f512902c1b013333414c6ce6492ee62b04c7ca6273e15ca7b820d5eb3ac6c944a1020cb6cc5a82c32e12c47e95fb047, 0x13a0007e96352da1d50005eb6b902c3363916352da1330001330cb5650cb00002c64964a2ee13362b3341b00cb7e92e16356402d55a82c43ac1ad3a80cb0006616ef1ad0000cb64a3f512902c1b013333414c6ce6492ee04c0477c263c2c32da, 0x65217f65807a2bc00d7d90580e63ee1f52290a936f40204676d7db39b7dc01b1fd39e0a90005797ba0027bd7c80cb0007b902c1b004c1290cb2c883157a6475eb7b86b95ca1333341d504713a2da0301232fc2cc5a057c5ae2d904c00013a5a4, 0x5cf2c86476356331d52ee4252ec6275c861965266b1ec7d96286c419d0a917f1292d76bf5a760c0f110018b10736675b31a4630e90a90006c16c21290003117af72c7cf7d27ac78477f7397d77377867773b932a7d078a7da66c32538220966b, 0x10700079d2c37517243111f080708f0947a535265266b0e319419180831305710000000900507c2e27bb2db57e2c86476352c32da6331d72d760b0f10002bc0090056ba6bb7b800d07c71e7c96bc02c6b97e939d2e27ba7bb0cb7212db71f57e, 0x62b57560b2de2e02d76235ca38a1a55f979d6bf6c160e1007ac7af05409078665266b8391941911077cf7496587777d27d07d808f73b3b93823130d023c2207da3fa4571ab1a406643f04c0007ac79d77b6667b17ce73f0700891c71d61e1422, 0x1070003196492c61000006bd5af6be0f10001b05e15a90470a06423ac6ec5e638a5a40d70001b08225664b91234b80d75db0740007b902c04c6ba2bc6bb6bc00907c00d7b80a00a956f0f163d63e2c36355a95e62c80742e764a64957e1387bf, 0x1b06ba04c0d77b820d0f13ac1330a05df13300004c7b902c2d71331382d964663a2c65eb5a47b82f11330001b08225a81076ef3a83ac0a05db63e4b82e76e36e65756e51330005a81b06ba5ae6610a05a570a63e7b82e76bd5756bf2de6c15c3, 0x1b004c02c0742c363d63f2e30a059e5b93ac7431516ec3a86f15a41ad6f00740001b004c02c0740d73567430a063d63e5e12572de7b827d5c65a82e007400002c04c0741b06ba8227b90d77b87c60f11001332d77bf4c72ee2c664a0d7000, 0x740c06ba8227b902c5e16407b87c620d0f15df4b81003ac1094b92751e92d72db69d2c664a61b2ee2d05751090000741b06ba82204c7b902c2c30d77227b84945ec2047bf4b81002ee4b92c964a4c72c60d70000a03363ac6ec20d5cd4940d7, 0x6ba68d0740c00d75797bb35600174326b0a06804b82c64b964a1382ee5a81092c32e172262d10a2e20740005e16407b82e00f15c62d01090001b004c02c0d71090470a03361233ac59e5b95663a81511ad57c2d92d56470d70000d704c1b068d, 0x2c11ad5d15d23b33591702c61330002c12e37c210a0000d70747cb7ca6dc04c02c69c2bf3ac00d6ed2c11ad16c35910900007439d5df0d70007b86b95ec07400004c0747cb6dc7ca6ec6ba3ac0a039d7227b86b95ec04c00004c7b902c8221b0, 0x2c343d15100007c3ab2e41473342e213300004c7cb7ca0740d71091332c32c26422c11a100907c00d7152e47ba5d15d21af1090000d70747cb7ca1332c07c263f2c11a100907c7152e27ba1330001090d70747cb7ca6dc04c02c3ac00d6ed10a, 0x7ca02c6c98316cc64a6ce4526135a00172d72d061b18b00004c1092012dd0366bb6ba7ca14703d6c98316cc2f96ce7ea2dc0172c343d1700001096bb6ba1330367ca04c3b52e41475745656cf6c92dd03d6cc6ce57968101764a2f92c77ea2dc, 0x13f4161dc00004c1096bb6ba5742dd5be2016475650362bf02c64a6204523152cc61362b5a07eb60d7e83a67a662566b3892d059f7f63667b679d3ce75b7527ef31a17e7f87b34a328f42f1af00070f3b019d00004c2dd5be2016470366bb6ba, 0x15b08a22f0001090362cc04c2bf02c2167ac7af7843897d77f67617777d273772c49577f7d873b7d01cc7390ee1181503820b33671272160007517243113660560787a579d75b65266b7d931231a1760e91061153c43df17708907e1dc216000, 0x45d06f79d39c08a25900010904c2bf1516bb6ba5742dd5be19d0365656cf17018b6806831af7470b902c5a659f60b2c23152ce1d73bb6252cc5f82165bb2592160002593113660147a645d79d39c31225900022f7f625900073772c7cf312658, 0x365656cf17018b6806831af7470b92016477cd2160822d06252dc3bc63a6047eb7e802808200065810903604c2bf02c5bb6262cc60d2597ac7af22f7617777d245d77b06f73b3b91e81ed65039c03565f08275f73344508c0820003113667a6, 0x2d161b0170006bb6ba5a05a74521702c264a63a5a663f8310b934218b0005be5a369381f64964a2ee17000004c2bf1511090366bb6ba02c5745656cf2dd5be17018b6806830825a05a74523ea3bb08200010904c2bf1516bb6ba5742dd5be19d, 0x2fa1b51b50001cc05e0ee3d52160001b07ca7cb20164757a31173705d72c7cf45264a61e83107633d4a83bb0ac2e72dc6406332c30ac0000368316201382cc3e560d1af0001090366bb6ba5797e23936836812dd6806201385be0173e560d2d7, 0x22e2cf16d60b27f2204ba51b7d90ad51d0ad0005bb3117af72c7cf7d27ac78477f7397d77777377863b932a7d87da66c3250ed05d7d03821ab31f66b65207610317f3c816733e1fe3573161457db46b1373034b136f2161b50ad22951e1b5000, 0x36001139e01100072c7cf3117ac78477f1047af7d27397d77777377863b932a7d87da66c3251b07ca7cb0ed05d7d03821ab73b1503e70865652cf60b2d72d06231da3d543f1cc1100b348a39b2561df0002f41df1100001b020966b112110565, 0x110001b07ca7cb20164757a7cd0283117af72c7cf7d27ac78477f7397d77777377863b932a7d87da66c3257d03821ab31f73b15065b20926d66b6526580ac5a05bb62d25a2871b562761e1040941940ad1df0770263033161581fd24838b543, 0x170001b07ca7cb20164757a0283117af72c7cf7d27ac78477f7397d77777377863b932a7d87da66c3250ed05d65b7d038220973b26d66b0117ba7bb3346ef27a0861123e92926ed8313ac62064a3e17d91042ee60b3e75a02200774ba303175, 0x2c0361330263340eb2e308220157a6472dd0ac45264a0d88312ec5ce0260007bb5cf5a01af0ac0001705d708200010903604c2bf02c1510822e30171705d702600015102c04c10903618b0176bb6ba20157a2dd1af1473bb0b93157eb604011, 0x7e0007373111e07861af00004c02c3b363c2e92d46062cc01118b0007433ac7ca04c02c6ed1ad31511657c0363bc7c22e31700001096bb6ba04c02c2bf0267c241f2fc2e33a61472c33345a63420ad0260003352da0ad00004c2bf1096bb6ba, 0x2e25be47e01701700004c1096bb6ba02680e74302c2e35745652dc57c4523152c762b6616472cb1475bb5a00ad18b2db15133062762519d2cc2d065860d59f1af7a645d0787f665266b36619479d75b09431a0e91061153df08907e30231318f, 0x7ba3345ce2e37c22e40c920164707e1514522cb5cf01700064a0d82d42ec60b5f52d715100004c02c31564a63a0d82d44702ec5f507e00004c1096bb6ba02680e07e7c201714763f69c2c32e947e0c90170007c20267431096bb6ba04c2db0b9, 0x4b40c90472e363f6882db24a2d36266276204522c863663a57a6474251ec48065266b18d17f04e38873767979d1121036583583667ab7a91a647a0927af1ed03573937544712504e00010b2e333402600010904c02c6bb6ba02674380e170017, 0x3668068304781a24a0c95a75a060a2c22cc04e62e62c2fd79d2d35c83731252db6202c86472ec0991f27107657cf6667b17ce0e811408905773f1c77fb1e13d204e0002c407e1250002e32e057607e0002e407c2c11b07ca7cb0366806832cc, 0x7523837fd04745a28f32666c0563ce79d34e3550642b429e14501c23a36960036e5634182061510003b075b7a581373b77b7b675279e31a33b0bd3837fd32666c32066b65265879d1fc34e35518014501c3633690990002e407c2c11b07ca7cb, 0x36901c54d54a01d30216715254003c1df63f6002db1d71760712cc14809900019108f47f1df0002b215263f4c123a1520002b429e5401b50001b07ca7cb3b07a575b31a81333b0bd09966b73b77b7b64547b301e17937c65879e6527d5805161, 0x7b326024d66c35e36901c54d31d54a01d8053021671df32b6001480001b07ca7cb3b077b7b67527a575b31a64c79e0473ce66b65265879d0363208133267d533b73b66c4540bd28f38345a7fd0997b301e17980537c3781511fb26024d1b535e, 0x80bd0dc3413bf23b2102b45181510001b07ca7cb3b077b4747548107a575b31a64c03c29e1481590083bf0dc1480001b07ca7cb3b077b4747548107b67527a575b31a79e0473ce66b65265879d38345a1b937273b03467d34e1fb81233131e, 0x1f73311b524d06400014501c3691df0001b07ca7cb3b07a573b77b7b675275b31a6580560473ce66b65279d3a338b66c14535e8111800642b41567b323a56316120641860006f1753fc1560003b077b4747548107b67527a575b31a0473ce159, 0x7cb3b077b4747548107b636b7527a575b31a79e0473ce66b65265879d14815138345a1b937273b03467d1561df39806434e1fb33136926024d01d54a54030215216706400067d3b077b7b67527a575b31a79e0473ce6581800647b37b53551fb, 0x7c2c11b07ca7cb0c93b077b03668068304781a24a44d0994747548107b67527a575b31a79e65265808506428f73b33c7f877a73a1b923b2101aa7b528e2141590080bd35e63f0dc2b429e2db5392da4802175c87fc6002d06110640001b07ca, 0x77b79e75b0567b631a75209947475436b81006414828f67d1513c10dc00836d3c038345a37c03481223b3b638b34e52c7fe01c29d2db30234f5181c72b12b35a92cc1d11d742360007006400076d0483c015100031a73b73c1b93c1159148000, 0x26024d04676d34601b7dc3776603031fd2481614b214835d29935b5a91cf2da12515227e2201754ba0b80006416002db2d26271520001ea1cc48614800063f23f08b09900007c2c11b07ca7cb0c93b07a565879d03668068304781a24a44d3ce, 0x2510c30002f41b11560001b07ca7cb5a94992cc2d31cc1c262035d2c82b81ed50935f2991480002e407c2c11b044d3110477ca7cb05d1180c90ee0997af3827847d71ab78677773b1503b926d2097d273965b66b6520366806830b83b438e01a, 0x7d87d07777d205d77f7d73b938273b65b7391180ee20932a26d1507da31f1ab0992db1e80b834d3771482da0c35c808b1253d71271cc46b06400073b3b968068308525e2da2f82175c80736002202d061123528b51b27a27e0c315660d780488, 0x7847af7773b966b7d765f03403578f20a73378075f08c05e01b7dd3821593b234d34e1ea1cc3754373d731711716121760022006f1753ed04e0002e407c2c11b06b97ca7cb03668068304781a24a7b844d04e0c979d3b07a50643117847af786, 0x60c2ce1d76252282852a65160640000357ac66b6527af68068306c4377c12c326d63f2f80733e934502924f18d7344bc2370640002e407c2c11b06b90477ca7cb03681a6806830c924a7b804e44d06465070f72c3583667ab18378865874a056, 0x7613b97ac73b7af7847d766b7d265804e0472e407c2c11b07ca7cb03681a6806830c964c31a08c05e32a65072c18331765f03478f16173378001b7dd3822091590083b234d37734e3bf1ea1cc4073d71171080647b82762122a02664ac2dd60d, 0x6a6151121480007af7ac7847d77777613b932a7d87d27da66c32531f2f204779d05d77b38266b6526580b300639b7dc3601fe24e34e33e2601674ae20e25260d1080003b97ac73b72c0da03403578075f01b08c05e34e1ea1cc3d70b8000777, 0x3d748007b0520732fe0e023562c0520007af7d20647397ac7847d77777613b92e407c2c11b07ca7cb0c96581180ee0b832a7d87da66c32504779d05d0bb04e03681a6806837b82664ac2dd44e1081ea1cc1481080007d23d749207b1d260d2ce, 0x7d276165266b7d773b3b906465b7390bb1180ee3822090b879d77b7d832a15005d2f27da31f66c1ab32510806c7c144d26d0992db1e80521cc0b300638c7dc12736076d2483773bf35d29935b5b45a91cf0c31250520002f27af7ac7847d7499, 0x7bd0267c263f0642db7c87c92bc8310ac64a45206400010902c04c0170734527bb7b86b95ee20164744d7c263f63a0d819d2db2da4252ec6276266196280522e43f46110640006582e407c2c11b06b97ca7cb0366806830c90477ac7847af777, 0x5e45a74521415bb2e12f94156375fa6014256cc2cf3e16ce6253f03896580ac00006404c1090177b86b95ee20144d02c7c215e63f01807c2bc7ca57a8316c92dd64a6cb4523151415a06002e143d0ac0000177b86b95ee44d10904c02c7ba7bb, 0x8b7d80d07390ee23f7da11766c3250b800042538977773b7613b926d2857af7847d765845d07809277b78f65022820a65f52044b28723051e0b800006404c1090177b86b95ee20164744d02c0ac10b2e37ca57a1708315656cf6c92dc2c464a, 0x79e41008f31a7d50c332773a81037220924222744b0b80007b675236666b65219433b73b0bd75338381023a2443fa0c30000176b910902c04c4525bb7b85ee20164742538914110b57a2dc0ac0647af7847617777d273b3b90b873772c77f05d, 0x10b7cd0ac68006464744d5a46830b82cd60d60b2cc2d70116372e90b80000ac0176b95dd4aa6805a468310902c04c4525bb3157b85ee20110b57a2dc7cd64744d6276252cc60d2d463742565266b3891916580b83113667b645d07809279d75b, 0x10b57a2dc02c2e35657cd0ac68006444d0b864a57c2e92c42fc5dd5a70450ad0302e138f68362b6014481860ad00004c1090177b86b95ee20110b7cd06402c4523151410b82e12fc74366118b0b80000176b910902c04c4525a03157b85ee201, 0x7a619d10836675b31a7b67523ce32777a73a14828e37252c0bd23b3411560007b67527243667a520f2108161480007a619d76177777b73b3b965018303511775f05e08c23f1080003ac57657c6f13156f03a80b800004c1090177b86b95ee201, 0x3ea2d00b860b10873772c31149505d08b7a57af7847d219915a77f0b40ee09909900064b45515a00010b57a2dc3ea57c19d6587a645d65266b1941911083667b679d3ce75b75209431a15633b73b0bd4a328f38342f23a7b315a161405108000, 0x4520180000e108201700010904c02c0177b86b944d5ee0640ac6800997c215e63f01807c0306832bc2cc3bb0113150110000ac68006404c1090177b86b95ee20164744d02c10b2e357a5652dc0ad01819d2dd6836276252cc5b40304a85dd5bb, 0x39d7e910904c02c0172010186476356336800640b96830307431dd7b82d75a601800001139d7e910904c6800c92010a964763563357a0b92e174368362d6641dd2ec2d75f35a62cf7b84480640000117e910904c02c2010a96358312e164a62d, 0x3837420ad00008209965070f3581837a911203575f05e0873e90ac0007af79d77b05d7de0866661307ce49773f33b1ac09900073772c3117cf05d78408677f0ee1133e90820007c201139d7e910904c15e0182bf7432db0b95be468064000011, 0x81037220924222744b1700007ba69c6b96bb6ba7473345a67bb2018316476331d557a5ce4252d76276262ec65266b17f5f51690820ac7243667b63ce75b34775231a0ad0bd33b3413270c421052a10800075172445a79b38807a0613f2225385, 0x7818678075f4400da30a01b1db34e18b0005cf6290730861125eb06114b18600042566b6526b96bb6ba2eb57a2bf80e7517243667b609241007879d75b79e7d506164c31a1ed17033b73b0bd67d49744207f1800007510780927b636632773a, 0x3257da66c18b00004c69c0641096b96bb6ba3340117e97c27bb2db7ba74702c39d1085a32eb6476335ce2ec42565266b1691d562662717f6351ec57a5c72bf80e45d1807af09965070f3587ab1837a978810365f6587771ed03403546d733092, 0x2c763a1b10000647bb7ba10904c6b92bf6bb3ac6ba7ca18b6ed1161ad18b00004c69c0641096b96bb6ba3340117e97c27bb2db7ba74702c39d1085a32eb6476334255ce2ec18b73772c3117cf7867af7846587777d27d877f18673b3b97390d0, 0x820ac45d7243667b60db79d75b7520aa24f7de31a2fe3f82192253830ac0001522d71ea0005b55ee2a57b81e00000111096ba0a96bb5ee7b81cf0007c87c91b52bc7c31b50006201b58311211b50006206267478312a55b51b50007e91d52da, 0x7bb7bd7be2db18b1b16206276261b50025cf2d44520d81cf3341e020164757a4252ec1ea60c0ac5f341a06400002c10904c18b0647c27ba7bb7bd7be0117e92db1b11b55cf4520d86266200022d41e020164742565266b18d62717f1cf57a334, 0x6401139d7e910904c2010a96476356337cd2d70d87430b910f0a90002bf2c45a70d800006401139d7e910904c02c5a65fd7b86b90301cf5ee2016357cd57a2f82e17435d62c44525a764a2e96814480ac00001139d7e910904c02c7c20647ba, 0x78075f4400da30a01b1db34e0da00073772c3117cf7867af7846587777d27d877f18673b3b97390d03257da66c10f0007bb7ba3ac6ed1161ad1080007bb2011086476331d52d76275a72e00ac00001139d7e90ac0a95be2e23b35e36b90a9000, 0x1097ba0117e97bb02c04c39d0640ac30d7b86bb6ba3347ca5c72d05e35be2e06405a72da69c2bf2eb80e10864763357a5ce4252ec65266b1ec17f16910f45d1807af09965070f3587ab1837a978810365f6587771ed03403546d733092078186, 0x7bb0ac6261d52da2c720164064a5be2e72eb6290a900001139d7e910904c7ba7bb0ac5a65fd7b86b930d1cf2011d57cd57a6206272d42ce60b0ac0007bb7ba06401139d7e910904c02c0ac5be30d7b86bb6ba3340da6271d52c72eb64a0ac000, 0x1827525703e06400057968368168069c6df01800004c1090117e90640a90ac0da7432bb2bf2c47e21162e20180110000050407e02cf6807e51160007e92db0052cd02702b6b93b30da0007ba7bb2cd2db0050ac0000640117e910904c02c0a9, 0x7516581873af0ef05d6667b17ce4673c773f0571c711407006542960e21d1cd1063d518000065266b18d17616906108a0714081160000111b004c70f3141090000111b06ba82204c6df5ea7c62bb7b800d5ee2bc0a90000111b082204c7432bb, 0x640111b06ba04c02c82303e7c22e32c066100d31557c1572dc2d22e71235b96242c36bb10b2da5e55fa1091801090001807657a51800002d262406483918018000002c65201115766b18d17604c1691b06ba5b96bb7b82d262479d116670, 0x1ed73911d1040d04a11b50007a77247107851307af78a20822624173b1fa1f829451f1b100065070f72c3583667ab7887a67797af1da1ed03565f75f7330770914400770002e32c02dc00d5b92c110b5aa18b0002c12dd07c00d2e42bb5b9180, 0x7b67523117a766b32777a73a8103722202110bd3f134116d16f1cf2414c516d0002242267523813827610bc7101cf0007b63117a766b73b7f832773a1758103722202113f11cd0007d277b1da1b51b50007a73117af7847617777d277f73b3b9, 0x1b53116587b67a775b31a60b6ba2c67c665266b16979d06106f1cd33b45401e03475279e0bd3837fd2941f81fa0e964c8071791753c70ef8157d52562627b554455036724800b81434f1cf00033b0bd7a766b36d33801e17901e0001cd2941f8, 0x1b11b531175b31a7b675279d65806165266b16957b6ba2c67c660b06f1cd1fa1f829416d33b1cf0bd7b31d522624151f0770007422083811d500006402c04c0111b01807c22e31092cd5aa10b5b92c018b0b860d2cc69c1ff57c2cb64700d1b1, 0x2c018b10b3ac0b86ef0776ed5ea07700004c0111b01807c20641092cd5aa10b2c002c2e36ba69c1ff2c67c65cd7b80f70775f56032e707700006402c04c0111b01807c22e31092cd5aa10b5b92c018b0b860d2cc69c1ff57c2cb6470777a700d, 0x2c39565831479d7a506108a31265266b16917618d40816d0000111b06ba6bb7b80641092cd7ba5a43dc4945e81090000111b06ba6bb7b807706404c02c0055a32db0f763d63e7bf2c318545263a1090000640111b004c02c1092cd1807c25aa, 0x52db5db4b82c66ed5a30412e91090000775a504c0a969c0642cd2d60f26352db2c363d16d0000111b000d3ac0770a90646ba82204c02c6bb6bc2bc7b81094b86ed1ad0413150f757c5a31572cd8271e916d6a25f90751090000118231b004c, 0x8220771092bb16d0052db5db4b84b91b52c61000d42cb64607700004c0111b01092bb6ba07706416d0052db5db63d70a7b80f18224b84b92c36350a969c5a30122eb2cb2d75d16460592e97bf1b500007704c0a969c0640118223ac1ff10916d, 0x2c018b66157c3150b500004c0a969c0111b08224b82c61004b91ff2cb2c064663a2d72c92c35a610000004c0a969c0640111b06ba1092c65db7c62044947b85e11090001b06ba8223192cb6460d42c94b97c64b810900004c0a969c0640111b0, 0x64757c2cb1000000111b06ba04c02c7c67b80b516d7c22c018b57c0b50006ba7c62c107c2e40f75cd16d0000b55a407704c0a969c0640111b002c3152cb60d6472cc2ea6275cd18b25c7c200d2c10b50006800111b068d04c02c0b50c07c24b4, 0xb500010004c0a969c0111b002c0b57127c92c110a7c25aa59e5b92c02d62dc64757c2cb02c0000771005be0111b06ba04c02c7c60b57b80090f710a5cd0b500004c0a969c0111b06ba02c1091007c60b57b800916d10a7c259e5b92c02d62dc, 0x7ba2d42cc5b801100007704c0a969c1005be02c5a50b52d62eb5aa0595cd5db2e202c0000771005be04c0a969c0b52eb02c5a52d60640118224b84b90f77b85df2a55d15750590590005e170a5cc63d2da0f700002c0a96476352c35df6332c9, 0x60d2a542161d05b00002c5aa5be7b90111b06ba2bb6bb6bc00d1ff7b82c15cc5b804c2d32e22e95f982705b6bf2d182d6c10590007bb7ba5cc5b82cc04c0005c91e002c00004c0111b06ba0640a969c07702c2bb6bb00d1ff7b82bc5cc5be0b0, 0x3000bd38320f21e3f104c0000790933e00b000077b76f13073b0a900065266b17616979d6707513af7af78405d08642872b78a23409c1d009c00031265266b17624f11618d35c6580770005c95b52d00640005b35aa5be2e22e97e90362d360c, 0x60d2a542161d02c0005aa5be7b90117ba7bb7bd7c77c90eb04c7b86bb5b35c76ba0641b07ca3342bf7e939d1082eb7bc80e6332d337a60c60d79d8061d765266b2da16917613e31207710f45d09c06140b0a97247b675b31a0e911f1060b0752, 0x6400078606d77740873b3b916a16f2952854ef09c00066b6522bf7bc6b96bb6ba33424f3f47de05d05b06400018d17f16940c05b0002cb6482d72ed2ec5f40590000eb2e37c204c0007b901102c0596b92bf6bb5b36ba80e05b7ba04c2d360c, 0x2d35ce04c39d5a605913461d0642810590000117ba2d36b96bb6ba7ca2bf1085ce05961d2d060a57a3347bc7bb37a2ed79d7a75f424f65266b1bd16918d7c20eb7e90646273897eb65806109c31145d07875b40c31a16a0e911f1064083e0069, 0x3117b645d07875b79e75240c44f31a16a7f17f87b30e91063d14a328f21f23b3df4c31141787d54031e267d1224303671c10b50005743bc2dc60409c0000116a05e36422c30640006b96bb6ba7ca5c77b92bf02c0095be0117ba7bc3341082d4, 0x20a2285202be0ba3820b50000116a908539956562b79d7a765266b38916918d65806108a0b57af78477b7867777d27d074977f73b3b91e21d23822277390fc26d0d028520923549b51e0c70b50007a738965866b6520116a93995655742e27e9, 0x2c5be7b90116b92bf6bb5c76ba0592e92e80642e23997e962b5740363876a90e42d35dc2c360209c57c0b52cb61d0590002bf5766b92d059f0b50b500039962b2bf6270b565070f72c3583667886587a645d0880787797af26d78f28574e, 0x7d57b31970f700001137a7a738965866b65279d2e724f18d6040b53117b645d34707875b75244f31a7f87b30e911f1064a30c421f0b04c23021740b500001137a79d24f7a77af7844787867777d205d74977f7d83b90e032a7393257da66c0b5, 0x966330960007bb39d00901162761f2da2c763337a79d7a73896580b57bc0587d90f77af77b7867777d074973b3b938222726d28520923551e2fe0290b50006587a766b6523117b601407875b79e75231a0e91067fa3c40aa11417e22d2fe, 0x65217f7d979d2d060a7af78405d1007106667cf1307ce7f011478a10573f45d10933b21f1f51ac07606338346220f6b15f61671743f116d00077b7107b10e81147fb1090007a77847af66b65217f7d979d6587d07d707a0583822272093ee100, 0x7cf74977f40c7777d066511316773b3b938229120333e26d0c520922751f24305900033400979d7a765266b7d917f16d7517243117b601407a05875b79e3ff31a18c0e97b37fa1f50c41140f32fe8157d534b1972511f11d248216d0007a766b, 0x37a39d5a62d02d85a016d62a3f40991007cf0b500002c0095be7b90110593b35c95ee7b82c56bb5c71476ba3b52e20e139d3345cf5ce2d42d35a62d05a760a0b509637a2ec79d7a716d13465266b7bc57a17f24f18d7de3f40997af78478605d, 0x2d38272d82d161b0b50005be7b90590b50c53b36b92bf6bb80e6ba0590002e27167c95793997e92c103681a0e40c500005957902c0095be7b90117ba0027be1216bb5c76ba7ca80e7cd3347476c92bf2c70970646cb6cc5c964861f4250eb81c, 0x2c30e400002c7b90117ba7bb7bd2cd6937c75aa7c90eb0da1b06ba2bb6bb7b85ee5b81ff2d30590007b90115be02c0090591b06ba2bb6bb6bc7b85ee5cc1ff0b57ba7bb7bf7bc2d42d330d5a92c363d63f2c12e76376392c902c0002e92e85a2, 0x2d606402c0000e41216bb6ba0597b916d2e980e0c52bf3b30590000e405902c6bb0646ba3993fd57416d0007b86b95ee12100005902c7b90111b06ba2bb00d6bb6bc7b85ee1ff2e85da5a25bd2e92d38272d82d16482c782d6c16bf6af5e8637, 0x597c201137a7a779d2c56dc02c7b87c66ba6642ce57a2c85a45ac1b40646426390107106667cf7b17ce0e811e73f45d0930981ef3d30e40002d22e06030640002c32c264205900001102c0e41216bb6ba0596935a36642f02cf0da57a036, 0x1085ce1b50006422fc5a932e3ac2ed20d80e2e82c55ce1780005680115a27722c56dc02c7b87c66ba66157c6642ce57a2c864837a7a766b65279d3bc5a43ac20d7ba2d20e45f45ad2e262e24f12165806107a05b16d00001137a7247cf478121, 0x6f42c51db65810005831146e0921e00007cf1db45d1db0007107650e809a65266b1f51db0004b86ed8223ac2bf1d50008327ca7e257481c2e37e90274802da6cc6167e32ed5ce1cf0002cf7e25740da2e31c10007ca4aa32e3ac2ed20d80e2e8, 0x19f00002c07c2bc0117c20595a66378322d81781b56392d760c5a760a1c11cf1e02e30262dc6cf61f2ee2cb62b2e12e819f5796ce1780000110595a62d82d760a37a7a779d7e90276a96e24802da6276266163612ce2ed6ef6115ce1d56f55b6, 0x4781b500001137a7a765266b16918d79d24f6dc02c6580611cf0654081741e078447877f0ee0fc3041cf0003113020791e000065837a7a765279d40c16e40806d31175b31a0e910611f2f71cf00066b65238965806107a05b1b50002d72d061d, 0x5a27b85ac19f60c7c201137a7c66ba66402c6995a43ac20d6612da64237106761d0670005680115a27722c56dc02c7b87c66ba66157c6642ce57a2c864837a7a779d3bc6995a45ac3ac20d5f862d62e17824f2db19f6165ad1b561d1cf7247cf, 0x2e27c20100e46242da64260604a0100005687ba5a20117722c55a41b52e20597c26dc02c7b87c66ba66157c6642ce57a2c864837a7a779d5ac3ac20d19f60c06762636c6426390107106667cf7b17ce0e811e73f45d0930981ef3d3010000568, 0x60604a0100005685a27b80105ba0117722c56dc02c7c66ba66157c6642ce57a2c864837a5ac3ac20d7c264204a39661d2ec04a0002db2e261361d2ec0670005685a20117722c56dc02c7b87c66ba66157c6642ce57a2c86486995a45ac7ba1b5, 0x17b15b0006276122db1230e40005680110b92da7c26121712e70a163904a0006615680115a27b877257c2c57c65a46996ba6642ce16d6240102da0100005685a27b80105ba0117722c56dc02c7c66ba66157c6642ce57a2c86486995a47ba067, 0x1137a7a765279d45d77b75b31a0e910611f0b030217440806306b3e006300056801137a79d6610106dc5a27b87c66ba3f52ce57665808a7a765266b18d5ac3ac20d31217615b80b0a645d75b0f30f831a0b00e90f300079d65807108a31115b, 0x20d7ba0111230362db2e239d6336255f837a79d0637247107857af05d06d78a21021f2980630006610106dc5685a27b87c66ba3f52ce57601137a7a765266b18d79d02c5ac3ac20d65808a0f35ad16906106331178406d77f0ee0fc304063000, 0x6dc3ac20d7ba0e42db2e261662d0630630005687c26426063710e40000106615685a27b83ac20d0112c56dc7c66ba3f52ce57682b6995a45ac7ba04a0e40635f45bb7f220204a0006610106dc5685a27b87c66ba3f52ce57602c6995a42d53ac, 0x106615685a27b82d504a7cd6ba1957c60100000105685a27b83ac20d6617ba0112c56dc7c65a469902c6ba3f52ce57682b04a0630b92da7c202b6270f31c16390a104a00007e2e062b5762e70f300004a5685a27b80112c57c66ba6995a45ac]
private def sub_c_0_7 : List Nat := [0x7cd0a13440630006376392d716d0006948312c56976376391e92d769d5fb0f80000107ba5685a27b86645f16ba2186bb0d70630006946ba6bb7c60d72756970471a12c118000971871704a0005680115a27b86610106646ba7c62c5195010000, 0x1710006165a22da5793422c50630005685a27b87ba01004a7ca7cb0630367e939d2e25a662d62e3861dd3420f87f264079d32e0076040100002c30b95dc0f80005685a27b801004a7ca7cb02c0637ba0110592fc4aa5a60f81dd5a434216d2c8, 0x62561d2d21b50005680116a90b92e26045f874743142162561d2d217b0005685a27b85eb2bf39d5a60110106a90da7e96bb6ba2c40d86401362da0633345ce5cf1d76276260965f617137a1360007a779d02c24f08245d32407a6707f01147fa, 0x63337a79d7a731265266b7d91760c47107cf7f00fd45d3c30c40007a765266b1767d979d31202c6580581c13117b60143ce75b7523fb31a18c0e97f87b33c314e2100c40c209f5240c40006587a779d7af77b7d07493822090b21c1000431421, 0x5685a27b85eb2bf39d5a60110106a90da7e96bb6ba02c17b3345ce5cf0c42172da0635f662762609637a79d7a724f65266b7d908217f18d45d3ff07a6707f01147fa0c40000107e65685a27b85eb39d5a60116a90da02c5ff6041b52d42c85f8, 0x7a702c45d0d10e80e971031a75b0d10003ce2ce7a766b65217f79d33417b67071007a34577b75b79e4013ff7fa7b631a7d516717418c0c67520d17f80aa21075352a0d10007a71147fa0140290887af78479678a21021f23473b5244a317b000, 0x106a90da7e96bb6ba02c0b92da0633345ce62762609637a79d7a77d91715f60d13117cf78478677777f73b3b90ee26d1cf0960003117376dc05d72c7cf7af7ac7847d77d038220977f66b1135023e962a7bc0290872357d93034bc18c1cf000, 0x45d3ce1717107f017b0d100002c0d13ce45d7a766b65265877b75b79e0887b631a7520e917b7fa7d50c60aa2fe21945a52a32775373b1710007a779d02c3117cf78478677777f73b3b90ee26d1cf0d10005f460a60c5685a27b85eb39d5a6011, 0x7d27d074977f7d873b3b93820ee73929526d0d028520922751f7da24366c33e32516720e17100001137a7a738965865279d02c45d77b75b0787b631a7520e910611f3e00b005a0693003020bd16717438345a21e3f11710005eb02c2e25ce0d1, 0x3b966516e16f2952804ef0d100001137a79d1216580587a766b65218d24f7d902c3ce47875b7b631a7520e93c50c60aa3ef21938345a21e20b52480f4a332773b17b00061f62562701137a7a765279d02c82b61d3891713117af78478605d777, 0x6d639d5fd16f1ea0007e95eb3422c72da7cd64032e2ed2e85ce16f0000112d85a639d0366a92cc16e00001137a7a77d966b65279d6bb6ba6a90da7477e65eb39d5a67e90d162e61617124f18d12165805817b3117af78478606d77777f3fb73b, 0x7b37524a328f42f0f800002c3b06580477a766b65279d5dd1690611563114957af7847d27d01997493823f323515600002c3b06580477a766b45d3ce77b75b15607844f7b631a73b7b37524a328f42f15600001183202c07c2bc0dd5653b72e3, 0x2da19900062702c5797cd3792da35a2c710215600061f62562701137a7a766b65279d83217802c07c2bc7ca04703634c3b00262c76a96587cd6ce2e86cc5f862d32e7e318d2ee08a61d0f86022d059f1561af45d3ce77b75b07844f7b631a7f8, 0x1566045f862d2c52d911618d08a61d1471af45d3ce77b75b07844f7b631a7f87b37524a328f42f1560006025a92c27b85a615600017862716e61f1ea0f80f800061f62702c07c2bc0110f87e939d5a616f1562c51995a20f80002c52e85a97bb, 0x65815616f63f2da7eb43d82b60c61d1af45d77b75b0787b631a7520e910611f3e00b005a0693003020bd16717438345a21e3f10690002c32c243d60216f00002c07c2bc1780472c77cd01137a3b06580367a766b65279d8325a659f2c32ed5a9, 0x5eb19f5a659f2c339d2ed6043b062d17665818d08a0710a615b45d75b31a0e910611f0b00690000f817862716e0118320697e939d5e25a61716042da6aa6a93426ab0690000f817862716e61f62501137a7a765279d83202c0470363b02c76a9, 0x5653b766460a6d66a90a62d719f61d5ba2d22ed6160f82dc7e95ff2da0a60000116a96047eb2c35dc0f80000118325a659f2c339d2ed2e362d6042ec2d261d0a600001137a7a766b65279d83217802c07c2bc0dd62762516e0f80693b760a6d6, 0x2c363f5a60632ed2e16117bb3345ce1082da2bf6263615a01db3f410015b0000111566042c363f5a619f5ba2ed6165a22da5793422c51560000112dc7e939d5a62d719f61d5ba2e02ed6406165a22da5793422c515600006902c07c2bc0dd011, 0x39d5a67e960d01137a7a766b65279d0632ed2e16117ba7bb5ce6e26ef2da62636117f2e05a71d520d3ac7d91db6581000583117b615475b79e75233b73b31a0bd0e93831f547909a80f7d575309a00001137a7a779d83202c07c2bc7ca6045a8, 0x5680110106a90da39d5a27b86bb6ba0c460c60a74709660409a6486332d50960000c40966045685a27b86bb6ba0100116a90da60c7475f460a7e90d13345742e206909a00006901183202c0a62ce15615b2dc09a6402e72e06130690002dc, 0x2ce7a72e260d5f66047eb6528381ec3346260a645d3ce3470997247b615475b46e75233b31a0930bd30238345a16718a2334c00c40007a779d3117cf7847d208665877f1d20580ee0fc1134927fa0e50a60003346cf09a0005681367c2096096, 0x7f00937fa45b10e06300001137a7a765277b46e0930813023ff18a0810007a766b65217f79d24f18d3244190570587cf6580d10005685a27b86bb6ba0107ca0966c96cb6cc81c0112c57cd6a90da02c83157e39d7e97c25e22c764661f37a069, 0x6ce09a82a0636460630005680110106a90da7e90c42c46402da62662737a7a766b65217f5a209602c8387d97b86bb6ba7ca6c96cb6cc81c79d3612ce5f660d39d5a60636ce83157e2c56d16d00d15f419f16d5ba1ec0a645d0817247107b1086, 0x65070f72c3583667886587a67790880350e075f05e0c40005680110106a962e5f62e42ce2fc6142da0a60007cd64682a0960006bb6ba7ca57a2c86482c73f55eb6cb6c90810005685a27b86bb6ba7ca0110106a90966c92c56cb6cc7cd81c, 0x6d36d06d20a60005a25680117b86bb6ba0962c55eb2bf5cf5ce06302c2e37c20c42dd0d10d10007a77d979d5a25680117b86bb6ba0962c55eb2bf5cf5ce14706302c0106a92e32ee7c213319d2e46585f86160587472da61b61d1af0f737b0d1, 0x2c70a60005685a27b85eb2bf5cf5ce06302c0102e30c47c279d7a719d2e42dd24f6586160580f839c0710f700062e2e47c22fc2dc2da6140d10000635685a27b86bb6ba0100110962c55eb2bf1470a62e37c22e42dd5f86167470f86482d50d1, 0x1777f87b323b21f4a328f4c310e0001af7a66503583667ab7a97887af1e81d203565f75f73308c06e43b08c0006cb6cc0f70000635685a27b86bb6ba0dd0110106a90a66d860a6d65eb7e62bf1470d12e30f77c22e26d02dd5f86d27476d3648, 0x82b61d10e60a1b559f13365072c3667a645d0780887af39c74e0712be7343820ba0a600079d7a724f07105839c1330000635682e37c22e462d5f802c19d6580110106a91af7a645d07865266b7d918d08c79d37b75b24f7b631a3ff44f75216a, 0x79d2ee65266b7d97b631a08a61d18d7520783ff44f40316a7f87b31674a321021f4be08c0006cc7e67e310e0005685a27b801002c0810636bb6ba7ca0116a90a66ce0f77e35eb2bf1470d12e37c219d2e42dd6585f862d6167470f82da64861b, 0x110106a90810a633456509a6ce0f710e7e35eb2bf14708c2c30b96372d40a10810005685a27b86bb6ba7ca0100116a902c0810a609a6ce0f77e35eb2bf14762b5653340632fc09c19d2dd2e26156256585f87471af08c6487a645d37b3ce75b, 0x635685a27b86bb6ba0110106a90a60d12e37c22e42dd5f80697470a60000810635685a27b86bb6ba7ca0110106a933409a6ce0f710e7e35eb08c09c2dd2e20690a60007c20594aa0d85a616d09c0002d40a108c0005685a27b86bb6ba7ca02c, 0x6bb6ba7ca0472bf1472c51367cd41b81c6ce2dc2dd09a35a1560006c92c56cc5791e903669d7e91360000810635685a27b86bb6ba7ca02c0110106a90a657481c57a0f710e2c87e35eb09c2e42db5f862d62e6162e32da0f81af17b0a6000081, 0x5685a27b86bb6ba0dd0100a66d86d65eb2bf1477e65f10630116a97c22fc09c2e32da2d45f60d162461406409c0000635685a27b86bb6ba7ca02c0110106a90a61560594aa5a65dc8316c92c516d6cc7cd60c81c6ce2cd7ea09a35a0a6000, 0x1dc17409c0003ac6a92c56ed1ad3596f05763076f20810005680110106a97be7210637cb6dc0d77ca0a07c40630005680110106a95a27b802c6bb6ba0dd06308137a0a66d85f160a6d65eb2bf14709c19d2db2e465862d62e6161332e30f8063, 0x62e7bc3990596dc80e08c6375a62d75f42ec5ba60a37a7a766b7c26526a95dc2da64219160679d65808f09c3117af7847867777d277f73b3b91e21d20fc7391130d049b09c00065801137a7a765279d45d77b75b31a0e911f1062f70b00651e0, 0x100633ac20d0817c66ba5f65763bc62e7bc3990596dc80e08c63737a7a779d5dc5a67c26a92da6426061252cd61d2d75f42ec5ba09c6667cf7b17ce73f45d0930790981de1ef4270a60005685a27b80110100633ac20d0817c66ba5f65763bc, 0x7777d277f73b3b91e21d20fc7391130d049b07e00001137a79d65807a7a765266b17f02c45d77b75b79e4101707b631a7d533b73b7530bd8101483833f22290f80007a779d7246667cf7b17ce0a908b73f0931ef1e74460d10005680115a27b8, 0x7d277f73b3b91e21d20fc7391130d049b0a60005680115a27b80100633ac20d0817c66ba5f65763bc62e7bc3990596dc80e08c63737a7a766b65279d5dc7c22dc0a662407e2d206464263960a5f45a72ec1695ba0d16580610f83117af784786, 0x3990595dc5a66dc80e08c0a62da09c5ff61d0e409c0006585685a27b80110100633ac20d0817c66ba5f65763bc62e7bc39907e0056a90da0596dc80e08c63737a7a766b65279d6261d71b460a5f45a76392ec1690615ba0f83117af784786777, 0x5680110107b83ac20d0816dc7c66ba80e6a962e5f65767bc3bc39908c05963737a79d7a707e0da09c7106667cf7b17ce0e873f45d0930981ef3d311e63961d1b407e0005680110106a907e0da5a20637b83ac20d0817c66ba5f65763bc62e7bc, 0x2106520e805d7b10933d311f1441670a63345742e20690a600008623318a3f30a60006666797ce09870f7cf45d7247af71078a02c7852107656520e805d7b10117c20596371780933d311f11e1446391672e762b08623418a3f309c0000635a2, 0x5a20107b83ac20d0816dc7c66ba80e76566673f0ea07e02c09c19d39d0a66336482c709c0005680110106a95a20637b83ac20d0816dc02c07e7c66ba80e76566673f0ea09c19d0da7e97247af6797ce13033b1ac38309870f7cf45d71078a785, 0x7bc00d3347ba7bb7cd57a1b00095715690a62e47e913e2db2ce5860a60006436062e32d36350a600007e0635a25680110107b83ac20d0816dc7c66ba80e02c70f7247107856797af05d78a21009c2d408c5f83342340861d009c000568011063, 0x28952a5287780a57f84631610ad0006527246503587a91a603518a3020c10002fa0735cf1b03342e47e92047cd75105672464f19267266a18e64d6693337523aa2fb7263ae35364c14224d25d1fc34a40541d2f337016115d02f0c14e702f000, 0x62657e7c97157c77132047bc0030567245cf0735eb02f65266b17f1690c175b64c31a0e97fa07f0ad75264d74234121c23867c45807002f0002fa72475b31a7c90097ba7157c73ce66b65216917f7135690ad32a0bd33b341779742210234282, 0x2e42ff7e963357e5862da2ce1d762660c5fe2d364709202f0db65035810372865266b1ec7a925417f0357593171932ee0132a907801300075159d0a62c300956900d3342e46337ba7cd7bb2ff5711b07e92da1d760c2d364709257a5862ce5fd, 0x35872865266b7a978f03530218a02f6f157c6f06ee82b0ed1676476341bd2d31915cf60c06f1764670ff73167c7520ba73408f06140902f0000643295eb7b86b95c802f00059d0a62c37bc00d3347ba7bb7cd57a0031b0751056724009571569, 0x7ba7157c77130130a62c36416017bb7bc2e37e92da02f75b2047513ac5695866f157c6f06ee82b3ce6476341bd2d35cf60c06f0cd64f67266a32064d6693337523aa25824d25d1fc72637028328a54807f0007bc2e32047ba7bb7517243ac650, 0x7ba3347bc7157c77130a62c30136416012e32047e96332da02f75b07f0640ad65266b31a1532e71bd6032d700300072475b75105664f67266a67f3200e83337fa14208a3020736125ce7fb0ad0002fa72400959d57100d1b000357a7cd3347c9, 0x7c66ba6dc80e08c33402c2c857a2d460d60c5f809c07e6a97a765208245d3ce77b75b3477b600331a75204c0e97e939d0da6331d711f2da5ff2ce6251060b03003020bd16718a38345a4c023300300000d7cd57a0037241b000957159d7c97bb, 0x1e43d602f00056820a26d0116a95f82cd61b6162282852a651201300009c07e0635a25680110107b83ac20d0816dc7c66ba80e02c2d408c5f833400365072c3583667881127a677903575f08705e14b0030005685a27b80110100633ac20d081, 0x7a645d7797af77764866b26d03478f03574e65f78020a75f29101b05e7dd38215900838b3b201c34d3a137734e3bf2b71cc29951401302f33462b1a51e225b2ac2ee61b55653361d0782271352303ee7347f108a43001300011202f02f000087, 0x7da66c3257d03821ab31f02c0ee73b05d6524343d623502f1fe33e16720e60d1d206e42d02f0000c77a779d35734f7db0d63640de02f00000309c65807e0635a25680110107b83ac20d0816dc7c66ba80e02c6a965072c3583667ab37a183788, 0x1613161581fd1fe24838b66033e3601673773c92b70af53e3ef03902f0007af7a779d7867d87d27773b977b74932a7da2f278477f7397d038265802c02f1cc0b300639b36001b34e02f00079d7867773b977b7af74932a7d27a778477f7397d8, 0x61d4ae28111802f0005680117af01379d7867a709c77773b77b7491500635a20107b83ac20d0816dc7c66ba80e3b932a7d278477f73931f2617d03827d87da1ab66c6652912f220926d02c0ee05d65807e62b08a66b65218d5653341e202f303, 0x5a27b80110100633ac20d0817c66ba5655740137a779d00309c07e6dc80e02c6a97af78478677b7777d274977f7d873b3b932a1500ee66573926d7da29131f66c26132544e02f07c5f81782cd61606928025564861b5445512c72ee246247251, 0x66b7b38171611963ef04c0000137a709c02f31175b31a7b67525a25680110100637b83ac20d0816dc02c3ce45d79d65807e62b08a66b65218d7c66ba5655740036a95f81782cd4a306964861b2c72ee61d28107828f44f42f7b303900062b568, 0x18d5a27b80110100633ac20d0817c66ba33473a78f32a73b3837fd7538102370391e242a04c81207f36766c1c681804c00045d1961c73ef35412201c06407f0002f431d1a83833810be1aa3673557391fb1fc3310640007a731175b31a45d7b6, 0xbd47c81531d3416481fc01c1aa2ee3541c742a1e25f80392cd7f861661b61d07944f04c0007b67523118173671aa0820003117a766c7b58187f83387531ab81007f0000137a709c02f31175b31a7b675279e56845d79d65807e62b08a66b652, 0x14501c1df81135436e3633b129d0982370dc53a42a2ac5175361b70a60000137a709c02f31175b31a7b675279e56845d79d65807e62b08a66b65218d5a27b80110100633ac20d0817c66ba3340036dc80e6a904c07f0820ea7548102143720bc, 0x33b73b66c0bd45403938301e25b1a90340a61fc1fb24d7b31611794033c537837c7fe1142ac81139f59f1df80539860c2484a32512a254755355729602f0003110346dc7b675202c33b0bd45a3833ce45d79d08a7c66ba3347a766b65234e355, 0x59f16780530260c60a0394a32a229e0d555c04c00034e35e1fb1df36939801d0390000137a766b65279d09c65807e5685a27b80110100633ac20d0817c66ba6dc02c33456562b18d08a02f3117b645d3ce75b79e75231a0e904c8137d5320326, 0x5a27b87b304c5f462d8055a639d0592e404c0000137a709c75b31a32a66b73a6580347b317937c77b7b637816179e32666c6527d573b7523837fd07e02f2335a25680110100637b83ac20d0816dc02c45a0e93ce45d79d18d08a3c50c61144c0, 0x31a32a3837fd07e02f2335a25680110100637b83ac20d0816dc02c45a6580340e93ce45d66b65279d32032666c04c1fc34e35501c1df3543638193b109829e2ad0dc5175360c602a1b73d204c00009c01379e7a766b75b6527d531a02f658568, 0x2cd1676161061e022d47a0a600075b7a773a73b77b7b675279e31a32a3837fd81234e75381023302c45a6580340e93ce66b65279d08206401c1df3548193b11c729d2ad0dc5175360c602a1b73d206400009c01375b7a773a73b77b7b675279e, 0x6dc02c45a6580340e93ce45d81234e06466c7b58183a31c604815129e0a60ad01402a62d5172ae0640000ad5172ae0d562d3d21e50ad0000c61b73d20ad00056802c29e7b675245a7a731a0e96520116a95a27b85ba5ce5362ae14d0d55f84d1, 0x2f2335a25680110100637b83ac20d0816dc02c45a64c3ce65279d24f5f462d14e04352a51739929e05935e5a61df80531d04300009c01377b7b67a773a73b04c75336b75b75279e31a32a3837fd07e02f2335a25680110100637b83ac20d081, 0x18d14d62d52a14e0390007b67526583c50c60d54c003916730203900051753614e0c662d4330ad0007b675223303c29e03930216718a3f30a60000137a709c75b31a32a06466b73a6580347b317937c79e04c7b573b75377b7b67523837fd07e, 0x7b67523831b93a401e04c00073f0820430005680137a709c75b31a0e977b7b675264c79e5a20110100637b83ac20d0816dc02c3ce45d02f66b65279d65807e73a03432a73b38345a2337fd04c75336b0647b31611797b537c0430a60ad039, 0x6485171fc01c13535e0dc2c73542ad3a01c72614fb0a60007b67a72190bd3ef2fe33b32777a36b2bd14d5170a60005687a775b31a0e977b7b67520116a92340aa5f82cd61661b0791063df08200033b3418131aa0640007b67a71b904c73b04c, 0x110100637b83ac20d0816dc02c7b675206435e29e7c66ba80e0ea65845d47c34121030002f00307e0820a608200077b7b67527a775b31a79e02c3ce45d66b6580113670ea04c0bd0a633b34132781377a79481047c2bd81534b76431d159008, 0x79e56845d79d00365807e0635a20110107b83ac20d0816dc7c66ba80e0430ea04c0bd33b34106432781379447c81531d6481fc01c2c73541c742b08208304c00001309c77b79e7a775b31a03904304c0bd33b8133278101590080dc3c15685a2, 0x79d7867a774977773b1503b90d07d278477f73931f2617d03827d83231ab2f266529126d66b6526580b30067dc36024837735f35d2992b753e04c0000137a709c65877b75b79e31a03904c66c07f32603900003909c01377b7b67527a775b31a, 0x7847867777d27d005d08674977f7d873b3b93820ee66573926d1500d020929132331f66c1ab26132511214b04c1cc3d61e212a08207c5f862d3c92cd1a016761633e2802551fe4ed51e5445517f12282464ff0030002fa1b60820000113117af, 0x1604262a0de2350ab4b10160000ed7a76522fe23133e16701362a0ab3d63c912b02f00011218a3c90130000ed05d7bc1080861123e90100005a25687b80110106a90633ac20d0816dc7c602c6ba80e07e09c00301379d7a765202f0393117af, 0x7ba02c0ed05d8316c92c56486cb44d2c720e63763360d3e50390007a777773b79d7863b90d031f7af1500112612e87d202c1cc26d7d832366c3250ed05d7d03821ab2f266b65235734f1457db3b436434d2993772b753e51400a24502f029086, 0x32e83340102bf7d902c26d0ed05d7497d038220902908662a2ed0395cf2354bc0424a72c82c764804200007b1813ca1181177c20420007a765216779d3117cf77773b7863b90d07af7d278477f7397d832366c3257ca0110032e83340102bf, 0x3b90d07af7d278477f7397d832366c3250ed05d31f7497d03822096656586520032e82913340102bf0160581fe33e1670422fe01362a2ed2350395cf0130007a765216779d3117cf77773b7863b90d07af7d278477f7397d832366c3257ca011, 0x117a779d1fe24335734f7db3642992b951402f0000117cd2c76462ed7ca7d202c1cc7a777773b79d7863b90d07af7397d832366c3250ed05d7d07ba33400262a6c90861126cb02f44e4323e40680160007ca0117a77cf31177773b79d786, 0x630130006416392c40630001ab66c66b6523d612a3c93ef1671a033e1fe3571451374b10620001121138320420007a77cf31177773b79d7863b90d07af7d278477f7397d832366c32565257456544e20e60d1d42cf3d461f06210317d3c8039, 0x2bc00d0130007cf3117d202c1cc7a777773b79d7863b926d0110d07af78477f7397d832366c3250ed05d7497d03821ab2f231f2091506586520030137cd80e2c82c77d90582bf64629501625a02f33e167039042062086084832432399242059, 0x8a2372fe02f0002bb7a77cf31177773b79d7863b90d07af7d278477f7397d832366c3250ed05d65866b65216720e60a1760710162c76442e82c51665cf18d08a4080160007a766b65279d77257c2e82c505016618d08a40801600002c0132bb, 0x5700165962c76472d960c60a1d444e48d0160002bc6ba6bb6b95ee2bb3117af7497cf7d03827a777773b79d7863b90d07d87d278477f7393231ab66c31f20965800301901633e1fe3573167db30336f05502f7726442c70160002e82c51665cf, 0x3577db36f03980e57c2e83bc01007e0003117af7497cf7d03822096587a766b65279d7d90584180390005932012c764a2d65aa5a32eb3342e90c502f0000133087a77cf31177773b79d7863b90d07af7d278477f7397d832366c3252bb0e71c5, 0x2090420841cc0624910861e28320420000195d54a43990840007ba7bb33462a7be0420867ed3e90830007a77cf31177773b79d7863b90d07af7d278477f7397d832366c32544e7ca0ed7497d03821ab31f66b65200360c60d17642816733e1fe, 0x2c707e1d42d66482ed0832e825a80e7d90582bf0425742cf61f0761030621cc0195d54a40c50420005797af3d43d50687f14323c824316733e0620007a77cf31177773b79d7863b90d07af7d278477f7397d832366c3250ed05d31f7497d0382, 0x3d41cc6931e40871133d80680007af38279d7867a766b65260c60d17641842836f1677db33e7dc1fe06200001301656d02f7a77cf31177773b79d7863b90d07af7d278477f7397d832366c32544e7c10ed05d31f7497d0382209150658652003, 0x7af7d278477f7397d832366c3257497d03821ab31f20915065800305d0ed0137c10167ca56d44e02f0427cd2e87ba7bb3347be0107ed7d90582bf5cf0621d40683033161581fd38b26c3601cf39e69301a1cc39b25124d4840100007d21d406e, 0x64982a2d57cc3345a85702ee2c474841c0454940476400160005eb40a2ca2e801601600061b5eb6b93115d033410f2ee2ea3911bd61d2811316436413622df0160007097c106c70c70b7cd7e62d55700130007a77cf31177773b79d7863b90d0, 0x7c10030167ba28725a01a2e85797cd2d60425eb5a415c03040a0160006fd7ed27124b7027032802555480420006947c157d5932d664a15c6976fd28025527124b54801a0007097c100370c06c70b6805eb7e06836b974740a3f5013016593, 0x685d033410f08636a0160007c17007ed60d60c06807e7e61200680000a12e95935a32c807e0007c106c00313840a2e80130680000037ba69428725a01a6970420620007ba60d60c0035eb5a42e10306060470e16400f42c26332d52c864801a, 0x3340867ca7a77cf77773b7863b90d07af7d278477f7397d832366c32560c60d31236a1d710f2da6c98315a949e3e20620007a77cf31177773b79d7863b90d07af7d278477f7397d832366c32531f7491506657c101660c60d3120627007ed5eb, 0x4917b81e45eb0692c509606200001183202c07c2bc17807e06957457a2ea81c7e27ca2ed61159f19f60a0842e877209c6022c463269d10e1dd1e90690002c30b97e963f2e309c0007ba5ce6cc6c90840000112d816e59f6162ed07e00031179d, 0x9c19a7724ba7d90620002fa1b209c0000112e86a97ca20d3ac10e81c6ce09a14c0965d42ed0840000100160116a97cf3117d202c1cc7a777773b79d7863b90d07af78477f7397d832366c32544e7ca0033344a21123367e90ac0621d4747493, 0x7ba2e87cd2c85791cc5a92f84932c37e95a41d45fa03637960c16d4aa0a10007cf3117d201001602c1cc7a777773b79d7863b926d0110d07af78477f7397d832366c32544e7497d038220966b6520030622e87cd0847b86b95b65b44932d5176, 0x620000107a731178477f7cf01602c0320ee03200001001602c0117a77cf31177773b79d7863b90d07af7d278477f7397d832366c32544e0030627ba2e85797cd2c80a17b820d5eb3ac1e969d7e90320362c40595fb16d5fa03200002c011003, 0x60a6ba6bb6b93117af7497cf7d03822096587a779d02c7b82bc5b644d00d7d90580a00b25fd0a10000107a70037ca0dd03266460a56d6b45653b76cb0116d67e45eb7b86b95a95b644d2170624a210f3362e77e90ac4120320002e87e6120, 0x73b79d7863b90d07af7d278477f7397d832366c32531f7497d038220965866b6521760710ab2c15e75aa5e511708b19122a3cc36f0a304676d7db39b7dc1fd1fe39e0ad01b1613030af00013f4c80ad00060a0037e95ff2e17bb0ac2da1d70ab, 0x48d1d40a75aa5a32c11437e90ac0c100060d5b60091d47b80e71c548d0af0006ba6bb6b97cf3110030a17093082bc5ee0af5b75a85702c42c06405e57e90e12e170c7bb0ac70b2da5c95cb7e657d1002d401961b0a100030860a7a77cf311777, 0x6970420320007a77cf31177773b79d7863b90d07af7d278477f7397d832366c3257497d038220966b6520100326ba6bb6bc6b90a144e6be0af0c126d02c7b81cc0ee2bc5b449300d22017609c7d94ba0100006ba6bb6bc6be6b93082bc0e71c5, 0x2c11ad7c205906d11708b5e309c3d005500a3034823161391fe3cc33e18f00a00000d3117af7492097d266b6521d409c60c2201764ba3cc16119130316d2c60af7726452d909c0000e711d3e30af0006ec0a03ac0420007ed7007ba69428725a, 0x9c04a00019566109c0000107cb7ca6dc0110740d704200a04a7006a97c472100a0000106dc7cb7ca0d70426ba0740f17a77cf31177773b79d7863b926d0d07af7d278477f7397d832366c32544e7497d03821ab2f231f6523ac00d6ed0e71c5, 0x6f93596f16fa7bc6fb0c100028725a2ab53d0810002992480112952b926553e0100007a77cf31177773b79d7863b90d07af7d278477f73931f7491506650030107cb6dc7ca0327c10110740d700a0425b12c557904a7000817217c400a00004a, 0x7863b90d07d87d278477f7393231ab6582f200636035d35f37726c65266b0b37dc31f1506650030327c104c2482995790100817ba0cb7007210c17c90a07ca3347cb6c90966cb0100007c47b90a02bc0d70a00005793ac6f46ec6ed6f61ad6f0, 0x7ba5cf3341cf1d269348d24d1c248404c0003117af7497cf7d03827a777773b79d7863b90d07d87d278477f7393231ab6582f200636035d35f37765266b0b37dc31f15066504c24829900208103200000a3117af7497cf7d03827a777773b79d, 0x835cf3341cf51464861b6932c724d4841c250912e1a461d17e2844ef0160002ed0830830001612093046091dd0242201754ba0810005702bf60d6dc0ed56d02f44e1613117af7d273900346a04c2e881a6091dd17504c00056d2526dc02f308, 0x6587af7497a773b0d07d87d278477f7393232f27d038200626c0100323087c16dc6800b339b36034e01b30331f65266b7dc1fe33e35f37766c35132520966556d44e01602f05d1670ed20e60d5702522bf04c0d30817e081a1d27472e82912b7, 0x32500a0b300639b7dc35126c3601fd1fe76d35f34e35d33e01b3031610106dc0323080166ba0e72bc7c66b96bc5ee24e2a004c60a0a12bb05d16757017607145e0ad40b0a300600046a6be13914917555904c00000300a79d3117867cf7773b9, 0x7a4790160003eb01007102560d01000013f4da0100003082bc6807a766b65279d17660d5704117e02bb68316a5c95cb07a47900a0007a766b65279d0033117cf7af7847867777d27d065874977f7d873b3b93827390d020932331f2f266c1ab, 0x1017614a08060d57081d27b5e55dd28d2b225f5410100000060567a773b60a3086dc2bc6ba7c66b95ee66b65279d00a0100600160ab0714182222c12002055e54512c208f64100a0003082bc6807a766b65279d60d5704117e02bb5c95cb17f, 0x7a731a32a73a73b37d66b65279d80f36e7531df32635566c01600000677b7b67a775b31a32a38378f45475264c65805679e73a73b37d60a6ba7c66b93086dc2bc66b65279d16117937800a80f36e7531df1517d532080139880536960701d, 0x8b4381c30107e02a77ba5a42ab1e11d85080100005ee7b10607241d75c94132d26250100007a700673a73b60a6ba7c66b93086dc2bc79d65877b75b79e7b664c31a75232a3837fd0107b381201600a7d95700ab0712c15e52c264108f22a00a, 0x37830f3a376d1bf3653512971453980102bb7480252c10e12b25ff6837e61e725e2da57d0ea2612b74fa00a0004aa5e50250006ba7c63086dc2bc6b95ee7a766673f79d7ce1ce0067b10607242720a960a6800035706990ab2c15aa5e52c2641, 0x7b67527a775b31a79e3833723a432773b01e0320007a779d7247106661307b17ce7860a973f33b1ac77536d0100006ba7c66b93086dc2bc6800067a766b65279d73a37d78f00a7247106667b17ce7af7860a967478a73f2723901ac77531b383, 0x77b75b05631a0320bd33b3278100802bb0257482c10c92e20ac1665cf5c95cb08a07a32400a00000605660a6ba7c66b93086dc2bc6807a779d5706990ab0712c104c6073ba2200800005e55aa7e05c92d25765cb0b83596a02d404c00001077b, 0xc02d468e40a68f2ee2d56906496c10192810810006dc6ba7c66bc6be6bf2bc6b95ee6802bb0257482c10e10c91430ac4b47e61665cf0a75c90c02d468e40a68f2ee6906490126c10192810800006ba7c66b93086dc2bc0067a779d00a010658, 0x6bc00a6be0805700815aa5e50837e05ad7ba0a10196a02e83ec2d664500a0001385962d62d96470a10005e52c26415c91b45766252e72d05a00830000806996dc6ba7c66bc6be6bf2bc6b95ee6802c10c97e90e12e22db4b41660025cf0a75c9, 0x64a4a20732ee0a100056d6dc0035aa07d59302f2d65ed64a6b92d502557007d0005aa6dc0a12d66a05e507d6426b92e65eb5ce2c72bf2e877207d0005aa7cd57a2e82cf7ba7476a05e507d6426b92e65ce0a10006dc6803080036ba2bc7c66b9, 0xad7cd57a2e82cf7ba0eb74706c0b35ce62a6b901907340a5c961b2ee2810a10002ed6332e62c26400b30000c96dc2d60a75eb2c76482ed5ce0c52e80ad0000120c96dc6b90196487cc2ee2c75cf1430a70000c97ca6dc59302f2d60125ed143, 0x64001900056d6dc30800307d0c90a160c60d01259302f1381432eb3340120000c90ad0122d50195b32d74216462eb2e83340120000c90190a76462eb2e83340190000c97cd2e87bb0eb7e90b32db5ce1d70192da6336402c20ad0000c97c10a1]
private def sub_c_0_8 : List Nat := [0xa10000126dc2c80197c10035700132c707d7ba5a40362e16406042c40130006482ed06c81a40a2e85ce07d0000126dc2c856d0035eb5b65ae5a140a0132ea2e833401300001256d6dc68057d59302f2c804764a7e915c2d56835705a82da2c4, 0x4a328f42f0a70007a731a66b65279d47a18d1885cf47d1690610ec3c80a100006c07d40a5eb07d00001901256d6dc7c10032c80132d56482ed0a106c06240a5ce0130000036482ed6dc7ba5a40362e12e803064057977240a2c42db1dd59f1b5, 0x2dd65877b75b79e6156256270567b631a82b75210611561d0780a116a17e7f87b30a728f21023b0ad4730c209f5250a10007a731a1157b67bb66b65218a18d3025cf0891697fa4c10e81777d552c7530ad0003b077b7b67527a775b31a7f87b3, 0x2e465805607844f0a760c5f32d00ad0006dc3ce7bb2db6276250737a766b6520b33b02e405275b6157b601431a82b18d7520f010611561d47a3e917e1770607f87b330228f21023b1674c10ad0002ce7bb7ba6dc7a766b5eb5ce3ce0b33b02e4, 0x66b65217679d3126dc5eb4a23a807324f18d3ac35c1336580ad00057a2ce0037cd2e87ba06c3347bb00607d0a16b92ca3912db6272da0ad0476336402c20a10007bb2db6250732ca6dc0067a766b65279d0033ce0ad62a82b24f18d61d2813b0, 0x4a808a2da1771bc3f638322b0bd0cb0cb00013f4d40cb0002ce7bb7a766b6526b90733912db6256270c518d0c70c70007a779d24f35c65877b75b0567b631a7520f01061bc3830bd2193002fe0600790aa3e70c700062a6150b30eb0c50007a7, 0x7d534b3f12621ed2150cd3f209b0002f42ef12813b48b0cd0000035ce7a700675b31a1152ce62562710677b7b675261565866b65260c17679d3127bb47a4730c209f0cb5cf6131690612d017e4e14e340802a0cb0007a766b65217679d312077, 0x190030137cd2e87ba06c3347bb57a01256d7ca6dc3080067a766b65279d2ce6f16f00a12d460c3121760ad3ce0c75ce0b33b02e42dd65877b75b79e6156256270567b631a7521061150cb18a18d3021e05cf0891690617fa3e70e809b0ec815, 0x2ee0c50007cd2e80c77ba2d457a7a766b79d5a162a0c53ce2ed0b30cb7de61b3b037b0a765801444f0560a70006267bb7ba2cc1b060d7ec2d457a61d2c72ec6480cb0007a766b65218d5a162a3ce0b318c0a70c70005cf0732bf5eb0a10007c1, 0x27ba7c100360d5702d42fc4aa0a107d6392ee62a2ed2e66370a700001256d6dc6803087c10067a779d0030190137cd57a2e87ba7bb33409b60d5707e02d407d0a10a724f2ee0c561d5a86042bf3912da62736109932475105609b0001bd, 0x567bb66b6527247b675b79e75231a1157b37fa2260e88157d534b2562621fc1da1ed67d75334e36b0cd4f92a811b1513c14bb0c70dc21973a36d0c70002b82b71513c10cd0007a779d7516580a908b13041773b1771f80c70cb00013f4de0c7, 0x2da35c5856581330cb0000027bb7ba6dc7a766b65279d5d07bc62a2bf7d92fc4aa0a12ed2e65dd5a73976416372da3121762d41d75826010cb3450c70c70007a77d966b6520563fb18c0c777b7100fd0cd0c70001627f03c30cd0007a77f81f8, 0x2e106200000a09b01256d7c10060037ba06c0a70c70cb07d0cd6372ed2ca5ce0c70002c26426392e62ee5ce0730cd0003340027bb7ba09b01256d6dc7a766b65279d0032c82d457a60c0056062ce3121760266412e62c25ce6b90735dd18d24f, 0x56d3fe7cb2d602f64a16d1823f52df3a62cf6250d30002c10367ca7cb0d10002da7060c70006806dc00a56d01209b0c757d59302f2c863c64a15c2d56835702da74800a00000a09b0030c72e80625702fc7e62e15a40c70002e80621205a42fc, 0x1aa0e40007246667b17ce05d73f0791ce4301e10db0007ba5962fc4aa2e10402c06416322df2e62c65ba0256b90d60007c16fd56d3fe2d564a8312d65aa0d50007c17ed7007026946977037ba6fd00360d5706092fc4aa2e10405fc5fb2c07ca, 0xe46587b10db0890db0007ba7a765279d0880db77b75b31a1150f01060e40651e00ec1740e40000880567a766b77b75b7b631a7521150ec18c7b320821f4490ec0007a766b3fb3cb16109f7b34492080ec0007b67523da3e71e106073f817306, 0x4760e809f8080ec0007a779d6707516587af78406d08b6661307ce78a21f73f33b1ac45738323a0e40005aa7c16fd0d60db0db0002d56472d96946977ba7a779d5fb2c24aa5e35fa3ac09c6b96ec2e903d1e608331583962c5762ec1b46175c4, 0x9208f4200a972475b79e31a0ec0650f80c37d50e811e3e03cf1010c30007a772475b31a7b675232777a73a27c0320bd2193412ba21f0f80007a772475b31a7b67527e90ec0c332773a8100320bd3ba34121f0ec00079e75b7e97a766b6527d5, 0x2c00d600060a6a213869f2c60e400000a0d30d57c17ed7006946977027037ba0037047050c71e93080060c360a6a213869f0d62e92d96474e20db0005aa7e97a766b65279d0db63c64a6491381945fb2c24aa6416373ac1916ec3155760e4056, 0x3797cb2fc4aa5fb6318332df2e65ba6b92ca5e56468312662d561b60d2cf0db00000a7c17ed7006946977027037ba0037047050c71e93080d30d50db2bc0e40d664a1385fb4aa3ac6ec31569c57603d1b45c40d60007e90d62c62d509c645824, 0x2230830d60007ba0032e87e95a40db09c4aa2c06318240d60003087c100300a6fd7ed7007027ba6946977037047050c77e90d10d62c50db09c4aa2c063182400a0007c16fd2c53087ed7006946977027037ba0037047050c77e90d17ca56d3fe, 0x5967437057047027ed0e456d3800e40006dc7437ba6ba1fa2bc7c673b6b91c06bc1302d98276474e22230830e40007ba00a3080067a70032e85790d62e103069d2fc6421e95702c26dc1202bc6ba1fa5e373b6b92ca1c06bc1306443ec8274e2, 0x5a40d30d51fa73b33c7f813081377a73a39216165877b75b79e78726a03275205632731a5960bd2191aa81007f15900835e3b20dc2970ec60a6070b20d50002d56472d960c21f2a45310ec0000d657d7ba00a3087c10067a70032e12fc706570, 0x7e004c08360a6be0ec0007c106c70970c70b6806836dc57d0d656d01259302f2c85eb63c2662da0e40d600013a7e90e40007c106c70970c70b6806836dc3086ba2bc7c65aa6b97e05e50255c95700b81b40d600000a3080067a766b79d0d60e4, 0x3912ce6b92bf5765dc57c0cb0cd0f80007c106c70970c70b6dc00356d01257a3f52c807d07d0007c106c70970c70b6dc6803086ba2bc0ec7c65aa6b97e05e55c95cb1b40ec0007c106c70970c70b6806836dc3086ba2bc2bb7c66bc5aa5706b9, 0xd60036804b407d04c6882e80a768356d2ce6f16f03347ca6dc5eb4a20ad6b92ca0cb5a76372c20ad0000d57c106c70970c70b6806836dc3080e40f86ba2bc2bb7c65706b903d04c04c0007c10d506c70970c70b0e40d600356d81a2e83340a7, 0xd50d60037c106c70970c70b6804b40ec07d04c6882e862a7a756d0a72ce6836dc0122ca0cb6422da5857d979d6b95a731266b65217600665875b05634531a3eb0f01150603e90e40002c24aa6413977bc0260cb0007c10d506c70970c70b0ec, 0x6882e80a72ce3340126836dc7a766b65279d6b92ca0730cb6425a72da1763125850e418d24f13335c6580e40000d50d60037c106c70970c70b6804b40ec07d04c6882e807300a00662a0e47107b10100e81140890207fa0e4000599020020000, 0x7fa0210006dc7a765875b05634531a1150bd7fa0320bf0b20007a77d979d13077a73a77865877b75b02103281031a2190b202100062a7a766b79d73b7f813077a18c6580213453fb0f80000d50d60ec07d56d7c106c70970c70b0036804b404c, 0x73b77a26a5700810ab00a00000a7097c10067a766b65279d0030d570c06c70b6806dc6834b40d60ec56d01207d04c6882e80a72ce0ad0e45ce2ed0cb6422da1552e65856413977d90a10d80261763120f802133b0b27107b10100e8114089020, 0x7a87b779d78478677b05d08677a7106667ce33b78a73f1ac2103831d023304c0007a845d7bc62a0a110972401475b31a0e91157fa0210000037c130802100a7ed7007027ba6940d16977e97030c770470500a00002100a3080067a709b2c11fa, 0x78f18d73b4c075316773f3020ea1963d309305a6480ad0007a807d09b72475b31a75179d08a5cf0731695ce7fc3003020bd18a0324c002a02a0007a87b775b31a79d2330aa3837fa0bd08a3000730895ce0a70007a865209b0007a866b07d000, 0x5a94700262e77e90da4120b20007b77a86dc02c0092bc33404c72475275b31a0ad21045a3410bd0ad0007b707d09b7a845d6dc02c0092bc33404c75172475275b31a0e90a70027ba2d43ce01179d02a7fa2fe1d00c611121906152a0325cf327, 0x7ba7bb02102a5eb6b97b80b25a95b45b62cd4701d70262da7e902100000300600a0216dc02c45d0ad0b26bb5ce6ba33402a04c02a0007b77a802c3ce75172475275b31a0e97fc1153007fa0a70bd02a45a02a00060d60c7bb6dc02c6b97b8073, 0x7a766b65279d0037b82c57cd37909635a2ed06949e7ec62a5ba34760d62636117f1db77b75b46e7b615431a09375233b0e93020bd1f518a3830a53a24c423304c0000dd6d63b77ca0032e803057913681c6ce09a6d002a0006dc00a02c006003, 0x2a0007a773b33b7d902c3ce65266b17f45d0997517247b675b79e75231a0e94540bd1f501e38345a0a53a237d4792337fd01636e5281fb76d2bd38c01e0002ed0b364882a0a70007ca6c97ba0f781c3347bb0dd6d63b700a02c83100645d011, 0x62762636149e5b610809901e15401e00000a0d702c7e902a2bc7c900907c7c82e27157ba02a00000a0d702c7e96d10110067a779d0037ca0dd8316c96d63b702a7ba7bb0ac3340f781c04c5a92da62762636149e60d5b61080a762a09901e154, 0x7cb6c902c0f783181c02a0473b02dd1082bf77b04c5b419e5a960d49e47034800600002c0117c20596370262ed62a02a00000a0110067a779d0030d77e939d6d102c02a00502b3970096a92ed2bc0da7ca6c90f781c6ce09a6d062a04c5a92da, 0x6941b7b803009900057904204c2c02bb7c207404a1a17bd04a00009c0c104c00001e00a0110037ba7bb7007217bd7c87c90062c10420a07c20593ac7bc0c16ed10a1ad6f06286f12ed18b6372d40060007ba7bb7bd7c87c901e00a0060037ca, 0x1100301e0062e857904a7ca0dd3797cb6c96d602c3b78310990f70361e90594aa69d0635fb8330060007ca7cb02c0110032e87cd57981c6ce09a0960997c20594aa2dc2e335a5bc2cf0d860116d0990000030112ed7ca7cb2e80472e42dd732, 0x1e6ba2bc7c600d7b82bb7485a92f800a00000a0066dc02c6800035790027cd2c801e0997e90da2e20302e16887b85ff4b406915c64801e00004703681a0990006dc02c7cd2c800201105906201e81b6f801e0006611dd6094aa16d01e00000a, 0x871120de0860692b014f30a5ce4bc1e30730b21611350151d22a22513174875540fc0150006930212bc0690007ba7bb5785692cd02100000a01137a0036dc2e85796466442c75eb6b97b85a944d2f863001e0000036dc00a01102c0212e8579, 0x7b762a3452362fe01e0007b709b07d7a800a7ab74e72c70f3666503587a903575f78877765803478001b7dd3821593b234d3bf34e37738b01c3a114538c20900805678f65f7540036dc01126d29901e7ba0022912b75142312fe33a029345, 0x7a87b72ee2ea7ab74e72c70f3666503587a903575f78877765803478001b7dd3821593b234d3bf37765f6340521232b128c5630ad0000730027bb7ba00a36670f0032d42cd64861b2ea2ee0c561d2810526410cd09c0007b762833a2362fe099, 0x7d09b6b939100a7ab74e72c70f3666503587a903575f78877765803478001b7dd3821593b234d3bf0080157c17ba06c2a027607320918d09c60c60d1762ce05257c7d91ba7342220d90520000736b936670f6dc2ea0ad2c20cb633052052000, 0x65035803575f78877703478001b7dd38220901e01530809c60d0520125aa0810520000812c10ab0810007a87b76dc00300a72c74e70f6587a978f0567ab36665035803575f78877703478001b7dd38220901e0153082bc05256d0520007a87b7, 0x300a72c74e70f6587a978f0567ab36665035803575f78877703478001b7dd38220901e0157c17ba06c7bb3083910522ca57d0d60192da0810216042e70520006426402e42c10210210007a87b76dc00300a72c74e70f6587a978f0567ab366, 0x74e70f6587a978f0567ab36665035803575f78877703478001b7dd38220901e0157c17ba06c6ad05208756d0122660520007a87ba01530800a72c3587a903575f70f6580563666506dc0ec2bc0810c95700870e67fa0870007a87b70736b96dc, 0x520007b77a801500a36672c3587a903575f70f65078877765803478001b7ab74e7dd3821593b234d34e20905678f65f7540036dc01e0991120520875eb5ce56d0121830c41cc0a118657030a0fb1e31d349101e0007a87b70736dc00300a72c, 0x1c2090082f205678f7846dc5a45ae1c001a0300fb7f206e2762a02124495625171f40ae2361f64b301a00001556d05201e0036dc02f2e857909681a7cd2ca5a40133dd2f808700001e01500a0036dc6bb5eb6ba56d02f2e857981a5a41bb173, 0x2a02122cd1d22a225106e5625174f355c50a4241f62462771e212a0995434ed4590680005991ae0990007a87b701556d0526b900a7ab70f36665072c3587a903575f78877765803478001b7dd74e3821593b234d3773bf00301e2ab65f28738b, 0x6be5700810ec1c07f20800007b77a80526b900a7ab70f36665072c3587a903575f78877765803478001b7dd74e3821593b234d3773bf00301e2ab65f2870153087c134e38b01c31c3a100805678f7546dc68056d0121cc08701a68306c068276, 0x3b234d3bf37700865f00306c32d7e62e80d601901900005201e01530800a6dc68060a56d6ba6bc0816830ec2c13dc7e908700005201e01530800a6dc0686ba2bc6bc08060a0810ec3990c90680008277f20810006dc0526ba6bc01530800a080, 0x3503475f78001b7dd3821590083b234d3773bf01501e0520680870800120195a41c001a0302e102f32d0f42fc2e864401300a0007a87b708708006805201e0157c100a7ab74e72c70f3666503587a903575f78877765803478001b7dd382159, 0x7ba58a2e16400132c46613801202e80130006dc0367ba5a458a2e16402c25740e16641c06b900a0120f45e602f2e82d85797cd0d46092db15c33761f01300063363615c0120007a87b76dc00300a65070f72c3583667ab74e7a978865f658777, 0x72c77f06d05d0fc0ee30401e0002aa28522801e01e0002952432b951a01e0007a87b71300157847d77d277776179773a03503400865075f78038201b7dd01a0007a878473772c77f06d05d0fc0ee30401900031136673a0150006dc0366645a4, 0x3114e80561613fb01e0007a87a933b73b77777631131a0320bd05200009b07d7a87b718d17601e35873b79d24f31235c77777675231a1bc32a38301e0007a87b713079701577701901a01e0483103bf34d01e0007b77a81307847d701e78f737, 0x78778627c31175232781305675b0321bc8108161aa3fb31a1590083ba16115f0bd07f38b0dc1f309f7f84ea35e13537f3de2692a353b0680680005990d206800009b7a807d18d1d71766dc5f361101e7a979d24f31235c65805277978627c2bd, 0xfb6ad03505603401a08832275f40404806d02406e16115f36e7344e94734752222860b44c30240007b77a81300157d276178479d73a0d07d824f31277f7da36a73966c32508000009b7b77a807d18d2c21767a979d24f31235c36a658052779, 0x5a47ba2e207c0e16dc0366641c06996613800b92db1761206402e82c232e58d62d01218d0f446f5e601e06802435873b79d24f31235c77777675231a1bc32a38302400009b07d7b77a82e262d18d2c217613079701578476177708065072c65f, 0x1675328d76d0481df1513203be25f24d2b254a5402c22c403c0122980f420f37e5c21b30160003813830cc21e44907138872f0be7100880005a40e16dc0366641c07ba06d0b937e6400f42c22c40120870005c21b306d00007d09b7a87b7013, 0x1c07ba33b35873b79d3120167847777897cf7b17ce73f3741ac21038321e29805d06037e5c21b301600009b07d7a87b76641c035879d3126dc5a40e173b47233b0367ba6b975172431175205877603479e64c31a32a45438308821e7fd80f36e, 0x7847d77777617977ba2e207c0e16dc79d73a0d07d07d831205815003977f7da38236f0ee66c1ab20904676d7db39435744939b0440fb1fd19a25f80830439e0e505d02200c1273d92c402e54b00c0002fa0220220007a87b75a40e16dc036664, 0x25f3de06435e1f33c137f0df29e2a32b230455800e00e0002fa2730160007a86dc66402408702f0135a40e17ba2e21c06b900a01613001500c65072c17c0fb03575f05e18330406e5f31c42e82ed09600c00007d09b7b77a85a41300157d21e8, 0x43908200e00013f4df00e0007a802408766400c7a900e7cf01000c0007b707d09b7a81c07a979d3127d95a40e16dc65805205877978778678801627c31175232781375b03236b81079414852664c31a15900820941881534b09f0bd07f38b0dc, 0x7d09b7b77f279d6580587d973a77b75b79e73b75280731a80a32a7d53837532338103ef20b01600009b07d7a87b762d7f279d62e24f18d00a6dc7247107856667cf1307b17ce05d0e878a0fd21073f0a90100701d680829867602021f31b00e, 0xe6580584040160527797863113271f00328103ba22000c00009b07d7a87b77f279d65805824f18d2d17d90e17ba2e20163117497847d278605d7d032a77f7d83827da7390ee20922066c3ef4493252350666ad6113e72db1047e20160007a8, 0x1361b2e962d62e08a3240160000092cf6645ab2bc01300000c6645a47ba6996613804941200623dd6436422ca2c232e6372e900e00007d09b7a86641c05a47ba00a6dc2e20e10130247d908702f00c6092d87f209679d2e857762d62e18d24f, 0x37831e2b72b114539826125e4fa00c00000c6641c05a47ba6b96dc0252fc02b2e149457758a5797e25c106d02f0162ce6232532df6416012e301362e2e906361f2d90130007a85797ba5a42fc2e102b00a6092d87f22d179d6230582dc7de605, 0x7c202b2fc4aa2e14945bd7e25c12dc0456233db3897847d777b6587a946400e0007a87b709b07d6645a47ba6dc00c00e2fc01349467075165872b57906d18770f6666791307b10bc02f01078a0a973f27239030978638376a7750ea1e766c78b, 0x5a47ba00e0362e20870130b92db5e42c401237a46f83279d6090071410502e87cd0d415c61f00e0007b86dc02c0111c07ba00a5792e81415bd62e01379d0071f96093112d16233407cf0130003664440130007b77a800c7b86dc02c5a47ba6b9, 0x62e7c25e60362db01246f0133bc2ce2d201e57a0672c80160007b707d7a809b18d66179d31217602c01162543a75172431175208a45d3ce75b3fb31a1611060e911f7b33de0b02100c209f3024be16701300000c6b97b844d6dc02c0116641c0, 0x21923a38301600009b7a879d6dc02c01105d08b0194097106667cf7b17ce1670e873f09845d0931ef1443d301e01900071070f11e11f64901e00001977b01900000c7b87ba01100e6611202e85bd1416b95a46994945e444d6dc02c6641c032e, 0x65877726d01a29128004831034d3bf3bd2992a62b755b00c00007d09b7a87b700c7b86b97ba5a400e6994945e46611201c017644d6dc02c01166479d3120162e915e2e263719102b03f14001975172431175208f45d75b31a0e980809f4493f7, 0x15e8222c201e0006371382d80190006dc00c4111c05a47ba6b92bb0164943dc2fc0160005c15c22d20160007ba6b902c7b82bc44d07c00d15e2e22c002b00e0007a87b77ba00c0117b800e6996611202e85bd01665070f72c3583667a978865f, 0x79d09001f01f0007b77a807d79d7867847777d777b7d073b3b977f38227f0e70af11d20922030345b16101f4ba01f0002fa01f01f0007a879d6667cf7b17ce1b173f0600701d61ce60e1e142d0890220002d25a75b51c02e02cd6e25be6e1, 0x9b7b700a5a47ba6dc00c0166993dc6ba6bc8274111c06b900e59d2bc5e52c201908349432108179d17601e2d057657c1232d95d72e96452eb62b02265807101f31175280775b79e22305680a80931a73b0527d509532a75344938381022201e, 0x5d7d777b7d040977f38216722076b29821202200009b07d1767ba2e97722d96452eb02401f1b10226242d101f0007a807d09b7b779d7ba7517243117528071f075b79e22305680a80931a73b0527d509532a7534493838102220240007a807d, 0x1c000c6ba4116bc17608182779d00e01659d6992bc3214943dc5aa5e50836432c219101901e5bb2e758d01f5d962c12665807108f02231175280701475b79e05680a80931a7d50951154493cb12a18c3d87b319c00c00009b7a87b779d1c0784, 0x27e601481b1206f800c0006b968000c4b400a68300e6885dd7e97e62cc01462762600d1b42c10140006806836dc7e00142bc5aa2c12db7e901400068068300a00d7e62d30530110140002d34ac01100e00009b7b707d7a86b900a6dc7ba5a4, 0x2da5772d848e63734460338f5e32c857a2ce46904501e0002c209e01900000c0145ac00a6dc5eb6bb6ba6640162d83425a47ba0360b92e264032e2c201201200001102f0160006dc00c6bb6ba5eb00a68068381a00e01400000a68000c68300e, 0x5ac6640162d801264464615c00a00000c0145ac00a6dc5eb6bb6ba6640162d83425a47ba2e801202701964248e2da5e36416375772c834457a60338f01e2dc6610452bf01200000c0145ac7ba6dc5eb6bb6ba6640162e85a434201200a019642, 0x5a32bc01900000a1b06ba7c66bc8276bf0124118232d02d261a6c115c61701400000a1b06ba7c66bc8274115a48237ba2d757b2d02d262301201200030b46f01101200000a1b06ba7c66bc8278233193ec2d700c0006dc00a00c6bb5eb6ba014, 0xc00001159401f0008237ba1b057557b0312e74212e907c32e2bc2e802c5d95962bb01e00000a01401e35601400000a1b000c7ba6ba7c66bc82741182301457b4212e907c2bc02c0195750315a43dc49464264332e2782e82c059601e00007c, 0x7c668000c68d0c026b4948237b85e103e2756426436612d931957b2e80f301400000c5ea00a8232d92cb5ae0120005a400a8237ba1b06ba7c66bc41182700c0120146a23ad3dc49464264301e2d02d261a2d901f2e832e2e963759530c2bc02c, 0x2e20a462e3286400225ae6092d06256112e56332ea5b902402e0140007b77a829f70f74e7a965878f06f05f22121229802e00007d09b73772c7cf7de65808a06105b0240002d52d22816250220000f26426430f32c001e0005a47ba00a1b06ba, 0x5a47ba00a1b06ba7c668000c68d0c026b4945ea31957b01f2e801e2db2e203e62d62e0a46403282e76362de2e561101400000a01201f01401200000a01459c5a47ba1b06ba7c668000c68d0c026b4945ab5ea82331957b2e856858b01e2db2c1, 0x61603e1cb5686402e76362e56112d16091765f318d07c5ab01e79d31224f35c26465875b75223931a1bc1683837f87b332a1fa4a321f2080522ba32701e0007a807d65070f3583667a90fb11265803547108d05f75f16819006e40901e000012, 0x2ce57c1760a407c65877b75b05f23975231a1680f01067f87b31fa4a321f2082ba2984ba32775316033b73f1e04351983d502200009b07d7a87b700a82301200c5ea1b06ba7c60142c96467ba6482e92e86805a468d0c026b49462d62e1232db, 0x2ce57c07c82379d31202272471078505478a21f20844902200007d7b709b7a801200c5ea00a1b06ba7c60142c96467ba6482e92e86805a468d0c026b49462d62e1232db61603e1cb5686402e76362e56112d16095ab82379d3125f32d601e004, 0x65f0fb0e603573375f02406e80801e00075f73f6527b17950561b00553767b20240007b701200c5ab5ea00a1b06ba7c60142c96467ba6482e92e86805a468d0c026b49462d62e1232db61603e1cb5686402e76362e56112d16095f32d601e004, 0x73b3b90e70fc0808080040542ce57c0040007a87b701200c5ea00a1b06ba7c60142c96485ab6467ba2e92e862d5a468068d0c026b49462e12303e6402e76362e52db6161cb5686112d15f32d660907c01e0042ce57c02265070f3583667a9788, 0x8087da36f0fb66c3940220000542c41b001e0007a801200c5ea00a1b06ba7c60142c96467ba6482e907c5a468068d0c026b4945ab8232e862d62e1232db03e6161cb6405682e76362e56112d16095f32d601e73772c3117cf31278478677777f, 0x49463a2c06400221761910a46350f265877b75b08f05f75231a4090f01651683047f87b30c209f1fa2942082ba32728d02e02e00013f4f102e0007b77a807d09b73772c3117cf31201e7847867777d27d065877f7d873b3b938208f0e70d022a, 0x1159663a2c06405ea0142c96466482e907c5ab82379d31202e7247107856661307ce01e78a20873f33b4491ac21e38302e00009b07d7a87b700c5ab00a82379d3121b00125ea6ba7c60142c96467ba6482e907c0040115965a468068d0c026b, 0x26b49401200401159663a2c06406355ea0142c96466482e907c5ab82302202e65070f3583667ab7a978865f65801a7771ed03503473331075f02478034d01b09134e42c1c50220007a87b75a47ba00a1b06ba7c668000c68d0c026b494012004, 0x6800044b400a1b068d5db0c000c00000a1b06ba7c66807ba5a400c5ea5ab68d0c026b4940120142c96466482e900401159663a57d2c00f26356402db2d602260960d5f72d12e76255752e00040007b77a85a47ba00a1b06ba7c668000c68d0c0, 0x6ba7c68220123ac5673a82e77bf5665756e62e06e557c6e36e11ff2cb00e01f5702e87b808501200068000468300a1b06ba7c62c000c2bb0125a17b82e75b65752cc2e05ca01200068000468300a1b02bb10c5a15b72e72cd5755cb2e0012000, 0xc5ea6836ba7c67c159c06c2c13286052cd2d463b61b2cb2de57b02f0000c068a68c02e0005a868000468300a1b06ba7c600d0147c157006c2cc00e57d1ff7722ca5ea2c764402200000a1b07c22c100c2bc02c0140000046ef68068300a1b0, 0x5ea00c06c2c140a6392cb0220000120046ef6804b400a1b06ba7c631968863e5dd2c96462cb5a83a82c03ac02f0006800044b468300a1b00125a80222bb68d0c063f02e00e02f6042c30120006800044b400a1b00125a80222bb68d02e0c063f, 0x7b80852e803c00c5cd2c02e35670390002bc02c03c00002200468068300e60d2d42cd00901200a1b06ba7c657056e2c063e64000c2da6bc2bb2bc58357d6be6962d061b03900000468068300e60d2d400901200a1b06ba7c65a80220142bb7c1, 0x468300a1b06ba7c601202f00e02203960d0092d40447c157056806c2c040a5a563e5ff2bc2bb2e15a10732ee63409701200068000468302f00e60d00903900a1b06ba7c67b803c5b104400068000468300a1b06ba7c600e60d009022039011, 0x126800046832da2e11d70ac0390002322c100957202f0006ba7c60226b97bf7ba6806846860022cd5a35aa0eb2db0b663e2bb2e75de0220007ba2cd5cf5ea1662bc2bb5aa2db5dd5de2e702200001200400a1b02e81382d42e9019019000680, 0x2e62df5f06c16c36c402f0005796dd6de59a2c06eb5922d95676ef2ee5755886e66e56e34b86ee6e12cb04400056860a00a1b02bb59c2bc0047c106c0126806836ba7c60195d00221d75cb2d257b2d940a2d45aa02f5ff03963e5de18502f000, 0xbc2082af2fe0440000047c106c0126804b468300a1b06ba7c62bb02f2cc00e58357d3196882ca5de6462c02d963e5662e02e75bc02f00000a1b02bb59c2bc6ba7c66bc0126800044b460a56802f3196882d95de6460442d76965ff63d6c057d, 0x27678f0342871160482124c073436e2370440007a87b700a1b02c05de6ba7c662a04465070f72c35836674e7a978865f0e611265878f03573305f21223d02415a7fa07b0240007a87b700a1b06ba7c607301279d24f11667075172b78a784054, 0x6436415de60a5682e61760242e813801f57d2d42e92cb2df69a61161a83915718d04479d24f1166707516581870a96667b17ce41473f0601ce0651e143002400009b07d7a87b718d16901200a1b06ba7c665070f72c35874e7a978865f65801a, 0x7c60247b808502f2c05a503c00956f2f12c303963d02400000a1b06ba7c67b80126800044b468301400956f4705a95e600e2bb02e68d02f00007d09b7a80126800044b468300a1b06ba7c67c159c06c02f5ea68d59e00c3280c002e04e2c000e, 0x1916618504e2d940a57c2d418b5ff03963e03900000400a1b00976342c15aa6392d404e00001200a3197722d90450000243ac01268000468300a8225664b960a6e100e3190027721ff2ee3a86f35766f06f200200001268000468300a1b06ba, 0x11604821273436e2222374cd05300000a1b002400d00203901401259601f2d905000002401268000468300a1b06ba7c604500e03959e00c5b12e37b87bc58d2e859601f2d903900068000468302404500e00a1b000d0126ba7c603c10c321568, 0x502e87bc6ba7c60737c106c01279d24f11667075165872b1877b10bc0603832af2131d005500007d09b7a87b716900a1b06ba7c602400204568000468300e00d0390145680502e80737bc18d7c106c01217670f72c35874e7a965801a78f034, 0x6416332c105500009b07d7a800a1b06ba7c602400204568000468300e00d0390145680502e80737bc18d01216905379d0551165cd6286707516581870ef11405d7b13c90890530007a87b702400204568000468300e00a1b000d039014568, 0x2e562824f05e0712de6257e05aa2db18d17678478605d40816706271077b7777d27d70e077f3b932a7397da32566c0620007a879d78600a1b06ba7c67d81197cf14408d0f023f0620007a87b779d67075172b78a78405d0bc2343831d020f05e, 0x31175275b34708d31a0f011a23f0603003020bd16738303220f2330234c002300007d09b7b77a801200279d02404568000468300e00a1b000d0390145680502e83ac2d957b2d26f16f03a80535ea0696ba7c607310c04e7c106c2ca7bc58f055, 0x34d15a3bf03a2b651802300007d7a809b7b768000468302400204500e00a1b000d0390143ac0122d957b2d26f16f03a80535ea10c04e7c106c6ba7c60502ca5682e87bc58f0552de6257e05aa2c15ff2db0732e562806918d79d24f05e062724, 0x3a0007a87b702400204568000468300e00a1b000d0390145680502e87bc7c106c6ba7c62ca3ac0122d957b2d26f16f03a858f0535ea10c04e0552de6257e05aa2c12db5ff02370f72c35836674e7a965877708d29001a27678f04831021223d, 0x1200468068300200a1b04b40c068d68e68f6902ce6f16f03a83ac5bc68800e59c56856e10c0195cb02202200001268000468300a1b06ba7c682202400d00204503900e01402357c2d26e45836e36e10535de2da5ff03a0020005e664304b, 0xa1b06ba7c60117b87b90855a92e82c35d063d10b2e35cd0240000225de00201268000468300a1b000c2c03ac3a86f06f16f22ce3075b92e30230000020126800044b468300a1b06ba7c66880c000e68d68e68f6902ce0227b85a95ca2da022, 0x7c68220220236bc6be02431902e68e68f3180392d56462d72c94b96e102200069562f03900000200a1b06ba7c60236bc6be0225de01268000468300e0247c159c56856e06c2bc01918504e63e5dd42104b2d45aa02400068000468300e0225de, 0x1666ba7c607318d0121760020773886790fb0ed11246703900000a1b00222bb00d03c68000468302300e56e3210026ba7c66bc6be6bf0122d22d057c0b86c12d52ca61702400002200a8221ff0456e14b90230000020126800044b400a1b06ba]
private def sub_c_0_9 : List Nat := [0x6800044b468300a1b06ba7c66bc2bb6be00d03c2bc02300e56e56801907316602457b82b42157c2d42ce5aa6902c168f68e0390c062863e63d2e501900007d09b7a802200a8221b02bb00d03c68000468302300e56e0246e46e36e1169568019, 0x6800046834b400a1b001968d02e00e0c000c6ba7c60735cd0237bc62a2c002f63f5682e52e602102100007d09b7a87b70195cd00a1b06ba7c60730121760225ea16900218d0773886797340fb1120ba46738209d2222374cd023000022002012, 0x68d02e00e00c0120232c002f02456862c2e82e91380230006800046834b400a1b001968d02e00e0c000c2c002f63f59c5682c12e66430240000216800046834b400a1b001968d02e00e5ea0126ba7c65762d257b2d92c964808c011596023000, 0x1968d02e00e0220125682e85963150020007a80230216800046834b400a1b001968d02e00e0c000c5ea0220020126ba7c62c002f63f7c159c56806c2c12e832864357d3152df61a2ce1575b904407779d0020000216800046834b400a1b0019, 0x3a112402c7c36d50dd00400068000a1b06ba7c60046834b401968d00c02e00e00256e60c0117b80090850142e82c05cd7bc2e30020006800044b400a1b001968d02e6836ba7c60210020117b82e80850020000020230216800046834b400a1b0, 0x2d800a6b92bf5a64a239d3360040000026cb6e24b88225a703d4aa81d2db49e35a00a0007a80027ba6e24b88227bb7be0112c500e5a900660c2c365070f72c3583667ab7a937a2d478865801a77703503463704831075f78038b34d01b01c3bd, 0x40117be7217bd6e20c17c84b87c98220a07ca7cd7cb6c902c0f76cb81c6ce09a09637a0062cc2d800a6b92bf0845b214c61449e00a0000020117ba7bb7be7217bd6e27c84b87c98220040c10a07ca3347cd7cb6c902c0f76cb81c09637a006, 0x5a22d382362e2d860960862d12137a79d7847867777d247877f7d873b3b97390d03257da66c01200079d24f79e0ed6ad31106a05d00e0000026946978232fc4aa2f85fb00c00000257900a8231e969d7e95fb04a2c237963f3ea00a000002579, 0x64032e5e60da7d902c2c660812124f65805800e01231175217b75b5f331a0e93c50aa01406707a3240140007b707d7a809b11f75231179d0582bf62561f0a861d07844f1067b30b03e021030205a1673f30140000027b77a800a0112c50042e8, 0x2d86090143bc62502c2c62da64032e5e62bf61f0a861d38965808a05818d7d960831140375b07817431a3fb0e911f10606b3e001900009b07d0027b77a800a0112c50042e85a22d32d860937a79d00c8230367e92e262e62d18d5bd6946972da, 0x62e62d18d0da7d902c2c660837a2d879d6090143bc62561f1c80a861d38965805808a0197843437d77d03fb38217417220933e4cc24301400007d00209b7a801137a79d00400a2e82c55a22d300c8237ca7cb0367e92e262d62e5bd6946970da, 0x3639d63301900005963701400000200a0112c50042e85a22d38237ca7cb02c2c66946975bd00c0360da01461b6482d11c839d63300c00007d0027a87b709b00a0112c50042e85a22d38235bd6946977ca7cb00c0367e92da6402e232e5e62bf, 0x7e92e262e6946970da60800c6613f52ce62502c2c63ac6ec82b61d38965808a2d878478634377705d7d77d073b3b938226d29528520922751f52020c23021b45002100000200a0112c50042e85a22d300c6618237ca7cb02c2c66086482d5014, 0x2e262e18d6946970da37a79d00c3ac6ec66102c2c66083f582b2ce61d62538965808a02131145d75b07831a0e911f1063e00b005a30202216702100013f40e0220000027a87b701101937a79d00a2c50042e85a22d38237ca7cb5bd16e141036, 0x9b17f2332293f802e00007d09b7b717f18d0243832332294d00240000bd23518902400011f1060b002300009b7b77523003020bd17416738345a21e2334cd02200000207d7a809b00a0112c50042e85a22d38237ca7cb0195bd16e1410367e9, 0x2c50042e85a22d36618237ca7cb02c2c66946976085bd03616e7e90da1412e262e18d02157c3bc12124f00e65801231175245d75b31a0e90f502202361106717f07a3ff1617f87b367d75321036b81002414602e38332a23507f0a600e00007d, 0x1912b57ca7cb02c02b37a3ac6ec2c66087243117523ce75b31a0e911f0120bd38303245a21e23a01573b14e4a35250c84811631843e60210000027a875b31a11f2e82c530034109316401200009b07d7a80027b701101937a79d00c3ac6ec00a, 0x7891e21ca7f773b3b977f0d07390ee11349600c0007a879d05d7847d021023421f7cf1304503ce73b0294a352402400009b07d7b77a800200a0112c50042e85a22d300c6615bd6946970192d882300e0595fa2da5a61411235763bc7c264232e, 0x200c6ba00a0112c50042e85a22d38236bd0746bc00e0000027a87b700a0112c50042e85a22d36946976088235bd7ca7cb02c00c3ac6616ec01937a2d879d00e7c20592b55fa5a62da14164212332e5763bc021784786343024374381666, 0x40116ba03c0740d70f104a2c12e87c205916c32e16d00a00000201100400a2c52e85a25bd2d382360800c6ba00e8276bf2d16c101983007c03c00400000201100a2c50042e85a22d300e8272d800c6946978235bd2e90b50da014042180019, 0xdd7cb6d602c3b78316be6bf00c57937900e0067f237a10e09681c6ce6cf00a0000027cd5797ca7cb02c8310dd6d63b70040112d86460143f52c76c10472d02d10da62600e0000020dd6d63b72c52e85a25bd2d82d16486c13f500c00000207c, 0x7ba7bb7be7217bd69302103c0a00740d704c1a12c62d301400637a00a00000201100a7ba6937bb7ca3348317cb6c90f76cb81c6be6bf1296c46c50192c52d30855a90a72c36c60210000027ca7cb01100e09600637a01900000200401100a7ca, 0x66cf5747f26ce0f700c00000200a0117ba7bb7bd7c87c90217ca3347cb6c902c0f76cb83181c6be6bf1290196c42c50850a702a0eb0210000027bb7ba7bd7c87c97217be01103c0a00740d704c1a12d316c01400637a02100000201107c00a, 0xc00000a6bd0746bc00a00000201100a02100c00e2c52e82e90035bd2d30b56948276972d80da01404218000a00000200c6ba02157904c04a0d739d7222bb7b837e00e0000020210040117ca0dd7cb6c96d602c3b78316be6bf00c57900e019, 0x19132e5763bc2ce3f500c75172431175208f3ce75b31a0e93de01209f0bd3f738323a00c00000207d7b709b7a819100417601137a79d00a6ba7ca7cb0dd6d63b731202c08b78602405d37438138240978920922a16773b3b933e26d295243523, 0x437a79d0070133bc2d206812106708061173b77777631131a45d0e902302200700000207d09b7a87b70112e80032d36946971417b86b944d00a6ba7ca7cb02c8310dd6d63b70040367c201437a2d879d6095fa6013121762f82fc64203f123, 0x2d369469700c7e90da02b2f82e264032e5e60072d82d161b0070000020112e80032d300a6ba7ca7cb02c02b6946970da7e98310076486331c800700000209b07d7a80112e80032d36092e262e18d00a6ba7ca7cb02c83157e6946970dd6d63b7, 0x2cc81c6ce2ed09a00e2e163f7ea7327e760100e0002fc5e42dd81d1d700e00000200a6ba0077cd3795797b87ca7cb02c8310047e90da37e69d0302f82c71e92cc64044c1d781d00c0000027b86b944d00a6ba7ca7cb02c8310112e80035bd141, 0x960142c70471431027e90da48000c00000200a6ba7ca7cb02c8310077cd00c00e6460142c70470070000020075797b86b944d01137a0062d800e1e95fa69d00e00000201137a0062d800c00a6ba0073795797b86b944d7ca7cb6c90040f7085, 0x201100c2e80032c55bd00700a6ba7ca7cb16e2d80595a600e00000200700a6ba7ca7cb0dd6d63b702c01157937900c37a0062d859f5a62ed05939d16e5bd1562db2e207e00c00000200a6ba7cd3795790077ca7cb02c8310dd6d63b7646, 0x7e00c00000200a6ba7ca7cb6c90037ba0f781c33402c8310dd6d63b70040110960146482c52d382a0065a972c3662c363313d7ea2f900700000200a6ba7ca7cb02c83101100700c2c52e85bd0032d369469700e01403639d0da5a661b2d1003, 0x8544d2ed62a00e0260da61f1d760b0283117cf7497847d27d010008665877f1ca1d23826110580ee1130fc2094912fe1a200300063f15200e00000200701137a0062d800a6ba7ca7cb02c0037bb7ba72171f71e6c90f781c5a605939d0eb2dd, 0x70038226df4b80040116a96e32d36e46e53196e62ec6a700a0000020038226df0040117ba7bf2d31ee3196a70070007a80027b700401100a6ba7ca0dd7cb6d602c3b78310033347ba7bb00737a79d0062d32cc2d83797cd82a00c6b97b85c8, 0x78a0bc02e3830070000022c52e85a20120000020031b06ba8226df0042d72c900a00e0000f16bb00a0000020031b06ba8226df0040112d800700a8276096bd7b86bc2c931957b6a100c2e82d23015d357610a00700000270a0a463d00c000002, 0x5409044b0140007a870f72c3587a965807805f03500e01300013f40d00e00000207d09b7b70038226df1b000401137a79d00700e31957b6a12c501203c5a25a97bb7bf2ed2c362862a10a18d24f63d0ac2da6271d75c57de5b605b06167072b, 0x2112276703f206100e00007d09b00279d0038226df1690140196587d006102100e00e0007a872431175b7fc31a0210007a86661307ce73f33b1ac0190000027b77a879d0038226df1b074938320724022501475172405f75b00e31a7fc014000, 0x209b07d0112c55a92c30127bb7ba5a20031b06a103c57b0078226df0046335df63d0970ac2da2c661b6271d75c564817f6f85b66f61696f401300e00e00000e62862a2ea00e00007d09b0027b70038226df16917f79d7de00e38138278a, 0x2da2c61d76485b62cb00c0000020112c50031b000457b6a103c00e2d37ba2e85d30136612d257610a00c00e00000200c70a5df00c0000020031b003c30127503e70a5df0130000020036a18224b81b001101204100e0422c16ed7c23ac2c000e, 0x2d47ba2e961c00c00000200e0070031b06ba00401100c02c03c6bb2c67c900907c00d6bc6487c80052bb2d97155a16097ba0312e82e257562b5f92d02ea6bf6176c100c00000200e0112c50070038226df00400c70a5e16a92d363d0120ac12c, 0x6fd0070000037c10040000020040038221b04b86df6ba00700c5796466443192cb2d94c70425a17bf5756e66e56e31e91c869d69f2d08335f96a31076a46bb6c16bc6bf0030000020070038226df1b001100e00c0422cb6482c67127c92c15aa, 0x8087d50f000b25624c1da4850a53a20121687f87b31fa1fc0370120007b709b07d7a836672431175b31a75106f05f75240f4091cd16017516b1fa7b34bb2080120000021e901100000d7be00e0000040027ed00d0000020072c500c000004002, 0x6250125b72cf5b96a40120000037b709b00700207d7a86946971e969d7e931982303157562f1c82d063e8212e06252d91911b004c8226df59c5f963d10c8385b92cf60d0a20517517243113667523524d875b79e06f79d0e311964c31a81534b, 0x5966df8227e90250e10130000026946971e969d7e98221b08233196df6ba0126462d72c900a0120000026946971e969d7e98226df3192cb0120120000026946971e969d7e982331982169f5f91b06a362f63e2d90311c85a15752d02ea2e05c6, 0x3281b08236376332634112d62746075ff2e913409e2d957d5962d12bb61a5d92e01235750050000030020070122c559664a2c60130141b06ba8237ba2e95a302700a7220e169e2702d66350210002bf6b95ed0140000030070020122c564a2c6, 0x2d96090130000070030020122c559664a2c601301402100501f2c90220050000020070030122c67ba2e95a32c563d5f92672d66350220000030020070130122c564a2c657d6946970e12da0050050000277b80f202b04005c63d6417ba0056b9, 0x7ba2da63c6406350e12db2e21c82882d566101f8230312d757561b2d00210002c45a86042bf2d161161b2ec2d75a001f0000070020030122c557d6946972c60130e12da0f20402636431b03842c40130000020070050122c57e902282301f2d7, 0x5a173a27f0150d02767497867d031a38266523c2112202873fa5275242300150007a80077b75a15fc6097ba65070f72c35874e7a978865f65806f08d27678f27f28722121252445752722c0220000030020070122c501364959800557d694697, 0x150007a807d09b7b702279d5fc1916091946584d809401573b05277777631175280735231a79e11932a7d53837532408103fa23e01500009b07d7a87b75fc6584d802279d1916097ba0157797877868073521f03270b10150000077a87b779d, 0x200d7a80077b70130122c50217e98226df69c63e8231385fc6490050315752e06092d05c666158b1b063d59857d7086946977ba63570770570470202279d0157247107856667cf1307b17ce01e0ef78a0fd20873f06007033b1ce3d444919b, 0x6b401300000d0020057be5796816a97e963d63e8223564b80182de4b96231382e05a80120000070030020122c50050135986490217e963d63e5f98221b08230316df13857558b69c6095fc2e02d02d75c60152685b760d0220b704f005000003, 0x83801219477b75b79e06015475231a73b05232a3832407fd3fa4361e81a33260220007a800779d7106667cf7b17ce0ef10573f0600791de3d50210005a66ba2c16bc5fd6be01e00000701500270b01500000370901500000d0057be6cb5a57e4, 0x78380057be6a95796816497432c48226df2c92e06232de63563c19164a19468279d02165808f09431302231174941e7867d077717e16838273b3b92112272852764bf02100009b07d00d0070027a87b70057be6a957968164a64979d658094, 0x1380126aa6ac6ae6b06b264964a5987437bb5a15a82ee2c457558b1b02e02e16ba62363c2d02de2e200a60b5fd01e2cf5be02165070f72c3583667ab7a912d78865801a77703467a04831078073134d1243bd01e00000309b00d00207d7b77a8, 0x5a00a82ee2e13a95f701f5b02cf01e00001500300200d0120057be6aa6ac6ae6b06b26a957968164964a7436827bb70c13801e2cb0188224aa81d2c22e22d72d163361b2c75a52cf5f72ee2ea5d201800000d0037b77a80020057be6a9579681, 0x68164964a7437bb0186e24b88222c201e2d55936356ba2e17220a86b901800000d0020050186e24b88227be6a974381d01e01e00000300200d0120057be7bb6a97430186e24b88224aa2e22c22c46aa6ac6ae6b06b257968164964a6825a82cb, 0x5936bd6ba01e00001500d0030020040180130057be6aa6ac6ae6b06b26a957968164964a68270c2d92ce2d55a76235930012d16ba00a00a0006b98224b84b91b06fd7ed3287be5796816a90016482d900100000d0020030130120057be6a9579, 0x300d00201801e5e00057be6a90127bb6402e157968100a10d6ef5987432bc2930255a12e201700a00001500200d0030057be6a90127bb0186402e157968100a10d0136aa6ac6ae6b06b264964a68270c69c6b95a15b22ee2d162b6c12ea6bf, 0x2554850180007a877b75b07008e80731a83411a0170000023ac1ad6ec6ed0130000020056946971e969d00a1b03192c082101200000237904c00a00000d0020070030057be5797bb6a968164a0120130186402e101e5e000a3fe58a82a005000, 0x2dc2fc4aa57d16d2d72d161b6237be17c79d0187246667cf7b17ce08b73f0700601eb1d642e01800009b07d00d0037b77a80020077be17c79d57d8391948387d96580580944060173117497847867777d277f73b3b97390ee1041500d031f24b, 0x2ce2cb5ae0210002fa1b801f0002ef2f464b72312f1a71ac33838338130e33f1be0bb34931b3321fc1fb0cf3a53a73b801d01e30501e0000ce0332f501e0000030020052dc6ec3ac04757d2d10185c601800000300200d0057a800764964a838, 0x29401f0216231de0794412a80226ab1c85c225301e00068306c6801c929b6c850e2c70220002401947e27ca7860762253f917f02168306c68070b29b7e36c870c6cb2c70222a12ce02355e0210002fa2790230002fa26f0220006aa6ab6645c1, 0x7857860541b005801e79277d3b976f01e00076566b6527437240541b03931940581627e27ca78671070f6aa7b177a05733b73b7c170957d59376f78964c77573f30927266d66c78a72b3680bc13238336d37801e78b2400cc0203944bd1bf3c0, 0x1f70f72c3587a965809203505640601f00000d0030027a87b707d09b7be57964a6491947d979d01f65805809433945340631115475283579e73b05231a7d532a7533838101d901f00009b07d79d19472471009001e45301f000743724710765, 0x64a64919401860960b01f7be6232df63701e70f72c3587a965809203505640601600039342566b5792c664a6521947d96aa6ab7bb79d3cd6707516587f011e0903c601e01e00009b07d00d7a800364a6491947d92fc57d60960b7be6232df637, 0x2cf5f261b2ec01f00000d6b80187be6216b72cf6b601f6b501800000d7be6cb7e401f0005fc2f02da01800000500707d09b00d0027a80036df82257d7ca0dd7cb6d63b70166ec1820475a83ac33457458a4aa2fc0250d32dc7d95a72e1831838, 0x300d00264964a57d2df6b80162c05a82bb6097be6aa6236216ac6b76ae6b06b301f2ea5f269a01e61b2cf6b66b501e0007a800700209b07d64a6491948386df8227d901e2ec65070f5bb0e611c10317f46101e00000d6097be6215d259e2ee, 0x7a800370f72c3587a96580920350564060200000026945fc6972da01f0000030050020166df82257d2c04aa2fc0256416055a701e6945fc6972da01e00000200500300d57d0162c02df5a82bb0186df8227be57968139301e61b2d701e000005, 0x5936477d94aa2fc0252c05a76416055a82df2bb01862501f7be57968162164a61b1942d70200215bb02262d6112e60180007a800700d07d09b0027b717f7be7bb8387d979d3cd7de67075165872b78a0540194793830220002ee2ec5f2021000, 0x7c90095987127c82c67157175797180090000030051b059c2c101e00000300200557d01301801e2c01b00d32bf6b91825b23a62d15c601800000300d01857d6436055a801f69c7be2d457901e0000020037a800500d07d09b57d0136df01e822, 0x69d5fc2c03fe1b07ca7cb6090db2d86462c76640963a63ea5fb6317cc2ee5bb2d05c603602583864217c79d8337246667cf7b17ce08b73f0700601eb1d642e01800000500200700301301804701e2bf0093fe0160160000050030020472c1180, 0x5fb17c79d0186580583fe7ca7cb2d86462c76640963a66317cc2ee5bb2d05c658a7ba3117497847867d07777d277f38273b3b966573920922015027f0d027628731f4492f224b25a00f54501e00000d0030020057a80070130162c55797be1e9, 0xdb2d86461947ca7cb0366425fb83317c3fe02583101865801e77b75b06f01775280731a30030211a0bd18f83438303248102d23a24001f4c60180002fa0ca01f00000300d0057a87b70020070130162c55797be1e969d5fc2c01b06090db3ea, 0x7ca7cb0965743a63ea5fb63183303664258a2e60186b948c6272cf3fe6462c75c619417c79d7d977b75b06f01780731a30211a18f47783416b07244301700000300d00707d00209b7b77a80050162c55797be1e969d0135fc3ea6316092c01b0, 0x7ca7cb09658a3ea5fb17c79d7ba6580580173117497847867d07777d277f38273b3b966573920922015027f0d028727131f4492f224b25a00f54500f00007d00300200700d09b0057a86580130162c55797be1e969d5fc2c06091b00db2d8664, 0x60969d5fc2c03ea1b07ca0db6645fb6317cb2d817c83303609679d64257458a3a62e60186b948c6272cf00f7246667cf7b17ce08b73f0a90701eb1d643c00f00000300d0057a87b70020070130162c55797be1e969d5fc2c06091b00db2d8664, 0x2723906763831c904931b37830f29b3a376d35114539824b01370c1d12a12504f301000000700200324b29b1c97ba6946970135771e12ab25a4f501300000700224b29b1c92554352a64f401300000700d0020030057a80130162c55797be1e9, 0x70c7be1d12505796a97434f36812a21386e24fd4b869c8220474aa6030170000070020151c901370c1d12a12504f30130007a837d73a01075b31a6580480dc3b10160007b77a809b07d00200701579d7247106667cf1307b101076a01978a73f, 0x3ea2c263f01e00000700207d09b0031c901065879d2c557d2554354f42a701964a64919409440601e0000022c62e95be01900000700200f0036946977ba1c93ac00a6ec2c557d59625543531558d1e125a4fe01800000701500d00f0020051c9, 0x194f42a70170000020056946971e969d01f1b03192c082101f00000207d00f6946971e969d01065879d0e880501f5fa2c26312d90f96462f601f00000f01065879d0e83de01f00000207d0050186946971e97ba01065882305616101e69d5fb, 0x3237d73a01079e77b7523833a465879d0130173b11df0130007b709b07d7a800700200300f01079e75b32666c73f1c97d577b75238303273a73b7fd3a431a65879d35080135515136981201d7b30177ba69469701801e01f2c557d138255435, 0x57d25513c29a76d29c14601065879d1760711382e90202620192d92a755a4f92d21105004fe01403b25a15740862e08a0210000070022c52e96474e20200000020057127c901d0d101e00002501401d0003b13c276d0170007b77a809b07d73f, 0x3b129c1df8013558127b301870c7be1d12505796a968113864a6494fd2cb0015ed0010007a807d09b00700200379d0106581df29c79e75b32666c73f1c93207d57ba69401869701e82301f0212c543557d0180007a800200700307d09b00f2c5, 0x701500d00f00200529b1c970c7be1d12a15796a97434f368125113864a6496e250c2cb4b80478224aa6030040007b700709b07d7a801500d00f00200401079e75b32666c73f1c977b75238303273a73b7fd37d3a431a65879d01329b017, 0x200f0056946971e982360827c2a301300a69d5fb3ea2c263f01300000700200f0030057a807d09b60821e8236946977ba29b1c92c557d4352a64f425601964a6495982442d51940d159363c1fa2972da5115fb2082052c24d9641191013, 0x66c73f1c932003201637877b75238373a73b7fd37d3a465879d00138d39829b14501c1df39a39f36e36335e0047ba6946970130710172c557d1384352a60194f425600100000200f7b70052226946971e900a69d0cc4490561b03192c0821017, 0x1079e75b32666c79d65803237d73a77b7523833a400124b3981df36336e14501601c39f32024c7127c938d37864c0712220172c524957d1382a62b80200192d92565960cc44903800b5550040007b77a809b07d00700200300f01079e75b326, 0x6e250c4b80148220010007a87b700700200f00303201637873a01079e77b7523833a400124b38d29b75b32024c73f1c97ba69469700482301e3ac00a6ec2c557d5964352a631558d1e12ab50d00400007d09b7a800700200f0037b76946977ba, 0x38375265879d7be5796a97436810cc1386e24b88220567d917a0040007b77a800709b07d01500d00f00203201637837d73a01079e77b7523833a475b65879d73f3203261c966c00124b24c38d39829b1df00470c7be1d12a15796a9743681138, 0x7538103837522c557d00b3ac59d5963806ec0d12d51fa3156476a857658d2cb2ce5a76a52c21b40756415c40c310b00b0000077a800207d09b2c501065879d0cc01e7d92c617a00b0007b700d00f0027a807d09b01077b03273a73b001753810, 0x2c60202d95960cc01e4498221b003e6df2c06416435e748e04d1692130130010008235fc32b0130000020050046946971e982300b00a69d5fb3ea2c263f00b0007b77a800700300200f0050106580048230566086946971e977b03273a73b001, 0x6946971e969d1388310092c04aa82163100b00000700200300f6946977ba2c557d1384350191ed2622b82a72564f900400000700f0037b700200509b07d7a801077b75265879d38303273a73b0017538100047ba69469700b0712220172c5138, 0x69d5fb3ea2c263f0130000027a800f7b76946971e901075b31a00132a05281377b3278101590080dc3c179e79481565834b07f04336b0bd30079d07100469d0120562193ba2205fa00b2c26312d921a64643209300400000f00200500a01201e, 0x50093ab0d101600000300200500f3ac5963806ec2d53156a85766a52ce0140007a800200700300f0050040132c501065882305600660875b31a0010bd30079d5fb2c25fa63f0700fe3ea08f8083808340e20060000020058236946971e900a, 0x7be5796aa7bb6a97436816ac13864a6ae6e26b04b86b28220060470092bf31503d32c00100000f00d0027be6a95796811386e24b88227434aa01d6031240060000070020036946971e90048236080132c557d0062da0750140162fc004000002, 0x7d278477f73931f24b6652717d038265870c7be27a2505796a97436811386e24b88220582097d917a36f04676d37766029b2a153f0040007b77a800d00f00500201065877b75b79e31a00132a05281332736b81079415900834b8150dc3c1004, 0x73b1503b90d07d278477f73931f24b6652710132c557d2802550083ac5966ec31558d25a2875480090000030020078230132c501657d6946972fc4aa2da5fb00800001500d00f07d09b7a87b700200779d00131178601074977773b1503b90d0, 0x6946977ba00131178477f7d257d00b1382c62e90191ed01e07c5a38391b00540e78080a30f60fa44948f19700d00000700300200f0090047ba00a2c51385962c60202d900a0007a87b700700200f0030046946977ba79d001311786010749777, 0x7d09b0070027a800f00579d0106580013117847867777d277f7d873b3b97390d032366c3250046946971e900917607100a00d2c569d0120587d91c16075fa0fb2c23c36310e382183408b00100000300f0027a87b700a01065879d009071004, 0x17f202000001e01f20901e0000017b774e01f00001a01d36e01e00001700a00903401d00001800a00904801a00001000a01701a0180000017a87a901700000135801000000900a05600d00000172c00a00000465800900000170f0040007b7, 0x1f1ed0200000017ab01f00000d57900b00e00b00000f13801e00000357d01200000c57900e01101269d00d01e0205fa2c263102164601f02202300d0007b743202300000900a09202200002201f24301f00001700a78f02200000f2d9021000, 0x2401b26201c00001c01b3a101b00002502102401b01b0000257a875f02500001700a01003502500002500a00901c01c00001d01a38b02500001d7a8022023780024000001004788023000001650001000021004777022000001366021000, 0xb02001c0180217ba6940190220250260274f900b0000177a800a83c02700002401b2560260007a883902500000269702200000b00d01e00e6810210000170092b801800000a01a3bd01700000900402134d00a00001802200901700a310009, 0x300001a01d01c00256000700000100701000227100200000a00701700229b01c00000f31500f00000f2d50190000026ec01800001700a2a600d00000a01a3bf00a0000100012800040000017b700402365f00100000359600300000d01201e, 0x768100500269c00100000201d01c01a55d00200000504700500000a0172a100700000101027a00100000902401b01701f00600600001570c00400000b0126948236080080220160143ac00301100400d07501801900f5fb6475762cb1b4007, 0x200100e00100000157900100000100b01300200000b00c00300400e006001]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 12 12 4095 63 3924 91 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
