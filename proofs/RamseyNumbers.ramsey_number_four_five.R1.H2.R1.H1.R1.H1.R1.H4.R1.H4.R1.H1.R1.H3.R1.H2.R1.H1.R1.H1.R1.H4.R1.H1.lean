import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (33, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x5e04b0003e04b0276d7230273d723, 0x6e14b0003e14b0007604b0006e04b, 0x70630007a24b0006e24b0007a14b, 0x4306300023063000130630000b063, 0x1906300025063000150630000d063, 0x61063000310630004906300029063, 0x58063000380630004c0630001c063, 0xc02728b1002718b0006d3630007c163, 0x3547101806538b1802d38b1805338b, 0x416710003967100051471000494710, 0x498710004187100051671000496710, 0x51a7100049a7100039a71000518710, 0x49e7100051c7100049c710003dc710, 0x5a471000520710004a07100051e710, 0x594810005548100051481000354810, 0x556810005168100049681000396810, 0x598810005588100051881000596810, 0x59a8100055a8100041a8100039a810, 0x59c8100055c8100051c8100049c810, 0x520810004a08100059e8100051e810, 0x568810005a4810005a081000560810, 0x5149100049491000354910005aa810, 0x496910003969100059491000554910, 0x498910005969100055691000516910, 0x49a910005989100055891000518910, 0x51c9100049c9100055a9100051a910, 0x4a09100049e9100059c9100055c910, 0x5a4910005a09100056091000520910, 0x49aa10005aa91000568910005e4910, 0x51ea100059aa100055aa100051aa10, 0x568a10005a4a100059ea100055ea10, 0x55cb100051cb100049cb10005aaa10, 0x560b1000520b10004a0b100059cb10, 0x5aab1000568b10005a4b10005a0b10, 0x59ec100055ec100051ec100049ec10, 0x5a0c1000560c1000520c10004a0c10, 0x49cd10005aac1000568c10005a4c10, 0x520d10004a0d100059cd100051cd10, 0x568d10005a4d10005a0d1000560d10, 0x59ee100051ee100049ee10005aad10, 0x5a4f10005aae1000568e10005a4e10, 0x569010005a5010005aaf1000568f10, 0x45461800569310005ed210005ab010, 0x456618005d46180059461800554618, 0x5d66180059661800516618004d6618, 0x5d861800598618004d861800458618, 0x45c618005da618004da6180045a618, 0x45e618005dc6180059c618004dc618, 0x5a4618005e0618004606180059e618, 0x354818005ec6180056861800566618, 0x4d6818004568180051481800454818, 0x5d881800458818005d681800516818, 0x5dc8180045c818004da8180045a818, 0x56681800526818004608180045e818, 0x49491800454918005ec818005e6818, 0x556918004569180059491800554918, 0x4d891800458918005d691800596918, 0x45a918005d89180059891800558918, 0x4dc9180045c918005da9180059a918, 0x55e9180045e9180059c9180051c918, 0x56691800526918005e491800460918, 0x4daa180045aa18005ec918005e6918, 0x5daa180059aa180055aa180051aa18, 0x55ea180051ea18004dea180045ea18, 0x5aaa1800568a18005e6a1800566a18, 0x51cb18004dcb180045cb18005eca18, 0x460b18005dcb180059cb180055cb18, 0x5e6b1800566b1800526b18005e0b18, 0x51ec180045ec18005ecb1800568b18, 0x520c1800460c18005dec180059ec18, 0x526c18005e4c18005e0c1800560c18, 0x5ecc1800568c18005e6c1800566c18, 0x460d18005dcd180051cd180045cd18, 0x45ee1800568d18005e6d1800520d18, 0x5e6e1800566e1800526e180049ee18, 0x5ed218005ed018005ece1800568e18, 0x554520004d45200045452000569318, 0x556520004d65200045652000594520, 0x4d85200049852000458520005d6520, 0x49a5200045a5200059852000558520, 0x45c5200059a5200055a520004da520, 0x45e520005dc520004dc5200049c520, 0x56852000566520005a452000460520, 0x4d47200049472000354720005aa520, 0x49672000396720005d472000514720, 0x498720005d672000516720004d6720, 0x49a720005d872000518720004d8720, 0x4dc7200049c7200051a720004da720, 0x4de7200049e720005dc7200051c720, 0x5e4720004e0720004a07200051e720, 0x49492000454920005e672000526720, 0x516920004969200045692000514920, 0x518920004d89200049892000458920, 0x55a9200051a9200049a9200045a920, 0x45e9200051c9200049c9200045c920, 0x566920005e4920004a092000460920, 0x4daa200049aa200045aa20005ec920, 0x4dea200049ea200045ea200051aa20, 0x568a2000566a20005a4a200055ea20, 0x49cb200045cb20005eca20005aaa20, 0x460b20005dcb200051cb20004dcb20, 0x566b20005a4b20004e0b20004a0b20, 0x45ec20005ecb20005aab2000568b20, 0x4e0c20004a0c2000460c200049ec20, 0x566c20005a4c20005e0c2000520c20, 0x45cd20005ecc20005aac2000568c20, 0x5a4d20004e0d2000460d200049cd20, 0x45ee20005ecd20005aad2000568d20, 0x5aae2000568e2000566e20005a4e20, 0x567020005a502000568f20005ece20, 0x45662800454628005ab02000569020, 0x498628004586280051662800496628, 0x45a628005986280055862800518628, 0x55c6280049c6280045c6280059a628, 0x566628005a4628004606280045e628, 0x454828005ec628005aa62800568628, 0x556828004568280059482800554828, 0x598828005588280045882800596828, 0x45c8280059a828004da8280045a828, 0x59c8280055c828004dc8280049c828, 0x526828005e4828004608280045e828, 0x49aa280045aa28005ec82800566828, 0x45ea280059aa280051aa28004daa28, 0x5a4a280059ea280055ea280049ea28, 0x45cb28005aaa2800566a28005e4a28, 0x55cb280051cb28004dcb280049cb28, 0x560b28004e0b2800460b280059cb28, 0x526b28005e4b28005a4b28005a0b28, 0x49ec280045ec28005aab2800566b28, 0x460c280059ec280055ec280051ec28, 0x560c2800520c28004e0c28004a0c28, 0x526c28005e4c28005a4c28005a0c28, 0x45cd28005aac28005e6c2800566c28, 0x59cd280051cd28004dcd280049cd28, 0x526d28005e4d2800520d2800460d28, 0x5a4e280055ee280045ee28005aad28, 0x5e6e2800566e2800526e28005e4e28, 0x5a5028005aaf28005a4f28005aae28, 0x5ed228005ab02800567028005e5028, 0x514730004d47300049473000569328, 0x516730004d673000496730005d4730, 0x518730004d873000498730005d6730, 0x51a730004da7300049a730005d8730, 0x5dc7300051c730004dc730005da730, 0x5de7300051e730004de7300049e730, 0x5e073000520730004e0730004a0730, 0x45aa30005e673000526730005e4730, 0x5daa300055aa300051aa30004daa30, 0x566a30005a4a300055ea300045ea30, 0x45cb30005eca30005aaa3000568a30, 0x5dcb300055cb300051cb30004dcb30, 0x5a4b30005e0b30004e0b3000460b30, 0x5ecb30005aab3000568b3000566b30, 0x59ec300055ec300049ec300045ec30, 0x5e0c30004e0c3000460c30005dec30, 0x5aac3000568c3000566c30005a4c30, 0x5a4d3000460d300045cd30005ecc30, 0x5ecd30005aad3000568d3000566d30, 0x568e3000566e30005a4e300045ee30, 0x5aaf30005a4f30005ece30005aae30, 0x5ab03000569030005a5030005ecf30, 0x51aa38004daa380049aa38005ed030, 0x51ea38004dea380049ea38005daa38, 0x4dcb380049cb38005e6a38005e4a38, 0x4e0b38004a0b38005dcb380051cb38, 0x526b38005e4b38005e0b3800520b38, 0x4a0c38004dec380049ec38005e6b38, 0x5e4c38005e0c3800520c38004e0c38, 0x51cd380049cd38005e6c3800526c38, 0x526d38005e4d3800520d38005dcd38, 0x526e38005e4e380049ee38005e6d38, 0x5e6f3800526f38005e4f38005e6e38, 0x569338005e703800527038005e5038, 0x51aa40004daa400049aa400045aa40, 0x45ea40005daa400059aa400055aa40, 0x59ea400055ea400051ea40004dea40, 0x45cb40005eca40005e6a4000566a40, 0x460b40005dcb400059cb40004dcb40, 0x566b4000526b40005e4b40004e0b40, 0x460c400045ec40005ecb40005e6b40, 0x5e4c40005a0c4000520c40004e0c40, 0x5ecc40005e6c4000566c4000526c40, 0x526d40005e4d4000460d400045cd40, 0x5e4e400059ee400045ee40005e6d40, 0x5ece40005e6e4000566e4000526e40, 0x5ecf40005e6f4000566f4000526f40, 0x5e70400056704000527040005e5040, 0x49aa480045aa48005ed240005ed040, 0x5daa480059aa480055aa480051aa48, 0x55ea480051ea480049ea480045ea48, 0x5eca4800566a48005e4a480059ea48, 0x51cb48004dcb480049cb480045cb48, 0x5e4b4800460b48005dcb480055cb48, 0x45ec48005e6b4800566b4800526b48, 0x460c48005dec480055ec480051ec48, 0x5e0c4800520c48004e0c48004a0c48, 0x5e6c4800566c4800526c48005e4c48, 0x4dcd480049cd480045cd48005ecc48, 0x5e4d48004a0d4800460d480051cd48, 0x5e4e480045ee4800566d4800526d48, 0x5ece48005e6e4800566e4800526e48, 0x5e5048005e6f4800566f48005e4f48, 0x5e4d50005a4d500056704800527048, 0x5aad5000568d50005e6d5000566d50, 0x566f50005e4f50005a4f50005ecd50, 0x5ecf50005aaf5000568f50005e6f50, 0x5e4e58005a4e5800569350005ed250, 0x568e58005e6e5800566e5800526e58, 0x5e5058005a5058005ece58005aae58, 0x569058005e70580056705800527058, 0x569358005ed258005ed058005ab058, 0x566f6000526f60005e4f60005a4f60, 0x5ecf60005aaf6000568f60005e6f60, 0x56706000527060005e5060005a5060, 0x5ed060005ab06000569060005e7060, 0x5e4e68005a4e6800569360005ed260, 0x568e68005e6e6800566e6800526e68, 0x5e5068005a5068005ece68005aae68, 0x569068005e70680056706800527068, 0x569368005ed268005ed068005ab068, 0x566f7000526f70005e4f70005a4f70, 0x5ecf70005aaf7000568f70005e6f70, 0x569378005ed27800569370005ed270, 0xb9062010990620100569380005ed280, 0xb988201099882010b94620109946201, 0xb5222010b4e22010a4a220109ca2201, 0xb5083010ac883010a4883010bd22201, 0x920c4010a48a3010b1ca3010a9ca301, 0x9c904010a48c4010aa0c4010a20c401, 0xbd504010bd104010b4d04010ac90401, 0xbd1250109c925010b24e5010aa4e501, 0xa49060109c906010a25060109250601, 0xbd106010b5106010b4d06010ac90601, 0xb4d26010ac9260109c926010bd50601, 0xb2507010aa507010bd526010b512601, 0x5a883110bd627010b5227010b4e2701, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x728a3110628a31105a8a31107b48311, 0x7aca31106aca311062ca3110828a311, 0x838a31107b4a3110730a31106b0a311, 0xbad431109ad4311062d4311083ca311, 0x83943110bb1431109b1431107314311, 0xbc1431109c143110bb9431109b94311, 0x9b5631107b5631109b1631106b16311, 0x9b9831109b583110bbd631109bd6311, 0x9c1e31109c1c3110bbda31109bda311, 0x728c4110628c41105a8c4110bc1e311, 0x7acc41106acc411062cc4110828c411, 0x838c41107b4c4110730c41106b0c411, 0xbad441109ad4411062d4411083cc411, 0x83944110bb1441109b1441107314411, 0xbc1441109c144110bb9441109b94411, 0x9b564110bb1641109b1641106b16411, 0x9b584110bbd641109bd64110bb56411, 0x9bda4110bb9841109b984110bb58411, 0x62d45110bc1e4110bc1c41109c1c411, 0x9b14511073145110bad451109ad4511, 0xbb9451109b94511083945110bb14511, 0x9b1651106b165110bc1451109c14511, 0xbb5651109b5651107b565110bb16511, 0x9b985110bb585110bbd651109bd6511, 0xbc1c51109c1c51109bda5110bb98511, 0x9ad4611062d46110bc1e51109c1e511, 0xbb1461109b14611073146110bad4611, 0x9c146110bb9461109b9461108394611, 0xbb1661109b1661106b166110bc14611, 0x9bd66110bb5661109b5661107b56611, 0x9b986110bb5861109b586110bbd6611, 0x9c1c6110bbda61109bda6110bb98611, 0x62d44190bc1e61109c1e6110bc1c611, 0x73144190b2d44190aad4419092d4419, 0xb394419093944190839441909314419, 0xb5144190b4144190ac1441909414419, 0xab164190a3164190931641906b16419, 0xab564190935641907b564190b316419, 0x93584190b3d64190a3d6419093d6419, 0xa3984190b3584190ab584190a358419, 0xb3da4190abda4190b3984190ab98419, 0xac1e4190ac1c4190a41c4190941c419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x62d4519083ce5190838e5190730e519, 0xa3145190931451907314519092d4519, 0x94145190a3945190939451908394519, 0xa3165190931651906b165190a414519, 0x9358519093d65190935651907b56519, 0xa41c5190941c5190a39851909398519, 0xb2d4719062d47190a4a05190a49c519, 0x83947190b3147190ab1471907314719, 0x6b167190b4147190b3947190ab94719, 0xab5671907b567190b3167190ab16719, 0xab587190b3d67190abd67190b356719, 0xabda7190b3987190ab987190b358719, 0xb41e7190b41c7190ac1c7190b3da719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83d06210839062107b5062107310621, 0x94146210839462107314621062d4621, 0xa35662107b5662106b166210a414621, 0x92d4821062d48210a41e6210a3d6621, 0xbad48210b2d48210aad482109ad4821, 0xbb148210ab1482109b1482107314821, 0xa4148210ab9482109b9482108394821, 0x6b168210bc148210b4148210ac14821, 0xab168210a31682109b1682109316821, 0xa35682109b5682107b568210bb16821, 0x93588210b3d68210a3d68210ab56821, 0xa3988210bb588210b3588210ab58821, 0xabda8210bb988210b3988210ab98821, 0x72927290629272905a927290ac1c821, 0x7ad272906ad2729062d272908292729, 0x62d4729083927290731272906b12729, 0x83947290b3147290ab1472907314729, 0xb4147290ac147290b3947290ab94729, 0xab567290b3167290ab1672906b16729, 0xab587290b3d67290abd67290b356729, 0xb3da7290b3987290ab987290b358729, 0x9ad4929062d49290b41c7290ac1c729, 0xa31492909b14929073149290bad4929, 0xa39492909b94929083949290bb14929, 0xbc149290a41492909c149290bb94929, 0x7b569290bb169290a31692906b16929, 0xa3989290bbd69290a3d69290bb56929, 0xa41e92909c1e9290a41c9290bb98929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0x931483107314831092d4831062d4831, 0xa39483109394831083948310a314831, 0x931683106b168310a49483109414831, 0x93d68310935683107b568310a316831, 0x62d49310bc1c8310a41c83109398831, 0xbad49310b2d493109ad4931092d4931, 0xab149310a31493109b1493107314931, 0x941493109b94931083949310b314931, 0xbc149310ac149310a41493109c14931, 0x9b169310931693106b169310a494931, 0xab5693109b5693107b569310b316931, 0xabd69310a3d693109bd69310b356931, 0xa39893109b9893109b589310b3d6931, 0xac1c9310a41c9310bb989310b398931, 0x629283905a928390bc1c9310b41c931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0xb2d48390aad4839062d483908392839, 0x83948390b3148390ab1483907314839, 0x6b168390b4148390ac148390ab94839, 0xb3568390ab568390b3168390ab16839, 0xab988390b3588390ab588390abd6839, 0xb41c8390ac1c8390abda8390b398839, 0xaad4939062d49390b41e8390ac1e839, 0xb3149390ab14939073149390b2d4939, 0xb4149390b3949390ab9493908394939, 0xab569390b3169390ab1693906b16939, 0xab589390b3d69390abd69390b356939, 0xb3da9390b3989390ab989390b358939, 0x62d49410b41e9390b41c9390ac1c939, 0xa314941073149410bad4941092d4941, 0xa4149410a394941083949410bb14941, 0x935694107b569410931694106b16941, 0xa41c9410a3989410a3d69410a356941, 0x5908200049082000410820a41e941, 0x5b8820004b8820006908200061082, 0x540820004c0820006b88200063882, 0x421020006d882000648820005c082, 0x621020005a102000521020004a102, 0x6b9020005b9020004b9020006a102, 0x649020005c102000541020004c102, 0x432020006d9020006d10200065102, 0x632020005b202000532020004b202, 0x6ba020005ba020004ba020006b202, 0x64a020005c202000542020004c202, 0x4bb020006da020006d20200065202, 0x4c3020006bb0200063b020005bb02, 0x6530200064b020005c30200054302, 0x543820004c3820006db020006d302, 0x6db820006d3820006538200064b82, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6d10a0006510a0006490a0005c10a, 0x5298a0004a98a0004298a0006d90a, 0x4c18a0006a98a0006298a0005a98a, 0x6518a0006498a0005c18a0005418a, 0x5428a0004c28a0006d98a0006d18a, 0x6d28a0006528a00064a8a0005c28a, 0x64b8a0005c38a0005438a0006da8a, 0x5b9920006db8a0006d38a0006538a, 0x541920004c1920006b99200063992, 0x6d19200065192000649920005c192, 0x5c212000542120005ba120006d992, 0x6da120006d2120006521200064a12, 0x64b920005c392000543920004c392, 0x5ba9a0006db920006d39200065392, 0x5c29a0005429a0004c29a0006ba9a, 0x6da9a0006d29a0006529a00064a9a, 0x64b9a0005c39a0005439a0004c39a, 0x543220006db9a0006d39a0006539a, 0x6d3220006532200064b220005c322, 0x5c3a2000543a20004c3a20006db22, 0x6dba20006d3a2000653a200064ba2, 0x6bb2a00063b2a0005bb2a0004bb2a, 0x64b2a0005c32a0005432a0004c32a, 0x4c3aa0006db2a0006d32a0006532a, 0x653aa00064baa0005c3aa000543aa, 0x543b20004c3b20006dbaa0006d3aa, 0x6d3b2000653b200064bb20005c3b2, 0x240000000c000000040006dbb2, 0x9a40000067c0000067400000034, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0xff400000aec00000adc00000ac4, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10b4000010ac000010a400001094, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x11540000114c000011440000113c, 0x121c00001214000011640000115c, 0x123c000012340000122c00001224, 0x125c000012540000124c00001244, 0x1324000012740000126c00001264, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0x13840000137c000013740000136c, 0xee0000015d0000139c0000138c, 0x10d0000031e]
private def sub_c_0_0 : List Nat := [0x6b96b866f3890000ab38338800038538707b07b0000ab6b83873870003866ba0ab0ab0006b83853883890aa3860006b86ba3853860ab3850006aa6a96bd0006a86aa6aa00062362135e6bc00067400c00c0006266bb6bb00062262535d6bb, 0x6600006626b76606656600006b96b866466000066265f66165f0006b765e65f66065f0006b765e65f65f00038966267338900038965e6626723890006636b86626620006b96b76636630006b765e65e00066f6b73896713890003896b767066f, 0x3ad2b42b40003ad3ae1696630000386b93ae3ae0000386b93ad3ad00038766138503803800038566066c66100066065e66f66b66000066065f38966a6600006606b86b966966000038965f6606686600006606b766266766000066f65e660666, 0x6ba0ab3a924a3833ab3990550543a26651e53813a20003ae3af3ad0aa16916a3803970d96650003873850aa0aa0002b46b93af3af0006ba3863872b46650543ab0730723a93a90003863876ba2b439e3a30720553ab6650002b43ab6640003ae, 0x3ad3ae24a6690003ad3af16a6680006ba3860546670002b43993a23a76660000aa3af6610383842493a13800c71ce38e3a70006ba3873850383a10553ac0700733a73a10002b46ba3853870383ab3a10730533ac3a10003ad3ae2b4387386, 0x5538d38337f24b0c50d93a539f0003ad3af6610aa39438424924b39f3940006613af3ad16816a3943940000ab37f6730000aa3846720003af6612496710000383ac6700006ba38607266c0006ba38707366b00066466666766839138866966a, 0x39238b0550d839639200066066e66d00066138566066d6600003873850536be00003839a6b90002b40386ba3873af3ad0ab0aa3990733ac05539a38d38416a38337f39f0c53823a51e66b80002b46ba0383873850ab3af3ad3990733ac053394, 0x3900210210003856ba3872b40ab66038107339907066e39b38b0f314c38f38a0006610aa3af0ab3ad3ae3866ba3a124938416a38324a37f1686b839214c38a3910540d73a53943962ee2ee0006610aa3ad3af0ab3876ba3a124938416a37f168, 0x3a96b81cb66e2ee02114d3920006613af2b46ba3853870381680213ab3950730533ac0210006613ae0ab3ad3af3863876ba2b40380aa38966216a38324b24a37f1680550543ac39139e3a33a40731813993aa0c51cc1ce38a38b38e1300c4382, 0x6726683886693a96736b866766466b6b96701cb1ce6be66d01f39438f0d72ee0006610aa3af0ab3ae3ad03865f6b73876ba3a124938416a38337f24a3a939238e39a01f0732ee3aa18101f0006610aa3af0ab3ad3ae6603a124938416a38324a, 0x16800066e6c06c10006646666676683886696bf3a46c00003ad3af24b6bf00039266e0003a36676600006643923a300068e33a33a00039566939b00038866366a39239500066b66c6702ee6be3903920006712ee67239e6686693882ee000671, 0x6683886bf6646c36c81e51cc3963aa1816c90002b43996c800066366a3926c70006c16c66c60006c26c53976c60006633886c466b6661686c50006bf6b86693a96b96701ce6c33a16642ee66c6c40006ba3870556c30001686c20006613af168, 0x6c702138b0003886c466b6646c36bf67267338b0210d83960210003886c46c966b66a6bf67216866966466739e38a3a46c36ca3a967302138b3960d96cb22c1e338e39d0c438b00003838e38e0000aa3826cb0003873850706ca00066b666, 0x6d30006336d16d20006316323706d100067967a67c6d00006cf65a65d6ce6cd67e68065164668237c6835f75aa36336935661865500065165465537b65100065965d37d6cf00065c6586ce00065865b37d6580006cc6586cd00065965737e6cc, 0x2b457b57b0006c367066b6661686d90006d76be6d800067066b6661686d70003ad3af2ad2ad0003ad3af2b32b30003853870916d600069b69d69e5b45b400063463133036f6376d50006ba38609c09c0006d26373686d40006d263563636f, 0x69332d6945ea6df00033a5b468f69134c6de00068e68f68f00066e6dc6dd0006db37066666a6680211ad1993f86dc0000ab3f83f80006ba3860876db00037a2b32ad6d83946da6c62e32ec57b6da0006d839437a2ea2e157b6da0006d957b57b, 0x6ad5f06ae6e30006d33695ea35963409c6d25b35aa68e33a6d55b45ba5c56d66da39b6dd3a96e02746e226e26d3a16da00039526e26e0006e14336e20000aa4334330006bf38866366a3926e10002742773a12740006de6df6e000068f68e5ec, 0x65164635265500068e6de32d5ea6da0006cd65d3446cf65a33f6ce6556d06d26d36d43683696346da6a86bd32b33a6e36e56550006ce6cd6e533f5b634b3425bc5cc3556cf34835b5f16e50005c95d46e46e50003425b634734565c6e40006ab, 0x5ab5b933f6e90005e35e433a6e80006e76746776e70006746756e70006ce6cd65537e65a6e667e6d06d26d336736c6346373636550006cd65a37d6456483756e600033f6ce6cd6cf65d65a3446553575ab5ea5ef6da3633566d46196d067e, 0x6eb33965d5d93563446ec5fc5f73683756186ea32f3506190160005e56e83395d85db65836936b3576186ec00033f6ce6cd6cf65d65a3593445aa5e933932b3686183695f76343756ea3743505cb61932f6eb00063065632f67e5e86d06e76ea, 0x5b43366eb5cb6ec6ed00069133e6ec00068e6906eb0006ce37e65d6cf0166cd6e85da6a86bd33933a5ae3593565ab3456ab5e936832b5fb60137536962d6166556ea0005fb5ee3546550006ce6cd33f6556e76e80166a833a6e95d85e535737e, 0x63763632f6f40006de6ef6f06f26f30006d16f16356343706f200033036735f5cc6f10005b469b5dd5dc3456f00005dd6a85dd0005b469b5d25d133d6ef00068e6eb5cb5ab5b96ec6ee0006ce37e6cf01665164664737c65037b5fb3635f7345, 0x69d6e669f6ed00069b6a15c26e60006ce6cd01665a6e66cf67e5d86e76d06d36ea36c3636370160006d26343676ea0006e85d86a833a5d80000166ce6cd37e65d6ea6e76ed67e6d06d26d36d43683695fb5ee3753595f76ee6f36f4016000, 0x1686fd0006c26fb6fc0000aa3806fb0006613af2a02a00003ae3ad2a86fa0006de3346036f900068e69732d6f80003853870a70a700068f6916936df68e5ad5ed5f23306955f96973345f76f700033468e3340006ba38707d6f60005b46ed6f5, 0x6ff7037047076fe0007057061807070006661687060003886c466b66616870500038b7047040006c26d93987040007007037030007017023a87030006c466b66616870200066b66616870100066e3a27000006d70da6ff0006fd0c76fe000672, 0x40e0007016b970e00070c39c70d00066c66616870c0006c270a70b0007096726661cf66b6b970a0003a93a266966b3886b96703a86681e66c31803987090006d86ff39d2a031c3115917080007015915910000385915910006fd6716ff0006fe, 0x16939a2493a10723800da1e638c39c0c61e439e7120006c21cf7110003860aa3af0ab3ad3ae6ba0383873853896626660733ac05339405538424b38316939a07239739802218039c3a81cf1cf0002b438d71000068e1f222b40e70f0000aa40e, 0x37d70f71071171321c1b771413340e1fd4f040602a1330003863ae02a02a0000aa4064060002b44f04f00007051331330006c23f47140000aa3f43f40006c27127130003866610aa3af0ab3ad3ae6ba0383873856660733ac05339438424b383, 0x68e32d60232e6fa3676e035b0a737d6d86fc3946fe70813370f7150d70d97167171b77141330006c066b3926706c41686c338839818b7170006c538c7160007056657150000ab38170f00070b70d70e68e32d60232e6fa6e035b6f733a5b40a7, 0x42971f0000aa42942900039525425400071b71d71838a71e00071c39271d00066466666766839e38866971c00066a39271b00066e0d871a0006666683886bf6736646c36700c50d83aa3961810d80007186c97190006c438866366a392718000, 0x890007235775770000385775770006e143b7260000aa43b43b00065f25125100066265f1bb7250007180f60f60007236c73967240006c366439272300071872218118100066639272200066e6e13aa72100039b3a968e25428471f7200006e1, 0x6bb68f6de6936cd0a737d5d832d6f85f95fe6953346f936761d6456173426fa60232e5c62a034e13366039b71971a71e6c63a97203a17211cb28218138e71f7240f60ae7252512dd6cb72657720f0890cf3bb1330006b73890cf0cf000385089, 0x5ee3517260006740100100003ad3ae2b22b20000166ce6cd65a5c96cf33a68f6de6a85b43486e069335a35b6f51335ea5fc69536772061736c1330005f96973505f77200000165c968e6ce65a6cf33a5b43486e035a35b5c56f66f76a86f55c2, 0xab42e42e0006fd72b72c0006bf2642353884846680c76fb72b0000384844840003af23523500003848b48b0006fd27e27e0006c23a772a0006d639b3a92746e226e26d3a17290007276d57280003303706357270003ad3af28e28e0005fb, 0x6de5ea5f77265cc34228e33a6a86e85b468e72a27e27471072d1020ad0db72e70f5885273282e471172f0006d72e42e40007015885880000385885880006b73890c972e0006b766f0db0db0006fc6fe48b10d72c48442e02a72d00070242e42e, 0x17a00071b71d17b17b00017917a63f17a00064263f63f00064264337964200073217917a64063e37a17a0007186ca73200065e66f1791790003af2922920006fd2407310003af2402400006d94d94d90007062fb7300006d86ff39d3a16fc368, 0x7286346f25cc5c53427296d86fc6ff3946fe39d72f7037077307045882e42ec17e57b4d973129217a17b6427334847340006b766f0df7330000db58172e5176420006b765f0ac58100070117b17b00003858117b00017917a63f17b6d86ff39d, 0x6826836ac6ae6143696465f737c6e40005b469b69d6e669f5ba5b373533d7360005b469b5b35c93457350006cd6ce13337e65d3686cf2b201068e33a68f6de6e06a86935ea5f76e83573596953347266e75c25ba5c672064628e09c36467e6d0, 0x3443505f45f73457370006ce13337e65d0166cd3687345b93573597365ee3473445f75b36bd6e46e36e532b63473732f5f95ec3507340005e85c76e73506d064667e7370006bd6e35c96ce34537e3395e55d46e76e45ee32c6d26d067e680651, 0x69d7370006ce37e65d6cd33a6de6a85ea3573596f56185fc3687340001336ce7345d933a6de6a85ea5fc3576f55d90007346d26ce13337e0165b935773673732f6eb5d95ac6916e75f76d035067e6465d90006ce37e65d3593576cd5f95fe5ec, 0x65d0166cd6d37345b93573595eb6183453685f76145fc6a169f69c6e86e76d067e65164637c7380006ce13337e65d0166cd5d96d37345b93573595eb6183453685f76145fc6a134469f5f569c3506e86466e767e6d05d900073769c69c0006a8, 0x70242073d0000ab42042000073b5e873c0006e869b33a5e573b3a12ee25366c3a273b0006e869b33a5e52552563a973b0006ce13337e5f773967e65d0165b93593576cd6d25fc6d03446e75ae6e86e473a00065164637c7390006ce13337e, 0x3595d96cd5f773967e73a3685ee3445b36bd6e46e36e532b07b6345ff6d07426e76e400033a6db34c5e873c73f38b7407413eb7420006c73eb3eb0000ab3eb3eb00071b18c74100071b1997400006db34c6ff73d3a173e73f0002622633a973e, 0x5b45ea5f76e86db3573593346e76f55c673a6d05fc6d46d56346f209c6dd6ff72f3a13a927626242e5d90005b467e6e564634873a0005dd65b65c37d6e50006ce13337e65d0165b93573596e43473455f46e40006ce1330165b935773637e65d, 0x3595ab1330006ce01613337e65d5d936b3696e45b93573596180160006ce1335d93696d337e65d36b6cf68e33a6a86e86e76d067e6466477393376505cc37b3795fb5b834234d5ad6e40006ce13337e65d6cf2b26cd5d97386e468e33a6de6a8, 0x7433a174474500027026f3a97440007026827430000ab4236820006ba3860920920003ad3af2b02b00006ba38708808800067e6806826800006a96836ab7380006ba38607c6e40001333575d95ab6013471330003453575ab5d90005eb618345, 0x2a12a10003472b36604216c62617211817242e62ec57e57e00072357e57e00003857e57e0003a32e62e60003952612610006e14214210000aa4214210006e409274538b7417467477480006c73ee7470000ab3ee3ee00071b1a57460000926ff, 0x74e7105970c632831b74f50d1ea31b00038f66d74f00070159759700003859759700070630674e00070632632600066265f1bc74d00074a74b74c0006fd23974b0003af23923900070274a74a0002a174968274a0003863ae02d7490003ad3ae, 0x7520000aa3ec3ec0006d70227510006623890220220007060f47500006c21cd50d0006726713a13a71cd3a91cd0006d86ff39d3a170b70e65d6cf65a3475fb32b6ce36962d2b032f6025fa0883396e42b36cd01074d2634063a97031f01f3326, 0x3870443260006fd27127100050d7106d86ff39d3a16fc6fe39470e37c2b033901633e64465d6cf65a3472b36cd0103a97030c670732674e75071670459770f18a2e72ec17e7517525a618f2c54d917e00065e18f18f00070c5a65a60006c23ec, 0x34732f01017e27174375352c2c57547557564067572901ea46675975a17e0006b73890d175a0006d97587590002b45767580003ad2902900006612a37570006d95787560002b45785780006623891d37550006b73890cb7540006d7326753000, 0x62d2b032f6025fa0883396bd6ab6e42b337c60457e6d870b6ff74c39d31b17e70d32832559717e0006cf65d65a6ce3695ea5b46ee6e46cd3565c17386806d06e773b5da33961332b61635462d5fa0882b057e6d83946ff70b5b933e61c6bd6ab, 0x6b765f0b00b000038608a08a00038608e08e00070253a49c0006fd0c30c300003849c31b00065e66f17c17c0006b766f0ef0ef0006cf65a6ce3576ee5d95b46f465d6cd1333695ea3475ee3565c17386806d06e773b6135da32b6167485fb354, 0x30b30b0002b457d30b0006d86ff39d6fc6fe2b03546ce6cf65a5d935765d6cd3565c16bd6ab5b46ee6e42b301032859732530b0ef17c32760431b7030c327174349c75308e08a16c53a3b63e11960c30007051961960000b073375451953a000, 0x25800066e30b31b00066666866a2a174915a3ee30b0003ae15a15a0006cf65a6ce35765d6cd3565c13393475d95b46ee6e46d86fc3946fe0c330b6c670471119870f7520d718a7160c30007051981980006d83942b02b32e72ec30b30b0006d9, 0x25826123342772103218131572457d2cc2e72fd31f56101800066f31f31f00066f2fd2fd0003a32cc2cc00066e57d57d0002b459257d0007183153150003856610320320006e13274270000aa4273270003952332330003ad23323300065f258, 0x3696cd5ee7263565ea5c13456bd6e30c30006ce6cf65a65d1333690166cd0103575d95b96ee5ea5b46e46f432f3475ee5fb60235633e5c16136447386806d06e70185da73b33932b6163545fa62d0882b074861c17e0c366038b74131b4216c6, 0x1333690180c35f73473455ee6e33593566bd5c10180006ce0187366cf65a65d1333690166cd73967e0c33473445ea5b317e3395e55cc6e76d06346f45cb5920c300057e3655920006d263736f57e0005bd5cd35917e0000186ce6cf65a65d133, 0x166cd6cf65d65a01836836b6d20c35ea5f717e73967e6d06e76e85da3390180006cf65a65d6ce3473455b40c33573595f40c30006d265d6cf0166cd6ee6133565bd0c367e6d06e76e85da3390c30006516463360c30006cf65a65d6ce6cd, 0x5e467467567767e6806d075b0005b46e55da34865a65765d37d6800002a735734568e5ab5da0003573455ab5ea32d36963363763536f2a70006613af2a71330006ba3860a80a80006cd6ce01837e65a37d5c901665164564837334f35161f0c3, 0x6ff7603a12552837617620007024287610000ab42842800070575f7600006fa2a166366839166666766b6706be3942dc2d575875f0006e437e0a838b1b974175d75e0006c73f375d0000ab3f33f300071b1b91b900068e5c35c135e75c00069b, 0x3bb7640006623891d61d60003ad3af2a22a200070576376300066866666b6706be3946632dd2dc39776300065765a34937d35b63c5f335a6570000186ce37e5d86e70c367e6d06d336c65a6cd6d23676ea0a835a5ec34975b5ed35575c6e475e, 0x5b85aa33b7640006ce01837e5c95d86e70c367e6d06d36cd65a6ea36101637d5cd6d232c76261f73613336c01a0a83483496575f33555c36e475e76376401a0006ff3a16d83942a235b7592d71d67530cf70470770372a2847107610ad725, 0x7674284280007255812314617670003af2312310003ad3ae29876600060460834e76500070b70d50d0186ce36c37e0a80102995737552ce4f071121a1ea40d21a0000ab40d40d0006d72ce2ce0006d95735730002b45735730003ad3af299299, 0x5c95d86e70c367e6d06d36cd65a6ea36136c6d236701637d5cd0a801032c13376273661f01a5f95ec35b5ed61e3437645b35b56e475e3366d86ff7637083943a121a7657665737547552cb76876928301a0006c53917690006fd4287680006bf, 0x7083943a121a7657665737547552cb76876928321a0005c15c435565700001a5ab0166cd6ce01837e65a37d5cd5c965164564837337c6525f933334833e5c165734e6200c30006ce01837e5d86e70c367e6d06d336c01a63701a0006ce01837e, 0x34e70861736235a62001800068f6905c461633070800065265637b28300001a5ab0166cd6ce01837e65a37d5cd5d86e75c90a801036c0c367e6d06d26ea63757e32c1333615c16573555ed3433495b55f95ec6f635a73661f75e3366d86ff763, 0x73936b32d64765033737b5cc3715b83566180c321a00036936b61962f3520c30000180166cd65a64537d5cd64833501a0000166ce6cd01837e65a5c95d837d6e75cd01a5ab21a6d36d067e6516456480c337c36d2836525fa3333495c1691355, 0x66666b6706713a16fb3973910da0c638c64700021121d41721d0000aa4174170006d83947150d76460006d61a31ac3fd6450006c23fd3fd0000aa3fd3fd0006206193645d800001833a6a86e86e768e6ce6cd6d36d067e01a37e7346cf65d646, 0x2180100000aa4194190001d613a1bf4a176a00066265f1bf1bf00065e66213a13a00065e66f16e76800038603f03f00038708108100070254b54b0000ab3d43d40006fd2647620007062f22f20007060dd7340006c26476470006726bf388663, 0x5ea5f735735917e7396bb5c26f55ba28e67e5fc6d03686d46346d57265d809c5cc5c56d67296d870e6fc70b6ff3946fe3a139d64571664670f21d7106470c61277513a970d2773285887307342f248b72d10d7623d454b08103f76876a417419, 0xdb6740b001601600066f65f3896b76740df0cb0ac0c95150160006cd6ce01601833a6de6a85b46e86e721a01037e34836c65a01a5f937d67e3345cd6d05f763732e01000021a01833a6a86e86e75b46de68e0166ce6cd0106cf65d65a2b3369, 0x51549d16b6cd00065e66f16b16b00066e21a5d80006646c81d121a00065e66214414400001044044219e21800065e19e19e00013a44018f43c0b075476a10d00001a0cf0ac53a10c0006b766f0e30ac0006b765f0b501a0006b710c018000, 0x6d26d36f436f63436163e6417390a11b376b72d0006c73f176b0000ab3f13f10003853870a10a10006446403797390006b71061060006e738b6ce21863f6791b36d26f464064436072d00071b1b31b300067410d21814418f46e5d87256cd6ce, 0x3493435de7710006906926945bb5b933e7700003ae3860260260006ba3860a20a200039b3a971a71971e76e1cb1ce3a176f00066e6c876e00063f64063e37a76d0006c767376c00001067410c0b07547330180166e733a38b6e472d10663f679, 0x10a0be3790266345ed5fa17e69736b37732c5f97727733584865c37742a26d677510a0006e14357750000aa4354350003952377740003ad2372370002b44864860005cd64f3387730006eb7715b669569277200068e5ac7705b35bb5b63415cc, 0x63f67967b01b6d26d367d67f68176d10a1b37396446413601073615ab5f772633c6835b310a0006d36d263f33a76c10a7396446413601073615ab5f772633c6835b310a0006d36d263f33a76f38e39b3a971a37a0a23645c96415b976b63757e, 0x840005ab5b933d77b00035e35877769177833f72642f7790886555f377a00064c62d36d7790006e142f42f0000aa42f42f00069134c7780005f75b372633c7770002b448948900071b1617760003ae1611610000100166e767433a38b76c106, 0x77d77e10a0000b075449d77e0006623891d077d0000106eb33a39b3a971a38b63f67976d1b37766d26d35bb7396444895cb64136002636163763427409c36d5cc32b77a6e95ab5c177b5ee42f69135d0840883b35f319e09274777c0006ba084, 0x3891dc78000066265f1c61c60006622082080004624db0ac77f00071d71b16d16d00065e66213213200071b1511510003ae1511510006c718c72d0003880216c418c66b66a18c00001067410c0b00180166e772d10a21877c10d14418f46e725, 0x18f46e7887890000b075476a7880004614da73378700067413216b78578600078378475574d76a46e0cf0ac01a7855197850007832fd4fe78500065e6621367840006621f478300077f1d613a1bf2084711c67817820007801444a5781000662, 0x5ac7707900003a30430430006ba04304300038566102c78f00065e66f17178e00013a78c78d0001d61bf4a578c0001e21ca1494a778b00065e66214914900066265f1ca1ca0006623891e21e200001046e47120878a00067410610c016144, 0x6bd7383396e36ab5e85d735a5e96e76e932b79235b65a79364c64d3753526565fb68136367f6346d079200033235365565236368163467f6d07930005ed6163493635fb60137536164c63b3787920006905ab5b95c469133e5cb34635b5df791, 0x5b65bc3417970003ad29d29d0005b95ab6ec79600033a71a5bb4897945d36bd7955b95ab2907940007742a14a16e304302a3e279500033a71a5bb4890323b878f0437927937747940001c67817930005ab6eb6915b933e5cb3467907917785c1, 0x3af15715700071b7997990007951567990003ae1561560007687844da7950006eb33a79479629d5c96ec7955b35dc2937940006612932930006eb7962a12a27746bd7956e35ac5c702a3393e2797798795000718063798000387063063000, 0x2ad36036148963763410727409c36d5ab77a5cc32b79c00001010a72d6eb13215116d67410c0b075473301801633a71a10678278678778978a1c678078b46478d4fb78e79479979a79b5b95ab7962904897940002a22a15f479b00072215779a, 0x71a5fa3775f964377218e7737243583462dd4865b357479b79d79e0006613af29779d00072357457400003857457400072218e18e0005f96336373606436443406430006e76796d36d276d63f6eb6740b001639b3a971a76c5bb7396445cb641, 0x79c0006bc62735d7940006790190190006747540166e733a10c10a72d1516eb79463f67976d6d26d379c79637a3645c964163737917e32c79e34133b5b510a0006d26d363f36463737a5c96eb79676d64137917e32c57e63436b6971336606c6, 0x18f4fc44216b0e400065e19419400072513277d49e6220007a11733a60001736ff1713a61730007023a63a600066f65e17117262262335e17100070517317300071d71b1747a100076c79f7a00003950b679f0002d42d739479e0006bb79435e, 0x48544055f1c01447a43a13bc3eb3de2560a32905d47a50006ba3870a30a30003bc4630277a40003a676c7a379f3b179f00071d0617a300038606106100001019418f4427a20000102a135e67471a71976c7904867a05193a60e46224a1784194, 0xe46e47417a27a57a153a55f7a04857a64621c03a17a71c61447804423b278b1a10a20324643bd6380360e400038566103603600071b1a11a10003bc7a40a33de5bc2567a70005d87256cd7a60002a139b3a971a71971e4a14b37a079f5d8462, 0xa35bc7a70320273eb3de2902565d13a122e7a800066122e22e0007235797a700003857957900067472577d77e7a60003a679f4a17a500001010a6bb6bc6606c635e62779e2a179c6746e70191060b075473301801633a39b3a971a71971e38b, 0x1517a27a555f7a67a85ac7903eb0803b23bc1440e40006ba0800800000102a17a84713bc1490a20a304b4427a71620277a93eb5c92907a800035735963c7a90007221621620003af1621620003a304b04b0006ba04b04b00039b3a91447803b2, 0x5c16de32d5ea7ae0005b434c6f35ec7ad0006a85c25c57367ab7ac0005dd5e03557ab0005b45e05df3457aa0007a86e87a800069b07b33a5e57a80000106746e710a0191066bb6bc0b075473301801633a6606c679c35e2a162779e0e4026, 0x3886730c57b400066e7b27b30006666683886bf3a20a737d3790a127a2824397b20000aa4394390003a303b7b10006ba03b03b0006ba07607600065134f6506533717b00005cc5d569b5c275c5aa5b45ec6e07ae5d433d5b63435dd5dc3577af, 0x4417b50007221527b60003af1521520007235687b500003856856800066e58a7b40002b458a58a0002b448d48d00066e7b27b20006646c866666a6c07b27b46c36671686683a13906703886731cc66911e39e6cb38a1e37b20006667b26683a1, 0xa11b11b74027b80000aa4024020007060597b70006ba0590590006e46de6f06f67aa6a85aa3436577ac35e5b434c7af2a10057666ef7a867466076e39b71971a71e7b17b37b26c63a93a03a148d1e31ce0167337546cb38e7b47b51307a17b6, 0x36865a63136b7ba00069b5e467467567765267e6d05b462c5f963765c34864b65d36865c0005dd65c36865c0006d95717b90002b45715710006d72d82d80002a135e34c2d50542980006ba3863ae3ad2b40542982cb5710540000a737d168379, 0x66f3167bb0006621e77ba0006742fd30353e72558146c01a0cf0ac4fe51d78063200066f30330300065f25d25d00065269b5e46746756775b467e6d065c6e563263637036c63463164b36765a5da6310007ba36c63263536f63200064b65d37d, 0x7bc0006746756776796327bc0ac30c78e53e1794aa13218246c72e7bd5184762d02da7be4a47bf00066265f1c47be0003892da2da0003892d02d00006b70f77bd00065e18218200066f30c30c0006746756776794fb7257ba5395097bb7bc000, 0x7bc01a7bf67467567767963246c4fb7bd78e30c47653e2140eb1797c07493be3b807e7c100038507e07e00046546928f7c000066128f28f0006b766f0eb0eb00066221421400072558146c7bf0006746756776796327bc0ac7bf72558146c, 0x46c7c27ba47650c12112476843c19e4421447c07493be3c207e7c40006b71241240006b712112100066f2f52f500066f2ef2ef0006746756776796327bc01a7c17c27ba4760e850950c3087c300066f3083080006b766f0e80e80006621ec7c2, 0x7cb0006623891d97cc0006746756776795092fd30351d7c77c87802de51c7c94797c27ca4715201e27cb00066265f1c97ca0006b765f0b97c90003892de2de0006b73890d37c80003892d97c70006b71137c60006b71177c5000674675677679, 0x7d00007be7cc51c7cf00013f7be7cc4a47ce00065e66213f13f0007bd0fd72e0db58113a7c41bf1d651649e30c5181822da4794a47be7cd0006b70fd0fd0006622037c40007c30db16b2ef2f57c401a0cf7c50ac7c67cb7c30007cb7be7cc51c, 0x2fd7d27d10006226746756776797817d25022c47c72de16b5a343c7687d20004a551f18f1a82c82da4c47d20003892c82c800065e1a81a80006746756776797cf50c2fd7687d051d4792c47c77c64c443c1827d10003892c42c40007c975a51c, 0x73e3a16712606723a96686693887d200067425d67567774d0b06797c32587c30006746756776797c313a7c42081bf1d67cd7816227d12ef7bb31a5027c300066f31a31a0007ce7d13080ef7d04797d10007ce6746756776797d150c30c0ac, 0x6621487d80000ab6624154051ec7d70005b469b69d5ab5b334f69f6e67d60003ba7251323b018f1944ab7d500069b5c275c5aa5b85b45da7d334835a5f96f25dc6de6df7d400064b6f262c5f963734c7d236f3603685fa5ff5cd77332e5b67d3, 0x9f00069b5e467422a78474d3b61863b03de58122a00065e1861860005b469b69d5b369f6e65ca5e46747d73c07c27d821e7c43ba3b64040db7684fb06130c0ac4652914f622d22a50722a0002b44f64f60003ae29129100066221e21e00065e, 0x5ab5b37d669f6e635e5ec61022d5c95dc64c3613633685ca5cd34833864f33722d0005b46db5ab69b69d5b369f6e635e2a17d636f6355e474d2a736b5ca65b36134025d5d136064463d2587d55810fd22a09f08a4221bf01a3be22d00038609f, 0x6bc75c5aa5b85e467474d0b05b465263125d7c37d37d45ca5dd6f262c5f963734c6db7d234036f3603686446356345fa5cd25836132e5c95c15b63582a16f63387d564e5810fd22d7d622a0a709f42522d0006d572763336f6356f669b69d5b4, 0x3277d30005b434834c69b6d572763363736f63536932732e5b35dc3687d25fa33733864f32700065a25d36f5b46db6f669b5e474d5cd5d63683613405c863a6440a12587d55813276713a173e5fa33737164b3270005bd5ae33c2a700069b5c2, 0x7d900069b5c275c5aa5b86d16f25dc32d6346d55f736f35f5ad6365d55cc36472633c63d62035c7d70005f96e06f25dc7d400022d69b5c275c5aa5b85e46740b05b45c16de5ea32d5f96336377d236f36032e5f25fa2a75cd37136835c5dd5cc, 0x5c26bc75c5aa5b874d0b05b45ca5dd6f25f963363734c6db7d234036f3603686206356345fa5ed63d5cd3543610a437132e64e5c95d47d66f67d522a0fd22a0003853870a40a400069b5c27d335e75c5aa5b85b46f25dd5da7d434c7d23487d7, 0x6377da36f36032e5fa5cd37136835c5dd5cc32722a00022d69b5c275c5aa5b85e46740b05b42a122a5da7d434c7d23487d763363736f3606345fa5ed37b37164f3685dc7da35c5cc32722a00068e32d61932e3605bd7da00069b5e467425d22d, 0x6f67d50db7bd3bf7ba7c113a1bf1d67ce62800038538709b09b00035f33b5fa3270006613af2ae2ae00069b5c25b85e46745b47d335e7d96285f964368025822a22a00022d69b5c275c5aa5b85e46740b05b422a5c16de6e05ea7d232d5f2633, 0x67467567767932709b5cc6f67d55810db72e7bd7d33d17d900001a0cf0ac5167d30006155b469b5aa7d26db34c5e467467567722a67925822d5c26bc75c5b874d0b025d7c365637b3726546535fa3277d634f09b36f3355f26195cd35c5cc, 0x4340003be13a1bf3b43e618f7dd0005ea6746756776797d55810db72e7bd7d33d13be3d213a1bf1d61010fe62249e3b44225234981827680490457db4d04da7dc4d00006611547dc0003ad2877db0003850490490002b44984980000ab3d23d2, 0x37b5fa6536543722ae25d6db34c67925875c74d0b062835e0925c15f23352a75cd5d635c3737d94d06f65cc0a17dd01a4346bf6726b86687de1a713a7bc4100596646c31e53963960000ab4104100003e618f3f67de0000ab3f63f60000ab434, 0x62837b34f65322a00065665437b6280006746756776d07c367e4d000069b5e467467567722a6d022d5c26bc75c5aa5b85b434c73a7c365637b6546533967d634f32d5ea3960005b469b5aa7d222d5e45b85c26bc22a6746756776d073a7c3656, 0x3850940940006744654831bf1d658172e5235662c43dd0007c53964841151203dd1150000aa3dd3dd0005810db72e7d33960006ba3870a90a900033c36065522d0006ba3860a50a500069b5c26bc75c5aa5b85e422d22a3965f97ae4d0656]
private def sub_c_0_1 : List Nat := [0x69b5e46746756776792585b85c25aa6bc4d022a75c74d0b05b437c0a535265365037b3713375d55cc5bc3767af34c6db7d25f75b632d6157da35c64822d63d5cd0a932e28e65579d1153dd7493be7dd13a1bf1d60946227ce3bf4617bd115, 0x6355cd5d636136b61d63a65462800032e3605ae5cd35c65400011569b5c275c5aa5b43dd6286d57276375ec36f7d25fa62800069b5aa5b81153dd32722a5b47af34c7d25b66063346280006156d13dd00069b5c26bc5aa5b85e44d0115651115, 0x3481150003536375ec36f34c6345b67da33432e5cd36836b35c6495cc37172700022a69b5b85aa5c275c3376333535b433b7d27af6d10005ad5bc33b63300011522a69b5c275c5aa5b862835e5c17ae6de3346336375ea60632736f36032e34b, 0x3b53bf13f72700038505c6d10006ff3a16fc01a0b86bb62753726f2703a962800062562435e5370006fd0b80b80007015373dd00070514b22a0005b469b5b85c25aa75c22a1156283376d16333533dd22d7276f27ae5dd5da5dc6de6e07d7, 0x6747b56d86fc7b77b83946fe7162986c66472d87107b93dd7547557ae3dd0006fd7677ae00064670f6d86ff39d3a170b11572a50d22a3a97033dd70d7040c63147332d848d7b96287557ae7c33dd0000e87d07c30001155f15347686d17277ae, 0x6a87de5b36f57df00069b5b67d97de0005ab5b37d95dc5dd3577d90005ab7d73433575e07d90005b65df3437d70005d45d537a7d600033f5d43797b50006e46de6f06f67aa6a83555aa3436577ac35e5b434c7af5ec0767ad2a10057666ef7a8, 0x2257e34ee7e27e40002b44ee4ee0006c23ff7e30000aa3ff3ff00062770b6283960cf7d377d7e07e17e24197937e00007051597e20003ad1591590003ae38666138569b02d02c5c27e10005b46d839477f28e7df29934c0547b96c62cd7e0000, 0x41c7b50000106de6ef7b56207d60a370b70e6a86f07aa6570a737d5b476634c6747e07e47e122541c1fa1494657e510615f4697e000066115f15f0006c24027e50006621fa1fa0000aa41c41c0007832254ee2250006200a370b70e419783144, 0x3555aa34379c2a10057667a86746fc7b76fe7b50af7252317d677f4847887b50007057d67d60007951557d60003ad1551550006fd2312310006fd0af0af00001070b6de6ef7b56f07aa0a737d6e77ad6276206797d60a37e01d61bf13a208793, 0x3797b03dd5f56207b536566076c39b71971a71e7b35fa6c63a93a03a127d1e37e06cb1ca26a11041c77548d21e08c1131130006b71131173c511300038708c08c00065f26a26a0006e14397e00006e46a86de6f66f07aa6577ac35e5b434c5f5, 0x3eb2903c50002b44963a00006bb6bc38b6247946d674674711700010a6bb6bc33a38b0e45ab7966246eb7941136d67417467470e40000107a86e76e46a86de6f66f07aa6577ac35e7ad6795b434c5ec2a10a737d7666ef79c3555aa7af3430a1, 0x3c500066e5905900002b459059000032f2884946a00002b44944940003ae28828800069c6bd6ab4966570006a04966a24960006a45fd4960002ad2ab5d13dd0006613af2ab2ab0003863ae0330330007221a21a20001447761623bc7a90275c9, 0x71d0587750003860580580000106740160186e710a0191067a27a60e46bb6bc0b075473333a6606c671a31b11735e5bb62779e7a553a55f7a03a03c54423b24401491a21a10330270323bd63c3eb6383dd76603665746432f2886a06105900e8, 0x5bd5ae33f10a00001033a71a6746e701601810a6bb0191060e43c516d72d1511325bb48935e5b95ab2907871fa7834710e40000100e46746e710a0191066bb01801633a71a7a27a63c56e40267755bb48935e5b95ab2907871fa7834713c5000, 0x3395e874173c7a800f00d6765b26782996d067f6817387b57b47e405d3de7e500071d05d05d00038605d05d00071b71d1707e40006db34c38b7403eb7b500067467667600067400d00d00067400f00f00038b0927467477b30003950b13c5000, 0x10c7ea21810d21a14446e7eb00021a66b6b96701d221a0007e944077e18f7ea00044043c18f7e90005ab5e56e833973c6bd7a85b22997e76ab60a7e800038b31b7e67460927477e700034c76c7b47e405d3b03de3c57e600001038b33a5e56e8, 0x1686683923886c83a266a0d871c6c46c90de38a38e1cb1ce3a10de00063f00e2ac10c3a07ec0003ae3ad2ac2ac00067400e00e0000107a87477a37b331b76c5b95ab1071175e56e83395e873c71a7e801810c7eb2183a063f7767e8000010018, 0x2394db6820002a17492394086686c93886c42390000ab4084080006726bf70a2a17496824092392390000aa4094090006a85e47f100032f3306007f000019418f4ab7ef00039523e23e0003ad23e23e0000b07337545157ee0007220de7ed000, 0x5e56e83395e87417a811776c5ab10731b7b37ec7ed3c573c69c6bd73375410c7ee5343a026a1bf23e2ad2907ef4277b43de03234c08861c6ab7f07f24967f20007f133a5e57ed6e83395e85d871a73c7a86826a02880c85905740e857e7f2000, 0x7667f400033a0e47a838b5e56e83395e87417b331b76c5ab3c55b97477a37e57337e833e7f37b47667e80006bd6ab5ec5f132f6577f30000e433a5ab76c3c57a838b5e56e83395e874131b7b37477a37e57e87f27e800001071a33a5b938b0e4, 0x7837ec00072215b15b0003af15b15b00071b14c14c00001076c33a5b95ab1073c538b0e45e56e83395e87417a811773c71a31b7b37e878e7e501873310c7f433e7ec7f22187a214477e78a21a7e80007a838b33a5e56e83395e874131b7f37b4, 0x3863ae0370370000101c61447933e026a06a53e7f500071806a06a00038706a06a0005e56e83395e86bd7f17a86e37b55ec33032f6177f200010c73363f76e38b14c7ec7eb7ed7ee53421a1bf4fb47e7837ec00063f76e38b14c13a15b47e4de, 0x4277f80006a66a47f700060f60b34b7f60000105ab5b96e86bd6e333d63f76c10e7661073c55e533910a7a81175e873c76e38b14c01875410c7ec78e30c7477eb7987ed7f261e0437f547e1bf20876a48019418f3454aa75d23e03746a7f5000, 0x33f69f6ac6cb5cd6a16b01e31ff34761b6a33943906a76b40cc7f76b232f6155f93377f861e7f935c7477fa13a78e15b19c1a62e64de4cf7e42e60007234cf4cf00065e19c19c00068f6905df64c3377fa0006ba3870937f900039b3a90a127a, 0x1bf26e47e7211f53154de7f50007e405d3de7e80006e86bd6e333a5e53395e869c5ec5f132f69f7f76a34cf00038b0e433a5e56e83395e874173c69c6bd7a86606c671a71971e76c5b95ab11710a7e86e377876633d7b57f500f5b260b7f6110, 0x73c10a10735d61b6a74cf7f97f560b7ec78e3153df72126e7ec0007f92a27a86e833973c6bd6e376c3c57e810e7666bb5e86606c671a71971e38b7f53df13a78e1a67ec4de7245b21ff0d96cb7f500035d61b2a26bb76e38b14c71a71971e7a0, 0x4240000aa4244240007f57242d663f6bb76e38b14c7747a01bf55f47e7fb1062a760b7fc0007f978e3153df72126e7fb0003a32d62d60007f938b1811a67213df26e7f50000e46e86bd6e376c10e7663c57a838b33a5e53395e87417b56bb2e6, 0x6c671a71971e76c7ec35d6d65ae42411026d6cb3901e37ec00033a0e45e56e83392e67ec5c917e7a873c38b5e87416bd6e376c3c57e810e7667b56bb6606c671a71971e61b6a74cf7f97f57240d90cc2d66cb2217fc4245197fb7ec0006e1424, 0x1e322139061b26d80000021878a1447ff00063f6bb76e38b14c71976c7847a27ed4fc0f37fd53478e7983df7fe00001063f6bb26a1bf7ef47e1c67fd00071d0f30f300001010601877e7ee7a27ed7fc0000e433a5e56e833973c7a839b3a9660, 0x71971e3c203261b35d26d4093901e380100001033a0e45e538b6e83395e87416bb63f7ec5af01810c10673c7fc21a7ff7ed7a87330b07fe7886bd6e37b52e67834fb78e7984a980035d7fb61b4cf6a780000039b3a96606c671a71971e5bd409, 0x5725720000385725720004a953478e7fe00001063f0e47a838b33a5e56e83395e87416bd6e37b56bb2e673c7ec5af0187330b010c1067fc21a7fe7883de02a7ff7ed8008014a953478e7ec0007744698017987f97b480100039b3a96606c671a, 0x30c4aa48050206a40b3c423e03746a7fd00071976c0f310e4fc10e00001063f1066bb10c0b075473361e76e38b14c71976c7883de47e02a0f310e4fc1fa7fe77426e4697211817242d657255f08130c40b5062ad17e8000000ab40b40b000723, 0x5b25af60b11069f6cb6a11e361b3903797f87ec00001061e63f6bb01873310c1067fc21a7ff7ed7fd1c61447807833e078d06a4fb78e30c4aa53e26a7fd00001063f1066bb10c0b073301861e76e38b14c71980078418f10e7fd47e53413a208, 0x32f6155f92d633733664d7fd26a71f0a701d68d8000005215192bf78e3084a151b1932794aa7fd00065f2792790007221931930003a32bf2bf0000e47a838b33a5e56e83395e87416bd6e37b52e673c69c6606c671a71971e76c7ec7f261e7fd, 0x2652650005f95ec3508010000107ec0e47a838b33a5e56e83395e87416bd6e37b56bb2e673c69c6606c671a71971e76c00f00d00e6765b25af60b6781103c533d69f6d06cb7e85c96a167f1e317e34534768139433c6840cc68668868a61468c, 0x3860680680002e63942d639033a0e45e56e833973c38b5e87418007ec6bd6e333d5ce7fc7660b07547337a87b56bb39b3a977455f80232f3302b961757026d7fb6146181338030003a32b92b90008015f93372bf65326530851b80200065f, 0x6e153853800001033a0e45e538b6e83395e87416bb7ec6bd6e333d5ce80001810c10673c7fc21a7ff7ed2e65c93580b07547337a871a3942d68035197fe78e30c18f79376b0a203306849a50229d2084698030002b449a49a00071d068068, 0x2f100066e58c58c0002b458c58c0003853870860860005ed3308015f96063378040000106bb80010c0b07330187ec0e46e86bd6e338b33a5e53395e874173c76f38e6606c671a71971e76c33d5ce1067fc21a7ff7ed8031e36cb0f6110538803, 0x5e832f3306178060008038000b07330e47a838b33a5e56e83395e87416bd6e37b52e673c76f38e6606c676c0d90f67247f580411242153802a08680532f33061780500033a5e56e83395e85f96025fe33733632b13362e58c2f180500071d2f1, 0x80226555f80879a7ec0004a351b17c8080002e66606c671a71971e8056cb1e33942d68038000b07547330e47a838b33a5e56e83395e87416bd6e37b56bb73c5ae4212a202a55f7fb8040868068016025fe5f72dd13357080700033a5e56e8339, 0x39039b3a973251977426d55f5a279d7fc0008072e66606c671a71971e8056cb1e33942d68038000b07547337ec0e47a838b33a5e56e83395e87416bd6e37b56bb73c8015f95f733733660665334b5fe32b62e3615c95ce17e7fc7fd2bf774, 0x6bb80010c0b07547332e638b0e433a5e56e83395e874173c7a839b3a96606c671a71971e8056cb1e33943902d68077ec72832f8067f97fc78e7fb3df3b16187741bf26d7ed61451521b1332b94680b90e851a1c40006b765f6620b91c44680b9, 0x33a5e56e83395e874173c69c6bd7a86bb6e37b58007337540b010c1c47f25ec32f2d635d5ae7ec6d64247747b479a02a3de1c400035d39b3a96606c671a71971e78e7983df3b11bf7ed51521a26d4093901e37ec0006145f16a469f6a32d6000, 0x2587ed7fd8000002fd30353e7fd00039525e25e00071d71b7fc7fc0000611743ea7fc0000105e56e83395e873c7a839b3a96606c671a71971e76c35d6d626d5ae5bd3901e36cb40911010b5d85af77e7ee0181941937ed4427fb0002e638b0e4, 0x6388020003850820820005e56e83395db5c95b93572a135e73c7a87b580007f02a05d08163b7b40853a67a371f3df26b80200038708508500038607f07f00039526b26b0007a87b55b92a135e5c95ce5e56e833973c3eb7fc3de23325e7e67b4, 0x5e56e83395db7a87b55b92a135e5ce71a71973c5e880002a05d7b43a67a33df7a048d77e5d880276b40b1448020005e56e83397a873c5c95b97b55db80002a35e2a105d7b47a33a63df26b71f5e85ec33035780207f5fa33233760507e082, 0x28c00066e58e58e0002b458e58e0005e56e83395db5e85b935e7a87b55ec7282a15c95ce71a71973c8027688037b43a67a38053df7a026b79f48d7ef7ed0b07541c62727ee5d82b950351a7bb80200065f27227200071d31280500071b156803, 0x1700b100071d1701700004044fb06117000072213913900066e0b10b100034c29966666a0d830b6680210b148d35e0921a53ee0b10006646c367071c66a0d86661686c938a6686733886c02990b11106cb1e33942cd55b49d1700b10003ae28c, 0x3395e85b935e7a87b55ec3308025b260b34b5fa3323375c95cd33c00f5db7286766786d067f6816846866887f132f62b34f62a36a64b5af29900c2a171a76c73c7e47b43a67a30ac3083df48d3b158e26b1bf1107ed28c71f6cb0b10821395d8, 0x6765b25af60b67833c29934b6d05ed5fa67f33233768168468668862b34f62a36a64f64b3540b126b7b405d3de3c548d01a7c642430b08c1653b60b100071b1651650003ae1651650002b449230b0003a67a37fc3df08226b71f26b0005e56e8, 0x6271bf01a3be4be0007801441c649f49200078431238a00074d75549d3120006c74be26b0007221651650005ab16866839238871c6c43126c94fc1650005e56e83395e87f15b935e7a87b55ec32f7283302a15c971a76c73c5db5cd80200c00f, 0x7a807f02a05d63b7b434a08578e7a35db71f3df26a7000005bd5ae34258e0007a876b5e56e83395c05b971a71971e6c170076c73c5e86d64241bf01a77426d3901e36cb4090d921a26b38a49277e7c84be46546902726b00035d6d626d3a1270, 0x73c80002a05d7b43a67a30ac30c42448d3b11bf77e7ed5d81654091fa7831ff5025f117925e25e0007a876b5c95b93572a135e5ce5e56e833973c69c5ae5c026b5ed58e34b4967b57003eb7fc3de23325e3477e67b42585db7ed7fd25e00073c, 0x25e7847688037b43a67a30ac42448d3b11bf1067ed06116506100066e0610610006646c866671c1d10de0614927ee3be3c24694650270610000b15c95e56e83395b93595ae3475af5c03576585e87f135e7a87b55ec32f3302a15ce71a71971e, 0x3ed7ed51521a4044fc10a5ce06125e7f308025e00071a0bc2586bc61c0323a001a0ac0cf57d5192fd25e0006b765f0bc0bc0005e56e83396bd5af10a0616ab60a0b10005b92a135e5c95ce71a5e56e833973c5e87a87b50b13595ae5c03475af, 0x5ae2e61c435e7a838b5e874131b6bd71a71971e29910a0617f36ab0885e97f032b61921b1334685740c826b0000100b075473333a0e45e56e83395bd5ae38b5e87412e679c1bf7fb26a1c435e7a831b73c71978419419379a4ab4de78e79f805, 0xe45e56e83395ae38b5e87412e679c1bf7fb7a01c435e7a831b73c71a71971e7337540b025e77e3de21a3bb4097ed26b6587f35f102a1ff7b416525e0006bd7b50886ab5db5e933232b5fa6580006e36ab60360434f5db00033a0e45e56e8339, 0x35e7a831b73c5ae0b17330b025e7a326b7003de6587f37b402a25e00078479a4de70000001033a0e438b5e56e83395e87411c40b10b07547330185ae2e635e7a831b73c76e76c29911010a7f44de6cb5ce13838a1063de21a7ff26b26b00033a, 0x7547332e61c435e0e47a838b33a5e56e83395e874131b6606c671a71971e76c7e67b455f6582d71103946cb1e37f10002e61c435e38b0e433a5e56e83395e87417a829902a6587f37e600033a0e438b5e56e83395e87412e679c1bf7fb7a01c4, 0x39b3a96606c671a71971e7327f12b602a0297f35e908832b7f06005fa3326553372686521338085902cf2f15a25381e30f66cb2680003892cf2cf0006613850290290006bd6606c67b455f7b50882d76ab3945e92b632b5745fa1336552b6000, 0x79f8053157ed5382b635935c5c95061fa1491653e111033f6cb1e32293943902d74c56ab33d08363b6387f82680003860830830006e15442b60000e47a80b038b33a5e56e83395e874173c3de77e75473325e2e679c1bf7fb1c435e31b76f38e, 0x26a7a07a831b5e56e83395e873c76c70030c79f3157ed5152b621a3591655c910733f5d07ef1c623e4692b60000100b075473325e33a0e438b5e56e83395e87412e679c1bf7fb26a1c473c6bd7a86606c671a71971e76c77e3de21a26878e30c, 0x3891e126800001025e33a0e438b5e56e83395e87412e679c1bf7fb26a1c435e7a831b73c7330b02687841943e12b64214c54de8030297f35e908808432b5fa33265533735464b64f36825e00079f3157ed5384c50000107840b075473379c1bf, 0x3395e874131b73c6606c671a71971e76c79c1bf25e00f00d6765b25af2656783c52991106d07e56cb67f79f3081e36817ed3947386830cc7b57e834b1ff5ec51b51532f3302b926821a5fa5744e04e433228628c62b25e000661286286000662, 0x66b6c43886636706be3943921682d579e3973970006ab34b7b55ed5ec3302b60000107a831b6e86606c671a71971e76c00f00d6765af0b16782991106d06cb67f1e36813946830cc2d734b5720cc0000102e61c435e0e47a838b33a5e56e8, 0x837f863b10700078473370079f7a37ed4047ee5d87fb0001bf1c06bc6c10006bd35e2b631b76f38b76e5ed33032b5ec5e95f67b533260734f6066532995725446271bf2652cf4ef8081385a20000384ef4ef00079e4c56c15440007063974c5, 0x45d00001071a71971e1c46606c676f38e1126cb1e33906c139b3a90c433a0e47a85e56e86bd3395e838b7412e635e25e2b60cc73301831b73c76c7841947fb70008879f7f35f17ed0617ee21a16533d10733f10a63f7a95cd18f75d34a35645d, 0x5f106102a72832f3302b97b445d7fb5f760333226662e33630955027551a4a217510700065e66f17517500039527527500066e55055000071d30930900033933d33f10a7a95cd34a35664c6493327fb00069c34f62e33233762b6056a469f6a2, 0x23a00066123a23a0007234d226600025e1c42e638b0e433a5e56e83395e87410cc1070b010700033a0e47a85e56e86bd3395e838b7412e61c435e25e2b60cc75473331b73c76f38e6606c671a71971e5a21126cb1e339010777e3de0887f35ec, 0x3ae15e15e0003863ae0300300001070e433a5e56e833973c7a85b20b042175473325e2e61c435e38b5e874131b76f38e6606c671a71971e7320860887f35ec02a7283307b43a679f7ed7ee5382b91810f65772666cb1751e351a5a439023a, 0x7a838b74131b76f38e71a6a02880e95902f70007180e90e900075473338b0e433a5e56e83395e874173c71a71971e5d81ed7ee38a2f12f750c5a17cc1ed00071d2f72f70007a035e76f38e71a3a679f7a30fb49403015e3b727500071b15e15e, 0x7a833a5e538b6e83395e87412e61c431b25e23a5ed33010773c5b20b042175457202902a32b5fd2757337a035e76f38e71a7ed0fb5986a021a4db4d20007a84621bf0121067a44851c61440273e030900033a0e45e56e83395e83302e61c435e, 0x860885f110700033032b61523a0001070e433a5e56e833973c7a85b20b04217547335ae25e2e67a038b5e87411c431b76f38e6606c671a71971e79e23a5ed57233032b57e02a0295f65fd7652751ed2f73097ed4d253820f0f66cb1ed0000e4, 0x53a7001d60cc0000860885f13090007180e10e10000e47a833a5e56e833973c38b5e87412e61c41071ed35e31b5af7e527500076c0b03c55af25e0003a67a33df1ed0002e61c435e0e433a5e56e83395e873c7a825e1075b20b04211ed23a5ed, 0x74131b73c3de41f7a30e15af7e53c500073353a7001d60e10006bc31b76f38e39b3a938b76e0b30e13093de41f42179a7a334b7b47b513860a4de53a1d60b30006bc35e7a831b5e56e833973c76f38e39b3a95ed0b30e13093de41f4217a30cc, 0x2f939472460951b1e31811a77ca50f4a91380b30007221a71a70007182f92f90001c46bc0e47a833a5e56e833973c38b5e87412e61071ed35e31b3c57e627573310c53a7f17b41d665826b26b0001072e61c435e0e47a838b33a5e56e83395e8, 0x1c41071ed25e27553a73335e31b6606c60b379e6275ae4243c56d65ed0887f37b402a0b300010733a0e425e5e56e833973c7a838b5e87412e61c41ed27573353453a75435e6606c671a71971e76e6bc0cc0b35fa33233765226b5ae2cf2d7354, 0xcc38e0e100076f0cc00033a6606c638b0e46e87a85e56bd69c33973c5e87412e61c431b35e1071ed25e27573353a5347ed0b333023a5ec79e7b56275ae6ab49610c1d60e12f777e46221a0b30000e47a833a5e56e833973c38b5e87412e6, 0x3c800001025d3c50000100c22f90006b765f0c20c20005184a017d2f700001017d17d00065e66f17d17d0000102d02e600049e51678e27500001019e19443c26b00013a1bf1d649e25e0000aa3c81c40006e80e41070006a833a5e573c3390e4, 0x105a45d80002c42c84bd5a40006742752e62f73c525e38a6e76794d25501215345a24d200078e0ac7ea5a20000103037682fd50f55000001050f2c849d25d25853e50f00001051859e25d2c449d50f0006747d37ee3c84d200046c4767ba, 0x30c8020005b43be7e16d60924655c56f63b08037fb80023453b53b00070c53b53b0003ae2342340007060628000006ba0620620007688035347f10607fb0003850600600006d86ff39d7f10002752e62f73c55505157fe7e57e600018f5d87e5, 0xc413044529c00066129c13000076f38e39b3a96606c671a71971e0c41303906cb1e30c40006d704180d0003870410410005bc5ad58e80c0006f66e480a7ac2a180b0006e46f680980a0008077ac80900069b7de5c15c46f07aa355807000010, 0x80b51529c81280d17b81128e35e80f29c0002a06a80c444513035556f5cc28e58e80f8112a18120006e06da6f75f98108110006de3343536068100006a85c280e80f0005c55c635d80e00072356f56f00003856f56f0002a080c5ad28e80d55e, 0x6a87d37ee25e38a29c5aa5c209235e3be5c16db08681129c0005b42752e62f73c57d37ee25e38a53b02a46529c53476805d43c15829c00066115815800038a25e7ee7d35b453b02a4657e16db6a82752e62f73c52f926b80278e4a93b17686f6, 0x5b85b47ee76602a53b3b07fe6f65507de63f8157396e034081600063f6796416d26d381281436036133c7ad5fb5f737581500063f81337a81400076d6446796d26f436081300063f64437a8120001567dc66a66b66c6702ee6be39053b0005b4, 0x38a8168173be7e16d64658186e07fb3b07fe6f65505bc5ad7393417fb0005b47666a85b37df53b6f63b08180005b402a6db4656e07e180b3b178e15853405d8170005b46a87d37ee25e38a5c28164657e12a13be5c16db6e08160006a85c25aa, 0x69b68e5b55b334c8180007d37ee26b7e629c81729c0006e433a63f8148130a281676b38b1b381700063f6ff3a137a0a227c7fb8160007024267fb0000ab42642600063f64173927c27d3a927c0002752e62f73c529c7fb29c0005b47d37ee25e, 0x5bb81f0430263b182000066e58681f0002b458658600001067967b01b67d67f68181e00081981c81d00069b5b469d81875c81a69f81b6a281c81c0006d26d36a581c00069b6a75d281b00068e77b35e5ac5bb34081a00069b8186f58190005b4, 0xbe00082276c39b76f0bd3a938e6410be0bd0003950bd0bd0006fc6ff0bf3a181227c8220006fd0bf0bf0000103038210004a982082000068e8201906835b55b31917901985c95b94c13588200006d94c14c100070519119100017a38b1b3776, 0x73b6e77250192fd7835028230006d95678220002b456756700066114f14f0003850670670004404aa0bd82000029c7d37ee26b7e681e76d63f2752e62f73c52f917a82078e5345398210bd59e77c6d86ff3943a127c8120be77c0002e12e36c6, 0x39470b6e42557698255377f935d4098260007946246bc6272a034c2d50548250006b73890d60d600015022f3888240003ad22f22f0003ad1501500000103031fa8236e86e772516b0192fd7835028230000107551fa3036d86ff39d16c14f822, 0x5371c30006e85817256ff3a10056f62563bd3a90831c150782800070c50750700070639739700066b6706b96bc1d85376246273973970006e85817256bb6bc70b8266f00056f63bd08308d5e140935682700038508d08d0006bb6bc6ff3a16d8, 0xcb00009235e64611f3ca82a0000ab3ca3ca00070e1d68286248290006d71d88280006d704c04c00038704c04c00066d46d8270000106e86e70197256bb6bc6d86ff39d3a139470e5021c678059e0d682739759b1727818282553a97691c3825, 0x710f200007117f0f23800710006ff3a17446d66fc6fe82a82c7161a382e0006ff3a17446d66fc6fe70e82921371082a82c7161a382d0006740cb82c74d7844a182c00067478746116b53a3b182b82c0007060e582b0006b73896620cb1d3461, 0x4086740cb6d86ff39d3a16fe70b82e71072a50d22a3a970370d7042550f50f25b48076f017f77b2c33555ca5665d911829e65a3cf4640831fa40482e0000ab3cf3cf0003ae29e29e0006d72c32c30006c517f17f00038e38c14a38f17f000385, 0x7807c82c482714a71664670f82e8264fe0050606f640935d2a03115376247117b92d71c30006bb6bc39720982e6f082e0006bb6bc6ff3a16d83946e42553bc3a976904c2568252985bc82e82e0006fc35d6de5b910a0af6d673b72523182d3bb, 0x1fa3032fd7835028230006d86ff39d6d16db60b02a8231c36a816c14f33a8265e573c3391c30007255817878260000106db02a6d86ff39d6d160b8236bb6bc3037336fc6fe39470b70e6e85b56e77ae72558116b0197872fd8245b31c31e259e, 0x37983400060b8324dd8331306e45dd68d29e2b260564973633483400078f1583bb6280cf4a18330008311d60cf4628320000cb56683100074d75578476a8300000106d86ff39d68316c14f0e46e772582682367967b01b67d68167f82f000010, 0x78083700046c4fb0ac83600063f76d77b33d5c964117e3798350000106d86ff39d6d102a6db60b82f6e816b5817256e75aa5b51c330376874d8301fa75582363f76d67967b01b6d267d67f68168568768968b8342318245b377b33d5c964117e, 0xaa4114110007051508390006e85b37668357ae8340000106d86ff39d6db6d102a60b7333031c382f6e872516b8348267ae8245b38352fd8385022087bf4fe0ac1c30000105817251c614478059e78d2d07bf8370ac8380008362fd4fe59b, 0x1301d883d0007011d81d80006706b958455c1d81d80003ae29529500070683c83c00066c2ee66b6706be39d7496d606058483c0000385845840005aa6e816b58170b7bf6280cf0ac83783483982677f2a078f1584113e283a83b0006fd23583a, 0x5376246272102a170d31155c59b8240267807c85b381850282e82e00082e76682e0000106e85817338275aa16b3037681c370e83b20e13b1bf2081d683d8342fd7935028340000102085813ba16b68e33a8396f65c58264dd83c2953b45dd0ac, 0x2a055c58479e66b6646666676683886696bf3a483f0006bb70b53735e35d83d41183a83e00070283d83d0000ab42b83d0006e85b334c7665b57ae6e46f600583b0006e86e70196bb6fc6fe70e14a71664670f5aa16b5816d86ff39d70b39720e, 0x16b58133a8398268402952935dd84100001055e8348400001e20d64648340000107331c36e85813ba16b6e73037686d86ff39d3a15aa8278346bb0192fd82e7bf62883b68e6de8396f682683c83e7946276e06245ad83f73e1723e282e000, 0x84282665b65b0007665ab6d86ff39d8402952935dd5c85dc6e42fe28f6eb65b8434dc55d3586937805bb63f34065b00068e5dc5de6cf8430003586946cf0006d965b65b0005de29356e83465b6cf65b0002b456e56e0002310260040056f6842, 0x8450006d83946fc35e2d50cf6c66270d08440006d956a8430002b456a56a00003848748700029529382e76d6382fd2914dc55d7808410006d86ff39d2fe28f33b58782e0007015875870000385875870000103037331c36e858116b3ba82e841, 0x6fd0bb0bb0001831826d265b0006b73890d50d50000103037331c36d86ff39d65b6a816c14f0e433a8266e75817663ba8405ab07b6e45b684168384581e2fd8388460e40000105022087bf4fe0ac8460006fc6fe6bb79c2a135e487843844, 0x3616445f75ea3607268480006d704e04e00038704e04e0000101076e767416b72582367901b75525174d7681864a30d501983081e76d63f1fa3037335816d86ff39d70b6fc6a814f65b68333a77f4af44e2fe77b2a20bb5025ee1f730470d847, 0x1076e767901b1866747682513e44a304e0192cf6d36d216b7335817256d86ff39d6fc6fe70b70d0f217f6468485aa84977f78f84a1588480004a13b462884a0001075812318248358423c78490000ab3c73c700076d63f32730464133d37a, 0x70605e4b10006ba05e05e00038604d04d0006c54b11c300001010716b6743037687335817256e76d86ff39d1c30e474d1fa75582363f01976d67901b8301862514a32cf8478481f75022fe5aa84977f2318248355b30e400078f15884a849, 0x74d75582301967901b81e8306d31862517384a32cf82425523077f8483e484904e79275c5aa79b7e24c734b04d60704e0006c54c74c70006d86ff39d6d14b15b58480003ae2302300005b46d86ff39d7691c304d3e46d14b15b532f3365f9824, 0x2b456d56d00070630630600066b3066b96c43a81ce3060006d86ff39d70e2935c85dc5de2fe28f2944dc82455d5ab63f1e03586415bb37a8490006d71e01e00004dc55d7808240003ad2942940005b433a10716b6747687335817256e76ff3a1, 0x81e84d2fd7905ab84584683884c00079135e84d0000100e45b46e46eb10767430372558116b02684004e82633a7336ff3a16fc6fe6d839470e8498275b35b514a2943067165c96466ec29070f84b4e91de84c0002b44e94e90006d956d84b000, 0x4c84c80001075817256747330e404e84c3ba4b16d86ff39d6d15b433a16b6e76bd73814f82f6e381e2fd82484e7f335e5b95ab29084f0006eb5ac69135e5ab84e0000100e404e5b433a10716b6743037335817256e70266e484c6bd73807b6e3, 0x660007025525520007024324320000ab43243200072a7106de6d839470b70e75070f3ca7516280cf0ac70d53a30772c51985100073b6746fc0af7250cb6ff3a16d83942567037077040d92c33ca8326280cf0ac15853a4c84617848500006d9, 0x70515515500035d6de5b910a2996e985062061f37a8500006de5b979073b6746fc0af7250cb35d6276d66ff3a16e962033e5ec36224f8508072553a97698518523bb3ca8301104618500006280ac4325520668520007060660660006ba066, 0x83013a0d710f85246185200070e6fc6fe71614a66d38f73b5816e76747256ff3a16d83942907661552995b45ae5ee85125523102976975170f0d94c975475546d32c6d26797ce79347a4631218520006c24c94c90006c23f78510000aa3f73f7, 0x6de5b910a79073b7256e76276d66d86ff39d33e6202ad33f5ee2503638526280cf0ac4325520646d26792ef7bb5824dc1587935520003850640640006fd2502500006ff3a16de79034c5b42557695b973b7255816746276d83943bb3ca8291bf, 0x5b42555523a971072a5520006ff3a16de79035d8505f534c5b42557695b933e6202ad73b7255816276d66d839470b6fc70e8525526280cf0ac70775070470f2e375175670d1583234d551d1460bf4635520007051461460006d94d54d500035d, 0x6c54b04b00006ff3a15b42553a925610735e5eb32f5f93362526511861c38537625ad6073538540005f47658530001075817253ba5b433a5b95c435d10a2317ae55285082a8520000292995f05f435d8500006de79035d6ff3a18505f534c]
private def sub_c_0_2 : List Nat := [0x60934e4b00001076747687335817256d86ff39d3a16fc6fe70e0e45b433a04e84c3ba6d14b184f8485aa8275b325514a3a971672a2567108528545ec32f24f6d35f85eb1823362a14b06058555f560934e0e400072a70e83a7624ee5ad20e855, 0x1d66bb3973970006d839403f80d6c65b62cd84f0000e41076747687335817256d86ff39d3a13945b433a6e42553b03a97696d14b172a5ec5f132f5f85eb3367f32a12d56055b34b02998317b928c7554f28274ee20484c0002b44f24f20005f5, 0x23102580c4096d685600066138502502500010758172567462783223158e10a5d485700010758172567470b70e54435d6bb7ac5bc8326e41f908134223140c8560000aa40c40c0001075817256fc6fe70b4845ad5b62311136d635d409855000, 0x5817256746ff3a125684f5f52a235d5ad80d7b954479e6bb4b883223184f0006c24b84b80006ff3a12566db5f16e002a10758184f8562a015862743c4b30cf84f0006ff3a125672a5f16e010758172567470b7b93974ee8558566278578325b3, 0x6a87045b38563308578584b37b97e284f0006d839480d2cd5ed5f535d8580006d83946fc7077040d970f10767473358172570b39779e5f56273070cf70d46c2008570006a81075817256740057ac2312a10cb5664838448560006db5f102a107, 0x606d655c5bc2313418592c675629185a0006d72c62c60005d25d637985900015978f15883a43c3e26283f70007056c21591590002a215978f3f71590008567df76685600084c0e41076747687336ff3a16db02a6e05ec5f184f3a9703255707, 0x39470b0d970f13c85b35d1a35ae5bd50143f2923423025634fe2e378064185c0006a81077256745bc5ad3418597392912fd5634fe78085b00070513c13c0006a85aa1075817256746d86ff39d3a16fc6fe70e43c4b362875582714a43f73e3e2, 0x85d5bc85b34113b73966d46d82385b00017310772567470b79c35d13a5ae5bd50158e2923025d55634fe85d78064185d00070685d85d00066c2ee66b6706be39d3942ac37a2e15632fd64064432085d0001731076747687335817256fc6fe6d8, 0x23185b85c5c580c54485c0003976d839470e79c35d1a30cf5c646c2d520264771085c0006fc6fe5ad43f1a385b0001075816747337680e46a85aa3f78566e06fc6fe85a17355c23185c6c685b5ad43f1a385a0001736a85aa107674733581725, 0x7256fc6fe6d839470b79c6d635d1a313a3be5ae5bd50158e7161fa82330264650264159b70f1de85d00010758184443c7e285c85c0001076747338566e06a85aa0e47685813f785a85c43c84485a0008440cf6bb8440003971075817251734db, 0x5aa0e41076743037687335817255bc5ad3417392fd82382713b4b32c82c659e85e00070e17313b59b4fe1e013b0005aa0e410767476873358172543c7e285b83123185d5bc3417398238277bf13b85d0000100e410767473376858143c173303, 0x7687335817256fc6fe6d839470b84f3b06e47b76f66a85aa8566e085a85c85d62885e79c6d635d0ac85f7e285b1a313a83171623164658e5ae5bd50170f30259b4fe7801de64184f0006ff3a16fc6fe70e4b33e275573e82743f14a85f000010, 0x17313b59b66d1e07c847213b0000102c82c659e2c60002a16d86ff39d6d10e410767476873358172539470b6fc79c6d635d85a43c4b38510ac75579d3047ae70d59d5010d921070f59d00010758117385b55c34b2315ae85a00084c0e4107674, 0x1075817256746d83946fc70e2c643c4b30ac75555c59b8462312c41e02a764111e1de70f59d0006d839470e17313a59b4fe7801e063f6411de2e170f7152c60000106a86f50e410767430376873358172570e85c59d6335bc5ad76d2fd2c64b3, 0x6bb1075817256746e47b76f66a85b45c25c580e7ab2318402958320cb15843c4b384459d0000100e41076743037687335817256d86ff39d39484c84f6d13b06e47b76f66a86f58562a16e013b6bc5b82fe59d3972d577f6c62312d72a713b000, 0x84c70435d7360d96f773070f80d59c4b375113a50050000070c50050000070c59c59c0005dd5e15c635684c00070631331300035e1075817256ff3a16d839439784443c3bb7e21a47534627042312d780c5c62562553a980e0007051a41a4000, 0x5c817e85685a00070685685600066c2ee66b6706be39d3202ab3795938560000385935930000100816fc6fe70e3bb4077c51f93b382708514a44784f0006d635d40959c00035e6bb1077256ff3a16d83946fc70e3a97032557073136a85c25c6, 0x7c53b30855df17e2e427e51d85c0003b06fc6fe70e85a4b375580d82743f14a85a00001035e80f33a3b06bb6d839470b6fc70e1731a413a19e85b7040d970f75170d59c5bc80c84f85a3f47145dc35985a00016835619f3f43f400008508d5df, 0x1076747337685813b06d16bb7256e76fc6fe39470b70e85a6bd6836e381e03f2fd4b31731a413a19e85b70459c0d95bc70f08175170d0f217f85c3bb46c1fa1f940c51040a46e85608d08f12d63985a0006ba08f08f00070c510510000010628, 0x6ff39d0e41076747337685813b06d135e6bb7256e73946fc85a5aa5f05e968302a03f81e4b32fd1731a413a2c67042f00d970f85c8322862c60006d839470e5704e17cc1da1db63485c0006d71db1db00001035e80f33a72a7106d86ff39d0e4, 0x25548b3a925613b00010758172567480d0cb50085a00002a0295000075000002990290095000000101076747337680e413b30335e59d80e5813b04b16ff3a150025680f2557692c62a27e280c3ef7f92c60006c23ef3ef0000aa3ef3ef0006d8, 0x72a2567105c48502c65f155259d0001075817256fc6fe6d839470e09282a71614a13e74f4087512c60000100e41076743037687335817256ff3a16fc6fe13b35e6bb59d3b04b180e2c623185a4b37e213a19e4628327c502a5003b35b4085028, 0x5aa78e13a6a86bd6833bb25581e6283a97692fd72a7102c66e303f77b52c55425885c00070c5545540001075817256746ff6d823185a59d7ae56674d1586215aa5ef5f152c13a3396de6285c43bb7f980e0006ff3a102a5b433a2555ab3a9769, 0x13a19e33a6a85c584f09284f0000106d86ff39d1076747337685813b06d17256e770b70e85c33a6de6a85b45ef85b59c35d7ab20e13a58e08366d46d0195d51fa78307f40a85c0007f96d86ff39d6d11075817256e76743a15b95ab10a35d621, 0x5702db6376797c72da2fd59e85c0002db2dd3942db0005b45b95ab77b10a6f05ca3f40833f40001076747337685813b04b16d86ff39d6d184f6e05f15b95ab5c410a35d84f0000106d86ff39d1076747337685813b06d172585c5375c45bc5ad, 0x1076747337685813b04b16d86ff39d6d113b3a180e84f25685c3a902a2555b480e00001010767473313b0e47685813b06d86ff39d6d14b180e3037256e73a12563a97032557076a87045aa1588313f46de6da7305ea5f95fe7db33433760680d, 0x3a97032557076a87e17045aa4833f46de6da7305ea5fe8237db6795736372db85e0005c433a6e080f09285d00082910758172570b75359c3bb6210cf85c0006ff3a102a50059d5b480d23133a2555b95ab3a910a2992564b85c42d859d0000e4, 0x200200006d673b7253bb6746de6d86ff39d3a16fc6fe70b72a50d3a970370d2550f50f25b46f017f77b3555ca5d911865a3cf0360834644041fa1180008291076747337685813b04b16d86ff39d6d17256e73a185c6240cf3bb46c85d755256, 0x39470b35e5ab0924080207517692555b46f05d976620035565a4614040180833cf0200003863ae3ad0aa3af6612b46ba03838738566265e3990733ac05338239f16a38424939d39024b16939439a07238d6650f41311e43a839c0c707138c38f, 0x4db0d06bb6247306275ab02007100035e6de0206e46f680702000073b72535e6de6d66ff3a16fc6fe6d839470e82d40811871002082a71614a66d38f7517692555b45ca77b02000073b58171082a70e6fc6fe71614a66d38f6747256ff3a16d8, 0x5ea5ef5f95fe32e1581726f92526374db19d0f42ef4af13f15c4e107100066115c15c00065f24c0f40008291075817255ab5c47533bb0cf6bb6bc7940200c70002318291075817256746d86ff39d3a16fc2563397035aa707158172704483832, 0x3a16fc6fe6d839470e0c75ab80740811825571076911f75171674f14a0c700010772567433a6da5b45f902a8107ae78340708107f5d50c70000e41076747337685813b04b16d86ff39d6d113b7253a180e82959d85e2317ae74d0710c76de6da, 0x50d70d77b6ef5d635d2a03118561180004b16d86ff39d6d11076747335817256e73a170b8290cf6bb6bc01962479459c2310c72563393a97032555b402a0207ae5b38237300c700070b1077250cf6bb6bc82962459c2317940926e70195816ff, 0x4b107143c0c74b32c875580d85a2318115b95ab2c510a4b911817a1602555653a97692562cb5ad00935d6e96215cd0ac1695630710003af29f1690007051601600003ad1601600005b95ab10a6d86ff39d70b70e6a85b45aa82703f14a647710, 0x7256e75c280f5c523132e7ab8406372956797ae82324c00001013b0716f66e48096de5ea6da5b47b71076743035817256e723132e8406376792fd8238248262912955ca11800001013b0e41076743037687335817256d86ff39d3a13943b06d1, 0x3a14b173e83d29f00001035d5ae6d66de1076743037687335817256d86ff39d3a16fc6fe39470b70e3555cc58e81143f4b114a83d82726230434476970d50875120b41020b00001013b0716f66e48096de5ea6da5b46a87b7107674303733581, 0x6d85ed39f34234b2ce1230bb63a52f4953607310335c80a74973db0c24970000ab3db3db0007024384970000ab43843800003849749500003849539f0006d839471570f6fa6ff3a170e4944686470c621c14a74f38d00035e3707603820006ff, 0x7155c933a5b46e03406db6a86e86e76746797bd59d0333db3c209878321440f6650003860980980003a04854696478391441a344059d0000106fc1235c933a6a86fe49757e36663a1244952ab0335c83db0a74970000105c933a6a86fc6fe6ff, 0x3482a16a86de6656d257e3605c835563a3425fa73b80e0a63344300c02653dc42a0983dc0000ab3dc3dc0006b765f0c00c00007024304300000ab4304300006ba3870a60a600064f63d37880e0006517b034f5b860665034d73b0006d66d8394, 0x3426650000103615c932e5bd33a5e15ae5c67636a86e86745b46fa6ff3a16fc6fe6d839435e2a13826e06277592626db2d51d60cf6c671538d4976d63dc0181253be7167841a33b43dc0006d66fc0bb1236d83947155c933a5b435e6e03406db, 0x3a16e06db3402624976d63d83d203301659d6417394970000ab3d83d80003ae23823800076933a5b46de6ff3a126f82d83d02a6db5735f980d81082d0007696c633a5b483a73b5735f92ce81082d0006692623883a166867167273b0005f261d, 0x33a5b407f0833db3db0003d807f83d3d20b059d0007696ff3a123826f4977594970006fc1236d83947157695c933a6a86e86745b46de6ff3a18290cf49709226f3d807f83d3d20b04970006fc1236d83947157696c65c933a6a86e85b46de6ff, 0x6656d633a5c67635b46fa6ff3a176982d6e06276db26212383d6282381bf38d1230000106fc0bb1236d839471570f7693615c96de6656d676333a6a86e86745b46fa70b49759d0cf0ac7c551c3db0ea83d70d74d83a73b50d21c4f01230005c9, 0x38d0bb12670f3d275173375470d51a0ea0ea0006fa3616ff3a16fc6fe70e4944680c671614a74f50d21c2174f638303338d0000ab4183830003ae3ad0aa3af6613876ba0ab24a38316a3842493a109335e26f42b24a0003615c96de32e5ae5bd, 0x71614a74f75170f4100d91fa1f77174713db41800067477d72538a3db00033a5b46de6ff3a16e05f974481083d80d02a57338d00076333a6a86e86745b46de6fa0ea6e024a03f02a5730ea0007636d839470b6fc70e6db34024a83d6282381bf, 0x6281bf7443be6e06db4180006fd25c25c0003616de6656d676333a6a86e86745b46fa6fc6fe6d83940ea3a972a71038d6db83d6281bf4183d24be0d77847163b41a30ea00001033a5b46db6a86e86746de68e6fc6fe6d839470e01601810b111, 0x43482920e13a78c66d62217a64251d46d0ac2a749763e18f0ea0003be3b413a49700033a6a86e86de68e6d839470b70e3be41040f3960cf0ac7511e951d70d3ba3027b74fb43400038609509500038604a04a00070243442b00033a5b46ff3a1, 0x41075170d0f217f11f71072a22a3a970473b5f95738102ce4180006ff3a17446fc6fe70e82921371082b11f51d71617a1a34a54340003d23d11264180003616de32e5ae5bd6656d633a5c66a86e86745b470e0ea74d0b025c41842b07f04a095, 0x68768d68968b1230003615c933a5b46de6fa6ff3a132e7635c65ae5e15bd3dc6656d61230ea62774441838d83d6db0ea0006ff3a13616de6657446d676333a6a86e86745b46fa6d839d6fc6fe39470b70e74d0b025c83a42b07f04a095418434, 0x5ee6745b46de68e6ff3a16d839470b6fc6d63dc6db83d6287442706bb5c67031bf7077307040d92c23d27ee01610672546e3d82140954173d800001033a6a86de5f933435381064c65334b35567f5fe5c86811233dc00060634b5aa603685355, 0x4db82d0001323db0167bd7ba47663e00033a6a86e86de68e6ff3a170b70e83d6281bf4343d23c659d4340001011027106cb1ce70959d0006e76796740161063c93bb0957ba4174340005b43483495e04180005c933a6a86e86e76376796d0619, 0x3960cf7c553a8601328613b319e82d00001a0cf6228610000103ba3bd1fa86000082d4627ba4684e10e882d0000106e767967482913a8302087c353a6227937ce40a3bf09585f00001067462826a1bf82d4621327253e11943de85e0000db63e, 0x790790000106a86e86e76796d06d86ff39d3a17e109206008b5c543033725226765367f27968168568768835f5917bb2ef53985e0006ba08b08b00001028e33a6a86e86745b468e6d86ff39d34063d3484185dd6f64347e108d06085e85f82d, 0x6fa6d83946ff70b6fc3d85375f261d66534b58e28e43407f02a6db80d5732b75220af7258327e13ff14418f41976a0af0001682a01583ff3ff0006de5f258e5ee34b61953763733a68e6ff3a182d5f95fe33485e83d4342670794304340006ba, 0x7c42081bf1d66223c07810fd0d54346650001280c00ef4710d60f15204340006b766f0f10f10006b71281280005b469b69d69f6e637036463462022d5c83675e05da5df6de3345f73d80003615c933a6a86e86e70ea6376796195ee6745b46de, 0x34c6db6803406345b625d3347da32e6505c86405ae36825879d5e16653be0ac7c63963c082d7c27ca2687d83b67681948364de3e94a80592a104f6646c84103941e51e500038504f04f0006743c07c27ca7d87c43b640419408e3e982d00013a, 0x6a41e56a534b7d281b5ec5ac6e05f537033735d6346335c436f5d172633d5f71e50001155b469b69d69f6e66a26a46a581b1e55ac5bb3401e50001155b469b69d69f6e66a26a46a581b0a65e467474d0b03375ad6d635d34d6273d86375ec36f, 0x6c80001155b469b69d69f6e66a26a46a581b3703645bb33768034c7d25f75b63346c80005b469b6e03d85ad5b635d33d5f56205d133c6800006e05b469b69d69f6e634b5f535d6335c45c83435e05df3573d80001155b469b69d69f6e66a26d2, 0x3be01a0cf7c50ac7c63967bc2ef2f57cb85e00069b5e46746756771e56792586d00a61155b469d69f6e66a274d0b06a46a581b6c85ec34c6db7d23405bb3375ad5b66d635d34d33462765067e25d6653be01a0cf7c50ac7c63967bc2ef2f57cb, 0x43b0984377c97be3bf4370000aa4374370005b469b69d69f6e61155e46276194d03316505ed34d8600005b468e5ac5bb34c3403625ab5ca5c935785f00069b5e46746756776792586d00a611574d0b05ad5b66d635d34d33462765067e25d665, 0x37c1e50006c81e50a61155b469b69d69f6e66a25e467474d0b034c6db7d285e33768e0045bb5ab3383405ca81b5d23483576a65de5c93745f785f86035d3565ed65d33125d73b3a975f3886bf4372806500c07ca3c043700028027f3a1280000, 0x4f54551806d54500038606d06d0003573595e16c80000fd7c21e76a60006626b71e70f74791e70001e55b469b69d69f6e61155e435d34d6276524d04370005b469b69d69f6e61155e41e54375ac6e03373d85b65ad35d34d6276ef4d0651650, 0x5456f27d45dd5da5450006e05ac1e55f95b469b69d69f6e61155e467467567774d0b06792584376333306f65ed08634b6095f537b3386526314d025d6247d55810db72e6a64066c85dc3565e170926070a1686683903886be6696bf6704296ca, 0x5b469d69f6e66ef5ab2a12ac5c874d0b06095f537b33835d3566526315ed5cd25d0863787d56a64054062122247094f64f72601ce3a12120000384f74f70000ab4054050006e05ab5f75ff34b6095f53516ca0005ac1e55f95b469b69d69f6e6, 0x2240003d06733cf6687c570a46540e2083d00003d07c53c93cb12c3d00000aa3cb3cb0003cc3d012c3d00000aa3d03d00006746756776797d50fd7cd6a682d40408c22400011569b5455d26e05d137a6801e55f95ac7285e46746402586f6330, 0x62065263125d2245e133864f36a3d007f0827094256687676722120003886bf67207f0824257255814611523f314919e40a3ed1447090006747d56a67cd4043d00002a135722407f0824257255814613d07676726681523f314919e40a3ed144, 0x2240006275b469b69d69f6e65e46202244d033c6d25ee36022400066769b5d25d12e12ac5782240001e55b469b69d69f6e61155e467474d0b05f95ac6e05455c85d25d16ef37a5ab6806403306f62587286ca21234b79d3445ed6d635d34d627, 0x25d6bf6b874d0b06a67cd4054651cc2323a15780006612322320001155b469b69d69f6e66a25e481b5d24d06d26a46a55450006275b469b69d69f6e673b66339134c5ab66866666b6706be3942d52a11156a25e422434081b5d24d06d26a46a5, 0x5b47d234c5b669b69d69f6e675b6db6272245453883404d02240006275b469b69d69f6e65e45bb6205784d033c6d25ee3604d00006f669b5e467425d5b469d69f6e65ab2a11156a274d0b05d25d16402587d55786d26d56a4361578000396674, 0x64f5de3562240005ab69b5e467425d2831156e66a267567774d0b06f633057e6792587d50fd57862c34e0a46303c03317d86c83b65dc19435664f5e10a87ca3e95780005ab6a436f6a56304d081b3385f76c83615c95780006196303514d0000, 0x2830fd5813a936f33162c0a43c03d37ca2687d83b619418f3e94a84ab0461824a627867266867310145b1993910505dd5e135645b0003860500500005b469b69d69f6e62121e528375b7d26db34c1155b622435d5ed5780045bb3383405ca348, 0x67774d0b05ed5f23302a157e6792587d545b6276193967cd3314655ae79d45b00068e3306e628375b5b434c6a245b6304d037b3385f762c6c86a46496a535636781b5cd36137863a45b00068e33057e69b5e46745b46db6f66756776797d57bd, 0x3406206805ff32d5786196a422d36332e5c86405ae3443552587d55e10fd39636982d7dd63a0a045b0003870a00a000033057861936f68000061562c34d57800022468e6f669b5e46745b469d69f6e62121e528375b25d73b7d26db34c115675, 0x2836275453406205785ff69b36f3666d25cc4373555c822400035d68e5b469b32d57861922d32e5c85ae3443555e15cc34837864f57800022468e69b5e46745b469d69f6e62121e528375b25d7d26db34c1156a274d0b06f645b6d635d627545, 0x62c3406a481b6a54370005ab5df3452240005dd2122120005b469b64b34837e35a5dc6de6df2120001155b469b1e52127d228345b5ad35d62754534062022465533c5c83443555cc5e037834864f1e50005b421234c7d21151e522445b5ad35d, 0x7d83d33b67681948363e94a82f50560462c85a30460000ab3d53d50000aa3d63d60005b469b69d69f6e635e35335d34d2123554375e05ae5ee22432e6de5ea22400034d3535b469b69d69f6e635e6a23443555cc5e035a64f37863d2246da5f9, 0x6de6da5f25f97d20560005b469b69d69f6e61e509235e1155e467474d0b02246335c45ad6245bc5c86de6da08634b7d23435ea5f96025e00a635233437732e35a6516405ae25835665d63d25d3786653be3967c67d53d63c03d51267c27ca268, 0x63004600064f80e33863a5e136945b0003443686554370005b469b69d69f6e635e5ab77b34c6ef5ca2a735a33860964f3442240000465b469b69d69f6e61e535e62405635233765168e54577b0560005b469b69d69f6e61e535e62428354577b, 0xb05e13380561e52246d567925834f3d062657800068e32d32e6302240005ea6da32e6301e500064d64e33805600011569b69d5b469f6e66a21e535e04605635335d34d2123552246de6da5ea5f962c6a46a581b34036143745b35a5e133832e, 0x21900038566102f6df00049848f10423538e6b82136ca00068e6f667425d67567774d0b06da7286792583d062762635e6800006613af2b12b100004669b5b411534d60534c5b368e5dd3555e06f65e46746e525d6036db28335d6d667567774d, 0x5b411534d60534c5b368e6036db2835f635d6d65e467467567774d0b05dd6e535525d5e06f65782b13686556806196306373382b06796d05bd5c62587d567f35e0fd7bd6a66815ea4046856876882ab6ca6df7db3bf2142194e8578000662219, 0x57834864b35569b34c5b368e6036db2835f635d6d65e467467567774d0b03352b05ae5bd5c63783756315cc63a64125d6f66805da3572b22587d56d05ea3d00fd7bd6a667f6274046816ca6856df7db6873bf6882142192ab4e86ca00004669b, 0x6805cc68e32d65573b3a967467567774d0b067e6316d05c662661801c63428e09c25875f27472b4331bf01a3be6310006740fd3963be7dd7c40a03c075f0006796346f236564070900068e67467567768072867e6d068000011534d5b4046605, 0x5900069b5e467425825d68e74d0b06bf23572b38828e28b6685c64676662a17c40594de6320590003ad28b28b0006740b074d3be25d2586657dd0a07d200011534d5b404660557834864b35569b5e46d635d2836db34c5b36ca5f664f368630, 0x3686306da05962762635e05900069b5e46746756770465b411534d60534c5b368e57834864b6ca5f664f36863032d3556d635d2836db6805cc7092580b074d73b3a94be63125d6da6556037d275f0cf0ac7c67d50760594332746347c37be3bf, 0x66870a4675781641494031640000aa4034030003ad1641640000aa41e5780007ca7d821e3e941c1494330000461155b469b34d0593536f95b334c5ac3377aa3555dd5dc34505900004611534d5f635d5b469b60534c5b357834864b6ca64f, 0x41a0000a737d74d0b065067e25d4396bf38837c6680c07ca66670a46766b2446b957822866d47b4030003af2442440000ab43a37c00025874d0b037c35165167e25d4396bf38866870a4335781641e21490c00d54a83e81b016400065e1b01b0, 0x35e2a13713773790a15ec6206442586f06f237d0a76d063d16465040367e35725d5ca43933d6bf76738842666807666670a66b4336b96706be6c339420a41c2141444123e80411b85713982d71640005ec36a21922b41a4ee20a20a0000ab41a, 0x35a68563d68134267f5fb6d03635da37c4380c007f3c022b00069b5e467474d0b05b46db73e3c03a10c067143b22b00037b0a66696bf3a943b28020a0000a605904669b5e467467567774d0b05b45b334c7666ef5b53375c50057aa5c45ad5bc, 0x22b67166b7c27ca7d83a16b937c3e973e2261941ab6e066d35246d64e0fd5da44e7bd1ab0000aa22622600037d37b22c22622841e22600069b5e467425d5c80a737d6402585d268e6de3345f732d67567774d0b05b422b6e05fe35268864e687, 0x64835225d5ec20a73e3883a16686716721ab00069b0461646f905968e3375bc3715c837d5c51ab6e575b65d6e035a1ab00069b0461646f905968e3375bc3715c80a737d3775ad5c537b6de3345f70a65e467474d0b05b425d20a388668672666, 0x6b843b2266b96702276be6c322b22c3943a50230230006623890230230000aa41622c0000ab41522b0003a167166b6643aa66732439e55806d22600069b0461646f905968e3375bc3715c86de3345f732d5ad5c537b5e46745b437d0a71ab651, 0x1ab5e00595bc37137764069b5c86de3345f70a65e46740b05b40830977d27c63d63d53d312622600038509709700016468e3371ab5e069b5e46740466f90595bc3713776402585ad37b3346de0a674d5b46db73b73e3483a93a163d280671342, 0x5e069b5e46740466f90595bc3713776402585d26de3345f732d5ad5c537b0a667567774d0b05b425d0236e05fe09235e35235a68862465163d6873426855fb68136367f6d05da22620a37c4380c07ca07f3c00230000461646f937b5fb68e337, 0x1ab6de3345f70466f937b32d5e00231155bc3715c83560c365a25d3776402580a667567774d0b05b46d067f6816856876885fe6db7d275f66501a0cf7c50ac7c67bc2f52ef7cb0c300016468e3371ab5e002365a65d37e02300016468e3371ab, 0x5b35f65fc37b32e0c364f5e134816400035637d36b6205ae36363a3663425ed0c300005904611569b16468e6de3346f93375f75ad5bc32d3713775c80233566d40c362061934232e5ae02300005916468e3375c535265135e62409269b5e4674, 0x64016468836836f1336875ed68573e3a16716726686731ab6346d073a67f68116400069b5e46742580465b40235f934c5b368e6db28305974d0b032e5e134880e65d64f5bc25d37b6f66037d52b00fd1010f84981ab0005b469b5d23405c834c, 0x6db0591155e467467567774d0b05fc5ea5f736f1333605ed6345cd73e6796d03353a125873a64f67125d3483496725ca5e00566683406f634f6736207d56252a01017bd39649420a0000235f928305904611569b5e46746756775b45c85d2340, 0xfd3c07ca2687d83b61943e94a80d60503916631996734601012270005b45ca5dd3400c30c300069b5e46746756775b467964322600016404669b5b40235f934c5b320a32e5e15cd34836064f5f637b20a00016404669b5b40235f934c5b368e, 0x5dd2271640005b40235f934c04616420a2260c35fc3685dd2270c300004669b5b434c5b305911532e36b0c322735637d5bd37936363a0c30005b434869b5e467425804634c5b368e73b6db02328305974d0b064b6590a437125d5bc6f67d5, 0x68834068768520a6d07286345ad5bc36f3677265e034834280e62035622700073a67f68120a00002328305904611569b5e46746756775b45f934c5b30c363061963737b6796d05f665c60367f4d03356816856876881643565cd37937561d0c3, 0x3da37e0005b405904669b34c5b368e32d5fc6f15ed73e3a16715e46740236756776f26d073a25d2585f76da6db28311574d0b05e15cd34837964f5bc3516f66807d508d5814293240005b434c69b5b368e32d5f75fc6da2835e46746756775d2, 0x3416203a50005b405904669b34c5b368e32d5fc6f15ed73e3a16716726686735e46740236756776f26d073a25d2585f76da6db28311574d0b032433564f3483495ca5e064e6f634f7d56176255810fd1027bd09c3d037e08d09f42537e0000aa, 0x3d308d09f4251570005b405904669b34c5b368e0c332d5fc6f15ed73e3a16716725e46740236756776f26d073a25d2585f76da6db28311574d0b072637e3566273a55bc6f66807d57e108d5817bd3967cd42546547609415713f3b5157000379, 0x68e0c30230591155e46746756772276f215767915700069b5e46742585b434c0465b30c368e32d5f75fc6da6db02328305911567567774d0b06f26f16d05ed73a25d15736832433564f3483495ca5e064e6f634f7d56176255810fd7bd09c3d0, 0xf12ef7bb50237e0002276746756776d067e46501a0cf7c50ac7c67bc2f52ef7cb3240006746756776d067e3967cd4652270000c302305904669b5e46746756775b434c5b368e1575dd5c834816464b6793717285bc15700004669b5b434c5b3, 0x327ca3880c04672412423a13901cc6be0493d65791e22d45331cc0000ab41d3d60003ad2422420006612412410006746756776d067e6796276203627082a12273247d537e0833aa0006746756776d067e67913a7c42081bf1d66227813bd7d1, 0xc07ca4253c007f2420005c969b5e467425d25874d0b05b46716bf2647673a242666b07f6703a87d56be32a0db39d53e06724100069b5e46746756776d067e6f06ef5b47663455c933d33f5ba5d63aa2a035664f0a84286726b843943b168668, 0x1f0006746756776793b91214673bc7c22370003ae3ad2af1cb0000ab4001310001321524610c50006693a96f65814222370b648d1040c513138e3a101f1cb66d38f01f0006746756776d067e6797d50fd7bd3d32640006ba09909900043b251, 0x74d0b05b40c31575b56e06055b337b0a47666ef6f06916096f23716796d05bc25867e6f633025d5ed1cc5ca77b33d5c934764f64e5e136a24167216866838867324209908d26407f01f0c53f114418f1a81b043d13134f1cb6252371297c63c9, 0x6324da0c30007251327ba4223e026501a1bf1a81b03e74767c90c30006de33d77b5c935834764f09900081869b5e467467567767967b6d201c67d67f6816856876882266897286f268b5c568d21201c00002328305904611569b5e4674675677, 0x1645f933072861726409c1570006747dd39601a1291290003ba42272512900001f02328305904611569b5e467474d0b05b46db02a0835f95b56055dd6e537b0a408d0a725d6095e06f67280995b36da32d35e5fc6250970c384c28e4610db7cd, 0x1f02305911569b5e467474d0b05b45c55ad5bc5e035e35a77b6246de6da7dd5f901a34073e80e3a13566714353783421e55ae1cc00069b5c816416400005901f53704681802328311569b5e467474d0b012909208f08d5c564b6595c80a425d, 0x63757e6d432e6355e13610a845b15700005901f53702328369b5e467474d0b05c55bc5e075b75f0a035a25d7d27c566580e7c601a0cf0ac6d47bc2f52ef7cb0a000004681801f0230595b40c31576f65c509235e77b6da5f91640a71cc0c3000, 0xc307f05901f53704681802328369b5e467467567774d0b034c5b31576da35e5c56f67286d073a25d3d015700004669b5b434c5b30a711508d0c30a207f05901f5378180232835e467467567774d0b00a06f61576d073a25d3d01570000a76d5, 0x7d526423709c6170c30000fd58182d09e42508e4221bf01a3be23700038509e09e0005b40c307f04681801f02328305969b5e467467567774d0b01575f960537b0a46090995b36da32d35e5fc5c50976f67282646d025d67e15700011508d5b4, 0x5d253781867567774d0b06f26da6d05b35c467e34c6f625d6052377d523700004605902328301c69b1645f96da5b36f015700005901f53704681802328369b5e467474d0b05b40c307f1575dd5c81640a80a15f96056595bc0a425d6f6330728, 0x81874d0b05b40c35ba5ca5d209235e0831572375f934c75b5b35f25ea25d73e3a16716726686732416f65bc3793715d66031e53350c30006747d53d03960f86d23d109724100001f69b5e467404605902328301c2580c35ba35e1575b45ca083, 0x3961333d21ab1ab0005b473e3a16716db04605902328301c01f53769b5e45bc7d234101a0a080e3483495e00a00000595bc5b46db69b5e467404602328301c25811535637d0a01cc4355d23790a000069b5e467404605902328301c25801f537, 0x69b5e467404605902328301c25853781874d0b05b434c6db75b5b35f25ea25d6da73e3a16716726686730a06f61291ab7d53d03403960f86d25d23d10940a00005b434c05901f53702328369b5e467474d0b035e75b5ea25d3d07d56d26376d4]
private def sub_c_0_3 : List Nat := [0x77367e25d4286726681ab2360c53f33ee19e0a00006746756776d067e0db7cd2277bc1cc2360006612361cc0006726683886693a91686b82b137d6f63a13902561ce6be4256b903204966b1296642e96673a41ab00003857c12900001f35e092, 0x2a07f4257255814611ab28e2a25c61ab00032437e1ab00034c60537b6090990990000c369b5e467404605902328301c25801f53781811567567774d0b05b409235e0a05f96056da37b5b377b5c46097666ef5ca6f67286e937135a3456d05d6, 0x6756775b437b0a41ab5f96db2366e567e3486d064f6d423600067425874d0b025d7d50fd3c07ca7d83e93b619423600004669b5b402301f5ba0995b38180595c56f60c35e467428301c25853767567774d0b06da3307286176d009c67e25d264, 0x7d558142503324172863757e6d46d55ed32e73e4293a167109900069b5e46747d53960db5813d06a67bd7cd7e14766322144fb46930c0eb53e24100069b5e467467567765c67e7286d02370000468180590a05c56f60c302328301c69b5e4674, 0xef0d57c60233c87c90e875a51e0230000d513a2081bf1d678162243402300004605902328301f01c0991641575f960535e1ab0a401f0000c369b5e467404605902328301c25801f53781874d0b05b40a05ba5c56f60995b32366056db23725d, 0x46c7ba7c277d1327bf0e86746756776d067e2650a050c76843c78e19e7d04a02d00a00002652512f530831f5390a00001241211a805918244209900065e1aa0590006746756776d067e13a7c42081bf1d67d10460006746756776d067e0c0, 0x2cf2de49f52352614417918f1e243c78e19e15716102a32478f1cc1583c207f5ba23839315a0a000069b5e45b43be3c07e13245632910315ba5ca3c408e16100069b5e47bf5b446746b02a2342953be4ad5ca7e116156315700051e4a617c0c3, 0xa00006746756776d067e3c801a0cf0ac7c57bc2f52ef7cb0a000069b5e46746756776d067e25d2580e80460a00460000a001a0cf0ac7c30a000069b5e46746756776d067e09912412175a0e87c925825d0231155b446c7bf13277d7c20a00c3, 0x6746756776d067e72e5810db6a67cd4fb30c5180d62c83967bd4762197cc2274da56000200146a0010006613ad3ae3af0010010006613ad3ae3af00200200069b5e46746756776d067e25d2580230460a00230000a013a7c41bf1d67ce479, 0x146746b02a2341562953c03914b204d00100069b5e43967bd6746756776d067e25d7cd4767be7cc13f0c326872e5810db6a64fb30c5180d678e4491942190fd5b400102a2341563be3c03917e10024694b20310503c40010003863ae035002, 0x6a86e86e76796d05f93dc33453765302303100069b5e46740b074d00102300069b5e46742586756775b46d067e25d0235810db72e0fd6a67bd3967cd7bc6324762654fb21413f7be7cc21978e30c44953e51819418f0eb7bb0d64ab0c3186268, 0x5fe3526f936037262f36903104d0000ea6195ee6373615c933a6a86e86745b46de6fa6ff3a16fc6fe6d83940af0b083a01f03126273e7695f26068102dc6302b00350462e50d56510310000384930460006d90350350002b457a03500033a01f, 0x35c36b37764c0c30000101076743037337252fd8230a00af0001077256748468380a00008096de5ea6da5b46a81076747687335817256e76ff3a16fc6fe70e6bc0197946d635d7ab8237445ae5bd20b5c82a73798275cc5d514a43f34a29f5f9, 0xc30001076e713b0716e47b76f66a88096da1180c36245bc0af76d67981e6332263796d26856f95cd6876d468968d68b07100011824c13b0716f66e48096de5ea6da7b70e41076e704d0af63f76d6792266d26d36373343603615bd5cd644641, 0x25717c00068e5dc5de3581790005c38433f716400043c13b13a13b0000cb8324b37e216100039784413b15700043c4627e213b0001075817252a135e8433978444621180006eb68e1075817256a85b40048197782315ab2a135e843397844462, 0x5d15d323634120b00037a6936952275f735060937535161f23600036269722700068e5b35b65cc5bc35b3435de20b0006d956e1cc00068e5aa5b55b334c74e2997035f417c35d1aa5bc5ad5cb3411ab0005b433a3465df34935b5f31aa0006fd, 0x6747337685810718483b02311186bb72513b7c515768e70e8302084614641641792935aa83b5b55b382774e29420e7035c95f317c33e2425cb24c0003583495df24200069174e2410006eb20b6917781aa23700068e7916905b65b334b20b33b, 0x24c0ac70b3f72572b02e932a24c00068e5ab6905d15d323632a00079d2b05d337a61e2d02d45ed3312e90007265fb6063382d400034133b5d32d00006d86ff39d70e2fe28f56c4e52af1e02b00007015932af0006d635d4112570000100e4107, 0x13b7c515768e6d83941641791ab2938341cc3585c923717c70370770424c5b828f56c4882e37c863f64437a24c0000100716eb2311181075816747337680e47251578481641791ab2938341cc23717c70324168e3585c96bb13b7c54641fa79d, 0x7b0575b68400af84181e6832b00000100716eb68e0e41076743037687335817256e76d86ff39d2311186bb15716124c6bd3396e377802a5b63b00578400af84181e68324c0003850570570000100718482311186bb1077255816747337680e4, 0x7255817680e46bb7331571612b084816417913b24c68e6ff3a16d83946fc5aa5b55b33f734c2993065f435611e5e25cd70f3583dd5c956933e1de4e92e90000106bb0716eb68e0e41076743037687335817256e76d86ff39d6bd6e377802a3b0, 0x4b61de0005b55f06a96ae6ad16400001024c07168e0e41076747687335817256d83946fc1181576bb16113b7c52b08481641792e979d2935ae8344642a211e1cc20870f3585c91de3dd28f5cd5b83561610005694e51de1de000071118107674, 0x7687335816d83940e407168e6eb0c31615b95ab79669174e7904b17037913b017c02607b5d76e93dd84b2c52e34b80710000710c368e0e41076747687335816d86ff39d1610262303b07696d14b15ac84e16403f1de1a443c4b38441610006d9, 0x6ff6d82581c652c4a146335d2c62ac73161f2c50001076742fd0bc7c824c2b00000c782b51d24c0007f910758172543c3bb13a2c66bb1de0005ab0711076747687335816eb7906917914b10e43b01610006d703c0e400038703c03c000107674, 0x16180a3b04b16d86ff39d6d15ab5c40c75f15520c70001076746e75b91618098142fd6ff3a12553a972a7107695c473376858180a3b04b185a6d839d6d17253947f92701de0c782b2b02c524c7802e17a455482c2c60c70005b9107581725674, 0x5817256d86ff39d6d14b102a85a5fe46157374d6fa15c6d34a20f40d00000711076747687335817256ff3a16fc5b95ab16180a3b04b185a0c72563a97032557076a85b47045c17662c33f446110a43c74d0d06284a10c7000107674733768581, 0x5b46ff3a111573e83a85b5ad35d6d68512e900001033a5b46de68e1075817256746ff3a15f933407925243001f25d74d6534611de24c83a0ef60252032e8342bc2952c50005dd5e12b12bc0003b63c07d824c0003892bc1de000107674768733, 0xc76da6de5ea33a5b46d83942b70d05813b02c568e6f67b76a86ff39d2e937e5aa5b82fe28f5852952935dd37e0006fc6fe6d839470e32a83d62843c3d21587150d737848737e13e37e0006c544837e00072e77d4623780006d683c5c532a000, 0x6d83940c768e33a6de6da5b45ea2b70d03b07b737e4611fa8234dd67937c63732e0c70006e42bc2b20371076e776d67901b2266d263725133407936037c5cd24837c0006fd2482480003af24824800070237c37c000010107674733768303071, 0x6791dc3a40006335ad5c83432935883930005b42952bc38f0001076747335817256e746182337c6796fa6d337e0001077256e767475582376d6796d26d36377633605730d064437c0005b45d63400d00000100711076743037687335817256e7, 0x3892b46b737f38114b68e1f233a69b0915c202d09362332d6155b85e467467567716a3842493a124b05305504439439d3ab39807039a1ce3a82fb4db0e34620c93a45762dd1da6374680f70700003ae3af3ad6613896622a82a92a36364e5569, 0x3ad2b43896b766f33a69b0915c202d09362368e32d5e467467567737f16a38424b38114b3a73a20733ac3a80530550440702fb3943982875762b72dd1da6376792d90d14680e359b4e13160700003ad0aa3af6613863ae0ab6ba38538703866f, 0x2d5aa09368e32d6155b85e467467567737f16a3842493813990733ac0530443900552872a82a92a302f15d6364e56791f44e41542973f902f0006ba0383873852b43990733ac0533940554f45761da0550000ab0aa3af3863ae0383856ba387, 0x69b0915c202d5b468e32d0935ec0876236155b85e467467567737f16a38424938107039902f0731bb1d01e93ac4f40530442872a82a92a35246365690b56790d31dc46902f0000ab3862b46ba0383873ae3853ad6623af6610aa33a69b0915c2, 0x2c55880445c80555ef32a3d262883d29f83a5ad5ae35d04400028f2fe5850550000105ab68e1075817256741fa3ba6f65ea6a870e22882739335520d1157bf02f62883d0440000ab0aa3866ba0382b43853873ae3af3ad66165f6b738966233a, 0x6e40e479079104400010716b72567404e82377b63f04e0001070c716b6747335817255b40446de76677b46163f8230440000105b46a81070c716b0716743037687335817256d86ff39d3946fc5ab5ea68e7176da0d92c237e38f4dd1fa3ba6f6, 0x6de7176da5ea2c237e0440000100444b11070c716b6743037335817256e733a5b95ab04e6914616eb29080a8142fd0705854dc0281c614478b3bd0c20d651f0870001075817257807c84630700000c707110767473358172504433a5ab04e3ba, 0x36043024c5bd6441157c635d0d049785d0b50006de68e5b41076747687335817256e774d7550873b07b782376d67901b2262513340794300910004b102a5730870000711076747335817256d86ff39d3940c716b0446d10875b481802a46104e, 0x4d0000100448396da6de5ea7db0716d83942b709168e2311076743037687335817253b07b76f60b52fd04d8467801c614478d7bf6280cf0ac51d04d00004423180f62404d04d00068e6f66da6de1076e701976d67901b2266d2637251334079, 0x77e18f0c700070c5570b50000442311075816746d86ff39d3a13946fc6a85b404d5b95ab8095c177b83500484210a2568595d62fd35d2a07033dd6242af7070ac0607043ca0d904d0005b40440716d83946de6da5ea7db2b704d4b108781180d, 0x71033a5ab2315b910a7690261076743037687335816d86ff39d3a139477b83577834c2cb2fd6eb2565c435d85c2716215c114f3b084f6d14a143c5f125d2587c52b00b50c90830b50000103b314919e3bd0c70c900072577d1326748617e9440, 0x4404d2303a972a71033a5ab2315b910a7690261076747687335817256e76ff3a16fc6fe6d839470e8142565c435d85c2716215c16bd14f6ab6e33b084f4b179343c5f17c57f92b011f47171620814a40874f7510b500001004404d2303a972a, 0xd31de2e56510e30006d90d30d30002b45750d300066128a0b50001076747687335817256e73b03ba16b74d75582367901b1862511de4a304e00002584204d00010767473358172504404d33a0265ab0b56eb16169104e4b13ba0440000100b5, 0x84881868369184e5b75ac23081e6931643a976969502a03f7200e35f76033706d36d00f40f715467f6810e30000106516532be14b3322805b652e76215400033237b5e565667468167567f67767c67a14b0003892b50f70006d83943506050b5, 0x39d3a16fc6fe39470b70e0f40f752e25d74d25800182723014a3a971625664670f75170d1617625ae2a23113243971bf13c2087c47ce7c379343447900100070e5ad85520e16100084c7361540000106eb2310440711076e76d86ff39d6d14b1, 0x6747335817256fc6fe70b7668352fd0012a135e7b939784454459c3bb1bb5bd58e0603dd2af00100003848e1bb0005b37665aa2316bb15423076900116a6d300100032f2882b857316a0000105b32318357661071de2515aa5817256746d86ff, 0x2a2995b45ae3361d01dc0002836566533511d00006d86ff39d07104d04e6d15b35aa0e34b12311071de0015b42307691d02995ae76533660560934e0010005b416a5f833628c0d31d00006d86ff39d07104d04e6d15b35aa0e34b1231044107, 0x6747335817253a15aa5b300175580d8275001612563a970325570715470435e8585ec3300010006d86ff39d07104d04e6d15b35aa0e34b12310443a10016511dc1f45b40051542562a135e7037b985700100023033628c7690d32be1f4000651, 0x2f02b81335641630006611630e30000440716d86ff39d04d04e6d14b10e30016a868323076916103f1f402a0010000102307691076e71f416a6516d36816d067f1f40006bd6a86e335e7f316100007104d04e0e34b16d86ff39d6d1231044107, 0x34f0d35eb02a1f40000716e404e4b16d86ff39d6d13a12557690441076747687335817256e768316181e02a46174d8231636513362be6056560d32ae1630000106836ff3a12557691076e76d839d2511de6812f55304a367f0e36d06d26d36f4, 0x2511de2800f40f752e74d72c46102a2873365f96054b032f35e5eb16300085376535e5f52870000716e404e4b16d86ff39d6d13a12557690446d26d36f432f2b81335ec5f908757335e3362998532800006513362be5f960528365632f6532ae, 0x7b98441630001635b46a80010440711076747335816d86ff39d6d14b102a5aa1f42a135e4837b98441f40006ff3a11547ac2c32567047037071f40000010440711076747335817256d86ff39d3a12556e43a976904e2566d14b11635aa5b31f4, 0x3417b84845ad2947f91f448b1fa7c54972800002b44eb1f400038603a03a0000010711075817256741630cb1f46e404e4b185a1630005b402a76604e7df6f61f40000010440711075816fc6fe1635b41f404e6f67df7ac34c7661132a135e487, 0x5840620005eb5b468e69016469169334b5ab6955f428a5f735035160929700037069728a0004b185a2870000100710e41636eb0010441076747687335817256ff3a16fc6fe84877117900335e20b23703a6bb6913065cb71033e6475c95d15d4, 0x3e27e22a80002427f95cb5bc3412420001076745817250cb6eb6d86ff39d84e5ac6916bb20b5b66930572972ce6952345b772029f2a21595ee32c25061407537042e2a300038607507500077f0621bf13c3e229f00070606206200066b7f9062, 0x7250cb7665b603a7692347680441636c66d839471570f2a37552c83037336ff39d6bb2a85bb7712b034034105784663f5d45cc7801c61442233492b578b1f42952d900070c5a82b50007063012b00006bb5b66d86ff39d24220b49705762829f, 0x14478d30100069435e2fb00001010767476804400116328707104e0e403a6c67696d839471570f2a35817250cb7553037336ff39d7662d92a135e81a5bb77163f7972b00572c479c84677f1c614478d2d900001007100128704e0e4107674581, 0x23729379d3065cb79b7101f433e6472085d15d43787b87c548b1ab0000102d910767476804400116328707104e0e403a6c67696d839471570f2a37556eb3037335817256e76ff39d2a12fb35e6925bb7717972b005773879c84681e77f7801c6, 0x7e20e41636eb7785b639471570f7332a824284784a1572a300016300107128704e0e41ab6a80031ab00001007100128704e0e41076745817250cb1630447686ff3a16fc6fe6d839403a6c676971570f2a32d93016bb6e36bd0067711791ab20b, 0x6d86ff39d0576bd0e41ab1636eb0010441076747685817253a16bb6e37782625b676a77f2a22a35bb2d92b03415875d42ad1ab00061f6203402d90000446bb0016d86ff39d2800571075817256747681ab0716a803a7693a16bd6e326276a77f, 0x23622735b34b34a5f75e235060564f3332a30000106d83940712806a803a71570f6ff39d0570e41636eb0010441076743037335817251ab2a12fb35e6925bb5b67972b034179c5d477f37a3971bf13c83063f7938461ab0000712806a803a769, 0x29d4dd2360001636eb1ab6910445ac6936957200710e42802a33655b66bd84e6e36a803a7696d86ff39d05700110767473358172537a23622763f34b5fc6348230740f446142e2342270003850740740005ac6eb6916936955b684e5bc5d45cc, 0x24e82342e4612341ab0001636eb1ab6910445ac6936957202806bd84e6e36bb6d83940716a803a71570f7696ff39d0570e40011076e72275c923663f6793646d32270000100441076743037687335817252fd8234618462347801c614429f78b, 0x6747335817256e76d86ff39d2806bd0571ab6d14b168384e81e6e382302a4611ab0000712806a803a7696d86ff39d0576bd0e41636eb0010441076747335817251ab84e5ac6916e36936957202275cb6cf5c95df69a35b36d6985bc617739075, 0x2a1076747687335817252874610d374d0e31cb4a36512510e30000100440711076747687335817256e76d86ff39d0011631ab04e6d14b184868384e6bd81e6bb6e32fd02a46182f1fa78315713b6287c50ac4717c80bc51d001000163001107, 0x6d839432d7db2b737c7593978447bf16300000133a5b46de68f68e0440716d83944b102a6e069335e6956f87205f72bd3340e323128b80f0d333080d5ff0e30006d86ff39d6d14b10016de6e004468f6936956f85f73346050713942bd33a5b4, 0x6fe6d83942bd34f28b6510391ab22711573e01f85b5ad04643c79c7c61ab0001076ff3a142e0f424f63457e22700028b6d83942bd68e32d7db2b70351ab00007603902403503900004400168e0710e304e6f633a23180f35e2a17b7107674733, 0x23183980f2a12fb35e6931632e903932d7db2b77590913978447bf0390006de68e6d83945f72272bd33428b0390390000710e304e0016de0441076747687331635f73341ab1630006de68f68e6f633a23180f2fb6938395b41075816ff3a16fc, 0x3f75c21630000106285b46a81ab0ac77f09113a2083e24dd6d62955aa5dd2932360006d86ff39d6bb6bc79c32a0913e21711ab00013b43c79c7e217309116300070158409100000168e0710e304e6f66de68f33a0441076747687335816d8394, 0x33a5b46de6ff3a170b16311574d73e01f2342e983a5ad6065fa3a918425772679c4be39720d13a4a420d0006fd27820d00070518418400001033a68e6fc6fe6d839470e1637172c280f38f2a15884dd2361fa46c48720d1630006a81632362a1, 0x73e2e95ad71735d2c25ae2780000016de20d5f733468e0710e304e7b733a10772567474d82322776d07622624e00001003900168e0710e304e6f67b733a0441076743037687335817256e732d2c520d82637e82332e67963720d0006d83942b7, 0x15935e6bb20877f07100070c54204e0005b46a85aa5b80552952935dd04400001010767472558173376830307104400168e33a6de0e304e7b76f603920d5f733424e46116383a2786e060935e33580f03900083a33a1155b468e6ff3a16d8394, 0x63020d0007e10621630006fc6fe6d839470e83d62846c3d24973b47150d762413e71613e0000106e46f65b47667df7b77a867411525d01f23483a04e2954dd1e251872e2786e00716da5f933407965324c0ef0e304e0000c00d55200e3000010, 0x2780006a86ff6d883d32a5245ef5b875363324e0005b47665ea7df6a87687336d86ff39d13e7e132a1636215ef5b877f63328f2fe8291bf13a4dc58779373920d13e00033a69b32d20d20d0006e05b43405d285932e61935d5aa615327377354, 0x58755d1e01630004973b479c7e21730911d80000105b47666743037687330396d86ff39d13e72e24e6282782803b43be6bb6bc1581721d813e0000163964972800005b47665ea7df6a86d86ff39d3a170e32a6215ef5b81bf63305502f38f59d, 0x4404e1fa8234dd63f0192952918305dd5071301f74e504e0000106e47b76f66d86ff39d7a867430304432a76873303904e13e1631d83e27e21ab23628004e0006a86747687336d86ff39d70e6281d87e132a1636235aa5b81bf28f2fe3784dc, 0x7a86743037687336e703974d1fa7558234dd01976d67983013e7e11633b43e262813e0006e46a87e215880a6da5c26de63729e5ea2bc32e1630006ff6d877f4db72e39678e5225663b463375313e0000106e45b47b77a86743036e76d86ff39d, 0x7e132a4650440440000106f67b76e47a86743037687336e703904e13e46172e1630192361e21ca51804e0004da1d82360002fd3031ab5021d80007801c65171ab00072e6a86ff6d82803967e132a4653971bf52416300001004e6e46a86f67b7, 0x3971bf20813a5666222c803f4dd51876916324724e0003ae24724700070c5a01630006747336e74654e47d313201955013e0006ff6d874d75552204e0000106f67b76e47a86743037687336e70396d86ff39d04e77d1323db5500197d325e497, 0x5aa4b15b46f680b6de2786da8115ea63780d6fa76308727800068f6de6936e06d32a16955c56f87207ab5f76f236c33468d64b2780000100396746a86d86ff39d6d104e5b402a3036e713e39724e5660192c82c42fd59e24e0000105b402a674, 0x7a86747336e76e47b75b404402a24e77d72e46182301927883077f0440000106e45b404402a6d86ff39d6d16a87b77a867430303904e24e2785501322361e21ca51824e0007a86e76796d276d6d86ff39d6d16e46a881e68568768968b6d3, 0x3b40608007537905bb5c379707b2870000447a86747336e76d86ff39d6fc6fe77d72e0e448427805782301983077f2870006eb68e77184d23720b5cb69133e3415d42780007a86747550446e76d86ff39d6d14b184868382205781e77d82324e, 0x2fe2b05c95b929d24e00063f37a2ac64455d2e12e36c62b000068e7a86fc6a807b65b7386830743b53e377b3406330bb2a27e25bb7f93fd2a300024e7a867475504468e7687336e70396d86ff39d28782238a56616b1323978234db0197d378e, 0x7f92c53d17bd6d263435f1aa0005f38502a305e6646c30405682c50006ba0400400004da2872a300074d75551528700001028724e7a86747551fa74d04468e3037687336e70396d86ff39d39482238a16b1328234dd63f76d67981e6d22a3522, 0x7a86747336e76d86ff39d6fc6fe24e77d72e0e44842c505782363f76d81e6832fe33b5d45872ac24e00068e77127884d4841aa2c50007a86bb39668e69001658172e0db67400379102620b6916927781aa6955eb5cb07528a33e5d15d43415f3, 0x1ca5183010007a872e0db0446747686e76d86ff39d01981e08c6838485aa28006078f2e93010004db55c1d62e90006e767901b6d201972e0db6747686d86ff39d3946d12fe2802c52b064133b35f3275ed08c08c0000160fd24c2c500004468e, 0x6d94bb37c0007051b81b80006611661660001ca1e21494a032a00068e49d2c431632437a2ac84b3240000102c45c95b97e21a04835a484415f5693240007051a01a000043c4a962831600001024e7a86743037330394610db72e3012361e2, 0x39300068e6d83943935c95b92d17e25662d100068e6d86ff39d39437a2ac84b2e171570f37f5c11721584e25663973930007e217313c4e237f00001032a68e6ff6d84a05291664e31cc2ac5c95b91a01b835843c37e84437e00084337c7e237e, 0x3a70c70c700084b3a77c83a70006d93a73a700056d4637803a70006d86ff39d70b15817213a4e24190673a400035d6de6eb6913465c977879033f3995f435e3a200035d35b5b96e93795ee5f436336035a39363b37337560839900062a64c34d, 0x3a40c73a80160db39635e5f429955b7684b13b40c700064484b7c878035d5cb35b7f96d86ff39d6fc6fe70b0c73963a84194690670a11303aa3ab0f13a800003849b3ab0007013aa3aa0000385963aa00070e8292131bf4e96223a800084b7c8, 0x7785b40267f970b6440c703229015f2ac7e33ff61f13a35a3a41c67807833ab4e40c70007253a83ab00013277d49f3a80002ad2ac03263c4193563a400064435d6eb6915cb3466de79035b5df07b5dc5d365a7a86747785b40267f984b7802c4, 0x1a348571611f3c800070b03229015f3a47e33ff82919f5665a43b900035d6de6eb6915cb3465c97907f96fc6fe70b70e3a703229015f7e33ff1a38317168286463a44e470f1f63ab00035d6eb6915cb3466de79035b5df07b5dc5d35c97a8674, 0x1a37e33b90005b95ab6eb69133e5d75ae6e93ab00035d6eb6915cb3466de79035b65a5c97f97786e76746d86ff39d70b70e6bb01935e35a3993ab72513249232a3b984b7c84893c87ea62811982b62246a8281304194e20671190006fc6fe158, 0x41122c57f8297c20db8313d60006c23d03d00000aa3fb3d00007e385118f3ca0003860780780005ab6eb7785f47907913ab3396e87f969170b70e64670f3c87102132014113c80006467f96ff3a111f0c63ca3a95812707433c80000a135d1b1, 0x3a926f2764323d600009c11f1273d73da0000ab3d73d70006fc6fe7925ab7907f95b96eb69133e79135d3ab3395d37785cb3463993b97160a15f46083526566446e86746d86ff39d70b33b0885f63c80260e40783ca15817219d3d0784768155, 0x753da71011f0c63d73a97c926327042a3930007f970b70e2132014113da0005b95ab6eb69133e5cb79035b34679239377835d5f435a3ab7915ee3313395d33997f96ff3a16fc6fe60835237363b3b97166463d65fa60034d62c09c3da71072a, 0x6d836107563b42a33b0bb5223d17543d700035d1a33b985163b1973615fd3d60006d25ab7905b96eb69133e5cb77879235d5f435a3ab7915ee3313463395d339935b7f96ff3a16fc6fe3933d63385fa64d08837363b3b933b7165fd6463c870f, 0x5d339935b7f96fc6fe0883d67166463d770f7103da3d60005ab6eb6910883937905b933e5cb77879235d5f435a5ee7913ab3395d335b7f96ff3a16d83943c811f0c60260e43a976917c2632703d75fd33b63b2ac2e184b3d70006e86746ff6fc, 0x39336863c2ac6ff3a16d83946463c870f0260e43da84b7102e10c67693c800079235d3ab5ab7907915ee3316eb7785f43933d63d75fa60034d37062c3930003533526073d70003935ab7905b96eb69133e5cb77879235d5f435a3467913ab339, 0x6eb69133e5cb35b3467785f435a3395d33995dc5ee39336863c05637364c3386446e86747f96fc6fe3c87161a38513ca78409f20709f00070b70e41122c2072070005b95ab7906eb69133e5cb77879235d5f435a3467913ab3395d33995dc5ee, 0x3466de79035b5df07b5d35dc3a20c71190166bb35a35e35d5bd5c96fc6fe6d83945ee39309f3310fc13336808820763c0563d75fa60029007837328307536184b0fd2e13c871509f0000ab3d93c80000384912070005ab79079179235d3ab5b9, 0x39d70b70e35d3a26440c76bb11935a5810db09f2993d603215f7e33ff17257f55c2fd8281ab3a409f0006eb6915cb3467a86747785b40266de84b7802c455b7682fd30374e4dc3ca13225d49d3d60007025413ca0007a86eb7785b40266915cb, 0x5aa84878f2801190000107a830113277d0446eb68e6743037687330396d86ff39d2fd4925500570db32425d37e2c82d143c4b38618446245c15ab79609f0c70006eb6915cb3466de79035b5df07b5dc5d365a5c97a86747785b40267f96d86ff, 0x6460c670f7691c375124470d6083041c30006fd2442440006c54523240006eb68e5b36047782d10003856610340340006e70196747680390db08c28013e5aa78f08c0000397a830177d1326e701925e81e24e04467476873386143c46508c683, 0x7a824e30177d0c70391326e701925e04484808c67901b11919c19e7c26d36d26eb68e6747687334830cf7c65668434673b62c80340024a025d2d11c35ab1a44c13585c937a36164477736008c0006d86ff39d3a139470b70e778691306324710, 0x4926eb7a86746d86ff39d5c15ab79617209f62425e19e0cf4e256615f5a41190007e21585c10c70007a830113277d24e04468e6e70396d86ff39d0c701981e25e11908c6a805773813e77b7e208c0000c711904468e08c7e21585c108c000010, 0x77d72e4611190000446eb68e7a86747687330396d86ff39d30177d13208c63f2fd5500570db11943c6288616226bb84475c5ab79662409f08c00001068e7a86746ff6d80c74836281198445668435242c417956919f15f5a411900001068e0c7, 0x447a86747687330396d86ff39d24e08c76d13e1c305708c0000100db16b11976d6eb68e6745d35b85d15c87961c30c719f4838445662c45a45691601c300016b0db46143c6288446221c30000106747331193035501322361e21ca51813e000, 0x79135e17943f5b66bb23714a13b5cb8277c56ec2935d448b7b82d10007a80db6d86ff39d05716b6eb68e6745d35b85d15c86ec5b32932440e42785b624e00001032a4924e31601c319f43c3166282584aa2440000105a449d25d2584ab1c3000, 0x5b35aa5b57902417033242906ec24409f84b1305377c825e5a24e22410000102996eb77868e7906ff3a15c95b934629435e5f41cc35d2c85f349d26332400028f2934e33010000107a80db6d86ff39d05716b6eb68e6fc6fe70e77d0e4771278, 0x6ff39d05716b08c04468e6743037687330392fd24e2d132a4922415dc24428f4e32945ab29d1798433978444e243c1712410005de68e5dc5b35b53462440000100397a816b49232a67473376830304408c2fd24e0db6d86ff39d0576eb68e301, 0x3a40000aa3f93a400028a3616955b937e00076d28f6d363f68e5ab17935e29320b30137a3617396ea3aa3240006d276d5c964135833b3797395923275ed3774377733010006d376d63f5bb5c337a36425764157e33b5ed24e0000107a80db6d8, 0x36f35f5cc3a43241eb1408271400000aa4143240000107a86e76796d36d276d63f04484808c6eb68e6743037686d86ff39d3a139470b79d28f2fe24e3247786913066925b471007537e63457e36f35f3643a464184b1ac2e16471ac0006c23a4, 0x570db14074d1fa38a3db3160e477127879184d5b685b1792376913065aa2931f41400000446d86ff39d0578487a80db16b08c6eb68e6747687336e703970b70e24163f01976d6792d16d26d325e1ac8185b35b524407579069229937e6346ea, 0x8441ac3be5500601324db2d100001014008c0447a86743031fa1f40e42417711f400068e7a877d0e44dd7912931792410000107a86741fa14008c04468e30303938a1324dd8491f400001008c0446eb68e7a86747687330396d86ff39d3a116b, 0x1ac77d72e0e42417910711795b82930550550001f41407a86e76740393241325500191ac25e1ac00001014008c04468e7a86743038494dd55e1e23240001f408c79d6d86ff39d6d114004468e7a86747687330397905c37715ab0e4159843397, 0x4468e6eb6bd6ab7785b682e76d77d82372e2fd5ab79d6d86ff39d6d176803970b1ca7fd1c64dc2910715ac5bb79779c1ac20807100079c25777f61b2a11ac00068e84d07161b07100001008c79d6d86ff39d6d114004468e7a86743037682d1, 0x715501328411d855e1e20550000107a867414008c05507b04468e6eb6bd6ab7785b682e76d2fd5ab69c69f3037330396ff6d877d72e8230715024dd7801c61442952937fd63881a6bb6a178d26a46c5318440710000107a867414008c05507b, 0x6237e8536340781eb4121ac0000100397a867430314007105504468e7687336e71d84dd01981e7d36838485b35aa24404e7901304972e98001ac0000101e21ca51807100001014008c0446eb68e7a86743030390556bd07b6ab7785b682e76d, 0x6282570006eb68e79077884d6e32410006eb68e5b35aa77127877829984d5ad5f435d1f400004405581814008c6eb68e7a86747687336e703970e1ac13255038a63f01967981e7d36d301b6830757c28485b35aa5b549779077869229978f092]
private def sub_c_0_4 : List Nat := [0x5b629f5ac5bb79734179c5875d42ad2a877f2a12a26e32d90440000103972081bf13a5027932a800068e1f46bd2415ab6eb7a86ff3a184d6bb6e302a23429f2a87e22a269331669565b72025778f7f95e980c07432c3e361827629f0004973e2, 0x1ac00035168e36c3575de5c935637464f1ac0002b458314000071d0ed0ed00071d30008c0007f10673e00260440550000100396d83947a86746e773376830304468e08c1400558181ac77d72e0e403a76971570f1f46bd68381e2fd8232415ab, 0x66666802166a3701ad29f29f0000ab3fc29f00066466766666838866939e81c0580260d868e5bb5ac7705ab2a11404860ac1ac79407b79705800079462468e5ac7706275bb6bc6d26106116d33703643655f734f3511ac63b64e3673595dc, 0x3c54d27e663f76d29c81d77c2188200bd78e53453905576e38b14c08c0680ed3e04780580ed00066e05805800066666802166a68e6906d26d381c07505884d35e0921a507b5b95ab69133e5cb5d334635a5dc29f57e6376d463436063c361058, 0x59b55063f2d16d86ff3943a127c8120be30000076d63f66038b1b36c66447392e06413940be2d10008028215982c80002184ab0bd29f0000bc0bd0bd0000102c829c0000100d626a00001026a1a50006747d37ee26b25e38a6e72752e62f72f9, 0x6e76747ee7d326b0ed1a54a026a29c2e629f17a2c853e0bd30078e5a243c63f76d6797686d26d351532438b1b36447393601936415fb3612593755f70ed00039525925900076d63f6ff3a127c81236119136025c5f75fb37532400017a598, 0x3d77f11906835aa0603b17b768e6eb5b55b319169279064137e35f6343d900063f38b1b31925b48177755cb3e10513d70003a30510510006ba05105100071b19219200019e3248613d600013267430026b7a632400001019430000001019e19e, 0x15f3943a127c81236136025c0be5ee5fb3d93752a05f711552433d7383da0000ac0cf5633d900001032a32a0004a04ab26a0bd44232400077d7251320ed6e76740ac3244a03d926a29f29f0000ac78e4a029c2e64b318f63f76d67981e6d26d3, 0x7ef3e900017a76d2d16d870e15f3943e76411e04e21587e21155b933a3e800063f8120be3e70004a029c2e601a52110c32417a25863f76d67981e6d26d33da38b0c41b37762d16443d936015b5ee33c68343d3d73da00076d63f01a17a6d86ff, 0x63d3571f10a35ba43d4453c47750823f42eb00001067474d0b025d2587d53f40004e246a29d3f30003a32eb2eb0003e87c817a7f104c3c43ee15f3f17fb5d10573ee00068e33a7b76a81154225c808d3f10003c44e246a7e202b42b3ee000010, 0x2eb33a6a852543d15a2324e256677616228e5d62eb00071b15a15a00072577d13232a25e0ed29f3d63244a026a01a86167429c2e65216e73da5233e84923ee76c6606c60d96cb71a71971e0c47c83e910c17a5c95b92eb2ec3f377616263c17e, 0x2fc2fc00071d06d06d00071805a05a00038705a05a0000c439b66052117a33a6a852543d15a2324e256677616228e5d63ee0006746e777d7251320ed3d68613da25e29f3244a029c2e601a5215233e83e949210c17a26a32a3ee66039b0c4390, 0x3f43e17fb05203363b3570836e33f90006d70520520003870520520005b93f768e7303f70007025533f70005233245213e87c849217a4a026a32a6603906c63ee5c95b95d42ec3f305a7761623e163c17e06d2fc3f72ec0006e155a3f7000718, 0x3c47760325d204f0002eb6d866076c71971a71e6c61e30d96cb2eb0006746e777d7251320ed3d68613da25e29f3244a029c2e601a5215233e83e949210c17a2eb2ec3f77e24e215f3f968e33a7b76a85d23e10333f12eb0005c95d45d107b6bd, 0x77d1327253d64a02e601a6746e70ed8613da52325e29f32429c5213e87c83e949210c17a26a32a2eb3946d866076c71971a71e7246c61e31816cb04f5c95b93f311e1625112eb0006d839b66032417a4a026a32a33a3ee6a85254ac15a04f4e2, 0x76c4926744a029c52132417a38a04f1e36cb0f60d97217242ec2332616916eb3f75112ad1b533f4e25f515a1a65f461e33d04f0007221b51b500076f38e76c12015b11e4ef4de80a3f13f43f700071805f3f100038705f05f0006c74b52ec000, 0x1133f405d7f05f93363376074000007234b73fc00039039b3a93f12603b04b40253fb00071a71971e7252903f72327755b33f41f10274273f90005b46a82917665d25b328f3f70006e15562e20003a32e21b500076f38e6606c671a71971e38b, 0x2eb04f3940d96cb4923903ee2e31b538b17a7212e215b4e27763f90075bb5cb7460515ba3e17752e200015b0c46744a029c26a38a4de5663fb57235d1a71153fc4007755ab3f43e105d00765843d4450820070000c4007161082445007000261, 0x1812603f43e10515cb3fb1f15bd15b4e23f94de00782140000700066e5584000000c443d4450823fb00039b3a90c405a7753fc6a826043d26000076c6606c677d72513225e3d629f4a02e667410c01a86132429c5216e70ed3da5233e83e97c8, 0x3e84927c82eb0076d86ff7f11604e246a1587e211552433a0573e174302b0070002eb77d1327253d64a02e601a6746e70ed8613da52325e29f32429c5213e87c83e949210c17a26a38a66076c71971a71e6c604f3943901b52e30d93ee6cb2e2, 0x6a833a04f1587e25b95ab2e274b10a2fa33951144733f14a50b66d4776d12eb0005232607c82e20007e25b974316002b46a26000017a4654e21600277fb04f00077d7251323d632417a4a02e667429c26a29f0ed25e32a6e701a8615213da523, 0x77d7251323d632417a4a02e667429c29f0ed25e49218f7a64b32eb7b705768e0c74e215f1605d12eb0006744a029c32418f49d2584b349226a38a3f43e10522eb3da33a5b411502a1584652eb0000c704f3da0004926fc6fe7f170b70e17a32a, 0x1581155aa49d1902eb0006d36d276d63f8166447393606415cc6373617286345bb5cb32b08f0c73b13e90006d36d276d63f7f17b705768e6eb0c74b31905b35b519179069264137e35f6343e80006d839470e4e25631e03e76413da0007f1007, 0xc438b77d7251323d632417a4a02e667429c29f0ed6e763f76d67981e2d13d71b37766d25637a64b364415b3605ee33c43d6833d700000777d7251323d632417a4a02e667429c29f0ed25e6e72eb76d67915f3da3e83e10523e933a6a87e13b1, 0x29c3243d718f49d7a62eb0c426a0ed3e943d6f57753f43e13fb3e900077d1326747253d64a029c3243d718f49d2eb2e629f0ed25e38a6a86bd7756e33f405d3e82ef2da5a13e90000102da2da0006a871a71971e6d26d31e82f15093e80002eb, 0x3d677d7251320ed25e67438a29f4a032429c2e617a0072eb66076c71971a71e6c63d749218f7a649d4b32583e915a4e24657761622333ee6a833a7752ec3eb0d90276cb4271f10070000c443d02928f3b05d27753ee00077d1326747253d64a0, 0x67438a49d4a904078e29f7e83e82ef7ba5092eb0006a833a6bd38b6e374684e7f329f0003a30400400006a871a71971e0072f977d7251320ed67438a6e77681f167901b6d26d37c22f51e82f150c1e800013272567418f7a20bd7c83a81f1000, 0x3a938b1a56743c577d7250ed7a649d4a943d3fb29c04003e78e0290863b339005a7752822eb5ad5b46f51a605d15a7b403e0007234c22eb00038503e03e0000071a56743c577d7251320ed6a80b37751e83b02eb1e80006a877572577d13225e, 0x67438a6e703e7681f163f76d6796d328233a7758173b36eb0825b35b579069208437e5cb63436457e03e0006d25b481d19202a07f6f244257e6376d40bd6343605cd4aa3e032e1a680b28200013a78e4de1a60000c40072f93d61321e844539b, 0x7681f163f76d6796d26d32825b481d1928036f244257e6376d40bd6343605cd4aa36164432e1a60a276b80b28200067976d63f0c444533a7758173b341f08d5c15aa5c37f908f6335cb30137a2820000c40072f93d61321e84451a577d7250ed, 0x49d4a93b043d29c78e05a7756f55b415a7467712ec4921c32c417a4e27761625285d65d25d50bd63303233b1133c45b60a703628e56f03e00063f76d6798156f27395ec3402ec00003e0c40072f93d61321e84451a56743c577d7250ed38a6e7, 0x24e17920b29330156c3e724e00029c5b41e87b768e81d81981a0c75d22826791e80004921c317a4e215f2820005b43b33b008303f1e81e80006c54c01e80000071a56743c52f93d677d7251320ed25e32a6e766039b38b0c41e844503e2827a6, 0x6d43ee0006e86e76796d276d81e68568768968b6d363f7396448136413605b436163733d5f76f25b333468d6053e900063f07f0a25b48133d70006d86ff39d16b16c6e82ec00033a6eb7785b363f77b81a0c76d839470b0260441a629102979d, 0x4000000c73b33ee3b08161a680d5cb5000843f900033a0c724e3ee3b01a602a24e0002ec76d63f7687330396d86ff39d3a16e86e70db67981e3b06d26d36d14b184868568768968b3d73e937a36464127c57e6375f93797fb6346f932e68d5cd, 0x783e450d1ea4121a43584c10780002b44f441200070c50e3e40003b63e40c03b60006d83946447393dd64184b3e74030006eb6d36d276d63f7f170e80d0295005aa5b31f479069229937e6341eb36f57e35f5095ee36464131735d6442ad2af, 0x6e77a649d4a978e1e833a0c70784921c328217a5d14e216007800003e7250071a56743c51324a96e777d25e0ed3d62f97a649d78e1e833a0c729c38a63f67901b8176d26d37c22f519c6eb24e3f90260441a640040337a3647965c96371333b6, 0x6ff70b70e6d81a53c577d7251320ed25e38a1e824e86149e8202e615f1905aa5225b37541914656415c95b92a078f0a137929d3df4197b71e081d56c0263e40000c71a624e0001557dc5b31e800003e0071a56743c52f93d677d7251320ed25e, 0x41f08d6876d668901c68b6f968d01c0007025484000000072f91323d603e77d7250ed3e468e7b73b333a6e70781f16796d201b81e76d1a586149e3df82075319001c5aa6856f908d68768d68968b3f90006e70072f90781f167976d67476803e, 0x6a833a63f76d67981e8178166d26d37386836eb64473977b33c7783606417263615f707800003e0071a56743c52f93d677d7251320ed38a6e70787681f176d67981e01b6d23e468e33a6de7307b75b43b33f978e4007e21a67dc02a5aa685, 0x2c6b06146b102c0006fd07c07c0003ad3af6613873866ba0ab5ef6de5aa69b2493a124b6915f169009307c42325507c0005c15b974b23861f6e95ae5ee36332c6133f900033a6de6da6a85b45c27e11155ef23883d6db0866e05f96f78103e4, 0x6a86e30935cb63f6c66ff6d884d35a35b33907b63b5e85d774a2e42ad6e93792305817255ae2d85311c60bc46324b0006ff3a16e425574a0930005c16bd6a85ab6ff3a177834c6eb6e425574307c7f96ac5ec02c32f02d0003ae38666138502d, 0x71570f64771072a1f370340c1c61441f63e016c14f5394da2ff24b0003393790a11b118a07c0930006c207c07c0000aa3f207c0007693e43f95c16bd6a85ab5b902d6e36ab07c33e09324b5bb02d0007693e45b95ab3f95c16bd02d6ab07c33e, 0x52323f23f0003ae23f23f0006a833a6bd6d83941587e274a5e95b95ab6e333d2cb02d5c45ed32b3f200078e6a833a6bd7f16ab0296d103f1a61587e274a5b97925ab77b02d61b63361e07e09337924b3e40003396a86e46d86ff39d39470b70e, 0x49d4a93b017a80d2c478e3e43f22824e21605b923f6e335e3cd0271a64b116184e0070006a833a1605b95c96fc6fe6d83947fb0bd7312b517e7150d70d933971670485b5d461c1b43cd0000ab3cd2b500029c03f02a0837691a64658210cf2b5, 0x23f00056375617a0eb0693b21f10007060690690006ba0690690006bb53735e74503e0006e700701913272577d6743001f118f2f932401c00067477d72513238a6e725e0ed3d60072f93c51a503e7f101c6a86bd05733a3b30784921f11c37a6, 0x49d3c525823f5bb2823b204c4955bc11e1f370f4f613c3cd0001587f11726fc6fe6d839417a2af37f04c70f7fb4257150d711e2e17163c91b108d08e6382820006d83946fc23f7fb3e01b217a70437f0d970f23f0007051b21b200004c0692af, 0x3c43c93b208d15f47f4140000101241240007f10296d13f23f90007013f23f200003858b3f200049d2583d60277fb3e01603e400055f7b94b13d60000076bb6bc1587f117272503e7946246275446fc6fe70e77d1326e70194926741f12c47c8, 0x79462762454441449e43c6284140000076bb7256a833a03e7946246bc6275441327a63b06fc6fe7f170e77d6e701949232a67438a1721583cd3e480d85b5ed1f032b1eb66d6d23f947a7c34146280271bb4140007c312112462841441400066d, 0x67477d72538a6247941a36d674574471641668e6de6da6465b45ea70f02a6db1e91f24f07107db11f48341d00033a5ab5b97436e46eb09f6ec41600013201c7a600772543c6286223df8447536244150001327a66a833a0076bb6bc72577d03e, 0x4140007f113201c7a60076bb6bc6e701972577d6744143b041517215841d79c35e62754441e3cd3e480d85b5ed3f95b37903305ec4b13f22905d15c915f1a01c33cd00033a6e05b46db41e0000076bb6bc41515801c1327a63b06ff3a16fc6fe, 0x1f69b69d68e69081869f6e681a5ca4235ac69135e5ab42300068e34c73e3485ab6065de5cb3573513565c964f3744230007de5bc6f07aa6ef0a13793560a741c41c0006e402684341d0006a833a07b6e402541484541500080a5ab791790, 0x72567479c2a135e62754441d5b442868e6e07b76f65ad5bc73e41834149d31629c2c41722f775651659b26c17a63d3a87313a80006fd26c26c0005b46ff3a170b49232a41c6f65ac5bb42381a49d3165ca29c5d93485dc5c919f1c34c11b2428, 0x7b780a1135504153974281f27104295344de2581584aa53917a3cd0007f117282b43c42900070b6fc72a50d1f270370d70f0f51f20006bb6bc02a83e4280007f172577d62251617241500077d0073cd4156ff3a17f113201c7a66bb6bc6e7019, 0x6db1993f64290003a33cd3cd0006bc1d762779479e6243cd0007180e60e60000076bb6bc72577d6ff3a13a86247946d67444165b43cd68e6eb5ab7783a800077d0073a86246bb6ff3a17947446bc7256d64165b43cd13201c7a66e701967438a, 0x7251326e701901c7a63a842b7946246bc62754443c6227a043200076f38e39b3a96606c60c438b71976e6bb38a53774635e09243c0b70e63df49e4a93cd2584aa17a53905a7758096a85b46de43d42941008681142b0006c771b429429000021, 0x65343843943a00001068143900001067f4380000883f143429f02a43500071b71d43443400066c53762558a1744340000c443350f55c17a0eb02502644343d5b45ca63381a6f64330000c405a7755ad5e06a85dd34343d4330000076bb67477d, 0x5982c44330006bb7a101942b7946246bc6275442a071a71971e76f76c38a17d1a11a24333b043a08602943b4ef11e20f6cb1a200071a08602957248d04043b0006bb6bc2a06240c443d4355ed5ad32b43a43a0006836d25f66d033234e64e34f, 0x1a844f7c375a7a056244850048d0070005ad5ed32b6a833a7b504065749d5726fa2335fc4480007182f32f300017a2a043a3b005a7755ad5bc6336a83d85d234177657d3d80002a071a71971e76f76c08602943b4ef11e20f6cb43a00055059b, 0x43200025827227954a42b0005443a649e79f6d86fc6ff0b839d3b10603a80006e85e833901c0006746e777d72513238a0076bb0196bc01c7a63a871a0c442b7946276242a05444327a11a21c317a4333d843d6a87753b04355ed5ad2f332b6d2, 0x7c849f3d80006a872d6bc3a854435e00c38a33a43331b0b33b043a4355ed2f33305ec5904484350006a872d6bc3a854435e00c38a33a43331b0b318f3d83b04355ed2f33305ec5904483d800011779c4330005505984332c417a7bb31f49f42b, 0x46548d13845200001a0cf49e4480006e86a833a5e501c72d0b33391077a800c0125be0135c06bc0115443a84323d849e0b87a00bd7c812149f4353d800018f1a844943500049e7ea7a06fc0b80b800000c6a872d3d84353003242f94420bd, 0x29f60e1381537683243c51a54215340883e84602732f154615300001027327300065f2732730006bd6ab5fd60032b46000025e71a38b76e4483b143c7a345280379a60e15326b4403240bd1a54aa45b00017a38b38a46518f15363f57d1b3153, 0x76e86a833a5e501c21a3d87a81070b372d31b7b345b78e5ab3396bd76623329929f42104049d15345201a0cf51946b0007687e460a6ab4520000076e86a833a5e501c21a3d87a81070b372d31b45b78e19e25e71a38b76e33945280379a, 0x6bd02a29f04008849d2335db33260760634f48e0000071076e86a833a5e501c21a72d3d825e7a831b0b36bd7b35ab45b78e46b7e76ab60a38a4651a60cf7d376847b3b046b00047b05d6db7b447b0006a829f0400885667f04602882f159047b, 0x80379a29f6ab1c40400885210082331390006bd4526cb78e6a80b333947b1a61c413913900035e6a833a72d31b0b33b048e47b48e0000077a81076e86a833a5e501c21a0b372d31b3d835e45b25e71a1533b048e46548d38a7b508860d153000, 0x7a876680302a3eb1530000076e86a833a5e501c72d0b333921a6bd1077a831b3d825e46b35e15313945b0ac0cf7d30b15ae48e7004521390000076e86a833a5e501c21a3d87a872d31b0b376c3396bd10735e45b78e15301a0cf7d311e48e139, 0x2c700019e7a86e86a833a5e501c72d7b56606c63396bd10745280329f2c715b29f00078e6e86a833a5e53391a655f7845b25af60b2cd2ca3942c70006606c65ae5bd1933242f91a54420bd49f7c82c700e5213c529f0006e86a833a5e501c72d, 0x2f32f12d66177f91ee0007cf50945b0007747a86e86a833a5e501c72d7b50b371a71976e6bd00d60b7c36ac02c32f2f15ec5f98013d87cf1ee08b6fa03041a1ee0002b44903d800078e6e86a833a5e53391071a655f38a5b25af60b2cd2ca394, 0x6a42c70007a86e86a833a5e501c72d6bd6e37b533969c10715b42404378f5ec2d632f29f0001396bb78e0077a86e86a833a5e501c72d6bd6e37b510721a25e6606c60b333969c29f3b002a05d2c715b5ae5bd6e977442427578f1ee38a3e845b, 0x33a5e501c72d7b510721a6bb25e0b371a19e1ee0cf2e64a02f91a53b329f46548d38a04360b3c62c705d3e81ee00072d33a7b576f38e0b332f5ec5f90433363373c602a08348364d28808558c48c5fa0e93e80006bd6e369c6ac69f6ae6a3614, 0x78f6606c671a71971e76c33949e77477b3e861b6a70d94cf6cb7f91e361e3903797f83e80006c74ba3e80006606c66e86a833a5e501c72d0b371a33910746548d38a0437f95b25af60b7f65722cd2ca39429f0000076e86bd1396e31537a86a8, 0x49c2ff5101ab2ff0001bf1d651629f0002ec16b16d6e86a81ee0000076e86a833a5e501c21a69c6bd1077a872d1396bb6e325e7b51531ee4483b129f78f3e80435ec2d632f1390001076e86a833a5e501c72d6bb25e7a86bd6e37b515344829f, 0x5b92ff00070b70d6d83947f16e86a833a5e53396bd1076e334c7662cb55b2ff5ae5bd10a3073046e93025c93e860b29d7318215852ff00070253f3e80006e86a833a5e53396bd6e383534c6bb1077a82a074b2a27435b977b61b6a74cf80029f, 0x3f02a55b82130207147b2ad2b055d5851ab0be29d46b0837613cf2f92ff0001070716e86a833a5e53392ff5ab2a25bd6d83947a85ce5c91ab29d58555e7312ea5177fb46b04a47b00070c51246b0006e86a833a5e53391077a82ff74c2a110a, 0x7433b377b83575361b61e47b4920a109307c71617a2600c60bd55448e00061b61e37947b0000076e86a833a5e501c13970e1f37106fc6fe6d839470b33921a6bd1077a81ee13514f71664764670f75170d2ff5af5ab7ee2a12a23c76e35ae5bd, 0x10732a13970e1f066d00d00e7f64925ed1eb32b47c12144047d46a15f4930004404aa0bd4910006ff3a11a52674a02f717d2f85204900007062f82f800032a6ff3a16fc6fe3396a833a6bd1587e26215b95ab2e619e78e10a4a074c74b2f96e3, 0x2cd47c12175a44047d1b01904ca4a600001005949c00026b30077e49b0000071074916e86a87a83b17498065ec78f1396d839433a5e533901c21a4a02f93b302b08f4933c54a918f5d08165ce3e757b76d2ab4980000076e86a833a5e501c21a, 0x75378f6bb6e38062e65ec5f93366512cf49049149849b4a600d00e5af60b7f66c649c4921b05ed2cb1eb32b47c12175a47d4ca19047c0000076e86a833a5e513970e1f066d6d839433901c21a10749b00d00e5af60b7f649c4925ed1eb32b5b2, 0x10749b5af10a2cd5c94b31964900006c24bc48e0000076e86a833a5e501c13970e1f371021a6bd1077a848e3b147c7496bb6e32e673f34c6db60c73d49b3c54a047c0001393970076e86a833a5e570e1f066d6d839401c21a6bd1077a83b1749, 0x18f63f8165ce7392ac1463aa49806e47c00070606e06e0006ba06e06e0002b44f94980000071076e86a833a5e501c21a6bb25e6bd6e37a83b11396d839433934c8352cd4b318f60b4932c77f932f5ec4930006e86a833a5e533948e5ae6d8394, 0x77b34c83576661b6a74924cf7f947b61e0a109307c71624b17a64651070f75147c00047c0076e86a833a5e501c21a10732a13970e1f36d83946fc3397a83b149e74978f74b6bb5ae48e1a50d970f4904a03e132426a05202b17a4935af29c4b3, 0x62874a6bb6e34900cf4481587e219e5ab77b7433b334c83561b4926a74cf7f947b61e0a107c2602e20bd2600000107c54900001396fc6fe6d839470e0076e86a833a5e533901c21a6bd1077a847c1587e26215b95ab25e78e10a74c74b6e3743, 0x1b24b37040ce0ce00047c2f932419e4400bd7c80c20d60000100c20c20000c20d65260c20002180bd7c849f47c00049225e4900ac44819e2e24420bd7c849f2ff00017a1604e22e20001390076e86a833a5e533901c21a6bd1077a82ff32a47c, 0x49300038a25e66d17a19177e43c47778e35d2af49300025e4922ff0d64691912e210678e43c47c0001076e86a833a5be25e5ab5b932a6fc5e53397a88125cd4922ff0d617a1911602e246980278e0bd7c84e33b143c24880077e5264f65b22e6, 0x71016c6e816b0db3e03b20bf0bf0006d86ff39d6fc49c68316c81e3e06e70bf5e83b273416c0006a868333933a81e5e56e749c0007062ee2ee00066b66c3926702ee1686be70a1cd39d39c3202ee0006d839447c3e749b49349f3240bd2f9218, 0x49f3240bd2f921849300017a06749f3b20bd47c0006284900cf4483d952319e17a0bd44216c0006d83946e86a833a5e53396bd1077a85be5b95ab10a0ce6e92ad5b247c8168357393e76ab4937d33d90bf0ce00076d6d86ff39d06717a6fc2ee, 0x76d5d08160125ce3e72ac25e16c49b47c4934a812c70f1464f62e237f8003b137f0006d83943e763f2ac16c00e49b4937f176d47c25e7396fc6fe46949514670f7154a63b13c978e3da2e62d54a06e31a53c507f41f4a80007f97537564a6000, 0x7a83b180006023a62325e4f612b1b270449349e1a55264a800d5b25af1a82da1912cd4c449300010618f43c4a80006d83946fc7532d75ed5ae5bd10a30910b3c74930005634e239747c0006d83947f16fc6e86a833a5e53396bd1077a863f00e, 0x1f13b25217310325d85cd19f11a47f11a0006bb6bc1587f117217a4ac4e25633974ac0006bb6bc1605c95b917e35e7316275235444ac0001070bd49362884452349300010737f4920eb0bd49f16047c1737106d83947f16e86a833a5e533901c, 0x7f149e1714ad0d600c25853a5214b24b50006fc6fe0d63b25d803e79c3001f13b002780d1bb4b200017a1605634ad00049225e0d64691604ac00010749232a66d6fc6e86a833a5e53397a86282ff8446bb00c5c06bc03e49e5233a84ac258, 0xce37f6e86a833a5e53391077a849311a4ac6bb00c5c06bc3a85444ad4b249f11a0007a81076e86a833a11a4b549232a66d7f15e53397ea2581714ad0d63b26bb5c06bc03e1f17310325cd35626c47f3244b63004b249d4b20000100184b6, 0x2584ac4ac00025d7ef4ac0007c86e86a833a5e53391077a84ac6bb00c0135c06bc01179c2c42de3a85447c749318f1b01a84ca4930007c84ac00c2c403e6bb6bc49232a66d6fc6fe3b204c4952ad0325cd35647f2f94b63243003b03e4493, 0x17153a2c45214ac3b02583c57c84926e86a833a5e53396bb5c06bc03e79c2823e423f0001070ce37f4927f16fc6e86a833a5e53397a811a4936282ff84449e00c5c003e79c1712c411e53a52170f2584ac13c3b03e44f623f11a0000104ac4ac, 0x17a4383f34392ab73173847f7fb3450a704c03363b23f0007c86e86a833a5c910784462849e1a07f117149232a6bd7a82c453a5213c52584ac4a03e13247fb3b026a05217a04c23f25e3f30333e463b35e0836e323f0007a87f110784462849e, 0x49f7fb18f77e3b03e402780d1bb23f0006e86a833a5e53395c917e7f11077a862884449e17123f5237311f116c03e16c0006e86a833a5c910784462849e1a07f11715e533917e49232a66d7a87c823f00c00f00d6765af25e4906784423b36d0, 0x6745b060b60f05c0b434b30460c5b16de11007d5e338169b1cf1e671239c18a1e43de39e25505300066f65e16e16f60b60a34c16e00018f29c77e3b03e42820006e86a833a5e53395c917e6fc6fe1077a86bb00c5c06bc03e79c3a85441f1731, 0x70c5a70720006d83947f16e86a833a5e53391077a82825b25af2992c955f3d616e0533b005c00005305c0530007060e005c0006c20530530003860380aa3af66166f6b73853876ba0ab3842496660733ac05339039d39439a3a10723800df, 0x3f93b375319e3b10730000d625e49238a18f77e3b004f04f0006e86a833a5e533917e1074920d617a47c7312ab25e6d83946fc70e69c6bd7a85231a552605c35e6e307251061b2ea7516a163870f69f0d97041a43b108d3e149b5af60b34c05c, 0x3395c917e4926d83947f16fc7a847c2ab7317fb0c203305c2e604f00f00d6765b25af6782993476d043843973868334534b6380730df19516e0e04de0d913770f05c0007051371370006c24c30e00006fc3b03de0b40df0006fd0b40b4000082, 0x6ab6a833a5e53395c917e66d6d83946fc1077a807379d33c0df47d61c18f0bd10b0c25af46561b13729870f7150730005e56e833973c7a80a27fb3e038b1b30c20006e86a833a5e53397a85b275218f07300010723f0d617a25e6e86a833a5e5, 0xe060a19505c0006e86a833a5af60b34c1950000d65a24a80e00006e86a833a5e501c7100ce37f11a16c05c7a81733b18007f106023a10723f0d625e4926d83943396bd6ab07302a6db3094ee5ed38a7535b25af7b90542cd6c60730006e86bd, 0x10749266d6d83947f16e86a833a6bd7a879c25e47d6d63b11711a304f6475af1956ab6ac2986ae04f00060a19519500049225e04f46973104f00049546979c25e1cf0002e404c7047fb70727e7030730000ce37f11a16c71010723f05c173073, 0x45a17a3e830e07146b05c0007106fc6fe6d83946e86a833a5e53396bd1077a80ce37f49211a5c917e16c05c7c80731cf2ab7317fb03304f61e3571e463863b37d7141a01b77ea6475af1952986ab04f0002ab7317fb04c03363b6380a71e4000, 0x70e6fc6fe71664670f7516bd1077a87c87800732b54850332ab73105c0ce6e361b6ae35d6ac5ae1952927ee48305c00079c6d839435e3572d563863b55c35580261c07106946b0ce0005c96d839470e6fc6fe71664670f75161e3572d555c173, 0x5c917e70b6d839470e64670f75170d7f16bd1077a82b54850332ab7315170690735b25ae7ee4830ce0273113c755c7662d56e307300061c61b35e0ce0006e86bd10729230248355b7ee0cd1956ab0730006e86a833a5e53395c917e5ce6d8394, 0x3116ae55c6ac2e61955261a51a01a00000101a01a00002fd25d5341a00001070bd51711a07316c0006e86a833a5e533963f5ce5d037a3206400730006fc6fe7166e86a833a1075ce05c0730bd11a05c0007c80eb51711a0006e86a833a5e5339, 0x7f116c4852ad17e5cd5bd1606d83941071a02d555c52331031426c3ca1a00001075176e86a833a5e533916c4852ad5bd2ac63f6bd6bb6e378d1a061b1b75af1952902cb2fe55b1a000066d7ee2fd28748347728f1b70006e86bd6e36bb107517, 0x1e67ee0cd5b25af0e229055b1a000048329002a3c71e600063f1c670b6d839470e70f75170d6e86a833a1077a82d555c3103140713ca2f92483cf55e05046b1b72582fd29c5151e40006e86a833a6bd5af1952986ab1b70006e86a833a5e5339, 0x5bd5cd17e0cd6e36ab2d51b755c2c43103143113ca26c3c552c05c0006e86a833a5e53391077a81e67ee0cd5b25af0e229055b0cd00070b6d839470e64670f75170d7f16fc6e86a833a5e53396bd1077a816c4852ac2ad5bd5cd17e1a01e46e3, 0x70b6d839470e6fc6fe71664670f75170d7f16e86a833a10705c5b95ab0cd4850bd16c11a3e705c0006e86bd1070cd2906ab4831957ee0cd00070b6d839470e6fc6fe71664670f75170d7f16ff6e86a833a5e53396bd10705c1a03e77c84852ad, 0xde66666b0dd6b97101f305c00010772504f0000076e81076a833a5e501c21a1396d870e6fc70b3941f01f36fe71026004f1ee13514f71664764670f75170d05c7d36bb5be0cd2d555c0070007060cd0cd0003921686fb0e50e76270cd000, 0x1390006281bf46513500039684403e8430e70000071320e55e501c0e50006e869b33a5e518c66366a66b3926b918a1f371010310438c0e500070e0de77d5e50de0006d71d20de0000070db0cd0dd0cd0005e55e633a0dd0000070db05c01c0cd, 0x35e2d58431e40005500448164031a00000e501c3db0070db0167256746d83946bd07b0e71a03972d54656bb6e376602a2e673d2f73c50e70000077250e70e53db0db01667455c84317335e03e8006226e325e13513902a1a00003c63be72e38a, 0x6bd3396e376602a73d23f4ac2490006c223f23f0006723de3ec23523f00076d8166443601e40000e500701c6747250160db3db0e71a01e46bb7d321a0e700025e4651e81e63c52f72e629c55c4b317321a00049d7fe29c1a52f71e60006d8394, 0x5af1951107662cb34c34b2c756655b1bb32f16e6d17535ec3ea1a424900066d7d325e7f138a7ee46576602a3be73d23f3c57dc2f74772e606055c26000000705c6ff3a170e1f37100ad7d30e525e6f66740163db63e4656d27286371e455021a, 0x1731a52f71b738a7ee29c4654b31e81557687dc3391f051566d26083a4771610080600883be2490006741b71b70000070e705c6ff3a170e1f37100ad7d36f60e56fc6fe6d83947f12496e86a86bd3391f01036e366d17f75170f0d97042605b2, 0x55c17306049e62826027e4b33ea29c2c480d2f72824b91bb26c15f0271607fb7315d15cd3390ad0002a12d55692820007683004ac7e551527e00003e81661a2600006ff3a10070e770e1f37100ad05c6f60e56d83947f125e7d32492d555c275, 0x7ac8160788174032490002e629c55c4b31732490000070db0167256e76746d83946bb6bc79c0192d583c4155ad09127e6281734b33b480d0e70000e56ff3a16fc6fe6d83947f170e0070e76f61f305c7100ad2496bb00c6bc79c03e2d57ee627, 0x2507826c0007f11e63c52f72e629c4b35981711710001e827e0250782490005b47ac7df2980e70000e50070ad5e56746e77250160db3db0e725e7d34652491e827e7dc81e6830ad0005e56e76746d83942492f71a53c52757fe2d5550044, 0x2ea2ff6511d034f3366535bb3772c90000161326a63db2ff0006d361061136532f5bb2ea0000e55e53db0070db0167256e725e7d346563e24917155026c2822c900076d6d36d25e56e78161e46447396375cc3706346ea77736d6f05cb817282]
private def sub_c_0_5 : List Nat := [0x35e0e53db0070166fc6fe6d839470e2ff6511d034f28c3360a56536507901ef3325b31e70ff71614a74f50d75171022b0f00294e00f00007060f00f00006bb6d261061172832b1ac3020000ad6d83940075e57250e70262c903e6bb79c6275bc, 0x3c55bb5cb35808f7610f00006d26f67281e46371ef0000e53db0070db7256e76d839470e6bb6bc79c01935e2d541555027e62762830263e2ff7bd0f06511d05b434f0a52986533371ef01f84e49d6db1e722b13c0f00007542c44354b91e7000, 0x63f76d5ce8165d00933e72ac12c4954a63be02902a4776e335d1a32d548e1a300000701c05c6e86a81076d30116d56f41ea25e7d31264761390002c90ad0e50076e77250160db3db0f025e7d346563e24917155026c1ef81d8480261393de816, 0x80d1e703f7f046075a2887591a30001077ee38a6e833969c6a801c7a86d83944651a327e1ea23f6bb6bc03e02902a2d549632f2887590d11a30006b73896620d11d94680d100055027e1711ea0004656d83946fc0d966d6e83396bd1077a86fe, 0x2886ab7d30d17662cb34c5730ad0000ad0e56fc6fe6d839470e0072c90f06e810701c6a83391f038a1f305c7107ee10371674f75170f1391a37d311e5c00f00001077ee6e86a801c7a87f11a339725e6bb6bc01201303e27e4321730604b33b4, 0x1390002a16bb2a27e20e570e0076e87a81075e501c3391f03ef44825e05c66d78f0f038a7ee1ea47776d2a70f000066d10700e1954922a747d0bd11a0f00000e56d83940070ad0f067400c00d5af1951b76e81075e501c25e2c76a86bd05c32f, 0x32c34b5ee0ad0006eb2a16bb1ea28277127820b0267781a079b17b2991d90002a16bb1ea6796d263f2a21ef81d1391a30261a040317137a1e85c955b29d29c55e2f78021a53c55341b700076d8161e46447395ee33c6415b333f1a300007b078, 0x6049e4b33ea6281e74651214693c20272490005e51077a86e86fc6fe6d839463f76d0125ce2220937d33e72ac1cf0bd51749f17a1cf0000e56d83940070ad2a12a26bb0f06746e77250db1ea81e76d6796d21b70e78171d96bd6832412a75b6, 0x6d83940de0ad71570f6c60e57f16fc70e0076e81075e501c0f06a86bd3391f01f305c71010364774f1cf24900c5af1955b225e7d36ab2992cd2004650b451549d16e05c0001074927a87f138a7ee27e1ea6bb6bc0135c0011544210432173, 0x268163de5bb5cb3c535808f7610f000000705c0db7256746d83940de0ad71570f6c60e527e1ea6bb6bc79c35e6273022d77bd41562863e13c4b31e71cf00000705c0db7256e76740de0e507b1391ea6bb79c03e3022ff65134f6536503320f0, 0x6db02a6915b604167066b05f1b70410002b45801b70006c30415670410005ac7700885b61a000081767917107826c0441710002821a00261710000e505c3db0070db0167256e76740de1b70f01cf01967925e7d31ef46581d1e81718481a03be, 0x13c4b31e705c00063f81e6791711b76a87388175bb5ac3401710002827716e47df7ad1b70000197d367935e7ac8171711b72821d921a0261710000197d325e81e76d07868305f6333be7f91b700068e69b6a902504105f0006901a079135e6e3, 0x1e63c52f72e629c5984b378e1cf0005e56e74148098178167915bb1b700003e0ad0f00006bb7940ad0000de0e56d839470b0070ad6c671570f05c6746e77250160db3db32a0f017149227e1ea6bb6bc79c35e5bc6272d741c4152ea6287bd63e, 0x5b90de0e56d83940071e625e7d31cf63e27e1911ef3e781621a6eb1986911ef0006d94bf21a00062403e0ad1e60005ab07b6f65c16eb79677809f5b46240261cf40327e1d900005c0de0e50075e54145c46747250db0f01b755027e1cf1b7000, 0x10a5ee32c2490005b47f105c5ab16e1b75b90e570e6e801c6bd69c3391f06ab6e310a75266d4774964b176532f7f33525f91ef0000de7ee0e538a1b705c5ab5b91d91e61ef25e7d31cf6e827e1556bd33946510a83574c6e31d90001b705c5ab, 0x2821eb4067841fa75240e2ec06c0365082983201eb0003aa56505229800038506c06c0006eb7785b428260e70e77d7251321eb84b25e38a7522881554ed1eb0000e402684b2820003315fb37533864c26c0007926ee6e95b95ab3a235d3935d3, 0x1d955063f77b5b45b98126e97ee38a1b75ab1e625e7d31ef6e71398178487901eb3be0921390000106eb7965d33795ab6ee6913465dc6e87907785b42495377926e960e7915b92ad6d86ff39d39470b61e5eb5f35f40be3613492a035661626c, 0x6d83947157502cb5151d92f73ca2e680259816e00034b7667d325e6fc6fe7f116e6d10533de1d92f72e627574b4651bb1be2713a90530006fd25f1d90001b705c5b90de0e56d83941d955063f3e777b2ac37a5b41396f628213900005c0de0e5, 0x3376d436b64932768d68568b68768905c0001b705c5ab5b90de0e56d83946fc70e00713967400c1956e87a801c25e7d36a86bd3391f01f36ab10a5b27107666e91035cd74f05316e70f7512006c62cd5150b41d94652f774b2e6275053000347, 0x71010170f33a6a86e81323db5b46de6ff3a17f16fc6da5ea1e905c6bb6bc6240ad0927444153df3971581724284de0de00033a6a86e81323db00701677d6e767468e04f25e7d31cf63e47627e6d26d36370fc63f76d81e3603612265cd641334, 0x4f05368e0071f271010170f33a6a86e813277d6ff3a16fc0de0e525e7d363e6d57281e905c05c00068e6f633a6a86e813277d6e76745b46de04f0076bb79c01935e27e3026e041e6272ff3de1d001f73e3346060e500004f05368e6f60071f2, 0x71010170f1323db0165b457e63763432e1333601e980f6443406e04f009202a4970de00004f05368e0071f271010170f33a6a86e81323db77d6e76745b46f605c55076863f76d6796d26d36d57286376fa1e932e3606443404f023f02a05c000, 0xfa6343d413941e6db36435e6bb6f51ea3e916e00069b5d25d535f13900000733a6a86e801613277d6e767468e7101015b46de04f55076863f0196797d36d30de32d09c3640fa3d46d16db3e90de00033a6a86e86e76796d201976d63f68e007, 0x80f1b727e1cf6bc6117ab35d5bd3605d25c80ea3680ea0003690ea0ea00013333a6a86e86e75b46de63f76d0193607d36443406e04f035e09202a3d21b70006d36d205c00704f05333a6a86e801613277d67468e1f27101015b46de32d6da09c, 0x6d67947443524155f93976db42883d46673e7db17b1010006bb65133a6a86e801668e1016de62453734f41e6276531d00a61003d51000007f104f05368e1f205c0de00771010170f33a6a86e81323db01677d6746d26d316e57e63763432e1e9, 0x1d105c0007f104f00705368e33a6de1f26a87106e86746e777d13205c0de0ea2ff67927e1cf10079c5ea6da10105300004f05333a6a86e877d6747f168e1f205c0de1326e70ea67927e1cf6bb6bc0072ff6517bd7ba3db0165b46de6ff3a179c, 0x76e13405c6606c671a71971e76c04f0bd12c6cb1e33943e751749f17a0de0000cd05338b76e0dd01c13405c6e86a80b333a3397a86606c671a04f6bb00c5be6bc0120135c001131b35e79e27e4327a17fc1ed4b30407a016148d1530110003a3, 0xb33396bd7a835e6e31534652a27744242750431000000cd05338b76e0dd01c13405c04f38a0117d325e6e86a80b333a3396bd7a871a1cf55063f76d5ce5d02ab37a0de0ea4653a015335e6e30ea00031b2a26e310a05d3eb0ea0000cd05338b, 0xb371a48d5ec31b32f2c71010000cd05376e0dd01c05c04f0117d338b1346e86a833a3396bd7a871a38a0ea27e63f76d5ce5d02ab37a0de1003a031b2a27746e34242a77b578f5f10ea0000cd05376e0dd01c05c04f0117d338b13425e6e86a8, 0xdd01c05c04f0117d338b1346e86a80b333a3396bd7a876f38e6606c671a71971e76c0070ea5af1955b26ab29934b7b510135e1002c71ff32f6cb5f90f60d93377213945fa26e2ca0fb2753d80430302883d155b05d0ea0006a833a6bd6ab7b5, 0x1c13405c04f55027e1cf1000006e86a833a0ea5ab0cd05376e0dd01c05c04f0117d338b1340b333969c6bd7a876f38e71a0071955b26ab29934b7b56ac69f77b1017b32c76ae6a332f61b5f96a73376a55fa6130fb6fa3d81000000cd05376e, 0x6bb6bc00701101613277d0cd05371a04f0ad6276242a054448d4347a049e05c0000cd05371a38b76e04f6e87a80dd6a86bd33901c33a05c1340117d30ea5b95ab10063f5d08352ac37a0de6e331b7b33a00110001000110cd05338b76e0dd, 0x7667786eb0ea25e7d34651003be7e181755027e1cf0ea0007786eb0070110161323db76604f77d0ea25e0cd7d346580b6e767405305d1cf27e63f3d733d19276b1000007786eb34c76601113277d6e76740cd05304f01955005c5374331130ea, 0x77d13225e0cd7d363e6d36d25b43db0166e705376f38e71a71971e63f76d81781e6eb79073869100669237e6340fb57e36f35f4763646412155d75cb10a2ac33f3465fb3757793544f72a22a05c10060000111323db00701677d6e76740cd04f, 0x676634c83577855027e6eb1cf05c5374331130060000111323db00701604f5b40061007900ad6276241346a66d361032f0060006511d03361340006bb6bc53735e35d7483ab10000001113277d6740cd04f00655027e1cf00600000704f011, 0x3902cc4b451555b2320060000ea5b400601113277d6e70cd04f00725e7d363e6d26d305c63f76d8176eb79069169237e63457e35f3646416445cb33f34636d26c5cc16e00001113277d6740cd04f55027e1cf05c00001113277d6740cd05304f, 0x6a66d361032f0ea0000111323db0070160cd0530ea5b416e0066e44331175376271346a66d361032f00600001113277d0cd04f6746e716e01927e5506bb0ea5b400605376f38e6606c671a71971e00779084e84d5371053394336cb0261e3394, 0x6511d034f16e0a56531b765043a3325b30ea0006c71b61b70000ab3fa1b600071b1b616e0006bb6bc0065ab35e62754401113277d0cd04f6746e701927e79c3db0070160530ea6a87de5b36f643a3eb0ea0006bb35e6270111323db007016134, 0x76f38e71a71971e5ac5bb36437a34057e6375c96417381333603415b37715c317e5ed1056d66cb3be21b02916e1b70000384f116e0000065ab0111323db00701677d6e76740cd05338b04f6bb6bc01979c35e27e6275440ea5ac5bb7973022ff, 0x1177d1320ea25e0cd7d363e81d6e705c81e76d0065ab3db0161be3397386832a702a2a24651d10006d36d276d63f5ab5b31793018123613607771be00000704f01177d1320ea25e0cd7d363e81d6d36d26e705c81e76d63f0065ab3db016053, 0x4f7d313225e0065ab3db00701667405376f38e71a71971e1b71d13be0437f927577426e1a57212f70f629c6cb2c81e93585c98122ac3792214f71b700066e5431e90000065ab1b735e0116e70ea05c81e1d15b620b0866831d10001b700704f, 0x5b40766dc1d10006a85aa5b85b46db0ea5ec7281b70005b469b6db0865ec6e06f25b65dd5dc3450ea00001113277d6e70cd05304f0070065ab0ea25e7d305c63e1b78176a85b47df5b36f67286f57b535e5ec0060000ea05c76d63f0cd01177d, 0x6de6d261061132d35f5f75c833435135664f1d10006a86e867477d72513238a62325e1155c25aa5b86e75b40163960db63e6d37ad1b73be7e146580349d3de29c6f66337de2f76e01a51d17fe57e55063481573920d1b700066e1d11d10006e4, 0x20f6cb0f61027210e55ad5bc1d173e8592ff5381e53420e50006bb6bc6516de1e979c35d7945bd3521e52833356531e50006bb6bc33a5b46a86245375ad5bc6e06274187b03405c863d3561e90006e069b6bc7945bc5ad1d14181d1000624627, 0x6d60de05c6bb1d13020de0000070110161323db00633a41e3be7e14656e05b468e0cd05371a63f3402917396443a06410de0de0000cd05300668e33a0071b76e05b46a801113277d6e767476f38e71a71971e76c04f25e6bb0190ad627624550, 0x6e76740cd05376f38e39b3a938b04f0073966bb01953774627e0b70e64a92584aa53917a0b700000633a68e01177d0cd05304f0071b70e50de3966bb0ad6276245447a05166227a10de0000cd05300668e33a0071b741e0111323db0163be63e, 0x76c35e0927466da5ea4104290f86fa02a3d80de0000de00633a5b46de0111323db00701677d6e76740cd05371a38b76c04f6bb01953735e09274627e6da5ea0e54290f802a5f93d83343536fa6536d36a61b70006c73f60e50000de01113277d, 0x1e509c3646dd3e90060000070b701104f77d1321b725e63e6d205c76d00633a6a80de6f56e781e68568768968b57e63722663432e3606f95cd68d6d41e50000070b701104f77d1321b725e63e6d30de00633a5b46de3db0160cd05371a38b719, 0x35d5376242a039b3a96a80b30e171a76c07b00c1070ae2536e71c43a101911e25604f4861510530003b001104f0000067840073ba0110001064b67a200700000704f0cd05301177d13200668e33a6de6a85b40b71b725e05c63e63f6d30de6f5, 0x71664670f21d71064712775170d3205870db0cd10b4843d402a0de00003848a0cd0006de68e32d5f73346da33a6a86e86e763f76d81e6796d26d36f26343645dd36f64436c72664b33c68d68568b6876890b70000063ba05c0006bb6bc3395ae, 0xcf0ac7c54880bc7c80eb51d0bc0000100181064881e50006fc6fe6f67b70cd5870eb1b700068e72832d6346d235f5cc6de5f76da36f7263346d333a6f25dd36c64b37264f34a5bc35d6d62ab09c6a86e85b47296d870e6fc70b7f16453946fe, 0x5810db3967957687843be2951f21f34dd8020de0000102081f30004fb1d61bf5161f200058172e0db6746d63552805dd1ef6cc1f00007832871fa2fd3035021ef0006fc6fe33a6a86e86745b468e0cd0bc10b2954841e90000101b71e53c6628, 0x66a86e86745b410c1084b67ff1f00000066a86e86741f072e5810db27e1e900000668e72832d6346d235f5cc6de5f76da36f7263346d333a6f25dd36c64b37264f34a5bc6d679c2ab09c0b76a86e86745b40de6e041e6dd1e91f001672e, 0x3d412520d00067472e5810db1ea1e90006de68e32d5f76da6d263436f72672833a1396d309c0b73346a86e86745b46f235f5dd5bc5cc36c79c35d64b37264f34a0de28e80f35e6e041e6dd6fc6458396fe7166461e91f043f3d418f1224440de, 0x78777f83025f0006fc6fe58848b0f125f0000100f10f100017d16658816600070518b2490006fc6fe7166466da68e7285ad79c6d233a32d6341390b76a86e86741e91f020d43f30020d00068e72833a5e06d232d6341396d309c0b76de1f0447, 0x33a3355c61250006fc6fe68e7285ad6d232d63436f33a6a85aa6d309c35d6457166466d66da79c6ea5e036c1393640b76e86746de20d1ee24983916625f01672e5813963d404e0fa12212549745f18f1220000065e06a86e86745b425f295130, 0x5aa0de5c86ea5cc3425ad35d1226dd7296e00de00033a6a85aa68e7286de32d5f76da6d263436f7260de5c86ea5cc3425ad35d6d66d35e036c09c33470e6fc70b6ff6456fe3a171664670f12241e35e21d80f12571064f0c62b13a972f122000, 0x6de68e32d5f76da6d263436f7266d309c7280b733a6a86e86745b40de6f579d34b33c35e1d15ad5b85c86e041e6d635d3556dd64520d1ee83912225f17b2808230de00053b7951220006de68e32d5f76da6d263436f7266d309c72833a5b46a8, 0x5e035f36c5b85c863d3442b13566125bd62028e33535e6295c51666d664571664670f21d71064712775170d3285881ee0db2f51f048b5973d449020d02a4831270003ad29b20d0005b409c01f34d6056db6dd6ff42e3a12742763a9166000006, 0x71664670f21d7100c63a927416602a83a42e0de0000066a86e86741661ee17b82303913e1660006fc6fe6a86e81e91f04841660006fc6fe6d83947f170b70e0de6d36d268e72833a32d6341393646de5f76da36f72609c0b73346a86e85b45cc, 0x68e32d33a5b46a86de6d26d372863409c36f0de6dd6e035e5c25c535d7290de0000de6d36d268e72833a32d6341393646de5f76da36f72609c0b75b46a870e6fc70b6ff6fe3a112736736d5c863d35f34a5bc79c35c5bd62028e35e7f95c2645, 0x6a836f09b13972616617b5aa5b835e34f33c6e03406dd62062f3511390006a85c217b00039b3a927409b36f6da79c6606c671a71971e38b76e68e32d33a5b46de6d635d6e272926d1bf6e041e3907401e31274171421660006c73f81270006da, 0x33433a5b46a86e034821d6203605c829836858e64f3352980005bc5cc3493556392980005b43403415d521d0006de68e32d5f76da33a5b46a817b5aa5b876435e34b5d55cc6e072634934036063d62035c1660006de68e32d5f76da33a5b4, 0xc438b6a86e86e70de6d00b75f73345b429835e6f55ba80f12528e65643843968568768868968b29b41835b3581b90a836c6055cc3710a162e3732c817a1927761447894dc1ee0db43d1b90006c72c82c80000ab4012c800064f36864b68d29b, 0x32d5f76da72634b71a71971e76f33a6a86e86e70de6d03346e060535e80f61812528e09c36c65664f43834a43968568768868968b68d2b12981f32192294172290000102192190000384ec29800000633a6de68e32d1395ff1667ab35d6da79c, 0x210210000216db1993f816613f0210000ab4131660006ba38709d09d0006da79c6de68e32d5f733433a1395ff1666d635d7ab1b972622921d2c861835e34f35762062e62f34d37521234263a35513900033a5b46de09c6dd2c80000066de68e, 0x1271991821af7243fc1b91af0003a32c11b90007221af1af0003a31d41990006da33a6a86f535e6e02c838b5b474041e6de68e32d5f734f79c71a71971e76e0de6e867472662f34b3355ff2a709d5b80211276d68301ff1424171420006c771b, 0x638b33a5b46e074041e35d6d639b3a96a86e867468e1d45ae01a26d1bf28e3a146237825428022938a2c10001827bd0160fd18644e2290006e11d41d40000aa42c1d400038b33a5b46e074041e71976e0de68e32d6a86e86de5ff09d021, 0x106740db72e5817fe51519418f5a430100038b63f8157398120a11b376b2ff00067472e58138a0db0166e76797bd1d84350592c95d84ac2cc2ec0000db72e5815152cc00047644913f2c90000100590590001940594490590000101d81d8, 0x166740fd18667e44e19418f4023030005c25b41ee5aa5b86e867438b7197407996e07b65c12a76c88055062ff0006e872e0db5810710165aa5b86e767433a6e472d5c125e38a2ec6d26f43602ff1d849250217a0eb7c07743014aa2582ec, 0x6ef6f07aa7665ec34337d0a76f25aa6796d07bd1823555c45bc0a13797b03030fd18615244e7951520000055b41320160db6746756775ad5b634c6ef6f07aa5ec35537d0a76f25aa5c17af6796d07bd1820a13797b00fd18630344e15212230e, 0x7a330e6e06db7403b430e0005c27a35b46e858172e0166740ac5c12a130e38a3be46502a30e0005c27a35b48026e872e0db5810710160ac78e2ff1523b43037286db5ec30e0000167bd1824493030005b41320160db67467567700530e7d934c, 0x67478e8020c471a4411ee72d5b45c21153281bf1f32ff7883e202a6db48d6e02a15c13280005b438b3bb6f66331137de6e04296db7402a13b477f31032800066e3103100007a867466466603b6687ee38822f3100006e80160ac78e38b5b45c2, 0x7a377d72513225e38a44163e0163be6db0ea5ec7282ec0000ac78e0c42ec44132872d7a35c22ec0000ac78e8022ec5c230e7a32ff2ec0008026e832872e0db58107167478e83025e72d5b45c22ff28030305d6db7ad6e01652ff0005aa5b86e8, 0x33a6da79c0de0b76de68e32d5f76a81395fc6f534f65102335e6e02a171a71971e76f5b41421af34b21d5ae2c162028e5b87642ec2ab5d52ff57d1f521e21408c31f7bb50c1420000384ea2ff0006a85c25aa5b86236e86745b40c42ec78e0ac, 0x2981390000384e71af00033a5ad6da5c535e6e04186a85bc7646de68e32d5f734f33435162f64f3565c82126333715fc62e36f1420006de68e32d5f73346da33a6a81395fc6f535e34f6e02c814235d35162f1af41876464f5cc35c139000006, 0x62b0a429827f2512657ca3903de41f1e31ee7a322c8235342c10006e12982980000aa4312980005fc6853606876881af00000676f6de68e32d5f73346da33a6a81395c55ad5bc35e2a16e02c841814280c3a562728e3355c81af64f37d2b11f3, 0x5fc6851af68762068868934068b5ca29b34830e00000633a6de68e32d5f73346a86e86e70de6d06da34f65120a0b735e6270232c813933062e38b5b47406db5ff6f639b3a96606c671a71971e6746aa76458e34133562062f3421af6ac6af6b1, 0x2c813933062e5ff6f662f30e34b0565ae34200062f65138b5b47406db6a86e834b32821262b34336805664f34805600000639b3a96606c671a71971e6740a429827f2512657ca3903de41f1e31ee7a322c8235343280006de5f733433a5b46a8, 0x34f6510de0b70232a138b5b47406db6f67196a86e80210476df0940975770181d60cf7bf46c3de2290210000106740160181063cc0180003a30470470006ba04704700033a6de68e32d5f73346a86e86e70de6d06da34f65120a0b735e627023, 0x4fa0940000101fa0470002c86de68e32d1393305ff76f33a6a86e86e70de6d00b75f73346da67461735e2a134f62765162e20a2c134233837b5ae5bd21262b34b6856876882ab0218307834f702100000633a6de68e32d5f76da2c8139330617, 0x66da02179c2c838b33a5b47406db6de68e32d1393305ff6f676f6a86e86e70de6d00b75f733467434f2c134265162e33837b20a5ae5bd21262b34b3755aa6856d635568763a6883572ab2bc0942804043ba788097000047783094094000038, 0x2100000668e1396f638b33a6a86e86e70de6d00b76de32d5f73346da6745b46db7402c802179c0976f55c25ba6181255fc6d665620a68530e68768868968b29b35b35834801e37363a0a12bc83078340701e0000066742804043ba7882bc000, 0x33a6a86da6e035e6f56055fc1256566e86e70de6d043843968568768868968b68d5c628e5ba5c26bb1393306f676f38b0b76745b404783078478302161709c09412707f40740a08d02100071b1ad0940000067837f93554070330a14e5094130, 0x9c0940970fe15613a1bf7c47ce16605d4da2f52ef50c1d70003a31d715600000633433a6a86e84e478f1561ad30b4610fe0fe00067401610c3bb1ad00066129a15600066e09709700002a66666a6681563f809700000601e6de68e32d5f7334, 0x5fc60528e6560211d76186171337f934d62e1cb29b0fe40402a01e00076f76e15613a1bf7c47ce29a29b0000384f829a0000060216de68e32d5f73346da01e6e035e12565633a5c628e6a86f56055c26bb1396f671a38b71976e76c0de6e85b4, 0x6de68e32d5f733401e1d00de0b70233511393305ff6f638b6a86e85b417b5aa5b835e34f34b0866e07267402c862e05632821262b3683605cd02100000668e1393306f671a76c0de6de32d5f73346da33a5b46a801e6e035e6bb6f55c25c6125, 0x68e32d5f73341d033a6a86e86e70de6d04384392a21393306f671a38b76c0b76745b46f55ba6175fc68509c0942c868709760568868968b68d35605636c84c28e0fe7837554e55661d72b95770560003ae2a41d700060564f34e05600033a6da, 0x18f02100033a6da6de68e32d5f733401e1d00de0b70233512a21393305ff6f66606c638b6a86e85b435d79e05635e34f6e041e7402c862f62e29b1335fc62b34b32805600076f0fe5777cc29b0000384f50fe0000066da01e6606c679e35d6de, 0x29801e00068e6f676f38e6606c638b76c0f60d972172425418d3de0560006da6de68e32d5f733401e1d01396f676f38e6606c671a71971e38b76c0de0b733a6a86e86745b402302105613a1bf20f6cb0f60d911e72172425418d7e83014a9491, 0xde0b76de68e32d5f733433a6bb80f0233356560210000de6de68e32d5f76da33a5b466039b71938b71a71e6c63a91393305ff01e2a23510216bb6bc79c35e34f5446e041e7402c862f62e01f0566cb1e320f39029b1335fc62b34b0a427f, 0x6746de6f63302565ff3de80d41e49d35e1a472e6bb3161067eb27f00001e6ff3a16de68e32d5f73346da33a5b40213305ff73e7626e060935e12535113900001e6ff3a10de0b76de68e32d5f76da33a5b402135e34f6e065173e0235ad79c021, 0x80f1e95fc34035d28e33562065620a68530e68761868809c3792ab2271b73de1b700027f01e70770368e2496ff3a16da32d6de33a35e1a45c52704a903924f54b4ae17817800070617817800001e70770368e2496ff3a10b76da32d33a6a86e8, 0x33a6a86e86740b72986de68e32d5f76da34f65101e6d83940de79c7fe1ea6281bf2652bd3c18086d67547555aa5b829b29b0000107c129b0000107fd29800041e6e001e33a6a86e86e70de6d00b76de68e32d5f73346da5b46bb6f55c25ba5c5, 0x6ff3a10b76743de7b707642e7c97be2722772732985ff41829b5bc7641ea62735164f3565c821263368d5fc68568b6876891b700000601e6d83947f10b76de68e32d5f76da33a6a86e86747fe1ea6281bf2652bd3c18080607554fb1ea000006, 0x1781b70077840de32d6de3ba07642e7c97be3bf1ea00067430076872e2cc7e51b700001e7076ff3a168e32d6de17841e1b703922724f54b06617800033a1786e06de68e32d5f73346a86e86e70de6d06da01e24927f1b734f65120a41e707703, 0x3a10b76da33a6a86e86745b468e70724970313917878418f1b70071ea41e02a35e46128e80f6f62562771390000066a86e86745b46bb5ba1e924f07f3ba10c1064b67ff2770003e03b20bd24f00000633a6a86e86740b768e01e249707703139, 0x6e86e70de6d04384396856876885b46db60568968b68d6f15ff80d02a46128b0d30d526846727f00067410610c0183c908d27700000604783078340740a08d1ea0006ff6d86e872e5815221780006de68e32d5f76da12535112500000601e6ff, 0x6f65c580f35528e25f25f00033a6a86e86740b76da41e35e6bb5c25b45ba07f6db6de68e32d5f73346f56055fc1256566e70de6d043843968568768868968b68d1ea27727f27700000601e6de68e32d33a6a86da41e35e6f55fc5f7334125656, 0x1bf4d17ce4a407632d7c93bf5f73b77541882bd6d64ca5aa1220da00004778347127700001e33a6a86e86e70de6d00b76de68e32d5f73346da5b441e6db35e6bb6f55c21255fc60565643802343968568768868968b68d6f15ff80d1782777b7, 0x6c438818b1507a80f76e45b46e06db18216b1326740da0cf0ac01a4db7c313a4d17ce4a40760f43bf0b07335340da00003b66466b6707173921686fb0da6c438818b1506be3947a80f76e45b46e06db6de18216b13269b6f66744874621d613a, 0x7ee2c280f35e6e015062779c1422763a976972a75171070d1110f217f0210000066da33a68e6f601e6d83941397046a86e867432d02125f6de0762277b76fc0d90de42e7c93d47ee2c280f2a135e0b71064b627710c0da7ff15000003b66466b, 0x2270006aa5b46a868b6891886ac6af6b16b218b0006856871880006b46b516b00021268d15000064f64e34814200025f01e6d83946fc1397040d970f6ff3a16fe7f170b70e0de6da68e32d33a6a86e86745b46de7b76f607602122742e7c93d4, 0x6a86e86e70de6d06de68e32d5f73346da6aa5b46bb6bc79c35e2a134f6e062765135120a1423565c82121506b616b18b5fc6ac6336af3306b35ff09c34b42e7267c92762273d43a976939f72a75111b71017f1111110006fd2272270003af23d, 0x75583083327f00000633a6a86e825f0b70213f411101e6742763ba8307843b01ee83977f27600000633a6a86e825f0b70213f411101e6741064b610c7ff1ee83923d27600001078223d00025f01e6d83946fc1397040d970f6ff3a16fe70e33a, 0x3d409d09c0766740b758172e0db1ef5f73346bb5c21256173966566d63be02341f1bf0230000101ef1ef00000625f01e0b76da33a6a86e86740213f41112767e22a17e15c227f3ba4041064b63971f31bf47179302100000678427f27f00074d, 0x3a11397040d925f02101672e5810db7bd3d409d0665ff02335e2a134f6e065173e1111e93968392292e976818f1221733082cc42b5aa2c464211a5270600673b801e00000668e32d01e6d83946fc1397040d925f6de33a6a86e80210160de7bd, 0x212266d26d357e6375aa63436036164464137732702300001e33a6a86e86e763f76d81e6792266d257e63733463432e3606445cd3766d436b6496b668d16b18b02100000633a6a86e86745b46de68e32d6da5f70b70de01e6d86fc6ff7f1394, 0x607f10b700000633a6a86e86740db58172e1ef39601668e2803be76818f1b71f313a1bf1d629f2cc41f7938022c46f65020eb3b807606806a5d50760006de68e24983d06935e4d50760000061d882107106600001e33a6a86e86e763f76d679, 0x11a3b40717dd3be26a2e629c17a4ac1bf78c7931115d25ca0670320497f159946a38b71a04b54529e7406513a05f935202100000633a6a86e86745b406804a83976979523411100000633a6a86e80db58172e6741ef0760b71f20660de0007a3, 0x633a0211156a86e80db58172e6745b41ef0660762cc1f27e17a329c8026d86ff5180711a55243013970428394e41634dd29504900038604204200000633a6a86e83960db58172e01601e6745b40211ef0660de1f23c525878e8020b751853e, 0x6de34037a6e035e0925ea81133b34b61d60224a32e3a92a707683d2710de00009235e37a0a238b1b37460490760006c70490490000ab3fe04900001e33a6a86e86e70215aa5b804963f6792266d26d357e637634360361644641377327021000, 0x3345ea81132e12533b34b2a761d35324a1393a96d216371938b7460e576878418f53b41004958c1f31bf1d60682ef17379350204900001031a17300083d27116300032e65436064c5cd36b1390003ad3af2a912500033a6a85b85aa11501e5b4, 0x11501e1396ff83d1633a174b7037447076157042db2d875913900033a6a85aa5b86de5ea32e2a702301e6e86745b471938b42974613a6154103607835cd38336b35c0a163a13900000633a6a85b85aa11502301e6e86745b46de6e05f935e092, 0x65aa34b6e867470e70b4060478301fe3bd1634901d800066d46f16300033a6a86de13961d5f276413900033a6a85aa5b86de5ea32e2a701e1390926153605cd36b36835c63a32737121264933413900033a6a85aa5b86de5ea32e2a7125, 0x38606506500033a6a85aa34b68e6f611502101e6e86745b41d838b71a7a37405900560e81c449410c25f00033a6a85aa01e35e61536f5ed34b68e5b86336f61333602a111502132e5cd3685dd08e1d86604216c62542db7215771812d772424a, 0x28e1276d83942767042852c32d783275929528f7c756c1270006d72ed28500068e6f633a6a86e867470724970327617c3de3e13002760006fd28527600063402301e33a6a86e85b46de38b7a374059032817562e12706512700071d065065000, 0x6fc6fe01e33a6a86e86745b47597c775a75639f29124a10c7c648f25f0006612aa24a00000633a6a85aa01e13935e61536f5ed34b5b833b68e6336f61332a11150210236e86745b46de24a5f763433434f3511d014235936863a5dd21208e25f, 0x38b7400562bc1c48301ad2760000060490de13935e33a6a85b801e61536062012768e5aa6336f613336f2a10210236e86745b46de5f763433434f3511d014236821225f38b2ec7405902bc2ef7bb8307834fe25f00000625f3970cf3bb25f000, 0x6153605aa5cd17e36835c63a32737121264933425f0000060de04913935e33a6a85b801e61536062036f5aa1150216e867468e6335ed6f634b12725f32e5cd36827670e70b4060478301fe3bb66d47449012700000668e6f633a6a86e86745b4]
private def sub_c_0_6 : List Nat := [0x1c91e11ec2031484e41361bc1d34a31360000101fa8303bd3bb7c51fa00001e33a68e2ec59057d7bb1270000de33a6a85b85aa01e5b46de04913935e61536f36062012725f32e5f75ff33434f35133b14235935c63a04900033a6a85b801e35e, 0x1bc1bc0000385941bc00013663f6440be1480007807c83bc13600038506b06b00002102333a6a86e85b40a40bc38b3287400a400001e0bc7534a67597c70bc00000670b33a6a86e86745b468e0bc0372951fa13622c0bc00065e65f389662674, 0x5b46de68e5ea5f735e2a133480134f61565136f3601336345ff62033b34b35114236835c5dd2125cc6f612770b06b28e83940675278406b0000060231276d83947f133a6a85b81150216e80a40bc09e03406b1481bc7562ef39777f06b000701, 0x2301e6e867468e35e2a161512736809e0a46f65cc3273712126493340a40000060a43ba0a40000067f170b8307834f640c72a50d06770370d4e23140a400000633a6a86e86741064b610c7ff48583909e00000633a6a85b85aa02301e6e8674, 0x35c33a11502102301e6de68e0bc6151bc5cc6f609e74974b83d1bc00000609e33a6a86e86743ba8307847833b04e583909e00033a6a85b85aa3681483273711bc00033a2126493341480006ff3a109274483d0bc0005cd33a6a85aa5b82a7021, 0x4060a40477832024980a40002b10375dd0a40000492ac0de33a6a85b85aa01e5b46de06b36132e1253636d32a75cd36b35c0a41bc38b1c90927464295f93343531d306b00036b35c64c1d300038b02333a5b46de6e012774074915a0e51c9000, 0x6f60492ac0de02102301e6de61536f1335ed05632e5ea6d52a112709e05600033a6a85aa34b5b801e6153606e068e6f61155b45cd3685dd3480a438b2762ec7407e157d0560eb0680aa0560000aa3ce0aa00000670b70e6a85aa6e867434b1d8, 0x5635e06b5ea36b32e3635cd04900068e33a6a85aa5b806b6336f60492ac11502102301e6de35e0925ea5f236132e36334b2a75cd0a42765f93373520aa62e36e06b00068e33433764c0aa0006de09e83d74b0a400068e33a6a85aa5b806b633, 0x1bc0000066fc6fe70e33a1156a86de83d6281bf74b16346214a8397166461f03d212700000633a6a85b85aa1150216de68e35e09205606b0bc83d6336281bf6f63bb0aa00009235e33a5b46de38b74642906b00001e81160234b0560006de049, 0x6d83947f101e33a6a86e87592b77c77cc4e13172ef59b1c900000633a7e16fc6fe70e6de5ea6a85aa16346214a8397166461f002f46c5f21fe02f00000633a7e16fc6fe70e6de5ea6a85aa6281bf16346214a8397166461f002f46c5f21fe, 0x1277e11bc02f1f313a8301d67931d31d82c47c876a10d7687dc1ee8394da02f0001d613a68e75615f78c4d50bd2494401d80000060ac4904710bd7c80eb51d1d300000633a7e16de5ea01e6156a85b868e02f0ac0cf1c97db75777f09e7b702f, 0x1e100000633a6a86e867453a7c371a6e05b438b74012701e68e7273ba6df7b15908372ef1e100000671a01e4627db4945900e81bc00001e33a6a86e86741f313a1bf8301d67887ce7937c33bf1d34946df12700000633a6a85b85aa1156e8674, 0x1bc1bc00001e3344d01e100004901e0aa6196156e06370de02102333a5b46de68e5ea02f2ec1bc74915a42902f0006e033a5b438b74071a1271bc01a0cf1e11bc00000671a6e033a5b438b74012701e6a86e86747c31e10477831d34624947db, 0x8301d87932c47c876a78a10d7dc4b68394611d80001bc01e61533a6a85b85aa6e86741c913a1bf8307ce1f01f00007f17c353a3bf0646df5624667c728f7561f000000668e1c97db75777f09e7b71c90002d52d76c61ec00001e61533a68e2ec, 0x67409e3ba0321063bc1d800000601e4627db0d17590de00033a6a868e8595d65d52ab6f609e04900000602102301e6de0de0496370aa61902f2a11e15f71bc6d83941ec1f00ac78e1d84627db0d175902f00000633a6a85b85aa1156e86741bf, 0x1bc6d83941ec04928e1fa1c91f313a1bf83053a79346128f2954e820300000604928e33a6a86e867468e0ac78e8020de1f31bf8307931d87b76f67871fa1fa0005ca5b47662951f04dd28e1fa00069b5d25b35b65d533b1f000000633a6a86e8, 0x32e5f76345ff33434f33533b1425d53686f614809e38b71a2ec5907402ef12777f09e00000633433a6a85b85aa01e6e86746d809e39428f24a8322bd0f703509e0000062a101e61533a02f5ca6a85b85aa0210236e86745b46de6376191e15f7, 0x5d52ab6f60490a474904900001e33a6a85b802f6156de09e5ea1276376e002102315a1bc1bc00033a5b46de74915a42915a00033a36032e5d612700000601e6156e033a02f5ca6a85b85aa0210236e85b46de68e2a135720336f3601335d628e, 0x68e61509e5ea7da1276371bc04928e2032121c91f313a8301d67931fa1d31d853a7b71222e943c0da0490000064620ac0cf1c91c90000066281bf46221200074974b83d2030001bc33a6a85b801e6156de09e5ea7da02f11502102368e8595d6, 0x33a6a86e86745b46de68e1155aa5b802f04935e0920aa5ea32e1278595d62a76d25d53632ab33c6f61390a438b7464210e525409e0f47687990da2ef02f00066e54c0da00039522f09e00000602f33a6a85b85aa11502102301e6e86745b46de, 0xeb0da00000646c4fb7330aa00000633a6a86e86de3f483d6281bf3bb0a400000609202102301e33a6a86e86746de68e76e71938b74606b0e55f97843344100491f31bf1d60797933ba1d31064b678a04900041022b20604900000602102301e, 0x3b410673378978546e4403b84fb7801c68390a18021392125c84dd1301bc00000633a6a86e867476878418f4fb46c80210600746e3b88397801c60a12121395c84dd1301bc00001078b1390000060477837855020eb1270000060aa7837854fe, 0x10d04900000668e0490230210920a47b733a6a86e86746de1bc62810c83d3c574d2588361c90a40000106321c900000668e0230210920490a46f67b702f33a6a86e86746de0da78e80212746c0b00bc83d5bc1bc1bc00000633a6a86e86741bc, 0x7c80eb2b759b0a40001bf1f31d613a7931d36d83946fc33a6a86e86746de68e83d3d23b42580d918f7174a510d7c80a400002102333a6a86e86746de68e0920496d86fc3940a41f313a1bf8301d679383d1d30b02584973d218f0d94a57177c8, 0x7801c61ee8391394da4624642951305dd1bc00000602102333a6a86e86741f313a1bf1d67931d30a41064b678a0a40000060230211bf1f31d613a7931d36d83940496de5ea02f01e33a6a86e867468e3ba7b76f60a47e10b783c8397db10d759, 0x6e867468e0a40478307847831c946e1061d80da1278020a40001ee7b73b01d80006280cf1d31c900000602f02102333a6a86e867468e0a41bc6280ac10c3ba7b74fb0392fd4fe5391c60a400000633a6a86e86745b446c1067334b678946e218, 0x6ce24a0001f313a1bf1d678879343c1d322c00000633a6a86e867468e1272037883ba7b12e929f09e22b00000633a6a86e867468e77f0aa09e10c7d33ba7b12030000068307837851270eb8024fe12700078e0b70e51fa00000602102333a6a8, 0x6d604900000668e3ba46c7b16f601a0cf29e09e49232a1d32a400072329b29e00003856b29b00071933a5b46de41042913a2850000cf01a0477831d327600000633a6a86e867446c46238a09e25f00033a6a86e867468e1067337540b04b610c, 0x6f62a41fa1d37801c614479351d19e0eb4421fa0000c433a6a868e0a415a32a4452543557212eb1811fa00001014915a0000101e20a400002f02102333a6a86e86745b46de68e0496e00a438b15a7401fa22b1ee22c24a3b07b125f2762852a4, 0x7783456eb50680a80528500010c3bb0b35b47191064b673368e6de3104da23d02a2a141025f00000633a5b438b74076e6a86e867468e1fa46c46219974d12709e1ee49d3de7b11fa00000633a6a86e867468e01a0ac4900cf27622b3ba1ee7b1, 0x81947010e2a42a91ad18d7e172477f2aa10e00009e5151b92aa0006a86e86bb5c25c51ad6d62a90000b36a85c28195b47b16f63108405c54da2957ab2a40000b35b476e38b14c71910c1064b678a1447801c61398027337a33bb25f10e165475, 0x18f0bd7c878d10d00004935e6e02a102f02102333a6a86e86745b438b74010e1f313a1bf1d678822c7931ee1d322b3b40b710e00000633a6a86e86741fa1064b624a2771ee10e20310e00080210c0b07547331ee76e38b14c0b36a85b46e8285, 0x10e6d83946fc0492a102f02102333a6a86e867468e1f313a1bf8301d67931c910d1ee7178390d978770f2101fa80253a2e93ba2030e40490000066a86e86748306fc6fe70e5b483c48749720e1228272030000065b44dd5072951fa00022c10d, 0x6e86741277871bc7db0ac0cf10c5738372b702f00000602333a6a86e867402102f10e04922b1271bc6280ac4fb0392fd4fe5391c602100000633a6a86e867468e7b72037847832761d846e10622b00000633a6a86e86741bc3ba10c203000006, 0x33a5b402102a0236a86e867404972e5810db1ef0664da83927e1cf0490000066fc6fe02141e35e33a5b46db81180d70e6a80865aa6de5ea09202a0236e867468e02f7307b77033bb1ad72a27682771014a11f7160490000066d839401e33a6a8, 0x74605d10e25f1ee24a43d78418f46c01a4900cf7a22850490000bd7c84a528500000633a5b40216db02a6de41e35e5ea04976c71a05d10e0920236a86e867412725f83625f00000601e33a6a86e867401672e5810db0f82a33d87db10e000006, 0x6e86748301f35b402a6db01e76c71a05d10e1d310d1ee7877db58c25f3d81064b678a2a400076c0e80ba6d30651773e525f00071d71b1771770003950ba0ba00000602141e35e33a5b46db8110866de5ea02a0236a86e867404976c38b71a0c4, 0x51617204900000602333a6a86e86745b46de02141e02a35e0925ea0492a42bd72e5810db25e8390662a302100000633a6a86e813a1bf1d67932aa6748301f31d346110d8392bd0000066740161064b610c78a2aa00000613a1bf1d679333a6a8, 0x2d50006fc6fe75939f0482c80006d70480480003870480480000066ff3a16fc6fe33a6a86e872e0db6740235810661ef0160216bc01e5b42a383927e0496282a46e041e6100ad6277bd7272a048c1bb02473e3de2c10005377442a40007f149e, 0x6bc0603d235e21062739c3112d500000633a5b42c102a6ff3a17f16a86e86740230db72e5811ef0160216bc01e27e0496282a46100ad6277bd7272a02c82d52eb1720b73b42c80006bc55c5162a12386243a94be2eb00033a5b402a28e02423f, 0x5cc6c66422e42c10006d72d32d30000066d83947f170b6fc70e33a6a86e86740230db72e5811ef0160215b46de68e3972c102a2c87178390d92eb70f2d52ed53782b2137102d50007f170b6bc0ad62762431121070d2ed00070c2d52d500070f, 0x6286f62c85ad24918273e21d2d23e27c718f4d52c10006d94d12d20000060216bc33a6a86e86740230db72e5811ef0662d54fb0b77f11726ff3a170b5b46de68e5372a435d4282a32c128e83959c5bd27e6f64a97ab3c52582f74aa2d32d217a, 0x66703b66879e38867366922f0b639e51649e17403b0003a329b29b0002a06f66c303b67029b66b79e6c029b00000633a6a86e872e0db6740235810661ef0160216bc01e5b468e6ff7f13a12d54fb1720b72c16e041e6100ad6273be4046244c5, 0x68e18218d44f5ad34b0790000060210ad6242c138b33a5b46e074062701e61041e6a86e872e0db6740235810661ef0166bc68e4fb1700b729b3be03b2290791d003b0006c70790790006de3340791891b607900066e03b03b00066466666a6c0, 0x7bd6242a054472703b20f6cb0f61020d911e4fd3947244946df0790b60247db7fc5fc5982ca03b0000100b60b600066e0b60b60007ee2a166666a6c071c66879e38867355c17449e0b61e74354b351519425825d4ab0b60000c438b33a6a86e8, 0x2a43a107900002333a6a86e86745b46de72e5810db0662c176c38b71a03b35e09274606b5ea10e02a8030e503b0000062c176f38e6606c671a71971e38b76c33a6a86e872e0db6740235810661ef0160216bc01e5b46de6e041e6100ad627740, 0x4b64a12773cd4da1b63101020004fb7a376f38e1706db6e05373bb0e61b600076c0ba25f58c6df1336e219400033a5b46de02a8030e51890006de5ea01e1251020565fe1740006df1330b66e21020003950b60b60003ad23b0b60005376bc26d, 0x74609271a01e33a6a86e86745b468e10276880379928e09e7db42458c31025f3d810200000602139b3a907935e06b8116bc53735d6de5ea38b7460926606c671a76e03b02301e33a6a86e86745b468e0e502a08605d5fe1941023d81067540b0, 0x74606b35d07917418906576805d0e50650001021ee02139b3a90796de35e5ea06b38b74609271a03b02301e33a6a86e867458c2ef25f6d33d80651770b00073e54a919406500039524d19400000602139b3a90796bc53735d6de35e5ea06b38b, 0x1020002a071a71971e76c3b47a011e3e27ce6cb74d4ed20f0e500000633a6a86e86747330210650ad62438b5b46e074062741e76e03b6bc02368e19974d8231ee3b07b129b49d09e06b00039b3a938b0216bc33a6a86e86745b46de35e092537, 0x1741770991020000100990990006c71771770006de0247db3f81770000064613ba72702417400000633a6a86e86747330216bc0650ad6246275442a038b5b46e074001e61041e71a03b02368e0e57a15902ef0e88234947873ba7a009e7b1516, 0x210650ad62462741e6e003b6bc02333a6a86e86745b468e8212fd73306b3ba6f610229b5ad5bc21d41828e85938f29118910200066e1891890002b459518900000633a6a86e867473306541e03b06b3ba38b5b46e074001e021610023102461, 0x3941e36cb38b18d6de5b476c6bc1946277946e01d12a06247400f718211e1b64a232d7c90b64941940006c74cb1b60006bc76e6606c63cd7241817216a86e81321ee6745b438b13d35e0925371c219435d7994247b61940006c74c6194000006, 0x6a86e81321ee6745b41126bb80f7887b67991120006a86e86747336606c671a71971e3941e36cb7241811321ee5b476f38e38b1947887407996e07b635e4fd81111211200068e6a86e86747241817212541ee7ee7b10b07546606c671a71971e, 0x1940000061020210650ad62438b33a5b46e074062741e03b6bc0236a86e867468e1067540b04b62771327b129b6cd09e13200000633a6a86e86740b076f38e6606c671a71971e76c68e40420f6cb0f60d97211122543de13200038b68e72418d, 0x6275442a038b33a5b46e074071a03b0236a86e86e767468e7b16f629b5ad5bc21d41828e09e85938f2911941d118917a0eb49a3a02f926a7a05181ee49e3241a21d100071a0f11c249a57d0eb1d100071d30f1c20001945e01940005dd5e137d, 0x6276bc29b7b113222f1025442a038b33a5b46e074001e61041e6a86e867455f7a10e54b317714e23b0000061020216bc0650ad62462754438b33a5b46e074041e76e03b0236a86e81d13f43ba3c61997a04a15197a122f0000216bc0650ad624, 0x1a20bd1215231747a04940e50006e76740b81a224d4a02f91a200000649232a47124d0000210650ad62468e6276bc29b7b113222f5442a038b33a5b46e074001e61041e0236a86e86741ee1821770e57a159059b7bb0e50000210650ad62468e, 0x33a5b46e074041e76e03b0236a86e810213222f0e53f43ba3c61997a055f3e27a10e500033a6a86e867423b7550e50e50000210650ad62468e6276bc29b09e7b113222f5442a038b33a5b46e074001e61041e71a03b0236a86e867429c2c40e5, 0x41e02303b3f40216bc0e50b70ad6246275442a038b5b46e074001e61067406b5197a00b63b01064b627706b00038b33a5b46e074071a01e6a86e86de68e1ee1825981b90f75a14a21b60e80b64940b60000060216bc0650ad6246275442a038b, 0xb600000606541e03b33a6a86e867406b7547553ba06b00000633a6a86e806541e02303b3f40216bc0e50b70ad6246275442a038b5b46e074001e61071a71971e67468e06b3ba73353a7a00b63de25409e3a14621c006b00000633a6a86e8065, 0x1d106500006b33a6a86e86747541d17550210650ad62468e6276bc29b0e50b72a038b5b46e074001e61041e71a71971e76c03b0234de20f6cb11e1020e80995891770990001744941020007192fd06657d1ee2ac03349232a0b60b60000ab41b, 0x6102a10236a86e867483906b7590f77c74b34b918f09900041e6de7db0245f742e1e122706b0000216bc02333a6a86e86745b468e38b0656e00ad6277406242a05440e50b706b7b16f629b5ad5bc21d28e09e8596c819408e0b60996cd55f0b0, 0x6a86e86746de1720b731170d50d71009948762811e3e27ce79370f78418f1227112ed71340f4e541219a02e6df4d53e65fc7c72720b64a40990007050b60b60003ad15d0b60000656ff3a133a5b435e6e068e6f602179c5ad73e6bc6274c501e, 0x83906b0395507590f706b0006ff3a133a5b46e068e6f65ad73e41e7b701e6a86e86de0915980f77597db0245f742e1e12270e50000060656ff3a133a5b435e6e068e6f602179c5ad73e6bc6274c521d01e61041e2a17b76fc6fe7f170b03b023, 0x4660990000216bc62435d5bd5ae33a7ab7946de5ea06501e6a85f981133435258e34b6035d55cc5fe35534a5c836037262f03136903100068e6f60657b76ff3a10216bc02301e33a6a86e86745b435e2a179c6e06106275ad4c573e0990910e5, 0x3fd19d03100000674d83a7870990005ae5ee32e0350000216bc62435d7946de5ea0656ff3a16fc6fe6d839401e33a6a86e86745b428e7db5ae0316db0bc0b074d01f83a73b73e7695fa81060657e28b0990460350d52e565101f00070e1db75a, 0x6bc01e4617db01f35e2a16106274c57597cc75a46601f00000668e6f60657b76d839403b0216bc01e33a6a86e86745b46de06b5ea6247946d635d01f0440350990bc6db02a5f981103179555b33435334b32e2b76536035fe38d1de15c6df4ca, 0xbc83a06b0000060656fc6fe70e03b33a6a86e867403175475579d82714a71664670f0232c468e6f67b77f10216bc5b435e2a179c6e06275ad5bc4c521d2ce75671129131185909128e06b00000633a6a86e867403175575468e6f606503b021, 0x1d06d035120a1423563595c81481506336b65fc16b18b01f00033a6a86e86740230312c468e6f60650216bc5b46de01f06b03535d2a06245375ad5bc4c56e021d7562915d285963332e1e15fb60334e01f00033a5b402a0650216de06b624794, 0x3511423561506a85c81d06e86e76106d020a3591486b616b18b5fc5dd41e01f06503b02367479d29528f53b03128e83975206b0000061e53ba0477834e80310000216bc01e33a6a86e86e75b46de68e6f601f5ea5f735e79c33480134f610627, 0x5ea35e6276bc5b45f733434f01e8013511423565c83591486b616b1501d06e86e76106d020a18b6aa5fc6ac6af6b30654c501f02303b41e3f41e12a10d05d67561367c709575942e2270d00006de33a0216bc5f73345ea35e6275b434f01e801, 0x66de33a0216bc5f73345ea35e6275b434f01e8013511423561506a85c81d06e86e76106d020a3591486b616b18b5fc41e01f06570b03b0236740d033c4060e57831ee8394dc4630eb0d000000670b7524067840e500000633a6a80216de, 0x35120a1423563595c81481506b616b18b5fc6ac6af6b306b0d028e8310f775903022742e06b00000606b33a6a80216de5ea35e6276bc5b45f733434f01e8013511423565c801f06570b03b0236e86740d00322ab15f40c07c7831ee8397870d0, 0x3f428e0656d83940216bc67468e0ad6276246332a04c58312c270471770770317c3de7840073ba0d000035e5370bc0bc00000601f06503b0216bc02301e33a6a86e86e76746aa5b46de5ea5f735e2a133480134f1e141e6106271d03f46d04c5, 0x5e035f36961862e3520d000000606b32e28e01f0656ff3a16d839403b0216bc02301e33a6a86e86746de68e3f40bc0ad6270d06242a04c51e18316032c22b734e7177592246fa62f0a54302523de7840073ba0a500000633a6a86e801f02303b, 0x3536f95fe65143843912364d0d03692b262f62e09b64571664670f10214852204e0b046109b00000628e06503b33a6a86e867468e03917c1327037301480000cb55b1320002ae6d83947f133a6a86e86742c21de7113255615978211020005cc, 0x1394642f90f151f09b0000061c67831393ba4644b61020000108340d00000063402917567807c84630a500000633a6a86e86e701e06b32e6376d028e0656fc6fe6ff6d803b0216bc6745b46de0cb0a541e6db35e5375f96023dc05635d334352, 0x9b5c85d228e01f06503b0216bc0236e86745b46de02a2913f40310bc1306e00ad6270a56244c514800000628e01f06503b0216bc02333a6a86e86745b46de09b02a3f40bc6e00ad6276242a04c50a55ca2950310d003215f1361023bc0bd0eb, 0xcb09b5d201e06b32e63701f0656fc6fe6d83940216bc0236de68e3f40bc0ad6276242a04c55662c22b76c670471770770315015d16b24f0f417c52b48762814800000614418f3bc3b010616b0000330a275615d00000613604a15000033a6a8, 0x35e8110866035fe3526510215373530566bc35d5bd06b0356a83dc43843918868837236012362f64d36909b00006b01e33a6a86e86e75b432e6376d009b14841e6db35e5f90563525fe65168843818843905600000633a6a86e867403b28e148, 0x3de14800038f6a86e86745b40a50315d25d62ab1230000067547553ba0bc00001f06503b02102333a6a86e86de09b3f40bc09b00035e06b06501e33a6a86e86e75b46db02a81180d09b6d06d36376fa76357309b0006de01e33a5b46db5f9334, 0x5985222f825217716b00070254e17700033a6a86e867403b01f09b41e0bc0216bc0ad6240656274c52a00233f401e61005606b6d83945b468e1257592b72dd7c77170e51501f114855f2912925d616b0007f11720b73ea4b918f150000039768, 0xad6240656274c52a041e6e006b01f6d839403b02301e6a86e86745b468e7047177070e579d16b2b77597db0a50315d629203100016b01e0216bc09b6276de0ad6241e160334e63033a6a86e867403b01f41e0bc0654c50233f46ff3a16d868e, 0x3100000602109b0ad62403b6bc0656274c506b2a001e61033a6a86e867401f41e0bc0233f45196280de6d83946fc0310d970f21013c05638f6e05b47595a17db0b62ef7bb0a54c417718f78010203100070c50417700005633a38f0216bc09b, 0x6bc09b0ad6240656274c52a033a6a86e801f02303b41e3f401e6106e005606b6d83946741238397db7592b77c714815003103100033a6a86e867403b01f09b41e0bc0216bc0ad6240656274c505606b6d839468e0312b75981ee7300e516b79d, 0x57e6376f968963436068b32e5bd5cd68d35602100000633a6a86e86740230216bc03b0656d87f139401f06b09b41e0ad6273f46242a04c50bc0310561ee8391847877958318232b755f4c417201f0000bc7f114801155f1720b73ea056000021, 0x6a801f6f501e6e86e76de81e6797396446376411af36303b00002133a6a801f5c26bb6e86740231ee22b22c01103100000633a6a801f5c26bb6e86741273ba2032aa13a1bf1d679302300033a6a801f5c26f501e6e86e776d81e6792261886d2, 0x7f170e5c26bb5b42a31f28020600711fa4047511bf76941f23403b00000683968e2491ee7f133a01f5ba6a85c26f56bb6e86745b46e034003b02301672e58139604e0661f24da78e0602913b440482418f1bf1d60eb4d53b841f11102300033a, 0x3100002101f6bb33a6a86e867403172e5810db02327e5501cf0230000231ee33a6a801f6f56bb01e6e86e767472e58104e03b76806628076d67901b22608b2c502300000633a6a801f6f56e867472e58104e6d83946fc68e7170d970f8391ee, 0x70e02133a01f5ba6a85c26f56bb6e86745b468e0237b76f65c580f7ab28e0440311277872912951e583682720e02300000602333a01f68e6f680f28e0446a85c25c57ab6d67b76f56bb6e86745b401672e58139604e2a31f23be2958021f34dd, 0xcf0350392fd24f51d1440bd3bc02f00070302333a5b46db41e6de68f69301e5f93345f76f869581180d02a6a801f5c26bb6280ac0cf40055f7622a003503500000633a01f5ba5b407f0216a85c26bb6e86740477831ea40a5dd083031000006, 0x3345f76f869581180d02f72e5810db39617806604e1f23c525878e80206011a53e3b817a02300000602333a5b46db41e6de68f69301e5f93345f76f869581180d01f5ba07f02a0216a85c26bb6e867468e2bd02f1ee7307b71360311bc6280ac, 0x1e5b46de6db02a5f910e3345f703100000601f6bb33a6a86e872e0db5816740210661ef1f278e39602338b01e5b46de5ea5f78017401cf30357e63402f00000602133a01f5ba6a85c26f56bb01e6e86745b46de68f7f102341e6db07f6935f9, 0x6602f01e80374010e01e00000602376c02f0f803101f6bb33a6a86e872e0db5816740210661ef1f278e3960166606c671a5c201e2801cf3034497e16d66d26d357e63715e2db49457704301e00033a6a86e80db58167402172e06602371a76c, 0x84c03500000602368e1b97247b101e38b02101f6bb33a24a11218d2a903100000601e0230c402133a01f5ba6a86f56bb6e86745b468e24a43d78418f80346128e09e80f6f63ba24f07f02f00002371a38b76c02133a6a86e86745b472e5810db, 0x633a6a86e867401e01f6bb02112702339b6607ee8361bf1d652503500000633a6a86e867401e01f6bb02112702368e7b10318360351d603100000633a6a86e867401e01f6bb0211275ba5c25b48363ba1f313a1bf02a07f7934da40a28e083, 0x1f6bb02102301e02f1ee12703173305d3ba7b10af06601e00000633a6a86e867401e01f6bb02102f1ee12702376f38e6606c671a71971e7325ba6f55b468e03103525409e7218260f62916cb8240701e317a0eb5994637541c683678d031000, 0xb371a71971e07b3396bb6bc00c5ae2a035d62479e0534213c574d05c01f0217ed23320f46502302f7a07a303101225829803500072e0db51603100000617002f00000640402300000640602100001e00640501f00000668e33a6a85b46e8674, 0x72219b09e0006bb6bc6276606c679462479e2a03020b300c6e701906b0bc05c04f7841ee72d15118205309b0f77a14c406b00066e14009b0007197ed72e05301f06572d3de1b706b00001e7900650000061ef05300001e10003b0006606c66a8, 0x1c01209e72d5ed0a504f3de32b7ed76878479a0de5f602f3320b52040f806b0000cc0f80f80000384f30f80000067950de00001e2b60a50006606c60b371a71971e76c6bb6bc00c01c01272d04f3de7ed76878409e02f72420f0d96cb09e000, 0x39b3a96606c66a80b371a71971e0e138b07b00c6bb06b1070ae2536e705c3a13900197842561e304f6cb15109e0922a47463e206b00071a76c6bb6bc7946276242a011e48609e0000356a80b371a71971e07b3396bd6bb6bc00c03b79462706b, 0x6bb03506b74d0f805c01f7386830ae34c03b10079472d0a503500001e84e10000039b3a90b371a71971e0e16bb6bc00c3c574d05c01f7ed0ae03b79462730206562413472d4394386d06e70122584ac2987fc02f7f420f2616cb7210f60f8000, 0x10264c36629036e7a764f2e30a972410e1ba11100001e75d10e00001e5c91020005cd17e36e64c0f800035934664f0a50006a872d6bb6bc6272a07946240b371a7f302a05d48d4347b47a03df0b706b00039b3a96a80b30e171907b3396bd00c, 0x13406b6db1117381234396e74386d006b0006e86bd6e30dd01c1125db16133208860760634f12300001e5ab1120006a872d6bb6bc6276606c679462479e2a003538b07b3396bd0886db0405ed6ab57232b2995f676533234e34f3365fb0a50f8, 0x25603535e53706b35d03500001e3ab06b0000356bb39b3a903b2533a12561006db0886bd7940656245db33260760634f0350000353396bd6a86bb03b79462406b1000650886db5db33260760634f03b0006bb3396a803b79462430262703507b, 0x5cd35617e32f2a06d839464c64934e1770f862d6fa2dd7590f80005fb63034a3366071770006d83942ad2e375617000001e26016b0002552563a91500006bb6bc35e53703b11235d10a11100001e5b903b0003396bb6bc39b3a903b2533a1, 0x6240651610356d83946fc0d970f6271ec2a070b07b6a800c0f834f7656072992cd08855f1722ed18418802370d78419419b3ea71018a6471a200018b75119b00018b20219400070e18b0001773111880001770601840001771721720007f1177, 0x7b93307552cd8580211af00003570770407b6a86ff3a133911106515016b6bb6d83947946246271ec6bc2a03026bd1617386ab33e74e1705cd17e3561a233714b60464934f1af00001e14b14b00001014b14b0006bd6ab6bb6bc657339111794, 0x8231b90003395cd35617e6a86490f83320f80003391110656bb0356d83947946246271ec6bc2a007b00c82534c7666c66475ec7b918a3302cd0e58581b60003391110656bb0356d83947946246271ec6bc2a070b07b00c7077041af34c7665ec, 0x7591a20006bb3391117946240650351af70372a7101b616133e6bd6ab6bc65707b6a86ff3a115016b6d83946271ec2a06fc6fe00c1700f834f7656042993321a26077334b12631481ee14f18a1b90661ba7166470ca0f80000064611ba000006, 0x1d00000356bb3391117946240651af70372a7101b61610f87041986bd6ab07b6a86ff3a115016b6d83946271ec6bc2a06fc6fe00c7656072990882633de1ee14f18a71664610370f0bc1bc7111b918855f1c00000067871bc0006d83946fa2dc, 0x4c40a900001e0066821c00000353391116bb6bc6272a06d83947946241ec1af70372a7101b66576a806532f0f86c61a21611c034f33662d0a90a90006a86ff3a115007b1d034e0a563064c36e64f0a92841d10a900001e7611d100032b33062c, 0x2810f800007b0356a86ff3a133911106515016b6bb6d83947946246271ec6bc2a03026fc6fe6bd00c1af70372a7101b61617386576ab0f86c67041980a933714b5f61d05ed0882633de1ee14f18a18371664610370f0bc7111881c055c13c2b8, 0x6d72e81af00003572a7106bb3391117946246270653370a91020a50f86ff3a13321d05ed2636bd34c6ab0886a81506d83941ec6bc2a06fc6fe07b00c7041983de1ee14f18a71664610370f0bc71153018814b55c16b0006d72c014b0006fd, 0x16b1b674d02129955f2ed1840230f80006ff6d85301b641f5191841b60006fd2691b60007552cd02116b0006bd34c6ab6bb3391117940653373321d05ed0886246270a91020a50356ff3a16d839470b07b00c2630f816b1af5307552cd0210f8, 0x6246271ec6bc2a070b07b6a800c3373321d05ed0f87f30546057666c60867b916b0f80006bb3391117940653373321d05ed0a91026a80356ff3a11506d83946246271ec6bc2a070b6fc07b6bd00c34c0a50886ab0f870370774e7040d91af70f, 0x3c35910640020001770640640000b074d4661ef0003ae2431ea0000384991e10003590a564e3361b60003391110656bb0356d83947946246271ec6bc2a070b07b6a800c5ec7f30543307666c67b985816b1af0003391110656bb0356d8394794, 0x66839267270a7dc2355b34063390640006276bb7946240653571b63516bc34e00262d38200200006532f34c6276bb7946241346d83941ec6bc2a06fc6fe6ff00c6045f634f33662d0a56fa75975a7cc39f6281161e10021ea1ef53041f268184, 0x6d83947946241ec1af34c6576a806532f0f86bd6ab0a91023571b634e6043361d035162d1a25ed6ff3a115030270b07b00c16b00211629918a0216471947100020000e523f29978406411600000601e0640640004056c96706c46c3388420664]
private def sub_c_0_7 : List Nat := [0x1e73d1af00035935735134f64e0f80006bd5db33260660734f0a90006bb0356d83943391117946246271ec6bc2a06bd6a80650a91023570f81af34c6576ab32f1b634e3516043361d062d5ed1a20886c60020020000353391116bb6bc6272a0, 0x20356d83941ec6bc2a06ff3a107b6bd6a815032f1ef5db34e64e34f3365f76306fa2dd7591fa00001e73f1ef0006bb3391117946240350025f73707606ff3a107b5ed32b0a960633265062c2623370a65bf1b66db1e10001af4302511b6000, 0x6bb3391116277946240f85f70356d83941ec6bc2a03701a21e16c61fa1e10006bb3391117946246273593570023026bd6a81fa5bf5bb5e26e73413496d063b81a7385db20233265165334f1fa0004384392020006bb339111794624627359357, 0x2035bb5e281a20436a6a77150d70d962c63871670437718a1b863b7140a70f80006bb1116277946240f86505f735900c5bf5e281a36a63f62c0a61b60b03f43d50fd2040003323371d02030006ff3a11ef1505bb5e281a34134963b1fa000002, 0x7b6bc00c5f760636233262c6506490a63773561b65e20b03c574d2583f434826458163b09a1d109a00038709a09a0000026bb3391117946246270356fc6fe6d839407b69c6a86bc3573590f85f71e16576db1fa5ed60632b33260369f6a27f7, 0x508432f714f0500003c53f41d15811e100063f5ed6fc6fe63864d6a736e7f77264d079d09d3701b80b03f41bb7bd11e3d41b80001af42e0f41b800064a64b3481b60006bb3391117946240020a981a63f5bb5bf6db5ed32b0f8102302627035, 0x1020356d83946271ec6bc2a030207b69c00c5bf5bb81a6e763f6d009a35134f37465114220235668369f6a21b63321b80501af0f45812511e10e505679d0500001ee14f65b1871224af1e10000061221220006db3c573b3f41e17690db58172e, 0x34b02114200068320265134f6036533320f20000026bb3391117946240356ff3a16fc6fe6d839470b07b6a800c0a96db0501501af0b074d73b05c01f3a976919b72a70d71009a10317f0500001770f209a0006bb3391117946240020a96db0f8, 0x1c6fc6fe6d83946c670471119b22a09a17f71010317f0001ee14f2981b81e10000064da1b80000500880026bb3391117946243020356ff3a170b07b6a800c7421ef73e6e70f41505816d00bc0f234b1420e578414f65b1184a20f71b6000086, 0x351af00c3c574d25870b02183a1e14ac0b005c01f17f2ce0f81d10135db3326d83946271ec6bc2a06a813c2ed2103ea55f20408908e82129824c20a0ff0e364d0520120001772f620a0006fc6fe7161fa74f20400018b14a1fa0006e86a80dd, 0x1117946246271ec6bc2a030270b07b6bd6a800c0500881b66576ab0f26d06e710701c1af32f0b074d02183a0120234650131846282887c37594667cc0120000064e40130006bb3391117943026240026bd1b66ab0f26d06e710701205008807b, 0x74d7b91af02a0020006bb6a80121003391117f35ec3306bc79462432f45d0356ff3a11500028046d83946271ec2a030270b07b00c1420f26036d03326e762e3364b00507b902a83a1af0520002ce80d0bc17f01f0500000026bb0356d8394339, 0x4b61060f20f80000062770f200065b1864af0e30000026bd6a86bb6e40121000352415bb79c05208900001e79705200001e84d03500001e4140120006a86bb6bc00c33907b0356d86ff3943a11117946276242a01ec0020121007f3150052755, 0x1e1e61b600000c74d7840020dd6e70196a86bb79c35e5bc5ad6272ea6d00f83410885bb1342027381ef0f45812510e33b04b61060f20f80006a879c6bb35e0025bc2ea62700c74d7840dd6e70191007f313476602a1af0f45812510e33b0, 0xc7830477846bd0f803b1126241b62412900f05811e11e61060eb21d22422b1d80280f80000063bd22b0000064dc2240000f126a2f90bd0eb7c851f21d0000064e81e60000064631e10006bb79c0f06bc03b11223135d10a0f000001e0f00f0, 0x1170e30000890020dd6bd6bb6bc0f80561126241b62410ad0f05810200560006d83940890f800c74d7847550020dd6e70196a86bb6bc79c2a135e5bc5ad6272ea1ec6d07b93410885bb1342027381ef5810f42510560e30560000020dd6e7019, 0x601e76602a4056f66e47df22f0001005bb3411170000890020dd6e70196a800c6bb78474d0560f879c35e5bc5ad6272ea6d01171005bb3410560006a80b372d13420268308604f3de5811170000890026bd6a81120e324172d0f800001e, 0x5bc2ea6d06271171342026831422350867386bc00c0db72e83f83c1221723ea23b0006613af28d2350000560890020dd6e70196a86bb6bc00c7190b30f879c35e5bc5ad6272ea5446d011772d13420273868322f08610104f7a05811ed0310f8, 0x9183c1220232292ed1bc22f05600008900279c5ad0560f870b0dd6e76a86bb35e5bc2ea6d06271171342026831422350866bc5442a16fc6fe01900c23b0bc3f40114871486284a151917223b00008900279c5ad0560f870b0dd6e76a86bb35e, 0x72a6576ab5ee71032f32c1225fe6d28516d008823b0020005b46bd7386ab5f634d33360733665667e68167f23b00001e2c61220000f870b0560890020dd6e76a86bb6bc00c79c2a135e5bc5ad6272ea1176d013420273868308614223523b1ee, 0x46d24300001e00640823b00001e82a1e800001e1e81b600001e74811100001e8090f800003b11205610a35d08900001e5c10560006bb6bc6a86bd0020dd6e70890f86ff3a10561126241b62410ad0f035d6d65812551110203a9769155766299, 0x6f01110006240ad6bb0f80120351110e372d0f80000026e80f86bb6240ad0351115810126bc6d635d11200c6d86fc6ff0f03946fe3a10202551b62993a976972a7101e81227162048511fa19b02966d70f23b0d93974c9754755243111000006, 0x6d0002360532600000062362360000102362360000064644dd0f125f00001e5dc25400035811269134625300001e69024a00071a71971e1125b41111e82095ca34524306d03724906d0000064dd24900001e00640d24300001e77b1e800001e, 0x26900081920c35a5ca2640005b481981a20c0000260120e335e15600001e7ac0e30006bb6240ad39b3a907938b74671976e0020896bc6d611203b6e86e701900c0e323b1ee7b615679306d74124a6ee25320c25424303625f1e658172e290260, 0xc72e11925f1b913057f4830e60790000f806d6f624a26d6bb10005a6240ad26939b3a907971a6bc6d635d11203b0026e86e701900c2332992901d481f05e0400eb2cc48905e0002fd05e58605e00001e79626d0000261566f681926435e6ee, 0xe42c306d70417c70770307900001e74306d0000f86240ad0026e86e701900c06d26905a6f624a6ee2642530b325405e0790471b882613e05e0000026e86e701900c0792605818260e61b90790000061320e60000e10026e86e70196bb6bc, 0x8911203b6e86e70197662905b403e15058117c24a70326d7071327042c303e0000063a71320006240ad6bb05e6ff3a17440f86bc6d603e4160e403e0006bb6bc6246d60020890f805e0ad6ff3a174407903e4166f62646ee11900001e03e03e, 0x8905e11923102002000003e6bb6bc6246d605e0ad6ff3a17441d40020890f80791126e86e701900c58117c0200e670324a1ee70726d5d309f13203215f13621a02000000613613600004400106d1d400001e00100100005e6ff3a10f8002624, 0x58179c48711e70f6285ad5bc7716ff3a16d839470b6bc5446e701900c03e1b609f41d25576919b70d18853a0910e61d81ee0f80811443b21190000067a40f80000bd0eb7c851d0e60005b405e76609f00001e7df05e00000683103e000002624, 0x6275442a100c0915b405e09f34c7b90cb0910000060cb0cb0001196bb02035e6276fc2a16fe0026e858179c48711e70f6285bc7716ff3a16d839470b6bc5442552ea7690f40f719b70d18809151c2ef0910006bb02035e6276fc2a16fe0026e8, 0x28179362803e0000063bb2810000064e527700070632226400001e3dd26000001e00421a0006ff3a10026e85816bb6bc02035e6275442a16e701900c17c7037077042c384303e15011907056903e00001e3f71190000026e85816bb6bc02035e, 0x2a10026e86e701955f5a11b60291753f44a228d0000bc0cb02928b00001e5b328400009103e6ff3a16d83946fc0026e85816bb6bc02035e6275442a16e701921a6c86f62561022547033567075cd7042601702e30d926470f5631721842ed277, 0x913020f403e1500658432840e40f728b28d18870d50d71028e2a92ed11e70f03e0006bb02035e0026e86bc00c1721842ed3b170f1ee1827502a475578474d4a22a900001e0064fc2a400000628e28e0002b44e628e0006bb6bc02035e627544, 0x3e04d6d83946fc5815446e701962811e4a452b70f1821a83f419b3ed76928b23028d0005b469b07f07e5d228b0006bb02035e6270026bc5cd17e35625409100001e04d04d0006ff3a103970b6fc0026e85816bb6bc02035e6275442a179c00c, 0x75a6bb02035e6276bc1881841726d83946fc79c2813b12ed1ee18270f3b70d904859a5ed34b04800000228470b6bb02035e6276bc18870d50d7101846e80f403e04d03958128d2812a928d00070b6bb02035e6276bc18870d1841720026e80f4, 0x291bb62811e79370f2ed19b28e76928b23004800000228470b6bb02035e6276bc18870d18417203e04d2316d83940396fc6e85815446e701900c28d04862811e79370f2ed19b28e76923028b0233f47844a104800000640728e0000026e80f7, 0x16b00002079c6bb35e3026ff3a170b6272a16bc18870d50d7100480652561507035b475076634c70f2ed2004ee04800070b6bb02035e6276bc18870d18417203e04d2316fc6fe6d83940026e85815442a179c6e701900c2840487547550bc142, 0x4803e2316ff3a16d83946bb6bc02035e6275442a100221a6c82561022547033567075cd7042602e317056326417000004803e04d2316ff3a16d839403970b6bb6bc02035e6275442a179c00c0652561507035b470776670455f3f216b80d, 0x1e00516b00000203e23109126004d6ff3a103970b6e85816bb02035e2a179c6e701900c04816b2841701505bb28d0eb0692a97831423f23f979d0210480000063bc2a90006bb6bc02035e6275442a179c0026e86e70195632af1360a328d, 0x196d86fc70b6ff0393943a103e23104d0912600487715bc16b3792551342ea1703a976972a7102b47560a321e18418870d19b70f11e12b3c903e0000026e86e701900c28d0a30eb7bb31f2a978321421e50c21e00013604c2b400001e5d1170, 0x71971e76c02035e6275440026e86e70197a011e7936cb28e20f21e0006bb6bc0b703e7a10026e858102035e6275446e70192a93c97937a012b0006bb6bc02035e6275442a179c0a304b7a70480000026e85816bb6bc02035e6275442a179c6e7, 0x3e6bb6bc02035e62754479c2a10026e86e70195811367a738b00c7715ad34128d56317a2fd0eb3b27b474109f2b60000026bb02035e77103e71a38b6e85812a16e70196bc00c7a10b712b10621e3b148d74109f28d0006bb6bc0b77a171a, 0x28543b6c12843a106525612b0000026e86e701958113603e6606c671a71971e38b76c6bb6bc02035e6275442a100c56317a2fd0eb3b22a91ee7832b720f6cb11e0d94857247b61512bd2c000001e0042bd0006a800500418d0040000064fb2b7, 0x912b677129b7b17b64b912e00003e76c6606c60d972438b0026e85816bb02035e6f618e10009e43c7400265b42b600003e39b3a971a71971e0026e85816bb6bc02035e6275442a179c6e701900c2b63022c07a10b712b21e1061212814353c6, 0x12e00000c0026e86e70191066bb6bc0b703e7a171a71971e58102035e6275442a12857a012e6cb20f2b62c10267845b43b402a6db48d12e00000646c2c10000064622b600002003e0026e86e70196bb6bc35e6275442857a000c1060e179c12e, 0x6bc02035e6275442a16e70191e14857937a02c200003e6bb6bc02035e62754479c2a17a704812b6606c671a71971e0c438b76c0026e85816e701900c10612e14418f1b31b47240d96cb20f2770268595d27b67b043d1281b06333021211a844e, 0x2035e62720f12e0b77a154479c2a17a704839b3a976e38b14c76c0026e85816e70192c83b87a011c7934a52c627a37a1702c800003e76e38b14c76c0026e85816bb0202a16e70191441b34692c611c2c80000064732c600003e0026e85816bb, 0x6bb02035e2a109f1f07b42c200001e1f01f00005b434c3401f01f000016b21a6f61b400003e6bb6bc02035e62754479c2a17a704812b6606c638b76c7a10b712e2c20262c86cb11e0d93b87241b412e00003e6606c671a71971e1e33906bb6bc, 0xeb00c2fd17a03e0c45816bb6bc02035e62754479c0261b47b64437b031f2c23022ca2c84404a57a02c20000026e86e701931f2510eb00c2fd17a03e5816bb02035e79c3026f60f47bb2c820c54a5ca3c51a14a744226a2ca0007bb42b2c8000, 0x71a71971e76c5816bb0202a16bc05a6f620c5ca2c62c20f311c2544692092ca2ce0f111c00000601e5062ce0000064712ca00001e5d92c200003e04812b6bb6bc02035e6275442a179c0027a712e5632c229b77109b05a12e0000026e86e7019, 0x71a0026e85816bb02035e6272a179c6e701900c04812b12e2c40700261b47b611c5bc05e09f2d31f02d51117b248d7b07330b00072512de80811c00001e6ef2d500001e7aa2d300003e04812b0026e86e701912e0700265b47807c876e38b14c, 0x72d04f0810882c028d12e00002079c5bc71a6bb35e6272a10026e86e70195b405e09f2d32d511134c0a77b20a148d0180180006bb02035e5bb71a6272a179c0026e86e701900c6f66e45bc05e09f2d35b42d511134c7b248d3a010612b00003e, 0x3e51a828544309600038709609600003e11c12b0026e85816bb6bc2c07a10b721e3b12dc0006bb6bc02035e6275442a179c0026e86e70197a71f078028d0000cc4f71f000003e11c12b6bb02035e5bb0026e858179c6e701900c5bc5ad0180b3, 0x28d0965b412b0026e85815442a16e701900c06a0a157d2d55d27a10b707f2813f40bc01f7a04a17840960006bb02035e11c5bb03e72d2dc12b00c0026e86e70190b358104f79c12e3020f40c46bc6275442a108106a0a15ed57d0967a10b779f, 0x6cb2a920f7831c614451d3b22fd1ee2b711c00003e39b3a971a71971e0e10026e85816bb02035e6276bc11c5bb12b12e2567210f66cb20f0962c00b721e28109600003e71a71971e6bb6bc02035e6270e139b3a911c5bb12e2567210f66cb20f, 0x1342ea04f2c12512f50f42ef3f174d54a2c000039b3a92562fc7212dc0000026e86e701900c12e0aa3b27830eb12b2c000017a14412b12e0000064fe12b0000026e86e701958113603e71a71971e76c6bb6bc02035e62754400c7a011e21e0e6, 0x6e85816bb6bc02035e6275442a179c6e701900c2c020f6cb0f67212565ad0180b372d04f43b08828443d48d18f2902dc2c000001e76b2dc00000209626009103e6e85816bb02035e6272a179c6e701900c2812b67a37b62c02dc5bc5ad0180b3, 0x5442a179c43b02728448d06533e2c063d2c000001e75e2c000000209626009103e71a6e85816bb6bc02035e6275442a179c6e701900c11c2c01000654862847b62de5b40b343b04f11c00001e7b52de00009603e39b3a971a71971e0e10c4002, 0x1900c3f40bc04f05c1ee1517842e54a17a12e80000064db2e500003e00209611c0320335d20b32606bb02035e6277a95c87196e85816bc00c2c03c605c08d0472432c00000960330022606bb6bc02035e6270325c835663c03e5d20b317071a, 0xc53f108843d43418f44328511c0007220c50c50000cc4ef2fc0006bb6bc02035e6275442a179c00c75578474d5724a13f10884342f600003e71a71971e6bb6bc02035e62776c2c011e6cb20f7a000209611c0320335d20b36e85815442a16e7, 0x7b64b32f600000209626009103e6e85816e701900c0b30075b41ee7b62c02e80000067992c000000209626009103e71a71971e0c476c6e85816bb6bc02035e6275442a179c6e701900c11c0320335d20b32c07a011e6cb20f2e80272f643a2fc, 0x7a043b43c2847b606529b30e00011c03e71a6bb6bc02035e6275442a179c00243a2840656f65bc5ad6e42d308809f2d511148d7b230b00011c00209626009103e6bb6bc02035e6275442a179c00c0b37337542e85b411955f6db7a110029b7b1, 0x3e6bb6bc02035e6275442a179c00200c2f630b75530e1000650882845720292f60006bb03e30e7a111c02035e2a179c6f66e45ad09f3f10887b430e00000c2f630b74d78475511c00209626009103e6e85816bb6bc02035e6275442a179c4a1, 0x26e86e701900c1b882613e30e00011c03e0026bb02035e77105a0652840966606c671a71971e6e85812a16bc00c11928f0265c848609b09e2937a07a10b78056cb25f1e304739030b09e00000601e30b30b0007874fc0292327683e230b000, 0x1900c4de0aa2fd7a051d12b7803100006bb6bc02035e62700209626011c09e03e77105a30e02620c7a925435610223e5d26a70652845b473769f6a27f70325ca1ac2f671a71971e0b78051c22ce30f2092197e040f0980980000101ca30f000, 0x7400962600917b61ac2f66e85812a16e701943c1a11741241212ca44214432500048c1741740006bb6bc02035e6275442a100c73375455f31a00009809603e0022606bb02035e62711c09e77105a30e02620c7a910223e6e85816bc5442a16e7, 0x7a10b74a17a03b44b61060f209800009e11c03e0026bb02035e77105a09626071a71971e6276bc30e02620c7a925409831031a2093250980006bb02035e62703e76c71a71971e6bc31020f6cb11e11c09e00277105a30e02620c5ca10038b5b4, 0x6bb6bc02035e6275442a179c00200c03e71a09626009111c0986f629b6e47b15bc05e2d309f7b65b42d51117b234c48d7337542e84344b303e0002f611c03e0026e85816bb6bc02035e6275442a16e701900c77105a09e09875578474d1b955f, 0x3020071ee18d1825152a40f734c2665ec3300070000026e801600c0b07546bb6bc02035e6275446e70197a50070070000206bb31a3a600c0026e86e701910601675403e6bc35e6275442a179c6f66e405e5b41b434c7b929b7b17b60b8096000, 0x53609e00034c6db1af09800070b6bb02035e6276bc18870d50d7100b700c4b60026e80166e70191060f20b003e0231af2ed10f70f0180000206bb3a600c4b60026e80166e70191060f20b075473303e6bc35e62754479c71938b0b38055b4018, 0x1ee5150070985b470b6bb02035e6276bc18870d50d7100b73a64b60026e80166e70191060f254479c3021820f74c411c19810f2d270f7f02ed08802311c00003e0985b46bb6bc02035e6275441af09e0887077f02d211c00001e09e09e000702, 0x1900c0885ad5ed1bb30233062811e7933df70f1822ed71171328e18d0802d24f60f77c703252752125801800003e6bb6bc02035e6275442a179c0026e800c75401631a3a60b70960077b90180885ad11c3df3b162800700003e00c0b0733754, 0x70d50d7100180963c61bb3b40db72e7687845150232632ed70370f7500180006bb6bc0b76fc03e02035e62700c62811e41f70f74d2ed02309600070b6bb02035e6276bc18870d50d7100b73a66fc6fe5442a17b96ff6d800703e79c0026e86e7, 0x3f111c04f05c1ee1b91d80000076bb6bc02035e6275442a10026e86e701900c01855f3d676811c05c1d81b901800003e0026e86e701900c0db72e06611c0006ff3a16fc6fe6bb6bc02035e6275442a17b970b00703e79c0026e800c3a60b7188, 0x74120f1f02d50320180006bb6bc02035e6275442a179c5721d855f0b739b3a971a71971e0e176c03e0026e86e701900c2660db72e2cc05302320f6cb0f611e72148d26326600003e0200026e86e70193f43c641f7a02660000026e86e701900c, 0x6e86e701976c71971a71e04048d7a011e6cb20f2fc0131d84de43421e1ed7930817b61f009126009100000703e6bb6bc02035e6275442a179c0026e86e701901876c71938b71a71e5721d855f3a626608808648d2847a011e21e7931ed6cb081, 0x2035e6275442a179c0916d86fc70b80d3946fe5ad5ed1bb33062811e5ec70f4b11f03f23a61882ed7933df70d28e50d19b0807106474f618d0324d517016009100078f1846d655f3f280d1f000000c75503e6bb6bc02035e6275442a179c002, 0x1520000026e86e70190eb17a11c03e6bb02035e62779c00c1ef5b413410331f71072a22a7034592643410695bc21e3022c826600001e7fb21e00003e6bb6bc02035e6275440026e862809603109600000c0026e86e70190182c400703e6bb6bc, 0x6fc6fe79c1bb6ff3a16d83940026e80db30e72e6e70192c403e6bc35e62754421013c2044b92665ec48d0fa1030c648c5b415252a29b14e3308253034572841970fa00001e6d36d26fa1336d56377df6f329b00001e15215200069b80715235e, 0x59b0fa70f01f7150d70d98257162047045b414d1c11343a914e19a2633de18d2295bc2ea0fa0005b400c0187550026e80910bc0db30e6bb02035e5ec32f5f833628c2054f214e00018b14d14d00017a00c0187556bb0202a10070910bc096465, 0x7550076bb02035e6272a16bc6d86fc70b3940964650fa3a60b71882ed3b470d70f01f50d7150d982570414e1980fa00000c0187556bb0202a10070910bc0964656fc6fe79c1bb6ff3a16d83940026e872e0db6e70192c403e6bc35e627544516, 0x70153d0fa00001e0e70e70006bb02035e6272a171a7b248d09100000703e6bb02035e6272a10026e86e70196bc00c0187550910bc0db11c0fa76c71971a0e171e02f01f20f6cb0f611e72148d26134c5b472d3de1b701800000c0180910bc, 0x2a7660181af3c574d2583f423422f0db72e11c76919b70d18859829c2c45260910006f66e405e01800003e6bb02035e6272a179c0070186f66e45bc05e2d35b42d511134c0916d870b7b77b83940e764771048d72a50d62870370d0fa314007, 0x206bb5f834f6d36fc6fe0021b603e2a179c6e86e701900c2845f702979d1af6010b074d3f412514e7bd39f72709d1250006bb02035e6276fc11e0960fa14e00001e3c70fa0006d839470b00703e6bb6bc02035e6275440026e86e701900c, 0x5b41346e40070021b603e6e86e70196bc00c5ec32f6d35f83361252994b06050290963f40bc3de1ee18218614e0665150960001de0f74ca14e00003e6bb6bc02035e6275440026e86e701900c0160db72e0960fd22905324c43208a3a63b4096, 0x6e86e701900c19719a77e3de04f3c50db2f743229c3a64b319700019703e0026e86e701900c1ee2290663f40bc6cd19a00003e0026e86e701900c72e3f40bc3de14e19700018618214e14e00002079c6d26f461136f1250006bb02035e627091, 0x6e86e70191b619719a2c402928403e6bb6bc02035e6275442a13a84321f12f52ef29002742b21e1c100003e6bb6bc02035e6275442a10026e86e701900c4b317259819a0db2ef1f15a17c719a00001e3e419a00003e6bb6bc02035e627544002, 0xc04e0491ee2297ee19a1fa71664670f1c11885162b762813c44d0490006fc6fe71664670f70b70d71171350d7101c100000682719a0000021b619703e6bb6bc02035e6275446e86e701900c19a1c10db7bd0494326283a61e704900000c002, 0x62843c7544c45a117520500003e0026e86e701900c5342585394aa17a1f10000021b619702928403e6bb6bc02035e6275442a16e86e701900c2f52ef5a142b2c41f129002721e04e0000021b61970296fc6fe03e6bb6bc02035e62754479c6e8, 0x6d94d824c0006fc6fe7166bb6bc02035e62754479c0026e800c1ee18618214e7547552b713c44d6281147c344e13c0000021b66bb6bc02035e6275446e86e701900c04e20513c2b77557835a112b7bb2290006bb6bc02035e62754400c1f1, 0x13c70f7150d70d97167041fa14d18d71004e10f19a7550477835a11737bb22904e0000065022290000026e80915b41250076e46bb02035e6271340961b61970884b10490f71de72e6bc02928429976533679c5ad7f022918618213c24c18d13c, 0x1881c10b73a60026e80070915b46e41341250961b61970884b104972e79c5ad6d83946fc11e0d93b170418d13c0000026e80915b41250076e46bb02035e6271340961b61970884b10490f772e02928479c5ad6fc6fe6d83946bc5446e701900c, 0x18f04e00000703e6bb02035e62779c0026e86bc1b60915b46e41340961251970880294b15ad2847f029976533604972e1de0f704e3a60b71881c113c70f2ed2816283df07d18618224c0490003876ba07d18d3df07d0006bb02035e6276bc04e, 0x26e86e701900c0db72e7bd27e4323a61ed4b37a01e707d00004900703e6bb6bc02035e62754479c0026e86e701900c5bc5ad09f2ea0b36e413404e0db72e7bd27e4323a61ed4b37a01e704e0000c403e0026e86e701900c04f08608143d24f, 0x43d76830018f24f0270480917a157d0eb31f7a22c82f94ab04800007d03e24f0486bb02035e2a10026e86e701900c0917a01ed4aa1f157d2f52c80910006bb02035e2a10026e86e701900c3b17e97a30eb57d09100003e6bb6bc02035e627544, 0x3026f60d928475574d0531826cb79d4210f74c420f7b67a12e500700038b74118d09f04e00004900704e6f60485b402a76680307d04800001e3eb07d00004e6f602079c6bb35e3020490c400703e6272a10026e86e701900c0b313407d04f029, 0x62720f39b3a90072a10026e86e70195b421a11920c7b628d5d25ca27709b27a2c21c21447808051392ce04800003e6bb6bc02035e6275442a179c0026e86e701900c00704966076c71938b71a71e6c60481ee74104e5b409f72402a76680322f, 0xde01309b7550533a64c40f70910001ee6606c671a71971e1e33900026bb02035e0070652842a16bc00c0292320480b315109b3a60b704976878404e04800000601e16504e0003e23b47a00490001ee6606c671a71971e1e33906bb6bc02035e, 0x4871a71971e1e339039b3a903e6bc62754479c6e84b909172e27a43c4aa7a00910007234d609100071a71971e6bb6bc02035e62720f0020071ac6e81ee1820480917b615121a0480006bb02035e0020071ac03e6bc6275442a16e86e701900c, 0x6e86e701900c38b6bb0071005b474003e1c372e20c5ca2c210202035e7712de05a5bb6bc6275440e60964421252f94ab09600039527b12500066e53c0960007246bb02035e0075bb5b420c5ca2c21021b50025d238b10074076c6606c60d96cb, 0xcc0fe0fe0003870770770006bb02035e0020071ac2a113f15e4ed0960000026bb02035e00777176c6606c67240d96cb0481005b42de05a20c5ca71a71971e6bc62720f5442a16e86e701900c31a12e0911a10967a04657551b955f091000002, 0x71971e6bb6bc02035e62720f38b0020070652847711002a100c5b473720c2de6db74069f5ca81b05a6a22c27f70918051c22ce0470960130240770000026bb02035e00777105a7191ac2a179c6bc3a60b78051c23f52ce0240772190fe024000, 0x4e43a04f05a0910006bb6bc0b70203a60b304871a71971e35e62720f0071005442a179c00c09102601375574d5720490880910006bb6bc0b70203a600235e00706528403e6275442a179c3ea1ed43b7a009100076c6606c67240d96cb04871a, 0x1b91d805a07700071a71971e6bb6bc02035e62720f0910fe0b30480020070652845442a179c43a01307d0260fe0006bb0202a100c7687844de0fe0000b30480026bb02035e00706528477103e6bc62754479c6e86e701900c0917687844ac1b7, 0x3a60b70490490000026bb02035e00706528407702971a71971e6bc62776c6606c67240d96cb20f77100c76878401f05a04e2b709100076c6606c67240d96cb0026bb02035e0077716bc6275442a179c6e86e701900c0770b30910fe75555f572, 0x71971e76c0026bb02035e00706528477162779c6bc7240d96cb20f04807702979d09107d0491b411928d1175ed2d43310490000b30026bb02035e0070652846606c671a71971e76c7240d96cb1e33900772320290487712a16bc07d05a02609b, 0x720c81b6bb6bc00202035e0652845b473769f6a27f77711006db04921a18e38b74007d05a6275442a16e86e701900c7551b955f5703a615e4c409100000700221a6bb02035e06528477179c79d11928d1175ed2d43310770006606c671a, 0x3e6e86e701900c02406605304e2b70240000770491817216bb02035e0075bb5b420c5ca2c210212581b6bc00206528473769f6a27f77711006db21a18e38b74007d05a1ac03e2a16e86e701900c72e0f70910130960244de0aa2fd7a0539024, 0x71e6bc62702420f6cb10576c11e0491817215bb5b420c5ca2c210212518e76e38b14c03e6e86e70192c61444401a14ab4422f90960006bb02035e00706500c2a42ce8210770000026bb02035e0077711005b46db04921a18e06538b74007d05a, 0x2420f6cb10576c11e5b420c5ca2c22542091006db04918e06538b74007d05a0770f38050960fe0770006bb0071005b46db02035e0021ac6bc6275442a16e86e701900c1060eb7c81215631741190fe0000026bb02035e0077710e121a71a719, 0xf10f32ce0240000770026e86bb02035e0071ac77104921a18e03e00c38a0f70911190e171a71971e6bc62702420f6cb10576c11e38b1005b47405442a16e70191060eb7c843c5637a10910000026bb02035e0077710e121a71a71971e6bc627, 0x72e11c04905304e04001f2eb0260490006e701900c6bb7ed72e05306659804e04900004971a71971e0e138b76c0026bb02035e0077710651006276e86e70196bc00c5b421a20c6db74018e5ca07d2c205a25402420f2096cb1050770910f2096, 0x2847716bc5442a179c00c43a01f05a02609b3a60b780530b0240006bb6bc02035e62754479c2a10020070652840240b343b71a6e86e701900c48615102604f0770000240b37190026bb02035e00777106510003e6bc6275446e86e701900c0db, 0x6bb02035e0020071ac7715bb03e6bc6275446e86e701900c76c0490777a011e6cb04802475578474d38a4a90f77a152b5192722fd1b951d05a13604b0240006606c671a71971e6bb02035e62776c04907711e6cb1e33907a00240b3002007065, 0x75578474d0481ee1820530e40f71af4c40291723d60480000026e86e701900c78374d7847550246bb02035e0070652847715bb10003e6bc6275442a138a0e43de0290803d603c3a610631604800070103c03c0006706b972e03c1d23bc03c000, 0x6bc02035e6275440026e86e701900c0665980770000246bb6bc02035e6275442a100200c7681b655f04b0000240026bb02035e0070652842a179c00c0bc80d3f90490000240026bb02035e0070652841ac77103e6bc6275442a16e86e701900c, 0x4f0490000026bb02035e00706528403e6e86e701904b0910960293de3f40910000246bb6bc02035e6275442a10026e86e701900c3d631a04f0960006bb02035e0020071ac6e81820f70247716bc14e65134f65365014b19d4ca09100003e6bb, 0x6e86e701900c0b02581bb4a562809b0000246bb02035e00706503e0026e86e70191af3f40960000480246bb00710000c7334b105c0910000240026bb02035e0070652841ac6bc6275446e86e701900c04904b0770f70914c4182096205029733, 0xbd03c03c0005b402450d7106d83946bb02035e00706503e6bc6275442a10026e86e701900c5702885f834f5f70b64c418f09b09e7077502d270f0f219b0fe09b00070c5a50fe00070631e0f20000246fc6fe6bb6bc02035e6275442a179c002, 0x652845bb10003e6bc6275442a179c6e86e701900c0493a60b718870d0910960296db08808030e13603c7ee1bb6284227930bd2a903c0000246fc6fe6bb02035e0020071ac77103e6bc6275442a179c6e86e701900c0f709b7541bb628422793]
private def sub_c_0_8 : List Nat := [0x2035e0077715bb06503e6bc6275442a16e86e701900c03c0e441d0665b420c5ca4232c209e0481022542c426404959b09b03c00017730d09b0000711ab22904900003e0026e86e701900c0665150480000480246fc6fe70b0026bb02035e007, 0x4232c21022540b617219f04b18f4ad49d2c404b00003e0026e86e701900c1c35d804b04b0006bb02402035e6bc6275442a10020077710e441d5b420c5ca2c210203c1ee5bb03e6e86e701900c37c0b81b20bd7c849f0b60000246ff3a10026bb, 0x1bb62811e79370f28e2ed04b0000240026bb02035e00706528410003e6bc6275442a179c03c1ee04b0910960290881f03f23a63df3b162803c00003c1ee0246ff3a10026bb02035e00777103e6bc6275442a16e86e701900c0e441d5b420c5ca, 0x6e86e70192c429c03c72e03e3c525852609100000c0026e86e701903e03c0db72e0530246bb02035e0070656bc0b704b01f0232ed04b0006bb6bc0b70203a60026e803c0160246fc6fe35e0070652845bb1006275442a179c6e7019029088080, 0x26e86e70190202a135e62754403e0070655bb0246ff3a103c0db72e11c04b41d5b420c5ca4232c209e0481022542c426404959b09b0020000026e803c72e0db0246bb02035e00706528410003e2a179c04b0770911af0883f904b00000c002, 0xb371a71971e76e76d00e1f30472c100c01a0ac0cf08c05d12b05c01902651d1ba1c72913a181f1c802000076d6606c671a71971e76e0191dd7396443946412e30190003a31df01900000683600c0006a800300700001e0030030006bb00c6bc, 0x76e76d51d1c73a127c1c82ac5cf5bb81f5636e72a281e67903e2356832a704800001e1be20b03e00063f20c0b371a71971e76e76d2c100c01a0ac0cf05d12b05c01902651d1ba1c72913a181f1c803c00028449c6835e881e6e702400063f20c, 0x6e40250ed0050c504b00003c1d61bf24a77863f20c0b371a71971e76d0190480ac04b1511ba15302a2916e705c81f6793406d26d35ac69321507507716604800001e37e07700013a43c19244078d0bd04b00001924a77863f1e881a71a71971e, 0x13a1bf1d610d7931d309b00000601e6606c671a71971e38b76c22f46104b3ba05d8361f313a1bf1d67931d310d72d7b66a80047240d96cb0915aa5b315420f5ae4242cd7e10b755f09600000628b40a0820835dd09100000601e4617a87b16f6, 0x13a1d61bf7ce7c40ac7c67c34790b600000609667400d1956e87a86a86bd3ba72d6ab6db02a05d4618361f313a1bf1d67933df1d349110117a0927f95022c780617328858c0960000060965b472d09b46c83601a0ac2fd5394fe1c60960001f3, 0x1172e07a71170006606c671a71971e3941e36cb72476f38e0c435d1a712044a11700000600e76f38e13a1bf0b649143c0b87681930f26cb4fd0f60b80007221470f200000601e1d61bf13a1f363f49143c17a2d11925026e380231b5630b8000, 0x24f3df17a2d17761927e13d943c0b800001e00609676d00e63f71a71971e6e472d3ba8176e76e80dd5ce0170146bd3398122ac0b846c8360ac0cf76805d6ab6e331b1172214fe17a05b24f05b00000637976f38e6606c676c6cb0f60d9501394, 0x1e5b46db6a800563f76d67983577b7285b32268010860ea60605b00000601e71909663f76d05b6a85b46e822f77b6e746104b6793ba3d76db05d83613a1bf0b87b60058357285b32268010860ea60604b0003370860ea5ad3530ea0005b463f, 0x81476b09600000609b46c83601a0ac0cf2fd4fe7801c651d00500000601e04b1076e76606c671a71971e38b76c72d6a85b422f0c50040057246f60d93ba6cb05d8361f313a1bf1d605b7931d30915aa5b315420f5ae3cb2cd7e10b755f004000, 0xea1d61bf13a04b1076740040056e776882109643c8460ac0b809600000604b1076740040056e746c83601a0ac0cf0964fe0b80ea0000b80190b800000676d71a71971e51d59b1c77b13a13ba27c05d8145b40b800001e63f17a08c0685b46e4, 0x76f38e0ac80250217a0684400bd0ee3e66417a38143617ac6d51170007180ee0ee0001d61bf13a63f1076e738b0190b878d17a1b351d8130ac5b443c1920b800001e76d63f1076e739b3a971a71971e1c73a125627c8145b47df33d0b8000006, 0x13c6a84456f257e6376343603616445030a214711c00400071d31d14700000601e63f6e481481340b0a213c00000601e6796d363f71917a06811911c6e481440b12500001e5b422f29b58980b7e13ed11c00071d31911900000601e6796d363f, 0x960960000d81404860ac0960000061bf1f304b17a5020f18024715390bd04b0000061bf13a1f38204aa4900bd47104b00001e0060c471904b1076746e700400563f76d6796d26d30ea1f313a1bf1d60960b811712584617d0f14710bd51d2d1, 0xb881237a3613793605cb5bb63463736d09d0942745cc3e532b7f908f09203e40a77869133f0265f382608823342f09d00000601e81d0146d36d276d00e63f7195c95b964140b73937905802636417e82663732c25f29429d03e0960b800066e, 0x3580b800017a76d76f38e6606c615a4420bd0ee1396413e78123942e00d800000600467981d01481e76d63f1f304b09d0680330a28464dc5cb0f10263ba3bd07f07e0847385b504b0000061bf13a1f381d0146d36d276d00e63f6eb39b3a938b, 0x2ca0bd5391076e767900409d15103322403c00000600467981d81e00e63f0c404b46c83601a0ac4907688214fe17a06808c73843d0d84710b80bd24f4aa02619e46125f44529300400001e00663f4fe06871976c4710b80ec37a4ff5065cb5bb, 0x24a77863f20c0b30e171903c06808c2a404864109d0ee0261e11ba29103c00001e00640b09d00024a77802463f20c0b371a71971e76d1f501903c17a08c00c2a478d0481c727c3a104b00071d32104800002063f20c0b303c1bf0482290f1802, 0x27403c11204b6913468022ce03c00001e0064ff04b00001e77a03c0000e124a76d00e63f1e877802002404b03c8300b80ec0ee64181237a33c5cf6e76796d26d33603617265f70200002ca0ea4900ec00000646e0ea00012b2298020b800004b, 0x6913468212ce11c00001e1be1250000cc0062ff11c00017a6606c60e176d0bd0ee1396413e78123942e011700002039b3a90e171963f20c24a76d00e04783074d0b80ec0ee64181237a0485cf5cb5bb6e781e6797386d26d336036163763409c, 0x7a80266e71ba1e181e67928f2ac7386d26d305816428464135f69206563407711c00017a03c02063f20c0b36606c671a71971e0e176c24a00e0bd0ee1176418122ac37a04812c5cf5cb5bb6cb6e71e381e6790043947381513e711c78d12500c, 0x71924a76d03c11c13c10203b1476416e77390a137981e67900409d17e7386d30585921510c563422428a28f16428469206569500400001e5ce14700011c03c63f20c0b32ac37a2245cf1516e700413c00003c02063f20c0b324a76d06811c2a9, 0x15a0c500038b63f20c76d7390a137a1b30581510262dc05800063f73937a1476e76796d336476d6d220c02081e73859263403c3273775f924a26d0b31ba02979d05c79b05809603e07769205800024a2845b506569207703c00002063f20c0b3, 0x5cf7396446e76412ab22181e6cb73812c43d48915100400000402071a71971e76c63f20c24a76d0586418122ac37a2215cf5cb5bb6cb6e712c81e6797386d26d336036163763436d5cc1256913460c54890580000b371915102605c08410e243, 0x36163763409c36d5cc32b12569134633f0201f60b805810e28e08f02000000640a10e0001770670580006fc6fe6d839470f2437150d70d90847167043a41ae02000063f20c24a76d00e76c76e71971a0c471e0b30200040587841f50246911f8, 0x14d14e5cb5bb7396440206412ab0be2825cc5bc35b02000026d37a29d10214e00000677f14d00063f20c24a76d02602026d37a11c10264123137917e13c00001e81611c00000e78483004724a76d63f5cf5cb5bb7396446e76416796d26d3360, 0x20c24a76d5cf5cb5bb7396446e76412ab0be6796d26d336036163763436d5cc32b12528269134633f26c5ee5fb0213758480297791655aa6551661882a02af1720001773201660000064fd1650000046d839463f20c24a76d00e04783013c25f, 0x76d63f26d37a11c10264123137917e17300002000424a76d00e63f1bc17226d37a1021476416e737967917e6d26d359236463463728a6fa76336b32c03c33b32779d3775f964317379b77314d3581d675903c00001e7721730006d839470b63f, 0x7ff17400000678903c0006a80030e47ee0c302000076d63f24a20c00470b02003c0261735cf5cb5bb7396441726e76416796d26d336036163763436d5cc32b12577869134633f26c5ee5fb0213758480887791656555f375c1882a03f2004000, 0x18e1932931301f45f05e961b65b7780740331973fd0cd32c58e19300001e5b619700002618e10201225f6ff3a12546bd2416e32956380330a25bb13248931303a6472a47691fa2220c666d4821930000580320a158718e00000623d18d000006, 0x1a17113201a10006c24d71a100038709009000023d4dd02b19f0006740200267801c613925f1bc1063b819307b19f2931305aa1930000e407b5c824428f05819f19f00000682419f00067402002625f1bc10624a4b67336fc6fe0122a12a229d, 0x64670f6ff3a153e0677fb1a12c32a72713a97030c67072644591a10007041a17072717031a10006ff3a170b2312562a73a97030c631471070d50d1ac0001a57531391064b67e174b6e42a73bd19f0902315cc7ee53e2c31a11a70006d86ff39d, 0x5aa5b86e86e74b62208151067ff1451450001ee73270e0ac1635b82201456fc6fe14a71664670f8005c35aa4b678e8021067801c645a1397537931a777f8395c11a15cc0903bd0261137df1450001a57320ac78e8026f61ac7ee1a11a1000732, 0x7b2a229d1973416e32d91020cd2ad02000001e7921450000061771081080000ac1635aa5b86e86e773270e6fc6ff80014a6fe3a15c371614546e10663f8151087390a15b437a12d33a6e427c7fb71025572a3a91080007328005c370e0ac163, 0x14a0e305e5b435e2d511334c7667ad5bc7b96793793971ec2aa16362002000018b22516300001e80b14a00001e80a0cd00067410c4b66fc6fe0040201271062aa03c0261747801c618d13978d25f0da78e19374978f8001081450655ac5bb6bd, 0x6fc6fe00421214d1d61f31d34871271bc25f1636bd13a24a7f935e6e302a29549718f2852ca4853b80f129118e18d63861b0693555cb19325318e00001e5df1930000062a818d0001f47712931791630006e76746d83947540206f66e40cd, 0x13a1d618e79318e0000127a86740041270070261bc14d1f325f1636bd2411971d613a2120206ff3a16d83941d318e5ac5bb84348634103a18f76971564737a0c670f1fa74f2101a12851a718e0006c54581a700017a1602241a100001e5d418f, 0x61f21ac00001e1a31a300067964476d6d236063773964163f6d33618136d56f305e1a10000070260440127a86740200041271bc18e00c2a12a27e21f31bf1d625f79329d1631026bd1a16e32851e12912ad61f18e00000400702614d212, 0x1b218816506b00001e6e91b200001e7911ae0006e76d839470b63f76d6797396446d26d36412ab0be3603616376341a120c0045cb5bb72e58136d84b5cc13c02632b1251a377869134633f5fb26c3750217798480886551ac1655f318875c125, 0x5270673b806700070372a7106fc6fe6d83946a86bd14f1036e31b771677822f1fa09e74f23419b7691be0000062a31b700017a5cb5bb8003b80585d36bd25306b35e3136e31b57783c509e06b00001e3ca1b50006a85bb70b1451ae3395d706b, 0x6d81e935e31370372a7101be06717069a1c22d57786916921035eb6951a736132f6991be0000490581705c870372a71035e0eb17a0710666d83946ff28409e6f53c52581035181b55271a726a3580be03346a63d2b11c200039d7801441c61ab, 0x2d503b3b86ff3a16fc6fe6d83940675b85c852704c1c21c326f45a3a97691fa72a19b2e166d4817101031c200001e7451c30005f385035d1355f413033f46a61f2ac1c200012572e5816740530661ac80204917a0eb78e3968003b805806b6ff, 0x660531ac78e8020490eb06b17a0710166ff3a16d839470b8003b80581be03b1120cd77869106d1a51bf51802323b26a29c0882cc2581c26bd6e36ab1c326f1c85ed76933932b19b10a5e970d1881be00001e5c41c80000cd06d1bf23b023112, 0x6916925b46961d86d35eb3031df1b61980567044591840d910306d70f7161351fa23874f76919b0cd00067430314f1dd1df0000067d61dd00032f28a6991d800001e1d21d20005b95ab69a33e6911d20000661cf27e1c200067458139612572e, 0xeb17a78e6fc6fe6d83946ff13546548c1d65241843b83b705802e17075604c7c74954a435d2276201d82e31df0006c24d31d80006916921d200067412572e5811c21be3960660531ac78e8020490eb06b17a0166fc6fe6d83941120cd1d2778, 0x6fe70b7bd7bb3031821b62361df2a22a16206f526014a1ed32f2886194667cc21456029c5182f93c546a1af09e29d2480881022541f12073233311f41df0000065081f400001e7d71f10005eb1e76db10371045922a01f1ed0006c54551e7000, 0x6f66d51af38273b1df00001e1f11f10005b469d6e634c69f5b31f10006d36d22846e46f432f13336f6347631ed6202a27593972e64655180293c51af1ed0003603631701ed00028467472e5811c20530661ac8020490eb17a07178e3960166fc, 0x3331f80006db1ef0641971ef0006a86e46bd70b6d26d36f432f32c36f6347631f16e36db1af02183a1f10001336d839470b2a17593971ec1ed62018436061c1f10000064091ed00072e6745810530661ac8023960161df6d31ed5b41f105e6db, 0x819720533920906400000640e2090003af2962050006bd1ef6e32a16a86ff3a16d839470b1af06483a1970212632057037047070640001772052050006d92052050006a96ab1f832c5e95fc5fd0603706fa2dd3be7581d62050007265fb603, 0x78e17a0690cd29d8430624973b87dc0eb02406200010226409e1b53c50cd00004976d2b002464133b06b00012567470b01672e5813960660531ac78e8020710490eb06b1be1c20cd6941d26931df6a814f6e41b72491f13037dc1ef064088028, 0x702604418e01672e5813960642871b71ac8020712491636bd05f24119706b0cd06229d3973be06380006200068e5ac7705bb1a07973be0630630001256c367066b06314006300066456a66b3266701250001b72871ac8020712491636bd241, 0x6e40cd0e301672e5811521e938a0e706200001e1710e70000120206e76746d83946e414a6a85b40e305e0e734c76635e2d52d31111137ad6335bc6797b812764719a48d06b0cd1c90cd00018b2280cd00018b22006b0000127a86746d839424a, 0x6c202202200066666b6706be3946c36726bf38866366c6fb5b43401803223980d970f1ab50402239159f73b2c45150220000060cd0cd0000100cd0cd0007020cd0cd0005b468e5ac77053642325d6275411f230c0cd0007a86e7674012062, 0x5180640000626f624a07b0e47a86e76740165813960640220260441b72871b61ac8020712490cd4970292846ec2941020220008001845c30cd00024a26d6ff3a15b481d81920c67910075c35e5ca0530662c21020cd02202200000618b022022, 0x271400000062e91250000626f60220047a86741270200e406403900c1f31bf1d613a7931d307b0e78261b68020cd0a049717a0eb1e13b80270a000001e8420e70000640660640001277d37ee1ac2c178e8021f31bf1d618d7930eb2ca2f926a, 0x25e0e038a49b3be76d77e1908203241a506200077105705700020b0350570001770570220007a86740626f60e407b0220200041270640390e782600c1b61f313a1bf1d67931d30a05981252c459b17a0eb1e114078f5aa5b828f0200004973b8, 0x17118007056c15200013029d25418000026003215f7e31710001705c837a13061f2602e356c1520000021121180572840ac6e767417931370317c0a010d2b62a25bd2a72605b807013056c0d01400000060d00d000067903e0a000000278e0ac, 0x1181405c35ac5bb15263f76d67937a0a23406d26d301b10264107536425133b3793276375f317e07a25035d42d7e30b019013b0c300000613b13b00038707a07a0000025bb5c31180cd78e0ac6d839410d2b62a25c717c70370770437c2e6152, 0x1be33e3e71321c200010203b3581be0000026ff3a12a035d18e2b65f31b67888302632571ab00000218e2b61b63b47881a000000683218e00024a6911705d333e1180000020207b70220cd78e0ac7a80db1ee6e76741122840570e40620e70c3, 0x5eb1180656ff3a16fc6fe6745f42a729934b33c17c5f361f4842372700b05cb42a3640f42506370f400000206531370324a1d22fb1186917780cd78e0ac1ab1c21ab00000224a1d22fb6917780650cd78e6d83941715f429918e1800d056c1cc, 0x620000020200227b70c31180652690cd78e0ac24a7a80db6741a006205626d2a007517113206200001e4030750000027a86740200db0220ac78e7b70cd0c30652691a024a7785b41d21ee2fb3131ab2a25eb7035aa0750620f406200024a778, 0x77100301203527805723726903a3135ad7786911185cb70385033e72a48418f7101096474401b10030000020207b70220cd78e24a6ff3a10c30657786915b41180620e403a0120352782373135f35cb70327033e72a18f7100a127d6473e61b1, 0x43c7881e54196410c306200018b1e00c300000200306278e0ac0207b70227a80db1ee6e767426935e03a1400a00e003a00000235e24a77869133e0881021be5f385018e29d0d01cc03a00000206278e0ac0207b724a0227a80db1ee6fc6fe0e4, 0xe715203a0000020030207b70220cd78e0ac7a80db1ee6740625bb26907510d1322b61712a20620000020030620207b70220cd78e0ac7a80db1ee70b67403a5c35ac0656db0802845b402902618e2a279b2a118017133c0d056c3ff61f19037a, 0x3b11205626d06511826907513226029003215f18e78f3ff03a0000020207b724a0227a80db1ee6740ac78e0cd00303a11205626d06511826907510d1322b61712a000300000200378e0ac0207b70227a80db1ee67406276d5d31180e003a057, 0x221218e2b628f2938444900e64880c30000022845aa5b533e1021be07529413018e0750000d01cc07500000203a0207b70227a80db6745bb5cb5d326935e1be0751322602ac61f2a218e28f2902840620000020207b724a0227a80db674, 0x35e24a0c32a20cb26061f2ac14e1be0d01cc0c30000022a20c709b17935e24a70b0e00cb82207013014e61f33c47b79b7f96db4118517840cb0000d056c1e50701ba38a0700001b62930d056c1e52c40e04b30e00000061570e000001e0c70c7, 0x35e07563f76d6790a037a6d26d31d264135f07763407500000217907535e09b0c31705b837a0cb0e70c72a261f2600e00700750000022122b68444900d00e64424881600e700001a0cf19e15a7931d30d000000213029318e0cb00000209b179, 0x78f18017161f07033c1b60291590f40000020201ee7a80db67409b0227b70750652845ac5c306203a20c3400c30c72a278f18079b17179d0700c30000020757a80200db41d2b60cf0c300000206203a0030207b724a0227a80db1ee6e7674269, 0x6d301b33b37959232736417e5ed63407a3386376d635d6fa3b91c10f41091b602979d3d085119c07a00070110910900003858d10900017731c0f40000020200227b70750652845c303a7a80db1ee67409b0c30f42b68438440c30000c72a22a1, 0x2e24e217015f0620000020200227b70750652845c306203a0037a80db1ee67404476d1705c809b37a0cb0e70c72a22a161f2600700e00440000440620c363f07a37a0440000021020200227b70750652847715c306203a7a86e763f6796416d2, 0x6955eb33e28a18f0a137904467959263400300000270b09b0440c72a27e34191440440000022122b68444900d00e64420621440440000020030207b70227a80db1ee03a07506528404404d02625e32a6f520c2a163f4921c90620d603a00017a, 0x440000227a86e781e76d63f6bd07b68324163319733b5cc64137a5bb5cb35b03a0007a86e767963f0036f66e40181a10e37ad0760220000027a86e76740201ee0db0227b724a00303a0e47710120352780572375ad2691d27786911185cb7f9, 0x7781d207763435f57e6413642ac8125cb81f33f25304879b1258022ce07107500077135e0700700000061aa07000000263f0037a867405700414a6f66e47b118e09f0570000020037a867405a77504420c09f2a17b118e05700000305a7750e3, 0x6410bd0ee24953e0c30570003950c30c30003ad2460c30006d36d276d63f71a71971e0e10755c35ac0655bb34028437a36410264163757e33b3791335ed17e35d1055f46cb79d1ff21b07a07a0000cc16e07a00000224a6d36d276d63f71903e, 0x63f76d6796d202224a20c03a77505700403b1120566ee26d58172e2ac81206525381f1b23600485ee2a01258020712ce03a0000027a805772e0db5813960226e767963f0030e138b07007a75c2a135e1255bb78e8020b71b30a237a3b8071102, 0x224a03a00371a7a867403b1120126ee26d07b05a2532540571271bc29081f4890eb0e000000203a0037a867458172e0660531b71ac23380251507129c2495182930570e00570000cb5350e00007320cb0006612450570000020037197a86e7, 0xeb10d0000020e70ac78e8022c12291bf1d67930e70000020e70b82291bf1d60ee0f10e61050e700000678a10500013a1f30cf7931d30ee0000021c614478078d14d2c17740cf51d0e70000021271f300c2c12fd0ac12b12e1c67801390e3000, 0x35e0440038190b37a86741270e30e70eb38b76e2fd00c13d1bf1d67931e10ee10525f1bc71a71971e0e10c410210d2a40482ad61f1186bd07b6e31932c029563c12f2b16cb63820f28f44a12500017928429311800024a71a69133e29081f489, 0x76e7a86741271bc0e325f0e72fd0eb00c1bf1d613d0ee7931e112529d2b32b22532945e25cb1186bd07b6e31972c002a2913b463c7f912f2ab2925bc29e6936386952937201f83652bb1325771250003af2a513200001e24212f00000203a0e0, 0x24905f07b17911805705f0000027a867403a1255810e035e04472e0530661ac78e1b739681924a00307005f6bd6e32412c01971cf28030312f6d26d369307413269509728a05f00071b1851320000020030e035e8190b304424a03a6606c638b, 0x6745810db72e0660531b71ac80204e0712490706bd07b6e30410522c079828004100001e0410410007a872e0db5810036742842932540c351807029c2322cc0700000cb54007000000203a7a86740e035e04412558172e0660531b71ac802071, 0x3a14a6f66e40187b16a809f11118e0570db01800000303a05a77500703a00000204105f0651125bb24a03a0037a86741270967742a22a18190b30e325f0e729d14e2fd0eb10261f00c2ad1d613a1e179303a00000205f5bb0655ac03a0037a8, 0x63301273376843d0120000027a801802600305a05e2d50440120071135bc7b02f53790a12d311137d2697ad2ef5b434c02203a2a109f0db0251b47b671a6747b442b0ac7e048d2f91061740120006f66e405e2d31110a703a0000020037a8674, 0x4e0410000020120180030250261b47b62697a867473382103a06500411209b1272fd0e32c12297a00ac0cf1c678051d03a0000020120180030250261b47b67a87b10220ed0af03a0000180030250261b47b60c47a86740db05a00705e1132d5, 0x3a72e5810120180030250261b47b65b426938b67427e7400225ac0410000020120180030250261b47b67a867403a04114a6f602209f09b1274de00c0ac4b610617403a00000203a0120180030250261b47b62697a867406581900409b1272b7, 0x4900cf2b70e61f313a2ca79302200000200300463f24a7190125bb5cb5cf1be25358172e32a2ce24304805122959e01901800000338b37a0a21b32dc0120000027a86740030180250261b47b601203a58172e0411cf55063f02220c0030007a8, 0x84604400000640c04100023110758105c6ff3a16fc6fe1b602a0295b45aa28419a2306d62991fa3a95ae71644d72a7650887105b52563368526058544b003a0001076745811bc0f80290bd0eb7c85aa51d1840250001075816741270396280ac, 0x1883561f40510000822093443565ae0440001076745810252aa03c7801c678d0da03a02500010818403a00010758167412703902070b05c00500c13a1bf1d679302523103a1f05aa5b80562a707e2a21362a90410eb26004447c802025000006, 0x5c810758105c6ff3a16fc6fe70b04428419a2d51fa05323045a3a90812565ad04400018b20e0530001076745811bc0f805200010758167412702013a1bf1d67932aa05c1f380218d0eb2a90585c81705b80517ae2310f805100070b04428410a, 0x5c02200002202510758167412703902000c2810da0ea4b603c8027801c617413914f22b04404400000619f0440001075816741270200252811f313a1bf1d67932aa05c0510e62a91050f118d17a0580695d30520440250000445b8044000231, 0x57e6347631336ff3a127c0a21f313a1bf1d625f4a429d0251a97595623e68000440001771760250001076745810391270220bd0eb1067c800c1bf1d618d51d80202200004413a0220220000220251075816741270201bf1d609b79314f2aa052, 0x5200001e1eb0440000201070395816746e702263f76d6790046d26d31a136437a63710203b36017e23132c04414d29d25f04700c2b705103a0220000061ad0510001076e702267963f5810041a16d336463737a10203b6d276d36017e250231, 0x1205f00011c1a105e0000520576747331b905a72e58155005200000209b2c10ac4900cf01a0d012e0e644205a0000dd01c05700000300200e00473376882101802211c5bb6445cf6e739672e67907831225e6d28481721a32bc4650922a2044, 0x601e23909f00000200310700e38a7687336e80dd33925e6bd6a80700746e307b4652330963de49d7f304009700000335e09609600001e7b309600001e31b07b00001e83507400000307d05d1230700000030526746e758106663f05e1a1, 0x31470521077d30976d83943e76fc6fe70b76d6e80dd3395d037963f2ac00e38a76873325e6bd6a86e309f46523f4b17f31610920e023b10849576911319b70d11300017716c1130006a833a6bd6ff3a11616e374326f7f310800035e1c30e0, 0xe76d73376882138a09770b1131e81184652a21ed2a778f5e912513d09f61880032f6190970000021476d83943e770b6e80dd33912f07359b59e2e613d00017707307300000650112f00001e1e41250000036e80dd33910723f02a118000002, 0x200334b6fc12513d14014a6fe3de1c10b41fa66d47d6ae15709f1bb15900070b35d6d61523ef13a15700000659c15200017730414a00017716f1400001776d113d0001772fe12500001e5af1130000020036e80dd33910725e7d36a805263f, 0x1070977d309700000205f1070970d625e32a49217a0b809700000200305205f6e81070dd6a86bd69c7d325e32a3390974925500b81951135b20eb69e34c2996ac15976e38b71a14c4520b308c05d1010962c747e32f0f93d815e0303b505f000, 0x471bc0ed0001121450566bd69c6e334c2d65ec32f0d600000213a8300b643c0af00000200305f0526746e772e73305a63f1a101202205e09700000212705a05a00000205f0970ed0af02205f00000205f0526e70ed0af63f1a10120af000002, 0x29d02b22b1d12f90ed0000200ac28180018414d7e17490d60ed16c5b861b61c69c3402d65ec3640ed0000200ac28114d7491842a20ed15904716c2c116c0000220201bc0b076602a1af16c0006741956e80dd2a73391590005f079b79d34b60d, 0x600000ed0200ac2811272c103a4b610614f17416e0000200ac2818001847e17490d62a20ed61c5bb62015916c2352a75e936061861932f16c0000200ac2818005bb6e803a6e72c181312716c0000200ac28118480002214d7e17490d60ed25f, 0x49530912c0e533f10b0fa0600006d83946741956e80dd11301c6bd23523a6ab5b276634c34b5ed7530547b96c62cd16c0000ed0200ac2810227e174916c11c16e6746e80dd11301c6bd69c14f6e306034c0600007f178e3b18000605ec2d632f, 0x6526563720da0001270da00510c0050000220206746e70ed00411c1a10fa0000600221270da2b76282fd53912b1c60ed0000220206fc6fe6d83940ac2818001840ed06016c16e63f00411c1a17396446412ac6e70be6e80dd4a623514f23a5ed, 0x74d7553de0da7496e30741e807f2a27e224f5ae12f43c17a0e20b809e1460f570f0aa00063f6d839402002211c7396416440be76d0040da2ac6fc6fe16e4a62cf4952af16f0bd17a0550da0007fe80826516f0005634ad05824f16e000651336, 0x16e2a20050006bd6a80600220206d83946ff70b63f76d00411c1a17396446412ac6e70be0dd0aa6280cf16e74978f6e30741e82a25ae2a712f5e907336032b53961825c3611af52c5ff80d0aa00002002211c73964163f06070b6fc0aa047784, 0x5f709900006002223514f00500e12e0aa0eb0da1c60ec0ea15a4904420050000da19e4424ab2f90da0004aa4406280da00012e12b1c65391a54ab53e17d0aa0000600220206d839470b00563f76d11c7396446410aa2ac0be2811ed6280cf06d, 0x2202070b10a0da74b2a27f906d0da00033f10a33d5cd61e61b1690a125f1360411391c60da0000fa6e86bd0200600220050dd3391c06e314d6a801c70b63f00e76d11c7396446410741e82a21ed5ae2a778f0995e91af3606db61832f361801, 0x1b821e1fb1c609d0050000fa0dd01c6e86bd0200600220053391c06e30990ed11334c6a81952c732f5f93373365ec5b279d14d6fc6fe6d839470b10203b1be29d3452a225f64d15912f30f15a63914a0a71b83e11fb18a70f7167150d712b000, 0x2ac3b00af00505d3f16e37f046007b09614d2880600ac78e43c09900059057d11906000002202070b0600fa6e80dd01c6a86bd3390051c014d6e309912e0ed1955b21136ac79d2c734c6ae32f5ec0da10203b12b29d2a225f15912f61b14a0a2, 0x1f40af06c06e63906e00017706c06c00001e0c20af0000020030976e80dd3391070990af00509b1955b213d1400df0990000030990976e86bd6a80b34523b005a05d3f160d0af0000030020976e86bd6a80dd05263f00e14701701473376837a, 0x6e80dd3395b214a69c69e11370b1bf1d61f313a79306e0af33f5cd0c20413473441d91250691d16396380a80da0000065050c200000370b10203b34517e34733c2091f463806c0af0000036e869c69e70b0dd3391e833d10217e34733c25c209, 0x6c17a53e06c0000030020da0971956e800f00d6766786d020268468614010713d3de0dd3395b214a11370b33f5cd3473441d91d10a81250aa80253e0c21c60a800068863868a0a868c63968d64964b3740a800000200309719514010713d3de, 0x6e0000030020976e80dd33969c1071951135b269e13d14014a3de0da06c1e833d06e10230f15a17e25c4ab17a12e53e80206c00000309719514010713d3de6e80dd3395b214a69c69e1130a810203b0af34534717e30f15a71433c25c6384ab, 0x78e06e1484a913d4b11a52980bd1c60af4691350c202706c00000601e0c20c20007060c20c200039216870a67266b6c440c2ad2404260c200000370b6e80dd33910709f74b0a81ed8000af0000dd6e83396a85ec5f18061520a80003c5258298, 0x30020976e86bd06c4527196a81070523de7e83f16e360d07b0962fd7f304076a0aa0ac78e7a30af4a98051a52980bd1c64690da23e0ed00000601e5030da00001e7470af0000020030976e80dd33910706c7337688212fd1b918d0aa0ac]
private def sub_c_0_9 : List Nat := [0x3ea23b13a1360006e86bd69c69e6ac0dd33910203b06117e6ae33c61b06100001e0610610000027190aa1bf1d613a7935390da25912b00000200369c69e2de6a80b30e171a0ac78e7fc1013b42c77f932f5ed0fb4493d815e12500071d3050fa, 0x976e80dd33969c6bd10705f05206c7194520700ed23306e00d1955b269e34b2de05d0fa77812512b17a7bb08c06125910a33f4275cd06a3471360961015ec0cf01a2b94aa51c19e2734ab0610000030026a82c761e32f35c5ec5f97fa7f9350, 0x8217687330140176e80dd3396bd1070520700746e307b09606006a57d53e7a31a53df78e06c00000317a0683e006a0000030026bd6e309607b71a2ac37a6a80bd2593a03de0ac0cf01a7c63f14a97c37f046019c06044e15e060000003002099, 0x6e86a80dd8065fe80132b5f76173610ed0000020036d83946bd6a86e31617f309210806d7691bf0ca23b20419b08c00000306c06100e8217680976e80dd3395d076d6a81071487523c525c53e17a05505500000300206163f0971472ac37a00e, 0x70b6fc1472ac10735e0ed7f90fa3df78e13a7e21a41ed28e7040d92d770f3da22207370d1250000030021bf1a562863f1e86d839470b1472ac6e80dd3396a81071ed28e2a21351f770d2040736460ca53e70f6c60bd1462d73b83da78e0fa000, 0x18d72e00505500000300205205f0976e81070dd6a833909906163f00e76d1475d073376882137a2ac06c6d870b3943e70554b108c13d11807f1e81255f15ec1578062a17563971ec1ed0b785612f05200000200363f1e86e80dd3390746d8394, 0x2a82102270b0991b918d01309f2a278f0a810a5bd7f909747b1180006e80dd33963f76d5d007406c0975f109900035e7f90ed0970006d618478f85606c0002fd07306100000200313d0226e705505e81e84868305f0000026742fd821022066, 0x7410a0661b918d1bc0130ca09f78f74b02d0a861b47b61e80024b0a11180000024b113d60b0526e80dd18a1c106133914f02a82102211810214717e1b918d01329d58524973130f2981180000020034b113d60b0526e80dd18a1c106133914f, 0x12b5823d978e4833b80fa0bd4220fa00000300270b7e22a21ed83078d0b60bd3b812b00000200382102270b1b918d0131ed74b2a206d1250000020034b113d60b0526e80dd18a1c10616fc6fe71633914f6a805702a82102270b11803b1121e8, 0x6a86bd14f33918a6e31231617167f303b09210a1081d41183a921272a10371005f00001e74c11800000200302a4b113d60b8217336fc6fe6d83940220526e80dd14f33918a7161c164670f06111812563f1470170143e72b007f1e82ac224146, 0x6bd6ab60a7687336e305214f05f0220fa2a112541f06e74d0170140234970b60fa0000026281bf3b42e578e1250000027687336e80dd33905214f05f03b1121d410a6281bf74b3b42e578e0fa0000030026fc6fe0220524b105f6e80dd0570fa, 0x25a06e0000020030526e80dd18a1c16fc6fe7163396bd6a805705f6ff3a102270b6e36ab60a8210610fa0927497f31250051037103061af06e3c574d53e5d002125c0fa0000020036d83940221d618d63f14711c3e72ac7561250000030026e8, 0x550000526e80dd33918a1c10611955b214a0610000030026fc6fe0526e80dd18a7166a805705f73306172a71010300505c8300610000020030526e80dd18a1c10610fa33905f02270b3a970306e1af0743071b902106100082106e3c563f53e, 0x6e84db72e30c5180610000105ab7905376ee6eb69134677808408840d5f320809240805f0000030020526d802239405f0616746e705573376876d05e11c6447396790045bb2ab6416d272e3963e784b14f13c1a34971720cd09229f0444652a2, 0x76f0b33a905f38e06140d08f40813a74716d1510106bd3396ab5d73ab60a6e920f8304060100000106e85dc6740368304dd3ba30c0ae72e29f01000001076f38e39b3a95b40b376e1e21ca1491fc2084043ba09278f08f7ed0ae6e375d6bd151, 0x610000020036747687336e705538b71905205c28001f72e58106676d67901b2c505f7416f37ad22608b05f00000363f05505206520c7f909215101007505f00000601e0100100005ab7905376eb7785b47926ee69134679179639b71971a71e, 0x67901b3b66d36d263f39b3a903420c13244e06109c3703e36342740340006d26606c676c63757e6342db0ba4a20610000036796d36d276d63f71a71971e0c438b76e7411a129b37a0a236409d22657e2151f50a621f4510610340340000cc29a, 0x5bb6340350fb03500024a5ac10069103e06e00000205205572d6747687336e70e175574d1b963f6790046d301b0fd13218644e0613643705cb7396340fb36d5cc05f0006747687336e705505205f75574d1b967901b1860340c00d54a3034000, 0xfd13218607144e24906e0400353c55182e60100655bb02414e02956601000000376d63f24a06175c07635e5cb64401025307501000001e39907500076d07503e5f303b6ee0563a28120610000025b46d30f976e38b14c0e176a061478364370, 0x3f15b472d1510100350295002845aa24404023376a06172e5810660100000020e314d25f13006100001005503405d5b405f05215167482613e03500000205503405d5b405f05272d24a1513f16748217687336e763f6790046d301b72e396581, 0x3df03400005205538b0106e80576a87410100000030557190526e70106a872d05f24a03481e73805d77801f0100000106a805f05505215172d6747332fd0340e31bc0e703b11210d03400067472e58106603400000267476873305505203405d, 0x57d04e03500001e7f20550000030026e86a805772d0dd3391073df4241a615b05200000271a01a77448d03500000200363f12307f6e86a805772d2de1120dd3395d014776d6606c671a71971e76c1070960970ed7f57240d96cb22128e1bf13a, 0x76d6a805772d71901f1232de03533c0860610350000dd6e83395ae01c11280405f3305fa3373546090610001120dd01c5f980133760605f00000371901f1231536e86a805772d2de14763f0102a40481122ac0120b30345f10350526d678f055, 0xe71a71971e0e110701083078474d0477fe53801a0f63a06cb0bd22106a0b806100000200301700e6e86a80b305772d71a10701011203575578474d38a07d7fe12301a7742652de15348d8080960342bf2c75f932f0350000036e80dd3395d0, 0x6bd10701063f1470122ac03533d6e307b09606106607553457d25906a03500000200378e7a33df07500000201271a01001a1a51bf3a02b70bd80206a53e0660000030026e86a805772d6bd14763f03533d6e309607b0dd3395d033f2ac01276d, 0x7500000371915323312301f0660000020356e86a805772d1070100615342b713a0662585394aa17a0610000020036e86a80b305772d00f00d1951130b61012330660000020036e86a805772d10778e0753df0557980610000036e86a805772d, 0x26823a57e0fb1d076547634e34f2190a551302f0000020031bf6e86a805772d71907b7740550d623b6d607500000200301a6e86a805772d1070661010751954ac0660000020031bf01a6e86a80b305772d0c471946510107b77444a05523b6d6, 0x23b1e87f978f47b61e61b0a17f84273901c61e30410610000030020356e86a80b305772d0e17190dd3396bd10701006101a1bf00c2b778e8020660754651536e36ab7f37a304e02f0af2990400881dc8055ae5385157f030826531551b5ed2bf, 0x1e30750000030026e86a805772d02f0960106bd6e31530350610527f98061070432751b82de0b371a0dd6ae78f6ac1955fe05a32b2865773d80c80660000020036e86bd6a805772d0966e31536606c60b371a71971e0dd33910701a1bf465774, 0x3c00f10a512846a64d2b30c306f71f06f00071806f06f00038706f06f00071d3290a50000031e833d01f09705f08609c0000036e80dd33910761e07547b61b1c60a142707d0000036606c671a71971e6e80dd33910747b61e61b0a17f8041390, 0x2de0b37192b746578e80278f7930750121e809c1021be09d29d03306818909c00000200303502f0610106e86bd6a805772d0966e315305204313a7932de7f98065f976e2061f33366510dd33708b0b371933910709c10209d03306807f2290da, 0xd1951137c32c733d3d81021be2881d749a57f29d0660000dd6e861761432b0610000020356e86a805772d6bd01002f0966e31530610527f906607d06f2b709c0ac02f0000020036e86a805772d02f0960106bd6e31530350610527f9806043, 0x3d832b15e0306fa4540a519c0a60006c71310a50000030570dd6e86a872d2de5f93371530b30c471a3d815e6fa45406f32b09c00061662d80106f0000030026e86bd6e31e86a805772d0121532de02f0350b371a1070100ac49001a5340e674d, 0x5f933665115302f01009c0a558c0e811900d2290470a50007190570dd15e0306fa0a56d57d87ce41a0a50000030026e86a805772d05580603507d0666bd6e32de1e88015f933665115302f0b30c471a0dd10701053474d00d1957f67c32c75ed, 0x6bd6e31e81532de0e176c01009c0a577426e7211817240ae6fa0d258c5770e90660000020570dd5f93376d506f1241210fb1740ae0000020616e86a805772d05580603507d0666bd6e30a60a58020a50000030357936e86a805772d2de1e8801, 0x558060435f933608b6510666ae78f6ac19575578474d38a55f7fe2bf30826551b0660000030026e86a88066bd6e315305772d2de03510701007d1e806106678e13a0a60aa7741192e558c2880660000030616e86a805772d05580603507d066, 0x72d7190dd10701032f7282c719583075578474d04738a78323b7fe0b82b928e01a7740eb7bb51a4695607c97be02e3c109c0000036e86a805772d6bd6e32de69c0667f96d65ec2d632f0660000030026e86bd6e31536a805772d2de02f107010, 0xaa2887bb58c0660000020037191bf26e23b0ae0000020576e86a833665102f03572d10701083075578474d04738a7837fe0b82bf26531f51b0a60000570dd5f93376e86a83362c762e5fe32b0a50000030020666e86bd6e315302f0356a8057, 0x3c102e02e0000a63b74a202e0b90a60007cc0d13c102e0a60000e148c0c80fb57409c00000300202f0356e86a805772d71a71971e0e10dd3396bd1070106e32de15306609c5f95ec0a50a600d1955b21ff6cb0f67210ae3df42478e13a15b2e5, 0x26e86a805772d06607b02f6bd2de6ab19583010701076e38b13874d7fe01a0357830470b80eb4690dd3de08846038a0b305a1990e171933923b28e0680800270320ce09c2886fa57f6d578e7ec02e5ed0fb0a60003c202e02e0000a613f468, 0x1071a72d0b306607b09602f7f315348d7b40ac02f0000020036e86a805772d06607b02f0350b338b76e6bd0dd1070102de1991386ab19505a83074d04738a7837fe3de0b801a12308817a0eb4604690a67a32e528809c2900272dc02f000003, 0x6d83946e80dd3390571070350667f93f27f680d09c0e50500a60660002cb2cd6c60a600018b09c09c0006d71d509c0000030026d83946e80dd33910706d3df1a61a474d7041135b22cd0660000036bd6e316109206d0350000030026e86a8057, 0xb45b20500006e86bd6a80575ec0506e37f305000000302f6d83946e80dd3390ae7f680d09c0e50500a60500000020dd0577283300ac02f6d83940105fa01c3372830a61137552b70b60ae0000dd6e83395ae01c5ed5fa33735460901c000003, 0x2d82d73f206d8023081a52655200cc0007f98003f20ba00000200302f70b6e80dd3390575ec7b93303975ed00575317f1ed2d80af0006e80dd3396bd7541951135b26ab0a60ae00000202f6fc6e80dd3391070106280ac0cf53455f06605010c, 0x6ab1100b470f5150af0ba0ce55f78e3083df3b126551b14b5fa0d23300da72a57371010320419b2007691b826f2880a50ce0006d72ba0da0007015510d200000202f6e80dd3391070103970cc00517f0ce0000030022cf2e63976d839470b1ed, 0x3a16d83946a80dd01030826551b14b5fa0d23300da72a05f57371010320419b2007691b826f2880a505f0006e86a80570dd6513365f92833305fa0e900000300202f6d83940ae0506ff3a16fc6e80dd3396bd6a805710701000f1951135b27f6, 0x1330e50000020030576e810702f08c1bf1a58008026d83946a80dd0100e930826505f51b70f23b14b71535e3135fa0382be09e1b532b3300da3453598010a557364e6fa2ae62a05f00070103803800003858f0380000020576e810702f08c6ff, 0x2f10701011209e3131190006d839419b0ca2040fd0005700fa0c84680fb0007cc1da6d50fa00000200302f80010778e3df1bf0b07ee6d83940ae6ff3a16fc6e80dd3396a801070f23b71535e31370309e2701108060e56020a50862b85fe573, 0xfd76926f11912b0a58061576142866df15c1dd3b74c40c812b00000211980202f6ff3a16e86a805701032f5f933612426765112b51b26812b00002f6e86a80102881b820004712824912b12b0003ae2a612b00070c51412800070630a124000, 0x1e81f661e28e08112f0000030026ff3a16e80dd3396a805710778e8003df3ef26f2d88065f933612426765151b2cf1240000030020ce0b01077ee02f6d83940ae0506ff3a16e80dd3396a805701055f7b978e8003df3ef3b11bf08c05f0e50fb, 0xd32e76531320000022658082cf13100000300202f6e86a81070ce7ee12b3970050fd76917f05708c0b06d83940ae6ff3a10dd3390101245342b726f7843de12f7f98065f93362676518082cf12f0000033976d839470b1ed2d82d73f203b112, 0xae6e80dd3396a805710701017f12f0af1321367847fe13912f00000339770b3de1313096511843361ed65665234e13900000370b1424ee5f150d18470d1ed18813600002f3976d83946e86a805710701057f5342b778413165133628c656283, 0x12f70f02f6fc1070100ce0b06d83940d970470709e1105ae7150d720450d12b3970057ee0ae78e13c7844ee0e580005f3df05f0000020b002f6d83940ae6e80dd3396a80571070107fe1310e90e513913c00000202f12b3970050ce0b06d8394, 0x51b78400e0aa31f05f00010701051555f57f02f6e86a805765100f33628c1320d36c62be05f00002f6d83946fc6e80dd3396a80571070100ae0ce0b012b39712f70f0d970470709e1105ae05f5342b704b78413413104b0000020036e80dd339, 0x1951135b26ab0a60e50006d83946e80dd33975509c1135b260d0a60ce00000201057f04b05002f6e86a810755f39746505f74d00f00d00e2cf0aa31f7bb56158928c0b528828662b05f00000204b05002f01055f39746510753405f2652cf131, 0x7c40a62042c850c1125ff2101473182a40660006e86bd6a80576e37f305f00000200304b05002f6d83940570dd10701005f0ce1354651a65341d60665ec7287c30e505963f14711c3e72ac7560590000593c52584354ab0590006e80dd3396bd, 0x1240000036fc6fe8001847b95f13977534651bb7f608634b78475212b00000300205980278e04b05002f6d839470b6e80dd3396a80571070100ce0e51354653df1d68001845ec48d05f1255f123a32f72817a1422c77ce4914aa0e901c103308, 0x1076e80dd33905006612b3df1351bf3b16a805701038a74d78404708c1247b91190747830b802e6d36d56f46fa7635701240000eb4697bb02e0c87c951a02e00000200378e1073df1bf6e80dd3393ef6a80571310e913413923b17f0fd124769, 0x74b05000000200302f6ff3a16fc6fe6d839470b6e80dd3396bd10701005004b05978e06612b3ef3df13512400f1951135b27f66ab1bb1572717037077040d90cc70f7b91377443133b403b1e81b21f661b04107e04b00000300202f04b05978e, 0x7496e378f70b0105340cc12447b25c1e85ae2a212f0000036e86bd6e30dd3395d05bd1c62a20411e861b61e0a11240005394aa17a0cc0006e86bd6e369c6a80575ec2d632f0660000026a878e0508001847495ec32f5f12c70590000033ef3df, 0x74978f0667f98065f93366510dd3370616bd6e310733902f05970b0101a51bf74b5ae5bd00a2a734b47b80176d5ed80433d1320aa32b10231f34534703864e2ae01d0a72093e115a01d00064c64d3693455f71320006e86bd1070dd33902f050, 0x12e0aa74b61b06d0587f907c47b01d0000020036e81070570dd33902f04b05970b6bd6a801005074978f6e30667f90618065f933633712f1bf74b01d2b75ae00a1955e980174d78404732b1323de5fa34a08520901d0000020030576e86a804b, 0x5710701001d04b6e36ab16105f1951120aa09226f1551bf23b7691cf0050fd01d00000335e09206d0aa0000036e80dd33910702a76611611304b00000200302f6e80dd3396bd6a805710704b05901d13a7e215809f03b1120d66e307410a33d, 0x2836530d30000022cf8080d31ea0d30000026d83941cb0d32cf2e765613c00000302a7662341af1390000026ff3a10aa26f2123a910372a71013400000300209f12e1bf12f00001e74a12e0006a872d14f04b00000300202f6ff3a16e86bd6a8, 0x20031070576e86a802f01d04b6fc6fe0dd18a71633912f13405f64670f6ff3a10100c61397101b857f22a0ce0ac8027047b955b0af48d3972e67f60b20050de0470fd2490d36513082cf13c2c22470371d10af00070c5a913c00033613c0d3, 0x4b02f70b0dd3396a81070105ec06632f8062c735d1521955ae8301b802a76683a1af0af00000200302f6fc6fe6e80dd01d18a71605704b6d83943396a810701012f13405f0af3a976972a7101030051d60541138301b802a1af05c0b0054000, 0x6fe0dd18a71664670f3396a805774d00f00d1951135b27f66ac2c71370b46ae32f5f93375fa32b0da5736fa61380162a1874530ef0d55a34ca17513e00000370b6e80dd33910702a7661af11374d83a02113c0000020036e86bd0546e305701d, 0x15900000201002f01d0540576e804b6bd6e313c1b80ce55b13e6fc6fe0dd18a71664670f6a800d1951137f62c713732f76a5f90053371030fd5fa7107690da22a57314814917551a14e0003ae23c1490006d94cd1480000ce6e86bd6e313c6fc, 0x4501480d510c45c19c4577f91ed28e3b72d80950450ef0450006c54d40ef0000c00d50ef51b0d50006bd6e36a86ac2c76ae32f5f93371595fa34b60215e6fa76357315e0000035f962d06f3507f91e828e61b05815e00057e0da7bb57351a149, 0x4b1b80ce55b14e8300050fd76917f0de04713e0af6ff70b6d83397830b815e0450a58061527f91ed28e2d805852c61b74b0332770450000020036a86fc6fe18a71664670f0fd76915e17a10371022a70b33932f0f95f95fe159336337183651, 0x6e86bd1951136ab34c04500000200302f70b6e80dd3396bd05701001d04b0546e30af13c1b80ce55b13e14e83004563f76d1470741e811957f2a21ed2a709701d00000200302f6e86a86fc6fe0dd01d18a71664670f6bd0546e313c010057, 0x7160c264610306970f71045922a0af0000030021076e80dd33902f6bd01d0986e312f0105156fc6fe6d83946a876d1470175d011c3e72ab7562cf1318085347fe30818a5617160ca7695a61ea0970000036ff3a10aa09226f35e23b7690fd054, 0x1076e80dd33912f70b6a805701004b57f0b70ef1ed0ef00018c66366866a67270a66b66c39267167018a6be39d31139c1cd71010310438c0ef00000200317a02f0051076e80dd3396bd01d0986e312f6fc6fe6a80570105347fe0ac78e18a469, 0x9826209700001d04502e74d02e00000300202f0ce01d70b6e80dd3396bd6a80571070105150986e36ab12f1950478307840050540977830b80eb0af6284690c205806961c65715232f0ef3de0885ed3f257e78e0b702e02e00000200302f005, 0xdd3396bd6a80571070b00af6e312f1a61350aa0ef1d60fd4aa0cc17a8021251040000456ff3a16d839425825b63f1473e72ac7560fd0000020104652b70ac0ef0000036d83946db34c09701f05c3a976972a19b7102041030af0000036ff3a1, 0xf412670d70f21c0f400000300202e0101076e80dd33902f6bd01d1040986e312f1a66ab1b814f0456ff6d80571bf1d625e0aa5343df0ac8020b71255e952c17a28675449148c0c87597287ce0e84df11900000202f6e801002e1b814f01d045, 0x3b11210a34e5e92864ed0b90d121421951a0b87bb0150000020036a80540ac33912f1a614f6fc6fe6ff6d83df0b75e923a52c2867534ed39f0c85600e80f46f40c80000e836f6340f476c71971a71e12621b6cb0f40000e836f6346d36fc70b, 0x6a805710701002e1b81040986e36ab12f1190052b70ef0ae7ee0c801530826551b2684e028c0b560401500000300202f6d839402e1076e80dd3396bd01d1040986e312f1190ef0ae0102b70ac6ab1b86a805765101501733665628365265334f, 0x6d261513f1843c10c80000030021a580202f0056e86bd01513c6ab6e301d0456ff70b6d80dd3396a80571070101161230881552991cf5ae16505418823a5fa33233714b28330826553052029c02e00000300201d04502f6d83946e80dd3396bd, 0x6fc6fe3396a808819411671018a1037160e800000200302f0051076e80dd3396bd01513c6e312f01d6fc6fe70b6a805702e04b18a7161340c80881af02129902e0000026fc6fe18a71664670f6a810371022a78e0ac4607f00f9456494183030, 0x2880b82041030f96a002e00000200302f01513c6e86a80dd05710701d0450050e87f04606bd6e301028705404733912f50d4121040b81190eb4690c20270b800000310763f14711c2ac4f611900078321763f1040000030282941d10f4000003, 0x370b1af02129911900000210702f6e86bd01513c6e302e0aa0050dd33912f01d0450570107840e87fe0c81040000020038020ac02f0051076e80dd3396bd01513c6e312f01d0456a80570101a502e0472870540e84600c81161230f4249, 0x2e0000020031076e80dd33902f6bd01513c6e312f01d0456a805701000502e2b71c05342870e814f6280544601162880b82041030f96a002e00000202f0051076e80dd3396bd01513c6e312f01d05701002e0aa1041191230881550c87fe02e, 0x202f01d02e1076e80dd3396bd01513c6e312f1bf0aa1d60fd13a1f30453c574d70b83a0211230f412524917a14f4aa0b800000200302f01513c01d04570b6e80dd33905710701002e1bf1f38305341198021231557fe04b2490280f4209248, 0xb80052b70ac1885e947732b1fa5fa5ed7166550e01030f913349401500000200310702f01501d04502e3c56e80dd33974d70b83a02113c1230f40101656bd6e312f0571bf1d61f313a0aa0fd0b88020cc53904b0737931e60c20270b8000003, 0x156743c583a0220102871ac80207170b5ae02116518802930902a5f100801d1550f41cf24904b00800001e77001d0000020030106e81070dd0576a86bd33902f6fc70b6fe01d04501513c6e36ab12f02e74d0b083a5ae02116508809a4607f0, 0x72e2870ef6a81ac80207178e3966e783a3c55182e600823533924984305e01d02318402e0af7665ec5f111232f7dc1e96d330301d0006bd6a87386ab5e932c6f45fb6d033320260465233602e0006bd6a802a0f46e37f319708801d000003002, 0x11902968381e30114f24924802820901d00000300202201001567400572e2871ac80201d2cc29c5181a50160ef6a878e3966fc6e723533906305e30165b02f1553034494ae6f40bb02f0000031971af80d02f000003002015005016674022010, 0x1182a02a20d606300000200301d69c6bd6a802201001567400572e2871ac8026e72cc29c5181a512e6e30985ac5ec05e32f3012d614f78f1b802302a02f00000200301500572e0220106742871ac80207101670b6e70ef01d2cc29c5181a502f, 0x8020713c509a14f1b824902a0f46e311235e01d0000026a802201001567400572e2871ac78e39601601d02f06309a14f65b1b883a0080b80080000036fc5f55ee0fc4491551121ef79b0b80000020030220156e76740101cf0784ac09a000003, 0x5e20747604902f09a17a0eb3e51e73b81a709502f00018b14309a00018b1c502f0003af28901d00000200302201001567400572e2871ac80278e6bd00880002301d2cc29c5181a50aa3df6e314f02a1b80080000026bd0220100156742871ac, 0x4917a0eb0673b809505818017046a33f03361f09a0005aa5b807e09500000200370b02201001567400572e2871ac80229c5181a506d0160ef2a21ed1b772a71002380d78e3966ff3a16fc6fe6d83946e703f0a67787696475ee24a0c60fc01d, 0x2cc29c80d5181a50aa06d31370309e02f02a5f385002f00000200302201001567400572e2871ac80229c5181a506d2f90080166e70ef2a202f5f409a6791a36d202f0000030022a201567402201000572e2870230081ac80207178e3966ff6d8, 0x70b1b683a02902a1cf3035aa5b46d209e0aa74426f35e3a976923b72a19b71070d2041031885b55ee08836f5ed09e00000278e6d839470b09a5f44c764618870f70d19b09e0006c544b09a00000200301567402201000572e2871ac800023802, 0x6ff3a16d83946e70aa26f35e3a976911223b72a19b7102040a605e1032580492d511a17a0583b80a600000335e24a1006ee2530841d10a600000200301567402201000572e2871ac80202f3c551829c2e680002300878e3960166ff3a16d8394, 0xb86791a36d20b800000201500501667402201072e28709e0ef2a00a61ac80202f3c551826a80000807178e3966ff6d825804911a17a0673b80585c813046a26003361f0b800000200301567402f3c502201000572e2871ac80002380278e396, 0x6d86e780002302f3c55182e609e0ef0a60b85aa5b805617b5240950863132a27031b51ed2703586335ed3315ee33c0bb6f47e305e7bd43502f0000033c51795cb08211c4252580bb00000200301500501667402201072e28709e0ef0086e72a0, 0x2a12a70b80bb0fc4762070c836f5606d27bb0b800018b1db0c800061861932f0bb00001d2886180b800000305e11c5bb0a60000020100156742871ac8022f926a51809e00000200300802201001567400572e2871ac80278e3960166ff3a170b, 0x713960166fc2a102b0bb2490fc01d4760e856083a5f55f40af01d0000c87cc6346d37630e80007bb0cc6d20cc0001773170cc00000201567402201000572e2871ac8023c551829c11500802f5c35b85aa0493960166fc6fe3090291b70ef063, 0x5182e60490085b805825842521e1150cc39617a78e0eb3b802f5c35aa1e90166fc2a701d0ef7c00bb1b683a28f7563035f55ee26433e6d20fc2a436f47621663401d0007c87807c00bb00000201567402201000572e2871ac8023c551829c02f, 0x106742871ac8020490085b805802f5c35aa1e978e3960166fc6fe6ff70b6d83c525811551821e2e65240b801d2a20ef0bb1b683a28f7563030215692646d26d36f470336f2880fc27139f01d00000300202201001567400572e2871ac8023c5, 0x2871ac8020490eb17a1e902f00878e3960166ff6d85aa5b85c30583b801d2cc29c5181a55247536330b80ef7e10632a100b01d0000020033966fc6fe1b602979d3031af1196d37286d576657e6376fa79b39f0fc0b800000200301500572e022, 0x695c80b846946a1300080002600276200ef2a00b800000200302201500572e09e02f0080106742871ac80207178e3960166ff6d804917a0eb01d1840230673b80690b82600276200ef2a001d00046946a1800b800000201500572e022010674, 0x46d26410aa2ad0be36072e3965236370bd0165240a01a32a03a24950160006d36d237063436d32b1ae1933580160000020030226ff6d80156e767401000572e0163962871ac78e80207100802f09e0a604901d17a0eb0561840230673b8058, 0x220a679311206506d6748301f370b01025e1ac09e80218418d05661c0eb04b0581b82493c476629902802102e02e0000020081d61bf0eb0e618d80201d0000020030081d61bf6fc6fe6d83940226ff0156e763f76d05e11c6797390a66445cb, 0x5f16136a86bd6ab32f7666d31b87ce14f28646605a7bd02e0000020030156e70220a60081bf02e72e0ee13a1d67932aa67483005c06d11203b6fc6fe0101052a90f118d05861c1f078f6d62907564952b402e0000020030081bf13a1d60156e7, 0x2e7f91c80151d680003167453a01053413a6fc6fe79301d25805a0ee2a953917a05878d2b445a1fa18a66d02f06700000647202f0000030020081bf02206d11203b01567483013a1d66e70100a60657932aa01d02e26d33e5ec3627086d6056, 0x20030080160150221d61bf03180218d39617a13a01d8003b805806902e3130aa1e967483001024a5d35cb6bd14f2536e31b81b577802a3c51af0670000030020081d61bf0220156e706d02e80003106705e00402e0000020030081bf02206d, 0x70b6fc5b45eb1032881a703346a1800362b148c2097bd0fc6f40cc0000030023961b62bc02a5b409a1030bb0000020670150220081d61bf03102e31370372a7100aa0161e96748306d83940106a86bd04b1036e31b820413922f19b7690b8000, 0x1d61bf03180218d17a72e09e39613a7932aa01d02e6748301f36ff6d80100aa8003133b870306905872a7100670b85245c81700bb1b80cc0ef5ba1a71030670000036d839407f03341f46a3c52580362b11d15233580be63d0ef000002003396, 0x17a13a01d6d872e6ff5241843b80585c806906709e02e1e97932aa6748301f30b85b40bb20409a50d1b60de7100cc09a0000023960b80af5ec0bb32f6d31827bd1e70b800064670f10371045922a0bb0002d56ed2840b8000002008016015022, 0x80218d39617a13a01d6d872e6ff5241843b806906709e79302e1f339420450d21071070f7157502ce35704a0b80cc46a2606207a90b80007050cc0cc0003ad1670cc0006c545e0b800015d04a04a0000020080160150221d61bf03180218d396, 0x17a0bb1030697103c472a02870326410221e2942581af09a0000020030670080160150221d61bf03180218d17a39672e01d13a6ff3a16d85241843b806905809a12e0b80bb5d203304a3a07690c604a0000020030081bf02212e0160151d6031, 0x14f24984302b02b0000020670080160150221d61bf03180218d72e09e02e1e939601d13a7936748301f36d839401004a6a86bd04b1b824909a20450d7100b821019b6e376913904a0000020156740088301f301070f7502a42ce2940b8000003, 0x2b40815ed4a55ad0da33057e1822724a400800066d02f02f0000020030160150081bf13a1d67932aa67483002b05c01d0101b80f802e00000201601d0081bf13a1d679302e1f302201572e3960311e909e80218d17a06704a5bb0693b83c40cd, 0x1d00001e15401d00000201567401605a03c10c4b61062180160000020080156e763f0040121a10160000020030156746fc0226fe0081bf1d613a83001679301d2aa02b05c06405a0ee1052a90f118d17a06905802e14f5b85d302f1fa05345a, 0x13a79353a05b05c02f00000200871a71971e01578676d0741f528402e00000201567401002b0ea0ec0ac0472b702b0000020032a900871a71971e0156741f38302ca0f14b622905c06828b0955ca28420f02b10a02b00001e73502b00017b01d, 0x5c05b02f00000200301d6cb21a71a71971e0ac7a30313cb20f0562ec35e02e00000201d00876c6606c638b2bd7240d96cb21a5b401002b02e02f78e03104e1bf1d607479302b0000020030ac7a32810310000020030156e76740102b71bf1d6, 0x4917a0eb3b80320685ca5d62c222124346a03602e00000801615102b6a802b0000020086606c638b76c0156e76740101517b65b416b2bd21a7240d901d02b02e02f2b712763f6791a17280763405ec02b0000020036e76741bf1d683053a0e6, 0x80227e5b40188170160000020080156e767401002b72e5812871ac80202e1cf27e63f0181a101202b00000200301502b72e5810106742871ac80207178e09e3960086606c671a71971e38b76c1517b65b42bd01d7247a304e0d92d51110746cb]
private def sub_c_0_10 : List Nat := [0x7124901824a0101b80156e767963f00826d37a16310207a29404e02f00024a63f02b0087197396445bb5cb6412ad25381f2ce04802e00001002b1b801600838b71974122f5b401800000202b0080156e767401001672e5811b72871ac1cf803, 0x156e767401063f02e75504783074d2cc25f00414d7411a17e137a23b10229d00400000201501001800472e58102e1ac02e0000028020180040156e76796d36d276d63f02b07124902e37a3641026416372b33795cd02f32c02e00000202b802, 0x200300401558172e0100161ac8020490eb02b07124978e09e0181b800876e38b14c71976c6742cc29c5181a50c31022ce2430f304802803701f41f48006504379302e00000200401567401075574d1272cc01600000200301602b00838b719, 0x24a02e00c77810d5b41020b32940e325f00400000200302e01002b0161b800400871901567411201f02a5b40b30e300c0e71bf1d613a0eb7930f800c00000200301002b0161b800871901572e5811ac02e23304e01f02a0296e32846bd02e000, 0x160033b303c0000164420370000020d003600000201a01a0000020cf02f00000249002e0000020ac02b00001600209b0180000041ee01600000305c01500000800c0dd0100000047ed00c0000040db00800001001567400802b0040161b8018, 0x20ec0580000021f304e0002ca0f14e302829404b04b00000324304b0000160120120007665b40b301502929960e2330182c102b02e02f01a0365190e603703c29c2c404014402800904808108502704904a0007231290490000032a9048000, 0x5b00000301607b05a00000323b04b00004a63f0127396416442ad7665b40b301571904806804b04e2c101a02f03d03d00004804a63f0127396416442ad7665b40b30150292992332c105802b02e0a415a51903c03d04002800904908503d000, 0x760760000cb5470760000164400710000160033b104900002960e02b02e51906929c04002800904908500900000322b06900000213a0680000021d60670000021bf0640000e16cb0f65b40b371976c2c102b02f50b12011e7a704b05a78f5f0, 0x6406704e06803d00917a04951d7a35f05f420f03d00000278d03d00004a63f0127396416442ad76d7665b40b301502929923371a71971e03d01922105b06406704e06800904907117a0767a37985f07a778f01900071a71971e51d5631c778f, 0x7386e381e05a0182c103102e02f01a0360e603717a1440484e202700900000301f0190006606c671a71971e76c2337662995b40b301504a63f0127396446412ad0190bd12c6cb1e33940be03d2c102b02f01a00951d11700900002971a71971e, 0x2e02f01a51d17a05b06a4a506922e07628407a08205b00001644507a00000219e07600001606a06a0000160d805b00010604a2c102f04a00003d1062c104a00002b01a0e603d00067411301f00071900901902a0295b412328460a0b36e76bd, 0x6e81a16e709a00001f00976e38b14c76c04a63f01273964112a05b07a0b307b09a7e10314de05b00000647009a00000328107b00000210c07a00001f04a63f0127396416446606c671a71971e76c12c6cb1e33940be3900bd0190c41ba2c102b, 0xbe00005b71901911200963f76d01264409a0b31ba2c102b4de05a2a203e6bd2356e32a709e07f0240b80481a10f26e70a80340bb0000030a80a80000030163b20b80000160032de09e00009a7396416e86e767981403e5bb03e00063f6a820c, 0x7f947b0de0002356606c671a71971e0d00d822e1e33900db0000031ed0d80000034240d00000bb05b01f7190190092c102b02e0364de0c603703c05a1440cb0486bd07f6e30cc0000163fb0cb0000167a20c600007a4b60be0c3000016002174, 0x7190191122a22a70241a16e705203478f06603400063f76d0122ab6440cc00076d3e72e03940bb00001f71901911200905b0bb0c31ba2c10cc02b02e01a0364de0c603703c05a2a21440cb61f0486bd6e309e0db78f0de5f107e61b05b00078f, 0x1609603e0006606c601f05b01863f0126447396410bb00909a0b31ba0cc06806706471901903e6bd2356e309e07f0340527a77f90490e30e717a0340000023d90e70000160033ed0e300071a7b448d02b05200063f01203e6bd6e309e76d, 0x1504003e6e36bd6e86e767981424a06e5cb2530c504000063f01273964133d09a0b30650521a10400886e76e80dd0144600342884df5607cc0400000042f103400000971901901f05b01863f01209a0b303405a03e5bb0521a16db6e7123019, 0xc305b0000400090961ba0e306406701867400d1956e87ce2c72350ec5e70ec0000342884df0ec0004654de02b0e30000021a60960000400095b46e35eb0b36bd0341ba6e828867458901802b46505b00001900963f01273909a6410b333d1ba, 0x6380ef0006741956e80570452c76a803432f28858c05b00005a63f01273964464133d33f6e379b5f46bd0562a005200001900904005b03e0ec0150e305208801834c60d0400000b36a86e86741060c30ec00004005b09e0ec0b36a86ed60b106, 0x24e04000002a0296e35f06bd2a02845f429901900000901904005a0520ec1ba05b0c600900001505a7190182c104a02e01a0360370c603c1440cb0486bd6e309e08307f0ef0f261b5f10a161e7f904b0db2a20c600078f2a00db0f200008207e, 0x74d0200055193ee04d0006743962760200006e762802604d2690ad0ac4900cf3960201ee7b700781d0e467924d0e600700001643c0f200001600324f0db00004905201a23105b0c60000160033df05b0000030163ef05200000204004000001e, 0xad0862a217b55f2307557694de03f09b6796d201b05c7c660704628c0220005aa0295b80896e86e767435e2a175c3d67554de09b6798156d232705c0ad00001e05c05c0002a722d5cd4373595dc05c0006e86746280ac0cf10c39605c0bc830, 0x51ee3df19e0c704609b17a1443da76d15f0460006e86e724f4420950e635d6791a36d209b0003df0c76e86e728e09535d0624420e66791a36d20460006e80070f004d39667410c0cf0ac6e76fc6fe0390222311ee0891575aa5b80292a7, 0x6e867462870b0ad79c8440ac4903960460392311521ed5aa2a20294de55f75504600070b06d0562311520ad0000565aa04d6e83964906e76281f322b0820ee05e5c31790820006e86746d60461f383005322b66d19a08209b09b00000647409b, 0x50075f35ad5ed2c33310da6c61d803f1a95a16d20220260000042ef0220000020164480070006e86e76746280070f00ac4900cf10c39604d02209b0950820260055c31ee05e24f0e61442a90050007f90460261565b46f66db100819026000, 0x6e36db08307f5100ef0462a22a061b5f10a161e7f902d04b19b02d00070b61f0d81f00de5f104600070b0400951f02a005b0d82310400000150190090400260260000262a22a00560260006e80c678f5b85aa0950862a72310db1900f202b02f, 0x1a02f01804a7930480820005bd5ae1b276d0742a73790245f16418147f90ed6e702400078f5bd0de61b5f12a70460000266bd6e323501501900974b2a211207401804a2c102b02e02f03679303c03704817a02d0400006d83940406bd235, 0x6e704a81e04000000312e02d0000150190261ba0260000150190090266bd2356e30400460760687e22c111202e02f01a07403c04a03717a14404802d02600000278e0460000150266bd6e36db2356a80090400c678f04607f0240180822c1040, 0x790002a111203b7490151ba02a2905b404004902f01a07901804a7931e104000002d1076e72a111203b7496d839463f3e781437a84b0651451ae2a00790520790000151ba02a5b42a111203b2900760680c72c173802e01a03c02d028107488, 0xc602b02e02f01a2a00790561455e91072307380956e73a976981e72a01804a08279371004b45b50909b0ac19b6f40280a42040e811f5a17f32c408008457b0820000021c90ac0000020160030c909b0000040950950001772f0095000003118, 0x292905b40820460760680c71582c12351455e902e02f01a09f15025509503c1071c83a976945b5090286e772a6f48147100e80a45a17f329c2c433e08457b0820000031220a400000309f09f00002a5b42a111203b2900297490096d8394049, 0x19b20411f3090ac6d202245b0260000820090260402a10156ff3a10460680c71582c16a823514502f01a09f1502551071c83a976972a7100a43090ac6d202245b0a40006a828609510945b36f6f40ac0000090260402a111203b0156ff3a102a, 0x21350400000150096d839402667400d1950e56e81070dd0570450296a83391ba12f2c728832f5737cc75a4660260000150096d83940262a174903b0400820a40490c602b02f01a2a00790561076a86e71452308143a976901872a04b710, 0x5e00001600307807800063f0676d83941071470170140a405b3e72ac0ac7560ad8004ad0b60000164910ad0000020b60ac00000311c0a40000260150096d83946741950e51070290861ba0400960e305b0670790ba3d608200080018416c079, 0x180b66e781e6796d20bc2310c90491f00cf3091bb05c6a873828609507410919732b0890006796d276d0895aa5c305c81532705c0008000ba55f80d0cf00002b55f80d3f20052860955890c900067907805e05b0a606e0ba0880bc00000305e, 0x7595ae0887cc11b76534e5ed47a3366560da1fa0e40074530ed00700000219c0ed0000027c60e40000020030161570c90002860955624e145b0e80c86d36376343700bc0000640680180b681e6e70b60000820260150096fc6fe0400960e3067, 0x2c102b0050bc76d85681264410203b0a417e23100500002e02b04a0360370621440bc00001508902a5b40290820260096fc6fe6bd2357386e30b62c102b02f01a0bc6d25e95fd5f645b7c30c92880221070dd0571230aa33232f15529905f, 0x10203b6410a436417e59263763425005376351c0530000042f405300004e0680f202e0530690280280000064640530000022120070000820260150090890290071b65aa19a1fa1c10050680180530f276d02b85681264410203b0a417e231005, 0x5b40287380b62c102b02e02f08904a0360370bf1440050000030f80bf00063f81e49c6e71071475d00532ac3da0890000040030bf0530000151ba0290076e81b619a6e71fa1c10282c102b02f0bc76d6790532601663da0280006d363f812644, 0x7f606632f0280b47f95ed32b05974b2a207161372a6fa5734f07cc08200070154907100007b74978f6fc5bd00a10b7e20ea0711440590000160590280006d83946fc02b02f01a07a6740e504551960f0b40260000090150260820051ba02a029, 0x2a733c8000f050b0820000040f00f00001772fa0f000000309809800076d63f6bd6e36a802433949c6332c77f95ec5ac32f0bf00004a0c30b60006bd00900502607b7496e378f6a86d83946fc67400d00e1950e51070dd05704513c2c733960f, 0x1af0b700076d63f2356bd6a86d83946ab7386e381e6e71070141475d00a40533e72ac3790bf4a65e92af0b70530002860950d10b951a0bf00000900502607b6bd70b78f7496e30820b00b663f76d1e82a20bf0983401076446e781e1a16835bb, 0xb00b60530740d16e707881e6792306836d26d301b7690f00f325119751b32b0f86345ed3701a27f90fc0000022cf0f80000042f50f30000031420f000063f1e86d83941070dd05714713c0a40980b73e72ac4de4a61848008043090d1000003, 0x63f0983401075bb6e71a10fd0000027880fc0006bd6d83946fc67419501f0e51070dd0570456ab76633960f0b45190288007b90820006bd00900502607b0822b60fc67419501f0796ab7664de0790000090050260822b623507b6a870b754, 0x53a04963f76d6790cd1848006d201b05e1a15aa8150f325137a19032751b27c08210408200000278c1040006d72df0820000090050266ff6d86a86bd0790640670680490827540b00180fc53a18480052c6ab6ac53b0fd5ac5ec7b932f02c079, 0xcd0006e86e767901b0f30a625151b0f86d36d276d63f6ff3a11a181537a36437959232733b10203b6375ec63437717e25013376322654a7591500250c71974a22d219802500000203a03a0006e86740b07546e70266ff3a10640670680180fc, 0x2607b0b07546e76ff3a11040927f96f563304405e15004400076d6336e86e76796d363f70b24a06e0a07781d25f307708834b2d01050f063464181237a04426c5cb3580440003493435de10500007b02524a5c35bb0cd78f2b6104000003173, 0x820b602607b0445aa78f2b628403a4de7665b407724a0cd5cb24408d67906e4b609210450d71010f1052530cd00000310510500001e3cf10500070c50a1040006796d276d05e6f481423136010203b17e0770000050796e86740090820b676d, 0x2863375ed06f80d0877636f47d07cf46603a0000576e805f03503500000167419504513d14060f0090090000160030df0090000090050260796e86746e708207b0b603a0445aa28478f2b64de7665b40770cd0650050000090796e86e7005674, 0x13c1ba06d5f15ec0a80c933002d5ed7b980d02d0006e80dd33905701a02f02b13d6d839400170b6fc0aa03a7f90c905b0440d85e911e7e209528670f4e15620fa06d00000306d0440000014b103513c6e86a80570dd13d8065fe0a55f909532b, 0x2d6e70050097332c101a0154b113d0015f10a606d0bc78f0c705b0790005ac5ec5f16a868332f6d36d02026513366052836564b065333334e0c95bd80c1b233016145d61706d0000050097332c101a02f0154b113d00170b6e80dd057339035, 0x1ba14423504807f03f7f90c905b04461b7e215f4e202d0006bd6e307f61e0bc08107251d5ed5ad03f25832b0da52b6d227203f0000032b40bc00001624d0b60000050097332c101a01513d0010820bc5aa78f0c705b0870000030043ee082000, 0x3e05a6a873845263f0cc81e0126e757d0dd03f01414701706010703f0006bd6e303e0125bb4526a80b306a06006000001606006000001607003f0000050010097330152c102b02e02f01a02d6e70790aa0876bd0786e304a2fd03602a0370b6, 0x2d0056a86bd0b30152c105d3f102b02e6e360d05a03f04a2fd0360600371440484e20271621ba2fc23535d5bd0600006bd00502d6a80b301505d6ab6e303e5f105a3f160d2c102e02b04a2fd0360371440484e208003261c0600006bd6e3, 0x7680180150f263f67908202e0120691a106e5cb08404a00000502d0c40606e86746e773376801507005d0295b41ba04a63f6790121a106e5bb5cb03e0a03460c502d0000050606e86747332c102e01576802d04a03609b0cb04a00001643d070, 0x301611601800000302101700018b1ce01500000473401400000502d04a6a86bd0140186741950096ab0b305d01500500004a02d06800500e7337680150f202b03f0010786e70140170ac01400003f05d03f00002d06804e0056e86746e7733, 0xb73c51126fc0570147106ff3a101570370b50d70d0f570f7072046e86bd6a806406704e06821105b4c80af6e35db02d04a65106012835708e06e04a0000031d106e0000027c406000000420a04a00008a34f0ff3d502d00029c2c451f021000, 0x3d86fa0600000050080dd00c6fc0570147106ff3a101570370b50d70d0f52046e83396bd1076e312f09201302d02d0000026e81126bd5db0b51236e36a805710302d6515f832f2880f949448f7c602d00000302302300001f0050081070dd00c, 0x33de0780000050086e80dd33900c70b01705701471050d70d6ff3a10157036a810730714a01f0b77688212fd0183c525802104a02302d0af0600a812f4657b902f02d0001120080dd00c05701471050d2046e86a80927f98060a58010f95f7, 0x81070782580dd00c6e833901802d0570147106ff3a101570370707908044c2c402b02f01a4a551d17a0790000080dd00c0570147106ff3a10157037074c844c02f0800000050080576e86a85ec32f05f69c06809602378f7492d6079000016, 0x6808a21109b7810a00aa03505b0ca1b21e817a80004107261e04c0720000030410410000164aa0a000018b21309b00000201625e08a0000050080dd00c05701471050d2046e86a80230e30927f978f8060610f93d80306fa7276d5087000005, 0x8a0000080dd00c0570147106ff3a10157037077046d839403b11233e1602cd75655f7c802b3a00870000160033ea0790000050081070782580dd00c6e833901802d70b0176fc0570147106ff3a101570350d70d0f570f2046a8079087064067, 0x157036fc6fe2c47c855f02b08a3141bb04a58e10a4951020b635703346b0bc00000321e0b60000081070a017a0dd00c70b05701471050d70d6ff3a10157036d86e83396a851d08a18431402151f5e95315bd1a93604c46f42da0b5000002802, 0xaa17a0870b52c40bc55f08a31404a5bd10a2e41020c53470900ca04a0000032090ca0007015590c50000050086e80dd33900c70b01702d1070180726bd0576a80af6e312f0e30670782580960400a00aa08717a78104e01471050d70d6ff3a1, 0x3396bd05710706406708751918480052c6ab0987b90280b500000341f0870000164ac0720000050080dd00c1076e833901802d70b0170570147106ff3a101570370770450d70d6bd6a80783c52580720af6ab6e312f0e309604006704e0790a0, 0x720000042f804a00002d0050086e80dd33900c70b0170570147106ff3a101570370770450d2046d83946bd6a810701804a0720b72cd0b50230e378f7496e30980667f98060615f90f933608b3d86510300d53d30180000080dd00c6ff6d86e8, 0xdd00c0146e83396a810702802c7c332f3d83bf0300bc0000050080dd00c05701471050d2046ff3a10153a96e86a80230e378f74902c06632f0f97f95f93d85ed04a33708b0306fa14932b0383d361320d0c00720ab0007020720720000ab436, 0xbc0fa06100057351a1490bc0000080570dd00c0147106ff3a10150710d202d0ab00000226502d0000050086e80dd33900c70b0176d83946bd10702d01800f00d1950450e56ab0f079d6ac0ab06406706805b7ce0bc7b90ba018000005008057, 0x4940f90170000050086e80570dd00c18480023a3391367b95ed7530ab0000050080dd00c6fc0570147106ff3a101570370b50d70d0f570f3a96d83946e83396bd6a810778f7496e30980280667f98060615f933604a3376510ab34b5e9095509, 0x46052c2990f90646a00130b500055f4de0670230000080dd00c13c2991230180000050080dd00c05701471050d20470b70d6d83946fc6e83396bd6a81070170180ae0e20b40261190b70b50230614de0131848000ab34c6ab5e90bf2866d3728, 0xdd00c0147106ff3a10153a96e86bd1076ab0ca5e908809532b2861090cd0000031080ca0000021a50c50000050080dd00c0576e818480030923a5ed7530b513c6db7b90b50003090050080dd00c05701471050d2046ff6d86e86bd6a86ab123, 0xc50643141880131121b25cd34706e0cd6db0830df0865e90bf2866d36d57286f457376301800008a0050080dd00c05701471050d6ff3a10156e86a81070e90d502d51b0d226814b4e00df28c1280df00001632a0df0000023080d5000008057, 0x1886ff3a101506401306e5e90f00e901c0d502d2030d206e0000080dd00c6e86a80570bf2866d36d57286f457376306e0000050080dd00c6d83940ae70b05701471050d70d6ff3a10157036fc6e83396a81070e20b40260180960230b505b052, 0x50080dd00c70b05701471050d70d6e83395ae1886ff3a10153a96bd10706e0880984606ab5e909532b1090ab14906e00070154d0ab0000460050080dd00c10706e05b8000ab7b906706e0000050080dd00c70b05701471050d70d6e83395ae, 0x5e901800013f1755090bf0000050086e80dd3390170185b21060b007a7335ae00c6d83940ae6fc0570147106ff3a101570370b50d70d0f570f7076bd6a810704631403b11206e13c2901556e30fc0b546905414422345906e00001677e0b5000, 0xc10778f1580500540000160500500000050080dd00c6d83940ae01705701471050d2046ff3a10153a96e83396bd6a81070185b273307a0b006e02302913c6e31231550fc0b505408c0884607f00f94946fa1496d50bf4a20da5ed0ab0c9095, 0x153a90b20196d83940ae70b06e08c0617f95ae2a274b1e80710de61e1240810410ab1440190000030163e00ab0000080dd00c70b6e83391070500d87e274b04408c0000081076e80dd33900c12f70b6a80630660d878f06e0000086e80dd339, 0x6fc6e83390180e27335b20180000050086e80570dd33901800c1070176bd12f6e36db02801471050d2046ff3a10153a90b26d83940ae0190640675190180000050180540086e80570dd33900c1070176bd12f6e36db02801471050d2046ff3a1, 0x920610000570dd6e832b3305fe04c0000080dd00c0570147106ff3a101570370770470b6e833910706406706879301905b3c525802108080009b06151d04c2e40410210007015550610000164a90190000050080dd00c70b05701471050d70d, 0x8212fd02105701471050d51d7800630aa07151008007f0710000034220800000080dd00c13c05701471050d10709206051033d07f0b60710000080dd00c6e86a81070637b90630000080570dd00c0147106ff3a10153a96e86bd1076e305f0ca, 0xc915803a0130130000050080dd00c1070174b103513c01813d1957688212fd0210570147106ff3a101570370770450d6d83946e83393c525807102f0802d746551f1e812f7805100710000022e60800000080dd00c1074b103513c13d195768, 0x51006300000403a03a0001770dc03a0000170050080dd00c4b113d04c01c80d6e83395ae06113c0181957688212fd02146504002b02f0130350000050081070170dd00c13d1957680710194b103513c0188212fd0216ff6d86e833906352c0aa, 0x74b03a01301c0000050080dd00c13c0570147106ff3a10157037077046d83946e803a33910702f2d72d80634651e812f05461e47761b06b03a0000050080dd00c13c0570147106ff3a101570370770450d6d83946e833910702f2d74651e812f, 0x400130000570dd6e833233760503a0001120050080dd00c06113c0570147106ff3a10157037077046d839470b6e833902f2d74650d806e0600350000050170080dd00c4b106113d04c0181957688212fd0216e83390571075ae01c80d035028, 0x1363130130000050080dd00c70b05701471050d70d6ff3a101570301c3070174b106113c01813d1957688212fd0216e83390130d80607b906e0130000050080dd00c70b05701471050d70d6ff3a101570301c3071120174b106113c0182a2013, 0x500680210000050080dd00c06113c6e833905710702b04602801c04005b01c00001612b01c0000180170050080dd00c70b05701471050d70d6ff3a10157036e833910713d4b11957688212fd02104c06113c01c30711203503a5fa80d013028, 0x32f0f95ed5f93d832b20304a08b0306fa14903861320d3c80720c00230000050080dd00c06113c01301801705701471050d2046e83396a810704c03a5fa80d01c02312f0540660217f96178060f906f3d86fa01c0000086e80dd33900c10708c, 0x6e83396bd10706113c01c0f06ac0e90230e304009606705b0280cf01c0000050080dd00c06113c0570145ec48d7280ac0280000080e90dd00c06113c6fc0570147106ff3a101570370b50d70d0f52043a96e83396a810712f05402102c0667f9, 0xc20300000050086e86a80dd00c05701471050d20401810701c0af0170884600f93396bd6e312f7f06ab0136ff3a10157037076fc6fe0e30400960670aa05b1f05e923a5fa2073376fa15c2836d54560ac0280000130180170050080dd00c70b, 0x86e86a80dd00c05701471050d2040f917a1440354e227702b6a00400000080dd00c1556e86a805701471050d2040f910706406704e0680197933c52580f40a017a0351e64e36a00f103d46a0380000086e80dd33900c107030027035000003, 0x630000164ab0600000050170080576e86a80180dd00c10701c0af0884603396bd6e312f02804512303804015501471050d2040f97f06fc6ff3a101570370b70d0f570f70704e01a4762c94560506d504e0007051410500000190a025804e000, 0x3a101570370b50d70d0f570f6e80bf6d26d509505050905000000501700801c0450576e86a80180dd00c1070af1230884603396bd6e312f02803801471050d2040f97f04766a04946fa6d521403527703500000810701a0c50600bd1c6469035, 0x71050d2040884600f96bd6e312f6ab04501303804004e04607606303502f05006b45b0955e95f676519d11444e0130000080dd00c0570147106ff3a10157037077046e86a86d26d56f40956fa2db56206b0000050080dd00c6fc0570147106ff, 0x8a4a747c1460180000080570dd00c0147106ff3a10153a91070aa26f0170000050080570dd00c0147106ff3a10153a96e86bd6a810701801c0af6e30130aa26f0130000050086e80dd3390170576a801800c10701c0af1230282995ae155014, 0xb70d11230180000670080dd00c0570147106ff3a101570370770470b6e83397532d80d801c00000500801314763f2ac0dd00c1070a46e833912f0570146d83943e770b71050d70d0730e70173a00bd7560806fc6ff3a10157030f570f51f17d, 0x147106ff3a10153a909714776d70b50d70d7033390463142a70520990190000130050080dd00c6d83941473e763f2ac70b05701471050d70d0731070a46e83395d076d00e12f0e70177563a00670bd0180c53c501c8560460a001905b768191, 0x6bd00c3396ff0143a17100153a901363f0186e30971e80190540212a20240050000190130050080dd00c6d83941473e76e83395d076d37963f2ac70b05701471050d70d0735632af01c01900001363f0050086e86bd0186e31e80dd00c107057, 0x190f20d60460287537e23d602902a5f00350000056740470080690207840cb6bd6e309e02a5ac5f102402800000301610102400000201626b02000000301604f0190000022aa0180000020200150000028300130000050086e81070dd0576a8, 0x6d35ac5ec32f04e00000517b0d667474d7556e35f06bd5c30400820250250000056747847550080157830180190f213d0290467e255f04000000567401300802f75307b03800000567478401304775500863f5ba01578307b0580186d67f921d, 0x7f904007b04f02b01a01551981e13d0826830250000030163b004f00000200305104000000503867474d0137550086e70256d607b02b01a0155190a600102500000517b0d600867402504e7830400185f10196db02500000567474d6e76790fd, 0x2dc05100063f0125bb1a10350000056747840130470086e70350250120506d67f917b5bb0b31a104f01578302805821d02500000539b66067478474d01375500804007b04f02b02f01a51952d05d05000000567478474d0137550086e7038025, 0x56d66606c667401302500803103e05a71a71971e7840477830580bd21d0eb0694e209008e0cb23503363b0510522ad0410541e322e39005100000342705400000309d0520000a30a161c0510000510330330007762ac051051000016003, 0x70b6747840130477550080157832b60580180eb04f0f23090464e23d60290275aa5e92352860950414e15622920e80c86555fa0180000050256740130086e703e03501507b0510510000056740086e702503e0350ec01905a0132b6020051051, 0x74d78405103800704007b04f02b01a01551981e13d08268300700000505103802567478474d0137550086e77496d67f90186790a601b0390f325151b1de05404651901a00723105c6a805304e0070000164b30540000057f96d6025749051038, 0x6d83940076e80dd3390c90ce70b6bd05710763f00e76d1475d00a401374d7843e72ac0d807801807b02101c01475671001b72a50d2ee6e370370d3da1e83140250000030e001b0006ff6d802b02f01a51952c13d0180000056746e7008755013, 0x50076e80dd33970b0d86fc05701471072a70350d70d0f570f70701c0216d83940c90ce10704631405407903b1122011f60614c805113c1e801b0fb61b03207e2775e928601b00000328e05100000578413701f04000006406805b038000005, 0xc90ce10701b05407805c06374d55f14a19501b00001600375206300001600323f05c0000056fc05701471072a70370b50d70d0f570f0210ce0320173093d613c5001232010540000050ce6e86bd6e313c55f13d1957832fd05151007f032000, 0x4401f0095b27e255f29901b00000227601c0000050071070380256e80dd3390c90ce70b6fc05702101c01471072a50d70370d0f570f04001b02b01a05408705c06374d55f14a19501b00000570b00705701471050d70d01c0210256e80dd339, 0x7f975323a02101374d7840250783095fa33233714b28302d6ab0296db0667b909f01b00052c53002d02d00001638a0250000050ce6e80dd33910701f0455b206629912f7b90210000050070ce6e80dd33910702503801b07b02b02f01a01c05b, 0x6d67f930901b7980137550dd00c6e83396bd6a80570215e95f109e6e34607f009f03455f59003f28601c2b602100000501b7987f978400710774d0787556e86bd0576ab02405d01a5190210000050076e80dd3396bd0571076d86ff0ce0c901b, 0x578400710774d0780137550dd01b00c6e802107b02b01a01c51903f02100000578400710774d07801301b6e80dd3396bd6a80576d67f979823a3095fa0211530296e34607f01235e909f03429959065513302100000578400710774d078, 0x3395b21ff6cb01f2990450e10576d67f906602402d12002d00001602d02d00001e0b102d00000501b39b3a90076e86a80b30dd00c0e10c405710775501374d78407802102f07b0f26d67f923a3095fa3323372830f80ed4a30c1451024029021, 0x6ac5ed1441b01a833044e5ec19203e0756ae00c0000051076e801a02f02b00e75574d78451907803f00c0000050076e81070dd33901b76c71971a71e00c0211955b21ff6cb02d03804b07b0d811e00700000500702119501b71a71971e6e80dd, 0x1b0000056e705001503e03500f00007b04906800d00000500701002b02f01a00c6746e701575574d78407a03551904f03e3f105d5f300c00000500701a02f02e02b0106e80dd0576a86bd0b300c01c03d03600f00d1950457f60370e47c36ab, 0x1000d00f00f00000f01b6e800f00000501002b02f01a00f10701b19575574d78401c51907803f01b0000056bd6ab01a02f02b6a80b30106606c671a71971e76c1070dd03833904b0d011e6cb1e31ff3905b201b1bd75505d51901b0000031c4, 0x3e04302d7a778f15b77400a01200000500e78400c01063f01209a0b30f204604f74d75500f39b66003e04352d51905d02d00000500700e78400c01063f01209a0b30f20460cc00f71a0356e710701b74957d3a006a0bd02100001605501b000, 0x59044f0940340000042f303500001600222c0340000050100120ec38b76e04f0191387f660d02d0000070050100120ec0c46e35f36bd6e867478401907008602100000500700c00f0106606c663f00e0cc01278473964409a6410bb0b30f2021, 0x380000050100120ec00c00f0c471a5b402102d74903e03405f5ac48d6747f302978407003400000700500f0217a303e74902d5b40100120ec00c0c438b76e0881385ed60d5ad0340350477830202b605821d0690cb6bd32b4606ab6d2288121, 0x71a71971e5f05f31ff08660e01104f0110000160030110110000561e86bd6e304400000f78f7740561e86bd6e303f00000500703e02100f0430100120ec00c7840380f278f77415b00a00a0000050100120ec00c7557840190f202a05d04655f, 0x100120ec00c00f71a01b02167409e04778301905802a21d48d02878f01100000701203e02100a6741956e86bd6ac6ae07d01100a00000503e03f00f04371a71971e0e104426e7210f66cb01109e03867419560f1ff0110000070050100120ec]
private def sub_c_0_11 : List Nat := [0x580bd21d0eb7c80694e20cb08e03332b4605326d22880802da56200a00000501902d5b400f01174900a0100120ec00c0c471a05f5ac48d6747f302978407000a00000f01174900a0100120ec00c71a09e48d80302a04f01900000700500a064, 0xf0100460760680110430e60ea0be1c61447802f926a4a700f00000703409e0100120ec00c00f71a48d05a78f15b00b0110000070050100120ec00c00f38b39b76e6600c50640117490312b60195b402d00a0881385ed60d5ad035047783020, 0xa6fe01200001039401100000a6d801000000a6fc00f00000a70b00c00001001200a00a0000ec03400a80302a04f00a00000500703409e00a0100120ec00c00f0f27846741955b06e81076bd0240ad6ac03e1441926ae07500a00000a01200c, 0x6bd6ac04070f7150d720460f33913c01f00d1bb09278f02c0191e833d1f72a28011021be0522a71323471960a263901b0a701900000301671401b00000501101200700a04070f7150d77167846740dd6e861e61b01901900000309301900000f, 0x4802400001b3a102100000a6ff01b00000501100700a78404067400e01f70f0dd0570457150d77f62045ed50d3307105ec01902e02f03d03611d03703b19101900001101200700500a7846740576e86a80450dd7f65ed3305f93365ec203195, 0x2d00002101200700a01904f02a03b1121c81e877824a02400d0f20925ba61e1500280db0a108161b1bb15802800000700a00c09261e06880063f1442e278f0c70de61b3390410a102800000563f02e02f03d03601501c03c0371950830ef144, 0x2a02e07f0b80310db0bd08f0392310cf01d0330802d72300d44a74d980c7692f915019b03420412d02e00001644603400000301607c0330000030163f003100000700501100a63f5ba61e7830810ea0db0eb23051076919b02e00001600213b, 0x1e00000f02100701100a7040d970f80035e04f0392310cf01d2d723080c58e7691502af19b0332ac2041be01e12d5cb03300000301e01e00001e2b501e00001643e03300000a1462e203100000f00702101100a7040d970f6db7f600d80035e, 0x4f6db02a00d0f202d8000760687e21a41bb7047f60d970f02e17a03101e63f5ba61e7830810ea5100bd19b0b676923001e00000701200f01100a00d8000190f20680287e21a47040d970f04f02d07602a1bb02e03117a6db07f03301e0b60bd, 0x85a00e51974d02e00000a01a02f02e78f7e201800e03d79304801800000500a75574d01801800000500a02d02f02b0cf00913d01c08202e02e00000a08968302e00000501a01302d00e02d0000020ee02d00001200f00700501100a02835e019, 0x2400007f08163b01e00000a00502f0157b90ce01500000c00500a01904f6db02a02835e01e02b02f01a02d02407f0180511f770d02e03101503201800000500700a02100e76d75585655f8120010b627c03100000a0052a27e205b0c6793039, 0x5dd04e1071470db2e202800000310e02400001200700500c00a01801904f6db02a01500d0f24831bb0460760683097f60867830ea0bd21d0eb03c4e208308508d01e0242ac0b61072316e704106d26001e00000c00a63b63837915f0410db231, 0x200327f02800001200500c00a00701801904f6db02a01e63f00e76d7557b902f0f21bb0460281f702d70d64185681201e00018b1f902d00000500701200a01904f01802a6db01e00e7557b902f1bb3090f204600d01304763f07f02408308d, 0x1649d01e00000276a0190000c310601800000a00501904f6db0185ec5ac01e00b02d04701c02878300d0f25f102e7490c732f2c700b00000309102e0000076747f60dd5ed33002d00000500a00701e01863f00e1e80282a12a200b00b000, 0x76e80286a880602800063f1e88011470a502602800033d3615f702600001100f00700a00b01867419501f0090e56e81070dd05713c0450266bd33902d5ec7f660f00d6ac5ed0ba0b411078f02c32b70f04001901e0590da2a25736136fa01f, 0xe04700b4b606907a00d74d63f1e835e08f02c0983401075cb6e71a102c00063f0286e781e6796d302c36402e09a02c00032f3645cb02e00000500700a6d36d200e75563f1e876d80157e6370265ed63413364133b76368357328476602c000, 0x6c0d800e00000c00700a00500b01f63f00e1e875501374d78407a00d02c0fd5ec5ac02e6e71070dd14713c0a40783302ac8127395ed0860310a800b00000a00701201100f7497b94951ec10b5f503100063f6791a16d336402e00000500a01f, 0xce13c5ec02d33080601374d7835ed09f0783090157b907f54448d04105103058e03101100000500701100a00c00b00810705701471072a3a909750d70d0dd6e833963f00e76d1470a40745d00281e801374d2ac3e78040b701709f7563091ec, 0x8502802401f00018b1fd02800000c00f00700a00b00805701471050d70d72a7030f570f0401070780dd33704a3a90975ed0d204c13d01f00000f00500700c00a1e800e00b00805701471050d70d72a7030f570f0401073a90970dd6e83396a8, 0x70d7030dd6e83396bd13c1e801131301f74d0b21955b27f66ac14a0233f201100000c00f00700a00500b0080570dd10701471072a3a90976e86a80110178065f93370a51e880133613265102600e50d70d7030f570f04007807f0b61c627901f, 0x6e804c33057e0da13d5ec1480171752c70bc01e00000c00501200700a00b00810705701471072a3a909750d20470d0dd6e83396bd13c74d0b21955b27f66ac14a0231bb3f202b01f00000c00500700a00b00810705701471072a3a909750d204, 0x78350d70d7030f570f04001f0780860ce0190110dd6e83396a813c01780661e5fe0810410510300de47b18427702302300028609558902300000c00f00500a00b0081070ce05701471050d70d72a7030f570f04001f01e0787073a909713c0dd, 0x1548d00b00000500700c00f00a00b00810705701471072a3a909750d70d7030f570f04001f07801e5ed08603a0ce0197077046e86a813c0235ec06e32f7b962e0d302300000f00500c00700a00e00b00810705701471072a3a909701e5ed7f6, 0x12100f48c15c00f0006c54cc00f00001631600e00000b5b400c00000c00f00500a00700b0086e81070dd05713c0ce33901471072a50d3a970370d0970f570f04000e01101f01907801e5ed7f60477830237338212fd46b08302408161e01709f, 0x5eb5f01646bd32f1586e80825f901c3362b665116a0ed1de01500f0006c54ce01500000a0aa09201a00d01100000c00500b00a06100978473304f13d74d00100e0250137555ec5f105f5ac32f1586e76d35fd5eb7b90a60f702f78300d0ea042, 0x5f105f1586e70a606d2fd7834e20620270db00100000500a00c00b00f06100978473304f13d0010110156e35eb5f032f6bd5f928433629985301500002a50029701500000500c00b00a06100978473304f13d74d00100e02501375500f0116e3, 0xb00c5eb85332f3365f900f00000b00702100c06135e1000111c815000e00000500c00b0615ec05f5ac02d6e732f78402e5f85eb0183367f304f5000293096052844b029900900000b00500a06100900173301374d78404f00e13d04600f015, 0x1700018b1fe00f00000700502100c00a00b00100900e6e35eb5f36bd00f29732f7f61b60295f974d07804a33625225501500900070c54f01500000b00900e6e36bd5f000f00f00000b00702100c0090615b528429900f35e0111c815000f000, 0x7846e70035f016400232f5f904a3366510066cd05e1de01c5a62b616a00600000c02100a00b33604a25525201500600000500a09c08634b00f07806301766d2310192b600200300000200300600200000683300600000646f01900000200304d, 0xb06100100900610000e5ec05f7f302d00432f6e77550137846d302e01c78301800d0200f20ea04f7490467c83d606208004200f0fe0f70010000164bd00f0000042f200400000700500b00a00c0090010616e35eb5f36bd09c7f66e801374d, 0x78301827227306202006000600000c00500100700b01b01000a60a78474d0780885ed5ad7f057e4b10040250da01375532b46033952f09f0b90061490143a971072a00600000c2b60b928800600000574d75502b02f01a51900400000c00500a, 0x880695ad0841506ee0650a900900000500100700b60a78474d0780885ad00624a0570080115bb06526d2840a900600000700100c00b00500a60a78474d0784b10040250885ad5ed0da0137557f057e0066e81785aa6e702200d00205e51a184, 0x502100c00700a00160a75501378400610758103900400d7490922b62312307690420095aa28418406555f1502995ad06308800600000a00500700102100c00b00610758160a01303900400d7492b609278474d0477550537830180ea04f21d, 0xb00500a0120070066ab6bd6e86746e700801374d78400300907801113d0290a600401800d1bb74900400000500b02100c00700a0066ab6bd6e800867401374d7840035ad75503915000475c00d0021842b63f93f223106379d00900000b, 0x200000700a00509c01100000300b0045f000b00000e00f01000600700800300300000900800800000400700b5f300700000c00501301000000c00574d00f00000c00578400e00000967400c0000066e80090000066bd00600000400b6e3006, 0x600324400300000500b00708d00500000700800d00700000e00800506900500000c00504700500000100c4b600e00000800e00104f0010000020070100082b600200000100a00601700700000700108800100000b01100a00800e00f010002, 0x200300100500400600100000a05e07723101d0060000096e700500000100c008018001000005]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 12 12 4095 63 5334 83 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
