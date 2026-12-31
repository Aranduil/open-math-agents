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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (33, false), (115, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x5e14b0003e14b0006e04b0005e04b, 0x6e24b0003e24b0007a14b0006e14b, 0x130630000b063000070630007a24b, 0x150630000d0630004306300023063, 0x49063000190630004506300025063, 0x1c063000520630001606300051063, 0x38063000640630004c0630002c063, 0x1c06918b1c05918b1005318b00058063, 0x494710003547101802738b1c06928b, 0x516710004967100039671000514710, 0x49a7100039a7100051871000498710, 0x4a07100051c7100049c7100051a710, 0x49481000354810005e471000520710, 0x498810004d681000496810004d4810, 0x49c810004da8100049a810004d8810, 0x4e0810004a0810004de810004dc810, 0x51491000354910005e681000526810, 0x518910005d691000516910005d4910, 0x51c910005da9100051a910005d8910, 0x520910005de9100051e910005dc910, 0x4daa100049aa10005e6910005e4910, 0x4dea100049ea10005daa100051aa10, 0x49cb10005e6a10005e4a100051ea10, 0x4a0b10005dcb100051cb10004dcb10, 0x5e4b10005e0b1000520b10004e0b10, 0x5dec10004dec10005e6b1000526b10, 0x5e4c10005e0c10004e0c10004a0c10, 0x4dcd100049cd10005e6c1000526c10, 0x526d10005e4d10004a0d100051cd10, 0x526e10005e4e10004dee10005e6d10, 0x5e5010005e6f10005e4f10005e6e10, 0x454618005ed210005e701000527010, 0x5d6618005566180045661800554618, 0x45a618005d86180055861800458618, 0x55c6180045c618005da6180055a618, 0x5de6180055e6180045e618005dc618, 0x566618005266180056061800460618, 0x3d88180045681800454818005ec618, 0x45a818005988180055881800458818, 0x55c8180045c8180059a8180055a818, 0x566818005a4818004608180059c818, 0x5d69180045691800454918005aa818, 0x45a918005d89180051891800458918, 0x5dc9180045c918005da9180051a918, 0x568918005e0918004609180045e918, 0x55aa180051aa180045aa18005ec918, 0x568a180055ea180045ea18005daa18, 0x55cb180045cb18005eca18005aaa18, 0x560b1800520b1800460b18005dcb18, 0x5ecb18005aab1800568b18005e0b18, 0x5dec180055ec180051ec180045ec18, 0x568c18005e0c1800560c1800460c18, 0x460d180045cd18005ecc18005aac18, 0x45ee18005aad1800568d18005e0d18, 0x569318005ece18005aae1800568e18, 0x594520004d452000454520003d4520, 0x598520004d85200045852000456520, 0x4dc5200045c520004da5200045a520, 0x5a0520004e0520004605200045e520, 0x59472000514720005e652000526520, 0x598720005187200059672000516720, 0x5207200059c7200051c7200051a720, 0x454920005aa72000568720005a4720, 0x458920005169200045692000514920, 0x45c9200051a9200045a92000518920, 0x4609200051e9200045e9200051c920, 0x4daa200045aa20005ec92000520920, 0x4dea200045ea200059aa200051aa20, 0x5eca20005e6a200059ea200051ea20, 0x59cb200051cb20004dcb200045cb20, 0x520b20004e0b2000460b20005dcb20, 0x45ec20005ecb20005e6b2000526b20, 0x4e0c2000460c200051ec20004dec20, 0x5e6c2000526c20005e0c2000520c20, 0x460d20004dcd200045cd20005ecc20, 0x5ecd20005e6d2000526d2000520d20, 0x5e6e2000526e200051ee200045ee20, 0x3546280052702000526f20005ece20, 0x458628004566280049462800454628, 0x49a6280045a628004d862800498628, 0x4dc6280049c6280045c628004da628, 0x566628005e4628004606280045e628, 0x4568280049482800454828005e6628, 0x598828004d882800458828004d6828, 0x59a828004da8280049a8280045a828, 0x4608280045e828004dc8280045c828, 0x566828005a4828004e0828004a0828, 0x59aa28004daa280049aa280045aa28, 0x49cb280045cb28005a4a280049ea28, 0x5a4b2800460b280059cb28004dcb28, 0x4a0c2800460c28004dec280045ec28, 0x49cd280045cd28005a4c28004e0c28, 0x5a4f28005a4e28005a4d2800460d28, 0x55473000494730005ed228005a5028, 0x418730005567300049673000396730, 0x49c7300039a7300055873000498730, 0x568730005a4730005607300055c730, 0x55aa300049aa300045aa30005aa730, 0x5e4a30005dea300055ea300045ea30, 0x4dcb300049cb300045cb3000566a30, 0x5e0b3000460b30005dcb300055cb30, 0x45ec30005e6b3000566b30005e4b30, 0x5e4c30005e0c3000560c3000460c30, 0x55cd300045cd30005e6c3000566c30, 0x45ee30005e6d30005e4d3000460d30, 0x5e4f30005e6e3000566e30005e4e30, 0x51aa38005e7030005e5030005e6f30, 0x568a38005a4a380055ea380055aa38, 0x55cb380051cb380049cb38005aaa38, 0x5a0b3800520b38004a0b380059cb38, 0x51ec38005aab3800568b38005a4b38, 0x560c38004a0c380059ec380055ec38, 0x49cd38005aac3800568c38005a4c38, 0x5a4d3800560d38004a0d380051cd38, 0x568e38005a4e38005aad3800568d38, 0x45aa4000569338005a5038005aae38, 0x566a40005a4a400045ea40004daa40, 0x55cb40004dcb400045cb40005aaa40, 0x566b40005a4b40004e0b4000460b40, 0x59ec40004dec400045ec40005aab40, 0x5a4c40004e0c40004a0c4000460c40, 0x460d400045cd40005aac4000566c40, 0x5a4e400045ee40005aad40005a4d40, 0x45aa48005a5040005aae4000566e40, 0x51ea480045ea48005daa480051aa48, 0x51cb480045cb48005eca4800568a48, 0x568b4800520b4800460b48005dcb48, 0x460c480051ec480045ec48005ecb48, 0x460d480051cd480045cd4800520c48, 0x5a4d5000568e480045ee4800520d48, 0x568d50005e6d5000566d50005e4d50, 0x5e4f50005a4f50005ecd50005aad50, 0x5aaf5000568f50005e6f5000566f50, 0x5a4e5800569350005ed250005ecf50, 0x5e6e5800566e5800526e58005e4e58, 0x5a5058005ece58005aae5800568e58, 0x5e70580056705800527058005e5058, 0x5ed258005ed058005ab05800569058, 0x566f6000526f60005e4f6000569358, 0x5ecf60005aaf6000568f60005e6f60, 0x56706000527060005e5060005a5060, 0x5ed060005ab06000569060005e7060, 0x5e4e68005a4e6800569360005ed260, 0x5aae6800568e68005e6e6800526e68, 0x527068005e5068005a5068005ece68, 0x5ed268005ab06800569068005e7068, 0x5e6f7000566f7000526f7000569368, 0x569378005ed27800569370005ed270, 0xb1062010a90620100569380005ed280, 0xb1882010a9882010b1462010a946201, 0xbd622010b5222010b4e22010aca2201, 0xa48a3010b9ca3010b50830109c88301, 0xac904010a4904010a20c4010920c401, 0xac9250109a4e5010bd504010b510401, 0xbd106010b5106010a25060109250601, 0xba507010b4d260109c926010bd50601, 0xbd228010bd627010b4e27010bd10701, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x5a8a311083c831107b4831107308311, 0x62ca3110828a3110728a3110628a311, 0x730a31106b0a31107aca31106aca311, 0xb314311073143110b2d4311062d4311, 0x7b563110b31631106b1631108394311, 0xb3983110b3583110b3d63110b356311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0xaad4411062d441107b4c4110730c411, 0xab94411083944110ab1441107314411, 0xab564110ab1641106b164110ac14411, 0xac1e4110ab984110ab584110abd6411, 0xab14511073145110aad4511062d4511, 0xac145110b3945110ab945110b314511, 0xb3165110ab1651106b165110b414511, 0xab585110abd65110b3565110ab56511, 0x62d46110b3985110ab985110b358511, 0x83946110b314611073146110b2d4611, 0xb3566110b31661106b166110b394611, 0x62d44190b3986110b3586110b3d6611, 0x83944190931441907314419092d4419, 0x931641906b164190941441909394419, 0x9398419093584190935641907b56419, 0x728e5190628e51905a8e519093da419, 0x6b0e51906ace519062ce5190828e519, 0x7314519062d451907b4e5190730e519, 0x6b165190a394519083945190a314519, 0xa3d65190a35651907b565190a316519, 0x9ad4719062d47190a41c5190a398519, 0x6b1671909c1471909b9471909b14719, 0x9b9871909b5871909b5671909b16719, 0x629062105a9062109c1c71909bda719, 0x6ad0621062d06210829062107290621, 0x83906210731062106b1062107ad0621, 0x839462107314621062d4621083d0621, 0x93586210935662107b5662106b16621, 0xbad4821092d4821062d482109398621, 0xbb148210ab148210931482107314821, 0xbb948210ab948210939482108394821, 0x7b568210ab1682106b168210bc14821, 0xab58821093588210ab5682109356821, 0x5a927290941e8210bb988210bb58821, 0x6ad2729062d27290729272906292729, 0x62d472907b527290731272906b12729, 0xbb947290bb14729073147290bad4729, 0xbb987290bb587290bb567290bb16729, 0xb2d49290aad4929062d49290bc1c729, 0xb414929083949290ab1492907314929, 0xb3569290b3169290ab1692906b16929, 0x629283105a928310b3989290ab58929, 0x6ad2831062d28310829283107292831, 0x83928310731283106b1283107ad2831, 0xa31483107314831062d4831083d2831, 0xa31683106b168310a41483108394831, 0xa3988310a3588310a35683107b56831, 0x731493109ad4931062d49310a41c831, 0x9b94931083949310b31493109b14931, 0x9b169310931693106b1693109c14931, 0x9c969310b35693107b569310b316931, 0x5a9283909c9a9310b3989310b358931, 0x62d2839082928390729283906292839, 0x7b528390731283906b1283906ad2839, 0xbb14839073148390bad4839062d4839, 0xbb1683906b168390bc148390bb94839, 0xbc1c8390bb988390bb588390bb56839, 0x9c1493909b9493909b1493909ad4939, 0x9b5893909bd693909b5693909b16939, 0x62d494109c1c93909bda93909b98939, 0x9314941073149410aad4941092d4941, 0x941494109394941083949410ab14941, 0x9358941093d69410931694106b16941, 0x59082000490820004108209398941, 0x5b8820004b8820006908200061082, 0x5c082000540820004c0820006b882, 0x4a102000421020006d88200064882, 0x6a102000621020005a10200052102, 0x6b902000639020005b9020004b902, 0x649020005c102000541020004c102, 0x432020006d9020006d10200065102, 0x632020005b202000532020004b202, 0x4c2020006ba020004ba020006b202, 0x6520200064a020005c20200054202, 0x6bb020004bb020006da020006d202, 0x64b020005c302000543020004c302, 0x4c3820006db020006d30200065302, 0x4190a0006db8200064b8200054382, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0005b90a0006990a, 0x6d90a0006d10a0006510a0006490a, 0x5a98a0005298a0004a98a0004298a, 0x5418a0004c18a0006a98a0006298a, 0x6d18a0006518a0006498a0005c18a, 0x5c28a0005428a0004c28a0006d98a, 0x6da8a0006d28a0006528a00064a8a, 0x6538a00064b8a0005c38a0005438a, 0x639920005b9920004b9920006d38a, 0x5c192000541920004c1920006b992, 0x6d9920006d1920006519200064992, 0x6d212000652120005c21200054212, 0x5c392000543920004c3920006da12, 0x6db920006d3920006539200064b92, 0x6d29a0006529a00064a9a0004c29a, 0x64b9a0005c39a0005439a0004c39a, 0x543220006db9a0006d39a0006539a, 0x6db220006d3220006532200064b22, 0x64ba20005c3a2000543a20004c3a2, 0x5bb2a0006dba20006d3a2000653a2, 0x6532a00064b2a0005c32a0005432a, 0x543aa0004c3aa0006db2a0006d32a, 0x6d3aa000653aa00064baa0005c3aa, 0x5c3b2000543b20004c3b20006dbaa, 0x6dbb20006d3b2000653b200064bb2, 0x34000000240000000c00000004, 0x9b4000009a40000067c00000674, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xff400000abc00000ab400000a6c, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x10a4000010940000108c00001084, 0x10c4000010bc000010b4000010ac, 0x1104000010e4000010dc000010d4, 0x11240000111c000011140000110c, 0x114c0000113c000011340000112c, 0x122c000012240000121c00001214, 0x124c000012440000123c00001234, 0x1274000012640000125c00001254, 0x13440000133c0000132c00001324, 0x15d0000136c0000136400001354, 0x39d0000010e0000031e000000ee]
private def sub_c_0_0 : List Nat := [0x910968208410001fe42a5a4b40003fc854b696c002594b81fc3f80090f2152e25c00121643a594b20024243e1010fc0044187d1021f0009090f61f43f87c0024243d87d0f80048487b0f40044290b1062080090d21221442, 0x110a1f2748931080044290b21a244420009d21f44288f10800442909106234420011021ec4288b1080044190910a2244200121a42c438840022048489f1000048690b13a200000821093a27400096a4425c0841080025b, 0x12a5252fc4400073c292674ce001382594b8144288004e09712d0520a4000190424e09c0001cf90c9c9390004e29cce79cf0000c8208424e29c40003290c9cd398008869652e0320640022125989710c0044287b10225442, 0x42c994004444ae204408008889512b80090e9c5398410fe9ca218520a2109338324ae3e87da584ca950c18a54dc9b4a48954be950004879101043fa734e29ca218420a4145338324a69547d0fb2b89892c25430860d36a6e, 0xfe962430004d674e428004d6754ea80089c10627a6b4d60012ba714e6612278004ae9cd3918589c00223c4888b12c00447890f422500088f121e94490011a10bc480011c5e8c470010fc40c4588c00132bd388a001e93d0, 0x111e2426581c0021ec402004000043d8823887100081d02e0580081d03d1cc0e00122a45c8c0012113a09691600224c4a897226450003ab21531c890003e531a6300010539a714c69907d26300121a21a721f23e40044e, 0x4b310a264420012212ba67085242270524e12193544091f0f4ae1484cc9bc1094800113c20a6a4d400247a714e63ea4800089e1053148f0011105e8bd00112a23c7291c002254478fd2340044b88e6c2078004e69c4d81b0, 0x4de9892c10a1f49984a0000a214a21a720fe10539a7190e371298fa1f69892c0933069b8498004d710828a6c4af0fa2248406428e26a6928e0792f81e00110533a749101fe210a389a958110a300113c208424d89b000443, 0x4aa9a1300b41460004a26791e3b44a80003c3e449a5d12800243c880821fd39a714e510c210520a299c1909312894d2a8fa1f65713125830860d36a6e29297d2f095126002442720a41043fa704e69c421254148250c2185, 0x87b1007e0fc0011105e0bc00060cc21840003e5309840000887698300110533a74149221358220440023f8fb2c4001edc768ee3ec003d288af405e8dc1da3e80007f4ac3b4000a42c4370001484d40784a8a314800243851, 0x4dc974002674d8524a48001489b0a3a5800095023a554ac000e78527029540025c4e011c238004b8968332540002a44289968894c004844e82644c8009090f842885001212200a91520007e0fd88e6140026a91e3f47e800, 0x4dacb40045073e9b4004864e43d07a00088ef423926205009c7da680009662182704e0012da710500a0002654ace8530a620005252f260298984004414e8530a6000064cb530000064109bb25e000960a4a5d29200028852, 0x21c438004778f2ffe3d49300110a2848e923248004748eb244004428a1235bb48089a001fcc42451130003f57ed1080045081ce85fc8006eccb48ebf800123c4a11d23a001bb32d452fd4003f57f0fe51437600114223c48, 0x7f113226c927b120649a0d410439ebc952fc1d1a23fe92f260004963cb25c004883ca794002640443b64b0009203e53226400096d2d0740e80012ba732fc5f8004944531a95420c92a00243c90550aa00046b45325000486, 0x93927a4f80012f275a1c9e001212200a793a0024227412e25c0048487c20a4e0001e326a4d8009323f99249a0010f6200fe1fc0021ec411c32640027191e3c4788001f5232079854d1236471628951f625c4917b11996bf5, 0x67250a130008830f8a1142001096114250010961324d84a00014ca3072025a217e9480012d4880720e40025c4b41ba518004b310c1482900122de94457a1226510004e69c8d89b1000cd8a64a06872840044187c4ee50000, 0x65ecbc004432fa5f40026c3392a8004a82d12a4000a42d05a0000ed9500003fa8f51e00223bd08fd1c8b14457a46c6058e220111a514a14d0c95568f494d29c00029948ea1cd8074345fa12c2694b298004403ef2940035c, 0x200389928f49189a2232538971245e98491b238b140e93f28653ca6940a3d604a99585f803bdc0132b4dd4ae4c27f6538004e07f4fe8000a513937cae0009cd389ba3740013619e95a0025517d9572b00014965f2ac00032, 0x82d069244160012c886855418a394d08a11106e598009090f8440880009b04508a00096c2a85500123c8690d00052658cb20000c92fcb1000db19214c960001e94453ab2bc000a44d656cad8004e5218780f000103c7d40b, 0x4e46e4dc8001e111c7eb251da56d324af81694d343d08fd1c8b126588b27e4d4b04c329947a84451280a64b396900a5a90e5acc744e31d0012113a09c1380007cb1d63a0007c81e5acb58003d27a08225a80083305a5a000, 0x881100048d91c58a2547d8971245e8fa81f02c7110088d230c2a534d0c947a49893727e50ca794cc75479ba3732ce5b40263a001e9cb57d32d8003d38d085e38bd17a6001e93d042c835e9bd30004342aa0c5512cc00443, 0x96ef6249afb41a154a6aa85723965c00087b104728e500121ca42b957200133c8829a5340026c32b2dc0045001602c0040f1f4c964626888d02d29c8d91c58a4c49f942a12534a60012664c498001280a62fb9300012da6a, 0x4b8964324ba0005253026000096d3504608c002283764da9948e865452e854abf632f2dd2ecb90009b0cb99700096d2d0650ca00225c4917a6122547d1f503e058e220111a460444d0c947a4a6016cb5fabf87f310a26492, 0x584508a1c2577d08d274bd000290a1943000195cd85e0bf01dd64bb250ee41eb796303de5e00090c9c87b8f70001098c3180000c8213796f20012d48807a0f4000942504a0003ac77a8d65d8004b817c2f8004b61782f000, 0x14b2f80026b2a05400026b3c8790004414e8538a70004cf220a794f0000c8213786f00012e2590d81b00048d91c58a2547d81f03a24aaf97b2b0bf3d47b8822011f167a5c202c0643b2f4000a42e05c00026a3e27c4002af, 0x98c001f23d74593140026b3ba7740040580e93662000306e5a618000a2e59cb0009465407a029983308004c0805304003ff806922600000521b0a84bf00052597b7829c5400014f29d036051e42a099076cbe29c00135c44, 0x4c03d25d4bc97b2fe51839984f51d6009986830f8a089885f99ecc6280ef9b1396978000c1b9672c00134cc796ed3dcb1d672c0013a1d63ac0021f18e98e00028a694d2000521402800024b4c698c002013d847a775f14c5, 0x2a25440044187c4fc9f80097a7e54acb7324f51043d843e7f5b5192001139b536a0009b0c91920009c0fc9f9000fe07f4bd000c765c44697329e464988971245e98491b238b144a8fa3ea07c0e81638880065050119cdb27, 0x328f1d4c1233280021e923246001361943280012e06b0d6001cf3ac438e580040e81f02c7149855b2fcc244a8fb12e249009460e66139e956eb1061f11e8024bf19267b31a0b813280e59b11920004fca8b4a98c00220a74, 0x110ce21c4001220eb9d70001098831000121894929001258f34ca0009acf31e6001006012490e9322648001e26e9542b91cd320000944ce398730002f65e9ee4ab0009cd2b97b2f60022197a2f400207396438ef51206b, 0x9692e09491f2424387b26caa55480090f24154ccf000970340680009712c8730e6002420d31a60021e92a99c0004aaed5da0004a2671d03a000085999334000869970426600096421e658004d821c4380088895c43086, 0x736ea25fa2923a869cb29584b0164e19498e980bd4ab7a92da64cca1e84a5881d76eed3d7e9c499a3a1768684187c5f6a300e73203400039e149c42300012d2670d34f41cdf32300d104d09ccf5524c6190680010f498931, 0x94e0012d48806ee8c00490084999c400012aba5748008e31cdd1c7463a000328464aa0a1548009170fe4f9c4001212200a6324002058e220111a4644989712a0740f91b2387d0bd8fa588c20bc63b2e25cc9894f2f0c92ad, 0x4552f000192552c7645c0b87e94e281c497c990800e25d22f2354a71e8b79b68273c8f6e53800324aa58eca704f2e07dba28e529c0046b9286edef4b80009cd391bb3760025919255322e5f3884acf7c9439b768e8c5f25e, 0x9a400251849705344001cf0a4e09c10004b89c0248490000a6684d0000c7664bdb9472e9efcd0000f6dd8c7f8fd3240031d04f2f1ed8fb7bd1c91cba27be9525e0007acc74139bb7b63ee393a2748951063df7c884df7bf3, 0x950580b00008825766b800756e750f4d60005219d33a00111a4617e68925dcdb5d7471ad7d9969aa0012b99632c0002935d6ba0023446a9a80012ab6c74734c004b203e07c004848809aa2227003e07c004bc4acf7e684d1, 0x43536c004717653680031d9b3364004d98fb364004737651d63bcd90001a228446919262059924a67107110094eaa58ebd65d32f26901f1782dd6f4d39a8ba07a4bd9aaea99d39c9ad35cb04185261d26c0000fea4d49800, 0x178cea708004d51105a0b40003fa4cb369c00026fc7d9be0018ecd99b4e8a6dc947731a9111b179b37a6f80063b37032a2923a8c5dabb49bb3780025a4b625247c9090e8e83692754f3740047163af29e4a229b80018eba9, 0x8a111a46498816649299c41c4402704a108e119efae99793856f17e1e93426aac39c73901012874d2b9cd996746bee6a8009640801000090910135270040080004b217d390004e271138c004be9c40003fc4e586b0c000b4, 0x3220019b35a9d53ac0044187c4e6750002fc5f5d9ce90012e9d11af756e9561a1f2fcf19ce4d69d000221a7235e6bc002c39cc5f9ce4e7000b0e6b17e755398004503247105b4d75d13940048416c2d8004d89be6c26a068, 0x74c4a2731af9d2d1277497620eaa77a1d7b101e782409cc0020dc174913c0004963bb3bc00450930d1275c97754874c8c2580eb09ae4ec9da1358c4ee0009713804d09a0024b1ee9da001359ee3dc0021e9159d80012b991, 0x4a638a284983880a16f0f4200195cdca49ce118c24e642d3a5a24eb92eea9ce21d32309603b5c9da4117ece60010f620104208000c244691902c341924a638a284983880a16f1000cae6c7a4a408d35672cd89be6c27439e, 0x9aa0012a4e89d00025a4f15270603a4f20012a2774f10005ca784154933b8000a42e45c8004d89be6c03445088d2324c40b32494ce20e22001941439b5bc3d2524e79cd38e721289d0e7a7300088d3626f9b091902c34192, 0x114e28c5400114a284548a4002284528a400138c8f1de3bc0043d8823786f00088d2320586832494e281c41c52626c4df36135672cb49ccba65e0b75bcba07a4d09cf3ca71ce40412ba743df74c4a1cdba332cbeda1cbd, 0x99cb29650012c94433994a2c212c2749d3a0002701602c00025a0ba174004e18e539c004718e73840006832502c800e264a3d24645088d284234d27acc75299c49ccba6538b79c2ba0bf4f28ab296134a700114a2a4e6, 0x918c94c217d6892864bbd72caee5119e346b0f2743946de6fcb28008866fcdf800306e51ca0000a2e51ca0008807ea7400091078cf18009405942ecf49d05f9ad165000174b2a1b57d3d000487290af95f0000bb3a0b2cf3, 0x94211c2331d9783bd92a619a43d1ef4a76df3d27236f000e5158cf40001fd58ab1000089324be7280024644694211a693257acc7423bdf81694cc24a91f6f6e7397d744d1279ba892e5955820c6de00243948560ac000446, 0x736ea1c14944343d014cd480b01e623b476272c5ea169eacc27b4f70012a0b9cf6000290b9973000525983300000c9983300012a06e4f500110d391cb39600205900072db47a4a49aa000341928a102c7110088d2326a8de, 0x32502c80446919355c14f900102c8031d1e92925200005329264ca400102c7136f88d230341924a7140e24985093de6f9b09a9251cdcf85bc6e878aa09f000243c90540a800040b2003d2524f80001a0c940b20111a464d5, 0x9c4e45c880032511a464fb8d65ee7e2957192f67d80092c7727e000910770ee0003091422348c930648e22e874a6bdd14b752b38272960830a443a4fb0001fd48a910003c8ddaa09f4001394861e43c8002713586b000068, 0x201261424f863af5974ca41782dd6f4f93593e9ef4fb736ea264af74728f5efc084393e00009339ebdd7b80063b1422348c930648e240b4a6ba45e4fa9a8f585b81f50928c1cbdf6893ec1039195c6767d8004ae674ce800, 0x2fb2a404bdc7352b4dd4ae2cc7f5d5a6142c598004a82cc5980032581694cb32849460e404b442fc5980014c2cc5a1b63397b67e252c252cc001351f83f00027a0bd9fa00077cdf9f6001b7c4691902c341924a7140e20e2, 0x32494e281c41c4401b7cf81bd3ed928f400ef7a52284940b00bf2b09fa6125497d7b601c000689f0378c940b20038a7db251e8dbe2348c4a7140e24f75092816017e5613f4c21662fa01c0380064a5fa05a53509284c228f, 0x1139af35e0009c0558ab0012c85acae97ce211c8d2252ec569cad9462d85ca9c836224fe80088895c448890009c05a8b50009712c85a0b40001282463b36432ba22cc0012cc430480900025b4e20941280088d23205868, 0x92edbcb2cf8418594002178d4e72364f80011a10ba1700085e34b1d92885c001288dce20f2b6f0012c85f05a63b1407e1c487e2d6574be710f7deb10d0aa7f5af3b42512b651ad35382d85c8898367f4004b215621daf35e, 0x3786fbd288a2f4700ed94e002430e01c0001338941be37c003f89327f4000259be5980000788d2320586832494e280e220059954cd863af5a5e4d21bc95a69ce094ec95efa611e8168febde3092a5edba22fb3cda23a8, 0x8a0710711009eea10feca0299261a18de9531f66cba9744868fc3c0672e0cb19cb8492a4001cf0a4e0dc18008a03f0e245494ea12504a9969156529636732a4004412c658c004b28a03f0e210d0aaa394d0b611222a0dca9, 0x123c4a1270d00022348c81638834450324711298072ca59a54cf35092927c807001142461fd931362798009643f245c3f81694e281c463af58868554f42d85bae9940a684488a837360000072cc5962348c8161a0c9253, 0x952594784a9000f487e1650d03be54ca900001c341272ca0967bcf9000c75cdca99286c6354f70011c6524a9000c75d8ba873686a6f3ba79888a520000d03cc80b822ca00247a6a2024040048f4e23cc7980032411223927, 0xa034097dd03000e6cbd9965bc975ae8e227b02a810001484f49e8001e40a1bb0fe04ee8d2a34300c5ee808008d4e7235a3a737400004cd134d127f800133036051e44729920809a1340022209a13400196b760cb3f800185, 0x123c4a1332660024327021541800446919126258fa17aabcc21561d0bf68214384b08d27505000554a12fda0800220a742aa55400267910558ab00000e1a1cd86563b2a62348c9fd261d18f3202648e21659fe6c16f500, 0xa0e4a5884bd1e530df2a0f3c0fbdcb9f4a0e001351f43e8000c1b9772e00028b9772e001359e03c0001cb2547469782ebd81e4bed8850695c6414b9331d04d212b3077a4107b86b6d4b10cdd070009b0cd99b0002509a134, 0x84df1be0009642f85eb9e76e9511d39b17c002540e41c8002430e41c8000038687361958ed0381e59683844a060000386873619681c8d8ff03cb2ba881ce592a48c74697a24c4b17a3ea2531d0bb2a480c46a0b2fdea4b5, 0x84c658c8004e8764ec8001284ac9580052ebf41ed0300001c3439b9523ce2348c0ca951d1b1da065387140d814eb47223932538c5f37c2cb41a839b095cbee8019617c00013bd28a03f8793a5746951a18062f741c00032, 0x256cb87bb6aa0cc661c0709909e85c5090011105c0b8000968380700001ad625088710e0001aa86f0e0004373570dc0043886c948d58004a26aa1c9aa0009b0290513566a9371aa0010f8c9d08001039e41233b2c658c800, 0x88d2325cc981e703c7d32c17c4754a97a96d005d421a84b31e81aad81ce59d69013af4268506b336a61a89233b4f1ced000910768ed00081cef58c934a140010d42523aa5663c9c91926156c0f659039cb44b3aebf474104, 0x9662182e05c000c19da3b400028b993b40024644600f2a4343a873686a12cb917c4754acc7a063cc7d40f1d0cb87b90475b2615699481ce58809da6214189a36a77a1accd92653066c000070d0e6d14c498962f4c24a9, 0x9b0d29a5000e58791167b001894a1c630c600009422c4580040e1f503e460be00f2a6234b9930ab65fc498962f4c20f36581a1d439b72ceb48091d434a561299495731e818e8208cb8cd929994c418c9d78707681719b, 0x8fb2f4794c37b0f95079e07dee5cfa1f40012363fc0e81f2324c2ad97f126258bd308cb1cb0979f875dee31852ac66819331d142a12b2e870410171da25732a009da0004ac382a84f42e09580081d31e12bbf49c69611b19, 0x3ae7685f0009c466ced000920c5ccd8004371acca00000f2a62348c9732605f068750e6c7990189312e2540e81f2347d3ad17ae58b2b2c55a6125f99b8fef525a9da3e8a564e1942f6c65885032524d200bbd2570e095800, 0x17c00003868736ea27c8be1c5036053ad1c88e4c93962cb3927b9b09a940095994798eed118070011a8ca3bb7548dc9580017c01c343a87372a47990188d2325cc98256648e21659ff3dcd84d4a006528129597a459a1cfc, 0x710fbc78c994bcc9c8f8f467f3280048623e47c004b216afbc0040b1c440140adb97f28c1c8f4630024bf3c70001941426d62ee5dcc80093a2144c8a9630e5c0049c12ed1d8c00012673d7831700123a46c0f30b2a554962, 0x75abc432a54746e582eccd1331fd2f34e2f601879310a0d2b8c82c2a070e09a3bd870000499cf5e2bc4004fe91d23607c8a81d12a24807816588800e273219414046736c5de3c9c12f3d57dcca9f2001ca4ca99400076cbe, 0x596001339442880027f48e91b03e4540e89512403c0b2c4e643282808ce6d8bbc712f3d52f4e39f24a1d605f182a2e848009643046080093b02c80128072c61bc17e1e80a404cf90013fa46c0f91503803cf90d03cdcdba8, 0x1b436e85bbf697296860004d90fa421a711709e8580096436c6d8008883686d0004d628450800728afd5f8000feafd5f80081f228ab0e8288ddd3bacb696734e5d0a846510004848802be850004e69c8e69cd0001fe272cb, 0x6d26d40040f81d2292f48d8fee5a2544957ed1cbd8061e4c428312995c640a22cb55e6d67ab776542853b933209094a20004e46d4da80091503a2544997ac428312995c51157cf557f4313b9331ef0959510457e002070a1, 0x34c7d00025734c698004b21a44880048d8fef5207c0e91497a669018951f625c493087d0c3b10a0c4a4dabd83e26ee5a3e3158409099225aafd0660cc0012c8660cc00123c911220010f620102204002424401582b00044e, 0xf3f85f438a12404340f32cae6dd43ad5e21952a3a372c174714cd132e5e3f9440d8f525a8cc9c648850a77268ef4358cf51a330004b219e33c004e3a0d2b8fa2bf6d4d2c508a100103a850b077eafc004b21602c00050b, 0x870315e45090012c8628c50012106143800111de847e8e458a22bd29126c132c0b1c4a056dcbf1e8da64ebc7750e6d0d42580b312038bf396b91bc95578e002420bf17e00140275932da4002751e24758b94400123607c0e, 0x8869c8e71ce001430e99d30009ac2103242c74dbd1d30009925f50c0012189a93500096d2d07d0fa0012d4880801000025c4b41f83f0004b69c41782f0002509212400024ce7af25e40012e25a0f21e40025c4b21dc3b800, 0x9f2d1e868009642a27c8004e02a054000964210420004d82104200019923a46c0f91503a2544900ecb5cd868816588a239778f3d671cf9250e79d6509182a2c3b879772bc89202f4f0b403f0400fa4d4e9c1c83c7383f000, 0xa1a86a12c8a72e2fde3af19ea3d271c0724ca2d3b8292683de02b79a1c4980050c3d94380026b3d87b00042517f03e4540e0f20f5deb7924c0b87bc055a08ca1c43724c000711009464a271cf5502ab66689972e535fc884, 0x68f444003975009d64cd100012747f275a1e0020707e72c3322547d91d23607c4900f02cb111d28886a8692689b24a40c938f30163e47b7fc1d09749524c0024789425c4b8000078931286607e81ce5a05c0f91b238b1144, 0xd03cdd6af11c53344cd126ec039fcc4c28848c668844393e53c34777a1aca6d1355a48a7a9260001fe272c7a26002420cd19a0022800e01c0004cccda1ee5e885114eb3d5938f29c648a8333fa24001ca33f67e000a64a0, 0xe49a07c0e750ee65d8cc91b238341622891262507e817435cf0c15e48911112472f425e3a785a13d4350401eca2ce982e061070180004b310c1803000123d388f61ec0012d06a0d40003f0cc81f03a2544900ee5893101, 0x78e00171bc7a24000b1ae4673429e380012e531402f00006e91487e24c0004985239f102422f070229c3f00019923a46c0f81d12a248070fc499dcba89761a205962289435cf0c15e40c22144d4332060282f1ec9dc18000, 0x91c588c28073f02641ca813f000222c47360aa5e93d0912388802f0a2ce3212bbe3f0e3d9c9563f0001e3d15a2c00054d15a2a0004c885a294540051466d2959c955284d2e8a000299280b1b476732968a00078f4499b49d, 0x758e7a248301c033207c4a00f46145a89183460004a981638a668992963d165a1fa2745e50518000e515c5170001fd5c2b8000379e926588ade0a59d54c652c000a429652c0026c34e69c004a81c03800003095302c7148d, 0x81c72e87379a3200246c8e2c4e6d0d44a8fb12d0e4c48ef2465b4028028311f3eda3000003c0f06061646c8e9525889344a8fb03a25c493f038271d062512b9d61a70f34601c94b1e80a660cc44188f662be272d3040040e, 0x7c946a3da140e8ffa51928a1b31671a8985661266a3896f44e3c8000612a6058e22012364716230a3322547d81f12403926982e6dc121a1e909603d161c14628cc058ef2465b4028024343a51a9820008ec95a3400207c8a, 0x9272465b4021e8de04c839982a25ee49f939274ce93a6c7434000516c6d8c000a42744e80050c3c93040048d91c0c2549628163322547d81d12e24807982cb5fabf988513226c9272c8690e4819271e5dec054184351247c, 0xa3c629604d53f00012b98a3140003fc4e5934780025c4b21e83d00085d0b509d1d0006149307ea363c68e00041843662aa87c41d28d8008920c23cba83f038271d0695c4a003c0f30b236474a92c449a0590019922a0744a, 0x8a402c064588a40022900c01715a290008a0030060008f2ea1dcc8d91c0c25496230a3322547d81f22a0744b89201c931f81c138e8312895ce7a86a0c21af5df24c54686750a51c44465d1251aa3a1d20920896d0451407a, 0x306e61cc0000a2e61cc000a187bcf78004d67bcf78004e87a0f40004e8784f0800064109bd37a00096d3504a094002294428a112a3045200114a2145089517a290008a403806c5c8a40022900e01b16e290008a003406800, 0x3de00220a742943300044989712a0748a81f2364747d1980c254c0b2c44023cbb97512ecfc00b01ccb5fabf9885136494524448910cc819271890610d8c8f9262d1a8cc84d0a0740950b208c6739cde8f09e83dee6018000, 0x6e05f8be8f40131480040b1c44001845000ea04f7cea930c9c7a1f89eae8a6ca8c67a5826bcf2830de8a9b488a400133c882a654c000896f42220db7a0012c84537a0007c4f84b4518002201f03e00003fa8c3f0002450cc, 0x72c61b817e1e80a404c5e00138e834ae8a025e4e0e2200a04f7cea930bed93cca1e8cfc6391f7c0f64bf1f2586d899ea0e3464fe0c1f20009b0d19a30009c0f91f2001110638c70000c22809793902c801848a528c1cb18, 0xa1f3aa322958a43c6330008a13a86649f8c800205b971c44016da811e80a651839012c60bf46000102c1845000f17a5e07e62ee5e4ec529c64a1efcba1f6e8a73c5e00102c800308a001d5482808ce658b8978a538c941f2, 0x590001361a23440020c419493064001848a1335cbd1062e9d6750f2580e94bd4f5745198000070611422f50f8163888014472f272301ef9d51923349852b38c7892864e7c87a0290720258c17e3e40001845093902dcb807, 0xc82137e6fc001359ea3d4001d2bea41d328002734e2724e48004e07da3c8003087c9eb31d00e0c22845ea1f02c711008cca2540c9c3df3aa3249852b149460f267ae94b04d77d50660bc1b0e8689644660001fe272c8, 0x8f332a5bc17836d9cd14ca000f7cc23d663a01c18450a1f02c7110099ae5e8851162e9d4f7cea1e494def3a55183d27ab3d6f0e88b04d78f332a5bc17836d9cd150d001139b3b6700125a654ca000924e4bea9947a9bf4ca, 0x8a117a87c0b1c4402334a30734366549c12f180f7cea8c92614ac525183c99eb9574a580a9bea8a4000f9466946f7c1c9847acc74038308a117a87c0b1c44018bb694ea7be751fd1e5355ef3a55183d27ab3d6f0e88b04d7, 0x10627851f00099ca094100054ca94152a4002861522a4000521522a4002590c81900022828962eda53accd9d47f4792c07bc5ec68ab7a1a0024394856eadc004441a2344004e78cc58a650008fb1fa330003e4c7403830, 0x62eda53a9ef3fadb54633d9ae549b91c9a3f3c0a0b676945eccebd7a40000f94ca8a538c943dfa0d2b9eb31d00e0c22845ea1f02c71100a1b2704bc601907be754647bd2616028c33acf66b95272ad226094176747d0650d, 0x6eabbc4cd0d00102d40c5299a265aa45e00113c20b546a80025049c5b51480040b1c44001845000f17a879f263af5a294e3250f7e653a2a1a8a01cbde1e94804bc603df3aa32498518cf5cacd72a47c8004e3a0d2ba2850f, 0x63aa32753df946f5a901f88f32ba56d2132d1ae6a20c7daf9262a0e4286d6091a3a40002281ef9d52617dcbd67ad8a6bb7a9e5484003df946f598ec0b99a26561b548f32b8cb46b9a8831f6be498a8390a1b582468e90000, 0x8804208400087c664cc800306e41c80000a2e41c80009d47bd299289c728c7110068925db7cf8418d04b04d79e547dbd0745945800007f89cb2965000290d05a08000942b543a932c14840026a15a2b40001e1f2b3566800, 0x4a72f5749f859abec0fd212c12a9c83a702c05cc7ca5516d142e1600012113a09f0b80012c85c02e0029245502f494080168a8058001e1a474940001502f1500b80003a060f0d23a48000ccd22a460017f3462114880043d, 0x2884764e46052b3a8c78003e502c71100061140038654a8e8e5e3df9464a271c5e3df3a92f4982c11924ed2064e3d0b000006114003c0b1c47c832ba3978951efca38bc7be754984bc4a271984994f598e900a1a3d2904d3, 0x2fc67593b7895c3ca3ca8a5140003fa8a514000a433e67c000c245093825e3228c67b35e78c1883254e0bb48281484001849d47be668994a6a319ecd79e30620c95382ed28a046000143db4c603f0000038308a0582879f2, 0x3207d17da7722c63c000308a001cf916031e7e27528a9c7418944ae7be65c8f2952c00004a11e23c002281f83df3aa4c3d663b43e058e2200612305215d2a253a81f9460e66aa8c67b35e78c1883254e0bb952813f1a533e, 0x7633250b49443535212cc480f016448bf396b91bc9563e4001cdba89b714032a547461765e4c97be1b11cc5e7687be7525e31f336552f1516610bf4e3a0d2b8fa5032663a203abe1b463c003a8736b08c7cae6bb1e4c7800, 0x31e7ca751f47ac7be4c50f75136cfc4e3a0d2b8c8397938bc5600f42fd45d5b8c732000144a7599a4596050332064000460a42a24fc0002884764e2953e8000038308164007116031ee6dd44db8a0da6882f15023d014bb4, 0x5043a0f90000d038a0698f1c848a081900008ea06c0a2dc3447698f000290b716e0000c22800781640071160736ea26d98fa1e7c8f7cea9307d1eb4c93201b014bdf5e2e5e302759c6478b000000e0c22816073702c800e2, 0x8a149a87b69631498004e60ca1758e9f2518d76925260010962acb447a8c28f9c9a4800046b5d0b8d2dae800a142c212c2749cd740028a11a2321388d0011112b88c1180025908d11a0013608d11a0024243e116a2800277, 0xa48cf681d2798e9ddb103d6ee5fdb92302a65800028a0b8bf693800a4d3a8f7ce68a01952a3a30bac75a7375519270bd827a48019aecc71e49dd668e8208da9950f76d400162a1673cc4094d066d4da80007f89cb1562800, 0x4b218030000792f2d1a38600114014046a22cd94633d98d2d0d617f2a6925a541728250257184a0d38db500039e149c317f0000c27345000e580808681e6595cdba85e33344d190a4c7be754986d543cfa31863a9d546116, 0x84b01dac35d43c734a11a63e4e9a570798f2cd5c03cc2b456800267910568ad000064109c03800005259ab350000c99ab3500113c20b586b00024b1ed3da002441ed3da001ef3d6744861144077be8f5f124a45afce92000, 0x39a0012da5a0f01e0003df25138cb04df7ac6b2058e22000c14615a6e4ca4aa15a000550a9951830550004a82a85500026b2a8550004ca2c137cd840b1c4f7e51ab070c4a271ba220001c7a3dea48881e13a749c7b5191bf, 0x6d40007a0292fc024048002c137cd840b1c4400184cd132daa653a2974f7e51ab070c180ad3b92488d15295a00121e482a554a000b04df36102c711000611400395aa2d095271330f0a90ad0001de094e6aa400121e482a4]
private def sub_c_0_1 : List Nat := [0x6d4000b04df361350ad46b8d91b9593b92481851a2a52b40012d0610c2000d84d4328175522b21d0ac800487290ac959000816388b04df06001cad2819460e5b54ca7bee8a5d15a00102c711008a00a02336a012dc19394c, 0x251338e31c60024243e122244004844e8288510008770f129252000f7e51cca7bcb0e923c249c7b603b5843c699d34ae8f2e9800372652552300009d47bd29a8c1333341404667b35e5a1ac8c05fe71952a0cd2a57141, 0x4d676ced800148578af000061140ad1ef9d5260b04df36102c7110000f3344ca53518da9eb4ca358e8a5d3df9464a271c601e8e99dc92446a94a922785a4181b500003c3e5692d2000334510914ec38c91a819d43317f524, 0x4b89c02584b0012c8570ae0009c0570ae000cf66bcb43585fc3a153492dc6780365953c9bd3710014301b0360009641b0360013a8f7b44518cf66bcb43585fca9a4972ad2a0bcf02bc501ec3a230876e92000a1876ced800, 0x8cc9c7a36a2c137cd8524072b0cd7ba2974dc5464646b412e71c973daea9ce3c032205d6104b00125dd539c49c7b4c8c2568abf4821ed00102c715062512b9cf3d941c2b825c02594ba0d61415ec12c0009339ebd97b000, 0x67e00028b9367e000c1b1662c0007cb1662c00145ac211a7b4000308a0568f7cea9305826f9b08163888002808cc9c7a04b2fcea9ce4d643a6be03ce943c610c884b000cfe71d06322000184502b47be7549881640071028, 0x9305826f9b08163888036a0972f2653a2974f7c944e3308c5a74ade64f27425800097329d14ba7be4a271ca36d40c0ad4ea3de5826f9b09a801cf6817780f09d3a4e07a8e612c0762cf790f1048dacfdb7ba662c000c1b3f, 0x93012e4a46b62c951d1cbc9951b0d63df6de4a2719846d5191b8b445bd3a4258009642ac43b446e2001ef9289c7140f7cea93102c711005191807a5206212f5943952a8da80046b9291b1eb46e474c58000308a0568f7cea, 0x6d4000184503df3aa4c007a1f02c711002c137d8c2751e2c9e920f4726000184503df3aa4c007a1f02c711002c137c4cb974ea3c593d241e8da80050fa20da540b18072568001609be6c26a40b1c44001845000e568f7cea, 0xe0c22804ba1e5826f9b08163888036a540e4cf7cea930c9c7a17e754e710ecd680e6bd0f4e93226115000099b02c711005e0a0651839012dc1c98003743c5502a000012e058e22000c2280072b53a9b5393072b0144c9c, 0x240480002743a474800336518cf5cac602a2549c98008a143e058e2200568f7cea9305004c839580a264e1400013a8f7bd681638880344518cf66bb6a3087e0aa460052d29cc140280002059002a4e55b91db1e8f79b5000, 0x15aa1548cd79e22b4004cd9943d0bf4e97bce71d998418e0a544b980013362850f816388803695e0a064e4a3072025c99fd730a3194b958c0544a9009000388804e68a1459c645503874890198602e600043e3306600043d, 0x9743cb04df36102c71100540f5a651ac744500049ef9d5261cc3279f4f79b50393f138e60d067672b8ceaa00007be66c0b1c440056ce3a0d2b8ceb6a519191c8ae903eda80040b1c44019ecd76d4da8003d6a431817484a, 0x8d6c5a361ac8dc50266809730674f7cea95d262833279c73ea4b8ad0120022850f8163888015a2807be753db930daa518297bee441c94000114287b186889d54646023d38dc88009d4b00fc1969c72ba8336a00001c18450, 0x8810fa4209614c201a30a6001212200b21640026a1947771ae4a12b44cf78568003613524a4ca328f0a28254746175593df5487be75239266459ef4075f68624e2cd096000b04df361352058e22000c22800709743d50494, 0x79212e878ad87248ca02780d2568f7cea930da8fc19a07ebf804800a180fc1f8004b20fc1f8004ae668cd000a20a04ad0004b21a434800122288590a68703bc128e12800021ec3e4e91053a8e1234a009c94a5fc38400274, 0x2c13dcd839ba00ea26a19477688c1f8f32020c228254746175592a43df3a88b4985f7270cb4aea0cc423ccffa0412c003a8736ed1e612b07e000b00308a001e05cdf200388d84d4012e6dd44948d6651eb4c9994ea9dda23, 0x62c0022800a5400013c2831d45680043d8823a87500029c668ad0693f09e1419231d90e4760009503b07600090c3b076000a180e0fc0004b20e01c00081b028f22394c9040f319a0011106212b0010e61da5115a00004868, 0x962b4349403df3a895a7552b2700480022c3b281ad011a4ac0043d2343b00050f6d24ac7631899a56834a811c44f58b40d3082fd1c9f205c0f03cb6a0d2000190426feda80050c0780f0002590780f0002a00200622a455, 0x3d20012d48807c0f8001603d498cb00004d67a4b000098b1c1f112b001329ef3a237243c004bc5522b40043d21e1a4002db64a2a42580006114003960012404340f3736ea27b9b09a9400ca3aa77688d1b03f35eec5e13c9, 0x9f400278416419180004559690950d51a8421d1c8ba60011561241882a8edc880081612dd18659a02b62f37f0013ecc287e15abc0879e98fb365d11e90012d086985a3849a6a46d7391bc95a49832f8a0a960458c726783e, 0x61140048de30b2a67dc0b1c4402704e6a2d154258f40381a4f4b7f5e12d086ba67bd3ea6a3988d72e041c5e6a80e5cc0001072814008300095e220831060025a4258c08320c4178361d11eaa87730861222348a8f10f420, 0x9b68697810d992f7814cfa8bd3525c0090000c004ce600f2a60590030b1406f0e2a2d1540e06903b3ec258f49c07a5bfb989b4e9a6e02937e33556add2ce7a4004412ce59c002810960a66e00063b3724a4688d2e9800007, 0x77e9383c42349adfdcc3d798a5f9f12cb47b30a2f00089712506a0c804e60001a534e612574e3a0cdfc0032d0fc2b4f48008fb365d103000001c184509cc024c28de9533ee059001c545a7004b84b1547a4b43d2e6dd437f, 0x85b0b235d20736fd11a3cc852885d13e7410fd0003c985283e148004231ae36b9b4591ba900008d08450880049c9020f5020012d23020c830aa0974c200001c049660601119687e816388258f421e4988051684b03a453be, 0x38e71c004504ab2743f39b4688ea059ca48ebda1c8b67033a20a9c0304298b01d93c2decc10004ae9ccc11820009cce01c0000148e7c40708e04fd3810009cd391ca394002244451f8110e6d24000821243a27cc88690800, 0x304835063cd38e001251334981e6814688d4ea9fa182439251f9982000eaa3442d858f4dcda3a468f3214d217cf36510d247e66e8c10ef04a734c10007368d11d4500fc9564e9828322d97b1c938f009c0a3787260800273, 0x4930651fbe284f08dddb9148c91cc118200140a1d3d38a11512618283cee920a4d890f9a1121c43ee6dd2a0d754f091d22c8e482202c358ef245f3c5d4931720b45b8ad160c1000498928e3c144828f9de18241a6080023d, 0x13626c0044a9943c625c49060e61f24c5428f89f89c7372aa25b12e804904000740eb01201a3a38e0012e25a0ea1d400007012598180443d2cb43f40b1c44028b4e00970947a10f24d17a73455968156614d47391b63792b, 0x4a735542381000608f7807012598180443d2cb43f40b1c440224c4b89523a654f524c3c671d062512b9208f46da0e44dcc1494155064c5550f889724100124dffc910a6579ee2b650e6765037a58c928002590a614c0026b, 0x744e8df98001f2c3d8780025138cc24ca89539a51bd663b02c71100a2d38025c528aa3d00e12061535274b546df1ae3630a0008323051f82f06c971a2594c28cc30a00102c710092cc01d968300887a4c11ef4833aa32498, 0x1ac00220ada5be574ae8008883586b0003df02e254ea4a661251bf42fd2a95e3a780005d0c17052901d5f0d9528002220d91b20003fa94528002751ef68925d5e4d79e33c96537a7e800243948578af0001837e6fcc0030f, 0x8e0fd0004b44193ea8f92e7e60024a2299a93094a00084b129df4ca43457400381816388800092cc01d2a3a30caf7d8ebd69952f251928088156254e36147be754649a726129d0d5d32f47a3f37bca50e48d65d0a4caecf1, 0x123d388f51ea002474938052465b4290009ccde9bd0000242240b1c4400b3007a2d38025c251e8576734559680742aa947bcfce6a46b8d91ba37bf447eeed1a1c05e6e105942200073c29384708000499cf5e6bcc0051f, 0x93adb22f00081ce046b42289312a7ace3250e79cb3b94493291150695c65c8ea298967bc048f4730f5df24c54686f50a51d8521554a51a25c3d4810e5824e295ccb609f2611451e31413c0025c4e013c2780039e149c538a, 0x12112058e220059803c4989503a474ca9ea8a48ece3a0c4a25739673c65ddca22448f2027b6d072264f0c5e3a66e260a4a0aaa528d0f52043959484f00112e24b987aef90cea1342944e161b8370001391b837000177897, 0xe35827c7d63b365d4cdb8948a48eacd772f02731244446e21c1d317f155c8cb44924b83a2a809e001792d01ec74c004717950ee1d2513700006b38181638804966089088f784f9d51924c2539aaa102780070235a111ef, 0x12e0427c506ec02c06bf57f13f9fcc4292512625c4a24136649855419469ebbe498a4b87a9021ca8520932996a5f8dec1171415c58a7b1ac2127cb7a6c413c0009339ebe46b000909100588b10009642b857000e0404966, 0x3a7458f7cea8c9261420297630166205a9eb438e5b795f2002285159d4331299d3000024b340b200e6dd44db088e087a3b41c401e2548e2bb32a8b2a945286a7ad1885301c2ad19a35014974778032465b12400102c71100, 0x8a064c9d88231c4e56d3241007dc4000087c9d220c50272528fbb6c272002201f73f4d7cfb80084b1551ed1f803054e4960490ca5c0800064109beb2900013c920092cd02c8039b75136c223821e8ed07100755286a12c07, 0x9ccbe664bde052200411ef9d51924c4ff508200004e0a2d0962aa4e0f0fce13c23754dfd2697e596208003de994e6dd44db992f5a7340b4a8e8c56bdf703458f7cea8c934e5eafb59a2021ba204650e5290800011061f484, 0x5e2869cb4cb782f151c86c0ee935659a734a974010000121101296510000004c0b2cc40027b9b75136c223821e8202283767eb3fa2644d852f624085596b469ff12e09e0000496681640027b9b75136c223821e838803924, 0x384e08e100063a869dd2223266ddc21c20009c4db9b70009a9009930009cd389c231c00243c9054e4ec0006d1044e40002a090e08410004b69a82404800096d3882a0540012da5a0da1b400471004004d88681e6ea1cdbb1, 0x81b029789c173000221a723827040040b475042064aa95a975af8008830f89e13c00126a292995f2001549393f4805cdb9f0fc3c4dd4dd54e0008ea292768040023a31ceb578b821527e8002a927259478cdd276ea1cd98e, 0x9d4332324b65985940025362d33043afc85866a5b0008170411d42c0012c85588782421c003f360ed708241200131d8335a1fcfcc002a78a0aa49c87e5f2805cf98e10cb6de4000730e7dcf80027821a65c1073e0009e35f, 0x30c0016d27a940a69bd1650003bc7802463aea66cbb274486a6f3b979a888400004da8a48e84f09e00136bf692324c8685592a13c0000900e13c3408063b3dc0116508a0080025c4e01142280088f140b29263841f9e411d, 0x2d026442b542d00018ebd60aa435bb49c534dea4ebde10037992bf68d51ac638ed2b65a134bdb2fa0a5ad28752661a77168000c75eb05521adda4e29a6f5275ef4b318e3b4ad9684d2f6cbe8296b4a4cc34607ec0021f186, 0x7d25a0004477a11c827c451001fa4d22996724e014917a72d5f4968000c74b43d08fd1c8b1162000f598ec0b200388400de64a3d1ef1681e46e4dd8fb966e92391680003798ebd60aa435bb0808161fa4d16593825e4eb24, 0x1c53ecc280900f12625c4a91c9045f4ca09e5a11491d1c12ce71c29a0c4a07a4ae5260e44ccc14945a00050c526a4c0005a068de1498004b20d01a00088ef42394452c502c800e2100c947a1681e26ea59c93805245e9cb5, 0x816388804fb30a02403968736ea1c10f409f142730dea2d0962aa1a9685892a3a315ae04048002d000a54809895238920be99413c278000052a67d98501201cb44501bc60a1125474619456bdf7acc282a96800000a54c0b, 0x2faa585f00088d28a668095f8a59d683909e002668994a6bf0c280900111a5114e5f84f1d6b5f00e0000380230b2a6059001c40263eb1d9b2ea41844a0ca8a48ec424353986f3c0a2ce462acb40e8924972a8004000014a9, 0x55693899ca35a900d1e2d800108cb45275a800099a4a5560012707848292800487920aad2080000522a5d16281cee5df4bb9d817e93a972d0694c100003c3e56c1680004924e0975f65880001e1f2b509200081f22a074bf, 0x5b0831c0b0a84aaad27133946b51fb0be000f5e0240047902204a1d7ec000bf4975f8e04002d880470d6c0004e69c8e19c3000b61852d800122a074eca4ec2a8196855669651bac61400293d045dac28003ff91503a12bbf, 0x80b0190ead800112a6540f91503a0580217ce653b2d817c000328287369b58bca307225cc139e758c388c8c159cb60000426286080044a9940a207c8a81d12e2480288c2f07d00709e2f64c261308cb25d0be2c4609ea4b5, 0x8160085f31428825dcb9194ec2f8004a3072609cf3ac61c46460ace2320005f44a99503e4540e897124014461f401c5ec9855b28e5f950702b610630a628001fb3d780b0190eb0a001039d644a99523a49bff8072451e3dc, 0x88aa64540e897124014461f401c5ec9828927d424a397e541c0ad86148316c0007a5115e84894a6465d69440012c929b162330b1afca5156dc5ad14e940cd88c80096494d8b42c6be2adb8c2629c4640044a99503e4540e, 0x204395f138a572574ff4a9a2c539fb000932c52548008807f8ff00091d24e14c91805088001c1386f7201000096539cfb716da3c454acc702fd80049c12ebfdc0800934c516d32493adc40014c940bfd8a00089532a078be, 0x472348924f20012c855cee0012744bb6c61c3c66f00029c0e44ccd59392744bb6c1e24ed4c99d9b600142279933354000be08903e254ca5b049954c8a897126058027ed26e11055419309ebbe498aaa0bf21437b0c8970f5, 0x24cfda7ace3a0d2ba6dcde5de155063d733abf25493a852ae65195e270a4e0b8291cac305f0001f2c318600089512c2aa0c5725789c4175383961480089532a4740f9150380149385308a48b6d6f13ba792ef1e2bbc004b2, 0x4f21124e49e532204bf2f15b000207396914009870973aec448229353e9e4220a971ea4c0048a004c384bc0f81d12e2486c092e3c2227588c3e8278bd52a490c217a96e9854980089532a07c8a8971260580217c11154ad8, 0x6188327abd79c670c9a407a32fd8002ce5c839d8600087b104738e700112a650be736ea10d40e72d12e4540f8165743291d5262696c06c80a124a72298933461120c7ae70e534c480f45a8ccf55de001cd91d0ca0094fa01, 0x112a6540f91503a25c498160085f39b7505743291d72ca4c4d2d80d8bbc223f688c3e85ea952c46125b97a4c22f80044a9942f9cdba8435039cb44b91503e0595d0ca4754989a5b01b20294e453124012cc5e22fe112ce, 0x33b0454cb06946629cb51e7721e91122485a2f80007425d469498007ea831f2213899109fccfe7f0cb4058023092dcae8550e8a7e5cbfe94662a62b96a3d045dc87a4448921695d000f5c0151a25c395ff2b992e5358715d, 0x49eae40045099a266884ea198bf0c500087e64a45c504a6c5843c2c8202684315d10e00245c3f5f85740000289312e2540e9153285f32d7eafe27f3f989913649481926831ebbe4426851f2cb52bb38e834ae32ea4dff4c5, 0x94c002284548aafd8a739f8610d0004298610c0004508a9156674ec5992718330930d0c00041159d0a40028a0b8c0e088008a0c316c2ef17f26171bf6001142750bf598b8e4caef001140660bf598b8e4cad80010ce1a430, 0x50fe754fa869408004cd98861a7d0008a11522a899153312674db204d2a620008a11522a9e73a0c466d8008a11522ab023ce74188cec208c25a5cc79880013a1d03a00013a1e73ce002280020722654fa7908871232434, 0x9f50482250d0000787cacf59e002734558ad162280029288a48ecd4360831f221357316a53502a1b230f79f4868112668a98252980011d004c3a869d63b331e84351a1a0008e80261c25ceb31199d4682aa7552b11a86800, 0xb324e0975f7460004508a9154a739f8602a66241230d454003ff94d05e0aa4994c001ff8be8a102c014a699543646446a20648e208716d2616bae81cb2980001e1f2b5d6b80029c4f0aed1000139a2ac5059f3345498a, 0x60d893120003e589312001140c91c416d465698e5a3a00171ae816d464004509170fce20879aa9e4a75102bac59afcec750c469383d4fb434000be9cd1562840b0054366549423b350d85023e81128a9d37ed460f79f4, 0x9e95409c4930660a960a500005f45081600a2351032471043c98a4d498004b43602f2302e9830aa43a51aa4c0026a3b38d71b237d210002fa2840b0047d246446a2064843c98a1b39651839a3a476653df62447a719f4, 0x7aef9295d2b000f7d143dea548be9580063afc909d2a00133651922538a45bd5260006c1edcca9682fa2840b00549967ccd012265cbca99d4c496d4e33734a5ef11e244f7d890004f54a1bd17b5354a40027aa50de981528, 0xa605d108a122e1fc9863aba5edcc91791fc1cc7e2baeccbf5210002fa2840b0052d03a12e526926653db7e93c2909b0625230f7acf99a265cbca95b46e694bdea4d4adef97ba58d518900023c771c452c000f598ea0c, 0x8d8f6e3752da5d334c50992cc11297ca32952e0bd8d16a93f0fa0008a026666ca972ebe44b4ea012528004414e9210a50965b4258003d96fc8a0e1bdea5e0018eacf7b71fa3fd2e0011400119238821e86ca3073485bf52d, 0x3de25992d1594d38c6891e8dd4a67c12e8c1060a50009505ba530008a026666ca972e21d142cd1e52684b4ea012c48004ca8a102dcb8879468e4a53de3723c96694a0002fa0580294c7d189418a3f180e51604913524a46b, 0x8a00096649c12f0d17d9efa5a0024a4d496918149c186240005f4e68a102c014cd15221cc5044294a522acfa8245280011d968a502aa940002f801087816628221668a026666ca972e2a4fa3d6994154a53df624f78e0b6d, 0x60d4c40048f22e45c0048f4d4414828008162f8a55308a000a46446a20648e24989aaba41cd211785756f4d48d65ee3646e33b2b8104fc5f6d0e5e8200011400149423b350d8312a054b64651093147698000a3b3968e800, 0x5f400222257124248002fe6a44248480091e9a88490900113c20b526a400238bd18a0c74ec9b88354d0001aba669461c9e3444f55222458350680043c4a48961cbd748f0669980099c2d969d320011540e8183c348a84199, 0x3706ac849aa87894a999c0124be84900068c42484800a45422910008e2f462845491664a1fd311ce5398349e5f6759a2a8a5c25fa995342f8d7e0840c81a8e4be00072548c8497c3706acd543c4a42497d17c00024ce7afa, 0x360700e00001de094be1c000121e482a22f8000828f626653a38b1d7a245e2845491664a1fd311ce5f24e4c7a64d14eb05c5c2248e01e18160a93ca880bc2480031d8e26e0d5c1a31d365d930f3c4700004717a31418ed22, 0x1031144900026624a243a80724147b14e544e0cc90447a4f4222bbe52c2f63f0e71da56c6e2694c8cb95797d5f52bdbb34668c0027629f0bd1fc9249c12ebeda300022e1794fafa0000e4129c052c794ceb8895d41951000, 0x92e6d92a1a0551fdedad4000f49e81af4ca53997839750e6d27078434e594bc7f0d83ec152d42866019714300110cc0180000f49e81af4caa5950878750ee5df5279761dcb417d954cbd978001485d8bb000125121a343f, 0x286110f33a877c0e693a7d05e131c194300096d3504c09800222bd23aaf40d7a6549c1e197a7d3cd49e119e6001115e91d54ca9053e9e53cd49dd681577e785269a5a46b2cf3000072b51cdb9665e000362d45a8000a7039, 0x87b23e2026a90c9c010821001121d43b9072a88f19e64fb49d97c2484315698a6403a3b0f631568c0001c9e5482280462fd65e002220a01400001784c70679800448124f49e844517b1fa391af1023b4bb15b1b89a5321d5, 0x8d6770cd8008912797d94c3acba45e46a3371acee5370011225049c98eba5838bc8d4eaa3597e2f6b7a9b0008ab4c40e8181fc3b0f0d22686c54ebd350000e520a7d3ca8ea93b888171561382103b2b8f0d2334ec1e0d000, 0x9050d709563672757a94300024ce7af55ea000e785270a6cc0027136655800156284bf4a180012453a241438a11524599287ed1927078834e6d0d535a4e9f4cd882360a90410008914da4f5379323f974b4317875a3519b, 0xa11069c2b066bee14001e1a47489c2b06834002910fe1d8d0d8a9d670a0013e85e5089e64cb4600020a38bd187e64a45c508a8c744914e49c1e10d41a736f551ecb48ab49ca1a7d7641b1db40341650c0021a0f149d3e82a, 0x104000414717a31424599287f27ca1b1d12453a93b46072be1d43b242e0a449af52acbe00014e1242098ec717a31424599287f27e93b4607250dc2a1705424d7a9565f0000499cf5f024c004717a3141d43b93c68cc849b8, 0x8d0be0004248429361388c5fa7b0f72633dc000411331ec4144947163af448bc505992704bafb286002243a80729d812844706248000921051c5e8c508a922cc943f286be2124218ab4c52681d0303b2139e162a7b0f7263, 0x2860004114359c05a93816000209671ee49c1e213c235f005a859a54ba0580030752e1100b016000209671ee49d08e138788e2c75e8acf8a11522acb44348f5eabe28310568f83965e931242414c8f991d1e4432ed5d120d, 0x49c50dc1b2f00111e240395f0ea17c00088e208e624e0f0be120a9d5fa73000447890f49e81af33a5f978afd00111e243d27a06be3947e072e6d78a1a0551fc7daf8001120410927500bca183953a904ce9cc0009cd389cc, 0x692c04831de0010f62010620c0021f1893120013a1de3bc0000b08229c730998f620a39c494479d4bbd721cc0000584114e59ca282e50a5df11e243d27a06bce625d274b6d7c276088cbdb738505e7300024153a5f9c2800, 0x2f05e0000955cab94004478a11522acb463b1c5270784348f613c237aaf8a0c415072931242417cc7950cb887440863418d95c9300025731a634001cc02c208998f620a2498ec4722f1416645493825e4ec55038060ef189, 0x4980001ca413cae2010cae34e6754e9a7001120411564349b5cd8394ec0942207e2e6000a724c8490846c9cb1b200223c508a91565a4ea63b09210a4d72309d248d91b4875ebae51da6391d17365cea0bc4681b200139a57, 0x8c0921d53bb7b28dc362087628dc0008202c730ef2ce1b31201794384f08ce5c242e6dd8d3b9b4389312eaf88a91565a23d83105630248754eedeca370d8821d8973000ef1d5a3746e0022427670a09578a5d00142cd2a5d, 0x3bcb386cc482e68de12421124ea1df24d0980e6284ea8a909d3b45572223012cb44921d09729d5b6aa8bf0d900121e482aa55400041016398779670d98909383c42784669d26a4c7369750d21c5f0dda2a4559688f60c415, 0x82a85d0d21c490c75ecc600d9491523b15a91f8ef00084908526c271b43b4ada642e675000173072ea2341cc2e6002441d439800210a7606aea1df1e58a11522ab919689243a12e5545cc0025a9100d41a8001045380b1cc, 0x2663d882c212e6750492648e311c112cf8a1150660383c9155c8ae49689243a4f082e778b80380001fd5e9de000364412ce3a89383c42784669d261de4ec9741ab1d736868d380049d09c3c2f88a1150664559688f5eac18, 0x4c80846c8229622ada132a49a7b0dfb80042001338941dc364004487500e51d1c012400223baf75d120eabd04c92144100029c2086c8381243316c2ce5c839c1c0001b220a23af88909da57bd006898c490001b2208a71a7, 0x9dd4b17c05e5e16e1700000e04cc0b2663d8828e75b82498e8211b20e4150481dc364001cf0a4e2477000504be86c8008e22660594e06aea1dcbc08588e8f1a3346b031e53ce0421165f3391da2acbb4b10420011cb88, 0x4869cf61700000787cad13d80018e899816268bb47106ae891d03929cb70d3abe49c874ea1b1786e950c1a70011cd8ec6a8d6e71d239b8ea8ea3bbb23a80003c04c04269c0011d2ec5d800065453374bb00005e50d5f173, 0x5620d00044853a4cc7b0e7706abc221700000e04cc0b1348e9af83929d140660d92e058ca130753a0bc3c1a72f8ab4bc05e5e4c76240d90000d5791c00485e18e9d4754874d38000702660589a474d7c1c94e2e05cd6e1c0, 0x9120d134a589622ad2604465ece5928e770a1e0f3034000d7d262af53a39d260008e51fa05a3a3811220607146e5d82f3174ea3c5260008ff1d8d3c7846e0023d3e834e00038a0c578fed550e50e20012d8710e200011034, 0x37e27d6909116422c1a0002103b15888b6134204f80087c9d22048411627c57b4c1160021e92c5620025a1632dea002f017498b34550fe67a98c0026a1542a8000955d6930004412de5bc0040b4747022442c8188e4410cc, 0x8590311c8821b3429450cc6be0e4a74483805c017878068e0d58044068000a70381322681cc0b4750b206239104366280bf5154281a1c08901706635f05e1e038bb9706f025a1e34668d4220771a67c21da9670061931b2e, 0x858ee5e01e34668d43bbca700c5ce71b179aaf40029d57c39d5b80063a2660589a4750b2062391043322835f0725392714343a98c2f29d1ce085578210008ea6eab793298c0031d8e31a0ea3aa43a2bc0003813302c4d23a, 0x1040012e25a0b616c0045052c9d6754995000d00001a03715a2d4580360001c0991350b205a3a8188e5af83929c20a280cc1b22fd4505ca140d18e8af042adc178780bc98cdd2bd06a9d5404990420004d099816c74bb471, 0x464f3912c3ca10adcec9e24bc9a65b9e2001140bdca098eb684b3519d4adc0023973aead142187708c9de935710c40ee8d90008e4412cd5332816d178362c1dcebab450861dc23277a4d5c43103ba208004999d8b6983978, 0x60eade762cd44a0025ba284d2ae0adab7001140eb5083b2add128004725e0d8b0773aeae762cd1b28602dbc01b2000a70998162681cc478a098cdd4714750321635f0b82fd5e8340b620a753079d8b354c8d9362de43bbb8, 0x1b23b0488a25fd3a8bc2dc1040004cc478a11500d94e8162681ca633751c4bb23a8190b1af9e21052721c2991b22080043d234455680d90011411c8341b2c5d1285b53220a764ea60e208004509400d18bada44a16e7525e, 0x53aa84462f2380090d8bca744e75e6a201180001c0998162691d03929cea84124157c39c8a8000702684cc0b2ec0851d03929c0bc3c05e105120e026d5e498c5f9ba62e20800099134d7c1cc478a11500d88251531ca1299, 0x118002420d81b0002479321180001083813226a1640b4750311cc6e6be0e4a717622a938a1a1d7b4e7236bd74c620a34a3f050ee65a1e34668d61d88c9d9338c449ca10c5ce01786a420800306612468c40004ae6208d000, 0x1718a90813e22c6c09f0010f8d08d80000bca1a411180018e9c08910311c9331ec41473b835e4111452962f8231060717aeaf8b82cb43d3a86d39d7a03b46e071000dd85fcec63b2d1f1cce1a684c462d51b10d618a2a, 0x1350b055c0b474d7c1c8210e30fc40bae0420014b07132411223871000fcd83b5c20a1c40003813226a1640b4750311cb5f0725381088263adda241c00e22312509f968ff1fda3f8c0ea810800772bc8f1a3346a27e1d89f, 0x84b1540e8107e83b17e24947e66611c27722dfc99b080e20028c4ec59d49c1c0003fb2f5eb4e68a102cf7bf65c70962a81c93825c083f43a4d50e497e330e4da49fe0300001c099540084080188a9154080009640e04caa0, 0x84b2704b89f020d50bf071001094412ab13e00210c557232d12487425caa841000a5cb6c148710007f5eb4e68a102e35c6c8dd1bc0c0719d4fd971c258ab2704b8107e8d51249c98325fa0a960490dedbf4b847206000038, 0x7bf38c8f0dc0012704bb54080000fecca7ac2fa734508160080c4d4360830389ef9d40e212c5503a0420bd1f8363b17e23d332ee5e04245fc8f06e04097709cf729808acbc82818000f01791cb1b8002734507ecb8d6d871, 0x20c060002cc0200e612a9f7ec11232132001271c0a990724540040b29c4f0200dc000082058be2954c0fa4500047f40c14e2781006e3de1e44557e4ea20ab68b3018001140201ef12c4141291500010254a8020a0011cca6, 0x84ab6177838264002282cc1b8080084257ec7be75518040002282cc1b825e4ec9c9cd02d870403defda2a81c3a466180b4920c080000be9cd142058022954c0100185992724e8971b84549930e3defda2a81c3a466180b49, 0x295232235103247124c50d5d21b05e3df9a8870ca40884e4cccd94a000f5a7340b040459671322950a4b813c294002282d85de0e0b800059c23612c5549c1e11ec2384e9760ac18a3e8f036029394581bf14a001140a7010, 0x2950456e1a1000508aab032940005f4508160080c14a99a2a44389a314e5cb304470466ce9c12a2b3a94a371993328e0bde1e46e566818000ea0014254349383c13399309e118296fee14cd800030ea05f45081600a984c9]
private def sub_c_0_2 : List Nat := [0x9e07b8fa1532a6001ca1f43e80003faba3e8002711ee3dc002483203dc0020ac1829e790001c84908e4e0c042c0df8a79e44d29912c4be3c43b4b914f0000c9999e200110d391c8390002219b2364000d08e7208c98d0800, 0x99b2a454b9b8253a8d0a207453289349b9854a5ce12e7c48b0b52257e015c2b80090e5215da2500099cb516a00102c4cccd3726c9104113d939e654912ad1de02a2000102c4c8f61ef016039534400025a4a61a279097249, 0x99b39979add2da74e704258ab2d02ad2925d0628fc6047eea9dda3444a0013396d2da000f7cea012880004841923240045503a074000be00421e0598a08874c2b8570002f801087816628b3044a2b2d02a8188a0e5d8b899, 0x123d351032060025a00224c3c661529738ae0972f3a3e8d11fbbb5740023546b736e71d138636cae0004b49943c69492e82b0628fa5d52800238a08418e963425d00110cdb1b6000e8a2ea58000009100448a0e5c4c8a9, 0x81600a668a910e6284cb97952598223170af0962ac570380765a4598b6324668558b88952c1b6372a515d2d221e3b294abb4f6a18748570010f6208e91d20025a12e1ea40df141583147c3396013edc8e1abb00096833867, 0x9d4bf0388008a102d71ae93df3a80fafca46765a197b2f54acb31842cc0027138e2cc002284641b81c4388001e23b2652d220c002128109cd1540e450816b301049c93a25c8acde330749a4b0120c3a4000187362fa73450, 0xa1a576919d961d2f52ab433723c4bd521308418388009a2f7c8310600128a5f38823ce6dd28399c8de0830009cc0762a81c8af1662dc5c4b000a128107371420587e1d32f4fe8f120c43e971b6472bcc389662785b56e9ef, 0x1d9460388003604cd27078548a500000284a0427301d8a12322350d2ba666919d961d2f47638c53074835200772675273aa40000029361400002202003a40027301d8aa0722bc598b71712c00284a0422840b0e3232231c4, 0x8b71712c0712810e0590a21222983f0e91e32f4fe90fa5c7051c9667bf2990023d82b0628f9e43945812452f0e200210c243648668736a4000005f4e603b0942b818737142058020e2094d82004eca51dc86a2b49e0f7cea, 0x2083d899b832cc001cdc5081600887c8c88c71286b11946759874bd4aad0c788f22f7485ef80320d2dcc21400010a56713c2e043c004500045381ccd5a1b191fb0e900015c0c39b17d39a2800284b1562b81c03a0425a459, 0x278b915d80022a10078aba000ee45f0180ae1c4b339b8a102c011401cf3b082383400b308a8bf8c84f1722000001c42b8187362fa2840b0052322351061c759a288d302bb45e3bb7548d1000004ae9ccc098100000808140, 0x149b018200013026c082cc001872953ad31d88b45208500000be030e6c2b8711d314001166280802761045772322350d61d28ceb40868a4d263b7f9c66094ab3f0b44d0004507363a4a04ec1cf02c0107e598ae85fc64, 0x41c47493404a6c0a010f9d8b32321157ec4f0388007363a62840b00523223510389434aec989465025ecec622759a1cc7a06a5cb318233aaedce3aa3085ed0f2de35f3a4a0000786e950f21e001389002bb00124189a00, 0x49c1e11ed24a3e8309a0007360093b03994739874c258ab15c0e01d1ec4ce5a4598b70861245c7229352c24975909d0c4178373c104bd859e705b550e9da3a4004509d8b324e11552a4f2753f61d20002b8187362fa2840b, 0x34a1c4004bc5bd340be2962fc15c000be9cd02c0101873615c389920889da518391d243d674258ab15c0e01d8b316e2e258269086120a049a72d0c36a758e9414a1659e060004218489368742714028000496140280004b4, 0x2c0921d1b291d200056cd32800005f45088d2324c00210e648e240ba20060129b00ae1c4748008d5251cdc468a128a4c40ba20648e20095520a1512de2ba5f8e03aa73880014ca343b2f9d9c0880a3b4d787749a56d62a69, 0x2cc0022acb4004ee5d4421848e45269cb49309e5dc17836369049849ecb3e550f52fa368001491ea3d4000326683d40001817d1420580291911a8819238821e4c0e9280aa456cbd08ef5974d1d16eb4c970f582b0628faf6, 0x93148cecb0e97a500129b00ae1c42b80017d39a2acb484a060012ce2cc2812729447a4d213c2382b0628f9e915a8f0e51604a8e8d949660000096708d84a0405f4e68aa06205b116067bc9e0da49c1e14a134096aa668385, 0x21eb38990710000605f4e68a102c014258ab15c0e01d0211662dc5c0af33443b9744033654871732b6a5e05700109401025528569dcba88421a830aa14b005c38800005094080be9cc0740c45081659a46446a20648e215d, 0x52d1be7d12b83290095800304a94758eb000251338eb1d600243948568608003aa738878b30003d805dd12cd748175dc86123688d5291b0002508d91b0011420580299a265cba207332f087940000c5d6d3a3940d5087800, 0x8c179cd92b07a1e581c0898f28da39c052c5dcc20361a33d1b198234ceec672e62d65b21b857000290b616c001104b596b001110670ce00014429368304002219772ee001cdcd400488266bb97865991a3bb1d68783546d, 0x61c4f0f7bf684a3d899af21b4080004ec22f094500008a000a970209d9094080f6267086122f249a460503de3828e5b50200012188c11800015c0c0be8a102c0107199a2a44cb97440500a541104a6c1414d4237328d7c94, 0x3a4ce2cc5b19aee495c5c2b46bd2c06a0c027dc301c000195cdc50141398012765980e44bb8161c4f0f7bf684a0749985e870ee46d28d0d4368000e90ae0605f4e68a102c0114004019554828736c5c220974ec0e450381, 0x600140b17c3a42b82004a369101b003839e668a9132410352820bc195cdbb92561f4d787778045c001b004b02251a3538107d1a07d22ea943e80091e2509b9170002342e34b0d4000010da440195cdce684b1562b81c, 0xe6e66c0b152264352820f3022518026b131d831182366bcbb98406c345b19829e8699dd8ce5cc5b0b5c3706c002043a279205c1b4057848c8c0b7337ecd5c011b3b30e48d80095046c8d8001485d48d8001322157f918, 0x72e26454ccd039328101b004a3a42b81884a39e7610459a05de003d5641e5ac39b0fb31c8db5406c000101b004a3a42b81817d142058020ca1185039b1b533454899440070739040d4a082f1170f30203eca33800d81e81c, 0xa058be4400726502036009474818772ea03eba2974f7d1aca34a470066b862b4180300009a91ac30a231d61f4000028162f91001c994080d80251d215c0c036266ee5e0017744e9030a231d60d8000028162f910450, 0x74eeccd92194194ae04409801011270735e40701003600111060020000b8e4cca04f4a69bd01c0000080c0e90400940e4ca06c9da9706c7bf2e92a3a2030000100251d215c5f40b005334548994400d8301333e5095ae836, 0x41a611ffc0395668839ac806c0027107d0fa0024831b0fa001c0b14500180002895024549e057000062250de30b3ecf4b2d06ca25408dc06c0000c3d621b1286f3a265a6167d87e3d2e6e058029460e5ef905278b6e6e17e, 0x9f61f81b4ca1e249a739e973600a518390fa378a5c4b8454705f0008161809e2db9b85f98539c7b883248c930fa0019681830b3ec3f1e973702c0144a744378dcaf074a0d89349b0af28c1c860278b6e6e17e766c283ed1c, 0x1139b28c000096d3882d05a0008e802512804422992785f940af11bc67624cae1c141a718be001270423f91080000c4fb30b02c0132d7367a43f036994498788be5124ec2b91533a37a57449a0c38271836000cb40c185, 0x9f6378672f1053089062937aeff8e1cb5802338000181bd124704e3a0d03a251ef1092526a22923b3ee05ca3072e78a58c89f20a61110d418a4e4abe498ac281684a4266f4672b97147f86700095c67651839180de0e18ce, 0x614a69060738063ac0043d2163a40040b0313ec1b0be9293511491d30a0097899b052ec6738da8a0021ebbdc419246498080000a4e197e0101802494e78e020004949a88a61120c526f5dff1c396b0046d00092935114818, 0x21a83169b0a19c5f8758006f4271810ce00102c0c4fb06c2fa4a4d445247589185004338044a30723ae0748a91ce59d639e97e1f460c425e4866029681ec1f40008430b02e280e912e4558d13c1387416dcdc5af27cbf186, 0x8130020221b2861cd7901c0400d8000189f6bc6648290fa0001b0189f702c5f07d5e2020148de1b40200007d8160627d83617d2526a22923ac48010391d71406f0e95e0b4d8d09c0fa0001cca30313ec0140e914de014c22, 0x9f6614044fe5520da650de8940200040b9793483f452502e8ca713c6a80d800018010dda6544a1bc0d944a811b80200001801132a250de7ac435bb0369f6616058020fb28c1cbdf20a4f16dcdc2fcf6dd3bb34334ad06408, 0x88d2327d9850053f9548ad4d127deb256934435308365a62e60da493930645f4151ae4159490b29842c0014921642c0003266442c004a82e4414004963d435c004441ae2f8004b21722e4004501f8710748b65a60d800018, 0x2e4001361a92e400217c314a052c002c09aa4f09b8000a4d6c958009a9329bb4fb30b02c011173fb2687911b7bc5ed1cbb1946b026a93c22e0024394855c46c0027922e45c004a30d8e6dd89249291c63f47f22e0000c4a7, 0x3fb2687911b7bc5eda1d2c7364adf13ea26e19cb9069174a18b51452af28574d1e3fc2dd7427e094d989fc159e2580833742ea5140027237c5d4004414e855cab8008830f8a29450012105d0ba000ae4a5a5086a5c927d1e, 0x94e0090624922ef7ca28365a70660a8b717c580c217596f281d23a25d33f0a731a28a00169b7a6ed02cb530027853174975000b4d84b7a2d40000c00888d29c85c8c30adda4fbd641845def9c949332a2510d9f702c014bd, 0x3040026544a00529e7d9759186162337693f2681b2795a706c5ca6097eec5edba7946865d6177000f5a2819238902e51446013266500365a747e0db7a0e82e54d4bc4ac984ba8009951280c3d621a0224618588cdda4f90b, 0x12a0df9bf000e6e05a532b69924c8fe1e3324b72e91682f0a417b3b8d0cdf800290cdca40007bd230c2c466ed27e53cfb17a41a7211776e70c8b8006f42da8fcf00e8b20df00006cb4e8fcf06f41d16419b0001fe272c1, 0x1f2b650d800306801000001f2c8d000009505d0ba0001485d0ba000122288590a6870385000de932a0070800122288594508a915445c3814c350708de1d2a01699631c6b91000009083506a0000fea48f50007d4a443a1cb, 0x30b119bb49f8165ecdd98226ef78cdcbd6866f88b9bf9f928c1c92b3973c070a8520a5509fad76052fccea0e808384004e68ab15a2c0747c419cb9069175169431ea1d8384ec9572e89fd0021b0e4384002590e41c80001e, 0x8a126c1b2a8a3e1d08b80001042c0c4a788d2327d985816009bb3d699527c86c4a28a5d47091b7c82f1098bb5d2ae48b9371c20022096926e0004aaec22e002220bb1760000c008216f58869452ef32a2500294f3ecbac8c, 0x9f6009ebbe422f126258bd4283ac05b2d89913549be59032d56bbfe13925c9b8eb00060c9b9370003e58f9370000080c4fb01042c7090d22f03a25ca788d230c2c9f9369e5544bf0e947c75b9b750369cb4d11d600253985, 0x91d2fe4892422e0007080821606253c469193ecc28021d72d249c9293f26d3c83681d08a689501d6000708082160625398500443475a0c49312e6a11b8a07124a1fd2989e5cd8360730660ab1a2c03ac0001821a3840410b, 0x90c4508a000084c84a2800004b4dbd4fb30b2c25fa6126eeb0a81244327e602b2f80c70cbf3d86053c05f0d726e00130b784500a49213700123224c4b81c2f5064bf4c2540c21246152dcbf16a23600253c8c96924c1b40e, 0x3880d969b7a53435ca81373754a659b9c2fc35c000b90b506decba28332dc5f1841ae0000c4fb30a0080448c88d29c858e11d6fd5149ba93f26dcda799460e48b90d5a646c1b13717306e0c8be1aec68a2cef228e9404000, 0x915472234a793f26d3cd1b9466e88d867000060869859f6aa404055a34e6d968021bd26d530d7a3849a6a2a8492f8a9006799e38434ab90ce0024789426c3840001821a6167daa90101568d39b004cb46f49b54c0e651c8c, 0xaa384004939246167daa981600a24c0e91435c934225e3178788e14f24ec8a93c5fab6e570e0a0d38c6b8009460e5bc0e100124e491859f6aa40144694f27e4da7922e35c0001830b3ed548080044342ad1a65ae6c33c4b, 0x8162105f9172785f9e3ae47b8124b196f807301f0073450a68fa1a230845c00097108009c091729c45c002995fe0a41cba8736ec50d05a84ae59e384922e00001279276384422db5325f87580029ce61c0ad36f43394e4b4, 0x4f8a71bd0d70000200c4fb30b02c012a90cf2d249c921af3986f0e98ab26c1b1261d645d7884b0724f08a8ce5a619c004939252d205802052ffe41c8222e49169c808ccec6518398063383993c03845c000297ff24e494b4, 0xa0c4788a4ae7585050cd1f7d5055d39c949053e979410012ca5f2640442d64c8fe1e4ce0a90005233c49b8002a45509b00019ca14a893f60446c0031d7b63ecb74721dae8a5f11e7103ec002a915a43c8780073035c8b800, 0x8160097884b29c4f06e11721f2a5b8cd1a52f7c793de1f646ca0b7a6044d84f18413a5ea782c821e0024b09d13a0022209d13a000fa09e13c0013589e13c001bb4a9236f5a948f27bcf7e6544a1bc615429366044de71952, 0x7bd2cce1b9c2a80018ebd60aa4344040b30b268b2c9c12f275921182a85389e2ff1000018ebd60aa435530805b60a5edcc98ff28c1cc7e7bebfdd397e2a8865d9ae48132cc10154000290b215400132a250de7acdda7d985, 0x3448320d8dc0013294d1fd1e4ad9ef2c805270e303b32c80000401800419dbb4ca894378403d621a15487cfb0385508b9fd1e41f65182950af79efbdb6f470e5bbb3591180ab80063af582a90d54c9e814b7a7b6a68dc97b, 0x1ae9f0bf0e68322f870800554af28f8e61cc0000c0677ac4340405521f32a7d985004372690d72fd3a4ab8dc0004342aa0c55455c000180cef58868080aa43e6544a1bcdd8010802ae370421646f49f03e839052ae96bce9, 0xaa43e6544a1bcdda7d985004370c24e31c2200b207d9460a5efbdb74e8a0d92197bd021d61c3228ece04952a56938aa0205e43700000254c45cfeab62c80000c0677ac4340405521f32a250de6ed3ecc280215b34a4d0e1, 0x21f32a250de6ec008400e154c35c7917e7bc590e08e1000aa9d9a0c2c80000401800419dbb4ca894378400dc26cf588685521e1f651839052f7deda287bc70dd9a0ca571820bc1b3dc5ed641a2308384000180cef5886808, 0x22e9f25ecd56f42b04e08412ed20708009951286f3769f6614010ad3d334a2949a7469f1bd09c6002b4000180cf32a250de010f582a90d6ed3ecc28021b84d8708ad3d334a2949a7469f18037a1b80000c0677ac43404055, 0x9ccda0800012ca284d551c4f05b29c11222a0d87d00006033cca89437a730087ac15486b769f66160580221e3722a8ad1003843eca30720a5efbdb74e8a0d92197bc686041c3278ece0481ca56938102f2040000012a6, 0x3e0000c0679951286f37630b3ec1000206d268791fd97a2d8043d60aa42ce240b21a1f62348c942ba42481f178f7ca417b6874b1cd92b74ae881c94133aecddbbaa0533904008903e0024b089112000ee1d8736ddc1c889, 0x17aecc448000cf32a250087ac1541010b6ec060c29c48164340107d88c53a4613c688125ef8de9f7268793de1f6610dfcb72826f9bd09d604224000676ed32a2501830a080e210b010f582a90d8160081b1fd03e5389e11b, 0x7bca149b90605270dd980800007c33b769951280c185040710858087ac15486c0b0045389e089a52b4cbbb7a832c085f09d11200033cca894021eb05504042dbb01830a7120590d0041f46f4fb9343c9ef08920c548149c3, 0x8160200f8189f7228a045072e00a66899952a00c2b719cc2a4e984b9c1154aa4b424c4342ad280400000148c88c0240f8000313ecc2c0b00402033b767ad32886855894378104462167103e81f1133ce6c2e99343c85e0b7, 0x960ce5ec9b1e4d69ef17b00c5e8c20d1244e7295820000f787d80600c000f7c8a8a12a5403719cc19c2a8339681f58d455112684eb3586063d81980087c67c4480089e105ab87d00046e94cb40ce0007490d96812c001ef, 0x99a07c0c0de5013ecc2c9b7ac1548dc9a1e4f7a650a99c13980309d94d325d39b234207466a255714ae3052600c000689227394ac4e8007f03c48e87e0660020580803e26454ccd0313ecc2802013228f7c50280e5db8820, 0x529a7e4c97b6e9dd29b215a685d981d70c334db22503a0024b1d515a001fc0189f66164dc9a1e4f7a0580803e7f5cba807ac156650a99c0264014e32a44888a3df7583ec8f219736e9ca989d000008fec0b010265fc397, 0xa521540e8008160200f8189f661419bd69944362500628001800008816fe1cb9fd03e26454ccd0313ecc28021bd26e4d4e0500f5a650f20aaf788d80613b2980eb9000c00205808133334bdb547bd3280c0de9cc07e7d985, 0x30b3ec0101f0400180eaa9081229b6c938452489306700102c4cccd30b142730de096e5e54b7150019c2acb48aa618d087d612558bc9e76b0100000068160200f89999a0627d985004dd9eb4ca0812a486c4a1bc501b8a80, 0x89619d060a9133229b6ccd13a02c06b2d7eb134670c9527469ebbe49020b4de8da1ad314030004186155481f1322a66680272f2a493528966f5df20740941804ed1f98c339752d51ba274004441962740040b0102a44c818, 0x40198e83023a1966cc42752869d41159bf02c672d303e685b895603a0028fc1583090906a3b77806000074492aa0068001d24ba0ac184844391dbbc0100000c06700c434030000040627d80881607c1000603a61554840, 0x800022144a2ba455668200000198e8309293523eba9434f02254e60ca8a48eba69bf36a0580230a3780400d7220600eccd2780d96d97e0528040400000cc74183a9434ea03291d9b310a0580222a074a70990733540e800, 0x402018000089680198e830752869d406523b3663e802020100100200000198e8309293523eba9434f01d4065452475d34d9004020080200800609700d010002058068fb12a6fd0263a0c08ecd988400a6693ca5b2328ec98, 0x600000317645200a7bbc83840c0000060043bc7801d04000238b1d9485d836a3a74ae8804218782f015581d000f11e1aab0100000140b00d1f58ecda9be0c22511d0cb398044b48aa080c28de1d20766693c06cb6cbf029, 0x123c88867000ece749c130945c2b800818d7ce0c0d0600026698500c0081839b0da101af8577903c0040080003bc1231d9485d836a3a74ae8804218782f01558080000a0dd4dd0800026698500c8a4180ef272e7c75a81, 0xaafa02b80099a61403002895142730de1d20da2a80863a3bc9cb9f54c9e540adb1092745f8eb31c0c1721636486ec2b8557c619c2ca13536660a589d86a93c040004d814828c328669421ac313526a13709d00096c2c859, 0x7ca7b85b9e06382dc004862242dc0050c0740e8002590740e8003e87d72d4568000046140347d1de4e53cc669cea056d98e276fd49349d12e15d530e9915125b605913a0023fb1d21a4391bbeb7b86ec2c8009cf1d23e853, 0x7c22f064a0f6f44e1f904e5c0238270004e26f047000656b886584e11ca6c270004af1121f4844d81482888f11d0d6194313526a13708e00096d3504e09c00247a6a20e32c000a42c2324000f96162f0004490052d41d3d8, 0x6485340500093e2744e8009349e529919135036051c12dcdd59614c13a001bb26d2ec23c0000299a614030088fa3bc9ca7910919a73b9f13a7bc6f4498967e9538e0276dda3a0c793a25e4fb6c274165530ad4180b4250b7, 0x40223e8ef2729e44204e91911a5383693f12625c0e6eca800732d7f3108478bd4033e5d400a31cd0d0d21c70475dbcbbd3a46c910a24709070db8080012a00500a0012c93295b4c92bc4eb760149b5d091d4a69e45436c, 0x308274000089fd334100021d20d9cf84e5a6b8dbd09c9405318004e000614030202733340103673ea06734551d202154cfe1092744b8bf5c858d920270149f1bd09c6001380031d0aafa029873744fb12a00a001334c2806, 0x2ae8dc56bdc376138001850100815484e91b1fe4526291d03a25c4963b334030022488dd0610d5a6de84e09d736ea1d1b966012a8bd984150274004e21502a00049063c2a0004cd30a018101390048e9af957278a06560bd, 0xe80b4250b77a8f845e3e719283dbd1384a8fca952e073c2391532b5c50d4588b10012363fc8e00c8dc56bdc18e32c002560fc979d189d00061404020552c767f4cd00c4e40104e89722a46c8e4c51fc4ec9f102e7d409fa, 0x94f12625c0e91b239cf9fa1c02763f85916249169a376f4271061ee7aeaaa6097b3761d1ec30096ae8df380800037a4700630a08154c8d8927be7f4a781c274fd0598fe3822544b63a4e40108412f27c9d0cb418f5d551bb, 0x7aea9dbb48d8ff1247040e3de274bd9bb612de96b4b516efa9d18b700037a248e09c741a57002040614034a754edda46c7f3f523a071ef2728dc56bdc3761f84e9965321380018500c0809c80299a0227f2a963a138f78de, 0x70327463a9929c2c44309b9dc3002700093825c8c42c8202684338110c0006f4491c138e834ae004080c280694ea9dbb44a8fa7ea25939418f5c5ba992f66583f0b700037a2547d21a6140302094e7e89c80289683155074, 0x9c2c44d0b7474d685e1861780024e98589655d40b9710cc58094ee17f0e19b1632ceb985e00010d3b85b8001aea042a8b10012322349f136000c28060404e4010de94f12625c4a54e7e87047d6ed38e8304e4182ddeb884, 0x1d2619848d6001228e81861923240044f082d586480030a01810139004020422999fc26dc094e93aaa42749f6b52285bce61d235d40c550142fc13ae464858c5b800010008421850400189ca99552c7486b099fce04a749d, 0x9c614030202720094c8d655312625c4a915236472623f51fc2cb096f44696b3d75552d4c39bb0e6f60c24049e42f00000809c61403020272008422999fcaa64e8971362f05b8c996009c6b48d91c7e856a37376f705b800, 0x2927886e0004b310c1602c0013b854c1031e3680031d00d400013d77b8831f41a70e71e06b47674539c6b00063af5c9da0c4a8fb06b0000406140300289712a46c8e3f4a9e3ec7f6ed148bdbd77b88311b8c90011185b808, 0x8a45ee804a030c3a45b9852720098e8dd04e9e54013b9ba3404d4b319cc09261511ba002220d01a00005e446010138100c98a1148bd98500c4e47480230ca705b8d647463978b8213436a770ce604b58a88730583706e800, 0x7a122529944540324000b7010138c28060404e401446178326284e61d261a294552f731c6eaa90809e49db9b750268c721a604e08f39d0152c0c0d904a107a075b923262f00044f082d647580000c2f22300809c08064c50, 0x4020270bc16e9e4648e954d39a2aa998a12811d18e736ea04d3821b53b854aad658e5a0681b0ac16868bd91d665ce84ae28b418758003063ac758004d25ea63d0869e7dceb0dd1d600028b8d1ba0012e0560ac001e9445, 0x1b0d68fb90b000e8802ba508e85a44b5a76f3b8858002332322ac526e2c244c88985806e770d86b47dc838005324ed7c97b20c0005e0b7010138c28060404e4012a94f2326280eb4024edcd9262332307d80030a01810139, 0xc0809c802233230e810620e09c85d007ae3590629c7c669dbd13f0ce4396a8ca9ce261d131c74619c003e3968dd9c0b1419cb55260ca1940026ea3a050f723b47821c0022ab760045ec139bb61222485ba32310b00dcee, 0xce9e47db76010138748362d435e2917b04e358650001f6dd85e00809c6140302027200864ce61d315433b9b134261d19d653241a63c8c69e19c004e68aabfd8d4c73ce741a78980006140404e17832474ce61f6dd98e8b7, 0x7361b51d3b755483083800004614030202722dd3c8fb6ec2f00404e1d20d8b50d78a47b41380a1940007d8b701019c6548a20e19c0000230a018101394f213a24c8d91c98a3f8592d435cbd8d620e0000118500c0809c8b7, 0x21a155062aa20e001e84451e00a18e8fd27209c791077a92d429beb21a831551070003c01431d1fa4e4138f2a02e8a3f4720b48dc8685520e42d1cbd820e0018eba28fd1c9042372161555510b000fa1f3a49216001cf254, 0x8972364726217b1fcc21241108dd6110d6325a8440009640a1bb31d1fb27de84728fc996228f027209c83a3a750e6dcb5012488de5510d0aa8314e2d31142220d8880000a1bb31d1fb27de84728fd1147813904e41c92237, 0x1354042e9d053ac0844888000fe0a709a9c0138338009dc2a61604e000614030020101385e0fb6ec19d1d0eb736e8c440c91343a44c00800001833a3a7363add405d31c3edbb31d1782dc0404e30a0809c8025e232a46449, 0x93526c748062720081388888c6184529c0142200041129468541026114000043f89cd1567618504037a4d1fd97a0189c8021104664604e6b4cda6394e53a68413088000021fc4e68ab3b0c28201bd26874806272009cdba8, 0x1bc19dfc0209343ca4db1d9cd156760e900c4e40129c604154f39d00a6c0cbcd13472704a836d0ac139f639b7504790e0b716e0002132216e0018e8538fe6ca3f3a70a6001f439a0a614c0018501037833bf89cd15676020, 0x814368e0aad65c2dc44000110614040de0cf39a2a9fd97afe003020272008d08b7500ab58c0da1780004418501037833bf89cd156760209363a4fecbd00c4e4010b7112a758182e07aea1e004e0aec608d8b7000220c2808, 0x112325b10ca001101010c900112a3ec8d8967f65ebf830a0181013900526e4d1448fe3ca230ad3f455d402ad6303685e00081d3b854bb016e000041fd7f06140302027200a730de8ab3b03394a1102f24644603e465a240d, 0x30a018101390042f0a709a13219d31a3a761032538e02440ce71d1746f4187910d41855e5707e5546581684a580ca1b1138178000440b7914020c28060404e4010bc94e7e86542577caac5e00097ae31fc4ec3acc0dc7cc7, 0xe51a00eb0000189c8029a6db26a897178000044bd30a01810139004222450b717934c790eb194db612bbe31caac4400016f03a249fd97a614a70990ceec0701223223ac0008816f12a3ec8e91b03a25c490107f65ebf8, 0x15a831fc006272008fd0fb7af3b08390b5e4e0d5f90b00042c2e03d4fa42c0048a81cdb9bc8b00f29f48580004c2012090700000a12bbe5563ec0014e895124c28060404e4014d555a210705139c7306833d42bd2d4758eb, 0x8085a11c8730009643786f000a25470552220024510ba03118878007cefaa5a90e00112a3ec8d9147f65ebf830a018101390045385e0f11e51fc5690d1ae15c3a04a1d642e235017cefaa5a8eb00112e2547d1e32363f8f2, 0x8951f646c4b892fe0c28060404e4010f11e51fc5690d41835c670570e80b48710f2231184d8bd580a3cbdbd78048e97b8ad00112e2547d41922a073f800c4e4011fa2223ec424ec17f44d3e8737a88e4e0b782220003986f, 0x90a4340031d00c4e4014d55125382b8558226853e82e0a6f001e87960731cc0d138128e4758001100225ebf830a0181013900512a450eb15b2692acd36d929c8e8973f4a247d8579d8759473036f531d630ad000020440eb, 0x3fa3ac420bfa269f48694e9c0ab458adb0aef8df588e38243dd3bb10a61bd15af25af000380ac394e28588004d47fc878007f13b0c28060404e40127d934528d0ae405c5a0e0a3994d38ca91147585403c90d7804340050c, 0x2d0f0273c660ae8dd6017ba00f5d0610d0010453e83d0f2c0dbbcc73020ba89c092d08e4758007500f4383775ee0ac15800110080030b1474639788b1000021fc1850402b46f49a1e526d8ece68ab3b00108800c4e4748d7, 0x9d8008440062723a46bc9b163232230b6389354a74112949f41598e0785a0869c107b44d81cc7056000170770decc16b9c173aa3e7203c00000a6a94e8229f46b8060568e87590d05c1bdbbad7078a3e5302b000c7403002, 0x10fe0c28060404e40108815b3986f0e98ab26e4d0d79d80ac1380a0782294094e056000138f27f13b25e80627200a46446a0f405cd8037448e8bd90742cd0ceb36e6f22c026a7d078000043f830a080568de9343ca73455, 0x56081cfccd0107f5fc18500c4e470ab61ca2280000897afe01018501526a699ef0140001582073e6140403399a7f65ebf800c4e40102721637874a815c6028420974f8de85609c690028003f89d90962a9339ccef844000, 0x3942b1c500a000704bed173082c00000830a081fc002056e7c0313999a02a6a89715a3c819b1d3fa37a24c4b81d236471fa1c11fc7d8599c745c658bf1c21d10627d21c1cc8f40073c8e42c80097afe24d36c3de2b40000a, 0x278eb5af833001335fc006004c587d93c475355cdd010660004500830a081fc002056e7c0313999a02a6a89715a3c819b1d3fa166702815b6638580570ab129d3bb17c6fac29ce61d28ac8788e8aa2fd3eaf20de1c2002d7, 0x9d92b550bac0be00c0000210e64a5ec8c00c4e686aa907934c0500000c008c2820272021fc02b99a220054a713726e4d0339cd1541e4d5278d7dcdba88150351cca672c54a72008000fe04dc46919334031390040cc1e4d5]
private def sub_c_0_3 : List Nat := [0xcae88198530060018ec710bc05de08530001a036a7d9d93396983300111a460060040940180300000cd846a056ea1cd85d22c650e68030001b51d1c00560007f13955334d4b027a0f4047939b74401401a3a42c5ec4f92b, 0x3000cc0000200f03e2348c00d2d84d9399aa0280008897b11a4600800c00a731928aa02801d0d0dae6dd44f73600966a500a0665263aa46860f67e1da006000044e68aa0284448c88d49cc909b00421c5b0060071f58ecf7, 0x89312c5e9841f400803c0f81c13c2ca7d52d2b0b402e0eecc04500091911a8252700c0083682a97eea170968a066002c80091911a8252789312c5e9848951f47d00200f03e0749800c0282204f55a1b4154bf750b84b4503, 0x2a938081330f108d7e30e34a7654bd23088054004469180200108800712625c0e17a6101e42562cef9df81549c040764235f8694ccb080060022547d1f400803c0f97b11a460331141125b0bc9360f01e00091911a82527, 0x1000c0a8331cf338820fa00401e07c4691801a5b09b272029932d34c434c132880140022547d1f503e0744691801801527a080cc4504496c4e53127d04cc999804d06600224c4b17a6122547d81d11a4600284ac59df3bf, 0x140022348c01000a4c003015398c90878aa26e8ed3229cc45871d600600001c469180200144989712a0740f00e3e85ec7d3080282204f02aa7d4b4ac2c409e5d2610140022348c9300180102a97ecb0b10272f4a540a800, 0x1001801376972a9c220330009a8fa80c0000200300291911801c506eca800700c65afd5fc4fe7f310847cb9741126078fa012ea0938bd2726113ca0196f3e4c7299686e0a92d233ae7480531120839d9d8030011053a158, 0x11c0000100802000c051e311cbcc310b04f00280048f4e23e0580004b61883100012abb847000880810450008883182780087a4a8962d00780022547d91400c0400206746266cb6012bf0223ad072a58198008951f607803, 0x81f22a074490061941431710825c5fc384bc0f25d188612f5d5513f11236027b41192228052a10beef65d863772568384f521c320050004b818c318000060200101084a0f00306d53e39c9880a69879c4731c0140013a1eb, 0x8951f62580c06723a46c0f0060180114e13426436a3a8180291ba0c3e2f5da08e527eaa984874109280bdada62e4e8af196022028000510a4dac088000040222547d0880184d06d53e264090114740421294e16f3362580c, 0x8920216627612e2fc2bb0e59c53a6730c5553d5060cb0660022547d81e00c04006004110052760da0a97880a00112a3e84491400c040060053345b80a61ce053aba37361b51d0fb3acc44824ce69731c44b090140005bccd, 0x53e1d04e97b376f60874b54a8e8df0b10455419f30c00e127584ad66f4028004862601c00044a8fb23a46c4b00c008a70998188dd062aa5783943180061c75988b8f20817c0040f00c0289c8033f43ec012a78951f64544b, 0x89503a07c7d014dd80732d9fcfe62608f54eea022396438a7d3abbd0900a8424f90d63157895a99b3d671922a0c3000500091d23607c8a81d1280180800c008051fa54e4e47dc7f0673345b85f13218dd840c1ac15d1ca37, 0x134174f905f55ed746d07000039ca129d0be0026680a9cd15628003010018010480dae6dd409a6bae0407275746175871f23de0cc000060da0389ccf704a038000060daea1cd84408b1f5cb3b10d80380000301001801449, 0x3661a280032ece8d8e88f7728cc30a352b428859091116bc84e82605d1496d3c061258e73c662043951ba0c160bfc3080029c0420f84d672031a08b000017d4109d000174f905f55ed74a708f0013340180800c009cdba8, 0x41ec5cdd9ba7e31d9f94774562c0004347371422a45508023d8bc5212e2fc8c01b8700f0478007368ea2804062f1484b88623132d83309310619fd88f00133404033004a580300a9cd1554fcea0e08e8be1789f50321604e, 0x30c06c3088417f0e18483c0c20000100a01133419a969f539a2aa9f9d41c2160064750311c97c2f000c30b1711e09d8eba29cf1991ba0c7ae6edcebd800a2c0330610009652d25c0c8199f0ba5744820330007451c6391af, 0x5333ea75186036ac41e0701442c84888f09ce6c4d3a35fe23c0036269411a5294e63a1119c955284d30478003ce740f43150e000266ce68ab1404239717ec180d986870c241e0660000ce6680a9cd156280030100094b4fa, 0x162000193311600003083399a02a734558a000c0400600440a6708f98ec1d4ecfa9d46180dab1079420380a26085541ebb97508cc2742c69433ca701083eee82684467223c0000a9cd156671020c20ce66c5000602001306, 0x7728ce0fbba09a1119c8cb0000180104408b1f58e81d0025d8201b162e318000c0606d2c820c5000758f3b1a18000005450940008040030cc184030da9dc2a427410736ea20698e1a2e58c205a59a5ea5b8b1178000a48b0, 0x7361018bc9c12ebec700003625e065afc02035800471782f15e224d1960000323a9cd156284c70060200114e0201342fa9d57cb2c820f7698ce56e4ed088092873c109a00263ca0196d325284d66cef42284d000018aa83d, 0x13000005450a1139a2acc711f3340400219a2885904d1c06184c3073ac411a604d00139a2ab029b679c8234c1c00003083399a02a280030100180109a47413a1640c19e8e4269ef9d52d8220458fac74008d62ec38026800, 0x6198308e059a7b1e48174653755b90677a1b811856652158000273725ec3706e0009692e44e0fe9b0290510dc8e56399c33c9b83700004815c830461c00019eb3608610c004e68ab1406490494ac1d6833d9d43a8b7ae6, 0x98e2f0478c529c1344c5081340403083360ea75684ea30c3a88429c5cc554b7b4c3b27a0f1bb90f210c2b04408af142180099a0cc054e68ab1426380253aee43c88f010c1cc329c9d42f0628991350b00323a8188e4a74a0, 0x8e118b1b1d056b681382670617402804376014004cd0140200108f086c19849860860004780201000c050660c3336734558a1282638bc18a5384d09918d04a7501b66c10e528e767210c0000201000c054cd8a128273455, 0x9d4cd99cce80be22cf1bb90080901297863a7519d047008001351fc08e002500025b4419548272f611c2e804008000054e68aa10e8508d004020018660c20ce66c5000cc194ccea30cc24814ce822a74a709a09c319b1339, 0x8a139a2a80459825c5face99c39c02d183de7417231a29c010004e68ab141660bf59c39e670971093a8c32e4600538e830e00a000054e68ab1400180800c00a668330c219821d0a00b2805e06a29c2684ca3a18c06e09508, 0x11000c04006004b380544a91503e3e8254ec110fd0fb0b834d53b110ae5393e2871ca028000060da0a9788250000200208800400d673f89cc4ca2ac300e25c02e0bf6bee7d88b9b7513dcf7825564da4050000060200100a, 0xe8129a093f6c4210bdb178a46589d15e0220440044a8fa0285bc8e91b03e4544b893334021fd97a00c030023f4a9c7d8ca29c2684c8670c70b2064f52448de719914181d01684aa0c3c9ebb3d2ff2b89f9966c40b400004, 0x81f22a071fd97afe001806022c441ebb9750efa5da3a3ac79c3bb3e68ee566397b3e31491b93a066030000f961a0cc0000a99a0200144a8fa0b4222968960305bc8e91b03c021fd97afe0018061342651d40c67c18d1ba0c, 0x366044000020100104444a8fa0b4222a10153354b0b791d2364540e97afe00347f0185398883d772ea1df4bb3ac79c3bb4772b31cf89027d08dd8103330e030000020100104444a8fa0b4222a10153354b44b0182de4748d, 0x24000054cd0082225e8030100180140e91503e468b70181b41500e736ea04d37823ac443647f07a75e61a77244284060000142de07c8a81c0125ebf80060200300c1e247408b171f625dcb8bf4bc04a848d90180011d18e, 0xce7c1b1084002b687917b73af62803d741a10c000023805e23e80156011400800604d288103300139a2a986112c1c1680001939a2a80a99a010441fd97afe00180800c0082406d01ce6dd409a6bac613b83d0bac45401ef, 0x1ea15c0026c3181580030752d31c2ab5350ae8c26800004020020880153340602d9cd1565ebf8086c1e094c73e0d88218000180080400a99a0104402d98939a2a81b7f03b0380331350b00323a8188e4a70123fb2f401cea, 0x100000130788ca753b80e0080000300201000c023f83fa220054cd01939a2a81205b3100d8ec0e010c6d4ee15413a0839b75026a0698e23ae5a0894a6043458e8d91ca6121c0d44981342b1ec0aea758183d006000c037f, 0x8c0ea821800164049290120012c8090120009c059812000019d423a0da00c05cb40040323e8440ab450734ea7a706406000750ee40180b894f0275077a292ec2280c0010dd2943a4a20280000301600a4501401ec38668d9, 0x153a827446006030b6ae60243345109103210cc488e774d34220456760280044040c1140042c8168ea06239968fed1fc1949210dd520d82b1c58eb9d756920bb23b7c4ee115a2d464f9a16a1f48d08021800968ff1fda3f, 0x7728cddd02b4751b801cb459cbc84c82e7f6f020ca494190567c1664100280000260f1180180b96801a54c29822529819d60080f5dcba84661b51d0089d4028be1785e4231dd20c7f6e5cc52da04c0200003d772ea003233, 0x62a03000002010040a730788c00c05806772ea11986d774a741580aa142fc06099598bbd3b4d597b2282210b9a602800006004ea015a3a8dc1b6230030172d007bfb9d4832802b09f0ea82207e7062000600000c009d4010, 0x8faf0566c7c9231ee3c00c00000e5a24982a8e60c8064751b83680b0040ad065005613e1d50440fd3583720859a0480044600602e5a1fd9c00056d0f163a830222b00020000180b17e170a7446004b3177c8a02803c761e1, 0x1d4175733e22c604a75b49028004004403e6050004883be048000039689260a8064741b6230010253863ebc159b1f248c7b8f00040000202053a230030172d0030bf0182684c84e0da8e807bfb8590327524982a004094e1, 0x100000180600400612804736ea10d07863aa749a29427200400003027398030020da8e84f80400000983c4600602e5a0060105380800a018b380209a1321391d00f034fec0cc2c8193a9249890022104bc9d87036568115, 0x894ec4c906c5e22184d27559a030060004a8e8c13b7c0180000302a090ea1cd8039686c0d64d4a008c0ca249754eee0bc1b4468d91f03f83e6bd21bc901400007006090ea1cd8030160089cc1281f3de234ea672ac8a7060, 0xf064e524946001c00001736ea08b0e8267094820080180380180b00505e8fc1b47c825deb960d90280799203f126258071f40545e98400e0003580e00c0a8243a85e22686786a696a341e80f0000380302a73600c05802, 0xe5a0020e84b924a9c82f06cd11a33092ba71d0601400001cb400d1f58ebc174c8a432d000304b806808000005d413384a4107439b22c02003c7d9ee03003800002e6dd41161d04ce12904010018150480072d0f880a, 0xa006000487920ab00a00091e4b4098004b41d80780048491de580c00000c0541882b2d4058021aea98438270fc020000010072d00339b7504589980701002a8fc158308326a500328ea9dda2346c91c1fc1e4108ede1007, 0x10000008070080183680a4751b801cb4a3e8327c3e2456ae4988022f8154224187549011f82b82a02e763a27667916580801907919bb901e92c0980100000e5a00646691809814030065c201300096d388310320012da6a, 0x33863eb1d03a5d906ba215e04e48bc18f11f23d801000ec9d9a3a0260000180600e1b40541882b47d1d46e968009065007545f27c2407c40042d20876ef0e6b3bc496020098010008e116c2e026002353aa738651133a5, 0x97409c0981300004df3013000108194884b4f65bea2d06ee6c098000066140302027202a0c41596a37a8f80b004c740ec9b5528354ccd4a002125017b9284993c8967371188c80700000e5a00600401c36a3a01547e0ac18, 0x9f0f8a0c3aa4808fe8041596a3780580c766e8a0f1e4466b2ddc80f0260524d0f22f744c078000066140302027202a0c41596b2d28f8074188ea374f87c48ad5c8691bc02c0111520c9ec5d01400000e8fc1882a581241ca, 0x45af6638a5d42083113bcf028001243e649291d210147c51c50425d41889e343bb85c92d203c30320000a20c8e2c75e5222928f26348140011a2353bb796651202087860500000130a0181013901400e5a51f00e8311d46e, 0x9a940007b9b750fe8ca3aa77663911b8207e2a5042f11aef0a230550deb08008000072d00098500c0809c80aa3e01d0641882a8ea373aa9f0901f100f410f0dde24b0109080cc2a02803c0041649305524247484051eabe2, 0x77603d11a0807e03c0000631c00dfd41882b47dd439b00535006494328c75ddbc246c8ee0f1332681e14a1397049f45480f00000e0c51f9680180120c41a074038000072d0030020026141013901547e0ac1896a01c25a0c, 0x30868984b6297a0800039b75000e5a00111a03d24c17836825cb23e77a9140fc7d0140180d1b02727c4150489e138c5ed065e32b8911a336a080003b47988e00f8009a8f18ca01a000ea1cd80300d0560c0079a9400ca3aa, 0x1e8f612cc70140380304849306e0b92e736008c21a26132f4fecec23ad898ea8c272d6a758ef88d3aa532ce565034c50260000040180b7512d04680f47b09663a498368f80300a09105c9739b0051f50481a3604e4f8820, 0x2cc8cd0441e01809c0043e348098002573400800000111a00c05cb400c009cdba801e1d09724947a02a0dc2509131c103b104d38cfc5069532b8d1b096052f49b362630d1c573a350a03c0002076312800803016ea25a08d, 0x6aa048008000060180786d0150560c23a00eea80082734d2ba834e320b1ba7c3e2a3e082801ca01601263cb4004e89d98133c8a6689ac697a7f4dd84a6500ac0000300c03c3680aa3f0611d0077549025a23f8dd3e20abb9, 0x72d28fc15830f8920208786ef125808484066150140100000323a0da00e5a0020e84b924aaa0080000180b9680180080f0da8ea3700401531e8fc1583001cb05007553e0103e2456ae41302734d2ba834e305697677b53, 0x76e02910c2e01e0012d25c89c1fdd287b45a85564bd90140280025c4b21462727090c1482149088121133c888889ac4a81e4d41fd360320c862dd2bf77e26a53726f32a7d88535b4cc29cae0a5146a48a38904be028003aa, 0x99a02c013e2010e880601383d35519a4610825ddcbc949603d94a21450f3e1700a010000023e200c8e803baa00747e0c2409688fe0a80801907919bb9496f240580200333436b5f278e8809cd5108919d9d004901b8ddbd9, 0x486f2404000008e6c03500751350ca3bb4460fdd518e00333401d1f82b061fd1ca4908209e2f77622f8c21059543700400000c8ea3700400e0227c00400000c0251f8300191d0077549025a23f82a581241ca002d7c9e06d, 0x8006668060046c4052f104a6395500a000020d880476312801cb400e9260d92e0e8ea1cd80199a0180119217a4e4c227c9542e5cb00a000011d439b0072d0034d4a00651d53bb4468d81f8084928f60bc1b47c06a0fa16, 0x72c8f9dea4503e2f4c24aa8144f27ac7d3608f612ccd0160180713930a1640acec01800001cb401001d24c1b25c1d0023a873600666806005129d880a03aed0d8239382e59788b93249f09c80a00000e5a00800e92497074, 0x8144f00600e13735432a548e89849250101600006001008e6dd400396802003a4982f06c0520972c8f9dea4503e2f4c24aa8144f27ac4691202cc292732526282aad0ba03800001008e6dd400396802003a4982f06c05209, 0x312002000004cb40180000285c0100000401801cb40033340200800e1d0972490151f4d800b5e2094c72aa00200005008008e6dd400396801d24c17836825cb23e77a9140fc898fa6c27380199a02c0144617a6127acaa, 0x2800a0a41706c09800910744090000040280200b96947e0c3d5392835241600db28c1cbb59b4df8e080f0000118e80e001258e600c0000040541782a828058000031a00500000f3980400000d128038000091f403000, 0x3a002669225940680000a0020100180c9c741a570353df23005cb401e8280912e02706ddebac48668c364a30930de6d40a2ce5ac1501402aa0178300108064004717a31418ec991fc3c5938150011218ea1708c0a0d9814, 0x77aeb00e92897610e56a9630a07a8fc1841a07d61a814705ae1c81d0012c85a8d26bc07c0000a0032d10507425d06d4e1a303c0000100a00203271d0695c0d4f7c8c0172d1eaa0a0e906e782433470dc0d2812d6ff205239, 0xa3f061ea9c941a920b00207fa0966693c5020640000101403271d0695c6341a9ef918a59618e21e8a05bf09904a0000080a01938e834ae31a0d4944ad52c0800009422607c000010080280c80c9c741a5718d06a7be463c5, 0x77b47e0c20d5868e01282603009c0039404c0980007f56a0980039467809400001004028064e306a7be4600b968eb00f813a3f061ea9c941a920b042c04b3349e28103a00000802014032718353df23005cb40320740f813, 0x964354138000040280080c9c741a570353df2325a01d04ef55050748373c0d181a5020ac9e3fc8148e40e80000202a834ae41506cd1cf09681d00f2ca2520ac000010140740c80c9c741a5718d06a7bc1012895a6140f81e, 0x6f7294188ee064001389c5062000071ba1e2aa00e8000140100180101c0d4f7c8c0172d00c81d01e8283a12e02706ddebac4861b2518490d70de6d40a5060a866c3804e0501727a1e20640044888f1410baf536727417000, 0x6abc09701201ac004180d000004050029c741a573d541506cd1cf09681d01581a472a060693c03400005006008004010030180d4f7c8c0172d007a0a0241d0970138368f11f3c1842e9c360293f0ed82406d028bc00e9b3, 0x140180180b03282a0da3c770f051f00c9c741a571a39684b83a2440240c81a9ef918bc00e80d97a7f556a8029c211bdb480620dc1e83f084034001cf0a4e2c210004d48141f8004d480c1e8008867181b80000200e461ef, 0x25c04e0da3c74e069db00d31c3cd5500d0000180500401c004010037aa04e461ef06a0300c83201682a0da3c74e069db23e842f065a12e0e938e834ae01a17814014202079554cd06ea2c5f80d0008e8c72f506e00002001, 0x4905816183f9b4e9c3423a49a1dc4f8420be034003940841080007f56610800239383305bf03f000012834ae0260781586876c0f4004cd034a040d0004ce4f80d000004028008060080641900c06a7be4600b968f5505074, 0x5843b81781e00002800819006038014e3a0d2b8c680b9e07205f20a7aa1a11d2968dc61636c9f374bd8190000020640c8008d11a40c8000020280200601002e5a48c3de0d4064e3a0d2b8c68190640340d03da3f060e4a0d, 0x261005cb48330620d87425c6894e2ca1c81a0808f302a0514d4a055aad81903d00099caf8320000280080400c0080180b96938e834ae31a0ca0cc188361d09701307a078159011e6eb00a23c47c075603c18426ce63ca5, 0x38325dbf03d0000280081901c00805cb403c0f6781c8414f543423a8dd1b4dd0420885fc251035380780000e0040040180a4152f64e84653ea657b0df9402e14004400000405002006829bd11a5eca5a4f98508400002003, 0x802800ccd96902e6d03d2790603a01376c8e6553b53082f41fa81064108003943bc0fc000040172d00f4da07b0660c41b0e804ddb02b47338d651843440780000a002010014da0173c0e420d490581053b507ef54a7a39, 0x4d47ec28000728ce0268008830f8a302600143012825000290ac82500138e8302604a0600c00000c00401239252e695504506e12c0044863a6e4dd3e47ae84517bf108a0000080a9690603a4cd7f84f01f8325033f422000, 0x31c8e4a83ac3628f11f3b84625b20e81826a36cc29ec0300000500400c00c0380e01a078224e3a0d06009cb425c1d12241983610a6680b3247105e8cb47a12dcf3ac478ee1d3a318730750f81804a59c1304d14c14012800, 0x1e60b820000890c747884004a0980046842ef550544863a3c411045372f741280089111e284718d0b364e0975f6c3cc682295c3b5f78220000280300d03c11271d0695d06009cb44890660d84299a02c12a810344f1fdc0a, 0x474aa82200000200c0380a0080180700283004e5a12e0e89120cc1b01a078214cd01738e834ae31a1100c0df065260201923882f4258cb73ceb11ea3c770e9d189c183a87c9a9f40bc0a150af50d0060000014ec09834101, 0x6bf1b89e46d3741005c0515ec060000015021006f8400000040681e0853365a4198301d0970183081100e84b0a0145408df0800600000300e648e20510004f09ec0a0a00000104406ebd5550f30960000702803a07400068, 0x30000050010080365a01801e8283a12e026074214da76c1b00980000400c008480da0a80a02e3672f64ea7a6f4a6a5001e50143c6f842000028038813253fc0f0000020640700a0040340581e99a1080c4f0390829eaa3a, 0x3092ba71d0607a0000200a0020180180e96902e6ccda07aeda0cc180d88e43a12e7b0ed40e9b10313349e4aa30938c1f8bd0649846411f038b3415985038000230286d8c90a602b0012d20c07483306c0582b59538cd1184, 0x8938c6450607f2b8809a34f8d9c5703f0006cdee9c107e00001801014009054b40e84b80ecf00388e5fe3d80313365504b30825e4e8c7190f91eba5e4228b81f811084ae4ff01800073c29387084001399ae07e000d11a3, 0x56c9e89b0ae694154000030153340e08412ee5da73fb2f0639bc042000004050060088f1e0a3e4140742204b1820fcc21a20841541f800052704beaca0aa0000082e126404178f64fa1080000101400c0120a03a12e4e884, 0x550154000942181500025a0a81080048f24a0fc0000a0080040180b41506c1e81c9681d0970449e0061cf3ac07f3344d042594a70e09013201540a814940a680c00001401000cb40e8828970441353360da9c2026400a814, 0x5a4160000df30b12223c5006a85e340681e6405ea814084154d9c9d1fcbd4b289a2f0d1129ccc0ac0022431d8d11a50b9ba1e31b42abd57c51b9160560af33c2a8004b41602b8001284402b000890c74789ba8d082821054, 0x2616c0e4b44141d09701d03016025c9d0a204480acf30a37e4fcb02f0044000030020080e84b93a110170111e6aa8088000140040300b41506c0985b01a061d3a3c77a90dd603d0392d03a12e089336770cf5380781f856, 0x8db1422a0fc43a6e84124103017a6ac9d17e711722812c6554a1035648d14bc058000aac224508a83f0410187063bc7847163af0de017674ae890c044000efa238181fa3bdc18440004102650a4fa0600000600200c0500d, 0x330de85c04453c1c49885a00000c074bd93a1193c8590008e83686829c264080440b000155c6e0b03d82246889085c6fc6963b11e36c508a83f10e8821ceaf82f4d517e71172044000aae3708c0891a2242171bf1a58ec47, 0x601c0500d02616c0e4b402347e0c3e27aa8342b86847432e370430b11b4dd04a99ae5c04a209530fcbc2da0220000c80e004f551d46e8da6e9f122b5721a0e48592fe1288185a0940000400a00e1a11d2ab10435d3e13c, 0x5349ea500ae6944d82503f0acb342bb9e0d8e9d1e3bd48609d6900d00000e504b74506104f05700000401003014010d9c9d05c0784d4cd094ff2052396f05e06b4ff30a12800007014025101785b4128000010080080c80e, 0x40300429c26971a841be0a966cd902200005001004f550501d028bd4d9ccd1352f53d37a158271a500f0000280100300201a5a00b01a04c2d81c02203c2406d0548283a12e02906e7801d07a0b8d9ccd13407a5ec9d, 0x227f40982798c0f542b7a022001a54c6138a141e80029c2680e02700001cfecbd5c6cf66b81c00001cfecbd99a5f81813c5c6cf66b81300000c0080600803d3d37a138a6a50011695334bf030278b8d420df054b366c811, 0x59a6146fd120b0000018012d4b32500df5c61680000800715688cc667a0f42b85800000c62cc7112c242b80001003801c553fa2800982798ccf41e84a60731c44b620ac000040038aa758f3b95094000798e28160f40000f, 0x102a069c10c0000040070071566697e0604f28b05d3df3aa6bc985d01600000801c0180200f8aa044230560b1334bf030278175662cd1e73640880000200cc28dfa2417400008008018008030ad1542c14e13416879cd9, 0x4140749e100152bd46b848053368088000100080180100e028023d54140762a80f0227c0560580c0184a703d95215c6500c3a0258f71b131c70dda80f00002003c550c274c3080001001c01c550bb448f7cea9af26174061, 0x22f550501d8ab02e0540d33418024101472bd55505899a3454e4a9236030c308908d2e97e34f30a7583181100060c6e8630005242c0580002c1be14c0b00000080a004f550501d02302c300da5ea04400001014008023d5, 0xc933468ca901819588afc3ac5e1ba867000038144c80ca0000100e5eab307886400001c800a90e216000001014008023d5414074078112002a57a84b9b40a46baaa2fc03c0001d05412c258000100080500100e03801806, 0xe20000500800e0380100100d154078e999c19c729027aa8280dc0a81a668302b10e08e40a4100d60b87884559a1b80000a00201c01ccd1a2d280637a30ca164c06b00000800803014f550505881702a0699a0c04051cc10, 0x38c803f5a03343f3d768211c1f80001a1ee2d2b946c8ba1407e0000222ac568b01ec0000e0023c412a7506a1e40000799a0b662076000020038060080043745501e3a6670672041c47101c59b3647981405c9d413035, 0x8e00020c4f6a01040025a9100ec1d80001001c0300401b154078e92053383386e0e21d87103f9b2b365e8150ac0fc0000a01001c00802006034078e98ab338370710ec26a668671ca409eaa0a1e60503c9b394a0fc3503f, 0xac4fc4486719241252d11094cf58199008e0000400701c00e2a986112d2dae1d630a7c1ca846a1e19c000076940ccf80ac1c41842b00001001c0200a8aaea66d4030fa1b11c986112b09da8410980bcd89ef0d4d2d6e155, 0x1001003c5504e1289e05d0d4054099f01581840980001000e2a8566f44fc4486719241252d11094ba1818e2094000040078aa5382e86a04e7c05606104e00003004002b3166a759b20507986a00002001c5599a26854847, 0x6506c4162d7052705618560000200100101c010030030264022a8ac204b4cfe8f1140bd42c0df5c6a009e14a822c09410890bc14d81ba9734758241c10ac1580000701461816ac330a6c45685600000c800585993b025000, 0x9300c09800004004044557aa1083a87407611c0984a2001583513c0ac0000080700637c74ae33fa5318d06a0000200180101c01c0100a7aa1081d8750e811c2b01320115654c3030a37c74a8019cc082302827e619922f5, 0x200380a0060040245530a37c74d140941208097828b2a58101f5002242b2c20940018ec710bcf05e28770ac0016d3752981280000e004004dd0457d211c00008004005ea83b0e81d42145508e04c250df0ac53940848, 0x112159610110000200100a002019eaa0a01b1541f8420ea0ec09c0b815034cd060473041bf3d905811d7accd1a063c6880c0941c566a7597404c0000300e038020a002a12080a965420d0a54119d41783887100025573871, 0x4228b85da2f7dd0ca2dc5c8bf1863101e8ce8c615a44826920e44146fc1e81da9003c00231c6503c0000400201400c0380100902a06a3982066a05881918f562accd03c63c24101952bf06f8e90221083a83b55a5158101f, 0x54bd4258000020100180e014828190e5097368149c151ced4159b10940000080a00601c40c8c4141940ec981d20fc000070100380080a0040180681316cf550507b8ab02c0dc0a81a668302398200457a9ba05011423be4, 0x1400802081325231298b67aa0fd7a84a0a81966d14e052a1c2500000201c0500410264a462534141526d0410524f0bf2bc0ca0000500200201d050370963cd5e0540601500014ea20574180300011a1050545541500006d, 0x2c6d0c6fca56721ec0000300e9e471120508b564c0e90f40000380a00800c071921032326d4030d88e5da9b117a6125504129c152500655800a03280000603a5014c580db02306500001c0180e325231424e505615000007, 0x960c08501b1112a7608ac33821ce0003000001c0700a10264a4625316c6e8140f17c8f5d170bb5721e82407d29c4f1a207a0000200500710264a4625316d1543dae8a3a394902d50fa0000500700200cc9081919280a6498, 0x1026480f2530941083a8740761943d2f506e12c798309aa1ccfec9806c04c0000800e0100300a16c2062aae89ca150b79b155e14dcd1c15873f4be9840e60000400100e00c0700a10264a462530b3154a713c06037c74836, 0x27bc1aa810940000100301c01c0500112e211eaa0a3740a07881e06a030e84e315141874cae52a6340f0000040280700100601c7885112e211eaa0a04a61474c9f03a6181db0003c0000500100400c03bd541403409c8c, 0x1e2344c280c0ca094000010a2128200740fa09412800890c74140550fa0000400301c0062a8bf0a21943a185140b38808f305c1d00000301401c28897108194c2afb2f13a802adb1e61d0000030152744bc9f6d85e032800]
private def sub_c_0_4 : List Nat := [0x2702dcbcd901b1545f85193af54c29f0044100500740b0b419e8c3064b941900091e4703a0008a058c202e41981000045093058e752e40800000400301c02800c5517e1464e82599a269cbb1803703480cee870e06080d9, 0x9c741a5718d06a14442397278a2d3b2c003e158400000043881ec0b3664043f80000801c0180102614406825817365cb84a0651924f8655021f83e8320000280380100603a1f9789d408a4d87e0000080400700603800804, 0x8aa2fc2889706a7404040b815034302393670406d0864ecc687488000000c0080a00e7f40603593a1fca705112f02e0540d0c063d1ca766f8614640ad104218000fc1bc3c1ce96e1dace25f5067102080000a0060040200c, 0xc040078aa2fc28c9d12e210c29f09b6b39a44cd05a22000002816180241b310c0000400301c01c0681303d1545f85193a25c4203229c1fc4006530a7c1870a09b6b39a44cd05a0c8000080060040100793a0783f94e, 0x1be5bd720130000042402a05c22c0000393a0784314e0fe1349e38109a0000100301c01c0500193a0783f94e12ef55051fd1402223206515a030e81b19c741a5704d19031df6a0b34622dcf3020d84f20504d0002509788b, 0x72a1600dc380780f00000301c1464e8971e2281b80580640000180a00201a4e89730a07e7180c0c60c40000800400c0200101b155ea81393a1445f81e064219cb84d116ea66d06c052ed82da0b8068f44982f0623d93b8dc, 0x640362a8bf0a327409b974ec38c8004050335e3233d3e0100000080060100080701c1464e89710804c06c550db28c1cc0b9b3369db0290b60c4190223a00f18d300200619b82950500c8000080071545f85193a25c814ce, 0x3200c0701b06a0362a8bf0a204c3423a4671ba3684000a2803a2d000a000018070a225c422fb0cc01402800889210620c286d0e61e2510800000400300e0c806c5517e1440984081606c344384ec3643301b00002001807, 0x803c6344da472ed4d8ada09e2144cb18080002244478a0c766c8221e3266344da472ed4d8ada17f14a058e2200056760408d285d72ae416813e8233e8da634bf3180a4dbc278000a4d90290004d523c7f84000002000802, 0x29c4f1c084f0000200080372e0146f9850a204c06c551c6401e381b0000200200301c0040380d8aa2fc28c9d02606c1a85b00b02e6cbb672e088fe8f1140195670583e038c2033d9ae0140040b20112223c509b208a4cb1d, 0x320380500100804c06c551081445f83200a6146f81b0d08ea3746d3741941a80c9c74180fcae31a0696009d0ac0140000401400c0700100a37cc28320a302e6ccda72e0c5db23976a6c64d81b09e129408650fa06c00003, 0x365e24d90605606c0001900400c0223a8dd1b4369190367b42b01b001335af93c5020c4000080320080500100804d1d46e8da1a03680d8aa0d4064e3a0c07e5718d03406c2b09d5842340d00000620d6001b00002001802, 0x2f032c8c8441ae5382102319cbd82900000603a4d90605613c0000101400c0701a0268e83406d00a0c40d81f9c60c88c9789364181581b00000c0700a00801944a810566c4bc2c33db29829b9a0640000500301c8e83406d, 0x9e000040070260362accd6be4f1fb01b0000640100e00200c0200a0268ea3746d3741a03681a03616c294cd6be4f02c84496032cd881a000064070070140100180100406c2d81a01a3a409a3a8dd1b4dd0680da014279b1, 0x2a25bd0539a74f00206017060abc0b80002e1bd4701700000401042046bd81180001401000a961ac16c1000000201c098680da0340d01b09e0d41027652d0b27d01a000020050030261a00d01b4741b406c5509e5e08c838, 0xd01b42c80d16c2064623a8dd1b4dd0050403a41b27c3fa08d618170600b16b9c1472b78e394e94c209f3ce33b647dbe0170009ccd68300000200c80e00e0080500100c0345b0134751ba369ba0d01b402c555e8b7d7b1c1, 0xe00c09a3a8dd1b4dd0680da0140681a9182045b1190b32c00bb5f2780c17404f1ca08d3e0170000640100e00604c3406d00b3551d46e8da6e806ade0e613c0000a00601c40c8c3fb2601b0300000640700a00e008d8813, 0x605cc900d3e061409a3a0d01b62a9ef9d535c1c0099313342742c818bf14b23929c0842db3d782f165e87749ac1965cc70340000400100601c0986801b1540b9ef1bf3aa4c4b6071394a75105f8d7c0b8000320080700a, 0x4751ba369ba02e614c901a03613d4b02006a05c000039300816d0200000640100a00e038018130d005cc918503406c069f04751ba369ba0da014bc1865b5148fea9908c13db104e09e001662da93213c0000800e00403004, 0x13215c10800036070100000100100300301c01c0bba99b302c0280d8aab34108a08601d80e0000100100180700c05e6cc0b00a04c06c551c64028b1853e0b340e4bd3fb3344cb3d98c068000020320380380100a04c36868, 0x1401d03105e54606c0000100e034e803502f02c028130393349e0310361a81c81b00001c0080a0060380200c9c741a5718d06a05e6d00501a070c28e903eed83623976a6c64d8213daa242b01c0000200bc0b0260362a84e, 0x340000380401400c0700d0340807498503605c0281c29c104671789360856981b0000200380d0340807498502f02c02c553a6169719fd038000040040020180180e02eea66cc0b00a04c06c5506a06c71900a2c61566b69, 0x2012843dca55d0ce4b781a00001c0180e0140100681a32405e05c8c10294c184da00b47478c9b5bc6c4e0bb5038000050041032320594e2781040d80001001c0181781601406c550340807481b99a4f1719fd2c6b4d720d3, 0x360140000400200c030070353a8f78df9300366b8179b302c028131c64000e2cd97acf4f80ac0c20140000100601c0d4ea3de37e4c017816034c94e54a60700000801401c0181781601406c55035230408b632494c0d81c, 0x29406800005008ee80b8000160222a813000014021b801a0000280d01602c00006014011e500b83706506a4279a02c00006008005e500b49090e0c3ce4160340000800200c0380d8aa05e0581a3de37e7549800a0241c4e5, 0x93608c1b9b18190411cc0d586d7c0d800038028028046be1420540d3088c45ebcd04000002806008f280e00001401c0680b036538c90819185ac04d10278d10241d20340680000101001c0b80301c37cc945506c0605033b, 0x5b46e80d8001ce17d251e6046000b9adc673428108008d0ea857b3a49c50ce001b70606c0026a40e06c0000a00e64840c8c29c0681015d68806c0d00000201c0580301c0080501b1b41200d0b60a2648408df1d20d93e0f1, 0x16d2664fad30420018b2a02c65bd9b49d5c6ba05b0210012c8080de1f8c595040b29c2681cb5f8588e855c6e0360859c9040992954eb5a98e06c001420bed702602100006d8b2a087e5e010963046cda242178d32758ec6d, 0x62ca80a70365c82fc69ae35a72641b00062c06e0594e0203f06f0e90421200c2a09170fc5b49f5a73b01b28a0b8d141b00062c06c0c0101bc3f15040b29cd194431d05e1e04932606c0018b2a0042ce6854a55c8cda45c3f, 0x30a75790ab98e205ad01000006c080de1f8c595040b29c3a4108480300d8b18e72aa5be8c8bf4fa0bc3c1c45020923403593edb8bc01b00102dd42f27730b0778f004878d19a35794f35e01ce0eee00120000203a40d8de, 0xe02c0801a324206460df1d208da202199a084000178160682401b4741382202300002c0100301c06828860022bd66a8280360025901029d02d50316334d7e1623a07210c0dc4775d1207e8ef0465cd55b833cc412854a5, 0x1401c0580e00603409817004012460813241445b01a036024182e8a3b394b78211e33816f1d2676060258299b4024004412e20840000a02e00c0380b01c06840c8c0200864c0875f9475afcbd1e206c4301b0000280b801, 0x1c0040481a0365e2752db7ec6164d82b042a053c87d0ca068000040540a66d0210000040380301604c0483830a37c74c9f5c67f4b1ad35c834c0d80001401c00813006010049ef018129fb4e330a07e8b048092ed80d000, 0x520000181700c02c0500200201c0d01099b2a6058090ccb341184e0913b9eac0d0c01b90504516210a5d0340480000980701615e6702d9b60cc1180002602c01807035334549d31326143b4ec99c15c0d00001404c03803, 0x79aa00061b105603c000170060380380201604c00ccd0340420580904828016cdb066c08270aa078f543006e0e21081200002e00c0700700402c0980199a0680840b012614f802414022016cdb694138553d50c01b838842, 0xe04dfb1ef9d406c0d0000260040500301e06a0580930a37de38480941654081b0fa5e25801000005c0381300402c0e0050080040500301c0680840b0133365482904837c74d1409c122773d58150341280f8208c4210d1, 0x79c16c0fce33080c8280310300000080701604c0180e02e3a46f98501e53a4dcb0180559b701a000018038130380140200301402c0794e012b3e1813c6bf034302310c8f344b81e09a6c4403750200000480f02006807800, 0x203a46f98501e5380481804206e4dc5e180559bb8180000280e005002010c294e3625e1e6a5179c07e71984034d10208480360009e0506be0680001302e0280181c00a010008101be614078090b20600d1b12f0f364fa51, 0x3a138d8101f30c2246c3ce4a2061e6ac43620bcd08180009712c87c030000058070020700280401400c0700f29c024081851be3a40c0350187427181f79c945e69b1936c684b94c5e0b68140100000040380b02600c07017, 0x2c0380e00608c5002d9b60cc0d8001b42a605818000004050040213340794e0126146f8180365e1a20411b40240001701c04c01b713425580d80000201c0580d0380140200a02e04c748df30a0426680f29c0241a80c, 0x1140628a0e31c5028b633b2aa509a581800001cf7cea6880600001c0120140200a016008008061c63881e80f7ab02a06c0b4143911899079a0b85e81e08ab340800001c02478cbd1c61fc0780001e538084cd0120600d809, 0x3e00228c538aab364ccec59c38971ae89ae07c0000200604c058017aa061a54c6815034302396e40520801b05c6ce4eca50221ac338420220000100101402deaa0a03c11c3c82c07e06c0000701a02c0180903804cf80c9, 0x202c09818694618448d80221a2058412472301ab080ce4100880002605c03809016034008186943604498602248d841042663d9ae0ee3243cc3381f06a044000080080040180700d36605c550453b2938d919b0e06a01f, 0x2602c0681002279c4e0180d03cdea8150280ec040120e0ac53d29a1080200001302e4107b373024000038080031544498602479da78080000100480d00e02c0080302674205cd908248e1f8700453b00c00000e01006809, 0x1be6166693ca2d2304085116c1ee50ae894a5bd9c80f00000c0500101c0100281c0120080980b00e020c28df1d3450718e207a03deac0b8150340a20a3203911882e79a6e82a84703a2f57803a1500200000900401000807, 0x816d7c300117aa0b81da0a03a03c000090040380081300e02c050e999a1a079bd50280b9051ba1e21540f3e47ae8b95c8690221745b0bb5aa0440000101601c048031d237c7101a040611780a80220000080a00e00c05813, 0x3caf55eea0a084775f4cf0836b28d101200111e2831da69488849b8a666acd50120000240100a00204c0580801e042668681e6f540a02e4140783c87b07e1e94207507702a0686c6fc06c0880000e02c0100a0033347480f, 0x3802008c0b33248e6c80f99af540a02e4146e80f3e90f22040903f5301c8090008d02041ac4888f1424c127388c763885b42f02dd4cd99b4ed929a390d8ed4d88bd1da56d34a64954104a7016508400158469cb3ac6e812, 0x8910d618a2a49f0c915a1276c0600009424205c00001004f5c0b0160011a234be48da84637be28e0058000040060180980801e0400a8119b33340a37093ab356f07b02800001897298b780a0000080240680201c0280080b, 0x1e8084bebb530938c5ed060952b80f98d0040000200e0320080480a002018068030100460599924736a6c80f020054090143740a2368168dc828cebe295c8440bd0699e0627183e3300318281a3b20080018361e068002b9, 0x30a37e8b0510f61500300001401c09801012010d8cd900c0300418d87f3a83f4ae0811e5db00600000c0680b93007c288540100000580d014006718bda0c12a5701f31a01800001014034058040120226680f0200466d002, 0xc008a73252f002266bc791803c0400001b495af99a01e0000489913502c3400e00000405006004538c28df01ec94bc0080180000181384d295ad336940020000090080280080302602c0114e1e63d010c0b76a264d8806, 0x200000809202004000010124000100000601c0580d0120040114e00c030070043df3aa4c4e503e1a01302e0020000380a03801402001016020c90060045396d9b179a945e705b5020e4cd02705c0780200001400c0980c, 0x800c0b]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2568 64 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
