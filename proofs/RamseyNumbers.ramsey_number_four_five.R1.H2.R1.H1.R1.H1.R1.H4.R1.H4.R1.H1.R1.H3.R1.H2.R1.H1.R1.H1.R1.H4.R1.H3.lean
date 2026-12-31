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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (33, false), (115, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x7a14b0007614b0006e14b0005e14b, 0x7a24b0007624b0005e24b0003e24b, 0x23063000130630000b06300007063, 0x25063000150630000d06300043063, 0x1c063000310630004906300045063, 0x5806300038063000640630004c063, 0x4947101805938b1c01728b1002d18b, 0x496710004167100039671000514710, 0x518710004987100041871000516710, 0x51c7100049c7100051a7100039a710, 0x514810005e471000520710004a0710, 0x5d68100051681000416810005d4810, 0x39a810005d88100051881000418810, 0x5dc8100051c810005da8100051a810, 0x5e4810005e081000520810005de810, 0x4d691000496910004d491000494910, 0x49c9100049a910004d891000498910, 0x4e0910004a09100049e910004dc910, 0x4daa100049aa10005e691000526910, 0x4dea100049ea10005daa100051aa10, 0x49cb10005e6a10005e4a100051ea10, 0x4a0b10005dcb100051cb10004dcb10, 0x5e4b10005e0b1000520b10004e0b10, 0x51ec100049ec10005e6b1000526b10, 0x520c10004e0c10004a0c10005dec10, 0x5e6c1000526c10005e4c10005e0c10, 0x526d10005e4d10004dcd100049cd10, 0x526e10005e4e100049ee10005e6d10, 0x527010005e5010005e4f10005e6e10, 0x59461800454618005ed210005e7010, 0x598618004d86180045861800456618, 0x45c6180059a618004da6180045a618, 0x5a0618004e0618004606180045e618, 0x5ec618005e66180056661800526618, 0x556818005168180045681800454818, 0x5588180051881800458818003d8818, 0x4608180045c8180045a81800598818, 0x5ec818005aa81800568818005a0818, 0x4d6918004569180059491800454918, 0x498918004589180041891800596918, 0x4da9180045a91800598918004d8918, 0x4609180045e918004dc9180045c918, 0x5aa91800566918005a4918005a0918, 0x55aa180051aa18004daa180045aa18, 0x5aaa1800566a18005a4a180059aa18, 0x460b180051cb18004dcb180045cb18, 0x526b18005a0b1800520b18004e0b18, 0x460c180051ec180045ec1800566b18, 0x560c1800520c18004e0c18004a0c18, 0x566c1800526c18005a4c18005a0c18, 0x51cd18004dcd180045cd18005aac18, 0x526d18005a4d18005a0d1800460d18, 0x526e180059ee18005aad1800566d18, 0x5aaf18005ece18005aae1800566e18, 0x569318005ed218005ab01800527018, 0x5d4520005545200049452000454520, 0x49852000458520005d652000456520, 0x49a5200045a520005d852000558520, 0x460520005de5200045e5200045c520, 0x5e4520005e052000560520004a0520, 0x494720005e65200056652000526520, 0x556720004967200041672000554720, 0x49a720005587200049872000596720, 0x4a07200055c7200049c7200055a720, 0x5aa72000568720005a472000560720, 0x496920004569200049492000454920, 0x49a9200045a9200049892000458920, 0x4609200049c9200045c920004da920, 0x49aa200045aa2000566920004a0920, 0x55ea200049ea20005daa200055aa20, 0x49cb200045cb2000566a20005e4a20, 0x4a0b2000460b20005dcb20004dcb20, 0x566b20005e4b20005e0b20004e0b20, 0x55ec200049ec200045ec20005e6b20, 0x560c20004e0c20004a0c2000460c20, 0x566c2000526c20005e4c20005e0c20, 0x55cd200049cd200045cd20005e6c20, 0x49ee2000566d20005e4d20004a0d20, 0x5e6e2000566e2000526e20005e4e20, 0x3d462800354628005e7020005e5020, 0x5d6628004566280051462800454628, 0x45a628005d86280051862800458628, 0x5e4628005e0628004606280045c628, 0x454828005ec628005e662800526628, 0x5d682800456828005d482800554828, 0x45a828005d88280055882800458828, 0x460828005dc8280045c828005da828, 0x5ec82800568828005e082800560828, 0x55aa280051aa280049aa280045aa28, 0x55ea280051ea280045ea28005daa28, 0x5e6a2800566a28005e4a28005dea28, 0x5dcb280055cb280045cb2800568a28, 0x5e0b2800520b28004a0b2800460b28, 0x568b28005e6b2800566b28005e4b28, 0x520c28004a0c2800460c28005dec28, 0x566c28005e4c28005e0c2800560c28, 0x49cd280045cd2800568c28005e6c28, 0x5e4d28005e0d280055cd280051cd28, 0x5e4e280051ee280045ee2800566d28, 0x5e502800568e28005e6e2800566e28, 0x5947300051473000569328005e7028, 0x518730005967300051673000396730, 0x51c7300059a7300051a73000598730, 0x5a0730005207300059e7300059c730, 0x45aa30005aa73000568730005a4730, 0x5daa300059aa300051aa30004daa30, 0x59ea300051ea30004dea300045ea30, 0x460b300045cb30005eca30005e6a30, 0x5ecb30005e6b3000526b30004e0b30, 0x526c30004e0c3000460c300045ec30, 0x460d300045cd30005ecc30005e6c30, 0x5e6d3000526d30005a0d30004e0d30, 0x5e6e3000526e300045ee30005ecd30, 0x527030005e6f3000526f30005ece30, 0x55ea380049ea380051aa38005e7030, 0x5aaa3800568a38005a4a380059ea38, 0x59cb380055cb380051cb380049cb38, 0x5a0b3800560b3800520b38004a0b38, 0x51ec38005aab3800568b38005a4b38, 0x520c38004a0c380059ec380055ec38, 0x568c38005a4c38005a0c3800560c38, 0x55cd380051cd380049cd38005aac38, 0x51ee38005aad3800568d38005a4d38, 0x5a5038005aae3800568e38005a4e38, 0x45aa4000569338005ab03800569038, 0x5daa400059aa400055aa400051aa40, 0x5eca40005aaa4000568a400055ea40, 0x460b40005dcb400051cb400045cb40, 0x5aab4000568b40005e0b4000520b40, 0x5dec400055ec400045ec40005ecb40, 0x568c40005e0c4000560c4000460c40, 0x51cd400045cd40005ecc40005aac40, 0x5aad4000568d40005dcd400055cd40, 0x5ece40005aae4000568e400045ee40, 0x45aa48005ab04000569040005ecf40, 0x59aa480055aa48004daa480049aa48, 0x566a48005a4a480049ea480045ea48, 0x460b48004dcb480045cb48005aaa48, 0x5aab4800566b48005a4b48004e0b48, 0x4a0c4800460c480049ec480045ec48, 0x5aac4800566c48005a4c48004e0c48, 0x460d48004dcd480049cd480045cd48, 0x5a4e480045ee4800566d48005a4d48, 0x567048005a5048005aae4800566e48, 0x5e6d5000566d50005e4d50005a4d50, 0x5a4f50005ecd50005aad5000568d50, 0x5aaf5000568f5000566f50005e4f50, 0x5a4e5800569350005ed250005ecf50, 0x5e6e5800566e5800526e58005e4e58, 0x5a5058005ece58005aae5800568e58, 0x5e70580056705800527058005e5058, 0x5ed258005ed058005ab05800569058, 0x526f60005e4f60005a4f6000569358, 0x5aaf6000568f60005e6f6000566f60, 0x527060005e5060005a5060005ecf60, 0x5ab06000569060005e706000567060, 0x5a4e6800569360005ed260005ed060, 0x5e6e6800566e6800526e68005e4e68, 0x5a5068005ece68005aae6800568e68, 0x569068005e706800527068005e5068, 0x569368005ed268005ed068005ab068, 0x566f7000526f70005e4f70005a4f70, 0x5ecf70005aaf7000568f70005e6f70, 0x569378005ed27800569370005ed270, 0xb1062010a90620100569380005ed280, 0xb1882010a9882010b1462010a946201, 0xbd622010b5222010b4e22010aca2201, 0xa48a301099ca3010bd083010a488301, 0xa49040109c904010a20c4010920c401, 0xba4e5010b5104010b4d04010ac90401, 0x92506010b5125010ac925010a492501, 0xb4d06010ac9060109c906010a250601, 0x9a507010bd526010bd126010b512601, 0xbd627010bd227010b4e27010ba50701, 0x628831105a883110b5128010a492801, 0x6ac8311062c83110828831107288311, 0x83883110730831106b0831107ac8311, 0x828a3110728a3110628a31105a8a311, 0x6b0a31107aca31106aca311062ca311, 0xaad4311062d43110838a3110730a311, 0xab94311083943110ab1431107314311, 0xab563110ab1631106b163110ac14311, 0xac1c3110ab983110ab583110abd6311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0xb2d4411062d44110838c4110730c411, 0xb394411083944110b31441107314411, 0xb3564110b31641106b164110b414411, 0xb3984110ab984110b3584110b3d6411, 0xaad4511062d45110b41c4110b3da411, 0xb3145110ab14511073145110b2d4511, 0xb4145110b3945110ab9451108394511, 0xab565110b3165110ab1651106b16511, 0xab585110b3d65110abd65110b356511, 0xb3da5110b3985110ab985110b358511, 0x62d46110b41e5110b41c5110ac1c511, 0xab946110ab14611073146110aad4611, 0xab1661106b166110b4146110ac14611, 0xab586110abd66110ab5661107b56611, 0xac1e6110ac1c6110abda6110ab98611, 0xbad441909ad4419092d4419062d4419, 0x9b94419083944190bb1441907314419, 0xbc144190a4144190bb944190a394419, 0xbb164190a31641909b1641906b16419, 0x9b584190bd164190bbd641909bd6419, 0xbb984190a3984190bb584190a358419, 0x728e5190628e51905a8e5190a41c419, 0x6b0e51907ace519062ce5190828e519, 0x92d4519062d45190838e5190730e519, 0x9394519083945190931451907314519, 0x931651906b16519094145190a394519, 0x941c51909398519093d651909356519, 0x73147190bad471909ad4719062d4719, 0x9b94719083947190bb1471909b14719, 0x6b167190bc1471909c147190bb94719, 0xbbd67190bb567190bb1671909b16719, 0x5a906210bc1e7190bc1c7190bb98719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0xa41462108394621073146210bad4621, 0xa3566210bb166210a31662106b16621, 0xa41c6210a3986210a3586210bbd6621, 0xb2d482109ad4821092d4821062d4821, 0x839482109b148210931482107314821, 0x9c148210b3948210a39482109b94821, 0xb31682109b1682106b168210a414821, 0xa3588210b3568210a35682107b56821, 0xb3988210a39882109b988210b358821, 0x629272905a927290b41c8210b3da821, 0x6b12729062d27290829272907292729, 0x62d47290839272907b5272907312729, 0x839472909b147290731472909ad4729, 0x9b1672906b1672909c1472909b94729, 0xaad4929062d492909b9872909bd6729, 0x83949290b314929073149290b2d4929, 0xa4149290b3949290ab949290a394929, 0xb3169290ab169290a31692906b16929, 0xabd69290ab569290a35692907b56929, 0xab989290a3989290ab589290a358929, 0x5a928310ac1c9290a41c9290b398929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0x83948310931483107314831092d4831, 0x93568310931683106b1683109394831, 0x62d49310941e8310941c83109398831, 0xbb14931073149310bad49310aad4931, 0xbb949310ab949310a39493108394931, 0xab169310a31693106b169310bc14931, 0xab589310ab5693107b569310bb16931, 0xa41c9310bb989310ab989310a398931, 0x629283905a928390bc1c9310ac1c931, 0x7ad2839062d28390829283907292839, 0x62d483907b528390731283906b12839, 0x9b9483909b148390731483909ad4839, 0x9b5683909b1683906b1683909c14839, 0x62d493909c1c83909bda83909b58839, 0xbb949390bb14939073149390bad4939, 0xbbd69390bb569390bb169390bc14939, 0x62d49410bc1c9390bb989390bb58939, 0xa4149410a3949410839494107314941, 0xb3989410a3989410a35694106b16941, 0x5108200049082000410820b41c941, 0x4b882000690820006108200059082, 0x540820004c0820006b8820005b882, 0x6d88200065082000648820005c082, 0x5a102000521020004a10200042102, 0x6b9020004b9020006a10200062102, 0x649020005c102000541020004c102, 0x432020006d9020006d10200065102, 0x632020005b202000532020004b202, 0x63a020005ba020004ba020006b202, 0x64a020005c202000542020004c202, 0x4bb020006da020006d20200065202, 0x5c302000543020004c3020006bb02, 0x6db020006d3020006530200064b02, 0x6d38200064b82000543820004c382, 0x5190a0004990a0004190a0006db82, 0x4c10a0006990a0006190a0005990a, 0x6510a0006490a0005c10a0005410a, 0x4a98a0004298a0006d90a0006d10a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x4c28a0006d98a0006d18a0006518a, 0x6528a00064a8a0005c28a0005428a, 0x5c38a0005438a0006da8a0006d28a, 0x4c192000639920005b9920006d38a, 0x65192000649920005c19200054192, 0x5c212000542120006d9920006d192, 0x6da120006d2120006521200064a12, 0x64b920005c392000543920004c392, 0x4c29a0006db920006d39200065392, 0x6d29a0006529a00064a9a0005c29a, 0x5c39a0005439a0004c39a0006da9a, 0x6db9a0006d39a0006539a00064b9a, 0x6d322000653220005c32200054322, 0x5c3a2000543a20004c3a20006db22, 0x6dba20006d3a2000653a200064ba2, 0x6bb2a00063b2a0005bb2a0004bb2a, 0x64b2a0005c32a0005432a0004c32a, 0x4c3aa0006db2a0006d32a0006532a, 0x653aa00064baa0005c3aa000543aa, 0x543b20004c3b20006dbaa0006d3aa, 0x6d3b2000653b200064bb20005c3b2, 0x240000000c000000040006dbb2, 0x9a40000067c0000067400000034, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0xff400000aec00000adc00000ac4, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10b4000010ac000010a400001094, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x11540000114c000011440000113c, 0x121c00001214000011640000115c, 0x123c000012340000122c00001224, 0x13240000125c0000125400001244, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0x15d00001384000013740000136c, 0x39e0000010e0000031e000000ee]
private def sub_c_0_0 : List Nat := [0x99733265800a3932a65ccb00133e674df99e0026dcca99d37a6780099f476674ce00147a8e4cf99e0028e4ca9940026e51c9b73766d8009b74726e4dc00147a8ecdb9b60015029d0d54840051da3ea754e800a3f475502a0, 0x53aa801782f0013314ecd899a002664ca9b935e6600099932e67cd69980026651da3d3566600099f32e664d49980026651c99d34e660009b932a664d29980026751c99934666000a3d476684cc00133a65ccd9960028e4ca, 0x9240027d2534a600248c934ef24a48800540a78364d0000a815c83706e0002702f572ae4002b8540a782704e0001ea8ea9e53c0014eaa00f41e8001f7a40ae15c000576af0fb9f70000be8f2bc57800017d1e576aec004cd, 0x4af10e1a25f4e91566b80053ea7835cd60001ea8ea9f53e0028550c9ab3540050d8cb354004fd4cb350004cd57474a698003ef4795d2ba000af15d9d39a4002885089a200283d1192600129cfb48f41e8945f8453f689a65, 0x9bc0026d9fe9ba0003d4cd574af0204db538418842a99b600266aba578100d29a756736c002b953aa80200400014726788d9400024f4a3944a1e4f80093d27e5028893c00268d109a534e6bcd80013f26a4fd9ab35a1943c, 0x558ab0004ce99e552930009b67e8fd000a212822da52a49176928009bb37a91d2400137e8651da3d48955d23000af15d108a440015dabc20f4780051f537474002bb57869a8600009aac66f800570a794f84d09a0026d9ff, 0x99aae95e52008147d5cccf5593395c1f7560af4d295053936956906210a9d54a9703e269572a115e3d5518f50013355607a09c1355d2bc57747cd2950538ad8841a6536540004cd53b3326cccc000ab15c964a4e0002702f, 0x56148a8eabda1822a6cd28a5349c002ac2a54a4001f75474a00004d09cada6c800a3ea5d5e800a40ad1580000f4a715700057947c204cd574ae55652009cae07acdc9946955290634ea6cb2153554adc0f2ad0001ea6604d, 0x1354c8000f515d4c4004db2c74c00007a09aae95e2bba3ea715a90834ca6d5a800578ae8d3d2f0014aa95d2c55cac29152d57b4b8004db1374b4004cd574696960000814815952b00149e9552a0001e94d52a00149d56aae, 0xa76000272b7a740029c1bea720029baaea700029b522a6e0029ad1da6c0029750ca673669a5291154a29a800a3ea669a000a5543297cdf55cad698531a654cc004cd5741028fabc5761366d906210a954da972a0699522b1, 0xa8550e925478b7282a4000a71512a2d4667f51c002ba33b5180051c9961faa280099d32ca4d4400136caad430007de90403a840015ca12a820029552da800029bd3ea7e002902aaa7c0029b53ca7a0015c116a780029ad3a, 0x153ea8551000101edd500014e29654f00119a30d14a995380052e36d53400516a3152d24c85a335300050787552c00518a2d4600054a54ca9800536a3d52800548a9352000538a8d524004d24a74e69dd3da7f502a0d34, 0x5753369004009c1353b86c34aaca709bd378ada7180099aae95e52008147c2704d34a69d5932139071d5b4e10011ee3126d95e0022cc5a4a7164004e09c338e570009572b25529295400255cae95ea4655800a3933c47552, 0x54ea6d54a972a069a6d2b1134a849993e5ee4cc002a053aaed5e2ba99a3d42702f9572c148cad4ac95439a798c71c146c6c4f528e8cce595d16623c48a0f444e9a5248a94e8a42395e7768c4e356a89d1740da300015029e, 0xaed5e0400f53355d5203ee4f94e1a534eaccef2533a67f903c0154200266abaa3e1015e2bb09b480fb9de4a674c83108536aa4d32b13fc81e0093e000a814f07a99aaea90040578aee6604da3e1b13bce3538418842a5, 0xfc3088584362cb142980f000a755029e99a1029007a57547d5dabca387de674ca558a70d3a9b20e695592a50d8955488735524809e13d66ca8861089662a8c7598569ebdc0007aa3932e672ba578ba57c07e2927a5a12a9, 0x95a95a8c49e9cb2ba2cc4789005c07813a0f444e9a524a745213c230d84ce8b4854f4926364864d49a64cc7e4987789f29c530694d3ab2536acc83aa1562aace39ff13900447157410d5e3787c16abdc7390d2543fda139f, 0x8c69e40b80095603d490179cb2ba2cc46a0e94c0780093d2ad4901795b2893c0170012ad492594fb2b6372784a8a3e37817000a795007a99aaea8f8405761355cd203ef33c17cce57932e8e4dc9943d54ecab9601cd48a55, 0x5364214e1a556471d59aa553041e89c938b32ba72c9e4f31c00ba8d8ec9ea50ca4a2492621a858d894e7e4fd4bf2e136c345221d00c06c2671a1042aa26807954ab727a230a92a25462249f00096005c0b8009593952ac9e, 0x814cddb19d1166d5d7b80057747d5e07a99aae8205205587dcd329b210a70d2ab253041c4615266ea8c44aa9000a7d5dd1f5781ea66aba081472674cf53ca82902b81eb3726504e5587de5500f956a4a5825590255c471a6, 0x9709b548c449021d00c08e2ae4fa1c86a5eebe07390d1fc4c9cf90b45eaa55b93e00147c3d4cd080aed5e04e570ae6901f75740bcd329b210a70d2ab354aa6083a558e09463b1eea2724e8912027aaa55b9165548744e218, 0x4a28744e218814d8ce88b56aebdc0029f53caee8fabc5741028e4cf53aa803d4ce99b372652b809c6994d90853869552caa956a4a5825501f44e49c5995d3964f2798e005d46c764f52865251249310d42c6c4a73f27ea5f, 0x576af2902b81eb3726504e05e7dd564cba3947cd329b210a70d2ab3564a954c1078d91d8f72f7554aac9401e56e230a92a96c6a8c7a0d31ac0754caa42c634c0051f5781ea66840573480fbaba05ea6c8429c34aacd4c470, 0x27c34c3e89f8268e88833643a862051d1345035e72251a60003d4cd5741015dabca40ae07ad1f9b93294f9a65364214e1a5566a9483c93a2494d24cfc9fb165552ab2500790bb6d354f9d8c109060da19b0000f53355d040, 0xa7d4f2bba3eaf03d4cd08132e8e0f5573480fbaba09c0be6e4ab34ca6c8429c34aac8e3ab354b2a9494b052203e89c938b32ba72a5593c9e63b27a94329289249886a162247051b1b129cfc9fa97e5c2513dd2043a01b, 0x886a16362539f93f52fcb84db0d0f748103006cd329b20e4214e1a554aacc699dd0483ee342778721a9798e72544f95596460e51cabb361a60015cd203eeae90ea18814db8d1336000af15dd203ee7a13b9ee42e8420493e, 0x56a694a9ab2534abca908c03ea8d4c8c11acd8c0b80099aae87a84e05e7751ea2e826acc0051f576af0202ba99aa75504ca572ab03d4cb99f33a554ab5252c12a80fa2724e2ccae9cb2793cc7002ea363b27a94329289249, 0x3a694cff21a80834c002bb5781395d4cda401003d04d57336e67aac99c7de8f82f95403e89c938b32ba72c9ea2494e55a929609540ba798ed1c25227a51a924f74a18d93f221c349faa152fcb84da34d58ab627d1a0eeab3, 0x2a62321db2055e79c3f01f6caa646d0da000a7d4f51f0d69dc381c3378c80f70000813355d51f576af15ccdba407dcd3a9b20e6955290651e94e194414da9da5da714bf0ee171d31a6aad0021b808358002bc57736e901f7, 0x4ef4065dc699fc9aa57ab3000aea668f509c0bd3b1e746d058a98005794802007a53ca7c2704d57533665d1c57336e67aac99c0be8fa53882a0e22a7d51f1b83843256a694d3aa55644194c0d68d29dc359ee562ad8699c4, 0x1b40007a84d57747d5e07a5753369004095405e56a9101f44e49c5995d3964f27894344929c419572c12a4754fb29141c458dea3e375038c47c6190181b4900a9ab31a6ac4d329b210a70d28d65651a4f70d60013f21da71, 0x5e80015029d99aae83d1060c04e893af456600266aba1ea7c548a402a654c00500a025cc0004d576ae95e4dba4147e67cce572a803d2ac3ee94ce98d35626994d907210aad4c16443626e022992a880018c2e5fa5ecb9ba9, 0xae667aac99d36e8fabe03e2694cabe0014828fabb57810266aba0f41355c9f79974715a9a554a4194c1a753641d592b15e8af8a889c546a880eabe000a814eaba09b47d5dabc0801e9589a653641d541080c04e893af4, 0x5712aa5580fa2724e2cd1295c94e72c9e02f106194ad5227c52a2789611d650c6f8c49f43828f94940e3728388a358300da9f85ce7f42e4a32ed38c3b2a6ad4d29a754aa6c83107530acd56aaf57ca884609c56eaa88b00f, 0x956a465828f8f49663ca923e235a83a53a1034e194d59f85cd344fe8f0358004cd5752ae55291960965491f101f0b1298d38650ae7e1739fc3580045988d41d29817000a794fa9d5401028faba99aaf15d87a09aae427520, 0x9daa2277cf194308a79cf59ee36a31a588571b27d11649509a2226e50b3e65ba4e0013e9271160013355d29d5401e8832760d44c97c0da0012aa55a91960a480bcae9cb2793c46f9452846b27da06358004cd57403e55289, 0x8e69e950c721540015e04e558102901f757533417ccb99f3728e29d1eaae0d2ab234eadca92a3118a94f3b5a0fc248518cd7f0fc82090a154b045500053ea7a554ab95aa4a5813d0e803e72ce70360724f4e94f33ae524a3, 0x8f4a612c4638e09b4550008e8a853d4755300014fa9ea4013a6dd1f576af266aba080695529a753641c4d2b7118a886b24e95d166242529572b54944717141cff1d30272aa5813d5647203a00f1b509d2c0aa8c491525471, 0x8bc9e522c7051aa2a3c2568ed3553d13393521d368d60013967381b0393a676ceb0380026684009d36d5d51f576af0d3a9b20e2695b88c5446955280f9552ac6b4ad5252c1274ae8b311e245071551793ca458df18926250, 0x37ac85598005793355d040a40a7d4f2a0a3e94e11874524695591a74f49263649d4d3228361bd642ab4002538472ad494b001f1e146a8b8f327150a498f518534a98000a7d4f252a0f422554ab5252c09ea910e803e138da, 0x1aa0002052053ca7e8e4cb99c0be8fabb5581e8fbccd574af251ce595c04e554b05226955915254a418d380f956ace4486b6421f8a4b5a61c780ce97431ebe1d68fe3bf198c78005793355d040a40a795051f34aac8d386c, 0x4f91c46a8003eea7d4f5209953707aab809d334204ce55933d5ccdb57547d5e2bb4a72ad494b04b108ce99a753641c0fa99134a88d2aa59544f40f2b75647203a152546a61452ad93893d45c9d8d84ec6a98f4ee4d066339, 0x50b3e65b8d50012aa55a92960a4407cef0392ba23c481aa3540004e99cab267cdb573482654dc1eaae28fabb57810266abaa0f2ad494b034aa94831a753641d55aaa03c07d4c8aa134adc462a201f2a9290b81ac9606aa79, 0x9d339564cf57210266cdb57547d5dabc53ca7cd3a9b20e6955290655607d4c89a5540795b88c54403e554ab5241d25829127a3562cc2295c36a7281c93d3c53ccf38c729251cf54b0a227bc2b9431b27d24a22d0d62226e, 0x95d2c27281c4b527a77cf185a9e2114f31a728a50cf58589f4384f79491ba309c431f3f430cfb63d10619147504a0d3bb088a6624cec572d2751d48aa00115a1ea6e33a00215a4822d1163c2819f263c005209953707aab8, 0x578ae6901f73a88020218900127a554ab5249ea584a34f2354000405774815ccdb99eae07acdc99413a66a9e53f32e6751f558ae95e1f734ea6c839a554a4195900f9552ad55aaa03e0794cab72a42a86acad02ea44f8ce0, 0x2e2ea5568009f50b62a44185697d4c00009aaea66cdb8b32ba72c9e01f088b1ab19552ae56a913e29e2584a232686d3eca4a06a0622a488830ca15a822e67b8c4cfc85b3f8c4800576af0fb996312674e9971752624002ba, 0x8c696104c2b8d90227d1163be92a3d4358893e537189000aea66a9e53ea755007a8b32ba72c9e01f088834aa956356569895227c53c4b094464d3e8709484e94c2ad4910d93b06a264bd8c4800576af0fb996882a0a299d3, 0x95d119494b04b108e2dc473fe74a554718d89153ca8d5171d24e2094930064e9df4d31852700099aa794fcdb573480fbaba57803e554ab8b308a574e503927a78cf39eb3dcc4ca14f07b543cad49d291490744312c09e8da, 0x3d28493b3db804524afba666c00267cce572ab0af15f96057c004cd57694cea9d6857356843360010ba15a4a4991bd7a00049e9424dabe0012ad494b001f2a946a8a8f0ab4004cd9b6ae6901f7574af283a5395603e7781c, 0x8f036927a4a93a358004cd08136d5cd203eeaf15d29e53f47d29c233fe69552caa9604f548ab234e03d5f49d5e8826009df336cda330da9121acde3211b4000fbd20574af15c84099733929c0184603e554ab4ef22244b36, 0x5443680007aa401015e2bb57347e6d84d3ef32e8e29e53eaea66a9a01f2ad5aaaf34a69d52ab253641c5509c136a64b1996562a8c0eaa231341e77a530392b809c468b6a483a1c73a435a584474b05c52727a4f8ab64e28b, 0x210a6d4b9a6114ad9519521540014fa9e57347d5dabc9b61e8269f75753369004099747255a9288f2aa58291890ab62cd0793893e4ea4a01ea2e3c4703a604c3a09c136a5d4c90721058ccb171538ac5519a556471c0e8da, 0x2be809a2bdb2b61b0002ac99aae8205203eea794fd1f34aac8a92a3567224358cb5bead0004cd0801e95d51f576af15653253869d4d90734aa95512a41e8748000da154368002ac3ee134272bb57947d5d5200f42a94e2b4, 0x15c36a9929c34ea6c839a5564a9407cab55b27145c788b341d29a9288e93e4eaf49552c148c484951c2119d344e04c3a2aa03caad5b9fe2a4230dc1c85467484d0d85689dc9a4888c1224f4a760d86f974902227039fc8a3, 0x4ec848002b809a9dcc223778257c0029f53d3355d52009c1355c84034aaca55a929601d0078891b0ad8e42b44ef22244a124ec6f9ed913000a7c3d51f5774815c4ca09c7de6daba578a79504cd1eb3728e040572ab14d0d6, 0x53ca7e8faad8e116683a538472ad494473a72aa582918901d14d0d615c03d3d49c49ea2e4ec78494bd06d532538694d3ab20d82704d9ff4127494cc013be66c89aa32a46355b2b738e8f8afc664241acde3210d600244489, 0x90f2693686b0003d54fa9e0f4aea8fabc57716683d084a72ad494479601d14d0d615d08d56c700d71b1270aa0d94c924a9c93a69d34a9b915184839335573555086b0003d55d87a99a1026dab9a40af15d1f7558134272b8, 0x1f2aa55a929601ad3cc5e8b2a46242524f91c52c4270d49d809874534358575325393843f14961e640c92a45463806c2df0d80014fa9e8b341e844aa956a4a582918901d00786b4ac9626ac638ed1c099a7a51aa2a35a45, 0x9b61e826abb997338fb80f9552ad494b00d69e62f4595231212927c8e29621386a0e941e842569aa4cd29c473a604d4d06c15426d4ba9921058ccb171538ac67099c292e9c098001eaa7d4f2a053b47265cce0f4ab0fbd1f, 0x30700d521fe03aac46d000578aee66aba0801e9565203ef32e8e4db09aa8e9929c34aac8f4291534c3dd39902aaa920181d420ac46d000578aee6dd1f3ee7a1299d315426d4c9962e2619d386c000a7d4f2a053b47d5d2bc, 0x80604c002a053aaed5e2baa3e1e95caac9b7480fbd3253869d4d9e80d49d9299d3522368c90f661eaa8ad9ff806368002a053aaf15d87a99aae8202b9559480fbcdb99747026d32538695591e80d49d9299d3534a8c6d15b, 0x5753347a84e05e79d3b23682a1ac000f553ea783d2ba578aee8fcdba407de554ab5252c1488745343585700f8b311e245073a694929d080d69e53e45e8e29592c4d584e4cc099e80d94c94e1a753641c6d299136aacff210, 0x3243d841b0f670614550001ea1e95d51f576af0274db15d4c94e1a753641c4d8b0556adc4d08c3a426c002b9a3eaee6d87a09a7de66aba579480200aa13826d4ba9920e420b1996538ac5542a334a69d59189112a8836000, 0x994ae14f53253869552a794b11c231a653daa45188a321abe09b8aa27d1a0efc1313e42c222c315400266840a4147d5dabc09b36d5cccba38ae8fb87a5594c94e1a753641cd2ab2534ac55589c430874e93ff03a68951bd1, 0x4bea152c47051b2e03a29a1b4ac55589c430749fe81d2b2a8d879921b40026dccf579480fb84e05eae95dab89b947132ce042e4f9fec68124828efc0a826744f809f456d560709d1b4002668400f536d5d2bc09c0be8e4dc, 0x34a69d52a9b20e26d4c8aa1b47a07fc685f077c9bc1313e42c2222f5eeb0d792b75561f849039118dbdb18830300014fa9e99a102902baa3eaed5e04d57336e65d1c99f338fb87a5594c94e1a753641cd2ab25250d525443, 0x99a1028fabb0f4ae95e4dc994a795c04e99733e8e29f05e03c09cae0393be728d59432aa55a929612793cca452235a111ed47a1ae1aa4a85b3ea15c434bea152c47051b2e132c634cf1e4354a303006e700745342ba9929c, 0xd41ac360aa0000bc274170d800266aba3e81ac000f54861a8000f548006c004cd5747c40c0000f4aea668f51aca6807caa956a4a582910272ba7281c93c35677a7994308a521ed47a1ae1aa4a0d90d00c013000a814e8f5, 0x11a002674cf2ae0700000f02605c004cf40204c0052701e03c0000f9552ac6b01395a05d488180372ba584e503927a77cf14f108a79ca294254e7aa7d8c53de5225a85b1b94728f31f3f67dc41504a0e5c8aa9f32d807800, 0x26c002a539426e002a53972660006b0ff2260029b0da1fe0015e0ff1b4000570d5738358004ca9b84346a800995338738ae00141e840419aab241288e000a7d5d82504a0014e8f5082104004ce99f4727015711c55046b3e, 0x21e43c00536202404002bc202404005362324640029f5760a014000a4d382884dd54c7e924cd19272466ad4c90a996a6d14a9d546a90170382349f4a3944a1c9f0009a3354472562264cc9b93627c0000793626c00265136, 0x132a6e109212000870d592255c0015521c438000f521c4380054f2a85540004054a5500000f2a4ca45cb252a6d1ca90009953387295300003c7691f692c945c9520014705c8b90013288f91f00132a670ed1da002654dc, 0x9b82a45480099d32ca3947001338b9172000d1c0e10a8b341e840414a6b2a2dcd34a4cfe2e8289aa394128612bf37a6ed232c6000fbd2080257c0029f53c1843080099d32964abf1ca3940015521242a2c90a0003d48510a, 0x34a001560f41e80015d99732e0028fb183440014fa9e0e81d0002b91382700051c99621042000a5523cc6a911b696e4598f04e36c0029d99a09c1380005ed88c7800a4f130c487531a0015029e0ea1d40007a6066240051c, 0x8870d1389a70014d92c9d184ae846d1d3000af15d9f23a2000d3a9234e00007d36a6f4aa9ad4a2aa94e174239a421221c344e23689a455a7cc9d3a09ca5b0d4c7d344b723c3a0d8344a88cb8f49be6955253034e002664da, 0xb60029b155a4eb2929b4934ecfc6d0fe051354128618470ba680db0b4624e9a598d5198300db000a814e8600c00024649052274c0029f0b4168004cd1fc3f80000f59494da48a99a535e11c2e9a135a6a8251b669e209d3, 0x3da110314fd84f3401bc32878f302ca5737c68a6c99734e0014f0590b20015029e0c41880029e570110220008470ba6842786c96cc69ed0014da93a531b40a26a86184734213c3687e16e6ed239bc6261725b34e0015005b, 0x1fc0a21dc22a97348120604a70e6684698d41855095fa47378d380053b3341202400003da39472a6070b910aa0f42020a535943946dcd34a4cfcd38289aa0943095f1b600007d38a6ab2a83a53a10d24421a767f34e694fc, 0x12e00007d38a6ad245488434ecfdd09be3313e8f902204868a169d734e0015e1d73ae000f88440c4fecf80373e400215c233a8182681f03e20001784e8247c00029d1ea10cea000574660cc000578ae8ea1be0014d8aa8da, 0xa46860004db43e85c004db43c848004c4990a550080099c5d4ba8000f4bc4ff80053a1983300004a092161fe00149cfa1f2044090c4c2c0307ce6944b3e40015e2ba3e67cc000250c30ae119d40c1340f81f400147267897, 0x6922a44b88467ee84f92533fc5dcea0607f67c01b9770010b21117705616a25177000a766682b05600007955a6f4e2955272e46240c4400cc4b980ac23fe5d444218402f48bb8ad43a5dc0004d55e8740029540332509217, 0x4ecfdd08218593527e1be34e06224c4a4ac7c80044c89a958d380053eaec10821000a795c04208400007955a4ed1c0e1721ca69cbb8fe0510c61154b0b0181299898729526842e8d2184bb80053a1602c00001e5c80e1a7, 0x4630e4bccd084f1aa348313bc994af977000af15d9de3bc001502b90620c4002ac2f25e4004cc9b4d291880001ed2454d09a1487a6b02886508d9fba14ad352254fc0306fa26a1f0010ea84d0da168780000f6922a615c22, 0x5494e80f8afa6837c002b815e2bc004ce55933e6dab903e07c0052a2a0550832aea5f4768f0f4a573669d089a78a8a9f09c43e00266aba20c418001f76ac7c80000fa6c5546db470385c8851770847c90f82167e3687f028, 0x48618532a4e4811aa969bda7d4ea9e24300147d6da4e0014d69c23d04a778eea408c30baa324a8c490c0051f638900004cd574774ee8003e457c6f8316508f40052a13837e95ab0a5837c0052a13948c6f88b9b287e86089, 0x516a4418c3688a9c9470003ef4820228b00109a1aa5444a0029ac6a8c292636c604d078127c7e4faf412020c048751fe22597f2f1499e000137112a25000ae50620c0014b8de9bc9b29f4002bb3c07800052aa5d4de9ad36, 0xa5c8954cbc50568a69d3f2a5295d4d29c0014e293d35a5c10a1cc3187751912a97532f14158734534ea949bd5352412ba970007ddd4a9a000a814e8730e60003d30f5320021cc31030951474684ae9f4e9a9700112620c32, 0x4a8a392b9d37e54f29f54144b1893c24a90c74c00535a6d4dde810a538a952baaa7e41ce9e490a7d5054e000a3ec85550002ab4da9ad2aa711329236851640951d3ca74230d932854a002903895460026690220400293d35, 0x85d1352a23d000b299fa433c000007955a6d4d695538594109a48a912e211a390a042cfc6d0fe4630ee1c8f42f290cf01d347a776175246d0a5e9e53a1186c9941d3001481c1a970014d69b5378630ec1084252ef414e018, 0x1e5569752aa714268521e594d2454897108d1d18c318723d0bca77876780df00344a0c521d464fa6f1d0cd93aa230c79e0001334ea9d50014da9ba257a090e9e53e52f50532c6a4860029abf247a901f61d448600132a59, 0x3a2959552ad8470b93eaaf4c863d58000a554ce8ed2213837e9f5281ecabc0051f61cab40029f5760b016000576758eb0002ab4de95018204755129a77169da1709c4c863d52800a7090ccc0316d0a700002137c00921800, 0x2a651da48a91b65dd650423a70ae110fe67ee8410a9c85869c0c4498949586d80001e555650426922a44b88421474e84d0a43c7807f33f742a7001ab00629dd52c328471292b1d30014d684d0a43c00c18aa5893128eb02c, 0x1e0580a7372564002674cb29c538004ce99e580b0000995338780f000133a6795e2bc00007aa5560002674cb29aa940000f2e47800000f1da74c0051c9b827cbb800a3932c3e87d00003c5c96300003caa90a68e58cb901c, 0x37c00c18ab74ad1096db2d17c4b9958be00141e214524bcb6c0000f2bc3b457441864a8d2f12f8ac8055bab700003c76aa52bc5c9592b468ead85cab700003da5b2b1daad8000c4178d1d5a000a382f05e000a3831062000, 0x5ee0003d2ec5d8002668fb1f60000795515c3f99f8b96923b46ac2b17cb2960d215e31243a44a9a50b625a5717c000158480e6add7880005e13a0b2b7000a747a84809000007d4a2ab0ac570fe67e2e5a48ed0430b26a4fc, 0x5e31003312e5847fc5f8be0001e97e9a700003caad37a542b8bb8d5172d24b90fe73ecfea907d17c3ec121dd5ee0854e42f0070ba1330306269d3b1d5708a444e30e17c00017b6561c00224c4a4acc0c00537a70b8576198, 0x510eea5a539a50e66848f9201d069afd9be37c44aa2630000fbb5c5fa0002402b5e2ff81baf7000ab0c81900005547a29c00003e93955a6f4a8570d51b62e5a49721da5dc850fe67ee7c5f4fa4a6108df1fe594b04d3d21, 0x2f062325694002931456d2ce0004ce996514a28009953708911200003c76aa52bcdc19b800558608c100099d33cacb36000a814e8776420021b4274aac700000f2ab4da9754a6930c5189901e857876aca5820ad7b8da, 0x224cd85754466ed28709097682b119b4b6b8d28004dc4668cc0051c9b82b056000995338708e100003e7011f224cd85754466ece1a534b172d7192b626940028e4dc146d880000f10825dab35c00133e65cce2b2525e8356, 0x3c54849696b1c6238300003d9bca00f6275e4b69466d8870bb415212563b65000a795c0490920000788412edc1b180001ecd85754466e449a54a00f6275e4b69466385da34a0014726e09d13a0028e4cb0f61ec0000f, 0x40913e183814ae3f0af81d000af07e0fc00133d022040014726581d03a002659ba3740002038670c0019b0aea88609b28e1670e0c0033615d511a53636cacddc1b89768425a5b29188d940033615d5119b8ac466d2dae389, 0x24648c004ca9b84508a00099e83506800a3933c493890014aa2c9451c349a18c226390e622a728a4a566325d88338248b866d2418dd2aea594be95d1d37b47a6cd3a03a6f29e0af8754fa9a021138a887a14134aa91b5971, 0x13aea40051c9962184300001f0c61131c8731153945252b31a2cce09234987094503ae2506b943686e9ba12372e47dc4097026ca5e409d03a002654dc216e5c004cb3686d0004e06d645091bcb13ac943ed526d0e50004ca, 0x2a05529590655d4bccc51d7547648238c03d4e845b57172d25948ed75200017b576ae002654dc1eaae00f01e001481c638c00133482104001334ec9d90007ddd53aa00003e70394368219ba12372e47dc415e12e04da5bc8, 0x3e18c22639166704919401ec4eb866d241aa29ba55ce5296204a56e04de92372e47dbbbce366e18004cb3666cc0004e7c4f38004599c1245c4a0d2a52803dba97286e9d480001f24506b898a54a22cce0844ea43da31, 0x116f6da48ed54aba4158746bb13810be20000bdaeb5d00003c548b968e5c9d93b4466f6c0000fa8ae25b10c466eec9a58a975200007c398b338248ba970c54aa2b62188cdda588412e2a5e8b8600132e67d1c0fc249e83d1, 0x8831494acc67071552ed2803ae1884be29401edfe401a8ae25b13c970c001ffad10561203a39d89c0860080001e3b55295e58ef28243ff00003c42097152f29fe00001f2462cc31844c7222cd0707381d4a312a14ad0f9bd, 0x7c010dcb81c6d027c0051c9b8a747acce99410c8589f802b34738430013728e0f553a27c21ac38020000794d75ef80a394d00137265cce454ec9f194d29a002a2b89792f88004ca25a4b4004918b30c61131c88b0e668272, 0x9c1244a6d454625410fd2b37b0100000f1ab3825007b13aff1f109f37483c70c032e410dd789f000b45d90488060006abe225adad020e783010dcb9476d083c002b941e39c000d59401ec4ebe225b381e4a0d29a385b59b4, 0x224caded80001f2462cc31845341c189f25a3567020f28af6c6240415244824ac841e00007bb254a579e8c0400003dedc032e410dd7bdb0012462cc318453404f8d59c1012930e17c483cda1ba7c010dcb81c6d083c00459, 0x48ea966d2603854ca3b681160029380f6ba060159d52a0d5c768bc656c480007a6245400000f8a54a22cce0845244a2c084625410f954a5622c832ae330ea8ecb571722f15b08b00003c623db56c2104bbd1810000078a9, 0x6ae1f6a9177178b2076ad1a8ae25b13cc6240000788412e2a45cbd26ae8cc123d159a83c0000f8630898e43988a9ca292958aa90e48c599a1106633834bac86940df9c0e186a92d13e83c8488b6242104b8a9172f45ab9d9, 0xa7e079890002ab4d80f01e0014a84e09f0014ba9488b0014a06fc398b338211431922c7222cd04e514a20a956429762acc670690c459751e0538b03129401ec4e89f7960751623375e074004dc4588b00000f41ed74159d5, 0x3eee95d2800a554e2a552e37904e9488ca50a8844c130014d69d3f348304c002b84829040004e7e6fcc00538a6b348df50944b42aa323d4811a83041200152e478213a2a4945c0e00003c7695e6d4e180001d65c22c4fd3b, 0x2bca958e490062e1a0702882505cea8182bf11a09a579b31aa0b06082400007d36a714d552b862bc3b551c4ca786ca9d4460012418e28b8273660b0240c057e3525782e00297538a6b4a4d9225a8e9012bba585c7760b000, 0x20e42155830000af15d1e93d20015752c2a8cfc624465f43c0823412a80003d2fa5f4000078ed204e9a230008831492ea5885705c0029f0610580052e87352d3bc4e03a1d1495299b3430de1c755504c0000f8770e611431, 0x30a4200004d786614002b846e590002ac30a5500000f0051494acc66431062cd26a441d60bc274df24618c3b872a46683832a87a46d03020e3b4840000f4be0838000f4a7d5caac09b47d5daba578bf9878302c8ac4d329b, 0x6c4d5c46bcc2eea6c0051f5be9040052e0eb476912aea7d4f29d1c85668dc004399a1166504458269ca0b108a466980052aa5c0c696d34a66af62944152b15521cde2110da27a6f5250ee1c81d4ef4a4cb1912a94e8b2241, 0x6922204c88910825c54bd2a502b4cb21d13200017b5f5360015d1e63cc0029ad2aa7108a18a555221d61dc399a12462cd269408dc4e52d9bd0d401d41042a6ea2545a8ccfd1b800a6a03e934a09c0aa952884366d01209d5]
private def sub_c_0_1 : List Nat := [0x5f9b29f6001338bf17e000ae8d21a4000af15d1f615a0029552ea945562cca0a4d246a3d414ea272684311322b8aa528112a889eb6358e26400155a954e29700fa5549e96d341390c62cd26940cfd189e61e86414daa2, 0x320ea9a4976172d1c5c800576790f2000a554e0aac22862955488759a12462cd269413820b0219bf48c4e4de8890d53ad41a8e265b10c9536798569a49927d9ce446212ac4ba8f02c0cad07899000d8a0412d66ed8da5ab1, 0x3d2368183371b400218a918b349a5033f4627a4c80302ec0029bd36a6b4aa9c52ea9403e1dc399a108a18c918b349a504e00ea8dd4909900752e212439bc9c29f452a784fe9d529118720ded285d22b89aaa2196cfd189e4, 0x302ea91b8ad1b4002114314aaa4648c59a4d28270176712d8aa28da562070a3adf798754bbb571b40000797203854ca3ba615d511b62df00149e953a43b2090eea9b41e31064a37562002634c752c8dc0007a60e83c00536, 0x14b8de976000368e9d3b43f4f69453f546646a05342100000795e1b40021c83188a265394411720021ccd034c2e53bc3a132369392718b02640052a8729de1d416a474b69a09c0421d648c59a4d282291088b0368c21f6, 0x1b4ac0e990a70c42045976314075e61b244b5069f9bd4a90b95892803a0029b1282500029bb845620029bb8b37a0029c1b23640023088b1185da941a637a38111d34772628c5000a6afb0de800a94a88d3000a714a84608c, 0x320a72112b0214354570ff8770485cb8603a628bb1bd364f302422543b5069ed3f03a0029abf243a0029c2b337a0026cd3b43f4f69453f21054514a25a93505e618a00149d0e9510014b8a89080010ec214398626414e422, 0x7995245f00015c3546d963692781581d32ef5483e90a17c8c618c225386418c042872c480e83167ee7dc3021314754cc0243bb52e17ab19ac9dcef09f37ac393e81d0014d5201bd0005547d9980014e0cc18a00010a1cc31, 0x5827d872df0014d89a134000b2a462b10513599fab39a4b7c004fa84b0ca11a57566002464d59161692c9a78cd1a9322b100141e842f71fe0a26a8be92123c2d2598cd1a93231c34e9485f000a4e69cd38000513401b809, 0x1ff23158a599a709545d2417c001655074a70ca6833f73f34cd3c4c3ba96e2f46384e9196f80059541d29d086923685f2df9a10ca118749160a19fcd39a535c5f00059541d29d0886c9496f8ff67f34a6bc239ac4d245d3f, 0xc1d38ad91782fc6ecc717e002950bf17e0028fad95b20014f06760e002955315f80029aaf85f00028fb155f00028fafc5be0015e2ba3be77c001551fcac4002caa0e94e843491b42f83a8738653426b4d5916168162df, 0x4932168781d001396734e817c000850d515c36cb187daa45dda49d33c007683d0808294d652c117cac690b3f73f34e694d78470ba6b1df9ab094129345bebe29faaf32f5026fcd903e22ca8d285f87485fc410ea1d24781d, 0x23e47c00152652cdaa2363624000a915703a2fcf03475be5dd8780015c55dd781d5be00007b497642a45f80015c0767000e02138a724590222fa75d0792742020ced4a6b2a77c288b744e85a659a70a59f8ff5620a230d0e, 0x578ae8f79ef0014dea52ab708002674cb298d940000f37e6fc004cb37e6fc0051c996205af80023240487b127fa4040030f6c4c480030f15d5119b31263047cb1b2561e0018ab290fb5488fb6c63000194b2523ec540000f, 0x588fb00007daa45dde62c4000b116715347c002a901c59c7bc004913dea1ce2b8b8bd4ec38d1347c185fe957624429e1ac471d548e28002a6e5ccc39b7860015c23e47c0015029e0e21c4001f7a41025c5800a70714e2800, 0x85e0027d4fb8520003e947824cfa09800a7066e0900057466ccd80053e19032000922186a69ef47d545f62c421455de1b6c8120015029d0de1bc0049190917838d130c3534f7a3e7d8b1085157786db1f900061ec49c4d45, 0x2aa46c8d800a4ec41880000f4c4188000a6ebe57c8000f4be57c800a9ef75ee800080f75ee80057282504800875486684399b1346498374ca77e89cd5aa311c46c480000dc1454288e00129c29a2135217c3a00144a16513, 0x9bae115349338afc837a4681344e36c7549e19209c48aa31e80ba097bb1f93ca6d88abe5882752364f0be8ee8ab2cd87b126e0e9cca92d810190002ac32a654001f774ee9c004ca99c3b8770005585f4be8002aa4f09e000, 0xc43b827847236714f7b971dc002a53923de00026c1e38a002a901c59246c0029d1ea11c2380053a13c278003de8faa887d1dc00290cd09250e68824993ed94dfb5f06f2469245b9c1496934238653621e54827c0a0fd101, 0x507e924c9f2033755335f37ed94320ee0c3534f7b3762005c8dbdd6e0105c93f273a19000155204fc80000f224e4800491aa2c41880006d88f9e1b12214c400036c798e5d1f0002ae3596210a082394f780092744e39476, 0x9107a0002bc5767a09f000a4334249439a209264fc239b10ca48837a4b490fd45b87949aa413e0501908086400138080b6f2ae359e78ee2020026e2201dc0001bd2192334249439a214922dce0a4b49a11c329b10f2a413e, 0x53c1c03800087534290c399b00dea10649a311e6aa658c27a61e485440915100009a00de90c9287308e49d109a33612486488f50a6aa65a9c880f4a4a8781900043aa433421ccd89a324c1bc47a85356a71e8440000f493e, 0xa542d85b00083d1224c8ba82042820abf70a4824e0002aa4809000005e13a0841000003c4bc9900003c54c4800027daec1e00027c4653fa760784f800a706d8db000a594ae978614caa20db1c363c6d80051f63cc780029f, 0x14d58f31e000a440c25244e06e084ab0003d513a270010ea1cd424cb184f4c3c4a43fc30c3248b2122f07036d3655308ba512705b0b51714d16e01f1812aa4e00013e74a55000a3eb716e000a542e05c000a542d45a800, 0x90f1883825436d2026caa61174a25595103f4d2a00b81c14fe0f4af9611205d1c48211dc85041252afcdb000a5c710e200013e69a580009581f656c126af2bc0009f6aed5c0054d36f36656800a5c6dcdb8004ca1858f4ac, 0x891264423d044000007884108002934e054d0ea92cd1923355328614ad53630c8b3d27bd9bb10aa405c0e08d266239c93f273a7bc0043aa433421ccd89a30c83203788f50a6aa650c295a30c8b3d30f247252030a451049c, 0x5e00003d2f05e000290c9106f2cc4bcb621410589220224bdd60b565ee000aac466ac00007d4415cd59b81122240006b3376e0e75c94b600003caf09768025c002b0108d0259800214105f63121ca8802cacb58274e4e000, 0x17ca2946cbc9d53b675af7000159659d366eb044011d6b32c26d4e30014b844cda0007ddacb590005548e91d0014aa9c0801000015029d0ac158004a09c13104695328edb26600067ce6cbbcc400042820af088c0029baf0, 0x826678002bb33c67800155200400004cd200400004cf3f07e0004778e095cefa6d9191bd3a28094d1180043a8b749a574e09a10f290c39a4b3621949106ebdc158187e51113ac461ad331b19d59c73be2f4454b09e652470, 0x4b098222b8b0010ea1cd259234986b3639c6cdd65ccc9270c93ac454b067a899dd4cb186374774d89f237c8450e6780043a86496248d261ad33270439a4b17827c4650e9f2509f8716401b799e6be6fdb2b7081205e3ad51, 0x8127622337088a05c348fba9a6d672ce64be1a4005356473980051f646c8c005130113940052e36a6d40054f2ab541b60fb1f6001500690d20029c21c342dc2230005728710e000574760ec000a7068604800574684d0800, 0x22e45c00527616c2c0007a616c2c005375eabd40007a5eabd4002a00ca194005361f93a0004418aa6783aa7588b39c0043684e960cf000a432461d45ba4d3421ccd81ac0ddb1ccc5ef3821e5259270ca7199e8ab111c59f3, 0x385c4d456713a4004d08750c82c8758b749a7043ca430e692c9306e7ce049d86e005c7d87d28f53564d1306317a73c457173967425f94ca06524703f09b432b8e5eac2c8b8ef6503bc0009f650ca0002ac1de3bc004ca, 0xa22b119f2c9045460001470388fa888009c143a85544a4c54a878009c14298c5262b654a870009c0c559487daa447db438128a56ca950a000ab15c95b2b6002934e9a03424004e062b5483eb2923e74dc0b6866c515a4d01, 0xa3caa0810ef9183bc00040550aa0005361de40c002bc2063bc00037a432461d45ba4d3421ccd81accde662f79c10f292c326c61a43a8ef8889d622856a1f4608eb62960d666d06900138284d0f680b2dc4b62a8b46287800, 0x66e1a5c91031deede04bdd02e8707dd4da2717a08ca448ca1e22ca14eb43e2a86900091a22a83a1e0027011f3f04d9c741100116e934442049d53a4a994c6343586a062aa1db80005e13a08aa800149ddb90200137e8651d, 0x708840004db4227bc004db4206d80049792c9dc348000c948648cd006f0ea1cc32a21360db525a493762dc3c9c149aa41ef05127034cb312f2d83200054d4841bcd08750e6194d88b70f0f78285ef49a703849272446b4cc, 0x56e2cce05894459bb3e681044c1c228627568780055860cc180034ad31a41d582200130a738c2edc0029f0d01a0002f798abdc00201986a597b80040331d008001885f9a5a11000cd90821000056e4b06992f250db1ef, 0x1f23e40053623c47800491a882b908337a2108aa5c5a28a1ee17b6244084500af70d0ede64a954bb31941c700cb18c328009235110822015d44218c228b45143dd0f314894c10652fa9b58986500149d89b130001e989b13, 0xa520026e22a454002a28809294880030f67e5f5c780087494ea5cd68bf3ea49028a2108a48c5a28a1ee7021015d5119b86561e4288f17d78660aa9355626d61cec480ca002114313aac4c0052071e608005361f25f4002bc, 0x3eeeb1d60005708a1140003ef48203c070013ea9d4239a94f0004fa9f94e8004e0a614ca99800712d8aa2c04a234a5d7d3200055e7052b713516931457934c00052ba8b4ac0038915c55e0252975e51c0e3cca5600007a2a, 0x9c0d8aa2b89a668816210a085542a9800a8c394e9858583540002cb1ca162a30004a752e48d108b45143dce09f53581406571ed8a913895894cc2153e1ca42832800a210be9e45a9c0184ff42380e8a00e53b75822e9f000, 0x8b53827d553594c3d18b8f0ae1088f17d27d4feaa540aac58da49e03213120f313462002882cdaaa5e5abd560010bcff1de49d55400060aa9550000243a9036aa00005e13a06c0d000a814f0570ae00129d1086308a48c5a, 0x3520013bd108b52ba17a015ef5613846198ca5664a8450b2885f4ea9632d13449b97aa4e58800402bdd3826198d3254ad5800151057210787552ab36244143eab800586b943ed5600108a18b1caa600129d1086308aa5c91, 0x2e061ff11109044400392a52ba65ea3e7d405d1d91172c4440052072ce58002b8222444002b84768ec0000f3672f4004fa9f73522fa4747d01cef4128dc4593647b9680029ab206400028fb206400014f0500a0002971a9, 0x2fae5a2436373afc832800680b2c15b96000c49102c4aa08ec004914a74422d07b28a19518d444202b99bc3184552e7042f8753e82b842aa755cc517d44ac3d892204228057bcb192517ddb9a90a1325902e852a4fa5a444, 0xb45639d3ab20014e8f508a114001d3652e26a2b37aa000288512a240028842f43d3ea16bb79680021221e4cb0addb800223259188009232553b11100094e8845a28a1ee704fa92308a188654628405754466e4451d90a, 0x68e58cbbb495be36aa810a75e116acaca0581d2ae28b67efe6ae85709110137a343c6aa2af00099a78cf18001ea8d11a0004a615e1f55d00062aadd5c000086ad97d0ae006ad8002fb56a7d55b00008521d5a00090c01a43, 0x14427d001002002af1e069258e4cc4803854ea5d1085eac4f382764b0f6afaca214628309fe17e57dfcd5d0af5822026f46878d545610000ac0c299ac000293a9953200161acd2a757c004cd57479cf3800a970ce88231, 0xad200022827acf5a00056673959c004cf997338ac94979359800565a27456b28003bd45216d6500051c0e562ac80003ed52ac558c0054f7ab588000407aaf54004e04621eeaf1e0693122b0b3f314004be9522ae075d9561, 0xad15b000336a88da6b4000a9745a8842f43d0ce894e0463586b1d64ad0d1d5882713ab35fe05aab3584004e0ac7591a1025acb5a2b40009c0d1d6689d08b5a2b517dad75a0002b070d5ac003b2a535a5d7d6a000070a3bc8, 0x10f68845a9c10bd0f5634626fab8c2d76eedc00253a2116a704fa2fa6fab456e5dd5c02bd71000b3568d6fae00021785a89513839d6f0014dd772ee0001e9772ee00051c0e1536d15b80054415ccdab33692135b4000ae, 0x75f5d4004db2c25840054b3cf0f518d108b5586b610a7f95b422d4415ccd99bce085e87ab1c330c216a15ac79f55c5c90b873b5ca9a5735ee8d0f1bb47f4604b14c9ae8001562b92c4588002c748240eb98002fc8cdda572, 0xa88cd99bd4bada116b610a7f879ddbce085e87ab2563ae8b0c8fb9758f44a890008660b2a59e787b45918d108b5449cdb9daca1205c440a688d0f1bfa73c584b15759934480009d0f7380ba8f029c580bf36b79638516233, 0x13b5d00051085e87a19c5a9c00b20103b02ea9ab1400335448002bb3346680029f0760ec00231a2116ab0d6c214ff2a5d6d08b5105733666f38217a1eac958cf3bb7a24cf9a056576e00217c333ad59400231a2116ab08ae, 0xa2116a5054466ccde66565680e7624576000ac46b5610012d28842f43d52e19a318b5382b0d6315d5119b56cadacdc850457f8edcbed1258ee488fd7458675a00017066f29531a076e0015d9a03400014f833066001ceb40, 0xacab35a2845890e86bd0004634422d4e076f282bcb0f76e0028845a9412d217a1ea970ccbed7667e79c13c3d59537818d3f87c47a15a56af1106194574e55e40042faee97a20d780010b219a56aee002a5cb42fa8c485561, 0x85e87a15b03af0fc900d7cafa000968c46575f0003627c55e80051085e87aa5c3346316a703b7a4c386bd563ad8ac413d5f0c216a15d59af6ff1db80013a1096057b0008c68842f43d52e7052628a386b756bad958da1025, 0x72f5f61d042450afd60d3b7e422e205287584b9c685e584b90620c6111319c6800a554e044088000a7c2f05e0008c5c4cb4a9744217a0133a310df2c28000c819b8d71a002a538d71a000aa92e25c00118b896c551510510, 0xadb5aea5ce9562e35d0b927135151057a13b5f17b92e6572d219842450b069d874a2422cdf52875d0f46326e98d448001f775ceb8005108b4edd18d26af4276a5ce9562d8ab6ce085e87ab2389a8a881624b48667581639f, 0x1886fabea11696d587832b6ac001c4b62a8a880e9d50af95f4005108b5382178e50b4b2d609d3a2400118bb7712d8aa2a20a210bd0f54b8b549a74d7aadb5ad5889d71ae85c957c40344a15d7871a00118bb76c54422d526, 0x4e8062999d66e6f908d806ac002704956c4e259c511588d019f57f3b12394c82cb000023457e04b5fc002f341e54ebf000a4e83d07800a6ebcd798000f4bcd79800462e25b15454412d28842f43d52e15b03af08062999d, 0x76e0028845a9c08c5dbb62a8ae34850e17c4536bb38d0008c5dbd456c54422d4e071ad5a984b471a0025a4bd7c6dd9c94b4000dd1f039796800118b896c5515105108b5381624b485e87aa5c3313b4482142b6ad5e1589e7, 0xb02001f1be097b61000049091126c18003a811215d820014422d4e0a22cde5010a1c2535102c471b0bc18d5a99943da01dab00f9208b134e022cbfbaab02000273e47c80021942333d600002bb3b476800389a8acde99211, 0x92e5684a5341280026d8941280026d95a2b40028845a1c242a7042f712d89f15304412819bbb7402bdec0cfa23c5f69fccc681378eb58589af88001d603112ac2800a2116a7051166f281102c41c242ac0ac959760ac1d84, 0x9f4478bed3f998d026f1d6b0b136c3800b0f252c45891003364b3c9a68298c315114c002950a614c002950cd19a00248c944ed6240049192f2513b5880001a6c31547934a052d87000ae0528a50015144027d92b6180015b, 0xd24453ba7d5c4c5cbe9110014d58bb1700147d8bb170010be1cc3284695a6a2db8854e92f1be8ab0f13758c000882c3d108b538288ca05883848542f99943c1286959362818d8b001602c4d8a000cde8845a9403848542f, 0x9c05344a0a6b176384a000b1d6224a0cd1d34d2c7000a6c3a4748000d3636c700015d63648c954ed634001541d54a06f8cb34d634002ac1d43a8002202154422d0e19c0536c3d8b2fb6300111106362c0006922334088800, 0x2a6e5e7439bb2400293b006000003d300600002950b0160002c8265b2200030a779ac6f2a69bdb20002971bc3780013bd00b1e002c58a50d34a0aa58b001246c449419a8da9a15130d62c000f546c8d8003e2a211687090a, 0x560369e55960014422d0e1b296566f200005650002b940080000510006c0018d950014422d4a01c242a7042f9f50a4becde9ff0d6133003bd6492d057988780a3ae5adf64d554b3b280014cc093e6aaac9800a6aaa955000, 0x5e6294eed28b3265917151b3c0007aa2e45c001e1d9b58700412d697376740014d79256ece0000fa5dea93c8b36000129d4b3366800569737664002b01b565acbbd90916600054f7b2f64000407b2f64001d3560ba6cb800, 0x43d684004599c1669e1d9b7f935acf49186367ed057a59a354f0403b3c001fe49186367ebd559586162d0000a9f67ecf800922cdaa23d7b3e000203d77ae0026b277b3d25ebd59d1acac6cf0009ad669e1a7d4ed6708759d, 0xb334a51857476abcec985ab3c001c6a77a211687090a85f0aecf17d00568a1a259894ed6d1d83533678004599c134215a544a35f8305a30010b928a5100118925c704d49463da51000135dabb50010b612da14ef6880042f, 0xb4a0028858c74f69000537556aac0052a55d4be8ed1e92d25d3b9b6928aac4aaab000f89c6894b1724422957a211687090a9c10bd3bd8f14a1a6942761173669dd91210078a8d3f1614d2ca3fcb3167a7d4292fb3fcef592, 0x2a207ccb384b493ead317d9bd61e663a689161481094000f8acf494b103369a0949228d8a881f708a99c693eb12aaec5845a2116870ce085f3ea1d17d8bf695238253bc66a373d4628459360578f709d04da6000e920001c, 0x59415e7d17d67e47a9fd4087442a17c5f48f40c284615bd409901deb28d7e661e793d292a0c314f30d96f000a3eb796f000a0e79229c560d6408005108b43848538d85ef8a488942af62ecf589b11251558cd27c8d99bd34, 0x9fe77aac4c42ea781f11026aa58c5e502b28001a5cc42eb4080039e6822b1f10009f447a9fcde2fb0ea14d108b52804a0e1214e367042f29acfcab93e0504096f58f9ff650ef5583cf310bac9173c8cd6f000a2116a500e1, 0xbdad35a0010f22aa6eb0e0028845a9402507090a71b0be7d429874478bed3fa8137a9a2deb2917d23d9e2b43a4c333799961e2439d76a7596f000a211687090a85f62057336999184ef59e0014422d0e121538217d8f, 0x37a1f6d3800a210be11cd4a750e6192565b71092f5879bd4fc0f53b1174a2c645a941380f3a764dccfecf4c6063699d51da05cd55660bcb4c0014fabb05c0b80051085e1862d4e02ea600bfac934aa90605a600027dad59e, 0xa200098b831b4e0016f5108b52804a0e1214e367042f87308e1958c4cac0e6a0614ad4ea212db4bd61e6f53f03d4ec45da6929586d3b3666f332c09da08aeaad4180890ed6c080066ed0015bf258f6a00014d67e1149f55f, 0x8b349a7042baa8f0ed5ba511a51db62b121cd55625ac0009d8aa5281be56d3ea778b3382681ddb54bcc7510e34cb126d24e9be77a0b42fb56002a05231354fe9ed3b1186989aa765e76a8004db134268004528a69c2d4800, 0x4ef166930319c1342ad5acb5b6aca381c2a6db0751a61c136ad74df85f0586f8000c2995275ae00060cd2c59a4c0c67034867d551e1dabb56000d2c599c01f4b1d525884399bb6c698d008f82b58f6b400031ab4550ada7d, 0x4a37c005108b4384854e0aad330ff5ad001442d5c2b9ac9de2d4a006237d8e43689312ad60df000a4a70dac0013843a4e10014e270ce10013593bd108b52827042f4ca184de87d95ab4e350dfb56000c1954a5037cada7d, 0x6355aaa5af000b79c6d814ef35ad397da216a62d4a0128384854e01be5359faca46878c18aa8b5709e1b4171be0012ec178569820b8004de9ca295ab00135a8845a940384854e085f6ae15bc31be842d6957562b11aaad3, 0x15c071668b40010aed7c2e3bb6c0003a52be072d78003bf048dedad00144217da8680cfa251d6b02001580da7fef656f0001294422d0e1214e36704a05bd6053bcd6b4e5f46fc91844f0ed7a1015d6b46f80078653565157, 0x1c30bc129deb5b556d10b4b6000211540a7f4f69d88b2fa2e08f5b021566e132763ce2d24b57a1ad59c22a3658654dcbbb116800293bb17620008559ba8148c4d53fa7b4ec461a64ef35a30c6a92e4645a1b72535e998d62, 0xb529651a4424e1106d8bb5768602d800072412563db1000e353b8df214ff04a510b3e841e48452aeb7a2d4e0b3638617d9dac9606d8599a52e5eba2c3b053e88f53fa815cc2d02b8956c00038d4ef4422d4e021437ecd894, 0xb24820c15b300136d0420800144217d3c71b508ad1e71710f0ad0008b33829a42b0c36b89f54236c56a6facda9a072b115a001440bed8c9f56c8000df214ff04a510b3e841e48452aeb7a2d0e171b0bd3bdb02fb3ead1434, 0x8754f08f45f48f6ce9fd40a6919eda186b6b1ba39a6bb6c05d04c027ad1de04a8786b235285b1936ed53d5b4001002965b60014e1ead2c0014b0cdbd57aa000ef2088016d400540a21186aaa088016d00053f27c79e30c67, 0xb65676b2581a7856a1d11e8bf4fd23d40a696ceda27646c544c3461aab648c7ac3b6a5680002506901eda800540ae41a03400027cc798f0014422d4e071a428708dfb3e841e4957b616c84a59b08b0becebfc5bd592c095a, 0xb6442a2d0e19c0568a69571beff2cd89471af5c22d64b60184ff11e8bf69523db3b6800217c599c1566af8610b50ae25058b60002cdd5fac8002a7bd77ae000850df7f94422d4e0b3625070b8d85f67d083c92ae1156f5b0, 0xa2116870ce02b4534ab8dfb36251c6c2fb654f2da5b608a0a01bc398450c64933f874479e1b1c8becc9240b2948cc48bdb400042a8845a1c3380ad14d2ae37dfe09485f662b25593fc16accc4aa520aeba5b600144217d3c, 0x13e9c6d1085f6893bc344b3109384411289f434d45a89358de45a1c242a700df2b4ac042349b61282cdbe6000135f315a00112024d591be0028845a1c2429c6ce012837ecdbfc2b4534abdb49ad6c2db4fa2fa2500010a, 0x72e8b20cbe52bc6cdd93681c25780009d0f7381e5a2c228ebdb58e1b6e0000789d0f7380da1ba7c0f24a6a2a72e8b1068e1834da009db600003c6a8aeb682fcb934775e5deda00001e354570c48082a5153af2e45d5a5db4, 0x563246188d50b05c968b8600003e702a52e4e19d78e12e40004a38d4fa1a6a25108b4384854e085f68aac3e62af6d25015e4540000789d0f7382db15e2e4070a9947790da1150e17645780000f13a1ee705b74088360c22a, 0x4fa1a6a2d449ad4422d0e121558611431638f9a50031594f98005108b43867022a2fa4284a38d4fa1a6b0c22787516a24d685ee19f33e6001246bd59f8631667059b7f9681668d53c100df30007f91667059b04a752b4b42, 0x7019acdb6e000bea7d0d3516a24d6a211687090a9c10be502caa8e0c613c368076d830c2b85247aca53f9bd650005108b5382afd7e2c696eacc35ab13788f53fb6c0003a873893560005544c95fa018004545f44a38d, 0x164cc48bc9e9481bc802dc6c077859000214ff1155b2a2116870ce085f5656f5640b51281584873af9800094a211687090a71b382179bc9ac9f553069a895151517d7cd652cdbfcac9676dbd593fd589fb85a97b4a4ad22a, 0x2a3500c35341640009f277a84cc80009445548ad95108b43848538d9c02c8abb9cad44f8142b13c05cac44220862c8005108b53808559b1288aa9142fa796c870b8d7cc0a19fb9c08b0e611492874479e1d9a8bf4fd99540, 0xa796c870ce0a88842c45899284fad359e87447818c5fa7e922a04de8c74d2da8e96c0b24a981c304608005108b538217963aa4d62039d6b0b135b0000a210bd1553cb642508538d16567ea2210b112509f3327f04791b53f, 0x1160c69436068e781a48bf890211ce95aac075a18c406ae78d1a39e5505e04a0005585e0bc000a210be9e45a9c058da49e0988094ef46160c07ca8afc95430211c5f48ed800051f60cc18002bb338670005108b52829142f, 0x440b101442f16410a11d8c872c0da02b13cefc8c10b20000ac0c1073040029b90720e001c6828a2116a50526129382892e2894ac6a3422164001c6d108b53821790a1c2251155b2a442ca5018267e4f8ce028a93365532ca, 0x34066750be0320028845a9414984a38d9c04fac430fa8ad88594b4a602c80038d27d6228845a9414984a4e061ee26a2b624402c8e9ab01b5541e82b18730c4210485822c80038d27d6228845a9414984a4e061ee26a2b62, 0x8dc9908b26c8f6cb4004db40e81c0002f09d03d15000a2116a934e029a2ba4881902a841102c4940250e9ab03c0069f18e8a254a418be06386d22037725c068001a56903a00054a65a068001551d0064000150332b80a800, 0x4202b962220922056c45899296380c8e9b4c6969a43aa8117dc2247134069a62f15960c51531c86d09cdf0e8522cb5b01472eaf9a03be08a6758ed529458e8c0d00086b111373e600112a26a916c00027d4fb9a8071038e8, 0x35669878ae712b129f0e50840c6d200311737a9dd3f03c068000b2a2116a50526128e367042fb116264a40f5893ec72861b6b08e2fc278c6922cd0000840c6c04fb0007bcdb38481e0005951085f4f22d4a0a4ce367014d, 0x1654422d4a0a4c2527001a96966987b895888819bdb71cb449712cb894bc42c521844068005108b52829342f0853ee11d8c8734853b50f607676b05b7000e99a00a9b3a000078a96b82a4000b2a210be9e45a9414984a4e0, 0x84f0eadabae631559b191f0340028845a9c0252934a0034c48abc9108ab8818d8a8756261b49446c545c6d8881ecdc5942fa7962c66d3403e659533849bcd81d737623edd0a399a758eb8001a038eeb9d7000a5c71ce3800, 0x654000aa93d27a0021d45fa2116a505269c0c3ec4c2f23e54d94963b340c5240e58c76d6cd00084eeb893a9c1d16680015524e49c0009f654eb8000b2a2116a50526128e367042f03455d89491b116264a04581eb8818d8a, 0x85e55c22ac0af60c613b2a75d6d4b1a9c586694a99276916e00038da2116a9301aa452804a4e061f252d343ab1103ec48b285f669929630fb54a038255c20c67db2ab6e0004fc369c0ca994b1553874c9e9a5699498a2d9b, 0x17901cef46e4d6458961fd4d8741b747b9816e4eea5b8f1111f31dc4c7101b3a8a3fa0004fb676ce00017b676ce0015d1dc3b80028e4cb10b6e4002bc3a0740004db3fa7f4005362584b00043aa2116a505269c0c3ec4c91, 0xa210bcef46e4d64589626c8f7300eea8a4b621639c7863cf9831c405b49e5afca45140014e8630c600265d1c58ab9c428850014a8ee99b55cad4830fda62c99450005743f47e800a210be9e1be87517d23c0f8b53803ed52, 0xb1103ec48159222ca17c3684f67ada9fd1ca7f4005b71282c80d52271b4422d4a0a4d38187d8892903ed35b885f4f21d45f48f6240ac910633ec2822a86d09cdf5b53faa2a0381c68e06474b2da68e12a03670010e84a38d, 0x246d9da38191d23a29a198a8101cc7b8465a06800163178cadb380071b4422d52603548a500949c0c3e4a5a687517ec440fb122ca17b673fa92231db51cab843e9fd000d9edbb8da2116a9301aa452804a4e061f252d343a, 0x9c054dc681a9ac9de505261296a6d3c2b330cf8df00385c0c52e0e53fa170ff80053a1702e000a6e7fcfe80097a6d1bb8b20014422d4a0a4c251c6ce085f4f05901aa44c3e48815b116264a40fb4d0ea2fa47b6e7f48f953, 0xb756e80027d14a32e5a1a62656e8001552644c80027684d0d53225b1d0a70c1b9f60055c18b6365d6e00009f65ccb8001539d16499f09db6e0028845a9c02508f923164e340d4d6b1e9de179bd0c27fe7fc29b4e0028845a, 0x79c9912d8e865ca72dc000922e340d27792e9d93ed108b5381cb95323f35ac7ca0a4c25217cfa8533fcef5b737d09adc5bb2aefed03a087096e00027792e9f648b9723f359713766c60c4214bd6316e9e75281176ec0009f, 0x14828843528117365f49084df2aa298c7144000273e97d20007a8a414800248b8d0349de4ba764fb4422d4e072e54c8fcd6b1f2829309485e7fe7d429b713fd081deb6ed1dcf9be14a55e1ac266014a1bb03108422c424bd, 0x8847fc0038d0352c68845a9402527011f246289b38a20014422d4e023f2829309424628987b12a8ae2462220656288005108b53809191f71a06a6b27794025217c9192e9f6d3a653ff6e158ae26ec0c421084968ca5958a5, 0x941380b1b8d0352c45e3673fe0c6d39d3b5356adc340b7600195ab67e4650d2b4cb7000156194328000e9c45660a709e9a569969c0009f660cc0005108b53804a4a071a06a58b673a62f03e96314549a17ac25c2b2c2f05a]
private def sub_c_0_2 : List Nat := [0x12c4785108b5282930310856a6ad5bd6836f8001552096f4005bc4fa1a58792d76f6ec0038d0352c68845a9c02f0bb87d2c628a50526128f6d5b1ffb7610ade27d0d2c3d894042fc7fc003747c055ede000a202522d526, 0x99e2604c000584b90435c00014422d4e0941498ff8941ca069c6c2fa24168425bfb7e0026b2e362c74d3eafe0d3512df800144e340d4b1a2116a50526129382179630fa5dc5e1ff1e0d2ce9dbbb7cb3160ae10bc16a211ff, 0x5727f0fe00096f2d48b5c60014d5fabf50005f4df2eeb8a0013b0c961d7100009f61cc380052a1923240052760970c0007a608c10002bc5767d4fa8008530ea7fc2900074d580da582f48245c20011224c8847a57040051c, 0x129382178e50c36fe254424e017ae01141e0b304c086b8370965d46ade120158738450adda3a36813ea14a283c87d6de9be89b70ee2426b8ac012d15725a842483f5952ff93ea6302f71933c703f8a1a419bf97af6943000, 0x9b26f4dbd90000069c6a77a2116a70094a4d28258bf592e9f6111ff1455187429c3072c1a394d18e55dedb74b7e6d2df800768f95585bf000780a3bb4b794a6a300061ec4a043f50007fdc681a96335ac7a77a2116a50526, 0x9c16fcba96029ccf8745c1ab410ae106961f6d1dbdbf000a725827d306d1ca68c72aef6dba3e597b708002860627fdc681a9629de8845a9414984a4e085efd64bdbf08556a15b57b216fc002654ef642c80009a0186c827d, 0xa21089430313fe289c681a9629de2d4a0a4c2527017567c3a2ad29c9f4109941beb8525d3ea76b7909a1acbd37096df45c2000139f43e80014e0dc1b8000c3d8917e80970800510844a18189ff144e340d4b18b528293094, 0x71a06a58a778b5282930949c16fd160ac7b7709faab692e2113ea76b8610aad42b6af6415b00071a06a58d108b53811642250c0c4ff8a29414984a3e3b7855d1a14764b1519f0e814a6f94e52884d0d59408b4b6fa2e1800, 0x50c0c68845aa4c25217c3689c9f52cdc2890211da3e33a655dbb5c2000069c6a860630d93ecb11e0450ff8a2a2116a50526129382e13b43a6781970e8539708004d64ef4a4245bb5552f6e1000a21088fac2f3b4a18189ff, 0x880ad8002863fe289c681a96363e8845a9414984a4e085e450785bd8a914821429b841cd48dc476971e245293496ee5e9479cccf92c9be6c0d8000538348690005272a171c005108b5380f01901d17100038d0352c478114, 0x8a410addc914ec894df33e28e5d6a35bc45951800312b692d2dd80050c0c4ff8a271a06a58d108b5282930949c0450785bd8a91022931c0849f6a333e37c8953b4916244b65a3600007d41751085e7680d38d4e0adadeb60, 0xb920025a3744692f4da0b27cae4ae480050c0c4ffb8d0352c68845a9414984a4e06389f6a35c8922fd6dd975084cfaad5c8000c713b26f44b1162c1be4aad5ee4000034e35430316389f4ff8a29634422d4a0a4c25270454, 0x8b5282930949c10bced1e43eaad9b05c888172434c2761ec48623894bb5151032bb4ead80051089510218a860627fc5138d0352c66b2778b5282930949c09f53b26f88b162d64490856eee49572645359458e4c8d56131be, 0xb940000d38d56d7213ea7050c0c658d108b5282930949c0c3c625bb08556a20b601329bee480050c0c5c681a9634422d4a0a4c2527006986d09d878c4a8b6ec215a9ab505db05c800027d4db60000069c6a7050c0c658d10, 0x941729b00ac18eaa25804226400c01441ab1378a053fb940000f53b280721749400014b8e41c8000a1818a6f88a9d80d38d4fa7fc514b1a2116a50526129382ad4fa0846fadd3e684d4a12d88b2a8ca0a6932468dd1f49b4, 0xadae42860627fc5138d0352c66b277a2116a50094b932453b26fb94c94972b126572d94330aaa2b1aadbfab49927d42637d7240009fa8148e9f89a26a69ae580050c0c55b5c8b9324537c45034e353ea7096335a8845a, 0xa8c9d8ffdc2b7e8b0565bc7b72f6e18a2000adae45108b53804a526940e340d4b14faa19385c98a410addc914ed0bec7c293bd10130d469f47fc514d60e6a46e24355326f8aa0fea516e8ff8002aa3f87f0006aac947f0fe, 0x848a80d00014544229a8606315d4ac5671a06a58a778b5282930949c09f537c91876c3d890c47136ecdf57d4416f9a05b83fe001430a271a06a58d8fa2116a5052612938217a7056d7213edc988114821429b7677930c91, 0x7af5ae70028a455b8ffb42626775a2c677f94e51453b0c80000d094a2116a7007daa558e03b683307fc0059fad89da4a0a2000251c6d108b5382934a00349dd4303114514e2ba958ac7fc34d5386d09e1fdc862505cdf1e3, 0x8470ca7ec939a33612bd139af35621c7f4a511c142738bb49500d26a8c35addccc3b6f88bf33fa66190002bc3b676c00522a88cfedd80021527187d22a8c00159c3456c00268037a4219211c644a61968845aa962500d0a2, 0x5892c08eb0f62b62074dc2000192c0252879362194e09235198791d961369ac8283d202adf8009c0e25b1546440b1298337a22b2d64859a8c0022dc478b94922edbe0011662da5288e002908379a1244324faa754f15b439, 0xb0616578ac93c1445d901934ad32df8000c960018c3294149a705109a33612943c9af37553384a814d2df84504f7084ad46440b12e190a73963a88ce3592166718001ca16565ac13a770c0052a12a2540033f6b28426d220, 0x11228845a9c10bd1015766ed8dce91f7e5128eb4c428e071b65c9000e76883b2b90116252fe0577200039d7640b022afeb900019f2c904b708002205896fd65ab01b47819bbd05934a4311f075e0900c8e8b7e00162220, 0x9c0782e14c45642f1f12cc3b40b629dcc000a766682d05a000e9ab01b4ac9590005f6ebc22dca001441cb340597128165c80014422d4e085f120b1dc23c1721085c9a88054babb47c42b16604b05d14c2580053a3d42584b, 0x1788c4b1c2fb98b11082ab06e9dac4b00b1e62a14dc83bc74cf02b2656e91a0dbd3c914ee7000a441a6c35cc0014422d4e085e428be84bb9074d580da3c1312e10252ef72ae6015ac37342580066d511b85cd00144217c5a, 0x7d80545e2312ef548b1c2fb9d73d085d0596d2c782c20d0b01588197f6694ef34c852bc6c7d89b9c000e9ab2652cac0c92e34ad3ae8000692b295906859973c005100cc1a22986800094e8845a9c01eca2cfa0ca12df6015, 0x94e7d5108b41eca286509738217bec02a8c45e5ce2ae1156058bb9973cf02b2b2ebed6605a0bd10ae7000a2116a7004b7d8b02e60151795483e963b90d2ee28f04ecd9d5591f6d973c00253a2116a7007b28b3e83284b, 0x55717edadd0ba200118a53a2116a7007b28b3e83284bb9c39617c3a2ae1156058bb9ebfab785a36312a9d82b0900791439da7f714f3a7612a1a62fdb5ba0254004278c6922e8000a5c6c4d8800b987819bdc25577153b5cf, 0x9773872dd1b9825617dc55636397f05a8940ac243a1b9000129d108b53803d9459f419425dce1cb71624220420bf9d956f4506c69ddc500012e88512597722255c50561cc241e74ecadee280046294e8842f87409e90cd6, 0x4208c529d103fd0bd588191d0180ea18f7f69dac483384d63dc220885373c000954a74422d4e00f65167d065097738729fe85f732e8dc8560368f05cfb84ac6c718a73ec0294a767a0aaee40000ca94e8845a9c01eca2cfa, 0xd34a51627d768881142cba775bcd8dcf00094e7d04ba2116a7031564a5496049923e84013cd670b66acd000b9025518a53a2116a7007b28b3e83284bb9c396179d31b4782e1347314842e7b25580e1413cd6b3574400347, 0x4514c2a85c559609e90af112a0028844a89d5bee22cb1b6002e70654a74422d1450f738118895b91746cd5cf4202fc6d89500094e8845a9c00543d9450cb73a7d04b1ca256e4231b347f958b5531573cba81cba30ea03bfb, 0x2fac3e99d3042344500af7b346947434c6388953b5c4000a70c197f961575a58c7b34002b0cc4a2344800544a8ad24d88008902a5d90db00019529d108b45143dce09f412ee70e512ac3d89389a8a8828944a47636cd8d3b, 0x34a3a1a621e3bac7258c674ed574001b108415d29d108b53827d30f17e5f4575cea23576cf58105157400521b917380015bb8b6a0c1c31b90000d2b37698d0015bf258f7140009508415c32a53a21168a287b9c13ea8918a, 0x9c10ea7d58f8bf6cd23d8100025421253a21168a287b9c1575580da3c044a99baf68e5deae80012a10929d108b45143dce01b66c6aeac4aba0004a8420ae19529d108b45143dce085f0e8d8dc4abb4ce98211a228057bd9a, 0x73d574005108b53818917d6c4114abb8f69279e2416373ad1eafd603fd101aba343c6ed154178b020027d253a2116a701450f75758917d23cd88ab895084196179d3560368f05cd988e3cef429b035e6af55e00094e8845a, 0x68e094b197775f6057bc408a62f0c11da6b75740017d3ceac413a343c6aa1cf26f2c509e1b3fab6d604000bfb035780009508415c32a53a21168a287b9c13eaae957624115b117dabd606a25c9b51716e74402ff6791a1e3, 0xabc2fcf034775e5deaf00046294e8845a9c10be7d15708a548beb3f3ce4fa4a497b1e9f6149deb25312ab1e0aded26c9c4873b5780009508415c32a53a21168a287b9c10be7d55d420e25c7b0f04eac4f397dabc74cf04c4, 0x5569da7d18a2fb0d6133b35f806e2034c4dea7222b284b76cc00253a210beaea318b41eca286512a15c21210abcaaec4d8f8527793ba76b99381d7cc4a52629d943584cecd582304b4876cd000a4eecdd98004a74422d4e0, 0x7700028842f3bd16a704c4b24780a3ae5adf64da039d8916cc00210aba8c40a89508419529d108b45143dce0b345d6d9b9c7c4790f1c53b34002ae8154a74422d4e0b34780a287b2ea25421210765121a58bc2a61942bd5e, 0xa82440029e0a8150001ad395714004bf980728e5000a5c728e50009966b4d6800a210beb785e5c17100051f5c0b800052a13626c005108a715d37db60014422d4e03c054ca39755cb5bd550846962b063bb877000026bb8, 0xca2542b842aba842af59a148aaec48a5a5022e6c9089548c6db0c785f63e14a614e09dae60374ee55ed998a86b0992d4fa2fa5444dd3b03c0567043ab88d2cb014e1e0caed3a6f8817189e289b8a47db9ae51221f562b35, 0xb6c9853853b2a28c0ef4fa5232a5378e7b8c4f133a325121c8d182eb8ab148b1d0970c913193c0000bc274146480029aac558a0028fb2458a0015d9a33460014e8720e40007aa32464000fbd208164f000253a211683d945, 0xaba0544a8420ca94e8845a28a246244991084f220234768580a73d2122002aea53a211683d9450ca2542b84242157955d89b342969408b9b242048c4876a0dd18a774ed732c7c292af6ccc543584c968422aa0581d24cc2f, 0x9b2422555b33150d61325a7716d9308c7122acacbd6f2791b11926f880d392a4710da6218286d000a743686d000459354bb464002aea314a74422d07b28a1944a857084842af2abb129dc1bdcc9f491cd48506404f00059a, 0xac0ac6c73553100025f4c24ce2440009112a1508b4fa48e6a42813c0a80029a93c2780028fb22278002971ae122002aea3102a254210570ca94e8845a28a1ee17c3a42157ae62ab06e9dac4d8f4ef0a6cd1571482969408b, 0x35c91cd48506406200006daba254210574a74422d1450f72ba1d2910306b91298ab93078d700002b1c53c1ae9073cc5f4f19d73b4d70009e86b8d70009ef3d4d7000a210bcef0158b538262592b92780a381ca04d01b60bc, 0x54c52a6d151954bf1190003eed84d700046335834a776409f4c4000aba8c61d0548bf35834a773109f42a00022c1b6aea3112a1082b8654a74422d1450f70be7d497b109dadb091b1e9c214a614649be205c69f2620c5435, 0xb6b62118a6b4d93023d9ad4c91e11931d63618cd68008246e203d3b41207a9fa3200094e8842f8753ea36247311250f3d8984f6d6c42318b53804055e4651b98f26c0fa51e3dc124c86e0d70e843e6b8001de80f549039ae, 0xaba8c4368548d891cd4850311252c4d883cf09e1b1ad8dc77a0381c40f311c218a4111ed33478639101f326e4baa422b4bb4e615000253a211683d9450ca2542b842aba1b42a43a8d86a4281ae85f3e92398892879ec4c27, 0x310000d4b0f463252c440f35a001c4aab3520021cc322156fd0839c29b6c84a98800015211cd20db4ea7e89500015211a650cb0c92b98a9a510d2fd878a41b40051085e194002539f50ea8845a85f3803d9450ca2542b842, 0x7d83956280008d3583203133d09e1b43e88208530232a4913148a5b89309a49cd10833551526504e7a6a72900010fe2c271464000308628d26b80029e5701182300094149a70064b010c818ce38721141398835a881625c3, 0xb254019a91369c002a537a66a001480649ac6b82306933d0da1f4414c08ca924d2898a452d9a73c054cbdaec5344286db245960b1760009a13591548b04ec90005375d8bb0002ac2f65ec002312154422d576af34cd91000, 0xa76079b9800899104321ae214d862481896625db9827844990d39e072c36db08007392d9083730004288dcd123b3565854d4bd36900d28b68420bda3e2a2b24d3a10142ebdb0800a54284508009b2a98dbcdda753527ecfe, 0x2fb4ea6a4fd4bf10e64db476adcccbc4c9b2968db9a766a54db080029ade9081b447ced400535632de80051f632c64004e0a4d280c42ec0c81a66b1ae520b148504669cd8529373892535080ae152cddcb361000800d953f, 0x9892e4e38610d52dcf50009b93a4669c60027e42e84d3f53a2578692e00028550922241800a074160a000a0ca4a058008c123d2b3b80013426b48f76a000c444160e98270526940bb0320699ac6b9482c521446c23361, 0x3448425ea3e50a0029a9a23440022aa854e8a140025350aa5641c8899092671a850013f22dcae9709892e4e384b3f67fc2b9df0f13b9739eb3de38c6c5009a650c7a17c936614ed9d738c00503510a16444f70011167acf5, 0x8cbb1b0a5876aee12b07452502e6ac909a2a15a711338f38e7aa604e32a5428009ab344324908a51554aca94e91a209a5c47d089080277393d4005246e668a718002145f69d4439fa9c67f4522e705142201b68a14c514d, 0x16fa505269c0192c04275d8620000649c149a501889ac1a4231ae52046d6290a644a1634a659a91aa9d5249bb349533842275351f2103527bdd98bf84c78164baf142284001889ad49a704a00c81a4d729058ac888511b, 0x94149a703734014fdc201ea7622e94285035375482850014ea7e9886e694818dbe9414983243287295c22827896bc4d12b0108b2d480000c9358349ae58aa1485285000190348460ff5105f9e0592ebcbba850014b83f87f, 0x592ebcbb8a10016fa50526a450f2a4aec6c3349d9b596c2002914dd9a4a9addb3f9b48c4a5151954bf1d98008656fa93510b4cd39b0800aef685a70008474e9484fd5d8002194234aeada21a5f4e9155480003100c6df0a1, 0x767346174d5a4875a1fbb88167a5d980091f23948c0b000119923b800104d048fb7660005f9e068eebcbba85001512a2b0f2142fcf034775e5dcc4000b7d282934e00c8284c403150ad866b06908c6baa254558a4285f9e0, 0x592b2e71cf58575602c3b51f01d07c8002ab4d87c0f98933e87c0002aa3e27a80099a3e07c00066eb2da05189c6002df4e0a4d280320a18461a42318861e42942a1015ccde888a99acc881882182d09d154c4680e1013b13, 0x3103e4d4ac444135a88b37592b2dd9cd19a73541285a91e6342d87307922c139f0a52ff9e84099ee001502b90780f0004238575602c3b58921d1d9800b7d382934a00c82861186908c6218790a50a840570a95894459bbb3, 0x7a0ece9484811ce7dee8273da002df4e094028611846a4c190349881f26a5624f7a6042872a209acb2dd9cd19a7354f68250b523c2d87307918e459fc48c09e4f1f01dd4a5e7bd037e7b4000a184611adf4e0a4d28032069, 0x78f3213d294a4f40c6c093da002df4e094028611846a4c190349881f26a5622203db38e9810a1cb358e99e0582cf9d988e9ee00050c2308d6fa70526940190349881f26a5622209ad3dc57530214394f69d3560368f02c1, 0x31134420cd5a608aa66027334759883b802efc899d050007b450c239ac19018c3e0430daac073058105dc4f700028611846b7d382934a00c81a4c40f9352b11104d63db38e9810a1cb3dd65b407660881608d67d23ca385b, 0x7b450c239ac19018c3e0430da13dbe9c149a5006908c6207c9a9440d027bd0585754d2aa648931021706682f4922c44b5247cc81c8e4dc8de8c0c49ee001692c81e1460004d60c80c61f41654c084d4ce0a4d28034846, 0x80a00264cc83eb0f80006408a11ac04390ac7b4004598b734c7c8000c96fa7052694028611cd60d2118c40f9352b10f683184f0da1f0219ee74d581e066ecfa9810a0835f615d58aa6bdcec86682e4b9b04c95d48dc440a1, 0x1142280000fa5ca9476b210ea64a9408a10e3768f2ea544508a0aa71140002052054ea9c0052ea3aaf44508a000ab0c91920014b8e69cc9b21dc0029e53aa80338778a419c002f74033261f23752c86202cc80007de90405, 0x4206a59f867001166700da56074c3206908c19d8790a50a2bae6867001166700640d2118c44d63c0369581d31426a5e8a20588cdec1b3ea6042abea015ef32033a9546f3183bce65d44bade92f81cc4d51b5b11419c0009f, 0x9c15ba1784354ee7e351de54e0027056e0875b13206041eb34f39630fb54a80b682ae661cfaa700138187d09932210b1b6a64a47d528008a408445453b523b4a100085e8792f42b1da00010d8c114000508640cf0e413d42, 0x188e25b112d562f6d103a165647df91038952427082c892aaa14cbd340da15320754e001c4d45af4da4852bd0002500d069ad8e366b5108b5382b72a5562a9eb1acd6847f953800a211684a01a0d2a9558957ad8e366b277, 0x57e91d1111f72f185dcd7ca0a8057bc9e9489cd40cc9a3a00267165a0a0015c22244400288542b193dc00094a2116a7001aadd0bcef26573f08dcb84257f038000940355adc6d108b538217a77b1f35a58869ad8a9ea2abd, 0x37c75ac2c4d83a00123ce0adc1091422257f4ec8fb97773416520713885758f41d97a05db515d000ab15c95d2ba001cfb422ef478000940355b28842fa7916a7056e71b516bd2bd712d8958ac44414fa074f787410a2f8e5, 0x987574004c398c86261800a210be2d4e012806ab751e3bd4f1c6c3a8be91e0edd08c303cdb46770877696209a7c0021d45fa210be9e0948b53800d56e3fed08129de83b07400094a2116a7001aadd5ae17b422baff1fc345, 0x72f5d800385832e4abb0009c055c22b15af6ff2af0000353de1d1ff1294422d4e0adcd1d66c1d08b074002a71294422d4e00355ba17d6ca3ac3d5295756347a9f4238656327ba56abb10906a5e3b50169f0004027692f405, 0x9ef0e8ffd5e85f17ee85b583b4f1238159c0b4c210570a0fe2bb4365b46f874d34a814fdc201ea7622e9408251501c0ba07832c79c94bd6d414000094a2116a7042f3bca298f11f2462c945000a5c20841000aec05e0c381, 0x1562ac0049e65aa1c9d0715f21c4001552744e8004a4946a2196800a210be9e43a8be91e2d4e080ecb503c6e22c9b0e84bf75a5a8e800099c5a8b50003eeeb5d680057f70091a8a0014422d094034a9dc6d3eb104fa4a40f, 0x7080784d53b96022c318190014421781a71a4fa07cf78756d69e45f48e7fc4a45a9c15b9fc1d03bd1b88b12c4d91ee5f9dd8243a23c52c2d418c0bacf0e22160c8aba0a8e5cbbbd0c600007a394720026e2394720028e4dc, 0xb112509f40f9ef0ea2f9ffba16d40c8800c6da421157b1c3960715d032001558800a018c003c96d243828000a210bc0d2a771b4fac413e92903e7bc3a8bf742da9ff02a2522d4e083b5782806851410abb0191d34d2a053f, 0x8b46f2a29ba54ca9496dc06d61c41f03e000a7c1f03e001529bc0710014400cd5303567e110948b5382b738d85f4f21cc9287517ee82480c09924546727d03deb9ffa44afda11980d00000d09471b4422d4e085ea9e9e53e, 0x1500015c0a8150000078ab1560028e0ce156001500520a40015616910a000273ed0e2002a93676d047c34000a2006611491034251c6c5a9c10bc344d69620f9ebae241a4b6e036b368c502e05e8a60f80038d9620684a510, 0x6391a8189de2be438000253a8e7c6700071a0668855307c15e1ccb19ac9dc0d59f86308a488948b5382b756b85ee2506b0f54a10cab92d6d66d0dd06859a1802c46a8c61c5688850a422c422d07734a1550ab1508f650a4b, 0xb3f5b1082b192e1a67b8e9a794d2a00b7a7f4a00f08ba760f800094a2116a7001aadce361781992308a18d9faa60f82bc394ef35a58c3b150f5ea29ba54a55c96b6b4084396687d0d0064000610c03388754937c89487000, 0x68a6f989d857cc2a00042fae00a1a1345b0a75a2544d6386fa1122a08a458001570354422d01913aff04a4e0add5adc6c2f2bd2464b869928ac69e40f0c62a28f34537c75ac2c4d21c0025009d7f02a0000190342528842f, 0x6d129531d57e46689656202e4b00054a7144b00029f06c0d8002cd6842a05400068ab44110a800144217b8d07c43a58d3c8b40644e81a02b5e97b9577922a09f2b1a9202c058000354422d09d7f82527056ead70bc5451e, 0x7c4380acb1af54f08b00b2584f95895d0160028842fa7855c4a01aad716a7056aadce36114399245761d1698c20a1d61de2ba001561702d20022cce0b36e196695d000069fe5108b5382cd894add5adc6c2fa3cd14541d6, 0x1441c681a1295ae2d4e0adc0644ed9b016439fe0a808b5d89612c0015e83191600018c34c940c6001fe491af40f814345684c4c870008b3382cfc31844b46af85807c0000d5108b40644ebfc9c166c4a56ead6e3617957, 0x1643acfd6c42125c34c946d35d89f53c46d3dca89862954d26c8b71174a00580001606a8845a032275fe4e0b36252b756b71b0bc871162584f8141e792eb4566d70b615c42d057894b8815858090671fc95a02f2f6b110e, 0x9fd63e192578684f8db54222c00129c9792c9dc9f0b792950a919ef21c0009f2770ce2dc004d24a7374db5420ce0014eccd040080000640ce0844514285e02e6b21e31552e15d7833a0640001a128e368845a9c10bc0c89d, 0x45409c5099e882a2cb81d65d45d1cd886374060e82c87bb12106c1a45a0015c22d3a00029bafa2e80026843608c1cc1e3245160b0b800094f22d48969000ab0ba15d00125834c9721ccca11c9422c7bdc212c0013ea7e4fd, 0x47a6792f4412ba0006d2b03a6622621de3b491e6425d8cc44d9bdcd352a1553800564f89238000c96002322a04f09e1b15d9ac369581d3402ac9f15bd05a1acb4a2d47a622da337b9a6a542a2d0013821423d000192c0046, 0x3a6ac06d01992744268856040104965809ac11a6aa2a04e5757bab245a8f4c45b466f734d4a850320017bc3684f600cf2659a910545d3aa9c44d38dcd752a1640255917298e8a2d000192c004645409e13c362ba28516aa7, 0x2bebe555800aa407164b3e042be40006408c8a813cd63bc75a333b83d302d558000c96002322a04f35a1b5b476ea150817e589445f133e45a759dc169816799538003b53111e99e4bd105168000c20d01295f2ba00050864, 0x55667932cd495b104b853a60e9812f54e9907a538aa79c003a4045b4aa9928a48b8c5530e8a458dd21527a500a32e6561bf385398e1000a70708e100053e144288009c0038070001421921395db004b11eaa75ef3212eaab, 0xa84be80001914270955c3908a09ea139c420708004599c0190348461b6621a02a76273100e3f7a52ec9080aea22aac0004604ea9dce21054e000230277f0a9c0001914219249d100ac4b2c042786d3582322a1b609cd8b40, 0x49e9b23e3a900118212249758000eb54d6feea40054a6fedfc004599c0620321a9440d00508ae42344500af7990cfa0886652a6511bcc670c1ddc5000b8f024f9ce670c0001582c89323c3ab78001166700a10c90e4d6827, 0x189461c911f30ae040bbb813407e9a3bd0001360fbb8000d022cce052b05cca46369771d3e2b43b09feaec7475a0022cce07e4755d4b8585a05e74381752002b2c599c0fc8eab8585605d1f38197b04a743a97591a230c6e, 0x6f0e2ad29d676b0454e4b077afb4c2b92af8bde6455d0cd0add69d5892eb4003ed54c4226d5287da0004d01fa68fb4004599c01917d0697d8118c430f352881a00a104f359bc38ab4b0454e4b03aced5d4c49880199d6cc8, 0x2bf0007fd7c4cb1a97bcc84ba708002fa9ac1922cce008c1a4c430f352881a03787d828413b8ab4a759d6947039445e652930afb65829c34ad31f91d5af90aeaebad000bea2cce008c1903498861e6a51034014209df64d6, 0x440fc8eaba98575f1d6ba9000bde6426f52b1a66326075a000324d68d3166700658450c5898604c89557cc6876b000f49d1920be400019142190e110a083166702fa0d2118c430f7d86a51034075b08a18b137e4cf80e511, 0x85d320650c4698d2db03bd3654ed0f81e64e7640052a194328000a15f41903292c8b3381879a9680be66b46975a960cf0c476ad2ce89601e0ef6485b89529c5c640503c1ae9dc5536501c000f077aef40016029cdadde800, 0xc87650faf97140a26acd15570e40c800a84fe02338a000840d48bf5f20005082754f509ce21043e000320a1384194960192141062cafa9c135987bec3111a4d4a20680de17c827715695d4c4988101e159dd3307652ec68, 0xa4e624c48008561903481958a42813be685c708eea644a87c225977a52a496498f808ed4f00a9ab0b2cec80085d0ae24c4c4a87080014dacc674000643da0641002111450a1780b9ac6290f54b8575e0ce8190007080c8a1, 0x322843026434f0b8f017955636d7c9a576ab2da603b0760002403b8320ec002584ab125558000c4182159f40003e6700640d2620138191427d16290a2fb4ea6a42b33a62a171d93ba992201f05e2950bb989592780ec800, 0x76b130cb9c8556be40004d7e2aac000f99c0190349889ac064509d98d27d16290a33a0ecc51d90001926b4690ca3e6700693100645099d32f3655303b8566b8dbaab2ef4a5cbac966a780573b207600026beb55600032069, 0x9833094a4bf4cc3721aa8f86910d6c2710b5105daa7c1840028fad85b0002950dc1b80028e0c21840004fb646c800017b646c8002669cf39e00012c2e9a53587cce01420d1fdd2972ee054b81e2694ee1a4253709652d3d4, 0x35d3516290a33a0ecc503b0000643202718508e194d8b193484ad3a9fa95e25af1344ac0422cb184000138f99c0064324d60d3434c41d9a213467acd39b134a6ad0b58ac3df60253528817cc278c691a35c7149a73db20c2, 0x1f338061491310284324398450c66b5a19a50ec1d8dc314f5cce9a9214c3c1d80003219112c2e3d2775322545e27c4f818958a5dc6e1e01b800164d829a33d66adc21b8000614399ad08ad0cd2a743e67049131006450864, 0x8a119b15804a50f0610283d20286e00067f509080c20000ec228468470e66c03b0003e6700190c830a489880773467acd39b0b1587c23353359104d51b874d580da582f41ee8480760026b019596169dac8b5226346e000, 0x3b33811ec478ba996a71f1000c3c852854202b854ce33b2000ce8dc07619050d1025809d53b3fb3c4280e8a988f404e78001b80ec320a1a204b00cd808470ca23a529c10f0c454618409c141e90146740003b0c82868812c, 0xa9e555b2372208410000407bcd90002a70560b17cb5d00122e86af900027dae875078a2d53800891264422945161ace8ca65360004fa945280014da6610c2b1e92940005804c3414cc00270011022000c41d93b200006547, 0xa16c1daead73e20026899d9ad3546e03b0c82868812c926064e79f13b338008a3d8b711e2ea6584f0d8cf59e9011047fd0ba2895583a604bc9c6a648b8dc93d284b9536d7565ad73a6ac06d5505642204c10a7c4410e7800, 0xa21344960dc33b35a6a9cfa8a6a51029b88f381624e3b854c0f001c214b2da00e5044184af8dc0000ec320a1a204b0e7d451b86a5104d133b35a6a81984e574f8ac59c642a95a9b00135a6a8a10c80451e8c44ca67a40441, 0xa52370004e0adaeca94bafad21f00003b0f716c1d800a554e03e03b000190ce869032064000dc8b33801d8190c9358231883b26a5102c49c74c0850e535cecd65ac13a6064000dc0770e57d04543e428ce80007606450864, 0x158f2d0f8001b5658c71875167851c9eb744638002bb3d67ac0000f3c2784004dc47e7840000f30e61c004ce30e61c0000f31c638004ce31c638002bc3c273c004e00200400056a3c1659d7d2933a0027009dada1f0b9596, 0x4cab864012747e0029509e13c0026b0a10320ec230dc8b33466a86488f0da13c938bb16c05a1facf599fe19d02003808a3d33c9962097090153983a5e4c89568a1e98c4c92a62458dd214e7a4f4a12e4c73b272546044098, 0x5f40f1b508474448d720866c8cf5b2000a94cf59e800403321b21265c8e880052e398d900056b602bbdde8f3990be8002ac1e63cc00019076286b586484e5761b19e95b10570b074c04a4914c8546ef41e3015360011ecad, 0x88f1762d8b8a6935a2ccd19aa1921b4272ba87c8509e082545f681f32d2c15323fadca6dd299a5c2489b20755c6be8421c838ec1e9dc5003cef491b8c754260ed33d13c00258019076284ae99a5c24891fd6b882a69839d6]
private def sub_c_0_3 : List Nat := [0x724546ba3f2207230f4a38a854ed0808b74e8e0004e0ad95aeb71a74c8a6d4e2fa72447eba2e17e440e0948c7487a59e00013ecf17d00034ad414d8000762765057a43e0000c83b1421186e09e1f2278000191420ec230dc, 0x13800680d0000641d8a10c827ac042388f3804ea1f1b966dfe15708a7b61ccd847118d2349e8bc2c5e1b3122e3aeb656e69e278004ca99c3ac75800a382c458800b010e52943c2af11e194230c49619e11d960be9f69d3, 0x8a4199692e410c4c000536260278000a10c80641d80b13d24406c972581a4f684504e3e6694238642769d4d833b3f52bc4389697d78c52344199583014706040c800a3ec091c00092f2589f4948460848754222c7bdc21ed, 0x3452f5d5000a74bde11c32a793f52bc4346ed91373a20008051ba734c51a1b200084b0d0ebb3c0002c682b4f60400050d6b7f819005c9102a8c64b92c0d27b42282777b34a11c329294ea6c40f9fb5d92bc4389697c4f2f1, 0x668cd0002f7032386700640160866933c745359d53b33e674481be676b34eac42b5c6660124bd5c2ea8003a2a74bdd00c434e28de20a6e90741a0a1739fe779b23b300019005cd2a740840c8e19c13627e9ae6f075e742e1, 0x9ac19850d6ead6064320f37bc94a173e63b03cc00378857398cc0243ba9765ec2e8c6b84293de00014842a4b61214800527612c240007a612c24002950cc190f99d1206f99daa52ab105e15974b8e660970f36683cc0009f, 0x160211c394bd24cb751334ad41d50005585b8b70009c02740c8e1260286b615e5ee87eb756bb36ff032027684d15d54c8454a56630f384698231a8110b279a78b11e600050cc8402bdd4acc60ee8de6b0f3abaeb479800, 0x1c35b89821fad8c0a4fc9e0c802caf2011e62c664a96882a12523aab010e5230b100127a4fa879429f13d3b57540017ba010321914acc6755359ef25d84f18d4088593cd3c588b100108a2f29b502a70b3489960d3c59bde, 0x218430000f5218430002ac572560ac0001c316d2945d1e62e29a13000038471c5d1e60029b0e31c60003200b0322867009d1c366eb713043f5b18149e93e2c422846b0108e1ccd14a491a6bca44922c4000191433804ed9b, 0x27d9d33a00028458c5b8b20643200b88f1745c5342e254513bfc16d2aa68d809ad3549856b1f366c08a3d77a678604412e14a183bde5a422c430ac7d2fac0042a850981ef0002b15b91ecad4cada1e4480218a1000155, 0x8aa83d089aa94c1dc9387e032a4be429a22c46528a9c77a0395f29a00283a537e30126fd2385d36aa00b63a54d0b8c07000fc504384808000ef2072befc4004894922ce454a41fece99d00069e3ad98b3a24ea714db3a, 0x8140014fabb0540a8004599271740800e022f92154e40c42fa75ced9de99289c624cb2b52531e81c002704e27c80000654ea929965a23d018002674cf2b85980045e536914b348869e2cc598009a335649d4e4ca8f4a694d, 0x5b80028a264a991b934a508f682c004ad4cb2b23702a0e073d3496c8140a8004db4165b0001e988f09ec045d8b68f4cf26581d1064046e0541c1ef25e4c873d27a504d25b2054ba6160f41e800540ae41e83d0007de9040a, 0x6620301ec853d091406000a6911e2e80b1f24b2b64278b33466ac5b2e254513a84af4d3cb422a2bb0dac04933d20f6bb11f054b71f89de54ce10afcda41205e944626d43d93faa391c71c1e800a6c3d87b000416b722f06f, 0x44f5e915027508fad9d14d3d23fc59a648c42d40603d0180024f24a50f2901e8000163e49656c88f09e2ccd19ab16e2ed342e254513a84af4d3db28eb2cc0300600088e3e62dc590171769a1712a289d1512caf53466ac93, 0x5395005a9a57082c6a70ff64a2d893b501cc001560e616c0004fd40a474fc4d0b134d538598cca502d4002ac1ee2cc002655422c400064016064508b18b316c7cc478bb344980b61704b2c0427a695b26b0462e3354a8caa, 0x5b88fc001a56a6b70001630fb54994b6823ea84002653bc8f4afd5229a00034d6c8b33466ac4784f24e2e8f98b602c731515f889e553fcaf43dc7fd4e4ca2c4ef2a63e53687300086d09d92b2975c4887b8007da5c658534, 0x648b7122c6e90a73cc730b000ff213d9b01c8f6404ad140c71e42dc2b1658c3a397728fc002b8140280001551c4388000f988f09e2ccd19aa57649c5d0d35b07314da9c3fd1fabd1cc002b5c2775ca7150a3f9001058e3fc, 0x84e3e62da64a28c7105c62a98c916e19e48a0f63748539e93d2818e9806380045992711e2ecd69a3354138640160645080c1cc3ce9a5407082c6a71e90d211885566af4ff0714271f316c0800e47b200cf264a28c723154c, 0xa508fd8598e8bca6ce7a453c05605b1486627a16e2494f32919235f6da3980051c99e25992000558520a40002aa460e78008b324e23c5d9ad3466a8270c802c0c8a101839879d34a80e1058d4e3d21a42310aacd5e9fe0e2, 0x3e55026d5349605c54e4aa34a6380046a84b186332490c09924fc859134154386f6125200002708c19034cd601802c0c8a18b316e23c5d92734613c369aa398850f31c4ff2bd566a695029fb8403c2c44d53ba9d2c0458ff, 0x9ab196688604c954e1dbac9152184286f50ec25858000c806405cd604e398708a19c15b87f948ad611834d6d0186391fc3487e1592ca5276b22c39a915e0e489e985960fb5858001feac61da3f00077932cd216253553384, 0x743121dd0009aac2668d29626e859d00009aee984800290778efc698caeb03048a90c21437a87612520003457431218580057aa95528000c81a40601914239870b0b57aa9473000032398708a19c15b813cd60c83fd85c69, 0xc802c509d676b22e058733aafc8f7c5e4f27a9782217f8e29608213d40007aa214420001784e82abc0004cd3d47a8004e008d47870cd60c934acf1482694fea05342e2ce9dd3133ac159293b59161cd48bf25e052000358, 0x135e0af80015ae9fd40a68b50b8985890e4960875078a8d780005f0b503ead400147d6a2d40000842b59e3d4000230e60c81a450d6d032386b5b0b9c15ba8f00c54a02ca43136787a89a53f2900026b4d19aa3982300c, 0xa5327de25053d8d3dd00a73d80028e4dc14e29c002bc3d87b0000461cc190348a1ada06470d6b617382b751e018a966b00b9a3354129de3aced4f52f003c4d19e46149327e82af82e2eecbbb9757ebc00049f30abe11caf8, 0x50e215d5490942d3e249341a8341f932c1a000282b4f74029dd000008cc2e7051e9ac064ef1d676a7b0b8985a52be19d505472ee5c500093d2913cbaa892ce8001714925a17c2f8000c2e70534a814fc0f1348c2eed24977, 0xb8e350002f008c398320691435b40c8e1ad6c2e7056ea3c03152cd601734acf38a8c0eb0681712cf4d0f65403af4fc0f134789241e133a472340004d68c0119858191c338032151612bf0bbd29954614e89eb74127a5233a, 0x20723abe2f725c199371742900005080c0c81a40c8e154b5ae7056e08d5b4734d6a3cc2ca42f06f03419e0d43ae7cc819d185b238eac4025c198ba26e1a00009a53fa814d26b0646f028621c4b4e22780c452718198b0a17, 0x353515ebcd66f0521da8464415ae7056eada02cb0cd242f4d2a053f03c4d1e2392a535f1ddaf799077a0bc6942e001dace008d3580c9715f06159d1eca0a85c00529472ee4f6000678350b08000c86a423069a8a8826b1f3, 0x14d8790f20014d0578cc78885c004d60c8de0681a91421a6a2bd708d3816200c03238552d6badd5b47300b29085dcfd82a52e5cc2abf0430000bbd17710240fc8ea68336a03c4a7e078a4000018064708a10c81a5528d0, 0x9543c8e44901a8bc1f94400ccce9de8c45a435000201990cb14aae098c3759d0009a494d4b212658000facdd425015090001435f17bcc825c1994a9745e00026b0646f06a423069a8a88220c4960e319f92d2590b80790f2, 0x2c275a69469753100330f2990eb52ec2b1a8002b5bbd188b48790002907466b0646f0340d48a10d3515eb8469c0b111000c03238552d6badd5b47300b73f60a94b9757e086000177a3024d04d954c22e9421703e5457e09b, 0x554a0941000190681a908c1a6a2a201420300c8e154b5aeb6ce01cc02deb8d4742e4ac1d7c5828057b82125d00a6401752af52634bd0eeddc6a0000c8340d48a10d3515eb8464400300c8e154b5ae6b00b6f0520e88d4, 0x2bafb55fa8a96048a641262c2e2093000572818b08009ac35268cd50c81a4508d0af4104d4846a8a880060191c2a96b5ce0add5b47300b742e4a94d7c582e7d00af709276a20b0752d3243bb7a5c9348a0afd6b72c06e948, 0x1a00021a2d82695029faf00000950085e5ae81a69443868b606428a000bdcf94c818ca56632060005226b0d49a335432069142342bd04108c6a6705455880647080c058ed43a83c882f5983cbd812f52264d34a489e13951, 0x2141051398e4402b8a89f12e35b96253457f501cbd3f03c4d1dd8d0000398230640d33580600b032286700e154a342a29a9af4881620d49a21066a94824cb048f90357e6b812a8a25a3c983af09a463a0015d8d48109a38c, 0x86508d5b0d406ca99c24daa812c29a29c2e2696550d400035234bac4b1186481d71a8000c72568d523d2c0d4000190138281fe0280500001819005819143358348461cc3422cc5b1f311e2ecd184f679154d52bb514d4abd, 0x164b1529570155b2b5d42352c2e7056ea3cd661183681ea99c243c9b5501294b0a690e54e1a59545c69d3a29fa4b4ebdc08861992fc521cc0005080c0321906858088e3840592c54a55c0556cad7508d4b0b9c15ba8f359, 0x10cfc995af0000ef6b586625cb49b58865e0002aebad5140024c8847b2da9f91f1000064320d0b0111c70ce086508c060e635c4988f948582b8c420e60001d43a48f2900015fae10fa498000d41420300c8641a1602238e1, 0x1a83982b4393e2bc01b2a670936aa04b0a68a70d2caa2e34e9d14fd25a834ebb6b896219f932b014000508190c8342c04471c20300592c54a55c0556cad7508d4b0b1cc158f8c399c15ba8f4328465214520d5e04b5b5c40, 0x8a09dd125789710d78a5f345148420665b00dae00bc1902798a80a00108e1902708b486c60219a54ea7ea5789710d78a5f5af148330360002840c8641a1602238e1ad7382b742301802c9656c54a55c05542352d668f30b, 0x2a25c41b000142064051451f219223c2733d105304c8b00c1e2ccd19ad354aec5c077174c704625809e86d9e45542ea29a9188106402c4584afc9180c0000643200b018342c042386511e700e1014086694d8a74ada1ccfd, 0x6c2861399e8829826412ca8a6a6bea200f23400001901451623c5c0c82847c92c0775403c8c80000a0138795a4a9c1582c9161e4000266c00fc334050f20015029e0f2198002a05720fc1f8009a335649d9e4542d513d34, 0x1093466a98e92753938b070f26e9c29039cc39800064032028a2c47b001187c83b1428819b8790f20001582c94b115b00753eb106194a64e07ce45c8e3ce9dacf0d40001900c80a0765162cc5b1f311e2e45db013582300c, 0x9a3354c7493a9c9c52f4366c16f464448932211458e641af4a0d1a444e5a4a89d12e329a9a291a8108473000142064051451f219223c2733d105304c81e03401db60b7b1662dc5c8bb6026b0460180d89612d191265458d4, 0x4c13218392c2283c0968e6130218625c175cca6a80f75385a45ec8b5b94a17e9d10586116b8e600147d88ad7000fc89ec1e2d2000508190145147c86488f09ccf4414c13222e12c25a3c08a03b8b316e2ed809ac11806036, 0x41ae20e992227a40d92c8b5ae2ecb8caa176002c019e8829c44c086158312e0bae6535407ba9c2d22f645adca50bf4e882c2fc6116baf00001900c80a28b11ec019e8822862e03b8bb16668cd69aa63a4980ca9c9c47cc27, 0x9b451a584aa53869570000539398422c85c05a45aadc1a00000c80a28b11c3242733d1053003b1cc3e62e0a12596026b3079900322ec599a3354c7493a9d16c230361febc19829c34ab08209707b69c61b0d019126545c19, 0x8b80ee2ec599a2192c04d69aa638234271f24b249c5b33d10583a60990032a727106c3987faf0584cc020970176ac8bf16029c34188c99516e208180c00051623c5d8b83e41dac82d240e45afd1a6b81533110005162cd10, 0xaa03407359e75cca4138c85385a4bf1a56a632000545352b12bb2bf0823980011f246cac680000188f43201901451623d8008d09e2e0a11f24b01dc48932210549637a3679d732504ea705b1275362ec000a1032028a2c47, 0x9a36026b4d52ba11a2e12c0763215959e455514d4841588afd100d01900005081901451623c5c0771762ccd10c96026b4d531d24c138ffa9cac80000c47a064051451f219223c2714316668d809ad354ae8468b84b01d8bb, 0x8d35a2ec5c1f316e2c83b5656791503608289c97151584518634d9a5022c1b00053ea783c0780000311e81901451623c5c0c82847c92c0763204c0861583105e5c1b3c3dd590c80000311e8190145147c86488f09c50c59, 0xea5c01b000032028a28f90c911e138a18b3346c04d69aa574234368b84b01d80c47a0d85dd50191679d73291ee09d4e1222d35496e381420030001a91cd5d88f84170ab041e0c800006405145191141008785ee19223d80, 0x5cd105459bf2e0c1d389d19cc3dc0052e3825c00000f244488004cf4264880029f0720e400537732470005362383dc0054a676398001d32d2b70698003a2a48698c800122e058bb00003085064032028a2c4786d6007c8a1, 0x9b6838b60005787948e000032028a2c470183ce9a540a7e07a9d8641f36002310a4542862e03b8bb16668cd69aa63a49827a9c7a5c24272bb0da2d873639178e7a454f27a2312493711ba522691ee5b12811c9340e49127a, 0x1905b253035382a9c160f700111c7cce638280628c500ee7040020d10c704e0800382b21fd114382000b85bd5907040032105ad80b80000c8064051451f311ec0046018429150a160e0981ac0506a0008e2712d9014b6000, 0x406000f4b8486cc714893d8bc704e7a453d07950a1e50014ddca9e50014ddcc1c10000640514588e03079d34a80e104d4b08b8192c04599a335a6ac938ba3e42310a45409c5a8a107663aa72b21c44b1080d31cc3dd6e2b0, 0x1763ce9a54070826a580b556438a1b42725916c7b9e542706694c18038850f2800428e490a000a7e07a9d9c14b6726315cd07ab70f61874280029c1c93920029f81ea7636901adc41d510dc23e4260029bb9041c0015ca03, 0xa7e07850c5c07717668864b0135a6a98e9263e42310a45409ea74272bb16cf295372e49e2f2453d0924b3bbf42611cf2800a3ec21098000c80640514588f6026b0f908c0308522a04e2862e03b8bb16668cd531d24ea71e9, 0x40539a0c9c97247043c800032028a2c470183ce9a540a7e07a9d88ba501907cd8008c429152b214221cdda140f3320a70790014b8e6a140014b8dd9bb0014b843887000064051458b2030711a588e3ce9a54070826a554b0, 0x14d5f79c00013711e0f700132ce00870000640514588f1722e80c1e74d2a03840c96026b0f908c429150271420ee2ccd19aa63a49d4e3d22ec640361352c29f81ea76aca1b4273ca8f64019e252992208f741cc1d38879, 0xf31224c884153064b60359cc21cb182a8bcd40e79e016ccc56b8ab29c058050009273466ad4e3d345105a64a992b631245357216560390540a8005383566ac0042701c0451ec8010e834cf4ada2906a20d4c3a03dce0087, 0x4a11e80c8008b344129c478bb16d252458e60300006401494c2a00b014000320a10320281d9458b316c7cc478b917649cd125960213cd608d354c700c2143cc7122aa6869413ab2a815385ad3f7087a40f09a9600d85d8c8, 0x84716ea055241309c1b2be49318639c774d21be3631e3881926c8360014b8e18640011ea3f26a06b2fc1b039b720d8005350720e40051f63e0e40051f5ba0d8002a053a1d81a80097a6d1b902a0011668825388f1762da4c, 0x23e54c438a1abe1501dd522c6ca59fbf716ad62acce888f1722e82c37a3ce9a5407082685b8e616c002848e116a0003e94759a2840000aaf566d66887000d89c4bf80f2000f39e98cc1d80000c0331be2cd104a711e2ea3d, 0xa7607a9fa7d5c563d3ba7685f3ea148572de779d21be86b0990425a460f225eb76554e49e53e807870c001c00c2700002774cb645834df2d8700002af03e24ca89d25f85b00015bad92453b05092a9f45d8000141e6ab397, 0x41c002885a98570b92e4568aa9c1010000354422d4e02be811e5bfa3ca68cf280009b070f28009b3442ad4577d2aa0d19d2000090eea0f3a0001c6894a2116a7000b03566eb70bba42ff2b58a8b754a045cd92105444dd34, 0x4fb4422d4e09694857101a0a02ed3b81577aff2cda76add5ae178a8b74700525281173648415195424ce1dab8576a4e82343a4795011beb450d12cc4a885582d18c7532d1ac1858346f950757e97a05d173c834600026c1b, 0x97add9553927d0f281e0a400068c4a00b71b6253ed108b53825a01a0a02ed3b81577aff2cda76a435bab5c2fb616a6dd1c014878d1a528856808459d09b2422550933ca6fad14344b312a2156018ed184980012802dc6d89, 0x55d588ce19c0027d16f1480000581a1296245db8d4fb63d3b81577aff28845a9c166d3b521add5ae17ae21273ea148573bd5c2dd528117364841511374d0b78a437d66694a2c76824c0053b03d4fe1ac26410969183c8, 0x5a22a2b805a56312ad85600b01202bd717f2b880b99cac456a5e893000069fe5108b5382cd80b4ed4844a56ead6e3617d894fa2ec280932ae4cae5ab1b392c29a0a8196702941962a2292158ce2de83d17093000741cf96f, 0xb13474d18009f424d1453b0854422d09d0169da908949c006ab738d85e9f452522af655d58d1e2960956995a0011667007d2ef548b7d622960015614b14800005a76a422528845a9c006ab756b71b0becdbfc1275b2bd2cd, 0x5a70a5aa83337cf51fdc3584d2f694a5a43a52c001a301748449842128569712b12af4422d09d4ed3800d56e29670ca5800a2116a7042fa3cb4c129c300002e90893084250ad2e22652c27d228a7622e945108b4275c68cb, 0x7eed2e740f337b4d1990e01cc748004c834670c002f74e4a56631a300094c2a14ba20f5cad000a211684989d0169da9081a128e367042f9f48a02153b1174a0ad2e22ae4c958cb09b43815353434652d080a21d2b12c7d55, 0x23e2d908363652749298541287480000a0f35588f8b6420d8d63b580580aecf542386550bf5283a4d54cc4e83cacca458e64ed36a4737f8127480000ab5acf2334614ed18a1324a3ca0000555623ed8d94b3772f5483e8bc, 0x2b4cc8b20e6a76fb445951a508da6d48e6ff02559000076842cfa28478f0ec902b05919a45b3255e001ce849882a2d1803c47800222c364e48c000525076cdaa256841d16d2945d1e62e29a2280003859c20e0000283cd56, 0x55e1c16b800a6eabd578000f4bd9578000ed51c5b1d20000285b2102b55083cd5623ed8d63b377f07481daaf5ae8391445916c000052102b55588fb6358ecddcba3c787666c92b237a7965ec36b9a0f16b800014d8d6382c, 0x5ec0022cd104a76f87c86206857d780008b344129c478bb24e74025a2ab75730008c319924d178e54656e800014032a05348b344129c471e642a2ea3d8476f87ccd1463354128367900eeda1d291092630c6e8e69a4e7c6c, 0x47a47dc410a1f35029a4471e7648a9b9773708c152d74eebd8de83660e9f588bc875e4b1b903b6c4ac04234963e0022cd104a711cdd308870c4400231b129f584000a888c6c412c4fac1c00459a2094e238f9aa8b997840d, 0x96089df695122a000aa91522a0007a91522a0022cd104a68f4a9b9723f08edf4471f3346a053471042879b9bb240300cc6f63e806281c367509dfd20946aebe0c21063e0015c23546a000ed2709aace80000a8b344129dbe, 0x18412daf6220004c459a2094edf44707ebbd610750770d9720e7622f51778008b344129dbe1f28057bcc88a070d8f87828252177b46001166882534031413831f0011668825347b6f87cc5b63e48d7bcc8b7a454a0bfa, 0x13b1662dc478b917420a27170beca8d342e2e640000a076782b7147038429e457aac94a5cc157765164983990000284ed6410e55eb70dc1c2e60004d19274566ab90664e54004255bae400000a1d44c97dc666229de6ab8a, 0x60eaf8dec7a370bd17a0000154fc8ac59a2094d1e95323f11e2ec23b7c3e62dcd1a814d08504144ea8ca8bed32c5c6585af9d00300cc6f824d1891a042c0bbe228755dae289642741afd457395732575a30000140edcc887, 0x47b0a92c3b500002a7044775544e3fbaa0013821442a8bb16c3126595b492402e5752ea80010c330fddcd9587520022cd104a76fa238f94ee4fac50b674000005534a814fc0f53b8b344129c478bb6f87cc5b8c2c1924a4a, 0x4215e8530a60013821442ab211fe89bba0011640881001cf92720be9d73b677cf09e524e89d104a711e1523db7c3e61938b76a4852b44570e39d2ec05518484004a59e93d8facf894d3e65acb7518a300052070ee1c00447, 0x66eda4532fa0580adddd56787648f2b3246322d59423864a2824d723ca0000539d7256c563c32534a2d1e03c2a84757d2fa00002acd8a6420f24abb69b32e5eab0448476bcaf95406909d9a11d776002b612c1776245d800, 0x72ee6c12a4ea814fdc201e1354ee5811d3cb51052069b107940000a14cff1083c937a55e5eac77ac7941e4363ca000050a67f88419923115d59aa2337776be8129d6aac47d639e505652245c32564f040000a7f8841e4957, 0x84cec4f3a36aceec40000a3be094123fc84601a170344a4f225ebd273a8f1c92c77d0000050223aeaa9e90000154a42239d85c0899e0b8ae6f040000aa20299083c160ef25dd9573bc096ab1e53ca000053c1b36298a991f, 0x5ab2325e856a2ef51f40340a292613b204ec6fe1346207a79400472a32fa00000a9a324c1dbc92aeda44a3377f809012d159aacc9c81df782fa01133c3aef4963d73812fc85c435918ec53b3c100125c22062ad31a9cd9df, 0xb5d5566d2026aaa98df5a286881d2cbd47f7108593974e0a5e2093f5f40029b13f27e00249d10176794068aea88ea8f28000153468849314cff1081e5a274566ab9566564983bc977655cefb37aacbe9e082267875de95a8, 0x66ee488fb9daac40df95828816651a02404a089da42b7772f5e4017834588b04c8776000053e5554539993ad776000a5d108b424c4e80ba420684a38d9c10beb62101440553ba7db52551b492ea5055c992b1b1d72d624b0, 0x76ff1ddac7b06e762cce0b3608961db77862d05a00001455c1dbfc58ecdc2859b85b60dceab20456b5270b4168000051e5b3e299fe21015d59aa2337776b1ec1d72402bde6423452aed2631620eef2de080001516670157, 0x2d2f044c086796fac001a56a85c1693c10002d22cd9f1c2be85d9e5000299fe2103cb67d7d3c14624b19958960ef24ab8b47762d00050f2a973852d28776000051570768422cd9f9c166c5a599b04e5d618b4000028abb37, 0x9c82fa75ced9de8f43151395ab9493cb07da54513baa1374d079d149a342d32cf09e49922ebf29e8485dd50da99216370514a0c6e379ab7de0000557a7f8b4457566ad82d0f297e58e8cc70a281c511c79d34a80e104d4b0, 0x584840000a7e474e2cd104a63e649c5b88f0a80881001cf92720be9d73b677a3d0c544e56ae524f2c1f695144eea84dd341e73468580db7c485dd2f9058fac1dbef5804840000a8b3441298f992716e23c2a022040073e4, 0x242ea81582c5f2cca07a1041e4840000a58eba4423aa00002a2cd104a63e649c5b88f0a80881001cf92720be9d73b677a3d0c544e56ae524f2c1f695144eea84dd341e6994decd1a16036df1d37e4485d75800769ddf5af9, 0xa2094edf4471f29dc9f33274162a190794204846fbef814002083f90ea36a4cad17de00005459a2094edf4471f316e68c9302003808be447b0aa7206217d3ae76cef4c944d32d0b95a6f57299824e432583ed2a289dfb958, 0x2603ce9f9f260c0785298ea2b45df42492cef08f60f78350700000a2a226e9a2fc955055fbc0d1968269453f1ed06c003f781b5481a2cd82a002488694ed05000459a2094edf4471f29dc9f58a8470c85b05981600005459, 0x4622d8f4c8e3b1189252458e70840000a8b344129c478bb16ed6c6149292a0eabe8f507c0024a4991be0e800015166882538476f87cb977ef5480bc4781a54dcd91f8bb24d0855f7132440a81282848d0240341ee2104c1b, 0xb7d11c7cc23843055cdbf742005ea936370adc0980f3812d54f9534a80380e08e6850806282708520000b91f8b344129dbe1f248d024243cd015fd270158cf614000a6ee6a120008b344129c478bb6f87cc5b9d06620fa77, 0x70adc0980f33e4a9e9a0e0059026a042938229626c0c0930a220a014e10a40041983005e2680001516688253b7c3e5cbbf702e54dcd91f88f05614a1070adc079cbda686f6a0128a7f0a40000a243559cb91f2a716688253, 0x72efdc0bc4781a54dcdc938a6841c49a986f052c840341f45633b90806001cb9287ef4fd044670000288fc59a2094edf44770adc079cbda686f6a0128a7f14c00459a2094edf0f972efdea90172a6e6c8fc0b88f08e0e363, 0xa528bde553b0766ddabc96000ae117a2f0011668825388f24e154ada271fe33800014b962cc9337a99689c7f23f02e01baa8520000540b8b344129dbe88e3e4a9b97736fdc0bc298a700d0841581600005459a2094edf0f9, 0x6af311b158b95a0561bc14a2683dcac9a92d2580000a28f166882531f324d0838902b0de0a1c041f44e8ab9092ce6e4d4b50006d0a3cbd8b344129dbe88e3e606bf78366dd024d97b051a4d0000fb2f62cd104a76fa238f9, 0xb155e85b13e9340edabcc00014a43ecbd8b344129c471f29de4d4276af2d41d9b4458f965b8003471465a8008b344129c478bb24cdbcada7744d17d155bb2680000a0fa51e5ec59a2094edf4471f324e5ab707ace481dc19, 0x838dc20180001502a2cd104a76f87cc298cee80a3c3796efddcd81792d55850c53420e800046774100dd000001500eab11f816eaa018008b344129dbe806d89c4c969810600bc030000297287daad16688253b7d11c7ccb7, 0x78807a05000014c7c8fc59a2094edf0f97ee05c91a0405511e06958736e2079d34a80e104d4b0a7f54a0195726af820612c5622ba2f2cd712f45eea3a772fa8a1c030003d51d23a001166882537408f6df0f92be05e0511f, 0x9c15b8a5d9f92202ea0b89a7eb345081eb374ec215396290a40000a108ac29a54070826a5853f03d4ed8fa778b344129c478bb6f87c9355624b21b40a1887206444167a9c2050009222b8abc8c8150280053455b5002453f, 0x7f204de407d28eb3409800a393726510b146436008a300002929c3a0a852e8845a03402dc6894b3f08a702640c15b907c297ae7fd3e9ff0000284a01aa2116a7056eb3f245ebd45a92b34ff9ff0000282a25312806a8845a, 0x5be43400459a4c515eb90b00002a48d108b552e114319629de1d9be026118a2d470f6429d4d33b6955851800624fb187a2067d5f5a01d50f6002a5d10016f5d3e84600003c3d89d7f9380af3621aa11851bff5a20ac24058, 0x25400007a1943200267a19432000052cd14210e0ad52588661b6157086000052fb082ea486843aacb7dff800a654ac868000147fc1d9455f64342090b001244ffc598450c48590d2141ed7bcc84ba1ec0000a7534cc21d56, 0x85c94a4998a0768f68990b8baffcc704344e544b8b0641610c0020b4ee82c0000a85c9491e8436c4fe0f4b068c26f479a492d092a0ecbdaed27cf62be8e8f4626cbe02e86491397254a5dc893b0860029b13b2760026512a, 0xb3c9f4bb4d59b34ecc7146a9c544b22277f010c0000a3ff0b8c503b47a28e4887b4a410e2f2458de9323c10b723174a2afb0834cd668a1aa5544218003140ed282198f4e44001de31c5359f2190011963ca68216000051ff, 0x2ee440000a08289d7db142a2284b8d3460c335c8800015516a4acd143678b1d9baa470c85368178340858002155ae48c597ae276a2d4954a55e8f30b6261ec001ff47b0b851c9107662821d45a9351ca2c5988f17649cd1, 0xaa69545c8a3000028ffc2e47b2445184310e4283dcd14a534c20b918ba27485aa524cc518bb971429ddff8cd9aa7796a04300055c7fb9f7fe000054d247a21c8525208289d7d9512e34d05c10b24ce458a11f9d12f4afb6a, 0x4a63e51ed9288f6f80b91f70a3ce9a540038ab451a0f20e968518008b344129c478bae106442363e8f40e4283ce968218a3000028ffc2e47b24421dbea4d2817d8a39a6106a3d3359a28542d522aec40218000627fe11431, 0x816ea885800a80e104d4b0a7f16688253b7c3e49a8ae2582e40000a108ac22cd104a63e623c0db7cfdcac39b23e05d8f923408e2079d34a814fc0f53b1174a1c209a9604a6a927759a2960640a83902c518a300002a2cd10, 0x9604a57a01ea7622e9413080628d080b9216295c8c0c1460029a54023ec7c91d3f03d4ec4231084916688253b7d11c7cc0a816704f30c980ad81640667220022cd104a711c7cc0939307988000015166882537408f6ab11f, 0x9d0bc051b999aa8645c800014c7d3bc59a2094c7cc4781b6f9fb95873647c0bd52246811c40f3a695029f81ea7622e940a30fec1d668a3001166882531f311e06dbe7ee5613bb9b23e05d8f923408e2079d34a814fdc209a]
private def sub_c_0_4 : List Nat := [0x331be0939141b061c2957216000052316109dd7b1bd7220000511f8b344129dbe88e3e4964360ea2e5c2a1041a6a57bcc88a0eaaacb212826ec422ea2160022cd104a711e138f9b7c4b0a9b978bb344ab8ae4543fd58c66, 0x4b708c5c92c22a47d6ba0d4cc9dd7b3953b88b4e94a720e7583aa8b45a00005459a2094d1e9531f2e5ea053488e3cdcdd9201806637c128472d56ba774fabd8dec03000e5c8fc59a2094edf4471f2a8c85cb5408fde7400c, 0x88e3e668d40a6842c79b9bb240300cc6f82500c9643684e2e52da097900ed16af7990c7d0c321283354ba15d0ea74945c8e3ac42c0000a8b344129a3d72e54c7cd40a6911c79b9bb240300cc6f8256fa01c27412f201dc36, 0x4a68f48fc23b7d11e9fc3684e2e4b12a370a1d5081a9ab2eb9fe03b2160008ac59a2094d1e95372f08edf4471f3346a05341e68b5cda01991140b1161674e791abaf830840b100068d4fc8ac59a2094d1e95372e47e11dbe, 0x9d00300cc6f824f201dc991b447e11c47a7f2d601b91246cadb3898188e318aa3015c0f1689150011668825347ae5c8fc23b7d11c7cd3f22ad1885cb5806811fbce801806637c127228360c3852ae42c0000a216d1a2cd10, 0x9604565ab8a246bb41e445461105c62ef172000050da4a64b21b03c5dabf85711500002a2cd104a76f87ca3d21605cafce893247e11c47a7e454964361720f10e2c720e1e43b0b900002a2cd104a68f5cb90b02f6f87c95f, 0x1627c81d8bb73283e0a0b100002a89d144a708e6d2a616282e30a4ea9832c588004a68f4cb171b5e42c0000a8b344129a3d2a647e23c5d8476f87cc5b9a34fea053421605cafce801806637c1217242820a272a2fb4cb171, 0x9b2210e432e2ac0008a95622a002935438ba558002ac5725588a80013a42a705522c657e933ec02a3405e0b900002a9fd40a6916649d104a716c7cc47b7d08d1ec5d72e54c5c9982bf548859515f889e5555478703479a64, 0x37c58800423163380a9d3fa814d0ab5547865888a945a2024cf2c9110e5580000a331380a9b97aa8f0e0691528a385320bb10e83e0a16200066058ce02a647e9fd40a684284e8b967c7c9ab91528a49cafcb002f369b52a3, 0x714000ea0247f91667059b684ac648c311aa160b92d11aa000054e09414996baef674c5aa2545594d18002b0108b2d9d0000c109eac05888b0c6d5aef00002964afb0fb5118a2d7000029188696109dd8ba2d00144001003, 0xab0b55638dc2aeeb80000a45b5eacdbfc75d00ece15758f6601f558b57115d70002ed5129dbaf2c900c0000a45b5e9fe317877512d5b8a88ab1eac3ae00002ab5bfcaf55b168b8aab00fa1b445b56e78004599c166c6aacd, 0x8695252d4358520000541c9c0b8a14545684b003ed2513af22148005c4bbaa4c2800002aa20ae5c5070001629a40840218a45ad19d710a13b5b152c0b47ee7dd700001455db12c08160000522d9c0ff2cdd7a73c3cdd7436, 0xa7f5029a4232ac58810cd275d24e68cf59a744e1750b4c909e182088520eca29979b2a984597603f4a0a8afc95514d18a77196b58ab000a3eb596b000816b15878cb7128811dac15f216a298000148b60e4292aeffdcfb17, 0x9f4150ffd102960684a4918635b2b582844b580df40d13ad5cb1c1e0e6109608280002524881aad802e8854108c1ec140280015ae2cce0adcff2cd8a2b135eab85218450c6a5828684d14ea828000028cc0b19c054dcb91f, 0xfc52440bcd12c5716807e00147265cce1025316808100133e8e4cb99cf31f50922b2204a62d01240014f06e0dc00160ae310828800491035442a2b897ae1ec000940352644236a08c00005198163380a9b9723f4fcab253, 0x141184a01aad74427005729724618d9f0f6b442c02b10e285a287e6295242b80001452c3dd1003567e18c910af3e84a00bb433804ec0b14416107a545a6286a93144fb17e4948d4901b9114a40fc1f8004ce99f47265892, 0x45a258a6000014c5d6b54512c0000ba04710248004e02a6e5c8fd10b4206805894ad61182bc239636a49187e1a02744909612621e4885700056ecfa760a15113ec9512c00032d100b94602c05a8942480009810cdac3f000, 0x85c1712e1fd2b8000588280ae94e11d3f4ee55900af74e0492634c34b8e32172002b2000aa924248000588280ae94e119989c054dcb91fa7f5009194c94149818b6767d349168962ac002700b24a708c4915f7900866909d, 0x402bdc9215c3ff0b91121852ae3264a962b80017ba3798d324d1a5d8c6a0d25c744440017ba014a708d3225c46f31a648770f068d724638d208540a832bf27a3640417d1a8ffa693fe002754b23fe002704a0a4c80018ad7, 0x1538250200b68708ac9f62b8001655322b200014198163380a9b9723f4fcaca312b848cab1ff94080018c0b838920ab000014e7dffc28490002700b21255b1e43ff13aa94ff8002b28c4588280ae94e119989c054e5753f, 0x1352a85314e8a717ed8c414e08c13948d94aaa03594e0014e01603c94edc0d0c8d00117c0bbd497a6d1f2c5f000f28e0c098be000d28ac468d5229800462055fe18029c3c0b033d7962b0a700023e4d998b246bedbcff800, 0x5501ae29800014796880bb168386238f3a695029f81ea76299fe21001a4b21b812b3772c521ff58e538a70000142d0f2d10176386239307f8a9c1602b4203ce9a540a7e07a9d92c148f261bdcb66e9d91881501a388d2b84, 0x1e6a9e9a02ca80e104d0e69250dacf03c3cf734e0c0938200129b327080b015a768a70ca2f87588a9be534a56592480045f86517c0043c846acd2bc614949ee43c5f0000281602b7f870ddd2338bf6c620a704609ca46ca5, 0x61d12c15c920000297d4d204294c7c8a67f8842b4566a883867ab3762f562c1d72402bddd12344ee591da3782914ed874413c69c43c06c6f453e4900055853ca78005f494c533fc4202d0f294e17724d14566a8838623c5d, 0x297d2534207047c8219a52493b495ad159aa20e19eacdd8bd58b075c97bba24689bd3b9647693261f1810d8ed8161f391c70400111b13254002fa9a54e810a5314cff24923192e4449f5808470ca4a2ec9fa1d529257, 0xe925a6325c4a318a31a4b9640013829691f32539496000028ae3fcaf5256ba8dc2ae8cd6f2c776960cae000014ff16aaca38367e4a800420be9299c12ae2b958bc929d34a9d3085e21a6c0423865251764fd4a495e259c1, 0x7865f410cf545a5717bcb24010b8e625c46e5580052e9f532662a95643156639cc9b27358cb1aa5e7300007a634c680052ea187318c9cc0000297ba01847381fe59baf52546e1575bcb1c1f558383729a10600b079e24b00, 0x9c14fea0534214f0cbecf5ab862800c2e38465e6caa611607e941515f92a86e95c4629dc65ad639a000051450a80ee705b43ec564ae000402bdd2e23798c1e06ead91ba00014198163380a9b9723f4fc2ba53846558850e1, 0x67c62a1725c98c9c03c1fd0ac08476828000734ab0548462c4a283b331380a991fa7f50091b6767c6298ca318281a53ba029a4c6810cc0000029802eeb1ab598d00061ec4aa2b8918888068319000028ab0548462c4a283b, 0x4a168cbaa6066f31fdcbd556dfc242b1916734004e0624c3ea2b89440fb268cd5a20104100eda60cfa0b55054cd00cd1d647c4cc0b956000c4987d76a563b4000b19c054ccc0282ac1501d945846736602015ee054923ec, 0x2154423345e8069c4e784f84f10e532af4b74914044498000005025592bec8d9630fa842a20ae1f68f8deb376c4611a05283ac399f6cda2a2dfd1b40991c3ec004d19ab440a2854077381f630f625515c4a202ac39560dc2, 0x28b380854f59895116fd47afe58cd887daa415a68cd5a207583a41e54f1057e8739b52c14e1a595464e604c584b184fd24923327d9c9a814ef36600009966a0d4000a94ce59c8008069c613c4394c96e923e698a00005056, 0x28ab7e7016358f3466a9cd9ea42a620fb0ad442a2547aff3026caa62ed05a1b42754e96ceb48e98000005054076516701cd2153d6625445bf51ebf963362b1e68cd51f615a600e691d368ec5285fb078c94c00000282a03b, 0x98b36a580e65387583a1a583ca9e20caa0e68d53899388729a924354b709d392a83c7178e784f5d0b19578831060029553810620c002a66ff058eb2a798a000b253b1174a2a8b37680759590e682d369532b20000282a03b, 0x334ba662999001382a907d327515b138979864c004e00fb54aa05340a80eca2cd19aa7367a90a9883ed6fcc0106a15e62103260000516358e1f6a90569a335412cf5215442a053437a5929d88ba50ac9081ef692cfebfab0, 0x28a1501dce02a6e5c8fd40a69354e690a9eb312c90251f6158c99335bed1d27210a886119bb63a50d00eb0e69b4a99bfc1681274a47199000096705456c4e269822066ed00eb19947c05db813381305a471d226600005199, 0x3500e13e9bca88a996534782c158b1c3658ed243aaa75611041627037680559123070002a538056400005425a2118524baa5d00e1082ca68e13c3ec7237a0941c000014ba19bb6f6c6d001c0226e06f65e83800002a68d10, 0x2a2dfd7e4aa33200005277196b59bf8004ef3be881450a80ee574e0071515b1389588882dbc258c29264f8be564c648553076e0e0004ea9d93b9590000149de881450a80ee7015372e47d87adf215312c94258c29248cc9f, 0x927440cca318281a584277634dfe12c61701316099bd04acf9cd8b998e0021746249531400425a2ab75c00009c13a2c95b7172dfc005100a80ee7a98a0413498d31a0014402a03ba814d0cc83804065e694d954c22c0fd28, 0x9a344249cd5a2ab756e80001518615d1092708d18c140d2c21c04c504b6b6668001633809182885744263b9723f4fea05341724547094c9940027015372ee6c4e8b967c2e40000a0502c67015372f4fea005407651611c2b, 0x9df31c58ce02a6e5c8fcaea7f50230a4993e2f9591239953356e8259b16b61741d494afa3d41d00002a30a499a5382a2545374938b1cd794149a6e9fa6ce6c59fadf54c465580da338dc89ba0d9b0002cdb99214d9e6b800, 0xa2134a638b19c054dcbd3fa814d05c9151c35b0afbffaa4a967489d82ad082b25285045400028857442694ef1632ba9fd40a690767437f99445500af756457e640be410a564f49f85d31922a829430740000a0510ae884d2, 0x1cca68005745341254d0009a335412a31a2134a704d89b82d2b610a9b0000050875f61066e00001504a68cd504a8c6884e01c25c6b5d6c10ee6420aa5816c50510ffa8ac2c161d830b13024cd800002a11c1d4ee8c41442b, 0x2820a275f6544b8ce20013705a56c2153600042b9a308d3bcd504a8c6884d29c15029a42e9b1282934dd5aea982b0412ac4cc89a9a75ed1d9f8830ed00e1ac3684e96e018004ee8c508544308d8d9bbaaa50a6a6d02c, 0x820820b113266a98cd29a7c2ebcb22d40014d5f0be10013816a210a882bab620e9eb3616a00010ee6420ad45a80001442b9a344211cc7163380a9b9723f4fea05349a50753ba319aa456740258074926c0e1ad821e71115, 0x1733d4104d3ad73b04ea1f1b966dfe1571510a27700054a259ffcec0014fea00b105131e11c2b22ab527015372f282930b99ea08269a2d12cc4a0e24883a00268d109c054dcb91fa693a212a7746335412ad49414996b856, 0x2a6e5e770e19ec57ea94f80ac1060ad7a9dc000050e19c13b04ea1f82ad092916e850a6d58cf800002ab5c239c1500104d39d90b84ea1fb36ff0544281ff095044299ec0000541da7f5005882898f08e159155a9380a9b97, 0x628896a48b10000a2638b14a652e88422050002638281634fea04238564556a41d02a8c516a770413285880083b4fea00b105131e11c2b22ab5277210a882bab620e9ea2e60e8000150769fd401620a263c238564556a4e0, 0x5a21608a8000150c6488b18571651e95323f08c0d38d1296a4230570f767e58d6b2495c0b10136ce04c0000a05094e7d05423c52e8845a0355ae4887bb3f08a18ce00ae480a98465a35c2b78730561f6cdb9868b078211be, 0x268d16505265ae1619d2ed62c42aa215902600005431923166cfabd68a428708877f8b797f05868a000052a55dae642c3450010c6488b18566622ca3d2a647c5c8e1a4d5aeb615f02f549b508422b515c4bd723c000052cd, 0xa7622e944a0a4c0685c8219a4d196b86023c842a20ae838c5db1b372149dd65d830b161224b62ae41d0a40e64ec944700dd4a2000052caa8b4cd8b90a268b888f0000142c615c5947a54c8fc230512461881323c0866943b, 0x37718e6324b4b9188dd80001516576c2b47b08c850941c2e6c43d9b7f95e9d78d55bc085a3ad122b60d77c409648d2babb468c00005210adb5105756c6c4d8c852c7382bb40000a0262c6159988b28f4a9b9723f08c1401e, 0x8b28f4a9b9723e945769bb2aeac5cf9bb00094458a3d23ee5ca9c2b33004da356b8b2bb61182803d4ed5eaa513ae6449d9b7f8181a139e22a79e201240b86ec108b92bec084949e38732231a81376000052e2850b90bb1ba, 0x3768c53ba3d02a48c34b080270accc4592a6e5c8fa510ae55ee5911420be9e494c21404c00157562e7c888003762c615c59846445cc2430ae15c00021222e60000b147a48e159988b247c5c95f1c2249288000262c615998, 0x43c04c00264a7415d3b94c4a912d2d2929fe5ccddc6c4d31f93528d91e530005034f7412831bb00015e1ac444e89722a14c0010ee12c344b4f9a224544c415c000b18566622cc2337604e9301a1720866922d02600058c23, 0x28e784f48aabd218001620ec09d1047a54dcb91f8463e67a98a9a45161753a2e67358cd8f402bde7fa7098c9894acc93760029d23182963d3bc359ff0d12d1730002c611c598566600994517262a171c229934832a02, 0x88a8c131c5551a000dd8b107604e68d1047a54dcb91f8460a00f53b1174a12945d28a2e5bf99884a4d13ba3139b354cc90a04ae11d801f1f65460b1335f874a554da48727a38c7335045d44251a89301a3a51001529bf251, 0x284bcb37f2a2ee690d1bedf8004d19aa8c42b11d1f72c29a0e051a00058a5185ca35288003762c41d8139a34411e95372e47e1182803d16cb9945172dfccc4253320e09a38439b354850257603ec2b41686074a1aa5b, 0x172dfccc4cd070dfc0025137604c58c238b65145cb7f3310741c27799b074000b18b66eca28b9330dfd2883b0273468823d2a6e5c8fc2305007a9d88ba508c4e6cd533242812b849baa360eadfa610740037e3a47621ac1d, 0xaa4249ab90a4c8bc051cc0000029bf8b18469dc09d104a3076921bb0768f4a982803d4ec45daf8273a0cc2e699a0300cc61b5a926a22be936bed3405597e0e54fc5400132cdca9f000a7c2a8550002c611a774a26ec09945, 0x148c630dad493514bb488b3c1da60000027075292511620ed1ec234eedfd8fc549813a0cc4cd5cd1500000a24654c8fce8330b9ad6d44a8ab35833671e6b98000b147b08dbfb1f24604e8825183b491291bb076e5c8f95f, 0x3310481280c9804d263cca6c4e24663cca6805c79b859dc000052319941d85b10a082b0265000015442442498dd1cd34c6c0e0abd8d9cf104ca56d16399400005231a89514bb2cdb3d0da139633d296d63c8e54e0b263800, 0xa50b81534ee2be05ea90336ae990dc00c9ec6f6a254559b3b8005109a33550ca3147b08c0f53b1174a09a4c7994e2466385a6838e7b0001628f4a9a510274401d9bb83b49268c549aa86518a5272e47e1182803d4ec45d28, 0x2a694409d100766ee0ed249a31526aa194629488fc2305007a9d88ba513bad7c13622660064c026931e653627128819bac4680238eb421980000050b147a54d28813a200ecddc1da493462a4d54328c52911f05007a9d88b, 0x47b6be2a1d21ac35800231214239f64540010ba62c628e69160e8004a26ec5883b0273468823d2a6e5c8f82803d4ec45c1d4a54922a2319aa8666014539a2e58890a33131d6fd3017200118b7e3a4758ec48e98e00058a3d, 0x8c2a98150e398a0ccdeb0682951015000027441288b11730ba922523760ee68c9347a54e1182803d4ec45cd543201ccc5142bf45aa954e6ae82c6b000a200ee175249a33550ca5200e5760e8d628a0300cc6f00e0003b231, 0x72e47e1183b3769445cc2ea48359bfb1f2460a905ce843257c030920684285182a0000300cc6f416000050b147a35a11b7f63e48d3b813a209445cc2ea486ec1dc932a647c1401ea7622e94198a26e94afa195c005d02092, 0x2befc40b8d654cbdce1cc89b509cb0cb0710504dd8001628f4a982803d4ec45ba58462e470d262be35900af79909c14acc61720008f923124358000b18469dd1eb9723f6f98f95f246248852f61462e400013a202c51e953, 0x1626ee1745b9d004e68a3d2a60a00f53b116e945cd269aa57e022510013a009cd1a202c51e95305007a9d88ba5094a69ba5173354dddbe8ba57d0ca513760004fc074a200058a3d2a60a00f53b1173a1d291f8474a070d26, 0xa4c158aec305ec000055109ea08269cd245b0960e134850b8aa2ac0a4a276b5d9b7f82a1288000140a809cd1a202c51e95372f08e741bb8b70b928cf504134916c298395490438440f3553bb178695152d34286b524dd800, 0x9b0fc40042e8468f52881ea7622e129345ec42870be174b0497b00047abd9bfb767c32f57b00001442820ae26fe00211c2e2e68f69d88ba8abd8b187d652f844eaf600002a11c2e2e7516a24d184a9de6aacd04ad09d2c28, 0x4a2bda01d261c32ba77d108c29264fd0517cac8918b21acf20af89d0823ba66c0b838ee6020000150b91ec23116e96093f15bb334129bd9b1510bb4a05f71aaa385686b0d92dc030013468823d8469de01a319aae1012cdd, 0x2689dd18cd5ad8af55289d73305412c03000028140b18468f4a98130546ed28cd172e47c0f53b5ed00c70d26ad70109a277463356b64e954a275ccd9b7f8094544158501597b00005007a9d8b147a47dcb9530260a8ddc23, 0xb362d1d2baf14ab3412cd55ba9de038000274417b5244a40a058c2347a54c151bb4a32ba77cd172e47e01add8c29264f8be56448e020b21acf20af89d0823ba668258163960e3b9a0b01c00163b362f08509d1a10100000a, 0x8072829315674afb0473b01f6238000139a22c6119bb80f0953bcd50508f4a982a4a2e5c0f53b11642870be174aec0cd2d454c07ca889b5a8000052f60502c611a3d2a604c151bb4a33468839703d4ec45d28a4901c850e1, 0x268a840000a1636f81556b88e3e409d1047a54dcbc23b36ff05dbc81ac056284b5af48c213ad45ec00168acd0b6b50004d19aab753b9560006ec150139a22c51e95372e47e1182803d4ec45a515ec94a03c254ee8c66aad4, 0x2a647e11d6b5422e4afa3102f5486b56c6d51425a88497a8c213af65a8bc020d45628a840000a16308c099bb11d11e2e9564176f87cc5b0554411e95305007a9d88ba510497b04104ac503f97625909eb62cd73338950af4, 0x2142e60902579005d6a277463360984f611c0000523d99a6f5838875a80015090a3762380620b16311e2edbe1f204d1e95372e47c1401ea7622dd28b92bf0347193002ebc0dc2f49ec2e40000a16223adf4471f20a809a3d, 0x376000471981628f6118f988f6f8af8b91acbde28cb54bb09c5c8001628f4a982803d4ec4588e3303e5d2c478bae5e9410a1c70369a1271c12c05c80005404e880b147a54dcb91f8460a0dd88e1f311edf45d416030ab2a1, 0x47ae5ca98139260a847198a262e4ddba540e386930564a457c6b42e5ef321909244b87f409800172238cc0b147a54e1182803d4ec45ba51c3498af8d65ee70e644274ba81c0051047b08e7a8209a734928c2e85282103b84, 0x28acf9f6015246d9c588009c054dcb91f0270e846817aa435900af702b3214acc64bd44e4988e0765159f08e0015adb556c1080aaa2b62712af5cfbd75622380000a8744541444905400168acd0b20a00002803d4ec458b1, 0x1622e4dd8153fb4999f3ec11c0000aaf74030e952cc8ad89754a91198c97a89c9387270d384693fa00058ce02a647c9192467d4983f0d0932211b51bb0013809191f808d9e501240012804ebf71720027015323e04e1d03b, 0x3f30188d8580b3124e7000576738e700044b0d61344b4b4a84004914621b6c7a510010e8fea2d928bb1038000153821d0b95ae565085446c6cdd658580b3124fe8005bf4c05c8009c0238850e1786238004e02a6e5c0988e, 0x433f67f4e087481d509974a2bb26caa61734004581f2b27be94151a88d8d9bafc5972aac1c4dae48d86ec3134e1606e8000154ea6a0650433f67f4e08748010399754c9445c959421511b1b37596a857658fa01180f49ce, 0x5bcbb4151f9000029fe43a9228c516d888644f8e70e914c705639ce00002a489115f6d082cdcc5fd65ce70000154ea6a0650433821d1ce1ba628fed9b7f925648a2d59229ae64322236602cacb1ba00005540a694ea6a065, 0x250374001f99c054dcb91f0261f00a923164359e407c000029fe4e0b375aebd56c0f8d08151570ac94a1407c000028474e02a6e5c8f81387442870cf52fb4ea6a4fd0ca4a010d3fa814d06e83b94166dfe1ceaf4370abb45, 0x962374001f911d380a9b970270e83e03b314374309fd58a2e587a070f8001c4b620400862d4e0a6559abb55c40e0000986123f0e80a9236ce3942b08a04305181a253fa000474e02a6e5c8f8130cb44e69493a743767ed3f, 0x433485153a9fa4a29fd4047605491924b80395289240001742cc414a20014f05d0ba002b64ec47600009c3a31437432d1304334a49d3a9fb3f928bec61ec4aa2b894408eee1c493fa00009c3a0c27f562b190ac22810a1e, 0x13808f8dd2a6e5c0984604334a9d4fd2514fea023b02a48c3f0d02480008f813875441c6846b192c4681230fc11800499108da86e8003f223a700138741f04e9fd24944032d8c4ca376d11be0f80027015372e47c09c3a, 0x9c054dcb8138747e43e4a0a4c0c4fea869a54ea6a4fda264a27f493a7e80150aeca008b4f4b12838e7c3e0003f223a7015323e04e1d07c28b5ac6e92413b66c59015af55b1cc82a0c324e8987c000e5c8f923164359e40b2, 0x56d0c9d154415c7d8471fd00051470ae211c000054e02a6e5c8f8138742383e16204334a9d4d49fb44c94493a7e012a018aa68ebac02b68647e61ca57ab09da259a2522ac083a991d21f0004238653f227cfd4ae7e40008e, 0x874a18cf43684f1054c4174648c80000aa753f67f5008756ad3b45888a9c6ac44120e95d48c4b50c0000543a2c534a9d4fd9fc086702103fb63e8022d1d351176b3711cd8e502d75966baac5ab88a7f40000a2c534810d8a, 0x8647e52c07581a4284e841144a180010a1c2e6d190000f9380a9b9723e04e1d1629a54ea6a4fd2513fa9fd40a687f668cd39ab63e1e2ec3fa0000543a2c534a9d4fd8447f488a32b010c8fca764af562259075227f400422, 0x26a09cda86a4c05459282001381cdc0d1c34983156c10ea18000139c047dcb9fd50c1f277d1095d0e84eaa13768057bab217d27a4fa49948a1d40ca188aa083ac415040008509d082289508009a30ea9d4d49fb3567f58f, 0x84517a3323798d4402b2529de919329cc4c0aca3b0be493290dd8007d8cf9410000f9380a9b973fa8c94142250c274dd815577499f633e3fa002b62a5222aec004e072e54cfea32026e6d4352602a2c9430003fb380a9b97, 0xa2116a7001aadd0beb1c2b59a18543000015380a9b9723e04e1d2323772804ed99ad63745959b990bdc0aa1fad8e65810280c527a1928138718cdd8009c0e5ca9a323fa1f2570138746ed7b81550549ab62a5990aedffa95, 0x45b251762f40006ecfece00270e95eca0a4c0c40d4d2a753f49453f400b5116c945d8af40030f8384356a0000146ec3e4e02a647c09c3aad6374920b2b368040aa1fad8e65432d105094410cd2882a5a64b7a0eeaf400094, 0x1f0a612fa35a00590159e36f4ed29d86c29e3e00000a9c10ea50200172b5caca10a88d8d9bacbb06166c2441ae497ce61cc0006ecfece02a6e5c09c3a57a2749252606206a6953a9fa4a29fd40400bd18941c12c92092000, 0x2a6e5d190b11620003e4e02a6e5c8f8138747f4dd9242143867a97d1290b410928a7f5029a0f85e8802cd9ce1f00000517d9eb0b69d4fe128086110e12153821d1ccb36ff176d7a5f6ebc88ac75bcd0aac5830b294620c32, 0xab80858ccb14035e0a780001404e1d03b2a647e4881546248c72820115570108696ce19474061b22a70c1acd9b32c0458cba50394000158740ecc51249a45f432b670c2394728004630ea9d4fd9fd63e4a2ec2480007c4e0, 0xa00a99b1b37a80b2e9a58303e544e62c446c73ab90010010997bbe66c896a219ce001089648e835c60ce60000270e98cbec816b1587a01310185c486544134ae1d3a8830ca7ea5f4e1324d71a3376000728138740ec1008a, 0x874b16e15c358208a19097966559e85830f8000a28138740ec00ce89fb4e8cc4e01ca53cbe9bb0da000054e02a6e5c8f8138741f07c03b28a2c4c50e529e6ec854f52fa2e61142da74004aca652513f8369974215129fd8f, 0x33c9613729530683e64dad4e720e39c770de3e1828e5000ab0c60f80012c2112f79fb4ea1d0651620c60b52465ca99f32919b512694258324021a01d81ca0017ba01874eb66427052b3185880061ee26a2b12440fb27ed3a, 0x1e2000aa8f11e20017ba0195d440e6cef5642fa4f49f49318652273503324c60000273808f9530033a0cc43a0765143687c61ee26a2b12440fb18cb971ca7341c14f0000297ba018750887429c1ca186aea5e0631066332e, 0xda51409c3a076006744fda746627015372e47d8cbec61e8043e14f3190887429c9603c463a8aaf00c6925808789d8788000270e81dce02a6515f600133047dcbce89fb4e98c98c1d0c3dc4d456248817b86d6563e878b41, 0x17d3aa75ced37600249a46a271acc60000a89dac044728b380f3c230774f0308fa9a5508189fc9ba46d53384a9b501ed53410151dacb3f4636226d1862a32a97e14f00015211c324ac9dac01e79ef1096db734bd61c7d000, 0x62dccfe11b7b452a9d2b69fa95e21a5f4e9154e70001001501dcd29bb51dacb3f54c8c66d14a2a32a97e14a0001942a44795d0ca11cd212b4ea6898c3773f66aa4d4ae7304a80098330935a4f8687300049348d44e4f4ef, 0x538aa438b7b2ae7f0000548470c82c86212b11ca2cae9c00ec3ecbd28ecf81241201095cc61bb4be6d42ece636a002c3c523760003298c376934e618c0000c42a44728b3801d9ce0fa51d649ce000152239459c10ca1183b, 0x6e6738220628d26d4fe4fd8d54e83394a54ce12a05343fb4a1d3cda30c546552fc12a0013b08b2101c4a8a363fa0002a423b00196a11ce0c51a4221fc6e711ca2cae9c10c81da575206326e94a54cf6aa901c11b6dc120e8, 0x4bd108a50000a89dac01e78462563186229ebb0a551085e3e84a8000a9348a55422940002a44728b3801d8312365283e94759252800145294f68fd1f894852800054314dcea114f0001513b58088e514f3c2329e1944ad42, 0x50e1bc7c1830f43e0005270f41e80007a61a1e8004268c4928dd800463244a283b9c162ac45899284f8d689529e6a0a549f16e6a9531b50001501d9e74ed6022394512a840d4b3f314529764d212a00219423a210bcdda56, 0x4632467ed3a8281a53bb088c26eed68250c419524c6d49f1ea3f2671f0000051450270e81d8019d13f69d1989c054c8f8f1922055189236ce6d60a0694eec22309bbb5a0947c0654923c40000a9fb4e8128622ad1ca3b0e8, 0x17cba15904f2b88d80000a95c924fe1a817cba1590512b88d80000a948a1c37ca15d0710324d93f80013b095b006a24fa493552926c9ac3580027ed3a875245188f8b156224a13e81e254a79a829527c5b9aa54c7380000a, 0x5253564613e5da0000543a845100f1a8a3ec999d7bfa466af400079184a400000a87544032b0369c6089f09796773486b8f4d60021d43228a0eea3a36a20195a742281e3e9240000150c8854ae35908a2f4ef39e8da4f9a8, 0x90eabc9d919a7ec3e6f38970e9ac0000a8750c8851450767385ccfda753812443c4d7491bf1825204f95eaed51545a49a523ed456bf86198e920002b33d2bb4005074a708e842ed9164fa462b34af1852527b90eacc00256, 0x7541e57b000014428a2c3a0767385ccfda75382192488cd1857b5100cac0c25a5660e0c6c044e4ed561489074900000537e520608f3b0700002a19145077380d643c3769ad2552490edf8371d820ebd8000548792501da4a, 0x4ef3821d0611f60c499a9a71ed1cf396341f0d5639d8ab1078998002153f69d43aa2019581c22096bd9913074ee12c0000a8c3440ff0659fb4ea1d03164565001d91b5a6f5254d98c46dd3b46a60e0000537e3040ac3b547, 0x33a0cc06d1e29213bc3a076514e710a17212e7ed3aa493755338433308899c607586aa39c6e49f1e583a6c826c782886f08e46e523cd3f046c004268f89b1360000c46ba3ea6760e000054229fb4ea6eb84a814d153524, 0x51a74a639bb07000009ce023ee5ca98019d0660368f1490428a2c3a0767385ccfda749dc8daf6266558cc861a7e07a9d88ba50a34e94c784d188dda458e646c0000a9c10ea11449514af4fb07971e4cc000139c047dcb953, 0x7f49981c0000153821d55d3ac7d886baf71e8d099bfa4cc748001e326722cf993e9184cc0006b3c729e459e426600000ce823718409ce023ee5ca99980da3c52410a28b0e81d9ce1733f69d0382ac66430d3f03d4ec45d28]
private def sub_c_0_5 : List Nat := [0x62841c4d4768e6ee1a9633b0b1e0f558070000052a68c11c8de2e86de11d0838938ad1ea91c500002800ce833046e330139c047dcb9530da3c52410a28b0e81d9ce1733f69d37e5ec0e224c403a42c4fb10d75ee3d1a1e3, 0x874ebdc7b470ec58e1e20f86ab1ec89d883d5612d88384ef38bb04b000028098019d13f69d1989c054dcb91f8740eca286d1e2428e70b949012c8dc612329264f9a80714926e9fa54ce12a0199a6871430d913343ec9b9bd, 0x1173574ce70789822286d0013f69d01a9baa98cd04ba8ad89f004b00002a700615ae0c67ed3a0353755319a7095029a5241730e825d4437aea94d4328787da73a014bc12c0000a61e1856b8319fb4e80d4dd54c669c2524, 0xa68a9a9243a420d8d9bb40044b5cde8315350ca1e5800eb39e22b8b4ea022221d81060000d4fda754921d41297a1f61300868e18ae6ad70780c622ce74c020c0000a0353f69d524875515b138921a881f04e38252f418c26, 0x354902586d106d86a3d442ad09a1a8f168e7601896383cb1eac04b0003c5800f100116d770e11e20000501a9fb4ea924e0874ea84195971ed1c188762c70f2134352ac762ac41e106000054e075420e7ed3a035375c2540, 0x9d13f69d4e0107348be81a08c20c00038026006744fda746627015372e47e1d04b214c65f630f6241f2a2b8944010472c22a3a1b6924fb8789d84180054b5095886d0013821d04baf566c5a347096000050b99fb4ea7043a, 0x9a40214595617205c6e0007aaab8830fd1722e4000407042e40000a07004c00ce89fb4e8cc4e02a6e5c8fc3a1072804ea1f1b8ff0abac71722d0438250c4164110085170480bbc8106000054d22faa1ab40b90000e009801, 0xac6ac45411b00002809ce02a60067419807020c70d2623e3746e56cad73f69d43a164396cdd5d2ac0a2190fb0015ae2cce0add66dfe0a862ae2958c221ca0000556cad73f69d4e08742750fb99b360a1432d104a18811432, 0xda2c47d80001420c70d2607004e701530033a0cc11f1ba37152d6cad70e9430fb236104cc861abab4c91cd71f6000054d15a255e7ed3a8745596eb959ab0c87fc0f092165ac43c41e7611393733200293bc526e00005422, 0x6c23ec2cac96281f400800014c599d0fb0007a4338dc001600f68311060001c0130033a27ed3a331380a991f106386930dd1b83ee6904608c000418e1a4c0e009ce02a60067419823e3746e2a58743edc4d7caba195cac22, 0x1f61646e314070000008138ce51d6b8dc00002aa2d445941180000a0270e800c4733c035841531f616564b140fa0e00000a0270ea701530033a0cc4fda740e0232311f1622c4c948644f8058831b903e69384a8537a50526, 0x270e800dbe88e3e528999b80428e28000b21103144181a9c8114455160f0cc8000270e81c44100311e19230b7c3e4230fb078a2c6e0620c208a40b57236370005522eefb1fb90a236000050461b8c506e00001404c1c046, 0x82716151d27520e00023d8ff201329d20000062c83808204e1d5be1b95e87c8b42a766da39c500004e1d001b7c3e406c3772ef0ec95991f03700000a0270e800c470710c86e00d02b0e1841532463ece2b145921f41c000, 0x92604e1d4478bb6f87cc5b01a046154673a41893212738a43289cb0a6899685bed1e6546b5d6c44efadfe57a790a11aeacd41e23c602a6b23602a435937a4f936000a814fdc21291352c0e28000270e800dbe88e3e62c838, 0x40aa8ccf4b5246811c420500005c8fc59a2094edf0f6a513695312571081102a0140a0022cd104a648c92c5024a0000b91f8b344129dbe88f08e1938b8a048d023881e74d2a053f7084a44d4b02520000503800316668d10, 0xa68bd8000010270ea1bb9157a000a98018b344009c3ab7d11c7c86238b4d0798b217605443a9a00004e1d001b7c9b2cdb9707116649c471f266289b577ee8154680025205c8fc59a2094e23c5db7c7169a1711e65457e4aa, 0x60e2d9aa82216c0001615a386c1e208490eb1153aca73c9015023d497a6d1f2b070009c11827291aaa0f3307000029cb8138740047cc47535036745beb36ff0a9c599a344249c5daf421c30cd57004f85b8a87095aea00e3, 0x78ee11964a54df1155403c0d6f5a53c0961a001085442b55a1fe59f9ea2d070a2888ea9c1582c20722e4633260e001085442b559ab40a67f8706cfc939ea2d0e18e14508ce238f354f4d01582ca8122d993ba8a7232cd9f3, 0x66e56ab356814c2d9c93074ecc347ccf59c0386d5d9b23f5ca649ffaac8057ba9646f27a20a800b318a15a5c16c0005b30772455294210a88cdcad568129599fe0b43ca70c70a282fc8ce23c5d1e6a9e9a02b05840ea00af, 0x14ff0530b658ee48aa5284215119b95aacd5a0c1a80168794e18e14505f919c471e74d0704b02d2f044c0867967940000a421510ad094acc3e410cf59c03858b5abae52f664a015eef514b23402f30e0d28000002908544, 0x1f316dfe28d53503613ce84170495ed7a5ec842a20ae72ab1c5b06154e7061954283e0ad769c10000290854466e56ab356814cff0aa52816cb1cf2d9f9ea2d0e18e1450388bf23388e3ce9a0e09605a5e089810cf2c5b000, 0x8b34424981387511e2ea015ef1462826f4bd22e89b8016e1e0000018b344009c3a88f176df45b0709b08f9c1214105138dd2a25c69a540a7e4959587e403146280780eeb901c0000149b1cb91f0700062cd100270eadf447, 0x327064da492cf1cddfa210f0000098018b34421d4478bb16d139512e34d2a053f25054dcba4f2d71e9e01c13820007aa263820000501387400623c2723f6f87cac1656a9c1582c0f0d9dab998044b4c624371f01e000001, 0x62cd100270ea23c5da80e104d4b05386965517138b345249678e71863b8b70df3550986115e000a9b970700062cd100270ea23c5d1f316c8504144e544a31719b2a9a9a08ba807169453f15e4a0928782c6d5ccc00c, 0x36f87c861aba0e491b672882bedcacf07200149cbf3942be6c8af0014b8e58af0000040c80c8b344009c3a88f1762dd4038ae121389a960a70d2caa2e22bd5f49b8f51ba3f16b4ce0d63312516e185d601900147d85125, 0x8756f87ccd5700e56390af42103c2387a08e00026bbe15e00009c3a00311e2ec59a211b924c7a2a60669a0f301882c3c397071346df0f981b09e3f4124ceaf6331e80f20e66a95616ed65532e00720001a95323e0e009c3a, 0x2d09241c86208e81656bf7aba48db39254632203b07959b679085444ed5441c8000141e0a9813874006239255cc6f61c30824a00005013874006df4471f27a1992774216296687924a0000500101854dcbc599a344249813, 0x1f281656bf7aba48db3847a8b511668d00000289191f6ce04c00c599a335430a312a6e5c23acd188d89c48d044011c0021015cf31b1b6265211c0000a0270e800c472a60669a0f38b34422e97101882c3c39723f6f87cc6e, 0x8b682c06019a683cc1cabe493184238b74ee4f95358a0f2b81ac8190000283c15372e47c00c599a204e1d5be88e3e518cd50c234206c12aba48c6b36708f516a22cd08e0000501300316668cd50c28c43c15372e47e1d5be, 0x2c297602a8c240cba244997110688a0390000062cc930270eadf4471f2e5c3c01933144e06bf740a0640007872e0062ccd10270eadf4471f206532ce89ab035fb86225228c0c8000f054c1c0018b344009c3a88f176df0f9, 0x51721a371d14e293d284a69721ac352a803200005265b229dd531bd11f516a22cd08e00009c3a032748861980036f87cc5b8b311e15127960fb4a8a277ee0400880e7c93905f4eb9db3c2791c5a683ce49d1376ae2d2b445, 0x85474893ba996089df695107200000c599a34424981387511e2edbe1f316c0c81001a03808be485519ce94e40c449ccc10ca262fa58265a2942e75bed9da546782279e4fdcac0398830c9183de4bc11d2aa03a994597ccf4, 0x67a9785180003204e1d0011f20e43c3c3b2482e09b9788f0de1c3910f80000c8392a647c09c3a0023e62c90a0821e2741980f90dc7c0780000641c95323e04e1d0011f2a099f0156ce48c3c0000270e800dbe88e3e62dc59, 0xb7ca403b48786482ca9cc423e0e223c5d6fc760838740dd2393593e8c20e00000a0f80040c8390270e87c8787876490595398847e23c5db7d164ab061aba48eda37e98e75ac8c219b3516a227d116b355a19ea5058e208c0, 0x88e3e5cb838260a685dc0d5ec6601c00001454c8f813874006df0190775e9fe4478ba3e62c8b478764a6c19d0c255cab2c78641641c0000320e5cb9530f01f01c2dfa560640000a0320e409c3a0023e43c3c3b240305187c, 0xb7d11ec0387a821e00000a0270e800c470710a8e912796116649d130c56f80c83baf40e4982841f34405dacd1814a045d3b218661fb88f70899107d144cb19e2e847a99184b21e93defe0238000270e80c83b003166885be, 0x320ec00dbe8b20e0068151b82c89803800002809c3a00316e23c5d0322e29a03b8b344249dbe1f35e81c42a3a40e43126433043289927260fde580bb508b350788f180e12940f608f602a4078a82f24ab83800004e1d001, 0x1f311edf45d9274400c83b1714d01c10a08289eb59512e26581c91f2a611eb64d85fc1e02cd138830c9181560784a1518010015b988afb0f000009c3a00316e2c83844e545f6cb00320ee23c91870c209937f08e00009c3a, 0x2772e9a01f32c0640c8000155ae0e2fea2094eb74dc0f004ce181925a064004d19ab24e89b842654412995626a9dc0c8174102481a0061de165458190000054bb684a26d17201900108e19059026000050138740062cc5b, 0x7244fc5bbc407200000d104a61048545b1f36fa2ea272a20e11ec2a8ce18970838000006b595783944129cd10325c69a54017172e9fb8424d08e1901e026184514d57244fc5bbc40700000556e7db2c2b5c1ca2094d7f4dc, 0x918aa9f908497b078b4b753901a000001014498311c34fa4b43f5c04a21758b08497ab54340cb6ae11c118470007ddaf0470014400c9710320000090a9c01044e9262af44129cd1a69502e5d3f70908e1901303c18550cd5, 0x85c1a0ee9df04a5580c8002bf5481a3570d00000090a0820e27041cad60e40c9515f92a91389d24d44129cd10c335423c3c0d0cca0784700002800c932153802089d24c18689d109a3355c00624a70c809c3c4aea853b548, 0xbb21e078000004850389c01044e926a2094e68819a741e030cfd9fd3548b58f7090c809d404aeb60d10840320021186808e0966a8780000293ba7d62e11c000012155ac1c4e00822749341ca2094c1c8192a289c23c23, 0xa2094c09bec2ae62020cd19aa0942d07c9a689d4135711a544a38607db546581320f8000053004ed22c39c454609d62a87c000004850389c01044e926a2094e688199a534c3c047b973544b0612690ba9fa9706882218019, 0x2ae42820c1ca2094e498389c027493019a4c6207db0f7d804dc4a200f811e695246009d847d13146d5c1141e12f2cc39bdd0320003103485d546098a300149a7006104b70a1735711a51d3255111e0027009d21549987b89, 0x8ce2c800001014fb65829cad655e0e2530b6188300345fc8f54bb682e35b89a4bd0faab571b16206e4aa2ba1536ac4478000140068825308242a2dce013a4982d862068a84e9afea4cda01c07c00057e174120700000080a, 0x4ed4a6a8c8b97a0ade83a11b41f00000101442820c1ca2094c0cd8086d09c3e45d87f3804ea77268498d705b0682894b9d3a4cbf80c80000206613c36a2094ec010a0830726907ca4889ca888f5c22c9cc9260f80027023d, 0xf10961a317a015146842e3be96a8f435a92358004fc84b3f8680000020283c1262af070c430f6003ed8bb894ee3fe6a8250b41f047c8b4ed23cf81480794a6263fe7a30243e0000900add0bfe1b423c0005b0c00d247bfb, 0x89805c19aa677071c6e000003380931578381e03e526ad75b86b2771fe4d06e4d5a7e28812d40725479d0d4571240d102d80f800000ce0adc498abc1c4ee3fc9a4d5a7e1841285aa80a5d1dd1e02e0ce94b897703700000a, 0x6a144c3018ea9d1a93e90c000e48e9d104a711e574e04a534649ba1a3cfc88182404b2328acd570145cc61df7d109924a769144300056e2af0707fba11b947812cd54eecca1e40f1b800005001a8ae258b33297b0266ab68, 0x92645a89c5e48d1c231a4d2400e63cb522e230e550c3000ab0b6920000006935109a442a7004113a4992986104a63a119f28d432c1ccaa2e24580000a3a6bf8b71a5a2094e23d269c0948abc935aa210b1b1621952558c3c, 0x13a1f2694e024d2b8abc1c14474dc92fea4d5b86e10ca8ae258b2c497ada01a0c3562e86c99038129d956c4c8d524231971b58864c61851b80028825388f4984ecd192630e6a98ea9c30c0016e34a42a8825388f3829356e, 0x6bef3c8b00000242a8825388f382b756b9a41044e926b84574b711634a43000001215382b756ba213482089d24c55d29cd19aa16ae115d433186352f80720e4000010c40d1b40380700000080aa2042a688414a606623a52, 0x6800881c80000255c0cd4571242a8825388f382b749308307268a5213a1f1620dc072432899167015ae6912618718c9003900004d3b13238709a5812d3be32ee01f24a24800016e34b44129c479c0b112308593cd4477324, 0x8d518cbe2469aa430650008e51c54410c218002975353dc4300054571288288253027344128229aad004bcb3afaf41008494e110461800003514abb894403728810a9a21052981988e9484e87c9a53809356badc0e01ca82, 0x4a64280cc479c01044e9261b804e68a520f9348abc1ca8ae256222007349a6eb0054ce12a0534186cf8651e00b618051b404ed240819f3af8f997b83900144129c47a4d381624d167c234a3bcc088750f95519b43293b4aa, 0x6160881c00000228cd2d6ead649a0e05c6a0d4c2c05c0000060e0ca34b5b92992602734a4c963516d403a5130b8866351c325b7002e0000b816289ca50bc1700056b056b72460dd20632800001aa41f5b40a300000405510, 0xa810ba9a039a4d3744698861efb209aa67127c9e64da11f4a65848b7704c81e48f03200269157ad75b885bff30b4a41c8000023728810a9a21052981988e9484e87c9a53809315783924c1c81da4c5bab5838146171588fe, 0x202a882530833448541c032dfd75d4558027692c5b1f311e2ed6b44e2e0a8d3403e658b8aa65fc04cde4d50c2c451e8190000048504183944129cd12ae06623a529c02749307c9a4370098381fe9dc9a4d5a7e1841285a, 0xb80009687c140000e98da656e204c07c0010d98e19e07910545a5e17a0b2528390b8000b82c2b7a505b0039000004055104a60641d8412148f623c2a0c4afc5945b44e5462ec0b9c4658b8958a50119650a0712f301c000, 0x88f0a8312bf5d60447cc32b00ed52b0ba26507960ad5140fc881b89916ab5990ca00002800d34a814fc59d2803ce1129a3d4cb11e1506257ebace90118ba3e60585c26572e193b50922ea0f35d1400ac5bbc49e91853dc84, 0xb80000080aa2094e2da272a2fb6584478ba3e40c83b0833464990a02003808be447b0a8e90b29c818a89a64a162f975a659d73b6784f20714d2a053f0b832ae593437b186a29bbb3d5241c00000202a9a540a7e2ce9423d, 0x54d4d0458b7a50ab46c8ca000004054d1a2094c0c83b08242a058380b8afc30cd592744e2da272a311e2e8f9a8ae2510332938e55609714ae74d568dc00002929c478bac7ee5d342e2c3d7f57d194000051635ab515c4ac4, 0x4c02f46a03917a00000a9c88e3e6195800261d4992bf88a58c988d36cecae280bd1a60000080a07144129c5b44e545f6cb053911e2e8412140641dc0b9a324c2e2bf0c218a89cd584e4c8654321b80756aa9b28c5c4f04d9, 0x17a00293bbc19400000838a2094e238f90824280c83b8163285ed45712b11102bf54e1881135717a000008ca07144129c5b44e545f6cb088f1747c8190761048501d28c5c66cd341174a069dcb86d09ccf03c0b710545abf, 0x25ab081185f6c017c002a00be17c0000a0020e2882538b689ca8bed96111e2e8f90824280c83b817346498bd5d6b0030862089515c4d139aae5613d11702b11104e366405dab97170a77e9a1691955013b53f91840c9fa8b, 0x268ac469abf2c6171538750e60b220adc9164bc3e31f03a000055102e294c340602bb19a2f1df48b1d23a87049259c698d300147d860d30000068825384711c7cc0b9a3515c4ac457e1a0120259aae558f9df1880181a381, 0x7020d21542758938c2f8176ae518b886170a448124d9a69355cab922d2c42a03328409da462573aea2c0e800014006882538b689ca8bed960a7223c5d1f21048501907702c1c0bd84617d6001d2e34d2a05cba7f0da13d9e, 0x81662187b89440b145738166f38c0bacb42262a6919770a44809a0154d2f419b35a274553bd8f4e0e421a0d08830b89fa08a7e0e00000a002104855104a60641dc0b9a316c7cc478ba89ca8bed9600750854415c2a575ac0, 0x8681f12d01f889130a88c94c4bf04dad995432e6a8330bca5d0093faf81780051f5fe1f0000014a708d1003b70338c1a017315348cbb8585ca9819d139aa0153ba088694fd2d13f89817c0000a5fcb04e985c0000052983b, 0xc327128cd58829dec7a701a0806690c49c6b089681d0014412983b81662187b8944124c1c05c7d8b166885f0bc30d9f15f038178000014a708c1d98a9a465e6caa61174a02f2772693554b8330bc0000500185cc0211c25, 0x8690fc819f34a55f1f32f70700013ba53b7d4981dcdd54ce12a05340705f230a493f527c809a807000005277a2a4328bbe84926aa453200de0e0000412154412981907702e68c9303b380a298861eb15c4a200701702f013, 0x4a60eedf4e0817498c430f712881f62c59c62b82e013186cf8469e028ed01e602ca52110ea1f2aa20e0c2bed9604ca4785b078d5de82528126341c0005634412983bb7d49a701e0680c3dc4c934ee32e5829c26469655038, 0x9b222e942a6a2094c3c4e0076c3d800334ee32c3e4b003ea72551a50b8001534e0a2094c1db0f712b16059889a33541985a0b8f302f1d40660026cbccaa34a53b2ab91eac0e498d0bc002704bd28eaadc952939a17000510, 0x596b04e981d00042a880414a60641dc0b03b6fa934e0310c3dc4a2007062a69197066b2d609d3032000054d91174a2882530f00ee7040b310c3dc4a200b82b99baee4220cd008cb4e12c22aa9c192695a5caa3000cc0000a, 0x86d115378bd000028008318b338187d45624e25103ec3a6ac06d550afa780893d0a521715885e2df0ac7429c650cb92c19089217c002f74ec9ba13c3646f05e6485e0008041885c87354e209a352d3242e00013354c2e000, 0x186311a58f02eacad414117e569e201940be00000c599c0c3ea2b1271288018d5a0bed01f62f70b82f461b5784eca14e13282344461800002028fa05e5ee8060bc3e992d814b0c588296215a644aabcda60ae2f283c61800, 0x3ac4040000170205de84bd390dec808003910269dbe64523700000a002f4155017702ac6a11344e2e306a0003648a69d8d3000caead5a76816e1f944018a000a1440680fc8618008b338187d45624e25103ec0635682fb40, 0x440076be8c46963c1958c318af6cba96042217df634050504481bf2b70c4d4e44b8932c1f69511a6f98ec40985c35254a582023140000a960fb4a890a1b8aa880b324ec6154c9d63b11a080800960fb480ab1a849de34985, 0x114085ab4b11a80000510a0331644ece061f51589389440076be8c4422d2c781757b6314c508a042195ab27740418532d9137ac1a6caa697a22c0fbd05554a06a0cb69a314004db434350000198b22767010a61f51589389, 0x2400017bc599c0c3ea2b127128800e85f22c74ea81e06564b9415bd626d6c8b000014bde6429598c805104599c0d2da01952076e2941012824ba5843962632ce1daf216458002604bd1a48580070aba40bcbd47c4040010a, 0x2a2cce061f515893894400742fcc8402bdd4acc60ee8dd90916240d01c31033e665480974a504b86343922c00000c599c0c3ea2b127128800e85f9908057ba9598c1dd90bec3a6ac2a82ea25d0e4e1a7025e31885b27, 0xae18c599c0c3ea2b127128802fac59c7608112b111afec808000140662cce013a42987d45624e251001d0be31500af71a932190a9546f3183b9169ccac259c0970c650ca9a5698fc88097425d0e5899c34e16bc858c5, 0x27c1782f0000bdb302f0000ac1610389512e6912500160eac4599c0c3ea2b12712882ba02b05910080920188d2c78160b70cae54103952a58fac052020010082b86310016558990a5537cc66f12599954292079e2f920, 0x15166703a17fcadc570175dcfed3b02484449c0000a47ebb8f39e98764080000a2140662c89d20360eac4e061f5158938944031108b4b1e0cac92ba120534810b003ce7a61d8f0000429ab58c2056a417a958ad15538102, 0x624e25101d356036ab5bd00bf60d608f00000662cce013a42987b89a8ac4862d831e0ac06d3d018a0000c8c5b075622cce013a42987b89624404c50f05ee35162d8202640a693569623c00010224e0ae18c4b7cc7cc81000, 0x7aeac481392186e849711640235264282642a5608a3798c6503bb86186001dec0822c000628198b33804e90a61ee26a28fb0bef5db48f0624882be2015ee3508b4c825cd0190a952e88de634090ef398810008b338187d45, 0x47e9dc47ba16f10c62582c4ec7ce4705f0011667056e7aeaed588227423500010a0331644e8c51e030c80ce061ee26a2b120be5086a3697ae4b9dec080be000850198b2274628f09c0c3ea2b12712881f60fb0bf5b1b4d6e, 0x7ae881589113fc09461ac162ce4a5eba17e440e04c49896a66692768d21c5991c89201c400389a8b60a2caa52af5b2b5d831a830c0000a0331644ece0214c3d89545712314780c3b064042fac5838b8ac10131a806a69317, 0xb03c000001015165529579c15bab656b146afc388c547eac47fc228624542c0841a8c5aa48710000294ca5437718a432781a8000054599c15bab58a36162a0f88c5000004054599c028d5f9f4b04a94abd6ead95aea2b89, 0xa7e57d041010000064c90137cd5d4593fa7f50631c6a10a92d2bb4f64f1d0678cf0010ba2613f4af4fe355412020012a0d78de9f93c4861ae00144a8f20235e5f3432d435c0052a1ae35c002ba3c44040000aa8b525668d4, 0x1fb4c5930d4001164a2d2654a55eb60cf18b515c4bd719e00005431845164a2d260e3382b72a5ad95ac51a3f1fe3c1ebb8959a454fa0240b1264420dd3e2351550d719e406a0d3f27f131459be19e00005c6a042a2c9fa57, 0x172000450214eee346180000202ab645954a55d588c5a8ae25100719c15b851d82186e7cff02404a0861586d1623107957c0ba08dadc052060c9b44bd1a8aa9990320014a8120258450b129c2b0c51a53b468336ab95a906, 0x402bdc9738843130d1ba5e99219537821216cc86a00000202a15c5928b49867832ad8a94abab118b515c4a200e3382b756b7ac05db40b941e9d86680ba680859928a1884b6be3db742fc881c498965c4c29d68d2960dbbf3, 0x91c9d85c8000020280cc590bf498a290a9c12f5b456c13aa94ab8cf562316a2b894401c6b5b92742fca04c4089235e25a9925c0846686d6654d09a28a2e23c902151642e306e2719523740042f60635c005452aee251057c, 0x441382b756b6d0a5e004bd8242e54520f1884b6be2767b6e84ea90389312cb89853ad1a52c1b77e6374000010330ac854590be5169356c13aa94ab8cf562315c4871ad73805ccbd6d005c6a39274240e048dd05849599378, 0xa8ae251007197ada00b8d47e440e204491af12c970210dacc89a53fa814d0b895130a3712b0741623c9023217192a5388b9000004050198b22748505f28b49952d6c2ae33d588c57121c46186d2694fea0534664e3419545, 0xadc774ea9d08811253b26e7cc3ca25903af83502f2220bc000054097cc515c6ce021549ab71712a23705ec8f0a475a44bac0a329182d051e40000090a0331642f945a4d5b2b589d54a33d589579c15b85cabba52e86158c5, 0x1514abb894415f06a2f740c4b9958d4001514abb8944112e21bf24e29d2be4c61fa000c2bb803e3c80000a2140662c85f28b49ab609d54a55c67ab118ae26a2ce01ba05deb0b90e230e014090da4d29fd40a68cc819220, 0xa4c33c1956c54a55d588c571351438ce0add5ac518c30dacc89a38da7f5029a0dd02ef5a014091721795dd291e4744161a05333655327603e545170fd1a8fca204497cc7205e852912924f5ca4202148004ce756e90b2901, 0x20675d2bd7c6568182f0000031262cd2628a42a704bd6d1026b585e8942e6485ab3872a65420452c7d60285e00002a1a449881164a290aa4d5aeac0dc55a544b88b900002a7082c920a653b05e000028850198b22742f945, 0x4029c036800015024850198b217ca2d26ad82755295719eac462d45712882b585e11efcab057c5ef3209726e6425d02f0000144280cc590be5144ed26ad8a94ab8cf562315c486d0a5514194e097a6f5100a38811249705e, 0xdb5f100af725cddd9588846f31a648770bc0000510355556092c908009dad6a0f0da000050522140662c85f28b49ab609d54a55c67ab118b515c4a200e35adeb05e1145081092e016e353b06db264942f000656e20624c3, 0xad8a96b71570e233d588c5a8ae25100320a4179d0b92a535f1cfa015ef6b49720f4ec9b805a3798c08664c020ee05dbbb6897a0c8000010a44280cc5913a17ca2d2619e0cab62a52aeac462d457128827056e0bc05db44bd, 0x1475ba8845a13b2457d065064c9566a8619c108002530a852c19000002028850198b33804e8324a73e82a14b0840683d8a384567e18c0b57f5ad52d6e18a4542c0ff1083c18b019000028008198b22767010a0be5169356b, 0xa21582c9c4a05817c000010332441910aa50c9c4581ea761780000a0021080ca31a212441900bb136a53b10a01a06851d6b8b42757d0152aeac4995cb25d2c29a07e196f6e943a11ed581938d70a40000080a2140640681a, 0x6ec1080000a00206405d890854422d09d2140340d0a34635ba48afa0cac2029369380178528cbad69d93b85f0650ace820202add0da5a977ae49d09e37464505636b0da8113815f52f104df13f8681080054a65e1b40000a, 0xa695029fb8427e32220c494e04f65407e00002a2c8199220c9079bb84d60a410ca1dc8a5dc8716ca1ec005357e01c40000a85657ce806d000054069b497a05d023d80be002c48830a40000081901a42805b080a4dd0214bd, 0xd6139d1d58b261a80000a03d4fdc90699220cad5a314ee9c0442aaab12a42708f1100015c24411e000273f609c000818887b2a2d48a92950220004db436220003920d3244195ab4629de9da1d1174a065cb053869655171, 0x8a51551a06b09ce8eac5930d40000080a03324419231084429710524ef401bf82101add0a3c140be1b46801577b2f5bb3923a71644e87d64a1a6d59b40f704c3f01ea7f5029a1712a2bf114caa86a32e9408b11114a2a86a, 0x6ff1644e80d6e81f4a38210d549a09b3e84c7429242b1a01a8000010144280c80d6e92f5bb3923a6dfe2c89d0fac9648832084b8829069b5705118a77a00054da147042ef42f86d1a01a852d281173669d9082a28a61a888, 0x1a1f65e8429220c8854238641495fb160b22200000a0021080cc910648c40690a6feb89ba4590a40843e89d0d2c94352100fd62d1006a0011668715b2a8ce29450f14a1f80000101406648832084429710528288c53bd00, 0xf63405c80013a0640687d97b244352b12ae1081910a421639103556b104847c2386414aa15c3a4c23c000199221a9589570848c53bc1467909a3152407af58771227faf3c4788f0014e04788f000ae8cf88f00000405019, 0x331644e88809c0866922d09c0000506a0332462c89d1101a4994b00656ae0a2314ef4000a80d3681f4a3cbd56255c8508f17360a94a2c59a83c65c13a5149845d6b09ce86ac59309c0000501901a51e4883273e5be0942b, 0x8b316e23c3844e4c8a8cb07da2200006a0332441904e11116e23c3844e4c8a8cb07da138000010141382081901a1f4a386a0852441910a13a2215fc140d28b4994d296023df695144ec021352682417c8895f08822000042, 0x9a41398a06a1102755895746203485276b1309a1a88fadc28db4017172840619d8a3c444658440bc30c0010aad62200cc9156255c193a1516e4824aa1186001eb4028122e40000aa4d375802a62a936a9408f00006648832, 0x1f7498650000141a84409d09c1080cc910641058a0c39604c834d8a0269487daf4a4d348870c3000028270416281a84409d084066488327da54513af49a430c3492c0274987d8c300002800842033244190417da54513af4, 0x93e2bdf53650ae002159f23a033c00001014108618194621383508813a32ac4a779229da130579a44ca5843556255c1900d214c5047d82adcda00b8b9420e7cb79df8563e0670000152441906910708e190786281666910e, 0x19c15e0b03154d1166d25ba50dd445857000004050421860651884e0d42204e8cab129de48a7684c15e69132960fb6e5d3486aac4ab83201a42ab70a36d005c5ca1018a32cb652819ea99c208bb228229dc6137a92511d82, 0x9220c91881501a4293bd000d36ad1693204305818cb054d1626d0af178cc1b00b919c0029b0b91720015e1051720029408ba774f6128d064e7ca740af0000046186a110274270420332441910a1949dac493284d0d6d5cb0]
private def sub_c_0_6 : List Nat := [0x9a48a69d88ba5032daa8c5420882012d50443500000a9220c918d88b1325211c320a44b207b149a488009d3a5ab3f466a575b03340000a0d42204e84e08406648832a4c338293141f604c670000ae10a920c30d42204e819, 0x187608210d40421a8ab84e110274670cd0d20348536802e28eb756b56360c6e58d73ee84110dc000d54628224210086e00000202835019922108ab84e110274670cd0d24ca583ed2a20348536802e28c2b8c35628c58a22d, 0x110274670cd0d372d18a7701a429b40171475b861c915620cac10dc0f6d54628244210ad104021f0904eb8af0000280cc910d24ca584144629de8008813aac4ab832215634658cf2dee7c578f80f677c3d80000206648832, 0xf633e9422f1174ec27000002028578421a80843501992255c2708813a338668692652c1f69518288c53b80d214da00b8a3adc15d58acd6aa842d6c027ad1899e24a07a891149bf0e215c000010141086a0210321a8ab84e, 0xb98c224b8691064fac543792908e5709d81eb0093157026188308a25ab18dc9499108ff8819a23187c692361084000050420332441923101a4283515709c2204e8c319d5b8518cd4ef05034932960350108af37a15ec68cb, 0x82815edf52601a429773002af72c99210b1cb12d74b00ca23c35000033244195bea4c1081da3101a429844970d26b49f58a84653db085700006648832b7c1088558a8466d5b992409c0000080a0332441923101a4282104e, 0x760540690a2644b994330178288000010ae20db61571060000080a0332441904e0d36ae22d580af6fa93042076034852c4440ca14e13234ad32cb883001244195be11a820ee8f80f6000050199220c91884e4ef40068069, 0xb56186c8265144bccdec13006000050199220c91884e4ef4006806982815edf5260840ec0a80d84d0d4350410636aead00388b04e6ed5852296dc24404381ec41a1014565ec9ba6966d00f1c4852800c0000103324419042, 0x70ad321dd0f61ec0000101415ecb8420a96f8a281909d05118a770760360988d6aedb0b1a1068164c3d800014150c555a5dc1a800001014064270698288c53bd000af244195bea4c1081d80d1a000cc5373a4944032da9, 0x1060001202500c0180000a46365d7f2cb42162d1007b000004050420a96f8a281909d05034a314ee0ec06c9100615c8542bb57116ac5970d41ed79860048d5cb1b400fd64c350002141080c84e8281a82a0699236ae22d58, 0x5d6152df1450768c4068038c4914d5c9e3f020c1a0608d62bd2607d28f1eee12688f81800054f15e2bc000407b82bc000010141082a5be0d44280c84e8281057746248b278771f83566297583b01a00c0308d6ae1f4bbbcd, 0xd40000080a084152df14503213a0a2314ee0ec0681500615c8506aa20105772c031489e9215184b0d03d86082677d2d08d6d88403e196a50e94529e02ea4de240496971046306000000405042214064274140d41057718a, 0x1a0540190a0d410615dab4c8775ab8a2179102d4b606608945cd248b01a80001909c1a6488602652c021054b7c5141d80d0064283542bb56990eec456af560b181d0d4001f6951084152df01909d05034803a2089c47973, 0x960fb4a88420a800c3542e44f6ae22d58856629589570760342ba55522d5c3e2c44201f00000a084152df14503213a0a00d060e90f007c0001082a00309c0643518a2c5348b986a00006427069922180994140841501da31, 0x5636f8a2a314ee0ec06815a490962c07c67876c4bcb36c0a505e4480bcd606585e000064270699221082a0602652c1f69510061aa17227b566295883b4620340a90a0f910097330178179aa8cb0f80000c84e0d324430132, 0x46215034c14b7c15c18b7385c808b9aee11e4ca58003000064274140d28c53b8420a9244018570c055c994b07da5443546285c6ad122270bc00a62a290e215c0001909c1a6488420a8180994b07da5440186a85c89ed598a, 0x3b215c00132ac21a42f0000150ba11831b7d498018054621a60a27d5dc3c48ea10857330ee85700002800d269413820980308c56572a106d93301a20804809402805000bf0d2951538fb65804e0000288501908413801c91, 0xaac16224b4c1b215c0000a4a708c18dbea4d2827000385c15cb98460c0565083370d44757140b0702a4cbacb06615c0042e8470ace114c0d4000050aea56b28300004a708c18dbea4d282700039a5375c20572ae17a48d2b, 0x8cb5d7294714400005001b068400f084152d8c3e36227f55a248581060029abe70f80000500109c94e11831b7d49a504e00072c25529c0aedcd29200a488b615d3f7081183001e1664780fb171f74a108534b06cdc663b6, 0x86877d2d4cc31265e7a833172000054e000749a500602b28426884612cb50512779eb3566602512c000274230636fa934a09c000db9a524008b44b42ba7e1183027723c3ed083371062882c431892d30a41831060000080a, 0x8460c6df5269413800188385c5cc350460c02585c81d58ab967ac13066000053ed2a226c4b4e000749a500602b284268846a689dcc24d5a500966d4cc9eb02c198a903a0740000a00694edf4e0941498300462b28419bc25, 0x2029729a728e15c0000a09c005084133ba77d72b6c0c4186a901c2ad089a429c306aa5bd8330000c529dbea4d2827000384615c19cd2a49376173841061800280500149129dbe0d305047883000004050577da5444da53, 0x6118aca109980ce130570480213b1548454a26d4b023ab881c008000110310610486ba318084ee23d2318c8bc75cf38979672d804000049088f388f97af484bcb611e0000084e844db0fed520394a1a44da5392c047800, 0xb126b0650fb0fa51c2cac912c000ab860923621588e973823c004dd54d4926900506294edf526941380018080c12444185e9600200000a0636fa934a09c000c042310d30513e8f184c84019ccc01000005031a4d282574e0, 0x4bf5ca6488f00000edf4e09414981886008d0c83c0c36e60e00000a00201418a53b7d49a504e000734a924dd7095029a0088650f1b088f12c565084cc1866b21cd460715591b0240100007d8a20b230c002538790ca70491, 0x71402c7cd59a223db98574ae2581c000a7510e7ea718ab2e1310960014ea6a4fd9fd63e6acd1420cde2644988297e21a5a84c15cd705d4e49da64c222fc16180857000028300462b28419b8fb14430ec184435d106c2272, 0x9c000c188050114ea7ecfe0708c49258f6e6949002b6865252c4d3f27c95c0f44b11e200514481081f0028005ab56015b0e1440000553a9fa95c7d859092c503e4bd11e0000553a9fb3fa6a031b7d49a504e000611830159, 0xaac39a6981d03a00005277462119083379ab344401f62fd105a52306c7561658800009de6acd15ee022649a38d30da0b88000002a9d4e056d0ca11d8aa793f4301594ae7da21808070001b227446e0200000a4a76fa934a0, 0x941498028389c09dd188460c056508337100994ef4cc03a8057ba618b110cd1c3684f05e69c2e31a9680e80001400401a53b7d282930050709dd188469c0180aca1010077a663373ec5fa20b4a4609c5b1c435968452cd58, 0xa4d282700034e510447c918288b58426f14462846cc43c051cbabe21860ba52b96890e75da5602068b10836379855c47800602b30248ac76830c0042e2e62880000a9c0180acb8311e001009a34c33244000001400d29dbe, 0x869380ef25910023e2c26118c01061cc42eaf8856ca73e6d01cec48100000052530076fa5052600a0e2800d09c01183015962e8426618a85c0105c804000028e9ab01b4782620c30c0566e68c60008b45118a186000055be, 0x57013026000015400684e00eace85c9d33c0648464c4a50b583fb172b86285107f0015029189aa7f4f69d88c34c5d89aae911800005434596bf9081543ed4a1840d9440b58528b900094c0e803b7d282930050714006843f, 0x1940022c0b93b6318003605502b05c80002a94c01dbe94149802838a003421fc340fe9c847c415241fc00015071400680c39c1310babe218d0fe1a4458b01fcfa8ad8822e5da448680744f9ca70fe0005604c5982e40029e, 0xa4c0141c4e003b4006807f08c180ac80462e8419e1df66f0b8c534073b1200200010094c0e803b7d282930050714006843f8692440ac1445ac20510c30fe77e311ab18c9cad5c411941fc0000a92691689c728e29ec38320, 0x148c4301594201183f880a22b11649f404b3466a87f00002800b6262555a7a9f4100000052310c0118aca1066e07624499108d71b1b9dae440df93b37ba1fc0000a0021199bacb68138c11362aac0740000a00694edf4a0, 0x70bddee82293d27d1a2aa492ed2521815033242d00023e4d8b18ab6620e00000a00a94edf52694138001d3a07001212c309fa9dd188460c0565083370ff330400dba22b1165ac93e816e68c3689f1166a9a311e16802000, 0x934a924dd54c16a48a31b141a60a0836109dd804269608402f4cc0c00ccefccd008002aa3c33babcc30000002028024dd7095029a4d24a76fa934a09c000c230602b28419bccc03b1224c8846b8d8dceb62ae440df9556, 0x4a76293bd8f8280120b2a60b4342128a285677cef4622189142d00046201529d8a4ef052924263bf3347c05a000084ab833562e701980013e55cad95415c3aa9449134d36958cdf7f10581980001401529dbea4d28270003, 0xb258cf908f00078c4188300002ab05930bc0b041800680e7624080000029ce3b23c7121c934030564c2f02c0fe002529f53c929a459f33cf2382f00001400d29dbea4c01248805b141a419c140433802d0600b400118805, 0x2f08cdda05a0000040504e0090595302100a94edf52694138001c9102a8c6c5069828c213b8330b5332622103c051cbaae57c41fc40560b260b041b3f14b4a0844aa11f2951a0bd76816e94c0d066002621e04e031e20d02, 0x4a76fa700039414981990d50a55c0202100b55aaa05a3c165e623470260941116383c1d6ac05b88324e68c274e48d68acd5550e40ed9df8b109a9205a0000040510d50a55eab08069364e241630260899f3570b70da229a3, 0x440b009b5791616e1b44517a68cbc05e7c420c0000a0020120b2a604294edf52694000e7003321acfc2d19c50a55d87805988d1ebf9630fb548efd5984b186922492327ea1ac9f6da761afc1e6721d66d2fd0fe0000080a, 0xfe96e1346283a90cfd87c93c2bcd407c0010da229a32f08cdda07f00000405253b7d38001ca0a4c0cc86a852ae01010b3f82ca980285a3381fcf0080693580b1ac31060c0f9c34a4909a1e1d86ae96e22a304c71542d000, 0xa201a4d602c6b0da38830601f2bf9d80600000080a09c00d29dbe941498020211000167003321acfc2d13e69258da3d6050a55d618830607cca381caa82122430f82ce12a053454cd5c311f48467ca689649b53565517c, 0x50acfcab85a27c0c0e99e0988d1c3057f3be58eac84b83c7601648e06000129dbe9c05dc3eca0008086930039880ce0b3840eb562191932c812df0bf1a4812c0000101401010a53b7d49a500039c00cc86b3f0b44f942957, 0x8609dcebc328867d80408300013a6ac659a260da407f0000043ed526d81f000001014cf29d54415d3825ec133351a179a770450ca11ae93ed3f4818088861680043584c760258000140cc0202100a94edf5269413800190d, 0x45427c00001014b9441d54106001a390d11e0000081c28edb02d0000140041980482ca98108054a76fa934a09c000c1821015d512663370c020025d240b4db04181c0600000080a679381080aea881f1b62e50680961387f, 0x9487f1408c6201115fe8ca13e0015ca16194000aa8c618c0007a91018c000270806793804199a13e31acf07f4ee619accaa9b420c000806794e9b10db4548443fa014ee9ce11c439fa75c6300000202aaa513aad24db1557, 0x4a76fa500039c1498198040420c2a387c0b423d9bb621b68457b880999059c2540a68a9802cae1068aa9227613edb00b91281311064a750d6d804f8006c4cdc6d87c0b423d1550f422bde5e99a22427e2f4ef5642fa4fa49, 0x420c2a387c0b423d9b880999059530056c436d0889f3ce7a42e33c1df24e9207f97a66974d135ba0acebc8c0b80000080aa8e1f02d08f66ed886da11402201b62e506805eaa02584e4483fc093c911064a756c01fc00001, 0x6601010830a8f059c2540a68a9802ce00073319b87c1001684785c61f55aaa0227541fe4f49f13e20ecf24918c7f0e785c00013989b48306318001e73d23bc4f8003fe47ea907d6d81fc0000a00694edf4e094149819804, 0x8b528032b556b0778eb44a3ab0ace700500000d29dbe9c12829303300855c5752b50a0100000101494edf4a0a4c0cc0202106151e0b38400b3800185c420e26a0b3faad0da1385bb2eea84009f008000050014a76fa50526, 0xb4ae48d8e562e72c618a829654028002ae0128845aa4d2827001a0ca00d42a1015d245588056101a64a0fa00a000052310094422d4e0007282932854200682a065440b1002d8c2c462818a025a6184028000080682a510, 0x54ee6f01ea7e0c40000a0628c40ac910080682a5108b549a500033ce4fa4a59592f6a5b9dab3c62e4198000140100d054a2116a9358c315052ca8310012440201a0a9628a5373060000050040341528845aa4d38001957, 0x1f4c0c403f23040c40000403415032d1043d0aebc03300013802804a2116a934a09c006a48a31b980c034c1406260d0858b0f816910337690eeda618a44a0c40000a0094422d5260060c419b9c0341520a0a5b2b4a1b988b, 0xa4cc8aca0330000280083100a0100d054a2116a934a09c019401c328474f21cd8c2940c030a566e6c3eab2dba88622ddd81060000050050080682a5108b549a504e00ca00c18b896c551486a2066e8450083396308e1cd8c, 0x200c025100cb1680d4e0940150028310600ce15a1e404dccc5002aa955961a7db2858d9500200002800830062014025108b549a504e00ca186ab2c3066fb034b080660000080a0094422d4e000a0c432861aad3529d030, 0xab274cf00040ac0820a94d00b51d3eaf30c131c020000020280102058658c2b2a70560b0a6d103a67aa1b5490961d57986048710663c5e4e080652a473c6014000020a811aa255ca8e1b4020009c08f62ca53a2000c0000a, 0x98b5641ec8a0709fc838050010aec10240600c400001014119878190080940281a061006c1422064010000027ef3100e030000086ae094034000015100ac0812986800a0000080a00411aa230f032b0eb2163aa45dc2a1b1, 0x7a40cc000022bf3100e00500002800802033510230040ca94c10d4700ab0d79d5223677c199dd0b8010001569a30966aa770b80021595f3ba0cc0000a0ca085298319273442b005a273553ba7d7010fe13c363be16e13462, 0x661801897d0341a96518a16d67c7dc920080012985412818000001014012ab30f03344268cf54a601412cd54ee0cc1205c06600005001a2094d87cf5aac064ef8060680cc403d21092f5a4b6c4200cc0000203274d5837e, 0x88e0cce185b4781b46d0df51620c00459a2094edf4471f3041fc83c0da0022cd104a76fa238f9044bc206d290888b0af8174090682d80084f0d82d8330001501d831000064018042ae2b94280400000405002032c3c02556, 0xaea8cdda252a530bacc9df04a0902e0c900002801019062674abd647f9564419c3aea8cc4fa3c76808a94d99192000050027f8674abd59ac836acb5291bf6654582213e0000100a9ea08269c28add5ac5408f000028010f9, 0x3c712dda5754032ca4b10398c1b14a8330000080080a03201018bfc006674abd59ac966c478c90661592942e19457c1a18f6690a08e833000094121df0b83280000a00400c0c804062ff2cd99d2ae23c4fd64ab220ce18c9, 0x4ee7a52591a0ff22250c9e3f8a20020000020080500303201018d9b33a55c19a53065442115a00660000080a004064020317f800cce957ab3592cd8830670aec12deb07562d85a0048bbc2c569b33126200a80433483a234, 0x80527754f079d52aa27a501c90c8783104562700d41b00004d7e81a800002032ff1f5aa7066000050010040640180406366c19a10ad82baa20b60b41804a2c31693d410cd28567d2c159f0d4c5c1242731f18d9a346, 0x8f71f1340830011e63c2680660000500109c00802019006840575440f8b0d0715a66f1647cc47a21345140688bb55192825194e54710e39aa01a9a27763e0d2a017e6d94fdc24bd368269e94b09540cca306c891265fc806, 0x5e69f6a4d9e19a0000102b05911e2ec599a34407c8c9917354c720b3b123aa4a76b3c3240000a0020ac164471f29dd8fa7db3d09e1b5490eabce209df3b09c2334a594e78d318b9192000014d10061a2aa02519535419a4c, 0x8ba3e47f934b3d4fee5836a68a5c7183600000a89d14a16774c70cea1b532a746e4a09a63d8ce0000293b9bd8c29f662d9ea92338000020140041d9458b316c7cc4710734649803aacb0cb1d52ab257d538c9a2742ceeb5d, 0x1f311c418a119a0d8afd52038b346680000511e2ec599a3442498f98b63381b0cf31c77c19a4c8f71f1340360009de0fc664faac6cf0cf00000a23c5d8b3346880f99aa638060368c319924ab19116793b03600000401447, 0x9d5ac2b2522dd0a158adc6a04546a00000405e13c0d3874a50222c834338000250490ae688ca9ab0b819a4c8f71f134025000004050020060640200619b66dccac314221c0e56e2be3841b036000008050030765162cc5b, 0x65b18d3546c0b00000524b10a1bc3d0580000080080a0060640200619b66dfe03604a57c1a017038d08674471c35ad688d4b06396158d57f2f2981058b400b25ec0993d100f3b7491cf993ec634962143787a06c0000100a, 0xb3708ad056e7140100000201401802019006335fe59b06c3e470d6ead62a02c51011e08269cd22ae3fc6b0040000040100a032010030cd7f800c1b0f91c35bacdd6b150b3472c2b3e83558139eb416c24f1e7042bb82c470, 0x4028025456c4e2510019af41501d8038b30aca2d3076e3b500af700ca5a649a34bb18d40c9e22e6a17436f06c0e8002a05720e81b000004bdc2a4c698697035c2e80a6280300000202801019006018022530a80c830510, 0xd3a62dc478ba20c79a195cb4d25ed40a7e07a9d88ba50331834612249248c81793ee38910060000080cb62006e26bb4f5a8a882bd054076edc02a015ee01a6405800c00283a539267752ed134bd08e172724a509c2c000, 0x48a928d5c726401c06b0008e31d1228d50012f6a2b6203205c2c3d17242140000a97a05e2cd104a76f87cb705d2e240a9b4408dc88a41a7f4120820580000080500107406402362006e26bb4f5a8b44688493af41501dd13, 0x76e01500af79900954aae598d04d382f39aa1d8ef0050000040500200c0e80c8046c400dc4d769eb51688d10af41501dce98b711e2e8831e6b969a540a7e07a9d88ba503304295fb5b07c6a80731c35819c6f49801c0000a, 0x5620ec1d45b88e20e2e803a562baa2b62712b125e94700c83c21c2738772c6212da6838d943db26af454b81700c0002a03b8247c9abae0371364030000040280083a9a2012a2b627128800cd7a0a80ec01d769ea1e403007, 0x2801003032012bd3896c55142a03b07524e884d100a2ba95d308b63e623c5d0f220c7fab100c6f4c75139ab17aa8b1f02e0706212d832e4a94bdb1e7029eea3a7d4ee4a18040000280080200a0100cd7a0a94c07c879, 0x4015281ec55c0183a066a5c030174080c5f052945906821800084220a283a0003cc70c470660029a5281ec01118a779220ca0a0690060141d806214e718d55c2fa30c0380000200801b2752f54803000004108ce805, 0xd2c224883246200c1884200f4a2dd0430ec000980e18b210c000010052441908b9b34ec8401e2a22c29a0336e8a5c2f807000004010040d2c2248832462054abd8e56372c9953496032e940f600e0cc21a9700c17c18806, 0x92200c03dbaa5001c000010141d8030040d2c2248832462428708338b316c7cc47a6820ed52e5824160440008b344129a3db7c3e4afd5203805e11cbd0b074dc93f979440c1d9f29882957041954c840b62170b000003004, 0xec000050015cabce098580000280080200c012488320061d8440070845162c8f988e105758250d001c0007600e5162c85800e0000500100c01034b089220ca0a2318b63e6238835cabcc2c4120b0000440060081a584231, 0xd2c2118a779220ca0a025b5abcc580001060180249111062849b98144000024910648c5010a29a42200000a00c012488328288c4850420761d8c52025dc0844180000401c030040d2c224883282800c2c0252bf5480e33e, 0xd00000500100400c0206961001aab03402a8100e017161244190420be339ba4474654a51641a068000024911106282109373001c0000200924419015006018038831441d8188b0b3257e94a2c02e8120d00600002800804, 0xe20c40000203954a8f3554200c5fc04206200002491110628df0421268b410834000008024910642c00395f06801c0000a00200c0e55216001034b0800d55a488320680ec340fe67d11c708340000080249106400c12868, 0x9220c81895f04a1a158bf8420335ce076000028013089220c82159b29d67166833adc1a00000a00400c0e017aa40124886900e4ca583ed2a2ac4ab8066108c53b8328280c412dad59b0ba312107f1008212246786ad14cc5, 0x74515604590820180000a002008018049228c434c140649dd8400600e55d58dcb2654d2583ed2a20d01895f04b6b6174620d00ecd58762140e91229767e07908071440929ac33c008000010030081a4030072af72e9a034, 0xc0000080a0090e80ca314ef63c6806961105006c912140ed08154588882943251fcac6e59326b12c025bed9b45466ca271a76ae22b28ab0189208253ae094004d036e5d8de82500006406c912145499fab100e0000510a, 0x40104e0140180243a0328c53bd8f1a01a58441401a4281da10b1b62caa2207034a03f01719744020b85954bba71b922e2519139457a14d26cb10a810800380000206434b0801a4280243a07601803a1004a55d9287c, 0x9c004038060090e80ca314ef63c6806961105006c912140eca2c598b604a23c93a2010513aeb2a2184313ed2e251a89d159614d26cadda2ea72a008b7d14fe942492ce078528c1784d5c87a2114e329a8c6228e6adbc825, 0x5d2aa92bc613769241cc1393ede4d40250014d89c03900000a1d0598920ac4ba8b0680000500200806406c140d2c202c0624620548543a082bb83da5244e164a8c417da9c1184b00781cd45822058d5e528bc0720c40000a, 0x13593b9bc37a0d00000a6010d558c3a0880d0188970720c40000a966e99472aa3220e40000a09764c889e00620000500100e0180243a0328c53bd8f1a01a58441401a0ec128580c219418c5906965c3dd9353225e59a8e, 0x85555289a644ca6f630d4737601c000ae2af4ad42825000009ce3f842001c0000a0090e81d819922035188698289dec7b081a00180382556372c9903aa692c1f68cb2a34a045cd9a768a61330082610418dad068e90bd006, 0x621e6cf3f877572d06d4ea994d09a0398dc0ce3124f4a09a5c61ab48abd5ef25e81d2165d07006b2601a8003de4d29f8390000287f9bd8c3524dd831000028ab8060090e81d8071feac68049104a342701d216516623c93, 0x77678e1c599a201ab00704ee9f6c9c8c206d9cccb5549c75c388000153564582c3acb45aa9630e00006d1d325a835c40680000080080728a0121d4478bb166884938b655c0303b020044e90b28544a896d54a274513218e, 0x81a8ae0090e80394588e55c0303b0f3679fc1c3b9683496d340661a1858710735069f81ea765d83b07b6ab030bb87100000805004874664158a19186f4eb87b000008052d1932211c42aa2061d8000020140121d447, 0x4cb44e2f2458de930412508f32f8950835cedb82ad525a6154004cf41420c005383602080000201516649c3a88f16c3d81c28efdcbb8446aeb4cde97b4cb4a289c5e48a13d8dada10220a5087e000008054152ee1116687b, 0xc2112aa4d58311358f81c7244b5a80921c4220000020020280243a0760180394515c0d4388ffa921fa23c5d8b33462d8550c218a6ac2763f72ea0999a694fc199350d0ca1689631040000080a15d44249c3a076286d69bd, 0x48b198aba2088f1740303baa30625ec9aa528be5ba1d84f6b4eba578ded6e20a504da76d394bb11000005071a923fc1a8ae00e5162cc932ae01802082588220509bd59a9940e513aa22080004e0042ba2ccd10090ea23957, 0x8413890e35247f83500e5162ccd19260121d4472ae0181dcd5a26c7c968c411005d02419144e49ed9e61e74d205540b96f76124365222200000200c0121d03b80a2e53926084e288000020140121d00728b16e2cc5e, 0x90ea2395700d52441389440220308440c53560c44d81b09d8fa04724664968c4144b201188200000805071a920d4ab882712b107f80728a0121d4478bb1668845b076220c71bd8c32b524a4a84ed5d5f5ad8fd1bd36888, 0x19a3340054a6f8334000020fce260cd5102e1f80043a88f16e2c8440c555206c5e8cc77d22c62186001abc0d2ee3040043a88f174444668c2774dd8b000116649c3a8b6994efd138c5179228880000083883500e5162ccd1, 0x9a2010388ff8740ec0344706a208580c14c919932cd563f16e2f2451862ba881572ef4a517a2c96f4ec45d285c01faa2a7d59ab4ccf4363c05d427c414b61e93829919a59c3684d0581340004d78c1340000a00327c408eb, 0x140121d03b00c01ca2c4706a1c47f8821603045745d8b3346881574c919932cd563e4b426bf702e071022090f706c3f384713514623ed2e288226b9267b028643dd5541201a8000040121d1e44e10143f00001401ca2c59, 0x140121d4470776793b45d8b334649c5b00d188dd9ab07a91426bba4ee9f43b4616406653282914283e8981c15e5999234405200286c68a169963984d00001ca280487511e2ec5b8b21c47f88206b188dda4590c0d400002, 0x96e32cded2845e22e9d8350000080500728a0121d4478bb1668815700c0ec570355621e6cf3f838772d3b20d25b4d0b88332a21a1858290e27483b0ca3be7614c8cf059238148000023fa061770ec000eea2e8181c400002, 0x8e41441d862332ca16a9630a2000050014212c00243a0765b065aa6a506bc4597a41e1899437d0fa1d8001552561c40000a1956b4340000140121d0070521a6e5d34067244994b04629f53bab101a514ab8060770303b044, 0x64099689c6b4981c533c7c49f2741b0760a2285078af03801c000020020280243a00e51623c59a200a406a318292443493200c55d58bf8b974d019a774fa0d43445d3771862dc6248b24d32d138d61c533a4c8f81d8d5b20, 0x19324e68d13a167757caf34fb526cf02900002a2cd104a711c7c91faac0897835781a5dc148000040280300487455c039458b316e23c93a2117414c9101a8c434c145629dd3edcb264fe29a2100660d4344623766ad22c61, 0x6fc77c25b780686ca6c84b00038693145a035e82f0000050e8cf59e84f0d953c410e60b1304c81720d4288000bc4cc1a8000040280080700c0121d03b64a58ea9177652e05fb9d3724841a4ad128a1b41602b04516623829, 0xb6000008020140a4038060090e81dac3aac58c25b083865daa253bab207a9fd40a680cd9fb49a8e74d23b7e3040d41604b0000280080200c01d61d522eefdc3e963aac0121d03b0d3512ac85188e178acb49a8e158e9af3, 0x75416881bf20fe3195548c93c3299d2764870983b0000140121d03bab217a241630e2a15a39e02eaed119a31828c213bd930e20000500487451419c59a69344464d53a640d3baad0e2000052b0108b442f00004416c180e1, 0x4205529407628ab822cc5b88f36668d5481a2926a85c7549dcebbd27e41fe4608493c9d96aa430b60000100600e0a40204b0c30e8e183b08816c38a100600903b2319ab196a24d13061f02d0e80ec000050244209dd3e87c, 0xc41103082900e01a1d03b0b61a4d74278c69de23c6a95c384180223ae631898b10b8a1438d59466d1e241e02eaed02d8002c6fb2acbb72141c4005442fcea9a505c000008050040961882206105201c0343a07670c2d871, 0x28a0ce2cc478bb4d2688e23335026ad3f7089f44d5977552c25539228d041fc94093205e20d590ba840bf2d26d821a5e86c0ba0002d8040961881480700d0e81d86984f11c708760fc0000137e10074c3b0000040280204b, 0x1001a5843f951765c248380000080500700c0121d03b05216c1c0e112efe545c48b620a4000020141f82eb0809601c0300487511c091997540e03fd594200e00004e004028008048741f8e185b0961843282900e0181d876, 0xb00880e8000040121d2015ef574589c39909c02d85b0011a632a5d0b6000010060090e81dd29060e481c02900e12425b8903aedeae8b1386c4ccf05603a00005069828c2083ae981212c0000201401c030048740ec3b097, 0x5201c030048740ec0e830713515db87c0b4bde6433e52a16e6301d0000280103805201c030048740ed18869828c213b8580880c011597b26842c5c4d0600001c02900e0180243a076e4a9483003b1042dbb70d30518404b, 0x8b8e104d4aa28d5162ec5b8b20ee26c1908805d72cbd36e876138c119070c342ab4580c03527088295e30a4a2320e02d8300014ddc985b00136d0a83800005cda23e0600001481d89126442030070074003d16c40e000002]
private def sub_c_0_7 : List Nat := [0x3a5162ccd10090ea2382900e019c4b62a8acdd100307254a60c0855ca184314d584f0358f9991880e28c0a20460a4005294090601c00009c028010010090e80e806052e2403b62aec0ce9a540a7e07a9d88ba50330a2c47, 0xd2c222c83b00c01c180688c46ae23c5d376c817986292355122c6b4cf1c01b0120286642db7915e4d80b84b7f212c0000a7254a51c9e15d32f42dbee0b60000785b0b6002659c60b60021d4477403043103000000405002, 0x4028038060090e81d81d28b1662dc478ba0a648a310d3051840120289dc180685e7188dd862aa8664d5a45018c82cbc6b4ce16e380360972f574bd226d041b7a7f420a6409000014004010294629dc0243a03a5162dc14, 0xaa82c972c2a4c8bcea4c5992744d32c5d7745d93b53ba9c078b253f7f150403800014004010048740ec03007025380069d216516623c5daa924e152e5a26992a2a655e7526cf3ba2ec9da9dd4e03c5929fbf8a8201800001, 0x90e8e94e088f0a93245992744e68d0b00c10aaa00daf51762d8b2022ff161ae55e66eaa2549ab201ccf59e86c8a98e4411700f119bdea68a2df482c116be6941bc180a9a5501f00e0000500100401821004875382239d2, 0x28000015cba680121d1c32ae01c0304215c01419d6ead621df59990240000100a00c1080243a9c0034e90b28b311e2ed549270aa89d144c89940395715c0c6b3bf845572ddd534a980ce30a8407283c038000020280104e, 0x280000100ab974d0ab80608401ecdbfc0090e8094914630518414e5624c93bbc9b392c019bedadd5aca88a82d832d535281174ec0a20fb5b03294a2f7c60d25e8120000080500700c1080243a088665f05845332f5212aa, 0xaf4578540e51a8050000020140180243ab974d0ab8070849f6ce033ad75b9e4a104ef63c6801288f66dfe4915624c8498a896032e9408ba760512496893e7b1f1d8497a111179bd028002704619048be82be07732f51cbe3, 0x7f90e9cc8873c15b9688e10a311c0a000004028ab80608401ecdbfc0090e8e1dcba6804a238144635e85715e00a0ceb756b1ca2a06a0120000080500487404a23dcba6870cab80608401ecdbfc4faf26ce2100675bab5814, 0x6a0e75d8d834a405000002014109fe57a1502d40a3021a92781f06f50e4e8f3aaf028001560e40280000100a00c10803d9b7f80121d1570241a6bd0ae00a05022062ad309e238e12e42a1588d48440a8090000040282157a, 0x20080900608401ecd8048741a6bd2c30c46ba13a7788e051085441688380a0000020280143a08566ebd2c30c509e23814ad627c708140000040504e00410abd3fcab366d61862668a721d42788f18c2256902966412022, 0x8401ecdbfcaf42d961d590886642ca51ad311c0e89fb32d2454022aeae75d4583052948651e684c074005274a4159820290000280080288e10ab4d7a7f9566cd8e1ad62a06a5838920adfc817702f21069b47280740000a, 0x9e95813c39d5321201a000002028010425cabce5e9b4b5b66694a2c7ca0c0000010140080243a00c1080ec9129d0500a01200f66dfe2c3ab227c22199b32090110f873a77ec1c264a40a4000010140080243a02870c09006, 0x2401c0282914b4a0458300881881a3ce3332f6cbd935d2e75c90290000080500487511e5701d4629dec78d000c10a4894e028c220a1c302401c22062b320907c1df84d1892903d4976605f4704ce9aa35cbc9d73b678cf3, 0xaa8666068f8b2ea641a2e9554e492bd847951040ba35790f94da034000008008427f92f6de3ce0863858803400000405002084b9579cbd0be6d2d6bf7a528b1f28300000080501d4629dc0243a00c10a4894e028c220a1c3, 0x10cf2c09000a94ccc038000040280080487401821007024050e181d9228c60a3084ee0a41803488e384474b46e815a5e9b46ece49f2a35469148030000140081481d4629dc0243a00c10a4894e028c220a1c302401c22062, 0x90e8030f99c166c03ac3af5245cc09300e0000080a0040121d0061f3382cdbfc0c211032d69043349cc53a08f5e85b4fd00f56447cfe7da166ac2de07c0aa803098831254c0a84ed6ad38a35ac078e6481205e01c00098, 0x7738009014aacc3c234f5ab6050000020090e80383b00c6287c945025382c338940e1f02d2c90280000500109c0121d0061f338118c1461049172d569a41f4a3d100ca35ec8a259b2d2045a9ca512c06581200002800802, 0x1f2051758e10d338172d560fa51d0fac903a00003004874184d70654ef63e690d0028000050048740187cce000e0ecc51450281843299704334a6cd3a2485da7e9599fc15e8025712c01c0000a0020121d0061f201ca298a, 0x280243a00c3e40390a0321084e869828628a2aee0240843086500e000010048740187cce000e1a40e8200420680583b28a81d87807000028008020281a40243a00c3e6702eb1c2076a20467320740000a0020121d006, 0x8740187cce00cb35132861a746f80c2774fb644decd954c1f44581f49d4a2550cb030002a5c3d4ec06000007b960180243a0321081d491463050c51324ef0d58d1249616ae693ed0cb6a46b9515220600d8aa8ab1592f012, 0x8068220078740187c81203134a9d4fd9fd63d18d30b974d2800e92af382b49e00765145f81b000028010070090e8030f90240626953a9fb3fac7a31a6172e9a5001d20867039904ab4ca2d9b0340000504e00f72e9a004, 0x929620f4b329ee53e6912400c000010048740187cce000e048348140322b9cc82528a386b7087008000010072ae0121d0061f372e9a01203134a9d4fd9a93fa8058f1fe3a518cd5a613440d044036ebca28e118a04800002, 0xa934e83c4fd9a695e25c434bf148091574696c5c0817409068090000080040100b4a708e1953a9fa95e21d8088f382bb2f113c68a5eae16d01104944d7240480000403210918c94b1015207d8000c01c0000200815211a31, 0x8004aba100a960223ce08460ed895440f95580986275518d9a07f23527a4f9fc50ea22508140000100905428b6022381200001005001004ff005a5386508ec04479c0386cdd6ead60a10856c1772440ac94b107b669050, 0x241501dc3284760223ce0028b29428562af0e4450c23cf2521e0763653640a93e33955809d97b26050000010146b8a42c3ab258c0a800008004050020a960223ce08470c80921000c2baa2014aac2a4225b189a0500000a, 0x30bc4d12b04703a6d8ac389a110090000080280101402402d29d8088f3800a8b49a41e269c23a753f61925788697e2943956c085fe1574696c6492de7688e0c0818000008050047f8014abd64ab204c0a8000040040200a, 0x280200200e048d4d222b56000344728b0ca7010d3ed4c02d07c6c40ee119ae59215903c39a24a280a00000400405004024051fe00b4a70ca11d8088f382cd8154202d010cd2a74ad83c4fd9a695e1cc4b7447d91893e, 0x260180000a00800803812353488ad58088f3821903b00c516980ed6c44343e05a66e2a4fb2015ee0500c2b62fb38da033e99015989c116424814e17f5a52c063806000008020070246a69115ab004f9994f729f3483c018, 0x9a53d58bba28720480000401601c0100a9c166e11c32af4ff0ab8ae00a386b756b0500140000703202c000060096240380000e0180300000802801012353488ad58088f3800300baf4299e485292218cab8e10b4cdd7dafe, 0xab204eb21d21650aa898124c8050002538473529d0615e6b96a401200001c0080201601005432af4ff27059b00b6c561812b2c04d082d100a0000080700402c050049c166e11d7a7f8b0c09861ab217032d44ad88385a021, 0x4675985657a7f8990b020d030f25fc049a93659f7a0fac05e40c818000695aa01900002919d6641b5e8561147f8b44e9d6bb2cb204a04c07e94e208389c0ed623c450300000100b00e0040500400c0162cc9388f172bd3fc, 0xb2d3c968a8c0320340000ab7c036bd3fc47b11e154599260440800e7c93905f4eb9db3be89cad4ad3c2793b588a9743138b1f28ceb301880aa300cad156036acb3d80346e9f000d000ae11581a0000282482b7de0640000a, 0x88e3e62cc327f804c0c84910f65ab70331c54d1a9d40264e125809a0300000200701400805a1002855c02c5992711c7cc238655e9fe01001c045f21d2164ed406c2a41b39289c454bae2de5bfa17c958dd4eb7c13b40d4f0, 0x54d6584d01a9550620681f2b0c19668150120026d89002a0000500200e02c2700600b11c7cc59af4ff10801401b66c0a8185a2782b588706638aaa5346a1500993849602680680000801c0580209c01abd21001a0540a005, 0xa896c4068130db55890805000028010070160245700da88cdc028f9af4ff163beb0220583f80d00001c0300409c0080580a00a3e406d4288f1762e45b8b308e1957a7f8050ab8ff562f26a42b31862c22f80903267168a41, 0x9c05dca291ba8e74179a483be054000050090c80a0000060141d80d000014024230120000185400a000020070020080500baf401529c3a064182884640075b851d6c7156800180000401c0200b014006bd3fc864014048ae, 0x1f3166a91777ee77cee80c90e1b97907a1d72780b32d39e0605e281037541aa00c000ab0c581b0005547601800000c010060140040380d008b0e70145a15558d88463a67800adb20420540000200e0340500100800c04d44, 0x8c26f5255488c40480000400a0500580a00212409ac302a1b4065562420300000700c0100500100b11e2ec5c0275217980c3a50a93200c0000180280b0040100a0010140340384e02711e2e45da90bcea20490da0ac3ac45, 0x1a010018062ae3fdfc3595c0a98db48b5569da04c8e0300000480200c01c0080b0140140680400716668c9388f1762e0f98b6030099d21650aa89d0b4c8995ae81237a0c433b5954cb80090004a708e6a53a4ca18409113, 0x91c2f4f9ca594ccb00c000028010028750e917e460bd94b299960180000080380b014050068040060240280c15d11c7c8190921b62ec5c0ea1d00981204a2840c1bd4af231588bd6b3296532e04be8495301200002c01005, 0x6030094e028a09406000028008030070160100280c15c1d0248f988f1722e86d03204aa401854c06c89d618bf23009000006014068045c006dacc8b56206c0000300a034022e0338d640d8000280103a8740303fc33c8b, 0x2a0000280a00e03406559a888416381288f1762e4590fec624f49f39e924fe01500000c048070160280680600a008062d59c051412d5902ab1c2e210a881857b8650437203b5a899134481a6f9ab2319901200003405807, 0x92711e2e8f98b6040070117c8748593b58544b672554a27115c5a5d4c82f932a569d60c676bf89e039e7937280aa300d81b000218d22c805ccf653bed9565440d80000e0140580101404a238f9019566a20153a42caaa2e5, 0x140100b0140500200601200c0380d02a55c0601215c179689d31b406cf02cdaa45de0c0a11f311c3dc599a324e2ec5c8b744e859d03ba9952b276a9150418855708d60db1d55f20740000701202c03005004050abc59, 0x3e0000580d0040140380601400c0601515cb440905e3a63680d9e004a55e2cad5142b36a91778300740f92d140835b90333754d2a03841352c09945e09ec6d8294303a0000280601511e2caf78a2059379878bcc142781f, 0x1a014058095aa04a2c8f988e054ab8ae5a2178e98da036094f007b03a1842255403f4d0198a05ef1440b26f30f179dc84f14eb400900000a0500480a00e018024599a335623c5d8b9501c209a16f2c16e9324ae22155548, 0x4f8a0e2281d0011dd24a4a9461e8b40eba68abc7013296006c0000b00e0080280d00800c9f0b7520d65532e002a0000280b00e0180200a003380e90b21f311e2e45daa8b96155484c8bcc090000180480600001401803802, 0x1223acb308353eabdb892a0360024a20d06f1762cd107128421501b142c798da494946ea43abe4f91f848c4541899d4fa6f04006c0054f040080000407be080000614cb1762cd107170a80d81d90e9298f07d28eb340e800, 0x4ae0764f46b4ce73041a9f63a081e9a2c1ee0840e80099d32ca49b9102fb81080053a3d4250200009168d4874f546e52ca63ea07400447b000de2ec59a21251c4a108790ca11a650c20762801b95ac798da49494afa5107a, 0x521102c9ba0401f65eb573b608e730200006e94f93c040f4c108f704000050b1b374a7d8e8207a68b07b8210520014e85305000223c5d8b344124c3ca496001bc94712842194230c4961c58a188b1418da6f1ce6ea02b1e, 0xa273466ac7fa2b45df401d88f17688249b000de4a38986508c1dc9e8d71cd33a573991f527a9f2780a01025f97619937a1494c1c96ace610807400494106152194234af1668843c88f1769258006ee250818a07714106c05, 0xa66d88c959d5fd58020c4b03a0002a09587862a4a03b420e259fb5928b16623c93a21346c045d06f4900dd13a2b3563fd177d0925704d954c2dd9001d8c29163107a3be59daa951aa45dd13bf70360002a09587862a2cc93, 0x30c7563302300138046b3e2a651db60210014aa93b376c6d02228ad3eb15d29c8d596b1e0b52313911a221509bc09a7e35a6ab340edc239fa0800005487862a4a4328460ee9d45d3f34f15b4fd28a1d52bc436c87d99fba7, 0x9ba63691cde0460029754aa6c556954586531162ba539bb37e9189ca5b37a9a435889130359e66b4d5690cd03b826611b5992696044aa21e8695520233bc3f0ebd1394d1793c9188e0cc5368d28de08c0054a9ca9599dca5, 0x5211413a2a04c00211465a0f35929c64864960148002ab4da955219a108a2f464a0f24c8c253864962728fc3aecc6530261a49e6524a3942a2013000a383441300066c2baa243e2fccddb1b4b1880822c34088b15c11a53, 0x48009835c4094b41e841da4a73561927701e0029bc4473537813000a4ecd85754487c5f99bb6369631010458652d022282305c09a221509bc1cc165239bb41e250230001acee1da04c098000263ab44e2049304c00013427, 0xa714d670336a882b99bc4587c5f9a5363680d2c620bc10c08007a913e66865337005a0f19180f00003e9b53566c2baa243e9c05f99bb4a6c6d2c5e0211880822c329212261a04450467d9638730580f0113705866cc7e123, 0x82505abfd5d3ec06c0005412b0f0c549486508c1d81b29f50ac052103b4926f5108b50bedb53f9c0515328614ac9780f44e866b6e9d8754de22ed25443ec2b807b1b98d324a03600fa9ce580c704093807800a5437810000, 0x8d31f533c790480740e80003a58df655976e4280e80067cd5cf001c2ea92d4cbf755e1e92a10a1d7101fac9e03a07400155272074004e001eac41385412b0f0c549486508c1da650c29598f4610fa51ea693e592cf953433, 0x3152521183b3bf04c8ddb703c1898dd225860740018a0a908c1db3e6ae070d953b03c8bdfb90a61ee1dc481e0001504ac3c01e09d58ce04d606c32d24315252194230771863713e49f1a26acd175a7da09b1e0881882cc77, 0xa78ada7e93e4af1a2219df4be471b22663ed015b99f94b01d5ab8710360027000f56209c2a095879252194230769ac0d81d8c51a01e93e64148aa230fafc45c2cac6ab22ac0d80003a1504ac3c01e09d58ce04d606c32d24, 0x4d716668c3c3152521183b8272b26a81d27d5119001d000254078275621500dc478ba9ae1e45ca4916668c933152521183ba273568a93e720c80efd2223757c0f06203a00007ab104e1504ac3c315252194230773800dd3a, 0xc42fa75ced9de99289c624cb2b52531e0360002a01b88f6022ccd19271722e80f56209c4ac3c92908c1da6b03b1892284d27d1862fb204cb48aa25135951ad262670511f0e624f53e4f00e80012a03c13ab10a806e23c5d, 0x56209e89cd58d71cc9f2674ae77d901cca455114f8a1abec76a9177050fdd6010a04000268ab104f2523103d4949142693e64148aa257e0b356455ac65a03ac0e8000a82561e42303716623c5d9260740800e022f92154e4, 0x49492643aaf9444ec8c8eb70e1e90800f00134649ab104f25257d139ab4549f39064077e915440401882cb57ab258c1000092809e68cd527cc82a252292744e8ab903beac41055f48b548bbaaf7ee73c20ac004000268c93, 0xe0240200300201a2cc93018048b1ac30c218a728f988f5502240d8bb16c32d44a90222311ab07a914078ab8d6cc5338eb8e0d3c1b01c15e06c0005486508c1d8958786280782756206ca2c5988f1762e580a490380e820, 0x9b20740000d002054060122c6c945591766206c0000a0120140100b00e01802001018048b1ac30c219431044109266244598b63e623c5d9a2fe606d549aa0556ebd23bf512a401b8c451c1e8ab662d3c758150000140580a, 0x1b380a28250360000500101200c038050080340100c02458d61b250c21883281528a06c07d3a56c1e27e98a03c77c6113e3d31a00a8000060140500700c0124fc9e4932914386f94207407c3939eba157d4801e000321c4, 0x4a5147cbf98b3346239632af0644206108818aaa4d581a07e9a0336504c8103f22072307f9b66b2a997001f00002c03802891264abc1903c4b506b880400000280688e2124ca015ef146280e72821ddb901e00000c0380b, 0xa6808819b280420000a00900b11e2ec5c1f2e2d2c0bd94d2950902200001c0580200a010068030192662402528a3e5fc9037e5166689578322ba460ff6b21c1701b654c084000070040240580100c014068040060324cc48, 0x166156940b75c135555a5603c0000180101a0500480500e008a2c47960fb4a889ba680cd9438b8a04b506b880440000380b004018020030280140080d0192662402528a3e5fcc472c6fc8818215624c9accb05c03806c2a6, 0x4c93ae02a654ac0c676b599e02ea793555187540800001a02803005016008038030120500644893255e0c8ae108094b19458b316c7cc478b91766881f59a7800e0210444c81001e0664b506d346e506aa01ba4594fdc23f7, 0xa00806448932054abc190201d40dc4788a39c570f90321b43a163174f79acc0506a04400007016008028040120340a00c933120abc1903d3800800e022f90e90b276b1647cc478ba8367255488b04249c2a17cf7a89a5d, 0x4ecac6b08186b2a997000c0000080200b00603402807014054080130191224c9578322b84249e01d27c1296314251566ad38b316e23c5c8ba058f004f48a92496a0d0432865237203a6e98d80e00001c0580601205006804, 0x10028090060180700da201962d439b18186701450369d82c0100000300252201c0000281503711e2e0118ba030060000140500100600e02c0280d00800c0a810019266244d27f20ac0980e156b68372d38b311c27c84, 0x918aa82486d0560600000a02202c010090280380a80337a9952bd1391917aa88170390640d23a7d4ee4a18170000080380c00a02c0480a01d16649c470f274859012aa944c7fa6537a0580000c00ed880a80001801dc4811, 0x120500500e02a00e6901688f1643c8aea563fd58817026184225548311362f39503895e462aa4752f5f53b928605c000090280140200a01a0062cc9302f2f4a38184af1858327b2d00ce4230557e13c0b8000140380a00b, 0x2c05ebb05a01e04e5e885031061c704426c3ac879cf5d2f3daf9ab59c1ba424874ec00400362712488b33d12247b00c0000020140200902202c0100a01c05572813089135c92395d2fa8df8130000300380401601408802, 0x4ae024000060133f4030000034e803000020038088159a4005624e002c0040000c00e03808803016034010019c05140d8ed0b403c8b813350dbe5e8180020000280701802c010010120280880e02a00c0a00400d34a2cc5b, 0x1a031db8040000540880e44002000003024010000030143fc01800002008058070181e40180000200cc5001000004028040f00040000900c0280780800c00000804a7803c00001008ad805000012006218090000180a009, 0x100080c00601e748010000062c8010000066880100000407cd50020000081101400802b320020000300300e0100400b]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3668 99 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
