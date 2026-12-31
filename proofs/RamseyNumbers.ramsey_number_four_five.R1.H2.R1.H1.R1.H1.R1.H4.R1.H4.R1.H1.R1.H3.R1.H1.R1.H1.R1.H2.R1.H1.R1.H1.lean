import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(141, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 666115) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7a14b0007614b0006e14b0005e14b, 0x6e44b0006e34b0005e34b0006e24b, 0x31063000490630002906300019063, 0x1001718b000571630006106300051063, 0xc04728b0c02728b1006918b1005918b, 0x1c06928b1c05928b1c02d28b0c05928b, 0x1805338b1802738b1801738b1001738b, 0x494710002d47101406548b1403548b, 0x4d671000456710003d671000514710, 0x5d6710005967100055671000516710, 0x4d8710004987100045871000418710, 0x5d8710005987100055871000518710, 0x49a7100045a710003da7100039a710, 0x59a7100055a7100051a710004da710, 0x49c7100045c7100041c710005da710, 0x59c7100055c7100051c710004dc710, 0x51e710004de7100049e710005dc710, 0x5e071000520710004a071000460710, 0x5e671000526710005e4710005a4710, 0x494810002d4810005aa71000568710, 0x516810004d68100045681000514810, 0x458810005d68100059681000556810, 0x55881000518810004d881000498810, 0x49a8100045a810005d881000598810, 0x59a8100055a8100051a810004da810, 0x4dc8100049c8100045c810005da810, 0x5dc8100059c8100055c8100051c810, 0x59e8100051e810004de8100049e810, 0x4e0810004a081000460810005de810, 0x5a4810005e08100056081000520810, 0x568810005e681000526810005e4810, 0x3d691000494910002d4910005aa810, 0x55691000516910004d691000456910, 0x45891000418910005d691000596910, 0x55891000518910004d891000498910, 0x49a9100045a910003da9100039a910, 0x45c9100059a9100055a9100051a910, 0x5dc9100055c9100051c9100049c910, 0x4609100051e910004de9100049e910, 0x5a4910005a091000520910004a0910, 0x568910005e691000526910005e4910, 0x518a1000498a1000516a10005aa910, 0x51eb10004deb10005aaa10005a4a10, 0x5a4b10005deb100059eb100055eb10, 0x5aab1000568b10005e6b1000526b10, 0x560c1000520c10004e0c10004a0c10, 0x5e6c1000526c10005e4c10005a0c10, 0x51cd10004dcd100049cd100045cd10, 0x49ed10005dcd100059cd100055cd10, 0x59ed100055ed100051ed10004ded10, 0x526d10005e4d10005a4d10005ded10, 0x4a0e10005aad1000568d10005e6d10, 0x5a0e1000560e1000520e10004e0e10, 0x526e10005e4e10005a4e10005e0e10, 0x5a4f10005aae1000568e10005e6e10, 0x568f10005e6f1000526f10005e4f10, 0x527010005e5010005a5010005aaf10, 0x5ed210005ab01000569010005e7010, 0x594618005546180045461800569310, 0x49a6180045a6180045861800456618, 0x45e6180045c618005da6180051a618, 0x5a461800460618005de6180049e618, 0x5e66180056661800526618005e4618, 0x454818005ec618005aa61800568618, 0x458818004568180059481800554818, 0x45e8180045c818005da8180045a818, 0x5e4818005a481800460818004de818, 0x568818005e68180056681800526818, 0x3d6918002d4918005ec818005aa818, 0x55691800516918004d691800456918, 0x49891800458918005d691800596918, 0x5989180055891800518918004d8918, 0x51a9180049a9180045a918005d8918, 0x45c918005da9180059a9180055a918, 0x45e918005dc9180055c9180051c918, 0x5e091800520918004e091800460918, 0x56691800526918005e4918005a4918, 0x5ec918005aa91800568918005e6918, 0x596a1800556a1800516a1800456a18, 0x558a1800518a1800498a1800458a18, 0x5aaa1800568a18005a4a1800598a18, 0x5deb180051eb18004deb180045eb18, 0x5ecb18005e6b1800566b1800526b18, 0x5e6c1800566c18005e4c1800460c18, 0x51cd180049cd180045cd18005ecc18, 0x4ded180049ed180045ed18005dcd18, 0x5e6d1800526d18005a4d180051ed18, 0x5e4f18005a4f18005a4e1800460e18, 0x5ed21800527018005e6f1800526f18, 0x554520005145200045452000569318, 0x45a520004585200045652000594520, 0x49e5200045e5200045c5200049a520, 0x460520005de5200051e520004de520, 0x56652000526520005e4520005a4520, 0x5ec520005aa52000568520005e6520, 0x3d6720005947200055472000494720, 0x55672000516720004d672000456720, 0x49872000458720005d672000596720, 0x5987200055872000518720004d8720, 0x49a7200045a720003da720005d8720, 0x59a7200055a7200051a720004da720, 0x4dc7200049c7200045c720005da720, 0x45e720005dc7200055c7200051c720, 0x5e4720005a4720004607200051e720, 0x568720005e67200056672000526720, 0x51492000494920005ec720005aa720, 0x4d6920004569200059492000554920, 0x5d6920005969200055692000516920, 0x518920004d89200049892000458920, 0x45a920005d89200059892000558920, 0x55a9200051a920004da9200049a920, 0x49c9200045c920005da9200059a920, 0x45e920005dc9200055c9200051c920, 0x4e0920004a0920004609200049e920, 0x5e4920005a4920005e0920005a0920, 0x568920005e69200056692000526920, 0x516a2000456a20005ec920005aa920, 0x498a2000458a2000596a2000556a20, 0x5a4a2000598a2000558a2000518a20, 0x4deb200045eb20005aaa2000568a20, 0x566b2000526b20005deb200051eb20, 0x5e4c2000460c20005ecb20005e6b20, 0x45cd20005ecc20005e6c2000566c20, 0x49ed200045ed20005dcd200051cd20, 0x5e4d20005a4d200051ed20004ded20, 0x5a4e2000460e2000568d2000526d20, 0x5aae2000568e20005e6e2000566e20, 0x5ed220005e6f2000526f20005e4f20, 0x514628004946280045462800569320, 0x458628004566280059462800554628, 0x45e6280045c628005da6280045a628, 0x5a462800460628005de6280049e628, 0x5e66280056662800526628005e4628, 0x454828005ec628005aa62800568628, 0x594828005548280051482800494828, 0x49a8280045a8280045882800456828, 0x5a4828004608280045e8280045c828, 0x5e68280056682800526828005e4828, 0x516a2800456a28005ec82800568828, 0x498a2800458a2800596a2800556a28, 0x568a28005a4a2800558a2800518a28, 0x51eb28004deb280045eb28005aaa28, 0x566b2800526b28005deb280059eb28, 0x526c28005e4c2800460c28005ecb28, 0x45ed280051cd280045cd28005e6c28, 0x5a4d280051ed28004ded280049ed28, 0x568d28005e6d2800526d28005e4d28, 0x5aae2800566e28005a4e2800460e28, 0x5e6f2800526f28005e4f28005a4f28, 0x56702800527028005e5028005ecf28, 0x569328005ed228005ed028005e7028, 0x594730005547300051473000494730, 0x55673000516730004d673000456730, 0x49873000458730005d673000596730, 0x5d87300055873000518730004d8730, 0x51a730004da7300049a7300045a730, 0x49c7300045c7300059a7300055a730, 0x5dc7300055c7300051c730004dc730, 0x59e7300051e730004de7300045e730, 0x560730004a073000460730005de730, 0x526730005e4730005a4730005e0730, 0x5aa73000568730005e673000566730, 0x596a3000516a3000456a30005ec730, 0x558a3000518a3000498a3000458a30, 0x45eb30005aaa3000568a30005a4a30, 0x460c3000566b30005deb30004deb30, 0x51cd300045cd30005e6c3000566c30, 0x4ded300049ed300045ed30005dcd30, 0x568d30005e6d30005a4d300051ed30, 0x5ece30005aae3000566e3000460e30, 0x5e6f3000566f30005e4f30005a4f30, 0x527030005e5030005a5030005ecf30, 0x5ed230005ed0300056903000567030, 0x596a3800556a3800516a3800569330, 0x598a3800558a3800518a3800498a38, 0x45eb38005aaa3800568a38005a4a38, 0x55eb380051eb38004deb380049eb38, 0x566b3800526b38005deb380059eb38, 0x460c38005ecb3800568b38005e6b38, 0x560c3800520c38004e0c38004a0c38, 0x5e6c3800526c38005e4c38005e0c38, 0x4dcd380049cd380045cd38005aac38, 0x45ed38005dcd380055cd380051cd38, 0x55ed380051ed38004ded380049ed38, 0x526d38005e4d38005a4d38005ded38, 0x460e38005aad3800568d38005e6d38, 0x560e3800520e38004e0e38004a0e38, 0x5e4e38005a4e38005e0e38005a0e38, 0x5aae3800568e38005e6e3800526e38, 0x5e6f3800526f38005e4f38005a4f38, 0x527038005e5038005a5038005aaf38, 0x5ed238005ab03800569038005e7038, 0x556a4000516a4000456a4000569338, 0x518a4000498a4000458a4000596a40, 0x5aaa4000568a40005a4a4000558a40, 0x5deb400051eb40004deb400045eb40, 0x45cd4000460c4000566b4000526b40, 0x51ed40004ded400049ed400045ed40, 0x460e40005e6d40005e4d40005a4d40, 0x526f40005e4f40005a4f40005a4e40, 0x569340005ab040005e5040005e6f40, 0x498a4800596a4800556a4800516a48, 0x568a48005a4a4800558a4800518a48, 0x51eb48004deb480045eb48005aaa48, 0x526b48005deb480059eb480055eb48, 0x4a0c4800460c48005e6b4800566b48, 0x5a0c4800560c4800520c48004e0c48, 0x566c4800526c48005e4c48005e0c48, 0x49cd480045cd48005ecc48005e6c48, 0x59cd480055cd480051cd48004dcd48, 0x4ded480049ed480045ed48005dcd48, 0x5a4d48005ded480059ed480051ed48, 0x568d48005e6d4800526d48005e4d48, 0x4e0e48004a0e4800460e48005aad48, 0x5e0e48005a0e4800560e4800520e48, 0x5e6e4800526e48005e4e48005a4e48, 0x5e4f48005a4f48005aae4800568e48, 0x5a5048005aaf48005e6f4800526f48, 0x569048005e704800527048005e5048, 0x5a4b5000569348005ed248005ab048, 0x5aab5000568b5000566b50005e4b50, 0x5aac5000568c50005e4c50005a4c50, 0x526f58005e4f5800569350005ed250, 0x5ecf58005aaf58005e6f5800566f58, 0x527060005e5060005a506000569358, 0x569360005ed060005e706000567060, 0x566e6800526e68005e4e68005a4e68, 0x5ece68005aae6800568e68005e6e68, 0x566f6800526f68005e4f68005a4f68, 0x5ecf68005aaf6800568f68005e6f68, 0x5e5070005a507000569368005ed268, 0x569070005e70700056707000527070, 0x569370005ed270005ed070005ab070, 0x569380005ed28000569378005ed278, 0xb1062010a9062010990620108906201, 0xa94620109946201089462010b906201, 0xac4620109c462010b9462010b146201, 0xa988201099882010bc462010b446201, 0xac4a20109c4a2010b9882010b188201, 0xbc4c20109c4c2010bc4a2010b44a201, 0xb4e22010aca22010a4a220109ca2201, 0x9c883010bd622010bd222010b522201, 0xb5083010b4c83010ac883010a488301, 0xa1ca301099ca301091ca3010bd08301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010ac8a3010a48a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x9ca23010bd4e3010bd0e3010b50e301, 0xbd223010b5223010aca23010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0x9c904010bd0c4010b50c4010ac8c401, 0xb5104010b4d04010ac904010a490401, 0x9a4e5010924e5010bd504010bd10401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb50e5010b4ce5010ac8e50109c8e501, 0xa49250109c925010bd4e5010bd0e501, 0xbd525010bd125010b5125010ac92501, 0xb4e25010aca25010a4a250109ca2501, 0x92506010bd625010bd225010b522501, 0xb2506010aa506010a25060109a50601, 0xb4d06010ac9060109c906010ba50601, 0x9c926010bd506010bd106010b510601, 0xb5126010b4d26010ac926010a492601, 0x9a50701092507010bd526010bd12601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0xac527010bd507010bd107010b510701, 0xb4d27010ac927010a49270109c92701, 0x9ca27010bd527010bd127010b512701, 0xb5227010b4e27010aca27010a4a2701, 0xa49280109c928010bd627010bd22701, 0xbd128010b5128010b4d28010ac92801, 0xaca28010a4a280109ca28010bd52801, 0xbd628010bd228010b5228010b4e2801, 0xb4e29010aca29010a4a290109ca2901, 0x72883110bd629010bd229010b522901, 0x72c831106ac8311062c831108288311, 0x7b083110730831106b08311082c8311, 0x828a311083c831107b8831108348311, 0x82ca311072ca31106aca311062ca311, 0x834a31107b0a3110730a31106b0a311, 0x9b5431108354311083ca31107b8a311, 0xbb9431109b9431107b943110bb54311, 0x6b163110bc143110bbd4311083d4311, 0x9b56311083563110ab1631107316311, 0xac1631109c163110bb9631109b96311, 0x7b983110b3583110ab583110b416311, 0xac1a3110b3d83110abd831109b98311, 0x728c4110b41e3110ac1e3110b41a311, 0x82cc411072cc41106acc411062cc411, 0x834c41107b0c4110730c41106b0c411, 0x9b5441108354411083cc41107b8c411, 0xbb9441109b9441107b944110bb54411, 0xbc1441109c144110bbd4411083d4411, 0x83564110ab1641109b1641107316411, 0xab9641109b964110ab5641109b56411, 0x7b984110b3584110bc164110bb96411, 0xb3d84110abd84110bb9841109b98411, 0xac1e4110abdc4110b41a4110ac1a411, 0xbb5451109b54511083545110b41e411, 0x83d45110bb9451109b9451107b94511, 0xb3165110ab165110731651106b16511, 0x9b965110bb5651109b5651108356511, 0xac165110bb965110b3965110ab96511, 0xbb585110b35851109b585110b416511, 0xabd85110bb985110b39851107b98511, 0xac1e5110b41a5110ac1a5110b3d8511, 0xbb5461109b54611083546110b41e511, 0x83d46110bb9461109b9461107b94611, 0x731661106b166110bbd461109bd4611, 0x83566110b3166110ab1661109b16611, 0xbb966110ab9661109b9661109b56611, 0xbb586110b3586110ab586110ac16611, 0xabd86110bb9861109b9861107b98611, 0x83544190b41e6110b41a6110b3d8611, 0x731641906b16419083d441907b94419, 0xbb96419093964190835641909316419, 0xa4964190b4164190a41641909416419, 0xb35841909b584190bd164190b516419, 0x93d841909b9841907b984190bb58419, 0x941e4190a3dc419093dc4190a3d8419, 0x7a8e5190728e5190b41e4190a41e419, 0x82ce519072ce51906ace519062ce519, 0xb30e51907b0e5190730e51906b0e519, 0x8354519083ce51907b8e5190834e519, 0x731651906b16519083d451907b94519, 0xbb56519093565190835651909316519, 0xa496519094165190a39651909396519, 0x7b985190bb585190bd165190ac96519, 0x9c9a51909c985190a3d85190bb98519, 0xa4a05190a41e5190a49c51909c9c519, 0x7b947190bb5471909b5471908354719, 0x731671906b16719083d471909b94719, 0x939671909b567190935671908356719, 0x9b587190b5167190b41671909416719, 0x9b9871907b987190bb587190b358719, 0xb41a7190b3d87190abd87190a3d8719, 0xb41e7190ac1e7190a41e7190941e719, 0x7a906210729062106a906210b51e719, 0x82d0621072d062106ad0621062d0621, 0x7b106210731062106b10621092d0621, 0x83d062107b906210835062109310621, 0x9b9462107b946210bb5462108354621, 0x731662106b166210bbd4621083d4621, 0xbb56621093566210835662109316621, 0xac166210a4166210941662109396621, 0xa3d862107b986210b35862109b58621, 0xa4a06210a41e6210941e621093dc621, 0xbc14821083d482107b9482108354821, 0xb356821083568210731682106b16821, 0xa416821094168210b39682109396821, 0x7b988210b35882109c968210ac16821, 0xbbd88210abd88210a3d8821093d8821, 0x9c9c8210a3dc821093dc8210a41a821, 0x6a927290b41e8210a41e8210941e821, 0x6ad2729062d272907a9272907292729, 0x731272906b12729082d2729072d2729, 0x7b92729083527290b31272907b12729, 0x7b947290bb5472908354729083d2729, 0x6b16729083d47290bb9472909b94729, 0x9396729093567290835672907316729, 0xb3587290ab587290a3587290bb96729, 0xabd87290b39872907b987290bb58729, 0xb41e7290a41e7290b41a7290b3d8729, 0x7b949290bb5492909b5492908354929, 0x6b16929083d49290bb9492909b94929, 0x9b56929083569290ab1692907316929, 0xa39692909b96929093969290bb56929, 0x9b5892909c16929094169290bb96929, 0x7b989290bb589290b3589290ab58929, 0xb3d89290a3d89290bb9892909b98929, 0xac1e9290a41e9290b41a9290ac1a929, 0x7a928310729283106a928310b41e929, 0x82d2831072d283106ad2831062d2831, 0xb31283107b128310731283106b12831, 0x7b94831083d283107b9283108352831, 0x93168310731683106b16831083d4831, 0x94168310ab968310ab5683108356831, 0x7b988310ab5883109b5883109c96831, 0xa3dc8310ac988310a3d8831093d8831, 0x7b949310bb54931083549310a4a0831, 0xbc14931083d49310bb9493109b94931, 0xb3169310ab169310731693106b16931, 0xa396931093969310bb5693108356931, 0xb5169310b4169310ac1693109416931, 0xb3589310a35893109b589310bd16931, 0xabd8931093d89310bb9893107b98931, 0xa41e9310b41a9310a41a9310ac98931, 0x7a928390729283906a928390a49e931, 0x72d283906ad2839062d283908292839, 0x731283906b128390aad2839082d2839, 0xbb52839083528390b31283907b12839, 0xbb5483908354839083d283907b92839, 0x83d48390bb9483909b9483907b94839, 0xb3168390ab168390731683906b16839, 0x9b968390939683909b5683908356839, 0xb4168390ac168390a41683909416839, 0xb3588390ab588390a3588390b516839, 0xa3d88390a39883907b988390bb58839, 0xac1a8390a41a8390b3d88390abd8839, 0xa41e8390941e839093dc8390b41a839, 0x83549390b51e8390b41e8390ac1e839, 0x9b9493907b949390bb5493909b54939, 0x9c149390bbd493909bd49390bb94939, 0xab969390bb5693909b5693908356939, 0xa3589390ac969390ac1693909416939, 0xb41a9390b3d89390abd893907b98939, 0x9b54941083549410b41e9390ac1e939, 0x83d494109b9494107b949410bb54941, 0xab96941093969410835694107316941, 0xbb589410ab589410ac1694109416941, 0xb41e9410a41e9410a3d894107b98941, 0x4b9820006b1820004b18200043182, 0x62a020004aa020004c1820006b982, 0x4b282000432820004c2020006aa02, 0x6ba820005ba820004ba820006b282, 0x64b820005c382000543820004c382, 0x5990a0004990a0004190a0006db82, 0x4a10a0004210a0006990a0006190a, 0x6a10a0006210a0005a10a0005210a, 0x6490a0005c10a0005410a0004c10a, 0x4b18a0004318a0006d90a0006510a, 0x6b18a0006318a0005b18a0005318a, 0x6498a0005c18a0005418a0004c18a, 0x4c20a0006d98a0006d18a0006518a, 0x6520a00064a0a0005c20a0005420a, 0x5430a0004c30a0006da0a0006d20a, 0x6d30a0006530a00064b0a0005c30a, 0x5c192000541920004c1920006db0a, 0x6d9920006d1920006519200064992, 0x62a120005aa1200052a1200042a12, 0x6521200064a12000542120006aa12, 0x542920004c2920006da120006d212, 0x6d2920006529200064a920005c292, 0x5c39a0005439a0006531a0006da92, 0x5c2a2000542a20006db9a0006539a, 0x5432a0004c3a2000652a200064aa2, 0x5c3aa000543aa0006532a0005c32a, 0x40006dbaa0006d3aa000653aa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x22c000001a4000001940000017c, 0x28c000002740000025c00000244, 0x2e4000002d4000002bc000002a4, 0x55400000334000002fc000002ec, 0x594000005740000056c00000564, 0x5e4000005d4000005bc000005a4, 0x7ac000007940000078400000774, 0x89c000008940000088c000007bc, 0x8ec000008d4000008bc000008a4, 0x92c0000091c0000091400000904, 0x9b4000009a40000099c00000994, 0x9fc000009e4000009cc000009c4, 0xa2c00000a1c00000a1400000a0c, 0xa6c00000a5c00000a5400000a44, 0xabc00000ab400000a8400000a7c, 0xce400000cdc00000cd400000bb4, 0xddc00000dd400000d0c00000cfc, 0xe0c00000df400000dec00000de4, 0xe5400000e4c00000e3c00000e24, 0xe7c00000e6c00000e6400000e5c, 0xef400000ee400000e9400000e8c, 0xf3400000f1c00000f1400000f04, 0xf8c00000f7c00000f6400000f4c, 0xfbc00000fac00000fa400000f9c, 0xfec00000fdc00000fd400000fcc, 0x10240000101400000ffc00000ff4, 0x105c00001054000010440000102c, 0x10940000108c0000108400001074, 0x10bc000010b4000010ac000010a4, 0x11240000110c000010e4000010d4, 0x11840000116c000011540000113c, 0x11cc000011bc000011a400001194, 0x165c0000165400001544000011dc, 0x168c000016740000166c00001664, 0x16d4000016bc000016ac000016a4, 0x16fc000016f4000016ec000016e4, 0x1764000017140000170c00001704, 0x17b40000179c000017840000176c, 0x1984000017f4000017e4000017cc, 0x19a40000199c000019940000198c, 0x19f4000019ec000019d4000019bc, 0x1a2c00001a1c00001a1400001a04, 0x1a9400001a5c00001a4c00001a34, 0x1cec00001cd400001cbc00001ba4, 0x1d4400001d3400001d1c00001d04, 0x1dc400001d5c00001d5400001d4c, 0x1dec00001ddc00001dd400001dcc, 0x1eec00001edc00001ed400001df4, 0x1f0c00001f0400001efc00001ef4, 0x1f3400001f2400001f1c00001f14, 0x1ffc00001ff400001fec00001fe4, 0x201c000020140000200c00002004, 0x46d0000204400002034]
private def sub_c_0_0 : List Nat := [0x7cd0007c71157cc0007c70810810007c71ab1ab0003e33e43e40003e13e31643e30003e13e23e01653e00007c87ca7cb0007c975e7ca00075a75d7c900075b7880097c800075a75c75b0007c775975a75b75a0007c775975a75a0007c7759759, 0x7031ab71d18702a4897d100075902a02a0007591871870007377031b10884897d00007590880880007591b11b100071d70d7046f02677ce2085127cf0007592082080007590ee7ce0007592672670007c87370817031ab71d70d19627303b48b, 0x7031ab73170d7047cf7d07d17d34587d61bf7d75987d300016b2087d25517d700075916b16b0007317046f07d40527d54637d60007c71037d50007c70520520007c721d7d40007c87377317040660946205987d27d300075921e7d2000737081, 0x817031ab73171d70d7047d31070f31287da7db2082675981b10884567d30007c87376f07d31287311077cd0817031ab7047d07d16205987d27db00073773170d6f07d87ce7d95de7da00075911b7d90007591047d80007c87cd7376f07cc081, 0x527d55574617d27d10007c873773170d7047036f01ab0817cc7cd7d320b16e2217db48b7d40947da7dc7d07d156462016b0584617cd00073773171d70d7042082674610580886207dc00075905805800016e20b5537db0007c87cd7376f07cc, 0x7dd0007c87377d10947d370473122170316e70d20b7cd71d4dc48e02305216b1877db59316a7dc0007c716a16a0007c70230230007c870470316e70d20b7371b108848e7d30007c870473122170316e70d20b7cd7376f07da5fe5db1b10887d4, 0x7dd48b03b0946207d300071d70d26770420870316a7de5937d10007c870473122170316e70d20b7cd73771d7d10947d37dc05802a7dd21d55748b16b7de59321d0007c71817de0007c721d2075e721d00073708173105271d02305808802a61a, 0x21d0007c87377d10887031b170d6f021d7ce70473122116e20b7cd7d35db45b0947dc0000f31285db7d30007c870d70421d2086f07ce7312217cd7037d17db7d47d57d30524617d10007c87cd21d7d171d70d26770473122170316e20b737058, 0x880527d54567d00007d173171d70d7047037dc7d47d761c0237d05d95980581874897d00007d173171d7047035950237d05bd16b7d248962002a7dc00071d70470316a7de5957d100073773170d7046f021d7ce2087d10887dc7d40527d5461, 0x21d7cd73771d03b0947d07df0007316f07d17d00661077dc7cf7d00007d673170d7047037d77dc7df7dc0007376f00887d94667df00073170d7047036f07d75d90587d84667dc0007d173773171d70d7047036f07d07ce2082677cf5987d31b1, 0x3c10007c870d6f07d17ce73105221d4dc7d60f37d10007c87316f07d50527047d421d71d70d70346116b2087d24567de7d17e055748e0667d10007c87316f07d57047d471d70d0f327350f7e00007c821d7cd73771d7031961bf7d17d10007c8, 0x3c17337343c27353c370570670770870970a70b70c3c544625b3be0e83c407a07b44b3c30007313c13bd40c40d0e84463be44600022622844b4460007313c14494462240783bd3c50006e47366e56e63c30003c53c60e83c20003c13c23c30e9, 0x1967df21d7cd73770448e4dc7dc16b1871b102316a5931150007c87df21d7cd73771d70d7047036f07d01bf1287cf7dc16a7de50f10346645b16b1150007c77591153c31030ed10411b1030007590ee11b5d911b0006e06e16e2714731732713, 0x8802a7dd3c57d661a5d97de7cf19627348b1150007c873711508821d7cd73170d7046f01070f31287d35fe7d42085bd3c50007c87df7cd73773170d6f07d11151077d31150007df21d70d7046f01157ce2084661150007c870d71d115273703, 0x5956e600071d70d11521d70420773770316b1871b159344b0007c871d70d11521d7042076f00ed20b27350f44600071d70d7046f02677ce20850d3c50007c726121d0007c72072070007c70ed0ed0007c873773171d70d7037cd21d7df115058, 0x3c573773144b6e67050660947065577da0527d205846144b0007c871d70d11521d73773106603b09461c7060007c86e644b44670d7041152076f00ed71d21d3c573148e0587dd5574632217050007c871d70d11521d70420773770319616e1bf, 0x7c870d7041152076f00ed73770344b1ab08106646345816e0660007c870373744b1ab44671d70d11521d6f00ed73170406603b0947057da16e5384f418706600071d70d7046f021d0ed20750f7050007c844670d7041152076f00ed71d21d, 0x660f37311077371287da7041152070ed71d21d3c570348e6e61ab08145644b0007c86f070d0660f37311077371287da71d11521d7042070ed70316b18750d4460007c87376f006612870d0f37311077041152070ed71d21d3c50580885de094, 0x11500003b3b309400003b3c40660007c86f070470d71d7317371150ed20721d3c50661070f31287da09444644b03b7056e661c5570527d246103b0007c84460946f070d0660f37311077371287da1150ed7031ab0814567050007c80946f070d, 0x7067060001157067060004113e64154457060a51ce1a37074270784163f24297087060002831a03ea7080000492894294140787070004453f61ce7060006e607c70500003b1153c26e600003b3b644b00003b3c74460001150e83c500003b3c1, 0xf90940fc3e441444342728910d42841610c70c0003c544607d70741770b0001150a070a0000f90fc3c544641041e41c70710c0a51354144274282897090001150787070003e00663c544b0f90940fc4463e441041c10c13313544442810d705, 0x3e43e00fc0f970613270907d70741610f10d4454447137060007090663c544b4463e070a13270c4144277132882894377090003e00663c544b0f944609470970a13270b41442770c28904e7134377090006e60a47130003e00663c544b13270a, 0x3c544607d70644b3e40941653e070a13241510f7094210fa3b74117143d142642b1ce7323e87332154077340004273fb22a7330001150497320003c544670c04e4357140006e604d70c0007131334264134244112857090000663c544b446094, 0x6f87476f80006e070470d7316f86f96ff6fa6fe6fb6fd6fc6f800042771444273213542b41510c7340007060663c544b4463e409416507d7077344234417327130a544071410d3d143f1354154217330fa4073b72151ce3e8215000066707, 0x6e473d7176e573e7186e77407196e874271a71b6e96fd71c6fe0006fb6fc6fd1761a03fc6fd0003ba3ad0f96fd00004a0794286fc0000a11cc1323ad6fb0006f070370470d71d71e7317377297207287227267237246fa0007003c271d6f86f9, 0x40a40b25c4090006e03a96fe00025c6f94263d10a50a41344434422266f900004e04d42742d0a522641344542c2851354116f90003c66f070471d6f86f96fe7017023c60003c66f070370d71d7317376fa7387126e16f972a73b7156e273c716, 0x40c40d0e822625c3c76ff04d3fa0a50a43fb44304907807d42b3bd0003c10e83c73c24250a43fa04e3fb42d0a007807d4416ff0003c13c23be40e40f0e825c3c407a07b40a40b00040a0a33f804b42e04c40a0003fc44404c0a23f840a000409, 0x6ff04e3fb3d20a00a544141307822542c4452851383e64113ad1cf3bc0000e825b3d13fa0a53fb04942b07822544241442f1342893aa3ba4151cf6ff0003c13c20e93c46ff04d3fa0a50a43fb44304907807d42b40b0004093c13c240b25b3bd, 0x44204c2853fc3d33b813817b3ac7020000a33fc41504c3cf42c1342893ab3b917b7010004264134452160a34183f82856ff00040e3fc04a04c42940f0000a10a343f40e00040940d40e25b40d0003bd4093c13c23bc40f0e925b3c40e840b07c, 0x3bd0006fe70e3c03bf70f3b33b60fc3b60003c13c20e93c43c33b33b63bc07844a44932410f44c3bc00044844707c3bc0003c13c24093bd3bc40d25c40c3bb25b0e93be0e840f0792246ff40a2293bb0006ff7013f870204c42f6ff0003f8411, 0x4e04d42742d3d03f90a510d13341342c4112850a40006fe3bb7113c73bc7103b63c43c642642f0a50a442741444340604928943a3ba41541b3bd2164423d13fe10d0fb2103e341c6ec6e11321cc6eb6e26ea6e46e86e56e70a40001351cf3aa, 0x21041e2850fb2163d13be00003b1150a40a40003c40783c73c60a410f10c3be04e3bf42742c25c0a00a54054132252854084111350a400004e04d42742c3d03f90a51334134112853bf0004260a54274420491343db3be0003c43c73c66f90a4, 0xa40003c544607d70544344070a3be0002157060663c544b4460943e43e00a410d4434250a570c4260a40000663c53ba44673470a0a544110c0a44153be0a40001153be3be0001354113f84420a00a51381d24033e93be3d204904e4333be000, 0x3bf3d10a41337137063ba3e044b16410f41541a1320fa41c4332277324033d24272101d23e93c00003c544670c04e42d3bf0002150663c57063ba44b4463e40941653e00a47053be44342541210c70c0fa4153d13b71351d24113f42271a13f8, 0x4192150006e607a07a00003b3b510c00003b3b40e90006e60e90a40003e40660943c54462150a471310c70942610d3bf0940003e40940a41332157060663c544b4463e07053c04114420fa70a41a43f10c10c0003e40941650662153c5446705, 0x3c43c40003c10e840f3c43c400011540e3c60000940a44463c510c0e93e43e007b07a3b410b3c01364454413b53b40004444403b53c00001150a13b50000940a44463c510c0e93e42154131371364433b40000940a44463c510c0e93e40fd0fe, 0x4463c510c3e010b3c63c40e93e41371363e34293f942822a4062120fd0fe4202120003b40940a44463c60e93e41363e34241653cf3c510c1373e03b84171ce0f83e642021221200011504a3f90000a444604b04c4363e30006e604b04b00003b, 0x794154282892120002123b40940a44463c510c0e93e04264130fe4144181312854414240790a34453fe0001150790790003b40940a44463c510c0e93e43e010b2124264134410fd0fe1314200a24114242852120006e60a20a20003b40940a4, 0x3c510c3fe1313e40e921211042443f04b04c07942e4090003e40940a40e92121104463c510c1114434420a23fe0003e40940a40e92121104463c510c1111371364433b40000940a44463c510c0e93e03b42123fe1374144274420f80fe0a3417, 0x40a0000940a44463fe07b3b40e93c510c2121113e41102153b81653e04444434253c03b504b41e3cf4092271d23fa3f51a43c00000f810b3e94090003e40940a40e92121104463c510c3e03fe1314090a20a34444400793fe0003e00940a4446, 0xa40e94463c510c2121113e411021541e3c00a23fe07b3e01641653cf40c2273d340521140d0004463f94313b54153c506642407a44410c0e940c13643444528911141440c0003e010c13140c0000940a44463fe07b3e40e921211004b04c42e, 0x10c1642121111102153b83b43fe07b3c00a240a3cf40c2273d342e3fa4281a43b54053f54091763f109400040a0943c00a20a44463fe07b3b40e93c510c2121113e41102153e041e0f840941443140d40e3ea1d24090001156fc40e0003b4094, 0x3b43c03e400012d6e23c000012d6e13b400000d2153370007593372150007c800d35621200000d12d1c61c600003b6fe12d0000940e910c00000d12d0e900000b7a100e00d00075a75f7a100d00b75d75e00b0003e03e40940a44460e93c5165, 0x12d40916e16e00052851922f22f00040922f22f00075922f22f0000941394480007c71391390000941454470007c714514500009440f7d54420000943c340f00040c0940ed40d0003fe40a40c0004096e340a00003b3bb4090000943e43fe000, 0x9440f1076fc0007c81071070000946e36f900000d7c815d6e300044844744240d22f16e44a1df1d34f144c00012d1d31d30007c71d31d300012d1df1df0007c71df1df00040f40c22144944a0004097c812d7db4490004097c82212210007c8, 0x40c27973400040c20220200040920220200012d00d19e19e00040912d00d17417400012d00d7c81f772600009473a71e00003b7397090000947027060003e440a3c31077d50ed7cc7017020007c87d370100009440c6fe6ff0007c80f36fe000, 0x7c728a28a0007c72942940004f64f013975f00073673957b7470007c83147390007c800d31c73600040900d22322300000d31331300075931331300000d10a10a00012d7c81ec1ec0004484471df1d34f272617419e51a51720273455f735000, 0x21f00040912d16616600012d1d71d70007591d71d70003c322331310a7767473b43c040a79075f1050ef15655229428a55d54e2982a52181005f051a2222180004092222220004092182180007c800d2a52a500000d298298000759298298000, 0x2087d25567d00007c81527cf0007c730d30d0004097d47cd0007c73023020003b43c040a3c377610521f4f67d51390ed51855420f13900040900d20f20f0000942182180003c377610a3132232181d716657910521f4f651813921800040921f, 0x51b4f316b75f00040912d16b16b00000d0f70f700000d14d28a00075914d14d0003c377613975f10557b5753021390003b43c040a3c37907761d716613957b3027cd30d7d54f67cf0ef55a7d02982a556355629428a7d85e451c221139000409, 0x6ff70670971e7355537261ec21844c0002181392180000941391390003b43c040a3c377613928a0f77d357b55a7d67d50ef1d74f313900057b5753027d60003b43c040a3c310521f75f5547d10ed51b4f316b7d30004092077d10003c37cd7d5, 0x44c00009440c0f77e200009440f10a7e100044c16f4484477df5024f11d77e00006fc6ff7dd7df00040c40f7dc7dd0002227db7dc00016f20c55b7db00040f2227da00040912d16f16f00040c20c7d600040920c20c00044240d77744c6f96fc, 0x7e47e37e04484477d616f7da5581e71d74f27e700012d00d1e71e70007591e71e70001d31d75517e600009440c1037e500009440c7ce7e400009440f7d87e300009428a7e000044844744277744c7d616f7da7e07261ec2181d34f27e17e255c, 0x5154480000947cf7ea00012d18f18f00012d1ef1ef00040912d16c7e700040d44244c7e37e47e67777351df2187e97350007e744c7e570971e7e37e04484474427774f27267e94f17356ff73500040f7e87e90001e772657957a7397e800044c, 0x12d16a7eb0007771ec7e74487e013d73551851e22b7e600040922b22b0007c722b22b0007ea44c4f173500009415644c00009413d13d00075913d13d00077740d44244744844c7e07e37e47e570971e7e67357e71ef1ec18f4f24f117419e7ea, 0x2087f50004097d27d200040f0941087f400009440c0f47f30006f97ea7f07f17f200000d40951b51e23e7f100075923e23e0006f96fc6ff7ea7ef7f000040f40c7ee7ef0007ec7ed7267ee0007eb7ec4f61ec7ed0007eb7cd7d15537ec000409, 0x7fb7eb7e17e25547fc00040c7d17fb0004f47f67eb51b7fa0007f77e013d7e64f27f87f97f37f455c7e600040f2237f900040c20f7f80007771ec7e74481e71747e67f25024f47f37f444c7eb7f651b7f700040f40c7d27f55587f6000409, 0x7fd7fe0004097c820b7fd0007eb7fb23644a5287fa0004092362360007c72362360007774487e77f27f71ec7f37f444c7fa16b51b7eb7fb7fc55022b7f87f955422b0007f151822b22b0000ea10055055000009440f10010000040c0940ea0ea, 0x40c29e80200022b7777f344c5504f07f700040f7cd7e60007771ec7f77e622b80030257757680122b00040f73680100040f30230200040f30d8000007771ec7e74487f222b5024f116b0ea1007fa51c7fe7ff54f22b00040f2217ff00040c, 0x7f77e17e255c7f70004487771e77267e95847eb6fc7ff51c5027f67f38060004487e68003028051e77265766fc7ff51c5027f67f38050003028007e622b4487775777e17f74f20ea55080254e8038047f180500040f09410580400040f21f803, 0xea10054e5758078097e17f110000040c80880900040920980800040c0940ef80700040f31580600080522b4487778062187eb7f75507d680222f0ea10054e55d8038047e27f15500004f26f94f122f16e22f0005504f27e17e255c5500007f3, 0x28d80b55f80c80d80e5db10000040c29480e00012d1ab80d00009412880c0007c812812800009473080b00040c28d28d00075928d28d00003b72f72f0001741e719e7de4f37e718f51580a0007eb22f5107de00012d7de22f00077721822f7eb, 0x10013d7e47e022b4487778067f44f21e77261747e95567357eb80951e10000010013d7e47e05507f74f25500001e772628d5844f16fc5500007f37f455828d00022b4487778055508067f47da1001e77267e95026f96fc6ff7ea80a55772f, 0x14522b0004481005507e373530622b5771e77265766fc7ff4f451c7eb1000001003067357e322b7778067f47da5751e77261745026f96fc6ff54f0ea20251a22b00040f30630600075930630600040f31373500040f7d2550000550800100100, 0x58428d7d66fc7ff5198120001001661d71d34487777261743068107e37e413d55828d7d651a8110004f47ea7f080f8100008057f116b7e74f380f0007f17e77f74f61e780500012d40951b4f316c7f70001e772622b30600009428a6e35024f4, 0x57a6fc7ff5191000007777261ec2188120001001d71d34487778118121ec2181397e14f67ea8048078148110000948148140003c37d57cd3b43c040a7d08137d87ce5568140004f451c16e8130001001661d71d344877722b8107e37e413d558, 0x80754e0ea20251a0ea0000941451564f68160001d38107e37e42188114f651e1748150008048075568110008038095562180007e06f94f41d30007772181e77e97e34f48106f91660004487771001d31d71668118007f47da81222b8107e313d, 0x1390007a00ea1000007774481001df1ef16f0ea72616e8121393027e17f98164f67ea8048078148171d752854e13d20251a0ea0000941668170003e440a3c316b7d016600010016f7771ef1df4481667e63028151e71d71397e17f98164f6804, 0x7b23026883796db7bd8120006846dd3a57bd0007a01d730268268700020268537368600010051a68500044868951a00037a44844800013d3794480001d730268837a00037a7ac3020001001d720200013d7bd1d700013913d00068568668737a, 0x8197a068382100081e81f7a082082000013d79a8200007c800d79981f00081a7a081b81e0007c881b79279881c79681d81b00075979581d00075979481c00000b00e81b0007a000a81a0008196df6df0006878183a68190007a0812818000139, 0x13977b7b277c30277e68867877f37978067978139539968167d38a38d6a83706ab69f3a200900000b7607616d00001397b23026786cf6d039a6cf0007767887907a17c976175e76082200081e81f7a082281e00013d79b82200079a79b79b000, 0x8237906831396883773733793706b86bf69a6b639538c6776906ab38638f6b268d3876830006766b66a438638f6b56ab39e6b60003027b46a67b339567a82500037b37e6dc82382400075a00b00976175c75d76075e8230007597c7776779009, 0x7a876079677d7a976179777f7ab76279978079a7813713710003713766b768137100039237b6a06b700039c3836946c137b37600037137668e69438a37100000b79000b0007c778877600b7a27a67a37a57a400b0003023a668a7626b782537c, 0x3793708236896dc3733766b86bf69a6b667a0003713796893783763760003a56c03797b230237037b68d6983766ae38f6a769e39538567637600039067768e3a23866b237600075a7597c77767887907917a177800b75d79477b7a775e79577c, 0x79c68300068a7628221397b23026883796cf75b7c975e6d067a68467a00068a7628221397b23026cf75b7c975e6d068267a6dd6db3a567a00068a7623a682467a7b27bf1397c079037c82367a0003023a668a76268339367a7b33717b468837c, 0x37a6db6db00013d6c16db0003797b23027b37b437037b37337c6a768e3766926c138c67668b3866c100068e6906ab6b838f6b268d3876c100067768e3866b80008207a044881e6836b66b70006776813926b60006df82081e68339268a00067a, 0x37868c6db00013d76079400013d37079100051a75b1d77b47613737880001397b23026883796897b375d3707627607610007b23757b769368d37769268c38f7600007b47b575d00013d6dc75b0007b27b36dc0006df82081868782168a6b77a0, 0x37c6b47a30006db6aa7a200067768139879c0006df8203a57970002023027950001004487940006db7887910001397b23026883796893753786977880006db0ea1d775b37a44851a78830275d7b47913736d07947cb67a6796783996d168d39a, 0x39e6923783856c06b979c7a500077679076b76c76d76e76f77037177177100000d77077000075976f76f00000d76e76e00075976d76d0007c776c76c0007c776b76b00067b68038d39e38567d6ae6ca3807a40006db7a37a30003956766a13a8, 0x43c3004390001150be0be00011503c8240006db6a87c000067b68039e7bf0007957941006b56816777917a26ae69238a3a37a367b7a47a67a900013d7a57a60007717b23026883707883796816c07a53806b57a50007b2302676771688379689, 0x40c40f7cd7d17d782700040912d7d77d70007eb8258260007f97f87e67fb55482500040900d7c824d43d00040900d23e43c0007c82d62d600040c27343a0007c82732730007c800d2e82e80007c812d19619600043943843a30143800043d439, 0x7b37b48126766af39337e6a68300007b27a837930268800b7a782f00000d7a77a70006db6af82e00082c0e30e30001150e30e300082c0e582d0004460a482c0007e67fa44c82b00013d37582a00010037a8290007fb7e64f6807804552828000, 0x77f77f00075977c77c0007c777b77b0007ac7af3723720006db7b683500013d8338340007b27b37b47be7c26967c38330006e60a60a60006b782d0e383183200081868782e83037c83100079013982f68400a81b81f79a79b6833927b2302682, 0x37567a7626b682338768469a37b3760007b27b37b43713796893733707b53763886847628233760003757b76983883880006d73027ac7ad7b23721396a877679077882276276377b78776577c78576777d78377f7807830007c7780780000759, 0x3763760007c83763760007b230267b68f6bd37637b3760007b27b37b47b537137c3816887af3793707ae7bd76067a7626d07ca67867939968d6d137839a68c37b00078367e7b27b367b6a87b43716883793706896ab37337669268c38f68d69f, 0x6d137439a68c37b0007766cf1397b26dc3026786883796896793996d13763733747b468d69f3753a768f68139b3956ac67b38b3760007761397b23026786cf6883796793996d139a68968c69e37737868d7a43933956be67d6816cc38b38a383, 0x76d77076e76f7630007b43886dc67f67576a7677697683880007623883880007657633880007766cf13937b7b282f8336dc3026797b46886786b037568f38a67d3923956806c73843810006cf37b37b0001397b230268837968967867939968d, 0x3763813887630003887761397b282f8333776893880007cb7636d03887657b277182f37768938800069b7757cb6d013967f76b76a76c76d76e76f77077277377476400f7667697687650007cb6d038869b77583369613967f77476b77376c772, 0x7006e272c73c7166e473d7176e573e7186e77407196e874271a71b6e96fd71c6f80000a47850006db7837830001397b23026883796897676976963777830001397b23026883796897be7b37c27b67c33777b869268c7ba7bb38e7bc6a9767000, 0x82c0af7170003a76b370039c0ab7127c06b239d7160006fd6b667d3a770039c6b30ab7127c06b239d7150007b46a971200067b68039f7000007856f86fd0001156f86f80000dd3c76f070370470d71d7317376fa7387126f86e172a72b73b715, 0x67b68039d3846ad6ca38d79c6b97180006db6a27150008341d730251a44837a75b7833747157186776813997170df69f68d6b46803823846c73820007153a769f39971667d7170df68e6a06803866c771800068e6a03836a000082c0df0df000, 0x76676876976a6c971b3846956c737d71c0006806af37d71b0006db6b07180006db69b7160001d751a83437730244837a75b38267a71582a71838371967d39c71671237471a38200068c69238e71a0007170df6947007190006776817170df6b4, 0x40f09440c0f710a28a4907ae8087af00040c0947d349057b0ef75f7ae0001d751a83437730237a75b38271671878337473882a69368d38971271b6bf3a467b7c00ab7400006db71b71b00071b39d6a867b37d71b0006db71c73800069b68f764, 0x40c40f1451564f61e71744f34687d87ce80821f55683600009440c40f1ef16f28a10a6e30f77af1e77264f47bc7d50ed1457d752882300040f09440c7fd2212427bb7ec7ae1e78137d50ed5537bc00016b7d27f55577bb0004097c8242242000, 0x45f46a17483a0008378381e77261748394687e724483646a83800040924424400040f40c0947cf15646a50220c2227d87ce55883900009440c83745f1560f48364927e720f46883800009440c16f1ef82383646a17420f49045d0ef837000094, 0x4f64911ec83e00083883d83d00040f40c0941df83a7eb83b1e77261748394687e724280821f24483c16646a14510851c1076fe55b83d00040f40c09428a7d87ce45d5561e783c00009440c83a45f49215620f46845d7e783b00009440c0f420c, 0x51e80821f5567e800040f40c09483a83e1e77261748404912366fe46a1451084f47d87ce55883e00040f40c09483a1e77261744918397fd83f6fe45e14510851e7e721f16651c7d87ce5588400007c829b83f00009440c83a45f4921451562a5, 0x8417128428436ad84400082c0d78430001150d70d700082c0b28420006db6a18410006e60c00c00006e60cc0cc00040c09440f83e16f1ef7e881646a43d20f2234697cf4f67d50ed55483e00009440c40f1e717446a1451564f37d87ce7e87cd, 0x81b81f79a82f79b6836b67b27b37b46b030268268483039f39d6ad6a969137e79f38479d69579e00068379d79e79d0000ea1d775b0a68348357637cb6d074083d83e8440be8458467b88470006db68f8460000be7ba7120c08450007150cc0c0, 0x1397b230268282f6847b37b400a81b81f79b83084837e79f69079d8498300007901397b230268868237968468900e00c00a79281c81d79679879979a67a3926b63a56dd6c16963773846976b03743a76b384900067b6a837e84800079013900a, 0x80784e00009484c84d00017484c84c0003e440a3c320f22355a84c0006e60de0de0006e60a80a800081e6837ba7a037a75b68a6df8216b76878348357833746a669d7b883037e3a76b269584a84b0003863846bb84a0006db69569500079e790, 0x16b1b81b159785300012d1b11b10007e718f59744f00012d18718700081e68381a1b81b944d44e00044d44f44e36f44d00012d1b81b800040f73985200085013d0a98510001150a90a900006685000051c7f284f0004f684e80484e00084d4f6, 0x3c54460a485b00082c3b585a00045144d85468a6df6874528564504531cc85812113568e3aa37e1b36958590008573ad8580003c50668570008557138560004463c506685500085070a45200044d45145236e4510001b11b244d8540007e7, 0x3738630007853b886200085b3b986100082c3f986000044e81e6837a037a79782181a18718f44f85385444d45184685985a0a24534501cb85c13712085d6c01b538985e68d85f00013d85e85e00037037469785e0007853ab85d00085b3ac85c, 0x8690008668607e47e37a044868a6df82168740e3fc42864e5f38678683262ac4225f30007320660a44162824183b922a1a53b13ab11186800082c07b86700082c40e40e0006db6978660007854ec4ec0006e602d8650006db863864000697696, 0x1360173f42006e93c901700012d0170170001371d13ac86d0006e76e886c00040242f2274020001a486b1111373f44271a586b0003ac3dc1a586b0003fe40c86b3fe0004096e586b0003fe40c86b3fe0004096e486b00082c07986a00082c0a3, 0x8218196870df86004b43e43b2be19f86128228886218b8648654ec5f385a86941061141c4243f886a2ac86b5f300085b01786b00040f3fe06607a42e0a44153ea3b841b2273b010e86b43e40286c86d0171113b13ac17c017000017443017000, 0x1b185350e5bc1888465f361186b43b43e1a085886d2863b71a11896952c937c68e8347832d12ba37453186e13f3891f34fd6c01514fd00068d69f38786e0008573ba86d00085570c86b00085073261100043818871e7091b14397e47a01d76df, 0x1150ca0ca0004634620be8710006df81868743943886b61143e43b1a086d2832863b74161a13213203f587000040c83f86f00040f40c0947d87ce5575f300044e81a80f7e781e6837a037a1d768a7978216b781868785f43971e438709190, 0x30f0834258770006e608308300002605508442687600085502602600081e6837a086b0257830550844268750008550840840008550550550006e602502500037a46346287187284682a6c068d8733747a28740008508550db8730008500ca872, 0x43a87435650f3560008778783563560006b77f843c5bc60187944d45185635645383136935600085035635600043d43c21544d45370a36b45035600000d7c82153565bd2150000941b17d94f487900040c21d87800081e6838187a0875876783, 0x6870df82081e6831f07a037a1d768a7978210a68347838300a837468e86e3871f34ac87c00085b4ac4ac00037a1d74b11f387a69f4993740a678387b00013d1dc87a00085b4b14b100018f19043887700081a86f6ff81e6837978217a043d870, 0x77182f6898810006e60b10b10006db6b188000082081e6833167a044837a1d768a8218186873733748300026a602430e31842942487d86087e0a264e4401a787f00013d1a71a700013d17d87e00082c3c687d0006db0020020006b73a76df, 0x43c1f044e4fd57a5f35843163560df87750e83245987b3a783187c49987f7917838806c00b179b3853a16957a279d79f35600079000a81b81213981f7b282f88179a79b3023736846836826886923926b637c6c16af6976b139e79d6a879f79b, 0x12d72272200012d72172100009472088300040972072000003b71f71f00088288388200040f6e888300088288200040f3fe6e78820006db4f98810006db6e94f987f00081a82680480f7e385284e1ec7e781e6837976df8216b78206877a0, 0x4191a52873b888a00043843904b07a40e42486988900088772b88800011572b72b00011572a88700012d72972900040f40c72888600072572772500003b72772700003b72572500040f40c724885000094723884000409723723000721722721, 0x25a25988c3cf11110e01041801000009440c0100100002110f93d30f900071e70971f88372188488572588672988872c43886043e43904b43b88988b22410b88c10b00085b3b188c00078588a88b00088a2883b81a43f41a588a0004463c53b9, 0x3a76ce31700068c69238f88f0006ba6bb39988e0003181f23f188d0006b73a783187f88188243971f71e43804b88370986043b72143e88488572588672988872c10b3e52828610f91a586285d3f228701022407a86741a01000082c3c4224000, 0x44d45109085a0a245345088d35085d48513789000085b4854850004510a40a24464503b51d145388d00011509009000082081e6833167a01d730268a7978216b781868788d84b3730b130f7913f16c01fe3f031767668b38684a88e37779b88f, 0x2aa0f58818913a78923108347833773746bf69f6b33896ac3a43a06ab4b037e30e6a63f03182013f16020007854b04b000081830f68a6df02543942542a87808386042e86731087d6023100007e750e50f18f2d74388920006db4f78910001b8]
private def sub_c_0_1 : List Nat := [0x43b04b8940008326df6870df81a7e781e6837a037a1d782181869f3747917830a630f3104993f150e1d918f6ba43919289300081a86f6ff35682081e6833163e58324596df6870df80484e1ec7a037a1d768a8216b78198188267f843d49245f, 0x6df6870df35681a82680480f85284e1ec7e77a01d730281e68337a7978216b78198208187f83163e531749245f2aa0f58813a74b189029f6025f389389450e31083478384b3743933186b36763f13843a868b4b030e2013f030e00018f194439, 0x68a6df6b781868739367668b6b838638569279b71a39e57639c6c51d93f13e70602922a14d26020001150600600006db8485760006e60540540007a01d730281e68337a82181868778384b3743936b36763a831800049957604f317000832459, 0x7b27713026883796898933778336777be6bd7c37c16aa3a46be37c3936af6bb3837bd00067a1397b230268837968968f6bd7626b66d06826847bd6c13926bd00068c69238c8930003a86ce3897c07a239e8480008217a01d737330281e683448, 0x3f81de0006df6870df83249281a80481e6837a037a1d77978218194b11de1db86285d4b06c03183730a60b10546028488963896ba1d93f10604858971441de00047746b0a68970007a01d730267681a7cb68a6877c089589600013d7bd895000, 0x1940344ee0f500085b4ee4ee00011503403400085b48748700085b4ef48500013d2bd31700030e8324596df6870df35681a82680480f7e385284e1ec6b78207f849245f5843171de3a783187f8818821600f54394383e504b86040e3d3869259, 0x50e02584b1f23f13c907a6023f087d4241a51ce43789700085d3f21106020008611940344ee19400004b81a7e781843842918f07a50e3f10251f284b4ef00044837a6e988243943804b86043b43e3172828614851a529f0f585d487144164533, 0x3ce6766b386025938443668b0a20243f81f100081a7e77a01d73026b78186877f804b4ef86089743b18f50e02584b3931f26763f107a22487d42c25942822a3ff4ef00004b3e58326df6870df81a7e781e68379782081886028286148529f194, 0x3c93f53841ff68b3c80530fa3e61ff0001de3560108324596df6870df81a80484e7e781e68368a7978216b78208187a08267f83e50f58814ef43918f50e1f13f142a1fe8603f042e8671f10001d730237a07a0542243f087d8347832561f1374, 0x3737918048527e737a04b02550e18f18e43843b8603172e243e69f88b89830562918e0006db8988980002d78976aa3772da68c8980002e26ba2d72d96aa6c42f48970007a01d730281e68337a6df82181868783478384b3743931f26b36763e7, 0x6976bf37438e6ad6ac3a31ff00081a8047e781e68368a8216b77a01ff18e43952018f50e18e00042542e0a286030502889a3ce42468e6a025605369552015052000082c89989a0003c50663f904c3d989900082c02802800082c04c3050001d7, 0x18f83478384b31850e3743931f26b36763c938413f68b46b37e02401f6a05321ff16548418e0007854844840007901397b230267668868237968468900e00c00a79281c81d79679879979a67a3926b63a56dd6c168f3a66b868b37c6966a6377, 0x37639c3837cb6bd30a00013d30a1f100082c0860860000947d91de0006e90f58823e510b0f50003561f118e6e910b88218e0001f186a81e6830601de30e35601083245981a82680480f84e7e77a01d730237a68a6df82181868788118e889054, 0x4b70986043b1de1b843e5bc30e3e54ef2824924b129f1a51944b050e3180251940007a037a43843904b43b31786043e81a85281e6834481d768a8216b786a88940e88b0863191f168e6a069f30a84685e37462b3773786ae2f32ef6c430e000, 0x7a086b0258757830554268564511de1b85bc19400035681a82680480f84e7e781e68368a7976df8218206877a07f97f80df83245901018e5540f588119418f87850e18e0008326df6870df81a8047e781e6837978198208267f843c43971e438, 0x6c10007b27be7b37c27b66a97c33467b87ba6c100085085504e52000044d4514528564264841104276114ef0003da3db42a11011000085085507d48400031934444d3430007c834331900081e6837a087678305408342530e00081a7e781e683, 0x3a737a8511ec7e71d73024485bc5bd1b834344d4514ef84689145285652002682a6c16a06ff45389c7a26c037c5763696078736b239f2b42914d789d0008574d74d700013d29129100085089b89c00005605442d89b0006db6c16c100013d6c1, 0x6b73a779781868744d45145285645045336536967467400085070789f0003a737a85180f3e589d1de44d4514ef4528565200264533fb42779136948489e6c041369f60721687288f21052546b1405250006db52552500085005689e0003e5, 0x89f31667489d00081a7e718f50e1ec81e6837978217a05bc44f1875f36ff87419430e8a00007f97f882681a84e7e780418f50e87855435688118e80f81e68368a7976df8216b78208186877a043d43c45919430e52589f3166741de1b85bc525, 0x85181e68344868a82119430e4ef52042748489e41369f6072932a22b44d48722a20008574d44d400081e68382089f31667467400011509d09d00081a7e780418f50e87885281e68368a7976df6b78208186877a08a01b844d09046219430e89d, 0x7ce7d95de60700003b4097115250006b73568813a718e81a82680480f84e1ec7e781e6837a037a7978217f97f843d43c18f50e87855452589d1de44d09d6743e52a24628748726ff69f48b3740be7917a26c08732a200045185644d4527a037a, 0x78384b3773740843936bf6b369f4267118a038948437e6c057e68e1db1eb4981db0008574984980008508a08a00003c54460db89d6ac8a00006e60da89d0006b268b3847110006ff70e70f00040f09460712870e00052512d03b71070f70e7d8, 0x2f66117976b73a72fb2562a216416054c57e0008573b22a20007a037a18e85135681a82680480f7e385284e1ec7e781e6834481d768a7976df8216b781981868743d43c8813a72a243971e86b7091de1b85bc70f89189287439c19402557a834, 0x1423d28a500081a8047e781e6838267f943c06003457f50e1948a40006db57f57f0007a037a85181e68344868a8a12a225b3d23fb1428a246d69f8728a300085746d46d0008500858a200013d1421420007976df82016416054c8a10006df820, 0x43c85280480f35618e8511db6e988243971f71e43886b88370961143e7211de1b870f43b2f68845bc87488572588672988872c57e8312fd8a38a48a51643d225a2334b418e0008574b44b400013d2332330007a037a85144868a6b72a246d25a, 0x44b6e973a6e83a96e713200012d03b3a93a90003bb6e56e46f66f53a96e16e23a90006f16f23a93ae6f36f43a90001156fb3bc00003b3b63b600052512d71035600003b3bc1db00081a84e7e781e6837a044837a68a7976df8216b782082643d, 0xe70006e60e60e600081e6837a037a68a8216b778383037468e86e6e100043943e86b5250001ec7e718f44f50e1873bc44b00040c3bb3bc00022f21d5643bb0006fc70e3ae0004511328564533a900044d3b54460a41db3563b66f77091323bc, 0x4b96e800011504604600081e6837a01d78216e28724b96e53738347180b76e70006e60b70b700081e6837a078388079b6e46e50008550b86e40008317a01d78218186876e137337c79b8803850e768b3936e20008508550e70e70000e70e66ce, 0x54c00061181a84e7e781e6837978216b78207a082643d43c4596e73a70466e87916c06f18725487ea4630be8737a254800054c5482dd5480004624b97ea0b54638460d06f10001150d00d00001150b50b500037a1d73733748346b369f0b7872, 0xac0ac0001648206df16054861118e81e68381a84e7a037a8218a12dd2f654c6f237453e4fb0261f343e6e988253e00081e6837978186877a07917836c037c3897a27c089638f39e69e6f200037a7f97f869f64537489e783554631878025439, 0x3773856ba68b39353e0006db53e53e00085553e53e00050a69237c6af6976b139e79d6a879f53e0006e60b350a0001648206df16054881e68381a84e7a037a7978216b78183a753e0462fb5258826e91f045f50a0ac1f378369f3741600006e6, 0x83068e37a37481e68387285181a84e7e74487976b782643c88218f2e82cc87f5481f30264fb25a3874b46c023538f5ab25a0005a55a424254800000d2cc2cc0007592cc2cc00085550a50a0007a01d782181e8186878316e137337c53e791880, 0x81e68343c7e784f7e33a91b818e7e41de5dd80714e84686f3ae8921647a08217978746df6b78204394385250256111602f66e125a8a13893876c025a00053e6f250a7188313d225a43943b2fc25a0008197a01d782153e6f250a8343776bf68a, 0x7e784f7e43a91b81de7e318e5dd86f80744b4387a082179781e6833ae8741d768a14e68e16053e8306f237314e00043c43d82681a84e7e784f3a97e31b818e7e41de5dd86f3ae8071ec81e68314e84689225a44f3bc18714e00043d82681a84e, 0x6e608b02d4251600007a037a85143c43d82681a84e7e784f7e47e318e81e68344868a7978213a91b81de5dd86f8073ae87444b71f43852588361172188414e8852a272588672988872c25b57e3d253e14287246d14e00043c82681a84e43d, 0x7f88318812591f044e8771763ce1a052585f2954596e72950005253af83181e6837a037a82181868781a53e8726f250a37483484b7188303843930024c625a86f5e15dd33733a4512950003bc56456f50e5a42958078655ee5dd3de10d16025a, 0x64540389f48436b44162457e7335ee0008508550a557e0003ce61181a44e1b844d45145285645042745389f4841cf3f24264133aa3b786b0fb1333d03d63c917a4fb0002a285814e43c43d82681a84e7e784f7e47e318e1ec81e6836b78207f9, 0x6f20ac54c45f2e82cc1615a53de0256f30006116b73a781e6837a037a82181868743c04654c8726f250a37483484b6b33843930b74c66240002a26b725914e2952563ce6113a718e81a84e7e781e68368a8267f943d43c4590466f162387209d, 0x18f2595ee6243af6113a743c43d82684f1ec81e6837a037a8216f337425a69f87225a0003af7e47e37a037a82181868781a50a37483484b6b33843934c671125a86f5dd1de08b45125a0006e608b08b00081e6838218186877a082643d43c783, 0x50a83484b3931f24b33c913f1654553ca3d616825a0007e337a82643d43c69f54c3742e82cc7835a51816e06f30008502616e000002589b02726100040c0940ee1810007c77596e01812610ee5510ee00081a84e7e718e29514e2a26b72563ce, 0x25a67639384b37337c7916f28966c06f36ce6ba0d64590b749d25a0008500d60d60001150d60d600081a84e18f14e2a26b72952563ce6113a77a037a85143c43d8267e784f18e1d730281e6838218208186872593af5ee62425a1f06f38726f2, 0x85645325a00081a84e18f14e2a26b72952563ce61185843c43d8267e784f7e318e68a25a18761f85344d45145285673345363d1b71b700081a84e18f14e2a26b72952563ce6113a743c43d8267e784f18e1ec7a01d730281e683797821818687, 0x6114fb1b743971e52543b7091a01a31de3b75dd86f8073ae89187489219402555483478384b2623743936b371119400081a84e18f14e2a26b72952563ce43c43d8267e784f7e47e318e7f91b72fb62325a1de5dd86f80744b1b700044d451369, 0x39368b1210001b411e3c929500081a84e18f43c43d8267e784f7e418e1ec6b77f97f883188136b44e85f5e186f8073bc50e1b700014e43c43d82681a84e7e784f7e47e318e1ec81e6837a037a7978216b78186877f97f88582a22953a72563ce, 0x6ba6ce3841210001353aa1cd81a18f7a037a85143c43d8267e784f1d730281e6838217f97f850e87855412144e0901ba3c946246c13f8343736e06f269f12100081a7e718f50e7e41ec68a8186877a05e186f3bc44b85f1b32951218346bb37c, 0x2842863e74123ba01817a4223d52131334033d600012d0180180006db5211b700019414e18e7a01d730281a84e8216b78186877f97f844d70945145271e8564504531353aa1cd1b73a725a1218075e144e1ba3c967612484b37337c7916f268b, 0x2842860fb3c94123ba4220180120003ca04b0663c53e03e440a1a11a33e73c93ba3ad0112833ed3d600004b06642770a3c54460a54053e03e440a3d62011a33e73f43c93ba3ad28417b4183d201201200004b06670a3c54460a54053aa3b73f3, 0x8920257833180844263fa48401222764a3d63af10954b01200042601810e3af3d60003fa4262270180003ce3e03e440a3c371f72072272372472772872972b72d43943b04b30106643e3c544670507d42770a0a572e0123ca3d63aa3b73f3165, 0x2554c8921908910120006b73a77a037a85181e68344868a7976df82181868750a37483484b69f6b33938727114b437e23368e6a03d28461513896c03e00006b74385252fb3a76df8202f661143986b7a082179781e68381a7e78748196871b7, 0x3ae44b87443943852586b61143b01288153e1f01a04fd6f256f86d50a08428684b4263b72a11941a13e701200085570519400043861152543943d8267a082179781e68381a84e7e787419414e43c84f18e1ec6b77f93a72fb0122563e07836f2, 0x81981868781a89202583478384b3773743936bf69f6b32e238971161f6ac0822cf38e42464d62707a32688b66f30c12100081a84e1211b801201200014e43c43d82681a84e7e784f7e47e318e1ec81e6837978218208187a01de5dd5bc86f807, 0x68e4ac38712100043c82681a84e43d7e784f7e41b81de7e318e5dd86f80744b01243886043e43904b43b3ae5bc8324596df6870df1ec81e68368a7978218207a07f97f812114e8910f51210001f087b14e0007a037a31704b1d730281e683821, 0x87e17e3db17e0007853b03e000085b18e18e0001311cb3ac18e0000128324596df6870df43c43d82681a84e7e784f7e47e318e81e68368a7976b78207a01b81de5dd86f80744b43943804b43b1213a70101f08774fd19f61f50e025834830865, 0x50a00044864e0204854d829f2aa5f74fd00013d25d48500013d0200200001150200200007f82566ec3fc3054248674152aa2b448544b00081a18f8326df6870df7e781e6837978218207a01f044e85f14e18e1cb87c85c49913785d3e0168590, 0x79768a1d737a84e6837e784f0120df83245912144d70945185a71e0a245388218f45032c17e87f0106e96ea6eb44b3ce86040e3e54fd09035069f3747830a650a80729f89046b4d854b01000085b54b54b0003ac3b90ec54b00037a4d24ee291, 0x1113f45ee0003b13ac17554c0003c50663b50a34313b500044885a07f64e50a00013d07f07f00011507f07f0006e60360360006e602102100081e68381a09044d1b80124f61210000941220120008267f843d43c7a081a68782081e6b78216df, 0x1728742f4022273b03b11111370fe4140170003b13ac17c3b100040f06607a0a45ee0182874136242273b040511101b3b15ee00040901b01b0003b84132273fa1a43f41a51d242762400006607a0a44412273b03fa4052873b81a43f154c200, 0x1113d63bf62432466f41b66f0000fe4143e963d66f0001381d23ad63d0000a406604e3bf5ee3dc10d6240006e65ee5ee00004e04d3dd5ee0000a40660a54277324311341cf3aa1110004153ea44d3c53b50663f90a40a34243f807a41a42e5ee, 0x12d4090150150000174460a406641504e3bf6244273240a513863d41b2263b23e921625b4053240003fb0a406670a3ff6f342644170c70740042c42d2262260003ff0a406670507d40b42c2276f300003b40b40b0000174460a40664153ea, 0x40f3fe0174460a40664153ea66f3240150a54277324383db4313f786c6e93bd1763b201500040f3fe66f3243d10174460a40664153ea4264330187057323af3f83ff41a43b4271351cf86c1d23df3b23b73f41a025b0fa6e93ca3d5015015, 0xfa3f342c1a673204e4333df1110150000a406607d7074414104233f07130a570871442f0fa00040f3fe0174460a40664153ea01507d7074414237130a57324407143fb43b43442f86c1cf3bd1a03aa3b26e93f210d13425b3c93d53d117a015, 0x3b43c040a7ce3c37d80ef1b11225dd0f90001d787f88188210b43971f71e4383e504b02103688370986043b72143e2828848618851a572586288628772988872c0f950a01586787d43f4210a20170003ea4150174460a40660154241cf3bd, 0x3b446a45f48717015a3ce3c00001571593da3b40008048078177ea44d0fa4667fe16e7ff2421118101345bc0821a659750d0340244313240001871884381a600040c40f7ec1340000941b17d945b11100040f40c0940ef1050f97d87ce5560fa, 0x37a81e68378337482a68d84b0c08186873930a80de01079782081a01714e4f680780432407f3c017086002050a66f0003024381703b404b02161664d04f08243417000040c40543400061b5da21d40500046a45f48717015a3ce170000034036, 0x64d0007854864860008048078177ea0fa4804661577fe16e7ff2421118101341e81a64f859750d1620340243d96f400081e68381a7e787787c16b8541a65976f300045984768a8466df7a01d73028198210a68343776bf75b7123a45766a07c0, 0x4598477a068a1d70a684b8466df3028198218343776bf75b7123a45766a01210178186873936767183a838e6bc7c00c00a881e6830de82081a4f632485a07f6f44514530a24501cb85c13748664d3b486002003450a32400030204b02103664d, 0xfa4667fe16e7ff8108791342425bc59707e08218764d4391700001d707f17086002050a1700006c068d3893240004598471218197a01d78210a68343776bf84b30237a75b68a7976df6b784671282a3a46c05766a001766f6f33a2324017000, 0x59718a4f500018a18743918a0006db4f54f500081457957b7353c000045984781a4f68048078177ea8217a037a1d70a681e6837833746b768a79701732482a30281868784b39367684969584268e86e3870be1218340a80de0108203c017044d, 0x8041703c04f50340364383b48824806e97e37e40fa3da5dd45111e1700008048078174f570945171e50a4f50008826e98047ea18750a2951b44803c915950a00061f5977e324246650a0008048078177ea0fa48046615715916e2424f53c9879, 0x51150a0007e743971e04b70943b85318c18a2cf85c51515a7ea8044f53c948015964d0000940f94f500081e68381a18f0344383b40004598477a037a79781e6838211d70a678337401732482a0be1218340a884b6878180de82081a4f68077ea, 0x38786e3186b33896ac3a41707e71ec14e3b450a8104a87e37e41f248e6ff86f64d51e8045dd11166f70971e0170007fe6ff30288243a6e93c913f50f15902401f48653516566f0007e67fb55164d0007e716b64d8821876e944f85345150a295, 0x1f21d04b066f00081e6836878180de7978218207a014e87c50a0007e47e31ec1b88795dd1700004598477a01d73028186870a684b3936768198218343776bf0a837a81e6837833740de01068a7976b782081a1210170be32482a84969584268e, 0x6b782044e14e3a76f383084668e32438714e00045984781a0170107e74688047ea8071ec7a01d70a684b8348107e37e417045150a66f12411e5dd50a00070971e88244d85a4534514598477a01d70a684b6878180de6b781987f6e93a73c9318, 0x7976b78203a78306e188168e15715a3874836f300085b48348300070971e88244d85a45345101745984701081a7e74687a01d70a684b6878180de6b781987f66f3a715913631848666f0008217a037a1d70a681e6837833746878180de68a797, 0x80450a16b14e66f1b81b14f56f331869f6b338471184215a8816a06f41593c918a1f28534b189414e0003930de46a45f4861f23c916589a3c817152b5c82528693fc6f400081e6836878180de79782015715a48715a00081e6836878180de68a, 0x1593c91d92011fb3c81624f81eb86129356054e29704f5522970007854e64e60007854ad4ad00040c2a566f00040c29850a0000174598477a01d73028186870a684b3936768340a882137a81e6837833740de01068a7976df81982081a7e7468, 0x3740de01068a7976df6b731869f6b315a7118818426a068e8461ff30a3244ad4e66ad29746a45f4864871440fe8611eb0211650fd3c81fe3ec3ef2af0210003c91fb1724f83d015102119d48053454e0210006e603e54e0000a68426ad3a4302, 0xa28614502b32933505f715a00013d1d815100014e4f64598477a01d70a68340a86b781a0213a76f387f0fa88270971e02100001714e45984781a4f680749066f50a7ea8043c08197a01d78210a68343776bf81868784b3930a837a81e683783, 0x41617200081a80749050a7ea8043c07a01d73028186870a684b3936768198218343776bf0a837a81e68378337468a7976b73a77188306e13a868e3876c032438f8464ad4e615185415a0125dd73557b57504f15a00044837a44d45185a07f88d, 0x84701714e4f602115a7a01d70a683482137a81e68378337481868784b3936b371184269f31881a8074903026760de44868a7976df81982044d45185a07f0a24534503501cb85c8614b11371fd85d4861d01594fe0ff5f73ea3ef29186a8672b0, 0x68781881e6b78211d737a6833020a678383484b37439367601714e4f680749050a02115a6b371184217207e39d39f6ad0170008078048177ea3c00121b14f55dd73557b7e604f05351c7ff2425bc07e08219d66707e00021231966319d000459, 0x5742817200082c0570570007e605308242404b02443914e15a00050d5102cc14e00079468520210081a6796cf7633993730b179102168d07e00081a0210210000ea51a37a3747911d730244837667967837b0098807a40210004598477a081a, 0x342541202514e50d5101fe8130217f77ea15a00068582910043886043e2878621a41eb85e1a62cd3f188110b1fe00070c28718b3b81eb0006db00300300037a51a0010020000010023740010006db00100100017286002843814e172000086, 0x13788c85c1cb87f6e93383da38186025b3fc3c00006db51d38100043d2425bf2b00001002026850b105383437717280f7ea51c8132421fe70945171e0a214e4240242970000121b15bc1fe00037638117200010068520215a172002373054083, 0x85d3e044e1684933c000051c16e87f6e98913a76a04ad24e3814b100085b4cf4ad00044c7dd2c05134860007c72c02c000068582910080f7ea81351c2421fe4510a245070971e88244d85a4532b05bc3c085d1b585e85433887f3c000085a136, 0x76339937368d79129700080f7ea51c8132421fe4cf00044d70985a71e42814e0284b100020210068501745900237379100302180f7ea51c8137fe16e7ff2421fe44d70985a71e45388218714e0253c04866b779768a6f21216c06a74b21254b1, 0x63407a4f80006db4b14f80006be1397b23026883796898333732cc4384392fe2d04b14b10007886cb1397b230268837968986368c6922cd38e69b6d86ba3914b10007fb14e8783c000079468520210045915a2973c00574b14cf81a6796cf021, 0x67d68151d5340007c851d51d00039c6b169b38a3a33026973773786966c04fe6766806af37c6c86de76a3917696ba76839a7666d27647ca6d051d00038539f6c34fe00010043886043e43904b1a62cd82e8808812d04f810b69218a39e2ec3f1, 0x7ff16e7fe80480737302508350d5104f826b8662cd79b44c7dd46a26b00020268504b37718b1eb2d086241269e26b07a60b39a2e663226b0001002026854390253730ac4f88468665343776fd6c84f80006db5345340001397b2302688379689, 0x1150cb0cb0001008346b36b23846de00068520210083437778368c71584139a6d200010068582983450d51060b2cf7837183742fa6b366700067a7162cd60b00068520229745907e80f7ea51c44a3c043886043e81371e7091b10124cf439, 0x2e21904b26a569f57c49357b2e61683234ce26b0007854ce4ce00010007e68371671581e38203683d6f70001006858298343742648621a58612823e518867a6956de6f582e7183846f600010079407e3823a76b767783d6f46f500082c0cb6f4, 0x1a58622642877833e76f718a59726b00086085c8612820ff41c3d321432300082968529745907e80f7ea51c44a3c043886043e81371e7091b10124cf43904b43b24280401726b00108640e6676d23742646f68625971a58612823e54176f7034, 0x7d14f67d77e718f5112cc51520f22355457c00010029707e68371681e38283d83e84438200010075b29700010045907e29780f7ea51c81324244a3c043971e43804b70986043b4cf0121b143e26b0b10828346674243f807a86742885a015323, 0x6fb0008337717b23026886dc6f72d72ef67a6933756fb0007b47b668f7127b82d96a27ba6f700007e1ec7f07e618766718f5128048532e843a44d45113485a0a28014283fc6312280246f60004243f822822800040c40f57c66700080a7eb7cd, 0x2cf7837183742fa6b37080008608420b107e86285d28886119f70842840e3fc8673f28682b50fb2853cf4242140a20826096090001ec85a44d1b887970843918744f70800010085a44d86983404b28742407a3e718a8535126fb70800013d6fb, 0x3e30001008296852021a58612882823178600b183407e7e77fb7e642840e3fc8673e54104171b919008222804b3e31a24393f318766730c5978046163290820008600b107e7e70a20824514368537085158078045da08200010068582983460b, 0x71400071e71071000009473b71000082c3b560900007e1ec8107e67fb44a8606f643943e04b08243b0820001008296850b178337407e1ec8107e67fb44a7f06091a586128208285a86944d4101b887986a3e343904b3f801532308200018744f, 0x3f872b23c72d3e072e13613773b88c85c7441cb3ce3c92331b44b23e30906f600073b73c73b00011574373c00011574273b00072e73b72e00003b74173b00003b73f72e00040f72d72d00012d73e72d00009473d72b00040f71471400012d73c, 0x74100040974d74100040c73f73f00040974c73f00073e73f73e00012d74b73f00012d74a73e00040f09474973d00003b74873c00082910007e1ec8107e77e67fb44a0b183438278308243818718f6f685330544d7094516097100a2453714450, 0x8075e90a24243f807a8674280280023730250833da43413612485d3e06431d01bc2273e769e5ea2b22b200074974a74900011575374a00011575274900074874974800003b75174900003b75074800040f09474f74300012d74e74200040c741, 0x4b84d123d23569f4d06f23183736430007854d04d000085b4d14d100082c05e05e00079410081e68368a82044e64e1f087e4995ea0007447452b204b3053da42813686a86785d3db7465821a22b20006db58258200010068520207e18f804631, 0x8107e67fb44a7f018766718f5128078048532e843a44d70973c45113485a71073d80145371473e5e932c72b73f50a72d7415e672e74273b7437487492b286040e4283fc75482b6878188196b76df79768a0de5ea8818913a782446605e68e23a, 0x18b88c4ad85d1443a747188115747100010082982a74b68d74c22e74e00082910084689182a74b72c74c23374d00085b4c774c00011502b74b0001002026858295128532d72e284682a68d89837474a00082968520245901726b07e8286f61ec, 0x59e64e22e3275ca08600020268504b3771eb6ba41239307a63274f00082968581e6836878180de68a7976b782045907e8281ec7e77f00170342e24b274d74e47169f32486e3a737868e79b83074d00010082968501745907e8287e74b285e22e, 0x74d00068510079482982a68d3747e67fc8281ec8107e77fb44a8258277f080780482b68781881e68a8326834590176437836f643971f71e43802504b88370986043b7211b887943e3178845da74a88508372588672988874d74f79b6a02cd086, 0x3e72685df60c5fd7353083276687ca0005125112da75300010082920268582a68d3747e73776ba75151174a2e67527510006db6a375200074b4650365152cd2d088075100009412c7500001007e781e83268346878374a0345152cd79b8802d0, 0x8107e77fb44a8258277f008666743971e43804b70986043b1b887943e74d2367fa7f37f47505cc21275168c69275374b4664657ca51560b2cd0be88110b57f57d8010860006db57d57d00010020282982a68d0361936ba86218a2882872713ec, 0x8281ec8107e77fb44a8258277f00868541a674d82b81e44e75168359743819008600081a44e44f7510001008296851a682a68d3747e77f066751143971e43819004b70986075243b43e75375169274d00010082968582a68d3747e67fc8281ec, 0x43b43e19f70886137328886686218b1900006852021007e67fc82808667a8771ec8108258277f07fb80780482b6878188206b779783244e0de1f04590176435da87b6f643971e4383a77098606e185343e37379b02508379174f1900007e67fc, 0x1eb2d06ba85d88069e39a2fa0466766b94594680820256f40be53b6776b816539c3863807176c56cb83e38e3968204af1f23ec3c927f0f50820007854af4af00068520208667a7e67fc8281ec8107e782582787719066751151543943804b860, 0x43b87943e74a0820344684658328650292367fa8647503785cc6ba21259d2dd2df6c80820002027957941006858277f07e67fb44a7fc8281ec81066743943871e70908667a04b43b86043e74a1908467e782551570837379186653468d37718b, 0x4b8281ec8107e66950f568d37485e4717833771eb0250836ba4120cc07a6322fa00082910068520237879185e86437369f0bb6f30f50006e60bb0bb00020282968508667a7e67fc8281ec8107e77fb44a8258277f066743971e43804b709860, 0x7116b30860007e67fc8281ec8107fb44a8258277f008667a19008280780482b6878206b76df8320df4590176436f643971e43869504b7098600f543b1b843e68d5da74a4712fa3b408200082910020268581e6836878180de6b782045907e804, 0x46510b0be57f57d80147100068c69e2d02fa00088f1902d069e19000038f2e77a251151538960b1900001000f50f50001d70f50f500013d7be0f50002021006858298257e67fc8276878186b78326f24590173733746f683400184b8303933a7, 0x37343886043e43904b43b19075260b2e75151900001002026850f537379143886043e43904b43b2e25151906c03912fa3974716c937718b2d04af8800464594b00ac1900002cc4384396c82cd7c36d87c12fe6b14af0004382cd18874b881466, 0x70986043b43e1908344717088655154652e203671508200010068582951285374a2e76fb7523744710006852027e67fc8277f082808208682b66743886043e43904b43b71e7091ef1ec8107e77fb44a82537319085374a2e7752190000202685, 0x2c12c10004384394712c36c82c104b86043b43e2ca2f56cb6972d52c100069683476282247100010046146702574032e0007c732e19000009416b1664f41ec0860001007e67fb7f08277fc82582844a7e71ec81008208682b66743971e43804b, 0x7912e22dd68d2c56cb3770b78666d80b54710001002026852c10b58460d04580258347833772c46c92d500067a7160b52c100043904b43b4382c12ca7082d50b14f815a15a00046a4670292d50004644610292ca00043843951051732e86574b, 0x80f7ea80780408651c43d26b83244c7fe7ff16e7dd7cb6d024281343971e43804b70986043b4cf87901243e19015a50d59759932e2c12e22dd2d54713744f868d82a15a0006852023732c43886c94f80001002c17834712c3471000100202685, 0x4f47bb7ec1e751b7d30ef55a53b00040c40f0947fd22116e7ec7bb2422d551b28a32e00043d24251e2d500009440c4f47261ec4f37d30ef55a26b00008280f8077ea80408651c8137fe16e7ff43d26b83215a18714e48615a000685829100082]
private def sub_c_0_2 : List Nat := [0x81e6836df6870df83268a82030502442864e86a05701f00205442a4fd5ea3e55ea0006858294510a244d85a04b0254248670534280010286f300016b1874866430008048077e27e110c0125e163200040f09440c0f76e310a28a16e7fd221242, 0x1251bc85d6650001006852028670534288600283da00213637385d6a71bc5ea0001006df6870df83268a0a25ea4243f886705304f4282540285c100208304f00079410007a86742866586004f74442a4b83ce21904f00013d219219000794100, 0x66500008215a7e16f97e226b16b51c32e53b63270971e18766550d08200010068520270971e71071472b72d72e73b45144d85a45332c18f0a280424243d7ff16e7fe87864344a81e68a83268348c6f304f1235ea4243050244280570023736a7, 0x74463f03684b3737916f26ba3772958668547c10006852021007e33da11e13683485d3730541b57916f263f6ba71a63f0007ff7fe2e862e80063e74d74f00040c74a74d00019c27955b74a00012d19c19c0007fe16e7ff6656f600040c40f7bb, 0x8130007e37e463e5f02e87f35177f700040f40c0947d87ce5e77ca00010020268580408216e7fe7ff5f34f570971e71071472b72d72e73b18744d85a4534511342426f643d8077e47e37e05105a42e874f18f62e81e8326834594900900345dd, 0x43d8077e07c18787ca56618f8136b785f87f3a78147c100081483281400068520282981e68370971e87856671071472b72d72e73b45144d85a45332c0a24504590176f304f3501214b24d24ad4ee2068140008787ca5f31877e07dd2c08007f7, 0x69f4b24ad5de3742353e011f12568c0170007e083245968a6b782151087888285a3a787f1cb18e85f8615232b341586a8670572245681762b30006db52352300040c27e82100000d27e27e00080408216e7fe7ff5f34f570971e8821342426f6, 0x81388244d85a4534512426f67ea85f87f6e98910173e34ad29533886411f1b585d56800040c20f27e59b4ad0008296850827e07fe16e7ff43d8045f34f570971e1347c182151081383201781e6834510a245044d85a4532427e47e3350121343, 0x6858291008541201b584632485e8470006852027c116e0827fe7ff5f38044f570971e18788244d85a4534512426f67ea7e087f6e98910175974ad29533886411f1b585d8220006852020827fe16e7ff43d8045f34f570971e1347e07c1821510, 0x5dd4ae1218220000827fe16e7ff43d8045f34f570971e1347e07c182151081381e6838327974510a245018744d85a4532426f67e45688221cb85c13785d8478745974ae12156800085b4ae4ae0008048077e30fa5dd44d4513500a2450874000, 0x6834596f32b35682d682287f6e98910175dd29563f83440e2dd3e563e2af31001700080408216e7fe7ff5f34f570971e80743d6f613444d4510a24507c17e08215108138787ca2b356818f81e68383279785a4537e47e31cb85c13785d847874, 0x7c100009440c20c6fe2732795167c100040f40c5e65647cd7fd27350f5680007e47e37e67fb5e63100001008047ea8070827e47e37e07fe16e7ff43d6f65f31344f544d70945185a71e0a24538821874507c18215108788137ca82081e6b7832, 0x70971e18f81487850f2e851043c0105a456881400040c1872cc2675561ec1ef5687d129451056f43d27350f5680008048070827e47e35567ea17070971e18f1ec7e73100177e05e656456866f7c101081481400080480755644c1ef8007c1558, 0x8826e94510a244d85a8077e47e35dd2958343730b10837916f26ba39367668b6b882243405742830502865665600070971e44d85a0178047ea8070827e018f2d682850f8780285524280578220000828078043100177ea7e47e37e05567e7170, 0x3776a08668740002026850838826e918716b7e47e38748780255e67e605463a37729568c6925bd3478740007e37e062d7e651050f2e887400079539335467668b68c69e3858470006852021007957940827e083245968a8186878044f570971e, 0x6852028040824f544d85a45345116b0177e037308368c69212534785d5bd1bc82887b0008291002026850827e08044f570971e88287f4510a245044d85a4530177ea80768781881e68a01083268345965635069f3747917830b18478746ba822, 0x6c43628900002026851008343737913553546ba89b0002026858297947958040824f570971e8826e97e087f4510a245044d85a45337729587b87c37469f6b33503820e30e46776816806763958900006e60e40e400010078368c71535487c000, 0x5cc1908a400012d7c81bf1bf0007e67fb5da8a30007f87f95e18a100011f1b585d1b50006852021008040824f570971e8826e94510a245044d85a45316b0177e089083437308379189b75268c3506ba1243c91d01bb85d82811f5bd3433467a2, 0x87f18744d85a45345116b0177ea8077e47e38905dd2958340831b58643388a18a38a65bf2448a58a72e88900005175100228a70005bf2448a446a4698910d08a600016e16b8a470971e1871968a58a40005ae5a52c08a500016e16b1b11bf5bd, 0xcd5bf2c08a98216996766260e43323306da87400069368d6997b53736a369238f69900040f8a98a90002c08a88a900031373663e8a52228a800082c0cd0cd00009440c0ed21d19650f8a600010068520287444c8040824f570971e8826e97e0, 0x68c89b8740006e60910910007941008292022976857950828044f570971e8826e94518077e47e35dd29544d85a4531b58647b782a8347e087f89045909d8a10e36778740a245018716b0177ea4630d08911ec8a41968a648a2447da50f5666f4, 0x6f37400ac37305464037786668c8541bc3e38aa00050f2e82d65105a484e7e78900006852020828078043100177ea7e016b4f544d70945185a71e0a245388218745087f6e98904594638740d08911ec1968a648a09009108d7155983732951b5, 0x8741cb85c13785d7cb01084e6d044c1ef8002c08aa8ab1b91261bc69f7523748ac0006852027e47e35dd8a18541b509d09e8667183738ab0006e609e09e0001002026854510a245044d85a4531cb85c13785d70971e18716b0827e37e045945f, 0x4ae05402587b8323778002c06ba64062134d4ae0006858291b91261bc69f7523748ae0006858291008541b512067a84685e69f6933898ad0006858298070827e47e38048144f570971e7e07ea01731016b1878908785e64510a245044d85a453, 0x62169287b16f3474594634f25985bd0d213f1963305074ae0006e60d20d20008291002026858040828144f544d8744510a24501cb85c8077e47e385a4538ad5dd12669f37479113785d8ae70971e7e07ea01731016b1878908785e609078348a, 0xec0006db5675670008291006852020828078043100177ea7e47e37e081416b4f587444d70945185a71e0a24531874501cb85c13785d1d08908785e68ac8ad5dd1268ae69f5663748214ae67a68375215181e89b35444c8002c03777156ce517, 0x85a4534ae75212589b85d37788d1bc69286184e56634766f8212ae5175677d616f8541514f259881419655f2ae00085b0ec8140001397b23026883796890660a40ec3b988d3b83ab0eb0ec0001397b23026883796890660a42930ec3b83ac88d, 0x1008040824f54510a245070971e18788244d16b4ae0177ea67a71682a2ae37337483468d69312634839b85c1cb6e92958915981961260002026851008040824f570971e7e07ea01780731016b18789068381e2c044c71667a8784510a245044d, 0x12500020268510079562187479168c3776ba34d8ac6be8ad8ae00039538b67b8ad0001397b230267668837968968c69e3773783856cb6b93988ac00020268582910037337483468d37782a2ae6c95bd33187400067a6bd3442ae000202685829, 0x8291001b512068d37485e68c85489b2958ae0007941006852028040824f544d1261234510a24503508077e47e370971e7e07ea01731016b1878908785e688285a4534ae7cb88d1cb85d87f1253a76b76776816b68002c08ae2951b583468c373, 0x1878908785e64ae79178387b3776ba1243c91b984e56648a2b36f30548002c064062134d87b0001001267830828044f545144d85a4530a245035012312585c8ae13785d09070971e7e07ea01780731016b18789087868c87b1bc48a87b000685, 0x1d08ae87b37337468d6a582a1411248462ae3c95981b92e884e56648a2b36f36d044c2c03da74053602082446e1250001002026850828044f545144d85a4530a245012635012312585c8ae13785d1d00908077e47e370971e7e07ea01731016b, 0x45380066f7d65f08016263311b532c6633046412b74ad16f7cb6d074082245f0010e42c86541260002026858291008070827e47e38044f570971e7e07ea01731016b1878908785e64510a245044d85a4534ae7cb12635009012312585c13785d, 0x7d64ad5bf5f08016636263043316412b71264594db0e46766540351260002021006858297950827e07ea01780780431016b4f570971e1878901253738344517e47e35dd1b411e4fa33a8a144d0a24508785e64ae2b32c082144c5172445bf85a, 0x11e4fa33a8a11265665e17e718f59b2e88a965685f1260002021006857958078041253738340824f54517e47e35dd1b47e011e4fa33a8a108b44d85a4531b570971e7ea01731016b1878908785e632c0a24504ae66f8212b344c8002c0517244, 0x6778a12c856666f8215172447d65bf5f00838014db6266f43306996cb3321250007e71ec5bf8910832b32c80004594630d02b30001150890890006852021008070827e47e38041255dd4f570971e7e07ea01731016b1878908784513738341b4, 0x5682c80008048075561ef1ec8007c155856480e1260001007942022976854ae0828078043100177ea7e47e37e016b4f544d70945185a71e0a24538821874508908785e61255dd1b512679186608985411c87f6562953a736844c8002c08347b7, 0x71071472b72d72e73b45144d85a45332c18f1ec7e73100177e04ad8a15e159b8012e82cc5f357a6547c18324596f304f04f00050f5387fe16e7ff7e37e45576540006b744e3a787f3310008048077e47e35567ea17070971e18f7e012618162d, 0x4f0006852021000827e47e37e08077ea8040174ae12555617044d70945185a71e0a24538824502c868782081e6b76df7973310df6833a75dd04f87f33c36d1cb1f08804ac37308b8340170006852028048077ea0827e47e312555617070971e, 0x7e31de1b85dd6560007e04f61ec7e77e47e364d51e7f87f90101ef28d04f33171e7091de33c36d1b85dd4ae00080286f56f36d00085280658433c0001ec7e732e18f50e3bc1252c06ff51633100040c1251250002731963bb1250007d67da55c, 0x88244d85a4534514ae7e47e35dd8a11b57c187f6e93382958647c10007f97f80827e00174f61ef65670971e18f7e74ae16b8261875a48786997f37e47e35e68002c044d85a4534517cb6d08aa8ab7c100040f69969900055c55430d6990007e4, 0x87482a34b67a87400068520237368c6923475bd5de0836fc2b38912b30006852021004510a245044d85a45383489b3737527913500906ba46234d6f305464087b0001006852021b529583489b37368c8220006852020827e00174f665670971e, 0x174f670971e18f7e74ae16b1875a44510a245088244d85a4531ec32e7e47e37cb87f6e96ea6eb82259987b3772b387c87435034e1bd67a8a171586182a6ec0912104627403824cd2c11bd00085b4cd4cd0006db51f8a100068582910037468d, 0x45318718f45032c5a48a58782c02e843a5e66998007f37c11bd1cb1b98aa85c86167a71609d0e313782a15162668185d4f257787b1d01bc8141023777525fc3f43042ad07a63b5ef64242441101d01d00040c01d01d0002026858291000827e0, 0x2e81cb1b98aa85c67a71609d13782a85462685d5de1bc7523748746933481bc00040c2ad2ad0007fd20c16b1872792735ae2ad0001008292027946850827e00174f61ef7f87f904f8267cb6d04ae16b7e732e7e47e365644d70945185a71e0a2, 0x64c8142b74f21bd6e92ad1bd0006db4fc2ad0001001cb18e87e85c3db1371bd0001006858297f87f90827e00174f61ef80655c80e5547f385204f8267cb6d04ae16b7e732e7e47e31b844d70945185a71e0a245318718f7342ad4505a48a51bd, 0x71e88218718f7343e35a48a51b52e81bd79186685411c87f29533883462660164c0833302b64594626cb6400e306279c6ba1bd0006e60620620002021006850820174ae16b7e04f670971e3e318f8820a245044d32c3738341b411e4fa33a5f6, 0x4f8264ae16b7e732e32c1bd1de5bc3e31904394385cc04b86021243b4243f843e66807a86788b4281f130c85a01532319f1a53f21bd00068510020279432c01d1bc0827e00174f61ef7f97f880655c7f380e04f8264ae16b7e732e7e344d709, 0x2020a21ef7f87f904f82616b7e71de5bc3e31904394385cc04b86021243b4243f843e07a86788b42885a0153231a58622873e72ad5776681a81a80001008296851f130c4412ad0002021008296850a201d1bc8060827e00174f61ef7f87f9, 0x32b00082920268510085a40e1bd2b33042882824133e530b1a75772b30008614201a528786230400082968510041288b2878624131a430c3f15771a72b300013d32b1bd00001d1bc8060820174ae7e04f632e1bd1a81a80001a844d45385a1a8, 0x4272260183af3f81353ad3b21d22173e94fc0000a40667130a544341442770528942f38200020268543886043e43904b43b85a40e2b366832b28828786141219f1a530b3f22b300020282968543886043e43904b43b8624131a41a530b30c3f4, 0x1d22873f53b81a43dc0002143d31380fc3dc3dc00040f3fe0154fc4463c53b50663f90a343e42f4243f886c07a0182274023b021410e41c2b42113b94144191d21371d13f53dc3b819f0fd6e93c83d51774020000150a40663c538243373242c, 0xfb41d3cf8992110196e940854c1370190004090190190000a40663bf04e7054274450a54020000154023dc0a40663c504e42c4276240a563d1382263e93b22173dc0004020154463c53b50663f90a34243f807a42e88a4273dc41c2b43b9419, 0xa54433ab00040f3fe0193dc4280154463c53f90664384334313f786c36f44407a42c2893b94144181d13b83ab0fb13789954c6e921100040f3fe40c3dc4280154024463c53f90664384313f786c0a244407a42c2893b94144181a53b83ab2b5, 0x86043e43904b43b2ad01688b86a30b44101600040f3fe01544d3dc4280192110a43820664264333fa70573228344443b42c42722641e86c3ab3d62163f83e941917b2b53b70163f52006e93ca01600012d0160160000a40667052273bf3fa713, 0x54b4f25192061683e013740621a20441220400082920268543886043e43904b43b32d3042882828621a51a985c4f257710288b88930b41721100043886043e43904b43b2b301657766801928828241e0160008298613041aa019000202685438, 0x5a401d0006858290827e00174f61ef7f87f904f8264ae16b7e732e01d85280655c7f31bc1a84511de70f5bc3e31904394385cc04b86021243b43e0162115f66682048613041a586285d1370eb88c4f25191690160008296852022888621a585c, 0x8067f404f7e77e043971e43804b7098601de1b83ae5bc1905cc21219d5fb1a80a24243f807a86788b42830c1f185a01532319f1a53f21bc00016986128820432b1a800020268543843919f1a586228741288930b3f216900016b7e718718f878, 0x82910020268521121a3733743262648346fb3775166102c421a00010075278303402546221a00010068520250e50f2042063732117918987522060001932718622110002971008346f774082445e2060004634620312040006858291001ef55c, 0x1d0002020827e00174f61ef7cb6d04ae16b1ec7e732e7e47f87f982604f01680286f69955c8007f480601d43971e43804b70986043b1de1b83ae43e1bc5bc1905cc21220621a85362360b70832526302541245987188904684657f188016000, 0x57d86f0be4db2ad0007854de27100040c09411b11b0007e47e37e083d0ac46445964d1e72260007957bf37c00917443c43d8260161bc20684f7e045983d0ac21a0008550d320600085701d1bc0004461db2230a43563b620f1747e780821f55a, 0x86219f2888612b30001150730730001006852027910348984db5164712b300068520243886043e43904b43b71e7090827e00174f67e751e7f07fb7e64ae1ec7e451585360b7083730254594580460298802d086627118828088155410b8017ef, 0x67a71582a0362e646868c2c13744e668d28889486130b0006852020827e00174f67e701651e7fb7e63108527ef66f55471e7097e311b1901de7e48065df7f32ad43886043e43904b43b2367f01ec32e3730254594582b37167520730d019357d, 0x2026858291000162ad71e7090827e37e00174f67e751e7e67fb11b19043886043e1de43904b43b2367f032e7e43108065df7f32b383437730b7832e23746fb68d51682a2c42dd6c92b300020210068582983437743886043e43904b43b7e7, 0x37751682a2c467a3f72ad0008291003dc2dd68d6c982a3f700040c26d43843b2e23dc00010086f4384397f07fb7e61ec75287778326e02532632d4580673820001150670670006db56932d0006db55532600089427286127200040c40f7ed30c, 0x43b2724387fb7e668d82a79167a37387726e6a53262701928893e72b300020268582910071e7090827e37e00174f67e701651e7e67fb11b19043886043e1de43904b43b2367f032e7e42ad2b380286f2115df30c7f42723823733748346fb68d, 0x6ba6c82df27200085b4e72b300010b07350827200040c09440f53850f7d87ce7d97cd5dd62e73927000082910020268543886043e43904b43b7fb7e62112722b337479168c75237787726e6ba3262701928893e721100082910068520243904b, 0x2050323261930007854cc3260001006852027910827e00174f67e701651e7fb7e62113108527ef66f55471e7097e311b1901de7e48065df7f32ad43886043e1b843904b43b2367f01ef32e8770342e28984682705162dd2723262822b386574b, 0x82968571e7090827e37e00174f67e701651e7e67fb11b1901de7e42113108065df7f38527ef66f2ad32e4ae16b2365cc21243886043e1b843904b43b7f037479127267a7522e61932e76ba86237728869260c2da3272705165bb5f674b2e074e, 0x1002ad43886043e0827e00174f671e7091b843904b43b7e701651e7f04ae32e7e42111932e00342e227268d3733788346fb6a52702e618c8658614e628818c00082910068520243886043e43904b43b67a30b82a37368d7522e72e0000100202, 0x6ae38030b0006b169b6933896aa7bf37c6af6983862e700067f6753912e60007b77b967a7ba2e000010079420268560b3996773737917a26923893772d06c08803910e32cd6c845945f0ac27200010079168d69338938f7a2193000202829685, 0x76b77679000b77538976c7a776d7aa76e7ab76f00f77077477277300b0002e67b27a82e730237968800b7a72e60007b27b37a830275d7b62e737368900b7a72e70006b12e730b37c67b6807bf39f67d6ae3802e70006b16af38669039e39f67d, 0x67b00b0de0e383a00f0002e66c000b7b27b382f30275d7b669b38978f00f6893736b16aa7bf37c6af6a839e00b0007c800f00f0007767a178900f2e778d32738200f0007c778c38200075978b3270007c778a2e700075978e00f00013967f675, 0x10b6ce2b33f10622b30006db56a2720007942026858291007957f360b3732fa19379139967727238f6c039100f3772cf85e2cd8806d87bf0de37c83a82e82d00f0007942026851000f57953737912fa38f6c03913996776c44af38e3a42e088e, 0xf00020268510079539a6767f337379104b38e6be6c42f451604483a45e0740d167b63437c2e60006e604404400020268582910043860b43904b43b70837386043e2fa1937910820174ae7e47e03772cf18a86585e1882cd8802728812ff282, 0x10b18800082910020268579543886043e0827e00174f67e701618c51571e7094ae85343904b43b7083732fa7912ad7e351e7e67fb11b1902bf1de2367f01ef1ec32e7e43108528067ef5df66f55400f2b36ba39a6b92e669218b85d14014f532, 0x7e701651e2367fb7e61ef4ae16b7e47e343971e43804b70986043b1de11b43e19018c51585360b7083732fa19300f80286f5df30c7f480118885e37718b2d085d88014004651845945f22c0830ac5cf00f0004380820174ae7e01882cd88157f, 0x1e72c801664d51e2260007e47e37e72180160000820174ae16b7e04f67e732e7e301651e7e67fb00f18718f5152e818c2b38012c062e00f00040f2ad2b30008a85ae2362ad00040c18818c00019e27e5541880008291006852020827e00174f6, 0x14f0001006852020827e00174f67e700f0108324683b451512151e7fb7e64594ae16b85359744d70945185a71e45388285f82118c1b587f6e98012957ef83486486f0833386011210001d38102e600079521a7bf37c0097e07e37e422620600f, 0x38d2e70006db08214f00068f51d0820001008296852020827e00174f67e74ae00f0108324683b451512118743943804b86043b43e2bf7083737916f22fa68d14f85e79b2cd0170006852023776ba39a6b914f14f00068579518b85d14014f532, 0x81a76337379168d37b3768807a43933773956cc68167d14f2fa02107e7e06f97e245647516b0d530c48c7fb3270000b12fa46130c00082c0d50d500067e6aa3702ff00082c0ba2fa0001150ba0ba00013d2e72e70007717b2302688379678679, 0x1b25775983031c158e41c00013d7824080007c877f40600000a77977e77b3f74020007c877c3f700016e16b16f38272f80b1b11bf1c45cc38200012d1c41c400016f16e16b18719619c5ae3820008292026857947951000176786cf6793996d1, 0x1bf5bd19042c55c73580167141c00050a66f60d42c0006db8007e638216e0ea1d73026786cf4486793996d151a76337378868d39a68c3766b17a43933776be39567d38a37a38b2ff3a068108216b1e744d70945171e8821871965a58a987f151, 0x85749a4440008500dc0dc0001150dc0dc00038216e16b1e71b11bf42f4317d62367da55c5bd42c19043100016b16e1b11bf42f1e78a45cc7fb19055450a66f5fe4310007358016691905cc6717da42f00038216e16b1e77e68008a47d641c1b1, 0x38216e0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb16b1e741c43144d70945171e88218719687f1511b21e859836145385a8510dc4441b2000, 0x49a7de22f1872e85a549a0007eb16b43972f80b1b180d5bd80c3820b102547159349a00085541c47100043943870c2d243e41c0004644630d520638200016b16e1b27eb38272f80b1b180d1bf5bd1b20007eb16e16b22f1871965a53820006db, 0x6cc3a54de0006db7633760ea51a1d73736b13027884486cf67939968d6786d139a68c7a40093933773956cc67d68137a08238a6be38b2ff49a7eb1b216b5104b150d7e374f72f80b1b180d5934cc0004b14af4b10002cc2d143e4af0007eb16b, 0x30267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc00916b7eb49a7fe4cc22f4394380252c746443b6111854e60d58614612657e44dc49a00082c4de4e60003c50ba0660e56806af37c6cb, 0x2ff6cc00916b4cc1872c08785538007f730c4e751d4cc0008504fc51d0003c54461db16e22148b5532614fc00085589d4e70006db7fe7ff13443972f4380252c780b46443b6114e60d546145870e4cc0006db0ea6cf4024067804084486791d7, 0x74f43972f43880b1b170e5931905992f52dd43b5a404b2434e75cf4580834cc0006db7fe1b27ff1347dd49a0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b, 0x4a243e43b18b2f32f55ae18b0007854a24a20006db49a1b20ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb16b7fe7ff7dd1344cc5104b150d7e3, 0x55556a43b59a6e42c757e5ef4268a25fc61a18b00085505c5fc0004597eb1df5cf49283a5ef00040c09420f0f74645cf00040f40c7eb7cd7d156944a56a0007eb5695690002368274c956900023622e4b555500043843968c16b6f40b186004b, 0x51050f43e2ee6100006db72f80b1b14384394cc49a0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb00916b1e77e623618b8514e70dc47186b611, 0x991c53634914504e70a261a0001150990990006db4cc1b20ea6cf44867939951a1d776337378868d3026786d139a68c3766b17a439567d38a37a3933776be38b2ff68100916b72f80b1b118b6107df80c5bd5cc19018b0004393820b102586b, 0x827877863933776be38b2ff6cb00962416f7df3820a66340b14446240007766cf1397b23026883796793996893736786d139a68c37868d37700a0ac6be6cb38b0ae67b0660090ab6340008a52e843a5102c051759961a6240007f375044d451, 0x6247fb23663d0b14590d545848b6ff18b0001870ea44867d16b1e737a8514e70dc85886d4441550f219c46956659966f61a63d0006db0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a681, 0x2ff6cb16b1e74e70dc4c96e449283a6240006db1b20ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb00916b1e749a4cc18b88218787f1511e8854, 0x500006db50915b1540f189a5213ef2490f23d33ef00013d13e6680003eb1e35095740f163d0006db7f843d0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b, 0xb116b7eb43d37a0823933776cc2fa4ba0d54905ef4b930c1df7f940240678040838a7877866be38b2ff3a07f32a029f63d1511e84934f266814085d3e03ef1e317a3e606e07a8675773ea0500f220a5f53d80f10f100013d050050000115050, 0x7b3c63f04361cb0a243f2290003c506604c04b42842e0a307a2294114132852290003df4371380f200082c06c06c00011506d06d0006db1e70ea4486796cf6f418b7f81d730267851a76337378839968d6d139a68c3766b17a439568167d009, 0x3d23c50660a43b02293ff25c40007907b3f93b54452274243ea0a24070790003c50661d10f21a44280a31d24243f507a07b0003c506607907b3c43c63ea0790001783e62142134223ea0003c50660a43b03fb1d13d204b04c4000f21a2229079, 0x3776be38b6cc00916b1e77eb1df6246f40b12fa30c4b94ba0d55ef4900f155c7f406e06d22487d24924b20a41506c0793e558c0f01e33c93d415b07b0001e751a37a1514f256166814054b3ce85d3e019f07917b07900082c0790790003fb1d1, 0x15788245f46972f0f180b1d100016f16b80c1b11c45cc0f100016b1e70b12fa4594ba0d50f00006db18b7f97f843d1b20ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a681082787786393, 0x3ea80b3b500055c16f1c45e32123375cc3ea0008a543a22959961a3b500040c22722900019c2794912270006db0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877861e74f987f, 0x7804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb00916b1e78250f04e70dc4c96e41d13b53b50003b51874713b50000dc4e716b1e71e88581554693b57f37f472f, 0x18b43d0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb00916b1e707b8253b50f01b14e70dc44d4c908907b0006db7f97f843d1b20ea6cf402406, 0x4390790006db0ea51a1d776337337a3026784486797886cf39968d6d139a68c3766b17a439567d6810823933776cc00916b1e707b4f67eb1df49a43d7f87f904f6246f40b12fa45d4ba0d507b0001e718b7f87f907b7d616f7da55c07b0006db, 0x40678040838a7877866be38b2ff3a016b1e77eb30c4b94ba7e40d55ef47707980e7f34db2a029f63d1511f416d4f26681405213ef85d3e015417a3d50790007f97f83931e70ea55c7f406e06d22424924b0793f01f550915b3d43cf6e904b882, 0x6784486797886cf39968d6d139a68c3766b17a439567d6810823933776cc0091e76240798250f00790006db0ea51a1d776337337a3026784486797886cf39968d6d139a68c3766b17a439567d6810823933776cc2fa0090b16f47f843d07b402, 0x37378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be38b2ff6cc6cb00916b1e743d0791df1f082587f0f08824e70dc4394384714c986b6116e443e43b1d12e32c75395a52ee0790006db43d0ea51a1d776337337a302, 0x38b2ff6cc6cb00916b1e715b6fc6107e67fb11b16d0b145948b0d515b0004380ea37a8514e70dc4716114585558a259a16d00072f80b43913470e3820b102586b51050f43e2ee15b0006db07b0ea6cf4024067804084486791d730267851a763, 0x38b2ff6cc6cb00916b1e77e315b6ff66f6107e67fb11b16d0b148c4580d515b0006db7e372f80b1b14cc49a1b20ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be, 0x67d38a37a6810827877863933776be38b2ff6cc6cb8514e70dc47161155551416d0006db72f80b1b14cc49a1b20ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a6810827877863933776be, 0x6b17a439567d38a37a6810827877863933776cc6cb16b1e71f04f987f88272f15b80b0f151c52815715f16d6f42fa18b07b00085b47f18b0006db4380ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a4395, 0x7877863933776be38b2ff6cc6cb00916b1e707949a4cc07b0f14e70dc4c96e483a49249166f0790001e70b10f04597fb0d545848b6ff0f10006db0794cc49a07b0ea6cf4024067804084486791d730267851a76337378839968d6d139a68c376, 0x39a68c3766b17a439567d38a37a3933776be38b2ff6810826cc0091e749a4cc6103820f08820a66344e787f49615107b0006db1b20ea6cf4024067804084486791d730267851a76337378839968d6d139a68c3766b17a439567d38a37a681082, 0x3768807a43933773956cc68167d14f2fa07e0794594560d57e449d48916e07b6fc6ff70e08200009440c7d10ed46307b0001e70797d616f7da07b7f87f955c0790006db1b20797df16f2360ea6cf44867939951a1d776337378868d3026786d1, 0x6816cc6cb6be14f2e738a2fa2ff3270794590824560d544d7094517e37e449d85a71e0a264d48916e1964538828784508a680e32c36187f5951cb3326ff8615f828c0170008292026857947951000176786cf6793996d181a76337379168d37b, 0x7957bf37c00921a0827ff24232e1345a68132e66430820007957bf37c0092262e61e716b0172060826f951c7e67fc08200083d4590ac08200082968520279510079401737681a6796786cf07e7633993736d179188037b68d7a437739539367d, 0x16b7f550256f0f415b00043c43d84f7e780380984d0f10004380f022f1df7e07e37e45f37de28d33c36d56f8010671747f863180e7348006470d045f4e00ac0f000022f7eb16b1870ea5a47e07e78038097de84d0f00007eb22f50d1870ea000]
private def sub_c_0_3 : List Nat := [0x80821f1661b20006317e07e37e41815e61e78075547f880951515f00040f40c7d70f00007942026857953736b56816777bf37c7a339500967639e7c08240be4381962e843a2d60827eb22f0f00f17de5a66f924215b08200040c0941df7eb51c, 0x40c2671f50004385530f06fc8018520676312c015f7fa1f41f400044a0f05287d616f7da5026471e70d06997e21d145f0ac1f400040c40f0942982a520f0f74bd7e780821f2441b25e67d85287cf45d1e772656f1d100040c40f09443c4bd, 0x24b0007eb1df22f21a5a643c7f95a463118785280433c0da5f34650da0002fa02d0da0da0008550da0da0006e66936c06c40da6926bf37f0da0001156e602b05905b02d42a02d00068e69a3956766b93852260008038096317355e662d1f521a, 0xd90da00020268510079479579737379167768179c3a568d3806b57a97bf08237c7a339540d4424470096766b939e3857c08240be4381962e843a2d61f47eb1df22f21a5a643c7f95a463118780433c7e32260da46524b2fa0820000d67a2873, 0x6af69838637f0006db30b30b00010079420268579567d37324b79129f69468d3273983776bb6c50d867b57637c3933898413320006e60d80d800010079188f69332700079467d69438029f00020268579537324b7003a30da37c7c01f400082c, 0x3803b500020268579579437338333238237c70067d6ae38033200020268579479537338388030b7bf37c3320002026851007947953737911f467d33238371688038237c7bf7a26ae38938068d1f400010079479130b37f3820006db37f37f000, 0x3ff0002026857951007973737003a637c0097cb1f47c039f67638d8951f40001007913a339c69388038282e3b54fe1f40001007952026853737910821f469333229f7003a637c3b53776c43ef39c88082e4fe0820007a27c03a43ef00069a6cd, 0x20268510043637379138333271668d6933893320001007952026851f43737917a243667b7bf3a488038329f6c568d3773274360007942026853737a21f467d79737c0097c07cb3ff39e88069e38338c29f841193436000795100676395895, 0x20c4694f900040c0946e30f745e4920f44cc00009440c47f7f57ce49a4ba4c923649a00040f40c09416e2217dc7ec46746114549a00040c4dc4e929447f0008573c244800003b1153c23c20003c23c70ce3c20006e60c60c60002d62d9439437, 0x28a4fe4f916f1ef51453b4691564f316b1e751c7d37cd57b4fe00009440f40c7d50ed1454692214495140004fe4f93064f900009440f40c6e328a7eb1df4f91e772645e1450f41084917fd51c7d27f55584fe00009440c0f76e34cc49216e0f4, 0x5215f561a00009459a0b54fe83e7eb1df83a84049245f5cf1455f500040c09456a49a4ba6fe7f546358c14546959a00040c16f20c23648f4ba16b58c00040c40f09416e2217fd7dc7ec43d49a0b54fe46446a14552100040c09440f0f76e310a, 0x7cf67f74e00040c09467f7d10ed4624577e767f00040c0944dc16c7f57ce46567f00012d40916c16c00016c20948a16c00009440c4ba16b7f563d4dc48e0ed07b1ec7cf48d46280867500040c09483f6fe4db07b63d0000c64480b161a634000, 0x7eb7cd7d123676d7d776e46828a0f752848c1451e74f476e00040c7d17eb17420f48c76e0007261ec4a076d00040f40c16e43d7fd2212424bd7ec76c00067576b76b00040c7d17eb74e75d63d4dc76b00040c0947f57ce46675d00040c0946fe, 0x6e346977400040c0947261ec49245d0f777400040c0947cf0ef15645e7261ec49045f0f77730007fb7e67eb44a76b7702c177200009440f40c7eb7d116c76f76d1076fe7ec77000009440c76c07b7eb76e76d0ef48b4e02a576f00040f40c094, 0x77528a6e35021450f41084917fd51c7d27f555877500040f40c0941df4cc1747747737eb4687e724280821f24416683c46a1450f451c4916fe77500009440c7747734cc45d45f7e70f446849220f4cc00040c09477316e7261ec77445d0f420c, 0x9440f7754cc16f1ef77328a10a6e30f77bc4691454f416b1e751c7d37cd57b4cc0000941ef16f77583646a43d17446945d7cf77300040c40f0947757734cc1e717422b4687e780821f24483c46a4f31454cc00009440f40c7eb1df7744cc1e7, 0x5967e724280324480925a81752870678a00043c43d7f87f95dc21525a7890008507747750000947cc44d45170a3344507740002e82e94387730007720ac56a4cc2c177200040c09440f7754cc7261ec77477328a10a0f74907ae8084cc00040c, 0x7e724280380951c81778d00051053917443d7f87f98077ea80444c78c55a0ac1ec1ef45e78d00078b46307b7700b575d63d4dc78c00009440c40f6e31076fe7cf7ee4776750b578b00040d44277578978a5967e525a78a00040d4427894475a6, 0x4e916b7d64c97a800080f7ea44c4807a70007e078f7fe16e7ff32e7a178e0251d343964378f00040c40f7fd22116e7ec7bb24276c4b90b57a10007e26f97e17e051c78c16b78e26b78f00022f02543978e00078a78d78a00078d7e06f90f15a6, 0x40c7b97bc00021d22f2731965537b90007a144a78e7ae00071678f7a843d7ab7ab0007fe16e7ff7aa32e7a17dd44c0ac02551745e43919c7ab00040c40f0947fd22116e7ec6e37cf2d57aa00071678f78c78e0ac02583e4392c143a7a77e4125, 0x40c0944a01744bd16c0ed07b4646e34a000071678a7ab40d4424477757897ae7c17e17e27ef5dc78a00025a10c7ef0007c176b2c14bd2447ed51722f2c34397c100040c16c7ed00078e0ac02583e0f04392c11967bc4c96fc16f45e7c1000, 0x1f467d08279737379129f68d6933273983893776797167526c56bb38b84143763477278a63400071677378a0b182d7a17ab78c40d4427ae19643a48b22f21a5a643c7f85a44e01f518736d78a00043943804b2ef43b7ae0007701ef1df4a07ab, 0x7477f70008787c17e450a84f5114428078044865e98017ef00040c7f57c10005a65a443c78a0002d62d74386340001007942026853737911f467d43633229f63468d69337c32739838984137775239a6bb43600079520268579410068067b436, 0x43802561143b8222f77e310450d44721e0000941041040004091041040007593c310421e51310400068d62d63c89e8220001962e878a78e8787ef5641e716b80b4426e000f80b0008782e81967bc6fc8018527f715f1ef84f45e44780b00040f, 0x80955288a0002026851000ac37c00937379168d80b7e780324480981787b4c92fa87c00020268510081784d0ac37379168d21e1962e822987478e8786e055287b00087462d44250d5107e08740007e310450d447874000202685100373791439, 0x8990000ac37c00987c65b87c0006851008292020a637379168d7eb82723656a5554b52fa22c88a8983fb4005ac45257e8a286b02574b65b65b0006db65b65b0007e68946114381962e81348018526318980008500278940007fb7e67eb7e7803, 0x2fa8223008aa00037c0090ac65b7e780324480981787b4c92fa8a800016e7ff6f62421345a48a60002026851000ac37c00937379168d19687c7ff6f62421345a478e89d87c0008787ff43d6f624251d7dd8132fa6f489989d000094465467156, 0x62d1048aa00082968d7eb82756a55588a2fa5ac6118a80002026851007950ac7bf37c00937379187c4394380258a665b8a85a478a8aa55016b7c12ec1ec81143e50e86030040d4428225e785287c0004385a478a55016b7c16652ec48e85243e, 0x6348921df1ef16f46951444c50e5370167e01e74f689200043a71e70986f7fe6ff6348aa8ab44c75050e8925378032441de81759989200043a43827466f7fe6ff45e4697261977d65728ab0004424478aa4695a47d67da16b7f68aa000803244, 0x87c0006851007952027bf37c0096343737910a60ac87c7fe43a4394380258a88aa21e78a7e721e00079543a4390257bf37c00986f7fe0ac6348aa78a8032448174c921e2fa21e00079543a4384397bf2ec2e943e8923002f743b8aa0007fe6ff, 0x4478aa8ab7c15505d93375dc7e10f01df43c16b4382744397bf3a681781180633c5581977d63e54695150600de0442ec4bd0766410760008550760760005112150126018ab00086f7fe6ff7e78032448175288aa0000947cc8a80006ff7fe07b, 0x4a31a34e10004e44e22148ab0008574e44e40008574b74b700013d0a78aa0001150a70a700043a71e70987c86f66f7fe6ff6344634424477e58a88aa8ab5507c15d93376010761b807600079587c43a71e7096ff7fe4638a844266f63486f7e5, 0x7472a548c1e77264581455287d87ce55174700040c40f0947eb8272367d17cd48b7261ec74748c2980f75e78167d85287470001008297947957fb7e67eb44a76b8aa2fa7ed82768d43847152561143b5ac22e4b74b68ab86f4e148a2861ec86d, 0x8574c34c30007c063438a7eb7fb4e18ae6f44384e44e252561128643b8af00019643a48b8ae0007eb7fb4e119643a48b4e10007957bf00967639e7c063438a68b3856ff7fe43a0764e17476f44480e707600040f40c0947eb8272367d17cd, 0x8b250d43971e2c370951380c8b48b50000948b38b400012c8b38b30003e440a3c31080f45e28b300040f85740c57c8b200080a57c7f17e780821f01d4f622f7de2cc50d16b7d057c00009440c0ed7cf70e70973a21d8b08b10002e82d65398b0, 0x43804474b5138bc0006f44488bb00043d71e43852570961143b8b940d32e4646328ba0004e44e22868b900087822f8ae8b80002fa0de49a8b700037c7c038a39568b0098b52fa6f476b8b600037c0094c04c32542418ab40d07b6f96fc7ea8b1, 0x7bf37c00939567639e7c063438a37368b38568c79122621e0768af8b616e8a68b78b84385258ba6110e743b8bb8b940d7aa4588bd1df07600046316e7ff6f624232e7dd4b944c2fa45e8bc47947a1508bd00085747a47a0004584755020ea439, 0x5943438bf0008508ba8be0000560543f48ba00080d0834518b700040d80e56f1df1ef8158b60000097c063438a8af8b74712e88b821e4c04c38ab40d07b6f96fc7ea8b18b28af00043d2425a621e0002e82ec43843e2d20e7000100202685795, 0x7e08c281a0798c200080d7eb1de16b5bd7e47e38c13198038095dd8c20007eb16b1b180d5bd5bc3198c10004478c08c00007e57064808c00002028290a66341962e81871f53bc48e2fa8b65641df8b74914967d67f31d41d64698be6fc21a5db, 0x82d6808321df22f7e47e37eb80e48f5580df80067d0d58c507b8c67fe48e8c50007eb16e19622f50f8c60007e47e36fc6ff55716e1964ba62e43c2cc5108c50006db78678600080d7eb1de7e47e33195bc7e72188c40006fc6ff70e8c30007e5, 0x7d67346d05e64db5568000900cc0be7e718f5845945dd6a68467ff8011ad37337c8c882a5168c92e88ca62311e36c50936c0006cb6be3a53a06d88ca00067d6ae37e8c900013d8c88c80007b27713737616b18c80004dc4637fe8c7000795794, 0x5e74dc1968000d555867d73439563e6792cc7ea8025394db03474453d36c0006db53d53d00079520268582910079401770971e8c58327e47e31df28d0e382d82e67668071622f44d85a4534517eb8c68c70d567d3950df37e67948f7cb33c36d, 0x8c713712a85c47d8c51af8c700085b47d47d0007eb46443d44d85a45370971e85d47c1c21ae8c58c700022f1965958c500078547c47c00079579410070971e71071472b72d72e73b01722f7e47e38320e382d1df7166806768c536c6fc6ff557, 0x7123737a247c12a5080001150950950004510a245044d85a45301747d13785d47c1ae5080004510a245070971e88244d01785c1af1cb47d6e93a750847d0002026857957eb46443d4510a245044d85a45370971e67a7163833a76c53776c67bf, 0x36c46443c43d4ba7f95cf45144d1df5ef80028d04f0df6fd55867b6807340d88c75087bf3a88cb0be0954db59c80209b3766d85080006e609b09b0002976852027127a23738cb0002976852020177eb46443d70971e22f44d85a453508595095, 0x7e36fc6ff5571965a52cc71071472b72d72e73b8824510a244d85a67d50881a68782081e7977ea1ec0df6835394778c70345567447453ce53d0603a774644b6ea6eb44b00040c26d8c700079479567d7e47e36fc6ff5e770971e5571960177eb, 0x82c0c38cc0008297951002026851df84682a44d85a4534510a270971e7eb80267876337b2a03733774117a26be07a3615868c51ad2a000010029781a81881e7ea37c6834778348358457b850800079470971e0177eb36c46443c43d22f7e4, 0x8ce6766787161ec3a73836a06cc3776cd37d7a24bb2712ab4118674285883051e53f856d25838447c6da12a36759c2a00007854bb4bb0001007957e47e36fc6ff5570c58cd6787ea1ec8025395566468ce0000340be0606466460001150c48cd, 0x2a00006e609609600013d2b936c0006db63336700010079520268570971e0177eb36c46443c43d22f7e47e36fc6ff5571965a52cc4ba7f95cf4510a245044d85a4535e744b7008430da8467c05081df5ef80004f0df0de5587342a04e00c58cc, 0x1006850177eb46443c43d4ba0df67d8438467f96df5cf1df04f7e47e328d0de6fc6ff70f55744d7094512a085a71e0a287880e45319645055832c5a580006e2cc42430504342886a36736c6535365a00998146d35610968c547d13785d3e0168, 0x4204200068520284650f59361d54e2cd7088cb3732ec88056d0007eb7e47e322f8c650f43a04155706c42885a09844d50850800047d80d5080000947eb28a7d944b5bd43c47d00022f7de2e859544b00082c09809800082c041041000202794, 0x9a80011b80e56d57362a1691a88615615fb28886232b1a91a800082929720268510080e1bf84682a1df54e7128cb6d36be37318326304237768c57358837b2da2cf33c31962357300040f58858800059916f22262131355c5e31c6588000115, 0x7957947e07eb46443c1748c481a6796785ef3951a86811a80007948297956850177eb46443c43d4ba7f95cf7e47e30df0de6df67d1df8430da28d04f2a050843971e43804b70986043b80d1de43e2bf2155bd1bf0984283fc86706c2285840a2, 0x7877866d13933776be38b2ff6cc6cb7e47e38c21df28d1bf80c1a80dc4e745e1a800079510079467967839568167d7e57eb07e2fa4631a80d51a800080d7eb1de7e04645cf17443c7f95bd1a81a981a0791a80008c17e780380955a1a9000100, 0x76388037332b0007e57e47e37e02a051e7e72182bf0008078040fa6562a00007eb22f7de50f2e81a90008c280d1de7eb5bd8c41a81a80008292026857957941006cf40240678040867967876337379139968d37b3768807a439568167d14f38a, 0x56d0007eb1de80d8c21a881a2bf43c5bd8c41a80006852021007957948c38c27e57eb7e01a843c1a92bf6796786cf76332b39937379137b68d5087a40218c97a238a1a800010079579432b7636786797bf00939567d610681508000685202376, 0x7bf37c00967639e7c063437379168d8af0ac5737eb7e67fb65b44a5730000e763457316e21e78e02589d4395730008bf43971e43847102570974b2d28c043e2ec56d3ae00f75d1e772648e5730006f97ea3ae80f3ae0008b71a80f151059610c, 0x37379108243667768179c3a568d3806b57a97bf37c3952267a30090760e75736ff7fe43a43971e43847170974b0de6f456a8c075d59a5840251e756d01708200040c5841ec48d83f29e4e958400040c48e4a883f1ef48d584000202685100795, 0x3855730002026851007958463735343a586667a6806c738569e1933806b538643656d00010068520279537329f7003a63b537737c79138068e3983956ba8410e738a4360006db0e70e700070037c3936a869c39f0e7000202685100794795797, 0x43b5fb00010068520279537737379168d6ba3803936763856b53864364360007c867a77677913977b7b277c30277e68877f37978068967978239938a6d167d39278469686337357357300067a1397b230268837967867939a39239569e6806c7, 0x7737975736345fb19643a1871f51258b656421e1df56f7d67f37346104e70d00be0de0bc83d45c7e061000056448e0bc6104c04c38ab6100001002028298510ac8b74964691d41d66f98be51778961000082c0bc0bc0004394382f343e3002d4, 0x51169c0000be4e70d00de0bc83d63322f69c8a66330006f97e022f15b78a40d44221a69c00083d7e27e17e082322b30616b12104f46744763300079410068520237308286637779167a84653437c6954363896c479c1f46933806ae3a429f30b, 0x81784d8742290ac0de8b563300079410068520279708284637386637757367a63461019669c37c6957915344363896c469379c1f429f30b3806ae7736338b822f8780ac80b7e78032448098175524c96e00bc6a80007ff43d6f62428a6813486, 0x258b58b916e7ff43d24240d7dd46244c63251763300078a7e78032448091bc8178746a800079410068520261037308286637779167a84653437c6954363896c479c1f46933806ae3a429f30b77379757363419663369c6a878a7e7803244809, 0x54e2f370943e86030043b2f76a80254c04c34632542414477e552861000079410068520261037308286637779167a84653437c6954363896c479c1f46933806ae3a429f30b77379757363463343971e43854e2f370943e86030087243b2f76a8, 0x8b986f48a1ec4a34a51a370f0008574a54a500088a2367eb8270de0e30bc56a0be83d8997e063300010068520279408267a84679737386637757363453479137c69543679c3891f46936c429f38030b6ae7733a46106336ff7fe43a43971e438, 0x7e462d64d8041e751582570f00079468582910020237308286637779167a84653456d37c6954363896c479c1f46933806ae3a43986a738e6107eb7e67fb44a79757388a2368276348514e787270f0ac0254b55aa22c5aa0008b843852561143b, 0x6957eb7fb43679c3891f46936c429f3806ae5735fb19643a1871f556408200010079468520279708267a84637386637757356d61037c69553443679c7913896931f429f30b63377388a7eb8276345aa70f5117ea82b57300088a7e67eb7e07e3, 0x1002026853737910826c037769288f5fb6ca6b937c8936905fb0004384395aa2d386043b43e2f45fb0008505735aa0004394382d373243b5730007fb7eb19643a1f556418743600010020268579437379108267a84653486637756d37c610, 0x8291007956858463a31f54394387ae52503c2ef85144843b2d42696c53b72f11a31a186d2836104d629003e42745257e41e03c00010082979568585186b86f2764d33e729019403e42642757e61000085070b03e0001156e603c03e6c203c, 0x67638588069e77339b03c6331e71877fc82571e4387ae5157092ef8514487ea8044f55b282b22e68a1ff4b423d03c00088a7fb7e67eb64d73561056466f43a86f55471e5631747091b81c659b63300088a7e67eb7261ec7fc82557b515804610, 0x4f50001007947953936767916c03a367d7eb7e67fb44a8271e71878254394387ae8242ef74b47143b4cb6946c52f72ce23a23d71a5b438539b8804cb0008574cb4cb0007951008297947eb8277e67916c08468666953243890216ba63488a393, 0x2f45b20004394cb43e3012f443b4f50004383002f243b4cb00020268579508237367b37c03c7c003c00010079503c7916c03243890216ba6343936766b94cb4f56332e82ce43843b2ef03c0007eb7e67fb44a1f571e43870982474b75d7f0706, 0x7ae8246ba5b477203c0008558500cf5b40002026851004364384393737910826c003c5b28463a37ae2ef52543b2f16c52d46ca69537c03c0004384395b27a23a37ae2ef47143b6c52f15b20003a45b25b20004394384f56c54712d204b43e43b, 0x68381e3737526cf24b44877270f00010020268568381e3737526cf4387910826c038f7a27ae8245b477270b0004384397ae04b8607a243b43e2f46c20002026851007953737910826c04364385fb03c67a6836cf7525b281e67b37c8417c039a, 0x7947956797cb7a269e6a77bf5763ff39e77c0002026851007947953733993896796777a27cb0e738f67d69e6a77bf5763ff39e7720007946ba88e2e039938967784638300b70f0001002026853737910826c06c270b70f6ba70b000100202685, 0x5545664667363131ec45810370973a27318762e1db3560000663c54461db3563b621d22f5542ad1db0000663c54461db7362c03563b621d22f4497b92ad2ad0001002026857947953737a27916770e767d77c39a38e6766b96c538677e000100, 0x7eb7e67fb44a82744839a67667888a5ac5550ac3567700b58807bf39e37c7c03b600040f09440c7eb7d18273562987ce75d6e31076fe7cf7ec7ee7261ec70256670980873a26726d51135600040f09440c7eb8277d17cd4dc4892a583f6fe1e7, 0x3516556608947840000097a161a78c76b0de40d0b54c34c08ab66f86f4e078200010079579168c69e7bf3936766b938577f0002026857956113737a277e68a2e33b669e7bf37c3937c067639e3b60002026851008297953737a284679168d851, 0xac4cc0b578d78f78e7a700f7e41e712578d0002026851000ac4cc0b537379168d7848c078d78f78e0256e07a74397e31812a089d1e78534f678400040c86389d00021d22f18726755186300020268510037379168d44d45145209d856083453, 0x76b0b578200056a4cc0b578400037c0097c063438a78278478200020268537c0090ac4cc0b57733737847ae43a78d4428c044d45136285a09d08378f45380185284766a78400040f09440c7d50ed5db78f00045144d85a0a2453450362362000, 0x47124961152354115e15e00000978440d87c78d6f96fc7ea8b180f78400040d07b45816e78d0007c068b0097ed8ae43971e4387ae7096114be47152543b2f78b96ff7fe4634c34477e525424151378400037c0097827eb7e67fb44a7840ac770, 0x7b16e7ff6f632e5417dd49144c2fa8bc47947a15015000040f09440c7fd16e2217ec7bb43d0ed2947aa32e46145810528a7d87ce5f35f00f930d70973a21d1877de62e2e854100087c40d63438a6f96fc7ea8b17aa4620f14742fa8b24c3438, 0x4b98aa7ff16e1df68b8bd44244747945e5020de4be4e44e28ab2ac29a2a255b5e70fc06f47a3aa1ea4981511d43f10fc00011505947a0006e606f06f0007e47ca4dc7ff2fa4c34c08ab47900076b2fa4c34c08ab15e0007c038a40d80e87c15e, 0x5555ac7e780355215000020268510037c0097c063438a39568b3737914e17841df1500fc6ff7fe43a46371e7ae4477094c34c01a82542415280fc00037c00915e43d2420fc6f97ea7aa5157062e870971e0fc00079410020237c00915e2426f6, 0x45e1df43c84f2c847900063124185247a55729a0006db63524100040c1ea1ea00018726774b48e1ea0002fa7ae1961871f548e15e0006851002028290ac0a637c00963437379168d7fe43a86f4394387ae47102561143b2f78927eb7e67fb827, 0x2fa87b74b0294711961872291f52183bc73547a29a64780029a00020268510065b37379168d47980b43971e4387ae0257096115a455016b7c182285280455750e1bf8a878f47900015e4711962e81871f51ea3bc5845a67f929a44250e7ea44c, 0x8660fc0001002026857957bf37c00939567639e7c063437368b38568c7912263a18488bb7820fc15029a16e7ff43d6f624213415e5a40254398135114860fc00015e4712e81871f55a63bc15e00037c0090ac4cc65b4797e78032448098174c9, 0x7948517eb7e67fb44a22e23d4b71500002026851007958297943737910826c003c4386c224b52570b70f7723b63a367d39268a2d768d6118517eb7e67fb44a82777f44839a38e6766786b96c588a3865ac22e5554b70ac23d3567706b50fc6e4, 0x7eb82770b70f77268d3b63a32d70fc67988a5ac1506a739a6766b96b80fc00020268510079579443870b03c3737910826c06c224b52570f7723b62d73a368d61143b4397eb82768a2360fc6926ae1505ac5b188a2f767832b7a40fc000100829, 0x3c67d15069407638c67b37c3956906a06b882e0760002026851007957943737916766b93866b86b76b57bf7a36b60760760002026851007953737910826c03a34f57c067b37c15e0002026851007957944383737910826c06c261152524b03c, 0x3423a8963b62a23841386ce40708b65e5cb34d1380008574c83b600020268529a37383179b8803853560001002026853736f279168781837c6b96903938936ba37729a0002026851007957943737910826c00fc37788f68d68c8666926c224b, 0x6ca7bf2363848805b12df2386ce3a70760006776812e12380007941002026853737910826c06c24386110fc37769215e0763fb57e3d203c37b88a88f7eb8275ac67d86643b43986b3a637c2f75b123623881e6b768a29a3566836a03833a72d7, 0x4790000fc00934d0007951006876806ca0fc32b37b38513800019643a1348016fc2e87eb8277fb7e688a2d685215f51182b0fc00020268510079579403c7eb8273737910826c04394386c25256110fc37737b69288f88a15e0765ac138687680, 0x7eb82715f5118075e97f859e62755250a63385370971071472b72d72e73b1e75e629a68a6c03773096ba77e3932ef6767447453853ce69e5812191e91f642b7465825203f107a1e90006852021007976b781868737337c7916c03a37c089639f, 0x88a2d62e815f5118075e97f86316f268d3566b73a768a6df6c05ac1e98663836a02cb5ad23a30924b8988ae1e90000de8324d130900082920268579510037379103c07608213837c34d6f268d19643a1348012e881a2d67e68526312b888a7fb, 0x6856f268a7916a76a08661ff3773936ba23a00020268510045144d19643a1348012e87fb7eb37324b25a4528568ae1506234504530836946a02ae3415fe1500002026851007e67fb07619643a13403c37379108213837c34d81a8528017eb827, 0x8292026857943737910826c07eb7e67fb82744a03c0761962e843a13480113837c34d81a81e6b768a47929a3566f27cb88a2d685268368d15f5118075525e950a63385344d4511e922e15085a45332c23a23d5ba5b73623437a203c000100202, 0x4bd6ba6ce2b20bb38446689682434d00040f2cb2cb00079000e00c00a31431c57b2cb00022f78a7e780380984d81715040d44221a1e900022f7de50d7e015000081a0761380001007957947916796786cf32b37b39968d6d17a4393076000100, 0x3c3737e250a7f85641e716b1214425532cb8018527e785363151544d70945180785a71045371472b72d72e73b34d3e359b4343380838468b84bd0be2cb00010085a81a2e82d643a19655380185215f7e76fc44a83281e6836f2687791090847, 0x8152cb00081a2d643a1962cb31c1e712134d4428015532cb00055412144234d00081a5647c17e42e644255331480780951131c00040f31431400079000e00c00a31431c5e93140002026858323566b73a781e68368737c81a2d629a43a2e8196, 0xf055380185215f63189464589f4d15525e950a56485344d45125a3a945285662345045344e3e52af86d4fb3bd25b2a24e10008078095114d100040d87878a1bc7e78038095108177e050d4c800081a2d62e819603c2cb40d87801778a1e77e7, 0x37379168d4fb5818095a45ac89458200055284d4426e051050d7e05810008038525a45536e04fb00016b7c15644f50002026851002e881a2d61e93737916f268d35643a1968ae4e14426e078a1bc7e78038095108177e050d4e10006b73a781a, 0x6852cb2d603c19643a4f55a42c069c3737910826c08ae0ac49180b7d67f368d3274c95133777e083e2c177270f4e100020268510043a2e819603c3737910826c081a6f22d668d1e92cb24b4c88ae4e14f55827e75a45ac8942cb000202685100, 0x71472b72d72e73b4e124b00f85a0a244244745355380185215f34d5117e22b258267b0de45f37c7c00d069071682e59e0b62b20004b94ba0be59e00003d06842458200043a1965538010a22e80b12b28608243fc4287c022803d2b2000100202, 0x77270f5810008ae19643a2d64e11e75ad4f569c2e84fb80b5818094fb00000f4425537f75ad0004f55648157e44424d15535528524e100020268510079519643a4f52cb2e803c3737910826c02d67e71ef69c5a47ef5641e785344d709451710, 0x2026853732cb0762d62e819603c2b240d8784c878a00f7e71e78152b20001002026852cb37307619643a2d669c2e803c7910826c02b24e11e75ad24b8ae0ac2296a84fb68d58167a7525b47a84425537f72b200010068520237379168d327377, 0x6470002422447e78038091a88172cb63463500063451c80c63400084f50d51c2442c36fc6ff5138b46340004477065282cb0001a82a07e532e2b20002026851003737910826c03a315e7a215e00020268503c3732e82cb0762d62b21e9076000, 0x10068516b7c155028d6f67916c024b7f66426217d648442657e3fb59232a68c64170b0e04624697065920008550e00e00006e60e00e000085509270b00082961859221c5920007c116b55033c36d65b6a800040c40f7d065b0001a82bf43d, 0x43c80d03c5bf34a16b6471df7c155028d6f63737910826c06c243861143b24b43986b0252b62c32c718359277240d07b7f25920007da43c5bf3196f66217e266f7f170646906f3e72843b74e21987720007c15508008065e65dc86f8015db621, 0x7c155081143c07671e70980d3737910826c06c224b43861143903c5bf59232a32a00068582934a31916b7c155028d6f686b50e40d44270662d5d98528067f67d64690e004464248442664157e32a3fb5b866621c32a00010068520207671e709, 0x1df1ec8536475117ea44c5026a80001df07671e70903c55016b7c128d64732a1ec5027f270632a00003c07671e70916b6476f67c15501df80d8116a81bf32a10c3377f140d44277232a00040f40c5bd7d27f55d97720001002026851df6a816b, 0x78200085508c6a80007947952c32382f75962fd68064700007671e70980d03c32a6a87826477847a316e32a0005114d121580401284d5bf7a30001df6475117ea44c50278400080d1b18c11fe5977fe7ff51131977e78200009440f60777e000, 0x86608947a41066d27f7a800020268570644744240d61186b37384d5da34a6477827357a862655c86608947a41066d27f7ed0006db66d66d0008557847a800005c08c4267840001008297916c024b8515476424844266a888f64168d0e013c46e, 0x447a80001002026856351df80d3737916c024b61186b8c184f21540d4424477062cb5024667da7d61bf5bd7a885278f66f5dc7357f97826476470002026854477065021bf1ec72644286b3737ed86f78f80155c66a50a7f834a5586477a8626, 0x32a00085657e6a844362f48478200010016b7c155028d5021ec6117917f678264280248d48403442675270b64200016b7da7d67f67a80001002026856351df80d3737916c024b6477fe16e7ff7dd7a851b7f244c1fe50264700044770651345e, 0x1006852028291df08203c0764394383737916c06c271e70952561143b63532a2b26477a816b7c155028d6f643c80d24b86b5024697261ec1bf0ac04481146307b5474425d93375bf59264262106f7e266f4dc78261e48463013c4f01d41d63f4, 0x6db5ed5ed0006df8203f531f8703f131f00010c46409d41089f07342764a57e31f4263f519463500059651010c63000080d40d4427895928581865962123375937726f661e00014c14854759200007671e7092b243903c63532a7f270632a000, 0x2fb23a3a768d61e0f163002518318686d26628363530f31f45257e41042689f19464a3223f530f00061142766289f41034b2b06604632d703478b84631f00043861143b52586d28628368737c43986b31f30f1943204265ed57e89f42730f000, 0x7065ed00020268582929229342032a00086d85842745257e41e4263fa1943f531f4180ff2163d232200001810f3af31f00010020268507671e70980d3737910826c06c243861143b52524b43986b03c2b232a68782081e6b76df3566f22f7683]
private def sub_c_0_4 : List Nat := [0x8291002026857950763737910826c06c252543886d28343986b61143b2863b71a132203e89f41045248442685632a13830f24b85171e70903c5ed4d619861e0ac0254d56356420007d67f35144696f632e50d2a063500048b78d61e0003ae, 0x3f673311210f4b73af2352333d172c0113cc3d587a2534985141f81b701100040c0940110110007957948291002026857fe6ff6114523fb86d85824b8512a72170ff2932167a24b74d93d119721c49887a1a73cc0fd1433e746e3207505d8647, 0x89f48403e4103e54164264526426ff7fe0110ac0444631f84475470ff11241f3f61ce0110007e58c34631f800024b6ff7fe0117d67f34690110002027956858291007947fe6ff6114523fb4844268563b786d85824b85164742041f2921ce4d9, 0x1942134194c04b62a72932160ac02508321b6926352322995b159316f7da1b15585e573523200010020268507615e37313830f71e70971f8837218848857258867298887910826c06c243861143b52524b43986b03c85886d2832863b71a1322, 0x1100068510082942745257e42619441929329141e2530001002027958296850764393737910826c06c243861143b5250111a33b72841a013830f24b85171e70986b03c6ff7fe66f27567b37c2f77c06902743e589f42745257e41e41d4263fa, 0x4842013f620100079410082985161186b28628486d4d71a025389f4843e542629185657e42023200020268579410082907615e3737910826c06c243861143b52524b85143986b0111a31a03b72862842324d725389f4843e542629185657e420, 0x13830f24b85171e70986b03c5ed2323b71a31a185886d28332289f48403e3e54104262014528563fb32a4d619849861e87e0ac89e4d52960f644a55346980120e62c4b721c2990006df8186876111a086d2832864103b74164523213204273f5, 0x4523fb86d8588514981a787e3204d809d6625f634b32000010079482967d8510f646945e20e1c54b761821c3200001981977c030f0002026857951007948293737910116f268d68735623a0760826c06c25254386b72fb61143b4392f715e67d, 0x86f66f7fe6ff7910116f268d68735623a6b73a70760826c06c25254382fb81e68361143b4392f737c82015e67d24b71e70986b03c3b71a31a185886d28332289f48403e3e541042620145285632a30f3200ac4631f8592320000829794100611, 0x1d35101740100760002026858291007943731387910826c00764394386c286b61185152543b01168781e6b768a3566f237c6832fb3a729986f32028628427586d7c01a02742d73e589f2534d406064563c735011000794100202685373138299, 0x2c170f4d70008503c741d0001150e83c700072a6fa0e83c70a00a54330e80002026851007953737916876b747929a6f26c56ba38639367632100021e80d2b229943c7f90f121544261d32000021e5a65967e780380921565b29900056440d8b6, 0x1e11d44960ac79167d4986c52ac4e43ab39539367770f67a7163833e80001008292026857953731381bc0ac1d485179184158170f1e60c63f34be4943ab2583e869e1f63ab0008553ab3ab0000a406607d3ab3ab00010082979585167649b393, 0x8467a26777bf3904d78806ba4480b54e04e40006db3e84d700069e6a339e38a6aa3e800010082920268579579417437324b8511d44971e149679137c4d73e83a339f7a267768139e3952ac6b586d3ab3ab00020268510082979437c85137324b, 0xe00ac4971381747f87f93ab6806ca4e44985921017bf3856920e000010068562c4388827916c08805b139b58f64920021b6e950c3db10110100010069e8807918467a20b538f4e06ba0c65b10008008066315920001007947956807913a3700, 0x4381960111f543a3737910826c024b18748e86586b03c1382e81250762d68511a11e11d456f4964970442f13218b636d7d67f30e05177e06f95020e00001002026858297947953217f37d641d4274143737916c024b8511d44882602931e1496, 0x2d612507632044d4513a98564530e04523da4274144501335203af3aa3fa25c1cf86d01e21440101e00040c01e01e00020268503c3731384382e80111872d61f512519643a07632045185686b2844263fa1940e03e70e0000829100685202795, 0x61142745257e41e2852b54263fa1942133e741942d3af1a12160fb3d20f228686d1a00e067b37c7c06903a32d32d42326c56ff1994971dd3ca1641421010f20008574701010002f22752320e000020268501137313803c4381962e843a1871f5, 0x23286d67b1a037c3e57c02740f20001002026857953737910826c024b01113803c01e6110f242745244d1dd43915e5250e023267b27437c7c001e0001962e843a1871f52d61250763201dd0007956852021008297943737910826c024b851011, 0x180005200f21a242786689f48474b7553f275627500085502e0f200020268501137313803c01e89f4840f24391dd4513a98564ef41328501e00010020268579501e48489f3737910826c024b01113803c86b42642b8564511dd15e5252860e0, 0x20201387a3d748814325e4546f97ea53101300040912d0130130003b743919643a1871f51dd48e44d73c4513a945273d85645073e4531cd1cf73f85886d7411357423af7437487492754263fa4ef01819448425c41842d3f52896114013ce225, 0x180001007916c02f15b26c567a8462d470f3896ca6b939327500010082986b85144d7094513a945271e8564508821962e843a2d64534263fa1cf19448485886d3e73f44274141356112b40ff3af3ce3db25c6ec0136ea6eb013000829100685, 0x7948291002026857953737910826c024b85101113803c01e3b701886b1a10131dd4385fb15e5256111a385886d28332289f48403e4163e54104264528563fb32a27567b4d637c6ff69030f2d44986c587a2763e74200ff2163cc3d110d14346f, 0x4014010001154014010003fb41404e07807d42b4010001f518748e6111ea4278664840f24263ab0006e93c927500045185645344d4524503a901e1961f543a18748e1cd1cf0138581353d96111ea42786689f0f24ef15e00043843b61101e000, 0x80185246363144215e00082c03003000068520210082901137313803c7910826c085124b01801e8821962e843a1871f51251dd07644d4513a945285645045315e3aa1331358582a21cc6ea2756eb1d44883ab3ce6ec25b291401018000855850, 0x40f01b01b00085b54c41d00044d85a4534516ea2756eb1366ec85d2b488d86141800010020268586707a3f537379167a8468665813a33776940051e605a8613f45572b431d55974631d00068510020248e21e3737910a68aa0a800505a5576fc, 0x7b27713026883796893738333776dc7b43743a339c69379e6b03756d071c47000082910068520244d85a8674288603ce41507a4510a24504533731383f531d41841d74620013747a8613f43e03db55728901b1f125c8018526274002be31d000, 0x19d3197bb65c5117d954c00040f73673919d19d00040c26d3dc43930150c0002123594514ef0001397b230268837968967a6973773786c86ba6cb3914e40007717b230268837938d6776896dc3738337b47b64706bd6a97b838b7ba6a2470000, 0x80883f7393155e425f55944d35e5b14530667130b13b84e388d28c3b925f0003c570a4467132605b10001397b230268837968958f07d42741426026000042641325f58f00040f40c0941bf7bb5975117d955900040f40c0940ef80883f4511bf, 0x6af37c81229e0ef80883f6c438b6ba6c069b3916d84ef3434e43a42bb2be54c35f09625f66310a73631322355963a61f44d45007508970a4680660c54e97f57ce51125f0006e607507500009440c40f7b27713026883796892be43926d29e0ef, 0x44d3131c05f057228e27e0007b277130268837968989337783337838d67739f7006c46936c038b3a43706ba6aa39c69b6b16af3912fe37c6d82fe00040f40c0947717b230268837938d6777006897cb47089337783339f7bd39c3783a3693370, 0x7eb7cd7d155427e00040c7717b230268837938d6777006897cb47089337783339f7bd39c3783a36933706af37c81229e83f6c438b6ba6c069b3916d84ef3434e425f61664c2fe27e43925f00040c40f27e19e2e87393156295e474a19c1bf55c, 0x5e500040f43d22159b5592d05b20007717b230268837968944d45135e32c45354c00040f40c7717b23026883796898933783a36933703776c438b38d67770083339f39c6af37c4e46bb70c2fe44659b3c50d70ba43c43d17420f2230660b14ba, 0x6af37c6d84ef3438126b150c25f27e43954c1bf1285b21c473622355959b2cc1c400040c40f8084394ad5e529e83f5fb16b7f57bb56f7391ef1c41df5e357b30d1c400040f0943ea30d22231510866a6235283252d07d965c5fb00017419e59b, 0x25f0c516e4e97bb7ce51104800040c4680c54924e916f19c7f55ae25f00007707504804742e0480006e604704700040c09440f0ef80883f7717b23026883796897cb47089337837738d67770039f7bd3a36c438b6ba6c039c69337069b391833, 0x1df57975f25f00040c40f7f57d229e83f7393155f050c00040c09440f29e0ef80883f5975117d87ce7d954c6637393155f025f00040f40c0944ef10a73622359b4af55944d70945135e09573a35f4535e54ad2e845071370a4460660ba048468, 0x3783a36933706af37c81229e0ef80883f6c438b6ba6c069b3916d84ef3434e46bb04825f4af59b62343c43d17420f7393153ea55c7091ef1df73a7d32677d85f004800040f40c09429e0ef80883f25f16b7d27f550c66361f54c1bf7d956f1ef, 0x7d27f556f4681df28a75f57904800040f25f2215ae5a523625f00040f40c0947dc7ec5ae43d4685bf28a7cc53825f00040f7b27393155e462925e17d3ec17d00040c40f0941c47717b230268837938d6777006897cb47089337783339f7bd39c, 0x37837738d67770039f7bd3a36c438b6ba6c039c69337069b3918336af37c6d84ef3434e48126b16bb83f8080ef29e1c404826d3dc2de2d843972f43843e26f04b2c773026e0343f92d20663b71bf1284460a91a31911a10e649517d25f16b43c, 0x5ae4ba23625f00016e1c44ba2361c400016e1965ae1c400040c16b7f517d44d45135e0954537134460ba48d48e1ec17d00040f40c0947f57d216b1bf1287bb7391665dd1ef7d956f5020f417d00040f40c0947717b23026883796897cb470893, 0x43d2212421b17d97ec5135bf14580d4f450c00040f40c5ae5992212421907ec5bc50c00040f40c3c50d70ba0660b125f2212427ec4b93dc00009440f40c44d70945135e09573a35f45345071370a4460660ba0b11c425f2212427ec4b91c4000, 0x9440f40c1c41bf1283dc4460a406650c7dc5b20960670690954401c40006e606906900040f40c09416f20c2367dc4912215595124631035b20003c54460b40b00ae0ac7657b277182f7886896cb3775590001150b00b000040f40c0945ae50c, 0x4511bf1283dc3bb70541c2671875573c702e02b05900011505902b42b02b00040f40c09448d5571ef7d856f5020f43c700040c40f42544070c7074af4433c72d22b974b43e62918726730d31548d5573bb18f3136313bb0000670694403dc000, 0x2cc48e0ba44602b55773673962355618f02e00002e05c02b02b00009440c7cb47089338d7b230277168837967770039f7bd39c6893778333783a36c469338b6bb3706af37c8124e469b3436ba6c03916d84ef04817d1c40d70d8096095446066, 0x6bb83339c6933706af37c8124e469b34304817d6ba6c03916d84ef1c405902e43943841c2d22b974b44643e3c530106643b0b12e227e2422445a04ba4ca22e05900040c18726702e1bf1ec44d45148d35e0ba45344671302e00040c40f267187, 0x43b2b900040c1c40d709644645141c1bf18726719c27956f1c400009434302e43972f43841c7302d24461bf12843e3c52d030106643b0b12e22c565580d7cc4581c40007cb38d7b230277168837967770039f4707bd6898933773783a36c438b, 0x37c6d84ef3434e48126b16bb17d0591c43dc2dc2c05487eb7cd7d13bb7261ec55256621f4ad05900040c40f0945483bb7ec1073bb00009472f4387301bf1282b93bb2de2e243b3dc00040c40f0945487cd7ec22173951262d7d83bb0002c52c2, 0x24205900040f40c09447f7ce7f51c425f16e2217dc7ec5134611451c40003dc2c02dc1c41c40003bb54816e2364c91c400040c40f0487717b23026883796897cb47089337837738d67770039f7bd3a36c438b6ba6c039c69337069b3918336af, 0x49a1c400040c0947717b23026883796897cb47089337837738d67770039f7bd3a36c438b6ba6c039c69337069b3918336af37c6d84ef3434e48126bb0590ca0be0660a40b10c54460ba47f7f57ce1c426743972f4387300342d212843e46627e, 0x67770039f4707bd6898933783773a36c43bb38b6ba6c039c69337069b3918336af37c6d84ef34343972f4382eb2f17302d72f043b1bf43e73227e06624221f0b14ba6237ec7363dc00009654e8240954323bb0000ca0be0660a40b10c54460ba, 0x17d6c03916d84ef3dc2e802e2d619611144d45154c35f45070a06642b0b111100040f40c42b66373921f7ec4b942b00040f40c7362237ec59b4ba24242b00040f09412811159724221f46661f7d811100009440c40f7cb38d7b2302771688379, 0x8c42b00009440f40c5d65f673921f1052a520f0f77ec51e42b00040c40f65522f21d2615535da7393dc0007cb38d7b230277168837967770039f4707bd6898933783773a36c40593bb38b6bb83339c6933706af37c8124e469b3430486ba1c4, 0x70c42570544158f3c75f629808c0005573c747a3c700040c08c7844265577052984254124d225e25e00009459765c2422b64636557cc44000040f5d65f621f4ad43200009440f40c64c0a40665593dc22708308545119d7cc1907dc42b599260, 0x61f59721f04d0007717b230268837968958f05c1b108904d55729004d0007710a406626041e04d25d04d0006e611504d04d0000a00a50e842341304e04d07807c42d04d00040f40c7ec64c0a77b27713026883796893778334401b108908c25e, 0x8332e802e2d619604d54c12805c80d7cc19045855922787959759924402e00040c6553dc22f21d48b05c0000a40667b277130268837968937783364c42b43204d44d4515b104d00009440f64c7717b230268837968912819d08c71358f05c04d, 0x37837738d67770039f7bd3a36c438b6ba6c039c69337069b3918336af37c6d84ef4e48126b16bb0591c41110ba4460a40e606602e4394382f173243b02e00009440c0ba4460a40667717b23026883796893783773a36c43bb69337069b34317d, 0x67770039f7bd3a36c438b6ba6c039c69337069b3918336af37c6d84ef3434e48126bb3bb2eb2f12d72f043b43e7322bd70c27e0664467e721f2440b10ba1666236284c946610a0770c51030fa47704d0000487717b23026883796897cb470893, 0x37069b3918336af37c6d84ef3434e48126bb0a40d80b104b44643b0ba3f92e22bd43e2fe27e7e721f2441666236284c946610a0770c51030fa47705900040f40c09472f73043843902e6fe7fd0487717b23026883796897cb47089337837738d, 0x37069b3918336af37c6d84ef3434e46bb43972f43873004d0590663c573244643b41c2c72700ed7cc60104d00040f40c09472f73043843902e6fe7fd0487717b23026883796897cb47089337837738d67770039f7bd3a36c438b6ba6c039c693, 0x43505c00040c40f09405950f7eb7cd7d14e06010834511bf2702671874f45517d805900040c0940ed4e06010837cc45105900040c09402e6fe2a57fd0487717b23026883796897cb47089337837738d67770039f7bd3a36c438b6ba6c039c693, 0x6af37c6d84e48126b16bb3434ef04802e7fd2a56fe04d2730594463c50d70ba0660b105c02e00040c09405c7d10ed46305c00009475d4db0c558c4c946916b1454894637eb05c00040c0a40e60660ca05921d4e060108308505c059000027025, 0x40c75d04d0660ca07b4dc4db83f04d00009440c75d05c83f4dc7d10ed46304d00040f40c16e7fd2212421c47ec7bb4b904800009440c7b27713026883796897cb47089337737838d67770039f7bd3a36c438b6ba6c039c69337069b391833, 0x40c0940788080ef08c07800008c4bd4b943c08c00040f09440c7eb7cd7d17d746528a46817420f48c08c00040c0590787d107800007743c01d4b907800040c40f0940590ed4bd05c7e721f16607700009446146428a05c00040c4db4e0298059, 0x7800040f40c0940a40660a77717b23026883703796893778333784bd46243c17420f2237d50ed14548c1df49255c22207052828a7d87ce10346b5e744d13a14013e13c06708970a5ee5ec5e04273db28207800004804d0d70be0d207804d000, 0x1560707eb7cd7d12367d74e05282987d85e607000040c40f0940a40667717b23026884bd43c17420f22384c4d24e01ef28c28b0ed29449255c51c30d07028a4143e94194590a51af06970566c07000009440c76e4bd46220f0ed4e083f29e078, 0xa000040c40f0940a40660707e780821f24416608c83c52814545751c7eb07000040f40c09421f8087e71662441565287d87ce0fa44d08970a0785dd45034c08c0002422445cc07800040c40f0940a77b27713026883796893778330781050ef, 0x37783337c6d88126b16c404d0ba4460a40e60660ca76c07007b0a07e780821f24408c16c16683c7eb52846314504d00040f40c09476c07b76f4634bd7d514543c17420f2234e048c83f29e1df55c2225287d87ce10344d08970a60d5d945032f, 0xe60d24460ba04867f7eb4ba16b7f57bb4dc1ec0ed48d46280804800040f40c0947cf6fe1076e33a44777d50ed7025db44d45133445070a1190663ac0a40d888d1af4a476d07000040f40c0947717b23026883796893783a36c069337069b391, 0x83828a10a0f73067af4921ec29422b55416b7cd7d526150d41c18704d00040f09440c7b27713026883796897cb47089337737838d67770039f7bd3a36c438b6ba6c039c69337069b3918336af37c6d84e48126b16bb3a404d1076fe7cf1c4070, 0x72f0d700040c7717b23026882944d828c28b4190a700040f09440c5dc2944921e77265021085e312c70973a21d19e61d0a00000940663c54463020e944d45170a71312f4504531321303ad1cf1cc1ca49b3c91d407000040c40f0943c5446837, 0x9440c8b71df7eb0667b20a677128a10a6e30f70700a030d2610560543bf0a70d70f429e4d26010e81b84901e772650207000009440c3c544644d70945173a7135b127965862c2e80e800040f0940a030d4925e31e772617450259612c19e730, 0x6af39137c8124e46d802e0480b10663c50ca5594460e604d7eb1df8b707083b1e77261748394687e780821f24483c46a1450a70d702543902e00022f7e780821f01d7de2cc50d16b7d00d70001e77261748395102d519e5954392eb0a700040f, 0x79a6a16b60ca0007717b23026883a33906bd68d3750a70007717b23026883796896933747a507000067a6bd38a04d00009440f40c7cb7717b230268837968938d67770039f4708937bd3773783a339c8336c46936c038b3a43706bb6ba69b6b1, 0x49945f4921d41d61451562982a520f8ba51e4e94d57e780821f0fa5e628c28b3ee0cf00040f3130e85890fa0006e605b0e80003c54467717b23026883796890ce0cf0c16ba6923770d70006e60ce0ce0007717b230268837981b81268281f37c, 0x940f76e310a28a8233067af4921ec7e729422b55416b7cd7d526105605451b50d3bf18743e72f4383007304278791220855bc0fa00009440c40f7717b23026883796893733707883c54460a967683d0ce0cf0d76b96ba83e3847eb1df84083a, 0x14020c27916b1875130a000040c09440f1df7eb1111407265021560f41087f651c51b24210800009440c4920f429e5024901ec14000040c09440f1df7eb7717b23026880a916b1e751c4994922421d41d629e29451b8ba1055e911100040c40f, 0x2157fd2215db0fa00009416b7eb44d70933873a22f1875930fa00021235835b4500cf00040f09440c7717b23026883796893733707883c54460a46760cf28a10a6e30f74fe0d70fa1df8b71087d51450a00e944d70970a73a45012e3aa1c8492, 0x7f52215bd14000009440c0ed7eb16b0fa1081b11112982a55fe3195fd5bc8080fa00009440f40c0ed7d55dc31373616b1b16693196015bc80811100009416b7eb44d70945170a73a45022f18733f59310800009440c40f16b0ed7d57eb0cf0fa, 0x70c02573243e50f43b2f217d00040c0948b71df7eb3c54461450fa16c10350216e1bf8c543943870c02573243e59543b2f20fa00009440c7eb3c544644d70945170a73a71345022f45333f3601407fd27359516c00009440c40f0ed7d55fe5db, 0x19d16e7fd2212427bb7dc1c46078b351b5021221b15bc19d00040f40c7fd16e2217bb6c03c544644d45170a09971345033f5be5d02501c400040c0948b77eb17d22f8c550f27315b28a7ce47d44b44d10843c48e5bd08919d0003c5446439438, 0x2d53c570910873a8c557c5f31c80000943c544612844d45170a71345045336019d0000ac6cb3846da6c00fa19d0cf1c83193473494530fa0008b77eb2b017d22f50f2e82d66551c800040c40f0948b71df7eb6c03a30ac3a46d33c54460db6cb, 0x69038669a1863ba2862664e20b80004644610b525d0001ca1397b23026883796b65104027cb6d06896bd76469776637837776869676976a39c67d3a56cb2272c312c51712c00051059d2c322700077679077877d77b3f71ca00009440c40f7eb, 0x3e440a3c37de71f7207227237247277287298874391ca1397b23026883796b651068912c37576702546446125d0b83c50ba4de0663770e568c69a6766806af37e3946cd0d30006b14390254460a470c0b806643e6927320d343b2c76af39e, 0x3776a169238e0ba45a3c23c50660b26a069a6ad0c33834c96810dd0d30001150dd0dd00069238e43902508b5c424c0ba4460a470c0663fa7320a543b4271820563b75db2620ba0003c50ba06669a0b20ba0001ca4027cb6d076180d0d32150d3, 0x80821f01d4394381660d30252cd50d0d30003e440a3c31ca4026077f17e780821f1668057de71f72072272372472772872988743951024280d5bd1b12447cb6d07611397b23026883796897be7b30d367a6a369b25d0257c27b66a27c376039a, 0x40f6e31076fe7cf19d0dd7026077ee80f0dd00040f40c0943c544d70945170a73a08345033f78f57c7d87ce5de0dd00040f40c0946c03a30ac3a46d36cb8b70fa6e31076fe7cf19d0d370216c0d300040c40f0948b77eb3c51c86077f157c7e7, 0x1d87e724c50e7d125e00055155830d24c00009440f0dd0fa7d83c544643943870c02573204243e43b2f22d312c2d517d1ca00040c40f7cd7d123662e7d72215ae12c00040c40f3c544657c43943870c02573243e43b2f22d35380fa00009440c, 0xa40a90fa7d81ca25e21d2618637d70ee2ad1e71884f61db7e718f20f5150ee00040f09440c7ce7d88b025e2601872cc53926d18f5637d12d550f25e00012c2d550f2600000943fe40f40c86c7ce7d819c2dc27904253a53913e6e919e4554f6, 0x46616e18800040f40c3c54460a426102202543921d7d70fa3132ad8630fa00040c40f09421d7d71885e92982a520f5e64fc5177d823651c0fa00040f09440c0ae7717b23026883796893733707880ac6cb0dd6c03a36aa3a46d37cb6bd3c5446, 0x40c09425e7cd7d12365e65287ce25e0003c517d5a52e82d65105a401d25e00040f40c0941050ac6cb16e7fd2217bb7dc7ec50d5f30f94511c40831c400009440f40c7d27d850d7cd7d12365282214491ca00040f0945731875687d27d802d4f4, 0x40f40c08650d7cd7d15e91c40002d62db2da43e1880005731870fa00040f40c0940ae7717b23026883796893733707880ac6cb0dd6c03a36aa3a46d33c54460db7cb6bd3770ee1050ef1560fa1881ca1c425e43c82717d50f5102e80ee00040f, 0x1885a40257b94391ca00040c40f5730fa02d26724c1c400040f40c0940ae7717b23026883796893733707880ac6cb0dd6c03a36aa3c54460a40ee28a10a0f726b16b1e70fa1c42610251db4390ee00040f09440c5381885371050ef1c41c4000, 0x70a0834505d933f02700040f40c0947d50ed44a7d71457717b23026883796893733707880ae6c03c54463a36aa0db7cb6bd0ac6cb0a967746652816f20c2442361c45121ca1887367395115a40ef0220275e95470f713c14c47302700040c512, 0x4505d93fa11d3af3aa24f25c1cd52e3d73cc3c91750a000040f40c0947b230267677168837939f6776893733703e87887cb0a00ae0ac6c06cb3a33903776bd6aa6b93a439e6d36b56b16b67817804060d30dd0ee7d50ed0277d87ce10344d451, 0x40c0942217fd16e7bb7dc56a4910f446745e28a7cf2d50d300040f40c0941450a01076fe19d70278f4510830a000040f40c0940ed7d57717b23026883796893733706aa3a43c54460a40a946e48013a13c13e7d87ce1035ee44d45170a083713, 0x4807ce0dd00040f40c0942217fd16e44a1df8b74915db0f419d45e0ee0000947cb7716bd0b50d31ef43d16e56a7b23026883700a92610dd53b2d55107cf15604646e48043813e2e853c0dd0007717b23026880a91df4961d41d68ba0dd00040f, 0x9440c7fd17d27350f22f2612c021d7d74c951c2227d863e86317d00040f09440c22173673975d56917d0ee4e90f420c4690ee00040c2a583f27350f26121d5e90ee00040c0947cb7716bd0b556a7fd0d31ef0dd1df53b0ee2d52947cf1564e9, 0x6816777cb39938a6b66b96bd6aa3a439e6d36b56b10ac3800b56c00db0a056a0dd0ee6e31076fe7cf17d4e97f57ce4c97f124418800040c40f09456a29e20c4c943c7bb51e1ec21f16617d00009440c56a0ee75d17d4e90f420c4690ee00040f, 0x8317d00040f40c09456a0ee6e31076fe7cf17d4e97f57ce4c97f12440ee0003c54460d06aa39e0db6b56c03801db0000ae0ac6c06cb6da3903846b91ca0001150e20e200040f40c0947b230267639f7716883700ca0273796893737883c5446, 0x3707880ca02718867a69b0b50e21ca1db0ee7a53a33900dd6b90a002700040c0943c544656a0ee0ed14517d75d46948016f20c10345e4e944d7094517261ec2a583f09d73a0837135666014538c53490ee00040f40c0941076fe19d70278f451, 0x4581050ef1561df0a05021e70fa10855a5138530320dd00040f09440c2217fd7d50ed44a0a078f0dd0cf0dd00040f40c0940ed7d544a22116e7fd7ec16c2b03190dd00080d44d45170a3344500a00007717b230268837968937367639f681677, 0x40c40f09449020f0f75cf4bd45d7d50ed16c21f5da1220ee00040f40c3c544616e7fd2212427bb7ec5210dd0b50e24b90ce6ba6ce3840dd00040f40c09416e2217fd7dc7ec7bb24243d3c544676c0ce6ba3846ce0dd5cf46428a10a6e351b, 0xe900040c0940ed07b4627cf0ee0004a00a00e90e900040f40c0941b20e91e71744bd80821f2440ee4e00ed07b4646e30e900040c40f0942985cf55614516c7d87025280ee00009440c40f0ee8080ef4bd46245d20f2237d50ed16c5dc0e90e9, 0x45170a33445010a00040c40f0947cd7d17476e31076fe7cf19d7ee5db70244d45170a3344500f700040c0e97eb7d17700b574e75d63d4dc0e90006750b50e90e900009440f40c0e97e74bd43c17420f2230ee48c4e00a00ef4627d516c5dc215, 0x9440f40c1451031bf7dc7bb52812200040c40f0943c56e31076fe7cf19d10a0ed46443c17401d45951b0a01c860710a00040c40f0947cf6fe1076e33c510a78f5cf46443c17401d48c51b1c860710a00040c0946fe6e30a048b72645970244d, 0x17d1033371b15dc66a2981b80924dc18866e08b1df07d3be50247a7265835751d607d00000d12d18818800075a75c55257b29b1f756418800044d45170a33f45017d00009440f7d51225db1220003c544612244d45170a713450453360122000, 0x3c53797f57d756e1df1e51d650249c7261c800009440c40f7d516c17d7d75bd16c0000cf6013193473494530cf00009440f3c54460db4637d507b3903840ce6ce39e12273673907d1400cf66a31934734945307d00040f09440c1457d53c5446, 0x39e6b10ca3c54460db0270dd0a40a96b53840e90ce6ce0e20f710a46307b7d514577407d2a583f0cf16c1037723371b15dc6017361b80926062a72a63b71c84ba52808916f66b5027077261fa3e948c49c1d60e900040c40f7717b23026880a9, 0x9440c40f0ed83f8080ef1227360f77eb77067f0b50f700040f09440c0ed7d56750b54bd43c20f5dc21544d70a0894501403580f700040c09440f7b230202e6767717cb68837939f67704d3750703906b96890a73743703e83a36dc6aa3a4712, 0x46307b7700b575d63d4dc10a00040f40c0947d50ed7740f71076fe19d5db10a0000f710a6751220b50f700040c40f0941450ed7d54e02982a520f1224bd7397e72441665e65287d812200040c0941450ed7eb2368277705280b57ce4db10a000, 0x3c54460a40f77cc44d45170a71345045313211a3ad1cf1cc1b04a11ec1ef5060e900002e7cb7717b230268837967639f67704d3750700a73a36dc6893743706aa3a47120273c54460db0ca39e6b13e83906b90dd0e96ba3c210a0dd00010a78b, 0x9440f02e7b230267639f7716887cb37967704d3750703a36890a73743706aa3a40dd6a16b66d36dc7120273c54460db0ca39e6b16b578c0e91076fe19d70278f44d70945173a7133253304535d76663515b13156166172d60e900009478c145, 0x1b07d75cc4ba16f20c1c450659819610a00040c09440f02e7b230267639f7716887cb37967704d3750703a36890a73743706aa3a40dd6a16b66d36dc7120ca1076fe19d70278f44d70945109073a3253305d76665b13156166172d60f700040c, 0xdb0a90ca6b57d50ed1450f774710a07d2a583f0cf16c7721033371b15dc6017360901b809266b6067070602a73e95521d61e61df49c50272607d00009440f40c1450ed7d53c54467cc44d70945117d70a73a71333045045336013211a3ad1cc, 0x926e31076fe7cf19d7ee46401d7f17d87ce6075de17d01d00046374709200040c09440f7717b23026883796897cb02e67639f67704d3750700a73743703a36aa39e6b13903c54463e80e90ce6b96ba3846ce0e23a40dd6a16b66d36dc712027, 0xef1568bc28a7d87ce5f34640f90b544d4514b970a0900ce4505dd6ba33f07d00040c40f09402e7cb7717b230268837967639f67704d3750700a73a36dc6893743706aa3a47120273c54460db0ca39e6b13e83906b90e90ce6ba3846ce0e207d, 0x3906b93c54460db0270dd6a16b66d301d16e7fd2212425217dc7bb7ec07d7d50ed14544a1df7ca7a10f70a950201d0003c54460ce6ba0fa5130440324395a422f0a900040f40c0947fd22116e7ec7bb7dc52124243d3c54467aa4581df32e105, 0x4cc0b54c78992507ce5f33b04e90f42947ca7d57aa32e0d346e1050f91df13e14444d4f73ac0ec1dc54f07d0005217a10c902700040f40c09402e7b230267639f7716887cb37967704d3750700a73703a36dc6893746aa3a47120ca39e6b13e8, 0xb56816b53803903754c916f20c2222444e948f4ed4c72a51e72a82a755c3b87360740733c63c441522a0a949658a1d80740001fc1f93f30a900040c40f0940660a44467717b230268837537968916e7fd2212427dc7bb0270b10a60af6a10cb, 0x4cc0b50747f57ce75d4c97cf2444650740007717b23026883796897cb39f6770a73743703a36aa39e6b104d0660a44460d94cc0b507416b58407400040c40f7717b23026883796897cb39f6770a73743703a36aa39e6b104d0660a44460d94cc, 0x6770c96893746b51d14e04e58082a44bd17422348c55c07106f3e71d45615782931e63b906f00040c0940660a44460d97b230267639f7716887cb37967704d3750700a73703a36dc6893746aa3a47120ca39e6b16b56810b10a60af6a10cb6b6]
private def sub_c_0_5 : List Nat := [0x7717b23026883700ca3796893746b10660a44466816775f50c978c1450ed7d53756b90b50bb7706ba7ab06f29e20c4e029820f4bd7e721f1b25e67d805a47a5283c670245345135432c0a266406f00040c40f0660a44467717b2302688379681, 0x35d5ba01d00013d01d01d00009440c7cb7717b23026883796896dc02e67639f67768104d3750703a33900a73703743e86aa3a439e7126b56b10ca01d0660a44460d907d0745f56f80c96d378c0ed06f6757eb74e75d63d4dc01d00040c40f094, 0x7a4510a245045337313807621e48e03015e31d1d41d001d48886285d17729229313613710e4193d741d3f201b01d00082968520279510079407a32c85a1d41d086285d13710e0fb88c41d3eb25b2333f221001b4192924885608aa05084601d, 0x10020268501803c3731380117910826c06c21dd44d85a4510a24248674288821962e843a1871f52d61253f870971071472b72d72e73b86074474501d04145307603031d1d085d1363da86554e6c502e00020268582944d85a8674288603ce89a, 0x4167d02e0501d085d13788c25b2335ba3620957a201d00068520244d85a4510a24248674288603ce41507a3f845332c4503f541841d7462001378613f43e03db28901b25c4002be0501df1fd8200500007950a256f4ac27d0de09b652050000, 0x67b7c037c05000004b3da42a7561366023f03db1a202e0002026858291007943737910826c00186c203c1380111dd70971071472b72d72e73b45144d85a45332c0a24501962e843a1871f51250762d621e8824243f88674288607443ce74501d, 0x85a73d45373e73f74174274374874901d30542886a86775475502e05048e1ea02c6ca69537c01100010020268579501803c3731380117910826c06c21dd45144d85a45301d30542886a86773c73d73e73f74174274374874975475502e03d824, 0x38068e39538a8410500002026851007950df3737910b137e49a2fa69468e39801d2266b503c00039c38a71601d0001002026857918465348663776cb6c83a50180002026851003737910826c003c1380110186c219643a1871f51dd44d73c451, 0x820002d643a2e81968b861e8ae6f97ea40d5390500002026857941006be37301881879103c05007d67779c39568d6ba8ac84138038e6ae38a03c00038238307d00010079105029f68d69306f38975284139a0500006cc6bb39806f0003a3693, 0x6b507d0a900085b13d0740740002026857953a543a2e83730110188186be03c67b6803a439d6d83760fc2d61e90506920a438382d7194fe83e03c00079410079179c08268d3853806b50a40006cb6be1397b230268837967768179c6b96ba8ad, 0xfc2d669c1e90500b10a90df0af0ca8806d882e3a803c0001002026857942e80118180fc2d61e905019643a69c3730187910e30b579c68d80b7e78038092448174c90ca0004fe83e0af00079510068c69279137b67b7bf89384107419338029f, 0x43a1960cb0ce78a4f58780ca0002e80fc1e919643a69c0cb78a8787ef3bc1e700f4427bc5e66fc7e34660ce0007e724484d8365170cb0001e980780946878a1747f87f987834d0ca00020268510043a2e81963730110188187913a503c37737b, 0x6792d70fc69c1e90500b107d82e6cc82d39f3a80af6c36d80430bb8cd0ca7e06f90cb45b16b03c00009428a6e34660cb0004392e80118180fc1e90500ca80385280478a7bc4680cb7f90ca00040f0cb0cb00005430d6480cb0002e80fc0ca1e9, 0xce00043a19661e8ae49d6f940d0790cb00020268579410043a2e81960118183730fc2d669c1e90500b17c03ef6be6d33773a589367d0740ca00020268579579410004b43919637301101843a1ea2e881879103c67d6813a370039c01d716880, 0x3a330a7c088082e39e0ca00079410079520268504b43919637301101843a1ea2e881879103c7a20ca6796786cf32b37b07e3996f47bf3776ba3956be6cc3a02fa49a0430cb7eb0ce4ba4b90cf03c0008187ff43d2437dd5b30cf00016b7c148e, 0x6c037788f37b68d0fc2d669c1e90500b107422980b7e780380924484d4fb81787887403c00079479510068c69279137b6c00ca69a71767d6816cd3a37003947c00740740001007957916c00ca0df7176806ca7bf3866b50ca00079410067d681, 0x10079568579430542886741167d3fc79137b67b4d15135e67d625405e0cf5b94bb2714832052851375fa3df0ff0cf00085b4ed0cf0000cb40d81500f1e70cb0004e15ad1e70cb00020268510004b43943a2e81963730110188187911ea03c6cb, 0x7854ab0d30001002026857947953737916c004b43937b2d603c03d8247c00b17a243a2e81963050118180fc69c1e90cb7e778a8782c07ef3bc1e785300f44d45136244244785a0a27bc45342845080185206c32c15f67d57669a0cf4f50cf000, 0x36d8677f341145c2b52ab7e35f30d333c8011d05e66273e73030d900079520268510037379137b03c03d8247c00b167b04b43943a1963050110188180cf4361871f51dd74b8b644d45148927185a0a21df42856f4ac86788d4110d32ab0cf000, 0xf44d44244785a7bc42880185206c15f34d67d5137e23a57da45f6d30690d26480cf00079568510020204b43937379137b2d603c03d8247c00b167b43a2e81963050110188184361871f51dd74b36c8b644d45148927185a0a21df45342856f, 0xfc69c1e90cb7e71ef78a8782c07ef4f53bc1e700f4424477bc80185206915f34d5137e27da45f6480d20d900020268510079403c82404b43943a2e819630501181837379137b2d60cf0d90fc69c1e90cb7e71ef78a8782c07ef4f53bc1e7853, 0x6ac7833740e90007956b781868784b3183933a76767183a80e30000dd40d8780171e71741d35100dd0004f50dd1e717456405c7e444746745c16f0dd00001748c4477e27f846a45f16f0dd00030504b06c06942e0db00043943a2e81968182d6, 0x7950e30ec5932cc81e68368a6df6b781a7e47e33863856b86c679b39e5763573436555bc18f2180ec0001002026856b78194798340ec3776bf0ec0001002026858298343770e93a071869d3a771a6b33740ec00029710068582971239c3a3716, 0x7a27c08963833a46c53846ce35445385a36987361d65a86b52089c46378b0ec0005932cc81e68381a7e47e33573436555bc18f2180f40006852025932cc81e68381868781a7e47e30e337337c29a0ec8318963573436555bc18f2180ec000794, 0x10081a01681e6837cb43c1a845144d7eb7e47e35bd5bc3442ae6c10ec40d4425d90ec00068520210081e6831a844d7eb43c81a0165bc09070971e22f5bd0ec5932cc7976b78186877f945137337c47929a7916f288069e6c068d3a70f4846, 0xf700044887346378b0f700082910068520279479784682a6c081e68368a6b781868781a7f843c70971e45144d0906c137337c47929a0837a27c08964b93a439e3866b86c588069e0bb0b534738c8734be4530ee2594e02a28078c711a50e0f4, 0x3a94525c94534503641ac3aa1331352a22594b32352345d03d52520f400010082968520279479784682a6c068a6b781868781a45137337c47929a0836f27a27c08963a439e3866b86c588069e3843a738c6ce3624488564be0f745325911a2a2, 0x3b78b25950e0344b73ce2330f70007c803b1531523e13e23b316503b00029710079582968520281e6837976df6b781982081868743c70971e22f45144d7eb84682a6c00f40f783484b7837123773933746bf67668d3a436238e3618727c0851, 0x1b088069e85844811a0ee4626f14e08070ee00068579482910081a81e6830f434344d09568a7976df6b768743c70971e22f4517eb82a79d6c032479f3893a335d3746a04505ca78337e0a236f0838513a94534ba1b00b585811a1354633af47b, 0x86e3896ac3614535c985a35e36e8518724501ac3aa1331352a22594b32352343d714146d1017ea0ee00010020268579579444d09581e68368a79781868781a7f843c4517eb7916f27838666c029a08337735d6ba4503930a236f6764533856b8, 0x2592523c94b34c60f70b71674974931ec0f70006db5240f70007e47e36fc6ff5de0f400010079568520282979481e68368a7976df6b781981868781a43c1a845144d7e00f40953430f70ee37337483484b3243773936bf67684969537e1ff68e, 0x4534505cd1ae25925785d3fc1181361378603055264877443d91620f900068582910020279581868784b39367639d8198343776bf81e6836df6b782081a43c17445144d7eb8514e73a94528568724504531ac3653aa5cc1161331358582a21cc, 0x10045181e68378308344d83285a0a24534501af85c11913747c0fa00020268582979581e68368a7976df6b781868743c70971e71071472b72d72e73b45144d7eb37337484b32439367684969537e68e86e3873896b36ac39d0f78320de85a0a2, 0x81a46350f8710d00d60be43a80785a60e60d4e02960f900010020268579579481e68368a79781868781a45144d7eb0f97916f27838666c032437c29a0833776ba3936763856b869e0fa4528560d64484504531b085811a13546347803b03b000, 0x7831ad3300830f940d4421171014ba0b51055de43a86f5a54e05e674b0607447453c974603b00044240d81a7f97f843c3148528c76315a42cc10500043c5cc3a381e6836df81a7f80d00d60be4e085a86f5ce60e60d20e1010003a381e6836df, 0x20268510079484681e68368a45144d45385632c8324e009006036736c86003464e0f90006858291000ee0f481e68368a7976b781881a7f843c1a870971e71071472b72d72e73b22f45144d7eb7e47e37e003b82a79d6c032479f3746a0383, 0x86f5a55e60f98b783484b7837123773933746bf67668d38e3a46bc7c03833867180f785a4531ae11885d0f70007eb70971e22f10544240d84681e68368a6b77f843c44d0f985a1016a068e8316e73864e029a8726e10f900085a1b011a858101, 0x71e22f88244d7eb7e47e37e00ec0ee0f403b0f750f43a8b08078048115dd44e34b1236ea5cc60d1b76eb20d6ec03b00010029720268582979503b84682a0ee81e68368a6b781981868781a43c1a870971e22f44d7eb7e47e340d4421055de43a, 0x7551221f075756f7582aa13e5f785a1cc86d12200013d20313e0006ea3e56eb6ed6ee12200010011c08981e6837eb09044e4b98b783484b11e1bb3c910a00013d3280f70006ff43a50f0ee0008078c750e0ec00081a01681e68382043c1a8709, 0x2563e55f613e2915b785a36e87261312200010079403b1a844d84611c0f781a01681e68368a6df8207f943c70971e73c73d73e73f74174274374874922f8824517eb7e47e37e084d1ec18f5575a46fc2cc1b710a62333853d36c6165902196ef, 0x15200081e7f943c79d10a79f62333810a00010082979403b1a844d84611c0f708981a01681e68368a6b77f843c70971e73c73d73e73f74174274374874922f7eb7e47e01228528045f38b050e1ec5a548d2cc0900600347553ce53d7563a7338, 0x7eb7553ce53d2563a739c1537564b915615300010020282968506779708b8348641ad29a3783f16c00690d66c50bc15600010020268582981e6838198186878b783484b7833773933746bf6b38a07110532241530001007eb46348e8b708b834, 0x7209c6230450001007eb46248d8b708b8341520007eb1a870971e22f81a0160ec12203b7f943c73c73d73e73f74174274374874945144d7e47e37e05a450e2cc7ea8048116318c650f55710a15206782415375410a00006781e6830be6b743c, 0x79000e00c47507215d08100046446123e07200079000e00c4dc7ce20847546115d16a48b4591f70580000ed7d57cc1035da4dc0ef20926720851105200073773171d02305208161b02300073773171d05808802a61f02a00073773171d045, 0x13900e00c00a79281c81d79679879979a0c43c16f070370470d71d73173708f03305f0bd04502a02305229b0f320b0584057d57d446300a00079000e00c7cc1ab47545814d1f745905800079000e00c00a05205820708114d46424d23e4ba052, 0x22f81a0160ec03b81e68382043c73c73d73e73f74174274374874945144d7e47e312210a18f81155615200a0be0600347547553ce7563e500c4e94c920d00a00010020282968581e68306008b0898348643731ad3786f23f16ba06200c000790, 0xe08b6ba1241bb3c900e0006851002027973737916c06f268781837c81e68344d09081a01643c1744517eb7e448e4b90a60ac24b83285a00e4533c984711e6ba00e0002021e11d449900e00010044e83484b11e1bb3c900c0007eb1a870971e, 0x2a4504536c534103300085017d02a0001002026857953736f279129a4796b781868711e1296ba6c53933866760230006852021007eb1a870971e22f0ee00a03b81a01681e68345144d7e47e37e08c650f2d68b059481112344e00c3737916f2, 0x8c51ec55602383484b08b48d06003406203642a00a00068520210081a1ec7ea7976b781868770971e88245144d7e037337c47929a7916c00230332751c07a28967c03623863a402a6c50230002021007f817445144d1c11d44f055d814452856, 0x2cc7e47e35e673c73d73e73f74174274374874944d09006006275402364c5f62ba3da36c4850330450006db5e803300003403642a0230007186b33a700e00010003b81a01681e6831a870971e22f4517eb7e47e30ec0ee00a00e6fc7ea5f350e, 0x40d7eb22f0161054425e786f81e6836b77f97f843c17488245144d83484b78308b32911e37400e33a04561d48d4b918f00c5f664c05285a0a245345017e1ae1186e93ca0450008505b105200070971e88245144e00c6e900c00020210070971e, 0x43a86f5a55e60450585dc59535635733884600a0002026851007957943737916f268d29a43c70971e22f7eb5a581e68368a81868745144d0830f959e08b0896ba8663936763856b80fa10185645305800020268582910070971e2cc81a7e47e3, 0x7eb7e06796cf07976362439937385a0a279145345037b68d1b55931af11985c03b0007f97f843c1741a870971e22f7eb81a00a1875a52d65a47e780380955a00a00081a7f97f843c1a870971e22f44d7eb7e47e37e001603b00a40d4421055e7, 0x48e4e706c04142805800045144d59359933436345005800000a1df1747f97f804f43c1a870971e22f7eb1878a503b2d60455a480903b0007f97f843c1742d65a47e780355a04500079468520210070971e1871df1747f97f804f43c22f45144d, 0x43c1a870971e22f7eb7e47e38a519643a55756f73405804536d03b00079420268510079582970971e43a19644d6796786cf40276332b3994063736d178079140837b68d3777a402139539367d68114f6cc6be6cb2e738a2ff78778605808933e, 0x46146744705f0006852021007957940110cf3776be03c03d8247c00b167b04b43943a2e81963730188180d967967839567d6816cc0d52fa0db1346657dd0dd04540d4424477ca46705800022f15050d43d03b04500003b00a1df1747f97f804f, 0x3a541143f87d08808f0171d317451005800082910079467d1df15b56f7e01a87f37342ac5364508141bd5fa08f00043912543a2e819681840d0885640d21df6d856f3767342d659264808800040d4474891df56f45c83a7e00880006657dd5f3, 0x37b44d2d60880fc1e90cb7e785378a7ef3bc0880004361dd08800079520268510079403c03d8247c00b167b04b43943a2e81963053730110188187910cf3776be6cb0584361871f574b36c12505f6fc7ff8010690db42542e67d0a209686a867, 0x6530996d33a088009c30a2ab6cc6cd37703c0007854e509c0007dd66513408f40d4424477ca51308f0000450171e71741d346408f00079579420268510003c03d67b0580df67d04b43943a2e81963050118183737917ff0db06c6be42837785a, 0x75502e00079579410020268504b43943a2e819630537301101881803c03d82467b7a27c00b10580df04367d6810d50881346657dd08f1871f574b36c5f346140d4475641df56f5026f970653651744d45113a7f885a0a254a42845386732c411, 0x1751c37607e22f80d80c4615bd2150880890880006db65908800019643a7dd6651342e840d4427ca7bc2cb8a843d78f59621205800004b43930544d70973c45185a71073d42845371473e86a86772b73f72d74172e74273b74374474802e749, 0x4b43903c02e05843a1966651342e837301808808f0bd8780c400005819643a7dd6651342e80bd80074d08f22f0171e71c63bc0c41f50bd00051359d7500c400019643a1342e85537bc80d6300bd00050d63051018780d1d308f00017443d0f1, 0x2cb0dd0000cf15b0174f41e70d90007e07e37e41a80171e71743bc64d5100cf00003c02e04b43943a1960118180580c47e05f31870790cf0c400019643a7dd6651342e82d669c1e90cb7e52cb0cf0000171e71742e62bf0cb000202685011818, 0x4391962e843a0c46fc7ff0d97e58a84474428011e716b1871b10dd7fa59316f7da04f2152c07f80db2d62440ef0db00062659b34a0ef0001002026857957940c404b4390113737916796786cf37b07e3993778b86ba6be8ad0db67d0db0007e5, 0x2c01400c437b07e0db3778b854e6be05800010020268501137379137b07e3778b86be0690964250db0007da2e82d62440ef0c400001181804b4391962e843a03c02e0c46fc7ff0d940d4477e50db5021df16f4f50dd03c00003c02e01181804b, 0x1e75547e253681413a55f5071d90db00044d85a8674288603ce41507a45345142a3da13685d3e088d1d025c8613f428901b4000c400010020268501181844744240d43a2e81963737910588a87067e57ff8015287fa16f2155025dc61d1b17f8, 0x6796786cf37b07e2413990cd3776ba6be2d98ad54e6316cc8ae2202fa7eb4b90db0008012e82d68526310ef0006851002028017ff6fc05844d01181844744240d43a2e819637379122f2c00252b68b854e6be37737b2d685215f52816f7d6502, 0x3e71f12870f35eb2f336235a58b6c088031e3576d301a0005966197f90f300040f01a01a00040901a01a00079410020268579580105844d85a03c4510a242486742886070971071472b72d72e73b7443ce44240d2e83730110187910db0ef376, 0x3f527520041d1768611370ff3e03d825c0f300068520282910001181843a19644240d5531df7bc13403c4510a24243f844d85a86742886070971071472b72d72e73b7440c43ce07a45332c2e837379111713678f85d3e03db88d1d001a2be3f4, 0x40d05803c4510a24243f844d85a86742886070971071472b72d72e73b7440c40db5531df7ca7dd3ce41507a45045344788237301801a0f31d41d086285d13788c41d01b6ea6eb6ec21041929255f54f7340f95135e71f501a00013d3070f9000, 0x8874b05800019643a2e805813408f8788130bd08f00008f5107e008f0006fc7ff0d905800003c05844d70945185a7100a245371442472b07a86772d42872e86073b74489a74501a7463f11d085d3f210e01a00068520210001181843a196442, 0x5365f98140bd0001748265f35570f147a07e46108f00044d70945185a7100a245371442472b07a86772d42872e86073b74489a7457463f11d085d3f210e08800020268501a43a2e819637301101881805813408f17443d0170cf0450f107e461, 0x160bd46348e0b18b70898655945bd6be89b3ef75234308f0006857942027951000118187347f303c4510a24243f844d85a08840e70971071472b72d72e73b7440c445332c86a41542843a2e837358204154e06767b67d6be7a20082ac2ba362, 0x8135100cf0006fc7ff51c7e07e41a95103bc0171e70bd00020268505803c4510a24243f844d85a08840e70971071472b72d72e73b7440c445045301a43a2e819637301101881817443d82601722f1df0451871f556f08f6fc51c7e053d3762d6, 0x5027f30580000171d31e70d900010020219601181843a2e801a08f0bd7dd05844d85a03c08840e70971071472b72d72e73b7443ce4510a24243f80c407a5107de2c07bc0252b60175a35178008b81e72197f354e1255e46be5f428f0580007e0, 0x1a16b7c143c6f66653bc6fc05808f40d4474f51df5027a856f7e073451701a0005107e00d915b08f0007eb82705800043a19601a0587eb7fb1340176fc1e74f45647e401a00008f01a43a2e81960118180bd0cf0586f90d91df0450ea1f556f, 0x86043e6860110188182ec32b88069e8522cd2da62d10500001a43886043e68608f6c269303c43b78e1858610db28819a7a20fe8241030007854e30fe00085d86285c8610fe0db00005843c5965172c50bd00010079108f0000118181962e843a, 0x7090118181df7c116b55028d6f61a87065021bf80d40d4425d93377a843886043e68608f6c26c069303c43b43978f8015dc7e20bd1031057a269282477310a7168801222d028062d0fe85207e0fe0006db89712200068520237710a00001a438, 0x10500010037b0fe0000118187c116b5501df28d7a801a71e70980d6f61a843886043e68608f6c26c069303c43b40d4427065d95023370fe66f5dc7e10bd1057a219a2778620bd00066f1972747731053e585a40e1050006db60510500001a71e, 0x3c43b43910510a6be1402f31977a20bd00043886043e43b4396be1995051223e53f12826028611a514000043886043e43b43986a40e88985a8693e70153f82873238621a51220000587c116b55008f0fe69268c1ec19a2da2188110db50e185, 0x7094380118186867e07e52bf07e5084637a28240580006fc6ff66514d00040d4425511050006f67c116b55001a71e7090118181df1a828d0bd5026fc6ff6650bd0000bd0118187c116b5501df28d01a71e7096f61a843886043e68608f6c2693, 0x43e68608f6c26934390118180bd15015232b0fe15310a3956be1562f338a7a215b00079467d1560007947957a41530001006cf1520007951006781500001007946790bd00055016b7c10bd10501772614d0584f40580000586f643c16b01a71e, 0x1e71b115d15e7eb80d16616724232e1fe15e00051c5bd80c16700044770616624224452816600080d7eb1b18c15bc7fe7ff31978f1660001e715d1b101740d4424478a870644a7fa7725283192445bc15e0007e52b201715d00001a438860, 0x1ab00017d68e07d1a200079467717d0001760f16860180b130c25d6cc29f71638038a68e17700068601881808f0bd15032b0fe02115310a30c3956cc17600016a40d4424475021df16f44a0dd16c0004f47eb1df51c5027fe7ff7f37f455b16a, 0x465954640251ca00005801a43886043e6860110185175132ec2cd8801b000005801a43886043e68608f6c26c06934390110186be2f37a21771b01c86cc07d1770007946811c80007a208f6c06933806ae1a239838a6ba8411ab1b00007958ad, 0x15b01a71e7091d87e37e42b21db64d1d80007e50cb2b21db00005801a43886043e68608f6c26c069371e70903c43b43901181816c6f96fc6ff7df70680c1348b41765ed7aa0f180d17710a6922f31b02f52c56d36301ca2ec8801d80002e9, 0x15e1d872615d19a1bf16e43886043e68608f6c26c069303c43b4390f151c84f6f96fc2441778b410a6922f31b02f52c56d36301ca2ec88017700001a43886043e43901168619a7a269219727410a3e56be8891992763e719a00019a27786219a, 0x1df17744710310a6be1402f31977a203c00001a71e70915b17744280d01181805815e1d819a1bf78f8527eb16e21580166a01240d10361d72615d2cb24470643886043e68601869268c2ec7538802cd10300001a71e70980d7eb15b011818058, 0x14000079546f13a00020213a10300072644240d1ec7f778f66f86f56605800010082985103c00001181801a71e70905815b15e1d87261bf19a1ec03c0174428a878f7f701a00001a71e70915b01181805815e1d872615d43886043e43903c686, 0x44244a0f001181844714014970971e43a5645537e46fc52850216f1400007067e516c14900040d44244a0f001181844701a03c68608f19643971e7098a87067e52cb1bf16f0580bd1501520fe39910a68d6ba6be02138b54e19950510314913a, 0x1854e09654577212433e06f6ba1ca0001be1278581be0000116be8182c04471170835458b854e1b000001881808f0bd15015215b0fe39940610a6ba7806be6cb1ab17715638a7877a27864e70dc45e19a00010040817700010040215b00040d, 0x19a2d61874d15e62445112c07d67da7fa43a8564521e701808f10a6be6cb1b04341be17d1ca4668b845e08947a5fc0dc0ae5bd41368d60034606f1d838355f58d15106f0001001511510008296852931d80008500ae0ae00068608f0116cb6be, 0x5287da16f4427fa45240d03c68601808f46645e0e808947a64842a5be5ff0b76113fb2161b06004600ae10313c54d1dc00082913c13c0006858292351b000003f06a42606a00085506a06a00085503f03f00040d44268601101a81844752816f, 0x5547f850a7e26fc01a4518564531872e844d44a0f00118184476860187fa52816f19a2d60ef7f72448524d12c05115e606f69206a4668b80890250833e31dc1ca06f0000118182c001a68608f6be6cb1ca71a8b845e6ba0ae3271ca000818447, 0x81844701a68606f8a87067e52cb1b17fa16f77219a3192445bc06f0001401e701181844744240d01a68670971e2e843a5536fc8015547e27f806f1ca19a16f19c51706f0008012e844240d2d685215f1ca0001401e740d44270971e43a553801, 0x38a19b47178785886d50d53778615515c27828328623616d0dc13a1ca3224b514403e1dc3d115c0006852051dc0006858291441440007954d61ca0001ec4f380780455214000001181844214006f19643171e70906f00014040d44244a0f0011, 0x28616d1ca16d00020268582928b3e719442685657e42042729303e16d00001181819671e70943101a43861143986b01e52516e06f03c68601808f0f01400bd15015215b0fe2e539940610a68d6ba7806be6cb0211ab38b17719954e2c71566cc, 0x7094310867e37e455116d2a04ae08600001181819671e70943116e06f15c7fb16d1ec1dc4f351c8078040860860006ff3ae1dc00001a19643861143986b01e52503c01168608f0bd1501520fe39910a6ba6be1ab38b19954e15619b86d278283, 0xb00ac6d36d60dc0b00006a96ac0b00b00008500b00b000006f4f67e751e7f91b832e50e6230251f145903a1f70004636ff3ae1f10007fb2e81872d64c81e10007fb7e47e357a8158b685243a86f71e65670915c00006f01181872619671e, 0x71626e8773e557206d20700079567b2050000118181e755c7f404f1b116b0866860181f945e1fa1fc6d32eb6d82cd2fb5882031f90007942382030007732d77161fc00016b1e704206d5991a62cd57f1fa00001a68624b54e03a8240b045f1f9, 0x7f97f88c31b161116b7e37e00182082091a689172c20b20c5362a220325620c00010020c20c00037a6681645193d223320c00010066820b00010036c20900081819001808f5882f82033833a76cc20810a48462f2080006386228a2208000, 0x15613f2f853620800020213f13f0007957bf20e00008f68d32720d0007e08c301181806f1e72a04f61ef7f87f91901f902555c80617086f7f404f32e1b101a61186b16b7e47e308668601854e2f145e20520720820c74b2f02323b74ea189207, 0x7e71ef1b872551e5bc8867f87f919072904f55c8885cc8062121f72040251f92076be10a69220d8a242789f48462f6371a620e57f20815c0000116be8181e77f97f855c7f404f8c31b101a61116b7e37e008606f68601820820c20918a2f0507, 0x7877a27864e70dc1f755816f4691f95df1de44d45133e85645315c00075044d3a91c58911f90007f47da4691f700001181880e7fb7e37e008606f01a68601815c1e716b1e143971f71e43852501e86b8837096117211b18c32a088432e4f6885, 0x68179c0826ba2ce8ad67608200001a6868247a206a0970970008550970970002e843a2d655380185215f15f0007e47e37e008606f01a68601101881808f80e15c0bd15015215b0fe07939940610a57a6d17806be6cb6fc7ff1ab1771566cc38a, 0x32215189f3e52070007944982080008574eb2070000185975150822cf1fa2cd6d81f90001000820820006db0820820002cc4387881397b230230043b0822fb2fd2d169b6af67668088e6cc37e39539a6a70820006cb6be1397b2302688379677, 0x87732d20f0000118187f420751759960b20700020368601101871638306f8180791e74f67e701a08f4581f70420324680b52072f020c2db6d32de2f84376cc00710a88f3276c00ae20700079570020c00061186b03c2322073b72831a31a1208, 0x8574e82070000118181f97da1f90007e47e315c5511e708606f0118187e00798065e686f5538015547f815f71e7092a04f61b87e711b1901b101a01e52543843944a0f06865cc0971f71f920720f2d71f900006f01181807986f1e74f620726e, 0x81806f0798027f37d61e74f67e701a68601820f07551759960b74b2d21a62cd2e30342722072830750007f966f0420326d34684372766124120750750000118187f37d601a6860182d71fc2f07165171562030322e127d3834682070b520f000, 0x8527ca66f5547f907524b54e8246c06d30dc3a583a1561c803a20c27851727a86d3b71a307500006f0118187e00791e74f67e77f951e7f37d61ef7e468645846908307559751508218a2cf5095d313f20751907500020222c2070007f966f011, 0x85502b02b0006f980f7ea15c00008606f0118187e07e37e415c55107915f71e7090758c307500006f0118187e07e47e315c55107908615f71e7091e72a04f61b81ef11b1901b101a01e52543843944a0f068608f1f95df7d67f38025cc656212, 0x1fa0822cf2cd6d81fa00016b1e77fe66f43a51c71e7fb7fa7095547f37f47501b17355df20f00068601881808f6f96fc6ff14d55313415c0bd1501520fe07939910a57a68d6d16be0211ab1561c801d7a24e748e02b50d87843901e2c71f9000, 0x7916b1e768601808f5531347dd80e1e10f180f43971e43852580780444c7091b14cf0121905dd73557b1ef55b1fa24b54e8246c06d37a20dc46746a0b52068801fa0008184f407980f8041e757b1ef44c0f180e16b68601878d4910258a750d, 0x63232e1fa00001181806f07501a0861f94f420f16b1e76860180791fa7ff8017f751c7e71ef2368257fa82b7f37f466771e4387091b11b875060d5df09749146647a74b5975990324680b52c157f87709700006f01181808607501a1f94f4, 0x8806e42066921f90007e16f91d31e77fc55451c20f18787850d1d300007508606f01a0111f94f41e716b0977e17e27fc55451c20f18787850d09700068601808f43971e01e7091fa0bd1501520fe39910a68d6d16be0211ab2c76cc50d47120f, 0x5150312200007c168601101871688021f5975992d72dd7a26d36d83a021f0001e750a1a626827221f0008187c150a1d34f40791e768601851c0f144a3c04394385251f902550d5101a62680822cf2cd18a26a57421d0004f41e746125d459458, 0x10a58b62f19422200022301a01e52501168608f22c2f81566cc2f210a3846c36b988f22c00001a01e43901168608f20520c2f16be10a38420d6ca29f22c0007956762230002d82de2052220004f41e74594580b503147403100074b2cd466465, 0x6860188184f41e707921d7fb2368257fa82b82888a44a5547f37f46671ef73580143971e43855b70986f1b17501b842f21260121f22059703102508322203100001a43986b55b01e52568601101859759920338322222c6142842763b76be1a1, 0x6ff13455315c80e0bd15015215b0fe39940610a68d6d17806be6cb1ab1771561c801d7877a27864e70dc4d51d321f22003e41445257e41e03100068529022000010021f21f00013d28e21f00082928c1d300001101a06f0860750977c150a1d3, 0x9702b19643a1874585576fc0860001f547109700016b43c6f64564636e46f946408600001168608f0fe10a6be01a0bd1501523996d11ab1c815601d7a24e768d0216e08b843901e2c707500006f01a03c68601101881808f0860750970316fc]
private def sub_c_0_6 : List Nat := [0x1168608f0fe10a6be01a0bd1501523996d11ab1c815601d7a24e76cc06f01847109719643a18748e4f402b6fc5571d300003107501168608f0fe10a6be01a0bd1501523996d11ab1c815601d7a24e76cc81832b7e606f01808650d461471, 0x21f00015c16e1ec51c55016b7c18114f31d30000317e606f01a01168608f0bd1501520fe39910a6d16be1ab1561c80750860541d350d55016b21f4f419643943852501e2e419961119b8225378583f510608600043c6f914d5101962ee52521f, 0x1a68601101808615c0f11d34f416b51c24232e22018720f71e52521f5101f97090820541fe10a08320d05608500085005605600008505644305600015c1d34f416b51c32e7ff7fe0f181850d21f4862200004f416b51c68601843902520f1f9, 0x80e5bc19005648c1f820482403a53189120b03a00081880068608f05408367205610a68d3270560007e47e38151ef55836d33c80e17056470943a71e1700007e07261961ec71e84e70908620f0002a07e02bf51e1e77e74f60860000317e606f, 0x7e37e00317e606f01a0118181de2a008632e4f61bc8531b82045bc0561900560000857e40317e601181803a43a1878b656403a0000857e37e00118180318007e606f01a68601871e4387092091de2a032e0861747f87f91bc84e4ae3ea1b81a6, 0x2c02048b845922284e4f681651780724448a20b21f03a00045908f7e720b21f4624b96f18078040892c18815dd1b92220001000d721f00085013d0d70d700068c75269e6e459e2067a220b0008188006860540256e064020d10a2040001e7085, 0x1820f03a6fc6ff8c314d7aa7ea5f344d7093a91e771e4f618774d8b02048b822203a0000850118180318007e606f17003a16b03a00001181806f0317e68000851701e77e47e37e001a68601808f03a05644d7093a971e2e843a1e12d669c890, 0x7860dc7a24e76cc06f0857e00790310757e47e38007e603c0564580541707fe43a43971e50847127670943c4121de08359317000081856480e4d55f217017000020228b1700006fc6ff5570560000857e47e37e00118180318007e606f01a686, 0x1501520fe07539910a6d16be1ab1561c86cc01d7a24e717016e19643971e43852501e4712e41997096112ee19b1f88225398580541063f503100068608f01103a0fe10a6cb01a15281815b4067801770180bd1506be3996d11ab1c815601d787, 0x1523996d11ab1c815601d7a24e703168d02103a38b03c19616d43971e43852501e86b19970961119b1bf86d27828328606f3221ca45248403e42632a85603a0006db60306f0008500a003a00001a68601101808f06f0317e60857e07e303a0bd, 0x3b72842863ec3ee2a910616d0a000079416d16d0008574da16d00082910029110600043861143986b01e52503c86d2782832863221ca03e0851d83ee0a00002026852920850008291d60750002021d406f00001168608f0fe10a6be01a0bd150, 0x118180311df01a03c68601808f0bd15015215b32b0fe39940610a68d6d17806be6cb1ab38b1771561c801d7877a27864e70dc03a49606f0750a02e843a2294917d67f319a6f983a5176e46244a803a0000dc15603c43943852501e0a01a31a0, 0x43a18756f7347f37d636d22f55733c16d8010ef5565dd5926264423311be25a17d1700000118181960311df03a7eb2d62e81e91f543a18756f7f301a1dd3a922f5570560ef5024427e053d16d00081810a0f202b4265571948015865920a0000, 0x69b6816cc38322900036d71a35202b5dd33c1d60000317eb03a2d62e81e91dd44d6860110180898181961df1f543a18756f7f37d645122f21e1705507e302d5cc5025051291d40000317eb03a2d62e81e91dd01a4518564530118181961df1f5, 0x8516d0001c87e302d5026cb6cc6ba6f938322954922c0001c868668c0317eb03a2d62e81e91dd01a44d4524500110180894511f51871968181df08f1d63946cd3838803a06d816d02d6cb6ba2291d60007942292290006db2292290003913a5, 0x1801a8180311df03a1962e843a2d622f7eb1e91871f548e1dd4518560a071a45344d45245008956f7347f33a98b636d1ea21e03c08f1c81d622336b22c55705633c16d8010ef45e5025dd0b559262644208e7e00927de8b70547f85ff3e74d2, 0x1a0317eb03a2d62e81e91dd45185619618743a1f548e22f0118181df6860180a069216d3a42050a000068601101801a8180311df03a1962e843a2d622f7eb1e91871f548e1dd4518560a06921ea1d445344d45245036616d16d000686011, 0x19442685657e4204273fb89f2103f072c10d3c91d60000a043901a01e2f103103c06f1991a116d1d400003a0317eb01a03c6860110188181962e843a2d61e91871dd1f58b644d45148e4520894500a006f1ad1cd5fe16d35f0a000079549716d, 0x86d28328632289f48403e4103e542645215185632a1ca6ff50216c7f37f47f623500061103c16d1a386d20827828328648832289f48403e4104260851d84528564202340001008292332330007944b722c00061186b1a31a03b73aa2843e73ec, 0x6ff7fe2762783e742015621722c23372c2381bf19730f23e1b73115c569440d77233e0a000079557623e00001a0a043943852501e71e70971f8837218848857258867298881d41d603a0312b22f186b0118181df68601823423523800061103c, 0x3703716796ab7c975e37c6d06dd2380001bf16e16b1b15bd1d40000317eb01a03c6860110180a043971f71e43852501e86b8837096112f172180d8848857258867298881d41d686d2832863b732289f48403e4103e54164264528563fb32a1ca, 0x2a769456e2d27c175d59308924f00010082987a24d00079424c24c0006db24c24c00038f6c02383913976816cd69b38324c0003a56c067c23867e7ac7ad3783726906ab7b13747b02380003a56d567c6c06d77b27b337537967a68f3927627b4, 0x6be10a68c69203a0317eb01a03c01808f72616e1961ec43971f71e43852501e86b88370961172180d1d48848857258867298881d686d2832863b732289f48403e4103e542645219730f8566d32c732a24c1ca6ff66f86f27855d15600824d23e, 0x2863224844268564512b223523500003a0317eb6860110182e843a2d61ea1e91ea0000110a06be03a8180311df7eb01a03c6860184382e843a2d61e91871dd1f556f44d4513a948e7f345286502d4503da05613350213a13f2570006860110a0, 0x1ea10d43b10d00024f01a1ea43952586b10d10d00001a61124f6860110a06be10a20d03a0310188182340752351a31a025e42685657e10d10d0003aa3b742743589f2843f03e53f142010d3c93cc0f810d0001944843f425e0006111df86d283, 0x43971e52501e86b7094cb0e080d2b23b71a386d20828332289f3e54101512342356ff24f2570892340007eb45b0ce70650d46178e25700014d7ea70632e16724f00050216c7f37f47f623500047174b2342340008574aa23400001a24f257611, 0x1984381962e843a2d622f1e921e1871dd1f544d3a948e36d56f08986502d7f33da55705633c1700ef50245e5dd08e44213f78c4f18be07510d00010d01a23419643952501e0e01983b719800001a61110d03a0118180311df7eb03c6860181ea, 0x10d06f01a03c0a01ea43952501e1a13b716d0e00a000010d0110a06be03a0317eb01a4382e843a2d61e91871dd1f544d4513a948e4528654503da1cd1333aa0a00006860110a06be10a20d68c69203a8180311df7eb01a01810d38c22339e880, 0x45c08c2155bf08c00085008c08c0007954d31a70007955f91980001001a717000079444410d00003a03101a10d06f0a07261961ec43943852501e86b1a16113b728428686d19b1a023266f86f55d25389f4843e542610685657e4200a0000031, 0x16e1961ec43971e43852501e86b54e7096118246be80d2b21bf1d47a26d310a3a50dc68c1561c821f4cb19b20c24c85886d10d28328627806f07532203e3b725e89f4263e541085657e17032a1981ce3f61125008077ea80444c0121a781784d, 0x85642742648403f00068608f01a0a024b6c00117a24e76d33a51566be08c03a8180311df7eb43971e52501e7094cb80d2b26c37c02d32c710d23516b1b159311200014d70650d10d00068608f01a0a024b6c069303a0118180311df7eb03c018, 0x68c45c21f0ae4db19800001181808c0311df03f43843a03a7eb2d62e81e91871f556f7f301a1dd45185668608f0a024b6c00187a24e706a6be6d35f35570dc45c02d1120000a003a0317eb01a6866118247a203f1122e82d61e91dd44d451452, 0x3a956f7f311209519869210a6be54e3da1ea5f306706942a0110005026f96fc7ea8b278f1171ea00001181808c0311df03f43843a03a7eb2d62e81e91871f556f7f301a1dd4518568b636d68608f0a024b6c06930184e706a6be5f355710a02d, 0x6b00010082982a11200001a10a81e8196836bf03f8a008c0a000082968537408c00010078303f00001143943854e82403103a00029771203100010083401a00068601181801a0317eb1df03a0a008c03f4382e843a2d61e91871dd1f544d451, 0x2e84362d61251dd0ef0765a64513a94421747f800a85653d0ec80e06a0d06926bf45f08c06b6934e01120be67a06a0008550ad06b00001101a10a17284603111254e4e74397a24361dd08c44d69345206b04042704000085004004000085006b, 0x85005d05d00029783506a00001101a10a17203a2d643643a2e87e401612504007621e5a61df00a04000001101a10a1720167e45f356f7ff04082406a4387f32e84362d61250765a600a0400005f37ff7e456f01101a10a1720167e08240d6438, 0x8c23408f68c02d21f46504000010082968585e23400001101a19867a11202d69368d4650c21980008500c20c200001106a01a1988467b802d1ea4651980002978451ea00001101a0d60be6936ac46505d54e02f0e863919800085002f02f000, 0x8b86585644d4523a92d603f8663ab68371502d3da81e5571df8520ef36d5dd4421241981980006db53a19800003a1871960400400000110a003a1f543643a2e801a10a1720401250761df56f7d67f37345026f914d7ea0565178b21bc442198, 0x1a10a4265204275871d545457713f10253f13f0008291021020006851d51d500021e51c0f18175a67e725700001101a10a1722d62e821e50e8b07e78038090166f981751c24c00019643a18701101a10a1724361f52e81250761dd45104048e, 0x45285686519808c13f4420ef55702d67a84624c69368d38913f00001a0e886505d02f63924c00001101a10a1722d62e812521e19643a07624c8077ea8044632577e07e35f37de81180117400a1ef59244c45e06b13f63105513f0007e308c03c, 0x4f426100001101a13f5aa01e52543843910a24c2f02d715667a7151124712e46c66948416b937e6ca29f3986936bc38f2600002976f724c00043843901101a2cf7182cd77384619800004001101a10a17219643a4361871dd1f544d45148e125, 0x1a5aa01e5251124716942c96986d208c2780002777e52bf27227700027610540d44270655044a4662770001d32e627600001101a10a1726332612730003202611747f87f927240d4425542610001740f14ae2a02720003202bf2998a815c1d3, 0x71e70971f88372188488572588672988801101a4398655aa01e52543804010a1726332732772792c91823b70e028686d1d627e4a927300001119b6ad19927e00001a5aa10a1727cb69569068b6d227827927900010027927900013d470279000, 0x7c17e419b2617eb7e67fb44a4667067f019b0002737e47c113f71e70901101a4398655aa01e52543804010a17227928016e4666ff7067f05ed1823b728623286d19b19b00001101a10a17245b6ff7067f05ed1823b74a90e028000026013f198, 0x17027328a2c91826946ad4a526c2f10844ea7fe66f86f2155bd5f62850400007cb21e4ba0842155bd65528528a0001002ae2850007eb2732730007e67fb88a8257fc44a5157ea2a046627300026013f19871e70901101a43986504010a172273, 0x6bf03f2f32f408c6ac13f00001101a10a1727cb03c04013f43971f71e43852501e5aa86b86588370961172188488572588672988819826019b1e716b1b118a1d686d28328632203e3b789f4844103e54264521a685684686669532a2f0197208, 0x270007956802730007c084138b26000008c84611268d06a01a7b810a6bf7ba39917d00e1983833a76c66bc20c39a37d71119b00079571b1980000110316ac7ae17000004001101a10a17216b18743971e43804b70986043b15e43e81e819683, 0x7cc45b78f11121214500009440c7ce26722f5135a403226700010004d04d00001a10a6bf81908c17284619b71671526037d20527339d00e17d1c86b484202728a00002761a02700082c02702700009440c0c902778c6750ed7eb74e75d63d4dc, 0x79573826700020527339d22100067a01a10a6bf81908c1727cb04d6f43991566c66a586e1ab2236a437d20539d6b484276b7fe14514500049a14514500040f40c09416e7fd2212425417dc7bb7ec4dc48b4b92987ce46114526772f730702, 0x6b96b438428a00079479c28b00001128a38329f28a00029768582910043952543e04b2f343b7122f439c6ac71637478328a00043886043e03a43901101a10a1727cb08c1702f36bf8196d028a7ae69311214517d00e22137d6956de2673a7145, 0xbb0272054db58228c05f02700082c0c928c0001c803f71501a10a68c39a22320d08f6c00703806c36b438407000010007007000013d07007000004001101a10a43943886586014508f03f69286668c20d6c271671539a6c022328a1c828b380, 0x7911d085d13613710e3da85c05f54e1e66c568d32737705f0004453f61d005f00013f28a19601103f68381e01a10a1721f543643a2e81250761df36d68c69271538e0318b639a7168666d208f0401dd4510a217d1c80703a388f6ad6b984237e, 0xa242486742804167d7916c06c270971071472b72d72e73b8607447453ce41507a3f845332c45043a19688269405f3f54181e241d74620056f1378613f44ac27d3e03db28901b0de09b25c4006522be01b00010020268586742804169489a860, 0x6b282e3a703d00068520232c02700028a19643613f01101a10a17243a1f52e81250761dd04008f03f6d269286668c20d71671539a38e2230270e93833a71566ad29f37e6ca2050bb38448e6da03d01b01b00010079479568520244d85a451, 0x2e10e20905f00079464e10e0001000a70a700013d0a70a700010030a09b00008c69301a10a37d6bf36268d4510a245044d85a4531720760df39537e6a63930cc8188b61df36d56f0d348d7341ae88d7e75fe4ac5a659433a7f934e59262605f, 0x37d6cd2fa09b48e7160413504283fc10e22820902e04100001b08c68d69301100e28a43601a10a1721dd45104044d85a4530270a245013f1f51252d643a2e81967cb0bb38448e27322303d37d05f1566cd84304109b0a78464283fc716228350, 0x4243f80c428e00045144d85a4530270a24283fc10e22820902e28900067a7166a01e600039939067a7166943831d000001b08c05f69868d69328a43601101a10a1721dd45104044d85a4530270a24501f52d643a19613f7cb1563a320c0a7846, 0x69328a1f543a19613f0401d068e1e628e38948e8462fa1d000001b08c68d69328a43601101a10a1721dd0404510a245044d1e638935028e28e00028a43601101a10a1721dd70971071472b72d72e73b0404510a22d684603154e289860305744, 0x84667a08c00e01a10a1727cb6872216d06ac2673893a769f1d000084608c00e01a10a1727cb6df1566d039c26705f00001b08c01100e01a10a69368d05f6980411d037e20c2216ca0313983a53896c77163836c66bc38f04100001b08c68d, 0x1250762d668e86e3893506ac28f29048e28f00028a43601101a10a1721dd70971071472b72d72e73b0404510a282454e02e7444243f80c429000068e08c02701a03086510e65728f1ae85d11813613753f28f0008292bc28f00069503d38428e, 0x6fd2734db4e00e40bb7186c70b529000010074028f0007e06f950204100001b08c01101a10a00e04111267a05f1d028e37e37d28f6c939201b00004111284667a01b08c28a43601101a10a1721dd0404510a245044d85a45319613f43a1f52e8, 0x1b00001b6b728a19643a1f513f43601101a10a1722e81250761df56f7f37347d60415171c817d0401dd4510a283a2917e35f305645e58220539537e2236b40e40e40007f901a10a17250245c0f10568650b74420e863629100001a28f0df28c, 0x1101a10a1727e67fb8270fc71e7091492e67e37e455104000001101a10a1727cb04013f28a1962e843a4361dd1f54511250a207601b6b717d1c86d08b61df36d56f7d67f37340415177f829083a0e42917e35f305645e5827c006782408802e, 0x17443c43d7f87f904f03b6ff43a71e03a7094691f77f33ea03b0001747f97f804f43d43c01b01101a10a1728b656f5647f303b5135020f173470671e70903b00001b01101a10a1721df1ef04081540d4420f014970971e43a2d64e10e400001b, 0x3b13f56f7f37d601101a10a1728b656401b43971e43803a70948e45e70680c2bf80d2c10b76fc14d0567f27aa51324f2155db7187350e880308b8000460b541284627b2d767362334a1dd00001101a10a1726ff43a71e7092352bf13f000, 0x1c81dd6b46c92c62c443e1f70007946b61dd0007e47c101b01101a10a1727eb0fc22b81071e14970913f00001b01101a10a17203b7eb7fb2360fc64d56403a7e37356ff66f51426b03b00001b01101a10a17203b13f8b65641dd2e82d61e903b, 0x1e922b83a56f7e481040d4424475535026fc13f00001b01101a10a17203b7e413f1f72e843a2d61e922b81040d4424475535026fc03b00003b13f7e47c101b01101a10a71e03a7094a823580c10d2c10b76fc6ff7df03f7188b408c0b551300e, 0x1f733128d13f0007e47e37d67da5581f700043a0e401101a10a17240d44244715f5535026fc13f00001b01101a10a17203b13f7eb0fc0af03a03b00003b01101a10a17213f03a4f984083a49249166f13f00003b01b01101a10a1722e843a2d6, 0x43870926b2b22356f96fc6ff14d7df70680c10d8b45130f10420224644612c10b703f71808c0b500e6c91c86b42c42c643e03b00024f40d4421490f026b0002e62722bf24f0000e401b01101a10a1722e843a2d61e969c13f2e68152c87e37e4, 0x1a10a1720f14380420224644612c10b703f71808c0b500e6c91c86b42c42c643e13f00019671e70901101a10a1720e427620f10d0001bf8a80580e40007eb7e68272367fc8280dd04000003b7eb04003b0000e403b01b01101a10a17213f71e, 0x1720f101b53763024c1fc1fc0008550ad0ad0006926bf0ad0ad00001101a10a17203b19671e70972616e1ec04010d2b20f11bf03a01b51c84f50d6f96fc6ff2448b451313f4c946a2c10b703f71808c0b500e1c81dd6b46c92c62c443e13f000, 0x71e70972616e1ec04010d2b280d1df03a4384397cb6d00f113f5507c17a881128d2187f17f210c4694635bf28f0ad34a52501e1fc02259d26b2fc2eb2730317732f082e1566ad37e13f0000117182fb7731c86b403123e3a426b00001101a10a, 0x69368d17d1c86b439023e3a42f16c601e2fa14526b00043901101a10a1fc71869d77384603111271a08c00e6b369317d1c86b42ed1ab23e43b2232ea1fc00001101a10a2eb03177371603f08c2676ac11238968d1fc00001101a10a17203b196, 0x52501e6ad2c92900006ac27b28a00026b01169d43901a10a1727cb71a08c00e27b17d1c86b46931ab11267a04d1dd3996a437e2056c73a42f16c601e0bc1451450006db27b27b0006b06b339b27b00001169d43901a10a84603111271a08c00e, 0x4384390110707ae3a32ef52501e86b6ad18686d2832863e53b789f1a132226b00001a10a6ac08c23408f03f0706c071639c38329f07000001101a10a71826b14528a08c23408f2906c007039c38329f14500001126b14528a08c6d26c23a3, 0x1a10a17219726b19929001e43b1228602913f13e543e07a28227442486178f0a21858018521692926271970001006fb29200010082931729100071e70971f88372188488572588672988843843904b3015256111d686d2832863e532289f290, 0x40d4427723371fc14559661d7f903b00019671e70971f8837218848857258867298884384390111451970312211992603a42f37c043e86001e1821d63b786d28614500003101a10a7a26bf19b37d71526026000019671e70980d1bf438439011, 0x3a43843903c04003b01b01101a10a17285324c2d72f067a7151922901d615120813f00003b16b1e701101a10a17216e1961ec71e7091b11bf0405bd80d8a81d320f04000001101a10a1727cb6d003b72616e1961ec71e7091bf04010d80d13f, 0x16b1dc14551c32e19701219700004003a71e70901101a10a1721dc45803b1b17cb6d01fc43843916b01b7fe7ff43d24232e1fa7dd08659744c8a724c2d70af7a72c11970007e008684e14500071e70971f88372188488572588672988801e525, 0x1fc48a20f59759b1b411e33a4fa11e00009009171520f0001fc42748489e42620d0261fc0005201fc4261fc00005589420d1fc0007e06f951c19900003b1e701101a10a17200f13f1977e67fc82819700003b1e701101a10a17200f13f71e709, 0x78a84f44d4513a915f4528561fc8b845926b20f3e329585467a8460be00f00001a10a1726f17184b90b726b00001101a10a17204001b19743a2d669c03b1e700f1e10fc2e816b81684e4f65108077ea8042c051c5525172a024444d451452856, 0xe869d5801bb19700001a10a17285280116b1e73e36231b433a58071806933803128a23406900003b16b01101a10a17271e13f70915e13f0007e17e255411e00004003b16b1e701b01101a10a17200f1972e843a0fc2d61e169c19911e7e7853, 0x670d602e0881d10001e701a69d1241bb2755801b91b467a5771511b40002023081b400000f44740d44244a04001101a10a17215f03b16b43a5536fc5287d62d601b4d18527e72e878a7ef5e61e780155485345144d1ef8b806920f4b91d10b7, 0xd21b03fa02603f6d25be1e63360ad0001e73fb0d25204261d162c5771d917f25e0d200082917f17f0002021d91d900068521b1d100085540b0d20002020a80a800003b1e701101a10a1727cb6d01d10d245f28f4e70ad0ad000011031070824, 0xad3e306908b46606900019703b1e700f44240d04043a5538015547f844744a01101a10a17215f16b6fc5287da2d601b4d18527e72e878a7ef5e62c085345144d5118821ef7cb6d020f1b40ad45e46628f0a80b708b0e84528564b24504531be, 0x1101a10a1722e82d61e904000004003b1e701101a10a17200f40d4420697f755366f86f56600f00003b1e700f40d44211e01b01101a10a17213f0fc06906900000f40d44244a04003b16b01b01101a10a1722e843a2d615f5538536fc44d451, 0x1b116724232e1fe0d200043843901100f81e68303f08c01a10a8196bf86017043e2f30ad00043843900f81e68301101a24c2d703b00001101a10a17203b16b00f7eb04071e7091b180d2b206916724232e1fe00f00016b7e51660690007eb01b, 0x39322300e38468b37e68e86e0ad87243986b01e03b8196bf01b50d0fc16751c84f1996fc6ff7ea80c7e780313f18245a5db3b70b708b2844644126040550e838e63b0e800001e13f13f0001822623b713f00024232e0125bc5bf3370fc00016b, 0x1664b21700e016d1d56f60564631a03aa13f8202f686b8196bf0e301b7e17e210c1635dc52205538e6493f263b31603a0002022311700007e721816600001101a10a1727eb04071e70980d2b20d20f100f81e68303f08c6b768a6df68784b818, 0x3a00001101a0e800f6b781e68303f08c00e0400ad03a43943852568784b8183932233847eb10a17271e70980d2b20d201e2fd03b26168b6df37e1823b728686d71f8837218848857258867298881d627e2800b70f103c68a68e86e8725507c1, 0x3a00f6df0404388200ad5252f643986b01101a10a17271e7092b268784b8183932236b781e68303f08c00e38468b81901b14614a54603a00004003b01101a10a17271e7092b280d7eb01b0f10d20e85507c116603a7f18040125bf61f337, 0x68a6df68784b81839322301a00e38468b37e68e86e10a8196bf38e38f0310700400002d603b03b00000f68701184b81839322301a6b781e68303f08c00e38468b01b10a1727eb04071e70980d03b0ad52501e2fd03a3aa18226116b1b159303a, 0x68303f01b7e682788a1705ab86b43919643a0501340260ef17000001101a10a17288a00f81e68303f08c6b768a6df68784b81839322300e38468b37e68e86e87203c0e823c1631700007954b316300068522d0e800001100f81e68303f08c6b7, 0x24f7e54d140d44244a7a355280319700003a01b01101a10a1721e71d485314540d4427e57f74d155356666f1450001e703a01101a10a1721450d214500003a01101a10a17255016b7c110d10524f17f00001100f0a004001a10a17203b03a81e, 0x6112f61a329086d14528328624d32225e89f20164164973517f00079414514500085749514500001101a10a17203b17f10d10d00003a01b01101a10a17214510d24f40d4427e54d11977e71b85115da80410d00001101a10a17201b03a14510d, 0x16d1d90e000001101a10a17203b03a00f68784b8183932236b701b71e52501e7092fd8a817f1ec85324f19700000f81e68301103f08c6b768a6df68784b81839322301a00e38468b37e68e86e87203c0e381982001b10a43943852501e86b1a1, 0x22344d45245036b70971e2e801a10a17203b01b78a5961bc1b400031c56450a16d00017001100f0a003c03a6df68784b81839322301a6b781e68303f08c00e38468b37e10a17243971e43852501e70910d8a81973b70e028686d1a029027e24f, 0x4c845336b1cd4f501316d1e71b41fc0261be15f1d13fa7f87e725c59b5113d012401300003a01101a10a1727f77bc1d100019601b01101a10a17203b03a00f43a16d1e70a00501fc7bc5548011be00000f6b710d45185645368701184b818393, 0x1b47f87e203b01b5a45158767ea15f44a1d146685344d45145208b4503e37511cd1242751240004dc48b0b776d1b40003aa3af01100f0a001a10a17203b03a81e68303f68784b8183932236b701b10d44d70945145271e8564501962e843a050, 0x39322301a00e38468b37e68e86e87210a17250a03a0a066f1b47f87e22e81247e780380955244287651012400050a03a66f1965641e74f52e888200f81e68301103f08c6b768a6df68784b81839322301a00e38468b37e68e86e87210a1720a0, 0x7e78535a444d1be45217f00000f81e68301103f08c6b768a6df68784b81839322301a00e38468b37e68e86e8720a003a10a17250a66f1b408412443952501e86b1a12fd42629025e17f1f312400000f81e68301103f08c6b768a6df68784b818, 0x5520268533fa4518561240003aa01101a10a17203b01b0131972e81244c801300001100f81e68303f03a0a001a10a17219705008443a19603b01b1244f516d1e717f5668094d15a415f87612400019601b01101a10a17203b03a00f43a16d4f5, 0x39322301a6b781e68303f08c00e38468b81901b10a3af01382723c23712443901e86b2f75b00130003af01100f81e68303f68784b81839322301a6b708c00e38468b01323c03a8277fb7e60a010a17203b01b19643a05015f13416d4d18520ef, 0x4000001101a10a1728098037e717000f0a004003b03a81e68303f0e301b2e80504c855205564463b73504000017001100f0a001a10a17203b03a81e68303f01b86b4392e80504c802621e78a21a1bc44219951012400003a00f68701184b818, 0x5a410d44d4514528564501fc1be45336b1331d17f859b44e1bb2750130000e01962e801101a10a17203b17001b4c803a00f43a16d1e70a005081e68303f10d8538761d110d00012417003a01101a10a1722421bc04071e70910d8a80861dc51c, 0x4ad33a00f0000130ad43a2e819603a01101a10a17216b7c107612504000001101a10a17203b03a01b1700e01962e843a4c80134f50130000e01962e801101a10a17203b17001b4c803a00f43a16d1e70a005088201368784b8183932236b7040, 0x1a10a17203b01b0130ad2e804000f78a40d44221a0500000130ad43a19601101a10a17203b03a00f81e68303f08c6b768a6df68784b81839322300e38468b37e68e86e01b87816d1e712144215f5531d14d13147e785344d4510a2450350597, 0xf88a7eb7fb7e644a8275125117ea01300000f7eb0177f01e75387e37e464d01100001101a10a17203a0130ad19643a01b7e682713400f0ef00f0000130ad2e819601101a10a17203b03a01b04000f78a7e780380984d0500d951001b000011, 0x5126f96fc6ff7ea70662e1347097357261ec71e82557b0402364472dc51301100070971e81e83268346803406002e08804000000f01b7e67eb7e37e503a62e7091e77f771e18f03b0007eb7e37e464d03a00000f7e60137e362d62e85201b000, 0x8044680ef00000f0117fb7e67eb0170ad1ec18f71e2117098a81b88a385255361c66f2126010e000000f7fb7e67eb7f705071e7098a80e461c55321231966f86f6010ad0007fb7eb1871f58c756305000000f88a7eb7fb7e644a82701101b03b, 0x1240007fb7e67eb1e77267e91c603a7352e68a85dc50a66f56410d0000117fb7e67eb0e01e772603a2e60ef7e905073571e7098a81c65dc50a66f5640e00001e77eb72603a2e617488a8277fb18f71e2117098a81c61b81496018a38323b47e2, 0x5c82371600006e605b16005b0007eb8277fb81e8326830904654e008301a84b0e303f0a83544ce4b20e80e80007eb8277e64477fa15f0007fb7eb12470971e2cc1871f564d56373586f6105641250007fb7e67eb10d0177f70e455366f86f566, 0x45185a45370971e18703a7eb7fb1f556466f64d7357e65541740e881e6836878180de83268a6df8206ff02744a8275285021f01600600883e530502e16d1600001004fd16d0008328186870a27eb8277fb4654e008301a84b02d05b0bb393695, 0x82071071472b72d72e73b64d7357e666f5541742cc44d85a4534510a28270e859b16017086a40e06042802e74446589a42447a14605a6950e80007eb7e67fb55445144d85a45302770971e08830502e16d3e51701c71700006db5ec17000044d, 0x16044e09034328546557d47a17000081e6836878180de83268a6df82070971e1877eb1f564d73503a4510a244d85a8277fb5fd17040e06002e46542405b05a01a29a16000070971e18703a7eb7fb1f55646ff15f81e6836878180de83268a6df, 0x17f85213401100000f86f66f0110e01251701b87fb7e68a360185221261c17f0007eb0170d91e781003a17200000f0110e01251ec88a7cb7eb8277fb7e644d70971e2cc1871f503a64d5642e67356ff66f86f63185280415f81e6830e861d61c, 0x21285261c0e00007e67eb10d8287fc17f00000f7e570615f7eb0e47fb7e612566f86f60131421261c1700007fb7e67eb13480185266a1c62123375545fe50a12500000f7e67eb1b831910d61c7f70e00007e60110e01251ec1701b81728a861b, 0x85645344d4524507e67eb7267e919e73561d19715f6b725a36b8311b40007fb7e67eb6fc6ff5531970007eb1701961e772603a2e61700007e67eb7fc8281960007eb1ec18f01b18703a2e617000000f7fb7e60e017017f1ec12566f86f6018a3, 0x1c70000e070971e17001145185645344d4524507e67eb03a1b41ec18f19701b15f2cc1f56b764d73561d25a36b8311b400003a0e070971e88a7eb8277fb7e61b48257fc1be56656350a1b40008078c74d15152cc1be0000e070971e170011451, 0x5175152dc1b40007eb8277e67e06f97fa1b400017003a03b18703b00000f01188a7eb7fb7e644a8270e070971e1701b41e71878257fc01b03b5121be18f6fc56662e82173561d1c72364472dc5130e000045185645344d4524506b725a36b831]
private def sub_c_0_7 : List Nat := [0x85645344d4524503a93ce7451d12526742a27463bd3e586d2af1d10007eb82551581e6837976b782059d2dd3ce1d13a75d52335bb5181131d400081e6837eb8277e635624101a71806046545d0b71d100088a7eb2364471b415f7ea197726825, 0x1b481e6836df01144d4524504518564536873661c77978203a90e088a7eb8277fb7e66f96fc7ea1977261ec8251be5155525660ad62e7351d41d16110342dd42746548a05d08365f01a08b0ad0006df6b782070971e71071472b72d72e73b451, 0x1f564d73505061063156480466f86f5545635e544e0906ea4656eb1e161174b42784648405d3244262340f20ad00003c3ce6ec1d440123325b1dc1e10007944b41dc00003c2b41061d11d40007944d41d100018f05005000000f70971e17003b, 0x1a729a39384b1a700043986b43861142748442685689f01e2903e51a11d43b74202841d400080753987726e3e51fe0007eb03a2e61e900000f01188a7eb7fb7e644a82744d7094513a945271e85688217003b1b481e79768a1c76830ad512187, 0x8272701a73b459b5392128046317358015dd21b2901a118a3b701a26929a21b00043861142789f68a6df8205251a087086d67126c3646705cb73321b00043986b43861142748442685668a81868701e52503c1d41a086d28328603e3b732a189, 0x7e617f1ec1e91e77fc0114386117f07eb87901e5254391b87fb44a42789f1fe27021b1a74103b428353986d8041d61a363118a3b773501a5dd29a26921b00000f7e60e00ad8a817f1ec1e91e77fc7eb8257f087901117001e4391b888a7fb44a, 0x81e68368a43987729018a19201a6bb29a2d423100061186b22d2313b71a11a332222d0002842693e729a18a01a23100068a6df68728326886d18d1a368e3b737e26969522d00000f81e6830ad0e08a817071f883721884885725886729888, 0x17001e5254384397fb7eb81e68321b86f8071fe13453987726e29032d1a11920673b784b23247921b00000f0110e00ad8a817043986b21b57e4264841947e617f1ec1e91e77fc01e5254381b87f07eb7fb44a27022d2315398045e663173521b, 0xe00ad8a817052543801e28686d1a043928417f1ec86f13421b8022361907eb1e91e78257f08797fb7e644a8275cc21259d1b888a59b1ef7fc6112dd1fe26e57189f06742748b4914520830ac6150670007e60e00ad8a817f1ec1e91e77fc011, 0xad0e08a817f0111705251b888a7eb1ec1e91e78257f08797fb7e644a82721b2361905cc21259b01e4391a13b728686d19526f19280759d2037fc43861168608f06767a7160060071e63835b46bb46810a18a2c120d88f3b65af23d006000011, 0x3c544670a0a544d4261b81b170c43918f18761f00700021b80286f0ad0e08a817f1b888a7eb1ec1e91e78257f08797fb7e644a8272361905cc21259b1ef7fc01117043861143986b01e1a11923b728400601a7151d91fe55f89f25300600000f, 0x1e78257f08797fb7e644a82721b2361905cc21259b1ef17071f88372188488572588672988801143861143986b01e52586f8021348520062901d687786d67a2832861a615132251255f48403e7e30854261d8007856420006000850007007000, 0x17f1701ec1b843943852501e8791e91e782521b2361905cc21259b59d2030062700078772e32901a119218a3b76bb28618d86d00600001e52543967a7161a63832901a119218a3b76bb28619586d00700000f0ad0e08a817f1b888a7eb1ec1e9, 0x8640a500043852501e2902861a086d06700000603b2cc06703b0000060e07fb7e67eb03a0672cc71e7098a82e614008500000f0060e07eb7fb7e644a8275126fc7f062e8a873570918c71e06700000f0e001188a7eb7fb7e644a8270ad8a87f0, 0x43986b01e5251e70672901d63b71a686d18928369532289f48442617050a28117d1c839919560a6b933508f1700003923956c71950007fb7e67eb55473503326c14010a2cf26a86656b6861700000a50050ad1400006858293780ad000202685, 0x1e01a28668686d08f08218d88e1d817d1c83991fe2cd00504d2ce6c52231ab08200068608f68d8801fe27320e2ce6926b91531fe00037c39368b82e2ce1fe0002fd2fb27382e37c1d800071e70971f8837218848857258867298881b1438611, 0x1b827001101e43908500617018d1a13b718d0000060117cb7fb7eb1e708201b18d70971e82118f56618d0000060e00117eb7fb7e644a8a87f017f18d18d00000f18f43971e4385251927092e38a81b817d2702d118a6bb18d0002cc18a438525, 0x86d1a62832818463226b717d1c81dd89f23619080239919560f0335cc6b97e309505d46613400043860b0670821fe00000f03b71e7090e08a817f1b87f04380067eb7fb7e644a27018d60b18d00000f7eb7fb7e644a03b71e7090e08a87f017f, 0x5127e319568371681e2fb12c20300600000f7eb0342e346817d0462fd83127322312c2de1950007eb0851e77e67fb03b71e7090e08a817f1ec18d86f13480155450a7f01b101143861143986b01e5250067cb44a82760b1fe3b71891a11a3290, 0x2fb27382e8312c22365ae01b00000f0067eb7fb7e644a82768371681e2365ae2c071e4387090dd7f017f5121ec03a1728535252032fb01100000f88a7eb7fb7e644a8270110e00060851e78257fc03b71e43852501e7098a87f018d80713401b, 0x7e601b19e7fc7eb82582188a8277fb1be01356618f03b00000f7eb7fb7e644a82771e70901b1241ec1721977e551201b00071e7094380110067eb7fb7e644a82752501e01b6b717d2362e30dd01317f03a85301b00000f7eb7fb7e644a8272fd, 0x44f60129501a12c5f65b513413e00010013e13400020232512c00068a6df8208186878041217e544d45185a4530278320de46809012406002e08812400086040e3e516d12400000f7eb7fb7e644a8272c02b30e00007fb7eb66f86f566085000, 0x45188a0118218257fc86f3100e082785f1241c78826e944f60129501a08335648c04616d0007eb88a01101b19e8218257e67fc03b7fb18c8017ca86f31008518f0060e082773518185f12485344d4524518826e96ea6eb1c768a3ce1e16ec090, 0xf00688a7eb7fb7e644a82701101b19e18c8218257fc73580103b1817ca86f0853101ec18f8040e085f12485344d45213e61142789f57d16d09034346859804600c35600c00013e7e601b0067eb7fb18c73503b18119e8017ca08518f853, 0x68a4654681e10e06747466ea6eb13e00035601a7180b70e000081e6837976b782000688a7eb8277fb6110342dd42746546848a6624843a74266e502603b00000688a7fb7e67eb7e07e31811e782501151518f7f70857ca01b000807804310011, 0x1b5120136f96fc6ff7ea7f01977068c718f1b472644d70945155256668781881e6b782571050a6830407145e73a91c745285672b73545045372d36572e73b03b3ce74513e09087206074657f3e53a72af5d286d25b3bd2a200c00044d4523a9, 0x16d7152e48412c92c269420c16d0002c70258414db19126f3b716d0007fb7eb03403667a71511202503b0d713e00045848b6ff0d700010003b03b0006db51a1d70360346a23730d76a303b0007f070601300000f00c88a7eb7fb7e644a827882, 0x85303c52501e61113e46816d2e387729019218d6862c702508f0d724b5af6c06932391915ae1dc2c323d0181a200c00082922e1910007ba17d01a06a69d03f6a67b808c2c928e18d00000f7eb7fb7e644a82767a6837162c181e2365ae203383, 0x10a2d46bb10d0000111b81ec0137fb7e67eb7e58a815f12566f86f6013141c62123375546697350850007fb7e67eb10d1967f70850e455301100000f00688a7eb7fb7e644a82700c43971e4387090135127e07e403a0117e51e717f1218251ec, 0x7eb7fb7e644a82752501e10d67a68381e2360dd1e90071a617d2902e51928417152c700700001e52543843900c0067eb2e38772901a11923b718d6862c702508f10d2d274b12188e26918a49e10d0007fb7eb2d274b88e48918a121000866695, 0x86f0ef7fc82543917286b01e52543800c88a8186b71a757e42619448422d5e680446851510d1d812100043843904704671810d00071e70901388a7e67eb1ec1b80071720ef2117e58a88257fc15f8a38328044680ef0001ec71e70943900c006, 0x1891a12901701a68076954682c710d08200071e7090110ef7eb1ec0851e91e782517201e0138791b843843900c88a7cb7fb7e644a82766f86f55412142f21259b60160b1700821a13b70820007eb71e7090111ec0851e91e77e67fb66f554735, 0x82b68a1a757e4264841211a13b72842862531d108200043861143986b01e52571e70971f8837218848857258867298880671d632286d28312100071e7090111b81ec0821257e60851e91e77fc7eb82517201e43843900c00688a7cb60b1fe3b7, 0x1ec0851720077e61e91e77fc7eb82501e01343900c00688a7cb8277fb1a118a3b701a1fe68602551508f0d72a024b82b6c07970070007e671e7090111ec0851e91e77fc7eb82543817261143986b01e52503c01300c88a8270ef0825158072a0, 0x44e0906ea4656eb1e161174b42784648405d4263240f223401100000c0067eb7fb7e644a82743971e7090130111ec0851721e901e86b0820070672901213b71a648418967a8464266950be2c70d701a03f8650844667e311b00700071e709011, 0x1e966f86f0851b45545e956344d45181e8046830118320a20e84505dc16044e0903504654e00130a64d21063e50a847a0060006db5650a80000820a801a0a60002020a60820008614ee1c901300081e68368a79745144d8823a91c74528565e5, 0x182fa7eb02b09718764d01300000600700c7636861381501520bd3996d139a68c10a08f32b68d1533956cc0187eb82743901e4712e45110110007a079200c0007597930070007eb8277fb7e688a00600c0072cc18701b89d1f50507356103bc, 0x8f1381501520bd3996d139a68c10a6cb15b40678017701832b68d15339515638a7877866cc2fa0dc6e42367eb7fb7e644a8270135ae51273419c19749272601b00000600700c7636861381501520bd3996d139a68c10a08f32b68d1533956cc, 0x2a272644715715887f5303af3aa01401400040912d0140140008295550850001008aa05000000600700c7636861381501520bd3996d139a68c10a08f32b68d1533956cc0187eb8274652fa6e401101b7e27f846801100000f00600700c763686, 0x6112e55ac01b00000f00600700c76323668608f1381501520bd3996d139a68c10a6cb15b40678017701832b68d15339515638a7877866cc2fa0dc7eb7fb7e644a0506be7a24e74b52076e43a037682788201301b5127e27f815515419746a858, 0x7877867a210a6cb6be2367eb7fb7e644a8274e70dc4c908500000615200700c15b4067801777636861380180bd15008f3996d139a68c32b68d15339515638a7877867a210a6cc6cb6be7eb7fb7e644a8270502fa4e70dc08501443852501e471, 0x212367eb7fb7e644a82701101b08507e74c0a819115f0dd44715444d45152a85a0a223b4530273610d70110007955b90d70000171e74560a800000615200700c15b4067801777636861380180bd15008f3996d139a68c32b68d15339515638a, 0x6d139a68c32b68d15339515638a7a213810a6be38b2367eb7fb7e644a82708507e0a815f0dd44715444d45152a85a0a220724a4530273610d701b00000600700c7636861520bd15008f3996d139a68c32b68d15339515638a7a213810a6be38b, 0x15b4067801777636861380180bd15008f3996d139a68c32b68d15339515638a7877867a210a6cc6cb6be2367eb7fb7e644a82701b0502fa0144e70dc47171e4b55127092076fc6ff15480c52a8b401400000600700c7636861520bd15008f399, 0x68c10a6cb15b40678017701832b68d15339515638a7877866cc2fa0dc6e42367eb6f96fc6ff19780c7268b482546a01b00000600700c7636861381501520bd3996d139a68c10a08f32b68d1533956cc0182fa47101301300000f00615200700c, 0xf01101400600700c7636861381501520bd3996d139a68c10a08f32b68d1533956cc1560187eb7fb7e644a8272fa6e40135126f919701b72644d45145d0898561ee59845385812b05000000600700c76368608f1381501520bd3996d139a, 0x51219701b44d45108985659845312b1c385801100000600700c7636861520bd15008f3996d139a68c32b68d15339515638a7a213810a6be2367eb7fb7e644a82701101405008507e18b0a815f0dd6fc6ff44d45185a0a245345036111978f011, 0x15215b4067801777636861380180bd15008f3996d139a68c32b68d15339515638a78778610a6cc6cb2362fa6e40dc46a01300000f0060bd15000700c76368608f1523996d139a68c32b68d1533951561380187eb7fb7e644a8270116f4085013, 0xf7eb7e67fb82744a0060070bd15015200c3997632366d168639a13868c10a6be0117e07e37e403a1e70797e544d70945171e1875ae2c062e80155466f01308507e85a4dc4530961b559800600000600700c0117e003a0794477eb1e7825, 0x10600048489e4260ef08408f10600084667a68d6933890ef0000064610e800000680f0d700000651c0cb00000615c0850000061d305000000627603a0000068a880d0140860cb1d301b0000061740f115d0140000062150fc0130000060f1011, 0x11b51050d1fe3b71891a11a369512186d89f48428342641785657e08432a03f01829a37c0ac80e12503c0007954d912500043986b01e52543802501a03f08442648412118a8531922e318d11b00043861143986b10642757e8a24260ef05508f, 0x68608401a42618a48412115f0000e867a01103f0180250ac12d1d86b744c13e46715b0007da7fe16e7ff13e13e00040c7db13e00000651012d00000f62012500000643986b01e5254380f101380d15c51c10c80f8042761c667a7cb03c44a57b, 0x10616018748617017200001101380d0850cb7ff7fe05003a10c0d701b0e815f3c016018748616d17015f00087530e17000040c44916d00000614e1600000e801101380d0850cb7ff03a10c0d701b33721243943852501e86b10603c73512515b, 0x6db76618b0006db76417f0000066e717700000646417200015f01101380d0850cb7ff7fe10c0d701280480705003a01b33721217244a3c043943852501e03c7355dd12586501a02517712d0ac0291d86b744c13e46a03c00000621d177000011, 0xd744c0be7ff80480744a3c043943852586b1965971252e373557b8771d457e09f4261975fc8661a70000061971970006851006e819700085009f09f00017202919586551701a6c82c31960000062ca19500012d19102902900000650d191000, 0x1c67cb67a84615f03c1724580be0d01776d019044c13e17f18b76876976a0291a76438004394385256715e286b19680e59748a2e38771d457e09f4261975fc86603c0000111728460850504580d067a7cb0cb2421776d017f18b76876976a13e, 0x110b50290e064343902501a7180b715f0000850cb7ff7fe05003a0d70113c016016d6431700d40001120e817245809f2c108c1976930d409f0008500d40d40000061f909f00001101380d0850cb2427ff7fe10c0d701280705003a01b337212, 0x81e17068311b03f57b0847354265dd12519448422d17000010c01101380d0d703a0500850cb7fe7ff03c01b24209f15f8043372121c643874b1911257351b481e17068357b11b1b400033721210c19044c13e1a746a0221b400000f65d1a7000, 0x1e0d712d1911fe1a63b72901a101300010c01101380d01b0500850cb24203c09f0d41b44384397ff0d701280480703a33721202501a17019044c13e4670221c31a72cd2cf7180d70000068a71c300043902501b86b01e52543880d3372121c6, 0x1a70007f97f817401740d44255417000010c1c62123370132b28c32a003c32e0100d719017001300000617017000051c5cc7e37e47da7d65df1700000062150d70000062b208603c00010c7cb01101380d01b03a0500850cb24203c09f0d4439, 0x43911203b59718a01a6861d621f1d800000620b1d60000064621d40000061f11d30001b83e301e5254391c911b02567a71671501a18a5975992e42038413832c92c269420c1d10001a618a29018a0000065bc1c900000600f50f1b4000006272, 0x8f03f01837c56d6ca1de0001e716b1d30171d80000060ea71e70980d0d21d30000060d21d10007e02b21de8c32a003c32e1747f87f91700101a784e1b41bc1b83e31ef1c904f1901d11d31d44591d867a8461e91a70000068711e900001e438, 0x84667a0850cb32e2420500117cb0e81724580290d01776d044c13e17f18b76876976a1965975992e387729019218d1e92c31920000062201e90001a703a1d843986b01e67a0850cb1fa1d10117cb11b12d1911fe3b71891a1695121484426084, 0x1790003ad3b21791790007946b81f90001000020020008303561f10001007946841e90000d00a03561de0001724581770d01770008461a70850cb32e0121fa24203a1d81b11d10500111de1724581920d019017719200003a1d801e525438439, 0x5dd50a15849003487259b53e2fb0800006b743986b01e52543884667a0cb7fe1de15804639c12d2320253b703f1a108412142648415800068a1e968701e0e03566e21f183179e48010d8720021f948115812d2621624c63b7179158000857179, 0x32e01168602515b0291580008296850aa0aa0008558500aa0aa00043986b01e52543867a1e717210657b7355dd50a49003459b5971fe3b71a11a318912186d48426c42614008410a86610600052543884667a0cb1906b717710608044a57b735, 0xb90b90008500b90b90000460477167182dd2c36d80470007cb0131a701103a1d11b11d80850cb2421fa32e80780401219210643986b01e52543867a0aa15801a03f10d08412d59b4260342e348418d1212e41a11d915b08400079549415b000, 0x291600d464317702900084667a1a70850cb32e0128048071fa24203a1d81b11d11e70500110137cb4394381920801060840e84581770290d06d044c13e17f18b76876976a1965975990470b903f01815802900000622715800067a08c1970ef, 0x46746a15f08000003a1d801e43902501a18a10a1120aa1d108505068781882081e81979768a84b2f76836bf6c003604711b03f15708c68d32438f8916bc1511e814508000000f5430470001a70850cb32e1fa2427ff7fe03a1d81d1050011846, 0x6f97ea51e0800000060fc0500001a70117cb03a0500851d11d80cb2421fa02909f0d443901e08012d1911a61fe2903b71a10290001a703a1d80850cb1fa1d101105024202909f0d401e43932e0127ff7fe1b102501a18a59708044c13e047022, 0x6b735638315800000f00678e8b75105a550f5952cc80c71e70915100000616711b00000600f5951060000d47250d400088588472188371f0d40000061990d000000684f09f00000600f0f127622f5962cc50d6545507c1080166084000006, 0x6d17700000610a01a1587f37f444715f0a44645cf1747f901755c1df16700010a01a6861120ac0b16be6cb07d28b17d1c86ba0a41ab2230a400000644715b46407e44c32e51e7e78038098171517e801715f0004477f31747f80174921df15b, 0x18b0006db5a818a00044240d10a6fd1c815620c0de6be6df01a17f52816e24344a52f1df1035024f10751890db17f0006851da18900044240d7e37e47e51777fe7ff7ca17f00000600f70971e6fd1c815620c6df8a551618773419c043558088, 0x4bd40d4420598090bd15038a39a7a23a018b6fc6ff70644d70945185a71e0a245388245036178f11911785c88d1af1cb4a25532751ed18b00000600f6fd15638a44240d1c820c6df17f16b6f60f05161df04243822f73418a7f624906d06e224, 0x19700010a6ba1920cc1960002236b93851920000064bd05980919000001a6863760bd1501521383996be6d868d6ba1ab38b3a015618d38a18d0008297952ff18d00000610a01a6866fd1561c820c09b0de7166be6cb8cd39138268d6ba0b1464, 0x85c1d10007e780949019600010a7b711219619738300b7166be8cd1d11a62233a800b0000060a410a7b711218b18d46440d19019619738300b1a66be3a81d122318b0001120c50cd22117d38300b6d81d100011238300b6d81a600017d1c828c, 0x6ba1d11760794591551a817744d45188d85a09909685d4535cc11f11f00085b4a71770000061520bd39215600700c6861381760794594777e37e41a81770561551541ed1ee3cd15500000f00640d0dd48c70945171e0a209622f4505951191af, 0x1df0b101748c40d11f0000060a419715546419040d17600000617443c7f84b919615500010a01a15811f46a1747f87f945f1df01740d44255411f00000610a01a6861120a418b17443c43d7f84ba00b4b91960070bd15213818d39900c6be68d, 0x6c04c94cd25017600000683d15b46a44715f44c46401a06a32e51e7b87e78038098174c91671ea15f0002978441670001747f87f915b45f1df01740d44255415b00010a01a68615816711f32b88038317d17646a83d1747f80cd6f445f841, 0x600f46446a7c055016b7c16f61664687ea15915750f1b70241d123f4b801f1d95a025c3d83d01622df89a1da1d900079459f1da0007955a11d90001001d11d100013d2301d100000617655016b7c116651e8111591571ec4a81f21f03c918b, 0x1580e38194d046a01a06a7b86b73836e179e81e79d79f84b7976c06bf68368a6df82081868718b1ea1d94cd1b02504b801f7e780380924852315745d83c1e745a01f00000600f46446884f7ea2a050f44d36201f07f59101f00010007f07f000, 0x46a6c007f4cd55016b7c11664688078045e607f00044240d25007f4688077ea80415915789a18b25b3fc85a44d0125da8a807f00052d3d525c18b0007e780380924807f7ea15915752d3d525c07f00045d83c1e745a07f00000611211f0fe15f, 0x70909071e28922f62e02000000644240d7e58a845b5d91bf3371d95bf0901de0006db5c21d900000600f6f61d123f4b85185a918b13b0201d93db0200006852b71d900010002002000068513b13b0007945a218b0008078045e615900044240d, 0x4511310a245014200082910014202300000f11211f0fe15f7978196bf1580e34d06b738381e79d79f03184b81882068379e6e101f7c068746a14607f0c01767c144240d5508525e76ff06206002315916b1660f06f683003f68a89a0201de44d, 0x1fd1f01ee02000079455e1ee00082954b1e800011211f0fe15f7978196bf1580e34d06b738381e79d79f03184b81882068379e6e101f7c068746a14607f0c01767c144240d5508525e76ff15916b1666f66c088c3093a20200235181d11de44d, 0x5102300011211f0fe01f40d44215f7978196bf1580e34d06b738381e79d79f03184b81882068379e6e17c068746a14607f0c01765507c115916b1660f003f6c068a6df5e68525e71421b051813b85d1d51e417b3cb8611e84ac0230203c82a8, 0x1b01d188c1de44d4510a205113145001f00070971e81e68344d09040d4425507c115916b16668a89a3ce03451528982105105100055085280140d4425e90f08c722f62d0510007264b851813b85d1d51fb5753e70230230002020230230006e6, 0x1ea19617000a84f46540d4428078045e901f00011211f0fe15f6b738381e79d79f15879e7c00316e168303f0e384b8196bf79782081868746a4d001f40d44214607f0c017655016b7c16f60f016615902086f0ce4e95e71ec2a16fc801852023, 0x6d00df1561c809b02315528f0b168607405137f05100079430b0510000df1c815609b7160de0c58cd2236d83863a868b8806d937d0230006876df0df02000000611211f0fe15f81e8197971586836bf01a06a7b801f17443c43d7f87f9326176, 0xf50a90a90006db7c20a900068607469220e07f0001006858c80740000061120fe43c43d0512052730744ba1550da0d81971563833866fd7166ca0be6d30313320510001120fe7cb0206d028f0b16860740a907d1c807400043d0fe7cb020, 0x6920ca07d1c80df71720e6b501f0000511120fe7cb0206d00f50df0231c819028f0b168607d6920ca0f50000511120fe7cb0206d00ce3831c819719028f7176866b569220e0f500027320571607f01a06a0a97187b87c439d7ba7c50317c60ce, 0x28d45c1960000067e00ca0b18416f411f19989924214200000f0066f97e016b6f627650f78e11f00040d44244746716b0f045c1df0ca0000061c81120fe0511977174bd07780905100000611211f0fe7cb01f0206d00510f540d46428f0b1686, 0xf114219728f0771420000064bd0778090770000067e00f12056874fe1960da0d86ad03107084239b6d208c6986de1420000066871120fe7cb6d00ce38317d20501f7e068669289320e6b50510ca1420f11960510000060a805c1df55016b7c1, 0x1960f119000010a01a68619700b38388000b00015519015500000610a01a7e00a40ca11f19946732e44c1d500010a01a6866870bd15015232b39915368d14200068701f7e01120fe7cb6d00ce38305114240d0ca0f50510000066877cb6d07e0, 0x16b7c16f628d50250f5168c62b90a80000064b94bd43c1d500010a01a15805101f7e01d519040d0ca15500b1960000060f107719602319000000601f7e01126870511421d519040d0f107719600b05100000611205114268701f7e015500b0ca, 0x3953996cb18d1561c868d6d101d1d50a840d0ca1890a800044744210a6be01a6f97e01de52816e7ff24316d52a1df1030414f11890750db18900000600f16b6f60f05161df04243822f73418a7f624906d06e2241de00000600f0a84611df550, 0x7b83933847c01ea4800811464421de32617615500008c55016b7c10f015945b1964dc1ec2a74ff8621e41de00085b4df1960000940810810004090810810000ca19019000005101f6f97e011210a01a6861581960bd15015207e13832b0090cd, 0x4ff1e01e44b01ee0003261761760002427e78038094c98171e80006d46d93a01de0000067e01580ca11f19946732e44c1900000060a80f51120fe05101f6f97e015519081881e8196b779715868379d6bf3836c001a06a84b71803f79f83179e, 0x1981de3910512603a037f01a06a7b87ba1550a80f50fe01f6f97e01ea0cc4801e822338617655016b7c143c6f645b7261ec8111ee27650f8c602471e43843b70986029180d10c43e5bf1840904b01f01801d15a01760006db5c61f0000146105, 0x3865031e01e40d31e400000f0066f97e027650f22f71e70980d1b810c5bf20300078547e1fe00000f0066f67c116b5506f97e015963244270927650f71e22f1fd0007c116b55045a8111ee00000600f11203f08c68d69338903139917d38300e, 0x1e44673264cd2501995124421461fe20b18721117600046545a7e72110008078045e920b00000f6f97e043971e04b20770920b63213b1fe1fe00079553520b0002022ba2070006f97e055016b7c143c6f61661ee1ec1fd1fe2030ca10514a831, 0x1f7e00f515519017668381e4fe0ca1670f119855016b7c16f61ee1662030f50000067e00ca19989924219800000600f0a80f51120fe05101f7e26f97e17e001a06a03f7b808c7ba68d69339938917d03126038300e3a438e37f1981de391176, 0x3409017d3831f01d123f1da17600000600f7e016b2766f96f650f22f71e70971f88372188488572588672988843843904b43b2918607c15500f116620381168371615581e3831d123f4fe17d18b8cc1760006db51f72c1550000061120a80fe, 0x71e05100000611201f7e06f90510a80fe0f540d0f117619916e1fa0d970971e0ea16a8197971580200e36bf4d06c04cd25001f00000f0067e00f16f955016b7c16f616627650f20322f1ee43971e43802304b70986043b80d10c2915bf1766f4, 0xea71e0ea0000064610f17cb6d051c6fc6ff7ea15c1511df01a06a28f7b84674c97f37f455b8a42111ea1670f500001f8321120fe7cb6d07e16f97e205140d4420ca44720b5282424650231970ce3830a80000066f919916e1fa0d916a7090ea, 0xf7ea6ff6fc40d4427067ca70971e0f51672cc1045e762e7c12c05130f500000f0065501041901040008a52dc2c02425a41900005175152dc16700000600f2427e780380955281722f8a52cc51721a2dc0f50000f516e7aa16a1e715e017709, 0x19800044240d6fc6ff7ca1900001120fe01f8320a80ea40d1900a800000600f0a801f8321120fe7cb6d00ca4470695282cb7ea70971e8a51872110231970ce38319000000f00644744216e7ff43d16d0f51df50206970971e187543190069000, 0xf15e70971e1878a51de0000067e47e37e07fe16e7ff43d1db5577091e771e0177de81318774f19c00040d4421987fe7ff7ca19800000f0061907e570971e4474427e38a55162cc18789d19c2dc1980165a67f91980007e47e37342dc558592, 0x7261ec1fe01781144d70945185a71e0a222f0ec50e55648d03522382d17d0390654281fe00082c06506500082c03903900003506142403500077e1bf1fe00000601619c7e01e42bf51e7092c871e22f1f000017417015d22f70971e1e4000006, 0x7cb6d07067e52350ca1ec21b1ee22000000f0067c11120fe55016b1666f643c7cb6d008050f1f02761df28d45c50221b1ec1ee21d0000231970ce38321b00000f0061120fe01f8320a819819c1de1f050f6fc6ff1fe0a80000060167e47e3557, 0x2200001df22f22721d0004476f90f50f500000f01f8321120fe0a855016b7c143c6f621d4424471051df22070971e22f2275166f90f50a80000067c155016b16643c7342dc7f65a68062cc62d22700001f8320a87c116b55021d1051df1120fe, 0xa810a01a6861127c16f62200bd15015207e13832b1420cd3996be18d3954db6d11dd1560d559a4dc6ff29d29c5160430426094214150a286742404300000f01f83240d4420f01df6f643c16b4470a80f551621d71e7097e52350ca1ec00b1ee, 0xf83244744240d10a01a6860bd15015207e13832b1420cd3996be18d3954b968d6d11dd15601d0d57a21894ba2203a07fe7ff43d24349a17f52f70670945171e12911722f61c17f0007fe16e48b2200007e00ca18918900000f01f83244740d, 0x7e07e41dd1560790d54ba7fe16e48e17f00004301f83217f18919c0510ea17f00000f0061de51c50f1f018900004301f8326f96fc6ff7aa0ea1fe1de17f0000060a801f83211244704317f1980ca0a400b4b92427e71de52845a7ea043000006, 0x1df7f406e06d22487d23f5230f44741545091e306f1ed1fb3e63f04f217748d86285d2a32000eb1f806d0007945621f80006850eb0eb0000061f844d45145311c3610f40f40000060430a810a01f83211217f0bd15015207e32b14246118d395, 0x17f55016b7c143c6f606d16608050f1f02761df28d45c50200b1ec1ee00b0000066f643c7c116b55010a01a6868321123760bd15015207e13832b1420090cd3996be18d3956d11dd15601d0d57a259a4633a06f96fc6ff14d4dc72680e0175f0, 0x4c506e00000f0066f643c7c116b55016608050f27622f71e7098321df28d45c2350431ec4631ee06d1970c582d22306d0002052730d106d00050f5160220430000073760bd1500fe14200c39510a3880096cc37c01f00000600f01f8320a8043, 0x28d51645c06d04307703219750f22f71e7092351ec8110924380424390447cb6d071f88372188488572588672988804b43b29186000b0df28c20520c0d86c56d310a0be0ce1553a71d15191da25b88c06e14408c06f06e00078547606f00085b, 0x7c116b55016608050f27622f43843900b1121df28d45c51604304404209207719706e15606f20c0c504300022343886043e43904b43b1566cc84310a6d36cd0c02c42f96c088f3a26b96ce38406f00000f00643c7c116b5501660806f62761df, 0x43804b88370943b72129188488572588672988806d04368781881e8196df79768a02068368e37e06e5a01d172c1b732408c1856d286178e2654648711fd04300022f43886043e43904b43b1802c34ac01a1a510a0d306e00000600f06d6f643c]
private def sub_c_0_8 : List Nat := [0x7168a125606500003906542803900011200b01f0430510ea06d00000f0066f643c7c116b55000b16608050f0437e01f02bf68a83244d70968e46485a71e02842818105704300000f0066f643c7c116b55016608050f00b11227622f43971f71e, 0x4517261ec15f85a71e7100a20ec71445d1972dc55672b80672d03972e73b0658603057443ce0883f84240c40366bb2075a062909206500010021909200000670971e73c73d73e73f7417427437487494510a244d85a3fc42886a22875402e034, 0x8327e37e42a081144d7093b485a71e09205c0a86545a62cc0ce0007e30281814280570a800043d17000a09200000632e51b51e17000a06d00000600f11200b01f04306d7e07e37e419c1de1891f00166fc6ff7ea8c30565a550e0801fe44d709, 0x3ce24e0ce0006db53c0d10000066876df68a68e37e81e6830200ce2427e78038090161e884d4612760be1517c00310d80ce0000066876df68a68e37e81e68302081906d7ea0ce84f16e45b0be7c00da0d86c58cb10a2503260ce00000f0067ea, 0x50d1f52cc48d25718f0ea00000600f81e6830208200ce7e06f91991fa46716e32e7090d980780415771e1d322f65445b2cc0be2570d10340ce00000600f81e6830208328200ce1e70171d309215d46a70971e22f1875a55487aa32e0341570d1, 0x7e37e409205c0f40162bf06d44d70981185a71e18f0a85485a62cc04300000600f7e01e701715d70971e22f7de18782154818f8c74900f40000ea1e71d30170eb0000060f12762117ea51c0ea71e70980d0fc0ea0000062118047ea80727622f, 0x86722875441104b27a3de14716113601a3d43e010a2134ec06500000600f5a562e7ff06d00009270971e7e47e37e001618106518f0408c755606500000600f5155482cc06500000f00611200b01f04306579768a8320206c04cd68e0ce0eb7e0, 0x81704044716706500000f62e8525e662d8c70ce00000f7e570971e73c73d73e73f74174274374874944d85a4534510a240d7e444201f7e31597e01986878188196df79768a8320200924cd68e46a14806518706d22f44a5ae2c63fc42825b86a, 0x28930513600000f00640d44215918f8c745a5568525e76ff7fe66f13681e6830600341444238a809059560121213600006003408802e14400000f4472dc51613600044240d01f7e07e37e47e515970971e06516b43c0161810ce2cc51518f8c7, 0x8c75e914768381e44710414d00000f4420600341443677060be45b14700004344240d11200b01f13606d0ce7c113600000611200b04306544240d01f1f52cc1661591362615a621e44d43c7f92116318525e76ff52844781e68a683060090088, 0x21180780448d63118f15700000600f01f06514d5505a55487fe16e18f8c748e48d15468781e8196df79768a0206836c04cd68e0be37e7c00da0d86c58cb10a25032615500044710415400000600f73555044240d50a1f520b5a554821116e7ff, 0x8042110600900882893050fa00000f00668a68e6df02046714868737e81981840d18f8c748d56303415f4c90be7c018a0bf0da0d825b2238cb03152939e6865816f97060fa3625950fa0007fe16e48e0be7c00da0d86c58cb10a25032615f000, 0x11200b1361552cc73555006544240d01f15f18f8c72dc1618521441470dd16e0fa0005e984d7e25171610000066f42cc26163144d06009008828930515f00000611200b0431361552cc01f06514d73555044279768a0206c04cd0fa26163144d, 0xf84122368e73c73d73e73f74174274374874944d85a68381e4477162cc08875430502e3fc42820925625986753662952c14b5010691e51023f03f320016700085b3b106900044740d16e0690410410000dd70616c16e1470000430fa447, 0x6db5a71770001970cd28c84115620c8cc0ab4dc0ab00068381e14770971071472b72d72e73b4510a244d85a4472cc44240d11201f18f8c72dc5631611df85280480380603903568e2238410415286f90f516740e02e7443f83d925914b527161, 0x14b8601ec28948e08e08d59c0610000062cc44240d11201f21a5a617080485270971071472b72d72e73b44d85a45119706186040e28916720f0910c56866bb20510a89314b00000668e4510a271617702e7442564243d952706114b841061000, 0x50a17b09c86121609c00078549f0f50004470f55280ab00000600f11200b04306544240d01f13655073514d1552cc1570fa68381e4470ca19714770971071472b72d72e73b16121e63121a5925288045a66f96ff1747f81701df55c7340ab061, 0x11200b04306544240d01f06122f0f044a1700ab68781e8196df79768a8320206834cd68e4c937e09c2117ea0bf51273589d06100080780420b55250a66f1ec5640bf0001700be7c00bf0da0d82236c58cb03110a39e6863261b04b80824890f5, 0x7f95dc13600000601f40d4428a809c21125b0fa80986f0695bc33766a5bf7f90fa00000601f40d4428a809c1b831909050178f0697ff13c1d932406900068e01f09c5da1b85525011e217c4ac0fa0007945330f50008078040125da09c00000f, 0xf6f616b51645c18013600000601f40d4428a809c70686006514781e6df79768a0206834cd68e4671483d325b2110340f50fa8528030601367fe66f86f2154666010be31909014b0fa0006db66b14b0000068a844240d0695db2125bf7f8, 0x86119618514b00000600f06171e70911200b04343843904b43b2910fa7c18a844240d5505d933701f8525e766f5dc7e16f643c1665bf31959506509c1b845a0f070686081e6df68a02068379d68e13603409006014854251514b2cd79f147, 0x6cc85a07142807100082c07107100000600f11200b04306143871e70943904b43b2910fa6f68a801f43c5507c116644240d5d93375bf3195950f086043e7060658525e766f1474470ca1df6215160227f604414b27c2886cb86210a184271147, 0x43c6f60f05d91663375bf1b831945a59514781786f0710ca13681881e8196df79768a68306e68e0345a01481d13d30f506906100000f01f71e70931943886043e43904b43b02008e1df80259c55804402214b2882828621841a427112210a410, 0x1110004510a245044d36235d7a22606860fa00000600f16b44240d06906e7725121b118770971e07100044240d7fe7ff5db06e0006fc6ff78f06900000600f11200b04306544240d01f06143971e43804b70986043b7068a829109c0fa5507c1, 0xf95985a55125b88542c67ea2336e95423ce2dd0f900000600f70971e71071472b72d72e73b45144d85a4530270a27ff16d22f54806d2dd02e7443d90884240f91096660f90001000f90f900000616b40d0710fa1b12123191115bc50a8095fd, 0x81e6df79768a8326836c04cd68e1118a81140f944d7090fa71e59c1877ff43d16d59922f54806d18f8c773514782159d3381f106500070971e5e949014414700000600f68e14816b44240d11201f8a811444d7094510fa85a71e453882187027, 0x8543385b55676e92af0430611345363ce0650430001004850650001008140610007945f704300011200b01f04340d44206116b06502015e1de7097ff16d71e22f18706d15400b00000600f06116b1e711200b04306544240d01f0ca467687820, 0x8a922f69966f4427ca54355318c11e17044d85a4534510a27da2441ec7ea1be51557b46503514403922384117d1e682d84245f25f0430950968cb12a1c285d03500000600f17d71666f70971e1875a522f17045144d85a4530278825e259808e, 0xfe14232b76300910a1b537c18d6cb5df36304300000600f70971e18700b16f7a813e5a52c04510a245044d7da11203507e0fe14232b76300925f10a37c18d6cb6be36309662503500000600f44770971e18700b16f7a813e5a52c040d1e77d6, 0xcd39510a37c4394384b91561c86be8600980d509643e3fc0591eb20a42103500000600f1e744240d00b13e16f7a87d67da11244d70945185a71e0a24531874505a522f8a917011e69918c50a0356fc5127e30432447f715951518f0350007e3, 0x1561c86cb24624501d0d50431d905920a85a09941506c6252c02b900900082c0430430001150430430000433fc0a10a340304300004a04c3fd04300000f00640d00b13e16f7a81120357067e58a815e4665120710bd15007e0fe142763009187, 0xf704300079465104200000f4388603fc43904b4282281970230df0de0c509a15606c62504206f02300000600f00b13e8a816f7a80351491bf5951f770646644745c40d7da1120bd15015207e0fe14232b7630093990cd39510a37c18d68d4b9, 0x18301a28f04204a59104c0590680da06100900079462b06100082921c05900079565004c00085b4bc04a00020232904200000f43886043e43904b43b20919711242840e3fc2280a202320c042043410268282558861019735169577023000100, 0x2300000f00606959550222f05801500000600f44700b16f0351f745c44240d13e7a87d67da1127068a81494667261bf5957720097cb09c0586d021122f43943804b86020943b43e02385a8693f842407a86788b0153231a51858622874123e7, 0x2230e90316ad0701566c628c6bc38f68d6b93803846da04a00000600f03500970971e1f540d48945144d85a4530270a245088200b13e16f7a81126861ad1172751cb18e85c11913704a20d3e01b05912090423db0420006852bb04200028f083, 0x16f0351f745c40d13e7a81120234ba4b948909509604a8cb1ad1173622756931cb11985c0650000067cb6d000b24400970971e45144716f0351f745c13e7a80150230424b94ba04a06100001a06a7b810a11219721b1ea7167153a70c60cc0c0, 0x7df7ea21119706f69210a0a46cc09806100079571909800012a1c285d06f00045144d0950967c06d30da6fd15606c0000064ba4b948909509608d22f8cb5bc61d33835a0740680000060617cb6d000b2440094510a245070971e1f588244d447, 0x4ba48910a0de22f6be09604259500900000644700b16f0351f745c13e7a87cb2446d006128f4ba4b904a04a0000650617cb6d000b2440357d67da16f00970971e1f55587352cc44d85a4534514471f745c44240d13e7a86860680b10ac06c466, 0x13e16f7a819907e0794611f703500000600f00b13e16f7a87d640d0351f70095a55126f97067df70972671e22f8a917069950a48907e2441ec1be56300900000f00644700b16f0351f745c40d13e7a811200970945171e1f504a07e0fe142763, 0x3463f70f03606500000f00650f5a58c32cc70971e06100077777904a0007c777a03500000f00600b16f7da7d67a813e00903524404284f50f7e37e46fc6ff5f000900000613e16f7a819924484f1f01e41e715e0800177091a971e042000006, 0xbe2570340d16e918e06c00000650d03504a0f114e51043943804b2cd43b35670806800000600f1120097976c081e68303504a8328186877e07e37e409205c5100617fe16e7ff1db5f344d7094510fa0f485a71e5de45318785411c54806d295, 0x68316e7aa07e1d378e45b01a06a1ea7b806800015a2e61e707e0000061991fa16e7090d971e22f06800000906506806c06500000606c19906c00000600f03504a0eb50d81e68316e7aa32e8078041fa0d944d7094511d371e0a245b8822cc450, 0x35600105302442406800082968500100100000606500981e68303504a68a79782000b1124610eb06884f51c24515c22f78e43971e43803f04b70986003408c43b80c80d3242915bd1d904385a09010e04300000600903504a0eb46106506881e, 0x6bf22368d00e8620db0d338f38426419f6bc68b1761e051e81109c1f20531223f007e0001a822f70971e06500000600903504a8320650431e405c0682b222f70971e04300000603504a1e47e368a0170861e744d70945185a71e0a20a81816a0, 0xbe17610c68e5bf23e3190900da1d91d125218b00d00040900d07200d00000f0060436f600903504a43c7c155016b16608050f22f43886043e71e70980d43904b43b1127976c081e68302083268a6b781981868778e01a84b03f10a39308c184, 0x4101a412204300000f00600903504a83204355016b7c143c6f616608050f00d2760687e046400d00000600f0436f600903504a43c7c155016b16608050f81e68383268a6df82068700b22f06543971e43804b70986043b80d29107e08100d1d5, 0x600f00903504a7c155016b16600d40d4420f06f643c81e68379711222f06543971e43804b70986043b7068a843e2915d93375bf1b83191ee09004386114b1a518578e85d32403f13b1d950b1d107200043886043e43904b43b288282862, 0x6e45345009909a0000986f268d1af11985c0990001181ae85d0980000068a806e2123192b008100000600d44240d00981e68303504a55016b7c143c6f616607207e70971e0ce2cc5a618f8c781748d14407200000f0068a85952123195bf07e, 0x7f87f95dc0a400000f0060725a500d44240d1120097976c081e68303504a68744d7094510fa85a71e0a25954531871f52cc4500991057e373515715f14418f0a10a300040c1880a100044240d7976c003504a6877ff16d08144d4510fa85a0a2, 0x10a39308c1186bf22300e32485d38433a03188d68b5985c83a485c02404c1314242070c404c00009035007768d08308c03f0770007e78038095520c000000f00607200d44240d00903504a0a38a82155953190a407e8038095da0a300044240d, 0xd09a0a370971e22f17007740d4420c06877976c00fa07204c4ba4b90c53563385981871f548904c00001a06a1ea7b80c500000f03504a40d44270971e22f0c045144d85a4530270a24506877976c00fa09a81e6836b781981808301a84b03f, 0x1440404657e004000003504a80470971e22f17045144d85a4530270a245081e6838327e173504089d5e54ad51148c56612417e0cd00000f5521ec18f55359b6ff2cc18c5127357e45e60ca00000600f11200983203504a81e68344d4510a2450, 0x1704510a245044d81e68383207704c04080185218c62318f8c755204000011200900d09a0a370971e22f17007244240d03504a04086f8c77ca5e51be11e04000011200900d09a0a370971e22f17007244240d81e68303504a0ca8040cd18c59b, 0x44d7094510fa71e22f1700c00400695bd05804c5bf0770907e173546889d1595127e404000000640d44222f0c01705bf5dc0907e250a66f4683bc1591117e307700033835671801a33a04c00000903504a00d40d44211209a0a370971e22f0c0, 0x6df79768a02004a6836c000d40d44207209a0407067e58a846611121509c0a42110c50be15847958168e0773190901d925252914814c4830090000065bf8038095da07700000600f11200900d09a0a307244240d7976c081e68303504a832687, 0x2032448008f68613b84b0f53931620400200007955320400002772b200d80d40d44270645b16e1ec1bf4667725503372188115157e17e25dc00d00043c43d0f146670600d00000700c76368613801800b00000611200b00903568781882081e, 0x600f00984667a40d4427067e50a409c0771b831959507145a6f40be75d46627755022f43943804304b86003486143b43e00d1a529118519f85d0204478c01df8cd7a850451610b04458503301862127f4f800d00000984667a6878186df797, 0x4f604004000080d22f5952e82d653904000000f00600d0d227600984667a50f51c22f5507c143943804316604b8608615bf43b43e1a51b801218519f45a51e8716f411f17d01a03f05f00e10a1d028e0df37d0530d34241e08693f040e020000, 0x8602000000f00600d00984667a0d22760206f90807ea80c7e780380959504045a8174390436f40be4ba04b86117d78e43b01a03f05f18510a1d000e0df28e1e884237d0532446a66c94248182472450a240402000080a7f10400400007e7242, 0xf00600984667a09c04a50f0720a307751e0ca1b88038090c00be8170650eb06500000f00607204a50f09c07751e1b88038090c08170654660ca0000060f11e40a30007e17e25dc0720006fc04a04a00009440c70104a00000600d0202b2, 0x5bf43b43e1a501286251e87126411f03f00d00000f00601403c27600984667a6f90807ea80c0ca7e780380904045a8174394380430be4ba04b86086178e43b43e1a503f8622640ca00040f40c0940ed7d150f1076fe7cf12870e59580f80d0ca, 0x4610eb78e6f403409003f10e1840658623042880650001008291bd06500000600b67a5507c11ee1660905bf02000000600d43d6f60810fc00d00000f00600984667a00d01402006503c0d22760ca50f51c22f5507c143943804316604b860861, 0x1403c01b0d227600d84667a4610eb0fc0be09019984f51c1518096ff7ea80c03f48e59504050a43860186043e18426486204000000f00600900b01403c01b0d227600d85a67a16e1bf1ec8c559543943804b86043b43e3fc4282912280a2020, 0x1201b685c03c00000600f40d44206e59522f0c00f006907151246589d0bf73502000000900b67a01b00d02040d4427e50a409c0771b831909007145a00d00000600900b01b00d01403c0d20405507c10201661b85bf02000000f00606500900b, 0x2408c00223a3560ca0007fe16e7ff55706500000f0061e716b18701704522f8210615482b019c18f8c709083249004000000f00600d4510a245044d85a45370971e00900b84667a40d4420a407734309035006e5957720207e31811b523468d, 0x603c00d70971e44d00900b67a7e40400160ca5bf0a35940ec18f84d48d14404000000f0067e37e406500900b0167e04510a245044d85a45370971e84667a3433505950a322f8781811f051e4896f36878186b768a1238110a85ea68e42486e, 0x51e50f1a92c88118780174896b768a18f19e0830a859b03f68e35008c86e05100000f00600900b1d827622f0405507c16f616650f7f204000000600900b1d827622f0f114e05106c04000000d70971e00900b03c0400841e716b1d301703c000, 0xa300000600d70971e0407e403c4510a245044d85a00900b67a0a322f8780171e772619e0161f04898156b768a0830a818f03f68e59b08c35086e06c00000f00600d70971e0407e47e37e003c4510a245044d85a00900b67a16b43c6f6016080, 0x7e37e405106c0a31e71870170455a554806d8217ff43d19c32e18f8c783280449005c0900340835dd74463f84b03604500000f00606c05100d70971e0407e47e37e003c45100900b7cb84667a01606506159e0ee50f5106fc0921fe6d015b023, 0xa245044d85a45370971e00900b84667a0ce18701610506509808f03f0998b71df44759e2271f751606c00067a09808f03f0181171ad2751cb85c11958169305100000600f03c00d70971e71071472b72d72e73b44d85a45345100900b67a040, 0x44a0c01e759e08303f08c11885d3e088d85c0a37978323244681200ca0903e35184f00cd06c0006851680cd0008291410ca00000600f1e722f0c044a0f089d2c08a91de18c7da51563e18f7f70a300000600f0451907e47e344240d03c00d451, 0x56356650a0ca00000f00900b04540d4420c044a0f017006c00d70971e67a1e718711e5121be6fc6ff7ea5534655111ec1445520a300000604544240d03c00d4510a245044d85a45370971e00900b84667a7e07e37e415906c22f1e41810f0, 0x56306c00006c04544240d00d70971e44d00900b67a22f1700f00a30ca0cd18f8c755280414421106c00000b22f0c044a0f067a5e50cd09089d2117350bf0cd00022f0c044a0f011e1be0ca18f0cd89d2cc7355150bf0ca00000f5125117ea0cd, 0x7186e12676d004500067a03f08c01a10a00b7cb84638927b69f3686e12676d003c00000900d44d70945185a71e0a245388245003c04540d4420510f006c00d00000f00606c04544240d00d70971e00900b17044a0c00a35a51f52cc5a618f8c7, 0x45300d08301a03f10a08c11885d88d85c13103c07004539917d1d005f00e28e0df33a4ef84237d5986a66c91871f51057e373506c0bf4471141462115cc89a0cc3fc22325225484952b03c00078548206c00067a03f08c01a10a00b7cb69f368, 0xef8460a301867a03f00b6f23893993506c06c417d56d3801f45c16ae3a43615c32540ab0cd0000ab1980ab0001005340a300000667a68608c01a04539935017d5bc00e33a06c00000600f00984667a40d44244a00b0c059e4510a245044d85a, 0x84667a40d44244a0c059e03c06c08f03f0180a38660b10820ac10a6950cd6ba0d209d3575955bd33b69e0d389b39639a6877975c01ff0283fc2544cd4d04b81b002800000b84667a0af0be02083d7e00d300088082e3850d200000686610a08f, 0x1706e02800000617000d00900b84667a44d45185a0a24500280400177e07e37e41e719e01606551051e59e1f08078040a86b703c68608c01a04500e35033a5dd02800081868703f23a35603c00000f0064510a245044d85a45317000d00900b, 0x600d00900b7cb84604544d45185a0a24534500510cd24206e06c2853578668805bc33b0d300000f00600d00984659535d0953574ba0826860b18666950d20cd0000707184ef08200000601b08121504500000600d00900b02801b1c6212215, 0x1fe0166d015b59e0230280007eb7de50f6f90d500000600f02800900b88222f0d30402b270971071472b72d72e73b44d85a4534517e47e367a7ff43d24232e19c0650ec8048321870f405c54806d0900345dd74463f1b503686684b68605c000, 0x900b0285507c116b1666f643c67a05c40d44207e0ce2cc5a618f8c755648d14409200000f0065507c116b1666f643c50f08005c00000f00688200900b7cb84667a02822f0d30407e02b244d4510a245005c0610ee50f5a50cd0d56fc187092, 0x140fc00900000655016b7c11660407f140d4425d90400007c15508078040125dd04000000d00900b67a02855016b7c109222f8780f01054890170401f01c66b768a4510a245002444d36e6950a81f903c03d08c028000053024424024000006, 0x6a369b25d0257c27b66a27c376039a3776a16920ba38e45a3c23c50660b26a069a6ad0c33834c96810c901400001a10a11243874b00952501e4712782792c968e69a08c6930a700d00000600900b00d02871e70901b10c1c633715d040045215, 0x8720c268381e1df7dd4a802802204500000f5ae02800002980d1a70110500cb80c10609f7e77ea6ff6fc0131d30844380d003f68301481e2440140000060140140001000140140006db0140140004395bd7f11397b23026883796897be7b367a, 0x286d92450450001006852028343773a071869d3a771a6b30b20b20008558500b40b20000061d90920006832c181e8b47dd02846a0220530001a701102980d0500d015101a10a0cb80c1066ff6fc1d30ea04508c03f68c71544804500068d693, 0x6ff6fc04501e0090bb2fa05369839984268e0450001121a701102980d0500d015101408c69368d7cb0131d30840cb80c10600d01a06a7b810a6ff6fc43909f11b04b0450890537ba39938917d03109200e19b0b23a438e2217c06bc2c237d383, 0x457261121a701102980d0500d015101408c69368d01a06a7b810a09f7e70cb7ea1d37ba39938917d03100e19b38e6bc0538720ea45d0b70450000092fa0530001121a701102980d0500d015101408c68d7cb0131d30840cb80c10600d01a, 0x43910a0b720d6d81dd0b804b04343b8611850c30006db0b80b80008570b80b80000066340ba00001a7180b70b200000625d09200002980d1a70110500cb80c1066ff6fc0d009f0131d30847cb15100d04568381e8b424402802246746a2c1045, 0x2fa06682e88e6cc1ab37e68e04500010006606600082c0660660003c50661397b23026883796760e50b66776b93990660008550e60cd0000b26862c11124381dd0cd0b80b80007950cd0cd0006db4e60cd0006be6912c30c90000b26862c1438, 0x5170b800043986b1216a84844260b600024424582009200006672c06600000638106600002980d1a70110500cb80c1066ff0131d30844384390d009f11b7cb1120450e817209208974b2c10e06d02440280b20ba0740c30c90b86d80cd2213a8, 0x500cb80c1066ff6fc0d009f0131d30841720ba01a01410d10a0b708c00e6b71c81dd6b40b86c92c62c443e0b80001a701102980d0500d01720450cb80c1066ff6fc0131d308443909f11b6861830188662c30b68320ba0b81950ba0008b4244, 0x4502980d1a70110500cb80c1066ff6fc0131d30844390d009f0b815101a01486508c0ba0c30ba00001a84667a0b20b769d28a00e6b317d1c86b40c33991ab8426a40c30008500e20c30008b424402846a0220ba00004567a02980d1a7011, 0x928460ea8cd0be1e80ba0001a701102980d05009f04567a0131d30840d48867298880660920cb80c1066ff6fc4390d01df8b40ba0e845c1510221c301a01402810d2cf06b06b00008c01a10a67a71800e6b36b71dd6f58b42446c946a06b06b, 0x6b71e968a0ba0b81510a601a01484b0e386508c3930280ef0c32230222f72df2f60cd84946a5403871625420110007978198186874390280222f74b801e3094d01b00cd00006b8201a701102980d05009f04567a0131d30840d4886729888066, 0x5000000646304500024224402802900000f0068a502800000600f5a50140008097e780384d2420d001170971e0cb16008522f0130000131a701102980d1d30500840cb09f0d04394380d47ea80c88610672988804567a06609206b687818820, 0x68608f6f268d6c06e024b04505000087822f7e47e31811591e701601002900000651e01600001170971e45144d2427e70d00130161e718701422f8780c04f60177ea45285602979705068608f6f268d6c06e024b04501300001a0a010a0451fc, 0x1fc10a0ad01a6866e02046930ac24b58145f4e92c105000000f2b302900001101309f0d001718904202400070971e22f45144d68a02905085636f00901717083285a1e71720a806802468e6950bc01700044d45385a36e050050000797050, 0x6930c20850001d621f08500067a84606b08400000659e06b0000064b90680000132c10666860b90680c506600000626b0680000113a970971e87822f01309f7e47e30d044d08f1d621f06648a8800686e48660660000062220680000066f1066, 0x71e22f0d001309f0172c002402805018744c0164ae17402400000f51605000001145102485644d45270971e01309f0d00172c087822f7e47e316f7d61f71e718702969966f7f801680715944c05004517206606808411208502400008508c68d, 0x840850922c187209003468d53d08c09d0b503f6266010183300840000064ba09200011208f0840b90840000060ec02400001309f7e47e30d001170971e22f8780246fc6ff0807ea5e71740104ae2c080018706601000000f63e066000011709, 0x85006406400085003803800003706342606300085506306300085503703700067a0340608cd7455857460850000130101b47ea1d40113a909f08070971e0141871744ae00a7e31df7e40240561ec55680655880e0610d05392dc7f97f845144d, 0x7e47e30561ec5568066fc71071472b72d72e73b44d1d40845ef0850631120380348cd3ce7450a60a809208903800045287209006060c5ca7462103e50a800000f6460a600075268608c71568d0360c60620380640a664b0380008500c80a6000, 0x71472b72d72e73b44d03406053d3ce7457460a684608558583a1dd09d39c62615636406000009087211268d0a808c33803f6018b70a60000060ee0840000114518563a970971e01309f0100610d01b47ea5390800141871744ae00a2dc1df024, 0x55680655880e5e70610d053906306067a75211268608c05571568d4260620640850600008503bf0850000380114518564533a901309f0101b40807ea70971e0141871744ae00a7e31df7e40240561ec55680655880e0610d05392dc7f97f8710, 0x45144d3a985603806048d45d06206408c2340a66e409d8800380002c108c23403f6e40f28b765a0a60000ef0c308f68606400074b0b553d06200003801145185670971e0100841b46fc01309f7e47e30807ea0141871744ae00a1df0240561ec, 0x985a0a206014403967a2fa74b02e7443f84240c40368656bb00a0000091d445d06074b0627440600000092c106408c23403f8b70b11066952850d260109d0600000101b47ea01170971e01418701309f0801744ae7e47e30561ec0610240d0, 0x5dd81e09068302400000900a7ff16e7fe01170971e5f32e622f1911f574b06502e47a08801000001301170971e71071472b72d72e73b45144d7cb09f0d07e37e40100141b40240611870807ea0561747f85391ec4ae55600a8061df55880e038, 0x7aa7ff16e7fe70971e71071472b72d72e73b02467a0900365f32e616a22f1911f52cc06503803402e7443f842405a0c429a86501a02400000621e0380000091d87e37e45dd1b508b0a503600000900a32e80480701144d0890101d87e37e419c, 0x100240100000240114510a244d85a00900a7aa7ff16e7fe70971e5f32e616a22f68a83219176c1f506503869584268e03005e42802400000905a02c42403800002400a43d1d819c0f483203600001144d85a4534510a200900a32e804807, 0x32e8048077aa43d7ff16e7fe01370971e71071472b72d72e73b8825f32e616a22f81e68a1c71601916837e17e21f55e10650900ea02402f03674b47a7451e17466eb6ea0390002340ef03600002f05d42702f0000f25fc426024000036010010, 0x7e343d7ff16e7fe81306074f0600000060cf06000001170971e03918745101085644d45200a32e7aa7ff16e7fe1d319148687881881e81979716d6836c005610a01a68658151d24b05d0001fc6bf45887305600001145101085644d4523a900a, 0x1000a32e8048077ff7fe45144d11208905d7e37e45dd12506081881e8197970616836c010a0903436bf06287329a3565817a108306409f51d87806400000659309f0008501080640001006c106200001a11281881e32115868334688e061000, 0x32e80480743d01371071472b72d72e73b88203605d0ef10a7e006008c01a68781879768a6f23566c06ba0d639319269e4480a60a812d18f82149055a0460737451e17466eb6ea0460000065a40a80007fe22f87851d0a600001170971e039187, 0x8f1fc6860e84580600a00a000001170971e03918745101085644d45200a32e8048077ff16e7fe7cb0640460ad08f0a568608b0731d31914868780a016d2201fc0640007e37e45dd12528507300084601170971e0391871e744d0104523a900a, 0xb10000065bf0a000000f62e05d00001170971e03918745101085644d45200a7aa7ff16e22f87816d0a005d06081881e8197976836c005610a01a6865810a624b05600000a7ff01170971e22f87816d06403918745101085644d4527aa16e0ad, 0xf0d10b800081e6831c745144d29a0540b102a5dd09f0900830680540006867976c081e68381832170f71a0b10006866f281e6838187976c058168737c85610a32170f3ef39319269e44838e06808389e0540a00853430b105400000f658, 0x1120ad0730a585929500a00001170971e00a03918705619106081e68345181844d01045245068736568a7978198207ff7e305d7e40130a80648564533a932e8048077aa43d0466c005401a03f10a08c6bf68d32438f0b86bc6112dd33e65f013, 0x15014239515638a7a24e77fe16e06548e02b0350001000130130006db4b101300000a0100141917fe16e7ff7e05f30790110000100350100000100100001007790100007cb01144d70945171e00a7ff32e8078040103a9039187056191060013, 0x7636861386be01f0531520bd15014239515638a7a24e732b18d6cb0dc1dd3760110130974710350d01b40840394e94c97d60110006fc74b0f202b53d3a980c5de0896a843303900000b11201f0534711870970fe10a0107636861386be1520bd, 0x6861386be1520bd15014239515638a7a24e732b18d6cb0dc4e94c97d604600001100a00b1120fe10a0107636861386be01f0531520bd15014239515638a7a24e739968d6ff7fe0cb0450d07e36e002507943918103900000a00b1120fe10a010]
private def sub_c_0_9 : List Nat := [0x39515638a7a24e739968d47103518702b6ff0cb0457e31816e002b00000a0350d000b11201f05347118709701101032b0fe10a18d7636861386cb0dc1520bd39968d3bc7260466e402b5ef89d6e002b00003500b11201f0530970fe10a010763, 0x6cb0dc39968d3760a60280350d016f7d60794911f77260cb04f50a7f848f6e45ef45f89404644d3a94520543fb25102b0000065230540006fc80c8b404600000f0068a903500001100a00b1120fe10a0107636861386be01f0531520bd150142, 0x44746e01170606912b45136145301100079401101100085747201100000a0bd15200b01039911276368d01f02105301102b43901e2c700a00003902b01100a00b1120fe10a0107636861386be01f0531520bd15014239515638a7a24e732b18d, 0x18d6cb0dc8c06e444240d39968d02177504a4472121bf0720a419a46a16f03500000b1121520bd39968d01076313c1033dd02b00000b1120fe10a0107636861386be01f0531520bd15014239515638a7a24e732b18d6cb0dc39968d0217750aa, 0x4600000b11201032b0fe10a18d01f0537636861386cb0dc44744240d11e48c45f7f816f46a04600000b11201f0531520bd39968d02101076343901e2c703900001032b00b1120fe01f05310a7636861386be1520bd15014239515638a7a24e7, 0x1110300b1121520bd39968d02101f05377502b6113da3a903506e10604689401100000b1120fe10a0107636861386be01f0531520bd15014239515638a7a24e739968d0390a622f32b18d6cb0dc00a44740d0926e404672648b6ff46919a16f, 0x40d2123190a407701100000a0bd15015200b01039911232b76368d0fe01f68602110a14205313818d3957751dd15601102b03544d45185645333e35c09f0a404601301000000659604600006e10602b00001101076304602501100001076300a, 0x85a4534516878197970fa6c01120ad08f2346bf6866ac36106000070971e05445144d00a01409f0561c704c00909a08b0ad0a504c00000a44701044201406d10413e05600000a44240d0132cc82106d5dc7350540000a404601300001000a442, 0x4100068781837c06d00020527335806500001170971e04c1f544d00a44240d00906408974b5d902e47a0880640000107cb0110606d04510a245044d85a45370971e04c1f505400a40d84628535735d08268607486633b1c95fd80906400044d, 0x1008ac09a00068601808f1e66a00900744658ca02d0970003583452230820007948c907900001845185645344d08f07335e35c2057a217d1c834937e1c96b533e3388ca69a10a07300085019d07300001000a44240d7fe7ff13e16d7ca0411df, 0x36607937e69433e1c908209735335122309a71636b09d6b545f0b96be6cb38e28b6ba07300001000a40d4427f97f820b1bc45185644d4520aa08f10a02d09f4652580a80b80921b00ae5d00b90007954b60b80008550c10a80000065be09f000, 0x373b74261cd19458e0370006be6cb38e28b6ba0ba0000065a60b900016f1747f804f09700068601870971e1870411f50107cb6d000a44745185645344d45245008f44240d0ab1981747f87f90a41bc52820b5546f96fc6ff1df5e7073156065, 0x562cc00a44273561d0656860181f51877cb6d045185645308f40d1c903735317d36935c7160741560790908ca15702d03700044d45245006573501870971e1f518745185645308f22336a36b17d1c834909a37e0796b50ba10a02d5ff48d2b1, 0x70971e05618700a44707316f1f70377267df50203700070971e0102440562cc16f7da1871f57d65587350970b92dc8c718f00a44261d1f76860184473a944d04f7e203708933845c48d7168cd03454903700001070971e8c718f44d452450, 0x107cb00a44274b47a02d24101a35725a6860131c87c03583ff03700006d68608f00a44d70945145271e8564504530560372cc0ef68d20d10a01306537c6be6cb35928b2293696d801300044d45245070971e00a0562cc03737c0650a4046037, 0x1301a71833a03700082e35833969007900001144d06445245070971e04c2cc1f518705445101000a44240d5d97e373503715704f08209020f7160133577c003700001000a40d1c95fd80904f00073501170971e05444d06445245006504c2cc, 0x6507937c04c00001a45144d35733a71804c00001000a44240d0a407703700001170971e45144d0107cb05404c1f506445285645045306503784628535e35704f15607937e0136ad71835901300001144d06445245070971e054451037338079, 0x35a34769e06400068611245144d08933800971688045285645045306507933e37c04f35e35c7a21c81dd8ca6d833a05400015669437e04f00000a44240d01001170971e01322f0c044d7cb8462851c903735704c68686601888033b45336e450, 0x2386da3a100800068610a09f7c037c15601144d45336e85a70971e0132c004c00a44240d22f44a0086d324b3a507352089465e09289d02d00800037c0aa01170971e0132c004c11200a44240d01022f0c044a3fb65f1b00731dc0b8254073000, 0x16f0b800088f3a107907900038e3a06ce0790003a52386da3a10730006867a200a44240d01001170971e01322f0c004c0541c911245144d71635688009035a20e45336e35145017d08236b35c7c022315637c34c77c8ca1933940083596d83a5, 0x44d00809d6867a244240d01022f0c004c0541c911244a4510a236f0650823a925a45337c17d1c839534909a23e2230ba6b536a10a20d0736d30960af0796c00ae0b872648c0c150a1cf5ff3b72b10080008574a60c10004a548b1cc6ff506050, 0x2c000a44240d22f44a73502989d02900004c00a44240d01001170971e01322f0c044d0541c900834335771600800000a44240d01001170971e01322f0c004c0541c968644d7a206445336e4500820087c000800001170971e01306d2c000a447, 0xab7da0295dc06466f07307945336f34745069289b10a07900045144d85a36e35e85645015636634f20517d35f3836c510a69220d89420e42766e48407900068381e71600a44240d44a01009261a48b2c108e76d07300044240d18c626064000, 0x24b83d0b002500085a0aa40d4425dc66f07268641366e20e36636534c1562233603a82b154a1ca10305253608e00010005205200068d69338f08200000803700a0a468604c44240d01170971e01322f44a45144d01034309568371675281e2c0, 0x100ab7da06403768604c0c075202507308d08e0682c10730000064bd08e00004c1126860797a208201144d00803734745336e45085a00a70971e01322f2c00a444240d44a0100ab7da02906418c44707245102589442748466e08e08d096206, 0x44d0ab02918c5dc50a66f07309009a46851518f8c755256348a8521870257dd7ca69e68c46508d6e485a06f45302500000a44240d44a0107ea1590bf7e318708d09a00000f51208d00000800a40d44201170971e0130295dc66f22f2c00a444a, 0xa403707902568781881e1e979768a06035629a06106d6f26836c00aa45285602a10a7c068d09024b45009f34506f0ac8943fb1b01dc1634b525400800008e0680b506f0006860797a200803700a0a444240d07201001170971e01322f0c044a, 0x71602500003106234671506200000a44240d18c0100c00720a45dc50a66f09a46851518f8c75528527ca4650b20b506100000804c01145101081e0606831c703706234302500004c11200a44240d01001170971e01322f0c044a45144d686008, 0x1a10a45144d35703135969d71a08c00e6b31c86b436823e45035f0130000601c701100001000a44240d01144d70945171e01322f0c004c00801a0251c903733833a71800800001170971e01302502900804c22f45144d01020f061062343357, 0x44d45245001010111a8581cf4a34a11ec07300004c00a44701040d0618ab2546ff1985280610000064c30610000064c004c0000a604105618702500001a01310a71671802503f26701300001a0a97c406a7b87167187ba7c54ef0317c6025000, 0x77507935725a7c01c83583ff06500000800a8a80107cb0116d001377544d45245006545185645368608f08370971e71607482e36a36b35817d1c87c069038a3993950950d268d68c6920250613800736c04483a16ce07900000a8a8451856453, 0x45345007909535735d07469335a11969285c10a88d1af1cb6c409f2751c10110007854a409f00044d85a45300908f4518467a22fa36136235a6c06936c469e10a0bb3b56c339738c6b907900000a0088a80107cb0116d001368644d452450065, 0x40d09535d6c069311988c85c1af1cb44a0c01706e90ab5b51b02330133ce3618606c43fc10a0bb25568c6c31561c838c39f2230130000060130130007854c101300000a0088a870971e88245144d0107cb0116d001368608311708f06585a0a2, 0x29f07d09f0001007a60790007a220e39e3ff06500068608f00a0088a845144d00985a4530138467a22fa3613626c46c069310a0bb68c3b56c339738c6b901300000a0088a84510a245044d85a45306000968608f12c08301170971e882010442, 0x3ce74b59744f0340ac0340000064a00ac00068688000a8a845185645344d4523a908f08370971e01044240d15833e3830256b509210133311a0c02a25ca25b3ce61174b01465f2c00a90001568466863a538029f6d36b53320a600008f6c0079, 0x3ef7a284608f03410a6c46c50a609f03400068624b69e0a938f09f00015668600a7753ef7c07a28468a845185645344d4523a908f08370971e01044240d89322384168b39e88009f24b88f0a60a96946c510111a02a44a0c02a20925ca25b0b5, 0xa8a845185645308f44d01044240d0ef68d69320d0036983891010d275244a0c05b409206f0b51747f848c0a600000a0088a845101385645344d45245077568608f0107cb7a27c036015606569e03408209f0000107cb68600a7757c0156065, 0x8800736946b538307300000868600a8a845108301377509f44d0950a685645335e1564524503800730a935f6c507300068600a8a84510837750a685645370971e44d0106f238f5b43890256ae7160921010890b50ac44f3e31f50241050ac000, 0x11a44a0c02a20920895ca25b3ce74b0b059744f55248a06306300040c0b00b000080826d5970b00001566866941580250a920e06138c39e2230ae0008806b53830a900000a0088a844d45101385645309f35e09568608f10a0ac6ba44839a192, 0x8f4510836c06c456d35f06106100000868600a8a845108301377509f44d0950a685645335e15608f70971e0636c03806ae0ae06300000868600a8a845108301377509f44d0950a685645335e4523a908f70971e01044240d07369288f0ae101, 0x44839a3b73aa4a127519218f1f65e54ad3ca56c0fb06100068686610a00800a77569501867a8a845108344d0950a685645335e08f70971e69403c02506170f38939a2231923866b506100067a68603c86610a01815600a0088a844d452450775, 0x7300068c10a75269e08f01869538527322339339570f6a76c038006300000868600a8a845108301377509f44d0950a685645335e1564524503a908f11701170971e88201044240d06367a86601810a06138010111a6c00c085870f3891cf1cc, 0x5203fb7331b022c07d0000aa2753ca06112913a06100068520214306100000a0088a845144d68608308f01385677545309f09535e1560a606169e75268c06307338029f07d1a26ae28b20e19239501300010a6c06cb70f3891923932736ca385, 0x6110ff3ce3db17513b3d713a12908500001301a10a68c08c69303600200a0088a870971e88245144d01044240d09535d3a34506ad6940a236f11635f0aa3a94533af3aa33e1cd1cf1ac44a0c05c91780611c007d20825e24d09f0000aa4263f6, 0x5203fb7331b01dc0850008720aa24d1f31450b000000a44240d0100130020088a844d4524501163aa1ac0c044a4518564531cf86d3af1791cd09f03135f3a90aa09601a10a03668c70971e88269433e5c925c17806107d19448425e427414085, 0x8c0107cb0366930850092fa6946bc0a708500000a0088a845101309f03109601a10a68c08c69368d03600270971e88244d0107cb44240d0aa3a945285645045311635f3af3aa1cd1cf1ac0c00850a71e668e87233e5c91780610b025e4263f6, 0x7f87f95540110003aa3af85617806107d0b025e06100000a0088a844d84609508c0130114510107cb44240d00985a0a20604534506d002711809835d3e044a0c01705b51b00960230c30af02300000609609600085b4c209600001301a10a68c, 0x71671569a0a938339a6b42233a806100001300201a10a01100a0088a870971e88245144d01044240d68c08c08511267a8460950233a945285645045311635e3aa1566ad6941cd1cf1ac35f44a0c020537d6c96bf1dd39200e86e3a00615d1174, 0x6120d07d4538560090231122fa69369468e0a701100006145144d36e07d45007d00007d20500201a10a20d08537d1126bf08207d00000201a10a67a84635e1566ad35f20537d6c96bf39238e6a608500035f3606ad07d00001a10a08c23403f, 0x69027b6de38439b82e07d0006d208c6ab6ac35f07000001301a10a00a0088a845185602308c69236136203107002300000901301a0bb10a00a0088a820d0231122fa68d6933620fa6c66ca20c28b02300001301a10a00a0088a84510107cb011, 0x33420d24b0a610a7a23ef0826be7525810230007cb28506234335e7153463526ad84133601300000a0088a845144d01301102345336e4503366d208c07007d35f03128a0856956981120110006d208c01a6de38439b82e0850006d208c01a7c0, 0xa0088a845144d36e45001001101333408385a02308c7cb28544240d7c036034515622384106535109088017d6a010111a0c02a206f0622590650000064be0620000107cb00a0088a844d01128511245168d6933484500a236f453013686083, 0x2568c75210a34335088e7a277f3466be00800034789b69210a02500002301100a0088a870971e45144d01040d85a36e45001308333406534309535e68384115681e3533450251e620504c09210111a1792c12a24a32547260ab48c7f8013000, 0x89b6ba68c69e1920137a207302305301839356d01300008c03f29f38a17d68e1f43806cc02300008c69e08f6ba00920e77f0186cb2fa6cc3800110130007952260110000107cb00a0088a844d45101128511202308c01345385636f0092fa450, 0x44d45345085635000901368d1120ad08f0a56860bb02569504f86e1dd6c96c737d0130006956bc04d15604f3926c704f0003543556a502500085600908c08f01310a0bb68c6922346b92fa38c69a20569039437e6cd01300008c03f08f856, 0xca43943818306574b8468660a30183890b66c004b86056d3f83fc25406500000945a87206500004f01a68608f1930ef68d69369e7b739938958117d7a277c6be6cb2296cc3a01a604f00010a08b20d00945a6860918726a504f000006772025, 0x4a7e508d07102b86600585602489d4390b61830e457a57985203000000586030503043842414089d05a0050003fc42822804b02c43900589d05e00500003f08f00a8a80100810d70a400840d44202504a7e508d07102b09c6f216c0dd7260e4, 0xa44240d0138a804a7e508109c1b807102504f08c03f06503010a08b68c69200945a4660a801300008f00800a8a840d44201008102504a7e508d07102b1b809c6ba09145a03074b08943842389d47a03000008f00800a8a840d442010081025, 0x56456386f05e00000a4420088a802b01008140d04a7e508d02505a01a68608f07143943874b8660056a80b60241830e457a57985205b00005b86589d43905a00000945a4660be8461120c568624b7a221f4e768c6c410a0300000080107cb, 0x7d64381f50155588a847a45145385602e08807000000800a44240d6fc6ff70644d70945145308971e85605b1f574b5e702e47a08806500000f59805b00000801000a44240d0134518a804a7e508109c1b802b07108d03005b22f1f50e405e013, 0x67a00800a44240d0650700718a844d70908971e18705b0567ff16d22f06500068381e67a00801000a7e519844d70913e08971e05b18707000068381e67a01000a04106507019816f1f706500068381e04100a44767a00801008d52874b16f7da, 0x2110720a403067a68311281e4470dd24416f01543943860b03b51503000000801000a44240d01367a68311281e4470650090708a804a7e508109c0d70dd08d4660712110720a424416f01543943860b03b51501300044d45045207000068381e, 0x89d4390b618301300000a8a80087e50710104420e457a7e97f709500068601808f69537c56d6ca09100008974b42343847a89d08500045145336f07d00000903045145385603b00000900801000a44240d8a804a7e508109c1b80d708d466071, 0xa44240d8a808102509600068601000a4420858666a80f202489d4394300b61b818309508a00001000a44240d7ff08116d70922f71e03b00000801000a44240d01303b07d8a804a7e50811b802b02508d05a01a68608586609108a340024095, 0x73e02444a73f86609c74174b47a12c1177423da74309f86b7480a43fa3db7491b03d67553fb0490490008558500490490006e611504904900004e42604907c4297561103f13f01a104900000f5910a40002022b609f0000065bd09c000008010, 0x34144a0c088e68e07c06908d7e411d3aa1b37e310507c00035286933408311711a0628581791cc4a12751bb07c00000800a44240d09605b7097ff16d71e22f04e00068601386900800a44240d08a09644d70973c45113245271e73d36f22f89d, 0x1591e702829a11d1b33aa07c00000a44240d01022f0c044a2c002902818c7da09751506618f7f702800001000a44240d04907c8a804a7e508108d04900004904e68608f01386900801000a44240d44d70945108971e08b67a09188222f090351, 0xa44240d68608f04903044d70945171e22f44a0c009c08309206821f09075204900000a44240d04903070971e22f44a44d68608f01386900801006907c89d7e302046609021f75209c00000800a44240d22f44a02506901008d7e07e37e4181, 0x367b87ba35268d69322336a3843a838969803133611622168e37d32f3d933e2c205b6612cc03100004900a8a845144d20f44240d01022f0c001386968371581e3528413361161e63af3aa1791274657e07e389d1810281e709c000013869010, 0x8a03a435213a0a47ea03100079546c0a400085006a06a0003c544606a6ad3a306a0006e606a06a0000b30b46ac06a00001386900a8a844d45245136f44240d01022f0c004920f06809c03f02642648442761108c35117d00e13201a10a06a008, 0x10a01386900800a4428a844d45145203108b05b89d02f02d03603100000a8a845136f04944d20f01386945213244240d01022f0c001a10a0aa06809c35103f17d08c02600e4264844276113db13b0311128461d005f28e37d37e1166bf6a606a, 0xef43b09504318586102800004901a00a02071e7098a803006a02000004901a01386900801000a44240d03102506a03044d45113220f0207e07e37e489d1811591e729502885902000000800a40d44202506908b05a45108d7e506a00004901a, 0x7260280b97f80280000947d302800001303b02002844d07085a02000002822f03b00801000a44240d8a804a7e51b80e408d07105e1f502800003b02001301000a44240d71e7098a804a7e51b803009608d06a08501a0a509108a0ad02c03885a, 0x8a80701161ac3aa03000009020f1e633435384102c00000a00802b8a870971e2cc1f518701044240d0c01057350281ec18f02c0b966f17455402800000607602c00000a00802b8a870971e1f51871057357e344240d0100c02cc56305e0a18c7, 0x802002b8a870971e88201344d85a0700aa4518561320101871f502810102c0300016860831171ad08f0032751cc8581353aa03104935114507525e42686b3da04a48d06880902c0000f203674b04a0001e68413530490001b91ba841031000, 0x23a04900000a00802b8a870971e44240d05601481e7ff16d68310103003c00168603100007d07002c00001301000a8a80810370d702000000800a44240d01302002b8a844d70985a71e02c05601481e7ff16d68310103003c00168601300000a, 0x38669438a39f7c00750001561c804a09b04a0000011e68413951561c804a09b07100037c3a66861561c86cd01d10a04a3ef07104a0001000710710006c551a1d783437375b6bb2e07b57886ba6c43900710007950e704a000686687818356, 0x3602d74b47a01a7457461171ad27502400000a00802b0310281010300718a845100133070971e18704904168600308f08307001039904a39522368b0757a96b539e1920117c003668c07638a0ae5cc07821f06f7f909704a00033e341091076, 0x38c6ae04800010003603600013d04803600000a00802b8a845103102810103000133070971e1870490411df0831f507013245201007104a68e6a00768465cc0787da7d606b55802402f0008a870971e71071472b72d72e73b88245185602f024, 0x1870281010300010490411df0107cb6d068608f4510831f507013245233002f71607482e3a804839904a19269269a39e0767c05cc07806b7da7d602455802f00068608f3933956ce1561c83a21f46c004a0000016860080106a71f968b690036, 0x300113951561c838d01d7c001100000a00802b8a870971e0311870281010300010490411df68608f4510831f507013245201022384168b3990751c86b53660111920766925cc07839e7da7d67c055806b02401100000a00802b8a870971e031, 0x68608300301120527304802403602f1566ae06338c01100020508f0080100368936941530a902f00027300168684168b0756b520e38569202400000a00802b8a845103102810103000108368602f0180116a004882e01100000a00802b031028, 0x8f0107cb68a6d001300800a44240d02415338069e6cb6c039a38c24b6ba70f7a267a0ac02503733802f00068608f71607407f39919215302400020500102468689338d08f0031536ae69e38c00300000801000a02b8a8451031028101030001, 0x10209d12e4600340008292b806300000f59c04a00000f64f03600001300800a44240d0250373373390700310006d208f00327320501300800a44240d89338d02f69868d0ef6930d238524b69e0827a20ac02503733802f00020538d15689310a, 0xc071e08306f2c002904a09705900001300800a44240d02503733805900000a1014428a870971e40d01102918c07011a8581cf3aa2c045111712c03b4520aa0130081560343803336c003604a39b05209f0637da7d60975d84273fb3dd662059, 0x107cb68a6d001103b00800a40d08f6d202f84168b39968d0240318a810111a7094518582a271e0832c003404d20c4d71c807933305924b04a4480921737d66ba08906305b0240008501c406300003b00801000a44240d0598a8101333709451, 0x1103b0aa00801000a44240d8a810111a70945107085871e1cf2c00293aa18c33304a7da7d662603436b36a12e85271809d0591130360525f866f86f5e905900079405905900085747305900000f62503400004d0a711269302f000003273205, 0x6d268a01103b00800a44240d39522368b0318a870945107071e12c3662c002903604a0527da7d65f803466f86f8525e902400002f1563958416a439905900068a01103b0107cb27300302468608c02f156059031063024000698695112063000, 0x6cd39403600001d17d01103b00801000a44240d22384168b03139f1f93868a87c01017094513a30c071e6ab08c08f6d20246c008302306b02a05b89d02d03400082968520214f0240000241561c801d7c038d39f22301d0000107cb02405908c, 0x5200001d0107cb03403622305203400017d20c82e03d39c08c7c005205200017d39f6907c01f93a36ab08c38008f6c003600001d17d20c0107cb03403682e03d39c08c7c005203400010089505200020c39f6907c03863a339c6ab08c0d268c, 0x4508a80d705900003415601d17d01103b01300a27382e03d36908c03708f6d28a84510700833660528187976f223a3936c011a6ba24b2a210a04c89304c00000869002a04c5cc25404c00000a0130378a870971e22f03b0082c002904a0647da, 0x5d51b002d00070971e03b00800a44210a02a23405b89d02d02d00017d84a6ce04c00003415601d17d01103b45201304c05903704833305268706404800017d81839384b68635629a6f23a784a6ce06400000a8a845100104808304800000a36b, 0xa44240d01d17d03415604822384168b0591f903110111a3330c02a20521f13a702d03f6de08c01d00017d22368b1f90521f13a700a03b0318a845185679781968768612c08308f6f26c068d24b09204c02d0b119269e4480622542595d45bb, 0x8574bf06100086d4263fa19448425e1783e74140b03ca2b42753ed0fd04c0000310107cb68a02f0526ad32f22104800068e69402f03400001a10a08c06168c03100000a0318a877507001a33610a3846b438600e69a08c02d00001103b452010, 0x45107033602617d6b436a0480260000107cb00a8a807033677503103401a10a20d1163aa1cf4511cd3af70971e88285644240d0300c013203b05900e86e0481e687204c02606106825906208e02600001a03f0b708c00e062000006061061000, 0x44770907071e07c2c018789d0507e316f01501500001d01103b45201300801000a44240d02d0260690250370d71c705970945107044771e36a22f2c005805016f04807c1871f75020260001c817d7186b433837e67a6c739204800000a8a8775, 0xe36933d86e13009e71642c87220b46802900022327317d1c839504800001101d01501a03b00800a44240d0250d702a45133a04871836902a00001300a0370528a832f07004c00081884b39302d00003b01300801000a44277506d0690370d7, 0x44d02c01101100045200a01101d02627322301502d04c02a0298a845001100002604801101d0152730107cb00a02a33611632f0313af3aa03417902902900000a02a8a81c701170971e02903b0082c004a0977d644240d01001d0300c0451015, 0x50204510110a245044d85a45370971e88200a44240d7ff16d03b0511120990560411870150000204510110a245044d85a45300970971e01300801000a44240d06e06902b02503706a22f0890c006c0a508f00508d7e31b5181005000020, 0x100c000502045144d85a4530270a245000906501300808b08908701a8460910a56860830bc0ad33b0a301808e01d88e0ef3306f40cc0c60be1190af88c6871b05b80260292540260007955b60290007945b702600000601d01d0007854c401d, 0x502044d01185a4530090654510a270971e01300801000a44240d22f0c017002605b18789d1f52cc7e373503809a0ca72605e18f5150296876b729a02d01a03f5c886508c11800e3e012f25c3d00080001ef22b02900001117000a44240d, 0x6588200a01402805109874b03f02e7441171ad0883f84243ce86a07a4150f301400000502070971e71071472b72d72e73b4510110a245044d85a45300906588200a00801402805109874b03f02e7441171ad0883f84243ce86a07a4150f3008, 0x1a8460a56860830910ad0180bc0ef33002311905207388c8321b001d00500001102070971e01422f17000a44240d0100c00150080131871f52cc59b18f8c756302600001500502070971e71071472b72d72e73b4510110a245044d85a453009, 0x1d00000505c01500000803a01400000a00801016601300000800a0101050110000055500100000057c100a00000516b00800000a40d44201001302044d70945101171e00985a0a206545345002700501500801422f0c01705b502604e08b089, 0x1b40290008002c06e00230276fc0280000260450270000100660230000110130140150207e002301701602701700000802601000a12602700001d0160160000260170170000056f602600001d02302300000608602300001d08002000000543c, 0x1102802e8780290376fc02800001005d0370000050f002e0000110170073760bd15000b00c71639911276380068d0fe01f68610a1420531383956be15638a7a24e702802902a6fc02d02373402800001000a5f002d00002608402a000026, 0xd50280000110282cc03803a8780170073760bd15000b00c71639911232b76368d0fe01f68610a1420531383956e06be15603b38a6e47a20414e76f902701700001d17204100000800a48903b00001089d03a0000290386f903800001d12d038, 0x73760bd00b00c71639911276368d01f02105377502b03b04103505404500001d04604100000a0105d903b00001722f02801502902a2cc0076fc00c0381df80003a0237340230000080057f603a00000a0105e703800001d02602802800000f, 0x22f8820380372cc04501304644d45104802c85a0a206045345002b05109911202c00044d01722f02c1c704103010100104902c0000171df04804a0480000057a804a00000504804800000f7fe6ff44244721d51604800002601d07e046000442, 0x2d02100001722f02344202c8010412cc8210450073760bd00b00c71639911276368d01f02105303002b03b5dc03505402100000a0100ce04500002c02344201722f0450138520410488c704100000a0105e604800001d0b9041000023442017, 0x1743804100001303002003000002170603000002102301101402c00002101301504602a00002102302800001d0080230230000062bf02300002170902100001771e02100001702101700022f02140d02801502902a2cc0076fc00c03780080e, 0x26686d04800002d03708f6f268d04600002104101786043e01503940d02301418426486203700002104501704b43b01503940d02301418526586102d00001740d01502900700b6fc6ff00c11280e01f02d053800471037015000017439045000, 0x521d405321f10a68c05200000800a57005300002607b05200000511f05100002605005000001000a00828d04e00001000800a81104c00000823504900002101701503940d02301404613f04800104904600002101752501503940d023014186, 0x40d01503901302302001404680e1df04804a04e02d03705020d10a01a2631832c305301500002101701503940d02301413f04800168605208f04800002101704501503901340d0200230141df0491ec04c01604e04a05080e6860512631832c3, 0x2d05004b0096861832c312201808966d4100b527f05305405603203200001d51505600001d46a05400001d46805300001d07705200001000a1590480000261060460000261a80370006fc6ff03802d00000900b1122fa01f020000017021045, 0x1304801602d05003786043e04b0095dc66f03201a10a0bb05a08b05408c1842c406386285d6bf28714a6040563a403200000f54405600004501704b43b00920d86618508986104305400001502104501704102e80d03b3375dc039048013072, 0x850505c00001000858605b00004102104501701580d04604b43b29186043e00968608c18401a86285d0db08b28828713b1696084f205805905a0008291aa05900000f61705800000562105600004101702104501502e80d03b337072046039, 0x2e0000081f002d00004102101504501786043e04b43b02e02d03780d1df03b04a04e0493370507261bf07204603901304805201634a03280103866f05603a05a08f05410a01a1832c305b05c6cb07a10327c4244f28610a2019169666019000, 0x4102101704503901301944202d7f20141df0491ec80003a80202e85204c01604204e05004b43b29101a0c90511832c302705b0d807a03800f00f00000f04600f00079562a04600020230303800001067103700001d0a003200001000a008556, 0x86285d2b50fb4213cf21402d00000804f01900004102101704501980044204b43b29186043e00903902d01301b7f20141df04903a7261bf1ec80204c02e0168527e110c03234a03700f10a08b0541848620db28816930405857705900f000]
private def sub_c_0_10 : List Nat := [0x2101102001b02301301603701233703201600000504003700001502104501704102002a00f81e68383201b02301386043e04b43b44201104803b3370720520531b80900438611a518519f86201928741288907a22487d3f202d428868011, 0x41288907a22487d3f202d42886802d00004101502101702001b01301610c0327e17e25dc01103802301402a00f81e68383286043e8610db04318409085a03c04042805703c0000050400400000061b204000001d0080262030380000051fd037, 0x2101504500904b86043b43e02001302301b02a00f81e68301101401603703810c03231903c1a518502d8620190a228704042486f07a02e3e785218304201a86500900001012504200000a5fe04000004501704186043e04b43b1a519f862287, 0x1a004b00000986d04600001e03c28604300000901752503c0000093b703800001e0451a103700000901701e01e00002042702d00000904161102000000901712101b00000948401600001142601400000904586b01100000985600f000041017, 0x3c01101701e0450530094264841211a13b728419428641a4194274523fa16472c0f82a241001c01c00040f01c01c00040901c01c0000538880530000530217290530000538860530000170d405300000919405100001e04528404f00004103c, 0x94841211a13b728419428641a3760bd15000b7162e511239931a01f05347105400001063c05300002004103c01e0450110090178564264841213fa1a13aa3b70fb28686d1a01942844192163d201c3ca17a2134274524033d513301c000020, 0x2a02c80d18318603100403402f17d1e605786e8723190121b80610190550250120000260250250000065c105700002180d68a02f1df05704e80c1bf05802f0000085020580000260570570000065c50570006db00400400004503c01e020017, 0x2133705900001503b03b00001504804800000523f05700003c18605500004518305400002180d02f0000092a202500001100931f02300001101701e04503c0210090158564264841211a13b728642201c28419441a86d2250547cb013023, 0x4b04f05141a42201c0123f002302501900b11205701f01200000f01401601b03703804f05104341a04604b0123f002302542201c7cb02802a02c02f05405500103100403431205704803b67a05905205a0190190000211b805a000015052052, 0x845a01f00000901c01c00085009301c00000f01401601b03702d0380430460121d23f304f05141a3760bd15000b71639901931b11201c01f02301900000901747102300002005301c00003c0412e301900000f01401601b037038043046, 0xf00f00001601401400001201601600000401b02d03700f03801404f05141201200000957e00f00000f01401601b02d0370380430460121d23f30197cb02802a02c02f05405501a00103100403431204803b05908b34205268d05a01c01f004, 0x41b2160fb03b0380000113d103b0000093aa03400001b0310383f004304b04603100001b01c03704602002d41603100004103c28302d00001700906702000001e03c1a301c00001201b01b00000989f01b00000f0190190000203fb019000014, 0x4000000845c0080001ec05302c02f04004286f85202e02e0000150400400000211bf0530000093af05200001e18205100004b02d04f00004804604b00004301c04800001201903103403822a10f02504300000400f01601903803404f043420, 0x4602002d41004004e6b71583830021f10020001df04e04e00000401402303002c02f02a0280130471800581ec04c02e05908933e03200801f40702209004004275205468601a04000000524005400000901504204200000a4dd04200000970b, 0x1d0060060000065c700600004504403e00000903e03400001602302c02a04e6878188196b715802538301a1f110a00101105110903400100001105401100001064105400004501e2f702500001201901b02c02a22a02510f05203401c037051, 0x3441f08921721601f00804003b09002203e05200616504404205c50938400100002c02f0130440327e27e103002802a02304718005805368371681e3830540551c85e305604400003c27d05600002134a05500001505605400002110c044000, 0x20101400003c01e2d401300000600800800001e01729000800004303700600001500200200000a01003300200001601401b01200f01902303002c02f02a0280130020010471800587261ec02e04c05903203801c0370510463f602002d1ce410, 0x15601301100004303101b04f04b02a02c05103000167a6950020111df04a04e80003a0500561561c801300100002401301300005f68601300000801b0160136878188196b779701402538601122310a0ad3936c070f01100004100901e03c, 0x1568608c01a00e38400e00004f01b00244267a00103002c02a08f03f0ef78e29f0276c001501500000924b01500004301167a00102a02c05127322303d08c23429f08f01810a6c070f39301300004301184602a02c0517cb04d39c03682e011, 0x1300000985801300004302a02c0510306b717d1c81df04a04e05000e01100300300003c2c601100003c01e2f800e00004f01b04b03002c67a00200e6b71c81dd1df04a04e80001105005600200001000a5f101100004302a02c051695011013, 0x68678e04201601881882081e7973216836c03ef01948001a8cd00d00002676b01a0000090d60190001df04a0180000090175aa01600004174b01100001700d00d00000602000600000300102a00e01120c69400e00004f01b410015000048013, 0xe00002104900a00004b01b01301500804300300102c00e00d04e0f668782068a01403a16268e1c50521f100a17101005901100800001d59d01100004103c2fb01000000a0105df00a00004300600211202a02c0510300287cb05004700d011, 0xd0251ec6cc04c10a6cd00e00501f0100116c06bc68c0a708c0010000090110110008550c70110000090100100008558500e101000000513600500001500100802c1e904e00d00315620c0256cc0300281df00a00200e08902e00e000045865, 0x200000a71600a00000137600a0000021560020000020050083950020000011500080000010bd0050000030010021420020000020010fe00300000211200200000100b0020007cb02802a02c0300010021120030081e91561df04e01820c00a, 0x539900500000700400f32a00400004f0120340070000020030070020000094e70070000030076be00300000700113800700000310a0030000020077a200200000768600700000700176300700000700c00700000100700700000200a00538a, 0x2103500400000200300402b0030000020040040000218a80040000020030290020000010030030000170390030000026ff0020000020060040030050020000050091ca0050000090aa00500000300800538b0030000050016d100500000a, 0x3002001004001]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 12 12 4095 63 4882 93 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 666115 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 666115 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 666115 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
