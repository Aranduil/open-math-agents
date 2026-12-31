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
private def cube_s : List (Nat × Bool) := [(141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 666115) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x130630000b063000070630006e34b, 0x1002718b1c02d08b0004306300023063, 0x1c01718b1005918b1002d18b1005318b, 0x1c02728b0c05928b0c05328b1c02b18b, 0x1802d38b1805338b1802738b1801738b, 0x1401b48b1402748b1400f48b1805538b, 0x4967101405948b1402d48b1405348b, 0x45a7100051871000458710005d6710, 0x55a7100051a710004da7100049a710, 0x49c7100045c710005da7100059a710, 0x59c7100055c7100051c710004dc710, 0x4de7100049e7100045e710005dc710, 0x5e071000520710004e071000460710, 0x56671000526710005e4710005a4710, 0x5ec710005aa71000568710005e6710, 0x598810005188100045881000514810, 0x51a810004da8100049a8100045a810, 0x45c810005da8100059a8100055a810, 0x5dc8100055c8100051c8100049c810, 0x460810004de8100049e8100045e810, 0x5e4810005a4810005e0810004a0810, 0x568810005e68100056681000526810, 0x51491000494910005ec810005aa810, 0x458910005169100049691000594910, 0x4da9100049a9100045a91000518910, 0x5da9100059a9100055a9100051a910, 0x51c910004dc9100049c9100045c910, 0x49e9100045e910005dc9100055c910, 0x520910004e091000460910004de910, 0x5e4910005a4910005e091000560910, 0x5aa91000568910005e691000526910, 0x5aaa1000568a10005a4a1000518a10, 0x460c10005e6b1000526b10005e4b10, 0x526c10005e0c1000560c10004e0c10, 0x59cd100055cd100045cd10005e6c10, 0x4ded100049ed100045ed10005dcd10, 0x5e6d1000526d10005e4d100055ed10, 0x460e10005ecd10005aad1000568d10, 0x5e4e10005a4e10005e0e10004e0e10, 0x5aae1000568e10005e6e1000526e10, 0x5e7010005a5010005aaf10005a4f10, 0x55461800569310005ed210005ab010, 0x458618005d6618004d661800594618, 0x55a618004da6180045a61800598618, 0x4606180045e6180045c6180059a618, 0x526618005e4618005a4618005e0618, 0x5aa61800568618005e661800566618, 0x4d68180059481800514818005ec618, 0x55881800458818005d681800516818, 0x45c8180055a818004da8180045a818, 0x5e4818005a4818004608180045e818, 0x568818005e68180056681800526818, 0x51491800494918005ec818005aa818, 0x4d6918004969180059491800554918, 0x59891800458918005d691800516918, 0x59a9180055a918004da9180045a918, 0x45e918005dc9180055c9180045c918, 0x5e0918005a09180056091800460918, 0x56691800526918005e4918005a4918, 0x5ec918005aa91800568918005e6918, 0x598a1800518a1800516a1800496a18, 0x5e4b18005aaa1800568a18005a4a18, 0x526c1800460c18005e6b1800526b18, 0x45cd18005ecc18005e6c1800566c18, 0x568d1800566d1800526d180045ed18, 0x568e1800526e1800460e18005aad18, 0x566f18005a4f18005ece18005aae18, 0x5ed218005ed018005e7018005a5018, 0x4d6520005545200049452000569318, 0x45a5200055852000458520005d6520, 0x45e520005dc5200045c5200055a520, 0x526520005e4520005a452000460520, 0x5aa52000568520005e652000566520, 0x5547200051472000494720005ec520, 0x45872000516720004d672000496720, 0x5da7200055a7200045a720005d8720, 0x49e7200045e7200055c7200045c720, 0x526720005e4720005a472000460720, 0x5aa72000568720005e672000566720, 0x5549200051492000494920005ec720, 0x516920004d69200049692000594920, 0x45a920004d892000458920005d6920, 0x45c9200055a920004da9200049a920, 0x49e9200045e9200055c9200049c920, 0x5a4920005e0920004609200059e920, 0x5e69200056692000526920005e4920, 0x496a20005ec920005aa92000568920, 0x568a20005a4a2000558a2000516a20, 0x5deb20004deb200049eb20005aaa20, 0x460c20005e6b2000526b20005e4b20, 0x45cd2000566c2000526c2000560c20, 0x59ed20004ded200045ed200059cd20, 0x5e6d2000566d2000526d20005a4d20, 0x460e20005ecd20005aad2000568d20, 0x5aae2000566e20005e4e20005a4e20, 0x5a502000566f20005a4f20005ece20, 0x49462800569320005ed22000567020, 0x458628005d66280051662800554628, 0x45c6280055a6280045a628005d8628, 0x5a462800460628004de6280045e628, 0x5e66280056662800526628005e4628, 0x494828005ec628005aa62800568628, 0x4d6828005948280055482800514828, 0x5d882800458828005d682800516828, 0x4dc8280049c8280045c8280045a828, 0x4e0828004608280045e828005dc828, 0x56682800526828005e4828005a4828, 0x5ec828005aa82800568828005e6828, 0x558a2800518a2800516a2800496a28, 0x5aaa2800568a28005a4a2800598a28, 0x526b28005e4b28005deb28004deb28, 0x566c2800526c2800460c28005e6b28, 0x45ed280045cd28005ecc28005e6c28, 0x5e6d2800566d2800526d280059ed28, 0x460e28005ecd28005aad2800568d28, 0x5e6e2800566e28005e4e28005a4e28, 0x5a4f28005ece28005aae2800568e28, 0x567028005a5028005aaf2800566f28, 0x49473000569328005ed228005e7028, 0x5d6730004d67300059473000554730, 0x5d8730005987300051873000458730, 0x59a7300055a730004da7300045a730, 0x55c730004dc7300045c730005da730, 0x49e7300045e730005dc7300059c730, 0x5a47300056073000460730004de730, 0x5e67300056673000526730005e4730, 0x496a30005ec730005aa73000568730, 0x598a3000558a3000518a3000516a30, 0x4deb30005aaa3000568a30005a4a30, 0x460c30005e6b3000526b30005e4b30, 0x5e6c3000566c3000526c30005e0c30, 0x45ed300059cd300045cd30005ecc30, 0x566d3000526d30005e4d300059ed30, 0x5ecd30005aad3000568d30005e6d30, 0x566e30005e4e30005a4e3000460e30, 0x5a4f30005ece30005aae3000568e30, 0x5ab030005e7030005a503000566f30, 0x496a3800569330005ed230005ed030, 0x5a4a3800558a3800518a3800516a38, 0x4deb380049eb38005aaa3800568a38, 0x460c38005e6b3800526b38005e4b38, 0x5e6c3800566c3800526c3800560c38, 0x45ed380055cd380049cd380045cd38, 0x566d3800526d38005a4d380049ed38, 0x5ecd38005aad3800568d38005e6d38, 0x5a4e38005e0e38004e0e3800460e38, 0x5aae3800568e3800566e38005e4e38, 0x568f3800566f38005a4f38005ece38, 0x5e703800567038005a5038005aaf38, 0x496a4000569338005ed238005ab038, 0x5a4a4000598a4000518a4000516a40, 0x526b40005e4b40005aaa4000568a40, 0x560c40004e0c4000460c40005e6b40, 0x5ecc40005e6c4000566c4000526c40, 0x45ed400059cd400051cd400045cd40, 0x5e6d4000566d4000526d40005e4d40, 0x460e40005ecd40005aad4000568d40, 0x5aae40005e6e40005e4e40005a4e40, 0x5ab040005e7040005a4f40005ece40, 0x496a4800569340005ed240005ed040, 0x5a4a4800598a4800518a4800516a48, 0x5e4b480049eb48005aaa4800568a48, 0x5a0c4800460c48005e6b4800526b48, 0x5e6c4800566c4800526c48005e0c48, 0x59cd480055cd480051cd480045cd48, 0x55ed48004ded480045ed48005dcd48, 0x526d48005e4d48005a4d480059ed48, 0x5ecd48005aad4800568d4800566d48, 0x5e4e48005a4e48005a0e4800460e48, 0x5aae4800568e48005e6e4800566e48, 0x567048005a5048005a4f48005ece48, 0x569348005ed248005ed048005e7048, 0x568c50005a4c5000568b50005e4b50, 0x5e4f5800569350005ed250005aac50, 0x527060005ed258005e6f5800526f58, 0x5a4e68005ed060005e706000567060, 0x5e6e6800566e6800526e68005e4e68, 0x5a4f68005ece68005aae6800568e68, 0x5ecf68005aaf6800568f6800566f68, 0x5e5070005a507000569368005ed268, 0x5ed07000569070005e707000567070, 0x569380005ed28000569370005ed270, 0xa906201099062010910620108906201, 0x9946201091462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xbc462010b4462010ac4620109c46201, 0x91882010bd462010ac8620109c86201, 0xb1882010a9882010a18820109988201, 0xbd082010ac8820109c882010b988201, 0xb44a2010ac4a20109c4a2010bd48201, 0xbd0a2010a48a20109c8a2010bc4a201, 0xbc4c2010b44c2010ac4c20109c4c201, 0xbd0c2010ac8c2010a48c20109c8c201, 0xaca22010a4a220109ca22010bd4c201, 0xbd622010bd222010b5222010b4e2201, 0xb4c83010ac883010a48830109c88301, 0x99ca301091ca3010bd083010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb4ca3010ac8a3010a48a30109c8a301, 0xa48e30109c8e3010bd0a3010b50a301, 0xbd0e3010b50e3010b4ce3010ac8e301, 0xaca23010a4a230109ca23010bd4e301, 0xbd623010bd223010b5223010b4e2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd0c4010b50c4010b4cc4010ac8c401, 0xb4d04010ac904010a49040109c90401, 0x9ca24010bd504010bd104010b510401, 0x9a4e5010924e5010bd224010b4e2401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010ac8e5010a48e50109c8e501, 0x9c925010bd4e5010bd0e5010b50e501, 0xb5125010b4d25010ac925010a492501, 0xa4a250109ca25010bd525010bd12501, 0xbd625010bd225010b5225010b4e2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd106010b5106010b4d06010ac90601, 0xac926010a49260109c926010bd50601, 0xbd526010bd126010b5126010b4d2601, 0xb5226010b4e26010a4a260109ca2601, 0x9a50701092507010bd626010bd22601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd507010bd107010b510701, 0xb5127010b4d27010ac927010a492701, 0xaca270109ca27010bd527010bd12701, 0xbd627010bd227010b5227010b4e2701, 0xb4d28010ac928010a49280109c92801, 0x9ca28010bd528010bd128010b512801, 0xb5228010b4e28010aca28010a4a2801, 0xa4a290109ca29010bd628010bd22801, 0xbd229010b5229010b4e29010aca2901, 0x82883110728831106a883110bd62901, 0x82c8311072c831106ac8311062c8311, 0x728a31106a8a3110730831106b08311, 0x72ca31106aca311062ca3110828a311, 0x834a31107b0a3110730a31106b0a311, 0x9b9431107b943110bb5431109b54311, 0xb3163110ab163110bc143110bbd4311, 0xab963110b3563110ab5631108356311, 0x6a8c41107b9831109b583110ac16311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411072cc41106acc411, 0x835441107b8c4110834c41107b0c411, 0xbb9441109b944110bb5441109b54411, 0x6b164110bc144110bbd441109bd4411, 0x83564110b3164110ab1641107316411, 0xb4164110b3964110b3564110ab56411, 0x9b945110bb5451109b5451107b98411, 0xbc1451109c145110bbd45110bb94511, 0xab165110731651106b165110bc54511, 0xb3565110ab56511083565110b316511, 0x7b985110b4165110ac165110b396511, 0x9b946110bb5461109b546110bbd8511, 0xbc1461109c146110bbd46110bb94611, 0xb3166110ab166110731661106b16611, 0xab966110b3566110ab5661108356611, 0x9b586110b4166110ac166110b396611, 0x83544190b3dc6110abd861107b98611, 0x9b9441907b944190bb5441909b54419, 0x83564190ab1641906b164190bbd4419, 0xa41a4190941a41907b984190b396419, 0x6ace5190728e51906a8e5190a3dc419, 0x730e51906b0e519082ce519072ce519, 0x7b9451909b545190835451907b0e519, 0x9358519083565190ab1651906b16519, 0x9b54719083547190a49a5190a41a519, 0xbbd471909b9471907b947190bb54719, 0xab1671906b167190bc1471909c14719, 0xb3567190ab56719083567190b316719, 0xb4167190ac167190b3967190ab96719, 0x6a906210a3d87190bb9871907b98719, 0x62d06210829062107a9062107290621, 0x6b10621082d0621072d062106ad0621, 0x7b906210835062107b1062107310621, 0x7b986210bbd462107b9462108354621, 0x83548210a41e6210a3dc6210a3d8621, 0x9b9482107b948210bb5482109b54821, 0xab1682106b1682109c148210bbd4821, 0xb3568210ab56821083568210b316821, 0x7b988210b4168210ac168210b396821, 0xa3dc8210bbd88210a3d882109b98821, 0x7a927290729272906a927290a41e821, 0x72d272906ad2729062d272908292729, 0x7b127290731272906b12729082d2729, 0x9b5472908354729083d272908352729, 0x83d47290bb9472909b947290bb54729, 0x83567290ab167290bbd472909bd4729, 0x9b58729093587290ac167290b356729, 0xa41e7290941a7290abd872909398729, 0x7b949290bb5492909b5492908354929, 0x6b169290bc149290bbd492909b94929, 0x83569290b3169290ab1692907316929, 0x93589290ac169290b3969290ab56929, 0x6a928310a3d89290939892907b98929, 0x62d28310829283107a9283107292831, 0x6b12831082d2831072d283106ad2831, 0x83d283107b928310835283107312831, 0x9b9483107b948310bb5483108354831, 0xb35683109c148310bbd4831083d4831, 0x7b98831093588310b3968310ab96831, 0x9b54931083549310bd1e83109398831, 0xbb9493109b9493107b949310bb54931, 0x731693106b1693109c149310bbd4931, 0xb3569310ab56931083569310ab16931, 0x93589310b4169310b3969310ab96931, 0xabd89310a3d89310939893107b98931, 0x82928390729283906a928390b3dc931, 0x6b12839082d2839072d283906ad2839, 0xbb5483909b548390835483907312839, 0x83d48390bb9483909b9483907b94839, 0x731683906b168390bbd483909bd4839, 0xab56839083568390b3168390ab16839, 0xac168390b3968390ab968390b356839, 0x83549390a3dc83907b988390b416839, 0x9b9493907b949390bb5493909b54939, 0x73169390bc149390bbd49390bb94939, 0xab56939083569390b3169390ab16939, 0x83549410b4169390b3969390b356939, 0x9b9494107b949410bb5494109b54941, 0xab569410b3169410ab169410bbd4941, 0x4b1820ac169410b3969410b356941, 0x4b2820006aa020004aa020006b182, 0x5c382000543820004c3820006b282, 0x6190a0005990a0006db8200064b82, 0x6318a0005b18a0006210a0005a10a, 0x541920004c1920006db8a00064b8a, 0x4c21200052a1200042a1200064992, 0x542920004c2920006d21200054212, 0x6da920006d292000652920005c292, 0x5c32a0005432a000652a20005431a, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x22c00000114000000f4000000e4, 0x28c000002740000025c00000244, 0x2e4000002d4000002bc000002a4, 0x5640000055c0000055400000334, 0x5a40000058c000005740000056c, 0x604000005f4000005d4000005bc, 0x684000006740000062c00000624, 0x774000006c4000006b40000069c, 0x7bc000007ac0000079400000784, 0x8d4000008bc000008a40000088c, 0x92c0000092400000904000008ec, 0x9b4000009a40000099c00000994, 0xa14000009fc000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xaac00000a6c00000a6400000a5c, 0xb0c00000af400000adc00000ac4, 0xb7400000b5400000b3c00000b24, 0xbac00000b9c00000b8400000b7c, 0xbd400000bc400000bbc00000bb4, 0xc1400000c0400000bec00000be4, 0xc4c00000c3400000c2c00000c1c, 0xccc00000c8c00000c8400000c64, 0xd2c00000d1400000cfc00000ce4, 0xd9400000d7400000d5c00000d44, 0xdf400000ddc00000dd400000d9c, 0xe5400000e3c00000e2400000e0c, 0xeec00000e7c00000e7400000e64, 0xf3400000f1c00000f0400000ef4, 0xf9400000f7c00000f6400000f4c, 0xfbc00000fb400000fac00000f9c, 0xfdc00000fd400000fcc00000fc4, 0x112c000011140000110400000fec, 0x11840000116c000011540000113c, 0x11c4000011b40000119c00001194, 0x1ed400001dc4000011dc000011d4, 0x1f0400001ef400001eec00001edc, 0x1f3400001f2400001f1c00001f14, 0x46e000020140000200400001fec]
private def sub_c_0_0 : List Nat := [0x3d42b0c41e1849768000023c278400002310620000021582b0005bebb0008010000082caec800008630c60000080190ca190016faec00600c0000180441c838005bebb000c018000087a8f5000b7d76002004001762df5be, 0x28d7740000228c5180056dbb762420da20c40781f0609b1770000020c01800000207c0f80000203c0780000304176c0000300a23847000b7d7600280500000c2084100000c3106200000c0208a114002b054e31950eecd6d, 0x44b09600000c548a900000401931262001582a718ca87766d15891141882088ebb97806199f76ced80000233e67c0000218630c005daac083ad154dbbb2a2ef5df28cf96f0000006014b75df00000c0216cbbc002264a8, 0x1b706a555e2bc71a2550000080193a5e300001464de20000086d8db0000080328b516001db560a9c632a1dd943283ab69eab45626a68c34c467e554242a44b227ddebbf7720d3b5bc17840000300a406f0000006462ee000, 0x8d045896476bd00000192ebce002c4d4ebc89b2f2d43bc3535da91675b77aefc68bcc0000111622c000018044d37940000300a9b136000006686f2000006316f0800bb550eb05d943283ad1589a9b786eeca8bbd77d45946, 0x28c4b23bcaa00000ca45e600000c02291522001db589a9d50e555e1bc97986199f76b2a800589a9d2aaf226cbcaedaed56041d5b4f55a2a9b50ef30dbbd0f3c8b12c9dd1d91e5e600000c02a3c478002b6d4ea9b77aefde7, 0xbd04cef53d28d05a1db000004018b4168000010a65ea0000149993300168a55060b120fab681ebb5582a718c41c7aaa6a91bcd1de6c916bcb132f480000401842084000edaed560a9c6310756d3d568aa6caa523799e7916, 0x28d5388b54384976a3b23cbb7105dade0bd0000018043877680054dada4b2d1146a9c45ac4d43bc3795365e40831d91e4ee07c30ddacaa00168ac4d6dac153aa69ea41c866ed3b69542100f03e0c17a6545e54d9792774d9, 0x7f00b837c78bd00000286f0de0000282e05c000018053897b0000030088e6f580000809c13800a9b5b4965a228d5388b589a872aaee83e1877a2f48e18ef76a3b3b5bb77a0000041c238400003008402f4800a9b5b4965a2, 0x3157a00054d2d1626b6d60bd0822f6debbb72a9e944f0a12a8000060a014000560bd0822a6d6d2585a2d1146a9c45ac4c76bc936227a62bda000010064108200054dada4b2d1146a9c45ac4de804f7ae3b5e4bb57b2ee83e, 0x7a2000020690d2002b6d603c207ad154d29e1bde8bd1000014a794f00153ab05e8420edac4c7631067e6c5e54d92e2f78000062baf70000060150821000168ab6d60a9d5348b1462592aaf45ed8ed2a8000033cb7b400003, 0xadb5344509804eeb5e95e9be04d612479bb42600000626a4d40000623b7c00000400c2604c000954edad156dac153aa1a10bd17b9e88601b6eb44508e81a620f0c237a2002b021076d68ab6d4dbde078f0bd199b7a834bd0, 0x31a634000051671e400560a9c621045a2a8636c3028b76d626a6bc709a1bc474ac75b78ef4cab75d7a83780000a13426800b4550c6d860a9cf1e11ddabd8fe1e3800bd3781e3bc7001582a718841168aa18db0c0a2de8caa, 0xa86eb9fc5e911ceb6558000084c4a647778e002553b6b45626b054ea9a620cfdddbcb2a626dea130001e8caab45626a70600def3c4504111d131e399f0de002d15431b72aab6d60a9c6204c3c70de0ba3c98d84a1bc00005, 0xadb5800f1e179ef1c00560adb7b48d000954edac4d6dac153aa6bd10d2078f0bcf114104473d08990343799f31afe034800008468378007a32aad1589adb53aa6d430de2623b5e4bb57b26c3c707c30e5586904f1dc34800, 0x168ac4d6dac1536a1caa0d246af5a3cbb6f1de883e0c026255c24159776f2a6c9dc1a400589a9d50e1244134578a77424000010d11a200168ac4d437f03866ccab000010643f8000f1eb054379e2b1d6de9bc1105e8800, 0xa86134cfc23bd37820d04d00153434ddeb45626a18980c0135fc04875c134000040901200054dbbf779db589ac153aa1c4d8d0620d35e209aedc2680000a698d3000adb53434de7a9d772ef3b6b135826c476bca62226898, 0x7a11502408a4211e62689883467ef4bb5090002b6d4d0d379ea75dcb441348b1468ec1340056da9a1a6f3da2a861346d898bde1340054d0d3779db5a2b13582a18ac1b630e5444dbca2600056da9a1a6f3d4ebb977eef589, 0x75b08c3018899aa58005a209013548bb6ac150c560db99a260005a209018aa6de6a861a426a9176d5b6b001e3c2f1dd6a101b73340f000006374348000060154b04d000edac4d6dac153aa6d430d377aefddc09a078961e1, 0xadb582a73ad07c181d718876f768d14239b37ac0f000a876882406909aa46b6d4e8ef276f5dec846edc005a20c16241f296a9a122f329176d13254de575c0000f5a209018aa6de6a861a426a9176d5b6b054e4217a2f6898, 0xbcc1880f11628c5a096296131335dba08bb508dda91a108f480f000a9b5b40f12cb4451aa7116090136b01ef31b1e14b00000a7bcf7800b441203154dbcd582a1a9603c2b1e7bae03c0000f5a209018aa6de6a861a548d89, 0x198f480030a090f1c1a83b70cf440001e612f1c002960f6edc0001e618ed800048130c29d700052c29d8500003ca594b000234c294b00060ec2c5311a000079840980000798304800150ea6d4eac15b6d13b6090a4426869, 0x68ce2a2644d354c4da50ea3b6c917011189a001db30a5c8d38769db5c113400424714d19853c70b212157b7b7280d620ae019cc95908ea8980001db7a0b26b1ca441000c29e3859834edc3e3958480014b05883400192b21, 0x9560000100595770655800b7d76255dc0956002df5d8b7f2ac0049d8f1736550008f17324e800b7d44a89d1456f1e00030a78f1a1b03b70f8e223b800614f1e0d0597031a0003ae76cc29e3b7976ee081a83b7a2df9e937a, 0xada4eab49b2001595179b00015b4cd93aac9590005636fa8b2b600133558ab10012b23c5d8b7d27558ab6a3d455595cb562002554acb9d334004789577165600095601801dc49560025580500570e5580000601a55dc2, 0xa360023c4ac95771e558008f12b255dc69560015bd0ca180015951ba2c0015dd18a2a0015dd1aa2800289cac576aec002b2bb147a8980056d4495aab5000adedf515a240015b49d56eadc004aaba13b8004cd9592aae7caa, 0xa4f70c002b7a21440002b1a1f708004cda3aae6e08005777628ed1d0012aa905d2b80002555d19540026c4d99dcad68a515a2d4315ed1f58146e9251e5a56fc002b15a4b4800511a1eb4969000a272b15c51e0012aee4522, 0x5f065ae280052c07a6c4d99dd7018430c14cc26df8931023e4813c2204001593c27840028eccd1f23e4002b6a24a194300095944c4088100144e8eaba5740015bd0eb880026c4d99dcad68a516a4b48d6adc1b854428f2bd, 0xb98001af32e2af72c0029603d7115d4d89b370695b0861829984cee56b452e12d5a48226dfdc01262045540680282ee380056501a03000a3a2a85500056d44901a03000ac688d11001476898fab8c0000f30861829a9a2fe, 0x624899008b695cc392f36932c6557c31a63c03ae700056d4492f25e000ac6574ae0011e2892014020000f296610c30533090aa15ee635f6f2abc3d0376d4d11c22263580d9b4b833f37340001e52cc21860a661215c2ab96, 0xb7f7115d5c258f71ee58570aa31ae6ab02b2cf597dce6d41e07481bb9e0000f296610c30532f05b8c25581596bc15c2a8c66f8d899eb2fa040e41b2264bc971c5b20642dc5b281b0360023c5124b8970002b1a054080001e, 0xab74997a2797eda954a266c5760002b797f2fc0001e624c21860a66121e074b7c61c0e41b34462676c8fb1eba4000030b4ba20000318fba00000f2969b0ad68ab0861829877adc2b4bc0588e0b8c409735315c4a1984d14, 0xbb17bee58aab8f00af409a77173c0001e52cc21860a6612156e6b5f44f7bc0001e610c30530ef5b8569782e250cc2558159bb0d79bc0393eec96ec00003ca5901b0861829984dbf9b1366775c0b86b0ae22bab84ad68a057, 0x6df33d132aa6d77c80001e610c30533096bcde01c9f764b7c40029603cc21860a61deb70ad2f05c46597c5bf9b1366775c0b86b0ae7dc6204b9a98d32a67716e22bab834ad84ab5a297096ad2411224c40d11433742e8a08, 0x9842d8a907661cf90b2dcf0012b2899652ca0015dbe47c80015bcc29840000f296b8cb8973531a654cd8430c14cb70ad2f0b8ac26dfcd89b33bae05c3584ad68a5c45757096ad24b834aa945cbbe371d13a0b0f21e947a10, 0x4bd2fe5920e4d973aec0005632ca5900003ca5ae30ef204c21860a65b8569782e6a62b89433091033628b5bf9b33bae05c3584ad68a5c45757096ad2457b4456a203b9f7c82b855bdeac0acdd862574997a1f73e89db136a, 0x9b33bae05c3584156ec5c7426d7d97959b9e0014b01e610c30533090ae155ce8ef5c4b9a98d32a66b70ad2f0b8aa1a6c2b5a2b452dfcd99dd702e1ac2b88aeae12c7b834aa945cd560566e933d65eda913201440d89b4aa9, 0x5e171584dbf9b1366775c0b86b095ad14b88aeae12d5a4970695d2aa5171ae7dcbb8e84109dd86f01e43d28f6de8990636b99eaaae380003ca598430c14cc241c8376497600001e52d73ee30ef204b718430c14cc26dfcd8, 0x6182998489310289d03406bde0028eccd40c8180029603d6fe6c4d99dd702e1ac2b88aeae0d2b610c305330956b452e12d5a482244988140e83200dcf00147689a0740e0000f2961de409712e6a634ca99b086182996e15a, 0xb7f366775c061224c40dc77842c4701025c4a1a8a5c35857115d5c258f72ee7defbe4d89b7cbd0a8ac0aca01406d95bc32f35c0dd8adf3000ac65ecbd0000798430c14cc243d0f06f1762f900003ca5adfcd89b33bae0308, 0x55e3c1b55ce0360014b01e9b0ad68ab0861829877adc2b4bc2dfcd99dd7018489310371de10b1be6154acb2fbdeac02b8e0204a1a8a5c35857115d5c258ed880da261d2da80d80003ca5a6c2b5a2ac21860a61deb70ad2f0, 0xb7f3626cceeb80c244988156b456e3bc21637cc2a81bb9ad7ef781b0000794b5bf1df3626cceeb80c21860a661224c40dc77857cc630550aead68aadc2b4bc0589025cd4c571514b86b0ae22bab84b1d5815965ecf6f781b, 0x43e832e7b6b4217b9554cf28c36dd6ddebbf151d180003ca598430c14cc25af8555c4dbd5787a1e0e46f8b780a8da41b9ae68ae8c004d89b33bae05bf4277bdd0000748e81d1aaf18c0000f296610c30530ef5b8569782e2, 0x798430c14cc243c0e96f80e41b31f7480000f30861829877adc2b4bc1713a3b97735d180052c078632e25cd4c699533b8b6fe6c4d99dd702e1ac2b88aeae0d2b610c305330956b452e12d5a4822449d2aa50e81d1a26, 0x5b8e8cacab0036b8973531a654cd8430c14c569785c550cc2440cd8a2d6fe6cceeb8170d612b5a297115d5c25ab4915ed115a972c2b85567ce91cfb6a44c8045b3625532fd0ccc22a41d9f21652cec36e3800a3b44cb3967, 0xb834ad5ad14b84b5692089102e442a37c1e0aa6f8b1864a4e59e0cb4b8c368204ab9a81d0fa0c805738002b5670da4b291f35ef7da811737afc6e6800576fc5f8800a3b44cde9bd000aedefbdf000ade825040000794b0ef, 0x61829984855b7f3626cceeb8170d615c457570695ab5a297096ad241122045ea0744c87d065f16cb0092e86c095412f780093aad92ea5d0000794b30861829984ba065e155bc0395e0b896e5bf9b1366775c0b86b0ae22ba, 0x1023bd6e2e22b4bc00dba3560566e3ba065e155bc039b9c1e074ba4690152f7b3822e59cb5bdf0360000f0a65e0c2440ab56797ccd816523ef7d8c91737afc48b80052cc39868b8668cbd130556c4ce42a5f30000794b308, 0x2e4001593e17c20028eccd2cc5980001e610c30533092b6495b7b485600e5bc5c7000d75969547460000f3086182998483906cdf48b80003ca59435bf9b1366775c0b86b0ae22bab834ad8430c14cc255ad14b84b5692089, 0xb834ad84ab5a297096ad24112205d020bb8e81513404b9c0015dc048080025651340a8140001e52cc21860a6036b74ad2e361371d9c172672551c88790f4dbee380003ca5adfcd89b33bae030861829984893102598b93e1, 0x6bc1eae700003ca598430c14c06d71b090a845ee735e0f21e9c4b4806e6c2e3dc70000798430c14c06d6eba32b4b71bc37d7003b0fa3146cc651d05c7b8e0000f3086182980dadd74656977dbf9b1366775c0b86b0ae22ba, 0x6e40000f5ceb8ec21860a6036b74ad2dc5c6a1984cd856b366dfceeb8170d615c4b834aa942ba6bc1e8763626f97bc1cb223f6d992e27a353415a1aaab9c00158d05a0a0001b0546f97bc0001eb8ec21860a661245ee737c, 0x50d6fe6c4d99dd702e1ac2b88aeae0d2b612ad68a5c25ab49044881b8f739d020b172dc9ba3780720dcfbb7c704e0d5495b4bb4119904a40f73e0120eb8e0000f2966121e43d36f6f881c1cc046447edba0006e8dc9baa26, 0x9dd702e1ac2b88aeae0d2b56b452e12d5a48226fa0811fa444673c067f71892dd863cd10ed9bc38cfcc7e800564fcdf9800a3b334de1bc000aede03c0000a5849df4000d899915bb9c0000f296610c305301b5ba5696e2ef, 0x9b33bae05c35857115d5c1a56c255ad14b84b56920891262069552874082c5cb726beda1ba207b9f01107210bdc80d134020d92f8a8aaa73f338a30db8a8eb6ef093000a582abc0000261db0a678e15d6e2dd5c76fe6c4d9, 0x5ef4da9a9510014e69c40b000aee05bad000ad8ff9ff0000794b5bf9b1366775c0b86b0ae22bab834ad8430c14cc255ad14b84b569208910301101a1f97f00836151000da9999541b60000f296610c30532e7a62b76dfcd8, 0xa580f2ef5b8c21860a661215c2a89373ab9e98d32a66b7440cd8a2d6fe6cceeb8170d612b5a297115d5c25ab4915ed115a8dc9afb2f2e436d02a262a2820ffbad9841d9be03906cd1191384716c7c9e95467f4e8d640b, 0x6f9309d68761260004c3b614cf1c1c8367093380009876c299e3857780e7573d31a654cd6e8782a8df01c836688c89c5b1f3f64f69d2ff67f02cd62f7a6b4da2a00003cbdd7b80003cbfd7f80003cb9d7380093aad901202, 0x2b571c498790f57300d80052c1e43c800130ed8532dd78e15ee70fd12624c002ef5b8261db0a678e15de0093b7f3626cceeb8170d615c457570695ab5a297096ad241122068b2bda22b50a8a028a8da9132ff99c81602208, 0x6c45d911fb27a935b0b3f4bc9e8d49afa0ad2d4b951a048b935a6b000ade6f22e000ada8922e2a20004c3b614cf1c3c87ab98d89b785444e45db1b487126c049b616f6df4fa0fd000a581b893000261db0a678ea180dadd, 0x130ed8533c70f21eae605422ed20d81976c2a5c002b61aa3540009876c29971bc70f21eae626b0a845da41b032ed8535800130ed8532dd5c6f1c3c87ab993615ad15a296fe6cceeb8170d615c457570963dc1a554a1be039, 0x261db0a65cf4c6995335bab8de38790f57300ddbf9b1366775c0b86b0ae22bab84ad68a2ef5b83b07ea6b1aaa5dbe03906c45d9138b3f64f526aff6c2cfd2f1a935ebdda5d352a34d917433a6efe06a80056f0ce19800, 0x6c45d358cb6e8c7da38ec3f6b7190af0279308000cb352c4dba0006c2decfda6b000261db0a678e1e43d5cc0376fe6c4d99dd702e1ac2b88aeae0d2b56b452e12d5a4822440ae35ba354925cb5c4e807636f52e831ba0d5, 0x41881ee7c021627a01543145c2fee3800a242fc5f8005630c61880052c0a81500076c260533c70f406c6acc26f81503cdcc71224dbea9768ebc1b713674172d6e33b1a371c00478a248b26f000130ed8533c70f21eae6039, 0x7121514b89368edf6e3b6144cd8d9699426cc519e0ec2aeb706a800036261db0a678e1e86acc26f8a5da38540f3731c48936fb37adfcd89b33bae05c35857115d5c1a56ad68a5c25ab49044881a2ab1c69279b8e8990fb63, 0xa4822440b9422ee443c3626906c1a99c137afc54b8000376fe6c4d99dd7004c3b614cf1efa0810f21eae60d56c4dbc2a3a022f72dc4aef5b824c7e8ec6a8c50ca9bc38cfcc6a8001aa261db0a678e1e43d5cc037309be348, 0x5757069589876c299e3ab5a297096ad24112205b6a0c40f012e38001aa06c4c3b614cf1d4b857780d89b4078740d76673776dae08fa09370ea5c000d50376fe6c4d99dd702e1ac2b88aeae0d2b130ed8533c756b452e12d5, 0x328d4d4b800130ed8533c778015d4b8d50376fe6c4d99dd702e1ac2b88aeae0d2b56b452e12d5a4822440b826f824c3c387708d74fa2056db011065f6000261db0a678e0e4fdb87bea0006a81bb7f3626cceeb8170d615c4, 0x6d700942df6beef01c1093054e1dc24f49bd71c002b79e93d0005bf9b1366775c0b86b09ca3784b824e823820957dc00296094128002960d97d80049d56ca15428001aa06ddb09852f71d1335d0f17d5be5f6690e51af1b0, 0x57488100cb2bee0006abb6130a5c2a5c76c41e26701b14cf1db438274024db53877087d2fa80076c2614b8541aa06edfcd89b33bae05c35857115d5c1a56299e3ab5a297096ad24112206e3a2643f7d5be0786d4e8106207, 0x4092c901aef6d25659a1825ba345711aeb9ad3ae6800740dcadfcd89b33bae05c35857115d5c1a56261db0a678ead68a5c25ab49044df41028410240680282d02000a3a811020009b0ad66cdbf9dd702e1ac2b8970695528, 0x1341d9e74cb28b7d40051328a514002bb99732c004789587f0fe0001aaed84c2970a971db107899ccc80ddbf9b1366775c0b86b0ae22bab834ac533c756b452e12d5a4822440d2aa517d5e03946bcde12e27a74024efbb6b, 0x5b83457192535ed3c0d80076c2614b854037735b0a5cb8f6fe6c4d99dd702e1ac2b88aeae0d2856b4a93d0d56da812593a06dd70a8a33214cbc0be9825fed8a95bc75ab49044df41034456a2ef2b2cd0fe40480c821073ad, 0x52e001b836f3ee1e5bc0d50016fe6c4d99dd702e1ac2b88aeae0d2b130ed8533c756b452e12d5a4822440d2aa5006c6aa970a971db13320f133ae6af06c2db4c125c4f4e81024ba6dd2c9e0378bea82cfbc047067f19a159, 0x40e650624046c065cfd1f7698310003a06e4ed84c054b7f3626cceeb8170d615c4575706958a678ead68a5c25ab49044df410345503dcf80883913197804b8d4b84c1637a25c9a076a30c622e61880000f2e65cc0000f2f8, 0xb84b5692089102d81c99f96de815132f0808d99b7189360041f8b3b37a4f1a62d90014c4d01a00000796c9a000006ddb0980a845dc53487316fe6c4d99dd702e1ac2b88aeae0d2b14cf1d5ad14b84b5692089102e806aa0c, 0x6d0c343c3c0196de1719f7352d19a81939740004c3b614cf1c2a0576bade08b8783eee29da8006e0dbcfcaf80006804c3b614cf1c2a117188d783cb89126d8d9701b714d21d2dbf9b1366775c0b86b0ae22bab834ad5ad14, 0x6687fc0009876c299e3b5e1b6f0197972974000b91832e40004c3b614cbc00dbc76dcd843cb6d40eed599368304f025d3783eed1ae392476a001a3b53326db5af1fa358deae38005b82e40d89876c299e3b2d668150b9362, 0x5650220400093b334fe9fd0011e2892845080015b5122c25840001e5fcbf8005bf9b1366775c0b86b0ae22bab834ac4c3b614cf1d5ad14b84b5692089102809019ff5e1010fe3b5746152e72079741e43d5cc6d6cb8aa172, 0x76c261b60786e0299782ef5fcd82dfcd89b33bae05c35857115d5c1a56f1d5ad14b84b5692089be820688ad4a554a1d1aaa2a8a102a3343fb0120320941c841d689a8105f1e71672c6cf9e9a5d09d4165d000a3a58cb1800, 0x6c0d852f3b6130db03c3705de299781615fd6fe6c4d99dd702e1ac2b88aeae0d2b78ead68a5c25ab49044df41034456a52aa5101203209418839d6b6d1341e6045cc2f8d8de70544f459cb1c5db8e00158c5d8ba000ff81b, 0xa514503c87ab98d992f2788b69e88bb8971424d16a4b45d7340049d56c8b516800b7f3626cceeb8170d612b5a297115d5c25ab492e0d2b7408319c5c70007fc0d89876c299e3b6c0f0dc25d5c73fa81db736d0f32e80001b, 0xb7f3626cceeb8170d615c45757069589876c299e3ab5a297096ad241137d040d115a8bc0b0cba3f90120320841ceb44d4082f8f38b3963b8f735af057780cfa5d000036261db0a678f3615acd9b7f3bae05c3585712e0d2a, 0x784002dfcd89b33bae05c35857115d5c1a56261db0a678ead68a5c25ab49044881a50cb5b1ba0419155e6162bee002561622c4002e6df56f17d400057780df19f03968848890b56bea0001c939715734001ff5debf80db60, 0x1034aa9451580c842fb854bdedf1cb1fb4bae013d3c27bef70b09702db16de704a2e00026c4d99dd6fee05c3585712e0d2856b4a93d3b61301517781b6c0299e3df4102aea8a9672c7174b0add17a2c4658d1624c7de10f9, 0x2c65722e9700011e25615c2b80026c2b59b36fe775c0b86b0ae25c1a554a15d1613045fa2edf7000ed84c01b6d81e0533c75df7d43cdccb9b6fe6c4d99dd702e1ac2b88aeae12b5a28dc10fad5a485ad7f360b834ac44df4, 0x76c299e3b2e666f00b2b3e0af2e8001ff5de06db05bf9b1366775c0b86b0ae22bab834ac4c3b614cf1d5ad14b84b56920891034aa9416b974805b60786e1736fa879b985c0fea0765ecd1b1a5d0a8df0fdb804f57ddef967, 0x2bcf012e965805179a104a4c851afbca9bd57e0002b78b97dc002b78bd178002b62bc578002074091562a800b7f3626cceeb8170d615c45757069589876c299e3ab5a297096ad24112206943a0418cd22abcc2c515400098, 0x78f6fe6c4d99dd702e1ac2b897062bba065c15de004f73b1b6285e38a000177afe036d82dfcd89b33bae05c35857115d5c1a56261db0a678ead68a5c25ab49044881a2caf5b607874adc25d3a041881ee7c5565ecd107169, 0x41cb0ae22baa237095ad145a970695ad5a482260220875a26a042d35debc0be210036d81e9c502d213d9720cb8edc0a29532b732c27800b7f3626cceeb8170d612b5a297115d5c25ab492e0bc04cc13e3504f000261db0a6, 0x2b6db4a98009b1366775bfb8170d615c4b834a0279625754455ad14b84b504c3b61022997f52b78eb5692089808821d6af0036cb99ca0cb8e151b8145b9c1da6584f00145ae1afe130ed840dbf9b1366775c014cf1efa406, 0xa4822440d115a8bc20217d410f39d689a5a6000b81ff5fc06db05bf9b1366775c0130ed8533c7be8206fc2013f901827857780cf997ba02a7731be079072d10d62f76ad7a08abf309e0028991522a0004c3b614cbc1e387a, 0x2bc000279703febf80db60b7f3626cceeb80261db0a678f7d040b2e0aef019f32f3fb019072d3402db199878305731be2dd67a1e41c8d1688b88d63d30016fe6c4d99dd702e1ac2b88aeae0d2b130ed8533c756b452e12d5, 0x9ef4caf2013f9012035c741cb4c27800036d81d032f4ba261db0a678ef0177afeb7f3626cceeb8170d615c457570695ab5a297096ad241137d040d115a94568b36c0f0dc10645540f73cb495e41d0084d04a7c8f82fb96d, 0x78eb5692089808821d689abe9019072ef5e1020be3ce036dc03c07a0ec515990540aee44a28002b6516659450012755b1602bc000ffafeb7f3626cceeb8170d615c45757069589876c299e3ab5a297096ad241137d040970, 0xa48226fa0814027f20240628a831970572c1731be079072d10d62f76ad7a0debf328a0004c3b614cf1de00570f01ea673821264eda23463585800009876c206dfcd89b33bae05c35857115d511b84ad68a2d414cbfae0d2b, 0x9dd702e1ac2b88aeae0d2b14cf1d5ad14b84b5692089be82042bdcc6f81e41c8366886b1a3356276704debee7e2718ed34a2d2000279723febbd7f01b6c16fe6c4d99dd702e1ac2b88aeae0d2b130ed8533c756b452e12d5, 0xa48224409ff036515b60786e013cb916965c81d062feb9e83a01404408bbcaf360a2caf6955286f80e48b9fb6f0e003ca5e4f4e58255f79705c13245e2f8000020062f05c0003b61307fc0d9456d81e027aef6c16fe6c4d9, 0x76c299e3ab5a297096ad241122068b2bd3fed817f2ef09e5c8af1456d81e1b816965ce8106207b9e83a0117c0a8131cc3649729892ec5ebee5c0278003416fe6c4d99dd702e1ac2b88aeae0d2b130ed8533c756b452e12d5, 0x712b657c20544c516020c4000ed84c0546c613c408a69b145adfcd99dd702e1ac256b452e22bab84b56922bda22b52e0d2b40a89904b6675a9782914528a0015bcb328a000d001bb7f3626cceeb8170d615c457570695898, 0x9b33bae05c35857115d5c1a56261db0a678ead68a5c25ab49044df410345600c0441f008a284a2d20015bcb028a0000ddbf9b1366775c0b86b0ae22bab834ac4c3b614cf1d5ad14b84b56920891021508bb8a188d79b1879, 0x340311b109876c299e3b7c072de03cb96036e5d2e96940adc41b5bf9b1366775c0b86b0ae22bab834ad5ad14b84b5692089be8204d72f76ac61df9de838d771a4bcf3b4459f89e000144cc398700144cf017c00013edfcd8, 0x7baf71ef96d0b6000d004f9445cadfcd89b33bae009876c299e3df4b86b0ae22baa22ad68a5c25a97059a36b99e4f94205b3f8a2e233c93fe5bcb80347a816c002bb9fe7fc00478958a00fe0008f016c2d8008f04f89f000, 0x43e7eca2b8009416c3896b5deb705e2e332e6bdab05b000681e7bd0bbc1c4004d89b33badfdc0b86b0ae25c1a50ad69527a3f6aeae151443e5c84c3b614cf1c3c8360734ad6ad241137d040d154230343885b3f2bbde116b, 0x7a05b4be87128a00158c5a0e2000d009876c2997817278e1e4fcbb5668dac08010000311be362130ed8533c7072de03cb96036e5d2e9692f88159711774a13edfcd89b33bae05c35857115d5c1a56ad68a5c25ab49044df4, 0x5857115d5c1a56ad68a5c25ab49044df41034aa9422d0b6bc1b327a020bbcb596128a838f73cf45c5beef04a8baf74b381000013edfcd89b33bae05c35857115d5c1a56261db0a678ead68a5c25ab49044d1558e5142526a, 0x9b33bae05c35857115d5c1a56ad68a5c25ab49044df41034a0a392c22cfba395ec28b27ca3800958a1ca280052ed60ed05b00068062362130ed8533c76f80e5bc07972c06dcba5d2d2815b8b2e22ee96dfcd89b33bae05c3, 0x6c56fe6c4d99dd702e1ac2b88aeae0d2b56b452e12d5a48226fa081a22cb8b4a052f8dc4f03456aa040c3b860b651cb5bee2dafc81a484bdb79de7810000008031be2da000d05e8bb8f3cb5800340261db0a678e1e6dfcd8, 0x6f01e5cb25d22ed8827dbf9b1366775c0b86b0ae22bab834ad5ad14b84b56920891034aa94515020e8103dcf6e5011079fb804e002527a0680400020e4212bc1a00034006c62397130ed8533c76f80e5bc07972c9741b38b, 0x20000de96f6925c8004aca266ecb7800130ed8533c70727ecb49690016fe6c4d99dd702e1ac2b88aeae0d2b130ed8533c756b452e12d5a4822440997312d31f89bd2d2001ab35535c51c0001b188e5c4c3b614cf1dbe039, 0x38cdb5f7b4a5097d816a2d9e80400001bb7f3626cceeb8170d615c45757069589876c299e3ab5a297096ad241122046237c72ed881c83622ede03cb96020830f21473125a5b31727e26bdba1a93a6b8a44bef1a093415323, 0x5e0f7c8fdf120459d86b6c16c310000a678e1502bb9105a0000ddbf9b1366775c0b86b0ae22bab834ac4c3b614cf1d5ad14b84b5692089be820408057b98df1cbb620f20e41b4ce6886b1a33563285c8e0bf17dc65ced1d3, 0x56b452e12d5a48224409da2deb8d4bbf122c705a23531263c1c10c4648f0068191be2db06200076c2600807814cf1c3d4ce3b4b8c783240376fe6c4d99dd702e1ac2b88aeae0d2b56b452e12d5a4822440b82b9ccc9e00d0, 0x201e83c01bb7f3626cceeb8170d615c457570695ab5a297096ad24112204623526a0408d61c037abbdf892135e4919e0c400064cd635e204000d009876c0403c0a678e1e816cce0376fe6c4d99dd702e1ac2b88aeae0d2b, 0x112204623606f45a4ed16f7e2705a20933eee09af3c01880000d8c46c0261db0100f0299e387a05b6fe6c4d99dd702e1ac2b88aeae0d2b56b452e12d5a4822440b526a0700de9937e265978153248cfcb4800130ed8533c7, 0x99c6a4b4b5e6d4f00c83826ce7e4b4800036de9b03b61300403c0a678e1ea670c46300b5d01f76f0f01b43671747e85eb222d20004c3b60201e0533c70f40b66701bb7f3626cceeb8170d615c457570695ab5a297096ad24, 0x1300403c01b726de9b00a678e1ea670c46300b427dbf9b1366775c0b86b0ae22bab834ad5ad14b84b56920891034aa942e352e3c1a39fa5fedb5b09884089713d40496481c2780076c26008078036e4dbd36014cf1c3d02d, 0x36de9db0980201e0533c70f533862318b7f3626cceeb8170d615c457570695ab5a297096ad24112206955282d2b8c278f07e2d1da99bc2fa61ca8b4e31224d2738409e00158c823120023c4ac36261c0051d3725f4003b6, 0x8f1448db1e0000624dd9a637c00158ce2376000fd1f46d86e4003876443c0be8006a4d40ed9ac69cde0499690003104c3b60201e0533c70f40b66701b6c0de827b526a076cc9b4e6bcda8fcbc065eda09da2667e54c27800, 0x5bacf068969000c8c780d16f67900009876c299e381b0201e03d4ce18813cb4b1805b3615acd9b7f3bae05c3585712e0d2aa50ae849a2d6f0d11c23c0358e757bae219c5f5271b95e04f1779f96ce978689be5c6780b4800]
private def sub_c_0_1 : List Nat := [0x5f213c0029603606c0049d56c1fc0d800130ed8533c70360403c07a99c0b46204f2d2d19020936f0d10d6010000e09a71ae40800027bb61300403c0a678e1ea670c46300b4b4b8269cf00d735e6f0b88fb8d05de4e4f213c, 0xa28aeae12c770c0d43f8c447e5a4dc11c3a97b1a8209358409af36c3ec638ee32f79449cc700093a49c938008f0770ee0005631f50480000a4708e000562fa8dc00056d448dc169000ded8b8f0188001a23803581fc0001e, 0x147666a324220028ed1351483c00010614121e38a65c9091c53460b2639578ea6f6e50ee44119cb80c700006a0ed909dc000681a7810614121e38a609ed21720598353626cceeb7f702e1ac2b89706942b5a542840dd15, 0xb8170d615c4b834a0242b5a542845301b574b90c70ed41eb80d61db4d4e181a8c47005a508a3f370990ea29c6a26380020f1da0421230a78e1660d0489b1366775c0b7eabc7537b72a0d54e31f4228fd3226a000aca7e264, 0x421238a68cc29e3859090299c30356f6a016f3252b056d6db3c19ca00005bf9b1366775c0b86b0ae22bab84ad68a37b552b56925c1a56a400830a1da311701da3a67024f2800000421238a68cc29e38599b1366775bf, 0x514b4e9a535a6d02d742f66274fcc8a20402be535000562ff97c800a794f97b000a74b65740000f0554752de5b20000f2f65a6002dfcd89b33bae05c3584ad68a5c45757096ad243806f54528a000aee4ba8a00007974287, 0x3b43116f3252b63399eb3c270a00001a031c0421238a720d1a0d30a78e165ce4d89b33badfdc0b86b0ae25c1a501215ad2a1422980dd145757096ad24a56a4107a8055e9a9bdb615bca1d928352b0556992dba663399e125, 0x514a28002bb9cca280051da26985308004d4bb49c13a67c9a8001f63f0da13500095944d18a3100004212346614f1c2cc1a090299c518e4d5131c30350feded401ac6bc7d8ca32f5e24e0adb3c31c001bd84878e29970350, 0x31e69c8ec4723a001a82df0eef50002b6a251e08995f61ef4c002db67833de80000b2349cbbc20012755b1b776a001af1f63f0cbd789382b6cf1d0000020c29e3859b7f3626cceeb8170d612b5a297115d5c25ab49133261, 0x88b1710e1eb87a3240000600800e89005a62de134a747e663cb71487fc35a098c91671185980056eac9bc1f7a03280f3214876ff80000300c010b61788b0fcc00003230684c7bdf000add591f78b3110f321487663c00006, 0x8f144802005006e94882ed5b63e85d3626e0f406798532689c5cb9b6f0dd5942323ef4c5bd19a7a6f50d88b32004046e8ae18b282220d62d85ba098b30000180253123ade0fbbdf856418650b4166326239781660015bab2, 0xaebf0a400093aad88807c36e2cca40b3000521bc35e31e95db838a3f0520003786bc7dc9c1f66f4cbd7705831e000a437a72e0e92b8cf688ba4d68a65f85200027f0fe6b09c2575c0e286793a67c5200051399b4755b4ac, 0x19e15d8a2fc35a0e0003a5736e012bb8a072bf185d43a9b582b6d44a8b51aa3d48a9352aa5d4c5b4b7c8faf15e87e09c32e2900024eab60f8f08db8b314e5203f8564aed79c51f63f00e5820b300029dbd397070d11c01ad, 0x840628d0c4425c00001d6dac0794103c80400000191825d0808c0003f02f5b33fe0009fcd634c5c095c67b8a6c4e58fc2ed2ac4e99f1eb000d35bd36072e0e92b9f9698e017719335abb5aa95631e000539480acde9cb838, 0x2004046e8ae18b282220d62d85ba098ae00133656478a274768900400a00dff257464e6c882ed6cc4e09d0bc5e2d099432106cb696fae960c448d88faac04b8801011ba2b862ca0888358b616e82662800003adb5808c020, 0x69a1f0883a57842cc1c18f3347adcdb8046495dc53fe6c4dc0c298a3ec64dbab6f5c03ac7d0b964eb858d5310b06c5979387a0f4c8e8ae7bf0ac7d9061942d072c2988f28cda1781ad46464ba70960e00051200801401d31, 0x560d4daf193314001b10dd328db47d000706d88fd8dd000bf1a403c1920001ad7818a00298d4eac15b6c4da2add5deb8576ae35d2b95731680003e07b6a82cc0049d99b44e8ecac8f00095b0060094495908036ed69a3b17, 0x3f6d897893d67af40ab18a6f0d4cd61e50007ec9d2f131400067856358b807d000076de83e0b36a8ac1a991aa862d062afb1923e8d69aa314684d885a2425657a33923e324002ef660164d88000f8d51ca2b03420003e354, 0x5e8001c53703f68c800256222c7d749eb14edc1820bb3d6000fd9f86cc7ac0003b0b0164f2b7a60e2cc2c0000760d4298596fe7940003b342de82c0580000edc503c4acc2dc30a70b0c18f28776a81600037a06ae183bb61, 0x5b4bb05b8380003242c83b6b43e82c1a173750ea6d60adb68abe0b47154cabe8c507895a99d7e70d5ea9ad7fa6d6029c581a7360ac1d843d63329d57bb0d622c3858000e292b386642b68f5b1d5e8d85989543d6001190bc, 0xd859895460e001c52566428c8fd8bc5e2c749e911620c7c9d1eb000686c29b70014ea9dd7bb0d4f6c3d3fb102dc6636234200053035af0c32a18b40b00024eab636e0e01d8c90b2161be3624ac7edb0b310f8e183b954, 0x3f47ed82b42000e95ad37a7140f12b30c718e1aa1d4dac1626be0b4a655f462d7aa675fa9ad7fa6d6029c581a7360ac1d84342c856d1eb60e3458e911638c7cd6342342001a11f865c4e890af568400182af13264e997342, 0xe95ad03c4acc32a1d4dac15b6c4d7c1694cabe8c5af54cebf535aff4dac0538b034e6c1583b086dd753427a0cc5e9b1f222c74688d272ed08003d3272cd8fb9f860af4c003315ea6c49d1f766cf4c0013d278bd5e8000, 0xb18316c758fb2364eca5950304f17aaf3304060003311a49f98ed96030f4088b1c620484912f50300016e2ea27365d9b0b73eec15e80006195b6b03d022233d7537d6f165c758b768adbd828180300018a3102424897abd0, 0xa722d2bd5a2af95f6bf57fb01606c1583b086dd75313606c1513191030d55a40ee560c7477b6d3f02e98fbd0000685a137c6900605305a6624f17993660eddda19aa030000d0b426f8d21d2b5a61950ea6d60adb626c50b4, 0xa654ce9ad36a714e45a57ab086dd89ada5d4f41a111f5ea685e9b542b43bd8e911638c4090b420006840c1fa342001aab487a6685a13420003b95831d1de2f1b6b53326f4c00058611626b6d606b5536a1d32a674d69b538, 0xa6b4da9c539b45596b3567ad15a6b531d63844467adc5d54e86656c26d5ac5b9f47becd913b6f66e565ef80030655d9bb5e44ef7c0019335acb8909225eaf4000058611536d1589ac15b6a1b5aaf95f6bf57fb01606c1583, 0x35b0040035a2b44f1aa37f560d4dca01502a001a103c6f81680c3316c25680c0000b0d092b348802c0d828b7322b7da1000684959be3480b0685e83df2203496d2ea26c2f198c01000959be308b135b6b035aa9b50e99533, 0x242ac16e36f1de2ed8e818000d081e37c0b4d202c308a9b68ac4d60adb50dad57cafb5fabfd80b0360ac1d32a674d69b538a722d177b03030898fa370af5610dbb135d46a80ac011dec7488b1c6204840a8006a8ac1a9b94, 0x36eb7d751aa3223bd8e91163864cd6b6302a0006656c16f5acdb800611536d1589ac15b6a1b5aaf95f6bf57fb01606c1583a654ce9ad36a714e45a018804ba8883dfaf5610db818000f4c77b6f63a2ee010003266b59735e, 0x65cd08000d21a2e5cdb80014c1dd865a9a87536b6d89b476a2d25a7b4b698d08005d4ca053077a62c32d4d6db1368ad1da8b4969ed2da6030001ad05861150eb0589b45596b3567ad15a6b5342078d21be05a02a68600818, 0x62e2f18458968e3bdcbb621a2cc4c12f58087d5c33774aed09a6342000d75a134c3f00dd80c04000c5c5e308b124416fada68e3bda6b5a23ebc57a9916ba6a9be3971a2d09a61f87fcc053f8376ceb845dbdf00064c90811, 0x6f8e5db12f53eae19bba570220440035d0227e01cb015ea001a638002204400317178c22c49105beb69a38ef69ad69efafc690d0869331304bc57ac063eb011bd1f94aed9da638032615580855000e192bb8063e33e03000, 0x76a0e00a815000055a3b1769a4400c0ef74a6856d2df36e155b03706065205e9914aec1da43863ea0540034c7006b0a400062ed1c779b7611624882df5b4d35ad0bc60e15408af55d215dc014806e154000cf172d997a800, 0x8f04488900056d4487b8f7000c22c4b4d62eb7c1c055178154002df5b4d35ad331304b7808855698e00d685763cba48885500095dbd38a072ba45c8ce6cc154003036c0dc0a41914aed21c31f50700005e3036e08980c000, 0x889795364dd4e8002c4d60a9a476b6afc4e1112f44209083649ab429aa9a66b2914e8000018060089a53a4624d20000200648ad08004cd1b2364002b7860bf0002b1824bd4004aca2697cdb80056c614c28008f0660cc000, 0xb656ceda5b7b70c5c7bb4d68e61c890383314fcc28bc15ccc4c12de0226a8dbb55690c79189f5176445b3b381a0de916a57698e00c98575da5993a1185ea3641c000adb536ee5e6bcf1cd7a800b135b6b02f54e97aef6a3c, 0xb49696d35a7b50d340adaa0ab4ead58386a2beeabd58ab356981a7406e01da636a32601c002fa60264d3a000611626b6d6076ad6aa6d43a654ce9ad36a714e42ad3aa774f5d2da3b49696d35a7b516aad5dacb5d6bed85b1, 0xde9b03974aed31c019324215d76818000ed5a6b1702a01c68b7a6c0e5d2b85a698b91e8007000c5dd2b47342060038e960eb680380074ad1cd0b08b135b6b03b56b5536a1d32a674d69b538a7353ea9553aa9556ab5a3, 0x70156c4d6dac1536a1b1768ee940ab5a30a474571135c0be8c3811026c787c91825c174cd42b19574472ca30ba000030e51ca000030ca194002f45e4888668005120ba1740019335848597113000ad889855000ad8cd038, 0x7140f09eade0ba001d281576ad69a3b1769a68584543a9b582b6d89af9662bed99afd66abfd9bb01672c0d9db0567ac1d9f00eb71752eb1d3686c2da0b0832c0c1484aee282eb036e07d40380076ad340c1484aee281ca11, 0x358489971180000f02d37c8080002c308b12cc42eaf360e6089b2de6eed0c1e3486f804def8003f4e281e2565c8b78f5d7aa755ec8f9a100016177b036e08982eb31230bac1e05a6f8460000d163a4458e3102424600013c, 0x2acb7daa0e901a0018e308a862ec88b144ae7dda2b3766c60cab2f36a647c06adf01a0002c05d304bcdef80063ac7088b1c00016184589adb581ad54da874ca99d35a6d4e29c8b4230685efc045c8bad6f0d163a4458e193, 0x7a6c1c9b3516ee6a82e8005b54e80680002aed403858230de9b03973f40359885d7bebcd6f30726c0f1c9b436906a803800230d81bd1fa72e161d2c044fcb9175ade7a0e4d8e3df01ac54fca5766ed118a13b172bcd9b11f, 0xa9b772f35e75e6bf04a3b31aecd8b6bee92818030000b44fca4c07266c000030720e4002560d71ae00158cf25e60028ed1310620c0049d56c3d87b0002b4b7177af31df009e995463a8985db6b23000200b312b4b7177af3, 0x6f6a6a9d390cd8b6df07dcf804208400020da41bdb13534ec40d7e4f82f21688bef701f03e00168ab68310e42920340d000ac67bc0600001818831001626a69a7be0761ef9d8000aca333df000018d39a700020ed156d, 0x4f0cc138005630d045000114239dd8840012741e83d000d20de8a6611626b6860108106ed8d786225c300005771906b800106bbcc9b486f86b5af1bdb455b6b03aa7c235c1f50c53a71c42336863740b6ded97725145884, 0x62140394d40a0002d1589ac150c34deebc3281e403d0c00025612907c0028e94305c00041b4837a299845a2b13582a6d430c17a6f0069bdd7865003d10809cec40d07cfcaee0270015b6865105757084523c05cbcdddac4, 0xb45626b68156b4b71778ef804f4cc2b1d638899a28bb2223d8c99ad37ac0980b6b6bec41af36306e20c681b7354b7ebdd7a9bc09cae02e07cbd42806208376e6a827001626b054d0c0e981e91d0a0669f905000168ac4d6d, 0x4e002dc588b0ec22a1d4eadb68abe5aca655f6d7533afd6be9ad7fb614dac05b1a71606d9539b056ce9dd83b694f6dbd40b0d506c25420a000077b1d63844490b1006e001da80714c0f1a437c8090042e91850cc22a18b4, 0xa6d6c6d3d38b656a29cdb3b6803413b4762e3bd6e2ea2b43a6d55b7b576e065db96636f05b5bd606d455836a6a064c1380076a01c5303c690df2024010ba46184543169626b054d02a09c1baea64a7e9819f4af55ec281aa, 0xa874ca99d35a6d4e29c8b401a6088fadfaf75e89bb7c06ed51e98ee560c0d82b1d6a62d8ca36d06e00077837638bbde8037000d1d8b8ef0a000003bb56b429984543a9b582b6d89b456b2d1d32b5d69299dafb4b4d6d85a6, 0x9b09915a825a2a09400478a243d442000a3b33544883000cf09d37d6926a83000035a488c9b2e0ba0003e3476a8325580596a6e50d6037000ada8908004e0000abb500e09d722eb5bc1401b85800e00186589adb581ad54d, 0x1a6f33a623049c9f918000a44268692524fe178ca1cb3509f800bd68f27993f0004d5a12699ac4a40049d27e460000590762382289612e3d6f308e000aee848f5000164228961ae25c004d804b364318659dd48047000, 0x5753ba43d27258999751b4000aee30aea000ad8da1b400143108883390ad68fa8951c8d959ac4000aca7cab3000ad4ec1c8a40b1691dc159571294ad2a3ca24002b2a32760005128f0acce4000562ee8a1800bd17925013f, 0x27ce99e45ee4da001088834fee7130ade27acc41c13f36835e504d53d09b4002115c86a841a7f7389856f13dbc250d3826da186d28b4d84c8af55aa44a426d00027f67a559a0a56718b128ad14488b19639d8b85364da51e, 0x27acc4fdb62464174300565c03399627f67ae71309853d6e19c603874a09dad3546a620c7595663ac5570b415db4c8420b644f4cdb2375a6a6aa9b3495f54e108d39a74594471184db772f39b49aa460002de2ca959c326d, 0x6cc89cd08000ee3a56d2df23e460000155bcb91da80706ed681d8c97141652b13d662e31c32323f6d882e8600ac9fd7039c19ccb08c531a641de99b06a694d45a5363434e29c8c9000055722de76a01c1b83b7143242ca56, 0xaf702ebcd6dadf5deb8576ae35d6b95730100016f137a744e9a02e474ae6d973393f07d8d53706eadbd8257b0ba29ebcb505c15dc75d766574c85a533a6b4da05d6faeb5c2b9d71ae46d0002da5d8bc85b1f514e159b8304, 0xbbd77ef30aa3d7281072108a49b40049d99aa04f5800930a2c72c94856620cf8aa9482a8005dc3346680031a7a83acda0005bc4e89b9a1680b91d2d3a368158d6a7f5c0bb5ce0ce3f07d9963756cf4c8045336bb4d4d5536, 0x23b11107210506b6a5094fbc7149f994f000b6af2c4441c8425f2da00128681a0e4d91116d000422c5da38d63d6e98550670cb455381c856aa04109e6a40ace8fa36506002892835020015dc854e0002890d61ac000cd11d, 0xbbf16c5500004ef22288452a53615ad150ce2aa5d9eb15400222deabbc5c250c511ad744b616c00000c030042d85e20816c0006698bb4715c47536c4429e83941dea522a8622d00bc653c0000400ca8550800334c5da38ae, 0x3ec6a9b836f0ba6d05500076a01c1bb8a02ab79720c968ec5c8c38626ede82c948274d69a680861a685a003874a09c2b1ad4c29fc672ed738cb1879f83ec155b83756dec10c291d15c6d0c399a29f795360342d8864555de, 0x78001da80706e0556f0c9154df1cbb620b25209d1f865cbb42b056000ed464b4d02ab797200706e2a92bb4c35a175c03600b22a8000155c8b7864b4762e461dab4d00e0ddad37a714164a413a70c4dc0430d154cb99c9f8, 0x5da7d9b78344da082421350820c5e5811000018f9041001626b054dbca9b02083479177aefc5b0680012bb8a072c1ab6d89ac1536a1d32a674d69b40b01ad88089f860ec05130110007e180a263eac1dc30aa0000ec1e38a, 0xac1534c391223a66818c8404179c1a000adb582a69350820c5e5831000521dab4d4aee281cb06adb626b035aa9b50e99533a6b4da0580d154dc0c2a1162ed1c1c3a5358b817d1872240453091d15c668970f963c47d89138, 0x34f786738aa001534105e70400001d83a69a0540000776a0dc2b03c14c09c0a8590220440003876ad698bb4d29095d08b8a072c1aa1d4dac15b6c4d32a674d69b40b01a2a9b81850220d16fafa4e82d8c9b66022002c4d6d, 0x2a8ba47c8aa0e53c03486276601c0054da86548728727581c800027bb97a2f23c81ae3244b0aa00144c0e81d00009c8903130f626b054da860d0cc3931d2551748f9155772f45e479035c648960680015946319200242420, 0xe634d51b801a001dab5a00e09c1bba50ac2981e34762ed3408b7a6c0e5d168154ae614fc85a5c24697db4c71ae0177018a87536b058930e64c2b9ad4c34c97698f6914ccb3535a6d02c069120620801a01d462e11420e9, 0x4ccd1108a3f4709a930ce39c97940680031c04212346614f1c2cc1a9b1366775bfb8170d615c4b834a0242b5a542845301ba28aeae12d5a494adc30354621fdbda384d4a29af3917407d8fc3726cedc10190232cbe5a82d3, 0x36e094002bba0e0c4002b298e09c002b17f608000018adac258303b0b0074003907189580c00003cc000880031c04212346834c29e3859738122dfcd89b33bae05c3584ad68a5c45757096ad24b834ac068776f6e5126c41, 0xb834ac18aea520519d2831001334958340000420d30a78e1642442406ae183bb951073626cceeb816fd4e0a6022bc5b081d03770d612b5a297115d5c25ab4928aac7b834ac12a64bda08100a036e009caaa903facb418b68, 0x9b33bae05c3584ad68a5c45757096ad2406ae183ba6b72abc54e08327acf4ab2ed67899812834062985b420642689c138310006826c5bf9b33bae05c3584ad68a5c45757096ad24020c29e3859834e559e95667899841c24, 0x5385593233e0464942b1b838a168002b17ce1580029604608c001581dab781e0009b1366775bfb8170d615c4b834a00830a090ad6953c71422980daba32cdb0faa20402be41b80001a63808424614f1c2cc1a09029adfcd8, 0xb834acd605a5143e91c2de5c8d309283766216800010614b80c742478e1202c8316f61ddc323101ad1a0d4d89b33badfdc0b86b0ae25c1a50ad6950a114c06e8ad1457570963a6a6985a41bb316cf738fab6c44ebb41e396, 0x1a639a341a14d3626cceeb816fc2d3800c4a71af9f65dad989d0375bcbc58b8bd0b40026c4d99dd702dfa1147e9903100031c0421230a78e1202c8316f61ddc323168c29adfcd89b33bae05c3584ad68a5c45757096ad24, 0x8341205318e01a0c5bd87770c1690788372cd7c390aa7005207d0375c8cc49280d0007d89d2ed154001853c70b2120532de5e23e8fab803ecff9b30620e4001bdb170f81dccb36c0c400008424614f1c24059062dec3bb86, 0x20c29e3859834cf42438106adf9bcc249b1366775c0b7e0c4d62e0688d2475a9c1065582d3155da09db40270013626cceeb816fccaa0642609c13800614121e38a61f4b90d505a000de19e1560620000842468cc29e3859, 0x340041853c70b21221241a01ae041ab860eed840eb4673829adfcd89b33bae05c3584ad68a5c45757096ad244d64f4088273143256db3c19c998d632104ad4d69996464ba07540b50f4da99535a660940051da268cc64800, 0x356e50ac1575e2cfcfd9aa69e09400010614121e38a68341661234601ae041ab866fc1dc12ade5e29adc53828983a876b135c06a8edb4e01a00008424614f1c24059834035c083570cde412b8a8985616d8ed1d6c9012800, 0x3d62c8c00003d648890007125616d8ec1dac943d800614f1c2437a76e1f1c40356fe794532de5e29adc1b891983b589adb5c00941380052c094128006c2de9bf87b72ae0cd534869e09490b54660658128006f4d85bd9db, 0xb1f6383011a000180660ea6c4180001a0020c296984878e29808dbf9b1366775c0b86b095ad14b88aeae12d5a4970695ae450f4cac65332314d69b40b5d14e9b111f2ca6dc303494dc99c64a389c6baa725e72d09a430000, 0x3cad841ab7f14c09c3da6b2343b16dae03145609131f6c4b90660270006800830a01ade9dbbc70f8e200e912090298f28270f69ac08d9127b6fe6c4d99dd702e1ac2b88aeae12b5a289341ab7f70ad15bc8c662cc84edad3, 0x70adfc13b94356b8066b200f69ac302f104e000d0010614b4c0e91278e120f283576e3183e0a6b7f3626cceeb8170d615c45757095ad1449a9ac9e8110c1646c758f0c0001c1b2419e1ec00010614f1c06b7a0f8121dbb88, 0x1a4cfca7800020c28243c714cbc406b7a0f89ac29b7f3ea8c4f2ade04f3626cceeb816fc5d2ed6c633d9f957306e1d9f23f2349b89592e000aca7412b00147666a602340000830a78e035bd07c76e1205337968ae201a9e5, 0xf8edc0ddbf9b1366775c0b86b095ad14b88aeae12d5a4970695a6b0a6795bfa313ead94972db29e8fcfc2386c65b1afa6a40498533a799c87b8151780540015bbfc2f000006cd89b33bae05bf2349b89596c000e1d91157, 0x90f1c532f16f41f2e1ac2b89706942b5a542840dd15a28aeae12c76fe0d5bdb4736013da7969370472f612e41249c9333b65ace8922262d8cdee59f631c0023c12624c00158bda25c0000830a090f1c532f15bc09c06b7a, 0x78e1f024053198decee03563e33c7637831e0000682a7060418504878e2996f0276f41f1dbcd89b33bae05bf4228fcc7053198dedca9dc06a5b189b941d8b6d7002531c000d05bf9b1366775c004e8fd0880d054e0c0830a, 0x2b0489a41c5000e0d853c76f41f0240a631c0d5bf98f5c8c94d53492446b56db781d86840037b68ee1cd82e469034876b2231c0000830a78e035bd07c0902996f02a706638c7b7f06adeda3b871a46c1913481da0a80030a, 0x650445268005771011a00095944d44233000008032344260015dc39412001e3adb5c056090b5e36264cf9000a2630861000b7f3626cceeb8009c0800d0546851fa11706c29e3b7a0f8edc2437f0a6e54b63947a43b16dae0, 0xb86b0ae25c1a501215ad2a1422980dd145757096ad24a2ab1e88ad4a56e41c19a14228fce28356f6d1c299b05c8d2027b4f1a45a4dc5ec0ac118958c24c27c87f0ed412e4509a331d48d0ffa4d1ca1180032749a93400326, 0x47e5b0e2800614121e39e5360d1cf900008c09c0830a78e035bd07c0916fe6c4d99dd702e1ac256b452e22bab84b56925c1a5633ee30fe6f0e5108a383ca349049c50000a81381001ade9db8c6614f1c3e4d89b33badfdc0, 0x56cac68d518100230503e7a327115a3eaa542844000008c0a80830a78e035bd07c76e120f937b72a0d49e9dc6fe6a9a18602446b59e20900009c0830a78e035bd07c76e120534d89b33bae05bf38ab90f93957286b5a2211, 0x78e2845301ba2d4515d5c25ab4915ed1558f4ace2a8f1d8c5904ae409e3f876b553b6ed4dc0802397b0460560de71011a3810cf94969168471d86f086000addf5a38000010031cc3880015bbe8118002892bb56401401c9d, 0x7087100013a614f1dbd07c09014cf2b7f70e4dcabb3b25a0002302a020c29e380d6f41f0240a610cb6d7013a244b90c7b7f06aded910d210c000d004605409c0800d6f4ede6c4d99dd6fee05c3585712e0d286141215ad2a, 0xb7f702e1ac2b89706942b5a542840dd15a28aeae12c76f6e55b0a6b06a37408b696fe3b501b945f29b90818d95c6e0cc998166d2ccb198000a58598b3001274cc999000c29e3b7a0f81216d93a25adedb08351bac7cac0ea, 0x172db98b1963300004304605409c0830a78e035bd07c76e120534d89b33bae05bf5c8710cc0533ca4b5bfaed4624dc5d3396c4da476a2770ed7d1f96c2d80000800d0541184330a090f1c532e438813dbd07c76f3626ccee, 0xa50041853c701ade83e02a08c218cc36156b4a93584814206c532ba6d280d7ca206f60d5bfbb772a89c5cb6b62c770c98600c00023c4ac4b0664002960881100030a78ede83e3b709014cf292d6fed1d7693765a7d5b4a27, 0x20c29e380d6f41f1dbcd89b33badfdc0b86b0ae25c1a501215ad2a1422980dd15a28aeae12c7330dedcab614d60d46e8116d2dfd01af94200801184495c66495a110c0bb41e122688034004d89b33badfdc0b86b0ae25c1, 0x1a0ed9110a22013d702db04606e8aac7b834a1bdb817001f0781ab6acd349096961e2007b82a0740015bbbc0540000800d046c29e383b76e1f1c4027000a581d0230000418502a2d80356dae02440340016c10c11815027, 0x834e4c2300001a041853c70b26c59d9f72aad79c99ab76ee4823000020c28243c714cb816d9225c80341d93a6444418f93707414c6932d3ead88ac17d0740026c2b5a280418504878e299725bf9b33bae05c35857115d5c2, 0x3a86e030000b7f3626cceeb80ad68a51558146e92ac85854aae25c108c0000830a5c0b6c0682378e0ec240a6244b901d34869c560be93908c14dbdb810f9068d5b606bc7dc1d00002003411b0a78e0ec240466f6e043b87c, 0xbcc4e4fb96c336cfd9db6d27c9e501a1f942180002b17ac66c005123365b0003a273eabc9580052c1943280056526443000020c29e380d0773626cceeb7f702e1ac2b897069404856b4a8508a6036ae9bd8c40ee1f1a91e0, 0x6141215ad2a78e2845301b574780ea1b810c000d0010614f1c240a6074b79a42e001a08da71db0c016429dbf9b1366775c038c6f178adb07606d5ad15a2970d615c457570963b607261dd19b477102194e0655244acbe856, 0x1a0edbd85909014dc9a3314c0e978adbb7f3626cceeb8170d612b5a297115d5c25ab49288ad4b834ad1b9393f07159fb6351a98533a793ff391239c6000aee7d1c5000079729b10013626cceeb7f702e1ac2b8970694010, 0xa654cc5304fa694d69b537816ba1b0060074bc56f4d8a2d6fe6cceeb8170d612b5a297115d5c25ab4915ed115a970695b136368c40c9c66445f47ba9038a8d5049ff43e3a07400056f0d50f80056c8ad0480004e041853c7, 0x91e3a0001a0020c29e380d076d1c430276f6165b00480a6e4c3002371c6c69953314c13e9a535a6d4de0583a5e2b79702db5d0c4c74231032484e333f6443480c80034009c0830a78e0341db7b0b212029b9346608dc71b1, 0x6e00289141282000d0010614121e38a609e0e9702db04e0341183b9b1366775bfb8170d615c4b834a15ad2a14206e8ad1457570963b7b68ee2029859726d800cb56326484cb169676db4dc29c2397b0970e827c064002b1, 0x6d4d14dc29c5217b24e0190006800830a78e1200c87704e1805304f074bc57000d0460ee6c4d99dd6fee05c3585712e0d2856b4a85081ba2b4515d5c258ed58edb4d10c5a5a19b83ea0dc8e5ec6ba4b82b0530cecc474141, 0x62ec88ed1d3272d4a4f2906bc6b0d6b3f06e0000830a090f1c5303a5e2b797002701a08c1dcd89b33badfdc0b86b0ae25c1a50ad6950a10374515d5c25ab4929584609e1800c87706e3c18bb2210c7e1a1b523ea76ce0169, 0x1a08c1d87706e119c0c1a726e5cd51ad6a4d985ea260c40dc00027020c28243c70a6165c9846000041853c70901dd700a6074bc40c994b7f3626cceeb8170d615c457570695ab5a297096ad24382b796d82701a0ec782a9, 0xb7f3626cceeb8170d612b5a297115d5c25ab492e0d2b5b6b801d2de5e2064de9c13280ddbdb47710164f90463b474ccbb3f72edb49c9214663a948322637254850f7bec0a80c800020c297004878e2981d2f10326516f027, 0x70ed79b693932ccec1d1f267ee5caa8370000418504878e14c2cb3b08c064138a65c8d586795567e0e800010614f1c0683b6f616411b8868e0641384814c0f075b976466c0692e406e0001381001a08d853c70761205301b, 0x1a08d853c7076065c40276f6165b00373eee1c75b23172d1e6c4d99dd6fee05c3585712e0d28090ad6950a114c06d5d1f23b4e5d8d8ed10842c1d03a000ac5de83a00009c0830a78e0341db7b0b2d80230480a6d1d76837, 0x6c00dcfba2770e3ad8a83a32c1816f2e424a7c99bb972465559d83700004006823614f1c1d81971009dbd8596c00dcfbb871d6c8c76bc20c00000830a78e0341d8276f6165b00373eee1c0c84814c0e9723561da0e800010, 0x834d800c8a6b7f3626cceeb8170d612b5a297115d5c25ab492e0d2ba554a28a8ed078a4107ade5da56d13a0b662cf08d26e074a654e4cf6d68801d0005654201d00003209c0800d046c29e383b090299bdb4771014c2c846, 0x6bc33433b231e00e80001001a08d853c70761201b87708ce040c827834d80301f76bc335768a65bc4e99206700004006823614f1c1d84806e1dc23381032e01a20cd356c543000004e04006823614f1c1d84806e1dc23381, 0x4066598b81517a6557cb6f3df1e475c4310c0014b01502a0000f2fd0ce0001381001a08d853c70761201b87708ce060d03a72ed800c8600ce7dc67b5e0c00001381001a08d853c70761201b87708ce060d3600320e8301f7, 0x703069b001914c7dd768865bc4e9c4b241d61800001061409c0682378e0ec240370ee119c0c1a6c07dc33cd8b7f366775c0b86b095ad14b88aeae12d5a488dc3003a72ee4c0cb8eb834a2950a114c06e958fe19e331b324d, 0xee119c0c1a074e5c432e46ac33c3038001a0001381001a08d853c70761201b87708ce060d03a72ee4db001914c6a9a906070021867b4c5bc494cb33110c000d61ad72e2180006007409c0800d046c29e383b0900dc3b846]
private def sub_c_0_2 : List Nat := [0x944e6b4a647291455c3a0c00023c5122be1180000da2b4516303a0000347b30a78e06d5acd9a2b3bae009659c41013837000adddc8270014d69b019000c28243c70a6165c9810000041853c70902980683b04609c0c837, 0x1aed9853c712c1180dacd2e266c53800006018022b195944d78d31200418590c80c038c5386aa1f46d5c060000ac4433d814e000024aca26ac55b9555bcabca694ca36e8ad12b81dac3185d0f14e38d533bc10c00001806, 0x54c38e872b9a46ad28bd19116281d352e2025fa098e3000aedbdcd6a140b01600075c035db41a2aac29e38590eee556f0ed5b65599f1b767a11919b7b0770900dac414e2c813de11ea5254d99b190001d70420c63d459000, 0xa00e56513562ade8eccd2aacf92f87855e14dbd936af02d185b0c72a1f8afd315100b03506c1c746cb72b87b543c272a68d94395c84e0011e2894aca26ac55bd1d99b2755b2b200a00c3f15f0f05556f06a0d946d5c50f, 0x3b60d699533a680669bc0b5d0c7d89a330366dc09b4e422180642ce58613ae002a56612c162360d54901600001aeba0d155614f1c2c87772ab6cab33e36e0e8e433d46606d672c3b800a94704b0594902714d09c0023c512, 0x72a9ac1a83b465131a32e83b8c4e9faf62aab78768bd5b6b80ab1db358cf48f31d1ec0dc163636fc138160006fad90fb04e00068006bae3b00e8e43b6834c29e38590eedec1dc4c72a5556f0ed5b65599e84667d091a32e0, 0xeb9db30a78f0682cc24058899b0b670eef463b82368ce18fab8a09cb78780601da2e83faed6cc4e067b3e058001703223587d9b3060000d859895b09c000d03ae76d091853c70b306a99533a680669bc0b6d81ddbdb61, 0x672b6c678c8000eb9db30a78e7723b8236f41f1bd8536cac85723253e47d5b48b4000eb9b03b7614f1c3647770a0d43600075cc29e3b600f8edc301e50a6e1dbbb6544cdb5b70160d8001d737b6c20d5133846d4dacfb060, 0x60024e8be17c0000180600870ce64260060015b1402160000200620c418002bb8324280029613e27c001a061c4429d32a8174ca9b533a6a404000530b2e68800005b6b80908e3000eb9db30a78e14db29f55e2da49b92d, 0x5773f8a08005650fca00003b00e8e416976cc29e381b17d7069710ba52758511b8216001d73b6614f1c0d8a1440be485800a21711690be00068299533a68edc6301b614b584f88c0de630d110a7937a4830e121600e508be, 0x614f1c3e3472d206cec00358c280e910621442c018005a8b5688d1ba3c42c002b17d2428002bba38418003ae3b0c5890af12ce13ddb30a78e1f1a39242d2dec803b718c00c85abaa217116897b2144187094028291801800, 0x17405801b6e40200c003ae34003578d32a66ed9853c70f8decf904fa688446902362cd1cb49000a6edc0ddc61da33ee5b9102c8ccaab5f6dcce49c12120200d5acd9a2b3bae0096394b38a0003000addf31400000358b3b6, 0x76cc29e39e506a9adca37f626e0cd52e469e33c71949000eb9853c78eede5a29e506ae51901ab222b805a000340eb9db30a78e7723b82362cc8526d32a66de9983b70f8dec29b65168321c1b903e463827b48a6838c67dcb, 0x461b0003ae614f1c1a9378eec941186c000eb99836076cc29e38162aeb6c768ec5bcb9001ae8a7447da183526f1dd9282302c001d73b6614f1db007c76ecc0362e80062d0119496f6e1c29b656fe899b6b6e02c058003ae, 0x78e0b1b03b70f8058361498eee24f2a6b02c001d730a78ed803e3b70462d0f285370ed951336d6dc7d8a48006f6d8535b941bad20d69976a62d0003b66c0edd9830a2aeb6d768ba1d8b79720033294e88f86c6927e1c4b25, 0x3a8284dc108000eb8a4bb613ef1c3f1111ec4201507e0011e28907e0fc001e384814c524000072d201c002de5e22dc5a0003f0e01a219335ad583600075cc29e39e5076de85a07c058000d03aea654ce9a019a6f02ddb30a, 0x9d657c003ae7f0125d814d000ed9720cf06e7601d30a5c0325e381bb881fae0abaa237093da54298afc85d2ca5c754511b81440015dced29800006bae3b00e8e43b6614f1c0dac3b881fae0aba59344694d2c57e4196352e, 0x36eed9853c76f61f03bb810361b176b5e6d4898fab31686e10c89392743257235616833c03b205c06ac0a91e61e3d81b9d8211430511cf494b4a8f51b29a57cb72d50d800256513956ac687ab8b914884d9cd7d25b8002bb, 0x565418e180056542cb880075ced9853c70581b0b8877710d1dc3bb76f4e5cfb9f26dad58cb06c000040b8bb72e2001c4b853eada9b5a272e2001d73b6058c29e3b7b0ee1f1c9b7a72e1b1a41aa6a4d40c99ad6bc1b0003ae, 0x2aacfd30a3358692a862d110d358d25e38e85c4e31527be2180051d2287180000d75c680ec03a390b0e862d2a3caea93d1b5a25559fa61466ed80d86a1c221950ba72e2571319c510c000d01c338a518e2800565180e2800, 0x46606c5d8f606ed90ec01469c324435c40fcaeae11a43980acf7178028000a0cd64f2730003aeb88aeae15c1a467601d1c82aacfd30a3376cc29e381b1c2a901551ba4828132d2e38a284b195c25c6900000d340761bd139, 0xaee1e1ef000aee7e9ee0000341d1c8955701672c5a1949544dd4ba67580000d406c29e381b56b3668aceeb802590bace34874c002b77f4690003ae76cc29723c70ee795c43b76f47dd769390a6cecaab3f19eb8130b47, 0x38a70d0b95c38c51830bc82d779a39886000a583086100068006a03a654ce9a01b614692f45eebda85dd79ef1e4824003ae01a761db30a5c0bb5bd23378e1dc0d896116090f70693de3c8431780557644300093b334790f2, 0x4560015949643e0028925b4160028e92a254001d700d340ed80b3b76f47dce99d83ac0e9853c70ee795a39975c8bb49c8536765559f8cf5c09845ea034674ca99d340334dc0d886412b0d205c4574b2688d2c57e9a106906, 0x3eebb5af36d272898cba0332cced7215517acfd91a6119eb800a31b3c074cec03a3ac2186492a69c714d59bc4c467c61a0b6fc87d15a285168d45597194f350f981400144c558ab001275412350011e2562284500015942a, 0x6a218001a075d4ca99d340334dc0b06c816ed9853c70eeba00a37b4d6e501a83b3b8e0d89b206f4dfc5d9aa222eddafb4e5c06ac0a000340eba99533a680669bc0b02c1b17423376cc29e387725679429b8868ee1ddbb7a, 0x3c0ed9853c7036b18b71062168dc003ae76cc29e3b7b0eee05c022b5bcb90adb3146a3358a9ab698768cb3524560018a2db2448d4000f0456c891580075cc29e38ed70e1dc78010646e0466a2b000eb9853c776e1f1c4385, 0x3ac0e86491a6f6de93119f470914f99f3000760649ad43f1c85121339e92a6bc74542914001d83ac0e8e2a624707cd1ccd794e1051f800340a84a944b43282262239000de940a8b94735cb89f33e60024ea5a47000006bae, 0x234de8fbd32a674d00cd37350368f995f47efe1230005770f91f8003d47ccf9800036c2815a4a2f07cc005131b4368000c9234de9db30a3eebb49cb7b47e718f99c3516914d45e38ea84da14e43500026bca7082914001d8, 0x272469132056621396f33f168310780cf646b80d69ab69c324fab4323c781878f606e7608450c46e918eea473d40ad25258054fe00a0005772d92c0002befe0d141f48e0015b1dd3ba000d03b619e0dcec0c9614b81bd8f0, 0x6f0ec1d651c6fd0f88600076d700ed6887ddaf0cf704335918f068edb4cb06c000eb9db30a78e0502cc248d00ede88778989ac0a00034005a99533a680669bbb6036c283612b028219bd3d1020dedc0a2b3eebb5af36a, 0x460624d321da5d3bcea1a2a3696d5228e37f254c4800036c284fa1d2f08740051d4608c0002d5466a90a0a6000003561ad2a1897c0000d3b00e8e424657570a88d1b4b54a5685ca59347d2d8009577252d00017d49e8f246, 0x614de5dbc686f51ddc138178e0403b9f25c8d21a706c1d43499198e3eebb4ab32f176c6d010ed5c08cc3384f68e14dbf10071e7604303a3e68dd2d9c8a3d7092fd244c08a0c486c000780ec1d669c6f1a4233b842f92fdc1, 0x7021b1bd053020bc43b98e3e47dda42ed2aa62436000674cecc1989000eb806bb6614f1dbcbb7036e09c7c778d0e05bd0100ee638f91f75c813da42ed1d49340a15665e808362b59b3456775c012cb390b1a40d8001d73b6, 0x56f4053380075c5bc408a62927601d1c84c696e8f5c24bf4916a89c39c99133000576fd5320003b0759850884148c13180056500d1800052c22044000292c284c0540ae6c08bb483a8001d73826f2ed9853b778f1363bc68, 0x29215dbc8796bcde0fb8547221e1b819440ed81d2b0a5de4e59cafe102299c09d44bcb8da3b4d1a43a468a842a8cb2ec2e25e048ddab2f014c64b7a6656b3668aceeb809c9671c94ce1a432a6e7663c93700056f09d37000, 0x4dd3789e2745e0b759e5d844c65c68a5e6c8d4d7300a5083a58ca6656b3668ad140753bae0272486b3933a7f52979832a822b8f35d520e1b2a0c328005653254180056f165410000d37866927f000b75780bd4e8001d700d, 0x506d95451db69a4f0fa2f051a00006ace6a65517801769aed4e4a885140015bc8e51000006a5e4e499d41800702cf09e26e000eb8069a00a85242bb790f2de18535e3eebbc9cb395fce443c37e730204533a56c0dc103994, 0xa48b55a451f47452d49d0434b7953228237a1551ea3a000ade48a3d00147ae12c14cebcef2a6c47a8ea6ea3a000eb806cd99dd7016729e56b4554285429215c3cb78614d78fbaef272ce57f3910f0298ea2e31a5760772e2, 0x391478770b8b8497d715241388e9a3b4d1d276d8c8650000352dd1eb847601d1c84bf4916ad1148cde09cb5e3eed21cc4de278bc00bb654bc8e9202c9a58afc832729a4a4d4fd046a6694dea6447400006d1eb840e8e425f, 0x67a3bcc1adc0ca000ad3a35de7d113b67520001d70a63a834971a8f001761928ee4dc001d706c6f25243cb820a815dc8878690d79bc37e6142045338f3eebf9779390ca56542b2f40c9b8ea28d5c676131a661a40e92ddd8, 0x3583e97032519ca4800290614edde3b950f8a40003ae76c5242a057126e01bc37d0f2d7dca86c5de89db1b663e8a40001572b4cf03600075cde5c106c2921502b8a66141e5bf378722d783c0657149b947b81728a416eb3c, 0x6a076123461c7069ce13d24913076ae4354c4d7440b032b4dad1db54c001d702368cc28a4bc70eef45c029465e4e19e15b5bcbc54ca9c000b6d768ba532001d730a292f1dc01f65dad79b31585bcbc4782260c4a500030a, 0x6b102c0caa9000681d706552008dc537a68ca494e37b7a2c29e3835728e55b0b90292e71b932f2acb6d76b3c1da3ad6f2875c8c94c1125a642e59cd3354c6a99ab135d02da05b1d03276d69aa6000eb9db30a78e1643bb7b, 0x75c1954839c61408de3949720e29bd346524a71bdb617280d5e8aa65523a876a4d642c4d6dae063e560ed9f65e28985eb6335413c0b196176c7549000340eb8a4ade50eb90ac155a64bb59cd333ec6a9a4b1332876d74011, 0x9b3456775c0486b38e4ab45700015bc7c568001d716540c204531493b098c1d25b39147ae125fa48b544e17a552acc002bb7c6aa4003546343a5530000caa41493b629215c49b806f01e43d35f7147e57793c276cf549000, 0x45aad66cd159dd7013924259cb096280056f36d6100075c7e57793b45aed8532e329224dbc07a0f2be1b00d15c4ae15c800570d309099465cae0003ae01a299719496f01e5be93c5e07d1b19946282e18911f54ced559ab5, 0x12aee42e50005689e3475c2001d71a040c4ecfc8a652e524498814bcb14ec26307496ce451eb8497e922d5138b509e2b36242e18a1bd4c81bcd12a9bee5716f800340a5da3b4c2a86f53206f344aa6fb95c5a800006a5e, 0xb88aeae138d5fced8a48576f01e8ea08114cb513c90b45c418f52c68109e4003ae01a6f57f3b6102298a489e3a09908590658ca7d63c0897a838e8000508805035c2a3cae972d1ba4e98d5ad1454686974ae5000ac6602e9, 0x41698e9209c4c81bcd1469258458a32ea318f38e800007c50a392ea0012b0a11420000348590653eb1d79cbdbdab50003b629215dbc07a3a8d1d4238d5fc1e4635c45757093c84c45cd08f55eb942a4550cf04f2001d700d, 0xca24dbc07a3a8a3da427e0f2e49af8a67327e516aef276ce95c957b96b7db2ae15e0898e8279000eb8d02ef76c5242bdcb40cde0abafe14c1e8ea2976901e46327e6fa204fa20168ee35a628437ab94e82795a9450e42b5, 0x729131c182c6feba1899aa5c833d6dae004a0b0003b6614f1dbd3830f8639c4211572001d72920caed8a485714c24dbc0790f4d7da428f3a8b8d3cb8a64a3b077b146a8649975cb24448177b121769e4003ae76ca48a4857, 0x614f1dbd8770f8de9c33460fe180fc1f56d4180003ae76cc2811bc76f61f1bd346204b803fc1a0eee29402e41882e8cb2ed6bc1389c0fa67c180003ae76c08d853c73ca0b1e8bb70f81801600075ced9853c706a7943ba6b, 0x4229951b2eb5d8001594e55d6000069d8074721088cf4c2b80df9cc5874316951e57549d69000467712922bab84925521cc398000de1d83ac844dfa365d46fc002b2906ba8002612349a9400006dadb8fb102000eb9db023, 0x9d8be4001a0334475794848f66c97a80093b334d91b20017aef6a3cbcf112f2a6c9babc80049d4548a8001a03b00ea99533a680669baeb4c467d05aea30c91550a8b2a43967c4476848951a2ee001334c3186000468ec1d6, 0x3c44b109a2a5ea82d7d2fb30d2917ea8ba3691524aa4bc73596900075d445db01b891290b128b25c914ff87005e69d5fc7a8d66997e80062cbee3ac221ccbec002b290cbec001a06f406ee81a7be0be66bbcb0eabe8002b2, 0x76cc29e38160294ca99d340334de0582c0c014c118596f4edc3e38720489996b4732c65da79f85da4e18b0bc176c442311e3a67601d1c83acd79bf9375c8d7501a1118c8cd7431a5a49a88d1ab5c171976246575446e12ee, 0x39075829b7f69e4dd722110f8d1d1b1e225884d152465eaae90596c4b6618fe1455f6470c69a689c618002b1924bec003ae76cc29e38596f4edc6307c0a6dfd7d2fd1566197d986001446522fd516914ffa7d5fa001d71a0, 0x204658cbb4f3f0d79401d33b00e8e42ed270c585e2e40a689996b5d406844630bb6221196935530cbaccfa0b5d46f0d92e0b8c33d352ec48c96d5d5115dc7f0a2afba0a698c300075c681db023614f1c2cb7a76ed54ec03a, 0x3c4bac0f92c4268a9d4af50045b11a2fb57e470d346b00c000010061f60080029603e07c0019f18610105bb2a0a6c8d32fb3c40025605e0bc001d71a076cc280a532a674d00cd378160b1e382302c1802cb7a0f8e1da3bb7, 0x76c06cdc07005f202382fa27c1c0003ae76cc29e38530b2dfc0d9ab5c0335888465f4bd4b61b89000bcb6000340470c69a689c3ec003ae341444ec1d60754ca99d340334dde3a333f8178a29426aa6ad700cdb8c33d88846, 0x6bebb12d9d8074721232ba00d444eb0c65d607c962133c28a87d96c6aaba0381b53c0c68888f65a4afcffa8b1cb2911a0ab1f6000069d8074721232ba76d4b1fcac912278969000036c2813c0cbdc7880051236a6d4003ae, 0xe03983aa8b2a4d54f02e86344447b2d2750afcae2344722ac38000340eb9db30a02808e99533a680669bc0b058058303c70b2de9db87c68ee1d0890240665c29a266bacb57237f32cd3c9bb161787e1af1d35da4e140186, 0x614f1c0b014a654ce9a019a6f02c16060046165bd3b70f8e1c8134732c65da79f83a67601d0fb08067d3121140614d1335d65ab91bf93762c2f1af2ed270a00c335f5d896ce424657401a889d618c06d099e1454be66b96c, 0xe0ba83a9b87f239906840000eb8069d8074721232bab85445a3bb6614f1cf01b26aaba18d1111ecb495f90658c258f12c3a48925521411cc001d700d4b67601d1c848cc598502f84b22af02c9218245e3075000681d73b6, 0x542a2c55cc400c001d71a076cc29e38160294ca99d340334de0582c0c008c2cb7a76e1f1c390268e658cbb4f3f074cec03a1f61006199f42280c29a266bacb57237f26ec585e35e5da4e1401866bebb12d9c848cae80301b, 0x76cc29e38140460b0300530b2de9bfbb70f8319a3b874224091320332c65daeb2d62cb91a79371787e176b5e3a64e0ec03a390a00c335f5d89192dabaa220187da624161008e18d34d11a5892627c8650404116a8966a234, 0x35631cf20c42885870000eb98514909ef1c4d8a0a367628f2b5b842fa8adc158e2003680057732820000036c2836aa52f00b00000d404c29e381b56b3668aceeb8025967216348050003ae34005a99533a680669bc0b, 0x16a001d700d614f1cf2b472d27c8a481b3dd3544b1ca4e615850000614f1c3e3472d219ca484f76e3183820e432630f5075282a4550cc610000006b0a29206c36ac621441885875000c29e387c29206c160400da5e038070, 0xb2795bd3b70f8319afb92572d1cc71f23ecb9027b4869e19d768ea1a48ccc4a4d2aabc40b00640465876ae002876040205156d8d308b50ea398a082c1ec002ec9ea47e398001693a41d43a8006857ac5006987432872cd7, 0x706166120fb7a21ddcac4c6f8558ac33e204001d70650463d9c1c2468cc29e3859292df1bd8775386b1700ce64a3c0620ed688d403104e5e2cf94c9381f6001d730a78e188c8062000eb832a924fce653cb0a046f1ca4b90, 0x78e06d5acd9a2b3bae009659c724a01860008ccec03a3905e12dd1eb8497cc35242f000119aa45aa738c3186000aee4d186000760eb20651c828b6178000aca6296c0014d00c819000b4dad1db238001d730a78e3d832823, 0x848d187d8357a21de2636172a4096daed1da3ad6f2875c8c94aad3219c2e699b3c24a4700b0196d102cfb2e85ec5c989d3f4025e15a986a2b4518e89620a3dca1ac7b8547a8d89b4346344d800562ff4c680001aed4edb0a, 0x56a0258691c4b747ae11be13886d2702f3e103c0480075c598ec1d676c204a48882d44708e000564f788e0008f144958a2c36c7696aa4839b1fc81000706d18d60fb00068006bae1ece75be06561406c11bc7292e41c1859, 0x726049718cb1ee9358690256b3668aceeb8090c82ace5f850c003ae5deed8532ff1027608e25ba3d7092fad51380beec9ec866408002bb8120bc003ae630b7177bb614cbc09b2ff9bcdf03c25e1a2b8d739e020404a8a35d, 0x172cbdb42f76a465103b1828746e8f1663b00e92f9c8a484718691016eb8dae81228600006d1e17d70688ab59b3456775c0a554ad672c8a1947d5f166000eb806bb6292df03d3786883ec530787086e57813c5b84da6f009, 0x76c5243d07819c2e59fb6a2a6898b500075c50c4dbb62923d9be07a0ca24da237814cbbdb0160358cf97115b5bacf468960000eb87b09b76c525be07a0ca24dbc3441f61e1c20a673ae1cdcaf06dad849e1365deb7113993, 0x5e0d9c6d8d12f0048002266f8e0d9f95b304db5869f716ed118c1942f0001d709b1eced8a4b7c0f419449b786883ed9793b5b8da0a1878708299ce9b95e0d9cad93667ec34d60d15eed49719da024c61ae8b7024001d72dc, 0x6d04ed6e16a02436d9f9ac5eed48bc3671a2b8d911da01346e8f1663b04701d25f391490090003722f19117800056c9127463036c003ae2863d84dbb6292df03d065126de1a20fb14ccbdb413b5deb700917d644c605e194, 0x2f00028dd1e2cc7608e03a4be7229211c00007aaf960001640895912240004d8f66f8cc9b415344e50c000b96dad78ad8ce67e3ec002f05ba2f06d80075c26ddb1491ecdf03d065126d103c3846f0299ce8fb286580fcb2f, 0x34c76804809000c68c69a6000eb8d053aaf65e2bcd7731a000d0532a665e29a58c2315d8be97800068299533a6b4da0597d31b5c2b9d71ae45f40001eaea6340001eade5f4001a02f05f6a8d5c2f00000f55b2fa0000f550, 0xb1c634d330d240024003ae340ed8532ef5b836c9b2ff224580a4b7c0f43ec95878358bdeaf58fabb63804b0d31a768d4b186ba2dc0480075c681be3b62921e8958a65fe448d62f7b1f638b055eababbd6e0db26c3ec9011c, 0x3f289c5db836d454cd633e5eed3eaf58f323576c718d34cc3490009000eb8d009b76c5247b37c0f41e03289370829977adc1b63ed911365ceb8d7f9122c0049a2378256e75afb2f6ce3b804b3b67e6a4a99935ef57ac7d5d, 0x286024778f770edb66f13632881cc9a27630d3dafb2f220a1526b0d2384095acd9a2b3bae024353cb38a9809000ade78953000eb8d009b76c5247b37c0f41e03289370829977adc1b63ed911365cebfc89160688de095809, 0x2783ec003ae0ca26ddb1491262987b2ef5b836c048bc5c66587db326d0494fcb4f012001d72ef76c2996e0bc5c6658a4b7c0f4de0b5197644d3cfd0fb000eb80689b76c29977adc1b6048a48f66f81e8328936881e1c20fb, 0xca24da23786d0408d63836d27e48100075c6804dbb614c5247b37c0f419449812012cc87db9d5eeb88778bc70eda46890272a5659e982278c39c8110a74cae05d320334cc810001dc341ca902000b8d6e9252b4491a7b87, 0xca3d9be09b76c5245307a126de1a20120124097815a70edb5b093c7066b17134f1a26507db32012001d7009136ed8a48f66f81e8328936881e05310244cda8ca3184e82f45d2e36444909e34f2040004dbb62923d9be07a, 0x46eddbc89b0000240909b1ecde07d89b000eb9db4ce29215c3c3621f6001d72b06f2025db14906c1e9b15cc5209f9be8f60000249d06576c5241c89b000c29dbaed6f2d7cfb065000eb978b322921502bb0a22e048003ae, 0x1ec000048125603b07b30a848f1d6d87c25ae547b00001226c813b62924703d0796f2be04d80076c5241cb781f6470003ae1360240930a046f1ca483b7031a23b8100a61ddbf137312b6d76b3944eda0f90cf5c84080009b, 0x72ae003bbd11f6001d70090243d9853796be2a9e389b724df43b93772ace42c92d1f6001d73b62385241b07a0f20e5b15cc0a8df47b000012049a33161ec4e832bb62920e43280075c0247b3781f6c29dbbc70f8e55c39e5, 0x136e54f90593303ec003ae6be0247b30a292f1c4d8656c4169c907772a7c82cae46aadfc641950b4001d73621f6d7dbc8091ecc29e389b0ca14d483956f4dc03b85a32ad442d00075c024090f6614de5af8aa78e3ec29a90, 0x75c6802d0090243d9853796be2a863149022448b03c7136194ac2db5da3b513a875c83ec3b87c2b6f45c30106f4db198b3d5285209b9ac19c64169b51abd63c07d5db1cc3cc680f0000247b30a292168091585b63b5723c7, 0x11c001d71a01daba143c0ba64066998fb000681d730a78ede82cb7b7a2315b0949745105ca5776a6b8169d7632c339191dc1d4ba14397d0b4001d70091ecc29e389b0ca049bcb5f15403dbc344358de83e39570e79407800, 0x2864f8a026f9aa37948de675e4a478c3a9ce3282d0008f12b0788f1000682ed5ecbb9791e44d527ca4426c9027c0000698b428500a18001ecc296981227a5240881bbda081222412045008e000341772f20d72040014b08e, 0x34163c6f00075c1dc4700075c034d00091ecc29e389b01eeddbd0597385240881b0ca049bdb614ac0609e8c57a2cf42d0832acb6d76b3c19c6b0ee2d31f6d89d28076e09847d577406a1d725762fb4e88f9656923244711c, 0x5a637878960abcb806701270c4dc2cbd1702985403626885208e0eb50eb90949da2d462c0018d634c3c9196a000682ae929000eb8048f661426c3280f76ede8d62e078e1642d0777a2e047d0ed4d41fc8e00034163878800, 0x36a6d1e41d82de466ef1304e0501632c336c6e4259be000addeb9b9000aee329b6000034af203614f1c0dab59b3456775c012c85cbabc836a0005b18d6ba04cd30000123d807bb7614f1c2d08e74252408912136195bd1ac, 0x37212c2580016c6358b9da39a001d71a001a0247b30a78e26c07bb76f41659eb310b41ddd0949022448329ac5a763ec7160abcb806701270c4dd18bd1702e700d996406c5da613a4d4bb47d14350eb901055d34cc3c9195e, 0x614f1c2cb314026b1700ce26e8c5db877742f44a4a875c9574e6b0f09660c2580075c68006b0a358b80673b778e1dde881b61e48caf1b4790768b7919bbc4c0baa7028012cec4d99dd7002580001ac29e3859036b19619b6, 0x8e617cdcbe08c469c6548d85a1d02f80052c1d03a0003417c0a948d3720014b05f0be0026685f0be000d05dfbbd148ba80075c6807b30a78e16598a0176e1ddd0949022448d62d3b1f638b055e0360481004b096001d71a0, 0xb2cf59885a0eee84a4811224194d62d3b1f638b055e5c03380938626e8c5e8b9c0366f9b836c40247143ae4aba73587983246579769b43b45bd8bb4c096839085e8bdc501d7ace4de7986b4201f25d42fa9109b2f825800, 0x5da83908175308e98c29e61ad0824219a1f2ee2168330660014b033066000655d11cb28ccd00001ab38c280056ef54c20003404748e8003406683a0000be615b605f0011e0c205f000eb8d000d0123d9853c713603ddbb7a, 0x224194d62d31bc3c4b055e5c03380938626e8c5e8b8173806c258072d2ed41c11c62ed3143ae42749a894aed34cc3cda15e2de17c3a0ae23a0cde41b937c736f2a6c8b612c001a04da734001a0bbc6f8001a0bbe6e4000ae, 0x3e0afee22ba3ff4b02580001ab24ff80001ab0cf8000563434f100075c084108005773a4e900001a25c4b80001a1142280001a2544a80052c2544a80001a258e68000123d9853c713603ddbb7a0b2cf59885a11ce84a4811, 0x122244002b77b2788005132c85900051556a760831f0b88ae8ffd11a58afcae80093b334ae944001334a20970000247b30a78e26c07bb76f41659e98b0b4239c32317a2048259cd12a1144b906a2a7495a930042760f1001, 0x3c4828a00072d2ed41c11c62ed3143ae44d44a48a9a68e66d09805f04047419833000682ee20a000682f31e200059d853c70b206ce689508a41a8a9d2390ad410dc02bb4328fabca5ab5e88d1e574592949e21222440000d, 0x2920440d81222a081e4130238002f69e671a45400203402db02f80001a9bc1c0000120487b09b01eeddbd30a78e168473d170c8c42cb3d31612ca209112e59d98ba129204489065358b4c6f0f12c157970137702e700d984, 0x614f1c2d08e74252408912136195bd1ac5a637878960abcb806701270c4dd18bd10b206d98b3d31612cb3897288bb44883307017c8e4d552278826bc841c84057cbe74c3586a3176541889496a0660024e8d41a80007b30a, 0x154c3d97b67246578da85f368760b7813074759d19c80707344a84520c574e950c04347d5e52d5ae12d1106206600158c000c4001d70a30960007b30a024d309d2ed5a65240d943040f20bba0a2609c01c0000123d807bb7, 0x2ba748e450c0437001c51f6a0af009d2d5ae12c31091ba0044002b17d82440000d5880e0000090243d807bb7136c29e385a11ce189ba316f4165e8b817385240d865358b81698ce067738ada611f401db82e424ac5da6008, 0x11cf45c33814624dc19a9c700d8803b702742a96daed678ce597b6717264c2f9965a6c5c089430400218795e7905dd0515d2800200030a78e164a49100100200030a5a66dddbb867a2f1dbd0592920440d9cd12a11483515, 0x20f45c001119ed19cb823834e0408800614e35c00cf72ed8a0d07f2906b05d396738659698675da3acab331202cf8c1011000c28040093f09a976938274cbc3900f0000240909b0ca3d98501b78e52407bb76f4165ce05a, 0x32cdb9139955dad54ab9f2676cfdbe1370220021230a78e1f024035076795bfb6131e3741000076cc28243c70221dc0983b3cae29a337a4d706978b6272a4f47d33d0620440030a78ededc3859784de811b886463ac09800, 0xf41e5bbb9606603c003ae0a80cc003ae06c0c400008012c29e8810292e0411b466f4e18fab6c0c003ca438032c6b198b675c089d7683c022b797212501e001db30a78e12008bb70f90901037b68ee1dc40531d808dbfb16, 0x75c14c2980001e02004bb62920e0228390901e5a23780aee5cd63465c4d58671940a87edb6af07484f22a05a000ed8a4b780aee1d913a40a8001db00972d73019917090001d707808a001d70a60700000480f76d338a4831, 0x1a80000f5b514c0000f5ad146000419d8074720eb2313e1710e62ba3fea3a961c34d026c003aeb6c1fc003ae5b21e0001495bcbb5a3b876da4e4cb19767ed70390063621dc000ba19ed8c3900075c4003280075c79430000, 0xee5599f0723623499180b028761013223e6d1cd804f6c6984419d6462195ab0786368dede941b796e83f89ba1828c70aa147e2ad22a624f670e88a8ea3c96c0580014629ad75b31a83ead85b1146000d05b21f4000d05af, 0x3497a2f705604ea6c79d1f858a38cf9c31e60024e8f31e60000db0a14c350121a41f400006824048000069e71a800006a4014c0000405a614f1c0480f11c9ac2cb600a6de811b7e3ead9113867292cb49bade5dade43038e, 0x6c60516f1d80ee20cab33e4c26c0390d209e6c5703226467cc059690ea5047d0a0522e94518781361fedd5bcb7a3cce689511618c00a95b844295d1cfb8802c003ae0c618c0000d11622c001b129213c419d8074720eb067, 0x5367a4f7d1f59819a88d2c57c1980000d5961980000d0cc1680001e0b2164005be562fb42c80076c45ca485701e0000400901e1698501b78e5244726b0a61803285968ede9b00236f2df9c72313ead9196a274044dd76867]
private def sub_c_0_3 : List Nat := [0x5781c175d2d15630d6b84b0ee2445d9d7634164002b28701dc002bb9901c0001490b2020049a4bd07a42b0590007601d1c868e1d5b9b6d6145257200b76e318b481b0b3430040090b4a4426869348839085e80e13442b0ab, 0xac9042b00001aa743800001a71c33000a18d1cb49b04fce6405808012c280dbb778e525bcb5f724b9011a996fe4b4c49f51901c8cb227404654d8ae029edcc0a3553b01e01d1d63901985005939a2541090600347cf4a36, 0x3e0166e221db82ae8ffd2ea525f83812e136001d70a10e000006ac60b200004a7e01ec2805bb76f202011b7f3ead7ca4b47360b90642276c6a649687229ea01700d2462e49e381b2d2658cab6d6aa8cc2c8662ba1c0e68a0, 0x1b4316aad058345144d2d390af28f8f80012b2898f81e60004d82362c2ed138143b00e8e430a0ce808a4ae409ef1c0d9cd14e6928f8a1bd17b8dfc2e6aa3a85380001a8585080008c89c0a1d80747210130a292f1c0d95d, 0x3908098514903696d2351fa3d70447dc24be4b885a1d2fd4b88000075c23c47800016eddafb79046c585da270287601d1c861419d01149036020049a4142839085ee2ea66cf49ef1e6c68dfa5ba3d446e125f1f14907c000, 0x4fc03d853b778ee48474240ac03c000090109f80780b76ede411b7f3ea8c5c935f614525a39b05c8a646912d31232039227362b80a78142701598b0bb6224782309b14e4187c10037ed558d0780ac0004d84644e050ec03a, 0x5decfc888db0a03bc92b2a2a86a44db1314f4ea058196b8d6ced8f8000682998a70006829909b000ed8a48450f53383c00001e02c04009614ede123c76f2d7c3e0530469a9bfb873eacb5b293744ecfd769570ac00005809, 0x2920e405878090ac1a24ce0a8e1c18b8b07003c041002b45516e33f222140779256546a44db4b14e6545bb1e16e001cf37f67e494d4b136962de9d1db6e302dadd36a6a2dc002dd1b63a590900000eb840881000ed81c2dc, 0x3b07587cbb6102524440fc2003f0002b277e400001a001c0380005676c024a48390161e0242b070e0c45b9f92003bdba2e269a6545b80076c024a48390161e0242b070e0e16e9002b4b70800006f2c8c77100000159db009, 0x290000a4843129408218002920e418b8b10254c97dedbd68f09c1fd79a09a815e54d9374a180056f2f09c00001a4bc9780001aa7c9700076c2041c106a2a7215a9d81f896e8f5c24be42e9209c2f4aa48e00075c2704e000, 0x7003dce80816ebbd7f1592b4cf9782dd4e889877b741d2cb171297642c4ced921ba4d3599cba1f28b40711c25c50c33043290860985e129f348fe92f79a10c004d29417b4a7800754ecc981878dc4c0005021d1784c3bb3, 0x1b655007800010cbd9d1f92a8d95782260860002b3b60125241c80b0f01215834499c151c38317160e007b9d0103e0ac95a65e9d0219941706498f00f0009702b3b60125241c80b0f01215834499c151c3b7850a0c5c5881, 0xac6498f8000d71ad9db16e000048084d602cac95a67a158001ac19cb88218000160242b3b62920e43c048561339bc05468803c671ac5c403c0005676c024a48390161e0242b070f3381883801edf9bf8432b2b7177b3b, 0x8dc5d65f4bf2fc97e94d1e29e00006a982fc00006a932ea0024eccd4525a8002bb96853c0006312410a81148000eb821042000eb8490920014328fd2d57850c002025604c05093814200006a9e260000f02d755675c7c0f8, 0x67e4945b8198174e97b313a7e899b3a0240a7829a33b17220543106a2a5747c1c856a284ec5c02877292d51e4be520a7a0ebd084a5f8e82ea284002bb80e53c00148084664a79480014555a9d839053d07210bd17b4e916a, 0x3e12c00458f12a295c22c84c4001a0008010000042620100015f1f01647c0005653a87c000a3a3006000001e0243c0480acbbc0426b016ac2673b6070b706d9547385241c8317163bd7389b14ed1028381520e002a043, 0x12e0d0b25e51f07aaf5b424b129a7dc3a544328a60f8001474ce17e000034819030017186031e378521e689706859239de5bd63e0a400094b356f6964000839085ed8dc5a893c7326225ef2de34d339c9a9480006809a935, 0x6882de9a380062e2c74177068250131388dc839085ee2d449c7c17e1810801a000263796f19649ce25c9aa691f00004d8a716f4d0888812903e09c20e4217b9d9baa2fc25c1a1442c84c6f2834000204a4903128ecdd517e, 0x4d6a19ce3b60f05241c0310900e5c5ab07013382a3440861596e2ef67e4445c8501de36c92ae72a826d9d8a716f4d00cc0ba74bd989b0e3c14fd132056ce7e5010a125c0d1055e8bc84fcccc4994a25c1a00013629ca4839, 0x1a90c4b8003415dc2c00075d5e02b000012020079fb0160d1db07808652424039561339783782b44f42badc67e3bc674540a8001d70580860018507c78e0d00000b01002407a6b068c283e3c701e0000780b702a4004808, 0x5e04f5bc05767c565779934ac9ad9fadc1a2b8c5cb1f5fee742b3a20b15d8ca0b75ce5f69d11e6965442325e716a144b8a19a49fcf129109ab68540c06844d669c58bc63a0004da85e3286000056c2a05400001a9c850800, 0x6f015d9f1595de64d2b26b67eb7068ae3172c7d7fb9d0ace882c5763282dd7397da74479a595108c97903b8b102352f58f847853c13071bca9b26e8d4000682f38f800003ddb0092920e405878090ac1a20540107edb6843, 0x50a4f5bc344744db42b858328e759f57616e5656e2ef67e3445c9934bcb8d73b1f2fb4e88f0466965447415d1a854c7c1e2522134542da0160013fafc1f00007400f76c024a48390161e0242b0688150041fb6da10d7813d, 0x6f6061b79571d8a640b32c01e00004009834d82e5bb7614f1cfc0126de4e8554770c04f59e00b00002177b308340240000901003c2a26b016c28303c7010000048080a89ac07a560ac7ec05bb60f010ca48485febc01cab0, 0x6f6cf09e812000f1d6d8ed72814dc8b392aa03c00008013069b05cb61452405b4801e6500c00b000d89db30a78ebc5dbb6f324d545992235a494d833c0300000430a5a6b8004c1a6c172ddb834292d21be3893e408cfb394, 0x100260d360b96c28a4818328b914c921272d3c0c00001002e0d360068c28a48096d2bc40c2e401e4849cb4f0300001a30a78e7c8913946f6b6c7603b1dac940c00001002c04c1a6c172c1a30a2927e00936927403d721f2, 0x614f1c05812030b80218530c0d95c41f66dc00d130030000220d360068edd853c70160480c2e0086181c402368e14ca48096d2bc4f92e401e3b46934f306e44920ea62200c888030000d1853c7728dec760ed076c9421800, 0x7009ad9e2f127a00c00008834d8001b0a012de0abadb016525beb6567203c090003ea4dd7880f000de0763b7068c28a480b6f8e24c7023040c94058001d8edc1a30a78e3b421b250c008dc400b00002004c1a6c172ddb834, 0x220d36076e0d18514978e048298606cad1dc40236fe320faae46d26c00900001000e0d360068c28a4bc76f69ac0583b6d2dfcc7ae435a6a9a4812000eb81a80b0000220d360068c28a4bc701200dbc1575b602c09053, 0x1647f00b00001ac29e381b12c72882baf06a001d72e80400000441a614f1c0583b6fee0c3014919833d89adb5c00940c000011069b03b7068c28a4bc70240600583b342e0dbfade31e048000086145260d38831c08dc1818, 0x2400c8d41a6c0edc1a30a292f1c0d8090160ec3001d706dfdb0bd2030b7943ae41366b4d50a75c0b4da5b436274d00c8cd0f63b00b5376a702c929690414e9b7965034bb4c1b111080d68a95d2047215a9405d816a8fa88, 0x964356b8480a800158bbe090001da81b614b584f9d111810c0000802d069b03b7068c28a4bc768ededc4053046d95bf8c83eab91b49b003400004003834d81db834614524048166f6e2011b833e4b91a78cf1c605800008, 0xe8e40843acc296994950e0d1e381b20c574810542802544585a0ae108a184b21ab5c2404200035c7a9be0ae179d5bcebb215c0051d1b0178003ae0bc15c00084614b4c1a14978e06c8315d2045004a85a5107f059143, 0x4d6629bb3695e2b6d7693d19a33d43ae41366b4d50a75a6d2da1b130334de05820a74dbc03965154819a298624676188843108108e68480a882af4449006000a03af3e02c6f05e9b89126e09b937d0742a000bc3791d7848, 0x2aa108003870263b40d000646c8875816000021bdb47007069853886dc08ccb3161782e56db22024e0da79b00240000430a293068969f85e204800008012c280dc1a78e525b003476e00c8d01202c0680583b0c0075bfb61, 0x3215e0585700047aa0af6a8015c002f15bc2f42a0005b68d4ac3560860000400383489c093b76f47ddc382371cdec0830a78e19429b472923ac5c81a62ab79721f23b4e5c211582aace4d5b571f6c398d9230340019fb3b, 0x1160a9d397b108001851b1bd37816d8033ba2589917b8662580001b74f04c1588c864258001a0266230001b937d04c4200001a2c03d8001eec29e381ba2a0e8e685a3b009e6c9859dd7002f00001a4142d0003b447827b2d, 0x1eec29e381b2ba1ece685a74c2100000d2e61ec000080bcad4ec1c80062f07b88361438d6d9835c06c60d37a04606c2d5e0bd21ecae8842c2cdc5da27404c54d208611696e8fbbb11e1780030a3637a6f02db0362104b3c8, 0x4b67228f5c24bf4916aa1b548100580001ee1797e0aa0002548330a78edec29b2229206d78ade220c7d141ee0c650c25ad7a2225a8f09f30146de48a865a86c4b000562f60540003405c04f800562f6c4b0009dd70047800, 0xaec6c7b85e10809c1208b154774138000105859130a29238dc38435bc4418fbc76f6f082a2f1834de811b8810604029b475c0e34e6895049454ae88f390ad4ec08b12c2a98d91e65a768581f569c22c002054667604303a, 0x66210c003526ac6a80d00001000d13b0a293069bd81276ede8119f770e0580d2db5c0558c98435bc1506933767e09c09000010c29e3b7b0a6c88a48e370e10d6f11063f50832c1a6f408dc434736226c53adb71a00c0d961, 0x32665969b531bd5787885e3f6bc5b78ed50eb9094978a740808fb43040001bfb837a4178003ae3b8174003ae18a15c00008614525e38038340481a08e6f4041c98233ee8adcb81a08664c08b140240016f2e40bad30cb125, 0x6c20816dae00ae64d8fb4b04a7ed78b6f46a561723841d404800008614f1c090608340edbd0346c202ca48035b6b80c519304ad2c2b800010c29e38120af0681db7a76e3182c060068d840580344edc8891602922e58b05d, 0x32c06000008614f1c3041a076de81a36101604976949006b801002569676ccb0b30400000430a78e1820d03b6f40d1b080b6fe049769493147ed8faf146ab90661c40400000430a292f1c01c1a44e0480583b0c0de81a3b7, 0x5ec02c00111172c75b68bc0ae0000430a292f1c3041a076de81a3610307ed788125da629db80332c2ccca9db6ded10ac0250000201030a78e1820d03b6f40d1b080b6fe04976949006e0c2f0ec6bc0616f2e42446a9a9b4b, 0x6f604976c1a25a489a781d0000e1db3b70f8e200c000010c28092ed292f1c01c1a0160ec3001d6f4dfc1a3b76c20800c18a3f6bc412b166962f0761116bcd11c232a3564884d8576aa13d720a7320554c78ea0334fdcf40b, 0x5da524912f10a865d8b825000020090033a602d8514978f0681a3b7030d1dbd8230a6c59bf8bc03abc5131976bad8da79ab6aa081763876443b00e8004627601d1c84b747ae125fa489812482000002005b0a78e06011834, 0x386178000086145242780b834de811b8e024bb4083a1726d48dba372bf796f19a29cf3549aa913c41742e800a3b35a3a2692281740000b6140497694978e00c2b8162b01502b800070ed9c383411c8ac0805700002d85012, 0x282826dd91a2ba7c2dd04bb881fd5d1ff1474b14893e4d11cce29c60c000006a17096001a39da3c0c28a4bc70367344a82420c574f706328612d6b9d712209000008106760eb00b024c29e3c1a6f614c0836304046947265, 0xa8181af00619aca42b800010c28a48125db0680eb7a046d59a2857274bc513054272cfc01a033a67603380b71c7cc648fa62af1c0aae409e0e8e41d603620c1e1b113629c0cd370ba2387537b0bcc4c299e046e0919db63, 0x834075bd02371c048019d33b080d850675da525e3b560ae6adaf15841e0f17885444cc5d913631f4324f98600a6dedcd88e0ba15c001f75da5609cb3f0c00000401d6acc28a484f017069bd02371c04976b4562a15c9d2f1, 0x71c09427b560aed38d59bc6bc5610783c5e215113317644d8c9c8fa3e6180299b76f6e6c473a10ba4a8e299f4c40fd1c21f502a2c3e171946822e822420c7342596b348f3e4c14a03a000d01460f80014b03f07e0000400b, 0x27412cac344096001a42e427404425800010c28a4ae403ab80058125daf1c01c1a69ed20118ed030d79a20cd19e4e591b3f2202f07830f6f655408025000020090033a6760eb03a40602d850675da525e3c1a036075bd023, 0x1d808d8b0250000218514903a09425af144c151702e4b8cb4c090033a67601d1c840602c33bc7834d79a236a19a3244732365408c0337a62cbb1c625ba3d7092fd24492b551f8e2bb25065f9fc04a001852e0024bb4a4803, 0x29200c119396461505e13a64844187b1b23e12c00008016c28092ed292f1e0d03c096e5c2bb4711ce4c0d04b00002d853c73b46c1a937b11c15c0000b614f1c0c0ec046c58258006140757000b024bb4a4bc704a0f1ab018, 0x834d1c1a37a02a76da613a5c0df0128f004a0016f3b6614de9b03970467dd7683c274d79c132419a09400008016c28a4c1a03ab801284b6f4c581a0506f665cf92f17066600e800010c280eae002409425b5e19ad1005aed, 0x61e9886198209615c2e8607be8905287c88e1892990e24ceb26d01cbc30dc0e00075c0700e0009580700e00056effc3e00057719c300003404b02e8003405a02b80056505c25800010c28a480b006074cb3170a804976bc7, 0x2747dda41582b6311b533132012c0000883402c0181d32cd1c1a30a78e239c982536e80c0937a02a76da60fa5da4e4a4b170a84e97002371c59dd081017874cec1d6036d41a183c71220c759c56488e2e30cf2202f5cda4d, 0x5da488d69db5e2d980a99703a001db30a5dad78031ad354d4003000010ed98504f5c801867af15c04e8d5b4e00c0000400b6140497694978e00e0d01d32cd1d8b83411c151bd010726054edb4c04a070d52e40960700037b, 0x24071b30cf5c007427819a6f02d76b7b1e0239c981a3b6d389d2f1192019a288362a05403ba1234cc49c86700647987af61ee0de9f9d82108143ad0c350288eea4a48e09400008070ed81db7b11c08c0c41a7266a9a930a, 0x3b07584191a51c994e18540000200582371c26c53b0a292f1c092e003a13c0cd373b6d3864b1502a071b311a0363dc1b8353b05743ad0c14497ce7a4aa3c57e8d94d0960000400b834de811b8e2209344d8a7614525e38d2, 0x1a4935bdb316cc238780cf7260197001a3b60740381568ad386493a04ad0c25b0f08c1815a966a2946cbc86d5aa2a012800011069853c7016dec47393024071b311a3b00e83a9c80a896e8f5c24bf4913b2492be18000008, 0x6145240dab52cc0de8a51b61e5e436ad526e11854062000c28a4bc7020348472e43e412c00008834de811b0a024bb4a48255bcb909d122648b8066b5e0783adc4825000021850125db069bd13901608dc701c292f1c0d910, 0x6a4181587ca3747a888be4beafee087ea594b8ea87037001c002314ec924af87c000021853c7024074ed8150ea071b311a0165240ddc2575710e787c21457c1582b000c28a481b4be9de8f10aa361243e00075c12424800, 0xcb906611a6627603005469496c8f51e61e97c840a2a1805400008834de81181c0160498514978e00c0d825096ded98b664562388d39303401c21811220b8071b1f3b60740ab4562ad39188623b01801d0756d403d878f7, 0x834de811812038d998500b00ec8c66ae0356d3976b22272525723c76f6239c98cc662c5cb481506e18987b4a23c0540000801601d8b969834de811b23024071b30cd644c29701ab69c325a2aed272e38a4bc76f6239c99b1, 0xa36c6c0aad502a001d716e02a0000430a292b920d37a04602c03b2362ee380e0125daf1dbdb316cc2388d0cd7266c570322198018d593968ad38418c902ad49ab1e023cc3c1b9080a94312dd1ea22ab52a27b9ae01800008, 0x19214c9cb3b6463acd895610619427b1771c19c0181b3b00e8eb1c8034d2add82423c8dedd3370fe808519f3282a4470a3f1563087916409009000008017069bd0237100480e36d3ea1780d000614525e381b56a5981bd14, 0x636c4c1b9f50bc0540000800c041851495c8d587500b00f069bd023024071e388e6dae200b2ed274bc5918eb5c014d8b8150486ac5836302a00004006020c28a4ae41d402c03c1a6f408c0901c78e239b6b8802cbb49d2f1, 0x4b74792fd240540acf60b51402ad4884005400006a3b056001851b178e2380581b28238412a3f0543c81500075c1a812800010c28a480b00f069bd023024071e3806020239b6b8802cbb49d2f16463ad723176ac3a80a9e0, 0x67601207574a0a9b180f6944799ba021f47cca0a911c22811f8c2048000041d80747218541a6f408c058076460480e3c700c0404736d7103ad700153b6c5cb482474a1d4a48165da4e9788c936220c32ae471c00c8d054, 0x20239b6b8802c4e59d95662e5240181b274054b482456a5980a514a36cdcbc86d5aa118540150000218541a6f408c058076460480e3c700c0404736d7103ad700153b6c5cb481619214d769396766c4ab083292b91c7067, 0x3563a8ac3635e206c5833706e4798d806000021851495da56178a05078b805a23378f069bd03b046239c43470062ec0a31b3b02181d2374b67228f5c24bf4910daa408006c00008834c29e38060a604976b7a01601c1181c, 0x3802d850125da5240184e456cfc9c8070000220d37a04607005812614f1c03b17646018d836603a335700060000220d37a04602c03b2362e071850125da525e3ae400c14c0808e6dae200b0eb2ac4e57033b02ad39a41db, 0x29200c5da2762a6ac09b632b02c178813000021850e35c0b6ca49ab026d8cac0b05e206c00008834de811b0a78e0edc437b29200dcb9b05c8d59e10e364604c759f76bc04c000036147dc9caed02a0000441a00ce5dbd023, 0x6dae200b03c2b009d78ade66e4400a34763e06c0981a69c0180000802400c0e30a5da01c0841a00ce5de385308460c05b7a02a238a4b6d07809d9b814046e200b1585bc440719da026c6c09800010c2871ae05b7069bd023, 0x2822d40980001002d853c700c060118120380d1b6b7b5db0689695869004000008614049768060380d1b6957016f1c0c0236f7069c1b3f25a01c0000803802d850125da525e3803834de81180672e01c298100842380a983, 0x6fe0480181c76edb80a2e064404cfab63356bb1aa8206ba04c00008016c29e38060300d1bd9495c801c69322422b80d88105e20480181c76edb80a1d84041942982318cdb5a386769ee41a407541e20055a051ccd8c1611a, 0xe1140580000ced8038000160181a37b00e03cf900600002003c1a614f1c05806068dec298125da071b695767606011b7f292b90082f10261c81e00f69003c00008614524082f10160181a37b5c801c6941a78e06011853, 0x3606c0000703406c003ae05a0680000701e0e40c00002a0580b000020d780b00002a05400007028054001491260e43d0797120500001202604c0000701e1e809800024048000106f00480000f010f000800000e52407800, 0x1e06f01682c000055a982d00004c0591f37a090160000109741580001604c0d81802ce0db49f7054000c10230260600b00b17ac608f99404809c000156a00900001d5e008c0001d5c6080000070700740000f12607000015, 0xa3d7092fd241385e96aaa909c0026c84b00010e8a048000ad4ec1d60860001e01d52e99154840084000d006f080000038810780001d8a70760004d83b0000541b837000041c88370000754b8350000800981c0300b18c34e, 0xc04019b5e6f0068ca5d80ca444aa2dc64ace49c867000020a4bc06f00e5ca3506a6114ea37c0ca0000381051e2e9b3062000020d70600000197105e0000196e05400003c4405300012c2704f00001c1e01d3b00e8e425b, 0x7001e4689d45f0b89a61913b61b43a800010569c513c6f80cca4bc0648e246907970006ae69546721d4000083b664c36b5165c340aa1216761c0002a66a21b400008070bc0a4bc0614490ea2dc5ded98c98b96281a800007, 0x80c218002bb7c4210000085fced8a4bc01a2e6d2e8810f816af70694ff4565012f0fcad44008f46020c1f87c000682ee883001449000800000352107e0000346387c000021db1497817c9be033690569d1b8a2781d52bb78, 0x10225e18c1e08e860d90917dcf340f8882e92204880093a6cc4880001a9c44580001059d03a2d292f004088612f0c5612152e8251e68860000214222d292f004083820d454ae9c856ab08ec12f0fc758420212869496baab, 0x52ed7596b63276de1bea8440e6518907923e595531ae5c43dc6887c67821845de411e244ae89625e210238210021f000008292f0019b98070a5ef2081863078239b212a258002bb7e8254000082ce0cca4bc044cd8d03a2d, 0x5ba2440000876c525e05f2070bc03e086648c553a1ae6e0b886d87c000021c537c066d20a4bc04aede1c00793a8be1a6226328d8c43000010ed81c2f0292f02f938a74adf019b98690974409513f4dc13a19744ccad925d8, 0xe0c51a61112784d83ab3b0e0000043b6292f02f93480eab71778d11de2f1c53663ee2e513b141aa6503a800010ed8a4bc0be4df019b480701d43e0915c46b98a8936f01e4361571a47519cb250da4ec8fb120ea0007795a, 0xd44f1a387c000074038065e04d9a386a2a8b89a90500e0000040385e0525e030a0f41e40a3486f8e241986a5c61c17795a714be09e34c3284859706a0001c16e15a7144f1a6193242cb8380006fae8dc4b481dee297c191, 0x2001c032f0028258503617001a9710b91d8025a313c12c0000e9b05c61f0688b91d8d805000000e0400e8145e00cd97366360b8c3807c1a23b04b33b6f44889e34c12c00068911676c48c1896000074030075e0b7171325, 0xf21b1b01476d86445280075d7bc510000103a5db14978045dc8b5d0d42d850000006ed81c0095c6b74920960000400381d066d7596b635e0c1dd19b0140d4c3380003a01c0837c066898c8af00c419c0a0966fa1880001d, 0x2aed81b814732e2a800008006ed8a4bc0070025a3b530f2051aa1ae6c055c540cb6fad959c8b626cbc054000010d81a380376c525e00096c2cf05b2e16ca374198a800002001bb6292f00048e91400cc658a26c4df1a1cce, 0x1000ddb149780024540450f41e1bc01a722d418c0cb7282ad9293967856ae71916d82c00000876c525e05f21de341b00ab00002001bb6292f00048a5150490551d4196df08b8a800002001bb6070bc0a4bc0012e519e079, 0x21db1497800e40a37c7297c85d800010ed8a4bc0072de03c9170663d96e2ef1de2f1cb9471a2d985c9946282d40034c69a24c5a00001000ddb1497800242287a0f0d780d353631738ad0b26d82cc00191328d4059000, 0x1ec0e1cdb801847ecd72ff5e016ebb0c42781b5c31911d25529fa4d5ec5f42b000010ed8a4bc0248d19ab13c3b465dc035260ed9ae6dd81d2c345d0c4000021713b6292f001c0bb6f0e003d37c6c47ed35af01de4f1a30c2, 0x5c4bc1ba1fb698650edb550ac000043b6292f02f90b5072de03c9170660c47b03872e51c2b0d1196dd171320642c4d8f93b61c47d892741744f19734c2421580000876c525e01170677c9cb8396f01e4a38b506215863058, 0x6ed8a48092482cc2c35368e1e40a13c6a8c50d73601d8c946283118e0016e321278314000080124904b00376c524ad36035c2d09e38a062159908d00b0000043b6292f02f90381ec45c188396f01e45a856b96244ad06c, 0xf2330000f63f632400008006ed81c0c75e0258a485035c2d0648f63f61400000876c525e03251a03443ab946a81e464800006ed8a4b60190d302803964a1400000376c320198dd7061e0640006cadfcfa0c80000204b0b0, 0x2921e463096160935e007a6f80cdcc27f0280e063af0102025d98cf0aa36054c3108e251610cf001448548a900026c53d3423a3506c0004fe66a158d4000ad23706419e000043b6292f00680d10eae51aa07919a001a9b54, 0x1520000400376c525e007a6f80cdcc07918c0501c0c75e02585824d102bf804a7f19e376f25dabd93496129109a6143249011e1566c8743b02a41d3a61001f5180a9000a583e87d0012743e87d0000348c8dd00002001bb6, 0xaca050e200144ccf0cf00002001bb607031d78226292f00d70b41921e9be0336c681c6635d508051be8960eac507c87968a334281514bad6440afe1521f84b88fa2a5766c9c8a183f12351f57408688895446292f4405, 0x8f3496106408e00004149780df019b98bca9b0238e35e611c0029109b40c7180040e00ddb081292bf804906a2a574e42b5a187607e25ba3e91a8f5c1a237092fabf4462929252c1c4b04bfad830315d0840504218d79821, 0xf23183a9514bacf03602112e9fc2383e5857953608b1c623d79cd959a7607e03aa3e720108001f200ddb0810126143d88f7553641703e3b03f01d1f04b77128f1ffa588351816c03e3721b83e000020a487918c0503d3c0, 0x6ed8a4bc058a760eb03a44c325be0336c681dbe9514ba2044b8a19a4b08269ff07d4b023a6841b38d1801f03e0025622f08e00158cf607c0000400376c0e178226292f006487a6f80cdb1a076baa11968146fae600493b, 0x6f8319a2b140664ec7cb5d65ad8d422b840e2a46782158a7607e03a4b67228f246a2207c8304744a9f4520e24ab35073864558a31d61422b85b22388003e000d01520c80028850ca2241a8aab557f362962c908e0000451e, 0x40ede0649514ba2052da46a3d4455fa251494b07124f4aa9f2704d44d8ab93383e09a2a400285508db0238004ae0e5c782100002001bb607031d782262926b85a0c912c3303a8cd630140a8a5d160935e00810121e83c814, 0x6bc81dbc0c92a297440afe152221180804102b10699a2003c8190e24aab453e0e39a9711570050640015d52c49e2281f00500a000028e400a000a48a406438c190005630d8718000105768651556a7208300376c525e035e, 0x78007dbc021a6e31c049396786b849b456bc0e1782261683246607519a2057f032256e7c51ba56f81fcac833b742a6dddbcb7ac647e25b47547ae125f1394901900075d7cc548000114555a9d83ac57686106006ed8a4bc0, 0x5fc024ec03a3ac0c0442301002b16d1000aa3c87183000107aed5ec92038c001d8074720eb00376c899b604529296e8fa46a3c7fc1f52c3e20c106c0e9a0184180000114555a9d83902585824d13629dac819006ed8a4850, 0xa05452e8b049a26c53b59032f004080944c07daf37840e24c9c82168acf29b84706425c50cd225c381b6045534e954884d3c40c15acd92cd4501d4eea5146d6adc11c7710f682981007c002b19ea38c00207006ed840949, 0x6ed81c2f01925444b84d09a0000425d006ed8a4bc0012de09cb3c1433489737008aa800d03209a00158cdc0640000400376c525e00090f41e40a3706dec52e58b80600000400376c0e063af02926b85a0c912c3303a8cd, 0xa2aad4ec1c820c00ddb1497800c1af0385e0204700a961a1147e3504b65be8f5c24be42e9209c39c990700000114555a80376c525e00306bcd65268960123818c80e670819330e000000ddb0385e0bf8053382ca47070000, 0xa582e05c0012742e05c0000212689b14ed640c80376c525e00385e06b85a0c912c3303a8306f00869b89368a0249c8cd2a29757f04d1c0564af37008a4ac2f81a6a01d19916f01cc34720d81f2360001a05e439000008, 0x2004850006ed8a4bc007031d781ae1683244b0cc0ea07c183782722c18c0d8508d41ac81a6640398696f73e24da2a850be3592689b14e06410d3719a5452e8815fd454ae8e0390ad4af0fc1c82b83a51f862254490e6, 0x1d43009a84189f06cd385176207c003ae0a2144005e0bd30a075000195746568b10001a60f0e81623a945c9898d7403480092930cc40ea001474ef8e8001080740690d200239c203d7786690e80002b83a11d857260728e7, 0x1609344d8a76b206401bb607031d78149780bf804a5d35c2d0a88c96303303a81f060d79bc093272085a2b3ca6e361429eb0b8a106b3700be069c8b9f6a0cc8b780e61a3e4730971420c9502cd1ce154348ddbb57b2f40b1, 0x1385e9548b1000680379a536c1bc001d80747228f2ba0d34a6e20b15ac9452852e0d20015bc81162002899ba0d20026699d0be001593f00b8000032e264a7e80fb650a2000030106f176088ae2be207db283200002028096, 0x5c63dd4b9d8074758270884606205620d3c61702f9b20d216484a4c20d10885869000074038103b00cdbe9366784446d809276c48b3cde0d37085f25fa581bc58dc12183028d88a49693a97069000ade3f0c000001c1e01d, 0xc0200837c0661883936365a6510386732eb8c19079028e25beb4c9bc4d8288db1d8d957a25d19a07c6886956b3668aceeb8025cc288b5840c80001d00e0400783c00c02019b7d32ed309b33c22236c0493b62459d95afe]
private def sub_c_0_4 : List Nat := [0xc01c1937c066bc0310676f024dc4869278e293715a51ed843900000c0256e0b90d2000078070201e40a36f6fa89c9b0096e0ce4ab8670000400780703a0c9be35e6cc1e4d828f712b8c3e0ec1a2de97c06200003c0381d, 0x126069a9b895083a55187c6402e0459110a20000300f020c4d6e2e26424e46ab392b20399c08b000ad68a166a36b566f2481c61f00000f02001dbe0336f0df43c9f46decb513936012dc0ab8ec678145478510000740800f, 0x18060c050d667059c0500076c0e0ad2dd1de204970cda2a574421c856a18e8f8fc1ac0000694b19a000041242d2525e0045508d89441d4242cf066000068b9d730ef1800000e80f00e59a8dab5a280c9be0335c6a5c28814, 0x2b4ed81c2f032cbf8b48915ba300409492ae60ef0de41983349713020d454479c856a02852088578400010d6839098730e7000682f80e60014487a0d6001430409494b747e8f063a2229087bc1148000ad03476c0e16eaf0, 0x390ad5b29d84025d40087d11147c52063bdc211e415c0020000451556abf9db0385baa11578812002b0618dc460818743382ce35c4205f0c63a800ae9952235fc1a2768004001a0a654ce9a18cbb27aa108ea001432e3034, 0x140c65781965fc65dc7a846bce607380119899c6e80a0be35cb392a6702e10330e2c85080080093b3352c85f000034e500a000abddb149126e249ca6eb8c0e048a4d5fc60d6eaf071e2046692e2600288351511e1d587315, 0x11a27c48210790240002ba006ed8a4afe1282425ea10148f28a8090000ac6608a4000ac62989f000510ae30e11a000408387c8aa44f884000021db149722abc8bb7c3a84919e183beade049b892729b9a41da242d5c1c2dd, 0x7800cdcc081012a3cea0a103e6f4908521997dcd104c4c8130001a07e63300000830a23e6c9d83e17115d5110747fe962bf292f0019b981020e0d3852186148002bb7ee30c0018511f364ec03a3907c2e21ffa52ae8b3963, 0x1a0c957113935ecf06b80078ec29712dc5c6b74920cd000020c288f9b27601d08039057500bc073014a6923e3d008a5ba6207f161e78570ae002891de0a40000418511f364ec1f0b88aeae115d0b200ddb03835c16d2e949, 0x22ebdcd4d34686c4e9a954a754da9bc0b06c000043b6292f001c2ef0f4de0498d71b82ad6e95a248d81a30d0278c8c6b8000f0ed81c2e219a490782f063065c6e000010ed8a4bc00f4de02281a0f00e177b69b9cb76f90f0, 0x5e065da41170620e4fdb74700310000081aeed81c2ef1303bdb00d01a23117827432ec79ab1ae188000040d776c525e00385deb9d6e89b2b449053b6068c3409e3234aee35c03223a80d84c000292c284c3976f86bc67036, 0xb2bbddb149780dc2e5b620660e1782fe9aa339080af28a29100b2d82c508578000107601d1c876c0e1782e210328100b2d6ca508d744962a8199c0fc4b74928f5c21385e9548ce0000206bbb6292f001c2ef188b8866924, 0x690750ed06c678de00d267306484499391d2614ae87b632e3dc4a6e62602ae322811f364ec03a3e1710ffabaa583fc3b9000ba1841f8af3c32a0678ce014002f7420bda3380000830a23e6c9d8074720f85c43ff4a55d15d, 0x1000ddb0380125696e98511f364ec1f0b88ae8ffd2c0743fca48935e020048ae2402d94d725d50cf02e58815fc15da69da014c648adc62000fc30ca8014000044d276c0e066ae25cc525e00815fcbbc920d71883d9b1370, 0xea975aeb2d292f01cc0a550c300c295d11f364ec03a3e0164e45c4b82ae8ffd29a581319e06c2421edbc093272e25373211fe02af2a6cbc3792822a729d4ba2daaa2c44d01f1b60a415c67b4d8527080500099a3042b800, 0x32e280909832737d57f3194dc246e300130a5743d88f25d364ec03a3e0164e45c45747fe88dc2a58afc7f9000fa22043d24138210b3b38170c384689001400400008006ed81c3480122457137c066569782016ca6b82dadd, 0x7262380080076c45ca48380021e83c8146f8d21c49d40d8e01c52f827865d78001000ed81c14922ede1c8aaf6f875000ae21237359e3392a800400117722abda41da76cdf0ea1496f024dc4a846bc2041c1245e0b759e196, 0x56b454198526a90043ca85260a3d41b786cb760fa0b617022c2900000e750920aa0a400006aca0a2000038060200c9be0330a2768ea00a5b8b88009962482a80500002001c5c8096e000476065014000040016150681a3c7, 0x1e0741e00637a59a8dab5a29366775c0a50144c2d0ca2ab028fabda60b3c19adc5c464c909db380bf9b83390b61480095a7e2214618e6ba0f907116540cdbd9c1590a20000e80f00e0400305b6e0335712dc9b33bae0185, 0x44e2e159a8f624c949d8520000400380f00d72dbe03327856833b946f0a3c49a6e71214400007020df01980a6bcd8c0a1f46fa028000326f80282880a00001c0301003a1445c911012dc0760916f0e52ec28f0a200003810, 0x5a88797487b0000185c0fc670138b3877000018085d864a2e07e139670ce4b284e0ce0000780700c042e5b7c066de1ca09351ee26ec1594dc4445c0fc272ce19c96509c16c0000f02001ee5b7c0661e476157712dbd9cb3c, 0x108eb28618109c001593c51080000381d00c04007b78126e24acdcb44ece0b3a03122b89da9216f80cc00a9718026c53d3471ea18ec07b0fa2c68dd1e17c97e965c147a5fd108403187462b07b000ba4719ea0fa00101a86, 0x9cb70348ec6bc1380001001e07403806078760eb37c06772c28add0a4de00d05b126300488e971256433a8fb8ccf09cb213e93799687762a1d46422767059c270882000087f07b55053954825a3747a88dc217d4b04d1ff, 0x283b008b2502200008949615731bc0ec5b972d138ba6de0440001001e16c3cb896de7e43b80000e04007b8a10cdc02db890f21c80035e6f07dc2d80000ed1dbd9d409c000190720141380500009ce29b81fa09c00008006, 0x16287174885000041dab5e32689db91d817c97e965c147a5fd108403187462b085000074078060781a4ad5c644edbd428b93b00e8e41d654eaa0a72a904b46e8f0be4bf7069252e110aa8800a41fc8869607b00003c03879, 0x2ce1ec4285943c4197490b0220000301000e0f00eb5e44ece0b38b95c4ed4c99d807472042a5ba3d7092fd2447a270202a910a0000800f00c0f1af22767059c5cdf1b8cb89b90693b0758440fc2004047f085a3caea8ddc4, 0x1e0f0031d83ad4795d25ba21710442d12f640154802132210010004021648310bb84ba68f21aa361ec0000600e074078103b01c9be03373080c3bb90022d780d06944e2e5b7ae2be2a14ac996326a3d9c29768e2d0ad33c, 0x402ed404a8f6784856e9107280054bdc65fc7601d1c87301ec379676702e1032632022352da46a3c58ae0a5f13e8f5101d1a5c1bc0000703a018080085c4cf0908337280054b9d873000ae125f47a68837d040be1bc0001d, 0x122b759e34d5c4440d73650dea9d5414e0f74780125b2cece1032630040001e01d4022fae0d2e0f6aa412d1b5548805207b00003c1e0be40259cb1b381708193188d4b627d1007b0000740800800c01c0783c066b88d7365, 0x640283937c022024010140a4e00ad1b068e0080000702003c030320141c808809b96df019b78126e3dc4959005761371115c419c922e10040000381d0200180400f078024aca856f024c0d5cb3b00cd47dc672856860001, 0x12776010b89170a34458520000180e80f02001c48b7c51ec957115a5bb72c3c814712dbd628b802214800008070569780916f80cda4149780de1be8790d855dc48d23a8ce59293b62447c369db6987d0fd36502200003810, 0xe0740301001e0c805072004ad68ab7c09c4b9434d99dd700c28332b400448ae20a4e003633c126485a6bb50cea200100001a7243380003a0400300f00edf01980a09c0c83915a5ba245710a0002a5ee580251ec9429378, 0x5e1880022d0fc1497e052000034820520000740800800c65d132e36c62f4ca3143ef761b00d003eb8819000714dc03b80a000075be032014138012f00c41a4ad38a6e01dc0100000c040050320e40096e0691d8d7801000, 0x40abfe8605211f364ec0621101703696d31067de602e0deaeae22d10e41ec3982e000aca4d87b000ac9fb0720002f8b186fbc51e62706f000ac60a86f0006808b06d00001c0e83c3b00e8e42054b747ae125fa48b550d89c, 0x740381001e0f00337c066bc1c513c09ce8c05191002a5d71961004e603c8140d4e25beb80698b89a913b0e0a3cde8f71d2ce58724d2440b8c288f9b2760311f01117102e2ba3fe7069602e0000740383c00c03d71014, 0x4df2e595a6c2138d8051328c51a981405c000030070200740137c066e280503205c0256e05b028df58a1946c6d98c89b00e0b8d9d8d10140000e81000e029c50026f80cd7813c09c005d1ae33220b9af01a3283a58c82e, 0x1deb8ca4bc06bcde05c8933eee3da7d37816769a585208a551c48a2a74ce47731962ac3890052000020a4bc06bc069a85ce3281480001d00c01c082f00660256e0ef6c213868b3b26cdf5bf8140b60c80001d02001d7800a, 0x8565f0655d11cb11e4c4cb3004d431c8b0de0023c0d30d40014b0620c40028eccd10418800008068ed81c2f02b4b7077ae3292f002907a0f2050763486f8c50ea36644e651b785c0000201a3b60703004d8a75ee064ad2dc, 0x666a5a18456f80e5bc07918cd25c593d6c47ec4d8a76269703113c2a2bbd9f8d035ebdc0cd378174e8aa0466dc89cfca0265cd147211d0e86f0903121e6350fe06a0df786f05eebd3110dc9be82611800046686552103b3, 0xa7417000008068ed81c2f02b4b7077ae318026c53949780bdc0c85c22e0c41cb8b6f14de058ec644c7c2353a23cc1da1834000f1d853b6066b8d73add19a6a5a18456c4df0fd93d5fe119a59af248cfc23000010f01853b6, 0x6960c9ca0fd0640000e8075c66596eba30a47d00a3220640000301d02001c0537c066e617802e012b70192e35ce768ea09b6c2d98538340b864c0cb5705c00004149780d21be1da3a8d98c98b9628c644981471e06a05954, 0xa481c800010678e50ab87000003c03879028dbdaa3143241bc00007628d4c0a06a00001dbe04e05c028ea1971541442e00003a0181700a004df171add19a768cb8320122602884e0640000e807020019be2e33a80cccb077, 0x3c0e83c126e2542a97a3caea8ddc439e92812a647deb54368e37ba5381280000e270128e304a0000783c40c98c3980000c03c0801d07801dbc09371ee25be28f4dca34ec03a391760772e250a0cd2da3aa3d7092f89c, 0x3b6d28fa28d6ca7601d1d60e422039b382ca096888be0da0155fabe20d4304b84c0cc05c2ac1e00a000044de292f01bc039126e3daf0380660686933908ac949b0d55e0a140ba7f6ca9780b80000c0f0ec03a1ac3c88006d, 0x56b364b3515a280ea775c0a36b00c29305ab47d419c06cafc500a1a1121f604526bec0140000602003c0385c5fcdf02700ab960c817002066e602887051e1bdbc01a744d4c49dd837ae3dc4a852b29b877151272b9971339, 0x67047d96af6a835000b800020018055cb0640b801005178b88cb1930d40140001003a03c0383c00cdf02700ab960b8010335fc1714b86a37a6502886f00a1c1bc28f127761c7b8950a565370ee2a24e57133901cce103266, 0x670819332b59b259a8ad149dd7028d92e546a283e3651686b82600065abdaa0d400980000e80701e0180837c06601400a970143004d8a70320c877ae214172c1700273089cc9b14632050499f7be2e3dc4b2117b02cacd42, 0x5c42818c817002a5cad286b960b826321116361032666caad4b32e5a2946d6a8020000180800703a03c0400a004c5049b892b2df019b9800a0054b8c013629c0cb8f8160500d0321deb885031902e0bae2a86b975082600e, 0x2edf019b656ba028190051de56971002242cf147b2567372cca001730e25b7adf0980000800700c05c0503200a3bd7137c0660041700244c2f5b281f0040000801d00c01c0783c004c5049b896f80500d033064014050ef, 0xa594bd279d59182281f1350831e4a845704a0000e80602003c1e00702e0280295a6f80cdb2dcb004650190ef5c44859e28f64aa182607900276dbc09369a1368aab505c3004d8a7b8a281032634cc1c98984e00001803810, 0xe03c0503200a3bdbe15a5c400890b3c51ec9419b393b772cca1bd02e0b86009b14f7145000152ea19aeb650ea1303c9596f024c10b4d2a2134835152baad6861d83ac1399c08b2ca1c8442bc0da096888be3b2af96bdc1, 0x2003c1e00701572dbe03305c014008321deb885000232876c1283e40c804ad121678a3d9281718026c53dc550cde00d093042b95a69f42a2c4d6a266a28ad42080003a04007a976de1e5bc093116d34fa03e00007403010, 0x780180783205c029be03373172c0280150c300ad0ef136b88538a0b8a05c011943b64859cb3c51ec9412a0107c81820879028e25bea2d3e8741c6b514ccad66c966a280ea7751ba508696a5c15d3022e206b0020000e806, 0x3b40080000701e0200301003a0043d35e44edc88916008a0682db836f024dc8b9f17236c685d862a790d72f768c14aaf0de7283c468ae35ce118ed1252524d8c6b196646500100000c0b819001012b705e00100007408007, 0x500b81280056337c1700075c0a01400001e01c081653041e858d1ba3c97c37504bcb78dfc0cc04a094002b7828094001d89b205c0004b0da0280004b00c3f00280001e0740301000e0043d35e004b8866df13263c1a9865, 0x1e2782080001604c0d8370300cae203e05346c17049052000078290520001f51e07c0005f03e0000a2e1032000ae81400002e0941280003a01c0800f2ca6083d378126e3c4d8a752e0669b84572206821025b8547a8d849, 0x4606c688540bc1810231568ad340111f00a029a18249bc7d090b6c50a0942a829082124265c4a3613ae084a7f178cd152e83e9e9273429c0094000080941280001509c13800010a08138000070dc1300000713812400007, 0xb840ba8f248a361280018204002c0981b030094208420943c0263250a84e4128000103402600000c2ec2500002a10821000020e5021000020cf0208000260600e38f06a02c1b8201969341d819a6e970c116508412027853, 0x40035f20b8000100270540b01282b30408c058130360700c04268e0b4688540bc1810211368a47da184a3e813847b6c1426149828509e1440001509e13c000104ce13c00043a2a13800017094128004de0b29e08310b, 0x58001db033196c7c628ec1a2e5c1600003a9d01380004002c0981b038060c102304e0a81582c04a1442e0f0098c602a05e64a1948f860272d0da2b4d082128fa04e08e1341280002a1342680002a1943280002001af8865, 0x31ac659919409a0000e01802cc918c04c0046502f01f094000058130360959902006e3c01384268e4d81604700003c1602c00002065b0a76c0cde00c51a20b1be3830f44f1af3785de7dc16000010c29db3c00f00e5bc02c, 0x14c1700001573e16c0001d1801500001d122148000151641440000701e0200301003a0043d378126115c881a6bce7c04adc0d289c2d8db6e4e0cb01121a17618a9e435cbdda3052abc379ca0f11a2b8d738463b449494936, 0x9981843080003d5840f0003415883680034158c3580003d5903500078ec29db06225c1a04a8680000f1d986900019822044000021432b59b34567712eb8134822044000760eb066000054328650000402e065000de269267, 0x862155dab450d134af2a6c03c574309b937d16c0f00056f04430800614ed9b49fb6f81151339e0d41ac3681e430b3430ab5a280e96386205c7b40f0005652d4310003b00e8309e33102b2118610007601d1c83acc2831230, 0x4058ca0b309a4e420a5c0485bc16b600a8a19cf0350b6138970970ca9fc225e40d20780f00003a0780f000010a5d71b9e2a2f1d853b67803bd6e2e227972d781fa6d27ed3a2076f81e895df26f09fc7c8571e424c9cc1e, 0xb25452e0242de0c814dc407c18832d1b3460b81480002e9283280003a0f1320620005452e286088164311069a642d3a832a360f82c80002e9303100002eaa02c80002e1642200001604c0d81804acc82384a7065441bb18, 0x1ae8d8680a61bc0051b0d61a0375240d6000369c80dc0001d1d89b21b40003e0d01a83580005005d2f86a000198b30680005bce70490c40b80000b0260dc0d81804acc82384a706c600136002c650168b309a4e42081e, 0x406c12b3202c6505984d094e0c9c8414b808c16b600a81481239e038c91038202a20782c82905d46c3783e0141c03907349e1d43bde203c000141bb0ee0001408a0ea00025828a581cc0006d41a1c80004b00c0f118070, 0x56c4a00a0006c025801bb62920243d01469832408b7c0600cd13365022000058130360603a877bc41d4002d505c0b8000065fc19c0004b00e9982c80076aa182708f25c614338290520000aa880520000581306e06023b18, 0xa3f38c1100e000021ac89616093401afe22437878d8c23179004850028154af5e81baed8a4bc003ed82e583818ebc1bc5d82720859e0300b817d2e365672898ae4498c4818653388300387cb19060000731350c91c418000, 0x76c525e003818ebc00f8116f00869bde45fd7a06e9396780e58c5d8126d8143091b962041805c18c4adcf8a30be97054b7c0fed94ae5ba44c80624dbb1c12f5030e851aa2966b383b023c0703a470c64e445f1f23f02ebaa, 0x25d454ae9c856aa085f8224b8185d33911f818e8f830000a581e822000021acdda006ed8a4bc007031d7801f022de1b02860a00242a81401c4ba8aab53b05d637a3d494038000080121400a15e6b22585824d13629c0c803, 0x46020c1f822000020ec03a39000d7f5e8bc80f5db149780d95c8a264021143a4bd17e08966ba61281868f8fc0440000400376c525e05152ba7215aa6717e0892e06174cd95c88fc44c80422d1f97a2481e800010ed8a4bc0, 0x3e045bc021a6e0249cb3cbb0d81430911bb79007030044ad66c966a293bae051b30ab5533a5c6cae451320143411551ae9006000045e4006bfaf43b6292f01bc039012d82e58813b00e8eb022066971b4b7c94081c95880, 0x23a1d2130030001b44000e00004c0581b04acc80b01808ec60ca02d09a128013600a41780e01e69aed41b8b37064e420a5c0a8a19cf38f0b61d51e27f83c00c018000102585824d13629dac819006ed8a48507800e063af0, 0x2aeb80a0013365600abac0280049d8f17540500002602c0d8256640580c0476306501684d094009b00520bc0700f34d76a0dc59b832721052e0230a8a181206773cc910383504016c1902e0de0283800301c050cd0ae, 0x664058ca0b30460b4253600a8134290240cee79c181c64881c1038f0b600ee203e01c1968d85305c1c0390143c2086210d9044385fc5d994c00c000080ae0880003c096018800210001b4568140000292300e0001b80500a, 0x42000098180040800b01e0840b46899405407800006156078000141e2050001a0b1a0500000b02606c0e01802c0959920708ec602504d00465028b6005a0902905e03cd3414859006dac0180002606023b1800402c0d825, 0x52ec345c3343e8bc0b083d3b03f01d25b39147ae125fa48b544e26408068afb83a000040b0ab59b3456775c0060284c2a8207a00006976060000085f70520001001305a07c7802500004c0b00b3281441253f044000032e6, 0x2a9400e0000d40981800419c890de0281340181c71e02c0d8160bc0841dd8c03246205d3a5ec0899902a0561818ab4d04a6f49130d00a1ac070320d40b96a849686188d111b052584af0410740140000600e0f00e810, 0x580b56e0d3a5ec02ae202205418012b1537a48414b0d05c3e41d52607a41c1f0030000181e03e07e0f8002b27880fc001d607c0000783d07a0014b09d07a0000380f1120e80003c086075f882e000198e002900002a8f80a, 0x1c0000981c030d380581b706d3c3000500004c0e01802c08001b1869c3c02102d3b6179a78d13ee0a9b000904eb84018000060d409818038e3c268020ce4486f01403c17810805077630270480d023c0c918a36038c2c0b, 0x3e00640016109c23c181850c20540001501a0340000701a03400008292f01bc0930720e1b000d122e500c85a220348aea4d6f8da5cf04517ae45b75e14b8a153380d000b8d6eb23278d3dc19b0032000068df01a000030d7, 0x2c2e8048152c200c072070880c030819b88078191ff0e6084110490d61bd0607002a00011219bb26301282805236a6582200001c3b0290000f1da0280000741e3ad04a0001e01d05e0880006d57e08400028a2207800017, 0x3c80549e0050000756e81500004c0c31802c2e81381c69c00c0581b06e16cde1db3242dc2f34f6e47dc0480e2784e4b0842710970d4b5250a3b8f232373c034880bd1ee9340a95d0c26f8dc9e209f7953645b01a00013813, 0x6014011da01c034120420bc6519902a24a3440a80200003c0800600e1e9af0453b435c06b5032803400008292f01ca1af6d27500d04501a0000180b0260dc0e01802cc61a70053ee02407042352090ed80d0bc0a8260d1, 0xc3d812000016035c58220000680d81c00001c1981b00000c0c81a00001808117032000098c602c0000680e0260000900e01c0000787901c0000181801a000018050160000383100a0000134800200c0000b0260580c01b, 0x403602500000804b480300900735504a258301db6c00a01515a02208c088000240440880000c31015000004d201201900a0602f3560a409535828052c881280003a118148000240a01400000d308140000243b012800, 0x18409c000020220040c81b012094153970300381402400a25830121150d24ed01f6a809c2c01f000042e582a00004197028000008048010300140c824328c51a48ba3b4081a61fb04631c9e02c68c0493582500004812812, 0x7108b41226b03206dcb8312c20ac02b8b05116c4603203c5fc1087303c000080320640015bce10640003301058a0c40001d5ce0bc000065ee0b8000061300b4000020220040c81b0120941539703e178260d104e09c00006, 0x2309b0025e5008000010090220941501f68c0040c00e04e0802f02d02a4f1c422d0489ac0c81b72e0c4158057160a00f017008084020000208b81080002e5ec0b8000040240882505407da3001030038138200bc0b40a93c, 0x72e0ac388170420780000704c084000020120441282a03ed180081801c09c1005e05a0549e38845a19c8902e1bc05017d8c2305840c81b72e0acdf1b925e05ef2a6c8b60780001058405c0006722407c170de02809c17d8c, 0x6263cc3391205c3780a02fb18460121976dc58415b8b20c5740201703c390109fd0080001e01d042084002e704253ef7021000aede18210000080f0090220941501f68c0040c00e04e0802f02d02a4f1c422d2c24940c81b, 0x4d628438acd68c0600713c7108b4188672240b86f01405f6308c1976dc015c58170143902981e3fa1c00500093a7f80f0000040240882505407da3001030038138200bc0b40a93c7108b41418303206dcb84c24ac48029da, 0xa064120280545c80d98372e0ac0f85e68c1301382002a0b4ed12527858535b13624c8879804060284389cb01440c070690020000380f128038000020080441382002a494048302c20040c81b04a0a9cb82b04807c2f02d, 0x626b9c66b22018020000061920180000304803c0001d19a0380001a01a02c01801008dd065809698d1d8f80a222178c9921050024000060ac02800002006081a3805012000030b500a000083800080000100902200412818, 0x1e7ec030000160580681a004070110130020100482005e0540732200c0201d91172e01d919af6dcd18fc80400001c1b00700000c0780b02c0340d00100401802197010659ab00600007404008000021e3bc06f06a5ba343, 0x40000280d01001809006000020018010040140280000c03c01a6b0100000380b0020680202c00c000020060020040000b03400c0680f004004070290109ac5cb1432864dab034002000083660100000302300e00002003, 0x40040180b642004000040100047480100000c0300b70c0100000500801c9e0030000080184c004000040010060280180000c07001397]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2297 85 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
