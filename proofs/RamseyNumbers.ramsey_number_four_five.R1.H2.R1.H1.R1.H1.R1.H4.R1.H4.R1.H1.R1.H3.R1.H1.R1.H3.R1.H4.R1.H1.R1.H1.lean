import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 453408) = true := by decide
private def ptags_0 : List Nat := [0x6e44b0007924b0007914b0007904b, 0x4706300027063000170630000f063, 0x781630006c163000530630001b063, 0xc01b28b0c00f28b1803518b1002718b, 0x1802738b1801738b1c03528b1c02728b, 0x556710005d4710004947101401b48b, 0x49a7100055871000498710005d6710, 0x59a7100055a7100051a710004da710, 0x59c7100055c7100049c710005da710, 0x55e7100051e7100049e710005dc710, 0x560710004e0710004a0710005de710, 0x5a4710005e2710005e0710005a0710, 0x5a8710005e67100056671000526710, 0x5d481000494810005aa710005e8710, 0x55881000498810005d681000496810, 0x55a810004da8100049a810005d8810, 0x4dc8100049c810005da8100059a810, 0x49e810005dc8100055c8100051c810, 0x4a0810005de8100059e8100055e810, 0x5e0810005a081000560810004e0810, 0x5e68100056681000526810005a4810, 0x494910005aa810005e8810005a8810, 0x598910005d69100059691000496910, 0x59a9100055a9100049a910005d8910, 0x59c9100055c9100049c910005da910, 0x5a4910005e2910004a09100049e910, 0x5a8910005e69100056691000526910, 0x556a1000496a10005aa910005e8910, 0x566a10005a4a10005d8a10005d6a10, 0x5a4b10005deb100055eb10005e6a10, 0x4a0c10005aab10005e6b1000566b10, 0x5a4c10005e0c10005a0c1000560c10, 0x5aac10005e8c10005e6c1000566c10, 0x5ded100055ed10005dcd100059cd10, 0x5e8d10005e6d1000566d10005a4d10, 0x5a4e10005a0e1000560e10005aad10, 0x5aae10005e8e10005e6e1000566e10, 0x5a5010005aaf10005e6f10005a4f10, 0x569310005ab010005e701000567010, 0x55461800494618005ab410005e9310, 0x518618004586180049661800456618, 0x51a6180049a6180045a61800598618, 0x51c6180049c6180045c618005da618, 0x51e6180049e6180045e6180055c618, 0x5a4618005e26180052061800460618, 0x568618005e66180056661800526618, 0x2d4818005aa618005e8618005a8618, 0x45681800594818004d481800494818, 0x45881800418818004d681800496818, 0x4da8180049a8180045a81800498818, 0x45e818004dc8180049c8180045c818, 0x4e0818004a0818004608180049e818, 0x56681800526818005a4818005e2818, 0x5e8818005a881800568818005e6818, 0x514918004d491800494918005aa818, 0x458918005969180049691800594918, 0x45a91800558918004d891800498918, 0x45c9180059a9180051a918004da918, 0x45e9180059c9180051c918004dc918, 0x520918004e0918004a091800460918, 0x56691800526918005a4918005e2918, 0x5e8918005a891800568918005e6918, 0x498a1800516a1800496a18005aa918, 0x5a4a1800598a1800518a18004d8a18, 0x5a8a18005e6a1800566a1800526a18, 0x49eb180045eb18005aaa18005e8a18, 0x5a4b18005e2b180055eb18004deb18, 0x5a8b18005e6b1800566b1800526b18, 0x5e2c1800460c18005aab18005e8b18, 0x5a8c1800566c1800526c18005a4c18, 0x45ed180059cd180045cd18005aac18, 0x526d18005a4d18005e2d180055ed18, 0x460e18005aad18005a8d1800566d18, 0x5a4e18005e2e18005a0e1800520e18, 0x5aae18005a8e1800566e1800526e18, 0x5e6f1800566f18005a4f18005e2f18, 0x5e3018005aaf18005e8f18005a8f18, 0x5a90180056701800527018005a5018, 0x5ab418005e931800569318005ab018, 0x556520004965200045652000494520, 0x49a5200045a5200059852000458520, 0x45e5200045c5200051a520004da520, 0x5e252000520520004a052000460520, 0x5e65200056652000526520005a4520, 0x5aa520005e8520005a852000568520, 0x496720004567200059472000494720, 0x4d8720004987200045872000596720, 0x45c720004da7200049a7200045a720, 0x4a0720004607200045e7200059c720, 0x56672000526720005a4720005e2720, 0x5e8720005a872000568720005e6720, 0x554920004d492000494920005aa720, 0x49692000456920005d492000594920, 0x5989200045892000596920004d6920, 0x59a920004da9200049a9200045a920, 0x45e9200059c9200049c9200045c920, 0x5e2920005a0920004609200059e920, 0x5e69200056692000526920005a4920, 0x5aa920005e8920005a892000568920, 0x498a20005d6a20004d6a2000496a20, 0x5e6a2000566a20005a4a2000598a20, 0x45eb20005aaa20005e8a20005a8a20, 0x5e2b200059eb20004deb200049eb20, 0x5a8b20005e6b2000566b20005a4b20, 0x5a4c20005e2c2000460c20005aab20, 0x5aac20005a8c2000566c2000526c20, 0x5e2d200045ed200059cd200045cd20, 0x5e6d2000566d2000526d20005a4d20, 0x4a0e2000460e20005aad20005a8d20, 0x5a8e2000566e20005a4e20005e2e20, 0x566f20005a4f20005e2f20005aae20, 0x5e3020005aaf20005a8f20005e6f20, 0x5a90200056702000527020005a5020, 0x5ab420005e932000569320005ab020, 0x49662800456628005d462800494628, 0x5586280049862800458628005d6628, 0x5da6280055a6280049a6280045a628, 0x45e6280055c6280049c6280045c628, 0x526628005a4628005e262800460628, 0x5a862800568628005e662800566628, 0x494828002d4828005aa628005e8628, 0x5d68280049682800456828005d4828, 0x49a8280045a8280049882800458828, 0x49c8280045c828005da8280059a828, 0x59e8280049e8280045e8280051c828, 0x5e2828005e0828004a082800460828, 0x5e68280056682800526828005a4828, 0x5aa828005e8828005a882800568828, 0x558a2800498a28005d6a2800496a28, 0x5e6a2800566a28005a4a28005d8a28, 0x49eb280045eb28005e8a28005a8a28, 0x5a4b28005e2b28005deb28004deb28, 0x4a0c2800460c28005e6b2800566b28, 0x566c28005a4c28005e2c2800560c28, 0x59cd280055cd280045cd28005aac28, 0x5a4d28005e2d280055ed280045ed28, 0x5aad28005e8d28005e6d2800566d28, 0x5a4e28005e2e28004e0e2800460e28, 0x5a4f28005e2f28005e6e2800566e28, 0x5e3028005aaf28005e6f2800566f28, 0x5ab028005a902800567028005a5028, 0x494730005ab428005e932800569328, 0x5167300049673000456730005d4730, 0x45a7300049873000458730005d6730, 0x45c730005da7300059a7300049a730, 0x49e7300045e7300059c7300051c730, 0x5a4730005e273000460730005de730, 0x568730005e67300056673000526730, 0x496a30005aa730005e8730005a8730, 0x5d8a3000558a3000498a30005d6a30, 0x5e8a30005e6a3000566a30005a4a30, 0x5a4b30005e2b300049eb300045eb30, 0x5e2c3000460c30005e8b30005e6b30, 0x45cd30005e8c3000568c30005a4c30, 0x45ed30005dcd300059cd300049cd30, 0x5e2d30005ded300051ed300049ed30, 0x5a8d30005e6d3000566d30005a4d30, 0x5e2e30004a0e3000460e30005e8d30, 0x5e8e30005a8e30005e6e30005a4e30, 0x5e3030005e8f30005a4f30005e2f30, 0x5e9030005a903000567030005a5030, 0x496a38005ab430005e933000569330, 0x498a38005d6a3800556a38004d6a38, 0x526a38005a4a38005d8a38004d8a38, 0x5e8a38005a8a38005e6a3800566a38, 0x5deb380055eb380049eb380045eb38, 0x5e6b3800566b38005a4b38005e2b38, 0x5aab38005e8b38005a8b3800568b38, 0x526c38005a4c38005e2c3800460c38, 0x5aac38005e8c38005e6c3800566c38, 0x5e2d380045ed380051cd380045cd38, 0x5e6d3800566d3800526d38005a4d38, 0x460e38005aad38005a8d3800568d38, 0x5e6e3800566e38005a4e38005e2e38, 0x5e2f38005aae38005a8e3800568e38, 0x5e6f3800566f3800526f38005a4f38, 0x5aaf38005e8f38005a8f3800568f38, 0x5e703800567038005a5038005e3038, 0x569338005ab038005e9038005a9038, 0x5d6a4000496a40005ab438005e9338, 0x5a4a40005d8a40004d8a4000498a40, 0x5a8a40005e6a4000566a4000526a40, 0x55eb400049eb400045eb40005e8a40, 0x526b40005a4b40005e2b400059eb40, 0x5e8b4000568b40005e6b4000566b40, 0x560c40004a0c4000460c40005aab40, 0x5e6c4000566c40005a4c40005e2c40, 0x45cd40005aac40005a8c4000568c40, 0x59cd400055cd40004dcd400049cd40, 0x5a4d40005e2d400055ed400045ed40, 0x5e8d4000568d40005e6d4000566d40, 0x5e2e4000560e4000460e40005aad40, 0x568e40005e6e4000566e40005a4e40, 0x5a4f40005e2f40005aae40005a8e40, 0x568f40005e6f4000566f4000526f40, 0x5a5040005e3040005aaf40005a8f40, 0x5a9040005e70400056704000527040, 0x5ab440005e934000569340005ab040, 0x4d8a4800498a48005d6a4800496a48, 0x5e6a48005a4a48005d8a4800558a48, 0x4deb480049eb48005e8a48005a8a48, 0x5a4b48005e2b48005deb480059eb48, 0x560c4800460c48005e8b48005e6b48, 0x5e6c4800566c48005a4c48005e2c48, 0x4dcd480045cd48005e8c4800568c48, 0x5e2d480055ed480051ed480045ed48, 0x568d48005e6d4800566d48005a4d48, 0x4e0e48004a0e4800460e48005e8d48, 0x568e48005a4e48005e2e48005a0e48, 0x568f48005e6f48005a4f48005e2f48, 0x5a5048005e3048005aaf48005e8f48, 0x569348005ab048005e904800569048, 0x526b50005a4b50005ab448005e9348, 0x5e8b50005a8b50005e6b5000566b50, 0x566c5000526c50005a4c50005aab50, 0x5aac50005e8c50005a8c50005e6c50, 0x5e2f58005ab450005e935000569350, 0x5e6f5800566f5800526f58005a4f58, 0x5aaf58005e8f58005a8f5800568f58, 0x5e3060005ab458005e935800569358, 0x5e70600056706000527060005a5060, 0x5ab060005e9060005a906000569060, 0x5e2e68005ab460005e936000569360, 0x5e6e6800566e6800526e68005a4e68, 0x5aae68005e8e68005a8e6800568e68, 0x566f6800526f68005a4f68005e2f68, 0x5e8f68005a8f6800568f68005e6f68, 0x5ab468005e936800569368005aaf68, 0x56707000527070005a5070005e3070, 0x5e9070005a907000569070005e7070, 0x5ab470005e937000569370005ab070, 0x569380005ab478005e937800569378, 0x990620108906201005ab480005e9380, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xbd462010b4c62010b4462010ac46201, 0xa9882010a188201099882010bd86201, 0xbd882010bd482010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0xb4e22010aca22010a4a220109ca2201, 0xbc883010ac883010a48830109c88301, 0x99ca3010bd883010bd483010b4c8301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd8a3010bd4a3010b4ca3010bc8a301, 0xa48e3010ac4e3010a44e30109c4e301, 0xbd8e3010bd4e3010b4ce3010ac8e301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010920c4010bd64301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb4cc4010bc8c4010ac8c4010a48c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd504010b4d04010bc904010ac90401, 0x9a4e50108a4e5010bd644010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xa48e50109c8e5010a44e50109c4e501, 0xbd4e5010b4ce5010bc8e5010ac8e501, 0xac525010a45250109c525010bd8e501, 0xac925010a49250109c925010b452501, 0xbd925010bd525010b4d25010bc92501, 0xb4e25010aca25010a4a250109ca2501, 0x9a506010925060108a506010bd64501, 0xba506010b2506010aa506010a250601, 0x9c906010b4506010ac506010a450601, 0xb4d06010bc906010ac906010a490601, 0xa45260109c526010bd906010bd50601, 0xa49260109c926010b4526010ac52601, 0xbd526010b4d26010bc926010ac92601, 0xaca26010a4a260109ca26010bd92601, 0x925070108a507010bd646010b4e2601, 0xb2507010aa507010a25070109a50701, 0x9c907010b4507010a4507010ba50701, 0xb4d07010bc907010ac907010a490701, 0xa45270109c527010bd907010bd50701, 0xac927010a49270109c927010b452701, 0xbd927010bd527010b4d27010bc92701, 0xb4e27010aca27010a4a270109ca2701, 0xb4528010ac528010a4528010bd64701, 0xbc928010ac928010a49280109c92801, 0x9ca28010bd928010bd528010b4d2801, 0xbd648010b4e28010aca28010a4a2801, 0xb4e29010aca29010a4a290109ca2901, 0x7a883110728831106a883110bd64901, 0x72c831106ac8311062c831108288311, 0x6a8a3110730831106b08311082c8311, 0x62ca3110828a31107a8a3110728a311, 0x6b0a311082ca311072ca31106aca311, 0x8b543110835431107b8a3110730a311, 0x8bd43110a39431108b943110a354311, 0x8b16311073163110a4143110a3d4311, 0xa39631108b963110a3563110ab16311, 0xa3d83110a3983110a3583110a416311, 0x728c41106a8c4110a3dc3110a41a311, 0x6acc411062cc4110828c41107a8c411, 0x7b0c4110730c411082cc411072cc411, 0xa354411083cc41107b8c4110834c411, 0xa3164110a414411083d44110a394411, 0xa3964110a356411083564110ab16411, 0xa3d84110a3984110a3584110a416411, 0x9b5451108b54511083545110a41a411, 0x9b9451108b9451107b945110a354511, 0x9c145110a3d451109bd45110a394511, 0x9b1651108b16511073165110a414511, 0xa39651109b9651108b965110a356511, 0xa3585110ac165110a41651109c16511, 0xa35461109b5461108b5461109bd8511, 0x83d46110a39461109b9461108b94611, 0xb3d46110a3d461109bd461108bd4611, 0x8b166110731661106b166110a414611, 0x9b966110a3566110835661109b16611, 0x9b586110b4166110a41661109c16611, 0x9c1e61109bdc6110a41a61109c1a611, 0x6b16419083d44190bb9441907b94419, 0x835641909b164190931641907316419, 0xbc16419094164190bb9641909396419, 0x7b984190bb58419093584190ac96419, 0xbbd8419093d84190bb9841909398419, 0x941e4190bbdc4190bc1a4190941a419, 0x7a8e5190728e51906a8e5190bc1e419, 0x6b0e519082ce519062ce5190828e519, 0x83ce51907b8e5190834e51907b0e519, 0xab945190b3545190ab5451908354519, 0xb4145190ac145190a4145190b394519, 0xb3565190b3165190731651906b16519, 0xb3585190bb965190ab965190bb56519, 0xbbd85190bb9851907b985190bb58519, 0xbbdc5190abdc5190bc1a5190a41a519, 0xab547190a3547190bc1e5190ac1e519, 0xabd47190a3d47190ab947190a394719, 0xa356719083567190ac147190a414719, 0xa3587190ac167190a4167190a396719, 0xabd87190a3d871907b987190bb58719, 0xbbdc7190bc1a7190a41a7190bbd8719, 0x6a906210bc1e7190ac1e7190a41e719, 0x6ad0621062d062107a9062107290621, 0x731062106b10621082d0621072d0621, 0x83d062107b906210835062107b10621, 0x7b946210ab5462109b5462108354621, 0xac14621083d46210ab9462109b94621, 0x9b166210731662106b166210b414621, 0xb3566210ab56621083566210ab16621, 0xb4166210ac166210bb9662109b96621, 0xbb9862107b986210bb586210ab58621, 0xbbdc6210bc1a6210bbd86210abd8621, 0xa354821083548210bc1e6210ac1e621, 0x83d48210a39482107b948210ab54821, 0x6b168210ac148210a4148210a3d4821, 0x83568210ab168210a31682107316821, 0xac168210a4168210a3968210a356821, 0x7b988210bb588210ab588210a358821, 0xa41a8210a3d88210bb988210a398821, 0xa41e8210bbdc8210a3dc8210bc1a821, 0x729272906a927290bc1e8210ac1e821, 0x6ad2729062d27290829272907a92729, 0x731272906b12729082d2729072d2729, 0x83d272907b927290835272907b12729, 0x7b947290b3547290a35472908354729, 0x9bd4729083d47290a39472909b94729, 0xac147290a41472909c147290a3d4729, 0xa31672909b167290731672906b16729, 0x9b967290b3567290a35672908356729, 0xa41672909c167290bb967290a396729, 0x9bd87290a35872909b587290bc16729, 0xbbdc7290bc1a7290a41a7290bbd8729, 0x9b54929083549290bc1e72909c1e729, 0x7b949290b3549290ab549290a354929, 0x83d49290b3949290ab949290a394929, 0xa4149290b3d49290abd49290a3d4929, 0x9b169290731692906b169290b414929, 0xab56929083569290b3169290ab16929, 0xb3969290ab9692909b969290b356929, 0xa35892909b589290ac1692909c16929, 0x9bd89290ab9892907b989290ab58929, 0xabdc92909bdc9290ac1a9290b3d8929, 0x729283106a928310bc1e9290b4dc929, 0x6ad2831062d28310829283107a92831, 0x731283106b12831082d2831072d2831, 0x83d283107b928310835283107b12831, 0xab548310a35483109b5483108354831, 0xb3948310ab948310a39483109b94831, 0x9c148310a3d483109bd4831083d4831, 0x835683109b16831073168310a414831, 0xb39683109b968310b35683109b56831, 0x9b588310bc168310b41683109c16831, 0x9bdc83109bd883107b988310a358831, 0x9b54931083549310bc1e8310bbdc831, 0x9b9493107b949310b3549310ab54931, 0xabd493109bd4931083d49310ab94931, 0x9b169310731693106b169310b414931, 0xb3569310ab569310a35693108356931, 0x9c169310b3969310ab9693109b96931, 0xab5893109b589310ac969310ac16931, 0xac1a9310abd89310b39893107b98931, 0x6a928390ac1e9310a41e9310b3dc931, 0x62d28390829283907a9283907292839, 0x6b12839082d2839072d283906ad2839, 0x7b928390835283907b1283907312839, 0xab548390a35483908354839083d2839, 0x83d48390b3948390a39483907b94839, 0x6b168390bd548390b4148390b3d4839, 0xab968390b3568390835683907316839, 0xa358839093588390bc168390bb96839, 0xa41a8390b39883907b988390bb58839, 0x83549390bc1e8390bbdc8390bc1a839, 0x9b9493907b949390b3549390a354939, 0x9bd4939083d49390b3949390a394939, 0x6b169390a4149390b3d49390a3d4939, 0x83569390a31693909b1693907316939, 0xa39693909b969390a35693909b56939, 0xa35893909b589390a41693909c16939, 0x9b989390939893907b989390b358939, 0x9c1e93909bdc9390b41a93909c1a939, 0x7b949410ab549410a35494108354941, 0xa3d4941083d49410ab949410a394941, 0x731694106b169410ac149410a414941, 0xa356941083569410b3169410a316941, 0xb3969410ab969410a3969410b356941, 0x9b58941093589410ac169410a416941, 0xa3d8941093d894107b989410a358941, 0x5b182000531820004b1820003b182, 0x539820004b9820006b18200063182, 0x6e1820006d982000639820005b982, 0x5aa0200052a020004aa020003aa02, 0x53a020004ba020006aa0200062a02, 0x6e2020006da0200063a020005ba02, 0x5b282000532820004b2820003b282, 0x53a820004ba820006b28200063282, 0x6e2820006da8200063a820005ba82, 0x6e3020006db0200063b020005bb02, 0x64b820005c382000543820004c382, 0x5190a0004990a0004190a0003990a, 0x3a10a0006990a0006190a0005990a, 0x5a10a0005210a0004a10a0004210a, 0x5390a0004b90a0006a10a0006210a, 0x5410a0004c10a0006390a0005b90a, 0x6e10a0006d90a0006490a0005c10a, 0x5b18a0005318a0004b18a0004318a, 0x5398a0004b98a0006b18a0006318a, 0x5418a0004c18a0006398a0005b98a, 0x6d98a0006498a0006c18a0005c18a, 0x5ba0a00053a0a0004ba0a0006e18a, 0x5c20a0005420a0004c20a00063a0a, 0x6e20a0006da0a00064a0a0006c20a, 0x6c30a0005c30a0005430a0004c30a, 0x4c38a0006e30a0006db0a00064b0a, 0x6dc0a00064b8a0005c38a0005438a, 0x6c1920005c192000541920004c192, 0x42a120006e1920006d99200064992, 0x62a120005aa1200052a120004aa12, 0x5c212000542120004c2120006aa12, 0x6e2120006da1200064a120006c212, 0x6c2920005c292000542920004c292, 0x4c3920006e2920006da9200064a92, 0x6dc1200064b920005c39200054392, 0x6c31a0005c31a0005431a0004c31a, 0x4c39a0006e31a0006db1a00064b1a, 0x6dc1a00064b9a0005c39a0005439a, 0x64aa20006c2a20005c2a20004c2a2, 0x543a20004c3a20006e2a20006daa2, 0x4c32a0006dc2200064ba20005c3a2, 0x6e32a0006db2a00064b2a0006c32a, 0x64baa0005c3aa000543aa0004c3aa, 0xc000000040006dc320006dc2a, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x12400000114000000f4000000e4, 0x1640000014c000001440000013c, 0x194000001840000017c00000174, 0x24c00000234000001a40000019c, 0x564000005540000033400000254, 0x59400000584000005740000056c, 0x5d4000005bc000005a40000059c, 0x604000005fc000005ec000005e4, 0x67c000006740000062c0000061c, 0x6c4000006bc0000069c00000684, 0x7a4000007940000078400000774, 0x7e4000007cc000007bc000007ac, 0x8340000082c0000080c000007f4, 0x8bc000008ac0000089c00000894, 0x9ac000009a400000994000008cc, 0x9e4000009cc000009c4000009b4, 0xa2c00000a1c00000a0c000009fc, 0xa6c00000a5c00000a5400000a44, 0xab400000aa400000a8400000a74, 0xbcc00000bc400000bb400000abc, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf0400000efc00000ef400000e94, 0xf4c00000f3400000f1c00000f14, 0xf9c00000f8c00000f7c00000f64, 0xfcc00000fbc00000fac00000fa4, 0xff400000fec00000fdc00000fd4, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x1084000010740000106c0000105c, 0x10bc000010b4000010a40000108c, 0x10e4000010dc000010d4000010c4, 0x11340000112c0000111400001104, 0x116c000011540000114c0000113c, 0x119c00001194000011840000117c, 0x11d4000011cc000011c4000011b4, 0x123c0000122c00001224000011dc, 0x133c000013340000132400001244, 0x16640000155c0000155400001544, 0x169c0000168c000016740000166c, 0x16e4000016d4000016bc000016ac, 0x170c00001704000016fc000016ec, 0x177c000017740000176400001714, 0x18ac000018940000188c00001884, 0x19940000198c00001984000018bc, 0x19d4000019bc000019a40000199c, 0x19fc000019f4000019ec000019e4, 0x1a2c00001a1c00001a1400001a04, 0x1aa400001a5c00001a4c00001a34, 0x1cd400001cbc00001ba400001aac, 0x1d3400001d1c00001d0400001cec, 0x1ddc00001dcc00001dc400001d44, 0x1e0c00001dfc00001df400001de4, 0x1e2400001e14]
private def c_0_0 : List Nat := [0x83b00075776702f7aa7570003a314c7a77aa0003a37447457467667a27a67a70007a57a77a67a60003a37447457467477497a574b7a77aa7a97a70001da1f83ef7660003a378e7b174302f16524b3ba02f0003d84040f17430007437663a33a3, 0x3cb7b97b400083b3c93cb0003c93ca3cb09c3c900083b41a41b0003a37b27b87b47b77b57b641a00041941a41b23541900083b77783e00083b7837830003a37817810003a377f77f00083b77e83d00083b3a983c00083b78978900077d757, 0x7833ff7847857860003a376a78500083b76c78400083b76878300078983c78a83d77f78178383e77841978441b7857b47867877887b77b84114321db4110003cb0687b80004197b57b61db7b700083b3c07b600083b3c67b50003cb788788, 0x3cb05184700046946884584600031631746c8450000b30d142484400083c0f17878430007b57b78427b700043c43b28784200083b3cc8410007b983f8400003a374483f0003a37457b900083b7587597880003a375a75a00041178676d787, 0x1fd1ff41d84e14d3c284f00006b06a41784e00009c09e3cc84d00045d45b84b84c0003a316584b0001c816b1523fe14d16640884a0008468478488493e53e60d23e700083b3b23e60003e53e63e713a3e500083b7a68490004198471f97b6848, 0x4193c01db85200083b16684c16d2ce25345a3b83ed84b05346546b84f4423514674041f84193c014d84f00006a45a84b84f44585135106b4011fd41085040a3c214d84f0003a318485100083b84d84f3d53be0d88503d884f0003a314c850000, 0x13c13a8561843510f846d7b17b24703c97b30681653b33b53d809d14c3be85700013a13c3e885600084d3cc09d3bb3bc1c885500024c2531db1e240985400077d3c93c642305185300083b46b46544442324c84c2ce45a44284b3514674041f8, 0x4181dd1e23eb4391fb0b34663ae05485c0003a30f618b13a1c73a485885913c3d118a1c88567677773be77809c0691653b84584574450b81dd25385a85b00042043731718a3ec85a0003a341714c7673be3bf09c8590002352364178580003a3, 0x3d118a1c83a418b0f685674474585885985b74614c40441885c3ed4382001fb4233eb85e24f85b0003a313a13c3e285d16545916624c3f285e0003a313a13c3e28567447453fe14d1664194084597462ce16b45d24b3ba3f50350b83b785d000, 0x3d13a41c818a85b3d43da15285985f8603ed3b80530323eb45724f85b0003a30f618b13a13c1c73d118a85b3da3a415285985f3d48560b81e242320044346624e85a3eb43d0690540b33ae14c7673be8600004394381e285f0003a313a13c1c7, 0x14c06b3ae79f0003a34410b83b813a3d413c0f63514574382860ba3eb42c85e3a73d309e8621653ca79f3ca0003a31503d816916545c4590308620001698614573b81688610001690324578610003dc3da1501fb3eb8600000f613c13a1c718b, 0x24c1e23f286300013a3d423513c3e28563ec3b70d63ed4431e21dd0f643d4010343b309d3b53c80b379f00013a3d423513c3e28560b83ed3b82001fb46b4413ca4012513ee42342c85d28642e0d179f43806a06e3b33ca0003a318418840f3a4, 0x20013c13a8613d43e215014f1fb4043b809e42c85e0363a73ca00013a3d413c8563ca79f8633a73d11c73d309e1e21dd3f643d0b309e0003b83f509e0b377d3c409e0003a313a3d423585d13c3e216b4010f618b18a457443165200459423166, 0x78e0000f613a8573ca4178593a43aa1503ca0003a313c13a3ca3b33a43aa15040416516978e4593e23c90303ca00085b0f63ca0b83ec3b70d605206944344142024e3ca00013c13a4224380d63ec2860ba8603ca3d13eb1540533b83ca000422, 0x3d841d3dc14d3fe16d3e20331683a479f00013c13a3d43da3aa0330321523e43b716d0b83b879f0003a30f613c13a8563ca78e1843510f846d7b17b24703c97b30681653ad3d823714c4103ca0003a38583d43da3aa23741740214c0327673bf, 0x41d2354010f67b13fc3ed44324e0b81e285a1863ec3b70567b10003fe2cd14d41d2354081664012001fb44418506c18a4153b73510b84203f524f7b10007b106706700013c13a79f2352373da79f0003ca0f83a806d13c3d30f613a40279f236, 0x85a0003a37447457460b33ef0d17a27a679f0003a33ca0f685674474513c13a0f83d33a806d79f0673be7467a67663d83dc85740241d14d3fe16d3e20331683a40670003a813c3d33d83dc15485d7b185700013a2cd0333b33a43aa1693fe14d, 0x74b0b885b09d3a83bb0d14660d63ec1c81c63d174b0003a30673ca0f685674474513c13a41740485779f7677773be77884d85a24b0ba74874a3c574b0d14660d63ec85b09d3bb1c81c63d185a0003aa3c31dd85b0004173ba09d3b306c41885f, 0x7677777683c93be77884d76a3bf76c74b76d76e76f77077285e09d3b33a43aa14f3fe3b87730308603d78631e274b0003d33f60b386300014d1663d78600003a83ba0b385e0003a376784d3bf8567777780673ca0f674474513c13a74874a3c5, 0x18c1e04234371fe24d4427a20000334451ff05442144242024d74b0003ba85e1e13c43ca00013c13a8560f63ca06774b8583d43da3aa2374174020327a77673bf0670003a33ca85674474585a74b7467667a27a674b0003a33ca13c13a856419, 0x1e285a0007677a285a4013be84d85b03109d3e285e0343c53c63ad1e27a200076784d4193b33a43aa03414f3d73fe3b814d85b1e286385b0002362373da85a0007674193bf84d3be2363d43da3aa03240206a40e3ca74b0f13d314d1523fe3b7, 0x3c48650008662cd4410531fa44a4210511e04238670004014421fe1fa4658660003d33a81520333b73d41e01dc4378650003ad3d73dc03640206a06e4704180f18640002352373da85b0007674013be84d3bf85b03109d3e285e0343c53c63ad, 0x84d7a24198648653a714d1523fe3b71e086742318c40203216d3e28640001fe1f93f886700085613c13a85b8640678653e203240240c06e2cd4444421fe86500085613c13a85b86484d3c906703603040240c06a06e8658673d40333ba85e0ba, 0x24b3f58653d73dc0360f140241806e7a200013c8561e00f686386500013c13a14f41d8653e22cd16840218c0f61878660f600014d1c614f16d40218c0f61878660342cd3b74412512524233ef1f93173f886500076713a13c85606785a85b3bf, 0x3c986440140f3be7430341503e23a403186400023674346e76d0684304321e08640007673c93ad3d73da03045d0362ce3bf40123585a0003a376776885677777876a76c06713c13a7a285a85b3bf84d8643b33a43aa14e3b70b81dc3c376d743, 0x76a0003a33b33a785a7673d486585b1523bf84d0323b740240c1e11e006a3c840e74b18474b0003a37677777781653c98643d43aa86585b3bf03240245d06e06a0304704581848640007674013be0318650003a376777777816585a76876a76c, 0x7460673d80b30d140c44d0d620042142e44e25176a0002ce2cc3e27670003a306713c13a8567677777787a216585a8643a73b374b76a4013be86584d3e23bf2ce15409e74b0003a376776877777876a76c23685b7433bf41076d06a43042f1dc, 0x2cd76c3e20307a200045945a2cd76c0003a374b14c8567a613a13c7673a73ad76a16516c2cd7a07a118476c3b784d09d3c115409e09e00013a13c2cd3e23a70b82522514384244393c805418c4413b806a76c0003a313a13c76785674474574b, 0x3a313a13c06740176785674474574b74609e79f7a785e3d33dc85785a3d80334023e285d16b18c3b72522513ef43905406b4418570003a809d0353b33e403485a0003a385674b7a63c913a13c76714c09e7a276a45d3d703009e0003a3165, 0x85e3d33dc15214d3fe86714c40218c4231e01db3f17a200016d3e20331683a414c0003a313a13c06740176774b8563c97a68573b30f645d0303d73e476a79f14c0f600013a8573a413c3b33c906740174b8562cd7a279f7a73d33dc85d0f60f6, 0x7a23c93dc09e3a73d186209e0003a313a13c85674b7a27447457467aa02f1657a07a118478e76c85b41d3c906715214d86785a42318c7b13e20303b309e09d4423b70d60b83ed09e00014d1521e01db3f185a0003a37aa85b41d74474574679f, 0x3ad1fe85a42e09e00006805144442325378e0003a73b30680512534443b30003a73d13ee8631c73ec3b70553b30003a385674474574b7467aa02f0f67a613c13a7a21657a07a11848443ae09e09e0003a385613a13c74b7447457467aa02f0f6, 0x2f0003a313a13c85674474574b7467aa02f09e3aa85785b3da7a60673d840c76a0b30d14420d61fe42d42e44e2530b80003a385674b7447457467aa02f7a63c906713c13a0f685b41d09e7433d840c46e0b30d17674420d642d46c0b83b378e, 0x304490b800077d3c93c585324c25385445d45b84b8550340510671dd41c4163514674181f809e00077d3c53ac3bf02f0b60bb3d53e87a20670003a385613a13c74474506774b7467aa02f7a609e3d43aa8570b87a20332cd1653ae4500f1844, 0x84d3c513a45624e13c02f0b63d53a423709d3bf0d63c146c1f80d60003a63ac18920044313c0000693a40b60f33ac3d523713a00077d3c51db1e241941d0d61f846c0f600077d3c577e3ac3bf0d978278177f3e80d40b63eb4201860d6000034, 0x85009e00042177d3c43ec85506c84d42543b3c90b84034440f643d0d613a45835106d4563a83ba1670310b73a40d60002cd0354563a83ba0691863a43b60b713a00077d85506c84d3c50d61c63a63bb02f0b609d3d53aa14e0d600044440377d, 0x3045a45d84c24b3ba09d06d1673b33ac02f0b60bb3d53af7a23b30001671e21dd4183aa7a70b63b13b30003bd3bf1dd1670003cc85509d0f68503c03bf1e213c0003c13c21e20f60003ec42177d43b4253c53c909e0b80d63c618b8544183c0, 0x4253cc3a43c60340300b80513b14083d545a3fb7aa7a60130f313b4163d81db24b43e01300009d0693c71da3ae0b30b73e83b10d902f3fb3d51fb0314004250003ac3c609d3c73c11da3da0003c93cc3a40b80510d43fb3c60003c925313c034, 0x1dd1e243709c0000b80510b800009e3ec4213b33b81c61c81894220133a97773bf7783c642509d3c785e0b324b18b3b445702f2ce3d50130003c93cc3bd0b80511fb3fb42500023523741c3c60004213ec09e3b33b81894221c81c63c93da151, 0x133ec4213cc3b60340b81861c61c74234653a63bb3b802f0bb06d3d54672364163aa1520d53d309c0003ec42109e7573c90134230b83cc8553b909d18b1c816b3c83a602f09c3d515301300006909d3c13c240409c24f40009c00009c0693b8, 0x4374203b318b8501534193a97773bf77884b4451fc4164001db1e203143e43b3d50b302f3b409c0003cb83b84d8553a83ba3bb0340b81c61c83fd1fc0d54163d109e3ac3b11e20b33c53b300083b02f0bb3d53c51511da3bf09e00083b3cb84d, 0x1523aa3d30d50130003cb83b09c84d0133ec4213c13ae3b38553bb0340300b81513d540842302f0f83b141885e1db43b3c900083b3ae84d3c11c718b3b641840406923716c4373d51e202f3c53c73b10b33b300083b84d0133ec42109c09d069, 0x7577aa7a63ae84409c00083b84d3ec42101318a35206c3a73cc8553b909d18b13c4384713c53b80f23e50b33b43ae09e2ce16c45701300083b3cb84d3ec42101309c3c909d06d3cc3b64180340b81861c61c74234674203a63b802f0bb3d514e, 0x4033c98550514690d64297664193a97771db85e77806d45843924b3c900083b18b8504583a977784b7783c900083b84d18a35206c3a73cc8553b909d1c718b13c4384713c53b84220f23e50b309c3b43ae3bf0d909e3fb0310d41fb3d409e000, 0x9e40384d45813a40642524b45c75d24f4507447453b609d85e75875913a0001861c64373b81db1e241d7450003a375b7440003a375c4500004391db41d1e285f3b818942500083b4193bf3c64061db24b4394060003cb83b0134213ec09e444, 0x76909e0003cb83b3ec42184d01309e4034443c90d618b45884b45c13a24f43942542943e05113c0130001c709e3b33b609d13a00083b3cb3c90134213ec09e44440384d8550510d642913a06d3a83bb3c10f81892372004433d516a0d600083b, 0x18b4180133c440484b09e76875d45074478809c76c42443940644403024c3cc43e2531e24023504650544250004394183ec4213c91db41d20085f1e21893ed40600042943e1f91e241d3c90003d979c3b30003a379913a0003a37930d60003a3, 0x3cb83b0303cc18b1c74234670543fb4651c81521663508593f21e27580003cb0300133ec4291db7573b93e915202f3ab7570003cb83b0303cc74b1c81521663ab3f73f902f0533a67570003b93a70b474b00003324f3b67450003cb83b3ec421, 0x4170683cc3a73b90330f70f23ab3e91518580bb3d43ed0d90d43fb4250003cb83b3ec42118b0133c440416c84b44609e76875d45074478884476c7a07a178f7910d679479579779813a79b3b309c1c741842574545c7571f942375824c425000, 0xbb3cc43e03024b76c7590003cb83b40418a3524714170683cc3bc3a73b90330f70f23b03ab1518583c64003d479f1863e90bb3ed0d90d43fb7580003cb83b0133c43ec4211c718b40484b16c09e44675d76845074478809c84442518a352471, 0x74424c7884290b31f90d23d975c00041840444442346775b84a3fb0d53a40543ba85e24b3dd75c0007591c81523d23ab02f75b00083b3cb7593ae3fb3d30540b43cc03076c24b43e1e20bb3db75900083b3cb3ae3d03e93d914d1db3fb3d3054, 0x3d314e79f3bd75c00083b4213ec0134257584184043c475c7673ef3ba4394060334443a484a75b0d53fb75b00083b74524b85e75d3a978845074476700083b3cb4213ec0134257584184043c475c40624b09e76c75d45c76803045084a3a73b9, 0x4250133c43ec42140475841875b1861c676940624b09e75d7684507447880b33d202f3ab23714e41d4001f924f4294371db4060003cb83b44442346746584a75c24b76c0303cc3bc05476900083b84a1c63ba3f50542531e23d602f0bb3b03ab, 0x7773c43ec76a2371523f641d76724b1f945676c75775700083b4214063514704250133ec1c675b3b03ab74314e40041676a1524373f624f77700076941d1e22003ed76a0001f91db42976900002f0f83d275b00083b7433d83b00f875800083b, 0x4297440d27880f13e90d90bb4227680003cb3b93f60510304492ce45d45b24b76a00083b7774214063514704250133c475b3b085e0f17433d27573dc0d93fc3ed0bb4370b63a403305444175700083b42140635147001342575b3b07430f13ab, 0x4063514707584253c476a79376840041624b2cd7693c941d24c2374083c900083b3cb0133c442576a42140635176824b3ef3ba77d3cc0510304492ce2cd4024434411fb79300003305444177d00083b3cb0133c409e76c75d76803024c4503a7, 0x7680003b63a40d575c4023db2530d44227680001dd1fb42275c0003fd75c7593a40d575900083b3cc3bc05475700083b4210134063514707584253c43ec7777571c81893c94034567673f676941d1e22004223c900083b4213ec7571891c8013, 0x4237571c884a3fe75b1663b076c0f124b3dc3d23f50bb3c90003cb83b3514654234444707583fd75703076c24b3ba76877d18975975b3f54163b03ab2530f12353d63d30bb7570003fd3514654234444707583ba77d7594167681c614e75b3ab, 0x3cb83b3fd3ee76c24b3ba77d3cc06845403625343e3f54221c63fb3b63a40d50d43d33b13e900d79900083b3cc3bc77d77700083b3d87580f87be3b07bf0d176800083b3a885e0f83b075900083b4214063514250133c43ec4707583c9444, 0x684630570d93a63ac1517990003cb75935218a3513ee3fd76877706846f79977d7b13d30f73ab8533d20bb3ed3f524b45c76724f14e4203aa0d47680003ee1c61513fb3a43db0bb0d442285300083b0f10f83b07b10003cb3fd777799030799, 0x3ba41c3bd0d105446946b1f975900083b8501533be42500083b0134214254063c93527590f87b13b03ab79f4103c63c900083b4213ec0133c44254063c976875935218a3513d83d30f73ab7993cc7770333ef40024b45c44f7937590003cb051, 0x13b3c90133c47933be7a77661da3e53af3e84693ef3ba0d205446b75900083b75913b02f3c90133c42363aa3d47777a77661da3e53e84693ef3ba0d205446b79300083b3c63bf3d603277700083b3c90133c43ec3b03ab7aa0b31532364193ef, 0x4444233ad3a784a1c884f8523b83ed05384a0004233fe8523f22877933c93ec15385200083b3ec0133c94257593a83c44213ab3be02f7661da3e93d24693ef1c61c83f63d30b40f70d243e44446b2531fc0543d63a41e20f341679300083b759, 0x3d21c81513f63d33d60b40f70d243e44425375700083b3cc44442328725144284a0b93d51e03c08553b83c51c81c61891514223da3b07aa4187573da00075718b75700083b84d3b083f7aa7b941874635118b7574651c80533ed85500083b3cc, 0x3c71da85500002f0b93ac3ad3a715485500083b3cc3da0137937573c94213c43a97a73c04252363bf15285e84a3da0003fd0543fb18640046503235240284a00083b3be3c67a700083b7933ec0133c94257593c44217a77661da3e53b046902f, 0x76c84f24c3f285600083b24b3d80d80b33b085200083b3cc4444233da3ec8562872513b83ed84d0533a58520b93ad3a71e014d1664083da00083b3ec25185584d3a502f0b93ad3a715416d3d685600083b2873cc3c58553d53a51e009d3c03c2, 0x3c115484f00083b4234447a684d8553cc84f84c3f124c3f10002872513b885585500083b4444233b73a528725102f0b93ad3b21e083f4013be7b97aa7a674685615416d3d67a600083b3da3cc4444233ed3164653513504674384048448523d2, 0x85700083b3c13bf8508550003b83a60bb8540003b73a50b97a600083b3cc4444237a684d09d8543b83bb2533f13f100083b4234447a684d8553cc3da05246b09d16d3f184f85743b3c58543c03ad7aa0b43e585400083b85e7663a98570003c2, 0x6b85147040500083b3cc4233f13a77a640509d3f100083b4233f13a77a684d8543cc3da0524653fb1874443bc85518814f4678574050f61e28503c040500083b8553c53c78614221fd3d52ce45724b75d40545009c74478840500002f0d83b4, 0x3bc1c73fb31705231646742585147086106a8548550f61518633ab02f85d00083b3c73c53b13b40b386300042244325386100083b3a73f13da3cc42309d4050544653fb1c71c68548593ab02f0d83d285d00006b1ff41884e2378590004673fd, 0x3cc3f185d13c06a8610f646b84d16b3da2534027a71fd1e24013514674181f886400083b3f185d1c83da3cc4444233170523164673fc4258613ed06b06a0f60f600083b1c88543b83a63ad13c02f1523ab13c00083b3f13da3cc4444233a785d, 0x2363a83d40f50f600083b3c03cc8591f83c285900083b8643cc4233f185d13c06a0f646b84d44416b1c83da4013ab3be35118602f0f34674383eb1f80d82863d83d23ae8683c484b8563dd85600083b0333d83e37aa0323b186800083b423444, 0x1541db4093c00003cb4444653174704678513fd3163fc16d0f60304231fa41685a15440913c0003da3f185d1c80f64704653173164673fc8510f600083b4233f185d13c3da3cc4440f646b06a8618561521fd3c040203285946706b3c2850, 0x75d45d24b3a900003005144485900083b3e54414650553cc3b20310d23d546c1fe1ff3c23b200083b84d3f14414654200553cc03140985609d3d58573f10001fe1ff41885600044542424f40900083b0523173cc4670553f10002510343b73da, 0x44d45b24b13c8423c03da4013d53a90d30f87a63be3e83dc7aa13c0003503523f13a93183164653a900083b35235047085106d3a83ba0f10f83b20523173a93cc3fd0553a90003cb83b3a97887444500523173cc3af46c0550b78594443c316d, 0x3085d84d03684c3a906a8643d63d21fd3c63fc79f0d83b085d00002f0f43a53a43aa14e86400083b8543b83a625384c45d3a90f485b3e83bf7a285d0008614021fd3a90003cb83b4440f60304234704653173164678618513fd3fc3ef1c816d, 0x4440f603016d84c4231c83da13c4013d53513504674023170d815446b3a84180561f83be85d00085d3e13e100083b3e184d0343a63d502f3e10003cb83b0303ab3be02f3a603684c45b45d3e13d20d813b79f3ef3e824b0b48423e10003cb83b, 0x1c816d3da84c45b45d85d86986a3a90f41870673a405206700083b84d1873eb0f43a409d3ba24b24f3c50673d41dd06700083b84d3d63b13c683f79f7b93a874605624b3ef86a0003b73a57a602f3d61fd85b8610b50d31873eb8690003cb83b, 0xd83fb3d31867a645b0003cb83b45b3be3ab02f3b183f7b97467aa3ac13c4440f603045a40135135046741885285f85d00083b13c0f644484d0344013d535146705685745b0003cb0302ce3da84c1c63fd3fb3173a90003cb13c4440f6030423, 0x1510670003a57a60d33d186b00083b1883a43bd0f58503d886a0003171ff3fb1c61878611fd3ac3c102f0563a58690003cb83b3e103084d03684c8693fd1c63173fb85d0003cb4234440f613c3e10673a903045b3ab40185d35103646784c317, 0x3504383e100083b0674233ac3bf02f7573ab3b01e07aa4183e10003cb83b03045d4042ce0362534423c53504381da7a73bf3a900044242125113c0003cb4440f603042313c3e10673a945a45b85d8694673fd18884b3fb1fa86a05206b86b855, 0x3c535135006943824b4041da3bd3bf14f3e10003cb83b42344406713c3508613510f60303a976c3e10364027a778275728743824b28677e3c305346b3eb78118677f3a57a60f33e83a900083b4234440f60673a93e17a77572872513c544224b, 0x83b84d8690000674440f645b42341975725177e40885d0003a94231e041641823677e0003cb03045b0004673a94654164181fc3e100042344406713c0f63513503a90690133e12873b64382863a90003cb83b03084d01303428744245a3b8, 0x86a3c53ac14f84d40043e16824b45d3c50003a94440f645b42314f4162371db40884d0003cb83b84d4440f603042325145a2873a93c53c709d3a43b60b53d51e01dc4163c500083b84d3c524b2864043b61e109d3d586302f3c500083b3c586a, 0x674673c53ec7933c977e1533c50003c93e17590543a877e00083b7577933bd2363e10003e142385d1db4440f645b28725177e3c545a86c86d3c500043c43e24b1da40486d00083b3be86c00042344425177e3d502f0f645b45a2873a98693b8, 0x8501f878b7891da3ba86d3c546b86e1fc0543b18413aa7b80d54714550f945b3e478b00083b3b13b10003c546b05484106e7b847186e0003e586d4688470d23e686d00031705446984184786d0007b83e53e60f285d00083b78d78d0003a9465, 0x87387400083b8738730003c64013be0358730007a787187200083b3bf8710000541fc3bd87000083b3bd3bd0004243e746b3173c578d84978885d74447145035275d45e44278c78b84b3ba86e0353b186d02f86f00083b3b086d00044540483c, 0x3d44000f40b64714572502ce0134583170f23eb3ce1c78750008698713c609d41c78383e7787857844191db1e28423c786376d85e24b0b302f8513b53d50313d44000f44574222ce0d90d444c8750003e746b3c505486e87084187287140406c, 0x84b85145887800079309d8694423d506906c02f8768638770002852874378760008698713c605506705206c86540144c0348650008698713c609d41c78383e7787857844198757b53c83b976d85e24b0b314d1548513b43b53b844502f3d5031, 0x86f00083c8757a78717b806e4714024108510f10323a840006b41000041c86909d8758718653c67938770340313d440006940f8787b846284744c8790f10d54454242528750003b43a80f485147187900083e7784194441f920046a46c0d13a8, 0x7b27b200083c83e0b37783d824b87c00024f24b45c76c45b87b00043a43b28687a0002361fa3c98790007467b78780007b78438748770000b384486f8740004243e73c546b86f83c83e7788743ba84b4041fc41c3bd87541086c4253c83b71e0, 0x3c13d51fd2373b23c240d88206c45b4538830003cb0680f23ad8820004048513c940044131631787905244d3fc3b775816a40188100078887f7440b74503d875d24b88000083b3af87f0007b247046d87d85d87e0000b37b33d824b87d00083b, 0x8841da1de83c3bd41c41087588586c8471fe4298860003a94703c58514650673ec7933c977e2363fd41615288500087b28687c87e3c93d87430b77888803e874445075d88188386903286d85245d0d745b44e8840003e53b102f86d05209d031, 0x6b44140077d2351fb46c0d242342e0f725240188c00041818c0f247188b00083b8683be77788a0004223ed1898890008411da1de83c7b68754008878728880008697a786c41977703202f4023a51523b93a71e00f90f61fe76988700028687a, 0x85d40500028687a8868883c987e8410b37433ae24f77d09d4004413b73168793ab02f0d33e93db1dd3ed88988c88e4343a74050f240500088d14f3a43d177d0d246c88e0003aa3d403388d00009d1c83a502f3b73e988a3db3d81543dc0b988b, 0x8414054337883e685d7444370f645075d24b40485188686909d8543bc84f88f00088186d3c90d788600087c78886d7440ba4503d875d24b88100087a28688684188887c87e3c94057883e674445075d24b4043d888188386986d7b10d7434885, 0x84b45c1692cd24f7453d53eb3ae3170ba4064060003cb8628620003db3d214f89500083b7a089400028728543d8930000550698418920004394382878910003ad3a78601f93ea8900003cb79b79b00083b79779700083b78f78f00087a87e87c, 0x1692cd3f73173f81c81523f93d505702f3a640f00044440385147045118835184b3f73174214423f81c81523f940f0572008503b840c25040f00083b3180572003ac3bf85502f85075741d14d3f81c81c71523b83ab28509d3b6896000458439, 0x40f00044b84b76c45100040344489646c40f45114d41985040a84b76c40f00044440340f14d41985041d1542002373ed46a1e24068514518977624320d176078875e74445045100016645140384b14d3d841985089700044440340f45884b45c, 0x24c16d4431874374708514393f12863b789600083b40f3cc84c16d2ce4493173184483ed03224e2533a63eb43702f1883d585641a00083b3cb40f03084c44045116d2ce0363a63b845a44902f2533173e03d54234687bb8560557ba8513b041a, 0x3b83170324484510003ea24c84c16d2ce2533f94493b831603244889600083b40f3cc89641a16689789841a0003f816b15215344241818b8980003f81c816b1c73f93d53f702f0533a689700045141a41a00031846c41a3171663f73ea3f91c7, 0x3503c53188924664223ab86c31728728589302f0f30d80d73eb4393e81da09c84985240441878f89476c88d7917a18950d68624067943a740f7951f97973b379879b13a40600083b40f3cc41a42345140f00089616684c45116d2ce253449, 0xf302f2860ba3e941a1da7aa43d43a3e80b441a0002863503c54044184173ae25288d20042228789324b78f89476c75d4464507447887917a10d679479579779813a79b3b31f941a1868953f886214d3b941a0004183c54172004223b685c41a, 0x3ab86c41a0f30d74463e88494060003503c57933184228923ab86c3b702f0f30d80d71f81863db3a43ae3d83e885c88d44600083b3c441a0003508914063d52524584572ce40600035089140602f0f341a86c8690698713a63aa3a414f406000, 0x43928689200023685c4161e11e04398920003c535040685844645185c1e18914060003c57570133ec41983c83e41c41a15345777815276a43924b45885c0001fe1e07694570003181ff4664510004184172374460003503c5406793318892466, 0x1657a17a01650004063f18923ab86c3c50d789741840402f3180d313b4204413db0b524f3b74398891e289800002f7aa8503e80d313b8963d28970004200b53b77571c61c83fb3d30d78960003c58921fe4164182368920008924183c91e0437, 0x2520353c77a00004374392863f10004068923c53183f13ab86c02f0d78974044188983e883f8497b974616509c3db88d18431746c8478413a788c3ed1dd1e24371840004204411dd8683ed3a414f18400083b1651650003a30b30d18443ef184, 0x8921847938768693b87a03d502f3ac86389909d88d3a414f8990008694044068921847938763c586303509d3d584113b0b50b88983b64561698990003d23db3c90b53b68958981543d30b90f74378980003dc4160f78980003cb0b80b8000869, 0x13b0b58470573ae3db4203ed46c1540543d389a84b75d88e00083b3c389a00083f7b94184044068921847938763c53ab86c02f84974616509c3db3e92008893ed15488e0b54204377a63d33a784b84776c46c45b0544563b616988e000404406, 0x1683a43b60b524e3b71891c842289d3c93e189e0000d33183fb89d00002f44140089989b0d389889c0003a43aa89589b00083b2361fc3be3ef1da1de3c38990004068921847933f18763c54044188993ab86c88e02f7883b17444500b93e83e6, 0x3a846c0543cc00083b02f3d289c89e3d67a73cc89b3af7aa3af00002f3d289c89e3d67a73c38960d33cc00083b3cb7570b53d23cc8983b63c31687663d646914f89f0518a03c30003d33ee0b98a00003cb15441618c0f70683d745403089f000, 0x4068921847938763f18633d53ab7a025145818400088e4068921847933f18763c50b93cc0b52863e843e7aa41986c1db4033ad0b886300002f4203cc7aa86c8693b83ac86309d3b63bd14f3cc00002f83c3b13e83e685086913b8470573af, 0x7b17a63dc89e0003a94231e01dc41689c0003d318a1523dc41623689800018435187647085186906d86a3ba3a885e28683c7884201da7443f145075d24b4063d51e02354168630002514034564442002cc03144d87f0d540600086906d3c13f1, 0x4162371fe3db3c90d98768894650003d83f123514e3db0d98898760bb3c94371fa0b64413a40334650004238852873a94703c585146544406713c1e089c4162362353f17b175889e3a814e89f3b63fd77d3f100014e1c83b63b83ed05389f000, 0x76c85e03345c45b3b988c1663fe89e00042043789c89c00089c3c98790d73ab89c0000b93ab8631fa13c89c0001843514708518768634372863f63ba3f506d1c83a58630001843514708518633ab7b13a51e03a88984164652368630003f1465, 0x24b76c87c84978f7910d679479579779813a79b3b38413ae03345c40009d40543342089089c0f23e902f0f90d93ab8618798a189c0008810b374325224b89e3ae85103305440089f3db41702f3523ab4421fa8a10001fb23546640135289f000, 0x3ae88a8a600031631746c0528413aa8470d33d50342cd44e8a50001c71c68810b33d202f0d43ab3aa14e8a40008417b88813a50b37432524423523af4718518a30008417b806c4424622520348473d874344e0d587f8a200087a88f0b387e743, 0x3109d3d53ae0ba8a800086c3ab1da02f0ba3d83ae8a62527451693af4428a600089a89386a86986c3ab02f0ba88a8a63a88508a70007938a53df41a8a50008a586c3df1da3df0003173163ab02f0d33aa8a60b33b103244d3df24b3df000, 0x44d76d2cc85140185e06d3df0004204008a58a73df8a63c31da83c3bd8753c30004004208a58a73df8a68a83bd3c33c30004004208a58a73df8a68693b63aa3c33d52522cc3d80b30d53b144d0d43c300086902f0ba3b43d80351694423c33c3, 0x6c40103445c44e24b8a50003df79331631705246c84184788506c4010342cd44e3df0008698a73df8a88413b68a50b30ba3b187f3d50d40d52522cc44d3df0003d88622528953d502f8a50008691da1fc83c83e7838717781fb78524b784445]
private def c_0_1 : List Nat := [0x89386a8ac0004203c33df8a58a93d525286984189a3b603445606c7b84138aa0b383c3b187f1da0d40d540d46c44e1f98ab0003d88621da1fc8711fb14f3fc8aa00086902f0ba3a63ac3b414f09d3b68a900079331631705246c84189a847885, 0x77a77a0008694203c33df8a58ac8ab09d8a93d52520b383c3b11da3c11fb40687625044344d0f90d53e84060004208693c11fb4223ed14f40603445640d06c7b818c4134333f41db4060008693c13b13e684f0f93b940640600083b77c77c000, 0x45b23740d8a400043d4374208417b88a28818a374340625244235218a4633ee8478a30003b61c64208a48693df3a614e0d43aa4060003c34208693df8a58a93d52528ab09d8ac77c4063d83a81fc1da44583c83e85177877977b77a3df0003a3, 0x79479579779813a79b3b389c0f68a53a786088c3f03fe3f21c73b72878a188f00087a87e4054334200f23e902f0f93ab3a51fa8588798a313c8517688a500043d4374208a38a18693df09d3c12352374003c28a406c4428a30002522cc45d40c, 0x87a3c34168922371e03f14578513bf84741941d76646a8a500083b3180577573bf3c63bf00087a84188f1da83c89c7b687540088787288f0001de2363df86c89c00084140542087a87c87e88f0b38497433ae24b09d03378f76c40045c7910d6, 0x8768454033c945b2514497580008ab40543388f7b843742087a8478453c98818761e00b342a3ab20002f3db8760008ab40543388f7b843747087a3c54443f188506745b13c8a645975824b7580008a587a1da89c8ab00040543388f7b8437470, 0x74641986c1db8927b606e8a60004042528693e588f0b41e03e640106e88e8a50003e586d0b40ba3dc88f00089a75887600041a05201375800040542043388f7b84378a57583df1fa8793f10b81e04034050008ab40543388f7b8437420758847, 0x3ae7b224b03376c45c24c4378a18ae00042089a43d42f8768a68ac0538ad0008933ed4228ac8698a68518ab88f8ad83f7b974686c41c1fa8a600088f0f17433dc2527a64428898ad0001e01db3ab41d0b90ba1543d38ab0008ac8698a583f7b9, 0x8b00004208764377b88af3b78b031631746c8b18478b28af00045245b45c44e24b8b200046c8473ee43d1c83fc8511c74664453b606e7458af8723a609c02f86d8b10007937578794108b000005242106906c4378af0008ad4208810b387d3d8, 0x8ad87e4208ae7578b38b40b37433ae24b03376c45c24c8b30003e586d0b40d33e88b40008af4377b246d87d85d8b30004374208af3b98b03163170523b71c818a3fc8511c742544516c4018791524003c27458af0007937573ec87941c152, 0x79579779813a79b3b31db3dc7a64061c63ed4060002873b68414208693df3b81e08a23163170551fa42206740018c1683fd44d1698a20008418a23f14030b88a20008ad87e4208b38693df05209d0138a33c11e02353c241640006c8a44428b3, 0x87e4204064378a37b831631746c8478b28a48817432521698b43fc3521684434060004374203df06c8a48b48a40007b844245331631745b46c8473ee44e1693fc16818c4438b40008b33b68ad87e2878a28810b384974324b78f76c7910d6794, 0x7a71fb75c46c44342278e46d4338518b33ef4330003cb78e78e00086d3ab8401fa8791dc8b77878513ef4058ae8ae0007468b58b63ef8b700085184b79278f75d7914507887448b60003a37927920004051da7572864068b50008b33b68418ad, 0x4330003cb83b09d3c405175731846c46a0541f845106b77d4703d87430d83b04510003cb43940403324b44845c0304510003c585844645185c1e18914460003d83ae03344140077d4334174661fb4330003ae3d877d03340044109d8ae02f3db, 0x3f20001e228542c8910003ae09d3ab02f3e93d80f23a788c18a3d240116c8580004180f620075c0003ae84109d3d883c83e7b78727a777824b84e84b3ef77d4510003ae09d3d843306b4174717a77b841888e3a985f4464012002524224511e2, 0x4334514714173d83ae03309d75c3f22352371fd88d4008827573e91df02f0d44383a52868913eb1861860007574422528910003ae09d3ab02f3e94714174333d80338820f28582003a73b788c1853d23a684b05376c45c8914383f228624c42c, 0x25028789342c4013b924b8b888188e0f70f314c78f76c7911858820d63f97941f979579c79779b79813a14c0007b276d7861da8b740475d24b8b80001da45087d7447888b70003c941a3b785245c2ce2534013b988e18a75c0003e746b3f2000, 0x40b8823b72533e91513b90b61853eb3fe1c74460003ae06b4660544224434714173d803309d14c2352374461df88d40b85d8823c941a3b72533e98520b689e3eb1c714c0003ae06b4660543f24224434334514713d803309d3ab02f3e975c286, 0x3d84664220543f214c4463ab02f3e975c85d8820f28588401e23a73b774688c1852853d23f942c84b1f978f89476c79c7917a179b0d613a79479879579714c00041741885f75c0003ae4660544224434714174333d803309d2352374461df88d, 0x86986c3bd2367a73a53b702f1dc3d63db89a0360b376d4460f106e4394031e075c0003db4170f14460008694338ac0134330007b786986586a16743300083b1671670004273e71860003d83ae18646614c77d14c0004334513ae06b47141709d, 0x76f1fe3188474683f784b24b1657703f63db3d37720bb77342245b06e4034680003cb7727720003a376f76f00078383c83e77878578476d7a787186c79c74384b85e3fd3173fb14e3bd84e77d79c0001531ff3fd79c00078383c83e778785784, 0x84e41100086941983c83e78386c7a73bd77823678578475c14e4683b63a41521c81dc41a76d76e74376f84b24b7703fe3f57720b677344616606e40344600078383c83e77878578486986c3bd2367a741914e3b61dc41a3c976d76e79c1fa743, 0xba75c40442477d75c00009d3a53b70ba0f875c3ef85146e88247075c00009d3b73a50d805444244142024d75c00043843906e43200086941a8937b543143206e43100083b78246800083c83e41143377874341a8727a784b2864463ef3ba77d, 0x83d18643d7b541146878177f3e586941a86d8932860b587f4314328513ba3f53f675c43100009d1c83a588c13b3b70ba02f75c1543ac3d603216d3e284e4414560540f24243ef46d85175c00088c1c875c06b41818c88247175c00009d3a53b7, 0x4270004243d83ae0f93e93db0d20b489f85885f24b8b90002522cd0353b745c16c16b3fd85f00083d43d7b518643128624f43286a8853c941a7827b805206c44c45b03445385800016746878177f87f3b10b678200086a89341a055013432000, 0x3ed87b3e91c874b89f00042728641a86986a01375809d44124f24e03145d24c8ba85744d44e3188570008571ff3d58570003c140d1e28ba00028641a86986a01383d7b543288542706c78275809d44124f24e03145d40145b44e1ff3c140d237, 0x46c40589f41888e8923c545686686c3e78470142523d93b774b16b0140003ae3d877d42440546c03340044114c09d8b93dc89f41d3db1f91db02f3ee3a53ab15289f0003ae3d877d42440503340044109d7a723589f8b33ab2521dd85702f3b7, 0x4243d83ae3ab40102f2523e93a641a3b71c824b16c8663d386b0004040d23a90f24713500f93db85f40144286684186b09d86600084106a3a618775c1513fb3b986b86b00076c45b06e45c3a67451878660003d83ae03309d44140077d424, 0x24b8662373dc8660003ae09d01414c35006a46c86b3d842489f0338b915288c3dc3a60f989f00046c4243d83ae8b984b76c45c45b3a70f98663e98b90003fc3d31510f93db8b90008728914183a91fe8473ab40102f0d72523a63a73b71c889f, 0x3ae3d33d81c716c3d14010f318b4414617450684390680001c88b93d18560f98ba0001c81c63fb8b90003db3a615189f0003d83ae3a53b702f3db3a623518788d3eb0b586b00014c01406a3503ae09d3d842446c86b89f3a53b702f8ac3e93db, 0x1520300003a90300300008727573183b78563ab41802f3a63ac1c81e20300300003cb83b3ee3b905146a0683c41fe1ff31740303044844a2cc45a8523f684b3d80d80d13b003000083b3cb3b73ee3b90513ab3be7930d731846c46a0d83171f8, 0x14c3ae09d3d801435006a8660540303ab40102f3e93a675c1873fb3eb0512522850b543e3d10b40d70d24394620f20140003d83c93b70d716c3d30510003ae86605414c01406a3d803309d86b89f0f43d414e3eb1dc3c98ba3ed0300f93dc3d1, 0x3dc3d10003d83ae03314c01403009d3a63c43a53ab89f3c400002f3db3e901414c3d83ae03309d75c3be3c43c93b73183168b93c40000b93ee2003180d24188823524623c40003a73d384b76c45c45b3be00088e3523b000005306a441030000, 0x3d83ae09d03301406b44140077d8ae02f3e93db7a71fb0303ef3fc40575c8b374b85788401400084b85144f0300003d83ae03309d14c0140308723b03c402f3a53ab3d10543164248910140004410f43d414e3eb1dc3c93183c53fb0f9152, 0x1e08423f33ea0b31f93d088584a0f24343c40003c48408788770b379f8743d114c43e8b61e225340c14c0008501da7663ef3ba3e746b1fc0540d53aa3d10008408788411db4197aa84901416514c40a24c3c400087779f8748498b60d144e14c, 0x7a787186c83c4193ee1db1e084279c4213c91532363e13ca84a15300083b3ca3ca0008417aa41986c14d2363c43ea0003c48753c400041c41986c7a78713c43a53b786702f1e11e077742e3c83d40540b542c3c40001531523bc3b93a71db, 0x44f8407aa8497467473ae1650b37497433c87b27b374c41b74d7b445a75075277741d1db75345a0001542371e23cf3b802f8693ab77700014d18541d0f61541e22003ed45a0007b63c27aa44f00084114c0147aa3ea3ca3a740a0007a61533ca, 0x74306b7b247046d7b374c74d7501853ea00074e75075277741d1542373cf3ab02f7500007531db75442e7551f944b75677700044f45a41983e7877b714d77885e84b8517438744453c43e91fc15023602f3eb3cd86c3ce0b68691c83b845a000, 0x40a86909d85e3b53b48510f97504710f20f60008408788414198774517b645a3b90bb1db42243e0d93ca8698758711de7501fb3eb7500007aa23615086c85e09d75000084145a3ea45a00084109d8403ea0148778497467470d11658440b3749, 0x4198481db45786c8698712001e242a3b50008408788413e73a71db4197aa01441d0b30d12001e242d3a700045a3a784114c0143e97aa0bb0d984842a3a70003e78408788770b33d10d143e42b1e21f941d14c0008408788410f614c0147aa787, 0x7880f67b63ea3b93a70008408788410f67b63ad44f7aa84909d0147a60b379f8740d11651c718b06b40d13c14c3183168b94413fb85403216b40c4011fd0f600044d42d25314c0008410f63a73b57aa01414c1db74b41d1542001e23ed0f6000, 0x5746c46700075a78883e77884342b44584b3a73fd4677b847106e35218c8718733bb45a0008740d17a440a42b00083b7a340a00075a78884083e7787874198418770f68784517b63b93a714d85e3c83c485184b1501de4453eb1fc3a700075a, 0x7807650003e543a43d7630b47643e876400076413b86986d7640003b18ac4328857b88764200f40f54717640007b57527630003e53e60b475200075076475000083b7507500003a376575000083b76374b0003a775a7888430b342b45a432848, 0x86600087a7634453e53d879c3e80b443143d43286a42742344e7a33517b845b03445384a00041a8937a300087a0f50b78ad79c00083d78086909d86a78278100041a89343c7aa86d3e58502860b53ef3e81f80b41867800007657817770003a3, 0x86d83f7b987700087a76379c13b0b786d8ad8693b14320f43c54717b886b00075a7448660008501f87813ef3a886686b78100024f0b71de3d486b00046877783d77f84a87a7637800b71de2868693d486686a24e44e45d45b86600075741a055, 0x77f84a3ef42485184b3d88848698ac43b75743076305506706c8ae0003e586d41a7a313b8ac43e3e84310b488400046877783d77f84a85884a00046877783d77f3e587a8580b43e886b01489a8772863b141a86985800002f89a7460b686a869, 0x43e2537570d78b97692530003173163fd3fc1c876900041986c7a73d63db25324e84a87023644c40b7692530001ff05686c84a00074b75087f0140541f83f276100046877783d77f7888664508ae84a75f3ef42476185176275f00046877783d, 0x46877783d77f8848698ac43b7577630560550673ba7b806c85146e43b0001f846877783d77f84b8583ba8ae88486909d86a78289a8ba0003ba46877783d77f01476189a8773b186986d2538ae0003ef02f3e93a83d20b53b71c83f63d30b4, 0x46877783d77f85843086986d41a8840b53ae7614300003b186a02f0b63de3dd2cd43000046877783d77f3e51f88ba4043d843b87a79c76387f3e80b443143d42786a8ac43235106b7a34233ee4303c17b88511dd3bb3d415403140d45345b427, 0x40443175f87445078886676400085824b75d75f00083d41e77f4310003d17aa41e42700074b7503e57643dd3f241e1868420b43e80b70d54243ef85141e00046877783d77f78175f4274304043d843b86b28687f3dd41a7570310d83de3dd000, 0x84387f79f8860008723b179f86b00013b0b30ba74b3e57503e83b77591da88606776985d0f74340b442c78179c0002863b775778886d74445075d24b8524043d80f80b73e80d78853ee44e85d1c816b46e4538511663fe781000467468427777, 0x86b8860d174b3e575087f3e83d10b93f601175c2853f50110003f63ba3ef8860d101174b3e575087f3fe3d175c0110000d178874b75087f8660544504203eb75e06a06b7624394710110110003a301101100075d75e76075e0003e73f286e054, 0x8860003a876179c7aa86c7a72363d63d43aa03286b00001489b79c0003b77571c63173eb76000042442b78841e8663d145040475d84b3ba06a03575905644218475c00009d05603584144206c75900086d01106a00002f13b79c3ef3ba0d8759, 0x42475c3a876186d02f2533d23b176086b8bb0541f889a86f8bb00002f3d20148413db8868ba0b98bb0004397b806e4718ba00002f3d23ef86b2537603f28963eb1f81870f30143db8418860b942c0d705744244342225086b0003d33dc154, 0x8bb42484b8423a81db41c2361de86c89a09d8bd0007b543d43341a8722868ba8bb00001441189a41100075c4247888664508bb85001440484b75d89a43043000075c4243a87618bb86909d8bc3b13d88771f886f8bb0007590560351844428bc, 0x4118bd43c43a43d89a1db41c1fc2363eb86c86209d3a84110007874194337a341a86c43c2861dc41c1e08bb8518bf74e3d043c00014d1db3f68bf0007878bd8513a83ef87a8be06b3bd89a1de8bd00041989c3bd41c8571db43d8be000419445, 0xd71e23dc0680003b73ab06802f1c83a60680003c93e179a0000d30b53c90d30007923a51517960003ab3d503579200074a79b74a0003cb79a74a00074879774800083b7967480007920d643c00084078974674887878a41983e74a77874c74d, 0xd800001440484b84176c45b45c1693a43b62cd4243ae8bc06802f0b67923a53b84383b00f44428923177b88b946184706800001484b84176c45b45c1693a43b62cd3ae3a63db7960d30b579a3b71c88b915189d0684018890680003ab0680d8, 0x75c4307aa01484140441184984b89478f76c7a179145b43c45c7941697953b63a474879813a74a3b30688ba0d83db3e987843e4361e27b84180680001db0b43dc8780003ae0b643e1db0d83dc0d800040476c1db24c41845c0f90334718417b8, 0x44046245b35206c3d74714630d90f78517b10573d23ac3ab3a51518c100042084543740324c2514498c10002cd2523f684b76c45c45b8c00003ae4040147923a57960d889d1c64173a40f40f98928bd0003dc3d315289d0003db3d21510d8000, 0x550138c30003a53b77a63ee0d78c04420f71843518c14703f68518c20008474052864208c18c24371db1e04193c34061da1fc43289a46c0538c10008472864208454057b846235206c4630578728ac1da4068c20008474208458c17b846d, 0x8c58c00b92878637a04014423f10557a00003ee8c03f60558c14423511848c000006c8c53ee8c00554428c500006c8698ac0b92877a04420553fd7593ba85e24b3de8c50008c28c33ec8853fd3ee06c7b87593174343a83f20b40d13e58c4, 0x9e78575c0001db3f68bf1543fe43000042475c4307aa0144043ae8418bc06888b3d202f7923a589d8c44397b80f94710680003f53d20bb8c40004243ae4048bc0148418bd02f89b3db3e92538863b61c68c015488b88b0008c28c47a08c0, 0x76f77076b77186987141985184b8624394453d87b81fc4554717763eb7751dd7743b83f718c8483ee4550003cb77577500087286c23645101444677100076b77276b0003cb77176b00075c76b75c00076b78476b00083b76b76b00075c78375c, 0x7b88c700041c7718698713c63a83ef8c50567b806c7594623d884887042c8c600009d84140303440118406d8c50003a788b4367b83c54393b588b00075a78842442b3a74191db8ba8728714304553bd87588b00075a78841178783e77875c76e, 0x7594628c813c3d88481fc44c8c600086909d8713b614f8543fe3d33d716677316600041c7718698713c68c74553a83ef8c68c50567b806c7594624428c83d88480341fc44c45500044242124d8c800041c77186987178743e1dd8c6851439436, 0x3c583c87209d0131502873fb3b843818c8c70004047aa4458413bd7b82361501fc47186c85e06e35205687142146214f8473b828728542c15000045575a78841178783e77875c76e76f77076b41c7718698713c63a81663ef8c50567b806c, 0x8698713c678383e77878578476d85e24b0b38513b402f3d50344583e40f97b84713b40003a775a78845584342b4248c600041c75a78883e7787874117718698713c64558c685184b8624453d81fc3eb1dd3c74388c50568c73527b8462848455, 0x8c900088b8c68c90003a775a78883e77875c78741c8c646741177176e87c24b3b409d76f2361de8aa3b67708c586276b7b806c16642c8480554628c60003d88704458aa09d06b87277140003205344d8aa0003d88413bd4461de8aa3b68aa000, 0x84a83e77824b3a78cc7712361de09d0133eb8a91503d54580341500003a775a7883bd87541086c85c1e18cc00075a78841187c3a78cb3bd87586c4251e13b78cb0001de1fc8623eb8cb00083c7907900007648438ca0007648c97640000688c9, 0x3b13d502f8d00008713c63c600084346877743178886645075e8ce85106a3ba3ef09d06d05687f0d50f54204418c88cf0007628cd8ce0003e746085d46d46e3518cd00075a7908c678878f88b41115024b4458cc00075a78841187c8cb3a8870, 0x4434222508d00008693f20520138ac09d3e774b7500318d04423f106935285d8b545f4713ba85145f0003f23e78693b174b7503160d401387f3d48ac09d0318d04423f106935285d8b54718cf8d18d20003ae3a88518507878d1000869031, 0x6c85d8d345345b44e84b24b3ef06900003444e84b03524b3ba8d30000698693b174b75087f8778418d23e702f01345f4420348d04440f40f98b54008c98cf2cd3e48d200086306c45f0008d23f28693b105201345f3d44000f40698d0442069, 0x8da0004024431fd8d90001fe06742c7b81db1e04348d80000563a87648d68d70000d50f50b74208d60008507668d50008c98513ba3ef0568d40008693c68493f20691fa8d200074b7507888664508693b13e73f206984187f87775d8d2317067, 0x79179f85e76743c79479574879813a74a3b38da3168dd8b43fc28718c4223de0003178453168473fc7691688dc8dd0007573b78c30563fd8858db18c4014024431fd8dc0008857b835206c4713b78517688db0004208d842c0f43dc8548d9168, 0x85184b8b643f8dd8de00009d8653a841e79f8650003dd89a8dd00005506706c7b846e8d53de8517644048d73ae3de00084b78f76c79045b06845c1697458d70008d505506706c7b846e8d445345b02f3d58698d744e3fd24b87b78f3de45c, 0x3e589a43d09d0b486d41a3e402f8ac0363e38e50008c98cc3d88588e40008c98cc1da0143d83ae3dc41884124b7b88d787b76c4154713b68e21c618c8c08e30003fe3d28e10f98e20003d38608e10008517878508df0148e00008508de3d88df, 0x85d4528e30003e73f23c53fd7b88e647131618c3fc8e70007b847135206e4218ac8e60000681da8bc1f87a33e786e86a86e0008cc0681da87a8503a87aa44577f8e53f228631777e77f00046877783d77f3a88e578086909d86a78277f000763, 0x8658e086e3de0008e38c98cc41187a8e43e576385077f3a886e8e78dd3dd09d43d86d41a0b41e02523e84011840f38e689786e0008c98cc8e341187a3e57638e485077f3a886e8e78dd3dd09d03343d86d41a0b41e12523e83d740145b1840f3, 0x46e8d445345b86902f3d53c63de85b8658dd87f3aa3a48d57430b31fa86287b44c7a242c0f98548d91683de00005506706c7b846e8d486909d3c18551da8658650000672351fd85b3aa3d40f90528d942224e0bb42c85b0004687773de4318dd, 0x4244398564697571f81e041841800009d01444f0d11650b305542e44e14c14c00086902f3d53c68d23de84109d85b2373c244f3ad4278507663e58e43de00041186574b7508e40003dd43d43a0b48650003c18554273a885b00005506706c7b8, 0x43409e8948c33e57838858408497a17b87468511654713e90f985900084b76c45b8568c34443ee06c7b80b443443400084b76c45b45c16909e7838698ac8b675d45074478809c0337453a43b64240b575979241844f8560003cb85944f0003c5, 0xf63c83c80008693de3b13a614c4013c68413a70f609d7aa3b984f14c00005506c0673c60008693de3b18403ac3a63c68d21512352371fd7aa74614c84105506706c7b846e4538d474345b87b3d740b3b685916818c8d914c0008c28c084b856, 0x8e40008dd87f7808778693b18d20003f27807a389a86a42605378000014c86909d0520313f28c205503444c8c20003a78c24278503a88c20003a74687770147644313de78886645075e7628513bb3bc84f8c20003a74687774313c80b33de000, 0x3ca0133ca0000143d83bd77145106d8738e600084387186986c2364510144464510008c28413c60550677b846e8d414c03486940a7653f24473178d38ac7a44318e476500078874b7508664508e43d875f8e400074b7508501da3a841a8d209d, 0x77076b4190f61db16687286c4462360148e90008c63a778741988b3ca8511db3a84304238e68718e78698e800087286c4462364108e700075a78888b84341178783e77875c76e76f77076b8513a83ef8e684a41943e3f377314d8e13f63b5287, 0x8e90d18d687f8e90008414513d83ae3db85802f87b7923b68e914e3513a58910568e90002364054204068798e900041187c78785185e4198e941c3bd8751db06b42c4238888e788800041187c1de8e942c8e900041185e78783e77875c76e76f, 0x3c600024b2cd76c45c45b8ed00044e45a1f83ae7434048d687f8ec00045a8eb45a00075a78883e7784118e824b87c1508cb3a88703f28888ea8eb00087084a40506b3518413bd4468e94421de7714283eb03484814f3e442c8548ea0004511f8, 0x8cf4338b57650000d10f587f4330004687774314277640f58d60b74058b54203c64063168418c33fc44d3fd44e16d3c60008b34053c600014c8c28410550347653c603505644e14c0008c28413c60550677b846e8d414c0348ec8ed8dd89a433, 0x7653f28493b187f78b8c20d58ee7650008d68ec3e48ee00045b45d2ce0364423b106d02f86d8ec00074b7508c986e8d41da8d600074b7507888664503d875f8d400074b75075702f0d40f986d8d006d4428c200086914c0138ac1f83d8743404, 0x14f3bc3f42867578c33173fb3f40002373df3eb3f41fb1e20b442242a0f98473a93f400076514c44406c4428690138ac3f24478d345a85b8493b10691fc1fb3ae8d00d50f93e806900044406c7b846e14c4428690138ac78d09d03544e45a78c, 0x86645075d84b06a3ba0357594011843c70000d174b7502373f413b0d50f586d3d54204418691dd0b724d3c775705624d0000d174b7503e53e83f43dd43a43d0b43f40000d13e887f74b7507888664503e575e76285106a86909d3b13bb3ba154, 0x3ae3db89b8952353b60d33ab3d50350d30008690148418ba1e243806e3b03c53c70573ed1e200001423514f3ab4013a43b60b50d33b78b91c80513c70002370d178874b7508661f845024d40475f3c73dd88443d8691e286a24d00074b750788, 0x1e28693d82373ae7920148413f47b806e46f4228511fb86b3f40003d82373ae7920143f40f33af4708513f40003d82374013c72cd3ed0302003a93f40000143d83ae4414000300d302f7921fa8791dc3b614e3a503506d4420300000143d8, 0x3f425387b1e20008598693f47a08c30133fd3ee3178548b93f400085984b8564341c789476c8c30133e53fb45b7a105231745c8513b64093f400024d23778874b7508661f84503d80143ae75f87f79202f3b18691e23f47a31dd8b63b68951e2, 0xf806900086914c0138ac44406c4427650691e28d344e45c2cd06900014c4428690138ac45a85b1f83ae7640d18cf8b589143340d0311e23d41e20003d44000f53d40001e284024d2371f87463d80143ae8b684179202f79c3d28958861543b6, 0x3bb3bc1541e20000693e786914c0138ac1e23ae8d18d58cc1e200014c0690b88471e24627b84034423e78690138ac76484385b20046c0d124d8cf3d48b50314331e200014c01306c45f1848d10f81e200014c01306903444206c45f3c506d8d1, 0x3d802f3db79c3d22538867603b60b98a089542c4231543170f740944242a2cd0304330001870f33a94427b82cd45440b45b42a00016d16840b4090007648434687774314277888cf86645075e75f8ce85106a86914c3c68b587f06b1e285b3c2, 0x45c84b24b3f63d31db0bb43e78b0002ce45b45344276c7b884b24b3f13f63188617650007aa2cc79f7680144423b63173161683fc45f0003a43aa00f4470003a300f00f0000d80142352371513aa3dc3f58c41df0b642c757317434000014841, 0x41d3ae3d84000f440241706b84146f89a0b686a4220360570d444c46f00040006b84135102f78b78c3a50354420550563f17b845346f45b85145c3ef24b46f0001c815240b0362ce45b3b845344276c78e84b24b4483ef31778c00076540b, 0x7963a53db1c84340f985345f0000f97994340003d83ae3d202f7923a589d8c43ef8ae06843441d00f00f0003ab3f10143a53fe4470d88413d83ee1523dc0f940200f3f53ed87b0d442c00f0003ab3f13a50d886d0140b63b642c00f45f46f00f, 0x1da74309c0143db8418d73d28867a000003506d05544278e0003a88d606d3513af86d78d0003ef43378c0004334443f188542378b2514330003ae3d801479240106d3af35178b0003ae3d87598e643300f7923a545f89d4330000148413ae3d8, 0x1db7aa41d4042378ed4018950003d88d486b8840008c98cf8e03a83ef76174b75001478c84178d78e86d02f2533d23b13b676085b0571c60d70b98594428618d086b00018718c4378610007a08e60143db8df88685b0007648c986e8b88d68cc, 0x8958e08d13e50b489b8848f08ee13c8913d73ef1db1e01f84133e77b84448950008848e08d18d33ef8ef2861da1e109d06b8e57928978f00008d41da8d28ef0003171f83f28d30004218e43ef3173f21f83d886b89b0007648c98e386e8d68cc, 0x6be6bf0006bd0736be0008326bd6bd0006bd6be6bf3616bd0003cb08972900072872972a38e7280008483a77b88e705506c4628f00002522863d81e189b41187a43d3e50b42513e42510001da75a3a786c7888693b409d8713bd3b614f89b000, 0x3863656dd83100035335a6c66cd37d8220006bd8317350006bd82273400083a71e73300073373473539a71e00083872871d0008366fe71c00071c71d71e3796fe0008346fc6fd0006fc6fd6fe36d6fc0006bd8338320006bd20672a0003cb, 0x7294192207337350004196bf72a71d73300083b71c4b771d0007e57fa7fd80e81682a83282b81781a6fd83582c81b71c82d81c83782e81e71d83982f82173383073473583671c0006bd8368360008228343923716a56cd3658360008316b1834, 0x41c75a78883e77875c7874197fd41177176e3b487c24b86909d76f8aa2361de8713b67708c514f86276b7b83fe16677377442c7758487764281660006bf72872975a7888430b38bb87a2712594ce7fd00083b71c4ce4ce0006bd259259000728, 0x7d06c180f00080000981080e00071c00900900071c80f8000007e78017fd0007357e87e67e700071c0077e60007357e673500071c7e67e600071c7e773500071c80045500071c6c03b400075a7887351664558438744247890d178a166000735, 0x3917ea0000086956ad0006958166ad7ea00a7d77e98127d67357d36950008127d07d28120007e97d17358120007d881200a00a00071c00a00a00071c8117d800071c6ad6ad0006ad7d86ad00071c6ad81600071c69569500082a7d0008008000, 0x6bb1233902341395215210003b44b73626bc6bb3a281700071c3614b70003613636c03610003cb0580580006bd0580580003cb71c83b41972869e0892204b70890002363b42082076bc6bb8123a223413912339052181600071c69d8120006ad, 0x34230081608905852169c39081282b03867d39b38382c82d3566ca52100035c35d70682d0006ad6c76de37082c00069c80e7ea4557fd69a81e38382a6a382b00038538c69c82a0006ad6b26a639181e00071c69c69c0003b44b73628178126bc, 0x3557e50003b44b73626ab6ac8368360006bc6bb39983600082e83583500030f82f83083270d83500030727d3455f08320006ad3708300006ad34b82f0006ad30f30f0006ad28082e0004512368703f284a7284192203a71663b478780e80f7ea, 0x83583681669c0898386ac69a81e38282a6a352100083669c3908123b480f7288387268396a338b6a56b137d39973783800082c82d3566ca6c337e8390004557fd80f38f2757e583726435d0724e48380006ce70d3648370007e569b6df69d6e1, 0x7e77f77f70007f683800071c7f67f600071c6a16a10004557fd80e80f8357ea81600075a78815041187c8cb3a887083e77824b3f28ea88884884a7284192203a71667297874557fd80e80f7711de45109d01306d0b83eb8a94623e414f3d2521, 0x6a80003bd07505435d32d2e96905d70422f720571d8c50003908124b74557fd80e81e82b83a6ac69a38282a6a386200082f30f82e8326a17f77fc7fb83825f3272de5ea83a0008307ea6ce83800071c7fb7fb00071c7fc7fc0008387f77f7000, 0x630003cb06306273706200037e09227a4d327a0003a23626af6978f170970637937870738b70c71b38236b6cb8f200035635d6ca8f10002363bd07536269535133d22338f38c8c570d3836a837c27630072872b5f67291e571d8c500071c6a8, 0x3f141945743728541a1f94708517b13a805746c05446103240246a1fe36207525b6976af4d92632802828c56de3566da38738e8f237e27a6a82764d30910627370638f332d62a37870b39f34874073262d27d27a0007137143788f30003cb090, 0x3bd8758723a741087c7284192201663b44557fd80e80f3908124b707425a0898621e528038f33d7e52058373002783835f608900032d20535d5d72050004b739086c3b472683927a6a36b138b2800006957a78712363bd35141640088709b3a2, 0x8483ef46c8c10578c387215000075a78883e77841124b87c3a71663b47874557fd80e8cb3a884a8701503f28ea8885213bd87506b8724204008c10578c83b788981608969c83636234230027881e27d3453075ef0890007878164008c875a788]
private def c_0_2 : List Nat := [0x8711c88693f886c8e78483f108900075a7884190898430b38bb87a1db0890003a775a78883e77878741187c24b0894458513a88aa1507712361de45106d3eb40114f0343fc44e2000890007878513a775a7883bd87541006b86c3f1150150000, 0x4282c5210003cb01c01c0008c60894307874557fd80e80f27d34530746a83732d2642e95ed4d90003423002785ef46a0006fc1666e22804300006bd35328000071c69e1660003a778741908988b8518433a83ef8e684a3ca1db8bf4303f63fe, 0x6ad1a28880003a31a21a200050116253f5397b18620006ad2a17b10003a31621620006ad2e62e600075a78883e77841923e5931d01cf7201d000072071a62d3887076a238069e0006bd35a62d0000cc0ae0ec5ef62a00032d2e935f6c4691358, 0x69c4b781280e81e3624304557fd83769e75a78841145878734230062a3a77333a883e77880f1d05ec0c42e68620ed67135e2195d81d00007076710427b163b6710006ad0ed0ed0008628888bb4fc53f1628620006ad1638bb0003a3163163000, 0x8698713a88aa87c1de3eb14f3fe7733b889c2368c608943016672b3a74194557fd80f72869c4b781222133a73301c52183734230027862a1d01772190e04fc1625397b15966762312347421d00006ad32b2190003a31771770008c608972b166, 0x4198c608916672a72b3a77712361de8690558c30b83eb4288718a94583e414f2003d58633fe3b83d246c7730158164431d038e38f8127267274b71063a223413951201500080e75a78841183e77824b4584d981e78781675c76e76f77076b771, 0x6fb51200009b3a26db4e635835726382c6c61ee62d35e3786097202e932b0006ad26326300002f8723a78c60891666bf72b38e38f8127267274b71063a213909b48e1d000075a78841183e77824b3a88aa87c8f08483e778775c76e76f77076b, 0x71a37937b71f74170d4b73616b76b06a437569b82c7073583866db72c39069b0003b452169b38f6db36e3576d869b00060967637c69b00069667139467600071c6a767100071c69b6090006ca6c338052100071c3613626b7361000358357, 0x8f582c3586cb35f35e7078f60007d06fc6fe28062d6d28f50008c509b7428f40003cb0988c500036272751273c6db39f8628a90006ae6a239370a37235e35f70583738086200036232b51273c6db6c43a035f69b6a732b0006ae6963886a7, 0x1893fe1d069c4b736281208a27273314432b6b07423886a76a237f8a98f42318f76db4e63580b124a82c47f5a41ee0bf2381555400150006bd1551550006bd2382380006ad24a24a0006ad0b10b10003626a23938f638086273739f3927328f7, 0x41183e77878724b0158518cb44501500075a78841187c8f083e77824b8483e74198c608916672a3a76bf43072b7874557fd80e80f7283a88aa0153bd09d8727a786c0571e11fe46c3b785c4294218164d988906b89881e42040088a03245d402, 0x2e932d2a263908900075a78801584342b4674240150003a775a78883e77875c78741176e76f77076b0158e824b8eb44e44545b85145d7733fd16d3fe0150008c67874198483b501588b3ca8513a83ef8bf3f68e684a3fe3f81c801500075a788, 0x39082c72670642942b0004b73b435635c6ca6c337e32b6a337838b71b4290004b73b46b135635c38b6ca6a337e32b0003838392720004b78124557fd80e3b41663621d081e3423002b51891ee0006ab6ac3841d00003452bc30763c189000, 0x71c00600600060972b6df7e539069c6e035485c0004e638a3726c47a70006cc70b7207133836c770639038e70762d3b46a03563626e74e636c5405a40006a56b13975400006af69738a4e600074272682a73c71b3714d900035c373698467, 0x6fc6ff2808fa0008f739c6eb6a86763546da6ea3948f90006a96ec4b76a839b6716ea3558f800071c6a96a90006fc6aa6ed2808f700071c6aa6aa0007356ce70d8cb72b6df7e536e3906e06df00088b3857e88cb0007d07e600638537c70d88b, 0x37c72845572b80237d80380d80580b8068098078fd0006bd80980900071c8058050007ea3a16a86973838fc00085c7356df37c8cb8f78f839c6a86eb8f98fb36e36d3546fa6966713956df0008f78f839c6a86da8fa6ea3b43953626b28fb000, 0x39d7408fd00071c82882800082a8fd70d8fc8fc00082a70d72071a6c539f71b73c4d962d3a26a569739938f5a46a837c8123558fd8fd0006c335d35c7206da39f7136cc3697a782d82a6df71b8fc73c7d062d4d93716a53a27396f66975a46a8, 0x8ff0007d03646de6c73708ff00080e4557fd3003422b518981e80f0897ea3b41661ee69c3908122726a338b6b171b42b8fe3556c56dc37842b00038f6c36da8fc8fe00035d4678fc8286a17e78fd82971a37c38c6ce69736b3726c48fc00039f, 0x4557fd80e3003422b518980f0899029039040003908124b780e81e38f3836096a338b8fe71b3553606c59030004557fd80e80f72b43038f82c8ff3272de29990070d32d2a22e99019020003272992de6349010003423002b56369000006ad8ff, 0x6a29053889066a46b069b71a6c470a35751239c6cd37818900039e39d36681e73b6c46db37535f71a90600069c4b78124557fd3b46a26716098fa3889058ff3899050004b76b06a481e69b6c43575126f239990500035e35f71b69b69b00042b, 0x85c43042b3908126e17067264b79049073b432b35c3a23786af38738b71932b0004b72803606cd3826cb6a337938738b71990700036e36f6ff9040006e069c35842b00042b80e4557fd3003422b518981e80f0897ea90469c4b7362812609380, 0x143d88d48de3ef90a0008d601580e80f9082162271f820f8cd32d3423275cb9090008d674b7507888664500143d88d48de8ae43375e75d3e78ce18990800080e80f7ea3423002b508918982c32b9081890003272de29963690800069a6c76fc, 0x3f290d05478d90d0003176a36cb68a38737a30370990d00001590890a90c00080e7ea8124b769c80f72b43038f82c72672790970670737890b0008d601580e80f90990a85021622720f3a83ef8e41da2868d206b42f32d3423275cb9090008d6, 0x2710807294da90f0003cb0800800008d680e34280f32d0158503a82272166cb37a90985c82b69c5cb90d90e3ef3b48e41da1cd2673562868d261c06b90d00001572890a8503ef8e41da28687a43d7632712597296bf4ce90e0008503a81f81e8, 0x90f1f87618463f205431730384178d67d7294420370bd48812011f86d0350343e403700083b71c4884880006bd0bd0bd0003cb0370370006bd03703700001585037b6fc72890e3ef3b46a56b18e41da26735637d39928687a43d6ff710763260, 0x3790d7260370008fb37c38f69c90d0006df85c37c6a16c88f78f838583039c8f98fb6eb36e36d6fa8fb0008d60158503a80378cd8d53dd8d242f06b0370000158503a869c6a338b90985c3876cb37a71970982b8d63e580e72834290d05b31a, 0x8cd0541fc3173032d734284178d67d4423204002cd2cc8ec3e34443e48c20370008503a84b78d68e41da2861e18ac8d286907406b0923c34bd2088080008058098050006bd80880500080480580400071c80480400090c90b80e7ea8124b7909, 0x2eb30a58390c0006c66cd37d80c00080a80c70880d8090006cb90b8124b769c6a338b01590c8503a880e22782b8d64557fd80f72837a03782c90d38f5218026098033558047006c580637b80770c80537d80a80b80d70e8083ef1f87613e73f2, 0x3b68413177618d63f642385d90c3fe3d20f402f8c241286d14d7593d78ec3ca0003ef3178c93514423b57573d23f50d40f42504430f40004197878c68e88513ca8483b53a83ef8bf3f68e684a3fe1c83f83b50001c81a61bc8615d3154409443, 0x7410b42872712593d33f51bf1971a649b5e156621990c61f61d18731d2766145660006ad2762760004557fd80e23a25d59124416055090c0003a31601600004557fd01580f5cb1ce56661a25d56600017b17c4005e144f1683c05e10003a8054, 0x45075d90e3177573a80548417284557fd80f80e80280380480680780581236071b38680937d7126a280c3597414b769c38b3e53b63ca28756643e3ca0006bf7287294557fd80f80e80280380480680780581236071b38680937d71260980c359, 0x80f82c90b8124b782b69c8d64557fd01570632b8ff42936071b38b6a36af27239639b37590e9088502271f820f3a88463e73f28cd7610541fc3173423278418d27571da3ca0b586d86906d3b14420d40350348d04443e40f93ca000015788866, 0x42990935d82c52182a36d36673c6fa6c571937842900003790b8124b769c6a338b82b80e7ea4557fd3ca82a8fe73c71b36e36d6fa6c537842900090b8124b769c6a338b82b4557fd6cb0373ca38f82a60971b8fe37b3556c503700080e7ea726, 0x90b03738327282c7263ca3b46099098fa6e136e5660370006fc4b727239b3b46a28fa9074295660003873676a36af70b3964290008124b769c80f03742938f82c3ca9096e190403700003790b8124b769c6a338b82b80e7ea4557fd80f7e5609, 0x8d60157888664503e580f7288502161f820f3a83f28cd0543173278418d27296bf75d5e18ec3e461f11f4888090006bd10061f0002a229958f5e100032d33047046d85d3300003593676f25660003643688fa3ca0008124b769c80e80f7ea82b, 0x42b85c4303908127266e14b790f38b3866a36af7418393a23a036c9106f990b00038237e7326a238636774191000073c73237d39973790f0002bc30734563a90c0001894557fd83770d32b3453072bc90982f30f63d90b0006ad2c590900090e, 0x80f8124b769c38f82c37e0378d60157888664504557fd83069a7268393b46a23873ca6af3a239672773138290e5666e16c53607123308090143d88d48de8ae43375e75d3e78ce90b5660001894557fd80f72882c90b83032d2a22e969a90190c, 0x6098378023828038048068078059119126a56ac38635d80a6c37003555660006f42803597009120006094557fd80e91036481e91100035635d6c39100000378124b769c4557fd80f38f5668377064303827148093605660003b46ac839809000, 0x6ce70d6fc85c4306e190438c9077069140008124b76a369c4557fd80e80f7283b416638b6a56b137d7373996dc3557e583083883770d90438c39e6cb70637b37971991300072682a8fe6b27e50000378124b769c4557fd80e80f7285667e572b, 0x4ab9170008c93b575713c2873e443e0b491600074b7508503a820f7fc7fb2168e41da2861e187a8a77638e55e176c45c45b9150008d60157888664500143d88d490a8de8ae43375e75d3e78ce90290a00038b90f90f0008124b769c4557fd837, 0x8503a89173ef8e41da2868d206b42f32d32791590a0000158503a820f80f0378124b75666a39139142163a28308d67888664503e51f87613e73f28cd05431732d3278418d278d9156bf75d5e18ec9164443e43f68c23d23b11c51c81978698f4, 0x5dc0000b528586d3f586918c3b14220d49180003a01871c31c619e8d057b31291700080f0378124b75666a391391483069c7286b290a38f72b60990f8fe6dc35590a00080f0378124b75666a391391483069c8d601572882c72690f43072790a, 0x90b0370008124b75666a390a39e4557fd69c38c8ff6e10379138fa3556ae91480f82c36b6cb37a43090e8307268d63e501585021622b1f83a83e73f28cd7610541fc3172e232d3458d278d7575dc1da4423a90f49173b628591843e3d33f60b4, 0xd745b86d3a53e044a14e03624e3a443e3b800d1c83f65660003a88413513af3503ab3a57b88984653500004634613503500008d60157888664504557fd8124b769c0375666a391390a38c8ff43090e5dc0143d88d48de8ae43375e75d3e78ce, 0x4407b83a83d878e3a53ab7293173181fe44856635044a3dc4032cd0363e089f74e11f8647651ad7ba89f0003cb7ba7ba0006bd0731921004727ba0007b45dc5dc0003cb7ba5dc0008418473a83d878e3183500304202cd24f4011fe3dc403416, 0x81202f4557fd80e7276dd2803576db6c43a091a81e3647001122a053091a0003626a76ae69b38991a0004b76b06bb7423883626a29147275123806c483735f9190001351c18c590a9140003cb90a90a0006bd07319210047590a000014841847, 0x45b8474493d876c02f72869c4b78121ee89f72b1219199190000148418470d945b44a69c4b78124493174482af02f4557fd80e80f72889f4309198307ea83791900043069c4b781245b02f3e04557fd91991a1393a22cb53a91900043069c4b7, 0x9023908123b44557fd80e80f80283780383032d2a22e980490190c80682c81e80738f35d8056c33557006dc6f380a91c39991d91e0006a56f436591d0006b16fb36591c0008126fc6e13556ff19d10c07847791b0003cb078078000014841, 0x6880e80f7283fe3d23f502f86d7923a584084989d7478c47493f615200f8470d943440345b16b76c44a4493e074c3177bb74d4483505665dc24e41b3b614e3aa91990272911f1b189f3903b41ee81229191b91e34282b2b532065d38383900f, 0x80f2a232d2165959210006ad91f92000034b91b91f0002c523059891b0003429199190002272b559791900078d3a887f8418d60153d843378e86d00f02f2533db3b13b67608860571c60d70b98c04428618d089f0003ef0158ae0148413ae3d8, 0x43038e72911f92122069c6e03b49243546ff92500007810c2104819240006bf61f72a11f72922047c9210004557fd34501522b80e7282bc9199209218376ce32b4309229236e042b6ac36e8fa92000037d38473792300038f39072b922000015, 0x3808d680f33080e74b75037a90822722b1f83f28cd1fc2ec3423455df92a5df0003172fa92992a00035133b6919290006bb6ab9279280006f46fb39992700069c4b78691c87283b41668173627291b26bb6bc09b1c54b59260007286fc85c, 0x8376ab6a432d21635f02892a59503d15a4b20280003a315a15a00072b38903792269c4b73625df90870938037f6ab5df0004b735b8126c492290800080e80f83803792269c4b73626bb72b3894557fd3573546c66dd92852162d3785df7205df, 0x8664503e54557fd80e80f7283a878d89f22b1f88d23e73f28cd75d1fc3173457574429208ec9164443e43f685d8c29183d23e33b13b68611c84092cc8691544004149258ff36492283869c4b79266bf92172a72b1af3895df6a24be38037f088, 0x378d60150280148503a806b09d86d02f3d23b18684414000540533ef46c8e41da4051de0888937638e542f3fd42292018c76c44f0280008473e53e60d20880000150288d41da8d20280000158d68df3ef02802800087f8410378d6015788, 0x8306a68f96a96ec7314b76a869739773c36c6ff3673556a26ae3938f90008f771e39c8f96a86eb7428363925128f900028627385c27083d78941a86986a85778278a87f3b10b69260003629209250002080754b99200003b416636239069c5df, 0x3566c43b43762806cd92e00073173c92d92d00092d6976db83651292d00092d6f36cc36e3566c43b437537b2806dc6c638d92d00036c3676fb3566966a239392d0006976db35836d6f392c0006c38fa35d3b492b0008fb6df85c6a16c88f7385, 0x37537b6a36dc39d86292d0006a26ae6b33b471939f38d9316c670528038e6fc6c46db35f8627078620006a36af39393100071c6b36b300036d3676cb35f37a6a339f73c71937693000092c73192d39792e73292f92d0006f46f336c92f00036e, 0x6fa9273a228073c83639f6a393000039639c73b6fa7326f436c93200092d36e3566c43b46962803a073b93239a39c6a273292e3676dd6dc38d92e00073b37a35f9306a36dc39d39f86273c37693200073192c92d9306f36cc36e3566cb35f37a, 0x8518ac8698ab88f83f0f17437b93ae24374603367583e90977888f0006ad7db7db0006ad7d97d900081e92d92e6976db83635836d2806fa92792e00081e92d92e93093373b28092792e0007416de73b37c73191c3996a56f4365933000932930, 0x6ad2c523034b59632c00033886c8ab7d07e68f50063853b481e2152150003ab02f86c7aa3b136235d2080756c34b959a08d28e66f33232d31e9305b37d036d6d16dc32c2155bb2150007d06d093000032d2162a25938ab00071c81581500082f, 0x88b81432c7f68137d837c6ce29920f32759021500088b7f91d46fc7f67f838570d26b37c6b29342809356ed7f600071e8422596bf2790634d193500071e3b46aa93406393400036220807559a4d123993400083b71c4d14d100071c7f97f9000, 0x1e40006c46db7f86c36da3727f900007a2124c57f80006ad3df86c1da43a43d2717288157aa3ab41a0b93e64203c31fc02f3b189a05346c8478933ed4228500ba3d318c44424227416d3e33d689713c1c83da8a744f4593c53a842f1d4338215, 0x72c08d69a6de7f935836e26a6976a89206da39367126a0003ed1b23ab02f86c7aa3b108d27172884742218c44424244f1c83da40835836e6976c36da6e33727029203b46bf25928062d4b94a86cd1e419715626a38463f5f72f026a0006bd1e4, 0x91d33538d91b7412bc6750006c36da3743740006ad3ab02f86c7aa3b127172c08d8473ed42218c4442421c83da26a2c52305b63a16966da7f96c73703777d08f593000635436d3919206f36ac38426a0007f936e7f90003ab02f86c7aa3b1271, 0x745c94a81708110006ad8153913987f96eb8147d07f900071c7f97f90003913988116eb8137f90007227213a16e60006ad72c7286c76e66de37034b7d07e68f500621d3913746756c46db3776750006ad3b42c535436d6976f33a13846756a5, 0x634c839370936870d73b9379370006b239d38870539038d6c473273c35f3976a39370006ad6db6c472c1b208d72818c1c823034b6e63a13776967043567f98116bf62d9346ab4b71974a89360007147073849340006ac3847376ab3924b7207, 0x84718c44416d3d63c53b13e585007a21293669a3563b46968f528037270162d6cd93538421a9372b534293893951733170b6cc8623673310005945ce15a0de57f5170c55170001411e957f9390003a31411410003322162a25949380003a0737, 0x6ad70272c69772235869a2c523034b09a6544b52e757d1a27d08f50063b48113912e70006ad36e37269735b3583b469a8fa2c523034b29920f5925170006c46db3316c36da3723310006e46db6c472886c1eb72c1b23ab02f7aa41a0b93e6, 0x63f33333721a21e1e42cf2d15c068631b2150006bd31b31b0006bd2d12d10006bd2cf2cf00035836e6da3a03a16c33b42080759104a865438d73b6b036b35c1708116a370b21d34534421b5c021b00071c6b48110005406b170a37136b71b654, 0x8478933ed4228500ba3d318c44424227444f16d3c03e33d61c83da40889713c8a74524593c53a842642f21572c08d1b226a1eb67533132a36e6c36da6e35177022e73a13a069a72435821b8f56bf2808fa62d8144a82998131971566697d86b0, 0x2840006ad34b28462428400036e7f83370006ad86c6c76de37034b32c7d07e68f50063353b42e781e3629203310006ad22b2bc91b2e700022222172c26a0006ad3df86c1da43a43d2717288157aa3ab41a0b93e64203c31fc02f3b189a05346c, 0x1fc46c84742218c44416d3d626a42f3c58a744f4593e37283313371c83da4084528973e83e59253b46bf8fa29920f3275aa2623586974b94a81e415663f0c82847241634fe1360b20ee6241630006ad1491635a91630003a31491490002843a1, 0x69a2c523034b5b65176fc6ff26007828432a3196c44c57f937720170d32620e5c45a90006bd20120100038e08a2214c54c50006bd31931900029920f5a95170003c33df86c1da89a8503ab41a0ba3a802f43d0b93d37aa3b14200538933ed3e6, 0x7e600692538581e00600029920f3275906240006ad3c33df3ab02f86c8501da41a43d0b90ba3d37aa3b142089a0538933ed3e61fc46c84742218c44416d3d626a7283e344f1c83da40889713c8a74524593c53a842f43a72c08d1b2331337163, 0x3c53a842f43a27427124272821526a5a933808b00663f7d07d18ab7d36ce7d537c21500086c33832c7aa3ab1da41a0b93e68500ba3a87f68ab7e68f53853b46b292563f00086c33832c7aa3ab1da41a0b93e68500ba3a83376247f68fa8ab3b4, 0x6a36540752084bf6540006a66b23986540007387097e437f7217df7e07e25a90006ad2302740002151e126a0003df3ab02f86c1da41a0ba85043d0b93d37aa3b142089a0538933ed3e63c31fc46c84742218c44416d3e33d61c83da8a744f459, 0x3b47d636235d9107d769771f7d93a13777db6c47dd36d7de6f388f1d41e126a3c386c3ab8a76991fc2087aa2740b90ba3a237146c3e65bb3a86dc06e5a944f36645267531920d5cf20d0003b46a36543976696a56750003cb095097741669000, 0x89386905342238520d5a98a583f7b974641986c1db8927b606e20d0008694201e13c386c3ab1fc7aa0b946c3e606e8473c55a900085c33885142027089a7582758f98938ac0533ed4228698fb6df43d6fc81e92b92e82f8306fe8f57d27e67d4, 0x42218c44416d3e31c83da8a744f4593c53a842f33133762429920f3271795aa16326269a2842c52305b61630003a317917900086c8503ab1da41a0ba3a82752ac33808b00663f7d07d18ab7d36ce7d537c63f0004207e785c27089a43d7588ac, 0x7279258f43923b43312594b61e45415f71973310003cb71c6be6c06ac0753310006ad2c534b5922840003a31471470003a315d15d0006ad3df3ab02f86c7aa3b11da89a72c08a38e72841a0ba85043d0b93d34200538933ed3e63c31fc46c847, 0x3335cf23022521334b1497275a60c84fe8f42a14b566d1360c80001491f558534b0006ad7287d07d17d37d53ab02f86c7aa3b172c08a38e3ed42218c44f1c88474443da4084593c533729920f32766b59137f22a1471ef2257371d628469a724, 0xc80003b46a09251630006ad3df3ab02f86c7aa3b11da89a72c08a38e72841a0ba85043d0b93d34200538933ed3e63c31fc46c84742218c44416d3e38a744f4593c51c83e83a842642f43a7d07d17d37d516315d2a982c33729920f32733133e, 0xda0da0003cb05e05e0001638f58fa82c36e7f81630002153df3ab02f86c1da41a0ba85043d0b93d37aa3b142089a0538933ed3e63c31fc46c84742218c44416d3e31c83da8a744f4593c53a842f72863f72c38e08a0c81638f58fa82c36e7f8, 0xde0fa5d117905e47247c19715669869f5283784ca2082ab6c56ae36710952c1090003a02320994ca4ca0006bd0fa0fa0006fc86c7aa3e516305e2a18fa3311630008f528082c6c66dd36e6c46db3763310003b46a020850f5bf0da2a10006bd, 0x4b635d26e3362306cf5e534b7e82f51090006bd09f09f0006fc3ab02f16d3d686c7aa3e63e51093b46a02a120835605e50f6e96e80fa0782114811090007356fc3ab02f16d3d686c7aa3e63e83b13e58f56bf28082c7e86c66dd36e07a212518, 0x3e50a716338e1091090001098121666e26e13591090006ad86c7aa3e50a71637356fc3ab02f3e61fc3b105346c84744416d3d63e88501098fa6ff3b46996a02a107836220807517905e50f0be0fa0da09f4814771406c56dc3783a209b7076af, 0x86c3ab8a78511fc7aa0b90ba46c8973d33e618c84744f44445945213c1090c800086c7aa3ab1da41a0b93e61fc02f3b105346c8933ed4228500ba3d318c44f84744416d3c03e31c83da3c53a842610927563f69c6e01666e235710900086c7aa, 0x3d70340c80340004423d586d3e605545b3f14537b80c800020d38f4206fc0c827072800969c81e3623b42806e227126a4378a18693df09d0523c12352374003c203106c44203100020d42043d8ac8938690534223ed8a61d41e126a5a90c83c3, 0x6e227126a7294377b80340a926b3804d26a23883666a43846cd35e70a09388174325224b76c45b10945c8b40310003b43523214710c810900026b3423806140c80006f46f33840a90006bf2703ae0ba0a90b33e586d4888693df06c61f3c1237, 0x42131731646c43d3627b88478b44533b645b05244e3b77671960345511630003173163b48413b90523b71c81953fc1c70345511400003a31b503400020d38f4206fc03184189a3b627072800969c6e081e4b736225c3588123b48fa2806bf36d, 0x6ad1d91960003a31801800003a31481480003a31a31630006bd25414000038026b4373624201631097b83b914018a3ec10900043d43736242042131631746c1407b88471638b22cd2cc44d163000420362421140437401163879400163000, 0x457937578793bd4100450003b46bf4377b843d4203163172e046c8478b26048b13b73df0520458791f14124bc1b50450006bd1c91b50002643a27ea8413b98b03163170523b71c818a3fc42585103416387c46656334f1481805e262e1961a3, 0x8fa38037f36d36e6f30450004206fc0318762700451666e228003100003120d38f4207e76fc7280096c169c6e027181e4b736235843743d8123b48fa28036d0a926b3807ea6a25126fa3883666a474138426d6cd62d35e37870a7201091401a3, 0x27143704543d10926a8a331631746c1a38413b67b88478b28a48817432521698b43fc3521684430310008a10521a30008af10979a1090003624378af8417b83b64208764b73163172d546c8478b28b13b706c8b42902cd2cc6471090003b46a2, 0x3835f610900026f30782a5fb6a31e53833826ac1a30004b736281281e1d026f34530726b3423005ef10900071c7fe0450009264200317b247046d42f27043085d87d1da26a21540e8790310007e742020d38f03138938572869c6e04b7812430, 0x41c8751db87286c0328871e145d4108af45b88544f4582730571fe72b44d72973346910910900089c3bd83c87586c1e13b787241c4008874108850571fe42188972827372b7296091d410969c33d39081207425a71d1a381e1e520570d26b300, 0x3e66bf7d03e842f04545569c4887ff8013571010dc6c435e0fe51c21683726b3423806140fe00024386c1da41a2757d07d17d33387d50068ab37c6ce0060001d40317d077c2701da72804545541983c83e7ff80177877924b77a77b89c4003bd, 0x7aa3b142089a0538933ed3e63c31fc46c84742218c44416d3e32431d427521543a44f3c089713c1c83da8a74593c53e83a842f08b00604569c1660fe7ff6bf2596c648835e1010dc6c40fb51820f0c86ce2162a25b30060001da43d43a2597aa, 0x6ce0060003df3ab02f86c1da41a0ba85043d0b93d37aa3b142089a0538933ed3e63c31fc46c84742218c44416d3e32431d42158a744f4593c542f7d07d17d300672b3387d58ab62437c6ce0060007d03df3ab02f86c1da41a0ba85043d0b93d3, 0xd744d3ee44e1fd16b4010310001098be7aa0062861de85741a3aa8698773b10060001098be7aa3e51d40317d07d17d342089a43d42f8762870b41e18ac3e63c38a70060531fc0a742246c72806e5a97d544f45633837c45903645d2436248ab, 0xc886905209d4413ae24f0b38830c80002867573b77810b387d3d83ae7b224f24b77d44189e31687985116c46640188e3520c800028675727300640024f4043d80b73aa8572700b372872b7883e827174445075d88386903286d3b785240c0f8, 0x1693fc3fd16818c4430310000c846c8478858b18b43b706c0dc0002cd2cc44d0c80002860310c883d78985741a86986a7821dd78a3ac87f87703100003127300627072872b2710c80c80000c88418800b33d824f24b76c45c45b0c8000286757, 0x38e08a22169c9254ce00682c0dc3587076c435e0fb00060938e69c0310dc00035f3586c403100000603183c87c7a483d8ad40a85784144678286a0060000060314208ad87e8b38413b640675731631746c8478857b88b20c80dc8db45324c44e, 0x2273422b559110100003780e02881e5df0fb8417287296bf3e561f11f4880fe0000150148503a809d86d02f3b18d606b8684410543ef1da40576305346c0883fd3d28e489342218c4560363d64001de43d23680e02881e03780f6bf90e25972b, 0x1fc3177574420fe8ee29410182c16c3d32cd0351a340086d20a3a90f40b585d3b64131c972a0fe00040942a1c900060901580e2272b538059d1a30009231096f46c435716c00035f35e71410900069c3624557fd01580e0dc42b29932720f837, 0x74213e1e71c53125781010003a313e13e0004b736281260938837f6a41dd00084170e0632284bc1d90009294002cd2b06501d400080e02881e69c3620150375df0fb8ef8d68df78d3a887f84178886645080f72890e89f8d21f875d3e73f28cd, 0x7571fc8cd3e78467888664508d275d3a88416bf87f80f2cd03529410140086d82c8383a90f402f0b58a02fa85d18c3b68d01af1c91544143d672a1a36ce2a232d21635f1d46c42ec3575126c66f462d1d937f1dd6f37376ae36d29d3926d35a7, 0x6bf6ce32d35f92a6c42ec3575126c66f407362d7421d93a21c51dd5846ae3120980003cb0730730006bd10007320623109813547f0730002cd2cc3e31a30000fe43080e02881e69c3626090375df0fb0158d68df78d8ef3ef89f1f83f2317442, 0xdc35870d69e6c437b37969b86238802800080e81e5df72a0151f83f269c3626092f98691c84b71fc8416bf80f82c8380982273804bc9056a20863889066a46b069b70a08e6c43965124b51c509800080e80f83882c72a1c869c362609317841, 0x15440d45b16d45d03700003702839038e72b02800003780e02881e5df0fb0158d68df78d8ef3ef89f1f83f23174427571fc8cd3e73a887f8413e569c3626090fe1018ec9168ee4443f68c285d9183d23b11a33b686140040b1af8d0154414098, 0x3a40fb0000154687777883e58664500287644274318cf75e75f8ce85106a8693b13c687f3e809d3bb0373bc0980fb3ee0b40bb4053a985d0f943502800086909d3c17643e70558c30b840d24d2373d48a80fb0003fd8470d946c0980003c184f, 0x9d1c83a588c13b3b70ba02f3ac41d3d684e03216d44145c3e20540530b93ef42e46c84b1f940d0ba0008820d240f1010000f818b3a50f80000f63b93c83ad3ea1000003d87b84700fb3a984744b46c45b05740d8552000fe0000f506b188, 0x4b73622908126bb1dd1b22056bc8171c53155841b00001f11f96302050006bd2d41f90006bd31f1f100039038e72b1dd0004557fd69c82a3836a31d900080e7ea1c738f1b038938069c6a27094b73629088126bb3572f96bc8171c53155841b0, 0x36d6c420d0006093806a238936781e69b20d00080e81e80f82c0347ea1c701502884936219469c92238338f8126a372b2d68fe38b56f35573c2066fa3a21c557220a0006ad2fe20600080e7ea16d84c1851c73f87281b072b6093392f82ad1d9, 0x4b73578121dd2f91af0dc6db6c457935e69b2e571b38821538d8a92430003a27421c818c3a50d71383f83b702f4422ce2c93108d053330e2956572150003a319c19c0006bd28f21100080e7ea80f82c1b020a3b460928038f38070069c90520d, 0x1851c73a50d73f84427283b46091f921124369c38e38f2ae81272619724d3a27273392f82052430006af3876ae1c331257224d00080e4557fd3b42806fc36481e0150287aa3d810b79f19c6098490d116d44d1c73a50d77437b27b341b7b4185, 0x8497aa3d80d116d44d09d79f1c73a50d74427437b27b341b7b420d24325436281e69a1b01b000080e0341c709d80f69c82b1dd0751943568122d62726a356f4a98fe04482d6ca2540000150288497aa3d80d116d44d79f84c7437b27b341b7b4, 0x80238080372d80480b80680580726e00039926e39437f6ae6da35426e0006a26f235426e00025a6a181937c26b00071c81825a0004b78121dd80e7ea36269a85c6ff20d24300038020d20d0003623546b26c438935b70920d00080e7ea015028, 0x7fd80f7284b736229081281e69a6bb1dd2433646fb3a21c53156db35452135b26e39b6f23992ba52a1041662f81b258424300070a4b781e36b39e8386bb6fb92837c26b72845581226e6a436939f7006cc37880c71970f37380d6ae3546ff6da]
private def c_0_3 : List Nat := [0x3155841b00004b78121dd3b44557fd80f82c69a42b3580dc3646c435e69b6c671b38d24d0001853f83b41f960972869c1dd38f2ae81272619724d3a27273392f820524300009d1c73a50d780f24325482c20a1d920a00080e7ea16d0d702f455, 0x7ea4301d024d00081e6ab38937f6a220a0000150288497aa3d80d116d44d79f84c7437b27b341b7b41851c709d3a50d73f844280e7ea1271b020a3b46092112434b78121dd2f91af24d3806a29053883899066a46b06b769b6c470a5123961c5, 0x80e80f72824d8386ce6f416c26e35f6c60c90eb12b62d63170f2b61040003b42116f42543886a237f73752a2b626e0006a46b09272540001dd4557fd42b0dc83724d00081260980e81e6ab20a37f24d6a220a0008124557fd80f82c69a8ff3ca, 0x2433282df63526e0006bd28824300016d1850d73f84557fd80e80f3b46091f11f921110469c2431dd38f8308388128377066fc4306e19079041040003b44b78121dd20a24d1046ce35735f6c41040004b78121dd3b410421160902f015028849, 0x80480680780526f82c38f72b3392f82ad6302119133826a56ac38635d80a6c370035526e00080f4557fd83783069c1dd80e72836481e9118f138f37e7266a390f7273153a21c557226f0004b769c1dd7286fc85c4306e12ae3392f83556306ff, 0x9080ba0003392f82ad6302730008121661d026f0004557fd80e80f7284b71932d669c1dd26e1f11669133826a58096ac38638f85c80283726f80335d8046c380635580770080580a26e0004b769c1dd1853f84557fd80e80f72826e802837803, 0x74379f0b30d17b27b341b7b40fe8410f63b93c810042e3ea0fb09d40d4700f81011853cd1c73a502f0d73cf4423f80ba16d14f84c44d3d48c84201b010426e8121dd69c36229081e6ab26f1f11f927372b43037f8378ff364830389928709357, 0x7a214e3a586903506d78e4420553f10561fa0f93ef40287b16842c8540ba00002f79284103544210405605545b45c44c84b1fa3ef3bd88d24b8770550004424537b806731884746c4483171040000150288407468497aa4557fd80e80f7283d8, 0x8697593fd3fc1fd31641d42c8608542750000150287aa8407461b08b684916578c8918b535126e0000ba0150288407468497aa3d874379f0b30d10f542e46d0f60fe1b00000150288407468497aa0ba8b61653a801479c88d8413a402f792235, 0x3b328f7593fd8d98e218c2750000150288407467aa2883a528f00002f0113d23db0143d888684124b87b76c3b645b1c645c8c07a62cd1544030f78b489142c0d72880000150287aa8407468491650148413a887b24b76776c1683fe3d202f3a5, 0x3577099082a10008b93b824e4203eb42c18885479f3fe3d73d314d2900001b02cd0150287aa8407468491650148418b678c27528f89106c2750000150288407468497aa8b61653a878b78c87d24b2757b278f76c79143c79479574879813a74a, 0x2ae0003a22ba7422d40002596bf1921c12818c549e2ba0006bd1921920002cd3422b865d2b80000280157aa84074687d7b24557fd80e36281e27d3452a13422786132ae00080e80f4557fd43036281e36483872b8ff3894b78121666ab92837f, 0x2712592fe2fe0006bf1922d52fe0007291ad49b2d500086902f0280157aa8407461b08b684916578c87d7b20148414557fd80e80f72b1664306bf2592ae69c1dd38f81282c8ff10629181e82d8393566ca2b88378307267278f42d413948e, 0x81282b2726a380e7ea02f01502884074638f1d98fe3553566fa6c53a213935c37848e71b0722644e43210001dd91331f3826ac31f0001dd8124557fd80e80f7289133828396a538f38685c80283780391135d8046c380635580770080580a31f, 0x2712fe3214b736281226f1dd1237ea6bb8176bc1394998f42ae0000150287aa8407468491b01650148417287298698b678c87d7b287b3a80ba80e80f69c1dd81210229131f7ea82b2722b86a338b6b18f432182c82d3566ca32100080f69c1dd, 0x2a120d34227852134f35b31c6706292a523f72020d00032d26462934f0007282fe33631f26f69c4b733600072872986902f80e7ea82b8176bc4b78f48126bb1dd12313949933600086902f0150287aa8407468491b016501484180e7282ae729, 0x70a73c3961394990860002596bf1926692ae2ae0001bb27e49d2ae0007ea81e69a3893806a223f0003511b02cd0150288407467aa8b684916578c24b76c87d7b20148414557fd80e80f2ae32081e27d34533672b4308ff36438f33b2b083869c, 0x2fe6bf60986902f01502884074680e80f7ea27823f08682c7278f42d42ba74213908e1dd8124b710648e08600069c6db35808e00080e60923f7ea3b42598416bf86902f38f38069c6a24d29054b73899060868121213886a46b074169b08e2ae, 0x8e38f33b2b069c4b703135f8126c46703575122a66c66f42542ba62d2ae6a774273770e39408e0002596bf1922791b606349c2ae00080f7283b42fe4304557fd8378306bf86902f82c72724d8f42d48127264b710613948e08e0007288413b4, 0x4b738f69c08e0000280157aa8407461b08b684916578c87d7b201484187b3a80ba4557fd80f72820d3b46092fe43008683783032d08e20a69a4b738f69c08600080f7280150287aa8407468491650148413b42fe4304557fd8378306093512cd, 0x6c625462d35b38836d2e36d35ff23b25d64b5fa2f616c0006fb6fa3786cc92739920d8f731c3367d335b0008007d58103360007d07d131c0003002783425ec20d00043085c6fc80f82c38f6e069c4b78368122808fa0a936d20a00060920a69a, 0x3272de25f20a2a600026432d2e95e720a0000280157aa8407461b08b684916578c87d7b281608e01484187b42c3b42596094203512cd26e24b76c45b4557fd80f72838f33b2b069c4b72d981224d20a16c6ce32d2642e935f6c46703572a6, 0x79143c79479574879813a74a3b32907b80bb4350863fd8164220ba80f72808e16c82c24d8127264b769c1ae2e36fc4306e18fa32b27190432d2649074296285616ae0e78881374fe16c0000280157aa84074687d7b28494557fd80f2a68372e3, 0x35b32b0003272f62de35b0003423005e92f60000280157aa84074687d7b284980e80f32d2642e920d24d0006093b40280157aa8407461b08b684916578c87d7b22cd78b27589d0d87671c63fe0f926e8d901484187b76942042c24b76c45b78f, 0x1c63fe0f926e8d901484187b76942042c24b76c45b87d7b278f79143c79479574879813a74a3b32907b80bb4350863fd80e3b460925916c27830023f32b38f38069c5f52d916c00024d80e0150288407462787aa87d7b284981680f82c32b25f, 0x85c38f69c6e08363548fa24d0000280157aa8407461b08b684916578c87d7b24557fd80e24d32b1d981e27d34530746a1d900035172836232069c1d938f72b2719033211d90000150288407461b08b68491657aa2cd78b27589d0d878c767, 0x31f0860000280157aa8407461b08b684916578c87d7b281601484187b42c26e4557fd80e80f72824d8372642e932181e36235d69c2fc38f60872b27124d00080f0150288492e98407462647aa87d7b232d4557fd3452d932100027d3075ed2d9, 0x4440860860000150287aa8407468491b01650148417b826e8b678c87d7b224b78f79143c79479574879813a74a3b376c45b87b80f2cd78b76727589d0d81c60f93fe7698d942042c2900bb4350863fd81616c1d924d82c69a3562e38fa43042b, 0x8633f63a518a18a0003170561fe3a58b90560000860150288407467aa0b30143d83ae8418df8ed87b24b78e78b3b676c28f45b89d0d81c60d94343ed4030bb1fe43789135116c0000150288407468497aa1b08b616501478c84124b76c45b45c, 0x303510553db8861547968592531c63b61b00000148413d83ae02f7920553a58641c61c81513a43b63be0b646f1dc8534223bf0550003d82cd78b3ae8e618a2377673db1c602f3a505606d8910560003ef3ae0682373db02f0567574421e006d, 0x24d0008417574423af3ab3a586389879935224d00002f3db3dc0148413ae3d878b0d82358c01df4163f13510d74421df0007590f718c3b74421df1fd4221df0003513af1d900016c02801579f7aa01484184074685e0863d878e00f3ef0ba056, 0x18990b7fd26e83732d2a22e990c90181e27569c4b735f3628126092f933b69126e00080f83090b18990239038f91e81260935d6c33557006dc6f328092727500090b72885c43038f72911f1ad69c7ba1ee26e0000148413a83d878e03024d2cd, 0x2f0d93a544a1c61c816a3b63f63e000d0b643e00d0000150287aa79f3d801484145b76c84984074674774974c74d1b03dc16c85e08678e00f8473ef3db3e979674e7bb1d90d71df5dc24d13c2ce1a341b3f644a44826e26e00035145580f80e, 0x75e86645000f00016c0860150288407467aa85e79f0143d884178e00f1b03dc00d4037b826e0d779245f00d0003d83ae8e60143e78dd8b684184746224d35126e00002801579f7aa1b03dc16c01484184074685e0863d878e00f8470ba45b26e, 0x150287aa84074600d8b63d816c85184976200f0ba0f546d0fe3c884109d0f80f63b93ea40d13b3a516b4423ab1004700f21851c83cf0f98d91c70860d94220b63eb1fa3d41dd81229146c3e07283392ad31f2f82051b00001f80d143b788, 0x28f0000150287aa84074600d8b63d80ba13b16c85184976200f0f546d0fe3c884109d3ab0f80f63b93ea40d3a516b4421c74701000f21851c83cf0860d90f94220b63eb1fa3d48d936210369c1dd8122911b072b38f7267272cb1393a252d275, 0x34363127500072800d8510ba0150287aa8407468b63d80f546d08616c84976200f0fe3c80f63b93ea40d4701000f213b84109d3a516b3e03b42111f11851c83cf0d946c1f92736090f84423ab0f98d91dd38f8127267274b71062cb1393a252d, 0x20529000080f8300150287aa84074600d8b63d816c84985176200f0860ba0f546d0fe1004700f20f63b918513b3c884109d3a51c83cf0d946c3ea40d16b3e02753b46091f12111f928f69c4b703135f8126c43576f42543886a237f7372b6301, 0x26f8fa1b000080f83027569a08e29069c1b038f72b08e00080f83027508e0150287aa84074600d8b63d816c84985176200f0860ba0f546d0fe1004700f20f63b918513b3c884109d3a51c83cf0d946c3ea40d16b3e07282a18363392ad2f8211, 0x150287aa84074600d8b63d816c84985176200f0860ba0f546d0fe1004700f20f63b918513b3c884109d3a51c83cf0d946c3ea40d16b3e04557fd72808e8374303392ad2f81b03b421120508e0004557fd08e8374306ce1b069c42b6e04b7354, 0x8407468b63d80f547046d16c84976200f0fe1000f20f63b918513b3c884109d3a51c83cf80e08e7ea28f69c4b78121210f83ea40d16b4423ab0f98d91c70860d94220b63eb1fa3d42af7283b41f13e046c1f921127391a2cb1393a253a1b0000, 0x287aa84074600d8b63d816c84985176200f0860ba0f546d0fe1004700f20f63b918513b3c884109d3a51c83cf0d946c3ea40d16b3e07283b460928f1f12111f923f69c2734b78121b06b03886a238039b8f61b000060900d8510ba0150287aa, 0x150287aa84074600d8b63d80ba13b16c85184976200f0f546d0fe3c884109d3ab0f80f63b93ea40d3a516b4421c74701000f21851c83cf0860d90f94220b63eb1fa3d48d969c4b73628126bb2af12191a2cb1393a253a23f00080e08e7ea015, 0x8e7ea0150287aa84074600d8b63d816c85184976200f0ba0f546d0fe3c884109d0f80f63b93ea40d13b3a516b4423ab1004700f21851c83cf0f98d93e072b16621123f1dd38f8127267274b71022cb1393a252d23f00016672b1b080e08e7ea, 0x8407468b63d80f547046d16c84976200f0fe3c80f63b93ea40d1000f213b84109d3a516b3e01851c83cf0d946c72823f3392ad2f82051b080e08e7ea0f84423ab0f98d969c4b73628178126bb6bc1231392cb53a26f0002112052050001b080e, 0x3ea40d1000f213b84109d3a516b3e01851c83cf0d946c72823f3392ad2f82051b080e08e1277ea7b27b34557fd80f1dd8124b710282b2726a352938b2756b128f6dc7e535508e0001393a252d28f0006ad2b427500008600d8510ba0150287aa, 0x7623d800f13b0f547046d0fe8410f63b93c810009d3ea1850f20f83a53ab40d1c71c816b3cf4420f90d98d94220b63eb1fa3d41b026f1dd08e81229100d00008600d8510ba0150287aa8407468b63d80f547046d16c84976200f0fe3c80f63b9, 0x8418d78ed08679240128818406c00d00000d7640150287aa8c98407468b884940424b78f79143c79479574879813a74a3b309c0148418d776c8e32373db4173b08911fe3c50f98e23d318c0860000150288407468497aa0ba08616c00d8518b6, 0x6c36ca37e0866a808e4bd8080627375c306306c0006ad22508e0000912294bd08600000d4b73a26af33d21f38c8fe5bf35538b6c535c37871f71b02806c00021f3382ac8ab0280006b269a38c0150000150288407aa74600d7648c909c404014, 0x16c16c0007d03983706ce70d36416c00000d6994b76b138b6a33828116bc09138f3833856da73135692f0ba0006de82d8393567fb6cf7fc0910002077aa8ef0744b718c8e42511e14018691c809b1c53a24c14ab6af27417001506c6de82d356, 0x3d62077aa8ef3b10744b73e644f1da8e428643d87a3c01e125140876c4018697803e97a006c6996b138b6af6a38113a034d3823966aa0ba7ea27416c6ac7375c96fc2391700da3195141255111471ef1d64735410622cf5e968c2601250006ad, 0x23f02900071c83b2254d527e23f00073d73e73f39d22500009602967802900000d4b76a837d0632794bd1471ef21a4a950f1700be5bb5e43330be00038f37e82d6ca1dd0004b76da6c33a182d8fc6af1b00003a109a4c116c00002f18c44416d, 0x16c0296da38f6a01b037e3827366ac7ea0290006a86a381e38b3490be2e71b000071c6b60be00002f7aa3b18694b707420727416c7a082f9091da78006b87a3e83e62391b038f1201dd82d72c6a86a36ca7ea0867370be6a539f7313490292e7, 0x1b01dd37c7d82902726df8f78f838039c6ea6716eb3542a10007d880026f6a839b73639c8f82728101dd2900006ad8132720007d06c826f0008148151dd00080f88b1b000000d6b201538581101500020702f7aa3b10744b78697a082f274, 0x1dd2727d833d2ac21f02837c6246ce12500000d4b702f85b7aa8e41e12514012867a08ef06b1da8933cc3b105342218c44416d3d687a8e577d46c3e644f43d3c086845276c42f3c31c81256dc35502972638f6c30158fe35d8116df8372a1029, 0x75284023f0008422592250956bf23f23f0003cb09509500032720f32d2165e131f00000d72c1da28643d87a2598f542f3552e36c583036070726a72949b14317915d32c2fc0003a31431430006de69a3562e300000d38f1256df0282b400000d, 0x4013cc44442f0298f51562b482c2fc8fa12520f2993272742840290008f58fa1256de31f32112500032169a32100000d8f51dd8fa2727d84b71da7aa8e428643d82d0916c36ca6a338723f8ff70d22780832100074023f23f00084223f7b7746, 0x2fc6c035d6a037c3856a60070006bd7d06fc6fe35335a6c62fc0008f52b41252e383070736062d7201250008f582c8fa6c331f35c72070762d12500002f85b7aa8ef3b10741da8e428687a8e57a006b77d05346c3e689342218c44f76c1e1251, 0x6c335c35d72070737116c8f47422323a04c102900027416c16c00035532132b0006a035682c6e96c77007fb6fe0072600787fc70526508031b32100083b4dc31b00000d2ac21f2b45bf32c6fe88b00731b01528e66f2fc0007fa7d00076c16c8, 0x72012508d26a1b292049b21b19716c00072770737112500002f85b7aa8e41e12514012867a08ef06b1da8933cc3b105342218c44416d3d63c32070744b787a8e577d46c3e644f43d3c086845276c42f86902938e39033c1256992fc6a032b6da, 0x3c320707418c77d1da86978069a2392fc72c7263a234d72726a7299201431eb49b33b1701975c933d0006ad34b33b00086908a2219202fc00000d4b76971e128606b3c32070741da42f8691c86da6c316c3a035c3726de69a7267426c4910239, 0x6c333d6df2a16246ce16c00000d2ac21f33832c35d0286b27fb3857fc7f733d0004b71da28606b42f16c33d2847f72e734970d6a683035d6cf16c0007ea29034900082f3452e72e70002747fc7fb82c20f29932728428400000d4b76971e1286, 0x8f539871f6e80841a82fc32b08d1b24b20290007fb6d17fc39800000d2ac21f3384b932c08b34b0287fb26f7fc37c6fc7f792e38535200000d33821f2ac6df2a16246ce34b00000d1e128606b3c32070744b71da42f86916c2ac21f3384b908b, 0x7d232b00037492b69a16c00002f3d385b7aa8e41e12514012867a08ef06b1da8933cc3b13e886989605342218c44416d3d687a8e577d46c3e644f43d3c076c42f3c31c84b707420702969716c3553522e32843497f72e770d6a683037735d356, 0x3216e808d32100000d8301c86974b93771436c44b236d1a83983bc00000d6fc6fe7f726f32b7d47d67d77d93527dd7de2e37ea8f53a407931b2606e96f43903ac72c3a400037d7df3ac0003216e83903a40003527db3520006ad7da3520007d0, 0x4673c10006c77fc31c28420f2993277fb7d369a3363623bc8372273422b55913be0008118fd3a43bc00071c6b53a40003217fc2847fb6de31f3210008697f716c2e38302e76fe8f526f81e36207520835d35671f2650803a46973bc3776c436d, 0x23232a66b09239b4bd2320002327276b138438d6a42320008698f43d54c14e62326b02320003723976cb3d50005c30da31a51166b6360cb3d400040186959131932a5c35ad4ca6986b04e654039738d7273c60008692320993a04c13c2000706, 0x7aa3e644f76c3be7f76fc6c769a2e336207520828b6da6c38fa6ff0783c13c26b023270d22b3c636b7a72320008696af6a34bf3a05400976b03c600029023223200069a06b77d05346c7aa3e644f40845276c4018693e82273422b53c61e73d4, 0x26f3c61dd3d400000d06b77d05346c7aa3e644f76c3216c73be7f72322e770d7ea26f3c61dd2320007d82903c62724b769f8f78f839c3843d43c60006c882c6a86eb35836e6a08fa3d40007d82902723588f78f86eb39c3c600006b77d05346c, 0x6986b834e2c523038d6a01662ac21f33859616600071c6b93df0003b406d6b16993da6693df34e2c52306544b736236138d69f8122ac21f3385963da0003b46b28170752084bf3df00071c6ba3da0006b171b3783d500036238e2fc2fc00000d, 0x3566a86ea39b2c50006c77f76fc18c06b77d70d3d47ea81e3422b52e336220828b8fa6ff2fc7267063d536574139f1bf6af6a31663a234d39b1f266b2303195c91660006ad2302300001491f558a2300003b406d3da3a26754b73628173613df, 0x7f76c716634522b2e72c569a2e33620752082fc8fa72670634e7276b13da36b38b6976c43751660008696af6a34bf3960976a43da00072c70637870771439937d73734e0002bc91980000a91f2c53648106de3852c500000938569a6de362, 0x4106a56b15c73993a26a46af3483480003653da74139f4100006bd7f140f00040e40f40e0006bd7f040f0006bd7ef40e0003eb40a3eb0006ad7ee40a0006ad7ed3eb0006ad7eb3e20007f734522b2bc2e769a2e335d28e6cf32d2165953df, 0x7d907935231b7dd2607de6e96f43ac07900000d28e35d3627f77356fc8696de2e328b8fa6ff6cf32d7e96663e23197ec3eb40e40f3481481f223022d8344128f44c13480003b43a03a26b14103654120006f96fb3564100007417f222d71522d, 0x7aa3e618c44f45276c4012320790790000797fc2843be7fb6de31f07900018c8697801663df0790790000796b281e83026f07900000d7f76fc06b77d86978036207520835d2fc72c6983488303496fe26f32b7d46cf71f7d63562650807d76e8, 0x16634b02833d7fb6fe8f526f71f6c37fc37c2650806fc7f783662738500133231e0e192e2089109305bf10d36d3902326f36dc07892702900083b49023200071c00100100000d38f08b9256b23853896a13bc23f37c83616600006b77d05346c, 0x34b02833d6fe8f526f71f37c26583662700131e20858b07900000d02f3d385b7aa8e41e12514012867a08ef06b1da8933cc3b13e886989605342218c44416d3d687a8e577d46c3e644f43d3c086845276c42f3c33e90290790062ac21f33832c, 0x4b78691c869a2e36da6c33c235c82d7427201253901b208d6974a89253721976c421b07900000d1da06b42f3c340143d87a0062ac21f33832c0794b720759a58b38f2b401534b6fe35d31e71f62726500600000d06b42f2ac21f33832c43d166, 0x42f1e13c325140132a61c26721b6af69736a06c6b123f0003a24126b17417f239f71621b0007fc31f7fb1660009092742843495a37f72e770d6a683037735d2fc9306cf36d3566e80e10004b73210792843497f770d2e707900000d6c7207074, 0x3c36fc7356cf8fa6ff32d7e93e27ec3eb40e40f23f2b406c6973a24120916b174136c0ba0007266c53750910007aa8ef8e41e14b70742077263c22e369a82d6ca86909106c0ba08606c00069a6c46cb0912b40001da87a7aa8e428643d2604b7, 0x72669a82d2e34b76fc7357f76cf8fa6ff7e906c3e26977ec3a24123753eb6b16c440e36a40f7167f206c00069a82d2e36de1da7aa8e428642f1667f76cf0ba2a232d21634522b2bc5950ba00000d72669a82d2e36de4b71da7aa8e428642f1e1, 0x22d0ba00039e39f7410790002843be6de1660740007aa8ef8698e42861e12511da87a8e500606b42f3c340143d4b70742070790e169a2e32fc72c82d7266ca0ba70606c22a70d34e83772722581138639e74006c00009239b22a4bd22a00000d, 0x747f73210ba2e783026f81e3622080e10ba00000d7f77356fc8696de69a2e38f13620752082fc35d6cf8fa22a72c6987e93e27ec3eb40e40f0ba8f43a24c16af69737e6a808608e6a47374bd39f0636a50ba0006b18347f27150793da22b, 0xac51122a0002bc3b48427aa71e8006aa00a27906391f22a00938569a6de0753623564d16a86ea09f12922d00a00083b71c48a22d0003648106de38522a0001da28606b42f1e13c33d42273422b522a59e58c27c31a6212070002e734970d0e1, 0x8690866cb6a471337b39f3797190860006c702f7a058d31a3560753d606b7aa3b16ca1596cb3797062fc6da3c27a76b015900002f15908e59f2756773440ea52a15900000d59c2751602a922a62155d33323f1596681590006ad33e23f000246, 0x60747f73c30e169a20800a00a00002f7a01da28606b42f7aa3b18691e13d60060747f70e16c76fc3c340143d87a3e83e60753568fa6ff26020770d34522b2bc00a58d5a10da39e36b15908639a6a439f6b15406974e67e534e00a00070d39e, 0x8e41e12514012867a08ef06b1da8933cc3d33b13e886989605342218c87a44416d3d684d8e577d46c3e644f43d3c086845276c42f3c33e902900606c0747f70ba6c700a36269a2e770d81e3d400600002f7a01da28606b42f7aa3b18691e13d6, 0x20700020f2128fa15900000d2ac21f3380282a170d6ce3856247f70ba00000d3b48f502906c81e38502834b3896b30860006a180e3856b26a68302a106c0008f582c69a2847f78fa2e736e00a02900081e6a66eb8f78f839c00a00002f85b7aa, 0x1f500000d6a12a92757f708e21a51731e00031b6311ef31b00000d7f732729920f6a12fc2a931b08e1ef21a6315cf23f2fc0004015ad59150b0ea31b00000d6246301eb2fc00083b71c48c2b400083b71c4d522a00000d8f51dd7d89352728f7, 0x20f2993270f070d2273422b55910f000000d0ba82c7f732729920f2256a14011da02f7aa3b186978087a22e39e09681122a3223582490af2b40bd2fc33331b27531e3215925b050c0f00f00001f52136335cb2193210006ad2132130006ad1f5, 0x36069680c4c572c20400071a6a431d5cb61b2181cf70e31d00039d6af39772773c38638d72c31b0008696a34c859e39d09471a6a431d2045cb20400009239b4c82fc0007f27182490002a232d21659422e0003b48f50ba82c0866a17f76b331f, 0x3c33b48f51da42f0ba82c15908643d87a59123d0192996fc7358fa2807e936e5d43e29357ec3eb40e40f22e20434522b2bc59720400086970d2042fc6a22040003b428606b3c340186970d2497ea2fc65c32220427c39c31b71a73b6a431d4ca, 0xba82c15943d87a25918c40120402416170d3d42b502400032d2165cb1610003b48f50ba82c1590866bf18c06b8693452bc3642e73ca6606fc8fa6a26ae32228036e07a4ca5d47262460241614c849c39c3931704e66a402400000d1e128606b, 0xd44f76c3b48f50ba82c1701590866bf02f7aa3b186970d16683032d2166fc8fa28036e07a5ce4c84c23440ea0847314826cc0c10fa36722d6a26ae3334ca3935ca72692c1eb3906892040003d43421700001e128606b3c33b48f51da42f, 0x6b3c31da42f18c44f76c3b46bf43d87a2590f08f50ba82c15908602f44416d3d63c04084524017aa3b18697800241700622043452bc3642e73ca6608fa6a26ae3220da36e07a4ca4c87263440ea39322d4e617d6a44731970240003a317d17d, 0x31b0001412161e958223d0003b48f50ba82c1592596bf17006220470d1662268f793520400000d33323f08e21a5cf22600000d3b48f50ba82c1701598693642e73ca8fa6a26ae36e07a2294ca2267377421d633f4d133321a5cf2040001e1286, 0x3d640845277d7aa3b186978002420414708e1ef22721a23d31b0c131f83702400005e8f582c4444018696fc8fa28005f3370c10fa0a20e65e968c47c24627b1e46316423220c100007a86905e3374810e605f00005f05e72c05e0005cf5ca219, 0x1432169390c100000d0ba82c06b77d02f7aa3b117933333505f1eb21d21a5c01e40c15da21693905f00032d17721957f2e66338bb9095850c100000d1e128606b3c31da42f18c44f76c3b46bf43d87a2590f02078f50ba82c15908602f44416d, 0x6fc0de28032a02f7aa3b11431eb21d21a0c120424683032d22e33b5da2752a93453236306587390bd1e40ee5050ee00024627b1e42460005c058c3452b570d27b0002595e36302421d26c670462d2460008691700624c84820ea20400000d1eb, 0x28002f7a08f50ba8302a232d8ab15d2ab2a924614708e1ef22727b5bb1e46412f55e32423315180a80a800000d18223f65b6393451802e65875852f527b0006ad1821820003a31821820000ba82c02f7aa3b120422e24600000d8f50ba82c327, 0x3e628643d3b42071e102f7a006b3c38f542f18c44f76c0ba82c15908687a2596bf4018933cc44416d3c040845277d3b18697808970f002405b32732a31a6fc8fa0de05f0ee0a824270d2273422b52fc65c0240003b43452bc3ca66024200000d, 0x3ca6ae6174ca27f7267424c50a826a6c61250ee70426d0f000062d6fe71637b7202a232d2165950ee00060961054e1790a80001da28606b42f0863b48f50ba82c31a1e140132a05b3c315943d87a2592273422b52fc5ad61427c05f0001da7aa, 0x3ca6fc6ae6172804ca27f7267424c50a826a6c61250ee70426d0ee00070d35836b36e8118fa83727b0002273422b55912420001e128606b3c33b48f51da42f0ba82c15908643d87a25940186905b32732a31a6fc7f728005f70d34522b2bc2e7, 0x15d62432c0003cb03e03e00073431e3210006bd82331e0002fc31d2fc0006ad82131d0006ad8202fc00027c27f27c00071c81f27f00071c81d27c0006ad81c26a00070d1e12863c33b48f51da42f0ba82c15943d87a25986983734522b2bc2e7, 0x70482432c00000d70d1da28606b42f3b48f50ba43d87a25977d46c1e13c38697808937aa0ee25a2257f76b381a39e09681b81122a26a4b70af27c2b42fc0bd32132c26d7048240ee00000d3b48f50ba82c1598690a84c572c5f403e1eb49b179, 0x17905e4724a80e60a800000d3b48f51da28606b42f0ba82c08643d87a25977d05346c8697808937aa70d27b0ee07a0778fa83725a2256b322a81a39e0af81b8112b426a4b70bd27c3a42fc32132c26d0a83885f41eb03f49b17915d62403f000, 0x42277d4018697800f024227b03f3220da0a80bd0e62752a90ea0c103f00000d02f7aa3b159021a0e60c12750c10005906680c12195cb0c100000d33323f6680ea0004015915ad17d0620ea4730e600000d14708e1ef21a31b23d0bd00000d869, 0x34d0bd0006385931eb0bd00000d2a221632d58f0ba82c1666fc0de50636e3197f702f3d62466741ef21a2296395a57370c52ab1d66725e43453232cf73171564c3670a800000d1e128606b3c33b48f51da42f0ba82c15908689302f7aa3b1053, 0x36e07a05f5065a811635f0a817d0622044a949c3441d673700600000d0ba82c36e1667f721632d2a202f3d646c4017aa3b10a82a90bd5a533521a21d5da0a800000d21632d2a28300ba4018692752a98ab66f0bd1431eb4c52e633b72663b5b0, 0x3d31c802f85b3e97a07aa1da3b13e63e88e48ef87a8692861e189325106b8688e578043d4013cc3c377d42f89605346c42218c44444f16d76c4524083d684d0063b48f56bf2590860ba82c15920702428b15603f1662a232d2166fc8fa58f0de, 0x8d588403f00002475a7884117648430240004687468dd3dd77784043d43a4313e58848d67638658501f88d18953ef09d86d00675b02400002f7a085b00685185078700600002f3d300675a83e3a78c678877815441124b8713d63e4036006000, 0x4118e08c98b88cc09c1da7430148d78410c10007878ca8cc0a88510bd0003ef05f0623a841187c0860a80008cc8c63a71507714511de23606989b2003fc0860008ca79f06200074b1e203f7508848ef3a81da09d78005f00002474b7501e2, 0x148413d80c14118e30c50e60da2883fd3ab3a51520e600006986914c0138ac8c98b88cc8d61da7430c58560da0e60008473ef46446c7b805731818443289187c0da0000148413ae8c98e38d78bc2888bd3ab3a53d223789d4178640f98920c5, 0x7467aa0c13d83ef24b0f00000f94714661850d93fd0ee0003ef01386d3ab3a50ee0130000ee3fd1528c679f7aa89d0ee0003ef3e784702446c0b33bf89d1e10ee00086914c0130698ac4423e70b88ed03f3e40b30130008cc8d60e60ea0007aa, 0x24626d2460003a37c226d0003a37c124600083b7be23d0007fc7fb22932d2a22e982c90122a0002ac2a222922900032d2e92072290002f733863820700000d81b20400000d81a2000001922596bf27e0951bb49d15900031831642c156000840, 0x3e78dd8b684184724b22a23d76275e45086678841b7c07b42467b87c37c426d7c633733b7cb7cc3d03d97cd45b7ce4037cf8bf22a00033b33d33b0003cb7ca33d0003cb7c933b00033733b33700083b7c833b00083b7c73370003a37c526d000, 0x89478f76c75d45b45045c8662cd78878b7917a143c79479574879813a74a3b333d3f633e40318a14d3fe18a0000148418477b826e3184638e218c33e0008c93d83b50148de78b8413ae3ef43378e4573dc4038c41df45f33d0003d83ae8e6014, 0x70d36b38c61e3c200000d37c3bf00000d33834d00000d27034b00000d7d534800000d33f34400041133f7aa7873b533832d32727026425f61a33f00041118a27026425f87d7b233832d32761a33f0008c93b50143d88418de3ef4338ae3e722a, 0x46e3e84080f27af4604130d23cc0003cb7b041300083b7ae4080003a37ac3df0003a37a93da00083b7a53cc0007e782882933832782f61d3c20007fc7fb0ea69a0156bc3443c26978f42831c44a72830007fc7fb31c7d334825f32734b34d3bf, 0x2f73cc0007e78288293c289475d4507447887a133832782f6873cc0007e78288292ac29990964a3c200082e7e782882927025f3c27b276d3cc76275e8b77833ff78478527000023d3cc43f7bf7a824b3e583c3da1da7ab87e3d83df3510f57ad]
private def c_0_4 : List Nat := [0x7e78288293cc3d83da3ef1ac85119c1c076275e45074478811e13410b4f03cc0006ad1341340006ad1c01c00003a31c01c00003a31ac1ac0007e78288292de2f730f0d178874445075e76233832782f6873da0007e78288298b63ef2de30f3cc, 0x77977a77b33882f3277433cc3cc0007e78288292ac2999096683cc0007e78288290d57aa85020f27421f7668cd33832782f5cf0d50007e78288293cc3e784946b78874445075d8cd33885132782f3ef3ba05487f0d53d82ac2999096680d5000, 0x8413df8ba3df0003df0d53ff76d7863df0000d585183c87287185e74306d8733ff0007e782882942486f4394042de2f730f7b83da3c24714153f676c18c3fe3a68600f93df0007e78288291ac19c1c05783da00077c7e78288290d583c83e778, 0x77c8693ff0d583c83e86c77877923677a41c3bd77b8510f13ef3ba3f687006b1524413a588a02f3ff00086942486f8ba1f88417b63b941983c86c14d2363c43ff0007e78288293cc42486f4042de2f730f3da3c209e75d78345074478884489e, 0x4184013c900076c09e7833ba45b24c84143e3f389089e09d2870bb7a63c93db3d20d70103ab0100003a301001000076c45b24c84189e24c00077c7e78288290d583c83e77877977a77b85133882f3273ef3ba8703f22de2f730f6870d50003df, 0xd13ba09e78f8947837917a11f80d640479476c79579779813a79b3b301045c0332cd8418473c97b847140824c01000086f4240d14043ba3f33d03fe24c45c0338417b847118c3d341324c0004363f60b44130008e179e0f979d3e9408000184, 0x9d86c2364573c43f614d0100004243ba86f76684a41977c01083e77977a77b78378578476e76f7707728488700d109e86c23641c3bd45743976a0b814d3c409e0007b84364404717764618e27751877743f70b80000b809d84109e00086f424, 0x7e78288293df3ff0d542486f4391f82de2f730f83c8723da0103ba3f687009d42c1673b843818c09e0007e742486f2de8288292f730f3da3ba77c0d10103c240476687041983e78384877978577a78477b76e76f77077209e4580b88417b6, 0x6a17f77fc7fb25a20020426a27c2fc32122581e81139e7400950ea28383001032c6a038609e0002700103cc01000009e7e78288290d542486f1f82de2f730f41983c83e3da0107783ba3c53c287084a8c78698e786c7b685a1e01533ec010, 0x1b64a61e00000d61536a616700000d3851530003bf0d626f0d60000b83bf7d806c2720d50d60003bf8fb2903803626710d500000d1dd0b80006a12257f781181e7fc39e7fb74027e0951591bb09e82c8386bc8f438c6971c43a24a774228109e, 0x2830d61673616ab6ac8fd13309439c12c49a1e000000d3613610003a436138536100069a6a069f24c1d06a47ea3842702830007d826f8f70b827227000069f6a038d24c0001bb09527e09e16769a6a03493866ac72c1e03847371e0000063279, 0x8ed1e022516769a6a028382e82f4b72911023496a66ac34527d36173737d72c39038d12369762f70b5273a13752af6da6c435536e6f31e000002f39c12c3846a352972c39e2b737d72d3610003b41c885402f86d8403ab1528c67460951e04b7, 0x73709439c12c38439948b6dc62f06f3553694946ff1123cc0003cb06f06f0006bd06f06f0006a502f37d3c972c3901236e65272af3cc0006a56b13923c90006a36af5403c40001538ff3610003b40bb02f3ab1528c686d7aa3d88918d9840746, 0x7fc7fb31c7d33488307ea8373cc0000bb1c885402f3ab1528c686d7aa3d88918d98407468ed1e00be6b86a516736134527d69a6a082e82f3cc4b769f1d03848f87ea1e00000be6b83616fc1676a069a6a56b13b402f0013493c42911023cc, 0x70b6f23943ff00070c6c62ae39936f6f03ff0001922596bf1592253647397412ba7272d538d72c3ec0002712d52d50004b78f516769a82c69f3cc8303da8fa7ea36e6ab93435e6c46cb3813df00000d8f51dd7d86a92728fa8f736e39c6eb3da, 0x62d35e6d44130006fc7fc7fb31c7d334881e71b35862d35e6d44130001922596bf6fc8f583069a3ec3ff72773c2d536472c74039039e0318114080006fc3ec69a1922596bf2d42ba7247426f62d536e3586f56af3ff62d3786c92ae6d536936f, 0x1922596bf8f50b86fc2727d84083ff7ea83770d22515974039e8114b741369f72c27b2d570762d35e6d42d50004081922596bf6fc3ec3ff72773c2d536472c74041339e8113ff0004b71922596bf6fc4133643a47403683886e32d56e7707357, 0x83373a39e3686de7003893593677256a46b56b038539669d6a370a38435e70c41600073c6fb73a6f93684130006a10108384080003df6a18f525a20020426a27c2fc32122515974081e4b73a469a82c69f8302d536838832c2806e72fe3ff000, 0x1594b792841628070c6f12ae41800035728062d35e6d44160002d43533a035a0006bd6b173a41339e3536fd6fc8334166da3897276de3646b43633576b538869872c41837d70c35a35e6d43530006ef6ee39639b7374180006bd6b14133536fd, 0x8303498fa36e3ff4187147072ae2fe73772c93409e00062d3607204180008f569a83069f6ab93462d72037b6c46cb3813ff0008f502f4b73df6a12253a481e1598fd7402c012f3ff3894086bb35a4183686da1372c753d35a0003ff0d63df225, 0x15287b0b38c63d87aa09e00002f09e3a50698470d946c09e00009802f3ef1c83fe3fc0d906986d3ab8401523f18c67b80f90ee79f7aa74646e8d13d80140f08ed8913b676c1563168d914e45b8540bb44c88d4351e08f535a09e16769a82c3cc, 0x5f0624110ea0a87aa87d3d80147b284109e87b1e009e0003514058b54064208458db8471e00003ef05f0620a87aa0148413d841189114c2883ab3a509e0ee09e0003ef4113a80d87aa0860ee0003ef02f01309809e28642114c86d3ab3a541a, 0x8f582c83040641c69f3da7ea6ab3ff93436e36b62d8fa72083737b81170a35739c39a6f24250001f90f23e02111f14b710641870727372c2b339012352741c00083070d3f17ea3d440600000d2a13f10007640f135a0000c18e08d60a80003ef, 0x24b86f4242f730f2de3c23c20000f23e069a4253b46a02834b72911023496ac42672c37d7372bb39c12c42a42500002f4b74293b421110652942a0004b72911025294290002b33901235274260006a069a69f2831d06a57ea3846a928300069a, 0x1c88360be6bc81101530d8fd1be6973a21c431458901500000d3c23c20006a17f77fc7fb8383c284011e13410b3d178974678a83e8430d17784459092992ac52f3c20008740103d10006a17f77fc7fb83878874b75086645041e0103d175d404, 0x4004250d61676a62253c20151f12111f930d8114b73a46bb3d17402bf13038940441e4242cb13953d00e0006da4133683672807004240001372c753d41e0003a23a03534040003462bd3086323d100022539e7403462bd30d63230d0001670d6, 0x72c2fd1b239056c3df00016769a3cc2838f53df8fa82c34936e3ff01500009e0a88ca4271e284984074616576435a7b27b341b7b40fe3de0f63b93ea40d0b310084106b4700f218509d0f842e1c71c816b3cd3cf44240113b00e8451fa3e044d, 0x3683883572736e742400030a39e69a6bb38940442b4243121c35884240001c531558842b00016769a0154b73493df3b46a06ac1932d642572c37d73739c3061b956f3df0002fd1b239056c4250004b71853f88f51f12111f9197830418707273, 0x81e02f42b3c238c6bc6972c93a213853e43000069a6a083038632c42b0000a81e28ca84984074616516d45d35a7b27b341b7b41853f825a6a10be74081e8f51f12111f939e1bd2008112044b726a3a427c2fc3214243c27ea83083869f3ff32c, 0x3626ab37c7ea69a4360001f12111f96324320001e28ca84984074616545d2252bd35a7b27b341b7b43466a181e4b781139e6b32d64301f12116324300008111318fd6a17f77fc7fb25a20020426a27c2fc3211e28ca84984074616545d2252bd, 0xf218509d0f842e00e3a53b702f13b0d73cf3cd4423f818c16d8d045d3df6a12254243462bd3084303bc3a41bf4323b42834360d64386ac00e0001c639c3061b943839f3a44b71932d656f4380008115864b730e3a443800000d4364360004b7, 0x3f00b609e00009e0a87641e28ca42735a8408497467b20b31657b341b7b40fe8410f63de09d06b42e0f800e4204418c831844d42d24e00e00009e0a88ca4271e284984074616576435a7b27b341b7b40fe3de0f63b93ea40d0b310084106b470, 0x70738674071b39e42400036252748901d01c01c0006a17f77fc7fb25a20020426a27c2fc3213b43628118fd0752ce3df3c23f048901c08b3f000036252701c82470270137935d72001c0002ce38c38b73b6992cb28f3f000000d11e3df00043e, 0x7f77fc7fb25a20020426a27c2fc32114c3a53b43628111be8fd31869701c43012172c3866993a23141c458901c0003b47f77fc7fb82c3566a125a20020426a27c2fc3213628113bc9106c36da32c35c3a03a1386424720742699371430000225, 0x43a00037143a43939c43a0003716c64393653926ef43a00071470737c4390008118fd3a470b35c4380007f77fc7fb3623bc83972643243200072c7f77fc7fb82c81183028f70642436b37b6cb43200034983070d28f0002ce2cb28f1be0006a1, 0x72070762d3b46996a06aa3626a839c5a43976974300006de6e93cc3656fc3f00003b41030753622ce16d0d714c3e703f6a17f73bc8117fc2917fb3f082c35601c38b6991be43238e9106c34306e743835c36536a7206f643a01c00000d43a, 0x70d71a7ea39f7426af3a243f0003858ff6c77076fc62d3653b46a06ff35643b0007204323858ff6c77066fc38d36570b6ff3846ed6cd62d3b435669a6ac7ea43a00081570d71a38d7066c588b37c36c8147d82728f78f86ff39c36d6eb432, 0x3f072c38669943f1be3f00007266dc3cc3556fc6ff36543f0002913622ce4263f043f38e1212af5273f00003569106c335c43043b43f00000d43b43b00072043a43b70d37c7ea70772737143f43b00072043b81e70d43f37c3627073b462d43f, 0x85106a8693b10520f53a93e83e70880d92a646c05200009d8693b102f8b50670523183b20520008cf84346877743142787f8800f561c44e0003b42ce6fc3656ff35635591d6f32bb39c12c42a44b00015343f44500070d3f143f0003b4291362, 0x19c4ec11e0007648434687774314270b326425f78886645075e75f8ce32d32785144e06a05286909d3b13bb0373b23e80b70f561c45200085d3e50f93b23ee0bb0b44353b20003e70880d92a646c3b20008cf84346877743178886645075e8ce, 0x6af39f46200000d93344b0002bd3b41033622ce2913f00d615344535d44b3cc4594601be73b39f13352b3f00003b46993866fb91c70035536f6c36e438f4600007fc7fb35d45935645900000d11e4590007644528438cf79f11410b11e1ac163, 0x35a76406b47046d3463b43627fc31c3cc4597fb7d33484624646996fb91c38670036c36f6a46b06e438b6af6a33964620003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d47034c2c631063d4640003b43626f874241244b, 0xd644535d4626fc3656ff35646683091c25446439f7426af3a22540003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4706fe71f32e2ea2a363a4660004451533083e703f8487aa0248478410141650f63b93de3ea40d2bd, 0x34618579f14c3a51c73cd00e1030753623ab42d16d3cf0b64201fa4004647423a26af69739f37e6a42b712a39448b6f50920443656566ff3614620003083e703f8487aa0248478410141650f63b93de3ea40d2bd35a76406b47046d3463b4362, 0x3cf79f14c3a51c73cd3ab42d0b64201fa40030801c3f02542e36de9108f146269938672c38d4676a44620009108f137f46700031846c3083e703f8470248418487aa0140b31000d20d716544d0f63b93de3ea40d2ce3e02bd35a76406b47046d, 0x46246946474272438670737843043b4620003b42e336269938672c38d3906a46b06974123963a06e46a36f936a4690003b400e31846c3e703f8470248418487aa0140b31000d20d716544d0f63b93de3ea40d2ce3e035a76406b46d47018516d, 0x1c3f02544623cc6fc3656ff35682c6c746635d01c00000e31846c3e703f8470248418487aa0140b31000d20d716544d0f63b93de3ea40d2ce3e035a76406b46d47018516d3cf79f14c3a51c73cd3ab42d0b64201fa40030801c3f02542bd346, 0x6b46d47032829a2df63446b00000d7d746200000d7d63f00003b431846c8478413e703f8487aa0143de76406b14c0240b31000d73ab42d0d235a46d0f63b947018516544d3ea40d16d3cf79f3a51c73cd0b64201fa4002ce3e000e3462bd308, 0x8487aa0248478410141650f63b93de3ea40d35a76406b46d47035d83071f6fe26f32b6cf32e2ea2a37d43563f04627d93527dd7de46b6f46e946f4810003ac72c38d3846a446f0003e703f8487aa0248478410141650f63b93de3ea40d35a764, 0x12d40a48c0002251531ba8ff4fb6fc7357f27e940f48a40e7ec40a40a00000d40a40a00000d3e248a0003a31ba1ba0003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d47032e2ea2a36344880003cc6fc3623493e703f, 0x26f32b3527d47d93f04624940006fc73540f7e940e48a3eb7ec49000070470837d2a80002253e703f8470248418487aa0140b31000d235a3de76406b46d0f63b94701851653ea40d16d3cf2ce79f4886fe7202a811937b48c71617836a667178, 0x4907077f22a84990006ad49a49a00071f71437049a0003622ce35d82d7074264990002253cc6fc3623493e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4704816ce70d3566ff32829a2df17871470746f2a87f27de4907dd, 0x18516d3cf49429149949d35d8306fe6cf32e2ea2a335635546b6e86e90a94940002253cc6fc3623493e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4706ce70d3566ff32829a2df17849d0003623492253cc49971f49a830, 0x49d6cf71f6af6a332e2ea2a337746b6d06f436d39c6f328f0000d67fb8f54997fc3b47f71536a635635d6cf49d00000d88b4990002253cc6fc3623493e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d470, 0x16337b2ee4fb57719b19b0004946f44a64b60006fb3923a27424a60007f76ff2e33561536b24940002253623e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d4703cc3496fc49415344574128f35d39f6fe, 0x2ce3e016d3cf0d615344574172f39f1332c46af6a352b19b4599326f392f2ee19b0006af3c44a636c2ee0003e703f8470248418487aa0140b31000d235a3de76406b46d0f63b94701853cf13339f79f3186fc2434b63282df36c4886fe716114, 0x10b0a15095786077b11490b150c4bf0006ad1491490003a319819800000d1ab4bd0003a31ab1ab00000d2f52f50002253e703f8478418487aa01435a3de76406b46d0f63b94701850240b31000d279f14c0d73a51c73cd3b41033621653ea40d, 0xb82727d831c7d33f04627d93527dc40a4fb1481621984ee10b0c00a16de3bf4c124a2756076562060a10006575ba1f54c10007640f17b27b38490d10b32250b82727d831c7d33f04627d93527dc2f51f20cc2da4fb4bd1621985744ee1e92e6, 0x85d8413a70f68497aa7b53b90140b318576479f0f11140d11651001637b20f27b34bf0a112d0ae1074ee19c13e1571984c55491e92e650660e7b11965b10a100023e1ce5064c50003a31571570004bf7640f17b27b38491650d179f0b37aa225, 0x3a26db6973544b76096a937c4c500036e0316db6a33974c50002e36de2253622ce7fc8373647fb8f17417391140a139f1332c42a33711076af93153738d6f909136c4bf00062d3716991070008302250b82727d831c7d33f04627d93527dc7b8, 0x6fc7354ca7e940f3e240e7ec3eb4c80007193657157f24ca0003806f34c569c8113854c80004b70316ab4c500071f83038839d7056c339038d36770c3846cc4c536882c6fa6f326b38569c6093546db6c437526b0008306b273c4c582c6fa6f3, 0x3ea1850f83ad40d1014d13a51c71c816b3f94420d90f931446c68e2df0fb0003cf3a60d23f93f70533f90003a202f0d71383cf44216d2c945d53329a4d100071f6fc7354ca7e940f3e240e7ec3eb4ce00070971f8304c882c69a03169c811364, 0x3bb0520373b23e80b70f561c0370008434687774318303a274279f8490f111410b0b316319c7b27b341b7b40fb3c87b84700f51884ef0fb0008438490f17b27b341b7b40d146877743179f8b60b34273a20fb4707b834c3288410f63b909d42e, 0xda8bc2e92de0b70688dd2880fb7928bd3a53173d289d89143418406800087b26425f5ff0fb0008414468720b70003a28c574206a0000377640370008434687774274310fb78886645075e75d8ce85132d32706a8693b18cf24b26425f44e09d, 0x1e108a10188a4000fb00007509d81169c2086754b921d1010003d88580fb0000373a28308cc8c98e386e1da25f0143d83ae84124b8d787b06a07876c0684e145b3c519645c7b82cd4154712103b006e4c94014cb2350da0003e70148413ae3d8, 0x3f28e88aa24b0fb00028038e8306b282c03169c1dd2727d83560fb1da26425f0143d83ae84175f87b06a0784508b74e14dd8667b219627605d78832761b0b133361a1d10a652205d00038e41187a7630fb8503a88d209d06b86d7a341a02f86a, 0x8418d206a0784c919614908e5cb3335ca1d114356710100036c82c83038d7276b238e0314e66a73560da03739f81169c05d75a7878c67888514113a887c0fb2a615077123689c45120806d32022f2215c55bd33505d00075a78841179078f3e7, 0x79178b43c79479574879813a74a3b31843dc4037b826e0d73a50d84341840000148410782372331fe2107574c91841840003d80143ae3db02f7923a51dc14e3b61840003b51dd2727d882c8307aa85021620f3a83ef1f83f28cd0541fc32d327, 0x3e367a16d4093330e53e41545d313508e4fe5d618205d0008306b282c6a735638e0314e669c38d72736c0370da05d3b51010143d88418de06a3ef1844330370003ae8e60148413d83e778e8dd8b622a89478f75d76c45045b86645c7882cd7a1, 0x7878513a80fb2a61502361de89b06a00038e82c03169c1dd2727d83568307428c93b518a7aa85021620f7883e53a83ef8661f87614503e73f28cd0541fc3172d732d3278d25cc75775d3513203a94425e10f49163ee91818c3b68d01af0d42f9, 0x41106a24b78f7907aa01484187b3b676c45b45c1681691c68947a125f2648862378c08e340332d32718c61c4433511fd8911010000143b61681c68413db40202f1873a58a28a40da0002518e441106a8ed8413a70147aa0d40003d877f1da, 0x45008a3d875f06a0008e428674b75081138e69c1e11da8504018a787a86e8ac8d23a806d35176366908a40065492521d08a0000d441106a24b89478f76c7a17907aa0143ae84187b45b3b645c1c61691688dc0da14f1013aa3c37924010f306a, 0x6266592811790e46254fe0ed0da0003d877f1da4197878c68513a83fe3d20fb14d2a63d33fd3fc0d90d400074b7508e428608a3d81da85087a3a88e508a00074b7507888664508e425275f08a08a0008306b235638e0310d406a78874b750866, 0x82c4110d424b76c78f7907aa01484187b3b645b45c1693fe8947a184979143c79479574879813a74a3b38e13ae3d202f7922928ed25f26435683074238e03169c32d3272a661c3fc3513200d98913fd0671fd3161c17b80f942c4020bb2af, 0x3103e057c2c62da6570370007640f51884ef0da0008306b282c3563a238e03105d06a08a4110d424b89478f76c7a17907917aa84943c0143ae79484179587b45b7483b645c79816913a3fe3d274a02f3b37928e10da8e30683c52370f941705d, 0x37f4c86b282c72703169c4e68119313a26a77423564ce03705d7648434684277774314528cf79f0f111410b8498b616319c7b20d17b341b7b40da4707b88410f63b93c810042e3ea18509d40d0f82150f24f502f0d90f93a544346c16b1c42c4, 0x4e68119314ce6a735611e05d74b75008a8c918a85021620f21f3ef1f88cd33832d3275ca0370008306b235611e41133f8cc8c98b809c7aa06a74301424b84176c8d745b0684447b84154718e205d00071f83026b71939f38d6c670536c38e709, 0x79f4bf6fc49432829a2df4886fe49006a17811416348c06a0006de36270d74135d8f139f0686a339a06a00039f36c3656af6cc7f205d71606800037537b72603705d00071f83026b70971939f38d6c670536c38e37f4c86b20373806f34c569c, 0x39f39b6a308a0004886fe2253e703f8478418487aa01435a3de76406b46d0f63b94701850240b31000d279f17811416348c08a0006de2253e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d47018516d3cf, 0x16d3cf19b6de2e306a08a36474173939f1332c46a352b39b8f16ca71828d12509c11937b53706a00000d43209c0002253623e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4706fc49432829a2df4886fe49008a2497418f1, 0x3754106c536c08a00074139f22544570d7077182e339b09c08a6ca1173795370da0006bd28c08a00014c8478413e703f8487aa01476479f0f80240b31000d73b435a3de06b46d0f63b94701850d23a51c73cd10328f2253621653ea40d2ce3e0, 0x48d0f500022535d71f11416348c0f30006fc2253b43622ce74139f1332c46af6a352b2910da35d03771f6984903a221b3a03754106c536c0da0002251033622ce7fc3617fb74139f1332c46af6a352b2910da35d1140a103708a6985373a23a0, 0xf37070f510117839f36a38b6c43797171507f249001c0002252ce6af6a311e7f249015035c1173792a56d05379042c41696b03961780006cc6a435c1690002ce7066d12b339012311236f53015000071672037911e00000d4ce101000079096, 0x3a148e06a0003e703f31846c8478418487aa01435a3de76406b46d0f63b94701850240b31000d279f14c0d73a51c73cd00e3b41030753623ab42d16544d3ea40d16d3cf0b64201fa4002ce3e00f801c22528f06a08a6fc0da15312d6de49429a, 0x76406b46d4703566ff32829a2df4886fe70800b3c90f300000b7f57f44903643cc73900b00039e1536fc2ce3e07190f37076c72a835636b7f26ff49029a1506d03790da0003c474139d06a3c971e72f72d12709239b48b06a00073973813409a, 0x3c46a56b10be3e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d47018516d3cf79f1531ba12d0da0f382c6de6fe1c01343715000da0006fc0be3b43e703f8487aa0248478410141650f63b93de3ea40d35a, 0x2e30f30003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d47032829a2df6370da0000be3e703f8478418487aa01435a3de76406b46d0f63b94701850240b31000d279f3a51c73cd3b410307536206a3610da06a0003b4362, 0x72c2b33901230a929b10e36d5301500006fc6a56b13b43e703f8470248418487aa0140b31000d235a3de76406b46d0f63b94701851653ea40d16d3cf2ce3c934c2c631071e0da6ff0f33567376e93992bb38412c69839c42a0f500000d37c7ea, 0x40d35a76406b46d4703432b63016361780006fc3623e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d47018516d3cf82c6c76de6fe26f32b35d3497d47196cf3f032e2ea2a346246b7d96e93527dd7de3ac, 0x18641a0b91de0002250be3651dc0000f92ce03f35a7b27b37ea0341277424e94042cb13939918f66e53218334111268b20618419b19b00057864a18819b00000d15d18800000d2f01840003e703f8487aa0248478410141650f63b93de3ea, 0x38f69c28c0000ba82c26b0008d384a2360003e33d61c91542330008c92213ef8848d37573e53d33f60b428743e22a0003b58432210001e28d68e03a803f8413e609d1de86d1de00002f3f28413a78491e28843b18d18e08690541de3ef1da1de, 0x2e728d0007fc0747fb0ba1b00006ce6c72a16df38f6e01b000983890d6fc36d3546d76fa3b42806d86fb37800900028c7fc7fb0ba82c28c00000d7f728c81e3852e769a28c00028c82c6c76cf35d28c0003620ba28c6cf35d28c0006ce6df37c, 0x33f57a07b2ff6e96983842a50001c81b90944b033f0006af3b43556a47373674e639f72c6b17e03717e27387e42a50006fe71f2172a100000d3b46a56aa6ac6f436c28c3623553bc1b06fc91d7413852e72e328f0003b44b73628361b06a67f7, 0x3b618c1c96fc7f70097d40f335536d19e8d01543f028d28f0016d04144623202d735d2a77d971f2a13527dd7de2a52ac31334d5b238f2fa67a28f00000d21f31300000d2ac2ac0003b43550012d72e136d1c83172e382f3776813132a539c1b9, 0x6f436a6a36af3966fa2e76697414b41bf3410001c839c0941b94b32a50008c98cf8e03a83ef76174b7507888664501f83e73f28cd3170541fc75784178d8d244275d2cd03526b40086d7fb6fe8f526f32b0f43a902f2538a07fc3b428c85d3b1, 0x78d44203586d8a07611fc2cd4000f47888664508d275d8418cd28f26b7fb8f526f3987fc3b428c3410090f335c35d28d00126b0001c87aa86d02f3b16fe71f0804278d68f53b426f7fb7fc6cf0f37f76fc37b1a893036e36d3546f32a56a591d, 0x6f258337e2eb6c33b200000d8f51dd3b08fa2723277d82263b000070d3293ad22683771e8f72283b00003683566b33ad0008f50ba82c1662a232d2168fa58f32928f0003273298fa28c0008c98cf8e03ef74b75086b1f83e73f23177573a8054, 0x7d825a81a81b26a27c2fc32132c3b23bb73771139c62d6cb6ef9342807066d63793b200037d70772762d3927207423783bb0008fa8377aa1f88cd8f50ba02982c27b70d3f23171c871462d72036037b1a83a43be6d46c46cb8fd6b328030b1bc, 0x6fc4be5a00e92800772943be3c370472080c36037b0841a86cb4ac39a19e51051a0fa3b00006bf8691c83c362d72c7071b208d3904a83c30006bd8223c300073771139462d7269343be00000d7aa1f88cd8f50ba02982c27b1dd8fa284272837, 0x47d6fc4ba5e00fa0764820430003cb0430430006716a224236870d3c50007aa1f88cd3b186978078886645075d8f50ba82c1700293e73f21fc4003a985d18715441472a6bf1c83b78d005428f70d27b3b03b23563ad3688372e722b2bc6a26ae, 0x35636e3c504368a6360cb39b39a24570d7373683ad6ae83734522b2bc3936fc4be5a06db28014004b2942aa37e5ef3c326c7044cf03e72964b04300044268a6365e92450cb0007aa1f88cd3f28463033020cb70d7373ad1f004383734522b5d3, 0x7aa1f88cd86978078886645075d3f21fc40028f8f50ba82c1c83b73174420543b61878d00433b23d424204300000d7aa1f88cd86978078886645075d3f21fc40028f8f50ba02982c6bf3e73a985d0543b61874141c83b73174428d08462e2, 0x70d20e2e72bc3ca5a06a26ae2943403be9313c370472080c36037b6c46cb39a3936a468d38a3127262aa0007aa1f88cd3f21fc4008f53b186978078886645075d0ba82c28c3e73a985d0543b618715441472a3174423d62ce20f2993b0043245, 0x4423403e82c19314b735f0316cb39a3936a968d3333126647262b134000039d2c17155b420c2c100073173b3943e800000d66415d24061a26356761d1823c800020e3452bc5953c50008f50ba82c20f8fa36e0293564003296fc2807f7170442, 0xba02982c3e73f21fc4003a985d18715441472a6bf14d3f33d61c83b73174428d01703b020f1e86fc7f78fa1cc32935636e2aa8302a232d2166342ec03d3c53c83336718f70e933406422d6963400fc71e2284850640006bd0fc0fc00000d400, 0x3291cc2801e80293173e78468302a232d2166346653c83c52ec2d33350fc5da5952471622aa71e1472442b55680fc0001db2281d61f06042aa00014820c7f27417152c130a71657135f0fc00000d7aa3ef1f88cd3b186978078886645075d8f5, 0x82c33423e15a61b26856261a1793340006653c52b570d3340007aa78886645075d0ba82c20f6fc1cc7f72aa71e2271d570d61b3c523e2c100000d8f57aa3ef1f88cd78886645075d0ba82c20f6fc7f77357e93e27ec3eb40e40f3f21fc4008fa, 0x82c20f6fc1cc2801e884620e1411ce61b5e71ea7041dd26856261a1791ea00000d7f78f50ba82c1dd71e3c68f770d3bb2e71dd00000d7aa3ef1f88cd78886645075d0ba82c20f6fc1cc7f71e81dd3e78462c13343c670d20e3455da20e00000d, 0x8d002f3d23e95621d12400a74f72c124a63759950a2940b20d06db6af6ae6963870b20005e95ea0c354319e6226252ff2c10002e80c362550a50d19e8bb0fa4f00c300000d27626856261d17920e00000d8f57aa3ef1f88cd78886645075d0ba, 0x6360e22f22f170e03e00056261d2632e800000d14315d6356680c703e2757b120e6365082f22f10e270e2c10008413b46bf72a4b820e00000d82c36e3561ce21320e0b214317915d1a91ab59656324a26c61d1ab0003a31a91a900000d720704, 0x2681d10a75e94f70e22c15ea2e80b20c323e5b26482f22f170e0a70001f83f28461f71491f608e4fe7f57420d07f42ff6ae20c5e06223672e800082c36e3561962630b22c100000d7042c12e81d124003e03e0007046356680c703e2754f720e, 0x2f3d23e90b262519e5440c71ec4f70c30a45760a400031204e4c00b200000d72070482c20f6fc7f77357e93e27ec3eb40e40f36e3567aa3ef1f83e73f21fc02f1a34003a985d3d21874141cc1e83d62508d03b186978078886645075d8463e9, 0x59870820c03e0003ef1f71495670a700072070482c36e3567aa3ef1f83e73f21fc02f31778d4421a34003a985d3d23b18692533b618741420f6fc1cc1e83b73d62508d078078886645075d8460a75622635ea0a41f71495670a40005ea8693b7, 0xd21917782c3567aa3ef1f83e73f21fc02f31778d4421a34003a985d3d23b18692533b618741420f6fc1cc7f71e83b73d62508d078078886645075d8463e97041ab03e1793350a42402ab2a95626362635ea0a70b262519e55a5448bb2f1, 0x8cd78078886645075d0ba82c1e83a985d18715441414d3f320f6fc1cc8fa32936e0cb8d03d60fc1ea7f77357e93e27ec3eb40e40f02935672a6bf03e7f220c0a470d2e72bc3ca5a06a26ae2943be3c303e0001f83f21fc0542273030474bc0a4, 0x8f50ba02982c3a985d18715441414d3f33d61c83b78d020f1e86fc8fa1cc32935636e0fc0cb03e71e6711dd3027046a93c34b703e00000d8e03ef3b51f83f231702f3d21c87aa3b18693b78d105478d3e92533b64421a31fc3e74001c90648f5, 0x4421a34008f53b186978078886645075d0ba82c28c3e73a985d3d22533b61871c915441472a14d3f33d62ce3e903e04303e00002f3e98d18e03d23b53ef1f83f20547aa3b18692533b678d3174421a31fc3e74001c90648cd78078886645075d, 0x7f778886645075d1610b21d514708e21a0c331b3356722471625680b200000d2a927508e5990c300071e8f72280b200029836822b5a00a70001f83f23171fc3d42272b50a459d68a39b0430003b57aa8e03ef1f88cd3f21fc02f3178d105478d, 0x78886645075d2a20ba82c3f22e23b63e784622e2aa1d514773772f5e961b20c3020466a24d24a109f0e219a6735682960af5040fc0006bd2560e20006fc71e6718f76eb06312922d0cb0fa0cb00083b4930cb00000d70d2167aa3ef1f88cd32d, 0x1928b0430a770d8302a232d2160b21cc0cb0fc0c32441431d121a21d61b5da26333556761d18203e00000d70d2167aa3ef1f88cd32d86978078886645075d0fc0c32a91602448ab3355da1d81485680c30001cc7aa3ef1f88cd70d32d869780]
private def c_0_5 : List Nat := [0x86645075d1d12408ab0fc00000d8f53b57aa8e03ef1f88cd02f3b186978078886645075d0ba82c3e98d13d22533f205478d3174421a31fc3b63e74001c93a985d18715441414d3f32458fa36e0293562e26fc2807f728c72a6bf1c83b78d003e, 0x36e03e17006401928b0cb0a733323f17d70d83032d2160fc19a1cc5ca14321d1dd56719627624a59f24716256803e00000d4001871498bb5a259f1c31ab73b2971dd00021a1435cb23f1d15d61961495671ab00061a61d26319a00000d7aa788, 0x16632d6fc19a1cc14028f60f28b19624a58e06400000d3b57aa8e03ef1f88cd3f21fc02f3178d105478d4421a34008f53b186978078886645075d0ba82c28c0293e73a985d3d22533b61871c915441472a6bf14d3f33d63e92456fc7f78fa356, 0x82c1c83b73f23174428d01fc3b270d27b2e23563683ad34522b4be5c60874b82f938e6880cb00000d7aa3ef1f88cd78886645075d8f50ba02982c1431d10643b270d3ad2e734522b5c41961495670a70008f57aa78886645075d0ba82c28c029, 0x3026a24bc3681d51f070d4d232d37a14070e61b0e20a700000d7aa3ef1f88cd86978078886645075d8f50ba82c17028c3e73a985d1874141c83b73f23174428d033323f0a70cb0fc0640640005be7aa1f88cd86978078886645075d8f50ba029, 0x1f88cd86978078886645075d0ba82c3563f205470d2a232d22e66521a01928b0c30b20b20005c22271d57376152aa1400cb0000a739c5c22272287370a700036e1f83f22e28697803171fc0547aa8cd8466cb68a0a40a77375c22280a7000094, 0x40028c3e73a985d41472a6bf3170548466fc2800a70cb04368a0a40463024bc0041f00040007aa3ef1f88cd86978078886645075d0ba82c36e3563f22e23e71fc4003a985d31744239a2b96a23680b20430a428b63604300000d7f76fc7aa3ef, 0x28c03e1711973da0640048fa31f20f2993b22420040008f57aa3ef1f88cd86978078886645075d0ba82c3da3f21fc40028c02900431f20f29924270d8373ad0040008f57aa3ef1f88cd86978078886645075d0ba82c36e0293563f22e23da1fc, 0x3e0003b41b07f781e02934522b2c502900000181e2e78360290008e03ef3b51f83f21fc8d105402f7aa3b18692533b63d23e731778d4421a34001c93a985d18715441414d3f31c83b73d62508d078078886645075d8cd3e98f56bf72a0ba82c, 0x6fe26f32b3987fc3416fc7f77d435c3791a63f00299304623203623562d735d29f7d96ff4993522107dd7de0432273422b55ac30339b67d0290001c870d34536b6806a36af04b54003e0804b41bf6a46b03960430007077143ac39c72c6a438d, 0x4304620f2106ff0460000465ac0190460004c75ac04728b63104600031730339b67d0430007aa8503ef1f83e73f21fc3174273a805478d4422cd4003a985d7610f475703586d8a018c8412533b61c91544140043b47888664508d275d8cd7fb, 0x7377119343710c30006ca28d3b46ff6f207483728482d4383846991253997420b200020f2106ff0a70006a669a2842e77f70640001f83f21fc3177aa4278503a805478d4422cd4007888664508d275d8cd3d47ea2273422b50f369a3203622d7, 0xc30007247f516c0003b43560a77aa7888664508d275d28d0ba8416ca8f10b20781dc8370e17356ea7e948a7ec3eb40e40f7f23656b16a58f416c4c70940637370b200035608e2284c97373c13990fc74216c0003567370c316c8f137f0fc000, 0x2848377d825a2250be20020426a27c2fc32132c8258313868261256e774282734e73737f0b20001dc1dd1668371dd0001dc28d0ba3b47357e948a7ec3eb40e40f7f27f33656b16a50c383016c3920fc7377263991dd0000e116c3920c372634e, 0x20c00031739e30b6801f70007aa7888664508504273a81f83f20548d275d8cd1668371ea0003b406435628d7f73bc8111dc16672070d70471135c36b80c6c36ca37b6cb6c437e1dd0007aa7888664508d275d0ba0b83b43560b21dd6ff166272, 0x72070d0e17047113451f720c37922d71636b6c46cb16922e6da38e2457276b138b16900038f38782c7268f224500035c3c13737a76b022e00037e39a6da1693c17a71690003658346a539237d74270737822d0007154ca3658343786a5742392, 0x3451f720c0000297aa8503ef1f88cd7888664504273a83f20548d275d31778d44203586d8417613e77578a00040ba1fc2533b62cd4000f41c93b43a985d18c15441404602f3b10640b21dd1ea7357e948a7ec3eb40e40f3566ff2d732028d, 0x2d70b20a71dd1ea7356ff7e907848a7ec3eb40e40f16991035d8302a22165a74c429f2563656b13c428f6976c429437639e1011690006b13b435d5404126cb72673b37603729400038738e4ca6c508428f00071520c74139d6af716388091256, 0x6991dd6f61256d36d535c0290007073a23766f76d41251dd0007aa8503ef1f88cd7888664504273a83f20548d275d0290ba3e71fc31778d4422cd4003a985d7610f475703586d8a018c8412533b61c91544140043b402f3b104628d064320356, 0x7924010b975b0060060007aa7888664508504273a83ef7611f83e73f28cd31705475784178d8d244275d03586d8a00043b40290b80ba1696fc20f2993271660742722844b77d82e32421ea70d25a2250be81120036b20426a27c2fc32132c386, 0x4b11253a074216900016928f4c91961690002251694c94e11ea23125e6f528f0003b64a74e839e1bc8113a44b71ea0001693a03767266c438e16900069757238e3127261690001498bb1825920290008504277aa3a80291da8e42522861e143d, 0x600a7fc31c20f1667fb7d334870d24228f0006ff90435600a00a0003b43b61c80068417fc20f3273641662991b07fb25a6a12250be4b71932d63550ba20009581128420436b26a27c2fc32132c3867077278f40291696da6c36e722e1a1720, 0xaf00026b8c98cf8d10778e03ef74b7508841f83f20548413b186986d22a7610043b40068d378d4427573e71fc3d21a34002533b623325043e7888664508d275d8cd3e52257f71ea1b00af1930702b449e09f0af0007f76ff1532e72e3294000, 0x6a12250be0ba20028420426a27c2fc32132c3867278f40af0700700008694b71930704ab49e13609f4750700003b18c98cf8e03ef8d174b7508841f83f205484126b00607b86986d22a7610043b47888664508d275d8cd0af1533642e72e36ff, 0x3cb04c04c0000d00ef1366810af0008c98cf8e03ef8d174b7508841f83f20548413b186986d22a7610043b426b0068d378d4427573e71fc3d21a34002533b623325043e1c87888664508d275d8cd3e505b01907b28f2947fc3641661b07fb25a, 0x31775718c4428d00543b68c97fc31c16629932720f1b07fb7d30294b72d61930ba34828424269a70d8373201692250be81107707107022c39e2c319624a2762635b95920af23f21950c0b00cd6291815704aa04e04e00005004c04e74204e000, 0x4606428d3562d73206ff6cf0781a135d37970d0e171370620c9340506a507043b7270770770008f43713764b17427381c30770001a11c81b239008d07007000086936f07b4af07000039c33f0500003b426b86d02f3b11fc40078886645075d, 0x7874173136539a73233f0cd00034522b2bc5950c30003b40642d728d70d0e170472071120c22d0af7f46b16a50c30b000070d3657f272071537935c71636b39f6cb6c46a46b038b38134e7270af0000069047f76fc3b41c86fe26f49d6d0, 0x3b11fc3174422cc40078886645075d7571db42318c8d00543b616d8417618c926b0060043b404e6fc7f79040774900ba0460643562d73200b26ff0a71a10b02a235d8f132d2165a70c328b0cd29736c0e16455b47151f304e00030a36c6450e1, 0x1c84b71974a90b20001e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee2280631280770b000072a6bf61f47d07700086d02f, 0x8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee92138472c0e10001de6bf1e28d68e003f3e706986d02f3d288474b7507801da22a, 0x8307270733996f71690008f51e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee6dd6c607339962d7427118300ef0001e21de, 0x43e04e8ee3b109416922812807707700039c8f51e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee0ef2806c96ef62d36f707, 0x6f132716918100000d1691690007fc7fb21620f21f5ca1690000b07370e10770770001e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd846757250, 0x6ef1b00001e288474b7500773138d603f8cd34d0b073739c3e71de06986d02f3b10948e03d27801da22a1b90b23f23ef1fc3a823605478d4421a34003a985d7612533b618723340915441472a6bf8f51c84a93bc1714455be32d3840ef2806fc, 0x3a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544148cd84675725043e04e8ee61f72a6bf3b173739c0941b90b207734d3131811b00ef3845be50e17111b473077000280357, 0xe10000b071e0777ea0d61e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee0e17270733997420b20000b03e51e21de8d68e0, 0x3e71de0697801da3ef1fc86d02f3a823605478d4421a34008f50770d682c28c0b071e2277ea3423a985d7612533b63d218722a2334091544143e584675725043e04e8ee7270737420e132d2161615db20f3786fc6c62800ef00070762d378720, 0x72c47208d11b0000b21e288474b7500b071e0772278d603f8cd3423e73f28e01de0697801da3ef1fc86d02f3a823605478d4421a34003a985d7612533b63d218722a23340915441472a1711975c21810000b21e28d603f8cd3f28848e074b750, 0x2270b20ef92172c1b239008d18111b4a85104b70770003e51e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544148cd84675725043e04e8ee61f6bf3b192111b, 0xb20004b76ab1096c43573586f40b00003e51e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544148cd84675725043e04e8ee61f72a6bf1c83b10b071e0770d6, 0x74b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee0b00d67ea82c69a3580316c435e7079210b20b00002708f50d67ea82c72c69a38d03170c70462d, 0x1e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544148cd84675725043e04e8ee61f72a92139012272c50e3130b20004b76a40772708f51e21de8d68e03a8884, 0x3a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee4b70b00b26dd0736c68f582c6a407727043669a7420ef3583786cc1092e23679176ae11b0006e76f237e10900000d0ef0ef0008f637c1096cb3583576f40ef0003e5, 0x22a23340915441484675725043e04e8ee61f72a6dd6c611b27482f8307ea7138f36ab1225130ef3586a70d013610968d2e20d00003783606981220001de1e28d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a3400, 0x20f21f3ef1f88cd33832d3275ca11b0004559227fd6c469c3643586b20ef0001e28d603f8cd3f28848e074b7503e71de0697801da3ef1fc86d02f3a823605478d4421a34008f582c28c4b70b00b26a40772704363e53a985d7612533b63d2187, 0x5e18ec3e444461f85d8c23d23e33b186906e86d2538a03b64091545cd41437372a7420737271ab08d5ca47c0e711b0007fc7fb83074b7500ef11b8e42868d485021620f21f1da3a88d206b42f33832d3275ca0ef0007fc7fb74b75018a850216, 0x74b75078886645011b3d818a75f11b0007fc7fb33074b7508503a811b3278cd8d58dd3dd06b42f11b00074b7508503a820f7fc7fb21683037a0ef69a35d3b431c7d33367888664503e59153ef1f87613e73f28cd0541fc3178418d27576bf75d, 0xdc00039038a6c672770a36c39770c18100003769a35d3b437a3580316cb3903816c672713618173713600036c2806d462d70c3973926f618100036c9306953706cb6c439b3836de69a7278f13b46a22803676ee6d462d70c3973926f6136000, 0x86d2523d342f05302f3fc46c42218c45644f03676c3c03d62a20284559227fd69c0ef22221e72b60938d3625dd81e3450530005b34cc0210ef0007fc7fb83003737a0ef69a35d6a70dc11b1364e61816c436f3696c66cd70a81138d39736473c, 0x371f83f22ec3171fc37a2a20ef1d42fa0ef0004557fd72872b60938d36270c81e92334522b2c50ef00074b7508503a87fc7fb2168d60dc82c03733031c7d33363e537a8e41da2861e18ac89387a43d8d28a78697638e50b406b08277d441400, 0x3177578410372ec1fc8d68cd3e77617fc7fb0dc82c33031c7d33368303e537a72892269c4b70ef8ec3e444485d8c23d23e33b186906e86d2538a03b61c840916815440041492a72b60938d08d1b29213626b18176bb8f44b51c50ef00092269c, 0x38a2b16c670a59338115a6f336f36c1a15762dc6945831801bc74002800037c2ec31705437a6c45d869192a04211b20e35d81e3858118fd11b0008414b78366bf3572099284b835d11b00074b7507888664508500533ef3a81f83f20548d275d, 0x7fb8d60dc82c03733031c7d333683074b75078886645037a8502163a80533ef1f87613e73f28cd0541fc3172ec8418d275775d0ef37c21f3380288ec3e444485d8c23d23e33b186906e86d2538a01d93b61c84094421681548d040041411b390, 0x4091544143e58cd84675725043e04e8ee0d02803576fc4167078300287276980733a26f60530008d674b75078886645003737a7fc7fb0dc82c0280143d88d48de18a3ef7289228ae4336c469c75e75d3e78ce1891ee3576f46c69230280007fc, 0x22a2334091544143e58cd84675725043e04e8ee6dd6e70730d07424060dc0001533686b30d00004b70b00b26a48f51e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a233, 0x1e81cc28013691760262216804200000d26816800000d11b13600023f33368711b0006960d671370d3730d06c30ef0008f51e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d2187, 0x8d603f8cd3f28848e074b7503e71de0697801da3ef1fc86d02f3a823605478d4421a340028c3a985d7612533b63d218722a23340915441472a6bf0772704363130b038f4b804269634d0b28f575725043e1db8d03120ef32d2161695ca6fc8fa, 0x6bf22c09512e47e0530000772704b74366a40b00b205338f6960422800dc6fc0420004b70772701e24160dc70c70502836c0ef0dc0006986c53730ef00000d4390dc0000b005338f0d64b70b20772704366f40dc0420420004b70d66ab3581e2, 0x6e50dc0000776a470b3606cd70c2806fc0532257413640b00001de03f3e73f21e28848d68e074b7500697801da3ef1fc86d02f3178d105478d4421a34003a97b83e17610b53b63d218722a23340915441472a3e516d25043e8cd84604e3e461f, 0x8f582c0771e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e46cd70c28036c39f0536fc8113643cc73907372792138d, 0x428f582c0b00dc62d1e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e439f0536af71637b3766cc36c6dd92138d72c181, 0x6cb0cf0000cf1f604c47f04c0008f51e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e48303cc7046fc9212806dd189000, 0x4421a340028c0772703a97b83e17610b53b63d218722a23340915441472a3e516d25043e84604e3e461f6bf8d01c83b118972773c9213643ca72c6c27248fa73a7301b24e639008d28004c36e2e20cf4a87011971712f90cb1360cb000372393, 0x3f21e28848d68e074b7503e71de0697801da3ef1fc86d02f3178d105478d4421a34003e17610b53b63d28fa4942e29176ae1360001810428f582c0b00dc62d1e28d603f8cd3f28848e074b7503e71de0697801da3ef1fc86d02f3178d105478d, 0x74b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e40cb0730428f582c0b00dc62d0772707423a23786af6cc36939d6f62807dc3527d94623f013631c7d317100003f, 0x74b7500697801da3ef1fc86d02f3178d105478d4421a34003a97b83e17610b53b63d218722a23340915441472a3e516d25043e8cd84604e3e461f0cb1718307ea2747208f33601225134e61380cb0001de1e28d68e003f3e706986d02f3d2884, 0xd61e28d603f8cd34d0778f53f28848e074b7503e71de0697801da3ef1fc86d02f3a823605478d4421a340044515332d73292f28c1690dc0000428f582c0b00cb8118fd0cb0000428f582c0b00dc62d0772701de03f3e73f21e28848d68e0, 0x35c1532258110be22c09512e38c0906ac32067a2fa6c33ad3556f30b00003cb2280901284860900000770cb0d60426a40b09120420000cb0d60770426fc7f78fa2801534456cd73262d39f05371637b37a6cc7153670420000420dc8118fd042, 0x8114459102fa38f67a0cb0000d67371e28d603f8cd34d0423b48e03e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58463a97b818715441404e3e48d06a470b7314b72d6, 0x67a1890006a18fd4368111810007d06fc6fe0dc6d210c2100784821710002170801154850dc0000b01e28d603f8cd34d0d60423b43f28848e074b7503e71de0697801da3ef1fc86d02f3178d105478d4421a34002706a56ac43639f92f3202d7, 0x8463a97b818715441404e3e40d631334d7370b00cb0631282281711811534451896a683032d21635d6f33622ee39d39f7196b10dc3927156f87421ab3784e65d90b000091c4123927421ab0000d63b43171534454066a69108363202d72fa38f, 0x78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e40631282281710cb0000423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd, 0x3e58cd8463a97b818715441404e3e46de6c782c7fb26f7fc7ea6fc7370cb6ac6f435d10c07849a1ab1b00007fb7fc6fe3e50801152321ab0001e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc, 0x25043e4093e58cd8463a97b818715441404e3e47370cb6ac3566cf6ff35d10c0787141ab1d40000b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e409, 0x780507372280631281ee1f300007810c2104821ee0003d41707ea69a2d73623208f10431ea0007fb7fc6fc1b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d, 0x1f30006fc2803b41a19047f71f60d61531f36a66a58f136c0cd1f60006fc2803b41a19041ea1f31f66ac3561f60006fc2803b41a19041f36a536c3651f66ac6cf35d1f60006fc2803b47f749083069a8362d732035d8f10cd7f220c7151f6000, 0x14922e4c905000036c36572e20e0006fc2807f74026a536c36574134522b5c05e01b50236435ac59728a2476182090006fc2803b410c1a10787f786d02f3b11c81f370d6a56ac71434536c3652d73623201ab1f74907f27157170843791a64ac, 0x1b512b0ac5f81d40009047f76fc86d02f3b11fc3174421db42318c4022cc40078886645075d75725016d0548411c82800782101a13b41f64451f33d41707ea0f322769a2d73623200436ca4c704767d20905006320e6b13c45408f46974b15a4, 0x3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e48957fb26f7fc4366fc1d47ea2273420f369a4946cf0a73202d710c07805004351a6d14c735c0475c267d, 0x16d25043e4093e58463a97b818715441404e3e43b105036c07b31c20f6a56b13c44c77d306339d0473f06ee67d4625401f64e64d98f21f60007dc3527d92250be3651f60006a470b35c1f30001b00b00423b41e28d68e003f3e71de06986d02f, 0x15441404e3e41f66cc35c5c21b52026155d305b0df4c751a0470ac67d0ac0001e28d68e088474b75003f3e71de0697801da3ef3f28d105478d1fc86d02f3174421a34003b43d47ea69a3208cd1702d70432270f31ea3d222a7613e10b53b6233, 0x12554038d1f60000423b40b01b03d40f31e28d68e088474b75003f3e71de0697801da3ef3f28d105478d1fc86d02f3174421a34007ea69a3204368cd1702d70436ca1f34382271d43d222a7613e10b53b623316d25043e4093e58463a97b8187, 0x3ef0543173e186d7610b53b602f3d21fc78d4421a340018722a2334091545d33b10f369a3204362d70431ea6ca1f36f24381d431c7d33f04627d93521f64c701859116024407125061549c19320200004706367d6ee7dc7dd7de7df72c7244e6, 0x1da3ef1fc86d02f3178d105478d4421a34003a97b83e17610b53b63d218722a23340915441425043e3e509f1b547d2090000b01b03d474b7507888664501e288403f3e71de06978075d0423b47ea0ac49420f8d68cd1703272273f28d18e01da, 0x18715441404e3e41c83b178886645075d1703d41ea0f34367ea22769a3202d70436ca4381f30ac4946f231c20f3277d35d33f04627d93521f64c70180715911602021b52095c212b1934a90180001de03f3e73f21e28848d68e074b750069780, 0xab1280ca2706ac4362d735667d5f81291b56ca8f15c271335c0ab0001d41b00b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b8, 0x3278371611290002250be22c09512e4860ac0000187371b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e4895, 0x6986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e40ab0ac1296fc1ee4946ff27482f40612b32934522b5d35c420112b0003563556ab12b00020f, 0x78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e412b3206a66ab6ac6a069a12837d8300ac72c70471383734522b0dc35c6fc4905e01ea1ee3686ff12b0004ca7196c638d1ea0000181d41b00423b41e28d68e003f3e71de, 0x1b03563d222a7613e10b53b623316d25043e4093e58cd8463a97b818715441404e3e46fc6ff0a705010c51a1f60000187371d41b00b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc, 0x40023316d25043e4093e58cd8463a97b818715441404e3e412b0636a56ac3200ab1f612922518122c12e5230ab00003f3f21e28848d68e074b7503e71de0697801da3ef1fc86d02f3178d105478d4421a34000423b401873712b0636ac3200ab, 0x1f83f205422a8d37577619183b67888664508d275d8413200db16f0646ac4ea8ee0eb12b00000d3331290000187371d41b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a3, 0x72c16f0000423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e422518122c12e52316f0008c98513ef3ba2218cf884, 0x7801da3f28e03ef1fc86d02f3178d105478d4421a34003a90ab0b00180423b41d40b82727d817d12b1294361b032720f7b83e17610b53b63d218722a2334091544148d08466a56ac2d716f36483773132d2168f191039f5ca6a337e67a1ec2f9, 0x43e4093e58cd8463a97b818715441404e3e478886645075d20f3272727d812923f16f0630ac3643cc8376a62e332d21635d5ca1ec14319a23a0295a75677b119659202900000d14314300000d1d11ec00003f1e28d68cd88474b7503e71de069, 0x2014ea51a0fa0010006ff7f73b400a35635515369f6a00011d03844363d40010000ab0187371d40b81b00b00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d250, 0xb00423b41e28d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e406317f1ee12b4946ff00127482f40635634522b6ab5c4193, 0x8d68e003f3e71de06986d02f3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e40296fc0016ac3566ff0a705010c51a0010000297f76fc0ab0187371d41b0, 0x3d288474b7507801da22a3f23ef3178d17610543e10b53b61fc78d4421a340023316d25043e4093e58cd8463a97b818715441404e3e41c83b10ab0010eb0e96a56ac8f13567137146ca1a63790841f309739f1bf4b40010000181b00423b41e2, 0x543173e186d7610b53b602f3d278d4421a34002334097373a97b81871544140012286ac3566a51c83b18f16ca7137141f31a637908409739f1bf4b40ab00012923f5bb02900000d21a00a0000181b00423b41e28d68e003f3e71de06986d02f, 0x2967d1b03561476a51d43b178886645075d71371408437b1a85640e223e1ce0ac1f36c36d337e0a71406c45a74c429d05b62212b0001c809739f1bf4b40ac0000423b41b00181e28d68e088474b75003f3e71de0697801da22a3f23ef1fc8d1, 0x4cd04b04b0000ab03f3f21e28d68e088474b7503e71de0697801da3ef3170423b422a1fc8d10543e186d7610b53b602f3d278d4421a34002334090187373a97b81871544140012282704366ac3202d78461f08cd00a08e25043e8951d65f81b5, 0x1a34002334090187373a97b81871544140012288cd3b11b08461f00423b42704366ac3202d700a08e25043e8951d65f81b50291d412b21635d0ab67d91037e70b73104b6cd36b36f8114c820c04b0000541fc08437b6c436b81134522b20c67c, 0x2d78461f08cd00a08e25043e8951d65f81b502967d1b012b91037e6971d48300b08d01c86a470b19304b6c43757261af2f956c04b0001e28d68e088474b75003f3e71de0697801da22a3f23ef1fc8d10543173e186d7610b53b602f3d278d442, 0x69739335d1d48303566a50b005d6cc36c6cd6f937605d0000423b41e28d68e088474b75003f3e71de0697801da22a3f23ef1fc8d10543173e186d7610b53b602f3d278d4421a34002334090187373a97b81871544140012282704360ab6ac320, 0x1e28d68e088474b7503e71de0697801da3ef3170423b422a1fc8d10543e186d7610b53b602f3d278d4421a34002334090187373a97b81871544140012282704366ac3202d78461f08cd00a08e25043e8951d65f81b502967d0ab1b012b91037e, 0x7370012281d61f02706a56ac43600a08e3202d73565f81b502967d0ab12b83021635d91037e69739304b18105d6c416f17f20f3271d062223c0010005af5a77b11d00006fc4906ff3657f225617f00090429d20f5af5a77b116f00004b03f3f2, 0x180000d731844d0c82a03e066c2b601800078874b1e203f1de7508d68848668e08463f23e70698d18cd45086d78002f1da75d3d23ef22a1fc05431776178d3e10b54423b61a34003a91872337b825040943e1548954140423b40b01b01d4018, 0x3287370f218534301870b73112d40a3656b13c439239e7421013780180002801dc00101839f3650686af6a37f23df0423974f669937d01800000d1ac0420006ca6c36b13c439239d7421013a23786976cc37e9040184420c816b2e53f868a301, 0x6c349001870d71304b3c439e36b10137b6cb6c437e0180002801dc4453657f270471507971637b71470737d04b0002801dc4900f21856c30011141630186a53657f27150796af71648c73136c3886cc6dc3750180001630011148302801dc490, 0x3f8478418487aa01416544d0b31000d735a3de76406b46d0f63b94701850d279f14c3a51c73cd3ab42d3ea40d16d3cf0b64201fa40001c0be6a51533623c439e1503566ff2ce3e00f56fc6b10f835d6cf83001874239905d0002801dc7376ca, 0x5d0ab05d0001780ab7117074880ab0003e703f8478418487aa01435a3de76406b46d0f63b94701850241653ea40d0b31000d20ab72c2ad2f83396350ab00016d3cf2ce2b339012392366a69772417c1c41344fd0ab0003b400e31846c3e7024, 0x1c3c46a56b10be3e703f31846c8478418487aa01435a3de76406b46d0f63b94701850240b31000d279f14c0d73a51c73cd1033ab42d16544d3ea40d16d3cf0b64201fa4002ce3e00f81531ba12d39e0f515035636b6ff32829a2df17871e19b, 0x7ea0f30341270f56de49416c6cf32829a2df4901141631787f34f90b00006fc0be3b43623e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d47044570d71b6c70f52907ea49474232829a2df3d54887200ab0006fc00e3b4362, 0x1fa40001c06a05d0ab0b03b435d3623c46a56b110307517873739c3992bb12c48b42a6b069839d46770964d0440c80003b435d6fc6a50be3623e703f8478418487aa01435a3de76406b46d0f63b94701850241653ea40d0b31000d279f0d6290, 0x23550f57373432b630166c65667e1b816217256e0c80002ce39c2bb12c5310f500000e31846c3e702403f8478418487aa01416544d0b31000d20d70f63b93de3ea40d2ce3e035a76406b46d47018579f14c3a51c73cd3ab42d16d3cf0b6420, 0xe31846c3e702403f8478418487aa01416544d0b31000d20d70f63b93de3ea40d2ce3e035a76406b46d47018579f14c3a51c73cd3ab42d16d3cf0b64201fa40001c06a05d0ab0b06fc6a50be3b40f97b27b30f80c82cf2df2db6ff3560c22e0, 0x1000d20d716544d0f63b93de3ea40d2ce3e02b630164d12b0006ff6fc3e703f8470248418487aa0140b310035a3de76406b4700d246d0f63b91851653ea40d16d3cf0f979f14c0d73a51c73cd3182cf0c22e00020f535573734330167e0c2000, 0x76406b46d47018579f14c3a51c73cd3ab42d16d3cf0b64201fa40001c06a05d0ab0b03b435d6fc3623c46a56b11030750c83193286ff3560c212b73739c3992bb12c48b64d42a0446b070939d04400031846c3e703f8470248418487aa0140b3]
private def c_0_6 : List Nat := [0x4701850d279f3a51c73cd3b41033623ab42d3ea40d16d3cf0b64201fa4002ce3e06fc05d0ab0b004429a2436ff35629b6f339c2bb12c52904400000e31846c3e702403f8478418487aa01416544d0b31000d20d70f63b93de3ea40d2ce3e035a, 0x2640b023e5392470c20000b03bd06b77d0b000077145106d8730b000003f0240a30ae7b27877b31d81ce24723e5090ab00000d26c05d00000e14c31846c3e702403f8478418487aa01416544d0b31000d701c06a6a535a3de76406b46d0f63b9, 0x50915000003f0240a30ae8ca0c18cc22127d4fc26412d0000240c21d812d0c200003f7fc7fb0ab35a0240a33610ae8d51ce0c852012b12d00000d18a12b00026427d5200c800003f0247fc7fb0ab35a0c185e0a33610ae83e8cc2218e6086778, 0x74378f16576c7910c101443c84179445b79545c7482cd79813a74a3b30c83ef16f0ab00016f8c916f00078b01484145b43333d3f633e40305115286716f0003d83ae0148418c978c78e14d8bf3f643e45728778b79205105100023e2471d81ce, 0x8b78668c978800f12d7b300f0007aa0148414113d824b8c984b78c84784074774974c74d0c87bd23d41b7c07b45dc2467b87c37c426d7c633733b7cb3d97cc7bc7ce45b7cf4038bf12d0003d074e0c800003f0240ae0a30ab12d8d51d81ce150, 0x17c17300000d1a917c00017302454917c25d17300055654305d2da54917c0002f52da5741730003a317317200003f0c17fc7fb31c7d33480248c93ef22100f1f812b8373f17ea6de8ff3272de4fc12d1500000e00c45e712d0007b276275e450, 0x4fc32d1731e918a61a17255617c5574f80aa18a0007fc7fb31c7d334817f1811295565da1721d561b18a0007fc7fb31c7d334817317f1811295471842f569217300000d33518100000d17917f0007fc7fb31c7d33485eb61a1842f5172580173, 0x2425d03f0ae05d0c185e15027d18a8d57878cc08619b1730e032d4fc15000003f0c10c42e94fc19b00003f0240ae25d7fc7fb0ab15005d87d7b218a0e00c417318a00003f0240ae25d7fc7fb0ab15087d7b287c0e61d827d0c131c7d334805d, 0x1271600000248d53ef3617fc7fb31c7d334827516055719c8380454c12da04500082c31c7d313e15718a24a7b16071ac2e60457ff2752066490450007d537c2755ae64d1ef1ac0005b164e1f518a00003f0241d52440aa50b1730007fc7fb0ab, 0x5260ce0006ad0ce0c20008cc8e60ab0000c202425d05d0454bd1985560450003617fc7fb31c7d334802425d03f0ae0ab1507640d10b31658ca0f13ef8d51d87b27b324717304516014708e1ef55754819c0c41e98385095ba7b104500050b5b8, 0x11b1ac78f79013e1965cf1eb11b00015724a6371ac00003f0c01e651518a00000d1731730000b10ed0c21601730000e40a60c65ee1600000c91ef51e1500006ad1241240006ad1131130003cc3615265011964bd19855a0f10008848490c21f5, 0x51e12b00a1d587d7b217318a54611b1720ce00000d11b11b00011b5e911b0007fc7fb31c7d333617d54523f33311b5ea61d2e61b05fe79078f15724023e66864927511b00013e1f51d15cf1b00007fc7fb31c7d333633317d54523f2635fe2e6, 0x1b04bd19824a55a0b00004112470ae53f1b00007fc7fb31c7d334803f0241131245395362e92a60f182c15017200000d20715000000d2a90f100003f0240c185e3cc7fc7fb04588836131c7d334825d0ae05d0ab1410ce0f10b1113124520150, 0xc18d18e624724b15a0861725011b04bd19824a55a0450000453617fc7fb03f0240b01658ca35a79f8d51417b21637b324715a5b50b00003cc7fc7fb04588836102425d03f0ae05d0c185e0ce8d583e7878cc2210867781770b024715a172501, 0x14717251620b1720004ec11a4ed51e14717200000d11c11c00000d11a11a0008407468494ec14317c51518a4ed1cb0aa0c95450ce00036235629b2896fa1be0b000003f0240ae05d7fc25d7fb3610458883cc0b01d883e7878ca8cc221778177, 0x7d33483cc6b135a3de76406b46d0f63b94701850240b31000d214c0d73a51c73cd1033623ab42d16544d3ea40d16d3cf0b64201fa4007b27b323a1570b06c35582631ce17210b0c06de60738f3146970b000079f8371141630ce11a11c4ed17c, 0x1980003b47427263c946773718a00079f8407468491141630ce11a0c60a64ed17c1475161e61cb54417200000d0a60a600000d0c60c60003df38f08b4890c00000447fc7fb3e703f31846c8488478417aa01479f01c0be8371633b400e35d31c, 0x3561ba7426fa3c910e36d7370f50b00002ce3a22cb1393996f310e36d5321ba0007fc7fb03f7aa01479f0be8371633b435d31c7d33483cc6b10753623a51c735a7b27b30246c30c082c10b19c1721ce21355818a2cb1391980c00001cb23a507, 0xc00000c01943cd13b10348b0c00004a94731c71033cd0c000001c0be0443cc6a56b13e703f31846c8478418487aa01435a3de76406b46d0f63b94701850240b31000d279f14c0d73a51c73cd00e3b410342d16544d3ea40d16d3cf0b60b00c0, 0x650260485324642436f601c0003cb0480480003cb0260260003cb0650650003b43626af6970f54e638e73b9103d571a0f50006b13b47266c53d537891035d7193870f50000d66b13b407536274272673b3c94e64f15407dc0c037109271b8f1, 0xf63b947018516544d3ea40d16d3cf79f3a51c73cd0b64201fa40009e2ce3e000e3b436207510301c0be6b16a53c406a0447fc31c3610453cc7fb7d33483f04627d93520b00d603412782c10b19c0c01be3a22cb1393992382910f56a44d8369, 0x8113d104874006500039e39d73b0480003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d47034c2c63106330440003cc40681130d02600031846c8478413e703f8487aa0143de76406b14c0240b31000d73ab42d0d235a46d, 0x62d0a171806a0003e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d47018516d3cf74204406536173c73b39f1332c452b06a0003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d470225, 0xd72ce3e021135a76406b46d4701f18f518579f14c3a51c73cd3568fa02606a36130d81108a0003e703f8470248418487aa0140b31001650f63b93de3ea40d0d235a76406b46d47018516d3cf3621032ce3e02111f11f906a1be8f573c3d108a, 0x82c0d66ce8303621f93e703f8487aa0248478410141650f63b93de3ea40d0b31000d20d72ce3e021135a76406b46d4701f118579f14c3a51c73cd06a36130d81106a0003621f93e703f8487aa0248478410141650f63b93de3ea40d0b31000d2, 0x446f47429271ba6f329b08a0001f93e703f8487aa0248478410141650f63b93de3ea40d0b31000d20d72ce3e021135a76406b46d4701f18f518579f14c3a51c73cd16d3cf36210308a82c0d66ce83006a6fc2806fb1be04474206a0008f508a, 0xb3782966c56cc38e69604d3946a26443091ba0007f27f310300003f3df0420d038f4f073969618f29604d64456b2f50b00003e703f8470248418487aa0140b31000d21650f63b93de3ea40d2ce3e035a76406b46d47018516d3cf82c6fb0d6, 0x73c7393d11be0008478413e703f8487aa0143de0240b31000d735a76406b46d0f63b94701850d279f14c3a51c73cd3ab1fa40008a07a10f36e1653ea40d2ce3e016d3cf0f80447423a22cb1396af69766353249518329b0b072416c2731036c6, 0x7372b712a39c52912a0003e703f8478418487aa01435a3de76406b46d0f63b94701850241653ea40d0b31000d279f3df0420d044573c1141633d14f67f21d00003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4707240d0, 0x3cb0660660001f93e703f8487aa0248478410141650f63b93de3ea40d21135a76406b46d4701f16ae6a74133ca7413d11d40002ce3901232b35301d10002ce72c3392ad2f82053b43562e369f4b73551022913496c56ac6a635c37d368709, 0x79f14c3a51c73cd3ab42d3ea40d16d3cf0b64201fa4008f51f12ce3e02111f96fc28008a07a10f36e7f749000e06a09e0f97b27b31ba6dd2731be1d012a4261d13902b310623b6971d43113a06820664e324a1965b76551d509e00000d1eb1d5, 0x241650f63b93ea40d0b31000d22ce3e02111f928008a36e18516d3cf6dd2731d012a3901d46db6c43723a035e6b01ea38d3ca73c12a00001c8fa31846c8478413e703f8487aa0143de02416544d0b31000d735a76406b46d0f63b94701850d2, 0x1396db53249529b1ba38f0b069618304d63309e0003e703f8478418487aa01435a3de76406b46d4701f10241650f63b93ea40d2111f90447427242738f66c63786c56cc3811ba0004b78f53e703f8478418487aa01435a3de76406b46d4701f1, 0xe31846c3e702403f8478418487aa01416544d3de76406b14c0b31000d73ab42d0d235a46d0f63b94701853ea40d16d3cf79f3a51c73cd0b64201fa40001c06a1f92ce3e02111f18f56fc7f78fa49028008a36e10f07a09e12a0447423a22cb, 0x886f49277373432b63016310880000d62113e703f35a8413de76406b46d4701f18f50240b31000d710b05244543f27b2256b330d53229613053d0880008417640b03e605208885d0d90f946305200076484379f3df11404216319c4ec0b0000, 0x3cb0390390006f64f335818366312a0007428f58478413e703f8487aa0140d60886f86f610b05227b0880000d61f93e703f8487aa0248478410141650f63b93de3ea40d0b31000d20d73e021135a76406b46d4701f118579f14c3a51c73cd280, 0xf63b93ea40d0d22ce3e021135a46d4701f118516d3cf79f3a51c77b27b30f80447423a22cb13908882c72410b19c2730e11631721e91ce2131985431e650712a2800396c649f48362d3780820a15582962db29b3316446c504d38e69604d000, 0x35e3727196c33881830003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4703d138d22574136112a0006976db3580880008f50b82727d88478413e703f8487aa0143de76406b14c0240b31000d73ab4201fa40006a1f9165, 0x40d21135a76406b46d4701f18f582c72727372c39008812a73c0653530650008f582c7273e703f8487aa0248478410141650f63b93de3ea40d21135a76406b46d4701f91f127372c3900883a073c3610653ad3581836c40650003a03636b0698, 0x40d21135a76406b46d4701f18f573c43f3d112a7416dd28036c70010b05212a0003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4706966ae6a738973c7413d11be0001f93e703f8487aa0248478410141650f63b93de3ea, 0x1eb0001f93e703f8478418487aa01435a3de76406b46d4701f10240b31000d20f63b91851653ea40d16d3cf0f92ce1d467e1d400028044239c2bb63165d1d13571d40003053016ef1d10001f93e703f8487aa0248478410141650f63b93de3ea, 0x46d0f63b94701851653ea40d16d3cf08a10f0520d043f0520004b70d63e703f8487aa0248478410141650f63b93de3ea40d0b31000d20d72ce3e021135a76406b46d47014c79f0f831841628070c1d11d43436f11eb0d01d10007376ef6ee39a, 0xd20d71650f63b93de3ea40d2ce3e006506a1f921135a76406b46d4701f18f518579f14c3a51c73cd16d3cf1be12a36130d2256b38113d13895121d10526dd6c33906db6c43720520003e703f8470248418487aa0140b31000d235a3de76406b, 0x10652b01a00069856d67b1950616af47a03b01a57e53737501a0003cb01a01a0003cb03b03b0000242f518464160d24412a0002ce36130d6b38113891304b769608a6983a041e08a0003a46b32bf08a0003e703f8470248418487aa0140b3100, 0x76406b14c0b31000d73ab42d0d235a46d0f63b94701853ea40d16d3cf79f3a51c73cd0b64201fa40001c06a8f50b81f92ce3e02111f10f97b27b309e2727d804d0650d63df04205208a73c43f3d11141630a122574104539f1332c412a01a4b7, 0x14c3a51c73cd16d3cf82c41c4063da7ea27b03b0263cc25a6b33ad3a420020426a27c2fc32132c27370762d4167206e76dd3881220260008f54067f78fa3ca10f07a6ae09a3a149503b00000e31846c3e702403f8478418487aa01416544d3de, 0x6b42d10044d3ea47046d0d70d240d1853ab3a516d1c73cf3cd0b64201fa40001c8f506a01a8300263c244501a0008f58308478413e703f8487aa0141341f90241650f63b93de3ea40d0b31000d20d72ce3e021135a76406b46d4701f118579f, 0x7396f83d12807329277373013432b663101c0003e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f973c6fb3d128074170036c01c0003e703f02400e14c31846c8478488410f67aa3b901476479f35a0b31653de, 0x1d004d0003e703f8487aa0248478410141650f63b93de3ea40d35a76406b46d4700447427393d17323997373013432b663103b0000b010b0260003e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f901c044742, 0x9d3a513b3cd79f16302601c1bd38909639e8114b735f3a44b40826c33677006fa6f328092701c0000d63e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f98f544515383001c0266fc8fa49028003b6dd273356, 0x610003a31b30610008407468490ce8884f00c20b112405251551600a0520001e605205200013e1cb54605200004d3e703f8478418487aa01435a3de76406b46d4700241650f63b93ea40d1f91f12112253d17408f54087f70d61850b31000d2, 0x3cf1653ea40d45d2111f17b27b379f1f98f50d63df04204d6a12257f73d174001c43f6ce38936839e10b19c6da8110524b71051414ec1134f08bb1c352e01c00079f8407463df0420520a31134f08888bb1490611985565571680520006ad061, 0x3cf13b3cd14f4008c842045d2111f11f98f525a6a12252003d120474026a27c2fc32132c27370762d4187203a41a82ef37b8fd30a1bc58304d0003e703f8478418487aa01435a3de76406b46d0f63b94701850240b31000d209d3a513b3cd02f, 0x3e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f971b73c62d0447207423780520008478413e703f8487aa0143de76406b79f09d0f80241650f63b93ea40d4422ce40c0b31000d235a46d47018516b3a502f, 0x8478410141650f63b93de3ea40d21135a76406b46d4701f12253cc4456fc49082c2807f270400b2730446dd06a0008f582c3e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f94060523d1739249044490065052, 0x3b93de3ea40d21135a76406b47046d1f11f927372c70439062d6db6c471937208a0008f582c3e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f906a7f270400b27304472706a0008f58301f93e703f8487aa024, 0x3cd45d2111f11f904d0523643ca8fa49035636e07a19f6ae06a3d108a09e1c009a3a14b104d0003e703f8487aa0248478410141650f63b93de3ea40d21135a76406b47046d1f11f97270e104474209e0003e703f8487aa0248478410141650f6, 0x40d21135a76406b47046d1f179f1f98f50b836e1118fa27236119c7d803b0341274ed03b0003621945720520008f53e703f8487aa0248478410141650f63b93de3ea40d79f76409d0f844216b2ce01c82c35a06b46d4701850b31000d23a513b, 0x8fa49419f6a206a3942e16cc08a0003e703f8470248418487aa0140b31000d235a3de76406b46d0f63b947018509d1653ea40d79f0f844216b3a502f3cf2ce45d0447423151c53a257b06a0003e703f8487aa0248478410141650f63b93de3ea, 0x2806c662d3787dc3527d908a31c2727d37d83f046208a0003e702403f8478418487aa0141650f63b93de3ea40d79f76409d0f84422ce45d35a06b47046d1f12111f90447423a26f628040c0b31000d218516b3a502f3cf13b3cd14f4008c8420, 0x3e702403f8478418487aa0141650f63b93de3ea40d79f76409d0f84422ce45d16b3a57406ae03b08a08a0003e702403f8478418487aa0141650f63b93de3ea40d79f76409d0f84422ce45d35a06b47046d1f12111f90447423a28f50b86f6, 0x45d0447423a26f600e0880b31000d235a06b46d47018516b3a502f3cf1c544d31540c13b3cd14f4006af5722be38718f6e706a07a2db4b165702b02b0000888f51148fa6e710b38747609e08237e6ca08200070a6af35f09e00019f19c8fa09a, 0x44d8f504d83001c72745d1f121104474231502f3cf1c53a205282c08809a16340c14f4008c84206f606a2800396c63780823682e17396c51ba38e02b69602b0003e702403f8478418487aa0141650f63b93de3ea40d01a79f76409d0f84422ce, 0x1850b31000d23a513b3cd02f3cf45d2111f11f97270447423151c53a205208a02b35803b5723bc19702b00000e01a1f93e703f8488478417aa01479f0241650f63b93de3ea40d76409d0f844216b35a06b46d4701850b31000d23a513b3cd2ce, 0x442fd1b239006573c0310886fc7f78fa49042567a4043533ca35636e1970e76b06a24f60cf62d1ea02b0008f500e01a3e702403f8478418487aa0141650f63b93de3ea40d79f76409d0f84422ce44d04d83016311416b01c82c35a06b46d470, 0x83002b3d122548c73974104472727338d72c01c0008f500e01a3e702403f8478418487aa0141650f63b93de3ea40d79f76409d0f84422ce44d04d83016311416b01c82c0b31000d235a06b46d4701853a502f3cf45d2111f11f902b27372472c, 0x72c3862ad2f833922502b7413646fc6ff29a2df63532803b00030e39f1bf57102b0008f501a3e703f02400e8478481f98410f67aa3b901476479f35a0b31653de06b1003ea09d47046d0d240d0f81851f144216b2ce45d44d21101c04d114163, 0x3623bc2e36de1853f80447416b06a43646fc6ff2cf32829a04d72c2fd1b23900880654677040440006fc2cf7f22d149057457d1a13756d10650002ad2f833963504d00036230e39f38d1bf6af7263a041036c0917165832d10440001853f8425, 0x8c842045d1946b169903b2d63bc07506572c2ad2f806a6fc2cf04d06500032829a04d04d0007fc3617fb16315a7186512d106a0003622d63bc2fd1b239038d0884a87416b06a43a03963646da6a36fc01d37f0792cf29a7092d215c648065000, 0x3bc4690440654944107fc3617fb74116339f38d3c19316ca04400000e01a3e703f0bd7aa0a876402416535a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c3b43622ce44d40c0b31000f23ce02f3cf13b3cd14f400, 0x36c5836af6986c537506500001a3e703f0bd7aa0a876402416535a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c6996b12ce40c0b31000f23ce02f3cf13b3cd14f4008c842000e3b419436244d45d6de2e303b2d6, 0x20038b2044a826a08b27c2fc32182470170335c0260007fc7fb6b13b43e703f44525402635d46002600022574115306a0007fc7fb6996b13b43623e703f0a835a7b27b341b7b41853f82d63bc4451532541630260a17416fb2d130e39f38d1bf, 0x3563960180180006de6fc5406996fb36574138d36c6dc6e13966ec6f337c0790006fc6b13b436591c4940650000426996b13b40753623e703f0a835a7b27b341b7b476406b4701853f809d7fc31c7fb7d334806542502b06a38602625a8113bc, 0x35a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c6996b12ce40c0b31000f23ce02f3cf13b3cd14f4008c842000e3b419436244d45d0440d60266fc7f744515335d06574172f39f38d02b6af6a32d64b607969849d, 0x6b06a44810443966ce70d3756a336b6cb04400000d43a0440003623493e703f35a7b27b341b7b43c24451533cc83035d6fc6fe49d71f32e2ea2a346b6f402672f3462bd30846602b0003013432b663902600001a3e703f0bd7aa0a8764024165, 0x42000e3f801c3b419436244d45d6b169901834902b0442253cc03b82c6ce35d4816cf2d63554256e80180001853f80442253cc6fc36234935603b6ff2d62cf32829a48104d70472c48838d9346a403b00036234938672c39038d4256972d63bc, 0x37132e2ea2a36fc7f73f046b4626f46e97d90263527377dd3993847de7233ac0440000a87643e703f0bd7aa02416535a7b27b341b7b40fe3de84106b01a09d0f80f63b93ea40d4422ce40c0b31004700f218516b3ce02f3cf13b3cd14f4008c8, 0x6fc3b408a32829a2df04d4f67f248891d3651013993c404808a0006ff9276dc69835508a0006fc6fe26f32b71f7d437132e2ea2a33f046b4626f47d90263527377dd3997de7233ac02600009d38f08b4a808200082c7fb6fe26f32b71f7fc7d4, 0x8fe3151c52e119e57b08a0003e703f0a835a7b27b341b7b41853f80441530423df6ce3b43ce13b3cd02f3cf6fc02611416383008a7316f373709a6f46ff4b639236d2e119e7423151c557b02600032829a2df36c1786a509a0006ce026830490, 0x1853f81a12e536f0a174273b34c2c631009a0da6f109a00036c09a3c96f809a0003151c53a257b0a10007006fa44b3a23996af6a539f09e0001853f83b46ce35d0447316f373708a36c09a3c96f808a0003b43626f44a637d2ee392722369742, 0x3cf0263904256974a82d63a208b6b06c338d0376a55403763846cb6f336d0260003e703f0a835a7b27b341b7b41853f83b46ce35d0441533ce13b3cd19436202f3cf0267fc31c3cc7fb7d334808a09e09a6f492739c3061b969856f2d6026000, 0xa109a0003b43556986b04e609a36737670908a39a08a0006ce4e603737608a54039792f09a0006a36cb36908a0003e703f0a835a7b27b341b7b476406b47018509d0f844216b3f80241652ce45d3b46ce35d0440420753ce13b3cd19436202f, 0x35a7b27b341b7b406b4701853ce13b3cd1940753f80241652ce45d0440420826c302f3cf15302670509a6f30b03996fa8300ce0260000ce3981a80ce0007d06d16f337b2ef39c3061b95810ce0003b43622706a509e02b0b000036d2e119e08a, 0x260d63496de0260003b40753e703f0a835a7b27b341b7b476406b47018509d0f844216b3ce13b3cd1943620241652ce45d3f86ce35d0440420826c30262253c23bc3557006f36fa91d3990260003b46ce35d0a876409d0f844216b3623e703f, 0x7b46a304472674234c2c63103926ee0da49410b08238412570f7203790820000d63d47fc7fb31c7d33f046219c0343b436234909d0a84381f33617d939f3520c00820003566ca3623a23991f34e639d8f204400009d39b0924a90420003b4362, 0x36234974234c3103561940750d63d40340420926f22c60da6fc10b7266a56ca4381f33612154e609a0003b43566ca0d636208239c3971f36cc6af4e635c0446980920003b43566ca8f10a83e703f0d63d412736234935a76406b4707b27b341b, 0x9a38169713853329e6e41dd2ad2f833963b09a0003e703f0a800e01a0bd7aa76402416535a7b27b341b7b40fe8413de0f63b93ea40d0b310006b4700f209d0f84422ce44d18516b3f801c40c3ce02f3cf13b3cd14f4008c842001802645d3b4, 0x76402416535a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c3b400e0b31000f22ce44d40c3ce02f3cf13b3cd14f4008c842001802635645d3621940750d63d40340420926f28f134972674234c2c63100da6fc10b, 0x6b4701853ea40d09d0f844216b3f801c00e0b31000f22ce45d01844d40c3ce02f3cf13b3cd14f4008c84200263b43621940750d63d40340420926a58f109a3151c53a20520886af2d638b39f7076a437838170609a00001a3e703f0bd7aa0a8, 0x2f3cf13b3cd14f4008c84200180263563621940750d63d40340426ca8f145d0926f26a509a6a336a39f1312c26cb2a437970653811870738b4256972d63a26b009200001a3e703f0bd7aa0a876402416535a7b27b341b7b40fe0f63b93de841, 0x3623497422c635602f35a7b27b341b7b476406b4700f26a30826a56f236c1312c253e08200001a3e703f0bd7aa0a876402416535a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c3b400e0b31000f22ce44d40c3ce, 0x884e63906b012535c7200820003b43623497423103e702403f0a81652ce45d2c635a7b27b341b7b476406b47034c0d67263566ca8f11380823975406f236c36f0da1f373b6fc3813616c46e48113764240820003e702403f0a81652ce45d3b4, 0xf63b93de84106b4701853ea40d09d0f844216b3f801c3b400e0b31000f22ce44d40c3ce02f3cf13b3cd14f4008c84200180263560751943620d63d40340420920823a26af0446f21a12e536f0a10340003b43566ca8f13623490d6726742082, 0x37e6a80826ff6d67fc10b19c3617fb1721141631e91ce0923697313021b75484ed0aa0420003a20a12cf6f66d33710920001a12e536f0a108200070d83736b6fc6ff2df1a10a104200001a3e703f0bd7aa0a876402416535a7b27b341b7b40fe, 0xe01a3e703f0bd7aa0a876402416535a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c3b43622ce44d40c0b31000f23ce02f3cf13b3cd14f4008c84200183a23151c50522d63bc6af02608803435604235d9108f1, 0x3b436245d3151c53a20520882d63bc04208209244534e8373906fc70732829a2df3784887200420003623a26af08835d91038738e6c537810171936139f2c236a7413463083654646f60920003a20883566ff83735d9106d638e3786c5082000, 0x37b1786a536504b71635c39f6b008200000d8cb05200003400e01a3e703f0bd7aa0a876402416535a7b27b341b7b40fe8413de0f63b93ea40d0b310006b4700f209d0f84422ce44d18516b3f801c40c3ce02f3cf13b3cd14f4008c8420018026, 0x7519436245d7fc4597fb83072674238e1af2f92c63104a865501d01d00070d04d8372250be8111dc3463082bd36b4647426f66f53a104d00070d6fc73532829a2df05208270771404d17872c73793404d0006fc2df7f73b44886fe720711490, 0x4d35d01d6fc6cf83074234c2c63100da04d00000e01a3e703f0bd7aa0a876402416535a7b27b341b7b40fe8413de0f63b93ea40d0b310006b4700f209d0f84422ce44d18516b3f801c40c3ce02f3cf13b3cd14f4008c84200180263b4910042, 0x6976c43a237672670737705200004203401a3e703f0bd7aa0a876402416535a7b27b341b7b40fe0f63b93de84106b4701853ea40d09d0f844216b3f801c3b400e0b31000f22ce44d40c3ce02f3cf13b3cd14f4008c842001802635636245d, 0xf216b2ce3ce3f845d44d40c02f13b01c3cf3cd3b414f3621944008c842001802635603404204d6ff7fc01d7fb70d8372250be8118fd3463082bd36b13246474213402b03b53e0526e72c938e08801800070736205270634e37b6986cb839052, 0x3f3d23e71c83fd01a0003ef0624113d20ee40116a8ed3e301a0000bd3e702403f01a7aa0183ef0620ea8b53d83518910180003e703f0bd7aa01a02400e0a876435a0b31657b27b341b7b40fe8410f63de10009d06b3b93ea0f847040d442185, 0x6e73900886c418301c0002256ce70d3ad3b40be36281136b01c69938638b8246c472037937b6d601c0002250be1bb27e0953b401c7428f42811c14a701c00036281139f70d6ce36b2253ad82e01056932c1c43860886e705238e01c00001a1e2, 0x81143809527e0480944e702b00039b2b80260007fc7fb82c31c7d33483ec2ba73c6dd3612fe25a32c2003212042fc26a27c01d0007fc7fb31c7d33486ce70d8373ad25a22520020426a27c2fc32101c27b15974039e8114b73623a46986a7388, 0x3b47076dd4182ba6986b07426a782f2c83a166e01d00084187b7fc31c7fb7d334801c0d62787ea82c72674201d3b43622923203560266ca6f202b36473b4e60346b171b3c954037137670f01c0004e639f38d6a36993970340003b48412250be, 0x15922501c6987264b710615306a66939f13348d01c0006bf39008d12338d0316b048910601c00084101c7f76ff44500935629c32936e3b48f549001d2fe02b7041597f20090003563b436e2fe70472c62d39071b0883686a26ae7190cf02b000, 0x84187b1e076c45b45c0692883a544401378b45f3fe44276942c42085401a0bb7b80f94350093b68f56bf1922598307422ba6fb6dd01c41373c01d72639008d1230310884891c21065541960b14fe52214301c0001533447f701d0008f58306bf, 0x37b1194970420002b038f65903b0006b10be3b435d36201d6e982c6de26f71f3cc7ea6ff08a0a96e801d0000be3b42923623568f16ff7fc31c3cc7fb7d318a34802601d00000e3ef0183fd0bd05f8407467aa0620143d80ea87d7b20f03a885f, 0x6fe71f03406a0951bb27e0480340001a40802654a40480006f46c33b47426fa6fb39208a3557377056983840420003b435d2923620be6b16a53c401d0d634d03b9106c30420486fa71908a01d0008303cc6fe71f6ff08008a6f339809412c39c, 0x7ea7fc7d46f46fc7f76ff3f04627d93527dd7de46f3ac35572c0a904d00035d9106c36e982c6de7fb6fe26f32b7ea7fc7d46f46fc7f73f04627d93527dd7de46f3ac35572c0a90420003b435d2923620d634d34b03b9106f404282e82f83062c, 0x85f44276942c0bb43578b45f8548d93b614e88d4203fe45c3fd00e00901c3b436229232035d01d03404204d3566ff6d67fc31c7fb7d38303483f074272646212138e2af5271023bc6b07d938d3521076d37dc01c0006e982c6de7fb6fe26f32b, 0x46712138e2af5271026b06a903702618a36c09739f1336cc37b0841194980420007fb6fe71f7fc0802651a46fc07819d26049f0340000bd3ef05f7aa0620148410183d80f076c45b4447b884074687d7b20ea87b1e00692880133a501a0f93a8, 0x9a0008f582c25a6a181937c6f436f3593a43bc36c70c62d35e6d40920003b436229232035d0348300820d634d03b9106c36fa3556986b003736c08a6b108200004282c0820003b435d3560428307fb6cf7fc0420003b48f191035d292362726, 0x27e36a0b06992811c156909d00038638b6e40b000072674236c4e638d6992811c11dd55f1a00a10006fc0be3c98376ee02609d0002802d509a0000828f528009a2d582c0820008f58307422ba2806fc0d63446fa6f13592ae6b009236c15373c, 0x4063493cc34527d49061662f1b50a13c430c5f01f558e2c802e4e102e00036539f7f272070811e04b0a10006c76fc27232725f7d809d82e82f3cc6252250be81136f36c1bb27e0b05696991c11c46f609d0006fc74209d0a173b3612258111bb, 0x7260c01256b139008d38d1236b035c39811236f49209d0008416c709a3b40bb8544420b809d1dc07819d26002e7427260c06b169936539038d1236b073b1023615274902af7f26c372035c02e0008f42811c14a20c00008410781dc87b82e82f, 0x8496c709a3b436229232035602e7fb0347fc6fc7f719d26009d82e82f34970d34527d62f0c03c436b9303797067133989340ce02e00036c4e66b13760ce00036c39f6dc55f6af38d1c46990c00007fb7fc6fc26019d0780346fe6c709a3b4742, 0x29232081103b36a38c6c36da6c408837209a00000e0183fd3ef05f0620bd7aa3d80ea84074687d7b20148410f03a885f06987b1e076c45b45c2880133a501a44478b45f3fe44276942c4203b614e88d0f98d98547b80bb43501c0823fc1fd414, 0x45b4447b884074687d7b20ea87b1e00692880133a501a0f93a885f44276942c0bb43578b45f8548d93b614e88d4203fe45c3fd00e01c08202e0d634d44543f6ce2250103ad09a28027b1591eb7402ae39e71481141601c0003ad0d63b48360be, 0x2ba35973c3bc3610ce00044543f74081139e0c00008f50b82806fc2727d82591924b741635770c2ae6ef1b839c73755227809d00028002e6fc8f515922506a44536c3447000820008f582c2d502e0000bd3ef05f7aa0620148410183d80f076c]
private def c_0_7 : List Nat := [0x34435d7006c307b11236f36c35506a6a43bc15309d6990b06a36af93208200009b1393a249509d0000d66fc7fc7fb0be6b16a50c03cc3993447376f83c90820000ea8f528002e08209d0ce0c083002e00028002e6fc8f50ea09d0c03446f8700, 0x46974104400036c39f6226a36af39609a0003b43623a20886af0446a538b39f70771a3780440002258110be0951bb27e36a0b06997073780487200480003b43202923620d634d03b08244543f6ce01009a0820003b43620820d66fc7fc7fb830, 0x8f19108303626b169904809a36122581136b0b004800074173138646772c09a00036c39f38d6a36af6e509137e2711ad6c455b1a00480003b46fc7fc7fb82c35625f32731c7d33482923620483648373422780266ca0446b169909c35c09a3cc, 0x17b15f1ae65904800005f0620ea3a53fe0bb02e3b43202923628546fc7fc31c7fb7d334808282c32725f35604483026432d9108f10260481393a20881ae0ce4fe1821c16636f52c70440000c00a661a0ce00000d0e40c00003b46fc7fc7fb82c, 0x4bd18063a2f55eb0c034d4fe0e40000b80248308353f17ea82c3c60da0003fe3f73f81c60d20008483e73a741941f44046177645b77545877406b3fe3fa3f73bd8e914f0cf0004fe8881495565221ec0820000c60c00a61215eb62803c03c000, 0x31960f2386581744a202a10b0003cb02a02a00014023b60f66431a1050000456fc02405d54a2f563a1810ee55a14060f54d0f81000006bd16e0f80001740e761a54d1400ee0006bd18d0e700002403f83e7782478cc22127d7870c10ae05d501, 0x6385ee10f11100000d24010f00003f0248d583e77815a78717788875c76e76f77076b0c185e8cc2210862368703a78eb8470d277324b8f00cf8ea24727d0454906fc05d2498302642e96b27390e40b10c20ed10017f18815082c10561a05b, 0x88810b25e1115011b04bd19924a55a10b00002403f0c185e8d58cc22108683e77824b8ea0456fc10b25e15a7871778882368703a78eb8470d28f075c76e76f77076b0cf24727d0ae05d0b10c21130ed5392642e910017f11161a2f532363a111, 0x77824b24727d0ae1b08bb7b11115390c40a30e00e40e400003f0248d583e7788cc22124b27d7870c185e0860da1b07b18bb2642e932d0e41110000248d57878cc22103f0c185e0860da2368703a78eb8470d283e77824b8ea27d0456fc0ae05d, 0x4a202a0ee0003cb05905900011461d31960f65823811400014023b60f66831a11400000d2f71000000242470456fc05d54a1002f57b163d1810ee55614060f54d0f80ee00070d4fc3f14bd4f71110000248d57878cc22103f0c185e0860da83e, 0x8bb1275471002f582c63d18112a1cd25e14023b73960f14a31a5920e400055661d17412a00017f18810511410082c12700000d10510500015d17963b1050006b20242470456fc05d0ee17f1885ee1002f582c1147b110563a61d174323059739, 0x16402a72c4a572910b0001563fc3178d842c4034340ee00003f0240c185e0456fc0ae05d8d541983e78775c3a78cc22177876e27d08624724b76f2368eb8708ea7708f084776b0cf0d27730da6b210b0e40b10c21130ed1731112642e932d0ee, 0x27073220d13000027e39f2497f20317166af37a37603712a00082c4066b272773c27e7412497f238d39f26432d62872671637535f6af12700045b0bb8543ed3184447b80f943510b8f413972674216454a4a504010b00072773c27e74173938d, 0xbb45b3ed3184440f97b84358543fe03f0ed0c20b104549085e6fc05d10b17f4bd5ee2f512713905b74258a16405b00003f0c20ed0240b15ee82c4066b28f413972673b7420402fb12a13025e61d4de05b05b0000242497f226432d2e9708392, 0x28c3b429265f2487412497f22bf35d71513000002424b76c03f1730ed1130c20b16fc5ee1d510082c10b61d31a32960f6ff2391b50df63358e2d014921354651513f12a0006fc1cc25e26023b2496ff32d3295925ca21310b00002427d82c406, 0x6b28644037998d97b842c0bb3ed43512a18134d82c1301315ea63723b12a00002427d6b231742024b76c03f0c20b105d2e42d01313203b42595f15fc2f513763d7262481322fb6c41310007f27417182bf37a7151320005e663323913100031a, 0x23b5924941493b454d19213100003f0ed0c20240b15ee61d1d510b10b0006fc31a32928c1306ff3b432526017636229273c55a6631c413000084102487b3b614e3aa1c689114c24b76c45b45c27d03f0ed0c20b10454906fc05d3170da4208d8, 0x92e13000071e8f72ae3b48363202926636a80793970790004066b210b10b00003f0ed0240b16fc13010b34d1311343b432049436229207819d66355a4a01c406072710b0006bf2598fa19236e29c54d49b66e1c40607271340006fc1cc260140, 0x5d12a0983fc15231831640342c4207b80f90bb8d943510b82c34d5ee1d52f543f8306b20790790000d543f34d0c178b8d91fd0ed0148413d86fc07912452414708e4ff5961802b063d92b1302481322fb7417f27165de39f13973c07900000d, 0x49005d82c40605b12a07909817f4bd5ee1272f513958a7421c105b0000e402403f0c185e0ab3d824b78f79143c79479574879813a74a3b301484187b3b60e61e089114c2883a51c63fe8ed78b0d889d76c45b45c27d0ed0c20b11d80454900ae, 0x19d55a5568880d50008f413962c7420401644a504000003f0240c185e0e40ab0e60148413d88ed78b87b1e089114c2883a589d0d824b76c45b3b61c678f79143c79479574879813a74a3b30ee0bb3ed3184440f97b84353fe27d0ed0c20b1045, 0x2403f0c185e0ab3d824b78f79143c79479574879813a74a3b301484187b3b60e68ed78b1e089114c2883a514e3aa1c63fe0d889d76c45b45c0ed0c20b182c34d43f5ee8302641000983fc1523183164038da42c7b80f90bb4350406fb260, 0xd889d76c45b45c0ed0c20b14900ae34d43f5ee1002f50983fc1523183164038da42c4207b80f90bb8d943504073c27e7417f273939f71616402a35f13258a10b52b1806610db0dd3b402a00001623815549e10b0003cb0160160006bd016016, 0x23004073c27e7417f273939f16471659637a15e15f70102a0001391c174204000002427d05d0456fc0e40790d54066b203f0c185e0ab3d824b78f79143c79479574879813a74a3b301484187b3b60e68ed78b1e089114c2883a514e3aa1c63fe, 0x3f0ed0c20240b10e40148410c185e0ab3d804549005d27d0e624b8ed87b78f76c78b3b61e079145b89143c45c14c7942887953a574889d0d81c67983fe13a74a3b30ee0bb3ed3184447b80f943505b34d43f02a5ee8304bd1431002f509858a, 0x4208d901c04426019d0781dc3202923623fc1fd41485414e88d84935d91003483026432d4dd07204803c0820c20b10ed02a1391376056b16994e107d02c64604018106061662b5f04771b50971331f20bc47e02a0006582af72c628271040000, 0x781dc6b169936503c7292714a004000072c70438d7f274149036103c0003ef0183fd05f0620bd8407467aa0148410692883a53d80f076c45b44487d7b20ea87b1e00133a885f78b45f3fe44276942c01a0bb7b80f943502e3b400e3563b645c, 0x6da3a037308839839011236f69909d05b0003b43561dc3202923620400456c36da2c73a03736630884e672071a21939034527d70762b2650400003569106c36da3c10450003b43202923620480403a20886af38e38734e8f23d4026040000260, 0x45f4208d901c0442603fe19d07802e3b43202923623fc1fd41485414e88d15202a0407fb6fe0347fc05b04806070672c37911793090455b1ec2710a624159b51d07202a0006bd20307200038e1212af5270fd4f715b1a55340600003b4356045, 0x1a0bb7b80f943502e00e3b645c4208d901c0441dc3b432029236202a34d44503b91002a0000bd3ef05f7aa0620148410183d80f076c45b4447b884074687d7b20ea87b1e00692880133a501a0f93a885f44276942c0bb43500e3fd3b645c78b, 0x61a0df0400791b169970513937809d4f436d88855904000069713092d6a89320790000625568884f455a0b10400003ef0183fd05f0620bd8407467aa0148410692883a53d80f076c45b44487d7b20ea87b1e00133a885f78b45f3fe44276942c, 0x692880133a501a0f93a885f44276942c0bb43578b8d942045f3fe45c3b63fd00e02e3b432004402a04082c6c703435d02a0007b80f90bb4352603fe19d07805f0623a502e1dc3b42923628540ea0d634d34b44515303b35d0346c383026432d, 0x3784fe8881495615221ec0440003a23a04100400007fb8f57fc3b46ff3560340006e982c6de8f526f7ea3b46f436204d6b13a239969773739037d72c02e00001c0bd3ef05f7aa0620148410183d80f076c45b4447b884074687d7b20ea87b1e0, 0xf076c45b4447b887b1e00692880133a501a0f93a885f44276942c0bb43542078b45f3fe45c3b63fd36229232035d3569108f14946d604832727225f0ce7d802604008838e72c0446dd0792fe07900039037e72c6a390f38b3610be079000139, 0x49e3943816762764d223f02366c0980003781398407460627aa0980440c00a66280440008407467aa14317f5d96282130a65220980003902fe72c07d0003ef05f0bd8407467aa87d7b20620ea00e02a01c02e03432d2648300b80148410183d8, 0x3fc1fd3b614e88d4203fe45c3fd83026432d0793b428c0980883a23a06dd6ae4136f92fe36815972c74138d0790003b42593fe1927aa0620148416bf0bb8543d884074607d6dd6c609b1392d437804438e6e769629c36e2c753266e10e1826cc, 0x3737d80266ca02b0006dd02e3900883a06f935602b3b46ae6a715936874102b00000e02a01c02e0340bd3ef05f7aa0620148410183d80f076c45b4447b884074687d7b20ea87b1e00692880133a501a0f93a885f44276942c0bb43578b8d945f, 0x43542078b45f3fe45c3fd00e02e07902b3a208802639038e0e16e73b435602600002e02b3a208803470634e3783d47ea6c607d3b43622923200456af02624502600002e0340b86dd02b70672c2fe3b46b13622923203563866ff6f9225272837, 0x42044284108838f3902fb6e735629c32936e3b46966bf1922592c75f24cf66e5320211826354750bc02b00002a01c0bd3ef05f7aa0620148410183d80f076c45b4447b884074687d7b20ea87b1e00692880133a501a0f93a885f44276942c0bb, 0x1fd4143b614e88d4206f46ce3997376f32ae0633923b436229232035d6af69703b6c338c36d35510e7316f63bc6116a909d1b506f0765be04500a4ba06f00000d21d0450003a20d684102b6f43997372ae3b43624e66af69773138c02b00034d, 0xdd6110790000883623566af8fe07600000e0183fd3ef05f0623a80bd7aa0143d80ea84074687d7b20f085f84187b1e076c45b45c0692884423a576944401378b45f3fe3fc42c01a0f98d97b80bb43501c02a02634b85409b13902b3a234d0d6, 0x2a01c0148410183d80f076c45b4447b887b1e00692880133a501a0f93a885f44276942c0bb43578b45f8548d93fc3fe45c3fd00e09b1393a202b06f08838f0763b46966bf1922592c74cf02107948e4754b714918254f59614302b0000f9106, 0x6591751b15560760000763563a06da0760006dd34d0d68f519225906f28c07d3a06f929c36e0bc35669607d0002b038f66a0bc0000881b154f4b76af38c38b40673c07d0006ce6fb83006f0003ef0bd05f84074602634b0620ea7aa87d7b234d, 0x29c36e0bc00e00034b34d0d684187b36229232069703b3a00406f982e82f35660f4e56ce25807f35d4e407d0006dd34b34d0d684187b3b607d3b436229232003b0766ce6fb06f35d82e82f3747fb6fe71f60f7fc0801a42656fc4e414002161d, 0x180bd00e3ef3fd05f8407aa06274687d3a80f00143d80ea7b276c84185f87b45b06978b1e045c4442884427b80133a545f01a7693fe0f942c4208540bb43501c02a0260d634d34b02b6dd07639008d07d3b48f56bf25906f4cf28c0883a06f9, 0x6b84187a3d30fb0ab0b70863f48ea02600014d8c922105122a7aa01c0003a83a70ab45a8702368470d201a0000130a801800000e1e28ca0d18490130000bd46877701800e0a88507641e235a4318b68497b20b37b342e41b0f67b40fe00e000, 0x6d35106f87b42084502a0007570143d88de1d93513a586324d06f06f00076818b06f0003a80fb8493e53e73ee3d30b402b00001c40587a14d3a835106b8410268ef02a02600001c14d3d37aa3d88918ed85987b78b8d81fe76902a0004053a8, 0x4970bc00038f08b4d008b0004192177d008007f0a80006fc41921007807f07f00083b4c307f0000242642e932d5eb07d00001c07607d07600034b87a07d00014d8bf02b34b02407600014d01c0ea0261db3b93ee84702b03f0243a81da02a3d8, 0x1537f72de32725f0bc08b00010034d34b5e80bc00010078734d06d87286c0b73512368706ce07d7fb6fe8f57fc3b47f71536a607525b35d3626cf71f2a10800a86f408b0bc6905d72d32235f308b0006ce02f33293036d6f339839c12c0940e3, 0xc10000245e818411b27624461d0bd23f1825466361570bd0002192e60bd0bd00020623f6840bd00014d01c0ea0261db3ee3b902a3a806d8720570b70ab02b02408687035144103244388a8c18f04377717873d307634d1000d608b49d07d43f, 0xb71402618fa6ff3b48360750960af6b16a527a7267420fc3920c100039e0964d709600082c0240ea8ff2de32725f6a10bd17f1290c12061846005442632761ac61b2190bd0000bd12903f0c017f02411b27624463615755a8880614f75750c4, 0x960007f76fc69a70d14d3ee3b90573b78894373b472a27b8fa3ca07a6ae0ce7262823a00994e20990003b42803b73b90ce0d133c39038e1743195bc55c1460ce0002800ce33c3906200d10004df33108d0ce0007f74906fc69a70d82c06d86c, 0x573518c13b78890b70ab02b0240868704410324438f043777186c03f83e77824b78775c76e76f77076b0cf70d83a69a0bd7f727d0c109925b0960960007f74906fc69a70d82c06d86c0b72e34940753628fa0960af6b16a527a7267420fc392, 0xc10d12f55ed0ec1805498885010c20b154c0960002e983002426403f0ea07d17f0c05478884fe0c20b154a0d10000242d93450c10002de25f7d02642e909909900035147032d3275e709900008b82c14d01c0ea0261db3ee3b902a3a806d872, 0xf01740e720a56b2d00f00003b94ae5608f40f000063863b7b10e300053b8bb5014fe4bd0db00003f0245ed0ec1805498885010c20b154c0d500008b82c14d01c0ea02602b0243a802a0ab0861db3ee8f078703f0960992648302e932d7f70e4, 0x5e8888bb0f025523863e2d05e754317405e0006163193220f01e82d05fd63e14b2435920f00005ea63723b0f000003f0ed0c283069a7f782c3b93ee17f05e1810f06160580f849e47256b8f40bf55505e0006fc83002425525b3b48fa28007a, 0x7042688242f683722525a31e81a31d81b27f26a0f000002b02410f03f0a682c0ea35143724b3d33a80992648302e932d7f705d0c10d52f50cc0db0b105e05e00083069a7f76fc32d2e902426482c06d3ee3b93518c13b723603f0c20ed0e3181, 0x8320b300002410f03f0a624b0f009909900000d09909900081581482c0b332725f2de0992727d82680f60e00c40a35e70990008158142727d853523e7b115a4f717a1a95571576356682f023f5e90f60007287d07d182c7d332725f2de0997d5, 0x3ee3b902a3a806d8720570b70ab02b02408687035144103244386c78703f83e77875c76e76f77076b77324b8f00cf0960a610f05e70d83a0997f70f00b124a53b05e0000240ea83a24b03f0b353b7b15350c40a30e00c10f000003f0240c20ed, 0x24b0b124a82e53b0990007fb7fc6fc6fe7f726f32b7d43f04627d93527dd7de8f53b478702483a70d6a635d3626cf71f0963560a86e93ac72c0a939036d6976c43770960006ad6fe7d071f6cf0a83566de6f439109600008b14d01c0ea0261db, 0x3f04627d93527dd7de0966de69a8362e349407525b6cf0a835d70771470d3ac27d72c12308d3904d010f1680990fc0b305e0007fb7fc7f78f53b426f69a2e353b6cf8bb35d4fe70d4bd17c3453070f654b2060fc0005f054c1820f600010f0a6, 0x30754b0db00002427d34530746a0fe00002427825f35b0fd0007ea6a126f0da07500008b02a3a801c0ea06d0b70ab14d02602b02408687035144188a1db3ee3b98c18f043787203f83e77824b7873d305e7fb6fe8f526f32b7fc3b46fc7f77d4, 0x6955f01800ec54c4fc1a210b0000242642e932d20d0ef00069a6de03f7870ed3517fb6fe8f57fc3b46fc7f72e34940b36cf2100a835d70771b36509c74173937935c08136c38d93007f0ef32a2145d508100002424b53b8bb4fe4bd17c0db27d, 0x7873a80ab0860756de3d427803f3001700fd7f762a83e7780db0b11170db00014d01c0ea02602b03f02a7870ed0c205e08b3a806d8727710b702483e77824b0ab0861db3b96de3d40811130ef53515a7b14f71050fd7f70e40b310b2f5117000, 0x7780240db10f18805e08b7873a80ab0860756de3d42783001700fd7f762a06d8727710b71db3b90c20810b31130ef10b11154a88808100003f1130ed0c20e410b2f510b0004fe53f8bb12700000d2ab11700005e01c14d0ea02602b02408b02a, 0x25b54d1550f865b0db00027530002424b03f0ea0ef7b12e65396390e00db00001c0ea14d02602b02a7870243a80ab08605e08b0756de3d40fd7f70fe27803f30017062a83e77824b0db1881171270b108108100014d01c0ea02602b03f02a83e, 0x1703002780fd6fc7f762a0fe0810c00a60c617311a0db1172471625011828bb06110b5504e92551ca23825b0a03b48fa0bf36e07a0ce6400320001550f865810b0000ea0fe02427803f30062a07524b53f24a8bb2755014bd18054a0db8f53b4, 0x56307a00071e27022806305e05e00083b71c4bb05e00014d01c0ea02602b02402a78703f83e77875c76e76f77076b7733a80ab08687024b1db3ee8f00cf3b93d306d3510b786c7718724374418c105788a0323b744388908b05e0756de69a3d4, 0x1db3ee3b92360324218c175c76e76f77076b77387024b8f00cf1b523865805805e06111a07a2762784ff1533616de69a6fc11407a00003f11c0c60240a60c01820ea07a0d615343f4ff07d11a26f07a0006de69a25531a32061d3b48f5888263, 0x6a17d843038588b70d8142726df8f78f838039c6716ea6eb6a835408b00026f69a06c06c00011c0a60ea11a2762784ff1533616de69a6fc11408100014d01c0ea02602b0243a802a0ab08603f83e7781177871820c00c663b30f11c0a6162247, 0x24b1db3ee8f00cf0c00a60c610b63b30f07a06c06171e26f2701b407d08b44506c00003f0c00c663b30f0240a60ea5500817d871e26f2700b807d2726fc06c4456de08b11427706c00000d08b08b00071e74272437d08b70772737808b000815, 0x3ee8f078775c76e76f77076b0cf77318211710b1622473b92360324218c10761000d61534456a607d8f526f3b406132065823855060f27607a00002a78718214d01c0ea02602b03f83e77816202424711775c76e76f77076b7733a80ab086870, 0x11724b3a80ab08607a08163b2f508b26f0b80da88882c3c653b0b10b370d2642e954907a0002f518203f0240ea06118454b2760aa2788320f64ff0ec08b00003f0c230f53b0810003a802a0ab14d01c0ea02602b02408687003f83e77824b1db, 0x610ce0ad00003f0244f80aa0c95480ce00026488871e0ad1b417e72434f2690ad0006de3d427071e4f85631260ad26973c72773172c38d0ad00053511115a0bf0000b182e53b08b00006c02a78718214d01c0ea02602b03f83e778162024247, 0x7781620242477871813a80ab08624b1170ea34d08108b0f60cc2f51828326de69a53b0ad7fb6fe8f526f7fc3b40611291242e34943204ff6cf0a861627835d70771b0e262909c32f0ad00016202424711724b03f0ea88811319b0bf0d12640ad, 0x6fc0ad0005536160f80960007870750da09607a0003a802a0ab14d01c0ea02602b0240862360324214423d31db3ee2513d20d98d03b98c106b4463b887003f83e77824b8f078775c76e76f77076b0cf06c07a34d0ad0750da09606c00003f83e, 0x2806406201230a00005e817431932954458b60114508b00003f02408108b53b54c0ed2f563b08100003f83e77816202424711778775c76e76f77076b77324b0ea17f0c034d18108108b54c2f507a6de69a53b0ed09623863e2d057864a295158, 0x5e55420f810b00006b3bd3b602478703f83e77875c76e76f77076b77314d1db3b954c1145531550f80ce5e558b2d003808b05e23b20623f6355ef28c24465a65e58c21c0db0006bd13d0ce0001b523825508b2d06300f83193204eb3b40a0, 0x77376a07a6de69a0810a60c617311c5013453073616fc0a00db10b2d01e503811405e15524327655064a17d2065ef08100006b3bd3b602478703f83e77875c76e76f77076b77387014d1db3b92d01e503808b05e23b27664a20654b5ef17d114, 0x30f63b11400003f02417311c11a5014ff82e30f17c54a0db00001c0ea02614d02b1db3b902a0243a80ab08687003f83e77824b3ee8f078775c76e76f77076b0cf06c0ad1622471172360324214422518c106b4463b82503d33d20d93bd2863b6, 0x1173a80ab0240862360324214422513d278775c76e76f77076b77387024b1db3ee8f00cf3b93d306c0ad0810761000d61534456a607d7fb6fe8f526f49d7fc3b46fc35d71f0a80db11444b6fb3717427399272961396f352f50110a06c00082f, 0x83e7781620242477fb6fe8f57fc3b48366fc35d6cf71f3560a844b6fb02702700003f0cc13354c3c404f0274a702700014d01c0ea02602b0243a802a0ab0867871db3b982f30f07a07634d1005ee07a00014d01c0ea02602b03f02a83e778162, 0x2a78701c0ea07634d5ee08100003f83e7781620242477870ea0cc0ec54c02726f0b82e604f4456c770d3c602700026432d5ed04f0000243a80ab08603f83e7781622470cc54c30f7870ec0ea46a70d0272e626432d0d502700070d6b203f, 0x6bf05e16807f02700000d07f07f00033333562907f0006fc6de6b206b3b43202e349435d9100785ff4dd33a2d008372668121b07c0006de6b27fb6fe8f57fc3b46fc2e34946cf0a835d70771b09c04a3652184a773907f07c04a0003cb07c07c, 0x7a8bb1622471173a80ab0862360324214423d31db3ee2513d20d98d03b98c106b4468713bd1e186c28687024b8f078775c76e76f77076b0cf0276b25010c20ed17354c2f50816de04a1130bf26432d2e90d40e30d14901810961b525c25507c, 0x3451530242e60f004f0830000c00a611c0a007c00003f83e7788bb02424a30754c78734575c76e76f77076b77314d1db3b909655310b1550f80ce03805e0fe27520623f5ef58c1d61d773704a00014d01c0ea02602b03f02a83e77802406c24a, 0x24716206c24a8bb07a0271533070b369a54c04a1b523807c0c64fe08317f8f53b432058b65a1ed0270003616fc30754c15369a6de0ea0b33a806b3b602424b03f1b523825507c4fe17f0838f526f3b40fe3200fc6301682d008b07c0003070ea, 0x53f17308b00072a2083b407c00014d01c0ea02602b02482e07a06c0003a802a0ab14d01c0ea02602b0240862360324214422511db3b93ee8c106b4463b82508713d33d20d93bd28678703f83e77875c76e76f77076b77387024b8f00cf76a117, 0x1603858d6626321f40160007b10ea32d02424b03f0ef27553c6720e80d40001803455010bf00002424b0ea0da08b30703f0cc4456c770d3d40a00a30e020d0ad00003f02453915a7b111153f1730a000030703f0cc0240c42e953915a7b1111, 0xe31810d405e16807f0380000586bf0160d40003a802a0ab01c0ea14d0261db3ee3b902b0240862360324218c106b3bd7870da3076b207c03f83e7780270ad0cc75c76e76f77076b77387024b8f00cf76a53f8bb0bf0d405e0586bf016038000, 0x2a0ab0867870e403846a70d2e904f07f00014d01c0ea02602b3a802a0ab0e40240867870da0271db3ee3b92360324218c106b3bd03f83e77875c76e76f77076b77387024b8f00cf76a2f530708b0ad6b226432d07c0380c20ed0b10810d110f, 0x7f7fb6fe8f57fc3b46fc36232008b2e33560f307644535d71f0800a86fb3717427399274126f369736d38f08c6d04e426707f0003627fb6fe7fc6fc6ff6cf0a835d71b3650817415c539f08b00022f22c74108100014d01c0ea02602b0243a8, 0x324218c106b3bd06c6b207c02703f83e77824b7878f56bf0e403805e07f0ec08b70d0a00c40a30e020d08b0000240ea26432d2e90d508b0003a802a0ab01c0ea14d0261db3ee3b902b0240862360324218c106b3bd6b207c4468711e186c286, 0x1db3ee3b90240862360324218c106b3bd06c6b207c4468714422513d21e13d36de07610044507d35d7fb6fe71f7fc0a86fc08c08c0003b43626fb3717427391394122340bf5c818208c0003a802a0ab01c0ea14d0261db3ee3b902b024086236, 0x67d25539b0934e009300006c6b214d01c0ea02602b0243a802a0ab08678735d6cf0e403826432d2e90d50380000242de32725f0ad0bf0007fc31c7fb7d320a3488370a00ad0002782f60a00003b402a78714d01c0ea02602b03f0ec1813a80ab, 0x1703002780932d00a03230d524974139f36c4906a33986cf39b37960393026203800071b73c7397183710d50006fc6b202424b03f0ea0a023b6360f127553f6680ed0a00003560240a070d35d20a6cf0a00000240bc3d40a00a00004212865e4, 0x76a6b207c08b3b43200380d407f05e03800002a78714d01c0ea02602b03f0ec18106c6b20273a80ab0240862360324211e186c1db3ee3b98c106b28683e77875c76e76f77076b77387024b8f00cf3b436208c3560bf4946fc07803844570d3d4, 0x7c0240ea58d66208c0811290f034f08c00020832058b08c0001d31d272c08b0003c62783003425ef07f00006c02702a01c0ea3a814d0261db3ee3b90ab02b0240862360324218c106b3bd78703f83e77875c76e76f77076b77387024b8f00cf, 0x5d10f0a63bd07c24b58d6621f408146a0b30fc0810000ab0ea06b3bd07c44687103f83e7787870b808c7d871e27005e2722280630710930a008c00083b4c60a00006fc2122106ff09300002405d10f03f0a616808c23861661323f08c0003b4, 0x77875c76e76f77076b77376a8f005d08b08c26f16808123861661323f08100014d01c0ea02602b0243a81db3b902a3ee0ab8f008623676a78703f83e77875c76e76f77076b7730324218c102707a6de69a06b4468714422513b808b08c26f168, 0xcf76a53b8bb4fe17f4bd54c04a0831b52388f53b432058b65a1ed04a00014d01c0ea02602b03f02a83e77802409908108100007a69a6de0273a802a0ab14d01c0ea02602b0240862360324214422511db3b93ee8c106b4463b887178703f83e, 0x1e00003f83e77802410f7871b523825565f05831905e61d2060f112963c08300001c0ea14d02602b02a7870243a80ab0860b327d2f503f0c607a69a2360324214422511db3b93ee8c106b4463b887183e77875c76e76f77076b77387024b8f0, 0x14d01c0ea02602b2f503f0c607a69a6de02702a3a80ab0240862360324211e186c1db3ee3b98c144278783e77875c76e76f77076b77387024b8f00cf27d3450b33616fc04a18810f4fe1828bb8320836160580f832049b3b404101e8fa331, 0x60a1770e024405863c07a0000e817d4fa05800030702404a26305804a00024a27663d23f2196290580003070248320f61824bd54a04a00014d01c0ea02602b0243a802a0ab08630702703f83e77878701e18424a2762635ef60a23f2e663d01e, 0x14d0261db3ee3b902b0240862360324218c106b3bd07c0e40b802778703f83e77875c76e76f77076b77376a8f004f4456c707f70d8378fa01608105e01e04a20607a0a323e63a6521772440585ef0830000ea02404f0b84456c707f70d03f0c1, 0x39235c1295c16b103e0160003a802a0ab01c0ea14d0261db3ee3b902b0240862360324218c106b3bd07c0e40b802778703f83e77875c76e76f77076b77376a8f00832e62e94456c707f70d8378fa01608105e04a01e0160003a802a0ab01c0ea, 0x2360324218c106b3bd06c15369a07c8f076a87003f83e77824b75c76e76f77076b0cf7730270d405e46a3616fc6de4468711e13b48363202e34940166fe32b6cf0a87d435d7077143f04627d93527dd7de3ac72c7243909342247377135bd228, 0x30703e46a03f0810a323e63a1772190588325ef20608100030702427d0c160a2192068320810003070ea34502427d15303f09927626304a60a20604f0000242e904f03e00001c02a78714d0ea02602b0243a80ab08603827d3073451db3b93ee, 0x324218c106b3bd78703f83e77875c76e76f77076b77387024b8f00cf76a02706c03815327d34530769a07c0d405e0168f501e03e04f2e604a0a610f0990f00160003070ea34502427d04f08116824404a20607a65223e04f0000ea02427d345, 0x70d0bd83a0a610f09916811b2065ea0ed02753b5357b101600003f0240a312d0270000167f77fc7fb14d01c0ea02602b0243a802a0ab08678707634d1000d607d6ce2de32725f0bc01e00002a01c0ea3a814d0261db3ee3b90ab02b024086236, 0x2700001c00e01301e3d823677f7aa1f84421de7618ec3f23e71a38ee8c24440260000130183a801e00000e0130184198c601a01601c0003a814d01c0ea02602b02403f02a83e7870ab77808624b0166a17f77fc7fb01e82c2de32725f0fd2a6, 0x1301800e8f50260332cd84144240114c3178d33f202400f1000c534d0274331fe3dc0d73a50d843456640328c45b76c2ac02b4457f72992de63503200000d22902b00001c00e3f202400f34d10034b24f07d44543f7f76b30d02de25f389601, 0x5370c7320d039e81141635e6f270a39a04f0003a301201200001301c8f504a8491de8d68848cd0330ba04a00001c01300e8f50241f800f1000c501403034d84128c03302b4457f72de03804a0002ac29963503800076c45c45b03300001e01c, 0x77f7aa1f831342145e3e51de05f7610778ec3f23e734d8ee06922a44405489985d8c291840040b3d23b628c01215441404f44515321632d1698307325ca6fc49005321006a7397f26cd39f0737166dd37b92138d7030120000770010d62256b3, 0x3a54208980d887b46543343402700001c00e01801e0138f50120328840143d841184104a0c52cd35106d78b06f3af3173a50278980d843346543401200001c01301801e00e7aa1f878d3f205403200000e01e01801301c8f50d603204a3d8236, 0x43c79479574879813a74a3b316f34b07d4457f72de25f0bc04a00000e34d10002b4457f72de03805e00001c00e0130183173d88844110c501484142087b4338475664617b804f00001c01e01300e0183d88844110c501484135106d06f3af317, 0x44234d1fc06986d02f1a340028c05e16744535632d8fa16901200007722505370c73274036839e81141605e6f205e0004b735e36270a6ab39a05e00001c01301800e8f58843d884941104a00f1000c52cd34d78b02744204f28c05e78f76c791, 0x8f50126ce04a7aa8494110143d800f1000c584102b34d78f76c0337912cd43c79479574879813a74a3b316f34b07d0120000120d60776f428070009215373205336c06a04a00001e00e01301c8f50d601204a2367aa1f803245e1de8d63f23e7, 0x1600001484145b40344f02a3fe3fa06b16f06c0000ea1da3d801405624b84145c76c45b06b00001c01301800e3d88844110c584900f34d10001484102b78f76c0337912cd43c79479574879813a74a3b316f34b07d04a00001c01301800e0d6, 0x7fc7f716744204f32036284900f34d29203b31714c6fe01484135d71f08010078f76c79145b43c79479574879813a74a3b306c16f0167b834b24f2883dc3a545f0d80ee8e20bb4352654e46080212d363001a00001601a3fe06b02487a1861db]
private def c_0_8 : List Nat := [0x6d0004198e03d38658d53d888406b06b0008e03d34198d14117aa24b01441d78c3f684178e0b48c443e7962871d90d742106b0008473e902f0d93ab3a543440345b3e044a2ce02100001c01801301e00e3d88844110c578b0270123b404a7fb, 0x766f407a69907c1ec58b0815d11e363529b6f309e90911401a0001740de0594760810006086120e207c0003901b138257e6a337b38b9306b136d3786dc07a00007810c19d4760760003ef3173f54228b931806f0008c90b48c47a67531c806b, 0x7fb7fc7f716778b02744204f32031714c6fe01484135d71f0806cf3621536fc26f84900f34d84074774910029203b01a74c24b2ac74d4336596300c88473181fe2d33dc0d70213a511574f0d875186443406d8d906f4634033f616d24e1a4428, 0x8c93d884b05141d3d906f06b0510003ae3d81542373d279202f06f00001c01301800e3d88844110c501484184978b02744201a03310424b45b16f43303b1fe23540b01a00041941d1f803b00001301801c00e0123b43d88844110c50d66ce04a, 0x1cf0724bd4a35bf47a0850860001b91b67370830003d88c93b58e078c24d3514422cd01484126e7b884741d06f40345b2ce40744844a1fb07c0000148418477b826e4403180d745b33e4633ab3a541d06e07a07a0001fe1513d73a60f907a000, 0x8491004110c500f34d0123b40303208ed43384784074774974c74d0c80510353dc02174f75106d3f607a40345b4482d763028e16b3a50d736235167a38f07c75335d71f6fe1156fc0801a40766f402f3d20830d315326f1ec05d0a61685b2568, 0x11574f75106d3f607a1a440307616b2ce45b6f43a544044844a02f0d70812d73d279c07c67a08325375338f0865e30e21404e45e86200852e13824b339837b01a00001e00e01301c0180d66ce04a7fb7fc7f71673d801484101a2cd0332ac884, 0x2cd43c79479574879813a74a3b316f25f0bc01a00001c01e00e0180133d88844110c584900f34d8407477491000148410123b40d66ce04a7fb6fe7fc6fc7f716736235d6cf71f08001a8ed0352cd43303003384735132074c74d0c80513dc021, 0x8d02d67f732720f22a1c83b178886645075d00168867a56c03a3201886ac03839c15733f0380001e28d603f8cd88474b75034d31359003800001c01301800e8840143d884941184100f1000c534d01a49d04a4457f72de32703878f76c033791, 0x7f732720f22a2334091541c80013133563556ac5d039c1b92f356f04a00001801c01300e01e01a7aa8d61f83f203201223645e34d1fc4421de3e706986d02f1a340049d1890d60548d201083681136b38c05f7612533b63b43d23bc193421187, 0x40049d1890d60548d201083681138c36b6c46db0382fa04a6c36da37203800001301801c00e01e01a1f83f20547aa05f1de3e706976186d2533b60123b402f3d28d603223645e34d1fc4421a340049d1890d68d20108363bc1934211878d02d6, 0x3801a7aa0016a36af93204a00001301e00e01c01a1f83f21fc2360324427aa1de3e706986d02f1a34008d645e34d01249d1897f732703843f32d16903800001e01c01300e01a7aa8d61f83f203201223645e34d1fc4421de3e706986d02f1a3, 0x3b40d60816a56f408521035570008500000e01c01801301a7aa05f22a1de1f83e706986d02f3d21c83b101239f38b6b069909b1c54b108500001301800e01c7aa1de1f83e706986d02f3b13d205f22a00139c33f08100001c0123b40d66a6362, 0x1c7fc7fb31c7d33480d60386ce83001a7aa1de1f83e706986d02f3b100101244b73b70092707b07b00001801301e00e01c03801a7aa1f83e73f21fc2360324421de06986d02f1a34003a985d3d205405f7612533b618722a233409154414012, 0x123b46a635d01a7aa0010859326cb08606a44b73b6f86f13a23c96990b008500039f39d6b171937608600001c13e7fc7fb31c7d33480d60386ce8300123b46a635d36201a7aa00169738f6c308507b39f39d6b16a571909e39908a08500000e, 0x1544148d645e34d0013137fc31c7fb7d383032d2163485ca04a08508b69738f6c336d7006fa21092708b00001c04a0123b40d66a636203801a7aa00108b6b109e3a236973b08b00039f36a73b04008b00001c7fc7fb31c7d33480d60386ce830, 0x2533b61878d03a922a1c80016ff6f410d39c1b96a336670930267d56f0eb18e4f208c00001801301e00e01c0123b40d60386ce6a635d36201a7aa1f83e73f21fc2360324421de06986d02f1a34003a985d3d205405f7612533b618722a233409, 0x6986d02f3d23f21fc0547612533b62360324421a34002334091541878d645e6fa27482f5d609200001e00e01c01301801a1f83f20123b42d77aa8d61fc2360324421de3e706986d02f1a34003200d60386ce35d36205f26b8ee4213d2054761, 0x2360324421de06986d02f1a34003a985d3d205405f7612533b618722a2334091544148d645e34d00131308c21036f5d00920936a536a6a36af39609300001c01a7aa00101238439969909300001e00e01801301c03801a7aa05f22a1de1f83e7, 0x6ce6a635d37708644b0860000d66a608b0936cb0123b43626a36a86fc0386ce6b169939f38b44b6db3770a000001c03801a7aa0010120d66a56f491d06a39f36c6a36af09239609900001801301e00e01c6fc0123b436201a7aa1f83e73f21fc, 0x31308b6fc0930921cc2102011e76ff6f400235519e39c1b95be57a55e6a83842f316860208b00001c0d66a608b0936fc0123b40386ce35d36201a7aa00109939c6a86a36cb0a039909208669738f92b35508a6b06980370920000123b40d6038, 0x20000380120d66a591d39f06a09200001e00e01c0130180123b401a7aa8d61f83f21fc2360324421de3e706986d02f1a34000d66a63203620383a985d3d205405f7612533b618722a23340915441442125043e8958d01c88d245e34d846001, 0x1f83f20547aa05f1de3e706976186d2533b61fc23603244202f1a34000123b40d60386ce6a635d3626a86a36cb08669738f6c31752d78d63204213d21878d03a922a1c83b184600145e1b933f05a03900257a35530270936744b6b082f2ff681, 0x7aa1de1f83e706986d02f3d200105f22a0123b40d66a63626a30921b96a808b0386ce35d0322364214423f21fc1a34000547612533b61878d01c83b18466cb08669738f6c317533f00207b03939d57a70930200200001301801c00e01e08b01a, 0x30a00200001801301e00e01c0123b40d60386ce6a635d01a7aa2361de05f26b8ee1f83e706986d0020398307fb71f7fc08c0781101ab00200001c0020123b40d66a63626a36a803801a7aa00144b39f3696b109e03900001e00e01c01301801a, 0x92736a0df0850b069909b13523148300200001801e01300e01c08b01a1f83f20123b40d66a62d77aa8d61fc2360324421de3e706986d02f1a34003200386ce35d3624213d205405f7612533b61878d000100239a39c6ca70991d09232406a680, 0x35d3206c367a2fa03900001801301e00e01c01a7aa2361de05f03826b8ee0d66ce1f83e73f21fc03244206986d02f1a34003a985d3d20547612533b618722a2334091544143b10013e501208b0026fc6f17fc7fb83004a6f83c939f06a73b07b, 0xe0021530d60120386ce7f77fc7fb83083681138c3b401a0322364214427aa1de1f83e706986d02f3d23f21fc1a340005405f7612533b61878d03bc2d62253e526b8ee0be12e09522a2334093a985d15441422c8d645e34d7006f13550906ac, 0x1a2367aa1f80323e51de00105f7613f23e744222a0541fc06986d02f2533d21a33b64001873a923385d4091544140386ce26b8ee0021532257f70be22c7fc12e7fb83083681138c8fd6970391dc91c92713874252523100200001c01301801e, 0x6ac00700001c01801300202a3d082c8f53b46fe71f2a10801153716b104d07821010c48003800000c7e400c00000282c7fb7fc7f78f53b46c771f6d237a35d93001536f35c39801a00001301c8411de0147aa01200001c00e01801e0130d6012, 0x3b426f6de7ea6fe6c702a3d00070386ac6f435d07821010c71f2a108011548000700001c01801302a3d006312822817103800000282c6fe7fb7fc7f726f32b7d43f04627d93527dd7de8f53b46de7ea6c77377df7e172c7e300c03800735d384, 0x7aa3d88e33b40383513208915c34337b826e03900001c01300e0184117aa8b524d43303800000200e01c0130186de41184900f82f30f7aa82c8f53b426f00a08e5190c000d5bb82e32043304f24d00d00000d16000d00000201c01301882c8f5, 0x1300e0186de8e382c26f7ea6f40787fb7fc6fe8f53b46c735d71f08023241184900f82f30f7aa91d6a57f748007200d51b0e811a5191ec1d504503904f3205c35c07b83451813257415ee67968734a82e2cf46343331800d00001c00e018013, 0x3f64761a400d00000e01c01e0180133d80148e314c3170390674337b824b87b28876c3b642c7923a51c68780d88e24350bb04a00001e0130188e304f35114c3d80141150803180d77923a50d886443444340376516d3fe1a407603900000201c, 0x3e57aa3d83e902f7920278e344289103543302103800000201c00e01301882c26f6de7ea6f40786fe8f53b46c735d71f0800078e37fb7fc11510c2328407aa8494117473d874900d04a0383514428912cd43303326e74c7b874d4030c813c13f, 0x1801c00e01382c6fe8f53b46c735d71f0803620078e326f6de7ea6a56f491d00d3e53d03e97aa84941102f0143d800f79202703814c3170213a543344724b87b83a0333b67418da39f13309736c6af39837711949800d00001c01e00e018013, 0x636fe6c735d71f08024b87b2888ed76c0333b67923a545b06c1c60d80ee7b80f98540bb43526527906a02e04d01d01d0000782604db06a00000282c7fb7fc8f53b46c735d6cf71f36226f6de7ea02e6e904d37d6b172c08a0a905a00000201e, 0x35d71f08000d06305a07801d03811512810c48f00700001c00200e01801300d05a82c0cb4117aa8f53b46c735d71f0078e36fe14c01d04a43302101d00000e01e01c01301800282c8f53b40078e300d0cb7aa04f32035114c41184900f3d8014, 0x7ea6c70077377df7e172c7e300c01d35d00d71f38410700700000282c26f6de7ea8f56ac6a038401d00000282c7fb7fc7f78f53b426f6de7ea6c70076ac0156a04b737d72c3903846976f33773559306ff36f00700000200782c8f53b46fe6c7, 0x7377df7e172c7e301d00c35d71f3716b104d36572f00d7aa8494113d83b300f30f3070c574a82f34513a79874879579443c79178f9092bc63d00c0000783e51ab10c00d00000282c6fe7fb7fc7f726f32b7d43f04627d93527dd7de8f53b46de, 0x7ea8407aa8494117473d83d941d3b300f0c574911574a13a79874879579443c79178f74c24b06b74d43307c06f0c80391a46f40631281b647b00700000200e01301c00782c6fe7fb7fc7f726f32b7d43f04627d93527dd7de8f53b46de7ea6c7, 0x700001301e00e01800700c88405f26b2368ee00700001c01300e01801e3d37aa8494113d83dc0c506f03b3db01602a02f4333fe7921c886700c00000200c82c26f6de7ea0070cb00d6f400700000201c00e01301882c6fe08000c00726f6de, 0x8d603f3e706986d0043b47888664503f20548d275d8cd02f3d21fc0324422cd4002533b61c91543a93b106e85d4140460643561c80067fb6fe0347fc0781dc36f1a16cf93035d37970d7062e70706991258f43767424b11c501600001201a007, 0x72026a27c2fc32132c8343863716e774238e04069701d00001e01c00e01200270d3b41fc2360324422cd4000643202d700735628d0068372e720c9046ff4900781a10af0816a501a00001800e01301e01c00201200700c8842368ee76105f3d3, 0xe01301e01201c00201600700c8842368ee76105f3d38d603f3e706986d0043b47888664503f20548d275d8cd02f3d21fc0324422cd4002533b61c91543a93b106e85d41404606435628d35d01a25a6a12257f70be1dc3bc20028435c82d204, 0x8663f23e723603245077e0541fc0698ee4428d286d0062cd75d02f0042534003d23b13b43b63a91c806e1c985d8d015441404606428d3562d701601d6ca39a3021b756f1930743bc9046ff01a0781a132d2162a20810c36a50cd36c016000018, 0x4238850b903800078d4428412872852504233b68c23d23b13e33d686186901d79602e00002f3e93e340214f15401d01d0004430574230f70f24424542cd45b40b01d00001e01801300e00201c0120073d300c78803f0018d688405f7618cd, 0x8021711504a6f239c1b904704700000e01e56f0474c24a907104700001207810c48004a00000e00283781100770d36b1dc0be22525a3b42d73560b82727d820020426a27c2fc32132c8343860526e738e1af2f956c04600039a3021b756f03b, 0x38412504d00001e01301800e01c0127fc7fb31c7d33487aa1f83e701606986d03885d05f8d62367573f205476122a02e3f518c1fc2533b602f0324421a34002334091544140073560a72d73628d01c80013e519303b8f16ca41835c046720227, 0x1e00e01301c0120023cc7fc7fb31c7d33487aa8d61f83f21fc2360324423e706986d02f1a34003202d735636203885d05f75705476122a02e3f518c2533b62334091544143b18468cd0013e58f16f283739c09422717067d0dc0ca7df72c724, 0x18c1fc2533b602f0324421a34002334091544140073560a73202d73628d043e8d28cd0013e57fc31c3277fb7d33483f04620473bc3647d93527dc7dd0802171157de04a04d39a30267d34223f1290e922670d51632d0a25ca19a1ec047000018, 0xe01c7aa1f83e706986d03885d05f8d62367573f205476122a02e3f518c1fc2533b602f0324421a340023340915441443e8d28cd3e56ff05004d00001e01301800e01201c7aa1f83e701606986d03885d05f8d62367573f205476122a02e3f5, 0x8d62367573f205476122a02e3f518c1fc2533b602f0324421a34002334091544140073560a70476ff0500788fa3b10014c404a35d1167201a635c2a56a53650ac71811e6b036b3786c469938b04a00001201608011504a05000001301801201e, 0x701635604704d6ff7aa1f83e706986d03885d05f8d62367573f205476122a02e3f518c1fc2533b602f0324421a34002334091544140a73b10013e505004a0846c572046704a00001e01301800e01c0127aa3e51f83e701606986d03885d05f, 0x2e3f518c1fc2533b602f0324421a34002334091544143b18cd0010073623562d73200477f78fa6ff00d49004a14221621772037b0842a56a53650ac71804d11e36b35c6c46b038b37869900d0007f271524920c04d00001e01301800e01c012, 0x6fe83072037b0841a82a52707ea6ac05e41801504a00001801300201269a86d02f3b105f22a0011422176fe83072037b0842a52707ea6ac05e41801504700001e01301801c01200e7aa1f83e701606986d03885d05f8d62367573f205476122a, 0x1f83e701606986d03885d05f8d62367573f205476122a02e3f518c1fc2533b602f0324421a34002334091544140013e500700d69a04704a62d0801156a02834b73496ac38472c22072911f48400d00001801300201269a86d02f3b105f22a001, 0x20126bf8f51c83e70694b74181978300116dd92172c3901b208d4a801100001272a6bf3e70381c80690738f40117421381c54ab0110000f786902f6bf8f47b846e8510118d13e90fb61f47547f14901100001e01301800e01c0020127aa, 0x8f58f66a33bc00b05373236b39e3641360500000023b40778f500138138e8f66963bc39400b6a20533ca73204d00000201262d70472027b92137b6c46dd6cb12238104a00001200227062d8f569a8307ea7044183ff92169f36e6e76f237f047, 0x62d6bf86d02f3b105f22a1c876104a04d9210b272c7020311b208d37a1184a87011912f937f47a6f20e536e2e26880470000123b48f53e500107704704a83062d6dd0737423783a208804d6c505039a1096a236873273905304d000002742077, 0x22a1f83f21fc8d63e723675705476102e3f506986d2533b602f0324421a340023340903885d18c15441472a3e561f8cd00728c6bf2808f543e0b48d284672470407304c1611e81cc6065e927604a00001e01801300201200e3e50013b4077047, 0x56704e0001e21de8d68e03a888474b75003f3e70697801da3ef2363f21fc86d02f05478d4421a34003a985d7612533b63d218722a2334091544143e58cd84675725043e04e8ee6dd0730e174204c00001e01801300201201c00e7aa07727005f, 0x86d2533b602f0324421a340023340903885d18c15441472a3e561f62d8cd00728c6bf2808f58d043e0b48d28460010472271707ea0a404a9216dd04c0731617421e80a71cc1c55e936e33127616868a04e60238150e0c70470001da3131431ec, 0x4a04d2271700a45cb6841e800d0000020123b48f57208300770013e59210b272c72470207337a70137f6a26f236838873c71705304a00001301e01200e00201801c7aa00d3b407727005f22a1f83f21fc8d63e723675701605476102e3f5069, 0x74c74d01100001801301200201e01c00e0160072367aa1f80327573e58d605f7618cd22a3f23e74420541fc02e0698d23f586d02f2530381a33b13b685d18c40023340915441400d3b48f52806bf28c62d07772a27001104705c08472021603d, 0x1479c3db7962533b61c60d761f62d6bf8f500f00783032d2a212b2e97427f78fa3153781c53a200b90c36e2e268d57b6856340ed19919e11801947550107e10849100b00001c00e0130180128844118407477493d80c584902a3fe0c8056033, 0x6d3f63b461f62d2808f500f0076dd91400b7204180e11a81223da7426b09097ea6a73a14e629352e1131731244f74fa17c00b00001c00e01e0130180123e900d88484941184074774974c74d0c80163d824b0c543378e74f75106d3f6914192, 0x6d3b645b2ce3f61c618744844a19201d00b01972c7043901b22fd2a22e970264f35e0204a800b0000121ad72911f47201900001e01c00e01200201801300d3d88844110c524b43384745b2ce44a84978e3e901684074774974c74d0c874f751, 0x4f79645f3a53db06740306c1c80d986484776544a00b00001c01e01801300200e0123b462d6bf8f500d8844118407477493d80c584900f01401600703003335128c74c24b05574d4333e93db79c0c874f78e84761f7963c77510d71df25340b, 0x62d6bf00f02072c7262717290440d173c1d50c62f538666947c7416930ce13318047402a00001202f39008d1230314890200000c516f2e934532d2642d901d00000e01e01c01301801200d0113d88844110c501401600b2cd78b1df02744214c, 0x66a38d18171762b27e02a00001c01201801300e0023b48f58848492e941100f3d80c532d25987b6bf0142717290d14cf2f518402e6113902af66a03100012918169202e00001801300e00201c0128f583069a4112648492e93d20bb4358543fe, 0x49603800001201e01c01301800e00200d3d800b3d202f7920274420160bb3ed1fd7b801404f8644354538d98844110c584900f3b400728c62d8f583032d2a626469a7f78fa01d36e29c02a1060dd3da0ef03172c39070208813037b3762af73c, 0x51f00a00001301c0180024110470b104a04700005f8407460627aa26382e08204a0001d214455a04700000e01201800201301c3b46bf8f588441184900f0140dd07917b0c01294f749b1410ce15551d00a5c258c0232b74bc03d00002f390123, 0xa17311a02249b1ae6c408836e3a06f902500001c0ce15502208e47f50502c02200001e50347d0250227110220003cb02202200000e01201800201c0136bf8f53d88844110c584900f4961ae4f74721771418880e751d00a0471cc5cb3420e8, 0x1200200b3d200d3d802f7920168c00110143f402744204f8648844118d97654034343ee3b47b80bb4352593ed1fd8543173fb14e0c543387b44c45384900f00728c3fe62d6bf28002a70472041827172937b0841193da4cf03869f69812203d, 0x1600768368f2d02416645ab28e2016305020dd04700001c01300e0120023b42806dd00d3d888441187b02f62d6bf8f50c584900f0140160c60c00a607d7204180e137b0841191226b012111d6e74cf33108738a49802c00001c00e01e013018, 0x7f72806dd8308f42642e932d0114037b84356bf0160d11ec05d04717f1815ed04a5224fe14904700001301c00e41184900f0b10ed13962f4d404904a00001200201c01300e00d8844111ec8f583069a8492e900f3d80c532d0114037b862d280, 0x8764b4982de12f7f74d60ae04a00001e01300e01c0180022806dd00d3d83d202f7923ed1fd8844110c584900f00704f28c8f501683032d2a62648fa33129c0472fb72604404700001200e01301800201c00d3d88844110c584900f8f50072a6, 0x242de25f0ad04c00001e01800e01301200201c3d88844110c543387b31744c02f79201404f8648d90113b46bf2800076e733129c2fb38a04a4cf1ec2415ab4b820104a00001801c01301200e3d88844110c543387b02f3b46bf84901401f, 0x1801200200e3b42806dd00b3d200d3d802f7920168c00110143f402744204f8648844118d97654034343ee7b80bb4352593ed8543173fb14e0c543345384900f00728c3fe44762d7047204180e137b0841226b004a38e3883316b38fa04c04a, 0x1c0180023d241184900f72604404400001c00e01201e01301800b3d200d3d802f7920168c00110143f402744204f8648844118d97654034343ee3b47b80bb43525985431744c0c54334533fe44762d02502c04772004a11902500001c01e013, 0x17f6835ca1e704700001e01201801300e00201c2806dd00d3d83d202f7920160bb3ed1fd85431744c8844110c54338d901162d6bf8f584900f0070e00a51191130ff7208302a68f48fa48733129c0442fb01f0d164b1ec1e75ab01f00000e013, 0x3ed1fd8543173fb14e0c543345384900f00728c3fe4476bf2808f56dd02c01f04a83032d2e92a62648f40447f78fa01d33138e2fb0d11ec05d0470c20b11394d473b0490875f94b81e401f00000e01c01301800288441184900f5221492134fe, 0x8640bb4358d928c62d6bf3900206c46db1060dd37a37b3763da03173c70138d2af71766a27e18162b02c00001e01201801300e00201c02500b3d200d3d802f7920168c00110143f402744204f8648844118d97654034343ee3b47b80bb435259, 0x62d8f58844110c584900f83032d2e92a62647f701d02c72c04427173c0d13862f574170839f37d2f171627002e37b62802c00001e01200201c00e0133d83b48844110c584900f8f52a68fa29c36e7f783069a26432d7b801402f79202744204f, 0x44c87b14e8540bb3ed4351fd25902501f02c70472041827172937b0841193da4cf03803d69f12269800a17311a02249b1ae6c408836e3a06f900a00001201e01c01801300e0023d83d202f7920274420bb3ed1fd7b801404f8644358544533b4, 0x7a16b40301f00001201801300b00d8844113d801600a8ed3f68c400a00001c01e01300e01801200200d3d80163f48c000b3d202f7920273fe0113b462d6bf2808844110c584900f01400744231704f28c8648d97654037b84344534333fb3ee, 0x7498e045b0c845c74d74c0250003e73d801484184744846345b7b845c40324b05102500000200e01261f76c84719202f62d6bf8f501972c7043901232b32a22e970264f35e04148902200001c01201e00e0130183d88844110c58ed0354333a5, 0x3a562d8f583032d2a212b2e902e16c7427f78fa4907f42cb3783a290c36e29c66e53266763418210e1081a703a90a50107e1994ad02500013913574202e0003183170258d31ff86c0250004227a33e73d88840140258408410b78477470c5448, 0x4180310e11223da7426b07ea30f6a77113a14e62d85738880610584fa0aa0c912854162314003600011911572003100001c00200e01e0130180123fe01691400d3d83d202f79202744201414c04f8648d90368844110c543302584900f00728c, 0x3da00974281e83a00900001c01e01200200e01801300d3d800b3d202f79202701601100a01f44201414c04f8648d93fe3a54478844110c584900f3b400728c31719262d2808f543316f3f58c48470210d943476c0b64284030226dd914025720, 0x2a02c00900000e01301e01201c0180023d202f7924420bb3ed1fd85441124b03387b14c8648d984900f3b428c3fe8f56dd2ba00983032d26469a7422d409808800900001c01301801200200e3fe6dd2ba24b0333d202f44214c3a500f4180e1, 0x7113a14e62d85738880610584fa0aa0c912854162314000900000e01e01c0130180120023b462d28000d3d88844110c501401600701100b3d23fe02f79202700a01f44214c04f3a586444703624b87b76c03345b06c0ee7b80bb4350092fe704, 0x28062d0093d941d3b374a13a79874879579443c79178f74c24b06b74d43307c06f0c874f78e84731807a31704f0d71927517963503ed40328c79201f06d3d245b23510444a88d24e0224286dd9140257204180310e11223da7426b07ea30f6a7, 0x24b07c04f84074774974c74d0c800901600728028c4186dd3da9140e174282f9097ea30f00a3623563bc8fa3cc00b00000200e0153ff7f72e429963700a00001c01e01200200e01801300d8844118407477493d80c584900f0140160073b48f5, 0x1c01301200e3d88844110c524b43384745b44a84900f82f90934930f66370d6333a22d00253273267f765f2bc02500068e6372992a06ff02500001801c01301200200e00d3d88844110c58493d900f3b374a13a79874879579443c79178f06b, 0x1200d3d88844110c501484900f3b374a13a79874879579443c79178f24b43378e3d906b07c31784731835001641d06f0d701f07a40345b45384074774974c74d0c80073271740de0596ff02a03974272037802c0001c11358c547902a000018, 0x70d8373bc81110236b05212138e2af52700b00000e01c01801301200d88484941100f3b374a13a79874879579443c79178f84074774974c74d0c841d3d80c53d906b06f24b07c43301607810c03919d02a72074237803100001801e01c00e013, 0x41d0168844110c584900f3b374a13a79874879579443c79178f24b4333d906b07c0d779223588d84731806f78e07a40345b44a01431735001f10404f7963d286400900700b6a069936235632029202502c0310346ff6e70b82de2992727d8900, 0x2e372749490c8fa02e07810c19d02a7427392cb3a23650f59042a053200b00002b7f78f526f3b402c35635d6cf02b00081e69a3452bc30730f90982f63d02c0007f702b1538f526f81e3b435635d6cf02b00001201801c01e01300e00200d3d8, 0x1ad47702c00001e01801c01300e01200200d3d88844110c584900f3b374a13a79874879579443c79178f24b4338473d906b07c31841d06f01678e07a40345b44a0d77963d201f84074774974c74d0c800900700b12b7f702b83032d2a22e969a, 0x79443c79178f24b43378e3d906b07c31784731835001641d06f0d701f07a40345b10400929204f32036200b7963ed44a24e3b63d23a584074774974c74d0c800707810c03919d6fe02c72c7041232b39102a22e964f04804147703100072911f, 0x84074774974c74d0c800b02279223588d01431735001f10400900769a2e33622920310346ff0b82de12b3272992727d89008372250be3bc38610272c42603600001801e01c01300200e01200d3d88844110c501484900f3b374a13a798748795, 0x45b10404f7963d27928640090073623563202920316630343a18306f902503100001e01801201c01300e00201600d3d88848494110c500f3b374a13a79874879579443c79178f24b4338473d906b07c31841d06f78e07a40345b44a0d77963d2, 0xb0220360312834b72911023494266ac72c37d73739c12c2bb42900b00001801e01200e01301c00d88441184900f3b374a13a79874879579443c79178f3d80369090c582f01424b43378e3d906b07c31784731835001641d06f0d701f07a403, 0x8f528c83000a41800a00001c00e01801301201e00200900d8844118407477493d80c584900f0140163d941d3b374a13a79874879579443c79178f74c24b06b74d43307c06f0c878e84731807a3170d779635040379201f3d245b23510444a88d, 0x75375475575600f01478b44902704f0d71043a50d84470224b72833da00a7ea00a00001e00e01200284744931844a30f78e34900a6a028302229102200001200284744931844a0d70222836ac10242672c37d73739c12c2bb42902200090982f, 0x73730639c56f00a0008f541883003100001301c00200e88484930f3d890941100f0c582f28301528c7f72de29963702200001e00e01201301801c00288484930f0113d84110c524b43378e02184074774974c74d0c874f75106d3f607a403847, 0x83002200001e01201c00e0180130020113d88844110c524b43378e84902184074774974c74d0c874f75106d3f607a40384775375475575601400a2cd01f2ce16b03044802f0d744a3d279c2533b60224b72d61933490316a06ac42508372c37d, 0x2184074774974c74d0c874f75106d3f601f02f3d284775375475575607a4032ce44a16b36242572c1ad72911f0194a809f0fa2b25e652f0b101700000e01c0130183d88844110c504f24d03600001c01300e3d888441124b0c584900f12b02b, 0x6813d279c28b3a12536da3b61930176993763a21380386ff10c5339049306cb6c438e83901700000e0133177fc12b0467fb03800001801e00e01c01300201200701600d00900b00a3d888484930f41100f0c582f90963328b01701124b43378e, 0x72c02c01700001e01c01200e01801300200900d3d88844110c500701600b00a32035136234935684930f90900f82f01124b43378e02184074774974c74d0c874f75106d3f607a40384775375475575601410444801f2ce16b3172d702f44a633, 0x700d02200901600b00a3563623d890988441184900f0c582f01124b43378e02184074774974c74d0c874f75106d3f607a4038477537547557560143513200172cd29278b4496630d73183a13a544a0d84478641020256996f942607810c19d, 0x10c19d47802200071e6aa1b601700001c01300e00b00900d3d88844110c584900f01600782f90930f00a36234902270d0173bc3072bc34563d00a00001801c00e01300d3d88844110c524b43303603101701700001e00e01301801c002012, 0x3600a69a32084700b78e01601102184984074774974c74d0c874f75175375475575606d3f600f00770d8373072bc34549465f63d10c01729228b1f50c22064485075982d720104567c02902200028071e0176aa063128022017000078022022, 0x60f02900000e03124767c5ef2d72764486162921b558e03800001c63c5981f203100001c0138848490c21f51f20cc52602900001c01300e3d88844110c584900f3072bc34563c02500001e00201801301200e01c00900d3d88844110c524b433, 0x6792d703800001301801c8844110ce1b560f0b12765265011d806155003a00001c1ec10f59603900001200e01801c0130020253d88844110c524b43303669a32084784900f1f50c20290381800ec1815265011d80450615225bb54b0a61b5276, 0x19603a63d5f024703800000e01301801c08e14941119684900f1800ec56a5012471d812450b03a00001200201801301c00e0290253d88844110c524b43303669a32084784984074774974c74d0c800f0381800ec18103903a58e5bb2921d5448, 0x44000f0070221703d43002b50250290381f20cc2f510503a5260b10311810395ee0220000315c42471b561603100001801301c84941184074774974c74d0c819614908e03a54a5c059705d1b516209603a00001301c0290253d888441124b038, 0xf0ed1824fe52214303100001c00e01301888441184900f0ed1823d80c51803450ec50102900001e01201800200e01c01300900d3d88844110c524b43303600a69a32084700b78e01601102184984074774974c74d0c874f751753754755756]
private def c_0_9 : List Nat := [0x2184074774974c74d0c874f75175375475575644006d3f607a0070310c00a611c0383642bc4948fa50c07810c19d04547906672411f5bf6121b503900000e01801301c88441184900f0ed18250152614803800000e01801300201c884411849, 0x75475575644006d3f607a0070c60c00a654a4bd5013643074948fa0f607810c01719d1d847923f08e0665c07241b511f61203a00001e01800e01301201c00200d88441184900f0ed1820093d80c524b43303600a69a3202e384700b78e016011, 0x3643074948fa0f607810c01719d1d805d47923f08e0665c07241b502c61203a00001e01301800e01201c00200d8844111968491f500a02900f0ed1820093d80c524b43303669a3202e384700b78e01601102184074774974c74d0c874f751753, 0x3a11c0ae0cc4fe0f64bd02200001e01301800e01c00201200d8844111968491f500a02900f0ed1820093d80c524b43303669a3202e384700b78e01601102184074774974c74d0c874f75175375475575644006d3f607a00703a4fe17f4bd501, 0x75644006d3f607a40300f0070ed02903a0383644948fa07810c19d47902d06669972402c02900000e01301800201c88441184900f0ed11c0ae0cc4fe0314bd1f554c02900000e01c01301800200a00d88441184900f0221820ed0290391f5196, 0x10c19d47902d5c96191b503800001c01300e0023d88844110c584900f2de3272998379003d403100001e01801c00e01300201200d88441124a8bb00900a2e33d80c524b43384700b78e01601102184984074774974c74d0c874f751753754755, 0x34554667f2d003800010c19d07836573974171812502c38d72c03900001e00201801c00e01301200d88441124a8bb0093d80c524b43303600a69a3202e300b01101678e84902184074774974c74d0c874f75106d3f607a4037530074948fa078, 0x34567f02d00001e01801301c01200200e00d88484941184074774974c74d0c83d824b0c543378e01600b01102174f75106d3f600a00700903149419d10c0782e38fa02202924a8bb03669a32007a40375300f0381f547902d6b1619039140307, 0x1df79602200001e01801301c00e01200200d8848490380c241184074774974c74d0c83d824b0c543378e01600b01102174f75106d3f600a00700903149419d0782e38fa02202924a8bb03669a32007a40375300f2d05e61404a202d6b10392dd, 0x1200201c00e01801301e00900d3d88844110c524b43303600a69a3202e384700b78e01601102184984074774974c74d0c874f75175375475575606d3f607a0070228bb24a0290314948fa19d0380c202d5461405e66192d702e4483d23db2cd, 0x88441124b8490c543378e01600b01102184074774974c74d0c874f75106d3f600f00702212b02b32d2a22e94948fa49090c07810c19d02902a16c7427391033783656a53997100631b61284780220000120026b169906502c74172c38d029000, 0x26a27c2fc32132c8343860526e738e6c40883760080007e78288296a137c2b50053003426c73272992de6360050003423000897d000800539137c6de8f569a3b435635d6cf00500071c00500500001e01c01801300e00201200900a2e300d3d8, 0x2fc3bc81132141810236b32c0be1dc8343860526e738e2af12152700a0007fc7fb43f70d82c0fd00a00001c00e01300200900d3d88844110c584900f00724b00a69a2e336202225a6a12257f70053bc8117fc12b70d41836b7fb0be1dc200204, 0x1d6cf01d00001e01201801c01300e00200d3d88844110c50080332cd78b02776c00b16f89101145b40301675928845f8e28d93a574514e88d0d800984900f00725a6a12257f70fd7fc2de32725f7fb20a20000a20483a26a69a2e327c362292, 0x84900f3d80c534530700876c00b0332cd16f27d0070bf0090b849007f7f272071135c04b02900000e0120180130020bf2e38fa69a3203624943a56fe26f6cf3710fe74205b34e04806002200000201c01301800e2e369a88441184900f3d835d, 0xc500700876c00b0332cd16f00a0bf0094940782e38fa69a29278b02789104f32036201145b40301675928845f8e28d93173a50d874514e88d87b4348da3fe0296fe6cf37182d74205b04806002900001201801301c00e00236500a00d884411, 0x76c00b0332cd16f00a0bf00949436534530727d07869a29278b02789101145b40301675928845f8e28d93173a50d874514e88d87b4348da3fe04f0290220b849007f7f20a17206b037802900001e01c00e01201801300200d88441184900f3d8, 0x78b02789101145b40301675928845f8e28d93173a50d874514e88d87b4348da3fe04f27d30734501d0220290b84906a507f02a7207113783927420220000023717f27f316c02a00001e01201801301c00e00200d88441184900f3d80c5007008, 0x94940782e38fa69a78b02789131701145b4037592883a50d874514e88d87b0164348da7427393a23650f590411209d02900001e01801301c01200e00200d88441184900f3d80c500700876c00b0332cd16f00a0bf0094940782e38fa69a292, 0x3203628d902a02b36574124939f8f193102200001200269a2cd6a53c902b04272673b7204e637b54070f02b00037839902b02b00039237171002b00001e01801301c00e00201202200d88441184900f3d80c500700876c00b0332cd16f00a0bf, 0x6fe02200000201e01c00e01801301200d3d888441100876c00b0332cd16f87b84900f0c500700a0bf00949407878b02789131701145b4037592883a50d874514e88d0164348da8f40142e345f0ee7b88e20bb4352600292814e10228fa04f69a, 0x16f00a0bf0092e38fa0220656996b169a3624946fe0b849002971774137b27d30734501d71607f0af39e01d00000236c39f38d7166af09102900001201801301c00e00d88441184900f3d80c500700876c00b0332cd16f00a0bf029022371490, 0x39630439a2c072660c08d1684da02a00001801300235d3623fe36b38b93008837b1a53727065656da4bd06002a00001200236c39f09713338d3986af09111949802900001201801301c00e00200d88441184900f3d80c500700876c00b0332cd, 0x28845f8e23a50d802789187b0ee0bb4358d931774514e88d4348da04f00901469a2e34943623208fa0782600226b169906501d0802657f24dd49002974127d30734502a01100000e00201226f08069a2923622e33ed3172cd1f302a6af6a3661, 0x1c01201301800e00700d8843d884941100f0c500900b00876c0332cd16f00a0bf0110da07583a6a670d35635d6cf00800001e01801301c00201200e00d88441184900f3d80c500700876c00b0332cd16f00a0bf01145b4037b801678b759, 0x39872c90438493071337a00d00000200871f8f500736235d7147073ac72c3841f371338d3793c493036b00d0000080074068f526f71f3b47ea81e35d70d00b00001301c8c98d60e600a00002400900900001301201c186411842884895032009, 0x1600000e01e01801301245b4330363513d878e78b16f44241d1fe0d77964033a53d243401d0000122cd2ca03363d2bc0160000027137069340110000027f700b0080076fe8f526f32b71f7ea7d43f04627d93527dd7de00d0156a06ac35c3ac, 0x4907070220153623563498fa71401672c69837d34e7118347f200d0000027074b734971401135c01672c37d7117377f239c3866a371939e02200001301c00e3903846970017aa84941100c3d800f30f3070c582f83a34501601d76c9092bc63d, 0x70720471401126a27c2fc32132c42437d3867370be74039c28036870a6d637900b00000200b0080077f700d3b48f52808fa3ca8304906cd6c636e6a26ae3a13956db01139038272c6cb37d3797117197f238600d0000027f700b00800700d830, 0x1c00e0126a17fc7fb25a20020426a27c2fc32122500b00800770732c4243860be70c2803bb0776d67aa84941100c3d800f0c500d0050fd76c03301d2cd00500001173737939c70a00d00000200800700b00d7fc3cc7fb25a6a12258302007ea, 0x76c2a290c01600001200e2cd2a703390c01500001c00e00f34530727d03e00d00000201301c00e00b69a0080077fc3617fb3ad00500d2806cd0777aa8494113d812b2de00f0c525f20a32700500000200b69a0083b41dc35d6d600d000002013, 0x6c60777aa84941100c3d800f2e90c532d00d02201501d76c2a290c00d0006c46cb38202200000201301c00e0057f700b69a0080076ff8fa3b43628f135d71f10149039e3c46a336539a7f20017167aa84941100c3d800f2e90c532d00d01501d, 0x1c00e0130180020123d80c578b02744204f14c00f34530701436e24b90c43301d15a23e8471fe0d73184401045ed3a544a7b829c05d0d840356286476518817f1b166a01500000201301c00e0057f700b69a00800701635636e3b48f52806cd, 0x6a26bf36e69a0344900b800d70778b02744214c04f28c01576c01d87b27d2d928807f2631ce3a50113be0d83793bb86471972c03c0953903841ea4d60886a42570163a062f02423f01500001c6922061ef0f65da1480240006eb671393016000, 0x74930700c69a03400d7070158ed0352cd43303374c90c74d15a23e0c85ed05105d02156274f17f4bd7515eb06d2f43f65801aa01500000e01c0130180020120057f70086cd00b0074943b407741184900f7aa3d80c534530701400c6ff3686ae, 0x2cd43303003384735128c74c74d0c805102161f74f75106d3f607a01f19240302f0d701945b2ce3d272c44844a3901b22e22fd4f76880c001600001c01e00e0120020130180057f70086cd00b0074943b407741184900f7aa3d80c5345840747, 0xf78b02744204f28c14c0146bf36e74c24b74d43301d0c88471fe0d73183e04401043a544a61f7b829c0d840386476519201972c3901232b366a4f717f02400001c01e01200e0020180134118407477497aa3d80c584900f00c6bf36e8ed035, 0x74943b407741184900f7aa3d80c534584074774930700c6ff3686ae6a269a0340b800d7070151770e001678b02744214c31702476c01d87b27d28807f3a50113be0d83793bb60b72c1ce12351d4f714301500001c00e0120020180133d80c5, 0x150c47f741100f7aa3d80c534584074774930700c0b86ff00d70701678b02402778f76c03344279145b01d74514c43c87b27d28879407f3a57950110d81c67482ed7983ed13a0bb74a0ee3b301600001200e00201801301c0057f70086cd00b, 0x4110c578b02744214c0157f784900f34530700c69a0340b800d78f76c03379145b01d74543c87b27d28879407f3a57950110d81c67482ed7983ed13a0bb74a0ee3b302400001e01c00e0020180120130086cd00b0070054943b407784969a034, 0x69a0070340086cd0054943b407741184900f0161770150c41e97f77aa3d80c534500c00d70778b02744214c02424b2bc15a43301d5950d73e00453a551d0d812311f72c02400001e01c00e0020180120130086cd00b0070054943b40777aa3d8, 0x7070057f700b69a0070346cd4943b40778407aa84941100c7473d800f0c57493450151e90c40161778880248ed0352cd43303374c2bc15a74d5950c804514805151d02117311c11f61f4eb7040290150006bd19002900000e01c01301800200b, 0x3b436207800800d7078ed0352cd43303003384735132074c74d0c805102110c74f75106d3f607a19d01f40302c02f0d745b2ce16b72c7043d279c44844a3901b22d72fd56c1f767a0291010c01164f701600001e00e01801c01301200200800d, 0x30700c3d801436200d00800774c24b2bc74d43301d0c88471fe0d73183e04401043a544a7b82920d840366186476539e0171013790113001702b563c01700001c01e01200e0020180130057f788484900f34584074774900c3d800b69a015280, 0xd0057f70080078843d884900c00f34501678b02744204f32001776c03301d29201f01137910139e2c066101100000200e3d40fe01f00001c01301801200e0020152803b400b69a01678b02744204f32014c0057f788484900f345840747749, 0x1300e00201200b69a0152803b436200800d7070057f70112367aa1f80321da0018cd22a3f23e74423452d71fc06986d02f3d23b11a34003201f710137972070638407070c3983654907f201100000200e01c01301801200b69a0152803b4362, 0x3201f71012eb1a62e33a985d1da22a2334091544142100782ce1c83b101100d7070073901b208d9343844b257d3d417022704301b2f34c765302300300000a00900201100800d7070057f77200037064903847f26cd70c36500300001e01c018, 0x3a985d0547577610b53b63d21871da22a2334091544142203e511f92401500000901801301e01200a00201c00e1f83f27aa0010032367570324420547613e706986d0b53b602f3d21fc1a34001878d00080057f700b69a2803b43628cd3452d7, 0x1201e01301c00a7aa1f83e706986d02f3d278886645075d0057f78cd3453f21da22a22b23601100800d7070072803b400372c0158ee0062c501a90493000300000901801301e00e01c0127297aa1f83e73f21fc23603244206986d02f1a3400, 0x1100800d7070057f700702236f36b3c46a336539c2a86cc6ec7f249032b71f7d435c3f046f4627de7d97dd35201100000200a00901100800d7070050076cd6ff02236e01500001c00500b0080077aa0036cd4940773b400300000900e018002, 0x24b74d4330c878e05102103974f3f675106d00500001301c00900200e01200a0080070057f700d0038843d884900c00f0112707141700fe01576c03301d2cd00300000e01301c8848493003d82b502501500000a00900200b69a0152803b4362, 0x2787b89127879514c31704f2e46037482883202552627983a576013a0d874a8643b36150ee0bb00d00001c00900e00a01e01200201801300b69a0086cd2803b436270c00336574139f6af6a370738d7263960018407477497aa3d800c84974c, 0xf00576c03300d2cd93001d4900bf00500000200a00900e01c01301801200700370d00b69a0086cd2803b436270c36574139f6af6a370738d72639600184900f1702703007aa3d801400c39b71282d2e378f76c03379145b2cd43c78b01d794, 0xb69a0080076cd70c2803653b41dc74136239f6a30058f135d39a71f0010684907aa84912b00f0bf00500000201301c00901200a00e00b69a0086cd2803b436270c00336574139f6af6a336c1dc00724970738d7260913960017aa84900c3d8, 0xb69a0080072a67f74900113654946c63b43866bf72c38d0200151060150007416a438638472c01500000200500300b0087397417f239f70871639237a72703737d72c01100000200b69a0088f571f3b435d00d00000201301c00900a00e003, 0x14c78b2883a50d800c0143b61c624b76c45b78f79143c79479574879813a74a3b30ee85400d01573c0072a67f704f8648d914e88d03369a0083622e349491035d3208fa0421013c43a238708801600001c00a00e00901200284900f00c005003, 0x13a74a3b30ee8542a601573c0163b42808fa6c636e02237a35f71901701a36703739d0916af01500000500300b73b73139901a00000901c00200e00a00f3d40ef01700001e01800e01c00901300a01200200b0038843d88ed84900f87b1e0442, 0x36e02237a35f71903739d3670916af0160000020080113656c638d38672c01100001c01301801200a00e00900288484900f00c3d801400d00500300b69a00800724b87b8ed78f76c1e03b678b79145b44243c14c7942887953a57480d81c6798, 0x1e0120096bf4b73a278e00c02f0d913910679248e86408f42248b0aa5ec2662574d301700000200b69a00800791035d38771901600000200d7f749000b69a0080070110163b436249435d3c410139d01100000200500b69a0080072808fa6c6, 0x73b4330363518473d878e88484900f00d32d2e900c01400569a00800773c01a3993a23d430017070b6a40884b76af0163b42806bf8fa28c6c636e6843903820222e22d072c0173d23e93db61f7960d775726e67d0d20b90f83f601900d00000a, 0x300b69a00700d7aa00107739c3b43624676a372c7263996b183439f74100d00001300200500300b69a00800701512b01174173b00d3656ff6c636e38602272c39038408870b37500d00000901200e00201e01c01300a01800300b01512b011, 0x300000200700300d70d3d400870771b00b38d72c38622500537d7083ac7de7dd3527d94623f02494900110110007d432b01100000200800d70700371b09c00500b69a00774173b36538672c3900883a23753a00226f936e00b00001c002005, 0x34800d00000700d0057d300d00000531c00d00000800740600b00000700282c0080000077fb0070000057fc0070000036fc00500000200700800300500d70d70771b3d400b38d72c37d3ac3867087de2257dd3527d94623f00117fc31c7fb7d3, 0x7aa84912b00f0bf0160003b47fc7fb31c7d33484b736281e3643a424c3bf01083601000000300272c6c26d938d10712501401500001c0130050280117aa01400000501301c88412b84901101100000901c00e00800a0050072a600f01100000d, 0x22a3f23e70268ec8ee9141fc40b4443fe15407385d18c41400600001300201c7fc7fb01703f8d68848cd20f22732717016101700001301c00e7aa8494113d812b00f0c50fd01700000201301c00900a00800e0053cc3867273a26af0100530e1, 0x2f2531663d21a33e33b68ec8ee40040918744415485d4149213b40108f16a339a01600000200500d00300901c00800a01e01300e0180123643cc39f01673969a7273a26af0103580e101735f72f6d410780c36c0112367aa1f80321da0063e5, 0x176122a78d86d1fc44202f2533d21a33b64001872333a940985d1544140190100049218ee01a0006af6a339601900000e01c01801e01301200a0090050080112367aa1f80321da4427883e50017618cd22a3f23e78660541fc06945086d75d, 0x36400601670d01a05f27825f84901b00600000901c00e00500a00d00835b00f01b00000201c00e01300800501200a3cc69a01601a03f1f800c3d803176c03301d2cd01a00001c00e01800800900500a01201e0133f23e78493170540694333e5, 0xa00800200e01301801239f37b70a39b03f88405f7618cd22a3f23e722720f3271701fc0695d286d0f402f1c81bf1a83b14b408401600001c00839f0110147aa3710014673b405371635e3766af01400000201800d00900500801c39f3cc69a, 0x39062d0886e43b401046904036e36a6a335c39b6ca01400000200301301c00901200500e00d00800a3cc69a36401500672674238d72701470d70712571872009537b6d436e0167aa84900c3d803100f76c0330fd01d2cd00600001e00d01c005, 0x1204bd4fe00600000200301301c00901200500e00d00800a3643cc00673b74169a70d71a01470738672c3900886e43a23a036e3586f936a0190017aa84900c3d803100f76c0330fd01d2cd01500000300a00900500200869a37872738672c6c2, 0xd00700e00901c00a00500301201e0080130180023cc69a36400674173b0150170112367aa1f82161da20f7883e57618cd22a0533f23e786632732d3b41fc0694502e38f191035d09a86d75d3e85cc7271666f50f43a28ee1c508813512e501, 0x800a36470d7aa84900c3d803100f76c0330fd01d2cd00c00000800500236400671b0153cc73c69a3a237872070662d4e63b436201500000800500d3cc36400673c73b01501771b71a3780150000080053643cc73b00673c731732399015000, 0x18a39900400000800500300e01800a01e0130123cc36400673c71b0157423716c93c900c3e503f88405f76122a3f23e72360320541fc06944286d02f2533d21a33b64001870043e33a98ee40985d15407341400400001301c00901200500e00d, 0x3e706986d02f3d23f21fc2360324421a34000541da7612533b61877578cd78886645075d1663e325042222a1c800183069a0173b48368f12d73bc03b19300100000422500600000500d01c0020083cc36469a00673c0040170117327aa077001, 0x500d01e01c00701201300600400800a00300e0170112367aa1f80328cd3f23e744232d1fc06986d02f1a340000107705370c74073262d36834730b39e6d337a2ec69400100000d00700200500a00901e01201c01301800800e0040117aa1f8, 0x3bb6ee6ef1eb39b01300000362d35e6d401200000200f0040018113bc42441801100000100200e32c00f00000e32100e00000e2fc00e00000e27c00e00000e00d26a00e00000e00720400e00000e00720000e00000425a00e00000170d00c000, 0x700d00100600f0040020080030114b70134067ea01270771438637d92374069f3683581eb00d00000d0040080114b73a48fd0137ea35e41601270a36e3586ab39c39a6f201200000600800400100f00200369a35801270738671b70c3ad, 0x900000800936b00900000b00c01001201400b00000601301101401400000f00200170701300001100f00638600f00000a73b01200000a00171a0100000090048fd00a00000500481100900001100500d00900a00801000500000d0040be011, 0x43bc00400000d3b400900001100d00e00700600242b0060000010096cb0010000010096c400300000900b00c00100300f00100000f01310700f0000036f600300000172000100000c01337600c00000f00d69900c00001337b00b00000b009, 0x10020030010000036c300300000600900835600300000200338e00200000100400100000a0091f3004000002001003381001000003001002002000007002006009004839002000005]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 666115 453408 autsM_0 autsA_0 autsB_0 specs_0 [] 12 12 4095 63 3875 101 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 453408 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
