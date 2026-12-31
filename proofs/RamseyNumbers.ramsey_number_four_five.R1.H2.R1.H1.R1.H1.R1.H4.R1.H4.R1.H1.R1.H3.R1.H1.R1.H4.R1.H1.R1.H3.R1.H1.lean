import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 1581345) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 842400) = true := by decide
private def ptags_0 : List Nat := [0x3904b0006504b0003304b0001b04b, 0x7804b0007404b0006a04b0006904b, 0x4d0630001d0630000f0630006e34b, 0xc01728b0006c0630005c0630003c063, 0x514710004947101803538b1801738b, 0x4da710005d67100051671000496710, 0x5de7100049e7100049c710005da710, 0x526710005a471000564710005e2710, 0x5aa710005e871000568710005a6710, 0x5d6810005168100049681000494810, 0x5e2810005e0810005de8100049c810, 0x5a681000526810005a481000564810, 0x5ea810005aa810005e881000568810, 0x5da9100055a910005d6910005d4910, 0x5a491000564910005e2910004de910, 0x5e891000568910005a691000526910, 0x564a1000556a1000496a10005aa910, 0x564b10005e8a10005a6a10005a4a10, 0x55ac100049ac10005e8b10005a4b10, 0x5e8c1000568c10005a6c10005dac10, 0x5e8d1000568d10005a6d1000564d10, 0x564f10005e8e10005a4e1000564e10, 0x5a50100056501000568f10005a4f10, 0x5ab210005e901000569010005a7010, 0x4566180049461800454618005eb410, 0x4606180045e6180045c6180045a618, 0x526618005a461800564618005e2618, 0x5aa618005e861800568618005a6618, 0x55a818004d681800496818005ea618, 0x4e0818004de818004dc8180045c818, 0x526818005a481800564818005e2818, 0x5aa818005e881800568818005a6818, 0x4d69180045691800554918005ea818, 0x45c9180055a9180045a91800458918, 0x564918005e2918004609180045e918, 0x568918005a691800526918005a4918, 0x456a18005ea918005aa918005e8918, 0x5a6a18005a4a18004d6a1800496a18, 0x5a6c180055ac1800526b18005aaa18, 0x5a6d180045ed18005aac1800568c18, 0x460f18005a6e1800460e18005aad18, 0x5ab018005a7018005a5018005a6f18, 0x49652000514520005eb418005ab218, 0x45a520005d652000516520004d6520, 0x4605200049c520005da520004da520, 0x5e2520005a0520004e0520004a0520, 0x5a652000526520005a452000564520, 0x5ea520005aa520005e852000568520, 0x45a72000458720005d672000496720, 0x45c720005da7200059a7200049a720, 0x564720005e2720004607200045e720, 0x5e8720005a672000526720005a4720, 0x45692000454920005ea720005aa720, 0x45a9200051892000458920004d6920, 0x45c9200059a9200051a920004da920, 0x5e2920005a0920004609200045e920, 0x5a692000526920005a492000564920, 0x496a20005aa920005e892000568920, 0x5a4a2000564a20005e2a20005d6a20, 0x5e8b20005a4b20005e2b20005eaa20, 0x5e2c20005dac200055ac20005eab20, 0x5e2d200045ed20005eac20005a4c20, 0x5ead20005e8d20005a4d2000564d20, 0x5a4e2000564e20005e2e2000460e20, 0x5a4f2000564f20005e2f20005eae20, 0x5a502000565020005e3020005eaf20, 0x5d662800496628005eb420005ab220, 0x5da6280059a6280055a6280045a628, 0x5e2628005a0628004606280059e628, 0x5a662800526628005a462800564628, 0x5ea628005aa628005e862800568628, 0x5d682800496828005d482800514828, 0x4608280049c8280051a828003da828, 0x5e2828005e0828004e0828004a0828, 0x5a682800526828005a482800564828, 0x5ea828005aa828005e882800568828, 0x5a4a2800564a28005e2a28005d6a28, 0x5a4b2800564b28005e2b28005a6a28, 0x5a6c28005a4c280055ac28005e8b28, 0x5a6d28005a4d28005e2d2800568c28, 0x564e28005e2e28004a0e2800568d28, 0x5e2f28004e0f28004a0f28005a4e28, 0x565028005e3028005a6f28005a4f28, 0x5eb428005ab228005a7028005a5028, 0x5d67300059673000516730004d4730, 0x45a7300059873000518730004d8730, 0x45e7300045c7300059a730004da730, 0x5a473000564730005e273000460730, 0x5e873000568730005a673000526730, 0x5e2a30005d6a30005ea730005aa730, 0x5eaa30005e8a30005a4a3000564a30, 0x5e8b30005a4b3000564b30005e2b30, 0x5e2c300055ac300045ac30005eab30, 0x5e2d300045ed30005eac30005e8c30, 0x460e30005ead30005e8d3000564d30, 0x564f30005e2f3000460f30005e2e30, 0x5ab230005a503000565030005e3030, 0x564a38005e2a3800596a38005eb430, 0x5eaa38005e8a38005a6a38005a4a38, 0x5eab38005e8b38005a4b38005e2b38, 0x45cc38005dac380055ac380045ac38, 0x5a6c38005a4c38005e2c38005dcc38, 0x5a4d3800564d38005e2d380045ed38, 0x460e38005ead38005e8d38005a6d38, 0x5e8e38005a4e3800564e38005e2e38, 0x5a4f38005e2f3800460f38005eae38, 0x565038005e3038005aaf38005a6f38, 0x5ab238005eb038005a7038005a5038, 0x5e8a4000564a40005d6a40005eb438, 0x5e8b4000526b4000564b40005e2b40, 0x568c4000526c400055ac400049ac40, 0x564d40005e2d40005ded40005e8c40, 0x5e2e40004a0e40005e8d4000568d40, 0x5e2f4000520f40004e0f40005e8e40, 0x565040005e304000568f4000564f40, 0x5ab240005e90400056904000527040, 0x5a6a48005e2a4800556a48005eb440, 0x5aab48005e8b48005e2b48005e8a48, 0x45cc480055ac48004dac480045ac48, 0x5aac48005e8c48005a6c48005e2c48, 0x5e8d48005e2d480051ed480045ed48, 0x5a6e48005e2e4800460e48005aad48, 0x5aaf48005e2f4800460f48005e8e48, 0x5ab248005a7048005a5048005e3048, 0x5a4b5000564b50005e2b50005eb448, 0x5e8b5000568b50005a6b5000526b50, 0x5eb450005ab250005eab50005aab50, 0x564d60005e2d60005eb458005ab258, 0x568d60005a6d6000526d60005a4d60, 0x5e2e60005ead60005aad60005e8d60, 0x5a6e6000526e60005a4e6000564e60, 0x5eae60005aae60005e8e6000568e60, 0x564f68005e2f68005eb460005ab260, 0x568f68005a6f6800526f68005a4f68, 0x5ab268005eaf68005aaf68005e8f68, 0x5a507000565070005e3070005eb468, 0x5e907000569070005a707000527070, 0x5eb470005ab270005eb070005ab070, 0x527078005a507800565078005e3078, 0x5eb078005ab07800569078005a7078, 0x5eb480005ab280005eb478005ab278, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xbd862010bcc62010bc862010b446201, 0xb1882010a9882010a18820109988201, 0xbd882010bcc82010bc882010b988201, 0xb44a2010ac4a2010a44a2010944a201, 0xbd8a2010bcca2010bc8a2010a48a201, 0xb44c2010ac4c2010a44c2010944c201, 0x9ca22010bd8c2010bccc2010bc8c201, 0xbce42010b5222010ace22010a4a2201, 0xacc83010bc883010a48830109c88301, 0xa1ca301099ca3010bd883010bcc8301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xa44e3010bd8a3010bcca3010bc8a301, 0xbc8e3010a48e30109c8e3010ac4e301, 0xbd8e3010b50e3010bcce3010acce301, 0xb5223010ace23010a4a230109ca2301, 0xa20c40109a0c4010920c4010bce4301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbccc4010accc4010bc8c4010a48c401, 0xacd04010a49040109c904010bd8c401, 0xbce44010bd904010b5104010bcd0401, 0xa24e50109a4e5010924e50108a4e501, 0xac4e5010ba4e5010b24e5010aa4e501, 0xbcce5010acce5010bc8e5010a48e501, 0xac525010a4525010bd8e5010b50e501, 0xbc925010a49250109c925010b452501, 0xbd925010b5125010bcd25010acd2501, 0xb5225010ace25010a4a250109ca2501, 0x9a506010925060108a506010bce4501, 0xba506010b2506010aa506010a250601, 0xa49060109c906010ac506010a450601, 0xb5106010bcd06010acd06010bc90601, 0xa49260109c926010b4526010bd90601, 0xb5126010bcd26010acd26010bc92601, 0xace26010a4a260109ca26010bd92601, 0x9a50701092507010bce46010b522601, 0xba507010b2507010aa507010a250701, 0xbcd07010acd07010a49070109c90701, 0xac527010a4527010bd907010b510701, 0xbc927010a49270109c927010b452701, 0xbd927010b5127010bcd27010acd2701, 0xbce47010b5227010ace27010a4a2701, 0xa49280109c928010ac528010a452801, 0xb5128010bcd28010acd28010bc92801, 0xace28010a4a280109ca28010bd92801, 0xa4a290109ca29010bce48010b522801, 0x82883110bce49010b5229010ace2901, 0x830a31106a8a3110628a31108308311, 0xac143110a41431108b1431108314311, 0xbb9a3110bbd83110bc1631108b16311, 0x82cc41107acc411072cc4110828c411, 0xb3544110ab544110735441107b8c411, 0xac144110abd44110b3944110ab94411, 0xab964110ab56411073564110ab16411, 0xb3d84110b4164110ac164110abd6411, 0x8b145110b41a4110ac1a4110ac18411, 0x8c1a51108b165110ac145110a3d4511, 0xa3144190ac166110ac146110a414611, 0x7b164190a4144190835441907354419, 0xbbd841907b964190835641907356419, 0xbc1a4190bb9a4190939a4190a418419, 0x7ace519062ce51906a8e5190628e519, 0x834e5190734e5190830e519082ce519, 0xa354519073545190a31451908314519, 0xbbdc5190bc1a5190a4185190a414519, 0x7b167190a3947190a31471907b14719, 0xbb9a719083567190735671908316719, 0x7a906210bbdc7190bc1a7190a41a719, 0x7ad0621072d062106ad062108290621, 0x73506210831062107b10621082d0621, 0x8316621083546210735462108350621, 0xbc1862107b966210835662107356621, 0x8356821093dc6210bc1a6210bb9a621, 0x72d272906ad2729082927290ab56821, 0x735272908312729082d272907ad2729, 0x83547290ab1472907b9272908352729, 0xb4147290ac147290abd47290ab94729, 0xab5672908356729073567290ab16729, 0xac167290abd67290ab9672907b96729, 0xac1a7290b39a7290ac187290abd8729, 0xbc1a92907b969290835692908354929, 0x82d283107ad2831072d2831062d2831, 0xab948310ab548310ab1483107352831, 0xac168310b3d68310ab968310ab56831, 0x7b149310b41a8310ac1a8310b3d8831, 0x7b16931083549310735493108314931, 0x7b96931083569310735693108316931, 0x6a928390941a9310941893109416931, 0x8312839082d2839072d283906ad2839, 0x7b968390ab9483907b9283907352839, 0x73549390a314939083149390ac1a839, 0xa3d493907b949390a35493908354939, 0x835693907356939083169390ac14939, 0xbb9a9390bc189390bbd893907b96939, 0xab549410ab149410bbdc9390bc1a939, 0xab569410ab169410bc149410ac14941, 0xac169410abd69410ab9694107b96941, 0xac1a9410ac189410bbd89410bc16941, 0x5a90200052902000429020003a902, 0x431020003b1020006a90200062902, 0x6b102000631020005b10200053102, 0x639020005b9020005390200043902, 0x421820003a1820006e1020006c102, 0x621820005a182000521820004a182, 0x5b18200053182000431820006a182, 0x639820005b9820006b18200063182, 0x6e182000651820005c98200054182, 0x62a020005aa0200052a0200042a02, 0x6c202000542020004c2020006aa02, 0x542820006e202000652020005ca02, 0x4c3020006e282000652820006c282, 0x6e302000653020006c30200054302, 0x653820005cb82000543820004c382, 0x5a90a0005290a0004290a0003a90a, 0x4310a0003b10a0006a90a0006290a, 0x6310a0005b10a0005310a0004b10a, 0x5b90a0005390a0004390a0006b10a, 0x5c90a0006c10a0005410a0006390a, 0x4218a0003a18a0006e10a0006510a, 0x6218a0005a18a0005218a0004a18a, 0x5318a0004b18a0004318a0006a18a, 0x4c18a0006b18a0006318a0005b18a, 0x6e18a0006518a0005c98a0005418a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x6520a0005ca0a0006c20a0005420a, 0x6528a0005ca8a0006c28a0006e20a, 0x5cb0a0006c30a0005430a0006e28a, 0x5cb8a0005438a0006e30a0006530a, 0x63a920005ba9200043a920006538a, 0x43b120006e292000652920006c292, 0x543120004c31200063b120005bb12, 0x6e312000653120006cb120006c312, 0x653920005cb92000543920004c392, 0x5ba1a00053a1a00043a1a0006cc12, 0x6c21a0005421a0004c21a00063a1a, 0x6e21a0006521a0006ca1a0005ca1a, 0x4c31a00063b1a0005bb1a00043b1a, 0x6e31a0006531a0006c31a0005431a, 0x6539a0005cb9a0005439a0004c39a, 0x5caa20006c2a20004c2a20006cc1a, 0x543a20006e2a2000652a20006caa2, 0x543aa0006cc22000653a20005cba2, 0x543b20006cc2a000653aa0005cbaa, 0xc000000040006cc32000653b2, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1c4000001bc000001b4000001ac, 0x1f4000001dc000001d4000001cc, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x68400000674000005fc000005ec, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x8b4000008a40000089c00000894, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xa6400000a5c00000a5400000a44, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xb2400000b0c00000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xcfc00000cec00000cdc00000cd4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0x100400000ffc00000ff400000fa4, 0x102c000010240000101c00001014, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x110c00001104000010b4000010a4, 0x112c000011240000111c00001114, 0x116c00001164000011540000113c, 0x11940000118c0000118400001174, 0x11bc000011b4000011a40000119c, 0x121c000011f4000011e4000011cc, 0x12440000123c0000123400001224, 0x129c0000127c000012640000124c, 0x143c00001324000012bc000012b4, 0x14a4000014840000146c00001454, 0x15540000154c00001544000014ac, 0x15840000157c000015640000155c, 0x15b4000015ac000015a400001594, 0x15fc000015dc000015cc000015bc, 0x16640000165c0000161c0000160c, 0x16a40000168c000016740000166c, 0x1764000016e4000016dc000016bc, 0x17b40000179c000017840000176c, 0x17fc000017ec000017dc000017cc, 0x18840000187c0000182400001814, 0x18c4000018ac000018940000188c, 0x1984000018ec000018e4000018d4, 0x19ac000019a4000019940000198c, 0x19e4000019d4000019bc000019b4, 0x1aa400001a1400001a04000019ec, 0x1afc00001ae400001acc00001abc, 0x22240000220c00001b2400001b14, 0x227c0000226c0000225400002244, 0x2354000023340000231c00002314, 0x237400002364]
private def c_0_0 : List Nat := [0x4d09a0001d00669305e0ba51d5f8000be22ea12be8001163811dd7c0011fd682f65de74070293522a1c67ad95b459067284af60023faf21704a17b29150e741498cf5b2b68b20ce509288002f25ea741790008ff2891ac7f, 0x56ea18360e21789954707a0680023f9d150842abf8814804c05c2a956046160033100922bf8008fe8e440a402602e251a53afe0023faee3a2ad0980b84daaa651d7d4a49a0112680009b1572b02315f9432d95803445e06c, 0x9480d00025b30b60165d81000614c22cdb000001882d4c35fc004909692f46581d9455f80024d4761a6510003a27417b2680011fd772b45a0be5794a29468f2bd9300f2aa5298344775f13457d5f75fd572b02c24613657e, 0x6298d30860b040013102fb024512925325b608004a3968452bf8008fea1d5c0e097a0023fc909472d00eca21700b0004d697a0741603a5a80740047f5f2b41770343a29a17b2ef1c0a4543a9319eb6abf57fb025788a4a5, 0x54d61c00021360b7ac300056eb4cb2d8500160c1106105e9b03e07f48f6100047f5f20d2bfab65a45988e2a925760ac18220c20bd3607c48491ebe07f5a8908002634c2182c1800b0294c8a5820007465ed7fb055fc00582, 0x5324c0980002a0ab95814fb120023faf90695fd5b2d24852f4975844c40bd31a6147a9481807c0fe2e140a69b0a0f2c358836258d3d24a19c908002b65a4a86c3a9d29eaa51f0bc1529aac40002bea28662391529a85e0ba, 0xb1294ec55830c36280047f5f2380160b894929465ad42609081a253b1560c110600489916c830b140023faf91c00b05c4a494a32d6a1304a760c112a9478bed210344a84b17aad90f26c12427811b6155bac6231628002d2, 0xb181f6c60008febce684d70f733d3ec809b133a40ccc90721e42d8c0016048a58b0011fd7c82c4c49081a2a94a76091f4bd250bcd7acd03a00c0964cf56c8fc3e87b0e09f52e48099d2066648390f216c10008febe4160b8, 0x4408170d8f0011fe5aa5cb1cbd65bcb648a1b53fa7d1536380047f25e7411faf30fa2025ba7f96d638005830c36340047f5f20b1210344c560ac4d8b97a4a17acd09af630184cf48b2026c4ce90333241c8790b608002f5, 0xb00b195b58e4b84611fd8c0d72dd20cb696a000198245b36380058a5f20b2c158d49b60d21034b124725c11458cadac70330c0992c7ad9048086c811c0016401fad105e0c56bd90000b497083107ab46c80005f20b2c1583, 0x3600912e16252e4611f86b0da9da5b8005b2a681992f4b8aa48c58f000b95739b09700023f96649a9746595f5cb2dc0047f56cb48b324d4ba32cafae596c0023fd825f20b2c191c53208954d8ab1a935210349704525aa59, 0x4789149458c5720011dca20f2ae55c8008ff6297c82cb056351dcb54795f2514d89ae1e65b2d496a0023faf905960ac6cb54795f17dd8a49d60c8e29904490a5b4b7b1c389284b60011fe5b57e96eb1a5c0cb49a5792cd8f, 0x23920a5aa440dd2d88e0004fca0054cb60009095ccb50011fe40ab90011fe4024200094c8caae56053c8e0008febe41a02c48562ac1583b1a9348e2990452d43001e5ac0b55b1852ccae56a57c478452c02cb068000162b9, 0x19a99ec78005b4b66c158a0011febf259b0096d3026105f2dc18ab607f35d71cd8042b5ec10008feb46bf1664b60c4122b65c61066c0008ff5f9302613620816bcd700096c1884156d2dc0025b238b2d669842380025a25b, 0x11fc17afa042589418cfb20745342935e2382c88002c4a0c67a3a57c594c20702a0b496726d0c26151cac417a38544d90000a0d5f0cf4749303826d2a046d2c1500011fc189d125a9a17b23e5e21f83d0e04ee9f94988b, 0x5eadd342d72a00841924c52233ca8000042540b125f49833d481091cea39642b723445d2c2b12545400047f5a2a617d2e305f63ec8ad79706c0b2ae850b5f8658d19b01841925b50e57a6c0008ff2e065a4d4a1360af4d8, 0x56c54068824498540004904788d4700b8196a6d1a8008ff3615bac85a2a617d2e305f63d7b5911c0ae0c291a57cab08b92a563644002d105ebda6c2b7590a617d2e3b1ea1cc2a8556c5425c0d1498084172d8b0457ac8800, 0x5002a6c500096960430259b00982c1833060ad97b03f083360a82d7041360004b40c0966c0260b060881258a3a0ad81f8412a1360002d1530be97182fb1ebd26c2c8b220c8972400fe1e6482744fca011a8a949a910c2a85, 0xdb64960593000a6d201850e2ad53f8914fca02c92c05b564cc21654b0af1692990c04a52b071000b016d11b2caa66c98000fa1ed7b5920011fd7c8345375f248240b149112c2a2b1f6440006004899170821b1e0005527e, 0x4ae4ac378008febe41a29baf9242c1a4d4801c5632b6b261bd3f2801529fc36d9250cb6ac7a58b2808aca9b022eb594f2a92521bc0058304418536298476246ca800068a657094f19ea794a0cdb280015a8914fca0054a7f, 0x5e4ad2b8710011fec8af9068a6ebe49048162922583532b84a786f4acac41006049e9405e06f0011fd7c8345375f248240b1491037ad23a2a64a792f4acb64305944a01bc0047f5f20d14dd7c92160c378315dcb4817d95, 0x921629225830de08acad910e2a01688910de0023faf9068a6ebe490481629225834fe934115950e3646c72584a16480f24e4ac2eac88005aca78168ba49d648002ee56c1f4c2ac05b2596c88009200d12058a48960c18aee, 0x2c893d420ce0e20023f86fafd60c38ad2062a641a58e4b163c19ad9b1e000a792f4acac56c86005a9416b0bc19aa52c70008fe1bebf58349a0d0114b82cc579632b60636392c25c230ac55494f0e20023f834480be54dd7c, 0x11fc1a2f94801bc7029bafc32e52ccc9481c64058a4ea1bc0047f90133a40ccf9053403487997b2000047f1c02e14d8cb3632e0388008fe0d12024d0df5f838d819456292206f0011fc37d7e49b60c38ad25c20c6c7820, 0x96c1b8362c6b2c002c906c0dcb32ca8004e49f5348a94e69a85e27d0011fc65d940011fd1e49192524e4a58d4892552dd920dc90d3a023b2600165a5a59a184c225bb24002c5244b2200178af090363c0004007a7c437c81, 0x5f20741a58db229bec9a4496c32d3ed952bc9895a2c6b30b383e2633080c160599000a1d26823064b441e84058f660000345f21bc0ed8db2291137d93b289f65b07e0f8bbacb8008fe0d17c86f03b636c8a444df64c65a7d, 0x5f21bc0ea614c765ac6a4496c0d2c8a6fb276513ed954792464949392925a4b95e4c527c1802e5dcbc95e4990d52724f49f000bd5604993081c24e28a4e69aa4f49f1752865049f0011fe4a4940011fe49c930011fecb06f, 0x68be43781db1b6452226fb276513ea6293e101552f2940b00381184e6bc8000300fa91650000b2f6597c86f03b635224b606964537d93b289f6caa3c92324a49c9492d25d772f29332724f06a0f4af17900048327a4f000, 0xd158aa929f27c002f90de076c6834b2291137d93b292d93ed952bd65acbaf256c92e4fac051a20084a735284bc5e2a95e40017c86f03b6357924bb320d2c8a444df64eca27d0da9cd3511817eaa64f800b2d65d5ad99, 0x80bed5608d0fa002ca8344debb96907d362a055087b360b5acb80015220140aee0fb658002f90de076c6c9f258bb84012f47d654000344debe43781db1a9ce4f92c5dc74097abc53294cd88715ac9a8af8bc496a50664a1, 0xde076c92f2b1a9881a4a11161a5554bd0f2bcce82ee0604b12a23fb192840028456abe43781db1a0d250d95b2c8e51f10a17b65ce807d5a0baecc88d4e299c5cca1001635312ac53410010a63b32002c6a620601f531a81, 0x4e4a05348a91768f94e929b3a001692b63625956cd9c000be43781db1a988119b14c6b8410d9b0000d17caf20de076c94a15eb65d37ac0508b65698d00466c531a615c20f0672690dab1961984b340003487997b65c002f9, 0x2c4b195a11bb3d6680059a942b001a2f95e41bc0ed925eb65d37d9c56b635312995c3664b102158c98d2a184080af161aaa02223538d9e0000d17caf20de076c94a15eb65d37d9ab36b02ce284b1b2e0b29b0b28b196b06d, 0x5f21bc0ed8d93e45d3606e4728f85f94f51aab838d9d0008fd39a6e0f20857aad0061668001842cab393749f231648002f25f21bc0e834b252857aac0b2e9becd27393e4616311b308a656716694200250ac0b356754cae1, 0x56cbc81a1d0af6bcd39d97af6002c92b63a0be43781db1a92e4f92f2588f929871b355ec40a6aaf60005e10951d668004a15e4be43781db1a9881a18597b64acd49fb3aad16392cb3ca19460bcb240023f8e0b3c000b1985, 0x689bcd8ad9360b597ad7b942be43781db1a596ce2c60da589392765a045c8c0a9560a751f011022001792f90de076c6834b24b192da4baf6bd6cd5974e727c8c57b000bd5435971a29bd6c9b1b340017c86f03b636c925b, 0x3a0b59758cc11a99c088000f365e5ed81b18002bd811b2abe43781db1a989799d05dc0c2c62544ec001792f90de076c6af50221e6cbcbdb020440057b942be43781db1a0d1379b15b26c008a861a292d1c8a90dc9dc08800, 0xaf600125a392321b93623d0469d80026fb1a988e812f4e62011ca760601f531ad10461f400273568bacb0ad1b3223540a710d82e53628f17a9d8002f25f21bc0ed8d0695ec08d954ed63137d963628e5688d20fab4177599, 0x11fe62cc50000d037af903b28408ad2532b843ed8d4c564968ad9b32085318405f6235388b94cea3c855920000d037af903b28408ad2532b843ea6f2c8585632c759d678c228c50c33884a8fb240024f8bf50c46c8c2c6, 0x5f61025f8000689c66486f5f2076c6ca1022a6537a765a4b843eaf2484ae4119642c366d31a6158cb396983c2326114b2b050d31e4148321331642c8a9892fa4448997e001212b99052fa61cbf98530260cbe0011fe604c0, 0x163c1f0410221f4002f25f21bc0ed8d022b483ed8c5e6bd4e801100004570a995a52857c86f03b6341a26f0fa9dabda7397ebd43e8000debe40ed8d9420454c8344de9d9692e10fa98ac91294e32fd68ad9b3208446a63, 0x11fc5c2a50012d25cae150f2f55c2b29429892dcbf3e3204732f94b48e01f06e5849111f4bb2372f152a5a000be97c03e3e0be65f800b0763430260902be81f0410df284004b4b0360c302609b01f417d825b40856c2e1, 0x4ba96a5c984564b311e2519741e48b2405616248baaf5640025a11cb1a9343025d4b52e566ab24789465d07922c901580be25ca105f000968472c6a4d0c09753048254b2d520256b149048b06b4dc090109604eaba2ca2b2, 0x91522e4648d91c1ed580ba50c4aa47ae80400854c27c07e0f6ca87b0012d08e58d9728f25d25a0f2902c4aaf0c091926ca45856505f25db064b88bacc0d49b4110242be9f16cad60f61ec0047f94ab08000be9684703058d, 0x4b4ae8e88335ea2f8004b42396352687b904a965aa40b142f93aa35b292854d87b0012d08e58d49a1ed52d830441c65c4a1b28a6c5f0005652d08e58d49a1812ea604b560e5cca4478945614ba0f32d6ca24690921a44489, 0x250902c50604eaac9272750001ee5a11c0c0966c0260b1b60d2b29b902ac9368222a0b465bab200053c5caa250a08419ae82c0335432b20012d08e2a5537286cf2750012d08e58db060fc1e86f4ba0003dcb42381812cd80, 0xafc985302ba2c8a6168ab223457865acc4b645c3083156293942ab617238420a6d5beb8cd80610015f9302614c8b45590cb49aa1c192ba000b95739b0042b995900036208d26a641960817326400120a5acb42396352d0be, 0x9112264548b9192364723bb289812e87bb06ac14c0cb04123d7411a0012d2c0d830c098128a592556008b2b707d2dc208111960025a11c0c09812e8be0f6966c025ab1b20a5a9284816293a86156b608308008fe18430800, 0xda9640007b9681852e25417c4608d00055eab4a78be0012d030a5c598b28c207b0012d08e58d4b41803da59b00b305f0614781e52023bb12abc8d12eafa184004b42381812c8614a36345f25a4781e5234a45852d642486, 0x90e96c00262488916500a950296c00591484ae48e2a5b1720943c832512166cc879b53324025a0016252991c0011fe6791a00128d2a0be2301ec004b40c21840011cb1a1852e07b23520a5aa594808ed5286100162922a7f, 0x9c9396ca2a25b0589568000da46137a810461ad2e82f0649d4a829811a45d622750012041eaef4ea00168c8107aab17d8113e097400061228a9543a4d25135a6ccd04c76348d0324b4bd5799d05e896e5acda90733a42ccc, 0x4e0ab56882055a001502970460f568aad0012041eaaa4e000030a630f696c8c25847f63436a624eb64434aad4ba08011ae8536a88d84811165813cab55d21c0550a912645c3cab64e0a655e929126002c6a6205e0c943cbd, 0x2c53b27687957ab68952e10011febe2cd0001ed2d89356298ec6a624e0ab4178325ecb34a82e12c4b9d74aa25b44a9380000c257aca2875d20003da5b5629ad502970da8fd1d14f1c8a7d48cb8b28b8400020046a8166800, 0xc24515292850e9c00006196b20e42cd69b334243cda235332670930001843da5b1272426b4e34b365d3787b0011febf2590001843da5b1269c1202584b328970d9499920049800901336400000c2ac48b2400d2a6d502cd, 0x45c5ea4a90e0023f81002000158a720da9cd35116174a2a430004de9003dab20466c5730212c2928672944d21b53726a2302e958c8400018537a400f6579590233625917324a0423394a2690da9b935118174ac570800, 0x4de0412c81000024d3826f4801eec6a62021651590233623417324a2c2040000611269c12058d4c49be5ac8390a1ed70c84911226431184e61b53aa814d298454c8a4728f80848753a6c53c96119c9280800053aa840fa9d, 0x12039d55c8b001635310219160c89726149407e462ab07c0f16f48b000240718349180015aa8412038c1a48b0012d83648456a238482f290e000e887c5e92100049049b635224864fa46036a7353a0024a95e4ea00049a70, 0x2000030810921246494939292543da755d365126d8d4c49125b29d25121d40a691529aa45a6b0429ba462f4060bd56983207c9841e2a622c2e94526b0007443d2f39180003d91891722c0058d4d49ba459170dc92c68930, 0xf8b617b0215444614ea9d000a75530be0d245248d8a563248a792a9269b64a0244eab694e800b2360434aa60012425a06953a0003091454a935358000c21ec084904d69bc8a2a54e093543d8d4c491243a814f42a410a7c, 0xb296794dc8b0011fe58a9d0001843d81053a24c34d970f338d5c28794298a5f8e61232051c0100001840807b921246c8d8a92560ec68604ff24d3006d928a024aa6b53a9351ad94942a6d4e8000c21b03da755372055a87f, 0x4a6471314b3479291614af960a765948d94f2a6474ab0f6a6e47a6195853d5603e078bec3d8000c204251ca4584ba51e11c91728931023064ab52e91891e0023fcaa91c0023fca691a00030ca39668f2522c295f2c14ecb2, 0x58eb240806d000184084a39492bd1e4b35852c14ecb20db636512cdb2922d6a58955e4615812eafa0400006102128e59a3c948b0a57cb053b2c93111c9161ec45a6f5c321a479184a49cc8b86d4949a45d86d000184084a3, 0x9272c400061177296550008fe5788a4a5949294002fb5a8a6d710343e01b43dae190c0fc1dc8f94c0803680017698253000530b449748f0002eec1c860002ec8e2e1000186484a39ad38d3801db2e9005d8000c24503d800, 0x999340000bbb2733c000612bd30c004b99752ed7d9f0978044e8aef05f3026083c9840005da619820005da63980001692b62cd2f0000bb4c52ec000bbb1b2e8000bb96f2e40006194b2c5204b70001853a8699228f249494, 0x4995f55bac0afc1a52448f5c4586c00004f4b8847ae20000fc1e834afc0005e0ba2544b14757d0015f1722b7048084198305ae0900003e0821bebe0004beb241f0410df5ec0012eafb360000bb9632c4000bb949358000bb, 0xb1a9803024c4be2f2be86946eadd2408f0debec1da370001854dd8d4d6b511e4a2b12abe6c2b055c042c02600c09312f8bcafa1a51bab7580920362e24d8585600000c2a6ec6a6b5a88f25158955f361582aeb06042bd824, 0x4be93650d9e4b200030810058966c6a374eb294af2405841a65249192924a4982c0016352fd7b0c09811b8005368de7182c05800030ad4536042c1d8d4d68f2c4ca255f361572b05807451bd7e05f23c110205ae8dc00061, 0x93d296784dd9e33626e4df9e73827a4e15d49826f48111abe9600005eebe271a604c20f66f0009eb3881d82d5d4ba80047f9e53700047f9bd3600047f9b92940047f9deb00000614808ed35d9e9492a14aca791aac00058d, 0x5be23cf849d49c00008af20de0d17c88b0d2aaa5e87f3a20c91eaee2572740024c4b02ea4d000b060b240d8d0215f15bac82a00cc18161044b5d750000c28f248c929272524ac9692f60e764a193126922cd99dd2766dac0, 0x4b8942a3546002484a396938c0e87194529400061020ba92602c4b3635580694792464949392925560235228962c1d8a4ff20522a4e5622f14a10922ead41892b521268005830620c4000614b1268a7a4e4da0880f150, 0x56e4bd3f00056cb48b19b194a089310205d06c0afacb2500d24ea6f2500013103d56a0bd7a2d84fc0c951a3cb224a12012800163166a7a4f8b9047aa300138d7d2f8547361200790fe9f94008d4fc002c68324c498c1f4d8, 0x58042c6a595601a648a3c92445249c9492ab011aa7e4c095d278604989605e1140001840802c4b3635580694792464949392925560235b149fc8a4b7b072057524c4b091527256562a785e01e5289b64d29854e0ec71128, 0x4c457959023362591252e619c9f8000bb0580e920114b22450000611760b01d2409444514dc8b901652661140001845dca2058988082cd560a992fcbf1cc24640a382280005d91c4d60e80002c2292427183a59a0b000061, 0x5961c64824c56408c68164494a8c0012cafa9c6480bf47ca64464900008e54808c3a204648000528b2d352ea2128e54808c3a2045658004d49cd38a67174ba8005951c28e548080596000080bc4fc931518001761848a02c, 0x4faa364bc870d92624cc9c93c2a522aef5e4240462c858839c3524b0d80005d86c0589880803e11cb21778000c327565800954aaa612ac56ea8c962b45460025ccba97730e67cd099ab0a6b4aa5552c57daac56ea8c962ef, 0xc20b13103e0d8040f82f75f622ecf1f14debbd1c8e750ca341815e5d6ac8e802e9aebac001f005824939a6a1ce92d7506a588615450ba562a9c8baef0001845d91405804248a3cb229124926f96d24ec9c94b2857974c96, 0xd69a9778009752ec0828d592bbe6001d064b452eaad07a2f17da941c4bbc0025f04698e7181d03a0001f2eb5f604577aef0002ed7791407838930a940649fa5eaef0002ec1626207c452ca59e564bec1183c4c2bbc000bb, 0x1ca974000cd1c29a925a390e1240004c39752ed5902336259260ae649408467283060b4c1f03c5f721c002fb546ae163ac92287c01a2f9596045779d19161c5692a30012ea5daef58ea31675989800f964aac22cac5388bc, 0x984aaa5d4875592ee6012c0460bd78ad35ca0452e960920a205e23a52442925a390e01b4000e119a92d1ca3a0e1240004c39752ee43cc00460ca5c2e75cab452eaad5cc0f55a2fb0224b0f82b72c12414426719e23149239, 0xc365c3faf55e60b83f800177365788009752ee60a6407a0c968a640011fd322640012ea5d82307a0c968ac70001845dca2b1aa983ca8754c0005dd915540005da5a5460005daa65100017d86d54604163ab495530e58cb9, 0x4d61fc000bb4788f0000619445780006d9752ed442a3554ae14daa658e991788939813683f83e2bcb243f8000c328e522c2238a6caf2539668f257cb053b2ca46ca795323a55a614a48e2560bd29e92d56184078b14af000, 0x53ab392f2fb9215fa4c48f91c0881049a2609b5741605c824820a3f22c946562510002ed28a5100018655c9a00018654c98001242594900002ec30cb39200005dca75f60005da3746e0005dcaf5e20003fa4d2bd2e51e29b, 0x5329b51bac9020b388b2715502311b8003e08dd1b800550a6c36ab858a4591bcbb07d3012f81d07a0c968a37000bc6484910002ee494900002ee48af10001864aa9d000ae26b2f147922d70d895852c0164869748deca48d, 0x5e32417880054b625524a30002ed582b00001fe494b192aa214da3c9749ae510000c21a64a8004a2b164900054a1b55c29bb293414ec9492724666c800e2901734ba976b1e6002107cb4d562c90608dc0811b57c4bd62800, 0x952001204ba4968e48d8704e646c002714ce2e65380017691122000176b016000097529924a570c0961280bc94a00030c9692c00030cd2948000af2a69749bc8e4900002ec8e0934e0470002c29a0a766b4944e124d37c80, 0x17a9495594f4e33245486b95e911674c512730e584b29660005dcbe96400030cc4960002634c795e0005da524a40025ccba97730c3681090f3001183d970b9ca82d1530b9817a83b2039096a3a47ca64494ab0009cd350bf, 0x5646c4b22e64943385e8b95069a51ecb31ca1f0088b90012cc718bd4d28f4474b30013000824a4702394086b59d30cb22b296600260cc02372a4082409752ee598bd07c0f161aa70d62e5338b9000bea608104812e937ca9, 0x4728fa5a89311733a538b923734146c832132224548990a00030c8590600030c83236001204ba9769bc0811b95329c35ace9872ac5c823080aca5c2e75a2a617302f25b6405c8004de0408dca994e1ad674c34812ea5dcc0, 0xd89bd554a590d2cec527f0fab615a0202a010447a450fa0005da4548a0003626f555296434b3b149fe5d02f940b455a87d5e0a4c101854b039d500bc5161f4000bb9412800048107a1b6598000c325e4b800b3c9365d244, 0x116b3537cba5c32dc0049b4781ed3786c5552fa52af4985310004919272514ec964eb25d37c9955562a4327f05f2817acc20001853aa750002ec18cbe0012411e2704de1b15548694a08017ad896e0025d57c11e91545800, 0x3a20bd6bcc700121a59cba0d8ad578185940af81992f4b131c004869669fe5d2f2516540111284db2f97803325e9625b80017727a4f000b3c1b137aaa94b21a59d8a4fe1f57928b2a12dc1058f5b12803e80050f2de62093, 0x4e09bd4daaa5801f4002f19208f2524914e134649a6f0d8a6c8d49455562a4b4869752956027f90b25e5987d9332724f4b798e104f828b48a94161ab41ce1ac17a4e56abb12b18505aa142080090d2cd3f95004408136cc7, 0x4c69841e2fa1223991c261000a2d37a5e92000049c9554c9792f00054ab15378e61228e0204b32289792f00054a9c13587b1272e943cbb488a8e59cb6120bc8472814d323071ab64941b9458000c365d27000082bc51e235, 0xfa9bd270419172417d2f83e01e64aa59976a6d3182f5a20824b2995404a16d2a202525c002e8540b60d82a25b44b24b0005360b25d4964b2afd6725822cac54f12c2c0b692c8001769652c8001772864b00017698531800, 0x13ae6f4970011fe74c960011fe73aad0000bc962ad5400003e84191724137a4e92a1e52ccbb97ebc65a91b90722244afa5f07c17ca9b4c6afd6702f5a2080942a05d12594cc972c0b05260121c83891fc8a4ca23c09000, 0x92e9848b82e4c0082409503e00f97c9170012f671ab850e9856c2f657e4616092a3a097ec68404c49697d02053c7c168a985a445c8b8005ec7c0d82a25b49a15b12a2beac48c1174982f0712905124288b8004beafc8c25f, 0x236be97c4834c67c2442f99129665dcbf0240408a2c14983907148a4ca23d1faa05ec1a4952b10240017b24257245c34cb490432d2e118598b28c2069000bd943abf97aae08c4e39d939160ced9cb39aca2ad5b13a24b4ea, 0xa2e48c93928a748bd9446a9bd4daaa58045c0011790d2ea59ca64ae93c302584a02f08b8005543888b8004892d93e88e1c40005dce41960017d2f83e128c095945b6b70d88690001f65a8415e29bd4dc8b49d2543cc90, 0x4b2002cf4b14a09365d257000aa845a50000ac16687d48493c000bb9d89080015e92a1a67687d00124acf0690247c57c8690001a48c012b28a6c3e91c9472181f8120007c48c5940fa04a48589548048000cb52b3948b918, 0x2298ce8a630012f574cbc5641f8d8a3d5324b5318004772e91ca3e94e984004c999497c004a24b297000259974aa92d259000a21282429daa9834a5a00045127a3c5556293fa6b5816792ba4d94a106622f35ea742502f4, 0x1ce39148289000b415a0212c4930678cd528588002c29ad3414ec94927246400934e09025d4bb565302598325a29940026f9868ee5d4bb9813055903e0792bcd89644943394a4cb4beba9308924c6b492f80090d2ee602f9, 0x97730cd88232c8b9a6024a0420f8672d35900c00828354000008161590a540001f05cb4d498009752ec11cb32a097c0026f9868ee5d4bb4be08e59ab2970b9573a65530b4417962522bd9448cf3a0a4cb1000980b4ac824c, 0x5a6a4cb22a0060929520e54968e5480803a2ba95e06a1ca00261ccf9a1335614d61272ca584c59792aa5d4bb9673026083e565318d881f532b4d512a400121a5dcc19800c01712f534a880fad55440005dd995440025ccba, 0x4772e88e26f986b0a684d699a24e594b098a589731b19705880026f9868ee5d4bb2c497e604c1564086631b12c8b4d49a4a06033941af652a3952e9620007c54cad2544974004c39752ec36a5d58f3026083e5649fa6301f, 0x9a32288d4851521a93524b212468000619a6b30000619a8b28000bb9aaafc002409741b1224b64fa1a95e2bc0001f03f2be5780005da534a600260cc003e0841802e5aaae4004ba9772cc192d155a0011d96298733d49800, 0x25e53d3f28e978aa070a4e0009bd204ba97697e602b25d330eca4c197eb45719d103eb7d5cab70202e56725330846925ab64ce3848d0004df6515e11a23400049a7049c9025d26f96a46e41abfb2930d74aca910bbd66489, 0x4c40f975c9d4de0455f90917e99d4a27311a9f943a8a3a2b495b15f22aa59650001760b13101050ca3418268978afc000b949c7c52026f56ea8a5e2d251a2fc68a9a5780012026f90d2ee60cc00da0f964ab755921c1802e, 0x58f3001803eb0ab18004c39732ea5dcb3565301618004728f9292bc0002e537c86977306604a994e2a52224e3e2af046aca07cbdd5a2c3022b188aab1992a5895caf2be94a62ad21272c0e8cb25d2948000611760b11f239, 0x5ac46c0024d9752ec1f28c4d2040472b705c2016b27b3606c0001b197165161a4d5d2b1d652cc1c6a314a010212a354a0004709284806e56cb30001b197165161a4d9752ed74ac7496b19480e3470928372ca0006c65c2e9, 0x4df21a6003e5942e5292a256ea40004ba9773001f0b94a4add3b030494a4071a5200094d4c91b5940014591796a24c8dc839206c65c2c391165174a4d912a9963a649753015e2943a26c071a38494238372814961ea450cc, 0x11c0024323997730169a920423453c8d10008ee5d11c579300b12874df2ed482ca4c61bd5b030b0a9f80006d0debe408acd568bb96859e4d12f574a91020a193f0cf980b9c1186f000045771d159a00008ad23a2b2800240, 0x92767a48ccd1a200161a8749a34563cba26047122243120344000bb48690c0028749a990e8ac711d300408d14baa891baac1a20016cab703e2e56b2990f42413b8d10012191f4bb9800f9439d1544adc0828c1c68e06888e, 0xf624e5d2874884c0484b612200148a6f536244f8a6c5324b52f27455490e5d2c09668d65358e0c0960488009ac8f16148d5f69e54326f53622d488005c36264303f532a18000619509e4002c31a3651614d053b35a4a2c5, 0x47eb055e92a2ca001744bb4de9e1708a94b69f0108d10008ecb128755b2e88e26f9764695e27e3e224036aac5289491b890001301594869829beca4c35d274568abc3e224036a3807c244719b012000068a91122a953826b, 0x68000d8966970b3aca2e902045146ac6068b2cb1a725029a45e0a94e60d0000340220c83e23d4ee4ac54c9f4e658c004bb5d034551a885542a94da9e11690a7687954c594b1820495300734bf1cc0013b8a90d49ec10965, 0x1726c51b9660008ee5d11c4df2ecb128755b3004803e0da7c437abc59498d5b0349820f2c30aab0e2a534a7b1cc594002c60f8044730004e299c5d28d020459670aa0012ec731b12cc0d25c06ab28ba53ba4d154b18b1a81, 0xb4d5b96022ca592c000908bcd7a82e4a40023faba47e00036a3c4d61ed2dcba9769101f0d15c8b24b001059c1ec0007b5c28d4002e154a1ed45a8791e6c0004a24772ea5d86d536a4d5c2ef58f3001f4bf558b2471165, 0x4841b52f2740253b53d8004b88ed394ba4e80012f1662389c80023c92324e4a29d4bca96ca29b4bc0011e06d22f2891d9669746c11a87b4e096e5da445706c51f83e96c4c1292c95020424608c59cbd0182f04b04b955a5e, 0x4b2ac25d4bbb3c9094b27e024101514ed97e9bd1e25b5740002002355aba56dd9e97aa4d51000980965584ba9769094b4bf53d3b41f1f10249f93f000478965584ba976a5a5f91753c0017c9f1528a58002fa5ee7c14a000, 0x58a0c122d40db2ea432484a8aeebf48f04408136ae25af2f8402f05760025d02c94c91e5608f22caec9502d57d6143826d576000122544982f0120001769512a000974180124a60480016148d582001612f19ac24d5e800]
private def c_0_1 : List Nat := [0x91f2b81fa8256c0b4110009741b419a485a921abf02f91ebc0102e207a0024306094c0fabf02f060bc0198000db2195d86094c0fabf1500440816b8310660c4000bb0620c4000604c160d6bad00620f81eaf0062002c4aaf, 0x9713786d4bc4715ecba4769ad240229ac18019a8658329818cbf5f726a4c48e4c00012e2a59acb057da795852624749a57524a552e10636255786d0669509603d94d2b01624904845a5d24848e23e56ad490c0880f585, 0x4772e88e235360b85224b650ea2d3825b152aed1fa814a4b180025c4de9815d2b00832e88e23536091543abb4c00025d24496d2ec68a7c982904100329189e97aaf4940aec000bb4829040001f4f82a540c845e6bd41727c, 0x1570f92e2000b34063d45b60016aacd5b541c0580c5b0030004f65acb616d00043c8a5f8ad80013da7bcf9a915527dd555ac002973c95aa000fe4048047ed668004b89ed5d2b04fcb2d5127b00097137a6058cb2c0025c, 0x3f67e61720941afce40800462845ed1fb7e94e504a2b85d040fcc80001152292118f00029b44288400109c434651ea3c2315f200283d2e426bc57b8005ad3d9772e27ccf850f2f1000b5a7b42184e87977000822f51712e3, 0x5b7572aed5f9047f5e841a86b20d10426906001032038bb20c005613e7208003de7dc866408005b6bdd71ad64533da98532a694d6212f15f31e10f211a6f11118c805c47f20d4817a68ae9cc323fb0b906bde7dc86640000, 0x1e002a4554ae95540780f0000368ed1fa40034002dbab9576afaf75c73d96b2f143cbe6404837b27ee413f77b483e1741f436f68004808aab6d7baf15f31e27b2e35ac879711fc90282d06c8385d07d0dc830011de0bc55, 0x4691263120001e002a440b79f5dabbd7801f5e407509a194368750f85c8ce24c6240003c00548816f3ebb577af003ebc80ea1343286d0ea1f12a31a0185c002a400f9ec03807800a9102de7d6fae15c407d31a615eab9d72, 0x8d51b10e48300143d0048000141c06d09a194368746200141c06a2901f18e293da7b4001e93e44091b23521c7b40016dae35eef6806a2901f14a31c498c48123546c438b6c0023489518c0047d8f88ce2500045203e3e461, 0x84eb89ec48942283e483e092a0022ac4d40687e36cfe92000283be77d0f5dec2067ce001ebc89914001094898a522400211425152448008a11a103488000b6ded3d45c720e42800a0e02d66c6290720c003d77cf20229204, 0x9ed3de7ccfb92b4be4bd32a6b4cdf38007cd09d712d559af9e7b4f79f33eea9c97aad562abc9700125e343e044b25c0049779af4d19c66ab33fa4b49700149d08a0f7e12424b2089fd1724b80043f4e63353842b258003e6, 0x8e68090ac6d8a2001f23df7cf258003e684eb896abe792f2250849993889d0fa098c1031e84963e90bdf38009fd1724e000a4f52297d35a654ce4c80092a8ce344509208464b8008cd1367f20992a001f34275c4b356abe7, 0x453044ff43c8668864e800006f5a0240293a7ede63ef41b274004048047ee01be48027d90d40993a001e93e440d004001f580300cfe1fb00600c0041e7bc7e24b8005aaf5e45478408f91efc9644c8a64e20944f14622c60, 0x35672cf6ba3396000fa4338527fa508007eb0ccfb433000f4a3c20d7def916aa064352790e3d88130a4fa49f001275ebbe48032262a20d7de86a23a29822f50fc49e001275eb4048047edebbe480322506a047def8d0d447, 0x4aa08ecc256170074000600788e564afa5563805fa8d1c00015aad12c9290002e901602c001b53ac634059c494802c001a13cee8a5200031a758dacf6a4e02c072e2396f9a51c584511da3a2270160010ec6a8d887251800, 0x9be5d4bb5a329011cc00dca5d680305e0bad460b84d4a34490b947c1b8000bc1ce9cd1c892170002602b5948b465d961518ad0670305248e17801d1ce92c370008fe0740e8002c8b38d886e3089b48a91954eab80e8e0, 0x9809bd1dcba9764696981d060338001b15aea55462be19c9291c01d03a0011d86e5292f4194c09823825d2975a04ad1e87c4d22e05e2ab1700011dcba9769a946810172b395a23e3081ac1809249699d698e104207d6f0e0, 0x1c00014b1e73ac7aecf25717069cd098d76a38000296b3c104058b854d2c667a4d19c00036ab097533cb111c50e994d8aca3e21b85c0004761b94a4ba9772f4191d1981304700b8042339758e759ca151c86a124ba837000, 0xd2a983e8002fa9083eaaa5801f40059e3d6758f3a4d1c0384b6b9c2fa0003097d2da0003096d1c20003097f1c00014b59e19d26c7008b4a08f0164ba4d6ad126ca5984338000e052c79ceb1eb5609be5d2e12904d8a1b83, 0x2fa9bca4136286e0cbf80019679ceb1eb34e684c6bb52fa0003eab09752ec670cb4792448bc9397f2526025b53a9bd74ac719600065a420faac25d4e52393b537ae934e684c69c836a711d40cb0001f65d2884a0aa9214ed, 0xd60025d4bb58f3001f4c13a2bc0172ec17a8f84008c5d42f4002f056b2e85ca7625ea3484aab51e2f45e8009752ed63cc007d3054cad217274546ac856e9d81712f212aad478bd470000659e73ac7ac3ea3c92324e4a29d, 0x5612e865d9e2fe470b126f97a5f435a650fa000af4ba976b1e6003e2386c4359f14baa914cad256e2385c8810d6000d895e9752ed63cc007c471504bf1168e05e81d060bc169ab70420405ca9f59ca3095aab1542f035a6a, 0x1963383c88111c9bc8e270974ac12896d1c2d4c658000f257937cba2383380023c4e09bd4daaa974b02cf1d63ce934b68e170c32c0007d10222e4908e1c0384b6b5f17a0023f8ee11c0023f9021160023f8fe1020006707d, 0x97a588700e12da2044588e6be1a40024053733d614d6127342668790d2bbc348003886d4658ce2bd2e88e0792db30c70ac29a135a66cb2961314729d63cee183c800b28204472c29a135a66d9e58a5b470b5319c000da9c4, 0x17a1e43f8790002f43e8694761e65d07b2381e40007d95524926cba2386c170ccf31e690a413628669dbc8790001f436a9b4812ea5d869b28ba661ac75df3025f83e1c4241562c93622e51b8690009003ea9b9a133e66869, 0xa0a4bc00500a04424003e08403f881000ac27d07f00088001077000ab83961fc41008010004033ec01001567ac559ab1d65008002af5601ca000ff43f8827f4670008c11a1062208ee1fc002d57b12860ac2b8408824e07d, 0x740025d4bb4be15c11cb33a8c3572ae70380e4c4bb0038002494a20db1e1204b94d60e83dcd6b132195ec8d55e13d7da7993123a4d0310669509a93c2585f41eca60845fc860af6be0e8000bb6465fc000bb6405f400504, 0x3065aa021f88530acfe8492dec9c1d0003092ec2316a64c5a80006d8f0835f7a32416f5601ad510222e490bd1c05b4670e58243b8811f84410108492f8dc0ea5d4bb46aa6e45cc39a133e668715cc072604875645846824a, 0x484128140367064c49cb21054f04e2af35ea0b8150001342554089a0013052084a12a90928000176c1521000176c091b80019d100d200092ef55e94030db2881d23b9752ecb311c5c28d43da5b5709901f05c59204167184, 0x99e2753ad94518b393ed98981304270460b88dc4c2735d49a83186a17892d932b19520d89a3220c60003091206c0025d4bb3f10116a87d3491e15191c5c28d52228b54a9c0a41434b6a1e5b04e97e1184e9eb3ce8dd2809a, 0x56c1bcd89122321b80001153057895919552464002df58857caf000176448890000c00f1315850604480006d3e21b84e8002bd2e88e26f0d6b448d06c1340005dcd80d80025d4bb7a51e201a3c922aa8362449269be5b494, 0x12e299820970012ea5d85c9821025fa3fb3c588200004de8e4f8abcb3d650692dc1a4001379193e27a4eb95eb3d6514b11823000137a93520a1c08a63370715e115e0013066026f97f67949cbd13427437263232000372d2, 0xb3c95d26841988bcd7a9d05e96293fca04d7294150005aa1f4670ee3f1011e947841afbd194039752ec150634b49bd514c02301184b82a0012e91f2399769bd514c01a425e5fca9b3c25c0026f9752ee600401a52fecf261, 0xa1743a8684100141e8403a000f91e92d5452f9a28c787ab25d06bef93f1a004a149fd0191002a012001f04203e80a8002d5453145eabe692f27e343d28f083505809a0c1e43f83a0fb048150090000a88a2b049e8f1552c0, 0x484710e40003ce685d3242000965584ba9768a08e26f5453008c04612e25c004077967a51b800a9149e83863228740ff9f87cc7a4005272bc822109d000141cff95e001045ea1f82280010f2295b10c0fc06300141e9383a, 0x54a9c0a41434b6a1e5f9eb3ce93c68a7c982904100329189e97aaf4940080001a7342db92780047924649c9453a965584ba4892d937aa2b28ba6604c14faa78e44845e6bd417242000b5a7b4f79f33f27e9c842669cf5c9c, 0x4f32620248e9340c419a484a84b09a83d94c92523cac95a0904794d22cb4db1cae03c624d6b7303c0016aa135ad3da7bcf99f93f64e2297ccbba0187d19c3b8fc4044b2ac25d4bb12e8f248a449272da4a29d4846c11aa8b, 0x5645846824a0200025106d05488201ad503d2aa492b847699163cba9812ec1f05c592041671843065aa021e9856124b79fd64e040004a20db00d6a87b57a470164ba4769ac4088b9242f66b5891c05b4672c155e3b97d9f8, 0x81281105ca1038001f23d25acb567b4f79f33f27ea29426f99774030548824e4fe2128a236bef4648dd0220ba0c4be370200db2880829b4801a4b34ba19c20445c929176525d8ee1c05b6684cf3f133602071038b9a60487, 0x5c4b35f24030408690ba2b8207da1b9fe3fb058100005c4b3601c7385f118fb232041058fc1fe7a30f21ba2c040001712cd8067d8fe9f48790de0122c42c7e2120200014524e46f426078003e4438f49033ef4648691bbcd, 0xd2040002064391b688a16a2607115d14a2d1ba8c51b0d222c00519a341a4003cd8127d00e0005ab3d96b2135dd3de7ccfc9fa02420be47a48a5f301040c87236d11a260711420d93807913820020000103f07a68ac10000, 0x1019f23d279b024fb08b40925d05a0d7df2850a08b0008de0b2323f07f9e8c378788b0458005ab3d96b2135dd3de7ccfc9fa02420be47a48a5f301092e8111ba327de22c1522041f3f80e46da228ad0b513a2d1ba8c51b, 0x4408190e42f8da0810249785282d069fd86622c004608d08803f8009ecb596aa135dd3de7ccfc9fa025f23d2452f9a0181080d585158e51161f50307f0200003e8bd9448ecb34ba238b843dccf29050c9b1a7342635bc87d, 0x912040003ef852024fec3301200216c0741af7c04a0401200215c38434024004855aa84d6b2295b6f49f24888aa008010009ecb596aa135dd3de7ccfc9fa02514810004005e51e91161f4d200400400115be47a4f9a4e07f, 0xf2024002d507404008000a12b58082330faf5a024023f6f5d06bef7be8bd0e206813088fa010000b5a7b07d7af2248a2da43c8a4fc4300fa0011980c3f87ddf33d47fc84e449fb810fed1787d0012764f00c3f87ddea40f, 0x91080119c6601200242ad65aa8a509adb7a4f900144d8cc8000100090ab5509ad6452b6de93e49113da7bcf99f93f5f32ee0048464020008342a28c7892e02505c4e442f8e121f80040023c49741afbd193d80127e008402, 0x5b6b5509a299f93f4010098ab13519c508d080e4846d7be870010000052156b2d59ed3de7ccfc9fa8a509adb0121e5ebd36932024003d2798041192314615663d3d45c720debad6aa7562ab5570f2001e93cc45404000496, 0xa694d6212db460fbc3ca338ab1e106c81469111e9c1042a3fa33bd9404865713ea85b05cfa9fd85422c0021f44ef420602a42b0bdf81f40fa001e840c01289507bd38203f83c80005485617bf03e8024004859ed3de7cad6, 0x2c30ca189fe0fa000012f790ab5971a299ed4c299534a6b1090f0093faf661aae22c2002408bd29117d01bea8547d45e80083d09111948001205012197d50aa169f517a0000155cabb57d7bc855e2be56b2e34533da98532, 0x8350d50788b00116e32a1f0fa0016d8025c68c1f7a345ef2156b2299ed4c299534a6b10978af9ab9576af8794661f50ea1c8ce1e4000025ef2156b2e34533da98532a694d6212db460fbc3ec555e2be63c20d43c22d078bd, 0x838f703ea251160a90b88b0008ad16c64116001e9c101fc1f4000025ef21578af98f0b6d71a307de8351a4550f21f445a1d0f2002428025e2bdd7cc785b6b8d183ef41b2051a4f65ac8783ea02432faa169f58510a8fe9fe, 0x316678a593227c6adb8178000bc64916f2de000b0ad62d05a87c1061d4d6cb78008fe3a8750008fe418830008fe3e07c0000c25e0b50000c2604b40000c25a0b080046689516d3a204f821053e7f94ecfb53c81b4f45e800, 0x2382417786b3080029754001b50602bc93e461ce9c118427b4d599a3c6eb4c18004b2ac25d4bb5e2b597094b51696c9913e97e74cf69e3702604004a22de8ecb34ba2f04703d97800128978ad69552491dcba2386c170ccf, 0x4bde42ad65c68a67b530a654d29ac425e2be63c21eab9576afadb4608d1f7c7941b2043ca11a6e826224771168545e87d8cefd0bc2595612ea5d9814dea8a6027eb3c60d49ac299e2e143cd61266101f0790009365d2a6, 0x90a00978af75f31e16d8797c886df7a0d902b8d6b08b9445bd1d966974470d82e10f733cc594b2644f8d599a6e022c004859ecb58012e343c8a52c9815609be5d2a29773013f59e306a4d614cf170a1e6b0933080f845800, 0x9ecb5971a1eab9576af80841289decc357ee3f8040001160097bc855e2be63c2db0f2f910dbef41a8756b2e34533da98532a694d62121eab9576afc5b864fd2b1009ac683c03c1a1fc0200000800f590fad65acf59803800, 0x334635da08b000965584ba5ac4717094b4b64f89b29e3da78ceb3820f60016b0099244187c08e1c25a0b535e012002512d647659a5d11c360b843dccf2964f8d599a31e4d9bb80900022d6dc85004bc43cbe4436fbd7baf9, 0x59a84504c477de8c404800004f3a052e2906b596ad53ab155aab808000b6e42ad600557171af75e2be63c0797c88750dbef41b078040094b2ac25d4bb5741ed37aa25273013f2873da78ceb08b99e2e15906b0040016b1ab, 0x19056dae981000184ad95b0011fc640c8000009e740a5c4b356abd7021264991780014da22932000009e740a5c520d6b2d59ed3de7ccfc9fab363f44dab2021eba118a111d16c7ba060243c8bd0004267f079000f3a052e2, 0x5ad3d8f30dc6ba5f0c58ca6d42d45b47e33c0023f8ca1940007c16a6bc62c0025c004f3a052e29073d8c0ad530662dd999969eed444983000b5a7b1e61b8e6dae97c3160003097c2f80023f8dc1b800030866110e68c1800, 0xe40023f8fd1fa000330887387ac000610cc198002d69ecd2da50a234e0000140a79cb896ac831f0ae92f4922d460cf0cf6302b58cf3ba2b8699ce17c316379b50b516d1f8cf0008fe3786f0000c2570ae000575248b50f8, 0x9245a8c086d5ac570d319934e1c8f30dc6d4d74be18b16d1fa2712529ae8e28073846769dbb992ae1c80000279d029714839ecae92f1eb9243e16b2d59ef3e67e4fd6d0e70be18b1fa379b50b68fc50892cfe74707199072, 0x65a27c398004b8009e740a5c520e7b0f8575248b51810da23d7225e5acb54c19e133c1c9dab693cc2206e34f6ba5f0c58ca6d42da3f14d28d14222c7b8de82852c730e40008b282005029e72e25ab20cf0aba4bc21a7b0f8, 0x970013ce814b8a41cf61f0aea4916a3029796b2d50e6ee844b4f6701985135d1fa62c52b392271405b14928d1ce3f0a328f1c4398000051163dc6f41452a398b6000184ae8a5000970013ce814b8a41cf65aa2206e34f, 0x79d029712cd5aa5089946f932f5d08a098a111defbef44053519a1d400868d54206f87f4ff42928c001e740a5c4b34898104225080045088e8ac89800004f3a052e259b1fa26d59010f5d08c5029c29d9c8c90011fc648b6, 0x3c675845ccf170ac835872000970013ce814b8a41cf611c3e15d4921c25a8c086d11eb925d4864bcb5966ad50e420c398b634c664d389f19251a2ac452260404e13c66ecb0cc0c35d11e00d84f60e06c0047f18630c00002, 0x52eb42c30305b274495a3d530a843e1f11549a6c407b000ae92ca9350eac1514c09752ec1f06b1201ac002ba4b2a4d43ab05453025d4bb170ac835873000965584ba976ae8013ce814b8a41ad60f69bd512939809f9439ed, 0x5673d81be30d029228b25322545a2bb210a0ac000610d01a0000a9130a04620008fe3106180059eaccaf88b0008ecb128755b3025d11c4df2ec3d91a3e2af1482630dead8185850f6000b12874772e88e4bb9813041f03c, 0x79cb896ac8376866464ad69ec645d90853b85183239a7365f0428000c219032000004f3a052e2906b596ab48692290a30000c256064800005029e72e25ab20ccccc1980b5a7b4f79f33f27eacd80618cdc404804e8c228c4, 0x57e00a0507331af39714835ac6ad3f1d63db3067b21e5ab3de7ccfc9fa1ca4e2cd76830c158857af1463c4978488351a1cf7befbdd199b28c0a0d946d852158803bd0300d4eab1661d0087401800118239a1a28c0000140a, 0x15c2b20b0ae000009e740a5c520d6b4f65aaccc330a2110d84158c9738d2c32035000184bb82b0011fc6c0280001ac0886f4b22a54087c560a8a604ba976ae949a875946c43d8212caa8495aa93a2ad81a15f5143313b2ce, 0x2002cddab682b8664d3864738198be33b15cf91ef8d846887da239d14847c5613769ad9491018000f91efa1f73a47c5613770ed94908d8000009e740a5c520d6b2d59ed3de7ccfc9fb2716694128c43a4bbcc7ded7904a0d, 0x79cb8a41ad63daae949a879833027b21e5ab3de7ccfc9fa1ca4e4ba976b34399ab31a1ac4e86f594044d887b3a22401086e56c0f0691655980d0af88b4e6a85452ce1524ac662bf5029c55487c030218141e106a3f46e0c8, 0x4b2ae9584ba030470d82e146b244a5a704b64d943c9353d250f69d653aaecd598d6d4060002595612e95d00279d029714835ac9bd512939813053f2873ac061224cf4869f4c6a5236a72c0c0000050292cab04dea893f1d6, 0x7702206e32f1580023f8f7116000308650ca000013ce814b8a41ad620c2380c4921c25a12f2bd06aa6d52cd6582bed3c98b9453d90f2d5698288443b8050785af32e05620cf587200032461b5e06a000013ce814b8a41ad6, 0x43f0e85700017761056000004f3a052e2906b588308e031248709684bcaf41aa9b54b35960afb4f262e7b21e0e4194430ac77020cf339b0e4000013ce814b8a41a5e57a0d54daa59acb057da799ecb543288613ed78458f8, 0x6ab5a7b2d53cc7a857086050d78b502b738198adb4c15c000013ce814b8a41cf65aaeccadb9a7380ac57000004f3a052e29073d96b21e8c0b567bcf99f93f64e2cd02c05457146438f31f7c294128120b016000f91efa34, 0x10c0a0f0b5e2d40ae4e1eb698320ad9a3034cb63030861443c1bbe47be1210f92773ae8c13048000009e740a5c4b35f22b3806da898920746d4c919c373acfd9e138090258540788210aa06a03090000013ce814b8a41abd, 0x2b868e39c602222819c45e2401d9a9876000009e740a5c520d6b4f65aad2c510a465acbc458ae000b5a7b086050d2cd38a2190cb43c00022c4701dab3004f3a052e2906b58b42bd06b2ea7b21e5ab3de7ccfc9fab34573b4, 0x4f3a052e2906b588308e924384b40359749212388f5c80b1248249593d90f2d509020c3c07634e1944fb5e1163e1dc0881b8cbc1a800004f3a052e29060d56b2d59ed3de7ccfc9fa320ad8ae0ca27daf08b1f0d7d97c9c, 0x11eb92534865a88796acf79f33f27ec9220c23870968317270974be0f82b16926c076b80d181a6140581a8160000614dca254a9788e4d6582bed3cabd93123a4d031b12abc368334a84b01eca65a84b8564be5a40ed7026d, 0x54a0b25d4d6b12b0557afb4f32624749a0620cd242542580f524a4717823c0b2f052438c0b000004f3a052e2906b5a7b0184bcaf4391a02b632036a9b2392ea512a59acb057da7993123a4d031066922c4aaf4a84b01ea47, 0x9732ea5dcab955288368355409948d2b25cab9d4c4c049833417af65124b42423e4cc1e8240009741f91f12925a9c664a9895e08e608480012e65d4bb966b0d2516406a002522c31a05914201a0000612f4a20daa6d5e91c, 0x9ecb590f2d59ef3e67e4fd93889df7bdf53300d189ec88a4ca3da0a9326a5ebc517b0800c51d46e2ebc3b1e8002f883c0638670a4fe87e0010260822b440fb43c00026a4d1588760000090e21a8db11d052038aa1c8002e6, 0x4f3a052e2906b5a7b2d504e18c253e361817c1c8008530acc71383fade81380005ebd83680279d029714835acb567b4f79f33f27eacd7af1463c1bc78c27c1cb5461609c1342904c0023f8dd13e000013ce814b8966c83, 0x7ae8c64c932072000013ce81482506c5588b25d0aa028da0e4004ba9760bd7b00279d029714839ecb590f2d59ef3e67e4fd9381b566a2728a68defbef0e41fa23a0a8ab114ef20c428600e4c718bc0981ca1846e80813000, 0x8c0280a321c798fbe36a0907285e2ac458a51c68d8410d34468bd13a2a0580000279d029714839ecb590f2cd5aaf91efa340721f8500007a30383187e000009e740a5c520d6b2d59ed3de7ccfc9fb27166a278e71801cbcc, 0x9073d96b21e5ab3de7ccfc9fab364910611c384b418b93805a554b9b292ae45cba9a024e5dccd9641c6582e698a068240d02149956191a564b9573a984968e66024c19a61417af65124b43d2994e28d8491f04e6b1013473, 0xa4c1fd0321c0751b69282016600283d1c07542e8f50da4343a910aea460e80050fa482b80000279d029712cd5aaf31eba319324c83480028679cd0b680300000c4a24bc0591d9669744700b00003097a5106d004f3a052e2, 0x40111c6e8d8000f31e922f1ba000013ce814b8a41ad65ab3da7bcf99f93f566c730d32586c1467de36000039004f3a052e2906b596acf69ef3e67e4fd938b364b2097cf2563c0b31b00016b4f69ef3e67e4fd7ccbba4e227, 0x2fb1dc098256e2e9c91813000058013ce814b8a41cf64772e88e235360b852f2874e096c9b29e57675a6798d0303609f19a3c6d9c0c000004f3a052e2906b596acf69ef3e67e4fd59b2706c2277befbc394680ff1363320a, 0x3fb058718004548cdf7c5041e1dc004041304d59f0670009725d486004f3a052e259ab5427a0d416fbe38858206c1c128776a8160000610ce094004559acb057da795852624749a959218013ce814b8966c787aa13d06a0b, 0x43513a1020b2710ce149fe026000013ce81525e6b2c15f69e56149891d26a562af5c4b3601ad58ab114898101384f0098580ce38cf4c7384905915a31270fbe1322380204c0044d8ab0443ba0f4190063ba2084cf96199fe, 0x4d82b24b9284da0ec548705c0acd4290a4cc04e3f44dab2021ebc78422836284477de8b518c7b010000013ce81525e6b2c15f69e56149891d26a562e259ab54099422651ee37c997af1e108a098a111dec3df7de88116a00, 0x6e67d8c31a4036020120004b8009e740a5c520e7b01811c3e15d4921c25a952cd658460560afb4f32624749a954b8418d8955e1b419a542580f6534ac0589241211697491d242d490c97966931240d48dfaf59084ba5f1c2, 0x97152ae1058aea494aa9acb057da795852624749a0636255786d0669509603d4932e81126d4902a5234ac5029e14c89256eb905e978004f3a052e259b00d6ac4526484504c998a111defbef7b0880a69ad4668689ac20, 0x1f0b5a7b2cd806b55189a87de89c7fa1f6bb0043317c7c0d3cc589826a2905ab3d0360012e2a55c20b15d49295535960afb4f2b0a4c48e9340c6c4aaf0da0cd2a12c07a9265d0224da92054a46958a054c89256e0200d808, 0x4f3a052e2906aea4916a1f02f4bc4f630206c0d8004daae83688f5c82f4013ce814b8966a1113d1562293c0371cc3ba2041e515063e4802fbd0ec267ca85013c333fc06c0025c5741b447ae4004f3a052e2907248b525e, 0x5c85812303b5880b01ea49958b509748679d029714835ad3d966c035aa022b40ce3495a4771b70075a8b8404ad62609ad6cada06e010673135b86a8ad09e6ed9aafe2ae109c297f3b2770ca1917660240025c4da2a540a78, 0x4f3a052e259a238788c11ca69077561006004210004b82f401024226a955d06d5c324a554d6582bed3cac293123a4d031066952c4aaf2f00262a93c9749201126d13c2a540a86258a64492f00f8adc384be50a42933278, 0x41806c0025c54b6241126d5c32e95d06d9252aa6b2c15f69e56149891d268188334902a540a8655e95096299124bc03e2b70e12f94290a4cc9e17216048c0ed624ac5a923c5e8028140908980908406c709522a710404800, 0x588acc5e10a4cc0263bcfe8df071ee1132851540da0c456525189a8054091034010b641c0a80819c69220b7b09e6dcb813115e708c081301000027b7b09e0008612071a13c00015182c6c0a8003fa6389c37b0480023bc73, 0x17a5e0013ce814b8a41ad65ab3da7bcf99f93f566aba1f0a941106d4bd24a6b2e1b12a194ca6d9545a9612c10592e957ad45f69e64c48e9340c419a484a82485492c5c8add782785029181e9600e04ba5f07c9580ed24a85, 0x4b89bd2002355a0540025c4de90174ab899e1cc098004b80211dcba9764711a9b05c291143a8b4e096e5b2bb47e6c5291305022a44648c4d4bd0182f525ca9c048ba5141a92c24b1ce0200026e5560840f83e5bc0240025c, 0x22a411c11a36213c0025c06604c0acc04de13c0882e0d68f0170004b89025d4bb0220f82c2f05d80b8170004b89025d4bb4de45d4806b9241600025c066ae8098159809025d4bb3e22757603e05cbc0278002cd24819800, 0x2a0cd3f2ba9809025d26f3e22744d01d488a013ea5207800126cba9760c8e886c3088f1222aa48645d3827d2340743e01d00097019aba026056602409740b81e04f1187c44ea441340b80025c066ae8098154812ea5da6f, 0x41326516a1d400fbe3c3d889d25d0d20b8410ccfe9fe85213c0025c02605419aba982ba81e03c00097019aba026056602734de0b8e883c5a46c427af20dc5941e0004b80cd5d01302b301204ba9760f94811a09e0012e013, 0x5aaf9200a1d92ef961318a3a819a399494626a1f782441b1e20b3ab3d2198000024231162abce814b89669a341e515063ef866850ff0270cc0011022b8e6160000bd2f0009e740a5c4b356ac5088e44d1023388a4ca3dbe4, 0x526aea61c8b99f3426687103424e594b098a120852391a09965dab29800bd7b2c35cc1b573a98234a243d27125ab95398bd2f0009e740a5c4b3427a1188a1603321f454fbc33000423154cc00288aa64f03ce814b8966c03, 0x5cd314240d021499561ab25cab9d1ca9823530017af65124b43d2710cd1de7f46f838f70899428aa06d0622b2928c4d402a7de092008678084521a43d4460900000279d029712cd8066283b3720ce0012e0084812e93783c, 0x1004a97a2f60ceb76594b098a3402406700097137a65235650f89660ce0012e26fb2930c55066000970042409752ed378bd004f3a052e2906b596acf69ef3e67e4fd59a9cc1e2939860695d48b9a133c3689399b2c838cb0, 0x97aba65e2b21ce930190004b89025d4bb4de53d1f0a950219a678730da0ce5588f56e19d2fab90cc0012e24097453d1f0a90cc9bc33ae736219c0025c4de9025d14f47c2a4334cf0e65981981a4a72ed4c8924beb4e60030, 0x9749bc54832488ae95106b1a4a4d43cc09821b8171d105c0012e2409749bc332711528e51f0bf064ae9498b951a1980025c4812e854a3e4729bc19cab064938190009752ec194b306400011cba97654168a9811a0c896af8, 0x94e165469040ce1b2021148690f5118130007f4248ef6321b0001fb08a3b18986700097137a40064a8a60cc005cae930a9350e9f9408669752ec3588f96c3894d2525720757801d000970172810cc1b55608f0640012e240, 0x1dc40846a06066000e89fe3aef00dc08d000758da98d742200004f63c66fccd1a138879dd28730013f9ee49c8da02d01d061ca409060330009705e802226f3a052e259a0aa00a317de8ad204ba0260cc0aaba981305338b9, 0xf5171c835acb567b4f79f33f27eacd8233fa0e3dc21272019d0f082f5d08bd83e905405c6fa0644c058005c6b55ea483390b5a7b4f79f33f27ecfe212f7166c118ab136229130204bc1999a3c66fc398808ee33872a0c, 0x208fbc230980ce89d0f9a2288c4c00be48022adbfafe27404c0022b462f95f7c0143e04c0025c4deae949a87480a893f4ba17a009e740a5c520d6b2d59ed3de7ccfc9fb1de7f46f838f70899428aa06d060134a602c4980b, 0x56cbc88919a0dc1f0380340176196623d51a3302792b42227954c5588a1382c0138e61588007741e83071be4802fbc9ea1d7cb0990a04613128588afe0022ac008009765e108c5509c00a228cc79d029712cd8068c409859, 0x59a338771a4007012010ec8072ec231f65aa1a4044452648464cc1501000118859208c4c040004b8009e740a5c520d66c0317a5e0042404df2ea5d8240cc0b940a71064ae95129350e99d30cc09820744e86f17098c08aca, 0x5acb567b4f79f33f27ea404de0b81901d974ae95127e3c62e149a874ce986604c13da668d589d4c6ad837aca0dc1c01a1d751a331da01718202239c470171bc3c81ba07154bc2110260002b10044ec6005800005029e72e2]
private def c_0_2 : List Nat := [0x92535970d8950c5a25516a584b065d2af4daa656a2fb1522493cc9848d2383003b9349501892c5e0add2c4be3701c162170036f8d1a1cf72004c0021d384e340d8004b800a053ce5c40040b0e559a338771a400700ab0c83, 0x9641c6584c5090340850f0565300250337c68742a3170060011a05f6340cc0025c4c0b595d2b0544a4e5d27e078471709ed3c733ca593e3346adb682400097000816004f3a052e259a338771a400720d6b01358cae952822, 0x9ec5b4dc17003725d141c571c04c0008e1c2d74018004b8009e740a5c520c008134c009001cba4772e649001000970013ce814b8a418010260912f26002cb34670ee34800d6b4bb2389001e166986068830f891734049ccd, 0x814b8a41cf659b2e95823b1023e24916d2d400c670ee02604c0025c97490135a3b044a1ac4a9956124a552604da2a52303b1241812a2af9acb057da795852624749a0624b12c2c456e1c1784be5a8009e740a5c520cb5001, 0x6d813c002ba9240900025c0272ec0080279d029714839ecb34b6a352d490137a9398606840aba1f122e684cf00624e668ce1dd2c838cb098a1206810a1e0aca6004a03725d0e85462e06c002280aec600d8004b8004013ce, 0x3a27537a6356c1c146a724fc2e0cd1e39ec79cd08575941bc1a0cc01111c72af2976b590f0bd2f0b348a4048043fa17a0f7be4610ec970b0000eb18d76615c0025c4e48ee7b2c6238b853024599e4f8a1a9e334684f19e7, 0x4de0f00a81d4fc2e0f19e73346842b85819c0040025c02606c1227250e009e740a5c520c0084f02a9f93783c03a2e0cd1e39ec79cd085759a160770580009700101b048f3a052e29060040984f0780b933a8702b30660261, 0x4c6ad83828d2113026086e598bc85c18d1b06853f1d63ce15c4302802606c340a26c4d28b98646c0e64120d78f004c0047f1ac090000de114cd00d8003c6218143340260012e00279d029714839ec0040981b048a1d3904f, 0x3426355b2f25941b8382cc51a420098c933230cc936276a294341ea3c227c44885764cd23c09b1aecc0098004b80040b0bd2f0009e740a5c520d6b2d59ed3de7ccfc9fab364b48857406137a930780b933a6103a275582a2, 0x856094e0b2f7121d42c0008fe2c0278002f256636824000970098182cc0600025c0020585e978004f3a052e2906b596acf69ef3e67e4fd59b25a440d8574ac00c26f526a894383c9813053f02e03a79ceb2674c22e04ea63, 0x8143380c48b0261b52f0930241c537c9298606a594b098a120682c3530b9973a409752ed5911a9800bd4492d5320c91d0e10020586c3ce5c520e7b16d11c2056b2d59ef3e67e4fd59a2f4bc4963fc00dcd08b18c20cec35f, 0x5ab3de7ccfc9fab345e97892c9be6186d4bc24c090715cc9025d01a9652c26284821492c194bb1a0ac91d2e719f30017a835866148d2985124b54c9f05880900184f4e72211cae519aa383d27129a160f33840b00012e002, 0x97442925985234a61732e7976aca6002f5124b54c9f05880c91d0cf5060040b0d879cb8a41cf62da2056b2d59ef3e67e4fd59a2f4bc49604800c2c0280b00012e00279d0297148319c0624580102c3627b0139245b440ad6, 0x976ac88d4c005ea2572a3a19a33d4707a4e253496a994963846c16d11c204430283c276dae82b0be5cda1b9814420d968640001848685f000971378028143380981892530e4586d4bc24c090710352ca584c509034161a40, 0x512b951d0cd19ea383d27129a6b43285f6dad0c45067000970098324e60040b0bd2f0009e740a5c520d6b2d59ed3de7ccfc9fab364b4884812e80c4924df30e4586d4bc24c090710352ca584c50904291c8d0586b9973a98, 0x3cc229cd3431061d197b890ea0480025c0c804c192730020585e978004f3a052e2906b596acf69ef3e67e4fd59b25a442409740624926f98722c36a5e1260483881a9652c2628482148e4682c35ccb9d4c4bb56446a6002f, 0x9073d8b688e102978368bd2f0b596acf79f33f27eacd92d2212026f9160ca5d4c303424d39cbb0241c6592e6961314240d0214ac972ae7586a608d2399808e8d68cf05e335472890f49c4a68580c819c0188b09ed7db6825, 0x258bc2424be56e1c14290a4cc0b01ea4917a5e16b2d59ef3e67e4fd59b25a444ac29a9e1721ad1c25b44708100622c618f21f2d7ddcc6d04a798450b1734cf04189b6581600025c005028670130312487080102c361e72e2, 0x92d2214c8925c86b66b2c15f69e52f2bd0b019464b4e7722282c0004b80040140a19c0586c013031248094aa79cb8a41cf65a832d3002254b625368a9502a644928655e9788e4ba48c1812a4d6582bed3cabd93123a4d031, 0x766b64d2540624b12c2c40b0218141e13b6d74158c96bed385b0a276ccb441b980ca55a3c012000184b90650009700140a19c04c0c4920252a93002254b625368a94f00040b0bd2f0f39714835acb567b4f79f33f27eacd, 0x978a9096aa05301600025c002009e740a5c520d6b2d59ed3de7ccfc9fab346701617a360bc49691004d2f0181032484716d1c20488e2a50452aa5d4d6b12a19302d457ab0557a6d53323d7d8a91249e64c27848cb9247060, 0x9715d06d924346ca2e51a0a801a8680009713daba4bd24a434ba07e9025caa54c0af66b0be124b057dc9891d2681892c56ebc03857f50a0fc0014f0b01600005854b6242c0004b8ae836c924809bd38aa89740691c88c, 0x38e054001fe3ae6e1e20340009700140a79cb896ac835ad3d80b1a459a01031c04560ae965aa298300a60045526a1e5d0019ef3e67e4fd43d2701e02e03a99d3089d4c61bd652b60e00d1468cc1d80223985620089d88808, 0x10c4700401b02a1580025c17a004bc00279d029714835acb567b4f79f33f27eacd92d221198d802500d5d2b002658a5d1a4008a1e5d91c2280553783c8090083582e12e27530c977dc1bc089194c68110c1b706875de8bc3, 0x574ac165cba544a4e5dcc0982a1c2b23c48890c349b058ca2d381b14d4948982819182317a0305ea4b953809174a283525849639c2b0004b8b2d4983c03a275790690009713dab0974ae80140a79cb896ac833c20a000ad6, 0x814b89668e12e0010398000ca55a3c06e0009713a492004f3a052e29073d8008d8102218142cd80730c0d4aa9160c8320930be1c5398e534801259114961012014c50ed584240d01e0b9573b2d312cd84b0955021ac0025c, 0x2f0b567bcf99f93f566c969108cc6c1e10500ac0926f4c0b508e2c614c0b25d081924a941128148d35ac4a8626023c53860076b0557c8f3b70f12a2fb76f2624749a0624b01ea58492b10370737302106ab2d0dc000013ce, 0x5c4b56419e15ac2280aa749ec288008bd2f13de7ccfc9fab364b4880d61b937a605a8a94110a6b124c13c26d1246b57206b000009e740a5c520d6b4f61441ad5e86e0dc0012e06d004f3a052e2906b58454f61442185e801, 0x92d220f0c0311405436a749241ac64ac257b3580d4b995424c38cba064192592e69769ccd200496045262c048041203b0d0214ac972ae7586a608d2399808e8c49ad1c8750178cd51cd994487a29a9c4358004b800a053ce, 0x9ef3e67e4fd59b25a4423380730c0d4aa9160c8320930be1c5399a40092c9a1ae62292c0a6c0498a9c664aa80912be640d05ceb0c8d1ad314750f81ee7621b80025c0022f4bc00279d029714835acb567b4f79f33f27eacd, 0xd6ae80a81b02a0012e06b004f3a052e2906218008bd2f0b596acf69ef3e67e4fd59b25a442740dc9bd302d457aa9411130193625a726d1522493c2e435a1ac0025c4e92483686b004f3a052e29062185e8012f0b596acf6, 0x1932da0240259730d512e9343302608450360f00e89d5e404c0025c0b8b2e5da33004f3a052e29073d9669b058ca2d3814336263d291306eca0498939118a9c0494f29ac880d8004b800a053ce5c4b56419e10500056b086, 0x48890cd898f29617d351ab192948983775024e64608c54ebd004830174a283525849639c0a8004b8004013ce814b8a41ad65ab3da7bcf99f93f5668bd1b05e24b48802a8f248a5e0bf24d5d2b00272525d1a4008a7522114, 0x53046925a399808e8678cd3a86142502f066a394487e7c64b43d0398a2a6538a367de764329f028ce516216704c06c0025c0050280b1a479cb8966804906b595d2b05972e95129397730260a87010470d82e158ca2d384cf, 0x28a89cd1b710260012e00279d029714835ac04c0aa749245a08325e0dab567b016348b34020638080045021e3c20ac094f79f33f27ec03b292e40d4aa97522c194bb1261c539cb25cd2c2628481a042878265564b9573ac3, 0x4f3a052e2906b596acf69ef3e67e4fd59b00c09a1e02d270d20040c7012010154bc9d04301b4de9816a2bd238a94111301932ea6b589582abd36afb1882a4494984f09197248e0c06264d2540632b09a92c66cadc87c60, 0x9340c56a130124a1957ae49749193c01f4a84b17807cafeadc382852149981da585892b00980279d0297148305004800ad65ab3da7bcf99f93f5668bd1b05e04096d92d220019ad29a8ccd20736ba2bc2137c02a0012e001, 0x5e096124870afe1f1622b350a4293301543c058501062d1270d200406e6dc399f86bd010748421aa311950a2610ca41481b02a0006e0c874406c0027b4b81593a492954980112a5b129b454a814bc4715ecd6582bee4c48e, 0x72514d1b7a0260012e27b0ac9d24900279d029714834bc218368130500056b2d59ed3de7ccfc9fab360191c954a941102c9749816a2bd9ad62543130582abd368925f62a5724984f0a052348e03e0ee4d2540624b01eab7, 0x4966148d2985cc1b573cbb56530017a8925aa64f82c4472b941923a19a3914707a4e200a05064348f39712cd008128780e53f100ab0a7302720c14012002b596acf69ef3e67e4fd43c28083168067270f2b5e0fd180aa10b, 0x92ee592e63f12c20240298a1d8240d0214ac972ae7586a608d2399808e8c50e405e3354728925a1e93881317a5e24b48835a53519b730260013da5c02a9bc2b2749256524587103497849cb2961314240d05869025d10a, 0x3dee69a1874878211c4b2f0ea04c0000104819c0d800004f3a052e259b00e024020ec625b98150009ed2e001004f3a052e2906b596acf69ef3e67e4fd59b00c2b06d4bc9d2490154809be458320c92eaca01a1261c5399a4, 0x9fab345e97892d220d6a994da8cd5d4921b05b440a5e0da04c094bb46a92d29a404de0c8c2893b28069730219808e811ac74bf2cc178cf5307c144af6506aa16207a29aa040a9141dc2387081b00622c27b5f708094f308a, 0x5cd2ca4e1a40092c0fc4c5809008240761a03c1592e758646a6018a3e0129540330fc0e5f794628a68db88130009715d06d9249b54c83f46a04d37d945ce341500350260013da5c002009e740a5c520d6b2d59ed3de7ccfc, 0x24e41aaa341d235595b8811406c0027b57497a49594034a702409398b2ca580150009ed2e2ba4bd24809001004f3a052e2906b596acf69ef3e67e4fd59b00c2c26d5320fe5da354a6900498684de04eca01a43c05850106, 0x87e2020c43ec00641ad65ab3da7bcf99f93f50f49c140adc380a9502aea492f025d5fcdc07c5881cc0d92739e1f9f1b41072811f7bd228c1c8544260360013d80279d0280b1a45c4b34021f8906b595d4922d04192f06d, 0x82fbc994802268ae0b02341f0bc0900031c4e1be0230008a0e2b8c03e000013ce814b8966c038090089a9896e606c002a517c4b12c00279d029712cd8060580d9a40084d4fc40402c0012e27b004f3a052e259b00c0b1a4, 0x9753585f2465c8b041dafb93123a4d0319584b01eab74b0924382b3522bc16202d02c049700120002f40080279d029714835acb567b4f79f33f27eacd2f125a4414d466360b681235a06c8a16b36807e4bc2d8a28110c499, 0x4b8ae92f49202404c8e4aa54b2e9305894a89b4300a948c0480025c0649cc098004b8ae836c92026428090c017e901378324752eaca035540aca5d8120009ed2e013214ae92f4924daa640aa6f4c0b515e91c54a2a44902c, 0x98200a053ce5c4060d22cd0087e20140408aa4d43cba00320d6b2d59ed3de7ccfc9fa6c4d803c0101a41701d17aa0533a6113a98cbc06f56d25a441630e0101198cc51a3b084314002000090150240013d8220e322c0a800, 0x49639c010004b80491da745972e95129397730260a870020088e2e158ca2d3813048890d35252503230462f4060bd4972a70122e94506a4b092c7380100097000812596a4d4383c03a2756500200097009274476b2d514c0, 0x5ceb9a2a4523304edbf012000021f32cd01200213be65c40200025c596a4d438020780744eaca0040012e2cb526a1d3a23b545306604ba97647170ac65169c0982444869a9292819182317a0305ea4b953809174a2835258, 0xb280692f48b1272ca584c50904282c2991a0b0c8d1f0550b9d7346b8d51b0ce93f70006c003f18607e80c00083cf78fb8160009ed2e00191314c012ba02724937d9403497a458939652c2628482141614c8d0586468f82a8, 0x550b9d72a3329a6b4093d203722683d27a5d5227bcfd9f33f00f8000028cde93e491284903d07a4f4b820a0846f2024e0b3440fbd19146036000008092bd2260781240a059070185f328c0d8120009ed2e00257404e4926f, 0xa4f4baa40414108dc0446890100cf2a064382cde9c6d8b80e9f79d43146769352546451918a18394601d7145346e45b89ba23ae80110004f69700080257404e4926fb280692f48b1272ca584c50904282c2991a0b0c8d1f0, 0x70f8130007a704011824000f4a079f90460013da5c00207d3780257524aca01a4bd22c49cb2961314240d0586b9836ae75309025d4bb56446a6002f5129a00990a0b0a64f82a8496615622e5956f49f24894245d903d07, 0x460880000101257a44c0f5f20600320541c05803000002aea494f601257a44c0f5f2060b68812d43e0133d6ab957401d5f87d208fc8062d83a9ad0060000055d4929ec024af48981ebe40c16d1025a87c1fc3ef00209823, 0x8d6098143d37ca80c168003f67e41402943efb41400081f02115029000f7e0f9f9050002084264060980027b4b80040fa409740095d4924df6500d25e91624e594b098a1208524b044024af4898a6090034a38d680df2c26, 0xa8f56681d4606e0010f87f7be8701c8008cd43e88810a274501b800002aea490092bd22416cf65ac3e0b52f9061001f89fb1025b5fc8293f30f86700306a0015d49259a5b0752e26b70c07e96d6b40c0000012bd22629ca3, 0x5e23e0b52f9072204b68408003a8b0b5a084002ae55dabeaea490812da00e1f0fe7f23a8b0b5a080001f8c305c40e400507a4f4baa4553a7e7fd040419ef55aa12f17cd3e6abd4359b3f2ac5447a53f6a2c9c06f3fe80839, 0x6a07c000350840d40000108541c0548a9135740445302157e51bdf8d687c133ed1fc1f5f2a03084002ae507014028000019ecb5a7bcf90852250952e3fe8de7e4689fb259f3a067df13d170420000067b2ba9240ddeb810, 0x2141614c8d0586468f82a85ceb957320333b1503ea057fcf88a42e227e08a1d98e270de0110003fa7fa1d8220009ed2e26f004aea4959403497a458939652c2628481a0b0c0990a0b0a648d1f04812e92598558807c11182, 0x904282c2991a0b0c8d1f0550b9d72ae6a0e02a45489aba02229d5f946f7e358260451b1f2a051fd152293fe3304ed7143b31c7f49c3750440013da5c0032262982601007c012ba02724937d9403497a458939652c262848, 0x5ad3de7c8450111a2332d59148727e03792d3f4110000033d95d4922bc3e0b548a913572aeaf9abe0e44096d0070f81abfe8003f822800575248751616b40d40027b4b80040f80257404e4926fb280692f48b1272ca584c5, 0x84b0fa1d9fd00c0000081f044024af4898a613d669fc5c5572aec3e87757cfec080ac7ec3ebe57fe80d1705f7dcf2d7ca0e0720880046b8d28702f8007c4ff5173ee7f088d0a41f0ac001ff4003f613c0000103e008114f6, 0x9f93f5f3be4a3947a90d22a468410949c44f49a3020643919a36d24a4a080100004f69700fa409740095d4924df6500d25e91624e594b098a1208524b04401803000002019e93e440f1a23321c00c0000480609f28d66ae2, 0x615d4318008fe35018000002024af48957524a5197b9ec3e17cb59060701ff4223e60a8000018fcf49f248942481e93d2e0828211bc66900872260207a10301522c7de88a38a32044001f34275c4b36a452ea0f49e7bcf9, 0x976aca6002f5129940990a0b0a64f82ed49661562032474088048122bc2de44c498a703c1b12405418e1d9fa19c5c5ff08e3f66ccb498b77cd46358640ca048003d87d080c328008fe34c320004f67ccdb16e7fce21aaacd, 0x4f6024af4898a6aea493513160a83246b0ca0a80047f16819c001983bc4ec318630007bcd736b0c6002aed5f0440012e0014f600937d945752480d25e91624e594b098a120682e75cc07e3f00635cb0c8d06d3dea61204ba, 0x8760a9ff2cd5c40a80000101257a449fb367584b482a8290201122f59afc01b02a000f9a0022545f07dfda1b06c00000c0c876024af4898a71f95d06d3df248fd0ce3fc5c44743a39cef8113cf7b018c338360540a800001, 0x4431c0370000025783386b45a18e2a20502c88d10c700c60000095e91314cd72ba0da7bccc1de40218dd23eb16e6e47db640c60000095e9121a1fd4394028657cc6c0d6001e6c093f21a00022f45cfe83380081015832000, 0x7e00d9129fc83e19d0ebe3060001e64083e618c000014f75700495e91314e3f1ae5741b4f79f05daff9e83e23f8b89fe9ce0c87f4db3c53a40c03186e33077900baa840629052227e40c0000012bc1a22a22f45a8140b223, 0xa5b49ea4549aa74a24ccf7a9555a94cf9a9755e954fca9956295cfda9b566964ff06140418000a7353a81d3806000000aba3e0bb40495e9120a8182cd7fc7ec319f345e0d9f802a0000040495e913570110303f618e4122f, 0x9ec3e0b52f9072204b68350e4000009ae5741b64915e915226ae3cc8a637411561ac4072b19983bc1c403bf04448963abdf9465ed0d8f8072204b68350e2000f78fe3130bdd522244a751fa871000004043e68ccb5645483, 0x1272ca584c509034132ae74812e88524b586468194bb5648e82c2993e0615622a80daa626002f5120180902a06057a452e58fc1c5ff2e28772246e872946f7d12c2f2707f4c73e20a80663637827e150000012bd2255d492, 0x51204c850585327c15424b30ab101923a5ca9940fc7e00c048150302bc1c6454897fcf89e60dd1d4b8a1d872946f7d12c2f31c7f49c05608e151878fb18f1b1bc13f00c00000a7b4b80095d01303f22e4926f0356517325e, 0xac218de922f0540007f3f9a06040149f9054001142278ec07c000012bd22a44bd279918d1803943c89a7b3df9460480027b4b80053780257524aca01a4bd22c49cb2961314240d0586b9836ae75309025d4bb56446a6002f, 0x91207e29c588ea0a9074548a40c90621c8b20a80050742314e87c6940718a2cc564140c8004f67e207e2c4a38eb49de74898a603806cf89f53f27ec1b7b7576afc578ec8322a2028d217e7fbeca020aa1340944140dfc9fb, 0x8a689a31bdf43d3e27d4fc9fa11e36c6a405152290320a80013da5c004ae809c924df6500d25e91624e594b098a120850585323416191a3e0aa173ae54388527f45928a68c152e28590d8c71fd270de823800a4f3d9e73f1, 0x3497a458939652c2628481a0aca600549ecb58030125e2b55e92340fc142450745dc04c850586f43080bb1502e0023f8f40e80008f938216e3c3980043e89e301464388a63307100000403012a0e035ed48a9120e5e93cc, 0x798518d18132141614cac32347c1541457a41c51a48a082bb97306d5309025d4bb56530017a894d099576a4b30ab125583aa1f49a92810462600e4c228ca860398173fc7f61c0170009ec00a5c4812ea5d8024df6515d492, 0x23530017a894d09940990a0b0a64f82ed496615624ab7a4f300b9794387010a55ba6d568e623372605c000014f6970030120a93d96b21e5e2b567bcf99f93f64e0024df6515d49203497a458939652c2628481a0b9d72a29, 0x3fa639bd02f0008710a55b79501aad2207cb098fa04a00042a5d1fe1e0128198330009ed2e0010a8b58030125e32296ad53aad55eac499004aea491684df6500d25e91624e594b098a120682c35cc1b573a984812ea5dab2, 0x912ea5d8d0565301772d620d3d83f03382c8d10f4f79f33f27ec9ca4c8dea9d56aaf56114ac35cc1b573a982340bd44a684ca04c850585327c176aa8496615622e59565190c1ca28a68d1384a0754951898004e1ce00c19, 0x1a0b0c8d1f05509025d4bb56530173ae502e84a4007ea4c8d019c1605efbd13c738c10050e4190747f4c7138a4a6a0a4b7b0260013da5c00205d0900602415178ad591410640002480aea4926fb280692f48b1272ca584c5, 0x45354e4ccfdaad272abd58026f91efa3443e89c3f539ab2f42064734254e031a310260013da5c002018090549ecb590f2f15ab3de7ccfc9fb27245041452008832ee57404e4926fb280692f48b1272ca584c50904282c299, 0x8b30b280c084187f4fc86886cf4d15d03066000008178eabc683c898a71b40fc6a44880a3b4544180bc003d17c684902af18db41d0145303e0027f4560340011401f8e805c0000100c0482a4f65ad3dd78a1e9f2b56454fc, 0x260000080602752231c898920180000100c04c060332bd22423a1e072be51480d0260000095e9ec03651a298b00e40b84700000403013018bc68380d9128a62983943d3e27d4fc9fa05e2c4750340a8fe2e205e8727f847, 0x79e0e644c498c6022252239027f016a3344aff9fb9fb09000000d4879f22624c63010b582782d05a00016a3306600000d4891312631ad601a04e1704289004c00001a9122624c4a5acf3e31808946f7d11bcc45c37512c72, 0x9041b8282015c50821d9fd0a8001f847285e7e5174080a800000d4879e0e56b48989318c044a389502c1100d09107e410503f8b8a408338fd1221da2185c7f63b86e86a8282400000352244c498c60b5ff2330a000000d48, 0x1a08a29c498c71280405e94604c198488fd186240812db0b85414e0a907e4106e0a02709da016011b02597a0b00d45900e0002ed92058000006a42d601b22624bcf8c602019c4885d1863f04889502c1122844a15117c08, 0x1031e81f309000000d274100d400001a0e7fc04af101804c0027b4b80040100654aa195d492954b509825e2392e9305894da2a52303b1241812a2af57b35960afb93123a4d031258961624ac50321aa42d679f02c07489, 0x120095d49200d2a9302a5b129b454a814bc4715ecd6582bee4c48e9340c56a130124a1957cba48c1812a12c5e01f09703f59a7f0769615c41caae3516131b08f04340acf983094086002113e23e61600000140a8380b054, 0x55e4f23f14e502271800090b00396a13007e4295ecd6582bee4c48e9340c449286258bc03e2660580f5248bc4f0b90cba01096ce8650a5086ff8fd8441d6f8184afc620888310f81f917432843000184310620009ec00a5c, 0x54b62557aba4bc4725d492954981368a948c1812a2338fc538240a8502af66b2c15f72624749a062b509809250c4b17807c25d2184e13c684178e68430960013da5c00401952aba4bc4725d492954982c4a6d15291830254, 0x43c8c27b5279f011c06cfa9f93f40d02a3f83b4178560a23e50e1fb088c40288004660382404b4680310f55c9ed49e7c02201a03e7d4829f8ff67e9fc0340a8258000020241bc530a812c25800097150258004f697003002, 0x5f72624749a062249432af258bc03e2663f63adfdb5a59a5842b0004f69700700200caea494aa5a84c12f11c54b62536cba4c02a5230604a80fc8528157b35960afb93123a4d031124a195792c5e01f13302c07a9245e00c, 0x40195d492954b509825e238a96c4a6d97498054a460c09501f84b81107d1785101328c7e21b9ec5a84096d0acff8321fc0960013da5c0040195d492954b509825e238a96c4a6d97498054a460c09501f90a502af66b2c1, 0x502af66b2c15f72624749a062249432af258bc03e2660580f5248bc06b22425a26450405128513f611075bf07ecc49178550c619618844000f32041f70ca00119c7e012f89ff3d03f8191febf60dc7e500c200a20012e233, 0x96895114770aa8bde6a0a09107c1b4a359a1c8258008111c02405145a15400068414fc2179f90a2000fda337e0fdd17acd5c418e1d84b0009ed2e0010040195d492954b509825e238a96c4a6d97498054a460c09501f90a, 0x1500396a130124a1957a5e2392e854a460c09515ecd6582bee4c48e9340c4962f090d14c2a8098fcff9669fc072191fec810bc7343722308610c0000c0728a5184430aa0002580cab80881cc82461020258003f68cc04c7e, 0x1204e44aba924b3427c003f7009fca2a0521942a1f98270f80185e0000e5f8acd096000008139128782a8440001111980e00412de855908741e97553ab155eab0430009ed2e23308800825bd000ca96c4a6d57524a55260, 0x1408809c898a60ce51c6b04c18c279fc5c50ecfe8643f61f5f2a030ca0010f0470c60016680c01213c1985e00000409c89086038012ba9253d8220091f05a97c84b1025b42f55c0e400c27c0087c100fc8290800000084b, 0x5a84c12f11c54b62536cba4c02a5230604a80fc8528157b35960afb93123a4d031124a195792c5e01f13302c07a9245e4860ca0251a10643c89914cf88b13ea7e4fd0340a8fe3ff7c607cfd8531f2871feb1f0b607c00001, 0x31c4e00f9f40c86d1a81be716440bd3788d8568200007a6f950181f0000040701391314c218400bc07c2a8390120ce5184f8d67f1710269030ecfec1f0c888cfdbff0260013da5c00204c2000d91210c0700200caea494aa, 0x368d40df38b2205e9bc46c2b41000027b4b928e3580200caea494aa5a84c12f11c54b62536cba4c02a5230604a80fc09bcc20a8c14303b124abd5ecd6582bee4c48e9340c496258588bc2bfab70e12b13c2e408409a1d9fd, 0x26f31180085f2034704a37be01a552d42609788e2a5b129b65d2601529183025407e41629a8607624957abd9acb057dc9891d2681892c4b0b117857f56e1c2562785c83a8b0ae20808cc6ea258770bdf81fd31c4e0fa064, 0x34680a25a228e2719ab02b2b8095a78887747a8f0b9f04a000309740a600000813ab80881caf791314de6230010be651c6b7be10021d61ac558c039f404c37512c2f080001ff21f454fb4218004f6970008025752497bc89, 0x92414c3a49900d2a96a1304bc47152d894db2e9300a948c1812a03f214a055ecd6582bee4c48e9340c44928655e4b17807c4cc0ed2c2785c88cc18559a728d0831684531329c552a9e848ded51798375abd502071ce36c65, 0x5a84c04925e2392e854a460c09501daaf57b35960afb93123a4d031258960f31dc73c16c001468e6f7d18a1fa6d4e69c02b0000052e27b026102455073fe0396ad279ef3e67e4fd939526a554ba99536a9d56aaf560012ba, 0x582bee4c48e9340c4962583d4785cf8650009ed2e002575248034aa54a9788e2bd9acb057dc9891d26818a60b129b454a815a84c0ae1996acee0e30878e2d305185e00097000a7b004aea49053a4e038032a5b129b655260, 0x4bc4725d2460c09501f90a502af66b2c15f72624749a062a195792c5e01f133559a7312e9c04a20616c2f3ba3c2195dc0c90b60012e27b01c018012a5b129b55d4929549816a1301249788e4ba15291830254076abd5ecd6, 0xe814daba2979941cffd279ef3e67e4fd93954eab557ab126513bdf0b60429b5260954941d05b00097000a7ba0e7fc075279ef3e67e4fd9380095d49200d2a952d894da9816a130124b9054a7834754eab557ab014c3a499, 0x4a96c4a6d57524a552605a84c04928655e9788e4ba1529183025457b35960afb93123a4d031258bc1e60374688a43f1bd05689c2dbdf0bc0429b5260954941d03a0015642546d8ca8082f0000020380103720caea49168, 0x648041d03a00141e84d0c7c10822c9f4a1afb687514a214481d00000204c07002080b5645507a4e7fc1283a42416c1804204a0011a07e0b60013da5c00204c2048aa0e7fc072d5a4f3de7ccfc9fb272a9d56aaf5624c806, 0x2392e9305894da2a52303b1241812a2af57b35960afb93123a4d031258961622f0afeadc380104661090f2264613da7c4757be0367d4fc9fa068151615c50d81d1bd41c5d5c5457368861f703a00000406c898a71522920c, 0x1241812a2af57b35960afb93123a4d0312589616217504a839781bd0260d644bcc9155fd5b8709ec05e3a4577be8150c0087dc8c015161368e28200004f69700081304a0d644bcc9140380100654aa195d492954b509825e, 0x54aa195d492954b509825e2392e9305894da2a52303b1241812a2af57b35960afb93123a4d031258961621755e06f644d7f56e1c0b09b47141080027b4b80040100654aa195d492954b509825e2392e9305894da2a52303b, 0x41d01304a0d64555c0452262980e004aea4904043c204b680840a1080e3fe5f23e0b50450063761cbfb1fc100003cc9471b235bdf40610eb087d0383740e0004f69700082541c04c1ac8a01c1010f00840af7801006, 0x84f89ff20143c8996d4598ea830228000029ed2e02506a10229002575248034aa54b62536a605a84c0492e41529e22a1974bc4725d2460c09515ecd6582bee4c48e9352b09d81391557011489ac358ab1807268625b7842]
private def c_0_3 : List Nat := [0x8d85e8e138b368fb9e8a2e0800000084504a0d4204528a804e44bcc9155701145301c0095d21e44c5be3abdf0648310e2140ca19400507a13431f04208b23fa86beda1d452885120ca0000082506a102294540752262980e, 0xe4ff8210130009ed2e00104a0d4204528a804e44bcc914008032a550caea494aa5a84c12f11c974982c4a6d1529181d8920c095157abd9acb057dc9891d2681892c4b0b117857f56e1c0229610ca020394a3064f7d00a28, 0x9352b09d81391303de92d580a08a413fe074534d6b7e0740029754001b5067b530a654d29ad3642204014c538868c4288257cafc100a034191681d0003f27ee133dc4020940000101c0080982506b2281d04001b3d978a1e, 0x48caf66b2c15f72624749a9581812a2785a84c0492e47f210028a31350525be8400013f9ee0400009ed2e0017cc57a29002575248034aa54b62536a605a84c0492e41529e22a1974bc4725d2460c09515ecd6582bee4c48e, 0x4f1150cba5e2392e9230604a8af66b2c15f72624749a9584ec074f69eebe47c16a1025b67ccfc9fa100fd9f30ad00001c3b86c8ac1d000575248018ce0060013da5c02703de90025749780311c97524a5526054b625368a9, 0x582bee4c48e9340c496258566a197857f958ea5bf12524d1f82280002f160210008a41010c9f77961000045480e8050cc6c0800013da5c002f980995e91303de9054075148012ba92401a552a5b129b5302d4260249720a9, 0x2bd22629c5413804de925e238af66b2c15f72624749a062b509809250cabe5d2460c0950962f00f80fc8504f8fc29ce6b310ac0013da5c026018012ba9252a96a1304bc4725d26054b625368a948c0ec490604a8abd5ecd6, 0x2760381f90a5021f13357f56e1c0798c508a32852b920ac1c4d6c0004a09400065a281c4000650e214515a157cb098fc8650000a50020983e1c400010400825ef8650009ec00a5c004aea4900695498152d894da2a540be6, 0x4561580027b4b8005f315e02722607bd20a914a2a03a06528c21462a21448012ba92401a552d454b62536a60260249432af4bc4725d0a948c1812a2bd9acb057dc9891d2681892c5e0806361c20769616217a5c89e0cbcac, 0x57b35960afb93123a4d031258bc0e103b4b0b10bd4a301400dac1c50ad0ec02865a251d28846200a0021d8710e70c641005044014003e484a014fbc0200a001f242559a7ecfb80500a002189f77e61cc001f33faffa13439, 0x9340c4962585881522a45207528c192018d85e8200421025b41280300afe61b1f30060013da5c002f98af01391303de90548a91481d0324031b020002575248034aa5a8a96c4a6d4c04c04928655e9788e4ba15291830254, 0xc09513c2d42602497214d35ae001280000257a44af99471ae29c548a480c1946c0800140027b4b800409be62bd22607bd200401952a8657524a552d42609788e4ba4c1625368a948c0ec490604a8abd5ecd6582bee4c48e, 0x4da2a5230604a89e16a130124b9157be62bd22629bd281e00c25af901528e3580540b1b235140406670120257fc7ee413d804400c0027b4b804c012ba4bc0188e4ba9252a9302a5b129b454a4657b35960afb93123a4d4ac, 0x5e0001ac3081487a44c49074002975483a08a6050350000380182a0060001d3e106a87a7b4f801b3e914cfc0553f40d02a000004af01291203031847096b617c80d0740012e001026008032a55749788e4ba9252a930589, 0x57b35960afb93123a4d031258961622f0afeadc381fe3705c1c805600087230227094fbc2000000200c0980ea0e03641c898a68a5713d281e12c1d1fc9f005c2102f9f51d50e4fc8b30b27ea0c3fa06a7f82486c88280d03, 0x7c80095d25e00c4725d49295498152d894da2a5232bd9acb057dc9891d26a560604a89e16a130124b923022728a68df782743009c0027b4b804c0100654aa195d492954b509825e2392e9305894da2a52303b1241812a2af, 0x124a1957a5e2392e854a460c09515ecd6582bee4c48e9340c4962f007e0be7b4f75e2bb90f4f95aab367e3d27c922a7ea121ed54c208539388dc3f55690073eabd5808015a0b027803064fe8ee11c385ae0270009ed2e013, 0xd014c000012bd1aa87a058a40d40000100604c0702702403023ae205e09c0003a06b22417c495f28a40682f00074244c2184e87a24a348fb1f11982f0009ed2e00101c0095d4922d04180181300ca96c4a6d9549816a130, 0x5c81b6310350ad442890538a80149d99713880c25c6c1025b4bd1c26b43cc628d9650114410a572ee58f303b00000651c6b2bd22629a050a805a3620b0a71de8a05300000651c6b2bd22629c5279481429c6c0ac00101a15, 0x4f6008018132bd225e92cd0e528e35c0fab808a412ba924584034aa5a84c12f11c54b62536cba4c02a5230604a80fc769fc8a609c0710a502af66b2c15f72624749a062249432af258bc03e2660769616202c07a92656278, 0x209c0181301c008032a55749788e4ba9252a9305894da2a5230604a89e16a130124b915795e91314de940f59a7e83900d9471ac1dcf80851627d04b9f80167ea050351b23522728080cce4350487f412c3b0340012e001, 0x4e06804808060f49f22d580720e452121ed3da7bd1caa6105042379f347aab4801673f290d577df3f691558464860a305a93806e919453461283fd2615d1b6008a128086a92bd32064d46231c6e2d00260145fe0080025c, 0x46c407000006b2c03000004054018004f60052e0025752492f0062392a952a8605921a5d2605a8af66b58955f23c982c14da2497d8a95c92613c28148d2383049a4a80c65603f2584281eaf04924b83e0bc4cc03809803, 0x2a0ec1e11907a0000325c0260c55103c0000525d83b00000d3a0310000540186905c000138150069713082c0000940a82e04e0000a81a078094000060069714981a0000380a1b002a00009cba02800001a5c47604c00006, 0x3a0b0b186800009d2e2810ca0001f81d00c1bc31800079304300000793002d00001c00a5c05600006801a870980001f81d0221280001d0780b00303f4c61140001d0349700a80313a0fc0002502a0740e80005897017031, 0xea000ff41681c7f60cc0145c521f7874000bc56aad69ec16c1822a43efbc39800012030390000e000c0d28d0e0000388250581c03800008a0fd5b0710001a0010691981b4000270069713386900018d2e01301c1942603f, 0x629ec030565dd3d978c8a410f864bad546e658eec035ad3de7ccfc9fa1d03a81b3da6ac3f1cf0683b8eb18d76406c000017a40c01001b82113de99f68670f11081b00000578c8a5acb567b4f79f33f27ec010b60de4b206, 0x9ef3e67e4fd5dd22820a083ba65a87d118b944c0f073037180058300fe02c0005600c9ec0104a0980c41e84507e0503005a0e01b4349ed3561f8e787406905a158491de02c0580019c640eb3b20e80000084a0980f42283f, 0x4f61282603107a1141f8140b4180368690e13d96b4f75e2bba7cad59f93f43948a01610504237a1f4462e51303c1cde93e4430fbc102273da8a43f1cf8c11cc1a0750b24120b4190d802c0027b062158030015acbc56acf6, 0x5aa1ca7e48a7a4f327ed539321050419606e8c2ab50fa23170f69af46955e8982b0e95600f227052f7c2f418040010dc1d777e010000314f60182b1d631aec81000000284a83c6a8a68080d80001741e2a45206402c00001, 0x43c839dd8428ae6d10c3ee036000008049ecb5a7baf19f2b54394fc914f49e64fdaa7265040374613faab02baae89eac3df0808529b00b0001141f83d062130250024f6018008568da02d091bd3be06e7b2d69eebc5774f9, 0x220008a86a4e2080004b3980ac97482002246c1f0915a4044001d1040080002d256c46c1006f0400003515f5029dc3e0200007c4492ac03c0001ea7b0620042283f0941310900ba0e77cdec8a7a4f30042308c60a81c9d3, 0x75ad1cf1062728e5410011000184bf02000018c3883f026008030650763980f00005c0081880e4b800c3d81a0000440d2ce0220001e82701c9700a811022001204ba9772cd37cc05656515e2ea5862a80f0114a729c1024b, 0x89303cf682a4527ea413c73f812c1d1cf41c05dfec748ed1d51020c0480280027b062158010680ca094008060220680701e07a0b9095078a6034ef9af8c67b42a82a088899071d330e7f0214758af1d9d53ee33628cca955, 0x8a480404c8a7a4f300446346016c1c8110100000080aa0f148024544032240680901e12c08a1e89318c0480000341e44c538b205d064750220001ea7b0621141f84a0980040221237a77c05d070140362981b0121c811011, 0x1314c05000010006448090000100095e010000050089ecb5a7baf10173e56a8729f93f4023e492c16c020000020216b00b912bc56ad53aad55eac4f69ef3e67e4fd411270208720092002000400000405004a0e03644c54, 0x2028040090080f53d8310941302283f5f2f310dc6b01715101c6c3c8709193cb91474cda3bc01a0000403d0020280227b0621141f809094131e621b7bebe64555c044f48091bd40a77c0e1d37766d1f1bde44602c00008, 0x798f48090395f286e35bdf0171510180d08640913a0c8ee02c0000101001005009915570113cc7a40497ca3243602c06c6b7bf151e5c0703810d01d6120403d1283684c7d0078003fa7f8fbc3e8410b1e921d44af7c07800, 0xac601c038000080240781287d0e46e811000024008080040280227b0ac0181880b915570113cc7a4048d281708679eb0d62ac601cfa00d84d0f81305f3c66682b80d000025e90dd44b0bc068000020240200801522aae022, 0xd228039873a602e5199f9ec78cf39a175806c0002e01c970018900060001e8450580f16600d0000100480f02401dff3f902001c000010100081880400c1593d80b01af7e51cf634279ccfc8aab878c2b811045586b11f4, 0x2e79cd2c8a00eb88089873a67f4248ef032eb0f181c070c5c058001b636a3601c0001802d0010101c02b006026010340690da052450075c4044778493fa02c0dbdf02e6680cc6206a3158b819000004040020080c53d856, 0x260c41e80400e028048600b41c03486d02878c0e0383c928c19c6b8d880c1205c210c780580000802000809025228078075c402e1dc3602001c00056002020010060b418034a7b07a034018700080c40986d02802c0dbdf, 0xc0004020080140ec2d0700d21b4048140671ac0685c21003d8f01040b1522904e1eac74068008d51b07d0100001681d8130da0240a001008020380690a41363631d40b152290f501e0000500904c07c1180d0009ec06803, 0x1e0367b2f9096684f3ad643c66805c1481e0a60f857466530d621f87cfb414188266dd00780004e9700aa710240000883f03aaa40880002218c2512b0220000780e020a840880004a054330100000681d85a04203c00007, 0x46604c068000c0168380690da0240a05c210c740980000f0021f1f90240013d85600c0c42b8ce022000040090081580380200c9ec18cf65f212cd09e7334b34c61d3758040000040109ec2b0060620243400202204803810, 0x1f000fdbf90520440900b000024020070100281d85a0e01a406ca35f212d19c0f0a91522904e1ea04c078000120c53d85600c010038080140ec2d0700d202c06cf65ac6697c84b43c79cd080f0a91522904e1ea04008812, 0x81e03cfdbe503e17e7b2d63c60402204f01a0000480b00e036078643f8ff81682a01e000058070b012006a01820f4cfc80d00001e133e53f20340000200802018a7b0ac018038090160365199f9ecb597c8100960a8f39a1, 0x440500000f00e02c2c01300003c058070900480000900f03c079fb02403c0000701202c321fc02204800007016ff82802a0220000480d0620113dc0f8108bdf822583f28d0d9e3020fec07800012028188044f602c0380d, 0x2802c063fd02a000088073f80500000c0220440000701002c0506902404c32825076168078020629ec0200601a00c380563f7208f981479e031ec0e58fd0ec2709c1ea8045385d320759f42fd3c66686f8ca7680300055c, 0x8d5025f89ff8a683101c5a7bb0750545241cf7a0f1f5034000318150220ec2d06504a02834812026050068030e01302500408a0fc084a339a1745384e1383d500afd7d637ce13c8006000088175c40640001100eb340b800, 0x7e206800203418f71fa21c41d175f981b036001062034148062d01f00114a2a20a402f700e8002bcf49e601a7bf14d12a2782083101c778b48a100c5240a06def01c00089d062038eef760ea283eb0780d80043a8710d21b, 0x91314e4101d40af79f4a0e4171dc0c227440f423f05142a8b5fc470464060003e67a857a4481c035584fd9f381103c1b01a000f51f315e91314dff01d40a1e10620303ef281481b44e8822ec3e438068ff46a88707909a0e, 0x3205e1d9fd8fc04001c5440a1523643503000c0055cabb57c0d1f282309e1f15e912061e93cc45e8961cbdf4360600042782257a44c5387c068fe01881103c0da3345e7ede840903e0600040881e8be1cbfa46406c0015e, 0x8fd0ec371fd4021adf022d418896380030000240400402e0040cc4900611c1780300002d3d83107a0100380f02e020008198767f4019e33c928e358168d80600d43500600244a0e8a71510181a00002c0880800201007807, 0x440300200e6300100002e0c53d8113a60680000304a01c160990300013d83107a0100380f02e0200081b03278cf24a38d605a360180350d40b00000601c079f90360000581500e010078140320480980a01a00d1a067, 0x402c0610046418829f900300002c0880403606406c7e02c040014a30851621aa274451dc010000220480980801e1941280a00e0380c01403c0c53d8560020100301a00404231510a2414e2a00513812da31e734264dd6002, 0x10040320040182f0020000101700a0102380400000c040098920140002c01603c0a807008034328250260600d85a0060ec050120182a11a47e0dc1742709c]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 1581345 842400 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1533 113 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 842400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
